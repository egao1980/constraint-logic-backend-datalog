(in-package #:constraint-logic-backend-datalog/tests)

;;; CL1: what the datalog backend adds to the conformance suite for updates: the capability, the statistics
;;; of an update, and what an update may cost. The contract is the section "CL1 contract" of
;;; docs/capabilities/constraint-logic.md in cl-stack. The numbers in the comments were counted on 0.1.0,
;;; which evaluates every write from nothing.

(defun update-statistic (backend key)
  (getf (datalog-backend-update-statistics backend) key))

(defun chain (n)
  "The edges of a chain of N edges, from 0 to N."
  (loop for i from 0 below n collect (list 'edge i (1+ i))))

(defun call-declining (function)
  "Call FUNCTION with every budget signal declined."
  (handler-bind ((constraint-logic-budget-exceeded (lambda (condition) (declare (ignore condition)) nil)))
    (funcall function)))

(defparameter *counting-rule*
  '(rule (n ?k ?y) :- (n ?k ?x) (lim ?k ?m) (:where (= ?y (+ ?x 1)) (<= ?y ?m)))
  "Counts from a start to a limit: one step for each number.")

(defun interval-edges (n)
  "N edges between intervals: the program of the measurement in constraint-logic-backend-datalog#2."
  (loop for i from 0 below n
        collect `(:constrained (edge ?x ?y)
                               (>= ?x ,i) (<= ?x ,(+ i 1/2)) (>= ?y ,(+ i 1)) (<= ?y ,(+ i 3/2)))))

;;; The capability and the reader.

(deftest datalog-backend-is-incremental
  (let ((capabilities (backend-capabilities (backend))))
    (ok (member :incremental capabilities))
    (ok (member :negation capabilities))
    (ok (member :builtins capabilities))
    (ok (member :explain capabilities))))

(deftest update-statistics-of-an-evaluation-from-nothing
  (let ((backend (backend)))
    (make-program :backend backend :store (exact-store) :rules *closure-rules* :facts (chain 3))
    (ok (equal (datalog-backend-update-statistics backend) '(:mode :from-nothing :retracted 0)))))

;;; Assertions: an update costs what is new.

(deftest an-assertion-derives-only-what-is-new
  ;; a chain of 12 edges has 78 paths. One more edge at its end adds 13 paths, each with one derivation;
  ;; from nothing the 13 edges take 91 derivations.
  (let* ((backend (backend))
         (store (conformance:make-counting-store))
         (program (make-program :backend backend :store store :rules *closure-rules* :facts (chain 12))))
    (ok (eql (statistic backend :derived) 78))
    (let ((delta (update program :assert '((edge 12 13)))))
      (ok (equal (datalog-backend-update-statistics backend) '(:mode :incremental :retracted 0)))
      (ok (eql (statistic backend :derived) 13))
      (ok (eql (statistic backend :kept) 13))
      (ok (eql (statistic backend :subsumed) 0))
      (ok (= 14 (length (delta-added delta))))
      (ok (null (delta-removed delta)))
      (ok (= 104 (length (program-facts program))))
      ;; the statistics keep their shape
      (let ((statistics (datalog-backend-statistics backend)))
        (ok (equal (loop for key in statistics by #'cddr collect key) '(:rounds :derived :kept :subsumed)))
        (ok (every (lambda (n) (and (integerp n) (not (minusp n))))
                   (loop for n in (rest statistics) by #'cddr collect n)))))
    ;; ASSERT-FACT is the same write
    (assert-fact program '(edge 13 14))
    (ok (eq (update-statistic backend :mode) :incremental))
    (ok (eql (statistic backend :derived) 14))
    (ok (eql (statistic backend :kept) 14))
    ;; a ground program without constraints never asks the store
    (ok (zerop (conformance:counting-store-calls store)))))

(deftest a-fact-no-rule-reads-derives-nothing
  (let* ((backend (backend))
         (store (conformance:make-counting-store))
         (program (make-program :backend backend :store store :rules *closure-rules* :facts (chain 12))))
    (update program :assert '((note 1) (note 2)))
    (ok (equal (datalog-backend-update-statistics backend) '(:mode :incremental :retracted 0)))
    (ok (eql (statistic backend :derived) 0))
    (ok (eql (statistic backend :kept) 0))
    (ok (zerop (conformance:counting-store-calls store)))
    (ok (= 92 (length (program-facts program))))))

(deftest the-panels-plus-one-slot
  ;; from nothing the panels take 16 derivations and 22 questions to the store, and with the slot mid 39
  ;; and 56. The slot adds two fits facts; a derivation that uses neither was made before: at most 23 are new.
  ;; The incremental prototype of the contract made 23 derivations in 2 rounds and asked the store 34
  ;; questions for the write; the bound leaves 10 over that and stays below the 56 from nothing.
  (let* ((backend (backend))
         (store (conformance:make-counting-store))
         (program (make-program :backend backend :store store :rules *panel-rules* :facts *panel-facts*))
         (before (conformance:counting-store-calls store)))
    (update program :assert '((slot-width mid 600)))
    (ok (equal (datalog-backend-update-statistics backend) '(:mode :incremental :retracted 0)))
    (ok (eql (statistic backend :kept) 2))
    (ok (<= 2 (statistic backend :derived) 23))
    (ok (eql (statistic backend :subsumed) 0))
    (ok (<= (- (conformance:counting-store-calls store) before) 44))
    (ok (= 17 (length (program-facts program))))
    (ok (eq t (holds-p program '(fits main mid 500))))))

(deftest an-assertion-that-covers-facts-counts-them
  ;; the wide interval covers the two base facts and the two facts they derived
  (let* ((backend (backend))
         (program (make-program :backend backend :store (exact-store)
                                :rules '((rule (in ?x) :- (iv ?x)))
                                :facts '((:constrained (iv ?x) (>= ?x 2) (<= ?x 5)) (iv 7))))
         (delta (update program :assert '((:constrained (iv ?x) (>= ?x 0) (<= ?x 10))))))
    (ok (= 4 (length (delta-removed delta))))
    (ok (= 2 (length (delta-added delta))))
    (ok (equal (datalog-backend-update-statistics backend) '(:mode :incremental :retracted 4)))
    (ok (eql (statistic backend :kept) 1))
    (ok (<= 1 (statistic backend :derived) 3))))

(deftest an-assertion-is-charged-for-its-own-steps
  ;; counting to 5 took 5 steps. Counting to 2 beside it takes 2, and both from nothing 7.
  (let* ((backend (backend))
         (program (make-program :backend backend :store (exact-store) :rules (list *counting-rule*)
                                :facts '((n a 0) (lim a 5)) :budget 50))
         (signals '()))
    (ok (eql (program-steps program) 5))
    (handler-bind ((constraint-logic-budget-exceeded (lambda (condition) (push condition signals))))
      (update program :assert '((n b 0) (lim b 2)) :budget 3))
    (ok (null signals))
    (ok (eq t (program-complete-p program)))
    (ok (eql (program-steps program) 2))
    (ok (eq (update-statistic backend :mode) :incremental))
    (ok (eql (statistic backend :derived) 2))
    (ok (eql (statistic backend :kept) 2))
    (ok (= 11 (length (program-facts program))))))

;;; What is evaluated from nothing.

(deftest a-write-on-a-program-that-is-not-complete-is-from-nothing
  (let* ((backend (backend))
         (program (call-declining
                   (lambda ()
                     (make-program :backend backend :store (exact-store) :rules (list *counting-rule*)
                                   :facts '((n a 0) (lim a 5)) :budget 3)))))
    (ok (null (program-complete-p program)))
    (update program :assert '((n b 0) (lim b 1)) :budget 50)
    (ok (eq t (program-complete-p program)))
    (ok (equal (datalog-backend-update-statistics backend) '(:mode :from-nothing :retracted 0)))
    (ok (eql (statistic backend :derived) 6))
    (ok (eql (program-steps program) 6))))

(deftest statistics-of-a-retraction
  ;; Two components: the chain of 12 edges and the two edges from 20 to 22. Retracting (edge 21 22) removes
  ;; it and two paths; nothing of the chain rests on it. A retraction on a complete program is incremental:
  ;; the three facts are counted as retracted, nothing new is kept and the chain is not derived again (79
  ;; derivations from nothing; the incremental prototype of the contract made 0, the bound is 6: at most
  ;; one more look at each removed fact under each of the two rules). The store is not asked.
  (let* ((backend (backend))
         (store (conformance:make-counting-store))
         (program (make-program :backend backend :store store :rules *closure-rules*
                                :facts (append (chain 12) '((edge 20 21) (edge 21 22)))))
         (delta (update program :retract '((edge 21 22)))))
    (ok (= 3 (length (delta-removed delta))))
    (ok (null (delta-added delta)))
    (ok (= 92 (length (program-facts program))))
    (ok (equal (datalog-backend-update-statistics backend) '(:mode :incremental :retracted 3)))
    (ok (<= (statistic backend :derived) 6))
    (ok (eql (statistic backend :kept) 0))
    (ok (eql (statistic backend :subsumed) 0))
    (ok (zerop (conformance:counting-store-calls store))))
  ;; a retraction in the middle of the chain removes 43 facts and derives none again
  (let* ((backend (backend))
         (program (make-program :backend backend :store (exact-store) :rules *closure-rules* :facts (chain 12))))
    (update program :retract '((edge 6 7)))
    (ok (= 47 (length (program-facts program))))
    (ok (equal (datalog-backend-update-statistics backend) '(:mode :incremental :retracted 43)))
    (ok (eql (statistic backend :kept) 0))
    (ok (< (statistic backend :derived) 36)))
  ;; a retraction that leaves another derivation: (path 1 4) is derived again, once, and (edge 2 4) and
  ;; (path 2 4) are gone. From nothing the three edges left take 5 derivations.
  (let* ((backend (backend))
         (program (make-program :backend backend :store (exact-store) :rules *closure-rules*
                                :facts '((edge 1 2) (edge 1 3) (edge 2 4) (edge 3 4)))))
    (update program :retract '((edge 2 4)))
    (ok (= 7 (length (program-facts program))))
    (ok (eq t (holds-p program '(path 1 4))))
    (ok (equal (datalog-backend-update-statistics backend) '(:mode :incremental :retracted 2)))
    (ok (<= (statistic backend :kept) 1))
    (ok (<= (statistic backend :derived) 2))))

(deftest update-statistics-are-of-the-last-evaluation
  (let* ((backend (backend))
         (program (make-program :backend backend :store (exact-store) :rules *closure-rules* :facts (chain 3))))
    (update program :assert '((edge 3 4)))
    (ok (eq (update-statistic backend :mode) :incremental))
    (ok (eql (statistic backend :kept) 4))
    ;; a write that is refused evaluates nothing, and one that changes no base fact neither
    (ok (signals (update program :assert '((:constrained (edge ?x 9) (>= ?x 1) (<= ?x 0))))
                 'constraint-logic-syntax-error))
    (update program :assert '((edge 3 4)) :retract '((edge 7 8)))
    (ok (equal (datalog-backend-update-statistics backend) '(:mode :incremental :retracted 0)))
    (ok (eql (statistic backend :kept) 4))
    ;; and a new program on the same backend is evaluated from nothing
    (make-program :backend backend :store (exact-store) :rules *closure-rules* :facts (chain 2))
    (ok (equal (datalog-backend-update-statistics backend) '(:mode :from-nothing :retracted 0)))
    (ok (eql (statistic backend :kept) 3))))

(deftest two-backends-do-not-share-update-statistics
  (let* ((a (backend)) (b (backend))
         (program (make-program :backend a :store (exact-store) :rules *closure-rules* :facts (chain 2))))
    (make-program :backend b :store (exact-store) :rules *closure-rules* :facts (chain 2))
    (update program :assert '((edge 2 3)))
    (ok (eq (update-statistic a :mode) :incremental))
    (ok (eq (update-statistic b :mode) :from-nothing))
    (ok (eql (statistic a :kept) 3))
    (ok (eql (statistic b :kept) 3))))

;;; The cost of covering (constraint-logic-backend-datalog#2).

(deftest the-store-is-not-asked-what-the-bounds-answer
  ;; Transitive closure over 32 edges between intervals: 560 facts, none covers another. 0.1.0 asks the
  ;; store 296208 times, nearly all of them whether one path covers another, which the bounds of each
  ;; position answer. With those questions gone 16960 are left, one for each pair of a path and an edge.
  (let* ((backend (backend))
         (store (conformance:make-counting-store))
         (program (make-program :backend backend :store store :rules *closure-rules* :facts (interval-edges 32)
                                :budget 100000)))
    (ok (eq t (program-complete-p program)))
    (ok (= 560 (length (program-facts program))))
    (ok (eql (statistic backend :derived) 528))
    (ok (eql (statistic backend :kept) 528))
    (ok (eql (statistic backend :subsumed) 0))
    (ok (<= (conformance:counting-store-calls store) 20000))))
