(in-package #:constraint-logic-backend-datalog/tests)

;;; What the datalog backend adds to the conformance suite: its capabilities, the default it sets when it is
;;; loaded, and its statistics.

(defun backend () (make-instance 'datalog-backend))

(defun exact-store ()
  (make-store :backend (make-instance 'optimize-backend-simplex:simplex-backend)))

(defun fact (pattern &rest constraints)
  (make-constrained-fact pattern constraints))

(defun statistic (backend key)
  (getf (datalog-backend-statistics backend) key))

(defparameter *closure-rules*
  '((rule (path ?x ?y) :- (edge ?x ?y))
    (rule (path ?x ?z) :- (path ?x ?y) (edge ?y ?z))))

(defparameter *panel-rules*
  '((rule (fits ?panel ?slot ?w) :-
     (min-width ?panel ?lo) (slot-width ?slot ?hi)
     (:where (<= ?lo ?w) (<= ?w ?hi)))
    (rule (side-by-side ?a ?b ?window) :-
     (fits ?a ?s1 ?wa) (fits ?b ?s2 ?wb) (window-width ?window ?total)
     (:where (<= (+ ?wa ?wb 8) ?total)))))

(defparameter *panel-facts*
  '((min-width nav 200) (min-width main 400)
    (slot-width left 320) (slot-width right 900)
    (window-width small 500) (window-width big 1200)))

(deftest datalog-backend-is-a-backend
  (ok (typep (backend) 'constraint-logic-backend))
  (ok (subtypep 'datalog-backend 'constraint-logic-backend)))

(deftest datalog-backend-capabilities
  (ok (equal (backend-capabilities (backend)) '(:negation :builtins :explain :incremental))))

(deftest loading-the-system-sets-the-default-backend
  ;; nothing in these tests binds it globally: it is what the load left
  (ok (typep *constraint-logic-backend* 'datalog-backend))
  (ok (eq (default-backend) *constraint-logic-backend*))
  ;; so a program needs no :backend, and with the simplex backend this system depends on, no store either
  (let ((program (make-program :rules *panel-rules* :facts *panel-facts*)))
    (ok (typep (program-backend program) 'datalog-backend))
    (ok (eq t (holds-p program '(fits nav left 250))))
    (ok (null (holds-p program '(fits nav left 150))))))

(deftest statistics-are-a-plist-of-counts
  (let ((backend (backend)))
    (make-program :backend backend :store (exact-store) :rules *panel-rules* :facts *panel-facts*)
    (let ((statistics (datalog-backend-statistics backend)))
      (ok (equal (loop for key in statistics by #'cddr collect key) '(:rounds :derived :kept :subsumed)))
      (ok (every (lambda (n) (and (integerp n) (not (minusp n)))) (loop for n in (rest statistics) by #'cddr collect n)))
      (ok (plusp (statistic backend :rounds))))))

(deftest statistics-of-the-panels
  ;; derived: the heads derived, one for each choice of facts whose constraints can hold. fits: four choices,
  ;; main in left cannot hold. side-by-side: nine pairs of fits facts in two windows; in the small window only
  ;; nav with nav, of which there are four pairs.
  (let* ((backend (backend))
         (program (make-program :backend backend :store (exact-store) :rules *panel-rules* :facts *panel-facts*)))
    (ok (eql (statistic backend :derived) 16))
    ;; kept: those that entered the model. The others were covered by a fact that was there.
    (ok (eql (statistic backend :kept) 8))
    (ok (eql (statistic backend :subsumed) 0))
    (ok (= (length (program-facts program)) (+ 6 8)))))

(deftest evaluation-is-semi-naive
  ;; each derivation is made once: a rule fires only for choices that use a fact new in the last round
  (let* ((backend (backend))
         (program (make-program :backend backend :store (exact-store) :rules *closure-rules*
                                :facts '((edge 1 2) (edge 2 3) (edge 3 4)))))
    ;; three paths of one edge, (path 1 3), (path 2 4) and (path 1 4), each with one derivation
    (ok (eql (statistic backend :derived) 6))
    (ok (eql (statistic backend :kept) 6))
    (ok (eql (statistic backend :subsumed) 0))
    (ok (= 9 (length (program-facts program)))))
  (let ((backend (backend)))
    ;; a diamond: (path 1 4) has two derivations, and the second is dropped
    (make-program :backend backend :store (exact-store) :rules *closure-rules*
                  :facts '((edge 1 2) (edge 1 3) (edge 2 4) (edge 3 4)))
    (ok (eql (statistic backend :derived) 6))
    (ok (eql (statistic backend :kept) 5)))
  (let ((backend (backend)))
    ;; a long chain: n (n + 1) / 2 paths, each derived once
    (make-program :backend backend :store (exact-store) :rules *closure-rules*
                  :facts (loop for i from 0 below 12 collect (list 'edge i (1+ i))))
    (ok (eql (statistic backend :derived) 78))
    (ok (eql (statistic backend :kept) 78))))

(deftest statistics-count-the-facts-a-later-one-covers
  ;; Example 7.1 of Jaffar and Maher: each kept fact removes the one before it
  (let* ((backend (backend))
         (program (handler-bind ((constraint-logic-budget-exceeded (lambda (c) (declare (ignore c)) nil)))
                    (make-program :backend backend :store (exact-store)
                                  :rules '((rule (p ?y) :- (p ?x) (:where (= ?y (+ ?x 1)))))
                                  :facts '((:constrained (p ?x) (>= ?x 5)) (:constrained (p ?x) (<= ?x 5)))
                                  :budget 4))))
    (ok (eql (statistic backend :kept) 4))
    (ok (eql (statistic backend :subsumed) 4))
    (ok (eql (program-steps program) 4))
    (ok (>= (statistic backend :derived) 5))
    (ok (= 2 (length (program-facts program))))))

(deftest-parametrize statistics-add-up
    ((rules facts budget)
     :rows (list (list *panel-rules* *panel-facts* 0)
                 (list *closure-rules* '((edge 1 2) (edge 2 3) (edge 3 1) (edge 3 4)) 0)
                 (list '((rule (span ?x) :- (range ?lo ?hi) (:where (<= ?lo ?x) (<= ?x ?hi))))
                       '((range 2 5) (range 0 10) (range 8 12) (range 3 4) (range 11 12) (range -5 20)) 0)
                 (list '((rule (reach ?x ?t) :- (start ?x) (:where (>= ?t 0) (<= ?t 10)))
                         (rule (reach ?y ?t) :- (reach ?x ?t0) (edge ?x ?y ?d)
                          (:where (>= ?t (+ ?t0 ?d)) (<= ?t 10))))
                       '((start a) (edge a b 3) (edge b a 2) (edge b c 4) (edge c a 1) (edge a c 1)) 100)
                 (list '((rule (n ?y) :- (n ?x) (:where (= ?y (+ ?x 1)))))
                       '((n 0) (n 100)) 7)))
  ;; no base fact of these covers another, so: the model is the base facts and the kept ones, less the ones a
  ;; later fact covered
  (let* ((backend (backend))
         (program (handler-bind ((constraint-logic-budget-exceeded (lambda (c) (declare (ignore c)) nil)))
                    (make-program :backend backend :store (exact-store) :rules rules :facts facts
                                  :budget budget))))
    (ok (= (length (program-facts program))
           (- (+ (length (program-base-facts program)) (statistic backend :kept))
              (statistic backend :subsumed))))
    (ok (>= (statistic backend :derived) (statistic backend :kept)))
    (ok (<= (statistic backend :subsumed) (+ (length (program-base-facts program)) (statistic backend :kept))))
    ;; the steps are the kept facts of the budgeted relations
    (ok (<= (program-steps program) (statistic backend :kept)))))

(deftest statistics-are-of-the-last-evaluation
  (let* ((backend (backend))
         (program (make-program :backend backend :store (exact-store) :rules *closure-rules*
                                :facts '((edge 1 2) (edge 2 3) (edge 3 4)))))
    (ok (eql (statistic backend :kept) 6))
    (retract-fact program '(edge 3 4))
    ;; 0.2.0: the counts are of the write's own work. The retraction removes (edge 3 4) and the three paths
    ;; to 4 and brings nothing back. From nothing the remaining program takes 3 derivations and keeps 3; the
    ;; incremental prototype of the contract counted :rounds 0 :derived 0 :kept 0 :subsumed 0, :retracted 4.
    (ok (eql (statistic backend :kept) 0))
    (ok (< (statistic backend :derived) 3))
    (ok (= 5 (length (program-facts program))))
    ;; a write that is refused evaluates nothing
    (ok (signals (assert-fact program '(edge ?x 9) :where '((>= ?x 1) (<= ?x 0))) 'constraint-logic-syntax-error))
    (ok (eql (statistic backend :kept) 0))))

(deftest two-backends-do-not-share-statistics
  (let ((a (backend)) (b (backend)))
    (make-program :backend a :store (exact-store) :rules *closure-rules* :facts '((edge 1 2) (edge 2 3)))
    (make-program :backend b :store (exact-store) :rules *closure-rules* :facts '((edge 1 2)))
    (ok (eql (statistic a :kept) 3))
    (ok (eql (statistic b :kept) 1))))
