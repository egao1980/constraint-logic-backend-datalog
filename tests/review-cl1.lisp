(in-package #:constraint-logic-backend-datalog/tests)

;;; What the reviews of 0.2.0 found: a stopped update keeps every base fact, a why-not does not depend on the
;;; writes before it, a premise is never missing, and rules that compare strings under updates. A program is
;;; compared with one made from nothing on the same rules and base facts.

(defun from-nothing (program &key (budget 2000))
  "The program with the rules and the base facts of PROGRAM, made from nothing; budget signals are declined."
  (call-declining
   (lambda ()
     (make-program :backend (backend) :store (exact-store) :rules (mapcar #'rule-form (program-rules program))
                   :facts (program-base-facts program) :budget budget))))

(defun canonical (pattern &rest constraints)
  (values (canonical-fact pattern constraints :store (exact-store))))

(defun covered-by-some-p (fact facts store)
  (some (lambda (general) (fact-covers-p general fact :store store)) facts))

(defun missing-base-facts (program)
  "The forms of the base facts of PROGRAM that no fact of its model covers."
  (let ((store (exact-store)) (facts (program-facts program)))
    (loop for fact in (program-base-facts program)
          unless (covered-by-some-p fact facts store)
            collect (constrained-fact-form fact))))

(defun missing-premises (program)
  "The forms of the premises, anywhere in the proofs of the facts of PROGRAM, that no fact of its model covers."
  (let ((store (exact-store)) (facts (program-facts program)) (seen '()) (missing '()))
    (labels ((walk (proof)
               (dolist (premise (proof-premises proof))
                 (unless (member premise seen :test #'eq)
                   (push premise seen)
                   (unless (covered-by-some-p (proof-fact premise) facts store)
                     (push (constrained-fact-form (proof-fact premise)) missing))
                   (walk premise)))))
      (dolist (fact facts missing)
        (walk (explain program fact))))))

(defun same-facts-p (facts others)
  (and (= (length facts) (length others))
       (every #'constrained-fact= facts others)))

(defun stopped-defects (program before)
  "The laws a stopped write on PROGRAM, whose model was BEFORE, breaks, the one about base facts aside."
  (let ((store (exact-store))
        (facts (program-facts program))
        (full (program-facts (from-nothing program))))
    (append (unless (every (lambda (fact) (covered-by-some-p fact full store)) facts)
              '(:a-fact-does-not-hold))
            (when (loop for fact in facts
                          thereis (covered-by-some-p fact (remove fact facts) store))
              '(:a-fact-covers-another))
            (when (missing-premises program)
              '(:a-premise-is-missing))
            (unless (same-facts-p facts (apply-delta before (program-delta program)))
              '(:delta)))))

(defun why-not-data (program atom)
  "The why-not of ATOM as lists, a fact in a core as its place in the model; :HOLDS when ATOM holds."
  (let ((why-not (why-not program atom))
        (facts (program-facts program)))
    (if (null why-not)
        :holds
        (loop for reason in (why-not-reasons why-not)
              collect (list (rule-form (reason-rule reason)) (reason-kind reason) (reason-literal reason)
                            (reason-index reason)
                            (loop for (constraint . origin) in (reason-core reason)
                                  collect (cons constraint
                                                (if (eq (first origin) :premise)
                                                    (list :premise (second origin)
                                                          (position (third origin) facts :test #'constrained-fact=))
                                                    origin))))))))

(defun write-differences (program before atoms)
  "Where PROGRAM, whose model was BEFORE the last write, differs from the same program made from nothing: the
model, the delta, the why-not of one of ATOMS."
  (let ((oracle (from-nothing program)))
    (append (unless (and (program-complete-p program) (program-complete-p oracle)) '(:not-complete))
            (unless (same-facts-p (program-facts program) (program-facts oracle)) '(:model))
            (unless (same-facts-p (program-facts oracle) (apply-delta before (program-delta program))) '(:delta))
            (loop for atom in atoms
                  unless (equal (why-not-data program atom) (why-not-data oracle atom))
                    collect (list :why-not atom)))))

;;; Generated sequences of writes

(defun numbers-from (seed)
  "A function of N that returns the next number below N of a sequence fixed by SEED."
  (let ((state (+ 104729 (* 7919 seed))))
    (lambda (n)
      (setf state (mod (+ (* state 1103515245) 12345) 2147483648))
      (mod (floor state 65536) n))))

(defun some-of (next list count)
  "COUNT elements of LIST, or all, picked by NEXT."
  (loop repeat (min count (length list))
        for picked = (nth (funcall next (length list)) list)
        collect picked
        do (setf list (remove picked list :test #'equal))))

(defun writes-from (seed pool count)
  "The base facts of a program and COUNT writes on it, (asserted retracted), all fact forms of POOL."
  (let* ((next (numbers-from seed))
         (base (some-of next pool (floor (length pool) 2))))
    (values base
            (let ((base base))
              (loop repeat count
                    collect (let ((retracted (some-of next base (funcall next 3)))
                                  (asserted (some-of next (set-difference pool base :test #'equal)
                                                     (1+ (funcall next 2)))))
                              (setf base (append (set-difference base retracted :test #'equal) asserted))
                              (list asserted retracted)))))))

(defun generated-differences (seed rules pool atoms &key (writes 8))
  "The WRITE-DIFFERENCES of the sequence of SEED, each with the number of its write."
  (multiple-value-bind (base sequence) (writes-from seed pool writes)
    (let ((program (make-program :backend (backend) :store (exact-store) :rules rules :facts base)))
      (loop for (asserted retracted) in sequence
            for number from 0
            for before = (program-facts program)
            do (update program :assert asserted :retract retracted)
            append (loop for difference in (write-differences program before atoms)
                         collect (cons number difference))))))

;;; A stopped update has every base fact, as a stopped evaluation has.

(deftest an-asserted-fact-above-the-stop-is-in-the-model
  (let* ((f1 '(:constrained (q ?x ?y) (<= (+ ?x ?y) 5)))
         (f2 '(:constrained (q ?x ?y) (>= (+ ?x ?y) 7)))
         (program (make-program :backend (backend) :store (exact-store) :facts (list f1)
                                :rules '((rule (n ?x) :- (start ?x))
                                         (rule (n ?x) :- (n ?y) (:where (= ?x (+ ?y 1))))
                                         (rule (big) :- (n 100))
                                         (rule (q ?x ?y) :- (m ?x ?y) (not (big))))))
         (before (program-facts program)))
    (call-declining (lambda () (update program :assert (list '(start 0) f2) :budget 3)))
    (ok (null (program-complete-p program)))
    (ok (equal (multiple-value-list (holds-p program '(q 4 4))) '(t t)))
    (ok (null (why-not program '(q 4 4))))
    (ok (= 2 (length (query program '(q ?a ?b)))))
    (ok (find (canonical '(q ?x ?y) '(>= (+ ?x ?y) 7)) (delta-added (program-delta program)) :test #'constrained-fact=))
    (ok (equal (missing-base-facts program) '()))
    (ok (equal (stopped-defects program before) '()))))

(deftest an-asserted-fact-that-overlaps-another-is-in-the-stopped-model
  (let* ((program (make-program :backend (backend) :store (exact-store)
                                :rules '((rule (n ?b ?y) :- (n ?b ?x) (lim ?b ?m)
                                          (:where (= ?y (+ ?x 1)) (<= ?y ?m)))
                                         (rule (iv ?x) :- (w ?x) (not (n zz 99))))
                                :facts '((n b 0) (lim a 5) (:constrained (iv ?x) (>= ?x 0) (<= ?x 5)))))
         (before (program-facts program)))
    (call-declining (lambda ()
                      (update program :assert '((lim b 5) (:constrained (iv ?x) (>= ?x 3))) :budget 2)))
    (ok (null (program-complete-p program)))
    (ok (eql 2 (program-steps program)))
    (ok (equal (multiple-value-list (holds-p program '(iv 7))) '(t t)))
    (ok (same-facts-p (program-facts program) (program-facts (from-nothing program :budget 2))))
    (ok (equal (stopped-defects program before) '()))))

(deftest a-base-fact-a-lost-fact-covered-is-in-the-stopped-model
  ;; (iv ?x) 0..10 is derived and covers the base fact 3..5 until its ground is retracted; the write stops in the
  ;; stratum below. The base fact comes back beside an overlapping one.
  (let* ((program (make-program :backend (backend) :store (exact-store)
                                :rules '((rule (n ?y) :- (n ?x) (lim ?m) (:where (= ?y (+ ?x 1)) (<= ?y ?m)))
                                         (rule (iv ?x) :- (wide ?l ?u) (not (n 99))
                                          (:where (<= ?l ?x) (<= ?x ?u))))
                                :facts '((n 0) (wide 0 10) (:constrained (iv ?x) (>= ?x 3) (<= ?x 5))
                                         (:constrained (iv ?x) (>= ?x 4)))))
         (before (program-facts program)))
    (ok (= 2 (length (program-facts program :relation 'iv))))
    (call-declining (lambda () (update program :assert '((lim 5)) :retract '((wide 0 10)) :budget 2)))
    (ok (null (program-complete-p program)))
    (ok (equal (multiple-value-list (holds-p program '(iv 3))) '(t t)))
    (ok (equal (missing-base-facts program) '()))
    (ok (equal (stopped-defects program before) '()))))

(deftest a-write-stopped-at-the-size-limit-keeps-its-asserted-facts
  (let* ((program (make-program :backend (backend) :store (exact-store)
                                :rules '((rule (big ?y) :- (small ?x) (:where (= ?y (* 1000 ?x))))
                                         (rule (q ?x ?y) :- (m ?x ?y) (not (big 1))))
                                :facts '((:constrained (q ?x ?y) (<= (+ ?x ?y) 5)))))
         (before (program-facts program)))
    (let ((*constraint-logic-size-limit* 4))
      (call-declining
       (lambda () (update program :assert '((small 3) (:constrained (q ?x ?y) (>= (+ ?x ?y) 7)))))))
    (ok (null (program-complete-p program)))
    (ok (equal (multiple-value-list (holds-p program '(q 4 4))) '(t t)))
    (ok (equal (missing-base-facts program) '()))
    (ok (equal (stopped-defects program before) '()))))

(defparameter *stop-rules*
  '((rule (n ?x) :- (start ?x))
    (rule (n ?y) :- (n ?x) (lim ?k) (:where (= ?y (+ ?x 1)) (<= ?y ?k)))
    (rule (iv ?x) :- (wide ?l ?u) (:where (<= ?l ?x) (<= ?x ?u)))
    (rule (iv ?y) :- (iv ?x) (shift ?d) (:where (= ?y (+ ?x ?d)) (<= ?y 12)))
    (rule (up ?x) :- (iv ?x) (not (n 6)))
    (rule (tri ?x ?y) :- (up ?x) (up ?y) (:where (<= (+ ?x ?y) 6))))
  "Counting, intervals that move, and above them a negation and facts whose covering no bound decides.")

(defparameter *stop-pool*
  '((start 0) (start 3) (lim 4) (lim 7) (wide 0 4) (wide 2 8) (shift 3) (shift 5)
    (:constrained (iv ?x) (>= ?x 1) (<= ?x 3)) (:constrained (iv ?x) (>= ?x 3) (<= ?x 9))
    (:constrained (up ?x) (>= ?x 0) (<= ?x 2)) (:constrained (up ?x) (>= ?x 1)) (up 20)
    (:constrained (tri ?x ?y) (<= (+ ?x ?y) 5)) (:constrained (tri ?x ?y) (>= (+ ?x ?y) 7))
    (:constrained (tri ?x ?y) (>= ?x 0) (>= ?y 0) (<= (+ ?x ?y) 4)) (tri 1 1)))

(defun step-stop-defects (seed)
  "For each write of the sequence of SEED and each step budget that stops it: the base facts that hold are those
of MAKE-PROGRAM stopped at the budget, so all of them, and the laws of a stopped write hold. Second value: the
number of stops."
  (multiple-value-bind (base sequence) (writes-from seed *stop-pool* 4)
    (let ((program (make-program :backend (backend) :store (exact-store) :rules *stop-rules* :facts base))
          (defects '())
          (stops 0))
      (loop for (asserted retracted) in sequence
            do (loop for budget from 0
                     for copy = (from-nothing program)
                     for before = (program-facts copy)
                     do (call-declining (lambda ()
                                          (update copy :assert asserted :retract retracted :budget budget)))
                     until (program-complete-p copy)
                     do (incf stops)
                        (let ((missing (missing-base-facts copy))
                              (broken (stopped-defects copy before)))
                          (when (or broken
                                    (not (equal missing (missing-base-facts (from-nothing copy :budget budget)))))
                            (push (list :budget budget :missing missing :broken broken) defects))))
               (update program :assert asserted :retract retracted))
      (values defects stops))))

(deftest-parametrize stopped-writes-have-the-base-facts-of-a-stopped-evaluation
    ((seed) :rows (loop for seed from 1 to 12 collect (list seed)))
  (multiple-value-bind (defects stops) (step-stop-defects seed)
    (ok (plusp stops))
    (ok (equal defects '()))))

;;; The same when the store leaves a question open.

(defun open-against-a-base-fact-p (program form store)
  "Does STORE leave open whether the base fact FORM of PROGRAM covers, or is covered by, another one?"
  (let ((fact (find form (program-base-facts program) :key #'constrained-fact-form :test #'equal)))
    (flet ((open-p (general specific)
             (not (nth-value 1 (fact-covers-p general specific :store store)))))
      (some (lambda (other)
              (and (not (eq other fact))
                   (equal (first (constrained-fact-pattern other)) (first (constrained-fact-pattern fact)))
                   (or (open-p other fact) (open-p fact other))))
            (program-base-facts program)))))

(defun call-answering (n function)
  "Call FUNCTION with the first N budget signals answered and the others left. Second value: how many came."
  (let ((seen 0))
    (values (handler-bind ((constraint-logic-budget-exceeded
                             (lambda (condition)
                               (incf seen)
                               (when (<= seen n)
                                 (store-value 100000 condition)))))
              (funcall function))
            seen)))

(defun store-stop-defects (seed)
  "For each write of the sequence of SEED on a store that decides nothing alone, with the first N of its signals
answered, for every N that stops it: a base fact that does not hold is one the store leaves open against another
base fact, and the laws of a stopped write hold. Second value: the number of stops."
  (multiple-value-bind (base sequence) (writes-from seed *stop-pool* 2)
    (let ((program (make-program :backend (backend) :store (exact-store) :rules *stop-rules* :facts base))
          (defects '())
          (stops 0))
      (loop for (asserted retracted) in sequence
            do (loop for n from 0
                     for store = (conformance:make-counting-store)
                     for copy = (make-program :backend (backend) :store store :rules *stop-rules*
                                              :facts (program-base-facts program))
                     for before = (program-facts copy)
                     for read-p = (progn
                                     (setf (conformance:counting-store-budget store) 0)
                                     (handler-case
                                         (call-answering n (lambda ()
                                                             (update copy :assert asserted :retract retracted)
                                                             t))
                                       ;; the protocol could not read a fact: no write
                                       (constraint-logic-undecided () nil)))
                     until (and read-p (program-complete-p copy))
                     do (when read-p
                          (incf stops)
                          (let ((lost (remove-if (lambda (form) (open-against-a-base-fact-p copy form store))
                                                 (missing-base-facts copy))))
                            (setf (conformance:counting-store-budget store) nil)
                            (let ((broken (stopped-defects copy before)))
                              (when (or lost broken)
                                (push (list :answered n :lost lost :broken broken) defects))))))
               (update program :assert asserted :retract retracted))
      (values defects stops))))

(deftest-parametrize a-store-stop-loses-only-base-facts-left-open-against-each-other
    ((seed) :rows (loop for seed from 1 to 6 collect (list seed)))
  (multiple-value-bind (defects stops) (store-stop-defects seed)
    (ok (plusp stops))
    (ok (equal defects '()))))

(defun update-undecided (rules facts asserted)
  "The program of RULES and FACTS after the canonical facts ASSERTED were added on a store that decides nothing,
every signal about a covering left. A fact without a constraint is read without the store."
  (let* ((store (conformance:make-counting-store))
         (program (make-program :backend (backend) :store store :rules rules :facts facts))
         (read 0))
    (setf (conformance:counting-store-budget store) 0)
    ;; the signals of reading the facts come first: answer as few as let the write begin
    (loop until (handler-case (call-answering read (lambda () (update program :assert asserted) t))
                  (constraint-logic-undecided () nil))
          do (incf read))
    (setf (conformance:counting-store-budget store) nil)
    program))

(deftest a-base-fact-goes-before-the-derived-facts-it-is-open-against
  ;; Whether tri <= 5 and the derived tri <= 6 cover each other stays open. The base fact is kept, as an evaluation
  ;; from nothing loads it first; the derived facts of its stratum are given up. The strata below keep theirs.
  (let ((program (update-undecided '((rule (up ?x) :- (iv ?x))
                                     (rule (tri ?x ?y) :- (up ?x) (up ?y) (not (off a)) (:where (<= (+ ?x ?y) 6))))
                                   '((:constrained (iv ?x) (>= ?x 0) (<= ?x 9)))
                                   '((:constrained (tri ?x ?y) (<= (+ ?x ?y) 5))))))
    (ok (null (program-complete-p program)))
    (ok (equal (missing-base-facts program) '()))
    (ok (same-facts-p (program-facts program :relation 'tri) (list (canonical '(tri ?x ?y) '(<= (+ ?x ?y) 5)))))))

(deftest a-base-fact-open-against-another-base-fact-is-left-out
  ;; Nobody says whether one of two base facts covers the other: the one that was there stays, the other is not in
  ;; the model, and the program is not complete. An evaluation from nothing stops there too.
  (let ((program (update-undecided '((rule (seen ?x) :- (mark ?x)))
                                   '((mark a) (:constrained (tri ?x ?y) (<= (+ ?x ?y) 6)))
                                   '((:constrained (tri ?x ?y) (<= (+ ?x ?y) 7))))))
    (ok (null (program-complete-p program)))
    (ok (equal (missing-base-facts program)
               (list (constrained-fact-form (canonical '(tri ?x ?y) '(<= (+ ?x ?y) 7))))))
    (ok (same-facts-p (program-facts program :relation 'tri) (list (canonical '(tri ?x ?y) '(<= (+ ?x ?y) 6)))))
    (ok (holds-p program '(mark a)))
    ;; the next write is evaluated from nothing and has both
    (update program :assert '((mark b)))
    (ok (program-complete-p program))
    (ok (equal (missing-base-facts program) '()))))

;;; Every premise of a fact of a stopped model, or a fact that covers it, is in the model.

(deftest a-stopped-update-keeps-no-fact-without-its-premises
  ;; (r ?y) 22..23 rests on (r ?x) 2..3, which (r ?x) 0..10 covered; the retraction takes that one away.
  (let ((rules '((rule (r ?x) :- (a ?x))
                 (rule (r2 ?x) :- (b ?x) (r ?z))
                 (rule (r ?x) :- (r2 ?x))
                 (rule (r ?y) :- (r ?x) (sh ?d) (:where (= ?y (+ ?x ?d)) (>= ?x 2) (<= ?x 3)))))
        (facts '((:constrained (a ?x) (>= ?x 2) (<= ?x 3)) (:constrained (b ?x) (>= ?x 0) (<= ?x 10)) (sh 20)))
        (stops 0))
    (loop for n from 1
          for store = (conformance:make-counting-store)
          for program = (make-program :backend (backend) :store store :rules rules :facts facts)
          do (setf (conformance:counting-store-budget store) 0)
             (call-answering n (lambda () (update program :retract (list (second facts)))))
             (setf (conformance:counting-store-budget store) nil)
          until (program-complete-p program)
          do (incf stops)
             (ok (equal (missing-premises program) '())))
    (ok (plusp stops))))

;;; The why-not after writes is the why-not from nothing.

(deftest a-core-does-not-depend-on-the-writes-before
  (let* ((wide '(:constrained (iv ?x) (>= ?x 5)))
         (program (make-program :backend (backend) :store (exact-store)
                                :rules '((rule (half ?x) :- (iv ?y) (:where (= (* 2 ?x) ?y))))
                                :facts (list '(iv 6) wide '(:constrained (iv ?x) (>= ?x -5/2) (<= ?x 1/2))))))
    (update program :retract (list wide))
    ;; (iv 6) had been covered; it is the first fact of the model
    (ok (equal (reason-core (first (why-not-reasons (why-not program '(half 4)))))
               '(((= (* 2 4) 6) :rule 0))))
    (ok (equal (why-not-data program '(half 4)) (why-not-data (from-nothing program) '(half 4))))))

(deftest a-core-does-not-depend-on-the-order-of-the-facts
  (let ((rules '((rule (half ?x) :- (iv ?y) (:where (= (* 2 ?x) ?y)))))
        (facts '((iv 6) (iv 2) (:constrained (iv ?x) (>= ?x 20)) (:constrained (iv ?x) (>= ?x -5/2) (<= ?x 1/2)))))
    (flet ((data (facts)
             (why-not-data (make-program :backend (backend) :store (exact-store) :rules rules :facts facts)
                           '(half 4))))
      (ok (equal (data facts) (data (reverse facts)))))))

(deftest whether-a-why-not-is-decided-does-not-depend-on-the-order-of-the-facts
  ;; The negated atom is asked about against both facts of tri; the first question is answered, the next is not.
  (let ((rules '((rule (good ?x) :- (c ?x) (not (tri 1 1)))))
        (facts '((c a) (:constrained (tri ?x ?y) (<= (+ ?x ?y) 5)) (:constrained (tri ?x ?y) (>= (+ ?x ?y) 7)))))
    (flet ((decided-p (facts)
             (let* ((store (conformance:make-counting-store))
                    (program (make-program :backend (backend) :store store :rules rules :facts facts)))
               (setf (conformance:counting-store-budget store) 0)
               (values (call-answering 1 (lambda () (nth-value 1 (why-not program '(good a))))))))
           (questions (facts)
             (let* ((store (conformance:make-counting-store))
                    (program (make-program :backend (backend) :store store :rules rules :facts facts))
                    (before (conformance:counting-store-calls store)))
               (why-not program '(good a))
               (- (conformance:counting-store-calls store) before))))
      (ok (equal (decided-p facts) (decided-p (reverse facts))))
      (ok (= (questions facts) (questions (reverse facts)))))))

(defparameter *core-rules*
  '((rule (half ?x) :- (iv ?y) (:where (= (* 2 ?x) ?y)))
    (rule (sum ?z) :- (iv ?x) (jv ?y) (:where (= ?z (+ ?x ?y))))
    (rule (near ?x) :- (iv ?x) (jv ?y) (:where (<= ?x ?y) (>= (+ ?x 1) ?y)))
    (rule (pair ?x) :- (tri ?x ?y) (iv ?y))
    (rule (iv ?y) :- (jv ?x) (step ?d) (:where (= ?y (+ ?x ?d))))))

(defparameter *core-pool*
  '((iv 6) (iv 2) (:constrained (iv ?x) (>= ?x 5)) (:constrained (iv ?x) (>= ?x -5/2) (<= ?x 1/2))
    (jv 1) (jv 9) (:constrained (jv ?x) (>= ?x 0) (<= ?x 2)) (:constrained (jv ?y) (>= ?y 8) (<= ?y 10))
    (:constrained (tri ?x ?y) (<= (+ ?x ?y) 5)) (:constrained (tri ?x ?y) (>= ?x 2) (<= ?y ?x)) (tri 3 6)
    (:constrained (tri 4 ?y) (>= ?y 1)) (step 1) (step -4)))

(deftest-parametrize generated-why-nots-do-not-depend-on-the-writes
    ((seed) :rows (loop for seed from 1 to 15 collect (list seed)))
  (ok (equal '()
             (generated-differences seed *core-rules* *core-pool*
                                    (loop for relation in '(half sum near pair iv)
                                          append (loop for x in '(-3 0 1 3 4 7 25/2 30)
                                                       collect (list relation x)))))))

;;; Strings are ordered by the built-ins.

(defparameter *string-rules*
  '((rule (before ?x ?y) :- (name ?x) (name ?y) (< ?x ?y))
    (rule (up-to ?x ?y) :- (name ?x) (bar ?y) (<= ?x ?y))
    (rule (after ?x) :- (name ?x) (bar ?y) (> ?x ?y))
    (rule (from ?x) :- (name ?x) (bar ?y) (>= ?x ?y))
    (rule (reach ?x) :- (name ?x) (not (after ?x)))
    (rule (first-name ?x) :- (name ?x) (not (later ?x)))
    (rule (later ?y) :- (before ?x ?y))
    (rule (room ?x ?w) :- (reach ?x) (width ?x ?w) (<= ?x "m") (:where (<= ?w 8))))
  "The four comparisons, also below a negation and beside a constraint.")

(defparameter *string-pool*
  '((name "ab") (name "b") (name "B") (name "abc") (name "z") (name 3) (name 10) (bar "b") (bar "aa") (bar 5)
    (:constrained (width "b" ?w) (>= ?w 2)) (:constrained (width "abc" ?w) (<= ?w 20)) (width "z" 1)))

(defparameter *string-atoms*
  (append (loop for relation in '(after from reach first-name later)
                append (loop for name in '("ab" "abc" "b" "B" "z" 3 10)
                             collect (list relation name)))
          '((before "ab" "b") (before "b" "ab") (before "B" "b") (before 3 10) (before 10 3) (before 3 "b")
            (up-to "b" "b") (up-to "z" "b") (up-to 3 5) (room "b" 3) (room "b" 9) (room "z" 1) (room "abc" 8))))

(deftest strings-are-compared-under-updates
  (let ((program (make-program :backend (backend) :store (exact-store) :rules *string-rules*
                               :facts '((name "ab") (name "b") (bar "b") (width "b" 3)))))
    (flet ((written (asserted retracted)
             (let ((before (program-facts program)))
               (update program :assert asserted :retract retracted)
               (ok (equal (datalog-backend-update-statistics (program-backend program))
                          (list :mode :incremental
                                :retracted (length (delta-removed (program-delta program))))))
               (ok (equal '() (write-differences program before *string-atoms*)))))
           (names (relation)
             (mapcar (lambda (fact) (second (constrained-fact-pattern fact)))
                     (program-facts program :relation relation))))
      (ok (holds-p program '(before "ab" "b")))
      (ok (holds-p program '(up-to "b" "b")))
      (ok (equal (names 'first-name) '("ab")))
      ;; upper case comes before lower case, and a prefix before the longer string
      (written '((name "B") (name "abc")) '())
      (ok (equal (names 'first-name) '("B")))
      (ok (holds-p program '(before "ab" "abc")))
      ;; a lower bar: what was not after it is
      (written '((bar "aa")) '())
      (ok (equal (names 'reach) '("B")))
      (ok (null (program-facts program :relation 'room)))
      ;; and back
      (written '() '((bar "aa") (name "B")))
      (ok (equal (names 'first-name) '("ab")))
      (ok (holds-p program '(room "b" 3)))
      ;; a string and a number are not ordered
      (written '((name 3)) '())
      (ok (not (holds-p program '(before 3 "ab"))))
      (ok (not (holds-p program '(before "ab" 3)))))))

(deftest-parametrize generated-writes-that-compare-strings
    ((seed) :rows (loop for seed from 1 to 15 collect (list seed)))
  (ok (equal '() (generated-differences seed *string-rules* *string-pool* *string-atoms*))))
