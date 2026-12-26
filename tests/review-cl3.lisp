(in-package #:constraint-logic-backend-datalog/tests)

;;; What the review of 0.3.0 found: a check of joins that never fired, tests of a body tried while their variable is
;;; still open, and two defects of the why-not of 0.2.0 that had no case.

(defun shared-interval-calls (count kinds)
  "The store calls of a join of two relations of COUNT intervals each on their one variable, declared by KINDS, and
the number of facts joined. Interval i is [10i, 10i+4], so each meets one of the other relation only."
  (let* ((store (conformance:make-counting-store :inner (exact-store)))
         (program (make-program
                   :backend (backend) :store store
                   :rules '((rule (meet ?a) :- (slot ?a) (window ?a)))
                   :facts (loop for i below count
                                for constraints = `(,@kinds (>= ?t ,(* 10 i)) (<= ?t ,(+ 4 (* 10 i))))
                                collect `(:constrained (slot ?t) ,@constraints)
                                collect `(:constrained (window ?t) ,@constraints)))))
    (values (conformance:counting-store-calls store)
            (length (program-facts program :relation 'meet)))))

;;; 0.2.0 asked 3 times for each interval of a relation, 144 for 48. A join that cuts nothing asks 48 * 48 times more.
;;; The bounds are the counts with the check, 144 and 576, and about 40 per cent: room for a question or two more for
;;; each interval, none for one for each pair.
(deftest-parametrize a-join-is-cut-by-the-bounds-of-a-shared-variable
    ((kinds bound) :ids ("real" "integer")
     ('() 200)
     ('((:integer ?t)) 800))
  (multiple-value-bind (calls joined) (shared-interval-calls 48 kinds)
    (ok (= 48 joined))
    (ok (<= calls bound))))

;;; A test of a body, a built-in or a negated atom, whose variable a chosen fact leaves open waits for the atom that
;;; gives it a number. There always is one: the protocol refuses a test with a variable that no atom surely binds. So
;;; the order of a body does not matter.

(defun orders-of (list)
  "Every order of the elements of LIST."
  (if (null list)
      (list '())
      (loop for element in list
            append (mapcar (lambda (rest) (cons element rest))
                           (orders-of (remove element list :test #'eq :count 1))))))

(defparameter *early-facts*
  '((:constrained (par ?u 1) (>= ?u 0) (<= ?u 2)) (edge b a 1) (edge d a 5) (edge e a 2) (ent c 2))
  "Beside the edges, one fact with a number left open. 1 and 2 lie in its interval, 5 does not.")

(defun early-rules (&rest body)
  "H with BODY, and above it the edges that have no H."
  `((rule (h ?k) :- ,@body)
    (rule (none ?k) :- (edge ?k ?u ?z) (not (h ?k)))))

(defun early-program (rules &optional (facts *early-facts*))
  (make-program :backend (backend) :store (exact-store) :rules rules :facts facts))

(defun early-model (program)
  "The nodes of H and those of NONE, each in model order."
  (flet ((nodes (relation)
           (mapcar (lambda (fact) (second (constrained-fact-pattern fact)))
                   (program-facts program :relation relation))))
    (list (nodes 'h) (nodes 'none))))

(deftest-parametrize the-order-of-a-body-does-not-change-the-model
    ((test expected) :ids ("true-of-every-number" "less" "negation")
     ('(<= ?z ?z) '((b e) (d)))
     ('(< ?z 2) '((b) (d e)))
     ('(not (ent c ?z)) '((b) (d e))))
  (let ((bodies (orders-of `((par ?z ?y) ,test (edge ?k a ?z)))))
    (ok (= 6 (length bodies)))
    (ok (equal '() (remove expected bodies
                           :key (lambda (body) (early-model (early-program (apply #'early-rules body))))
                           :test #'equal)))))

(deftest a-test-waits-for-the-last-of-its-variables
  ;; b: 1 < 2. d: 2 < 1 is false. e: 9 is no value of hi.
  (let ((bodies (orders-of '((lo ?z) (hi ?w) (< ?z ?w) (edge ?k ?z) (mark ?k ?w))))
        (facts '((:constrained (lo ?u) (>= ?u 0) (<= ?u 2)) (:constrained (hi ?u) (>= ?u 1) (<= ?u 3))
                 (edge b 1) (mark b 2) (edge d 2) (mark d 1) (edge e 0) (mark e 9))))
    (ok (= 120 (length bodies)))
    (ok (equal '() (remove '((h b)) bodies
                           :key (lambda (body)
                                  (mapcar #'constrained-fact-form
                                          (program-facts (early-program `((rule (h ?k) :- ,@body)) facts)
                                                         :relation 'h)))
                           :test #'equal)))))

(deftest-parametrize a-write-on-a-program-with-an-early-test
    ((write expected) :ids ("assert-an-edge" "assert-the-interval-again" "retract-an-edge" "retract-the-interval"
                            "assert-what-is-negated" "retract-what-is-negated")
     ('(:assert ((edge f a 0))) '((b f) (d e)))
     ('(:assert ((:constrained (par ?u 2) (>= ?u 4) (<= ?u 6)))) '((b d) (e)))
     ('(:retract ((edge b a 1))) '(() (d e)))
     ('(:retract ((:constrained (par ?u 1) (>= ?u 0) (<= ?u 2)))) '(() (b d e)))
     ('(:assert ((ent c 1))) '(() (b d e)))
     ('(:retract ((ent c 2))) '((b e) (d))))
  (let* ((program (early-program (early-rules '(par ?z ?y) '(not (ent c ?z)) '(edge ?k a ?z))))
         (before (program-facts program)))
    (ok (equal '((b) (d e)) (early-model program)))
    (apply #'update program write)
    (ok (eq :incremental (getf (datalog-backend-update-statistics (program-backend program)) :mode)))
    (ok (equal expected (early-model program)))
    (ok (equal '() (write-differences program before
                                      '((h b) (h d) (h e) (h f) (none b) (none d) (none e) (none f)))))))

(defun last-tests (rules)
  "RULES with the built-ins and the negated atoms of each body after its other literals."
  (flet ((test-p (literal)
           (member (first literal) '(not < <= > >= = /=))))
    (loop for (operator head arrow . body) in rules
          collect `(,operator ,head ,arrow ,@(remove-if #'test-p body) ,@(remove-if-not #'test-p body)))))

(defparameter *early-rules*
  '((rule (h ?k ?z) :- (par ?z) (< ?z 4) (not (ent ?z)) (edge ?k ?z))
    (rule (near ?k ?m) :- (par ?z) (par ?w) (/= ?z ?w) (<= ?z ?w) (edge ?k ?z) (edge ?m ?w))
    (rule (none ?k) :- (edge ?k ?z) (not (h ?k ?z)))
    (rule (alone ?k) :- (par ?z) (not (near ?k ?k)) (not (ent ?z)) (edge ?k ?z) (not (none ?k)))))

(defparameter *early-pool*
  '((:constrained (par ?u) (>= ?u 0) (<= ?u 2)) (:constrained (par ?u) (>= ?u 2) (<= ?u 5)) (par 3)
    (ent 1) (ent 2) (edge a 1) (edge a 3) (edge b 2) (edge c 0) (edge c 4) (edge d 1)))

(deftest-parametrize generated-writes-with-early-tests
    ((seed) :rows (loop for seed from 1 to 12 collect (list seed)))
  (multiple-value-bind (base sequence) (writes-from seed *early-pool* 6)
    (let ((program (early-program *early-rules* base)))
      (ok (equal '()
                 (loop for (asserted retracted) in sequence
                       for before = (program-facts program)
                       do (update program :assert asserted :retract retracted)
                       append (write-differences program before '((h a 1) (h c 4) (near a b) (none d) (alone a)))
                       unless (same-facts-p (program-facts program)
                                            (program-facts (early-program (last-tests *early-rules*)
                                                                          (program-base-facts program))))
                         collect :order))))))

(deftest a-proof-with-an-early-test-replays
  (let* ((body '((par ?z ?y) (<= ?z ?z) (not (ent c ?z)) (edge ?k a ?z)))
         (proof (explain (early-program (apply #'early-rules body)) '(h b)))
         (bindings (proof-bindings proof)))
    (ok (equal '((?k . b) (?z . 1) (?y . 1)) bindings))
    (ok (equal '((<= 1 1)) (proof-builtins proof)))
    (ok (equal '((ent c 1)) (proof-negated proof)))
    (ok (equal (sublis bindings '(h ?k)) (constrained-fact-pattern (proof-fact proof))))
    (ok (= 2 (length (proof-premises proof))))
    (ok (every (lambda (premise atom)
                 (fact-covers-p (proof-fact premise) (canonical (sublis bindings atom)) :store (exact-store)))
               (proof-premises proof) '((par ?z ?y) (edge ?k a ?z))))))

;;; The reasons by hand, the test second in the body. d: 5 passes the first test, and is not in the interval. e: 2 is
;;; in the interval, and fails the second and the third. zz has no edge, so nothing gives ?z a number and no test fails.
(deftest-parametrize the-why-not-of-a-rule-with-an-early-test
    ((test atom expected)
     ('(<= ?z ?z) '(h d) '(:constraints nil nil (((<= 5 2) :premise 0))))
     ('(< ?z 2) '(h d) '(:builtin (< ?z 2) 1 ()))
     ('(< ?z 2) '(h e) '(:builtin (< ?z 2) 1 ()))
     ('(not (ent c ?z)) '(h e) '(:negation (not (ent c ?z)) 1 ()))
     ('(<= ?z ?z) '(h zz) '(:no-match (edge ?k a ?z) 2 ()))
     ('(not (ent c ?z)) '(h zz) '(:no-match (edge ?k a ?z) 2 ())))
  (let* ((program (early-program (early-rules '(par ?z ?y) test '(edge ?k a ?z))))
         (reasons (why-not-reasons (why-not program atom))))
    (ok (= 1 (length reasons)))
    (ok (equal expected
               (let ((reason (first reasons)))
                 (list (reason-kind reason) (reason-literal reason) (reason-index reason)
                       (loop for (constraint kind index) in (reason-core reason)
                             collect (list constraint kind index))))))))

(deftest-parametrize a-test-that-can-stay-open-is-refused
    ((test feature)
     ('(<= ?z ?z) :constraint-builtin)
     ('(not (ent c ?z)) :constraint-negation))
  (ok (eq feature
          (handler-case (progn (early-program (early-rules '(par ?z ?y) test '(edge ?k a ?u))) nil)
            (constraint-logic-unsupported (condition)
              (constraint-logic-unsupported-feature condition))))))

;;; The core of a reason with kinds. In 0.2.0 a kind that fails over a constant gave a core of nothing, and a core the
;;; store left open was reported as :INCOMPLETE on a complete program.

(defun core-data (program atom)
  "The kind and the core of the only reason of the why-not of ATOM, each entry (constraint :rule i) or (constraint
:premise j); and DECIDED-P."
  (multiple-value-bind (why-not decided-p) (why-not program atom)
    (values (when why-not
              (destructuring-bind (reason) (why-not-reasons why-not)
                (cons (reason-kind reason)
                      (loop for (constraint kind index) in (reason-core reason)
                            collect (list constraint kind index)))))
            decided-p)))

;;; By hand: 5/2 is no integer and 2 is no Boolean, and the other constraints hold for them.
(deftest-parametrize a-kind-that-fails-over-a-constant-is-the-core
    ((rule facts atom core) :ids ("integer" "boolean" "second-of-two" "of-a-premise")
     ('(rule (p ?x) :- (v ?x) (:where (:integer ?x) (>= ?x 0)))
      '((v 5/2)) '(p 5/2) '((:integer 5/2) :rule 0))
     ('(rule (p ?x) :- (v ?x) (:where (:boolean ?x)))
      '((v 2)) '(p 2) '((:boolean 2) :rule 0))
     ('(rule (p ?x ?y) :- (v ?x) (w ?y) (:where (:integer ?x) (:integer ?y) (>= ?x 0)))
      '((v 1) (w 5/2)) '(p 1 5/2) '((:integer 5/2) :rule 1))
     ('(rule (h ?k) :- (tag ?k) (slot ?n) (v ?n))
      '((tag x) (:constrained (slot ?u) (:integer ?u) (>= ?u 0) (<= ?u 9)) (v 5/2)) '(h x)
      '((:integer 5/2) :premise 1)))
  (multiple-value-bind (reason decided-p) (core-data (early-program (list rule) facts) atom)
    (ok decided-p)
    (ok (equal (list :constraints core) reason))))

(defun call-with-store-answers (answers function)
  "The values of FUNCTION as a list, and the reasons of the budget signals it gave: each takes one of ANSWERS, and one
after the last is left."
  (let ((signals '()))
    (values (multiple-value-list
             (handler-bind ((constraint-logic-budget-exceeded
                              (lambda (condition)
                                (push (constraint-logic-budget-exceeded-reason condition) signals)
                                (when answers
                                  (store-value (pop answers) condition)))))
               (funcall function)))
            (reverse signals))))

;;; By hand: 2t = 1 has no integer t, and either bound alone has one. To see it takes a search, which a store budget of
;;; 0 does not allow.
(deftest-parametrize a-core-the-store-leaves-open-is-not-decided
    ((answers expected) :ids ("left" "answered")
     ('() '(nil nil))
     ('(1000) '((:constraints ((>= (* 2 ?t) 1) :rule 1) ((<= (* 2 ?t) 1) :rule 2) ((:integer ?t) :rule 0)) t)))
  (let* ((store (conformance:make-counting-store :inner (exact-store)))
         (program (make-program :backend (backend) :store store
                                :rules '((rule (fits ?w) :- (window ?w ?lo ?hi)
                                               (:where (:integer ?t) (>= (* 2 ?t) ?lo) (<= (* 2 ?t) ?hi))))
                                :facts '((window a 1 1)))))
    (ok (program-complete-p program))
    (setf (conformance:counting-store-budget store) 0)
    (multiple-value-bind (values signals)
        (call-with-store-answers answers (lambda () (core-data program '(fits a))))
      (ok (equal expected values))
      (ok (equal '(:store) signals)))))

;;; By hand: 2y = 1 gives y = 1/2, and y = x + 1 then x = -1/2, which is no integer. Without the equality y is any
;;; number; without a bound y = 0 or y = 1 will do. So all three rows, and the one kind declared, that of x.
(deftest a-core-can-rest-on-an-equality-that-makes-a-variable-an-integer
  (let ((program (early-program '((rule (fits ?w) :- (window ?w ?lo ?hi)
                                        (:where (:integer ?x) (= ?y (+ ?x 1)) (>= (* 2 ?y) ?lo) (<= (* 2 ?y) ?hi))))
                                '((window a 1 1) (window b 1 2)))))
    (ok (equal '((fits b)) (mapcar #'constrained-fact-form (program-facts program :relation 'fits))))
    (ok (equal '(:constraints ((= ?y (+ ?x 1)) :rule 1) ((>= (* 2 ?y) 1) :rule 2) ((<= (* 2 ?y) 1) :rule 3)
                 ((:integer ?x) :rule 0))
               (core-data program '(fits a))))))
