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
