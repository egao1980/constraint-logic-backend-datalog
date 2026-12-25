(in-package #:constraint-logic-backend-datalog/tests)

;;; What the independent review of 0.1.0 found, as far as it is this backend's own: its statistics when an
;;; evaluation stops, and the protocol it needs. What a program means is in the conformance suite
;;; (tests/conformance/review.lisp of constraint-logic-protocol).

(defparameter *squaring-rule*
  '(rule (p ?x ?y) :- (p ?x ?z) (p ?z ?y)))

(defparameter *squaring-facts*
  ;; c*x <= y with c = 2; each step squares c, and each fact covers the one before
  '((:constrained (p ?x ?y) (<= (* 2 ?x) ?y) (<= ?x 0) (<= ?y 0))))

(defun squaring-program (backend &rest keys)
  "The squaring program on BACKEND, every budget signal declined."
  (handler-bind ((constraint-logic-budget-exceeded (lambda (c) (declare (ignore c)) nil)))
    (apply #'make-program :backend backend :store (exact-store)
                          :rules (list *squaring-rule*) :facts *squaring-facts* keys)))

(deftest the-backend-needs-the-protocol-0-1-1
  (ok (member '(:version "constraint-logic-protocol" "0.1.1")
              (asdf:system-depends-on (asdf:find-system "constraint-logic-backend-datalog"))
              :test #'equal))
  (ok (asdf:version-satisfies (asdf:find-system "constraint-logic-protocol") "0.1.1")))

(deftest statistics-of-an-evaluation-the-size-limit-stops
  ;; the fact that is too large is derived and not kept: it is no step and removes nothing
  (let* ((backend (backend))
         (program (squaring-program backend))
         (kept (statistic backend :kept)))
    (ok (null (program-complete-p program)))
    (ok (< 0 kept 12))
    (ok (eql (program-steps program) kept))
    (ok (eql (statistic backend :derived) (1+ kept)))
    (ok (eql (statistic backend :subsumed) kept))
    (ok (= 1 (length (program-facts program))))
    (ok (<= (fact-size (first (program-facts program))) *constraint-logic-size-limit*))))

(deftest statistics-of-an-evaluation-the-step-budget-stops
  ;; the facts the new fact covers are found before it is charged and removed only when it is kept
  (let* ((*constraint-logic-size-limit* nil)
         (backend (backend))
         (program (squaring-program backend :budget 5)))
    (ok (null (program-complete-p program)))
    (ok (eql (program-steps program) 5))
    (ok (eql (statistic backend :kept) 5))
    (ok (eql (statistic backend :derived) 6))
    (ok (eql (statistic backend :subsumed) 5))
    (ok (= 1 (length (program-facts program))))))

(deftest a-larger-size-limit-is-for-the-rest-of-the-evaluation
  (let* ((backend (backend))
         (signals '())
         (program (handler-bind ((constraint-logic-budget-exceeded
                                   (lambda (c)
                                     (push (list (constraint-logic-budget-exceeded-reason c)
                                                 (constraint-logic-budget-exceeded-budget c))
                                           signals)
                                     (when (= (length signals) 1)
                                       (store-value 3000 c)))))
                    (make-program :backend backend :store (exact-store)
                                  :rules (list *squaring-rule*) :facts *squaring-facts*))))
    (ok (equal (reverse signals) '((:size 1024) (:size 3000))))
    ;; the fact that was too large for 1024 bits was kept under the new limit, and counted once
    (ok (eql (statistic backend :kept) (program-steps program)))
    (ok (eql (statistic backend :derived) (1+ (statistic backend :kept))))
    (ok (< 1024 (fact-size (first (program-facts program))) 3001))
    ;; the special is as it was
    (ok (eql *constraint-logic-size-limit* 1024))))

(deftest a-size-allowance-is-checked
  (ok (signals (handler-bind ((constraint-logic-budget-exceeded (lambda (c) (store-value :unlimited c))))
                 (make-program :backend (backend) :store (exact-store)
                               :rules (list *squaring-rule*) :facts *squaring-facts*))
               'type-error)))
