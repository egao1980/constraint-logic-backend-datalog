(in-package #:constraint-logic-backend-datalog/tests)

(defun run-with-datalog ()
  "Run the backend's own tests and the conformance suite of constraint-logic-protocol on a DATALOG-BACKEND.
True when every test of both passed."
  (let ((own (rove:run-suite '#:constraint-logic-backend-datalog/tests))
        (conformance (conformance:run-conformance (make-instance 'datalog-backend))))
    (and own conformance t)))
