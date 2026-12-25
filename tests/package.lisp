(defpackage #:constraint-logic-backend-datalog/tests
  (:use #:cl #:rove #:constraint-logic-protocol #:constraint-logic-backend-datalog)
  (:local-nicknames (#:lp #:logic-protocol)
                    (#:op #:optimize-protocol)
                    (#:conformance #:constraint-logic-protocol/conformance))
  (:export #:run-with-datalog))
