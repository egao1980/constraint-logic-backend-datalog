(defpackage #:constraint-logic-backend-datalog
  (:use #:cl)
  (:local-nicknames (#:clp #:constraint-logic-protocol)
                    (#:lp #:logic-protocol)
                    (#:op #:optimize-protocol))
  (:export #:datalog-backend
           #:datalog-backend-statistics))
