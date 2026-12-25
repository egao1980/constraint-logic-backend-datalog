(defsystem "constraint-logic-backend-datalog"
  :version "0.1.0"
  :description "Bottom-up semi-naive backend of constraint-logic-protocol: constraint Datalog with subsumption and a step budget, on an exact optimize-protocol store"
  :author "Nikolai Matiushev"
  :license "MIT"
  :depends-on ((:version "constraint-logic-protocol" "0.1.1")
               (:version "logic-protocol" "0.9.0")
               (:version "optimize-protocol" "0.6.0")
               (:version "optimize-backend-simplex" "0.3.0"))
  :serial t
  :pathname "src"
  :components ((:file "package")
               (:file "rules")
               (:file "model")
               (:file "choices")
               (:file "evaluate")
               (:file "explain")
               (:file "backend"))
  :in-order-to ((test-op (test-op "constraint-logic-backend-datalog/tests"))))

(defsystem "constraint-logic-backend-datalog/tests"
  :version "0.1.0"
  :description "The conformance suite of constraint-logic-protocol on the datalog backend, and the backend's own laws"
  :author "Nikolai Matiushev"
  :license "MIT"
  :depends-on ("constraint-logic-backend-datalog"
               (:version "constraint-logic-protocol/conformance" "0.1.1")
               (:version "rove" "0.15.1"))
  :serial t
  :pathname "tests"
  :components ((:file "package")
               (:file "backend")
               (:file "review")
               (:file "update")
               (:file "main"))
  :perform (test-op (o c)
                    (unless (symbol-call :constraint-logic-backend-datalog/tests :run-with-datalog)
                      (error "tests failed for ~A" (component-name c)))))
