(in-package #:constraint-logic-backend-datalog)

;;; The contract of this system is the section "CL0 contract" of docs/capabilities/constraint-logic.md in
;;; cl-stack, and tests/. Everything below that has behaviour is a stub.

(defclass datalog-backend (clp:constraint-logic-backend)
  ()
  (:documentation "Bottom-up evaluation stratum by stratum, firing a rule only for choices that use a fact new
in the last round (semi-naive), with covering by one fact in both directions and a step budget on the
budgeted relations."))

(defun not-implemented (name)
  (error "constraint-logic-backend-datalog: not implemented: ~(~A~)" name))

(defun datalog-backend-statistics (backend)
  "(:rounds n :derived n :kept n :subsumed n) of BACKEND's last evaluation."
  (declare (ignorable backend))
  (not-implemented 'datalog-backend-statistics))

(defmethod clp:backend-capabilities ((backend datalog-backend))
  (not-implemented 'backend-capabilities))

(defmethod clp:backend-evaluate ((backend datalog-backend) rules base-facts store &key budget budgeted)
  (declare (ignorable rules base-facts store budget budgeted))
  (not-implemented 'backend-evaluate))

(defmethod clp:backend-facts ((backend datalog-backend) model &key relation)
  (declare (ignorable model relation))
  (not-implemented 'backend-facts))

(defmethod clp:backend-explain ((backend datalog-backend) model fact)
  (declare (ignorable model fact))
  (not-implemented 'backend-explain))

(defmethod clp:backend-why-not ((backend datalog-backend) model rules atom store)
  (declare (ignorable model rules atom store))
  (not-implemented 'backend-why-not))

;;; Not here yet: loading this system sets CLP:*CONSTRAINT-LOGIC-BACKEND* to a DATALOG-BACKEND when it is
;;; NIL.
