(in-package #:constraint-logic-backend-datalog)

;;; The contract of this system is the section "CL0 contract" of docs/capabilities/constraint-logic.md in
;;; cl-stack, and tests/. Everything below that has behaviour is a stub.

(defclass datalog-backend (clp:constraint-logic-backend)
  ((statistics :initform (make-statistics) :type statistics :accessor backend-statistics
               :documentation "The counts of the last evaluation this backend began; all zero before the first."))
  (:documentation "Bottom-up evaluation stratum by stratum, firing a rule only for choices that use a fact new
in the last round (semi-naive), with covering by one fact in both directions and a step budget on the
budgeted relations. A model it returns is self-contained; the backend keeps the counts of its last evaluation
only."))

(defun datalog-backend-statistics (backend)
  "(:rounds n :derived n :kept n :subsumed n) of BACKEND's last evaluation: the rounds run, the heads derived
(one for each choice of facts whose constraints can hold), those that entered the model, and the facts removed
from the model because a later one covers them. All zero before the first evaluation."
  (check-type backend datalog-backend)
  (let ((statistics (backend-statistics backend)))
    (list :rounds (statistics-rounds statistics)
          :derived (statistics-derived statistics)
          :kept (statistics-kept statistics)
          :subsumed (statistics-subsumed statistics))))

(defun datalog-backend-update-statistics (backend)
  "(:mode m :retracted n) of BACKEND's last evaluation. :mode is :incremental when the evaluation was an
update that started from the model before it, :from-nothing otherwise; :retracted is the number of facts of
the model before that an incremental update removed, 0 from nothing. CL1 contract; not built yet."
  (declare (ignore backend))
  (error "constraint-logic-backend-datalog: not implemented: ~(~A~)" 'datalog-backend-update-statistics))

(defmethod clp:backend-capabilities ((backend datalog-backend))
  (list :negation :builtins :explain))

(defmethod clp:backend-evaluate ((backend datalog-backend) rules base-facts store &key budget budgeted)
  (check-type budget (integer 0))
  (let ((statistics (make-statistics)))
    (setf (backend-statistics backend) statistics)
    (evaluate rules base-facts store budget budgeted statistics)))

(defmethod clp:backend-facts ((backend datalog-backend) (model model) &key (relation nil relation-p))
  (if relation-p
      (model-facts model relation)
      (model-facts model)))

(defmethod clp:backend-explain ((backend datalog-backend) (model model) fact)
  (model-proof model fact))

(defmethod clp:backend-why-not ((backend datalog-backend) (model model) rules atom store)
  (why-not model rules atom store))

;;; Loading this system gives the protocol its default backend, unless it has one.
(unless clp:*constraint-logic-backend*
  (setf clp:*constraint-logic-backend* (make-instance 'datalog-backend)))
