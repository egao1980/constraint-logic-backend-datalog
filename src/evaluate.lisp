(in-package #:constraint-logic-backend-datalog)

;;; Bottom-up evaluation: stratum by stratum, in rounds, each choice of facts made once.

(defstruct (statistics (:copier nil) (:predicate nil))
  "The counts of one evaluation. ROUNDS: the rounds run, the loading of the base facts being the first.
DERIVED: the heads derived, one for each choice of facts whose constraints can hold. KEPT: those that entered
the model. SUBSUMED: the facts removed from the model because a later one covers them."
  (rounds 0 :type (integer 0))
  (derived 0 :type (integer 0))
  (kept 0 :type (integer 0))
  (subsumed 0 :type (integer 0)))

(defstruct (run (:copier nil) (:predicate nil))
  "One evaluation. MODEL is being built; STORE is asked; BUDGETED are the relations whose kept facts are
steps; ALLOWANCE is the number of steps allowed so far, STEPS those taken; STATISTICS the counts; STOP a
function of no arguments that leaves the evaluation and does not return."
  (model nil :read-only t)
  (store nil :read-only t)
  (budgeted '() :type list :read-only t)
  (allowance 0 :type (integer 0))
  (steps 0 :type (integer 0))
  (statistics nil :type statistics :read-only t)
  (stop nil :type function :read-only t))

(defun ask-store (store question declined)
  "Ask QUESTION, a function of a budget (NIL: the store's own) that returns an answer and whether it was
decided. While it is undecided, signal CONSTRAINT-LOGIC-BUDGET-EXCEEDED with the reason :STORE and the budget
of STORE; with an allowance N the same question is asked again, here, with the budget N. When nobody handles
the condition the result is what the function DECLINED returns, if it returns."
  (declare (type function question declined))
  (let ((budget nil))
    (loop
      (multiple-value-bind (answer decided-p) (funcall question budget)
        (when decided-p
          (return answer)))
      (setf budget (clp:signal-budget-exceeded :store (clp:store-budget store)))
      (unless budget
        (return (funcall declined))))))

(defun run-ask (run question)
  "ASK-STORE for the evaluation RUN: an undecided answer that nobody handles stops the evaluation."
  (ask-store (run-store run) question (run-stop run)))

(defun covers-question (store general specific)
  "The question, for ASK-STORE, whether the fact GENERAL covers the fact SPECIFIC."
  (lambda (budget)
    (clp:fact-covers-p general specific :store store :budget budget)))

(defun covered-p (run table fact)
  "Does a fact of TABLE cover FACT? A ground fact is found by its pattern, and only a fact with variables can
cover another one, so the store is asked about those only."
  (or (and (clp:constrained-fact-ground-p fact)
           (ground-entry table (clp:constrained-fact-pattern fact))
           t)
      (let ((store (run-store run)))
        (map-live-entries (lambda (entry)
                            (when (run-ask run (covers-question store (entry-fact entry) fact))
                              (return-from covered-p t)))
                          (table-open table))
        nil)))

(defun charge-step (run)
  "Take one step of RUN. Before the step that would pass the allowance, signal
CONSTRAINT-LOGIC-BUDGET-EXCEEDED with the reason :STEPS; an allowance N allows N more steps; not handled, the
evaluation stops."
  (loop while (>= (run-steps run) (run-allowance run))
        do (let ((further (clp:signal-budget-exceeded :steps (run-allowance run))))
             (unless further
               (funcall (run-stop run)))
             (check-type further (integer 0))
             (incf (run-allowance run) further)))
  (incf (run-steps run)))

(defun add-fact (run fact make-proof &key base)
  "Add the canonical FACT to the model of RUN, in this order: a fact that a fact of the model covers is
dropped and is no step; a derived fact of a budgeted relation is charged; the fact is kept with the proof
MAKE-PROOF returns; the facts of the model it covers are removed. BASE: a base fact, which is no step and is
not counted as kept. Returns the entry, or NIL for a covered fact."
  (declare (type function make-proof))
  (let* ((relation (lp:atom-relation (clp:constrained-fact-pattern fact)))
         (table (ensure-table (run-model run) relation))
         (statistics (run-statistics run)))
    (when (covered-p run table fact)
      (return-from add-fact nil))
    (unless base
      (when (member relation (run-budgeted run) :test #'equal)
        (charge-step run))
      (incf (statistics-kept statistics)))
    (let ((new (push-entry table fact (funcall make-proof))))
      ;; a ground fact covers itself only, and it was not there
      (unless (clp:constrained-fact-ground-p fact)
        (let ((store (run-store run)))
          (map-live-entries (lambda (other)
                              (when (and (not (eq other new))
                                         (run-ask run (covers-question store fact (entry-fact other))))
                                (kill-entry table other)
                                (incf (statistics-subsumed statistics))))
                            (table-log table))))
      new)))

(defun choice-proof (prepared choice fact added)
  "The proof of FACT by the rule of PREPARED from CHOICE; ADDED are the rule's constraints under the bindings."
  (let ((bindings (choice-bindings choice)))
    (clp:make-proof :fact fact
                    :rule (prepared-rule prepared)
                    :premises (mapcar #'entry-proof (reverse (choice-premises choice)))
                    :bindings (loop for variable in (prepared-variables prepared)
                                    for binding = (assoc variable bindings)
                                    when binding
                                      collect (cons variable (cdr binding)))
                    :constraints added
                    :negated (in-body-order (choice-negated choice))
                    :builtins (in-body-order (choice-builtins choice)))))

(defun derive (run prepared choice)
  "One step of the rule of PREPARED for the complete CHOICE: the head under the constraints of the chosen facts
and of the rule, made canonical, is derived unless they cannot hold."
  (let* ((bindings (choice-bindings choice))
         (head (sublis bindings (prepared-head prepared)))
         (added (sublis bindings (prepared-constraints prepared)))
         (constraints (append added (mapcar #'first (choice-parts-in-order choice))))
         (store (run-store run))
         (fact (run-ask run (lambda (budget)
                              (multiple-value-bind (fact status)
                                  (clp:canonical-fact head constraints :store store :budget budget)
                                (values fact (not (eq status :budget))))))))
    (when fact
      (incf (statistics-derived (run-statistics run)))
      (add-fact run fact (lambda () (choice-proof prepared choice fact added))))))

(defun fire (run prepared range)
  "Make every step of the rule of PREPARED whose facts lie in RANGE (see MAP-CHOICES)."
  (let ((store (run-store run)))
    (map-choices prepared (make-choice) (run-model run) store
                 (lambda (question) (run-ask run question))
                 range
                 (lambda (choice) (derive run prepared choice)))))

(defun advance (model)
  "Start a round: in every table what the last round kept becomes the delta. True when there is a delta."
  (let ((delta-p nil))
    (maphash (lambda (relation table)
               (declare (ignore relation))
               (setf (table-old table) (table-new table)
                     (table-new table) (fill-pointer (table-log table)))
               (when (< (table-old table) (table-new table))
                 (setf delta-p t)))
             (model-tables model))
    delta-p))

(defun evaluate-stratum (run rules)
  "Evaluate RULES, the prepared rules of one stratum, to their fixpoint over the model of RUN. The first round
fires every rule over all the facts there are. A later round fires a rule once for each positive atom whose
relation has a delta: that atom over the delta, the atoms before it over the facts older than the delta, the
atoms after it over all but the facts of this round. So a choice is made once, in the round after its newest
fact was kept. The stratum ends with a round that keeps nothing."
  (when rules
    (let ((model (run-model run))
          (statistics (run-statistics run)))
      (advance model)
      (incf (statistics-rounds statistics))
      (dolist (prepared rules)
        (fire run prepared (lambda (number table)
                             (declare (ignore number))
                             (values 0 (table-new table)))))
      (loop while (advance model)
            do (incf (statistics-rounds statistics))
               (dolist (prepared rules)
                 (dolist (step (prepared-plan prepared))
                   (when (eq (plan-step-kind step) :atom)
                     (let ((table (model-table model (lp:atom-relation (plan-step-atom step))))
                           (pivot (plan-step-number step)))
                       (when (and table (< (table-old table) (table-new table)))
                         (fire run prepared
                               (lambda (number table)
                                 (cond ((< number pivot) (values 0 (table-old table)))
                                       ((= number pivot) (values (table-old table) (table-new table)))
                                       (t (values 0 (table-new table)))))))))))))))

(defun evaluate (rules base-facts store budget budgeted statistics)
  "Evaluate the checked RULES over the canonical BASE-FACTS from nothing, counting into STATISTICS. Values: the
model, whether the evaluation ran to its end, the steps taken. A budget condition that nobody handles stops
the evaluation where it is: the strata above are not evaluated and the model has what was derived."
  (check-type budget (integer 0))
  (let ((model (make-instance 'model))
        (prepared (mapcar #'prepare-rule rules))
        (strata (rule-strata rules))
        (complete-p nil)
        (run nil))
    (block evaluation
      (setf run (make-run :model model :store store :budgeted budgeted :allowance budget
                          :statistics statistics
                          :stop (lambda () (return-from evaluation))))
      (incf (statistics-rounds statistics))
      (dolist (fact base-facts)
        (add-fact run fact
                  (lambda ()
                    (clp:make-proof :fact fact :constraints (clp:constrained-fact-constraints fact)))
                  :base t))
      (dolist (stratum strata)
        (evaluate-stratum run
                          (remove-if-not (lambda (rule)
                                           (member (lp:atom-relation (prepared-head rule)) stratum
                                                   :test #'equal))
                                         prepared)))
      (setf complete-p t))
    (finish-model model)
    (values model complete-p (run-steps run))))
