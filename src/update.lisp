(in-package #:constraint-logic-backend-datalog)

;;; An update: the model after a write, evaluated from the model before it and the change. The model before is
;;; read and never written; the new one shares facts, proofs and boxes with it, which are immutable, and no
;;; entry, table or hash table.
;;;
;;; Stratum by stratum from the bottom, a relation starts with the facts of the model before whose proof still
;;; stands; one that has none is lost and never enters the new model. So every fact of the new model holds at
;;; every moment, also where a budget stops the update. And every premise of a fact of the new model, or a fact
;;; that covers it, is in the new model at every moment: a premise covered in the model before has no entry there,
;;; and what covered it can be lost, so in a stratum that lost a fact a fact is taken over only with its premises
;;; of that stratum, and is lost otherwise. Then the facts are completed. A choice of facts that is still to be
;;; made is one of two kinds, told apart by the mark of a table (the number of facts taken over):
;;;
;;; - it uses a fact this write added: the semi-naive rounds make it, their first delta being all beyond the mark;
;;; - it uses facts taken over only. The model before was complete, so either its head was covered there, by a
;;;   fact that is lost now, or a negated atom held there, by a fact that is lost now. Rules are fired over the
;;;   facts taken over with the head, or the negated atom, bound and bounded by the lost fact (the goals).
;;;
;;; A fact the model before had dropped as covered has no entry there; it comes back as a base fact, by a goal of
;;; the fact that covered it, or in the rounds.

(defstruct (change (:copier nil) (:predicate nil))
  "One update. RUN is the evaluation, whose model is being built; BEFORE the model before, only read. RETRACTED
are the retracted base facts with variables, RETRACTED-GROUND the patterns of the ground ones. VERDICTS: proof ->
:STANDS or :FALLS. HOLDING: ground atom, negated in a proof -> whether it holds now. LOST: relation -> the facts
of the model before that were not taken over. TAKEN-OVER: relation -> T once its facts were taken over. PRESENT: the
fact objects taken over, and the asserted ones that were added."
  (run nil :type run :read-only t)
  (before nil :type model :read-only t)
  (retracted '() :type list :read-only t)
  (retracted-ground nil :type hash-table :read-only t)
  (verdicts (make-hash-table :test 'eq) :type hash-table :read-only t)
  (holding (make-hash-table :test 'equal) :type hash-table :read-only t)
  (lost (make-hash-table :test 'equal) :type hash-table :read-only t)
  (taken-over (make-hash-table :test 'equal) :type hash-table :read-only t)
  (present (make-hash-table :test 'eq) :type hash-table :read-only t))

(defun change-model (change)
  "The model CHANGE builds."
  (run-model (change-run change)))

(defun lost-facts (change relation)
  "The facts of RELATION in the model before that were not taken over: the proof fell, or a premise is missing."
  (values (gethash relation (change-lost change))))

(defun fact-relation (fact)
  "The relation of FACT."
  (lp:atom-relation (clp:constrained-fact-pattern fact)))

;;; Does a proof of the model before still stand?

(defun retracted-p (change fact)
  "Is the base FACT one of those CHANGE retracts?"
  (if (clp:constrained-fact-ground-p fact)
      (values (gethash (clp:constrained-fact-pattern fact) (change-retracted-ground change)))
      (and (member fact (change-retracted change) :test #'clp:constrained-fact=) t)))

(defun holds-now-p (change atom)
  "Does ATOM, a ground atom that did not hold in the model before, hold in the new one? Only a fact added to its
relation can cover it. The relation is of a finished stratum, so the answer stays."
  (let* ((run (change-run change))
         (model (run-model run))
         (table (model-table model (lp:atom-relation atom))))
    (when (and table (table-grown-p table))
      (multiple-value-bind (holds-p known-p) (gethash atom (change-holding change))
        (if known-p
            holds-p
            (setf (gethash atom (change-holding change))
                  (not (absent-p model atom (run-store run)
                                 (lambda (question) (run-ask run question))
                                 :start (table-mark table)))))))))

(defun proof-stands-p (change proof)
  "Is PROOF, of the model before, a proof in the new program: is no base fact at its leaves retracted, and does
no atom it needed absent hold? The whole proof counts, not its top: a premise can be a fact that was covered
later and has no entry. Each node is judged once in an update. A derivation can be as deep as the model is
large, so the nodes to judge are kept in a list and not on the stack."
  (let ((verdicts (change-verdicts change))
        (open (list proof)))
    (flet ((judge (node verdict)
             (setf (gethash node verdicts) verdict)
             (pop open)))
      (loop while open
            do (let ((node (first open)))
                 (cond ((gethash node verdicts) (pop open))
                       ((null (clp:proof-rule node))
                        (judge node (if (retracted-p change (clp:proof-fact node)) :falls :stands)))
                       (t
                        (let ((unknown nil) (falls-p nil))
                          (dolist (premise (clp:proof-premises node))
                            (case (gethash premise verdicts)
                              (:falls (setf falls-p t))
                              ((nil) (setf unknown premise))))
                          (cond (falls-p (judge node :falls))
                                (unknown (push unknown open))
                                ((some (lambda (atom) (holds-now-p change atom)) (clp:proof-negated node))
                                 (judge node :falls))
                                (t (judge node :stands)))))))))
    (eq (gethash proof verdicts) :stands)))

(defun proofs-can-fall-p (change negated)
  "Can a proof of the model before have fallen: was a base fact retracted, or has a relation of NEGATED, those the
rules negate, a fact it had not?"
  (or (change-retracted change)
      (plusp (hash-table-count (change-retracted-ground change)))
      (some (lambda (relation)
              (let ((table (model-table (change-model change) relation)))
                (and table (table-grown-p table))))
            negated)))

;;; The phases of a stratum

(defun take-over (change relation entries)
  "Start the table of RELATION in the new model with ENTRIES of the model before."
  (let ((table (ensure-table (change-model change) relation)))
    (dolist (entry entries)
      (push-entry table (entry-fact entry) (entry-proof entry) (entry-box entry))
      (setf (gethash (entry-fact entry) (change-present change)) t))
    (setf (table-mark table) (fill-pointer (table-log table))
          (gethash relation (change-taken-over change)) t)))

(defun without-dead-premises (judged)
  "JUDGED, a list of (relation standing-entries lost-facts) for the relations of one stratum, with every standing
entry moved to the lost facts of its relation that has a direct premise of the stratum which is not the fact of a
standing entry: the same object, or, for a ground fact, an equal one. Such a premise had been covered in the model
before, perhaps by a fact that is lost now. A moved entry can leave another without its premise, so its dependents
are looked at in turn."
  (let ((relations (make-hash-table :test 'equal))
        (by-fact (make-hash-table :test 'eq))
        (by-pattern (make-hash-table :test 'equal))
        (dependents (make-hash-table :test 'eq))
        (moved (make-hash-table :test 'eq))
        (to-move '()))
    (loop for (relation standing) in judged
          do (setf (gethash relation relations) t)
             (dolist (entry standing)
               (let ((fact (entry-fact entry)))
                 (setf (gethash fact by-fact) entry)
                 (when (clp:constrained-fact-ground-p fact)
                   (setf (gethash (clp:constrained-fact-pattern fact) by-pattern) entry)))))
    (loop for (nil standing) in judged
          do (dolist (entry standing)
               (dolist (premise (clp:proof-premises (entry-proof entry)))
                 (let ((fact (clp:proof-fact premise)))
                   (when (gethash (fact-relation fact) relations)
                     (let ((holder (or (gethash fact by-fact)
                                       (and (clp:constrained-fact-ground-p fact)
                                            (gethash (clp:constrained-fact-pattern fact) by-pattern)))))
                       (if holder
                           (push entry (gethash holder dependents))
                           (push entry to-move))))))))
    (loop while to-move
          do (let ((entry (pop to-move)))
               (unless (gethash entry moved)
                 (setf (gethash entry moved) t)
                 (dolist (dependent (gethash entry dependents))
                   (push dependent to-move)))))
    (flet ((moved-p (entry) (gethash entry moved)))
      (loop for (relation standing lost) in judged
            collect (list relation
                          (remove-if #'moved-p standing)
                          (append lost (mapcar #'entry-fact (remove-if-not #'moved-p standing))))))))

(defun take-over-stratum (change stratum negated)
  "Take over the facts of the relations of STRATUM whose proof stands and note those that are lost. Every proof is
judged before the first fact is taken over, so a stop in between finds none of the stratum there. When the stratum
lost a fact, a fact with a premise of the stratum that is not taken over itself is lost too: every premise of a fact
of the new model, or a fact that covers it, is in the new model at every moment. A stratum that lost nothing still
has what covered such a premise and is taken over whole."
  (let ((check-p (proofs-can-fall-p change negated))
        (judged '()))
    (dolist (relation stratum)
      (let ((table (model-table (change-before change) relation))
            (standing '())
            (lost '()))
        (when table
          (map-live-entries (lambda (entry)
                              (if (or (not check-p) (proof-stands-p change (entry-proof entry)))
                                  (push entry standing)
                                  (push (entry-fact entry) lost)))
                            (table-log table)))
        (push (list relation (nreverse standing) (nreverse lost)) judged)))
    (setf judged (nreverse judged))
    (when (some #'third judged)
      (setf judged (without-dead-premises judged)))
    (loop for (relation standing lost) in judged
          do (take-over change relation standing)
             (when lost
               (setf (gethash relation (change-lost change)) lost)))))

(defun add-base-facts (change stratum base-facts asserted)
  "Add the ASSERTED facts of the relations of STRATUM, and those of BASE-FACTS that are not there in a relation
that lost a fact: a lost fact may have covered them."
  (let ((run (change-run change)))
    (dolist (fact asserted)
      (when (member (fact-relation fact) stratum :test #'equal)
        (add-base-fact run fact)
        (setf (gethash fact (change-present change)) t)))
    (when (some (lambda (relation) (lost-facts change relation)) stratum)
      (dolist (fact base-facts)
        (when (and (not (gethash fact (change-present change)))
                   (member (fact-relation fact) stratum :test #'equal)
                   (lost-facts change (fact-relation fact)))
          (add-base-fact run fact))))))

(defun bind-by-fact (atom fact)
  "What the atoms of the shape of ATOM, a head or a negated atom of a rule, that FACT covers have in common: the
bindings of the variables of ATOM by the constants of FACT, the constraints of FACT written over the arguments of
ATOM, and T; or NIL, NIL and NIL when two constants differ. A variable of FACT binds nothing."
  (let ((bindings '())
        (written '())                   ; the variables of FACT -> arguments of ATOM
        (pattern (clp:constrained-fact-pattern fact)))
    (unless (= (length atom) (length pattern))
      (return-from bind-by-fact (values nil nil nil)))
    (loop for mine in (lp:atom-args atom)
          for theirs in (lp:atom-args pattern)
          for binding = (and (lp:logic-variable-p mine) (assoc mine bindings))
          do (cond ((lp:logic-variable-p theirs)
                    (push (cons theirs mine) written))
                   (binding
                    (unless (equal (cdr binding) theirs)
                      (return-from bind-by-fact (values nil nil nil))))
                   ((lp:logic-variable-p mine)
                    (push (cons mine theirs) bindings))
                   ((not (equal mine theirs))
                    (return-from bind-by-fact (values nil nil nil)))))
    (values bindings (sublis written (clp:constrained-fact-constraints fact)) t)))

(defun rule-goals (change prepared)
  "Where the rule of PREPARED can have a step over the facts taken over that the model before did not need or did
not allow: at a head that a lost fact of the head's relation covers, or with a negated atom that a lost fact of
its relation covers. A list of (bindings . limits), each bindings once; LIMITS as WITHIN of DERIVE."
  (let ((goals (make-hash-table :test 'equal)))
    (flet ((note (atom)
             (dolist (fact (lost-facts change (lp:atom-relation atom)))
               (multiple-value-bind (bindings constraints agree-p) (bind-by-fact atom fact)
                 (when agree-p
                   (push constraints (gethash bindings goals)))))))
      (note (prepared-head prepared))
      (dolist (step (prepared-plan prepared))
        (when (eq (plan-step-kind step) :negation)
          (note (plan-step-atom step)))))
    (loop for bindings being the hash-keys of goals
            using (hash-value limits)
          ;; a lost fact without constraints limits nothing
          collect (cons bindings (if (member '() limits) '() limits)))))

(defun fire-goals (change rules)
  "Fire each of the prepared RULES for each of its goals, over the facts taken over only."
  (dolist (prepared rules)
    (loop for (bindings . limits) in (rule-goals change prepared)
          do (fire (change-run change)
                   (if bindings
                       (prepare-rule (prepared-rule prepared) (mapcar #'car bindings))
                       prepared)
                   (lambda (number table)
                     (declare (ignore number))
                     (values 0 (table-mark table)))
                   :choice (make-choice :bindings bindings)
                   :within limits))))

(defun run-rounds (change rules)
  "The semi-naive rounds of the prepared RULES of one stratum. The first delta is all this write added, in the
strata below too: these rules have not seen it."
  (let* ((run (change-run change))
         (model (run-model run)))
    (loop for table being the hash-values of (model-tables model)
          do (setf (table-old table) (table-mark table)
                   (table-new table) (fill-pointer (table-log table))))
    (loop do (when (fire-deltas run rules)
               (incf (statistics-rounds (run-statistics run))))
          while (advance model))))

(defun apart-from-all-p (table fact box)
  "Do the boxes show, without the store, that no fact of TABLE covers FACT, whose box is BOX, and that FACT covers
none?"
  (let ((ground-p (clp:constrained-fact-ground-p fact)))
    (when (and ground-p (ground-entry table (clp:constrained-fact-pattern fact)))
      (return-from apart-from-all-p nil))
    (map-live-entries (lambda (entry)
                        (unless (and (cannot-cover-p (entry-box entry) box)
                                     (or ground-p (cannot-cover-p box (entry-box entry))))
                          (return-from apart-from-all-p nil)))
                      (if ground-p (table-open table) (table-log table)))
    t))

(defun add-what-is-left (change base-facts)
  "After a stop: an evaluation from nothing has the base facts of every relation before it derives, so give the new
model those it lacks, the facts taken over first. The store is not asked any more: a fact is added when it is
apart from all that is there, and left out otherwise."
  (let ((model (change-model change)))
    (loop for relation being the hash-keys of (model-tables (change-before change))
            using (hash-value table)
          unless (gethash relation (change-taken-over change))
            do (let ((leaves '()))
                 (map-live-entries (lambda (entry)
                                     (when (and (null (clp:proof-rule (entry-proof entry)))
                                                (not (retracted-p change (entry-fact entry))))
                                       (push entry leaves)))
                                   (table-log table))
                 (take-over change relation (nreverse leaves))))
    (dolist (fact base-facts)
      (unless (gethash fact (change-present change))
        (let ((table (ensure-table model (fact-relation fact)))
              (box (fact-box fact)))
          (when (apart-from-all-p table fact box)
            (push-entry table fact (base-fact-proof fact) box)))))))

(defun added-fact-p (table fact)
  "Did the evaluation add a fact equal to FACT to TABLE, and is it live?"
  (if (clp:constrained-fact-ground-p fact)
      (and (ground-entry table (clp:constrained-fact-pattern fact)) t)
      (progn
        (map-live-entries (lambda (entry)
                            (when (and (<= (table-mark table) (entry-index entry))
                                       (clp:constrained-fact= (entry-fact entry) fact))
                              (return-from added-fact-p t)))
                          (table-open table))
        nil)))

(defun count-retracted (before after)
  "The number of facts of the model BEFORE that AFTER, the finished model of an update from it, has not. A fact
taken over is the same object in both; any other is there when an equal one was added."
  (count-if-not (lambda (fact)
                  (or (gethash fact (model-proofs after))
                      (let ((table (model-table after (fact-relation fact))))
                        (and table (added-fact-p table fact)))))
                (model-sorted before)))

(defun update-strata (rules before base-facts)
  "The strata of RULES, lowest first, and before them one with the relations of the model BEFORE and of BASE-FACTS
that no rule mentions."
  (let ((strata (rule-strata rules))
        (others '()))
    (flet ((note (relation)
             (unless (or (member relation others :test #'equal)
                         (some (lambda (stratum) (member relation stratum :test #'equal)) strata))
               (push relation others))))
      (loop for relation being the hash-keys of (model-tables before)
            do (note relation))
      (dolist (fact base-facts)
        (note (fact-relation fact))))
    (if others
        (cons (nreverse others) strata)
        strata)))

(defun negated-relations (prepared)
  "The relations the PREPARED rules negate."
  (loop for rule in prepared
        append (loop for step in (prepared-plan rule)
                     when (eq (plan-step-kind step) :negation)
                       collect (lp:atom-relation (plan-step-atom step)))))

(defun evaluate-change (before rules base-facts store asserted retracted budget budgeted statistics)
  "Evaluate the write that took the base facts RETRACTED and added ASSERTED, from the complete model BEFORE of the
checked RULES, which is not changed. BASE-FACTS are the canonical base facts after the write. The steps are those
of this write. The values are those of EVALUATE. The model of an update stopped at a budget can lack base facts,
which EVALUATE loads before it derives: the base facts the update had not reached, those of the strata above among
them, are there as far as the bounds show, without the store, that they are apart from the facts there; a base fact
that would need a question to the store is left out."
  (check-type budget (integer 0))
  (let* ((model (make-instance 'model))
         (prepared (mapcar #'prepare-rule rules))
         (negated (negated-relations prepared))
         (retracted-ground (make-hash-table :test 'equal))
         (complete-p nil)
         (run nil)
         (change nil))
    (dolist (fact retracted)
      (when (clp:constrained-fact-ground-p fact)
        (setf (gethash (clp:constrained-fact-pattern fact) retracted-ground) t)))
    (block evaluation
      (setf run (make-run :model model :store store :budgeted budgeted :allowance budget
                          :size-limit clp:*constraint-logic-size-limit*
                          :statistics statistics
                          :stop (lambda () (return-from evaluation)))
            change (make-change :run run :before before
                                :retracted (remove-if #'clp:constrained-fact-ground-p retracted)
                                :retracted-ground retracted-ground))
      (incf (statistics-rounds statistics))
      (dolist (stratum (update-strata rules before base-facts))
        (let ((rules-here (stratum-rules prepared stratum)))
          (take-over-stratum change stratum negated)
          (add-base-facts change stratum base-facts asserted)
          (when rules-here
            (fire-goals change rules-here)
            (run-rounds change rules-here))))
      (setf complete-p t))
    (unless complete-p
      (add-what-is-left change base-facts))
    (finish-model model before)
    (setf (statistics-retracted statistics) (count-retracted before model))
    (values model complete-p (run-steps run))))
