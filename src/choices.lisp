(in-package #:constraint-logic-backend-datalog)

;;; The choices of a rule over a model: one enumerator for evaluation and for why-not, so that both agree on
;;; when a body atom and a fact agree and on the order of the body.

(defstruct (choice (:copier nil) (:predicate nil))
  "A choice of facts for the first literals of a rule's plan. Immutable: an extension is a new CHOICE.
BINDINGS: ((variable . constant) ...) the rule's variables bound to constants. TIED: the rule's variables that
stand for a variable of a chosen fact, so for a number. PREMISES: the entries chosen, last first. PARTS:
(constraint index entry), last first: the constraints of the chosen facts written over the rule's variables,
with the position in RULE-BODY of the atom the fact was chosen for. NEGATED and BUILTINS: (index . form), the
ground atoms that were absent and the ground built-ins that were true."
  (bindings '() :type list :read-only t)
  (tied '() :type list :read-only t)
  (premises '() :type list :read-only t)
  (parts '() :type list :read-only t)
  (negated '() :type list :read-only t)
  (builtins '() :type list :read-only t))

(defun match-atom (atom entry index choice)
  "CHOICE extended by the fact of ENTRY for the body atom ATOM at INDEX of the rule's body, or NIL when the
patterns do not agree. A variable of the fact is not renamed: it is written as the argument ATOM has there, a
number or a variable of the rule, which then stands for a number. A constant that is no number does not agree
with a variable of a fact."
  (let* ((fact (entry-fact entry))
         (pattern (clp:constrained-fact-pattern fact))
         (bindings (choice-bindings choice))
         (tied (choice-tied choice))
         (written '())                  ; the fact's variable -> a number or a variable of the rule
         (equalities '()))
    (unless (= (length atom) (length pattern))
      (return-from match-atom nil))
    (flet ((value (term)
             ;; TERM under the bindings, and whether that is a constant
             (if (lp:logic-variable-p term)
                 (let ((binding (assoc term bindings)))
                   (if binding (values (cdr binding) t) (values term nil)))
                 (values term t)))
           (bind (variable constant)
             (when (and (member variable tied) (not (rationalp constant)))
               (return-from match-atom nil))
             (push (cons variable constant) bindings)))
      (loop for argument in (rest atom)
            for theirs in (rest pattern)
            do (multiple-value-bind (mine constant-p) (value argument)
                 (cond ((not (lp:logic-variable-p theirs))
                        (if constant-p
                            (unless (equal mine theirs) (return-from match-atom nil))
                            (bind mine theirs)))
                       ((null (assoc theirs written))
                        (cond ((not constant-p)
                               (push (cons theirs mine) written)
                               (pushnew mine tied))
                              ((rationalp mine)
                               (push (cons theirs mine) written))
                              (t (return-from match-atom nil))))
                       (t
                        ;; the fact has this variable a second time: both places hold one number
                        (multiple-value-bind (term term-constant-p) (value (cdr (assoc theirs written)))
                          (cond ((and constant-p term-constant-p)
                                 (unless (equal mine term) (return-from match-atom nil)))
                                (constant-p
                                 (unless (rationalp mine) (return-from match-atom nil))
                                 (bind term mine))
                                (term-constant-p
                                 (bind mine term))
                                ((not (eq mine term))
                                 (pushnew mine tied)
                                 (push (list '= mine term) equalities)))))))))
    (let ((parts (choice-parts choice)))
      (dolist (constraint (clp:constrained-fact-constraints fact))
        (push (list (sublis written constraint) index entry) parts))
      (dolist (equality (nreverse equalities))
        (push (list equality index entry) parts))
      (make-choice :bindings bindings
                   :tied tied
                   :premises (cons entry (choice-premises choice))
                   :parts parts
                   :negated (choice-negated choice)
                   :builtins (choice-builtins choice)))))

(defun choice-parts-in-order (choice)
  "The parts of CHOICE in body order, each (constraint index entry) with the constraint under the bindings."
  (let ((bindings (choice-bindings choice)))
    (mapcar (lambda (part)
              (cons (sublis bindings (first part)) (rest part)))
            (reverse (choice-parts choice)))))

(defun in-body-order (indexed)
  "The forms of INDEXED, a list of (index . form), by index."
  (mapcar #'cdr (sort (copy-list indexed) #'< :key #'car)))

(defun builtin-holds-p (form)
  "Is the built-in FORM true? = and /= are EQUAL on constants; <, <=, > and >= hold only between two
rationals. A built-in that is not ground is not true."
  (destructuring-bind (operator a b) form
    (and (not (lp:logic-variable-p a))
         (not (lp:logic-variable-p b))
         (let ((name (symbol-name operator)))
           (flet ((compare (function)
                    (and (rationalp a) (rationalp b) (funcall function a b))))
             (cond ((string= name "=") (equal a b))
                   ((string= name "/=") (not (equal a b)))
                   ((string= name "<") (compare #'<))
                   ((string= name "<=") (compare #'<=))
                   ((string= name ">") (compare #'>))
                   ((string= name ">=") (compare #'>=))
                   (t nil)))))))

(defun absent-p (model atom store ask)
  "Does the ground ATOM not hold in MODEL: does no fact cover it? A ground fact is found by its pattern;
STORE is asked, through ASK, about the facts with variables only."
  (declare (type function ask))
  (let ((table (model-table model (lp:atom-relation atom))))
    (cond ((null table) t)
          ((ground-entry table atom) nil)
          (t
           (let ((specific nil))
             (map-live-entries
              (lambda (entry)
                (unless specific
                  (setf specific (clp:make-constrained-fact atom '())))
                (when (funcall ask (lambda (budget)
                                     (clp:fact-covers-p (entry-fact entry) specific :store store :budget budget)))
                  (return-from absent-p nil)))
              (table-open table))
             t)))))

(defun map-candidates (function table instance start end)
  "Call FUNCTION on the live entries of TABLE at the positions from START below END of its log that can agree
with INSTANCE, a body atom under the bindings: all of them, or, for a ground INSTANCE, the ground fact of that
pattern and the facts with variables."
  (declare (type function function) (type fixnum start end))
  (flet ((in-range-p (entry)
           (and (<= start (entry-index entry)) (< (entry-index entry) end))))
    (if (lp:ground-atom-p instance)
        (let ((entry (ground-entry table instance)))
          (when (and entry (in-range-p entry))
            (funcall function entry))
          (map-live-entries (lambda (entry)
                              (when (in-range-p entry)
                                (funcall function entry)))
                            (table-open table)))
        (map-live-entries function (table-log table) :start start :end end))))

(defun map-choices (prepared choice model store ask range on-complete)
  "Enumerate, depth first over the plan of PREPARED, the choices that extend CHOICE over MODEL, and call
ON-COMPLETE on each that satisfies every literal. RANGE, a function of a positive atom's number and its table,
gives the positions of the log to choose from: start and end. ASK puts a question to STORE (see ASK-STORE).
Returns the PLAN-STEP of the furthest literal that no choice got past, or NIL when none failed."
  (declare (type function ask range on-complete))
  (let ((furthest -1) (failed nil))
    (declare (type fixnum furthest))
    (labels ((fail (position step)
               (when (> position furthest)
                 (setf furthest position failed step)))
             (walk (steps position choice)
               (declare (type fixnum position))
               (if (null steps)
                   (funcall on-complete choice)
                   (let ((step (first steps))
                         (bindings (choice-bindings choice)))
                     (ecase (plan-step-kind step)
                       (:atom
                        (let* ((atom (plan-step-atom step))
                               (table (model-table model (lp:atom-relation atom)))
                               (matched nil))
                          (when table
                            (multiple-value-bind (start end) (funcall range (plan-step-number step) table)
                              (map-candidates (lambda (entry)
                                                (let ((next (match-atom atom entry (plan-step-index step) choice)))
                                                  (when next
                                                    (setf matched t)
                                                    (walk (rest steps) (1+ position) next))))
                                              table (sublis bindings atom) start end)))
                          (unless matched
                            (fail position step))))
                       (:negation
                        (let ((atom (sublis bindings (plan-step-atom step))))
                          (if (and (lp:ground-atom-p atom) (absent-p model atom store ask))
                              (walk (rest steps) (1+ position)
                                    (make-choice :bindings bindings
                                                 :tied (choice-tied choice)
                                                 :premises (choice-premises choice)
                                                 :parts (choice-parts choice)
                                                 :negated (acons (plan-step-index step) atom
                                                                 (choice-negated choice))
                                                 :builtins (choice-builtins choice)))
                              (fail position step))))
                       (:builtin
                        (let ((form (sublis bindings (plan-step-literal step))))
                          (if (builtin-holds-p form)
                              (walk (rest steps) (1+ position)
                                    (make-choice :bindings bindings
                                                 :tied (choice-tied choice)
                                                 :premises (choice-premises choice)
                                                 :parts (choice-parts choice)
                                                 :negated (choice-negated choice)
                                                 :builtins (acons (plan-step-index step) form
                                                                  (choice-builtins choice))))
                              (fail position step)))))))))
      (walk (prepared-plan prepared) 0 choice))
    failed))
