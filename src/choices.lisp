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
  "Is the ground built-in FORM, a literal of RULE-BODY under bindings, true? Its operator is one of the CL symbols
= /= < <= > >=, as RULE-BODY normalises it. The meaning is logic-protocol's, which exports no evaluator: = and
/= are EQUAL on two constants of any kind; <, <=, > and >= hold between two rationals, by value, and between
two strings, by STRING< and its kin (the codes of the characters, case-sensitive); a pair of any other kinds,
a number and a string, symbols or keywords, is not ordered."
  (destructuring-bind (operator a b) form
    (flet ((ordered-p (numbers strings)
             (declare (type function numbers strings))
             (cond ((and (rationalp a) (rationalp b)) (funcall numbers a b))
                   ((and (stringp a) (stringp b)) (and (funcall strings a b) t))
                   (t nil))))
      (ecase operator
        (= (equal a b))
        (/= (not (equal a b)))
        (< (ordered-p #'< #'string<))
        (<= (ordered-p #'<= #'string<=))
        (> (ordered-p #'> #'string>))
        (>= (ordered-p #'>= #'string>=))))))

(defun absent-p (model atom store ask &key (start 0))
  "Does the ground ATOM not hold in MODEL: does no fact cover it? A ground fact is found by its pattern;
STORE is asked, through ASK (a function of a question that returns the decided answer or does not return),
about the facts with variables only, and not about those whose box shows that they do not cover ATOM. Facts with
variables below the position START of the log are not looked at."
  (declare (type function ask) (type fixnum start))
  (let ((table (model-table model (lp:atom-relation atom))))
    (cond ((null table) t)
          ((ground-entry table atom) nil)
          ((zerop (fill-pointer (table-open table))) t)
          (t
           (let* ((specific (clp:make-constrained-fact atom '()))
                  (box (fact-box specific)))
             (map-open-entries
              (lambda (entry)
                (when (and (<= start (entry-index entry))
                           (not (cannot-cover-p (entry-box entry) box))
                           (funcall ask (lambda (budget)
                                          (clp:fact-covers-p (entry-fact entry) specific
                                                             :store store :budget budget))))
                  (return-from absent-p nil)))
              table)
             t)))))

(defparameter *scan-limit* 8
  "The longest range of a log that a join reads whole when an index could shorten it.")

(defun indexed-candidates (table instance)
  "The entries of TABLE that can agree with a constant of INSTANCE, as two logs: those with that constant at its
position and those with a variable there. The constant with the fewest is taken. NIL and NIL when INSTANCE has no
constant, or TABLE no index."
  (let ((constants nil) (variables nil) (fewest 0))
    (declare (type fixnum fewest))
    (loop for argument in (lp:atom-args instance)
          for position of-type fixnum from 0
          unless (lp:logic-variable-p argument)
            do (let ((index (table-index table position)))
                 (when index
                   (let* ((same (gethash argument (argument-index-constants index)))
                          (open (argument-index-variables index))
                          (count (+ (if same (fill-pointer same) 0) (fill-pointer open))))
                     (when (or (null variables) (< count fewest))
                       (setf constants (or same (make-log)) variables open fewest count))))))
    (values constants variables)))

(defun map-candidates-in-model-order (function table instance)
  "Call FUNCTION on the entries of TABLE, of a finished model, that can agree with INSTANCE, a body atom under the
bindings, in the order of the model: for a ground INSTANCE the ground fact of that pattern, at its place among the
facts with variables; else all of them."
  (declare (type function function))
  (if (lp:ground-atom-p instance)
      (let ((ground (ground-entry table instance)))
        (dolist (entry (table-sorted-open table))
          (when (and ground (clp:constrained-fact< (entry-fact ground) (entry-fact entry)))
            (funcall function (shiftf ground nil)))
          (funcall function entry))
        (when ground
          (funcall function ground)))
      (mapc function (table-sorted table)))
  nil)

(defun map-candidates (function table instance start end)
  "Call FUNCTION on the live entries of TABLE at the positions from START below END of its log that can agree
with INSTANCE, a body atom under the bindings, in the order of the log: for a ground INSTANCE the ground fact of
that pattern and the facts with variables; else those that agree with one constant of it, found by an index, or
all of them. A finished model is read whole and in its own order, which does not depend on the writes that led to
it: see MAP-CANDIDATES-IN-MODEL-ORDER."
  (declare (type function function) (type fixnum start end))
  (flet ((in-range-p (entry)
           (and (<= start (entry-index entry)) (< (entry-index entry) end))))
    (cond ((table-finished-p table)
           (map-candidates-in-model-order function table instance))
          ((lp:ground-atom-p instance)
           (let ((entry (ground-entry table instance)))
             (when (and entry (in-range-p entry))
               (funcall function entry))
             (map-live-entries (lambda (entry)
                                 (when (in-range-p entry)
                                   (funcall function entry)))
                               (table-open table))))
          (t
           (multiple-value-bind (constants variables)
               (if (<= (- end start) *scan-limit*)
                   (values nil nil)
                   (indexed-candidates table instance))
             (if constants
                 (map-merged-entries function constants variables start end)
                 (map-live-entries function (table-log table) :start start :end end)))))))

(defun test-later (step steps)
  "STEPS, the rest of a plan, with the test STEP behind the next atom, among the tests there by its position in
RULE-BODY; or NIL when no atom is left. For a test that is not ground where it stands: a chosen fact left a variable
of it open, and only a later atom can give that variable a constant."
  (let ((atom (position :atom steps :key #'plan-step-kind)))
    (when atom
      (let ((place (or (position-if (lambda (other)
                                      (or (eq (plan-step-kind other) :atom)
                                          (> (plan-step-index other) (plan-step-index step))))
                                    steps :start (1+ atom))
                       (length steps))))
        (append (subseq steps 0 place) (list step) (nthcdr place steps))))))

(defun map-choices (prepared choice model store ask range on-complete)
  "Enumerate, depth first over the plan of PREPARED, the choices that extend CHOICE over MODEL, and call
ON-COMPLETE on each that satisfies every literal. A test that is not ground under the choice where the plan has it is
tried behind the next atom instead, see TEST-LATER: so the order of a body does not matter. RANGE, a function of a
positive atom's number and its table, gives the positions of the log to choose from: start and end. ASK, a function
of a question (see CLP:CALL-DECIDING), returns the decided answer of STORE or does not return. Returns the PLAN-STEP
of the furthest literal that no choice got past, furthest by its position in RULE-BODY and the first met of those,
or NIL when none failed."
  (declare (type function ask range on-complete))
  (let ((furthest -1) (failed nil))
    (declare (type fixnum furthest))
    (labels ((fail (step)
               (when (> (plan-step-index step) furthest)
                 (setf furthest (plan-step-index step) failed step)))
             (walk-later (step steps choice)
               ;; no atom left: the protocol refuses a rule that can come here
               (let ((later (test-later step steps)))
                 (if later (walk later choice) (fail step))))
             (walk (steps choice)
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
                                                    (walk (rest steps) next))))
                                              table (sublis bindings atom) start end)))
                          (unless matched
                            (fail step))))
                       (:negation
                        (let ((atom (sublis bindings (plan-step-atom step))))
                          (cond ((not (lp:ground-atom-p atom))
                                 (walk-later step (rest steps) choice))
                                ((absent-p model atom store ask)
                                 (walk (rest steps)
                                       (make-choice :bindings bindings
                                                    :tied (choice-tied choice)
                                                    :premises (choice-premises choice)
                                                    :parts (choice-parts choice)
                                                    :negated (acons (plan-step-index step) atom
                                                                    (choice-negated choice))
                                                    :builtins (choice-builtins choice))))
                                (t (fail step)))))
                       (:builtin
                        (let ((form (sublis bindings (plan-step-literal step))))
                          (cond ((some #'lp:logic-variable-p (rest form))
                                 (walk-later step (rest steps) choice))
                                ((builtin-holds-p form)
                                 (walk (rest steps)
                                       (make-choice :bindings bindings
                                                    :tied (choice-tied choice)
                                                    :premises (choice-premises choice)
                                                    :parts (choice-parts choice)
                                                    :negated (choice-negated choice)
                                                    :builtins (acons (plan-step-index step) form
                                                                     (choice-builtins choice)))))
                                (t (fail step))))))))))
      (walk (prepared-plan prepared) choice))
    failed))
