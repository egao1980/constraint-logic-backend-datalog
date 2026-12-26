(in-package #:constraint-logic-backend-datalog)

;;; Rules as the evaluation reads them: a plan over the body, and the strata.

(defstruct (plan-step (:copier nil) (:predicate nil))
  "One literal of a rule body as the enumerator meets it. KIND is :ATOM, :NEGATION or :BUILTIN; LITERAL the
literal as the rule has it; INDEX its 0-based position in RULE-BODY; ATOM the atom of an :ATOM or :NEGATION
step; NUMBER, for an :ATOM step, its 0-based position among the positive atoms."
  (kind :atom :type (member :atom :negation :builtin) :read-only t)
  (literal nil :type list :read-only t)
  (index 0 :type fixnum :read-only t)
  (atom nil :type list :read-only t)
  (number 0 :type fixnum :read-only t))

(defstruct (prepared (:copier nil) (:predicate nil))
  "A checked RULE with what every firing needs: its HEAD, its CONSTRAINTS, its VARIABLES in RULE-VARIABLES
order, the PLAN (a list of PLAN-STEPs) and ATOMS, the number of positive body atoms."
  (rule nil :read-only t)
  (head nil :type list :read-only t)
  (constraints nil :type list :read-only t)
  (variables nil :type list :read-only t)
  (plan nil :type list :read-only t)
  (atoms 0 :type fixnum :read-only t))

(defun term-variables (form)
  "The logic variables of FORM, a tree of terms, each once, in order of first occurrence."
  (let ((variables '()))
    (labels ((walk (form)
               (cond ((consp form) (walk (car form)) (walk (cdr form)))
                     ((lp:logic-variable-p form) (pushnew form variables)))))
      (walk form))
    (nreverse variables)))

(defun prepare-rule (rule &optional bound)
  "The PREPARED of the checked RULE. BOUND are the variables that are bound before the body is tried: none for
evaluation, the head's variables for a why-not, where the atom binds them. The plan is RULE-BODY in order,
except that a negated atom or a built-in whose variables BOUND and the positive atoms before it do not all have
stands right after the positive atom that has the last of them. That is the first place where it can be ground. A
fact with variables, chosen for one of these atoms, can leave it open there; then MAP-CHOICES tries it later. A step
keeps the index its literal has in RULE-BODY. The literals are read as RULE-BODY normalises them: a negation is
(CL:NOT atom)."
  (let ((plan '()) (bound (copy-list bound)) (waiting '()) (atoms 0))
    (flet ((ready-p (step)
             (subsetp (term-variables (plan-step-literal step)) bound)))
      (loop for literal in (clp:rule-body rule)
            for index of-type fixnum from 0
            do (cond ((clp:negated-literal-p literal)
                      (let ((step (make-plan-step :kind :negation :literal literal :index index
                                                  :atom (second literal))))
                        (if (ready-p step) (push step plan) (push step waiting))))
                     ((lp:builtin-literal-p literal)
                      (let ((step (make-plan-step :kind :builtin :literal literal :index index)))
                        (if (ready-p step) (push step plan) (push step waiting))))
                     (t
                      (push (make-plan-step :kind :atom :literal literal :index index :atom literal
                                            :number atoms)
                            plan)
                      (incf atoms)
                      (setf bound (union bound (term-variables literal)))
                      (dolist (step (reverse waiting))
                        (when (ready-p step)
                          (push step plan)
                          (setf waiting (remove step waiting)))))))
      ;; a test no positive atom binds cannot pass the protocol's check; it goes last and fails there
      (dolist (step (reverse waiting))
        (push step plan)))
    (make-prepared :rule rule
                   :head (clp:rule-head rule)
                   :constraints (clp:rule-constraints rule)
                   :variables (clp:rule-variables rule)
                   :plan (nreverse plan)
                   :atoms atoms)))

(defun rule-strata (rules)
  "The strata of the checked RULES: lists of relations, lowest first, as LOGIC-PROTOCOL:STRATIFY gives them
for the rules without their :WHERE literals."
  (lp:stratify (mapcar #'clp:rule-logic-rule rules)))
