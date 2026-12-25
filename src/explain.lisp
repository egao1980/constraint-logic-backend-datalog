(in-package #:constraint-logic-backend-datalog)

;;; Why a ground atom does not hold: one reason per rule whose head agrees with it.

(defun match-head (head atom)
  "The bindings of the variables of HEAD, a rule's head, by the ground ATOM, and T; or NIL and NIL when they
do not agree."
  (let ((bindings '()))
    (unless (and (equal (lp:atom-relation head) (lp:atom-relation atom))
                 (= (length head) (length atom)))
      (return-from match-head (values nil nil)))
    (loop for mine in (rest head)
          for theirs in (rest atom)
          do (if (lp:logic-variable-p mine)
                 (let ((binding (assoc mine bindings)))
                   (cond ((null binding) (push (cons mine theirs) bindings))
                         ((not (equal (cdr binding) theirs)) (return-from match-head (values nil nil)))))
                 (unless (equal mine theirs)
                   (return-from match-head (values nil nil)))))
    (values bindings t)))

(defun non-number-p (expression)
  "Does the constraint or linear expression EXPRESSION, under bindings, have an operand that is neither a
number nor a variable?"
  (some (lambda (operand)
          (if (consp operand)
              (non-number-p operand)
              (not (or (rationalp operand) (lp:logic-variable-p operand)))))
        (rest expression)))

(defun choice-core (prepared choice store)
  "The irreducible core of the constraints of the complete CHOICE of the rule of PREPARED, as a list of
(constraint :rule i) and (constraint :premise j fact), and T; or NIL and NIL when the constraints can hold.
A constraint over something that is no number cannot hold and is a core alone; the store is not asked about
it, and not at all when there is no constraint."
  (let* ((bindings (choice-bindings choice))
         (entries (append (loop for constraint in (prepared-constraints prepared)
                                for i from 0
                                collect (list (sublis bindings constraint) :rule i))
                          (loop for (constraint index entry) in (choice-parts-in-order choice)
                                collect (list constraint :premise index (entry-fact entry)))))
         (odd (find-if #'non-number-p entries :key #'first)))
    (cond ((null entries) (values nil nil))
          (odd (values (list odd) t))
          (t
           (multiple-value-bind (positions infeasible-p) (clp:store-core store (mapcar #'first entries))
             (if infeasible-p
                 (values (mapcar (lambda (position) (nth position entries)) positions) t)
                 (values nil nil)))))))

(defun rule-reason (rule model atom store ask)
  "The reason why the checked RULE does not derive the ground ATOM over MODEL, or NIL when its head does not
agree with ATOM. The literals are tried in the order of RULE-BODY with the head's variables bound by ATOM (a
test whose variables are not bound where it stands is tried at the first later place where they are, and keeps
its own index), and for each the facts in the order of the model (CONSTRAINED-FACT<), so the reason depends on the
rules and the facts of MODEL and not on the writes that led to them. A choice that satisfies every literal and
whose constraints can hold makes the reason :INCOMPLETE: the rule would derive ATOM from the facts of MODEL, which
an evaluation that stopped did not get to. :CONSTRAINTS is given only when the constraints of every complete choice
cannot hold, with the core of the first. ASK: see MAP-CHOICES."
  (declare (type function ask))
  (multiple-value-bind (bindings agree-p) (match-head (clp:rule-head rule) atom)
    (unless agree-p
      (return-from rule-reason nil))
    (let* ((prepared (prepare-rule rule (mapcar #'car bindings)))
           (complete-p nil)
           (first-core nil)
           (failed
             (map-choices prepared (make-choice :bindings bindings) model store ask
                          (lambda (number table)
                            (declare (ignore number))
                            (values 0 (fill-pointer (table-log table))))
                          (lambda (choice)
                            (multiple-value-bind (core infeasible-p) (choice-core prepared choice store)
                              (unless infeasible-p
                                (return-from rule-reason
                                  (clp:make-reason :rule rule :kind :incomplete)))
                              (unless complete-p
                                (setf complete-p t
                                      first-core core)))))))
      (if complete-p
          (clp:make-reason :rule rule :kind :constraints :core first-core)
          (clp:make-reason :rule rule
                           :kind (ecase (plan-step-kind failed)
                                   (:atom :no-match)
                                   (:negation :negation)
                                   (:builtin :builtin))
                           :literal (plan-step-literal failed)
                           :index (plan-step-index failed))))))

(defun why-not (model rules atom store)
  "The WHY-NOT of the ground ATOM over MODEL: one reason per rule of RULES whose head agrees, in order; and T.
When a question to STORE that a reason needs (whether a fact covers a negated atom) stays undecided and nobody
gives a new budget, nothing is guessed: the values are NIL and NIL."
  (flet ((ask (question)
           (multiple-value-bind (answer decided-p) (clp:call-deciding store question)
             (unless decided-p
               (return-from why-not (values nil nil)))
             answer)))
    (values (clp:make-why-not :fact atom
                              :reasons (loop for rule in rules
                                             for reason = (rule-reason rule model atom store #'ask)
                                             when reason
                                               collect reason))
            t)))
