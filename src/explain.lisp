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

(defun rule-reason (prepared model atom store)
  "The reason why the rule of PREPARED does not derive the ground ATOM over MODEL, or NIL when its head does
not agree with ATOM."
  (multiple-value-bind (bindings agree-p) (match-head (prepared-head prepared) atom)
    (unless agree-p
      (return-from rule-reason nil))
    (let* ((rule (prepared-rule prepared))
           (complete-p nil)
           (failed
             (map-choices prepared (make-choice :bindings bindings) model store
                          ;; an undecided answer that nobody handles: that fact does not count as covering
                          (lambda (question) (ask-store store question (constantly nil)))
                          (lambda (number table)
                            (declare (ignore number))
                            (values 0 (fill-pointer (table-log table))))
                          (lambda (choice)
                            (setf complete-p t)
                            (multiple-value-bind (core infeasible-p) (choice-core prepared choice store)
                              (when infeasible-p
                                (return-from rule-reason
                                  (clp:make-reason :rule rule :kind :constraints :core core))))))))
      (cond (complete-p
             ;; only on a model that is not complete: every complete choice has constraints that can hold
             (clp:make-reason :rule rule :kind :constraints))
            (t
             (clp:make-reason :rule rule
                              :kind (ecase (plan-step-kind failed)
                                      (:atom :no-match)
                                      (:negation :negation)
                                      (:builtin :builtin))
                              :literal (plan-step-literal failed)
                              :index (plan-step-index failed)))))))

(defun why-not (model rules atom store)
  "The WHY-NOT of the ground ATOM over MODEL: one reason per rule of RULES whose head agrees, in order."
  (clp:make-why-not :fact atom
                    :reasons (loop for rule in rules
                                   for reason = (rule-reason (prepare-rule rule) model atom store)
                                   when reason
                                     collect reason)))
