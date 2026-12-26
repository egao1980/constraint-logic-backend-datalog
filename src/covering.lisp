(in-package #:constraint-logic-backend-datalog)

;;; What written bounds answer without the store. The filters only refuse: CLP:FACT-COVERS-P alone says that one
;;; fact covers another, and CLP:CANONICAL-FACT that constraints can hold; what stands here says, for some, that
;;; the answer is no. It is read from the constraints as they are written.

(defun written-bound (operator variable constraints)
  "The number N of the first (OPERATOR VARIABLE N) in CONSTRAINTS, or NIL. In a canonical fact the bounds of a
variable are its least and its greatest value, over the integer points when the fact has integer variables, so a
point of the fact has N. The kind declarations before them, (:integer VARIABLE), are no bounds and are passed over."
  (loop for constraint in constraints
        when (and (eq (first constraint) operator)
                  (eq (second constraint) variable)
                  (rationalp (third constraint)))
          return (third constraint)))

(defun fact-box (fact)
  "What the canonical FACT says of each argument alone: a vector with, for each argument of its pattern, the
constant, or (lower . upper) for a variable, NIL for a side without a written bound. (A constant is no cons.)"
  (let ((constraints (clp:constrained-fact-constraints fact)))
    (map 'simple-vector
         (lambda (argument)
           (if (lp:logic-variable-p argument)
               (cons (written-bound '>= argument constraints)
                     (written-bound '<= argument constraints))
               argument))
         (lp:atom-args (clp:constrained-fact-pattern fact)))))

(defun argument-apart-p (general specific)
  "Does the argument SPECIFIC of a fact have a value that the argument GENERAL of another has not? Both as in a
FACT-BOX. True only when what is written shows it: a side without a bound and a float show nothing."
  (cond ((or (floatp general) (floatp specific)) nil)
        ;; a constant is met by itself only: a variable of a canonical fact has more than one value
        ((atom general) (not (equal general specific)))
        (t
         (destructuring-bind (lower . upper) general
           (if (atom specific)
               (or (not (rationalp specific))
                   (and lower (< specific lower))
                   (and upper (> specific upper)))
               (or (and lower (car specific) (< (car specific) lower))
                   (and upper (cdr specific) (> (cdr specific) upper))))))))

(defun cannot-cover-p (general specific)
  "Do the boxes GENERAL and SPECIFIC of two canonical facts show that the first cannot cover the second? Each
position is tested alone: an atom of the second has a value there that no atom of the first has. NIL says
nothing, and the question is for CLP:FACT-COVERS-P."
  (declare (type simple-vector general specific))
  (or (/= (length general) (length specific))
      (loop for mine across general
            for theirs across specific
              thereis (argument-apart-p mine theirs))))

(defun cannot-hold-p (constraints)
  "Do the bounds written in CONSTRAINTS, those of the forms (>= term number) and (<= term number), show that they
cannot hold together: is a number outside a bound, or a variable left without a value? NIL says nothing. A kind
declaration has no NUMBER and is passed over: whether an integer lies between two bounds is the store's to say."
  (let ((ranges '()))                   ; (variable lower . upper)
    ;; not (operator term &optional number): LOOP destructures no lambda list, NUMBER would always be NIL
    (loop for (operator term . rest) in constraints
          for number = (first rest)
          do (when (and (member operator '(>= <=)) (rationalp number))
               (cond ((rationalp term)
                      (unless (if (eq operator '>=) (>= term number) (<= term number))
                        (return t)))
                     ((lp:logic-variable-p term)
                      (let ((range (or (cdr (assoc term ranges))
                                       (cdr (first (push (list* term nil nil) ranges))))))
                        (if (eq operator '>=)
                            (when (or (null (car range)) (> number (car range)))
                              (setf (car range) number))
                            (when (or (null (cdr range)) (< number (cdr range)))
                              (setf (cdr range) number)))
                        (when (and (car range) (cdr range) (> (car range) (cdr range)))
                          (return t)))))))))
