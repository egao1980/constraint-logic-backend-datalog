(in-package #:constraint-logic-backend-datalog)

;;; The model: per relation an append-only log of entries. A fact that a later one covers stays in the log
;;; with LIVE-P false. Nothing here asks the store.

(defstruct (entry (:copier nil) (:predicate nil))
  "One fact of a model: the canonical FACT, the PROOF of the step that kept it, its INDEX in the log of its
relation, and LIVE-P, false once a later fact covers it."
  (fact nil :read-only t)
  (proof nil :read-only t)
  (index 0 :type fixnum :read-only t)
  (live-p t :type boolean))

(defun make-log ()
  "An empty log: an adjustable vector with a fill pointer, to which PUSH-ENTRY appends entries."
  (make-array 8 :adjustable t :fill-pointer 0))

(defstruct (table (:copier nil) (:predicate nil))
  "The facts of one relation. LOG: every entry in the order it was kept. OPEN: the entries of LOG whose fact
has variables, in that order. GROUND: pattern -> the live entry of a ground fact. During an evaluation
LOG[0, OLD) are the facts older than the last round, LOG[OLD, NEW) those the last round kept, and what lies
beyond NEW is being kept by the round that runs. SORTED: the live facts by CONSTRAINED-FACT<, set when the
evaluation ends."
  (log (make-log) :type vector :read-only t)
  (open (make-log) :type vector :read-only t)
  (ground (make-hash-table :test 'equal) :type hash-table :read-only t)
  (old 0 :type fixnum)
  (new 0 :type fixnum)
  (sorted '() :type list))

(defclass model ()
  ((tables :initform (make-hash-table :test 'equal) :reader model-tables
           :documentation "Relation -> TABLE.")
   (proofs :initform (make-hash-table :test 'eq) :reader model-proofs
           :documentation "Fact object -> its proof, for the live facts. Filled when the evaluation ends.")
   (sorted :initform '() :accessor model-sorted
           :documentation "The live facts of every relation by CONSTRAINED-FACT<. Set when the evaluation ends."))
  (:documentation "What BACKEND-EVALUATE returns: the facts and the proof of each. It holds nothing of the
backend, the store or the evaluation that made it."))

(defun model-table (model relation)
  "The table of RELATION in MODEL, or NIL."
  (values (gethash relation (model-tables model))))

(defun ensure-table (model relation)
  "The table of RELATION in MODEL, made when there is none."
  (or (model-table model relation)
      (setf (gethash relation (model-tables model)) (make-table))))

(defun push-entry (table fact proof)
  "Keep FACT with PROOF at the end of TABLE. Returns the entry."
  (let ((entry (make-entry :fact fact :proof proof :index (fill-pointer (table-log table)))))
    (vector-push-extend entry (table-log table))
    (if (clp:constrained-fact-ground-p fact)
        (setf (gethash (clp:constrained-fact-pattern fact) (table-ground table)) entry)
        (vector-push-extend entry (table-open table)))
    entry))

(defun kill-entry (table entry)
  "ENTRY of TABLE is covered by another fact: it is no fact of the model any more."
  (setf (entry-live-p entry) nil)
  (let ((fact (entry-fact entry)))
    (when (clp:constrained-fact-ground-p fact)
      (remhash (clp:constrained-fact-pattern fact) (table-ground table))))
  entry)

(defun ground-entry (table pattern)
  "The live entry of the ground fact PATTERN in TABLE, or NIL."
  (values (gethash pattern (table-ground table))))

(defun map-live-entries (function vector &key (start 0) end)
  "Call FUNCTION on each live entry of VECTOR, a log, at the positions from START below END (the fill pointer
at the time of the call). Entries pushed while this runs are not visited when END is left out."
  (declare (type function function) (type vector vector) (type fixnum start))
  (let ((limit (or end (fill-pointer vector))))
    (declare (type fixnum limit))
    (loop for i of-type fixnum from start below limit
          do (let ((entry (aref vector i)))
               (when (entry-live-p entry)
                 (funcall function entry))))))

(defun finish-model (model)
  "Sort the live facts of MODEL and index their proofs. Called once, when the evaluation ends or stops."
  (let ((all '()))
    (maphash (lambda (relation table)
               (declare (ignore relation))
               (let ((facts '()))
                 (map-live-entries (lambda (entry)
                                     (push (entry-fact entry) facts)
                                     (setf (gethash (entry-fact entry) (model-proofs model))
                                           (entry-proof entry)))
                                   (table-log table))
                 (setf (table-sorted table) (sort facts #'clp:constrained-fact<))
                 (setf all (append (table-sorted table) all))))
             (model-tables model))
    (setf (model-sorted model) (sort all #'clp:constrained-fact<))
    model))

(defun model-facts (model &optional (relation nil relation-p))
  "The facts of MODEL, of RELATION when given, sorted by CONSTRAINED-FACT<. A fresh list."
  (copy-list (if relation-p
                 (let ((table (model-table model relation)))
                   (and table (table-sorted table)))
                 (model-sorted model))))

(defun model-proof (model fact)
  "The proof recorded for FACT, a fact of MODEL (the object, or one equal to it up to names), or NIL."
  (or (values (gethash fact (model-proofs model)))
      (let ((table (model-table model (lp:atom-relation (clp:constrained-fact-pattern fact)))))
        (when table
          (map-live-entries (lambda (entry)
                              (when (clp:constrained-fact= (entry-fact entry) fact)
                                (return-from model-proof (entry-proof entry))))
                            (table-log table))
          nil))))
