(in-package #:constraint-logic-backend-datalog)

;;; The model: per relation an append-only log of entries. A fact that a later one covers stays in the log
;;; with LIVE-P false. Nothing here asks the store.

(defstruct (entry (:copier nil) (:predicate nil))
  "One fact of a model: the canonical FACT, the PROOF of the step that kept it, its BOX (see FACT-BOX), its INDEX
in the log of its relation, and LIVE-P, false once a later fact covers it."
  (fact nil :read-only t)
  (proof nil :read-only t)
  (box #() :type simple-vector :read-only t)
  (index 0 :type fixnum :read-only t)
  (live-p t :type boolean))

(defun make-log ()
  "An empty log: an adjustable vector with a fill pointer, to which PUSH-ENTRY appends entries."
  (make-array 8 :adjustable t :fill-pointer 0))

(defstruct (argument-index (:copier nil) (:predicate nil))
  "The entries of a log by their argument at one position. CONSTANTS: constant -> the log of the entries that have
it there. VARIABLES: the entries that have a variable there. Each in the order of the log indexed."
  (constants (make-hash-table :test 'equal) :type hash-table :read-only t)
  (variables (make-log) :type vector :read-only t))

(defstruct (table (:copier nil) (:predicate nil))
  "The facts of one relation. LOG: every entry in the order it was kept. OPEN: the entries of LOG whose fact
has variables, in that order. GROUND: pattern -> the live entry of a ground fact. INDEXES: ((position .
ARGUMENT-INDEX) ...), made when a join first asks for the position; :NONE once the evaluation ended, so that
reading a model does not change it. During an evaluation LOG[0, OLD) are the facts older than the last round,
LOG[OLD, NEW) those the last round kept, and what lies beyond NEW is being kept by the round that runs.
LOG[0, MARK) are the facts an update took over from the model before; from nothing MARK is 0. SORTED: the live
entries by CONSTRAINED-FACT< of their facts, SORTED-OPEN: those of them whose fact has variables; both set when
the evaluation ends. The order of LOG depends on the writes that led to the model, that of SORTED does not."
  (log (make-log) :type vector :read-only t)
  (open (make-log) :type vector :read-only t)
  (ground (make-hash-table :test 'equal) :type hash-table :read-only t)
  (indexes '() :type (or list (eql :none)))
  (old 0 :type fixnum)
  (new 0 :type fixnum)
  (mark 0 :type fixnum)
  (sorted '() :type list)
  (sorted-open '() :type list))

(defclass model ()
  ((tables :initform (make-hash-table :test 'equal) :reader model-tables
           :documentation "Relation -> TABLE.")
   (proofs :initform (make-hash-table :test 'eq) :reader model-proofs
           :documentation "Fact object -> its proof, for the live facts. Filled when the evaluation ends.")
   (sorted :initform '() :accessor model-sorted
           :documentation "The live entries of every relation by CONSTRAINED-FACT< of their facts. Set when the
evaluation ends."))
  (:documentation "What BACKEND-EVALUATE returns: the facts and the proof of each. It holds nothing of the
backend, the store or the evaluation that made it."))

(defun model-table (model relation)
  "The table of RELATION in MODEL, or NIL."
  (values (gethash relation (model-tables model))))

(defun ensure-table (model relation)
  "The table of RELATION in MODEL, made when there is none."
  (or (model-table model relation)
      (setf (gethash relation (model-tables model)) (make-table))))

(defun index-entry (index position entry)
  "Put ENTRY, the newest of its log, into INDEX, the ARGUMENT-INDEX of POSITION."
  (let ((box (entry-box entry)))
    ;; a shorter fact agrees with no atom that has an argument at POSITION
    (when (< position (length box))
      (let ((argument (svref box position)))
        (vector-push-extend entry
                            (if (consp argument)
                                (argument-index-variables index)
                                (let ((constants (argument-index-constants index)))
                                  (or (gethash argument constants)
                                      (setf (gethash argument constants) (make-log))))))))))

(defun table-index (table position)
  "The ARGUMENT-INDEX of TABLE at POSITION, made when there is none; NIL for a table of a finished model."
  (let ((indexes (table-indexes table)))
    (unless (eq indexes :none)
      (or (cdr (assoc position indexes))
          (let ((index (make-argument-index)))
            (loop for entry across (table-log table)
                  do (index-entry index position entry))
            (push (cons position index) (table-indexes table))
            index)))))

(defun push-entry (table fact proof &optional (box (fact-box fact)))
  "Keep FACT, whose box is BOX, with PROOF at the end of TABLE. Returns the entry."
  (let ((entry (make-entry :fact fact :proof proof :box box :index (fill-pointer (table-log table)))))
    (vector-push-extend entry (table-log table))
    (if (clp:constrained-fact-ground-p fact)
        (setf (gethash (clp:constrained-fact-pattern fact) (table-ground table)) entry)
        (vector-push-extend entry (table-open table)))
    (loop for (position . index) in (table-indexes table)
          do (index-entry index position entry))
    entry))

(defun kill-entry (table entry)
  "ENTRY of TABLE is covered by another fact, or given up by a stopped update: it is no fact of the model any more."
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

(defun first-from (vector start)
  "The place in VECTOR, entries in the order of their log, of the first whose index is START or more."
  (declare (type vector vector) (type fixnum start))
  (let ((low 0) (high (fill-pointer vector)))
    (declare (type fixnum low high))
    (loop while (< low high)
          do (let ((middle (ash (+ low high) -1)))
               (if (< (entry-index (aref vector middle)) start)
                   (setf low (1+ middle))
                   (setf high middle))))
    low))

(defun map-merged-entries (function one other start end)
  "Call FUNCTION on each live entry of ONE and of OTHER, two parts of one log without a common entry, whose index
is START or more and below END, in the order of the log."
  (declare (type function function) (type vector one other) (type fixnum start end))
  (let ((i (first-from one start)) (j (first-from other start)))
    (declare (type fixnum i j))
    (flet ((next (vector place)
             (declare (type fixnum place))
             (when (< place (fill-pointer vector))
               (let ((entry (aref vector place)))
                 (and (< (entry-index entry) end) entry)))))
      (loop
        (let ((a (next one i)) (b (next other j)))
          (cond ((and a (or (null b) (< (entry-index a) (entry-index b))))
                 (incf i)
                 (when (entry-live-p a) (funcall function a)))
                (b
                 (incf j)
                 (when (entry-live-p b) (funcall function b)))
                (t (return))))))))

(defun table-grown-p (table)
  "Did the evaluation add an entry to TABLE, beyond those an update took over?"
  (< (table-mark table) (fill-pointer (table-log table))))

(defun table-finished-p (table)
  "Did the evaluation that made TABLE end? Then its SORTED and SORTED-OPEN are set."
  (eq (table-indexes table) :none))

(defun map-open-entries (function table)
  "Call FUNCTION on each live entry of TABLE whose fact has variables: in the order of the model when the
evaluation ended, in that of the log before."
  (declare (type function function))
  (if (table-finished-p table)
      (mapc function (table-sorted-open table))
      (map-live-entries function (table-open table)))
  nil)

(defun finish-model (model &optional before)
  "Sort the live entries of MODEL and index their proofs. Called once, when the evaluation ends or stops. BEFORE
is the model an update started from: the facts taken over from it keep its order, so only those added are sorted."
  (let ((all-added '())
        ;; a fact taken over -> its entry in MODEL
        (taken-over (make-hash-table :test 'eq)))
    (flet ((in-order (sorted-before added)
             ;; MERGE destroys its lists: both are fresh, SORTED-BEFORE is only read
             (merge 'list
                    (loop for entry-before in sorted-before
                          for entry = (gethash (entry-fact entry-before) taken-over)
                          when entry
                            collect entry)
                    (sort added #'clp:constrained-fact< :key #'entry-fact)
                    #'clp:constrained-fact< :key #'entry-fact)))
      (maphash (lambda (relation table)
                 (let ((added '())
                       (table-before (and before (model-table before relation))))
                   (map-live-entries (lambda (entry)
                                       (let ((fact (entry-fact entry)))
                                         (setf (gethash fact (model-proofs model)) (entry-proof entry))
                                         (if (< (entry-index entry) (table-mark table))
                                             (setf (gethash fact taken-over) entry)
                                             (push entry added))))
                                     (table-log table))
                   (setf all-added (append added all-added)
                         (table-indexes table) :none
                         (table-sorted table) (in-order (and table-before (table-sorted table-before))
                                                        (copy-list added)))
                   (unless (zerop (fill-pointer (table-open table)))
                     (setf (table-sorted-open table)
                           (remove-if #'clp:constrained-fact-ground-p (table-sorted table) :key #'entry-fact)))))
               (model-tables model))
      (setf (model-sorted model) (in-order (and before (model-sorted before)) all-added)))
    model))

(defun model-facts (model &optional (relation nil relation-p))
  "The facts of MODEL, of RELATION when given, sorted by CONSTRAINED-FACT<. A fresh list."
  (mapcar #'entry-fact
          (if relation-p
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
