# constraint-logic-backend-datalog

The first backend of [`constraint-logic-protocol`](https://github.com/egao1980/constraint-logic-protocol) for [cl-stack](https://github.com/egao1980/cl-stack): bottom-up, semi-naive evaluation of constraint Datalog, stratum by stratum, with covering by one fact in both directions and a step budget on the relations that recurse through a constraint variable. The store is an exact `optimize-protocol` backend (`optimize-backend-simplex`, which this system depends on).

**Status:** 0.4.0 (slices CL0 to CL3, Track L). Brief and the full contract: [cl-stack/docs/capabilities/constraint-logic.md](https://github.com/egao1980/cl-stack/blob/main/docs/capabilities/constraint-logic.md), sections "CL0 contract" to "CL3 contract".

```lisp
(asdf:load-system "constraint-logic-backend-datalog")   ; sets *constraint-logic-backend* when it is NIL
(use-package :constraint-logic-protocol)

(defvar *p*
  (make-program
   :rules '((rule (reach ?x ?t) :- (start ?x) (:where (>= ?t 0) (<= ?t 10)))
            (rule (reach ?y ?t) :- (reach ?x ?t0) (edge ?x ?y ?d)
              (:where (>= ?t (+ ?t0 ?d)) (<= ?t 10))))
   :facts '((start a) (edge a b 3) (edge b a 2) (edge b c 4))))

(query *p* '(reach c ?t))        ; => (reach c ?t) with ((>= ?t 7) (<= ?t 10))
(program-complete-p *p*)         ; => T: covering ended the recursion within the budget
```

- `datalog-backend`: capabilities `(:negation :builtins :explain :incremental)`.
- `(datalog-backend-statistics backend)` → `(:rounds n :derived n :kept n :subsumed n)` of its last evaluation; after an update the counts are of that update.
- `(datalog-backend-update-statistics backend)` → `(:mode m :retracted n)` of its last evaluation: `:incremental` or `:from-nothing`, and the number of facts of the model before that an update removed.
- Both readers answer from one record for each backend object: that of the last evaluation or update of any program on it. Programs made without `:backend` share the default backend, so read the statistics right after the write, or give a program its own `(make-instance 'datalog-backend)`.
- Needs `constraint-logic-protocol` 0.4.0. An evaluation stops, incomplete, at the step budget (`:steps`), at a question the store leaves open (`:store`) and at a derived fact whose numbers are larger than `*constraint-logic-size-limit*` (`:size`); each is signalled as `constraint-logic-budget-exceeded` with `store-value` first. Every fact of a stopped program holds, and none covers another.
- `why-not` tries the literals in the order of the rule's body with the head's variables bound by the atom, and for each literal the facts in the order of the model (`constrained-fact<`). So its reasons and cores depend on the rules and the facts of the model, not on the order of the base facts or on earlier writes. It says `:incomplete` when the rule would derive the atom from what a stopped evaluation derived, and returns NIL, NIL when the store leaves a question it needs open.

## Integer and Boolean variables

`(:integer ?x)` and `(:boolean ?x)` are constraints. The protocol and its store do the work of kinds; this backend evaluates as before.

```lisp
(defvar *w*
  (make-program
   :rules '((rule (fits ?w ?t) :- (window ?w ?lo ?hi)
              (:where (:integer ?t) (>= (* 2 ?t) ?lo) (<= (* 2 ?t) ?hi))))
   :facts '((window a 1 1) (window b 1 7))))

(query *w* '(fits b ?t))         ; => (fits b ?t) with ((:integer ?t) (>= ?t 1) (<= ?t 3))
(why-not *w* '(fits a 1/2))      ; one reason, :constraints, with the core (((:integer 1/2) :rule 0))
```

- **The core of a `:constraints` reason** lists first the rows that cannot hold together over the integer points, then the kind declarations of the variables in those rows, each with its origin: `((:integer ?t) :rule 0)`, `((:integer ?a) :premise 1 fact)`. A declaration over a constant that does not hold is a core alone.
- **`why-not` can be undecided.** With integer variables the store may not find a core, or a point, within its budget. That is the `:store` signal, and NIL, NIL when nobody answers it; it is never reported as `:incomplete`. With unbounded integer variables a question can stay open at every budget, so a handler that answers `store-value` each time must stop by itself.
- **Elimination.** A rule whose head leaves out an integer variable that cannot be eliminated exactly stops the evaluation with the error `constraint-logic-unsupported`, feature `:integer-elimination`. Whether that happens can depend on the order of the rules and of the writes: the rule is refused when it meets a fact it cannot eliminate from before a wider fact, from which it can, has covered that one.
- **0-1 questions on another backend** are the store's choice: `(make-program … :store (make-store :zero-one-backend b))`. This backend takes no option for it, and the model is the same with and without.

## Optimisation in queries

`query-optima`, `query-best` and their soft constraints are the protocol's, over the model this backend keeps, and need nothing from it. On the program `*p*` above:

```lisp
;; the earliest time each place is reached
(mapcar #'optimum-atom (query-optima *p* '(reach ?x ?t) '(:minimize ?t)))
;; => ((reach a 0) (reach b 3) (reach c 7))
(mapcar #'optimum-atom (best-answer-optima (query-best *p* '(reach ?x ?t) '(:minimize ?t) :where '((>= ?t 1)))))
;; => ((reach a 1))
```

## Updates

```lisp
(update *p* :assert '((edge c d 1)) :retract '((edge b a 2)))   ; => a delta, T
(datalog-backend-update-statistics (program-backend *p*))       ; => (:mode :incremental :retracted …)
```

A write on a complete program, a retraction too, is evaluated from the model before it and the change; the model, the delta and the proofs are those of an evaluation from nothing. The statistics are those of the last write on that backend object, whichever program it was on. The model before a write is never changed.

**What a write keeps.** A fact stays when its proof rests on no retracted fact and needs no atom absent that holds now, and, where its stratum lost a fact, when the premises of its proof in that stratum stay too. A premise that another fact had covered is not in the model and so does not stay: the fact derived from it is dropped, and derived again if it still holds. A lost fact is looked for again with the rules' heads bound by it, which also brings back what it had covered.

**What a write is charged.** The budget of a write is charged for the facts that write keeps, and a fact that is dropped and derived again is one of them. So a complete write can take many more steps than its delta has facts, and a budget sized by the change can stop it. Counting from 0 to 30 with a second start at 10, the retraction of that start removes one fact and takes 21 steps, because the proofs of the numbers from 10 to 30 rested on it.

**What a stopped write leaves.** A write on a program that is not complete is evaluated from nothing. A write stopped at a budget leaves a model in which every fact holds and none covers another. Every base fact is in it or covered by a fact of it, with one exception: when the store leaves open whether one of two base facts covers the other and nobody answers the `:store` signal, one of the two is left out until a later write decides it. (An evaluation from nothing that stops at such a question while it loads the base facts leaves out the base facts after it too.)

## Cost

The store is asked only what the bounds written in the facts do not answer, and a join finds its facts by a constant of the atom. Seconds are the least of three runs on a shared Windows machine, SBCL 2.6.11.

| Program | Size | 0.1.0: store calls, seconds | 0.2.0: store calls, seconds |
|---|---|---|---|
| transitive closure over interval edges | 8 edges | 1620, 0.028 | 44, 0.004 |
| | 16 edges | 20808, 0.23 | 152, 0.019 |
| | 32 edges | 296208, 2.7 | 560, 0.10 |
| ground chain, transitive closure | 100 edges | 0, 0.06 | 0, 0.06 |
| | 200 edges | 0, 0.33 | 0, 0.30 |

## Tests

`constraint-logic-backend-datalog/tests` runs the backend's own laws and the conformance suite of `constraint-logic-protocol`.

## License

MIT.
