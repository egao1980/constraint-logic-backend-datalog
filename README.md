# constraint-logic-backend-datalog

The first backend of [`constraint-logic-protocol`](https://github.com/egao1980/constraint-logic-protocol) for [cl-stack](https://github.com/egao1980/cl-stack): bottom-up, semi-naive evaluation of constraint Datalog, stratum by stratum, with covering by one fact in both directions and a step budget on the relations that recurse through a constraint variable. The store is an exact `optimize-protocol` backend (`optimize-backend-simplex`, which this system depends on).

**Status:** 0.2.0 (slices CL0 and CL1, Track L). Brief and the full contract: [cl-stack/docs/capabilities/constraint-logic.md](https://github.com/egao1980/cl-stack/blob/main/docs/capabilities/constraint-logic.md), sections "CL0 contract" and "CL1 contract".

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
- Needs `constraint-logic-protocol` 0.2.0. An evaluation stops, incomplete, at the step budget (`:steps`), at a question the store leaves open (`:store`) and at a derived fact whose numbers are larger than `*constraint-logic-size-limit*` (`:size`); each is signalled as `constraint-logic-budget-exceeded` with `store-value` first. A stop leaves the model as it was: no fact of a stopped program covers another.
- `why-not` tries the literals in the order of the rule's body with the head's variables bound by the atom, says `:incomplete` when the rule would derive the atom from what a stopped evaluation derived, and returns NIL, NIL when the store leaves a question it needs open.

## Updates

```lisp
(update *p* :assert '((edge c d 1)) :retract '((edge b a 2)))   ; => a delta, T
(datalog-backend-update-statistics (program-backend *p*))       ; => (:mode :incremental :retracted …)
```

A write on a complete program, a retraction too, is evaluated from the model before it and the change; the model, the delta and the proofs are those of an evaluation from nothing. A fact stays when its proof rests on no retracted fact and needs no atom absent that holds now. A lost fact is looked for again with the rules' heads bound by it, which also brings back what it had covered. The budget of a write is charged for the facts that write keeps. A write on a program that is not complete is evaluated from nothing. A write stopped at a budget leaves a model in which every fact holds and none covers another, but a base fact whose covering the written bounds do not decide can be missing from it until the next write, which evaluates from nothing. The model before a write is never changed.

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
