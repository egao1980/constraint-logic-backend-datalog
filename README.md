# constraint-logic-backend-datalog

The first backend of [`constraint-logic-protocol`](https://github.com/egao1980/constraint-logic-protocol) for [cl-stack](https://github.com/egao1980/cl-stack): bottom-up, semi-naive evaluation of constraint Datalog, stratum by stratum, with covering by one fact in both directions and a step budget on the relations that recurse through a constraint variable. The store is an exact `optimize-protocol` backend (`optimize-backend-simplex`, which this system depends on).

**Status:** 0.1.0 (slice CL0, Track L). Brief and the full contract: [cl-stack/docs/capabilities/constraint-logic.md](https://github.com/egao1980/cl-stack/blob/main/docs/capabilities/constraint-logic.md), section "CL0 contract".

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

- `datalog-backend`: capabilities `(:negation :builtins :explain)`.
- `(datalog-backend-statistics backend)` → `(:rounds n :derived n :kept n :subsumed n)` of its last evaluation.
- Needs `constraint-logic-protocol` 0.1.1. An evaluation stops, incomplete, at the step budget (`:steps`), at a question the store leaves open (`:store`) and at a derived fact whose numbers are larger than `*constraint-logic-size-limit*` (`:size`); each is signalled as `constraint-logic-budget-exceeded` with `store-value` first. A stop leaves the model as it was: no fact of a stopped program covers another.
- `why-not` tries the literals in the order of the rule's body with the head's variables bound by the atom, says `:incomplete` when the rule would derive the atom from what a stopped evaluation derived, and returns NIL, NIL when the store leaves a question it needs open.

## Tests

`constraint-logic-backend-datalog/tests` runs the backend's own laws and the conformance suite of `constraint-logic-protocol`.

## License

MIT.
