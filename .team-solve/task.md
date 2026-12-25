---
system: constraint-logic-backend-datalog
test-system: constraint-logic-backend-datalog/tests
brief: ../lane-cl-stack-clp-cl0-5e8c/docs/capabilities/constraint-logic.md
---

# constraint-logic-backend-datalog 0.1.0: the backend

Implement `constraint-logic-backend-datalog` 0.1.0 as the brief's section **"CL0 contract: constraint-logic-protocol 0.1.0, constraint-logic-backend-datalog 0.1.0"** says, chiefly its parts "Programs" (the model, the budget), "Proofs and reasons", "The backend side" and "Conformance". Everything in that section is a locked decision. It needs `constraint-logic-protocol` 0.1.0 implemented (the sibling slice, `../constraint-logic-protocol`): the protocol reads and checks the program, keeps base facts canonical and answers `query` and `holds-p`; this backend evaluates and explains.

## The slice

In `src/`, in the package `constraint-logic-backend-datalog`, using only what `constraint-logic-protocol`, `logic-protocol` and `optimize-protocol` export:

- **`datalog-backend`** with the capabilities `(:negation :builtins :explain)`.
- **`backend-evaluate`**: bottom-up, stratum by stratum (`logic-protocol:stratify`), semi-naive; one step of a rule as the brief's "The model" says; a derived fact through `canonical-fact`; covering by one fact in both directions through `fact-covers-p`; the step budget on the budgeted relations with `signal-budget-exceeded`; the store's undecided answers turned into the budget condition with the reason `:store`.
- **`backend-facts`**, **`backend-explain`** (the proof recorded when the fact was kept), **`backend-why-not`** (one reason per rule whose head agrees; the furthest literal; irreducible cores through `store-core`).
- **`datalog-backend-statistics`**.
- **Loading the system** sets `*constraint-logic-backend*` to a `datalog-backend` when it is NIL.

The class is there; every method and `datalog-backend-statistics` signal `constraint-logic-backend-datalog: not implemented: <name>`; the load-time default is not there. The file layout of `src/` is a suggestion.

**Only the public API of other systems**, the protocol included. No `pkg::name`, no `find-symbol`. Something missing is reported on its owner, not worked around: `logic-protocol` exports no evaluator for built-ins (the six comparisons are a few lines here; `glob` and `prefix` never reach a backend) and no constructor for its proofs (not needed: proofs are this protocol's).

## Not edited

`tests/`, the protocol's `tests/` and `tests/conformance/`, this file and the brief. No assertion is deleted or skipped.

## The tests

`constraint-logic-backend-datalog/tests` (Rove): this package's 14 cases, then the conformance suite of `constraint-logic-protocol` (90 cases, unmodified) on `(make-instance 'datalog-backend)`.

| File | Cases | What |
|---|---|---|
| `tests/backend.lisp` | 14 | the class, capabilities, the default set by loading, statistics: keys, the panels' counts, semi-naive visible in `:derived`, the counts adding up, last evaluation, no sharing |
| `tests/main.lisp` | 0 | `run-with-datalog`: this package's suite, then `run-conformance` |
| protocol `tests/conformance/datalog.lisp`, `constraints.lisp` | 44 | agreement with `logic-backend-datalog` on programs without `:where` (fixed and 16 generated); constrained models, agreement with grounded versions on integer grids, samples and bounds, covering |
| protocol `tests/conformance/termination.lisp`, `explain.lisp`, `conditions.lisp` | 46 | the step budget, Example 7.1, the store's budget, the store a ground program never asks; proofs replayed, why-not and cores; conditions and restarts |

- **Done** is `cl-repo test` passing in a fresh image: the 14 cases and the 90.

## Points the tests fix where the contract leaves room

- **Statistics** (the brief defines the three counts): `:derived` counts a head once per choice of facts that derives it, also when a fact of the model then covers it; a choice whose constraints cannot hold is not counted. The panels give 16 derived, 8 kept, 0 subsumed; a chain of 12 edges gives 78 and 78. `:rounds` is positive after an evaluation and otherwise not pinned. With base facts that do not cover each other: model = base facts + kept - subsumed.
- **Steps** are kept derived facts of budgeted relations only; base facts are no steps. The signal comes before the step that would pass the budget, so a budget that is exactly enough signals nothing and the program is complete. The first signal reports the write's budget; what a later one reports is not pinned.
- **A stopped evaluation** leaves the strata above alone: with negation above a budgeted relation nothing of the upper stratum is derived. What is there must be covered by the full model.
- **The store's budget**: every undecided answer of `canonical-fact` or `fact-covers-p` goes through `signal-budget-exceeded :store <the store's budget>`; with `store-value n` the same question is asked again with `:budget n`. Not handled: the evaluation stops as for steps.
- **A ground program without constraints asks the store nothing**: not for evaluation, facts, proofs or why-nots (a counting store checks it), and it runs with no optimize backend bound.
- **Derived facts keep the head's variable names**; the model is sorted by `constrained-fact<`.
- **Proofs** are checked by replaying each step: the head under `proof-bindings`, `proof-constraints` and the premises' facts (their variables renamed apart and tied to the body atom's arguments by equalities) through `canonical-fact` give `proof-fact` up to names. `proof-bindings` holds constants bound by body atoms only, in `rule-variables` order; `proof-constraints` are the rule's constraints under those bindings, as written; `proof-builtins` are the built-ins under the bindings, in body order.
- **Cores**: an entry is `(constraint :rule i)` or `(constraint :premise j fact)`; premise constraints are written over the rule's variables; the order of a core is not pinned, its irreducibility is checked with an exact store.
- **Not pinned**: which of several derivations a proof shows, the order of rules within a round, `:rounds`.

## A choice that passes (not required)

The tests were written against a throwaway prototype, never committed (SBCL 2.6.11, Windows x86-64): per relation a hash table of ground facts and a list of facts with variables; rounds per stratum with a delta list, each rule fired once per positive atom taken from the delta; `add-fact` asks covering only against facts of the same relation, charges the budget before keeping, then removes what the new fact covers; a table from fact to its proof; why-not by depth-first search in body order that remembers the furthest failure and takes the first complete choice to `store-core`.

## What is hard

Example 7.1 and the cycle programs fix the order of the covering test and the budget charge exactly: cover first (a covered fact is no step), charge, keep, then remove. The store's undecided answers have to be re-asked at the place they arose, inside `add-fact`, not at the top of the round.
