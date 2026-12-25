---
system: constraint-logic-backend-datalog
test-system: constraint-logic-backend-datalog/tests
brief: ../lane-cl-stack-clp-cl1-4b7d/docs/capabilities/constraint-logic.md
---

# constraint-logic-backend-datalog 0.2.0: incremental updates

Implement the backend side of slice CL1 as the brief's section **"CL1 contract: constraint-logic-protocol 0.2.0, constraint-logic-backend-datalog 0.2.0"** says, chiefly "Readings of the lane (CL1)" 3, 4, 6 and 8 and "constraint-logic-backend-datalog 0.2.0". Everything in that section is a locked decision. The CL0 contract stays in force. It needs `constraint-logic-protocol` 0.2.0 **published first** (the sibling slice): `backend-update`, deltas and the capability come from there.

## The slice

In `src/`, in the package `constraint-logic-backend-datalog`, using only what `constraint-logic-protocol`, `logic-protocol` and `optimize-protocol` export:

- **`backend-update`** on `datalog-backend`, and `:incremental` among the capabilities.
- **Assertions** semi-naive from the model before; **retractions** remove what rested on the retracted facts and derive again what has another derivation, including the facts a removed fact had covered; strata that negate a changed relation follow.
- **The model given is not changed.** The protocol keeps it when the write does not return, and may hand it to another write.
- **Proofs** after a write rest on base facts of the program only.
- **Statistics**: `datalog-backend-statistics` counts the work of the last evaluation; `datalog-backend-update-statistics` → `(:mode m :retracted n)`.
- **The pre-filter of covering** (issue #2): do not ask the store what the bounds of a position or a constant answer.

In place: the export and a stub of `datalog-backend-update-statistics` that signals `constraint-logic-backend-datalog: not implemented: datalog-backend-update-statistics`. The backend does not list `:incremental` and has no `backend-update` method.

**Only the public API of other systems**, the protocol included. No `pkg::name`, no `find-symbol`. Something missing is reported on its owner, not worked around.

The version bump to 0.2.0, the floor of the protocol dependency, the README and the docstrings are yours.

## Not edited

`tests/`, the protocol's `tests/` and `tests/conformance/`, this file and the brief. No assertion is deleted or skipped.

## The tests

`constraint-logic-backend-datalog/tests` (Rove): this package's 31 cases (19 from CL0, 12 new), then the conformance suite of the protocol (371 cases: 122 from CL0, 249 new) on `(make-instance 'datalog-backend)`.

| File | Cases | What |
|---|---|---|
| `tests/update.lisp` | 12 | the capability; the second statistics reader; what an assertion may cost (chain, facts no rule reads, the panels, a covering fact, steps); what is evaluated from nothing; a retraction; last evaluation, no sharing; the bound on store calls |
| protocol `tests/conformance/update.lisp` | 249 | every write compared with a program made from nothing: model, delta, proofs, `holds-p`, `why-not`, `query`; budgets; around every kind of write and before every generated write, the model handed to `backend-update` must answer as before (facts, proofs, relations, why-nots) and serve the same write again, also when the update is left at a budget signal |

Today, on the unpublished protocol of the lane: 16 pass and 15 fail (10 on the stub; `datalog-backend-is-incremental`, `datalog-backend-capabilities`, `statistics-are-of-the-last-evaluation`, `the-backend-needs-the-protocol-0-2-0` and the store-call bound on their own assertions); of the conformance suite the 122 pass and the 249 fail on the protocol's stubs.

- **Done** is `cl-repo test` passing in a fresh image: the 31 cases and the 371.

## Decided by the owner

2026-12-25, "Approve all five" (cl-stack#1197). Sealed CL0 cases of this repository changed for it, each in its own commit:

1. `tests/backend.lisp`, `datalog-backend-capabilities`: the list is `(:negation :builtins :explain :incremental)`.
2. `tests/backend.lisp`, `statistics-are-of-the-last-evaluation`: after the retraction `:kept` 0 and fewer than 3 derived, the write's own work. A retraction on a complete program is therefore `:incremental`, with no choice.
3. `tests/review.lisp`, `the-backend-needs-the-protocol-0-1-1` is now `the-backend-needs-the-protocol-0-2-0`: the floor is 0.2.0.

`statistics-are-a-plist-of-counts` keeps its four keys and was not edited; the second reader is approved.

## Points the tests fix where the contract leaves room

- **Counts of an incremental update** are of that update. One more edge at the end of a chain of 12: 13 derived and 13 kept (91 from nothing). Facts no rule reads: 0 and 0. The panels with one more slot: 2 kept, at most 23 derived (39 from nothing), at most 44 store calls for the write (56 from nothing; the prototype asked 34). A ground program never asks the store, in an update too.
- **`:retracted`** counts the facts of the model before that the update removed, base facts included, also those a new fact covers: 4 for the wide interval. From nothing it is 0.
- **Steps of an incremental write** are the facts it keeps in budgeted relations: counting to 2 beside a finished count to 5 is 2 steps and fits a budget of 3 with no signal.
- **`:mode`**: `backend-evaluate` is `:from-nothing`; every write on a complete program is `:incremental`, a retraction too. A retraction keeps nothing new unless a fact comes back: one of two edges of a separate component beside a chain of 12 is `:retracted` 3, 0 kept, at most 6 derived, store not asked; the edge in the middle of the chain is `:retracted` 43, 0 kept, fewer than 36 derived; an edge of a diamond is `:retracted` 2, at most 1 kept and 2 derived. A refused write and a write that changes no base fact leave both statistics as they were.
- **The store-call bound**: the transitive closure over 32 edges between intervals (`interval-edges` in `tests/update.lisp`, the program of issue #2) asks the store at most 20000 times; 0.1.0 asks 296208 times. The model and the statistics stay: 560 facts, 528 derived, 528 kept.
- **Not pinned**: `:rounds` of an update; which derivation a proof shows.

## Issue #2: measure before you keep it

The contract takes the pre-filter of covering and seals the one bound above. Measured in the lane with a throwaway pre-filter, on the issue's program: 304 / 2208 / 16960 / 133248 store calls at 8 / 16 / 32 / 64 edges (0.1.0: 1620 / 20808 / 296208 at 8 / 16 / 32), with every sealed case passing. The filter refused a question when a constant of the covering fact met another constant, or when a one-variable bound of the covered fact lay outside the bound of the covering fact at that position; a kept bound of a canonical fact is reached, so this refuses only what the store would refuse. A position without a bound was always asked.

The index on joins and the compaction of dead entries are yours to do or to leave. Either is kept only with a measurement before and after on the issue's program (store calls and seconds at 8 / 16 / 32 edges, and the ground chain of 100 / 200 edges), written into the ledger and the issue. Neither has a sealed bound. What is left of the store calls after the pre-filter is one question for each pair of a path and an edge, which is the join.

## A choice that passes (not required)

Prototyped in the lane's image on 0.1.0's own evaluator, never committed; the 31 cases and the 371 pass on it, and every number above is one it reached. What it did: a new model with a copy of the live entries of the model before (the facts and proofs shared, the tables not). The asserted base facts go in first. Then, stratum by stratum from the bottom (relations no rule derives first): remove every entry whose proof has a retracted leaf, a removed premise, or a negated atom that now holds; put back the base facts of relations that lost facts; for each removed fact fire the rules of its relation with the head bound to it, over the facts that were there before the write (this finds another derivation, and the facts a removed fact had covered come back through the base facts and the rounds); fire again the rules that negate a relation that lost facts; then semi-naive rounds with everything added since the write began as the delta. Steps are charged from 0 for the facts this write keeps. `:retracted` is the number of facts of the model before that the new model does not have.

Thirteen wrong variants of it were each caught: rounds stopped after the first (154 conformance cases), no re-derivation (82), covered derived facts not brought back (37), base facts not put back (55), negation not checked again (86), steps charged from the old model's (2 and the backend's own step case) or not at all (4 and the same), the old tables shared (232), the old model overwritten during or after the write (232, 231), old proofs kept for facts derived anew (70), wrong `:mode` and wrong `:retracted` (this package's cases only: 8 and 2).

## What is hard

Covering under retraction: a fact that was dropped because another covered it has no entry and no proof, so it comes back only when the rules that derive it fire again. Negation: a fact that appears below a negation removes facts above it, and one that goes brings them. Both are what the generated sequences try hardest.
