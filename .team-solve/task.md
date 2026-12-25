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

`constraint-logic-backend-datalog/tests` (Rove): this package's 31 cases (19 from CL0, 12 new), then the conformance suite of the protocol (363 cases: 122 from CL0, 241 new) on `(make-instance 'datalog-backend)`.

| File | Cases | What |
|---|---|---|
| `tests/update.lisp` | 12 | the capability; the second statistics reader; what an assertion may cost (chain, facts no rule reads, the panels, a covering fact, steps); what is evaluated from nothing; a retraction; last evaluation, no sharing; the bound on store calls |
| protocol `tests/conformance/update.lisp` | 241 | every write compared with a program made from nothing: model, delta, proofs, `holds-p`, `why-not`, `query`; budgets; the model before a write |

Today, on the unpublished protocol of the lane: the 19 pass and the 12 fail (10 on the stub, `datalog-backend-is-incremental` and the store-call bound on their own assertions); of the conformance suite the 122 pass and the 241 fail on the protocol's stubs.

- **Done** is `cl-repo test` passing in a fresh image: the 31 cases and the 363. Three sealed CL0 cases stand in the way, see below.

## Open with the owner

Not yours to edit or to work around. Say in the ledger where each stands.

1. `tests/backend.lisp`, `datalog-backend-capabilities`, expects the capabilities to be exactly `(:negation :builtins :explain)`. `datalog-backend-is-incremental` asks for `:incremental`. Both cannot pass until the owner decides. Build with `:incremental` listed.
2. `tests/backend.lisp`, `statistics-are-of-the-last-evaluation`, expects `:kept` 3 and `:derived` 3 after a retraction on a chain of three edges: the counts of an evaluation from nothing. `statistics-of-a-retraction` therefore accepts both modes. A retraction that passes both today evaluates that program from nothing; reading 8 allows a rule of the backend's own for when to do so, and the statistics must say which mode ran.
3. `tests/review.lisp`, `the-backend-needs-the-protocol-0-1-1`, expects the dependency `(:version "constraint-logic-protocol" "0.1.1")` and fails when the floor becomes 0.2.0.

## Points the tests fix where the contract leaves room

- **Counts of an incremental update** are of that update. One more edge at the end of a chain of 12: 13 derived and 13 kept (91 from nothing). Facts no rule reads: 0 and 0. The panels with one more slot: 2 kept, at most 23 derived (39 from nothing), fewer than 56 store calls for the write. A ground program never asks the store, in an update too.
- **`:retracted`** counts the facts of the model before that the update removed, base facts included, also those a new fact covers: 4 for the wide interval. From nothing it is 0.
- **Steps of an incremental write** are the facts it keeps in budgeted relations: counting to 2 beside a finished count to 5 is 2 steps and fits a budget of 3 with no signal.
- **`:mode`**: `backend-evaluate` is `:from-nothing`; an assertion on a complete program is `:incremental`; a retraction is either. A refused write and a write that changes no base fact leave both statistics as they were.
- **The store-call bound**: the transitive closure over 32 edges between intervals (`interval-edges` in `tests/update.lisp`, the program of issue #2) asks the store at most 20000 times; 0.1.0 asks 296208 times. The model and the statistics stay: 560 facts, 528 derived, 528 kept.
- **Not pinned**: `:rounds` of an update; which derivation a proof shows; when a retraction is evaluated from nothing.

## Issue #2: measure before you keep it

The contract takes the pre-filter of covering and seals the one bound above. Measured in the lane with a throwaway pre-filter, on the issue's program: 304 / 2208 / 16960 / 133248 store calls at 8 / 16 / 32 / 64 edges (0.1.0: 1620 / 20808 / 296208 at 8 / 16 / 32), with every sealed case passing. The filter refused a question when a constant of the covering fact met another constant, or when a one-variable bound of the covered fact lay outside the bound of the covering fact at that position; a kept bound of a canonical fact is reached, so this refuses only what the store would refuse. A position without a bound was always asked.

The index on joins and the compaction of dead entries are yours to do or to leave. Either is kept only with a measurement before and after on the issue's program (store calls and seconds at 8 / 16 / 32 edges, and the ground chain of 100 / 200 edges), written into the ledger and the issue. Neither has a sealed bound. What is left of the store calls after the pre-filter is one question for each pair of a path and an edge, which is the join.

## A choice that passes (not required)

Not prototyped for this backend: the conformance cases were proven on wrappers around 0.1.0 (a correct one that evaluates from nothing, one that charges an assertion for its own steps, and nine wrong ones that the suite catches). A plan: copy the tables of the model before on write (or share them and keep a log to undo), run the rounds with the asserted facts as the first delta, and for a retraction delete what the proofs say rested on the retracted facts, then fire the rules again for the relations that lost facts.

## What is hard

Covering under retraction: a fact that was dropped because another covered it has no entry and no proof, so it comes back only when the rules that derive it fire again. Negation: a fact that appears below a negation removes facts above it, and one that goes brings them. Both are what the generated sequences try hardest.
