---
system: constraint-logic-backend-datalog
test-system: constraint-logic-backend-datalog/tests
brief: ../lane-cl-stack-clp-cl3-7d2e/docs/capabilities/constraint-logic.md
---

# constraint-logic-backend-datalog 0.3.0: integer and Boolean variables

Implement the backend side of slice CL3 as the brief's section **"CL3 contract: constraint-logic-protocol 0.3.0, constraint-logic-backend-datalog 0.3.0"** says, chiefly items 24 to 26 and 35 to 40. Everything in that section is a locked decision. The CL0 and CL1 contracts stay in force. `constraint-logic-protocol` 0.3.0 is published and does the work of kinds: canonical form, store, covering, the zero-one backend.

## The slice

In `src/`, in the package `constraint-logic-backend-datalog`, using only what `constraint-logic-protocol`, `logic-protocol` and `optimize-protocol` export:

- **Why-not with kinds** (items 26 and 35). In a `:constraints` reason, after the rows of the core come the kind declarations of the variables that occur in those rows, each with its origin as a row has one: `((:integer ?t) :rule 0)`, `((:integer ?a) :premise 1 fact)`. 0.2.0 lists the rows only.
- **The pre-filter of covering and the bounds check in joins stay on** (item 36). They read written bounds, and a written bound of a fact with integer variables is a value the fact takes. Check every place in `src/` that reads a constraint of a fact as a comparison: a kind declaration has two elements, not three. What reads one wrongly is a defect, also where no case fails today.
- **Nothing else in the evaluation changes** unless a case or that check shows it must. A program with no kind asks the store what 0.2.0 asks.
- The version 0.3.0 of both systems, the dependency floors (`constraint-logic-protocol` 0.3.0, `optimize-protocol` 0.8.0, `optimize-backend-simplex` 0.4.0, the conformance system 0.3.0), the README and the docstrings are yours.

**Only the public API of other systems**, the protocol included. No `pkg::name`, no `find-symbol`. Something missing is reported on its owner, not worked around.

## Not edited

`tests/`, the protocol's `tests/` and `tests/conformance/`, this file and the brief. No assertion is deleted or skipped.

## The tests

`constraint-logic-backend-datalog/tests` (Rove): this package's 90 cases, then the conformance suite of the protocol (433 cases: 122 from CL0, 249 from CL1, 62 new in `tests/conformance/kinds.lisp`) on `(make-instance 'datalog-backend)`.

On the 0.2.0 sources with the protocol 0.3.0, three cases fail:

| Case | Where | Why |
|---|---|---|
| `why-not-lists-the-kinds-of-a-core-after-its-rows` | conformance | the declarations are not listed |
| `why-not-lists-the-kind-a-premise-declares` | conformance | the same, for a premise |
| `the-backend-needs-the-protocol-0-3-0` | `tests/review.lisp` | the floor in the `.asd` |

- **Done** is `cl-repo test` passing in a fresh image: the 90 cases and the 433.

## Approved by the session coordinator

`the-backend-needs-the-protocol-0-2-0` in `tests/review.lisp` is now `the-backend-needs-the-protocol-0-3-0` and expects the floor 0.3.0: a pure version pin, changed in a test-only commit of its own. No other sealed case of this repository changes.

## Points the tests fix

- The rows of the core come first, in their order, then the declarations. A declaration is listed for a variable that occurs in a row of the core, not for every variable of the choice.
- The core is the store's: irreducible over the integer points. A core over the relaxation alone would be wrong.
- 12 integer slots joined with themselves ask the store at most 320 times (measured 252 with 0.2.0's filters). A pure 0-1 program sends every integer search to the zero-one backend and none to the exact one.
- After a write the reasons of `why-not` are those of a program made from nothing.
