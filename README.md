# First-visit trees

[![Lean CI](https://github.com/Galuisss/first-visit-trees-lean/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/Galuisss/first-visit-trees-lean/actions/workflows/lean.yml)

Lean 4.36.0 proofs for *First-Visit Trees for Contextual Equivalence in the Lambda Calculus*, by Xuyang Peng. The project uses the Lean standard library. Start with [Audit.lean](Audit.lean) for the theorem statements and axiom dependencies.

```bash
lake build --wfail
lake env lean -DwarningAsError=true Audit.lean
bash verify.sh
```

The last command also exports all safe project declarations and their dependencies, replays them in the Lean kernel and checks them with Nanoda. Its axiom allowlist consists of `propext`, `Classical.choice` and `Quot.sound`.

## Reading the proofs

All declarations are in `Interaction`. Terms use de Bruijn indices. The main theorems quantify over ordinary named one-hole contexts. The same binder captures matching free names both in the hole and in fixed subterms. Relative strong activity accepts arbitrary predicates on finite terms. The infinitary version takes predicates on possibly infinite trees, with finite source terms. It uses the coinductive definition of reduction and characterizes root activity of reachable targets by their finite predecessors. The identification with transfinite strongly convergent reduction and the characterization of root activity use the results of Czajka cited in the paper.

| File | Entry points |
| --- | --- |
| [Capture](Interaction/Capture.lean) | `realize`, `main`, `named_stack`, `named_identity` |
| [Observation](Interaction/Observation.lean) | `root_iff`, `floor_iff`, `Floor.unique`, `sa_head` |
| [Programs](Interaction/Programs.lean) | `Context.fill`, `Code.read`, `many_iff`, `Form` |
| [Visit](Interaction/Visit.lean) and [Residual](Interaction/Residual.lean) | `Visit.stack`, `first_visit`, `Form.passive` |
| [Dialogue](Interaction/Dialogue.lean) and [Recovery](Interaction/Recovery.lean) | `label`, `tree`, `recover` |
| [Scout](Interaction/Scout.lean) | `scout_weak`, `scout_head`, `readTree`, `read_correct`, `tlca18` |
| [Infinitary](Interaction/Infinitary.lean) | `Infinitary.bridge`, `Infinitary.finite_parameter`, `Infinitary.representation` |
| [Examples](Interaction/Examples.lean) | `same_four`, `different_fifth` |
| [ThreeTests](Interaction/ThreeTests.lean) | `three_tests`, `response_depth`, `local_counterexample` |
| [Locality](Interaction/Locality.lean) | `Locality.fixed`, `Locality.active`, `Locality.passive`, `Locality.equal_subtrees` |
| [Arity](Interaction/Arity.lean) | `passive_forces`, `arity` |
| [Normal](Interaction/Normal.lean) and [Stack](Interaction/Stack.lean) | `transfer`, `stack_iff`, `frame_stack`, `frame_identity` |
| [Consequences](Interaction/Consequences.lean) | `response_beta`, `redex_parameter`, `stack_of_response`, `eta_test` |

The syntax, confluence and weak head factorization files (`Basic` and `Core*`) adapt Xuyang Peng's Lean development of the untyped lambda calculus. [Beta](Interaction/Beta.lean) identifies iterated parallel reduction with finite ordinary beta reduction.
