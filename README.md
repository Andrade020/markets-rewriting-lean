# Replication files: *When Does the Order of Trades Matter? Confluence, Critical Pairs, and Decentralized Exchange*

Lucas Rafael de Andrade. These files correspond to **draft v5 (2026-11-17)** of the paper
(formerly titled *Markets as Rewriting Systems*). Theorem numbers below refer to draft v5.

The repository has two parts:

1. a Lean 4 formalization (`SwapConfluence.lean`, `TriangleConfluence.lean`, `Axioms.lean`);
2. a Python script (`python/swap_dynamics.py`) that reproduces every count and example in the
   paper.

## 1. Lean 4 formalization

**Toolchain:** Lean `v4.30.0` (pinned in `lean-toolchain`), installed through `elan`.
**Dependencies:** none (Lean core only, no Mathlib).

**Build and check:**

```
lake build
```

The build compiles all three files. `Axioms.lean` prints, for each main result, the axioms it
depends on (`#print axioms`). The files contain no `sorry`. A GitHub Actions workflow
(`.github/workflows/lean.yml`) runs the same build on every push.

### What is mechanized, result by result

| Paper (draft v5) | Lean theorem | File |
|---|---|---|
| Lemma 2 (Newman's Lemma) | `ARS.newman` | `SwapConfluence.lean` |
| Lemma 5 (termination of swap dynamics), any n | `TriangleConfluence.terminating_Step` | `TriangleConfluence.lean` |
| Lemma 8 (triangle lemma), first part: shared-agent peaks close when there is no obstruction | `TriangleConfluence.triangle_core`, `TriangleConfluence.triangle` | `TriangleConfluence.lean` |
| Proposition 6, last sentence (disjoint swaps commute) | `TriangleConfluence.diamond` | `TriangleConfluence.lean` |
| Theorem 9, (c) ⟹ local confluence, any n | `TriangleConfluence.locallyConfluent_of_noObstruction` | `TriangleConfluence.lean` |
| Theorem 9, (c) ⟹ confluence of the whole market, any n | `TriangleConfluence.confluent_of_noObstruction` | `TriangleConfluence.lean` |
| Theorem 9, uniqueness of the reachable swap-stable allocation under (c) | `TriangleConfluence.unique_outcome` | `TriangleConfluence.lean` |
| Theorem 9, (b) ⟹ (c) for n = 3 (obstruction ⟹ non-confluence) | `TriangleConfluence.not_confluent_of_obstruction` | `TriangleConfluence.lean` |
| Theorem 9 for three agents: confluence ⟺ no obstruction | `TriangleConfluence.confluent_iff_noObstruction_three` | `TriangleConfluence.lean` |
| Section 3.2 example is not confluent | `SwapConfluence.swap_dynamics_not_confluent`, `SwapConfluence.nonconfluence_witness` | `SwapConfluence.lean` |
| Section 3.2 example: the failure is a non-joinable critical pair | `SwapConfluence.swap_step_not_locallyConfluent` | `SwapConfluence.lean` |
| Section 3.2 example contains the triangle obstruction | `TriangleConfluence.section42_obstruction`, `TriangleConfluence.section42_not_confluent` | `TriangleConfluence.lean` |

(The names `section42_*` come from an earlier draft, in which the example was in Section 4.2.)

**Not mechanized** (proved in the paper only): Lemma 3 and the equal-length statement of
Theorem 9; the full sub-market quantifier of Theorem 9 (the Lean statement is for a market
with any number of agents; heredity follows because the no-obstruction condition is inherited
by sub-markets, which is a remark rather than a Lean theorem); Corollary 12; Lemmas 14–15 and
Theorem 16 (top trading cycles and strong core); Propositions 17, 18, 20, 21; Lemma 19.

**Modelling choices.** Agents are `Fin n`; objects are an arbitrary type. An allocation is an
*injective* assignment of objects to agents (surjectivity is never used). Injectivity cannot
be dropped: if two agents could hold copies of the same object, the triangle lemma would fail
without any obstruction. Preferences are rank functions `r : Fin n → Obj → Nat` (lower is
better), strict when each `r i` is injective.

**Axioms** (output of `Axioms.lean`):

- `ARS.newman`, `SwapConfluence.swap_dynamics_not_confluent`: no axioms;
- every other listed theorem: only `propext` and `Quot.sound`, which Lean's well-founded
  recursion introduces. No result uses `Classical.choice`.

## 2. Python replication script

**Requirements:** Python ≥ 3.8, standard library only (tested with Python 3.10.11).

```
python python/swap_dynamics.py examples     # Section 3.2 example, Remarks 10–11, Sec. 3.5 examples
python python/swap_dynamics.py thm9         # Theorem 9 / Remark 10 counts for n = 3, 4 (~1 min)
python python/swap_dynamics.py thm16        # Theorem 16 check for n = 4, 5 (seconds)
python python/swap_dynamics.py all --n6     # everything, including n = 6 (about 15 minutes); writes results.md
```

The docstring at the top of the script documents the representation of preferences, the
obstruction test, the exploration of reachable allocations, the implementation of top trading
cycles, the count of swaps, and the symmetry reduction (fixing one agent's ranking by
relabeling objects, treating the other agents as a multiset) with its justification.
`python/results.md` is the table produced by the last full run.

The tests for Theorem 9 (counts of obstruction-free and order-independent profiles) and for
Theorem 16 (every obstruction-free profile and every endowment end at the top trading cycles
allocation after n − c swaps along every trajectory) are separate commands. The enumerations
are checks on the proofs, not substitutes for them.

## License

MIT License (see `LICENSE`). If you use this code, please cite the paper.
