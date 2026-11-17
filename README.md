# Replication files: *When Does the Order of Trades Matter? Confluence, Critical Pairs, and Decentralized Exchange*

Lucas Rafael de Andrade. These files correspond to **draft v5 (2026-11-17)** of the paper
(formerly titled *Markets as Rewriting Systems*). Theorem numbers below refer to draft v5.

The repository has two parts:

1. a Lean 4 formalization (`SwapConfluence.lean`, `TriangleConfluence.lean`, `Axioms.lean`);
2. a Python script (`python/swap_dynamics.py`) that reproduces every count and example in the
   paper.

If you are not a specialist, start with the next section. If you came for the proofs, skip
to [Section 1](#1-lean-4-formalization).

## In plain words: does the order of trades matter?

Think of people who each hold one thing and would rather hold something else: nurses with
shifts they cannot work, roommates with the wrong room, civil servants who want to swap
posts with a colleague in another city, kids trading stickers. Nobody runs the market.
Two people swap whenever **both** gain from it, and this goes on until no such pair is
left.

The paper asks one question. **Does the final result depend on which pair happens to trade
first?**

### Sometimes it does

<p align="center"><img src="docs/img/order_matters.gif" alt="Three people, two orders of trade, two different final outcomes" width="820"></p>

Ana, Bia and Caio hold a bike, a guitar and a camera, and their tastes are written under
their names. Every trade in the animation helps both people involved. Still, the two orders
end differently:

- **If Ana and Bia meet first**, they swap, and the market freezes after one trade. Caio is
  stuck with his last choice, because nobody who holds something he wants would gain from
  trading with him.
- **If Ana and Caio meet first**, two trades happen, and nobody ends below a second choice.

Being first, or simply being in the right place at the right time, decides who wins. A
market like this is unpredictable, and arguably unfair.

### The warning sign: a triangle

The paper finds exactly what causes this. The order of trades can matter only when a
small pattern appears among three people and three items. We call it a **triangle**. In
the example:

- Ana ranks the three items guitar > camera > bike, so the bike is her last choice;
- Bia likes the bike best of the three;
- Caio at least prefers the bike to the camera.

When Ana holds the bike, both Bia and Caio would gladly trade with her, and whoever gets
her first changes everyone's options. The main theorem says that **the order of trades is
irrelevant in every group of people within a market exactly when no triangle appears
anywhere in it**. Checking this takes a quick scan over all trios of people and items. The
script in `python/` does it.

### When there is no triangle, the market sorts itself out

<p align="center"><img src="docs/img/order_irrelevant.gif" alt="Five people, four different orders of trade, the same final allocation" width="980"></p>

Five roommates each want the room of the next person around the circle, and only
two-person swaps are allowed. There is no triangle. The animation plays four different
orders of trade side by side. All of them end at the same allocation and take exactly
four trades. The paper proves that this is no accident. With no triangle and at least
four people:

- **every** order of mutually beneficial swaps ends at the same place;
- that place is what *Top Trading Cycles* computes, the classic centralized algorithm
  from Shapley and Scarf (1974). It is also the only allocation that no group of people can
  improve on by reshuffling items among themselves, making someone better off and nobody
  worse off;
- the number of trades is fixed in advance, so it can be predicted before anyone moves.

In practice, nobody needs to coordinate the order, and nobody gains by rushing.
Decentralized, uncoordinated swapping reproduces the centrally planned outcome.

### When people only care whether a slot works for them

<p align="center"><img src="docs/img/shift_swaps.gif" alt="Four nurses swapping shifts: one order covers two of them, another covers all four" width="760"></p>

Often a shift, seat or slot either works for a person or it does not. For this case the
paper gives a complete answer:

- the order matters exactly when someone has **two** possible swap partners (Bia and Caio
  in the animation);
- the damage has a limit. A bad order can lose at most half of what the best order of
  swaps achieves, and the animation shows that half really can be lost: 2 nurses covered
  instead of 4.

### How common is the good case?

<p align="center"><img src="docs/img/share_no_triangle.png" alt="Share of random markets with no triangle: 1 in 2 with 3 people, 1 in 83 with 4, 1 in 85,123 with 5, 1 in 2.8 billion with 6" width="640"></p>

If tastes were drawn at random, triangle-free markets would quickly become rare as the
number of people grows. Here is how to read that:

- **Real tastes are not random.** Suppose everyone ranks the items the same way, except
  that they may disagree on the order within fixed pairs, such as two equally good rooms.
  Then triangles cannot appear. The paper shows that this is exactly the amount of
  disagreement the guarantee can tolerate.
- **The guarantee is strong.** No triangle means that the order is irrelevant for the
  whole market and for every smaller group inside it. A particular market can still be
  order-independent with triangles present. With 4 people that happens in 14,088 of the
  331,776 possible markets, versus 4,008 with no triangle.
- **The diagnosis is the point.** Whenever the order does matter, a triangle is the
  reason. That tells a platform designer what to look for, for example a coveted item
  held by someone who does not value it.

### What the model assumes

- Each person holds one item and ends with one item.
- People rank items strictly, except in the shift-swap case above.
- Trades happen only in pairs, and only when both sides gain.
- People do not hold out strategically, waiting for a better deal later.

Swaps among three or more people at once, or strategic waiting, are outside these results.
The paper lists them as open questions.

The figures are generated, not drawn: `docs/make_figures.py` computes every trajectory with
the same code that checks the theorems (`python docs/make_figures.py`, which needs
matplotlib and Pillow). The exact counts behind the chart come from the same enumeration
as the paper's Remark 10.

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
