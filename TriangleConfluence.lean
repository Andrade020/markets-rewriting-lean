/-
  Mechanized companion to "When Does the Order of Trades Matter?" (draft v5; formerly "Markets as Rewriting Systems") (Lean 4 core, no Mathlib):
  the **triangle obstruction** and **hereditary order-independence** for housing markets
  with any number of agents.

  Setting. Agents are `Fin n`; objects form an arbitrary type `Obj`. An allocation is an
  injective assignment `μ : Fin n → Obj` (no two agents hold the same object; surjectivity
  is never used). Injectivity cannot be dropped: if two agents may hold copies of the same
  object, the triangle lemma fails (e.g. `s` holds `b`, `p` and `q` both want `a`, which
  only `p`/`q` hold) even though no obstruction exists, since an obstruction needs three
  distinct objects. Preferences are ranks `r : Fin n → Obj → Nat`, *lower is better*:
  `Prefers r i a b` (agent `i` strictly prefers `a` to `b`) means `r i a < r i b`.
  Preferences are strict when every `r i` is injective (`StrictPrefs r`).

  The rewriting system (`Step r`) is the helping-swap dynamics: two distinct agents who
  each strictly prefer the other's object exchange them.

  Triangle obstruction (`Obstruction r`): distinct agents `i j k` and distinct objects
  `a b c` with
      i : b ≻ c ≻ a,     j : a ≻ b and a ≻ c,     k : a ≻ c.
  This is exactly the pattern behind the non-confluent critical pair of Section 3.2
  (checked below: `section42_obstruction`).

  Main results (reusing `ARS.Star`, `ARS.Confluent`, ... and `ARS.newman` from
  `SwapConfluence.lean`):
  * `locallyConfluent_of_noObstruction` — strict preferences and no triangle obstruction
    make every critical peak joinable (same pair / disjoint pairs commute / the
    "triangle lemma" for pairs sharing one agent);
  * `terminating_Step` — the dynamics terminates (total rank strictly decreases);
  * `confluent_of_noObstruction` — **Theorem 9 (hereditary order-independence), (c) ⟹ (a)**:
    with strict preferences and no triangle obstruction the swap dynamics is confluent
    (from every allocation), by Newman's Lemma; `unique_outcome` restates it as uniqueness
    of the swap-stable outcome. Absence of the obstruction is a condition on preferences
    alone, inherited by every sub-market, so order-independence holds hereditarily;
  * `not_confluent_of_obstruction` / `confluent_iff_noObstruction_three` — the converse for
    three agents: an obstruction yields two distinct swap-stable outcomes reachable from a
    common allocation, so for `n = 3` confluence is *equivalent* to the absence of the
    triangle obstruction (necessity at the level of three-agent sub-markets).

  No `sorry`; the axioms used are only `propext` and `Quot.sound` (function
  extensionality and well-founded recursion) — no `Classical.choice`.
-/

import SwapConfluence

namespace TriangleConfluence

open ARS

/-! ## Allocations and swaps -/

section Swap

variable {n : Nat} {Obj : Type}

/-- The transposition of agents `i` and `j`. -/
def transp (i j k : Fin n) : Fin n := if k = i then j else if k = j then i else k

theorem transp_transp (i j k : Fin n) : transp i j (transp i j k) = k := by
  unfold transp
  by_cases hi : k = i
  · subst hi
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]
  · by_cases hj : k = j
    · subst hj; simp [hi]
    · simp [hi, hj]

/-- Exchange the holdings of agents `i` and `j`. -/
def swapFun (μ : Fin n → Obj) (i j : Fin n) : Fin n → Obj := fun k => μ (transp i j k)

theorem swapFun_left (μ : Fin n → Obj) (i j : Fin n) : swapFun μ i j i = μ j := by
  simp [swapFun, transp]

theorem swapFun_right (μ : Fin n → Obj) (i j : Fin n) : swapFun μ i j j = μ i := by
  unfold swapFun transp
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem swapFun_other (μ : Fin n → Obj) {i j k : Fin n} (hi : k ≠ i) (hj : k ≠ j) :
    swapFun μ i j k = μ k := by
  simp [swapFun, transp, hi, hj]

theorem swapFun_comm (μ : Fin n → Obj) (i j : Fin n) : swapFun μ i j = swapFun μ j i := by
  funext k
  by_cases hi : k = i
  · rw [hi, swapFun_left, swapFun_right]
  · by_cases hj : k = j
    · rw [hj, swapFun_left, swapFun_right]
    · rw [swapFun_other μ hi hj, swapFun_other μ hj hi]

/-- No two agents hold the same object. -/
def Injective (μ : Fin n → Obj) : Prop := ∀ x y, μ x = μ y → x = y

theorem swapFun_injective {μ : Fin n → Obj} (hμ : Injective μ) (i j : Fin n) :
    Injective (swapFun μ i j) := by
  intro x y h
  have := congrArg (transp i j) (hμ _ _ h)
  rwa [transp_transp, transp_transp] at this

end Swap

/-- An allocation: an injective assignment of objects to the `n` agents. -/
abbrev Alloc (n : Nat) (Obj : Type) : Type := { μ : Fin n → Obj // Injective μ }

namespace Alloc

variable {n : Nat} {Obj : Type}

/-- The allocation obtained when `i` and `j` exchange their objects. -/
def swap (μ : Alloc n Obj) (i j : Fin n) : Alloc n Obj :=
  ⟨swapFun μ.1 i j, swapFun_injective μ.2 i j⟩

theorem ext' {μ ν : Alloc n Obj} (h : ∀ k, μ.1 k = ν.1 k) : μ = ν :=
  Subtype.ext (funext h)

theorem swap_comm (μ : Alloc n Obj) (i j : Fin n) : μ.swap i j = μ.swap j i :=
  Subtype.ext (swapFun_comm μ.1 i j)

end Alloc

/-! ## Preferences, the helping-swap step, and the triangle obstruction -/

section Defs

variable {n : Nat} {Obj : Type} (r : Fin n → Obj → Nat)

/-- Agent `i` strictly prefers `a` to `b` (lower rank is better). -/
def Prefers (i : Fin n) (a b : Obj) : Prop := r i a < r i b

/-- Strict preferences: each agent's ranking is injective (no indifferences). -/
def StrictPrefs : Prop := ∀ (i : Fin n) (a b : Obj), r i a = r i b → a = b

/-- A helping swap between `i` and `j` is available at `μ`: both strictly gain. -/
def Improving (μ : Alloc n Obj) (i j : Fin n) : Prop :=
  i ≠ j ∧ Prefers r i (μ.1 j) (μ.1 i) ∧ Prefers r j (μ.1 i) (μ.1 j)

/-- One reduction step of the helping-swap dynamics. -/
def Step (μ ν : Alloc n Obj) : Prop := ∃ i j, Improving r μ i j ∧ ν = μ.swap i j

/-- A swap-stable allocation (normal form): no helping swap is available. -/
def NormalForm (μ : Alloc n Obj) : Prop := ∀ i j, ¬ Improving r μ i j

/-- **Triangle obstruction**: distinct agents `i j k`, distinct objects `a b c` with
    `i : b ≻ c ≻ a`, `j : a ≻ b, a ≻ c`, `k : a ≻ c`. -/
def Obstruction : Prop :=
  ∃ (i j k : Fin n) (a b c : Obj),
    i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    Prefers r i b c ∧ Prefers r i c a ∧
    Prefers r j a b ∧ Prefers r j a c ∧
    Prefers r k a c

end Defs

section Theory

variable {n : Nat} {Obj : Type} {r : Fin n → Obj → Nat}

theorem Improving.symm {μ : Alloc n Obj} {i j : Fin n} (h : Improving r μ i j) :
    Improving r μ j i :=
  ⟨fun e => h.1 e.symm, h.2.2, h.2.1⟩

theorem joinable_symm {μ ν : Alloc n Obj} (h : Joinable (Step r) μ ν) :
    Joinable (Step r) ν μ := by
  obtain ⟨d, h1, h2⟩ := h
  exact ⟨d, h2, h1⟩

/-! ### Every participant strictly gains, everyone else is unaffected -/

theorem step_pointwise {μ ν : Alloc n Obj} (h : Step r μ ν) :
    (∀ k, r k (ν.1 k) ≤ r k (μ.1 k)) ∧ ∃ k, r k (ν.1 k) < r k (μ.1 k) := by
  obtain ⟨i, j, ⟨hij, hi, hj⟩, rfl⟩ := h
  unfold Prefers at hi hj
  refine ⟨fun k => ?_, i, ?_⟩
  · by_cases hki : k = i
    · subst hki
      show r k (swapFun μ.1 k j k) ≤ _
      rw [swapFun_left]; exact Nat.le_of_lt hi
    · by_cases hkj : k = j
      · subst hkj
        show r k (swapFun μ.1 i k k) ≤ _
        rw [swapFun_right]; exact Nat.le_of_lt hj
      · show r k (swapFun μ.1 i j k) ≤ _
        rw [swapFun_other μ.1 hki hkj]; exact Nat.le_refl _
  · show r i (swapFun μ.1 i j i) < _
    rw [swapFun_left]; exact hi

/-- Individual rationality along any reduction sequence: no agent ever loses. -/
theorem star_pointwise {μ ν : Alloc n Obj} (h : Star (Step r) μ ν) :
    ∀ k, r k (ν.1 k) ≤ r k (μ.1 k) := by
  induction h with
  | refl => intro k; exact Nat.le_refl _
  | tail _ hst ih => intro k; exact Nat.le_trans ((step_pointwise hst).1 k) (ih k)

/-! ### Termination: total rank strictly decreases -/

/-- `sumBelow f m = f 0 + ⋯ + f (m-1)`. -/
def sumBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sumBelow f m + f m

theorem sumBelow_le {f g : Nat → Nat} (h : ∀ k, f k ≤ g k) :
    ∀ m, sumBelow f m ≤ sumBelow g m
  | 0 => Nat.le_refl _
  | m + 1 => Nat.add_le_add (sumBelow_le h m) (h m)

theorem sumBelow_lt {f g : Nat → Nat} (h : ∀ k, f k ≤ g k) {i : Nat} (hlt : f i < g i) :
    ∀ m, i < m → sumBelow f m < sumBelow g m
  | 0, hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, hi => by
    show sumBelow f m + f m < sumBelow g m + g m
    by_cases him : i < m
    · exact Nat.add_lt_add_of_lt_of_le (sumBelow_lt h hlt m him) (h m)
    · have hm : i = m := by omega
      subst hm
      exact Nat.add_lt_add_of_le_of_lt (sumBelow_le h i) hlt

/-- Total rank of the allocation: the sum over agents of the rank of the held object. -/
def cost (r : Fin n → Obj → Nat) (μ : Alloc n Obj) : Nat :=
  sumBelow (fun k => if h : k < n then r ⟨k, h⟩ (μ.1 ⟨k, h⟩) else 0) n

theorem step_cost {μ ν : Alloc n Obj} (h : Step r μ ν) : cost r ν < cost r μ := by
  obtain ⟨hle, i, hi⟩ := step_pointwise h
  unfold cost
  refine sumBelow_lt (i := i.1) (fun k => ?_) ?_ n i.2
  · by_cases hk : k < n
    · simp only [hk, dite_true]; exact hle _
    · simp only [hk, dite_false]; exact Nat.le_refl _
  · simp only [i.2, dite_true]; exact hi

/-- **Lemma 5 (termination).** Every sequence of helping swaps is finite. -/
theorem terminating_Step : Terminating (Step r) :=
  Subrelation.wf (fun {_ _} h => step_cost h) (measure (cost r)).wf

/-! ### Local confluence -/

/-- Disjoint swaps commute: the diamond. -/
theorem diamond {μ : Alloc n Obj} {i j k l : Fin n}
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (h1 : Improving r μ i j) (h2 : Improving r μ k l) :
    Joinable (Step r) (μ.swap i j) (μ.swap k l) := by
  obtain ⟨hij, hi, hj⟩ := h1
  obtain ⟨hkl, hk, hl⟩ := h2
  have hki := Ne.symm hik; have hli := Ne.symm hil
  have hkj := Ne.symm hjk; have hlj := Ne.symm hjl
  have hji := Ne.symm hij; have hlk := Ne.symm hkl
  refine ⟨(μ.swap i j).swap k l, Star.refl _ |>.tail ⟨k, l, ⟨hkl, ?_, ?_⟩, rfl⟩,
    Star.refl _ |>.tail ⟨i, j, ⟨hij, ?_, ?_⟩, ?_⟩⟩ <;>
    simp only [Prefers, Alloc.swap, swapFun, transp] at * <;>
    simp [*]
  -- both paths end at the allocation where `i,j` and `k,l` have exchanged
  funext x
  by_cases hxi : x = i
  · simp [swapFun, transp, *]
  · by_cases hxj : x = j
    · simp [swapFun, transp, *]
    · by_cases hxk : x = k
      · simp [swapFun, transp, *]
      · by_cases hxl : x = l
        · simp [swapFun, transp, *]
        · simp [swapFun, transp, *]

/-- **The triangle lemma** (pairs sharing exactly one agent), normalized case: the shared
    agent `s` holds `a`, its partners `p, q` hold `b, c`, and `s` prefers `b` to `c`.
    Without an obstruction `p` must prefer `c` to `a`, and then
    `(s,p)·(p,q)` and `(s,q)·(s,p)` reach the same allocation. -/
theorem triangle_core (hr : StrictPrefs r) (hno : ¬ Obstruction r) {μ : Alloc n Obj}
    {s p q : Fin n} (hpq : p ≠ q)
    (h1 : Improving r μ s p) (h2 : Improving r μ s q)
    (hbc : r s (μ.1 p) < r s (μ.1 q)) :
    Joinable (Step r) (μ.swap s p) (μ.swap s q) := by
  obtain ⟨hsp, hs1, hp1⟩ := h1
  obtain ⟨hsq, hs2, hq2⟩ := h2
  have hps := Ne.symm hsp; have hqs := Ne.symm hsq; have hqp := Ne.symm hpq
  have hab : μ.1 s ≠ μ.1 p := fun e => hsp (μ.2 _ _ e)
  have hac : μ.1 s ≠ μ.1 q := fun e => hsq (μ.2 _ _ e)
  have hbc' : μ.1 p ≠ μ.1 q := fun e => hpq (μ.2 _ _ e)
  -- Absence of the obstruction forces `p` to prefer `c` to `a`.
  have hpca : r p (μ.1 q) < r p (μ.1 s) := by
    cases Nat.lt_or_gt_of_ne (fun e => hac (hr p _ _ e).symm) with
    | inl h => exact h
    | inr h =>
      exact absurd ⟨s, p, q, μ.1 s, μ.1 p, μ.1 q, hsp, hsq, hpq, hab, hac, hbc',
        hbc, hs2, hp1, h, hq2⟩ hno
  unfold Prefers at *
  refine ⟨(μ.swap s p).swap p q, Star.refl _ |>.tail ⟨p, q, ⟨hpq, ?_, ?_⟩, rfl⟩,
    Star.refl _ |>.tail ⟨s, p, ⟨hsp, ?_, ?_⟩, ?_⟩⟩
  · -- `p` gives up `a` for `c`
    simpa [Alloc.swap, swapFun, transp, hps, hqs, hqp] using hpca
  · -- `q` gives up `c` for `a`
    simpa [Alloc.swap, swapFun, transp, hps, hqs, hqp] using hq2
  · -- `s` gives up `c` for `b`
    simpa [Alloc.swap, swapFun, transp, hps, hqs, hqp, hpq] using hbc
  · -- `p` gives up `b` for `c` (transitivity: c ≻ a ≻ b)
    simp only [Prefers, Alloc.swap, swapFun, transp, hps, hpq, if_false, if_true]
    omega
  · apply Alloc.ext'
    intro x
    simp only [Alloc.swap, swapFun, transp]
    by_cases hxs : x = s
    · simp [*]
    · by_cases hxp : x = p
      · simp [*]
      · by_cases hxq : x = q
        · simp [*]
        · simp [*]

/-- The triangle lemma in both orientations (WLOG on the shared agent's ranking of `b, c`). -/
theorem triangle (hr : StrictPrefs r) (hno : ¬ Obstruction r) {μ : Alloc n Obj}
    {s p q : Fin n} (hpq : p ≠ q)
    (h1 : Improving r μ s p) (h2 : Improving r μ s q) :
    Joinable (Step r) (μ.swap s p) (μ.swap s q) := by
  have hbc : μ.1 p ≠ μ.1 q := fun e => hpq (μ.2 _ _ e)
  cases Nat.lt_or_gt_of_ne (fun e => hbc (hr s _ _ e)) with
  | inl h => exact triangle_core hr hno hpq h1 h2 h
  | inr h => exact joinable_symm (triangle_core hr hno (Ne.symm hpq) h2 h1 h)

/-- **Theorem 9, (c) ⟹ local confluence** (via Lemma 8 and Proposition 6). With strict preferences and no triangle obstruction,
    every peak `ν₁ ← μ → ν₂` of helping swaps is joinable. -/
theorem locallyConfluent_of_noObstruction (hr : StrictPrefs r) (hno : ¬ Obstruction r) :
    LocallyConfluent (Step r) := by
  intro μ ν₁ ν₂ ⟨i, j, h1, e1⟩ ⟨k, l, h2, e2⟩
  subst e1 e2
  have same : ∀ ν : Alloc n Obj, Joinable (Step r) ν ν := fun ν => ⟨ν, Star.refl _, Star.refl _⟩
  by_cases hik : i = k
  · -- pairs `{i,j}` and `{i,l}`
    subst hik
    by_cases hjl : j = l
    · subst hjl; exact same _
    · exact triangle hr hno hjl h1 h2
  · by_cases hil : i = l
    · -- pairs `{i,j}` and `{k,i}`
      subst hil
      rw [Alloc.swap_comm μ k i]
      by_cases hjk : j = k
      · subst hjk; exact same _
      · exact triangle hr hno hjk h1 h2.symm
    · by_cases hjk : j = k
      · -- pairs `{i,j}` and `{j,l}`
        subst hjk
        rw [Alloc.swap_comm μ i j]
        exact triangle hr hno hil h1.symm h2
      · by_cases hjl : j = l
        · -- pairs `{i,j}` and `{k,j}`
          subst hjl
          rw [Alloc.swap_comm μ i j, Alloc.swap_comm μ k j]
          exact triangle hr hno hik h1.symm h2.symm
        · -- disjoint pairs
          exact diamond hik hil hjk hjl h1 h2

/-- **Theorem 9, (c) ⟹ confluence.** With strict preferences
    and no triangle obstruction, the helping-swap dynamics is confluent from every
    allocation — by Newman's Lemma from Theorems 1 and 2. -/
theorem confluent_of_noObstruction (hr : StrictPrefs r) (hno : ¬ Obstruction r) :
    Confluent (Step r) :=
  newman (Step r) terminating_Step (locallyConfluent_of_noObstruction hr hno)

theorem normalForm_no_step {μ ν : Alloc n Obj} (h : NormalForm r μ) : ¬ Step r μ ν :=
  fun ⟨i, j, hij, _⟩ => h i j hij

theorem star_from_normal {μ ν : Alloc n Obj} (h : NormalForm r μ)
    (hs : Star (Step r) μ ν) : ν = μ := by
  induction hs with
  | refl => rfl
  | tail _ hst ih => subst ih; exact absurd hst (normalForm_no_step h)

/-- **Order-independence of outcomes.** Without a triangle obstruction, all orders of
    helping swaps starting from the same allocation that end in a swap-stable allocation
    end in the *same* one. -/
theorem unique_outcome (hr : StrictPrefs r) (hno : ¬ Obstruction r) {μ ν₁ ν₂ : Alloc n Obj}
    (h₁ : Star (Step r) μ ν₁) (h₂ : Star (Step r) μ ν₂)
    (n₁ : NormalForm r ν₁) (n₂ : NormalForm r ν₂) : ν₁ = ν₂ := by
  obtain ⟨d, hd₁, hd₂⟩ := confluent_of_noObstruction hr hno μ ν₁ ν₂ h₁ h₂
  rw [← star_from_normal n₁ hd₁, ← star_from_normal n₂ hd₂]

end Theory

/-! ## The converse for three agents -/

section Three

variable {Obj : Type} {r : Fin 3 → Obj → Nat}

theorem fin3_cover : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    ∀ x : Fin 3, x = i ∨ x = j ∨ x = k := by decide

/-- **Theorem 9, converse for `n = 3`.** A triangle obstruction makes the dynamics
    non-confluent: from `i:a, j:b, k:c`, the swap `(i,j)` reaches the swap-stable
    `i:b, j:a, k:c`, while after the swap `(i,k)` agent `k` holds `a`, which it prefers to
    `c`, and agents never lose along a swap sequence. -/
theorem not_confluent_of_obstruction (h : Obstruction r) : ¬ Confluent (Step r) := by
  obtain ⟨i, j, k, a, b, c, hij, hik, hjk, hab, hac, hbc, hi1, hi2, hj1, hj2, hk⟩ := h
  unfold Prefers at *
  have hji := Ne.symm hij; have hki := Ne.symm hik; have hkj := Ne.symm hjk
  have cover := fin3_cover i j k hij hik hjk
  -- the initial allocation `i:a, j:b, k:c`
  let f : Fin 3 → Obj := fun x => if x = i then a else if x = j then b else c
  have fi : f i = a := by simp [f]
  have fj : f j = b := by simp [f, hji]
  have fk : f k = c := by simp [f, hki, hkj]
  have finj : Injective f := by
    intro x y hxy
    rcases cover x with rfl | rfl | rfl <;> rcases cover y with rfl | rfl | rfl <;>
      first
        | rfl
        | (simp only [fi, fj, fk] at hxy
           first
             | exact absurd hxy hab | exact absurd hxy.symm hab
             | exact absurd hxy hac | exact absurd hxy.symm hac
             | exact absurd hxy hbc | exact absurd hxy.symm hbc)
  let μ : Alloc 3 Obj := ⟨f, finj⟩
  -- the two diverging swaps
  have s1 : Step r μ (μ.swap i j) :=
    ⟨i, j, ⟨hij, by show r i (f j) < r i (f i); rw [fi, fj]; omega,
      by show r j (f i) < r j (f j); rw [fi, fj]; exact hj1⟩, rfl⟩
  have s2 : Step r μ (μ.swap i k) :=
    ⟨i, k, ⟨hik, by show r i (f k) < r i (f i); rw [fi, fk]; exact hi2,
      by show r k (f i) < r k (f k); rw [fi, fk]; exact hk⟩, rfl⟩
  -- `μ.swap i j` is `i:b, j:a, k:c`
  have v1i : (μ.swap i j).1 i = b := (swapFun_left f i j).trans fj
  have v1j : (μ.swap i j).1 j = a := (swapFun_right f i j).trans fi
  have v1k : (μ.swap i j).1 k = c := (swapFun_other f hki hkj).trans fk
  -- `μ.swap i k` gives `a` to `k`
  have v2k : (μ.swap i k).1 k = a := (swapFun_right f i k).trans fi
  -- `i:b, j:a, k:c` is swap-stable: `i` and `j` already hold their favourite of `a,b,c`
  have nf : NormalForm r (μ.swap i j) := by
    intro x y ⟨hxy, hx, hy⟩
    unfold Prefers at hx hy
    rcases cover x with rfl | rfl | rfl <;> rcases cover y with rfl | rfl | rfl <;>
      first
        | exact hxy rfl
        | (simp only [v1i, v1j, v1k] at hx hy; omega)
  intro hconf
  obtain ⟨d, hd₁, hd₂⟩ := hconf μ _ _ (Star.single s1) (Star.single s2)
  have hd : d = μ.swap i j := star_from_normal nf hd₁
  have hmono := star_pointwise hd₂ k
  rw [hd, v1k, v2k] at hmono
  omega

/-- For three agents with strict preferences, confluence of the helping-swap dynamics is
    *equivalent* to the absence of the triangle obstruction. -/
theorem confluent_iff_noObstruction_three (hr : StrictPrefs r) :
    Confluent (Step r) ↔ ¬ Obstruction r :=
  ⟨fun hc ho => not_confluent_of_obstruction ho hc, confluent_of_noObstruction hr⟩

end Three

/-! ## Link to Section 3.2: the example of `SwapConfluence` contains the obstruction -/

section Section42

/-- The Section 3.2 valuations (higher is better, values in `1..3`) as ranks
    (lower is better): `rank = 3 - value`, agents `a1 a2 a3` indexed `0 1 2`. -/
def r42 (i : Fin 3) (o : SwapConfluence.Obj) : Nat :=
  3 - SwapConfluence.v (if i.1 = 0 then .a1 else if i.1 = 1 then .a2 else .a3) o

theorem strict_r42 : StrictPrefs r42 := by
  unfold StrictPrefs r42
  intro i a b
  revert i
  cases a <;> cases b <;> decide

/-- In Section 3.2, `a1 : y ≻ z ≻ x`, `a2 : x ≻ y, x ≻ z`, `a3 : x ≻ z` — a triangle. -/
theorem section42_obstruction : Obstruction r42 :=
  ⟨0, 1, 2, .x, .y, .z, by unfold Prefers r42; decide⟩

theorem section42_not_confluent : ¬ Confluent (Step r42) :=
  not_confluent_of_obstruction section42_obstruction

end Section42

end TriangleConfluence
