/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cook (1974) Path Systems: Solvability, Polynomial Decider, Marking Game, and Pyramids

This module formalizes the foundational objects of Stephen A. Cook's 1974 paper
*"An observation on time-storage trade off"* (*Journal of Computer and System Sciences*
9(3):308–316, `doi:10.1016/s0022-0000(74)80046-2`):

1. **Path systems (`PathSystem n`):** finite node set `Fin n`, source/axiom set `S`,
   target/terminal set `T`, and ternary admissibility relation `R : Fin n → Fin n → Fin n → Bool`
   where `R u v w = true` means `w` is derivable from `(u, v)`.
2. **Inductive solvability (`Admissible`, `Solvable`):** least closure of `S` under `R`,
   together with solvability (`∃ t ∈ T, Admissible P t`).
3. **Monotonic least fixed-point decider (`decidePathSystem`):** computes `reachIter P n` in
   at most `n` rounds (`O(n^4)` relation queries) and satisfies the exact biconditional
   `decidePathSystem_iff : decidePathSystem P = true ↔ Solvable P`.
4. **Marking / black-pebble game (`MarkingStep`, `MarkingSeg`, `MarkingStrategy`):**
   Cook's marking game on path systems (placing a pebble on a source, placing or sliding a pebble
   onto `w` when both predecessors `u, v` with `R u v w` are pebbled, or removing any pebble),
   together with exact peak-pebble space `pebSpace`, compositional segment combinators, and the
   exact solvability equivalence `solvable_iff_exists_markingStrategy`.
5. **Height-`h` pyramid path system (`pyramidPS h`):** `(h + 1) * (h + 2) / 2` vertices arranged
   in rows `0, ..., h` with sources along the bottom row `r = h`, target at the apex `(0, 0)`,
   exact vertex count `card_pyramidPS`, and an explicit recursive `(h + 1)`-pebble strategy
   (`pyramidPS_upper_bound`).
-/

namespace PNP

namespace Cook74PathSystemCore

/-! ## Section 1: Path Systems and Inductive Solvability -/

/-- A finite Cook (1974) path system on `n` nodes `Fin n`.
`S` is the set of initial/source nodes (axioms), `T` is the set of target/terminal nodes, and
`R u v w = true` means node `w` is admissible whenever both `u` and `v` are admissible. -/
structure PathSystem (n : Nat) where
  -- Source (axiom) nodes.
  S : Finset (Fin n)
  -- Target (terminal) nodes.
  T : Finset (Fin n)
  -- Ternary admissibility relation: `R u v w = true` means `(u, v)` derives `w`.
  R : Fin n → Fin n → Fin n → Bool

/-- Inductive admissibility in a path system `P`: every source is admissible, and `w` is
admissible whenever `u` and `v` are admissible with `P.R u v w = true`. -/
inductive Admissible {n : Nat} (P : PathSystem n) : Fin n → Prop where
  | source {s : Fin n} (hs : s ∈ P.S) : Admissible P s
  | rule {u v w : Fin n} (hu : Admissible P u) (hv : Admissible P v)
      (hR : P.R u v w = true) : Admissible P w

/-- A path system `P` is solvable if at least one target node `t ∈ P.T` is admissible. -/
def Solvable {n : Nat} (P : PathSystem n) : Prop :=
  ∃ t ∈ P.T, Admissible P t

/-! ## Section 2: Monotonic Least Fixed-Point Polynomial-Time Decider -/

/-- One synchronous closure round of the path system `P`: adds all nodes `w` derivable in one
step from pairs `(u, v)` already in `A`. -/
def stepSet {n : Nat} (P : PathSystem n) (A : Finset (Fin n)) : Finset (Fin n) :=
  A ∪ Finset.univ.filter (fun w => ∃ u ∈ A, ∃ v ∈ A, P.R u v w = true)

/-- Membership characterization for `stepSet P A`. -/
theorem mem_stepSet {n : Nat} (P : PathSystem n) (A : Finset (Fin n)) (w : Fin n) :
    w ∈ stepSet P A ↔ w ∈ A ∨ ∃ u ∈ A, ∃ v ∈ A, P.R u v w = true := by
  simp [stepSet]

/-- `stepSet P` is inflationary: `A ⊆ stepSet P A`. -/
theorem subset_stepSet {n : Nat} (P : PathSystem n) (A : Finset (Fin n)) :
    A ⊆ stepSet P A := by
  intro x hx
  exact (mem_stepSet P A x).mpr (Or.inl hx)

/-- `stepSet P` is monotone with respect to set inclusion. -/
theorem stepSet_mono {n : Nat} (P : PathSystem n) {A B : Finset (Fin n)} (hAB : A ⊆ B) :
    stepSet P A ⊆ stepSet P B := by
  intro w hw
  rcases (mem_stepSet P A w).mp hw with hA | ⟨u, hu, v, hv, hR⟩
  · exact (mem_stepSet P B w).mpr (Or.inl (hAB hA))
  · exact (mem_stepSet P B w).mpr (Or.inr ⟨u, hAB hu, v, hAB hv, hR⟩)

/-- Iterated reachability sets starting from `P.S`: `reachIter P 0 = P.S` and
`reachIter P (k + 1) = stepSet P (reachIter P k)`. -/
def reachIter {n : Nat} (P : PathSystem n) : Nat → Finset (Fin n)
  | 0 => P.S
  | k + 1 => stepSet P (reachIter P k)

/-- `reachIter P` is monotone in the round counter. -/
theorem reachIter_mono {n : Nat} (P : PathSystem n) {j k : Nat} (hjk : j ≤ k) :
    reachIter P j ⊆ reachIter P k := by
  induction hjk with
  | refl => exact Finset.Subset.refl _
  | @step m _ ih => exact Finset.Subset.trans ih (subset_stepSet P (reachIter P m))

/-- Once `reachIter P` stabilizes at round `k`, it remains constant for all later rounds. -/
theorem reachIter_stable {n : Nat} (P : PathSystem n) {k : Nat}
    (hEq : reachIter P (k + 1) = reachIter P k) :
    ∀ d : Nat, reachIter P (k + d) = reachIter P k := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    change stepSet P (reachIter P (k + d)) = reachIter P k
    rw [ih]
    exact hEq

/-- Least fixed-point stabilization in at most `n` rounds: `reachIter P (n + 1) = reachIter P n`.
If every round `k ≤ n` were strictly increasing, cardinality would reach `n + 1 > |Fin n|`. -/
theorem reachIter_fixpoint {n : Nat} (P : PathSystem n) :
    reachIter P (n + 1) = reachIter P n := by
  by_contra hne
  have hstrict : ∀ k ≤ n, (reachIter P k).card < (reachIter P (k + 1)).card := by
    intro k hk
    have hsub : reachIter P k ⊆ reachIter P (k + 1) := subset_stepSet P (reachIter P k)
    have hneq : reachIter P (k + 1) ≠ reachIter P k := by
      intro heq
      have h1 : reachIter P (k + (n + 1 - k)) = reachIter P k :=
        reachIter_stable P heq (n + 1 - k)
      have h2 : reachIter P (k + (n - k)) = reachIter P k :=
        reachIter_stable P heq (n - k)
      have e1 : k + (n + 1 - k) = n + 1 := by omega
      have e2 : k + (n - k) = n := by omega
      rw [e1] at h1
      rw [e2] at h2
      exact hne (h1.trans h2.symm)
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hneq h.symm⟩)
  have hcard : ∀ k ≤ n + 1, k ≤ (reachIter P k).card := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hlt := hstrict k (by omega)
      have hk' := ih (by omega)
      omega
  have hbig : n + 1 ≤ (reachIter P (n + 1)).card := hcard (n + 1) (le_refl _)
  have hle : (reachIter P (n + 1)).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (reachIter P (n + 1))
  omega

/-- Every node added in round `k` is inductively admissible. -/
theorem mem_reachIter_imp_admissible {n : Nat} (P : PathSystem n) :
    ∀ (k : Nat) (x : Fin n), x ∈ reachIter P k → Admissible P x := by
  intro k
  induction k with
  | zero =>
    intro x hx
    exact Admissible.source hx
  | succ k ih =>
    intro x hx
    rcases (mem_stepSet P (reachIter P k) x).mp hx with hx' | ⟨u, hu, v, hv, hR⟩
    · exact ih x hx'
    · exact Admissible.rule (ih u hu) (ih v hv) hR

/-- Every inductively admissible node appears in `reachIter P n`. -/
theorem admissible_imp_mem_reachIter {n : Nat} (P : PathSystem n) {x : Fin n}
    (hx : Admissible P x) : x ∈ reachIter P n := by
  induction hx with
  | source hs =>
    exact reachIter_mono P (Nat.zero_le n) hs
  | rule _ _ hR ihu ihv =>
    have hmem : _ ∈ stepSet P (reachIter P n) :=
      (mem_stepSet P (reachIter P n) _).mpr (Or.inr ⟨_, ihu, _, ihv, hR⟩)
    change _ ∈ reachIter P (n + 1) at hmem
    rwa [reachIter_fixpoint P] at hmem

/-- Exact equivalence between `reachIter P n` and `Admissible P`. -/
theorem mem_reachIter_iff_admissible {n : Nat} (P : PathSystem n) (x : Fin n) :
    x ∈ reachIter P n ↔ Admissible P x :=
  ⟨mem_reachIter_imp_admissible P n x, admissible_imp_mem_reachIter P⟩

/-- Polynomial-time decider for path-system solvability: runs `reachIter P` for `n` rounds and
checks whether any target node `t ∈ P.T` is reached. -/
def decidePathSystem {n : Nat} (P : PathSystem n) : Bool :=
  decide (∃ t ∈ P.T, t ∈ reachIter P n)

/-- Soundness and completeness of `decidePathSystem`: it returns `true` iff `P` is solvable. -/
theorem decidePathSystem_iff {n : Nat} (P : PathSystem n) :
    decidePathSystem P = true ↔ Solvable P := by
  simp only [decidePathSystem, decide_eq_true_eq, Solvable]
  constructor
  · rintro ⟨t, ht, hmem⟩
    exact ⟨t, ht, mem_reachIter_imp_admissible P n t hmem⟩
  · rintro ⟨t, ht, hadm⟩
    exact ⟨t, ht, admissible_imp_mem_reachIter P hadm⟩

/-- Explicit upper bound on relation queries made by `decidePathSystem` across `n` rounds:
each round inspects at most `n` candidate target nodes `w` over `n * n` pairs `(u, v)`, giving
`n * (n * n * n) = n ^ 4` total relation queries (plus `n` final target checks). -/
def decidePathSystemQueries (n : Nat) : Nat :=
  n * (n * n * n) + n

/-- The query count of `decidePathSystem` is `n ^ 4 + n = O(n ^ 4)`. -/
theorem decidePathSystemQueries_eq (n : Nat) :
    decidePathSystemQueries n = n ^ 4 + n := by
  unfold decidePathSystemQueries
  ring

/-! ## Section 3: Cook's Marking / Black-Pebble Game on Path Systems -/

/-- One atomic step of Cook's marking (black-pebble) game on a path system `P`.
From pebble configuration `C`:
- `placeSource`: place a pebble on a source `s ∈ P.S`;
- `placeRule`: place a pebble on `w` when both `u, v ∈ C` and `P.R u v w = true`;
- `slideLeft`: slide the pebble on `u` to `w` when both `u, v ∈ C` and `P.R u v w = true`;
- `slideRight`: slide the pebble on `v` to `w` when both `u, v ∈ C` and `P.R u v w = true`;
- `remove`: remove a pebble from any node `x`. -/
inductive MarkingStep {n : Nat} (P : PathSystem n) :
    Finset (Fin n) → Finset (Fin n) → Prop where
  | placeSource (C : Finset (Fin n)) {s : Fin n} (hs : s ∈ P.S) :
      MarkingStep P C (insert s C)
  | placeRule (C : Finset (Fin n)) {u v w : Fin n}
      (hu : u ∈ C) (hv : v ∈ C) (hR : P.R u v w = true) :
      MarkingStep P C (insert w C)
  | slideLeft (C : Finset (Fin n)) {u v w : Fin n}
      (hu : u ∈ C) (hv : v ∈ C) (hR : P.R u v w = true) :
      MarkingStep P C (insert w (C.erase u))
  | slideRight (C : Finset (Fin n)) {u v w : Fin n}
      (hu : u ∈ C) (hv : v ∈ C) (hR : P.R u v w = true) :
      MarkingStep P C (insert w (C.erase v))
  | remove (C : Finset (Fin n)) (x : Fin n) :
      MarkingStep P C (C.erase x)

/-- Every vertex pebbled in `C'` after a valid `MarkingStep` from `C` is either already in `C`,
a source, or derived by `P.R` from two vertices in `C`. -/
theorem MarkingStep.mem_cases {n : Nat} {P : PathSystem n} {C C' : Finset (Fin n)}
    (h : MarkingStep P C C') {x : Fin n} (hx : x ∈ C') :
    x ∈ C ∨ x ∈ P.S ∨ ∃ u ∈ C, ∃ v ∈ C, P.R u v x = true := by
  cases h with
  | placeSource hs =>
    rcases Finset.mem_insert.mp hx with rfl | hC
    · exact Or.inr (Or.inl hs)
    · exact Or.inl hC
  | placeRule hu hv hR =>
    rcases Finset.mem_insert.mp hx with rfl | hC
    · exact Or.inr (Or.inr ⟨_, hu, _, hv, hR⟩)
    · exact Or.inl hC
  | slideLeft hu hv hR =>
    rcases Finset.mem_insert.mp hx with rfl | hC
    · exact Or.inr (Or.inr ⟨_, hu, _, hv, hR⟩)
    · exact Or.inl (Finset.mem_of_mem_erase hC)
  | slideRight hu hv hR =>
    rcases Finset.mem_insert.mp hx with rfl | hC
    · exact Or.inr (Or.inr ⟨_, hu, _, hv, hR⟩)
    · exact Or.inl (Finset.mem_of_mem_erase hC)
  | remove _ =>
    exact Or.inl (Finset.mem_of_mem_erase hx)

/-- Every `MarkingStep` adds at most one new vertex outside `C`. -/
theorem MarkingStep.exists_new_le_one {n : Nat} {P : PathSystem n} {C C' : Finset (Fin n)}
    (h : MarkingStep P C C') :
    ∃ w : Fin n, ∀ x ∈ C', x ∉ C → x = w := by
  cases h with
  | @placeSource s _ =>
    refine ⟨s, fun x hx hnot => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hC
    · rfl
    · exact absurd hC hnot
  | @placeRule _ _ w _ _ _ =>
    refine ⟨w, fun x hx hnot => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hC
    · rfl
    · exact absurd hC hnot
  | @slideLeft _ _ w _ _ _ =>
    refine ⟨w, fun x hx hnot => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hC
    · rfl
    · exact absurd (Finset.mem_of_mem_erase hC) hnot
  | @slideRight _ _ w _ _ _ =>
    refine ⟨w, fun x hx hnot => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hC
    · rfl
    · exact absurd (Finset.mem_of_mem_erase hC) hnot
  | remove x =>
    exact ⟨x, fun y hy hnot => absurd (Finset.mem_of_mem_erase hy) hnot⟩

/-- A compositional marking-game segment on `P` moving from configuration `startCfg` to `endCfg`
in `len` valid steps. -/
structure MarkingSeg {n : Nat} (P : PathSystem n) (startCfg endCfg : Finset (Fin n)) where
  -- Number of steps in the segment.
  len : Nat
  -- Configuration sequence (`0 .. len`).
  cfg : Nat → Finset (Fin n)
  -- Starting configuration equals `startCfg`.
  init_eq : cfg 0 = startCfg
  -- Ending configuration equals `endCfg`.
  final_eq : cfg len = endCfg
  -- Every consecutive transition `t → t + 1` (`t < len`) is a valid `MarkingStep`.
  step_valid : ∀ t, t < len → MarkingStep P (cfg t) (cfg (t + 1))

/-- Peak pebble count of a `MarkingSeg` over steps `0 .. len`. -/
def MarkingSeg.pebSpace {n : Nat} {P : PathSystem n} {A B : Finset (Fin n)}
    (seg : MarkingSeg P A B) : Nat :=
  (Finset.range (seg.len + 1)).sup (fun t => (seg.cfg t).card)

/-- Every configuration in a `MarkingSeg` has size at most `seg.pebSpace`. -/
theorem MarkingSeg.card_le_pebSpace {n : Nat} {P : PathSystem n} {A B : Finset (Fin n)}
    (seg : MarkingSeg P A B) {t : Nat} (ht : t ≤ seg.len) :
    (seg.cfg t).card ≤ seg.pebSpace := by
  exact Finset.le_sup (f := fun i => (seg.cfg i).card) (Finset.mem_range.mpr (by omega))

/-- Characterization of `seg.pebSpace ≤ s` as a pointwise cardinality bound. -/
theorem MarkingSeg.pebSpace_le_iff {n : Nat} {P : PathSystem n} {A B : Finset (Fin n)}
    (seg : MarkingSeg P A B) (s : Nat) :
    seg.pebSpace ≤ s ↔ ∀ t ≤ seg.len, (seg.cfg t).card ≤ s := by
  simp only [MarkingSeg.pebSpace, Finset.sup_le_iff, Finset.mem_range]
  constructor
  · intro h t ht; exact h t (by omega)
  · intro h t ht; exact h t (by omega)

/-- Zero-step reflexive segment from `A` to `A`. -/
def MarkingSeg.refl {n : Nat} (P : PathSystem n) (A : Finset (Fin n)) : MarkingSeg P A A where
  len := 0
  cfg := fun _ => A
  init_eq := rfl
  final_eq := rfl
  step_valid := fun _ ht => by omega

/-- Single-step segment wrapping a `MarkingStep`. -/
def MarkingSeg.single {n : Nat} {P : PathSystem n} {A B : Finset (Fin n)}
    (h : MarkingStep P A B) : MarkingSeg P A B where
  len := 1
  cfg := fun t => if t = 0 then A else B
  init_eq := rfl
  final_eq := rfl
  step_valid := fun t ht => by
    have ht0 : t = 0 := by omega
    subst ht0
    simpa using h

/-- Peak pebble count of a single-step segment is `max A.card B.card`. -/
theorem MarkingSeg.single_pebSpace_le {n : Nat} {P : PathSystem n} {A B : Finset (Fin n)}
    (h : MarkingStep P A B) {s : Nat} (hA : A.card ≤ s) (hB : B.card ≤ s) :
    (MarkingSeg.single h).pebSpace ≤ s := by
  rw [MarkingSeg.pebSpace_le_iff]
  intro t ht
  by_cases h0 : t = 0
  · subst h0; exact hA
  · simp [MarkingSeg.single, h0, hB]

/-- Rewrite the endpoints of a `MarkingSeg` along equalities without changing `pebSpace`. -/
def MarkingSeg.cast {n : Nat} {P : PathSystem n} {A₁ A₂ B₁ B₂ : Finset (Fin n)}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (seg : MarkingSeg P A₁ B₁) : MarkingSeg P A₂ B₂ where
  len := seg.len
  cfg := seg.cfg
  init_eq := seg.init_eq.trans hA
  final_eq := seg.final_eq.trans hB
  step_valid := seg.step_valid

/-- `MarkingSeg.cast` preserves `pebSpace` definitionally. -/
theorem MarkingSeg.cast_pebSpace {n : Nat} {P : PathSystem n} {A₁ A₂ B₁ B₂ : Finset (Fin n)}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (seg : MarkingSeg P A₁ B₁) :
    (seg.cast hA hB).pebSpace = seg.pebSpace := rfl

/-- Concatenation of two compatible marking-game segments `A ⇝ B` and `B ⇝ C`. -/
def MarkingSeg.trans {n : Nat} {P : PathSystem n} {A B C : Finset (Fin n)}
    (s₁ : MarkingSeg P A B) (s₂ : MarkingSeg P B C) : MarkingSeg P A C where
  len := s₁.len + s₂.len
  cfg := fun t => if t ≤ s₁.len then s₁.cfg t else s₂.cfg (t - s₁.len)
  init_eq := by simp [s₁.init_eq]
  final_eq := by
    by_cases h2 : s₂.len = 0
    · have hBC : B = C := s₂.init_eq.symm.trans (h2 ▸ s₂.final_eq)
      simp [h2, s₁.final_eq, hBC]
    · have hlt : ¬ (s₁.len + s₂.len ≤ s₁.len) := by omega
      simp [hlt, s₂.final_eq]
  step_valid := by
    intro t ht
    by_cases h1 : t < s₁.len
    · have h1a : t ≤ s₁.len := by omega
      have h1b : t + 1 ≤ s₁.len := by omega
      simp only [h1a, h1b, ↓reduceIte]
      exact s₁.step_valid t h1
    · by_cases heq : t = s₁.len
      · subst heq
        have hnot : ¬ (s₁.len + 1 ≤ s₁.len) := by omega
        simp only [le_refl, ↓reduceIte, hnot, Nat.add_sub_cancel_left]
        have h0 := s₂.step_valid 0 (by omega)
        rw [s₂.init_eq] at h0
        rw [s₁.final_eq]
        exact h0
      · have ha : ¬ (t ≤ s₁.len) := by omega
        have hb : ¬ (t + 1 ≤ s₁.len) := by omega
        simp only [ha, hb, ↓reduceIte]
        have hsub : t + 1 - s₁.len = (t - s₁.len) + 1 := by omega
        rw [hsub]
        exact s₂.step_valid (t - s₁.len) (by omega)

/-- Peak pebble count of a concatenated segment is bounded by `max s₁.pebSpace s₂.pebSpace`. -/
theorem MarkingSeg.trans_pebSpace_le {n : Nat} {P : PathSystem n} {A B C : Finset (Fin n)}
    (s₁ : MarkingSeg P A B) (s₂ : MarkingSeg P B C) {k : Nat}
    (h1 : s₁.pebSpace ≤ k) (h2 : s₂.pebSpace ≤ k) :
    (s₁.trans s₂).pebSpace ≤ k := by
  rw [MarkingSeg.pebSpace_le_iff]
  intro t ht
  dsimp only [MarkingSeg.trans] at ht ⊢
  split_ifs with hle
  · exact le_trans (s₁.card_le_pebSpace hle) h1
  · exact le_trans (s₂.card_le_pebSpace (by omega)) h2

/-- Structure for an injective path-system homomorphism `φ : Fin m → Fin n` preserving sources
and the ternary admissibility relation. -/
structure PathSystemHom {m n : Nat} (P : PathSystem m) (Q : PathSystem n) where
  -- Underlying node map.
  toFun : Fin m → Fin n
  -- Injectivity of `toFun`.
  inj : Function.Injective toFun
  -- Preservation of sources.
  map_source : ∀ s ∈ P.S, toFun s ∈ Q.S
  -- Preservation of the ternary relation.
  map_rel : ∀ u v w, P.R u v w = true → Q.R (toFun u) (toFun v) (toFun w) = true

/-- Push a `MarkingStep` forward along an injective `PathSystemHom`. -/
theorem MarkingStep.map {m n : Nat} {P : PathSystem m} {Q : PathSystem n}
    (φ : PathSystemHom P Q) {C C' : Finset (Fin m)} (h : MarkingStep P C C') :
    MarkingStep Q (C.image φ.toFun) (C'.image φ.toFun) := by
  cases h with
  | placeSource hs =>
    rw [Finset.image_insert]
    exact MarkingStep.placeSource _ (φ.map_source _ hs)
  | placeRule hu hv hR =>
    rw [Finset.image_insert]
    exact MarkingStep.placeRule _ (Finset.mem_image_of_mem _ hu)
      (Finset.mem_image_of_mem _ hv) (φ.map_rel _ _ _ hR)
  | slideLeft hu hv hR =>
    rw [Finset.image_insert, Finset.image_erase φ.inj]
    exact MarkingStep.slideLeft _ (Finset.mem_image_of_mem _ hu)
      (Finset.mem_image_of_mem _ hv) (φ.map_rel _ _ _ hR)
  | slideRight hu hv hR =>
    rw [Finset.image_insert, Finset.image_erase φ.inj]
    exact MarkingStep.slideRight _ (Finset.mem_image_of_mem _ hu)
      (Finset.mem_image_of_mem _ hv) (φ.map_rel _ _ _ hR)
  | remove x =>
    rw [Finset.image_erase φ.inj]
    exact MarkingStep.remove _ (φ.toFun x)

/-- Push a `MarkingStep` forward along an injective `PathSystemHom` while keeping a bystander
set `E` completely disjoint from the image of `φ`. -/
theorem MarkingStep.mapWithBystander {m n : Nat} {P : PathSystem m} {Q : PathSystem n}
    (φ : PathSystemHom P Q) (E : Finset (Fin n))
    (hE : ∀ x : Fin m, φ.toFun x ∉ E) {C C' : Finset (Fin m)} (h : MarkingStep P C C') :
    MarkingStep Q (C.image φ.toFun ∪ E) (C'.image φ.toFun ∪ E) := by
  cases h with
  | @placeSource s hs =>
    have heq : (insert s C).image φ.toFun ∪ E = insert (φ.toFun s) (C.image φ.toFun ∪ E) := by
      rw [Finset.image_insert]; ext y; simp
    rw [heq]
    exact MarkingStep.placeSource _ (φ.map_source s hs)
  | @placeRule u v w hu hv hR =>
    have heq : (insert w C).image φ.toFun ∪ E = insert (φ.toFun w) (C.image φ.toFun ∪ E) := by
      rw [Finset.image_insert]; ext y; simp
    rw [heq]
    exact MarkingStep.placeRule _ (Finset.mem_union_left E (Finset.mem_image_of_mem _ hu))
      (Finset.mem_union_left E (Finset.mem_image_of_mem _ hv)) (φ.map_rel u v w hR)
  | slideLeft hu hv hR =>
    rename_i u v w
    have huE : φ.toFun u ∉ E := hE u
    have heq : (insert w (C.erase u)).image φ.toFun ∪ E =
        insert (φ.toFun w) ((C.image φ.toFun ∪ E).erase (φ.toFun u)) := by
      rw [Finset.image_insert, Finset.image_erase φ.inj]
      ext y
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ((rfl | ⟨hyu, hyC⟩) | hyE)
        · exact Or.inl rfl
        · exact Or.inr ⟨hyu, Or.inl hyC⟩
        · exact Or.inr ⟨fun h => huE (h ▸ hyE), Or.inr hyE⟩
      · rintro (rfl | ⟨hyu, hyC | hyE⟩)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr ⟨hyu, hyC⟩)
        · exact Or.inr hyE
    rw [heq]
    exact MarkingStep.slideLeft _ (Finset.mem_union_left E (Finset.mem_image_of_mem _ hu))
      (Finset.mem_union_left E (Finset.mem_image_of_mem _ hv)) (φ.map_rel _ _ _ hR)
  | slideRight hu hv hR =>
    rename_i u v w
    have hvE : φ.toFun v ∉ E := hE v
    have heq : (insert w (C.erase v)).image φ.toFun ∪ E =
        insert (φ.toFun w) ((C.image φ.toFun ∪ E).erase (φ.toFun v)) := by
      rw [Finset.image_insert, Finset.image_erase φ.inj]
      ext y
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ((rfl | ⟨hyv, hyC⟩) | hyE)
        · exact Or.inl rfl
        · exact Or.inr ⟨hyv, Or.inl hyC⟩
        · exact Or.inr ⟨fun h => hvE (h ▸ hyE), Or.inr hyE⟩
      · rintro (rfl | ⟨hyv, hyC | hyE⟩)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr ⟨hyv, hyC⟩)
        · exact Or.inr hyE
    rw [heq]
    exact MarkingStep.slideRight _ (Finset.mem_union_left E (Finset.mem_image_of_mem _ hu))
      (Finset.mem_union_left E (Finset.mem_image_of_mem _ hv)) (φ.map_rel _ _ _ hR)
  | remove x =>
    have hxE : φ.toFun x ∉ E := hE x
    have heq : (C.erase x).image φ.toFun ∪ E = (C.image φ.toFun ∪ E).erase (φ.toFun x) := by
      rw [Finset.image_erase φ.inj]
      ext y
      simp only [Finset.mem_union, Finset.mem_erase]
      constructor
      · rintro (⟨hyx, hyC⟩ | hyE)
        · exact ⟨hyx, Or.inl hyC⟩
        · exact ⟨fun h => hxE (h ▸ hyE), Or.inr hyE⟩
      · rintro ⟨hyx, hyC | hyE⟩
        · exact Or.inl ⟨hyx, hyC⟩
        · exact Or.inr hyE
    rw [heq]
    exact MarkingStep.remove _ (φ.toFun x)

/-- Push a `MarkingSeg` forward along a `PathSystemHom` while holding a disjoint bystander set
`E` pebbled throughout. -/
def MarkingSeg.mapWithBystander {m n : Nat} {P : PathSystem m} {Q : PathSystem n}
    (φ : PathSystemHom P Q) (E : Finset (Fin n)) (hE : ∀ x : Fin m, φ.toFun x ∉ E)
    {A B : Finset (Fin m)} (seg : MarkingSeg P A B) :
    MarkingSeg Q (A.image φ.toFun ∪ E) (B.image φ.toFun ∪ E) where
  len := seg.len
  cfg := fun t => (seg.cfg t).image φ.toFun ∪ E
  init_eq := by rw [seg.init_eq]
  final_eq := by rw [seg.final_eq]
  step_valid := fun t ht => MarkingStep.mapWithBystander φ E hE (seg.step_valid t ht)

/-- Peak pebble count of `mapWithBystander` increases by at most `E.card`. -/
theorem MarkingSeg.mapWithBystander_pebSpace_le {m n : Nat} {P : PathSystem m} {Q : PathSystem n}
    (φ : PathSystemHom P Q) (E : Finset (Fin n)) (hE : ∀ x : Fin m, φ.toFun x ∉ E)
    {A B : Finset (Fin m)} (seg : MarkingSeg P A B) :
    (seg.mapWithBystander φ E hE).pebSpace ≤ seg.pebSpace + E.card := by
  rw [MarkingSeg.pebSpace_le_iff]
  intro t ht
  dsimp only [MarkingSeg.mapWithBystander]
  calc
    ((seg.cfg t).image φ.toFun ∪ E).card
      ≤ ((seg.cfg t).image φ.toFun).card + E.card := Finset.card_union_le _ _
    _ = (seg.cfg t).card + E.card := by rw [Finset.card_image_of_injective _ φ.inj]
    _ ≤ seg.pebSpace + E.card := Nat.add_le_add_right (seg.card_le_pebSpace ht) E.card

/-- Push a `MarkingSeg` forward along a `PathSystemHom` with empty bystander set. -/
def MarkingSeg.map {m n : Nat} {P : PathSystem m} {Q : PathSystem n}
    (φ : PathSystemHom P Q) {A B : Finset (Fin m)} (seg : MarkingSeg P A B) :
    MarkingSeg Q (A.image φ.toFun) (B.image φ.toFun) where
  len := seg.len
  cfg := fun t => (seg.cfg t).image φ.toFun
  init_eq := by rw [seg.init_eq]
  final_eq := by rw [seg.final_eq]
  step_valid := fun t ht => MarkingStep.map φ (seg.step_valid t ht)

/-- Pushing a `MarkingSeg` along an injective homomorphism preserves `pebSpace`. -/
theorem MarkingSeg.map_pebSpace_le {m n : Nat} {P : PathSystem m} {Q : PathSystem n}
    (φ : PathSystemHom P Q) {A B : Finset (Fin m)} (seg : MarkingSeg P A B) :
    (seg.map φ).pebSpace ≤ seg.pebSpace := by
  rw [MarkingSeg.pebSpace_le_iff]
  intro t ht
  dsimp only [MarkingSeg.map]
  rw [Finset.card_image_of_injective _ φ.inj]
  exact seg.card_le_pebSpace ht

/-- A complete marking-game strategy on `P`, starting from the empty configuration `∅`. -/
structure MarkingStrategy {n : Nat} (P : PathSystem n) where
  -- Number of steps in the strategy.
  len : Nat
  -- Configuration at each step `t`.
  cfg : Nat → Finset (Fin n)
  -- Initial configuration is empty.
  init_empty : cfg 0 = ∅
  -- Every transition `t → t + 1` (`t < len`) is a valid `MarkingStep`.
  step_valid : ∀ t, t < len → MarkingStep P (cfg t) (cfg (t + 1))

/-- Peak number of pebbles simultaneously held by `strat` across steps `0 .. strat.len`. -/
def MarkingStrategy.pebSpace {n : Nat} {P : PathSystem n} (strat : MarkingStrategy P) : Nat :=
  (Finset.range (strat.len + 1)).sup (fun t => (strat.cfg t).card)

/-- Every configuration along `strat` has cardinality at most `strat.pebSpace`. -/
theorem MarkingStrategy.card_le_pebSpace {n : Nat} {P : PathSystem n}
    (strat : MarkingStrategy P) {t : Nat} (ht : t ≤ strat.len) :
    (strat.cfg t).card ≤ strat.pebSpace := by
  exact Finset.le_sup (f := fun i => (strat.cfg i).card) (Finset.mem_range.mpr (by omega))

/-- Pointwise characterization of `strat.pebSpace ≤ s`. -/
theorem MarkingStrategy.pebSpace_le_iff {n : Nat} {P : PathSystem n}
    (strat : MarkingStrategy P) (s : Nat) :
    strat.pebSpace ≤ s ↔ ∀ t ≤ strat.len, (strat.cfg t).card ≤ s := by
  simp only [MarkingStrategy.pebSpace, Finset.sup_le_iff, Finset.mem_range]
  constructor
  · intro h t ht; exact h t (by omega)
  · intro h t ht; exact h t (by omega)

/-- Convert a `MarkingSeg P ∅ B` into a `MarkingStrategy P` with identical `pebSpace`. -/
def MarkingSeg.toStrategy {n : Nat} {P : PathSystem n} {B : Finset (Fin n)}
    (seg : MarkingSeg P ∅ B) : MarkingStrategy P where
  len := seg.len
  cfg := seg.cfg
  init_empty := seg.init_eq
  step_valid := seg.step_valid

/-- `toStrategy` preserves `pebSpace` identically. -/
theorem MarkingSeg.toStrategy_pebSpace {n : Nat} {P : PathSystem n} {B : Finset (Fin n)}
    (seg : MarkingSeg P ∅ B) :
    seg.toStrategy.pebSpace = seg.pebSpace := rfl

/-- Predicate stating that a marking strategy pebbles some target node `t ∈ P.T` at its final
step (or equivalently, after truncation, at some step `≤ len`). -/
def PebblesTarget {n : Nat} (P : PathSystem n) (strat : MarkingStrategy P) : Prop :=
  ∃ t ∈ P.T, ∃ k ≤ strat.len, t ∈ strat.cfg k

/-- Predicate stating that `P` can be solved in the marking game using at most `s` pebbles. -/
def MarkingGame {n : Nat} (P : PathSystem n) (s : Nat) : Prop :=
  ∃ strat : MarkingStrategy P, PebblesTarget P strat ∧ strat.pebSpace ≤ s

/-- Soundness of the marking game: every node pebbled at any step `k ≤ strat.len` is
inductively `Admissible`. -/
theorem markingStrategy_sound {n : Nat} {P : PathSystem n} (strat : MarkingStrategy P) :
    ∀ k ≤ strat.len, ∀ x ∈ strat.cfg k, Admissible P x := by
  intro k
  induction k with
  | zero =>
    intro _ x hx
    rw [strat.init_empty] at hx
    exact absurd hx (Finset.notMem_empty x)
  | succ k ih =>
    intro hk x hx
    have hstep := strat.step_valid k (by omega)
    rcases hstep.mem_cases hx with hprev | hs | ⟨u, hu, v, hv, hR⟩
    · exact ih (by omega) x hprev
    · exact Admissible.source hs
    · exact Admissible.rule (ih (by omega) u hu) (ih (by omega) v hv) hR

/-- A monotone (place-only) strategy segment growing from any base configuration `A` to a
configuration containing an admissible node `x`. -/
theorem admissible_imp_place_seg {n : Nat} (P : PathSystem n) {x : Fin n}
    (hx : Admissible P x) :
    ∀ A : Finset (Fin n), ∃ B : Finset (Fin n),
      A ⊆ B ∧ x ∈ B ∧ Nonempty (MarkingSeg P A B) := by
  induction hx with
  | @source s hs =>
    intro A
    refine ⟨insert s A, Finset.subset_insert s A, Finset.mem_insert_self s A, ?_⟩
    exact ⟨MarkingSeg.single (MarkingStep.placeSource A hs)⟩
  | @rule u v w _ _ hR ihu ihv =>
    intro A
    obtain ⟨B₁, hAB₁, huB₁, ⟨seg₁⟩⟩ := ihu A
    obtain ⟨B₂, hB₁B₂, hvB₂, ⟨seg₂⟩⟩ := ihv B₁
    have huB₂ : u ∈ B₂ := hB₁B₂ huB₁
    refine ⟨insert w B₂, Finset.Subset.trans hAB₁ (Finset.Subset.trans hB₁B₂
      (Finset.subset_insert w B₂)), Finset.mem_insert_self w B₂, ?_⟩
    exact ⟨seg₁.trans (seg₂.trans (MarkingSeg.single (MarkingStep.placeRule B₂ huB₂ hvB₂ hR)))⟩

/-- Exact equivalence between path-system solvability and the existence of a target-pebbling
marking strategy. -/
theorem solvable_iff_exists_markingStrategy {n : Nat} (P : PathSystem n) :
    Solvable P ↔ ∃ strat : MarkingStrategy P, PebblesTarget P strat := by
  constructor
  · rintro ⟨t, htT, hadm⟩
    obtain ⟨B, _, htB, ⟨seg⟩⟩ := admissible_imp_place_seg P hadm ∅
    refine ⟨seg.toStrategy, t, htT, seg.len, le_refl _, ?_⟩
    simpa [MarkingSeg.toStrategy, seg.final_eq] using htB
  · rintro ⟨strat, t, htT, k, hk, hmem⟩
    exact ⟨t, htT, markingStrategy_sound strat k hk t hmem⟩

/-! ## Section 4: Height-`h` Pyramid Path System and Linear `(h + 1)`-Pebble Strategy -/

/-- Triangular number `triNum k = k * (k + 1) / 2`. -/
def triNum (k : Nat) : Nat :=
  k * (k + 1) / 2

/-- Recurrence `triNum (k + 1) = triNum k + (k + 1)`. -/
theorem triNum_succ (k : Nat) : triNum (k + 1) = triNum k + (k + 1) := by
  unfold triNum
  have heq : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
  rw [heq]
  omega

/-- Monotonicity of `triNum`. -/
theorem triNum_mono {a b : Nat} (hab : a ≤ b) : triNum a ≤ triNum b := by
  induction hab with
  | refl => exact le_refl _
  | @step m _ ih => rw [triNum_succ]; omega

/-- Number of nodes in the height-`h` pyramid path system: `(h + 1) * (h + 2) / 2`. -/
def pyramidSize (h : Nat) : Nat :=
  triNum (h + 1)

/-- Closed-form formula for `pyramidSize h`. -/
theorem card_pyramidPS (h : Nat) : pyramidSize h = (h + 1) * (h + 2) / 2 := rfl

/-- `pyramidSize h` is always positive (`≥ 1`). -/
theorem pyramidSize_pos (h : Nat) : 0 < pyramidSize h := by
  induction h with
  | zero => decide
  | succ h ih =>
    unfold pyramidSize at ih ⊢
    rw [triNum_succ]
    omega

/-- Decodes a flat pyramid index `k` into its `(row, col)` coordinates with `col ≤ row` and
`triNum row + col = k`. -/
def pyrCoord : Nat → Nat × Nat
  | 0 => (0, 0)
  | k + 1 =>
    let p := pyrCoord k
    if p.2 < p.1 then (p.1, p.2 + 1) else (p.1 + 1, 0)

/-- The decoded column never exceeds the decoded row. -/
theorem pyrCoord_col_le_row (k : Nat) : (pyrCoord k).2 ≤ (pyrCoord k).1 := by
  induction k with
  | zero => exact le_refl 0
  | succ k ih =>
    dsimp only [pyrCoord]
    split_ifs with hlt
    · omega
    · exact Nat.zero_le _

/-- Decoding inverts triangular indexing: `triNum (pyrCoord k).1 + (pyrCoord k).2 = k`. -/
theorem triNum_pyrCoord (k : Nat) : triNum (pyrCoord k).1 + (pyrCoord k).2 = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hle := pyrCoord_col_le_row k
    dsimp only [pyrCoord]
    split_ifs with hlt
    · dsimp only
      omega
    · dsimp only
      have heq : (pyrCoord k).2 = (pyrCoord k).1 := by omega
      rw [triNum_succ]
      omega

/-- Injectivity of triangular coordinate encoding `(r, c) ↦ triNum r + c` on `c ≤ r`. -/
theorem triNum_add_inj {r₁ c₁ r₂ c₂ : Nat} (hc₁ : c₁ ≤ r₁) (hc₂ : c₂ ≤ r₂)
    (heq : triNum r₁ + c₁ = triNum r₂ + c₂) : r₁ = r₂ ∧ c₁ = c₂ := by
  by_cases hlt : r₁ < r₂
  · have hmono : triNum (r₁ + 1) ≤ triNum r₂ := triNum_mono hlt
    rw [triNum_succ] at hmono
    omega
  · by_cases hgt : r₂ < r₁
    · have hmono : triNum (r₂ + 1) ≤ triNum r₁ := triNum_mono hgt
      rw [triNum_succ] at hmono
      omega
    · have hr : r₁ = r₂ := by omega
      subst hr
      exact ⟨rfl, by omega⟩

/-- `pyrCoord` inverts `(r, c) ↦ triNum r + c` whenever `c ≤ r`. -/
theorem pyrCoord_triNum_add {r c : Nat} (hc : c ≤ r) :
    pyrCoord (triNum r + c) = (r, c) := by
  have h1 := pyrCoord_col_le_row (triNum r + c)
  have h2 := triNum_pyrCoord (triNum r + c)
  have hinj := triNum_add_inj h1 hc h2
  exact Prod.ext hinj.1 hinj.2

/-- Bound lemma: `triNum r + c < pyramidSize h` whenever `r ≤ h` and `c ≤ r`. -/
theorem triNum_add_lt_pyramidSize {h r c : Nat} (hr : r ≤ h) (hc : c ≤ r) :
    triNum r + c < pyramidSize h := by
  have h1 : triNum (r + 1) ≤ triNum (h + 1) := triNum_mono (Nat.add_le_add_right hr 1)
  rw [triNum_succ] at h1
  unfold pyramidSize
  omega

/-- Row bound for any vertex index `v : Fin (pyramidSize h)`. -/
theorem pyrCoord_row_le {h : Nat} (v : Fin (pyramidSize h)) : (pyrCoord v.val).1 ≤ h := by
  by_contra hgt
  have hlt : h + 1 ≤ (pyrCoord v.val).1 := by omega
  have h1 : triNum (h + 1) ≤ triNum (pyrCoord v.val).1 := triNum_mono hlt
  have h2 := triNum_pyrCoord v.val
  have hv := v.isLt
  unfold pyramidSize at hv
  omega

/-- Construct the vertex `(r, c)` inside `Fin (pyramidSize h)`. -/
def pyrNode (h r c : Nat) (hr : r ≤ h) (hc : c ≤ r) : Fin (pyramidSize h) :=
  ⟨triNum r + c, triNum_add_lt_pyramidSize hr hc⟩

/-- Coordinate recovery for `pyrNode`. -/
theorem pyrCoord_pyrNode (h r c : Nat) (hr : r ≤ h) (hc : c ≤ r) :
    pyrCoord (pyrNode h r c hr hc).val = (r, c) :=
  pyrCoord_triNum_add hc

/-- Every vertex `v : Fin (pyramidSize h)` equals `pyrNode` at its decoded coordinates. -/
theorem pyrNode_pyrCoord {h : Nat} (v : Fin (pyramidSize h)) :
    pyrNode h (pyrCoord v.val).1 (pyrCoord v.val).2 (pyrCoord_row_le v)
      (pyrCoord_col_le_row v.val) = v := by
  apply Fin.ext
  exact triNum_pyrCoord v.val

/-- The apex node `(0, 0)` of the height-`h` pyramid. -/
def pyrApex (h : Nat) : Fin (pyramidSize h) :=
  pyrNode h 0 0 (Nat.zero_le h) (le_refl 0)

/-- The height-`h` pyramid path system (`pyramidPS h`):
- Vertices: `(r, c)` with `0 ≤ r ≤ h` and `0 ≤ c ≤ r` (`(h + 1)(h + 2) / 2` nodes).
- Sources `S`: bottom row `r = h`.
- Target `T`: singleton `{pyrApex h}` (`(0, 0)`).
- Relation `R u v w = true` iff `w = (r, c)`, `u = (r + 1, c)`, `v = (r + 1, c + 1)`. -/
def pyramidPS (h : Nat) : PathSystem (pyramidSize h) where
  S := Finset.univ.filter (fun v => (pyrCoord v.val).1 = h)
  T := {pyrApex h}
  R := fun u v w =>
    let pu := pyrCoord u.val
    let pv := pyrCoord v.val
    let pw := pyrCoord w.val
    decide (pu.1 = pw.1 + 1 ∧ pu.2 = pw.2 ∧ pv.1 = pw.1 + 1 ∧ pv.2 = pw.2 + 1)

/-- Characterization of source membership in `pyramidPS h`. -/
theorem mem_pyramidPS_S {h : Nat} (v : Fin (pyramidSize h)) :
    v ∈ (pyramidPS h).S ↔ (pyrCoord v.val).1 = h := by
  simp [pyramidPS]

/-- Characterization of target membership in `pyramidPS h`. -/
theorem mem_pyramidPS_T {h : Nat} (v : Fin (pyramidSize h)) :
    v ∈ (pyramidPS h).T ↔ v = pyrApex h := by
  simp [pyramidPS]

/-- Characterization of the ternary relation in `pyramidPS h`. -/
theorem pyramidPS_R_iff {h : Nat} (u v w : Fin (pyramidSize h)) :
    (pyramidPS h).R u v w = true ↔
      (pyrCoord u.val).1 = (pyrCoord w.val).1 + 1 ∧
      (pyrCoord u.val).2 = (pyrCoord w.val).2 ∧
      (pyrCoord v.val).1 = (pyrCoord w.val).1 + 1 ∧
      (pyrCoord v.val).2 = (pyrCoord w.val).2 + 1 := by
  simp [pyramidPS]

/-- Left sub-pyramid embedding `pyramidPS h ↪ pyramidPS (h + 1)` shifting `(r, c) ↦ (r + 1, c)`. -/
def pyrEmbedLeft (h : Nat) : PathSystemHom (pyramidPS h) (pyramidPS (h + 1)) where
  toFun v :=
    let p := pyrCoord v.val
    pyrNode (h + 1) (p.1 + 1) p.2 (Nat.add_le_add_right (pyrCoord_row_le v) 1)
      (Nat.le_succ_of_le (pyrCoord_col_le_row v.val))
  inj := by
    intro v₁ v₂ heq
    have hc := congrArg (fun x => pyrCoord x.val) heq
    rw [pyrCoord_pyrNode, pyrCoord_pyrNode] at hc
    have hr : (pyrCoord v₁.val).1 = (pyrCoord v₂.val).1 := by
      have := congrArg Prod.fst hc; omega
    have hcol : (pyrCoord v₁.val).2 = (pyrCoord v₂.val).2 := by
      simpa using congrArg Prod.snd hc
    apply Fin.ext
    rw [← triNum_pyrCoord v₁.val, ← triNum_pyrCoord v₂.val, hr, hcol]
  map_source := by
    intro s hs
    rw [mem_pyramidPS_S] at hs ⊢
    rw [pyrCoord_pyrNode]
    dsimp only
    omega
  map_rel := by
    intro u v w hR
    rw [pyramidPS_R_iff] at hR ⊢
    rw [pyrCoord_pyrNode, pyrCoord_pyrNode, pyrCoord_pyrNode]
    dsimp only
    omega

/-- Right sub-pyramid embedding `pyramidPS h ↪ pyramidPS (h + 1)` shifting
`(r, c) ↦ (r + 1, c + 1)`. -/
def pyrEmbedRight (h : Nat) : PathSystemHom (pyramidPS h) (pyramidPS (h + 1)) where
  toFun v :=
    let p := pyrCoord v.val
    pyrNode (h + 1) (p.1 + 1) (p.2 + 1) (Nat.add_le_add_right (pyrCoord_row_le v) 1)
      (Nat.add_le_add_right (pyrCoord_col_le_row v.val) 1)
  inj := by
    intro v₁ v₂ heq
    have hc := congrArg (fun x => pyrCoord x.val) heq
    rw [pyrCoord_pyrNode, pyrCoord_pyrNode] at hc
    have hr : (pyrCoord v₁.val).1 = (pyrCoord v₂.val).1 := by
      have := congrArg Prod.fst hc; omega
    have hcol : (pyrCoord v₁.val).2 = (pyrCoord v₂.val).2 := by
      have := congrArg Prod.snd hc; omega
    apply Fin.ext
    rw [← triNum_pyrCoord v₁.val, ← triNum_pyrCoord v₂.val, hr, hcol]
  map_source := by
    intro s hs
    rw [mem_pyramidPS_S] at hs ⊢
    rw [pyrCoord_pyrNode]
    dsimp only
    omega
  map_rel := by
    intro u v w hR
    rw [pyramidPS_R_iff] at hR ⊢
    rw [pyrCoord_pyrNode, pyrCoord_pyrNode, pyrCoord_pyrNode]
    dsimp only
    omega

/-- The left child `(1, 0)` of the apex does not lie in the image of `pyrEmbedRight h`. -/
theorem pyrLeftChild_not_in_embedRight (h : Nat) (x : Fin (pyramidSize h)) :
    (pyrEmbedRight h).toFun x ≠ pyrNode (h + 1) 1 0 (by omega) (by omega) := by
  intro heq
  have hc := congrArg (fun v => pyrCoord v.val) heq
  dsimp only [pyrEmbedRight] at hc
  rw [pyrCoord_pyrNode, pyrCoord_pyrNode] at hc
  have hcol := congrArg Prod.snd hc
  dsimp only at hcol
  omega

/-- Explicit recursive marking-game segment pebbling the apex of `pyramidPS h` from `∅` to
`{pyrApex h}` using at most `h + 1` pebbles. -/
def pyramidPebbleSeg : (h : Nat) → MarkingSeg (pyramidPS h) ∅ {pyrApex h}
  | 0 =>
    let hs : pyrApex 0 ∈ (pyramidPS 0).S := by
      rw [mem_pyramidPS_S, pyrApex, pyrCoord_pyrNode]
    have hEq : insert (pyrApex 0) (∅ : Finset (Fin (pyramidSize 0))) = {pyrApex 0} := rfl
    hEq ▸ MarkingSeg.single (MarkingStep.placeSource ∅ hs)
  | h + 1 =>
    let leftChild : Fin (pyramidSize (h + 1)) := pyrNode (h + 1) 1 0 (by omega) (by omega)
    let rightChild : Fin (pyramidSize (h + 1)) := pyrNode (h + 1) 1 1 (by omega) (by omega)
    let sub := pyramidPebbleSeg h
    let segL_raw := sub.map (pyrEmbedLeft h)
    have hL_end : ({pyrApex h} : Finset (Fin (pyramidSize h))).image (pyrEmbedLeft h).toFun =
        {leftChild} := by
      rw [Finset.image_singleton]
      have hlc : (pyrEmbedLeft h).toFun (pyrApex h) = leftChild := by
        apply Fin.ext
        dsimp only [pyrEmbedLeft, pyrApex, leftChild, pyrNode]
        rw [pyrCoord_triNum_add (le_refl 0)]
      rw [hlc]
    have hL_init : (∅ : Finset (Fin (pyramidSize h))).image (pyrEmbedLeft h).toFun = ∅ :=
      Finset.image_empty _
    let segL : MarkingSeg (pyramidPS (h + 1)) ∅ {leftChild} :=
      segL_raw.cast hL_init hL_end
    have hdisj : ∀ x : Fin (pyramidSize h), (pyrEmbedRight h).toFun x ∉ ({leftChild} : Finset _) := by
      intro x hx
      exact pyrLeftChild_not_in_embedRight h x (Finset.mem_singleton.mp hx)
    let segR_raw := sub.mapWithBystander (pyrEmbedRight h) {leftChild} hdisj
    have hR_init : (∅ : Finset (Fin (pyramidSize h))).image (pyrEmbedRight h).toFun ∪
        {leftChild} = {leftChild} := by simp
    have hR_end : ({pyrApex h} : Finset (Fin (pyramidSize h))).image (pyrEmbedRight h).toFun ∪
        {leftChild} = {leftChild, rightChild} := by
      rw [Finset.image_singleton]
      have hrc : (pyrEmbedRight h).toFun (pyrApex h) = rightChild := by
        apply Fin.ext
        dsimp only [pyrEmbedRight, pyrApex, rightChild, pyrNode]
        rw [pyrCoord_triNum_add (le_refl 0)]
      rw [hrc]
      ext x; simp [or_comm]
    let segR : MarkingSeg (pyramidPS (h + 1)) {leftChild} {leftChild, rightChild} :=
      segR_raw.cast hR_init hR_end
    have hR_apex : (pyramidPS (h + 1)).R leftChild rightChild (pyrApex (h + 1)) = true := by
      rw [pyramidPS_R_iff]
      dsimp only [leftChild, rightChild, pyrApex]
      rw [pyrCoord_pyrNode, pyrCoord_pyrNode, pyrCoord_pyrNode]
      exact ⟨rfl, rfl, rfl, rfl⟩
    have hSlideStep : MarkingStep (pyramidPS (h + 1)) {leftChild, rightChild}
        {pyrApex (h + 1), rightChild} := by
      have hneq : leftChild ≠ rightChild := by
        intro heq
        have hc := congrArg (fun v => pyrCoord v.val) heq
        dsimp only [leftChild, rightChild] at hc
        rw [pyrCoord_pyrNode, pyrCoord_pyrNode] at hc
        have := congrArg Prod.snd hc
        omega
      have heq : insert (pyrApex (h + 1)) (({leftChild, rightChild} : Finset _).erase leftChild) =
          {pyrApex (h + 1), rightChild} := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro (rfl | ⟨hxl, rfl | rfl⟩)
          · exact Or.inl rfl
          · exact absurd rfl hxl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr ⟨hneq.symm, Or.inr rfl⟩
      rw [← heq]
      exact MarkingStep.slideLeft {leftChild, rightChild} (by simp) (by simp) hR_apex
    have hRemStep : MarkingStep (pyramidPS (h + 1)) {pyrApex (h + 1), rightChild}
        {pyrApex (h + 1)} := by
      have hneq : pyrApex (h + 1) ≠ rightChild := by
        intro heq
        have hc := congrArg (fun v => pyrCoord v.val) heq
        dsimp only [pyrApex, rightChild] at hc
        rw [pyrCoord_pyrNode, pyrCoord_pyrNode] at hc
        have := congrArg Prod.fst hc
        omega
      have heq : ({pyrApex (h + 1), rightChild} : Finset _).erase rightChild =
          {pyrApex (h + 1)} := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hxr, rfl | rfl⟩
          · rfl
          · exact absurd rfl hxr
        · rintro rfl
          exact ⟨hneq, Or.inl rfl⟩
      rw [← heq]
      exact MarkingStep.remove {pyrApex (h + 1), rightChild} rightChild
    segL.trans (segR.trans ((MarkingSeg.single hSlideStep).trans (MarkingSeg.single hRemStep)))

/-- Peak pebble bound for `pyramidPebbleSeg h`: at most `h + 1` pebbles are ever on the board. -/
theorem pyramidPebbleSeg_pebSpace_le (h : Nat) :
    (pyramidPebbleSeg h).pebSpace ≤ h + 1 := by
  induction h with
  | zero =>
    unfold pyramidPebbleSeg
    exact MarkingSeg.single_pebSpace_le _ (by simp) (by simp)
  | succ h ih =>
    unfold pyramidPebbleSeg
    dsimp only
    apply MarkingSeg.trans_pebSpace_le
    · rw [MarkingSeg.cast_pebSpace]
      have hL := (pyramidPebbleSeg h).map_pebSpace_le (pyrEmbedLeft h)
      omega
    · apply MarkingSeg.trans_pebSpace_le
      · rw [MarkingSeg.cast_pebSpace]
        have hR := (pyramidPebbleSeg h).mapWithBystander_pebSpace_le (pyrEmbedRight h)
          {pyrNode (h + 1) 1 0 (by omega) (by omega)} (fun x hx =>
            pyrLeftChild_not_in_embedRight h x (Finset.mem_singleton.mp hx))
        simp only [Finset.card_singleton] at hR
        omega
      · apply MarkingSeg.trans_pebSpace_le
        · exact MarkingSeg.single_pebSpace_le _ (by
            calc ({_, _} : Finset _).card ≤ 2 := Finset.card_le_two
              _ ≤ h + 1 + 1 := by omega) (by
            calc ({_, _} : Finset _).card ≤ 2 := Finset.card_le_two
              _ ≤ h + 1 + 1 := by omega)
        · exact MarkingSeg.single_pebSpace_le _ (by
            calc ({_, _} : Finset _).card ≤ 2 := Finset.card_le_two
              _ ≤ h + 1 + 1 := by omega) (by
            simp only [Finset.card_singleton]; omega)

/-- **Cook (1974) Pyramid Upper Bound:** for every height `h`, there exists a valid marking
strategy pebbling the apex of `pyramidPS h` with `pebSpace ≤ h + 1`. -/
theorem pyramidPS_upper_bound (h : Nat) :
    ∃ strat : MarkingStrategy (pyramidPS h),
      PebblesTarget (pyramidPS h) strat ∧ strat.pebSpace ≤ h + 1 := by
  refine ⟨(pyramidPebbleSeg h).toStrategy, ⟨pyrApex h, ?_, (pyramidPebbleSeg h).len, le_refl _, ?_⟩, ?_⟩
  · exact (mem_pyramidPS_T (pyrApex h)).mpr rfl
  · change pyrApex h ∈ (pyramidPebbleSeg h).cfg (pyramidPebbleSeg h).len
    rw [(pyramidPebbleSeg h).final_eq]
    exact Finset.mem_singleton_self _
  · exact pyramidPebbleSeg_pebSpace_le h

/-- Every pyramid path system `pyramidPS h` is solvable. -/
theorem pyramidPS_solvable (h : Nat) : Solvable (pyramidPS h) := by
  obtain ⟨strat, hT, _⟩ := pyramidPS_upper_bound h
  exact (solvable_iff_exists_markingStrategy (pyramidPS h)).mpr ⟨strat, hT⟩

end Cook74PathSystemCore

end PNP
