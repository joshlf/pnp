/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.OrderedPrefixTableRankTheorem

/-!
# Petrov–Okhotin Optimality Barrier Theorem (Section 4 of `arXiv:2412.06283`)

Formalizes Section 4 of Semyon Petrov and Alexander Okhotin, *"A Lower Bound on the State
Complexity of Transforming Two-Way Nondeterministic Finite Automata to Unambiguous Finite
Automata"* (`https://arxiv.org/abs/2412.06283`, 2024; DLT 2025,
`https://doi.org/10.1007/978-3-032-01475-7_8`):

- Prefix and suffix tape decompositions `prefTape` / `sufTape` of `TwoWayDFA.fullTape (x ++ y)`.
- Prefix reachability `S_x = prefReachSet M x`, prefix crossing tables `T_x = prefCrossSet M x`,
  suffix acceptance `A_y = sufAcceptSet M y`, and suffix left-crossing tables
  `T'_y = sufCrossSet M y` for an arbitrary `n`-state `TwoWayNFA (Fin n) α` (Lemmas 13–18).
- Exact bipartite decomposition of `M.accepts (x ++ y)` into `tableAccepts (prefPrefixTable M hx)
  (sufSuffixTable M hy)` whenever `S_x` and `A_y` are nonempty (Lemma 19, via explicit boundary
  crossing invariance without assuming `r_i ∉ S_x` prematurely).
- Schmidt-matrix submatrix embedding and zero-row/zero-column reduction (Lemmas 20–23), yielding
  **Theorem 6 (`arbitrary_2nfa_schmidt_rank_le`)**: for every finite-state `TwoWayNFA Q α`, every
  prefix/suffix family `(X, Y)` induces a Schmidt matrix of `ℚ`-rank at most
  `po24Bound (Fintype.card Q)`.
-/

open scoped Matrix BigOperators

namespace PNP.PetrovOkhotinOptimalityBarrierTheorem

open PNP.PetrovOkhotin2NFAtoUFACore
open PNP.OrderedPrefixTableRankTheorem
open PNP.RS59FiniteAutomataCore
open PNP.RS59TwoWayCrossingTableCore

/-! ## Section 1: Prefix/Suffix Tape Slices and Boundary Crossing Tables (Lemmas 13–18) -/

section TapeSlices

/-- Prefix tape slice `⊢ x` of length `x.length + 1` (cells `0..x.length`). -/
def prefTape {α : Type} (x : List α) : List (TapeSym α) :=
  TwoWayDFA.prefixTape x

/-- Suffix tape slice `y ⊣` of length `y.length + 1` (cells `0..y.length`). -/
def sufTape {α : Type} (y : List α) : List (TapeSym α) :=
  y.map TapeSym.sym ++ [TapeSym.rightEnd]

/-- Length of `prefTape x` is `x.length + 1`. -/
@[simp] theorem prefTape_length {α : Type} (x : List α) :
    (prefTape x).length = x.length + 1 := by
  simp [prefTape]

/-- Length of `sufTape y` is `y.length + 1`. -/
@[simp] theorem sufTape_length {α : Type} (y : List α) :
    (sufTape y).length = y.length + 1 := by
  simp [sufTape]

/-- `TwoWayDFA.fullTape (x ++ y)` equals `prefTape x ++ sufTape y`. -/
theorem fullTape_append_eq {α : Type} (x y : List α) :
    TwoWayDFA.fullTape (x ++ y) = prefTape x ++ sufTape y := by
  simp [TwoWayDFA.fullTape, TwoWayDFA.prefixTape, prefTape, sufTape, List.append_assoc]

private theorem fullTape_getElem_pref {α : Type} (x y : List α) {pos : ℕ}
    (hpos : pos < (prefTape x).length) :
    (TwoWayDFA.fullTape (x ++ y))[pos]'(by
      rw [fullTape_append_eq, List.length_append]
      omega) = (prefTape x)[pos]'hpos := by
  have h1 : (TwoWayDFA.fullTape (x ++ y))[pos]'(by
      rw [fullTape_append_eq, List.length_append]; omega) =
      (prefTape x ++ sufTape y)[pos]'(by rw [List.length_append]; omega) := by
    simp [fullTape_append_eq]
  rw [h1, List.getElem_append_left hpos]

private theorem fullTape_getElem_suf {α : Type} (x y : List α) {pos : ℕ}
    (hpos : pos < (sufTape y).length) :
    (TwoWayDFA.fullTape (x ++ y))[x.length + 1 + pos]'(by
      rw [fullTape_append_eq, List.length_append, prefTape_length]
      omega) = (sufTape y)[pos]'hpos := by
  have h1 : (TwoWayDFA.fullTape (x ++ y))[x.length + 1 + pos]'(by
      rw [fullTape_append_eq, List.length_append, prefTape_length]; omega) =
      (prefTape x ++ sufTape y)[(prefTape x).length + pos]'(by
        rw [List.length_append, prefTape_length]; omega) := by
    simp [fullTape_append_eq]
  rw [h1, List.getElem_append_right (Nat.le_add_right _ _)]
  simp

private theorem tapeReach_pref_lift {Q α : Type} (M : TwoWayNFA Q α) (x y : List α)
    {t : ℕ} {q₁ q₂ : Q} {p₁ p₂ : ℕ}
    (h : M.TapeReach (prefTape x) t q₁ p₁ q₂ p₂) :
    M.TapeReach (TwoWayDFA.fullTape (x ++ y)) t q₁ p₁ q₂ p₂ := by
  have hlen : (prefTape x).length ≤ (TwoWayDFA.fullTape (x ++ y)).length := by
    rw [fullTape_append_eq, List.length_append]
    omega
  induction h with
  | zero hp => exact TwoWayNFA.TapeReach.zero (lt_of_lt_of_le hp hlen)
  | @step _ q a q₂ pos pos₁ p₂ hst _ ih =>
      obtain ⟨hpos, hpos1, hdir⟩ := hst
      refine TwoWayNFA.TapeReach.step ⟨lt_of_lt_of_le hpos hlen,
        lt_of_lt_of_le hpos1 hlen, ?_⟩ ih
      rcases hdir with ⟨hs, rfl⟩ | ⟨hs, hpos0, rfl⟩
      · left
        rw [fullTape_getElem_pref x y hpos]
        exact ⟨hs, rfl⟩
      · right
        rw [fullTape_getElem_pref x y hpos]
        exact ⟨hs, hpos0, rfl⟩

private theorem tapeReach_suf_lift {Q α : Type} (M : TwoWayNFA Q α) (x y : List α)
    {t : ℕ} {q₁ q₂ : Q} {p₁ p₂ : ℕ}
    (h : M.TapeReach (sufTape y) t q₁ p₁ q₂ p₂) :
    M.TapeReach (TwoWayDFA.fullTape (x ++ y)) t q₁ (x.length + 1 + p₁) q₂ (x.length + 1 + p₂) := by
  have hlen : ∀ p, p < (sufTape y).length →
      x.length + 1 + p < (TwoWayDFA.fullTape (x ++ y)).length := by
    intro p hp
    rw [fullTape_append_eq, List.length_append, prefTape_length]
    omega
  induction h with
  | zero hp => exact TwoWayNFA.TapeReach.zero (hlen _ hp)
  | @step _ q a q₂ pos pos₁ p₂ hst _ ih =>
      obtain ⟨hpos, hpos1, hdir⟩ := hst
      refine TwoWayNFA.TapeReach.step ⟨hlen pos hpos, hlen pos₁ hpos1, ?_⟩ ih
      rcases hdir with ⟨hs, rfl⟩ | ⟨hs, hpos0, rfl⟩
      · left
        rw [fullTape_getElem_suf x y hpos]
        exact ⟨hs, by omega⟩
      · right
        rw [fullTape_getElem_suf x y hpos]
        exact ⟨hs, by omega, by omega⟩

/-- Right-boundary exit transition of `M` at cell `x.length` of `prefTape x`:
`M.step p (prefTape x)[x.length] q .R = true`. -/
def PrefExitRight {Q α : Type} (M : TwoWayNFA Q α) (x : List α) (p q : Q) : Prop :=
  M.step p ((prefTape x)[x.length]'(by simp)) q .R = true

/-- Left-boundary exit transition of `M` at cell `0` of `sufTape y`:
`M.step p (sufTape y)[0] q .L = true`. -/
def SufExitLeft {Q α : Type} (M : TwoWayNFA Q α) (y : List α) (p q : Q) : Prop :=
  M.step p ((sufTape y)[0]'(by simp)) q .L = true

private theorem prefExitRight_stepConfig {Q α : Type} (M : TwoWayNFA Q α) (x y : List α)
    {p q : Q} (hex : PrefExitRight M x p q) :
    M.stepConfig (TwoWayDFA.fullTape (x ++ y)) p x.length q (x.length + 1) := by
  have hpx : x.length < (prefTape x).length := by simp
  have h1 : x.length < (TwoWayDFA.fullTape (x ++ y)).length := by
    rw [fullTape_append_eq, List.length_append, prefTape_length]; omega
  have h2 : x.length + 1 < (TwoWayDFA.fullTape (x ++ y)).length := by
    rw [fullTape_append_eq, List.length_append, prefTape_length, sufTape_length]; omega
  refine ⟨h1, h2, Or.inl ⟨?_, rfl⟩⟩
  rw [fullTape_getElem_pref x y hpx]
  exact hex

private theorem sufExitLeft_stepConfig {Q α : Type} (M : TwoWayNFA Q α) (x y : List α)
    {p q : Q} (hex : SufExitLeft M y p q) :
    M.stepConfig (TwoWayDFA.fullTape (x ++ y)) p (x.length + 1) q x.length := by
  have hpy : 0 < (sufTape y).length := by simp
  have h1 : x.length + 1 < (TwoWayDFA.fullTape (x ++ y)).length := by
    rw [fullTape_append_eq, List.length_append, prefTape_length, sufTape_length]; omega
  have h2 : x.length < (TwoWayDFA.fullTape (x ++ y)).length := by
    rw [fullTape_append_eq, List.length_append, prefTape_length]; omega
  refine ⟨h1, h2, Or.inr ⟨?_, by omega, by omega⟩⟩
  have heq := fullTape_getElem_suf x y hpy
  simp only [Nat.add_zero] at heq
  rw [heq]
  exact hex

/-- **Lemmas 13–14:** Set `S_x ⊆ [n]` of states entering `sufTape y` across the `x | y` boundary
after starting in an initial state at cell `0`. -/
noncomputable def prefReachSet {n : ℕ} {α : Type} (M : TwoWayNFA (Fin n) α) (x : List α) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun q =>
    ∃ t q₀ p, M.start q₀ = true ∧ M.TapeReach (prefTape x) t q₀ 0 p x.length ∧
      PrefExitRight M x p q)

/-- Membership characterization for `prefReachSet M x`. -/
theorem mem_prefReachSet {n : ℕ} {α : Type} (M : TwoWayNFA (Fin n) α) (x : List α) (q : Fin n) :
    q ∈ prefReachSet M x ↔
      ∃ t q₀ p, M.start q₀ = true ∧ M.TapeReach (prefTape x) t q₀ 0 p x.length ∧
        PrefExitRight M x p q := by
  classical
  simp [prefReachSet]

/-- **Lemma 15:** Prefix crossing set `T_x(u) ⊆ [n]`: states exiting `prefTape x` rightward into
`sufTape y` when re-entered from the right at `(u, x.length)`. -/
noncomputable def prefCrossSet {n : ℕ} {α : Type} (M : TwoWayNFA (Fin n) α) (x : List α) (u : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun q =>
    ∃ t p, M.TapeReach (prefTape x) t u x.length p x.length ∧ PrefExitRight M x p q)

/-- Membership characterization for `prefCrossSet M x u`. -/
theorem mem_prefCrossSet {n : ℕ} {α : Type} (M : TwoWayNFA (Fin n) α) (x : List α)
    (u q : Fin n) :
    q ∈ prefCrossSet M x u ↔
      ∃ t p, M.TapeReach (prefTape x) t u x.length p x.length ∧ PrefExitRight M x p q := by
  classical
  simp [prefCrossSet]

/-- **Lemma 16 (`T_x(p_0) ⊆ S_x`):** Any witness `(t, q₀, p₀)` reaching `x.length` inside
`prefTape x` satisfies `prefCrossSet M x p₀ ⊆ prefReachSet M x`. -/
theorem prefCrossSet_subset_prefReachSet {n : ℕ} {α : Type} (M : TwoWayNFA (Fin n) α)
    (x : List α) {t : ℕ} {q₀ p₀ : Fin n} (hq0 : M.start q₀ = true)
    (hr : M.TapeReach (prefTape x) t q₀ 0 p₀ x.length) :
    prefCrossSet M x p₀ ⊆ prefReachSet M x := by
  intro q hq
  rw [mem_prefCrossSet] at hq
  rw [mem_prefReachSet]
  obtain ⟨t', p', hr', hex'⟩ := hq
  exact ⟨t + t', q₀, p', hq0, hr.trans hr', hex'⟩

/-- If `prefReachSet M x` is nonempty, there exists `s₀ : Fin n` with
`prefCrossSet M x s₀ ⊆ prefReachSet M x`. -/
theorem exists_prefCrossSet_subset {n : ℕ} {α : Type} (M : TwoWayNFA (Fin n) α) (x : List α)
    (hne : (prefReachSet M x).Nonempty) :
    ∃ s₀ : Fin n, prefCrossSet M x s₀ ⊆ prefReachSet M x := by
  obtain ⟨q, hq⟩ := hne
  rw [mem_prefReachSet] at hq
  obtain ⟨t, q₀, p₀, hq0, hr, _⟩ := hq
  exact ⟨p₀, prefCrossSet_subset_prefReachSet M x hq0 hr⟩

/-- Prefix table `f_x : PrefixTable n` defined when `S_x = prefReachSet M x` is nonempty,
setting `f_x u = S_x ∪ T_x u` so that `f_x (f_x.startState) = S_x`. -/
noncomputable def prefPrefixTable {n : ℕ} {α : Type} (M : TwoWayNFA (Fin n) α) (x : List α)
    (hne : (prefReachSet M x).Nonempty) : PrefixTable n where
  toFun := fun u => prefReachSet M x ∪ prefCrossSet M x u
  nonempty' := fun u => hne.mono Finset.subset_union_left
  has_start' := by
    obtain ⟨s₀, hs₀⟩ := exists_prefCrossSet_subset M x hne
    refine ⟨s₀, fun j => ?_⟩
    rw [Finset.union_eq_left.mpr hs₀]
    exact Finset.subset_union_left

/-- Starting-state row of `prefPrefixTable M x hne` equals `prefReachSet M x`. -/
theorem prefPrefixTable_start_eq {n : ℕ} {α : Type} (M : TwoWayNFA (Fin n) α) (x : List α)
    (hne : (prefReachSet M x).Nonempty) :
    (prefPrefixTable M x hne) (prefPrefixTable M x hne).startState = prefReachSet M x := by
  obtain ⟨s₀, hs₀⟩ := exists_prefCrossSet_subset M x hne
  have his : (prefPrefixTable M x hne).IsStart s₀ := fun j => by
    change prefReachSet M x ∪ prefCrossSet M x s₀ ⊆ prefReachSet M x ∪ prefCrossSet M x j
    rw [Finset.union_eq_left.mpr hs₀]
    exact Finset.subset_union_left
  have heq := (prefPrefixTable M x hne).eq_startState_of_isStart his
  change prefReachSet M x ∪ prefCrossSet M x s₀ = _ at heq
  rw [Finset.union_eq_left.mpr hs₀] at heq
  exact heq.symm

/-- **Lemma 17:** Suffix acceptance set `A_y ⊆ [n]` of states entering `sufTape y` at `0` that
reach an accepting state at cell `y.length` (`⊣`) without exiting left into `x`. -/
noncomputable def sufAcceptSet {n : ℕ} {α : Type} (M : TwoWayNFA (Fin n) α) (y : List α) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v =>
    ∃ t qf, M.TapeReach (sufTape y) t v 0 qf y.length ∧ M.accept qf = true)

/-- Membership characterization for `sufAcceptSet M y`. -/
theorem mem_sufAcceptSet {n : ℕ} {α : Type} (M : TwoWayNFA (Fin n) α) (y : List α) (v : Fin n) :
    v ∈ sufAcceptSet M y ↔
      ∃ t qf, M.TapeReach (sufTape y) t v 0 qf y.length ∧ M.accept qf = true := by
  classical
  simp [sufAcceptSet]

/-- **Lemma 18:** Suffix left-crossing set `T'_y(v) ⊆ [n]` of states returned leftward across the
`x | y` boundary into `x.length` from `(v, 0)` on `sufTape y`. -/
noncomputable def sufCrossSet {n : ℕ} {α : Type} (M : TwoWayNFA (Fin n) α) (y : List α) (v : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun u =>
    ∃ t q', M.TapeReach (sufTape y) t v 0 q' 0 ∧ SufExitLeft M y q' u)

/-- Membership characterization for `sufCrossSet M y v`. -/
theorem mem_sufCrossSet {n : ℕ} {α : Type} (M : TwoWayNFA (Fin n) α) (y : List α)
    (v u : Fin n) :
    u ∈ sufCrossSet M y v ↔
      ∃ t q', M.TapeReach (sufTape y) t v 0 q' 0 ∧ SufExitLeft M y q' u := by
  classical
  simp [sufCrossSet]

/-- Suffix table `g_y : SuffixTable n` defined when `A_y = sufAcceptSet M y` is nonempty. -/
noncomputable def sufSuffixTable {n : ℕ} {α : Type} (M : TwoWayNFA (Fin n) α) (y : List α)
    (hne : (sufAcceptSet M y).Nonempty) : SuffixTable n where
  toFun := fun v => if v ∈ sufAcceptSet M y then none else some (sufCrossSet M y v)
  has_accept' := by
    obtain ⟨v, hv⟩ := hne
    refine ⟨v, ?_⟩
    simp [hv]

/-- Acceptance set of `sufSuffixTable M y hne` equals `sufAcceptSet M y`. -/
theorem acceptSet_sufSuffixTable {n : ℕ} {α : Type} (M : TwoWayNFA (Fin n) α) (y : List α)
    (hne : (sufAcceptSet M y).Nonempty) :
    (sufSuffixTable M y hne).acceptSet = sufAcceptSet M y := by
  ext v
  rw [SuffixTable.mem_acceptSet_iff]
  unfold sufSuffixTable
  simp only
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun h' => (by cases h'), fun h' => absurd h' h⟩

end TapeSlices

/-! ## Section 2: Bipartite Path Decomposition of Arbitrary `TwoWayNFA` (Lemma 19) -/

section Decomposition

private theorem reach_pref_first_exit {Q α : Type} (M : TwoWayNFA Q α) (x y : List α)
    {t : ℕ} {q qf : Q} {p : ℕ}
    (hr : M.TapeReach (TwoWayDFA.fullTape (x ++ y)) t q p qf (x.length + 1 + y.length))
    (hp : p ≤ x.length) :
    ∃ t₁ t₂ p_exit v, t₁ + 1 + t₂ = t ∧
      M.TapeReach (prefTape x) t₁ q p p_exit x.length ∧
      PrefExitRight M x p_exit v ∧
      M.TapeReach (TwoWayDFA.fullTape (x ++ y)) t₂ v (x.length + 1) qf
        (x.length + 1 + y.length) := by
  induction t using Nat.strong_induction_on generalizing q p with
  | h t ih =>
      cases hr with
      | zero => omega
      | @step t' _ a _ _ pos₁ _ hst hrest =>
          obtain ⟨hpos, hpos1, hdir⟩ := hst
          have hpx : p < (prefTape x).length := by rw [prefTape_length]; omega
          rcases hdir with ⟨hs, rfl⟩ | ⟨hs, hpos0, rfl⟩
          · rw [fullTape_getElem_pref x y hpx] at hs
            by_cases hcross : p = x.length
            · subst hcross
              exact ⟨0, t', q, a, by omega, TwoWayNFA.TapeReach.zero hpx, hs, hrest⟩
            · have hpos1_le : p + 1 ≤ x.length := by omega
              obtain ⟨t₁, t₂, p_exit, v, hsum, hr₁, hex, hr₂⟩ := ih t' (Nat.lt_succ_self t')
                hrest hpos1_le
              have hstep_pref : M.stepConfig (prefTape x) q p a (p + 1) :=
                ⟨hpx, by rw [prefTape_length]; omega, Or.inl ⟨hs, rfl⟩⟩
              exact ⟨t₁ + 1, t₂, p_exit, v, by omega,
                TwoWayNFA.TapeReach.step hstep_pref hr₁, hex, hr₂⟩
          · rw [fullTape_getElem_pref x y hpx] at hs
            have hpos1_le : p - 1 ≤ x.length := by omega
            obtain ⟨t₁, t₂, p_exit, v, hsum, hr₁, hex, hr₂⟩ := ih t' (Nat.lt_succ_self t')
              hrest hpos1_le
            have hstep_pref : M.stepConfig (prefTape x) q p a (p - 1) :=
              ⟨hpx, by rw [prefTape_length]; omega, Or.inr ⟨hs, hpos0, rfl⟩⟩
            exact ⟨t₁ + 1, t₂, p_exit, v, by omega,
              TwoWayNFA.TapeReach.step hstep_pref hr₁, hex, hr₂⟩

private theorem reach_suf_accept_or_exit {Q α : Type} (M : TwoWayNFA Q α) (x y : List α)
    {t : ℕ} {v qf : Q}
    (hr : M.TapeReach (TwoWayDFA.fullTape (x ++ y)) t v (x.length + 1) qf
      (x.length + 1 + y.length)) :
    (M.TapeReach (sufTape y) t v 0 qf y.length) ∨
      ∃ t₁ t₂ q_exit u, t₁ + 1 + t₂ = t ∧
        M.TapeReach (sufTape y) t₁ v 0 q_exit 0 ∧
        SufExitLeft M y q_exit u ∧
        M.TapeReach (TwoWayDFA.fullTape (x ++ y)) t₂ u x.length qf
          (x.length + 1 + y.length) := by
  suffices ∀ (t : ℕ) (p : ℕ) (hp_ge : x.length + 1 ≤ p)
      (hp_le : p ≤ x.length + 1 + y.length) (q : Q)
      (hr : M.TapeReach (TwoWayDFA.fullTape (x ++ y)) t q p qf (x.length + 1 + y.length)),
      (M.TapeReach (sufTape y) t q (p - (x.length + 1)) qf y.length) ∨
        ∃ t₁ t₂ q_exit u, t₁ + 1 + t₂ = t ∧
          M.TapeReach (sufTape y) t₁ q (p - (x.length + 1)) q_exit 0 ∧
          SufExitLeft M y q_exit u ∧
          M.TapeReach (TwoWayDFA.fullTape (x ++ y)) t₂ u x.length qf
            (x.length + 1 + y.length) by
    simpa using this t (x.length + 1) (le_refl _) (by omega) v hr
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
      intro pos hp_ge hp_le q hr'
      cases hr' with
      | zero _ =>
          left
          have heq : x.length + 1 + y.length - (x.length + 1) = y.length := by omega
          rw [heq]
          exact TwoWayNFA.TapeReach.zero (by simp)
      | @step t' q a q₂ pos pos₁ p₂ hst hrest =>
          obtain ⟨hpos, hpos1, hdir⟩ := hst
          let sp := pos - (x.length + 1)
          have hsp_lt : sp < (sufTape y).length := by rw [sufTape_length]; omega
          have hpos_eq : x.length + 1 + sp = pos := by omega
          rcases hdir with ⟨hs, rfl⟩ | ⟨hs, hpos0, rfl⟩
          · have hget := fullTape_getElem_suf x y hsp_lt
            simp only [hpos_eq] at hget
            rw [hget] at hs
            have hpos1_le : pos + 1 ≤ x.length + 1 + y.length := by
              have hlen := TwoWayDFA.fullTape_length (x ++ y)
              simp only [List.length_append] at hlen
              omega
            have hstep_suf : M.stepConfig (sufTape y) q sp a (sp + 1) :=
              ⟨hsp_lt, by rw [sufTape_length]; omega, Or.inl ⟨hs, rfl⟩⟩
            have hsp1 : pos + 1 - (x.length + 1) = sp + 1 := by omega
            rcases ih t' (Nat.lt_succ_self t') (pos + 1) (by omega) hpos1_le a hrest with
              hstay | ⟨t₁, t₂, q_exit, u, hsum, hr₁, hex, hr₂⟩
            · left
              rw [hsp1] at hstay
              exact TwoWayNFA.TapeReach.step hstep_suf hstay
            · right
              rw [hsp1] at hr₁
              exact ⟨t₁ + 1, t₂, q_exit, u, by omega,
                TwoWayNFA.TapeReach.step hstep_suf hr₁, hex, hr₂⟩
          · have hget := fullTape_getElem_suf x y hsp_lt
            simp only [hpos_eq] at hget
            rw [hget] at hs
            by_cases hcross : pos = x.length + 1
            · right
              have hsp0 : sp = 0 := by omega
              have hget0 : (sufTape y)[0]'(by simp) = (sufTape y)[sp]'hsp_lt := by
                congr 1; exact hsp0.symm
              rw [← hget0] at hs
              have hrest' : M.TapeReach (TwoWayDFA.fullTape (x ++ y)) t' a x.length qf
                  (x.length + 1 + y.length) := by
                have hsub : pos - 1 = x.length := by omega
                rwa [hsub] at hrest
              have hz : M.TapeReach (sufTape y) 0 q 0 q 0 :=
                TwoWayNFA.TapeReach.zero (by rw [sufTape_length]; omega)
              exact ⟨0, t', q, a, by omega, hsp0.symm ▸ hz, hs, hrest'⟩
            · have hsp_pos : 0 < sp := by omega
              have hstep_suf : M.stepConfig (sufTape y) q sp a (sp - 1) :=
                ⟨hsp_lt, by rw [sufTape_length]; omega, Or.inr ⟨hs, hsp_pos, rfl⟩⟩
              have hsp1 : pos - 1 - (x.length + 1) = sp - 1 := by omega
              rcases ih t' (Nat.lt_succ_self t') (pos - 1) (by omega) (by omega) a hrest with
                hstay | ⟨t₁, t₂, q_exit, u, hsum, hr₁, hex, hr₂⟩
              · left
                rw [hsp1] at hstay
                exact TwoWayNFA.TapeReach.step hstep_suf hstay
              · right
                rw [hsp1] at hr₁
                exact ⟨t₁ + 1, t₂, q_exit, u, by omega,
                  TwoWayNFA.TapeReach.step hstep_suf hr₁, hex, hr₂⟩

private theorem reach_of_accept_from_R {n : ℕ} {α : Type} (M : TwoWayNFA (Fin n) α)
    (x y : List α) {v : Fin n} (hv : v ∈ prefReachSet M x)
    {t : ℕ} {qf : Fin n}
    (hr : M.TapeReach (TwoWayDFA.fullTape (x ++ y)) t v (x.length + 1) qf
      (x.length + 1 + y.length))
    (hacc : M.accept qf = true) :
    M.accepts (x ++ y) := by
  rw [mem_prefReachSet] at hv
  obtain ⟨t₀, q₀, p₀, hq0, hr₀, hex₀⟩ := hv
  have h0 := tapeReach_pref_lift M x y hr₀
  have h1 := TwoWayNFA.TapeReach.step (prefExitRight_stepConfig M x y hex₀) hr
  have hlen : (x ++ y).length + 1 = x.length + 1 + y.length := by
    simp [List.length_append]; omega
  exact ⟨t₀ + (t + 1), q₀, qf, hq0, hlen ▸ h0.trans h1, hacc⟩

/-- **Lemma 19 (`decomposition_lemma`):** When `prefReachSet M x` and `sufAcceptSet M y` are
both nonempty, `M.accepts (x ++ y) ↔ tableAccepts (prefPrefixTable M x hx) (sufSuffixTable M y hy)`. -/
theorem twoWayNFA_accepts_iff_tableAccepts {n : ℕ} {α : Type} (M : TwoWayNFA (Fin n) α)
    {x y : List α} (hx : (prefReachSet M x).Nonempty) (hy : (sufAcceptSet M y).Nonempty) :
    M.accepts (x ++ y) ↔
      tableAccepts (prefPrefixTable M x hx) (sufSuffixTable M y hy) := by
  let fx := prefPrefixTable M x hx
  let gy := sufSuffixTable M y hy
  constructor
  · rintro ⟨t, q₀, qf, hq0, hr, hacc⟩
    have hlen : (x ++ y).length + 1 = x.length + 1 + y.length := by
      simp [List.length_append]; omega
    rw [hlen] at hr
    obtain ⟨t₁, t₂, p_exit, v₁, _, hr₁, hex₁, hr₂⟩ :=
      reach_pref_first_exit M x y hr (Nat.zero_le _)
    have hv1_S : v₁ ∈ prefReachSet M x := by
      rw [mem_prefReachSet]
      exact ⟨t₁, q₀, p_exit, hq0, hr₁, hex₁⟩
    have hv1_fx : v₁ ∈ fx fx.startState := by
      rw [prefPrefixTable_start_eq M x hx]
      exact hv1_S
    suffices ∀ (t : ℕ) (u_cur v : Fin n),
        v ∈ fx u_cur →
        M.TapeReach (TwoWayDFA.fullTape (x ++ y)) t v (x.length + 1) qf
          (x.length + 1 + y.length) →
        ∃ k u' v', (tableGraph fx gy).ReachLSteps k u_cur u' ∧
          v' ∈ fx u' ∧ v' ∈ gy.acceptSet by
      obtain ⟨k, u', v', hreach, hvu, hvacc⟩ := this t₂ fx.startState v₁ hv1_fx hr₂
      exact ⟨k, u', v', hreach, hvu, hvacc⟩
    intro ts
    induction ts using Nat.strong_induction_on with
    | h ts ih =>
        intro u_cur v hvu hr_v
        rcases reach_suf_accept_or_exit M x y hr_v with hstay | ⟨ts₁, ts₂, q_exit, u₁, hsum1, hsr₁, hex₁, hr_u⟩
        · refine ⟨0, u_cur, v, BipGraph.ReachLSteps.zero u_cur, hvu, ?_⟩
          rw [acceptSet_sufSuffixTable, mem_sufAcceptSet]
          exact ⟨ts, qf, hstay, hacc⟩
        · by_cases hv_acc : v ∈ gy.acceptSet
          · exact ⟨0, u_cur, v, BipGraph.ReachLSteps.zero u_cur, hvu, hv_acc⟩
          · have hu1_rl : u₁ ∈ (tableGraph fx gy).rl v := by
              change u₁ ∈ gy.targets v
              have hvna : v ∉ sufAcceptSet M y := by
                rwa [acceptSet_sufSuffixTable] at hv_acc
              have htar : gy.targets v = sufCrossSet M y v := by
                unfold gy SuffixTable.targets sufSuffixTable
                simp [hvna]
              rw [htar, mem_sufCrossSet]
              exact ⟨ts₁, q_exit, hsr₁, hex₁⟩
            obtain ⟨tp₁, tp₂, p_ex, v₂, hsum2, hpr₁, hex₂, hr_v2⟩ :=
              reach_pref_first_exit M x y hr_u (le_refl x.length)
            have hv2_fx : v₂ ∈ fx u₁ := by
              change v₂ ∈ prefReachSet M x ∪ prefCrossSet M x u₁
              apply Finset.mem_union_right
              rw [mem_prefCrossSet]
              exact ⟨tp₁, p_ex, hpr₁, hex₂⟩
            have hlt : tp₂ < ts := by omega
            obtain ⟨k', u', v', hreach', hvu', hvacc'⟩ := ih tp₂ hlt u₁ v₂ hv2_fx hr_v2
            exact ⟨k' + 1, u', v', BipGraph.ReachLSteps.step hvu hu1_rl hreach', hvu', hvacc'⟩
  · rintro ⟨k, u_end, v_end, hreach, hv_end, hv_acc⟩
    have hv_acc' : v_end ∈ sufAcceptSet M y := by
      rwa [acceptSet_sufSuffixTable] at hv_acc
    have hsuf_R : ∀ v : Fin n, v ∈ sufAcceptSet M y →
        ∃ t qf, M.TapeReach (TwoWayDFA.fullTape (x ++ y)) t v (x.length + 1) qf
          (x.length + 1 + y.length) ∧ M.accept qf = true := by
      intro v hv
      rw [mem_sufAcceptSet] at hv
      obtain ⟨t, qf, hr, ha⟩ := hv
      exact ⟨t, qf, by simpa using tapeReach_suf_lift M x y hr, ha⟩
    suffices ∀ {k : ℕ} {a b : Fin n},
        (tableGraph fx gy).ReachLSteps k a b →
        ∀ v, v ∈ fx b → v ∈ sufAcceptSet M y →
        (∃ v₀ ∈ fx a, ∃ t qf,
          M.TapeReach (TwoWayDFA.fullTape (x ++ y)) t v₀ (x.length + 1) qf
            (x.length + 1 + y.length) ∧ M.accept qf = true) ∨
        M.accepts (x ++ y) by
      rcases this hreach v_end hv_end hv_acc' with ⟨v₀, hv0_fx, t, qf, hR, ha⟩ | hacc
      · have hv0_S : v₀ ∈ prefReachSet M x := by
          have hs_eq : fx fx.startState = prefReachSet M x := prefPrefixTable_start_eq M x hx
          rwa [hs_eq] at hv0_fx
        exact reach_of_accept_from_R M x y hv0_S hR ha
      · exact hacc
    intro k a b hr
    induction hr with
    | zero a₀ =>
        intro v hvb hva
        obtain ⟨t, qf, hR, ha⟩ := hsuf_R v hva
        exact Or.inl ⟨v, hvb, t, qf, hR, ha⟩
    | @step k' a₁ u₁ b₁ v₁ hvb hbu hrest ih =>
        intro v_end hv_end hv_acc
        rcases ih v_end hv_end hv_acc with ⟨v₂, hv2_fx, t₂, qf, hR2, ha2⟩ | hacc
        · change v₂ ∈ prefReachSet M x ∪ prefCrossSet M x u₁ at hv2_fx
          rcases Finset.mem_union.mp hv2_fx with hv2_S | hv2_T
          · exact Or.inr (reach_of_accept_from_R M x y hv2_S hR2 ha2)
          · by_cases hv1_acc : v₁ ∈ sufAcceptSet M y
            · obtain ⟨t₁, qf₁, hR1, ha1⟩ := hsuf_R v₁ hv1_acc
              exact Or.inl ⟨v₁, hvb, t₁, qf₁, hR1, ha1⟩
            · have hu1_T' : u₁ ∈ sufCrossSet M y v₁ := by
                change u₁ ∈ gy.targets v₁ at hbu
                have htar : gy.targets v₁ = sufCrossSet M y v₁ := by
                  unfold gy SuffixTable.targets sufSuffixTable
                  simp [hv1_acc]
                rwa [htar] at hbu
              rw [mem_sufCrossSet] at hu1_T'
              rw [mem_prefCrossSet] at hv2_T
              obtain ⟨ts, q_ex, hsr, hexL⟩ := hu1_T'
              obtain ⟨tp, p_ex, hpr, hexR⟩ := hv2_T
              have hSuf : M.TapeReach (TwoWayDFA.fullTape (x ++ y)) ts v₁ (x.length + 1)
                  q_ex (x.length + 1) := by
                simpa using tapeReach_suf_lift M x y hsr
              have hLStep := sufExitLeft_stepConfig M x y hexL
              have hPref := tapeReach_pref_lift M x y hpr
              have hRStep := prefExitRight_stepConfig M x y hexR
              exact Or.inl ⟨v₁, hvb, ts + (tp + (t₂ + 1) + 1), qf,
                hSuf.trans (TwoWayNFA.TapeReach.step hLStep
                  (hPref.trans (TwoWayNFA.TapeReach.step hRStep hR2))), ha2⟩
        · exact Or.inr hacc

end Decomposition

/-! ## Section 3: Optimality Barrier Theorem (Lemmas 20–23, Theorem 6) -/

section OptimalityBarrier

private theorem not_accepts_of_prefReachSet_empty {n : ℕ} {α : Type} (M : TwoWayNFA (Fin n) α)
    {x : List α} (hemp : ¬ (prefReachSet M x).Nonempty) (y : List α) :
    ¬ M.accepts (x ++ y) := by
  rintro ⟨t, q₀, qf, hq0, hr, _⟩
  have hlen : (x ++ y).length + 1 = x.length + 1 + y.length := by
    simp [List.length_append]; omega
  rw [hlen] at hr
  obtain ⟨t₁, _, p_ex, v, _, hr₁, hex, _⟩ := reach_pref_first_exit M x y hr (Nat.zero_le _)
  apply hemp
  exact ⟨v, (mem_prefReachSet M x v).mpr ⟨t₁, q₀, p_ex, hq0, hr₁, hex⟩⟩

private theorem not_accepts_of_sufAcceptSet_empty {n : ℕ} {α : Type} (M : TwoWayNFA (Fin n) α)
    {y : List α} (hemp : ¬ (sufAcceptSet M y).Nonempty) (x : List α) :
    ¬ M.accepts (x ++ y) := by
  rintro ⟨t, q₀, qf, _, hr, hacc⟩
  have hlen : (x ++ y).length + 1 = x.length + 1 + y.length := by
    simp [List.length_append]; omega
  rw [hlen] at hr
  suffices ∀ (t : ℕ) (q : Fin n) (p : ℕ), p ≤ x.length →
      M.TapeReach (TwoWayDFA.fullTape (x ++ y)) t q p qf (x.length + 1 + y.length) → False from
    this t q₀ 0 (Nat.zero_le _) hr
  intro t₀
  induction t₀ using Nat.strong_induction_on with
  | h t₀ ih =>
      intro q p hp hrp
      obtain ⟨t₁, t₂, p_ex, v, hsum1, _, _, hr_v⟩ := reach_pref_first_exit M x y hrp hp
      rcases reach_suf_accept_or_exit M x y hr_v with hstay | ⟨ts₁, ts₂, _, u, hsum2, _, _, hr_u⟩
      · exact hemp ⟨v, (mem_sufAcceptSet M y v).mpr ⟨t₂, qf, hstay, hacc⟩⟩
      · exact ih ts₂ (by omega) u x.length (le_refl _) hr_u

/-- Schmidt rank bound for `Fin n`-state 2NFAs: for every `X : ι → List α` and finite
`Y : κ → List α`, `(schmidtMatrix M.accepts X Y).rank ≤ po24Bound n`. -/
theorem fin_2nfa_schmidt_rank_le {n : ℕ} {α ι κ : Type} [Fintype κ]
    (M : TwoWayNFA (Fin n) α) (X : ι → List α) (Y : κ → List α) :
    (schmidtMatrix M.accepts X Y).rank ≤ po24Bound n := by
  classical
  let rowIdx := { i : ι // (prefReachSet M (X i)).Nonempty }
  let colIdx := { j : κ // (sufAcceptSet M (Y j)).Nonempty }
  let A : Matrix ι κ ℚ := schmidtMatrix M.accepts X Y
  let B₂ : Matrix rowIdx colIdx ℚ := A.submatrix Subtype.val Subtype.val
  let L_row : (rowIdx → ℚ) →ₗ[ℚ] (ι → ℚ) :=
    { toFun := fun w i => if hi : (prefReachSet M (X i)).Nonempty then w ⟨i, hi⟩ else 0
      map_add' := fun w₁ w₂ => by
        funext i; by_cases hi : (prefReachSet M (X i)).Nonempty <;> simp [hi]
      map_smul' := fun c w => by
        funext i; by_cases hi : (prefReachSet M (X i)).Nonempty <;> simp [hi] }
  let res : (κ → ℚ) →ₗ[ℚ] (colIdx → ℚ) :=
    { toFun := fun v j => v j.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hmul : A.mulVecLin = L_row.comp (B₂.mulVecLin.comp res) := by
    apply LinearMap.ext
    intro v
    funext i
    dsimp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      L_row, res, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hi : (prefReachSet M (X i)).Nonempty
    · simp only [hi, ↓reduceDIte]
      calc ∑ j : κ, A i j * v j
          = ∑ j ∈ Finset.univ.filter (fun j : κ => (sufAcceptSet M (Y j)).Nonempty),
              A i j * v j := by
              refine (Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => ?_)).symm
              have hj' : ¬ (sufAcceptSet M (Y j)).Nonempty := by simpa using hj
              have hna := not_accepts_of_sufAcceptSet_empty M hj' (X i)
              simp [A, schmidtMatrix_apply, hna]
        _ = ∑ j : colIdx, B₂ ⟨i, hi⟩ j * v j.1 := by
              refine (Finset.sum_bij (fun (j : colIdx) _ => j.1)
                (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
                (fun _ _ _ _ h => Subtype.ext h)
                (fun j hj => ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
                (fun _ _ => rfl)).symm
    · simp only [hi, ↓reduceDIte]
      exact Finset.sum_eq_zero (fun j _ => by
        have hna := not_accepts_of_prefReachSet_empty M hi (Y j)
        simp [A, schmidtMatrix_apply, hna])
  have hfin_B2 : Module.Finite ℚ (LinearMap.range B₂.mulVecLin) := by
    rw [← Submodule.map_top B₂.mulVecLin]
    exact Module.Finite.map _ _
  have hrank_le : A.rank ≤ B₂.rank := by
    change Module.finrank ℚ (LinearMap.range A.mulVecLin) ≤
      Module.finrank ℚ (LinearMap.range B₂.mulVecLin)
    rw [hmul, LinearMap.range_comp]
    have hsub_range : LinearMap.range (B₂.mulVecLin.comp res) ≤ LinearMap.range B₂.mulVecLin :=
      LinearMap.range_comp_le_range res B₂.mulVecLin
    have hmap_le : (LinearMap.range (B₂.mulVecLin.comp res)).map L_row ≤
        (LinearMap.range B₂.mulVecLin).map L_row := Submodule.map_mono hsub_range
    have : Module.Finite ℚ ((LinearMap.range B₂.mulVecLin).map L_row) :=
      Module.Finite.map _ L_row
    calc Module.finrank ℚ ((LinearMap.range (B₂.mulVecLin.comp res)).map L_row)
        ≤ Module.finrank ℚ ((LinearMap.range B₂.mulVecLin).map L_row) :=
          Submodule.finrank_mono hmap_le
      _ ≤ Module.finrank ℚ (LinearMap.range B₂.mulVecLin) :=
          Submodule.finrank_map_le L_row _
  let rowMap : rowIdx → PrefixTable n := fun i => prefPrefixTable M (X i.1) i.2
  let colMap : colIdx → SuffixTable n := fun j => sufSuffixTable M (Y j.1) j.2
  have hsub : B₂ = (universalMatrix n).submatrix rowMap colMap := by
    ext i j
    simp only [B₂, A, Matrix.submatrix_apply, universalMatrix, Matrix.of_apply,
      schmidtMatrix_apply, rowMap, colMap]
    have heq := twoWayNFA_accepts_iff_tableAccepts M i.2 j.2
    by_cases h : M.accepts (X i.1 ++ Y j.1)
    · simp [h, heq.mp h]
    · have h' : ¬ tableAccepts (prefPrefixTable M (X i.1) i.2) (sufSuffixTable M (Y j.1) j.2) :=
        fun h1 => h (heq.mpr h1)
      simp [h, h']
  have hrank_3 : B₂.rank ≤ (universalMatrix n).rank := by
    rw [hsub]
    exact Matrix.rank_submatrix_le (universalMatrix n) rowMap colMap
  calc A.rank ≤ B₂.rank := hrank_le
    _ ≤ (universalMatrix n).rank := hrank_3
    _ = Fintype.card (OrderedPrefixTable n) := universalMatrix_rank_eq_card_ordered n
    _ = po24Bound n := orderedPrefixTable_card_eq_po24Bound n

/-- **Theorem 6 (`optimality_barrier_theorem`):** For every finite-state two-way NFA `A` with
`|Q| = n` states, every prefix list family `X : ι → List α`, and every finite suffix list family
`Y : κ → List α`, the Schmidt matrix of `A.accepts` on `(X, Y)` has `ℚ`-rank at most
`po24Bound (Fintype.card Q)`. No Schmidt-rank lower bound argument for any `n`-state 2NFA can
exceed `po24Bound n`. -/
theorem arbitrary_2nfa_schmidt_rank_le {Q α ι κ : Type} [Fintype Q] [Fintype κ]
    (A : TwoWayNFA Q α) (X : ι → List α) (Y : κ → List α) :
    (schmidtMatrix A.accepts X Y).rank ≤ po24Bound (Fintype.card Q) := by
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let M : TwoWayNFA (Fin (Fintype.card Q)) α := A.mapEquiv e
  have hmat : schmidtMatrix A.accepts X Y = schmidtMatrix M.accepts X Y := by
    classical
    ext i j
    have heq : M.accepts (X i ++ Y j) ↔ A.accepts (X i ++ Y j) :=
      A.mapEquiv_accepts e (X i ++ Y j)
    simp only [schmidtMatrix_apply]
    by_cases h : A.accepts (X i ++ Y j)
    · simp [h, heq.mpr h]
    · have h' : ¬ M.accepts (X i ++ Y j) := fun h1 => h (heq.mp h1)
      simp [h, h']
  rw [hmat]
  exact fin_2nfa_schmidt_rank_le M X Y

end OptimalityBarrier

end PNP.PetrovOkhotinOptimalityBarrierTheorem