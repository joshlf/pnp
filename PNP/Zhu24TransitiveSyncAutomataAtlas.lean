/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Moore56SequentialMachineCore
import PNP.Moore56HomingAndSyncCore
import PNP.Moore56GedankenExperimentsTheorem
import PNP.RS59FiniteAutomataCore
import PNP.Zhu24SyncLinearConeCore
import PNP.Zhu24RystsovDigraphGrowthCore
import PNP.Zhu24TransitiveResetThresholdTheorem

/-!
# Quadratic Reset Thresholds for Automata with a Transitive Permutation Group — Atlas (Zhu 2024)

Unified atlas packaging the formalization of Yinfeng Zhu, *A Quadratic Upper Bound on the Reset
Thresholds of Synchronizing Automata Containing a Transitive Permutation Group*, 44th IARCS
Annual Conference on Foundations of Software Technology and Theoretical Computer Science
(*FSTTCS 2024*), LIPIcs Vol. 323, Art. 34, pp. 34:1–34:14
(`https://doi.org/10.4230/LIPIcs.FSTTCS.2024.34`, `https://doi.org/10.48550/arXiv.2407.08135`),
and linking it to the sequential-machine and finite-automaton developments of this library:

1. **Moore machines (`Section 1`):** `MooreMach.run` agrees with `runW`, synchronizing words of
   `Moore56HomingAndSyncCore` are reset words, and Theorems 13 and 4 transfer to Moore machines
   (`zhu24_moore_theorem4`). The quadratic bound `2n² - 7n + 7` never exceeds the cubic bound
   `(n - 1) n (n - 1) / 2` of `moore56_sync_word_cubic_bound` for `n ≥ 2`
   (`zhu24_quadratic_le_cubic`).
2. **Deterministic finite automata (`Section 2`):** the same transfer for `RS59DFA`
   (`zhu24_rs59_theorem4`).
3. **Černý automata (`Section 3`):** every Černý automaton `cernyMach n` lies in `ST` with all
   letters of defect at most `1`, so Theorem 4 applies (`zhu24_cerny_theorem4`); its exact reset
   thresholds `1, 4, 9` for `n = 2, 3, 4` show that the bound `2n² - 7n + 7` is attained at
   `n = 2` and `n = 3` (`zhu24_theorem4_tight_small`).
4. **Worked examples and boundary controls on `C₄` (`Section 4`):** Example 6
   (`k_a = (1, 0, 0, -1)`, `k_b = 0`, `k_{ab} = (-1, 1, 0, 0)`, and `4.b⁻¹ = {3}`), the
   contravariance of the word action, the group translate `k_a[b] = k_{a b³} ≠ k_{ab}`, and a
   three-state automaton showing that Lemma 7 (2) needs the subspace hypothesis.
5. **Master theorem (`Section 5`):** `zhu24_transitive_sync_automata_atlas`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PNP.Zhu24TransitiveSyncAutomataAtlas

open PNP.Moore56SequentialMachineCore
open PNP.Moore56HomingAndSyncCore
open PNP.Moore56GedankenExperimentsTheorem
open PNP.RS59FiniteAutomataCore
open PNP.Zhu24SyncLinearConeCore
open PNP.Zhu24RystsovDigraphGrowthCore
open PNP.Zhu24TransitiveResetThresholdTheorem

/-! ## Section 1: Moore Machines -/

section MooreBridge

variable {Q α Ω : Type*}

/-- The run of a Moore machine is the run of its transition function. -/
theorem mooreRun_eq_runW (M : MooreMach Q α Ω) (s : Q) (w : List α) :
    M.run s w = runW M.step s w := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => exact ih (M.step s a)

/-- A reset word of the transition function is a synchronizing word of the Moore machine. -/
theorem isSyncWord_of_isResetWord (M : MooreMach Q α Ω) {w : List α}
    (h : IsResetWord M.step w) : IsSyncWord M w := by
  obtain ⟨q, hq⟩ := h
  intro s t
  rw [mooreRun_eq_runW, mooreRun_eq_runW, hq s, hq t]

/-- On a nonempty state set, a synchronizing word of the Moore machine is a reset word. -/
theorem isResetWord_of_isSyncWord [Nonempty Q] (M : MooreMach Q α Ω) {w : List α}
    (h : IsSyncWord M w) : IsResetWord M.step w := by
  obtain ⟨s₀⟩ := ‹Nonempty Q›
  refine ⟨runW M.step s₀ w, fun p => ?_⟩
  rw [← mooreRun_eq_runW, ← mooreRun_eq_runW]
  exact h p s₀

/-- On a nonempty state set, `IsSynchronizing` agrees with `IsSynchronizable`. -/
theorem isSynchronizing_iff_isSynchronizable [Nonempty Q] (M : MooreMach Q α Ω) :
    IsSynchronizing M.step ↔ IsSynchronizable M :=
  ⟨fun ⟨w, hw⟩ => ⟨w, isSyncWord_of_isResetWord M hw⟩,
    fun ⟨w, hw⟩ => ⟨w, isResetWord_of_isSyncWord M hw⟩⟩

/-- If a synchronizing word of length `k` exists and no shorter one does, the reset threshold of
the Moore machine is exactly `k`. -/
theorem resetThreshold_eq_of_optimal [Nonempty Q] (M : MooreMach Q α Ω) {w : List α} {k : ℕ}
    (hw : IsSyncWord M w) (hlen : w.length = k)
    (hmin : ∀ v : List α, v.length < k → ¬ IsSyncWord M v) : resetThreshold M.step = k := by
  apply le_antisymm
  · rw [← hlen]
    exact resetThreshold_le (isResetWord_of_isSyncWord M hw)
  · by_contra hlt
    obtain ⟨v, hv, hvlen⟩ :=
      exists_resetWord_length_eq M.step ⟨w, isResetWord_of_isSyncWord M hw⟩
    exact hmin v (by omega) (isSyncWord_of_isResetWord M hv)

variable [Fintype Q] [DecidableEq Q]

/-- The hypotheses of the class `ST`, phrased for a Moore machine. -/
theorem isST_of_moore [Nonempty Q] (M : MooreMach Q α Ω) (A : Set α)
    (hsync : IsSynchronizable M) (hperm : ∀ a ∈ A, Function.Injective (fun q => M.step q a))
    (htrans : ∀ p q, ∃ u : List α, (∀ a ∈ u, a ∈ A) ∧ M.run p u = q) : IsST M.step A :=
  ⟨(isSynchronizing_iff_isSynchronizable M).mpr hsync, hperm, fun p q => by
    obtain ⟨u, hu, hpq⟩ := htrans p q
    exact ⟨u, hu, by rw [← mooreRun_eq_runW]; exact hpq⟩⟩

/-- Every letter has defect at most `1` iff every letter's image has at least `n - 1` states. -/
theorem defectLeOne_iff (δ : Q → α → Q) :
    DefectLeOne δ ↔
      ∀ a : α, Fintype.card Q ≤ (Finset.univ.image (fun q => δ q a)).card + 1 := by
  constructor
  · intro h a
    have h1 : Fintype.card Q - (Finset.univ.image (fun q => δ q a)).card ≤ 1 := h a
    omega
  · intro h a
    have h1 := h a
    show Fintype.card Q - (Finset.univ.image (fun q => δ q a)).card ≤ 1
    omega

/-- **Theorem 13 for Moore machines.** A synchronizable Moore machine whose permutation letters
`A` generate a transitive group has a synchronizing word of length at most
`1 + (n - 2)(n - dim(K_∞) + len(K))`. -/
theorem zhu24_moore_theorem13 [Nonempty Q] (M : MooreMach Q α Ω) (A : Set α)
    (hsync : IsSynchronizable M) (hperm : ∀ a ∈ A, Function.Injective (fun q => M.step q a))
    (htrans : ∀ p q, ∃ u : List α, (∀ a ∈ u, a ∈ A) ∧ M.run p u = q) :
    ∃ w : List α, IsSyncWord M w ∧ w.length ≤
      1 + (Fintype.card Q - 2) * (Fintype.card Q - dimKinf M.step A + lenK M.step A) := by
  obtain ⟨w, hw, hlen⟩ :=
    zhu24_theorem13_word M.step A (isST_of_moore M A hsync hperm htrans)
  exact ⟨w, isSyncWord_of_isResetWord M hw, hlen⟩

/-- **Theorem 4 for Moore machines.** A synchronizable `n`-state Moore machine whose permutation
letters `A` generate a transitive group, and in which the image of each letter contains at least
`n - 1` states, has a synchronizing word of length at most `2n² - 7n + 7`. -/
theorem zhu24_moore_theorem4 [Nonempty Q] (M : MooreMach Q α Ω) (A : Set α)
    (hsync : IsSynchronizable M) (hperm : ∀ a ∈ A, Function.Injective (fun q => M.step q a))
    (htrans : ∀ p q, ∃ u : List α, (∀ a ∈ u, a ∈ A) ∧ M.run p u = q)
    (hdef : ∀ a : α, Fintype.card Q ≤ (Finset.univ.image (fun q => M.step q a)).card + 1) :
    ∃ w : List α, IsSyncWord M w ∧
      w.length + 7 * Fintype.card Q ≤ 2 * Fintype.card Q ^ 2 + 7 := by
  obtain ⟨w, hw, hlen⟩ := zhu24_theorem4_word M.step A
    (isST_of_moore M A hsync hperm htrans) ((defectLeOne_iff M.step).mpr hdef)
  exact ⟨w, isSyncWord_of_isResetWord M hw, hlen⟩

/-- **Quadratic versus cubic.** For every `n ≥ 2`, the bound `2n² - 7n + 7` of Theorem 4 is at
most the general cubic bound `(n - 1) n (n - 1) / 2` of `moore56_sync_word_cubic_bound`. -/
theorem zhu24_quadratic_le_cubic (n : ℕ) (hn : 2 ≤ n) :
    2 * n ^ 2 + 7 - 7 * n ≤ (n - 1) * n * (n - 1) / 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have e1 : 2 * (k + 2) ^ 2 + 7 = 2 * k ^ 2 + k + 1 + 7 * (k + 2) := by ring
  have e2 : 2 * (k + 2) ^ 2 + 7 - 7 * (k + 2) = 2 * k ^ 2 + k + 1 := by omega
  have e3 : k + 2 - 1 = k + 1 := by omega
  have e4 : (k + 1) * (k + 2) * (k + 1) = (2 * k ^ 2 + k + 1) * 2 + (k ^ 3 + 3 * k) := by ring
  rw [e2, e3, Nat.le_div_iff_mul_le (by omega : 0 < 2), e4]
  exact Nat.le_add_right _ _

end MooreBridge

/-! ## Section 2: Deterministic Finite Automata -/

section DFABridge

variable {Q α : Type}

/-- The run of an `RS59DFA` from a state is the run of its transition function. -/
theorem rs59_evalFrom_eq_runW (D : RS59DFA Q α) (q : Q) (w : List α) :
    D.evalFrom q w = runW D.step q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih (D.step q a)

/-- **Theorem 4 for deterministic finite automata.** If an `n`-state `RS59DFA` has a reset word,
its permutation letters `A` generate a transitive group, and the image of each letter contains
at least `n - 1` states, then it has a reset word of length at most `2n² - 7n + 7`. -/
theorem zhu24_rs59_theorem4 [Fintype Q] [DecidableEq Q] (D : RS59DFA Q α) (A : Set α)
    (hsync : ∃ (w : List α) (q₀ : Q), ∀ q, D.evalFrom q w = q₀)
    (hperm : ∀ a ∈ A, Function.Injective (fun q => D.step q a))
    (htrans : ∀ p q, ∃ u : List α, (∀ a ∈ u, a ∈ A) ∧ D.evalFrom p u = q)
    (hdef : ∀ a : α, Fintype.card Q ≤ (Finset.univ.image (fun q => D.step q a)).card + 1) :
    ∃ (w : List α) (q₀ : Q), (∀ q, D.evalFrom q w = q₀) ∧
      w.length + 7 * Fintype.card Q ≤ 2 * Fintype.card Q ^ 2 + 7 := by
  have hST : IsST D.step A := by
    refine ⟨?_, hperm, fun p q => ?_⟩
    · obtain ⟨w, q₀, hw⟩ := hsync
      exact ⟨w, q₀, fun p => by rw [← rs59_evalFrom_eq_runW]; exact hw p⟩
    · obtain ⟨u, hu, hpq⟩ := htrans p q
      exact ⟨u, hu, by rw [← rs59_evalFrom_eq_runW]; exact hpq⟩
  obtain ⟨w, ⟨q₀, hq₀⟩, hlen⟩ :=
    zhu24_theorem4_word D.step A hST ((defectLeOne_iff D.step).mpr hdef)
  exact ⟨w, q₀, fun q => by rw [rs59_evalFrom_eq_runW]; exact hq₀ q, hlen⟩

end DFABridge

/-! ## Section 3: Černý Automata Lie in `ST` and Attain the Bound for `n = 2, 3` -/

section Cerny

/-- In the Černý automaton, the cyclic-shift letter `false` is a permutation. -/
theorem cerny_false_perm (n : ℕ) (hn : 2 ≤ n) : IsPermLetter (cernyMach n hn).step false := by
  intro i j h
  have h' : (i.val + 1) % n = (j.val + 1) % n := by
    have h1 := congrArg Fin.val h
    simpa [cernyMach] using h1
  have key : ∀ x : ℕ, x < n → (x + 1) % n = if x + 1 = n then 0 else x + 1 := by
    intro x hx
    split_ifs with hxn
    · rw [hxn, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have hi := i.isLt
  have hj := j.isLt
  rw [key _ hi, key _ hj] at h'
  apply Fin.ext
  split_ifs at h' <;> omega

/-- In the Černý automaton, the cyclic shift alone acts transitively. -/
theorem cerny_transitive (n : ℕ) (hn : 2 ≤ n) : IsTransOn (cernyMach n hn).step {false} := by
  intro p q
  refine ⟨List.replicate (q.val + n - p.val) false, fun a ha => ?_, ?_⟩
  · exact Set.mem_singleton_iff.mpr (List.eq_of_mem_replicate ha)
  · apply Fin.ext
    rw [← mooreRun_eq_runW, cernyMach_run_false_rep n hn]
    have hp := p.isLt
    have hq := q.isLt
    have e : p.val + (q.val + n - p.val) = q.val + n := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt hq]

/-- In the Černý automaton every letter has defect at most `1`. -/
theorem cerny_defectLeOne (n : ℕ) (hn : 2 ≤ n) : DefectLeOne (cernyMach n hn).step := by
  intro a
  cases a
  · have h0 := (isPermLetter_iff_defect_zero _ false).mp (cerny_false_perm n hn)
    omega
  · have hsub : (Finset.univ.erase (⟨n - 1, by omega⟩ : Fin n)) ⊆
        Finset.univ.image (fun q => runW (cernyMach n hn).step q [true]) := by
      intro i hi
      have hne := (Finset.mem_erase.mp hi).1
      have hval : i.val ≠ n - 1 := fun h => hne (Fin.ext h)
      refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
      show (cernyMach n hn).step i true = i
      simp [cernyMach, hval]
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      at hcard
    show Fintype.card (Fin n) -
      (Finset.univ.image (fun q => runW (cernyMach n hn).step q [true])).card ≤ 1
    rw [Fintype.card_fin]
    omega

/-- Every Černý automaton lies in the class `ST`, with the transitive cyclic group generated by
the shift letter. -/
theorem zhu24_cerny_isST (n : ℕ) (hn : 2 ≤ n) : IsST (cernyMach n hn).step {false} := by
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨⟨cernySyncWord n, isResetWord_of_isSyncWord _ (cernyMach_syncWord n hn)⟩, ?_,
    cerny_transitive n hn⟩
  intro a ha
  rw [Set.mem_singleton_iff.mp ha]
  exact cerny_false_perm n hn

/-- **Theorem 4 on Černý automata.** `rt(C_n) ≤ 2n² - 7n + 7` for every `n ≥ 2`. -/
theorem zhu24_cerny_theorem4 (n : ℕ) (hn : 2 ≤ n) :
    resetThreshold (cernyMach n hn).step + 7 * n ≤ 2 * n ^ 2 + 7 := by
  have h := zhu24_theorem4 (cernyMach n hn).step {false} (zhu24_cerny_isST n hn)
    (cerny_defectLeOne n hn)
  rwa [Fintype.card_fin] at h

/-- The classical Černý word of length `(n - 1)²` respects the bound `2n² - 7n + 7`:
`(n - 1)² + 7n ≤ 2n² + 7`, with equality exactly when `(n - 2)(n - 3) = 0`. -/
theorem cernySyncWord_length_add_le (n : ℕ) (hn : 2 ≤ n) :
    (cernySyncWord n).length + 7 * n ≤ 2 * n ^ 2 + 7 := by
  rw [cernySyncWord_length n hn]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have e : k + 2 - 1 = k + 1 := by omega
  rw [e]
  have h1 : (k + 1) ^ 2 + 7 * (k + 2) + k * k = 2 * (k + 2) ^ 2 + 7 + k := by ring
  have h2 : k ≤ k * k := Nat.le_mul_self k
  omega

/-- The exact reset thresholds `rt(C₂) = 1`, `rt(C₃) = 4`, `rt(C₄) = 9` of the Černý automata
with `2`, `3`, `4` states. -/
theorem cerny_resetThreshold_small :
    resetThreshold (cernyMach 2 (by omega)).step = 1 ∧
    resetThreshold (cernyMach 3 (by omega)).step = 4 ∧
    resetThreshold (cernyMach 4 (by omega)).step = 9 :=
  ⟨resetThreshold_eq_of_optimal _ cernyMach_2_exact_optimal.1 cernyMach_2_exact_optimal.2.1
      cernyMach_2_exact_optimal.2.2,
    resetThreshold_eq_of_optimal _ cernyMach_3_exact_optimal.1 cernyMach_3_exact_optimal.2.1
      cernyMach_3_exact_optimal.2.2,
    resetThreshold_eq_of_optimal _ cernyMach_4_exact_optimal.1 cernyMach_4_exact_optimal.2.1
      cernyMach_4_exact_optimal.2.2⟩

/-- **Tightness for `n = 2` and `n = 3`.** The bound `2n² - 7n + 7` of Theorem 4 equals the exact
reset thresholds `1` and `4` of the Černý automata `C₂` and `C₃`, which lie in `ST` and have
letters of defect at most `1`. -/
theorem zhu24_theorem4_tight_small :
    resetThreshold (cernyMach 2 (by omega)).step + 7 * 2 = 2 * 2 ^ 2 + 7 ∧
    resetThreshold (cernyMach 3 (by omega)).step + 7 * 3 = 2 * 3 ^ 2 + 7 := by
  obtain ⟨h2, h3, _⟩ := cerny_resetThreshold_small
  rw [h2, h3]
  exact ⟨by norm_num, by norm_num⟩

end Cerny

/-! ## Section 4: Worked Examples and Boundary Controls -/

section Examples

/-- The transition function of the four-state Černý automaton `C₄` of Figure 1, with states
`0, 1, 2, 3` standing for `1, 2, 3, 4`: the letter `a = true` sends `3 ↦ 0` and fixes the other
states, and the letter `b = false` is the cyclic shift `i ↦ i + 1`. -/
def c4Step : Fin 4 → Bool → Fin 4 := (cernyMach 4 (by omega)).step

/-- **Example 6 (preimages).** In `C₄`: `1.a⁻¹ = {1, 4}`, `4.a⁻¹ = ∅`, `1.b⁻¹ = {4}`,
`2.b⁻¹ = {1}`, `3.b⁻¹ = {2}`, `4.b⁻¹ = {3}` (the shift is a bijection, so the preimage of state
`4` is `{3}`), `1.(ab)⁻¹ = ∅` and `2.(ab)⁻¹ = {1, 4}`. -/
theorem zhu24_example6_preimages :
    preim c4Step [true] {0} = {0, 3} ∧ preim c4Step [true] {3} = ∅ ∧
    preim c4Step [false] {0} = {3} ∧ preim c4Step [false] {1} = {0} ∧
    preim c4Step [false] {2} = {1} ∧ preim c4Step [false] {3} = {2} ∧
    preim c4Step [true, false] {0} = ∅ ∧ preim c4Step [true, false] {1} = {0, 3} := by
  decide

/-- **Example 6 (vectors).** In `C₄`: `k_a = (1, 0, 0, -1)`, `k_b = (0, 0, 0, 0)`, and
`k_{ab} = (-1, 1, 0, 0)`. -/
theorem zhu24_example6_kvec :
    (∀ i : Fin 4, kvec c4Step [true] i = if i = 0 then 1 else if i = 3 then -1 else 0) ∧
    (∀ i : Fin 4, kvec c4Step [false] i = 0) ∧
    (∀ i : Fin 4, kvec c4Step [true, false] i = if i = 0 then -1 else if i = 1 then 1 else 0) := by
  have ha : ∀ i : Fin 4, (preim c4Step [true] {i}).card =
      if i = 0 then 2 else if i = 3 then 0 else 1 := by decide
  have hb : ∀ i : Fin 4, (preim c4Step [false] {i}).card = 1 := by decide
  have hab : ∀ i : Fin 4, (preim c4Step [true, false] {i}).card =
      if i = 0 then 0 else if i = 1 then 2 else 1 := by decide
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [kvec_apply, ha]
    split_ifs <;> norm_num
  · rw [kvec_apply, hb]
    norm_num
  · rw [kvec_apply, hab]
    split_ifs <;> norm_num

/-- **Contravariance of the word action on `C₄`.** `x[a b] = (x[b])[a]` (left-prepending), but
`x[a b] ≠ (x[a])[b]` for `x = 1_{2}`: words must be factored as `w = a v`, not `w = v a`. -/
theorem zhu24_word_action_contravariant_c4 :
    pullW c4Step [true, false] (ind {1}) = pullW c4Step [true] (pullW c4Step [false] (ind {1})) ∧
    pullW c4Step [true, false] (ind {1}) ≠
      pullW c4Step [false] (pullW c4Step [true] (ind {1})) := by
  refine ⟨pullW_cons c4Step true [false] (ind {1}), fun h => ?_⟩
  have h3 := congrFun h 3
  have e1 : runW c4Step 3 [true, false] = 1 := by decide
  have e2 : runW c4Step (runW c4Step 3 [false]) [true] = 0 := by decide
  simp only [pullW] at h3
  rw [e1, e2] at h3
  simp [ind] at h3

/-- **Group translates on `C₄`.** `k_a[b] = k_{a b³}` (the appended word `b³` acts as `b⁻¹`),
whereas `k_a[b] ≠ k_{ab}`. -/
theorem zhu24_group_translate_c4 :
    pullW c4Step [false] (kvec c4Step [true]) = kvec c4Step [true, false, false, false] ∧
    pullW c4Step [false] (kvec c4Step [true]) ≠ kvec c4Step [true, false] := by
  refine ⟨pullW_kvec_eq c4Step [true] [false] [false, false, false] (by decide) (by decide),
    fun h => ?_⟩
  have h0 := congrFun h 0
  have e : runW c4Step 0 [false] = 1 := by decide
  simp only [pullW] at h0
  rw [e, zhu24_example6_kvec.1 1, zhu24_example6_kvec.2.2 0] at h0
  simp at h0

/-- The three-state automaton with a single letter acting as `0 ↦ 0`, `1 ↦ 0`, `2 ↦ 2`. -/
def e1Step : Fin 3 → Unit → Fin 3 := fun i _ => if i = 2 then 2 else 0

/-- **Lemma 7 (2) needs the subspace hypothesis.** For the three-state automaton `e1Step` with
`A = ∅` and `S = {1}`: `1_S ∈ (K_∞)°`, yet `|S.a⁻¹| = 0 ≠ 1 = |S|`; accordingly `K_∞` is a cone
that is not a linear subspace. -/
theorem zhu24_lemma7_2_needs_subspace :
    ind ({1} : Finset (Fin 3)) ∈ polar (Kinf e1Step (∅ : Set Unit)) ∧
    (preim e1Step [()] ({1} : Finset (Fin 3))).card ≠ ({1} : Finset (Fin 3)).card ∧
    ¬ IsSubspaceSet (Kinf e1Step (∅ : Set Unit)) := by
  have hc : (preim e1Step [()] ({1} : Finset (Fin 3))).card = 0 := by decide
  have hpol : ind ({1} : Finset (Fin 3)) ∈ polar (Kinf e1Step (∅ : Set Unit)) := by
    show ind ({1} : Finset (Fin 3)) ∈ polar (coneSet (Tinf e1Step (∅ : Set Unit)))
    rw [polar_coneSet]
    rintro x ⟨b, u, _, hu, rfl⟩
    rcases u with _ | ⟨a, u⟩
    · cases b
      rw [dotProduct_comm, dot_ind_kvec, hc]
      norm_num
    · exact absurd (hu a List.mem_cons_self) (Set.notMem_empty a)
  have hne : (preim e1Step [()] ({1} : Finset (Fin 3))).card ≠ ({1} : Finset (Fin 3)).card := by
    rw [hc]
    decide
  exact ⟨hpol, hne, fun hsub => hne (zhu24_lemma7_2 e1Step ∅ hsub {1} hpol ())⟩

/-- **The sharpened Lemma 21 is needed at `n = 4`, `d = 2`.** With `len(K) ≤ n - 1` the
extensibility budget is `(n - 1) + (d - 1) + 1 = 5 = 2n - 3`, whereas the unsharpened
`len(K) ≤ n` would only give `n + (d - 1) + 1 = 6 > 5`. -/
theorem zhu24_sharpening_needed_at_n4 :
    (4 - 1) + (2 - 1) + 1 = 2 * 4 - 3 ∧ 2 * 4 - 3 < 4 + (2 - 1) + 1 := by
  decide

end Examples

/-! ## Section 5: Master Atlas Theorem -/

section Master

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- **Master atlas theorem.** For every `n`-state automaton in `ST` (synchronizing, with a
transitive permutation group generated by the permutation letters `A`):

* Lemma 11: `K_∞` is a linear subspace;
* Propositions 9 and 10: every nonempty proper subset `S` is `(len(K) + ℓ(S) + 1)`-extensible
  and `ℓ(S) + 1 + dim(K_∞) ≤ n`;
* Theorem 13: `rt ≤ 1 + (n - 2)(n - dim(K_∞) + len(K))`;
* Remark 14 (Rystsov's bound): `rt ≤ 1 + (n - 2)(n - 1 + d_A(A))`;
* Proposition 25 and Theorem 4: if every letter has defect at most `1`, then `len(K)` obeys the
  bound of Proposition 25 and `rt ≤ 2n² - 7n + 7`. -/
theorem zhu24_transitive_sync_automata_atlas (δ : Q → α → Q) (A : Set α) (hST : IsST δ A) :
    IsSubspaceSet (Kinf δ A) ∧
    (∀ S : Finset Q, S.Nonempty → S ≠ Finset.univ →
      IsExtensible δ (lenK δ A + ellS δ A S + 1) S ∧
        ellS δ A S + 1 + dimKinf δ A ≤ Fintype.card Q) ∧
    resetThreshold δ ≤
      1 + (Fintype.card Q - 2) * (Fintype.card Q - dimKinf δ A + lenK δ A) ∧
    resetThreshold δ ≤
      1 + (Fintype.card Q - 2) * (Fintype.card Q - 1 + cayleyDiam δ A) ∧
    (DefectLeOne δ →
      (lenK δ A ≤ if 2 * dimKinf δ A = Fintype.card Q then Fintype.card Q
        else 3 * dimKinf δ A - Fintype.card Q - 1) ∧
      resetThreshold δ + 7 * Fintype.card Q ≤ 2 * Fintype.card Q ^ 2 + 7) := by
  have hsub := zhu24_lemma11_subspace δ A hST.perm hST.trans
  have hconn := hST.trans.stronglyConnected
  exact ⟨hsub,
    fun S hne hprop => ⟨zhu24_prop9 δ A hST.sync hconn hsub S hne hprop,
      zhu24_prop10 δ A hST.sync hconn hsub S hne hprop⟩,
    zhu24_theorem13 δ A hST, zhu24_rystsov_bound δ A hST,
    fun hdef => ⟨zhu24_prop25 δ A hST hdef, zhu24_theorem4 δ A hST hdef⟩⟩

/-- **Theorem 4, existential form.** If an `n`-state automaton lies in `ST` for some set of
permutation letters and every letter has defect at most `1`, then `rt ≤ 2n² - 7n + 7`. -/
theorem zhu24_theorem4_of_exists (δ : Q → α → Q) (h : ∃ A : Set α, IsST δ A)
    (hdef : DefectLeOne δ) :
    resetThreshold δ + 7 * Fintype.card Q ≤ 2 * Fintype.card Q ^ 2 + 7 := by
  obtain ⟨A, hST⟩ := h
  exact zhu24_theorem4 δ A hST hdef

end Master

end PNP.Zhu24TransitiveSyncAutomataAtlas
