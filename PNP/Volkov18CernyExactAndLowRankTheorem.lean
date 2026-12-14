/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Moore56SequentialMachineCore
import PNP.Moore56HomingAndSyncCore
import PNP.Moore56GedankenExperimentsTheorem
import PNP.GK12DigraphIntervalCore
import PNP.Volkov18HigginsIdempotentCore

/-!
# General Černý Bound and Low-Rank Quadratic Idempotent Automata (Volkov 2019)

Inline zero-black-box proof of Černý's general exact reset threshold `rt(C_n) = (n - 1)²` for
every `n ≥ 2` and repaired `Corollary 3` for the 3-letter idempotent series `B_{2n} := H(C_n)`
of rank `n` from Section 1 and Section 2 of Mikhail V. Volkov, *"Slowly Synchronizing Automata
with Idempotent Letters of Low Rank"*, *Journal of Automata, Languages and Combinatorics*
24(2–4):375–386 (2019) (`https://doi.org/10.25596/jalc-2019-375`,
`https://doi.org/10.48550/arXiv.1807.07048`):

1. **Bridge to `Moore56GedankenExperimentsTheorem.cernyMach` (`Section 1`):** connects
   `MooreMach` to `DetAuto` via `mooreToDetAuto` and identifies `cernyAuto n` (`n ≥ 2`)
   definitionally with `mooreToDetAuto (cernyMach n hn)`.
2. **Inline General Černý Theorem (`rt(C_n) = (n - 1)²` for all `n ≥ 2`):** proves in pure
   `ℕ`/`ℤ` arithmetic that every nonempty backward preimage of any singleton `{q_f}` under
   `cernyAuto n` is a contiguous cyclic arc `A = [L, L + k - 1] (mod n)`, and the integer
   potential `Φ(L, k) := n * (k - 1) - L` starts at `≤ 0` and increases by at most `1` per
   backward letter step, forcing `w.length ≥ (n - 1)²` for every synchronizing word `w`.
3. **Repaired `Corollary 3` (`B_{2n} := H(C_n)`):** establishes for every `n ≥ 2` (`m = 2n ≥ 4`)
   that `volkovB n` is a `3`-letter `2n`-state synchronizing automaton whose letters are all
   idempotent of exact rank `n = m / 2` and whose exact reset threshold is
   `2 * (n - 1)² = m² / 2 - 2m + 2 = 2r² - 4r + 2` (surpassing Gusev's `r² - r - 1` binary rank
   lower bound for `r ≥ 2`). Resolves the published `m = 2, 4` properness/formula gaps by
   proving `IsProperSync (volkovB n) ↔ 3 ≤ n` (proper iff `m ≥ 6`) and `rt(B_2) = 1 ≠ 0`.
-/

set_option autoImplicit false

namespace PNP.Volkov18CernyExactAndLowRankTheorem

open PNP.Moore56SequentialMachineCore
open PNP.Moore56HomingAndSyncCore
open PNP.Moore56GedankenExperimentsTheorem
open PNP.GK12DigraphIntervalCore
open PNP.GK12DigraphIntervalCore.DetAuto
open PNP.Volkov18HigginsIdempotentCore

/-! ## Section 1: `MooreMach` Bridge and Generalized Černý Automaton `cernyAuto` -/

section MooreBridge

variable {Q α Ω : Type*}

/-- Converts a `MooreMach` to a `DetAuto` by forgetting state outputs. -/
def mooreToDetAuto (M : MooreMach Q α Ω) : DetAuto Q α where
  step := M.step

/-- Word execution on `mooreToDetAuto M` equals `MooreMach.run`. -/
@[simp] theorem mooreToDetAuto_run (M : MooreMach Q α Ω) (q : Q) (w : List α) :
    (mooreToDetAuto M).run q w = M.run q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih (M.step q a)

/-- Synchronizing words coincide for `mooreToDetAuto M` and `M`. -/
theorem mooreToDetAuto_isSyncWord_iff (M : MooreMach Q α Ω) (w : List α) :
    (mooreToDetAuto M).IsSyncWord w ↔ Moore56HomingAndSyncCore.IsSyncWord M w := by
  simp only [DetAuto.IsSyncWord, Moore56HomingAndSyncCore.IsSyncWord, mooreToDetAuto_run]

/-- Synchronizability coincides for `mooreToDetAuto M` and `M`. -/
theorem mooreToDetAuto_isSynchronizable_iff (M : MooreMach Q α Ω) :
    (mooreToDetAuto M).IsSynchronizable ↔ Moore56HomingAndSyncCore.IsSynchronizable M := by
  simp only [DetAuto.IsSynchronizable, Moore56HomingAndSyncCore.IsSynchronizable,
    mooreToDetAuto_isSyncWord_iff]

/-- The Černý automaton `C_n` defined uniformly for all `n ≥ 1` on `Fin n` over `Bool`
(`false` = cyclic shift `i ↦ (i + 1) mod n`, `true` = `n - 1 ↦ 0` and fixes `i < n - 1`).
For `n ≥ 2` it is definitionally equal to `mooreToDetAuto (cernyMach n hn)`. -/
def cernyAuto (n : ℕ) (hn : 1 ≤ n) : DetAuto (Fin n) Bool where
  step i a :=
    if a then
      if i.val = n - 1 then ⟨0, by omega⟩ else i
    else
      ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩

/-- Definitional equality with `Moore56GedankenExperimentsTheorem.cernyMach` for `n ≥ 2`. -/
theorem cernyAuto_eq_mooreToDetAuto (n : ℕ) (hn : 2 ≤ n) :
    cernyAuto n (by omega) = mooreToDetAuto (cernyMach n hn) := rfl

/-- `cernySyncWord n` synchronizes `cernyAuto n` for all `n ≥ 2`. -/
theorem cernyAuto_isSyncWord (n : ℕ) (hn : 2 ≤ n) :
    (cernyAuto n (by omega)).IsSyncWord (cernySyncWord n) := by
  rw [cernyAuto_eq_mooreToDetAuto n hn, mooreToDetAuto_isSyncWord_iff]
  exact cernyMach_syncWord n hn

/-- At `n = 1`, `cernyAuto 1` is trivially synchronized with reset threshold `0`. -/
theorem cernyAuto_card_one : HasResetThreshold (cernyAuto 1 (by omega)) 0 :=
  hasResetThreshold_of_subsingleton (cernyAuto 1 (by omega))

end MooreBridge

/-! ## Section 2: Inline General Černý Lower Bound `rt(C_n) = (n - 1)²` (`n ≥ 2`) -/

section GeneralCernyLowerBound

/-- Preimage of state subset `S : Finset (Fin n)` under a single-step transition `f`. -/
def preimSet {n : ℕ} (f : Fin n → Fin n) (S : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun q => f q ∈ S)

/-- Membership in `preimSet f S`. -/
@[simp] theorem mem_preimSet {n : ℕ} (f : Fin n → Fin n) (S : Finset (Fin n)) (q : Fin n) :
    q ∈ preimSet f S ↔ f q ∈ S := by
  simp [preimSet]

/-- Backward preimage of `S` along word `w` in `cernyAuto n`. -/
def cernyPreim {n : ℕ} (hn : 1 ≤ n) : List Bool → Finset (Fin n) → Finset (Fin n)
  | [], S => S
  | a :: w, S => preimSet (fun q => (cernyAuto n hn).step q a) (cernyPreim hn w S)

/-- Membership in `cernyPreim hn w S` characterizes reaching `S` under word `w`. -/
theorem mem_cernyPreim_iff {n : ℕ} (hn : 1 ≤ n) (w : List Bool) (S : Finset (Fin n)) (q : Fin n) :
    q ∈ cernyPreim hn w S ↔ (cernyAuto n hn).run q w ∈ S := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    simp only [cernyPreim, mem_preimSet, DetAuto.run_cons]
    exact ih ((cernyAuto n hn).step q a)

/-- Contiguous cyclic arc `[L, L + k - 1] (mod n)` in `Fin n` with `0 ≤ L < n` and `1 ≤ k ≤ n`. -/
def IsCyclicArc (n : ℕ) (S : Finset (Fin n)) (L k : ℕ) : Prop :=
  L < n ∧ 1 ≤ k ∧ k ≤ n ∧ ∀ q : Fin n, q ∈ S ↔ (q.val + n - L) % n < k

/-- Pure-`ℤ` cyclic-arc potential `Φ(L, k) := n * (k - 1) - L`. -/
def phiArc (n L k : ℕ) : ℤ :=
  (n : ℤ) * ((k : ℤ) - 1) - (L : ℤ)

private theorem isCyclicArc_singleton {n : ℕ} (hn : 1 ≤ n) (q₀ : Fin n) :
    IsCyclicArc n {q₀} q₀.val 1 := by
  refine ⟨q₀.isLt, le_rfl, hn, fun q => ?_⟩
  simp only [Finset.mem_singleton, Nat.lt_one_iff]
  constructor
  · rintro rfl
    have h1 : q.val + n - q.val = n := by omega
    rw [h1, Nat.mod_self]
  · intro hmod
    have hcases : (q.val + n - q₀.val) % n =
        if q₀.val ≤ q.val then q.val - q₀.val else q.val + n - q₀.val := by
      split_ifs with hle
      · have h1 : q.val + n - q₀.val = (q.val - q₀.val) + n := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [hcases] at hmod
    apply Fin.ext
    split_ifs at hmod <;> omega

private theorem cernyPreim_false_arc {n : ℕ} (hn : 2 ≤ n) {S : Finset (Fin n)} {L k : ℕ}
    (hS : IsCyclicArc n S L k) :
    ∃ L' : ℕ, IsCyclicArc n (preimSet (fun q => (cernyAuto n (by omega)).step q false) S) L' k ∧
      phiArc n L' k ≤ phiArc n L k + 1 := by
  rcases hS with ⟨hLn, hk1, hkn, hmem⟩
  let L' : ℕ := if L = 0 then n - 1 else L - 1
  have hL'n : L' < n := by dsimp [L']; split_ifs <;> omega
  refine ⟨L', ⟨hL'n, hk1, hkn, fun q => ?_⟩, ?_⟩
  · rw [mem_preimSet]
    simp only [cernyAuto, Bool.false_eq_true, ↓reduceIte]
    rw [hmem]
    have hrot : (((q.val + 1) % n) + n - L) % n = (q.val + n - L') % n := by
      dsimp [L']
      by_cases hL0 : L = 0
      · subst hL0
        simp only [↓reduceIte, Nat.sub_zero]
        have h1 : (q.val + 1) % n + n = (q.val + 1) % n + 1 * n := by ring
        rw [h1, Nat.add_mul_mod_self_right, Nat.mod_mod]
        have h2 : q.val + n - (n - 1) = q.val + 1 := by omega
        rw [h2]
      · simp only [hL0, ↓reduceIte]
        by_cases hq : q.val + 1 < n
        · rw [Nat.mod_eq_of_lt hq]
          have h1 : q.val + 1 + n - L = q.val + n - (L - 1) := by omega
          rw [h1]
        · have hqn : q.val + 1 = n := by omega
          rw [hqn, Nat.mod_self, Nat.zero_add]
          have h1 : q.val + n - (L - 1) = (n - L) + n := by omega
          rw [h1, Nat.add_mod_right]
    rw [hrot]
  · unfold phiArc
    dsimp [L']
    by_cases hL0 : L = 0
    · subst hL0
      simp only [↓reduceIte]
      omega
    · simp only [hL0, ↓reduceIte]
      omega

private theorem cernyPreim_true_arc {n : ℕ} (hn : 2 ≤ n) {S : Finset (Fin n)} {L k : ℕ}
    (hS : IsCyclicArc n S L k) :
    preimSet (fun q => (cernyAuto n (by omega)).step q true) S = ∅ ∨
      ∃ L' k' : ℕ,
        IsCyclicArc n (preimSet (fun q => (cernyAuto n (by omega)).step q true) S) L' k' ∧
        phiArc n L' k' ≤ phiArc n L k + 1 := by
  rcases hS with ⟨hLn, hk1, hkn, hmem⟩
  let T := preimSet (fun q => (cernyAuto n (by omega)).step q true) S
  have hstep_true : ∀ q : Fin n,
      (cernyAuto n (by omega)).step q true =
        if q.val = n - 1 then ⟨0, by omega⟩ else q := by
    intro q
    simp [cernyAuto]
  by_cases hkn_eq : k = n
  · rw [hkn_eq] at hmem ⊢
    right
    refine ⟨L, n, ⟨hLn, by omega, le_rfl, fun q => ?_⟩, by unfold phiArc; omega⟩
    have hq_all : ∀ x : Fin n, x ∈ S := fun x => (hmem x).mpr (Nat.mod_lt _ (by omega))
    simp only [mem_preimSet, hq_all, true_iff]
    exact Nat.mod_lt _ (by omega)
  · have hklt : k < n := by omega
    let q0 : Fin n := ⟨0, by omega⟩
    let qn : Fin n := ⟨n - 1, by omega⟩
    have hnot_last_mem : ∀ q : Fin n, q.val ≠ n - 1 → (q ∈ T ↔ q ∈ S) := by
      intro q hq
      simp only [T, mem_preimSet]
      rw [hstep_true]
      split_ifs with heq
      · exact absurd heq hq
      · rfl
    have hlast_mem : qn ∈ T ↔ q0 ∈ S := by
      simp only [T, mem_preimSet]
      rw [hstep_true]
      simp [qn, q0]
    by_cases h0 : q0 ∈ S <;> by_cases hlast : qn ∈ S
    · -- `0 ∈ S` and `n - 1 ∈ S`: `T = S`.
      right
      refine ⟨L, k, ⟨hLn, hk1, hkn, fun q => ?_⟩, by unfold phiArc; omega⟩
      by_cases hq : q.val = n - 1
      · have hqqn : q = qn := Fin.ext hq
        rw [hqqn, hlast_mem]
        exact ⟨fun _ => hmem qn |>.mp hlast, fun _ => h0⟩
      · rw [hnot_last_mem q hq, hmem]
    · -- `0 ∈ S` and `n - 1 ∉ S`: forces `L = 0` and expands arc to `(n - 1, k + 1)`.
      have hL0 : L = 0 := by
        by_contra hLne
        have h0_lt : (0 + n - L) % n < k := (hmem q0).mp h0
        have h0_eq : (0 + n - L) % n = n - L := by
          rw [Nat.zero_add]
          exact Nat.mod_eq_of_lt (show n - L < n by omega)
        have hlast_lt : (n - 1 + n - L) % n = n - 1 - L := by
          have h1 : n - 1 + n - L = (n - 1 - L) + n := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (show n - 1 - L < n by omega)]
        rw [h0_eq] at h0_lt
        exact hlast ((hmem qn).mpr (by dsimp [qn]; omega))
      subst hL0
      right
      refine ⟨n - 1, k + 1, ⟨by omega, by omega, by omega, fun q => ?_⟩, ?_⟩
      · by_cases hq : q.val = n - 1
        · have hqqn : q = qn := Fin.ext hq
          rw [hqqn, hlast_mem]
          have hmod0 : (qn.val + n - (n - 1)) % n = 0 := by
            have h1 : qn.val + n - (n - 1) = n := by dsimp [qn]; omega
            rw [h1, Nat.mod_self]
          rw [hmod0]
          exact ⟨fun _ => by omega, fun _ => h0⟩
        · rw [hnot_last_mem q hq, hmem]
          have h1 : (q.val + n - 0) % n = q.val := by
            rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt q.isLt]
          have h2 : (q.val + n - (n - 1)) % n = q.val + 1 := by
            have hadd : q.val + n - (n - 1) = q.val + 1 := by omega
            rw [hadd, Nat.mod_eq_of_lt (show q.val + 1 < n by omega)]
          rw [h1, h2]
          omega
      · unfold phiArc
        have hkZ : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
        have hn1Z : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
        rw [hkZ, hn1Z]
        exact le_of_eq (by ring)
    · -- `0 ∉ S` and `n - 1 ∈ S`: either `k = 1` (`T = ∅`) or shrinks arc to `(L, k - 1)`.
      have hL_pos : 1 ≤ L := by
        by_contra hlt
        have hL0 : L = 0 := by omega
        subst hL0
        exact h0 ((hmem q0).mpr (by simp [q0]; omega))
      have h0_ge : k ≤ n - L := by
        have hnot := mt (hmem q0).mpr h0
        have h1 : (q0.val + n - L) % n = n - L := by
          dsimp [q0]
          rw [Nat.zero_add]
          exact Nat.mod_eq_of_lt (show n - L < n by omega)
        rw [h1] at hnot
        omega
      have hlast_lt : n - 1 - L < k := by
        have hmem_qn := (hmem qn).mp hlast
        have h1 : (qn.val + n - L) % n = n - 1 - L := by
          dsimp [qn]
          have hadd : n - 1 + n - L = (n - 1 - L) + n := by omega
          rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (show n - 1 - L < n by omega)]
        rwa [h1] at hmem_qn
      have hLk : L + k = n := by omega
      by_cases hk_eq1 : k = 1
      · subst hk_eq1
        left
        apply Finset.eq_empty_of_forall_notMem
        intro q hqT
        by_cases hq : q.val = n - 1
        · have hqqn : q = qn := Fin.ext hq
          rw [hqqn] at hqT
          exact h0 (hlast_mem.mp hqT)
        · have hqS := (hmem q).mp ((hnot_last_mem q hq).mp hqT)
          have hL_eq : L = n - 1 := by omega
          subst hL_eq
          have hmod_cases : (q.val + n - (n - 1)) % n = q.val + 1 := by
            have hadd : q.val + n - (n - 1) = q.val + 1 := by omega
            rw [hadd, Nat.mod_eq_of_lt (show q.val + 1 < n by omega)]
          rw [hmod_cases] at hqS
          omega
      · right
        have hk2 : 2 ≤ k := by omega
        refine ⟨L, k - 1, ⟨hLn, by omega, by omega, fun q => ?_⟩, ?_⟩
        · by_cases hq : q.val = n - 1
          · have hqqn : q = qn := Fin.ext hq
            rw [hqqn, hlast_mem]
            have h1 : (qn.val + n - L) % n = k - 1 := by
              dsimp [qn]
              have hadd : n - 1 + n - L = (n - 1 - L) + n := by omega
              rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (show n - 1 - L < n by omega)]
              omega
            rw [h1]
            exact ⟨fun h => absurd h h0, fun h => absurd h (Nat.lt_irrefl _)⟩
          · rw [hnot_last_mem q hq, hmem]
            have hne_k1 : (q.val + n - L) % n ≠ k - 1 := by
              intro heq
              have hmod_cases : (q.val + n - L) % n =
                  if L ≤ q.val then q.val - L else q.val + n - L := by
                split_ifs with hLq
                · have hadd : q.val + n - L = (q.val - L) + n := by omega
                  rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (show q.val - L < n by omega)]
                · exact Nat.mod_eq_of_lt (show q.val + n - L < n by omega)
              rw [hmod_cases] at heq
              split_ifs at heq <;> omega
            omega
        · unfold phiArc
          have hk1Z : ((k - 1 : ℕ) : ℤ) - 1 = (k : ℤ) - 2 := by omega
          have hdiffZ : (n : ℤ) * ((k : ℤ) - 2) - L = (n : ℤ) * ((k : ℤ) - 1) - L - n := by ring
          rw [hk1Z, hdiffZ]
          omega
    · -- `0 ∉ S` and `n - 1 ∉ S`: `T = S`.
      right
      refine ⟨L, k, ⟨hLn, hk1, hkn, fun q => ?_⟩, by unfold phiArc; omega⟩
      by_cases hq : q.val = n - 1
      · have hqqn : q = qn := Fin.ext hq
        rw [hqqn, hlast_mem]
        exact ⟨fun h => absurd h h0, fun h => absurd ((hmem qn).mpr h) hlast⟩
      · rw [hnot_last_mem q hq, hmem]

private theorem cernyPreim_arc_or_empty {n : ℕ} (hn : 2 ≤ n) (w : List Bool) (q_f : Fin n) :
    cernyPreim (by omega) w {q_f} = ∅ ∨
      ∃ L k : ℕ, IsCyclicArc n (cernyPreim (by omega) w {q_f}) L k ∧
        phiArc n L k ≤ (w.length : ℤ) := by
  induction w with
  | nil =>
    right
    refine ⟨q_f.val, 1, isCyclicArc_singleton (by omega) q_f, ?_⟩
    unfold phiArc
    simp
  | cons a w ih =>
    rcases ih with hemp | ⟨L, k, harc, hphi⟩
    · left
      rw [cernyPreim, hemp]
      apply Finset.eq_empty_of_forall_notMem
      intro q hq
      simp only [mem_preimSet, Finset.notMem_empty] at hq
    · cases a with
      | false =>
        right
        obtain ⟨L', harc', hstep⟩ := cernyPreim_false_arc hn harc
        refine ⟨L', k, harc', ?_⟩
        rw [List.length_cons]
        exact le_trans hstep (by omega)
      | true =>
        rcases cernyPreim_true_arc hn harc with hemp | ⟨L', k', harc', hstep⟩
        · left; exact hemp
        · right
          refine ⟨L', k', harc', ?_⟩
          rw [List.length_cons]
          exact le_trans hstep (by omega)

/-- **Inline General Černý Lower Bound (`n ≥ 2`):** every synchronizing word of `cernyAuto n`
has length at least `(n - 1)²`. -/
theorem cernyAuto_syncWord_length_ge (n : ℕ) (hn : 2 ≤ n) {w : List Bool}
    (hw : (cernyAuto n (by omega)).IsSyncWord w) : (n - 1) ^ 2 ≤ w.length := by
  let q_f : Fin n := (cernyAuto n (by omega)).run ⟨0, by omega⟩ w
  have huniv : cernyPreim (by omega) w {q_f} = Finset.univ := by
    ext q
    simp only [mem_cernyPreim_iff, Finset.mem_singleton, Finset.mem_univ, iff_true]
    exact hw q ⟨0, by omega⟩
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hne : cernyPreim (by omega) w {q_f} ≠ ∅ := by
    rw [huniv]
    exact Finset.univ_nonempty.ne_empty
  rcases cernyPreim_arc_or_empty hn w q_f with hemp | ⟨L, k, harc, hphi⟩
  · exact absurd hemp hne
  · rcases harc with ⟨hLn, _, hkn, hmem⟩
    have hfull : k = n := by
      let q_last : Fin n := ⟨(L + n - 1) % n, Nat.mod_lt _ (by omega)⟩
      have hmem_last : (q_last.val + n - L) % n < k :=
        (hmem q_last).mp (huniv ▸ Finset.mem_univ q_last)
      have hlast_val : (q_last.val + n - L) % n = n - 1 := by
        dsimp [q_last]
        by_cases hL0 : L = 0
        · subst hL0
          simp only [Nat.zero_add, Nat.sub_zero]
          have h1 : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
          rw [h1, Nat.add_mod_right, h1]
        · have h1 : (L + n - 1) % n = L - 1 := by
            have hadd : L + n - 1 = (L - 1) + n := by omega
            rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (show L - 1 < n by omega)]
          rw [h1]
          have h2 : L - 1 + n - L = n - 1 := by omega
          rw [h2, Nat.mod_eq_of_lt (show n - 1 < n by omega)]
      rw [hlast_val] at hmem_last
      omega
    rw [hfull] at hphi
    have hZ : (((n - 1 : ℕ) : ℤ)) ^ 2 ≤ (w.length : ℤ) := by
      have hphi' : (n : ℤ) * ((n : ℤ) - 1) - (L : ℤ) ≤ (w.length : ℤ) := by
        simpa [phiArc] using hphi
      have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      have hLle : (L : ℤ) ≤ (n : ℤ) - 1 := by omega
      rw [hn1]
      nlinarith
    exact_mod_cast hZ

/-- **Exact General Černý Reset Threshold (`n ≥ 2`):** `cernyAuto n` (and hence
`mooreToDetAuto (cernyMach n hn)`) has exact reset threshold `(n - 1)²` for every `n ≥ 2`. -/
theorem cernyAuto_hasResetThreshold (n : ℕ) (hn : 2 ≤ n) :
    HasResetThreshold (cernyAuto n (by omega)) ((n - 1) ^ 2) :=
  ⟨⟨cernySyncWord n, cernyAuto_isSyncWord n hn, cernySyncWord_length n hn⟩,
    fun _ hw => cernyAuto_syncWord_length_ge n hn hw⟩

/-- `resetThreshold` equality form of the general Černý theorem for `cernyMach n` (`n ≥ 2`). -/
theorem cernyMach_resetThreshold_eq (n : ℕ) (hn : 2 ≤ n) :
    resetThreshold (mooreToDetAuto (cernyMach n hn)) = (n - 1) ^ 2 :=
  (hasResetThreshold_iff_resetThreshold.mp (cernyAuto_hasResetThreshold n hn)).2

end GeneralCernyLowerBound

/-! ## Section 3: Low-Rank Quadratic Series `B_{2n} := H(C_n)` (Repaired Corollary 3) -/

section VolkovBSeries

/-- The 3-letter `2n`-state Higgins-doubled Černý automaton `B_{2n} := H(C_n)`. -/
def volkovB (n : ℕ) (hn : 1 ≤ n) : DetAuto (Fin n ⊕ Fin n) (Option Bool) :=
  higginsAuto (cernyAuto n hn)

/-- State and alphabet cardinalities of `volkovB n`: `2n` states and `3` letters. -/
theorem volkovB_card (n : ℕ) :
    Fintype.card (Fin n ⊕ Fin n) = 2 * n ∧ Fintype.card (Option Bool) = 3 := by
  refine ⟨?_, ?_⟩
  · rw [Fintype.card_sum, Fintype.card_fin]
    ring
  · rw [Fintype.card_option, Fintype.card_bool]

/-- **Lemma 1 on `B_{2n}`:** every letter of `volkovB n` is idempotent and has exact rank `n`
(`= |Q ⊕ Q| / 2`). -/
theorem volkovB_idempotent_and_rank (n : ℕ) (hn : 1 ≤ n) :
    AllLettersIdempotent (volkovB n hn) ∧
      ∀ θ : Option Bool,
        letterRank (volkovB n hn) θ = n ∧
        2 * letterRank (volkovB n hn) θ = Fintype.card (Fin n ⊕ Fin n) := by
  refine ⟨higginsAuto_allLettersIdempotent _, fun θ => ?_⟩
  have h := higginsAuto_letterRank (cernyAuto n hn) θ
  rw [Fintype.card_fin] at h
  exact h

/-- **Repaired Corollary 3 (Exact Reset Threshold for `m = 2n ≥ 4`):** for every `n ≥ 2`,
`volkovB n` has exact reset threshold `2 * (n - 1)² = m² / 2 - 2m + 2 = 2r² - 4r + 2`. -/
theorem volkovB_hasResetThreshold (n : ℕ) (hn : 2 ≤ n) :
    HasResetThreshold (volkovB n (by omega)) (2 * (n - 1) ^ 2) ∧
      2 * (n - 1) ^ 2 = (2 * n) ^ 2 / 2 - 2 * (2 * n) + 2 ∧
      2 * (n - 1) ^ 2 = 2 * n ^ 2 - 4 * n + 2 := by
  have hQ : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact hn
  have hrt := higginsAuto_hasResetThreshold_of_two_le hQ (cernyAuto n (by omega)) ((n - 1) ^ 2)
    (cernyAuto_hasResetThreshold n hn)
  refine ⟨hrt, ?_, ?_⟩
  · have hdiv : (2 * n) ^ 2 / 2 = 2 * n ^ 2 := by
      have hmul : (2 * n) ^ 2 = 2 * (2 * n ^ 2) := by ring
      rw [hmul, Nat.mul_div_right _ (by omega)]
    rw [hdiv]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have h1 : k + 2 - 1 = k + 1 := by omega
    rw [h1]
    have hge : 2 * (2 * (k + 2)) ≤ 2 * (k + 2) ^ 2 := by nlinarith
    have halg : 2 * (k + 1) ^ 2 + 2 * (2 * (k + 2)) = 2 * (k + 2) ^ 2 + 2 := by ring
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have h1 : k + 2 - 1 = k + 1 := by omega
    rw [h1]
    have hge : 4 * (k + 2) ≤ 2 * (k + 2) ^ 2 := by nlinarith
    have halg : 2 * (k + 1) ^ 2 + 4 * (k + 2) = 2 * (k + 2) ^ 2 + 2 := by ring
    omega

/-- **Repaired Corollary 3 (`m = 2` Boundary):** at `n = 1` (`m = 2`), `rt(B_2) = 1`, falsifying
literal `m² / 2 - 2m + 2 = 0`. -/
theorem volkovB_one_boundary :
    HasResetThreshold (volkovB 1 (by omega)) 1 ∧
      resetThreshold (volkovB 1 (by omega)) ≠ (2 * 1) ^ 2 / 2 - 2 * (2 * 1) + 2 := by
  have h := higginsAuto_hasResetThreshold_of_card_one (Q := Fin 1) (Fintype.card_fin 1)
    (cernyAuto 1 (by omega))
  have hrt : resetThreshold (volkovB 1 (by omega)) = 1 :=
    (hasResetThreshold_iff_resetThreshold.mp h.2).2
  refine ⟨h.2, ?_⟩
  rw [hrt]
  decide

private theorem cernyAuto_run_false_only (n : ℕ) (hn : 1 ≤ n) :
    ∀ (w : List Bool), (∀ a ∈ w, a = false) →
      ∀ i : Fin n, ((cernyAuto n hn).run i w).val = (i.val + w.length) % n := by
  intro w
  induction w with
  | nil =>
    intro _ i
    simp [Nat.mod_eq_of_lt i.isLt]
  | cons a w ih =>
    intro ha i
    have ha0 : a = false := ha a (List.mem_cons_self ..)
    subst ha0
    rw [DetAuto.run_cons, ih (fun x hx => ha x (List.mem_cons_of_mem _ hx))]
    simp only [cernyAuto, Bool.false_eq_true, ↓reduceIte, List.length_cons]
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 w.length]

private theorem cernyAuto_run_true_only (n : ℕ) (hn : 3 ≤ n) :
    ∀ (w : List Bool), (∀ a ∈ w, a = true) →
      ∀ i : Fin n, i.val < n - 1 → (cernyAuto n (by omega)).run i w = i := by
  intro w
  induction w with
  | nil => intro _ _ _; rfl
  | cons a w ih =>
    intro ha i hi
    have ha1 : a = true := ha a (List.mem_cons_self ..)
    subst ha1
    rw [DetAuto.run_cons]
    have hstep : (cernyAuto n (by omega)).step i true = i := by
      have hne : i.val ≠ n - 1 := by omega
      simp [cernyAuto, hne]
    rw [hstep]
    exact ih (fun x hx => ha x (List.mem_cons_of_mem _ hx)) i hi

/-- **Essential-Letters Characterization of `cernyAuto n`:** for `n ≥ 2`, every reset word of
`cernyAuto n` uses both `false` and `true` iff `n ≥ 3` (since `[true]` resets `C_2`). -/
theorem cernyAuto_allLettersEssential_iff (n : ℕ) (hn : 2 ≤ n) :
    AllLettersEssential (cernyAuto n (by omega)) ↔ 3 ≤ n := by
  constructor
  · rintro ⟨_, hess⟩
    by_contra hlt
    have hn2 : n = 2 := by omega
    subst hn2
    apply hess false
    refine ⟨[true], ?_, by decide⟩
    intro s t
    fin_cases s <;> fin_cases t <;> rfl
  · intro hn3
    refine ⟨⟨cernySyncWord n, cernyAuto_isSyncWord n hn⟩, ?_⟩
    intro a ⟨w, hw, ha⟩
    cases a with
    | true =>
      have hfalse : ∀ c ∈ w, c = false := fun c hc => by
        cases c with
        | false => rfl
        | true => exact absurd hc ha
      have h01 := congrArg Fin.val (hw ⟨0, by omega⟩ ⟨1, by omega⟩)
      rw [cernyAuto_run_false_only n (by omega) w hfalse,
        cernyAuto_run_false_only n (by omega) w hfalse] at h01
      simp only [Nat.zero_add] at h01
      rw [Nat.add_comm 1 w.length, Nat.add_mod, Nat.mod_eq_of_lt (show 1 < n by omega)] at h01
      set r := w.length % n
      have hr : r < n := Nat.mod_lt _ (by omega)
      by_cases hr1 : r + 1 < n
      · rw [Nat.mod_eq_of_lt hr1] at h01
        omega
      · have hrn : r + 1 = n := by omega
        rw [hrn, Nat.mod_self] at h01
        omega
    | false =>
      have htrue : ∀ c ∈ w, c = true := fun c hc => by
        cases c with
        | false => exact absurd hc ha
        | true => rfl
      have h01 := hw ⟨0, by omega⟩ ⟨1, by omega⟩
      have h0 := cernyAuto_run_true_only n hn3 w htrue ⟨0, by omega⟩ (by simp; omega)
      have h1 := cernyAuto_run_true_only n hn3 w htrue ⟨1, by omega⟩ (by simp; omega)
      rw [h0, h1] at h01
      exact absurd (congrArg Fin.val h01) (by simp)

/-- **Repaired Corollary 3 (Exact Properness Characterization `[Volkov18-E2]`):**
`volkovB n` is a proper 3-letter synchronizing automaton iff `n ≥ 3` (`m = 2n ≥ 6`). Both
`volkovB 1` (`m = 2`, reset by `[none]`) and `volkovB 2` (`m = 4`, reset by `[none, some true]`
omitting `some false`) are NOT proper. -/
theorem volkovB_isProperSync_iff (n : ℕ) (hn : 1 ≤ n) :
    IsProperSync (volkovB n hn) ↔ 3 ≤ n := by
  by_cases hn1 : n = 1
  · subst hn1
    constructor
    · rintro ⟨_, _, hess⟩
      exfalso
      apply hess (some false)
      refine ⟨[none], ?_, by decide⟩
      intro s t
      rcases s with s | s <;> rcases t with t | t <;>
        fin_cases s <;> fin_cases t <;> rfl
    · intro h3
      omega
  · have hn2 : 2 ≤ n := by omega
    have hQ : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact hn2
    have hA : 2 ≤ Fintype.card Bool := by rw [Fintype.card_bool]
    rw [volkovB, higginsAuto_isProperSync_iff hQ hA (cernyAuto n hn)]
    exact cernyAuto_allLettersEssential_iff n hn2

/-- Concrete non-properness witness for `B_4 = volkovB 2`: `[none, some true]` resets `B_4`
without `some false`. -/
theorem volkovB_four_not_proper :
    (volkovB 2 (by omega)).IsSyncWord [none, some true] ∧
      some false ∉ ([none, some true] : List (Option Bool)) ∧
      ¬ IsProperSync (volkovB 2 (by omega)) := by
  refine ⟨?_, by decide, fun hp => absurd ((volkovB_isProperSync_iff 2 (by omega)).mp hp) (by omega)⟩
  intro s t
  rcases s with s | s <;> rcases t with t | t <;> fin_cases s <;> fin_cases t <;> rfl

/-- **Comparison with Gusev's Binary Rank Lower Bound (Section 1):** for every rank `r ≥ 2`, the
3-letter idempotent series `B_{2r}` (rank `r`) has reset threshold `2(r - 1)²` strictly exceeding
Gusev's binary rank bound `r² - r - 1`. -/
theorem volkovB_beats_gusev_rank_bound (r : ℕ) (hr : 2 ≤ r) :
    r ^ 2 - r - 1 < 2 * (r - 1) ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  have h1 : k + 2 - 1 = k + 1 := by omega
  rw [h1]
  have hsub : k + 2 + 1 ≤ (k + 2) ^ 2 := by nlinarith
  have h1' : (k + 2) ^ 2 - (k + 2) - 1 + (k + 2) + 1 = (k + 2) ^ 2 := by omega
  nlinarith

end VolkovBSeries

end PNP.Volkov18CernyExactAndLowRankTheorem
