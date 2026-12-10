/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SavickySielingFullDegSensitiveLBTheorem
import PNP.Ajtai05BooleanBPCore
import PNP.SemanticReadOnceNBPRectangleCore
import PNP.HeytingFPBinaryBridge
import PNP.NaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# `(⊕, k)` / `(∨, k)` / `(∧, k)` OBDD Hierarchy, `Type 0` Bridges & Barriers (Savický–Sieling '01)

This module completes the formalization of Section 4 of Petr Savický and Detlef Sieling,
*A Hierarchy Result for Read-Once Branching Programs with Restricted Parity Nondeterminism*,
*ECCC* TR01-017 (`https://eccc.weizmann.ac.il/report/2001/017/`), *MFCS 2000*
(`https://doi.org/10.1007/3-540-44612-5_60`), and *Theoretical Computer Science*
(`https://doi.org/10.1016/j.tcs.2005.03.016`), and anchors all models into the repository's
`Type 0` complexity-theoretic and barrier infrastructure:

1. **Layered OBDD Compiler & `Theorem 14` (`Section 1`):**
   - `layeredOBDD`: generic OBDD compiler from a clocked state machine over `Fin M` along
     any variable ordering `π : Equiv.Perm (Fin n)`.
   - `ss01_thm14_multipointer_obdd_ub`: constructive `(⊕, k + 1)`-OBDD for `fnk n k` and
     `(∨, k + 1)` / `(∧, k + 1)`-OBDDs for `gnk n k` / `!gnk n k` of size `O(n^{k + 2})`.
2. **Repaired Padding Hierarchy `Theorem 15` (`[SS-E3]`, `Section 2`):**
   - `detBPRestrictPrefix` & `detBPCastVars` (from Module 2): size-preserving variable
     projection and padding.
   - `ss01_thm15_strict_hierarchy_xor_or_and`: for every `k(n) ≤ (2 / 3) * sqrt(log₂ n)`,
     proves the strict inclusions `P-(⊕, k)-BP ⊊ P-(⊕, k + 1)-BP`, `P-(∨, k)-BP ⊊ P-(∨, k + 1)-BP`,
     and `P-(∧, k)-BP ⊊ P-(∧, k + 1)-BP` via `O(n_tilde^{k + 2}) ≤ O(2^k n^{1 + 2/k})` (`O(n^3)`
     at `k = 1`, `O(2^k n^2)` for `k ≥ 2`) against `2^{2^{Ω(sqrt(log n))}}` lower bounds.
3. **`Type 0` Anchors (`Section 3`):**
   - `syntacticROBPToBoolBP`: exact embedding into `Ajtai05BooleanBPCore.BoolBP n` (`IsReadK 1`).
   - `syntacticROBPToSemanticNBP`: epsilon-free embedding into `SemanticReadOnce.SemanticNBP n 2`
     (including `n = 0` constant-`1` / constant-`0` guards) preserving `IsSyntacticReadOnce`.
   - `evalDetBPWord_spec_and_bmDecidableInP`: uniform clocked `BinaryMachine.Program` /
     `BMDecidableInP` evaluator for arbitrary encoded `DetBP` / `SyntacticROBP` / OBDDs.
4. **Four-Barrier Synthesis & Isolated Peano Capstone (`Section 4`):**
   - `ss01_three_barriers_and_witnessing_synthesis` (Peano-free) and
     `ss01_peano_consistent_grand_barrier_capstone` (isolating `[Consistent Peano]`).
-/

set_option autoImplicit false

namespace PNP.SavickySielingOBDDHierarchyTheorem

open scoped BigOperators
open PNP.SavickySielingRestrictedBPModelCore
open PNP.SavickySielingFullDegSensitiveLBTheorem

/-! ## Section 1: Generic Layered OBDD Compiler & `Theorem 14` -/

section LayeredOBDDAndThm14

/-- Build a `DetBP n` of size `(n + 1) * M` along variable ordering `π : Equiv.Perm (Fin n)`
from initial state `init : Fin M`, transition `step : Fin n → Fin M → Bool → Fin M`, and
output predicate `out : Fin M → Bool`. -/
def layeredOBDD {n M : Nat} (hM : 0 < M) (π : Equiv.Perm (Fin n)) (init : Fin M)
    (step : Fin n → Fin M → Bool → Fin M) (out : Fin M → Bool) : DetBP n where
  nodes := List.ofFn fun idx : Fin ((n + 1) * M) =>
    let t := idx.1 / M
    let st := idx.1 % M
    if ht : t < n then
      let stFin : Fin M := ⟨st, Nat.mod_lt _ hM⟩
      .branch (π ⟨t, ht⟩) ((t + 1) * M + (step ⟨t, ht⟩ stFin false).1)
        ((t + 1) * M + (step ⟨t, ht⟩ stFin true).1)
    else
      .sink (out ⟨st, Nat.mod_lt _ hM⟩)
  start := init.1
  start_lt := by
    rw [List.length_ofFn]
    have h1 : M ≤ (n + 1) * M := Nat.le_mul_of_pos_left M (Nat.succ_pos n)
    omega
  children_lt u hu v lo hi hnd := by
    rw [List.length_ofFn] at hu
    simp only [List.getElem_ofFn] at hnd
    split_ifs at hnd with ht
    injection hnd with _ hlo hhi
    subst hlo hhi
    rw [List.length_ofFn]
    have h1 := (step ⟨u / M, ht⟩ ⟨u % M, Nat.mod_lt _ hM⟩ false).isLt
    have h2 := (step ⟨u / M, ht⟩ ⟨u % M, Nat.mod_lt _ hM⟩ true).isLt
    have hmul : (u / M + 1 + 1) * M ≤ (n + 1) * M :=
      Nat.mul_le_mul_right M (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    exact ⟨by omega, by omega⟩
  rank u := u / M
  rank_lt u hu v lo hi hnd := by
    rw [List.length_ofFn] at hu
    simp only [List.getElem_ofFn] at hnd
    split_ifs at hnd with ht
    injection hnd with _ hlo hhi
    subst hlo hhi
    have h1 := (step ⟨u / M, ht⟩ ⟨u % M, Nat.mod_lt _ hM⟩ false).isLt
    have h2 := (step ⟨u / M, ht⟩ ⟨u % M, Nat.mod_lt _ hM⟩ true).isLt
    have hd1 : ((u / M + 1) * M +
        (step ⟨u / M, ht⟩ ⟨u % M, Nat.mod_lt _ hM⟩ false).1) / M = u / M + 1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt h1, Nat.zero_add]
    have hd2 : ((u / M + 1) * M +
        (step ⟨u / M, ht⟩ ⟨u % M, Nat.mod_lt _ hM⟩ true).1) / M = u / M + 1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt h2, Nat.zero_add]
    rw [hd1, hd2]
    exact ⟨Nat.lt_succ_self _, Nat.lt_succ_self _⟩

/-- Every `layeredOBDD` is an OBDD ordered by `π` (and hence syntactically read-once). -/
theorem layeredOBDD_isOBDD {n M : Nat} (hM : 0 < M) (π : Equiv.Perm (Fin n)) (init : Fin M)
    (step : Fin n → Fin M → Bool → Fin M) (out : Fin M → Bool) :
    (layeredOBDD hM π init step out).IsOBDD π := by
  intro u hu v lo hi hnd
  have hu' : u < (n + 1) * M := by simpa [layeredOBDD] using hu
  have hnd' : (layeredOBDD hM π init step out).nodes[u] = .branch v lo hi := hnd
  simp only [layeredOBDD, List.getElem_ofFn] at hnd'
  split_ifs at hnd' with ht
  injection hnd' with hv hlo hhi
  subst hv hlo hhi
  have hchild : ∀ (b : Bool) (v' : Fin n) (lo' hi' : Nat),
      (layeredOBDD hM π init step out).nodes[((u / M + 1) * M +
          (step ⟨u / M, ht⟩ ⟨u % M, Nat.mod_lt _ hM⟩ b).1)]? =
        some (.branch v' lo' hi') →
      (π.symm (π ⟨u / M, ht⟩)).1 < (π.symm v').1 := by
    intro b v' lo' hi' hopt
    set st' := step ⟨u / M, ht⟩ ⟨u % M, Nat.mod_lt _ hM⟩ b
    have hidx_lt : (u / M + 1) * M + st'.1 < (n + 1) * M := by
      have h1 := st'.isLt
      have hmul : (u / M + 1 + 1) * M ≤ (n + 1) * M := Nat.mul_le_mul_right M (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    have hlen : (layeredOBDD hM π init step out).nodes.length = (n + 1) * M := by
      simp [layeredOBDD]
    rw [List.getElem?_eq_getElem (by rw [hlen]; exact hidx_lt)] at hopt
    injection hopt with heq
    simp only [layeredOBDD, List.getElem_ofFn] at heq
    have hdiv : ((u / M + 1) * M + st'.1) / M = u / M + 1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt st'.isLt, Nat.zero_add]
    split_ifs at heq with ht'
    injection heq with hv' _ _
    rw [← hv']
    simp only [Equiv.symm_apply_apply]
    rw [hdiv]
    exact Nat.lt_succ_self _
  exact ⟨hchild false, hchild true⟩

/-- Packaged `SyntacticROBP n` for `layeredOBDD`. -/
def layeredOBDDToROBP {n M : Nat} (hM : 0 < M) (π : Equiv.Perm (Fin n)) (init : Fin M)
    (step : Fin n → Fin M → Bool → Fin M) (out : Fin M → Bool) : SyntacticROBP n where
  toDetBP := layeredOBDD hM π init step out
  readOnce := DetBP.isReadOnce_of_isOBDD (layeredOBDD_isOBDD hM π init step out)

/-- Size of a `layeredOBDDToROBP` equals `(n + 1) * M`. -/
theorem layeredOBDDToROBP_size {n M : Nat} (hM : 0 < M) (π : Equiv.Perm (Fin n)) (init : Fin M)
    (step : Fin n → Fin M → Bool → Fin M) (out : Fin M → Bool) :
    (layeredOBDDToROBP hM π init step out).size = (n + 1) * M := by
  simp [layeredOBDDToROBP, SyntacticROBP.size, DetBP.size, layeredOBDD]

/-- Forward prefix execution trace of a layered state machine up to step `t`. -/
def layeredRunPrefix {n M : Nat} (init : Fin M) (step : Fin n → Fin M → Bool → Fin M)
    (π : Equiv.Perm (Fin n)) (x : Fin n → Bool) : Nat → Fin M
  | 0 => init
  | t + 1 =>
      if ht : t < n then step ⟨t, ht⟩ (layeredRunPrefix init step π x t) (x (π ⟨t, ht⟩))
      else layeredRunPrefix init step π x t

private theorem layeredOBDD_evalFrom {n M : Nat} (hM : 0 < M) (π : Equiv.Perm (Fin n))
    (init : Fin M) (step : Fin n → Fin M → Bool → Fin M) (out : Fin M → Bool)
    (x : Fin n → Bool) :
    ∀ (d t : Nat) (_htn : t + d = n)
      (hu : t * M + (layeredRunPrefix init step π x t).1 < (layeredOBDD hM π init step out).nodes.length),
      (layeredOBDD hM π init step out).evalFrom x
        (t * M + (layeredRunPrefix init step π x t).1) hu =
        out (layeredRunPrefix init step π x n)
  | 0, t, htn, hu => by
      have ht_eq : t = n := by omega
      subst ht_eq
      have hdiv : (t * M + (layeredRunPrefix init step π x t).1) / M = t := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM,
          Nat.div_eq_of_lt (layeredRunPrefix init step π x t).isLt, Nat.zero_add]
      have hmod : (t * M + (layeredRunPrefix init step π x t).1) % M =
          (layeredRunPrefix init step π x t).1 := by
        rw [Nat.mul_comm t M, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (layeredRunPrefix init step π x t).isLt]
      have hs : (layeredOBDD hM π init step out).nodes[
          t * M + (layeredRunPrefix init step π x t).1]'hu =
          .sink (out (layeredRunPrefix init step π x t)) := by
        simp only [layeredOBDD, List.getElem_ofFn]
        have hnot : ¬ t < t := Nat.lt_irrefl t
        rw [hdiv]
        simp only [hnot, ↓reduceDIte]
        exact congrArg (ROBPNode.sink ∘ out) (Fin.ext hmod)
      exact (layeredOBDD hM π init step out).evalFrom_sink x hu hs
  | d + 1, t, htn, hu => by
      have ht_lt : t < n := by omega
      have hdiv : (t * M + (layeredRunPrefix init step π x t).1) / M = t := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM,
          Nat.div_eq_of_lt (layeredRunPrefix init step π x t).isLt, Nat.zero_add]
      have hmod : (t * M + (layeredRunPrefix init step π x t).1) % M =
          (layeredRunPrefix init step π x t).1 := by
        rw [Nat.mul_comm t M, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (layeredRunPrefix init step π x t).isLt]
      let st := layeredRunPrefix init step π x t
      let loIdx := (t + 1) * M + (step ⟨t, ht_lt⟩ st false).1
      let hiIdx := (t + 1) * M + (step ⟨t, ht_lt⟩ st true).1
      have hbr : (layeredOBDD hM π init step out).nodes[t * M + st.1]'hu =
          .branch (π ⟨t, ht_lt⟩) loIdx hiIdx := by
        simp only [layeredOBDD, List.getElem_ofFn]
        rw [hdiv]
        simp only [ht_lt, ↓reduceDIte]
        have hst_eq : (⟨(t * M + st.1) % M, Nat.mod_lt _ hM⟩ : Fin M) = st := Fin.ext hmod
        simp only [loIdx, hiIdx, st, hst_eq]
      rw [(layeredOBDD hM π init step out).evalFrom_branch x hu hbr]
      have hsucc : layeredRunPrefix init step π x (t + 1) =
          step ⟨t, ht_lt⟩ st (x (π ⟨t, ht_lt⟩)) := by
        dsimp only [layeredRunPrefix, st]
        simp only [ht_lt, ↓reduceDIte]
      have hnxt_lt : (t + 1) * M + (layeredRunPrefix init step π x (t + 1)).1 <
          (layeredOBDD hM π init step out).nodes.length := by
        rw [show (layeredOBDD hM π init step out).nodes.length = (n + 1) * M by
          simp [layeredOBDD]]
        have h1 := (layeredRunPrefix init step π x (t + 1)).isLt
        have hmul : (t + 1 + 1) * M ≤ (n + 1) * M := Nat.mul_le_mul_right M (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
      have hih := layeredOBDD_evalFrom hM π init step out x d (t + 1) (by omega) hnxt_lt
      cases hbit : x (π ⟨t, ht_lt⟩)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have heq_idx : loIdx = (t + 1) * M + (layeredRunPrefix init step π x (t + 1)).1 := by
          rw [hsucc, hbit]
        simpa only [heq_idx] using hih
      · simp only [↓reduceIte]
        have heq_idx : hiIdx = (t + 1) * M + (layeredRunPrefix init step π x (t + 1)).1 := by
          rw [hsucc, hbit]
        simpa only [heq_idx] using hih

/-- Exact evaluation theorem for `layeredOBDDToROBP`. -/
theorem layeredOBDDToROBP_eval {n M : Nat} (hM : 0 < M) (π : Equiv.Perm (Fin n))
    (init : Fin M) (step : Fin n → Fin M → Bool → Fin M) (out : Fin M → Bool)
    (x : Fin n → Bool) :
    (layeredOBDDToROBP hM π init step out).eval x = out (layeredRunPrefix init step π x n) := by
  unfold SyntacticROBP.eval DetBP.eval layeredOBDDToROBP
  have hstart : (layeredOBDD hM π init step out).start =
      0 * M + (layeredRunPrefix init step π x 0).1 := by
    simp [layeredOBDD, layeredRunPrefix]
  have hlt : 0 * M + (layeredRunPrefix init step π x 0).1 <
      (layeredOBDD hM π init step out).nodes.length := by
    rw [← hstart]
    exact (layeredOBDD hM π init step out).start_lt
  simpa only [hstart] using
    layeredOBDD_evalFrom hM π init step out x n 0 (Nat.zero_add n) hlt

private def sectorPerm (n L : Nat) (i : Nat) (hbound : (i + 1) * L ≤ n) : Equiv.Perm (Fin n) where
  toFun t :=
    have _hm : (i + 1) * L = i * L + L := by ring
    if h1 : t.1 < L then ⟨i * L + t.1, by omega⟩
    else if h2 : t.1 < (i + 1) * L then ⟨t.1 - L, by omega⟩
    else t
  invFun v :=
    have _hm : (i + 1) * L = i * L + L := by ring
    if h1 : v.1 < i * L then ⟨v.1 + L, by omega⟩
    else if h2 : v.1 < (i + 1) * L then ⟨v.1 - i * L, by omega⟩
    else v
  left_inv t := by
    have _hm : (i + 1) * L = i * L + L := by ring
    by_cases h1 : t.1 < L
    · have h2 : ¬ i * L + t.1 < i * L := by omega
      have h3 : i * L + t.1 < (i + 1) * L := by omega
      simp only [h1, ↓reduceDIte, h2, h3]
      exact Fin.ext (by dsimp only; omega)
    · by_cases h2 : t.1 < (i + 1) * L
      · have h3 : t.1 - L < i * L := by omega
        simp only [h1, ↓reduceDIte, h2, h3]
        exact Fin.ext (by dsimp only; omega)
      · have h3 : ¬ t.1 < i * L := by omega
        simp only [h1, ↓reduceDIte, h2, h3]
  right_inv v := by
    have _hm : (i + 1) * L = i * L + L := by ring
    by_cases h1 : v.1 < i * L
    · have h2 : ¬ v.1 + L < L := by omega
      have h3 : v.1 + L < (i + 1) * L := by omega
      simp only [h1, ↓reduceDIte, h2, h3]
      exact Fin.ext (by dsimp only; omega)
    · by_cases h2 : v.1 < (i + 1) * L
      · have h3 : v.1 - i * L < L := by omega
        simp only [h1, ↓reduceDIte, h2, h3]
        exact Fin.ext (by dsimp only; omega)
      · have h3 : ¬ v.1 < L := by
          have hi : L ≤ (i + 1) * L := Nat.le_mul_of_pos_left L (Nat.succ_pos i)
          omega
        simp only [h1, ↓reduceDIte, h2, h3]

private abbrev MPOBDDState (n k s : Nat) : Type :=
  (Fin k → Fin n) × Fin (s + 1) × Bool × Bool

private noncomputable def packOBDDState (n k s : Nat) :
    MPOBDDState n k s ≃ Fin (n ^ k * ((s + 1) * (2 * 2))) :=
  (Fintype.equivFin (MPOBDDState n k s)).trans
    (finCongr (by simp [MPOBDDState, Fintype.card_fin, Fintype.card_bool]))

private theorem sector_mul_le (n k : Nat) (i : Fin (k + 1)) :
    (i.1 + 1) * (k * Nat.log 2 n * ptrBlockSize n k) ≤ n := by
  have hmul : (k + 1) * (k * Nat.log 2 n * ptrBlockSize n k) ≤ n := by
    unfold ptrBlockSize
    rw [show (k + 1) * (k * Nat.log 2 n * (n / (k * (k + 1) * Nat.log 2 n))) =
      (k * (k + 1) * Nat.log 2 n) * (n / (k * (k + 1) * Nat.log 2 n)) by ring]
    exact Nat.mul_div_le n _
  exact le_trans (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)) hmul

private def mpStepRaw (n k : Nat) (hk : 1 ≤ k) (hn : 0 < n) (isXor : Bool) (i : Fin (k + 1))
    (t : Fin n) (st : MPOBDDState n k (ptrBlockSize n k)) (bit : Bool) :
    MPOBDDState n k (ptrBlockSize n k) :=
  let ℓ := Nat.log 2 n
  let s := ptrBlockSize n k
  let L := k * ℓ * s
  let π := sectorPerm n L i.1 (sector_mul_le n k i)
  let ptr := st.1
  let cnt := st.2.1.1
  let ok := st.2.2.1
  let acc := st.2.2.2
  if t.1 < L then
    if hs_pos : 0 < s then
      if hℓ_pos : 0 < ℓ then
        let jNat := t.1 / (ℓ * s)
        let bNat := (t.1 / s) % ℓ
        let rNat := t.1 % s
        let baseCnt := if rNat = 0 then 0 else cnt
        let newCnt := min s (baseCnt + if bit then 1 else 0)
        if rNat + 1 = s then
          let maj := decide (s / 2 < newCnt)
          let ptr' : Fin k → Fin n := fun j =>
            if j.1 = jNat then
              ⟨((ptr j).1 + if maj then 2 ^ bNat else 0) % n, Nat.mod_lt _ hn⟩
            else ptr j
          (ptr', 0, ok, acc)
        else
          (ptr, ⟨newCnt, by omega⟩, ok, acc)
      else (ptr, 0, ok, acc)
    else (ptr, 0, ok, acc)
  else
    let v := π t
    let acc' :=
      if isXor then
        let parityFlip : Bool := decide ((∑ j : Fin k,
          if ptr j = v then (if bit then (1 : ZMod 2) else 0) else 0) = 1)
        Bool.xor acc parityFlip
      else
        if ∃ j : Fin k, ptr j = v then acc && bit else acc
    if hv_sec : v.1 < (k + 1) * L then
      if hs_pos : 0 < s then
        if hℓ_pos : 0 < ℓ then
          let rem := v.1 % L
          let jNat := rem / (ℓ * s)
          let bNat := (rem / s) % ℓ
          let rNat := rem % s
          let baseCnt := if rNat = 0 then 0 else cnt
          let newCnt := min s (baseCnt + if bit then 1 else 0)
          if rNat + 1 = s then
            let maj := decide (s / 2 < newCnt)
            let hj : jNat < k := by
              have hrem_lt : rem < k * (ℓ * s) := by
                have hL_pos : 0 < L := Nat.mul_pos (Nat.mul_pos hk hℓ_pos) hs_pos
                have hm : rem < L := Nat.mod_lt _ hL_pos
                simpa [L, Nat.mul_assoc] using hm
              exact Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hrem_lt)
            let expBit := Nat.testBit (ptr ⟨jNat, hj⟩).1 bNat
            let ok' := ok && (maj == expBit)
            (ptr, 0, ok', acc')
          else
            (ptr, ⟨newCnt, by omega⟩, ok, acc')
        else (ptr, 0, ok, acc')
      else (ptr, 0, ok, acc')
    else (ptr, 0, ok, acc')

private def mpOutRaw (n k : Nat) (i : Fin (k + 1)) (st : MPOBDDState n k (ptrBlockSize n k)) : Bool :=
  let L := k * Nat.log 2 n * ptrBlockSize n k
  let ptr := st.1
  let ok := st.2.2.1
  let acc := st.2.2.2
  let freeIn (sec : Nat) : Bool :=
    decide (∀ j : Fin k, ¬ (sec * L ≤ (ptr j).1 ∧ (ptr j).1 < (sec + 1) * L))
  let isSmallest := freeIn i.1 && decide (∀ i' : Fin (k + 1), i'.1 < i.1 → !freeIn i'.1)
  isSmallest && ok && acc

private theorem mpCard_pos (n k s : Nat) (hn : 0 < n) : 0 < n ^ k * ((s + 1) * (2 * 2)) :=
  Nat.mul_pos (Nat.pow_pos hn) (Nat.mul_pos (Nat.succ_pos s) (by decide))

private noncomputable def mpOBDDBranch (n k : Nat) (hk : 1 ≤ k) (hn : 0 < n) (isXor : Bool)
    (i : Fin (k + 1)) : SyntacticROBP n :=
  let s := ptrBlockSize n k
  let L := k * Nat.log 2 n * s
  let π := sectorPerm n L i.1 (sector_mul_le n k i)
  let e := packOBDDState n k s
  let initSt : MPOBDDState n k s := (fun _ => ⟨0, hn⟩, 0, true, !isXor)
  layeredOBDDToROBP (mpCard_pos n k s hn) π (e initSt)
    (fun t stIdx bit => e (mpStepRaw n k hk hn isXor i t (e.symm stIdx) bit))
    (fun stIdx => mpOutRaw n k i (e.symm stIdx))

private theorem mpOBDDBranch_size (n k : Nat) (hk : 1 ≤ k) (hn : 0 < n) (isXor : Bool)
    (i : Fin (k + 1)) :
    (mpOBDDBranch n k hk hn isXor i).size =
      (n + 1) * (n ^ k * ((ptrBlockSize n k + 1) * (2 * 2))) := by
  unfold mpOBDDBranch
  exact layeredOBDDToROBP_size (mpCard_pos n k (ptrBlockSize n k) hn) _ _ _ _

private theorem mpOBDDBranch_isOBDD (n k : Nat) (hk : 1 ≤ k) (hn : 0 < n) (isXor : Bool)
    (i : Fin (k + 1)) :
    ∃ π : Equiv.Perm (Fin n), (mpOBDDBranch n k hk hn isXor i).toDetBP.IsOBDD π := by
  refine ⟨_, layeredOBDD_isOBDD (mpCard_pos n k (ptrBlockSize n k) hn) _ _ _ _⟩

private def rawRunPrefix {n : Nat} {α : Type} (init : α) (step : Fin n → α → Bool → α)
    (π : Equiv.Perm (Fin n)) (x : Fin n → Bool) : Nat → α
  | 0 => init
  | t + 1 =>
      if ht : t < n then step ⟨t, ht⟩ (rawRunPrefix init step π x t) (x (π ⟨t, ht⟩))
      else rawRunPrefix init step π x t

private theorem layeredRunPrefix_equiv {n M : Nat} {α : Type} (e : α ≃ Fin M)
    (init : α) (step : Fin n → α → Bool → α) (π : Equiv.Perm (Fin n))
    (x : Fin n → Bool) (t : Nat) :
    e.symm (layeredRunPrefix (e init) (fun u idx b => e (step u (e.symm idx) b)) π x t) =
      rawRunPrefix init step π x t := by
  induction t with
  | zero => simp [layeredRunPrefix, rawRunPrefix]
  | succ t ih =>
      by_cases ht : t < n
      · simp [layeredRunPrefix, rawRunPrefix, ht, ih]
      · simp [layeredRunPrefix, rawRunPrefix, ht, ih]

private theorem mpOBDDBranch_eval (n k : Nat) (hk : 1 ≤ k) (hn : 0 < n) (isXor : Bool)
    (i : Fin (k + 1)) (x : Fin n → Bool) :
    (mpOBDDBranch n k hk hn isXor i).eval x =
      mpOutRaw n k i (rawRunPrefix (fun _ => ⟨0, hn⟩, 0, true, !isXor)
        (mpStepRaw n k hk hn isXor i)
        (sectorPerm n (k * Nat.log 2 n * ptrBlockSize n k) i.1 (sector_mul_le n k i)) x n) := by
  dsimp only [mpOBDDBranch]
  rw [layeredOBDDToROBP_eval]
  exact congrArg (mpOutRaw n k i) (layeredRunPrefix_equiv (packOBDDState n k (ptrBlockSize n k))
    (fun _ => ⟨0, hn⟩, 0, true, !isXor) (mpStepRaw n k hk hn isXor i) _ x n)

private theorem sum_fin_succ' {ℓ : Nat} (f : Fin (ℓ + 1) → Nat) :
    (∑ b : Fin (ℓ + 1), f b) = f 0 + ∑ b : Fin ℓ, f b.succ := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ 0)]
  congr 1
  refine Finset.sum_bij (fun x hx => ⟨x.1 - 1, by
    have hxlt := x.isLt
    have hne : x ≠ 0 := (Finset.mem_erase.mp hx).1
    have hpos : 0 < x.1 := Nat.pos_of_ne_zero fun hz => hne (Fin.ext hz)
    omega⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro x₁ hx₁ x₂ hx₂ heq
    have h1 : x₁ ≠ 0 := (Finset.mem_erase.mp hx₁).1
    have h2 : x₂ ≠ 0 := (Finset.mem_erase.mp hx₂).1
    have h1p : 0 < x₁.1 := Nat.pos_of_ne_zero fun hz => h1 (Fin.ext hz)
    have h2p : 0 < x₂.1 := Nat.pos_of_ne_zero fun hz => h2 (Fin.ext hz)
    have hv := congrArg Fin.val heq
    dsimp only at hv
    exact Fin.ext (by omega)
  · intro y _
    refine ⟨y.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero y, Finset.mem_univ _⟩,
      Fin.ext (by simp)⟩
  · intro x hx
    have h1 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    have h1p : 0 < x.1 := Nat.pos_of_ne_zero fun hz => h1 (Fin.ext hz)
    exact congrArg f (Fin.ext (by simp; omega))

private theorem sum_pow2_lt' (ℓ : Nat) : (∑ b : Fin ℓ, 2 ^ b.1) < 2 ^ ℓ := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
      rw [sum_fin_succ']
      simp only [Fin.val_zero, Nat.pow_zero, Fin.val_succ, Nat.pow_succ]
      have hmul : ∑ x : Fin ℓ, 2 ^ x.1 * 2 = (∑ x : Fin ℓ, 2 ^ x.1) * 2 :=
        (Finset.sum_mul Finset.univ (fun x : Fin ℓ => 2 ^ x.1) 2).symm
      rw [hmul]
      omega

private theorem partialPtrSum_lt_n (n : Nat) (hn : 0 < n) (p : Fin (Nat.log 2 n) → Bool) :
    (∑ b : Fin (Nat.log 2 n), if p b then 2 ^ b.1 else 0) < n := by
  have h1 : (∑ b : Fin (Nat.log 2 n), if p b then 2 ^ b.1 else 0) ≤
      ∑ b : Fin (Nat.log 2 n), 2 ^ b.1 := by
    refine Finset.sum_le_sum fun b _ => ?_
    split_ifs <;> simp
  have h2 := sum_pow2_lt' (Nat.log 2 n)
  have h3 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  omega

private theorem partialPtrSum_succ (ℓ B : Nat) (hB : B < ℓ) (g : Fin ℓ → Bool) :
    (∑ b : Fin ℓ, if b.1 < B + 1 ∧ g b then 2 ^ b.1 else 0) =
      (∑ b : Fin ℓ, if b.1 < B ∧ g b then 2 ^ b.1 else 0) +
        (if g ⟨B, hB⟩ then 2 ^ B else 0) := by
  have hsplit : ∀ b : Fin ℓ,
      (if b.1 < B + 1 ∧ g b then 2 ^ b.1 else 0) =
        (if b.1 < B ∧ g b then 2 ^ b.1 else 0) +
          if b = ⟨B, hB⟩ then (if g ⟨B, hB⟩ then 2 ^ B else 0) else 0 := by
    intro b
    by_cases heq : b = ⟨B, hB⟩
    · subst heq
      have h1 : B < B + 1 := Nat.lt_succ_self B
      have h2 : ¬ B < B := Nat.lt_irrefl B
      cases g ⟨B, hB⟩ <;> simp [h1]
    · have hne : b.1 ≠ B := fun h => heq (Fin.ext h)
      have hiff : b.1 < B + 1 ↔ b.1 < B := by omega
      simp [heq, hiff]
  rw [Finset.sum_congr rfl (fun b _ => hsplit b), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

private theorem testBit_sum_pow2 (ℓ : Nat) (f : Fin ℓ → Bool) (b : Fin ℓ) :
    Nat.testBit (∑ b' : Fin ℓ, if f b' then 2 ^ b'.1 else 0) b.1 = f b := by
  induction ℓ with
  | zero => exact Fin.elim0 b
  | succ ℓ ih =>
      rw [sum_fin_succ']
      simp only [Fin.val_zero, Nat.pow_zero, Fin.val_succ, Nat.pow_succ]
      let head := if f 0 = true then 1 else 0
      let tail := ∑ x : Fin ℓ, if f x.succ = true then 2 ^ x.1 else 0
      have htail : (∑ x : Fin ℓ, if f x.succ = true then 2 ^ x.1 * 2 else 0) = tail * 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> ring
      rw [htail]
      refine Fin.cases ?_ (fun b' => ?_) b
      · simp only [Fin.val_zero, Nat.testBit_zero]
        have hmod : (head + tail * 2) % 2 = head % 2 := by
          rw [Nat.add_comm head (tail * 2), Nat.mul_comm tail 2, Nat.mul_add_mod]
        rw [hmod]
        cases hf0 : f 0 <;> simp [head, hf0]
      · simp only [Fin.val_succ, Nat.testBit_add_one]
        have hdiv : (head + tail * 2) / 2 = tail := by
          have hlt : head < 2 := by dsimp only [head]; split_ifs <;> omega
          rw [Nat.add_comm head (tail * 2), Nat.mul_comm tail 2,
            Nat.mul_add_div (by decide), Nat.div_eq_of_lt hlt, Nat.add_zero]
        rw [hdiv]
        exact ih (fun x => f x.succ) b'

private theorem step_div_mod_lt {s ℓ t : Nat} (hs : 0 < s) (_hℓ : 0 < ℓ) (hr : t % s + 1 < s) :
    (t + 1) % s = t % s + 1 ∧ (t + 1) / s = t / s ∧
      (t + 1) / (ℓ * s) = t / (ℓ * s) ∧ ((t + 1) / s) % ℓ = (t / s) % ℓ := by
  have h1 : t + 1 = (t / s) * s + (t % s + 1) := by
    have hm := Nat.div_add_mod t s
    rw [Nat.mul_comm] at hm
    omega
  have hmod : (t + 1) % s = t % s + 1 := by
    rw [h1, Nat.mul_comm _ s, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have hdiv : (t + 1) / s = t / s := by
    rw [h1, Nat.mul_comm _ s, Nat.mul_add_div hs, Nat.div_eq_of_lt hr, Nat.add_zero]
  have hdiv2 : (t + 1) / (ℓ * s) = t / (ℓ * s) := by
    rw [Nat.mul_comm ℓ s, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv]
  have hmod2 : ((t + 1) / s) % ℓ = (t / s) % ℓ := by rw [hdiv]
  exact ⟨hmod, hdiv, hdiv2, hmod2⟩

private theorem step_div_mod_eq {s ℓ t : Nat} (hs : 0 < s) (hℓ : 0 < ℓ) (hr : t % s + 1 = s) :
    (t + 1) % s = 0 ∧ (t + 1) / s = t / s + 1 ∧
      ((t / s) % ℓ + 1 < ℓ →
        (t + 1) / (ℓ * s) = t / (ℓ * s) ∧ ((t + 1) / s) % ℓ = (t / s) % ℓ + 1) ∧
      ((t / s) % ℓ + 1 = ℓ →
        (t + 1) / (ℓ * s) = t / (ℓ * s) + 1 ∧ ((t + 1) / s) % ℓ = 0) := by
  have h1 : t + 1 = (t / s + 1) * s := by
    have hm := Nat.div_add_mod t s
    rw [Nat.mul_comm] at hm
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hmod : (t + 1) % s = 0 := by rw [h1, Nat.mul_mod_left]
  have hdiv : (t + 1) / s = t / s + 1 := by rw [h1, Nat.mul_div_left _ hs]
  refine ⟨hmod, hdiv, ?_, ?_⟩
  · intro hb
    have hq : t / s + 1 = (t / s / ℓ) * ℓ + ((t / s) % ℓ + 1) := by
      have hm := Nat.div_add_mod (t / s) ℓ
      rw [Nat.mul_comm] at hm
      omega
    have hj : (t + 1) / (ℓ * s) = t / (ℓ * s) := by
      rw [Nat.mul_comm ℓ s, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv, hq,
        Nat.mul_comm _ ℓ, Nat.mul_add_div hℓ, Nat.div_eq_of_lt hb, Nat.add_zero]
    have hbm : ((t + 1) / s) % ℓ = (t / s) % ℓ + 1 := by
      rw [hdiv, hq, Nat.mul_comm _ ℓ, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    exact ⟨hj, hbm⟩
  · intro hb
    have hq : t / s + 1 = (t / s / ℓ + 1) * ℓ := by
      have hm := Nat.div_add_mod (t / s) ℓ
      rw [Nat.mul_comm] at hm
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hj : (t + 1) / (ℓ * s) = t / (ℓ * s) + 1 := by
      rw [Nat.mul_comm ℓ s, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv, hq,
        Nat.mul_div_left _ hℓ]
    have hbm : ((t + 1) / s) % ℓ = 0 := by
      rw [hdiv, hq, Nat.mul_mod_left]
    exact ⟨hj, hbm⟩

private theorem sectorPerm_lt_L {n L i : Nat} (hb : (i + 1) * L ≤ n) {t : Nat}
    (ht : t < L) (htn : t < n) :
    (sectorPerm n L i hb ⟨t, htn⟩).1 = i * L + t := by
  change (if h1 : t < L then (⟨i * L + t, _⟩ : Fin n) else _).1 = i * L + t
  rw [dite_eq_left_of_eq_true (eq_true ht)]

private theorem subblockFin_sector_eq (n k : Nat) (_hk : 1 ≤ k) (i : Fin (k + 1)) (t : Nat)
    (hs : 0 < ptrBlockSize n k) (hℓ : 0 < Nat.log 2 n)
    (ht : t < k * Nat.log 2 n * ptrBlockSize n k) :
    let ℓ := Nat.log 2 n
    let s := ptrBlockSize n k
    let j : Fin k := ⟨t / (ℓ * s), Nat.div_lt_of_lt_mul (by
      have h1 : t < (ℓ * s) * k := by
        calc t < k * ℓ * s := ht
          _ = (ℓ * s) * k := by ring
      exact h1)⟩
    let b : Fin ℓ := ⟨(t / s) % ℓ, Nat.mod_lt _ hℓ⟩
    let r : Fin s := ⟨t % s, Nat.mod_lt _ hs⟩
    let π := sectorPerm n (k * ℓ * s) i.1 (sector_mul_le n k i)
    have htn : t < n := lt_of_lt_of_le ht (le_trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos i.1)) (sector_mul_le n k i))
    π ⟨t, htn⟩ = subblockFin n k i j b r := by
  dsimp only
  apply Fin.ext
  rw [sectorPerm_lt_L (sector_mul_le n k i) ht]
  dsimp only [subblockFin, subblockIdx]
  have h1 : (t / (Nat.log 2 n * ptrBlockSize n k)) * Nat.log 2 n +
      (t / ptrBlockSize n k) % Nat.log 2 n = t / ptrBlockSize n k := by
    rw [Nat.mul_comm (Nat.log 2 n) (ptrBlockSize n k), ← Nat.div_div_eq_div_mul,
      Nat.mul_comm _ (Nat.log 2 n), Nat.div_add_mod]
  have h2 : (t / ptrBlockSize n k) * ptrBlockSize n k + t % ptrBlockSize n k = t := by
    rw [Nat.mul_comm _ (ptrBlockSize n k)]
    exact Nat.div_add_mod _ _
  calc i.1 * (k * Nat.log 2 n * ptrBlockSize n k) + t
      = i.1 * (k * Nat.log 2 n * ptrBlockSize n k) +
          ((t / ptrBlockSize n k) * ptrBlockSize n k + t % ptrBlockSize n k) := by rw [h2]
    _ = i.1 * (k * Nat.log 2 n * ptrBlockSize n k) +
          (((t / (Nat.log 2 n * ptrBlockSize n k)) * Nat.log 2 n +
            (t / ptrBlockSize n k) % Nat.log 2 n) * ptrBlockSize n k +
            t % ptrBlockSize n k) := by rw [h1]
    _ = ((i.1 * k + t / (Nat.log 2 n * ptrBlockSize n k)) * Nat.log 2 n +
          (t / ptrBlockSize n k) % Nat.log 2 n) * ptrBlockSize n k + t % ptrBlockSize n k := by
        ring

private theorem mpStepRaw_phase1 (n k : Nat) (hk : 1 ≤ k) (hn : 0 < n) (isXor : Bool)
    (i : Fin (k + 1)) (x : Fin n → Bool)
    (hs : 0 < ptrBlockSize n k) (hℓ : 0 < Nat.log 2 n) :
    ∀ t : Nat, t ≤ k * Nat.log 2 n * ptrBlockSize n k →
      let ℓ := Nat.log 2 n
      let s := ptrBlockSize n k
      let L := k * ℓ * s
      let π := sectorPerm n L i.1 (sector_mul_le n k i)
      let st := rawRunPrefix (fun _ => ⟨0, hn⟩, 0, true, !isXor)
        (mpStepRaw n k hk hn isXor i) π x t
      st.2.2.1 = true ∧ st.2.2.2 = !isXor ∧
      (∀ (htlt : t < L), t % s ≠ 0 →
        have hj : t / (ℓ * s) < k := Nat.div_lt_of_lt_mul (by
          have h1 : t < (ℓ * s) * k := by
            calc t < k * ℓ * s := htlt
              _ = (ℓ * s) * k := by ring
          exact h1)
        st.2.1.1 = (Finset.univ.filter fun r : Fin s => r.1 < t % s ∧
          x (subblockFin n k i ⟨t / (ℓ * s), hj⟩ ⟨(t / s) % ℓ, Nat.mod_lt _ hℓ⟩ r) = true).card) ∧
      (∀ j : Fin k, (st.1 j).1 = ∑ b : Fin ℓ,
        if b.1 < (if j.1 < t / (ℓ * s) then ℓ
          else if j.1 = t / (ℓ * s) then (t / s) % ℓ else 0) ∧
          subblockMaj n k x i j b = true then 2 ^ b.1 else 0) := by
  intro t htL
  induction t with
  | zero =>
      refine ⟨rfl, rfl, fun _ hmod => False.elim (hmod (Nat.zero_mod _)), fun j => ?_⟩
      simp [rawRunPrefix, Nat.zero_div]
  | succ t ih =>
      have ht_lt : t < k * Nat.log 2 n * ptrBlockSize n k := by omega
      let ℓ := Nat.log 2 n
      let s := ptrBlockSize n k
      let L := k * ℓ * s
      let π := sectorPerm n L i.1 (sector_mul_le n k i)
      have hL_le_n : L ≤ n := by
        have hsec := sector_mul_le n k i
        have hle : L ≤ (i.1 + 1) * L := Nat.le_mul_of_pos_left L (Nat.succ_pos i.1)
        exact le_trans hle hsec
      have htn : t < n := lt_of_lt_of_le ht_lt hL_le_n
      obtain ⟨ih_ok, ih_acc, ih_cnt, ih_ptr⟩ := ih (le_of_lt ht_lt)
      set st := rawRunPrefix (fun _ => ⟨0, hn⟩, 0, true, !isXor)
        (mpStepRaw n k hk hn isXor i) π x t
      have hstep_eq : rawRunPrefix (fun _ => ⟨0, hn⟩, 0, true, !isXor)
          (mpStepRaw n k hk hn isXor i) π x (t + 1) =
          mpStepRaw n k hk hn isXor i ⟨t, htn⟩ st (x (π ⟨t, htn⟩)) := by
        simp only [rawRunPrefix, htn, ↓reduceDIte, st]
      dsimp only
      rw [hstep_eq]
      dsimp only [mpStepRaw]
      simp only [ht_lt, hs, hℓ, ↓reduceDIte, ↓reduceIte]
      have hj_lt : t / (ℓ * s) < k := Nat.div_lt_of_lt_mul (by
        calc t < k * ℓ * s := ht_lt
          _ = (ℓ * s) * k := by ring)
      let jFin : Fin k := ⟨t / (ℓ * s), hj_lt⟩
      let bFin : Fin ℓ := ⟨(t / s) % ℓ, Nat.mod_lt _ hℓ⟩
      let rFin : Fin s := ⟨t % s, Nat.mod_lt _ hs⟩
      have hpi : π ⟨t, htn⟩ = subblockFin n k i jFin bFin rFin :=
        subblockFin_sector_eq n k hk i t hs hℓ ht_lt
      let baseCnt := if t % s = 0 then 0 else st.2.1.1
      have hbase_eq : baseCnt = (Finset.univ.filter fun r : Fin s => r.1 < t % s ∧
          x (subblockFin n k i jFin bFin r) = true).card := by
        by_cases hz : t % s = 0
        · simp [baseCnt, hz]
        · simp only [baseCnt, hz, ↓reduceIte]
          exact ih_cnt ht_lt hz
      have hcard_le : (Finset.univ.filter fun r : Fin s => r.1 < t % s ∧
          x (subblockFin n k i jFin bFin r) = true).card ≤ t % s := by
        have hsub : (Finset.univ.filter fun r : Fin s => r.1 < t % s ∧
            x (subblockFin n k i jFin bFin r) = true).image Fin.val ⊆ Finset.range (t % s) := by
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨r, hr, rfl⟩
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2.1
        rw [← Finset.card_image_of_injective _ Fin.val_injective]
        exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_range])
      let newFilter := Finset.univ.filter fun r : Fin s => r.1 < t % s + 1 ∧
          x (subblockFin n k i jFin bFin r) = true
      have hnew_card : newFilter.card =
          baseCnt + (if x (subblockFin n k i jFin bFin rFin) then 1 else 0) := by
        have hr_lt : t % s < s := Nat.mod_lt _ hs
        rw [hbase_eq]
        have hdisj : ∀ r : Fin s,
            (r.1 < t % s + 1 ∧ x (subblockFin n k i jFin bFin r) = true) ↔
              (r.1 < t % s ∧ x (subblockFin n k i jFin bFin r) = true) ∨
                (r = rFin ∧ x (subblockFin n k i jFin bFin rFin) = true) := by
          intro r
          constructor
          · rintro ⟨hr1, hx⟩
            by_cases hlt : r.1 < t % s
            · exact Or.inl ⟨hlt, hx⟩
            · have heq : r = rFin := Fin.ext (by dsimp [rFin]; omega)
              subst heq
              exact Or.inr ⟨rfl, hx⟩
          · rintro (⟨hlt, hx⟩ | ⟨rfl, hx⟩)
            · exact ⟨by omega, hx⟩
            · exact ⟨Nat.lt_succ_self _, hx⟩
        have hsplit : newFilter = (Finset.univ.filter fun r : Fin s => r.1 < t % s ∧
            x (subblockFin n k i jFin bFin r) = true) ∪
            (if x (subblockFin n k i jFin bFin rFin) = true then {rFin} else ∅) := by
          ext r
          simp only [newFilter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          rw [hdisj r]
          cases x (subblockFin n k i jFin bFin rFin) <;> simp
        rw [hsplit, Finset.card_union_of_disjoint]
        · cases x (subblockFin n k i jFin bFin rFin) <;> simp
        · cases x (subblockFin n k i jFin bFin rFin)
          · simp
          · simp only [↓reduceIte, Finset.disjoint_right, Finset.mem_singleton, Finset.mem_filter,
              Finset.mem_univ, true_and, not_and]
            rintro r rfl hlt _
            exact Nat.lt_irrefl _ hlt
      have hmin_eq : min s (baseCnt + if x (π ⟨t, htn⟩) = true then 1 else 0) = newFilter.card := by
        rw [hpi, hnew_card]
        have hts : t % s < s := Nat.mod_lt _ hs
        exact min_eq_right (by split_ifs <;> omega)
      by_cases hdone : t % ptrBlockSize n k + 1 = ptrBlockSize n k
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hdone)]
        refine ⟨ih_ok, ih_acc, ?_⟩
        obtain ⟨hmod1, _hdiv1, hbranch1, hbranch2⟩ := step_div_mod_eq hs hℓ hdone
        refine ⟨fun _ hnz => False.elim (hnz hmod1), fun j => ?_⟩
        dsimp only
        have hm_eq : decide (s / 2 < min s (baseCnt + if x (π ⟨t, htn⟩) = true then 1 else 0)) =
            subblockMaj n k x i jFin bFin := by
          rw [hmin_eq]
          unfold subblockMaj
          congr 1
          have heq_f : newFilter = Finset.univ.filter fun r : Fin s =>
              x (subblockFin n k i jFin bFin r) = true := by
            ext r
            simp only [newFilter, Finset.mem_filter, Finset.mem_univ, true_and]
            have hrlt : r.1 < t % s + 1 := by rw [hdone]; exact r.isLt
            exact and_iff_right hrlt
          rw [heq_f]
        dsimp only [ℓ, s, L, π] at ih_ptr hbranch1 hbranch2 hm_eq ⊢
        by_cases hj : j.1 = t / (Nat.log 2 n * ptrBlockSize n k)
        · conv_lhs => simp only [hj, ↓reduceIte]
          rw [hm_eq]
          have hj_eq : j = jFin := Fin.ext hj
          rw [ih_ptr j, ← hj_eq]
          have hlt_j : ¬ j.1 < t / (Nat.log 2 n * ptrBlockSize n k) := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hlt_j),
            ite_eq_left_of_eq_true _ _ (eq_true hj)]
          let limPrev := (t / ptrBlockSize n k) % Nat.log 2 n
          have hsum_lt : (∑ b : Fin (Nat.log 2 n),
              if b.1 < limPrev ∧ subblockMaj n k x i j b = true then 2 ^ b.1 else 0) +
              (if subblockMaj n k x i j bFin = true then 2 ^ bFin.1 else 0) < n := by
            rw [← partialPtrSum_succ (Nat.log 2 n) limPrev bFin.isLt (subblockMaj n k x i j)]
            let p : Fin (Nat.log 2 n) → Bool := fun b =>
              decide (b.1 < limPrev + 1) && subblockMaj n k x i j b
            simpa only [p, Bool.and_eq_true, decide_eq_true_eq] using partialPtrSum_lt_n n hn p
          rw [Nat.mod_eq_of_lt hsum_lt,
            ← partialPtrSum_succ (Nat.log 2 n) limPrev bFin.isLt (subblockMaj n k x i j)]
          by_cases hlastb : (t / ptrBlockSize n k) % Nat.log 2 n + 1 < Nat.log 2 n
          · obtain ⟨hj_next, hb_next⟩ := hbranch1 hlastb
            rw [hj_next, hb_next]
            have h1 : ¬ j.1 < t / (Nat.log 2 n * ptrBlockSize n k) := by omega
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
              ite_eq_left_of_eq_true _ _ (eq_true hj)]
          · have hbeq : (t / ptrBlockSize n k) % Nat.log 2 n + 1 = Nat.log 2 n := by
              have hblt := Nat.mod_lt (t / ptrBlockSize n k) hℓ
              omega
            obtain ⟨hj_next, _hb_next⟩ := hbranch2 hbeq
            rw [hj_next]
            have h1 : j.1 < t / (Nat.log 2 n * ptrBlockSize n k) + 1 := by omega
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
            have hb_lt : b.1 < Nat.log 2 n ↔ b.1 < limPrev + 1 := by rw [hbeq]
            simp [hb_lt]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hj)]
          rw [ih_ptr j]
          by_cases hlastb : (t / ptrBlockSize n k) % Nat.log 2 n + 1 < Nat.log 2 n
          · obtain ⟨hj_next, hb_next⟩ := hbranch1 hlastb
            rw [hj_next, hb_next]
            refine Finset.sum_congr rfl fun b _ => ?_
            by_cases hjl : j.1 < t / (Nat.log 2 n * ptrBlockSize n k)
            · simp only [hjl, ↓reduceIte]
            · simp only [hjl, hj, ↓reduceIte]
          · have hbeq : (t / ptrBlockSize n k) % Nat.log 2 n + 1 = Nat.log 2 n := by
              have hblt := Nat.mod_lt (t / ptrBlockSize n k) hℓ
              omega
            obtain ⟨hj_next, hb_next⟩ := hbranch2 hbeq
            rw [hj_next, hb_next]
            refine Finset.sum_congr rfl fun b _ => ?_
            by_cases hjl : j.1 < t / (Nat.log 2 n * ptrBlockSize n k)
            · have hjl' : j.1 < t / (Nat.log 2 n * ptrBlockSize n k) + 1 := by omega
              rw [ite_eq_left_of_eq_true _ _ (eq_true hjl),
                ite_eq_left_of_eq_true _ _ (eq_true hjl')]
            · have hjl' : ¬ j.1 < t / (Nat.log 2 n * ptrBlockSize n k) + 1 := by omega
              rw [ite_eq_right_of_eq_false _ _ (eq_false hjl),
                ite_eq_right_of_eq_false _ _ (eq_false hjl'),
                ite_eq_right_of_eq_false _ _ (eq_false hj)]
              simp
      · have hr_lt : t % ptrBlockSize n k + 1 < ptrBlockSize n k := by
          have := Nat.mod_lt t hs
          omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hdone)]
        refine ⟨ih_ok, ih_acc, ?_⟩
        obtain ⟨hmod1, _, hdiv2, hmod2⟩ := step_div_mod_lt hs hℓ hr_lt
        refine ⟨fun _ _ => ?_, fun j => ?_⟩
        · dsimp only
          rw [hmin_eq]
          simp only [newFilter, hmod1]
          congr 1
          ext r
          dsimp only [jFin, bFin, ℓ, s]
          simp only [hdiv2, hmod2]
        · rw [ih_ptr j, hdiv2, hmod2]

private theorem pointerNat_zero_of_s_or_ell (n k : Nat) (x : Fin n → Bool)
    (i : Fin (k + 1)) (j : Fin k) (hzero : ptrBlockSize n k = 0 ∨ Nat.log 2 n = 0) :
    pointerNat n k x i j = 0 := by
  unfold pointerNat
  rcases hzero with hs0 | hℓ0
  · refine Finset.sum_eq_zero fun b _ => ?_
    have hm : subblockMaj n k x i j b = false := by
      unfold subblockMaj
      have hcard0 : (Finset.univ.filter fun r : Fin (ptrBlockSize n k) =>
          x (subblockFin n k i j b r) = true).card = 0 := by
        have hle := Finset.card_le_univ (Finset.univ.filter fun r : Fin (ptrBlockSize n k) =>
          x (subblockFin n k i j b r) = true)
        rw [Fintype.card_fin] at hle
        exact Nat.eq_zero_of_le_zero (by omega)
      rw [hcard0, hs0]
      decide
    simp [hm]
  · simp [hℓ0]

private theorem mpStepRaw_at_L (n k : Nat) (hk : 1 ≤ k) (hn : 0 < n) (isXor : Bool)
    (i : Fin (k + 1)) (x : Fin n → Bool) :
    let ℓ := Nat.log 2 n
    let s := ptrBlockSize n k
    let L := k * ℓ * s
    let π := sectorPerm n L i.1 (sector_mul_le n k i)
    let st := rawRunPrefix (fun _ => ⟨0, hn⟩, 0, true, !isXor)
      (mpStepRaw n k hk hn isXor i) π x L
    st.1 = (fun j => pointer n k hn x i j) ∧ st.2.2.1 = true ∧ st.2.2.2 = !isXor := by
  by_cases hsℓ : 0 < ptrBlockSize n k ∧ 0 < Nat.log 2 n
  · obtain ⟨hs, hℓ⟩ := hsℓ
    have hp := mpStepRaw_phase1 n k hk hn isXor i x hs hℓ
      (k * Nat.log 2 n * ptrBlockSize n k) (le_refl _)
    rcases hp with ⟨hok, hacc, _, hptr⟩
    refine ⟨funext fun j => Fin.ext ?_, hok, hacc⟩
    rw [hptr j]
    have hdiv : (k * Nat.log 2 n * ptrBlockSize n k) / (Nat.log 2 n * ptrBlockSize n k) = k := by
      rw [Nat.mul_assoc]
      exact Nat.mul_div_left k (Nat.mul_pos hℓ hs)
    rw [hdiv]
    unfold pointer pointerNat
    dsimp only
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [j.isLt]
  · have hzero : ptrBlockSize n k = 0 ∨ Nat.log 2 n = 0 := by omega
    have hL : k * Nat.log 2 n * ptrBlockSize n k = 0 := by
      rcases hzero with h | h <;> simp [h]
    simp only [hL, rawRunPrefix]
    refine ⟨funext fun j => Fin.ext ?_, trivial, trivial⟩
    dsimp only [pointer]
    exact (pointerNat_zero_of_s_or_ell n k x i j hzero).symm

private theorem mpStepRaw_phase2_ptr (n k : Nat) (hk : 1 ≤ k) (hn : 0 < n) (isXor : Bool)
    (i : Fin (k + 1)) (x : Fin n → Bool) :
    ∀ d : Nat,
      let ℓ := Nat.log 2 n
      let s := ptrBlockSize n k
      let L := k * ℓ * s
      let π := sectorPerm n L i.1 (sector_mul_le n k i)
      (rawRunPrefix (fun _ => ⟨0, hn⟩, 0, true, !isXor)
        (mpStepRaw n k hk hn isXor i) π x (L + d)).1 =
        fun j => pointer n k hn x i j := by
  intro d
  dsimp only
  induction d with
  | zero => exact (mpStepRaw_at_L n k hk hn isXor i x).1
  | succ d ih =>
      let ℓ := Nat.log 2 n
      let s := ptrBlockSize n k
      let L := k * ℓ * s
      let π := sectorPerm n L i.1 (sector_mul_le n k i)
      by_cases ht : L + d < n
      · have hnot : ¬ L + d < L := by omega
        have hstep : rawRunPrefix (fun _ => ⟨0, hn⟩, 0, true, !isXor)
            (mpStepRaw n k hk hn isXor i) π x (L + (d + 1)) =
            mpStepRaw n k hk hn isXor i ⟨L + d, ht⟩
              (rawRunPrefix (fun _ => ⟨0, hn⟩, 0, true, !isXor)
                (mpStepRaw n k hk hn isXor i) π x (L + d))
              (x (π ⟨L + d, ht⟩)) := by
          rw [← Nat.add_assoc]
          simp only [rawRunPrefix, ht, ↓reduceDIte]
        dsimp only [ℓ, s, L, π] at hstep
        rw [hstep]
        dsimp only [mpStepRaw]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
        split_ifs <;> exact ih
      · have hstep : rawRunPrefix (fun _ => ⟨0, hn⟩, 0, true, !isXor)
            (mpStepRaw n k hk hn isXor i) π x (L + (d + 1)) =
            rawRunPrefix (fun _ => ⟨0, hn⟩, 0, true, !isXor)
              (mpStepRaw n k hk hn isXor i) π x (L + d) := by
          rw [← Nat.add_assoc]
          simp only [rawRunPrefix, ht, ↓reduceDIte]
        dsimp only [ℓ, s, L, π] at hstep
        rw [hstep]
        exact ih

private theorem zmod2_xor_decide (a b : ZMod 2) :
    Bool.xor (decide (a = 1)) (decide (b = 1)) = decide (a + b = 1) := by
  fin_cases a <;> fin_cases b <;> decide

private theorem mpStepRaw_phase2_acc_val (n k : Nat) (hk : 1 ≤ k) (hn : 0 < n) (isXor : Bool)
    (i : Fin (k + 1)) (t : Fin n) (st : MPOBDDState n k (ptrBlockSize n k)) (bit : Bool)
    (hnot : ¬ t.1 < k * Nat.log 2 n * ptrBlockSize n k) :
    (mpStepRaw n k hk hn isXor i t st bit).2.2.2 =
      let L := k * Nat.log 2 n * ptrBlockSize n k
      let v := sectorPerm n L i.1 (sector_mul_le n k i) t
      if isXor then
        Bool.xor st.2.2.2 (decide ((∑ j : Fin k,
          if st.1 j = v then (if bit then (1 : ZMod 2) else 0) else 0) = 1))
      else if ∃ j : Fin k, st.1 j = v then st.2.2.2 && bit else st.2.2.2 := by
  dsimp only [mpStepRaw]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  split_ifs <;> rfl

private theorem mpStepRaw_phase2_acc (n k : Nat) (hk : 1 ≤ k) (hn : 0 < n) (isXor : Bool)
    (i : Fin (k + 1)) (x : Fin n → Bool)
    (hfree : ∀ j : Fin k,
      let ℓ := Nat.log 2 n
      let s := ptrBlockSize n k
      let L := k * ℓ * s
      let π := sectorPerm n L i.1 (sector_mul_le n k i)
      L ≤ (π.symm (pointer n k hn x i j)).1) :
    ∀ d : Nat, k * Nat.log 2 n * ptrBlockSize n k + d ≤ n →
      let ℓ := Nat.log 2 n
      let s := ptrBlockSize n k
      let L := k * ℓ * s
      let π := sectorPerm n L i.1 (sector_mul_le n k i)
      let st := rawRunPrefix (fun _ => ⟨0, hn⟩, 0, true, !isXor)
        (mpStepRaw n k hk hn isXor i) π x (L + d)
      st.2.2.2 =
        if isXor then
          decide ((∑ j : Fin k, if (π.symm (pointer n k hn x i j)).1 < L + d
            then (if x (pointer n k hn x i j) then (1 : ZMod 2) else 0) else 0) = 1)
        else
          decide (∀ j : Fin k, (π.symm (pointer n k hn x i j)).1 < L + d →
            x (pointer n k hn x i j) = true) := by
  intro d hd
  dsimp only
  induction d with
  | zero =>
      simp only [Nat.add_zero, (mpStepRaw_at_L n k hk hn isXor i x).2.2]
      cases isXor
      · have hnone : ∀ j : Fin k, ¬ ((sectorPerm n (k * Nat.log 2 n * ptrBlockSize n k) i.1
            (sector_mul_le n k i)).symm (pointer n k hn x i j)).1 <
            k * Nat.log 2 n * ptrBlockSize n k := fun j hlt => by
          have h := hfree j
          omega
        simp [hnone]
      · have hsum : (∑ j : Fin k, if ((sectorPerm n (k * Nat.log 2 n * ptrBlockSize n k) i.1
            (sector_mul_le n k i)).symm (pointer n k hn x i j)).1 <
            k * Nat.log 2 n * ptrBlockSize n k
            then (if x (pointer n k hn x i j) = true then (1 : ZMod 2) else 0) else 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have h := hfree j
          have hnot : ¬ ((sectorPerm n (k * Nat.log 2 n * ptrBlockSize n k) i.1
              (sector_mul_le n k i)).symm (pointer n k hn x i j)).1 <
              k * Nat.log 2 n * ptrBlockSize n k := by omega
          simp [hnot]
        simp [hsum]
  | succ d ih =>
      let ℓ := Nat.log 2 n
      let s := ptrBlockSize n k
      let L := k * ℓ * s
      let π := sectorPerm n L i.1 (sector_mul_le n k i)
      have htn : L + d < n := by
        change k * Nat.log 2 n * ptrBlockSize n k + d < n
        omega
      have hnot : ¬ L + d < L := by omega
      have ih' := ih (by omega)
      let st := rawRunPrefix (fun _ => ⟨0, hn⟩, 0, true, !isXor)
        (mpStepRaw n k hk hn isXor i) π x (L + d)
      have hptr : st.1 = fun j => pointer n k hn x i j := mpStepRaw_phase2_ptr n k hk hn isXor i x d
      have hstep : rawRunPrefix (fun _ => ⟨0, hn⟩, 0, true, !isXor)
          (mpStepRaw n k hk hn isXor i) π x (L + (d + 1)) =
          mpStepRaw n k hk hn isXor i ⟨L + d, htn⟩ st (x (π ⟨L + d, htn⟩)) := by
        rw [← Nat.add_assoc]
        simp only [rawRunPrefix, htn, ↓reduceDIte, st]
      dsimp only [ℓ, s, L, π, st] at hstep hptr ih' ⊢
      rw [hstep, mpStepRaw_phase2_acc_val n k hk hn isXor i ⟨L + d, htn⟩ _ _ hnot]
      dsimp only
      rw [hptr, ih']
      have hpi_iff : ∀ j : Fin k,
          pointer n k hn x i j = π ⟨L + d, htn⟩ ↔
            (π.symm (pointer n k hn x i j)).1 = L + d := by
        intro j
        constructor
        · intro heq; rw [heq, Equiv.symm_apply_apply]
        · intro heq
          have hfin : π.symm (pointer n k hn x i j) = ⟨L + d, htn⟩ := Fin.ext heq
          exact (Equiv.symm_apply_eq π).mp hfin
      cases isXor
      · simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp only [ℓ, s, L, π] at hpi_iff ⊢
        by_cases hex : ∃ j : Fin k, pointer n k hn x i j = π ⟨L + d, htn⟩
        · dsimp only [ℓ, s, L, π] at hex
          rw [ite_eq_left_of_eq_true _ _ (eq_true hex)]
          have hbool : ∀ a b : Bool, a = b ↔ (a = true ↔ b = true) := fun a b => by
            cases a <;> cases b <;> decide
          rw [hbool]
          simp only [decide_eq_true_eq]
          constructor
          · intro h
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            intro j hj_lt
            by_cases hj_eq : (π.symm (pointer n k hn x i j)).1 = L + d
            · dsimp only [ℓ, s, L, π] at hj_eq
              rw [(hpi_iff j).mpr hj_eq]; exact h.2
            · dsimp only [ℓ, s, L, π] at hj_eq
              exact h.1 j (by omega)
          · intro h
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            rcases hex with ⟨j0, hj0⟩
            refine ⟨fun j hj_lt => h j (by omega), ?_⟩
            rw [← hj0]
            exact h j0 (by rw [(hpi_iff j0).mp hj0]; omega)
        · dsimp only [ℓ, s, L, π] at hex
          rw [ite_eq_right_of_eq_false _ _ (eq_false hex)]
          congr 1
          apply propext
          constructor
          · intro h j hj_lt
            have hne : ((sectorPerm n (k * Nat.log 2 n * ptrBlockSize n k) i.1
                (sector_mul_le n k i)).symm (pointer n k hn x i j)).1 ≠
                k * Nat.log 2 n * ptrBlockSize n k + d := fun heq =>
              hex ⟨j, (hpi_iff j).mpr heq⟩
            exact h j (by omega)
          · intro h j hj_lt
            exact h j (by omega)
      · simp only [↓reduceIte]
        rw [zmod2_xor_decide]
        congr 1
        rw [← Finset.sum_add_distrib]
        refine congrArg (fun q => q = 1) (Finset.sum_congr rfl fun j _ => ?_)
        dsimp only [ℓ, s, L, π] at hpi_iff ⊢
        have hlt_or : ((π.symm (pointer n k hn x i j)).1 < L + (d + 1)) ↔
            ((π.symm (pointer n k hn x i j)).1 < L + d ∨ pointer n k hn x i j = π ⟨L + d, htn⟩) := by
          dsimp only [ℓ, s, L, π]
          rw [hpi_iff j]
          omega
        have hdisj : ¬ ((π.symm (pointer n k hn x i j)).1 < L + d ∧
            pointer n k hn x i j = π ⟨L + d, htn⟩) := by
          dsimp only [ℓ, s, L, π]
          rintro ⟨hlt, heq⟩
          rw [(hpi_iff j).mp heq] at hlt
          omega
        dsimp only [ℓ, s, L, π] at hlt_or hdisj
        by_cases hj1 : ((sectorPerm n (k * Nat.log 2 n * ptrBlockSize n k) i.1
            (sector_mul_le n k i)).symm (pointer n k hn x i j)).1 <
            k * Nat.log 2 n * ptrBlockSize n k + d
        · have hj2 : ¬ pointer n k hn x i j =
              sectorPerm n (k * Nat.log 2 n * ptrBlockSize n k) i.1 (sector_mul_le n k i)
                ⟨k * Nat.log 2 n * ptrBlockSize n k + d, htn⟩ := fun h => hdisj ⟨hj1, h⟩
          have hj3 : ((sectorPerm n (k * Nat.log 2 n * ptrBlockSize n k) i.1
              (sector_mul_le n k i)).symm (pointer n k hn x i j)).1 <
              k * Nat.log 2 n * ptrBlockSize n k + (d + 1) := hlt_or.mpr (Or.inl hj1)
          rw [ite_eq_left_of_eq_true _ _ (eq_true hj1),
            ite_eq_right_of_eq_false _ _ (eq_false hj2),
            ite_eq_left_of_eq_true _ _ (eq_true hj3), add_zero]
        · by_cases hj2 : pointer n k hn x i j =
              sectorPerm n (k * Nat.log 2 n * ptrBlockSize n k) i.1 (sector_mul_le n k i)
                ⟨k * Nat.log 2 n * ptrBlockSize n k + d, htn⟩
          · have hj3 : ((sectorPerm n (k * Nat.log 2 n * ptrBlockSize n k) i.1
                (sector_mul_le n k i)).symm (pointer n k hn x i j)).1 <
                k * Nat.log 2 n * ptrBlockSize n k + (d + 1) := hlt_or.mpr (Or.inr hj2)
            rw [ite_eq_right_of_eq_false _ _ (eq_false hj1),
              ite_eq_left_of_eq_true _ _ (eq_true hj2),
              ite_eq_left_of_eq_true _ _ (eq_true hj3), zero_add, hj2]
          · have hj3 : ¬ ((sectorPerm n (k * Nat.log 2 n * ptrBlockSize n k) i.1
                (sector_mul_le n k i)).symm (pointer n k hn x i j)).1 <
                k * Nat.log 2 n * ptrBlockSize n k + (d + 1) := by
              rw [hlt_or]; rintro (h | h) <;> contradiction
            rw [ite_eq_right_of_eq_false _ _ (eq_false hj1),
              ite_eq_right_of_eq_false _ _ (eq_false hj2),
              ite_eq_right_of_eq_false _ _ (eq_false hj3), add_zero]

private theorem sectorPerm_mod_L {n L i : Nat} (hb : (i + 1) * L ≤ n) (_hL : 0 < L) (t : Fin n) :
    (sectorPerm n L i hb t).1 % L = t.1 % L := by
  change (if h1 : t.1 < L then (⟨i * L + t.1, _⟩ : Fin n)
    else if h2 : t.1 < (i + 1) * L then ⟨t.1 - L, _⟩ else t).1 % L = t.1 % L
  by_cases h1 : t.1 < L
  · rw [dite_eq_left_of_eq_true (eq_true h1)]
    dsimp only
    rw [Nat.mul_comm i L, Nat.mul_add_mod]
  · rw [dite_eq_right_of_eq_false (eq_false h1)]
    by_cases h2 : t.1 < (i + 1) * L
    · rw [dite_eq_left_of_eq_true (eq_true h2)]
      dsimp only
      have hsub : t.1 = (t.1 - L) + 1 * L := by omega
      conv_rhs => rw [hsub, Nat.add_mul_mod_self_right]
    · rw [dite_eq_right_of_eq_false (eq_false h2)]

private theorem sectorPerm_phase2_ge {n L : Nat} {k : Nat} (i : Fin (k + 1))
    (hb : (i.1 + 1) * L ≤ n) {t : Nat} (htk : (k + 1) * L ≤ t) (htn : t < n) :
    (k + 1) * L ≤ (sectorPerm n L i.1 hb ⟨t, htn⟩).1 := by
  have hiL : (i.1 + 1) * L ≤ (k + 1) * L := Nat.mul_le_mul_right L i.isLt
  have hL_le : L ≤ (i.1 + 1) * L := Nat.le_mul_of_pos_left L (Nat.succ_pos i.1)
  have h1 : ¬ t < L := by omega
  have h2 : ¬ t < (i.1 + 1) * L := by omega
  change (if h1' : t < L then (⟨i.1 * L + t, _⟩ : Fin n)
    else if h2' : t < (i.1 + 1) * L then ⟨t - L, _⟩ else ⟨t, htn⟩).1 ≥ (k + 1) * L
  rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
  exact htk

private theorem sectorPerm_phase2_sector {n L : Nat} {k : Nat} (i : Fin (k + 1))
    (hL : 0 < L) (hb : (i.1 + 1) * L ≤ n) {t : Nat} (htL : L ≤ t) (htk : t < (k + 1) * L)
    (htn : t < n) :
    let v := sectorPerm n L i.1 hb ⟨t, htn⟩
    v.1 < (k + 1) * L ∧ v.1 / L < k + 1 ∧ v.1 / L ≠ i.1 := by
  have h1 : ¬ t < L := by omega
  by_cases h2 : t < (i.1 + 1) * L
  · have hv : (sectorPerm n L i.1 hb ⟨t, htn⟩).1 = t - L := by
      change (if h1' : t < L then (⟨i.1 * L + t, _⟩ : Fin n)
        else if h2' : t < (i.1 + 1) * L then ⟨t - L, _⟩ else ⟨t, htn⟩).1 = t - L
      rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2)]
    dsimp only
    rw [hv]
    have hm : (i.1 + 1) * L = i.1 * L + L := by ring
    have hlt_iL : t - L < i.1 * L := by omega
    have hdiv_lt : (t - L) / L < i.1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt_iL)
    have hlt_kL : t - L < (k + 1) * L := lt_of_lt_of_le hlt_iL (Nat.mul_le_mul_right L (by omega))
    exact ⟨hlt_kL, lt_trans hdiv_lt i.isLt, Nat.ne_of_lt hdiv_lt⟩
  · have hv : (sectorPerm n L i.1 hb ⟨t, htn⟩).1 = t := by
      change (if h1' : t < L then (⟨i.1 * L + t, _⟩ : Fin n)
        else if h2' : t < (i.1 + 1) * L then ⟨t - L, _⟩ else ⟨t, htn⟩).1 = t
      rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
    dsimp only
    rw [hv]
    have hdiv_lt : t / L < k + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact htk)
    have hge_i1 : i.1 + 1 ≤ t / L := (Nat.le_div_iff_mul_le hL).mpr (Nat.not_lt.mp h2)
    exact ⟨htk, hdiv_lt, by omega⟩

private theorem sectorPerm_phase2_next_block {n k ℓ s : Nat} (hk : 1 ≤ k) (hℓ : 0 < ℓ)
    (hs : 0 < s) (i : Fin (k + 1)) (hb : (i.1 + 1) * (k * ℓ * s) ≤ n) {t : Nat}
    (htL : k * ℓ * s ≤ t) (htk : t < (k + 1) * (k * ℓ * s)) (hr : t % s + 1 < s)
    (htn : t < n) (ht1n : t + 1 < n) :
    let L := k * ℓ * s
    t + 1 < (k + 1) * L ∧
      (t + 1) % s = t % s + 1 ∧
      (t + 1) % L = t % L + 1 ∧
      (t + 1) % L / (ℓ * s) = t % L / (ℓ * s) ∧
      ((t + 1) % L / s) % ℓ = (t % L / s) % ℓ ∧
      (sectorPerm n L i.1 hb ⟨t + 1, ht1n⟩).1 / L =
        (sectorPerm n L i.1 hb ⟨t, htn⟩).1 / L := by
  let L := k * ℓ * s
  have hL_pos : 0 < L := Nat.mul_pos (Nat.mul_pos hk hℓ) hs
  have hmod_next : (t + 1) % s = t % s + 1 := (step_div_mod_lt hs hℓ hr).1
  have hdvd_s_L : s ∣ L := ⟨k * ℓ, by dsimp [L]; ring⟩
  have htk1 : t + 1 < (k + 1) * L := by
    by_contra hge
    have htk' : t < (k + 1) * L := htk
    have heq : t + 1 = (k + 1) * L := by omega
    have h0 : (t + 1) % s = 0 := by
      rw [heq, show (k + 1) * L = ((k + 1) * (k * ℓ)) * s by dsimp [L]; ring, Nat.mul_mod_left]
    omega
  have hmod_s_rem : (t % L) % s = t % s := Nat.mod_mod_of_dvd t hdvd_s_L
  have hrem1_lt : t % L + 1 < L := by
    have hlt := Nat.mod_lt t hL_pos
    by_contra hge
    have heq : t % L + 1 = L := by omega
    have h0 : (t % L + 1) % s = 0 := by
      rw [heq, show L = (k * ℓ) * s by dsimp [L], Nat.mul_mod_left]
    have h1 : (t % L + 1) % s = t % s + 1 := by
      have hm := Nat.div_add_mod (t % L) s
      have hq : t % L + 1 = (t % L / s) * s + (t % s + 1) := by rw [Nat.mul_comm] at hm; omega
      rw [hq, Nat.mul_comm _ s, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    omega
  have hrem_succ : (t + 1) % L = t % L + 1 := by
    have hm := Nat.div_add_mod t L
    have h1 : t + 1 = (t / L) * L + (t % L + 1) := by rw [Nat.mul_comm] at hm; omega
    rw [h1, Nat.mul_comm _ L, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem1_lt]
  have hdiv_succ : (t + 1) / L = t / L := by
    have hm := Nat.div_add_mod t L
    have h1 : t + 1 = (t / L) * L + (t % L + 1) := by rw [Nat.mul_comm] at hm; omega
    rw [h1, Nat.mul_comm _ L, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt hrem1_lt, Nat.add_zero]
  have hrem_mod_lt : (t % L) % s + 1 < s := by rw [hmod_s_rem]; exact hr
  obtain ⟨_, _, hj_eq, hb_eq⟩ := step_div_mod_lt hs hℓ hrem_mod_lt
  have hsec_eq : (sectorPerm n L i.1 hb ⟨t + 1, ht1n⟩).1 / L =
      (sectorPerm n L i.1 hb ⟨t, htn⟩).1 / L := by
    have h1t : ¬ t < L := by omega
    have h1t1 : ¬ t + 1 < L := by omega
    have hne_iL : t + 1 ≠ (i.1 + 1) * L := by
      intro heq
      have h0 : (t + 1) % s = 0 := by
        rw [heq, show (i.1 + 1) * L = ((i.1 + 1) * (k * ℓ)) * s by dsimp [L]; ring, Nat.mul_mod_left]
      omega
    by_cases h2t : t < (i.1 + 1) * L
    · have h2t1 : t + 1 < (i.1 + 1) * L := by omega
      have hv1 : (sectorPerm n L i.1 hb ⟨t + 1, ht1n⟩).1 = t + 1 - L := by
        change (if a : t + 1 < L then (⟨i.1 * L + (t + 1), _⟩ : Fin n)
          else if b : t + 1 < (i.1 + 1) * L then ⟨t + 1 - L, _⟩ else ⟨t + 1, ht1n⟩).1 = t + 1 - L
        rw [dite_eq_right_of_eq_false (eq_false h1t1), dite_eq_left_of_eq_true (eq_true h2t1)]
      have hv0 : (sectorPerm n L i.1 hb ⟨t, htn⟩).1 = t - L := by
        change (if a : t < L then (⟨i.1 * L + t, _⟩ : Fin n)
          else if b : t < (i.1 + 1) * L then ⟨t - L, _⟩ else ⟨t, htn⟩).1 = t - L
        rw [dite_eq_right_of_eq_false (eq_false h1t), dite_eq_left_of_eq_true (eq_true h2t)]
      rw [hv1, hv0]
      have hsub1 : t + 1 - L = (t - L) + 1 := by omega
      have hmod_sub : (t - L) % L = t % L := by
        have hsub : t = (t - L) + 1 * L := by omega
        conv_rhs => rw [hsub, Nat.add_mul_mod_self_right]
      have hm_sub := Nat.div_add_mod (t - L) L
      have h1a : t - L + 1 = ((t - L) / L) * L + (t % L + 1) := by
        rw [Nat.mul_comm] at hm_sub; omega
      rw [hsub1, h1a, Nat.mul_comm _ L, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt hrem1_lt,
        Nat.add_zero]
    · have h2t1 : ¬ t + 1 < (i.1 + 1) * L := by omega
      have hv1 : (sectorPerm n L i.1 hb ⟨t + 1, ht1n⟩).1 = t + 1 := by
        change (if a : t + 1 < L then (⟨i.1 * L + (t + 1), _⟩ : Fin n)
          else if b : t + 1 < (i.1 + 1) * L then ⟨t + 1 - L, _⟩ else ⟨t + 1, ht1n⟩).1 = t + 1
        rw [dite_eq_right_of_eq_false (eq_false h1t1), dite_eq_right_of_eq_false (eq_false h2t1)]
      have hv0 : (sectorPerm n L i.1 hb ⟨t, htn⟩).1 = t := by
        change (if a : t < L then (⟨i.1 * L + t, _⟩ : Fin n)
          else if b : t < (i.1 + 1) * L then ⟨t - L, _⟩ else ⟨t, htn⟩).1 = t
        rw [dite_eq_right_of_eq_false (eq_false h1t), dite_eq_right_of_eq_false (eq_false h2t)]
      rw [hv1, hv0, hdiv_succ]
  refine ⟨htk1, hmod_next, hrem_succ, ?_, ?_, hsec_eq⟩
  · rw [hrem_succ]; exact hj_eq
  · rw [hrem_succ]; exact hb_eq

private theorem subblockFin_sector_phase2_eq (n k : Nat) (hk : 1 ≤ k) (i : Fin (k + 1))
    (hs : 0 < ptrBlockSize n k) (hℓ : 0 < Nat.log 2 n) {t : Nat}
    (htL : k * Nat.log 2 n * ptrBlockSize n k ≤ t)
    (htk : t < (k + 1) * (k * Nat.log 2 n * ptrBlockSize n k)) (htn : t < n) :
    let ℓ := Nat.log 2 n
    let s := ptrBlockSize n k
    let L := k * ℓ * s
    let π := sectorPerm n L i.1 (sector_mul_le n k i)
    let v := π ⟨t, htn⟩
    have hL : 0 < L := Nat.mul_pos (Nat.mul_pos hk hℓ) hs
    have hsec : v.1 / L < k + 1 :=
      (sectorPerm_phase2_sector i hL (sector_mul_le n k i) htL htk htn).2.1
    have hj : (t % L) / (ℓ * s) < k := Nat.div_lt_of_lt_mul (by
      have h1 := Nat.mod_lt t hL
      calc t % L < L := h1
        _ = (ℓ * s) * k := by dsimp [L]; ring)
    π ⟨t, htn⟩ = subblockFin n k ⟨v.1 / L, hsec⟩ ⟨(t % L) / (ℓ * s), hj⟩
      ⟨((t % L) / s) % ℓ, Nat.mod_lt _ hℓ⟩ ⟨t % s, Nat.mod_lt _ hs⟩ := by
  dsimp only
  apply Fin.ext
  let ℓ := Nat.log 2 n
  let s := ptrBlockSize n k
  let L := k * ℓ * s
  have hL : 0 < L := Nat.mul_pos (Nat.mul_pos hk hℓ) hs
  have hv_mod : (sectorPerm n L i.1 (sector_mul_le n k i) ⟨t, htn⟩).1 % L = t % L :=
    sectorPerm_mod_L (sector_mul_le n k i) hL ⟨t, htn⟩
  have h1 : (sectorPerm n L i.1 (sector_mul_le n k i) ⟨t, htn⟩).1 =
      ((sectorPerm n L i.1 (sector_mul_le n k i) ⟨t, htn⟩).1 / L) * L + t % L := by
    have hm := Nat.div_add_mod (sectorPerm n L i.1 (sector_mul_le n k i) ⟨t, htn⟩).1 L
    rw [Nat.mul_comm, hv_mod] at hm
    exact hm.symm
  have h2 : (t % L / (ℓ * s)) * ℓ + (t % L / s) % ℓ = t % L / s := by
    rw [Nat.mul_comm ℓ s, ← Nat.div_div_eq_div_mul, Nat.mul_comm _ ℓ, Nat.div_add_mod]
  have h3 : (t % L / s) * s + t % s = t % L := by
    have hdvd : s ∣ L := ⟨k * ℓ, by dsimp [L]; ring⟩
    rw [← Nat.mod_mod_of_dvd t hdvd, Nat.mul_comm _ s]
    exact Nat.div_add_mod (t % L) s
  dsimp only [subblockFin, subblockIdx]
  conv_lhs => rw [h1]
  calc ((sectorPerm n L i.1 (sector_mul_le n k i) ⟨t, htn⟩).1 / L) * L + t % L
      = ((sectorPerm n L i.1 (sector_mul_le n k i) ⟨t, htn⟩).1 / L) * L +
          ((t % L / s) * s + t % s) := by rw [h3]
    _ = ((sectorPerm n L i.1 (sector_mul_le n k i) ⟨t, htn⟩).1 / L) * (k * ℓ * s) +
          (((t % L / (ℓ * s)) * ℓ + (t % L / s) % ℓ) * s + t % s) := by rw [h2]
    _ = (((sectorPerm n L i.1 (sector_mul_le n k i) ⟨t, htn⟩).1 / L * k +
          t % L / (ℓ * s)) * ℓ + (t % L / s) % ℓ) * s + t % s := by ring

private theorem mpStepRaw_phase2_of_ge_sec (n k : Nat) (hk : 1 ≤ k) (hn : 0 < n) (isXor : Bool)
    (i : Fin (k + 1)) (t : Fin n) (st : MPOBDDState n k (ptrBlockSize n k)) (bit : Bool)
    (hnot : ¬ t.1 < k * Nat.log 2 n * ptrBlockSize n k)
    (hge : (k + 1) * (k * Nat.log 2 n * ptrBlockSize n k) ≤
      (sectorPerm n (k * Nat.log 2 n * ptrBlockSize n k) i.1 (sector_mul_le n k i) t).1) :
    (mpStepRaw n k hk hn isXor i t st bit).2.2.1 = st.2.2.1 := by
  have hv : ¬ (sectorPerm n (k * Nat.log 2 n * ptrBlockSize n k) i.1
      (sector_mul_le n k i) t).1 < (k + 1) * (k * Nat.log 2 n * ptrBlockSize n k) := by omega
  dsimp only [mpStepRaw]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), dite_eq_right_of_eq_false (eq_false hv)]

private theorem mpStepRaw_phase2_step_lt (n k : Nat) (hk : 1 ≤ k) (hn : 0 < n) (isXor : Bool)
    (i : Fin (k + 1)) (t : Fin n) (st : MPOBDDState n k (ptrBlockSize n k)) (bit : Bool)
    (hs : 0 < ptrBlockSize n k) (hℓ : 0 < Nat.log 2 n)
    (hnot : ¬ t.1 < k * Nat.log 2 n * ptrBlockSize n k)
    (hv : (sectorPerm n (k * Nat.log 2 n * ptrBlockSize n k) i.1
      (sector_mul_le n k i) t).1 < (k + 1) * (k * Nat.log 2 n * ptrBlockSize n k))
    (hr : (sectorPerm n (k * Nat.log 2 n * ptrBlockSize n k) i.1 (sector_mul_le n k i) t).1 %
      (k * Nat.log 2 n * ptrBlockSize n k) % ptrBlockSize n k + 1 ≠ ptrBlockSize n k) :
    let L := k * Nat.log 2 n * ptrBlockSize n k
    let s := ptrBlockSize n k
    let rem := (sectorPerm n L i.1 (sector_mul_le n k i) t).1 % L
    (mpStepRaw n k hk hn isXor i t st bit).2.1.1 =
      min s ((if rem % s = 0 then 0 else st.2.1.1) + if bit then 1 else 0) ∧
    (mpStepRaw n k hk hn isXor i t st bit).2.2.1 = st.2.2.1 := by
  dsimp only [mpStepRaw]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), dite_eq_left_of_eq_true (eq_true hv),
    dite_eq_left_of_eq_true (eq_true hs), dite_eq_left_of_eq_true (eq_true hℓ)]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hr)]
  exact ⟨rfl, rfl⟩

private theorem mpStepRaw_phase2_step_eq (n k : Nat) (hk : 1 ≤ k) (hn : 0 < n) (isXor : Bool)
    (i : Fin (k + 1)) (t : Fin n) (st : MPOBDDState n k (ptrBlockSize n k)) (bit : Bool)
    (hs : 0 < ptrBlockSize n k) (hℓ : 0 < Nat.log 2 n)
    (hnot : ¬ t.1 < k * Nat.log 2 n * ptrBlockSize n k)
    (hv : (sectorPerm n (k * Nat.log 2 n * ptrBlockSize n k) i.1
      (sector_mul_le n k i) t).1 < (k + 1) * (k * Nat.log 2 n * ptrBlockSize n k))
    (hr : (sectorPerm n (k * Nat.log 2 n * ptrBlockSize n k) i.1 (sector_mul_le n k i) t).1 %
      (k * Nat.log 2 n * ptrBlockSize n k) % ptrBlockSize n k + 1 = ptrBlockSize n k) :
    let ℓ := Nat.log 2 n
    let s := ptrBlockSize n k
    let L := k * ℓ * s
    let rem := (sectorPerm n L i.1 (sector_mul_le n k i) t).1 % L
    let jNat := rem / (ℓ * s)
    let bNat := (rem / s) % ℓ
    let rNat := rem % s
    have hj : jNat < k := Nat.div_lt_of_lt_mul (by
      have hL : 0 < L := Nat.mul_pos (Nat.mul_pos hk hℓ) hs
      have hm : rem < L := Nat.mod_lt _ hL
      calc rem < L := hm
        _ = (ℓ * s) * k := by dsimp [L]; ring)
    (mpStepRaw n k hk hn isXor i t st bit).2.2.1 =
      (st.2.2.1 &&
        (decide (s / 2 < min s ((if rNat = 0 then 0 else st.2.1.1) + if bit then 1 else 0)) ==
          Nat.testBit (st.1 ⟨jNat, hj⟩).1 bNat)) := by
  dsimp only [mpStepRaw]
  simp only [ite_eq_right_of_eq_false _ _ (eq_false hnot), hv, hs, hℓ, ↓reduceDIte]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hr)]

private theorem mpStepRaw_phase2_ok (n k : Nat) (hk : 1 ≤ k) (hn : 0 < n) (isXor : Bool)
    (i : Fin (k + 1)) (x : Fin n → Bool)
    (hs : 0 < ptrBlockSize n k) (hℓ : 0 < Nat.log 2 n) :
    ∀ d : Nat, k * Nat.log 2 n * ptrBlockSize n k + d ≤ n →
      let ℓ := Nat.log 2 n
      let s := ptrBlockSize n k
      let L := k * ℓ * s
      let π := sectorPerm n L i.1 (sector_mul_le n k i)
      let st := rawRunPrefix (fun _ => ⟨0, hn⟩, 0, true, !isXor)
        (mpStepRaw n k hk hn isXor i) π x (L + d)
      (∀ (htk : L + d < (k + 1) * L) (htn : L + d < n), (L + d) % s ≠ 0 →
        have hL : 0 < L := Nat.mul_pos (Nat.mul_pos hk hℓ) hs
        have hsec : (π ⟨L + d, htn⟩).1 / L < k + 1 :=
          (sectorPerm_phase2_sector i hL (sector_mul_le n k i) (Nat.le_add_right L d) htk htn).2.1
        have hj : ((L + d) % L) / (ℓ * s) < k := Nat.div_lt_of_lt_mul (by
          have hm : (L + d) % L < L := Nat.mod_lt _ hL
          calc (L + d) % L < L := hm
            _ = (ℓ * s) * k := by dsimp [L]; ring)
        st.2.1.1 = (Finset.univ.filter fun r : Fin s => r.1 < (L + d) % s ∧
          x (subblockFin n k ⟨(π ⟨L + d, htn⟩).1 / L, hsec⟩
            ⟨((L + d) % L) / (ℓ * s), hj⟩ ⟨(((L + d) % L) / s) % ℓ, Nat.mod_lt _ hℓ⟩ r) = true).card) ∧
      (st.2.2.1 = true ↔
        ∀ (t' : Nat) (ht' : t' < n) (htL' : L ≤ t') (_ht_lt : t' < L + d)
          (htk' : t' < (k + 1) * L) (_hr' : t' % s + 1 = s),
          have hL : 0 < L := Nat.mul_pos (Nat.mul_pos hk hℓ) hs
          have hsec : (π ⟨t', ht'⟩).1 / L < k + 1 :=
            (sectorPerm_phase2_sector i hL (sector_mul_le n k i) htL' htk' ht').2.1
          have hj : (t' % L) / (ℓ * s) < k := Nat.div_lt_of_lt_mul (by
            have hm : t' % L < L := Nat.mod_lt _ hL
            calc t' % L < L := hm
              _ = (ℓ * s) * k := by dsimp [L]; ring)
          subblockMaj n k x ⟨(π ⟨t', ht'⟩).1 / L, hsec⟩ ⟨(t' % L) / (ℓ * s), hj⟩
            ⟨((t' % L) / s) % ℓ, Nat.mod_lt _ hℓ⟩ =
          subblockMaj n k x i ⟨(t' % L) / (ℓ * s), hj⟩ ⟨((t' % L) / s) % ℓ, Nat.mod_lt _ hℓ⟩) := by
  intro d hd
  dsimp only
  induction d with
  | zero =>
      refine ⟨fun _ _ hnz => ?_, ?_⟩
      · rw [Nat.add_zero] at hnz
        have h0 : (k * Nat.log 2 n * ptrBlockSize n k) % ptrBlockSize n k = 0 := by
          rw [Nat.mul_mod_left]
        exact False.elim (hnz h0)
      · have hL_ok : (rawRunPrefix (fun _ => ⟨0, hn⟩, 0, true, !isXor)
            (mpStepRaw n k hk hn isXor i)
            (sectorPerm n (k * Nat.log 2 n * ptrBlockSize n k) i.1 (sector_mul_le n k i))
            x (k * Nat.log 2 n * ptrBlockSize n k + 0)).2.2.1 = true :=
          (mpStepRaw_at_L n k hk hn isXor i x).2.1
        rw [hL_ok]
        simp only [true_iff]
        intro t' _ hle hlt
        omega
  | succ d ih =>
      let ℓ := Nat.log 2 n
      let s := ptrBlockSize n k
      let L := k * ℓ * s
      let π := sectorPerm n L i.1 (sector_mul_le n k i)
      have hL : 0 < L := Nat.mul_pos (Nat.mul_pos hk hℓ) hs
      have htn : L + d < n := by
        change k * Nat.log 2 n * ptrBlockSize n k + d < n
        omega
      have hnot : ¬ L + d < L := by omega
      obtain ⟨ih_cnt, ih_ok⟩ := ih (by omega)
      set st := rawRunPrefix (fun _ => ⟨0, hn⟩, 0, true, !isXor)
        (mpStepRaw n k hk hn isXor i) π x (L + d)
      have hptr : st.1 = fun j => pointer n k hn x i j := mpStepRaw_phase2_ptr n k hk hn isXor i x d
      have hstep : rawRunPrefix (fun _ => ⟨0, hn⟩, 0, true, !isXor)
          (mpStepRaw n k hk hn isXor i) π x (L + (d + 1)) =
          mpStepRaw n k hk hn isXor i ⟨L + d, htn⟩ st (x (π ⟨L + d, htn⟩)) := by
        rw [← Nat.add_assoc]
        simp only [rawRunPrefix, htn, ↓reduceDIte, st]
      by_cases htk : L + d < (k + 1) * L
      · obtain ⟨hv_lt, hsec_lt, _⟩ :=
          sectorPerm_phase2_sector i hL (sector_mul_le n k i) (Nat.le_add_right L d) htk htn
        have hv_mod : (π ⟨L + d, htn⟩).1 % L = (L + d) % L :=
          sectorPerm_mod_L (sector_mul_le n k i) hL ⟨L + d, htn⟩
        have hdvd_s_L : s ∣ L := ⟨k * ℓ, by dsimp [L]; ring⟩
        have hrem_mod : ((L + d) % L) % s = (L + d) % s := Nat.mod_mod_of_dvd (L + d) hdvd_s_L
        have hsecFin_lt : (π ⟨L + d, htn⟩).1 / L < k + 1 := hsec_lt
        let secFin : Fin (k + 1) := ⟨(π ⟨L + d, htn⟩).1 / L, hsecFin_lt⟩
        have hj_lt : ((L + d) % L) / (ℓ * s) < k := Nat.div_lt_of_lt_mul (by
          have hm : (L + d) % L < L := Nat.mod_lt _ hL
          calc (L + d) % L < L := hm
            _ = (ℓ * s) * k := by dsimp [L]; ring)
        let jFin : Fin k := ⟨((L + d) % L) / (ℓ * s), hj_lt⟩
        let bFin : Fin ℓ := ⟨(((L + d) % L) / s) % ℓ, Nat.mod_lt _ hℓ⟩
        let rFin : Fin s := ⟨(L + d) % s, Nat.mod_lt _ hs⟩
        have hpi : π ⟨L + d, htn⟩ = subblockFin n k secFin jFin bFin rFin :=
          subblockFin_sector_phase2_eq n k hk i hs hℓ (Nat.le_add_right L d) htk htn
        let baseCnt := if (L + d) % s = 0 then 0 else st.2.1.1
        have hbase_eq : baseCnt = (Finset.univ.filter fun r : Fin s => r.1 < (L + d) % s ∧
            x (subblockFin n k secFin jFin bFin r) = true).card := by
          by_cases hz : (L + d) % s = 0
          · simp [baseCnt, hz]
          · simp only [baseCnt, hz, ↓reduceIte]
            exact ih_cnt htk htn hz
        have hcard_le : (Finset.univ.filter fun r : Fin s => r.1 < (L + d) % s ∧
            x (subblockFin n k secFin jFin bFin r) = true).card ≤ (L + d) % s := by
          have hsub : (Finset.univ.filter fun r : Fin s => r.1 < (L + d) % s ∧
              x (subblockFin n k secFin jFin bFin r) = true).image Fin.val ⊆
              Finset.range ((L + d) % s) := by
            intro v hv
            rcases Finset.mem_image.mp hv with ⟨r, hr, rfl⟩
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2.1
          rw [← Finset.card_image_of_injective _ Fin.val_injective]
          exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_range])
        let newFilter := Finset.univ.filter fun r : Fin s => r.1 < (L + d) % s + 1 ∧
            x (subblockFin n k secFin jFin bFin r) = true
        have hnew_card : newFilter.card =
            baseCnt + (if x (subblockFin n k secFin jFin bFin rFin) then 1 else 0) := by
          have hr_lt : (L + d) % s < s := Nat.mod_lt _ hs
          rw [hbase_eq]
          have hdisj : ∀ r : Fin s,
              (r.1 < (L + d) % s + 1 ∧ x (subblockFin n k secFin jFin bFin r) = true) ↔
                (r.1 < (L + d) % s ∧ x (subblockFin n k secFin jFin bFin r) = true) ∨
                  (r = rFin ∧ x (subblockFin n k secFin jFin bFin rFin) = true) := by
            intro r
            constructor
            · rintro ⟨hr1, hx⟩
              by_cases hlt : r.1 < (L + d) % s
              · exact Or.inl ⟨hlt, hx⟩
              · have heq : r = rFin := Fin.ext (by dsimp [rFin]; omega)
                subst heq
                exact Or.inr ⟨rfl, hx⟩
            · rintro (⟨hlt, hx⟩ | ⟨rfl, hx⟩)
              · exact ⟨by omega, hx⟩
              · exact ⟨Nat.lt_succ_self _, hx⟩
          have hsplit : newFilter = (Finset.univ.filter fun r : Fin s => r.1 < (L + d) % s ∧
              x (subblockFin n k secFin jFin bFin r) = true) ∪
              (if x (subblockFin n k secFin jFin bFin rFin) = true then {rFin} else ∅) := by
            ext r
            simp only [newFilter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
            rw [hdisj r]
            cases x (subblockFin n k secFin jFin bFin rFin) <;> simp
          rw [hsplit, Finset.card_union_of_disjoint]
          · cases x (subblockFin n k secFin jFin bFin rFin) <;> simp
          · cases x (subblockFin n k secFin jFin bFin rFin)
            · simp
            · simp only [↓reduceIte, Finset.disjoint_right, Finset.mem_singleton, Finset.mem_filter,
                Finset.mem_univ, true_and, not_and]
              rintro r rfl hlt _
              exact Nat.lt_irrefl _ hlt
        have hmin_eq : min s (baseCnt + if x (π ⟨L + d, htn⟩) = true then 1 else 0) =
            newFilter.card := by
          rw [hpi, hnew_card]
          have hts : (L + d) % s < s := Nat.mod_lt _ hs
          exact min_eq_right (by split_ifs <;> omega)
        by_cases hdone : (L + d) % s + 1 = s
        · have hdone_v : (π ⟨L + d, htn⟩).1 % L % s + 1 = s := by
            rw [hv_mod, hrem_mod]; exact hdone
          have hm_mod : ((L + (d + 1)) % s) = 0 := by
            rw [← Nat.add_assoc]
            exact (step_div_mod_eq hs hℓ hdone).1
          constructor
          · intro _ _ hnz
            exact False.elim (hnz hm_mod)
          · dsimp only [ℓ, s, L, π, st] at hstep hnot hv_lt hdone_v ⊢
            rw [hstep, mpStepRaw_phase2_step_eq n k hk hn isXor i ⟨L + d, htn⟩ _ _
              hs hℓ hnot hv_lt hdone_v]
            rw [hptr]
            have hmaj_eq : decide (s / 2 < min s ((if (π ⟨L + d, htn⟩).1 % L % s = 0 then 0
                else st.2.1.1) + if x (π ⟨L + d, htn⟩) = true then 1 else 0)) =
                subblockMaj n k x secFin jFin bFin := by
              have hmod_v : (π ⟨L + d, htn⟩).1 % L % s = (L + d) % s := by rw [hv_mod, hrem_mod]
              dsimp only [ℓ, s, L, π] at hmod_v
              rw [hmod_v]
              change decide (s / 2 < min s (baseCnt + if x (π ⟨L + d, htn⟩) = true then 1 else 0)) = _
              rw [hmin_eq]
              unfold subblockMaj
              have hfilter_eq : newFilter = Finset.univ.filter fun r : Fin s =>
                  x (subblockFin n k secFin jFin bFin r) = true := by
                ext r
                simp only [newFilter, Finset.mem_filter, Finset.mem_univ, true_and]
                have hrlt : r.1 < (L + d) % s + 1 := by rw [hdone]; exact r.isLt
                exact and_iff_right hrlt
              rw [hfilter_eq]
            have hexp_eq : Nat.testBit (pointer n k hn x i
                ⟨(π ⟨L + d, htn⟩).1 % L / (ℓ * s), Nat.div_lt_of_lt_mul (by
                  have hm : (π ⟨L + d, htn⟩).1 % L < L := Nat.mod_lt _ hL
                  calc (π ⟨L + d, htn⟩).1 % L < L := hm
                    _ = (ℓ * s) * k := by dsimp [L]; ring)⟩).1
                ((π ⟨L + d, htn⟩).1 % L / s % ℓ) = subblockMaj n k x i jFin bFin := by
              have hbit := testBit_sum_pow2 ℓ (subblockMaj n k x i jFin) bFin
              have hj_eq : (⟨(π ⟨L + d, htn⟩).1 % L / (ℓ * s), Nat.div_lt_of_lt_mul (by
                  have hm : (π ⟨L + d, htn⟩).1 % L < L := Nat.mod_lt _ hL
                  calc (π ⟨L + d, htn⟩).1 % L < L := hm
                    _ = (ℓ * s) * k := by dsimp [L]; ring)⟩ : Fin k) = jFin := by
                apply Fin.ext; dsimp only [jFin, ℓ, s, L, π]; rw [hv_mod]
              have hb_eq : ((π ⟨L + d, htn⟩).1 % L / s) % ℓ = bFin.1 := by
                dsimp only [bFin, ℓ, s, L, π]; rw [hv_mod]
              rw [hj_eq, hb_eq]
              exact hbit
            dsimp only [ℓ, s, L, π] at hmaj_eq hexp_eq ⊢
            rw [hmaj_eq, hexp_eq]
            simp only [Bool.and_eq_true, beq_iff_eq]
            rw [ih_ok]
            constructor
            · intro ⟨hall, hcur⟩ t' ht' htL' ht_lt htk' hr'
              dsimp only [ℓ, s, L, π, secFin, jFin, bFin] at hcur ⊢
              by_cases heq : t' = k * Nat.log 2 n * ptrBlockSize n k + d
              · subst heq
                exact hcur
              · exact hall t' ht' htL' (by omega) htk' hr'
            · intro hall
              dsimp only [ℓ, s, L, π, secFin, jFin, bFin] at hall ⊢
              refine ⟨fun t' ht' htL' ht_lt htk' hr' =>
                hall t' ht' htL' (by omega) htk' hr', ?_⟩
              dsimp only [ℓ, s, L] at htk
              exact hall (k * Nat.log 2 n * ptrBlockSize n k + d) htn
                (Nat.le_add_right _ d) (by omega) htk hdone
        · have hdone_v : (π ⟨L + d, htn⟩).1 % L % s + 1 ≠ s := by
            rw [hv_mod, hrem_mod]; exact hdone
          have hstep_res := mpStepRaw_phase2_step_lt n k hk hn isXor i ⟨L + d, htn⟩ st
            (x (π ⟨L + d, htn⟩)) hs hℓ hnot hv_lt hdone_v
          constructor
          · intro htk1 ht1n _
            have hr_lt : (L + d) % s + 1 < s := by
              have hmod := Nat.mod_lt (L + d) hs
              dsimp only [ℓ, s, L] at hdone hmod ⊢
              omega
            obtain ⟨_, hmod_next, hrem_succ, hj_eq, hb_eq, hsec_eq⟩ :=
              sectorPerm_phase2_next_block hk hℓ hs i (sector_mul_le n k i)
                (Nat.le_add_right L d) htk hr_lt htn ht1n
            rw [hstep, hstep_res.1]
            have hmod_v : (π ⟨L + d, htn⟩).1 % L % s = (L + d) % s := by rw [hv_mod, hrem_mod]
            dsimp only [ℓ, s, L, π] at hmod_v hstep_res ⊢
            rw [hmod_v]
            change min s (baseCnt + if x (π ⟨L + d, htn⟩) = true then 1 else 0) = _
            rw [hmin_eq]
            dsimp only [newFilter]
            congr 1
            ext r
            dsimp only [ℓ, s, L, π] at hmod_next hsec_eq hj_eq hb_eq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← Nat.add_assoc, hmod_next]
            have hsub_eq : subblockFin n k secFin jFin bFin r =
                subblockFin n k ⟨(π ⟨L + d + 1, ht1n⟩).1 / L,
                  (sectorPerm_phase2_sector i hL (sector_mul_le n k i)
                    (Nat.le_add_right L (d + 1)) htk1 ht1n).2.1⟩
                  ⟨((L + d + 1) % L) / (ℓ * s), Nat.div_lt_of_lt_mul (by
                    have hm : (L + d + 1) % L < L := Nat.mod_lt _ hL
                    calc (L + d + 1) % L < L := hm
                      _ = (ℓ * s) * k := by dsimp [L]; ring)⟩
                  ⟨(((L + d + 1) % L) / s) % ℓ, Nat.mod_lt _ hℓ⟩ r := by
              apply Fin.ext
              dsimp only [subblockFin, subblockIdx, secFin, jFin, bFin, ℓ, s, L, π]
              rw [hsec_eq, hj_eq, hb_eq]
            dsimp only [ℓ, s, L, π] at hsub_eq
            rw [hsub_eq]
          · rw [hstep, hstep_res.2, ih_ok]
            constructor
            · intro hall t' ht' htL' ht_lt htk' hr'
              have hne : t' ≠ L + d := fun heq => by subst heq; exact hdone hr'
              dsimp only [ℓ, s, L] at hne
              exact hall t' ht' htL' (by omega) htk' hr'
            · intro hall t' ht' htL' ht_lt htk' hr'
              exact hall t' ht' htL' (by omega) htk' hr'
      · have hge_tk : (k + 1) * L ≤ L + d := by omega
        dsimp only [ℓ, s, L] at hge_tk
        have hv_ge : (k + 1) * L ≤ (π ⟨L + d, htn⟩).1 :=
          sectorPerm_phase2_ge i (sector_mul_le n k i) hge_tk htn
        constructor
        · intro htk1 _ _
          omega
        · rw [hstep, mpStepRaw_phase2_of_ge_sec n k hk hn isXor i ⟨L + d, htn⟩ st _ hnot hv_ge,
            ih_ok]
          constructor
          · intro hall t' ht' htL' ht_lt htk' hr'
            exact hall t' ht' htL' (by omega) htk' hr'
          · intro hall t' ht' htL' ht_lt htk' hr'
            exact hall t' ht' htL' (by omega) htk' hr'

private theorem mpStepRaw_final_ok (n k : Nat) (hk : 1 ≤ k) (hn : 0 < n) (isXor : Bool)
    (i : Fin (k + 1)) (x : Fin n → Bool) :
    let L := k * Nat.log 2 n * ptrBlockSize n k
    let π := sectorPerm n L i.1 (sector_mul_le n k i)
    (rawRunPrefix (fun _ => ⟨0, hn⟩, 0, true, !isXor)
      (mpStepRaw n k hk hn isXor i) π x n).2.2.1 = allPointersAgree n k x := by
  by_cases hsℓ : 0 < ptrBlockSize n k ∧ 0 < Nat.log 2 n
  · obtain ⟨hs, hℓ⟩ := hsℓ
    let ℓ := Nat.log 2 n
    let s := ptrBlockSize n k
    let L := k * ℓ * s
    let π := sectorPerm n L i.1 (sector_mul_le n k i)
    have hL : 0 < L := Nat.mul_pos (Nat.mul_pos hk hℓ) hs
    have hL_le_n : L ≤ n := le_trans (Nat.le_mul_of_pos_left L (Nat.succ_pos i.1))
      (sector_mul_le n k i)
    have hok := (mpStepRaw_phase2_ok n k hk hn isXor i x hs hℓ (n - L) (by
      dsimp only [ℓ, s, L] at hL_le_n ⊢; omega)).2
    have hLn : L + (n - L) = n := by dsimp only [ℓ, s, L] at hL_le_n ⊢; omega
    dsimp only at hok
    rw [hLn] at hok
    have hagree_iff : (∀ (t' : Nat) (ht' : t' < n) (htL' : L ≤ t') (_ht_lt : t' < n)
        (htk' : t' < (k + 1) * L) (_hr' : t' % s + 1 = s),
        have hsec : (π ⟨t', ht'⟩).1 / L < k + 1 :=
          (sectorPerm_phase2_sector i hL (sector_mul_le n k i) htL' htk' ht').2.1
        have hj : (t' % L) / (ℓ * s) < k := Nat.div_lt_of_lt_mul (by
          have hm : t' % L < L := Nat.mod_lt _ hL
          calc t' % L < L := hm
            _ = (ℓ * s) * k := by dsimp [L]; ring)
        subblockMaj n k x ⟨(π ⟨t', ht'⟩).1 / L, hsec⟩ ⟨(t' % L) / (ℓ * s), hj⟩
          ⟨((t' % L) / s) % ℓ, Nat.mod_lt _ hℓ⟩ =
        subblockMaj n k x i ⟨(t' % L) / (ℓ * s), hj⟩ ⟨((t' % L) / s) % ℓ, Nat.mod_lt _ hℓ⟩) ↔
        allPointersAgree n k x = true := by
      constructor
      · intro hall
        unfold allPointersAgree
        rw [decide_eq_true_eq]
        have hpt_eq : ∀ (i' : Fin (k + 1)) (j : Fin k), pointerNat n k x i' j = pointerNat n k x i j := by
          intro i' j
          by_cases hii' : i' = i
          · subst hii'; rfl
          · unfold pointerNat
            refine Finset.sum_congr rfl fun b _ => ?_
            have hm_eq : subblockMaj n k x i' j b = subblockMaj n k x i j b := by
              let base := if i'.1 < i.1 then (i'.1 + 1) * L else i'.1 * L
              let rem := (j.1 * ℓ + b.1) * s + (s - 1)
              have hrem_lt : rem < L := by
                have h1 : j.1 * ℓ + b.1 < k * ℓ := by
                  have := j.isLt; have := b.isLt
                  nlinarith
                have h2 : (j.1 * ℓ + b.1 + 1) * s ≤ L :=
                  Nat.mul_le_mul_right s (by omega)
                dsimp [rem, L]
                rw [Nat.add_mul, Nat.one_mul] at h2
                omega
              let t' := base + rem
              have ht'L : L ≤ t' := by
                dsimp [t', base]
                by_cases hlt : i'.1 < i.1
                · simp only [hlt, ↓reduceIte]
                  exact le_trans (Nat.le_mul_of_pos_left L (Nat.succ_pos i'.1)) (Nat.le_add_right _ _)
                · simp only [hlt, ↓reduceIte]
                  have hi_lt : i.1 < i'.1 := by
                    have : i'.1 ≠ i.1 := fun h => hii' (Fin.ext h)
                    omega
                  exact le_trans (Nat.le_mul_of_pos_left L (by omega : 0 < i'.1))
                    (Nat.le_add_right _ _)
              have ht'kL : t' < (k + 1) * L := by
                dsimp [t', base]
                by_cases hlt : i'.1 < i.1
                · simp only [hlt, ↓reduceIte]
                  have hle : (i'.1 + 1 + 1) * L ≤ (k + 1) * L := Nat.mul_le_mul_right L (by omega)
                  rw [Nat.add_mul, Nat.one_mul] at hle
                  omega
                · simp only [hlt, ↓reduceIte]
                  have hle : (i'.1 + 1) * L ≤ (k + 1) * L := Nat.mul_le_mul_right L i'.isLt
                  rw [Nat.add_mul, Nat.one_mul] at hle
                  omega
              have hkL_le_n : (k + 1) * L ≤ n := by
                simpa [L, ℓ, s, Nat.mul_assoc] using sector_mul_le n k ⟨k, Nat.lt_succ_self k⟩
              have ht'n : t' < n := lt_of_lt_of_le ht'kL hkL_le_n
              have hrem_eq : t' % L = rem := by
                have hbase_eq : base = (if i'.1 < i.1 then i'.1 + 1 else i'.1) * L := by
                  dsimp [base]; split_ifs <;> ring
                dsimp [t']
                rw [hbase_eq, Nat.mul_comm _ L, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
              have hr_mod : t' % s + 1 = s := by
                have hdvd : s ∣ L := ⟨k * ℓ, by dsimp [L]; ring⟩
                rw [← Nat.mod_mod_of_dvd t' hdvd, hrem_eq]
                dsimp [rem]
                rw [Nat.mul_comm _ s, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
                omega
              have hspec := hall t' ht'n ht'L ht'n ht'kL hr_mod
              have hsec_eq : (⟨(π ⟨t', ht'n⟩).1 / L,
                  (sectorPerm_phase2_sector i hL (sector_mul_le n k i) ht'L ht'kL ht'n).2.1⟩ : Fin (k + 1)) =
                  i' := by
                apply Fin.ext
                dsimp only
                by_cases hlt : i'.1 < i.1
                · have h1 : ¬ t' < L := by omega
                  have h2 : t' < (i.1 + 1) * L := by
                    dsimp [t', base]; simp only [hlt, ↓reduceIte]
                    have hle : (i'.1 + 1 + 1) * L ≤ (i.1 + 1) * L := Nat.mul_le_mul_right L (by omega)
                    rw [Nat.add_mul, Nat.one_mul] at hle
                    omega
                  have hv : (π ⟨t', ht'n⟩).1 = t' - L := by
                    change (if a : t' < L then (⟨i.1 * L + t', _⟩ : Fin n)
                      else if b : t' < (i.1 + 1) * L then ⟨t' - L, _⟩ else ⟨t', ht'n⟩).1 = t' - L
                    rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2)]
                  have hsub : t' - L = i'.1 * L + rem := by
                    dsimp [t', base]; simp only [hlt, ↓reduceIte]; rw [Nat.add_mul, Nat.one_mul]; omega
                  rw [hv, hsub, Nat.mul_comm i'.1 L, Nat.mul_add_div hL, Nat.div_eq_of_lt hrem_lt,
                    Nat.add_zero]
                · have h1 : ¬ t' < L := by omega
                  have hi_lt : i.1 < i'.1 := by
                    have : i'.1 ≠ i.1 := fun h => hii' (Fin.ext h)
                    omega
                  have h2 : ¬ t' < (i.1 + 1) * L := by
                    dsimp [t', base]; simp only [hlt, ↓reduceIte]
                    have hle : (i.1 + 1) * L ≤ i'.1 * L := Nat.mul_le_mul_right L hi_lt
                    omega
                  have hv : (π ⟨t', ht'n⟩).1 = t' := by
                    change (if a : t' < L then (⟨i.1 * L + t', _⟩ : Fin n)
                      else if b : t' < (i.1 + 1) * L then ⟨t' - L, _⟩ else ⟨t', ht'n⟩).1 = t'
                    rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
                  have hadd : t' = i'.1 * L + rem := by
                    dsimp [t', base]; simp only [hlt, ↓reduceIte]
                  rw [hv, hadd, Nat.mul_comm i'.1 L, Nat.mul_add_div hL, Nat.div_eq_of_lt hrem_lt,
                    Nat.add_zero]
              have hj_eq : (⟨(t' % L) / (ℓ * s), by
                  have hm : t' % L < L := Nat.mod_lt _ hL
                  exact Nat.div_lt_of_lt_mul (by
                    calc t' % L < L := hm
                      _ = (ℓ * s) * k := by dsimp [L]; ring)⟩ : Fin k) = j := by
                apply Fin.ext
                dsimp only
                rw [hrem_eq]
                dsimp [rem]
                have hlt1 : b.1 * s + (s - 1) < ℓ * s := by
                  have := b.isLt
                  have hle : (b.1 + 1) * s ≤ ℓ * s := Nat.mul_le_mul_right s this
                  rw [Nat.add_mul, Nat.one_mul] at hle
                  omega
                rw [show ((j.1 * ℓ + b.1) * s + (s - 1)) = j.1 * (ℓ * s) + (b.1 * s + (s - 1)) by ring,
                  Nat.mul_comm j.1 (ℓ * s), Nat.mul_add_div (Nat.mul_pos hℓ hs), Nat.div_eq_of_lt hlt1,
                  Nat.add_zero]
              have hb_eq : (⟨((t' % L) / s) % ℓ, Nat.mod_lt _ hℓ⟩ : Fin ℓ) = b := by
                apply Fin.ext
                dsimp only
                rw [hrem_eq]
                dsimp [rem]
                rw [Nat.mul_comm _ s, Nat.mul_add_div hs, Nat.div_eq_of_lt (by omega : s - 1 < s),
                  Nat.add_zero, Nat.mul_comm j.1 ℓ, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
              simpa only [hsec_eq, hj_eq, hb_eq] using hspec
            rw [hm_eq]
        intro i' j
        rw [hpt_eq i' j, hpt_eq ⟨0, Nat.succ_pos k⟩ j]
      · intro hagree
        unfold allPointersAgree at hagree
        rw [decide_eq_true_eq] at hagree
        intro t' ht' ht'L ht'_lt ht'kL hr'
        let sec : Fin (k + 1) := ⟨(π ⟨t', ht'⟩).1 / L,
          (sectorPerm_phase2_sector i hL (sector_mul_le n k i) ht'L ht'kL ht').2.1⟩
        let j : Fin k := ⟨(t' % L) / (ℓ * s), Nat.div_lt_of_lt_mul (by
          have hm : t' % L < L := Nat.mod_lt _ hL
          calc t' % L < L := hm
            _ = (ℓ * s) * k := by dsimp [L]; ring)⟩
        let b : Fin ℓ := ⟨((t' % L) / s) % ℓ, Nat.mod_lt _ hℓ⟩
        have hsec_0 : pointerNat n k x sec j = pointerNat n k x ⟨0, Nat.succ_pos k⟩ j := hagree sec j
        have hi_0 : pointerNat n k x i j = pointerNat n k x ⟨0, Nat.succ_pos k⟩ j := hagree i j
        have hbit1 := testBit_sum_pow2 ℓ (subblockMaj n k x sec j) b
        have hbit2 := testBit_sum_pow2 ℓ (subblockMaj n k x i j) b
        change Nat.testBit (pointerNat n k x sec j) b.1 = subblockMaj n k x sec j b at hbit1
        change Nat.testBit (pointerNat n k x i j) b.1 = subblockMaj n k x i j b at hbit2
        dsimp only [sec, j, b] at hsec_0 hi_0 hbit1 hbit2
        simp only [← hbit1, ← hbit2, hsec_0, hi_0]
    cases hok_bool : (rawRunPrefix (fun _ => ⟨0, hn⟩, 0, true, !isXor)
        (mpStepRaw n k hk hn isXor i) π x n).2.2.1 <;>
      cases hag_bool : allPointersAgree n k x
    · dsimp only [ℓ, s, L, π] at hok_bool; exact hok_bool
    · have h1 := hok.mpr (hagree_iff.mpr hag_bool)
      rw [hok_bool] at h1
      cases h1
    · have h2 := hagree_iff.mp (hok.mp hok_bool)
      rw [hag_bool] at h2
      cases h2
    · dsimp only [ℓ, s, L, π] at hok_bool; exact hok_bool
  · have hzero : ptrBlockSize n k = 0 ∨ Nat.log 2 n = 0 := by omega
    have hL : k * Nat.log 2 n * ptrBlockSize n k = 0 := by
      rcases hzero with h | h <;> simp [h]
    have hok_all : ∀ d : Nat,
        (rawRunPrefix (fun _ => ⟨0, hn⟩, 0, true, !isXor)
          (mpStepRaw n k hk hn isXor i) (sectorPerm n (k * Nat.log 2 n * ptrBlockSize n k)
            i.1 (sector_mul_le n k i)) x d).2.2.1 = true := by
      intro d
      induction d with
      | zero => rfl
      | succ d ih =>
          by_cases hd : d < n
          · simp only [rawRunPrefix, hd, ↓reduceDIte]
            dsimp only [mpStepRaw]
            have hnot : ¬ d < k * Nat.log 2 n * ptrBlockSize n k := by omega
            have hkL0 : (k + 1) * (k * Nat.log 2 n * ptrBlockSize n k) = 0 := by
              rw [hL, mul_zero]
            have hv0 : ¬ (sectorPerm n (k * Nat.log 2 n * ptrBlockSize n k) i.1
                (sector_mul_le n k i) ⟨d, hd⟩).1 <
                (k + 1) * (k * Nat.log 2 n * ptrBlockSize n k) := by
              rw [hkL0]; exact Nat.not_lt_zero _
            rw [ite_eq_right_of_eq_false _ _ (eq_false hnot),
              dite_eq_right_of_eq_false (eq_false hv0)]
            exact ih
          · simp only [rawRunPrefix, hd, ↓reduceDIte]
            exact ih
    have hagree : allPointersAgree n k x = true := by
      unfold allPointersAgree
      rw [decide_eq_true_eq]
      intro i' j
      rw [pointerNat_zero_of_s_or_ell n k x i' j hzero,
        pointerNat_zero_of_s_or_ell n k x ⟨0, Nat.succ_pos k⟩ j hzero]
    dsimp only
    rw [hok_all n, hagree]

private theorem exists_min_free_sector (k L : Nat) (ptr : Fin k → Nat) :
    ∃! i0 : Fin (k + 1),
      (∀ j : Fin k, ¬ (i0.1 * L ≤ ptr j ∧ ptr j < (i0.1 + 1) * L)) ∧
      (∀ i' : Fin (k + 1), i'.1 < i0.1 → ∃ j : Fin k, i'.1 * L ≤ ptr j ∧ ptr j < (i'.1 + 1) * L) := by
  let free (sec : Fin (k + 1)) : Bool :=
    decide (∀ j : Fin k, ¬ (sec.1 * L ≤ ptr j ∧ ptr j < (sec.1 + 1) * L))
  have hex : ∃ sec : Fin (k + 1), free sec = true := by
    by_cases hL0 : L = 0
    · refine ⟨⟨0, Nat.succ_pos k⟩, ?_⟩
      simp [free, hL0]
    · have hL : 0 < L := Nat.pos_of_ne_zero hL0
      let used : Finset (Fin (k + 1)) :=
        Finset.univ.image fun j : Fin k =>
          if hlt : ptr j / L < k + 1 then ⟨ptr j / L, hlt⟩ else ⟨0, Nat.succ_pos k⟩
      have hcard_lt : used.card < (Finset.univ : Finset (Fin (k + 1))).card := by
        have h1 : used.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
        rw [Finset.card_univ, Fintype.card_fin] at h1 ⊢
        omega
      have hne : (Finset.univ \ used).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_sdiff, Finset.inter_univ]; omega)
      rcases hne with ⟨sec, hsec⟩
      have hnot_used : sec ∉ used := (Finset.mem_sdiff.mp hsec).2
      refine ⟨sec, ?_⟩
      simp only [free, decide_eq_true_eq]
      intro j hmem
      have hdiv_eq : ptr j / L = sec.1 := by
        have h1 : sec.1 ≤ ptr j / L := (Nat.le_div_iff_mul_le hL).mpr hmem.1
        have h2 : ptr j / L < sec.1 + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hmem.2)
        omega
      have hlt : ptr j / L < k + 1 := by omega
      have hmem_used : sec ∈ used := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, by
        rw [dite_eq_left_of_eq_true (eq_true hlt)]; exact Fin.ext hdiv_eq⟩
      exact hnot_used hmem_used
  let S := Finset.univ.filter fun sec : Fin (k + 1) => free sec = true
  have hSne : S.Nonempty := by
    rcases hex with ⟨sec, hsec⟩
    exact ⟨sec, Finset.mem_filter.mpr ⟨Finset.mem_univ sec, hsec⟩⟩
  let i0 := S.min' hSne
  have hi0_mem : i0 ∈ S := Finset.min'_mem S hSne
  have hi0_free : ∀ j : Fin k, ¬ (i0.1 * L ≤ ptr j ∧ ptr j < (i0.1 + 1) * L) := by
    simpa [S, free] using (Finset.mem_filter.mp hi0_mem).2
  have hi0_min : ∀ i' : Fin (k + 1), i'.1 < i0.1 →
      ∃ j : Fin k, i'.1 * L ≤ ptr j ∧ ptr j < (i'.1 + 1) * L := by
    intro i' hi'
    by_contra hnone
    have hf : free i' = true := by simpa [free] using hnone
    have hle : i0 ≤ i' := Finset.min'_le S i' (Finset.mem_filter.mpr ⟨Finset.mem_univ i', hf⟩)
    exact absurd (lt_of_le_of_lt hle hi') (lt_irrefl _)
  refine ⟨i0, ⟨hi0_free, hi0_min⟩, fun i1 ⟨hi1_free, hi1_min⟩ => ?_⟩
  by_contra hne
  have hval_ne : i1.1 ≠ i0.1 := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hval_ne with hlt | hgt
  · rcases hi0_min i1 hlt with ⟨j, hj⟩
    exact hi1_free j hj
  · rcases hi1_min i0 hgt with ⟨j, hj⟩
    exact hi0_free j hj

private theorem freeIn_imp_phase2_preimage {n k : Nat} (hn : 0 < n) (i : Fin (k + 1))
    (x : Fin n → Bool)
    (hfree : ∀ j : Fin k, ¬ (i.1 * (k * Nat.log 2 n * ptrBlockSize n k) ≤ pointerNat n k x i j ∧
      pointerNat n k x i j < (i.1 + 1) * (k * Nat.log 2 n * ptrBlockSize n k))) :
    ∀ j : Fin k,
      let L := k * Nat.log 2 n * ptrBlockSize n k
      let π := sectorPerm n L i.1 (sector_mul_le n k i)
      L ≤ (π.symm (pointer n k hn x i j)).1 := by
  intro j
  dsimp only
  let L := k * Nat.log 2 n * ptrBlockSize n k
  let π := sectorPerm n L i.1 (sector_mul_le n k i)
  change L ≤ (π.symm (pointer n k hn x i j)).1
  by_contra hlt
  have hlt' : (π.symm (pointer n k hn x i j)).1 < L := by omega
  have hpt : pointer n k hn x i j = π (π.symm (pointer n k hn x i j)) := (π.apply_symm_apply _).symm
  have hval : (π (π.symm (pointer n k hn x i j))).1 =
      i.1 * L + (π.symm (pointer n k hn x i j)).1 :=
    sectorPerm_lt_L (sector_mul_le n k i) hlt' (π.symm (pointer n k hn x i j)).isLt
  have hpt_val : pointerNat n k x i j = i.1 * L + (π.symm (pointer n k hn x i j)).1 := by
    have hfv : pointerNat n k x i j = (π (π.symm (pointer n k hn x i j))).1 := by
      conv_lhs => rw [← show (pointer n k hn x i j).1 = pointerNat n k x i j from rfl, hpt]
    rw [hfv, hval]
  dsimp only [L] at hpt_val
  exact hfree j ⟨by omega, by rw [hpt_val, Nat.add_mul, Nat.one_mul]; omega⟩

private theorem mpOBDDBranch_eval_eq (n k : Nat) (hk : 1 ≤ k) (hn : 0 < n) (isXor : Bool)
    (x : Fin n → Bool) :
    (allPointersAgree n k x = false →
      ∀ i : Fin (k + 1), (mpOBDDBranch n k hk hn isXor i).eval x = false) ∧
    (allPointersAgree n k x = true →
      ∃ i0 : Fin (k + 1), (mpOBDDBranch n k hk hn isXor i0).eval x =
        (if isXor then gnk n k x else fnk n k x) ∧
        ∀ i : Fin (k + 1), i ≠ i0 → (mpOBDDBranch n k hk hn isXor i).eval x = false) := by
  have hn_L : k * Nat.log 2 n * ptrBlockSize n k ≤ n :=
    le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos 0)) (sector_mul_le n k ⟨0, Nat.succ_pos k⟩)
  constructor
  · intro hdis i
    rw [mpOBDDBranch_eval]
    unfold mpOutRaw
    rw [mpStepRaw_final_ok n k hk hn isXor i x, hdis]
    simp
  · intro hag
    have hagree_val : ∀ (i : Fin (k + 1)) (j : Fin k),
        pointerNat n k x i j = pointerNat n k x ⟨0, Nat.succ_pos k⟩ j := by
      unfold allPointersAgree at hag
      rw [decide_eq_true_eq] at hag
      exact hag
    have hagree_fin : ∀ (i : Fin (k + 1)) (j : Fin k),
        pointer n k hn x i j = pointer n k hn x ⟨0, Nat.succ_pos k⟩ j := fun i j =>
      Fin.ext (hagree_val i j)
    let L := k * Nat.log 2 n * ptrBlockSize n k
    let ptr0 := fun j : Fin k => pointerNat n k x ⟨0, Nat.succ_pos k⟩ j
    obtain ⟨i0, ⟨hi0_free, hi0_min⟩, hi0_uniq⟩ := exists_min_free_sector k L ptr0
    have hEvalFalse : ∀ i : Fin (k + 1), i ≠ i0 → (mpOBDDBranch n k hk hn isXor i).eval x = false := by
      intro i hne
      rw [mpOBDDBranch_eval]
      unfold mpOutRaw
      have hptr : (rawRunPrefix (fun _ => ⟨0, hn⟩, 0, true, !isXor)
          (mpStepRaw n k hk hn isXor i)
          (sectorPerm n L i.1 (sector_mul_le n k i)) x n).1 =
          fun j => pointer n k hn x i j := by
        have h := mpStepRaw_phase2_ptr n k hk hn isXor i x (n - L)
        dsimp only at h
        dsimp only [L]
        rwa [show k * Nat.log 2 n * ptrBlockSize n k + (n - k * Nat.log 2 n * ptrBlockSize n k) = n
          by change L + (n - L) = n; omega] at h
      dsimp only
      rw [hptr]
      have hisSmall_false : (decide (∀ j : Fin k, ¬ (i.1 * L ≤ (pointer n k hn x i j).1 ∧
          (pointer n k hn x i j).1 < (i.1 + 1) * L)) &&
          decide (∀ i' : Fin (k + 1), i'.1 < i.1 →
            !decide (∀ j : Fin k, ¬ (i'.1 * L ≤ (pointer n k hn x i j).1 ∧
              (pointer n k hn x i j).1 < (i'.1 + 1) * L)))) = false := by
        by_contra htrue
        have hb := Bool.eq_true_of_not_eq_false htrue
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          decide_eq_false_iff_not, Classical.not_forall, not_not] at hb
        have heq_i0 : i = i0 := hi0_uniq i ⟨fun j hm => by
          exact hb.1 j (by dsimp only [pointer, ptr0] at *; rw [hagree_val i j]; exact hm),
          fun i' hi' => by
          rcases hb.2 i' hi' with ⟨j, hm⟩
          exact ⟨j, by dsimp only [pointer, ptr0] at *; rw [← hagree_val i j]; exact hm⟩⟩
        exact hne heq_i0
      change (_ && _ && _ && _) = false
      rw [show (decide (∀ j : Fin k, ¬ (i.1 * L ≤ (pointer n k hn x i j).1 ∧
          (pointer n k hn x i j).1 < (i.1 + 1) * L)) &&
          decide (∀ i' : Fin (k + 1), i'.1 < i.1 →
            !decide (∀ j : Fin k, ¬ (i'.1 * L ≤ (pointer n k hn x i j).1 ∧
              (pointer n k hn x i j).1 < (i'.1 + 1) * L)))) = false from hisSmall_false]
      simp
    have hEvalI0 : (mpOBDDBranch n k hk hn isXor i0).eval x =
        if isXor then gnk n k x else fnk n k x := by
      rw [mpOBDDBranch_eval]
      unfold mpOutRaw
      have hptr : (rawRunPrefix (fun _ => ⟨0, hn⟩, 0, true, !isXor)
          (mpStepRaw n k hk hn isXor i0)
          (sectorPerm n L i0.1 (sector_mul_le n k i0)) x n).1 =
          fun j => pointer n k hn x i0 j := by
        have h := mpStepRaw_phase2_ptr n k hk hn isXor i0 x (n - L)
        dsimp only at h
        dsimp only [L]
        rwa [show k * Nat.log 2 n * ptrBlockSize n k + (n - k * Nat.log 2 n * ptrBlockSize n k) = n
          by change L + (n - L) = n; omega] at h
      have hok : (rawRunPrefix (fun _ => ⟨0, hn⟩, 0, true, !isXor)
          (mpStepRaw n k hk hn isXor i0)
          (sectorPerm n L i0.1 (sector_mul_le n k i0)) x n).2.2.1 = true := by
        rw [mpStepRaw_final_ok n k hk hn isXor i0 x, hag]
      have hi0_free' : ∀ j : Fin k, ¬ (i0.1 * L ≤ pointerNat n k x i0 j ∧
          pointerNat n k x i0 j < (i0.1 + 1) * L) := fun j => by
        rw [hagree_val i0 j]; exact hi0_free j
      have hpre := freeIn_imp_phase2_preimage hn i0 x hi0_free'
      have hacc := mpStepRaw_phase2_acc n k hk hn isXor i0 x hpre (n - L) (by omega)
      dsimp only at hacc
      dsimp only [L] at hacc
      rw [show k * Nat.log 2 n * ptrBlockSize n k + (n - k * Nat.log 2 n * ptrBlockSize n k) = n
        by change L + (n - L) = n; omega] at hacc
      have hisSmall_true : (decide (∀ j : Fin k, ¬ (i0.1 * L ≤ (pointer n k hn x i0 j).1 ∧
          (pointer n k hn x i0 j).1 < (i0.1 + 1) * L)) &&
          decide (∀ i' : Fin (k + 1), i'.1 < i0.1 →
            !decide (∀ j : Fin k, ¬ (i'.1 * L ≤ (pointer n k hn x i0 j).1 ∧
              (pointer n k hn x i0 j).1 < (i'.1 + 1) * L)))) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          decide_eq_false_iff_not, Classical.not_forall, not_not]
        refine ⟨fun j => hi0_free' j, fun i' hi' => ?_⟩
        rcases hi0_min i' hi' with ⟨j, hm⟩
        exact ⟨j, by dsimp only [pointer, ptr0] at hm ⊢; rw [hagree_val i0 j]; exact hm⟩
      dsimp only
      rw [hptr, hok, hacc]
      change (_ && _ && true && _) = _
      rw [show (decide (∀ j : Fin k, ¬ (i0.1 * L ≤ (pointer n k hn x i0 j).1 ∧
          (pointer n k hn x i0 j).1 < (i0.1 + 1) * L)) &&
          decide (∀ i' : Fin (k + 1), i'.1 < i0.1 →
            !decide (∀ j : Fin k, ¬ (i'.1 * L ≤ (pointer n k hn x i0 j).1 ∧
              (pointer n k hn x i0 j).1 < (i'.1 + 1) * L)))) = true from hisSmall_true]
      simp only [Bool.true_and, Bool.and_true]
      cases isXor
      · simp only [Bool.false_eq_true, ↓reduceIte, fnk, hn, ↓reduceDIte, hag, Bool.true_and]
        congr 1
        apply propext
        constructor
        · intro h j
          rw [← hagree_fin i0 j]
          exact h j ((sectorPerm n L i0.1 (sector_mul_le n k i0)).symm (pointer n k hn x i0 j)).isLt
        · intro h j _
          rw [hagree_fin i0 j]
          exact h j
      · simp only [↓reduceIte, gnk, hn, ↓reduceDIte, hag, Bool.true_and]
        congr 1
        refine congrArg (fun q => q = 1) (Finset.sum_congr rfl fun j _ => ?_)
        have hlt : ((sectorPerm n (k * Nat.log 2 n * ptrBlockSize n k) i0.1
            (sector_mul_le n k i0)).symm (pointer n k hn x ⟨0, Nat.succ_pos k⟩ j)).1 < n :=
          Fin.isLt _
        rw [hagree_fin i0 j]
        simp only [hlt, ↓reduceIte]
    exact ⟨i0, hEvalI0, hEvalFalse⟩

/-- `AndKBPOBDD`: each branch `P_i` of an `AndKBP` is an OBDD under some variable permutation `π_i`. -/
def AndKBPOBDD {n k : Nat} (P : AndKBP n k) : Prop :=
  ∀ i : Fin k, ∃ π : Equiv.Perm (Fin n), (P.branches i).toDetBP.IsOBDD π

private theorem negateSinks_isOBDD {n : Nat} {P : DetBP n} {π : Equiv.Perm (Fin n)}
    (h : P.IsOBDD π) : P.negateSinks.IsOBDD π := by
  intro u hu v lo hi hnd
  have hu' : u < P.nodes.length := by simpa [DetBP.negateSinks] using hu
  simp only [DetBP.negateSinks, List.getElem_map] at hnd
  cases h0 : P.nodes[u] with
  | sink b => simp [h0] at hnd
  | branch v' lo' hi' =>
      simp only [h0] at hnd
      injection hnd with hv hlo hhi
      subst hv hlo hhi
      have hmain := h u hu' v' lo' hi' h0
      refine ⟨?_, ?_⟩
      · intro v1 lo1 hi1 hopt
        simp only [DetBP.negateSinks, List.getElem?_map] at hopt
        cases h01 : P.nodes[lo']? with
        | none => simp [h01] at hopt
        | some nd =>
            cases nd with
            | sink _ => simp [h01] at hopt
            | branch v2 lo2 hi2 =>
                simp only [h01, Option.map_some, Option.some.injEq] at hopt
                injection hopt with hv2 _ _
                subst hv2
                exact hmain.1 v2 lo2 hi2 h01
      · intro v1 lo1 hi1 hopt
        simp only [DetBP.negateSinks, List.getElem?_map] at hopt
        cases h01 : P.nodes[hi']? with
        | none => simp [h01] at hopt
        | some nd =>
            cases nd with
            | sink _ => simp [h01] at hopt
            | branch v2 lo2 hi2 =>
                simp only [h01, Option.map_some, Option.some.injEq] at hopt
                injection hopt with hv2 _ _
                subst hv2
                exact hmain.2 v2 lo2 hi2 h01

/-- `OrKBP.toAndDual` preserves the OBDD property. -/
theorem orKBP_toAndDual_isOBDD {n k : Nat} {P : OrKBP n k} (h : P.IsOBDD) :
    AndKBPOBDD P.toAndDual := by
  intro i
  obtain ⟨π, hπ⟩ := h i
  exact ⟨π, negateSinks_isOBDD hπ⟩

private theorem branch_size_bound (n k : Nat) (_hk : 1 ≤ k) (hn : 0 < n) :
    1 + (k + 1) * ((n + 1) * (n ^ k * ((ptrBlockSize n k + 1) * (2 * 2)))) ≤
      17 * (k + 1) * n ^ (k + 2) := by
  have hs_le : ptrBlockSize n k ≤ n := Nat.div_le_self n _
  have hs1 : ptrBlockSize n k + 1 ≤ 2 * n := by omega
  have hn1 : n + 1 ≤ 2 * n := by omega
  have hblk : (n + 1) * (n ^ k * ((ptrBlockSize n k + 1) * (2 * 2))) ≤ 16 * n ^ (k + 2) := by
    calc (n + 1) * (n ^ k * ((ptrBlockSize n k + 1) * (2 * 2)))
        ≤ (2 * n) * (n ^ k * ((2 * n) * 4)) :=
          Nat.mul_le_mul hn1 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right 4 hs1))
      _ = 16 * (n ^ k * n * n) := by ring
      _ = 16 * n ^ (k + 2) := by
          rw [show k + 2 = (k + 1) + 1 by ring, Nat.pow_succ, Nat.pow_succ]
  have h1_le : 1 ≤ (k + 1) * n ^ (k + 2) :=
    Nat.mul_pos (Nat.succ_pos k) (Nat.pow_pos hn)
  calc 1 + (k + 1) * ((n + 1) * (n ^ k * ((ptrBlockSize n k + 1) * (2 * 2))))
      ≤ (k + 1) * n ^ (k + 2) + (k + 1) * (16 * n ^ (k + 2)) :=
        Nat.add_le_add h1_le (Nat.mul_le_mul_left _ hblk)
    _ = 17 * (k + 1) * n ^ (k + 2) := by ring

/-- **Theorem 14 (`ss01_thm14_multipointer_obdd_ub`):**
For every `1 ≤ k` and `0 < n`:
1. `fnk n k` has an explicit `(⊕, k + 1)`-OBDD `Px` of size
   `1 + (k + 1) * ((n + 1) * (n ^ k * ((ptrBlockSize n k + 1) * 4))) ≤ 17 * (k + 1) * n ^ (k + 2)`.
2. `gnk n k` has an explicit `(∨, k + 1)`-OBDD `Po` of the same size bound.
3. `!gnk n k` has an explicit `(∧, k + 1)`-OBDD `Pa` (`Po.toAndDual`) of the same size bound. -/
theorem ss01_thm14_multipointer_obdd_ub {n k : Nat} (hk : 1 ≤ k) (hn : 0 < n) :
    ∃ (Px : XorKBP n (k + 1)) (Po : OrKBP n (k + 1)) (Pa : AndKBP n (k + 1)),
      Px.IsOBDD ∧ (∀ x, Px.eval x = fnk n k x) ∧ Px.size ≤ 17 * (k + 1) * n ^ (k + 2) ∧
      Po.IsOBDD ∧ (∀ x, Po.eval x = gnk n k x) ∧ Po.size ≤ 17 * (k + 1) * n ^ (k + 2) ∧
      AndKBPOBDD Pa ∧ (∀ x, Pa.eval x = !gnk n k x) ∧ Pa.size ≤ 17 * (k + 1) * n ^ (k + 2) := by
  let Px : XorKBP n (k + 1) := { branches := mpOBDDBranch n k hk hn false }
  let Po : OrKBP n (k + 1) := { branches := mpOBDDBranch n k hk hn true }
  let Pa : AndKBP n (k + 1) := Po.toAndDual
  have hPx_obdd : Px.IsOBDD := fun i => mpOBDDBranch_isOBDD n k hk hn false i
  have hPo_obdd : Po.IsOBDD := fun i => mpOBDDBranch_isOBDD n k hk hn true i
  have hPa_obdd : AndKBPOBDD Pa := orKBP_toAndDual_isOBDD hPo_obdd
  have hPx_sz : Px.size ≤ 17 * (k + 1) * n ^ (k + 2) := by
    unfold XorKBP.size Px
    simp only [mpOBDDBranch_size, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    exact branch_size_bound n k hk hn
  have hPo_sz : Po.size ≤ 17 * (k + 1) * n ^ (k + 2) := by
    unfold OrKBP.size Po
    simp only [mpOBDDBranch_size, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    exact branch_size_bound n k hk hn
  have hPa_sz : Pa.size ≤ 17 * (k + 1) * n ^ (k + 2) := by
    rw [(OrKBP.toAndDual_spec Po).1]
    exact hPo_sz
  have hPx_eval : ∀ x, Px.eval x = fnk n k x := by
    intro x
    unfold XorKBP.eval Px
    rcases mpOBDDBranch_eval_eq n k hk hn false x with ⟨hdis, hag⟩
    cases hag_bool : allPointersAgree n k x
    · have h0 : ∀ i : Fin (k + 1), (mpOBDDBranch n k hk hn false i).eval x = false := hdis hag_bool
      have hfn : fnk n k x = false := by simp [fnk, hn, hag_bool]
      rw [hfn]
      simp [h0]
    · obtain ⟨i0, hi0_eq, hi0_other⟩ := hag hag_bool
      simp only [Bool.false_eq_true, ↓reduceIte] at hi0_eq
      have hsum : (∑ i : Fin (k + 1),
          if (mpOBDDBranch n k hk hn false i).eval x = true then (1 : ZMod 2) else 0) =
          if fnk n k x = true then (1 : ZMod 2) else 0 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
        have hrest : ∑ i ∈ Finset.univ.erase i0,
            (if (mpOBDDBranch n k hk hn false i).eval x = true then (1 : ZMod 2) else 0) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          rw [hi0_other i (Finset.mem_erase.mp hi).1]
          simp
        rw [hrest, add_zero, hi0_eq]
      rw [hsum]
      rcases Bool.dichotomy (fnk n k x) with hfn | hfn <;> simp [hfn]
  have hPo_eval : ∀ x, Po.eval x = gnk n k x := by
    intro x
    unfold OrKBP.eval Po
    rcases mpOBDDBranch_eval_eq n k hk hn true x with ⟨hdis, hag⟩
    cases hag_bool : allPointersAgree n k x
    · have h0 : ∀ i : Fin (k + 1), (mpOBDDBranch n k hk hn true i).eval x = false := hdis hag_bool
      have hgn : gnk n k x = false := by simp [gnk, hn, hag_bool]
      rw [hgn]
      simp [h0]
    · obtain ⟨i0, hi0_eq, hi0_other⟩ := hag hag_bool
      simp only [↓reduceIte] at hi0_eq
      rcases Bool.dichotomy (gnk n k x) with hgn | hgn
      · simp only [hgn, decide_eq_false_iff_not, not_exists]
        intro i hi
        by_cases hii0 : i = i0
        · subst hii0; rw [hi0_eq, hgn] at hi; cases hi
        · rw [hi0_other i hii0] at hi; cases hi
      · simp only [hgn, decide_eq_true_eq]
        exact ⟨i0, by rw [hi0_eq, hgn]⟩
  have hPa_eval : ∀ x, Pa.eval x = !gnk n k x := fun x => by
    rw [(OrKBP.toAndDual_spec Po).2 x, hPo_eval]
  exact ⟨Px, Po, Pa, hPx_obdd, hPx_eval, hPx_sz, hPo_obdd, hPo_eval, hPo_sz, hPa_obdd, hPa_eval, hPa_sz⟩

end LayeredOBDDAndThm14

/-! ## Section 2: Repaired Padding Hierarchy `Theorem 15` -/

section HierarchyThm15

/-- Padded `n`-bit witness function `fnkPad n k` evaluated on the `nTilde n k`-bit prefix. -/
def fnkPad (n k : Nat) (x : Fin n → Bool) : Bool :=
  if hn : 1 ≤ n then
    fnk (nTilde n k) k (fun i => x ⟨i.1, lt_of_lt_of_le i.isLt (nTilde_le_self hn)⟩)
  else
    false

/-- Padded `n`-bit witness function `gnkPad n k` evaluated on the `nTilde n k`-bit prefix. -/
def gnkPad (n k : Nat) (x : Fin n → Bool) : Bool :=
  if hn : 1 ≤ n then
    gnk (nTilde n k) k (fun i => x ⟨i.1, lt_of_lt_of_le i.isLt (nTilde_le_self hn)⟩)
  else
    false

/-- Family polynomial-size `(⊕, k)`-BP membership predicate. -/
def InPolyXorKBP (k : Nat) (F : (n : Nat) → (Fin n → Bool) → Bool) : Prop :=
  ∃ A d : Nat, ∀ n : Nat, 1 ≤ n →
    ∃ P : XorKBP n k, (∀ x, P.eval x = F n x) ∧ P.size ≤ A * n ^ d

/-- Family polynomial-size `(⊕, k)`-OBDD membership predicate. -/
def InPolyXorKOBDD (k : Nat) (F : (n : Nat) → (Fin n → Bool) → Bool) : Prop :=
  ∃ A d : Nat, ∀ n : Nat, 1 ≤ n →
    ∃ P : XorKBP n k, P.IsOBDD ∧ (∀ x, P.eval x = F n x) ∧ P.size ≤ A * n ^ d

/-- Family polynomial-size `(∨, k)`-BP membership predicate. -/
def InPolyOrKBP (k : Nat) (F : (n : Nat) → (Fin n → Bool) → Bool) : Prop :=
  ∃ A d : Nat, ∀ n : Nat, 1 ≤ n →
    ∃ P : OrKBP n k, (∀ x, P.eval x = F n x) ∧ P.size ≤ A * n ^ d

/-- Family polynomial-size `(∨, k)`-OBDD membership predicate. -/
def InPolyOrKOBDD (k : Nat) (F : (n : Nat) → (Fin n → Bool) → Bool) : Prop :=
  ∃ A d : Nat, ∀ n : Nat, 1 ≤ n →
    ∃ P : OrKBP n k, P.IsOBDD ∧ (∀ x, P.eval x = F n x) ∧ P.size ≤ A * n ^ d

/-- Family polynomial-size `(∧, k)`-BP membership predicate. -/
def InPolyAndKBP (k : Nat) (F : (n : Nat) → (Fin n → Bool) → Bool) : Prop :=
  ∃ A d : Nat, ∀ n : Nat, 1 ≤ n →
    ∃ P : AndKBP n k, (∀ x, P.eval x = F n x) ∧ P.size ≤ A * n ^ d

/-- Family polynomial-size `(∧, k)`-OBDD membership predicate. -/
def InPolyAndKOBDD (k : Nat) (F : (n : Nat) → (Fin n → Bool) → Bool) : Prop :=
  ∃ A d : Nat, ∀ n : Nat, 1 ≤ n →
    ∃ P : AndKBP n k, AndKBPOBDD P ∧ (∀ x, P.eval x = F n x) ∧ P.size ≤ A * n ^ d

private theorem inPolyXorKBP_mono {k : Nat} {F : (n : Nat) → (Fin n → Bool) → Bool}
    (h : InPolyXorKBP k F) : InPolyXorKBP (k + 1) F := by
  obtain ⟨A, d, hP⟩ := h
  refine ⟨A + 1, d, fun n hn => ?_⟩
  obtain ⟨P, hPeval, hPsz⟩ := hP n hn
  let P' : XorKBP n (k + 1) :=
    { branches := fun i => if hi : i.1 < k then P.branches ⟨i.1, hi⟩ else constROBP n false }
  refine ⟨P', fun x => ?_, mono_branches_size_le hn P.branches (constROBP n false)
    (constROBP_spec n false).1 hPsz⟩
  unfold XorKBP.eval P'
  rw [sum_fin_succ_cast]
  have hfront : (∑ i : Fin k,
      if (if hi : i.castSucc.1 < k then P.branches ⟨i.castSucc.1, hi⟩ else constROBP n false).eval x
      then (1 : ZMod 2) else 0) =
      ∑ i : Fin k, if (P.branches i).eval x then (1 : ZMod 2) else 0 :=
    Finset.sum_congr rfl fun i _ => by simp [Fin.castSucc, i.isLt]
  have hlast : (if (if hi : (Fin.last k).1 < k then P.branches ⟨(Fin.last k).1, hi⟩
        else constROBP n false).eval x
      then (1 : ZMod 2) else 0) = 0 := by
    simp [(constROBP_spec n false).2.1 x]
  rw [hfront, hlast, add_zero]
  exact hPeval x

private theorem inPolyOrKBP_mono {k : Nat} {F : (n : Nat) → (Fin n → Bool) → Bool}
    (h : InPolyOrKBP k F) : InPolyOrKBP (k + 1) F := by
  obtain ⟨A, d, hP⟩ := h
  refine ⟨A + 1, d, fun n hn => ?_⟩
  obtain ⟨P, hPeval, hPsz⟩ := hP n hn
  let P' : OrKBP n (k + 1) :=
    { branches := fun i => if hi : i.1 < k then P.branches ⟨i.1, hi⟩ else constROBP n false }
  refine ⟨P', fun x => ?_, mono_branches_size_le hn P.branches (constROBP n false)
    (constROBP_spec n false).1 hPsz⟩
  rw [← hPeval x]
  unfold OrKBP.eval P'
  congr 1
  apply propext
  constructor
  · rintro ⟨i, hi⟩
    by_cases hk : i.1 < k
    · simp only [hk, ↓reduceDIte] at hi; exact ⟨⟨i.1, hk⟩, hi⟩
    · simp only [hk, ↓reduceDIte, (constROBP_spec n false).2.1 x] at hi; cases hi
  · rintro ⟨i, hi⟩
    exact ⟨i.castSucc, by simp [Fin.castSucc, i.isLt, hi]⟩

private theorem inPolyAndKBP_mono {k : Nat} {F : (n : Nat) → (Fin n → Bool) → Bool}
    (h : InPolyAndKBP k F) : InPolyAndKBP (k + 1) F := by
  obtain ⟨A, d, hP⟩ := h
  refine ⟨A + 1, d, fun n hn => ?_⟩
  obtain ⟨P, hPeval, hPsz⟩ := hP n hn
  let P' : AndKBP n (k + 1) :=
    { branches := fun i => if hi : i.1 < k then P.branches ⟨i.1, hi⟩ else constROBP n true }
  refine ⟨P', fun x => ?_, mono_branches_size_le hn P.branches (constROBP n true)
    (constROBP_spec n true).1 hPsz⟩
  rw [← hPeval x]
  unfold AndKBP.eval P'
  congr 1
  apply propext
  constructor
  · intro hall i
    have := hall i.castSucc
    simpa [Fin.castSucc, i.isLt] using this
  · intro hall i
    by_cases hk : i.1 < k
    · simp only [hk, ↓reduceDIte]; exact hall ⟨i.1, hk⟩
    · simp only [hk, ↓reduceDIte, (constROBP_spec n true).2.1 x]

/-- **Theorem 15 (`ss01_thm15_strict_hierarchy_xor_or_and`):**
Completes the Savický–Sieling '01 strict hierarchy with repaired `[SS-E3]` padding bounds:
1. For all `1 ≤ k` and `1 ≤ n`, `fnkPad n k`, `gnkPad n k`, and `!gnkPad n k` admit explicit
   `(⊕, k + 1)`, `(∨, k + 1)`, and `(∧, k + 1)`-OBDDs of size
   `≤ 17 * (k + 1) * (nTilde n k) ^ (k + 2) ≤ 17 * 2 ^ k * (nTilde n k) ^ (k + 2)`,
   where `((nTilde n k) ^ (k + 2)) ^ k ≤ n ^ (k + 2)` (`≤ 34 * n ^ 3` for `k = 1`, and
   `≤ 17 * 2 ^ k * n ^ 2` for `k ≥ 2`).
2. Uniform superpolynomial lower bound for `k(n) ≤ (2 / 3) * sqrt(log₂ n)`: for all `A, d`,
   there exists `n₀` such that for all `n ≥ n₀` and `1 ≤ k` with `9 * k ^ 2 ≤ 4 * Nat.log 2 n`,
   no `(⊕, k)`, `(∨, k)`, or `(∧, k)`-BP of size `≤ A * n ^ d` computes `fnkPad n k`,
   `gnkPad n k`, or `!gnkPad n k` respectively.
3. For every fixed `k ≥ 1`, `InPolyXorKBP k ⊊ InPolyXorKBP (k + 1)` (even via `InPolyXorKOBDD`),
   `InPolyOrKBP k ⊊ InPolyOrKBP (k + 1)` (via `InPolyOrKOBDD`), and
   `InPolyAndKBP k ⊊ InPolyAndKBP (k + 1)` (via `InPolyAndKOBDD`). -/
theorem ss01_thm15_strict_hierarchy_xor_or_and :
    (∀ {n k : Nat} (_hk : 1 ≤ k) (_hn : 1 ≤ n),
      ∃ (Px : XorKBP n (k + 1)) (Po : OrKBP n (k + 1)) (Pa : AndKBP n (k + 1)),
        Px.IsOBDD ∧ (∀ x, Px.eval x = fnkPad n k x) ∧
          Px.size ≤ 17 * (k + 1) * (nTilde n k) ^ (k + 2) ∧
          Px.size ≤ 17 * 2 ^ k * (nTilde n k) ^ (k + 2) ∧
        Po.IsOBDD ∧ (∀ x, Po.eval x = gnkPad n k x) ∧
          Po.size ≤ 17 * (k + 1) * (nTilde n k) ^ (k + 2) ∧
          Po.size ≤ 17 * 2 ^ k * (nTilde n k) ^ (k + 2) ∧
        AndKBPOBDD Pa ∧ (∀ x, Pa.eval x = !gnkPad n k x) ∧
          Pa.size ≤ 17 * (k + 1) * (nTilde n k) ^ (k + 2) ∧
          Pa.size ≤ 17 * 2 ^ k * (nTilde n k) ^ (k + 2) ∧
        ((nTilde n k) ^ (k + 2)) ^ k ≤ n ^ (k + 2) ∧
        (k = 1 → 17 * (k + 1) * (nTilde n k) ^ (k + 2) ≤ 34 * n ^ 3) ∧
        (2 ≤ k → 17 * (k + 1) * (nTilde n k) ^ (k + 2) ≤ 17 * 2 ^ k * n ^ 2)) ∧
    (∀ A d : Nat, ∃ n₀ : Nat, ∀ {n k : Nat}, n₀ ≤ n → 1 ≤ k → 9 * k ^ 2 ≤ 4 * Nat.log 2 n →
      (∀ P : XorKBP n k, (∀ x, P.eval x = fnkPad n k x) → A * n ^ d < P.size) ∧
      (∀ P : OrKBP n k, (∀ x, P.eval x = gnkPad n k x) → A * n ^ d < P.size) ∧
      (∀ P : AndKBP n k, (∀ x, P.eval x = !gnkPad n k x) → A * n ^ d < P.size)) ∧
    (∀ k : Nat, 1 ≤ k →
      ((∀ F, InPolyXorKBP k F → InPolyXorKBP (k + 1) F) ∧
        ∃ F, InPolyXorKOBDD (k + 1) F ∧ ¬ InPolyXorKBP k F) ∧
      ((∀ F, InPolyOrKBP k F → InPolyOrKBP (k + 1) F) ∧
        ∃ F, InPolyOrKOBDD (k + 1) F ∧ ¬ InPolyOrKBP k F) ∧
      ((∀ F, InPolyAndKBP k F → InPolyAndKBP (k + 1) F) ∧
        ∃ F, InPolyAndKOBDD (k + 1) F ∧ ¬ InPolyAndKBP k F)) := by
  have hk_pow2 : ∀ k : Nat, k + 1 ≤ 2 ^ k := fun k => by
    induction k with
    | zero => decide
    | succ m ih => rw [Nat.pow_succ]; omega
  have hpart1 : ∀ {n k : Nat} (hk : 1 ≤ k) (hn : 1 ≤ n),
      ∃ (Px : XorKBP n (k + 1)) (Po : OrKBP n (k + 1)) (Pa : AndKBP n (k + 1)),
        Px.IsOBDD ∧ (∀ x, Px.eval x = fnkPad n k x) ∧
          Px.size ≤ 17 * (k + 1) * (nTilde n k) ^ (k + 2) ∧
          Px.size ≤ 17 * 2 ^ k * (nTilde n k) ^ (k + 2) ∧
        Po.IsOBDD ∧ (∀ x, Po.eval x = gnkPad n k x) ∧
          Po.size ≤ 17 * (k + 1) * (nTilde n k) ^ (k + 2) ∧
          Po.size ≤ 17 * 2 ^ k * (nTilde n k) ^ (k + 2) ∧
        AndKBPOBDD Pa ∧ (∀ x, Pa.eval x = !gnkPad n k x) ∧
          Pa.size ≤ 17 * (k + 1) * (nTilde n k) ^ (k + 2) ∧
          Pa.size ≤ 17 * 2 ^ k * (nTilde n k) ^ (k + 2) ∧
        ((nTilde n k) ^ (k + 2)) ^ k ≤ n ^ (k + 2) ∧
        (k = 1 → 17 * (k + 1) * (nTilde n k) ^ (k + 2) ≤ 34 * n ^ 3) ∧
        (2 ≤ k → 17 * (k + 1) * (nTilde n k) ^ (k + 2) ≤ 17 * 2 ^ k * n ^ 2) := by
    intro n k hk hn
    have hnt_pos : 0 < nTilde n k := Nat.pow_pos (by decide)
    have hnt_le : nTilde n k ≤ n := nTilde_le_self hn
    obtain ⟨Px0, Po0, Pa0, hPx0_ob, hPx0_ev, hPx0_sz, hPo0_ob, hPo0_ev, hPo0_sz,
      hPa0_ob, hPa0_ev, hPa0_sz⟩ := ss01_thm14_multipointer_obdd_ub hk hnt_pos
    let Px := xorKBPCastVars hnt_le Px0
    let Po := orKBPCastVars hnt_le Po0
    let Pa := andKBPCastVars hnt_le Pa0
    have hPx_ob : Px.IsOBDD := fun i => let ⟨π, hπ⟩ := hPx0_ob i; ⟨extendPerm hnt_le π, detBPCastVars_isOBDD hπ⟩
    have hPo_ob : Po.IsOBDD := fun i => let ⟨π, hπ⟩ := hPo0_ob i; ⟨extendPerm hnt_le π, detBPCastVars_isOBDD hπ⟩
    have hPa_ob : AndKBPOBDD Pa := fun i => let ⟨π, hπ⟩ := hPa0_ob i; ⟨extendPerm hnt_le π, detBPCastVars_isOBDD hπ⟩
    have hPx_sz : Px.size ≤ 17 * (k + 1) * (nTilde n k) ^ (k + 2) := by
      have hsz : Px.size = Px0.size := by
        unfold XorKBP.size Px xorKBPCastVars
        congr 1; exact Finset.sum_congr rfl fun i _ => (roBPCastVars_spec hnt_le (Px0.branches i)).1
      exact hsz ▸ hPx0_sz
    have hPo_sz : Po.size ≤ 17 * (k + 1) * (nTilde n k) ^ (k + 2) := by
      have hsz : Po.size = Po0.size := by
        unfold OrKBP.size Po orKBPCastVars
        congr 1; exact Finset.sum_congr rfl fun i _ => (roBPCastVars_spec hnt_le (Po0.branches i)).1
      exact hsz ▸ hPo0_sz
    have hPa_sz : Pa.size ≤ 17 * (k + 1) * (nTilde n k) ^ (k + 2) := by
      have hsz : Pa.size = Pa0.size := by
        unfold AndKBP.size Pa andKBPCastVars
        congr 1; exact Finset.sum_congr rfl fun i _ => (roBPCastVars_spec hnt_le (Pa0.branches i)).1
      exact hsz ▸ hPa0_sz
    have hPx_ev : ∀ x, Px.eval x = fnkPad n k x := fun x => by
      unfold XorKBP.eval Px xorKBPCastVars
      have hsum : (∑ i : Fin (k + 1), if (roBPCastVars hnt_le (Px0.branches i)).eval x then (1 : ZMod 2) else 0) =
          ∑ i : Fin (k + 1), if (Px0.branches i).eval (fun j => x ⟨j.1, lt_of_lt_of_le j.isLt hnt_le⟩)
            then (1 : ZMod 2) else 0 :=
        Finset.sum_congr rfl fun i _ => by rw [(roBPCastVars_spec hnt_le (Px0.branches i)).2]
      rw [hsum]
      change Px0.eval (fun j => x ⟨j.1, lt_of_lt_of_le j.isLt hnt_le⟩) = _
      rw [hPx0_ev]; simp [fnkPad, hn]
    have hPo_ev : ∀ x, Po.eval x = gnkPad n k x := fun x => by
      unfold OrKBP.eval Po orKBPCastVars
      have h1 : (∃ i : Fin (k + 1), (roBPCastVars hnt_le (Po0.branches i)).eval x = true) ↔
          ∃ i : Fin (k + 1), (Po0.branches i).eval (fun j => x ⟨j.1, lt_of_lt_of_le j.isLt hnt_le⟩) = true := by
        constructor <;> rintro ⟨i, hi⟩ <;> exact ⟨i, by simpa [(roBPCastVars_spec hnt_le (Po0.branches i)).2] using hi⟩
      rw [decide_eq_decide.mpr h1]
      change Po0.eval (fun j => x ⟨j.1, lt_of_lt_of_le j.isLt hnt_le⟩) = _
      rw [hPo0_ev]; simp [gnkPad, hn]
    have hPa_ev : ∀ x, Pa.eval x = !gnkPad n k x := fun x => by
      unfold AndKBP.eval Pa andKBPCastVars
      have h1 : (∀ i : Fin (k + 1), (roBPCastVars hnt_le (Pa0.branches i)).eval x = true) ↔
          ∀ i : Fin (k + 1), (Pa0.branches i).eval (fun j => x ⟨j.1, lt_of_lt_of_le j.isLt hnt_le⟩) = true := by
        constructor <;> intro ha i <;> simpa [(roBPCastVars_spec hnt_le (Pa0.branches i)).2] using ha i
      rw [decide_eq_decide.mpr h1]
      change Pa0.eval (fun j => x ⟨j.1, lt_of_lt_of_le j.isLt hnt_le⟩) = _
      rw [hPa0_ev]; simp [gnkPad, hn]
    have hmul2k : 17 * (k + 1) * (nTilde n k) ^ (k + 2) ≤ 17 * 2 ^ k * (nTilde n k) ^ (k + 2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 17 (hk_pow2 k))
    refine ⟨Px, Po, Pa, hPx_ob, hPx_ev, hPx_sz, le_trans hPx_sz hmul2k,
      hPo_ob, hPo_ev, hPo_sz, le_trans hPo_sz hmul2k,
      hPa_ob, hPa_ev, hPa_sz, le_trans hPa_sz hmul2k,
      nTilde_pow_k2_pow_k_le hn hk, fun hk1 => ?_, fun hk2 => ?_⟩
    · subst hk1
      calc 17 * (1 + 1) * (nTilde n 1) ^ (1 + 2) = 34 * (nTilde n 1) ^ 3 := by ring
        _ ≤ 34 * n ^ 3 := Nat.mul_le_mul_left 34 (Nat.pow_le_pow_left hnt_le 3)
    · exact le_trans hmul2k (Nat.mul_le_mul_left _ (nTilde_pow_k2_le_sq hn hk2))
  have hpart2 : ∀ A d : Nat, ∃ n₀ : Nat, ∀ {n k : Nat}, n₀ ≤ n → 1 ≤ k →
      9 * k ^ 2 ≤ 4 * Nat.log 2 n →
      (∀ P : XorKBP n k, (∀ x, P.eval x = fnkPad n k x) → A * n ^ d < P.size) ∧
      (∀ P : OrKBP n k, (∀ x, P.eval x = gnkPad n k x) → A * n ^ d < P.size) ∧
      (∀ P : AndKBP n k, (∀ x, P.eval x = !gnkPad n k x) → A * n ^ d < P.size) := by
    intro A d
    obtain ⟨L₀, hL₀⟩ := poly_log_le_exp_sqrt_div7 (4 * (Nat.log 2 (3 * A + 1) + d + 9)) 6
    refine ⟨2 ^ (max L₀ 3), fun {n k} hn hk h9 => ?_⟩
    have hn_pos : 1 ≤ n := le_trans (Nat.pow_pos (by decide)) hn
    have hL_ge : max L₀ 3 ≤ Nat.log 2 n :=
      (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hn
    have hL₀' : L₀ ≤ Nat.log 2 n := le_trans (le_max_left _ _) hL_ge
    have hL_alg : 4 * (Nat.log 2 n) ^ 4 * ((Nat.log 2 (3 * A + 1) + d + 9) * (Nat.log 2 n + 1) ^ 2) ≤
        2 ^ (Nat.sqrt (Nat.log 2 n) / 7) := by
      have hle4 : (Nat.log 2 n) ^ 4 ≤ (Nat.log 2 n + 1) ^ 4 := Nat.pow_le_pow_left (Nat.le_succ _) 4
      calc 4 * (Nat.log 2 n) ^ 4 * ((Nat.log 2 (3 * A + 1) + d + 9) * (Nat.log 2 n + 1) ^ 2)
          = (4 * (Nat.log 2 (3 * A + 1) + d + 9)) * ((Nat.log 2 n) ^ 4 * (Nat.log 2 n + 1) ^ 2) := by ring
        _ ≤ (4 * (Nat.log 2 (3 * A + 1) + d + 9)) * ((Nat.log 2 n + 1) ^ 4 * (Nat.log 2 n + 1) ^ 2) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hle4)
        _ = (4 * (Nat.log 2 (3 * A + 1) + d + 9)) * (Nat.log 2 n + 1) ^ 6 := by rw [← Nat.pow_add]
        _ ≤ 2 ^ (Nat.sqrt (Nat.log 2 n) / 7) := hL₀ (Nat.log 2 n) hL₀'
    have hptr := ptr_lb_exceeds_poly hk hn_pos h9 hL_alg
    have hnt_le : nTilde n k ≤ n := nTilde_le_self hn_pos
    have hℓ_pos : 1 ≤ Nat.log 2 n / k := by
      have hk_sq : k ≤ k ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left k hk
      have hk_le_L : k ≤ Nat.log 2 n := by omega
      exact (Nat.le_div_iff_mul_le hk).mpr (by simpa using hk_le_L)
    have hnt_pow : nTilde n k = 2 ^ (Nat.log 2 n / k) := by
      simp [nTilde, max_eq_right hk]
    have hnt_le' : 2 ^ (Nat.log 2 n / k) ≤ n := hnt_pow ▸ hnt_le
    have hfnk_cast : ∀ (m₁ m₂ : Nat) (heq : m₁ = m₂) (f : Fin m₁ → Bool) (g : Fin m₂ → Bool),
        (∀ i : Fin m₁, f i = g ⟨i.1, heq ▸ i.isLt⟩) → fnk m₁ k f = fnk m₂ k g := by
      rintro m₁ _ rfl f g hfg; congr 1; funext i; exact hfg i
    have hgnk_cast : ∀ (m₁ m₂ : Nat) (heq : m₁ = m₂) (f : Fin m₁ → Bool) (g : Fin m₂ → Bool),
        (∀ i : Fin m₁, f i = g ⟨i.1, heq ▸ i.isLt⟩) → gnk m₁ k f = gnk m₂ k g := by
      rintro m₁ _ rfl f g hfg; congr 1; funext i; exact hfg i
    have hcontra : ∀ sz : Nat, sz ≤ A * n ^ d →
        2 ^ ((ptrBlockSize (2 ^ (Nat.log 2 n / k)) k / 2 - 2) / k / 4 ^ k) <
          2 * ((2 * 2 ^ (Nat.log 2 n / k) + 1) * sz) ^ k → False := fun sz hsz hlb => by
      have hrhs : 2 * ((2 * 2 ^ (Nat.log 2 n / k) + 1) * sz) ^ k ≤
          2 * ((2 * 2 ^ (Nat.log 2 n / k) + 1) * (A * n ^ d)) ^ k :=
        Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hsz) k)
      have hptr' : 2 * ((2 * 2 ^ (Nat.log 2 n / k) + 1) * (A * n ^ d)) ^ k ≤
          2 ^ ((ptrBlockSize (2 ^ (Nat.log 2 n / k)) k / 2 - 2) / k / 4 ^ k) := by
        simpa [hnt_pow] using hptr
      omega
    refine ⟨fun P hP => ?_, fun P hP => ?_, fun P hP => ?_⟩
    · by_contra hle
      let P' := xorKBPRestrictPrefix hnt_le' P
      have hP'ev : ∀ y, P'.eval y = fnk (2 ^ (Nat.log 2 n / k)) k y := fun y => by
        rw [(xorKBPRestrictPrefix_spec hnt_le' P).2 y, hP]; simp only [fnkPad, hn_pos, ↓reduceDIte]
        exact hfnk_cast (nTilde n k) (2 ^ (Nat.log 2 n / k)) hnt_pow _ _ fun i => by
          simp [padZero, show i.1 < 2 ^ (Nat.log 2 n / k) from hnt_pow ▸ i.isLt]
      exact hcontra P'.size ((xorKBPRestrictPrefix_spec hnt_le' P).1 ▸ Nat.le_of_not_lt hle)
        (ss01_thm12_fnk_xor_k_lb hℓ_pos hk P' hP'ev)
    · by_contra hle
      let P' := orKBPRestrictPrefix hnt_le' P
      have hP'ev : ∀ y, P'.eval y = gnk (2 ^ (Nat.log 2 n / k)) k y := fun y => by
        rw [(orKBPRestrictPrefix_spec hnt_le' P).2 y, hP]; simp only [gnkPad, hn_pos, ↓reduceDIte]
        exact hgnk_cast (nTilde n k) (2 ^ (Nat.log 2 n / k)) hnt_pow _ _ fun i => by
          simp [padZero, show i.1 < 2 ^ (Nat.log 2 n / k) from hnt_pow ▸ i.isLt]
      exact hcontra P'.size ((orKBPRestrictPrefix_spec hnt_le' P).1 ▸ Nat.le_of_not_lt hle)
        (ss01_thm13_gnk_or_k_lb hℓ_pos hk P' hP'ev)
    · by_contra hle
      let P' := andKBPRestrictPrefix hnt_le' P
      have hP'ev : ∀ y, P'.eval y = !gnk (2 ^ (Nat.log 2 n / k)) k y := fun y => by
        rw [(andKBPRestrictPrefix_spec hnt_le' P).2 y, hP]; simp only [gnkPad, hn_pos, ↓reduceDIte]
        congr 1; exact hgnk_cast (nTilde n k) (2 ^ (Nat.log 2 n / k)) hnt_pow _ _ fun i => by
          simp [padZero, show i.1 < 2 ^ (Nat.log 2 n / k) from hnt_pow ▸ i.isLt]
      exact hcontra P'.size ((andKBPRestrictPrefix_spec hnt_le' P).1 ▸ Nat.le_of_not_lt hle)
        (ss01_thm13_not_gnk_and_k_lb hℓ_pos hk P' hP'ev)
  refine ⟨hpart1, hpart2, fun k hk => ?_⟩
  have hk_ub : ∀ n : Nat, 1 ≤ n →
      ∃ (Px : XorKBP n (k + 1)) (Po : OrKBP n (k + 1)) (Pa : AndKBP n (k + 1)),
        Px.IsOBDD ∧ (∀ x, Px.eval x = fnkPad n k x) ∧ Px.size ≤ 17 * 2 ^ k * n ^ 3 ∧
        Po.IsOBDD ∧ (∀ x, Po.eval x = gnkPad n k x) ∧ Po.size ≤ 17 * 2 ^ k * n ^ 3 ∧
        AndKBPOBDD Pa ∧ (∀ x, Pa.eval x = !gnkPad n k x) ∧ Pa.size ≤ 17 * 2 ^ k * n ^ 3 := by
    intro n hn
    obtain ⟨Px, Po, Pa, h1, h2, _, h4, h5, h6, _, h8, h9, h10, _, h12, _, h14, h15⟩ := hpart1 hk hn
    have hpoly : 17 * 2 ^ k * (nTilde n k) ^ (k + 2) ≤ 17 * 2 ^ k * n ^ 3 := by
      by_cases hk1 : k = 1
      · subst hk1
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (nTilde_le_self hn) 3)
      · have hk2 : 2 ≤ k := by omega
        have hn23 : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right hn (by decide)
        have hsq := h15 hk2
        have hm1 : 17 * 2 ^ k * (nTilde n k) ^ (k + 2) ≤ 17 * 2 ^ k * n ^ 2 :=
          Nat.mul_le_mul_left _ (nTilde_pow_k2_le_sq hn hk2)
        exact le_trans hm1 (Nat.mul_le_mul_left _ hn23)
    exact ⟨Px, Po, Pa, h1, h2, le_trans h4 hpoly, h5, h6, le_trans h8 hpoly, h9, h10, le_trans h12 hpoly⟩
  have hwitness_lb : ∀ A d : Nat, ∃ N : Nat, 1 ≤ N ∧
      (∀ P : XorKBP N k, (∀ x, P.eval x = fnkPad N k x) → A * N ^ d < P.size) ∧
      (∀ P : OrKBP N k, (∀ x, P.eval x = gnkPad N k x) → A * N ^ d < P.size) ∧
      (∀ P : AndKBP N k, (∀ x, P.eval x = !gnkPad N k x) → A * N ^ d < P.size) := by
    intro A d
    obtain ⟨n₀, hn₀⟩ := hpart2 A d
    let N := max n₀ (2 ^ (9 * k ^ 2))
    have hN1 : 1 ≤ N := le_trans (Nat.pow_pos (by decide)) (le_max_right _ _)
    have hN_log : 9 * k ^ 2 ≤ Nat.log 2 N :=
      (Nat.le_log_iff_pow_le (by decide) (Nat.ne_of_gt hN1)).mpr (le_max_right _ _)
    exact ⟨N, hN1, hn₀ (le_max_left _ _) hk (by omega)⟩
  refine ⟨⟨fun _ => inPolyXorKBP_mono, ⟨fun n => fnkPad n k,
      ⟨17 * 2 ^ k, 3, fun n hn => let ⟨Px, _, _, h1, h2, h3, _⟩ := hk_ub n hn; ⟨Px, h1, h2, h3⟩⟩,
      fun ⟨A, d, hA⟩ => let ⟨N, hN1, hlb, _⟩ := hwitness_lb A d
        let ⟨P, hPev, hPsz⟩ := hA N hN1; absurd hPsz (not_le_of_gt (hlb P hPev))⟩⟩,
    ⟨fun _ => inPolyOrKBP_mono, ⟨fun n => gnkPad n k,
      ⟨17 * 2 ^ k, 3, fun n hn => let ⟨_, Po, _, _, _, _, h5, h6, h7, _⟩ := hk_ub n hn; ⟨Po, h5, h6, h7⟩⟩,
      fun ⟨A, d, hA⟩ => let ⟨N, hN1, _, hlb, _⟩ := hwitness_lb A d
        let ⟨P, hPev, hPsz⟩ := hA N hN1; absurd hPsz (not_le_of_gt (hlb P hPev))⟩⟩,
    ⟨fun _ => inPolyAndKBP_mono, ⟨fun n x => !gnkPad n k x,
      ⟨17 * 2 ^ k, 3, fun n hn => let ⟨_, _, Pa, _, _, _, _, _, _, h9, h10, h11⟩ := hk_ub n hn
        ⟨Pa, h9, h10, h11⟩⟩,
      fun ⟨A, d, hA⟩ => let ⟨N, hN1, _, _, hlb⟩ := hwitness_lb A d
        let ⟨P, hPev, hPsz⟩ := hA N hN1; absurd hPsz (not_le_of_gt (hlb P hPev))⟩⟩⟩

end HierarchyThm15

/-! ## Section 3: `Type 0` Anchors (`BoolBP`, `SemanticNBP`, `BinaryMachine`) -/

section Type0Anchors

private def detBPIsSink {n : Nat} (P : DetBP n) (s : Fin P.size) : Bool :=
  match P.nodes[s.1]'s.isLt with
  | .sink _ => true
  | .branch _ _ _ => false

private def detBPVar {n : Nat} (hn : 0 < n) (P : DetBP n) (s : Fin P.size) : Fin n :=
  match P.nodes[s.1]'s.isLt with
  | .sink _ => ⟨0, hn⟩
  | .branch v _ _ => v

private def detBPNext {n : Nat} (P : DetBP n) (s : Fin P.size) (b : Bool) : Fin P.size :=
  match hnd : P.nodes[s.1]'s.isLt with
  | .sink _ => s
  | .branch v lo hi =>
      have hch := P.children_lt s.1 s.isLt v lo hi hnd
      if b then ⟨hi, hch.2⟩ else ⟨lo, hch.1⟩

private def detBPOut {n : Nat} (P : DetBP n) (s : Fin P.size) : Bool :=
  match P.nodes[s.1]'s.isLt with
  | .sink b => b
  | .branch _ _ _ => false

private def detBPStepNode {n : Nat} (P : DetBP n) (x : Fin n → Bool) (u : Fin P.size) : Fin P.size :=
  match hnd : P.nodes[u.1]'u.isLt with
  | .sink _ => u
  | .branch v lo hi =>
      have hch := P.children_lt u.1 u.isLt v lo hi hnd
      if x v then ⟨hi, hch.2⟩ else ⟨lo, hch.1⟩

private def detBPTraceRaw {n : Nat} (P : DetBP n) (x : Fin n → Bool) (u : Fin P.size) :
    Nat → List (Nat × Fin n × Bool)
  | 0 => []
  | t + 1 =>
      match hnd : P.nodes[u.1]'u.isLt with
      | .sink _ => []
      | .branch v lo hi =>
          have hch := P.children_lt u.1 u.isLt v lo hi hnd
          (u.1, v, x v) :: detBPTraceRaw P x (if x v then ⟨hi, hch.2⟩ else ⟨lo, hch.1⟩) t

private theorem detBPIsSink_sink {n : Nat} {P : DetBP n} {u : Fin P.size} {b : Bool}
    (h : P.nodes[u.1]'u.isLt = .sink b) : detBPIsSink P u = true := by
  dsimp only [detBPIsSink]; split <;> [rfl; (next h' => rw [h] at h'; cases h')]

private theorem detBPIsSink_branch {n : Nat} {P : DetBP n} {u : Fin P.size} {v : Fin n} {lo hi : Nat}
    (h : P.nodes[u.1]'u.isLt = .branch v lo hi) : detBPIsSink P u = false := by
  dsimp only [detBPIsSink]; split <;> [(next h' => rw [h] at h'; cases h'); rfl]

private theorem detBPOut_sink {n : Nat} {P : DetBP n} {u : Fin P.size} {b : Bool}
    (h : P.nodes[u.1]'u.isLt = .sink b) : detBPOut P u = b := by
  dsimp only [detBPOut]; split
  · next b' h' => rw [h] at h'; injection h' with hb; exact hb.symm
  · next h' => rw [h] at h'; cases h'

private theorem detBPVar_branch {n : Nat} (hn : 0 < n) {P : DetBP n} {u : Fin P.size}
    {v : Fin n} {lo hi : Nat} (h : P.nodes[u.1]'u.isLt = .branch v lo hi) : detBPVar hn P u = v := by
  dsimp only [detBPVar]; split
  · next h' => rw [h] at h'; cases h'
  · next v' _ _ h' => rw [h] at h'; injection h' with hv; exact hv.symm

private theorem detBPNext_branch {n : Nat} {P : DetBP n} {u : Fin P.size} (b : Bool)
    {v : Fin n} {lo hi : Nat} (h : P.nodes[u.1]'u.isLt = .branch v lo hi) :
    detBPNext P u b = let hch := P.children_lt u.1 u.isLt v lo hi h; if b then ⟨hi, hch.2⟩ else ⟨lo, hch.1⟩ := by
  dsimp only [detBPNext]; split
  · next h' => rw [h] at h'; cases h'
  · next v' lo' hi' h' => rw [h] at h'; injection h' with hv hlo hhi; subst hv hlo hhi; rfl

private theorem detBPStepNode_sink {n : Nat} {P : DetBP n} (x : Fin n → Bool) {u : Fin P.size} {b : Bool}
    (h : P.nodes[u.1]'u.isLt = .sink b) : detBPStepNode P x u = u := by
  dsimp only [detBPStepNode]; split <;> [rfl; (next h' => rw [h] at h'; cases h')]

private theorem detBPStepNode_branch {n : Nat} {P : DetBP n} (x : Fin n → Bool) {u : Fin P.size}
    {v : Fin n} {lo hi : Nat} (h : P.nodes[u.1]'u.isLt = .branch v lo hi) :
    detBPStepNode P x u =
      let hch := P.children_lt u.1 u.isLt v lo hi h; if x v then ⟨hi, hch.2⟩ else ⟨lo, hch.1⟩ := by
  dsimp only [detBPStepNode]; split
  · next h' => rw [h] at h'; cases h'
  · next v' lo' hi' h' => rw [h] at h'; injection h' with hv hlo hhi; subst hv hlo hhi; rfl

private theorem detBPTraceRaw_sink {n : Nat} {P : DetBP n} (x : Fin n → Bool) (t : Nat) {u : Fin P.size}
    {b : Bool} (h : P.nodes[u.1]'u.isLt = .sink b) : detBPTraceRaw P x u (t + 1) = [] := by
  dsimp only [detBPTraceRaw]; split <;> [rfl; (next h' => rw [h] at h'; cases h')]

private theorem detBPTraceRaw_branch {n : Nat} {P : DetBP n} (x : Fin n → Bool) (t : Nat) {u : Fin P.size}
    {v : Fin n} {lo hi : Nat} (h : P.nodes[u.1]'u.isLt = .branch v lo hi) :
    detBPTraceRaw P x u (t + 1) = let hch := P.children_lt u.1 u.isLt v lo hi h
      (u.1, v, x v) :: detBPTraceRaw P x (if x v then ⟨hi, hch.2⟩ else ⟨lo, hch.1⟩) t := by
  dsimp only [detBPTraceRaw]; split
  · next h' => rw [h] at h'; cases h'
  · next v' lo' hi' h' => rw [h] at h'; injection h' with hv hlo hhi; subst hv hlo hhi; rfl

private theorem detBPTraceRaw_spec {n : Nat} (P : DetBP n) (x : Fin n → Bool) :
    ∀ (t : Nat) (u : Fin P.size),
      let st := (detBPStepNode P x)^[t] u
      let tr := detBPTraceRaw P x u t
      P.Walk u.1 st.1 tr ∧ DetBP.WalkConsistent x tr ∧
      (detBPIsSink P st = true → detBPOut P st = P.evalFrom x st.1 st.isLt) ∧
      (detBPIsSink P st = false → tr.length = t)
  | 0, u => by
      dsimp only [Function.iterate_zero_apply]
      refine ⟨⟨rfl, u.isLt⟩, (fun _ h => by cases h), (fun his => ?_), fun _ => rfl⟩
      cases hnd : P.nodes[u.1]'u.isLt with
      | sink b => exact (detBPOut_sink hnd).trans (P.evalFrom_sink x u.isLt hnd).symm
      | branch _ _ _ => rw [detBPIsSink_branch hnd] at his; cases his
  | t + 1, u => by
      rw [Function.iterate_succ_apply]
      cases hnd : P.nodes[u.1]'u.isLt with
      | sink b =>
          have hstep : detBPStepNode P x u = u := detBPStepNode_sink x hnd
          have hfix : ∀ k, (detBPStepNode P x)^[k] u = u := fun k => by
            induction k with
            | zero => rfl
            | succ k ihk => rw [Function.iterate_succ_apply', ihk, hstep]
          have htr : detBPTraceRaw P x u (t + 1) = [] := detBPTraceRaw_sink x t hnd
          rw [hstep, hfix t, htr]
          refine ⟨⟨rfl, u.isLt⟩, (fun _ h => by cases h),
            (fun _ => (detBPOut_sink hnd).trans (P.evalFrom_sink x u.isLt hnd).symm),
            (fun hf => by rw [detBPIsSink_sink hnd] at hf; cases hf)⟩
      | branch v lo hi =>
          have hch := P.children_lt u.1 u.isLt v lo hi hnd
          let u' : Fin P.size := if x v then ⟨hi, hch.2⟩ else ⟨lo, hch.1⟩
          have hstep : detBPStepNode P x u = u' := detBPStepNode_branch x hnd
          have htr : detBPTraceRaw P x u (t + 1) = (u.1, v, x v) :: detBPTraceRaw P x u' t :=
            detBPTraceRaw_branch x t hnd
          have ih := detBPTraceRaw_spec P x t u'
          have hu'val : u'.1 = if x v then hi else lo := by dsimp only [u']; cases x v <;> rfl
          rw [hstep, htr]
          refine ⟨⟨rfl, u.isLt, lo, hi, hnd, by simpa [hu'val] using ih.1⟩, fun e he => ?_,
            ih.2.2.1, fun hfn => by simp [ih.2.2.2 hfn]⟩
          rcases List.mem_cons.mp he with rfl | he'
          · rfl
          · exact ih.2.1 e he'

private theorem detBP_iter_halts {n : Nat} (P : DetBP n) (x : Fin n → Bool) :
    detBPIsSink P ((detBPStepNode P x)^[P.size] ⟨P.start, P.start_lt⟩) = true := by
  by_contra hfn
  have hfn' := Bool.eq_false_iff.mpr hfn
  have htr := detBPTraceRaw_spec P x P.size ⟨P.start, P.start_lt⟩
  have hlen := htr.2.2.2 hfn'
  have hnd := detBP_walk_nodes_nodup P htr.1
  let st := (detBPStepNode P x)^[P.size] ⟨P.start, P.start_lt⟩
  let tr := detBPTraceRaw P x ⟨P.start, P.start_lt⟩ P.size
  have hnot : st.1 ∉ tr.map Prod.fst := fun hm => by
    rw [List.mem_map] at hm; rcases hm with ⟨s, hs, hst⟩
    exact Nat.lt_irrefl _ (hst ▸ hnd.2.2 s hs)
  have hnodup : (st.1 :: tr.map Prod.fst).Nodup := List.nodup_cons.mpr ⟨hnot, hnd.1⟩
  have hsub : (st.1 :: tr.map Prod.fst).toFinset ⊆ Finset.range P.size := fun v hv => by
    rw [List.mem_toFinset, List.mem_cons] at hv
    rcases hv with rfl | hv'
    · exact Finset.mem_range.mpr st.isLt
    · rw [List.mem_map] at hv'; rcases hv' with ⟨s, hs, rfl⟩
      exact Finset.mem_range.mpr (hnd.2.1 s hs).2
  have hcard : (st.1 :: tr.map Prod.fst).length ≤ P.size := by
    rw [← List.toFinset_card_of_nodup hnodup]
    exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_range])
  dsimp only [tr] at hcard
  simp only [List.length_cons, List.length_map, hlen] at hcard
  omega

private theorem stepFrom_eq_iter {n : Nat} (hn : 0 < n) (P : DetBP n) (x : Fin n → Bool)
    (u : Fin P.size) (t : Nat) :
    PNP.Ajtai05BooleanBPCore.stepFrom (detBPIsSink P) (detBPVar hn P) (detBPNext P) x u t =
      (detBPStepNode P x)^[t] u := by
  induction t with
  | zero => rfl
  | succ t ih =>
      simp only [PNP.Ajtai05BooleanBPCore.stepFrom, ih, Function.iterate_succ_apply']
      cases hnd : P.nodes[((detBPStepNode P x)^[t] u).1]'((detBPStepNode P x)^[t] u).isLt with
      | sink b => rw [detBPIsSink_sink hnd, detBPStepNode_sink x hnd]; rfl
      | branch v lo hi =>
          simp only [detBPIsSink_branch hnd, detBPVar_branch hn hnd, detBPNext_branch _ hnd,
            detBPStepNode_branch x hnd, Bool.false_eq_true, ↓reduceIte]

/-- Constructive embedding of any `SyntacticROBP n` (`0 < n`) into
`Ajtai05BooleanBPCore.BoolBP n` preserving node count, evaluation, and syntactic read-once (`IsReadK 1`). -/
def syntacticROBPToBoolBP {n : Nat} (hn : 0 < n) (P : SyntacticROBP n) :
    PNP.Ajtai05BooleanBPCore.BoolBP n where
  size := P.toDetBP.size
  size_pos := P.toDetBP.size_pos
  length := P.toDetBP.size
  start := ⟨P.toDetBP.start, P.toDetBP.start_lt⟩
  isSink := detBPIsSink P.toDetBP
  var := detBPVar hn P.toDetBP
  next := detBPNext P.toDetBP
  out := detBPOut P.toDetBP
  halts x := by
    rw [stepFrom_eq_iter]
    exact detBP_iter_halts P.toDetBP x

private theorem detBPTraceRaw_var_at {n : Nat} (hn : 0 < n) (P : DetBP n) (x : Fin n → Bool) :
    ∀ (t k : Nat) (u : Fin P.size), k < t →
      detBPIsSink P ((detBPStepNode P x)^[k] u) = false →
      let tr := detBPTraceRaw P x u t
      ∃ hk : k < tr.length, detBPVar hn P ((detBPStepNode P x)^[k] u) = tr[k].2.1
  | 0, _, _, hlt, _ => by omega
  | t + 1, 0, u, _, hns => by
      rw [Function.iterate_zero_apply] at hns ⊢
      cases hnd : P.nodes[u.1]'u.isLt with
      | sink _ => rw [detBPIsSink_sink hnd] at hns; cases hns
      | branch v lo hi =>
          rw [detBPTraceRaw_branch x t hnd, detBPVar_branch hn hnd]
          exact ⟨by simp, rfl⟩
  | t + 1, k + 1, u, hlt, hns => by
      rw [Function.iterate_succ_apply] at hns ⊢
      cases hnd : P.nodes[u.1]'u.isLt with
      | sink _ =>
          have hstep : detBPStepNode P x u = u := detBPStepNode_sink x hnd
          have hfix : ∀ m, (detBPStepNode P x)^[m] u = u := fun m => by
            induction m with
            | zero => rfl
            | succ m ihm => rw [Function.iterate_succ_apply', ihm, hstep]
          rw [hstep, hfix k] at hns; rw [detBPIsSink_sink hnd] at hns; cases hns
      | branch v lo hi =>
          have hch := P.children_lt u.1 u.isLt v lo hi hnd
          let u' : Fin P.size := if x v then ⟨hi, hch.2⟩ else ⟨lo, hch.1⟩
          have hstep : detBPStepNode P x u = u' := detBPStepNode_branch x hnd
          rw [hstep] at hns ⊢
          obtain ⟨hk, hvar⟩ := detBPTraceRaw_var_at hn P x t k u' (by omega) hns
          have htr : detBPTraceRaw P x u (t + 1) = (u.1, v, x v) :: detBPTraceRaw P x u' t :=
            detBPTraceRaw_branch x t hnd
          have hget_eq : ∀ {xs ys : List (Nat × Fin n × Bool)} (hxy : xs = ys)
              (h1 : k + 1 < xs.length) (h2 : k + 1 < ys.length), xs[k + 1] = ys[k + 1] := by
            rintro xs _ rfl _ _; rfl
          refine ⟨by simp [htr]; omega, ?_⟩
          rw [hget_eq htr _ (by rw [List.length_cons]; omega)]
          exact hvar

private theorem list_nodup_getElem_inj {α : Type*} : ∀ {l : List α} (_ : l.Nodup) {i j : Nat}
    (hi : i < l.length) (hj : j < l.length), l[i] = l[j] → i = j
  | [], _, _, _, hi, _, _ => by cases hi
  | _ :: _, _, 0, 0, _, _, _ => rfl
  | a :: xs, hnd, 0, j + 1, _, hj, heq => by
      have hj' : j < xs.length := by simp at hj; omega
      have hm : xs[j]'hj' ∈ xs := List.getElem_mem hj'
      have heq' : a = xs[j]'hj' := heq
      rw [← heq'] at hm; exact absurd hm (List.nodup_cons.mp hnd).1
  | a :: xs, hnd, i + 1, 0, hi, _, heq => by
      have hi' : i < xs.length := by simp at hi; omega
      have hm : xs[i]'hi' ∈ xs := List.getElem_mem hi'
      have heq' : xs[i]'hi' = a := heq
      rw [heq'] at hm; exact absurd hm (List.nodup_cons.mp hnd).1
  | _ :: _, hnd, i + 1, j + 1, hi, hj, heq =>
      congrArg Nat.succ (list_nodup_getElem_inj (List.nodup_cons.mp hnd).2 _ _ heq)

/-- `syntacticROBPToBoolBP` computes `P.eval` and satisfies `BoolBP.IsReadK 1`. -/
theorem syntacticROBPToBoolBP_spec {n : Nat} (hn : 0 < n) (P : SyntacticROBP n) :
    (syntacticROBPToBoolBP hn P).size = P.size ∧
    (syntacticROBPToBoolBP hn P).Computes P.eval ∧
    (syntacticROBPToBoolBP hn P).IsReadK 1 := by
  refine ⟨rfl, fun x => ?_, fun x v => ?_⟩
  · dsimp only [PNP.Ajtai05BooleanBPCore.BoolBP.eval, PNP.Ajtai05BooleanBPCore.BoolBP.stateAt,
      syntacticROBPToBoolBP]
    rw [stepFrom_eq_iter hn P.toDetBP x ⟨P.toDetBP.start, P.toDetBP.start_lt⟩ P.toDetBP.size]
    have htr := detBPTraceRaw_spec P.toDetBP x P.toDetBP.size ⟨P.toDetBP.start, P.toDetBP.start_lt⟩
    have hout := htr.2.2.1 (detBP_iter_halts P.toDetBP x)
    exact hout.trans (P.toDetBP.evalFrom_eq_of_walk htr.1 htr.2.1).symm
  · rw [Finset.card_le_one]
    intro t₁ ht₁ t₂ ht₂
    rw [Finset.mem_filter, Finset.mem_range] at ht₁ ht₂
    let tr := detBPTraceRaw P.toDetBP x ⟨P.toDetBP.start, P.toDetBP.start_lt⟩ P.toDetBP.size
    have htr := detBPTraceRaw_spec P.toDetBP x P.toDetBP.size ⟨P.toDetBP.start, P.toDetBP.start_lt⟩
    have hstep_at : ∀ t (ht : t < P.toDetBP.size),
        (syntacticROBPToBoolBP hn P).isSink ((syntacticROBPToBoolBP hn P).stateAt x t) = false →
        (syntacticROBPToBoolBP hn P).var ((syntacticROBPToBoolBP hn P).stateAt x t) = v →
        ∃ hk : t < tr.length, tr[t].2.1 = v := fun t ht hns hv => by
      have hst : (syntacticROBPToBoolBP hn P).stateAt x t =
          (detBPStepNode P.toDetBP x)^[t] ⟨P.toDetBP.start, P.toDetBP.start_lt⟩ :=
        stepFrom_eq_iter hn P.toDetBP x ⟨P.toDetBP.start, P.toDetBP.start_lt⟩ t
      have hns' : detBPIsSink P.toDetBP
          ((detBPStepNode P.toDetBP x)^[t] ⟨P.toDetBP.start, P.toDetBP.start_lt⟩) = false := by
        change (syntacticROBPToBoolBP hn P).isSink ((syntacticROBPToBoolBP hn P).stateAt x t) = false at hns
        rwa [hst] at hns
      obtain ⟨hlt, hvar⟩ := detBPTraceRaw_var_at hn P.toDetBP x P.toDetBP.size t
        ⟨P.toDetBP.start, P.toDetBP.start_lt⟩ ht hns'
      refine ⟨hlt, ?_⟩
      change (syntacticROBPToBoolBP hn P).var ((syntacticROBPToBoolBP hn P).stateAt x t) = v at hv
      rw [hst] at hv
      exact hvar.symm.trans hv
    obtain ⟨hlt1, hv1⟩ := hstep_at t₁ ht₁.1 ht₁.2.1 ht₁.2.2
    obtain ⟨hlt2, hv2⟩ := hstep_at t₂ ht₂.1 ht₂.2.1 ht₂.2.2
    let vs := tr.map (fun s => s.2.1)
    have heq : vs[t₁]'(by simpa [vs] using hlt1) = vs[t₂]'(by simpa [vs] using hlt2) := by
      simp only [vs, List.getElem_map]; exact hv1.trans hv2.symm
    exact list_nodup_getElem_inj (P.readOnce _ tr htr.1) _ _ heq

private def nbpDst {n : Nat} (P : DetBP n) (child : Nat) (hchild : child < P.nodes.length) :
    Fin (P.size + 1) :=
  match P.nodes[child]'hchild with
  | .sink true => ⟨P.size, Nat.lt_succ_self P.size⟩
  | .sink false => ⟨child, Nat.lt_succ_of_lt hchild⟩
  | .branch _ _ _ => ⟨child, Nat.lt_succ_of_lt hchild⟩

private theorem nbpDst_sink_true {n : Nat} (P : DetBP n) {c : Nat} (hc : c < P.nodes.length)
    (h : P.nodes[c]'hc = .sink true) : nbpDst P c hc = ⟨P.size, Nat.lt_succ_self P.size⟩ := by
  dsimp only [nbpDst]; split <;> [rfl; (next h' => rw [h] at h'; cases h'); (next h' => rw [h] at h'; cases h')]

private theorem nbpDst_ne_sink_true {n : Nat} (P : DetBP n) {c : Nat} (hc : c < P.nodes.length)
    (h : P.nodes[c]'hc ≠ .sink true) : nbpDst P c hc = ⟨c, Nat.lt_succ_of_lt hc⟩ := by
  dsimp only [nbpDst]; split <;> [(next h' => exact absurd h' h); rfl; rfl]

private theorem nbpDst_congr {n : Nat} (P : DetBP n) {c₁ c₂ : Nat}
    (h₁ : c₁ < P.nodes.length) (h₂ : c₂ < P.nodes.length) (heq : c₁ = c₂) :
    nbpDst P c₁ h₁ = nbpDst P c₂ h₂ := by subst heq; rfl

private def nbpNodeEdges {n : Nat} (P : DetBP n) (u : Fin P.size) :
    List (PNP.SemanticReadOnce.NBPEdge (P.size + 1) n 2) :=
  match hnd : P.nodes[u.1]'u.isLt with
  | .sink _ => []
  | .branch v lo hi =>
      have hch := P.children_lt u.1 u.isLt v lo hi hnd
      [⟨⟨u.1, Nat.lt_succ_of_lt u.isLt⟩, nbpDst P lo hch.1, v, 0⟩,
       ⟨⟨u.1, Nat.lt_succ_of_lt u.isLt⟩, nbpDst P hi hch.2, v, 1⟩]

/-- Constructive epsilon-free embedding of any `SyntacticROBP n` into `SemanticNBP n 2`
(`numVertices = P.size + 1`, handling `n = 0` constant functions cleanly via `start = accept` vs
`start ≠ accept` with empty edge list), preserving `IsSyntacticReadOnce`. -/
def syntacticROBPToSemanticNBP {n : Nat} (P : SyntacticROBP n) :
    PNP.SemanticReadOnce.SemanticNBP n 2 where
  numVertices := P.toDetBP.size + 1
  start :=
    match P.toDetBP.nodes[P.toDetBP.start]'P.toDetBP.start_lt with
    | .sink true => ⟨P.toDetBP.size, Nat.lt_succ_self P.toDetBP.size⟩
    | .sink false => ⟨P.toDetBP.start, Nat.lt_succ_of_lt P.toDetBP.start_lt⟩
    | .branch _ _ _ => ⟨P.toDetBP.start, Nat.lt_succ_of_lt P.toDetBP.start_lt⟩
  accept := ⟨P.toDetBP.size, Nat.lt_succ_self P.toDetBP.size⟩
  edges := (List.finRange P.toDetBP.size).flatMap (nbpNodeEdges P.toDetBP)

private theorem semNBP_start_sink_true {n : Nat} (P : SyntacticROBP n)
    (h : P.toDetBP.nodes[P.toDetBP.start]'P.toDetBP.start_lt = .sink true) :
    (syntacticROBPToSemanticNBP P).start = (syntacticROBPToSemanticNBP P).accept := by
  dsimp only [syntacticROBPToSemanticNBP]; split <;> [rfl; (next h' => rw [h] at h'; cases h');
    (next h' => rw [h] at h'; cases h')]

private theorem semNBP_start_ne_sink_true {n : Nat} (P : SyntacticROBP n)
    (h : P.toDetBP.nodes[P.toDetBP.start]'P.toDetBP.start_lt ≠ .sink true) :
    (syntacticROBPToSemanticNBP P).start = ⟨P.toDetBP.start, Nat.lt_succ_of_lt P.toDetBP.start_lt⟩ := by
  dsimp only [syntacticROBPToSemanticNBP]; split <;> [(next h' => exact absurd h' h); rfl; rfl]

private theorem mem_nbp_edges_iff_aux {n : Nat} (P : SyntacticROBP n)
    (e : PNP.SemanticReadOnce.NBPEdge (P.toDetBP.size + 1) n 2) :
    e ∈ (syntacticROBPToSemanticNBP P).edges ↔
      ∃ (hu : e.src.1 < P.toDetBP.size) (lo hi : Nat)
        (hbr : P.toDetBP.nodes[e.src.1]'hu = .branch e.var lo hi),
        let hch := P.toDetBP.children_lt e.src.1 hu e.var lo hi hbr
        (e.val = 0 ∧ e.dst = nbpDst P.toDetBP lo hch.1) ∨
        (e.val = 1 ∧ e.dst = nbpDst P.toDetBP hi hch.2) := by
  change e ∈ (List.finRange P.toDetBP.size).flatMap (nbpNodeEdges P.toDetBP) ↔ _
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨u, _, he⟩
    unfold nbpNodeEdges at he
    split at he
    · cases he
    · rename_i v lo hi hnd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨u.isLt, lo, hi, hnd, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨u.isLt, lo, hi, hnd, Or.inr ⟨rfl, rfl⟩⟩
  · rintro ⟨hu, lo, hi, hnd, hopt⟩
    refine ⟨⟨e.src.1, hu⟩, List.mem_finRange _, ?_⟩
    unfold nbpNodeEdges
    split
    · next heq => rw [hnd] at heq; cases heq
    · next v' lo' hi' heq =>
        rw [hnd] at heq; injection heq with hv hlo hhi
        subst hv hlo hhi
        have hmk : ∀ a b : PNP.SemanticReadOnce.NBPEdge (P.toDetBP.size + 1) n 2,
            a.src = b.src → a.dst = b.dst → a.var = b.var → a.val = b.val → a = b :=
          fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h1 h2 h3 h4 => by subst h1 h2 h3 h4; rfl
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rcases hopt with ⟨hv0, hd⟩ | ⟨hv1, hd⟩
        · left; exact hmk _ _ (Fin.ext rfl) hd rfl hv0
        · right; exact hmk _ _ (Fin.ext rfl) hd rfl hv1

private theorem mem_nbp_edges_iff {n : Nat} (P : SyntacticROBP n)
    (e : PNP.SemanticReadOnce.NBPEdge (syntacticROBPToSemanticNBP P).numVertices n 2) :
    e ∈ (syntacticROBPToSemanticNBP P).edges ↔
      ∃ (hu : e.src.1 < P.toDetBP.size) (lo hi : Nat)
        (hbr : P.toDetBP.nodes[e.src.1]'hu = .branch e.var lo hi),
        let hch := P.toDetBP.children_lt e.src.1 hu e.var lo hi hbr
        (e.val = 0 ∧ e.dst = nbpDst P.toDetBP lo hch.1) ∨
        (e.val = 1 ∧ e.dst = nbpDst P.toDetBP hi hch.2) :=
  mem_nbp_edges_iff_aux P e

private theorem nbp_walk_to_detBP {n : Nat} (P : SyntacticROBP n) :
    ∀ (q : List (PNP.SemanticReadOnce.NBPEdge (syntacticROBPToSemanticNBP P).numVertices n 2))
      (u v : Fin (syntacticROBPToSemanticNBP P).numVertices), u.1 < P.toDetBP.size →
      PNP.SemanticReadOnce.IsWalkFrom (syntacticROBPToSemanticNBP P) u v q →
      ∃ w : Nat,
        P.toDetBP.Walk u.1 w (q.map fun e => (e.src.1, e.var, decide (e.val.1 = 1))) ∧
        (v = (syntacticROBPToSemanticNBP P).accept → P.toDetBP.nodes[w]? = some (.sink true))
  | [], u, v, hu, hw => by
      subst hw; refine ⟨u.1, ⟨rfl, hu⟩, fun hacc => ?_⟩
      have : u.1 = P.toDetBP.size := congrArg Fin.val hacc; omega
  | e :: rest, _u, v, _hu, hw => by
      rcases hw with ⟨he, rfl, hrest⟩
      rw [mem_nbp_edges_iff] at he
      rcases he with ⟨hus, lo, hi, hbr, hopt⟩
      have hch := P.toDetBP.children_lt e.src.1 hus e.var lo hi hbr
      let nxt := if decide (e.val.1 = 1) then hi else lo
      have hnxt_lt : nxt < P.toDetBP.size := by dsimp only [nxt]; split_ifs <;> [exact hch.2; exact hch.1]
      have hdst : e.dst = nbpDst P.toDetBP nxt hnxt_lt := by
        rcases hopt with ⟨hv0, hd⟩ | ⟨hv1, hd⟩
        · simpa [nxt, hv0] using hd
        · simpa [nxt, hv1] using hd
      by_cases hnt : P.toDetBP.nodes[nxt]'hnxt_lt = .sink true
      · have hde_acc : e.dst = (syntacticROBPToSemanticNBP P).accept :=
          hdst.trans (nbpDst_sink_true P.toDetBP hnxt_lt hnt)
        have he_nil : rest = [] := by
          cases rest with
          | nil => rfl
          | cons e' _ =>
              rcases hrest with ⟨he', he's, _⟩; rw [mem_nbp_edges_iff] at he'; rcases he' with ⟨hu', _⟩
              have : e'.src.1 = P.toDetBP.size := by rw [he's, hde_acc]; rfl
              omega
        subst he_nil
        exact ⟨nxt, ⟨rfl, hus, lo, hi, hbr, ⟨rfl, hnxt_lt⟩⟩,
          fun _ => by rw [List.getElem?_eq_getElem hnxt_lt, hnt]⟩
      · have hdst_val := hdst.trans (nbpDst_ne_sink_true P.toDetBP hnxt_lt hnt)
        have hde : e.dst.1 < P.toDetBP.size := by rw [hdst_val]; exact hnxt_lt
        have hdst_eq : e.dst.1 = nxt := by rw [hdst_val]
        obtain ⟨w, hwp, ha⟩ := nbp_walk_to_detBP P rest e.dst v hde hrest
        rw [hdst_eq] at hwp
        exact ⟨w, ⟨rfl, hus, lo, hi, hbr, by simpa [nxt] using hwp⟩, ha⟩

private theorem detBP_walk_to_nbp {n : Nat} (P : SyntacticROBP n) (x : Fin n → Fin 2) :
    ∀ (p : List (Nat × Fin n × Bool)) (u w : Nat) (hu : u < P.toDetBP.size), w < P.toDetBP.size →
      p ≠ [] → P.toDetBP.Walk u w p → DetBP.WalkConsistent (fun i => decide ((x i).1 = 1)) p →
      P.toDetBP.nodes[w]? = some (.sink true) →
      ∃ q, PNP.SemanticReadOnce.IsWalkFrom (syntacticROBPToSemanticNBP P)
          ⟨u, Nat.lt_succ_of_lt hu⟩ (syntacticROBPToSemanticNBP P).accept q ∧
        PNP.SemanticReadOnce.PathConsistent x q
  | [], _, _, _, _, hne, _, _, _ => False.elim (hne rfl)
  | s :: rest, u, w, hu, hw, _, hwp, hcons, hsnk => by
      rcases hwp with ⟨rfl, hus, lo, hi, hbr, hrest⟩
      have hch := P.toDetBP.children_lt s.1 hus s.2.1 lo hi hbr
      let nxt := if s.2.2 then hi else lo
      have hnxt_lt : nxt < P.toDetBP.size := by dsimp only [nxt]; split_ifs <;> [exact hch.2; exact hch.1]
      let valF : Fin 2 := if s.2.2 then 1 else 0
      let e : PNP.SemanticReadOnce.NBPEdge (syntacticROBPToSemanticNBP P).numVertices n 2 :=
        ⟨⟨s.1, Nat.lt_succ_of_lt hus⟩, nbpDst P.toDetBP nxt hnxt_lt, s.2.1, valF⟩
      have he_mem : e ∈ (syntacticROBPToSemanticNBP P).edges := by
        rw [mem_nbp_edges_iff]
        refine ⟨hus, lo, hi, hbr, ?_⟩
        cases hs2 : s.2.2
        · left; exact ⟨by dsimp only [e, valF]; simp [hs2],
            nbpDst_congr P.toDetBP hnxt_lt hch.1 (by dsimp only [nxt]; simp [hs2])⟩
        · right; exact ⟨by dsimp only [e, valF]; simp [hs2],
            nbpDst_congr P.toDetBP hnxt_lt hch.2 (by dsimp only [nxt]; simp [hs2])⟩
      have hxv : x s.2.1 = valF := by
        have hc := hcons s List.mem_cons_self
        have h2 := (x s.2.1).isLt
        apply Fin.ext; dsimp only [valF]
        cases hs2 : s.2.2 <;> simp only [hs2, Bool.false_eq_true, ↓reduceIte] at hc ⊢
        · have hne : (x s.2.1).1 ≠ 1 := by simpa using hc
          simp; omega
        · have heq : (x s.2.1).1 = 1 := by simpa using hc
          simp [heq]
      cases rest with
      | nil =>
          rcases hrest with ⟨hnw, _⟩
          have hnt : P.toDetBP.nodes[nxt]'hnxt_lt = .sink true := by
            rw [← hnw, List.getElem?_eq_getElem hnxt_lt] at hsnk; exact Option.some.inj hsnk
          exact ⟨[e], ⟨he_mem, rfl, nbpDst_sink_true P.toDetBP hnxt_lt hnt⟩, fun e' he' => by
            rcases List.mem_singleton.mp he' with rfl; exact hxv⟩
      | cons s' rest' =>
          have hcons' : DetBP.WalkConsistent (fun i => decide ((x i).1 = 1)) (s' :: rest') :=
            fun t ht => hcons t (List.mem_cons_of_mem _ ht)
          obtain ⟨q', hq', hcq'⟩ := detBP_walk_to_nbp P x (s' :: rest') nxt w hnxt_lt hw
            (List.cons_ne_nil _ _) hrest hcons' hsnk
          rcases hrest with ⟨_, hu', _, _, hbr', _⟩
          have h1 : P.toDetBP.nodes[nxt]'hnxt_lt = P.toDetBP.nodes[nxt]'hu' := rfl
          have hdst := nbpDst_ne_sink_true P.toDetBP hnxt_lt (by rw [h1, hbr']; intro h; cases h)
          refine ⟨e :: q', ⟨he_mem, rfl, by dsimp only [e]; rw [hdst]; exact hq'⟩, fun e' he' => ?_⟩
          rcases List.mem_cons.mp he' with rfl | he''
          · exact hxv
          · exact hcq' e' he''

/-- `syntacticROBPToSemanticNBP` preserves size (`P.size + 1`), accepts `P.eval` over `{0, 1}^n`,
and satisfies `SemanticReadOnce.IsSyntacticReadOnce`. -/
theorem syntacticROBPToSemanticNBP_spec {n : Nat} (P : SyntacticROBP n) :
    (syntacticROBPToSemanticNBP P).numVertices = P.size + 1 ∧
    PNP.SemanticReadOnce.Accepts (syntacticROBPToSemanticNBP P)
      (fun x => P.eval (fun i => decide ((x i).1 = 1))) ∧
    PNP.SemanticReadOnce.IsSyntacticReadOnce (syntacticROBPToSemanticNBP P) := by
  refine ⟨rfl, fun x => ?_, fun v q hw => ?_⟩
  · dsimp only
    cases hst : P.toDetBP.nodes[P.toDetBP.start]'P.toDetBP.start_lt with
    | sink b =>
        have hev : P.eval (fun i => decide ((x i).1 = 1)) = b :=
          P.toDetBP.evalFrom_sink _ P.toDetBP.start_lt hst
        rw [hev]
        cases b with
        | false =>
            simp only [Bool.false_eq_true, false_iff, not_exists]
            rintro q ⟨hw, _⟩
            rw [semNBP_start_ne_sink_true P (by rw [hst]; intro h; cases h)] at hw
            cases q with
            | nil =>
                have hlt : P.toDetBP.start < P.toDetBP.size := P.toDetBP.start_lt
                have : P.toDetBP.start = P.toDetBP.size := congrArg Fin.val hw
                omega
            | cons e _ =>
                rcases hw with ⟨he, hes, _⟩; rw [mem_nbp_edges_iff] at he; rcases he with ⟨hu', _, _, hbr, _⟩
                have hcongr : ∀ {a b : Nat} (h : a = b) (ha : a < P.toDetBP.nodes.length)
                    (hb : b < P.toDetBP.nodes.length), P.toDetBP.nodes[a]'ha = P.toDetBP.nodes[b]'hb := by
                  rintro a _ rfl _ _; rfl
                rw [hcongr (congrArg Fin.val hes) hu' P.toDetBP.start_lt, hst] at hbr; cases hbr
        | true =>
            simp only [true_iff]
            exact ⟨[], semNBP_start_sink_true P hst, fun _ h => by cases h⟩
    | branch v₀ lo₀ hi₀ =>
        have hst_eq := semNBP_start_ne_sink_true P (by rw [hst]; intro h; cases h)
        constructor
        · intro hev
          let xb := fun i => decide ((x i).1 = 1)
          have htr := detBPTraceRaw_spec P.toDetBP xb P.toDetBP.size ⟨P.toDetBP.start, P.toDetBP.start_lt⟩
          have hhalt := detBP_iter_halts P.toDetBP xb
          let st := (detBPStepNode P.toDetBP xb)^[P.toDetBP.size] ⟨P.toDetBP.start, P.toDetBP.start_lt⟩
          let tr := detBPTraceRaw P.toDetBP xb ⟨P.toDetBP.start, P.toDetBP.start_lt⟩ P.toDetBP.size
          have hsz : (P.toDetBP.size - 1) + 1 = P.toDetBP.size := Nat.sub_add_cancel P.toDetBP.size_pos
          have htr_eq : tr = detBPTraceRaw P.toDetBP xb ⟨P.toDetBP.start, P.toDetBP.start_lt⟩
              ((P.toDetBP.size - 1) + 1) := congrArg (detBPTraceRaw P.toDetBP xb _) hsz.symm
          have htr_ne : tr ≠ [] := by
            rw [htr_eq, detBPTraceRaw_branch xb (P.toDetBP.size - 1) hst]; exact List.cons_ne_nil _ _
          have hsk : P.toDetBP.nodes[st.1]? = some (.sink true) := by
            have hbt : detBPOut P.toDetBP st = true :=
              (htr.2.2.1 hhalt).trans ((P.toDetBP.evalFrom_eq_of_walk htr.1 htr.2.1).symm.trans hev)
            cases hnd : P.toDetBP.nodes[st.1]'st.isLt with
            | sink b => rw [List.getElem?_eq_getElem st.isLt, hnd, (detBPOut_sink hnd).symm.trans hbt]
            | branch _ _ _ => rw [detBPIsSink_branch hnd] at hhalt; cases hhalt
          obtain ⟨q, hqw, hcq⟩ := detBP_walk_to_nbp P x tr P.toDetBP.start st.1
            P.toDetBP.start_lt st.isLt htr_ne htr.1 htr.2.1 hsk
          exact ⟨q, by rwa [hst_eq], hcq⟩
        · rintro ⟨q, hw, hcq⟩
          rw [hst_eq] at hw
          obtain ⟨w, hwp, ha⟩ := nbp_walk_to_detBP P q _ _ P.toDetBP.start_lt hw
          have hcons : DetBP.WalkConsistent (fun i => decide ((x i).1 = 1))
              (q.map fun e => (e.src.1, e.var, decide (e.val.1 = 1))) := fun s hs => by
            rw [List.mem_map] at hs; rcases hs with ⟨e, he, rfl⟩; simp [hcq e he]
          have hwlt : w < P.toDetBP.size := hwp.dst_lt
          have hndw : P.toDetBP.nodes[w]'hwlt = .sink true := by
            have hsnk := ha rfl; rw [List.getElem?_eq_getElem hwlt] at hsnk; exact Option.some.inj hsnk
          exact (P.toDetBP.evalFrom_eq_of_walk hwp hcons).trans (P.toDetBP.evalFrom_sink _ hwlt hndw)
  · by_cases hst : P.toDetBP.nodes[P.toDetBP.start]'P.toDetBP.start_lt = .sink true
    · rw [semNBP_start_sink_true P hst] at hw
      cases q with
      | nil => simp [PNP.SemanticReadOnce.PathReadOnce]
      | cons e _ =>
          rcases hw with ⟨he, hes, _⟩; rw [mem_nbp_edges_iff] at he; rcases he with ⟨hu, _⟩
          have : e.src.1 = P.toDetBP.size := by rw [congrArg Fin.val hes]; rfl
          omega
    · rw [semNBP_start_ne_sink_true P hst] at hw
      obtain ⟨w, hwp, _⟩ := nbp_walk_to_detBP P q _ _ P.toDetBP.start_lt hw
      unfold PNP.SemanticReadOnce.PathReadOnce
      have hnd := P.readOnce w _ hwp
      rw [List.map_map] at hnd
      exact hnd

section BinaryMachineAnchor

open PNP.HeytingRefutationLattice PNP.HeytingFPBinaryBridge

private def wordEqFst (q w : Word) : Bool :=
  q == fstWord w

private def wordSnd (_ w : Word) : Word :=
  sndWord w

private def unaryWord (k : Nat) : Word :=
  List.replicate k true

private theorem unaryWord_inj {a b : Nat} (h : unaryWord a = unaryWord b) : a = b := by
  have h1 := congrArg List.length h
  simpa [unaryWord] using h1

private theorem listSearchRaw_unary_find {α : Type*} (key : α → Nat) (val : α → Word)
    (k : α) (hk_inj : ∀ a, key a = key k → a = k) :
    ∀ xs : List α, k ∈ xs →
      (xs.map fun a => pairWord (unaryWord (key a)) (val a)).find? (wordEqFst (unaryWord (key k))) =
      some (pairWord (unaryWord (key k)) (val k))
  | [], hmem => by cases hmem
  | a :: xs, hmem => by
      simp only [List.map_cons, List.find?_cons]
      by_cases heq : key a = key k
      · have hak : a = k := hk_inj a heq
        subst hak; simp [wordEqFst]
      · have hne : wordEqFst (unaryWord (key k)) (pairWord (unaryWord (key a)) (val a)) = false := by
          simp only [wordEqFst, fstWord_pairWord, beq_eq_false_iff_ne]
          intro h; exact heq (unaryWord_inj h).symm
        simp only [hne]
        exact listSearchRaw_unary_find key val k hk_inj xs
          ((List.mem_cons.mp hmem).resolve_left fun ha => heq (congrArg key ha).symm)

/-- Canonical binary-word encoding of an `ROBPNode n`. -/
def encROBPNode {n : Nat} : ROBPNode n → Word
  | .sink b => pairWord [false] [b]
  | .branch v lo hi => pairWord [true]
      (pairWord (unaryWord v.1) (pairWord (unaryWord lo) (unaryWord hi)))

/-- Canonical binary-word encoding of a `DetBP n` (`start`, clock size `P.size`, and node table). -/
def encDetBP {n : Nat} (P : DetBP n) : Word :=
  pairWord (unaryWord P.size)
    (pairWord (unaryWord P.start)
      (encodeWordList
        ((List.finRange P.size).map fun u =>
          pairWord (unaryWord u.1) (encROBPNode (P.nodes[u.1]'u.isLt)))))

/-- Canonical binary-word encoding of a Boolean assignment `x : Fin n → Bool`. -/
def encBoolInput {n : Nat} (x : Fin n → Bool) : Word :=
  encodeWordList ((List.finRange n).map fun i => pairWord (unaryWord i.1) [x i])

/-- Combined `Word` input `(encDetBP P, encBoolInput x)` for the uniform `BinaryMachine` evaluator. -/
def encDetBPInput {n : Nat} (P : DetBP n) (x : Fin n → Bool) : Word :=
  pairWord (encDetBP P) (encBoolInput x)

private def stepDetBPWord (cur z : Word) : Word :=
  let nodes := sndWord (sndWord (fstWord z))
  let xTab := sndWord z
  let nd := (listSearchRaw wordEqFst wordSnd nodes cur).tail
  if (fstWord nd).headD false then
    let pay := sndWord nd
    let vW := fstWord pay
    let loW := fstWord (sndWord pay)
    let hiW := sndWord (sndWord pay)
    if (listSearchRaw wordEqFst wordSnd xTab vW).tail.headD false then hiW else loW
  else cur

/-- Uniform clocked `DetBP` evaluator over binary words (`evalDetBPWord z`), proved computable in
`BinaryMachine` polynomial time (`BMDecidableInP evalDetBPWord`). -/
def evalDetBPWord (z : Word) : Bool :=
  let nodes := sndWord (sndWord (fstWord z))
  let finalU := (fstWord (fstWord z)).foldl
    (fun cur _ => stepDetBPWord cur z) (fstWord (sndWord (fstWord z)))
  (sndWord (listSearchRaw wordEqFst wordSnd nodes finalU).tail).headD false

private theorem listSearch_tail_len_le (a q : Word) :
    (listSearchRaw wordEqFst wordSnd a q).tail.length ≤ a.length := by
  have hfold : ∀ (xs acc : Word),
      (fstWord acc).length ≤ a.length → (sndWord acc).tail.length ≤ a.length →
      let out := xs.foldl (fun c b => listSearchStep wordEqFst wordSnd b c (pairWord q a)) acc
      (fstWord out).length ≤ a.length ∧ (sndWord out).tail.length ≤ a.length := by
    intro xs
    induction xs with
    | nil => intro acc h1 h2; exact ⟨h1, h2⟩
    | cons b xs ih =>
        intro acc h1 h2
        dsimp only [List.foldl_cons]
        apply ih
        · dsimp only [listSearchStep]
          by_cases he1 : (sndWord acc).isEmpty
          · by_cases he2 : (fstWord acc).isEmpty
            · simp only [he1, he2, ↓reduceIte]; exact h1
            · simp only [he1, he2, Bool.false_eq_true, ↓reduceIte]
              split_ifs <;> rw [fstWord_pairWord] <;> exact le_trans (sndWord_length_le _) h1
          · simp only [he1, Bool.false_eq_true, ↓reduceIte]; exact h1
        · dsimp only [listSearchStep]
          by_cases he1 : (sndWord acc).isEmpty
          · by_cases he2 : (fstWord acc).isEmpty
            · simp only [he1, he2, ↓reduceIte]; exact h2
            · simp only [he1, he2, Bool.false_eq_true, ↓reduceIte]
              split_ifs
              · rw [sndWord_pairWord]; dsimp only [tagRight, List.tail_cons, wordSnd]
                exact le_trans (sndWord_length_le _) (le_trans (fstWord_length_le _) h1)
              · rw [sndWord_pairWord]; simp
          · simp only [he1, Bool.false_eq_true, ↓reduceIte]; exact h2
  exact (hfold a (pairWord a []) (by simp) (by simp)).2

private theorem core_listSearch_std :
    CorePolyTimeFn (fun z => listSearchRaw wordEqFst wordSnd (fstWord z) (sndWord z)) := by
  refine core_listSearch ?_ ?_
  · exact (core_eq core_fst (core_comp core_fst core_snd)).of_eq fun _ => rfl
  · exact core_comp core_snd core_snd

private theorem core_evalDetBPWord : CorePolyTimeFn (fun z => [evalDetBPWord z]) := by
  let hls := core_listSearch_std
  let uNodes (z : Word) := sndWord (sndWord (fstWord z))
  have hcNodes : CorePolyTimeFn uNodes := core_snd_of (core_snd_of core_fst)
  have hHeadD : ∀ {f : Word → Word}, CorePolyTimeFn f →
      CorePolyTimeFn (fun w => [(f w).headD false]) := fun {f} hf =>
    (core_ite (core_comp core_headBit hf) (core_const [true]) (core_const [false])).of_eq fun w => by
      cases f w with | nil => rfl | cons b _ => cases b <;> rfl
  have hstep : CorePolyTimeFn (fun p =>
      stepDetBPWord (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let hcur : CorePolyTimeFn (fun p => fstWord (sndWord p)) := core_fst_of core_snd
    let hz : CorePolyTimeFn (fun p => sndWord (sndWord p)) := core_snd_of core_snd
    let hzN := core_comp hcNodes hz
    let hzX := core_snd_of hz
    let hnd := core_tailW_of (core_comp hls (core_pair hzN hcur))
    let hpay := core_snd_of hnd
    let hvW := core_fst_of hpay
    let hloW := core_fst_of (core_snd_of hpay)
    let hhiW := core_snd_of (core_snd_of hpay)
    let hbit := core_tailW_of (core_comp hls (core_pair hzX hvW))
    exact (core_iteBool (hHeadD (core_fst_of hnd))
        (core_iteBool (hHeadD hbit) hhiW hloW) hcur).of_eq fun p => by
      dsimp only [stepDetBPWord, uNodes]
      simp only [fstWord_pairWord, sndWord_pairWord]
  have hfinal : CorePolyTimeFn (fun z =>
      (fstWord (fstWord z)).foldl (fun cur _ => stepDetBPWord cur z)
        (fstWord (sndWord (fstWord z)))) := by
    refine core_loopBits_bounded (core_fst_of core_fst)
      (core_fst_of (core_snd_of core_fst))
      hstep (fun z cur => cur.length ≤ z.length) 1 1
      (fun z => le_trans (fstWord_length_le _) (le_trans (sndWord_length_le _) (fstWord_length_le _)))
      fun z _ cur hlen => by
        refine ⟨by rw [Nat.one_mul, Nat.pow_one]; exact le_trans hlen (Nat.le_succ _), ?_⟩
        dsimp only [stepDetBPWord]
        split_ifs
        · exact le_trans (sndWord_length_le _) (le_trans (sndWord_length_le _)
            (le_trans (sndWord_length_le _) (le_trans (listSearch_tail_len_le _ _)
              (le_trans (sndWord_length_le _) (le_trans (sndWord_length_le _) (fstWord_length_le _))))))
        · exact le_trans (fstWord_length_le _) (le_trans (sndWord_length_le _)
            (le_trans (sndWord_length_le _) (le_trans (listSearch_tail_len_le _ _)
              (le_trans (sndWord_length_le _) (le_trans (sndWord_length_le _) (fstWord_length_le _))))))
        · exact hlen
  let hres := core_snd_of (core_tailW_of (core_comp hls (core_pair hcNodes hfinal)))
  have hbool : ∀ b : Bool, (if b then [true] else [false]) = [b] := fun b => by cases b <;> rfl
  exact (core_iteBool (hHeadD hres) (core_const [true]) (core_const [false])).of_eq fun z => by
    dsimp only [evalDetBPWord, uNodes]
    simp only [fstWord_pairWord, sndWord_pairWord]
    exact hbool _

/-- Exact functional correctness and physical `BinaryMachine` polynomial-time decidability
(`BMDecidableInP evalDetBPWord`) for arbitrary `DetBP n` programs. -/
theorem evalDetBPWord_spec_and_bmDecidableInP :
    (∀ {n : Nat} (P : DetBP n) (x : Fin n → Bool),
      evalDetBPWord (encDetBPInput P x) = P.eval x) ∧
    BMDecidableInP evalDetBPWord := by
  refine ⟨fun {n} P x => ?_, ?_⟩
  · let z := encDetBPInput P x
    have hclk : fstWord (fstWord z) = unaryWord P.size := by simp [z, encDetBPInput, encDetBP]
    have hst : fstWord (sndWord (fstWord z)) = unaryWord P.start := by simp [z, encDetBPInput, encDetBP]
    have hnodes : sndWord (sndWord (fstWord z)) =
        encodeWordList ((List.finRange P.size).map fun u =>
          pairWord (unaryWord u.1) (encROBPNode (P.nodes[u.1]'u.isLt))) := by
      simp [z, encDetBPInput, encDetBP]
    have hxtab : sndWord z = encBoolInput x := by simp [z, encDetBPInput]
    have hnd_lu : ∀ u : Fin P.size,
        (listSearchRaw wordEqFst wordSnd (sndWord (sndWord (fstWord z))) (unaryWord u.1)).tail =
        encROBPNode (P.nodes[u.1]'u.isLt) := fun u => by
      rw [hnodes, listSearchRaw_spec, listSearchRaw_unary_find Fin.val
        (fun a => encROBPNode (P.nodes[a.1]'a.isLt)) u (fun a h => Fin.ext h)
        (List.finRange P.size) (List.mem_finRange u)]
      simp [wordSnd]
    have hx_lu : ∀ v : Fin n,
        (listSearchRaw wordEqFst wordSnd (sndWord z) (unaryWord v.1)).tail = [x v] := fun v => by
      rw [hxtab, encBoolInput, listSearchRaw_spec, listSearchRaw_unary_find Fin.val
        (fun i => [x i]) v (fun a h => Fin.ext h) (List.finRange n) (List.mem_finRange v)]
      simp [wordSnd]
    have hstep_u : ∀ u : Fin P.size,
        stepDetBPWord (unaryWord u.1) z = unaryWord (detBPStepNode P x u).1 := fun u => by
      dsimp only [stepDetBPWord]
      rw [hnd_lu u]
      cases hnd : P.nodes[u.1]'u.isLt with
      | sink b => rw [detBPStepNode_sink x hnd]; simp [encROBPNode]
      | branch v lo hi =>
          rw [detBPStepNode_branch x hnd]; simp only [encROBPNode, fstWord_pairWord, sndWord_pairWord,
            List.headD_cons, ↓reduceIte]; rw [hx_lu v]; cases x v <;> simp
    have hfold_run : ∀ (t : Nat) (u : Fin P.size),
        (unaryWord t).foldl (fun cur _ => stepDetBPWord cur z) (unaryWord u.1) =
          unaryWord ((detBPStepNode P x)^[t] u).1 := fun t => by
      induction t with
      | zero => intro u; rfl
      | succ t ih =>
          intro u; rw [show unaryWord (t + 1) = true :: unaryWord t from rfl, List.foldl_cons,
            Function.iterate_succ_apply, hstep_u u]; exact ih (detBPStepNode P x u)
    have htr := detBPTraceRaw_spec P x P.size ⟨P.start, P.start_lt⟩
    have hhalt := detBP_iter_halts P x
    let st := (detBPStepNode P x)^[P.size] ⟨P.start, P.start_lt⟩
    obtain ⟨b, hsk⟩ : ∃ b, P.nodes[st.1]'st.isLt = .sink b := by
      cases hnd : P.nodes[st.1]'st.isLt with
      | sink b => exact ⟨b, rfl⟩
      | branch _ _ _ => rw [detBPIsSink_branch hnd] at hhalt; cases hhalt
    dsimp only [evalDetBPWord]
    change (sndWord (listSearchRaw wordEqFst wordSnd (sndWord (sndWord (fstWord z)))
      ((fstWord (fstWord z)).foldl (fun cur _ => stepDetBPWord cur z)
        (fstWord (sndWord (fstWord z))))).tail).headD false = P.eval x
    rw [hclk, hst, hfold_run P.size ⟨P.start, P.start_lt⟩, hnd_lu st, hsk]
    simp only [encROBPNode, sndWord_pairWord, List.headD_cons]
    exact (detBPOut_sink hsk).symm.trans ((htr.2.2.1 hhalt).trans (P.evalFrom_eq_of_walk htr.1 htr.2.1).symm)
  · have hbm : BMPolyTimeFn (fun z => [evalDetBPWord z]) :=
      (corePolyTimeFn_iff_bmPolyTimeFn _).mp core_evalDetBPWord
    rcases hbm with ⟨w⟩
    refine ⟨⟨w.prog, w.coeff, w.deg, fun x => ?_⟩⟩
    have hspec := w.spec x
    dsimp only [evalTransducer, haltWordOutput, isHaltConfig] at hspec
    dsimp only [PNP.BinaryMachine.evaluate, PNP.BinaryMachine.haltOutput]
    let cfg := PNP.BinaryMachine.boundedRun w.prog (w.coeff * (x.length + 1) ^ w.deg)
      (PNP.BinaryMachine.initial x)
    cases hl : PNP.BinaryMachine.lookup w.prog cfg.1.1 cfg.1.2.2.1 with
    | none => simp [cfg, hl] at hspec
    | some ins =>
        simp only [cfg, hl] at hspec
        by_cases h0 : ins.2 = 0
        · simp only [h0, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hspec
          dsimp only [tapeWord] at hspec
          cases hhd : cfg.1.2.2.1 with
          | none => simp [cfg, hhd, readTapePrefix] at hspec
          | some b => simp only [cfg, hhd, readTapePrefix, List.cons.injEq] at hspec; simp [h0, hspec.1]
        · simp [h0] at hspec

end BinaryMachineAnchor

end Type0Anchors

/-! ## Section 4: Four-Barrier Syntheses & Isolated Peano Capstone -/

section BarrierSyntheses

/-- **Three Classical Barriers & Witnessing Synthesis (Peano-Free):**
Synthesizes Savický–Sieling '01 (`ss01_thm12_fnk_xor_k_lb`, `ss01_thm13_gnk_or_k_lb`,
`ss01_thm13_not_gnk_and_k_lb`, `ss01_thm14_multipointer_obdd_ub`,
`ss01_thm15_strict_hierarchy_xor_or_and`) alongside Baker–Gill–Solovay relativization,
Razborov–Rudich natural proofs, Aaronson–Wigderson algebrization, the unconditional
`V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹` witnessing contrast, and neutral `¬InP satWord`. -/
theorem ss01_three_barriers_and_witnessing_synthesis :
    (∀ {ℓ k : Nat}, 1 ≤ ℓ → 1 ≤ k → ∀ P : XorKBP (2 ^ ℓ) k,
      (∀ x, P.eval x = fnk (2 ^ ℓ) k x) →
      2 ^ ((ptrBlockSize (2 ^ ℓ) k / 2 - 2) / k / 4 ^ k) < 2 * ((2 * (2 ^ ℓ) + 1) * P.size) ^ k) ∧
    (∀ {ℓ k : Nat}, 1 ≤ ℓ → 1 ≤ k → ∀ P : OrKBP (2 ^ ℓ) k,
      (∀ x, P.eval x = gnk (2 ^ ℓ) k x) →
      2 ^ ((ptrBlockSize (2 ^ ℓ) k / 2 - 2) / k / 4 ^ k) < 2 * ((2 * (2 ^ ℓ) + 1) * P.size) ^ k) ∧
    (∀ k : Nat, 1 ≤ k →
      ((∀ F, InPolyXorKBP k F → InPolyXorKBP (k + 1) F) ∧
        ∃ F, InPolyXorKOBDD (k + 1) F ∧ ¬ InPolyXorKBP k F) ∧
      ((∀ F, InPolyOrKBP k F → InPolyOrKBP (k + 1) F) ∧
        ∃ F, InPolyOrKOBDD (k + 1) F ∧ ¬ InPolyOrKBP k F) ∧
      ((∀ F, InPolyAndKBP k F → InPolyAndKBP (k + 1) F) ∧
        ∃ F, InPolyAndKOBDD (k + 1) F ∧ ¬ InPolyAndKBP k F)) ∧
    (((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
          PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
      (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
      (¬ ∃ e : Nat, ∀ A : List Bool → Bool,
        (∀ L : List Bool → Bool,
          PNP.OracleComplexityClasses.InNPA A L → PNP.OracleComplexityClasses.InPA A L) →
        ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ OracleCircuit.Sat A x))) ∧
     ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
             PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
             PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ {p n : Nat}, 2 ≤ p → ∀ (P : PNP.AlgebrizationBarrier.PolyTower p n),
        ((∀ b, P.eval (PNP.AlgebrizationBarrier.boolVec p b) =
            PNP.AlgebrizationBarrier.boolToZMod p (PNP.AlgebrizationBarrier.andBool b)) ∨
         (∀ b, P.eval (PNP.AlgebrizationBarrier.boolVec p b) =
            PNP.AlgebrizationBarrier.boolToZMod p (PNP.AlgebrizationBarrier.orBool b))) →
        n ≤ P.totalDeg))) ∧
    ((Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) ∧
     ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
       (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![]))) :=
  ⟨fun hℓ hk P hc => ss01_thm12_fnk_xor_k_lb hℓ hk P hc,
    fun hℓ hk P hc => ss01_thm13_gnk_or_k_lb hℓ hk P hc,
    ss01_thm15_strict_hierarchy_xor_or_and.2.2,
    ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.1,
     ⟨PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
      PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np.2.2.2⟩⟩,
    ⟨⟨PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.1,
      PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩,
     PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1⟩⟩

/-- **Grand Isolated Capstone (`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`):**
Packages the entire Savický–Sieling '01 theorem chain (`Theorem 12`, `Theorem 13`, `Theorem 14`,
`Theorem 15`), all three `Type 0` anchors (`syntacticROBPToBoolBP`, `syntacticROBPToSemanticNBP`,
`evalDetBPWord_spec_and_bmDecidableInP`), and
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`, isolating
`FFL.Entailment.Consistent Peano` strictly to this capstone. -/
theorem ss01_peano_consistent_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {ℓ k : Nat}, 1 ≤ ℓ → 1 ≤ k → ∀ P : XorKBP (2 ^ ℓ) k,
      (∀ x, P.eval x = fnk (2 ^ ℓ) k x) →
      2 ^ ((ptrBlockSize (2 ^ ℓ) k / 2 - 2) / k / 4 ^ k) < 2 * ((2 * (2 ^ ℓ) + 1) * P.size) ^ k) ∧
    (∀ {ℓ k : Nat}, 1 ≤ ℓ → 1 ≤ k → ∀ P : AndKBP (2 ^ ℓ) k,
      (∀ x, P.eval x = !gnk (2 ^ ℓ) k x) →
      2 ^ ((ptrBlockSize (2 ^ ℓ) k / 2 - 2) / k / 4 ^ k) < 2 * ((2 * (2 ^ ℓ) + 1) * P.size) ^ k) ∧
    (∀ {n k : Nat}, 1 ≤ k → 0 < n →
      ∃ (Px : XorKBP n (k + 1)) (Po : OrKBP n (k + 1)) (Pa : AndKBP n (k + 1)),
        Px.IsOBDD ∧ (∀ x, Px.eval x = fnk n k x) ∧ Px.size ≤ 17 * (k + 1) * n ^ (k + 2) ∧
        Po.IsOBDD ∧ (∀ x, Po.eval x = gnk n k x) ∧ Po.size ≤ 17 * (k + 1) * n ^ (k + 2) ∧
        AndKBPOBDD Pa ∧ (∀ x, Pa.eval x = !gnk n k x) ∧ Pa.size ≤ 17 * (k + 1) * n ^ (k + 2)) ∧
    (∀ A d : Nat, ∃ n₀ : Nat, ∀ {n k : Nat}, n₀ ≤ n → 1 ≤ k → 9 * k ^ 2 ≤ 4 * Nat.log 2 n →
      (∀ P : XorKBP n k, (∀ x, P.eval x = fnkPad n k x) → A * n ^ d < P.size) ∧
      (∀ P : OrKBP n k, (∀ x, P.eval x = gnkPad n k x) → A * n ^ d < P.size) ∧
      (∀ P : AndKBP n k, (∀ x, P.eval x = !gnkPad n k x) → A * n ^ d < P.size)) ∧
    ((∀ {n : Nat} (hn : 0 < n) (P : SyntacticROBP n),
        (syntacticROBPToBoolBP hn P).Computes P.eval ∧ (syntacticROBPToBoolBP hn P).IsReadK 1) ∧
      (∀ {n : Nat} (P : SyntacticROBP n),
        PNP.SemanticReadOnce.Accepts (syntacticROBPToSemanticNBP P)
          (fun x => P.eval (fun i => decide ((x i).1 = 1))) ∧
        PNP.SemanticReadOnce.IsSyntacticReadOnce (syntacticROBPToSemanticNBP P)) ∧
      PNP.HeytingFPBinaryBridge.BMDecidableInP evalDetBPWord) ∧
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
     (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
             PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
             PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) :=
  ⟨fun hℓ hk P hc => ss01_thm12_fnk_xor_k_lb hℓ hk P hc,
    fun hℓ hk P hc => ss01_thm13_not_gnk_and_k_lb hℓ hk P hc,
    fun hk hn => ss01_thm14_multipointer_obdd_ub hk hn,
    ss01_thm15_strict_hierarchy_xor_or_and.2.1,
    ⟨fun hn P => let h := syntacticROBPToBoolBP_spec hn P; ⟨h.2.1, h.2.2⟩,
     fun P => let h := syntacticROBPToSemanticNBP_spec P; ⟨h.2.1, h.2.2⟩,
     evalDetBPWord_spec_and_bmDecidableInP.2⟩,
    ⟨⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.1,
      PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2⟩,
     PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.1.1⟩⟩

end BarrierSyntheses

end PNP.SavickySielingOBDDHierarchyTheorem
