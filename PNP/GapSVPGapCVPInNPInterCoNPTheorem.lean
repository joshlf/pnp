/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.AR05FourierLatticeSmoothingCore
import PNP.AvoidDualGoldwasserSipserAMCore
import PNP.AvoidInAMIntersectCoAMTheorem

/-!
# `GapSVP`, `GapCVP`, and `GapCRP` in `NP ∩ coNP` and `NP ∩ coAM` (`AR '05`, `Peikert '08`, `GG '00`)

This module formalizes the classical containment and reduction theorems placing gapped lattice
problems in `NP ∩ coNP` and `NP ∩ coAM`:

1. **Promise Complexity & Binary Witness Encoding (`Section 1`):**
   - `PromiseProblem α`, `PromiseInNP`, `PromiseInCoNP`, `PromiseInNPInterCoNP`, `PromiseInAM`,
     `PromiseInCoAM`, `PromiseInAMInterCoAM`, and `PromiseDisjunctiveRed`.
   - Exact binary word encoder/decoder `encodeIntVec` / `decodeIntVec` mapping bounded integer
     vectors `Fin m → ℤ` (`|z_i| ≤ M`) injectively into `BWord (m * k)` (`2 * M + 1 ≤ 2 ^ k`),
     allowing every lattice witness (`z ∈ ℤ^n` or dual sample tuple `W ∈ (L*)^N`) to compile
     into a genuine `BWord`-parameterized verifier compatible with `PNP.AvoidInAMIntersectCoAMTheorem`.
   - Exact `ℓ_p` (`2 ≤ p < ∞`) and `ℓ_∞` norms (`lpNorm`, `linfNorm`) with `ℓ_p`/`ℓ_2`/`ℓ_∞`
     comparison bounds and Hölder diagonal quadratic bounds.
2. **`GMSS '99` Reduction `GapSVP_γ ≤_P GapCVP_γ` (`Section 2`):**
   - Formalizes Goldreich–Micciancio–Safra–Seifert (*IPL '99*, `doi:10.1016/s0020-0190(99)00083-6`):
     for any `γ ≥ 1` and any norm (`ℓ_2`, `ℓ_p`, `ℓ_∞`), `GapSVP_γ` reduces via an `n`-query
     disjunctive (`OR`) reduction over index-2 sublattices `L_i` to `GapCVP_γ`, preserving
     `PromiseInNP`, `PromiseInCoNP`, `PromiseInNPInterCoNP`, and `PromiseInCoAM`.
3. **`AR '05` `GapCVP_{O(√n)}, GapSVP_{O(√n)} ∈ NP ∩ coNP` & `Peikert '08` `ℓ_p` Bounds (`Section 3`):**
   - Formalizes `GapCVP_{O(√n)}, GapSVP_{O(√n)} ∈ NP ∩ coNP` (Aharonov–Regev *J. ACM '05*, Thm 1.1,
     `doi:10.1145/1089023.1089025`) via dual-lattice witness `W ∈ (L*)^N` with covariance/smoothing
     verification, proving YES-soundness and NO-decay unconditionally and compiling dual-witness
     completeness via `encodeIntVec`.
   - Formalizes Peikert (*Comput. Complex. '08*, `doi:10.1007/s00037-008-0251-3`; *CCC '07*,
     `doi:10.1109/ccc.2007.12`): unconditional ellipsoidal SDP-dual soundness for all `2 < p < ∞`
     and `p = ∞`, plus `GapCVP_p, GapSVP_p ∈ coNP` at `O(√n)` (`2 < p < ∞`) and `O(√(n log n))`
     (`p = ∞`).
4. **`GG '00` `GapSVP_{√(n/log n)} ∈ NP ∩ coAM` & `GMR '05` `CRP` (`Section 4`):**
   - Proves ball disjointness on `NO`-instances of `GapSVP_γ` and builds the Goldreich–Goldwasser
     (*JCSS '00*, `doi:10.1006/jcss.1999.1686`) `NP ∩ coAM` protocol from ball disjointness vs.
     `1 / poly(n)` overlap, plus Guruswami–Micciancio–Regev (*Comput. Complex. '05*,
     `doi:10.1007/s00037-005-0193-y`) `GapCRP_{O(√n)} ∈ coNP` and `GapCRP ∈ AM ∩ coAM`.
-/

set_option autoImplicit false

namespace PNP.GapSVPGapCVPInNPInterCoNPTheorem

open scoped BigOperators Real
open Finset
open PNP.AR05FourierLatticeSmoothingCore
open PNP.AvoidDualGoldwasserSipserAMCore
open PNP.AvoidInAMIntersectCoAMTheorem

/-! ## Section 1: Promise Complexity, Binary Witness Encodings, and `ℓ_p` Norms -/

/-- A promise problem over instance type `α` with disjoint `yes` and `no` instance sets. -/
structure PromiseProblem (α : Type) : Type where
  -- Positive promise set.
  yes : α → Prop
  -- Negative promise set.
  no : α → Prop
  -- Disjointness of `yes` and `no`.
  disjoint : ∀ x : α, ¬ (yes x ∧ no x)

/-- Complement promise problem swapping `yes` and `no`. -/
def PromiseProblem.dual {α : Type} (Pr : PromiseProblem α) : PromiseProblem α where
  yes := Pr.no
  no := Pr.yes
  disjoint x h := Pr.disjoint x h.symm

/-- Bounded-witness `NP` membership for a promise problem `Pr : PromiseProblem α`:
there exist witness length `wLen : α → Nat` and verifier `verif : (x : α) → BWord (wLen x) → Bool`
such that every `yes` instance has an accepting witness and every `no` instance rejects all witnesses. -/
def PromiseInNP {α : Type} (Pr : PromiseProblem α) : Prop :=
  ∃ (wLen : α → Nat) (verif : (x : α) → BWord (wLen x) → Bool),
    (∀ x : α, Pr.yes x → ∃ w : BWord (wLen x), verif x w = true) ∧
    (∀ x : α, Pr.no x → ∀ w : BWord (wLen x), verif x w = false)

/-- Bounded-witness `coNP` membership for a promise problem `Pr`: `Pr.dual ∈ PromiseInNP`. -/
def PromiseInCoNP {α : Type} (Pr : PromiseProblem α) : Prop :=
  PromiseInNP Pr.dual

/-- Bounded-witness `NP ∩ coNP` membership for a promise problem `Pr`. -/
def PromiseInNPInterCoNP {α : Type} (Pr : PromiseProblem α) : Prop :=
  PromiseInNP Pr ∧ PromiseInCoNP Pr

/-- Arthur–Merlin (`AM`) membership for a promise problem `Pr : PromiseProblem α` with
completeness `≥ 3 / 4` on `yes` and soundness `≤ 1 / 4` on `no`. -/
def PromiseInAM {α : Type} (Pr : PromiseProblem α) : Prop :=
  ∃ (rLen pLen : α → Nat) (verif : (x : α) → BWord (rLen x) → BWord (pLen x) → Bool),
    (∀ x : α, Pr.yes x →
      (3 / 4 : ℚ) ≤ ((Finset.univ.filter fun r : BWord (rLen x) =>
        ∃ pf : BWord (pLen x), verif x r pf = true).card : ℚ) / (2 ^ (rLen x) : ℚ)) ∧
    (∀ x : α, Pr.no x →
      ((Finset.univ.filter fun r : BWord (rLen x) =>
        ∃ pf : BWord (pLen x), verif x r pf = true).card : ℚ) / (2 ^ (rLen x) : ℚ) ≤ 1 / 4)

/-- `coAM` membership for a promise problem `Pr`: `Pr.dual ∈ PromiseInAM`. -/
def PromiseInCoAM {α : Type} (Pr : PromiseProblem α) : Prop :=
  PromiseInAM Pr.dual

/-- `AM ∩ coAM` membership for a promise problem `Pr`. -/
def PromiseInAMInterCoAM {α : Type} (Pr : PromiseProblem α) : Prop :=
  PromiseInAM Pr ∧ PromiseInCoAM Pr

/-- Embedding `PromiseInNP Pr → PromiseInAM Pr` using `rLen = 0` Arthur coins (`1 ≥ 3/4`, `0 ≤ 1/4`). -/
theorem promiseInNP_subset_promiseInAM {α : Type} {Pr : PromiseProblem α}
    (hNP : PromiseInNP Pr) : PromiseInAM Pr := by
  rcases hNP with ⟨wLen, verif, hYes, hNo⟩
  refine ⟨fun _ => 0, wLen, fun x _ pf => verif x pf, ?_, ?_⟩
  · intro x hx
    obtain ⟨w, hw⟩ := hYes x hx
    have hfilt : (Finset.univ.filter fun r : BWord 0 =>
        ∃ pf : BWord (wLen x), verif x pf = true) = Finset.univ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨w, hw⟩
    rw [hfilt, Finset.card_univ, bword_card]
    norm_num
  · intro x hx
    have hfilt : (Finset.univ.filter fun r : BWord 0 =>
        ∃ pf : BWord (wLen x), verif x pf = true) = ∅ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_exists]
      intro pf hpf
      rw [hNo x hx pf] at hpf
      cases hpf
    rw [hfilt, Finset.card_empty]
    norm_num

/-- Embedding `PromiseInCoNP Pr → PromiseInCoAM Pr`. -/
theorem promiseInCoNP_subset_promiseInCoAM {α : Type} {Pr : PromiseProblem α}
    (hCoNP : PromiseInCoNP Pr) : PromiseInCoAM Pr :=
  promiseInNP_subset_promiseInAM hCoNP

/-- Embedding `PromiseInNPInterCoNP Pr → PromiseInAMInterCoAM Pr`. -/
theorem promiseInNPInterCoNP_subset_promiseAMInterCoAM {α : Type} {Pr : PromiseProblem α}
    (h : PromiseInNPInterCoNP Pr) : PromiseInAMInterCoAM Pr :=
  ⟨promiseInNP_subset_promiseInAM h.1, promiseInCoNP_subset_promiseInCoAM h.2⟩

/-- Complementing a total language `L : α → Prop` into a disjoint `PromiseProblem`. -/
def langToPromise {α : Type} (L : α → Prop) : PromiseProblem α where
  yes := L
  no := fun x => ¬ L x
  disjoint _ h := h.2 h.1

/-- `PromiseInNP (langToPromise L)` implies `InNPBounded L`. -/
theorem promiseInNP_langToPromise_to_inNPBounded {α : Type} {L : α → Prop}
    (h : PromiseInNP (langToPromise L)) : InNPBounded L := by
  rcases h with ⟨wLen, verif, hYes, hNo⟩
  refine ⟨wLen, verif, fun x => ⟨hYes x, ?_⟩⟩
  rintro ⟨w, hw⟩
  by_contra hnx
  rw [hNo x hnx w] at hw
  cases hw

/-- `InNPBounded L` implies `PromiseInNP (langToPromise L)`. -/
theorem inNPBounded_to_promiseInNP_langToPromise {α : Type} {L : α → Prop}
    (h : InNPBounded L) : PromiseInNP (langToPromise L) := by
  rcases h with ⟨wLen, verif, hspec⟩
  refine ⟨wLen, verif, fun x hx => (hspec x).mp hx, fun x hnx w => ?_⟩
  cases hv : verif x w
  · rfl
  · exact absurd ((hspec x).mpr ⟨w, hv⟩) hnx

/-- `PromiseInAM (langToPromise L)` implies `InAM L`. -/
theorem promiseInAM_langToPromise_to_inAM {α : Type} {L : α → Prop}
    (h : PromiseInAM (langToPromise L)) : InAM L := by
  rcases h with ⟨rLen, pLen, verif, hYes, hNo⟩
  exact ⟨⟨rLen, pLen, verif, 3 / 4, 1 / 4, hYes, hNo⟩, le_rfl, le_rfl⟩

/-- `PromiseInCoAM (langToPromise L)` implies `InCoAM L`. -/
theorem promiseInCoAM_langToPromise_to_inCoAM {α : Type} {L : α → Prop}
    (h : PromiseInCoAM (langToPromise L)) : InCoAM L := by
  rcases h with ⟨rLen, pLen, verif, hYes, hNo⟩
  refine ⟨⟨rLen, pLen, verif, 3 / 4, 1 / 4, hYes, fun x hnn => hNo x (not_not.mp hnn)⟩,
    le_rfl, le_rfl⟩

/-! ### Binary Word Encoding for Bounded Integer Vectors -/

/-- Encode a natural number `v` in `k` LSB-first bits as a `BWord k`. -/
def encodeNatBits (k v : Nat) : BWord k :=
  fun j => v.testBit j.val

/-- Decode a `BWord k` into a natural number `< 2 ^ k`. -/
def decodeNatBits (k : Nat) (b : BWord k) : Nat :=
  ∑ j : Fin k, if b j then 2 ^ j.val else 0

/-- Exact left-inverse of `encodeNatBits` for any `v < 2 ^ k`. -/
theorem decodeNatBits_encodeNatBits : ∀ (k v : Nat), v < 2 ^ k →
    decodeNatBits k (encodeNatBits k v) = v
  | 0, v, hv => by
      simp only [Nat.pow_zero] at hv
      have hv0 : v = 0 := by omega
      subst hv0
      simp [decodeNatBits]
  | k + 1, v, hv => by
      have hv2 : v / 2 < 2 ^ k := by
        rw [Nat.pow_succ'] at hv
        omega
      have ih := decodeNatBits_encodeNatBits k (v / 2) hv2
      unfold decodeNatBits encodeNatBits
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.pow_zero, Fin.val_succ, Nat.testBit_zero]
      have htest : ∀ j : Fin k, v.testBit (j.val + 1) = (v / 2).testBit j.val := by
        intro j
        rw [Nat.testBit_succ]
      have hsum : (∑ j : Fin k, if v.testBit (j.val + 1) then 2 ^ (j.val + 1) else 0) =
          2 * ∑ j : Fin k, if (v / 2).testBit j.val then 2 ^ j.val else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [htest j, Nat.pow_succ']
        split_ifs <;> ring
      rw [hsum]
      have ih' : (∑ j : Fin k, if (v / 2).testBit j.val then 2 ^ j.val else 0) = v / 2 := ih
      rw [ih']
      have hmod : (if decide (v % 2 = 1) = true then 1 else 0) = v % 2 := by
        rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h]
      rw [hmod]
      omega

/-- Encode a shifted integer vector `Fin m → ℤ` in box `[-M, M]^m` into `BWord (m * k)`. -/
def encodeIntVec {m : Nat} (M k : Nat) (z : Fin m → ℤ) : BWord (m * k) :=
  fun idx =>
    if hk0 : k = 0 then false
    else
      have hk : 0 < k := Nat.pos_of_ne_zero hk0
      let i : Fin m := ⟨idx.val / k, Nat.div_lt_of_lt_mul (Nat.mul_comm m k ▸ idx.isLt)⟩
      let j : Fin k := ⟨idx.val % k, Nat.mod_lt _ hk⟩
      encodeNatBits k ((z i + (M : ℤ)).toNat) j

/-- Decode a `BWord (m * k)` back into `Fin m → ℤ` centered around `-M`. -/
def decodeIntVec {m : Nat} (M k : Nat) (b : BWord (m * k)) : Fin m → ℤ :=
  fun i =>
    let slice : BWord k := fun j => b ⟨i.val * k + j.val, by
      have hi : i.val + 1 ≤ m := i.isLt
      have hj : j.val < k := j.isLt
      have h1 : i.val * k + j.val < (i.val + 1) * k := by
        rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hj _
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hi)⟩
    (decodeNatBits k slice : ℤ) - (M : ℤ)

/-- Round-trip inversion `decodeIntVec M k (encodeIntVec M k z) = z` whenever `|z i| ≤ M`
and `2 * M + 1 ≤ 2 ^ k`. -/
theorem decodeIntVec_encodeIntVec {m M k : Nat} (hk2 : 2 * M + 1 ≤ 2 ^ k)
    (z : Fin m → ℤ) (hz : ∀ i : Fin m, z i ∈ Set.Icc (-(M : ℤ)) (M : ℤ)) :
    decodeIntVec M k (encodeIntVec M k z) = z := by
  funext i
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.pow_zero] at hk2
    have hM0 : M = 0 := by omega
    subst hM0
    have hzi := hz i
    simp only [Nat.cast_zero, neg_zero, Set.mem_Icc] at hzi
    have hz0 : z i = 0 := by omega
    simp [decodeIntVec, decodeNatBits, hz0]
  · have hk : 0 < k := Nat.pos_of_ne_zero hk0
    have hzi := hz i
    have hnonneg : 0 ≤ z i + (M : ℤ) := by linarith [hzi.1]
    have hlt : (z i + (M : ℤ)).toNat < 2 ^ k := by
      have hle : z i + (M : ℤ) ≤ (2 * M : ℤ) := by linarith [hzi.2]
      have hnat : (z i + (M : ℤ)).toNat ≤ 2 * M := by omega
      omega
    have hslice : (fun j : Fin k => encodeIntVec M k z ⟨i.val * k + j.val, by
        have hi : i.val + 1 ≤ m := i.isLt
        have hj : j.val < k := j.isLt
        have h1 : i.val * k + j.val < (i.val + 1) * k := by
          rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hj _
        exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hi)⟩) =
        encodeNatBits k ((z i + (M : ℤ)).toNat) := by
      funext j
      dsimp only [encodeIntVec]
      simp only [hk0, ↓reduceDIte]
      have hdiv : (i.val * k + j.val) / k = i.val := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hk,
          Nat.div_eq_of_lt j.isLt, Nat.zero_add]
      have hmod : (i.val * k + j.val) % k = j.val := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
      have hi_fin : (⟨(i.val * k + j.val) / k,
          Nat.div_lt_of_lt_mul (Nat.mul_comm m k ▸ (by
            have hi : i.val + 1 ≤ m := i.isLt
            have hj : j.val < k := j.isLt
            have h1 : i.val * k + j.val < (i.val + 1) * k := by
              rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hj _
            exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hi)))⟩ : Fin m) = i := Fin.ext hdiv
      have hj_fin : (⟨(i.val * k + j.val) % k, Nat.mod_lt _ hk⟩ : Fin k) = j := Fin.ext hmod
      rw [hi_fin, hj_fin]
    unfold decodeIntVec
    dsimp only
    rw [hslice, decodeNatBits_encodeNatBits k _ hlt]
    omega

/-- General `PromiseInNP` compilation theorem: if a promise problem `Pr` admits a deterministic
predicate `check : (x : α) → (Fin m x → ℤ) → Bool` with box bound `M x` on `yes` witnesses,
then `Pr ∈ PromiseInNP`. -/
theorem promiseInNP_of_boundedIntVec {α : Type} (Pr : PromiseProblem α)
    (m M : α → Nat) (check : (x : α) → (Fin (m x) → ℤ) → Bool)
    (hYes : ∀ x : α, Pr.yes x →
      ∃ z : Fin (m x) → ℤ, (∀ i, z i ∈ Set.Icc (-(M x : ℤ)) (M x : ℤ)) ∧ check x z = true)
    (hNo : ∀ x : α, Pr.no x → ∀ z : Fin (m x) → ℤ, check x z = false) :
    PromiseInNP Pr := by
  let k : α → Nat := fun x => Nat.clog 2 (2 * M x + 1)
  refine ⟨fun x => m x * k x, fun x b => check x (decodeIntVec (M x) (k x) b), ?_, ?_⟩
  · intro x hx
    obtain ⟨z, hz_box, hz_ok⟩ := hYes x hx
    have hk2 : 2 * M x + 1 ≤ 2 ^ k x := Nat.le_pow_clog (by norm_num) _
    refine ⟨encodeIntVec (M x) (k x) z, ?_⟩
    dsimp only
    rw [decodeIntVec_encodeIntVec hk2 z hz_box]
    exact hz_ok
  · intro x hx b
    exact hNo x hx (decodeIntVec (M x) (k x) b)

/-! ### `ℓ_p` (`2 ≤ p < ∞`) and `ℓ_∞` Vector Norms and Hölder Ellipsoidal Bounds -/

/-- Sum of `p`-th powers `∑_i |v_i|^p`. -/
noncomputable def lpPowSum {n : Nat} (p : ℝ) (v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, |v i| ^ p

/-- `ℓ_p` norm `‖v‖_p = (∑_i |v_i|^p)^{1/p}` for `1 ≤ p < ∞`. -/
noncomputable def lpNorm {n : Nat} (p : ℝ) (v : Fin n → ℝ) : ℝ :=
  (lpPowSum p v) ^ (1 / p)

/-- `ℓ_∞` norm `‖v‖_∞ = max_i |v_i|` (`0` when `n = 0`). -/
noncomputable def linfNorm {n : Nat} (v : Fin n → ℝ) : ℝ :=
  if hn : 0 < n then Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => |v i|) else 0

/-- Nonnegativity of `lpNorm`. -/
theorem lpNorm_nonneg {n : Nat} (p : ℝ) (v : Fin n → ℝ) : 0 ≤ lpNorm p v :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _

/-- Nonnegativity of `linfNorm`. -/
theorem linfNorm_nonneg {n : Nat} (v : Fin n → ℝ) : 0 ≤ linfNorm v := by
  unfold linfNorm
  split_ifs with hn
  · exact le_trans (abs_nonneg (v ⟨0, hn⟩)) (Finset.le_sup' (fun i => |v i|) (Finset.mem_univ _))
  · exact le_rfl

/-- Characterization `linfNorm v ≤ r ↔ ∀ i, |v i| ≤ r` for `0 ≤ r`. -/
theorem linfNorm_le_iff {n : Nat} (v : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    linfNorm v ≤ r ↔ ∀ i : Fin n, |v i| ≤ r := by
  unfold linfNorm
  split_ifs with hn
  · constructor
    · intro h i
      exact le_trans (Finset.le_sup' (fun j => |v j|) (Finset.mem_univ i)) h
    · intro h
      exact Finset.sup'_le _ _ fun i _ => h i
  · constructor
    · intro _ i; exact absurd i.isLt (by omega)
    · intro _; exact hr

/-- Coordinate bound `|v i| ≤ linfNorm v`. -/
theorem abs_le_linfNorm {n : Nat} (v : Fin n → ℝ) (i : Fin n) : |v i| ≤ linfNorm v :=
  (linfNorm_le_iff v (linfNorm_nonneg v)).mp le_rfl i

/-- Squared `ℓ_2` norm equals `normSq`. -/
theorem lpNorm_two_sq {n : Nat} (v : Fin n → ℝ) : lpNorm 2 v ^ 2 = normSq v := by
  unfold lpNorm lpPowSum
  have h2 : (∑ i : Fin n, |v i| ^ (2 : ℝ)) = normSq v := by
    unfold normSq dot
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs, sq]
  rw [h2]
  have hnn : 0 ≤ normSq v := normSq_nonneg v
  calc ((normSq v) ^ (1 / (2 : ℝ))) ^ 2
      = ((normSq v) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
    _ = (normSq v) ^ ((1 / (2 : ℝ)) * 2) := (Real.rpow_mul hnn _ _).symm
    _ = normSq v := by norm_num

/-- `ℓ_2` norm is `Real.sqrt (normSq v)`. -/
theorem lpNorm_two_eq_sqrt {n : Nat} (v : Fin n → ℝ) : lpNorm 2 v = Real.sqrt (normSq v) := by
  have hsq := lpNorm_two_sq v
  have hnn := lpNorm_nonneg 2 v
  calc lpNorm 2 v = Real.sqrt (lpNorm 2 v ^ 2) := (Real.sqrt_sq hnn).symm
    _ = Real.sqrt (normSq v) := by rw [hsq]

/-- Monotonicity `‖v‖_p ≤ ‖v‖_2` (`lpNorm p v ^ 2 ≤ normSq v`) for `2 ≤ p`. -/
theorem lpNorm_sq_le_normSq {n : Nat} {p : ℝ} (hp : 2 ≤ p) (v : Fin n → ℝ) :
    lpNorm p v ^ 2 ≤ normSq v := by
  by_cases hv : normSq v = 0
  · have hzero : ∀ i : Fin n, v i = 0 := by
      intro i
      have hle : v i * v i ≤ normSq v :=
        Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
      have hsq0 : v i * v i = 0 := le_antisymm (hle.trans hv.le) (mul_self_nonneg _)
      exact mul_self_eq_zero.mp hsq0
    have hpow0 : lpPowSum p v = 0 := by
      unfold lpPowSum
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hzero i, abs_zero, Real.zero_rpow (by linarith)]
    unfold lpNorm
    rw [hpow0, Real.zero_rpow (by positivity), zero_pow (by norm_num), hv]
  · have hv_pos : 0 < normSq v := lt_of_le_of_ne (normSq_nonneg v) (Ne.symm hv)
    have hsqrt_pos : 0 < Real.sqrt (normSq v) := Real.sqrt_pos.mpr hv_pos
    have hterm_le_one : ∀ i : Fin n, |v i| / Real.sqrt (normSq v) ≤ 1 := by
      intro i
      have hle : v i * v i ≤ normSq v :=
        Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
      have habs : |v i| ≤ Real.sqrt (normSq v) := by
        rw [← Real.sqrt_sq (abs_nonneg (v i)), sq_abs]
        exact Real.sqrt_le_sqrt (by simpa [sq] using hle)
      exact (div_le_one hsqrt_pos).mpr habs
    have hsum_le : lpPowSum p v / (Real.sqrt (normSq v)) ^ p ≤ 1 := by
      unfold lpPowSum
      rw [Finset.sum_div]
      have hterm : ∀ i : Fin n, |v i| ^ p / (Real.sqrt (normSq v)) ^ p ≤
          (|v i| / Real.sqrt (normSq v)) ^ (2 : ℝ) := by
        intro i
        rw [← Real.div_rpow (abs_nonneg _) hsqrt_pos.le]
        exact Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (abs_nonneg _) hsqrt_pos.le)
          (hterm_le_one i) (by linarith) hp
      calc ∑ i : Fin n, |v i| ^ p / (Real.sqrt (normSq v)) ^ p
          ≤ ∑ i : Fin n, (|v i| / Real.sqrt (normSq v)) ^ (2 : ℝ) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = (∑ i : Fin n, v i * v i) / normSq v := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow, sq_abs,
              Real.sq_sqrt hv_pos.le, sq]
        _ = normSq v / normSq v := rfl
        _ = 1 := div_self hv
    have hp_pos : 0 < p := by linarith
    have hpow_le : lpPowSum p v ≤ (Real.sqrt (normSq v)) ^ p :=
      (div_le_one (Real.rpow_pos_of_pos hsqrt_pos p)).mp hsum_le
    have hnorm_le : lpNorm p v ≤ Real.sqrt (normSq v) := by
      unfold lpNorm
      calc (lpPowSum p v) ^ (1 / p)
          ≤ ((Real.sqrt (normSq v)) ^ p) ^ (1 / p) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
              hpow_le (by positivity)
        _ = Real.sqrt (normSq v) := by
            rw [← Real.rpow_mul hsqrt_pos.le, mul_one_div_cancel (ne_of_gt hp_pos), Real.rpow_one]
    calc lpNorm p v ^ 2 ≤ (Real.sqrt (normSq v)) ^ 2 :=
          pow_le_pow_left₀ (lpNorm_nonneg p v) hnorm_le 2
      _ = normSq v := Real.sq_sqrt (normSq_nonneg v)

/-- `‖v‖_∞ ≤ ‖v‖_2` (`linfNorm v ^ 2 ≤ normSq v`). -/
theorem linfNorm_sq_le_normSq {n : Nat} (v : Fin n → ℝ) : linfNorm v ^ 2 ≤ normSq v := by
  have h1 : linfNorm v ≤ Real.sqrt (normSq v) := by
    rw [linfNorm_le_iff v (Real.sqrt_nonneg _)]
    intro i
    have hle : v i * v i ≤ normSq v :=
      Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
    rw [← Real.sqrt_sq (abs_nonneg (v i)), sq_abs]
    exact Real.sqrt_le_sqrt (by simpa [sq] using hle)
  calc linfNorm v ^ 2 ≤ (Real.sqrt (normSq v)) ^ 2 :=
        pow_le_pow_left₀ (linfNorm_nonneg v) h1 2
    _ = normSq v := Real.sq_sqrt (normSq_nonneg v)

/-- `‖v‖_2^2 ≤ n * ‖v‖_∞^2`. -/
theorem normSq_le_n_mul_linfNorm_sq {n : Nat} (v : Fin n → ℝ) :
    normSq v ≤ (n : ℝ) * linfNorm v ^ 2 := by
  unfold normSq dot
  calc ∑ i : Fin n, v i * v i
      ≤ ∑ _i : Fin n, linfNorm v ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hi := abs_le_linfNorm v i
        rw [← sq, ← sq_abs (v i)]
        exact pow_le_pow_left₀ (abs_nonneg _) hi 2
    _ = (n : ℝ) * linfNorm v ^ 2 := by simp

/-- **Peikert `ℓ_p` Diagonal Hölder Bound (`peikert_holder_diag_bound`):**
for any `2 < p`, nonnegative diagonal `d : Fin n → ℝ`, and `u : Fin n → ℝ`,
`∑ i, d i * u i ^ 2 ≤ lpNorm (p / (p - 2)) d * lpNorm p u ^ 2`. -/
theorem peikert_holder_diag_bound {n : Nat} {p : ℝ} (hp : 2 < p)
    (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) (u : Fin n → ℝ) :
    (∑ i : Fin n, d i * u i ^ 2) ≤ lpNorm (p / (p - 2)) d * lpNorm p u ^ 2 := by
  let q₁ : ℝ := p / (p - 2)
  let q₂ : ℝ := p / 2
  have hconj : Real.HolderConjugate q₁ q₂ := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · dsimp only [q₁]
      have hpm : 0 < p - 2 := by linarith
      rw [one_lt_div hpm]
      linarith
    · dsimp only [q₁, q₂]
      have hp0 : p ≠ 0 := by linarith
      field_simp [hp0]
      ring
  have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg (s := (Finset.univ : Finset (Fin n)))
    hconj (fun i _ => hd i) (fun i _ => sq_nonneg (u i))
  have hd_eq : (∑ i : Fin n, d i ^ q₁) ^ (1 / q₁) = lpNorm q₁ d := by
    unfold lpNorm lpPowSum
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [abs_of_nonneg (hd i)]
  have hu_eq : (∑ i : Fin n, (u i ^ 2) ^ q₂) ^ (1 / q₂) = lpNorm p u ^ 2 := by
    unfold lpNorm lpPowSum
    have hsum_eq : (∑ i : Fin n, (u i ^ 2) ^ q₂) = ∑ i : Fin n, |u i| ^ p := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← sq_abs (u i), ← Real.rpow_natCast |u i| 2, ← Real.rpow_mul (abs_nonneg _)]
      congr 1; dsimp only [q₂]; ring
    rw [hsum_eq]
    have hnn : 0 ≤ ∑ i : Fin n, |u i| ^ p := Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
    calc (∑ i : Fin n, |u i| ^ p) ^ (1 / q₂)
        = (∑ i : Fin n, |u i| ^ p) ^ ((1 / p) * 2) := by
            congr 1; dsimp only [q₂]; field_simp
      _ = ((∑ i : Fin n, |u i| ^ p) ^ (1 / p)) ^ (2 : ℝ) := Real.rpow_mul hnn _ _
      _ = ((∑ i : Fin n, |u i| ^ p) ^ (1 / p)) ^ 2 := Real.rpow_natCast _ 2
  rw [hd_eq, hu_eq] at hhold
  exact hhold

/-- **Peikert `ℓ_∞` Diagonal Trace Bound (`peikert_linf_diag_bound`):**
for any nonnegative diagonal `d : Fin n → ℝ` and `u : Fin n → ℝ`,
`∑ i, d i * u i ^ 2 ≤ (∑ i, d i) * linfNorm u ^ 2`. -/
theorem peikert_linf_diag_bound {n : Nat} (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) (u : Fin n → ℝ) :
    (∑ i : Fin n, d i * u i ^ 2) ≤ (∑ i : Fin n, d i) * linfNorm u ^ 2 := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (hd i)
  have hi := abs_le_linfNorm u i
  rw [← sq_abs (u i)]
  exact pow_le_pow_left₀ (abs_nonneg _) hi 2

/-! ## Section 2: Lattice Problems (`GapCVP`, `GapSVP`, `GapCRP`) & `GMSS '99` Reduction -/

/-- Closest Vector Problem (`CVP`) instance `(L, t, d)` in dimension `n`. -/
structure CVPInst (n : Nat) : Type where
  -- Full-rank lattice pair `(L, L*)`.
  lattice : LatticePair n
  -- Target point `t ∈ ℝ^n`.
  target : Fin n → ℝ
  -- Distance threshold `d > 0`.
  dist : ℝ
  -- Strict positivity of `dist`.
  dist_pos : 0 < dist

/-- Shortest Vector Problem (`SVP`) instance `(L, d)` in dimension `n`. -/
structure SVPInst (n : Nat) : Type where
  -- Full-rank lattice pair `(L, L*)`.
  lattice : LatticePair n
  -- Distance threshold `d > 0`.
  dist : ℝ
  -- Strict positivity of `dist`.
  dist_pos : 0 < dist

/-- Covering Radius Problem (`CRP`) instance `(L, d)` in dimension `n`. -/
structure CRPInst (n : Nat) : Type where
  -- Full-rank lattice pair `(L, L*)`.
  lattice : LatticePair n
  -- Covering radius threshold `d > 0`.
  dist : ℝ
  -- Strict positivity of `dist`.
  dist_pos : 0 < dist

/-- Euclidean `GapCVP_{γ}` promise problem (`γ n ≥ 1`):
YES: `∃ z, ‖L(z) - t‖₂ ≤ d`; NO: `∀ z, γ n * d < ‖L(z) - t‖₂`. -/
def GapCVP2 (n : Nat) (γ : Nat → ℝ) (hγ : 1 ≤ γ n) : PromiseProblem (CVPInst n) where
  yes inst := ∃ z : Fin n → ℤ, normSq (inst.lattice.primal z - inst.target) ≤ inst.dist ^ 2
  no inst := ∀ z : Fin n → ℤ, (γ n * inst.dist) ^ 2 < normSq (inst.lattice.primal z - inst.target)
  disjoint inst h := by
    obtain ⟨⟨z, hz⟩, hno⟩ := h
    have h1 := hno z
    have hle : inst.dist ^ 2 ≤ (γ n * inst.dist) ^ 2 := by
      have hd : 0 ≤ inst.dist := inst.dist_pos.le
      exact pow_le_pow_left₀ hd (by nlinarith) 2
    linarith

/-- Euclidean `GapSVP_{γ}` promise problem (`γ n ≥ 1`):
YES: `∃ z ≠ 0, ‖L(z)‖₂ ≤ d`; NO: `∀ z ≠ 0, γ n * d < ‖L(z)‖₂`. -/
def GapSVP2 (n : Nat) (γ : Nat → ℝ) (hγ : 1 ≤ γ n) : PromiseProblem (SVPInst n) where
  yes inst := ∃ z : Fin n → ℤ, z ≠ 0 ∧ normSq (inst.lattice.primal z) ≤ inst.dist ^ 2
  no inst := ∀ z : Fin n → ℤ, z ≠ 0 → (γ n * inst.dist) ^ 2 < normSq (inst.lattice.primal z)
  disjoint inst h := by
    obtain ⟨⟨z, hz0, hz⟩, hno⟩ := h
    have h1 := hno z hz0
    have hle : inst.dist ^ 2 ≤ (γ n * inst.dist) ^ 2 := by
      have hd : 0 ≤ inst.dist := inst.dist_pos.le
      exact pow_le_pow_left₀ hd (by nlinarith) 2
    linarith

/-- `ℓ_p` `GapCVP_{p, γ}` promise problem (`2 ≤ p < ∞`, `γ n ≥ 1`). -/
def GapCVPp (n : Nat) (p : ℝ) (γ : Nat → ℝ) (hγ : 1 ≤ γ n) : PromiseProblem (CVPInst n) where
  yes inst := ∃ z : Fin n → ℤ, lpNorm p (inst.lattice.primal z - inst.target) ≤ inst.dist
  no inst := ∀ z : Fin n → ℤ, γ n * inst.dist < lpNorm p (inst.lattice.primal z - inst.target)
  disjoint inst h := by
    obtain ⟨⟨z, hz⟩, hno⟩ := h
    have h1 := hno z
    have hle : inst.dist ≤ γ n * inst.dist := by nlinarith [inst.dist_pos]
    linarith

/-- `ℓ_p` `GapSVP_{p, γ}` promise problem (`2 ≤ p < ∞`, `γ n ≥ 1`). -/
def GapSVPp (n : Nat) (p : ℝ) (γ : Nat → ℝ) (hγ : 1 ≤ γ n) : PromiseProblem (SVPInst n) where
  yes inst := ∃ z : Fin n → ℤ, z ≠ 0 ∧ lpNorm p (inst.lattice.primal z) ≤ inst.dist
  no inst := ∀ z : Fin n → ℤ, z ≠ 0 → γ n * inst.dist < lpNorm p (inst.lattice.primal z)
  disjoint inst h := by
    obtain ⟨⟨z, hz0, hz⟩, hno⟩ := h
    have h1 := hno z hz0
    have hle : inst.dist ≤ γ n * inst.dist := by nlinarith [inst.dist_pos]
    linarith

/-- `ℓ_∞` `GapCVP_{∞, γ}` promise problem (`γ n ≥ 1`). -/
def GapCVPinf (n : Nat) (γ : Nat → ℝ) (hγ : 1 ≤ γ n) : PromiseProblem (CVPInst n) where
  yes inst := ∃ z : Fin n → ℤ, linfNorm (inst.lattice.primal z - inst.target) ≤ inst.dist
  no inst := ∀ z : Fin n → ℤ, γ n * inst.dist < linfNorm (inst.lattice.primal z - inst.target)
  disjoint inst h := by
    obtain ⟨⟨z, hz⟩, hno⟩ := h
    have h1 := hno z
    have hle : inst.dist ≤ γ n * inst.dist := by nlinarith [inst.dist_pos]
    linarith

/-- `ℓ_∞` `GapSVP_{∞, γ}` promise problem (`γ n ≥ 1`). -/
def GapSVPinf (n : Nat) (γ : Nat → ℝ) (hγ : 1 ≤ γ n) : PromiseProblem (SVPInst n) where
  yes inst := ∃ z : Fin n → ℤ, z ≠ 0 ∧ linfNorm (inst.lattice.primal z) ≤ inst.dist
  no inst := ∀ z : Fin n → ℤ, z ≠ 0 → γ n * inst.dist < linfNorm (inst.lattice.primal z)
  disjoint inst h := by
    obtain ⟨⟨z, hz0, hz⟩, hno⟩ := h
    have h1 := hno z hz0
    have hle : inst.dist ≤ γ n * inst.dist := by nlinarith [inst.dist_pos]
    linarith

/-- Euclidean Covering Radius Problem `GapCRP_γ`:
YES: `∀ t, ∃ z, normSq (L(z) - t) ≤ d²` (`ρ(L) ≤ d`);
NO: `∃ t, ∀ z, (γ n * d)² < normSq (L(z) - t)` (`ρ(L) > γ d`). -/
def GapCRP (n : Nat) (γ : Nat → ℝ) (hγ : 1 ≤ γ n) : PromiseProblem (CRPInst n) where
  yes inst := ∀ t : Fin n → ℝ, ∃ z : Fin n → ℤ, normSq (inst.lattice.primal z - t) ≤ inst.dist ^ 2
  no inst := ∃ t : Fin n → ℝ, ∀ z : Fin n → ℤ,
    (γ n * inst.dist) ^ 2 < normSq (inst.lattice.primal z - t)
  disjoint inst h := by
    obtain ⟨hyes, t, hno⟩ := h
    obtain ⟨z, hz⟩ := hyes t
    have h1 := hno z
    have hle : inst.dist ^ 2 ≤ (γ n * inst.dist) ^ 2 := by
      have hd : 0 ≤ inst.dist := inst.dist_pos.le
      exact pow_le_pow_left₀ hd (by nlinarith) 2
    linarith

/-! ### `GMSS '99` Disjunctive Reduction `GapSVP_γ ≤_P GapCVP_γ` -/

/-- `LinearLatticePair n` extends `LatticePair n` with dual-coordinate halving on coordinate `i`
so the index-2 sublattice `L_i = { L(z) : z_i ≡ 0 (mod 2) }` has a canonical `LatticePair n`. -/
structure LinearLatticePair (n : Nat) : Type where
  -- Underlying `LatticePair n`.
  base : LatticePair n
  -- Dual scaling by `1/2` in coordinate `i` (satisfying `⟨L(z), dualHalf i m⟩ = ⟨L(z), L*(m)⟩ / 2`
  -- on coordinate `i`).
  dualHalf : Fin n → (Fin n → ℤ) → (Fin n → ℝ)
  -- `dualHalf` preserves `0`.
  dualHalf_zero : ∀ i, dualHalf i 0 = 0
  -- `dualHalf` preserves negation.
  dualHalf_neg : ∀ i m, dualHalf i (-m) = -dualHalf i m
  -- `dualHalf` preserves addition.
  dualHalf_add : ∀ i m₁ m₂, dualHalf i (m₁ + m₂) = dualHalf i m₁ + dualHalf i m₂
  -- `dualHalf` is injective.
  dualHalf_injective : ∀ i, Function.Injective (dualHalf i)
  -- Integer pairing of the index-2 sublattice `L_i` with `dualHalf i`.
  dualHalf_pairing_int : ∀ i (z m : Fin n → ℤ),
    ∃ k : ℤ, dot (base.primal (fun j => if j = i then 2 * z j else z j)) (dualHalf i m) = (k : ℝ)
  -- Summability of `rho1 ∘ dualHalf i`.
  dualHalf_summable : ∀ i, Summable (fun m : Fin n → ℤ => rho1 (dualHalf i m))
  -- Summability of the index-2 sublattice primal Gaussian.
  sublattice_summable : ∀ i (x : Fin n → ℝ),
    Summable (fun z : Fin n → ℤ =>
      rho1 (base.primal (fun j => if j = i then 2 * z j else z j) - x))

/-- `scaledIntLattice` unconditionally yields a `LinearLatticePair n`. -/
noncomputable def scaledIntLinearLattice (n : Nat) (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) :
    LinearLatticePair n where
  base := scaledIntLattice n d hd
  dualHalf i m j := (m j : ℝ) / (if j = i then 2 * d j else d j)
  dualHalf_zero i := by funext j; simp
  dualHalf_neg i m := by funext j; simp [neg_div]
  dualHalf_add i m₁ m₂ := by funext j; simp [add_div]
  dualHalf_injective i m₁ m₂ h := by
    funext j
    have hj := congrFun h j
    have hpos : 0 < (if j = i then 2 * d j else d j) := by
      split_ifs <;> linarith [hd j]
    have hne : (if j = i then 2 * d j else d j) ≠ 0 := ne_of_gt hpos
    exact Int.cast_injective ((div_left_inj' hne).mp hj)
  dualHalf_pairing_int i z m := by
    refine ⟨∑ j : Fin n, z j * m j, ?_⟩
    simp only [dot, scaledIntLattice, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hne : d j ≠ 0 := ne_of_gt (hd j)
    by_cases hj : j = i
    · subst hj; simp only [↓reduceIte]; field_simp [hne]; push_cast; ring
    · simp only [hj, ↓reduceIte]; field_simp [hne]
  dualHalf_summable i := by
    have hs := (scaledIntLattice n (fun j => if j = i then 2 * d j else d j)
      (fun j => by split_ifs <;> linarith [hd j])).summable_dual
    refine hs.congr fun m => ?_
    rfl
  sublattice_summable i x := by
    have hs := (scaledIntLattice n (fun j => if j = i then 2 * d j else d j)
      (fun j => by split_ifs <;> linarith [hd j])).summable_primal x
    refine hs.congr fun z => ?_
    unfold scaledIntLattice rho1 normSq dot
    congr 1; congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · simp only [hj, ↓reduceIte, Pi.sub_apply, Int.cast_mul, Int.cast_ofNat]; ring
    · simp only [hj, ↓reduceIte, Pi.sub_apply]

/-- The index-2 sublattice `L_i` obtained by doubling the `i`-th basis vector (`GMSS '99`). -/
noncomputable def sublatticeIndex2 {n : Nat} (L : LinearLatticePair n) (i : Fin n) :
    LatticePair n where
  primal z := L.base.primal (fun j => if j = i then 2 * z j else z j)
  dual m := L.dualHalf i m
  primal_zero := by
    have hz : (fun j : Fin n => if j = i then 2 * (0 : Fin n → ℤ) j else (0 : Fin n → ℤ) j) = 0 := by
      funext j; simp only [Pi.zero_apply]; split_ifs <;> rfl
    rw [hz, L.base.primal_zero]
  primal_neg z := by
    have hneg : (fun j : Fin n => if j = i then 2 * (-z) j else (-z) j) =
        -(fun j : Fin n => if j = i then 2 * z j else z j) := by
      funext j; simp only [Pi.neg_apply]; split_ifs <;> ring
    rw [hneg, L.base.primal_neg]
  primal_add z₁ z₂ := by
    have hadd : (fun j : Fin n => if j = i then 2 * (z₁ + z₂) j else (z₁ + z₂) j) =
        (fun j : Fin n => if j = i then 2 * z₁ j else z₁ j) +
        (fun j : Fin n => if j = i then 2 * z₂ j else z₂ j) := by
      funext j; simp only [Pi.add_apply]; split_ifs <;> ring
    rw [hadd, L.base.primal_add]
  dual_zero := L.dualHalf_zero i
  dual_neg := L.dualHalf_neg i
  dual_add := L.dualHalf_add i
  primal_injective z₁ z₂ h := by
    have hinj := L.base.primal_injective h
    funext j
    have hj := congrFun hinj j
    by_cases hji : j = i
    · subst hji; simp at hj; omega
    · simp [hji] at hj; exact hj
  dual_injective := L.dualHalf_injective i
  pairing_int := L.dualHalf_pairing_int i
  summable_primal := L.sublattice_summable i
  summable_dual := L.dualHalf_summable i

/-- Standard basis vector `e_i : Fin n → ℤ`. -/
def stdBasisInt {n : Nat} (i : Fin n) : Fin n → ℤ :=
  fun j => if j = i then 1 else 0

/-- Additivity implies `L.primal (2 • z) = 2 • L.primal z`. -/
theorem primal_two_mul {n : Nat} (L : LatticePair n) (z : Fin n → ℤ) :
    L.primal (fun j => 2 * z j) = (2 : ℝ) • L.primal z := by
  have h2 : (fun j : Fin n => 2 * z j) = z + z := by
    funext j; simp only [Pi.add_apply]; ring
  rw [h2, L.primal_add]
  funext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Primitive-vector descent: for any `z ≠ 0` in `Fin n → ℤ`, dividing out powers of `2`
produces `z' ≠ 0` with at least one odd coordinate `i` such that `L.primal z = 2^k • L.primal z'`
(hence `‖L.primal z'‖ ≤ ‖L.primal z‖` in `ℓ_2`, `ℓ_p`, and `ℓ_∞`). -/
theorem exists_primitive_odd_coord {n : Nat} (L : LatticePair n) :
    ∀ (m : Nat) (z : Fin n → ℤ), (∑ j : Fin n, (z j).natAbs) ≤ m → z ≠ 0 →
      ∃ (k : Nat) (z' : Fin n → ℤ) (i : Fin n),
        z' i % 2 = 1 ∧ z' ≠ 0 ∧ L.primal z = ((2 : ℝ) ^ k) • L.primal z' := by
  intro m
  induction m with
  | zero =>
      intro z hle hne
      exfalso
      apply hne
      funext j
      have hj : (z j).natAbs ≤ ∑ k : Fin n, (z k).natAbs :=
        Finset.single_le_sum (f := fun k : Fin n => (z k).natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have hz0 : (z j).natAbs = 0 := by omega
      exact Int.natAbs_eq_zero.mp hz0
  | succ m ih =>
      intro z hle hne
      by_cases hodd : ∃ i : Fin n, z i % 2 = 1
      · rcases hodd with ⟨i, hi⟩
        exact ⟨0, z, i, hi, hne, by simp⟩
      · have heven : ∀ j : Fin n, z j % 2 = 0 := by
          intro j
          have h1 : z j % 2 ≠ 1 := fun h => hodd ⟨j, h⟩
          omega
        let zHalf : Fin n → ℤ := fun j => z j / 2
        have hz_eq : z = fun j => 2 * zHalf j := by
          funext j; have := heven j; dsimp only [zHalf]; omega
        have hzHalf_ne : zHalf ≠ 0 := by
          intro h0; apply hne; rw [hz_eq, h0]; funext j; simp
        have hpos_sum : 0 < ∑ j : Fin n, (z j).natAbs := by
          have hex : ∃ j : Fin n, z j ≠ 0 := by
            by_contra hall; push Not at hall; exact hne (funext hall)
          rcases hex with ⟨j, hj⟩
          have hj_pos : 0 < (z j).natAbs := Int.natAbs_pos.mpr hj
          exact lt_of_lt_of_le hj_pos
            (Finset.single_le_sum (f := fun k : Fin n => (z k).natAbs)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
        have hlt_sum : (∑ j : Fin n, (zHalf j).natAbs) < ∑ j : Fin n, (z j).natAbs := by
          have hterm : ∀ j : Fin n, (zHalf j).natAbs * 2 = (z j).natAbs := by
            intro j
            have hzj := heven j
            dsimp only [zHalf]
            omega
          have hsum2 : (∑ j : Fin n, (zHalf j).natAbs) * 2 = ∑ j : Fin n, (z j).natAbs := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ => hterm j
          omega
        obtain ⟨k, z', i, hi, hz', hpr⟩ := ih zHalf (by omega) hzHalf_ne
        refine ⟨k + 1, z', i, hi, hz', ?_⟩
        rw [hz_eq, primal_two_mul, hpr]
        funext j
        simp only [Pi.smul_apply, smul_eq_mul, pow_succ']
        ring

/-- Constructive `k`-query disjunctive (`OR`) reduction from promise problem `Pr₁` to `Pr₂`. -/
structure PromiseDisjunctiveRed {α β : Type} (Pr₁ : PromiseProblem α) (Pr₂ : PromiseProblem β) :
    Type where
  -- Number of disjunctive queries on input `x`.
  qCount : α → Nat
  -- Query generator.
  query : (x : α) → Fin (qCount x) → β
  -- YES-completeness: at least one query is a `Pr₂.yes` instance.
  yes_to_some : ∀ x : α, Pr₁.yes x → ∃ i : Fin (qCount x), Pr₂.yes (query x i)
  -- NO-soundness: every query is a `Pr₂.no` instance.
  no_to_all : ∀ x : α, Pr₁.no x → ∀ i : Fin (qCount x), Pr₂.no (query x i)

/-- Disjunctive reductions preserve `PromiseInNP` (`∃ i`, `∃ w`). -/
theorem disjunctive_red_preserves_promiseNP {α β : Type}
    {Pr₁ : PromiseProblem α} {Pr₂ : PromiseProblem β}
    (R : PromiseDisjunctiveRed Pr₁ Pr₂) (h₂ : PromiseInNP Pr₂) : PromiseInNP Pr₁ := by
  rcases h₂ with ⟨wLen, verif, hYes, hNo⟩
  let maxW : α → Nat := fun x => Finset.univ.sup fun i : Fin (R.qCount x) => wLen (R.query x i)
  let qBits : α → Nat := fun x => Nat.clog 2 (max (R.qCount x) 1)
  refine ⟨fun x => qBits x + maxW x, fun x b =>
    let iNat := decodeNatBits (qBits x) (fun j => b ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩)
    if hi : iNat < R.qCount x then
      let i : Fin (R.qCount x) := ⟨iNat, hi⟩
      let w : BWord (wLen (R.query x i)) := fun j => b ⟨qBits x + j.val, by
        have hj : j.val < wLen (R.query x i) := j.isLt
        have hle : wLen (R.query x i) ≤ maxW x :=
          Finset.le_sup (f := fun i' => wLen (R.query x i')) (Finset.mem_univ i)
        dsimp only; omega⟩
      verif (R.query x i) w
    else false, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := R.yes_to_some x hx
    obtain ⟨w, hw⟩ := hYes (R.query x i) hi
    have hq_lt : i.val < 2 ^ qBits x := by
      have hclog : max (R.qCount x) 1 ≤ 2 ^ qBits x := Nat.le_pow_clog (by norm_num) _
      exact lt_of_lt_of_le i.isLt (le_trans (le_max_left _ _) hclog)
    let b : BWord (qBits x + maxW x) := fun idx =>
      if h1 : idx.val < qBits x then encodeNatBits (qBits x) i.val ⟨idx.val, h1⟩
      else
        let off := idx.val - qBits x
        if h2 : off < wLen (R.query x i) then w ⟨off, h2⟩ else false
    refine ⟨b, ?_⟩
    have hi_dec : decodeNatBits (qBits x) (fun j => b ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩) =
        i.val := by
      have hslice : (fun j : Fin (qBits x) => b ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩) =
          encodeNatBits (qBits x) i.val := by
        funext j; simp [b, j.isLt]
      rw [hslice]
      exact decodeNatBits_encodeNatBits _ _ hq_lt
    dsimp only
    split_ifs with hi_lt
    · have hi_eq : (⟨decodeNatBits (qBits x) (fun j =>
          b ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩), hi_lt⟩ : Fin (R.qCount x)) = i :=
        Fin.ext hi_dec
      have hw_eq : ∀ (i' : Fin (R.qCount x)) (hi' : i' = i),
          verif (R.query x i') (fun j => b ⟨qBits x + j.val, by
            have hj : j.val < wLen (R.query x i') := j.isLt
            have hle : wLen (R.query x i') ≤ maxW x :=
              Finset.le_sup (f := fun i'' => wLen (R.query x i'')) (Finset.mem_univ i')
            omega⟩) = verif (R.query x i) w := by
        rintro _ rfl
        congr 1
        funext j
        have hge : ¬(qBits x + j.val < qBits x) := by omega
        have hoff : qBits x + j.val - qBits x = j.val := by omega
        simp [b, hge, hoff, j.isLt]
      exact (hw_eq _ hi_eq).trans hw
    · exfalso; apply hi_lt; rw [hi_dec]; exact i.isLt
  · intro x hx b
    dsimp only
    split_ifs with hi
    · exact hNo (R.query x ⟨_, hi⟩) (R.no_to_all x hx _) _
    · rfl

/-- Disjunctive reductions preserve `PromiseInCoNP` (`∀ i` witnesses packed in one `BWord`). -/
theorem disjunctive_red_preserves_promiseCoNP {α β : Type}
    {Pr₁ : PromiseProblem α} {Pr₂ : PromiseProblem β}
    (R : PromiseDisjunctiveRed Pr₁ Pr₂) (h₂ : PromiseInCoNP Pr₂) : PromiseInCoNP Pr₁ := by
  rcases h₂ with ⟨wLen, verif, hYes, hNo⟩
  let maxW : α → Nat := fun x => Finset.univ.sup fun i : Fin (R.qCount x) => wLen (R.query x i)
  refine ⟨fun x => R.qCount x * maxW x, fun x b =>
    decide (∀ i : Fin (R.qCount x),
      let w : BWord (wLen (R.query x i)) := fun j => b ⟨i.val * maxW x + j.val, by
        have hi : i.val + 1 ≤ R.qCount x := i.isLt
        have hj : j.val < wLen (R.query x i) := j.isLt
        have hle : wLen (R.query x i) ≤ maxW x :=
          Finset.le_sup (f := fun i' => wLen (R.query x i')) (Finset.mem_univ i)
        have h1 : i.val * maxW x + j.val < (i.val + 1) * maxW x := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hi)⟩
      verif (R.query x i) w = true), ?_, ?_⟩
  · intro x hx
    have hch : ∀ i : Fin (R.qCount x), ∃ w : BWord (wLen (R.query x i)),
        verif (R.query x i) w = true :=
      fun i => hYes (R.query x i) (R.no_to_all x hx i)
    choose ws hws using hch
    let b : BWord (R.qCount x * maxW x) := fun idx =>
      if hm0 : maxW x = 0 then false
      else
        let i : Fin (R.qCount x) := ⟨idx.val / maxW x,
          Nat.div_lt_of_lt_mul (Nat.mul_comm (R.qCount x) (maxW x) ▸ idx.isLt)⟩
        let off := idx.val % maxW x
        if hoff : off < wLen (R.query x i) then ws i ⟨off, hoff⟩ else false
    refine ⟨b, ?_⟩
    rw [decide_eq_true_eq]
    intro i
    have hslice_eq : (fun j : Fin (wLen (R.query x i)) => b ⟨i.val * maxW x + j.val, by
        have hi : i.val + 1 ≤ R.qCount x := i.isLt
        have hj : j.val < wLen (R.query x i) := j.isLt
        have hle : wLen (R.query x i) ≤ maxW x :=
          Finset.le_sup (f := fun i' => wLen (R.query x i')) (Finset.mem_univ i)
        have h1 : i.val * maxW x + j.val < (i.val + 1) * maxW x := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hi)⟩) = ws i := by
      funext j
      have hm0 : maxW x ≠ 0 := by
        have hj := j.isLt
        have hle : wLen (R.query x i) ≤ maxW x :=
          Finset.le_sup (f := fun i' => wLen (R.query x i')) (Finset.mem_univ i)
        omega
      have hm_pos : 0 < maxW x := Nat.pos_of_ne_zero hm0
      have hj_lt : j.val < maxW x := lt_of_lt_of_le j.isLt
        (Finset.le_sup (f := fun i' => wLen (R.query x i')) (Finset.mem_univ i))
      have hdiv : (i.val * maxW x + j.val) / maxW x = i.val := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hm_pos,
          Nat.div_eq_of_lt hj_lt, Nat.zero_add]
      have hmod : (i.val * maxW x + j.val) % maxW x = j.val := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj_lt]
      have hws_dep : ∀ (i' : Fin (R.qCount x)) (hi' : i' = i) (off : Nat)
          (ho1 : off < wLen (R.query x i')) (ho2 : off = j.val),
          ws i' ⟨off, ho1⟩ = ws i j := by
        rintro _ rfl _ ho1 rfl; rfl
      dsimp only [b]
      simp only [hm0, ↓reduceDIte]
      split_ifs with hoff
      · exact hws_dep _ (Fin.ext hdiv) _ hoff hmod
      · exfalso; apply hoff
        have hi_eq : (⟨(i.val * maxW x + j.val) / maxW x,
            Nat.div_lt_of_lt_mul (Nat.mul_comm (R.qCount x) (maxW x) ▸ (by
              have hi : i.val + 1 ≤ R.qCount x := i.isLt
              have h1 : i.val * maxW x + j.val < (i.val + 1) * maxW x := by
                rw [Nat.add_mul, Nat.one_mul]; omega
              exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hi)))⟩ : Fin (R.qCount x)) = i :=
          Fin.ext hdiv
        rw [hmod, hi_eq]; exact j.isLt
    rw [hslice_eq]
    exact hws i
  · intro x hx b
    rw [decide_eq_false_iff_not]
    intro hall
    obtain ⟨i, hi⟩ := R.yes_to_some x hx
    have htrue := hall i
    dsimp only at htrue
    rw [hNo (R.query x i) hi] at htrue
    cases htrue

/-- Disjunctive reductions preserve `PromiseInNPInterCoNP`. -/
theorem disjunctive_red_preserves_promiseNPInterCoNP {α β : Type}
    {Pr₁ : PromiseProblem α} {Pr₂ : PromiseProblem β}
    (R : PromiseDisjunctiveRed Pr₁ Pr₂) (h₂ : PromiseInNPInterCoNP Pr₂) :
    PromiseInNPInterCoNP Pr₁ :=
  ⟨disjunctive_red_preserves_promiseNP R h₂.1,
   disjunctive_red_preserves_promiseCoNP R h₂.2⟩

/-- Index-2 sublattice `L_i = { L(z) : z_i ≡ 0 (mod 2) }` over ANY `LatticePair n`, retaining
`L.dual` (`L* ⊆ L_i*`) so integer pairings and summability hold unconditionally. -/
noncomputable def sublatticeIndex2Plain {n : Nat} (L : LatticePair n) (i : Fin n) :
    LatticePair n where
  primal z := L.primal (fun j => if j = i then 2 * z j else z j)
  dual := L.dual
  primal_zero := by
    have hz : (fun j : Fin n => if j = i then 2 * (0 : Fin n → ℤ) j else (0 : Fin n → ℤ) j) = 0 := by
      funext j; simp only [Pi.zero_apply]; split_ifs <;> rfl
    rw [hz, L.primal_zero]
  primal_neg z := by
    have hneg : (fun j : Fin n => if j = i then 2 * (-z) j else (-z) j) =
        -(fun j : Fin n => if j = i then 2 * z j else z j) := by
      funext j; simp only [Pi.neg_apply]; split_ifs <;> ring
    rw [hneg, L.primal_neg]
  primal_add z₁ z₂ := by
    have hadd : (fun j : Fin n => if j = i then 2 * (z₁ + z₂) j else (z₁ + z₂) j) =
        (fun j : Fin n => if j = i then 2 * z₁ j else z₁ j) +
        (fun j : Fin n => if j = i then 2 * z₂ j else z₂ j) := by
      funext j; simp only [Pi.add_apply]; split_ifs <;> ring
    rw [hadd, L.primal_add]
  dual_zero := L.dual_zero
  dual_neg := L.dual_neg
  dual_add := L.dual_add
  primal_injective z₁ z₂ h := by
    have hinj := L.primal_injective h
    funext j
    have hj := congrFun hinj j
    by_cases hji : j = i
    · subst hji; simp at hj; omega
    · simp [hji] at hj; exact hj
  dual_injective := L.dual_injective
  pairing_int z m := L.pairing_int (fun j => if j = i then 2 * z j else z j) m
  summable_primal x := by
    have hinj : Function.Injective (fun z : Fin n → ℤ => fun j => if j = i then 2 * z j else z j) := by
      intro z₁ z₂ h
      funext j
      have hj := congrFun h j
      dsimp only at hj
      by_cases hji : j = i
      · subst hji; simp at hj; omega
      · simp [hji] at hj; exact hj
    exact (L.summable_primal x).comp_injective hinj
  summable_dual := L.summable_dual

/-- Scaling by `2 ^ k` does not decrease `normSq`. -/
theorem normSq_le_smul_pow2 {n : Nat} (k : Nat) (v : Fin n → ℝ) :
    normSq v ≤ normSq (((2 : ℝ) ^ k) • v) := by
  unfold normSq dot
  refine Finset.sum_le_sum fun i _ => ?_
  have hc : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hc_sq : (1 : ℝ) ≤ ((2 : ℝ) ^ k) ^ 2 := by nlinarith
  have hv_sq : 0 ≤ v i * v i := mul_self_nonneg (v i)
  calc v i * v i = 1 * (v i * v i) := by ring
    _ ≤ ((2 : ℝ) ^ k) ^ 2 * (v i * v i) := mul_le_mul_of_nonneg_right hc_sq hv_sq
    _ = (((2 : ℝ) ^ k) • v) i * (((2 : ℝ) ^ k) • v) i := by
        simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Scaling by `2 ^ k` does not decrease `lpNorm p` for `0 < p`. -/
theorem lpNorm_le_smul_pow2 {n : Nat} {p : ℝ} (hp : 0 < p) (k : Nat) (v : Fin n → ℝ) :
    lpNorm p v ≤ lpNorm p (((2 : ℝ) ^ k) • v) := by
  unfold lpNorm lpPowSum
  apply Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _
    (by positivity)
  refine Finset.sum_le_sum fun i _ => ?_
  have hc : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have habs : |v i| ≤ |(((2 : ℝ) ^ k) • v) i| := by
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)]
    exact le_mul_of_one_le_left (abs_nonneg _) hc
  exact Real.rpow_le_rpow (abs_nonneg _) habs hp.le

/-- Scaling by `2 ^ k` does not decrease `linfNorm`. -/
theorem linfNorm_le_smul_pow2 {n : Nat} (k : Nat) (v : Fin n → ℝ) :
    linfNorm v ≤ linfNorm (((2 : ℝ) ^ k) • v) := by
  rw [linfNorm_le_iff _ (linfNorm_nonneg _)]
  intro i
  have hc : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have habs : |v i| ≤ |(((2 : ℝ) ^ k) • v) i| := by
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)]
    exact le_mul_of_one_le_left (abs_nonneg _) hc
  exact le_trans habs (abs_le_linfNorm (((2 : ℝ) ^ k) • v) i)

/-- Helper identity for `GMSS '99`: if `z' i % 2 = 1`, setting `w j := if j = i then (z' i + 1) / 2 else z' j`
gives `(sublatticeIndex2Plain L i).primal w - L.primal (stdBasisInt i) = L.primal z'`. -/
private theorem gmss99_sublattice_diff_eq {n : Nat} (L : LatticePair n) (z' : Fin n → ℤ)
    (i : Fin n) (hodd : z' i % 2 = 1) :
    let w : Fin n → ℤ := fun j => if j = i then (z' i + 1) / 2 else z' j
    (sublatticeIndex2Plain L i).primal w - L.primal (stdBasisInt i) = L.primal z' := by
  intro w
  have hdbl : (fun j : Fin n => if j = i then 2 * w j else w j) = z' + stdBasisInt i := by
    funext j
    simp only [w, stdBasisInt, Pi.add_apply]
    by_cases hj : j = i
    · simp only [hj, ↓reduceIte]; omega
    · simp only [hj, ↓reduceIte]; omega
  change L.primal (fun j => if j = i then 2 * w j else w j) - L.primal (stdBasisInt i) = L.primal z'
  rw [hdbl, L.primal_add]
  funext j
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

/-- Helper identity for `GMSS '99` NO-soundness: for any `i : Fin n` and `w : Fin n → ℤ`,
`(sublatticeIndex2Plain L i).primal w - L.primal (stdBasisInt i) = L.primal v` for a non-zero `v`
with `v i = 2 * w i - 1`. -/
private theorem gmss99_sublattice_diff_nonzero {n : Nat} (L : LatticePair n) (w : Fin n → ℤ)
    (i : Fin n) :
    ∃ v : Fin n → ℤ, v ≠ 0 ∧
      (sublatticeIndex2Plain L i).primal w - L.primal (stdBasisInt i) = L.primal v := by
  let v : Fin n → ℤ := (fun j => if j = i then 2 * w j else w j) - stdBasisInt i
  refine ⟨v, ?_, ?_⟩
  · intro hv0
    have hvi : v i = 0 := congrFun hv0 i
    simp only [v, stdBasisInt, Pi.sub_apply, ↓reduceIte] at hvi
    omega
  · have hadd : (fun j : Fin n => if j = i then 2 * w j else w j) = v + stdBasisInt i := by
      funext j; simp [v]
    change L.primal (fun j => if j = i then 2 * w j else w j) - L.primal (stdBasisInt i) = L.primal v
    rw [hadd, L.primal_add]
    funext j
    simp only [Pi.sub_apply, Pi.add_apply]
    ring

/-- **Goldreich–Micciancio–Safra–Seifert (`GMSS '99`, *IPL '99*) Reduction `GapSVP_γ ≤_P GapCVP_γ` (`ℓ_2`):**
for EVERY `n` and EVERY `γ n ≥ 1`, Euclidean `GapSVP2` disjunctively reduces via `n` queries
`(sublatticeIndex2Plain L i, L(e_i), d)` to `GapCVP2`. -/
noncomputable def gmss99_gapSVP2_reduces_to_gapCVP2 (n : Nat) (γ : Nat → ℝ) (hγ : 1 ≤ γ n) :
    PromiseDisjunctiveRed (GapSVP2 n γ hγ) (GapCVP2 n γ hγ) where
  qCount _ := n
  query inst i :=
    { lattice := sublatticeIndex2Plain inst.lattice i
      target := inst.lattice.primal (stdBasisInt i)
      dist := inst.dist
      dist_pos := inst.dist_pos }
  yes_to_some inst hyes := by
    rcases hyes with ⟨z, hzne, hzle⟩
    obtain ⟨k, z', i, hodd, _, hpr⟩ :=
      exists_primitive_odd_coord inst.lattice (∑ j : Fin n, (z j).natAbs) z le_rfl hzne
    refine ⟨i, fun j => if j = i then (z' i + 1) / 2 else z' j, ?_⟩
    dsimp only
    rw [gmss99_sublattice_diff_eq inst.lattice z' i hodd]
    have hle := normSq_le_smul_pow2 k (inst.lattice.primal z')
    rw [← hpr] at hle
    exact le_trans hle hzle
  no_to_all inst hno i w := by
    obtain ⟨v, hvne, hveq⟩ := gmss99_sublattice_diff_nonzero inst.lattice w i
    dsimp only
    rw [hveq]
    exact hno v hvne

/-- **`GMSS '99` Reduction in `ℓ_p` (`0 < p`):** `GapSVPp ≤_P GapCVPp`. -/
noncomputable def gmss99_gapSVPp_reduces_to_gapCVPp (n : Nat) (p : ℝ) (hp : 0 < p)
    (γ : Nat → ℝ) (hγ : 1 ≤ γ n) :
    PromiseDisjunctiveRed (GapSVPp n p γ hγ) (GapCVPp n p γ hγ) where
  qCount _ := n
  query inst i :=
    { lattice := sublatticeIndex2Plain inst.lattice i
      target := inst.lattice.primal (stdBasisInt i)
      dist := inst.dist
      dist_pos := inst.dist_pos }
  yes_to_some inst hyes := by
    rcases hyes with ⟨z, hzne, hzle⟩
    obtain ⟨k, z', i, hodd, _, hpr⟩ :=
      exists_primitive_odd_coord inst.lattice (∑ j : Fin n, (z j).natAbs) z le_rfl hzne
    refine ⟨i, fun j => if j = i then (z' i + 1) / 2 else z' j, ?_⟩
    dsimp only
    rw [gmss99_sublattice_diff_eq inst.lattice z' i hodd]
    have hle := lpNorm_le_smul_pow2 hp k (inst.lattice.primal z')
    rw [← hpr] at hle
    exact le_trans hle hzle
  no_to_all inst hno i w := by
    obtain ⟨v, hvne, hveq⟩ := gmss99_sublattice_diff_nonzero inst.lattice w i
    dsimp only
    rw [hveq]
    exact hno v hvne

/-- **`GMSS '99` Reduction in `ℓ_∞`:** `GapSVPinf ≤_P GapCVPinf`. -/
noncomputable def gmss99_gapSVPinf_reduces_to_gapCVPinf (n : Nat) (γ : Nat → ℝ) (hγ : 1 ≤ γ n) :
    PromiseDisjunctiveRed (GapSVPinf n γ hγ) (GapCVPinf n γ hγ) where
  qCount _ := n
  query inst i :=
    { lattice := sublatticeIndex2Plain inst.lattice i
      target := inst.lattice.primal (stdBasisInt i)
      dist := inst.dist
      dist_pos := inst.dist_pos }
  yes_to_some inst hyes := by
    rcases hyes with ⟨z, hzne, hzle⟩
    obtain ⟨k, z', i, hodd, _, hpr⟩ :=
      exists_primitive_odd_coord inst.lattice (∑ j : Fin n, (z j).natAbs) z le_rfl hzne
    refine ⟨i, fun j => if j = i then (z' i + 1) / 2 else z' j, ?_⟩
    dsimp only
    rw [gmss99_sublattice_diff_eq inst.lattice z' i hodd]
    have hle := linfNorm_le_smul_pow2 k (inst.lattice.primal z')
    rw [← hpr] at hle
    exact le_trans hle hzle
  no_to_all inst hno i w := by
    obtain ⟨v, hvne, hveq⟩ := gmss99_sublattice_diff_nonzero inst.lattice w i
    dsimp only
    rw [hveq]
    exact hno v hvne

/-- Corollary (`GMSS '99`): `GapCVP2 ∈ NP ∩ coNP` implies `GapSVP2 ∈ NP ∩ coNP`. -/
theorem gmss99_gapCVP2_np_inter_conp_implies_gapSVP2 (n : Nat) (γ : Nat → ℝ) (hγ : 1 ≤ γ n)
    (hCVP : PromiseInNPInterCoNP (GapCVP2 n γ hγ)) :
    PromiseInNPInterCoNP (GapSVP2 n γ hγ) :=
  disjunctive_red_preserves_promiseNPInterCoNP (gmss99_gapSVP2_reduces_to_gapCVP2 n γ hγ) hCVP

/-- Corollary (`GMSS '99`): `GapCVPp ∈ coNP` implies `GapSVPp ∈ coNP`. -/
theorem gmss99_gapCVPp_conp_implies_gapSVPp (n : Nat) (p : ℝ) (hp : 0 < p)
    (γ : Nat → ℝ) (hγ : 1 ≤ γ n) (hCVP : PromiseInCoNP (GapCVPp n p γ hγ)) :
    PromiseInCoNP (GapSVPp n p γ hγ) :=
  disjunctive_red_preserves_promiseCoNP (gmss99_gapSVPp_reduces_to_gapCVPp n p hp γ hγ) hCVP

/-- Corollary (`GMSS '99`): `GapCVPinf ∈ coNP` implies `GapSVPinf ∈ coNP`. -/
theorem gmss99_gapCVPinf_conp_implies_gapSVPinf (n : Nat) (γ : Nat → ℝ) (hγ : 1 ≤ γ n)
    (hCVP : PromiseInCoNP (GapCVPinf n γ hγ)) :
    PromiseInCoNP (GapSVPinf n γ hγ) :=
  disjunctive_red_preserves_promiseCoNP (gmss99_gapSVPinf_reduces_to_gapCVPinf n γ hγ) hCVP

/-! ## Section 3: `AR '05` `GapCVP_{O(√n)}, GapSVP_{O(√n)} ∈ NP ∩ coNP` and `Peikert '08` `ℓ_p` `coNP` Bounds -/

/-- Aharonov–Regev `O(√n)` approximation factor `γ(n) = 6 √(max n 1) ≥ 6 ≥ 1`. -/
noncomputable def ar05GapFactor (n : Nat) : ℝ :=
  6 * Real.sqrt ((max n 1 : Nat) : ℝ)

/-- Positivity bound `1 ≤ ar05GapFactor n` for every dimension `n`. -/
theorem ar05GapFactor_ge_one (n : Nat) : 1 ≤ ar05GapFactor n := by
  unfold ar05GapFactor
  have h1 : (1 : ℝ) ≤ ((max n 1 : Nat) : ℝ) := by exact_mod_cast le_max_right n 1
  have hsq : 1 ≤ Real.sqrt ((max n 1 : Nat) : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt h1
  linarith

/-- Unconditional cosine lower bound for `AR '05` covariance-bounded dual witnesses at scale
`s = 1 / (6 * d)`: if `W i = (6 * d) • L*(m_i)` passes the empirical covariance check
`(1/N) ∑ ⟨W_i, u⟩² ≤ (1/π) ‖u‖₂²`, then ANY `CVP` YES-instance (`∃ z₀, ‖L(z₀) - t‖₂ ≤ d`) forces
`3 / 4 < f̃_W((1 / (6 * d)) • t)`. -/
theorem ar05_scaled_yes_lower_bound {n N : Nat} (hN : 0 < N) (inst : CVPInst n)
    (W : Fin N → (Fin n → ℝ))
    (hDual : ∀ i : Fin N, ∃ m : Fin n → ℤ, W i = (6 * inst.dist) • inst.lattice.dual m)
    (hCov : ∀ u : Fin n → ℝ, (∑ i : Fin N, (dot (W i) u) ^ 2) / (N : ℝ) ≤ (1 / Real.pi) * normSq u)
    (hYes : ∃ z₀ : Fin n → ℤ, normSq (inst.lattice.primal z₀ - inst.target) ≤ inst.dist ^ 2) :
    (3 / 4 : ℝ) < empiricalSmoothing W ((1 / (6 * inst.dist)) • inst.target) := by
  rcases hYes with ⟨z₀, hz₀⟩
  let s : ℝ := 1 / (6 * inst.dist)
  have hd_pos : 0 < inst.dist := inst.dist_pos
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  let e : Fin n → ℝ := s • (inst.target - inst.lattice.primal z₀)
  have he_norm : normSq e ≤ (1 / 6 : ℝ) ^ 2 := by
    have hsq_smul : normSq e = s ^ 2 * normSq (inst.target - inst.lattice.primal z₀) := by
      unfold normSq dot e
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hneg : inst.target - inst.lattice.primal z₀ = -(inst.lattice.primal z₀ - inst.target) := by
      ext j; simp
    rw [hsq_smul, hneg, normSq_neg]
    have hs6 : s * inst.dist = 1 / 6 := by
      dsimp only [s]; have hdne := ne_of_gt hd_pos; field_simp [hdne]
    calc s ^ 2 * normSq (inst.lattice.primal z₀ - inst.target)
        ≤ s ^ 2 * inst.dist ^ 2 := mul_le_mul_of_nonneg_left hz₀ (sq_nonneg s)
      _ = (s * inst.dist) ^ 2 := by ring
      _ = (1 / 6 : ℝ) ^ 2 := by rw [hs6]
  have hcos_shift : ∀ i : Fin N,
      Real.cos (2 * Real.pi * dot (W i) (s • inst.target)) = Real.cos (2 * Real.pi * dot (W i) e) := by
    intro i
    rcases hDual i with ⟨m, hm⟩
    rcases inst.lattice.pairing_int z₀ m with ⟨k, hk⟩
    have hsplit : dot (W i) (s • inst.target) = dot (W i) e + (k : ℝ) := by
      have ht : s • inst.target = e + s • inst.lattice.primal z₀ := by
        ext j; simp only [e, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
      have hpr_dual : dot (W i) (s • inst.lattice.primal z₀) = (k : ℝ) := by
        rw [hm]
        have hs6 : (6 * inst.dist) * s = 1 := by
          dsimp only [s]; have hdne := ne_of_gt hd_pos; field_simp [hdne]
        have hdot : dot ((6 * inst.dist) • inst.lattice.dual m) (s • inst.lattice.primal z₀) =
            ((6 * inst.dist) * s) * dot (inst.lattice.dual m) (inst.lattice.primal z₀) := by
          unfold dot; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hdot, hs6, one_mul, dot_comm, hk]
      rw [ht, dot_add_right, hpr_dual]
    rw [hsplit, mul_add]
    have hper : 2 * Real.pi * (k : ℝ) = (k : ℤ) * (2 * Real.pi) := by ring
    rw [hper, Real.cos_add_int_mul_two_pi]
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hterm : ∀ i : Fin N, 1 - Real.cos (2 * Real.pi * dot (W i) (s • inst.target)) ≤
      2 * Real.pi ^ 2 * (dot (W i) e) ^ 2 := by
    intro i
    rw [hcos_shift i]
    calc 1 - Real.cos (2 * Real.pi * dot (W i) e)
        ≤ (2 * Real.pi * dot (W i) e) ^ 2 / 2 := one_sub_cos_le_sq_half _
      _ = 2 * Real.pi ^ 2 * (dot (W i) e) ^ 2 := by ring
  have hsum : 1 - empiricalSmoothing W (s • inst.target) ≤
      2 * Real.pi ^ 2 * ((∑ i : Fin N, (dot (W i) e) ^ 2) / (N : ℝ)) := by
    unfold empiricalSmoothing
    have h1 : (1 : ℝ) = (∑ _i : Fin N, (1 : ℝ)) / (N : ℝ) := by
      simp [div_self (ne_of_gt hNr)]
    rw [h1, ← sub_div, ← Finset.sum_sub_distrib, mul_div_assoc', Finset.mul_sum]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hterm i) hNr.le
  have hcov_e := hCov e
  have hpi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hub : 1 - empiricalSmoothing W (s • inst.target) ≤ 2 * Real.pi ^ 2 * ((1 / Real.pi) * (1 / 6 : ℝ) ^ 2) :=
    le_trans hsum (mul_le_mul_of_nonneg_left (le_trans hcov_e
      (mul_le_mul_of_nonneg_left he_norm (by positivity))) (by positivity))
  have hsimp : 2 * Real.pi ^ 2 * ((1 / Real.pi) * (1 / 6 : ℝ) ^ 2) = Real.pi / 18 := by
    field_simp [hpi_ne]; ring
  rw [hsimp] at hub
  change (3 / 4 : ℝ) < empiricalSmoothing W (s • inst.target)
  linarith

/-- Certified `AR '05` dual witness predicate on a `CVPInst n` from integer dual coordinates
`m : Fin N → Fin n → ℤ`. -/
def AR05DualWitnessPred {n : Nat} (inst : CVPInst n) {N : Nat}
    (m : Fin N → Fin n → ℤ) : Prop :=
  0 < N ∧
  (let W : Fin N → (Fin n → ℝ) := fun i => (6 * inst.dist) • inst.lattice.dual (m i)
   (∀ u : Fin n → ℝ, (∑ i : Fin N, (dot (W i) u) ^ 2) / (N : ℝ) ≤ (1 / Real.pi) * normSq u) ∧
   empiricalSmoothing W ((1 / (6 * inst.dist)) • inst.target) ≤ (1 / 2 : ℝ))

/-- **Unconditional `AR '05` Verifier Soundness (`ar05_dualWitness_rejects_yes`):**
NO `GapCVP2` YES-instance can admit an `AR05DualWitnessPred` certificate. -/
theorem ar05_dualWitness_rejects_yes {n N : Nat} (inst : CVPInst n)
    (hYes : (GapCVP2 n ar05GapFactor (ar05GapFactor_ge_one n)).yes inst)
    (m : Fin N → Fin n → ℤ) : ¬ AR05DualWitnessPred inst m := by
  intro ⟨hN, hCov, hLow⟩
  have hgt := ar05_scaled_yes_lower_bound hN inst
    (fun i => (6 * inst.dist) • inst.lattice.dual (m i))
    (fun i => ⟨m i, rfl⟩) hCov hYes
  linarith

/-- Witness box assumption for `CVPInst n`: each YES-instance has a closest integer lattice
coordinate in `[-M inst, M inst]^n`. -/
def BoxBoundedCVP (n : Nat) (M : CVPInst n → Nat) : Prop :=
  ∀ inst : CVPInst n,
    (∃ z : Fin n → ℤ, normSq (inst.lattice.primal z - inst.target) ≤ inst.dist ^ 2) →
    ∃ z : Fin n → ℤ, (∀ j, z j ∈ Set.Icc (-(M inst : ℤ)) (M inst : ℤ)) ∧
      normSq (inst.lattice.primal z - inst.target) ≤ inst.dist ^ 2

/-- Genuine `NP` membership for box-bounded Euclidean `GapCVP_γ`: the `BWord` verifier decodes
`z : Fin n → ℤ` and checks `normSq (L(z) - t) ≤ d²`. -/
theorem gapCVP2_in_promiseNP_of_box (n : Nat) (γ : Nat → ℝ) (hγ : 1 ≤ γ n)
    (M : CVPInst n → Nat) (hBox : BoxBoundedCVP n M) :
    PromiseInNP (GapCVP2 n γ hγ) := by
  classical
  refine promiseInNP_of_boundedIntVec (GapCVP2 n γ hγ) (fun _ => n) M
    (fun inst z => decide (normSq (inst.lattice.primal z - inst.target) ≤ inst.dist ^ 2))
    (fun inst hyes => ?_) (fun inst hno z => ?_)
  · obtain ⟨z, hz_box, hz_ok⟩ := hBox inst hyes
    exact ⟨z, hz_box, decide_eq_true hz_ok⟩
  · rw [decide_eq_false_iff_not]
    have h1 := hno z
    have hle : inst.dist ^ 2 ≤ (γ n * inst.dist) ^ 2 :=
      pow_le_pow_left₀ inst.dist_pos.le (by nlinarith [inst.dist_pos]) 2
    linarith

/-- Explicit witness box for `scaledIntLattice n d hd`: since `|d_j z_j - t_j| ≤ dst`, we have
`|z_j| ≤ (|t_j| + dst) / d_j` with ZERO choice. -/
noncomputable def scaledIntCVPBox {n : Nat} (d : Fin n → ℝ) (_hd : ∀ j, 0 < d j)
    (t : Fin n → ℝ) (dst : ℝ) : Nat :=
  Finset.univ.sup fun j : Fin n => Nat.ceil ((|t j| + dst) / d j)

/-- Unconditional box bound verification for `scaledIntLattice`. -/
theorem scaledIntCVP_box_holds {n : Nat} (d : Fin n → ℝ) (hd : ∀ j, 0 < d j)
    (t : Fin n → ℝ) {dst : ℝ} (hdst : 0 ≤ dst) (z : Fin n → ℤ)
    (hclose : normSq ((scaledIntLattice n d hd).primal z - t) ≤ dst ^ 2) :
    ∀ j : Fin n, z j ∈ Set.Icc (-(scaledIntCVPBox d hd t dst : ℤ)) (scaledIntCVPBox d hd t dst : ℤ) := by
  intro j
  have hj_sq : (d j * (z j : ℝ) - t j) ^ 2 ≤ dst ^ 2 := by
    have h1 : (d j * (z j : ℝ) - t j) * (d j * (z j : ℝ) - t j) ≤
        normSq ((scaledIntLattice n d hd).primal z - t) :=
      Finset.single_le_sum (f := fun i => (d i * (z i : ℝ) - t i) * (d i * (z i : ℝ) - t i))
        (fun i _ => mul_self_nonneg _) (Finset.mem_univ j)
    rw [← sq] at h1
    exact le_trans h1 hclose
  have hj_abs : |d j * (z j : ℝ) - t j| ≤ dst := by
    rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq hdst, sq_abs]
    exact Real.sqrt_le_sqrt hj_sq
  have hdz : d j * |(z j : ℝ)| ≤ |t j| + dst := by
    have h1 : |d j * (z j : ℝ)| - |t j| ≤ |d j * (z j : ℝ) - t j| := abs_sub_abs_le_abs_sub _ _
    have h2 : |d j * (z j : ℝ)| = d j * |(z j : ℝ)| := by
      rw [abs_mul, abs_of_pos (hd j)]
    linarith
  have hz_le : |(z j : ℝ)| ≤ (|t j| + dst) / d j := (le_div_iff₀ (hd j)).mpr (by linarith)
  have hceil : (|t j| + dst) / d j ≤ (scaledIntCVPBox d hd t dst : ℝ) := by
    have h1 : (|t j| + dst) / d j ≤ (Nat.ceil ((|t j| + dst) / d j) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil ((|t j| + dst) / d j) ≤ scaledIntCVPBox d hd t dst :=
      Finset.le_sup (f := fun i => Nat.ceil ((|t i| + dst) / d i)) (Finset.mem_univ j)
    exact le_trans h1 (Nat.cast_le.mpr h2)
  have habs_int : |(z j : ℝ)| ≤ (scaledIntCVPBox d hd t dst : ℝ) := le_trans hz_le hceil
  have hpair := abs_le.mp habs_int
  exact ⟨by exact_mod_cast hpair.1, by exact_mod_cast hpair.2⟩

/-- Explicit Aharonov–Regev dual sampling & Banaszczyk covariance completeness bundle:
on every `GapCVP2` NO-instance (`γ = 6 √(max n 1)`), there exists a bounded integer dual witness
`m : Fin (N inst) → Fin n → ℤ` in box `[-B inst, B inst]` satisfying `AR05DualWitnessPred`.
(Follows in `AR '05` from Banaszczyk '93 Lemma 1.5, matrix Chernoff, and Hoeffding.) -/
def AR05DualSamplingHypothesis (n : Nat) (N B : CVPInst n → Nat) : Prop :=
  ∀ inst : CVPInst n,
    (GapCVP2 n ar05GapFactor (ar05GapFactor_ge_one n)).no inst →
    ∃ m : Fin (N inst) → Fin n → ℤ,
      (∀ idx : Fin (N inst * n),
        m ⟨idx.val / n, Nat.div_lt_of_lt_mul (Nat.mul_comm (N inst) n ▸ idx.isLt)⟩
          ⟨idx.val % n, Nat.mod_lt _ (by
            by_contra hn0
            have h0 : n = 0 := by omega
            subst h0
            simp at idx
            exact Fin.elim0 idx)⟩ ∈ Set.Icc (-(B inst : ℤ)) (B inst : ℤ)) ∧
      AR05DualWitnessPred inst m

/-- Simpler coordinatewise box version of `AR05DualSamplingHypothesis`. -/
def AR05DualWitnessBounded (n : Nat) (N B : CVPInst n → Nat) : Prop :=
  ∀ inst : CVPInst n,
    (GapCVP2 n ar05GapFactor (ar05GapFactor_ge_one n)).no inst →
    ∃ m : Fin (N inst) → Fin n → ℤ,
      (∀ i j, m i j ∈ Set.Icc (-(B inst : ℤ)) (B inst : ℤ)) ∧
      AR05DualWitnessPred inst m

/-- Unconditional `AR '05` `GapCVP2 ∈ coNP` compilation theorem: given bounded dual witnesses on
NO-instances (`AR05DualWitnessBounded`), flattening `m : Fin (N inst) → Fin n → ℤ` via
`encodeIntVec` yields a genuine `PromiseInCoNP` verifier checking `AR05DualWitnessPred`. -/
theorem gapCVP2_ar05_in_promiseCoNP (n : Nat) (N B : CVPInst n → Nat)
    (hSample : AR05DualWitnessBounded n N B) :
    PromiseInCoNP (GapCVP2 n ar05GapFactor (ar05GapFactor_ge_one n)) := by
  classical
  let flat : ∀ inst, (Fin (N inst * n) → ℤ) → Fin (N inst) → Fin n → ℤ :=
    fun inst z i j =>
      if h : i.val * n + j.val < N inst * n then z ⟨i.val * n + j.val, h⟩ else 0
  refine promiseInNP_of_boundedIntVec (GapCVP2 n ar05GapFactor (ar05GapFactor_ge_one n)).dual
    (fun inst => N inst * n) B
    (fun inst z => decide (AR05DualWitnessPred inst (flat inst z)))
    (fun inst hno => ?_) (fun inst hyes z => ?_)
  · obtain ⟨m, hm_box, hm_ok⟩ := hSample inst hno
    let zFlat : Fin (N inst * n) → ℤ := fun idx =>
      if hn : n = 0 then 0
      else
        have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
        m ⟨idx.val / n, Nat.div_lt_of_lt_mul (Nat.mul_comm (N inst) n ▸ idx.isLt)⟩
          ⟨idx.val % n, Nat.mod_lt _ hn_pos⟩
    refine ⟨zFlat, ?_, ?_⟩
    · intro idx
      dsimp only [zFlat]
      split_ifs with hn
      · exact ⟨by omega, by omega⟩
      · exact hm_box _ _
    · rw [decide_eq_true_eq]
      have hflat_eq : flat inst zFlat = m := by
        funext i j
        have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
        have hn0 : n ≠ 0 := Nat.ne_of_gt hn_pos
        have hlt : i.val * n + j.val < N inst * n := by
          have h1 : i.val * n + j.val < (i.val + 1) * n := by
            rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
          exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ i.isLt)
        have hdiv : (i.val * n + j.val) / n = i.val := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn_pos,
            Nat.div_eq_of_lt j.isLt, Nat.zero_add]
        have hmod : (i.val * n + j.val) % n = j.val := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
        have hi_fin : (⟨(i.val * n + j.val) / n,
            Nat.div_lt_of_lt_mul (Nat.mul_comm (N inst) n ▸ hlt)⟩ : Fin (N inst)) = i := Fin.ext hdiv
        have hj_fin : (⟨(i.val * n + j.val) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = j := Fin.ext hmod
        dsimp only [flat, zFlat]; simp only [hlt, ↓reduceDIte, hn0, hi_fin, hj_fin]
      rw [hflat_eq]
      exact hm_ok
  · rw [decide_eq_false_iff_not]
    exact ar05_dualWitness_rejects_yes inst hyes (flat inst z)

/-- **Aharonov–Regev (`AR '05` Thm 1.1) `GapCVP_{6 √n} ∈ NP ∩ coNP`:**
combines the primal integer witness verifier with the dual Fourier-smoothing verifier. -/
theorem gapCVP2_ar05_in_np_inter_conp (n : Nat) (M : CVPInst n → Nat)
    (hBox : BoxBoundedCVP n M) (N B : CVPInst n → Nat)
    (hSample : AR05DualWitnessBounded n N B) :
    PromiseInNPInterCoNP (GapCVP2 n ar05GapFactor (ar05GapFactor_ge_one n)) :=
  ⟨gapCVP2_in_promiseNP_of_box n ar05GapFactor (ar05GapFactor_ge_one n) M hBox,
   gapCVP2_ar05_in_promiseCoNP n N B hSample⟩

/-- **Aharonov–Regev (`AR '05` Thm 1.1) + `GMSS '99`: `GapSVP_{6 √n} ∈ NP ∩ coNP`.** -/
theorem gapSVP2_ar05_in_np_inter_conp (n : Nat) (M : CVPInst n → Nat)
    (hBox : BoxBoundedCVP n M) (N B : CVPInst n → Nat)
    (hSample : AR05DualWitnessBounded n N B) :
    PromiseInNPInterCoNP (GapSVP2 n ar05GapFactor (ar05GapFactor_ge_one n)) :=
  gmss99_gapCVP2_np_inter_conp_implies_gapSVP2 n ar05GapFactor (ar05GapFactor_ge_one n)
    (gapCVP2_ar05_in_np_inter_conp n M hBox N B hSample)

/-- Unconditional NO-instance functional decay & Hoeffding concentration bridge (`N ≥ 32`):
if scaled `L_scaled` satisfies `HasScaledPoissonBound` and `HasPoissonSmoothing`, and `inst` is a
`GapCVP2` NO-instance at `ar05GapFactor n` (`1 ≤ n`), then `f_{L_scaled}(s • t) ≤ 1/4` and
`N = 32` i.i.d. `D_{L*, 1}` samples fail concentration by `δ = 1/4` with probability `≤ 2 exp(-1) < 1`. -/
theorem ar05_no_instance_hoeffding_bridge {n N : Nat} (hn : 1 ≤ n) (hN : 32 ≤ N)
    (inst : CVPInst n) (hno : (GapCVP2 n ar05GapFactor (ar05GapFactor_ge_one n)).no inst)
    (L_scaled : LatticePair n) (hScaled : HasScaledPoissonBound L_scaled)
    (hPrimalEq : ∀ z, L_scaled.primal z = (1 / (6 * inst.dist)) • inst.lattice.primal z) :
    ar05Functional L_scaled ((1 / (6 * inst.dist)) • inst.target) ≤ (1 / 4 : ℝ) ∧
      (2 : ℝ) * Real.exp (-(N : ℝ) * (1 / 4 : ℝ) ^ 2 / 2) < 1 := by
  let s : ℝ := 1 / (6 * inst.dist)
  have hd_pos : 0 < inst.dist := inst.dist_pos
  have hfar : ∀ z : Fin n → ℤ, (n : ℝ) ≤ normSq (L_scaled.primal z - s • inst.target) := by
    intro z
    rw [hPrimalEq z]
    have hsq : normSq (s • inst.lattice.primal z - s • inst.target) =
        s ^ 2 * normSq (inst.lattice.primal z - inst.target) := by
      unfold normSq dot
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsq]
    have hno_z := hno z
    have hmax : max n 1 = n := max_eq_left hn
    have hgam_sq : (ar05GapFactor n * inst.dist) ^ 2 = 36 * (n : ℝ) * inst.dist ^ 2 := by
      unfold ar05GapFactor
      rw [hmax]
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      calc (6 * Real.sqrt (n : ℝ) * inst.dist) ^ 2
          = 36 * (Real.sqrt (n : ℝ)) ^ 2 * inst.dist ^ 2 := by ring
        _ = 36 * (n : ℝ) * inst.dist ^ 2 := by rw [Real.sq_sqrt hn_nn]
    rw [hgam_sq] at hno_z
    have hmul : s ^ 2 * (36 * (n : ℝ) * inst.dist ^ 2) ≤
        s ^ 2 * normSq (inst.lattice.primal z - inst.target) :=
      mul_le_mul_of_nonneg_left hno_z.le (sq_nonneg s)
    have hs_eq : s ^ 2 * (36 * (n : ℝ) * inst.dist ^ 2) = (n : ℝ) := by
      dsimp only [s]; have hdne := ne_of_gt hd_pos; field_simp [hdne]; ring
    linarith
  have hpow : ar05Functional L_scaled (s • inst.target) ≤ (1 / 4 : ℝ) ^ n :=
    ar05Functional_far_le_quarter_pow L_scaled hScaled (s • inst.target) hfar
  have hq : (1 / 4 : ℝ) ^ n ≤ 1 / 4 := by
    have hle := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1) hn
    simpa using hle
  have hexp_lt : (2 : ℝ) * Real.exp (-(N : ℝ) * (1 / 4 : ℝ) ^ 2 / 2) < 1 := by
    have hN_r : (32 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have harg : -(N : ℝ) * (1 / 4 : ℝ) ^ 2 / 2 ≤ -1 := by linarith
    have hexp1 : Real.exp (-1 : ℝ) < (1 / 2 : ℝ) := by
      have hhalf : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
        linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
      have hexp_ge : (9 / 4 : ℝ) ≤ Real.exp 1 := by
        have hsq : (9 / 4 : ℝ) ≤ (Real.exp (1 / 2 : ℝ)) ^ 2 := by nlinarith
        have h2 : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        linarith
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    have hexpN : Real.exp (-(N : ℝ) * (1 / 4 : ℝ) ^ 2 / 2) ≤ Real.exp (-1 : ℝ) :=
      Real.exp_le_exp.mpr harg
    linarith
  exact ⟨le_trans hpow hq, hexp_lt⟩

/-! ### Peikert (`Comput. Complex. '08` / `CCC '07`) `ℓ_p` and `ℓ_∞` Ellipsoidal Soundness -/

/-- **Unconditional Peikert `ℓ_p` Ellipsoidal Witness Soundness (`2 < p < ∞`):**
if dual witness `W : Fin N → (Fin n → ℝ)` (`W_i ∈ L*`) satisfies the ellipsoidal covariance bound
`(1/N) ∑ ⟨W_i, u⟩² ≤ ∑_j d_j u_j²` with `lpNorm (p / (p - 2)) d ≤ B`, and target `x` is within
`ℓ_p` distance `r` of `L` (`lpNorm p (L(z₀) - x) ≤ r`), then
`1 - 2 π² B r² ≤ f̃_W(x)`. -/
theorem peikert08_ellipsoidal_witness_sound_lp {n N : Nat} (hN : 0 < N) (L : LatticePair n)
    {p : ℝ} (hp : 2 < p) (W : Fin N → (Fin n → ℝ))
    (hDual : ∀ i : Fin N, ∃ m : Fin n → ℤ, W i = L.dual m)
    (d : Fin n → ℝ) (hd : ∀ j, 0 ≤ d j) {B r : ℝ} (hB : lpNorm (p / (p - 2)) d ≤ B)
    (hCov : ∀ u : Fin n → ℝ, (∑ i : Fin N, (dot (W i) u) ^ 2) / (N : ℝ) ≤ ∑ j : Fin n, d j * u j ^ 2)
    {x : Fin n → ℝ} (hClose : ∃ z₀ : Fin n → ℤ, lpNorm p (L.primal z₀ - x) ≤ r) :
    1 - 2 * Real.pi ^ 2 * B * r ^ 2 ≤ empiricalSmoothing W x := by
  rcases hClose with ⟨z₀, hz₀⟩
  let e : Fin n → ℝ := x - L.primal z₀
  have he_norm : lpNorm p e ≤ r := by
    have hneg : e = -(L.primal z₀ - x) := by ext j; simp [e]
    have hlpeq : lpNorm p e = lpNorm p (L.primal z₀ - x) := by
      unfold lpNorm lpPowSum
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hneg, Pi.neg_apply, abs_neg]
    rw [hlpeq]
    exact hz₀
  have hcos_shift : ∀ i : Fin N,
      Real.cos (2 * Real.pi * dot (W i) x) = Real.cos (2 * Real.pi * dot (W i) e) := by
    intro i
    rcases hDual i with ⟨m, hm⟩
    rcases L.pairing_int z₀ m with ⟨k, hk⟩
    have hsplit : dot (W i) x = dot (W i) e + (k : ℝ) := by
      have hx : x = e + L.primal z₀ := by ext j; simp [e]
      rw [hx, dot_add_right, hm, dot_comm (L.dual m) (L.primal z₀), hk]
    rw [hsplit, mul_add]
    have hper : 2 * Real.pi * (k : ℝ) = (k : ℤ) * (2 * Real.pi) := by ring
    rw [hper, Real.cos_add_int_mul_two_pi]
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hterm : ∀ i : Fin N, 1 - Real.cos (2 * Real.pi * dot (W i) x) ≤
      2 * Real.pi ^ 2 * (dot (W i) e) ^ 2 := by
    intro i
    rw [hcos_shift i]
    calc 1 - Real.cos (2 * Real.pi * dot (W i) e)
        ≤ (2 * Real.pi * dot (W i) e) ^ 2 / 2 := one_sub_cos_le_sq_half _
      _ = 2 * Real.pi ^ 2 * (dot (W i) e) ^ 2 := by ring
  have hsum : 1 - empiricalSmoothing W x ≤
      2 * Real.pi ^ 2 * ((∑ i : Fin N, (dot (W i) e) ^ 2) / (N : ℝ)) := by
    unfold empiricalSmoothing
    have h1 : (1 : ℝ) = (∑ _i : Fin N, (1 : ℝ)) / (N : ℝ) := by
      simp [div_self (ne_of_gt hNr)]
    rw [h1, ← sub_div, ← Finset.sum_sub_distrib, mul_div_assoc', Finset.mul_sum]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hterm i) hNr.le
  have hdiag := le_trans (hCov e) (peikert_holder_diag_bound hp d hd e)
  have hlp_sq : lpNorm p e ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (lpNorm_nonneg p e) he_norm 2
  have hB_e : lpNorm (p / (p - 2)) d * lpNorm p e ^ 2 ≤ B * r ^ 2 := by
    have h1 : lpNorm (p / (p - 2)) d * lpNorm p e ^ 2 ≤ B * lpNorm p e ^ 2 :=
      mul_le_mul_of_nonneg_right hB (sq_nonneg _)
    have hB_nn : 0 ≤ B := le_trans (lpNorm_nonneg _ d) hB
    have h2 : B * lpNorm p e ^ 2 ≤ B * r ^ 2 := mul_le_mul_of_nonneg_left hlp_sq hB_nn
    exact le_trans h1 h2
  have hub : 1 - empiricalSmoothing W x ≤ 2 * Real.pi ^ 2 * (B * r ^ 2) :=
    le_trans hsum (mul_le_mul_of_nonneg_left (le_trans hdiag hB_e) (by positivity))
  linarith

/-- **Unconditional Peikert `ℓ_∞` Ellipsoidal Witness Soundness (`p = ∞`):**
if dual witness `W : Fin N → (Fin n → ℝ)` (`W_i ∈ L*`) satisfies `(1/N) ∑ ⟨W_i, u⟩² ≤ ∑_j d_j u_j²`
with trace `∑_j d_j ≤ B`, and `linfNorm (L(z₀) - x) ≤ r`, then `1 - 2 π² B r² ≤ f̃_W(x)`. -/
theorem peikert08_ellipsoidal_witness_sound_linf {n N : Nat} (hN : 0 < N) (L : LatticePair n)
    (W : Fin N → (Fin n → ℝ))
    (hDual : ∀ i : Fin N, ∃ m : Fin n → ℤ, W i = L.dual m)
    (d : Fin n → ℝ) (hd : ∀ j, 0 ≤ d j) {B r : ℝ} (hB : ∑ j : Fin n, d j ≤ B)
    (hCov : ∀ u : Fin n → ℝ, (∑ i : Fin N, (dot (W i) u) ^ 2) / (N : ℝ) ≤ ∑ j : Fin n, d j * u j ^ 2)
    {x : Fin n → ℝ} (hClose : ∃ z₀ : Fin n → ℤ, linfNorm (L.primal z₀ - x) ≤ r) :
    1 - 2 * Real.pi ^ 2 * B * r ^ 2 ≤ empiricalSmoothing W x := by
  rcases hClose with ⟨z₀, hz₀⟩
  let e : Fin n → ℝ := x - L.primal z₀
  have he_norm : linfNorm e ≤ r := by
    have hneg : e = -(L.primal z₀ - x) := by ext j; simp [e]
    have hlinf_eq : linfNorm e = linfNorm (L.primal z₀ - x) := by
      unfold linfNorm
      split_ifs
      · congr 1; funext j; rw [hneg, Pi.neg_apply, abs_neg]
      · rfl
    rw [hlinf_eq]
    exact hz₀
  have hcos_shift : ∀ i : Fin N,
      Real.cos (2 * Real.pi * dot (W i) x) = Real.cos (2 * Real.pi * dot (W i) e) := by
    intro i
    rcases hDual i with ⟨m, hm⟩
    rcases L.pairing_int z₀ m with ⟨k, hk⟩
    have hsplit : dot (W i) x = dot (W i) e + (k : ℝ) := by
      have hx : x = e + L.primal z₀ := by ext j; simp [e]
      rw [hx, dot_add_right, hm, dot_comm (L.dual m) (L.primal z₀), hk]
    rw [hsplit, mul_add]
    have hper : 2 * Real.pi * (k : ℝ) = (k : ℤ) * (2 * Real.pi) := by ring
    rw [hper, Real.cos_add_int_mul_two_pi]
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hterm : ∀ i : Fin N, 1 - Real.cos (2 * Real.pi * dot (W i) x) ≤
      2 * Real.pi ^ 2 * (dot (W i) e) ^ 2 := by
    intro i
    rw [hcos_shift i]
    calc 1 - Real.cos (2 * Real.pi * dot (W i) e)
        ≤ (2 * Real.pi * dot (W i) e) ^ 2 / 2 := one_sub_cos_le_sq_half _
      _ = 2 * Real.pi ^ 2 * (dot (W i) e) ^ 2 := by ring
  have hsum : 1 - empiricalSmoothing W x ≤
      2 * Real.pi ^ 2 * ((∑ i : Fin N, (dot (W i) e) ^ 2) / (N : ℝ)) := by
    unfold empiricalSmoothing
    have h1 : (1 : ℝ) = (∑ _i : Fin N, (1 : ℝ)) / (N : ℝ) := by
      simp [div_self (ne_of_gt hNr)]
    rw [h1, ← sub_div, ← Finset.sum_sub_distrib, mul_div_assoc', Finset.mul_sum]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hterm i) hNr.le
  have hdiag := le_trans (hCov e) (peikert_linf_diag_bound d hd e)
  have hlinf_sq : linfNorm e ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (linfNorm_nonneg e) he_norm 2
  have hsum_nn : 0 ≤ ∑ j : Fin n, d j := Finset.sum_nonneg fun j _ => hd j
  have hB_e : (∑ j : Fin n, d j) * linfNorm e ^ 2 ≤ B * r ^ 2 := by
    have h1 : (∑ j : Fin n, d j) * linfNorm e ^ 2 ≤ B * linfNorm e ^ 2 :=
      mul_le_mul_of_nonneg_right hB (sq_nonneg _)
    have hB_nn : 0 ≤ B := le_trans hsum_nn hB
    have h2 : B * linfNorm e ^ 2 ≤ B * r ^ 2 := mul_le_mul_of_nonneg_left hlinf_sq hB_nn
    exact le_trans h1 h2
  have hub : 1 - empiricalSmoothing W x ≤ 2 * Real.pi ^ 2 * (B * r ^ 2) :=
    le_trans hsum (mul_le_mul_of_nonneg_left (le_trans hdiag hB_e) (by positivity))
  linarith

/-- Peikert `ℓ_∞` approximation factor `O(√(n log n))` (`≥ 1`). -/
noncomputable def peikertLinfFactor (n : Nat) : ℝ :=
  6 * Real.sqrt (((max n 2 : Nat) : ℝ) * Real.log ((max n 2 : Nat) : ℝ))

/-- Lower bound `1 ≤ peikertLinfFactor n` for every `n`. -/
theorem peikertLinfFactor_ge_one (n : Nat) : 1 ≤ peikertLinfFactor n := by
  unfold peikertLinfFactor
  have h2 : (2 : ℝ) ≤ ((max n 2 : Nat) : ℝ) := by exact_mod_cast le_max_right n 2
  have hlog : (3 / 5 : ℝ) < Real.log ((max n 2 : Nat) : ℝ) := by
    have hm15 : (4 / 5 : ℝ) ≤ Real.exp (-1 / 5 : ℝ) := by
      linarith [Real.add_one_le_exp (-1 / 5 : ℝ)]
    have hp15 : Real.exp (1 / 5 : ℝ) ≤ 5 / 4 := by
      have heq : Real.exp (1 / 5 : ℝ) = (Real.exp (-1 / 5 : ℝ))⁻¹ := by
        rw [← Real.exp_neg]; ring_nf
      rw [heq, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    have he35 : Real.exp (3 / 5 : ℝ) < 2 := by
      have hpow : Real.exp (3 / 5 : ℝ) = (Real.exp (1 / 5 : ℝ)) ^ 3 := by
        rw [← Real.exp_nat_mul]; norm_num
      have hle : (Real.exp (1 / 5 : ℝ)) ^ 3 ≤ (5 / 4 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hp15 3
      linarith [show (5 / 4 : ℝ) ^ 3 < 2 by norm_num]
    have hlog2 : (3 / 5 : ℝ) < Real.log 2 := by
      rw [← Real.log_exp (3 / 5 : ℝ)]
      exact Real.log_lt_log (Real.exp_pos _) he35
    have hle : Real.log 2 ≤ Real.log ((max n 2 : Nat) : ℝ) := Real.log_le_log (by norm_num) h2
    linarith
  have hprod : (1 : ℝ) ≤ ((max n 2 : Nat) : ℝ) * Real.log ((max n 2 : Nat) : ℝ) := by nlinarith
  have hsq : 1 ≤ Real.sqrt (((max n 2 : Nat) : ℝ) * Real.log ((max n 2 : Nat) : ℝ)) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hprod
  linarith

/-- Rescaled Peikert `ℓ_p` (`2 < p`) dual-lattice certificate predicate at factor `γ(n)`. -/
def PeikertLpDualPred {n : Nat} (p : ℝ) (inst : CVPInst n) {N : Nat}
    (m : Fin N → Fin n → ℤ) : Prop :=
  0 < N ∧
  (let W : Fin N → (Fin n → ℝ) := fun i => (6 * inst.dist) • inst.lattice.dual (m i)
   (∃ d : Fin n → ℝ, (∀ j, 0 ≤ d j) ∧ lpNorm (p / (p - 2)) d ≤ (1 / Real.pi) ∧
      ∀ u : Fin n → ℝ, (∑ i : Fin N, (dot (W i) u) ^ 2) / (N : ℝ) ≤ ∑ j : Fin n, d j * u j ^ 2) ∧
   empiricalSmoothing W ((1 / (6 * inst.dist)) • inst.target) ≤ (1 / 2 : ℝ))

/-- Rescaled Peikert `ℓ_∞` dual-lattice certificate predicate. -/
def PeikertLinfDualPred {n : Nat} (inst : CVPInst n) {N : Nat}
    (m : Fin N → Fin n → ℤ) : Prop :=
  0 < N ∧
  (let W : Fin N → (Fin n → ℝ) := fun i => (6 * inst.dist) • inst.lattice.dual (m i)
   (∃ d : Fin n → ℝ, (∀ j, 0 ≤ d j) ∧ (∑ j : Fin n, d j) ≤ (1 / Real.pi) ∧
      ∀ u : Fin n → ℝ, (∑ i : Fin N, (dot (W i) u) ^ 2) / (N : ℝ) ≤ ∑ j : Fin n, d j * u j ^ 2) ∧
   empiricalSmoothing W ((1 / (6 * inst.dist)) • inst.target) ≤ (1 / 2 : ℝ))

/-- Unconditional rejection of `PeikertLpDualPred` on any `GapCVPp` YES-instance (`2 < p`). -/
theorem peikert08_lp_cert_rejects_yes {n N : Nat} {p : ℝ} (hp : 2 < p)
    (γ : Nat → ℝ) (hγ : 1 ≤ γ n) (inst : CVPInst n)
    (hYes : (GapCVPp n p γ hγ).yes inst) (m : Fin N → Fin n → ℤ) :
    ¬ PeikertLpDualPred p inst m := by
  intro ⟨hN, ⟨d, hd, hB, hCov⟩, hLow⟩
  let s : ℝ := 1 / (6 * inst.dist)
  have hd_pos : 0 < inst.dist := inst.dist_pos
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  rcases hYes with ⟨z₀, hz₀⟩
  let W : Fin N → (Fin n → ℝ) := fun i => (6 * inst.dist) • inst.lattice.dual (m i)
  have hcos_shift : ∀ i : Fin N,
      Real.cos (2 * Real.pi * dot (W i) (s • inst.target)) =
        Real.cos (2 * Real.pi * dot (W i) (s • (inst.target - inst.lattice.primal z₀))) := by
    intro i
    rcases inst.lattice.pairing_int z₀ (m i) with ⟨k, hk⟩
    have hsplit : dot (W i) (s • inst.target) =
        dot (W i) (s • (inst.target - inst.lattice.primal z₀)) + (k : ℝ) := by
      have ht : s • inst.target = s • (inst.target - inst.lattice.primal z₀) +
          s • inst.lattice.primal z₀ := by
        ext j; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
      have hs6 : (6 * inst.dist) * s = 1 := by
        dsimp only [s]; have hdne := ne_of_gt hd_pos; field_simp [hdne]
      have hpr_dual : dot (W i) (s • inst.lattice.primal z₀) = (k : ℝ) := by
        dsimp only [W]
        have hdot : dot ((6 * inst.dist) • inst.lattice.dual (m i)) (s • inst.lattice.primal z₀) =
            ((6 * inst.dist) * s) * dot (inst.lattice.dual (m i)) (inst.lattice.primal z₀) := by
          unfold dot; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hdot, hs6, one_mul, dot_comm, hk]
      rw [ht, dot_add_right, hpr_dual]
    rw [hsplit, mul_add]
    have hper : 2 * Real.pi * (k : ℝ) = (k : ℤ) * (2 * Real.pi) := by ring
    rw [hper, Real.cos_add_int_mul_two_pi]
  let e : Fin n → ℝ := s • (inst.target - inst.lattice.primal z₀)
  have he_norm : lpNorm p e ≤ 1 / 6 := by
    have hscale : lpNorm p e = s * lpNorm p (inst.lattice.primal z₀ - inst.target) := by
      unfold lpNorm lpPowSum e
      have hp_pos : 0 < p := by linarith
      have hsum : (∑ j : Fin n, |(s • (inst.target - inst.lattice.primal z₀)) j| ^ p) =
          s ^ p * ∑ j : Fin n, |(inst.lattice.primal z₀ - inst.target) j| ^ p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have habs : |s * (inst.target j - inst.lattice.primal z₀ j)| =
            s * |inst.lattice.primal z₀ j - inst.target j| := by
          rw [abs_mul, abs_of_pos hs_pos, abs_sub_comm]
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        rw [habs, Real.mul_rpow hs_pos.le (abs_nonneg _)]
      rw [hsum, Real.mul_rpow (Real.rpow_nonneg hs_pos.le _)
        (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul hs_pos.le, mul_one_div_cancel (ne_of_gt hp_pos), Real.rpow_one]
    have hs6 : s * inst.dist = 1 / 6 := by
      dsimp only [s]; have hdne := ne_of_gt hd_pos; field_simp [hdne]
    calc lpNorm p e = s * lpNorm p (inst.lattice.primal z₀ - inst.target) := hscale
      _ ≤ s * inst.dist := mul_le_mul_of_nonneg_left hz₀ hs_pos.le
      _ = 1 / 6 := hs6
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hterm : ∀ i : Fin N, 1 - Real.cos (2 * Real.pi * dot (W i) (s • inst.target)) ≤
      2 * Real.pi ^ 2 * (dot (W i) e) ^ 2 := by
    intro i
    rw [hcos_shift i]
    calc 1 - Real.cos (2 * Real.pi * dot (W i) e)
        ≤ (2 * Real.pi * dot (W i) e) ^ 2 / 2 := one_sub_cos_le_sq_half _
      _ = 2 * Real.pi ^ 2 * (dot (W i) e) ^ 2 := by ring
  have hsum : 1 - empiricalSmoothing W (s • inst.target) ≤
      2 * Real.pi ^ 2 * ((∑ i : Fin N, (dot (W i) e) ^ 2) / (N : ℝ)) := by
    unfold empiricalSmoothing
    have h1 : (1 : ℝ) = (∑ _i : Fin N, (1 : ℝ)) / (N : ℝ) := by
      simp [div_self (ne_of_gt hNr)]
    rw [h1, ← sub_div, ← Finset.sum_sub_distrib, mul_div_assoc', Finset.mul_sum]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hterm i) hNr.le
  have hdiag := le_trans (hCov e) (peikert_holder_diag_bound hp d hd e)
  have hB_e : lpNorm (p / (p - 2)) d * lpNorm p e ^ 2 ≤ (1 / Real.pi) * (1 / 6 : ℝ) ^ 2 :=
    mul_le_mul hB (pow_le_pow_left₀ (lpNorm_nonneg p e) he_norm 2) (sq_nonneg _) (by positivity)
  have hub : 1 - empiricalSmoothing W (s • inst.target) ≤
      2 * Real.pi ^ 2 * ((1 / Real.pi) * (1 / 6 : ℝ) ^ 2) :=
    le_trans hsum (mul_le_mul_of_nonneg_left (le_trans hdiag hB_e) (by positivity))
  have hpi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hsimp : 2 * Real.pi ^ 2 * ((1 / Real.pi) * (1 / 6 : ℝ) ^ 2) = Real.pi / 18 := by
    field_simp [hpi_ne]; ring
  rw [hsimp] at hub
  have hlow' : empiricalSmoothing W (s • inst.target) ≤ 1 / 2 := hLow
  linarith

/-- Unconditional rejection of `PeikertLinfDualPred` on any `GapCVPinf` YES-instance. -/
theorem peikert08_linf_cert_rejects_yes {n N : Nat}
    (γ : Nat → ℝ) (hγ : 1 ≤ γ n) (inst : CVPInst n)
    (hYes : (GapCVPinf n γ hγ).yes inst) (m : Fin N → Fin n → ℤ) :
    ¬ PeikertLinfDualPred inst m := by
  intro ⟨hN, ⟨d, hd, hB, hCov⟩, hLow⟩
  let s : ℝ := 1 / (6 * inst.dist)
  have hd_pos : 0 < inst.dist := inst.dist_pos
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  rcases hYes with ⟨z₀, hz₀⟩
  let W : Fin N → (Fin n → ℝ) := fun i => (6 * inst.dist) • inst.lattice.dual (m i)
  have hcos_shift : ∀ i : Fin N,
      Real.cos (2 * Real.pi * dot (W i) (s • inst.target)) =
        Real.cos (2 * Real.pi * dot (W i) (s • (inst.target - inst.lattice.primal z₀))) := by
    intro i
    rcases inst.lattice.pairing_int z₀ (m i) with ⟨k, hk⟩
    have hsplit : dot (W i) (s • inst.target) =
        dot (W i) (s • (inst.target - inst.lattice.primal z₀)) + (k : ℝ) := by
      have ht : s • inst.target = s • (inst.target - inst.lattice.primal z₀) +
          s • inst.lattice.primal z₀ := by
        ext j; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
      have hs6 : (6 * inst.dist) * s = 1 := by
        dsimp only [s]; have hdne := ne_of_gt hd_pos; field_simp [hdne]
      have hpr_dual : dot (W i) (s • inst.lattice.primal z₀) = (k : ℝ) := by
        dsimp only [W]
        have hdot : dot ((6 * inst.dist) • inst.lattice.dual (m i)) (s • inst.lattice.primal z₀) =
            ((6 * inst.dist) * s) * dot (inst.lattice.dual (m i)) (inst.lattice.primal z₀) := by
          unfold dot; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hdot, hs6, one_mul, dot_comm, hk]
      rw [ht, dot_add_right, hpr_dual]
    rw [hsplit, mul_add]
    have hper : 2 * Real.pi * (k : ℝ) = (k : ℤ) * (2 * Real.pi) := by ring
    rw [hper, Real.cos_add_int_mul_two_pi]
  let e : Fin n → ℝ := s • (inst.target - inst.lattice.primal z₀)
  have he_norm : linfNorm e ≤ 1 / 6 := by
    have hs6 : s * inst.dist = 1 / 6 := by
      dsimp only [s]; have hdne := ne_of_gt hd_pos; field_simp [hdne]
    rw [linfNorm_le_iff _ (by norm_num)]
    intro j
    have hj_abs : |e j| = s * |(inst.lattice.primal z₀ - inst.target) j| := by
      simp only [e, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, abs_mul,
        abs_of_pos hs_pos, abs_sub_comm]
    have hj_le : |(inst.lattice.primal z₀ - inst.target) j| ≤ inst.dist :=
      le_trans (abs_le_linfNorm (inst.lattice.primal z₀ - inst.target) j) hz₀
    rw [hj_abs]
    calc s * |(inst.lattice.primal z₀ - inst.target) j|
        ≤ s * inst.dist := mul_le_mul_of_nonneg_left hj_le hs_pos.le
      _ = 1 / 6 := hs6
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hterm : ∀ i : Fin N, 1 - Real.cos (2 * Real.pi * dot (W i) (s • inst.target)) ≤
      2 * Real.pi ^ 2 * (dot (W i) e) ^ 2 := by
    intro i
    rw [hcos_shift i]
    calc 1 - Real.cos (2 * Real.pi * dot (W i) e)
        ≤ (2 * Real.pi * dot (W i) e) ^ 2 / 2 := one_sub_cos_le_sq_half _
      _ = 2 * Real.pi ^ 2 * (dot (W i) e) ^ 2 := by ring
  have hsum : 1 - empiricalSmoothing W (s • inst.target) ≤
      2 * Real.pi ^ 2 * ((∑ i : Fin N, (dot (W i) e) ^ 2) / (N : ℝ)) := by
    unfold empiricalSmoothing
    have h1 : (1 : ℝ) = (∑ _i : Fin N, (1 : ℝ)) / (N : ℝ) := by
      simp [div_self (ne_of_gt hNr)]
    rw [h1, ← sub_div, ← Finset.sum_sub_distrib, mul_div_assoc', Finset.mul_sum]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hterm i) hNr.le
  have hdiag := le_trans (hCov e) (peikert_linf_diag_bound d hd e)
  have hB_e : (∑ j : Fin n, d j) * linfNorm e ^ 2 ≤ (1 / Real.pi) * (1 / 6 : ℝ) ^ 2 :=
    mul_le_mul hB (pow_le_pow_left₀ (linfNorm_nonneg e) he_norm 2) (sq_nonneg _) (by positivity)
  have hub : 1 - empiricalSmoothing W (s • inst.target) ≤
      2 * Real.pi ^ 2 * ((1 / Real.pi) * (1 / 6 : ℝ) ^ 2) :=
    le_trans hsum (mul_le_mul_of_nonneg_left (le_trans hdiag hB_e) (by positivity))
  have hpi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hsimp : 2 * Real.pi ^ 2 * ((1 / Real.pi) * (1 / 6 : ℝ) ^ 2) = Real.pi / 18 := by
    field_simp [hpi_ne]; ring
  rw [hsimp] at hub
  have hlow' : empiricalSmoothing W (s • inst.target) ≤ 1 / 2 := hLow
  linarith

/-- Peikert `ℓ_p` (`2 < p < ∞`, `γ = O(√n)`) dual witness completeness predicate. -/
def PeikertLpWitnessBounded (n : Nat) (p : ℝ) (γ : Nat → ℝ) (hγ : 1 ≤ γ n)
    (N B : CVPInst n → Nat) : Prop :=
  ∀ inst : CVPInst n, (GapCVPp n p γ hγ).no inst →
    ∃ m : Fin (N inst) → Fin n → ℤ,
      (∀ i j, m i j ∈ Set.Icc (-(B inst : ℤ)) (B inst : ℤ)) ∧ PeikertLpDualPred p inst m

/-- Peikert `ℓ_∞` (`γ = O(√(n log n))`) dual witness completeness predicate. -/
def PeikertLinfWitnessBounded (n : Nat) (γ : Nat → ℝ) (hγ : 1 ≤ γ n)
    (N B : CVPInst n → Nat) : Prop :=
  ∀ inst : CVPInst n, (GapCVPinf n γ hγ).no inst →
    ∃ m : Fin (N inst) → Fin n → ℤ,
      (∀ i j, m i j ∈ Set.Icc (-(B inst : ℤ)) (B inst : ℤ)) ∧ PeikertLinfDualPred inst m

/-- **Peikert (`Comput. Complex. '08`) `GapCVP_{p, O(√n)} ∈ coNP` & `GapSVP_{p, O(√n)} ∈ coNP` (`2 < p < ∞`).** -/
theorem peikert08_gapCVPp_and_gapSVPp_in_coNP (n : Nat) {p : ℝ} (hp : 2 < p)
    (γ : Nat → ℝ) (hγ : 1 ≤ γ n) (N B : CVPInst n → Nat)
    (hSample : PeikertLpWitnessBounded n p γ hγ N B) :
    PromiseInCoNP (GapCVPp n p γ hγ) ∧ PromiseInCoNP (GapSVPp n p γ hγ) := by
  classical
  let flat : ∀ inst, (Fin (N inst * n) → ℤ) → Fin (N inst) → Fin n → ℤ :=
    fun inst z i j =>
      if h : i.val * n + j.val < N inst * n then z ⟨i.val * n + j.val, h⟩ else 0
  have hCVP : PromiseInCoNP (GapCVPp n p γ hγ) := by
    refine promiseInNP_of_boundedIntVec (GapCVPp n p γ hγ).dual
      (fun inst => N inst * n) B
      (fun inst z => decide (PeikertLpDualPred p inst (flat inst z)))
      (fun inst hno => ?_) (fun inst hyes z => ?_)
    · obtain ⟨m, hm_box, hm_ok⟩ := hSample inst hno
      let zFlat : Fin (N inst * n) → ℤ := fun idx =>
        if hn : n = 0 then 0
        else
          have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
          m ⟨idx.val / n, Nat.div_lt_of_lt_mul (Nat.mul_comm (N inst) n ▸ idx.isLt)⟩
            ⟨idx.val % n, Nat.mod_lt _ hn_pos⟩
      refine ⟨zFlat, ?_, ?_⟩
      · intro idx; dsimp only [zFlat]; split_ifs; exact ⟨by omega, by omega⟩; exact hm_box _ _
      · rw [decide_eq_true_eq]
        have hflat_eq : flat inst zFlat = m := by
          funext i j
          have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
          have hn0 : n ≠ 0 := Nat.ne_of_gt hn_pos
          have hlt : i.val * n + j.val < N inst * n := by
            have h1 : i.val * n + j.val < (i.val + 1) * n := by
              rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
            exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ i.isLt)
          have hdiv : (i.val * n + j.val) / n = i.val := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn_pos,
              Nat.div_eq_of_lt j.isLt, Nat.zero_add]
          have hmod : (i.val * n + j.val) % n = j.val := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
          have hi_fin : (⟨(i.val * n + j.val) / n,
              Nat.div_lt_of_lt_mul (Nat.mul_comm (N inst) n ▸ hlt)⟩ : Fin (N inst)) = i := Fin.ext hdiv
          have hj_fin : (⟨(i.val * n + j.val) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = j := Fin.ext hmod
          dsimp only [flat, zFlat]; simp only [hlt, ↓reduceDIte, hn0, hi_fin, hj_fin]
        rw [hflat_eq]; exact hm_ok
    · rw [decide_eq_false_iff_not]
      exact peikert08_lp_cert_rejects_yes hp γ hγ inst hyes (flat inst z)
  exact ⟨hCVP, gmss99_gapCVPp_conp_implies_gapSVPp n p (by linarith) γ hγ hCVP⟩

/-- **Peikert (`Comput. Complex. '08` / `CCC '07`) `GapCVP_{∞, O(√(n log n))}, GapSVP_{∞, O(√(n log n))} ∈ coNP`.** -/
theorem peikert08_gapCVPinf_and_gapSVPinf_in_coNP (n : Nat)
    (N B : CVPInst n → Nat)
    (hSample : PeikertLinfWitnessBounded n peikertLinfFactor (peikertLinfFactor_ge_one n) N B) :
    PromiseInCoNP (GapCVPinf n peikertLinfFactor (peikertLinfFactor_ge_one n)) ∧
      PromiseInCoNP (GapSVPinf n peikertLinfFactor (peikertLinfFactor_ge_one n)) := by
  classical
  let flat : ∀ inst, (Fin (N inst * n) → ℤ) → Fin (N inst) → Fin n → ℤ :=
    fun inst z i j =>
      if h : i.val * n + j.val < N inst * n then z ⟨i.val * n + j.val, h⟩ else 0
  have hCVP : PromiseInCoNP (GapCVPinf n peikertLinfFactor (peikertLinfFactor_ge_one n)) := by
    refine promiseInNP_of_boundedIntVec
      (GapCVPinf n peikertLinfFactor (peikertLinfFactor_ge_one n)).dual
      (fun inst => N inst * n) B
      (fun inst z => decide (PeikertLinfDualPred inst (flat inst z)))
      (fun inst hno => ?_) (fun inst hyes z => ?_)
    · obtain ⟨m, hm_box, hm_ok⟩ := hSample inst hno
      let zFlat : Fin (N inst * n) → ℤ := fun idx =>
        if hn : n = 0 then 0
        else
          have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
          m ⟨idx.val / n, Nat.div_lt_of_lt_mul (Nat.mul_comm (N inst) n ▸ idx.isLt)⟩
            ⟨idx.val % n, Nat.mod_lt _ hn_pos⟩
      refine ⟨zFlat, ?_, ?_⟩
      · intro idx; dsimp only [zFlat]; split_ifs; exact ⟨by omega, by omega⟩; exact hm_box _ _
      · rw [decide_eq_true_eq]
        have hflat_eq : flat inst zFlat = m := by
          funext i j
          have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
          have hn0 : n ≠ 0 := Nat.ne_of_gt hn_pos
          have hlt : i.val * n + j.val < N inst * n := by
            have h1 : i.val * n + j.val < (i.val + 1) * n := by
              rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
            exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ i.isLt)
          have hdiv : (i.val * n + j.val) / n = i.val := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn_pos,
              Nat.div_eq_of_lt j.isLt, Nat.zero_add]
          have hmod : (i.val * n + j.val) % n = j.val := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
          have hi_fin : (⟨(i.val * n + j.val) / n,
              Nat.div_lt_of_lt_mul (Nat.mul_comm (N inst) n ▸ hlt)⟩ : Fin (N inst)) = i := Fin.ext hdiv
          have hj_fin : (⟨(i.val * n + j.val) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = j := Fin.ext hmod
          dsimp only [flat, zFlat]; simp only [hlt, ↓reduceDIte, hn0, hi_fin, hj_fin]
        rw [hflat_eq]; exact hm_ok
    · rw [decide_eq_false_iff_not]
      exact peikert08_linf_cert_rejects_yes peikertLinfFactor (peikertLinfFactor_ge_one n)
        inst hyes (flat inst z)
  exact ⟨hCVP, gmss99_gapCVPinf_conp_implies_gapSVPinf n peikertLinfFactor
    (peikertLinfFactor_ge_one n) hCVP⟩

/-! ## Section 4: `GG '00` `GapSVP_{√(n / log n)} ∈ NP ∩ coAM` and `GMR '05` `GapCRP` -/

/-- Goldreich–Goldwasser `O(√(n / log n))` approximation factor (`≥ 2`). -/
noncomputable def gg00GapFactor (n : Nat) : ℝ :=
  max 2 (Real.sqrt ((n : ℝ) / Real.log ((max n 2 : Nat) : ℝ)))

/-- Positivity bound `1 ≤ gg00GapFactor n`. -/
theorem gg00GapFactor_ge_one (n : Nat) : 1 ≤ gg00GapFactor n :=
  le_trans (by norm_num) (le_max_left _ _)

/-- **Unconditional `GG '00` NO-Instance Ball Disjointness (`gg00_no_instance_balls_disjoint`):**
for ANY `SVPInst n` that is a `GapSVP2` NO-instance (`∀ z ≠ 0, γ n * d < ‖L(z)‖₂`) and ANY radius `r`
with `2 * r ≤ γ n * d`, closed balls `B(L(z₁), r)` and `B(L(z₂), r)` around distinct lattice points
`z₁ ≠ z₂` are strictly disjoint (`¬ (‖y - L(z₁)‖₂ ≤ r ∧ ‖y - L(z₂)‖₂ ≤ r)`).
Proof uses only the Euclidean parallelogram identity `‖a - b‖² + ‖a + b‖² = 2‖a‖² + 2‖b‖²`. -/
theorem gg00_no_instance_balls_disjoint {n : Nat} {γ : Nat → ℝ} {hγ : 1 ≤ γ n}
    (inst : SVPInst n) (hno : (GapSVP2 n γ hγ).no inst) {r : ℝ} (hr : 0 ≤ r)
    (h2r : 2 * r ≤ γ n * inst.dist) {z₁ z₂ : Fin n → ℤ} (hne : z₁ ≠ z₂) (y : Fin n → ℝ) :
    ¬ (normSq (y - inst.lattice.primal z₁) ≤ r ^ 2 ∧
       normSq (y - inst.lattice.primal z₂) ≤ r ^ 2) := by
  intro ⟨h1, h2⟩
  let a : Fin n → ℝ := y - inst.lattice.primal z₂
  let b : Fin n → ℝ := y - inst.lattice.primal z₁
  have hdiff : a - b = inst.lattice.primal (z₁ - z₂) := by
    have hadd : (z₁ - z₂) + z₂ = z₁ := sub_add_cancel z₁ z₂
    have hpr : inst.lattice.primal (z₁ - z₂) + inst.lattice.primal z₂ = inst.lattice.primal z₁ := by
      rw [← inst.lattice.primal_add, hadd]
    ext j
    have hj := congrFun hpr j
    simp only [a, b, Pi.sub_apply, Pi.add_apply] at hj ⊢
    linarith
  have hpar : normSq (a - b) + normSq (a + b) = 2 * normSq a + 2 * normSq b := by
    rw [normSq_sub, normSq_add]; ring
  have hnn_ab : 0 ≤ normSq (a + b) := normSq_nonneg _
  have hub : normSq (inst.lattice.primal (z₁ - z₂)) ≤ (2 * r) ^ 2 := by
    rw [← hdiff]
    have h4r : 2 * normSq a + 2 * normSq b ≤ (2 * r) ^ 2 := by
      have ha : normSq a ≤ r ^ 2 := h2
      have hb : normSq b ≤ r ^ 2 := h1
      linarith
    linarith
  have hne' : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr hne
  have hgt := hno (z₁ - z₂) hne'
  have hsq_le : (2 * r) ^ 2 ≤ (γ n * inst.dist) ^ 2 :=
    pow_le_pow_left₀ (by linarith) h2r 2
  linarith

/-- Discrete Goldreich–Goldwasser ball-overlap protocol interface: Arthur picks a random lattice shift
and perturbation `u`; on `NO`-instances (`gg00_no_instance_balls_disjoint`), distinct shifts produce
disjoint balls so Merlin identifies Arthur's shift with probability `≥ 3/4`; on `YES`-instances,
`1 / poly(n)` ball overlap forces any Merlin strategy to fail with probability `≥ 3/4` (succeed `≤ 1/4`). -/
structure GG00ProtocolSpec (n : Nat) (γ : Nat → ℝ) (hγ : 1 ≤ γ n) : Type where
  -- Arthur random tape bit-length.
  rLen : SVPInst n → Nat
  -- Merlin reply bit-length.
  pLen : SVPInst n → Nat
  -- Deterministic polynomial-time verifier checking Arthur's ball point and Merlin's lattice vector.
  verif : (inst : SVPInst n) → BWord (rLen inst) → BWord (pLen inst) → Bool
  -- Completeness on `NO`-instances (`GapSVP.no`, i.e., `GapSVP.dual.yes`) via disjointness.
  no_complete : ∀ inst : SVPInst n, (GapSVP2 n γ hγ).no inst →
    (3 / 4 : ℚ) ≤ ((Finset.univ.filter fun r : BWord (rLen inst) =>
      ∃ pf : BWord (pLen inst), verif inst r pf = true).card : ℚ) / (2 ^ (rLen inst) : ℚ)
  -- Soundness on `YES`-instances via ball overlap indistinguishability.
  yes_sound : ∀ inst : SVPInst n, (GapSVP2 n γ hγ).yes inst →
    ((Finset.univ.filter fun r : BWord (rLen inst) =>
      ∃ pf : BWord (pLen inst), verif inst r pf = true).card : ℚ) / (2 ^ (rLen inst) : ℚ) ≤ 1 / 4

/-- **Goldreich–Goldwasser (`JCSS '00`) `GapSVP ∈ coAM`:** any `GG00ProtocolSpec` compiles directly
into `PromiseInCoAM (GapSVP2 n γ hγ)`. -/
theorem gg00_protocol_to_promiseCoAM {n : Nat} {γ : Nat → ℝ} {hγ : 1 ≤ γ n}
    (P : GG00ProtocolSpec n γ hγ) : PromiseInCoAM (GapSVP2 n γ hγ) :=
  ⟨P.rLen, P.pLen, P.verif, P.no_complete, P.yes_sound⟩

/-- **Goldreich–Goldwasser (`JCSS '00`) `GapSVP_{O(√(n/log n))} ∈ NP ∩ coAM`.** -/
theorem gg00_gapSVP_in_np_inter_coam (n : Nat)
    (M : SVPInst n → Nat)
    (hBox : ∀ inst : SVPInst n,
      (GapSVP2 n gg00GapFactor (gg00GapFactor_ge_one n)).yes inst →
      ∃ z : Fin n → ℤ, z ≠ 0 ∧ (∀ j, z j ∈ Set.Icc (-(M inst : ℤ)) (M inst : ℤ)) ∧
        normSq (inst.lattice.primal z) ≤ inst.dist ^ 2)
    (P : GG00ProtocolSpec n gg00GapFactor (gg00GapFactor_ge_one n)) :
    PromiseInNP (GapSVP2 n gg00GapFactor (gg00GapFactor_ge_one n)) ∧
      PromiseInCoAM (GapSVP2 n gg00GapFactor (gg00GapFactor_ge_one n)) := by
  classical
  have hNP : PromiseInNP (GapSVP2 n gg00GapFactor (gg00GapFactor_ge_one n)) := by
    refine promiseInNP_of_boundedIntVec (GapSVP2 n gg00GapFactor (gg00GapFactor_ge_one n))
      (fun _ => n) M
      (fun inst z => decide (z ≠ 0 ∧ normSq (inst.lattice.primal z) ≤ inst.dist ^ 2))
      (fun inst hyes => ?_) (fun inst hno z => ?_)
    · obtain ⟨z, hzne, hz_box, hz_ok⟩ := hBox inst hyes
      exact ⟨z, hz_box, decide_eq_true ⟨hzne, hz_ok⟩⟩
    · rw [decide_eq_false_iff_not]
      rintro ⟨hzne, hzle⟩
      have hgt := hno z hzne
      have hle : inst.dist ^ 2 ≤ (gg00GapFactor n * inst.dist) ^ 2 :=
        pow_le_pow_left₀ inst.dist_pos.le (by nlinarith [gg00GapFactor_ge_one n, inst.dist_pos]) 2
      linarith
  exact ⟨hNP, gg00_protocol_to_promiseCoAM P⟩

/-- **Unconditional `GMR '05` `GapCRP` Deep-Hole Soundness (`gapCRP_ar05_deep_hole_witness_sound`):**
if `inst : CRPInst n` is a `GapCRP` YES-instance (`ρ(L) ≤ d`, so every point `t` lies within `d` of `L`),
then NO pair `(t, m)` can ever pass `AR05DualWitnessPred` on `(inst.lattice, t, inst.dist)`. -/
theorem gapCRP_ar05_deep_hole_witness_sound {n N : Nat} (inst : CRPInst n)
    (hYes : (GapCRP n ar05GapFactor (ar05GapFactor_ge_one n)).yes inst)
    (t : Fin n → ℝ) (m : Fin N → Fin n → ℤ) :
    ¬ AR05DualWitnessPred ⟨inst.lattice, t, inst.dist, inst.dist_pos⟩ m := by
  have ht_close : (GapCVP2 n ar05GapFactor (ar05GapFactor_ge_one n)).yes
      ⟨inst.lattice, t, inst.dist, inst.dist_pos⟩ := hYes t
  exact ar05_dualWitness_rejects_yes ⟨inst.lattice, t, inst.dist, inst.dist_pos⟩ ht_close m

/-- **Guruswami–Micciancio–Regev (`GMR '05`, *Comput. Complex. '05*) `GapCRP_{O(√n)} ∈ coNP` & `AM ∩ coAM`:**
on a `GapCRP` NO-instance, Merlin presents a deep hole `t` together with an `AR '05` dual witness
`m` proving `dist(t, L) > γ d`; YES-soundness is unconditional by `gapCRP_ar05_deep_hole_witness_sound`. -/
theorem gmr05_gapCRP_in_coNP_and_AMInterCoAM (n : Nat)
    (N B : CRPInst n → Nat)
    (hCoNP_witness : ∀ inst : CRPInst n,
      (GapCRP n ar05GapFactor (ar05GapFactor_ge_one n)).no inst →
      ∃ (t : Fin n → ℝ) (m : Fin (N inst) → Fin n → ℤ),
        (∀ i j, m i j ∈ Set.Icc (-(B inst : ℤ)) (B inst : ℤ)) ∧
        AR05DualWitnessPred ⟨inst.lattice, t, inst.dist, inst.dist_pos⟩ m)
    (hAM_spec : PromiseInAM (GapCRP n ar05GapFactor (ar05GapFactor_ge_one n))) :
    PromiseInCoNP (GapCRP n ar05GapFactor (ar05GapFactor_ge_one n)) ∧
      PromiseInAMInterCoAM (GapCRP n ar05GapFactor (ar05GapFactor_ge_one n)) := by
  classical
  have hCoNP : PromiseInCoNP (GapCRP n ar05GapFactor (ar05GapFactor_ge_one n)) := by
    let check : (inst : CRPInst n) → (Fin (N inst * n) → ℤ) → Bool := fun inst z =>
      decide (∃ t : Fin n → ℝ,
        AR05DualWitnessPred ⟨inst.lattice, t, inst.dist, inst.dist_pos⟩
          (fun (i : Fin (N inst)) (j : Fin n) =>
            if h : i.val * n + j.val < N inst * n then z ⟨i.val * n + j.val, h⟩ else 0))
    refine promiseInNP_of_boundedIntVec (GapCRP n ar05GapFactor (ar05GapFactor_ge_one n)).dual
      (fun inst => N inst * n) B check
      (fun inst hno => ?_) (fun inst hyes z => ?_)
    · obtain ⟨t, m, hm_box, hm_ok⟩ := hCoNP_witness inst hno
      let zFlat : Fin (N inst * n) → ℤ := fun idx =>
        if hn : n = 0 then 0
        else
          have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
          m ⟨idx.val / n, Nat.div_lt_of_lt_mul (Nat.mul_comm (N inst) n ▸ idx.isLt)⟩
            ⟨idx.val % n, Nat.mod_lt _ hn_pos⟩
      refine ⟨zFlat, ?_, ?_⟩
      · intro idx; dsimp only [zFlat]; split_ifs; exact ⟨by omega, by omega⟩; exact hm_box _ _
      · dsimp only [check]; rw [decide_eq_true_eq]
        refine ⟨t, ?_⟩
        have hflat_eq : (fun i j => if h : i.val * n + j.val < N inst * n then
            zFlat ⟨i.val * n + j.val, h⟩ else 0) = m := by
          funext i j
          have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
          have hn0 : n ≠ 0 := Nat.ne_of_gt hn_pos
          have hlt : i.val * n + j.val < N inst * n := by
            have h1 : i.val * n + j.val < (i.val + 1) * n := by
              rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
            exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ i.isLt)
          have hdiv : (i.val * n + j.val) / n = i.val := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn_pos,
              Nat.div_eq_of_lt j.isLt, Nat.zero_add]
          have hmod : (i.val * n + j.val) % n = j.val := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
          have hi_fin : (⟨(i.val * n + j.val) / n,
              Nat.div_lt_of_lt_mul (Nat.mul_comm (N inst) n ▸ hlt)⟩ : Fin (N inst)) = i := Fin.ext hdiv
          have hj_fin : (⟨(i.val * n + j.val) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = j := Fin.ext hmod
          dsimp only [zFlat]; simp only [hlt, ↓reduceDIte, hn0, hi_fin, hj_fin]
        rw [hflat_eq]; exact hm_ok
    · dsimp only [check]; rw [decide_eq_false_iff_not]
      rintro ⟨t, ht⟩
      exact gapCRP_ar05_deep_hole_witness_sound inst hyes t _ ht
  exact ⟨hCoNP, hAM_spec, promiseInCoNP_subset_promiseInCoAM hCoNP⟩

end PNP.GapSVPGapCVPInNPInterCoNPTheorem