/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.BMRS02BitprobeMembershipCore
import PNP.GM07SuccinctCellProbeCore
import PNP.LPPPYZ24NonAdaptiveDictAndHashCore

/-!
# Matching Deterministic Non-Adaptive Cell-Probe Lower Bound (`LPPPYZ24` §4)

This module formalizes Section 4 (`Theorem 2`) of Larsen–Pagh–Persiano–Pitassi–Yeo–Zamir
(*ICALP 2024*, LIPIcs Vol. 297, Art. 104, `https://doi.org/10.4230/LIPIcs.ICALP.2024.104`;
`https://arxiv.org/abs/2308.16042`; `ECCC` report `2020/003`), proving the matching lower bound
for deterministic non-adaptive cell-probe membership and dictionary data structures:

1. **BMRS Bitprobe Bridge & Dictionary-to-Membership Reduction (`Section 1`):**
   - `nonAdaptMem_bmrs_support_lb`: bridges `1`-bit (`w = 1`) non-adaptive membership data
     structures directly to `BMRS02BitprobeMembershipCore.detScheme_support_bound_lb`, yielding
     `u * (n - t) ^ t ≤ (n - 1) * s ^ t` for `t < n ≤ u`.
   - `dictDS_to_membershipDS`: reduces any non-adaptive static dictionary (`DictInput u n`) to a
     non-adaptive static membership data structure (`BoundedSubset u n`) with identical `(s, w, t)`.
2. **Non-Adaptive Cell-Sampling Averaging Lemma (`Section 2`):**
   - Proves the exact binomial identity
     `Nat.choose (s - t) (q - t) * s.descFactorial t = Nat.choose s q * q.descFactorial t`,
     derives `Nat.choose s q * (3 * q) ^ t ≤ Nat.choose (s - t) (q - t) * (4 * s) ^ t` for
     `4 * t ≤ q ≤ s`, and proves `exists_resolved_cell_sample`: there exists a `q`-cell subset
     `C ⊆ Fin s` resolving a subset `U ⊆ Fin u` of queries with
     `u * (3 * q) ^ t ≤ U.card * (4 * s) ^ t`.
3. **Information-Theoretic Contradiction & `Theorem 2` (`Section 3`):**
   - Proves `(M : ℝ) ^ n ≤ (Nat.choose M n : ℝ) * (n : ℝ) ^ n` (`choose_ge_div_pow`), showing
     that any `q`-cell sample `C` resolving `|U| ≥ √(u * n)` queries forces
     `Nat.choose U.card n ≤ 2 ^ (q * w)` via `SuccinctDS` / injective restriction on `C`.
   - Proves `lpppyz24_theorem2_membership_lb` and `lpppyz24_theorem2_dictionary_lb` under the
     repaired integer-floor hypotheses `q = ⌊n * log₂(u/n) / (4 * w)⌋ ≥ 4` and
     `s * w ≥ 7 * n * log₂(u/n)`:
     `t > (1 / 4) * min q (log₂(u/n) / log₂(sw / (n * log₂(u/n))))`.
-/

set_option autoImplicit false

namespace PNP.LPPPYZ24NonAdaptiveCellProbeLB

open scoped BigOperators
open PNP.BMRS02BitprobeMembershipCore
open PNP.GM07SuccinctCellProbeCore
open PNP.LPPPYZ24NonAdaptiveDictAndHashCore

/-! ## Section 1: `BMRS02` Bitprobe Bridge & Dictionary-to-Membership Reduction -/

section Bridges

/-- **BMRS Bitprobe Support Bound Bridge:**
Any `1`-bit deterministic non-adaptive membership data structure (`W = Bool`) with `t < n ≤ u`
satisfies `u * (n - t) ^ t ≤ (n - 1) * s ^ t` via `detScheme_support_bound_lb`. -/
theorem nonAdaptMem_bmrs_support_lb {u n s t : Nat}
    (ds : NonAdaptCellProbeDS (BoundedSubset u n) (Fin u) Bool s Bool t
      (fun S x => decide (x ∈ S.val)))
    (htn : t < n) (hnu : n ≤ u) :
    u * (n - t) ^ t ≤ (n - 1) * s ^ t := by
  let D : DetBitprobeScheme u n s t := ds.toBMRSNonAdaptiveScheme.toDetBitprobeScheme
  have hK_supp : ∀ x : Fin u, (D.query x).support.card ≤ t := by
    intro x
    have hsub := (ds.toBMRSNonAdaptiveScheme.query x).toTree_support_subset
    have hcard := (ds.toBMRSNonAdaptiveScheme.query x).card_support_le
    exact le_trans (Finset.card_le_card hsub) hcard
  exact detScheme_support_bound_lb D hK_supp htn hnu

/-- Any non-adaptive static dictionary (`DictInput u n`) induces a non-adaptive static membership
data structure (`BoundedSubset u n`) with identical cell count `s`, cell alphabet `W`, and probe
count `t`. -/
def dictDS_to_membershipDS {u n s t : Nat} {W : Type}
    (ds : NonAdaptCellProbeDS (DictInput u n) (Fin u) (Option (Fin u)) s W t dictTarget) :
    NonAdaptCellProbeDS (BoundedSubset u n) (Fin u) Bool s W t (fun S x => decide (x ∈ S.val)) where
  encode S :=
    ds.encode
      { entries := fun x => if x ∈ S.val then some x else none
        card_le := by
          have hsub : Finset.univ.filter (fun x : Fin u => (if x ∈ S.val then some x else none).isSome) =
              S.val := by
            ext x
            by_cases hx : x ∈ S.val <;> simp [hx]
          rw [hsub]
          exact S.2 }
  query x :=
    { probes := (ds.query x).probes
      evalFn := fun vals => ((ds.query x).evalFn vals).isSome }
  correct S x := by
    let d : DictInput u n :=
      { entries := fun y => if y ∈ S.val then some y else none
        card_le := by
          have hsub : Finset.univ.filter (fun y : Fin u => (if y ∈ S.val then some y else none).isSome) =
              S.val := by
            ext y
            by_cases hy : y ∈ S.val <;> simp [hy]
          rw [hsub]
          exact S.2 }
    have hcorr := ds.correct d x
    change ((ds.query x).eval (ds.encode d)).isSome = decide (x ∈ S.val)
    rw [hcorr]
    by_cases hx : x ∈ S.val <;> simp [dictTarget, d, hx]

end Bridges

/-! ## Section 2: Non-Adaptive Cell-Sampling Averaging Lemma -/

section CellSampling

private theorem choose_sub_mul_descFactorial (s q t : Nat) (htq : t ≤ q) (hqs : q ≤ s) :
    Nat.choose (s - t) (q - t) * s.descFactorial t = Nat.choose s q * q.descFactorial t := by
  have hts : t ≤ s := le_trans htq hqs
  have hsub_eq : (s - t) - (q - t) = s - q := by omega
  have hmul1 : (s - t).factorial = Nat.choose (s - t) (q - t) * (q - t).factorial * (s - q).factorial := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : q - t ≤ s - t)
    rw [hsub_eq] at h1
    exact h1.symm
  have hmul2 : s.factorial = Nat.choose s q * q.factorial * (s - q).factorial :=
    (Nat.choose_mul_factorial_mul_factorial hqs).symm
  have hqfac : q.descFactorial t * (q - t).factorial = q.factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm t.factorial]
    exact Nat.choose_mul_factorial_mul_factorial htq
  have hs_fac : s.descFactorial t * (s - t).factorial = s.factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm t.factorial]
    exact Nat.choose_mul_factorial_mul_factorial hts
  have hpos : 0 < (q - t).factorial * (s - q).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hprod_eq :
      (Nat.choose (s - t) (q - t) * s.descFactorial t) * ((q - t).factorial * (s - q).factorial) =
      (Nat.choose s q * q.descFactorial t) * ((q - t).factorial * (s - q).factorial) := by
    calc
      (Nat.choose (s - t) (q - t) * s.descFactorial t) * ((q - t).factorial * (s - q).factorial)
        = s.descFactorial t * (Nat.choose (s - t) (q - t) * (q - t).factorial * (s - q).factorial) := by ring
      _ = s.descFactorial t * (s - t).factorial := by rw [← hmul1]
      _ = s.factorial := hs_fac
      _ = Nat.choose s q * q.factorial * (s - q).factorial := hmul2
      _ = Nat.choose s q * (q.descFactorial t * (q - t).factorial) * (s - q).factorial := by rw [← hqfac]
      _ = (Nat.choose s q * q.descFactorial t) * ((q - t).factorial * (s - q).factorial) := by ring
  exact Nat.eq_of_mul_eq_mul_right hpos hprod_eq

private theorem pow_le_descFactorial_lb {q t : Nat} (htq : t ≤ q) :
    (q - t + 1) ^ t ≤ q.descFactorial t := by
  induction t with
  | zero => simp
  | succ k ih =>
      rw [Nat.pow_succ, Nat.descFactorial_succ]
      have h1 : q - (k + 1) + 1 ≤ q - k := by omega
      have h2 : (q - (k + 1) + 1) ^ k ≤ (q - k + 1) ^ k :=
        Nat.pow_le_pow_left (by omega) k
      have h3 : (q - (k + 1) + 1) ^ k ≤ q.descFactorial k := le_trans h2 (ih (by omega))
      calc
        (q - (k + 1) + 1) ^ k * (q - (k + 1) + 1)
          ≤ q.descFactorial k * (q - k) := Nat.mul_le_mul h3 h1
        _ = (q - k) * q.descFactorial k := mul_comm _ _

private theorem descFactorial_le_pow_ub (s t : Nat) : s.descFactorial t ≤ s ^ t := by
  induction t with
  | zero => simp
  | succ k ih =>
      rw [Nat.descFactorial_succ, Nat.pow_succ]
      calc
        (s - k) * s.descFactorial k ≤ s * s ^ k := Nat.mul_le_mul (Nat.sub_le s k) ih
        _ = s ^ k * s := mul_comm _ _

private theorem choose_q_s_ratio_nat {s q t : Nat} (htq : 4 * t ≤ q) (hqs : q ≤ s) :
    Nat.choose s q * (3 * q) ^ t ≤ Nat.choose (s - t) (q - t) * (4 * s) ^ t := by
  have hqt : t ≤ q := by omega
  have hbase : 3 * q ≤ 4 * (q - t + 1) := by omega
  have hpow1 : (3 * q) ^ t ≤ 4 ^ t * (q - t + 1) ^ t := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left hbase t
  have hpow2 : (q - t + 1) ^ t ≤ q.descFactorial t := pow_le_descFactorial_lb hqt
  have hpow3 : s.descFactorial t ≤ s ^ t := descFactorial_le_pow_ub s t
  have hid := choose_sub_mul_descFactorial s q t hqt hqs
  calc
    Nat.choose s q * (3 * q) ^ t
      ≤ Nat.choose s q * (4 ^ t * (q - t + 1) ^ t) := Nat.mul_le_mul_left _ hpow1
    _ ≤ Nat.choose s q * (4 ^ t * q.descFactorial t) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow2)
    _ = 4 ^ t * (Nat.choose s q * q.descFactorial t) := by ring
    _ = 4 ^ t * (Nat.choose (s - t) (q - t) * s.descFactorial t) := by rw [← hid]
    _ ≤ 4 ^ t * (Nat.choose (s - t) (q - t) * s ^ t) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow3)
    _ = Nat.choose (s - t) (q - t) * (4 ^ t * s ^ t) := by ring
    _ = Nat.choose (s - t) (q - t) * (4 * s) ^ t := by rw [← Nat.mul_pow]

private theorem count_supersets_powersetCard {s q t : Nat} (E : Finset (Fin s))
    (hEt : E.card = t) (htq : t ≤ q) (_hqs : q ≤ s) :
    ((Finset.powersetCard q (Finset.univ : Finset (Fin s))).filter (fun C => E ⊆ C)).card =
      Nat.choose (s - t) (q - t) := by
  classical
  let rest := (Finset.univ : Finset (Fin s)) \ E
  have hrest_card : rest.card = s - t := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hEt]
  rw [← hrest_card, ← Finset.card_powersetCard (q - t) rest]
  refine Finset.card_bij (fun C _ => C \ E) ?_ ?_ ?_
  · intro C hC
    have hCmem := Finset.mem_filter.mp hC
    have hCcard := (Finset.mem_powersetCard.mp hCmem.1).2
    have hEC := hCmem.2
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro x hx
      have hxs := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxs.2⟩
    · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hEC, hCcard, hEt]
  · intro C₁ h₁ C₂ h₂ heq
    have hEC₁ := (Finset.mem_filter.mp h₁).2
    have hEC₂ := (Finset.mem_filter.mp h₂).2
    rw [← Finset.union_sdiff_of_subset hEC₁, ← Finset.union_sdiff_of_subset hEC₂, heq]
  · intro F hF
    have hFmem := Finset.mem_powersetCard.mp hF
    have hFsub := hFmem.1
    have hFcard := hFmem.2
    have hdisj : Disjoint E F := by
      rw [Finset.disjoint_right]
      intro x hxF hxE
      exact (Finset.mem_sdiff.mp (hFsub hxF)).2 hxE
    refine ⟨E ∪ F, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
      Finset.subset_union_left⟩, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, hEt, hFcard]
      omega
    · ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hxE | hxF, hxnot⟩
        · exact absurd hxE hxnot
        · exact hxF
      · intro hxF
        exact ⟨Or.inr hxF, fun hxE => (Finset.disjoint_left.mp hdisj) hxE hxF⟩

/-- **Non-Adaptive Cell-Sampling Averaging Lemma:**
Given any family of supports `supp : Fin u → Finset (Fin s)` of size `≤ t` with `4 * t ≤ q ≤ s`,
there exists a `q`-cell subset `C ⊆ Fin s` resolving a subset `U ⊆ Fin u` of queries with
`u * (3 * q) ^ t ≤ U.card * (4 * s) ^ t`. -/
theorem exists_resolved_cell_sample {u s t q : Nat}
    (supp : Fin u → Finset (Fin s)) (hsupp : ∀ x : Fin u, (supp x).card ≤ t)
    (htq : 4 * t ≤ q) (hqs : q ≤ s) :
    ∃ C : Finset (Fin s), C.card = q ∧
      u * (3 * q) ^ t ≤
        ((Finset.univ : Finset (Fin u)).filter (fun x => supp x ⊆ C)).card * (4 * s) ^ t := by
  classical
  have hts : t ≤ s := le_trans (by omega) hqs
  -- Extend each `supp x` to a `t`-subset `extSupp x`.
  have hex_ext : ∀ x : Fin u, ∃ E : Finset (Fin s), supp x ⊆ E ∧ E.card = t := by
    intro x
    have hdiff : t - (supp x).card ≤ ((Finset.univ : Finset (Fin s)) \ supp x).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]
      have := hsupp x
      omega
    rcases Finset.exists_subset_card_eq hdiff with ⟨F, hFsub, hFcard⟩
    have hdisj : Disjoint (supp x) F := by
      rw [Finset.disjoint_right]
      intro v hvF hvS
      exact (Finset.mem_sdiff.mp (hFsub hvF)).2 hvS
    refine ⟨supp x ∪ F, Finset.subset_union_left, ?_⟩
    rw [Finset.card_union_of_disjoint hdisj, hFcard]
    have := hsupp x
    omega
  let extSupp : Fin u → Finset (Fin s) := fun x => Classical.choose (hex_ext x)
  have hext_spec : ∀ x : Fin u, supp x ⊆ extSupp x ∧ (extSupp x).card = t :=
    fun x => Classical.choose_spec (hex_ext x)
  let Cset : Finset (Finset (Fin s)) := Finset.powersetCard q (Finset.univ : Finset (Fin s))
  have hCset_pos : 0 < Cset.card := by
    rw [Finset.card_powersetCard, Finset.card_fin]
    exact Nat.choose_pos hqs
  have hCset_ne : Cset.Nonempty := Finset.card_pos.mp hCset_pos
  have hdouble :
      ∑ C ∈ Cset, ((Finset.univ : Finset (Fin u)).filter (fun x => extSupp x ⊆ C)).card =
        u * Nat.choose (s - t) (q - t) := by
    have hswap :
        ∑ C ∈ Cset, ((Finset.univ : Finset (Fin u)).filter (fun x => extSupp x ⊆ C)).card =
          ∑ x : Fin u, (Cset.filter (fun C => extSupp x ⊆ C)).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hswap]
    have hterm : ∀ x : Fin u, (Cset.filter (fun C => extSupp x ⊆ C)).card = Nat.choose (s - t) (q - t) :=
      fun x => count_supersets_powersetCard (extSupp x) (hext_spec x).2 (by omega) hqs
    simp [hterm]
  have hmax_exists :
      ∃ C ∈ Cset,
        u * Nat.choose (s - t) (q - t) ≤
          Cset.card * ((Finset.univ : Finset (Fin u)).filter (fun x => extSupp x ⊆ C)).card := by
    by_contra hnone
    push Not at hnone
    have hsum_lt :
        Cset.card * (∑ C ∈ Cset, ((Finset.univ : Finset (Fin u)).filter (fun x => extSupp x ⊆ C)).card) <
          Cset.card * (u * Nat.choose (s - t) (q - t)) := by
      calc
        Cset.card * (∑ C ∈ Cset, ((Finset.univ : Finset (Fin u)).filter (fun x => extSupp x ⊆ C)).card)
          = ∑ C ∈ Cset, Cset.card * ((Finset.univ : Finset (Fin u)).filter (fun x => extSupp x ⊆ C)).card := by
              rw [Finset.mul_sum]
        _ < ∑ _C ∈ Cset, u * Nat.choose (s - t) (q - t) := by
              refine Finset.sum_lt_sum_of_nonempty hCset_ne ?_
              intro C hC
              exact hnone C hC
        _ = Cset.card * (u * Nat.choose (s - t) (q - t)) := by
              rw [Finset.sum_const, smul_eq_mul]
    rw [hdouble] at hsum_lt
    exact lt_irrefl _ hsum_lt
  rcases hmax_exists with ⟨C, hC, hCineq⟩
  have hCcard : C.card = q := (Finset.mem_powersetCard.mp hC).2
  have hU_le :
      ((Finset.univ : Finset (Fin u)).filter (fun x => extSupp x ⊆ C)).card ≤
      ((Finset.univ : Finset (Fin u)).filter (fun x => supp x ⊆ C)).card := by
    refine Finset.card_le_card ?_
    intro x hx
    have h1 := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, Finset.Subset.trans (hext_spec x).1 h1⟩
  have hCset_card : Cset.card = Nat.choose s q := by
    rw [Finset.card_powersetCard, Finset.card_fin]
  have hratio := choose_q_s_ratio_nat htq hqs
  have hchoose_pos : 0 < Nat.choose s q := Nat.choose_pos hqs
  have hmul_pos :
      Nat.choose s q * (u * (3 * q) ^ t) ≤
      Nat.choose s q *
        (((Finset.univ : Finset (Fin u)).filter (fun x => supp x ⊆ C)).card * (4 * s) ^ t) := by
    calc
      Nat.choose s q * (u * (3 * q) ^ t)
        = u * (Nat.choose s q * (3 * q) ^ t) := by ring
      _ ≤ u * (Nat.choose (s - t) (q - t) * (4 * s) ^ t) := Nat.mul_le_mul_left u hratio
      _ = (u * Nat.choose (s - t) (q - t)) * (4 * s) ^ t := by ring
      _ ≤ (Nat.choose s q *
            ((Finset.univ : Finset (Fin u)).filter (fun x => extSupp x ⊆ C)).card) *
            (4 * s) ^ t := by
          refine Nat.mul_le_mul_right _ ?_
          rwa [← hCset_card]
      _ ≤ (Nat.choose s q *
            ((Finset.univ : Finset (Fin u)).filter (fun x => supp x ⊆ C)).card) *
            (4 * s) ^ t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hU_le)
      _ = Nat.choose s q *
            (((Finset.univ : Finset (Fin u)).filter (fun x => supp x ⊆ C)).card * (4 * s) ^ t) := by
          ring
  exact ⟨C, hCcard, Nat.le_of_mul_le_mul_left hmul_pos hchoose_pos⟩

end CellSampling

/-! ## Section 3: Information-Theoretic Contradiction & `Theorem 2` -/

section Theorem2LowerBound

private theorem choose_ge_div_pow_nat (M n : Nat) (hnM : n ≤ M) :
    M ^ n ≤ Nat.choose M n * n ^ n := by
  have hprod : M ^ n * n.factorial ≤ M.descFactorial n * n ^ n := by
    have haux : ∀ k : Nat, k ≤ M → k ≤ n → M ^ k * n.descFactorial k ≤ M.descFactorial k * n ^ k := by
      intro k hkM hkn
      induction k with
      | zero => simp
      | succ k ih =>
          rw [Nat.pow_succ, Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.pow_succ]
          have h1 : M ^ k * n.descFactorial k ≤ M.descFactorial k * n ^ k := ih (by omega) (by omega)
          have h2 : M * (n - k) ≤ (M - k) * n := by
            have : M * n - M * k = M * (n - k) := (Nat.mul_sub_left_distrib M n k).symm
            have : M * n - k * n = (M - k) * n := (Nat.mul_sub_right_distrib M k n).symm
            have hkm : k * n ≤ M * k := by
              calc k * n ≤ k * M := Nat.mul_le_mul_left k (by omega)
                _ = M * k := mul_comm k M
            omega
          calc
            M ^ k * M * ((n - k) * n.descFactorial k)
              = (M ^ k * n.descFactorial k) * (M * (n - k)) := by ring
            _ ≤ (M.descFactorial k * n ^ k) * ((M - k) * n) := Nat.mul_le_mul h1 h2
            _ = (M - k) * M.descFactorial k * (n ^ k * n) := by ring
    have hfinal := haux n hnM le_rfl
    simpa [Nat.descFactorial_self] using hfinal
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hprod
  have hpos : 0 < n.factorial := Nat.factorial_pos n
  have hmul : (M ^ n) * n.factorial ≤ (Nat.choose M n * n ^ n) * n.factorial := by
    calc
      (M ^ n) * n.factorial ≤ n.factorial * Nat.choose M n * n ^ n := hprod
      _ = (Nat.choose M n * n ^ n) * n.factorial := by ring
  exact Nat.le_of_mul_le_mul_right hmul hpos

private theorem resolved_cell_sample_card_bound {u n s w t q : Nat}
    (ds : NonAdaptCellProbeDS (BoundedSubset u n) (Fin u) Bool s (Fin (2 ^ w)) t
      (fun S x => decide (x ∈ S.val)))
    (C : Finset (Fin s)) (hC : C.card = q)
    (U : Finset (Fin u)) (hU : ∀ x ∈ U, (ds.query x).support ⊆ C)
    (_hnU : n ≤ U.card) :
    Nat.choose U.card n ≤ 2 ^ (q * w) := by
  classical
  let subsets : Finset (Finset (Fin u)) := Finset.powersetCard n U
  let restrict : Finset (Fin u) → ({ c : Fin s // c ∈ C } → Fin (2 ^ w)) := fun S c =>
    if h : S.card ≤ n then ds.encode ⟨S, h⟩ c.1 else ⟨0, Nat.two_pow_pos w⟩
  have hinj : Set.InjOn restrict (subsets : Set (Finset (Fin u))) := by
    intro S₁ h₁ S₂ h₂ heq
    have h₁mem := Finset.mem_powersetCard.mp h₁
    have h₂mem := Finset.mem_powersetCard.mp h₂
    have h₁card : S₁.card = n := h₁mem.2
    have h₂card : S₂.card = n := h₂mem.2
    by_contra hne
    have hnsub : ¬ (S₁ ⊆ S₂) := by
      intro hsub
      exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
    rcases Finset.not_subset.mp hnsub with ⟨x, hx₁, hx₂⟩
    have hxU : x ∈ U := h₁mem.1 hx₁
    have hsupp : (ds.query x).support ⊆ C := hU x hxU
    let bs₁ : BoundedSubset u n := ⟨S₁, le_of_eq h₁card⟩
    let bs₂ : BoundedSubset u n := ⟨S₂, le_of_eq h₂card⟩
    have hagree : ∀ c ∈ (ds.query x).support, ds.encode bs₁ c = ds.encode bs₂ c := by
      intro c hc
      have hcC : c ∈ C := hsupp hc
      have hce := congrFun heq ⟨c, hcC⟩
      simpa [restrict, le_of_eq h₁card, le_of_eq h₂card, bs₁, bs₂] using hce
    have heval := (ds.query x).eval_eq_of_agree hagree
    have hc1 := ds.correct bs₁ x
    have hc2 := ds.correct bs₂ x
    rw [heval, hc2] at hc1
    simp [bs₁, bs₂, hx₁, hx₂] at hc1
  have hcard_le : subsets.card ≤ Fintype.card ({ c : Fin s // c ∈ C } → Fin (2 ^ w)) := by
    calc
      subsets.card = (subsets.image restrict).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset ({ c : Fin s // c ∈ C } → Fin (2 ^ w))).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card ({ c : Fin s // c ∈ C } → Fin (2 ^ w)) := Finset.card_univ
  have hsub_card : subsets.card = Nat.choose U.card n := Finset.card_powersetCard n U
  have hmem_card : Fintype.card ({ c : Fin s // c ∈ C } → Fin (2 ^ w)) = 2 ^ (q * w) := by
    rw [Fintype.card_fun, Fintype.card_coe, hC, Fintype.card_fin, ← Nat.pow_mul, mul_comm w q]
  rw [← hsub_card, ← hmem_card]
  exact hcard_le

/-- **LPPPYZ24 Theorem 2 (Matching Deterministic Non-Adaptive Cell-Probe Lower Bound):**
For any deterministic non-adaptive cell-probe membership data structure storing `≤ n` keys from
`[u]` in `s` cells of `w ≥ 1` bits using `t` probes, under the repaired integer-floor parameters
`q = ⌊n * log₂(u / n) / (4 * w)⌋ ≥ 4` and `s * w ≥ 7 * n * log₂(u / n)`:
`t > (1 / 4) * min q (log₂(u / n) / log₂((s * w) / (n * log₂(u / n))))`. -/
theorem lpppyz24_theorem2_membership_lb {u n s w t : Nat}
    (hn : 1 ≤ n) (hnu : n ≤ u) (hw : 1 ≤ w)
    (ds : NonAdaptCellProbeDS (BoundedSubset u n) (Fin u) Bool s (Fin (2 ^ w)) t
      (fun S x => decide (x ∈ S.val)))
    (hsw : 7 * (n : ℝ) * Real.logb 2 ((u : ℝ) / (n : ℝ)) ≤ (s : ℝ) * (w : ℝ))
    (hq4 : 4 ≤ Nat.floor ((n : ℝ) * Real.logb 2 ((u : ℝ) / (n : ℝ)) / (4 * (w : ℝ)))) :
    let l := Real.logb 2 ((u : ℝ) / (n : ℝ))
    let q := Nat.floor ((n : ℝ) * l / (4 * (w : ℝ)))
    (1 / 4 : ℝ) * min (q : ℝ) (l / Real.logb 2 (((s : ℝ) * (w : ℝ)) / ((n : ℝ) * l))) < (t : ℝ) := by
  intro l q
  by_contra hle
  push Not at hle
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
  have hq_real4 : (4 : ℝ) ≤ (q : ℝ) := by
    change 4 ≤ q at hq4
    exact_mod_cast hq4
  have hq_le_div : (q : ℝ) ≤ (n : ℝ) * l / (4 * (w : ℝ)) :=
    Nat.floor_le (by
      have hun : (1 : ℝ) ≤ (u : ℝ) / (n : ℝ) := by rw [one_le_div hn_pos]; exact_mod_cast hnu
      have hl0 : 0 ≤ l := Real.logb_nonneg (by norm_num) hun
      positivity)
  have hl_pos : 0 < l := by
    have h1 : (4 : ℝ) * (4 * (w : ℝ)) ≤ (n : ℝ) * l := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (w : ℝ))).mp (le_trans hq_real4 hq_le_div)
      linarith
    have h2 : (0 : ℝ) < (n : ℝ) * l := by linarith
    exact (mul_pos_iff_of_pos_left hn_pos).mp h2
  have hun_gt_one : (1 : ℝ) < (u : ℝ) / (n : ℝ) := by
    by_contra hle1
    push Not at hle1
    have hun_pos : (0 : ℝ) < (u : ℝ) / (n : ℝ) := by
      have hu1 : 1 ≤ u := le_trans hn hnu
      positivity
    have hl_le0 : l ≤ 0 := Real.logb_nonpos (by norm_num) (le_of_lt hun_pos) hle1
    linarith
  have hsw_pos : (0 : ℝ) < (s : ℝ) * (w : ℝ) := by
    have : 0 < 7 * (n : ℝ) * l := by positivity
    linarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := by
    by_contra hs0
    push Not at hs0
    have : (s : ℝ) * (w : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs0 (le_of_lt hw_pos)
    linarith
  have hqs_real : 28 * (q : ℝ) ≤ (s : ℝ) := by
    have h1 : (q : ℝ) * (4 * (w : ℝ)) ≤ (n : ℝ) * l :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (w : ℝ))).mp hq_le_div
    have h2 : 28 * (q : ℝ) * (w : ℝ) ≤ (s : ℝ) * (w : ℝ) := by linarith
    exact le_of_mul_le_mul_right h2 hw_pos
  have hqs : q ≤ s := by
    have : (q : ℝ) ≤ (s : ℝ) := by linarith
    exact_mod_cast this
  have htq_real : 4 * (t : ℝ) ≤ (q : ℝ) := by
    have hmin := le_trans hle (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
    linarith
  have htq : 4 * t ≤ q := by exact_mod_cast htq_real
  -- Step 1: Cell-sampling averaging lemma produces `C` of size `q` resolving `U`.
  obtain ⟨C, hCcard, hU_count⟩ :=
    exists_resolved_cell_sample (fun x => (ds.query x).support)
      (fun x => (ds.query x).card_support_le) htq hqs
  let U : Finset (Fin u) := (Finset.univ : Finset (Fin u)).filter (fun x => (ds.query x).support ⊆ C)
  have hU_sub : ∀ x ∈ U, (ds.query x).support ⊆ C := fun x hx => (Finset.mem_filter.mp hx).2
  -- Step 2: Lower bound `|U| ≥ √(u * n)` from `q = ⌊n * l / (4w)⌋ ≥ 4` and `sw ≥ 7 * n * l`.
  have hq_floor_gt : (n : ℝ) * l / (5 * (w : ℝ)) ≤ (q : ℝ) := by
    have hlt : (n : ℝ) * l / (4 * (w : ℝ)) < (q : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1q : (1 : ℝ) ≤ (q : ℝ) / 4 := by linarith
    have h54 : (n : ℝ) * l / (4 * (w : ℝ)) ≤ (5 / 4 : ℝ) * (q : ℝ) := by linarith
    have h54' : (n : ℝ) * l ≤ 5 * (w : ℝ) * (q : ℝ) := by
      have h4w : (0 : ℝ) < 4 * (w : ℝ) := by positivity
      have := (div_le_iff₀ h4w).mp h54
      linarith
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 5 * (w : ℝ))).mpr (by linarith)
  let X : ℝ := ((s : ℝ) * (w : ℝ)) / ((n : ℝ) * l)
  have hX7 : (7 : ℝ) ≤ X := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) * l)]
    linarith
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.logb 2 X := by
    have hmono : Real.logb 2 2 ≤ Real.logb 2 X :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
    have hlog2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
    linarith
  have hinvX_sq : (1 / X) ^ 2 ≤ (3 * (q : ℝ)) / (4 * (s : ℝ)) := by
    have h320 : (1 / X) ^ 2 ≤ (3 / 20 : ℝ) * (1 / X) := by
      have hX7' : (1 / 7 : ℝ)⁻¹ ≤ X := by norm_num; exact hX7
      have hX17 : 1 / X ≤ (1 / 7 : ℝ) := by
        rw [one_div, inv_le_comm₀ hX_pos (by norm_num)]
        exact hX7'
      have hpos1X : 0 ≤ 1 / X := by positivity
      nlinarith
    have h1X_q : (3 / 20 : ℝ) * (1 / X) ≤ (3 * (q : ℝ)) / (4 * (s : ℝ)) := by
      have h1 : (3 / 20 : ℝ) * (1 / X) = (3 * ((n : ℝ) * l / (5 * (w : ℝ)))) / (4 * (s : ℝ)) := by
        simp only [X]
        field_simp [ne_of_gt hn_pos, ne_of_gt hl_pos, ne_of_gt hw_pos, ne_of_gt hs_pos]
        ring
      rw [h1]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq_floor_gt (by norm_num))
        (by positivity)
    exact le_trans h320 h1X_q
  have ht_log : 2 * (t : ℝ) ≤ l / (2 * Real.logb 2 X) := by
    have hmin : (t : ℝ) ≤ (1 / 4 : ℝ) * (l / Real.logb 2 X) :=
      le_trans hle (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
    calc
      2 * (t : ℝ) ≤ 2 * ((1 / 4 : ℝ) * (l / Real.logb 2 X)) := by linarith
      _ = l / (2 * Real.logb 2 X) := by ring
  have hpow_X : Real.sqrt ((n : ℝ) / (u : ℝ)) ≤ (1 / X) ^ (2 * t) := by
    have hX_rpow : X ^ (2 * (t : ℝ)) ≤ Real.sqrt ((u : ℝ) / (n : ℝ)) := by
      have h2t_le : (2 * (t : ℝ)) ≤ l / (2 * Real.logb 2 X) := ht_log
      have hbase2 : (2 : ℝ) ^ Real.logb 2 X = X := Real.rpow_logb (by norm_num) (by norm_num) hX_pos
      have hbase_un : (2 : ℝ) ^ l = (u : ℝ) / (n : ℝ) :=
        Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
      calc
        X ^ (2 * (t : ℝ))
          ≤ X ^ (l / (2 * Real.logb 2 X)) := Real.rpow_le_rpow_of_exponent_le (by linarith) h2t_le
        _ = ((2 : ℝ) ^ Real.logb 2 X) ^ (l / (2 * Real.logb 2 X)) := by rw [hbase2]
        _ = (2 : ℝ) ^ (Real.logb 2 X * (l / (2 * Real.logb 2 X))) := by
              rw [Real.rpow_mul (by norm_num)]
        _ = (2 : ℝ) ^ (l / 2) := by
              congr 1
              field_simp [ne_of_gt hlogX_pos]
        _ = ((2 : ℝ) ^ l) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_mul (by norm_num), div_eq_mul_one_div]
        _ = ((u : ℝ) / (n : ℝ)) ^ (1 / 2 : ℝ) := by rw [hbase_un]
        _ = Real.sqrt ((u : ℝ) / (n : ℝ)) := (Real.sqrt_eq_rpow _).symm
    have hX2t_pos : 0 < X ^ (2 * t) := by positivity
    have hX_rpow_nat : X ^ (2 * t) ≤ Real.sqrt ((u : ℝ) / (n : ℝ)) := by
      have : X ^ (2 * (t : ℝ)) = X ^ (2 * t) := by
        have h2t : (2 * (t : ℝ)) = ((2 * t : Nat) : ℝ) := by push_cast; ring
        rw [h2t, Real.rpow_natCast]
      linarith
    have hsqrt_inv : Real.sqrt ((n : ℝ) / (u : ℝ)) = (Real.sqrt ((u : ℝ) / (n : ℝ)))⁻¹ := by
      rw [← Real.sqrt_inv, inv_div]
    rw [hsqrt_inv, one_div, inv_pow, inv_le_inv₀ (by
      exact Real.sqrt_pos.mpr (by positivity)) hX2t_pos]
    exact hX_rpow_nat
  have hU_sqrt : Real.sqrt ((u : ℝ) * (n : ℝ)) ≤ (U.card : ℝ) := by
    have hU_q : (u : ℝ) * ((3 * (q : ℝ)) / (4 * (s : ℝ))) ^ t ≤ (U.card : ℝ) := by
      have hU_real : (u : ℝ) * (3 * (q : ℝ)) ^ t ≤ (U.card : ℝ) * (4 * (s : ℝ)) ^ t := by
        exact_mod_cast hU_count
      have hden_pos : (0 : ℝ) < (4 * (s : ℝ)) ^ t := by positivity
      calc
        (u : ℝ) * ((3 * (q : ℝ)) / (4 * (s : ℝ))) ^ t
          = ((u : ℝ) * (3 * (q : ℝ)) ^ t) / (4 * (s : ℝ)) ^ t := by rw [div_pow]; ring
        _ ≤ ((U.card : ℝ) * (4 * (s : ℝ)) ^ t) / (4 * (s : ℝ)) ^ t :=
            div_le_div_of_nonneg_right hU_real (le_of_lt hden_pos)
        _ = (U.card : ℝ) := mul_div_cancel_right₀ _ (ne_of_gt hden_pos)
    have hpow_cmp : (1 / X) ^ (2 * t) ≤ ((3 * (q : ℝ)) / (4 * (s : ℝ))) ^ t := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) hinvX_sq t
    have hsqrt_mul : Real.sqrt ((u : ℝ) * (n : ℝ)) = (u : ℝ) * Real.sqrt ((n : ℝ) / (u : ℝ)) := by
      have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (le_trans hn hnu)
      calc
        Real.sqrt ((u : ℝ) * (n : ℝ))
          = Real.sqrt ((u : ℝ) ^ 2 * ((n : ℝ) / (u : ℝ))) := by
              congr 1; field_simp [ne_of_gt hu_pos]
        _ = Real.sqrt ((u : ℝ) ^ 2) * Real.sqrt ((n : ℝ) / (u : ℝ)) := Real.sqrt_mul (by positivity) _
        _ = (u : ℝ) * Real.sqrt ((n : ℝ) / (u : ℝ)) := by rw [Real.sqrt_sq (le_of_lt hu_pos)]
    calc
      Real.sqrt ((u : ℝ) * (n : ℝ))
        = (u : ℝ) * Real.sqrt ((n : ℝ) / (u : ℝ)) := hsqrt_mul
      _ ≤ (u : ℝ) * (1 / X) ^ (2 * t) := mul_le_mul_of_nonneg_left hpow_X (by positivity)
      _ ≤ (u : ℝ) * ((3 * (q : ℝ)) / (4 * (s : ℝ))) ^ t :=
          mul_le_mul_of_nonneg_left hpow_cmp (by positivity)
      _ ≤ (U.card : ℝ) := hU_q
  -- Step 3: `n ≤ |U|` and `2 ^ (q * w) < Nat.choose |U| n ≤ 2 ^ (q * w)` contradiction.
  have hnU_real : (n : ℝ) ≤ (U.card : ℝ) := by
    have hnn : (n : ℝ) ≤ Real.sqrt ((u : ℝ) * (n : ℝ)) := by
      calc
        (n : ℝ) = Real.sqrt ((n : ℝ) * (n : ℝ)) := (Real.sqrt_mul_self (le_of_lt hn_pos)).symm
        _ ≤ Real.sqrt ((u : ℝ) * (n : ℝ)) := by
            refine Real.sqrt_le_sqrt ?_
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hnu) (le_of_lt hn_pos)
    exact le_trans hnn hU_sqrt
  have hnU : n ≤ U.card := by exact_mod_cast hnU_real
  have hchoose_upper : Nat.choose U.card n ≤ 2 ^ (q * w) :=
    resolved_cell_sample_card_bound ds C hCcard U hU_sub hnU
  have hchoose_lower : (2 : ℝ) ^ ((n : ℝ) * l / 2) ≤ (Nat.choose U.card n : ℝ) := by
    have hnat_c := choose_ge_div_pow_nat U.card n hnU
    have hq_c : (U.card : ℝ) ^ n ≤ (Nat.choose U.card n : ℝ) * (n : ℝ) ^ n := by
      exact_mod_cast hnat_c
    have hdiv_c : ((U.card : ℝ) / (n : ℝ)) ^ n ≤ (Nat.choose U.card n : ℝ) := by
      rw [div_pow]
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ n)).mpr hq_c
    have hsqrt_div : Real.sqrt ((u : ℝ) / (n : ℝ)) ≤ (U.card : ℝ) / (n : ℝ) := by
      have h1 : Real.sqrt ((u : ℝ) / (n : ℝ)) = Real.sqrt ((u : ℝ) * (n : ℝ)) / (n : ℝ) := by
        calc
          Real.sqrt ((u : ℝ) / (n : ℝ))
            = Real.sqrt (((u : ℝ) * (n : ℝ)) / (n : ℝ) ^ 2) := by
                congr 1; field_simp [ne_of_gt hn_pos]
          _ = Real.sqrt ((u : ℝ) * (n : ℝ)) / Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_div (by positivity) _
          _ = Real.sqrt ((u : ℝ) * (n : ℝ)) / (n : ℝ) := by rw [Real.sqrt_sq (le_of_lt hn_pos)]
      rw [h1]
      exact div_le_div_of_nonneg_right hU_sqrt (le_of_lt hn_pos)
    have hbase_un : (2 : ℝ) ^ l = (u : ℝ) / (n : ℝ) :=
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
    calc
      (2 : ℝ) ^ ((n : ℝ) * l / 2)
        = (2 : ℝ) ^ ((l * (1 / 2 : ℝ)) * (n : ℝ)) := by ring_nf
      _ = ((2 : ℝ) ^ (l * (1 / 2 : ℝ))) ^ (n : ℝ) := by rw [Real.rpow_mul (by norm_num)]
      _ = (((2 : ℝ) ^ l) ^ (1 / 2 : ℝ)) ^ (n : ℝ) := by rw [Real.rpow_mul (by norm_num)]
      _ = (Real.sqrt ((u : ℝ) / (n : ℝ))) ^ (n : ℝ) := by
            rw [hbase_un, Real.sqrt_eq_rpow]
      _ = (Real.sqrt ((u : ℝ) / (n : ℝ))) ^ n := Real.rpow_natCast _ _
      _ ≤ ((U.card : ℝ) / (n : ℝ)) ^ n := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_div n
      _ ≤ (Nat.choose U.card n : ℝ) := hdiv_c
  have hmem_lt : (2 ^ (q * w) : ℝ) < (2 : ℝ) ^ ((n : ℝ) * l / 2) := by
    have hqw_lt : ((q * w : Nat) : ℝ) < (n : ℝ) * l / 2 := by
      have h1 : (q : ℝ) * (w : ℝ) ≤ (n : ℝ) * l / 4 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (w : ℝ))).mp hq_le_div
        linarith
      have hnl_pos : 0 < (n : ℝ) * l := mul_pos hn_pos hl_pos
      push_cast
      linarith
    have h2eq : (2 ^ (q * w) : ℝ) = (2 : ℝ) ^ ((q * w : Nat) : ℝ) := by
      rw [Real.rpow_natCast]
    rw [h2eq]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hqw_lt
  have hcontra : (2 ^ (q * w) : ℝ) < (Nat.choose U.card n : ℝ) := lt_of_lt_of_le hmem_lt hchoose_lower
  have hupper_r : (Nat.choose U.card n : ℝ) ≤ (2 ^ (q * w) : ℝ) := by exact_mod_cast hchoose_upper
  linarith

/-- **LPPPYZ24 Theorem 2 (Dictionary Lower Bound Corollary):**
Any deterministic non-adaptive static dictionary storing `DictInput u n` in `s` cells of
`w ≥ 1` bits using `t` probes obeys the identical `Theorem 2` lower bound. -/
theorem lpppyz24_theorem2_dictionary_lb {u n s w t : Nat}
    (hn : 1 ≤ n) (hnu : n ≤ u) (hw : 1 ≤ w)
    (ds : NonAdaptCellProbeDS (DictInput u n) (Fin u) (Option (Fin u)) s (Fin (2 ^ w)) t dictTarget)
    (hsw : 7 * (n : ℝ) * Real.logb 2 ((u : ℝ) / (n : ℝ)) ≤ (s : ℝ) * (w : ℝ))
    (hq4 : 4 ≤ Nat.floor ((n : ℝ) * Real.logb 2 ((u : ℝ) / (n : ℝ)) / (4 * (w : ℝ)))) :
    let l := Real.logb 2 ((u : ℝ) / (n : ℝ))
    let q := Nat.floor ((n : ℝ) * l / (4 * (w : ℝ)))
    (1 / 4 : ℝ) * min (q : ℝ) (l / Real.logb 2 (((s : ℝ) * (w : ℝ)) / ((n : ℝ) * l))) < (t : ℝ) :=
  lpppyz24_theorem2_membership_lb hn hnu hw (dictDS_to_membershipDS ds) hsw hq4

end Theorem2LowerBound

end PNP.LPPPYZ24NonAdaptiveCellProbeLB
