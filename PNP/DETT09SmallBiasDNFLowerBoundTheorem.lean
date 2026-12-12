/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import PNP.NisanZuckermanExtractorCore
import PNP.GMRTV12PseudorandomRestrictCore
import PNP.HL25ProbablyUniformPRGCore
import PNP.Boppana97DNFInfluenceBoundCore
import PNP.LT21DNFCoverEncodingCore
import PNP.DETT09SmallBiasSandwichCore
import PNP.DETT09GeneralDNFFoolingTheorem

/-!
# Small-Bias Lower Bounds for Read-Once and General DNFs (`DETT09` Section 5 & Appendix A)

Zero-black-box formalization of Section 5 (`Theorems 5.1, 5.4, 5.9`, `Fact 5.2`, `Claims 5.3, 5.6`,
`Corollaries 5.7, 5.10`, `Lemma 5.8`) and `Appendix A` (`Claim A.1`) of Anindya De, Omid Etesami,
Luca Trevisan, and Madhur Tulsiani, *"Improved Pseudorandom Generators for Depth 2 Circuits"*,
*ECCC TR09-141* (`https://eccc.weizmann.ac.il/report/2009/141/`) / *RANDOM 2010*, LNCS 6302,
pp. 504–517 (`doi:10.1007/978-3-642-15369-3_38`):

1. **Inner-Product Small-Bias Read-Once DNF Lower Bound (`Theorem 5.1`, `Fact 5.2`, `Claim 5.3`,
   `[DETT09-E2]`):**
   - Exact Fourier spectrum of `IP₂` (`|f̂(S)| = 2 ^ (-k)` for every `S`), together with explicit
     `[DETT09-E2]` refutations of the omitted absolute value (`k = 1, S = {0, 1}` gives `-1/2 < 0`)
     and omitted `t ≡ 2 (mod 4)` condition (`k = 2, t = 4` gives `ip2 2 1⁴ = false`).
   - Exact bias `1 / (2 ^ k + 1) ≤ 2 ^ (-k)` of the uniform distribution `ip2ZeroDist k` on
     `{x : ip2 k x = false}` (`Claim 5.3`) and `Theorem 5.1` separating `ip2`-product blocks from
     uniform by `≥ 1/2` on the `m = 2 ^ (2 * k)` read-once Tribes DNF for every odd `k`.
2. **Constructive `d`-Wise Root-Bounded Lower Bound (`Theorem 5.4`, `Appendix A Claim A.1`,
   `Claim 5.6`, `Corollary 5.7`, `[DETT09-E3]`):**
   - Uniform monic degree-`d` polynomial root indicator over `GaloisField 2 k` (`|K| = m = 2 ^ k`)
     proving `≤ d` roots (`Polynomial.card_roots'`) and exact `d`-wise independent `Bernoulli(1/m)`
     marginals via Lagrange interpolation (`Lagrange.interpolate`) and regular additive fibers.
   - Exact closed-form character bias `|𝔼_D[χ_S]| = C(r - 1, d) / (m - 1) ^ r` (`Claim 5.6`) for
     every parity `S` hitting `r ≥ 1` blocks, yielding `≤ 1 / (m - 1) ^ (d + 1)` under the repaired
     `[DETT09-E3]` guard `d + 2 ≤ m` (with explicit `m = 2, d = 1` boundary refutation).
   - Inclusion-exclusion gap `≥ ((d + 1) / (d + 2)) * C(m, d + 1) / m ^ (d + 1)` on the read-once
     Tribes DNF (`Theorem 5.4` & `Corollary 5.7`), plus exact `𝔽₄, d = 1` witness (`81/256` vs
     bias `1/9`).
3. **Pure-Integer `MOD_3` Small-Bias Tightness (`Lemma 5.8`, `Theorem 5.9`, `Corollary 5.10`,
   `[DETT09-E4]`):**
   - Self-contained pure-`Int` 3-state induction proving `u₀ + u₁ + u₂ = 0` and
     `u₀² + u₁² + u₂² = 2 * 3 ^ (|S| - 1)` for `S ≠ ∅`, plus `(c₀ - c₁)² + (c₁ - c₂)² + (c₂ - c₀)² = 2`
     for `S = ∅` — with zero complex roots of unity and zero external black boxes.
   - Exact rational bias `(𝔼_{D_mod3}[χ_S])² ≤ (16 / 9) * (3 / 4) ^ n`,
     `|𝔼_{D_mod3}[χ_S]| ≤ (4 / 3) * (3 / 4) ^ (n / 2)` (`Lemma 5.8`), block-`MOD_3` DNF lower bound
     `≥ 4 ^ (-t)` (`Theorem 5.9`), and `ℓ = t` specialization matching `Theorem 4.2` up to `log log`
     (`Corollary 5.10`).
-/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PNP.DETT09SmallBiasDNFLowerBoundTheorem
open scoped BigOperators
open PNP.NisanZuckermanExtractorCore
open PNP.GMRTV12PseudorandomRestrictCore
open PNP.HL25ProbablyUniformPRGCore
open PNP.Boppana97DNFInfluenceBoundCore (Lit Term DNF)
open PNP.LT21DNFCoverEncodingCore (dnfHasRead)
open PNP.DETT09SmallBiasSandwichCore
open PNP.DETT09GeneralDNFFoolingTheorem
/-! ## Section 1: Inner-Product Lower Bound (`Theorem 5.1`, `Fact 5.2`, `Claim 5.3`, `[DETT09-E2]`) -/
section InnerProductLowerBound
private theorem probEvent_eq_expect_bool {α : Type} [Fintype α] (D : QDist α) (E : α → Bool) :
    probEvent D E = expect D (fun x => if E x = true then (1 : ℚ) else 0) :=
  Finset.sum_congr rfl fun x _ => by cases h : E x <;> simp [h]
private theorem abs_chi_eq_one {n : Nat} (S : Finset (Fin n)) (x : Fin n → Bool) :
    |chi S x| = 1 := by
  unfold chi; rw [Finset.abs_prod]
  exact Finset.prod_eq_one fun i _ => by cases x i <;> norm_num [boolSign]
private theorem sum_chi_eq_zero {n : Nat} {S : Finset (Fin n)} (hS : S ≠ ∅) :
    ∑ x : Fin n → Bool, chi S x = 0 := by
  have h0 := expect_unif_chi_mul S ∅
  simp only [chi_empty, mul_one, hS, ↓reduceIte] at h0
  unfold expect unifDist at h0; rw [← Finset.mul_sum] at h0
  exact (mul_eq_zero.mp h0).resolve_left (by simp [Fintype.card_pi, Fintype.card_bool])
private theorem list_prod_eq_finset_prod {α : Type} [DecidableEq α] (f : α → ℚ) :
    ∀ (l : List α), l.Nodup → (l.map f).prod = ∏ a ∈ l.toFinset, f a
  | [], _ => by simp
  | a :: l, hnd => by
      obtain ⟨ha, hl⟩ := List.nodup_cons.mp hnd
      rw [List.map_cons, List.prod_cons, List.toFinset_cons,
        Finset.prod_insert (by simpa using ha), list_prod_eq_finset_prod f l hl]
private theorem expect_finset_sum_rat {α ι : Type} [Fintype α]
    (D : QDist α) (s : Finset ι) (f : ι → α → ℚ) :
    expect D (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, expect D (f i) := by
  unfold expect; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
/-- Block-coordinate flattening index `(i, j) ↦ finProdFinEquiv (i, j)` in `Fin (m * t)`. -/
def blockIdx (m t : Nat) (i : Fin m) (j : Fin t) : Fin (m * t) := finProdFinEquiv (i, j)
/-- Bijection between `m` blocks of `t` bits and flat `(m * t)`-bit vectors. -/
def blockConcatEquiv (m t : Nat) : (Fin m → Fin t → Bool) ≃ (Fin (m * t) → Bool) :=
  (Equiv.curry (Fin m) (Fin t) Bool).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool))
private theorem blockConcatEquiv_apply (m t : Nat) (xs : Fin m → Fin t → Bool)
    (i : Fin m) (j : Fin t) : blockConcatEquiv m t xs (blockIdx m t i j) = xs i j := by
  simp [blockConcatEquiv, blockIdx]
/-- Block-`i` slice of a flat subset `S : Finset (Fin (m * t))`. -/
def blockSlice {m t : Nat} (S : Finset (Fin (m * t))) (i : Fin m) : Finset (Fin t) :=
  Finset.univ.filter (fun j : Fin t => blockIdx m t i j ∈ S)
private theorem chi_blockConcat {m t : Nat} (S : Finset (Fin (m * t))) (xs : Fin m → Fin t → Bool) :
    chi S (blockConcatEquiv m t xs) = ∏ i : Fin m, chi (blockSlice S i) (xs i) := by
  have h1 : chi S (blockConcatEquiv m t xs) =
      ∏ v : Fin (m * t), if v ∈ S then boolSign (blockConcatEquiv m t xs v) else 1 := by
    unfold chi
    rw [← Finset.prod_filter, show Finset.univ.filter (fun v : Fin (m * t) => v ∈ S) = S by ext; simp]
  rw [h1, ← Fintype.prod_equiv finProdFinEquiv
    (fun p : Fin m × Fin t => if blockIdx m t p.1 p.2 ∈ S then
      boolSign (blockConcatEquiv m t xs (blockIdx m t p.1 p.2)) else 1)
    (fun v : Fin (m * t) => if v ∈ S then boolSign (blockConcatEquiv m t xs v) else 1) (fun _ => rfl),
    Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold chi blockSlice; rw [← Finset.prod_filter]
  exact Finset.prod_congr rfl fun j _ => by rw [blockConcatEquiv_apply]
private theorem exists_nonempty_blockSlice {m t : Nat} {S : Finset (Fin (m * t))} (hS : S ≠ ∅) :
    ∃ i : Fin m, blockSlice S i ≠ ∅ := by
  obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hS
  obtain ⟨⟨i, j⟩, hij⟩ := finProdFinEquiv.bijective.2 v
  exact ⟨i, Finset.nonempty_iff_ne_empty.mp ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by change finProdFinEquiv (i, j) ∈ S; rw [hij]; exact hv⟩⟩⟩
private theorem mapDist_unif_equiv {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    [DecidableEq β] (e : α ≃ β) : mapDist e (unifDist α) = unifDist β := by
  ext y; unfold mapDist unifDist; dsimp only
  rw [Finset.sum_eq_single (e.symm y)]
  · simp [Fintype.card_congr e]
  · intro a _ hne; simp [show e a ≠ y from fun h => hne (by rw [← h, e.symm_apply_apply])]
  · intro h; exact absurd (Finset.mem_univ _) h
private theorem prod_le_one_of_nonneg_le_one {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℚ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have h0s : ∀ i ∈ s, 0 ≤ f i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
      have h1s : ∀ i ∈ s, f i ≤ 1 := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
      have hpa : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
      have h1a : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
      have hps : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg h0s
      have h1ps : ∏ i ∈ s, f i ≤ 1 := ih h0s h1s
      nlinarith
/-- `m` independent copies of a `t`-bit distribution `D₀`, flattened onto `Fin (m * t) → Bool`. -/
def blockProdDist (m t : Nat) (D₀ : QDist (Fin t → Bool)) : QDist (Fin (m * t) → Bool) :=
  mapDist (blockConcatEquiv m t) (prodSeqDist (Fin t → Bool) m (fun _ => D₀))
/-- Independent product of `m` copies of an `ε`-biased distribution (`0 ≤ ε ≤ 1`) remains `ε`-biased. -/
theorem blockProdDist_isEpsBiased {m t : Nat} {D₀ : QDist (Fin t → Bool)} {ε : ℚ}
    (hD : IsEpsBiased D₀ ε) (hε0 : 0 ≤ ε) : IsEpsBiased (blockProdDist m t D₀) ε := by
  intro S hS; unfold blockProdDist; rw [expect_mapDist]
  have hfn : (fun xs : Fin m → Fin t → Bool => chi S (blockConcatEquiv m t xs)) =
      fun xs => ∏ i : Fin m, chi (blockSlice S i) (xs i) := funext (chi_blockConcat S)
  rw [hfn, expect_prodSeqDist_prod, Finset.abs_prod]
  obtain ⟨i₀, hi₀⟩ := exists_nonempty_blockSlice hS
  have hle1 : ∀ i : Fin m, |expect D₀ (chi (blockSlice S i))| ≤ 1 := fun i => by
    have h1 := abs_expect_le_rat D₀ (chi (blockSlice S i))
    have h2 : expect D₀ (fun x => |chi (blockSlice S i) x|) = 1 := by
      simp_rw [abs_chi_eq_one]; exact expect_const_rat D₀ 1
    linarith
  have hprod_le : ∏ i ∈ Finset.univ.erase i₀, |expect D₀ (chi (blockSlice S i))| ≤ 1 :=
    prod_le_one_of_nonneg_le_one _ _ (fun _ _ => abs_nonneg _) (fun i _ => hle1 i)
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  exact (mul_le_mul (hD _ hi₀) hprod_le (Finset.prod_nonneg fun _ _ => abs_nonneg _) hε0).trans
    (le_of_eq (mul_one ε))
/-- Read-once Tribes DNF on `m * t` variables: `⋁_{i < m} ⋀_{j < t} x_{blockIdx i j}`. -/
def tribesDNF (m t : Nat) : DNF (m * t) :=
  (List.finRange m).map (fun i => (List.finRange t).map (fun j => Lit.mk (blockIdx m t i j) true))
/-- Syntactic properties of `tribesDNF m t`: `m` terms, width `t`, and read-once (`dnfHasRead _ 1`). -/
theorem tribesDNF_specs (m t : Nat) :
    (tribesDNF m t).length = m ∧ (tribesDNF m t).hasWidth t ∧
    (tribesDNF m t).hasVarWidth t ∧ dnfHasRead (tribesDNF m t) 1 := by
  have hlen : (tribesDNF m t).length = m := by simp [tribesDNF]
  have hw : (tribesDNF m t).hasWidth t := by
    intro T hT; simp only [tribesDNF, List.mem_map] at hT; obtain ⟨i, _, rfl⟩ := hT; simp
  have hvw : (tribesDNF m t).hasVarWidth t := fun T hT => by
    unfold Boppana97DNFInfluenceBoundCore.Term.vars
    exact (List.toFinset_card_le _).trans (by simp [hw T hT])
  have hro : dnfHasRead (tribesDNF m t) 1 := by
    intro v; unfold LT21DNFCoverEncodingCore.dnfVarRead
    obtain ⟨⟨i₀, j₀⟩, hij₀⟩ := finProdFinEquiv.bijective.2 v
    let mkT : Fin m → Term (m * t) := fun i =>
      (List.finRange t).map (fun j => Lit.mk (blockIdx m t i j) true)
    have hmem_iff : ∀ i : Fin m, (v ∈ (mkT i).vars) ↔ i = i₀ := by
      intro i; simp only [mkT, Boppana97DNFInfluenceBoundCore.Term.vars, List.mem_toFinset,
        List.mem_map, List.mem_finRange, true_and]
      constructor
      · rintro ⟨l, ⟨j, rfl⟩, rfl⟩
        have hpair : (i, j) = (i₀, j₀) := finProdFinEquiv.injective (by simpa [blockIdx] using hij₀.symm)
        exact congrArg Prod.fst hpair
      · rintro rfl; exact ⟨Lit.mk (blockIdx m t i j₀) true, ⟨j₀, rfl⟩, hij₀⟩
    let jIdx : Fin (tribesDNF m t).length := ⟨i₀.1, by rw [hlen]; exact i₀.isLt⟩
    have hsub : Finset.univ.filter (fun j : Fin (tribesDNF m t).length =>
        v ∈ ((tribesDNF m t).get j).vars) ⊆ {jIdx} := by
      intro j hj
      have hv := (Finset.mem_filter.mp hj).2
      have hget : (tribesDNF m t).get j = mkT ⟨j.1, by have := j.isLt; omega⟩ := by
        rw [List.get_eq_getElem]; simp [tribesDNF, mkT]
      rw [hget, hmem_iff] at hv
      have hval : j.1 = i₀.1 := congrArg Fin.val hv
      exact Finset.mem_singleton.mpr (Fin.ext hval)
    exact (Finset.card_le_card hsub).trans (by simp)
  exact ⟨hlen, hw, hvw, hro⟩
/-- Evaluation characterization of `tribesDNF m t` on block inputs. -/
theorem tribesDNF_eval_blockConcat (m t : Nat) (xs : Fin m → Fin t → Bool) :
    (tribesDNF m t).eval (blockConcatEquiv m t xs) = true ↔ ∃ i : Fin m, xs i = fun _ => true := by
  unfold Boppana97DNFInfluenceBoundCore.DNF.eval tribesDNF
  simp only [List.any_map, List.any_eq_true, List.mem_finRange, true_and, Function.comp_apply]
  refine ⟨fun ⟨i, hi⟩ => ⟨i, funext fun j => ?_⟩, fun ⟨i, hi⟩ => ⟨i, ?_⟩⟩
  · unfold Boppana97DNFInfluenceBoundCore.Term.eval at hi
    have hj := List.all_eq_true.mp hi (Lit.mk (blockIdx m t i j) true)
      (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
    simpa [Lit.eval, blockConcatEquiv_apply] using hj
  · unfold Boppana97DNFInfluenceBoundCore.Term.eval
    refine List.all_eq_true.mpr fun l hl => ?_
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl; simp [Lit.eval, blockConcatEquiv_apply, hi]
private theorem tribesDNF_compl_indicator_prod (m t : Nat) (xs : Fin m → Fin t → Bool) :
    (if ((!(tribesDNF m t).eval (blockConcatEquiv m t xs)) = true) then (1 : ℚ) else 0) =
      ∏ i : Fin m, if xs i = (fun _ => true) then (0 : ℚ) else 1 := by
  by_cases hex : ∃ i : Fin m, xs i = fun _ => true
  · obtain ⟨i₀, hi₀⟩ := hex
    rw [(tribesDNF_eval_blockConcat m t xs).mpr ⟨i₀, hi₀⟩]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    symm; exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  · have hfl : (tribesDNF m t).eval (blockConcatEquiv m t xs) = false := by
      cases h : (tribesDNF m t).eval (blockConcatEquiv m t xs)
      · rfl
      · exact absurd ((tribesDNF_eval_blockConcat m t xs).mp h) hex
    rw [hfl]; simp only [Bool.not_false, ↓reduceIte]
    symm; exact Finset.prod_eq_one fun i _ => by simp [show xs i ≠ fun _ => true from fun h => hex ⟨i, h⟩]
/-- Exact uniform acceptance probability of `tribesDNF m t`: `1 - (1 - (1/2)^t)^m`. -/
theorem probEvent_unif_tribesDNF (m t : Nat) :
    probEvent (unifDist (Fin (m * t) → Bool)) (tribesDNF m t).eval =
      1 - (1 - (1 / 2 : ℚ) ^ t) ^ m := by
  have hcompl : probEvent (unifDist (Fin (m * t) → Bool)) (fun x => !(tribesDNF m t).eval x) =
      (1 - (1 / 2 : ℚ) ^ t) ^ m := by
    have hunif : unifDist (Fin (m * t) → Bool) =
        mapDist (blockConcatEquiv m t)
          (prodSeqDist (Fin t → Bool) m (fun _ => unifDist (Fin t → Bool))) := by
      rw [prodSeqDist_unif, mapDist_unif_equiv]
    rw [hunif, probEvent_eq_expect_bool, expect_mapDist]
    simp_rw [tribesDNF_compl_indicator_prod]
    rw [expect_prodSeqDist_prod m (fun _ => unifDist (Fin t → Bool))
      (fun _ y => if y = (fun _ => true) then (0 : ℚ) else 1)]
    have hsingle : expect (unifDist (Fin t → Bool)) (fun y => if y = (fun _ => true) then (0 : ℚ) else 1) =
        1 - (1 / 2 : ℚ) ^ t := by
      have hrew : (fun y : Fin t → Bool => if y = (fun _ => true) then (0 : ℚ) else 1) =
          fun y => 1 - if y = (fun _ => true) then (1 : ℚ) else 0 := funext fun y => by split_ifs <;> ring
      rw [hrew, expect_sub_rat, expect_const_rat]; unfold expect unifDist
      rw [Finset.sum_eq_single (fun _ : Fin t => true)]
      · simp [Fintype.card_pi, Fintype.card_bool, one_div_pow]
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp [hsingle]
  linarith [probEvent_compl (unifDist (Fin (m * t) → Bool)) (tribesDNF m t).eval]
private theorem one_sub_inv_pow_le_half {m : Nat} (hm : 2 ≤ m) :
    (1 - (1 : ℚ) / (m : ℚ)) ^ m ≤ (1 : ℚ) / 2 := by
  have hmpos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
  have hm1pos : (0 : ℚ) < (m : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    linarith
  have hinv : (1 - (1 : ℚ) / (m : ℚ)) * (1 + (1 : ℚ) / ((m : ℚ) - 1)) = 1 := by
    field_simp [hmpos.ne', hm1pos.ne']; ring
  have hbern : 1 + (m : ℚ) * ((1 : ℚ) / ((m : ℚ) - 1)) ≤ (1 + (1 : ℚ) / ((m : ℚ) - 1)) ^ m := by
    have hnn1 : (0 : ℚ) ≤ (1 : ℚ) / ((m : ℚ) - 1) := div_nonneg zero_le_one hm1pos.le
    have h := one_add_mul_le_pow (a := (1 : ℚ) / ((m : ℚ) - 1)) (by linarith) m
    simpa [mul_comm] using h
  have hge2 : (2 : ℚ) ≤ (1 + (1 : ℚ) / ((m : ℚ) - 1)) ^ m := by
    have hfrac : (1 : ℚ) ≤ (m : ℚ) * ((1 : ℚ) / ((m : ℚ) - 1)) := by
      rw [mul_one_div, one_le_div hm1pos]; linarith
    linarith
  have hmul_eq : (1 - (1 : ℚ) / (m : ℚ)) ^ m * (1 + (1 : ℚ) / ((m : ℚ) - 1)) ^ m = 1 := by
    rw [← mul_pow, hinv, one_pow]
  have hnn : (0 : ℚ) ≤ (1 - (1 : ℚ) / (m : ℚ)) ^ m := pow_nonneg
    (by rw [sub_nonneg, div_le_one hmpos]; exact_mod_cast (by omega : 1 ≤ m)) m
  nlinarith
/-- Pairwise product bit `x_{2j} ∧ x_{2j+1}` for the `j`-th pair in `ip2`. -/
def ip2Pair (k : Nat) (x : Fin (2 * k) → Bool) (j : Fin k) : Bool :=
  x ⟨2 * j.1, by omega⟩ && x ⟨2 * j.1 + 1, by omega⟩
/-- Mod-2 inner product `IP₂(x) = ⨁_{j < k} (x_{2j} ∧ x_{2j+1})` on `2 * k` bits (`DETT09 Section 5`). -/
def ip2 (k : Nat) (x : Fin (2 * k) → Bool) : Bool :=
  (List.finRange k).foldr (fun j acc => xor (ip2Pair k x j) acc) false
private theorem boolSign_xor (a b : Bool) : boolSign (xor a b) = boolSign a * boolSign b := by
  cases a <;> cases b <;> norm_num [boolSign]
private theorem boolSign_foldr_xor {α : Type} (f : α → Bool) :
    ∀ l : List α, boolSign (l.foldr (fun a acc => xor (f a) acc) false) = (l.map (fun a => boolSign (f a))).prod
  | [] => by simp [boolSign]
  | a :: l => by simp [boolSign_xor, boolSign_foldr_xor f l]
private theorem boolSign_ip2_eq_prod (k : Nat) (x : Fin (2 * k) → Bool) :
    boolSign (ip2 k x) = ∏ j : Fin k, boolSign (ip2Pair k x j) := by
  unfold ip2; rw [boolSign_foldr_xor, list_prod_eq_finset_prod _ _ (List.nodup_finRange k)]
  have hfin : (List.finRange k).toFinset = (Finset.univ : Finset (Fin k)) := by ext j; simp
  rw [hfin]
/-- Exact sign of the `S`-th Fourier coefficient of `boolSign (ip2 k ·)`. -/
def ip2CoeffSign (k : Nat) (S : Finset (Fin (2 * k))) : ℚ :=
  ∏ j : Fin k, if (⟨2 * j.1, by omega⟩ : Fin (2 * k)) ∈ S ∧
      (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * k)) ∈ S then (-1 : ℚ) else 1
private def pairBitEquiv (k : Nat) : (Fin k → Bool × Bool) ≃ (Fin (2 * k) → Bool) where
  toFun p i := if i.1 % 2 = 0 then (p ⟨i.1 / 2, by omega⟩).1 else (p ⟨i.1 / 2, by omega⟩).2
  invFun x j := (x ⟨2 * j.1, by omega⟩, x ⟨2 * j.1 + 1, by omega⟩)
  left_inv p := by
    funext j; ext
    · simp only [Nat.mul_mod_right, ↓reduceIte]
      exact congrArg (fun u => (p u).1) (Fin.ext (by dsimp only; omega))
    · have hm : (2 * j.1 + 1) % 2 ≠ 0 := by omega
      simp only [hm, ↓reduceIte]
      exact congrArg (fun u => (p u).2) (Fin.ext (by dsimp only; omega))
  right_inv x := by
    funext i; dsimp only
    by_cases h : i.1 % 2 = 0
    · simp only [h, ↓reduceIte]; congr 1; apply Fin.ext; dsimp only; omega
    · simp only [h, ↓reduceIte]; congr 1; apply Fin.ext; dsimp only; omega
private theorem pairBitEquiv_even (k : Nat) (p : Fin k → Bool × Bool) (j : Fin k) :
    pairBitEquiv k p ⟨2 * j.1, by omega⟩ = (p j).1 := by
  simp only [pairBitEquiv, Equiv.coe_fn_mk, Nat.mul_mod_right, ↓reduceIte]
  exact congrArg (fun u => (p u).1) (Fin.ext (by dsimp only; omega))
private theorem pairBitEquiv_odd (k : Nat) (p : Fin k → Bool × Bool) (j : Fin k) :
    pairBitEquiv k p ⟨2 * j.1 + 1, by omega⟩ = (p j).2 := by
  have hm : (2 * j.1 + 1) % 2 ≠ 0 := by omega
  simp only [pairBitEquiv, Equiv.coe_fn_mk, hm, ↓reduceIte]
  exact congrArg (fun u => (p u).2) (Fin.ext (by dsimp only; omega))
private theorem chi_pairBitEquiv {k : Nat} (S : Finset (Fin (2 * k))) (p : Fin k → Bool × Bool) :
    chi S (pairBitEquiv k p) =
      ∏ j : Fin k,
        (if (⟨2 * j.1, by omega⟩ : Fin (2 * k)) ∈ S then boolSign (p j).1 else 1) *
        (if (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * k)) ∈ S then boolSign (p j).2 else 1) := by
  have h1 : chi S (pairBitEquiv k p) =
      ∏ i : Fin (2 * k), if i ∈ S then boolSign (pairBitEquiv k p i) else 1 := by
    unfold chi
    rw [← Finset.prod_filter, show Finset.univ.filter (fun i : Fin (2 * k) => i ∈ S) = S by ext; simp]
  rw [h1]
  let idxE : (Fin k × Fin 2) ≃ Fin (2 * k) :=
    { toFun := fun ⟨j, b⟩ => ⟨2 * j.1 + b.1, by omega⟩
      invFun := fun i => (⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, by omega⟩)
      left_inv := fun ⟨j, b⟩ => by ext <;> dsimp only <;> have := b.isLt <;> omega
      right_inv := fun i => by apply Fin.ext; dsimp only; omega }
  rw [← Fintype.prod_equiv idxE
    (fun q => if idxE q ∈ S then boolSign (pairBitEquiv k p (idxE q)) else 1)
    (fun i => if i ∈ S then boolSign (pairBitEquiv k p i) else 1) (fun _ => rfl),
    Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fin.prod_univ_two]
  have h0 : idxE (j, 0) = ⟨2 * j.1, by omega⟩ := by apply Fin.ext; simp [idxE]
  have h1' : idxE (j, 1) = ⟨2 * j.1 + 1, by omega⟩ := by apply Fin.ext; simp [idxE]
  rw [h0, h1', pairBitEquiv_even, pairBitEquiv_odd]
/-- **DETT09 Fact 5.2 (Exact Signed Fourier Spectrum of `IP₂`):**
Every Fourier coefficient of `boolSign (ip2 k ·)` equals `ip2CoeffSign k S * (1/2) ^ k`, hence has
exact absolute value `(1 / 2) ^ k`. -/
theorem fact5_2_ip2_fourier_exact (k : Nat) (S : Finset (Fin (2 * k))) :
    fourierCoeff (fun x => boolSign (ip2 k x)) S = ip2CoeffSign k S * ((1 : ℚ) / 2) ^ k ∧
    |fourierCoeff (fun x => boolSign (ip2 k x)) S| = ((1 : ℚ) / 2) ^ k := by
  have hcoeff : fourierCoeff (fun x => boolSign (ip2 k x)) S = ip2CoeffSign k S * ((1 : ℚ) / 2) ^ k := by
    unfold fourierCoeff expect unifDist
    have hcard : (Fintype.card (Fin (2 * k) → Bool) : ℚ) = (4 : ℚ) ^ k := by
      simp [Fintype.card_pi, Fintype.card_bool, pow_mul]
    rw [← Finset.mul_sum, hcard, ← Fintype.sum_equiv (pairBitEquiv k)
      (fun p => boolSign (ip2 k (pairBitEquiv k p)) * chi S (pairBitEquiv k p))
      (fun x => boolSign (ip2 k x) * chi S x) (fun _ => rfl)]
    let fPair (j : Fin k) (ab : Bool × Bool) : ℚ :=
      boolSign (ab.1 && ab.2) *
        ((if (⟨2 * j.1, by omega⟩ : Fin (2 * k)) ∈ S then boolSign ab.1 else 1) *
         (if (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * k)) ∈ S then boolSign ab.2 else 1))
    have hfac : ∀ p : Fin k → Bool × Bool,
        boolSign (ip2 k (pairBitEquiv k p)) * chi S (pairBitEquiv k p) =
          ∏ j : Fin k, fPair j (p j) := fun p => by
      rw [boolSign_ip2_eq_prod, chi_pairBitEquiv, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => by simp [fPair, ip2Pair, pairBitEquiv_even, pairBitEquiv_odd]
    simp_rw [hfac]; rw [← Fintype.prod_sum fPair]
    have hpair : ∀ j : Fin k, ∑ ab : Bool × Bool, fPair j ab =
        2 * (if (⟨2 * j.1, by omega⟩ : Fin (2 * k)) ∈ S ∧
            (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * k)) ∈ S then (-1 : ℚ) else 1) := fun j => by
      rw [Fintype.sum_prod_type]; unfold fPair
      by_cases h0 : (⟨2 * j.1, by omega⟩ : Fin (2 * k)) ∈ S <;>
        by_cases h1 : (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * k)) ∈ S <;>
        simp [h0, h1, boolSign] <;> norm_num
    simp_rw [hpair, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    unfold ip2CoeffSign
    have h4 : ((4 : ℚ) ^ k)⁻¹ * (2 : ℚ) ^ k = ((1 : ℚ) / 2) ^ k := by
      rw [show (4 : ℚ) ^ k = (2 : ℚ) ^ k * (2 : ℚ) ^ k by rw [← mul_pow]; norm_num, one_div_pow]
      field_simp
    rw [← mul_assoc, h4, mul_comm]
  have habs_sign : |ip2CoeffSign k S| = 1 := by
    unfold ip2CoeffSign; rw [Finset.abs_prod]
    exact Finset.prod_eq_one fun _ _ => by split_ifs <;> norm_num
  refine ⟨hcoeff, ?_⟩
  rw [hcoeff, abs_mul, habs_sign, one_mul, abs_of_nonneg (by positivity)]
/-- **`[DETT09-E2]` Refutations of Omitted Absolute Value in `Fact 5.2` and Omitted `t ≡ 2 (mod 4)`
in `Theorem 5.1`:**
1. At `k = 1, S = {0, 1}`: `fourierCoeff (boolSign ∘ ip2 1) {0, 1} = -1 / 2 < 0`.
2. At `k = 2` (`t = 4`): `ip2 2 (fun _ => true) = false` (`1⁴` lies in `{ip2 = false}`). -/
theorem dett09_e2_fact5_2_and_t4_refutation :
    fourierCoeff (fun x => boolSign (ip2 1 x)) Finset.univ = -(1 : ℚ) / 2 ∧
    ip2 2 (fun _ => true) = false := by
  refine ⟨?_, by decide⟩
  rw [(fact5_2_ip2_fourier_exact 1 Finset.univ).1]; unfold ip2CoeffSign; simp; norm_num
/-- On the all-ones input, `ip2 k (fun _ => true) = true` whenever `k` is odd (`t = 2k ≡ 2 mod 4`). -/
theorem ip2_allOnes_of_odd {k : Nat} (hk : k % 2 = 1) : ip2 k (fun _ => true) = true := by
  have hsign : boolSign (ip2 k (fun _ => true)) = -1 := by
    rw [boolSign_ip2_eq_prod]
    have h1 : ∀ j : Fin k, boolSign (ip2Pair k (fun _ => true) j) = -1 := fun _ => by simp [ip2Pair, boolSign]
    simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (Nat.odd_iff.mpr hk).neg_one_pow
  cases h : ip2 k (fun _ => true)
  · rw [h] at hsign; simp [boolSign] at hsign; norm_num at hsign
  · rfl
/-- Exact cardinality of `{x ∈ {0,1}^{2k} : ip2 k x = false}` satisfies `2 * |Z| = 2^k * (2^k + 1)`. -/
theorem ip2_zero_set_card (k : Nat) :
    2 * (Finset.univ.filter (fun x : Fin (2 * k) → Bool => ip2 k x = false)).card =
      2 ^ k * (2 ^ k + 1) := by
  have hsum : ∑ x : Fin (2 * k) → Bool, boolSign (ip2 k x) = (2 : ℚ) ^ k := by
    have hf := (fact5_2_ip2_fourier_exact k ∅).1
    have hsign0 : ip2CoeffSign k ∅ = 1 := by unfold ip2CoeffSign; simp
    rw [hsign0, one_mul] at hf; unfold fourierCoeff expect unifDist at hf
    have hcard : (Fintype.card (Fin (2 * k) → Bool) : ℚ) = (4 : ℚ) ^ k := by
      simp [Fintype.card_pi, Fintype.card_bool, pow_mul]
    simp only [chi_empty, mul_one, ← Finset.mul_sum, hcard] at hf
    have h4 : (4 : ℚ) ^ k = (2 : ℚ) ^ k * (2 : ℚ) ^ k := by rw [← mul_pow]; norm_num
    rw [one_div_pow] at hf
    calc ∑ x : Fin (2 * k) → Bool, boolSign (ip2 k x)
        = (4 : ℚ) ^ k * (((4 : ℚ) ^ k)⁻¹ * ∑ x : Fin (2 * k) → Bool, boolSign (ip2 k x)) := by field_simp
      _ = (4 : ℚ) ^ k * ((2 : ℚ) ^ k)⁻¹ := by rw [hf, one_div]
      _ = (2 : ℚ) ^ k := by rw [h4]; field_simp
  have hsplit : ∑ x : Fin (2 * k) → Bool, boolSign (ip2 k x) =
      2 * ((Finset.univ.filter (fun x : Fin (2 * k) → Bool => ip2 k x = false)).card : ℚ) -
        (2 : ℚ) ^ (2 * k) := by
    have hrew : ∀ x : Fin (2 * k) → Bool,
        boolSign (ip2 k x) = 2 * (if ip2 k x = false then (1 : ℚ) else 0) - 1 := fun x => by
      cases ip2 k x <;> norm_num [boolSign]
    simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
    simp [Fintype.card_pi, Fintype.card_bool]
  have hq : 2 * ((Finset.univ.filter (fun x : Fin (2 * k) → Bool => ip2 k x = false)).card : ℚ) =
      (2 : ℚ) ^ k * ((2 : ℚ) ^ k + 1) := by
    have hpow : (2 : ℚ) ^ (2 * k) = (2 : ℚ) ^ k * (2 : ℚ) ^ k := by rw [two_mul, pow_add]
    linarith
  exact_mod_cast hq
/-- Uniform distribution on `{x ∈ {0,1}^{2k} : ip2 k x = false}` (`DETT09 Claim 5.3`). -/
def ip2ZeroDist (k : Nat) : QDist (Fin (2 * k) → Bool) where
  p x := if ip2 k x = false then
    (((Finset.univ.filter (fun y : Fin (2 * k) → Bool => ip2 k y = false)).card : ℚ))⁻¹ else 0
  nonneg x := by split_ifs <;> positivity
  sum_one := by
    have hpos : 0 < (Finset.univ.filter (fun y : Fin (2 * k) → Bool => ip2 k y = false)).card := by
      have h := ip2_zero_set_card k
      have h2 : 0 < 2 ^ k * (2 ^ k + 1) := by positivity
      omega
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hne : ((Finset.univ.filter (fun y : Fin (2 * k) → Bool => ip2 k y = false)).card : ℚ) ≠ 0 := by
      exact_mod_cast hpos.ne'
    field_simp [hne]
/-- **DETT09 Claim 5.3 (Exact Bias of `ip2ZeroDist k`):**
For every nonempty parity `S`, `|expect (ip2ZeroDist k) (chi S)| = 1 / (2 ^ k + 1) ≤ 1 / 2 ^ k`,
so `ip2ZeroDist k` is `1 / (2 ^ k + 1)`-biased (and `1 / 2 ^ k`-biased). -/
theorem claim5_3_ip2ZeroDist_isEpsBiased (k : Nat) :
    (∀ S : Finset (Fin (2 * k)), S ≠ ∅ →
      |expect (ip2ZeroDist k) (chi S)| = (1 : ℚ) / ((2 : ℚ) ^ k + 1)) ∧
    IsEpsBiased (ip2ZeroDist k) ((1 : ℚ) / ((2 : ℚ) ^ k + 1)) ∧
    IsEpsBiased (ip2ZeroDist k) ((1 : ℚ) / (2 : ℚ) ^ k) := by
  have hexact : ∀ S : Finset (Fin (2 * k)), S ≠ ∅ →
      |expect (ip2ZeroDist k) (chi S)| = (1 : ℚ) / ((2 : ℚ) ^ k + 1) := by
    intro S hS
    let Z := Finset.univ.filter (fun x : Fin (2 * k) → Bool => ip2 k x = false)
    have hZcard : (Z.card : ℚ) = (2 : ℚ) ^ k * ((2 : ℚ) ^ k + 1) / 2 := by
      have h : (2 * Z.card : ℚ) = (2 : ℚ) ^ k * ((2 : ℚ) ^ k + 1) := by
        exact_mod_cast ip2_zero_set_card k
      linarith
    have hsumZ : ∑ x ∈ Z, chi S x = (2 : ℚ) ^ (2 * k) * fourierCoeff (fun x => boolSign (ip2 k x)) S / 2 := by
      have hind : ∀ x : Fin (2 * k) → Bool,
          (if ip2 k x = false then chi S x else 0) =
            ((1 : ℚ) / 2) * chi S x + ((1 : ℚ) / 2) * (boolSign (ip2 k x) * chi S x) := fun x => by
        cases ip2 k x
        · simp [boolSign]; ring
        · simp [boolSign]
      rw [show ∑ x ∈ Z, chi S x = ∑ x : Fin (2 * k) → Bool, if ip2 k x = false then chi S x else 0 by
        rw [Finset.sum_filter]]
      simp_rw [hind, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hfc : ∑ x : Fin (2 * k) → Bool, boolSign (ip2 k x) * chi S x =
          (2 : ℚ) ^ (2 * k) * fourierCoeff (fun x => boolSign (ip2 k x)) S := by
        unfold fourierCoeff expect unifDist
        have hcard : (Fintype.card (Fin (2 * k) → Bool) : ℚ) = (2 : ℚ) ^ (2 * k) := by
          simp [Fintype.card_pi, Fintype.card_bool]
        rw [← Finset.mul_sum, hcard]; field_simp
      rw [sum_chi_eq_zero hS, hfc]; ring
    have hexp : expect (ip2ZeroDist k) (chi S) = ((Z.card : ℚ))⁻¹ * ∑ x ∈ Z, chi S x := by
      unfold expect ip2ZeroDist; dsimp only [Z]
      rw [Finset.mul_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    rw [hexp, hsumZ, abs_mul, abs_of_nonneg (by positivity), abs_div, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ (2 * k)),
      abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 2), (fact5_2_ip2_fourier_exact k S).2, hZcard]
    have hpow : (2 : ℚ) ^ (2 * k) = (2 : ℚ) ^ k * (2 : ℚ) ^ k := by rw [two_mul, pow_add]
    rw [hpow, one_div_pow]; field_simp
  refine ⟨hexact, fun S hS => le_of_eq (hexact S hS), fun S hS => ?_⟩
  rw [hexact S hS]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
/-- **DETT09 Theorem 5.1 (Read-Once DNF Small-Bias Lower Bound `ε = Ω(1 / √m)`):**
For every odd `k` (`t = 2 * k ≡ 2 (mod 4)`, `m = 2 ^ t`), the `m`-block product distribution
`D := blockProdDist m t (ip2ZeroDist k)` is `1 / (2 ^ k + 1)`-biased (hence `1 / √m`-biased since
`(2 ^ k) ^ 2 = m`), yet on the `m`-term width-`t` read-once Tribes DNF `F := tribesDNF m t`,
`probEvent D F.eval = 0` while `probEvent U F.eval ≥ 1 / 2`. -/
theorem dett09_thm5_1_readOnce_dnf_lb (k : Nat) (hk : k % 2 = 1) :
    let t := 2 * k
    let m := 2 ^ t
    let D := blockProdDist m t (ip2ZeroDist k)
    let F := tribesDNF m t
    m = (2 ^ k) ^ 2 ∧ F.length = m ∧ F.hasWidth t ∧ dnfHasRead F 1 ∧
    IsEpsBiased D ((1 : ℚ) / ((2 : ℚ) ^ k + 1)) ∧ IsEpsBiased D ((1 : ℚ) / (2 : ℚ) ^ k) ∧
    probEvent D F.eval = 0 ∧ (1 : ℚ) / 2 ≤ probEvent (unifDist (Fin (m * t) → Bool)) F.eval ∧
    (1 : ℚ) / 2 ≤ |probEvent D F.eval - probEvent (unifDist (Fin (m * t) → Bool)) F.eval| := by
  intro t m D F
  have hm_sq : m = (2 ^ k) ^ 2 := by dsimp [m, t]; rw [mul_comm, pow_mul]
  have hspecs := tribesDNF_specs m t
  have hbias1 : IsEpsBiased D ((1 : ℚ) / ((2 : ℚ) ^ k + 1)) :=
    blockProdDist_isEpsBiased (claim5_3_ip2ZeroDist_isEpsBiased k).2.1 (by positivity)
  have hbias2 : IsEpsBiased D ((1 : ℚ) / (2 : ℚ) ^ k) := fun S hS =>
    (hbias1 S hS).trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith))
  have hD_zero : probEvent D F.eval = 0 := by
    have hcompl : probEvent D (fun x => !F.eval x) = 1 := by
      rw [probEvent_eq_expect_bool]; unfold D F blockProdDist; rw [expect_mapDist]
      simp_rw [tribesDNF_compl_indicator_prod]
      rw [expect_prodSeqDist_prod m (fun _ => ip2ZeroDist k)
        (fun _ x => if x = (fun _ => true) then (0 : ℚ) else 1)]
      have hsingle : expect (ip2ZeroDist k) (fun x => if x = (fun _ => true) then (0 : ℚ) else 1) = 1 := by
        unfold expect ip2ZeroDist; dsimp only
        have hrew : ∀ x : Fin (2 * k) → Bool,
            (if ip2 k x = false then
              (((Finset.univ.filter (fun y : Fin (2 * k) → Bool => ip2 k y = false)).card : ℚ))⁻¹ else 0) *
              (if x = fun _ => true then (0 : ℚ) else 1) =
            if ip2 k x = false then
              (((Finset.univ.filter (fun y : Fin (2 * k) → Bool => ip2 k y = false)).card : ℚ))⁻¹ else 0 := fun x => by
          by_cases hx : x = fun _ => true
          · subst hx; simp [ip2_allOnes_of_odd hk]
          · simp [hx]
        simp_rw [hrew]; exact (ip2ZeroDist k).sum_one
      simp [hsingle]
    linarith [probEvent_compl D F.eval]
  have hU_ge : (1 : ℚ) / 2 ≤ probEvent (unifDist (Fin (m * t) → Bool)) F.eval := by
    rw [probEvent_unif_tribesDNF]
    have hm2 : 2 ≤ m := by
      have ht2 : 2 ≤ t := by dsimp [t]; omega
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hpow : ((1 : ℚ) / 2) ^ t = (1 : ℚ) / (m : ℚ) := by dsimp [m]; rw [one_div_pow]; push_cast; rfl
    rw [hpow]; linarith [one_sub_inv_pow_le_half hm2]
  refine ⟨hm_sq, hspecs.1, hspecs.2.1, hspecs.2.2.2, hbias1, hbias2, hD_zero, hU_ge, ?_⟩
  rw [hD_zero, zero_sub, abs_neg, abs_of_nonneg (by linarith)]; exact hU_ge
end InnerProductLowerBound
/-! ## Section 2: `d`-Wise Root-Bounded Lower Bound (`Theorem 5.4`, `Appendix A`, `[DETT09-E3]`) -/
section MonicPolyRootLowerBound
/-- Mixture distribution `∑_a D_outer(a) * D_inner(a)` on finite types. -/
def mixDist {α β : Type} [Fintype α] [Fintype β] (Do : QDist α) (Di : α → QDist β) : QDist β where
  p y := ∑ a : α, Do.p a * (Di a).p y
  nonneg y := Finset.sum_nonneg fun a _ => mul_nonneg (Do.nonneg a) ((Di a).nonneg y)
  sum_one := by
    rw [Finset.sum_comm]
    have h1 : ∀ a : α, ∑ y : β, Do.p a * (Di a).p y = Do.p a := fun a => by
      rw [← Finset.mul_sum, (Di a).sum_one, mul_one]
    simp_rw [h1]; exact Do.sum_one
/-- Tower law for expectations under `mixDist`. -/
theorem expect_mixDist {α β : Type} [Fintype α] [Fintype β]
    (Do : QDist α) (Di : α → QDist β) (f : β → ℚ) :
    expect (mixDist Do Di) f = expect Do (fun a => expect (Di a) f) := by
  unfold expect mixDist; dsimp only; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
/-- Monic degree-`d` polynomial `X ^ d + ∑_{j < d} a_j X ^ j` over a field `K`. -/
noncomputable def monicPolyK {K : Type} [Field K] {d : Nat} (a : Fin d → K) : Polynomial K :=
  Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (a j) * Polynomial.X ^ j.1
private theorem monicPolyK_monic_and_deg {K : Type} [Field K] {d : Nat} (a : Fin d → K) :
    (monicPolyK a).Monic ∧ (monicPolyK a).natDegree = d ∧ monicPolyK a ≠ 0 := by
  have hlt : (∑ j : Fin d, Polynomial.C (a j) * Polynomial.X ^ j.1).degree <
      (Polynomial.X ^ d : Polynomial K).degree := by
    rw [Polynomial.degree_X_pow, Polynomial.degree_lt_iff_coeff_zero]
    intro k hk; rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega : k ≠ j.1), mul_zero]
  have hmon : (monicPolyK a).Monic := (Polynomial.monic_X_pow d).add_of_left hlt
  have hdeg : (monicPolyK a).natDegree = d := by
    unfold monicPolyK; rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_X_pow]
  exact ⟨hmon, hdeg, hmon.ne_zero⟩
/-- Root indicator `Y_a(i) = [monicPolyK a (enum i) = 0]` for a finite field enumeration `enum`. -/
noncomputable def polyRootInd {K : Type} [Field K] [DecidableEq K] {m d : Nat}
    (enum : Fin m ≃ K) (a : Fin d → K) (i : Fin m) : Bool :=
  decide ((monicPolyK a).eval (enum i) = 0)
/-- **`DETT09 Appendix A Claim A.1` (Constructive Monic Polynomial Root Distribution):**
Over ANY finite field `K` (`|K| = m`, bijection `enum : Fin m ≃ K`), sampling uniform `a : Fin d → K`
gives binary root indicators `Y_a(i) = [P_a(enum i) = 0]` satisfying:
1. `∑_i Y_a(i) ≤ d` deterministically (`Polynomial.card_roots'`), and
2. For every `T : Finset (Fin m)` with `T.card ≤ d`, `𝔼_a[∏_{i ∈ T} Y_a(i)] = (1 / m) ^ |T|`. -/
theorem claimA_1_monicPolyRootDist {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {m d : Nat} (enum : Fin m ≃ K) (hm : 1 ≤ m) :
    (∀ a : Fin d → K, (Finset.univ.filter (fun i : Fin m => polyRootInd enum a i = true)).card ≤ d) ∧
    (∀ T : Finset (Fin m), T.card ≤ d →
      expect (unifDist (Fin d → K))
        (fun a => ∏ i ∈ T, if polyRootInd enum a i then (1 : ℚ) else 0) =
        ((1 : ℚ) / (m : ℚ)) ^ T.card) := by
  have hcardK : Fintype.card K = m := by rw [← Fintype.card_congr enum, Fintype.card_fin]
  have : Nonempty K := Fintype.card_pos_iff.mp (by omega)
  constructor
  · intro a; obtain ⟨_, hdeg, hne⟩ := monicPolyK_monic_and_deg a
    let S := Finset.univ.filter (fun i : Fin m => polyRootInd enum a i = true)
    have hsub : S.image enum ⊆ (monicPolyK a).roots.toFinset := by
      intro z hz; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr
        (of_decide_eq_true (Finset.mem_filter.mp hi).2))
    calc S.card = (S.image enum).card := (Finset.card_image_of_injective S enum.injective).symm
      _ ≤ (monicPolyK a).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ (monicPolyK a).roots.card := Multiset.toFinset_card_le _
      _ ≤ (monicPolyK a).natDegree := Polynomial.card_roots' _
      _ = d := hdeg
  · intro T hTd
    let ev : (Fin d → K) → (T → K) := fun a i => ∑ j : Fin d, a j * (enum i.1) ^ j.1
    have hev_add : ∀ a b : Fin d → K, ev (a + b) = ev a + ev b := fun a b => by
      funext i; simp only [ev, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    have hev_surj : Function.Surjective ev := by
      intro w
      by_cases hT : T = ∅
      · refine ⟨0, funext fun i => absurd i.2 (by simp [hT])⟩
      · let Q : Polynomial K := Lagrange.interpolate T (fun i => enum i)
          (fun i => if h : i ∈ T then w ⟨i, h⟩ else 0)
        have hdegQ : Q.degree < (d : WithBot ℕ) :=
          (Lagrange.degree_interpolate_lt _ (enum.injective.injOn)).trans_le (WithBot.coe_le_coe.mpr hTd)
        refine ⟨fun j => Q.coeff j.1, funext fun i => ?_⟩
        have hQeval : Q.eval (enum i.1) = w i := by
          have h1 := Lagrange.eval_interpolate_at_node
            (fun j => if h : j ∈ T then w ⟨j, h⟩ else 0) (enum.injective.injOn) i.2
          simpa [Q, i.2] using h1
        rw [← hQeval]
        have hsum : Q.eval (enum i.1) = ∑ j ∈ Finset.range d, Q.coeff j * (enum i.1) ^ j := by
          by_cases hQ0 : Q = 0
          · rw [hQ0]; simp
          · have hdegN : Q.natDegree < d := by
              have h1 : (Q.natDegree : WithBot ℕ) < (d : WithBot ℕ) := by
                rw [← Polynomial.degree_eq_natDegree hQ0]; exact hdegQ
              exact WithBot.coe_lt_coe.mp h1
            exact Polynomial.eval_eq_sum_range' hdegN (enum i.1)
        rw [hsum, ← Fin.sum_univ_eq_sum_range]
    let w₀ : T → K := fun i => -((enum i.1) ^ d)
    have hfiber_eq : ∀ w : T → K,
        (Finset.univ.filter (fun a : Fin d → K => ev a = w)).card =
          (Finset.univ.filter (fun a : Fin d → K => ev a = w₀)).card := fun w => by
      obtain ⟨a₁, ha₁⟩ := hev_surj (w₀ - w)
      refine Finset.card_bij (fun a _ => a + a₁) ?_ (fun _ _ _ _ h => add_right_cancel h) ?_
      · intro a ha; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hev_add, (Finset.mem_filter.mp ha).2, ha₁, add_sub_cancel]
      · intro b hb; refine ⟨b - a₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, sub_add_cancel b a₁⟩
        have hsum : ev (b - a₁) + ev a₁ = ev b := by rw [← hev_add, sub_add_cancel]
        rw [ha₁, (Finset.mem_filter.mp hb).2] at hsum
        funext i; have hi := congrFun hsum i; simp only [Pi.add_apply, Pi.sub_apply] at hi
        linear_combination hi
    have htotal : (Fintype.card (Fin d → K)) =
        (Fintype.card (T → K)) * (Finset.univ.filter (fun a : Fin d → K => ev a = w₀)).card := by
      have hpart := Finset.card_eq_sum_card_fiberwise (f := ev)
        (s := (Finset.univ : Finset (Fin d → K))) (t := (Finset.univ : Finset (T → K)))
        (fun _ _ => Finset.mem_univ _)
      simp only [Finset.card_univ] at hpart
      rw [hpart]; simp_rw [hfiber_eq]; rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hind : ∀ a : Fin d → K,
        (∏ i ∈ T, if polyRootInd enum a i then (1 : ℚ) else 0) = if ev a = w₀ then (1 : ℚ) else 0 := fun a => by
      have hiff : (∀ i ∈ T, polyRootInd enum a i = true) ↔ ev a = w₀ := by
        constructor
        · intro hall; funext i
          have h0 : (monicPolyK a).eval (enum i.1) = 0 := of_decide_eq_true (hall i.1 i.2)
          unfold monicPolyK at h0
          simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] at h0
          dsimp [ev, w₀]; exact eq_neg_of_add_eq_zero_right h0
        · intro hev i hi; refine decide_eq_true ?_
          have h1 := congrFun hev ⟨i, hi⟩; dsimp [ev, w₀] at h1
          unfold monicPolyK
          simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, h1, add_neg_cancel]
      by_cases h : ev a = w₀
      · rw [ite_eq_left h]; exact Finset.prod_eq_one fun i hi => by rw [hiff.mpr h i hi]; rfl
      · rw [ite_eq_right h]
        have hnot : ¬ ∀ i ∈ T, polyRootInd enum a i = true := fun ha => h (hiff.mp ha)
        push Not at hnot; obtain ⟨i, hi, hfl⟩ := hnot
        have hfl' : polyRootInd enum a i = false := by cases hc : polyRootInd enum a i <;> simp_all
        exact Finset.prod_eq_zero hi (by simp [hfl'])
    unfold expect unifDist; simp_rw [hind, ← Finset.mul_sum, Finset.sum_boole]
    have hcard_d : (Fintype.card (Fin d → K) : ℚ) = (m : ℚ) ^ d := by simp [Fintype.card_pi, hcardK]
    have hcard_T : (Fintype.card (T → K) : ℚ) = (m : ℚ) ^ T.card := by simp [Fintype.card_pi, hcardK]
    have htotQ : (m : ℚ) ^ d = (m : ℚ) ^ T.card *
        ((Finset.univ.filter (fun a : Fin d → K => ev a = w₀)).card : ℚ) := by
      rw [← hcard_d, ← hcard_T]; exact_mod_cast htotal
    have hmpos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
    rw [hcard_d, one_div_pow]; field_simp; linarith
private theorem polyRootInd_prod_eq_zero_of_gt {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {m d : Nat} (enum : Fin m ≃ K) (hm : 1 ≤ m) {T : Finset (Fin m)} (hgt : ¬ T.card ≤ d)
    (a : Fin d → K) : (∏ i ∈ T, if polyRootInd enum a i then (1 : ℚ) else 0) = 0 := by
  by_contra hne
  have hall : ∀ i ∈ T, polyRootInd enum a i = true := fun i hi => by
    cases hc : polyRootInd enum a i
    · exfalso; exact hne (Finset.prod_eq_zero hi (by simp [hc]))
    · rfl
  have hsub : T ⊆ Finset.univ.filter (fun i : Fin m => polyRootInd enum a i = true) :=
    fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall i hi⟩
  exact hgt ((Finset.card_le_card hsub).trans ((claimA_1_monicPolyRootDist enum hm).1 a))
private theorem sum_powerset_card_le_eq_range {α : Type} [DecidableEq α]
    (I : Finset α) (d : Nat) (g : Nat → ℚ) :
    ∑ T ∈ I.powerset.filter (fun T => T.card ≤ d), g T.card =
      ∑ j ∈ Finset.range (d + 1), (Nat.choose I.card j : ℚ) * g j := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (d + 1))
    (fun T hT => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hT).2))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hfilt : (I.powerset.filter (fun T => T.card ≤ d)).filter (fun T => T.card = j) = I.powersetCard j := by
    ext T; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2 ▸ hjle⟩, h2⟩⟩
  rw [hfilt, Finset.sum_congr rfl (fun T hT => by rw [(Finset.mem_powersetCard.mp hT).2]),
    Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
/-- Single-block conditional distribution: point mass on `1^k` if `b = true`, uniform on
`{0,1}^k \ {1^k}` if `b = false`. -/
def blockCondDist (k : Nat) (hk : 1 ≤ k) (b : Bool) : QDist (Fin k → Bool) :=
  if b then
    { p := fun x => if x = fun _ => true then 1 else 0
      nonneg := fun x => by split_ifs <;> norm_num
      sum_one := by simp }
  else
    { p := fun x => if x = fun _ => true then 0 else ((2 ^ k - 1 : Nat) : ℚ)⁻¹
      nonneg := fun x => by split_ifs <;> positivity
      sum_one := by
        have h2k : 2 ≤ 2 ^ k := by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
        have hcard : (Finset.univ.filter (fun x : Fin k → Bool => x ≠ fun _ => true)).card = 2 ^ k - 1 := by
          have h1 : Finset.univ.filter (fun x : Fin k → Bool => x ≠ fun _ => true) =
              Finset.univ.erase (fun _ : Fin k => true) := by ext x; simp
          rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_pi]
          simp [Fintype.card_bool]
        have hsum : ∑ x : Fin k → Bool, (if x = fun _ => true then (0 : ℚ) else ((2 ^ k - 1 : Nat) : ℚ)⁻¹) =
            ∑ x ∈ Finset.univ.filter (fun x : Fin k → Bool => x ≠ fun _ => true), ((2 ^ k - 1 : Nat) : ℚ)⁻¹ := by
          rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun x _ => by by_cases h : x = fun _ => true <;> simp [h]
        rw [hsum, Finset.sum_const, hcard, nsmul_eq_mul]
        have hne : ((2 ^ k - 1 : Nat) : ℚ) ≠ 0 := by exact_mod_cast (by omega : 2 ^ k - 1 ≠ 0)
        field_simp [hne] }
private theorem expect_blockCondDist_chi {k : Nat} (hk : 1 ≤ k) (b : Bool)
    {S : Finset (Fin k)} (hS : S ≠ ∅) :
    expect (blockCondDist k hk b) (chi S) =
      (-1 : ℚ) ^ S.card * ((2 : ℚ) ^ k / ((2 : ℚ) ^ k - 1)) *
        ((if b then (1 : ℚ) else 0) - 1 / (2 : ℚ) ^ k) := by
  have h2k : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hcast : ((2 ^ k - 1 : Nat) : ℚ) = (2 : ℚ) ^ k - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ k)]; push_cast; rfl
  have hne1 : (2 : ℚ) ^ k - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ (2 : ℚ) ^ k := by exact_mod_cast h2k
    linarith
  have hne2 : (2 : ℚ) ^ k ≠ 0 := by positivity
  have hchi1 : chi S (fun _ => true) = (-1 : ℚ) ^ S.card := by unfold chi boolSign; simp
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_sub]
    unfold expect blockCondDist; simp only [Bool.false_eq_true, ↓reduceIte]
    have hsum_er : ∑ x : Fin k → Bool,
        (if x = fun _ => true then (0 : ℚ) else ((2 ^ k - 1 : Nat) : ℚ)⁻¹) * chi S x =
        ((2 ^ k - 1 : Nat) : ℚ)⁻¹ * (-chi S (fun _ => true)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ : Fin k => true))]
      simp only [↓reduceIte, zero_mul, zero_add]
      have h1 : ∑ x ∈ Finset.univ.erase (fun _ : Fin k => true),
          (if x = fun _ => true then (0 : ℚ) else ((2 ^ k - 1 : Nat) : ℚ)⁻¹) * chi S x =
          ((2 ^ k - 1 : Nat) : ℚ)⁻¹ * ∑ x ∈ Finset.univ.erase (fun _ : Fin k => true), chi S x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_erase.mp hx).1]
      rw [h1]
      have h2 := Finset.add_sum_erase Finset.univ (fun x => chi S x) (Finset.mem_univ (fun _ : Fin k => true))
      rw [sum_chi_eq_zero hS] at h2; congr 1; linarith
    rw [hsum_er, hchi1, hcast]; field_simp [hne1, hne2]
  · simp only [↓reduceIte]; unfold expect blockCondDist; simp only [↓reduceIte]
    rw [Finset.sum_eq_single (fun _ : Fin k => true)]
    · simp only [↓reduceIte, one_mul, hchi1]; field_simp [hne1, hne2]
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
/-- Alternating prefix binomial sum identity: `∑_{j=0}^d (-1)^j C(r, j) = (-1)^d C(r - 1, d)` for
every `r ≥ 1` and `d : Nat`. -/
theorem alternating_choose_prefix_sum (r : Nat) (hr : 1 ≤ r) :
    ∀ d : Nat, ∑ j ∈ Finset.range (d + 1), (-1 : ℚ) ^ j * (Nat.choose r j : ℚ) =
      (-1 : ℚ) ^ d * (Nat.choose (r - 1) d : ℚ)
  | 0 => by simp
  | d + 1 => by
      rw [Finset.sum_range_succ, alternating_choose_prefix_sum r hr d]
      have hpas : Nat.choose r (d + 1) = Nat.choose (r - 1) d + Nat.choose (r - 1) (d + 1) := by
        cases r with
        | zero => omega
        | succ r' => exact Nat.choose_succ_succ r' d
      rw [hpas, Nat.cast_add, pow_succ]; ring
/-- Monotonicity of `C(r - 1, d) / (m - 1) ^ r` for `r ≥ d + 1` under `[DETT09-E3]` `d + 2 ≤ m`. -/
theorem dett09_claim5_6_ratio_le {m d r : Nat} (hm : d + 2 ≤ m) (hr : d + 1 ≤ r) :
    (Nat.choose (r - 1) d : ℚ) / ((m : ℚ) - 1) ^ r ≤ (1 : ℚ) / ((m : ℚ) - 1) ^ (d + 1) := by
  have hm1pos : (0 : ℚ) < (m : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast (by omega : 2 ≤ m)
    linarith
  have hstep : ∀ s : Nat,
      (Nat.choose (d + s) d : ℚ) / ((m : ℚ) - 1) ^ (d + 1 + s) ≤
        (1 : ℚ) / ((m : ℚ) - 1) ^ (d + 1) := by
    intro s; induction s with
    | zero => simp
    | succ s ih =>
        have hnat_id : (s + 1) * Nat.choose (d + s + 1) d = (d + s + 1) * Nat.choose (d + s) d := by
          have h1 := Nat.add_one_mul_choose_eq (d + s) s
          have hsym1 : Nat.choose (d + s + 1) d = Nat.choose (d + s + 1) (s + 1) := by
            have h := Nat.choose_symm (n := d + s + 1) (k := d) (by omega)
            rw [show d + s + 1 - d = s + 1 by omega] at h; exact h.symm
          have hsym2 : Nat.choose (d + s) d = Nat.choose (d + s) s := by
            have h := Nat.choose_symm (n := d + s) (k := d) (by omega)
            rw [show d + s - d = s by omega] at h; exact h.symm
          rw [hsym1, hsym2, mul_comm (s + 1), ← h1]
        have hlin : d + s + 1 ≤ (s + 1) * (m - 1) := by
          have h1 : s * 1 ≤ s * (m - 1) := Nat.mul_le_mul_left s (by omega)
          have h2 : (s + 1) * (m - 1) = s * (m - 1) + (m - 1) := Nat.succ_mul s (m - 1)
          omega
        have hcmp : Nat.choose (d + s + 1) d ≤ (m - 1) * Nat.choose (d + s) d := by
          have hmul : (s + 1) * Nat.choose (d + s + 1) d ≤ (s + 1) * ((m - 1) * Nat.choose (d + s) d) := by
            rw [hnat_id, ← mul_assoc]; exact Nat.mul_le_mul_right _ hlin
          exact Nat.le_of_mul_le_mul_left hmul (by omega)
        have hcmpQ : (Nat.choose (d + s + 1) d : ℚ) ≤ ((m : ℚ) - 1) * (Nat.choose (d + s) d : ℚ) := by
          have hcast : ((m - 1 : Nat) : ℚ) = (m : ℚ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ m)]; push_cast; rfl
          rw [← hcast]; exact_mod_cast hcmp
        have hpow : ((m : ℚ) - 1) ^ (d + 1 + (s + 1)) = ((m : ℚ) - 1) * ((m : ℚ) - 1) ^ (d + 1 + s) := by
          rw [show d + 1 + (s + 1) = (d + 1 + s) + 1 by omega, pow_succ']
        have hp1 : (0 : ℚ) < ((m : ℚ) - 1) ^ (d + 1 + s) := pow_pos hm1pos _
        have hp2 : (0 : ℚ) < ((m : ℚ) - 1) * ((m : ℚ) - 1) ^ (d + 1 + s) := mul_pos hm1pos hp1
        have hstepQ : (Nat.choose (d + s + 1) d : ℚ) / ((m : ℚ) - 1) ^ (d + 1 + (s + 1)) ≤
            (Nat.choose (d + s) d : ℚ) / ((m : ℚ) - 1) ^ (d + 1 + s) := by
          rw [hpow, div_le_div_iff₀ hp2 hp1]
          calc (Nat.choose (d + s + 1) d : ℚ) * ((m : ℚ) - 1) ^ (d + 1 + s)
              ≤ ((m : ℚ) - 1) * (Nat.choose (d + s) d : ℚ) * ((m : ℚ) - 1) ^ (d + 1 + s) :=
                mul_le_mul_of_nonneg_right hcmpQ hp1.le
            _ = (Nat.choose (d + s) d : ℚ) * (((m : ℚ) - 1) * ((m : ℚ) - 1) ^ (d + 1 + s)) := by ring
        exact hstepQ.trans ih
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
  have hsub : d + 1 + s - 1 = d + s := by omega
  rw [hsub]
  exact hstep s
/-- Canonical enumeration of `GaloisField 2 k` by `Fin (2 ^ k)` (`1 ≤ k`). -/
noncomputable def gf2Enum (k : Nat) (hk : 1 ≤ k) : Fin (2 ^ k) ≃ GaloisField 2 k :=
  (Fintype.equivFinOfCardEq (Fintype.card_eq_nat_card.trans (GaloisField.card 2 k (by omega)))).symm
/-- Constructive `DETT09 Theorem 5.4` small-bias distribution on `2 ^ k * k` bits induced by a
uniform monic degree-`d` polynomial over `GaloisField 2 k` (`1 ≤ k`). -/
noncomputable def dett09PolyBlockDist (k d : Nat) (hk : 1 ≤ k) : QDist (Fin (2 ^ k * k) → Bool) :=
  letI : Nonempty (GaloisField 2 k) := ⟨0⟩
  mapDist (blockConcatEquiv (2 ^ k) k)
    (mixDist (unifDist (Fin d → GaloisField 2 k))
      (fun a => prodSeqDist (Fin k → Bool) (2 ^ k)
        (fun i => blockCondDist k hk (polyRootInd (gf2Enum k hk) a i))))
/-- **DETT09 Claim 5.6 (Exact Closed-Form Bias & Repaired `[DETT09-E3]` Bound):**
For every nonempty parity `S` hitting `r` blocks:
1. `|expect (dett09PolyBlockDist k d hk) (chi S)| = C(r - 1, d) / (2 ^ k - 1) ^ r` (exact).
2. Under the repaired `[DETT09-E3]` guard `d + 2 ≤ 2 ^ k`, `dett09PolyBlockDist k d hk` is
   `(1 / (2 ^ k - 1) ^ (d + 1))`-biased. -/
theorem claim5_6_polyBlockDist_bias (k d : Nat) (hk : 1 ≤ k) :
    (∀ S : Finset (Fin (2 ^ k * k)), S ≠ ∅ →
      let r := (Finset.univ.filter (fun i : Fin (2 ^ k) => blockSlice S i ≠ ∅)).card
      |expect (dett09PolyBlockDist k d hk) (chi S)| =
        (Nat.choose (r - 1) d : ℚ) / ((2 : ℚ) ^ k - 1) ^ r) ∧
    (d + 2 ≤ 2 ^ k →
      IsEpsBiased (dett09PolyBlockDist k d hk) ((1 : ℚ) / ((2 : ℚ) ^ k - 1) ^ (d + 1))) := by
  have hm1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have h2k : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hmcast : ((2 ^ k : Nat) : ℚ) = (2 : ℚ) ^ k := by push_cast; rfl
  have hm1pos : (0 : ℚ) < (2 : ℚ) ^ k - 1 := by
    have : (2 : ℚ) ≤ (2 : ℚ) ^ k := by exact_mod_cast h2k
    linarith
  have hclaimA := claimA_1_monicPolyRootDist (gf2Enum k hk) (d := d) hm1
  have : Nonempty (GaloisField 2 k) := ⟨0⟩
  have hexact : ∀ S : Finset (Fin (2 ^ k * k)), S ≠ ∅ →
      let r := (Finset.univ.filter (fun i : Fin (2 ^ k) => blockSlice S i ≠ ∅)).card
      |expect (dett09PolyBlockDist k d hk) (chi S)| =
        (Nat.choose (r - 1) d : ℚ) / ((2 : ℚ) ^ k - 1) ^ r := by
    intro S hS r
    let I := Finset.univ.filter (fun i : Fin (2 ^ k) => blockSlice S i ≠ ∅)
    have hr_def : I.card = r := rfl
    have hr1 : 1 ≤ r := by
      obtain ⟨i₀, hi₀⟩ := exists_nonempty_blockSlice hS
      exact Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
    unfold dett09PolyBlockDist; rw [expect_mapDist, expect_mixDist]
    have hinner : ∀ a : Fin d → GaloisField 2 k,
        expect (prodSeqDist (Fin k → Bool) (2 ^ k)
          (fun i => blockCondDist k hk (polyRootInd (gf2Enum k hk) a i)))
          (fun xs => chi S (blockConcatEquiv (2 ^ k) k xs)) =
        (∏ i ∈ I, (-1 : ℚ) ^ (blockSlice S i).card) *
          ((2 : ℚ) ^ k / ((2 : ℚ) ^ k - 1)) ^ r *
          ∏ i ∈ I, ((if polyRootInd (gf2Enum k hk) a i then (1 : ℚ) else 0) - 1 / (2 : ℚ) ^ k) := by
      intro a
      have hfn : (fun xs => chi S (blockConcatEquiv (2 ^ k) k xs)) =
          fun xs => ∏ i : Fin (2 ^ k), chi (blockSlice S i) (xs i) := funext (chi_blockConcat S)
      rw [hfn, expect_prodSeqDist_prod]
      have hrest : ∀ i : Fin (2 ^ k), i ∉ I →
          expect (blockCondDist k hk (polyRootInd (gf2Enum k hk) a i)) (chi (blockSlice S i)) = 1 := by
        intro i hi
        have he : blockSlice S i = ∅ := by
          by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        rw [he, show chi (∅ : Finset (Fin k)) = fun _ => (1 : ℚ) from funext chi_empty, expect_const_rat]
      rw [← Finset.prod_subset (Finset.subset_univ I) (fun i _ hi => hrest i hi)]
      have hact : ∀ i ∈ I,
          expect (blockCondDist k hk (polyRootInd (gf2Enum k hk) a i)) (chi (blockSlice S i)) =
          (-1 : ℚ) ^ (blockSlice S i).card * ((2 : ℚ) ^ k / ((2 : ℚ) ^ k - 1)) *
            ((if polyRootInd (gf2Enum k hk) a i then (1 : ℚ) else 0) - 1 / (2 : ℚ) ^ k) :=
        fun i hi => expect_blockCondDist_chi hk _ (Finset.mem_filter.mp hi).2
      rw [Finset.prod_congr rfl hact, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, hr_def]
    simp_rw [hinner, expect_smul_rat]
    have hexp_prod :
        expect (unifDist (Fin d → GaloisField 2 k))
          (fun a => ∏ i ∈ I, ((if polyRootInd (gf2Enum k hk) a i then (1 : ℚ) else 0) - 1 / (2 : ℚ) ^ k)) =
        ((-1 : ℚ) ^ r / ((2 : ℚ) ^ k) ^ r) * ((-1 : ℚ) ^ d * (Nat.choose (r - 1) d : ℚ)) := by
      have hsub_add : ∀ a : Fin d → GaloisField 2 k,
          (∏ i ∈ I, ((if polyRootInd (gf2Enum k hk) a i then (1 : ℚ) else 0) - 1 / (2 : ℚ) ^ k)) =
            ∑ T ∈ I.powerset, (-(1 / (2 : ℚ) ^ k)) ^ (r - T.card) *
              (∏ i ∈ T, if polyRootInd (gf2Enum k hk) a i then (1 : ℚ) else 0) := fun a => by
        rw [Finset.prod_congr rfl (fun _ _ => sub_eq_add_neg _ _), Finset.prod_add]
        refine Finset.sum_congr rfl fun T hT => ?_
        rw [Finset.prod_const, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hT),
          hr_def, mul_comm]
      simp_rw [hsub_add, expect_finset_sum_rat, expect_smul_rat]
      have hterm : ∀ T ∈ I.powerset,
          (-(1 / (2 : ℚ) ^ k)) ^ (r - T.card) *
            expect (unifDist (Fin d → GaloisField 2 k))
              (fun a => ∏ i ∈ T, if polyRootInd (gf2Enum k hk) a i then (1 : ℚ) else 0) =
          if T.card ≤ d then (-1 : ℚ) ^ (r - T.card) * ((1 : ℚ) / (2 : ℚ) ^ k) ^ r else 0 := by
        intro T hT
        have hTle : T.card ≤ r := Finset.card_le_card (Finset.mem_powerset.mp hT)
        by_cases hTd : T.card ≤ d
        · rw [ite_eq_left hTd, hclaimA.2 T hTd, hmcast]
          have hneg : (-(1 / (2 : ℚ) ^ k)) ^ (r - T.card) =
              (-1 : ℚ) ^ (r - T.card) * ((1 : ℚ) / (2 : ℚ) ^ k) ^ (r - T.card) := by
            rw [← mul_pow]; congr 1; ring
          rw [hneg, mul_assoc, ← pow_add, Nat.sub_add_cancel hTle]
        · rw [ite_eq_right hTd]
          simp_rw [polyRootInd_prod_eq_zero_of_gt (gf2Enum k hk) hm1 hTd]
          rw [expect_const_rat, mul_zero]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
        sum_powerset_card_le_eq_range I d (fun j => (-1 : ℚ) ^ (r - j) * ((1 : ℚ) / (2 : ℚ) ^ k) ^ r),
        hr_def]
      have hpow_sign : ∀ j ∈ Finset.range (d + 1),
          (Nat.choose r j : ℚ) * ((-1 : ℚ) ^ (r - j) * ((1 : ℚ) / (2 : ℚ) ^ k) ^ r) =
            ((-1 : ℚ) ^ r / ((2 : ℚ) ^ k) ^ r) * ((-1 : ℚ) ^ j * (Nat.choose r j : ℚ)) := fun j _ => by
        by_cases hjr : j ≤ r
        · have hsign : (-1 : ℚ) ^ (r - j) = (-1 : ℚ) ^ r * (-1 : ℚ) ^ j := by
            have hsq : (-1 : ℚ) ^ j * (-1 : ℚ) ^ j = 1 := by rw [← mul_pow]; norm_num
            calc (-1 : ℚ) ^ (r - j) = (-1 : ℚ) ^ (r - j) * ((-1 : ℚ) ^ j * (-1 : ℚ) ^ j) := by rw [hsq, mul_one]
              _ = ((-1 : ℚ) ^ (r - j) * (-1 : ℚ) ^ j) * (-1 : ℚ) ^ j := by ring
              _ = (-1 : ℚ) ^ r * (-1 : ℚ) ^ j := by rw [← pow_add, Nat.sub_add_cancel hjr]
          rw [hsign, one_div_pow]; ring
        · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
      rw [Finset.sum_congr rfl hpow_sign, ← Finset.mul_sum, alternating_choose_prefix_sum r hr1 d]
    rw [hexp_prod]
    have hsign_abs1 : |∏ i ∈ I, (-1 : ℚ) ^ (blockSlice S i).card| = 1 := by
      rw [Finset.abs_prod]; exact Finset.prod_eq_one fun _ _ => by rw [abs_pow]; norm_num
    have hsimp : ((2 : ℚ) ^ k / ((2 : ℚ) ^ k - 1)) ^ r *
        (((-1 : ℚ) ^ r / ((2 : ℚ) ^ k) ^ r) * ((-1 : ℚ) ^ d * (Nat.choose (r - 1) d : ℚ))) =
        (-1 : ℚ) ^ r * (-1 : ℚ) ^ d * ((Nat.choose (r - 1) d : ℚ) / ((2 : ℚ) ^ k - 1) ^ r) := by
      rw [div_pow]; field_simp
    rw [mul_assoc, hsimp, abs_mul, hsign_abs1, one_mul, abs_mul, abs_mul, abs_pow, abs_pow,
      abs_neg, abs_one, one_pow, one_pow, one_mul, one_mul, abs_of_nonneg (by positivity)]
  refine ⟨hexact, fun hguard S hS => ?_⟩
  rw [hexact S hS]
  set r := (Finset.univ.filter (fun i : Fin (2 ^ k) => blockSlice S i ≠ ∅)).card
  have hr1 : 1 ≤ r := by
    obtain ⟨i₀, hi₀⟩ := exists_nonempty_blockSlice hS
    exact Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  by_cases hrd : d + 1 ≤ r
  · simpa [hmcast] using dett09_claim5_6_ratio_le hguard hrd
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_div]; positivity
/-- **`[DETT09-E3]` Refutation of the Omitted `m ≥ d + 2` Guard at `m = 2, d = 1` (`k = 1`):**
When `k = 1` (`m = 2`) and `d = 1`, `d + 2 ≤ m` fails and the full-weight parity achieves bias `1`. -/
theorem dett09_e3_m2_d1_boundary_refutation :
    |expect (dett09PolyBlockDist 1 1 (by decide)) (chi (Finset.univ : Finset (Fin (2 ^ 1 * 1))))| = 1 := by
  have h := (claim5_6_polyBlockDist_bias 1 1 (by decide)).1 Finset.univ (by decide)
  have hr : (Finset.univ.filter (fun i : Fin (2 ^ 1) =>
      blockSlice (Finset.univ : Finset (Fin (2 ^ 1 * 1))) i ≠ ∅)).card = 2 := by decide
  rw [hr] at h; rw [h]; norm_num
private theorem alternating_decreasing_ge_first_two :
    ∀ (L : Nat) (a : Nat → ℚ),
      (∀ j, 0 ≤ a j) → (∀ j, a (j + 1) ≤ a j) →
      a 0 - a 1 ≤ ∑ j ∈ Finset.range (L + 2), (-1 : ℚ) ^ j * a j
  | 0, a, _, _ => by simp [Finset.sum_range_succ]
  | 1, a, hnn, _ => by simp [Finset.sum_range_succ]; linarith [hnn 2]
  | L + 2, a, hnn, hdec => by
      rcases Nat.even_or_odd L with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · have ih := alternating_decreasing_ge_first_two (q + q) a hnn hdec
        have hstep : ∑ j ∈ Finset.range (q + q + 4), (-1 : ℚ) ^ j * a j =
            (∑ j ∈ Finset.range (q + q + 2), (-1 : ℚ) ^ j * a j) +
              (-1 : ℚ) ^ (q + q + 2) * (a (q + q + 2) - a (q + q + 3)) := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ, pow_succ (-1 : ℚ) (q + q + 2)]; ring
        have hpos : (-1 : ℚ) ^ (q + q + 2) = 1 := by
          rw [show q + q + 2 = 2 * (q + 1) by omega, pow_mul]; norm_num
        rw [hstep, hpos, one_mul]; linarith [hdec (q + q + 2)]
      · have ih1 := alternating_decreasing_ge_first_two (2 * q) a hnn hdec
        have h2 : (-1 : ℚ) ^ (2 * q + 2) = 1 := by
          rw [show 2 * q + 2 = 2 * (q + 1) by omega, pow_mul]; norm_num
        have h3 : (-1 : ℚ) ^ (2 * q + 3) = -1 := by
          rw [show 2 * q + 3 = (2 * q + 2) + 1 by omega, pow_succ, h2]; ring
        have h4 : (-1 : ℚ) ^ (2 * q + 4) = 1 := by
          rw [show 2 * q + 4 = (2 * q + 3) + 1 by omega, pow_succ, h3]; ring
        have hstep3 : ∑ j ∈ Finset.range (2 * q + 1 + 4), (-1 : ℚ) ^ j * a j =
            (∑ j ∈ Finset.range (2 * q + 2), (-1 : ℚ) ^ j * a j) +
              (a (2 * q + 2) - a (2 * q + 3)) + a (2 * q + 4) := by
          rw [show 2 * q + 1 + 4 = 2 * q + 5 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, h2, h3, h4]; ring
        rw [hstep3]; linarith [hdec (2 * q + 2), hnn (2 * q + 4)]
/-- **DETT09 Theorem 5.4 & Corollary 5.7 (Read-Once Tribes DNF Separation for `dett09PolyBlockDist`):**
For every `k ≥ 1`, `m = 2 ^ k`, `d ≥ 1` with `[DETT09-E3]` guard `d + 2 ≤ m`:
1. `D := dett09PolyBlockDist k d hk` is `1 / (m - 1) ^ (d + 1)`-biased.
2. Exact inclusion-exclusion gap on read-once `F := tribesDNF m k`:
   `probEvent D F.eval - probEvent U F.eval = ∑_{j = d+1}^m (-1)^j C(m, j) / m^j`.
3. Quantitative lower bound:
   `|probEvent D F.eval - probEvent U F.eval| ≥ ((d + 1) / (d + 2)) * C(m, d + 1) / m ^ (d + 1)`.
4. `Corollary 5.7` (`2 * (d + 1) ≤ m`):
   `|probEvent D F.eval - probEvent U F.eval| ≥ ((d + 1) / (d + 2)) / ((d + 1)! * 2 ^ (d + 1))`. -/
theorem dett09_thm5_4_and_cor5_7_readOnce_dnf_lb (k d : Nat) (hk : 1 ≤ k) (hd : 1 ≤ d)
    (hguard : d + 2 ≤ 2 ^ k) :
    let m := 2 ^ k
    let D := dett09PolyBlockDist k d hk
    let F := tribesDNF m k
    F.length = m ∧ F.hasWidth k ∧ dnfHasRead F 1 ∧
    IsEpsBiased D ((1 : ℚ) / ((m : ℚ) - 1) ^ (d + 1)) ∧
    probEvent D F.eval - probEvent (unifDist (Fin (m * k) → Bool)) F.eval =
      ∑ j ∈ Finset.Icc (d + 1) m, (-1 : ℚ) ^ j * (Nat.choose m j : ℚ) / (m : ℚ) ^ j ∧
    (((d : ℚ) + 1) / ((d : ℚ) + 2)) * ((Nat.choose m (d + 1) : ℚ) / (m : ℚ) ^ (d + 1)) ≤
      |probEvent D F.eval - probEvent (unifDist (Fin (m * k) → Bool)) F.eval| ∧
    (2 * (d + 1) ≤ m →
      (((d : ℚ) + 1) / ((d : ℚ) + 2)) /
        ((Nat.factorial (d + 1) : ℚ) * (2 : ℚ) ^ (d + 1)) ≤
        |probEvent D F.eval - probEvent (unifDist (Fin (m * k) → Bool)) F.eval|) := by
  intro m D F
  have hm1 : 1 ≤ m := by omega
  have hmcast : (m : ℚ) = (2 : ℚ) ^ k := by dsimp [m]; push_cast; rfl
  have hspecs := tribesDNF_specs m k
  have hbias : IsEpsBiased D ((1 : ℚ) / ((m : ℚ) - 1) ^ (d + 1)) := by
    rw [hmcast]; exact (claim5_6_polyBlockDist_bias k d hk).2 hguard
  have hclaimA := claimA_1_monicPolyRootDist (gf2Enum k hk) (d := d) hm1
  have : Nonempty (GaloisField 2 k) := ⟨0⟩
  have hD_compl : 1 - probEvent D F.eval =
      ∑ j ∈ Finset.range (d + 1), (-1 : ℚ) ^ j * (Nat.choose m j : ℚ) / (m : ℚ) ^ j := by
    rw [← probEvent_compl D F.eval, probEvent_eq_expect_bool]
    unfold D dett09PolyBlockDist; rw [expect_mapDist, expect_mixDist]
    have hinner : ∀ a : Fin d → GaloisField 2 k,
        expect (prodSeqDist (Fin k → Bool) (2 ^ k)
          (fun i => blockCondDist k hk (polyRootInd (gf2Enum k hk) a i)))
          (fun xs => if ((!F.eval (blockConcatEquiv (2 ^ k) k xs)) = true) then (1 : ℚ) else 0) =
        ∏ i : Fin m, (1 - if polyRootInd (gf2Enum k hk) a i then (1 : ℚ) else 0) := by
      intro a; dsimp only [F, m]; simp_rw [tribesDNF_compl_indicator_prod]
      rw [expect_prodSeqDist_prod (2 ^ k)
        (fun i => blockCondDist k hk (polyRootInd (gf2Enum k hk) a i))
        (fun _ y => if y = (fun _ => true) then (0 : ℚ) else 1)]
      refine Finset.prod_congr rfl fun i _ => ?_
      cases polyRootInd (gf2Enum k hk) a i
      · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
        unfold expect blockCondDist; simp only [Bool.false_eq_true, ↓reduceIte]
        have hsum : ∑ x : Fin k → Bool,
            (if x = fun _ => true then (0 : ℚ) else ((2 ^ k - 1 : Nat) : ℚ)⁻¹) *
              (if x = fun _ => true then (0 : ℚ) else 1) =
            ∑ x : Fin k → Bool, (if x = fun _ => true then (0 : ℚ) else ((2 ^ k - 1 : Nat) : ℚ)⁻¹) :=
          Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
        rw [hsum]; exact (blockCondDist k hk false).sum_one
      · simp only [↓reduceIte, sub_self]
        unfold expect blockCondDist; simp only [↓reduceIte]
        exact Finset.sum_eq_zero fun x _ => by split_ifs <;> ring
    simp_rw [hinner]
    have hexp_a : ∀ a : Fin d → GaloisField 2 k,
        (∏ i : Fin m, (1 - if polyRootInd (gf2Enum k hk) a i then (1 : ℚ) else 0)) =
          ∑ T ∈ (Finset.univ : Finset (Fin m)).powerset, (-1 : ℚ) ^ T.card *
            (∏ i ∈ T, if polyRootInd (gf2Enum k hk) a i then (1 : ℚ) else 0) := fun a => by
      rw [Finset.prod_congr rfl (fun _ _ => show (1 : ℚ) - _ = -(if _ then (1 : ℚ) else 0) + 1 by ring),
        Finset.prod_add]
      refine Finset.sum_congr rfl fun T _ => by rw [Finset.prod_const_one, mul_one, Finset.prod_neg]
    simp_rw [hexp_a, expect_finset_sum_rat, expect_smul_rat]
    have hterm : ∀ T ∈ (Finset.univ : Finset (Fin m)).powerset,
        (-1 : ℚ) ^ T.card *
          expect (unifDist (Fin d → GaloisField 2 k))
            (fun a => ∏ i ∈ T, if polyRootInd (gf2Enum k hk) a i then (1 : ℚ) else 0) =
        if T.card ≤ d then (-1 : ℚ) ^ T.card / (m : ℚ) ^ T.card else 0 := fun T _ => by
      by_cases hTd : T.card ≤ d
      · rw [ite_eq_left hTd, hclaimA.2 T hTd, one_div_pow]; ring
      · rw [ite_eq_right hTd]
        have hfn : (fun a : Fin d → GaloisField 2 k =>
            ∏ i ∈ T, if polyRootInd (gf2Enum k hk) a i then (1 : ℚ) else 0) = fun _ => 0 :=
          funext (polyRootInd_prod_eq_zero_of_gt (gf2Enum k hk) hm1 hTd)
        rw [hfn, expect_const_rat, mul_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
      sum_powerset_card_le_eq_range Finset.univ d (fun j => (-1 : ℚ) ^ j / (m : ℚ) ^ j)]
    simp only [Finset.card_univ, Fintype.card_fin]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hU_compl : 1 - probEvent (unifDist (Fin (m * k) → Bool)) F.eval =
      ∑ j ∈ Finset.range (m + 1), (-1 : ℚ) ^ j * (Nat.choose m j : ℚ) / (m : ℚ) ^ j := by
    rw [probEvent_unif_tribesDNF, sub_sub_cancel]
    have hpow : ((1 : ℚ) / 2) ^ k = (1 : ℚ) / (m : ℚ) := by rw [one_div_pow, hmcast]
    rw [hpow, sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, show (-(1 / (m : ℚ))) ^ j = (-1 : ℚ) ^ j / (m : ℚ) ^ j by
      rw [show -(1 / (m : ℚ)) = (-1 : ℚ) / (m : ℚ) by ring, div_pow]]; ring
  have hgap : probEvent D F.eval - probEvent (unifDist (Fin (m * k) → Bool)) F.eval =
      ∑ j ∈ Finset.Icc (d + 1) m, (-1 : ℚ) ^ j * (Nat.choose m j : ℚ) / (m : ℚ) ^ j := by
    have hpart : Finset.range (m + 1) = Finset.range (d + 1) ∪ Finset.Icc (d + 1) m := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.range (d + 1)) (Finset.Icc (d + 1) m) :=
      Finset.disjoint_left.mpr fun j h1 h2 => by
        have := Finset.mem_range.mp h1; have := (Finset.mem_Icc.mp h2).1; omega
    have hsplit : ∑ j ∈ Finset.range (m + 1), (-1 : ℚ) ^ j * (Nat.choose m j : ℚ) / (m : ℚ) ^ j =
        (∑ j ∈ Finset.range (d + 1), (-1 : ℚ) ^ j * (Nat.choose m j : ℚ) / (m : ℚ) ^ j) +
        ∑ j ∈ Finset.Icc (d + 1) m, (-1 : ℚ) ^ j * (Nat.choose m j : ℚ) / (m : ℚ) ^ j := by
      rw [hpart, Finset.sum_union hdisj]
    linarith
  have htail_ge : (((d : ℚ) + 1) / ((d : ℚ) + 2)) * ((Nat.choose m (d + 1) : ℚ) / (m : ℚ) ^ (d + 1)) ≤
      |probEvent D F.eval - probEvent (unifDist (Fin (m * k) → Bool)) F.eval| := by
    rw [hgap]
    let a : Nat → ℚ := fun t => (Nat.choose m (d + 1 + t) : ℚ) / (m : ℚ) ^ (d + 1 + t)
    have ha_nn : ∀ t, 0 ≤ a t := fun t => by dsimp [a]; positivity
    have ha_dec : ∀ t, a (t + 1) ≤ a t := fun t => by
      dsimp [a]
      have hsucc : Nat.choose m (d + 1 + t + 1) * (d + 1 + t + 1) =
          Nat.choose m (d + 1 + t) * (m - (d + 1 + t)) := Nat.choose_succ_right_eq m (d + 1 + t)
      have hle_nat : Nat.choose m (d + 1 + t + 1) ≤ m * Nat.choose m (d + 1 + t) := by
        have h1 : Nat.choose m (d + 1 + t + 1) * (d + 1 + t + 1) ≤
            (m * Nat.choose m (d + 1 + t)) * (d + 1 + t + 1) := by
          rw [hsucc]
          calc Nat.choose m (d + 1 + t) * (m - (d + 1 + t))
              ≤ Nat.choose m (d + 1 + t) * m := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
            _ = m * Nat.choose m (d + 1 + t) := Nat.mul_comm _ _
            _ ≤ (m * Nat.choose m (d + 1 + t)) * (d + 1 + t + 1) := Nat.le_mul_of_pos_right _ (by omega)
        exact Nat.le_of_mul_le_mul_right h1 (by omega)
      have hleQ : (Nat.choose m (d + 1 + t + 1) : ℚ) ≤ (m : ℚ) * (Nat.choose m (d + 1 + t) : ℚ) := by
        exact_mod_cast hle_nat
      have hmpos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm1
      rw [show d + 1 + (t + 1) = (d + 1 + t) + 1 by omega, pow_succ',
        div_le_div_iff₀ (by positivity) (by positivity)]
      calc (Nat.choose m (d + 1 + t + 1) : ℚ) * (m : ℚ) ^ (d + 1 + t)
          ≤ (m : ℚ) * (Nat.choose m (d + 1 + t) : ℚ) * (m : ℚ) ^ (d + 1 + t) :=
            mul_le_mul_of_nonneg_right hleQ (by positivity)
        _ = (Nat.choose m (d + 1 + t) : ℚ) * ((m : ℚ) * (m : ℚ) ^ (d + 1 + t)) := by ring
    let L : Nat := m - (d + 2)
    have hshift :
        ∑ j ∈ Finset.Icc (d + 1) m, (-1 : ℚ) ^ j * (Nat.choose m j : ℚ) / (m : ℚ) ^ j =
          (-1 : ℚ) ^ (d + 1) * ∑ t ∈ Finset.range (L + 2), (-1 : ℚ) ^ t * a t := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ => j - (d + 1)) ?_ ?_ ?_ ?_
      · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega)
      · intro j₁ hj₁ j₂ hj₂ h; have := Finset.mem_Icc.mp hj₁; have := Finset.mem_Icc.mp hj₂; omega
      · intro t ht
        refine ⟨d + 1 + t, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp ht; omega⟩, by omega⟩
      · intro j hj
        have hjeq : d + 1 + (j - (d + 1)) = j := by have := (Finset.mem_Icc.mp hj).1; omega
        have hsign : (-1 : ℚ) ^ j = (-1 : ℚ) ^ (d + 1) * (-1 : ℚ) ^ (j - (d + 1)) := by
          rw [← pow_add, hjeq]
        dsimp [a]; rw [hjeq, hsign]; ring
    rw [hshift, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have halt := alternating_decreasing_ge_first_two L a ha_nn ha_dec
    have ha1_le : a 1 ≤ a 0 / ((d : ℚ) + 2) := by
      dsimp [a]
      have hsucc : Nat.choose m (d + 2) * (d + 2) = Nat.choose m (d + 1) * (m - (d + 1)) :=
        Nat.choose_succ_right_eq m (d + 1)
      have hle_nat : (d + 2) * Nat.choose m (d + 2) ≤ m * Nat.choose m (d + 1) := by
        rw [Nat.mul_comm (d + 2), hsucc, Nat.mul_comm m]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have hleQ : ((d : ℚ) + 2) * (Nat.choose m (d + 2) : ℚ) ≤ (m : ℚ) * (Nat.choose m (d + 1) : ℚ) := by
        exact_mod_cast hle_nat
      have hmpos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm1
      rw [show d + 1 + 1 = (d + 1) + 1 by omega, show d + 1 + 0 = d + 1 by omega,
        pow_succ', div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      calc (Nat.choose m (d + 1 + 1) : ℚ) * ((m : ℚ) ^ (d + 1) * ((d : ℚ) + 2))
          = (((d : ℚ) + 2) * (Nat.choose m (d + 2) : ℚ)) * (m : ℚ) ^ (d + 1) := by ring
        _ ≤ ((m : ℚ) * (Nat.choose m (d + 1) : ℚ)) * (m : ℚ) ^ (d + 1) :=
            mul_le_mul_of_nonneg_right hleQ (by positivity)
        _ = (Nat.choose m (d + 1) : ℚ) * ((m : ℚ) * (m : ℚ) ^ (d + 1)) := by ring
    have ha0_eq : a 0 = (Nat.choose m (d + 1) : ℚ) / (m : ℚ) ^ (d + 1) := by simp [a]
    have hsub_ge : (((d : ℚ) + 1) / ((d : ℚ) + 2)) * a 0 ≤ a 0 - a 1 := by
      have hd2pos : (0 : ℚ) < (d : ℚ) + 2 := by positivity
      have heq : (((d : ℚ) + 1) / ((d : ℚ) + 2)) * a 0 = a 0 - a 0 / ((d : ℚ) + 2) := by
        field_simp [hd2pos.ne']; ring
      linarith
    rw [← ha0_eq]; exact (hsub_ge.trans halt).trans (le_abs_self _)
  refine ⟨hspecs.1, hspecs.2.1, hspecs.2.2.2, hbias, hgap, htail_ge, ?_⟩
  intro h2m
  have hchoose_ge : (1 : ℚ) / ((Nat.factorial (d + 1) : ℚ) * (2 : ℚ) ^ (d + 1)) ≤
      (Nat.choose m (d + 1) : ℚ) / (m : ℚ) ^ (d + 1) := by
    have hdesc_ge : m ^ (d + 1) ≤ 2 ^ (d + 1) * Nat.descFactorial m (d + 1) := by
      have hgen : ∀ r : Nat, 2 * r ≤ m → m ^ r ≤ 2 ^ r * Nat.descFactorial m r := by
        intro r; induction r with
        | zero => intro _; simp
        | succ r ih =>
            intro hr2; rw [Nat.descFactorial_succ, pow_succ', pow_succ']
            calc m * m ^ r ≤ (2 * (m - r)) * (2 ^ r * Nat.descFactorial m r) :=
                  Nat.mul_le_mul (by omega) (ih (by omega))
              _ = 2 * 2 ^ r * ((m - r) * Nat.descFactorial m r) := by ring
      exact hgen (d + 1) h2m
    rw [Nat.descFactorial_eq_factorial_mul_choose] at hdesc_ge
    have hq : (m : ℚ) ^ (d + 1) ≤
        ((Nat.factorial (d + 1) : ℚ) * (2 : ℚ) ^ (d + 1)) * (Nat.choose m (d + 1) : ℚ) := by
      have h' : m ^ (d + 1) ≤ (Nat.factorial (d + 1) * 2 ^ (d + 1)) * Nat.choose m (d + 1) := by
        linarith [show 2 ^ (d + 1) * (Nat.factorial (d + 1) * Nat.choose m (d + 1)) =
          (Nat.factorial (d + 1) * 2 ^ (d + 1)) * Nat.choose m (d + 1) by ring]
      exact_mod_cast h'
    have hmpos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm1
    have hfpos : (0 : ℚ) < (Nat.factorial (d + 1) : ℚ) := by exact_mod_cast Nat.factorial_pos (d + 1)
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]; linarith
  have hmul := mul_le_mul_of_nonneg_left hchoose_ge (by positivity : (0 : ℚ) ≤ ((d : ℚ) + 1) / ((d : ℚ) + 2))
  have hrew : (((d : ℚ) + 1) / ((d : ℚ) + 2)) *
      ((1 : ℚ) / ((Nat.factorial (d + 1) : ℚ) * (2 : ℚ) ^ (d + 1))) =
      (((d : ℚ) + 1) / ((d : ℚ) + 2)) / ((Nat.factorial (d + 1) : ℚ) * (2 : ℚ) ^ (d + 1)) := by ring
  rw [hrew] at hmul; exact hmul.trans htail_ge
/-- Exact concrete `𝔽₄, d = 1` witness (`k = 2, m = 4, d = 1`): bias `≤ 1 / 9`, while the Tribes
DNF acceptance gap is `81 / 256` (`> 0`). -/
theorem dett09_thm5_4_gf4_d1_witness :
    IsEpsBiased (dett09PolyBlockDist 2 1 (by decide)) ((1 : ℚ) / 9) ∧
    probEvent (dett09PolyBlockDist 2 1 (by decide)) (tribesDNF (2 ^ 2) 2).eval -
      probEvent (unifDist (Fin (2 ^ 2 * 2) → Bool)) (tribesDNF (2 ^ 2) 2).eval = 81 / 256 := by
  have h := dett09_thm5_4_and_cor5_7_readOnce_dnf_lb 2 1 (by decide) (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · have hb := h.2.2.2.1; norm_num at hb; exact hb
  · have hg := h.2.2.2.2.1; rw [hg]
    have hIcc : Finset.Icc 2 (2 ^ 2) = {2, 3, 4} := by decide
    rw [hIcc]; norm_num [Nat.choose]
end MonicPolyRootLowerBound
/-! ## Section 3: Pure-Integer `MOD_3` Small-Bias Tightness (`Lemma 5.8`, `Theorems 5.9–5.10`, `[DETT09-E4]`) -/
section Mod3SmallBiasTightness
/-- Hamming weight `|{i : Fin n | x i = true}|`. -/
def hammingWeight {n : Nat} (x : Fin n → Bool) : Nat :=
  (Finset.univ.filter (fun i : Fin n => x i = true)).card
/-- Integer `{+1, -1}` character `chiInt S x = ∏_{i ∈ S} (if x i then -1 else 1)`. -/
def chiInt {n : Nat} (S : Finset (Fin n)) (x : Fin n → Bool) : Int :=
  ∏ i ∈ S, if x i then (-1 : Int) else 1
private theorem chiInt_cast_rat {n : Nat} (S : Finset (Fin n)) (x : Fin n → Bool) :
    (chiInt S x : ℚ) = chi S x := by
  unfold chiInt chi boolSign; push_cast
  exact Finset.prod_congr rfl fun i _ => by cases x i <;> simp
/-- Pure-`Int` 3-state residue character sum `u(n, S, r) = ∑_{HW(x) ≡ r (mod 3)} chiInt S x`. -/
def mod3CharSum (n : Nat) (S : Finset (Fin n)) (r : ZMod 3) : Int :=
  ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => (hammingWeight x : ZMod 3) = r), chiInt S x
private def snocBool {n : Nat} (y : Fin n → Bool) (b : Bool) (i : Fin (n + 1)) : Bool :=
  Fin.lastCases b y i
private theorem mod3CharSum_succ (n : Nat) (S : Finset (Fin (n + 1))) (r : ZMod 3) :
    let S' : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.castSucc ∈ S)
    mod3CharSum (n + 1) S r =
      if Fin.last n ∈ S then mod3CharSum n S' r - mod3CharSum n S' (r - 1)
      else mod3CharSum n S' r + mod3CharSum n S' (r - 1) := by
  intro S'
  let e : ((Fin n → Bool) × Bool) ≃ (Fin (n + 1) → Bool) :=
    { toFun := fun q => snocBool q.1 q.2
      invFun := fun x => (fun i => x i.castSucc, x (Fin.last n))
      left_inv := fun ⟨y, b⟩ => by
        ext1
        · funext i; simp [snocBool]
        · simp [snocBool]
      right_inv := fun x => funext fun i => Fin.lastCases (by simp [snocBool]) (fun j => by simp [snocBool]) i }
  have hhw : ∀ (y : Fin n → Bool) (b : Bool),
      hammingWeight (snocBool y b) = hammingWeight y + if b then 1 else 0 := fun y b => by
    unfold hammingWeight
    have hsplit : Finset.univ.filter (fun i : Fin (n + 1) => snocBool y b i = true) =
        (Finset.univ.filter (fun i : Fin n => y i = true)).map Fin.castSuccEmb ∪
        (if b then {Fin.last n} else ∅) := by
      ext i; rw [Finset.mem_filter, Finset.mem_union, Finset.mem_map]
      refine Fin.lastCases ?_ ?_ i
      · cases b <;> simp [snocBool, Fin.castSucc_ne_last]
      · intro j; cases b <;> simp [snocBool, Fin.castSucc_ne_last]
    have hdisj : Disjoint ((Finset.univ.filter (fun i : Fin n => y i = true)).map Fin.castSuccEmb)
        (if b then {Fin.last n} else ∅) := by
      cases b
      · simp
      · simp only [↓reduceIte]; rw [Finset.disjoint_singleton_right]; simp [Fin.castSucc_ne_last]
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map]; cases b <;> simp
  have hchi : ∀ (y : Fin n → Bool) (b : Bool),
      chiInt S (snocBool y b) =
        (if Fin.last n ∈ S then (if b then (-1 : Int) else 1) else 1) * chiInt S' y := fun y b => by
    have h1 : chiInt S (snocBool y b) =
        ∏ i : Fin (n + 1), if i ∈ S then (if snocBool y b i then (-1 : Int) else 1) else 1 := by
      symm; rw [← Finset.prod_filter, show Finset.univ.filter (fun i : Fin (n + 1) => i ∈ S) = S by ext; simp]
      rfl
    rw [h1, Fin.prod_univ_castSucc]
    have h2 : ∏ i : Fin n, (if i.castSucc ∈ S then (if snocBool y b i.castSucc then (-1 : Int) else 1) else 1) =
        chiInt S' y := by
      rw [← Finset.prod_filter]
      exact Finset.prod_congr rfl fun i _ => by simp [snocBool]
    rw [h2]; simp [snocBool, mul_comm]
  unfold mod3CharSum
  rw [Finset.sum_filter, ← Fintype.sum_equiv e
    (fun q => if (hammingWeight (e q) : ZMod 3) = r then chiInt S (e q) else 0)
    (fun x => if (hammingWeight x : ZMod 3) = r then chiInt S x else 0) (fun _ => rfl),
    Fintype.sum_prod_type]
  have hbool : ∀ y : Fin n → Bool,
      ∑ b : Bool, (if (hammingWeight (snocBool y b) : ZMod 3) = r then chiInt S (snocBool y b) else 0) =
        (if (hammingWeight y : ZMod 3) = r then chiInt S' y else 0) +
        (if Fin.last n ∈ S then -1 else 1) *
          (if (hammingWeight y : ZMod 3) = r - 1 then chiInt S' y else 0) := fun y => by
    rw [Fintype.sum_bool]
    have h0 : hammingWeight (snocBool y false) = hammingWeight y := by simp [hhw]
    have h1 : (hammingWeight (snocBool y true) : ZMod 3) = r ↔ (hammingWeight y : ZMod 3) = r - 1 := by
      rw [hhw]; simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]
      exact ⟨fun h => eq_sub_of_add_eq h, fun h => by rw [h, sub_add_cancel]⟩
    have hc0 : chiInt S (snocBool y false) = chiInt S' y := by rw [hchi]; simp
    have hc1 : chiInt S (snocBool y true) = (if Fin.last n ∈ S then -1 else 1) * chiInt S' y := by
      rw [hchi]; simp
    rw [h0, hc0, hc1]
    by_cases hr1 : (hammingWeight y : ZMod 3) = r - 1
    · rw [ite_eq_left (h1.mpr hr1), ite_eq_left hr1]; ring
    · rw [ite_eq_right (fun h => hr1 (h1.mp h)), ite_eq_right hr1]; ring
  dsimp only [e, Equiv.coe_fn_mk]
  simp_rw [hbool]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, ← Finset.sum_filter]
  split_ifs <;> ring
/-- **Pure-`Int` 3-State Quadratic Invariant (`DETT09 Lemma 5.8` Core):**
1. For `S = ∅`: `u₀ + u₁ + u₂ = 2 ^ n` and `(u₀ - u₁)² + (u₁ - u₂)² + (u₂ - u₀)² = 2`.
2. For `S ≠ ∅`: `u₀ + u₁ + u₂ = 0` and `u₀² + u₁² + u₂² = 2 * 3 ^ (S.card - 1)`. -/
theorem mod3CharSum_exact_invariants :
    ∀ (n : Nat) (S : Finset (Fin n)),
      let u0 := mod3CharSum n S 0
      let u1 := mod3CharSum n S 1
      let u2 := mod3CharSum n S 2
      (S = ∅ → u0 + u1 + u2 = (2 : Int) ^ n ∧ (u0 - u1) ^ 2 + (u1 - u2) ^ 2 + (u2 - u0) ^ 2 = 2) ∧
      (S ≠ ∅ → u0 + u1 + u2 = 0 ∧ u0 ^ 2 + u1 ^ 2 + u2 ^ 2 = 2 * (3 : Int) ^ (S.card - 1))
  | 0, S => by
      have hSe : S = ∅ := Finset.eq_empty_of_isEmpty S; subst hSe
      refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
      have h0 : mod3CharSum 0 ∅ 0 = 1 := by decide
      have h1 : mod3CharSum 0 ∅ 1 = 0 := by decide
      have h2 : mod3CharSum 0 ∅ 2 = 0 := by decide
      rw [h0, h1, h2]; norm_num
  | n + 1, S => by
      let S' : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.castSucc ∈ S)
      have hih := mod3CharSum_exact_invariants n S'
      have hu0 := mod3CharSum_succ n S 0
      have hu1 := mod3CharSum_succ n S 1
      have hu2 := mod3CharSum_succ n S 2
      rw [show (0 : ZMod 3) - 1 = 2 by decide] at hu0
      rw [show (1 : ZMod 3) - 1 = 0 by decide] at hu1
      rw [show (2 : ZMod 3) - 1 = 1 by decide] at hu2
      have hcardS : S.card = S'.card + if Fin.last n ∈ S then 1 else 0 := by
        have hpart : S = S'.map Fin.castSuccEmb ∪ (if Fin.last n ∈ S then {Fin.last n} else ∅) := by
          ext i; refine Fin.lastCases ?_ ?_ i
          · by_cases h : Fin.last n ∈ S <;> simp [h]
          · intro j; by_cases h : Fin.last n ∈ S <;> simp [h, S', Fin.castSucc_ne_last]
        have hdisj : Disjoint (S'.map Fin.castSuccEmb) (if Fin.last n ∈ S then {Fin.last n} else ∅) := by
          by_cases h : Fin.last n ∈ S <;> simp [h, Fin.castSucc_ne_last]
        rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_map]
        by_cases h : Fin.last n ∈ S <;> simp [h]
      constructor
      · intro hSe
        have hlast : Fin.last n ∉ S := by simp [hSe]
        have hS'e : S' = ∅ := by ext i; simp [S', hSe]
        obtain ⟨hsum, hq⟩ := hih.1 hS'e
        simp only [hlast, ↓reduceIte] at hu0 hu1 hu2
        rw [hu0, hu1, hu2, pow_succ']; constructor <;> linarith [hq]
      · intro hSne
        by_cases hlast : Fin.last n ∈ S
        · simp only [hlast, ↓reduceIte] at hu0 hu1 hu2 hcardS
          by_cases hS'e : S' = ∅
          · obtain ⟨_, hq⟩ := hih.1 hS'e
            have hcard1 : S.card = 1 := by rw [hcardS, hS'e]; simp
            rw [hu0, hu1, hu2, hcard1]; refine ⟨by ring, ?_⟩; norm_num; linarith [hq]
          · obtain ⟨hsum, hq⟩ := hih.2 hS'e
            have hpos : 1 ≤ S'.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS'e)
            have hpow : (3 : Int) ^ (S.card - 1) = 3 * (3 : Int) ^ (S'.card - 1) := by
              rw [hcardS, show S'.card + 1 - 1 = (S'.card - 1) + 1 by omega, pow_succ']
            rw [hu0, hu1, hu2, hpow]; exact ⟨by ring, by nlinarith [hq, hsum]⟩
        · simp only [hlast, ↓reduceIte] at hu0 hu1 hu2 hcardS
          have hS'ne : S' ≠ ∅ := fun hS'e => hSne (Finset.card_eq_zero.mp (by rw [hcardS, hS'e]; simp))
          obtain ⟨hsum, hq⟩ := hih.2 hS'ne
          rw [hu0, hu1, hu2, hcardS, add_zero]; exact ⟨by linarith, by nlinarith [hq, hsum]⟩
/-- Exact Hamming-weight residue bounds: `|3 c₀ - 2 ^ n| ≤ 2`, `4 c₀ ≥ 2 ^ n` for ALL `n`, and
`3 d₀ ≥ 2 * 2 ^ n - 2` (`d₀ = |{x : HW(x) % 3 ≠ 0}|`). -/
theorem mod3_zero_and_nonzero_counts (n : Nat) :
    let c0 := (Finset.univ.filter (fun x : Fin n → Bool => hammingWeight x % 3 = 0)).card
    let d0 := (Finset.univ.filter (fun x : Fin n → Bool => hammingWeight x % 3 ≠ 0)).card
    c0 + d0 = 2 ^ n ∧ ((3 * (c0 : Int) - (2 : Int) ^ n) ^ 2 ≤ 4) ∧
    2 ^ n ≤ 4 * c0 ∧ 2 * (2 : Int) ^ n - 2 ≤ 3 * (d0 : Int) := by
  intro c0 d0
  have hc0_eq : (c0 : Int) = mod3CharSum n ∅ 0 := by
    unfold c0 mod3CharSum
    have hfilt : Finset.univ.filter (fun x : Fin n → Bool => hammingWeight x % 3 = 0) =
        Finset.univ.filter (fun x : Fin n → Bool => (hammingWeight x : ZMod 3) = 0) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZMod.natCast_eq_zero_iff]
      exact Nat.dvd_iff_mod_eq_zero.symm
    rw [hfilt]; simp [chiInt]
  have hpart : c0 + d0 = 2 ^ n := by
    have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n → Bool))
      (fun x => hammingWeight x % 3 = 0) (fun _ => (1 : Nat))
    simpa [c0, d0, Fintype.card_pi, Fintype.card_bool] using h
  obtain ⟨hsum, hq⟩ := (mod3CharSum_exact_invariants n ∅).1 rfl
  have hsq4 : (3 * (c0 : Int) - (2 : Int) ^ n) ^ 2 ≤ 4 := by
    rw [hc0_eq]
    have hid : (3 * mod3CharSum n ∅ 0 - (mod3CharSum n ∅ 0 + mod3CharSum n ∅ 1 + mod3CharSum n ∅ 2)) ^ 2 +
        3 * (mod3CharSum n ∅ 1 - mod3CharSum n ∅ 2) ^ 2 =
        2 * ((mod3CharSum n ∅ 0 - mod3CharSum n ∅ 1) ^ 2 +
          (mod3CharSum n ∅ 1 - mod3CharSum n ∅ 2) ^ 2 +
          (mod3CharSum n ∅ 2 - mod3CharSum n ∅ 0) ^ 2) := by ring
    rw [hsum, hq] at hid; nlinarith [sq_nonneg (mod3CharSum n ∅ 1 - mod3CharSum n ∅ 2)]
  have h3c_lo : (2 : Int) ^ n - 2 ≤ 3 * (c0 : Int) := by nlinarith
  have h3c_hi : 3 * (c0 : Int) ≤ (2 : Int) ^ n + 2 := by nlinarith
  have h4c : 2 ^ n ≤ 4 * c0 := by
    by_cases hn : 3 ≤ n
    · have h2n8 : (8 : Int) ≤ (2 : Int) ^ n := by
        exact_mod_cast (by calc 8 = 2 ^ 3 := rfl
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn)
      have h4cI : (2 : Int) ^ n ≤ 4 * (c0 : Int) := by linarith
      exact_mod_cast h4cI
    · dsimp only [c0]
      match n, hn with
      | 0, _ => decide
      | 1, _ => decide
      | 2, _ => decide
      | n + 3, h => omega
  have h3d : 2 * (2 : Int) ^ n - 2 ≤ 3 * (d0 : Int) := by
    have hpI : (c0 : Int) + (d0 : Int) = (2 : Int) ^ n := by exact_mod_cast hpart
    linarith
  exact ⟨hpart, hsq4, h4c, h3d⟩
/-- Uniform distribution on `{x ∈ {0,1}^n : hammingWeight x % 3 ≠ 0}` (`n ≥ 2`, `DETT09 Lemma 5.8`). -/
def mod3NonzeroDist (n : Nat) (hn : 2 ≤ n) : QDist (Fin n → Bool) where
  p x := if hammingWeight x % 3 ≠ 0 then
    (((Finset.univ.filter (fun y : Fin n → Bool => hammingWeight y % 3 ≠ 0)).card : ℚ))⁻¹ else 0
  nonneg x := by split_ifs <;> positivity
  sum_one := by
    have hpos : 0 < (Finset.univ.filter (fun y : Fin n → Bool => hammingWeight y % 3 ≠ 0)).card := by
      have h3d := (mod3_zero_and_nonzero_counts n).2.2.2
      have h2n4 : (4 : Int) ≤ (2 : Int) ^ n := by
        exact_mod_cast (by calc 4 = 2 ^ 2 := rfl
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn)
      have hdI : (0 : Int) < ((Finset.univ.filter (fun y : Fin n → Bool => hammingWeight y % 3 ≠ 0)).card : Int) := by
        linarith
      exact_mod_cast hdI
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hne : ((Finset.univ.filter (fun y : Fin n → Bool => hammingWeight y % 3 ≠ 0)).card : ℚ) ≠ 0 := by
      exact_mod_cast hpos.ne'
    field_simp [hne]
/-- **DETT09 Lemma 5.8 (Pure-Integer/Rational Small-Bias Bound for `MOD_3`):**
For every `n ≥ 2` and every nonempty parity `S : Finset (Fin n)`:
1. `(expect (mod3NonzeroDist n hn) (chi S)) ^ 2 ≤ (16 / 9) * (3 / 4) ^ n`.
2. `|expect (mod3NonzeroDist n hn) (chi S)| ≤ (4 / 3) * (3 / 4) ^ (n / 2)` (rational `ε`-bias). -/
theorem lemma5_8_mod3_bias (n : Nat) (hn : 2 ≤ n) :
    (∀ S : Finset (Fin n), S ≠ ∅ →
      (expect (mod3NonzeroDist n hn) (chi S)) ^ 2 ≤ ((16 : ℚ) / 9) * ((3 : ℚ) / 4) ^ n) ∧
    IsEpsBiased (mod3NonzeroDist n hn) (((4 : ℚ) / 3) * ((3 : ℚ) / 4) ^ (n / 2)) := by
  have hsq : ∀ S : Finset (Fin n), S ≠ ∅ →
      (expect (mod3NonzeroDist n hn) (chi S)) ^ 2 ≤ ((16 : ℚ) / 9) * ((3 : ℚ) / 4) ^ n := by
    intro S hS
    let Dset := Finset.univ.filter (fun x : Fin n → Bool => hammingWeight x % 3 ≠ 0)
    have h2n4 : (4 : Int) ≤ (2 : Int) ^ n := by
      exact_mod_cast (by calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn)
    have hd_ge : (2 : ℚ) ^ n / 2 ≤ (Dset.card : ℚ) := by
      have h3d := (mod3_zero_and_nonzero_counts n).2.2.2
      have h2d : (2 : Int) ^ n ≤ 2 * (Dset.card : Int) := by linarith
      have hq : (2 : ℚ) ^ n ≤ 2 * (Dset.card : ℚ) := by exact_mod_cast h2d
      linarith
    have hsum_d : ∑ x ∈ Dset, chi S x = -(mod3CharSum n S 0 : ℚ) := by
      have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun x : Fin n → Bool => hammingWeight x % 3 = 0) (fun x => chi S x)
      rw [sum_chi_eq_zero hS] at hsplit
      have hfilt : Finset.univ.filter (fun x : Fin n → Bool => hammingWeight x % 3 = 0) =
          Finset.univ.filter (fun x : Fin n → Bool => (hammingWeight x : ZMod 3) = 0) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZMod.natCast_eq_zero_iff]
        exact Nat.dvd_iff_mod_eq_zero.symm
      have hmod : ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => hammingWeight x % 3 = 0), chi S x =
          (mod3CharSum n S 0 : ℚ) := by
        rw [hfilt]; unfold mod3CharSum; push_cast
        exact Finset.sum_congr rfl fun x _ => (chiInt_cast_rat S x).symm
      rw [hmod] at hsplit; dsimp [Dset]; linarith
    have hexp : expect (mod3NonzeroDist n hn) (chi S) = -(mod3CharSum n S 0 : ℚ) / (Dset.card : ℚ) := by
      unfold expect mod3NonzeroDist; dsimp only [Dset]
      rw [← hsum_d, div_eq_inv_mul, Finset.mul_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    obtain ⟨hsumS, hqS⟩ := (mod3CharSum_exact_invariants n S).2 hS
    have hu0_sq : 9 * (mod3CharSum n S 0) ^ 2 ≤ 4 * (3 : Int) ^ n := by
      have h3u : 3 * (mod3CharSum n S 0) ^ 2 ≤ 2 * (2 * (3 : Int) ^ (S.card - 1)) := by
        have hid : 3 * (mod3CharSum n S 0) ^ 2 + (mod3CharSum n S 1 - mod3CharSum n S 2) ^ 2 =
            2 * ((mod3CharSum n S 0) ^ 2 + (mod3CharSum n S 1) ^ 2 + (mod3CharSum n S 2) ^ 2) -
              (mod3CharSum n S 1 + mod3CharSum n S 2 - mod3CharSum n S 0) *
                (mod3CharSum n S 0 + mod3CharSum n S 1 + mod3CharSum n S 2) := by ring
        rw [hsumS, hqS] at hid; nlinarith [sq_nonneg (mod3CharSum n S 1 - mod3CharSum n S 2)]
      have hSpos : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
      have hSle : S.card ≤ n := (Finset.card_le_univ S).trans (by simp)
      have hpow : 3 * (3 : Int) ^ (S.card - 1) ≤ (3 : Int) ^ n := by
        rw [← pow_succ', Nat.sub_add_cancel hSpos]
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 3) hSle
      linarith
    have hu0Q : 9 * (mod3CharSum n S 0 : ℚ) ^ 2 ≤ 4 * (3 : ℚ) ^ n := by exact_mod_cast hu0_sq
    have hd_sq : (4 : ℚ) ^ n / 4 ≤ (Dset.card : ℚ) ^ 2 := by
      have h4 : (4 : ℚ) ^ n = ((2 : ℚ) ^ n) ^ 2 := by
        rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
      rw [h4]; nlinarith [show (0 : ℚ) < (2 : ℚ) ^ n / 2 by positivity]
    have hdpos : (0 : ℚ) < (Dset.card : ℚ) := lt_of_lt_of_le (by positivity) hd_ge
    rw [hexp, div_pow, neg_sq, div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : 9 * (mod3CharSum n S 0 : ℚ) ^ 2 * (4 : ℚ) ^ n ≤ 4 * (3 : ℚ) ^ n * (4 * (Dset.card : ℚ) ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_right hu0Q (by positivity : (0 : ℚ) ≤ (4 : ℚ) ^ n)
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    linarith
  refine ⟨hsq, fun S hS => ?_⟩
  have h1 := hsq S hS
  have hpow : ((3 : ℚ) / 4) ^ n ≤ (((3 : ℚ) / 4) ^ (n / 2)) ^ 2 := by
    rw [← pow_mul, mul_comm (n / 2) 2]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 2 * (n / 2) ≤ n)
  have hsq_le : (expect (mod3NonzeroDist n hn) (chi S)) ^ 2 ≤
      (((4 : ℚ) / 3) * ((3 : ℚ) / 4) ^ (n / 2)) ^ 2 := by
    rw [show (((4 : ℚ) / 3) * ((3 : ℚ) / 4) ^ (n / 2)) ^ 2 =
      ((16 : ℚ) / 9) * (((3 : ℚ) / 4) ^ (n / 2)) ^ 2 by ring]
    exact h1.trans (mul_le_mul_of_nonneg_left hpow (by norm_num))
  have hnn : (0 : ℚ) ≤ ((4 : ℚ) / 3) * ((3 : ℚ) / 4) ^ (n / 2) := by positivity
  rw [← sq_abs] at hsq_le
  nlinarith [abs_nonneg (expect (mod3NonzeroDist n hn) (chi S))]
/-- Full-width minterm encoding a concrete Boolean vector `v : Fin ℓ → Bool` inside block `i` of
`Fin (t * ℓ)`. -/
def blockMinterm (t ℓ : Nat) (i : Fin t) (v : Fin ℓ → Bool) : Term (t * ℓ) :=
  (List.finRange ℓ).map (fun j => Lit.mk (blockIdx t ℓ i j) (v j))
private theorem blockMinterm_eval (t ℓ : Nat) (i : Fin t) (v : Fin ℓ → Bool)
    (xs : Fin t → Fin ℓ → Bool) :
    (blockMinterm t ℓ i v).eval (blockConcatEquiv t ℓ xs) = true ↔ xs i = v := by
  unfold Boppana97DNFInfluenceBoundCore.Term.eval blockMinterm
  simp only [List.all_map, List.all_eq_true, List.mem_finRange, true_and, Function.comp_apply,
    Lit.eval, blockConcatEquiv_apply]
  exact ⟨fun h => funext fun j => by have hj := h j; cases hv : v j <;> cases hx : xs i j <;> simp_all,
    fun h j => by rw [h]; cases v j <;> simp⟩
/-- Block-`MOD_3` DNF `⋁_{i < t} (HW(x^{(i)}) % 3 ≠ 0)` on `t * ℓ` bits (`DETT09 Theorem 5.9`):
each block is represented by all width-`ℓ` minterms whose Hamming weight is `≢ 0 (mod 3)`. -/
noncomputable def mod3BlockDNF (t ℓ : Nat) : DNF (t * ℓ) :=
  let nonzeroVecs : List (Fin ℓ → Bool) :=
    (Finset.univ.filter (fun v : Fin ℓ → Bool => hammingWeight v % 3 ≠ 0)).toList
  (List.finRange t).flatMap (fun i => nonzeroVecs.map (blockMinterm t ℓ i))
private theorem list_map_const_sum {α : Type} (c : Nat) :
    ∀ l : List α, (l.map (fun _ => c)).sum = l.length * c
  | [] => by simp
  | _ :: l => by simp [list_map_const_sum c l, Nat.succ_mul, Nat.add_comm]
/-- Syntactic and semantic specifications of `mod3BlockDNF t ℓ`:
`≤ t * 2 ^ ℓ` terms, width `ℓ`, evaluating to `true` iff some block has `HW ≢ 0 (mod 3)`. -/
theorem mod3BlockDNF_specs (t ℓ : Nat) :
    (mod3BlockDNF t ℓ).length ≤ t * 2 ^ ℓ ∧ (mod3BlockDNF t ℓ).hasWidth ℓ ∧
    (mod3BlockDNF t ℓ).hasVarWidth ℓ ∧
    ∀ xs : Fin t → Fin ℓ → Bool,
      (mod3BlockDNF t ℓ).eval (blockConcatEquiv t ℓ xs) = true ↔
        ∃ i : Fin t, hammingWeight (xs i) % 3 ≠ 0 := by
  let nonzeroSet := Finset.univ.filter (fun v : Fin ℓ → Bool => hammingWeight v % 3 ≠ 0)
  have hlen : (mod3BlockDNF t ℓ).length ≤ t * 2 ^ ℓ := by
    unfold mod3BlockDNF
    simp only [List.length_flatMap, List.map_map, Function.comp_def, List.length_map,
      Finset.length_toList]
    rw [list_map_const_sum, List.length_finRange]
    exact Nat.mul_le_mul_left t ((Finset.card_le_univ _).trans (by simp [Fintype.card_pi, Fintype.card_bool]))
  have hw : (mod3BlockDNF t ℓ).hasWidth ℓ := by
    intro T hT; unfold mod3BlockDNF at hT
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hT
    obtain ⟨i, v, _, rfl⟩ := hT; simp [blockMinterm]
  have hvw : (mod3BlockDNF t ℓ).hasVarWidth ℓ := fun T hT => by
    unfold Boppana97DNFInfluenceBoundCore.Term.vars
    exact (List.toFinset_card_le _).trans (by simp [hw T hT])
  have heval : ∀ xs : Fin t → Fin ℓ → Bool,
      (mod3BlockDNF t ℓ).eval (blockConcatEquiv t ℓ xs) = true ↔
        ∃ i : Fin t, hammingWeight (xs i) % 3 ≠ 0 := by
    intro xs; unfold Boppana97DNFInfluenceBoundCore.DNF.eval mod3BlockDNF
    simp only [List.any_eq_true, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
      Finset.mem_toList, Finset.mem_filter, Finset.mem_univ]
    exact ⟨fun ⟨_, ⟨i, v, hv, rfl⟩, hTx⟩ => ⟨i, (blockMinterm_eval t ℓ i v xs).mp hTx ▸ hv⟩,
      fun ⟨i, hi⟩ => ⟨blockMinterm t ℓ i (xs i), ⟨i, xs i, hi, rfl⟩, (blockMinterm_eval t ℓ i (xs i) xs).mpr rfl⟩⟩
  exact ⟨hlen, hw, hvw, heval⟩
private theorem hammingWeight_blockConcat (t ℓ : Nat) (xs : Fin t → Fin ℓ → Bool) :
    hammingWeight (blockConcatEquiv t ℓ xs) = ∑ i : Fin t, hammingWeight (xs i) := by
  unfold hammingWeight
  have h1 : ∀ n (y : Fin n → Bool),
      (Finset.univ.filter (fun j : Fin n => y j = true)).card =
        ∑ j : Fin n, if y j = true then 1 else 0 := fun _ _ => by rw [Finset.card_filter]
  rw [h1, ← Fintype.sum_equiv finProdFinEquiv
    (fun p : Fin t × Fin ℓ => if blockConcatEquiv t ℓ xs (blockIdx t ℓ p.1 p.2) = true then 1 else 0)
    (fun v : Fin (t * ℓ) => if blockConcatEquiv t ℓ xs v = true then 1 else 0) (fun _ => rfl),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h1]; exact Finset.sum_congr rfl fun j _ => by rw [blockConcatEquiv_apply]
/-- **DETT09 Theorem 5.9 (General DNF Small-Bias Lower Bound via `MOD_3`):**
For every `t, ℓ` with `2 ≤ t * ℓ`, on `n = t * ℓ` bits:
1. `F := mod3BlockDNF t ℓ` has `≤ t * 2 ^ ℓ` terms and width `ℓ`.
2. `D := mod3NonzeroDist (t * ℓ) hn` is `((4/3) * (3/4) ^ ((t * ℓ) / 2))`-biased (with exact squared
   bias `≤ (16/9) * (3/4) ^ (t * ℓ)`).
3. `probEvent D F.eval = 1` while `probEvent U F.eval ≤ 1 - (1 / 4) ^ t`, so
   `|probEvent D F.eval - probEvent U F.eval| ≥ (1 / 4) ^ t`. -/
theorem dett09_thm5_9_mod3_dnf_lb (t ℓ : Nat) (hn : 2 ≤ t * ℓ) :
    let n := t * ℓ
    let D := mod3NonzeroDist n hn
    let F := mod3BlockDNF t ℓ
    F.length ≤ t * 2 ^ ℓ ∧ F.hasWidth ℓ ∧
    (∀ S : Finset (Fin n), S ≠ ∅ →
      (expect D (chi S)) ^ 2 ≤ ((16 : ℚ) / 9) * ((3 : ℚ) / 4) ^ n) ∧
    IsEpsBiased D (((4 : ℚ) / 3) * ((3 : ℚ) / 4) ^ (n / 2)) ∧
    probEvent D F.eval = 1 ∧
    probEvent (unifDist (Fin n → Bool)) F.eval ≤ 1 - ((1 : ℚ) / 4) ^ t ∧
    ((1 : ℚ) / 4) ^ t ≤ |probEvent D F.eval - probEvent (unifDist (Fin n → Bool)) F.eval| := by
  intro n D F
  have hspecs := mod3BlockDNF_specs t ℓ
  have hbias := lemma5_8_mod3_bias n hn
  have hD_one : probEvent D F.eval = 1 := by
    rw [probEvent_dnf_eq_expect]
    have hall : ∀ x : Fin n → Bool, hammingWeight x % 3 ≠ 0 → F.eval x = true := fun x hx => by
      let xs := (blockConcatEquiv t ℓ).symm x
      have hx_eq : blockConcatEquiv t ℓ xs = x := (blockConcatEquiv t ℓ).apply_symm_apply x
      rw [← hx_eq] at hx ⊢; rw [hspecs.2.2.2]
      by_contra hnone; push Not at hnone
      have hdiv : 3 ∣ hammingWeight (blockConcatEquiv t ℓ xs) := by
        rw [hammingWeight_blockConcat]
        exact Finset.dvd_sum fun i _ => Nat.dvd_iff_mod_eq_zero.mpr (hnone i)
      exact hx (Nat.dvd_iff_mod_eq_zero.mp hdiv)
    unfold expect D mod3NonzeroDist; dsimp only
    have hrew : ∀ x : Fin n → Bool,
        (if hammingWeight x % 3 ≠ 0 then
          ((Finset.univ.filter (fun y : Fin n → Bool => hammingWeight y % 3 ≠ 0)).card : ℚ)⁻¹ else 0) *
          dnfEvalQ F x =
        if hammingWeight x % 3 ≠ 0 then
          ((Finset.univ.filter (fun y : Fin n → Bool => hammingWeight y % 3 ≠ 0)).card : ℚ)⁻¹ else 0 := fun x => by
      by_cases hx : hammingWeight x % 3 ≠ 0
      · simp [hx, dnfEvalQ, hall x hx]
      · simp [hx]
    simp_rw [hrew]; exact (mod3NonzeroDist n hn).sum_one
  have hU_le : probEvent (unifDist (Fin n → Bool)) F.eval ≤ 1 - ((1 : ℚ) / 4) ^ t := by
    have hcompl : ((1 : ℚ) / 4) ^ t ≤ probEvent (unifDist (Fin n → Bool)) (fun x => !F.eval x) := by
      have hunif : unifDist (Fin n → Bool) =
          mapDist (blockConcatEquiv t ℓ)
            (prodSeqDist (Fin ℓ → Bool) t (fun _ => unifDist (Fin ℓ → Bool))) := by
        rw [prodSeqDist_unif, mapDist_unif_equiv]
      rw [hunif, probEvent_eq_expect_bool, expect_mapDist]
      have hprod : (fun xs : Fin t → Fin ℓ → Bool =>
            if ((!F.eval (blockConcatEquiv t ℓ xs)) = true) then (1 : ℚ) else 0) =
          fun xs => ∏ i : Fin t, if hammingWeight (xs i) % 3 = 0 then (1 : ℚ) else 0 := by
        funext xs
        by_cases hex : ∃ i : Fin t, hammingWeight (xs i) % 3 ≠ 0
        · obtain ⟨i₀, hi₀⟩ := hex
          rw [(hspecs.2.2.2 xs).mpr ⟨i₀, hi₀⟩]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          symm; exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
        · have hfl : F.eval (blockConcatEquiv t ℓ xs) = false := by
            cases h : F.eval (blockConcatEquiv t ℓ xs)
            · rfl
            · exact absurd ((hspecs.2.2.2 xs).mp h) hex
          rw [hfl]; simp only [Bool.not_false, ↓reduceIte]
          symm; exact Finset.prod_eq_one fun i _ => by
            simp [show hammingWeight (xs i) % 3 = 0 by by_contra hne; exact hex ⟨i, hne⟩]
      rw [hprod, expect_prodSeqDist_prod t (fun _ => unifDist (Fin ℓ → Bool))
        (fun _ y => if hammingWeight y % 3 = 0 then (1 : ℚ) else 0)]
      have hblock : (1 : ℚ) / 4 ≤
          expect (unifDist (Fin ℓ → Bool)) (fun y => if hammingWeight y % 3 = 0 then (1 : ℚ) else 0) := by
        unfold expect unifDist; rw [← Finset.mul_sum, Finset.sum_boole]
        have hcard : (Fintype.card (Fin ℓ → Bool) : ℚ) = (2 : ℚ) ^ ℓ := by
          simp [Fintype.card_pi, Fintype.card_bool]
        rw [hcard]
        have h4c : (2 : ℚ) ^ ℓ ≤
            4 * ((Finset.univ.filter (fun y : Fin ℓ → Bool => hammingWeight y % 3 = 0)).card : ℚ) := by
          exact_mod_cast (mod3_zero_and_nonzero_counts ℓ).2.2.1
        rw [← div_eq_inv_mul, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      calc ((1 : ℚ) / 4) ^ t
          ≤ (expect (unifDist (Fin ℓ → Bool)) (fun y => if hammingWeight y % 3 = 0 then (1 : ℚ) else 0)) ^ t :=
            pow_le_pow_left₀ (by norm_num) hblock t
        _ = ∏ _i : Fin t,
              expect (unifDist (Fin ℓ → Bool)) (fun y => if hammingWeight y % 3 = 0 then (1 : ℚ) else 0) := by
            simp
    linarith [probEvent_compl (unifDist (Fin n → Bool)) F.eval]
  refine ⟨hspecs.1, hspecs.2.1, hbias.1, hbias.2, hD_one, hU_le, ?_⟩
  rw [hD_one, abs_of_nonneg (by linarith [show (0 : ℚ) ≤ ((1 : ℚ) / 4) ^ t by positivity])]; linarith
/-- **DETT09 Corollary 5.10 (`Ω(log²(m / δ))` Small-Bias Tightness for General DNFs):**
Specializing `Theorem 5.9` to `ℓ = t ≥ 2` gives a width-`t` DNF `F` with `≤ t * 2 ^ t` terms and
an `ε`-biased distribution `D` with `ε = (4/3) * (3/4) ^ (t ^ 2 / 2)` (`= 2 ^ (-Ω(log²(m/δ)))`)
that `F` distinguishes from uniform by `≥ δ = 4 ^ (-t)`. -/
theorem dett09_cor5_10_mod3_log_sq_tightness (t : Nat) (ht : 2 ≤ t) :
    let n := t * t
    let hn : 2 ≤ n := by dsimp [n]; nlinarith
    let D := mod3NonzeroDist n hn
    let F := mod3BlockDNF t t
    F.length ≤ t * 2 ^ t ∧ F.hasWidth t ∧
    IsEpsBiased D (((4 : ℚ) / 3) * ((3 : ℚ) / 4) ^ (t ^ 2 / 2)) ∧
    ((1 : ℚ) / 4) ^ t ≤ |probEvent D F.eval - probEvent (unifDist (Fin n → Bool)) F.eval| := by
  intro n hn D F
  have h := dett09_thm5_9_mod3_dnf_lb t t hn
  have hsq : t * t = t ^ 2 := by ring
  refine ⟨h.1, h.2.1, ?_, h.2.2.2.2.2.2⟩
  simpa [D, n, hsq] using h.2.2.2.1
/-- Concrete kernel-checked `decide` witnesses for `MOD_3` quadratic invariant `Q = 2 * 3 ^ (|S| - 1)`
at `n = 3` (`S = ∅` and `S = Finset.univ`). -/
theorem mod3_concrete_n3_witness :
    mod3CharSum 3 ∅ 0 = 2 ∧ mod3CharSum 3 ∅ 1 = 3 ∧ mod3CharSum 3 ∅ 2 = 3 ∧
    mod3CharSum 3 Finset.univ 0 = 0 ∧ mod3CharSum 3 Finset.univ 1 = -3 ∧
    mod3CharSum 3 Finset.univ 2 = 3 ∧
    (mod3CharSum 3 Finset.univ 0) ^ 2 + (mod3CharSum 3 Finset.univ 1) ^ 2 +
      (mod3CharSum 3 Finset.univ 2) ^ 2 = 2 * 3 ^ (3 - 1) := by
  decide
end Mod3SmallBiasTightness
end PNP.DETT09SmallBiasDNFLowerBoundTheorem
