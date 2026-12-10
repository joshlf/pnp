/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HL25ProbablyUniformPRGCore
import PNP.HL25SmallBiasBarrierBase
import PNP.DeterministicQueryLiftingCore
import PNP.BassilySmithShuffleSeparationCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Hoza–Lv (2025) `k`-Wise Probably Uniform PRGs, Decision Trees, & Small-Bias Barriers

Formalizes the main theorems and barrier lower bounds of William M. Hoza and Zelin Lv,
*Fooling Near-Maximal Decision Trees*, APPROX/RANDOM 2025
(`https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2025.35`), ECCC Report `TR25-003` Rev #1
(`https://eccc.weizmann.ac.il/report/2025/003/`):

1. **Explicit `k`-Wise Probably Uniform PRG (`Theorem 1.3`, `Section 1`):**
   - Composes the balanced partition generator (`lemma4_5_balancedPartitionGen`) with the explicit
     generator family (`lemma4_1_genFamily`) and `r` independent `q`-bit seeds (plus a small-`k`
     small-bias fallback when `k < 8 * L`) to obtain an explicit `k`-wise `ε`-probably uniform PRG
     (`hl25ExplicitPRG`) with seed length
     `k + O(k^{2/3} · log^{1/3}(k/ε) + log(1/ε) + log log n) ≤ (1 + α) · k + O_α(log(1/ε) + log log n)`.
2. **Nonexplicit `k`-Wise Probably Uniform PRG (`Proposition 4.6`, `Section 2`):**
   - Proves via `IK10MomentMethodChernoffCore.ik10_chernoff_kl_lower` and `klDiv ≥ ε^2 δ / 2` that
     a nonexplicit `k`-wise `ε`-probably uniform PRG exists with seed length
     `k + log k + 2 log(1/ε) + log log(n/k) + O(1)`.
3. **Subcube Partitions & Fooling Near-Maximal Decision Trees (`Def 5.1`, `Lem 5.2`, `Thm 1.5`,
   `Thm 5.3`, `Section 3`):**
   - Bridges `DeterministicQueryLiftingCore.{SubcubePartition, QueryDT}` to disjunctive subcube
     indicators, proving that every `k`-wise `ε`-probably uniform distribution fools width-`k`
     subcube partitions with error `ε` and size-`m` subcube partitions (hence size-`m` decision
     trees) with error `ε + m · 2^{-(k+1)}`, yielding `theorem1_5_fool_decisionTree` and
     `theorem5_3_fool_subcubePartition`.
4. **Small-Bias Seed Lower Bounds & Classical Barriers (`Def 6.4`, `Thm 6.5`, `Thm 1.7`,
   `Cor 6.6`, & Classical Barriers, `Section 4`):**
   - Formalizes collision probability Fourier bounds (`Thm 6.5` / `Rev #1 7.5`), the
     `s ≥ min{n, 2 log(1/γ)} - log(2/α)` lower bound (`Thm 1.7` / `Rev #1 1.10`), `Cor 6.6`
     (`s ≥ n - 9`), `hl25_consistency_free_barriers`, and `hl25_grand_barrier_synthesis`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.HL25DecisionTreeAndSmallBiasBarrier

open scoped BigOperators
open PNP.HL25ProbablyUniformPRGCore
open PNP.HL25SmallBiasBarrierBase
open PNP.NisanZuckermanExtractorCore
open PNP.GMRTV12PseudorandomRestrictCore
open PNP.DeterministicQueryLiftingCore
open PNP.FiniteSearch (Assignment)
open PNP.GrandBarrierSynthesis (Word)

/-! ## Section 1: Explicit `k`-Wise Probably Uniform PRG (`Theorem 1.3`) -/

section ExplicitPRG

-- Split `Fin (p + q) → Bool` into `(Fin p → Bool) × (Fin q → Bool)`.
private def splitAddBits (p q : Nat) :
    (Fin (p + q) → Bool) ≃ (Fin p → Bool) × (Fin q → Bool) where
  toFun s := (fun i => s ⟨i.1, by omega⟩, fun j => s ⟨p + j.1, by omega⟩)
  invFun pr i := if h : i.1 < p then pr.1 ⟨i.1, h⟩ else pr.2 ⟨i.1 - p, by omega⟩
  left_inv s := by
    funext i
    by_cases h : i.1 < p
    · simp [h]
    · simp only [h, ↓reduceDIte]; congr 1; ext; dsimp; omega
  right_inv pr := by
    rcases pr with ⟨u, v⟩; ext j
    · simp [j.isLt]
    · have hnot : ¬ (p + j.1 < p) := by omega
      simp only [hnot, ↓reduceDIte]; congr 1; ext; dsimp; omega

-- Split `Fin (r * q) → Bool` into `Fin r → Fin q → Bool`.
private def splitProdBits (r q : Nat) :
    (Fin (r * q) → Bool) ≃ (Fin r → Fin q → Bool) where
  toFun s i j := s ⟨i.1 * q + j.1, by
    have h1 : i.1 * q + j.1 < i.1 * q + q := Nat.add_lt_add_left j.isLt _
    have h2 : i.1 * q + q = (i.1 + 1) * q := by ring
    exact lt_of_lt_of_le (h2 ▸ h1) (Nat.mul_le_mul_right q i.isLt)⟩
  invFun f idx :=
    if hq0 : q = 0 then
      False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq idx.isLt (by rw [hq0, Nat.mul_zero])))
    else
      have hlt : idx.1 < q * r := Nat.mul_comm r q ▸ idx.isLt
      f ⟨idx.1 / q, Nat.div_lt_of_lt_mul hlt⟩ ⟨idx.1 % q, Nat.mod_lt idx.1 (Nat.pos_of_ne_zero hq0)⟩
  left_inv s := by
    funext idx
    by_cases hq0 : q = 0
    · exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq idx.isLt (by rw [hq0, Nat.mul_zero])))
    · simp only [hq0, ↓reduceDIte]; congr 1; ext; dsimp
      have hdm := Nat.div_add_mod idx.1 q; rw [Nat.mul_comm] at hdm; exact hdm
  right_inv f := by
    funext i j
    have hq0 : q ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) j.isLt)
    simp only [hq0, ↓reduceDIte]
    have hdiv : (i.1 * q + j.1) / q = i.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div (Nat.pos_of_ne_zero hq0), Nat.div_eq_of_lt j.isLt, add_zero]
    have hmod : (i.1 * q + j.1) % q = j.1 := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    congr 1 <;> ext <;> [exact hdiv; exact hmod]

-- Three-way seed decomposition `(a + h) + r * q`.
private def splitTripleSeed (a h r q : Nat) :
    (Fin ((a + h) + r * q) → Bool) ≃ (Fin a → Bool) × ((Fin h → Bool) × (Fin r → Fin q → Bool)) :=
  (splitAddBits (a + h) (r * q)).trans
    { toFun := fun pr => ((splitAddBits a h pr.1).1, (splitAddBits a h pr.1).2, splitProdBits r q pr.2)
      invFun := fun tr => ((splitAddBits a h).symm (tr.1, tr.2.1), (splitProdBits r q).symm tr.2.2)
      left_inv := fun ⟨_, _⟩ => by simp
      right_inv := fun ⟨_, _, _⟩ => by simp }

/-- Logarithmic scale parameter `L = max 1 ⌈log₂⌈k / ε⌉⌉` used in `Theorem 1.3`. -/
def hl25LogParam (k : Nat) (ε : ℚ) : Nat :=
  max 1 (Nat.clog 2 (Nat.ceil ((k : ℚ) / ε)))

/-- Bucket exponent `b = max 1 (⌊log₂(k / L)⌋ / 3)` used when `8 * L ≤ k`. -/
def hl25BucketsExp (k : Nat) (ε : ℚ) : Nat :=
  max 1 (Nat.log 2 (k / hl25LogParam k ε) / 3)

/-- Explicit seed length of `hl25ExplicitPRG n k ε` (`Theorem 1.3`), dispatching between the
small-bias regime `k < 8 * L` and the balanced-partition + `genFamily` regime `8 * L ≤ k`. -/
def hl25SeedLen (n k : Nat) (ε : ℚ) : Nat :=
  let L := hl25LogParam k ε
  if 8 * L ≤ k then
    let b := hl25BucketsExp k ε
    let r : Nat := 2 ^ b
    let δ := ε / 3
    let k₀ := balancedPartitionGenK0 k b δ
    let ζ := ε / (3 * (r : ℚ))
    (balancedPartitionGenSeedLen n k b δ + genFamilyIndexSeedLen n k₀ ζ) + r * genFamilyQ k₀ ζ
  else
    nnSeedLen n k (ε / (2 : ℚ) ^ k)

/-- **`Theorem 1.3` Explicit `k`-Wise Probably Uniform PRG (`hl25ExplicitPRG`):**
For `8 * L ≤ k`, samples a balanced partition `Z ∼ G_vars`, a generator `g ∼ genFamily`, and `r`
independent `q`-bit seeds `X^{(1)}, ..., X^{(r)}`, outputting `Y_i = g(X^{(Z_i)})_i`.
When `k < 8 * L`, falls back to the `k`-wise `(ε / 2^k)`-biased generator `nnBitGen`. -/
noncomputable def hl25ExplicitPRG (n k : Nat) (ε : ℚ)
    (seed : Fin (hl25SeedLen n k ε) → Bool) : Fin n → Bool :=
  let L := hl25LogParam k ε
  if hbig : 8 * L ≤ k then
    let b := hl25BucketsExp k ε
    let r : Nat := 2 ^ b
    let δ := ε / 3
    let k₀ := balancedPartitionGenK0 k b δ
    let ζ := ε / (3 * (r : ℚ))
    let a := balancedPartitionGenSeedLen n k b δ
    let h := genFamilyIndexSeedLen n k₀ ζ
    let q := genFamilyQ k₀ ζ
    let seed' : Fin ((a + h) + r * q) → Bool := fun idx =>
      seed ⟨idx.1, by
        have hbig' : 8 * hl25LogParam k ε ≤ k := hbig
        dsimp only [hl25SeedLen, L, b, r, δ, k₀, ζ, a, h, q]
        simp only [hbig', ↓reduceIte]; exact idx.isLt⟩
    let parts := splitTripleSeed a h r q seed'
    let Z := balancedPartitionGen n k b δ parts.1
    fun i => genFamily n k₀ ζ parts.2.1 (parts.2.2 (Z i)) i
  else
    let seed' : Fin (nnSeedLen n k (ε / (2 : ℚ) ^ k)) → Bool := fun idx =>
      seed ⟨idx.1, by
        have hnbig' : ¬ 8 * hl25LogParam k ε ≤ k := hbig
        dsimp only [hl25SeedLen, L]
        simp only [hnbig', ↓reduceIte]; exact idx.isLt⟩
    nnBitGen n k (ε / (2 : ℚ) ^ k) seed'

/-- **Correctness of `hl25ExplicitPRG` (`Theorem 1.3`):**
For every `k ≤ n` and `ε ∈ (0, 1]`, `hl25ExplicitPRG n k ε` produces a `k`-wise `ε`-probably
uniform distribution over `{0, 1}^n`. -/
theorem hl25ExplicitPRG_isKWiseProbablyUniform {n k : Nat} (hk : k ≤ n)
    {ε : ℚ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    IsKWiseProbablyUniform
      (mapDist (hl25ExplicitPRG n k ε) (unifDist (Fin (hl25SeedLen n k ε) → Bool))) k ε := by
  refine isKWiseProbablyUniform_of_conjunctions _ hk (le_of_lt hε0) hε1 fun S hScard v => ?_
  let L := hl25LogParam k ε
  let v0 : Fin n → Bool := fun i => if h : i ∈ S then v ⟨i, h⟩ else false
  let indS : (Fin n → Bool) → ℚ := fun y => if (∀ i : S, y i.1 = v i) then 1 else 0
  by_cases hbig : 8 * L ≤ k
  · classical
    let b := hl25BucketsExp k ε; let r : Nat := 2 ^ b; let δ := ε / 3
    let k₀ := balancedPartitionGenK0 k b δ; let ζ := ε / (3 * (r : ℚ))
    let a := balancedPartitionGenSeedLen n k b δ
    let h := genFamilyIndexSeedLen n k₀ ζ; let q := genFamilyQ k₀ ζ
    have hL1 : 1 ≤ L := le_max_left _ _
    have h8r3 : r ^ 3 ≤ k / L := by
      have hlog3 : 3 * b ≤ Nat.log 2 (k / L) := by
        have hkl8 : 8 ≤ k / L := Nat.le_div_iff_mul_le hL1 |>.mpr hbig
        have hlg3 : 3 ≤ Nat.log 2 (k / L) :=
          (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr (by norm_num; exact hkl8)
        change 3 * max 1 (Nat.log 2 (k / L) / 3) ≤ Nat.log 2 (k / L)
        rw [max_eq_right (by omega)]; omega
      calc r ^ 3 = 2 ^ (3 * b) := by dsimp only [r]; rw [← pow_mul]; congr 1; ring
        _ ≤ 2 ^ Nat.log 2 (k / L) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hlog3
        _ ≤ k / L := Nat.pow_log_le_self 2 (by
            have hkl8 : 8 ≤ k / L := Nat.le_div_iff_mul_le hL1 |>.mpr hbig
            omega)
    have hr1 : 1 ≤ r := by dsimp only [r]; exact Nat.one_le_pow b 2 (by decide)
    have hr2 : 2 ≤ r := by
      dsimp only [r, b, hl25BucketsExp]; exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (le_max_left 1 _)
    have hbk : r ≤ k := by
      have h1 : r ≤ r ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) r
      exact le_trans h1 (le_trans h8r3 (Nat.div_le_self k L))
    have hδ0 : 0 < δ := by dsimp only [δ]; linarith
    have hδ1 : δ ≤ 1 := by dsimp only [δ]; linarith
    have hζ0 : 0 < ζ := by dsimp only [ζ]; positivity
    have hζ1 : ζ ≤ 1 := by
      dsimp only [ζ]
      have hrq : (1 : ℚ) ≤ 3 * (r : ℚ) := by exact_mod_cast (by omega : 1 ≤ 3 * r)
      exact div_le_one_of_le₀ (le_trans hε1 hrq) (by positivity)
    let Da := unifDist (Fin a → Bool); let Dh := unifDist (Fin h → Bool)
    let Dx := unifDist (Fin q → Bool); let Dxs := prodSeqDist (Fin q → Bool) r (fun _ => Dx)
    let sLen := hl25SeedLen n k ε
    have hsLen_eq : sLen = (a + h) + r * q := by
      have hbig' : 8 * hl25LogParam k ε ≤ k := hbig
      dsimp only [sLen, hl25SeedLen, b, r, δ, k₀, ζ, a, h, q]
      simp only [hbig', ↓reduceIte]
    let eSeed := (equivBits hsLen_eq).trans (splitTripleSeed a h r q)
    let evalOut : (Fin a → Bool) × ((Fin h → Bool) × (Fin r → Fin q → Bool)) → Fin n → Bool :=
      fun pr i =>
        genFamily n k₀ ζ pr.2.1 (pr.2.2 (balancedPartitionGen n k b δ pr.1 i)) i
    have hgen_eq : ∀ s : Fin sLen → Bool, hl25ExplicitPRG n k ε s = evalOut (eSeed s) := fun s => by
      have hbig' : 8 * hl25LogParam k ε ≤ k := hbig
      funext i; dsimp only [hl25ExplicitPRG, evalOut, eSeed, Equiv.trans, equivBits]
      simp only [hbig', ↓reduceDIte]; rfl
    have hmap_dist : mapDist (hl25ExplicitPRG n k ε) (unifDist (Fin sLen → Bool)) =
        mapDist evalOut (prodDist Da (prodDist Dh Dxs)) := by
      have h1 : mapDist (hl25ExplicitPRG n k ε) (unifDist (Fin sLen → Bool)) =
          mapDist evalOut (mapDist eSeed (unifDist (Fin sLen → Bool))) := by
        rw [mapDist_comp]; congr 1; funext s; exact hgen_eq s
      rw [h1, mapDist_unif_of_bijective eSeed eSeed.bijective]
      have hDxs : Dxs = unifDist (Fin r → Fin q → Bool) := prodSeqDist_unif r
      rw [hDxs, prodDist_unif, prodDist_unif]
    rw [hmap_dist, expect_mapDist, expect_prodDist]
    have hinner_expand : ∀ zSeed : Fin a → Bool,
        (∑ b : (Fin h → Bool) × (Fin r → Fin q → Bool),
          (prodDist Dh Dxs).p b * indS (evalOut (zSeed, b))) =
        ∑ hSeed : Fin h → Bool, Dh.p hSeed *
          ∑ xSeeds : Fin r → Fin q → Bool, Dxs.p xSeeds * indS (evalOut (zSeed, hSeed, xSeeds)) := by
      intro zSeed; rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun hSeed _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun xSeeds _ => ?_
      change (Dh.p hSeed * Dxs.p xSeeds) * _ = _; ring
    dsimp only [indS] at hinner_expand
    simp_rw [hinner_expand]
    let Z := balancedPartitionGen n k b δ
    let Good1 : (Fin a → Bool) → Bool := fun zSeed =>
      decide (∀ j : Fin r, (S.filter fun i => Z zSeed i = j).card ≤ k₀)
    have hbp := lemma4_5_balancedPartitionGen hbk hk hδ0 hδ1 S (le_of_eq hScard)
    have hGood1_prob : 1 - δ ≤ probEvent Da Good1 := hbp
    have hper_good1 : ∀ zSeed : Fin a → Bool, Good1 zSeed = true →
        (1 - δ) * (1 - δ) / (2 : ℚ) ^ k ≤
          ∑ hSeed : Fin h → Bool, Dh.p hSeed *
            ∑ xSeeds : Fin r → Fin q → Bool, Dxs.p xSeeds * indS (evalOut (zSeed, hSeed, xSeeds)) := by
      intro zSeed hz1
      have hz_cap : ∀ j : Fin r, (S.filter fun i => Z zSeed i = j).card ≤ k₀ :=
        decide_eq_true_eq.mp hz1
      let Sj : Fin r → Finset (Fin n) := fun j => S.filter fun i => Z zSeed i = j
      let cj : Fin r → ROClause n := fun j =>
        { lits := (Sj j).toList.map fun i => { var := i, neg := !(v0 i) }
          vars_nodup := by rw [List.map_map]; simpa [Function.comp_def] using Finset.nodup_toList (Sj j) }
      let fj : Fin r → (Fin n → Bool) → ℚ := fun j => termInd (cj j)
      let μj : Fin r → ℚ := fun j => expect (unifDist (Fin n → Bool)) (fj j)
      have hcj_width : ∀ j, (cj j).width = (Sj j).card := fun j => by
        dsimp only [cj, ROClause.width]; rw [List.length_map, Finset.length_toList]
      have hμj_val : ∀ j, μj j = (1 : ℚ) / (2 : ℚ) ^ (Sj j).card := fun j => by
        dsimp only [μj, fj]; rw [expect_unif_termInd, hcj_width j]
      have hsum_Sj : ∑ j : Fin r, (Sj j).card = k := by
        have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin r)) Sj := fun j₁ _ j₂ _ hne => by
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro i hi1 hi2
          exact hne ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi2).2)
        have hbiU : (Finset.univ : Finset (Fin r)).biUnion Sj = S := by
          ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Sj, Finset.mem_filter]
          exact ⟨fun ⟨_, hi, _⟩ => hi, fun hi => ⟨Z zSeed i, hi, rfl⟩⟩
        rw [← Finset.card_biUnion hdisj, hbiU, hScard]
      have hprod_μ : ∏ j : Fin r, μj j = (1 : ℚ) / (2 : ℚ) ^ k := by
        simp_rw [hμj_val, one_div]
        rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, hsum_Sj]
      have hfj_dep : ∀ j, DependsOnlyOn (Sj j) (fj j) := fun j x y hxy => by
        have hev : (cj j).evalTerm x = (cj j).evalTerm y := by
          dsimp only [ROClause.evalTerm, cj]
          refine list_all_congr _ _ _ fun l hl => ?_
          obtain ⟨i, hiL, rfl⟩ := List.mem_map.mp hl
          simp only [Literal.eval, hxy i (Finset.mem_toList.mp hiL)]
        simp [fj, termInd, hev]
      have hfj01 : ∀ j y, fj j y = 0 ∨ fj j y = 1 := fun j y => by
        dsimp only [fj, termInd]; split_ifs <;> simp
      have hfam : ∀ j : Fin r, 1 - ζ ≤ probEvent Dh fun hSeed =>
          decide (|expect Dx (fun x => fj j (genFamily n k₀ ζ hSeed x)) - μj j| ≤ ζ * μj j) :=
        fun j => lemma4_1_genFamily n k₀ hζ0 hζ1 (hz_cap j) (hfj_dep j) (hfj01 j)
      let Badj : Fin r → (Fin h → Bool) → Bool := fun j hSeed =>
        !(decide ((1 - ζ) * μj j ≤ expect Dx (fun x => fj j (genFamily n k₀ ζ hSeed x))))
      have hBadj_le : ∀ j : Fin r, probEvent Dh (Badj j) ≤ ζ := fun j => by
        have hmono : probEvent Dh (Badj j) ≤ probEvent Dh (fun hSeed =>
            !(decide (|expect Dx (fun x => fj j (genFamily n k₀ ζ hSeed x)) - μj j| ≤ ζ * μj j))) := by
          refine probEvent_mono Dh fun hSeed hs => ?_
          simp only [Badj, Bool.not_eq_true', decide_eq_false_iff_not, not_le] at hs ⊢
          linarith [abs_sub_comm (expect Dx fun x => fj j (genFamily n k₀ ζ hSeed x)) (μj j),
            le_abs_self (μj j - expect Dx fun x => fj j (genFamily n k₀ ζ hSeed x))]
        have hcompl : probEvent Dh (fun hSeed =>
            !(decide (|expect Dx (fun x => fj j (genFamily n k₀ ζ hSeed x)) - μj j| ≤ ζ * μj j))) =
            1 - probEvent Dh (fun hSeed =>
              decide (|expect Dx (fun x => fj j (genFamily n k₀ ζ hSeed x)) - μj j| ≤ ζ * μj j)) :=
          probEvent_compl Dh _
        linarith [hmono, hfam j]
      let Good2 : (Fin h → Bool) → Bool := fun hSeed =>
        decide (∀ j : Fin r, (1 - ζ) * μj j ≤ expect Dx (fun x => fj j (genFamily n k₀ ζ hSeed x)))
      have hGood2_prob : 1 - δ ≤ probEvent Dh Good2 := by
        have hsub : probEvent Dh (fun hSeed => !Good2 hSeed) ≤
            probEvent Dh (fun hSeed => (Finset.univ : Finset (Fin r)).attach.toList.any
              fun j => Badj j.1 hSeed) := by
          refine probEvent_mono Dh fun hSeed hnot => ?_
          simp only [Good2, Bool.not_eq_true', decide_eq_false_iff_not, not_forall] at hnot
          obtain ⟨j, hj⟩ := hnot
          exact List.any_eq_true.mpr ⟨⟨j, Finset.mem_univ j⟩,
            Finset.mem_toList.mpr (Finset.mem_attach _ _), by simp [Badj, hj]⟩
        have hsum_bad : ∑ j : Fin r, probEvent Dh (Badj j) ≤ δ := by
          calc ∑ j : Fin r, probEvent Dh (Badj j) ≤ ∑ _j : Fin r, ζ :=
                Finset.sum_le_sum fun j _ => hBadj_le j
            _ = (r : ℚ) * ζ := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ = δ := by dsimp only [ζ, δ]; field_simp [(by positivity : (r : ℚ) ≠ 0)]
        have hcompl := probEvent_compl Dh Good2
        linarith [le_trans hsub (probEvent_any_le Dh Finset.univ Badj)]
      have hprod_ind : ∀ hSeed xSeeds,
          indS (evalOut (zSeed, hSeed, xSeeds)) =
            ∏ j : Fin r, fj j (genFamily n k₀ ζ hSeed (xSeeds j)) := by
        intro hSeed xSeeds
        have hev_iff : (∀ i : S, evalOut (zSeed, hSeed, xSeeds) i.1 = v i) ↔
            ∀ j : Fin r, (cj j).evalTerm (genFamily n k₀ ζ hSeed (xSeeds j)) = true := by
          constructor
          · intro hall j; rw [ROClause.evalTerm, List.all_eq_true]; intro l hl
            obtain ⟨i, hiL, rfl⟩ := List.mem_map.mp hl
            have hiF := Finset.mem_filter.mp (Finset.mem_toList.mp hiL)
            rw [Literal.eval_eq_true_iff, Bool.not_not]
            have hvv : v0 i = v ⟨i, hiF.1⟩ := by simp [v0, hiF.1]
            rw [hvv, ← hall ⟨i, hiF.1⟩]
            dsimp only [evalOut]
            change genFamily n k₀ ζ hSeed (xSeeds j) i = genFamily n k₀ ζ hSeed (xSeeds (Z zSeed i)) i
            rw [hiF.2]
          · intro hcj ⟨i, hiS⟩
            have hcZ := hcj (Z zSeed i)
            rw [ROClause.evalTerm, List.all_eq_true] at hcZ
            have hiL : { var := i, neg := !(v0 i) } ∈ (cj (Z zSeed i)).lits :=
              List.mem_map.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hiS, rfl⟩), rfl⟩
            have hl := hcZ _ hiL; rw [Literal.eval_eq_true_iff, Bool.not_not] at hl
            have hvv : v0 i = v ⟨i, hiS⟩ := by simp [v0, hiS]
            simpa [evalOut, hvv] using hl
        by_cases hall : ∀ i : S, evalOut (zSeed, hSeed, xSeeds) i.1 = v i
        · have h1 : ∀ j, fj j (genFamily n k₀ ζ hSeed (xSeeds j)) = 1 := fun j => by
            dsimp only [fj, termInd]; rw [hev_iff.mp hall j]; rfl
          have hind1 : indS (evalOut (zSeed, hSeed, xSeeds)) = 1 := by
            simp only [indS, eq_true hall, ↓reduceIte]
          rw [hind1]
          exact (Finset.prod_eq_one fun j _ => h1 j).symm
        · have hex_false : ∃ j : Fin r, (cj j).evalTerm (genFamily n k₀ ζ hSeed (xSeeds j)) = false := by
            by_contra hnone; push Not at hnone
            exact hall (hev_iff.mpr fun j => Bool.eq_true_of_not_eq_false (hnone j))
          obtain ⟨j₀, hj₀⟩ := hex_false
          have h0 : fj j₀ (genFamily n k₀ ζ hSeed (xSeeds j₀)) = 0 := by
            dsimp only [fj, termInd]; rw [hj₀]; rfl
          have hind0 : indS (evalOut (zSeed, hSeed, xSeeds)) = 0 := by
            simp only [indS, eq_false hall, ↓reduceIte]
          rw [hind0]
          exact (Finset.prod_eq_zero
            (f := fun j : Fin r => fj j (genFamily n k₀ ζ hSeed (xSeeds j)))
            (Finset.mem_univ j₀) h0).symm
      have hper_good2 : ∀ hSeed : Fin h → Bool, Good2 hSeed = true →
          (1 - δ) / (2 : ℚ) ^ k ≤
            ∑ xSeeds : Fin r → Fin q → Bool, Dxs.p xSeeds * indS (evalOut (zSeed, hSeed, xSeeds)) := by
        intro hSeed hz2
        have hge_j := decide_eq_true_eq.mp hz2
        have hexp_Dxs : (∑ xSeeds : Fin r → Fin q → Bool,
            Dxs.p xSeeds * indS (evalOut (zSeed, hSeed, xSeeds))) =
            ∏ j : Fin r, expect Dx (fun x => fj j (genFamily n k₀ ζ hSeed x)) := by
          change expect Dxs (fun xSeeds => indS (evalOut (zSeed, hSeed, xSeeds))) = _
          simp_rw [hprod_ind hSeed]
          exact expect_prodSeqDist_prod r (fun _ => Dx) (fun j x => fj j (genFamily n k₀ ζ hSeed x))
        rw [hexp_Dxs]
        have hprod_le : (∏ j : Fin r, ((1 - ζ) * μj j)) ≤
            ∏ j : Fin r, expect Dx (fun x => fj j (genFamily n k₀ ζ hSeed x)) :=
          Finset.prod_le_prod₀ (fun j _ => mul_nonneg (sub_nonneg.mpr hζ1)
            (expect_nonneg_rat _ fun y => by cases hfj01 j y with | inl h => simp [h] | inr h => simp [h]))
            (fun j _ => hge_j j)
        have hprod_rhs : (∏ j : Fin r, ((1 - ζ) * μj j)) = (1 - ζ) ^ r * ((1 : ℚ) / (2 : ℚ) ^ k) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hprod_μ]
        have hbern : 1 - δ ≤ (1 - ζ) ^ r := by
          have hrpos_q : (0 : ℚ) < (r : ℚ) := by positivity
          have hζ_eq : ζ = δ / (r : ℚ) := by dsimp only [ζ, δ]; ring
          rw [hζ_eq]; exact one_sub_div_pow_ge (le_of_lt hδ0) hδ1 hr1
        calc (1 - δ) / (2 : ℚ) ^ k = (1 - δ) * ((1 : ℚ) / (2 : ℚ) ^ k) := by ring
          _ ≤ (1 - ζ) ^ r * ((1 : ℚ) / (2 : ℚ) ^ k) :=
              mul_le_mul_of_nonneg_right hbern (by positivity)
          _ = ∏ j : Fin r, ((1 - ζ) * μj j) := hprod_rhs.symm
          _ ≤ _ := hprod_le
      have hinner_nn : ∀ hSeed : Fin h → Bool,
          0 ≤ ∑ xSeeds : Fin r → Fin q → Bool, Dxs.p xSeeds * indS (evalOut (zSeed, hSeed, xSeeds)) :=
        fun hSeed => Finset.sum_nonneg fun xSeeds _ =>
          mul_nonneg (Dxs.nonneg xSeeds) (by dsimp only [indS]; split_ifs <;> norm_num)
      calc (1 - δ) * (1 - δ) / (2 : ℚ) ^ k
          = ((1 - δ) / (2 : ℚ) ^ k) * (1 - δ) := by ring
        _ ≤ ((1 - δ) / (2 : ℚ) ^ k) * probEvent Dh Good2 :=
            mul_le_mul_of_nonneg_left hGood2_prob (by positivity)
        _ = ∑ hSeed : Fin h → Bool,
              if Good2 hSeed = true then Dh.p hSeed * ((1 - δ) / (2 : ℚ) ^ k) else 0 := by
            unfold probEvent; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun hSeed _ => ?_
            split_ifs <;> ring
        _ ≤ ∑ hSeed : Fin h → Bool, Dh.p hSeed *
              ∑ xSeeds : Fin r → Fin q → Bool, Dxs.p xSeeds * indS (evalOut (zSeed, hSeed, xSeeds)) := by
            refine Finset.sum_le_sum fun hSeed _ => ?_
            by_cases hg2 : Good2 hSeed = true
            · simp only [hg2, ↓reduceIte]
              exact mul_le_mul_of_nonneg_left (hper_good2 hSeed hg2) (Dh.nonneg hSeed)
            · simp only [hg2, Bool.false_eq_true, ↓reduceIte]
              exact mul_nonneg (Dh.nonneg hSeed) (hinner_nn hSeed)
    have houter_nn : ∀ zSeed : Fin a → Bool,
        0 ≤ ∑ hSeed : Fin h → Bool, Dh.p hSeed *
          ∑ xSeeds : Fin r → Fin q → Bool, Dxs.p xSeeds * indS (evalOut (zSeed, hSeed, xSeeds)) :=
      fun zSeed => Finset.sum_nonneg fun hSeed _ => mul_nonneg (Dh.nonneg hSeed)
        (Finset.sum_nonneg fun xSeeds _ =>
          mul_nonneg (Dxs.nonneg xSeeds) (by dsimp only [indS]; split_ifs <;> norm_num))
    have h3 : 1 - ε ≤ (1 - δ) * (1 - δ) * (1 - δ) := by
      dsimp only [δ]
      have hcube : (1 - ε / 3) * (1 - ε / 3) * (1 - ε / 3) - (1 - ε) =
          ε ^ 2 * (9 - ε) / 27 := by ring
      have hnn : 0 ≤ ε ^ 2 * (9 - ε) / 27 := by
        have h9 : 0 ≤ 9 - ε := by linarith
        positivity
      linarith
    calc (1 - ε) / (2 : ℚ) ^ k
        ≤ ((1 - δ) * (1 - δ) * (1 - δ)) / (2 : ℚ) ^ k :=
          div_le_div_of_nonneg_right h3 (by positivity)
      _ = ((1 - δ) * (1 - δ) / (2 : ℚ) ^ k) * (1 - δ) := by ring
      _ ≤ ((1 - δ) * (1 - δ) / (2 : ℚ) ^ k) * probEvent Da Good1 :=
          mul_le_mul_of_nonneg_left hGood1_prob (by positivity)
      _ = ∑ zSeed : Fin a → Bool,
            if Good1 zSeed = true then Da.p zSeed * ((1 - δ) * (1 - δ) / (2 : ℚ) ^ k) else 0 := by
          unfold probEvent; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun zSeed _ => ?_
          split_ifs <;> ring
      _ ≤ ∑ zSeed : Fin a → Bool, Da.p zSeed * ∑ hSeed : Fin h → Bool, Dh.p hSeed *
            ∑ xSeeds : Fin r → Fin q → Bool, Dxs.p xSeeds * indS (evalOut (zSeed, hSeed, xSeeds)) := by
          refine Finset.sum_le_sum fun zSeed _ => ?_
          by_cases hg1 : Good1 zSeed = true
          · simp only [hg1, ↓reduceIte]
            exact mul_le_mul_of_nonneg_left (hper_good1 zSeed hg1) (Da.nonneg zSeed)
          · simp only [hg1, Bool.false_eq_true, ↓reduceIte]
            exact mul_nonneg (Da.nonneg zSeed) (houter_nn zSeed)
  · let γ := ε / (2 : ℚ) ^ k
    have hγ0 : 0 < γ := by dsimp only [γ]; positivity
    let sLen := hl25SeedLen n k ε
    have hsLen_eq : sLen = nnSeedLen n k γ := by
      have hnbig' : ¬ 8 * hl25LogParam k ε ≤ k := hbig
      dsimp only [sLen, hl25SeedLen, γ]; simp only [hnbig', ↓reduceIte]
    let eSeed := equivBits hsLen_eq
    have hmap_eq : mapDist (hl25ExplicitPRG n k ε) (unifDist (Fin sLen → Bool)) =
        mapDist (nnBitGen n k γ) (unifDist (Fin (nnSeedLen n k γ) → Bool)) := by
      have hcomp : mapDist (hl25ExplicitPRG n k ε) (unifDist (Fin sLen → Bool)) =
          mapDist (nnBitGen n k γ) (mapDist eSeed (unifDist (Fin sLen → Bool))) := by
        have hnbig' : ¬ 8 * hl25LogParam k ε ≤ k := hbig
        rw [mapDist_comp]; congr 1; funext s; dsimp only [hl25ExplicitPRG]
        simp only [hnbig', ↓reduceDIte]; rfl
      rw [hcomp, mapDist_unif_of_bijective eSeed eSeed.bijective]
    rw [hmap_eq]
    let cS : ROClause n :=
      { lits := S.toList.map fun i => { var := i, neg := !(v0 i) }
        vars_nodup := by rw [List.map_map]; simpa [Function.comp_def] using Finset.nodup_toList S }
    have hcS_width : cS.width = k := by
      dsimp only [cS, ROClause.width]; rw [List.length_map, Finset.length_toList, hScard]
    have hterm_eq : ∀ y : Fin n → Bool, termInd cS y = indS y := fun y => by
      have hev : cS.evalTerm y = true ↔ ∀ i : S, y i.1 = v i := by
        rw [ROClause.evalTerm, List.all_eq_true]; constructor
        · intro hall ⟨i, hiS⟩
          have hl := hall _ (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hiS, rfl⟩)
          rw [Literal.eval_eq_true_iff, Bool.not_not] at hl
          simpa [v0, hiS] using hl
        · intro hall l hl
          obtain ⟨i, hiL, rfl⟩ := List.mem_map.mp hl
          have hiS := Finset.mem_toList.mp hiL
          rw [Literal.eval_eq_true_iff, Bool.not_not]
          simpa [v0, hiS] using hall ⟨i, hiS⟩
      by_cases hy : ∀ i : S, y i.1 = v i
      · have he1 : termInd cS y = 1 := by dsimp only [termInd]; rw [hev.mpr hy]; rfl
        have he2 : indS y = 1 := by simp only [indS, eq_true hy, ↓reduceIte]
        exact he1.trans he2.symm
      · have he1 : termInd cS y = 0 := by
          dsimp only [termInd]
          have hf : cS.evalTerm y = false := Bool.eq_false_iff.mpr fun ht => hy (hev.mp ht)
          rw [hf]; rfl
        have he2 : indS y = 0 := by simp only [indS, eq_false hy, ↓reduceIte]
        exact he1.trans he2.symm
    have hfool := kWiseEpsBiased_fools_conjunction (nnBitGen_isKWiseEpsBiased n k hγ0)
      (le_of_lt hγ0) cS (le_of_eq hcS_width)
    rw [expect_unif_termInd, hcS_width] at hfool
    dsimp only [indS] at hterm_eq
    simp_rw [← hterm_eq]
    have hlo := (abs_sub_le_iff.mp hfool).2
    have hlo' := sub_le_comm.mp hlo
    rw [show (1 : ℚ) / (2 : ℚ) ^ k - γ = (1 - ε) / (2 : ℚ) ^ k from by dsimp only [γ]; ring] at hlo'
    convert hlo'

private theorem nat_le_two_pow : ∀ m : Nat, m ≤ 2 ^ m
  | 0 => Nat.zero_le _
  | m + 1 => by
      have ih := nat_le_two_pow m
      have h1 := Nat.one_le_pow m 2 (by decide)
      rw [Nat.pow_succ, Nat.mul_two]; omega

private theorem nat_le_two_pow_sub_one (u : Nat) (hu : 1 ≤ u) : u ≤ 2 ^ (u - 1) := by
  cases u with
  | zero => omega
  | succ u =>
      rw [Nat.add_sub_cancel]
      induction u with
      | zero => decide
      | succ k ih =>
          have hk : k + 1 ≤ 2 ^ k := ih (by omega)
          rw [Nat.pow_succ, Nat.mul_two]; omega

-- Elementary bound `Nat.clog 2 m ≤ m` for every `m : Nat`.
private theorem clog_two_le_self : ∀ m : Nat, Nat.clog 2 m ≤ m
  | 0 => Nat.zero_le 0
  | 1 => Nat.zero_le 1
  | m + 2 => by
      have hlt : 2 ^ (Nat.clog 2 (m + 2) - 1) < m + 2 := Nat.lt_of_not_ge fun hge => by
        have hle := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hge
        have hpos : 0 < Nat.clog 2 (m + 2) := Nat.clog_pos (by decide) (by omega)
        omega
      have hc := nat_le_two_pow (Nat.clog 2 (m + 2) - 1)
      omega

-- Bound `(Nat.clog 2 (m + 1)) ^ 3 ≤ 8 * max 1 m ^ 2` for all `m : Nat`.
private theorem clog_two_succ_cube_le (m : Nat) : (Nat.clog 2 (m + 1)) ^ 3 ≤ 8 * max 1 m ^ 2 := by
  by_cases hm : m = 0
  · subst hm; decide
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
    rw [max_eq_right hm1]
    by_cases hm8 : m < 8
    · interval_cases m <;> decide
    · let c := Nat.clog 2 (m + 1)
      have hc4 : 4 ≤ c := by
        dsimp only [c]
        have h9 : 2 ^ 3 < m + 1 := by omega
        exact Nat.lt_of_not_ge fun hle => by
          have := le_trans (Nat.le_pow_clog (by decide : 1 < 2) (m + 1))
            (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle)
          omega
      have hpow_lt : 2 ^ (c - 1) < m + 1 := by
        by_contra hge; rw [not_lt] at hge
        have hc_le := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hge
        change c ≤ c - 1 at hc_le; omega
      have hpow_le : 2 ^ (c - 1) ≤ m := by omega
      have hpoly : ∀ k : Nat, 4 ≤ k → k ^ 3 ≤ 8 * 2 ^ (2 * (k - 1)) := fun k hk => by
        induction k, hk using Nat.le_induction with
        | base => decide
        | succ k hk ih =>
            have hk2 : 4 * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right k hk
            have hstep : (k + 1) ^ 3 ≤ 4 * k ^ 3 := by
              rw [show (k + 1) ^ 3 = k ^ 3 + 3 * k ^ 2 + 3 * k + 1 by ring,
                show 4 * k ^ 3 = k ^ 3 + 3 * k * k ^ 2 by ring]
              nlinarith
            have hexp : 2 * (k + 1 - 1) = 2 * (k - 1) + 2 := by omega
            calc (k + 1) ^ 3 ≤ 4 * k ^ 3 := hstep
              _ ≤ 4 * (8 * 2 ^ (2 * (k - 1))) := Nat.mul_le_mul_left 4 ih
              _ = 8 * (2 ^ (2 * (k - 1)) * 2 ^ 2) := by ring
              _ = 8 * 2 ^ (2 * (k + 1 - 1)) := by rw [← pow_add, hexp]
      calc c ^ 3 ≤ 8 * 2 ^ (2 * (c - 1)) := hpoly c hc4
        _ = 8 * (2 ^ (c - 1)) ^ 2 := by rw [mul_comm 2 (c - 1), pow_mul]
        _ ≤ 8 * m ^ 2 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hpow_le 2)

-- Key inequality: for `1 ≤ t ≤ 6 * L` and `1 ≤ L`,
-- `t * clog₂ ⌈k / t⌉ ≤ 6 * L * clog₂ ⌈k / L⌉ + 7 * L`.
private theorem h_mul_clog_div_le {k L t : Nat} (hL1 : 1 ≤ L) (ht1 : 1 ≤ t) (htL : t ≤ 6 * L) :
    t * Nat.clog 2 (Nat.ceil ((k : ℚ) / (t : ℚ))) ≤
      6 * L * Nat.clog 2 (Nat.ceil ((k : ℚ) / (L : ℚ))) + 7 * L := by
  by_cases hlt : t ≤ L
  · have hq1 := Nat.le_ceil ((k : ℚ) / (L : ℚ))
    have hq2 := Nat.le_ceil ((L : ℚ) / (t : ℚ))
    have hceil_mul : Nat.ceil ((k : ℚ) / (t : ℚ)) ≤
        Nat.ceil ((k : ℚ) / (L : ℚ)) * Nat.ceil ((L : ℚ) / (t : ℚ)) := by
      apply Nat.ceil_le.mpr
      have hEq : (k : ℚ) / (t : ℚ) = ((k : ℚ) / (L : ℚ)) * ((L : ℚ) / (t : ℚ)) := by
        have hL0 : (L : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hL1
        field_simp [hL0]
      rw [hEq]; push_cast
      exact mul_le_mul hq1 hq2 (by positivity) (by positivity)
    have hclog_sum : Nat.clog 2 (Nat.ceil ((k : ℚ) / (t : ℚ))) ≤
        Nat.clog 2 (Nat.ceil ((k : ℚ) / (L : ℚ))) +
        Nat.clog 2 (Nat.ceil ((L : ℚ) / (t : ℚ))) := by
      refine le_trans (Nat.clog_mono_right 2 hceil_mul) ?_
      apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1 < 2) _)
        (Nat.le_pow_clog (by decide : 1 < 2) _)
    have hq2_bound : t * Nat.clog 2 (Nat.ceil ((L : ℚ) / (t : ℚ))) ≤ L + t := by
      have h1 := Nat.mul_le_mul_left t (clog_two_le_self (Nat.ceil ((L : ℚ) / (t : ℚ))))
      have hceil_lt : (Nat.ceil ((L : ℚ) / (t : ℚ)) : ℚ) < (L : ℚ) / (t : ℚ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have htp : (0 : ℚ) < (t : ℚ) := by exact_mod_cast ht1
      have hq_mul : (t : ℚ) * (Nat.ceil ((L : ℚ) / (t : ℚ)) : ℚ) < (L : ℚ) + (t : ℚ) := by
        calc (t : ℚ) * (Nat.ceil ((L : ℚ) / (t : ℚ)) : ℚ)
            < (t : ℚ) * ((L : ℚ) / (t : ℚ) + 1) := mul_lt_mul_of_pos_left hceil_lt htp
          _ = (L : ℚ) + (t : ℚ) := by field_simp [ne_of_gt htp]
      have hnat_mul : t * Nat.ceil ((L : ℚ) / (t : ℚ)) ≤ L + t := by
        have hlt_q : ((t * Nat.ceil ((L : ℚ) / (t : ℚ)) : Nat) : ℚ) < ((L + t : Nat) : ℚ) := by
          push_cast; exact hq_mul
        exact Nat.le_of_lt (by exact_mod_cast hlt_q)
      exact le_trans h1 hnat_mul
    have hmul1 : t * Nat.clog 2 (Nat.ceil ((k : ℚ) / (L : ℚ))) ≤
        6 * L * Nat.clog 2 (Nat.ceil ((k : ℚ) / (L : ℚ))) :=
      Nat.mul_le_mul_right _ (by omega)
    calc t * Nat.clog 2 (Nat.ceil ((k : ℚ) / (t : ℚ)))
        ≤ t * (Nat.clog 2 (Nat.ceil ((k : ℚ) / (L : ℚ))) +
            Nat.clog 2 (Nat.ceil ((L : ℚ) / (t : ℚ)))) := Nat.mul_le_mul_left t hclog_sum
      _ = t * Nat.clog 2 (Nat.ceil ((k : ℚ) / (L : ℚ))) +
            t * Nat.clog 2 (Nat.ceil ((L : ℚ) / (t : ℚ))) := Nat.mul_add _ _ _
      _ ≤ 6 * L * Nat.clog 2 (Nat.ceil ((k : ℚ) / (L : ℚ))) + (L + t) :=
          Nat.add_le_add hmul1 hq2_bound
      _ ≤ 6 * L * Nat.clog 2 (Nat.ceil ((k : ℚ) / (L : ℚ))) + 7 * L := by omega
  · have hLt : L ≤ t := Nat.le_of_not_ge hlt
    have hclog_mono : Nat.clog 2 (Nat.ceil ((k : ℚ) / (t : ℚ))) ≤
        Nat.clog 2 (Nat.ceil ((k : ℚ) / (L : ℚ))) := by
      refine Nat.clog_mono_right 2 (Nat.ceil_mono ?_)
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg k) (by exact_mod_cast hL1)
        (by exact_mod_cast hLt)
    exact le_trans (Nat.mul_le_mul htL hclog_mono) (Nat.le_add_right _ _)

private theorem add_cube_le_four_mul (u v : Nat) : (u + v) ^ 3 ≤ 4 * (u ^ 3 + v ^ 3) := by
  zify
  have h : (0 : Int) ≤ 3 * ((u : Int) + (v : Int)) * ((u : Int) - (v : Int)) ^ 2 := by positivity
  linarith

-- Helper 1: parameter bounds in the large-`k` (`8 * L ≤ k`) regime of `hl25SeedLen`.
private theorem hl25_regime_params {k : Nat} {ε : ℚ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hbig : 8 * hl25LogParam k ε ≤ k) :
    let L := hl25LogParam k ε
    let b := hl25BucketsExp k ε
    let r : Nat := 2 ^ b
    let δ := ε / 3
    let h := balancedPartitionExponent b δ
    let t := 2 * h
    let Q := Nat.clog 2 (Nat.ceil ((k : ℚ) / (L : ℚ)))
    1 ≤ L ∧ (k : ℚ) / ε ≤ (2 : ℚ) ^ L ∧ (k : ℚ) ≤ (2 : ℚ) ^ L ∧
    r ^ 3 ≤ k / L ∧ 1 ≤ r ∧ r ≤ k ∧
    1 ≤ t ∧ h ≤ t ∧ t ≤ 6 * L ∧ b ≤ r ∧ b ≤ Q := by
  intro L b r δ h t Q
  have hL1 : 1 ≤ L := le_max_left _ _
  have hke_pow : (k : ℚ) / ε ≤ (2 : ℚ) ^ L := by
    refine le_trans (Nat.le_ceil _) ?_
    exact_mod_cast le_trans (Nat.le_pow_clog (by decide : 1 < 2) _)
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (le_max_right 1 _))
  have hk_powL : (k : ℚ) ≤ (2 : ℚ) ^ L :=
    le_trans ((le_div_iff₀ hε0).mpr (mul_le_of_le_one_right (Nat.cast_nonneg k) hε1)) hke_pow
  have h8r3 : r ^ 3 ≤ k / L := by
    have hkl8 : 8 ≤ k / L := Nat.le_div_iff_mul_le hL1 |>.mpr hbig
    have hlog3 : 3 ≤ Nat.log 2 (k / L) :=
      (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr (by norm_num; exact hkl8)
    have h3b : 3 * b ≤ Nat.log 2 (k / L) := by
      change 3 * max 1 (Nat.log 2 (k / L) / 3) ≤ Nat.log 2 (k / L)
      rw [max_eq_right (by omega)]; omega
    calc r ^ 3 = 2 ^ (3 * b) := by dsimp only [r]; rw [← pow_mul]; congr 1; ring
      _ ≤ 2 ^ Nat.log 2 (k / L) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) h3b
      _ ≤ k / L := Nat.pow_log_le_self 2 (by omega)
  have hr1 : 1 ≤ r := Nat.one_le_pow b 2 (by decide)
  have hbk : r ≤ k := le_trans (Nat.le_self_pow (by decide : 3 ≠ 0) r)
    (le_trans h8r3 (Nat.div_le_self k L))
  have hδ0 : 0 < δ := by dsimp only [δ]; linarith
  have h9r : 9 * (r : ℚ) / ε ≤ (2 : ℚ) ^ (L + 4) := by
    have hle9 : 9 * (r : ℚ) / ε ≤ 9 * ((k : ℚ) / ε) := by
      rw [show 9 * (r : ℚ) / ε = 9 * ((r : ℚ) / ε) by ring,
        show 9 * ((k : ℚ) / ε) = 9 * ((k : ℚ) / ε) by ring]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (by exact_mod_cast hbk) (le_of_lt hε0)) (by norm_num)
    calc 9 * (r : ℚ) / ε ≤ 9 * ((k : ℚ) / ε) := hle9
      _ ≤ 16 * (2 : ℚ) ^ L := mul_le_mul (by norm_num) hke_pow (by positivity) (by norm_num)
      _ = (2 : ℚ) ^ (L + 4) := by rw [pow_add]; norm_num; ring
  have hclog_9r : Nat.clog 2 (Nat.ceil (3 * ((2 ^ b : Nat) : ℚ) / δ)) ≤ L + 4 := by
    have heq : 3 * ((2 ^ b : Nat) : ℚ) / δ = 9 * (r : ℚ) / ε := by dsimp only [δ, r]; push_cast; ring
    rw [heq]; exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.ceil_le.mpr (by exact_mod_cast h9r))
  have ht1 : 1 ≤ t := by dsimp only [t, h, balancedPartitionExponent]; omega
  have hh_le_t : h ≤ t := by dsimp only [t]; omega
  have ht6L : t ≤ 6 * L := by
    have hh_le_3L : h ≤ 3 * L := by dsimp only [h, balancedPartitionExponent]; omega
    dsimp only [t]; omega
  have hb_le_r : b ≤ r := by dsimp only [r]; exact nat_le_two_pow b
  have hb_le_Q : b ≤ Q := by
    have hr_ceil : r ≤ Nat.ceil ((k : ℚ) / (L : ℚ)) := by
      apply Nat.le_of_lt_succ
      have h1 : (r : ℚ) ≤ (k : ℚ) / (L : ℚ) := by
        have : r * L ≤ k := le_trans (Nat.mul_le_mul_right L (le_trans (Nat.le_self_pow
          (by decide : 3 ≠ 0) r) h8r3)) (Nat.div_mul_le_self k L)
        rw [le_div_iff₀ (by exact_mod_cast hL1 : (0 : ℚ) < (L : ℚ))]; exact_mod_cast this
      exact_mod_cast lt_of_le_of_lt (le_trans h1 (Nat.le_ceil _))
        (by norm_num : _ < ((Nat.ceil ((k : ℚ) / (L : ℚ)) : ℚ) + 1))
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (le_trans hr_ceil (Nat.le_pow_clog (by decide : 1 < 2) _))
  exact ⟨hL1, hke_pow, hk_powL, h8r3, hr1, hbk, ht1, hh_le_t, ht6L, hb_le_r, hb_le_Q⟩

-- Helper 2: balanced-partition seed-length and `(L * Q)^3` bounds in the large-`k` regime.
private theorem hl25_balancedPartition_part {n k : Nat} (hk : k ≤ n) {ε : ℚ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hbig : 8 * hl25LogParam k ε ≤ k) :
    let L := hl25LogParam k ε
    let b := hl25BucketsExp k ε
    let δ := ε / 3
    let Q := Nat.clog 2 (Nat.ceil ((k : ℚ) / (L : ℚ)))
    (L * Q) ^ 3 ≤ 64 * k ^ 2 * L ∧
    balancedPartitionGenSeedLen n k b δ ≤
      24 * (L * Q) + 22 * L + 2 * Nat.clog 2 (nnFieldDeg n) + 16 := by
  intro L b δ Q
  let r : Nat := 2 ^ b; let h := balancedPartitionExponent b δ; let t := 2 * h
  have hparams := hl25_regime_params hε0 hε1 hbig
  change 1 ≤ L ∧ (k : ℚ) / ε ≤ (2 : ℚ) ^ L ∧ (k : ℚ) ≤ (2 : ℚ) ^ L ∧
    r ^ 3 ≤ k / L ∧ 1 ≤ r ∧ r ≤ k ∧
    1 ≤ t ∧ h ≤ t ∧ t ≤ 6 * L ∧ b ≤ r ∧ b ≤ Q at hparams
  rcases hparams with ⟨hL1, hke_pow, hk_powL, h8r3, hr1, hbk, ht1, hh_le_t, ht6L, hb_le_r, hb_le_Q⟩
  have hδ0 : 0 < δ := by dsimp only [δ]; linarith
  have hclog_kL_cube : (L * Q) ^ 3 ≤ 64 * k ^ 2 * L := by
    have hceil_le : Nat.ceil ((k : ℚ) / (L : ℚ)) ≤ k / L + 1 := by
      apply Nat.ceil_le.mpr
      have hdm := Nat.div_add_mod k L; have hmod := Nat.mod_lt k hL1
      rw [div_le_iff₀ (by exact_mod_cast hL1 : (0 : ℚ) < (L : ℚ))]
      exact_mod_cast (by rw [add_mul, one_mul, mul_comm (k / L) L]; omega : k ≤ (k / L + 1) * L)
    have h1 := Nat.le_trans (Nat.pow_le_pow_left (Nat.clog_mono_right 2 hceil_le) 3)
      (clog_two_succ_cube_le (k / L))
    rw [max_eq_right (Nat.le_div_iff_mul_le hL1 |>.mpr (by rw [one_mul]; omega))] at h1
    calc (L * Q) ^ 3 = L ^ 3 * Q ^ 3 := by ring
      _ ≤ L ^ 3 * (8 * (k / L) ^ 2) := Nat.mul_le_mul_left _ h1
      _ = 8 * L * (L * (k / L)) ^ 2 := by ring
      _ ≤ 8 * L * k ^ 2 := Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (by rw [mul_comm]; exact Nat.div_mul_le_self k L) 2)
      _ ≤ 64 * k ^ 2 * L := by
          have hnn : 8 * L * k ^ 2 = 8 * (k ^ 2 * L) := by ring
          have hrhs : 64 * k ^ 2 * L = 64 * (k ^ 2 * L) := by ring
          omega
  have hfield_nb : Nat.clog 2 (nnFieldDeg (n * b)) ≤ 1 + Nat.clog 2 (nnFieldDeg n) := by
    have hnb : n * b ≤ n * n := Nat.mul_le_mul_left n (le_trans hb_le_r (le_trans hbk hk))
    have hn_pow : n * n ≤ 2 ^ (2 * nnFieldDeg n) := by
      rw [mul_comm 2 (nnFieldDeg n), pow_mul, sq]
      have hnp := Nat.le_trans (Nat.le_pow_clog (by decide : 1 < 2) n)
        (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (le_max_right 1 (Nat.clog 2 n)))
      exact Nat.mul_le_mul hnp hnp
    have hclog_nb : Nat.clog 2 (n * b) ≤ 2 * nnFieldDeg n :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (le_trans hnb hn_pow)
    have hfd1 : 1 ≤ nnFieldDeg n := le_max_left _ _
    have hfd_le : nnFieldDeg (n * b) ≤ 2 * nnFieldDeg n := by
      dsimp only [nnFieldDeg] at hclog_nb ⊢
      exact max_le (by omega) hclog_nb
    refine le_trans (Nat.clog_mono_right 2 hfd_le) ?_
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [pow_add, pow_one]
    exact Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by decide : 1 < 2) (nnFieldDeg n))
  have hpre_clog : Nat.clog 2 (Nat.ceil (9 * (t : ℚ) * (b : ℚ) * (r : ℚ) / ε)) ≤ 4 * L + 6 := by
    have ht_le : (t : ℚ) ≤ 6 * (2 : ℚ) ^ L := by
      have hL_pow : L ≤ 2 ^ L := nat_le_two_pow L
      exact_mod_cast le_trans ht6L (Nat.mul_le_mul_left 6 hL_pow)
    have hb_pow : (b : ℚ) ≤ (2 : ℚ) ^ L :=
      le_trans (by exact_mod_cast le_trans hb_le_r hbk) hk_powL
    have hr_pow : (r : ℚ) ≤ (2 : ℚ) ^ L := le_trans (by exact_mod_cast hbk) hk_powL
    have hbd : 9 * (t : ℚ) * (b : ℚ) * (r : ℚ) / ε ≤ (2 : ℚ) ^ (4 * L + 6) := by
      have h1 : 9 * (t : ℚ) * (b : ℚ) * (r : ℚ) ≤
          54 * (2 : ℚ) ^ L * (2 : ℚ) ^ L * (2 : ℚ) ^ L := by
        have h12 : (t : ℚ) * (b : ℚ) ≤ (6 * (2 : ℚ) ^ L) * (2 : ℚ) ^ L :=
          mul_le_mul ht_le hb_pow (by positivity) (by positivity)
        have h12r : (t : ℚ) * (b : ℚ) * (r : ℚ) ≤
            ((6 * (2 : ℚ) ^ L) * (2 : ℚ) ^ L) * (2 : ℚ) ^ L :=
          mul_le_mul h12 hr_pow (by positivity) (by positivity)
        linarith
      have heps : (1 : ℚ) / ε ≤ (2 : ℚ) ^ L := by
        have hk1 : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (by omega : 1 ≤ k)
        exact le_trans (div_le_div_of_nonneg_right hk1 (le_of_lt hε0)) hke_pow
      have h54 : (54 * (2 : ℚ) ^ L * (2 : ℚ) ^ L * (2 : ℚ) ^ L) * (2 : ℚ) ^ L =
          54 * ((2 : ℚ) ^ L) ^ 4 := by ring
      have h64 : 54 * ((2 : ℚ) ^ L) ^ 4 ≤ 64 * ((2 : ℚ) ^ L) ^ 4 :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      rw [show 9 * (t : ℚ) * (b : ℚ) * (r : ℚ) / ε = (9 * (t : ℚ) * (b : ℚ) * (r : ℚ)) * (1 / ε) by ring]
      calc (9 * (t : ℚ) * (b : ℚ) * (r : ℚ)) * (1 / ε)
          ≤ (54 * (2 : ℚ) ^ L * (2 : ℚ) ^ L * (2 : ℚ) ^ L) * (2 : ℚ) ^ L :=
            mul_le_mul h1 heps (by positivity) (by positivity)
        _ = 54 * ((2 : ℚ) ^ L) ^ 4 := h54
        _ ≤ 64 * ((2 : ℚ) ^ L) ^ 4 := h64
        _ = (2 : ℚ) ^ (4 * L + 6) := by rw [pow_add, ← pow_mul, mul_comm L 4]; norm_num; ring
    exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.ceil_le.mpr (by exact_mod_cast hbd))
  let γ := balancedPartitionBias k b δ
  have hclog_bias : Nat.clog 2 (Nat.ceil (((t * b : Nat) : ℚ) / γ)) ≤
      4 * L + 6 + 12 * (L * Q) + 7 * L := by
    by_cases htrk : t ≤ r * k
    · have hγ_eq : γ = (ε / (9 * (r : ℚ))) * ((t : ℚ) / ((r : ℚ) * (k : ℚ))) ^ h := by
        have htrk' : 2 * balancedPartitionExponent b δ ≤ 2 ^ b * k := htrk
        dsimp only [γ, balancedPartitionBias]
        simp only [htrk', ↓reduceIte]
        dsimp only [t, h, r, δ]; push_cast; ring
      have hγ_pos : 0 < γ := by
        have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : 0 < k)
        rw [hγ_eq]; positivity
      have hdiv_eq : ((t * b : Nat) : ℚ) / γ =
          (9 * (t : ℚ) * (b : ℚ) * (r : ℚ) / ε) * (((r : ℚ) * (k : ℚ)) / (t : ℚ)) ^ h := by
        rw [div_eq_iff (ne_of_gt hγ_pos), hγ_eq]
        calc ((t * b : Nat) : ℚ)
            = ((9 * (t : ℚ) * (b : ℚ) * (r : ℚ) / ε) * (ε / (9 * (r : ℚ)))) * 1 := by
                push_cast; field_simp [ne_of_gt hε0, (by exact_mod_cast Nat.ne_of_gt hr1 : (r : ℚ) ≠ 0)]
          _ = ((9 * (t : ℚ) * (b : ℚ) * (r : ℚ) / ε) * (ε / (9 * (r : ℚ)))) *
                ((((r : ℚ) * (k : ℚ)) / (t : ℚ)) * ((t : ℚ) / ((r : ℚ) * (k : ℚ)))) ^ h := by
                have h1 : (((r : ℚ) * (k : ℚ)) / (t : ℚ)) * ((t : ℚ) / ((r : ℚ) * (k : ℚ))) = 1 := by
                  field_simp [(by exact_mod_cast Nat.ne_of_gt ht1 : (t : ℚ) ≠ 0),
                    (by exact_mod_cast Nat.ne_of_gt hr1 : (r : ℚ) ≠ 0),
                    (by exact_mod_cast (by omega : k ≠ 0) : (k : ℚ) ≠ 0)]
                rw [h1, one_pow]
          _ = (9 * (t : ℚ) * (b : ℚ) * (r : ℚ) / ε) * (((r : ℚ) * (k : ℚ)) / (t : ℚ)) ^ h *
                ((ε / (9 * (r : ℚ))) * ((t : ℚ) / ((r : ℚ) * (k : ℚ))) ^ h) := by
                rw [mul_pow]; ring
      have hceil_tot : Nat.ceil (((t * b : Nat) : ℚ) / γ) ≤
          Nat.ceil (9 * (t : ℚ) * (b : ℚ) * (r : ℚ) / ε) * (r * Nat.ceil ((k : ℚ) / (t : ℚ))) ^ h := by
        apply Nat.ceil_le.mpr; rw [hdiv_eq]; push_cast
        refine mul_le_mul (Nat.le_ceil _) (pow_le_pow_left₀ (by positivity) ?_ h)
          (by positivity) (by positivity)
        rw [show ((r : ℚ) * (k : ℚ)) / (t : ℚ) = (r : ℚ) * ((k : ℚ) / (t : ℚ)) by ring]
        exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
      have hclog_tot : Nat.clog 2 (Nat.ceil (((t * b : Nat) : ℚ) / γ)) ≤
          Nat.clog 2 (Nat.ceil (9 * (t : ℚ) * (b : ℚ) * (r : ℚ) / ε)) +
          h * (b + Nat.clog 2 (Nat.ceil ((k : ℚ) / (t : ℚ)))) := by
        refine le_trans (Nat.clog_mono_right 2 hceil_tot) ?_
        apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
        rw [pow_add, mul_comm h _, pow_mul]
        refine Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1 < 2) _) (Nat.pow_le_pow_left ?_ h)
        rw [pow_add]; exact Nat.mul_le_mul (by dsimp only [r]; exact le_rfl) (Nat.le_pow_clog (by decide : 1 < 2) _)
      rw [Nat.mul_add] at hclog_tot
      have hht := h_mul_clog_div_le (k := k) hL1 ht1 ht6L
      have hhb : h * b ≤ 6 * (L * Q) := by
        calc h * b ≤ (6 * L) * Q := Nat.mul_le_mul (le_trans hh_le_t ht6L) hb_le_Q
          _ = 6 * (L * Q) := by ring
      have hht2 : h * Nat.clog 2 (Nat.ceil ((k : ℚ) / (t : ℚ))) ≤ 6 * (L * Q) + 7 * L := by
        calc h * Nat.clog 2 (Nat.ceil ((k : ℚ) / (t : ℚ)))
            ≤ t * Nat.clog 2 (Nat.ceil ((k : ℚ) / (t : ℚ))) := Nat.mul_le_mul_right _ hh_le_t
          _ ≤ 6 * L * Q + 7 * L := hht
          _ = 6 * (L * Q) + 7 * L := by ring
      calc Nat.clog 2 (Nat.ceil (((t * b : Nat) : ℚ) / γ))
          ≤ Nat.clog 2 (Nat.ceil (9 * (t : ℚ) * (b : ℚ) * (r : ℚ) / ε)) +
              (h * b + h * Nat.clog 2 (Nat.ceil ((k : ℚ) / (t : ℚ)))) := hclog_tot
        _ ≤ (4 * L + 6) + (6 * (L * Q) + (6 * (L * Q) + 7 * L)) :=
            Nat.add_le_add hpre_clog (Nat.add_le_add hhb hht2)
        _ = 4 * L + 6 + 12 * (L * Q) + 7 * L := by ring
    · have hγ_eq : γ = ε / (9 * (r : ℚ)) := by
        have hntrk' : ¬ (2 * balancedPartitionExponent b δ ≤ 2 ^ b * k) := htrk
        dsimp only [γ, balancedPartitionBias]
        simp only [hntrk', ↓reduceIte]
        dsimp only [r, δ]; ring
      have hdiv_eq : ((t * b : Nat) : ℚ) / γ = 9 * (t : ℚ) * (b : ℚ) * (r : ℚ) / ε := by
        rw [hγ_eq]; push_cast
        field_simp [ne_of_gt hε0, (by exact_mod_cast Nat.ne_of_gt hr1 : (r : ℚ) ≠ 0)]
      rw [hdiv_eq]
      exact le_trans hpre_clog (by omega)
  have ha_final : balancedPartitionGenSeedLen n k b δ ≤
      24 * (L * Q) + 22 * L + 2 * Nat.clog 2 (nnFieldDeg n) + 16 := by
    have ha_bd := balancedPartitionGenSeedLen_le n k b hδ0
    dsimp only at ha_bd
    have ht_eq : 2 * balancedPartitionExponent b δ = t := rfl
    have hg_eq : balancedPartitionBias k b δ = γ := rfl
    rw [ht_eq, hg_eq, ← Nat.cast_mul] at ha_bd
    calc balancedPartitionGenSeedLen n k b δ
        ≤ 2 * Nat.clog 2 (Nat.ceil (((t * b : Nat) : ℚ) / γ)) +
            2 * Nat.clog 2 (nnFieldDeg (n * b)) + 2 := ha_bd
      _ ≤ 2 * (4 * L + 6 + 12 * (L * Q) + 7 * L) +
            2 * (1 + Nat.clog 2 (nnFieldDeg n)) + 2 :=
          Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hclog_bias)
            (Nat.mul_le_mul_left 2 hfield_nb)) le_rfl
      _ = 24 * (L * Q) + 22 * L + 2 * Nat.clog 2 (nnFieldDeg n) + 16 := by ring
  exact ⟨hclog_kL_cube, ha_final⟩

-- Helper 3: `genFamily` seed-length and cubic error bounds in the large-`k` regime.
private theorem hl25_genFamily_and_cubic_part {n k : Nat} {ε : ℚ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hbig : 8 * hl25LogParam k ε ≤ k) :
    let L := hl25LogParam k ε
    let b := hl25BucketsExp k ε
    let r : Nat := 2 ^ b
    let δ := ε / 3
    let k₀ := balancedPartitionGenK0 k b δ
    let ζ := ε / (3 * (r : ℚ))
    let t := 2 * balancedPartitionExponent b δ
    (r * Nat.sqrt ((4 * t * k + r - 1) / r)) ^ 3 ≤ 125 * k ^ 2 * L ∧
    (k / r) ^ 3 ≤ 8 * k ^ 2 * L ∧
    (r * L) ^ 3 ≤ k ^ 2 * L ∧
    genFamilyIndexSeedLen n k₀ ζ ≤
      6 * (k / r) + 6 * (r * Nat.sqrt ((4 * t * k + r - 1) / r)) +
        96 * L + 4 * Nat.clog 2 (nnFieldDeg n) + 52 ∧
    r * genFamilyQ k₀ ζ ≤ k + 25 * (r * L) + r * Nat.sqrt ((4 * t * k + r - 1) / r) := by
  intro L b r δ k₀ ζ t
  let h := balancedPartitionExponent b δ
  let Q := Nat.clog 2 (Nat.ceil ((k : ℚ) / (L : ℚ)))
  have hparams := hl25_regime_params hε0 hε1 hbig
  change 1 ≤ L ∧ (k : ℚ) / ε ≤ (2 : ℚ) ^ L ∧ (k : ℚ) ≤ (2 : ℚ) ^ L ∧
    r ^ 3 ≤ k / L ∧ 1 ≤ r ∧ r ≤ k ∧
    1 ≤ t ∧ h ≤ t ∧ t ≤ 6 * L ∧ b ≤ r ∧ b ≤ Q at hparams
  rcases hparams with ⟨hL1, hke_pow, hk_powL, h8r3, hr1, hbk, ht1, hh_le_t, ht6L, hb_le_r, _⟩
  have hζ0 : 0 < ζ := by dsimp only [ζ]; positivity
  have hsq_bound : (r * Nat.sqrt ((4 * t * k + r - 1) / r)) ^ 3 ≤ 125 * k ^ 2 * L := by
    let S := Nat.sqrt ((4 * t * k + r - 1) / r)
    have hS2 : S ^ 2 ≤ (4 * t * k + r - 1) / r := by dsimp only [S]; rw [sq]; exact Nat.sqrt_le _
    have hrS2 : r ^ 2 * S ^ 2 ≤ r * (4 * t * k + r - 1) := by
      calc r ^ 2 * S ^ 2 = r * (r * S ^ 2) := by ring
        _ ≤ r * (r * ((4 * t * k + r - 1) / r)) := Nat.mul_le_mul_left r (Nat.mul_le_mul_left r hS2)
        _ ≤ r * (4 * t * k + r - 1) := Nat.mul_le_mul_left r (Nat.mul_div_le _ r)
    have hrS2_le : (r * S) ^ 2 ≤ 25 * L * r * k := by
      have h4t : 4 * t ≤ 24 * L := by omega
      have h4tk : 4 * t * k ≤ 24 * L * k := Nat.mul_le_mul_right k h4t
      have h1 : 4 * t * k + r - 1 ≤ 24 * L * k + k := by omega
      have hLk : k ≤ L * k := Nat.le_mul_of_pos_left k hL1
      calc (r * S) ^ 2 = r ^ 2 * S ^ 2 := by ring
        _ ≤ r * (24 * L * k + k) := le_trans hrS2 (Nat.mul_le_mul_left r h1)
        _ ≤ r * (24 * L * k + L * k) := Nat.mul_le_mul_left r (Nat.add_le_add_left hLk _)
        _ = 25 * L * r * k := by ring
    have hrS6_le : ((r * S) ^ 3) ^ 2 ≤ (125 * k ^ 2 * L) ^ 2 := by
      have hkL_div : L * (k / L) ≤ k := Nat.mul_div_le k L
      calc ((r * S) ^ 3) ^ 2 = ((r * S) ^ 2) ^ 3 := by ring
        _ ≤ (25 * L * r * k) ^ 3 := Nat.pow_le_pow_left hrS2_le 3
        _ = 15625 * L ^ 3 * r ^ 3 * k ^ 3 := by ring
        _ ≤ 15625 * L ^ 3 * (k / L) * k ^ 3 :=
            Nat.mul_le_mul_right (k ^ 3) (Nat.mul_le_mul_left (15625 * L ^ 3) h8r3)
        _ = 15625 * L ^ 2 * (L * (k / L)) * k ^ 3 := by ring
        _ ≤ 15625 * L ^ 2 * k * k ^ 3 :=
            Nat.mul_le_mul_right (k ^ 3) (Nat.mul_le_mul_left (15625 * L ^ 2) hkL_div)
        _ = (125 * k ^ 2 * L) ^ 2 := by ring
    by_contra hlt; rw [not_le] at hlt
    exact absurd (Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)) (not_lt.mpr hrS6_le)
  have hkr_cube : (k / r) ^ 3 ≤ 8 * k ^ 2 * L := by
    have hk_lt_8r3L : k ≤ 8 * r ^ 3 * L := by
      have h1 : k < (k / L + 1) * L := by
        have hdm := Nat.div_add_mod k L; have hmod := Nat.mod_lt k hL1
        rw [add_mul, one_mul, mul_comm (k / L) L]; omega
      have hkL_lt_8r3 : k / L < 8 * r ^ 3 := by
        have hkl_pos : 0 < k / L := by
          have hkl8 := Nat.le_div_iff_mul_le hL1 |>.mpr hbig; omega
        have hlog_lt : Nat.log 2 (k / L) < 3 * b + 3 := by
          have hlg3 : 3 ≤ Nat.log 2 (k / L) :=
            (Nat.le_log_iff_pow_le (by decide : 1 < 2) (Nat.ne_of_gt hkl_pos)).mpr
              (by norm_num; exact Nat.le_div_iff_mul_le hL1 |>.mpr hbig)
          change Nat.log 2 (k / L) < 3 * max 1 (Nat.log 2 (k / L) / 3) + 3
          rw [max_eq_right (by omega)]; omega
        have hpow_lt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (k / L)
        have hpow_le : 2 ^ (Nat.log 2 (k / L) + 1) ≤ 8 * r ^ 3 := by
          calc 2 ^ (Nat.log 2 (k / L) + 1) ≤ 2 ^ (3 * b + 3) :=
                Nat.pow_le_pow_right (by decide : 1 ≤ 2) hlog_lt
            _ = (2 ^ b) ^ 3 * 8 := by rw [pow_add, mul_comm 3 b, pow_mul]; norm_num
            _ = 8 * r ^ 3 := by dsimp only [r]; ring
        exact lt_of_lt_of_le hpow_lt hpow_le
      exact le_trans (Nat.le_of_lt h1) (Nat.mul_le_mul_right L hkL_lt_8r3)
    have hr3_kr : r ^ 3 * (k / r) ^ 3 ≤ r ^ 3 * (8 * k ^ 2 * L) := calc
      r ^ 3 * (k / r) ^ 3 = (r * (k / r)) ^ 3 := by ring
      _ ≤ k ^ 3 := Nat.pow_le_pow_left (Nat.mul_div_le k r) 3
      _ = k ^ 2 * k := by ring
      _ ≤ k ^ 2 * (8 * r ^ 3 * L) := Nat.mul_le_mul_left _ hk_lt_8r3L
      _ = r ^ 3 * (8 * k ^ 2 * L) := by ring
    exact Nat.le_of_mul_le_mul_left hr3_kr (by positivity)
  have hrL_cube : (r * L) ^ 3 ≤ k ^ 2 * L := by
    have hLk2 : L ^ 2 ≤ k * L := by
      rw [sq]; exact Nat.mul_le_mul_right L (by omega : L ≤ k)
    calc (r * L) ^ 3 = r ^ 3 * L ^ 3 := by ring
      _ ≤ (k / L) * L ^ 3 := Nat.mul_le_mul_right _ h8r3
      _ = (L * (k / L)) * L ^ 2 := by ring
      _ ≤ k * L ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_div_le k L)
      _ ≤ k * (k * L) := Nat.mul_le_mul_left k hLk2
      _ = k ^ 2 * L := by ring
  have hk₀_bd_raw := balancedPartitionGenK0_le hbk δ
  have hk₀_bd : k₀ ≤ k / r + 2 * t + Nat.sqrt ((4 * t * k + r - 1) / r) + 1 := by
    change k₀ ≤ k / 2 ^ b + 2 * (2 * balancedPartitionExponent b (ε / 3)) +
        Nat.sqrt ((4 * (2 * balancedPartitionExponent b (ε / 3)) * k + 2 ^ b - 1) / 2 ^ b) + 1
    exact hk₀_bd_raw
  have hk₀_le_8k : k₀ ≤ 8 * k := by
    have hsq_le : Nat.sqrt ((4 * t * k + r - 1) / r) ≤ 5 * k := by
      by_contra hlt; rw [not_le] at hlt
      have hsq := Nat.sqrt_le ((4 * t * k + r - 1) / r)
      have h1 : (4 * t * k + r - 1) / r ≤ 4 * t * k + r := le_trans (Nat.div_le_self _ _) (Nat.sub_le _ 1)
      have h2 : 4 * t * k ≤ 24 * L * k := Nat.mul_le_mul_right k (by omega)
      have h3 : 24 * L * k ≤ 3 * k * k := Nat.mul_le_mul_right k (by omega : 24 * L ≤ 3 * k)
      have hk1 : 1 ≤ k := by omega
      nlinarith [hk1, hbk]
    have hk_r : k / r ≤ k := Nat.div_le_self k r; omega
  have hr_div_e : (r : ℚ) / ε ≤ (2 : ℚ) ^ L :=
    le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hbk) (le_of_lt hε0)) hke_pow
  have hclog_18z3 : Nat.clog 2 (Nat.ceil (18 / ζ ^ 3)) ≤ 3 * L + 9 := by
    have h1z : (1 : ℚ) / ζ ≤ 3 * (2 : ℚ) ^ L := by
      rw [show (1 : ℚ) / ζ = 3 * ((r : ℚ) / ε) by dsimp only [ζ]; rw [one_div, inv_div]; ring]
      exact mul_le_mul_of_nonneg_left hr_div_e (by norm_num)
    have hbd : 18 / ζ ^ 3 ≤ (2 : ℚ) ^ (3 * L + 9) := by
      rw [show 18 / ζ ^ 3 = 18 * ((1 : ℚ) / ζ) ^ 3 by ring]
      have h486 : 18 * (3 * (2 : ℚ) ^ L) ^ 3 = 486 * ((2 : ℚ) ^ L) ^ 3 := by ring
      have h512 : 486 * ((2 : ℚ) ^ L) ^ 3 ≤ 512 * ((2 : ℚ) ^ L) ^ 3 :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      calc 18 * ((1 : ℚ) / ζ) ^ 3 ≤ 18 * (3 * (2 : ℚ) ^ L) ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1z 3) (by norm_num)
        _ = 486 * ((2 : ℚ) ^ L) ^ 3 := h486
        _ ≤ 512 * ((2 : ℚ) ^ L) ^ 3 := h512
        _ = (2 : ℚ) ^ (3 * L + 9) := by rw [pow_add, ← pow_mul, mul_comm L 3]; norm_num; ring
    exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.ceil_le.mpr (by exact_mod_cast hbd))
  have hclog_3k0z : Nat.clog 2 (Nat.ceil (3 * (k₀ : ℚ) / ζ)) ≤ 3 * L + 7 := by
    have hbd : 3 * (k₀ : ℚ) / ζ ≤ (2 : ℚ) ^ (3 * L + 7) := by
      rw [show 3 * (k₀ : ℚ) / ζ = 9 * (k₀ : ℚ) * ((r : ℚ) / ε) by
        dsimp only [ζ]; rw [div_eq_mul_inv, inv_div]; ring]
      have hk0q : (k₀ : ℚ) ≤ 8 * (2 : ℚ) ^ L :=
        le_trans (by exact_mod_cast hk₀_le_8k) (mul_le_mul_of_nonneg_left hk_powL (by norm_num))
      have h1L : (1 : ℚ) ≤ (2 : ℚ) ^ L := one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 2)
      calc 9 * (k₀ : ℚ) * ((r : ℚ) / ε) ≤ 9 * (8 * (2 : ℚ) ^ L) * (2 : ℚ) ^ L :=
            mul_le_mul (mul_le_mul_of_nonneg_left hk0q (by norm_num)) hr_div_e (by positivity) (by positivity)
        _ = 72 * ((2 : ℚ) ^ L) ^ 2 := by ring
        _ ≤ 128 * ((2 : ℚ) ^ L) ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = 128 * ((2 : ℚ) ^ L) ^ 2 * 1 := by ring
        _ ≤ 128 * ((2 : ℚ) ^ L) ^ 2 * (2 : ℚ) ^ L := mul_le_mul_of_nonneg_left h1L (by positivity)
        _ = (2 : ℚ) ^ (3 * L + 7) := by
            rw [show 128 * ((2 : ℚ) ^ L) ^ 2 * (2 : ℚ) ^ L = ((2 : ℚ) ^ L) ^ 3 * 128 by ring,
              pow_add, ← pow_mul, mul_comm L 3]; norm_num
    exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.ceil_le.mpr (by exact_mod_cast hbd))
  have hfam_bd := genFamily_seedLen_bounds n k₀ hζ0
  have hq_le : genFamilyQ k₀ ζ ≤ k₀ + 3 * L + 9 := by
    calc genFamilyQ k₀ ζ = k₀ + Nat.clog 2 (Nat.ceil (18 / ζ ^ 3)) := rfl
      _ ≤ k₀ + (3 * L + 9) := Nat.add_le_add_left hclog_18z3 k₀
      _ = k₀ + 3 * L + 9 := by ring
  have hh_le : genFamilyIndexSeedLen n k₀ ζ ≤
      6 * k₀ + 18 * L + 4 * Nat.clog 2 (nnFieldDeg n) + 52 := by
    have hsb_le : genFamilySBSeedLen n k₀ ζ ≤
        2 * k₀ + 6 * L + 2 * Nat.clog 2 (nnFieldDeg n) + 16 := by
      have h1 := hfam_bd.1
      calc genFamilySBSeedLen n k₀ ζ
          ≤ 2 * k₀ + 2 * Nat.clog 2 (Nat.ceil (3 * (k₀ : ℚ) / ζ)) +
              2 * Nat.clog 2 (nnFieldDeg n) + 2 := h1
        _ ≤ 2 * k₀ + 2 * (3 * L + 7) + 2 * Nat.clog 2 (nnFieldDeg n) + 2 := by omega
        _ = 2 * k₀ + 6 * L + 2 * Nat.clog 2 (nnFieldDeg n) + 16 := by ring
    have h2 := hfam_bd.2
    calc genFamilyIndexSeedLen n k₀ ζ ≤ 2 * (genFamilyQ k₀ ζ + genFamilySBSeedLen n k₀ ζ + 1) := h2
      _ ≤ 2 * ((k₀ + 3 * L + 9) + (2 * k₀ + 6 * L + 2 * Nat.clog 2 (nnFieldDeg n) + 16) + 1) := by omega
      _ = 6 * k₀ + 18 * L + 4 * Nat.clog 2 (nnFieldDeg n) + 52 := by ring
  have hk0_sep : 6 * k₀ ≤ 6 * (k / r) + 6 * (r * Nat.sqrt ((4 * t * k + r - 1) / r)) + 78 * L := by
    have hk0'' : k₀ ≤ k / r + Nat.sqrt ((4 * t * k + r - 1) / r) + 13 * L := by omega
    have hmul6 : 6 * k₀ ≤ 6 * (k / r) + 6 * Nat.sqrt ((4 * t * k + r - 1) / r) + 78 * L := by omega
    have h6rs : 6 * Nat.sqrt ((4 * t * k + r - 1) / r) ≤ 6 * (r * Nat.sqrt ((4 * t * k + r - 1) / r)) :=
      Nat.mul_le_mul_left 6 (Nat.le_mul_of_pos_left _ hr1)
    omega
  have hh_le_expanded : genFamilyIndexSeedLen n k₀ ζ ≤
      6 * (k / r) + 6 * (r * Nat.sqrt ((4 * t * k + r - 1) / r)) +
        96 * L + 4 * Nat.clog 2 (nnFieldDeg n) + 52 := by
    calc genFamilyIndexSeedLen n k₀ ζ
        ≤ 6 * k₀ + 18 * L + 4 * Nat.clog 2 (nnFieldDeg n) + 52 := hh_le
      _ ≤ (6 * (k / r) + 6 * (r * Nat.sqrt ((4 * t * k + r - 1) / r)) + 78 * L) +
            18 * L + 4 * Nat.clog 2 (nnFieldDeg n) + 52 :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hk0_sep le_rfl) le_rfl) le_rfl
      _ = 6 * (k / r) + 6 * (r * Nat.sqrt ((4 * t * k + r - 1) / r)) +
            96 * L + 4 * Nat.clog 2 (nnFieldDeg n) + 52 := by ring
  have hrq_le : r * genFamilyQ k₀ ζ ≤
      k + 25 * (r * L) + r * Nat.sqrt ((4 * t * k + r - 1) / r) := by
    have hrt : r * (2 * t) ≤ 12 * (r * L) := by
      calc r * (2 * t) ≤ r * (12 * L) := Nat.mul_le_mul_left r (by omega)
        _ = 12 * (r * L) := by ring
    have hr_sq_le : r * (k / r + 2 * t + Nat.sqrt ((4 * t * k + r - 1) / r) + 1) ≤
        k + 12 * (r * L) + r * Nat.sqrt ((4 * t * k + r - 1) / r) + r := by
      have hkr_mul : r * (k / r) ≤ k := Nat.mul_div_le k r
      rw [mul_add, mul_add, mul_add, mul_one]; omega
    have hr_le_rL : r ≤ r * L := Nat.le_mul_of_pos_right r hL1
    have h2' := Nat.mul_le_mul_left r (Nat.add_le_add hk₀_bd (by omega : 3 * L + 9 ≤ 12 * L))
    have h2 : r * k₀ + r * (3 * L + 9) ≤
        r * (k / r + 2 * t + Nat.sqrt ((4 * t * k + r - 1) / r) + 1) + 12 * (r * L) := by
      linarith [h2']
    have hq_mul : r * genFamilyQ k₀ ζ ≤ r * k₀ + r * (3 * L + 9) := by
      have h1 := Nat.mul_le_mul_left r hq_le
      linarith [h1]
    omega
  exact ⟨hsq_bound, hkr_cube, hrL_cube, hh_le_expanded, hrq_le⟩

-- Pure integer/rational cubic seed decomposition for `hl25SeedLen n k ε`.
private theorem hl25SeedLen_decomp_bound {n k : Nat} (hk : k ≤ n) {ε : ℚ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let L := hl25LogParam k ε
    ∃ extraCubic extraLin : Nat,
      hl25SeedLen n k ε ≤ k + extraCubic + extraLin ∧
      extraCubic ^ 3 ≤ 16000000 * k ^ 2 * L ∧
      extraLin ≤ 120 * (L + Nat.clog 2 (nnFieldDeg n) + 1) := by
  intro L
  by_cases hbig : 8 * L ≤ k
  · let b := hl25BucketsExp k ε; let r : Nat := 2 ^ b; let δ := ε / 3
    let k₀ := balancedPartitionGenK0 k b δ; let ζ := ε / (3 * (r : ℚ))
    let t := 2 * balancedPartitionExponent b δ
    let Q := Nat.clog 2 (Nat.ceil ((k : ℚ) / (L : ℚ)))
    have hs_eq : hl25SeedLen n k ε =
        (balancedPartitionGenSeedLen n k b δ + genFamilyIndexSeedLen n k₀ ζ) +
          r * genFamilyQ k₀ ζ := by
      have hbig' : 8 * hl25LogParam k ε ≤ k := hbig
      dsimp only [hl25SeedLen, b, r, δ, k₀, ζ]; simp only [hbig', ↓reduceIte]
    have hbp := hl25_balancedPartition_part hk hε0 hε1 hbig
    change (L * Q) ^ 3 ≤ 64 * k ^ 2 * L ∧
      balancedPartitionGenSeedLen n k b δ ≤
        24 * (L * Q) + 22 * L + 2 * Nat.clog 2 (nnFieldDeg n) + 16 at hbp
    rcases hbp with ⟨hclog_kL_cube, ha_final⟩
    have hgf := hl25_genFamily_and_cubic_part (n := n) hε0 hε1 hbig
    change (r * Nat.sqrt ((4 * t * k + r - 1) / r)) ^ 3 ≤ 125 * k ^ 2 * L ∧
      (k / r) ^ 3 ≤ 8 * k ^ 2 * L ∧ (r * L) ^ 3 ≤ k ^ 2 * L ∧
      genFamilyIndexSeedLen n k₀ ζ ≤
        6 * (k / r) + 6 * (r * Nat.sqrt ((4 * t * k + r - 1) / r)) +
          96 * L + 4 * Nat.clog 2 (nnFieldDeg n) + 52 ∧
      r * genFamilyQ k₀ ζ ≤ k + 25 * (r * L) + r * Nat.sqrt ((4 * t * k + r - 1) / r) at hgf
    rcases hgf with ⟨hsq_bound, hkr_cube, hrL_cube, hh_le, hrq_le⟩
    let eA := 24 * (L * Q); let eB := 6 * (k / r)
    let eC := 7 * (r * Nat.sqrt ((4 * t * k + r - 1) / r)); let eD := 25 * (r * L)
    let extraCubic := eA + eB + eC + eD
    let extraLin := 118 * L + 6 * Nat.clog 2 (nnFieldDeg n) + 68
    have hsum_le : hl25SeedLen n k ε ≤ k + extraCubic + extraLin := by
      calc hl25SeedLen n k ε
          = (balancedPartitionGenSeedLen n k b δ + genFamilyIndexSeedLen n k₀ ζ) +
              r * genFamilyQ k₀ ζ := hs_eq
        _ ≤ ((24 * (L * Q) + 22 * L + 2 * Nat.clog 2 (nnFieldDeg n) + 16) +
              (6 * (k / r) + 6 * (r * Nat.sqrt ((4 * t * k + r - 1) / r)) +
                96 * L + 4 * Nat.clog 2 (nnFieldDeg n) + 52)) +
              (k + 25 * (r * L) + r * Nat.sqrt ((4 * t * k + r - 1) / r)) :=
            Nat.add_le_add (Nat.add_le_add ha_final hh_le) hrq_le
        _ = k + extraCubic + extraLin := by
            dsimp only [extraCubic, eA, eB, eC, eD, extraLin]; ring
    have hec_cube : extraCubic ^ 3 ≤ 16000000 * k ^ 2 * L := by
      have h16 := calc extraCubic ^ 3 = ((eA + eB) + (eC + eD)) ^ 3 := by dsimp only [extraCubic]; ring
        _ ≤ 4 * ((eA + eB) ^ 3 + (eC + eD) ^ 3) := add_cube_le_four_mul _ _
        _ ≤ 4 * (4 * (eA ^ 3 + eB ^ 3) + 4 * (eC ^ 3 + eD ^ 3)) := by
            have := add_cube_le_four_mul eA eB; have := add_cube_le_four_mul eC eD; omega
        _ = 16 * (eA ^ 3 + eB ^ 3 + eC ^ 3 + eD ^ 3) := by ring
      have heA3 : eA ^ 3 ≤ 884736 * k ^ 2 * L := by
        calc eA ^ 3 = 13824 * (L * Q) ^ 3 := by dsimp only [eA]; ring
          _ ≤ 13824 * (64 * k ^ 2 * L) := Nat.mul_le_mul_left _ hclog_kL_cube
          _ = 884736 * k ^ 2 * L := by ring
      have heB3 : eB ^ 3 ≤ 1728 * k ^ 2 * L := by
        calc eB ^ 3 = 216 * (k / r) ^ 3 := by dsimp only [eB]; ring
          _ ≤ 216 * (8 * k ^ 2 * L) := Nat.mul_le_mul_left _ hkr_cube
          _ = 1728 * k ^ 2 * L := by ring
      have heC3 : eC ^ 3 ≤ 42875 * k ^ 2 * L := by
        calc eC ^ 3 = 343 * (r * Nat.sqrt ((4 * t * k + r - 1) / r)) ^ 3 := by dsimp only [eC]; ring
          _ ≤ 343 * (125 * k ^ 2 * L) := Nat.mul_le_mul_left _ hsq_bound
          _ = 42875 * k ^ 2 * L := by ring
      have heD3 : eD ^ 3 ≤ 15625 * k ^ 2 * L := by
        calc eD ^ 3 = 15625 * (r * L) ^ 3 := by dsimp only [eD]; ring
          _ ≤ 15625 * (k ^ 2 * L) := Nat.mul_le_mul_left _ hrL_cube
          _ = 15625 * k ^ 2 * L := by ring
      have htot : 16 * (884736 * k ^ 2 * L + 1728 * k ^ 2 * L + 42875 * k ^ 2 * L + 15625 * k ^ 2 * L) ≤
          16000000 * k ^ 2 * L := by
        have hid : 16 * (884736 * k ^ 2 * L + 1728 * k ^ 2 * L + 42875 * k ^ 2 * L + 15625 * k ^ 2 * L) =
            15119424 * k ^ 2 * L := by ring
        rw [hid]
        exact Nat.mul_le_mul_right L (Nat.mul_le_mul_right (k ^ 2) (by decide : 15119424 ≤ 16000000))
      calc extraCubic ^ 3 ≤ 16 * (eA ^ 3 + eB ^ 3 + eC ^ 3 + eD ^ 3) := h16
        _ ≤ 16 * (884736 * k ^ 2 * L + 1728 * k ^ 2 * L + 42875 * k ^ 2 * L + 15625 * k ^ 2 * L) :=
            Nat.mul_le_mul_left 16 (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add heA3 heB3) heC3) heD3)
        _ ≤ 16000000 * k ^ 2 * L := htot
    exact ⟨extraCubic, extraLin, hsum_le, hec_cube, by dsimp only [extraLin]; omega⟩
  · let γ := ε / (2 : ℚ) ^ k
    have hγ0 : 0 < γ := by dsimp only [γ]; positivity
    have hs_eq : hl25SeedLen n k ε = nnSeedLen n k γ := by
      have hnbig' : ¬ 8 * hl25LogParam k ε ≤ k := hbig
      dsimp only [hl25SeedLen, γ]; simp only [hnbig', ↓reduceIte]
    have hnn := nnSeedLen_le n k hγ0
    have hceil_le : Nat.ceil ((k : ℚ) / γ) ≤ Nat.ceil ((k : ℚ) / ε) * 2 ^ k := by
      apply Nat.ceil_le.mpr
      have heq : (k : ℚ) / γ = ((k : ℚ) / ε) * (2 : ℚ) ^ k := by dsimp only [γ]; field_simp
      rw [heq]; push_cast; exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
    have hclog_le : Nat.clog 2 (Nat.ceil ((k : ℚ) / γ)) ≤ L + k := by
      refine le_trans (Nat.clog_mono_right 2 hceil_le) ?_
      apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
      rw [pow_add]
      exact Nat.mul_le_mul (le_trans (Nat.le_pow_clog (by decide : 1 < 2) _)
        (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (le_max_right 1 _))) le_rfl
    have hk_lt : k < 8 * L := lt_of_not_ge hbig
    refine ⟨0, 18 * L + 2 * Nat.clog 2 (nnFieldDeg n) + 2, ?_, by positivity, by omega⟩
    rw [hs_eq]; omega

-- Auxiliary `Nat.clog 2 m` bound: `Nat.clog 2 m ≤ c + m / 2^c` for all `c, m : Nat`.
private theorem clog_two_le_add_div_pow (c m : Nat) :
    (Nat.clog 2 m : ℚ) ≤ (c : ℚ) + (m : ℚ) / (2 : ℚ) ^ c := by
  by_cases huc : Nat.clog 2 m ≤ c
  · have hq : (Nat.clog 2 m : ℚ) ≤ (c : ℚ) := by exact_mod_cast huc
    linarith [show (0 : ℚ) ≤ (m : ℚ) / (2 : ℚ) ^ c by positivity]
  · have hcu : c < Nat.clog 2 m := Nat.lt_of_not_ge huc
    let d := Nat.clog 2 m - c
    have hd1 : 1 ≤ d := by omega
    have hu_eq : Nat.clog 2 m = c + d := by dsimp only [d]; omega
    have hm2 : 2 ≤ m := by
      by_contra hm_lt; rw [not_le] at hm_lt
      have : Nat.clog 2 m = 0 := by interval_cases m <;> decide
      omega
    have hpow_lt : 2 ^ (Nat.clog 2 m - 1) < m := by
      by_contra hge; rw [not_lt] at hge
      have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hge
      omega
    have hd_pow : d ≤ 2 ^ (d - 1) := nat_le_two_pow_sub_one d hd1
    have hmul_pow : d * 2 ^ c ≤ 2 ^ (c + d - 1) := by
      rw [show c + d - 1 = (d - 1) + c by omega, pow_add]
      exact Nat.mul_le_mul_right _ hd_pow
    have hd_lt : d * 2 ^ c < m := lt_of_le_of_lt (by simpa [← hu_eq] using hmul_pow) hpow_lt
    have hd_div : (d : ℚ) ≤ (m : ℚ) / (2 : ℚ) ^ c := by
      rw [le_div_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ c)]
      exact_mod_cast le_of_lt hd_lt
    rw [hu_eq]; push_cast; linarith

/-- **`Theorem 1.3` (Hoza–Lv Explicit `k`-Wise Probably Uniform PRG):**
For every `k ≤ n` and `ε ∈ (0, 1]`, `hl25ExplicitPRG n k ε` is a `k`-wise `ε`-probably uniform
PRG with:
1. Sublinear-excess seed bound `s ≤ k + 260 · k^{2/3} · L^{1/3} + 120 · (L + clog₂(nnFieldDeg n) + 1)`
   where `L = max 1 ⌈log₂⌈k / ε⌉⌉`.
2. Linear-tradeoff seed bound: for every `α > 0`, `s ≤ (1 + α) · k + C_α · (⌈log₂⌈1/ε⌉⌉ + clog₂ m + 1)`. -/
theorem theorem1_3_explicit_kWiseProbablyUniform_prg {n k : Nat} (hk : k ≤ n)
    {ε : ℚ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let L := hl25LogParam k ε
    IsKWiseProbablyUniform
      (mapDist (hl25ExplicitPRG n k ε) (unifDist (Fin (hl25SeedLen n k ε) → Bool))) k ε ∧
    ((hl25SeedLen n k ε : ℝ) ≤ (k : ℝ) + 260 * (k : ℝ) ^ ((2 : ℝ) / 3) * (L : ℝ) ^ ((1 : ℝ) / 3) +
      120 * ((L : ℝ) + (Nat.clog 2 (nnFieldDeg n) : ℝ) + 1)) ∧
    (∀ α : ℚ, 0 < α → ∃ C : ℚ, 0 < C ∧
      (hl25SeedLen n k ε : ℚ) ≤ (1 + α) * (k : ℚ) +
        C * ((Nat.clog 2 (Nat.ceil (1 / ε)) : ℚ) + (Nat.clog 2 (nnFieldDeg n) : ℚ) + 1)) := by
  intro L
  refine ⟨hl25ExplicitPRG_isKWiseProbablyUniform hk hε0 hε1, ?_, ?_⟩
  · obtain ⟨ec, el, hsum, hec3, hel⟩ := hl25SeedLen_decomp_bound hk hε0 hε1
    have hec_r : (ec : ℝ) ≤ 260 * (k : ℝ) ^ ((2 : ℝ) / 3) * (L : ℝ) ^ ((1 : ℝ) / 3) := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
      have hpow_ec : ((ec : ℝ) ^ 3) ^ ((1 : ℝ) / 3) ≤
          ((260 : ℝ) ^ 3 * (k : ℝ) ^ 2 * (L : ℝ)) ^ ((1 : ℝ) / 3) := by
        refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
        have h16 : (16000000 : ℝ) ≤ (260 : ℝ) ^ 3 := by norm_num
        have h3 : (ec : ℝ) ^ 3 ≤ (16000000 : ℝ) * (k : ℝ) ^ 2 * (L : ℝ) := by exact_mod_cast hec3
        nlinarith [show (0 : ℝ) ≤ (k : ℝ) ^ 2 * (L : ℝ) by positivity]
      have hlhs : ((ec : ℝ) ^ 3) ^ ((1 : ℝ) / 3) = (ec : ℝ) := by
        rw [← Real.rpow_natCast (ec : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg ec)]
        norm_num
      have hrhs : ((260 : ℝ) ^ 3 * (k : ℝ) ^ 2 * (L : ℝ)) ^ ((1 : ℝ) / 3) =
          260 * (k : ℝ) ^ ((2 : ℝ) / 3) * (L : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [Real.mul_rpow (by positivity) hL_nn, Real.mul_rpow (by positivity) (by positivity)]
        rw [← Real.rpow_natCast (260 : ℝ) 3, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_mul hk_nn]
        norm_num
      rw [hlhs, hrhs] at hpow_ec; exact hpow_ec
    have hsum_r : (hl25SeedLen n k ε : ℝ) ≤ (k : ℝ) + (ec : ℝ) + (el : ℝ) := by exact_mod_cast hsum
    have hel_r : (el : ℝ) ≤ 120 * ((L : ℝ) + (Nat.clog 2 (nnFieldDeg n) : ℝ) + 1) := by
      exact_mod_cast hel
    linarith
  · intro α hα
    obtain ⟨ec, el, hsum, hec3, hel⟩ := hl25SeedLen_decomp_bound hk hε0 hε1
    have hk_nn : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
    have hL_nn : (0 : ℚ) ≤ (L : ℚ) := Nat.cast_nonneg L
    let A : ℚ := (α / 2) * (k : ℚ) / 2
    let C₀ : ℚ := 16000000
    let B : ℚ := (4 * C₀ / (27 * (α / 2) ^ 2)) * (L : ℚ)
    have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
    have hB_nn : 0 ≤ B := by dsimp only [B, C₀]; positivity
    have hamgm : 27 * A ^ 2 * B ≤ (2 * A + B) ^ 3 := by
      have hid : (2 * A + B) ^ 3 - 27 * A ^ 2 * B = (A - B) ^ 2 * (8 * A + B) := by ring
      have hnn : 0 ≤ (A - B) ^ 2 * (8 * A + B) := mul_nonneg (sq_nonneg _) (by linarith)
      linarith
    have h27eq : 27 * A ^ 2 * B = C₀ * (k : ℚ) ^ 2 * (L : ℚ) := by
      dsimp only [A, B, C₀]
      have hane : α ≠ 0 := ne_of_gt hα
      field_simp [hane]; ring
    have hec_le : (ec : ℚ) ≤ (α / 2) * (k : ℚ) + (4 * C₀ / (27 * (α / 2) ^ 2)) * (L : ℚ) := by
      have hec3_q : (ec : ℚ) ^ 3 ≤ C₀ * (k : ℚ) ^ 2 * (L : ℚ) := by
        dsimp only [C₀, L]; exact_mod_cast hec3
      have h3le : (ec : ℚ) ^ 3 ≤ (2 * A + B) ^ 3 := le_trans hec3_q (h27eq ▸ hamgm)
      have hec_c : (ec : ℚ) ≤ 2 * A + B := by
        by_contra hlt; rw [not_le] at hlt
        have hlt3 := pow_lt_pow_left₀ hlt (by linarith) (by decide : 3 ≠ 0)
        linarith
      have h2A : 2 * A = (α / 2) * (k : ℚ) := by dsimp only [A]; ring
      simpa [h2A, B] using hec_c
    let K_L : ℚ := 4 * C₀ / (27 * (α / 2) ^ 2) + 120
    have hKL_pos : 0 < K_L := by dsimp only [K_L, C₀]; positivity
    have hL_split : L ≤ 1 + Nat.clog 2 k + Nat.clog 2 (Nat.ceil (1 / ε)) := by
      have hceil_k : Nat.ceil ((k : ℚ) / ε) ≤ k * Nat.ceil (1 / ε) := by
        apply Nat.ceil_le.mpr
        rw [div_eq_mul_one_div]; push_cast
        exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg k)
      have hclog_k : Nat.clog 2 (Nat.ceil ((k : ℚ) / ε)) ≤
          Nat.clog 2 k + Nat.clog 2 (Nat.ceil (1 / ε)) := by
        refine le_trans (Nat.clog_mono_right 2 hceil_k) ?_
        apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
        rw [pow_add]
        exact Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1 < 2) _)
          (Nat.le_pow_clog (by decide : 1 < 2) _)
      dsimp only [L, hl25LogParam]; omega
    let c : Nat := Nat.clog 2 (Nat.ceil (2 * K_L / α))
    have hc_pow : (k : ℚ) / (2 : ℚ) ^ c ≤ (α / (2 * K_L)) * (k : ℚ) := by
      have h1 : 2 * K_L / α ≤ (2 : ℚ) ^ c := le_trans (Nat.le_ceil _) (by
        exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) _)
      have h2 : (1 : ℚ) / (2 : ℚ) ^ c ≤ α / (2 * K_L) := by
        rw [one_div, inv_le_comm₀ (by positivity) (by positivity)]
        simpa [inv_div] using h1
      rw [div_eq_mul_one_div, mul_comm (k : ℚ) _]
      exact mul_le_mul_of_nonneg_right h2 hk_nn
    have hclog_k_bound := clog_two_le_add_div_pow c k
    have hKL_mul_clog : K_L * (Nat.clog 2 k : ℚ) ≤ K_L * (c : ℚ) + (α / 2) * (k : ℚ) := by
      calc K_L * (Nat.clog 2 k : ℚ) ≤ K_L * ((c : ℚ) + (k : ℚ) / (2 : ℚ) ^ c) :=
            mul_le_mul_of_nonneg_left hclog_k_bound (le_of_lt hKL_pos)
        _ ≤ K_L * ((c : ℚ) + (α / (2 * K_L)) * (k : ℚ)) :=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl hc_pow) (le_of_lt hKL_pos)
        _ = K_L * (c : ℚ) + (α / 2) * (k : ℚ) := by
            have hKne : K_L ≠ 0 := ne_of_gt hKL_pos; field_simp [hKne]
    have hC_pos : 0 < K_L * ((c : ℚ) + 1) + 120 := by
      have hnn : 0 ≤ K_L * ((c : ℚ) + 1) := mul_nonneg hKL_pos.le (by positivity)
      linarith
    have hfinal : (hl25SeedLen n k ε : ℚ) ≤ (1 + α) * (k : ℚ) +
        (K_L * ((c : ℚ) + 1) + 120) *
          ((Nat.clog 2 (Nat.ceil (1 / ε)) : ℚ) + (Nat.clog 2 (nnFieldDeg n) : ℚ) + 1) := by
      have hsum_q : (hl25SeedLen n k ε : ℚ) ≤ (k : ℚ) + (ec : ℚ) + (el : ℚ) := by exact_mod_cast hsum
      have hel_q : (el : ℚ) ≤ 120 * ((L : ℚ) + (Nat.clog 2 (nnFieldDeg n) : ℚ) + 1) := by
        dsimp only [L] at hel ⊢; exact_mod_cast hel
      have hL_q : (L : ℚ) ≤ 1 + (Nat.clog 2 k : ℚ) + (Nat.clog 2 (Nat.ceil (1 / ε)) : ℚ) := by
        exact_mod_cast hL_split
      have hK_total : (hl25SeedLen n k ε : ℚ) ≤
          (1 + α / 2) * (k : ℚ) + K_L * (L : ℚ) +
            120 * ((Nat.clog 2 (nnFieldDeg n) : ℚ) + 1) := by
        calc (hl25SeedLen n k ε : ℚ) ≤ (k : ℚ) + (ec : ℚ) + (el : ℚ) := hsum_q
          _ ≤ (k : ℚ) + ((α / 2) * (k : ℚ) + (4 * C₀ / (27 * (α / 2) ^ 2)) * (L : ℚ)) +
                120 * ((L : ℚ) + (Nat.clog 2 (nnFieldDeg n) : ℚ) + 1) := by linarith [hec_le, hel_q]
          _ = (1 + α / 2) * (k : ℚ) + K_L * (L : ℚ) +
                120 * ((Nat.clog 2 (nnFieldDeg n) : ℚ) + 1) := by dsimp only [K_L]; ring
      have hKL_expand : K_L * (L : ℚ) ≤
          (α / 2) * (k : ℚ) + K_L * ((c : ℚ) + 1) +
            K_L * (Nat.clog 2 (Nat.ceil (1 / ε)) : ℚ) := by
        have h1 : K_L * (L : ℚ) ≤
            K_L * (1 + (Nat.clog 2 k : ℚ) + (Nat.clog 2 (Nat.ceil (1 / ε)) : ℚ)) :=
          mul_le_mul_of_nonneg_left hL_q (le_of_lt hKL_pos)
        linarith [hKL_mul_clog]
      have hE_nn : 0 ≤ (Nat.clog 2 (Nat.ceil (1 / ε)) : ℚ) := Nat.cast_nonneg _
      have hN_nn : 0 ≤ (Nat.clog 2 (nnFieldDeg n) : ℚ) := Nat.cast_nonneg _
      have hC1 : K_L ≤ K_L * ((c : ℚ) + 1) + 120 := by
        have hnn : 0 ≤ K_L * (c : ℚ) := mul_nonneg hKL_pos.le (Nat.cast_nonneg _)
        linarith
      have hC2 : (120 : ℚ) ≤ K_L * ((c : ℚ) + 1) + 120 := by
        have hnn : 0 ≤ K_L * ((c : ℚ) + 1) := mul_nonneg hKL_pos.le (by positivity)
        linarith
      have hmulE : K_L * (Nat.clog 2 (Nat.ceil (1 / ε)) : ℚ) ≤
          (K_L * ((c : ℚ) + 1) + 120) * (Nat.clog 2 (Nat.ceil (1 / ε)) : ℚ) :=
        mul_le_mul_of_nonneg_right hC1 hE_nn
      have hmulN : (120 : ℚ) * (Nat.clog 2 (nnFieldDeg n) : ℚ) ≤
          (K_L * ((c : ℚ) + 1) + 120) * (Nat.clog 2 (nnFieldDeg n) : ℚ) :=
        mul_le_mul_of_nonneg_right hC2 hN_nn
      linarith
    exact ⟨K_L * ((c : ℚ) + 1) + 120, hC_pos, hfinal⟩

end ExplicitPRG

/-! ## Section 2: Nonexplicit `k`-Wise Probably Uniform PRG (`Proposition 4.6`) -/

section NonexplicitPRG

-- Elementary relative entropy lower bound `(1 - ε) * δ * log(1 - ε) + ... ≥ ε^2 * δ / 2`.
private theorem lower_klDiv_ge_sq_mul_half {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    ε ^ 2 * δ / 2 ≤ PNP.IK10MomentMethodChernoffCore.klDiv ((1 - ε) * δ) δ := by
  let φ : ℝ → ℝ := fun x =>
    (1 - x) * δ * Real.log (1 - x) +
      (1 - (1 - x) * δ) * Real.log ((1 - (1 - x) * δ) / (1 - δ)) - x ^ 2 * δ / 2
  let φ' : ℝ → ℝ := fun x =>
    δ * (Real.log ((1 - (1 - x) * δ) / (1 - δ)) - Real.log (1 - x) - x)
  let lo : ℝ := -min (1 / 2) ((1 - δ) / (2 * δ))
  have h1d_pos : 0 < 1 - δ := by linarith
  have hlo_neg : lo < 0 := by
    dsimp only [lo]
    have hm : 0 < min (1 / 2 : ℝ) ((1 - δ) / (2 * δ)) := lt_min (by norm_num) (div_pos h1d_pos (by positivity))
    linarith
  have hderiv : ∀ x ∈ Set.Ioo lo 1, HasDerivAt φ (φ' x) x := by
    intro x hx
    have h1x_pos : 0 < 1 - x := by linarith [hx.2]
    have h1x_ne : 1 - x ≠ 0 := ne_of_gt h1x_pos
    have hxd : -((1 - δ) / (2 * δ)) < x := by
      have hmin : lo ≥ -((1 - δ) / (2 * δ)) := by
        dsimp only [lo]; linarith [min_le_right (1 / 2 : ℝ) ((1 - δ) / (2 * δ))]
      linarith [hx.1]
    have h1xd_pos : 0 < 1 - (1 - x) * δ := by
      have hmult : -(1 - δ) / 2 < x * δ := by
        have := mul_lt_mul_of_pos_right hxd hδ0
        have heq : -((1 - δ) / (2 * δ)) * δ = -(1 - δ) / 2 := by field_simp [ne_of_gt hδ0]
        linarith
      linarith [show 1 - (1 - x) * δ = (1 - δ) + x * δ by ring]
    have hnum_ne : (1 - (1 - x) * δ) / (1 - δ) ≠ 0 := ne_of_gt (div_pos h1xd_pos h1d_pos)
    have hd1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have hd1d : HasDerivAt (fun y : ℝ => (1 - y) * δ) (-δ) x := by simpa using hd1.mul_const δ
    have hdlog1 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-1 / (1 - x)) x := hd1.log h1x_ne
    have h1xd_ne : 1 - (1 - x) * δ ≠ 0 := ne_of_gt h1xd_pos
    have h1d_ne : 1 - δ ≠ 0 := ne_of_gt h1d_pos
    have hd1xd : HasDerivAt (fun y : ℝ => 1 - (1 - y) * δ) δ x := by
      convert hd1d.const_sub (1 : ℝ) using 1; ring
    have hdlog2 : HasDerivAt (fun y : ℝ => Real.log ((1 - (1 - y) * δ) / (1 - δ)))
        (δ / (1 - (1 - x) * δ)) x := by
      convert (hd1xd.div_const (1 - δ)).log hnum_ne using 1
      field_simp [h1xd_ne, h1d_ne]
    have hterm1' : HasDerivAt (fun y : ℝ => (1 - y) * δ * Real.log (1 - y))
        ((-δ) * Real.log (1 - x) - δ) x := by
      have hcancel1 : (1 - x) * δ * (-1 / (1 - x)) = -δ := by
        rw [mul_comm (1 - x) δ, mul_assoc, mul_div_assoc', mul_neg_one, neg_div, div_self h1x_ne]; ring
      convert hd1d.mul hdlog1 using 1; linarith
    have hterm2' : HasDerivAt (fun y : ℝ => (1 - (1 - y) * δ) * Real.log ((1 - (1 - y) * δ) / (1 - δ)))
        (δ * Real.log ((1 - (1 - x) * δ) / (1 - δ)) + δ) x := by
      have hcancel2 : (1 - (1 - x) * δ) * (δ / (1 - (1 - x) * δ)) = δ := mul_div_cancel₀ δ h1xd_ne
      convert hd1xd.mul hdlog2 using 1; linarith
    have hterm3 : HasDerivAt (fun y : ℝ => y ^ 2 * δ / 2) (x * δ) x := by
      convert ((hasDerivAt_pow 2 x).mul_const δ).div_const 2 using 1
      simp only [Nat.cast_ofNat, pow_one]; ring
    convert (hterm1'.add hterm2').sub hterm3 using 1
    dsimp only [φ']; ring
  have hmono : MonotoneOn φ (Set.Icc 0 ε) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 ε) ?_ ?_ ?_
    · intro x hx
      exact (hderiv x ⟨lt_of_lt_of_le hlo_neg hx.1, lt_of_le_of_lt hx.2 hε1⟩).continuousAt.continuousWithinAt
    · intro x hx
      have hx' := interior_subset hx
      exact (hderiv x ⟨lt_of_lt_of_le hlo_neg hx'.1,
        lt_of_le_of_lt hx'.2 hε1⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hderiv x ⟨lt_of_lt_of_le hlo_neg hx'.1, lt_of_le_of_lt hx'.2 hε1⟩).deriv]
      dsimp only [φ']
      refine mul_nonneg (le_of_lt hδ0) ?_
      have h1x_pos : 0 < 1 - x := by linarith [hx'.2]
      have hge1 : 1 ≤ (1 - (1 - x) * δ) / (1 - δ) := by
        rw [le_div_iff₀ h1d_pos]
        nlinarith [hx'.1, hδ0]
      have hlog_ge0 : 0 ≤ Real.log ((1 - (1 - x) * δ) / (1 - δ)) := Real.log_nonneg hge1
      have hlog_le : Real.log (1 - x) ≤ -x := by
        have hex := Real.add_one_le_exp (-x)
        have h1 : Real.log (1 - x) ≤ Real.log (Real.exp (-x)) := Real.log_le_log h1x_pos (by linarith)
        rwa [Real.log_exp] at h1
      linarith
  have h0 : φ 0 = 0 := by simp [φ, div_self (ne_of_gt h1d_pos)]
  have hge := hmono ⟨le_rfl, hε0⟩ ⟨hε0, le_rfl⟩ hε0
  rw [h0] at hge
  have hkl : PNP.IK10MomentMethodChernoffCore.klDiv ((1 - ε) * δ) δ - ε ^ 2 * δ / 2 = φ ε := by
    dsimp only [PNP.IK10MomentMethodChernoffCore.klDiv, φ]
    rw [mul_div_cancel_right₀ _ (ne_of_gt hδ0)]
  linarith

/-- Seed length of the nonexplicit `k`-wise `ε`-probably uniform PRG (`Proposition 4.6`):
`s = k + ⌈log₂ k⌉ + 2⌈log₂⌈1/ε⌉⌉ + ⌈log₂(⌈log₂(n/k + 2)⌉ + 4)⌉ + 5` (for `1 ≤ k`, `0` for `k = 0`). -/
def prop4_6_seedLen (n k : Nat) (ε : ℚ) : Nat :=
  if k = 0 then 0
  else k + Nat.clog 2 k + 2 * Nat.clog 2 (Nat.ceil (1 / ε)) +
    Nat.clog 2 (Nat.clog 2 (n / k + 2) + 4) + 5

/-- **`Proposition 4.6` (Hoza–Lv Nonexplicit `k`-Wise Probably Uniform PRG):**
For every `k ≤ n` and `ε ∈ (0, 1)`, there exists a `k`-wise `ε`-probably uniform generator
`G : (Fin s → Bool) → (Fin n → Bool)` with seed length `s = prop4_6_seedLen n k ε`. -/
theorem proposition4_6_nonexplicit_prg {n k : Nat} (hk : k ≤ n) {ε : ℚ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ G : (Fin (prop4_6_seedLen n k ε) → Bool) → (Fin n → Bool),
      IsKWiseProbablyUniform
        (mapDist G (unifDist (Fin (prop4_6_seedLen n k ε) → Bool))) k ε := by
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨fun _ _ => false, fun S hS f hf_dep hf01 => ?_⟩
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)
    subst hS0
    have hconst : ∃ c : ℚ, ∀ y : Fin n → Bool, f y = c := ⟨f (fun _ => false), fun y =>
      hf_dep y _ fun i hi => absurd hi (Finset.notMem_empty i)⟩
    obtain ⟨c, hc⟩ := hconst
    have hc_nn : 0 ≤ c := by
      have hc0 := hc (fun _ => false)
      cases hf01 (fun _ => false) with | inl h => linarith | inr h => linarith
    have hfc : f = fun _ => c := funext hc
    rw [hfc, expect_const_rat, expect_const_rat]
    nlinarith
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hn1 : 1 ≤ n := le_trans hk1 hk
    let s := prop4_6_seedLen n k ε
    let N := 2 ^ s
    have hs_eq : s = k + Nat.clog 2 k + 2 * Nat.clog 2 (Nat.ceil (1 / ε)) +
        Nat.clog 2 (Nat.clog 2 (n / k + 2) + 4) + 5 := by
      dsimp only [s, prop4_6_seedLen]; simp [hk0]
    let UnifN := PNP.IK10MomentMethodChernoffCore.unifProbDist (Fin n → Bool)
    let D := PNP.BassilySmithShuffleSeparationCore.prodSeqProbDist (Fin n → Bool) N (fun _ => UnifN)
    let CIdx := Σ S : ((Finset.univ : Finset (Fin n)).powersetCard k), (S.1 → Bool)
    let Xc : CIdx → Fin N → (Fin N → Fin n → Bool) → Bool := fun c j G =>
      decide (∀ i : c.1.1, G j i.1 = c.2 i)
    have hSingleProb : ∀ (c : CIdx),
        PNP.IK10MomentMethodChernoffCore.expect UnifN
          (fun y => PNP.IK10MomentMethodChernoffCore.boolInd (!decide (∀ i : c.1.1, y i.1 = c.2 i))) =
          1 - (1 : ℝ) / (2 : ℝ) ^ k := by
      intro ⟨⟨S, hSm⟩, z⟩
      have hScard : S.card = k := (Finset.mem_powersetCard.mp hSm).2
      let extend : (S → Bool) × ((Finset.univ \ S : Finset (Fin n)) → Bool) ≃ (Fin n → Bool) :=
        { toFun := fun pr i => if h : i ∈ S then pr.1 ⟨i, h⟩
            else pr.2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩
          invFun := fun y => (fun i => y i.1, fun j => y j.1)
          left_inv := fun ⟨_, _⟩ => by
            ext i
            · simp [i.2]
            · have hnot : i.1 ∉ S := (Finset.mem_sdiff.mp i.2).2
              simp [hnot]
          right_inv := fun y => by funext i; by_cases h : i ∈ S <;> simp [h] }
      have hfib_card : (Finset.univ.filter fun y : Fin n → Bool => ∀ i : S, y i.1 = z i).card =
          2 ^ (n - k) := by
        let inj : ((Finset.univ \ S : Finset (Fin n)) → Bool) →
            { y : Fin n → Bool // ∀ i : S, y i.1 = z i } := fun v =>
          ⟨extend (z, v), fun i => by simp [extend, i.2]⟩
        have hbij : Function.Bijective inj := by
          refine ⟨fun v₁ v₂ heq => ?_, fun ⟨y, hy⟩ => ?_⟩
          · funext ⟨i, hi⟩
            have hnot : i ∉ S := (Finset.mem_sdiff.mp hi).2
            simpa [inj, extend, hnot] using congrFun (congrArg Subtype.val heq) i
          · refine ⟨fun j => y j.1, Subtype.ext (funext fun i => ?_)⟩
            by_cases hi : i ∈ S
            · simp [inj, extend, hi, hy ⟨i, hi⟩]
            · simp [inj, extend, hi]
        rw [← Fintype.card_subtype]
        calc Fintype.card { y : Fin n → Bool // ∀ i : S, y i.1 = z i }
            = Fintype.card ((Finset.univ \ S : Finset (Fin n)) → Bool) :=
              (Fintype.card_congr (Equiv.ofBijective inj hbij)).symm
          _ = 2 ^ (Finset.univ \ S : Finset (Fin n)).card := by
              rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe, Fintype.card_bool]
          _ = 2 ^ (n - k) := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
                hScard]
      have hcard_all : Fintype.card (Fin n → Bool) = 2 ^ n := by simp [Fintype.card_pi]
      have hhit_exp : PNP.IK10MomentMethodChernoffCore.expect UnifN
          (fun y => PNP.IK10MomentMethodChernoffCore.boolInd (decide (∀ i : S, y i.1 = z i))) =
          (1 : ℝ) / (2 : ℝ) ^ k := by
        unfold PNP.IK10MomentMethodChernoffCore.expect UnifN PNP.IK10MomentMethodChernoffCore.unifProbDist
          PNP.IK10MomentMethodChernoffCore.boolInd
        dsimp only
        rw [hcard_all, ← Finset.mul_sum]
        have hsum_ind : (∑ y : Fin n → Bool,
            (if decide (∀ i : S, y i.1 = z i) = true then (1 : ℝ) else 0)) = (2 : ℝ) ^ (n - k) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hfeq : (Finset.univ.filter fun y : Fin n → Bool =>
              decide (∀ i : S, y i.1 = z i) = true) =
              Finset.univ.filter fun y : Fin n → Bool => ∀ i : S, y i.1 = z i := by
            ext y; simp
          rw [hfeq, hfib_card]; norm_num
        rw [hsum_ind]
        have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - k) * (2 : ℝ) ^ k := by
          have : n = (n - k) + k := by omega
          conv_lhs => rw [this, pow_add]
        push_cast; rw [hpow]
        field_simp [(by positivity : (2 : ℝ) ^ (n - k) ≠ 0), (by positivity : (2 : ℝ) ^ k ≠ 0)]
      have hcomp_sum : PNP.IK10MomentMethodChernoffCore.expect UnifN
          (fun y => PNP.IK10MomentMethodChernoffCore.boolInd (!decide (∀ i : S, y i.1 = z i))) +
          PNP.IK10MomentMethodChernoffCore.expect UnifN
            (fun y => PNP.IK10MomentMethodChernoffCore.boolInd (decide (∀ i : S, y i.1 = z i))) = 1 := by
        unfold PNP.IK10MomentMethodChernoffCore.expect
        rw [← Finset.sum_add_distrib, ← Finset.sum_congr rfl fun y _ =>
          by
            have h1 : PNP.IK10MomentMethodChernoffCore.boolInd (!decide (∀ i : S, y i.1 = z i)) +
                PNP.IK10MomentMethodChernoffCore.boolInd (decide (∀ i : S, y i.1 = z i)) = 1 := by
              cases decide (∀ i : S, y i.1 = z i) <;> simp [PNP.IK10MomentMethodChernoffCore.boolInd]
            rw [← mul_add, h1, mul_one]]
        exact UnifN.sum_one
      linarith
    have hSubBd : ∀ c : CIdx, PNP.IK10MomentMethodChernoffCore.HasAllSubsetProdBound D
        (fun j G => !Xc c j G) (1 - (1 : ℝ) / (2 : ℝ) ^ k) := fun c T => by
      have hprod_eq : PNP.IK10MomentMethodChernoffCore.subsetProd (fun j G => !Xc c j G) T =
          fun G => ∏ j : Fin N, if j ∈ T then PNP.IK10MomentMethodChernoffCore.boolInd (!Xc c j G) else 1 := by
        funext G; dsimp only [PNP.IK10MomentMethodChernoffCore.subsetProd]
        rw [Finset.prod_ite_mem, Finset.univ_inter]
      rw [hprod_eq]
      have hex := PNP.BassilySmithShuffleSeparationCore.expect_prodSeqProbDist_prod
        N (fun _ => UnifN)
        (fun j y => if j ∈ T then PNP.IK10MomentMethodChernoffCore.boolInd
          (!decide (∀ i : c.1.1, y i.1 = c.2 i)) else 1)
      have hswap : PNP.IK10MomentMethodChernoffCore.expect D
          (fun G => ∏ j : Fin N, if j ∈ T then PNP.IK10MomentMethodChernoffCore.boolInd (!Xc c j G) else 1) =
          ∏ j : Fin N, PNP.IK10MomentMethodChernoffCore.expect UnifN (fun y =>
            if j ∈ T then PNP.IK10MomentMethodChernoffCore.boolInd (!decide (∀ i : c.1.1, y i.1 = c.2 i)) else 1) :=
        hex
      rw [hswap]
      have hper : ∀ j : Fin N,
          PNP.IK10MomentMethodChernoffCore.expect UnifN (fun y =>
            if j ∈ T then PNP.IK10MomentMethodChernoffCore.boolInd (!decide (∀ i : c.1.1, y i.1 = c.2 i)) else 1) =
            if j ∈ T then 1 - (1 : ℝ) / (2 : ℝ) ^ k else 1 := fun j => by
        by_cases hj : j ∈ T
        · simp only [hj, ↓reduceIte]; exact hSingleProb c
        · simp only [hj, ↓reduceIte]
          unfold PNP.IK10MomentMethodChernoffCore.expect
          simp [UnifN.sum_one]
      simp_rw [hper, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
      exact le_rfl
    let μ : ℝ := (1 : ℝ) / (2 : ℝ) ^ k
    let εR : ℝ := (ε : ℝ)
    have hεR0 : 0 < εR := by dsimp only [εR]; exact_mod_cast hε0
    have hεR1 : εR < 1 := by dsimp only [εR]; exact_mod_cast hε1
    have hμ0 : 0 < μ := by dsimp only [μ]; positivity
    have hμ1 : μ < 1 := by
      dsimp only [μ]; rw [div_lt_one (by positivity)]
      exact_mod_cast Nat.one_lt_pow hk0 (by decide : 1 < 2)
    have hTail : ∀ c : CIdx,
        PNP.IK10MomentMethodChernoffCore.probEvent D
          (fun G => (PNP.IK10MomentMethodChernoffCore.hitCount (Xc c) G : ℝ) ≤
            (1 - εR) * μ * (N : ℝ)) ≤
          Real.exp (-(N : ℝ) * (εR ^ 2 * μ / 2)) := fun c => by
      have hkl := PNP.IK10MomentMethodChernoffCore.ik10_chernoff_kl_lower D (Xc c)
        (γ := (1 - εR) * μ) (δ := μ) (mul_pos (by linarith) hμ0)
        (by nlinarith) hμ1 (hSubBd c)
      have hkl_ge := lower_klDiv_ge_sq_mul_half hμ0 hμ1 (le_of_lt hεR0) hεR1
      refine le_trans hkl (Real.exp_le_exp.mpr ?_)
      have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      nlinarith
    have hcard_CIdx : Fintype.card CIdx = Nat.choose n k * 2 ^ k := by
      dsimp only [CIdx]; rw [Fintype.card_sigma]
      have hconst : ∀ S : ((Finset.univ : Finset (Fin n)).powersetCard k),
          Fintype.card (S.1 → Bool) = 2 ^ k := fun S => by
        rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
          (Finset.mem_powersetCard.mp S.2).2]; simp
      simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        Finset.card_powersetCard, Fintype.card_fin, smul_eq_mul]
    have hchoose_bd : (Fintype.card CIdx : ℝ) ≤
        ((2 * Real.exp 1 * (n : ℝ)) / (k : ℝ)) ^ k := by
      rw [hcard_CIdx]
      have hsum_pos : (Nat.choose n k : ℝ) * ((k : ℝ) / (n : ℝ)) ^ k ≤
          ((k : ℝ) / (n : ℝ) + 1) ^ n := by
        rw [add_pow]
        have hk_mem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
        have hterm : (Nat.choose n k : ℝ) * ((k : ℝ) / (n : ℝ)) ^ k =
            ((k : ℝ) / (n : ℝ)) ^ k * (1 : ℝ) ^ (n - k) * (Nat.choose n k : ℝ) := by ring
        rw [hterm]
        exact Finset.single_le_sum (f := fun j =>
          ((k : ℝ) / (n : ℝ)) ^ j * (1 : ℝ) ^ (n - j) * (Nat.choose n j : ℝ))
          (fun j _ => by positivity) hk_mem
      have hexp_bd : ((k : ℝ) / (n : ℝ) + 1) ^ n ≤ Real.exp (k : ℝ) := by
        have h1 : (k : ℝ) / (n : ℝ) + 1 ≤ Real.exp ((k : ℝ) / (n : ℝ)) :=
          Real.add_one_le_exp ((k : ℝ) / (n : ℝ))
        calc ((k : ℝ) / (n : ℝ) + 1) ^ n ≤ (Real.exp ((k : ℝ) / (n : ℝ))) ^ n :=
              pow_le_pow_left₀ (by positivity) h1 n
          _ = Real.exp ((n : ℝ) * ((k : ℝ) / (n : ℝ))) := (Real.exp_nat_mul _ n).symm
          _ = Real.exp (k : ℝ) := by
              have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn1
              field_simp [hnne]
      have hpow_kn : 0 < ((k : ℝ) / (n : ℝ)) ^ k := by positivity
      have hck : (Nat.choose n k : ℝ) ≤ (Real.exp 1 * ((n : ℝ) / (k : ℝ))) ^ k := by
        rw [mul_pow, ← Real.exp_nat_mul, mul_one, div_pow]
        have h1 := le_trans hsum_pos hexp_bd
        rw [div_pow] at h1
        have hkne : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
        have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn1
        rw [← le_div_iff₀ (div_pos (pow_pos (by positivity) k) (pow_pos (by positivity) k))] at h1
        calc (Nat.choose n k : ℝ) ≤ Real.exp k / ((k : ℝ) ^ k / (n : ℝ) ^ k) := h1
          _ = Real.exp k * ((n : ℝ) ^ k / (k : ℝ) ^ k) := by field_simp [hkne, hnne]
      push_cast
      calc (Nat.choose n k : ℝ) * (2 : ℝ) ^ k
          ≤ (Real.exp 1 * ((n : ℝ) / (k : ℝ))) ^ k * (2 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right hck (by positivity)
        _ = (2 * Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by rw [← mul_pow]; congr 1; ring
    have hlog_bd : Real.log (2 * Real.exp 1 * (n : ℝ) / (k : ℝ)) ≤
        ((Nat.clog 2 (n / k + 2) : ℝ) + 2) := by
      have hn_le : (n : ℝ) ≤ (k : ℝ) * ((n / k + 1 : Nat) : ℝ) := by
        have hdm := Nat.div_add_mod n k; have hmod := Nat.mod_lt n hk1
        exact_mod_cast (by rw [mul_add, mul_one]; omega : n ≤ k * (n / k + 1))
      have hnk_le : (2 * Real.exp 1 * (n : ℝ) / (k : ℝ)) ≤
          Real.exp 1 * (2 : ℝ) ^ (Nat.clog 2 (n / k + 2) + 1) := by
        have hdiv_le : (n : ℝ) / (k : ℝ) ≤ ((n / k + 2 : Nat) : ℝ) := by
          rw [div_le_iff₀ (by exact_mod_cast hk1 : (0 : ℝ) < (k : ℝ))]
          have h12 : ((n / k + 1 : Nat) : ℝ) ≤ ((n / k + 2 : Nat) : ℝ) := by
            exact_mod_cast (by omega : n / k + 1 ≤ n / k + 2)
          rw [mul_comm _ (k : ℝ)]
          exact le_trans hn_le (mul_le_mul_of_nonneg_left h12 (Nat.cast_nonneg k))
        have hpow_clog : ((n / k + 2 : Nat) : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (n / k + 2) := by
          exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (n / k + 2)
        calc (2 * Real.exp 1 * (n : ℝ) / (k : ℝ))
            = Real.exp 1 * (2 * ((n : ℝ) / (k : ℝ))) := by ring
          _ ≤ Real.exp 1 * (2 * (2 : ℝ) ^ Nat.clog 2 (n / k + 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_trans hdiv_le hpow_clog)
                (by norm_num)) (Real.exp_pos 1).le
          _ = Real.exp 1 * (2 : ℝ) ^ (Nat.clog 2 (n / k + 2) + 1) := by rw [pow_succ]; ring
      have hlog_2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc Real.log (2 * Real.exp 1 * (n : ℝ) / (k : ℝ))
          ≤ Real.log (Real.exp 1 * (2 : ℝ) ^ (Nat.clog 2 (n / k + 2) + 1)) :=
            Real.log_le_log (by positivity) hnk_le
        _ = Real.log (Real.exp 1) + Real.log ((2 : ℝ) ^ (Nat.clog 2 (n / k + 2) + 1)) :=
            Real.log_mul (Real.exp_pos 1).ne' (by positivity)
        _ = 1 + ((Nat.clog 2 (n / k + 2) + 1 : Nat) : ℝ) * Real.log 2 := by
            rw [Real.log_exp, Real.log_pow]
        _ ≤ 1 + ((Nat.clog 2 (n / k + 2) : ℝ) + 1) * 1 := by
            push_cast; nlinarith
        _ = (Nat.clog 2 (n / k + 2) : ℝ) + 2 := by ring
    have hexp_tail_bd : (N : ℝ) * (εR ^ 2 * μ / 2) ≥
        16 * (k : ℝ) * ((Nat.clog 2 (n / k + 2) : ℝ) + 4) := by
      have hsk_eq : (N : ℝ) * μ = (2 : ℝ) ^ (s - k) := by
        dsimp only [N, μ]
        have hs_ge : k ≤ s := by rw [hs_eq]; omega
        have hs_add : s = (s - k) + k := by omega
        conv_lhs => rw [hs_add, pow_add]
        push_cast
        field_simp [(by positivity : (2 : ℝ) ^ k ≠ 0)]
      have h2s_eq : (2 : ℝ) ^ (s - k) =
          (2 : ℝ) ^ Nat.clog 2 k * ((2 : ℝ) ^ Nat.clog 2 (Nat.ceil (1 / ε))) ^ 2 *
          (2 : ℝ) ^ Nat.clog 2 (Nat.clog 2 (n / k + 2) + 4) * 32 := by
        have hex : s - k = Nat.clog 2 k + 2 * Nat.clog 2 (Nat.ceil (1 / ε)) +
            Nat.clog 2 (Nat.clog 2 (n / k + 2) + 4) + 5 := by rw [hs_eq]; omega
        rw [hex, pow_add, pow_add, pow_add, mul_comm 2 (Nat.clog 2 (Nat.ceil (1 / ε))), pow_mul]
        norm_num
      have h1 : (k : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 k := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) k
      have h2 : 1 ≤ εR ^ 2 * ((2 : ℝ) ^ Nat.clog 2 (Nat.ceil (1 / ε))) ^ 2 := by
        have he_pow : 1 / ε ≤ (2 : ℚ) ^ Nat.clog 2 (Nat.ceil (1 / ε)) :=
          le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) _)
        have hε2 : 1 ≤ (2 : ℚ) ^ Nat.clog 2 (Nat.ceil (1 / ε)) * ε := (div_le_iff₀ hε0).mp he_pow
        have hε2_r : 1 ≤ εR * (2 : ℝ) ^ Nat.clog 2 (Nat.ceil (1 / ε)) := by
          dsimp only [εR]
          have : (1 : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (Nat.ceil (1 / ε)) * (ε : ℝ) := by exact_mod_cast hε2
          linarith
        nlinarith [sq_nonneg (εR * (2 : ℝ) ^ Nat.clog 2 (Nat.ceil (1 / ε)) - 1)]
      have h3 : ((Nat.clog 2 (n / k + 2) + 4 : Nat) : ℝ) ≤
          (2 : ℝ) ^ Nat.clog 2 (Nat.clog 2 (n / k + 2) + 4) := by
        exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) _
      rw [show (N : ℝ) * (εR ^ 2 * μ / 2) = ((N : ℝ) * μ) * εR ^ 2 / 2 by ring, hsk_eq, h2s_eq]
      have hmul : (k : ℝ) * 1 * ((Nat.clog 2 (n / k + 2) : ℝ) + 4) ≤
          (2 : ℝ) ^ Nat.clog 2 k * (εR ^ 2 * ((2 : ℝ) ^ Nat.clog 2 (Nat.ceil (1 / ε))) ^ 2) *
          (2 : ℝ) ^ Nat.clog 2 (Nat.clog 2 (n / k + 2) + 4) := by
        have h3' : ((Nat.clog 2 (n / k + 2) : ℝ) + 4) ≤
            (2 : ℝ) ^ Nat.clog 2 (Nat.clog 2 (n / k + 2) + 4) := by
          exact_mod_cast h3
        exact mul_le_mul (mul_le_mul h1 h2 (by norm_num) (by positivity)) h3' (by positivity) (by positivity)
      linarith
    have hsum_lt_one : (Fintype.card CIdx : ℝ) * Real.exp (-(N : ℝ) * (εR ^ 2 * μ / 2)) < 1 := by
      have hchoose_exp : (Fintype.card CIdx : ℝ) ≤
          Real.exp ((k : ℝ) * ((Nat.clog 2 (n / k + 2) : ℝ) + 2)) := by
        have heq_base : ((2 * Real.exp 1 * (n : ℝ)) / (k : ℝ)) ^ k =
            Real.exp ((k : ℝ) * Real.log (2 * Real.exp 1 * (n : ℝ) / (k : ℝ))) := by
          rw [← Real.log_pow, Real.exp_log (pow_pos (by positivity) k)]
        refine le_trans hchoose_bd ?_
        rw [heq_base]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog_bd (Nat.cast_nonneg k))
      have hprod_le : (Fintype.card CIdx : ℝ) * Real.exp (-(N : ℝ) * (εR ^ 2 * μ / 2)) ≤
          Real.exp (-1) := by
        calc (Fintype.card CIdx : ℝ) * Real.exp (-(N : ℝ) * (εR ^ 2 * μ / 2))
            ≤ Real.exp ((k : ℝ) * ((Nat.clog 2 (n / k + 2) : ℝ) + 2)) *
                Real.exp (-(N : ℝ) * (εR ^ 2 * μ / 2)) :=
              mul_le_mul_of_nonneg_right hchoose_exp (Real.exp_pos _).le
          _ = Real.exp ((k : ℝ) * ((Nat.clog 2 (n / k + 2) : ℝ) + 2) - (N : ℝ) * (εR ^ 2 * μ / 2)) := by
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-1) := by
              apply Real.exp_le_exp.mpr
              have hk_r1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
              have hcl_nn : (0 : ℝ) ≤ (Nat.clog 2 (n / k + 2) : ℝ) := Nat.cast_nonneg _
              nlinarith
      exact lt_of_le_of_lt hprod_le (Real.exp_lt_one_iff.mpr (by norm_num))
    have hexistsG : ∃ G : Fin N → Fin n → Bool, ∀ c : CIdx,
        (1 - εR) * μ * (N : ℝ) ≤ (PNP.IK10MomentMethodChernoffCore.hitCount (Xc c) G : ℝ) := by
      by_contra hnone; push Not at hnone
      have hbad : ∀ G : Fin N → Fin n → Bool, D.p G ≤
          ∑ c : CIdx, if (PNP.IK10MomentMethodChernoffCore.hitCount (Xc c) G : ℝ) ≤
            (1 - εR) * μ * (N : ℝ) then D.p G else 0 := fun G => by
        obtain ⟨cG, hcG⟩ := hnone G
        calc D.p G = if (PNP.IK10MomentMethodChernoffCore.hitCount (Xc cG) G : ℝ) ≤
              (1 - εR) * μ * (N : ℝ) then D.p G else 0 := by
              split_ifs with h
              · rfl
              · exact absurd hcG.le h
          _ ≤ _ := Finset.single_le_sum
              (f := fun c : CIdx => if (PNP.IK10MomentMethodChernoffCore.hitCount (Xc c) G : ℝ) ≤
                (1 - εR) * μ * (N : ℝ) then D.p G else 0)
              (fun (c : CIdx) _ => by split_ifs <;> [exact D.nonneg G; exact le_rfl])
              (Finset.mem_univ cG)
      have hsum_ge : 1 ≤ ∑ c : CIdx, PNP.IK10MomentMethodChernoffCore.probEvent D
          (fun G => (PNP.IK10MomentMethodChernoffCore.hitCount (Xc c) G : ℝ) ≤
            (1 - εR) * μ * (N : ℝ)) := by
        calc (1 : ℝ) = ∑ G : Fin N → Fin n → Bool, D.p G := D.sum_one.symm
          _ ≤ ∑ G, ∑ c : CIdx, if (PNP.IK10MomentMethodChernoffCore.hitCount (Xc c) G : ℝ) ≤
                (1 - εR) * μ * (N : ℝ) then D.p G else 0 := Finset.sum_le_sum fun G _ => hbad G
          _ = _ := Finset.sum_comm
      have hsum_lt : ∑ c : CIdx, PNP.IK10MomentMethodChernoffCore.probEvent D
          (fun G => (PNP.IK10MomentMethodChernoffCore.hitCount (Xc c) G : ℝ) ≤
            (1 - εR) * μ * (N : ℝ)) < 1 := by
        calc ∑ c : CIdx, _ ≤ ∑ _c : CIdx, Real.exp (-(N : ℝ) * (εR ^ 2 * μ / 2)) :=
              Finset.sum_le_sum fun c _ => hTail c
          _ = (Fintype.card CIdx : ℝ) * Real.exp (-(N : ℝ) * (εR ^ 2 * μ / 2)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ < 1 := hsum_lt_one
      linarith
    obtain ⟨G, hG⟩ := hexistsG
    refine ⟨fun seed => G (bitsToFinPow2 s seed), ?_⟩
    refine isKWiseProbablyUniform_of_conjunctions _ hk (le_of_lt hε0) (le_of_lt hε1) fun S hScard z => ?_
    let c : CIdx := ⟨⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩⟩, z⟩
    have hGc := hG c
    have hexp_eq_real : (expect (mapDist (fun seed => G (bitsToFinPow2 s seed))
        (unifDist (Fin s → Bool))) (fun x => if (∀ i : S, x i.1 = z i) then (1 : ℚ) else 0) : ℝ) =
        (PNP.IK10MomentMethodChernoffCore.hitCount (Xc c) G : ℝ) / (N : ℝ) := by
      rw [expect_mapDist]
      unfold expect
      have hcard_s : Fintype.card (Fin s → Bool) = N := by simp [N, Fintype.card_pi]
      simp_rw [unifDist_apply, hcard_s]
      rw [← Finset.mul_sum]
      have hsum_nat : (∑ seed : Fin s → Bool,
          if (∀ i : S, G (bitsToFinPow2 s seed) i.1 = z i) then (1 : ℚ) else 0) =
          (PNP.IK10MomentMethodChernoffCore.hitCount (Xc c) G : ℚ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hbij : (Finset.univ.filter fun seed : Fin s → Bool =>
            ∀ i : S, G (bitsToFinPow2 s seed) i.1 = z i).card =
            (Finset.univ.filter fun j : Fin N => Xc c j G = true).card := by
          refine Finset.card_bij (fun seed _ => bitsToFinPow2 s seed)
            (fun seed hs => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Xc, c, decide_eq_true_eq] at hs ⊢
              exact hs)
            (fun _ _ _ _ heq => (bitsToFinPow2 s).injective heq)
            (fun j hj => ⟨(bitsToFinPow2 s).symm j, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Xc, c, decide_eq_true_eq] at hj ⊢
              simpa using hj, by simp⟩)
        exact_mod_cast hbij
      rw [hsum_nat]
      push_cast; rw [inv_mul_eq_div]
    have hreal_le : ((1 - ε) / (2 : ℚ) ^ k : ℝ) ≤
        ((expect (mapDist (fun seed => G (bitsToFinPow2 s seed)) (unifDist (Fin s → Bool)))
          (fun x => if (∀ i : S, x i.1 = z i) then (1 : ℚ) else 0) : ℚ) : ℝ) := by
      rw [hexp_eq_real, le_div_iff₀ (by positivity : (0 : ℝ) < (N : ℝ))]
      dsimp only [εR, μ] at hGc
      push_cast; rw [div_eq_mul_one_div]; exact hGc
    exact_mod_cast hreal_le

end NonexplicitPRG

/-! ## Section 3: Subcube Partitions & Fooling Near-Maximal Trees (`Def 5.1`, `Lem 5.2`, `Thm 1.5`, `Thm 5.3`) -/

section SubcubePartitionsAndDecisionTrees

/-- Embed a combinatorial `Subcube n Bool` (`DeterministicQueryLiftingCore`) as a read-once
conjunction `ROClause n` matching `c.fixed` to `c.assign`. -/
def subcubeToTerm {n : Nat} (c : Subcube n Bool) : ROClause n where
  lits := c.fixed.map fun v => { var := v, neg := !(c.assign v) }
  vars_nodup := by rw [List.map_map]; simpa [Function.comp_def] using c.fixed_nodup

/-- Width `(subcubeToTerm c).width` equals `c.fixed.length`. -/
theorem subcubeToTerm_width {n : Nat} (c : Subcube n Bool) :
    (subcubeToTerm c).width = c.fixed.length := by
  dsimp only [subcubeToTerm, ROClause.width]; rw [List.length_map]

/-- Membership indicator `termInd (subcubeToTerm c) z` equals `boolIndQ (c.mem z)`. -/
theorem termInd_subcubeToTerm_eq {n : Nat} (c : Subcube n Bool) (z : Assignment n) :
    termInd (subcubeToTerm c) z = boolIndQ (c.mem z) := by
  have hev : (subcubeToTerm c).evalTerm z = c.mem z := by
    dsimp only [ROClause.evalTerm, subcubeToTerm, Subcube.mem]
    induction c.fixed with
    | nil => rfl
    | cons v vs ih =>
        simp only [List.map_cons, List.all_cons, ih]
        congr 1; unfold Literal.eval
        cases c.assign v <;> cases z v <;> rfl
  simp [termInd, boolIndQ, hev]

/-- Maximum width (number of fixed coordinates) of any subcube in `P : SubcubePartition f`
(`Definition 5.1`). -/
def subcubePartitionWidth {n : Nat} {f : Assignment n → Bool} (P : SubcubePartition f) : Nat :=
  P.cubes.foldr (fun c m => max c.fixed.length m) 0

/-- Every subcube in `P` fixes at most `subcubePartitionWidth P` coordinates. -/
theorem le_subcubePartitionWidth {n : Nat} {f : Assignment n → Bool}
    (P : SubcubePartition f) {c : Subcube n Bool} (hc : c ∈ P.cubes) :
    c.fixed.length ≤ subcubePartitionWidth P := by
  have hgen : ∀ cs : List (Subcube n Bool), c ∈ cs →
      c.fixed.length ≤ cs.foldr (fun d m => max d.fixed.length m) 0 := by
    intro cs hcs
    induction cs with
    | nil => cases hcs
    | cons d ds ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hcs with rfl | hds
        · exact le_max_left _ _
        · exact le_trans (ih hds) (le_max_right _ _)
  exact hgen P.cubes hc

/-- Every width-`k` subcube partition has size at most `2 ^ k` (`Definition 5.1`). -/
theorem subcubePartition_size_le_two_pow_width {n : Nat} {f : Assignment n → Bool}
    (P : SubcubePartition f) : P.size ≤ 2 ^ subcubePartitionWidth P :=
  subcubePartition_size_le_two_pow P fun _ hc => le_subcubePartitionWidth P hc

-- Auxiliary compiler from `QueryDT n Bool` to a list of disjoint subcubes with path tracking.
private def queryDTToSubcubesAux {n : Nat} :
    QueryDT n Bool → (fixed : List (Fin n)) → fixed.Nodup → (Fin n → Bool) →
      List (Subcube n Bool)
  | .leaf out, fixed, hnd, assign =>
      [{ fixed := fixed, fixed_nodup := hnd, assign := assign, val := out }]
  | .branch q k, fixed, hnd, assign =>
      if hq : q ∈ fixed then
        queryDTToSubcubesAux (k (assign q)) fixed hnd assign
      else
        have hnd' : (q :: fixed).Nodup := List.nodup_cons.mpr ⟨hq, hnd⟩
        queryDTToSubcubesAux (k false) (q :: fixed) hnd' (Function.update assign q false) ++
        queryDTToSubcubesAux (k true) (q :: fixed) hnd' (Function.update assign q true)

-- Path invariant for `queryDTToSubcubesAux`: size ≤ leaves, width ≤ path + depth, partition, evaluation.
private theorem queryDTToSubcubesAux_spec {n : Nat} :
    ∀ (T : QueryDT n Bool) (fixed : List (Fin n)) (hnd : fixed.Nodup) (assign : Fin n → Bool),
      (queryDTToSubcubesAux T fixed hnd assign).length ≤ dtLeaves T ∧
      (∀ c ∈ queryDTToSubcubesAux T fixed hnd assign,
        c.fixed.length ≤ fixed.length + dtDepth T ∧
        (∀ v ∈ fixed, v ∈ c.fixed ∧ c.assign v = assign v) ∧
        (∀ z : Assignment n, c.mem z = true → T.eval z = c.val)) ∧
      (∀ z : Assignment n,
        ((queryDTToSubcubesAux T fixed hnd assign).filter fun c => c.mem z).length =
          if (fixed.all fun v => z v == assign v) then 1 else 0)
  | .leaf out, fixed, hnd, assign => by
      dsimp only [queryDTToSubcubesAux, dtLeaves, dtDepth]
      refine ⟨le_rfl, fun c hc => ?_, fun z => ?_⟩
      · obtain rfl := List.mem_singleton.mp hc
        exact ⟨Nat.le_refl _, fun v hv => ⟨hv, rfl⟩, fun _ _ => rfl⟩
      · simp only [List.filter_cons, Subcube.mem]
        cases h : fixed.all fun v => z v == assign v <;> simp
  | .branch q k, fixed, hnd, assign => by
      dsimp only [queryDTToSubcubesAux, dtLeaves, dtDepth]
      by_cases hq : q ∈ fixed
      · simp only [hq, ↓reduceDIte]
        obtain ⟨hlen, hinv, hpart⟩ := queryDTToSubcubesAux_spec (k (assign q)) fixed hnd assign
        have hle_leaves : dtLeaves (k (assign q)) ≤ dtLeaves (k false) + dtLeaves (k true) := by
          cases assign q <;> omega
        have hle_depth : dtDepth (k (assign q)) ≤ max (dtDepth (k false)) (dtDepth (k true)) := by
          cases assign q
          · exact le_max_left _ _
          · exact le_max_right _ _
        refine ⟨le_trans hlen hle_leaves, fun c hc => ?_, hpart⟩
        obtain ⟨hclen, hcpath, hceval⟩ := hinv c hc
        refine ⟨by omega, hcpath, fun z hcmem => ?_⟩
        obtain ⟨hq_mem, hq_ass⟩ := hcpath q hq
        have hzq : z q = assign q := by
          have hall := List.all_eq_true.mp hcmem q hq_mem
          simpa [hq_ass] using eq_of_beq hall
        change (k (z q)).eval z = c.val
        rw [hzq]; exact hceval z hcmem
      · simp only [hq, ↓reduceDIte]
        have hnd' : (q :: fixed).Nodup := List.nodup_cons.mpr ⟨hq, hnd⟩
        obtain ⟨hlenF, hinvF, hpartF⟩ :=
          queryDTToSubcubesAux_spec (k false) (q :: fixed) hnd' (Function.update assign q false)
        obtain ⟨hlenT, hinvT, hpartT⟩ :=
          queryDTToSubcubesAux_spec (k true) (q :: fixed) hnd' (Function.update assign q true)
        refine ⟨by rw [List.length_append]; omega, fun c hc => ?_, fun z => ?_⟩
        · rcases List.mem_append.mp hc with hcF | hcT
          · obtain ⟨hclen, hcpath, hceval⟩ := hinvF c hcF
            have hlen' : c.fixed.length ≤ fixed.length + (max (dtDepth (k false)) (dtDepth (k true)) + 1) := by
              simp only [List.length_cons] at hclen
              have := le_max_left (dtDepth (k false)) (dtDepth (k true))
              omega
            refine ⟨hlen', fun v hv => ?_, fun z hcmem => ?_⟩
            · have hv' := hcpath v (List.mem_cons_of_mem q hv)
              have hne : v ≠ q := fun heq => hq (heq ▸ hv)
              simpa [Function.update_of_ne hne] using hv'
            · obtain ⟨hq_mem, hq_ass⟩ := hcpath q List.mem_cons_self
              have hzq : z q = false := by
                have hall := List.all_eq_true.mp hcmem q hq_mem
                simpa [hq_ass] using eq_of_beq hall
              change (k (z q)).eval z = c.val
              rw [hzq]; exact hceval z hcmem
          · obtain ⟨hclen, hcpath, hceval⟩ := hinvT c hcT
            have hlen' : c.fixed.length ≤ fixed.length + (max (dtDepth (k false)) (dtDepth (k true)) + 1) := by
              simp only [List.length_cons] at hclen
              have := le_max_right (dtDepth (k false)) (dtDepth (k true))
              omega
            refine ⟨hlen', fun v hv => ?_, fun z hcmem => ?_⟩
            · have hv' := hcpath v (List.mem_cons_of_mem q hv)
              have hne : v ≠ q := fun heq => hq (heq ▸ hv)
              simpa [Function.update_of_ne hne] using hv'
            · obtain ⟨hq_mem, hq_ass⟩ := hcpath q List.mem_cons_self
              have hzq : z q = true := by
                have hall := List.all_eq_true.mp hcmem q hq_mem
                simpa [hq_ass] using eq_of_beq hall
              change (k (z q)).eval z = c.val
              rw [hzq]; exact hceval z hcmem
        · rw [List.filter_append, List.length_append, hpartF z, hpartT z]
          have hall_eq : ∀ b : Bool,
              ((q :: fixed).all fun v => z v == Function.update assign q b v) =
                ((z q == b) && (fixed.all fun v => z v == assign v)) := fun b => by
            simp only [List.all_cons, Function.update_self]
            congr 1; apply list_all_congr; intro v hv
            have hne : v ≠ q := fun heq => hq (heq ▸ hv)
            simp [Function.update_of_ne hne]
          rw [hall_eq false, hall_eq true]
          cases hzq : z q <;> cases hfx : fixed.all fun v => z v == assign v <;> simp

/-- Compile any deterministic query decision tree `T : QueryDT n Bool` into a disjoint subcube
partition of `T.eval` with size at most `dtLeaves T` and width at most `dtDepth T` (`Def 5.1`). -/
def queryDTToSubcubePartition {n : Nat} (T : QueryDT n Bool) : SubcubePartition T.eval where
  cubes := queryDTToSubcubesAux T [] List.nodup_nil (fun _ => false)
  unique z := by
    have h := (queryDTToSubcubesAux_spec T [] List.nodup_nil (fun _ => false)).2.2 z
    simpa using h
  monochromatic c hc z hmem :=
    (queryDTToSubcubesAux_spec T [] List.nodup_nil (fun _ => false)).2.1 c hc |>.2.2 z hmem

/-- `queryDTToSubcubePartition T` has size at most `dtLeaves T`. -/
theorem queryDTToSubcubePartition_size_le {n : Nat} (T : QueryDT n Bool) :
    (queryDTToSubcubePartition T).size ≤ dtLeaves T :=
  (queryDTToSubcubesAux_spec T [] List.nodup_nil (fun _ => false)).1

/-- `queryDTToSubcubePartition T` has width at most `dtDepth T`. -/
theorem queryDTToSubcubePartition_width_le {n : Nat} (T : QueryDT n Bool) :
    subcubePartitionWidth (queryDTToSubcubePartition T) ≤ dtDepth T := by
  have hgen : ∀ cs : List (Subcube n Bool), (∀ c ∈ cs, c.fixed.length ≤ dtDepth T) →
      cs.foldr (fun d m => max d.fixed.length m) 0 ≤ dtDepth T := fun cs hcs => by
    induction cs with
    | nil => simp
    | cons d ds ih =>
        simp only [List.foldr_cons]
        exact max_le (hcs d List.mem_cons_self) (ih fun e he => hcs e (List.mem_cons_of_mem d he))
  refine hgen _ fun c hc => ?_
  have h1 := (queryDTToSubcubesAux_spec T [] List.nodup_nil (fun _ => false)).2.1 c hc |>.1
  simpa using h1

private def flipSubcube {n : Nat} (c : Subcube n Bool) : Subcube n Bool where
  fixed := c.fixed
  fixed_nodup := c.fixed_nodup
  assign := c.assign
  val := !c.val

-- Complement subcube partition computing `fun z => !f z` with identical subcubes (`fixed`, `assign`).
private def flipSubcubePartition {n : Nat} {f : Assignment n → Bool}
    (P : SubcubePartition f) : SubcubePartition (fun z => !f z) where
  cubes := P.cubes.map flipSubcube
  unique z := by
    have hlen : ∀ (cs : List (Subcube n Bool)),
        ((cs.map flipSubcube).filter fun c => c.mem z).length =
        (cs.filter fun c => c.mem z).length := fun cs => by
      induction cs with
      | nil => rfl
      | cons c cs ih =>
          have hmem : (flipSubcube c).mem z = c.mem z := rfl
          simp only [List.map_cons, List.filter_cons, hmem]
          cases hc : c.mem z <;> simp [hc, ih]
    rw [hlen]; exact P.unique z
  monochromatic c hc z hmem := by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    have hdm : d.mem z = true := hmem
    rw [P.monochromatic d hd z hdm]; rfl

-- One-sided lower bound from `IsKWiseProbablyUniform` for any `SubcubePartition f`.
private theorem subcubePartition_lower_bound {n k : Nat}
    {X : NisanZuckermanExtractorCore.Dist (Fin n → Bool)} {ε : ℚ}
    (hX : IsKWiseProbablyUniform X k ε) (_hε0 : 0 ≤ ε) (_hε1 : ε ≤ 1)
    {f : Assignment n → Bool} (P : SubcubePartition f) :
    let B := P.cubes.filter fun c => decide (k < c.fixed.length)
    expect (unifDist (Fin n → Bool)) (fun z => boolIndQ (f z)) -
      (B.map fun c => expect (unifDist (Fin n → Bool)) (termInd (subcubeToTerm c))).sum - ε ≤
      expect X (fun z => boolIndQ (f z)) := by
  intro B
  let S := P.cubes.filter fun c => decide (c.fixed.length ≤ k)
  let U := unifDist (Fin n → Bool)
  have hdecomp : ∀ (cs : List (Subcube n Bool)) (z : Assignment n),
      (cs.filter fun c => c.mem z).length = 1 →
      (∀ c ∈ cs, c.mem z = true → f z = c.val) →
      boolIndQ (f z) = (cs.map fun c => boolIndQ c.val * termInd (subcubeToTerm c) z).sum := by
    intro cs z huniq hmono
    induction cs with
    | nil => simp at huniq
    | cons c cs ih =>
        simp only [List.map_cons, List.sum_cons, termInd_subcubeToTerm_eq]
        by_cases hcm : c.mem z = true
        · have hfz : f z = c.val := hmono c List.mem_cons_self hcm
          have h0 : (cs.filter fun d => d.mem z).length = 0 := by
            simp only [List.filter_cons, hcm, ↓reduceIte, List.length_cons] at huniq
            omega
          have hnone : ∀ d ∈ cs, d.mem z = false := fun d hd => by
            by_contra hne; have htr : d.mem z = true := Bool.eq_true_of_not_eq_false hne
            have hmem : d ∈ cs.filter fun d => d.mem z := List.mem_filter.mpr ⟨hd, htr⟩
            have hpos := List.length_pos_of_mem hmem
            omega
          have hsum0 : (cs.map fun d => boolIndQ d.val * boolIndQ (d.mem z)).sum = 0 := by
            clear huniq hmono ih h0 hcm hfz
            induction cs with
            | nil => simp
            | cons d ds ihd =>
                simp only [List.map_cons, List.sum_cons, hnone d List.mem_cons_self]
                rw [ihd fun e he => hnone e (List.mem_cons_of_mem d he), add_zero]
                simp [boolIndQ]
          rw [hsum0, add_zero, hcm, hfz]; simp [boolIndQ]
        · have hcf : c.mem z = false := Bool.eq_false_iff.mpr hcm
          have huniq' : (cs.filter fun d => d.mem z).length = 1 := by
            simp only [List.filter_cons, hcf, Bool.false_eq_true, ↓reduceIte] at huniq; exact huniq
          have ih' := ih huniq' fun d hd => hmono d (List.mem_cons_of_mem c hd)
          simp_rw [← termInd_subcubeToTerm_eq] at ih' ⊢
          rw [termInd_subcubeToTerm_eq, hcf, show boolIndQ false = 0 from rfl, mul_zero, zero_add]
          exact ih'
  have hpart_pt : ∀ z : Assignment n,
      (P.cubes.map fun c => termInd (subcubeToTerm c) z).sum = 1 := fun z => by
    have hconst : ∀ (cs : List (Subcube n Bool)),
        (cs.filter fun c => c.mem z).length = 1 →
        (cs.map fun c => termInd (subcubeToTerm c) z).sum = 1 := fun cs huniq => by
      induction cs with
      | nil => simp at huniq
      | cons c cs ih =>
          simp only [List.map_cons, List.sum_cons, termInd_subcubeToTerm_eq]
          by_cases hcm : c.mem z = true
          · have h0 : (cs.filter fun d => d.mem z).length = 0 := by
              simp only [List.filter_cons, hcm, ↓reduceIte, List.length_cons] at huniq; omega
            have hnone : ∀ d ∈ cs, d.mem z = false := fun d hd => by
              by_contra hne; have htr : d.mem z = true := Bool.eq_true_of_not_eq_false hne
              have hmem : d ∈ cs.filter fun d => d.mem z := List.mem_filter.mpr ⟨hd, htr⟩
              have := List.length_pos_of_mem hmem; omega
            have hs0 : (cs.map fun d => boolIndQ (d.mem z)).sum = 0 := by
              clear huniq ih h0 hcm
              induction cs with
              | nil => simp
              | cons d ds ihd =>
                  simp only [List.map_cons, List.sum_cons, hnone d List.mem_cons_self]
                  rw [ihd fun e he => hnone e (List.mem_cons_of_mem d he), add_zero]
                  rfl
            rw [hs0, add_zero, hcm]; rfl
          · have hcf := Bool.eq_false_iff.mpr hcm
            have huniq' : (cs.filter fun d => d.mem z).length = 1 := by
              simp only [List.filter_cons, hcf, Bool.false_eq_true, ↓reduceIte] at huniq; exact huniq
            have ih' := ih huniq'
            simp_rw [← termInd_subcubeToTerm_eq] at ih' ⊢
            rw [termInd_subcubeToTerm_eq, hcf, show boolIndQ false = 0 from rfl, zero_add]
            exact ih'
    exact hconst P.cubes (P.unique z)
  have hexp_sum : ∀ (E : NisanZuckermanExtractorCore.Dist (Fin n → Bool))
      (cs : List (Subcube n Bool)) (w : Subcube n Bool → ℚ),
      expect E (fun z => (cs.map fun c => w c * termInd (subcubeToTerm c) z).sum) =
        (cs.map fun c => w c * expect E (termInd (subcubeToTerm c))).sum := fun E cs w => by
    induction cs with
    | nil => simp [expect_const_rat]
    | cons c cs ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [expect_add_rat, expect_smul_rat, ih]
  have hsplit_sum : ∀ (cs : List (Subcube n Bool)) (g : Subcube n Bool → ℚ),
      (cs.map g).sum =
        ((cs.filter fun c => decide (c.fixed.length ≤ k)).map g).sum +
        ((cs.filter fun c => decide (k < c.fixed.length)).map g).sum := fun cs g => by
    induction cs with
    | nil => simp
    | cons c cs ih =>
        by_cases hc : c.fixed.length ≤ k
        · have hnot : ¬ k < c.fixed.length := by omega
          simp only [List.filter_cons, decide_eq_true hc, ↓reduceIte, decide_eq_false hnot,
            Bool.false_eq_true, List.map_cons, List.sum_cons, ih]; ring
        · have hlt : k < c.fixed.length := by omega
          simp only [List.filter_cons, decide_eq_false hc, Bool.false_eq_true, ↓reduceIte,
            decide_eq_true hlt, List.map_cons, List.sum_cons, ih]; ring
  have hS_each : ∀ c ∈ S, (1 - ε) * expect U (termInd (subcubeToTerm c)) ≤
      expect X (termInd (subcubeToTerm c)) := fun c hc => by
    have hc_le : c.fixed.length ≤ k := decide_eq_true_eq.mp (List.mem_filter.mp hc).2
    have hdep : DependsOnlyOn (subcubeToTerm c).vars (termInd (subcubeToTerm c)) := fun x y hxy => by
      have hev : (subcubeToTerm c).evalTerm x = (subcubeToTerm c).evalTerm y := by
        dsimp only [ROClause.evalTerm]
        refine list_all_congr _ _ _ fun l hl => ?_
        have hlv : l.var ∈ (subcubeToTerm c).vars := by
          unfold ROClause.vars; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)
        simp [Literal.eval, hxy l.var hlv]
      simp [termInd, hev]
    have hf01 : ∀ x, termInd (subcubeToTerm c) x = 0 ∨ termInd (subcubeToTerm c) x = 1 := fun x => by
      dsimp only [termInd]; split_ifs <;> simp
    have hcard : (subcubeToTerm c).vars.card ≤ k := by
      rw [ROClause.card_vars, subcubeToTerm_width]; exact hc_le
    exact hX _ hcard _ hdep hf01
  have hB_le : (B.map fun c => boolIndQ c.val * expect U (termInd (subcubeToTerm c))).sum ≤
      (B.map fun c => expect U (termInd (subcubeToTerm c))).sum := by
    clear hsplit_sum hS_each hdecomp hpart_pt
    induction B with
    | nil => simp
    | cons c cs ih =>
        simp only [List.map_cons, List.sum_cons]
        have hnn : 0 ≤ expect U (termInd (subcubeToTerm c)) :=
          expect_nonneg_rat U fun z => by dsimp only [termInd]; split_ifs <;> norm_num
        have h1 : boolIndQ c.val ≤ 1 := by cases c.val <;> norm_num [boolIndQ]
        exact add_le_add (mul_le_of_le_one_left hnn h1) ih
  have hS_le_one : (S.map fun c => boolIndQ c.val * expect U (termInd (subcubeToTerm c))).sum ≤ 1 := by
    have hsub1 : (S.map fun c => boolIndQ c.val * expect U (termInd (subcubeToTerm c))).sum ≤
        (S.map fun c => expect U (termInd (subcubeToTerm c))).sum := by
      clear hsplit_sum hS_each hdecomp hpart_pt hB_le
      induction S with
      | nil => simp
      | cons c cs ih =>
          simp only [List.map_cons, List.sum_cons]
          have hnn : 0 ≤ expect U (termInd (subcubeToTerm c)) :=
            expect_nonneg_rat U fun z => by dsimp only [termInd]; split_ifs <;> norm_num
          have h1 : boolIndQ c.val ≤ 1 := by cases c.val <;> norm_num [boolIndQ]
          exact add_le_add (mul_le_of_le_one_left hnn h1) ih
    have hsplit_u := hsplit_sum P.cubes (fun c => expect U (termInd (subcubeToTerm c)))
    have htot1 : (P.cubes.map fun c => expect U (termInd (subcubeToTerm c))).sum = 1 := by
      have h1 : (P.cubes.map fun c => (1 : ℚ) * expect U (termInd (subcubeToTerm c))).sum =
          expect U (fun z => (P.cubes.map fun c => (1 : ℚ) * termInd (subcubeToTerm c) z).sum) :=
        (hexp_sum U P.cubes (fun _ => 1)).symm
      simp only [one_mul] at h1
      rw [h1]
      have hconst1 : (fun z => (P.cubes.map fun c => termInd (subcubeToTerm c) z).sum) = fun _ => 1 :=
        funext hpart_pt
      rw [hconst1, expect_const_rat]
    have hB_nn : 0 ≤ (B.map fun c => expect U (termInd (subcubeToTerm c))).sum := by
      clear hsplit_sum hS_each hdecomp hpart_pt hB_le hsub1 hsplit_u htot1
      induction B with
      | nil => simp
      | cons c cs ih =>
          simp only [List.map_cons, List.sum_cons]
          exact add_nonneg (expect_nonneg_rat U fun _ => by dsimp only [termInd]; split_ifs <;> norm_num) ih
    linarith
  have hS_lower : (1 - ε) * (S.map fun c => boolIndQ c.val * expect U (termInd (subcubeToTerm c))).sum ≤
      (S.map fun c => boolIndQ c.val * expect X (termInd (subcubeToTerm c))).sum := by
    have hgen : ∀ cs : List (Subcube n Bool),
        (∀ c ∈ cs, (1 - ε) * expect U (termInd (subcubeToTerm c)) ≤ expect X (termInd (subcubeToTerm c))) →
        (1 - ε) * (cs.map fun c => boolIndQ c.val * expect U (termInd (subcubeToTerm c))).sum ≤
          (cs.map fun c => boolIndQ c.val * expect X (termInd (subcubeToTerm c))).sum := by
      intro cs hcs
      induction cs with
      | nil => simp
      | cons c cs ih =>
          simp only [List.map_cons, List.sum_cons, mul_add]
          refine add_le_add ?_ (ih fun d hd => hcs d (List.mem_cons_of_mem c hd))
          have hnn : 0 ≤ boolIndQ c.val := by cases c.val <;> norm_num [boolIndQ]
          rw [← mul_assoc, mul_comm (1 - ε) (boolIndQ c.val), mul_assoc]
          exact mul_le_mul_of_nonneg_left (hcs c List.mem_cons_self) hnn
    exact hgen S hS_each
  have hB_X_nn : 0 ≤ (B.map fun c => boolIndQ c.val * expect X (termInd (subcubeToTerm c))).sum := by
    clear hsplit_sum hS_each hdecomp hpart_pt hB_le hS_le_one hS_lower
    induction B with
    | nil => simp
    | cons c cs ih =>
        simp only [List.map_cons, List.sum_cons]
        have h1 : 0 ≤ boolIndQ c.val := by cases c.val <;> norm_num [boolIndQ]
        have h2 : 0 ≤ expect X (termInd (subcubeToTerm c)) :=
          expect_nonneg_rat X fun _ => by dsimp only [termInd]; split_ifs <;> norm_num
        exact add_nonneg (mul_nonneg h1 h2) ih
  have hEX_eq : expect X (fun z => boolIndQ (f z)) =
      (P.cubes.map fun c => boolIndQ c.val * expect X (termInd (subcubeToTerm c))).sum := by
    rw [← hexp_sum X P.cubes (fun c => boolIndQ c.val)]
    congr 1; funext z; exact hdecomp P.cubes z (P.unique z) fun c hc => P.monochromatic c hc z
  have hEU_eq : expect U (fun z => boolIndQ (f z)) =
      (P.cubes.map fun c => boolIndQ c.val * expect U (termInd (subcubeToTerm c))).sum := by
    rw [← hexp_sum U P.cubes (fun c => boolIndQ c.val)]
    congr 1; funext z; exact hdecomp P.cubes z (P.unique z) fun c hc => P.monochromatic c hc z
  rw [hEX_eq, hEU_eq, hsplit_sum P.cubes _, hsplit_sum P.cubes _]
  nlinarith

/-- **`Lemma 5.2` (Hoza–Lv Subcube-Partition Fooling):**
If `X` is `k`-wise `ε`-probably uniform (`ε ∈ [0, 1]`), then for every `f` computed by a
`SubcubePartition f`:
1. If `subcubePartitionWidth P ≤ k`, `|𝔼_X[f] - 𝔼_U[f]| ≤ ε`.
2. In general, `|𝔼_X[f] - 𝔼_U[f]| ≤ ε + P.size · 2^{-(k + 1)}`. -/
theorem lemma5_2_fool_subcubePartition {n k : Nat}
    {X : NisanZuckermanExtractorCore.Dist (Fin n → Bool)} {ε : ℚ}
    (hX : IsKWiseProbablyUniform X k ε) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {f : Assignment n → Bool} (P : SubcubePartition f) :
    (subcubePartitionWidth P ≤ k →
      |expect X (fun z => boolIndQ (f z)) -
        expect (unifDist (Fin n → Bool)) (fun z => boolIndQ (f z))| ≤ ε) ∧
    |expect X (fun z => boolIndQ (f z)) -
      expect (unifDist (Fin n → Bool)) (fun z => boolIndQ (f z))| ≤
      ε + (P.size : ℚ) / (2 : ℚ) ^ (k + 1) := by
  let U := unifDist (Fin n → Bool)
  let B := P.cubes.filter fun c => decide (k < c.fixed.length)
  have hlo := subcubePartition_lower_bound hX hε0 hε1 P
  have hlo_flip := subcubePartition_lower_bound hX hε0 hε1 (flipSubcubePartition P)
  have hB_flip :
      ((flipSubcubePartition P).cubes.filter fun c => decide (k < c.fixed.length)).map
        (fun c => expect U (termInd (subcubeToTerm c))) =
      B.map (fun c => expect U (termInd (subcubeToTerm c))) := by
    dsimp only [flipSubcubePartition, B]
    clear hlo hlo_flip
    induction P.cubes with
    | nil => rfl
    | cons c cs ih =>
        have hfl : (flipSubcube c).fixed = c.fixed := rfl
        have hterm : termInd (subcubeToTerm (flipSubcube c)) = termInd (subcubeToTerm c) := rfl
        by_cases hkc : k < c.fixed.length
        · simp only [List.map_cons, List.filter_cons, hfl, decide_eq_true hkc, ↓reduceIte, hterm, ih]
        · simp only [List.map_cons, List.filter_cons, hfl, decide_eq_false hkc, Bool.false_eq_true, ↓reduceIte, ih]
  dsimp only [U] at hB_flip
  dsimp only at hlo hlo_flip
  rw [hB_flip] at hlo_flip
  have hcomp_X : expect X (fun z => boolIndQ (!f z)) = 1 - expect X (fun z => boolIndQ (f z)) := by
    have heq : (fun z => boolIndQ (!f z)) = fun z => 1 - boolIndQ (f z) := funext fun z => by
      cases f z <;> norm_num [boolIndQ]
    rw [heq, expect_sub_rat, expect_const_rat]
  have hcomp_U : expect U (fun z => boolIndQ (!f z)) = 1 - expect U (fun z => boolIndQ (f z)) := by
    have heq : (fun z => boolIndQ (!f z)) = fun z => 1 - boolIndQ (f z) := funext fun z => by
      cases f z <;> norm_num [boolIndQ]
    rw [heq, expect_sub_rat, expect_const_rat]
  rw [hcomp_X, hcomp_U] at hlo_flip
  have habs : |expect X (fun z => boolIndQ (f z)) - expect U (fun z => boolIndQ (f z))| ≤
      ε + (B.map fun c => expect U (termInd (subcubeToTerm c))).sum :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨fun hwid => ?_, ?_⟩
  · have hB0 : B = [] := by
      dsimp only [B]
      rw [List.filter_eq_nil_iff]
      intro c hc; simp [Nat.not_lt_of_ge (le_trans (le_subcubePartitionWidth P hc) hwid)]
    simpa [hB0] using habs
  · have hB_bound : (B.map fun c => expect U (termInd (subcubeToTerm c))).sum ≤
        (P.size : ℚ) / (2 : ℚ) ^ (k + 1) := by
      have hper : ∀ c ∈ B, expect U (termInd (subcubeToTerm c)) ≤ (1 : ℚ) / (2 : ℚ) ^ (k + 1) := by
        intro c hc
        have hk1 : k + 1 ≤ c.fixed.length := decide_eq_true_eq.mp (List.mem_filter.mp hc).2
        rw [expect_unif_termInd, subcubeToTerm_width]
        exact one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk1)
      have hlen : B.length ≤ P.size := by
        dsimp only [B, SubcubePartition.size]; exact List.length_filter_le _ _
      have hsum_aux : ∀ L : List (Subcube n Bool),
          (∀ c ∈ L, expect U (termInd (subcubeToTerm c)) ≤ (1 : ℚ) / (2 : ℚ) ^ (k + 1)) →
          (L.map fun c => expect U (termInd (subcubeToTerm c))).sum ≤
            (L.length : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ (k + 1)) := by
        intro L hL; induction L with
        | nil => simp
        | cons c cs ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul,
              one_mul]
            linarith [hL c (by simp), ih fun d hd => hL d (by simp [hd])]
      have hsum := hsum_aux B hper
      calc (B.map fun c => expect U (termInd (subcubeToTerm c))).sum
          ≤ (B.length : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ (k + 1)) := hsum
        _ ≤ (P.size : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ (k + 1)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (by positivity)
        _ = (P.size : ℚ) / (2 : ℚ) ^ (k + 1) := by ring
    exact le_trans habs (add_le_add le_rfl hB_bound)

/-- **`Lemma 5.2` (Decision-Tree Corollary):**
Every `k`-wise `ε`-probably uniform distribution fools depth-`k` decision trees with error `ε`,
and fools size-`m` decision trees (`dtLeaves T ≤ m`) with error `ε + m · 2^{-(k + 1)}`. -/
theorem lemma5_2_fool_decisionTree {n k : Nat}
    {X : NisanZuckermanExtractorCore.Dist (Fin n → Bool)} {ε : ℚ}
    (hX : IsKWiseProbablyUniform X k ε) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (T : QueryDT n Bool) :
    (dtDepth T ≤ k →
      |expect X (fun z => boolIndQ (T.eval z)) -
        expect (unifDist (Fin n → Bool)) (fun z => boolIndQ (T.eval z))| ≤ ε) ∧
    |expect X (fun z => boolIndQ (T.eval z)) -
      expect (unifDist (Fin n → Bool)) (fun z => boolIndQ (T.eval z))| ≤
      ε + (dtLeaves T : ℚ) / (2 : ℚ) ^ (k + 1) := by
  have h := lemma5_2_fool_subcubePartition hX hε0 hε1 (queryDTToSubcubePartition T)
  refine ⟨fun hdep => h.1 (le_trans (queryDTToSubcubePartition_width_le T) hdep), ?_⟩
  refine le_trans h.2 (add_le_add le_rfl ?_)
  exact div_le_div_of_nonneg_right (by exact_mod_cast queryDTToSubcubePartition_size_le T) (by positivity)

/-- Target parameter `k = ⌈log₂ m⌉ + ⌈log₂⌈2 / ε⌉⌉` used in `Theorems 1.5` and `5.3`. -/
def hl25TreeTargetK (m : Nat) (ε : ℚ) : Nat :=
  Nat.clog 2 m + Nat.clog 2 (Nat.ceil (2 / ε))

/-- Seed length for fooling size-`m` subcube partitions and decision trees (`Theorems 1.5`, `5.3`),
falling back to `n` (the identity PRG) when `n < hl25TreeTargetK m ε`. -/
def hl25TreeSeedLen (n m : Nat) (ε : ℚ) : Nat :=
  let k := hl25TreeTargetK m ε
  if k ≤ n then hl25SeedLen n k (ε / 2) else n

/-- Explicit PRG fooling size-`m` subcube partitions and decision trees (`Theorems 1.5`, `5.3`). -/
noncomputable def hl25TreePRG (n m : Nat) (ε : ℚ)
    (seed : Fin (hl25TreeSeedLen n m ε) → Bool) : Fin n → Bool :=
  let k := hl25TreeTargetK m ε
  if hk : k ≤ n then
    hl25ExplicitPRG n k (ε / 2) fun idx =>
      seed ⟨idx.1, by
        have hk' : hl25TreeTargetK m ε ≤ n := hk
        dsimp only [hl25TreeSeedLen, k]; simp only [hk', ↓reduceIte]; exact idx.isLt⟩
  else
    fun i => seed ⟨i.1, by
      have hnk' : ¬ hl25TreeTargetK m ε ≤ n := hk
      dsimp only [hl25TreeSeedLen, k]; simp only [hnk', ↓reduceIte]; exact i.isLt⟩

/-- **`Theorem 5.3` (Fooling Near-Maximal Subcube Partitions):**
For every `n, m : Nat` and `ε ∈ (0, 1]`, `hl25TreePRG n m ε` fools every `n`-variate subcube
partition `P` of size at most `m` with error at most `ε`, with seed length
`s ≤ (1 + α) ⌈log₂ m⌉ + O_α(log(1/ε) + log log n)`. -/
theorem theorem5_3_fool_subcubePartition {n m : Nat} {ε : ℚ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (∀ {f : Assignment n → Bool} (P : SubcubePartition f), P.size ≤ m →
      |expect (mapDist (hl25TreePRG n m ε) (unifDist (Fin (hl25TreeSeedLen n m ε) → Bool)))
          (fun z => boolIndQ (f z)) -
        expect (unifDist (Fin n → Bool)) (fun z => boolIndQ (f z))| ≤ ε) ∧
    (∀ α : ℚ, 0 < α → ∃ C : ℚ, 0 < C ∧
      (hl25TreeSeedLen n m ε : ℚ) ≤ (1 + α) * (Nat.clog 2 m : ℚ) +
        C * ((Nat.clog 2 (Nat.ceil (1 / ε)) : ℚ) + (Nat.clog 2 (nnFieldDeg n) : ℚ) + 1)) := by
  let k := hl25TreeTargetK m ε
  refine ⟨fun {f} P hPm => ?_, fun α hα => ?_⟩
  · by_cases hk : k ≤ n
    · have hmap : mapDist (hl25TreePRG n m ε) (unifDist (Fin (hl25TreeSeedLen n m ε) → Bool)) =
          mapDist (hl25ExplicitPRG n k (ε / 2)) (unifDist (Fin (hl25SeedLen n k (ε / 2)) → Bool)) := by
        have hs : hl25TreeSeedLen n m ε = hl25SeedLen n k (ε / 2) := by
          have hk' : hl25TreeTargetK m ε ≤ n := hk
          dsimp only [hl25TreeSeedLen]; simp only [hk', ↓reduceIte]; rfl
        let e := equivBits hs
        have hcomp : mapDist (hl25TreePRG n m ε) (unifDist (Fin (hl25TreeSeedLen n m ε) → Bool)) =
            mapDist (hl25ExplicitPRG n k (ε / 2))
              (mapDist e (unifDist (Fin (hl25TreeSeedLen n m ε) → Bool))) := by
          have hk' : hl25TreeTargetK m ε ≤ n := hk
          rw [mapDist_comp]; congr 1; funext s; dsimp only [hl25TreePRG]; simp only [hk', ↓reduceDIte]; rfl
        rw [hcomp, mapDist_unif_of_bijective e e.bijective]
      rw [hmap]
      have hprg := hl25ExplicitPRG_isKWiseProbablyUniform hk (by linarith : 0 < ε / 2)
        (by linarith : ε / 2 ≤ 1)
      have hfool := (lemma5_2_fool_subcubePartition hprg (by linarith) (by linarith) P).2
      have herr : (P.size : ℚ) / (2 : ℚ) ^ (k + 1) ≤ ε / 2 := by
        have hm_pow : (P.size : ℚ) ≤ (2 : ℚ) ^ Nat.clog 2 m := by
          exact_mod_cast le_trans hPm (Nat.le_pow_clog (by decide : 1 < 2) m)
        have h2e_pow : 2 / ε ≤ (2 : ℚ) ^ Nat.clog 2 (Nat.ceil (2 / ε)) :=
          le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) _)
        have hden : 2 * ((2 : ℚ) ^ Nat.clog 2 m * (2 / ε)) ≤ (2 : ℚ) ^ (k + 1) := by
          have hpow_k : (2 : ℚ) ^ (k + 1) =
              2 * ((2 : ℚ) ^ Nat.clog 2 m * (2 : ℚ) ^ Nat.clog 2 (Nat.ceil (2 / ε))) := by
            dsimp only [k, hl25TreeTargetK]; rw [pow_succ, pow_add]; ring
          rw [hpow_k]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2e_pow (by positivity)) (by norm_num)
        have hmul_eps : 4 * (2 : ℚ) ^ Nat.clog 2 m ≤ ε * (2 : ℚ) ^ (k + 1) := by
          calc 4 * (2 : ℚ) ^ Nat.clog 2 m
              = ε * (2 * ((2 : ℚ) ^ Nat.clog 2 m * (2 / ε))) := by field_simp [ne_of_gt hε0]; ring
            _ ≤ ε * (2 : ℚ) ^ (k + 1) := mul_le_mul_of_nonneg_left hden hε0.le
        have hdiv4 : (P.size : ℚ) / (2 : ℚ) ^ (k + 1) ≤ ε / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℚ) < 4)]
          linarith
        linarith
      linarith
    · have hs : hl25TreeSeedLen n m ε = n := by
        have hnk' : ¬ hl25TreeTargetK m ε ≤ n := hk
        dsimp only [hl25TreeSeedLen]; simp only [hnk', ↓reduceIte]
      let e := equivBits hs
      have hid : hl25TreePRG n m ε = fun s => e s := by
        have hnk' : ¬ hl25TreeTargetK m ε ≤ n := hk
        funext s idx; dsimp only [hl25TreePRG, e, equivBits]
        simp only [hnk', ↓reduceDIte]; rfl
      have hmap : mapDist (hl25TreePRG n m ε) (unifDist (Fin (hl25TreeSeedLen n m ε) → Bool)) =
          unifDist (Fin n → Bool) := by
        rw [hid]; exact mapDist_unif_of_bijective e e.bijective
      rw [hmap, sub_self, abs_zero]; exact le_of_lt hε0
  · have hc2e : Nat.clog 2 (Nat.ceil (2 / ε)) ≤ 1 + Nat.clog 2 (Nat.ceil (1 / ε)) := by
      have hceil : Nat.ceil (2 / ε) ≤ 2 * Nat.ceil (1 / ε) := by
        apply Nat.ceil_le.mpr
        rw [show 2 / ε = 2 * (1 / ε) by ring]; push_cast
        exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num)
      refine le_trans (Nat.clog_mono_right 2 hceil) ?_
      apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
      rw [pow_add, pow_one]; exact Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by decide : 1 < 2) _)
    by_cases hk : k ≤ n
    · obtain ⟨C₁, hC₁, hbd⟩ := (theorem1_3_explicit_kWiseProbablyUniform_prg hk
        (by linarith : 0 < ε / 2) (by linarith : ε / 2 ≤ 1)).2.2 α hα
      have hs : hl25TreeSeedLen n m ε = hl25SeedLen n k (ε / 2) := by
        have hk' : hl25TreeTargetK m ε ≤ n := hk
        dsimp only [hl25TreeSeedLen]; simp only [hk', ↓reduceIte]; rfl
      have hc2e_12 : Nat.clog 2 (Nat.ceil (1 / (ε / 2))) = Nat.clog 2 (Nat.ceil (2 / ε)) := by congr 2; ring
      refine ⟨C₁ * 2 + (1 + α) + 2, by positivity, ?_⟩
      rw [hs]
      have hk_q : (k : ℚ) ≤ (Nat.clog 2 m : ℚ) + 1 + (Nat.clog 2 (Nat.ceil (1 / ε)) : ℚ) := by
        dsimp only [k, hl25TreeTargetK]; exact_mod_cast (by omega :
          Nat.clog 2 m + Nat.clog 2 (Nat.ceil (2 / ε)) ≤ Nat.clog 2 m + 1 + Nat.clog 2 (Nat.ceil (1 / ε)))
      have hc_le_2 : (Nat.clog 2 (Nat.ceil (1 / (ε / 2))) : ℚ) + (Nat.clog 2 (nnFieldDeg n) : ℚ) + 1 ≤
          2 * ((Nat.clog 2 (Nat.ceil (1 / ε)) : ℚ) + (Nat.clog 2 (nnFieldDeg n) : ℚ) + 1) := by
        rw [hc2e_12]
        have hc2e_q : (Nat.clog 2 (Nat.ceil (2 / ε)) : ℚ) ≤ 1 + (Nat.clog 2 (Nat.ceil (1 / ε)) : ℚ) := by
          exact_mod_cast hc2e
        have hnn1 : (0 : ℚ) ≤ (Nat.clog 2 (Nat.ceil (1 / ε)) : ℚ) := Nat.cast_nonneg _
        have hnn2 : (0 : ℚ) ≤ (Nat.clog 2 (nnFieldDeg n) : ℚ) := Nat.cast_nonneg _
        linarith
      have hC1_e : C₁ * ((Nat.clog 2 (Nat.ceil (1 / (ε / 2))) : ℚ) + (Nat.clog 2 (nnFieldDeg n) : ℚ) + 1) ≤
          (2 * C₁) * ((Nat.clog 2 (Nat.ceil (1 / ε)) : ℚ) + (Nat.clog 2 (nnFieldDeg n) : ℚ) + 1) := by
        calc C₁ * _ ≤ C₁ * (2 * ((Nat.clog 2 (Nat.ceil (1 / ε)) : ℚ) + (Nat.clog 2 (nnFieldDeg n) : ℚ) + 1)) :=
              mul_le_mul_of_nonneg_left hc_le_2 (le_of_lt hC₁)
          _ = _ := by ring
      have ha_k : (1 + α) * (k : ℚ) ≤ (1 + α) * (Nat.clog 2 m : ℚ) +
          (1 + α) * ((Nat.clog 2 (Nat.ceil (1 / ε)) : ℚ) + 1) := by
        calc (1 + α) * (k : ℚ) ≤ (1 + α) * ((Nat.clog 2 m : ℚ) + (Nat.clog 2 (Nat.ceil (1 / ε)) : ℚ) + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          _ = _ := by ring
      have hnn_d : 0 ≤ (Nat.clog 2 (nnFieldDeg n) : ℚ) := Nat.cast_nonneg _
      have hnn_e : 0 ≤ (Nat.clog 2 (Nat.ceil (1 / ε)) : ℚ) := Nat.cast_nonneg _
      nlinarith
    · have hs : hl25TreeSeedLen n m ε = n := by
        have hnk' : ¬ hl25TreeTargetK m ε ≤ n := hk
        dsimp only [hl25TreeSeedLen]; simp only [hnk', ↓reduceIte]
      refine ⟨1 + α, by linarith, ?_⟩
      rw [hs]
      have hnk : (n : ℚ) ≤ (k : ℚ) := by exact_mod_cast le_of_not_ge hk
      have hk_le : (k : ℚ) ≤ (Nat.clog 2 m : ℚ) + (Nat.clog 2 (Nat.ceil (1 / ε)) : ℚ) + 1 := by
        dsimp only [k, hl25TreeTargetK]; exact_mod_cast (by omega :
          Nat.clog 2 m + Nat.clog 2 (Nat.ceil (2 / ε)) ≤ Nat.clog 2 m + Nat.clog 2 (Nat.ceil (1 / ε)) + 1)
      have hnn_m : 0 ≤ (Nat.clog 2 m : ℚ) := Nat.cast_nonneg _
      have hnn_d : 0 ≤ (Nat.clog 2 (nnFieldDeg n) : ℚ) := Nat.cast_nonneg _
      have hnn_e : 0 ≤ (Nat.clog 2 (Nat.ceil (1 / ε)) : ℚ) := Nat.cast_nonneg _
      nlinarith

/-- **`Theorem 1.5` (Fooling Near-Maximal Decision Trees):**
For every `n, m : Nat` and `ε ∈ (0, 1]`, `hl25TreePRG n m ε` fools every `n`-variate decision
tree `T : QueryDT n Bool` of size `dtLeaves T ≤ m` with error at most `ε`, with seed length
`s ≤ (1 + α) · ⌈log₂ m⌉ + O_α(log(1/ε) + log log n)`. -/
theorem theorem1_5_fool_decisionTree {n m : Nat} {ε : ℚ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (∀ (T : QueryDT n Bool), dtLeaves T ≤ m →
      |expect (mapDist (hl25TreePRG n m ε) (unifDist (Fin (hl25TreeSeedLen n m ε) → Bool)))
          (fun z => boolIndQ (T.eval z)) -
        expect (unifDist (Fin n → Bool)) (fun z => boolIndQ (T.eval z))| ≤ ε) ∧
    (∀ α : ℚ, 0 < α → ∃ C : ℚ, 0 < C ∧
      (hl25TreeSeedLen n m ε : ℚ) ≤ (1 + α) * (Nat.clog 2 m : ℚ) +
        C * ((Nat.clog 2 (Nat.ceil (1 / ε)) : ℚ) + (Nat.clog 2 (nnFieldDeg n) : ℚ) + 1)) := by
  have h53 := theorem5_3_fool_subcubePartition (n := n) (m := m) hε0 hε1
  refine ⟨fun T hTm => h53.1 (queryDTToSubcubePartition T)
    (le_trans (queryDTToSubcubePartition_size_le T) hTm), h53.2⟩

end SubcubePartitionsAndDecisionTrees

/-! ## Section 4: Small-Bias Lower Bounds & Classical Barriers (`Thm 1.7`, `Cor 6.6`) -/

section SmallBiasLimitationsAndBarriers

/-- **`Definition 6.4` / `Rev #1 Definition 7.4` (Collision Probability):**
`collisionProb X = ∑ x, X.p x ^ 2`. -/
def collisionProb {α : Type} [Fintype α] (X : NisanZuckermanExtractorCore.Dist α) : ℚ :=
  ∑ x : α, X.p x ^ 2

/-- **`Theorem 6.5` / `Rev #1 Theorem 7.5` (Collision Probability of `k`-Wise `γ`-Biased Distributions):**
For any `n : Nat`, `α ∈ (0, 1/2]`, `k = ⌊(1/2 + α) · n⌋`, `γ ≥ 0`, and `k`-wise `γ`-biased `X`,
`CP(X) ≤ (1 + 1 / (2 · α)) · (2^{-n} + γ^2)`. -/
theorem theorem6_5_collisionProb_le {n : Nat} {α γ : ℚ} (hα0 : 0 < α) (_hα1 : α ≤ 1 / 2)
    (_hγ0 : 0 ≤ γ) {X : NisanZuckermanExtractorCore.Dist (Fin n → Bool)}
    (hX : IsKWiseEpsBiased X (Nat.floor ((1 / 2 + α) * (n : ℚ))) γ) :
    collisionProb X ≤ (1 + 1 / (2 * α)) * ((1 : ℚ) / (2 : ℚ) ^ n + γ ^ 2) := by
  let k := Nat.floor ((1 / 2 + α) * (n : ℚ))
  have h2n_pos : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
  have hcp_pars : collisionProb X = (2 : ℚ) ^ n * ∑ S : Finset (Fin n), fourierCoeff X.p S ^ 2 := by
    rw [← parseval_eq X.p]; unfold expect unifDist collisionProb
    simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum]
    field_simp [ne_of_gt h2n_pos]
  have hf_empty : fourierCoeff X.p ∅ = 1 / (2 : ℚ) ^ n := by
    rw [fourierCoeff_empty]; unfold expect unifDist
    simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum, X.sum_one]; ring
  have hf_le : ∀ S : Finset (Fin n), S ≠ ∅ → S.card ≤ k → |fourierCoeff X.p S| ≤ γ / (2 : ℚ) ^ n := by
    intro S hSne hSk
    have hEq : fourierCoeff X.p S = expect X (chi S) / (2 : ℚ) ^ n := by
      unfold fourierCoeff expect unifDist
      simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum, inv_mul_eq_div, ← Finset.sum_div]
    rw [hEq, abs_div, abs_of_nonneg h2n_pos.le]
    exact div_le_div_of_nonneg_right (hX S hSne hSk) h2n_pos.le
  let Lo : Finset (Finset (Fin n)) := Finset.univ.filter fun S => S.card ≤ k
  let Hi : Finset (Finset (Fin n)) := Finset.univ.filter fun S => k < S.card
  have hLo_bound : (2 : ℚ) ^ n * ∑ S ∈ Lo, fourierCoeff X.p S ^ 2 ≤
      1 / (2 : ℚ) ^ n + γ ^ 2 := by
    have h0mem : (∅ : Finset (Fin n)) ∈ Lo := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le k⟩
    rw [← Finset.add_sum_erase _ _ h0mem, hf_empty]
    have hrest : ∑ S ∈ Lo.erase ∅, fourierCoeff X.p S ^ 2 ≤ (2 : ℚ) ^ n * (γ / (2 : ℚ) ^ n) ^ 2 := by
      have hterm : ∀ S ∈ Lo.erase ∅, fourierCoeff X.p S ^ 2 ≤ (γ / (2 : ℚ) ^ n) ^ 2 := fun S hS => by
        have hSne := (Finset.mem_erase.mp hS).1
        have hSk := (Finset.mem_filter.mp (Finset.mem_erase.mp hS).2).2
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf_le S hSne hSk) 2
      have hc : ((Lo.erase ∅).card : ℚ) ≤ (2 : ℚ) ^ n := by
        have hnat : (Lo.erase ∅).card ≤ Fintype.card (Finset (Fin n)) :=
          le_trans Finset.card_erase_le (Finset.card_le_univ _)
        simpa [Fintype.card_finset, Fintype.card_fin] using
          (by exact_mod_cast hnat : ((Lo.erase ∅).card : ℚ) ≤ (Fintype.card (Finset (Fin n)) : ℚ))
      calc ∑ S ∈ Lo.erase ∅, fourierCoeff X.p S ^ 2
          ≤ ∑ _S ∈ Lo.erase ∅, (γ / (2 : ℚ) ^ n) ^ 2 := Finset.sum_le_sum hterm
        _ = ((Lo.erase ∅).card : ℚ) * (γ / (2 : ℚ) ^ n) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℚ) ^ n * (γ / (2 : ℚ) ^ n) ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    calc (2 : ℚ) ^ n * ((1 / (2 : ℚ) ^ n) ^ 2 + ∑ S ∈ Lo.erase ∅, fourierCoeff X.p S ^ 2)
        ≤ (2 : ℚ) ^ n * ((1 / (2 : ℚ) ^ n) ^ 2 + (2 : ℚ) ^ n * (γ / (2 : ℚ) ^ n) ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hrest) h2n_pos.le
      _ = 1 / (2 : ℚ) ^ n + γ ^ 2 := by field_simp [ne_of_gt h2n_pos]
  have hflip_sum : (0 : ℚ) ≤ (2 : ℚ) ^ n * ∑ S : Finset (Fin n),
      fourierCoeff X.p S ^ 2 * ((n : ℚ) - 2 * (S.card : ℚ)) := by
    have hnn : (0 : ℚ) ≤ ∑ i : Fin n, ∑ x : Fin n → Bool, X.p x * X.p (Function.update x i (!x i)) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (X.nonneg _) (X.nonneg _)
    have hid : ∑ i : Fin n, ∑ x : Fin n → Bool, X.p x * X.p (Function.update x i (!x i)) =
        (2 : ℚ) ^ n * ∑ S : Finset (Fin n), fourierCoeff X.p S ^ 2 * ((n : ℚ) - 2 * (S.card : ℚ)) := by
      have hsingle : ∀ i : Fin n, ∑ x : Fin n → Bool, X.p x * X.p (Function.update x i (!x i)) =
          (2 : ℚ) ^ n * ∑ S : Finset (Fin n),
            fourierCoeff X.p S ^ 2 * (if i ∈ S then (-1 : ℚ) else 1) := fun i => by
        have hx_inv : ∀ x : Fin n → Bool, X.p (Function.update x i (!x i)) =
            ∑ T : Finset (Fin n), fourierCoeff X.p T * (if i ∈ T then (-1 : ℚ) else 1) * chi T x := fun x => by
          rw [fourier_inversion X.p (Function.update x i (!x i))]
          refine Finset.sum_congr rfl fun T _ => ?_
          by_cases hiT : i ∈ T
          · rw [chi_update_not hiT x]; simp [hiT]
          · have hchi_eq : chi T (Function.update x i (!x i)) = chi T x := by
              unfold chi; refine Finset.prod_congr rfl fun j hj => by
                rw [Function.update_of_ne (fun h : j = i => hiT (h ▸ hj))]
            rw [hchi_eq]; simp [hiT]
        calc ∑ x : Fin n → Bool, X.p x * X.p (Function.update x i (!x i))
            = ∑ x : Fin n → Bool, (∑ S : Finset (Fin n), fourierCoeff X.p S * chi S x) *
                (∑ T : Finset (Fin n), fourierCoeff X.p T * (if i ∈ T then (-1 : ℚ) else 1) * chi T x) := by
              refine Finset.sum_congr rfl fun x _ => by rw [← fourier_inversion X.p x, hx_inv x]
          _ = ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
                (fourierCoeff X.p S * fourierCoeff X.p T * (if i ∈ T then (-1 : ℚ) else 1)) *
                  ∑ x : Fin n → Bool, chi S x * chi T x := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun S _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun T _ => ?_
              refine Finset.sum_congr rfl fun x _ => by ring
          _ = ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
                if S = T then (2 : ℚ) ^ n * (fourierCoeff X.p S ^ 2 * (if i ∈ S then (-1 : ℚ) else 1)) else 0 := by
              refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
              have ho := expect_unif_chi_mul S T
              unfold expect unifDist at ho
              simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
                Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum] at ho
              have hsum_chi : ∑ x : Fin n → Bool, chi S x * chi T x =
                  if S = T then (2 : ℚ) ^ n else 0 := by
                by_cases hST : S = T
                · simp only [hST, ↓reduceIte] at ho ⊢
                  exact ((inv_mul_eq_one₀ (ne_of_gt h2n_pos)).mp ho).symm
                · simp only [hST, ↓reduceIte] at ho ⊢
                  exact (mul_eq_zero.mp ho).resolve_left (inv_ne_zero (ne_of_gt h2n_pos))
              rw [hsum_chi]
              by_cases hST : S = T
              · subst hST; simp only [↓reduceIte]; ring
              · simp only [hST, ↓reduceIte, mul_zero]
          _ = (2 : ℚ) ^ n * ∑ S : Finset (Fin n),
                fourierCoeff X.p S ^ 2 * (if i ∈ S then (-1 : ℚ) else 1) := by
              simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
      simp_rw [hsingle, ← Finset.mul_sum]; rw [Finset.sum_comm]
      congr 1; refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.mul_sum]; congr 1
      have hsum_i : ∑ i : Fin n, (if i ∈ S then (-1 : ℚ) else 1) = (n : ℚ) - 2 * (S.card : ℚ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ S)]
        have h1 : (∑ _i ∈ Finset.univ.filter (fun i => i ∈ S), (-1 : ℚ)) = -(S.card : ℚ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
        have h2 : (∑ _i ∈ Finset.univ.filter (fun i => ¬ i ∈ S), (1 : ℚ)) =
            ((n - S.card : Nat) : ℚ) := by
          simp [Finset.sum_const, nsmul_eq_mul, Finset.filter_not, Finset.card_sdiff]
        have h1' : (∑ i ∈ Finset.univ.filter (fun i => i ∈ S), if i ∈ S then (-1 : ℚ) else 1) = -(S.card : ℚ) := by
          rw [← h1]; refine Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
        have h2' : (∑ i ∈ Finset.univ.filter (fun i => ¬ i ∈ S), if i ∈ S then (-1 : ℚ) else 1) =
            ((n - S.card : Nat) : ℚ) := by
          rw [← h2]; refine Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
        have hSn : S.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ S
        rw [h1', h2', Nat.cast_sub hSn]; ring
      exact hsum_i
    linarith
  have hHi_k : (2 * α * (n : ℚ)) < (2 * (k : ℚ) + 2 - (n : ℚ)) := by
    have hlt := Nat.lt_floor_add_one ((1 / 2 + α) * (n : ℚ))
    change (1 / 2 + α) * (n : ℚ) < (k : ℚ) + 1 at hlt
    linarith
  have h2k_pos : 0 < 2 * (k : ℚ) + 2 - (n : ℚ) := by
    have hnn : 0 ≤ 2 * α * (n : ℚ) := by positivity
    linarith
  have hsplit : ∑ S : Finset (Fin n), fourierCoeff X.p S ^ 2 * ((n : ℚ) - 2 * (S.card : ℚ)) ≤
      (n : ℚ) * ∑ S ∈ Lo, fourierCoeff X.p S ^ 2 -
        (2 * (k : ℚ) + 2 - (n : ℚ)) * ∑ S ∈ Hi, fourierCoeff X.p S ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S => S.card ≤ k)]
    have hLo_le : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ k),
        fourierCoeff X.p S ^ 2 * ((n : ℚ) - 2 * (S.card : ℚ)) ≤
        (n : ℚ) * ∑ S ∈ Lo, fourierCoeff X.p S ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun S _ => ?_
      have hn2 : (n : ℚ) - 2 * (S.card : ℚ) ≤ (n : ℚ) := by linarith [show (0 : ℚ) ≤ 2 * (S.card : ℚ) by positivity]
      nlinarith [sq_nonneg (fourierCoeff X.p S)]
    have hHi_le : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬ S.card ≤ k),
        fourierCoeff X.p S ^ 2 * ((n : ℚ) - 2 * (S.card : ℚ)) ≤
        -(2 * (k : ℚ) + 2 - (n : ℚ)) * ∑ S ∈ Hi, fourierCoeff X.p S ^ 2 := by
      have hEqHi : Finset.univ.filter (fun S : Finset (Fin n) => ¬ S.card ≤ k) = Hi := by
        ext S; simp [Hi, Nat.not_le]
      rw [hEqHi, Finset.mul_sum]; refine Finset.sum_le_sum fun S hS => ?_
      have hk1 : (k : ℚ) + 1 ≤ (S.card : ℚ) := by exact_mod_cast (Finset.mem_filter.mp hS).2
      have hcoef : (n : ℚ) - 2 * (S.card : ℚ) ≤ -(2 * (k : ℚ) + 2 - (n : ℚ)) := by linarith
      nlinarith [sq_nonneg (fourierCoeff X.p S)]
    linarith
  have hHi_bound : (2 : ℚ) ^ n * ∑ S ∈ Hi, fourierCoeff X.p S ^ 2 ≤
      (1 / (2 * α)) * ((1 : ℚ) / (2 : ℚ) ^ n + γ ^ 2) := by
    have h1 : (2 * (k : ℚ) + 2 - (n : ℚ)) * ((2 : ℚ) ^ n * ∑ S ∈ Hi, fourierCoeff X.p S ^ 2) ≤
        (n : ℚ) * ((2 : ℚ) ^ n * ∑ S ∈ Lo, fourierCoeff X.p S ^ 2) := by nlinarith
    have h2 : (2 * (k : ℚ) + 2 - (n : ℚ)) * ((2 : ℚ) ^ n * ∑ S ∈ Hi, fourierCoeff X.p S ^ 2) ≤
        (n : ℚ) * (1 / (2 : ℚ) ^ n + γ ^ 2) := le_trans h1 (mul_le_mul_of_nonneg_left hLo_bound (Nat.cast_nonneg n))
    have hHi_nn : 0 ≤ (2 : ℚ) ^ n * ∑ S ∈ Hi, fourierCoeff X.p S ^ 2 :=
      mul_nonneg h2n_pos.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    by_cases hn0 : n = 0
    · subst hn0; have hHi_empty : Hi = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro S hS
        have hk0 : k = 0 := by dsimp only [k]; simp
        have hs := (Finset.mem_filter.mp hS).2
        have hc : S.card ≤ 0 := by simpa only [Fintype.card_fin] using Finset.card_le_univ S
        rw [hk0] at hs; omega
      simp [hHi_empty]; positivity
    · have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      have hdiv_le : (n : ℚ) / (2 * (k : ℚ) + 2 - (n : ℚ)) ≤ 1 / (2 * α) := by
        rw [div_le_div_iff₀ h2k_pos (by positivity)]; nlinarith
      calc (2 : ℚ) ^ n * ∑ S ∈ Hi, fourierCoeff X.p S ^ 2
          ≤ ((n : ℚ) / (2 * (k : ℚ) + 2 - (n : ℚ))) * (1 / (2 : ℚ) ^ n + γ ^ 2) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ h2k_pos]; linarith
        _ ≤ (1 / (2 * α)) * ((1 : ℚ) / (2 : ℚ) ^ n + γ ^ 2) :=
            mul_le_mul_of_nonneg_right hdiv_le (by positivity)
  have hsplit_all : ∑ S : Finset (Fin n), fourierCoeff X.p S ^ 2 =
      ∑ S ∈ Lo, fourierCoeff X.p S ^ 2 + ∑ S ∈ Hi, fourierCoeff X.p S ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S => S.card ≤ k)]
    congr 1; exact Finset.sum_congr (by ext S; simp [Hi, Nat.not_le]) fun _ _ => rfl
  rw [hcp_pars, hsplit_all, mul_add]; linarith

/-- **`Theorem 1.7` / `Rev #1 Theorem 1.10` (Seed-Length Lower Bound for `k`-Wise `γ`-Biased PRGs):**
For every `k`-wise `γ`-biased generator `G : (Fin s → Bool) → (Fin n → Bool)` with
`k = ⌊(1/2 + α) · n⌋`, `α ∈ (0, 1/2]`, and `γ ≥ 0`:
`1 / 2 ^ s ≤ (2 / α) · max (1 / 2 ^ n) (γ ^ 2)` (equivalently `s ≥ min {n, 2 log₂(1/γ)} - log₂(2/α)`). -/
theorem theorem1_7_smallBias_seed_lower_bound {n s : Nat} {α γ : ℚ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2)
    (hγ0 : 0 ≤ γ) (G : (Fin s → Bool) → (Fin n → Bool))
    (hG : IsKWiseEpsBiased (mapDist G (unifDist (Fin s → Bool)))
      (Nat.floor ((1 / 2 + α) * (n : ℚ))) γ) :
    (1 : ℚ) / (2 : ℚ) ^ s ≤ (2 / α) * max ((1 : ℚ) / (2 : ℚ) ^ n) (γ ^ 2) := by
  let X := mapDist G (unifDist (Fin s → Bool))
  have hcp_lb : (1 : ℚ) / (2 : ℚ) ^ s ≤ collisionProb X := by
    have hsum_sq : (1 : ℚ) / (2 : ℚ) ^ s ≤ ∑ x : Fin n → Bool, X.p x ^ 2 := by
      have hid : ∑ x : Fin n → Bool, X.p x ^ 2 =
          ((2 : ℚ) ^ s)⁻¹ ^ 2 * ∑ u : Fin s → Bool, ∑ v : Fin s → Bool,
            if G u = G v then (1 : ℚ) else 0 := by
        have hpx : ∀ x : Fin n → Bool, X.p x ^ 2 = ((2 : ℚ) ^ s)⁻¹ ^ 2 *
            ∑ u : Fin s → Bool, ∑ v : Fin s → Bool, if G u = x ∧ G v = x then (1 : ℚ) else 0 := fun x => by
          have hpx1 : X.p x = ((2 : ℚ) ^ s)⁻¹ * ∑ u : Fin s → Bool, if G u = x then (1 : ℚ) else 0 := by
            have hite : ∀ u : Fin s → Bool,
                (if G u = x then ((2 : ℚ) ^ s)⁻¹ else 0) = ((2 : ℚ) ^ s)⁻¹ * (if G u = x then 1 else 0) :=
              fun u => by split_ifs <;> ring
            dsimp only [X, mapDist, unifDist]
            simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
              Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
            simp_rw [hite]; rw [← Finset.mul_sum]
          rw [hpx1, mul_pow]; congr 1; rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
          split_ifs <;> simp_all
        simp_rw [hpx, ← Finset.mul_sum]; congr 1
        have hs2 : ∑ x : Fin n → Bool, ∑ u : Fin s → Bool, ∑ v : Fin s → Bool,
            (if G u = x ∧ G v = x then (1 : ℚ) else 0) =
            ∑ u : Fin s → Bool, ∑ v : Fin s → Bool, ∑ x : Fin n → Bool,
              if G u = x ∧ G v = x then (1 : ℚ) else 0 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [hs2]; refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        by_cases huv : G u = G v
        · simp only [huv, ↓reduceIte, and_self, Finset.sum_ite_eq, Finset.mem_univ]
        · simp only [huv, ↓reduceIte]
          refine Finset.sum_eq_zero fun x _ => ?_
          simp only [ite_eq_right_iff]; intro h; exact absurd (h.1.trans h.2.symm) huv
      have hdiag : (2 : ℚ) ^ s ≤ ∑ u : Fin s → Bool, ∑ v : Fin s → Bool,
          if G u = G v then (1 : ℚ) else 0 := by
        have h1 : ∑ _u : Fin s → Bool, (1 : ℚ) = (2 : ℚ) ^ s := by simp [Fintype.card_pi]
        rw [← h1]; refine Finset.sum_le_sum fun u _ => ?_
        exact le_trans (by simp : (1 : ℚ) ≤ if G u = G u then 1 else 0)
          (Finset.single_le_sum
            (f := fun v : Fin s → Bool => if G u = G v then (1 : ℚ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ u))
      rw [hid]
      calc (1 : ℚ) / (2 : ℚ) ^ s = ((2 : ℚ) ^ s)⁻¹ ^ 2 * (2 : ℚ) ^ s := by
            field_simp [(by positivity : (2 : ℚ) ^ s ≠ 0)]
        _ ≤ ((2 : ℚ) ^ s)⁻¹ ^ 2 * _ := mul_le_mul_of_nonneg_left hdiag (sq_nonneg _)
    exact hsum_sq
  have hcp_ub := theorem6_5_collisionProb_le hα0 hα1 hγ0 hG
  have hcoef : 1 + 1 / (2 * α) ≤ 1 / α := by
    rw [show 1 + 1 / (2 * α) = (2 * α + 1) / (2 * α) by field_simp [ne_of_gt hα0]]
    rw [div_le_div_iff₀ (by positivity) hα0]; nlinarith
  have hmax : (1 : ℚ) / (2 : ℚ) ^ n + γ ^ 2 ≤ 2 * max ((1 : ℚ) / (2 : ℚ) ^ n) (γ ^ 2) := by
    have := le_max_left ((1 : ℚ) / (2 : ℚ) ^ n) (γ ^ 2)
    have := le_max_right ((1 : ℚ) / (2 : ℚ) ^ n) (γ ^ 2)
    linarith
  have h1 := le_trans hcp_lb hcp_ub
  have h2 : (1 + 1 / (2 * α)) * ((1 : ℚ) / (2 : ℚ) ^ n + γ ^ 2) ≤
      (1 / α) * (2 * max ((1 : ℚ) / (2 : ℚ) ^ n) (γ ^ 2)) :=
    mul_le_mul hcoef hmax (by positivity) (by positivity)
  have h2' : (1 / α) * (2 * max ((1 : ℚ) / (2 : ℚ) ^ n) (γ ^ 2)) =
      (2 / α) * max ((1 : ℚ) / (2 : ℚ) ^ n) (γ ^ 2) := by ring
  linarith

/-- **`Corollary 6.6` / `Rev #1 Corollary 7.6` (Generic Small-Bias Barrier):**
For `50000 ≤ n`, if `G : (Fin s → Bool) → (Fin n → Bool)` is a `k`-wise `γ`-biased PRG whose
class of distributions unconditionally captures EITHER `(51/100 · n)`-universal supports OR
`(49/100)`-hitting sets for depth-`⌊76/100 · n⌋` decision trees, size-`n` `B₂`-circuits, or
size-`(2n)` `U₂`-circuits, then `n - 9 ≤ s` (no linear stretch). -/
theorem corollary6_6_smallBias_cannot_prove_hl25 {n s k : Nat} (hn : 50000 ≤ n) {γ : ℚ}
    (hγ0 : 0 < γ) (_hγ1 : γ < 1) (G : (Fin s → Bool) → (Fin n → Bool))
    (hG : IsKWiseEpsBiased (mapDist G (unifDist (Fin s → Bool))) k γ)
    (hCap : (∀ X : NisanZuckermanExtractorCore.Dist (Fin n → Bool), IsKWiseEpsBiased X k γ →
        IsKUniversal n (Nat.floor ((51 / 100 : ℚ) * (n : ℚ))) (distSupp X)) ∨
      (∀ X : NisanZuckermanExtractorCore.Dist (Fin n → Bool), IsKWiseEpsBiased X k γ →
        (∀ T : QueryDT n Bool, dtDepth T ≤ (76 * n) / 100 →
          (49 / 100 : ℚ) < expect (unifDist (Fin n → Bool)) (fun x => boolIndQ (T.eval x)) →
          ∃ x ∈ distSupp X, T.eval x = true) ∨
        (∀ C : BooleanCircuit n n,
          (49 / 100 : ℚ) < expect (unifDist (Fin n → Bool)) (fun x => boolIndQ (C.eval x)) →
          ∃ x ∈ distSupp X, C.eval x = true) ∨
        (∀ C : BooleanCircuit n (2 * n), IsU2Circuit C →
          (49 / 100 : ℚ) < expect (unifDist (Fin n → Bool)) (fun x => boolIndQ (C.eval x)) →
          ∃ x ∈ distSupp X, C.eval x = true))) :
    n - 9 ≤ s := by
  let ku := Nat.floor ((51 / 100 : ℚ) * (n : ℚ))
  have hn1 : 1 ≤ n := by omega
  have hku_ge : 25500 ≤ ku := by
    apply Nat.le_floor
    have : (50000 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  have hku_le_51 : ku ≤ (51 * n) / 100 := by
    have hfl := Nat.floor_le (by positivity : (0 : ℚ) ≤ (51 / 100 : ℚ) * (n : ℚ))
    have h100 : (100 * ku : ℚ) ≤ (51 * n : Nat) := by push_cast; linarith
    have hnat : 100 * ku ≤ 51 * n := by exact_mod_cast h100
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 100)).mpr (by rw [mul_comm]; exact hnat)
  have hku_le_n : ku ≤ n := by omega
  have hk_lb : ku ≤ k := by
    by_contra hlt; rw [not_le] at hlt
    obtain ⟨X₁, hX₁_bias, f₁, hdep₁, ⟨CB, hCB⟩, ⟨CU, hCU_u2, hCU⟩, hadv₁, hmiss₁⟩ :=
      proposition6_1_kWise_must_be_large (n := n) (k := ku - 1) (by omega) (by omega)
    have hX₁_kg : IsKWiseEpsBiased X₁ k γ := fun S hSne hSk =>
      le_trans (hX₁_bias S hSne (by omega)) (le_of_lt hγ0)
    rcases hCap with hUniv | hHit
    · have hex_y : ∃ y : Fin n → Bool, f₁ y = true := by
        by_contra hnone; push Not at hnone
        have h0 : expect (unifDist (Fin n → Bool)) (fun x => boolIndQ (f₁ x)) = 0 := by
          simp_rw [fun x => Bool.eq_false_iff.mpr (hnone x), boolIndQ]; simp [expect_const_rat]
        linarith
      obtain ⟨y, hy⟩ := hex_y
      let S₀ := Finset.univ.filter fun i : Fin n => i.1 < ku
      obtain ⟨x₀, hx₀, hx0_eq⟩ := hUniv X₁ hX₁_kg S₀ (card_prefixFilter n ku hku_le_n) (fun i => y i.1)
      have hdep_eq := hdep₁ x₀ y fun i hi => by
        have hi'' : i ∈ S₀ := by simpa [S₀, Nat.sub_add_cancel (by omega : 1 ≤ ku)] using hi
        exact hx0_eq ⟨i, hi''⟩
      dsimp only at hdep_eq
      have h1 : boolIndQ (f₁ x₀) = 1 := by rw [hdep_eq, hy]; rfl
      have hfx0 : f₁ x₀ = true := by
        cases h : f₁ x₀
        · simp [boolIndQ, h] at h1
        · rfl
      exact hmiss₁ ⟨x₀, hx₀, hfx0⟩
    · rcases hHit X₁ hX₁_kg with hDT | hB2 | hU2
      · let S₀ := Finset.univ.filter fun i : Fin n => i.1 < ku
        let T := juntaToQueryDTAux f₁ S₀.toList (fun _ => false)
        have hT_dep : dtDepth T ≤ (76 * n) / 100 := by
          have h1 : dtDepth T ≤ S₀.toList.length := juntaToQueryDTAux_depth f₁ S₀.toList (fun _ => false)
          rw [Finset.length_toList, card_prefixFilter n ku hku_le_n] at h1; omega
        have hT_ev : ∀ x, T.eval x = f₁ x := fun x => by
          have heq := juntaToQueryDTAux_eval f₁ S₀.toList (fun _ => false) x
          have heq_in : f₁ (fun j => if j ∈ S₀.toList then x j else false) = f₁ x := by
            have hbi := hdep₁ (fun j => if j ∈ S₀.toList then x j else false) x fun j hj => by
              have hj' : j ∈ S₀.toList := Finset.mem_toList.mpr (by
                simpa [S₀, Nat.sub_add_cancel (by omega : 1 ≤ ku)] using hj)
              simp [hj']
            dsimp only at hbi
            cases hL : f₁ (fun j => if j ∈ S₀.toList then x j else false) <;> cases hR : f₁ x <;>
              simp only [boolIndQ, hL, hR] at hbi ⊢ <;> first | rfl | norm_num at hbi
          dsimp only [T]; rw [heq, heq_in]
        obtain ⟨x, hx, htx⟩ := hDT T hT_dep (by simpa [hT_ev] using hadv₁)
        exact hmiss₁ ⟨x, hx, (hT_ev x).symm.trans htx⟩
      · let C' := padCircuit hn1 (by omega : ku - 1 ≤ n) CB
        obtain ⟨x, hx, hcx⟩ := hB2 C' (by simpa [C', eval_padCircuit, hCB] using hadv₁)
        exact hmiss₁ ⟨x, hx, by simpa [C', eval_padCircuit, hCB] using hcx⟩
      · let C' := padCircuit hn1 (by omega : 3 * (ku - 1) ≤ 2 * n) CU
        obtain ⟨x, hx, hcx⟩ := hU2 C' (isU2_padCircuit hn1 _ hCU_u2)
          (by simpa [C', eval_padCircuit, hCU] using hadv₁)
        exact hmiss₁ ⟨x, hx, by simpa [C', eval_padCircuit, hCU] using hcx⟩
  have hγ_ub : γ ≤ 1 / (2 : ℚ) ^ (n / 2) := by
    by_contra hlt; rw [not_le] at hlt
    rcases hCap with hUniv | hHit
    · obtain ⟨X₂, hX₂_bias, hnot⟩ := proposition6_2_gamma_must_be_small (by omega : 1 ≤ ku) hku_le_n
      have hku_lb : n / 2 + 1 ≤ ku := by
        apply Nat.le_floor
        have hnq : (50000 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
        have hn2 : ((n / 2 : Nat) : ℚ) ≤ (n : ℚ) / 2 := by
          have := Nat.div_mul_le_self n 2
          have hq : ((n / 2 : Nat) : ℚ) * 2 ≤ (n : ℚ) := by exact_mod_cast this
          linarith
        push_cast; linarith
      have hpow_le : (2 : ℚ) ^ (n / 2 + 1) ≤ (2 : ℚ) ^ ku := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hku_lb
      have hbd : 2 / (2 : ℚ) ^ ku ≤ 1 / (2 : ℚ) ^ (n / 2) := by
        rw [pow_succ'] at hpow_le
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        linarith
      have hX₂_kg : IsKWiseEpsBiased X₂ k γ := fun S hSne _ =>
        le_trans (hX₂_bias S hSne (by simpa using Finset.card_le_univ S)) (le_trans hbd hlt.le)
      exact hnot (hUniv X₂ hX₂_kg)
    · let m := n / 2
      have hm25 : 25000 ≤ m := by omega
      have h2m_le : 2 * m ≤ n := by omega
      obtain ⟨hZ, hX', hcirc', hdt'⟩ := proposition6_3_ip_smallBias_and_hardness (m := m) (by omega)
      let X' := unifFinsetDist _ hZ
      let X₂ := padBitsDist h2m_le X'
      have hX₂_kg : IsKWiseEpsBiased X₂ k γ := fun S hSne _ =>
        le_trans (padBitsDist_bias h2m_le (by positivity) hX' S hSne
          (by simpa using Finset.card_le_univ S)) hlt.le
      rcases hHit X₂ hX₂_kg with hDT | hB2 | hU2
      · obtain ⟨T', _, hT'_dep, hT'_adv, hT'_miss⟩ := hdt' (by omega : 9 ≤ m)
        let T := liftQueryDTPrefix h2m_le T'
        have hT_dep : dtDepth T ≤ (76 * n) / 100 := by
          dsimp only [T]; rw [dtDepth_liftQueryDTPrefix]; exact le_trans (hT'_dep hm25) (by omega)
        have hT_adv : (49 / 100 : ℚ) < expect (unifDist (Fin n → Bool)) (fun x => boolIndQ (T.eval x)) := by
          dsimp only [T]; simp_rw [eval_liftQueryDTPrefix]
          rw [expect_unif_prefix h2m_le (fun y => boolIndQ (T'.eval y))]; exact hT'_adv
        obtain ⟨x, hx, htx⟩ := hDT T hT_dep hT_adv
        dsimp only [T] at htx; rw [eval_liftQueryDTPrefix] at htx
        exact hT'_miss ⟨_, mem_distSupp_padBitsDist h2m_le hx, htx⟩
      · obtain ⟨CB', hCB'_adv, hCB'_miss⟩ := (hcirc' (by omega : 6 ≤ m)).1
        let C := padCircuit hn1 (by omega : 2 * m - 1 ≤ n) (liftCircuitPrefix h2m_le CB')
        have hC_adv : (49 / 100 : ℚ) < expect (unifDist (Fin n → Bool)) (fun x => boolIndQ (C.eval x)) := by
          dsimp only [C]; simp_rw [eval_padCircuit, eval_liftCircuitPrefix]
          rw [expect_unif_prefix h2m_le (fun y => boolIndQ (CB'.eval y))]; exact hCB'_adv
        obtain ⟨x, hx, hcx⟩ := hB2 C hC_adv
        dsimp only [C] at hcx; rw [eval_padCircuit, eval_liftCircuitPrefix] at hcx
        exact hCB'_miss ⟨_, mem_distSupp_padBitsDist h2m_le hx, hcx⟩
      · obtain ⟨CU', hCU'_u2, hCU'_adv, hCU'_miss⟩ := (hcirc' (by omega : 6 ≤ m)).2
        let C := padCircuit hn1 (by omega : 2 * (2 * m) - 3 ≤ 2 * n) (liftCircuitPrefix h2m_le CU')
        have hC_adv : (49 / 100 : ℚ) < expect (unifDist (Fin n → Bool)) (fun x => boolIndQ (C.eval x)) := by
          dsimp only [C]; simp_rw [eval_padCircuit, eval_liftCircuitPrefix]
          rw [expect_unif_prefix h2m_le (fun y => boolIndQ (CU'.eval y))]; exact hCU'_adv
        obtain ⟨x, hx, hcx⟩ := hU2 C (isU2_padCircuit hn1 _ fun t => hCU'_u2 t) hC_adv
        dsimp only [C] at hcx; rw [eval_padCircuit, eval_liftCircuitPrefix] at hcx
        exact hCU'_miss ⟨_, mem_distSupp_padBitsDist h2m_le hx, hcx⟩
  have hG_ku : IsKWiseEpsBiased (mapDist G (unifDist (Fin s → Bool)))
      (Nat.floor ((1 / 2 + (1 / 100 : ℚ)) * (n : ℚ))) γ := fun S hSne hSk => by
    have hfl_eq : Nat.floor ((1 / 2 + (1 / 100 : ℚ)) * (n : ℚ)) = ku := by
      dsimp only [ku]; congr 2; ring
    rw [hfl_eq] at hSk; exact hG S hSne (le_trans hSk hk_lb)
  have hsb := theorem1_7_smallBias_seed_lower_bound (α := 1 / 100) (by norm_num) (by norm_num)
    hγ0.le G hG_ku
  have hγ2_le : γ ^ 2 ≤ 2 / (2 : ℚ) ^ n := by
    have hpow : (2 : ℚ) ^ (n - 1) ≤ (2 : ℚ) ^ (2 * (n / 2)) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    calc γ ^ 2 ≤ (1 / (2 : ℚ) ^ (n / 2)) ^ 2 := pow_le_pow_left₀ hγ0.le hγ_ub 2
      _ = 1 / (2 : ℚ) ^ (2 * (n / 2)) := by rw [div_pow, one_pow, ← pow_mul, mul_comm _ 2]
      _ ≤ 1 / (2 : ℚ) ^ (n - 1) := one_div_le_one_div_of_le (by positivity) hpow
      _ = 2 / (2 : ℚ) ^ n := by
          rw [show (2 : ℚ) ^ n = (2 : ℚ) ^ (n - 1) * 2 by
            conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]]
          field_simp [(by positivity : (2 : ℚ) ^ (n - 1) ≠ 0)]
  have hmax : max ((1 : ℚ) / (2 : ℚ) ^ n) (γ ^ 2) ≤ 2 / (2 : ℚ) ^ n :=
    max_le (div_le_div_of_nonneg_right (by norm_num) (by positivity)) hγ2_le
  have hbound : (1 : ℚ) / (2 : ℚ) ^ s ≤ (2 : ℚ) ^ 9 / (2 : ℚ) ^ n := calc
    (1 : ℚ) / (2 : ℚ) ^ s ≤ (2 / (1 / 100 : ℚ)) * max ((1 : ℚ) / (2 : ℚ) ^ n) (γ ^ 2) := hsb
    _ = 200 * max ((1 : ℚ) / (2 : ℚ) ^ n) (γ ^ 2) := by norm_num
    _ ≤ 200 * (2 / (2 : ℚ) ^ n) := mul_le_mul_of_nonneg_left hmax (by norm_num)
    _ = 400 / (2 : ℚ) ^ n := by ring
    _ ≤ 512 / (2 : ℚ) ^ n := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    _ = (2 : ℚ) ^ 9 / (2 : ℚ) ^ n := by norm_num
  have h2pow_q : (2 : ℚ) ^ n ≤ (2 : ℚ) ^ (s + 9) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul] at hbound
    simpa [pow_add, mul_comm] using hbound
  have h2pow : 2 ^ n ≤ 2 ^ (s + 9) := by exact_mod_cast h2pow_q
  have hns9 : n ≤ s + 9 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2pow
  omega

/-- **Consistency-Free Barrier Synthesis (`hl25_consistency_free_barriers`):**
Packages `Theorem 1.3`, `Theorem 1.5`, `Theorem 1.7`, and `Corollary 6.6` together with the
consistency-free Classical Barriers (Algebrization, Natural Proofs, and `V⁰/VTC⁰/VNC¹`
unconditional witnessing contrast). -/
theorem hl25_consistency_free_barriers :
    (∀ {n k : Nat}, k ≤ n → ∀ {ε : ℚ}, 0 < ε → ε ≤ 1 →
      IsKWiseProbablyUniform
        (mapDist (hl25ExplicitPRG n k ε) (unifDist (Fin (hl25SeedLen n k ε) → Bool))) k ε) ∧
    (∀ {n m : Nat} {ε : ℚ}, 0 < ε → ε ≤ 1 → ∀ (T : QueryDT n Bool), dtLeaves T ≤ m →
      |expect (mapDist (hl25TreePRG n m ε) (unifDist (Fin (hl25TreeSeedLen n m ε) → Bool)))
          (fun z => boolIndQ (T.eval z)) -
        expect (unifDist (Fin n → Bool)) (fun z => boolIndQ (T.eval z))| ≤ ε) ∧
    (∀ {n s : Nat} {α γ : ℚ}, 0 < α → α ≤ 1 / 2 → 0 ≤ γ →
      ∀ (G : (Fin s → Bool) → (Fin n → Bool)),
        IsKWiseEpsBiased (mapDist G (unifDist (Fin s → Bool)))
          (Nat.floor ((1 / 2 + α) * (n : ℚ))) γ →
        (1 : ℚ) / (2 : ℚ) ^ s ≤ (2 / α) * max ((1 : ℚ) / (2 : ℚ) ^ n) (γ ^ 2)) ∧
    ((∀ {p n d : Nat}, 1 ≤ p → ∀ (T : PNP.AlgebrizationBarrier.AlgQueryTree (n + 1) p),
        T.depth ≤ d →
        (∀ X Y, T.eval (PNP.AlgebrizationBarrier.mleExt p
          (PNP.AlgebrizationBarrier.pairOracle X Y)) = PNP.AlgebrizationBarrier.disjPred X Y) →
        2 ^ (2 ^ n) ≤ p ^ (2 * d)) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ lenTerm fBit,
        (∀ n : Nat,
          let N := n + (5 * n + 1) + 2 +
            PNP.SecondOrderBoundedArith.circuitEncLen n (5 * n + 1)
          n + (5 * n + 1) ≤ lenTerm.evalLen (fun _ => 0)
            (PNP.ParisWilkieAC0FregeIndependence.singleLen N)) →
        IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
          [.bExStr 1 lenTerm
            (PNP.PichVTC0AndVNC1Unprovability.witnessedCircuitLBMatrix fBit)]))) := by
  have halg := PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np
  have hpich := PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast
  refine ⟨fun {n k} hk {ε} hε0 hε1 => hl25ExplicitPRG_isKWiseProbablyUniform hk hε0 hε1,
    fun {n m ε} hε0 hε1 T hTm => (theorem1_5_fool_decisionTree hε0 hε1).1 T hTm,
    fun {n s α γ} hα0 hα1 hγ0 G hG => theorem1_7_smallBias_seed_lower_bound hα0 hα1 hγ0 G hG,
    halg.2.2.1, PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier, hpich.2.1⟩

/-- **Atlas Grand Barrier Synthesis (`hl25_grand_barrier_synthesis`):**
Capstone isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` solely to the
full Atlas synthesis combining Hoza–Lv (`Theorems 1.3`, `1.5`, `1.7`) with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem hl25_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {n k : Nat}, k ≤ n → ∀ {ε : ℚ}, 0 < ε → ε ≤ 1 →
      IsKWiseProbablyUniform
        (mapDist (hl25ExplicitPRG n k ε) (unifDist (Fin (hl25SeedLen n k ε) → Bool))) k ε) ∧
    (∀ {n m : Nat} {ε : ℚ}, 0 < ε → ε ≤ 1 → ∀ (T : QueryDT n Bool), dtLeaves T ≤ m →
      |expect (mapDist (hl25TreePRG n m ε) (unifDist (Fin (hl25TreeSeedLen n m ε) → Bool)))
          (fun z => boolIndQ (T.eval z)) -
        expect (unifDist (Fin n → Bool)) (fun z => boolIndQ (T.eval z))| ≤ ε) ∧
    (∀ {n s : Nat} {α γ : ℚ}, 0 < α → α ≤ 1 / 2 → 0 ≤ γ →
      ∀ (G : (Fin s → Bool) → (Fin n → Bool)),
        IsKWiseEpsBiased (mapDist G (unifDist (Fin s → Bool)))
          (Nat.floor ((1 / 2 + α) * (n : ℚ))) γ →
        (1 : ℚ) / (2 : ℚ) ^ s ≤ (2 / α) * max ((1 : ℚ) / (2 : ℚ) ^ n) (γ ^ 2)) ∧
    (((¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
        ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
        (∃ p₁ p₂ : BinaryMachine.Program,
          (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
            BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
          (∀ (x : Word) (m T : Nat),
            SATCertificate.compileTableauWord p₁ x m T ≠
              SATCertificate.compileTableauWord p₂ x m T))) ∧
      ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
          PNP.NaturalProofsBarrier.PRFSecure F invDenom →
          ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
            ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
              PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
              PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
        (∀ (p : BinaryMachine.Program) (x : Word) (m T : Nat),
          20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
            (SATCertificate.compileTableauFormula p x m T)).card)))) := by
  have hg := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  have hcf := hl25_consistency_free_barriers
  refine ⟨hcf.1, hcf.2.1, hcf.2.2.1,
    ⟨⟨hg.1.1.2.1, hg.1.1.2.2.1, hg.1.1.2.2.2.1, hg.1.1.2.2.2.2.1, hg.1.2⟩,
      hg.2.1.1, fun p x m T => (hg.2.2.1.1 p x m T).1⟩⟩

end SmallBiasLimitationsAndBarriers

end PNP.HL25DecisionTreeAndSmallBiasBarrier
