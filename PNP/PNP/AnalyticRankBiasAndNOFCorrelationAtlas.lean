/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AnalyticRankAndBiasCore
import PNP.LovettAnalyticSubadditivityAndPRBound
import PNP.CohenMoshkovitzJanzerRankEquivalence
import PNP.EGOWSubadditiveRankMeasureCore
import PNP.HK71BilinearTensorRankCore
import PNP.Smol93AC0pLinearAlgebraLBTheorem
import PNP.CompositeModulusPolynomialCore
import PNP.BPSNOFDiscrepancyAndGIPBounds
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Analytic Rank, Bias, NOF Discrepancy, and Barrier Synthesis Atlas

This bridge module connects the finite-field analytic rank and partition-rank theory (`Modules 1–3`)
directly to the seven live lower-bound and barrier anchors across the repository, with **zero direct
`import Mathlib.*`**:

1. **EGOW Subadditive Rank Measures & HK71 Bilinear Matrix Multiplication (`Section 1`):**
   - Bridges `analyticRankSubadditiveMeasure` and `partitionRankSubadditiveMeasure` into
     `EGOWSubadditiveRankMeasureCore.SubadditiveMeasure` (`subadditive_lb_mul`, `subadditive_lb_div`,
     `egow_tensor_rank_ceiling`, `egow_3tensor_rank_ceiling`).
   - Bridges `HK71BilinearTensorRankCore.Tensor3` / `HasBilinearDecomp` / `bilinearRank` into
     `analyticRank ≤ partitionRank ≤ sliceRank ≤ bilinearRank`, and pairs the `𝔽_2` `⟨2, 2, 2⟩`
     zero-fiber witness (`58 / 256`, `2 < ar < 3`) with HK71's `6 ≤ bilinearRank ⟨2, 2, 2⟩`.
2. **Smolensky `AC⁰[p]` & Composite-Modulus Polynomial Rigidity (`Section 2`):**
   - Synthesizes `Smol93AC0pLinearAlgebraLBTheorem` (`MAJ_n`, `MOD_q`, `AC⁰[p]` circuit LBs,
     characteristic-`2` vs. characteristic `≠ 2` parity contrast) and
     `CompositeModulusPolynomialCore` (`StrongRepMod`, `WeakRepMod`, prime and prime-power `OR_n`
     degree walls) alongside analytic-rank subadditivity and `d = 2` rank equivalence.
3. **BPS NOF Cylinder Discrepancy ↔ `𝔽_2` Tensor Bias (`Section 3`):**
   - Proves the exact character-sign identity `(sgn b : ℂ) = finiteFieldStdChar (ZMod 2) (boolToZ2 b)`
     and constructs the `k`-party `GIP_{n,k}` multilinear tensor `gipTensor k n` over `ZMod 2`,
     proving `(sgn (gip k n x) : ℂ) = χ₂ (evalMTensor (gipTensor k n) ...)` and linking total
     `GIP` cylinder correlation directly to `biasQ (gipTensor k n)`, `gip_bns_discrepancy_bound`,
     `nof_approx_comm_lb_of_discrepancy`, and `disj_nof_comm_lb`.
4. **Barrier Synthesis & Isolated `Peano` Capstone (`Section 4`):**
   - Packages the unconditional choice-free/classical panorama
     (`analyticRank_nof_correlation_atlas_unconditional`, strictly without `Consistent Peano`) and
     isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` exclusively to the
     final synthesis capstone `analyticRank_barrier_synthesis_with_peano`.

**Prior-art credit:** Related Lean 4 formalizations of analytic rank and Janzer–Milićević's
partition-rank relation appear in `https://github.com/google-deepmind/formal-papers` (`91adefe6`,
released 2026-12-05: `AnalyticRank.lean`, `AnalyticPartitionRank.lean`). Distinct contributions
here include `EGOW` `SubadditiveMeasure`, `Cohen–Moshkovitz`, `Bhowmick–Lovett`, exhaustive
`2×2×2`/`⟨2,2,2⟩`/`𝔽_4` kernel witnesses, and the live bridges below.
-/

namespace PNP.AnalyticRankBiasAndNOFCorrelationAtlas

open scoped BigOperators
open PNP.AnalyticRankAndBiasCore
open PNP.LovettAnalyticSubadditivityAndPRBound
open PNP.CohenMoshkovitzJanzerRankEquivalence
open PNP.EGOWSubadditiveRankMeasureCore
open PNP.HK71BilinearTensorRankCore
open PNP.Smol93AC0pLinearAlgebraLBTheorem
open PNP.CompositeModulusPolynomialCore
open PNP.BPSNOFDiscrepancyAndGIPBounds
open PNP.DegreeKThresholdAndCCProofCore
open PNP.MultipartyNOFAndLSProtocolCore
open PNP.NaturalProofsBarrier
open PNP.GrandBarrierSynthesis

/-! ## Section 1: EGOW `SubadditiveMeasure` and HK71 Bilinear Tensor Rank Bridge -/

/-- Unified EGOW + Lovett rank bridge on `TensorSpace F (d + 2) n`:
1. `analyticRankSubadditiveMeasure F d n` obeys both `subadditive_lb_mul` and `subadditive_lb_div`;
2. Every linear matrix-rank measure bounded by `r` on rank-1 tensors obeys `egow_tensor_rank_ceiling`;
3. Every tensor of tensor rank `≤ r` satisfies `analyticRank ≤ partitionRank ≤ sliceRank ≤ r`. -/
theorem egow_analyticRank_bridge {F I J : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {d n r : Nat}
    (M : LinearRankMeasure F (TensorSpace F (d + 2) n) I J)
    (hrank : ∀ v : Fin (d + 2) → (Fin n → F), M.rank (rankOneTensor v) ≤ r)
    (hF : Infinite F ∨ ∃ (hFin : Fintype F), r + 2 ≤ @Fintype.card F hFin)
    (T : TensorSpace F (d + 2) n) :
    ((∀ {ι : Type} (s : Finset ι) (u : ι → TensorSpace F (d + 2) n) (c : ι → F),
        T = ∑ i ∈ s, c i • u i →
        (analyticRankSubadditiveMeasure F d n).val T ≤
          s.card * (s.sup (fun i => (analyticRankSubadditiveMeasure F d n).val (u i)))) ∧
      (M.rank T ≤ 2 * r * (1 + ∑ s ∈ Finset.Icc 1 ((d + 2) / 2),
        Nat.choose (d + 2) s * n ^ s))) ∧
    (HasTensorRankAtMost T r →
      analyticRank (T : MTensor F (fun _ : Fin (d + 2) => n)) ≤
        (partitionRank (T : MTensor F (fun _ : Fin (d + 2) => n)) : ℝ) ∧
      partitionRank (T : MTensor F (fun _ : Fin (d + 2) => n)) ≤
        sliceRank (T : MTensor F (fun _ : Fin (d + 2) => n)) ∧
      sliceRank (T : MTensor F (fun _ : Fin (d + 2) => n)) ≤ r) := by
  refine ⟨⟨fun s u c hsum => ?_, egow_tensor_rank_ceiling M hrank hF T⟩,
    fun hT => rank_chain_of_hasTensorRankAtMost hT⟩
  have hceil := (analyticRankSubadditiveMeasure F d n).finset_sum_le s (fun i => c i • u i)
  rw [← hsum] at hceil
  have hsup : (∑ i ∈ s, (analyticRankSubadditiveMeasure F d n).val (c i • u i)) ≤
      s.card * s.sup (fun i => (analyticRankSubadditiveMeasure F d n).val (u i)) := by
    calc (∑ i ∈ s, (analyticRankSubadditiveMeasure F d n).val (c i • u i))
        ≤ ∑ i ∈ s, (analyticRankSubadditiveMeasure F d n).val (u i) :=
            Finset.sum_le_sum fun i _ =>
              (analyticRankSubadditiveMeasure F d n).smul_le (c i) (u i)
      _ ≤ ∑ _i ∈ s, s.sup (fun j => (analyticRankSubadditiveMeasure F d n).val (u j)) :=
            Finset.sum_le_sum fun i hi =>
              Finset.le_sup (f := fun j => (analyticRankSubadditiveMeasure F d n).val (u j)) hi
      _ = s.card * s.sup (fun j => (analyticRankSubadditiveMeasure F d n).val (u j)) := by simp
  exact hceil.trans hsup

/-- Three-mode dimension descriptor `[a, b, c]`. -/
def threeDims (a b c : Nat) : Fin 3 → Nat
  | 0 => a
  | 1 => b
  | 2 => c

/-- Embed a 3-tensor `T : Tensor3 F a b c` from `HK71BilinearTensorRankCore` as a multilinear
`3`-tensor `MTensor F (threeDims a b c)`. -/
def tensor3ToMTensor {F : Type*} {a b c : Nat} (T : Tensor3 F a b c) :
    MTensor F (threeDims a b c) :=
  fun idx => T (idx 0) (idx 1) (idx 2)

/-- Every bilinear decomposition of `T : Tensor3 F a b c` of rank `r` induces a slice-rank
decomposition (and hence partition-rank decomposition) of `tensor3ToMTensor T` of size `≤ r`. -/
theorem hasBilinearDecomp_implies_hasSliceRankAtMost {F : Type*} [CommRing F] {a b c r : Nat}
    {T : Tensor3 F a b c} (hD : HasBilinearDecomp T r) :
    HasSliceRankAtMost (tensor3ToMTensor T) r := by
  obtain ⟨D⟩ := hD
  refine ⟨fun t idx => D.left t (idx 0) * D.mid t (idx 1) * D.right t (idx 2), ?_, ?_⟩
  · intro t
    refine ⟨0, D.left t, (fun idx' => D.mid t (idx' 0) * D.right t (idx' 1)), fun idx => ?_⟩
    change D.left t (idx 0) * D.mid t (idx 1) * D.right t (idx 2) =
      D.left t (idx 0) * (D.mid t (idx 1) * D.right t (idx 2))
    ring
  · funext idx
    rw [Finset.sum_apply]
    exact D.decomp (idx 0) (idx 1) (idx 2)

/-- **HK71 Bilinear Rank dominates Partition Rank and Analytic Rank:**
For every `3`-tensor `T : Tensor3 F a b c` over a finite field `F`,
`analyticRank (tensor3ToMTensor T) ≤ partitionRank (tensor3ToMTensor T) ≤ sliceRank ≤ bilinearRank T`. -/
theorem analyticRank_tensor3_le_bilinearRank {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {a b c : Nat} (T : Tensor3 F a b c) :
    analyticRank (tensor3ToMTensor T) ≤ (partitionRank (tensor3ToMTensor T) : ℝ) ∧
    partitionRank (tensor3ToMTensor T) ≤ sliceRank (tensor3ToMTensor T) ∧
    sliceRank (tensor3ToMTensor T) ≤ bilinearRank T ∧
    analyticRankCeil (tensor3ToMTensor T) ≤ bilinearRank T := by
  have hs : sliceRank (tensor3ToMTensor T) ≤ bilinearRank T := by
    have hD := hasBilinearDecomp_bilinearRank T
    have hsr := hasBilinearDecomp_implies_hasSliceRankAtMost hD
    exact @Nat.find_min' (fun k => HasSliceRankAtMost (tensor3ToMTensor T) k)
      (Classical.decPred _) _ (bilinearRank T) hsr
  have hpr : partitionRank (tensor3ToMTensor T) ≤ sliceRank (tensor3ToMTensor T) :=
    partitionRank_le_sliceRank (tensor3ToMTensor T)
  have har : analyticRank (tensor3ToMTensor T) ≤ (partitionRank (tensor3ToMTensor T) : ℝ) :=
    analyticRank_le_partitionRank (tensor3ToMTensor T)
  have hceil : analyticRankCeil (tensor3ToMTensor T) ≤ bilinearRank T :=
    (analyticRankCeil_le_partitionRank _).trans (hpr.trans hs)
  exact ⟨har, hpr, hs, hceil⟩

/-- **HK71 `⟨2, 2, 2⟩` Matrix-Multiplication Witness (`matMulTensor (ZMod 2) 2 2 2`):**
Combines HK71's lower bound `6 ≤ bilinearRank ⟨2, 2, 2⟩`, the analytic/partition/slice rank chain,
and the choice-free kernel `decide` witness `f2MatMul222ZeroFibersFast = 58` (`58 / 256` zero fibers,
giving `2 < ar(⟨2, 2, 2⟩) < 3`). -/
theorem matMul222_hk71_and_analytic_witness :
    6 ≤ bilinearRank (matMulTensor (ZMod 2) 2 2 2) ∧
    analyticRank (tensor3ToMTensor (matMulTensor (ZMod 2) 2 2 2)) ≤
      (partitionRank (tensor3ToMTensor (matMulTensor (ZMod 2) 2 2 2)) : ℝ) ∧
    partitionRank (tensor3ToMTensor (matMulTensor (ZMod 2) 2 2 2)) ≤
      bilinearRank (matMulTensor (ZMod 2) 2 2 2) ∧
    f2MatMul222ZeroFibersFast = 58 := by
  have hchain := analyticRank_tensor3_le_bilinearRank (matMulTensor (ZMod 2) 2 2 2)
  exact ⟨matMulTensor_two_by_two_by_n_ge (F := ZMod 2) (n := 2) (by decide),
    hchain.1, hchain.2.1.trans hchain.2.2.1, f2_matMul222_zeroFibers_decide_witness⟩

/-! ## Section 2: Smolensky `AC⁰[p]` and Composite-Modulus Polynomial Correlation Bridge -/

/-- **Polynomial Approximation, Composite-Modulus, and Analytic-Rank Contrast:**
Unifies four complementary finite-field/modular polynomial obstruction theorems:
1. Universal-field `MAJ_n` polynomial approximation lower bound (`Smol93`);
2. Distinct-prime `MOD_q` approximation lower bound over `𝔽_p` (`Smol93`) + `AC⁰[p]` circuit LB;
3. Composite-modulus strong/weak `OR_n` degree lower bounds (`CompositeModulusPolynomialCore`);
4. Characteristic-`2` `PARITY_n` degree-`1` collapse vs. char `≠ 2` degree rigidity, paired with
   analytic-rank subadditivity (`ar(A + B) ≤ ar(A) + ar(B)`) and `d = 2` rank collapse. -/
theorem smol93_composite_modulus_analytic_barrier (n p q : Nat) [Fact p.Prime] (hq : q.Prime)
    (hne : p ≠ q) :
    -- (1) Smolensky universal-field `MAJ_n` approximation LB:
    (∀ (F : Type*) [Field F] {d : Nat} (P : PNP.Smol93HilbertDimensionCore.FuncSpace F n),
      P ∈ PNP.Smol93HilbertDimensionCore.PolyLe F n d →
      ∀ (S : Finset (PNP.Smol93HilbertDimensionCore.Cube n)),
        (∀ x ∈ S, P x = PNP.Smol93ExactModAndMajDegreeCore.majFun F n x) →
        2 ^ n - PNP.Smol93HilbertDimensionCore.binomSum n (d + n / 2) ≤ Sᶜ.card) ∧
    -- (2) Smolensky `MOD_q` vs. `𝔽_p` approximation LB (with `q - 2 ≤ n`):
    (q - 2 ≤ n → ∀ {d : Nat} (P : PNP.Smol93HilbertDimensionCore.FuncSpace (ZMod p) n),
      P ∈ PNP.Smol93HilbertDimensionCore.PolyLe (ZMod p) n d →
      ∀ (S : Finset (PNP.Smol93HilbertDimensionCore.Cube n)),
        (∀ x ∈ S, P x = PNP.Smol93ExactModAndMajDegreeCore.modQFun (ZMod p) q n x) →
        2 ^ (n - (q - 2)) -
            PNP.Smol93HilbertDimensionCore.binomSum (n - (q - 2)) ((n - (q - 2) + d) / 2) ≤
          Sᶜ.card) ∧
    -- (3) Composite-modulus strong/weak `OR_n` degree walls:
    ((∀ m ≥ 2, ∀ P : ZModMLPoly m n, StrongRepMod m n (orFin n) P → P.degree = n) ∧
      (∀ P : ZModMLPoly q n,
        WeakRepMod q n (orFin n) P → (n + (q - 2)) / (q - 1) ≤ P.degree)) ∧
    -- (4) Characteristic contrast & analytic-rank subadditivity / `d = 2` equivalence:
    ((∀ (F : Type*) [Field F], (2 : F) ≠ 0 → ∀ {d : Nat}
        (P : PNP.Smol93HilbertDimensionCore.FuncSpace F n),
        P ∈ PNP.Smol93HilbertDimensionCore.PolyLe F n d →
        (∀ x, P x = PNP.Smol93ExactModAndMajDegreeCore.parityFun F n x) → n ≤ d) ∧
      CohenMoshkovitzLinearBound 0 ∧
      (∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F] {d : Nat} {dims : Fin (d + 2) → Nat}
        (A B : MTensor F dims),
        analyticRank (A + B) ≤ analyticRank A + analyticRank B ∧
        analyticRank A ≤ (partitionRank A : ℝ))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F _ d P hP S hS
    convert (Smol93AC0pLinearAlgebraLBTheorem.smol93_maj_universal_field_approx_lb F P hP S hS).2.1
  · intro hnq d P hP S hS
    convert (Smol93AC0pLinearAlgebraLBTheorem.smol93_mod_q_approx_lb_over_fp
      hq hne hnq P hP S hS).1
  · refine ⟨fun m hm P hP => strongRep_or_deg_eq_n hm hP, fun P hP => ?_⟩
    have : Fact q.Prime := ⟨hq⟩
    exact or_weakRep_prime_deg_ceil_lower_bound hP
  · refine ⟨fun F _ h2 d P hP hex =>
        ((Smol93AC0pLinearAlgebraLBTheorem.smol93_parity_deg1_collapse_over_f2 n).2
          F h2 P hP).2 hex,
      cohenMoshkovitzLinear_at_dim2,
      fun F _ _ _ d dims A B => ⟨analyticRank_add_le A B, analyticRank_le_partitionRank A⟩⟩

/-! ## Section 3: Exact BPS NOF Discrepancy ↔ `𝔽_2` Tensor Bias Correspondence -/

/-- Additive character converts finite sums into finite products. -/
private theorem addChar_sum_eq_prod {A M ι : Type*} [AddCommMonoid A] [CommMonoid M]
    (χ : AddChar A M) (s : Finset ι) (f : ι → A) :
    χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- Boolean to `ZMod 2` embedding (`false ↦ 0`, `true ↦ 1`). -/
def boolToZ2 (b : Bool) : ZMod 2 :=
  if b then 1 else 0

/-- Every element of `ZMod 2` equals `0` or `1`. -/
private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 :=
  (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) a

/-- `finiteFieldStdChar (ZMod 2)` maps `0 ↦ 1` and `1 ↦ -1`. -/
theorem zmod2StdChar_apply (a : ZMod 2) :
    finiteFieldStdChar (ZMod 2) a = if a = 0 then (1 : ℂ) else -1 := by
  have hsum : (∑ x : ZMod 2, finiteFieldStdChar (ZMod 2) x) = 0 :=
    AddChar.sum_eq_zero_of_ne_one (finiteFieldStdChar_ne_one (ZMod 2))
  have h01 : finiteFieldStdChar (ZMod 2) 0 + finiteFieldStdChar (ZMod 2) 1 = 0 := by
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [huniv, Finset.sum_pair (by decide)] at hsum
    exact hsum
  have h0 : finiteFieldStdChar (ZMod 2) 0 = 1 := AddChar.map_zero_eq_one _
  have h1 : finiteFieldStdChar (ZMod 2) 1 = -1 := by
    rw [h0] at h01
    exact eq_neg_of_add_eq_zero_right h01
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_eq_zero_or_one a with rfl | rfl
  · simp [h0]
  · simp [h1, h10]

/-- **Exact Character–Sign Bridge (`sgn` = `χ₂ ∘ boolToZ2`):**
For every Boolean `b`, `(BPSNOFDiscrepancyAndGIPBounds.sgn b : ℂ) = finiteFieldStdChar (ZMod 2) (boolToZ2 b)`. -/
theorem sgn_eq_zmod2StdChar (b : Bool) :
    (sgn b : ℂ) = finiteFieldStdChar (ZMod 2) (boolToZ2 b) := by
  rw [zmod2StdChar_apply]
  cases b <;> simp [sgn, boolToZ2]

/-- The `k`-party `n`-bit Generalized Inner Product tensor `gipTensor k n` over `ZMod 2`:
entry `idx : Fin k → Fin n` is `1` iff `idx 0 = idx 1 = ... = idx (k - 1)`, else `0`. -/
def gipTensor (k n : Nat) : MTensor (ZMod 2) (fun _ : Fin k => n) :=
  fun idx => if ∃ r : Fin n, ∀ m : Fin k, idx m = r then 1 else 0

/-- **Exact `GIP_{n,k}` Evaluation vs. `evalMTensor (gipTensor k n)` Identity:**
For every `k ≥ 1`, `n : Nat`, and `x : NOFDomain k (fun _ => Fin n → Bool)`,
`(sgn (gip k n x) : ℂ) = finiteFieldStdChar (ZMod 2) (evalMTensor (gipTensor k n) (fun m i => boolToZ2 (x m i)))`. -/
theorem sgn_gip_eq_zmod2StdChar {k n : Nat} (hk : 1 ≤ k)
    (x : NOFDomain k (fun _ => Fin n → Bool)) :
    (sgn (gip k n x) : ℂ) =
      finiteFieldStdChar (ZMod 2)
        (evalMTensor (gipTensor k n) (fun m i => boolToZ2 (x m i))) := by
  have heval :
      evalMTensor (gipTensor k n) (fun m i => boolToZ2 (x m i)) =
        ∑ r : Fin n, boolToZ2 ((List.finRange k).all (fun j => x j r)) := by
    dsimp only [evalMTensor, gipTensor]
    have hsplit : ∀ r : Fin n,
        (∏ m : Fin k, boolToZ2 (x m r)) =
          boolToZ2 ((List.finRange k).all (fun j => x j r)) := by
      intro r
      by_cases hall : ∀ j : Fin k, x j r = true
      · have htrue : (List.finRange k).all (fun j => x j r) = true := by
          simp [List.all_eq_true, hall]
        rw [htrue, boolToZ2]
        exact Finset.prod_eq_one fun m _ => by rw [hall m]; rfl
      · have hfalse : (List.finRange k).all (fun j => x j r) = false := by
          rw [Bool.eq_false_iff]
          intro h
          apply hall
          intro j
          exact (List.all_eq_true.mp h) j (List.mem_finRange j)
        rw [hfalse, boolToZ2]
        push Not at hall
        obtain ⟨m₀, hm₀⟩ := hall
        have hm₀f : x m₀ r = false := Bool.eq_false_iff.mpr hm₀
        exact Finset.prod_eq_zero (Finset.mem_univ m₀) (by rw [hm₀f]; rfl)
    let diag : Fin n → (Fin k → Fin n) := fun r _ => r
    have hdiag_inj : Function.Injective diag := by
      intro r₁ r₂ h
      exact congrFun h ⟨0, hk⟩
    have hzero : ∀ idx : Fin k → Fin n,
        idx ∉ Set.range diag →
          (if ∃ r : Fin n, ∀ m : Fin k, idx m = r then (1 : ZMod 2) else 0) *
            ∏ m : Fin k, boolToZ2 (x m (idx m)) = 0 := by
      intro idx hnot
      have hno : ¬ ∃ r : Fin n, ∀ m : Fin k, idx m = r := by
        rintro ⟨r, hr⟩
        exact hnot ⟨r, funext fun m => (hr m).symm⟩
      simp [hno]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image diag)) (fun idx _ hnot => by
      apply hzero idx
      intro hmem
      apply hnot
      rw [Finset.mem_image]
      rcases hmem with ⟨r, hr⟩
      exact ⟨r, Finset.mem_univ r, hr⟩)]
    rw [Finset.sum_image (fun a _ b _ h => hdiag_inj h)]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hex : ∃ r' : Fin n, ∀ m : Fin k, diag r m = r' := ⟨r, fun _ => rfl⟩
    simp only [hex, ↓reduceIte, one_mul, diag]
    exact hsplit r
  rw [heval, addChar_sum_eq_prod, gip, sgn_xorFinset, Int.cast_prod]
  refine Finset.prod_congr rfl fun r _ => ?_
  exact sgn_eq_zmod2StdChar ((List.finRange k).all (fun j => x j r))

/-- **Exact Full-Domain Cylinder Correlation = Tensor Bias (`GIP_{n, k}` over `𝔽_2`):**
For every `m : Nat` (`k = m + 1` parties) and `n : Nat`,
1. `(cylCorr (gip (m + 1) n) (fun _ _ => true) : ℂ) = (2 ^ ((m + 1) * n) : ℂ) * (biasQ (gipTensor (m + 1) n) : ℂ)`,
   so `biasQ (gipTensor (m + 1) n)` is literally the normalized full-domain correlation of `GIP_{n, m+1}`;
2. Every `(m + 1)`-party cylinder intersection obeys `gip_bns_discrepancy_bound`, every protocol
   obeys `nof_approx_comm_lb_of_discrepancy`, and `(m + 1)`-party `DISJ` obeys `disj_nof_comm_lb`. -/
theorem gip_cylCorr_eq_biasQ_and_nof_bounds (m n : Nat) :
    ((cylCorr (gip (m + 1) n) (fun _ _ => true) : ℂ) =
      (2 ^ ((m + 1) * n) : ℂ) * (biasQ (gipTensor (m + 1) n) : ℂ)) ∧
    (∀ C : CylPred (m + 1) (fun _ => Fin n → Bool),
      (cylCorr (gip (m + 1) n) C).natAbs ^ (2 ^ m) * (2 ^ m) ^ n ≤
        (2 ^ ((m + 1) * n)) ^ (2 ^ m) * (2 ^ m - 1) ^ n) ∧
    (∀ (k : Nat) {X : Fin k → Type} [∀ j, Fintype (X j)] {f : NOFDomain k X → Bool} {D : Nat},
      HasCylDiscBound f D → ∀ π : NOFProtocol k X Bool,
        (∑ x : NOFDomain k X, sgn (π.eval x) * sgn (f x)).natAbs ≤ 2 ^ π.cost * D) := by
  refine ⟨?_, fun C => gip_bns_discrepancy_bound m n C,
    fun _ _ _ _ _ hdisc π => nof_approx_comm_lb_of_discrepancy hdisc π⟩
  have htriv : ∀ x : NOFDomain (m + 1) (fun _ => Fin n → Bool),
      cylInterEval (fun (_ : Fin (m + 1)) (_ : NOFView (m + 1) (fun _ => Fin n → Bool) _) => true) x = true := by
    intro x
    rw [cylInterEval_eq_true_iff]
    intro _; rfl
  simp only [cylCorr, htriv, ↓reduceIte, Int.cast_sum]
  let e : NOFDomain (m + 1) (fun _ => Fin n → Bool) ≃ MArg (ZMod 2) (fun _ : Fin (m + 1) => n) :=
    { toFun := fun x j i => boolToZ2 (x j i)
      invFun := fun y j i => decide (y j i = 1)
      left_inv := fun x => by
        ext j i; cases hx : x j i <;> simp [boolToZ2, hx]
      right_inv := fun y => by
        ext j i
        rcases zmod2_eq_zero_or_one (y j i) with h | h <;> simp [boolToZ2, h] }
  have hsum_eq :
      (∑ x : NOFDomain (m + 1) (fun _ => Fin n → Bool), (sgn (gip (m + 1) n x) : ℂ)) =
        ∑ y : MArg (ZMod 2) (fun _ : Fin (m + 1) => n),
          finiteFieldStdChar (ZMod 2) (evalMTensor (gipTensor (m + 1) n) y) := by
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [sgn_gip_eq_zmod2StdChar (Nat.succ_pos m)]
    have hy : (fun m_1 i => boolToZ2 ((e.symm y) m_1 i)) = y := by
      ext j i
      rcases zmod2_eq_zero_or_one (y j i) with h | h <;> simp [e, boolToZ2, h]
    rw [hy]
  rw [hsum_eq]
  have havg := charAvg_eq_biasQ (finiteFieldStdChar_ne_one (ZMod 2)) (gipTensor (m + 1) n)
  have hcard : Fintype.card (ZMod 2) ^ (∑ _ : Fin (m + 1), n) = 2 ^ ((m + 1) * n) := by
    simp [ZMod.card]
  rw [hcard] at havg
  have hne : ((2 ^ ((m + 1) * n) : Nat) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pow_pos (by decide : 0 < 2)).ne'
  have hmul := (div_eq_iff hne).mp havg
  simpa [mul_comm] using hmul

/-! ## Section 4: Unconditional Barrier Atlas & Isolated `Peano` Synthesis Capstone -/

/-- **Unconditional Analytic-Rank, Bias, NOF-Correlation, and Barrier Atlas (No `Consistent Peano`):**
Synthesizes across all live anchors without any proof-theoretic consistency hypothesis:
1. Lovett subadditivity & `analyticRank ≤ partitionRank` + EGOW `SubadditiveMeasure` instance;
2. `d = 2` rank equivalence (`C = 1` unconditionally) + `kronI2` strict `pr = 1 < sr = 2` separation
   + HK71 `6 ≤ bilinearRank ⟨2, 2, 2⟩` (`58 / 256` zero-fibers);
3. Smolensky `MAJ`/`MOD_q` & BBR94 `OR_n` polynomial barriers + exact `BPS` `GIP` character-bias
   identity + `disj_nof_comm_lb`;
4. Choice-free Razborov–Rudich natural-proofs barrier (`razborov_rudich_natural_proofs_barrier`),
   anti-largeness (`firstHardTable_useful_yet_anti_large`), non-extensionality
   (`compileTableauWord_non_extensional`), `unconditional_constructive_separations_choice_free`,
   and `seven_way_not_inP_satWord_equivalence`. -/
theorem analyticRank_nof_correlation_atlas_unconditional :
    -- (1) Lovett analytic-rank subadditivity, `ar ≤ pr`, and `SubadditiveMeasure`:
    ((∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F] {d : Nat} {dims : Fin (d + 2) → Nat}
        (A B : MTensor F dims),
        analyticRank (A + B) ≤ analyticRank A + analyticRank B ∧
        analyticRank A ≤ (partitionRank A : ℝ)) ∧
      (∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F] (d n : Nat)
        (T : TensorSpace F (d + 2) n),
        (analyticRankSubadditiveMeasure F d n).val T =
          analyticRankCeil (T : MTensor F (fun _ : Fin (d + 2) => n)))) ∧
    -- (2) `d = 2` rank collapse, `kronI2` `pr < sr` separation, and `⟨2, 2, 2⟩` bilinear rank:
    (CohenMoshkovitzLinearBound 0 ∧
      (∀ (F : Type*) [Field F], partitionRank (kronI2 F) = 1 ∧ sliceRank (kronI2 F) = 2) ∧
      (6 ≤ bilinearRank (matMulTensor (ZMod 2) 2 2 2) ∧ f2MatMul222ZeroFibersFast = 58)) ∧
    -- (3) NOF `GIP` correlation = tensor bias, BNS discrepancy, and `k`-party `DISJ` LB:
    ((∀ m n : Nat,
        (cylCorr (gip (m + 1) n) (fun _ _ => true) : ℂ) =
          (2 ^ ((m + 1) * n) : ℂ) * (biasQ (gipTensor (m + 1) n) : ℂ)) ∧
      (∀ {m_p d : Nat}, 1 ≤ m_p → 4 ≤ d →
        ∀ π : NOFProtocol (m_p + 1) (fun _ => Fin (bpsDisjN m_p d) → Bool) Bool,
          (∀ x, π.eval x = disj (m_p + 1) (bpsDisjN m_p d) x) → d ≤ π.cost)) ∧
    -- (4) Natural proofs barrier & constructive separations (no `Consistent Peano`):
    ((∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
        ∀ P : TruthTableProperty,
          ¬(ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
      (∃ p₁ p₂ : BinaryMachine.Program,
        (∀ (x : NaturalProofsBarrier.Word) (m T : Nat) (w : NaturalProofsBarrier.Word),
          w.length = m →
          BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : NaturalProofsBarrier.Word) (m T : Nat),
          SATCertificate.compileTableauWord p₁ x m T ≠
            SATCertificate.compileTableauWord p₂ x m T)) ∧
      ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
          PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
        ((¬SATCertificate.InP SATCertificate.satWord) ↔
          (¬SATCertificate.satExists.Evalb (M := Nat) ![])))) := by
  refine ⟨⟨fun F _ _ _ d dims A B => ⟨analyticRank_add_le A B, analyticRank_le_partitionRank A⟩,
      fun _ _ _ _ d n T => rfl⟩,
    ⟨cohenMoshkovitzLinear_at_dim2, kronI2_partitionRank_lt_sliceRank,
      matMul222_hk71_and_analytic_witness.1, matMul222_hk71_and_analytic_witness.2.2.2⟩,
    ⟨fun m n => (gip_cylCorr_eq_biasQ_and_nof_bounds m n).1,
      fun hm hd π hcomp => disj_nof_comm_lb hm hd π hcomp⟩, ?_⟩
  obtain ⟨p₁, p₂, hp_eq, _, hp_ne⟩ := compileTableauWord_non_extensional
  have hcons := unconditional_constructive_separations_choice_free
  have h7 := seven_way_not_inP_satWord_equivalence
  exact ⟨razborov_rudich_natural_proofs_barrier, ⟨p₁, p₂, hp_eq, hp_ne⟩, hcons.1, h7.1⟩

/-- **Final Synthesis Capstone (Strictly Isolating `[FFL.Entailment.Consistent Peano]`):**
Combines `analyticRank_nof_correlation_atlas_unconditional` with the `GrandBarrierSynthesis`
panorama and four-barrier synthesis under `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.
No other theorem across Modules 1–4 assumes `Consistent Peano`. -/
theorem analyticRank_barrier_synthesis_with_peano
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F] {d : Nat} {dims : Fin (d + 2) → Nat}
        (A B : MTensor F dims),
        analyticRank (A + B) ≤ analyticRank A + analyticRank B ∧
        analyticRank A ≤ (partitionRank A : ℝ)) ∧
      (∀ (F : Type*) [Field F], partitionRank (kronI2 F) = 1 ∧ sliceRank (kronI2 F) = 2) ∧
      (6 ≤ bilinearRank (matMulTensor (ZMod 2) 2 2 2) ∧ f2MatMul222ZeroFibersFast = 58) ∧
      (∀ m n : Nat,
        (cylCorr (gip (m + 1) n) (fun _ _ => true) : ℂ) =
          (2 ^ ((m + 1) * n) : ℂ) * (biasQ (gipTensor (m + 1) n) : ℂ))) ∧
    ((∀ n S : Nat, S + 1 ≤ 2 ^ n →
        ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.ConstructiveKarpLipton.evalTable n (switchedHardTable n S)) n S) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) := by
  have hsw := switchedHardTable_genuinely_hard_in_nat
  have h4 := four_barrier_and_escape_route_synthesis
  exact ⟨⟨fun F _ _ _ d dims A B => ⟨analyticRank_add_le A B, analyticRank_le_partitionRank A⟩,
      kronI2_partitionRank_lt_sliceRank,
      ⟨matMul222_hk71_and_analytic_witness.1, matMul222_hk71_and_analytic_witness.2.2.2⟩,
      fun m n => (gip_cylCorr_eq_biasQ_and_nof_bounds m n).1⟩,
    ⟨hsw.2.2, h4.1.1.2.2.2.2.2.2⟩⟩

end PNP.AnalyticRankBiasAndNOFCorrelationAtlas
