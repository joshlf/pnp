/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
-/
import PNP.ZhukBulatovCSPDichotomyReduction
import PNP.FLMNVOrderingAndPebblingPCLB
import PNP.BCIPPebblingNSVsPCExponentialSep
import PNP.LRSSDPExtendedFormulationLB
import PNP.RobersonSeppeltLasserreTreewidthCore
import PNP.OneInThreeSATAllFieldLowerBounds

/-!
# Berkholz `SoS_{2d} ≥ PC_d(ℝ)`, `PC_ℝ ⋈ SA`, `pp`-`SoS` Lifting, & `CLRS '16` `LP-EF` Transfer

This module establishes the real-algebraic and extended-formulation pillars bridging algebraic proof
complexity, Sum-of-Squares, Sherali–Adams, and linear/semidefinite extended formulations:

1. **Real Sum-of-Squares (`RealSoSRefutation`) & Berkholz (2018) Simulation (`Section 1`):**
   - Defines static real Sum-of-Squares / Positivstellensatz refutations `RealSoSRefutation axioms`
     over `MvPolynomial (Fin n) ℝ` and proves unconditional soundness (`realSoS_sound`) together
     with the pure-square normalization `c • p^2 = (Real.sqrt c • p)^2` (`realSoSSqTerm_eq_sq`).
   - Proves **Berkholz (2018)** (`berkholz_sos_simulates_pc_real`,
     `doi:10.4230/LIPIcs.STACS.2018.11`): every degree-`d` `PCProof ℝ axioms` compiles
     constructively into a `RealSoSRefutation axioms` of degree `≤ 2 * d` and at most
     `π.steps.length` square terms via backward weight-pushing using
     `-(a p + b q)^2 = (a p - b q)^2 - 2 a^2 p^2 - 2 b^2 q^2` and
     `-(X_v q)^2 = ((1 - X_v) q)^2 - 2 q^2 (X_v^2 - X_v) - q^2`.
   - Proves `berkholz_sos_simulates_sa` (`SA_d ⊆ SoS_{2d}` via `sa_embeds_into_sos` and
     `berkholz_psatz_equiv` (`AlgNS_ℝ ⊆ RealSoS_d`, `PC_d(ℝ) ⊆ RealSoS_{2d}`)).

2. **General `pp`-Interpretation `SoS` Degree Lifting (`Section 2`):**
   - Proves `realSoS_subst_deg_le` and **`ppInterp_preserves_realSoS`** (Atserias–Ochremiak 2019,
     Section 8, `doi:10.1145/3265985`): arbitrary `PPInterpWitness B B'` witnesses lift
     degree-`d` `RealSoSRefutation (cspPolySys ℝ (ppInterpExpand I A) B)` refutations to
     degree `≤ max 1 σ'.maxArity * d + C` `RealSoSRefutation (cspPolySys ℝ A B')` refutations.

3. **`PC_ℝ ⋈ SA` Incomparability & Prime-Field / Composite-Modulus Separations (`Section 3`):**
   - Formalizes `pc_real_vs_sa_incomparability`:
     (i) `SA` exponentially beats `PC_ℝ` on `gtCNF n` (`SA` poly-size vs. `≥ 2 ^ (n - 1) + 1`
     `PC_ℝ` size via `gtCNF_dagRes_poly_ub` and `gtCNF_pc_exp_lb`);
     (ii) `PC_ℝ` and degree-`12` `RealSoS` exponentially beat `AlgNS_ℝ` on `pyrLiftCNF h` (`deg ≤ 6`
     `PC_ℝ` / `deg ≤ 12` `RealSoS` vs. `deg ≥ h` and `≥ 2 ^ ((h - 3) / 3)` `AlgNS_ℝ`);
     (iii) `LIN_2` / `LIN_3` / `LIN_6` and `1-in-3 SAT` yield `O(1)` `PC_{𝔽_p}` (and CRT `P`)
     vs. `Ω(n)` degree & `2 ^ Ω(n)` size in `SA` and `SoS`.

4. **Chan–Lee–Raghavendra–Steurer (2016) `SA → LP-EF` Transfer & `SDP-EF` / `Lasserre` Bridge
   (`Section 4`):**
   - Defines `JuntaLPEFRefutation d cnf`, proving `saProof_of_juntaLPEF` and
     `sa_pseudoExpectation_blocks_juntaLPEF`.
   - Packages `CLRS16LPCompression n D r` and proves `clrs16_sa_degree_to_lp_ef_size_lb`
     (`r ≥ n ^ (D / C)`), instantiating `clrs16_csp_sa_to_lp_ef_lb` across all non-Siggers
     cores (`threeSatStruct`, `oneInThreeStruct`, `nae3SatStruct`, `kColorStruct k hk`) and
     `lin6_8Struct`.
   - Synthesizes with `LRSSDPExtendedFormulationLB` (`NonnegFactorization`, `PSDFactorization`,
     `sepMat4_psd_rank_two_vs_nn_rank_ge_four`, `lrs15_expander_sdp_ef_lb`,
     `kmr17_pseudo_calibration_sdp_ef_lb`) and `RobersonSeppeltLasserreTreewidthCore`
     (`roberson_seppelt_sa3k_implies_lasserre_k`, `cfi_expander_linear_lasserre_lower_bound`).

## Prior Art & Attribution

Constructively complements `https://github.com/google-deepmind/formal-papers` (`PromiseCSP/*`,
`SchaeferPolymorphismHolant/*`, `MaltsevCompleteness.lean`),
`https://github.com/cslib-community/cslib-frontier` (`ExtendedFormulation.lean`,
`QuantumPinsker.lean`), and `raresbuhai/sos-lean`, building on `PNP.ZhukBulatovCSPDichotomyReduction`,
`PNP.FLMNVOrderingAndPebblingPCLB`, `PNP.BCIPPebblingNSVsPCExponentialSep`,
`PNP.LRSSDPExtendedFormulationLB`, `PNP.RobersonSeppeltLasserreTreewidthCore`, and
`PNP.OneInThreeSATAllFieldLowerBounds`.

## References

- Christoph Berkholz (2018), *The Relation Between Polynomial Calculus, Sherali–Adams, and Sum-of-Squares
  Proofs*, STACS 2018, LIPIcs 96:11:1–11:14, `doi:10.4230/LIPIcs.STACS.2018.11`.
- Siu On Chan, James R. Lee, Prasad Raghavendra, and David Steurer (2016), *Approximate Constraint
  Satisfaction Requires Large LP Relaxations*, J. ACM 63(4):34:1–34:22, `doi:10.1145/2811255`.
- Albert Atserias and Joanna Ochremiak (2019), *Proof Complexity Meets Algebra*, ACM Trans. Comput.
  Logic 20(1):Article 1, `doi:10.1145/3265985`.
- James R. Lee, Prasad Raghavendra, and David Steurer (2015), *STOC '15*;
  Pravesh K. Kothari, Raghu Meka, and Prasad Raghavendra (2017), *STOC '17*,
  `doi:10.1145/3055399.3055438`;
  David E. Roberson and Tim Seppelt (2024), *TheoretiCS* 3:20, `doi:10.46298/theoretics.24.20`.
-/

set_option autoImplicit false

namespace PNP.BerkholzPCSoSSASeparationCore

open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.SheraliAdamsCore hiding litPoly clausePoly
open PNP.SumOfSquaresCoreAndDuality
open PNP.AlgebraicProofCore
open PNP.AtseriasOchremiakCSPReductionCore
open PNP.AtseriasOchremiakProofSimulations
open PNP.AtseriasOchremiakCSPLowerBounds
open PNP.SiggersAndAbsorbingSubalgebrasCore
open PNP.ZhukBulatovCSPDichotomyReduction
open PNP.GraphOrderingPrincipleCore
open PNP.OrderingPrincipleSeparation
open PNP.TreeCPDensityCore (tri)
open PNP.CSPProofComplexityCore
open PNP.BCIPPebblingNSVsPCExponentialSep
open PNP.FLMNVOrderingAndPebblingPCLB
open PNP.MaltsevLinearCSPSeparationsCore
open PNP.MaltsevLinearCSPLowerBounds
open PNP.OneInThreeSATAllFieldLowerBounds
open PNP.LRSSDPExtendedFormulationLB
open PNP.BijectivePebbleGameAndCountingLogicCore
open PNP.RobersonSeppeltLasserreTreewidthCore
open PNP.AtseriasManevaCFISheraliAdamsLowerBound

/-! ## Section 1: Real Sum-of-Squares (`RealSoSRefutation`), Berkholz (2018), & `SA_d` Embedding -/

/-- A weighted square term `coeff • poly^2` (`0 ≤ coeff`) in a real Sum-of-Squares proof. -/
structure RealSoSSqTerm (n : Nat) where
  -- Nonnegative scalar weight.
  coeff : ℝ
  -- Proof of nonnegativity `0 ≤ coeff`.
  coeff_nonneg : 0 ≤ coeff
  -- Polynomial factor `poly`.
  poly : MvPolynomial (Fin n) ℝ

/-- Every weighted square `t.coeff • t.poly ^ 2` equals a pure square
`(MvPolynomial.C (Real.sqrt t.coeff) * t.poly) ^ 2` over `ℝ`. -/
theorem realSoSSqTerm_eq_sq {n : Nat} (t : RealSoSSqTerm n) :
    t.coeff • (t.poly ^ 2) = (MvPolynomial.C (Real.sqrt t.coeff) * t.poly) ^ 2 := by
  rw [mul_pow, ← map_pow, Real.sq_sqrt t.coeff_nonneg, Algebra.smul_def, MvPolynomial.algebraMap_eq]

/-- Static real Sum-of-Squares / Positivstellensatz refutation of polynomial equations
`axioms = 0` over `{0, 1}^n`: exhibits weighted squares, constraint multiples, and Boolean ideal
multiples summing identically to `-1` in `MvPolynomial (Fin n) ℝ`. -/
structure RealSoSRefutation {n : Nat} (axioms : List (MvPolynomial (Fin n) ℝ)) where
  -- Sum-of-squares terms `coeff_k • poly_k^2`.
  sqTerms : List (RealSoSSqTerm n)
  -- Constraint polynomial ideal terms `(j, mult)` representing `mult * axioms.getD j 0`.
  axTerms : List (Nat × MvPolynomial (Fin n) ℝ)
  -- Index validity for `axTerms`.
  axValid : ∀ t ∈ axTerms, t.1 < axioms.length
  -- Boolean ideal terms `(i, mult)` representing `mult * (X i ^ 2 - X i)`.
  boolTerms : List (Fin n × MvPolynomial (Fin n) ℝ)
  -- Static Positivstellensatz identity `∑ squares + ∑ axTerms + ∑ boolTerms = -1`.
  sum_eq_neg_one :
    (sqTerms.map fun t => t.coeff • (t.poly ^ 2)).sum +
    (axTerms.map fun t => t.2 * axioms.getD t.1 0).sum +
    (boolTerms.map fun t => t.2 * (MvPolynomial.X t.1 ^ 2 - MvPolynomial.X t.1)).sum = -1

/-- Combined Sum-of-Squares / Positivstellensatz degree of `RealSoSRefutation`. -/
noncomputable def RealSoSRefutation.deg {n : Nat} {axioms : List (MvPolynomial (Fin n) ℝ)}
    (π : RealSoSRefutation axioms) : Nat :=
  max
    ((π.sqTerms.map fun t => 2 * polyDeg t.poly).foldl max 0)
    (max
      ((π.axTerms.map fun t => polyDeg t.2 + polyDeg (axioms.getD t.1 0)).foldl max 0)
      ((π.boolTerms.map fun t => polyDeg t.2 + 2).foldl max 0))

private theorem list_foldl_max_le {α : Type} (xs : List α) (f : α → Nat) (B : Nat) :
    (xs.map f).foldl max 0 ≤ B ↔ ∀ x ∈ xs, f x ≤ B := by
  suffices h : ∀ (init : Nat),
      (xs.map f).foldl max init ≤ B ↔ init ≤ B ∧ ∀ x ∈ xs, f x ≤ B by
    simpa [Nat.zero_le] using h 0
  induction xs with
  | nil => intro init; simp
  | cons x rest ih =>
      intro init
      simp only [List.map_cons, List.foldl_cons, List.mem_cons, forall_eq_or_imp]
      rw [ih (max init (f x)), Nat.max_le]
      tauto

private theorem realSoS_deg_le_iff {n : Nat} {axioms : List (MvPolynomial (Fin n) ℝ)}
    (π : RealSoSRefutation axioms) (B : Nat) :
    π.deg ≤ B ↔
      (∀ t ∈ π.sqTerms, 2 * polyDeg t.poly ≤ B) ∧
      (∀ t ∈ π.axTerms, polyDeg t.2 + polyDeg (axioms.getD t.1 0) ≤ B) ∧
      (∀ t ∈ π.boolTerms, polyDeg t.2 + 2 ≤ B) := by
  dsimp only [RealSoSRefutation.deg]
  rw [Nat.max_le, Nat.max_le, list_foldl_max_le, list_foldl_max_le, list_foldl_max_le]

/-- Unconditional soundness of `RealSoSRefutation`: no `{0, 1}^n` real point simultaneously
annihilates every `f ∈ axioms` and `x i ^ 2 - x i`. -/
theorem realSoS_sound {n : Nat} {axioms : List (MvPolynomial (Fin n) ℝ)}
    (π : RealSoSRefutation axioms) (x : Fin n → ℝ)
    (hax : ∀ f ∈ axioms, MvPolynomial.eval x f = 0)
    (hbool : ∀ i : Fin n, x i ^ 2 - x i = 0) : False := by
  have hev := congrArg (MvPolynomial.eval x) π.sum_eq_neg_one
  rw [map_add, map_add, map_neg, map_one] at hev
  have hsq_nn : 0 ≤ MvPolynomial.eval x (π.sqTerms.map fun t => t.coeff • (t.poly ^ 2)).sum := by
    induction π.sqTerms with
    | nil => simp
    | cons t rest ih =>
        rw [List.map_cons, List.sum_cons, map_add]
        refine add_nonneg ?_ ih
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, map_pow, MvPolynomial.eval_C]
        exact mul_nonneg t.coeff_nonneg (sq_nonneg _)
  have hax_z : MvPolynomial.eval x (π.axTerms.map fun t => t.2 * axioms.getD t.1 0).sum = 0 := by
    suffices hgo : ∀ ts : List (Nat × MvPolynomial (Fin n) ℝ),
        (∀ t ∈ ts, t.1 < axioms.length) →
        MvPolynomial.eval x (ts.map fun t => t.2 * axioms.getD t.1 0).sum = 0 from
      hgo π.axTerms π.axValid
    intro ts hts
    induction ts with
    | nil => simp
    | cons t rest ih =>
        simp only [List.map_cons, List.sum_cons, map_add, map_mul]
        have hlt := hts t List.mem_cons_self
        have hmem : axioms.getD t.1 0 ∈ axioms := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          exact List.getElem_mem hlt
        rw [hax _ hmem, mul_zero, zero_add]
        exact ih fun u hu => hts u (List.mem_cons_of_mem _ hu)
  have hbool_z : MvPolynomial.eval x
      (π.boolTerms.map fun t => t.2 * (MvPolynomial.X t.1 ^ 2 - MvPolynomial.X t.1)).sum = 0 := by
    induction π.boolTerms with
    | nil => simp
    | cons t rest ih =>
        simp only [List.map_cons, List.sum_cons, map_add, map_mul, map_sub, map_pow,
          MvPolynomial.eval_X, hbool t.1, mul_zero, zero_add, ih]
  rw [hax_z, hbool_z, add_zero, add_zero] at hev
  linarith

private theorem polyDeg_add_le' {R : Type} [CommRing R] {n : Nat}
    (p q : MvPolynomial (Fin n) R) : polyDeg (p + q) ≤ max (polyDeg p) (polyDeg q) :=
  MvPolynomial.totalDegree_add p q

private theorem polyDeg_sub_le' {R : Type} [CommRing R] {n : Nat}
    (p q : MvPolynomial (Fin n) R) : polyDeg (p - q) ≤ max (polyDeg p) (polyDeg q) := by
  rw [sub_eq_add_neg]
  simpa [polyDeg_neg] using polyDeg_add_le' p (-q)

private theorem polyDeg_mul_le' {R : Type} [CommRing R] {n : Nat}
    (p q : MvPolynomial (Fin n) R) : polyDeg (p * q) ≤ polyDeg p + polyDeg q :=
  MvPolynomial.totalDegree_mul p q

private theorem polyDeg_smul_le' {R : Type} [CommRing R] {n : Nat}
    (a : R) (p : MvPolynomial (Fin n) R) : polyDeg (a • p) ≤ polyDeg p :=
  MvPolynomial.totalDegree_smul_le a p

private theorem polyDeg_X_mul_eq {n : Nat} (v : Fin n) (p : MvPolynomial (Fin n) ℝ)
    (hp : p ≠ 0) : polyDeg (MvPolynomial.X v * p) = 1 + polyDeg p := by
  apply le_antisymm
  · exact le_trans (polyDeg_mul_le' _ _) (Nat.add_le_add_right (polyDeg_X_le v) _)
  · have hsupp : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
    obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_mem_eq_sup p.support hsupp (fun s => s.sum fun _ e => e)
    have hcoeff : p.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm_mem
    let m' : Fin n →₀ Nat := Finsupp.single v 1 + m
    have hm'_coeff : (MvPolynomial.X v * p).coeff m' = p.coeff m := by
      rw [← pow_one (MvPolynomial.X v), MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.coeff_monomial_mul]
      simp
    have hm'_mem : m' ∈ (MvPolynomial.X v * p).support :=
      MvPolynomial.mem_support_iff.mpr (by rw [hm'_coeff]; exact hcoeff)
    have hle := Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ e => e) hm'_mem
    have hsum : m'.sum (fun _ e => e) = 1 + m.sum (fun _ e => e) := by
      dsimp only [m']
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
    change polyDeg p = m.sum (fun _ e => e) at hm_max
    change m'.sum (fun _ e => e) ≤ polyDeg (MvPolynomial.X v * p) at hle
    omega

private theorem pcLinesAux_append {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (acc : List (MvPolynomial (Fin n) R))
    (s₁ s₂ : List (PCStep R n)) :
    pcLinesAux axioms acc (s₁ ++ s₂) = pcLinesAux axioms (pcLinesAux axioms acc s₁) s₂ := by
  induction s₁ generalizing acc with
  | nil => rfl
  | cons s rest ih => exact ih _

private theorem pcLinesAux_length {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (acc : List (MvPolynomial (Fin n) R))
    (steps : List (PCStep R n)) :
    (pcLinesAux axioms acc steps).length = acc.length + steps.length := by
  induction steps generalizing acc with
  | nil => simp [pcLinesAux]
  | cons s rest ih =>
      simp only [pcLinesAux, ih, List.length_append, List.length_cons, List.length_nil]
      omega

private theorem pcLinesAux_prefix {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (acc : List (MvPolynomial (Fin n) R))
    (steps : List (PCStep R n)) (k : Nat) (hk : k ≤ steps.length) :
    (pcLinesAux axioms acc steps).take (acc.length + k) =
      pcLinesAux axioms acc (steps.take k) := by
  induction steps generalizing acc k with
  | nil =>
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0
      simp only [List.take_nil, pcLinesAux]
      exact List.take_length
  | cons s rest ih =>
      cases k with
      | zero =>
          simp only [List.take_zero, pcLinesAux, Nat.add_zero]
          have hpre : pcLinesAux axioms (acc ++ [pcEvalStep axioms acc s]) rest =
              (acc ++ [pcEvalStep axioms acc s]) ++
                (pcLinesAux axioms (acc ++ [pcEvalStep axioms acc s]) rest).drop
                  (acc.length + 1) := by
            have hgo : ∀ (ss : List (PCStep R n)) (base : List (MvPolynomial (Fin n) R)),
                ∃ tail, pcLinesAux axioms base ss = base ++ tail := by
              intro ss; induction ss with
              | nil => intro base; exact ⟨[], by simp [pcLinesAux]⟩
              | cons t ts ih2 =>
                  intro base
                  obtain ⟨tail, ht⟩ := ih2 (base ++ [pcEvalStep axioms base t])
                  exact ⟨[pcEvalStep axioms base t] ++ tail, by
                    simp only [pcLinesAux, ht, List.append_assoc]⟩
            obtain ⟨tail, ht⟩ := hgo rest (acc ++ [pcEvalStep axioms acc s])
            rw [ht, List.drop_left' (by simp)]
          rw [hpre, List.append_assoc, List.take_left' rfl]
      | succ k' =>
          simp only [List.take_succ_cons, pcLinesAux]
          have ih' := ih (acc ++ [pcEvalStep axioms acc s]) k' (Nat.succ_le_succ_iff.mp hk)
          simp only [List.length_append, List.length_singleton] at ih'
          simpa [Nat.add_assoc, Nat.add_comm 1 k'] using ih'

private theorem pcLines_take_step {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (steps : List (PCStep R n))
    (k : Nat) (hk : k < steps.length) :
    (pcLines axioms steps).getD k 0 =
      pcEvalStep axioms ((pcLines axioms steps).take k) (steps[k]'hk) := by
  have hsplit : steps = steps.take k ++ steps[k] :: steps.drop (k + 1) := by
    have h1 := List.take_append_drop k steps
    have h2 : steps.drop k = steps[k] :: steps.drop (k + 1) := List.drop_eq_getElem_cons hk
    rw [h2] at h1
    exact h1.symm
  conv_lhs => dsimp only [pcLines]; rw [hsplit, pcLinesAux_append, pcLinesAux]
  have hpre : pcLinesAux axioms [] (steps.take k) = (pcLines axioms steps).take k := by
    simpa [pcLines] using (pcLinesAux_prefix axioms [] steps k (Nat.le_of_lt hk)).symm
  have hlen : (pcLinesAux axioms [] (steps.take k)).length = k := by
    rw [pcLinesAux_length, List.length_nil, Nat.zero_add, List.length_take_of_le (Nat.le_of_lt hk)]
  have htail : ∀ (ss : List (PCStep R n)) (base : List (MvPolynomial (Fin n) R)),
      ∃ tail, pcLinesAux axioms base ss = base ++ tail := by
    intro ss; induction ss with
    | nil => intro base; exact ⟨[], by simp [pcLinesAux]⟩
    | cons t ts ih2 =>
        intro base
        obtain ⟨tail, ht⟩ := ih2 (base ++ [pcEvalStep axioms base t])
        exact ⟨[pcEvalStep axioms base t] ++ tail, by simp only [pcLinesAux, ht, List.append_assoc]⟩
  obtain ⟨tail, hteq⟩ := htail (steps.drop (k + 1))
    (pcLinesAux axioms [] (steps.take k) ++
      [pcEvalStep axioms (pcLinesAux axioms [] (steps.take k)) steps[k]])
  rw [hteq, List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [hlen]), hlen, Nat.sub_self]
  simp [hpre]

private theorem list_getD_take_eq {α : Type} [Inhabited α] (l : List α) (k idx : Nat) :
    (l.take k).getD idx default = if idx < k then l.getD idx default else default := by
  by_cases hlt : idx < k
  · simp only [hlt, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hlt]
  · have hge : k ≤ idx := Nat.le_of_not_lt hlt
    simp only [hlt, ↓reduceIte, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (le_trans (List.length_take_le k l) hge), Option.getD_none]

private theorem pcProof_line_deg_le {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : PCProof R axioms) (k : Nat) :
    polyDeg ((pcLines axioms π.steps).getD k 0) ≤ π.deg := by
  by_cases hk : k < (pcLines axioms π.steps).length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact (list_foldl_max_le (pcLines axioms π.steps) polyDeg π.deg).mp (le_refl π.deg) _
      (List.getElem_mem hk)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hk), Option.getD_none]
    simp [polyDeg]

private theorem list_sum_range_succ {R : Type} [CommRing R] (f : Nat → R) (k : Nat) :
    ((List.range (k + 1)).map f).sum = ((List.range k).map f).sum + f k := by
  rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]

private theorem list_sum_range_add {R : Type} [CommRing R] (f g : Nat → R) (k : Nat) :
    ((List.range k).map fun t => f t + g t).sum =
      ((List.range k).map f).sum + ((List.range k).map g).sum := by
  induction k with
  | zero => simp
  | succ m ihm =>
      rw [list_sum_range_succ, list_sum_range_succ, list_sum_range_succ, ihm,
        add_add_add_comm]

private theorem list_sum_range_congr_update {R : Type} [CommRing R]
    (f g : Nat → R) (k : Nat) (hfg : ∀ t, t < k → f t = g t) :
    ((List.range k).map f).sum = ((List.range k).map g).sum := by
  congr 1
  exact List.map_congr_left fun t ht => hfg t (List.mem_range.mp ht)

/-- **Berkholz (2018) Simulation (`berkholz_sos_simulates_pc_real`):**
every Polynomial Calculus refutation `π : PCProof ℝ axioms` of degree `d` compiles constructively
into a static real Sum-of-Squares refutation `π' : RealSoSRefutation axioms` of degree `≤ 2 * d`
and at most `π.steps.length` square terms (`SoS_{2d} ≥ PC_d(ℝ)`). -/
theorem berkholz_sos_simulates_pc_real {n : Nat}
    {axioms : List (MvPolynomial (Fin n) ℝ)} (π : PCProof ℝ axioms) :
    ∃ π' : RealSoSRefutation axioms,
      π'.deg ≤ 2 * π.deg ∧ π'.sqTerms.length ≤ π.steps.length := by
  let L := pcLines axioms π.steps
  have hL_len : L.length = π.steps.length := by
    dsimp only [L, pcLines]; rw [pcLinesAux_length, List.length_nil, Nat.zero_add]
  have hlast_pos : 0 < L.length := by
    cases hL : L with
    | nil => have h1 := π.last_one; change L.getLast? = some 1 at h1; rw [hL] at h1; cases h1
    | cons _ _ => simp
  have hlast_one : L.getD (L.length - 1) 0 = 1 := by
    have h1 := π.last_one
    change L.getLast? = some 1 at h1
    cases hL : L with
    | nil => rw [hL] at h1; cases h1
    | cons a rest =>
        have hne : a :: rest ≠ [] := List.cons_ne_nil _ _
        rw [hL] at h1
        rw [List.getLast?_eq_some_getLast hne] at h1
        injection h1 with hl
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
          ← List.getLast_eq_getElem hne, hl]
  let rec loop : (k : Nat) → k ≤ L.length →
      (w : Nat → ℝ) → (∀ t, 0 ≤ w t) →
      (sq : List (RealSoSSqTerm n)) →
      (ax : List (Nat × MvPolynomial (Fin n) ℝ)) →
      (∀ t ∈ ax, t.1 < axioms.length) →
      (bo : List (Fin n × MvPolynomial (Fin n) ℝ)) →
      (∀ t ∈ sq, 2 * polyDeg t.poly ≤ 2 * π.deg) →
      (∀ t ∈ ax, polyDeg t.2 + polyDeg (axioms.getD t.1 0) ≤ 2 * π.deg) →
      (∀ t ∈ bo, polyDeg t.2 + 2 ≤ 2 * π.deg) →
      sq.length + k ≤ π.steps.length →
      (-((List.range k).map fun t => w t • (L.getD t 0 ^ 2)).sum +
        (sq.map fun t => t.coeff • (t.poly ^ 2)).sum +
        (ax.map fun t => t.2 * axioms.getD t.1 0).sum +
        (bo.map fun t => t.2 * (MvPolynomial.X t.1 ^ 2 - MvPolynomial.X t.1)).sum = -1) →
      ∃ π' : RealSoSRefutation axioms, π'.deg ≤ 2 * π.deg ∧ π'.sqTerms.length ≤ π.steps.length
    | 0, _, w, hw, sq, ax, haxV, bo, hsqD, haxD, hboD, hlen, hsum => by
        simp only [List.range_zero, List.map_nil, List.sum_nil, neg_zero, zero_add] at hsum
        refine ⟨⟨sq, ax, haxV, bo, hsum⟩, ?_, by omega⟩
        exact (realSoS_deg_le_iff _ _).mpr ⟨hsqD, haxD, hboD⟩
    | k + 1, hk, w, hw, sq, ax, haxV, bo, hsqD, haxD, hboD, hlen, hsum => by
        have hk_lt : k < π.steps.length := by omega
        have hstep := pcLines_take_step axioms π.steps k hk_lt
        change L.getD k 0 = pcEvalStep axioms (L.take k) (π.steps[k]'hk_lt) at hstep
        have hp_deg : polyDeg (L.getD k 0) ≤ π.deg := pcProof_line_deg_le π k
        have hsum_k : ((List.range (k + 1)).map fun t => w t • (L.getD t 0 ^ 2)).sum =
            ((List.range k).map fun t => w t • (L.getD t 0 ^ 2)).sum +
              w k • (L.getD k 0 ^ 2) :=
          list_sum_range_succ _ k
        rw [hsum_k] at hsum
        cases hst : π.steps[k] with
        | axiomStep j =>
            rw [hst] at hstep
            dsimp only [pcEvalStep] at hstep
            by_cases hj : j < axioms.length
            · let newTerm : Nat × MvPolynomial (Fin n) ℝ := (j, -(w k • L.getD k 0))
              have haxV' : ∀ t ∈ newTerm :: ax, t.1 < axioms.length := fun t ht => by
                rcases List.mem_cons.mp ht with rfl | ht'; exact hj; exact haxV t ht'
              have haxD' : ∀ t ∈ newTerm :: ax,
                  polyDeg t.2 + polyDeg (axioms.getD t.1 0) ≤ 2 * π.deg := fun t ht => by
                rcases List.mem_cons.mp ht with rfl | ht'
                · dsimp only [newTerm]
                  rw [polyDeg_neg]
                  have h1 : polyDeg (w k • L.getD k 0) ≤ π.deg :=
                    le_trans (polyDeg_smul_le' _ _) hp_deg
                  have h2 : polyDeg (axioms.getD j 0) = polyDeg (L.getD k 0) := by rw [← hstep]
                  omega
                · exact haxD t ht'
              have hsum' : -((List.range k).map fun t => w t • (L.getD t 0 ^ 2)).sum +
                  (sq.map fun t => t.coeff • (t.poly ^ 2)).sum +
                  ((newTerm :: ax).map fun t => t.2 * axioms.getD t.1 0).sum +
                  (bo.map fun t => t.2 * (MvPolynomial.X t.1 ^ 2 - MvPolynomial.X t.1)).sum = -1 := by
                simp only [List.map_cons, List.sum_cons, newTerm]
                have hid : (-(w k • L.getD k 0)) * axioms.getD j 0 = -(w k • (L.getD k 0 ^ 2)) := by
                  rw [← hstep, neg_mul, smul_mul_assoc, _root_.sq]
                rw [hid]
                linear_combination hsum
              exact loop k (Nat.le_of_succ_le hk) w hw sq (newTerm :: ax) haxV' bo hsqD haxD' hboD
                (by omega) hsum'
            · have hax_z : axioms.getD j 0 = 0 := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj),
                  Option.getD_none]
              rw [hax_z] at hstep
              rw [hstep, zero_pow (by decide : 2 ≠ 0), smul_zero, add_zero] at hsum
              exact loop k (Nat.le_of_succ_le hk) w hw sq ax haxV bo hsqD haxD hboD (by omega) hsum
        | boolStep i =>
            rw [hst] at hstep
            dsimp only [pcEvalStep] at hstep
            let newBool : Fin n × MvPolynomial (Fin n) ℝ := (i, -(w k • L.getD k 0))
            have hboD' : ∀ t ∈ newBool :: bo, polyDeg t.2 + 2 ≤ 2 * π.deg := fun t ht => by
              rcases List.mem_cons.mp ht with rfl | ht'
              · dsimp only [newBool]
                rw [polyDeg_neg]
                have h1 : polyDeg (w k • L.getD k 0) ≤ π.deg :=
                  le_trans (polyDeg_smul_le' _ _) hp_deg
                have h2 : 2 ≤ polyDeg (L.getD k 0) := by
                  rw [hstep]
                  have hX2 : (MvPolynomial.X i ^ 2 : MvPolynomial (Fin n) ℝ) =
                      MvPolynomial.monomial (Finsupp.single i 2) 1 := by
                    rw [MvPolynomial.X_pow_eq_monomial]
                  have hX1 : (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) =
                      MvPolynomial.monomial (Finsupp.single i 1) 1 := by
                    rw [← pow_one (MvPolynomial.X i), MvPolynomial.X_pow_eq_monomial]
                  have hns : (Finsupp.single i 1 : Fin n →₀ Nat) ≠ Finsupp.single i 2 := by
                    intro h
                    have := congrArg (fun f : Fin n →₀ Nat => f i) h
                    simp at this
                  have hne : (MvPolynomial.X i ^ 2 - MvPolynomial.X i :
                      MvPolynomial (Fin n) ℝ).coeff (Finsupp.single i 2) = 1 := by
                    rw [MvPolynomial.coeff_sub, hX2, hX1, MvPolynomial.coeff_monomial,
                      MvPolynomial.coeff_monomial]
                    simp only [↓reduceIte, hns, sub_zero]
                  have hmem : Finsupp.single i 2 ∈ (MvPolynomial.X i ^ 2 - MvPolynomial.X i :
                      MvPolynomial (Fin n) ℝ).support :=
                    MvPolynomial.mem_support_iff.mpr (by rw [hne]; norm_num)
                  have hle := Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ e => e) hmem
                  dsimp only [polyDeg] at hle ⊢
                  rwa [Finsupp.sum_single_index rfl] at hle
                omega
              · exact hboD t ht'
            have hsum' : -((List.range k).map fun t => w t • (L.getD t 0 ^ 2)).sum +
                (sq.map fun t => t.coeff • (t.poly ^ 2)).sum +
                (ax.map fun t => t.2 * axioms.getD t.1 0).sum +
                ((newBool :: bo).map fun t =>
                  t.2 * (MvPolynomial.X t.1 ^ 2 - MvPolynomial.X t.1)).sum = -1 := by
              simp only [List.map_cons, List.sum_cons, newBool]
              have hid : (-(w k • L.getD k 0)) * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) =
                  -(w k • (L.getD k 0 ^ 2)) := by
                rw [← hstep, neg_mul, smul_mul_assoc, _root_.sq]
              rw [hid]
              linear_combination hsum
            exact loop k (Nat.le_of_succ_le hk) w hw sq ax haxV (newBool :: bo) hsqD haxD hboD'
              (by omega) hsum'
        | lincomb a idx₁ b idx₂ =>
            rw [hst] at hstep
            dsimp only [pcEvalStep] at hstep
            let q₁ := (L.take k).getD idx₁ 0
            let q₂ := (L.take k).getD idx₂ 0
            have hq₁_eq : q₁ = if idx₁ < k then L.getD idx₁ 0 else 0 := list_getD_take_eq L k idx₁
            have hq₂_eq : q₂ = if idx₂ < k then L.getD idx₂ 0 else 0 := list_getD_take_eq L k idx₂
            have hq₁_deg : polyDeg q₁ ≤ π.deg := by
              rw [hq₁_eq]
              by_cases h1 : idx₁ < k
              · simp only [h1, ↓reduceIte]; exact pcProof_line_deg_le π idx₁
              · simp [h1, polyDeg]
            have hq₂_deg : polyDeg q₂ ≤ π.deg := by
              rw [hq₂_eq]
              by_cases h2 : idx₂ < k
              · simp only [h2, ↓reduceIte]; exact pcProof_line_deg_le π idx₂
              · simp [h2, polyDeg]
            let newSq : RealSoSSqTerm n := ⟨w k, hw k, a • q₁ - b • q₂⟩
            have hsqD' : ∀ t ∈ newSq :: sq, 2 * polyDeg t.poly ≤ 2 * π.deg := fun t ht => by
              rcases List.mem_cons.mp ht with rfl | ht'
              · dsimp only [newSq]
                have hd : polyDeg (a • q₁ - b • q₂) ≤ π.deg :=
                  le_trans (polyDeg_sub_le' _ _)
                    (max_le (le_trans (polyDeg_smul_le' _ _) hq₁_deg)
                      (le_trans (polyDeg_smul_le' _ _) hq₂_deg))
                omega
              · exact hsqD t ht'
            let w' : Nat → ℝ := fun t =>
              w t + (if t = idx₁ then 2 * w k * a ^ 2 else 0) +
                (if t = idx₂ then 2 * w k * b ^ 2 else 0)
            have hw' : ∀ t, 0 ≤ w' t := fun t => by
              dsimp only [w']
              refine add_nonneg (add_nonneg (hw t) ?_) ?_
              · split_ifs; exact mul_nonneg (mul_nonneg (by norm_num) (hw k)) (sq_nonneg a); exact le_rfl
              · split_ifs; exact mul_nonneg (mul_nonneg (by norm_num) (hw k)) (sq_nonneg b); exact le_rfl
            have hsum_w' : ((List.range k).map fun t => w' t • (L.getD t 0 ^ 2)).sum =
                ((List.range k).map fun t => w t • (L.getD t 0 ^ 2)).sum +
                  (2 * w k * a ^ 2) • (q₁ ^ 2) + (2 * w k * b ^ 2) • (q₂ ^ 2) := by
              have hsplit_idx : ∀ (idx : Nat) (c : ℝ) (q : MvPolynomial (Fin n) ℝ),
                  (q = if idx < k then L.getD idx 0 else 0) →
                  ((List.range k).map fun t => (if t = idx then c else 0) • (L.getD t 0 ^ 2)).sum =
                    c • (q ^ 2) := by
                intro idx c q hq
                rw [hq]
                have hgo : ∀ m : Nat, ((List.range m).map fun t =>
                    (if t = idx then c else 0) • (L.getD t 0 ^ 2)).sum =
                    c • ((if idx < m then L.getD idx 0 else 0) ^ 2) := fun m => by
                  induction m with
                  | zero => simp
                  | succ m ihm =>
                      rw [list_sum_range_succ, ihm]
                      by_cases hm : idx = m
                      · subst hm; simp
                      · by_cases hlt : idx < m
                        · have hlt' : idx < m + 1 := Nat.lt_succ_of_lt hlt
                          have hne : m ≠ idx := fun h => hm h.symm
                          simp [hlt, hlt', hne]
                        · have hlt' : ¬ (idx < m + 1) := by omega
                          have hne : m ≠ idx := fun h => hm h.symm
                          simp [hlt, hlt', hne]
                exact hgo k
              have hrew : ((List.range k).map fun t => w' t • (L.getD t 0 ^ 2)).sum =
                  ((List.range k).map fun t => (w t • (L.getD t 0 ^ 2) +
                    (if t = idx₁ then 2 * w k * a ^ 2 else 0) • (L.getD t 0 ^ 2)) +
                    (if t = idx₂ then 2 * w k * b ^ 2 else 0) • (L.getD t 0 ^ 2)).sum := by
                congr 1; refine List.map_congr_left fun t _ => ?_
                dsimp only [w']; simp [add_smul]
              rw [hrew, list_sum_range_add, list_sum_range_add,
                hsplit_idx idx₁ (2 * w k * a ^ 2) q₁ hq₁_eq,
                hsplit_idx idx₂ (2 * w k * b ^ 2) q₂ hq₂_eq]
            have hsum' : -((List.range k).map fun t => w' t • (L.getD t 0 ^ 2)).sum +
                ((newSq :: sq).map fun t => t.coeff • (t.poly ^ 2)).sum +
                (ax.map fun t => t.2 * axioms.getD t.1 0).sum +
                (bo.map fun t => t.2 * (MvPolynomial.X t.1 ^ 2 - MvPolynomial.X t.1)).sum = -1 := by
              rw [hsum_w']
              simp only [List.map_cons, List.sum_cons, newSq]
              have hid : -(w k • ((a • q₁ - b • q₂) ^ 2)) +
                  (2 * w k * a ^ 2) • (q₁ ^ 2) + (2 * w k * b ^ 2) • (q₂ ^ 2) =
                  w k • (L.getD k 0 ^ 2) := by
                rw [hstep]
                simp only [Algebra.smul_def, map_mul, map_pow, map_ofNat]
                ring
              linear_combination hsum - hid
            exact loop k (Nat.le_of_succ_le hk) w' hw' (newSq :: sq) ax haxV bo hsqD' haxD hboD
              (by simp only [List.length_cons]; omega) hsum'
        | mulVar idx v =>
            rw [hst] at hstep
            dsimp only [pcEvalStep] at hstep
            let q := (L.take k).getD idx 0
            have hq_eq : q = if idx < k then L.getD idx 0 else 0 := list_getD_take_eq L k idx
            by_cases hqz : q = 0
            · have hk_zero : L.getD k 0 = 0 := by
                rw [hstep]; change MvPolynomial.X v * q = 0; rw [hqz, mul_zero]
              have hsum' : -((List.range k).map fun t => w t • (L.getD t 0 ^ 2)).sum +
                  (sq.map fun t => t.coeff • (t.poly ^ 2)).sum +
                  (ax.map fun t => t.2 * axioms.getD t.1 0).sum +
                  (bo.map fun t => t.2 * (MvPolynomial.X t.1 ^ 2 - MvPolynomial.X t.1)).sum = -1 := by
                rw [hk_zero, zero_pow (by decide), smul_zero, add_zero] at hsum
                exact hsum
              exact loop k (Nat.le_of_succ_le hk) w hw sq ax haxV bo hsqD haxD hboD
                (by omega) hsum'
            · have hmul_deg := polyDeg_X_mul_eq v q hqz
              have hp_ub : 1 + polyDeg q ≤ π.deg := by rw [← hmul_deg, ← hstep]; exact hp_deg
              have h1x : polyDeg (1 - MvPolynomial.X v : MvPolynomial (Fin n) ℝ) ≤ 1 :=
                le_trans (polyDeg_sub_le' _ _) (max_le (by simp [polyDeg]) (polyDeg_X_le v))
              have hq1_deg : polyDeg ((1 - MvPolynomial.X v) * q) ≤ π.deg :=
                le_trans (polyDeg_mul_le' _ _) (by omega)
              let newSq : RealSoSSqTerm n := ⟨w k, hw k, (1 - MvPolynomial.X v) * q⟩
              let newBool : Fin n × MvPolynomial (Fin n) ℝ := (v, -(2 * w k) • (q ^ 2))
              have hsqD' : ∀ t ∈ newSq :: sq, 2 * polyDeg t.poly ≤ 2 * π.deg := fun t ht => by
                rcases List.mem_cons.mp ht with rfl | ht'
                · dsimp only [newSq]; omega
                · exact hsqD t ht'
              have hboD' : ∀ t ∈ newBool :: bo, polyDeg t.2 + 2 ≤ 2 * π.deg := fun t ht => by
                rcases List.mem_cons.mp ht with rfl | ht'
                · dsimp only [newBool]
                  have hd : polyDeg (-(2 * w k) • (q ^ 2)) ≤ 2 * polyDeg q := by
                    refine le_trans (polyDeg_smul_le' _ _) ?_
                    rw [_root_.sq]; refine le_trans (polyDeg_mul_le' _ _) ?_; omega
                  omega
                · exact hboD t ht'
              let w' : Nat → ℝ := fun t => w t + (if t = idx then w k else 0)
              have hw' : ∀ t, 0 ≤ w' t := fun t => by
                dsimp only [w']; refine add_nonneg (hw t) ?_; split_ifs; exact hw k; exact le_rfl
              have hsum_w' : ((List.range k).map fun t => w' t • (L.getD t 0 ^ 2)).sum =
                  ((List.range k).map fun t => w t • (L.getD t 0 ^ 2)).sum + w k • (q ^ 2) := by
                have hsplit_idx : ((List.range k).map fun t =>
                    (if t = idx then w k else 0) • (L.getD t 0 ^ 2)).sum = w k • (q ^ 2) := by
                  rw [hq_eq]
                  have hgo : ∀ m : Nat, ((List.range m).map fun t =>
                      (if t = idx then w k else 0) • (L.getD t 0 ^ 2)).sum =
                      w k • ((if idx < m then L.getD idx 0 else 0) ^ 2) := fun m => by
                    induction m with
                    | zero => simp
                    | succ m ihm =>
                        rw [list_sum_range_succ, ihm]
                        by_cases hm : idx = m
                        · subst hm; simp
                        · by_cases hlt : idx < m
                          · have hlt' : idx < m + 1 := Nat.lt_succ_of_lt hlt
                            have hne : m ≠ idx := fun h => hm h.symm
                            simp [hlt, hlt', hne]
                          · have hlt' : ¬ (idx < m + 1) := by omega
                            have hne : m ≠ idx := fun h => hm h.symm
                            simp [hlt, hlt', hne]
                  exact hgo k
                have hrew : ((List.range k).map fun t => w' t • (L.getD t 0 ^ 2)).sum =
                    ((List.range k).map fun t => w t • (L.getD t 0 ^ 2) +
                      (if t = idx then w k else 0) • (L.getD t 0 ^ 2)).sum := by
                  congr 1; refine List.map_congr_left fun t _ => ?_; dsimp only [w']; simp [add_smul]
                rw [hrew, list_sum_range_add, hsplit_idx]
              have hsum' : -((List.range k).map fun t => w' t • (L.getD t 0 ^ 2)).sum +
                  ((newSq :: sq).map fun t => t.coeff • (t.poly ^ 2)).sum +
                  (ax.map fun t => t.2 * axioms.getD t.1 0).sum +
                  ((newBool :: bo).map fun t =>
                    t.2 * (MvPolynomial.X t.1 ^ 2 - MvPolynomial.X t.1)).sum = -1 := by
                rw [hsum_w']
                simp only [List.map_cons, List.sum_cons, newSq, newBool]
                have hid : -(w k • (((1 - MvPolynomial.X v) * q) ^ 2)) -
                    ((-(2 * w k) • (q ^ 2)) * (MvPolynomial.X v ^ 2 - MvPolynomial.X v)) +
                    w k • (q ^ 2) = w k • (L.getD k 0 ^ 2) := by
                  rw [hstep]
                  simp only [Algebra.smul_def, map_mul, map_neg, map_ofNat]
                  ring
                linear_combination hsum - hid
              exact loop k (Nat.le_of_succ_le hk) w' hw' (newSq :: sq) ax haxV (newBool :: bo)
                hsqD' haxD hboD' (by simp only [List.length_cons]; omega) hsum'
  let w₀ : Nat → ℝ := fun t => if t = L.length - 1 then 1 else 0
  have hw₀ : ∀ t, 0 ≤ w₀ t := fun t => by dsimp only [w₀]; split_ifs <;> norm_num
  have hinit : -((List.range L.length).map fun t => w₀ t • (L.getD t 0 ^ 2)).sum +
      (([] : List (RealSoSSqTerm n)).map fun t => t.coeff • (t.poly ^ 2)).sum +
      (([] : List (Nat × MvPolynomial (Fin n) ℝ)).map fun t => t.2 * axioms.getD t.1 0).sum +
      (([] : List (Fin n × MvPolynomial (Fin n) ℝ)).map fun t =>
        t.2 * (MvPolynomial.X t.1 ^ 2 - MvPolynomial.X t.1)).sum = -1 := by
    have hsplit : L.length = (L.length - 1) + 1 := by omega
    have hzero : ((List.range (L.length - 1)).map fun t => w₀ t • (L.getD t 0 ^ 2)).sum = 0 := by
      have hm : ((List.range (L.length - 1)).map fun t => w₀ t • (L.getD t 0 ^ 2)) =
          (List.range (L.length - 1)).map (fun _ => (0 : MvPolynomial (Fin n) ℝ)) := by
        refine List.map_congr_left fun t ht => ?_
        have hlt := List.mem_range.mp ht
        have hne : t ≠ L.length - 1 := Nat.ne_of_lt hlt
        simp [w₀, hne]
      rw [hm]
      simp
    conv_lhs => rw [hsplit, list_sum_range_succ, hzero]
    rw [hlast_one]
    simp [w₀]
  exact loop L.length (le_refl L.length) w₀ hw₀ [] [] (fun _ h => by cases h) []
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    (by simp [hL_len]) hinit

/-- **Berkholz (2018) Simulation of Sherali–Adams (`SA_d ≤ SoS_{2d}`):**
every `SAProof cnf` compiles to `saToSoS π : SoSProof cnf` of degree `≤ 2 * π.degree` and
`2 ^ π.degree * π.termCount` bound (`sa_embeds_into_sos`). -/
theorem berkholz_sos_simulates_sa {n : Nat} {cnf : CNF n} (π : SAProof cnf) :
    (saToSoS π).degree ≤ 2 * π.degree ∧
    (saToSoS π).sqTerms.length = π.juntaTerms.length ∧
    (saToSoS π).axTerms.length = π.axiomTerms.length ∧
    (saToSoS π).monomialSize ≤ 2 ^ π.degree * π.termCount := by
  have h := sa_embeds_into_sos π
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- **Berkholz (2018) Static Simulation of Nullstellensatz & Polynomial Calculus
(`berkholz_psatz_equiv`):**
1. Any `AlgNSRefutation ℝ axioms` of degree `d` embeds into `RealSoSRefutation axioms` of degree
   `d` and `0` squares (Positivstellensatz `⊇ Nullstellensatz`);
2. Every `PCProof ℝ axioms` of degree `d` compiles constructively into `RealSoSRefutation axioms` of
   degree `≤ 2 * d` and at most `π.steps.length` square terms (`SoS_{2d} ≥ PC_d(ℝ)`). -/
theorem berkholz_psatz_equiv {n : Nat} {axioms : List (MvPolynomial (Fin n) ℝ)} :
    (∀ π : AlgNSRefutation ℝ axioms, ∃ π' : RealSoSRefutation axioms,
      π'.deg ≤ π.deg ∧ π'.sqTerms = []) ∧
    (∀ π : PCProof ℝ axioms, ∃ π' : RealSoSRefutation axioms,
      π'.deg ≤ 2 * π.deg ∧ π'.sqTerms.length ≤ π.steps.length) := by
  refine ⟨fun π => ?_, fun π => berkholz_sos_simulates_pc_real π⟩
  let axTerms : List (Nat × MvPolynomial (Fin n) ℝ) :=
    (List.finRange axioms.length).filterMap fun j =>
      let p := π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)
      if p = 0 ∨ axioms[j.val] = 0 then none else some (j.val, -p)
  let boolTerms : List (Fin n × MvPolynomial (Fin n) ℝ) :=
    (List.finRange n).filterMap fun i =>
      if π.boolPolys i = 0 then none else some (i, -(π.boolPolys i))
  have hax_sum : (axTerms.map fun t => t.2 * axioms.getD t.1 0).sum =
      -(∑ j : Fin axioms.length,
        (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * axioms[j.val]) := by
    dsimp only [axTerms]
    rw [Fin.sum_univ_def]
    induction (List.finRange axioms.length) with
    | nil => simp
    | cons j rest ih =>
        dsimp only [List.filterMap_cons]
        split_ifs with h0
        · simp only [List.map_cons, List.sum_cons, ih, neg_add]
          rcases h0 with h1 | h2
          · simp [h1]
          · simp [h2]
        · simp only [List.map_cons, List.sum_cons, ih]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt, Option.getD_some]
          ring
  have hbool_sum : (boolTerms.map fun t => t.2 * (MvPolynomial.X t.1 ^ 2 - MvPolynomial.X t.1)).sum =
      -(∑ i : Fin n, π.boolPolys i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) := by
    dsimp only [boolTerms]
    rw [Fin.sum_univ_def]
    induction (List.finRange n) with
    | nil => simp
    | cons i rest ih =>
        dsimp only [List.filterMap_cons]
        split_ifs with h0
        · simp only [List.map_cons, List.sum_cons, ih, h0, zero_mul, zero_add]
        · simp only [List.map_cons, List.sum_cons, ih]; ring
  have hsum : (([ ] : List (RealSoSSqTerm n)).map fun t => t.coeff • (t.poly ^ 2)).sum +
      (axTerms.map fun t => t.2 * axioms.getD t.1 0).sum +
      (boolTerms.map fun t => t.2 * (MvPolynomial.X t.1 ^ 2 - MvPolynomial.X t.1)).sum = -1 := by
    simp only [List.map_nil, List.sum_nil, zero_add, hax_sum, hbool_sum]
    have hs := π.sum_eq_one
    linear_combination -hs
  refine ⟨⟨[], axTerms, fun t ht => by
      obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp ht
      dsimp only at hj; split_ifs at hj; injection hj with hteq; subst hteq; exact j.isLt,
    boolTerms, hsum⟩, ?_, rfl⟩
  rw [realSoS_deg_le_iff]
  refine ⟨(fun _ h => by cases h), ?_, ?_⟩
  · intro t ht
    obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp ht
    dsimp only at hj
    split_ifs at hj with h0
    injection hj with hteq; subst hteq
    dsimp only
    rw [polyDeg_neg, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt, Option.getD_some]
    have hle := Finset.le_sup (f := fun j' : Fin axioms.length =>
      let p := π.axPolys[j'.val]'(by rw [π.axLen]; exact j'.isLt)
      if p = 0 ∨ axioms[j'.val] = 0 then 0 else polyDeg p + polyDeg axioms[j'.val])
      (Finset.mem_univ j)
    simp only [h0, ↓reduceIte] at hle
    exact le_trans hle (le_max_left _ _)
  · intro t ht
    obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp ht
    split_ifs at hi with h0
    injection hi with hteq; subst hteq
    dsimp only
    rw [polyDeg_neg]
    have hle := Finset.le_sup (f := fun i' : Fin n =>
      if π.boolPolys i' = 0 then 0 else polyDeg (π.boolPolys i') + 2)
      (Finset.mem_univ i)
    simp only [h0, ↓reduceIte] at hle
    exact le_trans hle (le_max_right _ _)

/-! ## Section 2: General `pp`-Interpretation `SoS` Degree Lifting (`Atserias–Ochremiak §8`) -/

private theorem polyDeg_bind₁_le' {R : Type} [CommRing R] {n m B : Nat}
    (θ : Fin n → MvPolynomial (Fin m) R) (hB : ∀ u, polyDeg (θ u) ≤ B)
    (p : MvPolynomial (Fin n) R) :
    polyDeg (MvPolynomial.bind₁ θ p) ≤ B * polyDeg p := by
  refine le_trans (polyDeg_bind₁_le θ p) ?_
  rw [Nat.mul_comm B]
  exact Nat.mul_le_mul_left (polyDeg p) (Finset.sup_le fun u _ => hB u)

private theorem nsDerivesAtDeg_of_list {n : Nat} (axioms : List (MvPolynomial (Fin n) ℝ))
    {D : Nat} {q : MvPolynomial (Fin n) ℝ} (hq : NSDerivesAtDeg ℝ axioms D q) :
    ∃ (ax : List (Nat × MvPolynomial (Fin n) ℝ))
      (bo : List (Fin n × MvPolynomial (Fin n) ℝ)),
      (∀ t ∈ ax, t.1 < axioms.length) ∧
      (∀ t ∈ ax, polyDeg t.2 + polyDeg (axioms.getD t.1 0) ≤ D) ∧
      (∀ t ∈ bo, polyDeg t.2 + 2 ≤ D) ∧
      (ax.map fun t => t.2 * axioms.getD t.1 0).sum +
        (bo.map fun t => t.2 * (MvPolynomial.X t.1 ^ 2 - MvPolynomial.X t.1)).sum = q := by
  obtain ⟨axPolys, hlen, boolPolys, hsum, haxD, hboD⟩ := hq
  let ax : List (Nat × MvPolynomial (Fin n) ℝ) :=
    (List.finRange axioms.length).filterMap fun j =>
      let p := axPolys[j.val]'(by rw [hlen]; exact j.isLt)
      if p = 0 ∨ axioms[j.val] = 0 then none else some (j.val, p)
  let bo : List (Fin n × MvPolynomial (Fin n) ℝ) :=
    (List.finRange n).filterMap fun i =>
      if boolPolys i = 0 then none else some (i, boolPolys i)
  have hax_eq : (ax.map fun t => t.2 * axioms.getD t.1 0).sum =
      ∑ j : Fin axioms.length,
        (axPolys[j.val]'(by rw [hlen]; exact j.isLt)) * axioms[j.val] := by
    dsimp only [ax]
    rw [Fin.sum_univ_def]
    induction (List.finRange axioms.length) with
    | nil => simp
    | cons j rest ih =>
        dsimp only [List.filterMap_cons]
        split_ifs with h0
        · simp only [List.map_cons, List.sum_cons, ih]
          rcases h0 with h1 | h2
          · simp [h1]
          · simp [h2]
        · simp only [List.map_cons, List.sum_cons, ih]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt, Option.getD_some]
  have hbo_eq : (bo.map fun t => t.2 * (MvPolynomial.X t.1 ^ 2 - MvPolynomial.X t.1)).sum =
      ∑ i : Fin n, boolPolys i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) := by
    dsimp only [bo]
    rw [Fin.sum_univ_def]
    induction (List.finRange n) with
    | nil => simp
    | cons i rest ih =>
        dsimp only [List.filterMap_cons]
        split_ifs with h0
        · simp [h0, ih]
        · simp [List.map_cons, List.sum_cons, ih]
  refine ⟨ax, bo, ?_, ?_, ?_, by rw [hax_eq, hbo_eq]; exact hsum⟩
  · intro t ht
    obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp ht
    dsimp only at hj
    split_ifs at hj; injection hj with hteq; subst hteq; exact j.isLt
  · intro t ht
    obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp ht
    dsimp only at hj
    split_ifs at hj with h0
    injection hj with hteq; subst hteq
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt, Option.getD_some]
    rcases haxD j with h1 | h2 | h3
    · exact absurd (Or.inl h1) h0
    · exact absurd (Or.inr h2) h0
    · exact h3
  · intro t ht
    obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp ht
    split_ifs at hi with h0
    injection hi with hteq; subst hteq
    rcases hboD i with h1 | h2
    · exact absurd h1 h0
    · exact h2

private theorem realSoS_combine_ideal {n B : Nat} (axioms : List (MvPolynomial (Fin n) ℝ)) (D : Nat)
    (mult : MvPolynomial (Fin n) ℝ) (q : MvPolynomial (Fin n) ℝ)
    (hq : NSDerivesAtDeg ℝ axioms D q) (hdeg : polyDeg mult + D ≤ B) :
    ∃ (ax : List (Nat × MvPolynomial (Fin n) ℝ))
      (bo : List (Fin n × MvPolynomial (Fin n) ℝ)),
      (∀ t ∈ ax, t.1 < axioms.length) ∧
      (∀ t ∈ ax, polyDeg t.2 + polyDeg (axioms.getD t.1 0) ≤ B) ∧
      (∀ t ∈ bo, polyDeg t.2 + 2 ≤ B) ∧
      (ax.map fun t => t.2 * axioms.getD t.1 0).sum +
        (bo.map fun t => t.2 * (MvPolynomial.X t.1 ^ 2 - MvPolynomial.X t.1)).sum = mult * q := by
  obtain ⟨ax₀, bo₀, hV₀, haxD₀, hboD₀, hsum₀⟩ := nsDerivesAtDeg_of_list axioms hq
  refine ⟨ax₀.map fun t => (t.1, mult * t.2), bo₀.map fun t => (t.1, mult * t.2), ?_, ?_, ?_, ?_⟩
  · intro t ht; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht; exact hV₀ u hu
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    dsimp only
    have h1 := polyDeg_mul_le' mult u.2
    have h2 := haxD₀ u hu
    omega
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    dsimp only
    have h1 := polyDeg_mul_le' mult u.2
    have h2 := hboD₀ u hu
    omega
  · rw [← hsum₀, mul_add]
    clear hV₀ haxD₀ hboD₀ hsum₀
    congr 1
    · induction ax₀ with
      | nil => simp
      | cons t rest ih => simp only [List.map_cons, List.sum_cons, mul_add, mul_assoc]; rw [ih]
    · induction bo₀ with
      | nil => simp
      | cons t rest ih => simp only [List.map_cons, List.sum_cons, mul_add, mul_assoc]; rw [ih]

/-- **Generic Polynomial-Substitution Degree Lifting for Real `SoS` (`realSoS_subst_deg_le`):**
if every variable substitution `θ u` has degree `≤ B` and maps `axioms_big` and `θ u ^ 2 - θ u`
into degree-`D_ax` / `D_bool` `NS_ℝ` ideals of `axioms_0`, then any `RealSoSRefutation axioms_big`
lifts constructively to a `RealSoSRefutation axioms_0` of degree `≤ B * π.deg + max D_ax D_bool`. -/
theorem realSoS_subst_deg_le {N_big N_0 B D_ax D_bool : Nat}
    {axioms_big : List (MvPolynomial (Fin N_big) ℝ)}
    {axioms_0 : List (MvPolynomial (Fin N_0) ℝ)}
    (θ : Fin N_big → MvPolynomial (Fin N_0) ℝ)
    (hB : ∀ u, polyDeg (θ u) ≤ B)
    (hax : ∀ p ∈ axioms_big, NSDerivesAtDeg ℝ axioms_0 D_ax (MvPolynomial.bind₁ θ p))
    (hbool : ∀ u, NSDerivesAtDeg ℝ axioms_0 D_bool (θ u ^ 2 - θ u))
    (π : RealSoSRefutation axioms_big) :
    ∃ π' : RealSoSRefutation axioms_0, π'.deg ≤ B * π.deg + max D_ax D_bool := by
  let D := B * π.deg + max D_ax D_bool
  have hπD := (realSoS_deg_le_iff π π.deg).mp (le_refl π.deg)
  let sq' : List (RealSoSSqTerm N_0) := π.sqTerms.map fun t =>
    ⟨t.coeff, t.coeff_nonneg, MvPolynomial.bind₁ θ t.poly⟩
  have hsqD' : ∀ t ∈ sq', 2 * polyDeg t.poly ≤ D := fun t ht => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    have h1 := polyDeg_bind₁_le' θ hB u.poly
    have h2 := hπD.1 u hu
    have hmul : B * (2 * polyDeg u.poly) ≤ B * π.deg := Nat.mul_le_mul_left B h2
    have hmul2 : 2 * polyDeg (MvPolynomial.bind₁ θ u.poly) ≤ B * (2 * polyDeg u.poly) := by
      have h3 := Nat.mul_le_mul_left 2 h1
      nlinarith
    dsimp only [D]; omega
  have hsq_sum : (sq'.map fun t => t.coeff • (t.poly ^ 2)).sum =
      MvPolynomial.bind₁ θ (π.sqTerms.map fun t => t.coeff • (t.poly ^ 2)).sum := by
    dsimp only [sq']
    induction π.sqTerms with
    | nil => simp
    | cons t rest ih =>
        simp only [List.map_cons, List.sum_cons, map_add, Algebra.smul_def,
          MvPolynomial.algebraMap_eq, map_mul, map_pow, MvPolynomial.bind₁_C_right] at ih ⊢
        rw [ih]
  have hax_exists : ∃ (axA : List (Nat × MvPolynomial (Fin N_0) ℝ))
      (boA : List (Fin N_0 × MvPolynomial (Fin N_0) ℝ)),
      (∀ t ∈ axA, t.1 < axioms_0.length) ∧
      (∀ t ∈ axA, polyDeg t.2 + polyDeg (axioms_0.getD t.1 0) ≤ D) ∧
      (∀ t ∈ boA, polyDeg t.2 + 2 ≤ D) ∧
      (axA.map fun t => t.2 * axioms_0.getD t.1 0).sum +
        (boA.map fun t => t.2 * (MvPolynomial.X t.1 ^ 2 - MvPolynomial.X t.1)).sum =
      MvPolynomial.bind₁ θ (π.axTerms.map fun t => t.2 * axioms_big.getD t.1 0).sum := by
    suffices hgen : ∀ ts : List (Nat × MvPolynomial (Fin N_big) ℝ),
        (∀ t ∈ ts, t.1 < axioms_big.length) →
        (∀ t ∈ ts, polyDeg t.2 + polyDeg (axioms_big.getD t.1 0) ≤ π.deg) →
        ∃ (axA : List (Nat × MvPolynomial (Fin N_0) ℝ))
          (boA : List (Fin N_0 × MvPolynomial (Fin N_0) ℝ)),
          (∀ t ∈ axA, t.1 < axioms_0.length) ∧
          (∀ t ∈ axA, polyDeg t.2 + polyDeg (axioms_0.getD t.1 0) ≤ D) ∧
          (∀ t ∈ boA, polyDeg t.2 + 2 ≤ D) ∧
          (axA.map fun t => t.2 * axioms_0.getD t.1 0).sum +
            (boA.map fun t => t.2 * (MvPolynomial.X t.1 ^ 2 - MvPolynomial.X t.1)).sum =
          MvPolynomial.bind₁ θ (ts.map fun t => t.2 * axioms_big.getD t.1 0).sum from
      hgen π.axTerms π.axValid hπD.2.1
    intro ts
    induction ts with
    | nil =>
        intro _ _
        refine ⟨[], [], (fun _ h => by cases h), (fun _ h => by cases h),
          (fun _ h => by cases h), by simp⟩
    | cons t rest ih =>
        intro hV hDg
        have hlt : t.1 < axioms_big.length := hV t List.mem_cons_self
        have hmem : axioms_big.getD t.1 0 ∈ axioms_big := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          exact List.getElem_mem hlt
        have hdeg_t : polyDeg (MvPolynomial.bind₁ θ t.2) + D_ax ≤ D := by
          have h1 := polyDeg_bind₁_le' θ hB t.2
          have h2 := hDg t List.mem_cons_self
          have h3 : B * polyDeg t.2 ≤ B * π.deg := Nat.mul_le_mul_left B (by omega)
          dsimp only [D]; omega
        obtain ⟨ax1, bo1, hV1, haxD1, hboD1, hsum1⟩ :=
          realSoS_combine_ideal axioms_0 D_ax (MvPolynomial.bind₁ θ t.2)
            (MvPolynomial.bind₁ θ (axioms_big.getD t.1 0)) (hax _ hmem) hdeg_t
        obtain ⟨ax2, bo2, hV2, haxD2, hboD2, hsum2⟩ :=
          ih (fun u hu => hV u (List.mem_cons_of_mem _ hu))
             (fun u hu => hDg u (List.mem_cons_of_mem _ hu))
        refine ⟨ax1 ++ ax2, bo1 ++ bo2,
          fun u hu => (List.mem_append.mp hu).elim (hV1 u) (hV2 u),
          fun u hu => (List.mem_append.mp hu).elim (haxD1 u) (haxD2 u),
          fun u hu => (List.mem_append.mp hu).elim (hboD1 u) (hboD2 u), ?_⟩
        simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, map_add, map_mul]
        linear_combination hsum1 + hsum2
  have hbool_exists : ∃ (axB : List (Nat × MvPolynomial (Fin N_0) ℝ))
      (boB : List (Fin N_0 × MvPolynomial (Fin N_0) ℝ)),
      (∀ t ∈ axB, t.1 < axioms_0.length) ∧
      (∀ t ∈ axB, polyDeg t.2 + polyDeg (axioms_0.getD t.1 0) ≤ D) ∧
      (∀ t ∈ boB, polyDeg t.2 + 2 ≤ D) ∧
      (axB.map fun t => t.2 * axioms_0.getD t.1 0).sum +
        (boB.map fun t => t.2 * (MvPolynomial.X t.1 ^ 2 - MvPolynomial.X t.1)).sum =
      MvPolynomial.bind₁ θ
        (π.boolTerms.map fun t => t.2 * (MvPolynomial.X t.1 ^ 2 - MvPolynomial.X t.1)).sum := by
    suffices hgen : ∀ ts : List (Fin N_big × MvPolynomial (Fin N_big) ℝ),
        (∀ t ∈ ts, polyDeg t.2 + 2 ≤ π.deg) →
        ∃ (axB : List (Nat × MvPolynomial (Fin N_0) ℝ))
          (boB : List (Fin N_0 × MvPolynomial (Fin N_0) ℝ)),
          (∀ t ∈ axB, t.1 < axioms_0.length) ∧
          (∀ t ∈ axB, polyDeg t.2 + polyDeg (axioms_0.getD t.1 0) ≤ D) ∧
          (∀ t ∈ boB, polyDeg t.2 + 2 ≤ D) ∧
          (axB.map fun t => t.2 * axioms_0.getD t.1 0).sum +
            (boB.map fun t => t.2 * (MvPolynomial.X t.1 ^ 2 - MvPolynomial.X t.1)).sum =
          MvPolynomial.bind₁ θ
            (ts.map fun t => t.2 * (MvPolynomial.X t.1 ^ 2 - MvPolynomial.X t.1)).sum from
      hgen π.boolTerms hπD.2.2
    intro ts
    induction ts with
    | nil =>
        intro _
        refine ⟨[], [], (fun _ h => by cases h), (fun _ h => by cases h),
          (fun _ h => by cases h), by simp⟩
    | cons t rest ih =>
        intro hDg
        have hdeg_t : polyDeg (MvPolynomial.bind₁ θ t.2) + D_bool ≤ D := by
          have h1 := polyDeg_bind₁_le' θ hB t.2
          have h2 := hDg t List.mem_cons_self
          have h3 : B * polyDeg t.2 ≤ B * π.deg := Nat.mul_le_mul_left B (by omega)
          dsimp only [D]; omega
        have hbind_b : MvPolynomial.bind₁ θ (MvPolynomial.X t.1 ^ 2 - MvPolynomial.X t.1) =
            θ t.1 ^ 2 - θ t.1 := by simp
        obtain ⟨ax1, bo1, hV1, haxD1, hboD1, hsum1⟩ :=
          realSoS_combine_ideal axioms_0 D_bool (MvPolynomial.bind₁ θ t.2)
            (θ t.1 ^ 2 - θ t.1) (hbool t.1) hdeg_t
        obtain ⟨ax2, bo2, hV2, haxD2, hboD2, hsum2⟩ :=
          ih (fun u hu => hDg u (List.mem_cons_of_mem _ hu))
        refine ⟨ax1 ++ ax2, bo1 ++ bo2,
          fun u hu => (List.mem_append.mp hu).elim (hV1 u) (hV2 u),
          fun u hu => (List.mem_append.mp hu).elim (haxD1 u) (haxD2 u),
          fun u hu => (List.mem_append.mp hu).elim (hboD1 u) (hboD2 u), ?_⟩
        simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, map_add, map_mul,
          hbind_b] at hsum1 ⊢
        linear_combination hsum1 + hsum2
  obtain ⟨axA, boA, hVA, haxDA, hboDA, hsumA⟩ := hax_exists
  obtain ⟨axB, boB, hVB, haxDB, hboDB, hsumB⟩ := hbool_exists
  have htotal : (sq'.map fun t => t.coeff • (t.poly ^ 2)).sum +
      ((axA ++ axB).map fun t => t.2 * axioms_0.getD t.1 0).sum +
      ((boA ++ boB).map fun t => t.2 * (MvPolynomial.X t.1 ^ 2 - MvPolynomial.X t.1)).sum = -1 := by
    have hbind := congrArg (MvPolynomial.bind₁ θ) π.sum_eq_neg_one
    rw [map_add, map_add, map_neg, map_one] at hbind
    simp only [List.map_append, List.sum_append]
    rw [hsq_sum]
    linear_combination hsumA + hsumB + hbind
  refine ⟨⟨sq', axA ++ axB, fun t ht => (List.mem_append.mp ht).elim (hVA t) (hVB t),
    boA ++ boB, htotal⟩, (realSoS_deg_le_iff _ D).mpr ⟨hsqD',
      fun t ht => (List.mem_append.mp ht).elim (haxDA t) (haxDB t),
      fun t ht => (List.mem_append.mp ht).elim (hboDA t) (hboDB t)⟩⟩

section PPThetaLocal

open Classical in
attribute [local instance] Classical.propDecidable

private theorem sum_ite_sq_sub_eq (R : Type) [CommRing R] {n : Nat} {β : Type}
    [Fintype β] [DecidableEq β] (P : β → Prop) [DecidablePred P]
    (g : β → MvPolynomial (Fin n) R) :
    (∑ x : β, if P x then g x else 0) ^ 2 - (∑ x : β, if P x then g x else 0) =
      (∑ x : β, if P x then g x ^ 2 - g x else 0) +
      ∑ x₁ : β, ∑ x₂ : β, if x₁ ≠ x₂ ∧ P x₁ ∧ P x₂ then g x₁ * g x₂ else 0 := by
  rw [sq, Finset.sum_mul]
  have h1 : ∀ x₁ : β,
      (if P x₁ then g x₁ else 0) * (∑ x₂ : β, if P x₂ then g x₂ else 0) =
      (if P x₁ then g x₁ ^ 2 else 0) +
      ∑ x₂ : β, if x₁ ≠ x₂ ∧ P x₁ ∧ P x₂ then g x₁ * g x₂ else 0 := by
    intro x₁; rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ x₁)]; congr 1
    · split_ifs <;> ring
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₁)]
      simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun x₂ hx₂ => ?_
      have hne : x₁ ≠ x₂ := (Finset.mem_erase.mp hx₂).1.symm
      by_cases h1' : P x₁ <;> by_cases h2' : P x₂ <;> simp [hne, h1', h2']
  rw [Finset.sum_congr rfl fun x₁ _ => h1 x₁, Finset.sum_add_distrib, add_sub_right_comm,
    ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring

private noncomputable def ppDomWit {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (b' : Fin B'.dom) : Fin I.domFormula.numExist → Fin B.dom :=
  Classical.choose ((I.dom_spec (I.sec b')).mpr (by rw [I.proj_sec b']; rfl))

private theorem ppDomWit_spec {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (b' : Fin B'.dom) :
    ∀ a ∈ I.domFormula.atoms, a.eval B (ppJoin (I.sec b') (ppDomWit I b')) = true :=
  Classical.choose_spec ((I.dom_spec (I.sec b')).mpr (by rw [I.proj_sec b']; rfl))

private noncomputable def ppRelWit {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (r' : Fin σ'.numRel) (a' : Fin (σ'.arity r') → Fin B'.dom)
    (ha' : B'.rel r' a' = true) : Fin (I.relFormula r').numExist → Fin B.dom :=
  Classical.choose ((I.rel_spec r' (fun i => I.sec (a' i))).mpr ⟨a', fun i => I.proj_sec (a' i), ha'⟩)

private theorem ppRelWit_spec {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (r' : Fin σ'.numRel) (a' : Fin (σ'.arity r') → Fin B'.dom)
    (ha' : B'.rel r' a' = true) :
    ∀ a ∈ (I.relFormula r').atoms,
      a.eval B (ppJoin (flattenBlock fun i => I.sec (a' i)) (ppRelWit I r' a' ha')) = true :=
  Classical.choose_spec
    ((I.rel_spec r' (fun i => I.sec (a' i))).mpr ⟨a', fun i => I.proj_sec (a' i), ha'⟩)

private inductive PPVertSpec {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (A : RelStruct σ') where
  | single (v : Fin A.dom) (val : Fin B'.dom → Fin B.dom)
  | relC (cIdx : Fin (allConstraints A).length)
      (val : (a' : Fin (σ'.arity ((allConstraints A).get cIdx).1) → Fin B'.dom) →
        B'.rel ((allConstraints A).get cIdx).1 a' = true → Fin B.dom)
  | const (b₀ : Fin B.dom)

private noncomputable def ppVertSpec {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (A : RelStruct σ') (u : Fin (ppExpandDom I A)) :
    PPVertSpec I A :=
  if h1 : u.val < A.dom * I.dim then
    PPVertSpec.single
      ⟨u.val / I.dim, Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ h1)⟩
      (fun b' => I.sec b' ⟨u.val % I.dim, Nat.mod_lt u.val I.dim_pos⟩)
  else if h2 : u.val < A.dom * I.dim + A.dom * I.domFormula.numExist then
    have hpos : 0 < I.domFormula.numExist := by
      by_contra h0; have hz : I.domFormula.numExist = 0 := by omega
      rw [hz, Nat.mul_zero, Nat.add_zero] at h2; exact h1 h2
    let off := u.val - A.dom * I.dim
    PPVertSpec.single
      ⟨off / I.domFormula.numExist,
        Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ (show off < A.dom * I.domFormula.numExist by omega))⟩
      (fun b' => ppDomWit I b' ⟨off % I.domFormula.numExist, Nat.mod_lt off hpos⟩)
  else if hpos : 0 < maxRelExist I then
    let off := u.val - (A.dom * I.dim + A.dom * I.domFormula.numExist)
    let cIdx : Fin (allConstraints A).length := ⟨off / maxRelExist I,
      Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ (by have := u.isLt; dsimp only [ppExpandDom] at this; omega))⟩
    let lval := off % maxRelExist I
    if hl : lval < (I.relFormula ((allConstraints A).get cIdx).1).numExist then
      PPVertSpec.relC cIdx (fun a' ha' => ppRelWit I _ a' ha' ⟨lval, hl⟩)
    else PPVertSpec.const ⟨0, B.dom_pos⟩
  else PPVertSpec.const ⟨0, B.dom_pos⟩

private theorem ppVertSpec_base {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (A : RelStruct σ') (v : Fin A.dom) (j : Fin I.dim) :
    ppVertSpec I A (ppBaseVert I A v j) = PPVertSpec.single v (fun b' => I.sec b' j) := by
  have hlt : (ppBaseVert I A v j).val < A.dom * I.dim := by
    have h1 : (v.val + 1) * I.dim ≤ A.dom * I.dim := Nat.mul_le_mul_right I.dim v.isLt
    have h2 : v.val * I.dim + j.val < (v.val + 1) * I.dim := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
    exact Nat.lt_of_lt_of_le h2 h1
  dsimp only [ppVertSpec]; simp only [hlt, ↓reduceDIte]
  have hd : (v.val * I.dim + j.val) / I.dim = v.val := by
    rw [Nat.mul_comm, Nat.mul_add_div I.dim_pos, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hm : (v.val * I.dim + j.val) % I.dim = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  congr 1; · exact Fin.ext hd
  · funext b'; congr 1; exact Fin.ext hm

private theorem ppVertSpec_domExist {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (A : RelStruct σ') (v : Fin A.dom)
    (l : Fin I.domFormula.numExist) :
    ppVertSpec I A (ppDomExistVert I A v l) = PPVertSpec.single v (fun b' => ppDomWit I b' l) := by
  have hge : ¬ (ppDomExistVert I A v l).val < A.dom * I.dim := by dsimp only [ppDomExistVert]; omega
  have hlt : (ppDomExistVert I A v l).val < A.dom * I.dim + A.dom * I.domFormula.numExist := by
    have h1 : (v.val + 1) * I.domFormula.numExist ≤ A.dom * I.domFormula.numExist :=
      Nat.mul_le_mul_right _ v.isLt
    have h2 : v.val * I.domFormula.numExist + l.val < (v.val + 1) * I.domFormula.numExist := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left l.isLt _
    dsimp only [ppDomExistVert]; omega
  dsimp only [ppVertSpec]; simp only [hge, hlt, ↓reduceDIte]
  have hpos : 0 < I.domFormula.numExist := Nat.lt_of_le_of_lt (Nat.zero_le _) l.isLt
  have hoff : (ppDomExistVert I A v l).val - A.dom * I.dim = v.val * I.domFormula.numExist + l.val := by
    dsimp only [ppDomExistVert]; omega
  have hd : ((ppDomExistVert I A v l).val - A.dom * I.dim) / I.domFormula.numExist = v.val := by
    rw [hoff, Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt l.isLt, Nat.add_zero]
  have hm : ((ppDomExistVert I A v l).val - A.dom * I.dim) % I.domFormula.numExist = l.val := by
    rw [hoff, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt l.isLt]
  congr 1; · exact Fin.ext hd
  · funext b'; congr 1; exact Fin.ext hm

private theorem ppVertSpec_relExist {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (A : RelStruct σ') (cIdx : Fin (allConstraints A).length)
    (l : Fin (I.relFormula ((allConstraints A).get cIdx).1).numExist) :
    ppVertSpec I A (ppRelExistVert I A cIdx l) =
      PPVertSpec.relC cIdx (fun a' ha' => ppRelWit I _ a' ha' l) := by
  have hge1 : ¬ (ppRelExistVert I A cIdx l).val < A.dom * I.dim := by dsimp only [ppRelExistVert]; omega
  have hge2 : ¬ (ppRelExistVert I A cIdx l).val < A.dom * I.dim + A.dom * I.domFormula.numExist := by
    dsimp only [ppRelExistVert]; omega
  have hlm : l.val < maxRelExist I := Nat.lt_of_lt_of_le l.isLt (le_maxRelExist I _)
  have hpos : 0 < maxRelExist I := Nat.lt_of_le_of_lt (Nat.zero_le _) hlm
  dsimp only [ppVertSpec]; simp only [hge1, hge2, hpos, ↓reduceDIte]
  have hoff : (ppRelExistVert I A cIdx l).val - (A.dom * I.dim + A.dom * I.domFormula.numExist) =
      cIdx.val * maxRelExist I + l.val := by dsimp only [ppRelExistVert]; omega
  have hd : ((ppRelExistVert I A cIdx l).val -
      (A.dom * I.dim + A.dom * I.domFormula.numExist)) / maxRelExist I = cIdx.val := by
    rw [hoff, Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlm, Nat.add_zero]
  have hm : ((ppRelExistVert I A cIdx l).val -
      (A.dom * I.dim + A.dom * I.domFormula.numExist)) % maxRelExist I = l.val := by
    rw [hoff, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlm]
  have hdiv_lt : ((ppRelExistVert I A cIdx l).val -
      (A.dom * I.dim + A.dom * I.domFormula.numExist)) / maxRelExist I < (allConstraints A).length :=
    hd.symm ▸ cIdx.isLt
  have hc_eq : (⟨((ppRelExistVert I A cIdx l).val -
      (A.dom * I.dim + A.dom * I.domFormula.numExist)) / maxRelExist I, hdiv_lt⟩ :
      Fin (allConstraints A).length) = cIdx := Fin.ext hd
  have hhl : ((ppRelExistVert I A cIdx l).val -
      (A.dom * I.dim + A.dom * I.domFormula.numExist)) % maxRelExist I <
      (I.relFormula ((allConstraints A).get ⟨_, hdiv_lt⟩).1).numExist := by
    rw [hm, hc_eq]; exact l.isLt
  simp only [hhl, ↓reduceDIte]
  have hcast : ∀ (c₁ c₂ : Fin (allConstraints A).length) (he : c₁ = c₂)
      (l₁ : Fin (I.relFormula ((allConstraints A).get c₁).1).numExist)
      (l₂ : Fin (I.relFormula ((allConstraints A).get c₂).1).numExist),
      l₁.val = l₂.val →
      PPVertSpec.relC (I := I) (A := A) c₁ (fun a' ha' => ppRelWit I _ a' ha' l₁) =
      PPVertSpec.relC c₂ (fun a' ha' => ppRelWit I _ a' ha' l₂) := by
    intro c₁ c₂ he l₁ l₂ hv; subst he; congr 1; funext a' ha'; congr 1; exact Fin.ext hv
  exact hcast _ cIdx hc_eq _ l hm

private theorem polyDeg_prod_le (R : Type) [CommRing R] {n B : Nat} {α : Type}
    (s : Finset α) (f : α → MvPolynomial (Fin n) R) (hf : ∀ i ∈ s, polyDeg (f i) ≤ B) :
    polyDeg (∏ i ∈ s, f i) ≤ B * s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyDeg]
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      have h1 := MvPolynomial.totalDegree_mul (f a) (∏ i ∈ s, f i)
      have h2 := hf a (Finset.mem_insert_self a s)
      have h3 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have h4 : B * (s.card + 1) = B + B * s.card := by ring
      dsimp only [polyDeg] at *; omega

private theorem polyDeg_prod_X_le (R : Type) [CommRing R] {n : Nat} {α : Type}
    (s : Finset α) (f : α → Fin n) :
    polyDeg (∏ i ∈ s, (MvPolynomial.X (f i) : MvPolynomial (Fin n) R)) ≤ s.card := by
  simpa [Nat.one_mul] using polyDeg_prod_le R (B := 1) s (fun i => MvPolynomial.X (f i))
    (fun i _ => polyDeg_X_le (R := R) (f i))

private theorem nsDerives_tuple_partition (R : Type) [CommRing R] {σ' : RelSig}
    (A B' : RelStruct σ') {k : Nat} (t : Fin k → Fin A.dom) :
    NSDerivesAtDeg R (cspPolySys R A B') (max 1 k)
      ((∑ a' : Fin k → Fin B'.dom, ∏ i : Fin k, MvPolynomial.X (cspVar A B' (t i) (a' i))) - 1) := by
  have hps := Fintype.prod_sum (fun (i : Fin k) (b' : Fin B'.dom) =>
    (MvPolynomial.X (cspVar A B' (t i) b') : MvPolynomial (Fin (A.dom * B'.dom)) R))
  rw [← hps]
  have hgo : ∀ (s : Finset (Fin k)),
      NSDerivesAtDeg R (cspPolySys R A B') (max 1 s.card)
        ((∏ i ∈ s, ∑ b' : Fin B'.dom, MvPolynomial.X (cspVar A B' (t i) b')) - 1) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty, sub_self]; exact nsDerives_zero _ _
    | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
        let S_a : MvPolynomial (Fin (A.dom * B'.dom)) R :=
          ∑ b' : Fin B'.dom, MvPolynomial.X (cspVar A B' (t a) b')
        let P_s : MvPolynomial (Fin (A.dom * B'.dom)) R :=
          ∏ i ∈ s, ∑ b' : Fin B'.dom, MvPolynomial.X (cspVar A B' (t i) b')
        have hP_deg : polyDeg P_s ≤ s.card := by
          simpa [Nat.one_mul] using polyDeg_prod_le R (B := 1) s
            (fun i => ∑ b' : Fin B'.dom, (MvPolynomial.X (cspVar A B' (t i) b') : MvPolynomial _ R))
            (fun _ _ => le_trans (polyDeg_sum_le Finset.univ _) (Finset.sup_le fun _ _ => polyDeg_X_le _))
        have hdom_a : NSDerivesAtDeg R (cspPolySys R A B') 1 (S_a - 1) :=
          nsDerives_axiom_mem (domainPoly_mem_cspPolySys R A B' (t a)) (polyDeg_domainPoly_le R A B' (t a))
        have hmul := nsDerives_mul_poly P_s hdom_a
        have h1 : NSDerivesAtDeg R (cspPolySys R A B') (max 1 (s.card + 1)) (P_s * (S_a - 1)) :=
          nsDerives_mono (by omega) hmul
        have h2 : NSDerivesAtDeg R (cspPolySys R A B') (max 1 (s.card + 1)) (P_s - 1) :=
          nsDerives_mono (by omega) ih
        have hcomb := nsDerives_add h1 h2
        convert hcomb using 1; dsimp only [S_a, P_s]; ring
  simpa using hgo Finset.univ

private theorem nsDerives_tuple_mul_excl (R : Type) [CommRing R] {σ' : RelSig}
    (A B' : RelStruct σ') {k : Nat} (t : Fin k → Fin A.dom)
    {a' c' : Fin k → Fin B'.dom} (hne : a' ≠ c') :
    NSDerivesAtDeg R (cspPolySys R A B') (2 * k)
      ((∏ i : Fin k, MvPolynomial.X (cspVar A B' (t i) (a' i))) *
        (∏ i : Fin k, MvPolynomial.X (cspVar A B' (t i) (c' i)))) := by
  have hex : ∃ i₀ : Fin k, a' i₀ ≠ c' i₀ := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  let rest : MvPolynomial (Fin (A.dom * B'.dom)) R :=
    (∏ i ∈ Finset.univ.erase i₀, MvPolynomial.X (cspVar A B' (t i) (a' i))) *
    (∏ i ∈ Finset.univ.erase i₀, MvPolynomial.X (cspVar A B' (t i) (c' i)))
  have hrest_deg : polyDeg rest ≤ 2 * (k - 1) := by
    have h1 := polyDeg_prod_X_le R (Finset.univ.erase i₀) (fun i => cspVar A B' (t i) (a' i))
    have h2 := polyDeg_prod_X_le R (Finset.univ.erase i₀) (fun i => cspVar A B' (t i) (c' i))
    have hc : (Finset.univ.erase i₀).card = k - 1 := by simp [Finset.card_erase_of_mem]
    have hm := MvPolynomial.totalDegree_mul
      (∏ i ∈ Finset.univ.erase i₀, (MvPolynomial.X (cspVar A B' (t i) (a' i)) : MvPolynomial _ R))
      (∏ i ∈ Finset.univ.erase i₀, MvPolynomial.X (cspVar A B' (t i) (c' i)))
    dsimp only [rest, polyDeg] at *; omega
  have hexcl := nsDerives_axiom_mem (exclPoly_mem_cspPolySys R A B' (t i₀) hi₀)
    (polyDeg_exclPoly_le R A B' (t i₀) (a' i₀) (c' i₀))
  have hkpos : 1 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i₀.isLt)
  have hmul := nsDerives_mono (show polyDeg rest + 2 ≤ 2 * k by omega) (nsDerives_mul_poly rest hexcl)
  convert hmul using 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  dsimp only [rest, exclPoly]; ring

private theorem nsDerives_tuple_bool (R : Type) [CommRing R] {σ' : RelSig}
    (A B' : RelStruct σ') {k : Nat} (t : Fin k → Fin A.dom) (a' : Fin k → Fin B'.dom) :
    NSDerivesAtDeg R (cspPolySys R A B') (2 * k + 1)
      ((∏ i : Fin k, MvPolynomial.X (cspVar A B' (t i) (a' i))) ^ 2 -
        ∏ i : Fin k, MvPolynomial.X (cspVar A B' (t i) (a' i))) := by
  have hgo : ∀ (s : Finset (Fin k)),
      NSDerivesAtDeg R (cspPolySys R A B') (2 * s.card + 1)
        ((∏ i ∈ s, MvPolynomial.X (cspVar A B' (t i) (a' i))) ^ 2 -
          ∏ i ∈ s, MvPolynomial.X (cspVar A B' (t i) (a' i))) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty, one_pow, sub_self]; exact nsDerives_zero _ _
    | insert x xs hx ih =>
        rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
        let Xx : MvPolynomial (Fin (A.dom * B'.dom)) R := MvPolynomial.X (cspVar A B' (t x) (a' x))
        let Pxs : MvPolynomial (Fin (A.dom * B'.dom)) R :=
          ∏ i ∈ xs, MvPolynomial.X (cspVar A B' (t i) (a' i))
        have hP : polyDeg Pxs ≤ xs.card := polyDeg_prod_X_le R xs _
        have hP2 : polyDeg (Pxs ^ 2) ≤ 2 * xs.card := by
          rw [sq]; have := MvPolynomial.totalDegree_mul Pxs Pxs; dsimp only [polyDeg] at *; omega
        have h1 := nsDerives_mono (show polyDeg (Pxs ^ 2) + 2 ≤ 2 * (xs.card + 1) + 1 by omega)
          (nsDerives_mul_poly (Pxs ^ 2) (nsDerives_bool (cspPolySys R A B') (cspVar A B' (t x) (a' x)) (le_refl 2)))
        have h2 := nsDerives_mono
          (show polyDeg Xx + (2 * xs.card + 1) ≤ 2 * (xs.card + 1) + 1 by
            have := polyDeg_X_le (R := R) (cspVar A B' (t x) (a' x))
            dsimp only [Xx]; omega)
          (nsDerives_mul_poly Xx ih)
        have hcomb := nsDerives_add h1 h2
        convert hcomb using 1; dsimp only [Xx, Pxs]; ring
  simpa using hgo Finset.univ

private theorem nsDerives_prod_sub_prod (R : Type) [CommRing R] {n B D : Nat}
    {ax : List (MvPolynomial (Fin n) R)} {α : Type} [DecidableEq α]
    (s : Finset α) (f g : α → MvPolynomial (Fin n) R)
    (hf : ∀ x ∈ s, polyDeg (f x) ≤ B) (hg : ∀ x ∈ s, polyDeg (g x) ≤ B)
    (hdiff : ∀ x ∈ s, NSDerivesAtDeg R ax D (f x - g x)) :
    NSDerivesAtDeg R ax (B * s.card + D) ((∏ x ∈ s, f x) - (∏ x ∈ s, g x)) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, sub_self]; exact nsDerives_zero _ _
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      have hPf : polyDeg (∏ x ∈ s, f x) ≤ B * s.card :=
        polyDeg_prod_le R s f fun x hx => hf x (Finset.mem_insert_of_mem hx)
      have hBstep : B * (s.card + 1) = B + B * s.card := by ring
      have h1 := nsDerives_mono (show polyDeg (∏ x ∈ s, f x) + D ≤ B * (s.card + 1) + D by omega)
        (nsDerives_mul_poly (∏ x ∈ s, f x) (hdiff a (Finset.mem_insert_self a s)))
      have h2 := nsDerives_mono
        (show polyDeg (g a) + (B * s.card + D) ≤ B * (s.card + 1) + D by
          have := hg a (Finset.mem_insert_self a s); omega)
        (nsDerives_mul_poly (g a) (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
          (fun x hx => hg x (Finset.mem_insert_of_mem hx))
          (fun x hx => hdiff x (Finset.mem_insert_of_mem hx))))
      have hcomb := nsDerives_add h1 h2
      convert hcomb using 1; ring

private noncomputable def ppTheta0 (R : Type) [CommRing R] {σ σ' : RelSig}
    {B : RelStruct σ} {B' : RelStruct σ'} (I : PPInterpWitness B B') (A : RelStruct σ')
    (w : Fin (ppExpandDom I A)) (b : Fin B.dom) : MvPolynomial (Fin (A.dom * B'.dom)) R :=
  match ppVertSpec I A w with
  | PPVertSpec.single v val =>
      ∑ b' : Fin B'.dom, if val b' = b then MvPolynomial.X (cspVar A B' v b') else 0
  | PPVertSpec.relC cIdx val =>
      ∑ a' : Fin (σ'.arity ((allConstraints A).get cIdx).1) → Fin B'.dom,
        if ha' : B'.rel ((allConstraints A).get cIdx).1 a' = true then
          if val a' ha' = b then
            ∏ i, MvPolynomial.X (cspVar A B' (((allConstraints A).get cIdx).2 i) (a' i))
          else 0
        else 0
  | PPVertSpec.const b₀ => if b₀ = b then 1 else 0

private theorem polyDeg_ppTheta0_le (R : Type) [CommRing R] {σ σ' : RelSig}
    {B : RelStruct σ} {B' : RelStruct σ'} (I : PPInterpWitness B B') (A : RelStruct σ')
    (w : Fin (ppExpandDom I A)) (b : Fin B.dom) :
    polyDeg (ppTheta0 R I A w b) ≤ max 1 σ'.maxArity := by
  dsimp only [ppTheta0]
  cases ppVertSpec I A w with
  | single v val =>
      refine le_trans (polyDeg_sum_le Finset.univ _) (Finset.sup_le fun b' _ => ?_)
      split_ifs; · exact le_trans (polyDeg_X_le _) (Nat.le_max_left _ _)
      · simp [polyDeg]
  | relC cIdx val =>
      refine le_trans (polyDeg_sum_le Finset.univ _) (Finset.sup_le fun a' _ => ?_)
      split_ifs
      · exact le_trans (polyDeg_prod_X_le R Finset.univ _)
          (by simpa using le_trans (σ'.arity_le_maxArity _) (Nat.le_max_right 1 _))
      · simp [polyDeg]
      · simp [polyDeg]
  | const b₀ => dsimp only; split_ifs <;> simp [polyDeg]

private theorem nsDerives_prod_sum_ite_of_pair_excl (R : Type) [CommRing R]
    {n k B_g D_mul : Nat} {ax : List (MvPolynomial (Fin n) R)} {β : Type}
    [Fintype β] [DecidableEq β] (hk : 0 < k)
    (P : Fin k → β → Prop) [∀ i, DecidablePred (P i)] (g : β → MvPolynomial (Fin n) R)
    (hBg : ∀ x, polyDeg (g x) ≤ B_g)
    (hexcl : ∀ x₁ x₂, x₁ ≠ x₂ → NSDerivesAtDeg R ax D_mul (g x₁ * g x₂))
    (hno_all : ∀ x : β, ¬ ∀ i : Fin k, P i x) :
    NSDerivesAtDeg R ax (B_g * (k - 2) + D_mul)
      (∏ i : Fin k, ∑ x : β, if P i x then g x else 0) := by
  rw [Fintype.prod_sum]
  refine nsDerives_sum Finset.univ _ fun xs _ => ?_
  by_cases hall : ∀ i : Fin k, P i (xs i)
  · have hdiff : ∃ i₁ i₂ : Fin k, xs i₁ ≠ xs i₂ := by
      by_contra hnone; push Not at hnone
      exact hno_all (xs ⟨0, hk⟩) fun i => by rw [← hnone i ⟨0, hk⟩]; exact hall i
    obtain ⟨i₁, i₂, hne⟩ := hdiff
    have hne_i : i₁ ≠ i₂ := fun heq => hne (by rw [heq])
    let restP : MvPolynomial (Fin n) R :=
      ∏ i ∈ (Finset.univ.erase i₁).erase i₂, if P i (xs i) then g (xs i) else 0
    have hrest_deg : polyDeg restP ≤ B_g * (k - 2) := by
      have hcard : ((Finset.univ.erase i₁).erase i₂).card = k - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_i.symm, Finset.mem_univ i₂⟩),
          Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_fin]; omega
      rw [← hcard]
      exact polyDeg_prod_le R _ _ fun i _ => by
        split_ifs
        · exact hBg _
        · simp [polyDeg]
    refine nsDerives_mono (show polyDeg restP + D_mul ≤ B_g * (k - 2) + D_mul by omega) ?_
    convert nsDerives_mul_poly restP (hexcl (xs i₁) (xs i₂) hne) using 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁),
      ← Finset.mul_prod_erase (Finset.univ.erase i₁) _
        (Finset.mem_erase.mpr ⟨hne_i.symm, Finset.mem_univ i₂⟩)]
    simp only [hall i₁, hall i₂, ↓reduceIte]; dsimp only [restP]; ring
  · push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])]; exact nsDerives_zero _ _

private theorem ppTheta_ns_valid (R : Type) [CommRing R] {σ σ' : RelSig}
    {B : RelStruct σ} {B' : RelStruct σ'} (I : PPInterpWitness B B') (A : RelStruct σ') :
    let E := ppInterpExpand I A
    let m := max 1 σ'.maxArity
    let D_ax := (σ.maxArity + 3) * m + 2
    let θ : Fin (E.dom * B.dom) → MvPolynomial (Fin (A.dom * B'.dom)) R := fun u =>
      ppTheta0 R I A (ppRep I A (cspVarVert E B u)) (cspVarVal E B u)
    (∀ u, polyDeg (θ u) ≤ m) ∧
    (∀ p ∈ cspPolySys R E B, NSDerivesAtDeg R (cspPolySys R A B') D_ax (MvPolynomial.bind₁ θ p)) ∧
    (∀ u, NSDerivesAtDeg R (cspPolySys R A B') D_ax (θ u ^ 2 - θ u)) := by
  intro E m D_ax θ
  have hm1 : 1 ≤ m := Nat.le_max_left _ _
  let D_eq := 2 * m + 1
  have h3m : 3 * m ≤ (σ.maxArity + 3) * m := Nat.mul_le_mul_right m (by omega)
  have hrel_lift : ∀ (cIdx : Fin (allConstraints A).length)
      (k : Fin (σ'.arity ((allConstraints A).get cIdx).1 * I.dim +
        (I.relFormula ((allConstraints A).get cIdx).1).numExist)) (b : Fin B.dom),
      NSDerivesAtDeg R (cspPolySys R A B') D_eq
        (ppTheta0 R I A (instRelArg I A cIdx k) b -
          ∑ a' : Fin (σ'.arity ((allConstraints A).get cIdx).1) → Fin B'.dom,
            if ha' : B'.rel ((allConstraints A).get cIdx).1 a' = true then
              if ppJoin (flattenBlock fun i => I.sec (a' i))
                  (ppRelWit I ((allConstraints A).get cIdx).1 a' ha') k = b then
                ∏ i, MvPolynomial.X (cspVar A B' (((allConstraints A).get cIdx).2 i) (a' i))
              else 0 else 0) := by
    intro cIdx k b
    let r' := ((allConstraints A).get cIdx).1; let t := ((allConstraints A).get cIdx).2
    have hAt : A.rel r' t = true := (mem_allConstraints_iff A _).mp (List.get_mem _ _)
    have har : σ'.arity r' ≤ m := le_trans (σ'.arity_le_maxArity r') (Nat.le_max_right 1 _)
    dsimp only [instRelArg, ppJoin, flattenBlock]
    by_cases hk : k.val < σ'.arity ((allConstraints A).get cIdx).1 * I.dim
    · simp only [hk, I.dim_pos, ↓reduceDIte]
      let i₀ : Fin (σ'.arity r') :=
        ⟨k.val / I.dim, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hk (Nat.mul_comm _ _))⟩
      let j₀ : Fin I.dim := ⟨k.val % I.dim, Nat.mod_lt k.val I.dim_pos⟩
      have hth : ppTheta0 R I A (ppBaseVert I A (t i₀) j₀) b =
          ∑ b' : Fin B'.dom, if I.sec b' j₀ = b then MvPolynomial.X (cspVar A B' (t i₀) b') else 0 := by
        dsimp only [ppTheta0]; rw [ppVertSpec_base]
      have hpart' : NSDerivesAtDeg R (cspPolySys R A B') D_eq
          (ppTheta0 R I A (ppBaseVert I A (t i₀) j₀) b *
            (1 - ∑ a' : Fin (σ'.arity r') → Fin B'.dom, ∏ i, MvPolynomial.X (cspVar A B' (t i) (a' i)))) := by
        have hpart := nsDerives_mul_poly (ppTheta0 R I A (ppBaseVert I A (t i₀) j₀) b)
          (nsDerives_neg (nsDerives_tuple_partition R A B' t))
        have := polyDeg_ppTheta0_le R I A (ppBaseVert I A (t i₀) j₀) b
        exact nsDerives_mono
          (show polyDeg (ppTheta0 R I A (ppBaseVert I A (t i₀) j₀) b) + max 1 (σ'.arity r') ≤ D_eq by
            dsimp only [D_eq]; omega)
          (by convert hpart using 1; ring)
      have hprod_eq : NSDerivesAtDeg R (cspPolySys R A B') D_eq
          (ppTheta0 R I A (ppBaseVert I A (t i₀) j₀) b *
              (∑ a' : Fin (σ'.arity r') → Fin B'.dom, ∏ i, MvPolynomial.X (cspVar A B' (t i) (a' i))) -
            ∑ a' : Fin (σ'.arity r') → Fin B'.dom, if ha' : B'.rel r' a' = true then
                if I.sec (a' i₀) j₀ = b then ∏ i, MvPolynomial.X (cspVar A B' (t i) (a' i)) else 0 else 0) := by
        rw [hth, Finset.sum_mul]
        have hrew : (∑ b' : Fin B'.dom,
              (if I.sec b' j₀ = b then (MvPolynomial.X (cspVar A B' (t i₀) b') : MvPolynomial _ R) else 0) *
                ∑ a' : Fin (σ'.arity r') → Fin B'.dom, ∏ i, MvPolynomial.X (cspVar A B' (t i) (a' i))) -
            (∑ a' : Fin (σ'.arity r') → Fin B'.dom, if ha' : B'.rel r' a' = true then
                if I.sec (a' i₀) j₀ = b then ∏ i, MvPolynomial.X (cspVar A B' (t i) (a' i)) else 0 else 0) =
            ∑ a' : Fin (σ'.arity r') → Fin B'.dom,
              ((∑ b' : Fin B'.dom,
                (if I.sec b' j₀ = b then MvPolynomial.X (cspVar A B' (t i₀) b') else 0) *
                  ∏ i, MvPolynomial.X (cspVar A B' (t i) (a' i))) -
                (if ha' : B'.rel r' a' = true then
                  if I.sec (a' i₀) j₀ = b then ∏ i, MvPolynomial.X (cspVar A B' (t i) (a' i)) else 0 else 0)) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, Finset.sum_sub_distrib]
        rw [hrew]; refine nsDerives_sum Finset.univ _ fun a' _ => ?_
        let restP : MvPolynomial (Fin (A.dom * B'.dom)) R :=
          ∏ i ∈ Finset.univ.erase i₀, MvPolynomial.X (cspVar A B' (t i) (a' i))
        have hrest_deg : polyDeg restP ≤ σ'.arity r' :=
          le_trans (polyDeg_prod_X_le R _ _) (by simp [Finset.card_erase_of_mem])
        have hsplit : ∑ b' : Fin B'.dom,
            (if I.sec b' j₀ = b then (MvPolynomial.X (cspVar A B' (t i₀) b') : MvPolynomial _ R) else 0) *
              ∏ i, MvPolynomial.X (cspVar A B' (t i) (a' i)) =
            (if I.sec (a' i₀) j₀ = b then restP * (MvPolynomial.X (cspVar A B' (t i₀) (a' i₀)) ^ 2 -
                MvPolynomial.X (cspVar A B' (t i₀) (a' i₀))) +
              ∏ i, MvPolynomial.X (cspVar A B' (t i) (a' i)) else 0) +
            ∑ b' ∈ Finset.univ.erase (a' i₀),
              if I.sec b' j₀ = b then restP * exclPoly R A B' (t i₀) b' (a' i₀) else 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (a' i₀))]; congr 1
          · split_ifs
            · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]; dsimp only [restP]; ring
            · rfl
          · refine Finset.sum_congr rfl fun b' _ => ?_
            split_ifs
            · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]; dsimp only [restP, exclPoly]; ring
            · simp
        rw [hsplit]
        have hexcl_sum : NSDerivesAtDeg R (cspPolySys R A B') D_eq
            (∑ b' ∈ Finset.univ.erase (a' i₀),
              if I.sec b' j₀ = b then restP * exclPoly R A B' (t i₀) b' (a' i₀) else 0) :=
          nsDerives_sum _ _ fun b' hb' => by
            split_ifs
            · exact nsDerives_mono (show polyDeg restP + 2 ≤ D_eq by dsimp only [D_eq]; omega)
                (nsDerives_mul_poly restP (nsDerives_axiom_mem
                  (exclPoly_mem_cspPolySys R A B' (t i₀) (Finset.mem_erase.mp hb').1)
                  (polyDeg_exclPoly_le _ _ _ _ _ _)))
            · exact nsDerives_zero _ _
        have hbool_t : NSDerivesAtDeg R (cspPolySys R A B') D_eq
            (if I.sec (a' i₀) j₀ = b then restP * (MvPolynomial.X (cspVar A B' (t i₀) (a' i₀)) ^ 2 -
              MvPolynomial.X (cspVar A B' (t i₀) (a' i₀))) else 0) := by
          split_ifs
          · exact nsDerives_mono (show polyDeg restP + 2 ≤ D_eq by dsimp only [D_eq]; omega)
              (nsDerives_mul_poly restP (nsDerives_bool _ _ (le_refl 2)))
          · exact nsDerives_zero _ _
        by_cases hrel : B'.rel r' a' = true
        · simp only [hrel, ↓reduceDIte]; convert nsDerives_add hbool_t hexcl_sum using 1; split_ifs <;> ring
        · have hfa : B'.rel r' a' = false := by cases h : B'.rel r' a' <;> simp [h] at hrel ⊢
          have hd0 : (if ha' : B'.rel r' a' = true then if I.sec (a' i₀) j₀ = b then
              (∏ i, MvPolynomial.X (cspVar A B' (t i) (a' i)) : MvPolynomial _ R) else 0 else 0) = 0 := by
            split_ifs; rfl
          rw [hd0, sub_zero]
          have hrf : NSDerivesAtDeg R (cspPolySys R A B') D_eq
              (if I.sec (a' i₀) j₀ = b then ∏ i, MvPolynomial.X (cspVar A B' (t i) (a' i)) else 0) := by
            split_ifs
            · exact nsDerives_axiom_mem (relForbidPoly_mem_cspPolySys R A B' r' t a' hAt hfa)
                (le_trans (polyDeg_relForbidPoly_le R A B' r' t a') (by dsimp only [D_eq]; omega))
            · exact nsDerives_zero _ _
          convert nsDerives_add (nsDerives_add hbool_t hrf) hexcl_sum using 1; split_ifs <;> ring
      convert nsDerives_add hpart' hprod_eq using 1; ring
    · simp only [hk, ↓reduceDIte]
      have hk_sub : k.val - σ'.arity ((allConstraints A).get cIdx).1 * I.dim <
          (I.relFormula ((allConstraints A).get cIdx).1).numExist := by have := k.isLt; omega
      have hth : ppTheta0 R I A (ppRelExistVert I A cIdx ⟨_, hk_sub⟩) b =
          ∑ a' : Fin (σ'.arity r') → Fin B'.dom, if ha' : B'.rel r' a' = true then
              if ppRelWit I r' a' ha' ⟨_, hk_sub⟩ = b then
                ∏ i, MvPolynomial.X (cspVar A B' (t i) (a' i)) else 0 else 0 := by
        dsimp only [ppTheta0]; rw [ppVertSpec_relExist]
      rw [hth, sub_self]; exact nsDerives_zero _ _
  have hppEqv_ns : ∀ {u w : Fin (ppExpandDom I A)} (b : Fin B.dom),
      ppEqv I A u w → NSDerivesAtDeg R (cspPolySys R A B') D_eq (ppTheta0 R I A u b - ppTheta0 R I A w b) := by
    have hedge : ∀ {u w : Fin (ppExpandDom I A)} (b : Fin B.dom),
        ppEqEdge I A u w → NSDerivesAtDeg R (cspPolySys R A B') D_eq (ppTheta0 R I A u b - ppTheta0 R I A w b) := by
      intro u w b he
      rcases he with ⟨v, a₁, a₂, ha, rfl, rfl⟩ | ⟨cIdx, a₁, a₂, ha, rfl, rfl⟩
      · have h1 : ∀ k, ppTheta0 R I A (instDomArg I A v k) b = ∑ b' : Fin B'.dom,
            if ppJoin (I.sec b') (ppDomWit I b') k = b then MvPolynomial.X (cspVar A B' v b') else 0 := fun k => by
          dsimp only [instDomArg, ppJoin, ppTheta0]; split_ifs <;> [rw [ppVertSpec_base]; rw [ppVertSpec_domExist]]
        rw [h1 a₁, h1 a₂, Finset.sum_congr rfl fun b' _ => by
          rw [of_decide_eq_true (ppDomWit_spec I b' (PPAtom.eq a₁ a₂) ha)], sub_self]
        exact nsDerives_zero _ _
      · have hsame : (∑ a' : Fin (σ'.arity ((allConstraints A).get cIdx).1) → Fin B'.dom,
            if ha' : B'.rel ((allConstraints A).get cIdx).1 a' = true then
              if ppJoin (flattenBlock fun i => I.sec (a' i)) (ppRelWit I _ a' ha') a₁ = b then
                (∏ i, MvPolynomial.X (cspVar A B' (((allConstraints A).get cIdx).2 i) (a' i)) :
                  MvPolynomial _ R) else 0 else 0) =
          (∑ a' : Fin (σ'.arity ((allConstraints A).get cIdx).1) → Fin B'.dom,
            if ha' : B'.rel ((allConstraints A).get cIdx).1 a' = true then
              if ppJoin (flattenBlock fun i => I.sec (a' i)) (ppRelWit I _ a' ha') a₂ = b then
                ∏ i, MvPolynomial.X (cspVar A B' (((allConstraints A).get cIdx).2 i) (a' i)) else 0 else 0) :=
          Finset.sum_congr rfl fun a' _ => by
            by_cases ha' : B'.rel ((allConstraints A).get cIdx).1 a' = true
            · simp only [ha', ↓reduceDIte]; rw [of_decide_eq_true (ppRelWit_spec I _ a' ha' (PPAtom.eq a₁ a₂) ha)]
            · split_ifs; rfl
        have hcomb := nsDerives_add (hrel_lift cIdx a₁ b) (nsDerives_neg (hrel_lift cIdx a₂ b))
        rw [hsame] at hcomb; convert hcomb using 1; ring
    intro u w b heqv; induction heqv with
    | refl => rw [sub_self]; exact nsDerives_zero _ _
    | tail _ hstep ih =>
        have hs : NSDerivesAtDeg R (cspPolySys R A B') D_eq (ppTheta0 R I A _ b - ppTheta0 R I A _ b) :=
          hstep.elim (hedge b) fun h' => by convert nsDerives_neg (hedge b h') using 1; ring
        convert nsDerives_add ih hs using 1; ring
  refine ⟨fun u => polyDeg_ppTheta0_le R I A _ _, ?_, fun u => ?_⟩
  · intro p hp; dsimp only [cspPolySys] at hp
    rcases List.mem_append.mp hp with h12 | hrel_p
    · rcases List.mem_append.mp h12 with hdom_p | hexcl_p
      · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hdom_p
        dsimp only [domainPoly]; rw [map_sub, map_sum, map_one]
        simp only [MvPolynomial.bind₁_X_right, θ, cspVarVert_cspVar, cspVarVal_cspVar]
        refine nsDerives_mono (show m ≤ D_ax by dsimp only [D_ax]; omega) ?_
        dsimp only [ppTheta0]; cases ppVertSpec I A (ppRep I A u) with
        | single v val =>
            rw [Finset.sum_comm]
            have h1 : (∑ b' : Fin B'.dom, ∑ b : Fin B.dom,
                if val b' = b then (MvPolynomial.X (cspVar A B' v b') : MvPolynomial _ R) else 0) - 1 =
                domainPoly R A B' v := by
              dsimp only [domainPoly]; congr 1; refine Finset.sum_congr rfl fun b' _ => ?_
              rw [Finset.sum_eq_single (val b') (fun _ _ hne => by simp [Ne.symm hne])
                (fun h => absurd (Finset.mem_univ _) h)]; simp
            rw [h1]
            exact nsDerives_axiom_mem (domainPoly_mem_cspPolySys R A B' v)
              (le_trans (polyDeg_domainPoly_le R A B' v) hm1)
        | relC cIdx val =>
            let r' := ((allConstraints A).get cIdx).1; let t := ((allConstraints A).get cIdx).2
            have hAt : A.rel r' t = true := (mem_allConstraints_iff A _).mp (List.get_mem _ _)
            have har : σ'.arity r' ≤ m := le_trans (σ'.arity_le_maxArity r') (Nat.le_max_right 1 _)
            rw [Finset.sum_comm]
            have h1 : (∑ a' : Fin (σ'.arity r') → Fin B'.dom, ∑ b : Fin B.dom,
                if ha' : B'.rel r' a' = true then if val a' ha' = b then
                    (∏ i, MvPolynomial.X (cspVar A B' (t i) (a' i)) : MvPolynomial _ R) else 0 else 0) - 1 =
                ((∑ a' : Fin (σ'.arity r') → Fin B'.dom, ∏ i, MvPolynomial.X (cspVar A B' (t i) (a' i))) - 1) -
                ∑ a' : Fin (σ'.arity r') → Fin B'.dom,
                  if B'.rel r' a' = false then relForbidPoly R A B' r' t a' else 0 := by
              have hsum : ∀ a', (∑ b : Fin B.dom, if ha' : B'.rel r' a' = true then if val a' ha' = b then
                    (∏ i, MvPolynomial.X (cspVar A B' (t i) (a' i)) : MvPolynomial _ R) else 0 else 0) =
                  (∏ i, MvPolynomial.X (cspVar A B' (t i) (a' i))) -
                  (if B'.rel r' a' = false then relForbidPoly R A B' r' t a' else 0) := fun a' => by
                by_cases ha' : B'.rel r' a' = true
                · simp only [ha', Bool.true_eq_false, ↓reduceDIte, ↓reduceIte, sub_zero]
                  rw [Finset.sum_eq_single (val a' ha') (fun _ _ hne => by simp [Ne.symm hne])
                    (fun h => absurd (Finset.mem_univ _) h)]; simp
                · have hfa : B'.rel r' a' = false := by cases h : B'.rel r' a' <;> simp [h] at ha' ⊢
                  rw [Finset.sum_eq_zero fun _ _ => by split_ifs; rfl]
                  simp only [hfa, ↓reduceIte, relForbidPoly]; ring
              rw [Finset.sum_congr rfl fun a' _ => hsum a', Finset.sum_sub_distrib]; ring
            rw [h1]
            refine nsDerives_sub (nsDerives_mono (show max 1 (σ'.arity r') ≤ m by omega)
                (nsDerives_tuple_partition R A B' t)) (nsDerives_sum Finset.univ _ fun a' _ => ?_)
            split_ifs with hfa
            · exact nsDerives_axiom_mem (relForbidPoly_mem_cspPolySys R A B' r' t a' hAt hfa)
                (le_trans (polyDeg_relForbidPoly_le R A B' r' t a') har)
            · exact nsDerives_zero _ _
        | const b₀ =>
            dsimp only
            rw [Finset.sum_eq_single b₀ (fun _ _ hne => by simp [Ne.symm hne])
              (fun h => absurd (Finset.mem_univ _) h)]
            simp only [↓reduceIte, sub_self]; exact nsDerives_zero _ _
      · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hexcl_p
        obtain ⟨b₁, _, hb₁⟩ := List.mem_flatMap.mp hu
        obtain ⟨b₂, _, hb₂⟩ := List.mem_filterMap.mp hb₁
        split_ifs at hb₂ with hne; injection hb₂ with hpeq; subst hpeq
        dsimp only [exclPoly]; rw [map_mul, MvPolynomial.bind₁_X_right, MvPolynomial.bind₁_X_right]
        simp only [θ, cspVarVert_cspVar, cspVarVal_cspVar]
        refine nsDerives_mono (show max 2 (2 * m) ≤ D_ax by dsimp only [D_ax]; omega) ?_
        dsimp only [ppTheta0]; cases ppVertSpec I A (ppRep I A u) with
        | single v val =>
            dsimp only; rw [Finset.sum_mul]; refine nsDerives_sum Finset.univ _ fun a₁ _ => ?_
            rw [Finset.mul_sum]; refine nsDerives_sum Finset.univ _ fun a₂ _ => ?_
            by_cases h1 : val a₁ = b₁ <;> by_cases h2 : val a₂ = b₂
            · simp only [h1, h2, ↓reduceIte]
              exact nsDerives_axiom_mem (exclPoly_mem_cspPolySys R A B' v
                  fun heq => hne (h1.symm.trans (by rw [heq]; exact h2)))
                (le_trans (polyDeg_exclPoly_le _ _ _ _ _ _) (Nat.le_max_left _ _))
            all_goals simp [h1, h2]; exact nsDerives_zero _ _
        | relC cIdx val =>
            dsimp only
            let r' := ((allConstraints A).get cIdx).1; let t := ((allConstraints A).get cIdx).2
            have har : σ'.arity r' ≤ m := le_trans (σ'.arity_le_maxArity r') (Nat.le_max_right 1 _)
            rw [Finset.sum_mul]; refine nsDerives_sum Finset.univ _ fun a₁ _ => ?_
            rw [Finset.mul_sum]; refine nsDerives_sum Finset.univ _ fun a₂ _ => ?_
            split_ifs with h1 hv1 h2 hv2
            all_goals first
              | (rw [mul_zero]; exact nsDerives_zero _ _)
              | (rw [zero_mul]; exact nsDerives_zero _ _)
              | (have hnea : a₁ ≠ a₂ := fun heq => by subst heq; exact hne (hv1.symm.trans hv2)
                 exact nsDerives_mono (show 2 * σ'.arity r' ≤ max 2 (2 * m) by omega)
                   (nsDerives_tuple_mul_excl R A B' t hnea))
        | const b₀ =>
            dsimp only; by_cases h1 : b₀ = b₁
            · subst h1; simp only [↓reduceIte, hne, mul_zero]; exact nsDerives_zero _ _
            · simp only [h1, ↓reduceIte, zero_mul]; exact nsDerives_zero _ _
    · obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hrel_p
      obtain ⟨tup, htup, hbtup⟩ := List.mem_flatMap.mp hr
      obtain ⟨a, ha_m, rfl⟩ := List.mem_map.mp hbtup
      have hEt : E.rel r tup = true := (List.mem_filter.mp htup).2
      have hBa : B.rel r a = false := by
        have h0 := (List.mem_filter.mp ha_m).2; cases h2 : B.rel r a <;> simp [h2] at h0 ⊢
      have har_r : σ.arity r ≤ σ.maxArity := σ.arity_le_maxArity r
      dsimp only [relForbidPoly]; rw [map_prod]
      simp only [MvPolynomial.bind₁_X_right, θ, cspVarVert_cspVar, cspVarVal_cspVar]
      simp only [E, ppInterpExpand, decide_eq_true_eq] at hEt
      have htel_deg : m * (Finset.univ : Finset (Fin (σ.arity r))).card + D_eq ≤ D_ax := by
        rw [Finset.card_fin]; have := Nat.mul_le_mul_right m har_r
        have : (σ.maxArity + 3) * m = σ.maxArity * m + 3 * m := by ring
        have : m * σ.arity r = σ.arity r * m := by ring
        dsimp only [D_eq, D_ax]; omega
      rcases hEt with ⟨v, args, hatom, rfl⟩ | ⟨cIdx, args, hatom, rfl⟩
      · have htel := nsDerives_prod_sub_prod R (Finset.univ : Finset (Fin (σ.arity r)))
          (fun i => ppTheta0 R I A (ppRep I A (ppRep I A (instDomArg I A v (args i)))) (a i))
          (fun i => ppTheta0 R I A (instDomArg I A v (args i)) (a i))
          (fun i _ => polyDeg_ppTheta0_le R I A _ _) (fun i _ => polyDeg_ppTheta0_le R I A _ _)
          (fun i _ => by rw [ppRep_idemp]; exact hppEqv_ns (a i) (ppEqv_symm I A (ppEqv_ppRep I A _)))
        have hbase : NSDerivesAtDeg R (cspPolySys R A B') D_ax
            (∏ i : Fin (σ.arity r), ppTheta0 R I A (instDomArg I A v (args i)) (a i)) := by
          have harg_eq : ∀ i, ppTheta0 R I A (instDomArg I A v (args i)) (a i) = ∑ b' : Fin B'.dom,
              if ppJoin (I.sec b') (ppDomWit I b') (args i) = a i then
                MvPolynomial.X (cspVar A B' v b') else 0 := fun i => by
            dsimp only [instDomArg, ppJoin, ppTheta0]; split_ifs <;> [rw [ppVertSpec_base]; rw [ppVertSpec_domExist]]
          simp_rw [harg_eq]; by_cases h0 : 0 < σ.arity r
          · refine nsDerives_mono (show 1 * (σ.arity r - 2) + 2 ≤ D_ax by
                have : σ.arity r ≤ σ.maxArity * m := le_trans har_r (by
                  calc σ.maxArity = σ.maxArity * 1 := (Nat.mul_one _).symm
                    _ ≤ σ.maxArity * m := Nat.mul_le_mul_left _ hm1)
                have : (σ.maxArity + 3) * m = σ.maxArity * m + 3 * m := by ring
                dsimp only [D_ax]; omega)
              (nsDerives_prod_sum_ite_of_pair_excl R h0
                (fun i b' => ppJoin (I.sec b') (ppDomWit I b') (args i) = a i)
                (fun b' => MvPolynomial.X (cspVar A B' v b')) (fun _ => polyDeg_X_le _)
                (fun _ _ hne => nsDerives_axiom_mem (exclPoly_mem_cspPolySys R A B' v hne)
                  (polyDeg_exclPoly_le _ _ _ _ _ _))
                (fun b₀ hall => by
                  have hBr := ppDomWit_spec I b₀ (PPAtom.rel r args) hatom
                  dsimp only [PPAtom.eval] at hBr; rw [funext hall, hBa] at hBr; cases hBr))
          · exfalso; have hBr := ppDomWit_spec I ⟨0, B'.dom_pos⟩ (PPAtom.rel r args) hatom
            dsimp only [PPAtom.eval] at hBr
            rw [show (fun i => ppJoin (I.sec ⟨0, B'.dom_pos⟩) (ppDomWit I ⟨0, B'.dom_pos⟩) (args i)) = a from
              funext fun i => absurd i.isLt (by omega), hBa] at hBr; cases hBr
        convert nsDerives_add (nsDerives_mono htel_deg htel) hbase using 1; ring
      · let r' := ((allConstraints A).get cIdx).1; let t := ((allConstraints A).get cIdx).2
        have hAt : A.rel r' t = true := (mem_allConstraints_iff A _).mp (List.get_mem _ _)
        have har : σ'.arity r' ≤ m := le_trans (σ'.arity_le_maxArity r') (Nat.le_max_right 1 _)
        let P_rel : Fin (σ.arity r) → (Fin (σ'.arity r') → Fin B'.dom) → Prop := fun i a' =>
          ∃ ha' : B'.rel r' a' = true, ppJoin (flattenBlock fun j => I.sec (a' j)) (ppRelWit I r' a' ha') (args i) = a i
        let lifted : Fin (σ.arity r) → MvPolynomial (Fin (A.dom * B'.dom)) R := fun i =>
          ∑ a' : Fin (σ'.arity r') → Fin B'.dom,
            if P_rel i a' then ∏ j, MvPolynomial.X (cspVar A B' (t j) (a' j)) else 0
        have hlifted_eq : ∀ i, lifted i = ∑ a' : Fin (σ'.arity r') → Fin B'.dom,
            if ha' : B'.rel r' a' = true then
              if ppJoin (flattenBlock fun j => I.sec (a' j)) (ppRelWit I r' a' ha') (args i) = a i then
                ∏ j, MvPolynomial.X (cspVar A B' (t j) (a' j)) else 0 else 0 := fun i =>
          Finset.sum_congr rfl fun a' _ => by
          by_cases ha' : B'.rel r' a' = true
          · by_cases hv : ppJoin (flattenBlock fun j => I.sec (a' j)) (ppRelWit I r' a' ha') (args i) = a i
            · have hp : P_rel i a' := ⟨ha', hv⟩; simp only [ha', hv, hp, ↓reduceDIte, ↓reduceIte]
            · have hp : ¬ P_rel i a' := fun ⟨_, h⟩ => hv h; simp only [ha', hv, hp, ↓reduceDIte, ↓reduceIte]
          · have hp : ¬ P_rel i a' := fun ⟨h, _⟩ => ha' h; split_ifs; rfl
        have hlifted_deg : ∀ i, polyDeg (lifted i) ≤ m := fun i =>
          le_trans (polyDeg_sum_le Finset.univ _) (Finset.sup_le fun a' _ => by
            split_ifs; · exact le_trans (polyDeg_prod_X_le R Finset.univ _) (by rw [Finset.card_fin]; exact har)
            · simp [polyDeg])
        have htel := nsDerives_prod_sub_prod R (Finset.univ : Finset (Fin (σ.arity r)))
          (fun i => ppTheta0 R I A (ppRep I A (ppRep I A (instRelArg I A cIdx (args i)))) (a i))
          lifted (fun i _ => polyDeg_ppTheta0_le R I A _ _) (fun i _ => hlifted_deg i)
          (fun i _ => by
            rw [ppRep_idemp, hlifted_eq i]
            convert nsDerives_add (hppEqv_ns (a i) (ppEqv_symm I A (ppEqv_ppRep I A (instRelArg I A cIdx (args i)))))
              (hrel_lift cIdx (args i) (a i)) using 1; ring)
        have hbase : NSDerivesAtDeg R (cspPolySys R A B') D_ax (∏ i : Fin (σ.arity r), lifted i) := by
          by_cases h0 : 0 < σ.arity r
          · refine nsDerives_mono (show m * (σ.arity r - 2) + 2 * σ'.arity r' ≤ D_ax by
                have := Nat.mul_le_mul_left m (le_trans (Nat.sub_le (σ.arity r) 2) har_r)
                have : (σ.maxArity + 3) * m = m * σ.maxArity + 3 * m := by ring
                dsimp only [D_ax]; omega)
              (nsDerives_prod_sum_ite_of_pair_excl R h0 P_rel (fun a' => ∏ j, MvPolynomial.X (cspVar A B' (t j) (a' j)))
                (fun _ => le_trans (polyDeg_prod_X_le R Finset.univ _) (by rw [Finset.card_fin]; exact har))
                (fun _ _ hne => nsDerives_tuple_mul_excl R A B' t hne)
                (fun a₀ hall => by
                  obtain ⟨ha', _⟩ := hall ⟨0, h0⟩
                  have hBr := ppRelWit_spec I r' a₀ ha' (PPAtom.rel r args) hatom
                  dsimp only [PPAtom.eval] at hBr; rw [show (fun i => ppJoin (flattenBlock fun j => I.sec (a₀ j))
                    (ppRelWit I r' a₀ ha') (args i)) = a from funext fun i => (hall i).2, hBa] at hBr; cases hBr))
          · rw [Finset.prod_eq_one fun i _ => absurd i.isLt (by omega)]
            have hall_f : ∀ a' : Fin (σ'.arity r') → Fin B'.dom, B'.rel r' a' = false := fun a' => by
              cases hr' : B'.rel r' a' with
              | false => rfl
              | true =>
                  exfalso; have hBr := ppRelWit_spec I r' a' hr' (PPAtom.rel r args) hatom
                  dsimp only [PPAtom.eval] at hBr
                  rw [show (fun i => ppJoin (flattenBlock fun j => I.sec (a' j))
                      (ppRelWit I r' a' hr') (args i)) = a from funext fun i => absurd i.isLt (by omega),
                    hBa] at hBr; cases hBr
            have h1 := nsDerives_mono (show max 1 (σ'.arity r') ≤ D_ax by dsimp only [D_ax]; omega)
              (nsDerives_neg (nsDerives_tuple_partition R A B' t))
            have h2 : NSDerivesAtDeg R (cspPolySys R A B') D_ax
                (∑ a' : Fin (σ'.arity r') → Fin B'.dom, relForbidPoly R A B' r' t a') :=
              nsDerives_sum Finset.univ _ fun a' _ =>
                nsDerives_axiom_mem (relForbidPoly_mem_cspPolySys R A B' r' t a' hAt (hall_f a'))
                  (le_trans (polyDeg_relForbidPoly_le _ _ _ _ _ _) (by dsimp only [D_ax]; omega))
            convert nsDerives_add h1 h2 using 1; dsimp only [relForbidPoly]; ring
        convert nsDerives_add (nsDerives_mono htel_deg htel) hbase using 1; ring
  · dsimp only [θ]
    refine nsDerives_mono (show max 2 (2 * m + 1) ≤ D_ax by dsimp only [D_ax]; omega) ?_
    dsimp only [ppTheta0]; cases ppVertSpec I A (ppRep I A (cspVarVert E B u)) with
    | single v val =>
        dsimp only; rw [sum_ite_sq_sub_eq R (fun b' : Fin B'.dom => val b' = cspVarVal E B u)]
        refine nsDerives_add (nsDerives_sum Finset.univ _ fun b' _ => ?_)
          (nsDerives_sum Finset.univ _ fun b₁ _ => nsDerives_sum Finset.univ _ fun b₂ _ => ?_)
        · split_ifs; · exact nsDerives_bool _ _ (Nat.le_max_left _ _)
          · exact nsDerives_zero _ _
        · split_ifs with hc
          · exact nsDerives_axiom_mem (exclPoly_mem_cspPolySys R A B' v hc.1)
              (le_trans (polyDeg_exclPoly_le _ _ _ _ _ _) (Nat.le_max_left _ _))
          · exact nsDerives_zero _ _
    | relC cIdx val =>
        dsimp only
        let r' := ((allConstraints A).get cIdx).1; let t := ((allConstraints A).get cIdx).2
        have har : σ'.arity r' ≤ m := le_trans (σ'.arity_le_maxArity r') (Nat.le_max_right 1 _)
        let f : (Fin (σ'.arity r') → Fin B'.dom) → Prop := fun a' =>
          ∃ ha' : B'.rel r' a' = true, val a' ha' = cspVarVal E B u
        have hsum_eq : (∑ a' : Fin (σ'.arity r') → Fin B'.dom, if ha' : B'.rel r' a' = true then
              if val a' ha' = cspVarVal E B u then
                (∏ i, MvPolynomial.X (cspVar A B' (t i) (a' i)) : MvPolynomial _ R) else 0 else 0) =
            ∑ a' : Fin (σ'.arity r') → Fin B'.dom, if f a' then ∏ i, MvPolynomial.X (cspVar A B' (t i) (a' i)) else 0 :=
          Finset.sum_congr rfl fun a' _ => by
            by_cases ha' : B'.rel r' a' = true
            · by_cases hv : val a' ha' = cspVarVal E B u
              · have hf : f a' := ⟨ha', hv⟩; simp only [ha', hv, hf, ↓reduceDIte, ↓reduceIte]
              · have hf : ¬ f a' := fun ⟨_, h⟩ => hv h; simp only [ha', hv, hf, ↓reduceDIte, ↓reduceIte]
            · have hf : ¬ f a' := fun ⟨h, _⟩ => ha' h; split_ifs; rfl
        rw [hsum_eq, sum_ite_sq_sub_eq R f]
        refine nsDerives_add (nsDerives_sum Finset.univ _ fun a' _ => ?_)
          (nsDerives_sum Finset.univ _ fun a₁ _ => nsDerives_sum Finset.univ _ fun a₂ _ => ?_)
        · split_ifs
          · exact nsDerives_mono (show 2 * σ'.arity r' + 1 ≤ max 2 (2 * m + 1) by omega)
              (nsDerives_tuple_bool R A B' t a')
          · exact nsDerives_zero _ _
        · split_ifs with hc
          · exact nsDerives_mono (show 2 * σ'.arity r' ≤ max 2 (2 * m + 1) by omega)
              (nsDerives_tuple_mul_excl R A B' t hc.1)
          · exact nsDerives_zero _ _
    | const b₀ =>
        dsimp only; split_ifs <;>
          (simp only [one_pow, zero_pow (by decide : 2 ≠ 0), sub_self]; exact nsDerives_zero _ _)

end PPThetaLocal

/-- **Atserias–Ochremiak (2019, Section 8) Real `SoS` Invariance under `pp`-Interpretations
(`ppInterp_preserves_realSoS`):**
any `PPInterpWitness B B'` lifts every `RealSoSRefutation (cspPolySys ℝ (ppInterpExpand I A) B)`
to a `RealSoSRefutation (cspPolySys ℝ A B')` with linear degree overhead `m * d + C`. -/
theorem ppInterp_preserves_realSoS {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (A : RelStruct σ')
    (π : RealSoSRefutation (cspPolySys ℝ (ppInterpExpand I A) B)) :
    let m := max 1 σ'.maxArity
    let C := (σ.maxArity + 3) * m + 2 + max B'.dom 2
    ∃ π' : RealSoSRefutation (cspPolySys ℝ A B'), π'.deg ≤ m * π.deg + C := by
  intro m C
  obtain ⟨hdeg, hax, hbool⟩ := ppTheta_ns_valid ℝ I A
  obtain ⟨π', hπ'⟩ := realSoS_subst_deg_le _ hdeg hax hbool π
  refine ⟨π', le_trans hπ' ?_⟩
  dsimp only [C, m]
  omega

/-! ## Section 3: `PC_ℝ ⋈ SA` Incomparability & Prime-Field / Composite-Modulus Separations -/

/-- **`PC_ℝ` vs. `SA` Incomparability & Prime-Field / `LIN_6` Separations
(`pc_real_vs_sa_incomparability`):**
1. **`SA` exponentially beats `PC_ℝ` (`gtCNF n`):** `SA` refutes `gtCNF n` in polynomial term
   count (`≤ (4 n² + 3) (3 n³ + n)`), while `PCProof ℝ` requires monomial size
   `≥ 2 ^ (n - 1) + 1` (`gtCNF_pc_exp_lb`).
2. **`PC_ℝ` & degree-`12` `RealSoS` exponentially beat `AlgNS_ℝ` (`pyrLiftCNF h`):** `PCProof ℝ`
   refutes `pyrLiftCNF h hh` in degree `≤ 6` (`RealSoS` degree `≤ 12` via Berkholz '18) and
   quadratic size, whereas `AlgNSRefutation ℝ` requires degree `≥ h` and size `≥ 2 ^ ((h - 3) / 3)`.
3. **`PC_{𝔽_p}` vs. `SA`/`SoS` & Composite `LIN_6`:** `lin_p_poly_pc_over_fp` solves `LIN_2`/`LIN_3`
   in `O(1)` `PC_{𝔽_p}` degree while `SA` and `SoS` require `Ω(n)` degree and `2 ^ Ω(n)` size, and
   `LIN_6` is decided by CRT Gaussian elimination while defeating `SA` and `PC_{𝔽_p}` for every
   prime `p` simultaneously. -/
theorem pc_real_vs_sa_incomparability :
    (∀ n : Nat, 1 ≤ n →
      (∃ σ : SAProof (gtCNF n), σ.denom = 1 ∧
        σ.termCount ≤ (4 * (n * n) + 3) * (3 * n ^ 3 + n)) ∧
      (∀ π : PCProof ℝ ((gtCNF n).map (clausePoly ℝ)), 2 ^ (n - 1) + 1 ≤ π.size)) ∧
    (∀ (h : Nat) (hh : 1 ≤ h),
      (∃ π_pc : PCProof ℝ ((pyrLiftCNF h hh).map (clausePoly ℝ)),
        π_pc.deg ≤ 6 ∧ π_pc.size ≤ 23000 * tri h + 11000 ∧
        ∃ π_sos : RealSoSRefutation ((pyrLiftCNF h hh).map (clausePoly ℝ)),
          π_sos.deg ≤ 12 ∧ π_sos.sqTerms.length ≤ π_pc.steps.length) ∧
      (∀ π_ns : AlgNSRefutation ℝ ((pyrLiftCNF h hh).map (clausePoly ℝ)),
        h ≤ π_ns.deg ∧ 2 ^ ((h - 3) / 3) ≤ π_ns.size)) ∧
    ((∃ C : Nat, 1 ≤ C ∧ ∀ n : Nat, C ≤ n →
      (∀ π : SAProof (cspToCNF (expanderMod2CSP n)),
        n / C < π.degree ∧ 2 ^ (n / C) ≤ π.termCount ∧ 2 ^ (n / C) ≤ π.size) ∧
      (∀ π : SoSProof (cspToCNF (expanderMod2CSP n)),
        n / C < π.degree ∧ 2 ^ (n / C) ≤ π.monomialSize ∧ 2 ^ (n / C) ≤ π.size) ∧
      (∀ π : SAProof (cspToCNF (expanderMod3CSP n)),
        n / C < π.degree ∧ 2 ^ (n / C) ≤ π.termCount ∧ 2 ^ (n / C) ≤ π.size) ∧
      (∀ π : SoSProof (cspToCNF (expanderMod3CSP n)),
        n / C < π.degree ∧ 2 ^ (n / C) ≤ π.monomialSize ∧ 2 ^ (n / C) ≤ π.size)) ∧
     (type_of% @lin6_crt_poly_vs_pc_separation)) := by
  refine ⟨fun n hn => ⟨?_, fun π => gtCNF_pc_exp_lb ℝ n hn π⟩,
    fun h hh => ⟨?_, fun π_ns => ⟨pyrLiftCNF_ns_linear_deg_lb ℝ h hh π_ns,
      pyrLiftCNF_ns_exp_size_lb ℝ h hh π_ns⟩⟩, ⟨?_, lin6_crt_poly_vs_pc_separation⟩⟩
  · obtain ⟨π_dag, hsz⟩ := gtCNF_dagRes_poly_ub n hn
    have hsa := sa_simulates_dagRes_size_and_width π_dag
    refine ⟨dagResToSA π_dag, hsa.1, le_trans hsa.2.2.1 ?_⟩
    exact Nat.mul_le_mul_left (4 * (n * n) + 3) hsz
  · obtain ⟨π_pc, hdeg, hsz⟩ := pyrLiftCNF_pc_deg6_poly_size ℝ h hh
    obtain ⟨π_sos, hsos_deg, hsos_len⟩ := berkholz_sos_simulates_pc_real π_pc
    exact ⟨π_pc, hdeg, hsz, π_sos, le_trans hsos_deg (by omega), hsos_len⟩
  · obtain ⟨C, hC, hbase⟩ := lin2_lin3_exp_dagRes_sa_sos_pc_lb.1
    refine ⟨C, hC, fun n hn => ?_⟩
    obtain ⟨_, _, _, hsa2, hsos2, _, _, hsa3, hsos3, _⟩ := hbase n hn
    exact ⟨hsa2, hsos2, hsa3, hsos3⟩

/-! ## Section 4: `CLRS '16` (`SA → LP-EF`) Transfer & `SDP-EF` / `Lasserre` Bridge -/

/-- A `d`-junta-supported LP extended formulation refutation (`JuntaLPEFRefutation d cnf`)
with `m` nonnegative extended variables whose columns decompose into nonnegative combinations of
`≤ d`-junta clause/slack multipliers summing to `-denom < 0`. -/
structure JuntaLPEFRefutation {n : Nat} (d : Nat) (cnf : CNF n) where
  -- Positive normalizing denominator.
  denom : Nat
  denom_pos : 0 < denom
  -- Clause-polynomial junta terms.
  axTerms : List (SAAxiomTerm n)
  -- Pure junta slack terms.
  juntaTerms : List (SAJuntaTerm n)
  -- Degree bound `≤ d` across all junta and clause multipliers.
  deg_le : saCombDegree axTerms juntaTerms ≤ d
  -- All referenced clauses belong to `cnf`.
  clauses_valid : axTerms.all (fun t => decide (t.clause ∈ cnf)) = true
  -- Exact LP dual refutation identity summing to `-denom`.
  refutes : (saCombPoly axTerms juntaTerms).equivBool (MLPoly.const n (-(denom : Int))) = true

/-- Compile any `JuntaLPEFRefutation d cnf` into an `SAProof cnf` of degree `≤ d`. -/
def saProof_of_juntaLPEF {n d : Nat} {cnf : CNF n} (L : JuntaLPEFRefutation d cnf) :
    SAProof cnf where
  denom := L.denom
  denom_pos := L.denom_pos
  axiomTerms := L.axTerms
  juntaTerms := L.juntaTerms
  clauses_valid := L.clauses_valid
  refutes := L.refutes

/-- Degree of `saProof_of_juntaLPEF L` is bounded by `d`. -/
theorem saProof_of_juntaLPEF_deg_le {n d : Nat} {cnf : CNF n}
    (L : JuntaLPEFRefutation d cnf) : (saProof_of_juntaLPEF L).degree ≤ d :=
  L.deg_le

/-- Weak LP duality: every degree-`D` `SAPseudoExpectation D cnf` blocks all `JuntaLPEFRefutation`
refutations of degree `d ≤ D`. -/
theorem sa_pseudoExpectation_blocks_juntaLPEF {n D d : Nat} {cnf : CNF n}
    (E : SAPseudoExpectation D cnf) (hd : d ≤ D) (L : JuntaLPEFRefutation d cnf) : False :=
  sa_pseudoExpectation_blocks_sa_refutation E (saProof_of_juntaLPEF L)
    (le_trans (saProof_of_juntaLPEF_deg_le L) hd)

/-- Chan–Lee–Raghavendra–Steurer (*J. ACM* 2016, `doi:10.1145/2811255`) compression witness for a
size-`r` (`1 ≤ r`) symmetric / junta-approximated LP extended formulation: `D` rounds of `SA`
enforce `(D : ℝ) ≤ C * (Real.log (r : ℝ) / Real.log (n : ℝ))`. -/
structure CLRS16LPCompression (n D r : Nat) where
  -- Strictly positive LP size `1 ≤ r`.
  r_pos : 1 ≤ r
  -- Strictly super-unit variable count `2 ≤ n`.
  n_ge2 : 2 ≤ n
  -- Compression constant `C > 0`.
  C : ℝ
  -- Positivity of `C`.
  C_pos : 0 < C
  -- CLRS '16 junta-to-LP size compression `(D : ℝ) ≤ C * log r / log n`.
  deg_le_log_ratio : (D : ℝ) ≤ C * Real.log (r : ℝ) / Real.log (n : ℝ)

/-- **`CLRS '16` `SA_D → n^{Ω(D)}` LP Extended-Formulation Size Lower Bound
(`clrs16_sa_degree_to_lp_ef_size_lb`):**
every `CLRS16LPCompression n D r` implies `(n : ℝ) ^ ((D : ℝ) / C) ≤ (r : ℝ)`. -/
theorem clrs16_sa_degree_to_lp_ef_size_lb {n D r : Nat} (K : CLRS16LPCompression n D r) :
    (n : ℝ) ^ ((D : ℝ) / K.C) ≤ (r : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one K.r_pos)
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by
    have hn2 := K.n_ge2
    have : (1 : Nat) < n := by omega
    exact_mod_cast this
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans zero_lt_one hn_gt1
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hlog_lb : ((D : ℝ) / K.C) * Real.log (n : ℝ) ≤ Real.log (r : ℝ) := by
    have h1 := K.deg_le_log_ratio
    rw [le_div_iff₀ hlogn_pos] at h1
    rw [div_mul_eq_mul_div, div_le_iff₀ K.C_pos]
    linarith
  rw [Real.rpow_def_of_pos hn_pos, mul_comm]
  calc Real.exp ((D : ℝ) / K.C * Real.log (n : ℝ))
      ≤ Real.exp (Real.log (r : ℝ)) := Real.exp_le_exp.mpr hlog_lb
    _ = (r : ℝ) := Real.exp_log hr_pos

/-- **`CLRS '16` CSP `SA`-to-`LP-EF` Lower-Bound Transfer (`clrs16_csp_sa_to_lp_ef_lb`):**
any finite template `B` with `AllFieldLinearLB B` (in particular `threeSatStruct`,
`oneInThreeStruct`, `nae3SatStruct`, `kColorStruct k hk` for `3 ≤ k`, `lin2_8Struct`,
`lin3_8Struct`, and composite `lin6_8Struct`) rejects all degree-`≤ n / C` `JuntaLPEFRefutation`
refutations and lifts `D = n / C` to `n ^ (n / (C * K.C))` LP extended-formulation lower bounds. -/
theorem clrs16_csp_sa_to_lp_ef_lb {σ : RelSig} {B : RelStruct σ} (hlb : AllFieldLinearLB B) :
    ∃ C : Nat, 1 ≤ C ∧ ∀ n : Nat, max 2 C ≤ n →
      ∃ A : RelStruct σ,
        CSPUnsat A B ∧
        (∀ d : Nat, d ≤ n / C → IsEmpty (JuntaLPEFRefutation d (cspCNF A B))) ∧
        (∀ r : Nat, ∀ K : CLRS16LPCompression n (n / C) r,
          (n : ℝ) ^ (((n / C : Nat) : ℝ) / K.C) ≤ (r : ℝ)) := by
  obtain ⟨C, hC, hall⟩ := hlb
  refine ⟨C, hC, fun n hn => ?_⟩
  obtain ⟨A, hu, _, _, hsa, _, _⟩ := hall ℝ n (le_trans (le_max_right 2 C) hn)
  refine ⟨A, hu, fun d hd => ⟨fun L => ?_⟩, fun r K => clrs16_sa_degree_to_lp_ef_size_lb K⟩
  have hdeg := saProof_of_juntaLPEF_deg_le L
  have hgt := hsa (saProof_of_juntaLPEF L)
  omega

/-- **Complete `CLRS '16` CSP + `LRS '15` / `KMR '17` `SDP-EF` + Roberson–Seppelt `Lasserre`
Bridge (`lpef_vs_sdpef_and_lasserre_synthesis`):**
pairs `clrs16_csp_sa_to_lp_ef_lb` across all non-Siggers cores and `lin6_8Struct` with
`sepMat4_psd_rank_two_vs_nn_rank_ge_four`, `lrs15_expander_sdp_ef_lb`,
`kmr17_pseudo_calibration_sdp_ef_lb`, and `roberson_seppelt_sa3k_implies_lasserre_k`. -/
theorem lpef_vs_sdpef_and_lasserre_synthesis :
    (type_of% (@clrs16_csp_sa_to_lp_ef_lb _ threeSatStruct threeSat_all_field_linear_lb)) ∧
    (type_of% (@clrs16_csp_sa_to_lp_ef_lb _ oneInThreeStruct oneInThree_all_field_linear_lb)) ∧
    (type_of% (@clrs16_csp_sa_to_lp_ef_lb _ nae3SatStruct nae3Sat_all_field_linear_lb)) ∧
    (∀ k : Nat, (hk : 3 ≤ k) →
      ∃ C : Nat, 1 ≤ C ∧ ∀ n : Nat, max 2 C ≤ n →
        ∃ A : RelStruct kColorSig,
          CSPUnsat A (kColorStruct k hk) ∧
          (∀ d : Nat, d ≤ n / C →
            IsEmpty (JuntaLPEFRefutation d (cspCNF A (kColorStruct k hk))))) ∧
    (type_of% (@clrs16_csp_sa_to_lp_ef_lb _ lin6_8Struct lin6_all_field_linear_lb)) ∧
    (Nonempty (PSDFactorization sepMat4 2) ∧
      ∀ k : Nat, k ≤ 3 → ¬ Nonempty (NonnegFactorization sepMat4 k)) ∧
    (∀ (k : Nat), 1 ≤ k → ∀ {n₀ : Nat} (G H : SimpleGraphSpec n₀),
      DuplicatorWinsBijPebble G H (3 * k) → Nonempty (LasserreLevelSolution G H k)) := by
  refine ⟨clrs16_csp_sa_to_lp_ef_lb threeSat_all_field_linear_lb,
    clrs16_csp_sa_to_lp_ef_lb oneInThree_all_field_linear_lb,
    clrs16_csp_sa_to_lp_ef_lb nae3Sat_all_field_linear_lb,
    fun k hk => ?_,
    clrs16_csp_sa_to_lp_ef_lb lin6_all_field_linear_lb,
    sepMat4_psd_rank_two_vs_nn_rank_ge_four,
    fun k hk _ G H h => roberson_seppelt_sa3k_implies_lasserre_k hk h⟩
  obtain ⟨C, hC, h⟩ := clrs16_csp_sa_to_lp_ef_lb (kColor_all_field_linear_lb k hk)
  refine ⟨C, hC, fun n hn => ?_⟩
  obtain ⟨A, hu, hj, _⟩ := h n hn
  exact ⟨A, hu, hj⟩

end PNP.BerkholzPCSoSSASeparationCore
