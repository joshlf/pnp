/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.AlonUnionSuperadditivityCore
import PNP.ShannonZeroErrorFeedbackCore
import PNP.IndexCodingConfusionAndMinrankGapCore
import PNP.TardosLovaszThetaMonotoneFunction
import PNP.LovaszThetaSDPInterpolation
import PNP.KornerHypergraphEntropyCore
import PNP.CommunicationComplexityClassesCore
import PNP.MatchingVectorBBR94CodesCore
import PNP.GrandBarrierSynthesis

/-!
# Zero-Error Information Theory, Index Coding, and Complexity Barrier Atlas

Unifies the three core zero-error information-theory and index-coding modules
(`PNP.AlonUnionSuperadditivityCore`, `PNP.ShannonZeroErrorFeedbackCore`, and
`PNP.IndexCodingConfusionAndMinrankGapCore`) with six live complexity-theoretic foundations in
the repository, with **zero direct `Mathlib.*` imports**:

1. **Lovász Theta SDP Bridge (`PNP.TardosLovaszThetaMonotoneFunction` &
   `PNP.LovaszThetaSDPInterpolation`):** Maps any finite graph `G : FinGraph (Fin n)` to its
   complement edge assignment `complEdgeAssign G : Assignment (n * n)`, proves that every
   rational SOS-PSD Lovász–Schrijver witness `IsLovaszThetaMat n (complEdgeAssign G) M` casts to
   a real GLS theta matrix `IsGLSThetaMat G`, and derives the universal comparison
   `lovaszThetaVal n (complEdgeAssign G) ≤ lovaszThetaSDP G`. Specializes this bound to the
   pentagon `C_5` (`≤ √5`) and the `27`-vertex Schläfli graph `G_{27}` (`≤ 3`), pairing Lovász
   theta's disjoint-union additivity (`ϑ(G + H) = ϑ(G) + ϑ(H)`) and Shannon capacity's
   super-additivity (`Θ(2 G_{27} + G_{27}^c) ≥ 6√5 > 13`) with Tardos's exponential monotone
   circuit lower bound (`tardosFn_monotone_circuit_exp_lb`) and quadratic-size monotone SDP
   separation (`lsPlus_msdp_vs_monotone_real_separation`).
2. **Körner Hypergraph Entropy & Confusion-Graph Coloring Bridge
   (`PNP.KornerHypergraphEntropyCore`):** Embeds every finite graph `G : FinGraph V` into a
   `2`-uniform `Hypergraph V`, proves exact independence-set correspondence, and proves that
   every `t`-block index code caps Körner hypergraph entropy of the confusion graph `Γ_t(D)`:
   `H(Γ_t(D), P) ≤ β_t(D)` for every distribution `P : FinDist (BlockMsg n t)`. Pairs this with
   `Körner–Marton '79` modulo-2 sum compression (`2 h₂(1/8) < 11/10 < 3/2 < 1 + h₂(1/8)`) and
   hypergraph-entropy subadditivity (`hypergraphEntropy_union_le`).
3. **Interactive Communication & Feedback Bridge (`PNP.CommunicationComplexityClassesCore`):**
   Unifies Shannon's interactive zero-error feedback advantage (`Θ_FB(C_5) = 5/2 > 26^{1/4} > √5
   = Θ(C_5)`) and block index coding (`β_2(C_5) ≤ 5 < 6 = 2 minRk`) with the Babai–Frankl–Simon
   communication complexity hierarchy and Aho–Ullman–Yannakakis collapse (`bfs_inclusion_chain`,
   `pcc_eq_npcc_inter_conpcc`).
4. **Algebraic Rank vs. Nonlinear / Composite Coding Bridge
   (`PNP.MatchingVectorBBR94CodesCore`):** Connects the universal prime-field scalar linear
   minrank walls (`minRk_𝔽(C_5) = 3` for every field `𝔽`, `Haviv–Langberg '12` random-graph
   minrank lower bounds) and nonlinear/block escape with the prime-vs-composite Matching-Vector
   code separation (`bbr94_mv_composite_vs_prime_synthesis`).
5. **Unconditional Panorama & Isolated Peano-Consistency Capstone
   (`PNP.GrandBarrierSynthesis`):** Packages an unconditional Peano-free atlas
   (`zeroError_indexCoding_unconditional_atlas`) alongside a single isolated capstone theorem
   (`zeroError_indexCoding_grand_barrier_capstone`) carrying
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.

## Attribution and Distinction from Prior External Formalizations

This atlas builds on and credits prior public Lean 4 formalizations without duplicating them:
- `https://github.com/0thernes/zero-error-torus-frontier` (`HaemersParadox.lean`,
  `WorldRecords.lean`, `SeparationCalculus.lean`),
- `https://github.com/0thernes/coded-pir-mlwe-complexity-lab` (`ShannonCapacity.lean`),
- `https://github.com/google-deepmind/formal-papers` (`ShannonPower.lean`,
  `IndexCoding/{Basic,Generalized,MinRank,MAIS}.lean`,
  `Entropy/GraphEntropy/{Korner,AlonOrlitsky}.lean`,
  `Entropy/PolymatroidCone/AhlswedeKorner.lean`, `NetworkInformation/SlepianWolfMac.lean`),
- `https://github.com/facebookresearch/atlas-lean` (`CycleShannonBounds.lean`,
  `ShannonCapacityPentagon.lean`, `SlepianWolf.lean`),
- `https://github.com/cslib-community/cslib-frontier` (`LovaszTheta.lean`,
  `ShannonCapacity.lean`).
-/

namespace PNP.ZeroErrorAndIndexCodingAtlas

open scoped BigOperators
open PNP.FiniteSearch
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.AlonUnionSuperadditivityCore
open PNP.ShannonZeroErrorFeedbackCore
open PNP.IndexCodingConfusionAndMinrankGapCore
open PNP.TardosLovaszThetaMonotoneFunction
open PNP.LovaszThetaSDPInterpolation
open PNP.HypergraphEntropy
open PNP.CommunicationComplexityClassesCore
open PNP.MatchingVectorBBR94CodesCore
open PNP.MonotoneKWAndRazborovBarrier
open PNP.PudlakRealMonotoneCore
open PNP.AlonBoppanaSunflowerApproxCore
open PNP.LSPlusProtectionAndPHPLowerBound
open PNP.SheraliAdamsCore

/-! ## Section 1: Lovász Theta Real-vs-Rational SDP Bridge (`Tardos` & `LS+`) -/

section LovaszThetaBridge

/-- Complement edge assignment `complEdgeAssign G : Assignment (n * n)` placing an edge in `z`
between `u` and `v` whenever `G` has NO edge between `u` and `v`. -/
def complEdgeAssign {n : Nat} (G : FinGraph (Fin n)) : Assignment (n * n) := fun idx =>
  if h : n = 0 then false
  else
    let u : Fin n := ⟨idx.val / n, Nat.div_lt_of_lt_mul idx.isLt⟩
    let v : Fin n := ⟨idx.val % n, Nat.mod_lt idx.val (Nat.pos_of_ne_zero h)⟩
    !G.adj u v

/-- Evaluating `complEdgeAssign G` on `edgeVar n u v` yields `!G.adj u v`. -/
theorem complEdgeAssign_edgeVar {n : Nat} (G : FinGraph (Fin n)) (u v : Fin n) :
    complEdgeAssign G (edgeVar n u v) = !G.adj u v := by
  have hn : n ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le u.val) u.isLt)
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  unfold complEdgeAssign edgeVar
  simp only [hn, ↓reduceDIte]
  have hdiv : (u.val * n + v.val) / n = u.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt v.isLt, Nat.add_zero]
  have hmod : (u.val * n + v.val) % n = v.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
  have hu : (⟨(u.val * n + v.val) / n, Nat.div_lt_of_lt_mul (edgeVar n u v).isLt⟩ : Fin n) = u :=
    Fin.ext hdiv
  have hv : (⟨(u.val * n + v.val) % n, Nat.mod_lt _ hpos⟩ : Fin n) = v :=
    Fin.ext hmod
  simp only [hu, hv]

/-- Cliques of `complEdgeAssign G` correspond identically to independent sets of `G`. -/
theorem hasClique_complEdgeAssign_iff_indep {n k : Nat} (G : FinGraph (Fin n)) :
    hasClique n k (complEdgeAssign G) ↔
      ∃ S : Finset (Fin n), S.card = k ∧ G.IsIndepSet S := by
  constructor
  · rintro ⟨S, hcard, hclq⟩
    refine ⟨S, hcard, fun u hu v hv => ?_⟩
    by_cases huv : u = v
    · subst huv; exact G.loopless u
    · have ht := hclq u hu v hv huv
      rw [complEdgeAssign_edgeVar] at ht
      simpa using ht
  · rintro ⟨S, hcard, hind⟩
    refine ⟨S, hcard, fun u hu v hv _ => ?_⟩
    rw [complEdgeAssign_edgeVar, hind u hu v hv]
    rfl

/-- Helper: `ratSum (List.finRange m) f` equals `∑ i : Fin m, f i`. -/
private theorem ratSum_finRange_eq_sum {m : Nat} (f : Fin m → ℚ) :
    ratSum (List.finRange m) f = ∑ i : Fin m, f i := by
  have hlist : ∀ (xs : List (Fin m)), ratSum xs f = (xs.map f).sum := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        change f x + ratSum xs f = f x + (xs.map f).sum
        rw [ih]
  rw [hlist, ← Fin.sum_univ_def]

/-- Helper: `qSum (List.finRange m) f` equals `∑ i : Fin m, f i`. -/
private theorem qSum_finRange_eq_sum {m : Nat} (f : Fin m → ℚ) :
    PNP.LSAndLSPlusDAGProofCore.qSum (List.finRange m) f = ∑ i : Fin m, f i := by
  have hlist : ∀ (xs : List (Fin m)),
      PNP.LSAndLSPlusDAGProofCore.qSum xs f = (xs.map f).sum := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        change f x + PNP.LSAndLSPlusDAGProofCore.qSum xs f = f x + (xs.map f).sum
        rw [ih]
  rw [hlist, ← Fin.sum_univ_def]

/-- Density bridge: every rational PSD matrix `M : Fin m → Fin m → ℚ` (`IsRatSOSPSD M`) is real
positive semidefinite (`∀ x : Fin m → ℝ, 0 ≤ ∑ a, ∑ b, x a * (M a b : ℝ) * x b`). -/
theorem ratSOSPSD_to_realPSD {m : Nat} {M : Fin m → Fin m → ℚ} (hPSD : IsRatSOSPSD M) :
    ∀ x : Fin m → ℝ, 0 ≤ ∑ a : Fin m, ∑ b : Fin m, x a * (M a b : ℝ) * x b := by
  intro x
  by_contra hneg
  push Not at hneg
  set S : ℝ := ∑ a : Fin m, ∑ b : Fin m, x a * (M a b : ℝ) * x b
  set ε : ℝ := -S
  have hε : 0 < ε := by linarith
  set B : ℝ := 1 + ∑ a : Fin m, |x a|
  set C : ℝ := 1 + ∑ a : Fin m, ∑ b : Fin m, |(M a b : ℝ)|
  have hB_pos : 0 < B := by
    have hnn : 0 ≤ ∑ a : Fin m, |x a| := Finset.sum_nonneg fun a _ => abs_nonneg _
    linarith
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ ∑ a : Fin m, ∑ b : Fin m, |(M a b : ℝ)| :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _
    linarith
  set δ : ℝ := min 1 (ε / (4 * B * C))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_le_eps : δ ≤ ε / (4 * B * C) := min_le_right _ _
  -- Pick rational approximations `v a : ℚ` with `|(v a : ℝ) - x a| < δ`.
  have hrat : ∀ a : Fin m, ∃ q : ℚ, |(q : ℝ) - x a| < δ := by
    intro a
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x a - δ < x a + δ by linarith)
    refine ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose v hv using hrat
  -- Rational quadratic form is nonnegative by `hPSD v`.
  have hqv_nonneg : (0 : ℝ) ≤ ∑ a : Fin m, ∑ b : Fin m, (v a : ℝ) * (M a b : ℝ) * (v b : ℝ) := by
    have hq0 : (0 : ℚ) ≤ quadForm M v := hPSD v
    have hq_eq : quadForm M v = ∑ a : Fin m, ∑ b : Fin m, v a * M a b * v b := by
      unfold quadForm bilinForm
      rw [ratSum_finRange_eq_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [ratSum_finRange_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hq_eq] at hq0
    have hcast : (0 : ℝ) ≤ ((∑ a : Fin m, ∑ b : Fin m, v a * M a b * v b : ℚ) : ℝ) := by
      exact_mod_cast hq0
    simpa [Rat.cast_sum, Rat.cast_mul] using hcast
  -- Bound the entrywise perturbation `|v a * M a b * v b - x a * M a b * x b| ≤ 2 * B * δ * |M a b|`.
  have hterm_le : ∀ a b : Fin m,
      |(v a : ℝ) * (M a b : ℝ) * (v b : ℝ) - x a * (M a b : ℝ) * x b| ≤
        (2 * B * δ) * |(M a b : ℝ)| := by
    intro a b
    have hdiff : (v a : ℝ) * (M a b : ℝ) * (v b : ℝ) - x a * (M a b : ℝ) * x b =
        (((v a : ℝ) - x a) * (v b : ℝ) + x a * ((v b : ℝ) - x b)) * (M a b : ℝ) := by ring
    rw [hdiff, abs_mul]
    have hxa_le : |x a| ≤ ∑ c : Fin m, |x c| :=
      Finset.single_le_sum (fun c _ => abs_nonneg (x c)) (Finset.mem_univ a)
    have hxb_le : |x b| ≤ ∑ c : Fin m, |x c| :=
      Finset.single_le_sum (fun c _ => abs_nonneg (x c)) (Finset.mem_univ b)
    have hvb_le : |(v b : ℝ)| ≤ B := by
      have htri : |(v b : ℝ)| = |((v b : ℝ) - x b) + x b| := by ring_nf
      have h1 : |(v b : ℝ)| ≤ |(v b : ℝ) - x b| + |x b| := htri ▸ abs_add_le _ _
      have h2 := hv b
      linarith
    have hinner : |((v a : ℝ) - x a) * (v b : ℝ) + x a * ((v b : ℝ) - x b)| ≤ 2 * B * δ := by
      calc
        |((v a : ℝ) - x a) * (v b : ℝ) + x a * ((v b : ℝ) - x b)|
            ≤ |((v a : ℝ) - x a) * (v b : ℝ)| + |x a * ((v b : ℝ) - x b)| := abs_add_le _ _
        _ = |(v a : ℝ) - x a| * |(v b : ℝ)| + |x a| * |(v b : ℝ) - x b| := by
            rw [abs_mul, abs_mul]
        _ ≤ δ * B + B * δ := by
            have h1 : |(v a : ℝ) - x a| * |(v b : ℝ)| ≤ δ * B :=
              mul_le_mul (hv a).le hvb_le (abs_nonneg _) hδ_pos.le
            have h2 : |x a| * |(v b : ℝ) - x b| ≤ B * δ :=
              mul_le_mul (by linarith) (hv b).le (abs_nonneg _) hB_pos.le
            linarith
        _ = 2 * B * δ := by ring
    exact mul_le_mul_of_nonneg_right hinner (abs_nonneg _)
  -- Summing yields `|Q(v) - S| ≤ 2 * B * δ * C ≤ ε / 2 < ε = -S`, contradicting `Q(v) ≥ 0`.
  have hsum_err :
      |(∑ a : Fin m, ∑ b : Fin m, (v a : ℝ) * (M a b : ℝ) * (v b : ℝ)) - S| ≤
        2 * B * δ * C := by
    have hsub : (∑ a : Fin m, ∑ b : Fin m, (v a : ℝ) * (M a b : ℝ) * (v b : ℝ)) - S =
        ∑ a : Fin m, ∑ b : Fin m,
          ((v a : ℝ) * (M a b : ℝ) * (v b : ℝ) - x a * (M a b : ℝ) * x b) := by
      simp only [S, Finset.sum_sub_distrib]
    rw [hsub]
    calc
      |∑ a : Fin m, ∑ b : Fin m,
          ((v a : ℝ) * (M a b : ℝ) * (v b : ℝ) - x a * (M a b : ℝ) * x b)|
          ≤ ∑ a : Fin m, |∑ b : Fin m,
              ((v a : ℝ) * (M a b : ℝ) * (v b : ℝ) - x a * (M a b : ℝ) * x b)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin m, ∑ b : Fin m,
            |(v a : ℝ) * (M a b : ℝ) * (v b : ℝ) - x a * (M a b : ℝ) * x b| :=
            Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin m, ∑ b : Fin m, (2 * B * δ) * |(M a b : ℝ)| :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm_le a b
      _ = (2 * B * δ) * ∑ a : Fin m, ∑ b : Fin m, |(M a b : ℝ)| := by
            simp only [← Finset.mul_sum]
      _ ≤ (2 * B * δ) * C :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hhalf : 2 * B * δ * C ≤ ε / 2 := by
    have h4BC : 0 < 4 * B * C := by positivity
    have hmul := mul_le_mul_of_nonneg_left hδ_le_eps h4BC.le
    have hcancel : 4 * B * C * (ε / (4 * B * C)) = ε := by field_simp [h4BC.ne']
    rw [hcancel] at hmul
    linarith
  have hupper : (∑ a : Fin m, ∑ b : Fin m, (v a : ℝ) * (M a b : ℝ) * (v b : ℝ)) - S ≤ ε / 2 :=
    (le_abs_self _).trans (hsum_err.trans hhalf)
  linarith

/-- Canonical index map `Option (Fin n) → Fin (n + 1)` sending `none ↦ 0` and `some u ↦ u.succ`. -/
def optToFin {n : Nat} : Option (Fin n) → Fin (n + 1)
  | none => 0
  | some u => u.succ

/-- Every rational Lovász–Schrijver witness `IsLovaszThetaMat n (complEdgeAssign G) M` casts to
a valid real GLS theta matrix `IsGLSThetaMat G` on `Option (Fin n)` with identical trace. -/
theorem isLovaszThetaMat_to_isGLSThetaMat {n : Nat} (G : FinGraph (Fin n))
    {M : Fin (n + 1) → Fin (n + 1) → ℚ}
    (hM : IsLovaszThetaMat n (complEdgeAssign G) M) :
    IsGLSThetaMat G (fun a b : Option (Fin n) => (M (optToFin a) (optToFin b) : ℝ)) ∧
    (thetaTrace n M : ℝ) = glsTrace (fun a b : Option (Fin n) => (M (optToFin a) (optToFin b) : ℝ)) := by
  rcases hM with ⟨hsym, hPSD, h00, hdiag, hnn, hbound⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro a b; exact congrArg ((↑) : ℚ → ℝ) (hsym (optToFin a) (optToFin b))
  · intro x
    let y : Fin (n + 1) → ℝ := Fin.cases (x none) (fun u => x (some u))
    have hy : ∀ a : Option (Fin n), y (optToFin a) = x a := by
      intro a; cases a <;> rfl
    have hsum : (∑ a : Option (Fin n), ∑ b : Option (Fin n),
        x a * (M (optToFin a) (optToFin b) : ℝ) * x b) =
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), y i * (M i j : ℝ) * y j := by
      rw [Fintype.sum_option, Fin.sum_univ_succ]
      congr 1
      · rw [Fintype.sum_option, Fin.sum_univ_succ]
        simp [optToFin, y]
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [Fintype.sum_option, Fin.sum_univ_succ]
        simp [optToFin, y]
    rw [hsum]
    exact ratSOSPSD_to_realPSD hPSD y
  · simp [optToFin, h00]
  · intro u; exact congrArg ((↑) : ℚ → ℝ) (hdiag u)
  · intro u v hadj
    have huv : u ≠ v := by
      intro h; subst h; rw [G.loopless u] at hadj; exact Bool.false_ne_true hadj
    have hle := hbound u v huv
    rw [complEdgeAssign_edgeVar, hadj] at hle
    have hbool : boolToRat (!true) = 0 := rfl
    rw [hbool] at hle
    have hzero : M u.succ v.succ = 0 := le_antisymm hle (hnn u v)
    simp [optToFin, hzero]
  · unfold thetaTrace glsTrace
    rw [qSum_finRange_eq_sum]
    simp [optToFin, Rat.cast_sum]

/-- **Universal Rational-to-Real Lovász Theta Comparison (`lovaszThetaVal_complEdgeAssign_le_lovaszThetaSDP`):**
For every finite graph `G : FinGraph (Fin n)`, the rational SDP supremum `lovaszThetaVal` on the
complement edge assignment is bounded above by the real GLS SDP supremum `lovaszThetaSDP G`. -/
theorem lovaszThetaVal_complEdgeAssign_le_lovaszThetaSDP {n : Nat} (G : FinGraph (Fin n)) :
    lovaszThetaVal n (complEdgeAssign G) ≤ lovaszThetaSDP G := by
  refine csSup_le (lovaszThetaSet_nonempty n (complEdgeAssign G)) ?_
  rintro r ⟨M, hM, rfl⟩
  obtain ⟨hGLS, htr⟩ := isLovaszThetaMat_to_isGLSThetaMat G hM
  rw [htr]
  exact le_csSup (glsThetaSet_bddAbove G) ⟨_, hGLS, rfl⟩

/-- **Unified Lovász Theta Bridge (`lovasz_theta_alon98_tardos_lsPlus_bridge`):**
Simultaneously certifies on the shared Lovász theta SDP:
1. Rational-to-real SDP dominance on `C_5` (`lovaszThetaVal 5 (complEdgeAssign C_5) ≤ √5`) and
   the `27`-vertex Schläfli graph `G_{27}` (`lovaszThetaVal 27 (complEdgeAssign G_{27}) ≤ 3`);
2. Exact additivity `ϑ(G + H) = ϑ(G) + ϑ(H)` vs. `Alon '98` `81`-vertex strict union
   super-additivity `Θ(2 G_{27} + G_{27}^c) ≥ 6√5 > 13 ≥ Θ(2 G_{27}) + Θ(G_{27}^c)`;
3. Tardos's superpolynomial monotone circuit lower bound (`tardosFn_not_in_monotone_poly`) and
   quadratic-size monotone SDP interpolation separation (`lsPlus_msdp_vs_monotone_real_separation`). -/
theorem lovasz_theta_alon98_tardos_lsPlus_bridge :
    (lovaszThetaVal 5 (complEdgeAssign pentagonGraph) ≤ Real.sqrt 5 ∧
      lovaszThetaVal 27 (complEdgeAssign schlafliGraph) ≤ 3) ∧
    (∀ {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
      (G : FinGraph V) (H : FinGraph W),
      lovaszThetaSDP (G.disjointUnion H) = lovaszThetaSDP G + lovaszThetaSDP H) ∧
    (alon81Graph.shannonCap ≥ 6 * Real.sqrt 5 ∧
      twoSchlafliGraph.shannonCap + schlafliComplGraph.shannonCap <
        alon81Graph.shannonCap) ∧
    (∀ A d : Nat, ∃ t : Nat, 2 ≤ t ∧
      let n := abVertexThreshold t
      ∀ C : MonotoneCircuit (n * n),
        (∀ z, C.eval z = tardosFn n (t ^ 2 + 1) z) →
        A * (n * n + 2) ^ d < C.size) ∧
    (∀ {t n : Nat}, 2 ≤ t → 2048 * t ^ 8 ≤ n →
      (lovaszThetaMSDP n (t ^ 2 + 1)).size ≤ 3 * n * n + 4 * n + 4 ∧
      ∀ C : MonotoneRealCircuit (n * n),
        PNP.PudlakCuttingPlanesLowerBound.SeparatesMRCCliqueColoring n (t ^ 2 + 1) C →
          2 ^ t ≤ C.size) := by
  have hc5 : lovaszThetaVal 5 (complEdgeAssign pentagonGraph) ≤ Real.sqrt 5 :=
    (lovaszThetaVal_complEdgeAssign_le_lovaszThetaSDP pentagonGraph).trans
      pentagon_shannonCap_eq_sqrt5.2
  have hschl : lovaszThetaVal 27 (complEdgeAssign schlafliGraph) ≤ 3 :=
    (lovaszThetaVal_complEdgeAssign_le_lovaszThetaSDP schlafliGraph).trans
      (le_of_eq schlafliGraph_invariants.2.1)
  have halon := alon98_81_vertex_union_superadditivity
  refine ⟨⟨hc5, hschl⟩, fun G H => lovaszThetaSDP_disjointUnion G H,
    ⟨halon.2.2.2.2.2.1, halon.2.2.2.2.2.2.2⟩,
    fun A d => tardosFn_not_in_monotone_poly A d,
    fun ht hn => ⟨(lsPlus_msdp_vs_monotone_real_separation ht hn).1,
      (lsPlus_msdp_vs_monotone_real_separation ht hn).2.2⟩⟩

end LovaszThetaBridge

/-! ## Section 2: Körner Hypergraph Entropy & Confusion-Graph Coloring Bridge -/

section KornerEntropyBridge

/-- Embed any undirected finite graph `G : FinGraph V` as a `2`-uniform `Hypergraph V`. -/
def finGraphToHypergraph {V : Type*} [Fintype V] [DecidableEq V] (G : FinGraph V) :
    Hypergraph V where
  edges := ((Finset.univ : Finset (V × V)).filter fun p => G.adj p.1 p.2 = true).image
    fun p => ({p.1, p.2} : Finset V)
  edge_nontrivial e he := by
    rcases Finset.mem_image.mp he with ⟨⟨u, v⟩, huv, rfl⟩
    have hadj : G.adj u v = true := (Finset.mem_filter.mp huv).2
    have hne : u ≠ v := by
      intro h; subst h; rw [G.loopless u] at hadj; exact Bool.false_ne_true hadj
    rw [Finset.card_pair hne]

/-- Independent sets of `finGraphToHypergraph G` coincide exactly with independent sets of `G`. -/
theorem finGraphToHypergraph_isIndepSet_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : FinGraph V) (I : Finset V) :
    HypergraphEntropy.IsIndepSet (finGraphToHypergraph G) I ↔ G.IsIndepSet I := by
  constructor
  · intro hI u hu v hv
    cases hadj : G.adj u v
    · rfl
    · exfalso
      have hmem : ({u, v} : Finset V) ∈ (finGraphToHypergraph G).edges :=
        Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
      have hsub : ({u, v} : Finset V) ⊆ I := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      exact hI {u, v} hmem hsub
  · intro hI e he hsub
    rcases Finset.mem_image.mp he with ⟨⟨u, v⟩, huv, rfl⟩
    have hadj : G.adj u v = true := (Finset.mem_filter.mp huv).2
    have hu : u ∈ I := hsub (Finset.mem_insert_self u {v})
    have hv : v ∈ I := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
    have hfalse := hI u hu v hv
    rw [hfalse] at hadj
    exact Bool.false_ne_true hadj

/-- Every proper `k`-coloring of `G` (`1 ≤ k`) bounds Körner hypergraph entropy of
`finGraphToHypergraph G` by `log₂ k` for every finite probability distribution `P`. -/
theorem hypergraphEntropy_finGraph_le_logb_of_coloring {V : Type*} [Fintype V] [DecidableEq V]
    (G : FinGraph V) {k : ℕ} (hk : 1 ≤ k) (col : ProperColoring G k) (P : FinDist V) :
    hypergraphEntropy (finGraphToHypergraph G) P ≤ Real.logb 2 (k : ℝ) := by
  let C : Fin k → Finset V := fun r => Finset.univ.filter fun v => col.color v = r
  have hcol : IsKColorableOn (finGraphToHypergraph G) Finset.univ C := by
    refine ⟨fun e _ => Finset.subset_univ e, ?_, ?_⟩
    · intro v _
      exact Finset.mem_biUnion.mpr ⟨col.color v, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    · intro r
      rw [finGraphToHypergraph_isIndepSet_iff]
      intro u hu v hv
      cases hadj : G.adj u v
      · rfl
      · exfalso
        have hcu : col.color u = r := (Finset.mem_filter.mp hu).2
        have hcv : col.color v = r := (Finset.mem_filter.mp hv).2
        exact col.proper u v hadj (hcu.trans hcv.symm)
  exact hypergraphEntropy_isKColorableOn_le_logb hk hcol P

/-- **Confusion-Graph Körner Entropy vs. Index-Coding Rate Bridge
(`hypergraphEntropy_confusionGraph_le_betaBlock`):**
For every side-information digraph `D`, block length `t`, and distribution `P` on `BlockMsg n t`,
the Körner hypergraph entropy of the confusion graph `Γ_t(D)` is bounded above by the optimal
index-coding broadcast length `β_t(D)`. -/
theorem hypergraphEntropy_confusionGraph_le_betaBlock {n : ℕ} (D : SideInfoDigraph n) (t : ℕ)
    (P : FinDist (BlockMsg n t)) :
    hypergraphEntropy (finGraphToHypergraph (confusionGraph D t)) P ≤
      (minBlockIndexLength D t : ℝ) := by
  have hcode : Nonempty (BlockIndexCode D t (minBlockIndexLength D t)) :=
    Nat.sInf_mem (s := {L : ℕ | Nonempty (BlockIndexCode D t L)})
      ⟨n * t, exists_blockIndexCode_trivial D t⟩
  rcases (alsw08_blockIndexCode_iff_coloring D t (minBlockIndexLength D t)).mp hcode with ⟨col⟩
  have h1 : 1 ≤ 2 ^ minBlockIndexLength D t := Nat.one_le_pow _ _ (by decide)
  have hle := hypergraphEntropy_finGraph_le_logb_of_coloring (confusionGraph D t) h1 col P
  have hlog : Real.logb 2 ((2 ^ minBlockIndexLength D t : ℕ) : ℝ) =
      (minBlockIndexLength D t : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  rwa [hlog] at hle

/-- **Unified Körner Entropy, Index Coding, and Modulo-2 Sum Compression Synthesis
(`korner_entropy_index_coding_mod2_bridge`):**
Combines:
1. Confusion-graph Körner entropy upper bound `H(Γ_2(C_5), P) ≤ β_2(C_5) ≤ 5 < 6 = 2 minRk(C_5)`;
2. `Körner–Marton '79` strict modulo-2 sum compression gap `2 h₂(1/8) < 11/10 < 3/2 < 1 + h₂(1/8)`;
3. Hypergraph entropy subadditivity `H(G₁ ∪ G₂, P) ≤ H(G₁, P) + H(G₂, P)` from
   `PNP.KornerHypergraphEntropyCore`. -/
theorem korner_entropy_index_coding_mod2_bridge :
    (∀ P : FinDist (BlockMsg 5 2),
      hypergraphEntropy (finGraphToHypergraph (confusionGraph c5Digraph 2)) P ≤ 5) ∧
    (2 * binaryEntropy (1 / 8 : ℝ) < 11 / 10 ∧
      (3 / 2 : ℝ) < 1 + binaryEntropy (1 / 8 : ℝ) ∧
      shannonEntropy (dsbsDist (1 / 8 : ℝ) (by norm_num) (by norm_num)) =
        1 + binaryEntropy (1 / 8 : ℝ)) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (G₁ G₂ : Hypergraph V) (P : FinDist V),
      hypergraphEntropy (G₁.union G₂) P ≤ hypergraphEntropy G₁ P + hypergraphEntropy G₂ P) := by
  refine ⟨fun P => ?_, ?_, fun G₁ G₂ P => hypergraphEntropy_union_le G₁ G₂ P⟩
  · have hle := hypergraphEntropy_confusionGraph_le_betaBlock c5Digraph 2 P
    have h5 : (minBlockIndexLength c5Digraph 2 : ℝ) ≤ 5 := by
      exact_mod_cast lubetzkyStav09_c5_block_vs_minrank_gap.2.2.2.1
    exact hle.trans h5
  · have hkm := kornerMarton79_explicit_one_eighth_gap
    exact ⟨hkm.2.2.1, hkm.2.2.2.1, hkm.2.2.2.2.2⟩

end KornerEntropyBridge

/-! ## Section 3: Communication Complexity & Matching-Vector Coding Bridges -/

section CommunicationAndMVBridges

/-- **Interactive Feedback, Index Coding, and Two-Party Communication Complexity Bridge
(`feedback_index_coding_comm_bridge`):**
Pairs:
1. Interactive zero-error feedback advantage on `C_5` (`Θ(C_5) = √5 < 26^{1/4} < 5/2 = Θ_FB(C_5)`,
   certified by `416` collision-free transcripts);
2. Block index-coding advantage on `C_5` (`4 ≤ β_2(C_5) ≤ 5 < 6 = 2 minRk_𝔽(C_5)` over every field);
3. Two-party communication class collapse `P^{cc} = NP^{cc} ∩ coNP^{cc}` and the full
   Babai–Frankl–Simon inclusion hierarchy (`bfs_inclusion_chain`). -/
theorem feedback_index_coding_comm_bridge :
    (pentagonGraph.shannonCap = Real.sqrt 5 ∧
      feedbackCap pentagonChannel = 5 / 2 ∧
      pentagonGraph.shannonCap < feedbackCap pentagonChannel) ∧
    (minBlockIndexLength c5Digraph 2 ≤ 5 ∧
      minBlockIndexLength c5Digraph 2 < 2 * minRank c5Digraph (ZMod 2)) ∧
    (∀ F : CommFamily, (InPcc F ↔ InNPcc F ∧ InCoNPcc F) ∧ (InPcc F → InZPPcc F)) := by
  have hfb := shannon56_thm7_pentagon_feedback_separation
  have hls := lubetzkyStav09_c5_block_vs_minrank_gap
  exact ⟨⟨hfb.1, hfb.2.2.2.2.1, hfb.2.2.2.2.2.2.2⟩,
    ⟨hls.2.2.2.1, hls.2.2.2.2.2.1⟩,
    fun F => ⟨(bfs_inclusion_chain F).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      (bfs_inclusion_chain F).1⟩⟩

/-- **Algebraic Field-Rank Walls vs. Nonlinear & Composite-Modulus Escapes
(`minrank_vs_matching_vector_coding_bridge`):**
Unifies two parallel algebraic-vs-nonlinear coding barriers:
1. In index coding: scalar field-linear `minRk_𝔽` hits `3` on `C_5` over EVERY field `𝔽` and grows
   as `Ω(√n)` over `𝔽₂` (`Haviv–Langberg '12`), while `2`-block coding breaks the `C_5` wall (`5 < 6`);
2. In locally decodable codes: prime-field Matching-Vector families hit the polynomial wall
   `k ≤ (D + 1)^{|S|}`, while composite `ZMod 6` and `ZMod 511` families escape every polynomial
   bound (`bbr94_mv_composite_vs_prime_synthesis`). -/
theorem minrank_vs_matching_vector_coding_bridge :
    ((∀ (𝔽 : Type) [Field 𝔽], minRank c5Digraph 𝔽 = 3) ∧
      minBlockIndexLength c5Digraph 2 ≤ 5 ∧
      (∀ r : ℕ, 1 ≤ r → ∃ G : UndirGraph (18 * r ^ 2), r < minRank G.toDigraph (ZMod 2))) ∧
    ((∀ {p D k : Nat} [Fact p.Prime] {S : Finset (ZMod p)},
        MVFamily p D k S → k ≤ (D + 1) ^ S.card) ∧
      (∀ c : Nat, ∃ h₀ : Nat, ∀ h ≥ h₀, (mvDimMod6 h + 1) ^ c < 2 ^ h)) := by
  have hls := lubetzkyStav09_c5_block_vs_minrank_gap
  have hhl := havivLangberg12_concrete_f2_high_minRank
  have hmv := bbr94_mv_composite_vs_prime_synthesis
  exact ⟨⟨hls.1, hls.2.2.2.1, hhl.2⟩, hmv.2.2.1⟩

end CommunicationAndMVBridges

/-! ## Section 4: Unconditional Synthesis & Isolated Peano-Consistency Capstone -/

section GrandSynthesisBridge

/-- **Unconditional Zero-Error, Index-Coding, and Complexity Atlas
(`zeroError_indexCoding_unconditional_atlas`):**
Zero Peano-consistency assumption. Unites all four zero-error / index-coding theorems (`Alon '98` &
`Alon–Lubetzky '06`, `Shannon '56`, `ALSW '08`/`BBJK '11`/`Lubetzky–Stav '09`/`Haviv–Langberg '12`,
`Körner–Marton '79`) with the repository's unconditional Lovász-theta SDP, Körner hypergraph
entropy, communication complexity, Matching-Vector LDC, and constructive separation theorems. -/
theorem zeroError_indexCoding_unconditional_atlas :
    -- (1) Alon '98 & Alon–Lubetzky '06 disjoint-union super-additivity & unbounded ratio:
    ((lovaszThetaVal 27 (complEdgeAssign schlafliGraph) ≤ 3 ∧
      twoSchlafliGraph.shannonCap + schlafliComplGraph.shannonCap <
        alon81Graph.shannonCap) ∧
      ∀ C : ℝ, ∃ k : ℕ, 1 ≤ k ∧
        C * ((twoSchlafliGraph.strongPow k).shannonCap +
          (schlafliComplGraph.strongPow k).shannonCap) <
          ((twoSchlafliGraph.strongPow k).disjointUnion
            (schlafliComplGraph.strongPow k)).shannonCap) ∧
    -- (2) Shannon '56 Theorem 7 interactive feedback capacity separation on C_5:
    (pentagonGraph.shannonCap = Real.sqrt 5 ∧
      Fintype.card (Fin 26 × (Fin 4 → Bool)) = 416 ∧
      26 ≤ feedbackMaxMsgs pentagonChannel 4 ∧
      feedbackCap pentagonChannel = 5 / 2 ∧
      pentagonGraph.shannonCap < feedbackCap pentagonChannel) ∧
    -- (3) ALSW '08 / BBJK '11 / Lubetzky–Stav '09 / Haviv–Langberg '12 index-coding gaps:
    ((∀ {n : ℕ} (D : SideInfoDigraph n) (t : ℕ),
        minBlockIndexLength D t = Nat.clog 2 (chromaticNum (confusionGraph D t))) ∧
      minRank c5Digraph (ZMod 2) = 3 ∧
      minRank c5Digraph (ZMod 3) = 3 ∧
      minBlockIndexLength c5Digraph 2 ≤ 5 ∧
      (∀ r : ℕ, 1 ≤ r → ∃ G : UndirGraph (18 * r ^ 2), r < minRank G.toDigraph (ZMod 2))) ∧
    -- (4) Körner–Marton '79 modulo-2 sum compression & hypergraph entropy bridge:
    (2 * binaryEntropy (1 / 8 : ℝ) < 11 / 10 ∧
      (3 / 2 : ℝ) < 1 + binaryEntropy (1 / 8 : ℝ) ∧
      shannonEntropy (dsbsDist (1 / 8 : ℝ) (by norm_num) (by norm_num)) =
        1 + binaryEntropy (1 / 8 : ℝ)) ∧
    -- (5) Repository bridges (Tardos/LS+, Communication Complexity, BBR94 MV-LDC):
    ((∀ A d : Nat, ∃ t : Nat, 2 ≤ t ∧
        let n := abVertexThreshold t
        ∀ C : MonotoneCircuit (n * n),
          (∀ z, C.eval z = tardosFn n (t ^ 2 + 1) z) →
          A * (n * n + 2) ^ d < C.size) ∧
      (∀ F : CommFamily, InPcc F ↔ InNPcc F ∧ InCoNPcc F) ∧
      (∀ c : Nat, ∃ h₀ : Nat, ∀ h ≥ h₀, (mvDimMod6 h + 1) ^ c < 2 ^ h)) := by
  have hθ := lovasz_theta_alon98_tardos_lsPlus_bridge
  have hfb := shannon56_thm7_pentagon_feedback_separation
  have hls := lubetzkyStav09_c5_block_vs_minrank_gap
  have hhl := havivLangberg12_concrete_f2_high_minRank
  have hkm := kornerMarton79_explicit_one_eighth_gap
  have hmv := bbr94_mv_composite_vs_prime_synthesis
  have hratio : ∀ C : ℝ, ∃ k : ℕ, 1 ≤ k ∧
      C * ((twoSchlafliGraph.strongPow k).shannonCap +
        (schlafliComplGraph.strongPow k).shannonCap) <
        ((twoSchlafliGraph.strongPow k).disjointUnion
          (schlafliComplGraph.strongPow k)).shannonCap := by
    intro C
    obtain ⟨k, hk, hlt⟩ := alon98_alonLubetzky06_unbounded_union_ratio C
    exact ⟨k, hk, by convert hlt⟩
  exact ⟨⟨⟨hθ.1.2, hθ.2.2.1.2⟩, hratio⟩,
    ⟨hfb.1, hfb.2.1, hfb.2.2.1, hfb.2.2.2.2.1, hfb.2.2.2.2.2.2.2⟩,
    ⟨fun D t => alsw08_beta_eq_clog_chromaticNum D t,
      hls.2.1, hls.2.2.1, hls.2.2.2.1, hhl.2⟩,
    ⟨hkm.2.2.1, hkm.2.2.2.1, hkm.2.2.2.2.2⟩,
    ⟨hθ.2.2.2.1, fun F => pcc_eq_npcc_inter_conpcc F, hmv.2.2.1.2⟩⟩

/-- **Isolated Grand-Barrier Capstone (`zeroError_indexCoding_grand_barrier_capstone`):**
The sole declaration in this module carrying `[FFL.Entailment.Consistent
FFL.FirstOrder.Arithmetic.Peano]`, pairing `zeroError_indexCoding_unconditional_atlas` with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` (non-extensionality,
Razborov–Rudich natural proofs, indirect-diagonalization quartic barrier, and Williams frontier). -/
theorem zeroError_indexCoding_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (twoSchlafliGraph.shannonCap + schlafliComplGraph.shannonCap <
        alon81Graph.shannonCap ∧
      pentagonGraph.shannonCap < feedbackCap pentagonChannel ∧
      minBlockIndexLength c5Digraph 2 < 2 * minRank c5Digraph (ZMod 2) ∧
      2 * binaryEntropy (1 / 8 : ℝ) < 1 + binaryEntropy (1 / 8 : ℝ)) ∧
    (¬PNP.OracleCounterexample.RelativizedQ1 ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) := by
  have hatlas := zeroError_indexCoding_unconditional_atlas
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  have hls := lubetzkyStav09_c5_block_vs_minrank_gap
  have hkm := kornerMarton79_explicit_one_eighth_gap
  exact ⟨⟨hatlas.1.1.2, hatlas.2.1.2.2.2.2, hls.2.2.2.2.2.1, hkm.2.2.2.2.1⟩,
    ⟨hbar.1.1.2.1, hbar.2.1.1, hbar.2.2.2.1⟩⟩

end GrandSynthesisBridge

end PNP.ZeroErrorAndIndexCodingAtlas
