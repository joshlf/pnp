/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PartialMatchingWidthCore
import PNP.SolutionCountingDecisionTreeCore
import PNP.BoundedTreewidthNROBPLowerBoundTheorem
import PNP.HeytingFPBinaryBridge
import PNP.GrandBarrierSynthesis
import PNP.AlgebrizationBarrier
import PNP.PichVTC0AndVNC1Unprovability

/-!
# Razgon '17 Bounded-Treewidth NROBP `n^{Ω(k)}` Grand Atlas

Integrates our complete constructive formalization of Igor Razgon, *Partial matching width and
its application to lower bounds for branching programs*, arXiv:1709.08890v2 (`2017-09-27`,
`https://arxiv.org/abs/1709.08890`, `https://arxiv.org/pdf/1709.08890`,
`https://doi.org/10.48550/arXiv.1709.08890`, §2.2, §3, §4, Appendix A) with `Type 0` clocked
`BinaryMachine` complexity anchors and all four complexity-theoretic barriers:

1. **Concrete Kernel-Checked Witnesses (`Section 1`):**
   - Verified height-inversion (`tr` / `ternSize`), small bounded-treewidth CSP (`razgonGraph 4 0`,
     `(phiSet (razgonGraph 4 0)).card = 3`), concrete `OneNBP` representation + constructive
     Okol'nishnikova `[5]` `uniformizeOneNBP`, and concrete clocked `BinaryMachine.Program`
     `phi40Prog` proving `BMDecidableInP phi40Word`.
2. **Complete `Razgon '17` Lower Bound Suite (`Section 2`, `Razgon17PartialMatchingWidthSuite`):**
   - `Theorem 1` (`completeTernary` `1/3`-balanced witnessing) + `Theorem 2` (treewidth `≤ k - 1`,
     max-degree `≤ 6`, `pmw(G, V) ≥ k * log₂|V| / 180`).
   - `Theorem 6` (SCDT probability bound) + `Theorem 4` (solution-counting inequality
     `|ϕ(G)| ≥ |ϕ|_U| * 2^{|U| / B(d)}` via `G²`-independent extraction).
   - Constructive `uniformizeOneNBP` + `Proposition 1` + `Proposition 2` + single-bottleneck
     `Theorem 5` + multi-bottleneck `Lemma 8` (corrected `last(P'_i)` split) + main `Theorem 3`
     (`n^{k / C}` in both `Nat` and `Real.rpow` under `|ϕ(G)| ≤ 2^{√n} * |F|`).
3. **`Type 0` Anchors & Peano-Free Barriers (`Section 3`):**
   - Bridges `phi40Word` into `HeytingFPBinaryBridge` (`bmDecider_to_wordExpr_polyTimeFn`,
     `bm_heyting_search_lattice_synthesis`), `SATCertificate.{InP, InNP}`, `InPPoly`, choice-free
     circuit separations, Three-Barrier synthesis (`Relativization`, `Natural Proofs`,
     `Algebrization`), and Pich `V⁰ / VTC⁰ / VNC¹` witnessing contrast.
4. **Isolated `Peano`-Consistent Grand Capstone (`Section 4`):**
   - `razgon17_partial_matching_width_grand_atlas` isolating
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.
-/

set_option autoImplicit false

namespace PNP.PartialMatchingWidthNROBPAtlas

open PNP.FiniteSearch
open PNP.GraphBranchWidthAndTreeWidthCore
open PNP.PartialMatchingWidthCore
open PNP.SolutionCountingDecisionTreeCore
open PNP.ReadOnceNBPProofCore
open PNP.BoundedTreewidthNROBPLowerBoundTheorem

/-! ## Section 1: Concrete Kernel-Checked Witnesses -/

/-- Kernel-checked base values for ternary tree sizes `ternSize` and inverse height `tr`. -/
theorem concrete_tr_values :
    ternSize 0 = 1 ∧ ternSize 1 = 4 ∧ ternSize 2 = 13 ∧ ternSize 3 = 40 ∧
    tr 1 = 0 ∧ tr 3 = 0 ∧ tr 4 = 1 ∧ tr 12 = 1 ∧ tr 13 = 2 ∧ tr 40 = 3 := by
  decide

/-- Concrete non-uniform `OneNBP` computing `(phiCNF (razgonGraph 4 0)).eval` (`x₀ || x₁`),
whose `x₀ = true` edge skips variable `1`. -/
def phi40OneNBP : OneNBP 2 :=
  { nodes := [.falseSink, .trueSink, .branch 1 0 1, .branch 0 2 1], root := 3 }

/-- Concrete clocked `BinaryMachine.Program` deciding `phi40Word` in constant `2` transitions. -/
def phi40Prog : PNP.BinaryMachine.Program :=
  [[(2, 4), (1, 2), (3, 2)],
   [(2, 4), (1, 0), (1, 0)],
   [(2, 0), (2, 0), (2, 0)],
   [(2, 4), (3, 5), (3, 0)]]

/-- Boolean word acceptance language for `phiCNF (razgonGraph 4 0)` on two-bit words. -/
def phi40Word (w : PNP.SATCertificate.Word) : Bool :=
  match w with
  | b₀ :: b₁ :: _ => b₀ || b₁
  | _ => false

/-- Kernel-checked certification of `razgonGraph 4 0`, its `ϕ(G)` solution space of size `3`,
`phi40OneNBP`, and constructive Okol'nishnikova `[5]` uniformization `uniformizeOneNBP phi40OneNBP`. -/
theorem concrete_razgon40_phi_and_onbp :
    (razgonGraph 4 0).numV = 2 ∧
    (razgonGraph 4 0).HasMaxDeg 6 ∧
    (razgonGraph 4 0).adj ⟨0, by decide⟩ ⟨1, by decide⟩ = true ∧
    (phiSet (razgonGraph 4 0)).card = 3 ∧
    WellFormedOneNBP phi40OneNBP = true ∧
    (∀ x : Assignment 2, evalOneNBP phi40OneNBP x = (phiCNF (razgonGraph 4 0)).eval x) ∧
    (∀ F : Finset (Assignment 2), F = phiSet (razgonGraph 4 0) →
      (phiSet (razgonGraph 4 0)).card = F.card) ∧
    WellFormedOneNBP (uniformizeOneNBP phi40OneNBP) = true ∧
    (∀ x : Assignment 2, evalOneNBP (uniformizeOneNBP phi40OneNBP) x = evalOneNBP phi40OneNBP x) ∧
    (uniformizeOneNBP phi40OneNBP).size ≤ (3 * 2 + 1) * phi40OneNBP.size ∧
    IsUniformTraceOneNBP (uniformizeOneNBP phi40OneNBP) := by
  have hdeg : (razgonGraph 4 0).HasMaxDeg 6 := razgonGraph_maxDeg_le_six 4 0
  have hwf : WellFormedOneNBP phi40OneNBP = true := by decide
  have hnv : (razgonGraph 4 0).numV = 2 := by decide
  have hev_b : ∀ x : Assignment 2,
      (phiCNF (razgonGraph 4 0)).eval x = true ↔ x 0 = true ∨ x 1 = true := by
    intro x
    constructor
    · intro hx
      have hc := (phiCNF_eval_eq_true_iff (razgonGraph 4 0) x).mp hx
        ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
      exact hc
    · intro hx
      apply (phiCNF_eval_eq_true_iff (razgonGraph 4 0) x).mpr
      intro u v huv
      have hu_lt : u.1 < 2 := Nat.lt_of_lt_of_eq u.isLt hnv
      have hv_lt : v.1 < 2 := Nat.lt_of_lt_of_eq v.isLt hnv
      have hu : u.1 = 0 ∨ u.1 = 1 := by omega
      have hv : v.1 = 0 ∨ v.1 = 1 := by omega
      rcases hu with hu0 | hu1 <;> rcases hv with hv0 | hv1
      · have huv' : (razgonGraph 4 0).adj ⟨0, by decide⟩ ⟨0, by decide⟩ = true := by
          have hu' : u = ⟨0, by decide⟩ := Fin.ext hu0
          have hv' : v = ⟨0, by decide⟩ := Fin.ext hv0
          subst hu' hv'; exact huv
        cases huv'
      · have hu' : u = ⟨0, by decide⟩ := Fin.ext hu0
        have hv' : v = ⟨1, by decide⟩ := Fin.ext hv1
        rw [hu', hv']; exact hx
      · have hu' : u = ⟨1, by decide⟩ := Fin.ext hu1
        have hv' : v = ⟨0, by decide⟩ := Fin.ext hv0
        rw [hu', hv']; exact hx.symm
      · have huv' : (razgonGraph 4 0).adj ⟨1, by decide⟩ ⟨1, by decide⟩ = true := by
          have hu' : u = ⟨1, by decide⟩ := Fin.ext hu1
          have hv' : v = ⟨1, by decide⟩ := Fin.ext hv1
          subst hu' hv'; exact huv
        cases huv'
  have hev : ∀ x : Assignment 2, evalOneNBP phi40OneNBP x = (phiCNF (razgonGraph 4 0)).eval x := by
    intro x
    apply Bool.eq_iff_iff.mpr
    have hb : evalOneNBP phi40OneNBP x = true ↔ x 0 = true ∨ x 1 = true := by
      have h0 := Bool.dichotomy (x 0)
      have h1 := Bool.dichotomy (x 1)
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
        simp [evalOneNBP, phi40OneNBP, evalOneNBPNodes, OneNBPNode.evalStep, h0, h1]
    exact hb.trans (hev_b x).symm
  have ⟨hwfU, hevU, hsizeU, huniU⟩ := uniformizeOneNBP_spec hwf
  exact ⟨hnv, hdeg, by decide, by decide, hwf, hev, fun _ hF => congrArg Finset.card hF.symm,
    hwfU, hevU, hsizeU, huniU⟩

/-- Constructive clocked `BinaryMachine` polynomial-time decider witnessing `BMDecidableInP phi40Word`. -/
theorem phi40Word_bmDecidableInP : PNP.HeytingFPBinaryBridge.BMDecidableInP phi40Word :=
  ⟨{ prog := phi40Prog
     coeff := 2
     deg := 0
     spec := fun x => by
       cases x with
       | nil => rfl
       | cons b₀ r =>
           cases r with
           | nil => cases b₀ <;> rfl
           | cons b₁ _ => cases b₀ <;> cases b₁ <;> rfl }⟩

/-! ## Section 2: Complete `Razgon '17` Partial Matching Width Suite -/

/-- Complete record bundling all main definitions and theorems formalized from Razgon '17
(`arXiv:1709.08890v2`, §2.2, §3, §4, Appendix A) without axioms or black-box assumptions. -/
structure Razgon17PartialMatchingWidthSuite : Prop where
  tr_sandwich : ∀ {x : Nat}, 1 ≤ x → Nat.log 3 x - 1 ≤ tr x ∧ tr x ≤ Nat.log 3 x
  thm1_ternary : ∀ {H : SGraph} {p : Nat}, 1 ≤ p → H.IsConnected → 2 * p ≤ H.numV →
    ∀ (m h : Nat) (V : Finset (Fin (ternSize h * H.numV))) (SV : List (Fin (ternSize h * H.numV))),
      (ocSet (completeTernary h) H V).card = m → p ≤ m → IsPermList V SV →
      ∃ M : List (Fin (ternSize h * H.numV) × Fin (ternSize h * H.numV)),
        IsWitnessingMatching (ternProd (completeTernary h) H) V SV M ∧
        p * ((tr m - tr p) / 2) ≤ M.length
  thm2_pmw : ∀ {k h : Nat}, pmwMinK ≤ k → ∀ (V : Finset (Fin (razgonGraph k h).numV)),
    k ^ pmwMinVExp ≤ V.card →
      HasTreeWidth (razgonGraph k h).toHypergraph (k - 1) ∧
      (razgonGraph k h).HasMaxDeg 6 ∧
      k * Nat.log 2 V.card / pmwDivisor ≤ partialMatchingWidth (razgonGraph k h) V
  thm6_scdt : ∀ {G : SGraph} {A : PartialAssign G.numV} (T : SCDTree G A) (S : Finset (Fin G.numV)),
    IsG2Independent G S → (∀ s ∈ S, ¬ forcedToOne G A s) → weightPu T S ≤ alphaU G A S
  thm4_scdt : ∀ {G : SGraph} {d : Nat}, G.HasMaxDeg d → ∀ (U : Finset (Fin G.numV)),
    (phiRestrict G U).card * 2 ^ (U.card / scdtBoundDivisor d) ≤ (phiSet G).card
  unif_spec : ∀ {n : Nat} {N : OneNBP n}, WellFormedOneNBP N = true →
    let U := uniformizeOneNBP N
    WellFormedOneNBP U = true ∧
    (∀ x : Assignment n, evalOneNBP U x = evalOneNBP N x) ∧
    U.size ≤ (3 * n + 1) * N.size ∧
    IsUniformTraceOneNBP U
  prop1_unif_paths : ∀ {n : Nat} {U : OneNBP n},
    WellFormedOneNBP U = true → IsUniformTraceOneNBP U →
    ∀ {u v : Nat}, u < U.nodes.length → ∀ {qs₁ qs₂ qsS : List (Fin n)},
      OneNBPPrefix U u v qs₁ → OneNBPPrefix U u v qs₂ → OneNBPTrace U v qsS →
      qs₁.toFinset = qs₂.toFinset
  prop2_rect_forced : ∀ {G : SGraph} {U : OneNBP G.numV},
    WellFormedOneNBP U = true →
    (∀ x : Assignment G.numV, evalOneNBP U x = true → (phiCNF G).eval x = true) →
    ∀ {W : Assignment G.numV → Prop} {mid : Nat} {L : Finset (Fin G.numV)}
      (qs1Of qs2Of : (x : Assignment G.numV) → W x → List (Fin G.numV))
      (preOf : (x : Assignment G.numV) → (hx : W x) → OneNBPPrefix U U.root mid (qs1Of x hx))
      (sufOf : (x : Assignment G.numV) → (hx : W x) → OneNBPTrace U mid (qs2Of x hx)),
      (∀ x hx, (preOf x hx).accepts x = true) →
      (∀ x hx, (sufOf x hx).accepts x = true) →
      (∀ x hx v, v ∈ qs1Of x hx → v ∈ L) →
      (∀ x hx v, v ∈ qs2Of x hx → v ∉ L) →
      ∀ {M : List (Fin G.numV × Fin G.numV)}, IsMatching G M →
        (∀ e ∈ M, (e.1 ∈ L ∧ e.2 ∉ L) ∨ (e.2 ∈ L ∧ e.1 ∉ L)) →
        ∃ U₀ : Finset (Fin G.numV), U₀.card = M.length ∧
          (∀ e ∈ M, e.1 ∈ U₀ ∨ e.2 ∈ U₀) ∧
          (∀ x, W x → ∀ v ∈ U₀, x v = true)
  thm5_single_bottleneck : ∀ {k h : Nat}, theorem5MinK ≤ k →
    k ^ pmwMinVExp ≤ (razgonGraph k h).numV →
    ∀ (F : Finset (Assignment (razgonGraph k h).numV)) (N : OneNBP (razgonGraph k h).numV),
      WellFormedOneNBP N = true →
      (∀ x : Assignment (razgonGraph k h).numV, evalOneNBP N x = true ↔ x ∈ F) →
      F ⊆ phiSet (razgonGraph k h) →
      (phiSet (razgonGraph k h)).card ≤ 2 * F.card →
      (razgonGraph k h).numV ^ (k / theorem5PowDivisor) ≤ N.size
  lem8_multi_bottleneck : ∀ {k h : Nat}, pmwMinK ≤ k →
    k ^ 10 ≤ (razgonGraph k h).numV →
    ∀ {U : OneNBP (razgonGraph k h).numV}, WellFormedOneNBP U = true →
      IsUniformTraceOneNBP U → ∀ {qs : List (Fin (razgonGraph k h).numV)}
      (tr : OneNBPTrace U U.root qs) (i : Fin (Nat.sqrt (razgonGraph k h).numV)),
      let G := razgonGraph k h
      let n := G.numV
      let q := Nat.sqrt n
      ∃ (mid cut : Nat) (qs1 qs2 : List (Fin n))
        (pre : OneNBPPrefix U U.root mid qs1) (suf : OneNBPTrace U mid qs2)
        (M : List (Fin n × Fin n)),
        mid < U.size ∧ cut ≤ n ∧ qs1 = qs.take cut ∧ qs2 = qs.drop cut ∧
        (∀ x : Assignment n, tr.accepts x = true → pre.accepts x = true ∧ suf.accepts x = true) ∧
        IsMatching G M ∧
        (∀ e ∈ M, e.1 ∈ (qs.drop (i.1 * q)).take (if i.1 + 1 = q then n - i.1 * q else q) ∨
          e.2 ∈ (qs.drop (i.1 * q)).take (if i.1 + 1 = q then n - i.1 * q else q)) ∧
        (∀ e ∈ M, (e.1 ∈ (qs.take cut).toFinset ∧ e.2 ∉ (qs.take cut).toFinset) ∨
          (e.2 ∈ (qs.take cut).toFinset ∧ e.1 ∉ (qs.take cut).toFinset)) ∧
        (k * Nat.log 2 q / 180) / 3 ≤ M.length
  thm3_nat_nrobp_lb : ∀ {k h : Nat}, theorem3MinK ≤ k →
    k ^ 10 ≤ (razgonGraph k h).numV →
    ∀ (F : Finset (Assignment (razgonGraph k h).numV)) (N : OneNBP (razgonGraph k h).numV),
      WellFormedOneNBP N = true →
      (∀ x : Assignment (razgonGraph k h).numV, evalOneNBP N x = true ↔ x ∈ F) →
      F ⊆ phiSet (razgonGraph k h) →
      (phiSet (razgonGraph k h)).card ≤ 2 ^ (2 * Nat.sqrt (razgonGraph k h).numV) * F.card →
      (razgonGraph k h).numV ^ (k / theorem3Divisor) ≤ N.size
  thm3_real_nrobp_lb : ∀ {k h : Nat}, theorem3MinK ≤ k →
    k ^ 10 ≤ (razgonGraph k h).numV →
    ∀ (F : Finset (Assignment (razgonGraph k h).numV)) (N : OneNBP (razgonGraph k h).numV),
      WellFormedOneNBP N = true →
      (∀ x : Assignment (razgonGraph k h).numV, evalOneNBP N x = true ↔ x ∈ F) →
      F ⊆ phiSet (razgonGraph k h) →
      ((phiSet (razgonGraph k h)).card : ℝ) ≤
        (2 : ℝ) ^ Real.sqrt ((razgonGraph k h).numV : ℝ) * (F.card : ℝ) →
      ((razgonGraph k h).numV : ℝ) ^ ((k : ℝ) / (theorem3RealDivisor : ℝ)) ≤ (N.size : ℝ)
  hard_class_exists : ∀ {k : Nat}, theorem3MinK ≤ k →
    ∃ h₀ : Nat, ∀ h ≥ h₀,
      HasTreeWidth (razgonGraph k h).toHypergraph (k - 1) ∧
      (razgonGraph k h).HasMaxDeg 6 ∧
      k ^ 10 ≤ (razgonGraph k h).numV ∧
      ∀ (F : Finset (Assignment (razgonGraph k h).numV)) (N : OneNBP (razgonGraph k h).numV),
        WellFormedOneNBP N = true →
        (∀ x : Assignment (razgonGraph k h).numV, evalOneNBP N x = true ↔ x ∈ F) →
        F ⊆ phiSet (razgonGraph k h) →
        ((phiSet (razgonGraph k h)).card : ℝ) ≤
          (2 : ℝ) ^ Real.sqrt ((razgonGraph k h).numV : ℝ) * (F.card : ℝ) →
        ((razgonGraph k h).numV : ℝ) ^ ((k : ℝ) / (theorem3RealDivisor : ℝ)) ≤ (N.size : ℝ)

/-- Canonical witness proving `Razgon17PartialMatchingWidthSuite`. -/
theorem razgon17_partial_matching_width_suite : Razgon17PartialMatchingWidthSuite where
  tr_sandwich := tr_sandwich_nat_log3
  thm1_ternary := fun hp hconn hc m h V SV hm hpm hpL =>
    theorem1_completeTernary_witnessing hp hconn hc m h V SV hm hpm hpL
  thm2_pmw := theorem2_bounded_tw_partialMatchingWidth
  thm6_scdt := theorem6_scdt_weight_le_alphaU
  thm4_scdt := theorem4_solution_counting_bound
  unif_spec := uniformizeOneNBP_spec
  prop1_unif_paths := prop1_uniformOneNBP_path_vars_eq
  prop2_rect_forced := prop2_separated_matching_forced
  thm5_single_bottleneck := theorem5_single_bottleneck_lower_bound
  lem8_multi_bottleneck := lemma8_multi_bottleneck_trace
  thm3_nat_nrobp_lb := theorem3_bounded_tw_nrobp_lower_bound
  thm3_real_nrobp_lb := theorem3_bounded_tw_nrobp_real_lower_bound
  hard_class_exists := exists_bounded_tw_class_hard_for_nrobp

/-! ## Section 3: `Type 0` Anchors & Peano-Free Unconditional Barriers -/

/-- **Unconditional `Razgon '17` + `Type 0` + Peano-Free Barriers Synthesis:**
combines `razgon17_partial_matching_width_suite` and the concrete kernel witnesses with
`Type 0` clocked `BinaryMachine` / `HeytingFPBinaryBridge` bridges, `SATCertificate.{InP, InNP}`,
`ConstructiveKarpLipton.InPPoly`, choice-free circuit separations, Three-Barrier separation, and
Pich's `V⁰ / VTC⁰ / VNC¹` witnessing contrast without requiring `[Entailment.Consistent Peano]`. -/
theorem razgon17_unconditional_nrobp_and_barriers_synthesis :
    Razgon17PartialMatchingWidthSuite ∧
    (tr 40 = 3 ∧ (phiSet (razgonGraph 4 0)).card = 3 ∧
      PNP.HeytingFPBinaryBridge.BMDecidableInP phi40Word) ∧
    (PNP.HeytingRefutationLattice.PolyTimeFn (fun x => [phi40Word x]) ∧
      (∀ f : PNP.SATCertificate.Word → PNP.SATCertificate.Word,
        PNP.HeytingFPBinaryBridge.CorePolyTimeFn f ↔
          PNP.HeytingFPBinaryBridge.BMPolyTimeFn f) ∧
      (∀ I J K : PNP.HeytingFPBinaryBridge.BMSearchIdeal, I ⊓ J ≤ K ↔ I ≤ J ⇨ K)) ∧
    ((PNP.SATCertificate.InP PNP.SATCertificate.satWord ↔
        PNP.SATCertificate.satExists.Evalb (M := Nat) ![]) ∧
      (∀ {L : PNP.SATCertificate.Word → Bool},
        PNP.SATCertificate.InNP L →
          PNP.SATCertificate.PolyPrimrecReduces L PNP.SATCertificate.satWord) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      (∀ c k : Nat, ∀ n ≥ 2 ^ (c + k + 5),
        ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k))) ∧
    (∀ L : List Bool → Bool,
      PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
        PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
    (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
      ¬ PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
    (IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
      [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) := by
  have hhey := PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis
  have hunc := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hbar := PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis
  have hpich := PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast
  refine ⟨razgon17_partial_matching_width_suite,
    ⟨concrete_tr_values.2.2.2.2.2.2.2.2.2, concrete_razgon40_phi_and_onbp.2.2.2.1,
      phi40Word_bmDecidableInP⟩,
    ⟨PNP.HeytingFPBinaryBridge.bmDecider_to_wordExpr_polyTimeFn phi40Word_bmDecidableInP,
      hhey.1, hhey.2.1⟩,
    ⟨PNP.SATCertificate.inP_satWord_iff_satExists,
      fun hL => PNP.SATCertificate.inNP_polyPrimrecReduces_satWord hL,
      PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly⟩,
    ⟨hunc.1, fun c k => (hunc.2.2.1 c k).2⟩,
    hbar.1.1, hbar.2.2.2.2.2, hpich.1.2.2.2.2.2⟩

/-! ## Section 4: Grand Capstone (`[FFL.Entailment.Consistent Peano]` Isolated) -/

/-- **Grand Capstone (`razgon17_partial_matching_width_grand_atlas`):**
single capstone isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`,
uniting the complete `Razgon '17` syntactic/uniform `1-NBP` `n^{Ω(k)}` suite, concrete witnesses,
`HeytingFPBinaryBridge` polynomial search lattice, `V⁰/VTC⁰/VNC¹` unprovability barriers, and
all four complexity barriers (`Relativization`, `Natural Proofs`, `Algebrization`, and
`Pich VTC⁰/VNC¹`) with their white-box/non-extensional escape routes. -/
theorem razgon17_partial_matching_width_grand_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    Razgon17PartialMatchingWidthSuite ∧
    (PNP.HeytingFPBinaryBridge.BMDecidableInP phi40Word ∧
      ∀ (S : PNP.HeytingFPBinaryBridge.BMVerifiableSearchProblem) (d : Nat),
        PNP.HeytingFPBinaryBridge.InBMFPPolyIO S.toSearchProblem ∨
        PNP.HeytingFPBinaryBridge.InBMFPPolyAE (PNP.HeytingFPBinaryBridge.bmSearchNegDeg d S.toSearchProblem)) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
    (∀ (p : PNP.BinaryMachine.Program) (x : PNP.SATCertificate.Word) (m T : Nat),
      200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
    (∀ L : List Bool → Bool,
      PNP.OracleComplexityClasses.InNPA
        (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L →
        PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ lenTerm fBit,
      (∀ n : Nat,
        let N := n + (5 * n + 1) + 2 +
          PNP.SecondOrderBoundedArith.circuitEncLen n (5 * n + 1)
        n + (5 * n + 1) ≤ lenTerm.evalLen (fun _ => 0)
          (PNP.ParisWilkieAC0FregeIndependence.singleLen N)) →
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 lenTerm (PNP.PichVTC0AndVNC1Unprovability.witnessedCircuitLBMatrix fBit)])) := by
  have hhey := PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis
  have h4 := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  have h3p := PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample
  have h3 := PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis
  have hpich := PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast
  refine ⟨razgon17_partial_matching_width_suite,
    ⟨phi40Word_bmDecidableInP, hhey.2.2.2.2.2.1⟩,
    ⟨h3p.2.1, h3p.2.2.2.1⟩,
    fun p x m T => (h4.2.2.1.1 p x m T).2,
    h3.2.2.2.2.1,
    h4.2.1.1,
    hpich.2.1⟩

end PNP.PartialMatchingWidthNROBPAtlas
