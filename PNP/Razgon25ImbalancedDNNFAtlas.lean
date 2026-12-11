/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Razgon25TargetTripleCore
import PNP.Razgon25MainstreamDNNFCore
import PNP.Razgon25ImbalancedDNNFLowerBoundTheorem
import PNP.PartialMatchingWidthCore
import PNP.SolutionCountingDecisionTreeCore
import PNP.ReadOnceNBPProofCore
import PNP.BoundedTreewidthNROBPLowerBoundTheorem
import PNP.PartialMatchingWidthNROBPAtlas
import PNP.HeytingFPBinaryBridge
import PNP.GrandBarrierSynthesis
import PNP.AlgebrizationBarrier
import PNP.PichVTC0AndVNC1Unprovability

/-!
# Imbalanced Decision DNNF (`∧_{d,α}-FBDD`) `n^{Ω((1 - α) √k)}` Grand Atlas (`Razgon '25`)

Integrates our complete constructive formalization of Igor Razgon, *Decision DNNFs with imbalanced
conjunction cannot efficiently represent CNFs of bounded width* (`https://arxiv.org/abs/2505.16012`,
`§1, §2.2, §3, §4, Appendix A`) with `Razgon '17` `1-NBP` lower bounds, `Type 0` clocked
`BinaryMachine` / `HeytingFPBinaryBridge` complexity anchors, and all complexity-theoretic barriers
(`Relativization`, `Natural Proofs`, `Algebrization`, `Pich VTC⁰ / VNC¹`) without direct `Mathlib`
imports or custom axioms:

1. **Concrete Kernel-Checked Witnesses (`Section 1`):**
   - Verified `thGraph 2 0 = razgonGraph 4 0` correspondence, deterministic `1-BP` embedding
     `OneNBP.toDecDNNF phi40OneNBP` (`WellFormedDecDNNF = true`, `size = 4`, `conjCount = 0`),
     exact `thGraph 2 1` edge/degree/treewidth counts and explicit `Claim 2` orientation inequality,
     `Lemma 3` non-breaking counterwitness, explicit `Theorem 19` `4`-multiple fallback (`h₁ = 2`,
     `h = 3`), `threshQ 8 1 2 = 2`, and `fptDecDNNF 2 1` upper-bound certificate.
2. **Complete `Razgon '25` Suite & Hierarchy Extension (`Section 2`):**
   - `Razgon25ImbalancedDNNFSuite` bundling `Prop 2`, `Theorem 4`, `Lemmas 2–3, 5–6, 8–12, 13–21`,
     `Theorem 19`, inline `Claim 2`, `Theorem 7`, `Theorem 1`, and constructive FPT unrestricted
     `DecDNNF` (`size ≤ 4 * 4 ^ k * ternSize h`).
   - Strict model hierarchy `razgon25_hierarchy_and_nrobp_synthesis` uniting deterministic `1-BP`
     embeddings, `1-NBP` `n^{Ω(k)}` bounds (`Razgon '17`), `∧_{d,α}-FBDD` `n^{Ω((1 - α) √k)}`
     bounds (`Razgon '25`), and FPT unrestricted `DecDNNF` upper bounds on `thGraph k h`.
3. **`Type 0` Clocked `DecDNNF` Anchors & Peano-Free Barriers (`Section 3`):**
   - Connects concrete `phi40OneNBP.toDecDNNF` word semantics directly to `BMDecidableInP phi40Word`,
     `HeytingFPBinaryBridge`, `SATCertificate`, `InPPoly`, `Three-Barrier`, and `V⁰/VTC⁰/VNC¹`.
4. **Isolated `Peano`-Consistent Grand Capstone (`Section 4`):**
   - `razgon25_imbalanced_decdnnf_grand_atlas` isolating `[FFL.Entailment.Consistent Peano]`.
-/

set_option autoImplicit false

namespace PNP.Razgon25ImbalancedDNNFAtlas

open PNP.FiniteSearch
open PNP.GraphBranchWidthAndTreeWidthCore
open PNP.PartialMatchingWidthCore
open PNP.SolutionCountingDecisionTreeCore
open PNP.ReadOnceNBPProofCore
open PNP.BoundedTreewidthNROBPLowerBoundTheorem
open PNP.PartialMatchingWidthNROBPAtlas
open PNP.Razgon25TargetTripleCore
open PNP.Razgon25MainstreamDNNFCore
open PNP.Razgon25ImbalancedDNNFLowerBoundTheorem

/-! ## Section 1: Concrete Kernel-Checked Witnesses -/

/-- Exact definitional identification between `thGraph 2 0` and `razgonGraph 4 0`. -/
theorem thGraph_2_0_eq_razgonGraph_4_0 : thGraph 2 0 = razgonGraph 4 0 := rfl

/-- Concrete `DecDNNF` obtained by embedding the deterministic `1-BP` `phi40OneNBP`. -/
def phi40DecDNNF : DecDNNF 2 :=
  OneNBP.toDecDNNF phi40OneNBP

/-- Kernel-checked verification of `phi40DecDNNF`: syntactic well-formedness, zero conjunction
gates (`conjCount = 0`), node count `4`, and exact equivalence with `phiCNF (thGraph 2 0)`. -/
theorem concrete_phi40_decdnnf_witness :
    WellFormedDecDNNF phi40DecDNNF = true ∧
    phi40DecDNNF.size = 4 ∧
    phi40DecDNNF.conjCount = 0 ∧
    (∀ x : Assignment 2, evalDecDNNF phi40DecDNNF x = (phiCNF (thGraph 2 0)).eval x) := by
  have hconc := concrete_razgon40_phi_and_onbp
  have hwf1 : WellFormedOneNBP phi40OneNBP = true := hconc.2.2.2.2.1
  have hdet1 : phi40OneNBP.isDet = true := by decide
  have hspec := oneNBP_toDecDNNF_spec hwf1 hdet1
  refine ⟨hspec.1, by decide, hspec.2.2.1, fun x => ?_⟩
  rw [show evalDecDNNF phi40DecDNNF x = evalOneNBP phi40OneNBP x from hspec.2.2.2 x]
  exact hconc.2.2.2.2.2.1 x

private def indSet21 : Finset (Fin (thGraph 2 1).numV) :=
  {⟨0, by decide⟩, ⟨5, by decide⟩}

/-- Kernel-checked concrete structural parameters of `thGraph 2 1`, its `2`-vertex independent set
`{0, 5}`, its explicit `Claim 2` orientation probability bound (`2^10 = 1024`), and its constructive
FPT unrestricted `DecDNNF` upper bound (`≤ 256` nodes). -/
theorem concrete_thGraph_2_1_and_fpt_ub :
    (thGraph 2 1).numV = 8 ∧
    (thGraph 2 1).edgePairs.length = 10 ∧
    (thGraph 2 1).HasMaxDeg 6 ∧
    HasTreeWidth (thGraph 2 1).toHypergraph 3 ∧
    IsIndepSet (thGraph 2 1) indSet21 ∧
    ((Finset.univ.filter fun ω : EdgeOrient (thGraph 2 1) =>
      ∀ v ∈ indSet21,
        orientAssign (thGraph 2 1) ω v = true).card * 64 ^ 2 ≤
      2 ^ (thGraph 2 1).edgePairs.length * 63 ^ 2) ∧
    (∃ B : DecDNNF (thGraph 2 1).numV,
      WellFormedDecDNNF B = true ∧
      (∀ x : Assignment (thGraph 2 1).numV, evalDecDNNF B x = (phiCNF (thGraph 2 1)).eval x) ∧
      B.size ≤ 256) := by
  have hind : IsIndepSet (thGraph 2 1) indSet21 := by
    intro u hu v hv
    simp [indSet21] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide
  have hclaim := claim2_indep_set_orient_prob (thGraph_maxDeg_le_six 2 1) indSet21 hind
  have hsc : indSet21.card = 2 := by decide
  rw [hsc] at hclaim
  obtain ⟨B, hwfB, hevB, hszB⟩ := fptDecDNNF_spec 2 1 (by decide)
  have h256 : 4 * 4 ^ 2 * ternSize 1 = 256 := by decide
  have hep21 : (thGraph 2 1).edgePairs.length = 10 := by decide
  have htw21 : HasTreeWidth (thGraph 2 1).toHypergraph 3 :=
    prop2_thGraph_treeWidth_le (k := 2) (h := 1) (by decide)
  refine ⟨rfl, hep21, thGraph_maxDeg_le_six 2 1, htw21, hind, hclaim,
    ⟨B, hwfB, hevB, hszB.trans_eq h256⟩⟩

/-- Concrete boundary witnesses for `Lemma 3` non-breaking (`SplitsAcross` fails on connected
`thGraph 2 0` across `{0}`), exact `threshQ 8 1 2 = 2`, and the `Theorem 19` `4`-multiple fallback
formula `h₁ + 4 * ((h - h₁) / 4)` at `(h₁ = 2, h = 3)`. -/
theorem concrete_boundary_and_repair_witnesses :
    ¬ SplitsAcross (fun x => (phiCNF (thGraph 2 0)).eval x = true ∧
        extendsBool x (emptyPA 2) = true)
      ({⟨0, by decide⟩} : Finset (Fin 2)) ∧
    threshQ 8 1 2 = 2 ∧
    (2 + 4 * ((3 - 2) / 4) = 2) ∧
    (1 ≤ ternSize 1 ∧ 256 ≤ (256 : Nat)) := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · intro hsp
    let g₀ : Assignment 2 := fun _ => true
    have hsat0 : (phiCNF (thGraph 2 0)).eval g₀ = true := by decide
    have hpa0 : extendsBool g₀ (emptyPA 2) = true := by decide
    have hconn : (thGraph 2 0).IsConnectedOn Finset.univ := by
      refine ⟨⟨⟨0, by decide⟩, Finset.mem_univ _⟩, fun x _ y _ => ?_⟩
      have hxt : x.1 < 2 := x.isLt
      have hyt : y.1 < 2 := y.isLt
      have hx : x.1 = 0 ∨ x.1 = 1 := by omega
      have hy : y.1 = 0 ∨ y.1 = 1 := by omega
      have hadj01 : (thGraph 2 0).adj ⟨0, by decide⟩ ⟨1, by decide⟩ = true := by decide
      have hadj10 : (thGraph 2 0).adj ⟨1, by decide⟩ ⟨0, by decide⟩ = true := by decide
      rcases hx with hx0 | hx1 <;> rcases hy with hy0 | hy1
      · have : x = y := Fin.ext (by omega)
        subst this; exact ⟨.nil _ (Finset.mem_univ _)⟩
      · have hx' : x = ⟨0, by decide⟩ := Fin.ext hx0
        have hy' : y = ⟨1, by decide⟩ := Fin.ext hy1
        subst hx' hy'
        exact ⟨.cons (Finset.mem_univ _) hadj01 (.nil _ (Finset.mem_univ _))⟩
      · have hx' : x = ⟨1, by decide⟩ := Fin.ext hx1
        have hy' : y = ⟨0, by decide⟩ := Fin.ext hy0
        subst hx' hy'
        exact ⟨.cons (Finset.mem_univ _) hadj10 (.nil _ (Finset.mem_univ _))⟩
      · have : x = y := Fin.ext (by omega)
        subst this; exact ⟨.nil _ (Finset.mem_univ _)⟩
    have hres := lemma3_phi_no_break hsat0 hpa0 hconn
      (fun _ _ => rfl) (fun _ _ _ _ he => by cases he) hsp
    rcases hres with hsub | hdisj
    · have hmem : (⟨1, by decide⟩ : Fin 2) ∈ ({⟨0, by decide⟩} : Finset (Fin 2)) :=
        hsub (Finset.mem_univ (⟨1, by decide⟩ : Fin (thGraph 2 0).numV))
      revert hmem
      decide
    · have hm := Finset.disjoint_left.mp hdisj (Finset.mem_univ ⟨0, by decide⟩)
      exact hm (Finset.mem_singleton_self _)
  · apply Nat.le_antisymm
    · by_contra hgt
      have h3 : 3 ≤ threshQ 8 1 2 := by omega
      have hpow := (le_threshQ_iff_pow_le (n := 8) (p := 1) (q := 2) (by decide) (by decide)).mp h3
      omega
    · exact (le_threshQ_iff_pow_le (n := 8) (p := 1) (q := 2) (by decide) (by decide)).mpr (by decide)

/-! ## Section 2: Complete `Razgon '25` Suite & Model Hierarchy Extension -/

/-- Complete constructive record bundling all main definitions and theorems formalized from
Razgon '25 (`https://arxiv.org/abs/2505.16012`, `§1, §2.2, §3, §4, Appendix A`), including the
FPT unrestricted `DecDNNF` upper bound separating `∧_{d,α}-FBDD` from unrestricted `DecDNNF`. -/
structure Razgon25ImbalancedDNNFSuite : Prop where
  prop2_tw : ∀ {k h : Nat}, 1 ≤ k → HasTreeWidth (thGraph k h).toHypergraph (2 * k - 1)
  max_deg6 : ∀ k h : Nat, (thGraph k h).HasMaxDeg 6
  one_nbp_embed : ∀ {n : Nat} {N : OneNBP n},
    WellFormedOneNBP N = true → N.isDet = true →
    WellFormedDecDNNF (OneNBP.toDecDNNF N) = true ∧
    (OneNBP.toDecDNNF N).size = N.size ∧
    (OneNBP.toDecDNNF N).conjCount = 0 ∧
    (∀ x : Assignment n, evalDecDNNF (OneNBP.toDecDNNF N) x = evalOneNBP N x)
  thm4_decomp : ∀ {n : Nat} {B : DecDNNF n} (_ : WellFormedDecDNNF B = true)
    {u : Nat} (P : TargetPath B u) {x : Assignment n},
    extendsBool x P.pa = true →
    (evalDecDNNF B x = true ↔ evalAt B u x = true ∧ ∀ w ∈ P.altList, evalAt B w x = true)
  thm4_noness : ∀ {n : Nat} {B : DecDNNF n} (_ : WellFormedDecDNNF B = true)
    {u : Nat} (P : TargetPath B u) {x y : Assignment n},
    extendsBool x P.pa = true →
    (∀ v ∈ P.varSet ∪ varsAt B u ∪ P.altVars, x v = y v) →
    evalDecDNNF B x = evalDecDNNF B y
  thm4_splice : ∀ {n : Nat} {B : DecDNNF n} (_ : WellFormedDecDNNF B = true)
    {u : Nat} (P : TargetPath B u) {g h : Assignment n},
    evalDecDNNF B g = true → extendsBool g P.pa = true → evalAt B u h = true →
    evalDecDNNF B (fun v => if v ∈ varsAt B u then h v else g v) = true
  lem2_neg : ∀ {G : SGraph} {P : PartialAssign G.numV}
    {g₀ : Assignment G.numV},
    (phiCNF G).eval g₀ = true → extendsBool g₀ P = true →
    ∀ {u : Fin G.numV}, P u = none →
    (∀ w : Fin G.numV, G.adj u w = true → P w ≠ some false) →
    (phiCNF G).eval (unfixedNegExt P u) = true ∧
    extendsBool (unfixedNegExt P u) P = true ∧
    unfixedNegExt P u u = false
  lem3_no_break : ∀ {G : SGraph} {P : PartialAssign G.numV}
    {g₀ : Assignment G.numV},
    (phiCNF G).eval g₀ = true → extendsBool g₀ P = true →
    ∀ {U A : Finset (Fin G.numV)}, G.IsConnectedOn U →
    (∀ u ∈ U, P u = none) →
    (∀ u ∈ U, ∀ w : Fin G.numV, G.adj u w = true → P w ≠ some false) →
    SplitsAcross (fun x => (phiCNF G).eval x = true ∧ extendsBool x P = true) A →
    U ⊆ A ∨ Disjoint U A
  lem5_unfixed : ∀ {G : SGraph} {B : DecDNNF G.numV} (_ : WellFormedDecDNNF B = true)
    (_ : ∀ x : Assignment G.numV, evalDecDNNF B x = (phiCNF G).eval x)
    {thresh u : Nat} {P : TargetPath B u}, P.IsMainstream thresh →
    ∀ {g₀ : Assignment G.numV},
    (phiCNF G).eval g₀ = true → extendsBool g₀ P.pa = true →
    ∀ {U : Finset (Fin G.numV)}, G.IsConnectedOn U →
    thresh < U.card → 2 ≤ U.card → Disjoint U P.varSet →
    (∀ v ∈ U, ∀ w : Fin G.numV, G.adj v w = true → P.pa w ≠ some false) →
    U ⊆ varsAt B u ∧ thresh < (varsAt B u).card
  lem6_splice : ∀ {G : SGraph} {B : DecDNNF G.numV} (_ : WellFormedDecDNNF B = true)
    (_ : ∀ x : Assignment G.numV, evalDecDNNF B x = (phiCNF G).eval x)
    {u : Nat} (P : TargetPath B u) {g h : Assignment G.numV},
    (phiCNF G).eval g = true → extendsBool g P.pa = true → evalAt B u h = true →
    ∀ {x y : Fin G.numV}, x ∈ varsAt B u → y ∉ varsAt B u →
    ∃ z : Assignment G.numV, (phiCNF G).eval z = true ∧ z x = h x ∧ z y = g y
  lem8_triple_rat : ∀ {k h p q : Nat}, (hk256 : 256 ≤ k) → (_hh : 1 ≤ h) →
    (hp : 0 < p) → (hpq : p < q) →
    2 * q * (Nat.clog 2 h + 2 * Nat.clog 3 k + 3) ≤ (q - p) * h →
    ∀ {π : List (Fin (thGraph k h).numV)}, IsPermList Finset.univ π →
    let hex : ∃ m : Nat, (ternSize h * k) ^ p < m ^ q :=
      ⟨ternSize h * k + 1, lt_of_le_of_lt
        (Nat.pow_le_pow_right (Nat.mul_pos (ternSize_pos h) (by omega)) (Nat.le_of_lt hpq))
        (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega))⟩
    let thresh := Nat.find hex - 1
    ∃ m ≤ π.length, ∃ U₀ U₁ : Finset (Fin (thGraph k h).numV),
      TargetTriple (thGraph k h) thresh (π.take m).toFinset U₀ U₁ ∧
      (q - p) * h * Nat.sqrt k ≤ 520 * q * U₀.card
  lem9_mainstream_triple : ∀ {k h p q : Nat}, 256 ≤ k → 1 ≤ h → 0 < p → p < q →
    2 * q * (Nat.clog 2 h + 2 * Nat.clog 3 k + 3) ≤ (q - p) * h →
    ∀ {B : DecDNNF (thGraph k h).numV}, WellFormedDecDNNF B = true →
    (∀ x : Assignment (thGraph k h).numV, evalDecDNNF B x = (phiCNF (thGraph k h)).eval x) →
    B.IsAlphaImbalancedQ p q →
    ∀ {g : Assignment (thGraph k h).numV}, (phiCNF (thGraph k h)).eval g = true →
    let thresh := threshQ (thGraph k h).numV p q
    ∃ (u : Nat) (P : TargetPath B u) (U₀ U₁ : Finset (Fin (thGraph k h).numV)),
      P.IsMainstream thresh ∧
      extendsBool g P.pa = true ∧
      TargetTriple (thGraph k h) thresh P.varSet U₀ U₁ ∧
      (q - p) * h * Nat.sqrt k ≤ 520 * q * U₀.card
  lem10_indep : ∀ {G : SGraph} {n : Nat} (hn : n = G.numV)
    {B : DecDNNF n}, WellFormedDecDNNF B = true →
    ∀ {thresh u : Nat} (P : TargetPath B u) {U₀ U₁ : Finset (Fin G.numV)},
    TargetTriple G thresh (hn ▸ P.varSet) U₀ U₁ →
    let pa' : PartialAssign G.numV := hn ▸ P.pa
    IsIndepSet G (forcedVertI G pa' U₀) ∧ U₀.card ≤ (forcedVertI G pa' U₀).card
  lem11_pos_vars : ∀ {G : SGraph} {B : DecDNNF G.numV},
    WellFormedDecDNNF B = true →
    (∀ x : Assignment G.numV, evalDecDNNF B x = (phiCNF G).eval x) →
    ∀ {thresh u : Nat}, 1 ≤ thresh → ∀ {P : TargetPath B u}, P.IsMainstream thresh →
    ∀ {g₀ : Assignment G.numV}, (phiCNF G).eval g₀ = true → extendsBool g₀ P.pa = true →
    ∀ {U₀ U₁ : Finset (Fin G.numV)}, TargetTriple G thresh P.varSet U₀ U₁ →
    (U₁ ∪ posVertices G P.pa U₀) ⊆ varsAt B u ∧
    ∀ x ∈ U₁ ∪ posVertices G P.pa U₀, ∃ h : Assignment G.numV, evalAt B u h = true ∧ h x = false
  lem12_forced_true : ∀ {G : SGraph} {B : DecDNNF G.numV},
    WellFormedDecDNNF B = true →
    (∀ x : Assignment G.numV, evalDecDNNF B x = (phiCNF G).eval x) →
    ∀ {thresh u : Nat}, 1 ≤ thresh → ∀ {P : TargetPath B u}, P.IsMainstream thresh →
    ∀ {g₀ : Assignment G.numV}, (phiCNF G).eval g₀ = true → extendsBool g₀ P.pa = true →
    ∀ {U₀ U₁ : Finset (Fin G.numV)}, TargetTriple G thresh P.varSet U₀ U₁ →
    ∀ {g : Assignment G.numV}, (phiCNF G).eval g = true →
    ∀ (P' : TargetPath B u), extendsBool g P'.pa = true →
    ∀ z ∈ forcedVertI G P.pa U₀, g z = true
  claim2_orient : ∀ {G : SGraph}, G.HasMaxDeg 6 →
    ∀ (S : Finset (Fin G.numV)), IsIndepSet G S →
    (Finset.univ.filter fun ω : EdgeOrient G => ∀ u ∈ S, orientAssign G ω u = true).card *
      64 ^ S.card ≤ 2 ^ G.edgePairs.length * 63 ^ S.card
  thm7_ratio : ∀ {k h p q : Nat}, 256 ≤ k → 1 ≤ h → 0 < p → p < q →
    2 * q * (Nat.clog 2 h + 2 * Nat.clog 3 k + 3) ≤ (q - p) * h →
    ∀ {B : DecDNNF (thGraph k h).numV}, WellFormedDecDNNF B = true →
    (∀ x : Assignment (thGraph k h).numV, evalDecDNNF B x = (phiCNF (thGraph k h)).eval x) →
    B.IsAlphaImbalancedQ p q →
    let R := ((q - p) * h * Nat.sqrt k) / (520 * q)
    64 ^ R ≤ B.size * 63 ^ R
  thm7_rat : ∀ {k h p q : Nat}, 256 ≤ k → 1 ≤ h → 0 < p → p < q →
    2 * q * (Nat.clog 2 h + 2 * Nat.clog 3 k + 3) ≤ (q - p) * h →
    ∀ {B : DecDNNF (thGraph k h).numV}, WellFormedDecDNNF B = true →
    (∀ x : Assignment (thGraph k h).numV, evalDecDNNF B x = (phiCNF (thGraph k h)).eval x) →
    B.IsAlphaImbalancedQ p q →
    ((thGraph k h).numV : ℝ) ^ (((1 - (p : ℝ) / (q : ℝ)) * Real.sqrt (k : ℝ)) / 374400) ≤
      (B.size : ℝ)
  thm7_real : ∀ {k : Nat}, 256 ≤ k → ∀ {α : ℝ}, 0 < α → α < 1 →
    ∃ h_min : Nat, 1 ≤ h_min ∧
      ∀ h ≥ h_min, ∀ (B : DecDNNF (thGraph k h).numV),
        WellFormedDecDNNF B = true →
        (∀ x : Assignment (thGraph k h).numV, evalDecDNNF B x = (phiCNF (thGraph k h)).eval x) →
        DecDNNF.IsAlphaImbalanced B α →
        ((thGraph k h).numV : ℝ) ^ (((1 - α) * Real.sqrt (k : ℝ)) / 748800) ≤ (B.size : ℝ)
  thm1_bounded_tw_lb : ∀ {K : Nat}, 512 ≤ K → ∀ {α : ℝ}, 0 < α → α < 1 →
    let k := (K + 1) / 2
    ∃ h_min : Nat, 1 ≤ h_min ∧
      ∀ h ≥ h_min,
        HasTreeWidth (thGraph k h).toHypergraph K ∧
        (thGraph k h).HasMaxDeg 6 ∧
        ∀ (B : DecDNNF (thGraph k h).numV),
          WellFormedDecDNNF B = true →
          (∀ x : Assignment (thGraph k h).numV, evalDecDNNF B x = (phiCNF (thGraph k h)).eval x) →
          DecDNNF.IsAlphaImbalanced B α →
          ((thGraph k h).numV : ℝ) ^ (((1 - α) * Real.sqrt (K : ℝ)) / 1497600) ≤ (B.size : ℝ)
  hard_class_exists : ∀ {K : Nat}, 512 ≤ K → ∀ {α : ℝ}, 0 < α → α < 1 →
    ∃ h_min : Nat, ∀ h ≥ h_min,
      let G := thGraph ((K + 1) / 2) h
      HasTreeWidth G.toHypergraph K ∧
      G.HasMaxDeg 6 ∧
      h ≤ G.numV ∧
      ∀ (B : DecDNNF G.numV),
        WellFormedDecDNNF B = true →
        (∀ x : Assignment G.numV, evalDecDNNF B x = (phiCNF G).eval x) →
        DecDNNF.IsAlphaImbalanced B α →
        (G.numV : ℝ) ^ (((1 - α) * Real.sqrt (K : ℝ)) / 1497600) ≤ (B.size : ℝ)
  fpt_unrestricted_ub : ∀ (k h : Nat), 1 ≤ k →
    ∃ B : DecDNNF (thGraph k h).numV,
      WellFormedDecDNNF B = true ∧
      (∀ x : Assignment (thGraph k h).numV, evalDecDNNF B x = (phiCNF (thGraph k h)).eval x) ∧
      B.size ≤ 4 * 4 ^ k * ternSize h

/-- Canonical constructive witness proving `Razgon25ImbalancedDNNFSuite`. -/
theorem razgon25_imbalanced_decdnnf_suite : Razgon25ImbalancedDNNFSuite where
  prop2_tw := prop2_thGraph_treeWidth_le
  max_deg6 := thGraph_maxDeg_le_six
  one_nbp_embed := @oneNBP_toDecDNNF_spec
  thm4_decomp := @theorem4_decomp
  thm4_noness := @theorem4_v0_nonessential
  thm4_splice := @theorem4_splice_node
  lem2_neg := @lemma2_unfixed_neg_witness
  lem3_no_break := @lemma3_phi_no_break
  lem5_unfixed := @lemma5_mainstream_contains_unfixed
  lem6_splice := @lemma6_carry_splice
  lem8_triple_rat := @lemma8_target_triple_rat
  lem9_mainstream_triple := @lemma9_mainstream_target_triple
  lem10_indep := @lemma10_forced_indep_set
  lem11_pos_vars := @lemma11_pos_sub_varsAt_and_neg_ext
  lem12_forced_true := @lemma12_forced_all_true
  claim2_orient := @claim2_indep_set_orient_prob
  thm7_ratio := @theorem7_ratio_bound
  thm7_rat := @theorem7_imbalanced_decdnnf_lb_rat
  thm7_real := @theorem7_imbalanced_decdnnf_lb_real
  thm1_bounded_tw_lb := @theorem1_bounded_tw_imbalanced_decdnnf_lb
  hard_class_exists := @exists_bounded_tw_class_hard_for_imbalanced_decdnnf
  fpt_unrestricted_ub := fptDecDNNF_spec

/-- **Strict Model Hierarchy Synthesis (`razgon25_hierarchy_and_nrobp_synthesis`):**
Unites the full `Razgon '17` `1-NBP` suite (`n^{Ω(k)}` lower bound on `razgonGraph k h`),
the full `Razgon '25` `∧_{d,α}-FBDD` suite (`n^{Ω((1 - α) √k)}` XP lower bound on
`thGraph k h` for every `α ∈ (0, 1)`, including deterministic `1-BP` embedding via
`OneNBP.toDecDNNF`), and the constructive FPT unrestricted `DecDNNF` upper bound
(`size ≤ 4 * 4 ^ k * ternSize h`) over the same bounded-treewidth graph family. -/
theorem razgon25_hierarchy_and_nrobp_synthesis :
    Razgon17PartialMatchingWidthSuite ∧
    Razgon25ImbalancedDNNFSuite ∧
    (∀ {n : Nat} {N : OneNBP n}, WellFormedOneNBP N = true → N.isDet = true →
      DecDNNF.IsAlphaImbalanced (OneNBP.toDecDNNF N) (1 / 2 : ℝ)) ∧
    (∀ (k h : Nat), 1 ≤ k →
      HasTreeWidth (thGraph k h).toHypergraph (2 * k - 1) ∧
      (thGraph k h).HasMaxDeg 6 ∧
      ∃ B : DecDNNF (thGraph k h).numV,
        WellFormedDecDNNF B = true ∧
        (∀ x : Assignment (thGraph k h).numV, evalDecDNNF B x = (phiCNF (thGraph k h)).eval x) ∧
        B.size ≤ 4 * 4 ^ k * ternSize h) := by
  refine ⟨razgon17_partial_matching_width_suite, razgon25_imbalanced_decdnnf_suite, ?_, ?_⟩
  · intro n N _ hdet i hi
    have hmem : (OneNBP.toDecDNNF N).nodes.getD i .falseSink ∈ (OneNBP.toDecDNNF N).nodes := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rcases List.mem_map.mp hmem with ⟨nd, hnd_mem, hnd_eq⟩
    have hnd_det := (List.all_eq_true.mp hdet) nd hnd_mem
    cases nd with
    | falseSink => rw [← hnd_eq]; trivial
    | trueSink => rw [← hnd_eq]; trivial
    | branch _ _ _ => rw [← hnd_eq]; trivial
    | orNode _ _ => cases hnd_det
  · intro k h hk
    exact ⟨prop2_thGraph_treeWidth_le hk, thGraph_maxDeg_le_six k h, fptDecDNNF_spec k h hk⟩

/-! ## Section 3: `Type 0` Anchors & Peano-Free Unconditional Barriers -/

/-- **Unconditional `Razgon '25` + `Type 0` + Peano-Free Barriers Synthesis:**
Combines `Razgon25ImbalancedDNNFSuite`, the `1-NBP` / `∧_{d,α}-FBDD` / unrestricted `DecDNNF`
hierarchy, concrete `phi40DecDNNF` and `thGraph 2 1` witnesses, `Type 0` clocked `BinaryMachine` /
`HeytingFPBinaryBridge` bridges, `SATCertificate.{InP, InNP}`, `ConstructiveKarpLipton.InPPoly`,
choice-free circuit separations, Three-Barrier separation, and Pich's `V⁰ / VTC⁰ / VNC¹` witnessing
contrast without requiring `[FFL.Entailment.Consistent Peano]`. -/
theorem razgon25_unconditional_decdnnf_and_barriers_synthesis :
    Razgon25ImbalancedDNNFSuite ∧
    Razgon17PartialMatchingWidthSuite ∧
    (WellFormedDecDNNF phi40DecDNNF = true ∧
      phi40DecDNNF.size = 4 ∧
      phi40DecDNNF.conjCount = 0 ∧
      (∀ w : PNP.SATCertificate.Word, 2 ≤ w.length →
        evalDecDNNF phi40DecDNNF (fun i : Fin 2 => w.getD i.1 false) = phi40Word w) ∧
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
  have h40 := concrete_phi40_decdnnf_witness
  refine ⟨razgon25_imbalanced_decdnnf_suite, razgon17_partial_matching_width_suite,
    ⟨h40.1, h40.2.1, h40.2.2.1, fun w hw => ?_, phi40Word_bmDecidableInP⟩,
    ⟨PNP.HeytingFPBinaryBridge.bmDecider_to_wordExpr_polyTimeFn phi40Word_bmDecidableInP,
      hhey.1, hhey.2.1⟩,
    ⟨PNP.SATCertificate.inP_satWord_iff_satExists,
      fun hL => PNP.SATCertificate.inNP_polyPrimrecReduces_satWord hL,
      PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly⟩,
    ⟨hunc.1, fun c k => (hunc.2.2.1 c k).2⟩,
    hbar.1.1, hbar.2.2.2.2.2, hpich.1.2.2.2.2.2⟩
  rcases w with _ | ⟨b0, _ | ⟨b1, rest⟩⟩
  · simp at hw
  · simp at hw
  · cases b0 <;> cases b1 <;> rfl

/-! ## Section 4: Grand Capstone (`[FFL.Entailment.Consistent Peano]` Isolated) -/

/-- **Grand Capstone (`razgon25_imbalanced_decdnnf_grand_atlas`):**
Single capstone isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`,
uniting the complete `Razgon '25` `∧_{d,α}-FBDD` `n^{Ω((1 - α) √k)}` suite, the FPT unrestricted
`DecDNNF` upper bound, the `Razgon '17` `1-NBP` `n^{Ω(k)}` hierarchy comparison, concrete
kernel-checked witnesses, `HeytingFPBinaryBridge` polynomial search lattice, `V⁰/VTC⁰/VNC¹`
unprovability barriers, and all four complexity barriers (`Relativization`, `Natural Proofs`,
`Algebrization`, `Pich VTC⁰/VNC¹`) with their white-box/non-extensional escape routes. -/
theorem razgon25_imbalanced_decdnnf_grand_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    Razgon25ImbalancedDNNFSuite ∧
    Razgon17PartialMatchingWidthSuite ∧
    (PNP.HeytingFPBinaryBridge.BMDecidableInP phi40Word ∧
      ∀ (S : PNP.HeytingFPBinaryBridge.BMVerifiableSearchProblem) (d : Nat),
        PNP.HeytingFPBinaryBridge.InBMFPPolyIO S.toSearchProblem ∨
        PNP.HeytingFPBinaryBridge.InBMFPPolyAE
          (PNP.HeytingFPBinaryBridge.bmSearchNegDeg d S.toSearchProblem)) ∧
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
  refine ⟨razgon25_imbalanced_decdnnf_suite, razgon17_partial_matching_width_suite,
    ⟨phi40Word_bmDecidableInP, hhey.2.2.2.2.2.1⟩,
    ⟨h3p.2.1, h3p.2.2.2.1⟩,
    fun p x m T => (h4.2.2.1.1 p x m T).2,
    h3.2.2.2.2.1,
    h4.2.1.1,
    hpich.2.1⟩

end PNP.Razgon25ImbalancedDNNFAtlas
