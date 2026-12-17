/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Hughes06CompletenessAndVerifierTheorem

/-!
# Hughes (2006) Combinatorial Proofs Without Syntax — Master Atlas

This atlas packages the `0`-Mathlib Lean 4 formalization of Dominic J. D. Hughes,
*"Proofs Without Syntax"*, *Annals of Mathematics* 164(3):1065–1076 (2006):

1. **Inline Graph-Theoretic Foundations (`PNP.Hughes06CographAndKotzigCore`):**
   - Constructive Seinsche (`1974`) / Corneil–Lerchs–Stewart-Burlingham (`1981`) split and
     `P₄`-free ↔ `Cotree` equivalence (`seinsche_split`, `isCograph_iff_cotree`).
   - Constructive Kotzig (`1959`) bridge theorem via simple (vertex-disjoint) alternating
     reachability `enumR` (`kotzig_unique_pm_has_bridge`, `mx_mem_enumR_and_x_not_mem`).
2. **Skew Fibrations & Soundness (`PNP.Hughes06SkewFibAndSoundnessCore`):**
   - Nice colourings, fusion preservation (`Lemma 7`), nontrivial fusion split (`Lemma 8`),
     skew-fibration restriction lemmas (`Lemmas 2–6`, including arbitrary possibly-empty
     domain restriction in `Lemma 4` and image shallowness preservation before image truth),
     join-union clause reduction (`Lemma 9`), and soundness (`Theorem 3`: `combProof_sound`).
3. **Completeness, Bridges & Verifier (`PNP.Hughes06CompletenessAndVerifierTheorem`):**
   - Formula-to-cograph translation and validity equivalence (`Lemma 1`), De Morgan duality,
     combinatorial completeness (`Theorem 4`), proposition & formula characterizations
     (`Theorem 2` & `Theorem 1`), two-way bridges with Hilbert Frege (`TreeFregeProof`,
     `DAGFregeProof`) and deep-inference (`KSProof`, `KSPlusProof`, `CutFreeSKSProof`,
     `SKSProof`), the computable Cook–Reckhow polynomial-time verifier (`verifyCombProof`),
     a kernel-checked Peirce's Law witness, and explicit negative controls (`P₄`, `C₄`,
     `p₀ ∧ ¬p₀`, `K₂ ∨ K₂` cross-matching, and `{.tt, .ff}` constant polarity).
-/

namespace PNP.Hughes06

open PNP.FregeTreeAndDepth (BForm TreeFregeProof DAGFregeProof)
open PNP.DeepInference (KSForm KSProof KSPlusProof CutFreeSKSProof SKSProof)

/-! ## Section 1: Standalone Graph-Theoretic Foundations (Seinsche & Kotzig) -/

/-- **Standalone Inline Seinsche Certificate:**
Every finite graph on `≥ 2` vertices without induced `P₄` splits as a union or join
(`seinsche_split`), and `FinGraph` cographs coincide with binary `Cotree` expressions
(`isCograph_iff_cotree`). -/
theorem seinsche_inline_atlas :
    (∀ (V : Type) [DecidableEq V] (n : Nat) (G : CGraph V),
      G.verts.length ≤ n → IsP4Free G → 2 ≤ G.verts.length →
      ∃ W : V → Bool,
        (∃ u ∈ G.verts, W u = true) ∧ (∃ v ∈ G.verts, W v = false) ∧
        ((∀ u ∈ G.verts, ∀ v ∈ G.verts, W u ≠ W v → G.adj u v = false) ∨
         (∀ u ∈ G.verts, ∀ v ∈ G.verts, W u ≠ W v → G.adj u v = true))) ∧
    (∀ (n : Nat) (G : FinGraph n),
      IsCograph G.toCGraph ↔ ∃ t : Cotree, Nonempty (FinGraphIso t.toFinGraph G)) :=
  ⟨fun _ _ => seinsche_split, fun _ => isCograph_iff_cotree⟩

/-- **Standalone Inline Kotzig Bridge Certificate:**
Using simple (vertex-disjoint) alternating reachability `enumR G m x` (avoiding odd-blossom
leaks), `m x ∈ enumR G m x` and `x ∉ enumR G m x` for any perfect matching `m`, and every
non-empty finite graph with a unique perfect matching contains a bridge in `m`. -/
theorem kotzig_inline_atlas :
    (∀ (n : Nat) (G : FinGraph n) (m : Fin n → Fin n),
      IsPerfectMatching G m → ∀ x : Fin n, m x ∈ enumR G m x ∧ x ∉ enumR G m x) ∧
    (∀ (n : Nat) (G : FinGraph n) (m : Fin n → Fin n),
      IsUniquePM G m → 0 < n → ∃ x : Fin n, IsBridge G x (m x)) :=
  ⟨fun _ => mx_mem_enumR_and_x_not_mem, fun _ => kotzig_unique_pm_has_bridge⟩

/-! ## Section 2: Hughes (2006) Core Lemmas (1–9), Soundness, and Completeness -/

/-- **Lemma 1 and Formula-Cograph Duality:**
`graphOfKSForm φ` is always a combinatorial proposition whose De Morgan dual equals graph
complement and atom duality, and validity of both `KSForm` and classical `BForm` coincides
with `IsTrueGraph`. -/
theorem lemma1_and_duality_atlas (φ : KSForm) (ψ : BForm) :
    IsCombProp (graphOfKSForm φ) ∧
    ((graphOfKSForm φ.dual).verts = (graphOfKSForm φ).verts ∧
      (∀ u ∈ (graphOfKSForm φ).verts,
        (graphOfKSForm φ.dual).label u = ((graphOfKSForm φ).dual).label u) ∧
      (∀ u ∈ (graphOfKSForm φ).verts, ∀ v ∈ (graphOfKSForm φ).verts,
        (graphOfKSForm φ.dual).graph.adj u v = ((graphOfKSForm φ).dual).graph.adj u v)) ∧
    ((∀ α : Nat → Bool, φ.eval α = true) ↔ IsTrueGraph (graphOfKSForm φ)) ∧
    (ψ.IsTautology ↔ IsTrueGraph (graphOfBForm ψ)) :=
  ⟨graphOfKSForm_isCombProp φ, graphOfKSForm_dual_eq_compl φ,
    ksForm_valid_iff_graph_true φ, bForm_valid_iff_graph_true ψ⟩

/-- **Skew-Fibration Split and Non-Empty Join Sides (`Lemma 2` & `[E2]`):**
Skew fibrations restrict cleanly across union/join splits (`skewFib_induce_union`,
`skewFib_induce_join`) and map vertices into both sides of any complete join
(`skewFib_join_nonempty_sides`). -/
theorem lemmas2_split_atlas {V W : Type} (C : CGraph V) (G : CGraph W) (h : V → W)
    (hsf : IsSkewFibration C G h) :
    (∀ p : W → Bool, ColoredCGraph.IsPortion G p →
      IsSkewFibration (C.induce (fun v => p (h v))) (G.induce p) h) ∧
    (∀ p : W → Bool, (∀ u ∈ G.verts, ∀ v ∈ G.verts, p u ≠ p v → G.adj u v = true) →
      IsSkewFibration (C.induce (fun v => p (h v))) (G.induce p) h ∧
      (C.verts ≠ [] → (∃ x ∈ G.verts, p x = true) → (∃ y ∈ G.verts, p y = false) →
        (∃ u ∈ C.verts, p (h u) = true) ∧ (∃ v ∈ C.verts, p (h v) = false))) :=
  ⟨fun p hp => skewFib_induce_union C G h hsf p hp,
   fun p hp => ⟨skewFib_induce_join C G h hsf p hp,
     fun hne hpT hpF => skewFib_join_nonempty_sides C G h hne hsf p hp hpT hpF⟩⟩

/-- **Join–Union Skew-Fibration Restriction and Truth Reduction (`Lemmas 3 & 9`):**
Pairs `skewFib_restrict_join_union` (`Lemma 3`) and `join_union_true_iff` (`Lemma 9`) for
`(P ∧ Q) ∨ R` decompositions (allowing empty `R`). -/
theorem lemmas3_and_9_join_union_atlas {V W : Type} (C : CGraph V) (G : LabelledCGraph W)
    (h : V → W) (WC : V → Bool) (P Q R : W → Bool) :
    (IsSkewFibration C G.graph h →
      (∀ u ∈ C.verts, WC u = true → P (h u) = true ∨ R (h u) = true) →
      (∀ v ∈ C.verts, WC v = false → Q (h v) = true ∨ R (h v) = true) →
      (∀ u ∈ C.verts, ∀ v ∈ C.verts, WC u = true → WC v = false →
        C.adj u v = true → P (h u) = true ∧ Q (h v) = true) →
      (∀ a ∈ G.verts, ∀ b ∈ G.verts, P a = true → Q b = true → G.graph.adj a b = true) →
      (∀ a ∈ G.verts, ∀ b ∈ G.verts, (P a = true ∨ Q a = true) → R b = true →
        G.graph.adj a b = false) →
      IsSkewFibration (C.induce WC) (G.graph.induce (fun w => P w || R w)) h ∧
      IsSkewFibration (C.induce (fun v => !WC v)) (G.graph.induce (fun w => Q w || R w)) h) ∧
    ((∀ w ∈ G.verts, (P w = true ∧ Q w = false ∧ R w = false) ∨
        (P w = false ∧ Q w = true ∧ R w = false) ∨
        (P w = false ∧ Q w = false ∧ R w = true)) →
      (∃ u ∈ G.verts, P u = true) → (∃ v ∈ G.verts, Q v = true) →
      (∀ u ∈ G.verts, ∀ v ∈ G.verts, P u = true → Q v = true → G.graph.adj u v = true) →
      (∀ u ∈ G.verts, ∀ v ∈ G.verts, (P u = true ∨ Q u = true) → R v = true →
        G.graph.adj u v = false) →
      (IsTrueGraph G ↔
        IsTrueGraph (G.induce (fun w => P w || R w)) ∧
        IsTrueGraph (G.induce (fun w => Q w || R w)))) :=
  ⟨fun hsf hPR hQR hCr hPQ hR => skewFib_restrict_join_union C G.graph h hsf WC P Q R hPR hQR hCr hPQ hR,
   fun hpart hPne hQne hPQ hR0 => join_union_true_iff G P Q R hpart hPne hQne hPQ hR0⟩

/-- **Image Restriction and Clause-Lifting Lemmas (`Lemmas 4, 5, 6`):**
Intersecting clauses with `im(h)` yields clauses of `G[im(h)]` even for possibly-empty `C`
(`Lemma 4`), truth of `G[im(h)]` implies truth of `G` (`Lemma 5`), and every combinatorial
proof lifts clauses (`Lemma 6`) and remains shallow after restricting `G` to `im(h)`
(applying `Lemma 6` before `Lemma 5` in `combProof_sound`). -/
theorem lemmas4_to_6_image_atlas {V W : Type} [DecidableEq V] [DecidableEq W]
    (C : ColoredCGraph V) (G : LabelledCGraph W) (h : V → W)
    (hp4G : IsP4Free G.graph) :
    (IsSkewFibration C.graph G.graph h → ∀ d : W → Bool, IsClause G.graph d →
      IsClause (G.graph.induce (imPred C.graph h)) (fun w => d w && imPred C.graph h w)) ∧
    (IsSkewFibration C.graph G.graph h → IsTrueGraph (G.induce (imPred C.graph h)) →
      IsTrueGraph G) ∧
    (IsCombProof C G h →
      IsShallow C G h ∧ IsShallow C (G.induce (imPred C.graph h)) h) :=
  ⟨fun hsf d hd => skewFib_clause_image_restrict G.graph.verts.length C.graph G.graph h
      (Nat.le_refl _) hp4G hsf d hd,
   fun hsf ht => skewFib_image_true_imp_true C.graph G h hp4G hsf ht,
   fun hp => ⟨exists_shallow_combProof C G h hp4G hp, image_preserves_shallow C G h hp4G hp⟩⟩

/-- **Nice Colourings, Fusion Preservation, and Decomposition (`Lemmas 7 & 8`):**
Fusions preserve nice colourings (`Lemma 7`), every nice coloured cograph with `≥ 2` classes
admits a strict class-reducing fusion split (`Lemma 8`), and nice coloured cographs coincide
inductively with Kotzig fusion decompositions (`HasKotzigFusionDecomp`). -/
theorem lemmas7_and_8_nice_atlas {V V₁ V₂ : Type} [DecidableEq V] [DecidableEq V₁] [DecidableEq V₂]
    (C : ColoredCGraph V) (C₁ : ColoredCGraph V₁) (C₂ : ColoredCGraph V₂)
    (p₁ : V₁ → Bool) (p₂ : V₂ → Bool) :
    (C₁.IsNice → C₂.IsNice → ColoredCGraph.IsPortion C₁.graph p₁ →
      ColoredCGraph.IsPortion C₂.graph p₂ → (C₁.fusion C₂ p₁ p₂).IsNice) ∧
    (C.IsNice → 2 ≤ C.numClasses →
      ∃ (W q₁ q₂ : V → Bool), C.IsColorUnion W ∧
        1 ≤ (C.induce W).numClasses ∧ (C.induce W).numClasses < C.numClasses ∧
        1 ≤ (C.induce (fun v => !W v)).numClasses ∧
          (C.induce (fun v => !W v)).numClasses < C.numClasses ∧
        (C.induce W).IsNice ∧ (C.induce (fun v => !W v)).IsNice ∧
        ColoredCGraph.IsPortion (C.induce W).graph q₁ ∧
        ColoredCGraph.IsPortion (C.induce (fun v => !W v)).graph q₂ ∧
        ∀ u ∈ C.graph.verts, ∀ v ∈ C.graph.verts, W u = true → W v = false →
          C.graph.adj u v = (q₁ u && q₂ v)) ∧
    (C.IsNice ↔ HasKotzigFusionDecomp C) :=
  ⟨fun hn1 hn2 hp1 hp2 => ColoredCGraph.fusion_preserves_nice C₁ C₂ p₁ p₂ hn1 hn2 hp1 hp2,
   fun hn hcls =>
     let ⟨W, q₁, q₂, hUW, _, _, hn1, hn2, hc1a, hc1b, hc2a, hc2b, hq1, hq2, hcr⟩ :=
       ColoredCGraph.nice_exists_nontrivial_fusion C hn hcls
     ⟨W, q₁, q₂, hUW, hc1a, hc1b, hc2a, hc2b, hn1, hn2, hq1, hq2, hcr⟩,
   isNice_iff_hasKotzigFusionDecomp C⟩

/-- **Hughes (2006) Theorems 3 & 4 (Soundness & Completeness for Combinatorial Propositions):**
Combines soundness (`Theorem 3`), completeness (`Theorem 4`), and the biconditional
(`Theorem 2`) for arbitrary combinatorial propositions `G`. -/
theorem theorems2_3_4_sound_complete {W : Type} [DecidableEq W] (G : LabelledCGraph W)
    (hc : IsCombProp G) :
    (∀ (V : Type) [DecidableEq V] (C : ColoredCGraph V) (h : V → W),
      IsCombProof C G h → IsTrueGraph G) ∧
    (IsTrueGraph G →
      ∃ (k : Nat) (C : ColoredCGraph (Fin k)) (h : Fin k → W), IsCombProof C G h) ∧
    (IsTrueGraph G ↔
      ∃ (k : Nat) (C : ColoredCGraph (Fin k)) (h : Fin k → W), IsCombProof C G h) :=
  ⟨fun _ _ C h hp => combProof_sound C G h hc hp,
   fun ht => combProof_complete G hc ht,
   combProp_true_iff_combProof G hc⟩

/-- **Hughes (2006) Theorem 1 for Both `KSForm` and `BForm`:**
A proposition `φ` (`KSForm` or classical `BForm`) is valid iff its associated labelled
cograph admits a finite combinatorial proof. -/
theorem theorem1_formula_atlas (φ : KSForm) (ψ : BForm) :
    ((∀ α : Nat → Bool, φ.eval α = true) ↔
      ∃ (k : Nat) (C : ColoredCGraph (Fin k)) (h : Fin k → TreePos),
        IsCombProof C (graphOfKSForm φ) h) ∧
    (ψ.IsTautology ↔
      ∃ (k : Nat) (C : ColoredCGraph (Fin k)) (h : Fin k → TreePos),
        IsCombProof C (graphOfBForm ψ) h) :=
  ⟨ksForm_taut_iff_combProof φ, bForm_taut_iff_combProof ψ⟩

/-! ## Section 3: Computable Cook–Reckhow Verifier & Two-Way System Bridges -/

/-- **Computable Cook–Reckhow Verifier Theorem:**
Decidable Boolean checks for `P₄`-freeness, nice colouring (`checkNicePoly`), skew
fibration, axiomatic literals, and combinatorial proof verification `verifyCombProof`
agree unconditionally with their mathematical specifications. -/
theorem cook_reckhow_verifier_atlas {V W : Type} [DecidableEq V] [DecidableEq W]
    (C : ColoredCGraph V) (P : LabelledCGraph W) (h : V → W) :
    (isP4FreeBool P.graph = true ↔ IsP4Free P.graph) ∧
    (checkNicePoly C = true ↔ C.IsNice) ∧
    (isSkewFibBool C.graph P.graph h = true ↔ IsSkewFibration C.graph P.graph h) ∧
    (isAxiomaticBool C P h = true ↔ IsAxiomatic C P h) ∧
    (verifyCombProof C P h = true ↔ IsCombProp P ∧ IsCombProof C P h) :=
  ⟨isP4FreeBool_iff P.graph, checkNicePoly_iff_isNice C, isSkewFibBool_iff C.graph P.graph h,
   isAxiomaticBool_iff C P h, verifyCombProof_iff C P h⟩

/-- **Bridges to Hilbert Frege and Deep-Inference (`KS`, `KS⁺`, `CutFreeSKS`, `SKS`):**
Every tree/DAG Frege proof translates to a combinatorial proof of `graphOfBForm φ`, and
combinatorial proofs of `graphOfKSForm ψ` are equivalent in provability to `KS`, `KS⁺`,
cut-free `SKS`, and full `SKS`. -/
theorem proof_system_bridges_atlas (φ : BForm) (ψ : KSForm) :
    (Nonempty (TreeFregeProof φ) →
      ∃ (k : Nat) (C : ColoredCGraph (Fin k)) (h : Fin k → TreePos),
        IsCombProof C (graphOfBForm φ) h) ∧
    (Nonempty (DAGFregeProof φ) →
      ∃ (k : Nat) (C : ColoredCGraph (Fin k)) (h : Fin k → TreePos),
        IsCombProof C (graphOfBForm φ) h) ∧
    (Nonempty (KSProof ψ) ↔
      ∃ (k : Nat) (C : ColoredCGraph (Fin k)) (h : Fin k → TreePos),
        IsCombProof C (graphOfKSForm ψ) h) ∧
    (Nonempty (KSPlusProof ψ) →
      ∃ (k : Nat) (C : ColoredCGraph (Fin k)) (h : Fin k → TreePos),
        IsCombProof C (graphOfKSForm ψ) h) ∧
    (Nonempty (CutFreeSKSProof ψ) →
      ∃ (k : Nat) (C : ColoredCGraph (Fin k)) (h : Fin k → TreePos),
        IsCombProof C (graphOfKSForm ψ) h) ∧
    (Nonempty (SKSProof ψ) ↔
      ∃ (k : Nat) (C : ColoredCGraph (Fin k)) (h : Fin k → TreePos),
        IsCombProof C (graphOfKSForm ψ) h) :=
  ⟨fun ⟨π⟩ => treeFrege_imp_combProof π,
   fun ⟨π⟩ => dagFrege_imp_combProof π,
   ⟨fun ⟨π⟩ => ksProof_imp_combProof π,
    fun ⟨_, C, h, hp⟩ => ⟨combProof_imp_ksProof ψ C h hp⟩⟩,
   fun ⟨π⟩ => ksPlusProof_imp_combProof π,
   fun ⟨π⟩ => cutFreeSKSProof_imp_combProof π,
   ⟨fun ⟨π⟩ => sksProof_imp_combProof π,
    fun ⟨_, C, h, hp⟩ => ⟨combProof_imp_sksProof ψ C h hp⟩⟩⟩

/-! ## Section 4: Positive Witness, Negative Controls, & Master §4.5 Package -/

/-- **Positive Witness (Peirce's Law `((p ⇒ q) ⇒ p) ⇒ p`):**
Kernel-checked verifier acceptance (`rfl`), explicit combinatorial proof object, and
derived classical tautology witness. -/
theorem peirce_positive_witness_atlas :
    verifyCombProof peirceC (graphOfBForm (peirceBForm 0 1)) peirceH = true ∧
    IsCombProof peirceC (graphOfBForm (peirceBForm 0 1)) peirceH ∧
    (peirceBForm 0 1).IsTautology :=
  ⟨peirce_verified, peirce_isCombProof, peirce_isTautology⟩

/-- **Adversarial Negative Controls and Boundary Guards:**
Bundles kernel-verified rejections of `P₄` (`nc_m1`), non-unique-PM `C₄` failing Kotzig's
bridge condition (`nc_m2`), unsatisfiable `p₀ ∧ ¬p₀` (`nc_m3`), non-nice `K₂ ∨ K₂`
(`nc_m4`), and mixed constant pair `{.tt, .ff}` failing `IsAxiomatic` (`e1_const_pair`). -/
theorem negative_controls_and_guards_atlas :
    (¬ IsP4Free p4CGraph ∧
      ∀ (V : Type) [DecidableEq V] (C : ColoredCGraph V) (h : V → Fin 4),
        verifyCombProof C ⟨p4CGraph, fun _ => .tt⟩ h = false) ∧
    (IsPerfectMatching c4FinGraph c4PM1 ∧ IsPerfectMatching c4FinGraph c4PM2 ∧
      ¬ IsUniquePM c4FinGraph c4PM1 ∧ ∀ x : Fin 4, ¬ IsBridge c4FinGraph x (c4PM1 x)) ∧
    (¬ IsTrueGraph (graphOfKSForm pAndNotPForm) ∧
      (¬ ∃ (k : Nat) (C : ColoredCGraph (Fin k)) (h : Fin k → TreePos),
        IsCombProof C (graphOfKSForm pAndNotPForm) h) ∧
      ∀ (k : Nat) (C : ColoredCGraph (Fin k)) (h : Fin k → TreePos),
        verifyCombProof C (graphOfKSForm pAndNotPForm) h = false) ∧
    (¬ k2UnionK2C.IsNice ∧
      ∀ (W : Type) [DecidableEq W] (P : LabelledCGraph W) (h : Fin 4 → W),
        verifyCombProof k2UnionK2C P h = false) ∧
    (¬ IsAxiomatic constPairC constPairG id ∧
      verifyCombProof constPairC constPairG id = false) :=
  ⟨⟨nc_m1_not_p4Free, fun _ => nc_m1_verify_false⟩,
   ⟨nc_m2_pm1, nc_m2_pm2, nc_m2_not_unique, nc_m2_no_bridge⟩,
   ⟨nc_m3_not_true, nc_m3_no_combProof, nc_m3_verify_false⟩,
   ⟨nc_m4_not_nice, fun _ => nc_m4_verify_false⟩,
   ⟨e1_const_pair_not_axiomatic, e1_const_pair_verify_false⟩⟩

/-- **Hughes (2006) Syntax-Free Combinatorial Proofs — Master §4.5 Theorem:**
Single top-level synthesis combining inline Seinsche & Kotzig theorems, soundness and
completeness (`Theorems 1–4`), computable Cook–Reckhow verification, two-way bridges with
Frege and deep inference, Peirce's Law witness, and all five negative controls. -/
theorem hughes06_combinatorial_proofs_master_atlas :
    ((∀ (n : Nat) (G : FinGraph n),
        IsCograph G.toCGraph ↔ ∃ t : Cotree, Nonempty (FinGraphIso t.toFinGraph G)) ∧
     (∀ (n : Nat) (G : FinGraph n) (m : Fin n → Fin n),
        IsUniquePM G m → 0 < n → ∃ x : Fin n, IsBridge G x (m x))) ∧
    (∀ (W : Type) [DecidableEq W] (G : LabelledCGraph W), IsCombProp G →
      (IsTrueGraph G ↔
        ∃ (k : Nat) (C : ColoredCGraph (Fin k)) (h : Fin k → W), IsCombProof C G h)) ∧
    ((∀ φ : KSForm, (∀ α : Nat → Bool, φ.eval α = true) ↔
        ∃ (k : Nat) (C : ColoredCGraph (Fin k)) (h : Fin k → TreePos),
          IsCombProof C (graphOfKSForm φ) h) ∧
     (∀ ψ : BForm, ψ.IsTautology ↔
        ∃ (k : Nat) (C : ColoredCGraph (Fin k)) (h : Fin k → TreePos),
          IsCombProof C (graphOfBForm ψ) h)) ∧
    (∀ (V W : Type) [DecidableEq V] [DecidableEq W]
        (C : ColoredCGraph V) (P : LabelledCGraph W) (h : V → W),
      verifyCombProof C P h = true ↔ IsCombProp P ∧ IsCombProof C P h) ∧
    (∀ φ : BForm, ∀ ψ : KSForm,
      (Nonempty (TreeFregeProof φ) →
        ∃ (k : Nat) (C : ColoredCGraph (Fin k)) (h : Fin k → TreePos),
          IsCombProof C (graphOfBForm φ) h) ∧
      (Nonempty (DAGFregeProof φ) →
        ∃ (k : Nat) (C : ColoredCGraph (Fin k)) (h : Fin k → TreePos),
          IsCombProof C (graphOfBForm φ) h) ∧
      (Nonempty (KSProof ψ) ↔
        ∃ (k : Nat) (C : ColoredCGraph (Fin k)) (h : Fin k → TreePos),
          IsCombProof C (graphOfKSForm ψ) h) ∧
      (Nonempty (SKSProof ψ) ↔
        ∃ (k : Nat) (C : ColoredCGraph (Fin k)) (h : Fin k → TreePos),
          IsCombProof C (graphOfKSForm ψ) h)) ∧
    ((verifyCombProof peirceC (graphOfBForm (peirceBForm 0 1)) peirceH = true ∧
        (peirceBForm 0 1).IsTautology) ∧
     (¬ IsP4Free p4CGraph ∧ (∀ x : Fin 4, ¬ IsBridge c4FinGraph x (c4PM1 x)) ∧
        ¬ IsTrueGraph (graphOfKSForm pAndNotPForm) ∧ ¬ k2UnionK2C.IsNice ∧
        ¬ IsAxiomatic constPairC constPairG id)) :=
  ⟨⟨fun _ => isCograph_iff_cotree, fun _ => kotzig_unique_pm_has_bridge⟩,
   fun _ => combProp_true_iff_combProof,
   ⟨ksForm_taut_iff_combProof, bForm_taut_iff_combProof⟩,
   fun _ _ => verifyCombProof_iff,
   fun φ ψ =>
     let h := proof_system_bridges_atlas φ ψ
     ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2⟩,
   ⟨⟨peirce_verified, peirce_isTautology⟩,
    ⟨nc_m1_not_p4Free, nc_m2_no_bridge, nc_m3_not_true, nc_m4_not_nice,
     e1_const_pair_not_axiomatic⟩⟩⟩

end PNP.Hughes06
