/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
-/
import PNP.PudlakSgallNSInterpolationTheorem

/-!
# Pudlák–Sgall (1997) `PC_F` Feasible Interpolation, Rank Criterion, & Algebraic Lower Bounds

Mechanizes the Polynomial Calculus (`PC_F`) feasible interpolation theorems, rank-based algebraic
lower-bound method, conditional non-monotone `DisjNP` transfers, and `mSP_{𝔽₂} ⊈ mP` complexity
contrast of:

- **Pavel Pudlák & Jiří Sgall (1997)**, *"Algebraic models of computation and interpolation for
  algebraic proof systems"*, in *Proof Complexity and Feasible Arithmetics*, DIMACS Series in
  Discrete Mathematics and Theoretical Computer Science **39**:279–295,
  `doi:10.1090/dimacs/039/15`.

## Main Results

1. **General & Monotone `PC_F` Subspace-Closure Feasible Interpolation (Section 1):**
   - For any split polynomial system `S : SplitPolySystem F nP nQ nR` and any DAG-like
     `π : PCProof F S.toAxioms` over any `[Field F]`, let `U := pcAmbientSubspace S π` be the
     finite-dimensional subspace of `MvPolynomial (Fin nR) F` spanned by all `R`-monomials
     appearing across the derived lines of `π` (`finrank U ≤ (pcRMonos S π).card ≤ π.size`, with
     every basis monomial of degree `≤ π.deg`).
   - Iterative linear-algebraic subspace closure (`pcClosureIter`, closing under multiplication by
     `X k` intersected with `U`) stabilizes within at most `D = (pcRMonos S π).card ≤ π.size`
     rounds (`pcClosureIter_stabilizes`) and separates `SatA S` from `SatB S`
     (`pc_subspace_closure_interpolation`).
   - Under `IsMonotoneNegB S`, the resulting subspace-tracker interpolant `pcTrackerAccepts S π`
     is **monotone** in `p` (`pcTrackerAccepts_monotone`).
   - **Tree-Like `PC_F` → `SpanProgram` & `MonotoneSpanProgram` (`TreePCProof`):**
     every tree-like `PC_F` refutation `τ : TreePCProof F S.toAxioms` compiles directly into an
     `AlgNSRefutation F S.toAxioms` with multiplier monomial sum `≤ τ.leafSize` and degree
     `≤ τ.mulDepth + max 2 (maxAxDeg S.toAxioms)`, yielding exact `SpanProgram F nP` interpolation
     (`treePC_feasible_interpolation_spanProgram`) and linear-in-leaf-size `MonotoneSpanProgram`
     interpolation (`treePC_monotone_feasible_interpolation_mSP`).

2. **Gál–Razborov Rank Criterion & Unconditional All-Field `mSP_F` / `NS_F` / `TreePC_F` Lower
   Bounds (Section 2):**
   - `msp_rank_criterion`: for every `P : MonotoneSpanProgram F n` accepting `U : Fin a → Assignment n`
     and rejecting `V : Fin b → Assignment n`, and every matrix `A : Matrix (Fin a) (Fin b) F`,
     `A.rank ≤ P.size * Finset.univ.sup (fun i => (rectRestrictMat A U V i).rank)`.
   - `spanProgram_rank_criterion`: general non-monotone rank criterion over all `2 * n` literals.
   - `ns_monotone_rank_criterion_lb` & `treePC_monotone_rank_criterion_lb`: direct transfer of the
     rank criterion to `AlgNSRefutation` and `TreePCProof` sizes over every field `F`.
   - Explicit `k`-Clique vs. `(k - 1)`-Coloring split system `cliqueColorSplitSys F m k` satisfying
     BOTH `IsMonotoneNegB` and `IsMonotonePosA`, with unconditional all-field lower bound
     `(m - (k - 2)) * (m - (k - 2) - 1) / 2 ≤ P.size` (`cliqueColor_msp_quadratic_lb`) and
     `(m - (k - 2)) * (m - (k - 2) - 1) / 2 ≤ π.size` (`cliqueColor_ns_quadratic_lb`,
     `cliqueColor_treePC_quadratic_lb`).

3. **Conditional Non-Monotone `DisjNP` Lower Bounds & `mSP_{𝔽₂} ⊈ mP` Contrast (Section 3):**
   - `disjNP_sp_hard_implies_ns_superpoly` and `disjNP_ppoly_hard_implies_ns_f2_superpoly`:
     conditional non-monotone `NS_F` and `TreePC_F` hardness from `SP_F` (and over `𝔽₂`, `P/poly`)
     separation hardness of disjoint `NP` pairs.
   - `msp_f2_not_subset_mP_and_modP_contrast`: unites linear-size `MOD_p` / `Parity` span programs
     (`size = 2 * k`) with the unconditional exponential `mSP_{𝔽₂}` vs. `MonotoneCircuit`
     separation (`mSP_{𝔽₂} ⊈ mP`, `mSP_{𝔽₂} ⊆ P/poly`, `mP ⊊ P/poly`).

## Scope & Transparency Notes

- General DAG `PC_F` interpolation (`pc_subspace_closure_interpolation`) constructs a
  `≤ π.size`-dimensional linear-algebraic subspace-closure interpolant over any field `F` (with
  basis monomials of degree `≤ π.deg`), matching Pudlák–Sgall (1997) Theorem 5's linear-algebraic
  interpolation algorithm; for static `NS_F` and `TreePC_F`, the interpolant is an explicit
  `SpanProgram F` / `MonotoneSpanProgram F`.
- The explicit rank-criterion lower bound on `cliqueColorSplitSys F m k` proves an unconditional
  `Ω(m²)` bound in vertex count `m` (linear in the `m²` edge variables) over every field `F`;
  exponential `2 ^ Ω(n)` algebraic proof-size lower bounds for `PC_F` / `PCR_F` are bridged in
  `PNP.AlgebraicProofInterpolationAtlas` from `PNP.PolynomialCalculusSizeDegreeAtlas`.
-/

namespace PNP.PudlakSgallPCInterpolationAndBounds

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.MonotoneKWAndRazborovBarrier
open PNP.MonotoneNCHierarchyCore
open PNP.MonotoneCircuitFromResolutionLB (liftedInputLen)
open PNP.GKRSMonotoneCircuitFromTFNP
open PNP.GKRSTFNPBlackBoxAndMonotoneSeps
open PNP.TardosNonMonotonePolyCircuitAndGap
open PNP.AlgebraicProofCore
open PNP.PudlakSgallSpanProgramCore
open PNP.PudlakSgallNSInterpolationTheorem

/-! ## Section 1: Polynomial Calculus (`PC_F`) Feasible Interpolation -/

section PCSubspaceInterpolation

/-- On any `UsesOnlyPR` polynomial, `evalPartialPQ p q e` is independent of `q`. -/
theorem evalPartialPQ_usesOnlyPR_indep_q {R : Type} [CommRing R] {nP nQ nR : Nat}
    (p : Assignment nP) (q₁ q₂ : Assignment nQ)
    {e : MvPolynomial (Fin (nP + nQ + nR)) R} (h : UsesOnlyPR e) :
    evalPartialPQ p q₁ e = evalPartialPQ p q₂ e := by
  rw [MvPolynomial.as_sum e, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  dsimp only [evalPartialPQ]
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
  congr 1
  rw [Finsupp.prod, Finsupp.prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  by_cases hvP : v.val < nP
  · simp [hvP]
  · by_cases hvQ : v.val < nP + nQ
    · have hv : v = varQ nP nQ nR ⟨v.val - nP, by omega⟩ := Fin.ext (by dsimp [varQ]; omega)
      rw [hv, h m hm]
      simp
    · simp [hvP, hvQ]

/-- Finite set of all `R`-monomials appearing in any line of a `PC` derivation `lines`, plus `0`. -/
noncomputable def pcLinesRMonos {R : Type} [CommRing R] {nP nQ nR : Nat}
    (lines : List (MvPolynomial (Fin (nP + nQ + nR)) R)) : Finset (Fin nR →₀ Nat) :=
  insert (0 : Fin nR →₀ Nat) (lines.foldr (fun P acc => P.support.image projR ∪ acc) ∅)

/-- The set of `R`-monomials appearing in a `PCProof F S.toAxioms`. -/
noncomputable def pcRMonos {R : Type} [CommRing R] {nP nQ nR : Nat}
    (S : SplitPolySystem R nP nQ nR) (π : PCProof R S.toAxioms) : Finset (Fin nR →₀ Nat) :=
  pcLinesRMonos (pcLines S.toAxioms π.steps)

/-- Helper bound: `foldr (P.support.image projR ∪ ·) ∅` has cardinality at most `(lines.map polySize).sum`. -/
private theorem card_foldr_rMonos_le {R : Type} [CommRing R] {nP nQ nR : Nat}
    (lines : List (MvPolynomial (Fin (nP + nQ + nR)) R)) :
    (lines.foldr (fun (P : MvPolynomial (Fin (nP + nQ + nR)) R) acc =>
        P.support.image projR ∪ acc) ∅).card ≤
      (lines.map polySize).sum := by
  induction lines with
  | nil => simp
  | cons P Ps ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      have h1 := Finset.card_union_le (P.support.image projR)
        (Ps.foldr (fun (P : MvPolynomial (Fin (nP + nQ + nR)) R) acc =>
          P.support.image projR ∪ acc) ∅)
      have h2 : (P.support.image projR).card ≤ polySize P := Finset.card_image_le
      omega

/-- Cardinality of `pcRMonos S π` is at most `π.size`. -/
theorem card_pcRMonos_le {R : Type} [CommRing R] {nP nQ nR : Nat}
    (S : SplitPolySystem R nP nQ nR) (π : PCProof R S.toAxioms) :
    (pcRMonos S π).card ≤ π.size := by
  dsimp only [pcRMonos, pcLinesRMonos, PCProof.size]
  have h1 := Finset.card_insert_le (0 : Fin nR →₀ Nat)
    ((pcLines S.toAxioms π.steps).foldr (fun P acc => P.support.image projR ∪ acc) ∅)
  have h2 := card_foldr_rMonos_le (pcLines S.toAxioms π.steps)
  omega

/-- Every `P ∈ lines` has `P.support.image projR ⊆ pcLinesRMonos lines`. -/
theorem mem_pcLinesRMonos_of_mem {R : Type} [CommRing R] {nP nQ nR : Nat}
    {lines : List (MvPolynomial (Fin (nP + nQ + nR)) R)}
    {P : MvPolynomial (Fin (nP + nQ + nR)) R} (hP : P ∈ lines) :
    P.support.image projR ⊆ pcLinesRMonos lines := by
  intro β hβ
  dsimp only [pcLinesRMonos]
  apply Finset.mem_insert_of_mem
  induction lines with
  | nil => cases hP
  | cons Q Qs ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hP with rfl | htail
      · exact Finset.mem_union_left _ hβ
      · exact Finset.mem_union_right _ (ih htail)

/-- Every `β ∈ pcRMonos S π` has total monomial degree at most `π.deg`. -/
theorem monoDeg_le_pcDeg_of_mem_pcRMonos {R : Type} [CommRing R] {nP nQ nR : Nat}
    (S : SplitPolySystem R nP nQ nR) (π : PCProof R S.toAxioms)
    {β : Fin nR →₀ Nat} (hβ : β ∈ pcRMonos S π) :
    monoDeg β ≤ π.deg := by
  dsimp only [pcRMonos, pcLinesRMonos] at hβ
  rcases Finset.mem_insert.mp hβ with rfl | hmem
  · simp [monoDeg]
  · have hex : ∀ (ls : List (MvPolynomial (Fin (nP + nQ + nR)) R)),
        β ∈ ls.foldr (fun P acc => P.support.image projR ∪ acc) ∅ →
        ∃ P ∈ ls, β ∈ P.support.image projR := by
      intro ls
      induction ls with
      | nil => intro h; cases h
      | cons Q Qs ih =>
          intro h
          simp only [List.foldr_cons, Finset.mem_union] at h
          rcases h with hQ | hQs
          · exact ⟨Q, List.mem_cons_self, hQ⟩
          · obtain ⟨P, hP, hβP⟩ := ih hQs
            exact ⟨P, List.mem_cons_of_mem Q hP, hβP⟩
    obtain ⟨P, hP_mem, hβP⟩ := hex _ hmem
    rcases Finset.mem_image.mp hβP with ⟨m, hm_supp, rfl⟩
    have hdeg_m : monoDeg (projR m) ≤ polyDeg P := by
      have h1 : monoDeg (projR m) ≤ m.sum (fun _ e => e) := by
        dsimp only [monoDeg]
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
          Fin.sum_univ_add, Fin.sum_univ_add]
        have hEq : (∑ k : Fin nR, (projR m) k) = ∑ k : Fin nR, m (Fin.natAdd (nP + nQ) k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [projR, Finsupp.equivFunOnFinite_symm_apply_apply]
          exact congrArg m (Fin.ext rfl)
        rw [hEq]
        omega
      exact le_trans h1 (Finset.le_sup (f := fun s => s.sum fun _ e => e) hm_supp)
    have hfold : ∀ (ls : List Nat) (init : Nat) (x : Nat),
        x ∈ ls → x ≤ ls.foldl max init := by
      intro ls
      induction ls with
      | nil => intro _ _ h; cases h
      | cons a as ih =>
          intro init x hx
          simp only [List.foldl_cons]
          rcases List.mem_cons.mp hx with rfl | htail
          · have hbase : ∀ (ys : List Nat) (acc : Nat), acc ≤ ys.foldl max acc := by
              intro ys
              induction ys with
              | nil => intro acc; exact le_refl acc
              | cons b bs ihb =>
                  intro acc
                  simp only [List.foldl_cons]
                  exact le_trans (le_max_left acc b) (ihb (max acc b))
            exact le_trans (le_max_right init x) (hbase as (max init x))
          · exact ih (max init a) x htail
    exact le_trans hdeg_m (hfold _ 0 (polyDeg P) (List.mem_map_of_mem hP_mem))

/-- The finite-dimensional ambient subspace `U_R ⊆ MvPolynomial (Fin nR) F` spanned by all
`R`-monomials in `pcRMonos S π`. -/
noncomputable def pcAmbientSubspace {F : Type} [Field F] {nP nQ nR : Nat}
    (S : SplitPolySystem F nP nQ nR) (π : PCProof F S.toAxioms) :
    Submodule F (MvPolynomial (Fin nR) F) :=
  Submodule.span F ((fun β => MvPolynomial.monomial β (1 : F)) '' (pcRMonos S π : Set (Fin nR →₀ Nat)))

/-- `pcAmbientSubspace S π` is finite-dimensional with `finrank ≤ (pcRMonos S π).card ≤ π.size`. -/
theorem pcAmbientSubspace_finrank_le {F : Type} [Field F] {nP nQ nR : Nat}
    (S : SplitPolySystem F nP nQ nR) (π : PCProof F S.toAxioms) :
    Module.Finite F (pcAmbientSubspace S π) ∧
    Module.finrank F (pcAmbientSubspace S π) ≤ (pcRMonos S π).card ∧
    Module.finrank F (pcAmbientSubspace S π) ≤ π.size := by
  classical
  let s : Finset (MvPolynomial (Fin nR) F) :=
    (pcRMonos S π).image fun β => MvPolynomial.monomial β (1 : F)
  have hs_coe : (s : Set (MvPolynomial (Fin nR) F)) =
      (fun β => MvPolynomial.monomial β (1 : F)) '' (pcRMonos S π : Set (Fin nR →₀ Nat)) := by
    simp [s]
  have hfin : Module.Finite F (pcAmbientSubspace S π) := by
    rw [pcAmbientSubspace, ← hs_coe]
    exact FiniteDimensional.span_of_finite F (Finset.finite_toSet s)
  have hrank : Module.finrank F (pcAmbientSubspace S π) ≤ s.card := by
    have h1 := finrank_span_le_card (R := F) (s : Set (MvPolynomial (Fin nR) F))
    rw [pcAmbientSubspace, ← hs_coe]
    simpa [Nat.card_coe_set_eq] using h1
  have hscard : s.card ≤ (pcRMonos S π).card := Finset.card_image_le
  exact ⟨hfin, le_trans hrank hscard, le_trans (le_trans hrank hscard) (card_pcRMonos_le S π)⟩

/-- Any polynomial `g : MvPolynomial (Fin nR) F` whose support is contained in `pcRMonos S π`
belongs to `pcAmbientSubspace S π`. -/
theorem mem_pcAmbientSubspace_of_support_subset {F : Type} [Field F] {nP nQ nR : Nat}
    (S : SplitPolySystem F nP nQ nR) (π : PCProof F S.toAxioms)
    {g : MvPolynomial (Fin nR) F} (hg : g.support ⊆ pcRMonos S π) :
    g ∈ pcAmbientSubspace S π := by
  rw [MvPolynomial.as_sum g]
  refine Submodule.sum_mem _ fun β hβ => ?_
  have hmon : MvPolynomial.monomial β (g.coeff β) =
      g.coeff β • MvPolynomial.monomial β (1 : F) := by
    ext μ
    simp [MvPolynomial.coeff_monomial]
  rw [hmon]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨β, Finset.mem_coe.mpr (hg hβ), rfl⟩

/-- For any line `P ∈ pcLines S.toAxioms π.steps`, `evalPartialPQ p q P ∈ pcAmbientSubspace S π`. -/
theorem evalPartialPQ_mem_pcAmbientSubspace {F : Type} [Field F] {nP nQ nR : Nat}
    (S : SplitPolySystem F nP nQ nR) (π : PCProof F S.toAxioms)
    (p : Assignment nP) (q : Assignment nQ)
    {P : MvPolynomial (Fin (nP + nQ + nR)) F} (hP : P ∈ pcLines S.toAxioms π.steps) :
    evalPartialPQ p q P ∈ pcAmbientSubspace S π := by
  apply mem_pcAmbientSubspace_of_support_subset
  intro β hβ
  have hsub := mem_pcLinesRMonos_of_mem hP
  apply hsub
  rw [MvPolynomial.as_sum P, map_sum] at hβ
  obtain ⟨m, hm, hβm⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hβ)
  rw [evalPartialPQ_monomial, MvPolynomial.C_mul_monomial, mul_one] at hβm
  have hEq : β = projR m := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hβm)
  rw [hEq]
  exact Finset.mem_image_of_mem projR hm

/-- Base subspace `W₀(p)` for the `PC_F` subspace tracker: generated by the `p`-evaluated `B`-axioms
(independent of `q`) and the `R`-Boolean axioms `X k ^ 2 - X k`. -/
noncomputable def pcBaseSubspace {F : Type} [Field F] {nP nQ nR : Nat}
    (S : SplitPolySystem F nP nQ nR) (p : Assignment nP) :
    Submodule F (MvPolynomial (Fin nR) F) :=
  Submodule.span F
    { g : MvPolynomial (Fin nR) F |
      (∃ e ∈ S.axiomsB, g = evalPartialPQ p (fun _ => false) e) ∨
      (∃ k : Fin nR, g = MvPolynomial.X k ^ 2 - MvPolynomial.X k) }

/-- One round of `PC_F` subspace closure inside ambient subspace `U`: adjoins all `X k * g`
(for `g ∈ W`) that remain inside `U`. -/
noncomputable def pcClosureStep {F : Type} [Field F] {nR : Nat}
    (U W : Submodule F (MvPolynomial (Fin nR) F)) :
    Submodule F (MvPolynomial (Fin nR) F) :=
  (W ⊔ Submodule.span F
    { h : MvPolynomial (Fin nR) F |
      ∃ (k : Fin nR) (g : MvPolynomial (Fin nR) F), g ∈ W ∧ h = MvPolynomial.X k * g }) ⊓ U

/-- `t`-round iterated `PC_F` subspace closure starting from `W₀ ⊓ U`. -/
noncomputable def pcClosureIter {F : Type} [Field F] {nR : Nat}
    (U W₀ : Submodule F (MvPolynomial (Fin nR) F)) :
    Nat → Submodule F (MvPolynomial (Fin nR) F)
  | 0 => W₀ ⊓ U
  | t + 1 => pcClosureStep U (pcClosureIter U W₀ t)

/-- `pcClosureIter U W₀ t ≤ U` for every `t`. -/
theorem pcClosureIter_le_ambient {F : Type} [Field F] {nR : Nat}
    (U W₀ : Submodule F (MvPolynomial (Fin nR) F)) (t : Nat) :
    pcClosureIter U W₀ t ≤ U := by
  cases t with
  | zero => exact inf_le_right
  | succ t => exact inf_le_right

/-- `pcClosureStep` is monotone in `W`. -/
theorem pcClosureStep_mono {F : Type} [Field F] {nR : Nat}
    (U : Submodule F (MvPolynomial (Fin nR) F))
    {W₁ W₂ : Submodule F (MvPolynomial (Fin nR) F)} (h : W₁ ≤ W₂) :
    pcClosureStep U W₁ ≤ pcClosureStep U W₂ := by
  refine inf_le_inf_right U (sup_le_sup h ?_)
  refine Submodule.span_mono ?_
  rintro x ⟨k, g, hg, rfl⟩
  exact ⟨k, g, h hg, rfl⟩

/-- `pcClosureIter` is increasing in round number `t`. -/
theorem pcClosureIter_step_le {F : Type} [Field F] {nR : Nat}
    (U W₀ : Submodule F (MvPolynomial (Fin nR) F)) (t : Nat) :
    pcClosureIter U W₀ t ≤ pcClosureIter U W₀ (t + 1) :=
  le_inf (le_sup_left) (pcClosureIter_le_ambient U W₀ t)

/-- `pcClosureIter` is monotone in round number `t₁ ≤ t₂`. -/
theorem pcClosureIter_mono_round {F : Type} [Field F] {nR : Nat}
    (U W₀ : Submodule F (MvPolynomial (Fin nR) F)) {t₁ t₂ : Nat} (h : t₁ ≤ t₂) :
    pcClosureIter U W₀ t₁ ≤ pcClosureIter U W₀ t₂ := by
  induction h with
  | refl => exact le_refl _
  | @step m _ ih => exact le_trans ih (pcClosureIter_step_le U W₀ m)

/-- `pcClosureIter` is monotone in the base subspace `W₀`. -/
theorem pcClosureIter_mono_base {F : Type} [Field F] {nR : Nat}
    (U : Submodule F (MvPolynomial (Fin nR) F))
    {W₁ W₂ : Submodule F (MvPolynomial (Fin nR) F)} (h : W₁ ≤ W₂) (t : Nat) :
    pcClosureIter U W₁ t ≤ pcClosureIter U W₂ t := by
  induction t with
  | zero => exact inf_le_inf_right U h
  | succ t ih => exact pcClosureStep_mono U ih

/-- Finite-dimensional stabilization: if `Module.Finite F U` and `Module.finrank F U ≤ D`,
then `pcClosureIter U W₀` stabilizes by round `D` (`∀ t, pcClosureIter U W₀ t ≤ pcClosureIter U W₀ D`). -/
theorem pcClosureIter_stabilizes {F : Type} [Field F] {nR : Nat}
    {U W₀ : Submodule F (MvPolynomial (Fin nR) F)}
    (hfin : Module.Finite F U) {D : Nat} (hD : Module.finrank F U ≤ D) :
    ∀ t : Nat, pcClosureIter U W₀ t ≤ pcClosureIter U W₀ D := by
  have hconst : ∀ s : Nat, pcClosureIter U W₀ s = pcClosureIter U W₀ (s + 1) →
      ∀ k : Nat, pcClosureIter U W₀ (s + k) = pcClosureIter U W₀ s := by
    intro s heq k
    induction k with
    | zero => rfl
    | succ k ih =>
        change pcClosureStep U (pcClosureIter U W₀ (s + k)) = pcClosureIter U W₀ s
        rw [ih]
        exact heq.symm
  have hex : ∃ s ≤ D, pcClosureIter U W₀ s = pcClosureIter U W₀ (s + 1) := by
    by_contra hall
    push Not at hall
    have hstrict : ∀ k ≤ D + 1, k ≤ Module.finrank F (pcClosureIter U W₀ k) := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
          intro hk
          have hk' : k ≤ D := by omega
          have hle : pcClosureIter U W₀ k ≤ pcClosureIter U W₀ (k + 1) :=
            pcClosureIter_step_le U W₀ k
          have hne : pcClosureIter U W₀ k ≠ pcClosureIter U W₀ (k + 1) := hall k hk'
          have hlt : pcClosureIter U W₀ k < pcClosureIter U W₀ (k + 1) := lt_of_le_of_ne hle hne
          have hfin_k1 : Module.Finite F (pcClosureIter U W₀ (k + 1)) := by
            have : Module.Finite F U := hfin
            let emb : pcClosureIter U W₀ (k + 1) →ₗ[F] U :=
              Submodule.inclusion (pcClosureIter_le_ambient U W₀ (k + 1))
            exact Module.Finite.of_injective emb (Submodule.inclusion_injective _)
          have hlt_rank :
              Module.finrank F (pcClosureIter U W₀ k) <
                Module.finrank F (pcClosureIter U W₀ (k + 1)) := by
            have : Module.Finite F (pcClosureIter U W₀ (k + 1)) := hfin_k1
            let sub : Submodule F (pcClosureIter U W₀ (k + 1)) :=
              Submodule.comap (pcClosureIter U W₀ (k + 1)).subtype (pcClosureIter U W₀ k)
            have hne_sub : sub ≠ ⊤ := by
              intro htop
              apply hne
              refine le_antisymm hle fun x hx => ?_
              have hmem : (⟨x, hx⟩ : pcClosureIter U W₀ (k + 1)) ∈ sub := by
                rw [htop]; trivial
              exact hmem
            have hrank_lt := Submodule.finrank_lt hne_sub
            have hrank_eq : Module.finrank F sub = Module.finrank F (pcClosureIter U W₀ k) := by
              let e : sub ≃ₗ[F] pcClosureIter U W₀ k :=
                { toFun := fun x => ⟨x.1.1, x.2⟩
                  invFun := fun y => ⟨⟨y.1, hle y.2⟩, y.2⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl
                  map_add' := fun _ _ => rfl
                  map_smul' := fun _ _ => rfl }
              exact e.finrank_eq
            omega
          have ihk := ih (by omega)
          omega
    have hD1 := hstrict (D + 1) (le_refl _)
    have hle_U : Module.finrank F (pcClosureIter U W₀ (D + 1)) ≤ Module.finrank F U := by
      have : Module.Finite F U := hfin
      exact LinearMap.finrank_le_finrank_of_injective
        (Submodule.inclusion_injective (pcClosureIter_le_ambient U W₀ (D + 1)))
    omega
  obtain ⟨s, hsD, hseq⟩ := hex
  intro t
  by_cases ht : t ≤ D
  · exact pcClosureIter_mono_round U W₀ ht
  · have hts : s ≤ t := by omega
    have h1 : pcClosureIter U W₀ t = pcClosureIter U W₀ s := by
      have hk := hconst s hseq (t - s)
      rwa [Nat.add_sub_cancel' hts] at hk
    have h2 : pcClosureIter U W₀ D = pcClosureIter U W₀ s := by
      have hk := hconst s hseq (D - s)
      rwa [Nat.add_sub_cancel' hsD] at hk
    rw [h1, h2]

/-- The `PC_F` subspace-closure interpolant predicate: accepts `p` iff `1` lies in the
`(pcRMonos S π).card`-round subspace closure of `pcBaseSubspace S p` inside `pcAmbientSubspace S π`. -/
def pcTrackerAccepts {F : Type} [Field F] {nP nQ nR : Nat}
    (S : SplitPolySystem F nP nQ nR) (π : PCProof F S.toAxioms) (p : Assignment nP) : Prop :=
  (1 : MvPolynomial (Fin nR) F) ∈
    pcClosureIter (pcAmbientSubspace S π) (pcBaseSubspace S p) (pcRMonos S π).card

/-- Helper: every line in `pcLinesAux S.toAxioms acc steps` stays in `pcClosureIter U (W₀ p) (t + steps.length)`
under `evalPartialPQ p q` whenever `q` satisfies `S.axiomsA` at `p`. -/
private theorem pcLinesAux_mem_pcClosureIter {F : Type} [Field F] {nP nQ nR : Nat}
    (S : SplitPolySystem F nP nQ nR) (π : PCProof F S.toAxioms)
    (p : Assignment nP) (q : Assignment nQ)
    (hq : ∀ f ∈ S.axiomsA,
      MvPolynomial.eval (boolAssign F (splitAssignPQR p q (fun _ => false))) f = 0) :
    ∀ (steps : List (PCStep F (nP + nQ + nR)))
      (acc : List (MvPolynomial (Fin (nP + nQ + nR)) F)) (t : Nat),
      (∀ P ∈ pcLinesAux S.toAxioms acc steps, P ∈ pcLines S.toAxioms π.steps) →
      (∀ P ∈ acc, evalPartialPQ p q P ∈ pcClosureIter (pcAmbientSubspace S π) (pcBaseSubspace S p) t) →
      ∀ P ∈ pcLinesAux S.toAxioms acc steps,
        evalPartialPQ p q P ∈
          pcClosureIter (pcAmbientSubspace S π) (pcBaseSubspace S p) (t + steps.length) := by
  intro steps
  induction steps with
  | nil =>
      intro acc t _ hacc P hP
      simpa [pcLinesAux] using hacc P hP
  | cons s ss ih =>
      intro acc t hsub hacc P hP
      have hlen_eq : t + (s :: ss).length = (t + 1) + ss.length := by simp; omega
      rw [hlen_eq]
      refine ih (acc ++ [pcEvalStep S.toAxioms acc s]) (t + 1) hsub ?_ P hP
      intro Q hQ
      rcases List.mem_append.mp hQ with hQ_acc | hQ_new
      · exact pcClosureIter_step_le _ _ t (hacc Q hQ_acc)
      · rw [List.mem_singleton] at hQ_new
        subst hQ_new
        have hstep_mem : pcEvalStep S.toAxioms acc s ∈ pcLines S.toAxioms π.steps := by
          apply hsub
          have hmem_aux : ∀ (ts : List (PCStep F (nP + nQ + nR)))
              (a : List (MvPolynomial (Fin (nP + nQ + nR)) F))
              (x : MvPolynomial (Fin (nP + nQ + nR)) F),
              x ∈ a → x ∈ pcLinesAux S.toAxioms a ts := by
            intro ts
            induction ts with
            | nil => intro _ _ hx; exact hx
            | cons _ _ iht =>
                intro a x hx
                exact iht _ x (List.mem_append_left _ hx)
          exact hmem_aux ss (acc ++ [pcEvalStep S.toAxioms acc s]) _
            (List.mem_append_right _ (List.mem_singleton_self _))
        have hamb : evalPartialPQ p q (pcEvalStep S.toAxioms acc s) ∈ pcAmbientSubspace S π :=
          evalPartialPQ_mem_pcAmbientSubspace S π p q hstep_mem
        cases s with
        | axiomStep j =>
            dsimp only [pcEvalStep] at hamb ⊢
            by_cases hj : j < S.toAxioms.length
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at hamb ⊢
              by_cases hjA : j < S.axiomsA.length
              · have heq : S.toAxioms[j]'hj = S.axiomsA[j]'hjA :=
                  List.getElem_append_left (bs := S.axiomsB) hjA
                rw [heq, evalPartialPQ_usesOnlyPQ p q (S.onlyPQ _ (List.getElem_mem hjA)),
                  hq _ (List.getElem_mem hjA), map_zero]
                exact Submodule.zero_mem _
              · have hge : S.axiomsA.length ≤ j := Nat.le_of_not_lt hjA
                have hjB : j - S.axiomsA.length < S.axiomsB.length := by
                  rw [SplitPolySystem.toAxioms, List.length_append] at hj; omega
                have heq : S.toAxioms[j]'hj = S.axiomsB[j - S.axiomsA.length]'hjB :=
                  List.getElem_append_right hge
                rw [heq] at hamb ⊢
                have hind : evalPartialPQ p q (S.axiomsB[j - S.axiomsA.length]'hjB) =
                    evalPartialPQ p (fun _ => false) (S.axiomsB[j - S.axiomsA.length]'hjB) :=
                  evalPartialPQ_usesOnlyPR_indep_q p q (fun _ => false)
                    (S.onlyPR _ (List.getElem_mem hjB))
                have hbase : evalPartialPQ p q (S.axiomsB[j - S.axiomsA.length]'hjB) ∈
                    pcBaseSubspace S p := by
                  rw [hind]
                  exact Submodule.subset_span (Or.inl ⟨_, List.getElem_mem hjB, rfl⟩)
                exact pcClosureIter_mono_round _ _ (Nat.zero_le (t + 1)) ⟨hbase, hamb⟩
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj),
                Option.getD_none, map_zero]
              exact Submodule.zero_mem _
        | boolStep v =>
            dsimp only [pcEvalStep] at hamb ⊢
            by_cases hvP : v.val < nP
            · have hv : v = varP nP nQ nR ⟨v.val, hvP⟩ := Fin.ext rfl
              rw [hv, map_sub, map_pow]
              simp only [evalPartialPQ, MvPolynomial.aeval_X, varP, hvP, ↓reduceDIte, Fin.eta]
              cases p ⟨v.val, hvP⟩ <;> simp [boolVal]
            · by_cases hvQ : v.val < nP + nQ
              · have hv : v = varQ nP nQ nR ⟨v.val - nP, by omega⟩ :=
                  Fin.ext (by dsimp [varQ]; omega)
                rw [hv, map_sub, map_pow]
                have h1 : ¬ (nP + (v.val - nP) < nP) := by omega
                have h2 : nP + (v.val - nP) < nP + nQ := by omega
                simp only [evalPartialPQ, MvPolynomial.aeval_X, varQ, h1, h2, ↓reduceDIte,
                  Nat.add_sub_cancel_left]
                cases q ⟨v.val - nP, by omega⟩ <;> simp [boolVal]
              · have hbase : evalPartialPQ p q (MvPolynomial.X v ^ 2 - MvPolynomial.X v) ∈
                    pcBaseSubspace S p := by
                  have hEq : evalPartialPQ p q (MvPolynomial.X v ^ 2 - MvPolynomial.X v) =
                      (MvPolynomial.X ⟨v.val - (nP + nQ), by omega⟩ : MvPolynomial (Fin nR) F) ^ 2 -
                        MvPolynomial.X ⟨v.val - (nP + nQ), by omega⟩ := by
                    rw [map_sub, map_pow]
                    simp [evalPartialPQ, hvP, hvQ]
                  rw [hEq]
                  exact Submodule.subset_span (Or.inr ⟨⟨v.val - (nP + nQ), by omega⟩, rfl⟩)
                exact pcClosureIter_mono_round _ _ (Nat.zero_le (t + 1)) ⟨hbase, hamb⟩
        | lincomb a idx₁ b idx₂ =>
            dsimp only [pcEvalStep]
            have hmem_getD : ∀ idx,
                evalPartialPQ p q (acc.getD idx 0) ∈
                  pcClosureIter (pcAmbientSubspace S π) (pcBaseSubspace S p) t := by
              intro idx
              by_cases hidx : idx < acc.length
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
                exact hacc _ (List.getElem_mem hidx)
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hidx),
                  Option.getD_none, map_zero]
                exact Submodule.zero_mem _
            rw [map_add, map_smul, map_smul]
            exact pcClosureIter_step_le _ _ t
              (Submodule.add_mem _ (Submodule.smul_mem _ a (hmem_getD idx₁))
                (Submodule.smul_mem _ b (hmem_getD idx₂)))
        | mulVar idx v =>
            dsimp only [pcEvalStep] at hamb ⊢
            have hprev : evalPartialPQ p q (acc.getD idx 0) ∈
                pcClosureIter (pcAmbientSubspace S π) (pcBaseSubspace S p) t := by
              by_cases hidx : idx < acc.length
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
                exact hacc _ (List.getElem_mem hidx)
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hidx),
                  Option.getD_none, map_zero]
                exact Submodule.zero_mem _
            rw [map_mul] at hamb ⊢
            by_cases hvP : v.val < nP
            · have hX : evalPartialPQ p q (MvPolynomial.X v) =
                  MvPolynomial.C (boolVal F (p ⟨v.val, hvP⟩)) := by
                simp [evalPartialPQ, hvP]
              rw [hX, MvPolynomial.C_mul']
              exact pcClosureIter_step_le _ _ t (Submodule.smul_mem _ _ hprev)
            · by_cases hvQ : v.val < nP + nQ
              · have hX : evalPartialPQ p q (MvPolynomial.X v) =
                    MvPolynomial.C (boolVal F (q ⟨v.val - nP, by omega⟩)) := by
                  simp [evalPartialPQ, hvP, hvQ]
                rw [hX, MvPolynomial.C_mul']
                exact pcClosureIter_step_le _ _ t (Submodule.smul_mem _ _ hprev)
              · have hX : evalPartialPQ p q (MvPolynomial.X v) =
                    (MvPolynomial.X ⟨v.val - (nP + nQ), by omega⟩ : MvPolynomial (Fin nR) F) := by
                  simp [evalPartialPQ, hvP, hvQ]
                refine ⟨Submodule.mem_sup_right (Submodule.subset_span ?_), hamb⟩
                exact ⟨⟨v.val - (nP + nQ), by omega⟩, evalPartialPQ p q (acc.getD idx 0),
                  hprev, by rw [hX]⟩

/-- Helper: every polynomial in `pcClosureIter U (pcBaseSubspace S p) t` vanishes at `boolAssign F r`
whenever `r` satisfies `S.axiomsB` at `p`. -/
private theorem eval_zero_of_mem_pcClosureIter {F : Type} [Field F] {nP nQ nR : Nat}
    (S : SplitPolySystem F nP nQ nR) (U : Submodule F (MvPolynomial (Fin nR) F))
    (p : Assignment nP) (r : Assignment nR)
    (hr : ∀ e ∈ S.axiomsB,
      MvPolynomial.eval (boolAssign F (splitAssignPQR p (fun _ => false) r)) e = 0) :
    ∀ (t : Nat) (g : MvPolynomial (Fin nR) F),
      g ∈ pcClosureIter U (pcBaseSubspace S p) t →
      MvPolynomial.eval (boolAssign F r) g = 0 := by
  let kerR : Submodule F (MvPolynomial (Fin nR) F) :=
    LinearMap.ker (MvPolynomial.aeval (R := F) (boolAssign F r)).toLinearMap
  suffices hsub : ∀ t, pcClosureIter U (pcBaseSubspace S p) t ≤ kerR by
    intro t g hg
    exact hsub t hg
  intro t
  induction t with
  | zero =>
      refine le_trans inf_le_left (Submodule.span_le.mpr ?_)
      rintro g (⟨e, he, rfl⟩ | ⟨k, rfl⟩)
      · change MvPolynomial.eval (boolAssign F r) (evalPartialPQ p (fun _ => false) e) = 0
        rw [eval_evalPartialPQ]
        exact hr e he
      · change MvPolynomial.eval (boolAssign F r) (MvPolynomial.X k ^ 2 - MvPolynomial.X k) = 0
        exact eval_boolAxiom r k
  | succ t ih =>
      refine le_trans inf_le_left (sup_le ih (Submodule.span_le.mpr ?_))
      rintro h ⟨k, g, hg, rfl⟩
      have hg0 : MvPolynomial.eval (boolAssign F r) g = 0 := ih hg
      change MvPolynomial.eval (boolAssign F r) (MvPolynomial.X k * g) = 0
      rw [map_mul, hg0, mul_zero]

/-- **Pudlák–Sgall (1997) `PC_F` Subspace-Closure Feasible Interpolation Theorem
(`pc_subspace_closure_interpolation`):**
For ANY split polynomial system `S : SplitPolySystem F nP nQ nR` and ANY DAG-like
`π : PCProof F S.toAxioms` over ANY `[Field F]`, the finite-dimensional subspace tracker
`pcTrackerAccepts S π` satisfies:
1. Ambient dimension `Module.finrank F (pcAmbientSubspace S π) ≤ (pcRMonos S π).card ≤ π.size`,
   with every basis monomial of total degree `≤ π.deg`;
2. Stabilization within `(pcRMonos S π).card ≤ π.size` linear-algebraic subspace-extension rounds;
3. Exact separation: `S.SatA p → pcTrackerAccepts S π p` and `S.SatB p → ¬ pcTrackerAccepts S π p`. -/
theorem pc_subspace_closure_interpolation {F : Type} [Field F] {nP nQ nR : Nat}
    (S : SplitPolySystem F nP nQ nR) (π : PCProof F S.toAxioms) :
    Module.Finite F (pcAmbientSubspace S π) ∧
    Module.finrank F (pcAmbientSubspace S π) ≤ (pcRMonos S π).card ∧
    (pcRMonos S π).card ≤ π.size ∧
    (∀ β ∈ pcRMonos S π, monoDeg β ≤ π.deg) ∧
    (∀ p : Assignment nP, S.SatA p → pcTrackerAccepts S π p) ∧
    (∀ p : Assignment nP, S.SatB p → ¬ pcTrackerAccepts S π p) := by
  have hfin := pcAmbientSubspace_finrank_le S π
  refine ⟨hfin.1, hfin.2.1, card_pcRMonos_le S π,
    fun β hβ => monoDeg_le_pcDeg_of_mem_pcRMonos S π hβ, ?_, ?_⟩
  · rintro p ⟨q, hq⟩
    have h1_mem : (1 : MvPolynomial (Fin (nP + nQ + nR)) F) ∈ pcLines S.toAxioms π.steps :=
      List.mem_of_getLast? π.last_one
    have hcl := pcLinesAux_mem_pcClosureIter S π p q hq π.steps [] 0
      (fun _ h => h) (fun _ h => by cases h) 1 h1_mem
    rw [map_one] at hcl
    exact pcClosureIter_stabilizes hfin.1 hfin.2.1 (0 + π.steps.length) hcl
  · rintro p ⟨r, hr⟩ hacc
    have h0 := eval_zero_of_mem_pcClosureIter S (pcAmbientSubspace S π) p r hr
      (pcRMonos S π).card 1 hacc
    rw [map_one] at h0
    exact one_ne_zero h0

/-- **Monotonicity of the `PC_F` Subspace-Closure Interpolant (`pcTrackerAccepts_monotone`):**
Under `IsMonotoneNegB S`, `pcTrackerAccepts S π` is monotone: increasing `p` coordinatewise
enlarges `pcBaseSubspace S p` and preserves acceptance. -/
theorem pcTrackerAccepts_monotone {F : Type} [Field F] {nP nQ nR : Nat}
    (S : SplitPolySystem F nP nQ nR) (hmono : IsMonotoneNegB S)
    (π : PCProof F S.toAxioms) {p₁ p₂ : Assignment nP}
    (hle : ∀ i : Fin nP, p₁ i = true → p₂ i = true) :
    pcTrackerAccepts S π p₁ → pcTrackerAccepts S π p₂ := by
  have hbase : pcBaseSubspace S p₁ ≤ pcBaseSubspace S p₂ := by
    refine Submodule.span_le.mpr ?_
    rintro g (⟨e, he, rfl⟩ | ⟨k, rfl⟩)
    · rcases hmono e he with hR | ⟨i, e', hR, rfl⟩
      · rw [evalPartialPQ_usesOnlyR_indep p₁ p₂ (fun _ => false) (fun _ => false) hR]
        exact Submodule.subset_span (Or.inl ⟨e, he, rfl⟩)
      · rw [map_mul, evalPartialPQ_eq_restrictToR p₁ _ hR]
        have hX1 : evalPartialPQ p₁ (fun _ => false) (MvPolynomial.X (varP nP nQ nR i)) =
            MvPolynomial.C (boolVal F (p₁ i)) := by
          simp [evalPartialPQ, varP, i.isLt]
        rw [hX1]
        cases hp1 : p₁ i with
        | false =>
            simp only [boolVal, Bool.false_eq_true, ↓reduceIte, map_zero, zero_mul]
            exact Submodule.zero_mem _
        | true =>
            have hp2 : p₂ i = true := hle i hp1
            have hX2 : evalPartialPQ p₂ (fun _ => false) (MvPolynomial.X (varP nP nQ nR i)) =
                MvPolynomial.C (boolVal F (p₂ i)) := by
              simp [evalPartialPQ, varP, i.isLt]
            have heq : evalPartialPQ p₂ (fun _ => false) (MvPolynomial.X (varP nP nQ nR i) * e') =
                MvPolynomial.C (boolVal F true) * restrictToR e' := by
              rw [map_mul, hX2, evalPartialPQ_eq_restrictToR p₂ _ hR, hp2]
            rw [← heq]
            exact Submodule.subset_span (Or.inl ⟨_, he, rfl⟩)
    · exact Submodule.subset_span (Or.inr ⟨k, rfl⟩)
  exact fun h => pcClosureIter_mono_base (pcAmbientSubspace S π) hbase (pcRMonos S π).card h

end PCSubspaceInterpolation

section TreePCInterpolation

/-- Inductive tree-like Polynomial Calculus (`TreePCDeriv`) derivation of a polynomial `P` from
polynomial axioms `axioms` and Boolean axioms `X i ^ 2 - X i` over commutative ring `R`. -/
inductive TreePCDeriv (R : Type) [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) : MvPolynomial (Fin n) R → Type where
  -- Axiom leaf introducing `axioms[j.val]`.
  | axLeaf (j : Fin axioms.length) : TreePCDeriv R axioms axioms[j.val]
  -- Boolean axiom leaf introducing `X i ^ 2 - X i`.
  | boolLeaf (i : Fin n) : TreePCDeriv R axioms (MvPolynomial.X i ^ 2 - MvPolynomial.X i)
  -- Linear combination `a • P₁ + b • P₂` of two sub-derivations.
  | lincomb {P₁ P₂ : MvPolynomial (Fin n) R} (a b : R)
      (d₁ : TreePCDeriv R axioms P₁) (d₂ : TreePCDeriv R axioms P₂) :
      TreePCDeriv R axioms (a • P₁ + b • P₂)
  -- Variable multiplication `X v * P` of a sub-derivation.
  | mulVar {P : MvPolynomial (Fin n) R} (v : Fin n)
      (d : TreePCDeriv R axioms P) :
      TreePCDeriv R axioms (MvPolynomial.X v * P)

/-- A tree-like Polynomial Calculus refutation derives `1` from `axioms` and Boolean axioms. -/
abbrev TreePCProof (R : Type) [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) : Type :=
  TreePCDeriv R axioms 1

/-- Number of axiom and Boolean-axiom leaves in a `TreePCDeriv`. -/
def TreePCDeriv.leafSize {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {P : MvPolynomial (Fin n) R} :
    TreePCDeriv R axioms P → Nat
  | .axLeaf _ => 1
  | .boolLeaf _ => 1
  | .lincomb _ _ d₁ d₂ => d₁.leafSize + d₂.leafSize
  | .mulVar _ d => d.leafSize

/-- Maximum number of `mulVar` edges along any root-to-leaf path in a `TreePCDeriv`. -/
def TreePCDeriv.mulDepth {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {P : MvPolynomial (Fin n) R} :
    TreePCDeriv R axioms P → Nat
  | .axLeaf _ => 0
  | .boolLeaf _ => 0
  | .lincomb _ _ d₁ d₂ => max d₁.mulDepth d₂.mulDepth
  | .mulVar _ d => d.mulDepth + 1

/-- Maximum monomial size of any axiom in `axioms` (at least `2` to account for `X i ^ 2 - X i`). -/
noncomputable def maxAxPolySize {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) : Nat :=
  (axioms.map polySize).foldl max 2

/-- Maximum total degree of any axiom in `axioms` (at least `2` to account for `X i ^ 2 - X i`). -/
noncomputable def maxAxPolyDeg {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) : Nat :=
  (axioms.map polyDeg).foldl max 2

private theorem foldl_max_ge_init (ls : List Nat) (init : Nat) : init ≤ ls.foldl max init := by
  induction ls generalizing init with
  | nil => exact le_refl init
  | cons a as ih =>
      simp only [List.foldl_cons]
      exact le_trans (le_max_left init a) (ih (max init a))

private theorem le_foldl_max_of_mem (ls : List Nat) (init x : Nat) (hx : x ∈ ls) :
    x ≤ ls.foldl max init := by
  induction ls generalizing init with
  | nil => cases hx
  | cons a as ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | htail
      · exact le_trans (le_max_right init x) (foldl_max_ge_init as (max init x))
      · exact ih (max init a) htail

/-- Multiplying by a single variable `X v` cannot increase `polySize`. -/
theorem polySize_X_mul_le {R : Type} [CommRing R] {n : Nat}
    (v : Fin n) (p : MvPolynomial (Fin n) R) :
    polySize (MvPolynomial.X v * p) ≤ polySize p := by
  have h1 := polySize_mul_le (MvPolynomial.X v) p
  have h2 := polySize_X_le (R := R) v
  have h3 : polySize (MvPolynomial.X v : MvPolynomial (Fin n) R) * polySize p ≤ 1 * polySize p :=
    Nat.mul_le_mul_right (polySize p) h2
  omega

/-- Structural compiler from any `TreePCDeriv R axioms P` to explicit `NS` multipliers
`(axPolys, boolPolys)` whose total multiplier monomial count is bounded by `d.leafSize` and
every multiplier degree is bounded by `d.mulDepth`. -/
theorem treePCDeriv_to_ns_decomp {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {P : MvPolynomial (Fin n) R}
    (d : TreePCDeriv R axioms P) :
    ∃ (axP : Fin axioms.length → MvPolynomial (Fin n) R)
      (boolP : Fin n → MvPolynomial (Fin n) R),
      ((∑ j : Fin axioms.length, axP j * axioms[j.val]) +
       (∑ i : Fin n, boolP i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) = P) ∧
      ((∑ j : Fin axioms.length, polySize (axP j)) +
       (∑ i : Fin n, polySize (boolP i)) ≤ d.leafSize) ∧
      (∀ j : Fin axioms.length, polyDeg (axP j) ≤ d.mulDepth) ∧
      (∀ i : Fin n, polyDeg (boolP i) ≤ d.mulDepth) := by
  classical
  induction d with
  | axLeaf j₀ =>
      refine ⟨fun j => if j = j₀ then 1 else 0, fun _ => 0, ?_, ?_, ?_, ?_⟩
      · simp
      · have h1 : (∑ j : Fin axioms.length, polySize (if j = j₀ then (1 : MvPolynomial (Fin n) R) else 0)) ≤ 1 := by
          rw [Finset.sum_eq_single j₀]
          · simp only [↓reduceIte]
            simpa only [map_one] using polySize_C_le (R := R) (n := n) (1 : R)
          · intro j _ hne; simp [hne, polySize]
          · intro h; exact absurd (Finset.mem_univ j₀) h
        have h2 : (∑ _i : Fin n, polySize (0 : MvPolynomial (Fin n) R)) = 0 := by
          simp [polySize]
        dsimp only [TreePCDeriv.leafSize]; omega
      · intro j; dsimp only; split_ifs <;> simp [polyDeg]
      · intro _; simp [polyDeg]
  | boolLeaf i₀ =>
      refine ⟨fun _ => 0, fun i => if i = i₀ then 1 else 0, ?_, ?_, ?_, ?_⟩
      · simp
      · have h1 : (∑ _j : Fin axioms.length, polySize (0 : MvPolynomial (Fin n) R)) = 0 := by
          simp [polySize]
        have h2 : (∑ i : Fin n, polySize (if i = i₀ then (1 : MvPolynomial (Fin n) R) else 0)) ≤ 1 := by
          rw [Finset.sum_eq_single i₀]
          · simp only [↓reduceIte]
            simpa only [map_one] using polySize_C_le (R := R) (n := n) (1 : R)
          · intro i _ hne; simp [hne, polySize]
          · intro h; exact absurd (Finset.mem_univ i₀) h
        dsimp only [TreePCDeriv.leafSize]; omega
      · intro _; simp [polyDeg]
      · intro i; dsimp only; split_ifs <;> simp [polyDeg]
  | lincomb a b d₁ d₂ ih₁ ih₂ =>
      obtain ⟨ax₁, b₁, hsum₁, hsz₁, hdegA₁, hdegB₁⟩ := ih₁
      obtain ⟨ax₂, b₂, hsum₂, hsz₂, hdegA₂, hdegB₂⟩ := ih₂
      refine ⟨fun j => a • ax₁ j + b • ax₂ j, fun i => a • b₁ i + b • b₂ i, ?_, ?_, ?_, ?_⟩
      · simp only [add_mul, smul_mul_assoc, Finset.sum_add_distrib, ← Finset.smul_sum]
        rw [← hsum₁, ← hsum₂, smul_add, smul_add]
        abel
      · have hA : (∑ j : Fin axioms.length, polySize (a • ax₁ j + b • ax₂ j)) ≤
            (∑ j : Fin axioms.length, polySize (ax₁ j)) +
            (∑ j : Fin axioms.length, polySize (ax₂ j)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun j _ => ?_
          exact le_trans (polySize_add_le _ _)
            (Nat.add_le_add (polySize_smul_le a (ax₁ j)) (polySize_smul_le b (ax₂ j)))
        have hB : (∑ i : Fin n, polySize (a • b₁ i + b • b₂ i)) ≤
            (∑ i : Fin n, polySize (b₁ i)) + (∑ i : Fin n, polySize (b₂ i)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ => ?_
          exact le_trans (polySize_add_le _ _)
            (Nat.add_le_add (polySize_smul_le a (b₁ i)) (polySize_smul_le b (b₂ i)))
        dsimp only [TreePCDeriv.leafSize]
        omega
      · intro j
        dsimp only [TreePCDeriv.mulDepth, polyDeg]
        refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
        · exact le_trans (MvPolynomial.totalDegree_smul_le a (ax₁ j))
            (le_trans (hdegA₁ j) (le_max_left _ _))
        · exact le_trans (MvPolynomial.totalDegree_smul_le b (ax₂ j))
            (le_trans (hdegA₂ j) (le_max_right _ _))
      · intro i
        dsimp only [TreePCDeriv.mulDepth, polyDeg]
        refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
        · exact le_trans (MvPolynomial.totalDegree_smul_le a (b₁ i))
            (le_trans (hdegB₁ i) (le_max_left _ _))
        · exact le_trans (MvPolynomial.totalDegree_smul_le b (b₂ i))
            (le_trans (hdegB₂ i) (le_max_right _ _))
  | mulVar v d ih =>
      obtain ⟨ax, b, hsum, hsz, hdegA, hdegB⟩ := ih
      refine ⟨fun j => MvPolynomial.X v * ax j, fun i => MvPolynomial.X v * b i, ?_, ?_, ?_, ?_⟩
      · rw [← hsum, mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
      · have hA : (∑ j : Fin axioms.length, polySize (MvPolynomial.X v * ax j)) ≤
            ∑ j : Fin axioms.length, polySize (ax j) :=
          Finset.sum_le_sum fun j _ => polySize_X_mul_le v (ax j)
        have hB : (∑ i : Fin n, polySize (MvPolynomial.X v * b i)) ≤
            ∑ i : Fin n, polySize (b i) :=
          Finset.sum_le_sum fun i _ => polySize_X_mul_le v (b i)
        dsimp only [TreePCDeriv.leafSize]
        omega
      · intro j
        dsimp only [TreePCDeriv.mulDepth, polyDeg]
        have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.X v : MvPolynomial (Fin n) R) (ax j)
        have h2 := polyDeg_X_le (R := R) v
        have h3 := hdegA j
        dsimp only [polyDeg] at h2 h3
        omega
      · intro i
        dsimp only [TreePCDeriv.mulDepth, polyDeg]
        have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.X v : MvPolynomial (Fin n) R) (b i)
        have h2 := polyDeg_X_le (R := R) v
        have h3 := hdegB i
        dsimp only [polyDeg] at h2 h3
        omega

/-- Compile any `TreePCProof R axioms` into an `AlgNSRefutation R axioms` with exact size bound
`π.size ≤ τ.leafSize * maxAxPolySize axioms + 1` and degree bound
`π.deg ≤ τ.mulDepth + maxAxPolyDeg axioms`. -/
theorem treePC_to_algNS {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (τ : TreePCProof R axioms) :
    ∃ π : AlgNSRefutation R axioms,
      π.size ≤ τ.leafSize * maxAxPolySize axioms + 1 ∧
      π.deg ≤ τ.mulDepth + maxAxPolyDeg axioms := by
  obtain ⟨axP, boolP, hsum, hsz, hdegA, hdegB⟩ := treePCDeriv_to_ns_decomp τ
  let axList : List (MvPolynomial (Fin n) R) := (List.finRange axioms.length).map axP
  have hlen : axList.length = axioms.length := by simp [axList]
  have hget : ∀ j : Fin axioms.length, axList[j.val]'(by rw [hlen]; exact j.isLt) = axP j := by
    intro j
    simp [axList]
  let π : AlgNSRefutation R axioms :=
    { axPolys := axList
      axLen := hlen
      boolPolys := boolP
      sum_eq_one := by
        convert hsum using 2
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hget j] }
  refine ⟨π, ?_, ?_⟩
  · dsimp only [AlgNSRefutation.size, π]
    have hM2 : 2 ≤ maxAxPolySize axioms := foldl_max_ge_init _ 2
    have h1 : (∑ j : Fin axioms.length,
        polySize (axList[j.val]'(by rw [hlen]; exact j.isLt)) * polySize axioms[j.val]) ≤
        (∑ j : Fin axioms.length, polySize (axP j)) * maxAxPolySize axioms := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [hget j]
      exact Nat.mul_le_mul_left _ (le_foldl_max_of_mem _ 2 _
        (List.mem_map_of_mem (List.getElem_mem j.isLt)))
    have h2 : (∑ i : Fin n, polySize (boolP i) * 2) ≤
        (∑ i : Fin n, polySize (boolP i)) * maxAxPolySize axioms := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ hM2
    have h3 : ((∑ j : Fin axioms.length, polySize (axP j)) +
        (∑ i : Fin n, polySize (boolP i))) * maxAxPolySize axioms ≤
        τ.leafSize * maxAxPolySize axioms := Nat.mul_le_mul_right _ hsz
    rw [Nat.add_mul] at h3
    omega
  · dsimp only [AlgNSRefutation.deg, π]
    have hD2 : 2 ≤ maxAxPolyDeg axioms := foldl_max_ge_init _ 2
    refine max_le (Finset.sup_le fun j _ => ?_) (Finset.sup_le fun i _ => ?_)
    · split_ifs
      · exact Nat.zero_le _
      · rw [hget j]
        have ha := hdegA j
        have hb : polyDeg axioms[j.val] ≤ maxAxPolyDeg axioms :=
          le_foldl_max_of_mem _ 2 _ (List.mem_map_of_mem (List.getElem_mem j.isLt))
        omega
    · split_ifs
      · exact Nat.zero_le _
      · have hb := hdegB i; omega

/-- **Tree-Like `PC_F` General Feasible Interpolation (`treePC_feasible_interpolation_spanProgram`):**
Every `TreePCProof F S.toAxioms` yields a general `SpanProgram F nP` separating `SatA S` from
`SatB S` of size `≤ 2 * (τ.leafSize * maxAxPolySize S.toAxioms + 1) * (τ.mulDepth + maxAxPolyDeg S.toAxioms)`. -/
theorem treePC_feasible_interpolation_spanProgram {F : Type} [Field F] {nP nQ nR : Nat}
    (S : SplitPolySystem F nP nQ nR) (τ : TreePCProof F S.toAxioms) :
    ∃ SP : SpanProgram F nP,
      SP.size ≤ 2 * (τ.leafSize * maxAxPolySize S.toAxioms + 1) *
        (τ.mulDepth + maxAxPolyDeg S.toAxioms) ∧
      (∀ p : Assignment nP, S.SatA p → spAccepts SP p) ∧
      (∀ p : Assignment nP, S.SatB p → ¬ spAccepts SP p) := by
  obtain ⟨π, hsz, hdeg⟩ := treePC_to_algNS τ
  obtain ⟨SP, _, hSPsz, hA, hB⟩ := ns_feasible_interpolation_spanProgram S π
  refine ⟨SP, le_trans hSPsz ?_, hA, hB⟩
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 hsz) hdeg

/-- **Tree-Like `PC_F` Monotone Feasible Interpolation (`treePC_monotone_feasible_interpolation_mSP`):**
Under `IsMonotoneNegB S ∨ IsMonotonePosA S`, every `TreePCProof F S.toAxioms` yields a
`MonotoneSpanProgram F nP` of linear-in-leaf-size `P.size ≤ τ.leafSize * maxAxPolySize S.toAxioms + 1`. -/
theorem treePC_monotone_feasible_interpolation_mSP {F : Type} [Field F] {nP nQ nR : Nat}
    (S : SplitPolySystem F nP nQ nR) (hmono : IsMonotoneNegB S ∨ IsMonotonePosA S)
    (τ : TreePCProof F S.toAxioms) :
    ∃ P : MonotoneSpanProgram F nP,
      P.size ≤ τ.leafSize * maxAxPolySize S.toAxioms + 1 ∧
      (∀ p : Assignment nP, S.SatA p → mspAccepts P p) ∧
      (∀ p : Assignment nP, S.SatB p → ¬ mspAccepts P p) := by
  obtain ⟨π, hsz, _⟩ := treePC_to_algNS τ
  obtain ⟨P, hPsz, hA, hB⟩ := ns_monotone_feasible_interpolation_mSP S hmono π
  exact ⟨P, le_trans hPsz hsz, hA, hB⟩

end TreePCInterpolation

/-! ## Section 2: Gál–Razborov Rank Criterion & Unconditional All-Field Lower Bounds -/

section RankCriterionAndCliqueColoring

/-- Coordinate restriction of a matrix `A` to the monotone Karchmer–Wigderson rectangle
`{u | U u i = true} × {v | V v i = false}`. -/
def rectRestrictMat {R : Type} [Zero R] {a b n : Nat}
    (A : Matrix (Fin a) (Fin b) R) (U : Fin a → Assignment n) (V : Fin b → Assignment n)
    (i : Fin n) : Matrix (Fin a) (Fin b) R :=
  fun u v => if U u i = true ∧ V v i = false then A u v else 0

/-- Literal restriction of a matrix `A` to the general Karchmer–Wigderson rectangle
`{u | l.eval (U u) = true} × {v | l.eval (V v) = false}`. -/
def litRestrictMat {R : Type} [Zero R] {a b n : Nat}
    (A : Matrix (Fin a) (Fin b) R) (U : Fin a → Assignment n) (V : Fin b → Assignment n)
    (l : Lit n) : Matrix (Fin a) (Fin b) R :=
  fun u v => if l.eval (U u) = true ∧ l.eval (V v) = false then A u v else 0

/-- Subadditivity of `Matrix.rank` over any field (`(A + B).rank ≤ A.rank + B.rank`). -/
theorem matrix_rank_add_le {F : Type} [Field F] {a b : Nat}
    (A B : Matrix (Fin a) (Fin b) F) :
    (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
  have hsub : LinearMap.range (A.mulVecLin + B.mulVecLin) ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro y ⟨x, rfl⟩
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  exact (Submodule.finrank_mono hsub).trans (by omega)

/-- Finite-sum subadditivity of `Matrix.rank` over any field. -/
theorem matrix_rank_sum_le {F : Type} [Field F] {ι : Type} {a b : Nat}
    (s : Finset ι) (M : ι → Matrix (Fin a) (Fin b) F) :
    (∑ i ∈ s, M i).rank ≤ ∑ i ∈ s, (M i).rank := by
  classical
  induction s using Finset.induction with
  | empty => simp [Matrix.rank_zero]
  | @insert x t hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx]
      exact le_trans (matrix_rank_add_le (M x) (∑ i ∈ t, M i)) (Nat.add_le_add_left ih _)

/-- **Gál–Razborov Monotone Span-Program Rank Criterion (`msp_rank_criterion`):**
For ANY `[Field F]`, ANY `P : MonotoneSpanProgram F n` accepting `U : Fin a → Assignment n` and
rejecting `V : Fin b → Assignment n`, and ANY matrix `A : Matrix (Fin a) (Fin b) F`,
`A.rank ≤ P.size * Finset.univ.sup (fun i => (rectRestrictMat A U V i).rank)`. -/
theorem msp_rank_criterion {F : Type} [Field F] {a b n : Nat}
    (P : MonotoneSpanProgram F n)
    (U : Fin a → Assignment n) (V : Fin b → Assignment n)
    (hU : ∀ u : Fin a, mspAccepts P (U u))
    (hV : ∀ v : Fin b, ¬ mspAccepts P (V v))
    (A : Matrix (Fin a) (Fin b) F) :
    A.rank ≤ P.size * Finset.univ.sup (fun i : Fin n => (rectRestrictMat A U V i).rank) := by
  classical
  -- Extract primal witnesses `c u` for `U u` and dual witnesses `w v` for `V v`.
  choose c hcSupp hcSpan using hU
  have hdual : ∀ v : Fin b, ∃ w : Fin P.cols → F,
      vecDot P.target w = 1 ∧ ∀ r : Fin P.rows, V v (P.label r) = true → vecDot (P.mat r) w = 0 :=
    fun v => (msp_rejects_iff_dual P (V v)).mp (hV v)
  choose w hwTgt hwRows using hdual
  -- Exact matrix decomposition: `A = ∑ r, Diag(c · r) * rectRestrictMat A U V (P.label r) * Diag(⟨M_r, w ·⟩)`.
  have hdecomp : A = ∑ r : Fin P.rows,
      (Matrix.diagonal (fun u : Fin a => c u r) * rectRestrictMat A U V (P.label r)) *
        Matrix.diagonal (fun v : Fin b => vecDot (P.mat r) (w v)) := by
    ext u v
    rw [Matrix.sum_apply]
    have h1 : (1 : F) = ∑ r : Fin P.rows, c u r * vecDot (P.mat r) (w v) := by
      rw [← hwTgt v]
      unfold vecDot
      have hsp : (∑ k : Fin P.cols, P.target k * w v k) =
          ∑ k : Fin P.cols, (∑ r : Fin P.rows, c u r * P.mat r k) * w v k :=
        Finset.sum_congr rfl fun k _ => by rw [hcSpan u k]
      rw [hsp]
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => by rw [← Finset.mul_sum]
    have hmul : A u v = ∑ r : Fin P.rows, c u r * A u v * vecDot (P.mat r) (w v) := by
      calc
        A u v = A u v * 1 := (mul_one _).symm
        _ = A u v * ∑ r : Fin P.rows, c u r * vecDot (P.mat r) (w v) := by rw [← h1]
        _ = ∑ r : Fin P.rows, c u r * A u v * vecDot (P.mat r) (w v) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
    rw [hmul]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, rectRestrictMat]
    by_cases hu : U u (P.label r) = true
    · by_cases hv : V v (P.label r) = false
      · simp [hu, hv, mul_assoc]
      · have hvT : V v (P.label r) = true := Bool.eq_true_of_not_eq_false hv
        simp [hu, hv, hwRows v r hvT]
    · have huF : U u (P.label r) = false := Bool.eq_false_iff.mpr hu
      simp [hu, hcSupp u r huF]
  calc
    A.rank = (∑ r : Fin P.rows,
        (Matrix.diagonal (fun u : Fin a => c u r) * rectRestrictMat A U V (P.label r)) *
          Matrix.diagonal (fun v : Fin b => vecDot (P.mat r) (w v))).rank := congrArg Matrix.rank hdecomp
    _ ≤ ∑ r : Fin P.rows,
        ((Matrix.diagonal (fun u : Fin a => c u r) * rectRestrictMat A U V (P.label r)) *
          Matrix.diagonal (fun v : Fin b => vecDot (P.mat r) (w v))).rank :=
      matrix_rank_sum_le Finset.univ _
    _ ≤ ∑ r : Fin P.rows, (rectRestrictMat A U V (P.label r)).rank := by
          refine Finset.sum_le_sum fun r _ => ?_
          exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    _ ≤ ∑ _r : Fin P.rows, Finset.univ.sup (fun i : Fin n => (rectRestrictMat A U V i).rank) := by
          refine Finset.sum_le_sum fun r _ => ?_
          exact Finset.le_sup (f := fun i : Fin n => (rectRestrictMat A U V i).rank)
            (Finset.mem_univ (P.label r))
    _ = P.size * Finset.univ.sup (fun i : Fin n => (rectRestrictMat A U V i).rank) := by
          simp [MonotoneSpanProgram.size]

/-- **General Span-Program Rank Criterion (`spanProgram_rank_criterion`):**
For ANY `[Field F]`, ANY general `SP : SpanProgram F n` accepting `U` and rejecting `V`, and ANY
matrix `A : Matrix (Fin a) (Fin b) F`, `A.rank` is bounded by `SP.size` times the maximum rank of
`litRestrictMat A U V ⟨i, s⟩` over all positive (`s = true`) and negative (`s = false`) literals. -/
theorem spanProgram_rank_criterion {F : Type} [Field F] {a b n : Nat}
    (SP : SpanProgram F n)
    (U : Fin a → Assignment n) (V : Fin b → Assignment n)
    (hU : ∀ u : Fin a, spAccepts SP (U u))
    (hV : ∀ v : Fin b, ¬ spAccepts SP (V v))
    (A : Matrix (Fin a) (Fin b) F) :
    A.rank ≤ SP.size *
      max (Finset.univ.sup (fun i : Fin n => (litRestrictMat A U V ⟨i, true⟩).rank))
          (Finset.univ.sup (fun i : Fin n => (litRestrictMat A U V ⟨i, false⟩).rank)) := by
  choose c hcSupp hcSpan using hU
  have hdual : ∀ v : Fin b, ∃ w : Fin SP.cols → F,
      vecDot SP.target w = 1 ∧
      ∀ r : Fin SP.rows, (SP.label r).eval (V v) = true → vecDot (SP.mat r) w = 0 :=
    fun v => (sp_rejects_iff_dual SP (V v)).mp (hV v)
  choose w hwTgt hwRows using hdual
  have hdecomp : A = ∑ r : Fin SP.rows,
      (Matrix.diagonal (fun u : Fin a => c u r) * litRestrictMat A U V (SP.label r)) *
        Matrix.diagonal (fun v : Fin b => vecDot (SP.mat r) (w v)) := by
    ext u v
    rw [Matrix.sum_apply]
    have h1 : (1 : F) = ∑ r : Fin SP.rows, c u r * vecDot (SP.mat r) (w v) := by
      rw [← hwTgt v]
      unfold vecDot
      have hsp : (∑ k : Fin SP.cols, SP.target k * w v k) =
          ∑ k : Fin SP.cols, (∑ r : Fin SP.rows, c u r * SP.mat r k) * w v k :=
        Finset.sum_congr rfl fun k _ => by rw [hcSpan u k]
      rw [hsp]
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => by rw [← Finset.mul_sum]
    have hmul : A u v = ∑ r : Fin SP.rows, c u r * A u v * vecDot (SP.mat r) (w v) := by
      calc
        A u v = A u v * 1 := (mul_one _).symm
        _ = A u v * ∑ r : Fin SP.rows, c u r * vecDot (SP.mat r) (w v) := by rw [← h1]
        _ = ∑ r : Fin SP.rows, c u r * A u v * vecDot (SP.mat r) (w v) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
    rw [hmul]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, litRestrictMat]
    by_cases hu : (SP.label r).eval (U u) = true
    · by_cases hv : (SP.label r).eval (V v) = false
      · simp [hu, hv, mul_assoc]
      · have hvT : (SP.label r).eval (V v) = true := Bool.eq_true_of_not_eq_false hv
        simp [hu, hv, hwRows v r hvT]
    · have huF : (SP.label r).eval (U u) = false := Bool.eq_false_iff.mpr hu
      simp [hu, hcSupp u r huF]
  let supLit : Nat :=
    max (Finset.univ.sup (fun i : Fin n => (litRestrictMat A U V ⟨i, true⟩).rank))
        (Finset.univ.sup (fun i : Fin n => (litRestrictMat A U V ⟨i, false⟩).rank))
  have hle_sup : ∀ r : Fin SP.rows, (litRestrictMat A U V (SP.label r)).rank ≤ supLit := by
    intro r
    rcases hr : SP.label r with ⟨i, s⟩
    cases s with
    | true =>
        exact le_trans
          (Finset.le_sup (f := fun j : Fin n => (litRestrictMat A U V ⟨j, true⟩).rank)
            (Finset.mem_univ i))
          (le_max_left _ _)
    | false =>
        exact le_trans
          (Finset.le_sup (f := fun j : Fin n => (litRestrictMat A U V ⟨j, false⟩).rank)
            (Finset.mem_univ i))
          (le_max_right _ _)
  calc
    A.rank = (∑ r : Fin SP.rows,
        (Matrix.diagonal (fun u : Fin a => c u r) * litRestrictMat A U V (SP.label r)) *
          Matrix.diagonal (fun v : Fin b => vecDot (SP.mat r) (w v))).rank := congrArg Matrix.rank hdecomp
    _ ≤ ∑ r : Fin SP.rows,
        ((Matrix.diagonal (fun u : Fin a => c u r) * litRestrictMat A U V (SP.label r)) *
          Matrix.diagonal (fun v : Fin b => vecDot (SP.mat r) (w v))).rank :=
      matrix_rank_sum_le Finset.univ _
    _ ≤ ∑ r : Fin SP.rows, (litRestrictMat A U V (SP.label r)).rank := by
          refine Finset.sum_le_sum fun r _ => ?_
          exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    _ ≤ ∑ _r : Fin SP.rows, supLit := Finset.sum_le_sum fun r _ => hle_sup r
    _ = SP.size * supLit := by simp [SpanProgram.size]

/-- **Rank-Criterion Lower Bound for Monotone `NS_F` Refutations (`ns_monotone_rank_criterion_lb`):**
For ANY `[Field F]`, ANY monotone split system (`IsMonotoneNegB S ∨ IsMonotonePosA S`), ANY
`U : Fin a → Assignment nP` inside `SatA S`, ANY `V : Fin b → Assignment nP` inside `SatB S`,
and ANY matrix `A : Matrix (Fin a) (Fin b) F`, EVERY `AlgNSRefutation F S.toAxioms` satisfies
`A.rank ≤ π.size * Finset.univ.sup (fun i => (rectRestrictMat A U V i).rank)`. -/
theorem ns_monotone_rank_criterion_lb {F : Type} [Field F] {a b nP nQ nR : Nat}
    (S : SplitPolySystem F nP nQ nR) (hmono : IsMonotoneNegB S ∨ IsMonotonePosA S)
    (U : Fin a → Assignment nP) (V : Fin b → Assignment nP)
    (hU : ∀ u : Fin a, S.SatA (U u)) (hV : ∀ v : Fin b, S.SatB (V v))
    (A : Matrix (Fin a) (Fin b) F) (π : AlgNSRefutation F S.toAxioms) :
    A.rank ≤ π.size * Finset.univ.sup (fun i : Fin nP => (rectRestrictMat A U V i).rank) := by
  obtain ⟨P, hPsz, hPA, hPB⟩ := ns_monotone_feasible_interpolation_mSP S hmono π
  have hrc := msp_rank_criterion P U V (fun u => hPA (U u) (hU u)) (fun v => hPB (V v) (hV v)) A
  exact le_trans hrc (Nat.mul_le_mul_right _ hPsz)

/-- **Rank-Criterion Lower Bound for Tree-Like `PC_F` Refutations (`treePC_monotone_rank_criterion_lb`):**
Transfers `msp_rank_criterion` directly to any `TreePCProof F S.toAxioms` of any monotone split
system over any `[Field F]`. -/
theorem treePC_monotone_rank_criterion_lb {F : Type} [Field F] {a b nP nQ nR : Nat}
    (S : SplitPolySystem F nP nQ nR) (hmono : IsMonotoneNegB S ∨ IsMonotonePosA S)
    (U : Fin a → Assignment nP) (V : Fin b → Assignment nP)
    (hU : ∀ u : Fin a, S.SatA (U u)) (hV : ∀ v : Fin b, S.SatB (V v))
    (A : Matrix (Fin a) (Fin b) F) (τ : TreePCProof F S.toAxioms) :
    A.rank ≤ (τ.leafSize * maxAxPolySize S.toAxioms + 1) *
      Finset.univ.sup (fun i : Fin nP => (rectRestrictMat A U V i).rank) := by
  obtain ⟨P, hPsz, hPA, hPB⟩ := treePC_monotone_feasible_interpolation_mSP S hmono τ
  have hrc := msp_rank_criterion P U V (fun u => hPA (U u) (hU u)) (fun v => hPB (V v) (hV v)) A
  exact le_trans hrc (Nat.mul_le_mul_right _ hPsz)

/-! ### Explicit `k`-Clique vs. `(k - 1)`-Coloring Split Polynomial System -/

/-- Edge index `u.val * m + v.val : Fin (m * m)` for vertices `u, v : Fin m`. -/
def ccEdgeVar (m : Nat) (u v : Fin m) : Fin (m * m) :=
  ⟨u.val * m + v.val, by
    have hu := u.isLt; have hv := v.isLt
    calc
      u.val * m + v.val < u.val * m + m := Nat.add_lt_add_left hv _
      _ = (u.val + 1) * m := by ring
      _ ≤ m * m := Nat.mul_le_mul_right m hu⟩

/-- Clique-witness variable index `a.val * m + u.val : Fin (k * m)` ("clique slot `a` is `u`"). -/
def ccCliqueVar (m k : Nat) (a : Fin k) (u : Fin m) : Fin (k * m) :=
  ⟨a.val * m + u.val, by
    have ha := a.isLt; have hu := u.isLt
    calc
      a.val * m + u.val < a.val * m + m := Nat.add_lt_add_left hu _
      _ = (a.val + 1) * m := by ring
      _ ≤ k * m := Nat.mul_le_mul_right m ha⟩

/-- Coloring-witness variable index `u.val * (k - 1) + c.val : Fin (m * (k - 1))`. -/
def ccColorVar (m k : Nat) (u : Fin m) (c : Fin (k - 1)) : Fin (m * (k - 1)) :=
  ⟨u.val * (k - 1) + c.val, by
    have hu := u.isLt; have hc := c.isLt
    calc
      u.val * (k - 1) + c.val < u.val * (k - 1) + (k - 1) := Nat.add_lt_add_left hc _
      _ = (u.val + 1) * (k - 1) := by ring
      _ ≤ m * (k - 1) := Nat.mul_le_mul_right (k - 1) hu⟩

/-- Helper: `UsesOnlyQ` is closed under sums, products, constants, and `X (varQ j)`. -/
private theorem usesOnlyQ_zero {R : Type} [CommRing R] {nP nQ nR : Nat} :
    UsesOnlyQ (0 : MvPolynomial (Fin (nP + nQ + nR)) R) := by
  intro m hm; simp at hm

private theorem usesOnlyQ_one {R : Type} [CommRing R] {nP nQ nR : Nat} :
    UsesOnlyQ (1 : MvPolynomial (Fin (nP + nQ + nR)) R) := by
  intro m hm
  rw [mem_support_one_eq_zero hm]
  exact ⟨fun _ => rfl, fun _ => rfl⟩

private theorem usesOnlyQ_X_varQ {R : Type} [CommRing R] {nP nQ nR : Nat} (j : Fin nQ) :
    UsesOnlyQ (MvPolynomial.X (varQ nP nQ nR j) : MvPolynomial (Fin (nP + nQ + nR)) R) := by
  intro m hm
  rw [mem_support_X_eq_single hm]
  refine ⟨fun i => ?_, fun k => ?_⟩
  · refine Finsupp.single_eq_of_ne ?_
    intro h; have := congrArg Fin.val h; dsimp [varP, varQ] at this; omega
  · refine Finsupp.single_eq_of_ne ?_
    intro h; have := congrArg Fin.val h; dsimp [varQ, varR] at this; omega

private theorem usesOnlyQ_add {R : Type} [CommRing R] {nP nQ nR : Nat}
    {f g : MvPolynomial (Fin (nP + nQ + nR)) R} (hf : UsesOnlyQ f) (hg : UsesOnlyQ g) :
    UsesOnlyQ (f + g) := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
  · exact hf m h1
  · exact hg m h2

private theorem usesOnlyQ_neg {R : Type} [CommRing R] {nP nQ nR : Nat}
    {f : MvPolynomial (Fin (nP + nQ + nR)) R} (hf : UsesOnlyQ f) :
    UsesOnlyQ (-f) := by
  intro m hm
  have hsupp : (-f).support = f.support := by ext u; simp [MvPolynomial.mem_support_iff]
  rw [hsupp] at hm
  exact hf m hm

private theorem usesOnlyQ_mul {R : Type} [CommRing R] {nP nQ nR : Nat}
    {f g : MvPolynomial (Fin (nP + nQ + nR)) R} (hf : UsesOnlyQ f) (hg : UsesOnlyQ g) :
    UsesOnlyQ (f * g) := by
  intro m hm
  rcases Finset.mem_add.mp (MvPolynomial.support_mul f g hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  exact ⟨fun i => by simp [(hf m₁ hm₁).1 i, (hg m₂ hm₂).1 i],
         fun k => by simp [(hf m₁ hm₁).2 k, (hg m₂ hm₂).2 k]⟩

private theorem usesOnlyQ_sum {R ι : Type} [CommRing R] {nP nQ nR : Nat}
    (s : Finset ι) (f : ι → MvPolynomial (Fin (nP + nQ + nR)) R)
    (hf : ∀ x ∈ s, UsesOnlyQ (f x)) :
    UsesOnlyQ (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using usesOnlyQ_zero
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact usesOnlyQ_add (hf a (Finset.mem_insert_self a t))
        (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

private theorem usesOnlyR_zero {R : Type} [CommRing R] {nP nQ nR : Nat} :
    UsesOnlyR (0 : MvPolynomial (Fin (nP + nQ + nR)) R) := by
  intro m hm; simp at hm

private theorem usesOnlyR_one {R : Type} [CommRing R] {nP nQ nR : Nat} :
    UsesOnlyR (1 : MvPolynomial (Fin (nP + nQ + nR)) R) := by
  intro m hm
  rw [mem_support_one_eq_zero hm]
  exact ⟨fun _ => rfl, fun _ => rfl⟩

private theorem usesOnlyR_X_varR {R : Type} [CommRing R] {nP nQ nR : Nat} (k : Fin nR) :
    UsesOnlyR (MvPolynomial.X (varR nP nQ nR k) : MvPolynomial (Fin (nP + nQ + nR)) R) := by
  intro m hm
  rw [mem_support_X_eq_single hm]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · refine Finsupp.single_eq_of_ne ?_
    intro h; have := congrArg Fin.val h; dsimp [varP, varR] at this; omega
  · refine Finsupp.single_eq_of_ne ?_
    intro h; have := congrArg Fin.val h; dsimp [varQ, varR] at this; omega

private theorem usesOnlyR_add {R : Type} [CommRing R] {nP nQ nR : Nat}
    {f g : MvPolynomial (Fin (nP + nQ + nR)) R} (hf : UsesOnlyR f) (hg : UsesOnlyR g) :
    UsesOnlyR (f + g) := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
  · exact hf m h1
  · exact hg m h2

private theorem usesOnlyR_neg {R : Type} [CommRing R] {nP nQ nR : Nat}
    {f : MvPolynomial (Fin (nP + nQ + nR)) R} (hf : UsesOnlyR f) :
    UsesOnlyR (-f) := by
  intro m hm
  have hsupp : (-f).support = f.support := by ext u; simp [MvPolynomial.mem_support_iff]
  rw [hsupp] at hm
  exact hf m hm

private theorem usesOnlyR_mul {R : Type} [CommRing R] {nP nQ nR : Nat}
    {f g : MvPolynomial (Fin (nP + nQ + nR)) R} (hf : UsesOnlyR f) (hg : UsesOnlyR g) :
    UsesOnlyR (f * g) := by
  intro m hm
  rcases Finset.mem_add.mp (MvPolynomial.support_mul f g hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  exact ⟨fun i => by simp [(hf m₁ hm₁).1 i, (hg m₂ hm₂).1 i],
         fun j => by simp [(hf m₁ hm₁).2 j, (hg m₂ hm₂).2 j]⟩

private theorem usesOnlyR_sum {R ι : Type} [CommRing R] {nP nQ nR : Nat}
    (s : Finset ι) (f : ι → MvPolynomial (Fin (nP + nQ + nR)) R)
    (hf : ∀ x ∈ s, UsesOnlyR (f x)) :
    UsesOnlyR (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using usesOnlyR_zero
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact usesOnlyR_add (hf a (Finset.mem_insert_self a t))
        (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

private theorem usesOnlyPQ_of_usesOnlyQ {R : Type} [CommRing R] {nP nQ nR : Nat}
    {f : MvPolynomial (Fin (nP + nQ + nR)) R} (hf : UsesOnlyQ f) : UsesOnlyPQ f :=
  fun m hm k => (hf m hm).2 k

private theorem usesOnlyPR_of_usesOnlyR {R : Type} [CommRing R] {nP nQ nR : Nat}
    {e : MvPolynomial (Fin (nP + nQ + nR)) R} (he : UsesOnlyR e) : UsesOnlyPR e :=
  fun m hm j => (he m hm).2 j

private theorem usesOnlyPQ_one_sub_X_varP_mul {R : Type} [CommRing R] {nP nQ nR : Nat}
    (i : Fin nP) {f : MvPolynomial (Fin (nP + nQ + nR)) R} (hf : UsesOnlyQ f) :
    UsesOnlyPQ ((1 - MvPolynomial.X (varP nP nQ nR i)) * f) := by
  intro m hm k
  rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  have h2 : m₂ (varR nP nQ nR k) = 0 := (hf m₂ hm₂).2 k
  have h1 : m₁ (varR nP nQ nR k) = 0 := by
    rw [sub_eq_add_neg] at hm₁
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm₁) with h0 | hX
    · rw [mem_support_one_eq_zero h0]; rfl
    · have hsupp : (-MvPolynomial.X (varP nP nQ nR i) : MvPolynomial (Fin (nP + nQ + nR)) R).support =
          (MvPolynomial.X (varP nP nQ nR i) : MvPolynomial (Fin (nP + nQ + nR)) R).support := by
        ext u; simp [MvPolynomial.mem_support_iff]
      rw [hsupp] at hX
      rw [mem_support_X_eq_single hX]
      refine Finsupp.single_eq_of_ne ?_
      intro h; have := congrArg Fin.val h; dsimp [varP, varR] at this; omega
  simp [h1, h2]

private theorem usesOnlyPR_X_varP_mul {R : Type} [CommRing R] {nP nQ nR : Nat}
    (i : Fin nP) {e : MvPolynomial (Fin (nP + nQ + nR)) R} (he : UsesOnlyR e) :
    UsesOnlyPR (MvPolynomial.X (varP nP nQ nR i) * e) := by
  intro m hm j
  rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  have h2 : m₂ (varQ nP nQ nR j) = 0 := (he m₂ hm₂).2 j
  have h1 : m₁ (varQ nP nQ nR j) = 0 := by
    rw [mem_support_X_eq_single hm₁]
    refine Finsupp.single_eq_of_ne ?_
    intro h; have := congrArg Fin.val h; dsimp [varP, varQ] at this; omega
  simp [h1, h2]

/-- **Explicit `k`-Clique vs. `(k - 1)`-Coloring Split Polynomial System (`cliqueColorSplitSys R m k`):**
On an `m`-vertex undirected graph encoded on edge variables `p_{u, v}` (`u < v` inside `Fin (m * m)`):
- `axiomsA` (`k`-clique): every slot `a : Fin k` picks a vertex `u`, distinct slots pick distinct
  vertices, and for any `a ≠ b` and `u < v`, `(1 - X (edge u v)) * X (q_{a,u}) * X (q_{b,v}) = 0`.
- `axiomsB` (`(k - 1)`-coloring): every vertex `u : Fin m` picks a color `c : Fin (k - 1)`, and
  for any `u < v` and color `c`, `X (edge u v) * X (r_{u,c}) * X (r_{v,c}) = 0`. -/
noncomputable def cliqueColorSplitSys (R : Type) [CommRing R] (m k : Nat) :
    SplitPolySystem R (m * m) (k * m) (m * (k - 1)) where
  axiomsA :=
    -- (A1) Each clique slot `a : Fin k` picks a vertex `u : Fin m`.
    ((List.finRange k).map fun a =>
      1 - ∑ u : Fin m, MvPolynomial.X (varQ (m * m) (k * m) (m * (k - 1)) (ccCliqueVar m k a u))) ++
    -- (A2) Distinct clique slots cannot pick the same vertex.
    ((List.finRange k).flatMap fun a =>
      (List.finRange k).flatMap fun b =>
        if a ≠ b then
          (List.finRange m).map fun u =>
            MvPolynomial.X (varQ (m * m) (k * m) (m * (k - 1)) (ccCliqueVar m k a u)) *
            MvPolynomial.X (varQ (m * m) (k * m) (m * (k - 1)) (ccCliqueVar m k b u))
        else []) ++
    -- (A3) Distinct clique vertices `u < v` must be connected by edge `p_{u, v}`.
    ((List.finRange k).flatMap fun a =>
      (List.finRange k).flatMap fun b =>
        if a ≠ b then
          (List.finRange m).flatMap fun u =>
            (List.finRange m).flatMap fun v =>
              if u.val < v.val then
                [(1 - MvPolynomial.X (varP (m * m) (k * m) (m * (k - 1)) (ccEdgeVar m u v))) *
                  (MvPolynomial.X (varQ (m * m) (k * m) (m * (k - 1)) (ccCliqueVar m k a u)) *
                   MvPolynomial.X (varQ (m * m) (k * m) (m * (k - 1)) (ccCliqueVar m k b v)))]
              else []
        else [])
  axiomsB :=
    -- (B1) Each vertex `u : Fin m` receives a color `c : Fin (k - 1)`.
    ((List.finRange m).map fun u =>
      1 - ∑ c : Fin (k - 1),
        MvPolynomial.X (varR (m * m) (k * m) (m * (k - 1)) (ccColorVar m k u c))) ++
    -- (B2) Adjacent vertices `u < v` cannot share a color `c`.
    ((List.finRange m).flatMap fun u =>
      (List.finRange m).flatMap fun v =>
        if u.val < v.val then
          (List.finRange (k - 1)).map fun c =>
            MvPolynomial.X (varP (m * m) (k * m) (m * (k - 1)) (ccEdgeVar m u v)) *
              (MvPolynomial.X (varR (m * m) (k * m) (m * (k - 1)) (ccColorVar m k u c)) *
               MvPolynomial.X (varR (m * m) (k * m) (m * (k - 1)) (ccColorVar m k v c)))
        else [])
  onlyPQ := by
    intro f hf
    rcases List.mem_append.mp hf with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨a, _, rfl⟩
        rw [sub_eq_add_neg]
        exact usesOnlyPQ_of_usesOnlyQ
          (usesOnlyQ_add usesOnlyQ_one (usesOnlyQ_neg (usesOnlyQ_sum _ _ fun _ _ => usesOnlyQ_X_varQ _)))
      · rcases List.mem_flatMap.mp h2 with ⟨a, _, hb⟩
        rcases List.mem_flatMap.mp hb with ⟨b, _, hu⟩
        split_ifs at hu with hab
        · rcases List.mem_map.mp hu with ⟨u, _, rfl⟩
          exact usesOnlyPQ_of_usesOnlyQ (usesOnlyQ_mul (usesOnlyQ_X_varQ _) (usesOnlyQ_X_varQ _))
        · cases hu
    · rcases List.mem_flatMap.mp h3 with ⟨a, _, hb⟩
      rcases List.mem_flatMap.mp hb with ⟨b, _, hu⟩
      split_ifs at hu with hab
      · rcases List.mem_flatMap.mp hu with ⟨u, _, hv⟩
        rcases List.mem_flatMap.mp hv with ⟨v, _, hlt⟩
        split_ifs at hlt with huv
        · rw [List.mem_singleton] at hlt
          subst hlt
          exact usesOnlyPQ_one_sub_X_varP_mul _ (usesOnlyQ_mul (usesOnlyQ_X_varQ _) (usesOnlyQ_X_varQ _))
        · cases hlt
      · cases hu
  onlyPR := by
    intro e he
    rcases List.mem_append.mp he with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨u, _, rfl⟩
      rw [sub_eq_add_neg]
      exact usesOnlyPR_of_usesOnlyR
        (usesOnlyR_add usesOnlyR_one (usesOnlyR_neg (usesOnlyR_sum _ _ fun _ _ => usesOnlyR_X_varR _)))
    · rcases List.mem_flatMap.mp h2 with ⟨u, _, hv⟩
      rcases List.mem_flatMap.mp hv with ⟨v, _, hc⟩
      split_ifs at hc with huv
      · rcases List.mem_map.mp hc with ⟨c, _, rfl⟩
        exact usesOnlyPR_X_varP_mul _ (usesOnlyR_mul (usesOnlyR_X_varR _) (usesOnlyR_X_varR _))
      · cases hc

/-- `cliqueColorSplitSys R m k` satisfies `IsMonotoneNegB`. -/
theorem cliqueColorSplitSys_isMonotoneNegB (R : Type) [CommRing R] (m k : Nat) :
    IsMonotoneNegB (cliqueColorSplitSys R m k) := by
  intro e he
  dsimp only [cliqueColorSplitSys] at he
  rcases List.mem_append.mp he with h1 | h2
  · rcases List.mem_map.mp h1 with ⟨u, _, rfl⟩
    left
    rw [sub_eq_add_neg]
    exact usesOnlyR_add usesOnlyR_one (usesOnlyR_neg (usesOnlyR_sum _ _ fun _ _ => usesOnlyR_X_varR _))
  · rcases List.mem_flatMap.mp h2 with ⟨u, _, hv⟩
    rcases List.mem_flatMap.mp hv with ⟨v, _, hc⟩
    split_ifs at hc with huv
    · rcases List.mem_map.mp hc with ⟨c, _, rfl⟩
      exact Or.inr ⟨ccEdgeVar m u v, _, usesOnlyR_mul (usesOnlyR_X_varR _) (usesOnlyR_X_varR _), rfl⟩
    · cases hc

/-- `cliqueColorSplitSys R m k` satisfies `IsMonotonePosA`. -/
theorem cliqueColorSplitSys_isMonotonePosA (R : Type) [CommRing R] (m k : Nat) :
    IsMonotonePosA (cliqueColorSplitSys R m k) := by
  intro f hf
  dsimp only [cliqueColorSplitSys] at hf
  rcases List.mem_append.mp hf with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨a, _, rfl⟩
      left
      rw [sub_eq_add_neg]
      exact usesOnlyQ_add usesOnlyQ_one (usesOnlyQ_neg (usesOnlyQ_sum _ _ fun _ _ => usesOnlyQ_X_varQ _))
    · rcases List.mem_flatMap.mp h2 with ⟨a, _, hb⟩
      rcases List.mem_flatMap.mp hb with ⟨b, _, hu⟩
      split_ifs at hu with hab
      · rcases List.mem_map.mp hu with ⟨u, _, rfl⟩
        exact Or.inl (usesOnlyQ_mul (usesOnlyQ_X_varQ _) (usesOnlyQ_X_varQ _))
      · cases hu
  · rcases List.mem_flatMap.mp h3 with ⟨a, _, hb⟩
    rcases List.mem_flatMap.mp hb with ⟨b, _, hu⟩
    split_ifs at hu with hab
    · rcases List.mem_flatMap.mp hu with ⟨u, _, hv⟩
      rcases List.mem_flatMap.mp hv with ⟨v, _, hlt⟩
      split_ifs at hlt with huv
      · rw [List.mem_singleton] at hlt
        subst hlt
        exact Or.inr ⟨ccEdgeVar m u v, _, usesOnlyQ_mul (usesOnlyQ_X_varQ _) (usesOnlyQ_X_varQ _), rfl⟩
      · cases hlt
    · cases hu

/-- Any graph `p` containing an injective `k`-clique `clq : Fin k → Fin m` satisfies `SatA` of
`cliqueColorSplitSys R m k`. -/
theorem cliqueColorSplitSys_satA_of_clique {R : Type} [CommRing R] {m k : Nat}
    (p : Assignment (m * m)) (clq : Fin k → Fin m) (hinj : Function.Injective clq)
    (hcliq : ∀ a b : Fin k, a ≠ b → (clq a).val < (clq b).val → p (ccEdgeVar m (clq a) (clq b)) = true) :
    (cliqueColorSplitSys R m k).SatA p := by
  let q : Assignment (k * m) := fun idx =>
    if h : ∃ a : Fin k, idx = ccCliqueVar m k a (clq a) then true else false
  have hq_val : ∀ (a : Fin k) (u : Fin m), q (ccCliqueVar m k a u) = decide (u = clq a) := by
    intro a u
    have hinjVar : ∀ a₁ u₁ a₂ u₂, ccCliqueVar m k a₁ u₁ = ccCliqueVar m k a₂ u₂ → a₁ = a₂ ∧ u₁ = u₂ := by
      intro a₁ u₁ a₂ u₂ hEq
      have hv := congrArg Fin.val hEq
      dsimp only [ccCliqueVar] at hv
      have hu1 := u₁.isLt; have hu2 := u₂.isLt
      have hdiv : a₁.val = a₂.val := by
        have h1 : (a₁.val * m + u₁.val) / m = a₁.val := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hu1, Nat.add_zero]
        have h2 : (a₂.val * m + u₂.val) / m = a₂.val := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hu2, Nat.add_zero]
        rw [← h1, hv, h2]
      have hmod : u₁.val = u₂.val := by rw [hdiv] at hv; omega
      exact ⟨Fin.ext hdiv, Fin.ext hmod⟩
    dsimp only [q]
    by_cases hu : u = clq a
    · subst hu
      have hex : ∃ a' : Fin k, ccCliqueVar m k a (clq a) = ccCliqueVar m k a' (clq a') := ⟨a, rfl⟩
      simp [hex]
    · have hnex : ¬ ∃ a' : Fin k, ccCliqueVar m k a u = ccCliqueVar m k a' (clq a') := by
        rintro ⟨a', hEq⟩
        obtain ⟨rfl, huEq⟩ := hinjVar a u a' (clq a') hEq
        exact hu huEq
      simp [hu, hnex]
  refine ⟨q, fun f hf => ?_⟩
  dsimp only [cliqueColorSplitSys] at hf
  rcases List.mem_append.mp hf with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨a, _, rfl⟩
      simp only [map_sub, map_one, map_sum, MvPolynomial.eval_X, boolAssign, splitAssignPQR_varQ,
        hq_val]
      rw [Finset.sum_eq_single (clq a)]
      · simp
      · intro u _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ (clq a)) h
    · rcases List.mem_flatMap.mp h2 with ⟨a, _, hb⟩
      rcases List.mem_flatMap.mp hb with ⟨b, _, hu⟩
      split_ifs at hu with hab
      · rcases List.mem_map.mp hu with ⟨u, _, rfl⟩
        simp only [map_mul, MvPolynomial.eval_X, boolAssign, splitAssignPQR_varQ, hq_val]
        by_cases hua : u = clq a
        · subst hua
          have hne : clq a ≠ clq b := fun h => hab (hinj h)
          simp [hne]
        · simp [hua]
      · cases hu
  · rcases List.mem_flatMap.mp h3 with ⟨a, _, hb⟩
    rcases List.mem_flatMap.mp hb with ⟨b, _, hu⟩
    split_ifs at hu with hab
    · rcases List.mem_flatMap.mp hu with ⟨u, _, hv⟩
      rcases List.mem_flatMap.mp hv with ⟨v, _, hlt⟩
      split_ifs at hlt with huv
      · rw [List.mem_singleton] at hlt
        subst hlt
        simp only [map_mul, map_sub, map_one, MvPolynomial.eval_X, boolAssign,
          splitAssignPQR_varP, splitAssignPQR_varQ, hq_val]
        by_cases hua : u = clq a
        · by_cases hvb : v = clq b
          · subst hua; subst hvb
            simp [hcliq a b hab huv]
          · simp [hvb]
        · simp [hua]
      · cases hlt
    · cases hu

/-- Any graph `p` admitting a proper `(k - 1)`-coloring `col : Fin m → Fin (k - 1)` satisfies
`SatB` of `cliqueColorSplitSys R m k`. -/
theorem cliqueColorSplitSys_satB_of_coloring {R : Type} [CommRing R] {m k : Nat}
    (p : Assignment (m * m)) (col : Fin m → Fin (k - 1))
    (hproper : ∀ u v : Fin m, u.val < v.val → p (ccEdgeVar m u v) = true → col u ≠ col v) :
    (cliqueColorSplitSys R m k).SatB p := by
  let r : Assignment (m * (k - 1)) := fun idx =>
    if h : ∃ u : Fin m, idx = ccColorVar m k u (col u) then true else false
  have hr_val : ∀ (u : Fin m) (c : Fin (k - 1)), r (ccColorVar m k u c) = decide (c = col u) := by
    intro u c
    have hinjVar : ∀ u₁ c₁ u₂ c₂, ccColorVar m k u₁ c₁ = ccColorVar m k u₂ c₂ → u₁ = u₂ ∧ c₁ = c₂ := by
      intro u₁ c₁ u₂ c₂ hEq
      have hv := congrArg Fin.val hEq
      dsimp only [ccColorVar] at hv
      have hc1 := c₁.isLt; have hc2 := c₂.isLt
      have hdiv : u₁.val = u₂.val := by
        have h1 : (u₁.val * (k - 1) + c₁.val) / (k - 1) = u₁.val := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc1, Nat.add_zero]
        have h2 : (u₂.val * (k - 1) + c₂.val) / (k - 1) = u₂.val := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc2, Nat.add_zero]
        rw [← h1, hv, h2]
      have hmod : c₁.val = c₂.val := by rw [hdiv] at hv; omega
      exact ⟨Fin.ext hdiv, Fin.ext hmod⟩
    dsimp only [r]
    by_cases hc : c = col u
    · subst hc
      have hex : ∃ u' : Fin m, ccColorVar m k u (col u) = ccColorVar m k u' (col u') := ⟨u, rfl⟩
      simp [hex]
    · have hnex : ¬ ∃ u' : Fin m, ccColorVar m k u c = ccColorVar m k u' (col u') := by
        rintro ⟨u', hEq⟩
        obtain ⟨rfl, hcEq⟩ := hinjVar u c u' (col u') hEq
        exact hc hcEq
      simp [hc, hnex]
  refine ⟨r, fun e he => ?_⟩
  dsimp only [cliqueColorSplitSys] at he
  rcases List.mem_append.mp he with h1 | h2
  · rcases List.mem_map.mp h1 with ⟨u, _, rfl⟩
    simp only [map_sub, map_one, map_sum, MvPolynomial.eval_X, boolAssign, splitAssignPQR_varR,
      hr_val]
    rw [Finset.sum_eq_single (col u)]
    · simp
    · intro c _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ (col u)) h
  · rcases List.mem_flatMap.mp h2 with ⟨u, _, hv⟩
    rcases List.mem_flatMap.mp hv with ⟨v, _, hc⟩
    split_ifs at hc with huv
    · rcases List.mem_map.mp hc with ⟨c, _, rfl⟩
      simp only [map_mul, MvPolynomial.eval_X, boolAssign, splitAssignPQR_varP,
        splitAssignPQR_varR, hr_val]
      by_cases hp : p (ccEdgeVar m u v) = true
      · by_cases hcu : c = col u
        · subst hcu
          have hne : col u ≠ col v := hproper u v huv hp
          simp [hne]
        · simp [hcu]
      · simp [hp]
    · cases hc

/-- Auxiliary count of unordered pairs `{u, v}` inside `{k - 2, ..., m - 1}`:
`(m - (k - 2)) * (m - (k - 2) - 1) / 2`. -/
def ccOuterPairCount (m k : Nat) : Nat :=
  (m - (k - 2)) * (m - (k - 2) - 1) / 2

private def ccOuterPairs (m k : Nat) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun e : Fin m × Fin m => k - 2 ≤ e.1.val ∧ e.1.val < e.2.val

private theorem card_ccOuterPairs (m k : Nat) :
    (ccOuterPairs m k).card = ccOuterPairCount m k := by
  let s := m - (k - 2)
  have hbij : (ccOuterPairs m k).card =
      ((Finset.univ : Finset (Fin s × Fin s)).filter fun p => p.1.val < p.2.val).card := by
    refine Finset.card_bij
      (fun e he =>
        (⟨e.1.val - (k - 2), by
            have := (Finset.mem_filter.mp he).2; have := e.1.isLt; dsimp [s]; omega⟩,
         ⟨e.2.val - (k - 2), by
            have := (Finset.mem_filter.mp he).2; have := e.2.isLt; dsimp [s]; omega⟩))
      ?_ ?_ ?_
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨_, h1, h2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only; omega
    · intro e₁ he₁ e₂ he₂ hEq
      rcases Finset.mem_filter.mp he₁ with ⟨_, h11, h12⟩
      rcases Finset.mem_filter.mp he₂ with ⟨_, h21, h22⟩
      have hfst := congrArg (fun p : Fin s × Fin s => p.1.val) hEq
      have hsnd := congrArg (fun p : Fin s × Fin s => p.2.val) hEq
      dsimp only at hfst hsnd
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨_, hlt⟩
      have hm : k - 2 + p.1.val < m := by have := p.1.isLt; dsimp [s] at this; omega
      have hm2 : k - 2 + p.2.val < m := by have := p.2.isLt; dsimp [s] at this; omega
      refine ⟨(⟨k - 2 + p.1.val, hm⟩, ⟨k - 2 + p.2.val, hm2⟩), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · dsimp only; omega
        · dsimp only; omega
      · ext <;> dsimp <;> omega
  rw [hbij]
  dsimp only [ccOuterPairCount]
  change ((Finset.univ : Finset (Fin s × Fin s)).filter fun p => p.1.val < p.2.val).card =
    s * (s - 1) / 2
  have hsum : ((Finset.univ : Finset (Fin s × Fin s)).filter fun p => p.1.val < p.2.val).card =
      ∑ j : Fin s, j.val := by
    let f : Fin s × Fin s → Fin s := Prod.snd
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := f)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.card_eq_sum_ones]
    have hcard : (((Finset.univ : Finset (Fin s × Fin s)).filter fun p => p.1.val < p.2.val).filter
        fun p => p.2 = j).card = (Finset.range j.val).card := by
      refine Finset.card_bij (fun p _ => p.1.val) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp1, rfl⟩
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hp1).2
      · intro p₁ hp₁ p₂ hp₂ hEq
        have h21 := (Finset.mem_filter.mp hp₁).2
        have h22 := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext (Fin.ext hEq) (by rw [h21, h22])
      · intro x hx
        have hlt : x < j.val := Finset.mem_range.mp hx
        refine ⟨(⟨x, lt_trans hlt j.isLt⟩, j), ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    rw [hcard, Finset.card_range]
  rw [hsum, Fin.sum_univ_eq_sum_range (fun x => x) s]
  exact Finset.sum_range_id s

/-- **Unconditional All-Field `mSP_F` Lower Bound on `k`-Clique vs. `(k - 1)`-Coloring
(`cliqueColor_msp_quadratic_lb`):**
Over EVERY field `F` of arbitrary characteristic, every `MonotoneSpanProgram F (m * m)`
separating `SatA (cliqueColorSplitSys F m k)` from `SatB (cliqueColorSplitSys F m k)` has size
at least `ccOuterPairCount m k = (m - (k - 2)) * (m - (k - 2) - 1) / 2` (for all `2 ≤ k ≤ m`). -/
theorem cliqueColor_msp_quadratic_lb {F : Type} [Field F] {m k : Nat} (hk : 2 ≤ k)
    (P : MonotoneSpanProgram F (m * m))
    (hA : ∀ p : Assignment (m * m), (cliqueColorSplitSys F m k).SatA p → mspAccepts P p)
    (hB : ∀ p : Assignment (m * m), (cliqueColorSplitSys F m k).SatB p → ¬ mspAccepts P p) :
    ccOuterPairCount m k ≤ P.size := by
  classical
  let N := (ccOuterPairs m k).card
  let ePair : Fin N ≃ ccOuterPairs m k :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (ccOuterPairs m k))).symm
  -- Accepting graph `U idx` for outer pair `(u, v) = ePair idx`:
  -- contains all edges `(x, y)` with `x < y` and `x < k - 2`, plus the single edge `(u, v)`.
  let U : Fin N → Assignment (m * m) := fun idx e =>
    let uv := (ePair idx).1
    decide (∃ x y : Fin m, x.val < y.val ∧ e = ccEdgeVar m x y ∧
      (x.val < k - 2 ∨ (x = uv.1 ∧ y = uv.2)))
  -- Rejecting complete `(k - 1)`-partite graph `V₀`: all edges `(x, y)` with `x < y` and `x < k - 2`.
  let V₀ : Assignment (m * m) := fun e =>
    decide (∃ x y : Fin m, x.val < y.val ∧ e = ccEdgeVar m x y ∧ x.val < k - 2)
  let V : Fin N → Assignment (m * m) := fun _ => V₀
  have hinjEdge : ∀ x₁ y₁ x₂ y₂ : Fin m, ccEdgeVar m x₁ y₁ = ccEdgeVar m x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂ := by
    intro x₁ y₁ x₂ y₂ hEq
    have hv := congrArg Fin.val hEq
    dsimp only [ccEdgeVar] at hv
    have hy1 := y₁.isLt; have hy2 := y₂.isLt
    have hdiv : x₁.val = x₂.val := by
      have h1 : (x₁.val * m + y₁.val) / m = x₁.val := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hy1, Nat.add_zero]
      have h2 : (x₂.val * m + y₂.val) / m = x₂.val := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hy2, Nat.add_zero]
      rw [← h1, hv, h2]
    have hmod : y₁.val = y₂.val := by rw [hdiv] at hv; omega
    exact ⟨Fin.ext hdiv, Fin.ext hmod⟩
  -- Every `U idx` has a `k`-clique `{0, ..., k - 3} ∪ {u, v}`!
  have hU_sat : ∀ idx : Fin N, (cliqueColorSplitSys F m k).SatA (U idx) := by
    intro idx
    let uv := (ePair idx).1
    have huv_mem := Finset.mem_filter.mp (ePair idx).2
    have hge : k - 2 ≤ uv.1.val := huv_mem.2.1
    have hlt : uv.1.val < uv.2.val := huv_mem.2.2
    have hm_ge : k ≤ m := by have := uv.2.isLt; omega
    let clq : Fin k → Fin m := fun a =>
      if ha : a.val < k - 2 then ⟨a.val, by omega⟩
      else if a.val = k - 2 then uv.1
      else uv.2
    refine cliqueColorSplitSys_satA_of_clique (U idx) clq ?_ ?_
    · intro a b hEq
      have hv := congrArg Fin.val hEq
      dsimp only [clq] at hv
      have ha := a.isLt; have hb := b.isLt
      split_ifs at hv <;> (try dsimp only at hv) <;> apply Fin.ext <;> omega
    · intro a b hab hord
      dsimp only [U]
      rw [decide_eq_true_eq]
      refine ⟨clq a, clq b, hord, rfl, ?_⟩
      by_cases ha : a.val < k - 2
      · left; dsimp only [clq]; simp [ha]
      · right
        have ha' : a.val = k - 2 ∨ a.val = k - 1 := by have := a.isLt; omega
        have hb' : b.val < k - 2 ∨ b.val = k - 2 ∨ b.val = k - 1 := by have := b.isLt; omega
        dsimp only [clq] at hord ⊢
        rcases ha' with ha2 | ha1
        · rcases hb' with hb_lt | hb2 | hb1
          · simp [ha2, hb_lt] at hord; omega
          · exfalso; exact hab (Fin.ext (by omega))
          · have hnb : ¬ (b.val < k - 2) := by omega
            have hnb2 : b.val ≠ k - 2 := by omega
            simp [ha2, hnb, hnb2, uv]
        · have hna2 : a.val ≠ k - 2 := by omega
          rcases hb' with hb_lt | hb2 | hb1
          · simp [ha, hna2, hb_lt] at hord; omega
          · simp [ha, hna2, hb2] at hord; omega
          · exfalso; exact hab (Fin.ext (by omega))
  -- `V₀` is `(k - 1)`-colorable via `x ↦ min(x, k - 2)`!
  have hV_sat : ∀ idx : Fin N, (cliqueColorSplitSys F m k).SatB (V idx) := by
    intro _
    let col : Fin m → Fin (k - 1) := fun x =>
      if hx : x.val < k - 2 then ⟨x.val, by omega⟩ else ⟨k - 2, by omega⟩
    refine cliqueColorSplitSys_satB_of_coloring V₀ col ?_
    intro u v huv hp
    dsimp only [V₀] at hp
    rw [decide_eq_true_eq] at hp
    obtain ⟨x, y, _, hEq, hxk⟩ := hp
    obtain ⟨rfl, rfl⟩ := hinjEdge u v x y hEq
    intro hcol
    have hv := congrArg Fin.val hcol
    dsimp only [col] at hv
    split_ifs at hv <;> dsimp only at hv <;> omega
  -- Apply `msp_rank_criterion` to the `N × N` identity matrix `1`!
  have hrc := msp_rank_criterion P U V (fun i => hA _ (hU_sat i)) (fun j => hB _ (hV_sat j))
    (1 : Matrix (Fin N) (Fin N) F)
  have hrank1 : (1 : Matrix (Fin N) (Fin N) F).rank = N := by
    rw [Matrix.rank_one, Fintype.card_fin]
  -- Every coordinate restriction `rectRestrictMat 1 U V e` has rank at most `1`!
  have hsup1 : Finset.univ.sup (fun e : Fin (m * m) =>
      (rectRestrictMat (1 : Matrix (Fin N) (Fin N) F) U V e).rank) ≤ 1 := by
    refine Finset.sup_le fun e _ => ?_
    -- Show `rectRestrictMat 1 U V e` is nonzero on AT MOST ONE diagonal entry `(idx₀, idx₀)`!
    by_cases hex : ∃ idx₀ : Fin N,
        U idx₀ e = true ∧ V idx₀ e = false
    · obtain ⟨idx₀, hU0, hV0⟩ := hex
      -- Any `idx` with `U idx e = true ∧ V idx e = false` must equal `idx₀`!
      have huniq : ∀ idx : Fin N, U idx e = true → V idx e = false → idx = idx₀ := by
        intro idx hUi hVi
        dsimp only [U] at hU0 hUi
        dsimp only [V, V₀] at hV0 hVi
        rw [decide_eq_true_eq] at hU0 hUi
        rw [decide_eq_false_iff_not] at hV0 hVi
        obtain ⟨x₀, y₀, hlt0, hEq0, hcase0⟩ := hU0
        obtain ⟨x₁, y₁, hlt1, hEq1, hcase1⟩ := hUi
        have hEqxy : ccEdgeVar m x₀ y₀ = ccEdgeVar m x₁ y₁ := hEq0.symm.trans hEq1
        obtain ⟨rfl, rfl⟩ := hinjEdge x₀ y₀ x₁ y₁ hEqxy
        have hxge : ¬ (x₀.val < k - 2) := fun h => hV0 ⟨x₀, y₀, hlt0, hEq0, h⟩
        rcases hcase0 with h | ⟨rfl, rfl⟩
        · exact False.elim (hxge h)
        · rcases hcase1 with h | ⟨h1, h2⟩
          · exact False.elim (hxge h)
          · exact ePair.injective (Subtype.ext (Prod.ext h1.symm h2.symm))
      -- Therefore `rectRestrictMat 1 U V e = Matrix.vecMulVec (Pi.single idx₀ 1) (Pi.single idx₀ 1)`!
      have hmat_eq : rectRestrictMat (1 : Matrix (Fin N) (Fin N) F) U V e =
          Matrix.vecMulVec (fun u : Fin N => if u = idx₀ then (1 : F) else 0)
            (fun v : Fin N => if v = idx₀ then (1 : F) else 0) := by
        ext u v
        simp only [rectRestrictMat, Matrix.vecMulVec_apply, Matrix.one_apply]
        by_cases hu : u = idx₀
        · subst hu
          by_cases hv : v = u
          · subst hv; simp [hU0, hV0]
          · simp [hv, Ne.symm hv]
        · have hnot : ¬ (U u e = true ∧ V v e = false ∧ u = v) := by
            rintro ⟨hUu, hVv, rfl⟩
            exact hu (huniq u hUu hVv)
          by_cases huv : u = v
          · subst huv
            have hnv : ¬ (U u e = true ∧ V u e = false) := fun h => hnot ⟨h.1, h.2, rfl⟩
            simp [hu, hnv]
          · simp [hu, huv]
      rw [hmat_eq]
      exact Matrix.rank_vecMulVec_le _ _
    · have hzero : rectRestrictMat (1 : Matrix (Fin N) (Fin N) F) U V e = 0 := by
        ext u v
        simp only [rectRestrictMat, Matrix.one_apply, Matrix.zero_apply]
        by_cases huv : u = v
        · subst huv
          have hnv : ¬ (U u e = true ∧ V u e = false) := fun h => hex ⟨u, h.1, h.2⟩
          simp [hnv]
        · simp [huv]
      rw [hzero, Matrix.rank_zero]
      exact Nat.zero_le 1
  rw [hrank1] at hrc
  have hN : N = ccOuterPairCount m k := card_ccOuterPairs m k
  have hle : N ≤ P.size * 1 := le_trans hrc (Nat.mul_le_mul_left P.size hsup1)
  omega

/-- **Unconditional All-Field `NS_F` Lower Bound on `k`-Clique vs. `(k - 1)`-Coloring
(`cliqueColor_ns_quadratic_lb`):**
Over EVERY field `F` of arbitrary characteristic, EVERY `AlgNSRefutation F (cliqueColorSplitSys F m k).toAxioms`
requires size at least `ccOuterPairCount m k = (m - (k - 2)) * (m - (k - 2) - 1) / 2`! -/
theorem cliqueColor_ns_quadratic_lb {F : Type} [Field F] {m k : Nat} (hk : 2 ≤ k)
    (π : AlgNSRefutation F (cliqueColorSplitSys F m k).toAxioms) :
    ccOuterPairCount m k ≤ π.size := by
  obtain ⟨P, hPsz, hA, hB⟩ := ns_monotone_feasible_interpolation_mSP
    (cliqueColorSplitSys F m k) (Or.inl (cliqueColorSplitSys_isMonotoneNegB F m k)) π
  exact le_trans (cliqueColor_msp_quadratic_lb hk P hA hB) hPsz

/-- **Unconditional All-Field Tree-Like `PC_F` Lower Bound on `k`-Clique vs. `(k - 1)`-Coloring
(`cliqueColor_treePC_quadratic_lb`):**
Over EVERY field `F` of arbitrary characteristic, EVERY `TreePCProof F (cliqueColorSplitSys F m k).toAxioms`
satisfies `ccOuterPairCount m k ≤ τ.leafSize * maxAxPolySize (cliqueColorSplitSys F m k).toAxioms + 1`. -/
theorem cliqueColor_treePC_quadratic_lb {F : Type} [Field F] {m k : Nat} (hk : 2 ≤ k)
    (τ : TreePCProof F (cliqueColorSplitSys F m k).toAxioms) :
    ccOuterPairCount m k ≤
      τ.leafSize * maxAxPolySize (cliqueColorSplitSys F m k).toAxioms + 1 := by
  obtain ⟨π, hsz, _⟩ := treePC_to_algNS τ
  exact le_trans (cliqueColor_ns_quadratic_lb hk π) hsz

end RankCriterionAndCliqueColoring

/-! ## Section 3: Conditional Non-Monotone `DisjNP` Lower Bounds & `mSP_{𝔽₂} ⊈ mP` Contrast -/

section ConditionalLowerBoundsAndMSPContrast

/-- A family of split polynomial systems indexed by input parameter `n : Nat`. -/
structure SplitPolyFamily (F : Type) [Field F] where
  -- Number of shared variables `p` at parameter `n`.
  nP : Nat → Nat
  -- Number of `A`-private variables `q` at parameter `n`.
  nQ : Nat → Nat
  -- Number of `B`-private variables `r` at parameter `n`.
  nR : Nat → Nat
  -- The split polynomial system at parameter `n`.
  sys : (n : Nat) → SplitPolySystem F (nP n) (nQ n) (nR n)

/-- A `SplitPolyFamily F` is separated by polynomial-size `SpanProgram F`s. -/
def SplitPolyFamily.HasPolySpanProgramInterp {F : Type} [Field F]
    (Fam : SplitPolyFamily F) : Prop :=
  ∃ (c d : Nat), ∀ n : Nat,
    ∃ SP : SpanProgram F (Fam.nP n),
      SP.size ≤ c * (n + 1) ^ d ∧
      (∀ p : Assignment (Fam.nP n), (Fam.sys n).SatA p → spAccepts SP p) ∧
      (∀ p : Assignment (Fam.nP n), (Fam.sys n).SatB p → ¬ spAccepts SP p)

/-- A `SplitPolyFamily (ZMod 2)` is separated by polynomial-size general Boolean circuits
(`InterpCircuit`). -/
def SplitPolyFamily.HasPolyGeneralCircuitInterp (Fam : SplitPolyFamily (ZMod 2)) : Prop :=
  ∃ (c d : Nat), ∀ n : Nat,
    ∃ C : InterpCircuit (Fam.nP n),
      C.WellFormed ∧
      C.size ≤ c * (n + 1) ^ d ∧
      (∀ p : Assignment (Fam.nP n), (Fam.sys n).SatA p → C.eval p = true) ∧
      (∀ p : Assignment (Fam.nP n), (Fam.sys n).SatB p → C.eval p = false)

/-- A `SplitPolyFamily F` has polynomial-size-and-degree `NS_F` refutations. -/
def SplitPolyFamily.HasPolyNSRefutations {F : Type} [Field F]
    (Fam : SplitPolyFamily F) : Prop :=
  ∃ (c d : Nat), ∀ n : Nat,
    ∃ π : AlgNSRefutation F (Fam.sys n).toAxioms,
      π.size ≤ c * (n + 1) ^ d ∧ π.deg ≤ c * (n + 1) ^ d

/-- **Conditional Non-Monotone `NS_F` Lower Bound from `SP_F` Hardness
(`disjNP_sp_hard_implies_ns_superpoly`):**
Over EVERY `[Field F]`, if a `SplitPolyFamily F` cannot be separated by polynomial-size
`SpanProgram F`s, then it CANNOT admit polynomial-size-and-degree `NS_F` refutations. -/
theorem disjNP_sp_hard_implies_ns_superpoly {F : Type} [Field F]
    (Fam : SplitPolyFamily F) (hhard : ¬ Fam.HasPolySpanProgramInterp) :
    ¬ Fam.HasPolyNSRefutations := by
  intro ⟨c, d, hNS⟩
  apply hhard
  refine ⟨2 * c * c, 2 * d, fun n => ?_⟩
  obtain ⟨π, hsz, hdeg⟩ := hNS n
  obtain ⟨SP, _, hSPsz, hA, hB⟩ := ns_feasible_interpolation_spanProgram (Fam.sys n) π
  refine ⟨SP, ?_, hA, hB⟩
  calc
    SP.size ≤ 2 * π.size * π.deg := hSPsz
    _ ≤ 2 * (c * (n + 1) ^ d) * (c * (n + 1) ^ d) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hsz) hdeg
    _ = 2 * c * c * (n + 1) ^ (2 * d) := by
      have hpow : (n + 1) ^ (2 * d) = (n + 1) ^ d * (n + 1) ^ d := by
        rw [two_mul, pow_add]
      rw [hpow]; ring

/-- Every `SpanProgram (ZMod 2) n` compiles via column compression (`spCompressCols`) and
`spF2ToGeneralCircuit` into a well-formed general circuit of size `O(S.size ^ 3)` independent
of the ambient column count `S.cols`. -/
theorem spF2_to_compressed_generalCircuit {n : Nat} (S : SpanProgram (ZMod 2) n) :
    ∃ C : InterpCircuit n, C.WellFormed ∧
      C.size ≤ (S.size + 2) * (9 * (S.size + 1) ^ 2 + 6 * (S.size + 1)) + S.size + 2 ∧
      ∀ x : Assignment n, C.eval x = spEvalBool S x := by
  let S' := spCompressCols S
  have hcomp := spCompressCols_spec S
  have hspec := spF2ToGeneralCircuit_spec S'
  have hsz : (spF2ToGeneralCircuit S').size ≤
      (S.size + 2) * (9 * (S.size + 1) ^ 2 + 6 * (S.size + 1)) + S.size + 2 := by
    have h1 := hspec.2.1
    have hrows : S'.rows = S.size := hcomp.1
    have hcols : S'.cols ≤ S.size + 1 := hcomp.2.2.1
    have hsq : S'.cols ^ 2 ≤ (S.size + 1) ^ 2 := Nat.pow_le_pow_left hcols 2
    have hinner : 9 * S'.cols ^ 2 + 6 * S'.cols ≤ 9 * (S.size + 1) ^ 2 + 6 * (S.size + 1) := by
      omega
    have hmul : (S'.rows + 1) * (9 * S'.cols ^ 2 + 6 * S'.cols) ≤
        (S.size + 2) * (9 * (S.size + 1) ^ 2 + 6 * (S.size + 1)) := by
      rw [hrows]
      exact Nat.mul_le_mul (by omega) hinner
    omega
  refine ⟨spF2ToGeneralCircuit S', hspec.1, hsz, fun x => ?_⟩
  rw [hspec.2.2 x]
  cases h1 : spEvalBool S x with
  | true =>
      exact (spEvalBool_eq_true_iff S' x).mpr
        ((hcomp.2.2.2 x).mpr ((spEvalBool_eq_true_iff S x).mp h1))
  | false =>
      cases h2 : spEvalBool S' x with
      | false => rfl
      | true =>
          have ha := (hcomp.2.2.2 x).mp ((spEvalBool_eq_true_iff S' x).mp h2)
          rw [(spEvalBool_eq_true_iff S x).mpr ha] at h1
          cases h1

/-- **Conditional Non-Monotone `NS_{𝔽₂}` Lower Bound from `P/poly` Hardness
(`disjNP_ppoly_hard_implies_ns_f2_superpoly`):**
Over `ZMod 2`, via `spF2_to_compressed_generalCircuit`, if a `SplitPolyFamily (ZMod 2)` cannot be
separated by polynomial-size general circuits (`InterpCircuit`), then it CANNOT admit
polynomial-size-and-degree `NS_{𝔽₂}` refutations. -/
theorem disjNP_ppoly_hard_implies_ns_f2_superpoly
    (Fam : SplitPolyFamily (ZMod 2)) (hhard : ¬ Fam.HasPolyGeneralCircuitInterp) :
    ¬ Fam.HasPolyNSRefutations := by
  intro ⟨c, d, hNS⟩
  apply hhard
  let c0 := 2 * c * c + 2
  let d0 := 2 * d
  -- `((B + 2) * (9 * (B + 1)^2 + 6 * (B + 1)) + B + 2) ≤ 30 * (B + 2)^3`, and `B + 2 ≤ (c0 + 2) * (n + 1)^d0`.
  refine ⟨30 * (c0 + 2) ^ 3, 3 * d0, fun n => ?_⟩
  obtain ⟨π, hsz, hdeg⟩ := hNS n
  obtain ⟨SP, _, hSPsz, hA, hB⟩ := ns_feasible_interpolation_spanProgram (Fam.sys n) π
  obtain ⟨C, hWF, hCsz, hCev⟩ := spF2_to_compressed_generalCircuit SP
  have hBnd : SP.size ≤ c0 * (n + 1) ^ d0 := by
    have h1 : SP.size ≤ 2 * c * c * (n + 1) ^ (2 * d) := by
      calc
        SP.size ≤ 2 * π.size * π.deg := hSPsz
        _ ≤ 2 * (c * (n + 1) ^ d) * (c * (n + 1) ^ d) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 hsz) hdeg
        _ = 2 * c * c * (n + 1) ^ (2 * d) := by
          have hpow : (n + 1) ^ (2 * d) = (n + 1) ^ d * (n + 1) ^ d := by rw [two_mul, pow_add]
          rw [hpow]; ring
    have h2 : 2 * c * c ≤ c0 := by dsimp [c0]; omega
    exact le_trans h1 (Nat.mul_le_mul_right _ h2)
  have hpow1 : 1 ≤ (n + 1) ^ d0 := Nat.pow_pos (Nat.succ_pos n)
  have hS2 : SP.size + 2 ≤ (c0 + 2) * (n + 1) ^ d0 := by
    calc
      SP.size + 2 ≤ c0 * (n + 1) ^ d0 + 2 * (n + 1) ^ d0 := by omega
      _ = (c0 + 2) * (n + 1) ^ d0 := by ring
  have hCbound : C.size ≤ 30 * (c0 + 2) ^ 3 * (n + 1) ^ (3 * d0) := by
    have h1 : (SP.size + 2) * (9 * (SP.size + 1) ^ 2 + 6 * (SP.size + 1)) + SP.size + 2 ≤
        30 * (SP.size + 2) ^ 3 := by
      have hsq : (SP.size + 1) ^ 2 ≤ (SP.size + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hlin : SP.size + 1 ≤ (SP.size + 2) ^ 2 := by
        have : SP.size + 1 ≤ SP.size + 2 := by omega
        exact le_trans this (Nat.le_self_pow (by decide : 2 ≠ 0) _)
      have hcube : SP.size + 2 ≤ (SP.size + 2) ^ 3 :=
        Nat.le_self_pow (by decide : 3 ≠ 0) _
      have hinner : 9 * (SP.size + 1) ^ 2 + 6 * (SP.size + 1) ≤ 15 * (SP.size + 2) ^ 2 := by omega
      have hmul : (SP.size + 2) * (9 * (SP.size + 1) ^ 2 + 6 * (SP.size + 1)) ≤
          (SP.size + 2) * (15 * (SP.size + 2) ^ 2) := Nat.mul_le_mul_left _ hinner
      have hrew : (SP.size + 2) * (15 * (SP.size + 2) ^ 2) = 15 * (SP.size + 2) ^ 3 := by ring
      omega
    have h2 : 30 * (SP.size + 2) ^ 3 ≤ 30 * ((c0 + 2) * (n + 1) ^ d0) ^ 3 :=
      Nat.mul_le_mul_left 30 (Nat.pow_le_pow_left hS2 3)
    have h3 : 30 * ((c0 + 2) * (n + 1) ^ d0) ^ 3 = 30 * (c0 + 2) ^ 3 * (n + 1) ^ (3 * d0) := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm d0 3, mul_assoc]
    exact le_trans hCsz (le_trans h1 (by rw [← h3]; exact h2))
  refine ⟨C, hWF, hCbound, ?_, ?_⟩
  · intro p hAp
    rw [hCev p]
    exact (spEvalBool_eq_true_iff SP p).mpr (hA p hAp)
  · intro p hBp
    rw [hCev p]
    cases hEv : spEvalBool SP p with
    | false => rfl
    | true => exact False.elim (hB p hBp ((spEvalBool_eq_true_iff SP p).mp hEv))

/-- **Unconditional `mSP_{𝔽₂} ⊈ mP` Separation, `mSP_{𝔽₂} ⊆ P/poly`, & Linear-Size `MOD_p`/`Parity`
Contrast (`msp_f2_not_subset_mP_and_modP_contrast`):**
Unites:
1. Linear-size `SpanProgram (ZMod p) k` and dual-rail `MonotoneSpanProgram (ZMod p) (2 * k)`
   of exact size `2 * k` computing `MOD_p` (and `Parity` at `p = 2`);
2. Every `SpanProgram (ZMod 2) n` (and `MonotoneSpanProgram (ZMod 2) n`) compiles into a
   polynomial-size general Boolean circuit (`O(size^3)` gates);
3. Unconditional exponential separation `mSP_{𝔽₂} ⊈ mP` on lifted Tseitin (`g ≥ 4`): polynomial-size
   `MonotoneSpanProgram (ZMod 2)` vs. exponential `MonotoneCircuit` lower bound;
4. Strict inclusion `mP ⊊ P/poly` (`TardosNonMonotonePolyCircuitAndGap.mP_strict_subset_generalPPoly`). -/
theorem msp_f2_not_subset_mP_and_modP_contrast :
    -- (1) Linear-size (`2 * k`) `MOD_p` / `Parity` span programs & dual-rail `mSP` over `ZMod p`
    (∀ (p k : Nat), 2 ≤ p →
      (modPSpanProgram p k).size = 2 * k ∧
      (∀ x : Assignment k, spAccepts (modPSpanProgram p k) x ↔
        (∑ i : Fin k, if x i then (1 : ZMod p) else 0) = 1) ∧
      (modPDualRailMSP p k).size = 2 * k ∧
      (∀ x : Assignment k, mspAccepts (modPDualRailMSP p k) (dualRailAssign x) ↔
        (∑ i : Fin k, if x i then (1 : ZMod p) else 0) = 1)) ∧
    -- (2) Constructive `SP_{𝔽₂} ⊆ P/poly` (`O(S^3)` general circuits)
    (∀ {n : Nat} (S : SpanProgram (ZMod 2) n),
      ∃ C : InterpCircuit n, C.WellFormed ∧
        C.size ≤ (S.size + 2) * (9 * (S.size + 1) ^ 2 + 6 * (S.size + 1)) + S.size + 2 ∧
        ∀ x : Assignment n, C.eval x = spEvalBool S x) ∧
    -- (3) Unconditional exponential `mSP_{𝔽₂} ⊈ mP` on lifted `gridTseitinCNF`
    (∀ (g : Nat) (hg : 4 ≤ g),
      let hg2 : 2 ≤ g := by omega
      let N := (grid4Graph g hg2).numE
      let M := 512 * N
      let m := M ^ 5
      let d := (g ^ 3 / 9 - 1) / 3
      ∃ P : MonotoneSpanProgram (ZMod 2) (liftedInputLen (gridTseitinCNF g hg2) m),
        liftedInputLen (gridTseitinCNF g hg2) m ≤ (gridTseitinCNF g hg2).length * m ^ 8 ∧
        P.size ≤ (gridTseitinCNF g hg2).length * m ^ 8 ∧
        (∀ u v, (∀ q, u q = true → v q = true) →
          mspEvalBool P u = true → mspEvalBool P v = true) ∧
        SeparatesGKRS (gridTseitinCNF g hg2) m (mspEvalBool P) ∧
        (∀ C : MonotoneCircuit (liftedInputLen (gridTseitinCNF g hg2) m),
          C.WellFormed →
          ((∀ u, C.eval u = mspEvalBool P u) ∨
           SeparatesGKRS (gridTseitinCNF g hg2) m C.eval) →
          M ^ d < 4 * (3 * C.size + 1) ∧ 2 ^ (d * Nat.log 2 M) < 4 * (3 * C.size + 1))) ∧
    -- (4) Strict inclusion `mP ⊊ P/poly`
    ((∀ F : MonotoneNCHierarchyCore.BoolFamily, InMonotoneP F → InGeneralPPoly F) ∧
      ∃ F : MonotoneNCHierarchyCore.BoolFamily,
        IsMonotoneFamily F ∧ InGeneralPPoly F ∧ ¬ InMonotoneP F) :=
  ⟨fun p k hp =>
    ⟨(modPSpanProgram_spec p k hp).1, (modPSpanProgram_spec p k hp).2,
     (modPDualRailMSP_spec p k hp).1, (modPDualRailMSP_spec p k hp).2⟩,
   fun S => spF2_to_compressed_generalCircuit S,
   fun g hg => liftedTseitin_msp_poly_vs_monotoneCircuit_exp g hg,
   mP_strict_subset_generalPPoly⟩

end ConditionalLowerBoundsAndMSPContrast

end PNP.PudlakSgallPCInterpolationAndBounds
