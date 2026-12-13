/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FGS18ConeClosedTransferMatrixTheorem
import PNP.SV15GeneratorAndJustificationCore
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Algebraically Independent Shifts, Individual-Degree Transfer Matrices, & Cone-Closed Bases (`BG21` §§2–3)

This module mechanizes the algebraic-independence, polynomial-shift, and cone-closed-basis
machinery from Sections 2 and 3 of **Vishwas Bhargava and Sumanta Ghosh**, *"Improved Hitting Set
for Orbit of ROABPs"* (`ECCC TR21-062`; *APPROX/RANDOM 2021*, LIPIcs Vol. 207, pp. 30:1–30:23,
`doi:10.4230/LIPIcs.APPROX/RANDOM.2021.30`; *Comput. Complex.* 2022,
`doi:10.1007/s00037-022-00230-9`), with zero external black-box citations and full fixes for
all `p. 13–17` index and partial-derivative errata:

1. **Individual-Degree Grids, `findConeClosed`, & `Lemma 3.1` (`Section 1`):**
   - Defines `HasIndivDegLe`, `HasVecIndivDegLe`, and the cone-closed grid
     `monomialsOfIndivDegLe n d`, proving `findConeClosed_indivDeg_le` and extending
     `FGS18.lemma17_transferMat_det_ne_zero` to individual degree `≤ d` (`Lemma 3.1`) under
     the sharp characteristic guard `ringChar F = 0 ∨ d < ringChar F`.
2. **Preliminaries (`Obs. 2.1`, `Lem. 2.2`, `Lem. 2.12`, `Lem. 2.13`) & `p. 13–17` Fixes (`Section 2`):**
   - Proves `observation2_1_cone_deg_support_bound`, the unique `DegLex`-least basis sum theorem
     (`lemma2_2_unique_degLex_least_basis`), homogeneous truncation commutativity `homTrunc_aeval_linear`,
     constructive inverse-matrix algebraic independence of affine/linear forms
     (`lemma2_13_affineForms_algIndep`), Shpilka–Volkovich additive splitting and low-support
     lifting (`evalSV_add_eq_shift_evalSV`, `lemma2_12_sv_nonzero_over_ring`), plus explicit
     refutations of the printed `p. 13` reversed binomial `choose e f` orientation and `p. 16`
     unscaled partial-derivative notation.
3. **Algebraically Independent & Total-Degree Independent Shifts (`Lemmas 3.2–3.3`, `Section 3`):**
   - Proves `lemma3_2_algIndep_shift_coneClosed` uniformly across all ranks `0 ≤ r ≤ k` using
     Hasse/Taylor coefficients `coeff_{x^a}(G(x + g))` and `Cauchy–Binet`, and proves
     `lemma3_3_totalDegIndep_shift_coneClosed` (`Definition 2.8`) with the `p. 15`
     `det(F_{A, C}) → det(F_{C, [k]})` fix.
-/

set_option autoImplicit false

namespace PNP.BG21AlgIndepShiftCore

open scoped BigOperators Matrix
open PNP.FGS18ConeSizeExtractionCore
open PNP.FGS18ConeClosedTransferMatrixTheorem
open PNP.SV15GeneratorAndJustificationCore
open PNP.SchwartzZippelPIT

/-! ## Section 1: Individual-Degree Grids, `findConeClosed`, & `Lemma 3.1` -/

section IndivDegAndTransferMatrix

/-- Predicate asserting that `f : MvPolynomial (Fin n) F` has individual degree at most `d` in
every coordinate `i : Fin n`. -/
def HasIndivDegLe {F : Type*} [CommSemiring F] {n : Nat}
    (d : Nat) (f : MvPolynomial (Fin n) F) : Prop :=
  ∀ i : Fin n, f.degreeOf i ≤ d

/-- Vector-polynomial individual-degree bound `∀ j, HasIndivDegLe d (f j)`. -/
def HasVecIndivDegLe {F : Type*} [CommSemiring F] {n k : Nat}
    (d : Nat) (f : Fin k → MvPolynomial (Fin n) F) : Prop :=
  ∀ j : Fin k, HasIndivDegLe d (f j)

/-- The finite set `M_{n, d}` of all `n`-variate monomials with individual degree at most `d`. -/
noncomputable def monomialsOfIndivDegLe (n d : Nat) : Finset (Fin n →₀ Nat) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range (d + 1)).map
    Finsupp.equivFunOnFinite.symm.toEmbedding

/-- Membership in `monomialsOfIndivDegLe n d` holds iff every coordinate exponent is `≤ d`. -/
theorem mem_monomialsOfIndivDegLe_iff {n d : Nat} {e : Fin n →₀ Nat} :
    e ∈ monomialsOfIndivDegLe n d ↔ ∀ i : Fin n, e i ≤ d := by
  unfold monomialsOfIndivDegLe
  simp only [Finset.mem_map, Fintype.mem_piFinset, Finset.mem_range, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨f, hf, rfl⟩ i
    exact Nat.lt_succ_iff.mp (hf i)
  · intro hdeg
    refine ⟨fun i => e i, fun i => Nat.lt_succ_iff.mpr (hdeg i), ?_⟩
    ext i
    simp [Finsupp.equivFunOnFinite]

/-- `monomialsOfIndivDegLe n d` is cone-closed. -/
theorem monomialsOfIndivDegLe_isConeClosed (n d : Nat) :
    IsConeClosed (monomialsOfIndivDegLe n d) := by
  intro e he a ha
  exact mem_monomialsOfIndivDegLe_iff.mpr fun i =>
    (ha i).trans (mem_monomialsOfIndivDegLe_iff.mp he i)

/-- Every polynomial with `HasIndivDegLe d f` has `f.support ⊆ monomialsOfIndivDegLe n d`. -/
theorem support_subset_monomialsOfIndivDegLe {F : Type*} [CommSemiring F] {n d : Nat}
    {f : MvPolynomial (Fin n) F} (hf : HasIndivDegLe d f) :
    f.support ⊆ monomialsOfIndivDegLe n d := fun _ he =>
  mem_monomialsOfIndivDegLe_iff.mpr fun i =>
    (MvPolynomial.monomial_le_degreeOf i he).trans (hf i)

/-- Every vector polynomial with `HasVecIndivDegLe d f` has
`vecSupport f ⊆ monomialsOfIndivDegLe n d`. -/
theorem vecSupport_subset_monomialsOfIndivDegLe {F : Type*} [CommSemiring F] {n k d : Nat}
    {f : Fin k → MvPolynomial (Fin n) F} (hf : HasVecIndivDegLe d f) :
    vecSupport f ⊆ monomialsOfIndivDegLe n d := by
  intro e he
  rcases Finset.mem_biUnion.mp he with ⟨j, _, hj⟩
  exact support_subset_monomialsOfIndivDegLe (hf j) hj

/-- Any polynomial of individual degree at most `d` in `n` variables has `totalDegree ≤ n * d`. -/
theorem totalDegree_le_mul_of_hasIndivDegLe {F : Type*} [CommSemiring F] {n d : Nat}
    {f : MvPolynomial (Fin n) F} (hf : HasIndivDegLe d f) :
    f.totalDegree ≤ n * d := by
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  intro e he
  rw [← monoDeg_eq_finsupp_sum]
  calc monoDeg e
      = ∑ i : Fin n, e i := rfl
    _ ≤ ∑ _i : Fin n, d := Finset.sum_le_sum fun i _ =>
        (MvPolynomial.monomial_le_degreeOf i he).trans (hf i)
    _ = n * d := by simp [Finset.sum_const, smul_eq_mul]

/-- `Finsupp.weight (1 : Fin n → Nat) e` equals `monoDeg e`. -/
theorem finsupp_weight_one_eq_monoDeg {n : Nat} (e : Fin n →₀ Nat) :
    Finsupp.weight (1 : Fin n → Nat) e = monoDeg e := by
  rw [Finsupp.weight_apply]
  simp only [Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one]
  exact Finset.sum_subset (Finset.subset_univ e.support) fun i _ hi =>
    Finsupp.notMem_support_iff.mp hi

/-- `Finsupp.degree e` equals `monoDeg e` on `Fin n →₀ Nat`. -/
theorem finsupp_degree_eq_monoDeg {n : Nat} (e : Fin n →₀ Nat) :
    Finsupp.degree e = monoDeg e := by
  rw [Finsupp.degree_eq_weight_one]
  change Finsupp.weight (1 : Fin n → Nat) e = monoDeg e
  exact finsupp_weight_one_eq_monoDeg e

/-- Individual-degree preservation of `Algorithm 1` (`findConeClosed`): if every `e ∈ B` satisfies
`∀ i, e i ≤ d`, then every `a ∈ findConeClosed B` also satisfies `∀ i, a i ≤ d`. -/
theorem findConeClosed_indivDeg_le : ∀ {n : Nat} {B : Finset (Fin n →₀ Nat)} {d : Nat},
    (∀ e ∈ B, ∀ i : Fin n, e i ≤ d) → ∀ a ∈ findConeClosed B, ∀ i : Fin n, a i ≤ d
  | 0, _, _, _, _, _ => fun i => Fin.elim0 i
  | _ + 1, B, d, hBdeg, a, ha => by
      classical
      rcases Finset.mem_biUnion.mp ha with ⟨j, _, ha_img⟩
      rcases Finset.mem_image.mp ha_img with ⟨s, hs, rfl⟩
      have hslice_deg : ∀ e' ∈ sliceFiber B j, ∀ i, e' i ≤ d := by
        intro e' he' i
        rcases Finset.mem_image.mp (Finset.mem_filter.mp he').1 with ⟨x, hxB, rfl⟩
        exact hBdeg x hxB i.castSucc
      have hslice_ne : (sliceFiber B j).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, findConeClosed_empty] at hs
        exact Finset.notMem_empty s hs
      obtain ⟨e0, he0⟩ := hslice_ne
      have hcard_j : j + 1 ≤ (fiber B e0).card := (Finset.mem_filter.mp he0).2
      have hfib_le : (fiber B e0).card ≤ d + 1 := by
        let coords : Finset Nat := (fiber B e0).image lastCoord
        have hcoords_card : coords.card = (fiber B e0).card := by
          refine Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ hlast => ?_
          have h1 : dropLast x₁ = e0 := (Finset.mem_filter.mp hx₁).2
          have h2 : dropLast x₂ = e0 := (Finset.mem_filter.mp hx₂).2
          rw [← snocMono_dropLast_lastCoord x₁, ← snocMono_dropLast_lastCoord x₂, h1, h2, hlast]
        have hsub : coords ⊆ Finset.range (d + 1) := by
          intro c hc
          rcases Finset.mem_image.mp hc with ⟨x, hx_fib, rfl⟩
          have hxB : x ∈ B := (Finset.mem_filter.mp hx_fib).1
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hBdeg x hxB (Fin.last _)))
        have hle := Finset.card_le_card hsub
        rw [Finset.card_range, hcoords_card] at hle
        exact hle
      have hj_le : j ≤ d := by omega
      have hs_deg := findConeClosed_indivDeg_le hslice_deg s hs
      intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simpa using hj_le
      · simpa using hs_deg i'

/-- **Individual-Degree `Lemma 3.1` (Kernel Form):**
Over any field `F` with `ringChar F = 0 ∨ d < ringChar F`, if every `e ∈ B` has individual degree
`∀ i, e i ≤ d`, then `transferMat F (findConeClosed B) B` has trivial right kernel. -/
theorem lemma3_1_transferMat_mulVec_eq_zero {F : Type*} [Field F] :
    ∀ {n d : Nat}, (ringChar F = 0 ∨ d < ringChar F) →
      ∀ (B : Finset (Fin n →₀ Nat)), (∀ e ∈ B, ∀ i : Fin n, e i ≤ d) →
      ∀ (b : B → F),
        (transferMat F (findConeClosed B) B).mulVec b = 0 → b = 0
  | 0, _, _, B, _, b, hmul => by
      funext ⟨e, he⟩
      have h0 : (transferMat F (findConeClosed B) B).mulVec b ⟨e, he⟩ = 0 :=
        congrFun hmul ⟨e, he⟩
      have he_eq : ∀ x : B, x = ⟨e, he⟩ := fun x => Subtype.ext (by ext i; exact i.elim0)
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨e, he⟩] at h0
      · simp [transferMat, transferEntry] at h0
        exact h0
      · intro x _ hne
        exact absurd (he_eq x) hne
      · intro h; exact absurd (Finset.mem_univ _) h
  | n + 1, d, hchar, B, hBdeg, b, hmul => by
      classical
      have hinv : ∀ i : Nat,
          (∀ a ∈ findConeClosedStep B i,
            ∑ f : B, (transferEntry a f.1 : F) * b f = 0) →
          ∀ f : B, (fiber B (dropLast f.1)).card ≤ i → b f = 0 := by
        intro i
        induction i with
        | zero =>
            intro _ f hcard
            have hmem : f.1 ∈ fiber B (dropLast f.1) :=
              Finset.mem_filter.mpr ⟨f.2, rfl⟩
            have hpos := Finset.card_pos.mpr ⟨f.1, hmem⟩
            omega
        | succ i ih =>
            intro hzero_succ
            have hprev : ∀ f : B, (fiber B (dropLast f.1)).card ≤ i → b f = 0 := by
              refine ih fun a ha => hzero_succ a ?_
              rcases Finset.mem_biUnion.mp ha with ⟨j, hj, hmem⟩
              exact Finset.mem_biUnion.mpr
                ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)), hmem⟩
            have hcj_zero : ∀ j : Nat, j < i + 1 →
                ∀ e' ∈ sliceFiber B j,
                  ∑ x ∈ (fiber B e').attach,
                    (Nat.choose (lastCoord x.1) j : F) *
                      b ⟨x.1, (Finset.mem_filter.mp x.2).1⟩ = 0 := by
              intro j hj
              let Fj := sliceFiber B j
              let Sj := findConeClosed Fj
              let cj : Fj → F := fun e' =>
                ∑ x ∈ (fiber B e'.1).attach,
                  (Nat.choose (lastCoord x.1) j : F) *
                    b ⟨x.1, (Finset.mem_filter.mp x.2).1⟩
              have hFj_deg : ∀ e' ∈ Fj, ∀ r : Fin n, e' r ≤ d := by
                intro e' he' r
                rcases Finset.mem_image.mp (Finset.mem_filter.mp he').1 with ⟨x, hxB, rfl⟩
                exact hBdeg x hxB r.castSucc
              have hmul_cj : (transferMat F Sj Fj).mulVec cj = 0 := by
                funext ⟨s, hs⟩
                have hs_in : snocMono s j ∈ findConeClosedStep B (i + 1) :=
                  Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj,
                    Finset.mem_image.mpr ⟨s, hs, rfl⟩⟩
                have hrow0 := hzero_succ (snocMono s j) hs_in
                have hpart :
                    (∑ f : B, (transferEntry (snocMono s j) f.1 : F) * b f) =
                    ∑ e' ∈ projB B,
                      (transferEntry s e' : F) *
                        ∑ x ∈ (fiber B e').attach,
                          (Nat.choose (lastCoord x.1) j : F) *
                            b ⟨x.1, (Finset.mem_filter.mp x.2).1⟩ := by
                  have hB_part : B = (projB B).biUnion (fiber B) := by
                    ext x
                    simp only [Finset.mem_biUnion, projB, fiber, Finset.mem_image, Finset.mem_filter]
                    exact ⟨fun hx => ⟨dropLast x, ⟨x, hx, rfl⟩, hx, rfl⟩,
                      fun ⟨_, _, hx, _⟩ => hx⟩
                  have hdisj : Set.PairwiseDisjoint (projB B : Set (Fin n →₀ Nat)) (fiber B) := by
                    intro e₁ _ e₂ _ hne
                    dsimp only [Function.onFun]
                    rw [Finset.disjoint_left]
                    intro x h1 h2
                    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
                  let g (x : Fin (n + 1) →₀ Nat) : F :=
                    if hx : x ∈ B then (transferEntry (snocMono s j) x : F) * b ⟨x, hx⟩ else 0
                  have hLHS : (∑ f : B, (transferEntry (snocMono s j) f.1 : F) * b f) =
                      ∑ x ∈ B, g x := by
                    rw [← Finset.sum_attach B]
                    refine Finset.sum_congr rfl fun x _ => ?_
                    simp [g, x.2]
                  rw [hLHS]
                  conv_lhs => rw [hB_part, Finset.sum_biUnion hdisj]
                  refine Finset.sum_congr rfl fun e' _ => ?_
                  rw [← Finset.sum_attach (fiber B e'), Finset.mul_sum]
                  refine Finset.sum_congr rfl fun x _ => ?_
                  have hxB : x.1 ∈ B := (Finset.mem_filter.mp x.2).1
                  have hxDrop : dropLast x.1 = e' := (Finset.mem_filter.mp x.2).2
                  have hte : transferEntry (snocMono s j) x.1 =
                      transferEntry s e' * Nat.choose (lastCoord x.1) j := by
                    conv_lhs => rw [← snocMono_dropLast_lastCoord x.1, hxDrop]
                    exact transferEntry_snocMono s e' j (lastCoord x.1)
                  simp only [g, hxB, ↓reduceDIte, hte, Nat.cast_mul, mul_assoc]
                rw [hpart] at hrow0
                have hrestrict :
                    (∑ e' ∈ projB B,
                      (transferEntry s e' : F) *
                        ∑ x ∈ (fiber B e').attach,
                          (Nat.choose (lastCoord x.1) j : F) *
                            b ⟨x.1, (Finset.mem_filter.mp x.2).1⟩) =
                    ∑ e' ∈ Fj,
                      (transferEntry s e' : F) *
                        ∑ x ∈ (fiber B e').attach,
                          (Nat.choose (lastCoord x.1) j : F) *
                            b ⟨x.1, (Finset.mem_filter.mp x.2).1⟩ := by
                  refine (Finset.sum_subset (Finset.filter_subset _ _) fun e' he' hnot => ?_).symm
                  have hsmall : (fiber B e').card ≤ i := by
                    have hnot' : ¬ j + 1 ≤ (fiber B e').card := fun h =>
                      hnot (Finset.mem_filter.mpr ⟨he', h⟩)
                    omega
                  have hinner0 :
                      (∑ x ∈ (fiber B e').attach,
                        (Nat.choose (lastCoord x.1) j : F) *
                          b ⟨x.1, (Finset.mem_filter.mp x.2).1⟩) = 0 := by
                    refine Finset.sum_eq_zero fun x _ => ?_
                    have hxDrop : dropLast x.1 = e' := (Finset.mem_filter.mp x.2).2
                    have hcard_x : (fiber B (dropLast x.1)).card ≤ i := by rw [hxDrop]; exact hsmall
                    have hbx0 : b ⟨x.1, (Finset.mem_filter.mp x.2).1⟩ = 0 :=
                      hprev ⟨x.1, (Finset.mem_filter.mp x.2).1⟩ hcard_x
                    rw [hbx0, mul_zero]
                  rw [hinner0, mul_zero]
                rw [hrestrict] at hrow0
                change ∑ e' : Fj, (transferEntry s e'.1 : F) * cj e' = 0
                rw [← Finset.sum_attach Fj] at hrow0
                exact hrow0
              have hcj0 := lemma3_1_transferMat_mulVec_eq_zero hchar Fj hFj_deg cj hmul_cj
              intro e' he'
              exact congrFun hcj0 ⟨e', he'⟩
            intro f hcard_le
            rcases Nat.lt_or_eq_of_le hcard_le with hlt | heq
            · exact hprev f (Nat.lt_succ_iff.mp hlt)
            · let e' := dropLast f.1
              have he'_card : (fiber B e').card = i + 1 := heq
              have he'_proj : e' ∈ projB B := Finset.mem_image.mpr ⟨f.1, f.2, rfl⟩
              let enum : Fin (i + 1) ≃ fiber B e' :=
                (Fintype.equivFinOfCardEq (by simp [he'_card])).symm
              let aCoord : Fin (i + 1) → Nat := fun r => lastCoord (enum r).1
              have haInj : Function.Injective aCoord := by
                intro r₁ r₂ hlast
                have h1 : dropLast (enum r₁).1 = e' := (Finset.mem_filter.mp (enum r₁).2).2
                have h2 : dropLast (enum r₂).1 = e' := (Finset.mem_filter.mp (enum r₂).2).2
                have heq_mono : (enum r₁).1 = (enum r₂).1 := by
                  rw [← snocMono_dropLast_lastCoord (enum r₁).1,
                    ← snocMono_dropLast_lastCoord (enum r₂).1, h1, h2]
                  exact congrArg (snocMono e') hlast
                exact enum.injective (Subtype.ext heq_mono)
              have haChar : ringChar F = 0 ∨ ∀ r : Fin (i + 1), aCoord r < ringChar F := by
                rcases hchar with hc0 | hclt
                · exact Or.inl hc0
                · refine Or.inr fun r => lt_of_le_of_lt ?_ hclt
                  have hxB : (enum r).1 ∈ B := (Finset.mem_filter.mp (enum r).2).1
                  exact hBdeg _ hxB (Fin.last n)
              let bVec : Fin (i + 1) → F := fun r =>
                b ⟨(enum r).1, (Finset.mem_filter.mp (enum r).2).1⟩
              let M : Matrix (Fin (i + 1)) (Fin (i + 1)) F :=
                fun j r => (Nat.choose (aCoord r) j.val : F)
              have hMb : M.mulVec bVec = 0 := by
                funext j
                have he'_slice : e' ∈ sliceFiber B j.val :=
                  Finset.mem_filter.mpr ⟨he'_proj, by omega⟩
                have hcj := hcj_zero j.val j.isLt e' he'_slice
                change ∑ r : Fin (i + 1), M j r * bVec r = 0
                have hreidx :
                    (∑ r : Fin (i + 1), M j r * bVec r) =
                    ∑ x ∈ (fiber B e').attach,
                      (Nat.choose (lastCoord x.1) j.val : F) *
                        b ⟨x.1, (Finset.mem_filter.mp x.2).1⟩ :=
                  Equiv.sum_comp enum (fun x : fiber B e' =>
                    (Nat.choose (lastCoord x.1) j.val : F) *
                      b ⟨x.1, (Finset.mem_filter.mp x.2).1⟩)
                rw [hreidx, hcj]
              have hbVec0 : bVec = 0 :=
                (lemma16_binom_matrix_full_rank aCoord haInj haChar).2 bVec hMb
              have hf_fib : f.1 ∈ fiber B e' := Finset.mem_filter.mpr ⟨f.2, rfl⟩
              let r0 : Fin (i + 1) := enum.symm ⟨f.1, hf_fib⟩
              have hr0_val : (enum r0).1 = f.1 := by simp [r0]
              have h0 := congrFun hbVec0 r0
              simpa only [bVec, hr0_val, Pi.zero_apply] using h0
      funext f
      have hf_proj : dropLast f.1 ∈ projB B := Finset.mem_image.mpr ⟨f.1, f.2, rfl⟩
      have hf_le : (fiber B (dropLast f.1)).card ≤ maxFiber B :=
        Finset.le_sup (f := fun x => (fiber B x).card) hf_proj
      refine hinv (maxFiber B) (fun a ha => ?_) f hf_le
      have h0 := congrFun hmul ⟨a, ha⟩
      simpa only [Matrix.mulVec, dotProduct, transferMat, Pi.zero_apply] using h0

/-- **Individual-Degree `Lemma 3.1` (Determinant Form):**
Under `ringChar F = 0 ∨ d < ringChar F` and `∀ e ∈ B, ∀ i, e i ≤ d`, the square transfer
submatrix `((transferMat F (findConeClosed B) B).submatrix eA eB)` is nonsingular. -/
theorem lemma3_1_transferMat_det_ne_zero {F : Type*} [Field F] {n d m : Nat}
    (hchar : ringChar F = 0 ∨ d < ringChar F)
    (B : Finset (Fin n →₀ Nat)) (hBdeg : ∀ e ∈ B, ∀ i : Fin n, e i ≤ d)
    (eA : Fin m ≃ findConeClosed B) (eB : Fin m ≃ B) :
    ((transferMat F (findConeClosed B) B).submatrix eA eB).det ≠ 0 := by
  let M : Matrix (Fin m) (Fin m) F := (transferMat F (findConeClosed B) B).submatrix eA eB
  have hker : ∀ v : Fin m → F, M.mulVec v = 0 → v = 0 := by
    intro v hv
    let b : B → F := fun x => v (eB.symm x)
    have hmul : (transferMat F (findConeClosed B) B).mulVec b = 0 := by
      funext a
      have h0 := congrFun hv (eA.symm a)
      rw [Matrix.mulVec, dotProduct] at h0 ⊢
      have hreidx :
          (∑ j : Fin m, M (eA.symm a) j * v j) =
          ∑ x : B, transferMat F (findConeClosed B) B a x * b x := by
        have h1 : (∑ j : Fin m, M (eA.symm a) j * v j) =
            ∑ j : Fin m, transferMat F (findConeClosed B) B a (eB j) * b (eB j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [M, b]
        rw [h1]
        exact Equiv.sum_comp eB (fun x : B => transferMat F (findConeClosed B) B a x * b x)
      rwa [← hreidx]
    have hb0 := lemma3_1_transferMat_mulVec_eq_zero hchar B hBdeg b hmul
    funext j
    have h0 := congrFun hb0 (eB j)
    simpa [b] using h0
  by_contra hdet0
  have hnotli : ¬ LinearIndependent F (fun j : Fin m => M.transpose j) := by
    intro hli
    have hu : IsUnit M.transpose.det :=
      (Matrix.isUnit_iff_isUnit_det M.transpose).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hli)
    rw [Matrix.det_transpose] at hu
    exact hu.ne_zero hdet0
  rw [Fintype.linearIndependent_iff] at hnotli
  push Not at hnotli
  obtain ⟨v, hv_sum, j, hvj⟩ := hnotli
  have hMv : M.mulVec v = 0 := by
    ext i
    have := congrFun hv_sum i
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm] using this
  exact hvj (congrFun (hker v hMv) j)

end IndivDegAndTransferMatrix

/-! ## Section 2: `Observation 2.1`, `Lemma 2.2`, `Lemma 2.12–2.13`, & `p. 13–17` Repairs -/

section PreliminariesAndFixes

/-- **Observation 2.1 (`BG21`):**
Any monomial `e` of `coneSize e ≤ k` (`1 ≤ k`) and individual degree `≤ d` satisfies
`monoDeg e < k`, `e.support.card ≤ Nat.log 2 k`, and `monoDeg e ≤ min (k - 1) (d * Nat.log 2 k)`. -/
theorem observation2_1_cone_deg_support_bound {n k d : Nat} {e : Fin n →₀ Nat}
    (hk : 1 ≤ k) (hcone : coneSize e ≤ k) (hindiv : ∀ i : Fin n, e i ≤ d) :
    monoDeg e < k ∧ e.support.card ≤ Nat.log 2 k ∧
      monoDeg e ≤ min (k - 1) (d * Nat.log 2 k) := by
  have hdeg_lt : monoDeg e < k := lt_of_lt_of_le (monoDeg_add_one_le_coneSize e) hcone
  have hsup : e.support.card ≤ Nat.log 2 k :=
    (support_card_le_log2_coneSize e).trans (Nat.log_mono_right hcone)
  have hdeg_mul : monoDeg e ≤ d * Nat.log 2 k := by
    have h1 : monoDeg e = ∑ i ∈ e.support, e i := by
      unfold monoDeg
      refine (Finset.sum_subset (Finset.subset_univ e.support) fun i _ hi => ?_).symm
      exact Finsupp.notMem_support_iff.mp hi
    calc monoDeg e
        = ∑ i ∈ e.support, e i := h1
      _ ≤ ∑ _i ∈ e.support, d := Finset.sum_le_sum fun i _ => hindiv i
      _ = e.support.card * d := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ Nat.log 2 k * d := Nat.mul_le_mul_right d hsup
      _ = d * Nat.log 2 k := Nat.mul_comm _ _
  refine ⟨hdeg_lt, hsup, le_min (by omega) hdeg_mul⟩

/-- Non-strict degree-first lexicographic monomial order `a ≼ b`. -/
def degLexLE {n : Nat} (a b : Fin n →₀ Nat) : Prop :=
  a = b ∨ degLexLT a b

/-- Decidability of `degLexLE`. -/
instance instDecidableDegLexLE {n : Nat} : DecidableRel (@degLexLE n) := fun a b => by
  unfold degLexLE
  infer_instance

/-- Reflexivity of `degLexLE`. -/
theorem degLexLE_refl {n : Nat} (a : Fin n →₀ Nat) : degLexLE a a :=
  Or.inl rfl

/-- Transitivity of `degLexLE`. -/
theorem degLexLE_trans {n : Nat} {a b c : Fin n →₀ Nat}
    (hab : degLexLE a b) (hbc : degLexLE b c) : degLexLE a c := by
  rcases hab with rfl | hab
  · exact hbc
  · rcases hbc with rfl | hbc
    · exact Or.inr hab
    · exact Or.inr (degLexLT_trans hab hbc)

/-- Translation invariance of `degLexLE`. -/
theorem degLexLE_add_right {n : Nat} (c : Fin n →₀ Nat) {a b : Fin n →₀ Nat}
    (h : degLexLE a b) : degLexLE (a + c) (b + c) := by
  rcases h with rfl | hlt
  · exact Or.inl rfl
  · exact Or.inr (degLexLT_add_right c hlt)

/-- Strict compatibility of `degLexLT` and `degLexLE` under addition. -/
theorem degLexLE_add_degLexLT {n : Nat} {a₁ b₁ a₂ b₂ : Fin n →₀ Nat}
    (h1 : degLexLE a₁ b₁) (h2 : degLexLT a₂ b₂) : degLexLT (a₁ + a₂) (b₁ + b₂) := by
  rcases h1 with rfl | h1lt
  · rw [add_comm a₁ a₂, add_comm a₁ b₂]
    exact degLexLT_add_right a₁ h2
  · have hleft : degLexLT (a₁ + a₂) (b₁ + a₂) := degLexLT_add_right a₂ h1lt
    have hright : degLexLT (b₁ + a₂) (b₁ + b₂) := by
      rw [add_comm b₁ a₂, add_comm b₁ b₂]
      exact degLexLT_add_right b₁ h2
    exact degLexLT_trans hleft hright

/-- Sum monotonicity under `degLexLE` with a strict inequality at some index `j`. -/
theorem sum_degLexLT_of_pointwise {n r : Nat} {f g : Fin r → (Fin n →₀ Nat)}
    (hle : ∀ i : Fin r, degLexLE (f i) (g i))
    {j : Fin r} (hj : degLexLT (f j) (g j)) :
    degLexLT (∑ i : Fin r, f i) (∑ i : Fin r, g i) := by
  classical
  have hrest : ∀ S : Finset (Fin r),
      (∀ i ∈ S, degLexLE (f i) (g i)) →
      degLexLE (∑ i ∈ S, f i) (∑ i ∈ S, g i) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp [degLexLE_refl]
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have ha_le := hS a (Finset.mem_insert_self a s)
        have hs_le := ih fun i hi => hS i (Finset.mem_insert_of_mem hi)
        rcases ha_le with heq | halt
        · rcases hs_le with hs_eq | hslt
          · exact Or.inl (by rw [heq, hs_eq])
          · rw [heq, add_comm (g a), add_comm (g a)]
            exact Or.inr (degLexLT_add_right (g a) hslt)
        · exact Or.inr (by
            rcases hs_le with heq | hslt
            · rw [heq]; exact degLexLT_add_right (∑ i ∈ s, g i) halt
            · exact degLexLT_trans (degLexLT_add_right (∑ i ∈ s, f i) halt)
                (by rw [add_comm (g a), add_comm (g a)]; exact degLexLT_add_right (g a) hslt))
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ j),
    ← Finset.add_sum_erase Finset.univ g (Finset.mem_univ j)]
  have h1 := hrest (Finset.univ.erase j) (fun i _ => hle i)
  rw [add_comm (f j), add_comm (g j)]
  exact degLexLE_add_degLexLT h1 hj

/-- Rank of monomial `e` inside a finite set `S` under `degLexLT`. -/
noncomputable def degLexRank {n : Nat} (S : Finset (Fin n →₀ Nat)) (e : Fin n →₀ Nat) : Nat :=
  (S.filter fun b => degLexLT b e).card

/-- Inside `S`, `degLexLT` is order-equivalent to strict `<` on `degLexRank S`. -/
theorem degLexRank_lt_iff {n : Nat} {S : Finset (Fin n →₀ Nat)} {a b : Fin n →₀ Nat}
    (ha : a ∈ S) (hb : b ∈ S) :
    degLexLT a b ↔ degLexRank S a < degLexRank S b := by
  constructor
  · intro hab
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun x hx => ?_, fun heq => ?_⟩
    · rcases Finset.mem_filter.mp hx with ⟨hxS, hxa⟩
      exact Finset.mem_filter.mpr ⟨hxS, degLexLT_trans hxa hab⟩
    · have ha_mem : a ∈ S.filter (fun x => degLexLT x b) := Finset.mem_filter.mpr ⟨ha, hab⟩
      rw [← heq] at ha_mem
      exact degLexLT_irrefl a (Finset.mem_filter.mp ha_mem).2
  · intro hlt
    rcases degLexLT_trichotomy a b with hab | rfl | hba
    · exact hab
    · omega
    · have hle : degLexRank S b ≤ degLexRank S a := by
        refine Finset.card_le_card fun x hx => ?_
        rcases Finset.mem_filter.mp hx with ⟨hxS, hxb⟩
        exact Finset.mem_filter.mpr ⟨hxS, degLexLT_trans hxb hba⟩
      omega

/-- **Lemma 2.2 (`BG21`, Unique `DegLex`-Least Basis Sum):**
For every vector polynomial `f : Fin k → MvPolynomial (Fin n) F`, there exists a unique basis
`B ⊆ vecSupport f` of `coeffSpan f` such that for every other basis `C` of `coeffSpan f`
(`C ≠ B`), we have `degLexLT (∑ e ∈ B, e) (∑ e' ∈ C, e')` and
`∑ e ∈ B, monoDeg e ≤ ∑ e' ∈ C, monoDeg e'`. -/
theorem lemma2_2_unique_degLex_least_basis {F : Type*} [Field F] {n k : Nat}
    (f : Fin k → MvPolynomial (Fin n) F) :
    ∃ B : Finset (Fin n →₀ Nat),
      B ⊆ vecSupport f ∧
      IsCoeffBasis f B ∧
      ∀ C : Finset (Fin n →₀ Nat), IsCoeffBasis f C → C ≠ B →
        degLexLT (∑ e ∈ B, e) (∑ e' ∈ C, e') ∧
        ∑ e ∈ B, monoDeg e ≤ ∑ e' ∈ C, monoDeg e' := by
  classical
  let M : Finset (Fin n →₀ Nat) := vecSupport f
  let predSpan (e : Fin n →₀ Nat) : Submodule F (Fin k → F) :=
    Submodule.span F (vecCoeff f '' { b : Fin n →₀ Nat | b ∈ M ∧ degLexLT b e })
  let B : Finset (Fin n →₀ Nat) := M.filter fun e => vecCoeff f e ∉ predSpan e
  have hBM : B ⊆ M := Finset.filter_subset _ _
  have hB_span_M : ∀ e ∈ M,
      vecCoeff f e ∈ Submodule.span F (vecCoeff f '' (B : Set (Fin n →₀ Nat))) := by
    have hstr : ∀ r : Nat, ∀ e ∈ M,
        (M.filter fun b => degLexLT b e).card = r →
        vecCoeff f e ∈ Submodule.span F (vecCoeff f '' (B : Set (Fin n →₀ Nat))) := by
      intro r
      induction r using Nat.strong_induction_on with
      | h r ih =>
          intro e heM hcard
          by_cases heB : e ∈ B
          · exact Submodule.subset_span ⟨e, heB, rfl⟩
          · have hin : vecCoeff f e ∈ predSpan e := by
              by_contra hnot
              exact heB (Finset.mem_filter.mpr ⟨heM, hnot⟩)
            refine (Submodule.span_le.mpr ?_) hin
            rintro _ ⟨b, ⟨hbM, hbe⟩, rfl⟩
            have hsub : (M.filter fun c => degLexLT c b) ⊂ (M.filter fun c => degLexLT c e) := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun c hc => ?_, fun heq => ?_⟩
              · rcases Finset.mem_filter.mp hc with ⟨hcM, hcb⟩
                exact Finset.mem_filter.mpr ⟨hcM, degLexLT_trans hcb hbe⟩
              · have hb_in : b ∈ M.filter (fun c => degLexLT c e) :=
                  Finset.mem_filter.mpr ⟨hbM, hbe⟩
                rw [← heq] at hb_in
                exact degLexLT_irrefl b (Finset.mem_filter.mp hb_in).2
            have hlt : (M.filter fun c => degLexLT c b).card < r := hcard ▸ Finset.card_lt_card hsub
            exact ih _ hlt b hbM rfl
    intro e heM
    exact hstr _ e heM rfl
  have hB_span : Submodule.span F (vecCoeff f '' (B : Set (Fin n →₀ Nat))) = coeffSpan f := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨b, _, rfl⟩
      exact Submodule.subset_span ⟨b, rfl⟩
    · rw [coeffSpan_eq_span_vecSupport, Submodule.span_le]
      rintro _ ⟨e, he, rfl⟩
      exact hB_span_M e he
  have hB_li : LinearIndependent F (fun b : B => vecCoeff f b.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hnotall
    push Not at hnotall
    let S : Finset (Fin n →₀ Nat) := B.filter fun b => ∃ hb : b ∈ B, c ⟨b, hb⟩ ≠ 0
    have hS : S.Nonempty := by
      obtain ⟨b, hb⟩ := hnotall
      exact ⟨b.1, Finset.mem_filter.mpr ⟨b.2, b.2, hb⟩⟩
    obtain ⟨bMax, hbMaxS, hmax⟩ := exists_degLex_max S hS
    have hbMaxB : bMax ∈ B := (Finset.mem_filter.mp hbMaxS).1
    have hcbMax : c ⟨bMax, hbMaxB⟩ ≠ 0 := (Finset.mem_filter.mp hbMaxS).2.choose_spec
    have hcomb : vecCoeff f bMax =
        ∑ b ∈ B.attach.erase ⟨bMax, hbMaxB⟩,
          (-(c b * (c ⟨bMax, hbMaxB⟩)⁻¹)) • vecCoeff f b.1 := by
      have hsplit := Finset.add_sum_erase B.attach (fun b : B => c b • vecCoeff f b.1)
        (Finset.mem_attach B ⟨bMax, hbMaxB⟩)
      have hsum0 : ∑ b : B, c b • vecCoeff f b.1 = 0 := hc
      change ∑ b ∈ B.attach, c b • vecCoeff f b.1 = 0 at hsum0
      rw [hsum0] at hsplit
      have heq1 : c ⟨bMax, hbMaxB⟩ • vecCoeff f bMax =
          - ∑ b ∈ B.attach.erase ⟨bMax, hbMaxB⟩, c b • vecCoeff f b.1 :=
        eq_neg_of_add_eq_zero_left hsplit
      have heq2 := congrArg (fun v => (c ⟨bMax, hbMaxB⟩)⁻¹ • v) heq1
      rw [smul_smul, inv_mul_cancel₀ hcbMax, one_smul, smul_neg, Finset.smul_sum,
        ← Finset.sum_neg_distrib] at heq2
      rw [heq2]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [smul_smul, neg_smul, mul_comm]
    have hin_pred : vecCoeff f bMax ∈ predSpan bMax := by
      rw [hcomb]
      refine Submodule.sum_mem _ fun b hb => ?_
      by_cases hcb : c b = 0
      · simp [hcb]
      · have hbS : b.1 ∈ S := Finset.mem_filter.mpr ⟨b.2, b.2, hcb⟩
        have hbne : b.1 ≠ bMax := fun h => (Finset.mem_erase.mp hb).1 (Subtype.ext h)
        have hlt : degLexLT b.1 bMax := hmax b.1 hbS hbne
        have hbM : b.1 ∈ M := hBM b.2
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b.1, ⟨hbM, hlt⟩, rfl⟩)
    exact (Finset.mem_filter.mp hbMaxB).2 hin_pred
  have hBbasis : IsCoeffBasis f B := ⟨hB_li, hB_span⟩
  refine ⟨B, hBM, hBbasis, fun C hC hne => ?_⟩
  have hCM : C ⊆ M := (isCoeffBasis_card_le_and_subset hC).2
  let ℓ := B.card
  have hCcard : C.card = ℓ := by
    rw [isCoeffBasis_card_eq_finrank hC, ← isCoeffBasis_card_eq_finrank hBbasis]
  obtain ⟨eB, heB_mono⟩ := exists_sorted_equiv (degLexRank M) ℓ B rfl
  obtain ⟨eC, heC_mono⟩ := exists_sorted_equiv (degLexRank M) ℓ C hCcard
  have hB_mem_span_le : ∀ m : Fin n →₀ Nat,
      vecCoeff f m ∈ Submodule.span F
        (vecCoeff f '' { b : Fin n →₀ Nat | b ∈ B ∧ degLexLE b m }) := by
    have hstr : ∀ r : Nat, ∀ m ∈ M,
        (M.filter fun b => degLexLT b m).card = r →
        vecCoeff f m ∈ Submodule.span F
          (vecCoeff f '' { b : Fin n →₀ Nat | b ∈ B ∧ degLexLE b m }) := by
      intro r
      induction r using Nat.strong_induction_on with
      | h r ih =>
          intro m hmM hcard
          by_cases hmB : m ∈ B
          · exact Submodule.subset_span ⟨m, ⟨hmB, degLexLE_refl m⟩, rfl⟩
          · have hin : vecCoeff f m ∈ predSpan m := by
              by_contra hnot
              exact hmB (Finset.mem_filter.mpr ⟨hmM, hnot⟩)
            refine (Submodule.span_le.mpr ?_) hin
            rintro _ ⟨b, ⟨hbM, hbm⟩, rfl⟩
            have hsub : (M.filter fun c => degLexLT c b) ⊂ (M.filter fun c => degLexLT c m) := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun c hc => ?_, fun heq => ?_⟩
              · rcases Finset.mem_filter.mp hc with ⟨hcM, hcb⟩
                exact Finset.mem_filter.mpr ⟨hcM, degLexLT_trans hcb hbm⟩
              · have hb_in : b ∈ M.filter (fun c => degLexLT c m) :=
                  Finset.mem_filter.mpr ⟨hbM, hbm⟩
                rw [← heq] at hb_in
                exact degLexLT_irrefl b (Finset.mem_filter.mp hb_in).2
            have hlt : (M.filter fun c => degLexLT c b).card < r := hcard ▸ Finset.card_lt_card hsub
            refine Submodule.span_mono ?_ (ih _ hlt b hbM rfl)
            rintro _ ⟨x, ⟨hxB, hxb⟩, rfl⟩
            exact ⟨x, ⟨hxB, degLexLE_trans hxb (Or.inr hbm)⟩, rfl⟩
    intro m
    by_cases hmM : m ∈ M
    · exact hstr _ m hmM rfl
    · have h0 : vecCoeff f m = 0 := by
        by_contra hnz
        exact hmM ((mem_vecSupport_iff f m).mpr hnz)
      rw [h0]
      exact Submodule.zero_mem _
  have hle_all : ∀ a : Fin ℓ, degLexLE (eB a).1 (eC a).1 := by
    intro a
    by_contra hnot
    have hgt : degLexLT (eC a).1 (eB a).1 := by
      rcases degLexLT_trichotomy (eB a).1 (eC a).1 with h | h | h
      · exact absurd (Or.inr h) hnot
      · exact absurd (Or.inl h) hnot
      · exact h
    let prefIdx : Finset (Fin ℓ) := Finset.univ.filter fun i => i ≤ a
    let V : Submodule F (Fin k → F) :=
      Submodule.span F (Set.range fun i : prefIdx => vecCoeff f (eC i.1).1)
    have hli_V : LinearIndependent F (fun i : prefIdx => vecCoeff f (eC i.1).1) :=
      hC.1.comp (fun i : prefIdx => eC i.1) (fun i j h => Subtype.ext (eC.injective h))
    have hV_rank : prefIdx.card ≤ Module.finrank F V := by
      let v : prefIdx → V := fun i => ⟨vecCoeff f (eC i.1).1, Submodule.subset_span ⟨i, rfl⟩⟩
      have hvli : LinearIndependent F v := LinearIndependent.of_comp V.subtype hli_V
      simpa using LinearIndependent.fintype_card_le_finrank hvli
    let ltIdx : Finset (Fin ℓ) := Finset.univ.filter fun r => r < a
    let W : Submodule F (Fin k → F) :=
      Submodule.span F (Set.range fun r : ltIdx => vecCoeff f (eB r.1).1)
    have hV_le_W : V ≤ W := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨i, hi⟩, rfl⟩
      have hia : i ≤ a := (Finset.mem_filter.mp hi).2
      have hri : degLexRank M (eC i).1 ≤ degLexRank M (eC a).1 := heC_mono hia
      have hmem := hB_mem_span_le (eC i).1
      refine Submodule.span_mono ?_ hmem
      rintro _ ⟨b, ⟨hbB, hle_b⟩, rfl⟩
      let r : Fin ℓ := eB.symm ⟨b, hbB⟩
      have hrb : (eB r).1 = b := by simp [r]
      have hrb_rank : degLexRank M b ≤ degLexRank M (eC i).1 := by
        rcases hle_b with rfl | hlt_b
        · exact le_rfl
        · exact le_of_lt ((degLexRank_lt_iff (hBM hbB) (hCM (eC i).2)).mp hlt_b)
      have hr_ca : degLexRank M (eC a).1 < degLexRank M (eB a).1 :=
        (degLexRank_lt_iff (hCM (eC a).2) (hBM (eB a).2)).mp hgt
      have hr_lt : r < a := by
        by_contra hge
        push Not at hge
        have hwra : degLexRank M (eB a).1 ≤ degLexRank M (eB r).1 := heB_mono hge
        rw [hrb] at hwra
        omega
      exact ⟨⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr_lt⟩⟩, by simp [hrb]⟩
    have hW_rank : Module.finrank F W ≤ ltIdx.card := by
      calc Module.finrank F W
          ≤ (Set.range fun r : ltIdx => vecCoeff f (eB r.1).1).toFinset.card :=
            finrank_span_le_card _
        _ ≤ Fintype.card ltIdx := by rw [Set.toFinset_range]; exact Finset.card_image_le
        _ = ltIdx.card := Fintype.card_coe ltIdx
    have hcard_lt : ltIdx.card < prefIdx.card := by
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_of_lt (Finset.mem_filter.mp hi).2⟩,
        fun heq => ?_⟩
      have ha_mem : a ∈ prefIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ a, le_rfl⟩
      rw [← heq] at ha_mem
      exact lt_irrefl a (Finset.mem_filter.mp ha_mem).2
    have hmono := Submodule.finrank_mono hV_le_W
    omega
  have hdiff_ne : (Finset.univ.filter fun i : Fin ℓ => (eB i).1 ≠ (eC i).1).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ i : Fin ℓ, (eB i).1 = (eC i).1 := by
      intro i
      by_contra hne_i
      have hmem : i ∈ Finset.univ.filter (fun i : Fin ℓ => (eB i).1 ≠ (eC i).1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne_i⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty i hmem
    apply hne
    ext m
    constructor
    · intro hm
      let i := eC.symm ⟨m, hm⟩
      have hm_eq : (eC i).1 = m := by simp [i]
      rw [← hm_eq, ← hall i]
      exact (eB i).2
    · intro hm
      let i := eB.symm ⟨m, hm⟩
      have hm_eq : (eB i).1 = m := by simp [i]
      rw [← hm_eq, hall i]
      exact (eC i).2
  let j : Fin ℓ := (Finset.univ.filter fun i : Fin ℓ => (eB i).1 ≠ (eC i).1).min' hdiff_ne
  have hj_mem : j ∈ Finset.univ.filter fun i : Fin ℓ => (eB i).1 ≠ (eC i).1 :=
    Finset.min'_mem _ hdiff_ne
  have hj_ne : (eB j).1 ≠ (eC j).1 := (Finset.mem_filter.mp hj_mem).2
  have hj_strict : degLexLT (eB j).1 (eC j).1 := by
    rcases hle_all j with heq | hlt
    · exact absurd heq hj_ne
    · exact hlt
  have hsumB : (∑ e ∈ B, e) = ∑ i : Fin ℓ, (eB i).1 := by
    rw [← Finset.sum_attach B]
    exact (Equiv.sum_comp eB (fun x : B => x.1)).symm
  have hsumC : (∑ e ∈ C, e) = ∑ i : Fin ℓ, (eC i).1 := by
    rw [← Finset.sum_attach C]
    exact (Equiv.sum_comp eC (fun x : C => x.1)).symm
  have hlt_sum : degLexLT (∑ e ∈ B, e) (∑ e' ∈ C, e') := by
    rw [hsumB, hsumC]
    exact sum_degLexLT_of_pointwise hle_all hj_strict
  have hdeg_le : monoDeg (∑ e ∈ B, e) ≤ monoDeg (∑ e' ∈ C, e') :=
    monoDeg_le_of_degLexLT hlt_sum
  have hmono_sum : ∀ S : Finset (Fin n →₀ Nat), monoDeg (∑ e ∈ S, e) = ∑ e ∈ S, monoDeg e := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, monoDeg_add, ih]
  rw [hmono_sum B, hmono_sum C] at hdeg_le
  exact ⟨hlt_sum, hdeg_le⟩

/-- Total-degree truncation `hom≤k(p)` keeping all monomials of `monoDeg ≤ k`. -/
noncomputable def homTrunc {R : Type*} [CommSemiring R] {n : Nat}
    (k : Nat) (p : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  ∑ e ∈ p.support.filter (fun e => monoDeg e ≤ k), MvPolynomial.monomial e (p.coeff e)

/-- Exact coefficient characterization of `homTrunc`. -/
@[simp] theorem coeff_homTrunc {R : Type*} [CommSemiring R] {n : Nat}
    (k : Nat) (p : MvPolynomial (Fin n) R) (e : Fin n →₀ Nat) :
    (homTrunc k p).coeff e = if monoDeg e ≤ k then p.coeff e else 0 := by
  classical
  unfold homTrunc
  rw [MvPolynomial.coeff_sum]
  by_cases hmem : e ∈ p.support.filter (fun e => monoDeg e ≤ k)
  · have hdeg : monoDeg e ≤ k := (Finset.mem_filter.mp hmem).2
    rw [Finset.sum_eq_single e]
    · simp [hdeg]
    · intro b _ hne
      simp [MvPolynomial.coeff_monomial, hne]
    · intro h; exact absurd hmem h
  · have hsum0 :
        (∑ b ∈ p.support.filter (fun e => monoDeg e ≤ k),
          (MvPolynomial.monomial b (p.coeff b)).coeff e) = 0 := by
      refine Finset.sum_eq_zero fun b hb => ?_
      have hne : b ≠ e := fun h => hmem (h ▸ hb)
      simp [MvPolynomial.coeff_monomial, hne]
    rw [hsum0]
    split_ifs with hdeg
    · have hnot : e ∉ p.support := fun hs => hmem (Finset.mem_filter.mpr ⟨hs, hdeg⟩)
      exact (MvPolynomial.notMem_support_iff.mp hnot).symm
    · rfl

/-- `homTrunc` preserves addition. -/
theorem homTrunc_add {R : Type*} [CommSemiring R] {n : Nat}
    (k : Nat) (p q : MvPolynomial (Fin n) R) :
    homTrunc k (p + q) = homTrunc k p + homTrunc k q := by
  ext e
  simp only [coeff_homTrunc, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  split_ifs <;> simp

/-- `homTrunc` of `C c * p`. -/
theorem homTrunc_C_mul {R : Type*} [CommSemiring R] {n : Nat}
    (k : Nat) (c : R) (p : MvPolynomial (Fin n) R) :
    homTrunc k (MvPolynomial.C c * p) = MvPolynomial.C c * homTrunc k p := by
  ext e
  simp only [MvPolynomial.coeff_C_mul, coeff_homTrunc]
  split_ifs <;> simp

/-- `homTrunc` of a homogeneous polynomial of degree `d` equals `p` if `d ≤ k` and `0` if `k < d`. -/
theorem homTrunc_of_isHomogeneous {R : Type*} [CommSemiring R] {n : Nat}
    (k d : Nat) {p : MvPolynomial (Fin n) R} (hp : p.IsHomogeneous d) :
    homTrunc k p = if d ≤ k then p else 0 := by
  ext e
  by_cases hpe : p.coeff e = 0
  · split_ifs <;> simp [hpe]
  · have he_deg : monoDeg e = d := by
      have hm := hp hpe
      simpa [monoDeg, Finsupp.weight_apply, Finsupp.sum_fintype] using hm
    simp only [coeff_homTrunc, he_deg]
    split_ifs <;> simp

/-- Any monomial with `monoDeg e ≤ k` and `p.coeff e ≠ 0` witnesses `homTrunc k p ≠ 0`. -/
theorem homTrunc_ne_zero_of_coeff_ne_zero {R : Type*} [CommSemiring R] {n : Nat}
    (k : Nat) {p : MvPolynomial (Fin n) R} {e : Fin n →₀ Nat}
    (hdeg : monoDeg e ≤ k) (hc : p.coeff e ≠ 0) :
    homTrunc k p ≠ 0 := by
  intro h0
  have hce := congrArg (fun q : MvPolynomial (Fin n) R => q.coeff e) h0
  simp [hdeg, hc] at hce

/-- If `homTrunc k p ≠ 0`, there exists `e` with `monoDeg e ≤ k` and `p.coeff e ≠ 0`. -/
theorem homTrunc_ne_zero_implies_exists_coeff {R : Type*} [CommSemiring R] {n : Nat}
    {k : Nat} {p : MvPolynomial (Fin n) R} (hp : homTrunc k p ≠ 0) :
    ∃ e : Fin n →₀ Nat, monoDeg e ≤ k ∧ p.coeff e ≠ 0 := by
  classical
  have hne : (homTrunc k p).support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  obtain ⟨e, he⟩ := hne
  have hce : (homTrunc k p).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
  rw [coeff_homTrunc] at hce
  split_ifs at hce with hdeg
  · exact ⟨e, hdeg, hce⟩
  · exact absurd rfl hce

/-- If each `L i` is a homogeneous linear form (`IsHomogeneous 1`), then `homTrunc k` commutes
with `MvPolynomial.aeval L`. -/
theorem homTrunc_aeval_linear {R : Type*} [CommSemiring R] {n m : Nat}
    (k : Nat) (L : Fin n → MvPolynomial (Fin m) R)
    (hL : ∀ i : Fin n, (L i).IsHomogeneous 1) (p : MvPolynomial (Fin n) R) :
    homTrunc k (MvPolynomial.aeval L p) = MvPolynomial.aeval L (homTrunc k p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
      rw [map_add, homTrunc_add, homTrunc_add, map_add, hp, hq]
  | monomial e c =>
      have hhom_prod : (∏ i ∈ e.support, (L i) ^ (e i)).IsHomogeneous (monoDeg e) := by
        have hsub : ∀ S : Finset (Fin n),
            (∏ i ∈ S, (L i) ^ (e i)).IsHomogeneous (∑ i ∈ S, e i) := by
          intro S
          induction S using Finset.induction_on with
          | empty => simpa using MvPolynomial.isHomogeneous_one (Fin m) R
          | insert a s ha ih =>
              rw [Finset.prod_insert ha, Finset.sum_insert ha]
              have hpow : ((L a) ^ (e a)).IsHomogeneous (e a) := by
                simpa using (hL a).pow (e a)
              exact hpow.mul ih
        have hsum_eq : (∑ i ∈ e.support, e i) = monoDeg e := by
          unfold monoDeg
          refine Finset.sum_subset (Finset.subset_univ e.support) fun i _ hi => ?_
          exact Finsupp.notMem_support_iff.mp hi
        rw [← hsum_eq]
        exact hsub e.support
      have hhom_lhs : (MvPolynomial.aeval L (MvPolynomial.monomial e c)).IsHomogeneous (monoDeg e) := by
        rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
        exact hhom_prod.C_mul c
      rw [homTrunc_of_isHomogeneous k (monoDeg e) hhom_lhs]
      have hhom_m : (MvPolynomial.monomial e c).IsHomogeneous (monoDeg e) := by
        intro d' hd'
        rw [MvPolynomial.coeff_monomial] at hd'
        split_ifs at hd' with hde
        · subst hde
          simp [monoDeg, Finsupp.weight_apply, Finsupp.sum_fintype]
        · exact absurd rfl hd'
      rw [homTrunc_of_isHomogeneous k (monoDeg e) hhom_m]
      split_ifs <;> simp

/-- Algebraic independence of a family of polynomials `g : σ → MvPolynomial τ F` over `F`:
the evaluation homomorphism `MvPolynomial.aeval g` is injective. -/
def IsAlgIndependent {F σ τ : Type*} [Field F] (g : σ → MvPolynomial τ F) : Prop :=
  Function.Injective (MvPolynomial.aeval g : MvPolynomial σ F →ₐ[F] MvPolynomial τ F)

/-- `IsAlgIndependent g` holds iff every nonzero `Q : MvPolynomial σ F` satisfies
`MvPolynomial.aeval g Q ≠ 0`. -/
theorem isAlgIndependent_iff {F σ τ : Type*} [Field F] (g : σ → MvPolynomial τ F) :
    IsAlgIndependent g ↔ ∀ Q : MvPolynomial σ F, Q ≠ 0 → MvPolynomial.aeval g Q ≠ 0 := by
  unfold IsAlgIndependent
  constructor
  · intro h Q hQ hz
    have h0 : MvPolynomial.aeval g Q = MvPolynomial.aeval g (0 : MvPolynomial σ F) := by
      rw [hz, map_zero]
    exact hQ (h h0)
  · intro h P Q hpq
    by_contra hne
    have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
    have hz : MvPolynomial.aeval g (P - Q) = 0 := by
      rw [map_sub, hpq, sub_self]
    exact h (P - Q) hsub hz

/-- Any subset / injective reindexing of algebraically independent polynomials remains algebraically
independent. -/
theorem IsAlgIndependent.comp_inj {F α σ τ : Type*} [Field F]
    {g : σ → MvPolynomial τ F} (hg : IsAlgIndependent g)
    {ι : α → σ} (hι : Function.Injective ι) :
    IsAlgIndependent (g ∘ ι) := by
  rw [isAlgIndependent_iff]
  intro Q hQ hz
  have hQ' : MvPolynomial.rename ι Q ≠ 0 := fun h0 =>
    hQ (MvPolynomial.rename_injective ι hι (by simpa using h0))
  have hcomp : MvPolynomial.aeval g (MvPolynomial.rename ι Q) = MvPolynomial.aeval (g ∘ ι) Q := by
    have heq : (MvPolynomial.aeval g).toRingHom.comp (MvPolynomial.rename ι).toRingHom =
        (MvPolynomial.aeval (R := F) (fun a => g (ι a))).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro i; simp
    exact DFunLike.congr_fun heq Q
  rw [← hcomp] at hz
  exact (isAlgIndependent_iff g).mp hg _ hQ' hz

/-- Under `IsAlgIndependent g`, `MvPolynomial.aeval g P ≠ 0` whenever `P ≠ 0`. -/
theorem IsAlgIndependent.eval_ne_zero {F σ τ : Type*} [Field F]
    {g : σ → MvPolynomial τ F} (hg : IsAlgIndependent g)
    {P : MvPolynomial σ F} (hP : P ≠ 0) :
    MvPolynomial.aeval g P ≠ 0 :=
  (isAlgIndependent_iff g).mp hg P hP

/-- **Lemma 2.13 (`BG21`, Affine & Linear Form Generalization):**
Any tuple of affine linear forms `i ↦ ∑ j, C (A i j) * X j + C (b i)` whose linear coefficient
matrix `A : Matrix (Fin r) (Fin m) F` has linearly independent rows is algebraically independent
over `F`. -/
theorem lemma2_13_affineForms_algIndep {F : Type*} [Field F] {r m : Nat}
    (A : Matrix (Fin r) (Fin m) F) (hli : LinearIndependent F (fun i : Fin r => A i))
    (b : Fin r → F) :
    IsAlgIndependent (fun i : Fin r =>
      ∑ j : Fin m, MvPolynomial.C (A i j) * MvPolynomial.X j + MvPolynomial.C (b i)) := by
  classical
  obtain ⟨col, hcol_det⟩ := exists_full_rank_col_submatrix A hli
  let Msub : Matrix (Fin r) (Fin r) F := A.submatrix id col
  have hcol_inj : Function.Injective col := by
    intro u₁ u₂ heq
    by_contra hne
    have hdet0 : Msub.det = 0 := by
      refine Matrix.det_zero_of_column_eq hne ?_
      intro i
      simp [Msub, heq]
    exact hcol_det hdet0
  let invLin : Fin m → MvPolynomial (Fin r) F := fun j =>
    if h : ∃ u : Fin r, col u = j then
      let u := Classical.choose h
      ∑ v : Fin r, MvPolynomial.C (Msub⁻¹ u v) * (MvPolynomial.X v - MvPolynomial.C (b v))
    else 0
  let g : Fin r → MvPolynomial (Fin m) F := fun i =>
    ∑ j : Fin m, MvPolynomial.C (A i j) * MvPolynomial.X j + MvPolynomial.C (b i)
  have hleft_inv : ∀ i : Fin r, MvPolynomial.aeval invLin (g i) = MvPolynomial.X i := by
    intro i
    simp only [g, map_add, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.aeval_X]
    have hsum_col :
        (∑ j : Fin m, MvPolynomial.C (A i j) * invLin j) =
        ∑ u : Fin r, MvPolynomial.C (Msub i u) *
          ∑ v : Fin r, MvPolynomial.C (Msub⁻¹ u v) * (MvPolynomial.X v - MvPolynomial.C (b v)) := by
      have hfilt :
          (∑ j : Fin m, MvPolynomial.C (A i j) * invLin j) =
          ∑ j ∈ Finset.univ.image col, MvPolynomial.C (A i j) * invLin j := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnot => ?_
        have hno : ¬ ∃ u : Fin r, col u = j := fun ⟨u, hu⟩ =>
          hnot (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hu⟩)
        simp [invLin, hno]
      rw [hfilt, Finset.sum_image (fun u₁ _ u₂ _ h => hcol_inj h)]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hex : ∃ u' : Fin r, col u' = col u := ⟨u, rfl⟩
      have hch : Classical.choose hex = u := hcol_inj (Classical.choose_spec hex)
      simp [invLin, hex, hch, Msub]
    rw [hsum_col]
    have hswap :
        (∑ u : Fin r, MvPolynomial.C (Msub i u) *
          ∑ v : Fin r, MvPolynomial.C (Msub⁻¹ u v) * (MvPolynomial.X v - MvPolynomial.C (b v))) =
        ∑ v : Fin r, MvPolynomial.C ((Msub * Msub⁻¹) i v) *
          (MvPolynomial.X v - MvPolynomial.C (b v)) := by
      have h1 : ∀ u : Fin r,
          MvPolynomial.C (Msub i u) *
            (∑ v : Fin r, MvPolynomial.C (Msub⁻¹ u v) * (MvPolynomial.X v - MvPolynomial.C (b v))) =
          ∑ v : Fin r, (MvPolynomial.C (Msub i u * Msub⁻¹ u v)) *
            (MvPolynomial.X v - MvPolynomial.C (b v)) := by
        intro u
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [map_mul, mul_assoc]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.sum_mul, ← map_sum, Matrix.mul_apply]
    rw [hswap]
    have hunit : IsUnit Msub.det := isUnit_iff_ne_zero.mpr hcol_det
    rw [Matrix.mul_nonsing_inv Msub hunit]
    rw [Finset.sum_eq_single i]
    · simp
    · intro v _ hne
      simp [Matrix.one_apply_ne hne.symm]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [isAlgIndependent_iff]
  intro Q hQ hz
  have hcomp : MvPolynomial.aeval invLin (MvPolynomial.aeval g Q) = Q := by
    have heq : (MvPolynomial.aeval invLin).toRingHom.comp (MvPolynomial.aeval g).toRingHom =
        RingHom.id (MvPolynomial (Fin r) F) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro i; simp [hleft_inv i]
    exact DFunLike.congr_fun heq Q
  rw [hz, map_zero] at hcomp
  exact hQ hcomp.symm

/-- **Lemma 2.13 (`BG21`, Pure Linear Forms):**
Any tuple of linearly independent linear forms `i ↦ ∑ j, C (A i j) * X j` is algebraically
independent over `F`. -/
theorem lemma2_13_linearForms_algIndep {F : Type*} [Field F] {r m : Nat}
    (A : Matrix (Fin r) (Fin m) F) (hli : LinearIndependent F (fun i : Fin r => A i)) :
    IsAlgIndependent (fun i : Fin r => ∑ j : Fin m, MvPolynomial.C (A i j) * MvPolynomial.X j) := by
  simpa using lemma2_13_affineForms_algIndep A hli 0

/-- Lifting `IsAlgIndependent` of invertible linear forms over `F` to any extension field `K`. -/
theorem lemma2_13_linearForms_algIndep_map {F K : Type*} [Field F] [Field K] {n : Nat}
    (ι : F →+* K) (A : Matrix (Fin n) (Fin n) F) (hdet : A.det ≠ 0) :
    IsAlgIndependent (fun i : Fin n =>
      ∑ j : Fin n, MvPolynomial.C (ι (A i j)) * MvPolynomial.X j) := by
  let A_K : Matrix (Fin n) (Fin n) K := A.map ι
  have hdet_K : A_K.det ≠ 0 := by
    have hm : A_K.det = ι A.det := by
      change (ι.mapMatrix A).det = ι A.det
      exact (RingHom.map_det ι A).symm
    rw [hm]
    exact fun hz => hdet (ι.injective (hz.trans (map_zero ι).symm))
  have hli_K : LinearIndependent K (fun i : Fin n => A_K i) :=
    Matrix.linearIndependent_rows_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det A_K).mpr (isUnit_iff_ne_zero.mpr hdet_K))
  exact lemma2_13_linearForms_algIndep A_K hli_K

/-- Left embedding `Fin k₁ ⊕ Fin k₁ ↪ Fin (k₁ + k₂) ⊕ Fin (k₁ + k₂)` for `SV` splitting. -/
def svSplitEmbLeft (k₁ k₂ : Nat) :
    Fin k₁ ⊕ Fin k₁ → Fin (k₁ + k₂) ⊕ Fin (k₁ + k₂)
  | Sum.inl j => Sum.inl (Fin.castAdd k₂ j)
  | Sum.inr j => Sum.inr (Fin.castAdd k₂ j)

/-- Right embedding `Fin k₂ ⊕ Fin k₂ ↪ Fin (k₁ + k₂) ⊕ Fin (k₁ + k₂)` for `SV` splitting. -/
def svSplitEmbRight (k₁ k₂ : Nat) :
    Fin k₂ ⊕ Fin k₂ → Fin (k₁ + k₂) ⊕ Fin (k₁ + k₂)
  | Sum.inl j => Sum.inl (Fin.natAdd k₁ j)
  | Sum.inr j => Sum.inr (Fin.natAdd k₁ j)

/-- Injectivity of `svSplitEmbLeft`. -/
theorem svSplitEmbLeft_injective (k₁ k₂ : Nat) : Function.Injective (svSplitEmbLeft k₁ k₂) := by
  intro a b h
  cases a with
  | inl x => cases b with
    | inl y => exact congrArg Sum.inl (Fin.ext (by
        have h' := congrArg Fin.val (Sum.inl.inj h)
        simpa [svSplitEmbLeft] using h'))
    | inr y => cases h
  | inr x => cases b with
    | inl y => cases h
    | inr y => exact congrArg Sum.inr (Fin.ext (by
        have h' := congrArg Fin.val (Sum.inr.inj h)
        simpa [svSplitEmbLeft] using h'))

/-- Injectivity of `svSplitEmbRight`. -/
theorem svSplitEmbRight_injective (k₁ k₂ : Nat) : Function.Injective (svSplitEmbRight k₁ k₂) := by
  intro a b h
  cases a with
  | inl x => cases b with
    | inl y => exact congrArg Sum.inl (Fin.ext (by
        have h' := congrArg Fin.val (Sum.inl.inj h)
        simp only [Fin.val_natAdd] at h'
        omega))
    | inr y => cases h
  | inr x => cases b with
    | inl y => cases h
    | inr y => exact congrArg Sum.inr (Fin.ext (by
        have h' := congrArg Fin.val (Sum.inr.inj h)
        simp only [Fin.val_natAdd] at h'
        omega))

/-- Additive splitting of `svGenPoly`: `SV_{k₁ + k₂}` equals the disjoint variable sum of
`SV_{k₁}` and `SV_{k₂}`. -/
theorem svGenPoly_add {F : Type*} [Field F] {n : Nat}
    (k₁ k₂ : Nat) (α : Fin n ↪ F) (i : Fin n) :
    svGenPoly (k₁ + k₂) α i =
      MvPolynomial.rename (svSplitEmbLeft k₁ k₂) (svGenPoly k₁ α i) +
        MvPolynomial.rename (svSplitEmbRight k₁ k₂) (svGenPoly k₂ α i) := by
  unfold svGenPoly
  rw [Fin.sum_univ_add, map_sum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, MvPolynomial.rename_X]
    congr 1
    induction svLagrange α i using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial m c =>
        simp [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, svSplitEmbLeft]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, MvPolynomial.rename_X]
    congr 1
    induction svLagrange α i using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial m c =>
        simp [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, svSplitEmbRight]

/-- Shift of polynomial `f` by an arbitrary tuple `g : Fin n → S` over `ι : F →+* S`. -/
noncomputable def shiftMap {F S : Type*} [CommRing F] [CommRing S] {n : Nat}
    (ι : F →+* S) (g : Fin n → S) (f : MvPolynomial (Fin n) F) : MvPolynomial (Fin n) S :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp ι)
    (fun i : Fin n => MvPolynomial.X i + MvPolynomial.C (g i)) f

/-- `shiftMap` on constants `C c`. -/
@[simp] theorem shiftMap_C {F S : Type*} [CommRing F] [CommRing S] {n : Nat}
    (ι : F →+* S) (g : Fin n → S) (c : F) :
    shiftMap ι g (MvPolynomial.C c) = MvPolynomial.C (ι c) := by
  simp [shiftMap]

/-- `shiftMap` on variables `X i`. -/
@[simp] theorem shiftMap_X {F S : Type*} [CommRing F] [CommRing S] {n : Nat}
    (ι : F →+* S) (g : Fin n → S) (i : Fin n) :
    shiftMap ι g (MvPolynomial.X i) = MvPolynomial.X i + MvPolynomial.C (g i) := by
  simp [shiftMap]

/-- `shiftMap` preserves multiplication. -/
@[simp] theorem shiftMap_mul {F S : Type*} [CommRing F] [CommRing S] {n : Nat}
    (ι : F →+* S) (g : Fin n → S) (p q : MvPolynomial (Fin n) F) :
    shiftMap ι g (p * q) = shiftMap ι g p * shiftMap ι g q := by
  unfold shiftMap; exact map_mul _ p q

/-- `shiftMap` preserves finite sums. -/
theorem shiftMap_sum {F S α : Type*} [CommRing F] [CommRing S] {n : Nat}
    (ι : F →+* S) (g : Fin n → S) (s : Finset α) (f : α → MvPolynomial (Fin n) F) :
    shiftMap ι g (∑ a ∈ s, f a) = ∑ a ∈ s, shiftMap ι g (f a) := by
  unfold shiftMap; exact map_sum _ f s

/-- Mapping a ring homomorphism `φ : S →+* T` over `shiftMap` maps the base hom and shift tuple. -/
theorem map_shiftMap {F S T : Type*} [CommRing F] [CommRing S] [CommRing T] {n : Nat}
    (ι : F →+* S) (φ : S →+* T) (g : Fin n → S) (f : MvPolynomial (Fin n) F) :
    MvPolynomial.map φ (shiftMap ι g f) = shiftMap (φ.comp ι) (fun i => φ (g i)) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [shiftMap, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp => simp only [shiftMap, map_mul, MvPolynomial.eval₂Hom_X'] at hp ⊢; rw [hp]; simp

/-- Composing `SV_{k₁ + k₂}` with `f` equals evaluating `shiftMap C (svGenPoly k₁ α) f` at
`svGenPoly k₂ α` across disjoint blocks. -/
theorem evalSV_add_eq_shift_evalSV {F : Type*} [Field F] {n : Nat}
    (k₁ k₂ : Nat) (α : Fin n ↪ F) (f : MvPolynomial (Fin n) F) :
    evalSV (k₁ + k₂) α f =
      MvPolynomial.eval₂Hom (MvPolynomial.rename (svSplitEmbLeft k₁ k₂)).toRingHom
        (fun i => MvPolynomial.rename (svSplitEmbRight k₁ k₂) (svGenPoly k₂ α i))
        (shiftMap MvPolynomial.C (svGenPoly k₁ α) f) := by
  let Lhs : MvPolynomial (Fin n) F →+* MvPolynomial (Fin (k₁ + k₂) ⊕ Fin (k₁ + k₂)) F :=
    (MvPolynomial.aeval (svGenPoly (k₁ + k₂) α)).toRingHom
  let Rhs : MvPolynomial (Fin n) F →+* MvPolynomial (Fin (k₁ + k₂) ⊕ Fin (k₁ + k₂)) F :=
    (MvPolynomial.eval₂Hom (MvPolynomial.rename (svSplitEmbLeft k₁ k₂)).toRingHom
      (fun i => MvPolynomial.rename (svSplitEmbRight k₁ k₂) (svGenPoly k₂ α i))).comp
      (MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
        (fun i => MvPolynomial.X i + MvPolynomial.C (svGenPoly k₁ α i)))
  have heq : Lhs = Rhs := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [Lhs, Rhs]
    · intro i
      simp only [Lhs, Rhs, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X, MvPolynomial.eval₂Hom_X', map_add, MvPolynomial.eval₂Hom_C]
      rw [svGenPoly_add k₁ k₂ α i]
      exact add_comm _ _
  exact DFunLike.congr_fun heq f

/-- Opaque-coefficient-ring core for `lemma2_12_sv_nonzero_over_ring`. -/
private theorem eval₂Hom_support_subset_ne_zero {R₁ : Type*} [CommRing R₁] {n k₂ r : Nat}
    {P : MvPolynomial (Fin n) R₁} {e : Fin n →₀ Nat}
    (hr : r ≤ k₂) (hce : P.coeff e ≠ 0)
    (eSup : Fin r ≃ e.support) (idx : Fin r ↪ Fin n)
    (hidx_eq : ∀ t : Fin r, idx t = (eSup t).1)
    (tgt : Fin n → MvPolynomial (Fin k₂) R₁)
    (htgt_idx : ∀ t : Fin r, tgt (idx t) = MvPolynomial.X ⟨t.val, lt_of_lt_of_le t.isLt hr⟩)
    (htgt_zero : ∀ i : Fin n, i ∉ e.support → tgt i = 0) :
    MvPolynomial.eval₂Hom (MvPolynomial.C : R₁ →+* MvPolynomial (Fin k₂) R₁) tgt P ≠ 0 := by
  classical
  intro h0
  let e' : Fin k₂ →₀ Nat := Finsupp.equivFunOnFinite.symm fun j : Fin k₂ =>
    if hj : j.val < r then e (idx ⟨j.val, hj⟩) else 0
  have hcoeff_e' : (MvPolynomial.eval₂Hom MvPolynomial.C tgt P).coeff e' = P.coeff e := by
    conv_lhs => rw [MvPolynomial.as_sum P, map_sum, MvPolynomial.coeff_sum]
    have hterm_μ : ∀ μ ∈ P.support,
        (MvPolynomial.eval₂Hom MvPolynomial.C tgt (MvPolynomial.monomial μ (P.coeff μ))).coeff e' =
          if μ = e then P.coeff e else 0 := by
      intro μ _
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C, Finsupp.prod, map_prod,
        MvPolynomial.coeff_C_mul]
      simp only [map_pow, MvPolynomial.eval₂Hom_X']
      by_cases hsub : μ.support ⊆ e.support
      · have hprod_eq : (∏ i ∈ μ.support, tgt i ^ μ i) =
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j : Fin k₂ =>
              if hj : j.val < r then μ (idx ⟨j.val, hj⟩) else 0) (1 : R₁) := by
          have hsub_prod : (∏ i ∈ μ.support, tgt i ^ μ i) = ∏ i ∈ e.support, tgt i ^ μ i := by
            refine Finset.prod_subset hsub fun i _ hi => ?_
            simp [Finsupp.notMem_support_iff.mp hi]
          have he_prod : (∏ i ∈ e.support, tgt i ^ μ i) =
              ∏ t : Fin r, tgt (idx t) ^ μ (idx t) := by
            rw [← Finset.prod_coe_sort e.support]
            rw [← Equiv.prod_comp eSup (fun x : e.support => tgt x.1 ^ μ x.1)]
            refine Finset.prod_congr rfl fun t _ => ?_
            rw [hidx_eq t]
          have hmono_prod : ∀ (s : Finset (Fin r)) (f : Fin r → (Fin k₂ →₀ Nat)),
              (∏ t ∈ s, MvPolynomial.monomial (f t) (1 : R₁)) =
                MvPolynomial.monomial (∑ t ∈ s, f t) (1 : R₁) := by
            intro s f
            induction s using Finset.induction_on with
            | empty => simp [MvPolynomial.monomial_zero']
            | insert a s ha ih =>
                rw [Finset.prod_insert ha, ih, MvPolynomial.monomial_mul_monomial,
                  Finset.sum_insert ha, mul_one]
          have hexp_eq :
              (∑ t : Fin r,
                Finsupp.single (⟨t.val, lt_of_lt_of_le t.isLt hr⟩ : Fin k₂) (μ (idx t))) =
              Finsupp.equivFunOnFinite.symm fun j : Fin k₂ =>
                if hj : j.val < r then μ (idx ⟨j.val, hj⟩) else 0 := by
            ext j
            rw [Finsupp.finsetSum_apply]
            change (∑ t : Fin r,
                Finsupp.single (⟨t.val, lt_of_lt_of_le t.isLt hr⟩ : Fin k₂) (μ (idx t)) j) =
              if hj : j.val < r then μ (idx ⟨j.val, hj⟩) else 0
            by_cases hj : j.val < r
            · simp only [hj, ↓reduceDIte]
              rw [Finset.sum_eq_single ⟨j.val, hj⟩]
              · simp
              · intro t _ hne
                have hne' : (⟨t.val, lt_of_lt_of_le t.isLt hr⟩ : Fin k₂) ≠ j := by
                  intro h
                  have hv : (t : Nat) = j.val := @congrArg (Fin k₂) Nat _ _ Fin.val h
                  exact hne (Fin.ext hv)
                simp [Finsupp.single_eq_of_ne hne'.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
            · simp only [hj, ↓reduceDIte]
              refine Finset.sum_eq_zero fun t _ => ?_
              have hne' : (⟨t.val, lt_of_lt_of_le t.isLt hr⟩ : Fin k₂) ≠ j := by
                intro h
                have hv : (t : Nat) = j.val := @congrArg (Fin k₂) Nat _ _ Fin.val h
                exact hj (hv ▸ t.isLt)
              simp [Finsupp.single_eq_of_ne hne'.symm]
          rw [hsub_prod, he_prod]
          have hpow : (∏ t : Fin r, tgt (idx t) ^ μ (idx t)) =
              ∏ t : Fin r, MvPolynomial.monomial
                (Finsupp.single (⟨t.val, lt_of_lt_of_le t.isLt hr⟩ : Fin k₂) (μ (idx t))) (1 : R₁) := by
            refine Finset.prod_congr rfl fun t _ => ?_
            rw [htgt_idx t, MvPolynomial.X_pow_eq_monomial]
          rw [hpow, hmono_prod, hexp_eq]
        rw [hprod_eq, MvPolynomial.coeff_monomial]
        by_cases hμe : μ = e
        · subst hμe
          simp [e']
        · have hne_exp :
              (Finsupp.equivFunOnFinite.symm fun j : Fin k₂ =>
                if hj : j.val < r then μ (idx ⟨j.val, hj⟩) else 0) ≠ e' := by
            intro heq
            apply hμe
            ext i
            by_cases hi : i ∈ e.support
            · let t := eSup.symm ⟨i, hi⟩
              have ht_lt : t.val < r := t.isLt
              let j : Fin k₂ := ⟨t.val, lt_of_lt_of_le ht_lt hr⟩
              have hval := DFunLike.congr_fun heq j
              change (if hj : j.val < r then μ (idx ⟨j.val, hj⟩) else 0) =
                  if hj : j.val < r then e (idx ⟨j.val, hj⟩) else 0 at hval
              simp only [j, ht_lt, ↓reduceDIte] at hval
              have hidx : idx ⟨t.val, ht_lt⟩ = i := by rw [hidx_eq]; simp [t]
              simpa [hidx] using hval
            · have hiμ : i ∉ μ.support := fun hm => hi (hsub hm)
              rw [Finsupp.notMem_support_iff.mp hi, Finsupp.notMem_support_iff.mp hiμ]
          simp [hne_exp, hμe]
      · have hex : ∃ i ∈ μ.support, i ∉ e.support := by
          by_contra hall
          push Not at hall
          exact hsub hall
        obtain ⟨i₀, hi₀μ, hi₀e⟩ := hex
        have htgt0 : tgt i₀ = 0 := htgt_zero i₀ hi₀e
        have hpos : 0 < μ i₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi₀μ)
        have hpow0 : tgt i₀ ^ μ i₀ = 0 := by rw [htgt0, zero_pow (Nat.ne_of_gt hpos)]
        have hprod0 : (∏ i ∈ μ.support, tgt i ^ μ i) = 0 :=
          Finset.prod_eq_zero hi₀μ hpow0
        have hne_μe : μ ≠ e := fun h => hi₀e (h ▸ hi₀μ)
        simp [hprod0, hne_μe]
    rw [Finset.sum_congr rfl hterm_μ, Finset.sum_ite_eq' P.support e (fun _ => P.coeff e)]
    have he_mem : e ∈ P.support := MvPolynomial.mem_support_iff.mpr hce
    simp [he_mem]
  rw [h0] at hcoeff_e'
  have hz0 : (0 : MvPolynomial (Fin k₂) R₁).coeff e' = 0 := rfl
  rw [hz0] at hcoeff_e'
  exact hce hcoeff_e'.symm

/-- **Lemma 2.12 (`BG21`, Relative over `R₁ = F[s₁, t₁]`):**
If `P : MvPolynomial (Fin n) (MvPolynomial (Fin k₁ ⊕ Fin k₁) F)` has a nonzero coefficient at
monomial `e` with `e.support.card ≤ k₂`, then evaluating `P` on `svGenPoly k₂ α` (lifted via
`svSplitEmbRight` and `svSplitEmbLeft`) yields a nonzero polynomial in `R₁₂`. -/
theorem lemma2_12_sv_nonzero_over_ring {F : Type*} [Field F] {n : Nat}
    (k₁ k₂ : Nat) (α : Fin n ↪ F)
    {P : MvPolynomial (Fin n) (MvPolynomial (Fin k₁ ⊕ Fin k₁) F)}
    {e : Fin n →₀ Nat} (he_sup : e.support.card ≤ k₂) (hce : P.coeff e ≠ 0) :
    MvPolynomial.eval₂Hom (MvPolynomial.rename (svSplitEmbLeft k₁ k₂)).toRingHom
      (fun i => MvPolynomial.rename (svSplitEmbRight k₁ k₂) (svGenPoly k₂ α i)) P ≠ 0 := by
  classical
  let r := e.support.card
  let eSup : Fin r ≃ e.support := (Fintype.equivFinOfCardEq (Fintype.card_coe e.support)).symm
  let idx : Fin r ↪ Fin n := ⟨fun t => (eSup t).1, fun a b h => eSup.injective (Subtype.ext h)⟩
  let R₁ := MvPolynomial (Fin k₁ ⊕ Fin k₁) F
  let T := MvPolynomial (Fin k₂) R₁
  let varMap : Fin (k₁ + k₂) ⊕ Fin (k₁ + k₂) → T := fun u =>
    match u with
    | Sum.inl j =>
        if h : j.val < k₁ then MvPolynomial.C (MvPolynomial.X (Sum.inl ⟨j.val, h⟩))
        else
          let j₂ := j.val - k₁
          if hj : j₂ < r then MvPolynomial.C (MvPolynomial.C (α (idx ⟨j₂, hj⟩)))
          else 0
    | Sum.inr j =>
        if h : j.val < k₁ then MvPolynomial.C (MvPolynomial.X (Sum.inr ⟨j.val, h⟩))
        else
          let j₂ := j.val - k₁
          if hj : j₂ < r then MvPolynomial.X ⟨j₂, lt_of_lt_of_le hj he_sup⟩
          else 0
  let φ : MvPolynomial (Fin (k₁ + k₂) ⊕ Fin (k₁ + k₂)) F →+* T :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C) varMap
  have hφ_left : ∀ c : R₁, φ (MvPolynomial.rename (svSplitEmbLeft k₁ k₂) c) = MvPolynomial.C c := by
    intro c
    induction c using MvPolynomial.induction_on with
    | C a =>
        simp only [MvPolynomial.rename_C, φ, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
    | mul_X p u hp =>
        rw [map_mul, map_mul, hp, map_mul]
        congr 1
        cases u with
        | inl j =>
            simp only [svSplitEmbLeft, MvPolynomial.rename_X, φ, MvPolynomial.eval₂Hom_X',
              varMap, Fin.val_castAdd, j.isLt, ↓reduceDIte]
        | inr j =>
            simp only [svSplitEmbLeft, MvPolynomial.rename_X, φ, MvPolynomial.eval₂Hom_X',
              varMap, Fin.val_castAdd, j.isLt, ↓reduceDIte]
  let tgt : Fin n → T := fun i =>
    if h : ∃ t : Fin r, idx t = i then
      MvPolynomial.X ⟨(Classical.choose h).val, lt_of_lt_of_le (Classical.choose h).isLt he_sup⟩
    else 0
  have hφ_right : ∀ i : Fin n,
      φ (MvPolynomial.rename (svSplitEmbRight k₁ k₂) (svGenPoly k₂ α i)) = tgt i := by
    intro i
    dsimp only [tgt]
    unfold svGenPoly
    rw [map_sum, map_sum]
    have hterm : ∀ j : Fin k₂,
        φ (MvPolynomial.rename (svSplitEmbRight k₁ k₂)
          (Polynomial.aeval (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin k₂ ⊕ Fin k₂) F)
            (svLagrange α i) * MvPolynomial.X (Sum.inr j))) =
        if hj : j.val < r then
          MvPolynomial.C (MvPolynomial.C ((svLagrange α i).eval (α (idx ⟨j.val, hj⟩)))) *
            MvPolynomial.X ⟨j.val, j.isLt⟩
        else 0 := by
      intro j
      rw [map_mul, map_mul]
      have hinr :
          φ (MvPolynomial.rename (svSplitEmbRight k₁ k₂)
            (MvPolynomial.X (Sum.inr j) : MvPolynomial (Fin k₂ ⊕ Fin k₂) F)) =
          if hj : j.val < r then MvPolynomial.X ⟨j.val, j.isLt⟩ else 0 := by
        simp only [svSplitEmbRight, MvPolynomial.rename_X, φ, MvPolynomial.eval₂Hom_X', varMap,
          Fin.val_natAdd]
        have hnot : ¬ k₁ + j.val < k₁ := by omega
        have hsub : k₁ + j.val - k₁ = j.val := by omega
        simp only [hnot, ↓reduceDIte, hsub]
      by_cases hj : j.val < r
      · simp only [hj, ↓reduceDIte] at hinr ⊢
        rw [hinr]
        congr 1
        have hinl :
            φ (MvPolynomial.rename (svSplitEmbRight k₁ k₂)
              (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin k₂ ⊕ Fin k₂) F)) =
            MvPolynomial.C (MvPolynomial.C (α (idx ⟨j.val, hj⟩))) := by
          simp only [svSplitEmbRight, MvPolynomial.rename_X, φ, MvPolynomial.eval₂Hom_X', varMap,
            Fin.val_natAdd]
          have hnot : ¬ k₁ + j.val < k₁ := by omega
          have hsub : k₁ + j.val - k₁ = j.val := by omega
          simp only [hnot, ↓reduceDIte, hsub, hj]
        induction svLagrange α i using Polynomial.induction_on' with
        | add p q hp hq =>
            rw [Polynomial.aeval_add, map_add, map_add, Polynomial.eval_add,
              map_add, map_add, hp, hq]
        | monomial m c =>
            simp only [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
              Polynomial.eval_monomial, map_mul, map_pow, MvPolynomial.rename_C,
              MvPolynomial.eval₂Hom_C, RingHom.comp_apply, hinl, φ]
      · simp only [hj, ↓reduceDIte] at hinr ⊢
        rw [hinr, mul_zero]
    rw [Finset.sum_congr rfl fun j _ => hterm j]
    by_cases h : ∃ t : Fin r, idx t = i
    · simp only [h, ↓reduceDIte]
      set t₀ := Classical.choose h
      have ht₀ : idx t₀ = i := Classical.choose_spec h
      let j₀ : Fin k₂ := ⟨t₀.val, lt_of_lt_of_le t₀.isLt he_sup⟩
      rw [Finset.sum_eq_single j₀]
      · simp [j₀, t₀.isLt, ht₀]
      · intro j _ hne
        by_cases hj : j.val < r
        · simp only [hj, ↓reduceDIte]
          have hidx_ne : idx ⟨j.val, hj⟩ ≠ i := by
            intro heq
            apply hne
            have hteq : (⟨j.val, hj⟩ : Fin r) = t₀ := idx.injective (heq.trans ht₀.symm)
            exact Fin.ext (by simpa [j₀] using congrArg Fin.val hteq)
          rw [svLagrange_eval_ne α hidx_ne]
          simp
        · simp [hj]
      · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
    · simp only [h, ↓reduceDIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j.val < r
      · simp only [hj, ↓reduceDIte]
        have hidx_ne : idx ⟨j.val, hj⟩ ≠ i := fun heq => h ⟨⟨j.val, hj⟩, heq⟩
        rw [svLagrange_eval_ne α hidx_ne]
        simp
      · simp [hj]
  intro h0
  have hφ0 :
      φ (MvPolynomial.eval₂Hom (MvPolynomial.rename (svSplitEmbLeft k₁ k₂)).toRingHom
        (fun i => MvPolynomial.rename (svSplitEmbRight k₁ k₂) (svGenPoly k₂ α i)) P) = 0 := by
    rw [h0, map_zero]
  have hcomp :
      φ (MvPolynomial.eval₂Hom (MvPolynomial.rename (svSplitEmbLeft k₁ k₂)).toRingHom
        (fun i => MvPolynomial.rename (svSplitEmbRight k₁ k₂) (svGenPoly k₂ α i)) P) =
      MvPolynomial.eval₂Hom MvPolynomial.C tgt P := by
    have heq :
        φ.comp (MvPolynomial.eval₂Hom (MvPolynomial.rename (svSplitEmbLeft k₁ k₂)).toRingHom
          (fun i => MvPolynomial.rename (svSplitEmbRight k₁ k₂) (svGenPoly k₂ α i))) =
        MvPolynomial.eval₂Hom MvPolynomial.C tgt := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
        exact hφ_left c
      · intro i
        simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
        exact hφ_right i
    exact DFunLike.congr_fun heq P
  have htgt_idx : ∀ t : Fin r,
      tgt (idx t) = MvPolynomial.X ⟨t.val, lt_of_lt_of_le t.isLt he_sup⟩ := by
    intro t
    have hex : ∃ s : Fin r, idx s = idx t := ⟨t, rfl⟩
    have hch : Classical.choose hex = t := idx.injective (Classical.choose_spec hex)
    simp only [tgt, hex, ↓reduceDIte, hch]
  have htgt_zero : ∀ i : Fin n, i ∉ e.support → tgt i = 0 := by
    intro i hi
    have hno : ¬ ∃ t : Fin r, idx t = i := fun ⟨t, ht⟩ => hi (ht ▸ (eSup t).2)
    simp [tgt, hno]
  rw [hcomp] at hφ0
  exact eval₂Hom_support_subset_ne_zero he_sup hce eSup idx (fun _ => rfl) tgt htgt_idx htgt_zero hφ0

/-- Exact monomial shift expansion of `shiftMap ι g (monomial b 1)` (`BG21` Eq. (1) with
repaired `transferEntry a b = choose b a` orientation):
`(shiftMap ι g (monomial b 1)).coeff a = (transferEntry a b : S) * ∏ i, g i ^ (b i - a i)`. -/
theorem coeff_shiftMap_monomial_one {F S : Type*} [CommRing F] [CommRing S] {n : Nat}
    (ι : F →+* S) (g : Fin n → S) (a b : Fin n →₀ Nat) :
    (shiftMap ι g (MvPolynomial.monomial b (1 : F))).coeff a =
      (transferEntry a b : S) * ∏ i : Fin n, g i ^ (b i - a i) := by
  classical
  have hprod_bin :
      shiftMap ι g (MvPolynomial.monomial b (1 : F)) =
      ∑ μ ∈ monomialCone b,
        MvPolynomial.monomial μ
          ((transferEntry μ b : S) * ∏ i : Fin n, g i ^ (b i - μ i)) := by
    unfold shiftMap
    rw [MvPolynomial.eval₂Hom_monomial, map_one, one_mul,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have hfactor : ∀ i : Fin n,
        (MvPolynomial.X i + MvPolynomial.C (g i) : MvPolynomial (Fin n) S) ^ (b i) =
        ∑ r : Finset.range (b i + 1),
          MvPolynomial.monomial (Finsupp.single i r.1)
            ((Nat.choose (b i) r.1 : S) * g i ^ (b i - r.1)) := by
      intro i
      rw [add_pow, ← Finset.sum_attach (Finset.range (b i + 1))]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [MvPolynomial.X_pow_eq_monomial, ← map_pow, MvPolynomial.monomial_eq,
        MvPolynomial.monomial_eq]
      simp only [map_mul, map_natCast, map_one, one_mul]
      ring
    simp_rw [hfactor]
    rw [Fintype.prod_sum]
    have hreindex :
        (∑ σ : (i : Fin n) → Finset.range (b i + 1),
          ∏ i : Fin n,
            MvPolynomial.monomial (Finsupp.single i (σ i).1)
              ((Nat.choose (b i) (σ i).1 : S) * g i ^ (b i - (σ i).1))) =
        ∑ h ∈ Fintype.piFinset (fun i : Fin n => Finset.range (b i + 1)),
          ∏ i : Fin n,
            MvPolynomial.monomial (Finsupp.single i (h i))
              ((Nat.choose (b i) (h i) : S) * g i ^ (b i - h i)) := by
      let ePi : ((i : Fin n) → Finset.range (b i + 1)) ≃
          Fintype.piFinset (fun i : Fin n => Finset.range (b i + 1)) :=
        { toFun := fun σ => ⟨fun i => (σ i).1, Fintype.mem_piFinset.mpr fun i => (σ i).2⟩
          invFun := fun h => fun i => ⟨h.1 i, Fintype.mem_piFinset.mp h.2 i⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Finset.sum_attach (Fintype.piFinset fun i : Fin n => Finset.range (b i + 1))]
      exact Equiv.sum_comp ePi (fun h : Fintype.piFinset (fun i : Fin n => Finset.range (b i + 1)) =>
        ∏ i : Fin n,
          MvPolynomial.monomial (Finsupp.single i (h.1 i))
            ((Nat.choose (b i) (h.1 i) : S) * g i ^ (b i - h.1 i)))
    rw [hreindex, monomialCone, Finset.sum_map]
    refine Finset.sum_congr rfl fun h _ => ?_
    have hmono_prod : ∀ (s : Finset (Fin n)) (e : Fin n → Fin n →₀ Nat) (c : Fin n → S),
        (∏ i ∈ s, MvPolynomial.monomial (e i) (c i)) =
          MvPolynomial.monomial (∑ i ∈ s, e i) (∏ i ∈ s, c i) := by
      intro s e c
      induction s using Finset.induction_on with
      | empty => simp [MvPolynomial.monomial_zero']
      | insert a s ha ih =>
          rw [Finset.prod_insert ha, ih, MvPolynomial.monomial_mul_monomial,
            Finset.sum_insert ha, Finset.prod_insert ha]
    rw [hmono_prod]
    have hexp : (∑ i : Fin n, Finsupp.single i (h i)) = Finsupp.equivFunOnFinite.symm.toEmbedding h := by
      apply Finsupp.ext
      intro i
      rw [Finsupp.finsetSum_apply]
      simp [Finsupp.single_apply]
    rw [hexp]
    congr 1
    rw [Finset.prod_mul_distrib]
    congr 1
    simp [transferEntry]
  rw [hprod_bin, MvPolynomial.coeff_sum]
  by_cases hab : a ≤ b
  · have ha_cone : a ∈ monomialCone b := mem_monomialCone_iff.mpr hab
    rw [Finset.sum_eq_single a]
    · rw [MvPolynomial.coeff_monomial]
      simp
    · intro μ _ hne
      rw [MvPolynomial.coeff_monomial]
      simp [hne]
    · intro h; exact absurd ha_cone h
  · have hzero_sum :
        (∑ μ ∈ monomialCone b,
          (MvPolynomial.monomial μ
            ((transferEntry μ b : S) * ∏ i : Fin n, g i ^ (b i - μ i))).coeff a) = 0 := by
      refine Finset.sum_eq_zero fun μ hμ => ?_
      have hne : μ ≠ a := fun h => hab (h ▸ mem_monomialCone_iff.mp hμ)
      rw [MvPolynomial.coeff_monomial]
      simp [hne]
    rw [hzero_sum, transferEntry_eq_zero_of_not_le hab, Nat.cast_zero, zero_mul]

/-- **Fixed `p. 13` Equation (1) (`coeff_shiftMap_eq_sum`):**
Over any `ι : F →+* S`, for `HasIndivDegLe d f` and `a : Fin n →₀ Nat`,
`(∏ i, g i ^ (a i)) * (shiftMap ι g f).coeff a =
  ∑ b ∈ monomialsOfIndivDegLe n d, (transferEntry a b : S) * (∏ i, g i ^ (b i)) * ι (f.coeff b)`. -/
theorem coeff_shiftMap_mul_prod_eq_sum {F S : Type*} [CommRing F] [CommRing S] {n d : Nat}
    (ι : F →+* S) (g : Fin n → S) {f : MvPolynomial (Fin n) F} (hdeg : HasIndivDegLe d f)
    (a : Fin n →₀ Nat) :
    (∏ i : Fin n, g i ^ (a i)) * (shiftMap ι g f).coeff a =
      ∑ b ∈ monomialsOfIndivDegLe n d,
        (transferEntry a b : S) * (∏ i : Fin n, g i ^ (b i)) * ι (f.coeff b) := by
  classical
  have hf_exp : f = ∑ b ∈ monomialsOfIndivDegLe n d,
      MvPolynomial.C (f.coeff b) * MvPolynomial.monomial b (1 : F) := by
    conv_lhs => rw [MvPolynomial.as_sum f]
    rw [Finset.sum_subset (support_subset_monomialsOfIndivDegLe hdeg)]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [MvPolynomial.C_mul_monomial, mul_one]
    · intro b _ hnot
      simp [MvPolynomial.notMem_support_iff.mp hnot]
  conv_lhs => rw [hf_exp, shiftMap_sum, MvPolynomial.coeff_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [shiftMap_mul, shiftMap_C, MvPolynomial.coeff_C_mul, coeff_shiftMap_monomial_one]
  by_cases hab : a ≤ b
  · have hprod : (∏ i : Fin n, g i ^ (a i)) * (∏ i : Fin n, g i ^ (b i - a i)) =
        ∏ i : Fin n, g i ^ (b i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_add, Nat.add_sub_of_le (hab i)]
    calc (∏ i : Fin n, g i ^ (a i)) *
          (ι (f.coeff b) * ((transferEntry a b : S) * ∏ i : Fin n, g i ^ (b i - a i)))
        = (transferEntry a b : S) *
            ((∏ i : Fin n, g i ^ (a i)) * (∏ i : Fin n, g i ^ (b i - a i))) *
            ι (f.coeff b) := by ring
      _ = (transferEntry a b : S) * (∏ i : Fin n, g i ^ (b i)) * ι (f.coeff b) := by
            rw [hprod]
  · rw [transferEntry_eq_zero_of_not_le hab]
    simp

/-- `shiftMap` preserves `HasIndivDegLe d`. -/
theorem hasIndivDegLe_shiftMap {F S : Type*} [CommRing F] [CommRing S] {n d : Nat}
    (ι : F →+* S) (g : Fin n → S) {f : MvPolynomial (Fin n) F} (hdeg : HasIndivDegLe d f) :
    HasIndivDegLe d (shiftMap ι g f) := by
  classical
  have hf_exp : f = ∑ b ∈ monomialsOfIndivDegLe n d,
      MvPolynomial.C (f.coeff b) * MvPolynomial.monomial b (1 : F) := by
    conv_lhs => rw [MvPolynomial.as_sum f]
    rw [Finset.sum_subset (support_subset_monomialsOfIndivDegLe hdeg)]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [MvPolynomial.C_mul_monomial, mul_one]
    · intro b _ hnot
      simp [MvPolynomial.notMem_support_iff.mp hnot]
  intro i
  rw [MvPolynomial.degreeOf_le_iff]
  intro a ha
  by_contra hgt
  push Not at hgt
  have hcoeff0 : (shiftMap ι g f).coeff a = 0 := by
    rw [hf_exp, shiftMap_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [shiftMap_mul, shiftMap_C, MvPolynomial.coeff_C_mul, coeff_shiftMap_monomial_one]
    have hb_le : b i ≤ d := (mem_monomialsOfIndivDegLe_iff.mp hb) i
    have hnot_le : ¬ a ≤ b := fun h => by have := h i; omega
    rw [transferEntry_eq_zero_of_not_le hnot_le]
    simp
  exact MvPolynomial.mem_support_iff.mp ha hcoeff0

/-- **Refutation of Printed `p. 13` Transfer Orientation (`BG21` Eq. (1)):**
The printed formula `coef_{x^e}(G') = ∑ f, choose e f * ...` swaps `(e, f)`: for `G(x) = X_0^2`,
`e = 1`, `f = 2`, the printed `Nat.choose 1 2 = 0` disagrees with the true shift coefficient
`Nat.choose 2 1 = 2` (for any field of characteristic `≠ 2`, e.g., `ℚ` or `ZMod 3`). -/
theorem bg21_p13_printed_transfer_orientation_refuted :
    let e : Fin 1 →₀ Nat := Finsupp.single 0 1
    let f : Fin 1 →₀ Nat := Finsupp.single 0 2
    let G : MvPolynomial (Fin 1) ℚ := MvPolynomial.X 0 ^ 2
    (transferEntry f e = 0 ∧ transferEntry e f = 2) ∧
    (shiftMap (RingHom.id ℚ) (fun _ => (1 : ℚ)) G).coeff e = 2 ∧
    (transferEntry f e : ℚ) ≠ (shiftMap (RingHom.id ℚ) (fun _ => (1 : ℚ)) G).coeff e := by
  let e : Fin 1 →₀ Nat := Finsupp.single 0 1
  let f : Fin 1 →₀ Nat := Finsupp.single 0 2
  let G : MvPolynomial (Fin 1) ℚ := MvPolynomial.X 0 ^ 2
  have htfe : transferEntry f e = 0 := by
    simp [transferEntry, f, e]
  have htef : transferEntry e f = 2 := by
    simp [transferEntry, f, e]
  have hG : G = MvPolynomial.monomial f (1 : ℚ) := by
    simp [G, f, MvPolynomial.X_pow_eq_monomial]
  have hcoeff : (shiftMap (RingHom.id ℚ) (fun _ => (1 : ℚ)) G).coeff e = 2 := by
    rw [hG, coeff_shiftMap_monomial_one, htef]
    simp [f, e]
  refine ⟨⟨htfe, htef⟩, hcoeff, ?_⟩
  rw [htfe, hcoeff]
  norm_num

/-- **Refutation of Unscaled `p. 16` Partial-Derivative Notation (`∂_{x^a}(G)(g)` vs Hasse `coeff_{x^a}(G(x+g))`):**
For `G(x) = X_0^2`, the true Taylor/Hasse coefficient of `X_0^2` in `G(x + g)` is `1` over every
ring (including `ZMod 2`), whereas unscaled iterated partial derivative `(∂/∂x_0)^2(G)(g) = 2`
differs over `ℚ` and collapses to `0` over `ZMod 2`. -/
theorem bg21_p16_hasse_vs_pderiv_witness :
    let a : Fin 1 →₀ Nat := Finsupp.single 0 2
    let Gq : MvPolynomial (Fin 1) ℚ := MvPolynomial.X 0 ^ 2
    let G2 : MvPolynomial (Fin 1) (ZMod 2) := MvPolynomial.X 0 ^ 2
    ((shiftMap (RingHom.id ℚ) (fun _ => (0 : ℚ)) Gq).coeff a = 1 ∧
      MvPolynomial.eval (fun _ => (0 : ℚ)) (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 Gq)) = 2) ∧
    ((shiftMap (RingHom.id (ZMod 2)) (fun _ => (0 : ZMod 2)) G2).coeff a = 1 ∧
      MvPolynomial.eval (fun _ => (0 : ZMod 2))
        (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 G2)) = 0) := by
  let a : Fin 1 →₀ Nat := Finsupp.single 0 2
  have hGq : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) ℚ) = MvPolynomial.monomial a (1 : ℚ) := by
    simp [a, MvPolynomial.X_pow_eq_monomial]
  have hG2 : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) (ZMod 2)) =
      MvPolynomial.monomial a (1 : ZMod 2) := by
    simp [a, MvPolynomial.X_pow_eq_monomial]
  constructor
  · constructor
    · rw [hGq, coeff_shiftMap_monomial_one]
      simp [a, transferEntry]
    · have hp : MvPolynomial.pderiv (0 : Fin 1)
          (MvPolynomial.pderiv (0 : Fin 1) (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) ℚ)) =
          MvPolynomial.C (2 : ℚ) := by
        have hp1 : MvPolynomial.pderiv (0 : Fin 1)
            (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) ℚ) =
            MvPolynomial.C (2 : ℚ) * MvPolynomial.X 0 := by
          rw [pow_two, Derivation.leibniz, MvPolynomial.pderiv_X_self]
          simp only [smul_eq_mul, mul_one, ← two_mul]
          have h2c : (2 : MvPolynomial (Fin 1) ℚ) = MvPolynomial.C (2 : ℚ) :=
            (map_ofNat (MvPolynomial.C : ℚ →+* MvPolynomial (Fin 1) ℚ) 2).symm
          rw [h2c]
        rw [hp1, Derivation.leibniz, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X_self]
        simp
      rw [hp, MvPolynomial.eval_C]
  · constructor
    · rw [hG2, coeff_shiftMap_monomial_one]
      simp [a, transferEntry]
    · have hp : MvPolynomial.pderiv (0 : Fin 1)
          (MvPolynomial.pderiv (0 : Fin 1) (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) (ZMod 2))) =
          0 := by
        have hp1 : MvPolynomial.pderiv (0 : Fin 1)
            (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) (ZMod 2)) = 0 := by
          rw [pow_two, Derivation.leibniz, MvPolynomial.pderiv_X_self]
          simp only [smul_eq_mul, mul_one, ← two_mul]
          have h2 : (2 : MvPolynomial (Fin 1) (ZMod 2)) = 0 := by
            have hz2 : ((2 : Nat) : ZMod 2) = 0 := by decide
            change ((2 : Nat) : MvPolynomial (Fin 1) (ZMod 2)) = 0
            rw [← map_natCast MvPolynomial.C, hz2, map_zero]
          rw [h2, zero_mul]
        rw [hp1, map_zero]
      rw [hp, map_zero]

end PreliminariesAndFixes

/-! ## Section 3: Algebraically Independent & Total-Degree Independent Shifts (`Lemmas 3.2–3.3`) -/

section ConeClosedByShift

/-- Shifted vector polynomial `G(x + g)` over `S` via `ι : F →+* S`. -/
noncomputable def shiftVec {F S : Type*} [CommRing F] [CommRing S] {n k : Nat}
    (ι : F →+* S) (g : Fin n → S) (G : Fin k → MvPolynomial (Fin n) F) :
    Fin k → MvPolynomial (Fin n) S :=
  fun j => shiftMap ι g (G j)

/-- Shifted vector polynomial `G(x + g)` over `FractionRing (MvPolynomial τ F)` for polynomial map
`g : Fin n → MvPolynomial τ F`. -/
noncomputable def shiftVecFrac {F τ : Type*} [Field F] {n k : Nat}
    (g : Fin n → MvPolynomial τ F) (G : Fin k → MvPolynomial (Fin n) F) :
    Fin k → MvPolynomial (Fin n) (FractionRing (MvPolynomial τ F)) :=
  let ιR : MvPolynomial τ F →+* FractionRing (MvPolynomial τ F) :=
    algebraMap (MvPolynomial τ F) (FractionRing (MvPolynomial τ F))
  let ιF : F →+* FractionRing (MvPolynomial τ F) := ιR.comp MvPolynomial.C
  shiftVec ιF (fun i => ιR (g i)) G

private theorem shiftZ_det_coeff_ne_zero {F : Type*} [Field F] {n k d : Nat}
    (hchar : ringChar F = 0 ∨ d < ringChar F)
    (G : Fin k → MvPolynomial (Fin n) F) (hdeg : HasVecIndivDegLe d G)
    (B : Finset (Fin n →₀ Nat))
    (hBsub : B ⊆ vecSupport G)
    (hBbasis : IsCoeffBasis G B)
    (hBmin : ∀ C : Finset (Fin n →₀ Nat), IsCoeffBasis G C → C ≠ B →
      degLexLT (∑ e ∈ B, e) (∑ e' ∈ C, e') ∧
      ∑ e ∈ B, monoDeg e ≤ ∑ e' ∈ C, monoDeg e')
    (col : Fin B.card → Fin k)
    (hFB_det : (Matrix.of (fun i : Fin B.card => fun u : Fin B.card =>
      vecCoeff G ((Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm i).1 (col u))).det ≠ 0) :
    let r := B.card
    let A := findConeClosed B
    let eA : Fin r ≃ A :=
      (Fintype.equivFinOfCardEq ((Fintype.card_coe A).trans (lemma14_findConeClosed_card B))).symm
    let F'Z : Matrix (Fin r) (Fin r) (MvPolynomial (Fin n) F) :=
      fun i u => (shiftMap MvPolynomial.C MvPolynomial.X (G (col u))).coeff (eA i).1
    let sA : Fin n →₀ Nat := ∑ i : Fin r, (eA i).1
    let mB : Fin n →₀ Nat := ∑ e ∈ B, e
    sA ≤ mB ∧
      F'Z.det.coeff (mB - sA) ≠ 0 ∧
      monoDeg (mB - sA) ≤ ∑ e ∈ B, monoDeg e := by
  classical
  intro r A eA F'Z sA mB
  let eB : Fin r ≃ B := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
  have hBsubM : B ⊆ monomialsOfIndivDegLe n d :=
    hBsub.trans (vecSupport_subset_monomialsOfIndivDegLe hdeg)
  have hBdeg : ∀ e ∈ B, ∀ i : Fin n, e i ≤ d := fun e he =>
    mem_monomialsOfIndivDegLe_iff.mp (hBsubM he)
  let M := monomialsOfIndivDegLe n d
  let m := M.card
  let eM : Fin m ≃ M := (Fintype.equivFinOfCardEq (Fintype.card_coe M)).symm
  let DA : Matrix (Fin r) (Fin r) (MvPolynomial (Fin n) F) :=
    Matrix.diagonal fun i => MvPolynomial.monomial (eA i).1 (1 : F)
  let TA : Matrix (Fin r) (Fin m) (MvPolynomial (Fin n) F) :=
    fun i c => (transferEntry (eA i).1 (eM c).1 : MvPolynomial (Fin n) F)
  let DF : Matrix (Fin m) (Fin r) (MvPolynomial (Fin n) F) :=
    fun c u => MvPolynomial.monomial (eM c).1 (1 : F) *
      MvPolynomial.C (vecCoeff G (eM c).1 (col u))
  have hmat_eq : DA * F'Z = TA * DF := by
    apply Matrix.ext
    intro i u
    rw [Matrix.diagonal_mul, Matrix.mul_apply]
    have hshift := coeff_shiftMap_mul_prod_eq_sum MvPolynomial.C
      (MvPolynomial.X : Fin n → MvPolynomial (Fin n) F) (hdeg (col u)) (eA i).1
    have hprod_mono : ∀ e : Fin n →₀ Nat,
        (∏ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) F) ^ (e j)) =
          MvPolynomial.monomial e (1 : F) := by
      intro e
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rw [hprod_mono] at hshift
    have hsum_reidx :
        (∑ c : Fin m, TA i c * DF c u) =
        ∑ b ∈ M, (transferEntry (eA i).1 b : MvPolynomial (Fin n) F) *
          (∏ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) F) ^ (b j)) *
          MvPolynomial.C ((G (col u)).coeff b) := by
      rw [← Finset.sum_attach M]
      have h1 : (∑ c : Fin m, TA i c * DF c u) =
          ∑ c : Fin m, (transferEntry (eA i).1 (eM c).1 : MvPolynomial (Fin n) F) *
            (∏ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) F) ^ ((eM c).1 j)) *
            MvPolynomial.C ((G (col u)).coeff (eM c).1) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [TA, DF, vecCoeff, hprod_mono]
        ring
      rw [h1]
      exact Equiv.sum_comp eM (fun b : M =>
        (transferEntry (eA i).1 b.1 : MvPolynomial (Fin n) F) *
          (∏ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) F) ^ (b.1 j)) *
          MvPolynomial.C ((G (col u)).coeff b.1))
    rw [hsum_reidx]
    exact hshift
  have hcb : (DA * F'Z).det =
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
        if hS : S.card = r then
          let emb : Fin r → Fin m := fun i => S.orderEmbOfFin hS i
          (TA.submatrix id emb).det * (DF.submatrix emb id).det
        else 0 := by
    rw [hmat_eq]
    exact cauchy_binet TA DF
  let SB : Finset (Fin m) := B.attach.image fun b => eM.symm ⟨b.1, hBsubM b.2⟩
  have hSB_card : SB.card = r := by
    rw [Finset.card_image_of_injective]
    · simp [r]
    · intro x₁ x₂ h
      exact Subtype.ext (Subtype.mk.inj (eM.symm.injective h))
  have hSB_mem : SB ∈ (Finset.univ : Finset (Fin m)).powersetCard r :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSB_card⟩
  have hterm_form : ∀ (S : Finset (Fin m)) (hS : S.card = r),
      let emb : Fin r → Fin m := fun i => S.orderEmbOfFin hS i
      let Cset : Finset (Fin n →₀ Nat) := S.image fun c => (eM c).1
      let TA_F : Matrix (Fin r) (Fin r) F :=
        Matrix.of fun i j => (transferEntry (eA i).1 (eM (emb j)).1 : F)
      let FC_F : Matrix (Fin r) (Fin r) F :=
        Matrix.of fun i u => vecCoeff G (eM (emb i)).1 (col u)
      (TA.submatrix id emb).det * (DF.submatrix emb id).det =
        MvPolynomial.monomial (∑ e ∈ Cset, e) (TA_F.det * FC_F.det) := by
    intro S hS emb Cset TA_F FC_F
    have hTA_eq : TA.submatrix id emb = TA_F.map MvPolynomial.C := by
      apply Matrix.ext; intro i j
      change (transferEntry (eA i).1 (eM (emb j)).1 : MvPolynomial (Fin n) F) =
        MvPolynomial.C (transferEntry (eA i).1 (eM (emb j)).1 : F)
      simp
    have hTA_det : (TA.submatrix id emb).det = MvPolynomial.C TA_F.det := by
      rw [hTA_eq]
      change (MvPolynomial.C.mapMatrix TA_F).det = MvPolynomial.C TA_F.det
      exact (RingHom.map_det MvPolynomial.C TA_F).symm
    have hDF_eq : DF.submatrix emb id =
        Matrix.diagonal (fun i : Fin r => MvPolynomial.monomial (eM (emb i)).1 (1 : F)) *
          (FC_F.map MvPolynomial.C) := by
      apply Matrix.ext; intro i u
      rw [Matrix.diagonal_mul]
      rfl
    have hFC_det : (FC_F.map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)).det =
        MvPolynomial.C FC_F.det := by
      change ((MvPolynomial.C : F →+* MvPolynomial (Fin n) F).mapMatrix FC_F).det =
        MvPolynomial.C FC_F.det
      exact (RingHom.map_det (MvPolynomial.C : F →+* MvPolynomial (Fin n) F) FC_F).symm
    have hprod_mono : ∀ (s : Finset (Fin r)) (f : Fin r → (Fin n →₀ Nat)),
        (∏ i ∈ s, MvPolynomial.monomial (f i) (1 : F)) =
          MvPolynomial.monomial (∑ i ∈ s, f i) (1 : F) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp [MvPolynomial.monomial_zero']
      | insert a s ha ih =>
          rw [Finset.prod_insert ha, ih, MvPolynomial.monomial_mul_monomial,
            Finset.sum_insert ha, mul_one]
    have hsum_eq : (∑ i : Fin r, (eM (emb i)).1) = ∑ e ∈ Cset, e := by
      unfold Cset
      have hemb_inj : Function.Injective (fun c : Fin m => (eM c).1) :=
        fun c₁ c₂ h => eM.injective (Subtype.ext h)
      rw [Finset.sum_image (fun _ _ _ _ h => hemb_inj h), ← Finset.sum_attach S]
      let eS : Fin r ≃ S := (S.orderIsoOfFin hS).toEquiv
      exact Equiv.sum_comp eS (fun c : S => (eM c.1).1)
    rw [hTA_det, hDF_eq, Matrix.det_mul, Matrix.det_diagonal, hprod_mono, hsum_eq, hFC_det]
    have hmul :
        MvPolynomial.C TA_F.det *
            (MvPolynomial.monomial (∑ e ∈ Cset, e) (1 : F) * MvPolynomial.C FC_F.det) =
          MvPolynomial.C (TA_F.det * FC_F.det) *
            MvPolynomial.monomial (∑ e ∈ Cset, e) (1 : F) := by
      rw [map_mul]
      ring
    rw [hmul, MvPolynomial.C_mul_monomial, mul_one]
  have hcoeff_mB_ne : ((DA * F'Z).det).coeff mB ≠ 0 := by
    rw [hcb, MvPolynomial.coeff_sum, Finset.sum_eq_single SB]
    · simp only [hSB_card, ↓reduceDIte]
      rw [hterm_form SB hSB_card]
      let embB : Fin r → Fin m := fun i => SB.orderEmbOfFin hSB_card i
      let CsetB : Finset (Fin n →₀ Nat) := SB.image fun c => (eM c).1
      let TA_FB : Matrix (Fin r) (Fin r) F :=
        Matrix.of fun i j => (transferEntry (eA i).1 (eM (embB j)).1 : F)
      let FC_FB : Matrix (Fin r) (Fin r) F :=
        Matrix.of fun i u => vecCoeff G (eM (embB i)).1 (col u)
      have hCsetB : CsetB = B := by
        ext x
        simp only [CsetB, SB, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
          simpa using hb
        · intro hx
          exact ⟨eM.symm ⟨x, hBsubM hx⟩, ⟨x, hx, rfl⟩, by simp⟩
      change (MvPolynomial.monomial (∑ e ∈ CsetB, e) (TA_FB.det * FC_FB.det)).coeff mB ≠ 0
      rw [hCsetB]
      change (MvPolynomial.monomial mB (TA_FB.det * FC_FB.det)).coeff mB ≠ 0
      rw [MvPolynomial.coeff_monomial]
      simp only [↓reduceIte]
      have hembB_mem : ∀ i : Fin r, (eM (embB i)).1 ∈ B := by
        intro i
        rw [← hCsetB]
        exact Finset.mem_image.mpr ⟨embB i, SB.orderEmbOfFin_mem hSB_card i, rfl⟩
      let eB_ord : Fin r ≃ B :=
        Equiv.ofBijective (fun i => ⟨(eM (embB i)).1, hembB_mem i⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun i j h => (SB.orderEmbOfFin hSB_card).injective
                (eM.injective (Subtype.ext (Subtype.mk.inj h))),
              by simp [r]⟩)
      have hTA_ne : TA_FB.det ≠ 0 :=
        lemma3_1_transferMat_det_ne_zero hchar B hBdeg eA eB_ord
      let σ : Equiv.Perm (Fin r) := eB_ord.trans eB.symm
      let FB_full : Matrix (Fin r) (Fin r) F :=
        Matrix.of fun i u => vecCoeff G (eB i).1 (col u)
      have hFC_perm : FC_FB = FB_full.submatrix σ id := by
        apply Matrix.ext; intro i u
        change vecCoeff G (eM (embB i)).1 (col u) = vecCoeff G (eB (eB.symm (eB_ord i))).1 (col u)
        rw [Equiv.apply_symm_apply]
        rfl
      have hFC_ne : FC_FB.det ≠ 0 := by
        rw [hFC_perm, Matrix.det_permute]
        have hsign : ((Equiv.Perm.sign σ : ℤ) : F) ≠ 0 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        exact mul_ne_zero hsign hFB_det
      exact mul_ne_zero hTA_ne hFC_ne
    · intro S hSmem hSne
      have hS : S.card = r := (Finset.mem_powersetCard.mp hSmem).2
      simp only [hS, ↓reduceDIte]
      rw [hterm_form S hS]
      let embS : Fin r → Fin m := fun i => S.orderEmbOfFin hS i
      let Cset : Finset (Fin n →₀ Nat) := S.image fun c => (eM c).1
      let TA_F : Matrix (Fin r) (Fin r) F :=
        Matrix.of fun i j => (transferEntry (eA i).1 (eM (embS j)).1 : F)
      let FC_F : Matrix (Fin r) (Fin r) F :=
        Matrix.of fun i u => vecCoeff G (eM (embS i)).1 (col u)
      change (MvPolynomial.monomial (∑ e ∈ Cset, e) (TA_F.det * FC_F.det)).coeff mB = 0
      by_cases hFC0 : FC_F.det = 0
      · rw [hFC0, mul_zero, MvPolynomial.monomial_zero]
        rfl
      · have hCcard : Cset.card = r := by
          rw [Finset.card_image_of_injective _ (fun c₁ c₂ h => eM.injective (Subtype.ext h)), hS]
        have hCneB : Cset ≠ B := by
          intro hEq
          apply hSne
          ext c
          have hmem : c ∈ S ↔ (eM c).1 ∈ Cset := by
            constructor
            · intro hc; exact Finset.mem_image.mpr ⟨c, hc, rfl⟩
            · intro hc
              rcases Finset.mem_image.mp hc with ⟨c', hc', heq⟩
              exact (eM.injective (Subtype.ext heq)) ▸ hc'
          have hmemB : c ∈ SB ↔ (eM c).1 ∈ B := by
            simp only [SB, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
            constructor
            · rintro ⟨b, hb, hcb⟩
              have : (eM c).1 = b := by rw [← hcb]; simp
              exact this ▸ hb
            · intro hcB
              exact ⟨(eM c).1, hcB, by simp⟩
          rw [hmem, hmemB, hEq]
        have hembS_mem : ∀ i : Fin r, (eM (embS i)).1 ∈ Cset := fun i =>
          Finset.mem_image.mpr ⟨embS i, S.orderEmbOfFin_mem hS i, rfl⟩
        let eC : Fin r ≃ Cset :=
          Equiv.ofBijective (fun i => ⟨(eM (embS i)).1, hembS_mem i⟩)
            ((Fintype.bijective_iff_injective_and_card _).mpr
              ⟨fun i j h => (S.orderEmbOfFin hS).injective
                  (eM.injective (Subtype.ext (Subtype.mk.inj h))),
                by simp [hCcard]⟩)
        have hC_li : LinearIndependent F (fun x : Cset => vecCoeff G x.1) := by
          have hrows_li : LinearIndependent F (fun i : Fin r => FC_F i) :=
            Matrix.linearIndependent_rows_iff_isUnit.mpr
              ((Matrix.isUnit_iff_isUnit_det FC_F).mpr (isUnit_iff_ne_zero.mpr hFC0))
          rw [Fintype.linearIndependent_iff]
          intro v hv
          have hvFC : ∑ i : Fin r, v (eC i) • FC_F i = 0 := by
            ext u
            have h0 := congrFun hv (col u)
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 ⊢
            rw [← h0]
            exact Equiv.sum_comp eC (fun x : Cset => v x * vecCoeff G x.1 (col u))
          have hall := (Fintype.linearIndependent_iff.mp hrows_li) (fun i => v (eC i)) hvFC
          intro x
          simpa using hall (eC.symm x)
        have hC_span : Submodule.span F (vecCoeff G '' (Cset : Set (Fin n →₀ Nat))) = coeffSpan G := by
          let U : Submodule F (Fin k → F) := Submodule.span F (vecCoeff G '' (Cset : Set (Fin n →₀ Nat)))
          have hUle : U ≤ coeffSpan G := by
            rw [Submodule.span_le]
            rintro _ ⟨x, _, rfl⟩
            exact Submodule.subset_span ⟨x, rfl⟩
          have hUrank : Module.finrank F U = r := by
            let v : Cset → U := fun x => ⟨vecCoeff G x.1, Submodule.subset_span ⟨x.1, x.2, rfl⟩⟩
            have hvli : LinearIndependent F v := LinearIndependent.of_comp U.subtype hC_li
            have hvsp : ⊤ ≤ Submodule.span F (Set.range v) := by
              intro y _
              have hy : (y : Fin k → F) ∈ Submodule.span F (vecCoeff G '' (Cset : Set (Fin n →₀ Nat))) := y.2
              have hrng : Set.range (U.subtype ∘ v) = vecCoeff G '' (Cset : Set (Fin n →₀ Nat)) := by
                ext z; simp [v]
              rw [← hrng, Set.range_comp, ← Submodule.map_span] at hy
              rcases hy with ⟨z, hz, hzy⟩
              exact (Subtype.ext hzy) ▸ hz
            let bas := Module.Basis.mk hvli hvsp
            simpa [hCcard] using Module.finrank_eq_card_basis bas
          have hfull : Module.finrank F (coeffSpan G) = r :=
            (isCoeffBasis_card_eq_finrank hBbasis).symm
          exact Submodule.eq_of_le_of_finrank_eq hUle (hUrank.trans hfull.symm)
        have hCbasis : IsCoeffBasis G Cset := ⟨hC_li, hC_span⟩
        have hlt_sum := (hBmin Cset hCbasis hCneB).1
        have hne_sum : (∑ e ∈ Cset, e) ≠ mB := fun heq =>
          degLexLT_irrefl mB (by
            have hlt' : degLexLT mB (∑ e ∈ Cset, e) := hlt_sum
            exact heq ▸ hlt')
        rw [MvPolynomial.coeff_monomial]
        simp [hne_sum]
    · intro h; exact absurd hSB_mem h
  have hDA_det : DA.det = MvPolynomial.monomial sA (1 : F) := by
    rw [Matrix.det_diagonal]
    have hprod_mono : ∀ (s : Finset (Fin r)) (f : Fin r → (Fin n →₀ Nat)),
        (∏ i ∈ s, MvPolynomial.monomial (f i) (1 : F)) =
          MvPolynomial.monomial (∑ i ∈ s, f i) (1 : F) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp [MvPolynomial.monomial_zero']
      | insert a s ha ih =>
          rw [Finset.prod_insert ha, ih, MvPolynomial.monomial_mul_monomial,
            Finset.sum_insert ha, mul_one]
    exact hprod_mono Finset.univ (fun i => (eA i).1)
  have hmul_det : (DA * F'Z).det = MvPolynomial.monomial sA (1 : F) * F'Z.det := by
    rw [Matrix.det_mul, hDA_det]
  rw [hmul_det, MvPolynomial.coeff_monomial_mul'] at hcoeff_mB_ne
  split_ifs at hcoeff_mB_ne with hsA_le
  · refine ⟨hsA_le, by simpa using hcoeff_mB_ne, ?_⟩
    have hdeg_sum : monoDeg mB = ∑ e ∈ B, monoDeg e := by
      have hgen : ∀ s : Finset (Fin n →₀ Nat), monoDeg (∑ e ∈ s, e) = ∑ e ∈ s, monoDeg e := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, monoDeg_add, ih]
      exact hgen B
    rw [← hdeg_sum]
    refine monoDeg_mono fun i => ?_
    simp [Finsupp.tsub_apply]
  · exact absurd rfl hcoeff_mB_ne

private theorem hasConeClosedBasis_of_eval₂Hom_det_ne_zero {F K : Type*} [Field F] [Field K]
    {n k d : Nat} (ι : F →+* K) (g : Fin n → K)
    (G : Fin k → MvPolynomial (Fin n) F) (hdeg : HasVecIndivDegLe d G)
    (B : Finset (Fin n →₀ Nat))
    (hBsub : B ⊆ vecSupport G)
    (hBbasis : IsCoeffBasis G B)
    (col : Fin B.card → Fin k)
    (hdet :
      let r := B.card
      let A := findConeClosed B
      let eA : Fin r ≃ A :=
        (Fintype.equivFinOfCardEq ((Fintype.card_coe A).trans (lemma14_findConeClosed_card B))).symm
      let F'Z : Matrix (Fin r) (Fin r) (MvPolynomial (Fin n) F) :=
        fun i u => (shiftMap MvPolynomial.C MvPolynomial.X (G (col u))).coeff (eA i).1
      (F'Z.map (MvPolynomial.eval₂Hom ι g)).det ≠ 0) :
    let A := findConeClosed B
    IsConeClosed A ∧
    (∀ a ∈ A, ∀ i : Fin n, a i ≤ d) ∧
    IsCoeffBasis (shiftVec ι g G) A ∧
    HasConeClosedBasis (shiftVec ι g G) := by
  classical
  let r := B.card
  let A := findConeClosed B
  have hAclosed : IsConeClosed A := lemma15_findConeClosed_isConeClosed B
  have hAcard : A.card = r := lemma14_findConeClosed_card B
  have hBsubM : B ⊆ monomialsOfIndivDegLe n d :=
    hBsub.trans (vecSupport_subset_monomialsOfIndivDegLe hdeg)
  have hBdeg : ∀ e ∈ B, ∀ i : Fin n, e i ≤ d := fun e he =>
    mem_monomialsOfIndivDegLe_iff.mp (hBsubM he)
  have hAdeg : ∀ a ∈ A, ∀ i : Fin n, a i ≤ d := findConeClosed_indivDeg_le hBdeg
  let eA : Fin r ≃ A :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe A).trans hAcard)).symm
  let F'Z : Matrix (Fin r) (Fin r) (MvPolynomial (Fin n) F) :=
    fun i u => (shiftMap MvPolynomial.C MvPolynomial.X (G (col u))).coeff (eA i).1
  let F'K : Matrix (Fin r) (Fin r) K := F'Z.map (MvPolynomial.eval₂Hom ι g)
  have hF'K_entry : ∀ i u : Fin r, F'K i u = vecCoeff (shiftVec ι g G) (eA i).1 (col u) := by
    intro i u
    change MvPolynomial.eval₂Hom ι g
        ((shiftMap MvPolynomial.C MvPolynomial.X (G (col u))).coeff (eA i).1) =
      (shiftMap ι g (G (col u))).coeff (eA i).1
    have hmap : ∀ (f : MvPolynomial (Fin n) F) (a : Fin n →₀ Nat),
        MvPolynomial.eval₂Hom ι g ((shiftMap MvPolynomial.C MvPolynomial.X f).coeff a) =
          (shiftMap ι g f).coeff a := by
      intro f a
      have heval : MvPolynomial.map (MvPolynomial.eval₂Hom ι g)
          (shiftMap MvPolynomial.C MvPolynomial.X f) = shiftMap ι g f := by
        rw [map_shiftMap]
        congr 1
        · ext c; simp
        · funext j
          exact MvPolynomial.eval₂Hom_X' ι g j
      rw [← heval, MvPolynomial.coeff_map]
    exact hmap (G (col u)) (eA i).1
  have hA_li : LinearIndependent K (fun a : A => vecCoeff (shiftVec ι g G) a.1) := by
    have hrows_li : LinearIndependent K (fun i : Fin r => F'K i) :=
      Matrix.linearIndependent_rows_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det F'K).mpr (isUnit_iff_ne_zero.mpr hdet))
    rw [Fintype.linearIndependent_iff]
    intro v hv
    have hvK : ∑ i : Fin r, v (eA i) • F'K i = 0 := by
      ext u
      have h0 := congrFun hv (col u)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 ⊢
      rw [← h0]
      simp_rw [hF'K_entry]
      exact Equiv.sum_comp eA (fun a : A => v a * vecCoeff (shiftVec ι g G) a.1 (col u))
    have hall := (Fintype.linearIndependent_iff.mp hrows_li) (fun i => v (eA i)) hvK
    intro a
    simpa using hall (eA.symm a)
  have hspan_le :
      coeffSpan (shiftVec ι g G) ≤
        Submodule.span K (Set.range fun b : B => fun j : Fin k => ι (vecCoeff G b.1 j)) := by
    let W : Submodule K (Fin k → K) :=
      Submodule.span K (Set.range fun b : B => fun j : Fin k => ι (vecCoeff G b.1 j))
    have hlifted : ∀ μ : Fin n →₀ Nat, (fun j : Fin k => ι (vecCoeff G μ j)) ∈ W := by
      intro μ
      have hmem : vecCoeff G μ ∈ Submodule.span F (vecCoeff G '' (B : Set (Fin n →₀ Nat))) := by
        rw [hBbasis.2]
        exact Submodule.subset_span ⟨μ, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨b, hbB, rfl⟩
        exact Submodule.subset_span ⟨⟨b, hbB⟩, rfl⟩
      · have hz : (fun j : Fin k => ι ((0 : Fin k → F) j)) = 0 := by ext _; simp
        rw [hz]
        exact Submodule.zero_mem W
      · intro x y _ _ hx hy
        have hadd : (fun j : Fin k => ι ((x + y) j)) =
            (fun j : Fin k => ι (x j)) + (fun j : Fin k => ι (y j)) := by
          ext j; simp
        rw [hadd]
        exact Submodule.add_mem W hx hy
      · intro c x _ hx
        have hsm : (fun j : Fin k => ι ((c • x) j)) = (ι c) • (fun j : Fin k => ι (x j)) := by
          ext j; simp
        rw [hsm]
        exact Submodule.smul_mem W (ι c) hx
    rw [coeffSpan, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    have heq : vecCoeff (shiftVec ι g G) a =
        ∑ b ∈ monomialsOfIndivDegLe n d,
          ((transferEntry a b : K) * ∏ i : Fin n, g i ^ (b i - a i)) •
            (fun j : Fin k => ι (vecCoeff G b j)) := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecCoeff, shiftVec]
      have hf_exp : G j = ∑ b ∈ monomialsOfIndivDegLe n d,
          MvPolynomial.C ((G j).coeff b) * MvPolynomial.monomial b (1 : F) := by
        conv_lhs => rw [MvPolynomial.as_sum (G j)]
        rw [Finset.sum_subset (support_subset_monomialsOfIndivDegLe (hdeg j))]
        · refine Finset.sum_congr rfl fun b _ => ?_
          rw [MvPolynomial.C_mul_monomial, mul_one]
        · intro b _ hnot
          simp [MvPolynomial.notMem_support_iff.mp hnot]
      conv_lhs => rw [hf_exp, shiftMap_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [shiftMap_mul, shiftMap_C, MvPolynomial.coeff_C_mul, coeff_shiftMap_monomial_one]
      ring
    rw [heq]
    exact Submodule.sum_mem W fun b _ => Submodule.smul_mem W _ (hlifted b)
  have hA_span :
      Submodule.span K (vecCoeff (shiftVec ι g G) '' (A : Set (Fin n →₀ Nat))) =
        coeffSpan (shiftVec ι g G) := by
    let U := Submodule.span K (vecCoeff (shiftVec ι g G) '' (A : Set (Fin n →₀ Nat)))
    have hUle : U ≤ coeffSpan (shiftVec ι g G) := by
      rw [Submodule.span_le]
      rintro _ ⟨a, _, rfl⟩
      exact Submodule.subset_span ⟨a, rfl⟩
    have hUrank : Module.finrank K U = r := by
      let v : A → U := fun a => ⟨vecCoeff (shiftVec ι g G) a.1, Submodule.subset_span ⟨a.1, a.2, rfl⟩⟩
      have hvli : LinearIndependent K v := LinearIndependent.of_comp U.subtype hA_li
      have hvsp : ⊤ ≤ Submodule.span K (Set.range v) := by
        intro y _
        have hy : (y : Fin k → K) ∈
            Submodule.span K (vecCoeff (shiftVec ι g G) '' (A : Set (Fin n →₀ Nat))) := y.2
        have hrng : Set.range (U.subtype ∘ v) =
            vecCoeff (shiftVec ι g G) '' (A : Set (Fin n →₀ Nat)) := by
          ext z; simp [v]
        rw [← hrng, Set.range_comp, ← Submodule.map_span] at hy
        rcases hy with ⟨z, hz, hzy⟩
        exact (Subtype.ext hzy) ▸ hz
      let bas := Module.Basis.mk hvli hvsp
      simpa [hAcard] using Module.finrank_eq_card_basis bas
    have hWrank : Module.finrank K (coeffSpan (shiftVec ι g G)) ≤ r := by
      calc Module.finrank K (coeffSpan (shiftVec ι g G))
          ≤ Module.finrank K (Submodule.span K
              (Set.range fun b : B => fun j : Fin k => ι (vecCoeff G b.1 j))) :=
            Submodule.finrank_mono hspan_le
        _ ≤ (Set.range fun b : B => fun j : Fin k => ι (vecCoeff G b.1 j)).toFinset.card :=
            finrank_span_le_card _
        _ ≤ Fintype.card B := by
            rw [Set.toFinset_range]
            exact Finset.card_image_le
        _ = r := by simp [r]
    have hge : r ≤ Module.finrank K (coeffSpan (shiftVec ι g G)) :=
      hUrank ▸ Submodule.finrank_mono hUle
    exact Submodule.eq_of_le_of_finrank_eq hUle (hUrank.trans (le_antisymm hWrank hge).symm)
  exact ⟨hAclosed, hAdeg, ⟨hA_li, hA_span⟩, ⟨A, hAclosed, ⟨hA_li, hA_span⟩⟩⟩

/-- **Lemma 3.2 (`BG21`, Algebraically Independent Shift Yields Cone-Closed Basis):**
Over any field `F` with `ringChar F = 0 ∨ d < ringChar F`, if `G : Fin k → MvPolynomial (Fin n) F`
has individual degree `≤ d` and `g : Fin n → MvPolynomial τ F` is algebraically independent over
`F`, then `shiftVecFrac g G` has a cone-closed basis over `FractionRing (MvPolynomial τ F)`
(with every basis element having individual degree `≤ d`). -/
theorem lemma3_2_algIndep_shift_coneClosed {F τ : Type*} [Field F] {n k d : Nat}
    (hchar : ringChar F = 0 ∨ d < ringChar F)
    (G : Fin k → MvPolynomial (Fin n) F) (hdeg : HasVecIndivDegLe d G)
    (g : Fin n → MvPolynomial τ F) (hg : IsAlgIndependent g) :
    ∃ A : Finset (Fin n →₀ Nat),
      IsConeClosed A ∧
      (∀ a ∈ A, ∀ i : Fin n, a i ≤ d) ∧
      IsCoeffBasis (shiftVecFrac g G) A ∧
      HasConeClosedBasis (shiftVecFrac g G) := by
  classical
  obtain ⟨B, hBsub, hBbasis, hBmin⟩ := lemma2_2_unique_degLex_least_basis G
  let r := B.card
  let eB : Fin r ≃ B := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
  let FB_full : Matrix (Fin r) (Fin k) F := fun i j => vecCoeff G (eB i).1 j
  have hFB_li : LinearIndependent F (fun i : Fin r => FB_full i) :=
    hBbasis.1.comp eB eB.injective
  obtain ⟨col, hFB_det⟩ := exists_full_rank_col_submatrix FB_full hFB_li
  have hFB_det' : (Matrix.of (fun i : Fin r => fun u : Fin r =>
      vecCoeff G (eB i).1 (col u))).det ≠ 0 := hFB_det
  have hZ := shiftZ_det_coeff_ne_zero hchar G hdeg B hBsub hBbasis hBmin col hFB_det'
  let A := findConeClosed B
  let eA : Fin r ≃ A :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe A).trans (lemma14_findConeClosed_card B))).symm
  let F'Z : Matrix (Fin r) (Fin r) (MvPolynomial (Fin n) F) :=
    fun i u => (shiftMap MvPolynomial.C MvPolynomial.X (G (col u))).coeff (eA i).1
  have hF'Z_ne : F'Z.det ≠ 0 := by
    intro hz
    have h0 : F'Z.det.coeff (∑ e ∈ B, e - ∑ i : Fin r, (eA i).1) = 0 := by rw [hz]; simp
    exact hZ.2.1 h0
  let ιR : MvPolynomial τ F →+* FractionRing (MvPolynomial τ F) :=
    algebraMap (MvPolynomial τ F) (FractionRing (MvPolynomial τ F))
  let ιF : F →+* FractionRing (MvPolynomial τ F) := ιR.comp MvPolynomial.C
  have heval_poly_ne : MvPolynomial.aeval g F'Z.det ≠ 0 := hg.eval_ne_zero hF'Z_ne
  have heval_frac_ne : ιR (MvPolynomial.aeval g F'Z.det) ≠ 0 := by
    intro hz
    exact heval_poly_ne ((IsFractionRing.injective (MvPolynomial τ F) (FractionRing (MvPolynomial τ F)))
      (hz.trans (map_zero ιR).symm))
  have hmap_det :
      (F'Z.map (MvPolynomial.eval₂Hom ιF (fun i => ιR (g i)))).det ≠ 0 := by
    have hcomp : MvPolynomial.eval₂Hom ιF (fun i => ιR (g i)) =
        ιR.comp (MvPolynomial.aeval g).toRingHom := by
      ext x
      · simp [ιF]
      · simp
    have hdet_eq : (F'Z.map (MvPolynomial.eval₂Hom ιF (fun i => ιR (g i)))).det =
        ιR (MvPolynomial.aeval g F'Z.det) := by
      have hm := (RingHom.map_det (MvPolynomial.eval₂Hom ιF (fun i => ιR (g i))) F'Z).symm
      change (F'Z.map (MvPolynomial.eval₂Hom ιF (fun i => ιR (g i)))).det = _ at hm
      rw [hm, hcomp, RingHom.comp_apply]
      rfl
    rw [hdet_eq]
    exact heval_frac_ne
  have hres := hasConeClosedBasis_of_eval₂Hom_det_ne_zero ιF (fun i => ιR (g i)) G hdeg
    B hBsub hBbasis col hmap_det
  exact ⟨A, hres⟩

/-- A polynomial `p : MvPolynomial σ F` is a nonzero monomial term (`c * t^μ` with `c ≠ 0`). -/
def IsMonomialTerm {F σ : Type*} [Field F] (p : MvPolynomial σ F) : Prop :=
  ∃ (c : F) (μ : σ →₀ Nat), c ≠ 0 ∧ p = MvPolynomial.monomial μ c

/-- **Definition 2.8 (`BG21`, Total-Degree `D` Independent Monomial Map):**
`g : Fin N → MvPolynomial (Fin m ⊕ Fin m') F` is a total-degree `D` independent monomial map if
there exists `α : Fin m → F` such that specializing the `s`-variables to `α` sends all products
`{g(α, t)^e | monoDeg e ≤ D}` to nonzero monomials in `t` with pairwise distinct exponent tuples. -/
def IsTotalDegIndepMonomialMap {F : Type*} [Field F] {N m m' : Nat}
    (D : Nat) (g : Fin N → MvPolynomial (Fin m ⊕ Fin m') F) : Prop :=
  ∃ (α : Fin m → F) (expMap : (Fin N →₀ Nat) → (Fin m' →₀ Nat))
    (coeffMap : (Fin N →₀ Nat) → F),
    (∀ e : Fin N →₀ Nat, monoDeg e ≤ D →
      coeffMap e ≠ 0 ∧
      MvPolynomial.aeval (Sum.elim (fun j => MvPolynomial.C (α j)) MvPolynomial.X)
          (MvPolynomial.aeval g (MvPolynomial.monomial e (1 : F))) =
        MvPolynomial.monomial (expMap e) (coeffMap e)) ∧
    Set.InjOn expMap { e : Fin N →₀ Nat | monoDeg e ≤ D }

/-- **Lemma 3.3 (`BG21`, Total-Degree `Dk` Independent Monomial Map + Linear Transform `u L ∘ g`,
Fixing `p. 15` `det(F_{A,C}) → det(F_{C,[k]})`):**
Over any field `F` with `ringChar F = 0 ∨ d < ringChar F`, suppose `G : Fin k → MvPolynomial (Fin n) F`
has individual degree `≤ d` and its coefficient space `coeffSpan G` is spanned by monomials of total
degree `≤ D`. Let `L : Matrix (Fin n) (Fin N) F` have linearly independent rows, and let
`g : Fin N → MvPolynomial (Fin m ⊕ Fin m') F` be a total-degree `(D * k)` independent monomial map.
Then shifting `G` by `g'_i = u * (L *ᵥ g)_i` over `FractionRing (MvPolynomial (Fin 1 ⊕ (Fin m ⊕ Fin m')) F)`
yields a cone-closed basis (with every basis element having individual degree `≤ d`). -/
theorem lemma3_3_totalDegIndep_shift_coneClosed {F : Type*} [Field F] {n N k d D m m' : Nat}
    (hchar : ringChar F = 0 ∨ d < ringChar F)
    (G : Fin k → MvPolynomial (Fin n) F) (hdeg : HasVecIndivDegLe d G)
    (hspanD : coeffSpan G ≤ Submodule.span F
      (vecCoeff G '' { e : Fin n →₀ Nat | monoDeg e ≤ D }))
    (L : Matrix (Fin n) (Fin N) F) (hL : LinearIndependent F (fun i : Fin n => L i))
    (g : Fin N → MvPolynomial (Fin m ⊕ Fin m') F)
    (hg : IsTotalDegIndepMonomialMap (D * k) g) :
    let τ := Fin 1 ⊕ (Fin m ⊕ Fin m')
    let K := FractionRing (MvPolynomial τ F)
    let ιR : MvPolynomial τ F →+* K := algebraMap (MvPolynomial τ F) K
    let ιF : F →+* K := ιR.comp MvPolynomial.C
    let g' : Fin n → K := fun i =>
      ιR (MvPolynomial.X (Sum.inl 0) *
        ∑ j : Fin N, MvPolynomial.C (L i j) * MvPolynomial.rename Sum.inr (g j))
    ∃ A : Finset (Fin n →₀ Nat),
      IsConeClosed A ∧
      (∀ a ∈ A, ∀ i : Fin n, a i ≤ d) ∧
      IsCoeffBasis (shiftVec ιF g' G) A ∧
      HasConeClosedBasis (shiftVec ιF g' G) := by
  classical
  intro τ K ιR ιF g'
  obtain ⟨B, hBsub, hBbasis, hBmin⟩ := lemma2_2_unique_degLex_least_basis G
  -- Show `∑ e ∈ B, monoDeg e ≤ D * k` by extracting a basis `C` from `{e ∈ vecSupport G | monoDeg e ≤ D}`.
  let S_D : Finset (Fin n →₀ Nat) := (vecSupport G).filter (fun e => monoDeg e ≤ D)
  have hSD_span : Submodule.span F (vecCoeff G '' (S_D : Set (Fin n →₀ Nat))) = coeffSpan G := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨e, _, rfl⟩
      exact Submodule.subset_span ⟨e, rfl⟩
    · refine hspanD.trans (Submodule.span_le.mpr ?_)
      rintro _ ⟨e, heD, rfl⟩
      by_cases heS : e ∈ vecSupport G
      · exact Submodule.subset_span ⟨e, Finset.mem_filter.mpr ⟨heS, heD⟩, rfl⟩
      · have h0 : vecCoeff G e = 0 := by
          by_contra hnz
          exact heS ((mem_vecSupport_iff G e).mpr hnz)
        rw [h0]
        exact Submodule.zero_mem _
  have hB_deg_sum : (∑ e ∈ B, monoDeg e) ≤ D * k := by
    obtain ⟨I, hI_sub, hI_span, hI_li⟩ :=
      exists_linearIndependent F (vecCoeff G '' (S_D : Set (Fin n →₀ Nat)))
    let C : Finset (Fin n →₀ Nat) := S_D.filter fun e => vecCoeff G e ∈ I
    have hI_fin : I.Finite := (S_D.finite_toSet.image (vecCoeff G)).subset hI_sub
    let eI : I → S_D := fun v =>
      ⟨Classical.choose (hI_sub v.2), (Classical.choose_spec (hI_sub v.2)).1⟩
    have heI_eq : ∀ v : I, vecCoeff G (eI v).1 = v.1 := fun v =>
      (Classical.choose_spec (hI_sub v.2)).2
    let C' : Finset (Fin n →₀ Nat) :=
      (hI_fin.toFinset.attach).image fun v => (eI ⟨v.1, (Set.Finite.mem_toFinset hI_fin).mp v.2⟩).1
    have hC'_sub : C' ⊆ S_D := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨v, _, rfl⟩
      exact (eI ⟨v.1, (Set.Finite.mem_toFinset hI_fin).mp v.2⟩).2
    have hC'_li : LinearIndependent F (fun e : C' => vecCoeff G e.1) := by
      have hinj_eI : Function.Injective eI := by
        intro v₁ v₂ h
        exact Subtype.ext ((heI_eq v₁).symm.trans (congrArg (fun x : S_D => vecCoeff G x.1) h |>.trans (heI_eq v₂)))
      have hvec_inj : Function.Injective (fun v : I => (eI v).1) :=
        fun v₁ v₂ h => hinj_eI (Subtype.ext h)
      let f : C' → I := fun e =>
        ⟨vecCoeff G e.1, by
          have he' := e.2
          rcases Finset.mem_image.mp he' with ⟨v, hv, hev⟩
          have hvI : v.1 ∈ I := (Set.Finite.mem_toFinset hI_fin).mp v.2
          rw [← hev, heI_eq ⟨v.1, hvI⟩]
          exact hvI⟩
      have hf_inj : Function.Injective f := by
        intro x₁ x₂ h
        have hv : vecCoeff G x₁.1 = vecCoeff G x₂.1 := congrArg Subtype.val h
        rcases Finset.mem_image.mp x₁.2 with ⟨v₁, hv₁, h₁⟩
        rcases Finset.mem_image.mp x₂.2 with ⟨v₂, hv₂, h₂⟩
        have hv₁I : v₁.1 ∈ I := (Set.Finite.mem_toFinset hI_fin).mp v₁.2
        have hv₂I : v₂.1 ∈ I := (Set.Finite.mem_toFinset hI_fin).mp v₂.2
        have hvv : (⟨v₁.1, hv₁I⟩ : I) = ⟨v₂.1, hv₂I⟩ := Subtype.ext (by
          rw [← heI_eq ⟨v₁.1, hv₁I⟩, h₁, ← heI_eq ⟨v₂.1, hv₂I⟩, h₂, hv])
        exact Subtype.ext (h₁.symm.trans (congrArg (fun z : I => (eI z).1) hvv |>.trans h₂))
      have hcomp : (fun e : C' => vecCoeff G e.1) = (fun v : I => v.1) ∘ f := by
        funext e; rfl
      rw [hcomp]
      exact hI_li.comp f hf_inj
    have hC'_span : Submodule.span F (vecCoeff G '' (C' : Set (Fin n →₀ Nat))) = coeffSpan G := by
      rw [← hSD_span, ← hI_span]
      apply le_antisymm
      · refine Submodule.span_mono ?_
        rintro _ ⟨e, he, rfl⟩
        rcases Finset.mem_image.mp he with ⟨v, hv, rfl⟩
        have hvI : v.1 ∈ I := (Set.Finite.mem_toFinset hI_fin).mp v.2
        rw [heI_eq ⟨v.1, hvI⟩]
        exact hvI
      · refine Submodule.span_mono ?_
        intro v hv
        have hv' : v ∈ hI_fin.toFinset := (Set.Finite.mem_toFinset hI_fin).mpr hv
        exact ⟨(eI ⟨v, hv⟩).1, Finset.mem_image.mpr ⟨⟨v, hv'⟩, Finset.mem_attach _ _, rfl⟩,
          heI_eq ⟨v, hv⟩⟩
    have hC'_basis : IsCoeffBasis G C' := ⟨hC'_li, hC'_span⟩
    have hC'_deg_sum : (∑ e ∈ C', monoDeg e) ≤ D * k := by
      calc (∑ e ∈ C', monoDeg e)
          ≤ ∑ _e ∈ C', D := Finset.sum_le_sum fun e he => (Finset.mem_filter.mp (hC'_sub he)).2
        _ = C'.card * D := by simp [Finset.sum_const, smul_eq_mul]
        _ ≤ k * D := Nat.mul_le_mul_right D (isCoeffBasis_card_le_and_subset hC'_basis).1
        _ = D * k := Nat.mul_comm k D
    by_cases hCeq : C' = B
    · exact hCeq ▸ hC'_deg_sum
    · exact (hBmin C' hC'_basis hCeq).2.trans hC'_deg_sum
  -- Obtain `F'Z` determinant nonzero coeff at `μ₀ = mB - sA` with `monoDeg μ₀ ≤ D * k`.
  let r := B.card
  let eB : Fin r ≃ B := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
  let FB_full : Matrix (Fin r) (Fin k) F := fun i j => vecCoeff G (eB i).1 j
  have hFB_li : LinearIndependent F (fun i : Fin r => FB_full i) :=
    hBbasis.1.comp eB eB.injective
  obtain ⟨col, hFB_det⟩ := exists_full_rank_col_submatrix FB_full hFB_li
  have hFB_det' : (Matrix.of (fun i : Fin r => fun u : Fin r =>
      vecCoeff G (eB i).1 (col u))).det ≠ 0 := hFB_det
  have hZ := shiftZ_det_coeff_ne_zero hchar G hdeg B hBsub hBbasis hBmin col hFB_det'
  let A := findConeClosed B
  let eA : Fin r ≃ A :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe A).trans (lemma14_findConeClosed_card B))).symm
  let F'Z : Matrix (Fin r) (Fin r) (MvPolynomial (Fin n) F) :=
    fun i u => (shiftMap MvPolynomial.C MvPolynomial.X (G (col u))).coeff (eA i).1
  let μ₀ : Fin n →₀ Nat := (∑ e ∈ B, e) - (∑ i : Fin r, (eA i).1)
  have hμ₀_coeff : F'Z.det.coeff μ₀ ≠ 0 := hZ.2.1
  have hμ₀_deg : monoDeg μ₀ ≤ D * k := hZ.2.2.trans hB_deg_sum
  let r₀ : Nat := monoDeg μ₀
  let Q₀ : MvPolynomial (Fin n) F := F'Z.det.homogeneousComponent r₀
  have hQ₀_ne : Q₀ ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : MvPolynomial (Fin n) F => p.coeff μ₀) h0
    rw [MvPolynomial.coeff_homogeneousComponent] at hc
    have hdeg_eq : Finsupp.degree μ₀ = r₀ := by
      rw [finsupp_degree_eq_monoDeg]
    rw [hdeg_eq] at hc
    simp only [↓reduceIte] at hc
    have hz0 : (0 : MvPolynomial (Fin n) F).coeff μ₀ = 0 := rfl
    rw [hz0] at hc
    exact hμ₀_coeff hc
  -- Step 1: `Q₀(L(y))` is a nonzero polynomial in `y : Fin N → F` of total degree `≤ r₀ ≤ D * k`.
  let L_poly : Fin n → MvPolynomial (Fin N) F := fun i =>
    ∑ j : Fin N, MvPolynomial.C (L i j) * MvPolynomial.X j
  have hL_alg : IsAlgIndependent L_poly := lemma2_13_linearForms_algIndep L hL
  let P_y : MvPolynomial (Fin N) F := MvPolynomial.aeval L_poly Q₀
  have hPy_ne : P_y ≠ 0 := hL_alg.eval_ne_zero hQ₀_ne
  have hPy_deg : P_y.totalDegree ≤ D * k := by
    have hQ₀_hom : Q₀.IsHomogeneous r₀ := MvPolynomial.homogeneousComponent_isHomogeneous r₀ F'Z.det
    have hL_hom : ∀ i : Fin n, (L_poly i).IsHomogeneous 1 := by
      intro i
      refine MvPolynomial.IsHomogeneous.sum Finset.univ _ 1 fun j _ => ?_
      exact (MvPolynomial.isHomogeneous_X F j).C_mul (L i j)
    have hPy_hom : P_y.IsHomogeneous r₀ := by
      change (MvPolynomial.aeval L_poly Q₀).IsHomogeneous r₀
      have hQ_eq : Q₀ = ∑ e ∈ Q₀.support, MvPolynomial.monomial e (Q₀.coeff e) := MvPolynomial.as_sum Q₀
      rw [hQ_eq, map_sum]
      refine MvPolynomial.IsHomogeneous.sum Q₀.support _ r₀ fun e he => ?_
      have he_deg : monoDeg e = r₀ := by
        simpa [monoDeg, Finsupp.weight_apply, Finsupp.sum_fintype] using
          hQ₀_hom (MvPolynomial.mem_support_iff.mp he)
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
      have hprod_hom : (∏ i ∈ e.support, (L_poly i) ^ (e i)).IsHomogeneous (∑ i ∈ e.support, e i) := by
        induction e.support using Finset.induction_on with
        | empty => simpa using MvPolynomial.isHomogeneous_one (Fin N) F
        | @insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha]
            have hpow : ((L_poly a) ^ (e a)).IsHomogeneous (e a) := by
              simpa using (hL_hom a).pow (e a)
            exact hpow.mul ih
      have hsum_eq : (∑ i ∈ e.support, e i) = r₀ := by
        rw [← he_deg]
        unfold monoDeg
        refine Finset.sum_subset (Finset.subset_univ e.support) fun i _ hi => ?_
        exact Finsupp.notMem_support_iff.mp hi
      rw [hsum_eq] at hprod_hom
      exact hprod_hom.C_mul (Q₀.coeff e)
    rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
    intro e he
    have he_deg : e.sum (fun _ v => v) = r₀ := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using
        hPy_hom (MvPolynomial.mem_support_iff.mp he)
    omega
  -- Step 2: Evaluating `P_y` at `g(α, t)` is nonzero because distinct monomials map to distinct monomials.
  obtain ⟨α, expMap, coeffMap, hg_spec, hg_inj⟩ := hg
  let eval_α : MvPolynomial (Fin m ⊕ Fin m') F →ₐ[F] MvPolynomial (Fin m') F :=
    MvPolynomial.aeval (Sum.elim (fun j => MvPolynomial.C (α j)) MvPolynomial.X)
  let eval_gt : MvPolynomial (Fin N) F →ₐ[F] MvPolynomial (Fin m') F :=
    MvPolynomial.aeval fun j => eval_α (g j)
  have heval_gt_ne : eval_gt P_y ≠ 0 := by
    let S_supp := P_y.support
    have hS_ne : S_supp.Nonempty := MvPolynomial.support_nonempty.mpr hPy_ne
    obtain ⟨e₀, he₀⟩ := hS_ne
    have he₀_deg : monoDeg e₀ ≤ D * k :=
      (monoDeg_le_totalDegree_of_mem_support he₀).trans hPy_deg
    have hterm_mono : ∀ e ∈ S_supp,
        eval_gt (MvPolynomial.monomial e (P_y.coeff e)) =
          MvPolynomial.monomial (expMap e) (P_y.coeff e * coeffMap e) := by
      intro e he
      have he_deg : monoDeg e ≤ D * k :=
        (monoDeg_le_totalDegree_of_mem_support he).trans hPy_deg
      have hspec := (hg_spec e he_deg).2
      have haeval_eq : eval_gt (MvPolynomial.monomial e (1 : F)) =
          eval_α (MvPolynomial.aeval g (MvPolynomial.monomial e (1 : F))) := by
        simp only [eval_gt, eval_α, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
          map_one, one_mul, Finsupp.prod, map_prod, map_pow]
      have hsplit : MvPolynomial.monomial e (P_y.coeff e) =
          MvPolynomial.C (P_y.coeff e) * MvPolynomial.monomial e (1 : F) := by
        rw [MvPolynomial.C_mul_monomial, mul_one]
      rw [hsplit, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, haeval_eq, hspec,
        MvPolynomial.C_mul_monomial]
    have hcoeff_exp : (eval_gt P_y).coeff (expMap e₀) = P_y.coeff e₀ * coeffMap e₀ := by
      have hsum_terms : (∑ e ∈ P_y.support, eval_gt (MvPolynomial.monomial e (P_y.coeff e))) =
          ∑ e ∈ P_y.support, MvPolynomial.monomial (expMap e) (P_y.coeff e * coeffMap e) :=
        Finset.sum_congr rfl fun e he => hterm_mono e he
      conv_lhs => rw [MvPolynomial.as_sum P_y, map_sum, hsum_terms, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single e₀]
      · simp
      · intro e he hne
        have he_deg : monoDeg e ≤ D * k := (monoDeg_le_totalDegree_of_mem_support he).trans hPy_deg
        have hne_exp : expMap e ≠ expMap e₀ := fun heq => hne (hg_inj he_deg he₀_deg heq)
        simp [MvPolynomial.coeff_monomial, hne_exp]
      · intro h; exact absurd he₀ h
    intro h0
    rw [h0] at hcoeff_exp
    have hz0 : (0 : MvPolynomial (Fin m') F).coeff (expMap e₀) = 0 := rfl
    rw [hz0] at hcoeff_exp
    have hpe₀ : P_y.coeff e₀ ≠ 0 := MvPolynomial.mem_support_iff.mp he₀
    have hc₀ : coeffMap e₀ ≠ 0 := (hg_spec e₀ he₀_deg).1
    exact mul_ne_zero hpe₀ hc₀ hcoeff_exp.symm
  -- Step 3: Lift nonzeroness of `Q₀(L(g(α, t)))` to `u^{r₀}`-coefficient of `F'Z.det(u • L(g(s, t)))`.
  let Lg_poly : Fin n → MvPolynomial (Fin m ⊕ Fin m') F := fun i =>
    ∑ j : Fin N, MvPolynomial.C (L i j) * g j
  let uLg_tau : Fin n → MvPolynomial τ F := fun i =>
    MvPolynomial.X (Sum.inl 0) * MvPolynomial.rename Sum.inr (Lg_poly i)
  have hDet_uLg_ne : MvPolynomial.aeval uLg_tau F'Z.det ≠ 0 := by
    let φ_spec : MvPolynomial τ F →+* MvPolynomial (Fin m') (MvPolynomial (Fin 1) F) :=
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C) fun v =>
        match v with
        | Sum.inl 0 => MvPolynomial.C (MvPolynomial.X 0)
        | Sum.inr (Sum.inl j) => MvPolynomial.C (MvPolynomial.C (α j))
        | Sum.inr (Sum.inr j) => MvPolynomial.X j
    have hren_spec : ∀ P : MvPolynomial (Fin m ⊕ Fin m') F,
        φ_spec (MvPolynomial.rename Sum.inr P) =
          MvPolynomial.map MvPolynomial.C (eval_α P) := by
      intro P
      have heq : φ_spec.comp (MvPolynomial.rename Sum.inr).toRingHom =
          (MvPolynomial.map (MvPolynomial.C : F →+* MvPolynomial (Fin 1) F)).comp eval_α.toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [φ_spec, MvPolynomial.algebraMap_eq]
        · intro w
          cases w with
          | inl j => dsimp only [eval_α]; simp [φ_spec]
          | inr j => dsimp only [eval_α]; simp [φ_spec]
      exact DFunLike.congr_fun heq P
    have hcomp_eval : ∀ Q : MvPolynomial (Fin n) F,
        φ_spec (MvPolynomial.aeval uLg_tau Q) =
          MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
            (fun i => MvPolynomial.C (MvPolynomial.X 0) *
              MvPolynomial.map MvPolynomial.C (eval_α (Lg_poly i))) Q := by
      intro Q
      have heq : φ_spec.comp (MvPolynomial.aeval uLg_tau).toRingHom =
          MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
            (fun i => MvPolynomial.C (MvPolynomial.X 0) *
              MvPolynomial.map MvPolynomial.C (eval_α (Lg_poly i))) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [φ_spec]
        · intro i
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            MvPolynomial.aeval_X, MvPolynomial.eval₂Hom_X']
          simp only [uLg_tau, map_mul, φ_spec, MvPolynomial.eval₂Hom_X']
          rw [hren_spec (Lg_poly i)]
      exact DFunLike.congr_fun heq Q
    intro h0
    have hφ0 := congrArg φ_spec h0
    rw [map_zero, hcomp_eval] at hφ0
    -- Extract the `X_0^{r₀}` coefficient in `Fin 1` across `MvPolynomial (Fin m') (MvPolynomial (Fin 1) F)`.
    let coeff_ur0 (P : MvPolynomial (Fin m') (MvPolynomial (Fin 1) F)) : MvPolynomial (Fin m') F :=
      ∑ e ∈ P.support, MvPolynomial.monomial e ((P.coeff e).coeff (Finsupp.single 0 r₀))
    have hcoeff_ur0 : ∀ (Q : MvPolynomial (Fin n) F),
        coeff_ur0 (MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
          (fun i => MvPolynomial.C (MvPolynomial.X (0 : Fin 1)) *
            MvPolynomial.map MvPolynomial.C (eval_α (Lg_poly i))) Q) =
        MvPolynomial.aeval (fun i => eval_α (Lg_poly i))
          (Q.homogeneousComponent r₀) := by
      intro Q
      let v : Fin n → MvPolynomial (Fin m') F := fun i => eval_α (Lg_poly i)
      let w : Fin n → MvPolynomial (Fin m') (MvPolynomial (Fin 1) F) := fun i =>
        MvPolynomial.C (MvPolynomial.X (0 : Fin 1)) * MvPolynomial.map MvPolynomial.C (v i)
      have hcoeff_single : ∀ P e,
          (coeff_ur0 P).coeff e = (P.coeff e).coeff (Finsupp.single 0 r₀) := by
        intro P e
        unfold coeff_ur0
        rw [MvPolynomial.coeff_sum]
        by_cases hmem : e ∈ P.support
        · rw [Finset.sum_eq_single e]
          · simp
          · intro b _ hne; simp [MvPolynomial.coeff_monomial, hne]
          · intro h; exact absurd hmem h
        · rw [Finset.sum_eq_zero, MvPolynomial.notMem_support_iff.mp hmem]
          simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
          intro b hb
          have hne : b ≠ e := fun h => hmem (h ▸ hb)
          simp [MvPolynomial.coeff_monomial, hne]
      have h_lin : ∀ a b : MvPolynomial (Fin m') (MvPolynomial (Fin 1) F),
          coeff_ur0 (a + b) = coeff_ur0 a + coeff_ur0 b := by
        intro a b
        ext e
        simp only [hcoeff_single, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      have hQ_decomp : Q = ∑ d' ∈ Q.support.image monoDeg, Q.homogeneousComponent d' := by
        have h1 := MvPolynomial.sum_homogeneousComponent Q
        symm
        calc (∑ d' ∈ Q.support.image monoDeg, Q.homogeneousComponent d')
            = ∑ d' ∈ Finset.range (Q.totalDegree + 1), Q.homogeneousComponent d' := by
                refine Finset.sum_subset ?_ ?_
                · intro d' hd'
                  rcases Finset.mem_image.mp hd' with ⟨e, he, rfl⟩
                  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (monoDeg_le_totalDegree_of_mem_support he))
                · intro d' _ hnot
                  ext e
                  rw [MvPolynomial.coeff_homogeneousComponent]
                  split_ifs with hdeg
                  · by_contra hne
                    have hmem : e ∈ Q.support := MvPolynomial.mem_support_iff.mpr hne
                    have hde : monoDeg e = d' := by
                      rw [finsupp_degree_eq_monoDeg] at hdeg
                      exact hdeg
                    exact hnot (Finset.mem_image.mpr ⟨e, hmem, hde⟩)
                  · rfl
          _ = Q := h1
      conv_lhs => rw [hQ_decomp, map_sum]
      have h_hom_eval : ∀ (d' : Nat) (H : MvPolynomial (Fin n) F), H.IsHomogeneous d' →
          MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C) w H =
            MvPolynomial.C (MvPolynomial.X (0 : Fin 1) ^ d') *
              MvPolynomial.map MvPolynomial.C (MvPolynomial.aeval v H) := by
        intro d' H hH
        conv_lhs => rw [MvPolynomial.as_sum H, map_sum]
        have hterm : ∀ e ∈ H.support,
            MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C) w (MvPolynomial.monomial e (H.coeff e)) =
              MvPolynomial.C (MvPolynomial.X (0 : Fin 1) ^ d') *
                MvPolynomial.map MvPolynomial.C (MvPolynomial.aeval v (MvPolynomial.monomial e (H.coeff e))) := by
          intro e he
          have he_deg : monoDeg e = d' := by
            have hm := hH (MvPolynomial.mem_support_iff.mp he)
            rw [finsupp_weight_one_eq_monoDeg] at hm
            exact hm
          simp only [MvPolynomial.monomial_eq, map_mul, map_prod, map_pow, MvPolynomial.eval₂Hom_C,
            MvPolynomial.eval₂Hom_X', RingHom.comp_apply, Finsupp.prod, MvPolynomial.aeval_C,
            MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X, w, MvPolynomial.map_C]
          simp_rw [mul_pow]
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← map_pow]
          have hsum_eq : (∑ i ∈ e.support, e i) = d' := by
            rw [← he_deg]; unfold monoDeg
            exact Finset.sum_subset (Finset.subset_univ e.support) fun i _ hi =>
              Finsupp.notMem_support_iff.mp hi
          rw [hsum_eq, map_pow]
          ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← map_sum, ← map_sum, ← MvPolynomial.as_sum H]
      have h_coeff_hom : ∀ d' : Nat,
          coeff_ur0 (MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C) w (Q.homogeneousComponent d')) =
            if d' = r₀ then MvPolynomial.aeval v (Q.homogeneousComponent d') else 0 := by
        intro d'
        rw [h_hom_eval d' _ (MvPolynomial.homogeneousComponent_isHomogeneous d' Q)]
        ext e
        rw [hcoeff_single, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
          MvPolynomial.X_pow_eq_monomial, mul_comm, MvPolynomial.C_mul_monomial,
          MvPolynomial.coeff_monomial]
        by_cases hdr : d' = r₀
        · subst hdr; simp
        · have hne : Finsupp.single (0 : Fin 1) d' ≠ Finsupp.single 0 r₀ := by
            intro h; exact hdr (by simpa using DFunLike.congr_fun h 0)
          simp [hne, hdr]
      have h_lin_sum : ∀ (S : Finset Nat) (F_map : Nat → MvPolynomial (Fin m') (MvPolynomial (Fin 1) F)),
          coeff_ur0 (∑ d' ∈ S, F_map d') = ∑ d' ∈ S, coeff_ur0 (F_map d') := by
        intro S F_map
        induction S using Finset.induction_on with
        | empty => ext e; simp [hcoeff_single]
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, h_lin, ih]
      rw [h_lin_sum, Finset.sum_congr rfl fun d' _ => h_coeff_hom d']
      by_cases hr₀_mem : r₀ ∈ Q.support.image monoDeg
      · rw [Finset.sum_eq_single r₀]
        · simp only [↓reduceIte]; rfl
        · intro d' _ hne; simp [hne]
        · intro h; exact absurd hr₀_mem h
      · have hQ₀_zero : Q.homogeneousComponent r₀ = 0 := by
          ext e
          rw [MvPolynomial.coeff_homogeneousComponent]
          split_ifs with hdeg
          · by_contra hne
            have hmem : e ∈ Q.support := MvPolynomial.mem_support_iff.mpr hne
            have hde : monoDeg e = r₀ := by
              rw [finsupp_degree_eq_monoDeg] at hdeg
              exact hdeg
            exact hr₀_mem (Finset.mem_image.mpr ⟨e, hmem, hde⟩)
          · rfl
        rw [hQ₀_zero, map_zero]
        refine Finset.sum_eq_zero fun d' hd' => ?_
        have hne : d' ≠ r₀ := fun h => hr₀_mem (h ▸ hd')
        simp [hne]
    have hcoeff0 := congrArg coeff_ur0 hφ0
    have hcoeff_zero : coeff_ur0 0 = 0 := by
      ext e; simp [coeff_ur0]
    rw [hcoeff_zero, hcoeff_ur0] at hcoeff0
    change MvPolynomial.aeval (fun i => eval_α (Lg_poly i)) Q₀ = 0 at hcoeff0
    have hcomp_gt :
        MvPolynomial.aeval (fun i => eval_α (Lg_poly i)) Q₀ = eval_gt P_y := by
      change MvPolynomial.aeval (fun i => eval_α (Lg_poly i)) Q₀ =
        eval_gt (MvPolynomial.aeval L_poly Q₀)
      have heq :
          (MvPolynomial.aeval (R := F) (fun i => eval_α (Lg_poly i))).toRingHom =
            eval_gt.toRingHom.comp (MvPolynomial.aeval (R := F) L_poly).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [eval_gt]
        · intro i
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            MvPolynomial.aeval_X, eval_gt, L_poly, Lg_poly, map_sum, map_mul,
            MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
          simp [eval_α]
      exact DFunLike.congr_fun heq Q₀
    rw [hcomp_gt] at hcoeff0
    exact heval_gt_ne hcoeff0
  have hDet_K_ne : ιR (MvPolynomial.aeval uLg_tau F'Z.det) ≠ 0 := by
    intro hz
    exact hDet_uLg_ne ((IsFractionRing.injective (MvPolynomial τ F) K) (hz.trans (map_zero ιR).symm))
  have hmap_det : (F'Z.map (MvPolynomial.eval₂Hom ιF g')).det ≠ 0 := by
    have hcomp : MvPolynomial.eval₂Hom ιF g' = ιR.comp (MvPolynomial.aeval uLg_tau).toRingHom := by
      ext x
      · simp [ιF]
      · simp [g', uLg_tau, Lg_poly]
    have hdet_eq : (F'Z.map (MvPolynomial.eval₂Hom ιF g')).det =
        ιR (MvPolynomial.aeval uLg_tau F'Z.det) := by
      have hm := (RingHom.map_det (MvPolynomial.eval₂Hom ιF g') F'Z).symm
      change (F'Z.map (MvPolynomial.eval₂Hom ιF g')).det = _ at hm
      rw [hm, hcomp, RingHom.comp_apply]
      rfl
    rw [hdet_eq]
    exact hDet_K_ne
  have hres := hasConeClosedBasis_of_eval₂Hom_det_ne_zero ιF g' G hdeg B hBsub hBbasis col hmap_det
  exact ⟨A, hres⟩

end ConeClosedByShift

end PNP.BG21AlgIndepShiftCore
