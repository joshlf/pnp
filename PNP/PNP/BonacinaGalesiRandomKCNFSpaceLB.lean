/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.Field.ZMod
import PNP.BonacinaGalesiMatchingFamiliesCore
import PNP.BonacinaGalesiPHPAndGraphSpaceLB
import PNP.RandomKCNFExpansionConcentrationCore
import PNP.BoundaryExpanderKCNFCore
import PNP.AlgebraicVsSemiAlgebraicSpaceAtlas

/-!
# Bonacina–Galesi Linear `PCR` Monomial Space for Boundary-Expander & Random `k`-CNFs (`k ≥ 4`)

Instantiates the Bonacina–Galesi (*J. ACM* 62(3):23, 2015, `doi:10.1145/2699438`) rational-expansion
online-matching engine from `PNP.BonacinaGalesiMatchingFamiliesCore` on boundary-expander and
random `k`-CNFs (`k ≥ 4`), and proves sharp Resolution vs. `PCR_F` space separations:

1. **Rational-Expander & Boundary-Expander `k`-CNF All-Field `PCR_F` Monomial Space (`Section 1`):**
   - `bg_pcr_cnf_rat_expander_monomial_space_lb`: any `cnf : CNF n` whose clause-variable incidence
     is a rational `(2 * s, 2 + p / q)`-bipartite expander (`1 ≤ p`, `1 ≤ q`) requires
     `(((p * s) / q) + 6) / 8 < pcrMonomialSpace π` over every `[Field F]`.
   - `bg_pcr_kcnf_frac_boundary_expander_monomial_space_lb`: any `F : KCNF n k m` with fractional
     boundary expansion `IsFracBoundaryExpander (kcnfMatrix F) r cNum cDen` (`2 * cDen < cNum`)
     requires `Ω(r)` `PCR_F` monomial space over every `[Field F]`.
   - `bg_pcr_kcnf_not_badVertexExp_monomial_space_lb`: for every `k ≥ 4`, any `F : KCNF n k m`
     outside `badVertexExpKCNFs n k m r 1 8` has rational `(r, 2 + 7 / 8)` vertex expansion and
     requires `(((7 * (r / 2)) / 8) + 6) / 8 < pcrMonomialSpace π` over every `[Field F]`.

2. **High-Probability Linear `Ω(n)` All-Field `PCR_F` Space for Random `k`-CNFs (`k ≥ 4`, `Section 2`):**
   - `bg_pcr_random_kcnf_whp_linear_monomial_space_lb`: for every `k ≥ 4`, density `Δ` satisfying
     `(2 : ℝ) ^ k * Real.log 2 ≤ (Δ : ℝ)`, and `n ≥ 1`, with probability `1 - O(1 / n)` over
     `KCNF n k (Δ * n)`, a random `k`-CNF `F` is simultaneously unsatisfiable, an
     `(expLinRadius k Δ n, k - 3)`-boundary expander, and requires linear `Ω(n)` `PCR_F` monomial
     space over **every** `[Field F]` (plus `NSSpaceProof F` and `ResSpaceProof` linear space
     corollaries).

3. **Sharp `Res` vs. `PCR_F` Space Separations (`Section 3`):**
   - Defines blackboard `PCR` line space (`cfgPCRLineSpace`, `pcrLineSpace`).
   - `pcr_f2_const_line_space_expanderTseitin3CNF`: constructs an explicit `PCRSpaceProof (ZMod 2)`
     refutation of the `3`-CNF expander Tseitin contradiction `expanderTseitin3CNF A hwt b` achieving
     **constant line space `pcrLineSpace π ≤ 5`** (with `pcr_f2_refutes_expanderTseitin3CNF`
     separately certifying linear length `O(R)` and degree `≤ 3`), sharply separating
     constant-line-space `PCR_{𝔽₂}` from `Ω(m)` Resolution clause space, `Ω(m²)` Resolution total
     literal space, AND `Ω(√m)` `PCR_{𝔽₂}` monomial space!
   - `pcr_const_monomial_space_vs_res_total_space`: constructs an explicit `CNF` family
     (`wideNegClauseCNF n`) refuted by `PCR_F` in constant monomial space `≤ 8` (and line space
     `≤ 4`) over **every** `[Field F]`, yet requiring `≥ n` Resolution total literal space.
   - `res_vs_pcr_space_separation_theorem`: unified synthesis juxtaposing constant-line-space
     `PCR_{𝔽₂}` on expander Tseitin and constant-monomial-space `PCR_F` vs. `Ω(n)` `Res` total
     space against `Ω(n)` all-field `PCR_F` monomial space on `PHP_n`, `OntoPHP_n`, `10`-CNF
     expander `GraphPHP`/`GraphOntoPHP`, and high-probability random `k`-CNFs (`k ≥ 4`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BonacinaGalesiRandomKCNFSpaceLB

open PNP.FiniteSearch PNP.SATCertificate
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.IdealProofSystem
open PNP.PolynomialCalculusPHP
open PNP.BlackboardProofSpaceCore
open PNP.GalesiKolodziejczykThapenPCRSpace
open PNP.PCRShadowLocalityAndMatching
open PNP.AlgebraicPebblingSpaceCore
open PNP.ExtendedFregeTFNPWitnessing (F2Matrix f2Dot f2MatVec)
open PNP.AC02FregeWRPBarrier (rowSupport)
open PNP.ABSRWGenerator
open PNP.HrubesPudlakRandomCNFCPLB
open PNP.RandomKCNFExpansionConcentrationCore
open PNP.AlgebraicVsSemiAlgebraicSpaceAtlas
open PNP.BonacinaGalesiMatchingFamiliesCore
open PNP.BonacinaGalesiPHPAndGraphSpaceLB

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ## Section 1: Rational-Expander & Boundary-Expander `k`-CNF All-Field `PCR_F` Monomial Space -/

/-- Variable incidence `Finset` of clause index `ci : Fin cnf.length` in `cnf : CNF n`. -/
def cnfClauseVars {n : Nat} (cnf : CNF n) (ci : Fin cnf.length) : Finset (Fin n) :=
  clauseVarFinset cnf[ci]

/-- **Rational-Expander CNF All-Field `PCR` Monomial-Space Lower Bound
(`bg_pcr_cnf_rat_expander_monomial_space_lb`):**
If the clause-variable incidence graph `cnfClauseVars cnf` is a rational `(2 * s, 2 + p / q)`-bipartite
expander (`1 ≤ p`, `1 ≤ q`), then over EVERY field `[Field F]`, every `PCRSpaceProof F cnf`
requires `(((p * s) / q) + 6) / 8 < pcrMonomialSpace π`. -/
theorem bg_pcr_cnf_rat_expander_monomial_space_lb {F : Type} [Field F] {n s p q : Nat}
    {cnf : CNF n} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hexp : IsRatBipartiteExpander (cnfClauseVars cnf) (2 * s) 2 p q)
    (π : PCRSpaceProof F cnf) :
    (((p * s) / q) + 6) / 8 < pcrMonomialSpace π := by
  classical
  let S := boolCoordSpace n
  let pickLit : ∀ (ci : Fin cnf.length) (v : Fin n), v ∈ cnfClauseVars cnf ci → Lit n :=
    fun ci v hv => Classical.choose (mem_clauseVarFinset_iff.mp hv)
  let cov : ∀ (ci : Fin cnf.length) (v : Fin n), v ∈ cnfClauseVars cnf ci → S.Val v → Prop :=
    fun ci v hv b => b = (pickLit ci v hv).sign
  have hcov_ne : ∀ (ci : Fin cnf.length) (v : Fin n) (hv : v ∈ cnfClauseVars cnf ci),
      ∃ b : S.Val v, cov ci v hv b := fun ci v hv => ⟨(pickLit ci v hv).sign, rfl⟩
  refine bg_rat_expander_pcr_monomial_space_lb (S := S) (inc := cnfClauseVars cnf)
    hp hq hexp cov hcov_ne ?_ π
  intro c hc
  right
  obtain ⟨idx, hlt, rfl⟩ := List.mem_iff_getElem.mp hc
  refine ⟨⟨idx, hlt⟩, fun v hv ω hval => ?_⟩
  have hspec := Classical.choose_spec (mem_clauseVarFinset_iff.mp hv)
  rw [Clause.eval_eq_true_iff]
  refine ⟨pickLit ⟨idx, hlt⟩ v hv, hspec.1, ?_⟩
  dsimp only [Lit.eval, S, boolCoordSpace]
  rw [hspec.2, hval]
  exact beq_self_eq_true _

/-- Exact length of `F.toCNF` for `F : KCNF n k m`. -/
theorem kcnf_toCNF_length {n k m : Nat} (F : KCNF n k m) :
    F.toCNF.length = m := by
  simp [KCNF.toCNF]

/-- Every clause of `F.toCNF` has width at most `k`. -/
theorem kcnf_toCNF_cnfWidth_le {n k m : Nat} (F : KCNF n k m) :
    cnfWidth F.toCNF ≤ k := by
  have hall : ∀ c ∈ F.toCNF, clauseWidth c ≤ k := by
    intro c hc
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    exact le_trans (clauseWidth_le_length _) (by simp [KClause.toClause])
  dsimp only [cnfWidth]
  suffices h : ∀ (cs : List (Clause n)) (init : Nat), init ≤ k →
      (∀ c ∈ cs, clauseWidth c ≤ k) →
      cs.foldl (fun acc c => max acc (clauseWidth c)) init ≤ k from
    h F.toCNF 0 (Nat.zero_le _) hall
  intro cs init hinit hcs
  induction cs generalizing init with
  | nil => exact hinit
  | cons c cs ih =>
      exact ih (max init (clauseWidth c)) (max_le hinit (hcs c List.mem_cons_self))
        (fun d hd => hcs d (List.mem_cons_of_mem c hd))

private def kcnfToIdx {n k m : Nat} (F : KCNF n k m) (ci : Fin F.toCNF.length) : Fin m :=
  ⟨ci.val, lt_of_lt_of_eq ci.isLt (kcnf_toCNF_length F)⟩

/-- Mapping clause indices `Fin F.toCNF.length` to `Fin m` identifies `cnfClauseVars F.toCNF`
with `kcnfRowVars F`. -/
theorem cnfClauseVars_kcnf_eq {n k m : Nat} (F : KCNF n k m) (ci : Fin F.toCNF.length) :
    cnfClauseVars F.toCNF ci = kcnfRowVars F (kcnfToIdx F ci) := by
  classical
  ext v
  simp only [cnfClauseVars, mem_clauseVarFinset_iff, kcnfRowVars, Finset.mem_image,
    Finset.mem_univ, true_and]
  have hget : F.toCNF[ci] = (F (kcnfToIdx F ci)).toClause := by
    have hci : ci.val < m := (kcnfToIdx F ci).isLt
    let xs : List (Clause n) := (List.finRange m).map fun j => (F j).toClause
    have hlen : ci.val < xs.length := by simpa [xs] using hci
    have h1 : xs[ci.val]'hlen = (F (kcnfToIdx F ci)).toClause := by
      simp [xs, kcnfToIdx]
    exact h1
  rw [hget]
  constructor
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hl
    exact ⟨r, rfl⟩
  · rintro ⟨r, rfl⟩
    exact ⟨F (kcnfToIdx F ci) r, List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩, rfl⟩

/-- **Fractional Boundary-Expander `k`-CNF All-Field `PCR` Monomial-Space Lower Bound
(`bg_pcr_kcnf_frac_boundary_expander_monomial_space_lb`):**
Any `F : KCNF n k m` whose incidence matrix `kcnfMatrix F` is an `(r, cNum, cDen)`-fractional
boundary expander with `1 ≤ cDen` and `2 * cDen < cNum` (boundary expansion strictly exceeding `2`)
requires `((((cNum - 2 * cDen) * (r / 2)) / cDen) + 6) / 8 < pcrMonomialSpace π` in `PCRSpaceProof`
over EVERY `[Field F_field]`. -/
theorem bg_pcr_kcnf_frac_boundary_expander_monomial_space_lb {F_field : Type} [Field F_field]
    {n k m r cNum cDen : Nat} (F : KCNF n k m)
    (hcDen : 1 ≤ cDen) (hgt2 : 2 * cDen < cNum)
    (hbnd : IsFracBoundaryExpander (kcnfMatrix F) r cNum cDen)
    (π : PCRSpaceProof F_field F.toCNF) :
    ((((cNum - 2 * cDen) * (r / 2)) / cDen) + 6) / 8 < pcrMonomialSpace π := by
  classical
  have hrat : IsRatBipartiteExpander (cnfClauseVars F.toCNF) (2 * (r / 2)) 2 (cNum - 2 * cDen) cDen := by
    intro A hA
    have htoIdx_inj : Function.Injective (kcnfToIdx F) := fun a b h =>
      Fin.ext (by simpa [kcnfToIdx] using congrArg Fin.val h)
    let I : Finset (Fin m) := A.image (kcnfToIdx F)
    have hI_card : I.card = A.card := Finset.card_image_of_injective A htoIdx_inj
    have hI_len : I.toList.length ≤ r := by rw [Finset.length_toList, hI_card]; omega
    have hfb := hbnd I.toList (Finset.nodup_toList I) hI_len
    rw [Finset.length_toList, hI_card] at hfb
    have huniq_le_nbr : (uniqueNeighbors (kcnfMatrix F) I.toList).length ≤
        (neighbors (kcnfMatrix F) I.toList).length := by
      have hnd_u : (uniqueNeighbors (kcnfMatrix F) I.toList).Nodup :=
        (List.nodup_finRange n).filter _
      have hnd_n : (neighbors (kcnfMatrix F) I.toList).Nodup :=
        (List.nodup_finRange n).filter _
      rw [← List.toFinset_card_of_nodup hnd_u, ← List.toFinset_card_of_nodup hnd_n]
      apply Finset.card_le_card
      intro v hv
      exact List.mem_toFinset.mpr
        (uniqueNeighbors_subset_neighbors (kcnfMatrix F) I.toList (List.mem_toFinset.mp hv))
    have hbi_eq : (A.biUnion (cnfClauseVars F.toCNF)).card =
        (neighbors (kcnfMatrix F) I.toList).length := by
      rw [neighbors_kcnfMatrix_length_eq F I.toList]
      congr 1
      ext v
      simp only [Finset.mem_biUnion, cnfClauseVars_kcnf_eq, mem_kcnfSetVars_iff, kcnfRowVars,
        List.mem_toFinset, Finset.mem_toList, I, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨ci, hciA, hv⟩
        exact ⟨kcnfToIdx F ci, ⟨ci, hciA, rfl⟩, hv⟩
      · rintro ⟨i, ⟨ci, hciA, rfl⟩, hv⟩
        exact ⟨ci, hciA, hv⟩
    rw [hbi_eq]
    have hc_eq : 2 * cDen + (cNum - 2 * cDen) = cNum := by omega
    rw [hc_eq]
    exact le_trans hfb (Nat.mul_le_mul_left cDen huniq_le_nbr)
  exact bg_pcr_cnf_rat_expander_monomial_space_lb (by omega) hcDen hrat π

/-- **Bonacina–Galesi `k ≥ 4` Vertex-Expansion `PCR` Monomial-Space Lower Bound
(`bg_pcr_kcnf_not_badVertexExp_monomial_space_lb`):**
For EVERY `k ≥ 4` and EVERY `F : KCNF n k m` outside `badVertexExpKCNFs n k m r 1 8`,
`F.toCNF` has rational `(r, 2 + 7 / 8)` vertex expansion and therefore over EVERY `[Field F_field]`:
1. Every `PCRSpaceProof F_field F.toCNF` requires `(((7 * (r / 2)) / 8) + 6) / 8 < pcrMonomialSpace π`;
2. Every `NSSpaceProof F_field F.toCNF` requires `(((7 * (r / 2)) / 8) + 6) / 8 < nsMonomialSpace π + 6`;
3. Every `ResSpaceProof F.toCNF` requires `(((7 * (r / 2)) / 8) + 6) / 8 < resClauseSpace π + 6`. -/
theorem bg_pcr_kcnf_not_badVertexExp_monomial_space_lb {n k m r : Nat}
    {F : KCNF n k m} (hk : 4 ≤ k)
    (hgood : F ∉ badVertexExpKCNFs n k m r 1 8) :
    (∀ (F_field : Type) [Field F_field] (π : PCRSpaceProof F_field F.toCNF),
      (((7 * (r / 2)) / 8) + 6) / 8 < pcrMonomialSpace π) ∧
    (∀ (F_field : Type) [Field F_field] (π : NSSpaceProof F_field F.toCNF),
      (((7 * (r / 2)) / 8) + 6) / 8 < nsMonomialSpace π + 6) ∧
    (∀ π : ResSpaceProof F.toCNF,
      (((7 * (r / 2)) / 8) + 6) / 8 < resClauseSpace π + 6) := by
  classical
  have hrat : IsRatBipartiteExpander (cnfClauseVars F.toCNF) (2 * (r / 2)) 2 7 8 := by
    intro A hA
    by_cases hA0 : A.card = 0
    · rw [hA0]; simp
    · have htoIdx_inj : Function.Injective (kcnfToIdx F) := fun a b h =>
        Fin.ext (by simpa [kcnfToIdx] using congrArg Fin.val h)
      let I : Finset (Fin m) := A.image (kcnfToIdx F)
      have hI_card : I.card = A.card := Finset.card_image_of_injective A htoIdx_inj
      have hI_ne : 1 ≤ I.toList.length := by rw [Finset.length_toList, hI_card]; omega
      have hI_le : I.toList.length ≤ r := by rw [Finset.length_toList, hI_card]; omega
      have hve := badVertexExpKCNFs_complement_vertex_expansion hgood (by omega)
        (Finset.nodup_toList I) hI_ne hI_le
      rw [Finset.length_toList, hI_card] at hve
      have hbi_eq : (A.biUnion (cnfClauseVars F.toCNF)).card =
          (neighbors (kcnfMatrix F) I.toList).length := by
        rw [neighbors_kcnfMatrix_length_eq F I.toList]
        congr 1
        ext v
        simp only [Finset.mem_biUnion, cnfClauseVars_kcnf_eq, mem_kcnfSetVars_iff, kcnfRowVars,
          List.mem_toFinset, Finset.mem_toList, I, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨ci, hciA, hv⟩
          exact ⟨kcnfToIdx F ci, ⟨ci, hciA, rfl⟩, hv⟩
        · rintro ⟨i, ⟨ci, hciA, rfl⟩, hv⟩
          exact ⟨ci, hciA, hv⟩
      rw [hbi_eq]
      have h23 : 2 * 8 + 7 ≤ 8 * (k - 1) - 1 := by omega
      have hmul := Nat.mul_le_mul_right A.card h23
      omega
  have hpcr : ∀ (F_field : Type) [Field F_field] (π : PCRSpaceProof F_field F.toCNF),
      (((7 * (r / 2)) / 8) + 6) / 8 < pcrMonomialSpace π :=
    fun _ _ π => bg_pcr_cnf_rat_expander_monomial_space_lb (by omega) (by omega) hrat π
  refine ⟨hpcr, fun F_field _ π => ?_, fun π => ?_⟩
  · let sim := nsSpace_to_pcrSpace π
    exact lt_of_lt_of_le (hpcr F_field sim.1) sim.2.1
  · let sim := resSpace_to_pcrSpace Rat π
    exact lt_of_lt_of_le (hpcr Rat sim.1) sim.2.1

/-! ## Section 2: High-Probability Linear `Ω(n)` All-Field `PCR_F` Space for Random `k`-CNFs (`k ≥ 4`) -/

/-- Event of `KCNF n k (Δ * n)` that are simultaneously **unsatisfiable** and outside the bad
vertex-expansion set `badVertexExpKCNFs n k (Δ * n) (expLinRadius k Δ n) 1 8`. -/
noncomputable def goodRandomKCNFsPCRSpace (n k Δ : Nat) : Finset (KCNF n k (Δ * n)) := by
  classical
  exact (Finset.univ \ satKCNFs n k (Δ * n)) \
    badVertexExpKCNFs n k (Δ * n) (expLinRadius k Δ n) 1 8

/-- **Bonacina–Galesi High-Probability Linear All-Field `PCR` Monomial Space for Random `k`-CNFs
(`bg_pcr_random_kcnf_whp_linear_monomial_space_lb`, *J. ACM* 2015 Theorem 1.1):**
For every `n ≥ 1`, every `k ≥ 4`, and every density `Δ` above the satisfiability threshold
`(2 : ℝ) ^ k * Real.log 2 ≤ (Δ : ℝ)` (e.g., `Δ ≥ 2 ^ k · ln 2 + 1`):
1. Every `F ∈ goodRandomKCNFsPCRSpace n k Δ` is unsatisfiable, has `cnfWidth F.toCNF ≤ k`, is an
   `(expLinRadius k Δ n, k - 3)`-integer boundary expander, and over EVERY field `[Field F_field]`
   requires linear `Ω(n)` `PCR_F` monomial space
   `(((7 * (expLinRadius k Δ n / 2)) / 8) + 6) / 8 < pcrMonomialSpace π`
   (as well as linear `NS_F` monomial space and linear `Res` clause space);
2. Satisfiable formulas decay exponentially as `2 ^ (- n / unsatDecayBase k Δ)`, and the entire
   bad complement decays as `O(1 / n)`:
   `(Finset.univ \ goodRandomKCNFsPCRSpace n k Δ).card * n ≤ goodRandomKCNFBadConst k Δ * |KCNF|`. -/
theorem bg_pcr_random_kcnf_whp_linear_monomial_space_lb {n k Δ : Nat} (hn : 1 ≤ n) (hk : 4 ≤ k)
    (hΔ_thresh : (2 : ℝ) ^ k * Real.log 2 ≤ (Δ : ℝ)) :
    (∀ F ∈ goodRandomKCNFsPCRSpace n k Δ,
      F.toCNF.Unsatisfiable ∧
      cnfWidth F.toCNF ≤ k ∧
      IsBoundaryExpander (kcnfMatrix F) (expLinRadius k Δ n) (k - 3) ∧
      (∀ (F_field : Type) [Field F_field] (π : PCRSpaceProof F_field F.toCNF),
        (((7 * (expLinRadius k Δ n / 2)) / 8) + 6) / 8 < pcrMonomialSpace π) ∧
      (∀ (F_field : Type) [Field F_field] (π : NSSpaceProof F_field F.toCNF),
        (((7 * (expLinRadius k Δ n / 2)) / 8) + 6) / 8 < nsMonomialSpace π + 6) ∧
      (∀ π : ResSpaceProof F.toCNF,
        (((7 * (expLinRadius k Δ n / 2)) / 8) + 6) / 8 < resClauseSpace π + 6)) ∧
    (satKCNFs n k (Δ * n)).card * 2 ^ (n / unsatDecayBase k Δ) ≤
      Fintype.card (KCNF n k (Δ * n)) ∧
    (Finset.univ \ goodRandomKCNFsPCRSpace n k Δ).card * n ≤
      goodRandomKCNFBadConst k Δ * Fintype.card (KCNF n k (Δ * n)) := by
  classical
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hΔ_pos_R : (0 : ℝ) < (Δ : ℝ) := lt_of_lt_of_le (mul_pos (by positivity) hlog2_pos) hΔ_thresh
  have hΔ1 : 1 ≤ Δ := by
    by_contra h0
    have hΔ0 : Δ = 0 := by omega
    subst hΔ0
    norm_num at hΔ_pos_R
  have hwhp := goodRandomKCNF_simultaneous_whp (n := n) (k := k) (Δ := Δ) hn (by omega) hΔ_thresh
  refine ⟨?_, hwhp.2.1, ?_⟩
  · intro F hF
    simp only [goodRandomKCNFsPCRSpace, Finset.mem_sdiff, Finset.mem_univ, true_and] at hF
    obtain ⟨hnsat, hnbad⟩ := hF
    have hunsat : F.toCNF.Unsatisfiable := by
      intro α
      by_contra htf
      apply hnsat
      simp only [satKCNFs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨α, Bool.eq_true_of_not_eq_false htf⟩
    have hlbs := bg_pcr_kcnf_not_badVertexExp_monomial_space_lb hk hnbad
    exact ⟨hunsat, kcnf_toCNF_cnfWidth_le F,
      badVertexExpKCNFs_complement_boundaryExpander_ge4 hk hnbad,
      hlbs.1, hlbs.2.1, hlbs.2.2⟩
  · let N0 : Nat := Fintype.card (KCNF n k (Δ * n))
    let U : Nat := unsatDecayBase k Δ
    have hcov : Finset.univ \ goodRandomKCNFsPCRSpace n k Δ ⊆
        satKCNFs n k (Δ * n) ∪
          badVertexExpKCNFs n k (Δ * n) (expLinRadius k Δ n) 1 8 := by
      intro F hF
      simp only [goodRandomKCNFsPCRSpace, Finset.mem_sdiff, Finset.mem_univ, true_and,
        not_and, not_not] at hF
      by_cases hs : F ∈ satKCNFs n k (Δ * n)
      · exact Finset.mem_union_left _ hs
      · exact Finset.mem_union_right _ (hF hs)
    have hcomp_le : (Finset.univ \ goodRandomKCNFsPCRSpace n k Δ).card ≤
        (satKCNFs n k (Δ * n)).card +
          (badVertexExpKCNFs n k (Δ * n) (expLinRadius k Δ n) 1 8).card :=
      le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
    by_cases hn_big : n < 64 * U ^ 2
    · have hle : (Finset.univ \ goodRandomKCNFsPCRSpace n k Δ).card ≤ N0 := by
        simpa [N0] using Finset.card_le_card
          (Finset.sdiff_subset : Finset.univ \ goodRandomKCNFsPCRSpace n k Δ ⊆ Finset.univ)
      calc (Finset.univ \ goodRandomKCNFsPCRSpace n k Δ).card * n
          ≤ N0 * (64 * U ^ 2) := Nat.mul_le_mul hle hn_big.le
        _ ≤ goodRandomKCNFBadConst k Δ * N0 := by
            rw [Nat.mul_comm]
            exact Nat.mul_le_mul_right N0 (le_max_right _ _)
    · have hn64 : 64 * U ^ 2 ≤ n := Nat.le_of_not_lt hn_big
      have hU1 : 1 ≤ U := by
        have h2k : 8 ≤ 2 ^ k := by
          calc 8 = 2 ^ 3 := by norm_num
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        have : 1 ≤ (2 ^ k - 1) ^ Δ := Nat.one_le_pow Δ _ (by omega)
        dsimp only [U, unsatDecayBase]; omega
      have hq64 : 64 * U ≤ n / U := by
        rw [Nat.le_div_iff_mul_le hU1]
        calc 64 * U * U = 64 * U ^ 2 := by ring
          _ ≤ n := hn64
      have h2pow : U * (n / U + 1) ≤ 2 ^ (n / U) := by
        have hU_le : U ≤ n / U := by omega
        have h64 : 64 ≤ n / U := le_trans (by omega) hq64
        have hsq : (n / U) * (n / U + 1) ≤ 2 ^ (n / U) := by
          clear * - h64
          generalize n / U = q at h64 ⊢
          induction q, h64 using Nat.le_induction with
          | base => decide
          | succ q hq ih =>
              have hstep : (q + 1) * (q + 2) ≤ 2 * (q * (q + 1)) := by nlinarith
              calc (q + 1) * (q + 1 + 1) = (q + 1) * (q + 2) := by ring_nf
                _ ≤ 2 * (q * (q + 1)) := hstep
                _ ≤ 2 * 2 ^ q := Nat.mul_le_mul_left 2 ih
                _ = 2 ^ (q + 1) := by rw [Nat.pow_succ]; ring
        exact le_trans (Nat.mul_le_mul_right (n / U + 1) hU_le) hsq
      have hn_le_2pow : n ≤ 2 ^ (n / U) := by
        have hrem : n % U < U := Nat.mod_lt n hU1
        have hsum : U * (n / U) + n % U = n := Nat.div_add_mod n U
        have hlt : n < U * (n / U + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
        exact le_trans hlt.le h2pow
      have hsat_n : (satKCNFs n k (Δ * n)).card * n ≤ N0 :=
        le_trans (Nat.mul_le_mul_left _ hn_le_2pow) hwhp.2.1
      have hbad_n := badVertexExpKCNFs_card_linear_O_inv_n (n := n) (k := k) (m := Δ * n) (Δ := Δ)
        (by omega) hn hΔ1 (le_refl _)
      calc (Finset.univ \ goodRandomKCNFsPCRSpace n k Δ).card * n
          ≤ ((satKCNFs n k (Δ * n)).card +
              (badVertexExpKCNFs n k (Δ * n) (expLinRadius k Δ n) 1 8).card) * n :=
            Nat.mul_le_mul_right n hcomp_le
        _ = (satKCNFs n k (Δ * n)).card * n +
              (badVertexExpKCNFs n k (Δ * n) (expLinRadius k Δ n) 1 8).card * n := Nat.add_mul _ _ _
        _ ≤ N0 + expBadConst k Δ * N0 := Nat.add_le_add hsat_n hbad_n
        _ = (expBadConst k Δ + 1) * N0 := by ring
        _ ≤ goodRandomKCNFBadConst k Δ * N0 :=
            Nat.mul_le_mul_right N0 (le_max_left _ _)

/-! ## Section 3: Sharp `Res` vs. `PCR_F` Space Separations (Line, Monomial, & Total Space) -/

/-- Line space (number of polynomials simultaneously stored) of a `PCR` blackboard configuration. -/
def cfgPCRLineSpace {F : Type} {m : Nat} (cfg : List (SparsePoly F m)) : Nat :=
  cfg.length

/-- Peak `PCR` line space across a configuration trace. -/
def pcrTraceLineSpace {F : Type} {m : Nat} (tr : List (List (SparsePoly F m))) : Nat :=
  tr.foldl (fun acc cfg => max acc (cfgPCRLineSpace cfg)) 0

/-- Blackboard `PCR` line space `pcrLineSpace π`: maximum number of polynomials simultaneously kept
in memory during `π : PCRSpaceProof F cnf`. -/
def pcrLineSpace {F : Type} [Field F] {n : Nat} {cnf : CNF n} (π : PCRSpaceProof F cnf) : Nat :=
  pcrTraceLineSpace (pcrSpaceTrace [] π.steps)

private theorem pcrSpaceRun_append_rk {F : Type} {n : Nat}
    (cfg : List (SparsePoly F (2 * n))) (s₁ s₂ : List (PCRSpaceStep F n)) :
    pcrSpaceRun cfg (s₁ ++ s₂) = pcrSpaceRun (pcrSpaceRun cfg s₁) s₂ := by
  induction s₁ generalizing cfg with
  | nil => rfl
  | cons s ss ih => exact ih (s.next cfg)

private theorem pcrSpaceValid_append_rk {F : Type} [CommRing F] {n : Nat} {cnf : CNF n}
    (cfg : List (SparsePoly F (2 * n))) (s₁ s₂ : List (PCRSpaceStep F n))
    (h1 : pcrSpaceValid cnf cfg s₁) (h2 : pcrSpaceValid cnf (pcrSpaceRun cfg s₁) s₂) :
    pcrSpaceValid cnf cfg (s₁ ++ s₂) := by
  induction s₁ generalizing cfg with
  | nil => exact h2
  | cons s ss ih => exact ⟨h1.1, ih (s.next cfg) h1.2 h2⟩

private theorem pcrTraceLineSpace_le_of_all {F : Type} {m : Nat}
    (tr : List (List (SparsePoly F m))) (B : Nat)
    (hall : ∀ cfg ∈ tr, cfg.length ≤ B) :
    pcrTraceLineSpace tr ≤ B := by
  dsimp only [pcrTraceLineSpace, cfgPCRLineSpace]
  suffices h : ∀ (xs : List (List (SparsePoly F m))) (init : Nat), init ≤ B →
      (∀ cfg ∈ xs, cfg.length ≤ B) →
      xs.foldl (fun acc cfg => max acc cfg.length) init ≤ B from
    h tr 0 (Nat.zero_le _) hall
  intro xs init hinit hxs
  induction xs generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
      exact ih (max init x.length) (max_le hinit (hxs x List.mem_cons_self))
        (fun y hy => hxs y (List.mem_cons_of_mem x hy))

private theorem pcrSpaceTrace_append_mem {F : Type} {n : Nat}
    (cfg : List (SparsePoly F (2 * n))) (s₁ s₂ : List (PCRSpaceStep F n))
    {x : List (SparsePoly F (2 * n))} (hx : x ∈ pcrSpaceTrace cfg (s₁ ++ s₂)) :
    x ∈ pcrSpaceTrace cfg s₁ ∨ x ∈ pcrSpaceTrace (pcrSpaceRun cfg s₁) s₂ := by
  induction s₁ generalizing cfg with
  | nil => exact Or.inr hx
  | cons s ss ih =>
      simp only [List.cons_append, pcrSpaceTrace, List.mem_cons] at hx ⊢
      rcases hx with rfl | htail
      · exact Or.inl (Or.inl rfl)
      · rcases ih (s.next cfg) htail with h1 | h2
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h2

-- Exact `MvPolynomial` to `SparsePoly` canonical representation over any `[Field F]`.
private noncomputable def mvToSparseRK {F : Type} [Field F] {m : Nat}
    (p : MvPolynomial (Fin m) F) : SparsePoly F m := by
  classical
  exact p.support.toList.map fun e =>
    (p.coeff e, (List.finRange m).flatMap fun v => List.replicate (e v) v)

private theorem sparsePolyToMvPoly_mvToSparseRK {F : Type} [Field F] {m : Nat}
    (p : MvPolynomial (Fin m) F) :
    sparsePolyToMvPoly (mvToSparseRK p) = p := by
  classical
  dsimp only [mvToSparseRK, sparsePolyToMvPoly, SparsePoly.evalHom]
  rw [List.map_map]
  have hterm : ∀ e : Fin m →₀ Nat,
      MvPolynomial.C (p.coeff e) *
        ((((List.finRange m).flatMap fun v => List.replicate (e v) v).map MvPolynomial.X).prod) =
      MvPolynomial.monomial e (p.coeff e) := by
    intro e
    have hprod : ((((List.finRange m).flatMap fun v => List.replicate (e v) v).map MvPolynomial.X).prod :
        MvPolynomial (Fin m) F) = ∏ v : Fin m, MvPolynomial.X v ^ e v := by
      have hpf : ∀ {α R : Type} [CommRing R] (xs : List α) (f : α → List R),
          (xs.flatMap f).prod = (xs.map fun a => (f a).prod).prod := by
        intro α R _ xs f
        induction xs with
        | nil => simp
        | cons x xs ih => simp [List.flatMap_cons, List.prod_append, ih]
      rw [List.map_flatMap, hpf]
      have hmap : ((List.finRange m).map fun v =>
          ((List.replicate (e v) v).map (MvPolynomial.X : Fin m → MvPolynomial (Fin m) F)).prod) =
          (List.finRange m).map fun v => (MvPolynomial.X v : MvPolynomial (Fin m) F) ^ e v := by
        apply List.map_congr_left
        intro v _
        rw [List.map_replicate, List.prod_replicate]
      rw [hmap]
      clear hmap
      have hfin : ∀ (k : Nat) (f : Fin k → MvPolynomial (Fin m) F),
          ((List.finRange k).map f).prod = ∏ i : Fin k, f i := by
        intro k f
        induction k with
        | zero => simp
        | succ k ih =>
            rw [Fin.prod_univ_succ, List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
            exact congrArg (f 0 * ·) (ih fun j => f j.succ)
      exact hfin m (fun v => MvPolynomial.X v ^ e v)
    rw [hprod, MvPolynomial.monomial_eq, Finsupp.prod_of_support_subset e (Finset.subset_univ _)
      (fun v k => MvPolynomial.X v ^ k) (fun _ _ => pow_zero _)]
  have hmap_eq : (p.support.toList.map ((fun x => MvPolynomial.C x.1 * (x.2.map MvPolynomial.X).prod) ∘
      fun e => (p.coeff e, (List.finRange m).flatMap fun v => List.replicate (e v) v))) =
      p.support.toList.map (fun e => MvPolynomial.monomial e (p.coeff e)) := by
    apply List.map_congr_left
    intro e _
    exact hterm e
  rw [hmap_eq]
  have hsum_eq : (p.support.toList.map fun e => MvPolynomial.monomial e (p.coeff e)).sum =
      ∑ e ∈ p.support, MvPolynomial.monomial e (p.coeff e) := by
    rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList p.support]
    rfl
  rw [hsum_eq]
  exact (MvPolynomial.as_sum p).symm

private def posVarRK (N : Nat) (v : Fin N) : Fin (2 * N) :=
  ⟨v.val, by have := v.isLt; omega⟩

private def negVarRK (N : Nat) (v : Fin N) : Fin (2 * N) :=
  ⟨N + v.val, by have := v.isLt; omega⟩

private theorem pcrTwinLitVar_eq_pos_or_neg {N : Nat} (l : Lit N) :
    pcrTwinLitVar l = if l.sign then negVarRK N l.var else posVarRK N l.var := by
  cases l with
  | mk v s => cases s <;> rfl

-- Helper: single-step replacement of a negative twin literal `x̄_v` by `1 + x_v` over `ZMod 2`
-- on a single polynomial `cur` (starting from blackboard `[acc, cur]`, ending at `[acc, cur']`
-- while keeping blackboard length `≤ 5` and degree `≤ 3`!).
private noncomputable def f2ExpandLitStep {N : Nat} {cnf : CNF N}
    (acc cur : SparsePoly (ZMod 2) (2 * N)) (v : Fin N)
    (multVars : List (Fin (2 * N))) :
    { ss : List (PCRSpaceStep (ZMod 2) N) //
      pcrSpaceValid cnf [acc, cur] ss ∧
      (∀ m ∈ pcrSpaceTrace [acc, cur] ss, m.length ≤ 5) ∧
      ∃ cur' : SparsePoly (ZMod 2) (2 * N),
        pcrSpaceRun [acc, cur] ss = [acc, cur'] ∧
        sparsePolyToMvPoly cur' = sparsePolyToMvPoly cur +
          (multVars.map MvPolynomial.X).prod *
            (MvPolynomial.X (posVarRK N v) + MvPolynomial.X (negVarRK N v) - 1) } := by
  classical
  -- Step 1: append `twinStep v` at index 2 -> `[acc, cur, tw]` (len 3)
  let twMv : MvPolynomial (Fin (2 * N)) (ZMod 2) :=
    MvPolynomial.X (posVarRK N v) + MvPolynomial.X (negVarRK N v) - 1
  let twSp : SparsePoly (ZMod 2) (2 * N) := mvToSparseRK twMv
  let sTwin : PCRSpaceStep (ZMod 2) N := .twinStep v twSp
  -- Step 2: iteratively multiply index 2 by each variable in `multVars` (peak len 4)
  have hmulLoop : ∀ (vs : List (Fin (2 * N))) (q : SparsePoly (ZMod 2) (2 * N)),
      { p : List (PCRSpaceStep (ZMod 2) N) × SparsePoly (ZMod 2) (2 * N) //
        pcrSpaceValid cnf [acc, cur, q] p.1 ∧
        (∀ m ∈ pcrSpaceTrace [acc, cur, q] p.1, m.length ≤ 4) ∧
        pcrSpaceRun [acc, cur, q] p.1 = [acc, cur, p.2] ∧
        sparsePolyToMvPoly p.2 = (vs.map MvPolynomial.X).prod * sparsePolyToMvPoly q } := by
    intro vs
    induction vs with
    | nil =>
        intro q
        exact ⟨([], q), trivial, fun m hm => by simp [pcrSpaceTrace] at hm; subst hm; simp,
          rfl, by simp⟩
    | cons u us ih =>
        intro q
        let q1 : SparsePoly (ZMod 2) (2 * N) :=
          mvToSparseRK (MvPolynomial.X u * sparsePolyToMvPoly q)
        let s1 : PCRSpaceStep (ZMod 2) N := .mulVarStep u 2 q1
        let s2 : PCRSpaceStep (ZMod 2) N := .erase [0, 1, 3]
        have hrun12 : pcrSpaceRun [acc, cur, q] [s1, s2] = [acc, cur, q1] := by
          simp [pcrSpaceRun, PCRSpaceStep.next, s1, s2]
        have hval12 : pcrSpaceValid cnf [acc, cur, q] [s1, s2] := by
          refine ⟨⟨by simp, sparsePolyToMvPoly_mvToSparseRK _⟩, ⟨by decide, fun i hi => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
            rcases hi with rfl | rfl | rfl <;> simp [PCRSpaceStep.next, s1]⟩, trivial⟩
        obtain ⟨⟨tail, q'⟩, htv, htl, htr, htq⟩ := ih q1
        refine ⟨([s1, s2] ++ tail, q'), pcrSpaceValid_append_rk _ _ _ hval12 (hrun12.symm ▸ htv),
          ?_, by rw [pcrSpaceRun_append_rk, hrun12, htr], ?_⟩
        · intro m hm
          rcases pcrSpaceTrace_append_mem _ _ _ hm with h1 | h2
          · simp only [pcrSpaceTrace, PCRSpaceStep.next, s1, s2, List.mem_cons,
              List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl | rfl <;> simp
          · rw [hrun12] at h2; exact htl m h2
        · rw [htq, sparsePolyToMvPoly_mvToSparseRK]
          simp only [List.map_cons, List.prod_cons]
          ring
  obtain ⟨⟨mulSteps, qFin⟩, hmulVal, hmulLen, hmulRun, hmulEq⟩ := hmulLoop multVars twSp
  -- Step 3: `linCombStep 1 1 1 2 cur'` -> `[acc, cur, qFin, cur']` (len 4), `erase [0, 3]` -> len 2
  let cur' : SparsePoly (ZMod 2) (2 * N) :=
    mvToSparseRK (sparsePolyToMvPoly cur + sparsePolyToMvPoly qFin)
  let sAdd : PCRSpaceStep (ZMod 2) N := .linCombStep 1 1 1 2 cur'
  let sEr : PCRSpaceStep (ZMod 2) N := .erase [0, 3]
  have hvalAdd : pcrSpaceValid cnf [acc, cur, qFin] [sAdd, sEr] := by
    refine ⟨⟨by simp, by simp, ?_⟩, ⟨by decide, fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> simp [PCRSpaceStep.next, sAdd]⟩, trivial⟩
    rw [sparsePolyToMvPoly_mvToSparseRK]
    simp
  have hrunAdd : pcrSpaceRun [acc, cur, qFin] [sAdd, sEr] = [acc, cur'] := by
    simp [pcrSpaceRun, PCRSpaceStep.next, sAdd, sEr]
  have hrun1 : pcrSpaceRun [acc, cur] [sTwin] = [acc, cur, twSp] := rfl
  let all := [sTwin] ++ mulSteps ++ [sAdd, sEr]
  have hvalTwin : pcrSpaceValid cnf [acc, cur] [sTwin] :=
    ⟨sparsePolyToMvPoly_mvToSparseRK _, trivial⟩
  have hvalAll : pcrSpaceValid cnf [acc, cur] all := by
    refine pcrSpaceValid_append_rk _ _ _
      (pcrSpaceValid_append_rk _ _ _ hvalTwin (hrun1.symm ▸ hmulVal)) ?_
    rw [pcrSpaceRun_append_rk, hrun1, hmulRun]
    exact hvalAdd
  have hrunAll : pcrSpaceRun [acc, cur] all = [acc, cur'] := by
    dsimp only [all]
    rw [pcrSpaceRun_append_rk, pcrSpaceRun_append_rk, hrun1, hmulRun, hrunAdd]
  have hlenAll : ∀ m ∈ pcrSpaceTrace [acc, cur] all, m.length ≤ 5 := by
    intro m hm
    rcases pcrSpaceTrace_append_mem _ _ _ hm with h12 | h3
    · rcases pcrSpaceTrace_append_mem _ _ _ h12 with h1 | h2
      · simp only [pcrSpaceTrace, PCRSpaceStep.next, sTwin, List.mem_cons,
          List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl <;> simp
      · rw [hrun1] at h2; exact le_trans (hmulLen m h2) (by omega)
    · rw [pcrSpaceRun_append_rk, hrun1, hmulRun] at h3
      simp only [pcrSpaceTrace, PCRSpaceStep.next, sAdd, sEr, List.mem_cons,
        List.not_mem_nil, or_false] at h3
      rcases h3 with rfl | rfl | rfl <;> simp
  refine ⟨all, hvalAll, hlenAll, ⟨cur', hrunAll, ?_⟩⟩
  rw [sparsePolyToMvPoly_mvToSparseRK, hmulEq, sparsePolyToMvPoly_mvToSparseRK]

private theorem f2_twin_cancel {N : Nat} (a b c : MvPolynomial (Fin (2 * N)) (ZMod 2)) :
    b * c + c * (a + b - 1) = (1 + a) * c := by
  have h2 : (2 : MvPolynomial (Fin (2 * N)) (ZMod 2)) = 0 := by
    have : (2 : ZMod 2) = 0 := rfl
    rw [← map_ofNat MvPolynomial.C 2, this, map_zero]
  have h : b * c + c * (a + b - 1) - (1 + a) * c = 2 * (b * c - c) := by ring
  rw [h2, zero_mul] at h
  exact sub_eq_zero.mp h

-- Accumulate one `3`-literal clause `c = [l0, l1, l2] ∈ cnf` into `acc` (expanding all negative
-- twin variables into `1 + x_v` over `ZMod 2`), keeping line space `≤ 5`!
private noncomputable def f2AccumClause3 {N : Nat} {cnf : CNF N}
    (acc : SparsePoly (ZMod 2) (2 * N)) (l0 l1 l2 : Lit N)
    (hmem : [l0, l1, l2] ∈ cnf) :
    { ss : List (PCRSpaceStep (ZMod 2) N) //
      pcrSpaceValid cnf [acc] ss ∧
      (∀ m ∈ pcrSpaceTrace [acc] ss, m.length ≤ 5) ∧
      ∃ acc' : SparsePoly (ZMod 2) (2 * N),
        pcrSpaceRun [acc] ss = [acc'] ∧
        sparsePolyToMvPoly acc' = sparsePolyToMvPoly acc +
          (if l0.sign then (1 + MvPolynomial.X (posVarRK N l0.var)) else MvPolynomial.X (posVarRK N l0.var)) *
          (if l1.sign then (1 + MvPolynomial.X (posVarRK N l1.var)) else MvPolynomial.X (posVarRK N l1.var)) *
          (if l2.sign then (1 + MvPolynomial.X (posVarRK N l2.var)) else MvPolynomial.X (posVarRK N l2.var)) } := by
  classical
  -- Download clause `[l0, l1, l2]` -> `[acc, cSp]` (len 2)
  let cSp := pcrClausePoly (ZMod 2) [l0, l1, l2]
  let sAx : PCRSpaceStep (ZMod 2) N := .axiomClause [l0, l1, l2] cSp
  have hvalAx : pcrSpaceValid cnf [acc] [sAx] := ⟨⟨hmem, rfl⟩, trivial⟩
  have hrunAx : pcrSpaceRun [acc] [sAx] = [acc, cSp] := rfl
  have hcSp_mv : sparsePolyToMvPoly cSp =
      MvPolynomial.X (pcrTwinLitVar l0) * MvPolynomial.X (pcrTwinLitVar l1) *
        MvPolynomial.X (pcrTwinLitVar l2) := by
    rw [sparsePolyToMvPoly_pcrClausePoly]
    simp [mul_assoc]
  -- Expand literal 0 if `l0.sign = true`
  let step0 : { ss : List (PCRSpaceStep (ZMod 2) N) //
      pcrSpaceValid cnf [acc, cSp] ss ∧
      (∀ m ∈ pcrSpaceTrace [acc, cSp] ss, m.length ≤ 5) ∧
      ∃ p0 : SparsePoly (ZMod 2) (2 * N), pcrSpaceRun [acc, cSp] ss = [acc, p0] ∧
        sparsePolyToMvPoly p0 =
          (if l0.sign then 1 + MvPolynomial.X (posVarRK N l0.var) else MvPolynomial.X (posVarRK N l0.var)) *
          MvPolynomial.X (pcrTwinLitVar l1) * MvPolynomial.X (pcrTwinLitVar l2) } :=
    if h0 : l0.sign = true then
      let r := f2ExpandLitStep (cnf := cnf) acc cSp l0.var [pcrTwinLitVar l1, pcrTwinLitVar l2]
      ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.choose, r.2.2.2.choose_spec.1, by
        rw [r.2.2.2.choose_spec.2, hcSp_mv, pcrTwinLitVar_eq_pos_or_neg l0, h0]
        simp only [↓reduceIte, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        have h := f2_twin_cancel (MvPolynomial.X (posVarRK N l0.var))
          (MvPolynomial.X (negVarRK N l0.var))
          (MvPolynomial.X (pcrTwinLitVar l1) * MvPolynomial.X (pcrTwinLitVar l2))
        simpa [mul_assoc] using h⟩
    else
      ⟨[], trivial, fun m hm => by simp [pcrSpaceTrace] at hm; subst hm; simp, cSp, rfl, by
        rw [hcSp_mv, pcrTwinLitVar_eq_pos_or_neg l0]; simp [h0]⟩
  let p0 := step0.2.2.2.choose
  have hp0_run : pcrSpaceRun [acc, cSp] step0.1 = [acc, p0] := step0.2.2.2.choose_spec.1
  have hp0_mv := step0.2.2.2.choose_spec.2
  -- Expand literal 1 if `l1.sign = true`
  let e0 : MvPolynomial (Fin (2 * N)) (ZMod 2) :=
    if l0.sign then 1 + MvPolynomial.X (posVarRK N l0.var) else MvPolynomial.X (posVarRK N l0.var)
  let step1 : { ss : List (PCRSpaceStep (ZMod 2) N) //
      pcrSpaceValid cnf [acc, p0] ss ∧
      (∀ m ∈ pcrSpaceTrace [acc, p0] ss, m.length ≤ 5) ∧
      ∃ p1 : SparsePoly (ZMod 2) (2 * N), pcrSpaceRun [acc, p0] ss = [acc, p1] ∧
        sparsePolyToMvPoly p1 =
          e0 * (if l1.sign then 1 + MvPolynomial.X (posVarRK N l1.var) else MvPolynomial.X (posVarRK N l1.var)) *
          MvPolynomial.X (pcrTwinLitVar l2) } :=
    if h1 : l1.sign = true then
      if h0 : l0.sign = true then
        let rA := f2ExpandLitStep (cnf := cnf) acc p0 l1.var [pcrTwinLitVar l2]
        let p0a := rA.2.2.2.choose
        let rB := f2ExpandLitStep (cnf := cnf) acc p0a l1.var [posVarRK N l0.var, pcrTwinLitVar l2]
        let p1 := rB.2.2.2.choose
        ⟨rA.1 ++ rB.1,
          pcrSpaceValid_append_rk _ _ _ rA.2.1 (rA.2.2.2.choose_spec.1.symm ▸ rB.2.1),
          fun m hm => by
            rcases pcrSpaceTrace_append_mem _ _ _ hm with ha | hb
            · exact rA.2.2.1 m ha
            · rw [rA.2.2.2.choose_spec.1] at hb; exact rB.2.2.1 m hb,
          p1, by rw [pcrSpaceRun_append_rk, rA.2.2.2.choose_spec.1, rB.2.2.2.choose_spec.1], by
            rw [rB.2.2.2.choose_spec.2, rA.2.2.2.choose_spec.2, hp0_mv,
              pcrTwinLitVar_eq_pos_or_neg l1, h0, h1]
            simp only [e0, h0, ↓reduceIte, List.map_cons, List.map_nil, List.prod_cons,
              List.prod_nil, mul_one]
            have h := f2_twin_cancel (MvPolynomial.X (posVarRK N l1.var))
              (MvPolynomial.X (negVarRK N l1.var))
              ((1 + MvPolynomial.X (posVarRK N l0.var)) * MvPolynomial.X (pcrTwinLitVar l2))
            linear_combination h⟩
      else
        let rA := f2ExpandLitStep (cnf := cnf) acc p0 l1.var [posVarRK N l0.var, pcrTwinLitVar l2]
        ⟨rA.1, rA.2.1, rA.2.2.1, rA.2.2.2.choose, rA.2.2.2.choose_spec.1, by
          rw [rA.2.2.2.choose_spec.2, hp0_mv, pcrTwinLitVar_eq_pos_or_neg l1, h1]
          simp only [e0, h0, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
            List.prod_cons, List.prod_nil, mul_one]
          have h := f2_twin_cancel (MvPolynomial.X (posVarRK N l1.var))
            (MvPolynomial.X (negVarRK N l1.var))
            (MvPolynomial.X (posVarRK N l0.var) * MvPolynomial.X (pcrTwinLitVar l2))
          linear_combination h⟩
    else
      ⟨[], trivial, fun m hm => by simp [pcrSpaceTrace] at hm; subst hm; simp, p0, rfl, by
        rw [hp0_mv, pcrTwinLitVar_eq_pos_or_neg l1]; simp [e0, h1]⟩
  let p1 := step1.2.2.2.choose
  have hp1_run : pcrSpaceRun [acc, p0] step1.1 = [acc, p1] := step1.2.2.2.choose_spec.1
  have hp1_mv := step1.2.2.2.choose_spec.2
  -- Expand literal 2 if `l2.sign = true`: `e0 * e1` is a sum of at most `4` monomials!
  let e1 : MvPolynomial (Fin (2 * N)) (ZMod 2) :=
    if l1.sign then 1 + MvPolynomial.X (posVarRK N l1.var) else MvPolynomial.X (posVarRK N l1.var)
  let monList : List (List (Fin (2 * N))) :=
    (if l0.sign then [[], [posVarRK N l0.var]] else [[posVarRK N l0.var]]).flatMap fun m0 =>
      (if l1.sign then [[], [posVarRK N l1.var]] else [[posVarRK N l1.var]]).map fun m1 =>
        m0 ++ m1
  have hmonSum : (monList.map fun ms => (ms.map (MvPolynomial.X : Fin (2 * N) →
      MvPolynomial (Fin (2 * N)) (ZMod 2))).prod).sum = e0 * e1 := by
    dsimp only [monList, e0, e1]
    cases l0.sign <;> cases l1.sign <;> simp <;> ring
  have hfoldExpand : ∀ (ms : List (List (Fin (2 * N)))) (q : SparsePoly (ZMod 2) (2 * N)),
      { ss : List (PCRSpaceStep (ZMod 2) N) //
        pcrSpaceValid cnf [acc, q] ss ∧
        (∀ m ∈ pcrSpaceTrace [acc, q] ss, m.length ≤ 5) ∧
        ∃ q' : SparsePoly (ZMod 2) (2 * N), pcrSpaceRun [acc, q] ss = [acc, q'] ∧
          sparsePolyToMvPoly q' = sparsePolyToMvPoly q +
            (ms.map fun u => (u.map MvPolynomial.X).prod).sum *
              (MvPolynomial.X (posVarRK N l2.var) + MvPolynomial.X (negVarRK N l2.var) - 1) } := by
    intro ms
    induction ms with
    | nil =>
        intro q
        exact ⟨[], trivial, fun m hm => by simp [pcrSpaceTrace] at hm; subst hm; simp, q, rfl, by simp⟩
    | cons u us ih =>
        intro q
        let r1 := f2ExpandLitStep (cnf := cnf) acc q l2.var u
        let q1 := r1.2.2.2.choose
        let r2 := ih q1
        let q2 := r2.2.2.2.choose
        refine ⟨r1.1 ++ r2.1,
          pcrSpaceValid_append_rk _ _ _ r1.2.1 (r1.2.2.2.choose_spec.1.symm ▸ r2.2.1),
          fun m hm => by
            rcases pcrSpaceTrace_append_mem _ _ _ hm with ha | hb
            · exact r1.2.2.1 m ha
            · rw [r1.2.2.2.choose_spec.1] at hb; exact r2.2.2.1 m hb,
          q2, by rw [pcrSpaceRun_append_rk, r1.2.2.2.choose_spec.1, r2.2.2.2.choose_spec.1], by
            rw [r2.2.2.2.choose_spec.2, r1.2.2.2.choose_spec.2]
            simp only [List.map_cons, List.sum_cons]
            ring⟩
  let step2 : { ss : List (PCRSpaceStep (ZMod 2) N) //
      pcrSpaceValid cnf [acc, p1] ss ∧
      (∀ m ∈ pcrSpaceTrace [acc, p1] ss, m.length ≤ 5) ∧
      ∃ p2 : SparsePoly (ZMod 2) (2 * N), pcrSpaceRun [acc, p1] ss = [acc, p2] ∧
        sparsePolyToMvPoly p2 =
          e0 * e1 *
            (if l2.sign then 1 + MvPolynomial.X (posVarRK N l2.var)
             else MvPolynomial.X (posVarRK N l2.var)) } :=
    if h2 : l2.sign = true then
      let r := hfoldExpand monList p1
      ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.choose, r.2.2.2.choose_spec.1, by
        rw [r.2.2.2.choose_spec.2, hp1_mv, hmonSum, pcrTwinLitVar_eq_pos_or_neg l2, h2]
        simp only [↓reduceIte]
        have h := f2_twin_cancel (MvPolynomial.X (posVarRK N l2.var))
          (MvPolynomial.X (negVarRK N l2.var)) (e0 * e1)
        linear_combination h⟩
    else
      ⟨[], trivial, fun m hm => by simp [pcrSpaceTrace] at hm; subst hm; simp, p1, rfl, by
        rw [hp1_mv, pcrTwinLitVar_eq_pos_or_neg l2]; simp [e1, h2]⟩
  let p2 := step2.2.2.2.choose
  have hp2_run : pcrSpaceRun [acc, p1] step2.1 = [acc, p2] := step2.2.2.2.choose_spec.1
  have hp2_mv := step2.2.2.2.choose_spec.2
  -- Finally add `p2` into `acc` and erase back to `[acc']` (peak len 3!)
  let acc' : SparsePoly (ZMod 2) (2 * N) :=
    mvToSparseRK (sparsePolyToMvPoly acc + sparsePolyToMvPoly p2)
  let sAdd : PCRSpaceStep (ZMod 2) N := .linCombStep 1 1 0 1 acc'
  let sEr : PCRSpaceStep (ZMod 2) N := .erase [2]
  have hvalFin : pcrSpaceValid cnf [acc, p2] [sAdd, sEr] := by
    refine ⟨⟨by simp, by simp, ?_⟩, ⟨by decide, fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi
      simp [PCRSpaceStep.next, sAdd]⟩, trivial⟩
    rw [sparsePolyToMvPoly_mvToSparseRK]; simp
  have hrunFin : pcrSpaceRun [acc, p2] [sAdd, sEr] = [acc'] := by
    simp [pcrSpaceRun, PCRSpaceStep.next, sAdd, sEr]
  let all := [sAx] ++ step0.1 ++ step1.1 ++ step2.1 ++ [sAdd, sEr]
  have hrun01 : pcrSpaceRun [acc] ([sAx] ++ step0.1) = [acc, p0] := by
    rw [pcrSpaceRun_append_rk, hrunAx, hp0_run]
  have hrun012 : pcrSpaceRun [acc] ([sAx] ++ step0.1 ++ step1.1) = [acc, p1] := by
    rw [pcrSpaceRun_append_rk, hrun01, hp1_run]
  have hrun0123 : pcrSpaceRun [acc] ([sAx] ++ step0.1 ++ step1.1 ++ step2.1) = [acc, p2] := by
    rw [pcrSpaceRun_append_rk, hrun012, hp2_run]
  have hvalAll : pcrSpaceValid cnf [acc] all := by
    refine pcrSpaceValid_append_rk _ _ _ (pcrSpaceValid_append_rk _ _ _
      (pcrSpaceValid_append_rk _ _ _ (pcrSpaceValid_append_rk _ _ _ hvalAx
        (hrunAx.symm ▸ step0.2.1)) (hrun01.symm ▸ step1.2.1))
      (hrun012.symm ▸ step2.2.1)) (hrun0123.symm ▸ hvalFin)
  have hlenAll : ∀ m ∈ pcrSpaceTrace [acc] all, m.length ≤ 5 := by
    intro m hm
    rcases pcrSpaceTrace_append_mem _ _ _ hm with hpre | hfin
    · rcases pcrSpaceTrace_append_mem _ _ _ hpre with hpre2 | hs2
      · rcases pcrSpaceTrace_append_mem _ _ _ hpre2 with hpre1 | hs1
        · rcases pcrSpaceTrace_append_mem _ _ _ hpre1 with hax | hs0
          · simp only [pcrSpaceTrace, PCRSpaceStep.next, sAx, List.mem_cons,
              List.not_mem_nil, or_false] at hax
            rcases hax with rfl | rfl <;> simp
          · rw [hrunAx] at hs0; exact step0.2.2.1 m hs0
        · rw [hrun01] at hs1; exact step1.2.2.1 m hs1
      · rw [hrun012] at hs2; exact step2.2.2.1 m hs2
    · rw [hrun0123] at hfin
      simp only [pcrSpaceTrace, PCRSpaceStep.next, sAdd, sEr, List.mem_cons,
        List.not_mem_nil, or_false] at hfin
      rcases hfin with rfl | rfl | rfl <;> simp
  refine ⟨all, hvalAll, hlenAll, ⟨acc', by rw [pcrSpaceRun_append_rk, hrun0123, hrunFin], ?_⟩⟩
  rw [sparsePolyToMvPoly_mvToSparseRK, hp2_mv]

-- Accumulate one ternary parity triple `([u, v, w], t)` into `acc` in `PCR_{𝔽₂}` with line space `≤ 5`!
private noncomputable def f2AccumTriple3 {N : Nat} {cnf : CNF N}
    (acc : SparsePoly (ZMod 2) (2 * N)) (u v w : Fin N) (t : Bool)
    (hsub : ∀ c ∈ parityClausesAux [u, v, w] t, c ∈ cnf) :
    { ss : List (PCRSpaceStep (ZMod 2) N) //
      pcrSpaceValid cnf [acc] ss ∧
      (∀ m ∈ pcrSpaceTrace [acc] ss, m.length ≤ 5) ∧
      ∃ acc' : SparsePoly (ZMod 2) (2 * N),
        pcrSpaceRun [acc] ss = [acc'] ∧
        sparsePolyToMvPoly acc' = sparsePolyToMvPoly acc +
          (MvPolynomial.X (posVarRK N u) + MvPolynomial.X (posVarRK N v) +
            MvPolynomial.X (posVarRK N w) + (if t then 1 else 0)) } := by
  classical
  have h2z : ∀ x : MvPolynomial (Fin (2 * N)) (ZMod 2), x + x = 0 := fun x => by
    have h2 : (2 : MvPolynomial (Fin (2 * N)) (ZMod 2)) = 0 := by
      have : (2 : ZMod 2) = 0 := rfl
      rw [← map_ofNat MvPolynomial.C 2, this, map_zero]
    calc x + x = 2 * x := by ring
      _ = 0 := by rw [h2, zero_mul]
  let xu : MvPolynomial (Fin (2 * N)) (ZMod 2) := MvPolynomial.X (posVarRK N u)
  let xv : MvPolynomial (Fin (2 * N)) (ZMod 2) := MvPolynomial.X (posVarRK N v)
  let xw : MvPolynomial (Fin (2 * N)) (ZMod 2) := MvPolynomial.X (posVarRK N w)
  cases t with
  | false =>
      have hm1 : [⟨u, false⟩, ⟨v, false⟩, ⟨w, false⟩] ∈ cnf :=
        hsub _ (by simp [parityClausesAux])
      have hm2 : [⟨u, false⟩, ⟨v, true⟩, ⟨w, true⟩] ∈ cnf :=
        hsub _ (by simp [parityClausesAux])
      have hm3 : [⟨u, true⟩, ⟨v, false⟩, ⟨w, true⟩] ∈ cnf :=
        hsub _ (by simp [parityClausesAux])
      have hm4 : [⟨u, true⟩, ⟨v, true⟩, ⟨w, false⟩] ∈ cnf :=
        hsub _ (by simp [parityClausesAux])
      let r1 := f2AccumClause3 (cnf := cnf) acc ⟨u, false⟩ ⟨v, false⟩ ⟨w, false⟩ hm1
      let a1 := r1.2.2.2.choose
      let r2 := f2AccumClause3 (cnf := cnf) a1 ⟨u, false⟩ ⟨v, true⟩ ⟨w, true⟩ hm2
      let a2 := r2.2.2.2.choose
      let r3 := f2AccumClause3 (cnf := cnf) a2 ⟨u, true⟩ ⟨v, false⟩ ⟨w, true⟩ hm3
      let a3 := r3.2.2.2.choose
      let r4 := f2AccumClause3 (cnf := cnf) a3 ⟨u, true⟩ ⟨v, true⟩ ⟨w, false⟩ hm4
      let a4 := r4.2.2.2.choose
      have hrun12 : pcrSpaceRun [acc] (r1.1 ++ r2.1) = [a2] := by
        rw [pcrSpaceRun_append_rk, r1.2.2.2.choose_spec.1, r2.2.2.2.choose_spec.1]
      have hrun123 : pcrSpaceRun [acc] (r1.1 ++ r2.1 ++ r3.1) = [a3] := by
        rw [pcrSpaceRun_append_rk, hrun12, r3.2.2.2.choose_spec.1]
      refine ⟨r1.1 ++ r2.1 ++ r3.1 ++ r4.1,
        pcrSpaceValid_append_rk _ _ _ (pcrSpaceValid_append_rk _ _ _
          (pcrSpaceValid_append_rk _ _ _ r1.2.1 (r1.2.2.2.choose_spec.1.symm ▸ r2.2.1))
          (hrun12.symm ▸ r3.2.1)) (hrun123.symm ▸ r4.2.1),
        fun m hm => by
          rcases pcrSpaceTrace_append_mem _ _ _ hm with h123 | h4
          · rcases pcrSpaceTrace_append_mem _ _ _ h123 with h12 | h3
            · rcases pcrSpaceTrace_append_mem _ _ _ h12 with h1 | h2
              · exact r1.2.2.1 m h1
              · rw [r1.2.2.2.choose_spec.1] at h2; exact r2.2.2.1 m h2
            · rw [hrun12] at h3; exact r3.2.2.1 m h3
          · rw [hrun123] at h4; exact r4.2.2.1 m h4,
        a4, by rw [pcrSpaceRun_append_rk, hrun123, r4.2.2.2.choose_spec.1], by
          rw [r4.2.2.2.choose_spec.2, r3.2.2.2.choose_spec.2, r2.2.2.2.choose_spec.2,
            r1.2.2.2.choose_spec.2]
          simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
          have hc1 := h2z (xu * xv)
          have hc2 := h2z (xu * xw)
          have hc3 := h2z (xv * xw)
          have hc4 := h2z (xu * xv * xw)
          have hgoal : sparsePolyToMvPoly acc + xu * xv * xw + xu * (1 + xv) * (1 + xw) +
              (1 + xu) * xv * (1 + xw) + (1 + xu) * (1 + xv) * xw =
              sparsePolyToMvPoly acc + (xu + xv + xw) := by
            calc sparsePolyToMvPoly acc + xu * xv * xw + xu * (1 + xv) * (1 + xw) +
                    (1 + xu) * xv * (1 + xw) + (1 + xu) * (1 + xv) * xw
                = sparsePolyToMvPoly acc + (xu + xv + xw) +
                    (xu * xv + xu * xv) + (xu * xw + xu * xw) + (xv * xw + xv * xw) +
                    (xu * xv * xw + xu * xv * xw) + (xu * xv * xw + xu * xv * xw) := by ring
              _ = sparsePolyToMvPoly acc + (xu + xv + xw) := by
                    rw [hc1, hc2, hc3, hc4]; ring
          exact hgoal⟩
  | true =>
      have hm1 : [⟨u, false⟩, ⟨v, false⟩, ⟨w, true⟩] ∈ cnf :=
        hsub _ (by simp [parityClausesAux])
      have hm2 : [⟨u, false⟩, ⟨v, true⟩, ⟨w, false⟩] ∈ cnf :=
        hsub _ (by simp [parityClausesAux])
      have hm3 : [⟨u, true⟩, ⟨v, false⟩, ⟨w, false⟩] ∈ cnf :=
        hsub _ (by simp [parityClausesAux])
      have hm4 : [⟨u, true⟩, ⟨v, true⟩, ⟨w, true⟩] ∈ cnf :=
        hsub _ (by simp [parityClausesAux])
      let r1 := f2AccumClause3 (cnf := cnf) acc ⟨u, false⟩ ⟨v, false⟩ ⟨w, true⟩ hm1
      let a1 := r1.2.2.2.choose
      let r2 := f2AccumClause3 (cnf := cnf) a1 ⟨u, false⟩ ⟨v, true⟩ ⟨w, false⟩ hm2
      let a2 := r2.2.2.2.choose
      let r3 := f2AccumClause3 (cnf := cnf) a2 ⟨u, true⟩ ⟨v, false⟩ ⟨w, false⟩ hm3
      let a3 := r3.2.2.2.choose
      let r4 := f2AccumClause3 (cnf := cnf) a3 ⟨u, true⟩ ⟨v, true⟩ ⟨w, true⟩ hm4
      let a4 := r4.2.2.2.choose
      have hrun12 : pcrSpaceRun [acc] (r1.1 ++ r2.1) = [a2] := by
        rw [pcrSpaceRun_append_rk, r1.2.2.2.choose_spec.1, r2.2.2.2.choose_spec.1]
      have hrun123 : pcrSpaceRun [acc] (r1.1 ++ r2.1 ++ r3.1) = [a3] := by
        rw [pcrSpaceRun_append_rk, hrun12, r3.2.2.2.choose_spec.1]
      refine ⟨r1.1 ++ r2.1 ++ r3.1 ++ r4.1,
        pcrSpaceValid_append_rk _ _ _ (pcrSpaceValid_append_rk _ _ _
          (pcrSpaceValid_append_rk _ _ _ r1.2.1 (r1.2.2.2.choose_spec.1.symm ▸ r2.2.1))
          (hrun12.symm ▸ r3.2.1)) (hrun123.symm ▸ r4.2.1),
        fun m hm => by
          rcases pcrSpaceTrace_append_mem _ _ _ hm with h123 | h4
          · rcases pcrSpaceTrace_append_mem _ _ _ h123 with h12 | h3
            · rcases pcrSpaceTrace_append_mem _ _ _ h12 with h1 | h2
              · exact r1.2.2.1 m h1
              · rw [r1.2.2.2.choose_spec.1] at h2; exact r2.2.2.1 m h2
            · rw [hrun12] at h3; exact r3.2.2.1 m h3
          · rw [hrun123] at h4; exact r4.2.2.1 m h4,
        a4, by rw [pcrSpaceRun_append_rk, hrun123, r4.2.2.2.choose_spec.1], by
          rw [r4.2.2.2.choose_spec.2, r3.2.2.2.choose_spec.2, r2.2.2.2.choose_spec.2,
            r1.2.2.2.choose_spec.2]
          simp only [↓reduceIte]
          have hc1 := h2z (xu * xv)
          have hc2 := h2z (xu * xw)
          have hc3 := h2z (xv * xw)
          have hc4 := h2z (xu * xv * xw)
          have hgoal : sparsePolyToMvPoly acc + xu * xv * (1 + xw) + xu * (1 + xv) * xw +
              (1 + xu) * xv * xw + (1 + xu) * (1 + xv) * (1 + xw) =
              sparsePolyToMvPoly acc + (xu + xv + xw + 1) := by
            calc sparsePolyToMvPoly acc + xu * xv * (1 + xw) + xu * (1 + xv) * xw +
                    (1 + xu) * xv * xw + (1 + xu) * (1 + xv) * (1 + xw)
                = sparsePolyToMvPoly acc + (xu + xv + xw + 1) +
                    (xu * xv + xu * xv) + (xu * xw + xu * xw) + (xv * xw + xv * xw) +
                    (xu * xv * xw + xu * xv * xw) + (xu * xv * xw + xu * xv * xw) := by ring
              _ = sparsePolyToMvPoly acc + (xu + xv + xw + 1) := by
                    rw [hc1, hc2, hc3, hc4]; ring
          exact hgoal⟩

private theorem zmod2_sum_bool_eq_f2Dot_rk {M : Nat} (u v : Fin M → Bool) :
    (∑ i : Fin M, if (u i && v i) then (1 : ZMod 2) else 0) =
      if f2Dot u v then (1 : ZMod 2) else 0 := by
  dsimp only [f2Dot]
  have hsum : ∀ (k : Nat) (f : Fin k → ZMod 2), ((List.finRange k).map f).sum = ∑ i : Fin k, f i := by
    intro k f
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Fin.sum_univ_succ, List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
        exact congrArg (f 0 + ·) (ih fun j => f j.succ)
  rw [← hsum]
  have hgo : ∀ (l : List (Fin M)) (init : Bool),
      (if l.foldl (fun acc i => xor acc (u i && v i)) init then (1 : ZMod 2) else 0) =
        (if init then (1 : ZMod 2) else 0) +
          (l.map fun i => if u i && v i then (1 : ZMod 2) else 0).sum := by
    intro l
    induction l with
    | nil => intro init; cases init <;> rfl
    | cons x xs ih =>
        intro init
        rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
        have h2 : (1 : ZMod 2) + 1 = 0 := rfl
        cases init <;> cases (u x && v x) <;>
          simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, zero_add, add_zero]
        · rw [← add_assoc, h2, zero_add]
  have h0 := hgo (List.finRange M) false
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at h0
  exact h0.symm

/-- **Constant-Line-Space `PCR_{𝔽₂}` Refutation of Expander `Tseitin` `3`-CNF
(`pcr_f2_const_line_space_expanderTseitin3CNF`):**
For ANY exact-weight-`8` matrix `A : F2Matrix R C` and inconsistent RHS `b : Fin R → Bool`,
`expanderTseitin3CNF A hwt b` admits an explicit `PCRSpaceProof (ZMod 2)` refutation achieving
**constant line space `pcrLineSpace π ≤ 5`** (at most `5` polynomials simultaneously on the
blackboard at every step!). -/
noncomputable def pcr_f2_const_line_space_expanderTseitin3CNF {R C : Nat} (A : F2Matrix R C)
    (hwt : HasExactRowWeight A 8) (b : Fin R → Bool)
    (hnon : ∀ x : Fin C → Bool, f2MatVec A x ≠ b) :
    { π : PCRSpaceProof (ZMod 2) (expanderTseitin3CNF A hwt b) // pcrLineSpace π ≤ 5 } := by
  classical
  let N := C + 5 * R
  let cnf := expanderTseitin3CNF A hwt b
  have h2z : ∀ x : MvPolynomial (Fin (2 * N)) (ZMod 2), x + x = 0 := fun x => by
    have h2 : (2 : MvPolynomial (Fin (2 * N)) (ZMod 2)) = 0 := by
      have : (2 : ZMod 2) = 0 := rfl
      rw [← map_ofNat MvPolynomial.C 2, this, map_zero]
    calc x + x = 2 * x := by ring
      _ = 0 := by rw [h2, zero_mul]
  let rowLin : Fin R → MvPolynomial (Fin (2 * N)) (ZMod 2) := fun i =>
    (∑ j : Fin C, if A i j then MvPolynomial.X (posVarRK N (tsColVar R C j)) else 0) +
      (if b i then 1 else 0)
  have hrowStep : ∀ (i : Fin R) (acc : SparsePoly (ZMod 2) (2 * N)),
      { ss : List (PCRSpaceStep (ZMod 2) N) //
        pcrSpaceValid cnf [acc] ss ∧
        (∀ m ∈ pcrSpaceTrace [acc] ss, m.length ≤ 5) ∧
        ∃ acc' : SparsePoly (ZMod 2) (2 * N),
          pcrSpaceRun [acc] ss = [acc'] ∧
          sparsePolyToMvPoly acc' = sparsePolyToMvPoly acc + rowLin i } := by
    intro i acc
    have hblk_sub : ∀ (blk : Fin 6) (c : Clause N),
        c ∈ parityClausesAux (tsRowTriple A hwt b i blk).1 (tsRowTriple A hwt b i blk).2 → c ∈ cnf := by
      intro blk c hc
      refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
      exact List.mem_flatMap.mpr ⟨blk, List.mem_finRange blk, hc⟩
    let u0 := tsRowColVar A hwt i ⟨0, by decide⟩
    let u1 := tsRowColVar A hwt i ⟨1, by decide⟩
    let u2 := tsRowColVar A hwt i ⟨2, by decide⟩
    let u3 := tsRowColVar A hwt i ⟨3, by decide⟩
    let u4 := tsRowColVar A hwt i ⟨4, by decide⟩
    let u5 := tsRowColVar A hwt i ⟨5, by decide⟩
    let u6 := tsRowColVar A hwt i ⟨6, by decide⟩
    let u7 := tsRowColVar A hwt i ⟨7, by decide⟩
    let z0 := tsAuxVar R C i ⟨0, by decide⟩
    let z1 := tsAuxVar R C i ⟨1, by decide⟩
    let z2 := tsAuxVar R C i ⟨2, by decide⟩
    let z3 := tsAuxVar R C i ⟨3, by decide⟩
    let z4 := tsAuxVar R C i ⟨4, by decide⟩
    let r0 := f2AccumTriple3 (cnf := cnf) acc u0 u1 z0 false (hblk_sub ⟨0, by decide⟩)
    let a0 := r0.2.2.2.choose
    let r1 := f2AccumTriple3 (cnf := cnf) a0 z0 u2 z1 false (hblk_sub ⟨1, by decide⟩)
    let a1 := r1.2.2.2.choose
    let r2 := f2AccumTriple3 (cnf := cnf) a1 z1 u3 z2 false (hblk_sub ⟨2, by decide⟩)
    let a2 := r2.2.2.2.choose
    let r3 := f2AccumTriple3 (cnf := cnf) a2 z2 u4 z3 false (hblk_sub ⟨3, by decide⟩)
    let a3 := r3.2.2.2.choose
    let r4 := f2AccumTriple3 (cnf := cnf) a3 z3 u5 z4 false (hblk_sub ⟨4, by decide⟩)
    let a4 := r4.2.2.2.choose
    let r5 := f2AccumTriple3 (cnf := cnf) a4 z4 u6 u7 (b i) (hblk_sub ⟨5, by decide⟩)
    let a5 := r5.2.2.2.choose
    have hr01 : pcrSpaceRun [acc] (r0.1 ++ r1.1) = [a1] := by
      rw [pcrSpaceRun_append_rk, r0.2.2.2.choose_spec.1, r1.2.2.2.choose_spec.1]
    have hr012 : pcrSpaceRun [acc] (r0.1 ++ r1.1 ++ r2.1) = [a2] := by
      rw [pcrSpaceRun_append_rk, hr01, r2.2.2.2.choose_spec.1]
    have hr0123 : pcrSpaceRun [acc] (r0.1 ++ r1.1 ++ r2.1 ++ r3.1) = [a3] := by
      rw [pcrSpaceRun_append_rk, hr012, r3.2.2.2.choose_spec.1]
    have hr01234 : pcrSpaceRun [acc] (r0.1 ++ r1.1 ++ r2.1 ++ r3.1 ++ r4.1) = [a4] := by
      rw [pcrSpaceRun_append_rk, hr0123, r4.2.2.2.choose_spec.1]
    have hrow_eq : (MvPolynomial.X (posVarRK N u0) + MvPolynomial.X (posVarRK N u1) +
        MvPolynomial.X (posVarRK N u2) + MvPolynomial.X (posVarRK N u3) +
        MvPolynomial.X (posVarRK N u4) + MvPolynomial.X (posVarRK N u5) +
        MvPolynomial.X (posVarRK N u6) + MvPolynomial.X (posVarRK N u7) +
        (if b i then (1 : MvPolynomial (Fin (2 * N)) (ZMod 2)) else 0)) = rowLin i := by
      dsimp only [rowLin]
      congr 1
      let rs := rowSupport A i
      have hrs_len : rs.length = 8 := hwt i
      have hrs_nd : rs.Nodup := (List.nodup_finRange C).filter _
      have hsum_rs : (rs.map fun j => (MvPolynomial.X (posVarRK N (tsColVar R C j)) :
          MvPolynomial (Fin (2 * N)) (ZMod 2))).sum =
          ∑ j : Fin C, if A i j then MvPolynomial.X (posVarRK N (tsColVar R C j)) else 0 := by
        rw [← List.sum_toFinset _ hrs_nd]
        have htoF : rs.toFinset = Finset.univ.filter (fun j : Fin C => A i j = true) := by
          ext j; simp [rs, rowSupport]
        rw [htoF, Finset.sum_filter]
      rw [← hsum_rs]
      have hlist8 : ∀ (l : List (Fin C)) (hl : l.length = 8),
          (l.map fun j => (MvPolynomial.X (posVarRK N (tsColVar R C j)) :
            MvPolynomial (Fin (2 * N)) (ZMod 2))).sum =
          MvPolynomial.X (posVarRK N (tsColVar R C (l[0]'(by omega)))) +
          MvPolynomial.X (posVarRK N (tsColVar R C (l[1]'(by omega)))) +
          MvPolynomial.X (posVarRK N (tsColVar R C (l[2]'(by omega)))) +
          MvPolynomial.X (posVarRK N (tsColVar R C (l[3]'(by omega)))) +
          MvPolynomial.X (posVarRK N (tsColVar R C (l[4]'(by omega)))) +
          MvPolynomial.X (posVarRK N (tsColVar R C (l[5]'(by omega)))) +
          MvPolynomial.X (posVarRK N (tsColVar R C (l[6]'(by omega)))) +
          MvPolynomial.X (posVarRK N (tsColVar R C (l[7]'(by omega)))) := by
        intro l hl
        rcases l with _ | ⟨c0, l1⟩; · simp at hl
        rcases l1 with _ | ⟨c1, l2⟩; · simp at hl
        rcases l2 with _ | ⟨c2, l3⟩; · simp at hl
        rcases l3 with _ | ⟨c3, l4⟩; · simp at hl
        rcases l4 with _ | ⟨c4, l5⟩; · simp at hl
        rcases l5 with _ | ⟨c5, l6⟩; · simp at hl
        rcases l6 with _ | ⟨c6, l7⟩; · simp at hl
        rcases l7 with _ | ⟨c7, l8⟩; · simp at hl
        rcases l8 with _ | ⟨_, _⟩
        · simp [add_assoc]
        · simp at hl
      rw [hlist8 rs hrs_len]
      rfl
    refine ⟨r0.1 ++ r1.1 ++ r2.1 ++ r3.1 ++ r4.1 ++ r5.1,
      pcrSpaceValid_append_rk _ _ _ (pcrSpaceValid_append_rk _ _ _ (pcrSpaceValid_append_rk _ _ _
        (pcrSpaceValid_append_rk _ _ _ (pcrSpaceValid_append_rk _ _ _ r0.2.1
          (r0.2.2.2.choose_spec.1.symm ▸ r1.2.1)) (hr01.symm ▸ r2.2.1))
        (hr012.symm ▸ r3.2.1)) (hr0123.symm ▸ r4.2.1)) (hr01234.symm ▸ r5.2.1),
      fun m hm => by
        rcases pcrSpaceTrace_append_mem _ _ _ hm with h04 | h5
        · rcases pcrSpaceTrace_append_mem _ _ _ h04 with h03 | h4
          · rcases pcrSpaceTrace_append_mem _ _ _ h03 with h02 | h3
            · rcases pcrSpaceTrace_append_mem _ _ _ h02 with h01 | h2
              · rcases pcrSpaceTrace_append_mem _ _ _ h01 with h0 | h1
                · exact r0.2.2.1 m h0
                · rw [r0.2.2.2.choose_spec.1] at h1; exact r1.2.2.1 m h1
              · rw [hr01] at h2; exact r2.2.2.1 m h2
            · rw [hr012] at h3; exact r3.2.2.1 m h3
          · rw [hr0123] at h4; exact r4.2.2.1 m h4
        · rw [hr01234] at h5; exact r5.2.2.1 m h5,
      a5, by rw [pcrSpaceRun_append_rk, hr01234, r5.2.2.2.choose_spec.1], by
        rw [r5.2.2.2.choose_spec.2, r4.2.2.2.choose_spec.2, r3.2.2.2.choose_spec.2,
          r2.2.2.2.choose_spec.2, r1.2.2.2.choose_spec.2, r0.2.2.2.choose_spec.2, ← hrow_eq]
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        have hz0 := h2z (MvPolynomial.X (posVarRK N z0))
        have hz1 := h2z (MvPolynomial.X (posVarRK N z1))
        have hz2 := h2z (MvPolynomial.X (posVarRK N z2))
        have hz3 := h2z (MvPolynomial.X (posVarRK N z3))
        have hz4 := h2z (MvPolynomial.X (posVarRK N z4))
        calc sparsePolyToMvPoly acc +
                (MvPolynomial.X (posVarRK N u0) + MvPolynomial.X (posVarRK N u1) +
                  MvPolynomial.X (posVarRK N z0)) +
                (MvPolynomial.X (posVarRK N z0) + MvPolynomial.X (posVarRK N u2) +
                  MvPolynomial.X (posVarRK N z1)) +
                (MvPolynomial.X (posVarRK N z1) + MvPolynomial.X (posVarRK N u3) +
                  MvPolynomial.X (posVarRK N z2)) +
                (MvPolynomial.X (posVarRK N z2) + MvPolynomial.X (posVarRK N u4) +
                  MvPolynomial.X (posVarRK N z3)) +
                (MvPolynomial.X (posVarRK N z3) + MvPolynomial.X (posVarRK N u5) +
                  MvPolynomial.X (posVarRK N z4)) +
                (MvPolynomial.X (posVarRK N z4) + MvPolynomial.X (posVarRK N u6) +
                  MvPolynomial.X (posVarRK N u7) + (if b i then 1 else 0))
            = sparsePolyToMvPoly acc +
                (MvPolynomial.X (posVarRK N u0) + MvPolynomial.X (posVarRK N u1) +
                  MvPolynomial.X (posVarRK N u2) + MvPolynomial.X (posVarRK N u3) +
                  MvPolynomial.X (posVarRK N u4) + MvPolynomial.X (posVarRK N u5) +
                  MvPolynomial.X (posVarRK N u6) + MvPolynomial.X (posVarRK N u7) +
                  (if b i then 1 else 0)) +
                (MvPolynomial.X (posVarRK N z0) + MvPolynomial.X (posVarRK N z0)) +
                (MvPolynomial.X (posVarRK N z1) + MvPolynomial.X (posVarRK N z1)) +
                (MvPolynomial.X (posVarRK N z2) + MvPolynomial.X (posVarRK N z2)) +
                (MvPolynomial.X (posVarRK N z3) + MvPolynomial.X (posVarRK N z3)) +
                (MvPolynomial.X (posVarRK N z4) + MvPolynomial.X (posVarRK N z4)) := by ring
          _ = sparsePolyToMvPoly acc +
                (MvPolynomial.X (posVarRK N u0) + MvPolynomial.X (posVarRK N u1) +
                  MvPolynomial.X (posVarRK N u2) + MvPolynomial.X (posVarRK N u3) +
                  MvPolynomial.X (posVarRK N u4) + MvPolynomial.X (posVarRK N u5) +
                  MvPolynomial.X (posVarRK N u6) + MvPolynomial.X (posVarRK N u7) +
                  (if b i then 1 else 0)) := by rw [hz0, hz1, hz2, hz3, hz4]; ring⟩
  have hdual := f2_inconsistent_has_dual_cert A b hnon
  let u := Classical.choose hdual
  have hu_spec := Classical.choose_spec hdual
  have haccumList : ∀ (is : List (Fin R)) (acc : SparsePoly (ZMod 2) (2 * N)),
      { ss : List (PCRSpaceStep (ZMod 2) N) //
        pcrSpaceValid cnf [acc] ss ∧
        (∀ m ∈ pcrSpaceTrace [acc] ss, m.length ≤ 5) ∧
        ∃ acc' : SparsePoly (ZMod 2) (2 * N),
          pcrSpaceRun [acc] ss = [acc'] ∧
          sparsePolyToMvPoly acc' = sparsePolyToMvPoly acc +
            (is.map fun i => if u i then rowLin i else 0).sum } := by
    intro is
    induction is with
    | nil =>
        intro acc
        exact ⟨[], trivial, fun m hm => by simp [pcrSpaceTrace] at hm; subst hm; simp, acc, rfl, by simp⟩
    | cons i rest ih =>
        intro acc
        by_cases hui : u i = true
        · let r1 := hrowStep i acc
          let a1 := r1.2.2.2.choose
          let r2 := ih a1
          let a2 := r2.2.2.2.choose
          refine ⟨r1.1 ++ r2.1,
            pcrSpaceValid_append_rk _ _ _ r1.2.1 (r1.2.2.2.choose_spec.1.symm ▸ r2.2.1),
            fun m hm => by
              rcases pcrSpaceTrace_append_mem _ _ _ hm with ha | hb
              · exact r1.2.2.1 m ha
              · rw [r1.2.2.2.choose_spec.1] at hb; exact r2.2.2.1 m hb,
            a2, by rw [pcrSpaceRun_append_rk, r1.2.2.2.choose_spec.1, r2.2.2.2.choose_spec.1], by
              rw [r2.2.2.2.choose_spec.2, r1.2.2.2.choose_spec.2]
              simp only [List.map_cons, List.sum_cons, hui, ↓reduceIte]
              ring⟩
        · have huf : u i = false := Bool.eq_false_iff.mpr hui
          let r2 := ih acc
          refine ⟨r2.1, r2.2.1, r2.2.2.1, r2.2.2.2.choose, r2.2.2.2.choose_spec.1, by
            rw [r2.2.2.2.choose_spec.2]
            simp only [List.map_cons, List.sum_cons, huf, Bool.false_eq_true, ↓reduceIte, zero_add]⟩
  let accOut := haccumList (List.finRange R) []
  let s0 : PCRSpaceStep (ZMod 2) N := .zeroStep
  let allSteps := s0 :: accOut.1
  have hsum_one : ((List.finRange R).map fun i => if u i then rowLin i else 0).sum = 1 := by
    have hsumFin : ∀ (k : Nat) (f : Fin k → MvPolynomial (Fin (2 * N)) (ZMod 2)),
        ((List.finRange k).map f).sum = ∑ i : Fin k, f i := by
      intro k f
      induction k with
      | zero => simp
      | succ k ih =>
          rw [Fin.sum_univ_succ, List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
          exact congrArg (f 0 + ·) (ih fun j => f j.succ)
    rw [hsumFin]
    have hpt : (∑ i : Fin R, if u i then rowLin i else 0) =
        (∑ i : Fin R, ∑ j : Fin C, if u i && A i j then
          (MvPolynomial.X (posVarRK N (tsColVar R C j)) : MvPolynomial (Fin (2 * N)) (ZMod 2)) else 0) +
        (∑ i : Fin R, if u i && b i then (1 : MvPolynomial (Fin (2 * N)) (ZMod 2)) else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      cases hui : u i <;> simp [rowLin, hui]
    rw [hpt, Finset.sum_comm]
    have hcols : (∑ j : Fin C, ∑ i : Fin R, if u i && A i j then
        (MvPolynomial.X (posVarRK N (tsColVar R C j)) : MvPolynomial (Fin (2 * N)) (ZMod 2)) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have hf : (∑ i : Fin R, if u i && A i j then
          (MvPolynomial.X (posVarRK N (tsColVar R C j)) : MvPolynomial (Fin (2 * N)) (ZMod 2)) else 0) =
          MvPolynomial.C (∑ i : Fin R, if u i && A i j then (1 : ZMod 2) else 0) *
            MvPolynomial.X (posVarRK N (tsColVar R C j)) := by
        rw [map_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _; cases u i && A i j <;> simp
      rw [hf, zmod2_sum_bool_eq_f2Dot_rk, hu_spec.1 j]; simp
    have hconst : (∑ i : Fin R, if u i && b i then (1 : MvPolynomial (Fin (2 * N)) (ZMod 2)) else 0) = 1 := by
      have hf : (∑ i : Fin R, if u i && b i then (1 : MvPolynomial (Fin (2 * N)) (ZMod 2)) else 0) =
          MvPolynomial.C (∑ i : Fin R, if u i && b i then (1 : ZMod 2) else 0) := by
        rw [map_sum]
        apply Finset.sum_congr rfl; intro i _; cases u i && b i <;> simp
      rw [hf, zmod2_sum_bool_eq_f2Dot_rk, hu_spec.2]; simp
    rw [hcols, hconst, zero_add]
  let pFin := accOut.2.2.2.choose
  have hpFin_run : pcrSpaceRun [[]] accOut.1 = [pFin] := accOut.2.2.2.choose_spec.1
  have hpFin_mv := accOut.2.2.2.choose_spec.2
  let π : PCRSpaceProof (ZMod 2) cnf :=
    { steps := allSteps
      valid := ⟨trivial, accOut.2.1⟩
      derives_one := ⟨pFin, by
        change pFin ∈ pcrSpaceRun [[]] accOut.1
        rw [hpFin_run]; exact List.mem_cons_self, by
        rw [hpFin_mv, hsum_one]; simp [sparsePolyToMvPoly, SparsePoly.evalHom]⟩ }
  refine ⟨π, pcrTraceLineSpace_le_of_all _ 5 fun m hm => ?_⟩
  simp only [π, allSteps, pcrSpaceTrace, List.mem_cons] at hm
  rcases hm with rfl | htail
  · simp
  · exact accOut.2.2.1 m htail

/-- Wide negative clause `¬x_0 ∨ ¬x_1 ∨ ... ∨ ¬x_{n-1}` combined with positive unit clauses `x_v`
for all `v : Fin n`. -/
def wideNegClauseCNF (n : Nat) : CNF n :=
  ((List.finRange n).map fun v => ⟨v, false⟩) :: (List.finRange n).map fun v => [⟨v, true⟩]

/-- `wideNegClauseCNF n` is unsatisfiable for every `n : Nat`. -/
theorem wideNegClauseCNF_unsat (n : Nat) : (wideNegClauseCNF n).Unsatisfiable := by
  intro a
  cases hev : (wideNegClauseCNF n).eval a with
  | false => rfl
  | true =>
      exfalso
      have hall_true : ∀ v : Fin n, a v = true := by
        intro v
        have hmem : [⟨v, true⟩] ∈ wideNegClauseCNF n :=
          List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩)
        have hc := (CNF.eval_eq_true_iff _ a).mp hev _ hmem
        simpa [Clause.eval, Lit.eval] using hc
      have hwide : Clause.eval ((List.finRange n).map fun v => (⟨v, false⟩ : Lit n)) a = true :=
        (CNF.eval_eq_true_iff _ a).mp hev _ List.mem_cons_self
      obtain ⟨l, hl, hlev⟩ := (Clause.eval_eq_true_iff _ a).mp hwide
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hl
      simp [Lit.eval, hall_true v] at hlev

private theorem cfgPCRMonomialSpace_le_sum_len {F : Type} [CommRing F] {m : Nat}
    (cfg : List (SparsePoly F m)) :
    cfgPCRMonomialSpace cfg ≤ (cfg.map List.length).sum := by
  induction cfg with
  | nil => simp [cfgPCRMonomialSpace]
  | cons p ps ih =>
      simp only [cfgPCRMonomialSpace, List.map_cons, List.sum_cons] at ih ⊢
      exact Nat.add_le_add (card_pcrPolyMonomials_le_length p) ih

/-- **Constant-Monomial-Space `PCR_F` vs. Linear `Res` Total Literal Space
(`pcr_const_monomial_space_vs_res_total_space`):**
Over EVERY `[Field F]` and every `n : Nat`:
1. `wideNegClauseCNF n` admits a `PCRSpaceProof F` of **constant monomial space `≤ 8`** (and
   **constant line space `≤ 4`**!) because the wide negative clause downloads as a single monomial
   `∏ x_v` and each unit clause `x_v` cancels one factor via `x_v + x̄_v - 1` (`3` monomials);
2. Yet every `ResSpaceProof (wideNegClauseCNF n)` requires total literal space at least `n`. -/
theorem pcr_const_monomial_space_vs_res_total_space (n : Nat) :
    (∀ (F : Type) [Field F],
      ∃ π : PCRSpaceProof F (wideNegClauseCNF n),
        pcrMonomialSpace π ≤ 8 ∧ pcrLineSpace π ≤ 4) ∧
    (∀ π : ResSpaceProof (wideNegClauseCNF n), n ≤ resTotalSpace π) := by
  classical
  refine ⟨fun F _ => ?_, fun π => ?_⟩
  · -- Construct `PCRSpaceProof F (wideNegClauseCNF n)` peeling variables from `∏_{v ∈ vs} x_v`
    let negWide : Clause n := (List.finRange n).map fun v => ⟨v, false⟩
    have hpeel : ∀ (vs : List (Fin n)),
        let pMon : SparsePoly F (2 * n) := [(1, vs.map (posVarRK n))]
        { ss : List (PCRSpaceStep F n) //
          pcrSpaceValid (wideNegClauseCNF n) [pMon] ss ∧
          (∀ m ∈ pcrSpaceTrace [pMon] ss, cfgPCRMonomialSpace m ≤ 8 ∧ m.length ≤ 4) ∧
          pcrSpaceRun [pMon] ss = [[(1, [])]] } := by
      intro vs
      induction vs with
      | nil =>
          exact ⟨[], trivial, fun m hm => by
            simp only [pcrSpaceTrace, List.mem_singleton] at hm; subst hm
            exact ⟨le_trans (cfgPCRMonomialSpace_le_sum_len _) (by simp), by simp⟩, rfl⟩
      | cons v rest ih =>
          let pCur : SparsePoly F (2 * n) := [(1, (v :: rest).map (posVarRK n))]
          let pNext : SparsePoly F (2 * n) := [(1, rest.map (posVarRK n))]
          -- Step 1: download unit clause `[⟨v, true⟩]` (`x̄_v`) -> `[pCur, x̄_v]` (2 monos, 2 lines)
          let pUnit : SparsePoly F (2 * n) := [(1, [negVarRK n v])]
          let sAx : PCRSpaceStep F n := .axiomClause [⟨v, true⟩] pUnit
          -- Step 2: multiply `pUnit` by each `u ∈ rest` using `mulVarStep` + `erase [0, 2]`
          have hmulRest : ∀ (us : List (Fin n)) (pref : List (Fin (2 * n))),
              let q0 : SparsePoly F (2 * n) := [(1, pref)]
              { ss : List (PCRSpaceStep F n) //
                pcrSpaceValid (wideNegClauseCNF n) [pCur, q0] ss ∧
                (∀ m ∈ pcrSpaceTrace [pCur, q0] ss, cfgPCRMonomialSpace m ≤ 3 ∧ m.length ≤ 3) ∧
                pcrSpaceRun [pCur, q0] ss = [pCur, [(1, us.reverse.map (posVarRK n) ++ pref)]] } := by
            intro us
            induction us with
            | nil =>
                intro pref
                exact ⟨[], trivial, fun m hm => by
                  simp only [pcrSpaceTrace, List.mem_singleton] at hm; subst hm
                  exact ⟨le_trans (cfgPCRMonomialSpace_le_sum_len _) (by simp [pCur]), by simp⟩,
                  by simp [pcrSpaceRun]⟩
            | cons u us ihu =>
                intro pref
                let q0 : SparsePoly F (2 * n) := [(1, pref)]
                let q1 : SparsePoly F (2 * n) := [(1, posVarRK n u :: pref)]
                let sm : PCRSpaceStep F n := .mulVarStep (posVarRK n u) 1 q1
                let se : PCRSpaceStep F n := .erase [0, 2]
                have hval12 : pcrSpaceValid (wideNegClauseCNF n) [pCur, q0] [sm, se] := by
                  refine ⟨⟨by simp, by simp [q1, q0, sparsePolyToMvPoly, SparsePoly.evalHom]⟩,
                    ⟨by decide, fun i hi => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
                      rcases hi with rfl | rfl <;> simp [PCRSpaceStep.next, sm]⟩, trivial⟩
                have hrun12 : pcrSpaceRun [pCur, q0] [sm, se] = [pCur, q1] := by
                  simp [pcrSpaceRun, PCRSpaceStep.next, sm, se]
                obtain ⟨ts, htv, htm, htr⟩ := ihu (posVarRK n u :: pref)
                refine ⟨[sm, se] ++ ts,
                  pcrSpaceValid_append_rk _ _ _ hval12 (hrun12.symm ▸ htv),
                  fun m hm => by
                    rcases pcrSpaceTrace_append_mem _ _ _ hm with h12 | htl
                    · simp only [pcrSpaceTrace, PCRSpaceStep.next, sm, se, List.mem_cons,
                        List.not_mem_nil, or_false] at h12
                      rcases h12 with rfl | rfl | rfl
                      · exact ⟨le_trans (cfgPCRMonomialSpace_le_sum_len _) (by simp [pCur, q0]),
                          by simp⟩
                      · exact ⟨le_trans (cfgPCRMonomialSpace_le_sum_len _) (by simp [pCur, q0, q1]),
                          by simp⟩
                      · exact ⟨le_trans (cfgPCRMonomialSpace_le_sum_len _) (by simp [pCur, q1]),
                          by simp⟩
                    · rw [hrun12] at htl; exact htm m htl,
                  by rw [pcrSpaceRun_append_rk, hrun12, htr]; simp [List.append_assoc]⟩
          obtain ⟨m1s, hm1v, hm1b, hm1r⟩ := hmulRest rest.reverse [negVarRK n v]
          let qNeg : SparsePoly F (2 * n) := [(1, rest.map (posVarRK n) ++ [negVarRK n v])]
          have hm1r' : pcrSpaceRun [pCur, pUnit] m1s = [pCur, qNeg] := by
            simpa [List.reverse_reverse, qNeg] using hm1r
          -- Step 3: `twinStep v` -> `[pCur, qNeg, tw]`, multiply `tw` by `rest` (peak ≤ 8 monos)
          let tw0 : SparsePoly F (2 * n) := [(1, [posVarRK n v]), (1, [negVarRK n v]), (-1, [])]
          let sTw : PCRSpaceStep F n := .twinStep v tw0
          have hmulTw : ∀ (us : List (Fin n)) (pref : List (Fin (2 * n))),
              let t0 : SparsePoly F (2 * n) :=
                [(1, pref ++ [posVarRK n v]), (1, pref ++ [negVarRK n v]), (-1, pref)]
              { p : List (PCRSpaceStep F n) × SparsePoly F (2 * n) //
                pcrSpaceValid (wideNegClauseCNF n) [pCur, qNeg, t0] p.1 ∧
                (∀ m ∈ pcrSpaceTrace [pCur, qNeg, t0] p.1, cfgPCRMonomialSpace m ≤ 8 ∧ m.length ≤ 4) ∧
                pcrSpaceRun [pCur, qNeg, t0] p.1 = [pCur, qNeg, p.2] ∧
                (pcrPolyMonomials p.2).card ≤ 3 ∧
                sparsePolyToMvPoly p.2 = (us.map fun u => MvPolynomial.X (posVarRK n u)).prod *
                  sparsePolyToMvPoly t0 } := by
            intro us
            induction us with
            | nil =>
                intro pref
                let t0 : SparsePoly F (2 * n) :=
                  [(1, pref ++ [posVarRK n v]), (1, pref ++ [negVarRK n v]), (-1, pref)]
                refine ⟨([], t0), trivial, fun m hm => by
                  simp only [pcrSpaceTrace, List.mem_singleton] at hm; subst hm
                  exact ⟨le_trans (cfgPCRMonomialSpace_le_sum_len _) (by simp [pCur, qNeg, t0]),
                    by simp⟩,
                  rfl, le_trans (card_pcrPolyMonomials_le_length t0) (by simp [t0]), by simp [t0]⟩
            | cons u us ihu =>
                intro pref
                let t0 : SparsePoly F (2 * n) :=
                  [(1, pref ++ [posVarRK n v]), (1, pref ++ [negVarRK n v]), (-1, pref)]
                let t1 : SparsePoly F (2 * n) :=
                  [(1, (posVarRK n u :: pref) ++ [posVarRK n v]),
                   (1, (posVarRK n u :: pref) ++ [negVarRK n v]),
                   (-1, posVarRK n u :: pref)]
                let sm : PCRSpaceStep F n := .mulVarStep (posVarRK n u) 2 t1
                let se : PCRSpaceStep F n := .erase [0, 1, 3]
                have ht1_mv : sparsePolyToMvPoly t1 = MvPolynomial.X (posVarRK n u) * sparsePolyToMvPoly t0 := by
                  simp only [t1, t0, sparsePolyToMvPoly, SparsePoly.evalHom, List.cons_append,
                    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
                    add_zero]
                  ring
                have hval12 : pcrSpaceValid (wideNegClauseCNF n) [pCur, qNeg, t0] [sm, se] := by
                  refine ⟨⟨by simp, ht1_mv⟩, ⟨by decide, fun i hi => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
                    rcases hi with rfl | rfl | rfl <;> simp [PCRSpaceStep.next, sm]⟩, trivial⟩
                have hrun12 : pcrSpaceRun [pCur, qNeg, t0] [sm, se] = [pCur, qNeg, t1] := by
                  simp [pcrSpaceRun, PCRSpaceStep.next, sm, se]
                obtain ⟨⟨ts, tFin⟩, htv, htm, htr, htc, hteq⟩ := ihu (posVarRK n u :: pref)
                refine ⟨([sm, se] ++ ts, tFin),
                  pcrSpaceValid_append_rk _ _ _ hval12 (hrun12.symm ▸ htv),
                  fun m hm => by
                    rcases pcrSpaceTrace_append_mem _ _ _ hm with h12 | htl
                    · simp only [pcrSpaceTrace, PCRSpaceStep.next, sm, se, List.mem_cons,
                        List.not_mem_nil, or_false] at h12
                      rcases h12 with rfl | rfl | rfl
                      · exact ⟨le_trans (cfgPCRMonomialSpace_le_sum_len _) (by simp [pCur, qNeg, t0]),
                          by simp⟩
                      · exact ⟨le_trans (cfgPCRMonomialSpace_le_sum_len _)
                          (by simp [pCur, qNeg, t0, t1]), by simp⟩
                      · exact ⟨le_trans (cfgPCRMonomialSpace_le_sum_len _) (by simp [pCur, qNeg, t1]),
                          by simp⟩
                    · rw [hrun12] at htl; exact htm m htl,
                  by rw [pcrSpaceRun_append_rk, hrun12, htr], htc, by
                    rw [hteq, ht1_mv]; simp only [List.map_cons, List.prod_cons]; ring⟩
          -- Combine `[pCur, qNeg, tFin]` -> `[pNext]` via two `linCombStep`s and `erase`
          obtain ⟨⟨m2s, tFin⟩, hm2v, hm2b, hm2r, hm2c, hm2eq⟩ := hmulTw rest []
          have hm2v' : pcrSpaceValid (wideNegClauseCNF n) [pCur, qNeg, tw0] m2s := by
            simpa [tw0] using hm2v
          have hm2b' : ∀ m ∈ pcrSpaceTrace [pCur, qNeg, tw0] m2s,
              cfgPCRMonomialSpace m ≤ 8 ∧ m.length ≤ 4 := by
            simpa [tw0] using hm2b
          have hm2r' : pcrSpaceRun [pCur, qNeg, tw0] m2s = [pCur, qNeg, tFin] := by
            simpa [tw0] using hm2r
          have hm2c' : (pcrPolyMonomials tFin).card ≤ 3 := hm2c
          have hm2eq' : sparsePolyToMvPoly tFin =
              (rest.map fun u => MvPolynomial.X (posVarRK n u)).prod * sparsePolyToMvPoly tw0 := by
            simpa [tw0] using hm2eq
          let pSum : SparsePoly F (2 * n) :=
            [(1, (v :: rest).map (posVarRK n)), (1, rest.map (posVarRK n) ++ [negVarRK n v])]
          let sL1 : PCRSpaceStep F n := .linCombStep 1 1 0 1 pSum
          let sE1 : PCRSpaceStep F n := .erase [2, 3]
          let sL2 : PCRSpaceStep F n := .linCombStep (-1) 1 0 1 pNext
          let sE2 : PCRSpaceStep F n := .erase [2]
          obtain ⟨restSteps, hrv, hrb, hrr⟩ := ih
          have hrAx : pcrSpaceRun [pCur] [sAx] = [pCur, pUnit] := rfl
          have hr01 : pcrSpaceRun [pCur] ([sAx] ++ m1s) = [pCur, qNeg] := by
            rw [pcrSpaceRun_append_rk, hrAx, hm1r']
          have hr02 : pcrSpaceRun [pCur] ([sAx] ++ m1s ++ [sTw]) = [pCur, qNeg, tw0] := by
            rw [pcrSpaceRun_append_rk, hr01]; rfl
          have hr03 : pcrSpaceRun [pCur] ([sAx] ++ m1s ++ [sTw] ++ m2s) = [pCur, qNeg, tFin] := by
            rw [pcrSpaceRun_append_rk, hr02, hm2r']
          have hrFin : pcrSpaceRun [pCur, qNeg, tFin] [sL1, sE1, sL2, sE2] = [pNext] := by
            simp [pcrSpaceRun, PCRSpaceStep.next, sL1, sE1, sL2, sE2]
          have hr04 : pcrSpaceRun [pCur] ([sAx] ++ m1s ++ [sTw] ++ m2s ++ [sL1, sE1, sL2, sE2]) =
              [pNext] := by
            rw [pcrSpaceRun_append_rk, hr03, hrFin]
          refine ⟨[sAx] ++ m1s ++ [sTw] ++ m2s ++ [sL1, sE1, sL2, sE2] ++ restSteps, ?_, ?_, ?_⟩
          · -- Validity chain
            have hvAx : pcrSpaceValid (wideNegClauseCNF n) [pCur] [sAx] := by
              refine ⟨⟨List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩), ?_⟩, trivial⟩
              simp [pUnit, pcrClausePoly, pcrTwinLitVar, negVarRK, sparsePolyToMvPoly, SparsePoly.evalHom]
            have hvTw : pcrSpaceValid (wideNegClauseCNF n) [pCur, qNeg] [sTw] := by
              refine ⟨?_, trivial⟩
              dsimp only [sTw, PCRSpaceStep.Valid]
              simp only [tw0, posVarRK, negVarRK, sparsePolyToMvPoly, SparsePoly.evalHom,
                List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
                List.prod_nil, mul_one, one_mul, map_one, map_neg, add_zero]
              ring
            have hvFin : pcrSpaceValid (wideNegClauseCNF n) [pCur, qNeg, tFin] [sL1, sE1, sL2, sE2] := by
              refine ⟨⟨by simp, by simp, ?_⟩,
                ⟨by decide, fun i hi => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
                  rcases hi with rfl | rfl <;> simp [PCRSpaceStep.next, sL1]⟩,
                ⟨by simp [PCRSpaceStep.next, sL1, sE1], by simp [PCRSpaceStep.next, sL1, sE1], ?_⟩,
                ⟨by decide, fun i hi => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi
                  simp [PCRSpaceStep.next, sL1, sE1, sL2]⟩, trivial⟩
              · simp [pSum, pCur, qNeg, sparsePolyToMvPoly, SparsePoly.evalHom]
              · have hstepE1 : (sE1.next (sL1.next [pCur, qNeg, tFin])) = [tFin, pSum] := by
                  simp [PCRSpaceStep.next, sL1, sE1]
                change sparsePolyToMvPoly pNext =
                  MvPolynomial.C (-1) * sparsePolyToMvPoly
                    ((sE1.next (sL1.next [pCur, qNeg, tFin])).getD 0 []) +
                  MvPolynomial.C 1 * sparsePolyToMvPoly
                    ((sE1.next (sL1.next [pCur, qNeg, tFin])).getD 1 [])
                rw [hstepE1]
                simp only [List.getD_cons_zero, List.getD_cons_succ, map_neg, map_one, one_mul,
                  neg_mul]
                rw [hm2eq']
                have htw0 : sparsePolyToMvPoly tw0 =
                    MvPolynomial.X (posVarRK n v) + MvPolynomial.X (negVarRK n v) - 1 := by
                  simp only [tw0, sparsePolyToMvPoly, SparsePoly.evalHom, List.map_cons,
                    List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil,
                    mul_one, one_mul, map_one, map_neg, add_zero]
                  ring
                rw [htw0]
                have hps : sparsePolyToMvPoly pSum =
                    (rest.map fun u => MvPolynomial.X (posVarRK n u)).prod *
                      (MvPolynomial.X (posVarRK n v) + MvPolynomial.X (negVarRK n v)) := by
                  simp only [pSum, sparsePolyToMvPoly, SparsePoly.evalHom, List.map_cons,
                    List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul, map_one,
                    List.map_append, List.prod_append, List.prod_cons, List.prod_nil, mul_one,
                    List.map_map, Function.comp_def]
                  ring
                have hpn : sparsePolyToMvPoly pNext =
                    (rest.map fun u => MvPolynomial.X (posVarRK n u)).prod := by
                  simp [pNext, sparsePolyToMvPoly, SparsePoly.evalHom, List.map_map, Function.comp_def]
                rw [hps, hpn]; ring
            exact pcrSpaceValid_append_rk _ _ _ (pcrSpaceValid_append_rk _ _ _
              (pcrSpaceValid_append_rk _ _ _ (pcrSpaceValid_append_rk _ _ _
                (pcrSpaceValid_append_rk _ _ _ hvAx (hrAx.symm ▸ hm1v)) (hr01.symm ▸ hvTw))
                (hr02.symm ▸ hm2v')) (hr03.symm ▸ hvFin)) (hr04.symm ▸ hrv)
          · -- Trace bounds across all 6 segments: peak monomial space `≤ 8` and line space `≤ 4`.
            intro m hm
            rcases pcrSpaceTrace_append_mem _ _ _ hm with hpre | hrest
            · rcases pcrSpaceTrace_append_mem _ _ _ hpre with hpre2 | hfin
              · rcases pcrSpaceTrace_append_mem _ _ _ hpre2 with hpre3 | hm2
                · rcases pcrSpaceTrace_append_mem _ _ _ hpre3 with hpre4 | htw
                  · rcases pcrSpaceTrace_append_mem _ _ _ hpre4 with hax | hm1
                    · simp only [pcrSpaceTrace, PCRSpaceStep.next, sAx, List.mem_cons,
                        List.not_mem_nil, or_false] at hax
                      rcases hax with rfl | rfl
                      · exact ⟨le_trans (cfgPCRMonomialSpace_le_sum_len _) (by simp [pCur]),
                          by simp⟩
                      · exact ⟨le_trans (cfgPCRMonomialSpace_le_sum_len _) (by simp [pCur, pUnit]),
                          by simp⟩
                    · rw [hrAx] at hm1
                      have := hm1b m hm1; omega
                  · rw [hr01] at htw
                    simp only [pcrSpaceTrace, PCRSpaceStep.next, sTw, List.mem_cons,
                      List.not_mem_nil, or_false] at htw
                    rcases htw with rfl | rfl
                    · exact ⟨le_trans (cfgPCRMonomialSpace_le_sum_len _) (by simp [pCur, qNeg]),
                        by simp⟩
                    · exact ⟨le_trans (cfgPCRMonomialSpace_le_sum_len _)
                        (by simp [pCur, qNeg, tw0]), by simp⟩
                · rw [hr02] at hm2
                  exact hm2b' m hm2
              · rw [hr03] at hfin
                have htrFin : pcrSpaceTrace [pCur, qNeg, tFin] [sL1, sE1, sL2, sE2] =
                    [[pCur, qNeg, tFin], [pCur, qNeg, tFin, pSum], [tFin, pSum],
                     [tFin, pSum, pNext], [pNext]] := by
                  simp [pcrSpaceTrace, PCRSpaceStep.next, sL1, sE1, sL2, sE2]
                rw [htrFin] at hfin
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hfin
                have hcCur : (pcrPolyMonomials pCur).card ≤ 1 :=
                  le_trans (card_pcrPolyMonomials_le_length pCur) (by simp [pCur])
                have hcNeg : (pcrPolyMonomials qNeg).card ≤ 1 :=
                  le_trans (card_pcrPolyMonomials_le_length qNeg) (by simp [qNeg])
                have hcSum : (pcrPolyMonomials pSum).card ≤ 2 :=
                  le_trans (card_pcrPolyMonomials_le_length pSum) (by simp [pSum])
                have hcNxt : (pcrPolyMonomials pNext).card ≤ 1 :=
                  le_trans (card_pcrPolyMonomials_le_length pNext) (by simp [pNext])
                rcases hfin with rfl | rfl | rfl | rfl | rfl
                · simp only [cfgPCRMonomialSpace, List.map_cons, List.map_nil, List.sum_cons,
                    List.sum_nil, List.length_cons, List.length_nil]; omega
                · simp only [cfgPCRMonomialSpace, List.map_cons, List.map_nil, List.sum_cons,
                    List.sum_nil, List.length_cons, List.length_nil]; omega
                · simp only [cfgPCRMonomialSpace, List.map_cons, List.map_nil, List.sum_cons,
                    List.sum_nil, List.length_cons, List.length_nil]; omega
                · simp only [cfgPCRMonomialSpace, List.map_cons, List.map_nil, List.sum_cons,
                    List.sum_nil, List.length_cons, List.length_nil]; omega
                · simp only [cfgPCRMonomialSpace, List.map_cons, List.map_nil, List.sum_cons,
                    List.sum_nil, List.length_cons, List.length_nil]; omega
            · rw [hr04] at hrest
              exact hrb m hrest
          · -- Final run
            rw [pcrSpaceRun_append_rk, hr04, hrr]
    -- Start from `axiomClause negWide` -> `[p0]`, then run `hpeel (List.finRange n)`!
    let p0 : SparsePoly F (2 * n) := [(1, (List.finRange n).map (posVarRK n))]
    let sInit : PCRSpaceStep F n := .axiomClause negWide p0
    obtain ⟨ss, hssV, hssB, hssR⟩ := hpeel (List.finRange n)
    refine ⟨{ steps := sInit :: ss
              valid := ⟨⟨List.mem_cons_self, by
                simp [p0, negWide, pcrClausePoly, pcrTwinLitVar, posVarRK,
                  sparsePolyToMvPoly, SparsePoly.evalHom, List.map_map, Function.comp_def]⟩, hssV⟩
              derives_one := ⟨[(1, [])], by
                change [(1, [])] ∈ pcrSpaceRun [p0] ss
                rw [hssR]; exact List.mem_cons_self, by
                simp [sparsePolyToMvPoly, SparsePoly.evalHom]⟩ }, ?_, ?_⟩
    · dsimp only [pcrMonomialSpace, pcrTraceMonomialSpace]
      suffices h : ∀ (xs : List (List (SparsePoly F (2 * n)))) (init : Nat), init ≤ 8 →
          (∀ m ∈ xs, cfgPCRMonomialSpace m ≤ 8) →
          xs.foldl (fun acc cfg => max acc (cfgPCRMonomialSpace cfg)) init ≤ 8 from
        h (pcrSpaceTrace [] (sInit :: ss)) 0 (Nat.zero_le _) fun m hm => by
          rcases List.mem_cons.mp hm with rfl | htl
          · simp [cfgPCRMonomialSpace]
          · exact (hssB m htl).1
      intro xs init hinit hxs
      induction xs generalizing init with
      | nil => exact hinit
      | cons x xs ih =>
          exact ih (max init (cfgPCRMonomialSpace x)) (max_le hinit (hxs x List.mem_cons_self))
            (fun y hy => hxs y (List.mem_cons_of_mem x hy))
    · refine pcrTraceLineSpace_le_of_all _ 4 fun m hm => ?_
      rcases List.mem_cons.mp hm with rfl | htl
      · simp
      · exact (hssB m htl).2
  · -- Lower bound: any `ResSpaceProof (wideNegClauseCNF n)` must download `negWide` of length `n`!
    let negWide : Clause n := (List.finRange n).map fun v => ⟨v, false⟩
    have hsat_units : ∀ c ∈ (List.finRange n).map (fun v => [⟨v, true⟩] : Fin n → Clause n),
        Clause.eval c (fun _ => true) = true := by
      intro c hc
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc
      simp [Clause.eval, Lit.eval]
    have hmust_dl : ∃ cfg ∈ resSpaceTrace [] π.steps, negWide ∈ cfg := by
      by_contra hno
      push Not at hno
      have hpres : ∀ (cfg : List (Clause n)) (ss : List (ResSpaceStep n)),
          resSpaceValid (wideNegClauseCNF n) cfg ss = true →
          (∀ m ∈ resSpaceTrace cfg ss, negWide ∉ m) →
          (∀ c ∈ cfg, Clause.eval c (fun _ => true) = true) →
          ∀ c ∈ resSpaceRun cfg ss, Clause.eval c (fun _ => true) = true := by
        intro cfg ss
        induction ss generalizing cfg with
        | nil => intro _ _ hcfg c hc; exact hcfg c hc
        | cons st rest ih =>
            intro hval hno' hcfg
            simp only [resSpaceValid, Bool.and_eq_true] at hval
            have hnext_no : negWide ∉ st.next cfg := by
              apply hno' (st.next cfg)
              apply List.mem_cons_of_mem
              cases rest <;> simp [resSpaceTrace]
            have hrest_no : ∀ m ∈ resSpaceTrace (st.next cfg) rest, negWide ∉ m :=
              fun m hm => hno' m (List.mem_cons_of_mem _ hm)
            apply ih (st.next cfg) hval.2 hrest_no
            intro c hc
            cases st with
            | axiomClause c₀ =>
                rcases List.mem_append.mp hc with h1 | h2
                · exact hcfg c h1
                · rw [List.mem_singleton] at h2; subst h2
                  have hc₀ : c ∈ wideNegClauseCNF n := of_decide_eq_true hval.1
                  rcases List.mem_cons.mp hc₀ with rfl | hunit
                  · exact False.elim (hnext_no (List.mem_append_right _ List.mem_cons_self))
                  · exact hsat_units c hunit
            | weaken idx c₀ =>
                rcases List.mem_append.mp hc with h1 | h2
                · exact hcfg c h1
                · rw [List.mem_singleton] at h2; subst h2
                  have hs := hval.1
                  dsimp only [ResSpaceStep.isValid] at hs
                  cases hget : cfg[idx]? with
                  | none => rw [hget] at hs; cases hs
                  | some cPrev =>
                      rw [hget] at hs
                      have hprev := hcfg cPrev (List.mem_of_getElem? hget)
                      obtain ⟨l, hl, hlev⟩ := (Clause.eval_eq_true_iff cPrev _).mp hprev
                      have hsub : l ∈ c := of_decide_eq_true (List.all_eq_true.mp hs l hl)
                      exact (Clause.eval_eq_true_iff c _).mpr ⟨l, hsub, hlev⟩
            | resolve v iL iR c₀ =>
                rcases List.mem_append.mp hc with h1 | h2
                · exact hcfg c h1
                · rw [List.mem_singleton] at h2; subst h2
                  have hs := hval.1
                  dsimp only [ResSpaceStep.isValid] at hs
                  cases hL : cfg[iL]? with
                  | none => rw [hL] at hs; cases hs
                  | some cL =>
                      cases hR : cfg[iR]? with
                      | none => rw [hL, hR] at hs; cases hs
                      | some cR =>
                          rw [hL, hR] at hs
                          simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
                            decide_eq_true_eq] at hs
                          have hRsat := hcfg cR (List.mem_of_getElem? hR)
                          obtain ⟨lt, hlt, hlev⟩ := (Clause.eval_eq_true_iff cR _).mp hRsat
                          have hne : lt ≠ ⟨v, false⟩ := by
                            intro heq; subst heq; simp [Lit.eval] at hlev
                          rcases hs.2 lt hlt with hbad | hok
                          · exact False.elim (hne hbad)
                          · exact (Clause.eval_eq_true_iff c _).mpr ⟨lt, hok, hlev⟩
            | erase keep =>
                simp only [ResSpaceStep.isValid, Bool.and_eq_true, List.all_eq_true,
                  decide_eq_true_eq] at hval
                obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
                have hiLt := hval.1.2 i hi
                rw [bbGetD_eq_getElem cfg hiLt []]
                exact hcfg _ (List.getElem_mem hiLt)
      have hnil := hpres [] π.steps π.valid hno (fun _ h => by cases h) [] π.derives_nil
      simp at hnil
    obtain ⟨cfg, hcfg_tr, hwide_in⟩ := hmust_dl
    have hcfg_ge : n ≤ cfgResTotalSpace cfg := by
      have hcw : clauseWidth negWide = n := by
        have hnd : negWide.Nodup :=
          (List.nodup_finRange n).map fun a b h => by injection h
        have hlen : negWide.length = n := by simp [negWide]
        have hded : (dedupLits negWide).toFinset = negWide.toFinset := by
          ext l; simp [mem_dedupLits]
        have h1 : (dedupLits negWide).length = (dedupLits negWide).toFinset.card :=
          (List.toFinset_card_of_nodup (nodup_dedupLits negWide)).symm
        have h2 : negWide.length = negWide.toFinset.card :=
          (List.toFinset_card_of_nodup hnd).symm
        rw [hded] at h1
        dsimp only [clauseWidth]
        omega
      dsimp only [cfgResTotalSpace]
      have hmem_s : clauseSet negWide ∈ (cfg.map clauseSet).toFinset :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨negWide, hwide_in, rfl⟩)
      have hsingle : (clauseSet negWide).card ≤ ∑ s ∈ (cfg.map clauseSet).toFinset, s.card :=
        Finset.single_le_sum (f := Finset.card) (fun _ _ => Nat.zero_le _) hmem_s
      rw [card_clauseSet_eq_clauseWidth, hcw] at hsingle
      exact hsingle
    have htr_le : cfgResTotalSpace cfg ≤ resTotalSpace π := by
      dsimp only [resTotalSpace, resTraceTotalSpace]
      suffices h : ∀ (xs : List (List (Clause n))) (init : Nat),
          cfg ∈ xs → cfgResTotalSpace cfg ≤
            xs.foldl (fun acc m => max acc (cfgResTotalSpace m)) init from
        h (resSpaceTrace [] π.steps) 0 hcfg_tr
      intro xs init hmem
      induction xs generalizing init with
      | nil => cases hmem
      | cons y ys ih =>
          have hmono : ∀ (zs : List (List (Clause n))) (z0 : Nat),
              z0 ≤ zs.foldl (fun acc m => max acc (cfgResTotalSpace m)) z0 := by
            intro zs z0
            induction zs generalizing z0 with
            | nil => exact le_refl _
            | cons z zs' ihz => exact le_trans (le_max_left z0 _) (ihz _)
          rcases List.mem_cons.mp hmem with rfl | htl
          · exact le_trans (le_max_right init _) (hmono ys _)
          · exact ih (max init (cfgResTotalSpace y)) htl
    exact le_trans hcfg_ge htr_le

/-- **Master `Res` vs. `PCR_F` Space Separation & All-Field Lower-Bound Juxtaposition
(`res_vs_pcr_space_separation_theorem`):**
Unifies:
1. **Constant-Line-Space `PCR_{𝔽₂}` vs. `Ω(m)` `Res` Clause Space & `Ω(√m)` `PCR_F` Monomial Space**
   on explicit `3`-CNF expander Tseitin (`m ≥ 1208`): `pcrLineSpace ≤ 5` (and degree `≤ 3`, linear
   size) over `𝔽₂`, yet `Ω(m)` `Res` clause space, `Ω(m²)` `Res` total space, and `Ω(√m)` `PCR_F`
   monomial space over every field `[Field F]` (including `𝔽₂`!);
2. **Constant-Monomial-Space `PCR_F` vs. `Ω(n)` `Res` Total Literal Space** on `wideNegClauseCNF n`
   over every `[Field F]`;
3. **Unconditional `Ω(n)` All-Field `PCR_F` Monomial Space** on dense `PHP_n` & `OntoPHP_n`,
   explicit `10`-CNF expander `GraphPHP` & `GraphOntoPHP`, and high-probability random `k`-CNFs
   (`k ≥ 4`, `m = Δ · n`). -/
theorem res_vs_pcr_space_separation_theorem :
    (∀ (m : Nat) (hm : 1208 ≤ m),
      let A := explicitExpanderMat m
      let hwt := explicitExpanderMat_exactRowWeight m (by omega)
      ∃ b : Fin (2 * m) → Bool,
        (expanderTseitin3CNF A hwt b).Unsatisfiable ∧
        cnfWidth (expanderTseitin3CNF A hwt b) ≤ 3 ∧
        (∃ π_line : PCRSpaceProof (ZMod 2) (expanderTseitin3CNF A hwt b),
          pcrLineSpace π_line ≤ 5) ∧
        (∃ π_deg : PCRSpaceProof (ZMod 2) (expanderTseitin3CNF A hwt b),
          π_deg.steps.length ≤ 7512 * m + 1 ∧ pcrSpaceMaxDegree π_deg ≤ 3) ∧
        (∀ (F : Type) [Field F] (π : PCRSpaceProof F (expanderTseitin3CNF A hwt b)),
          m / 4832 < 2 * pcrMonomialSpace π * (pcrMonomialSpace π + 1) + 4) ∧
        (∀ π_res : ResSpaceProof (expanderTseitin3CNF A hwt b),
          m / 4832 - 3 ≤ resClauseSpace π_res ∧
          (m / 4832 - 3) ^ 2 / 8 ≤ resTotalSpace π_res)) ∧
    (∀ n : Nat,
      (∀ (F : Type) [Field F],
        ∃ π : PCRSpaceProof F (wideNegClauseCNF n),
          pcrMonomialSpace π ≤ 8 ∧ pcrLineSpace π ≤ 4) ∧
      (∀ π : ResSpaceProof (wideNegClauseCNF n), n ≤ resTotalSpace π)) ∧
    (∀ (n k Δ : Nat), 1 ≤ n → 4 ≤ k → (2 : ℝ) ^ k * Real.log 2 ≤ (Δ : ℝ) →
      (∀ F ∈ goodRandomKCNFsPCRSpace n k Δ,
        F.toCNF.Unsatisfiable ∧
        (∀ (F_field : Type) [Field F_field] (π : PCRSpaceProof F_field F.toCNF),
          (((7 * (expLinRadius k Δ n / 2)) / 8) + 6) / 8 < pcrMonomialSpace π)) ∧
      (Finset.univ \ goodRandomKCNFsPCRSpace n k Δ).card * n ≤
        goodRandomKCNFBadConst k Δ * Fintype.card (KCNF n k (Δ * n))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨b, hb⟩ := exists_non_image_f2Mat (explicitExpanderMat m) (by omega : m < 2 * m)
    have hwt := explicitExpanderMat_exactRowWeight m (by omega)
    have hunsat := expanderTseitin3CNF_unsat (explicitExpanderMat m) hwt b hb
    have hw3 := expanderTseitin3CNF_width_le_3 (explicitExpanderMat m) hwt b
    let pline := pcr_f2_const_line_space_expanderTseitin3CNF (explicitExpanderMat m) hwt b hb
    let pdeg := pcr_f2_refutes_expanderTseitin3CNF (explicitExpanderMat m) hwt b hb
    have hexp := explicitExpanderMat_boundary_expander m (by omega)
    have hdag : ∀ π_dag : DAGResProof (expanderTseitin3CNF (explicitExpanderMat m) hwt b),
        m / 4832 ≤ π_dag.width := fun π_dag => by
      have hlb := expanderTseitin3CNF_dagRes_width_lb (explicitExpanderMat m) hwt b hexp
        (by decide) (by omega) π_dag
      omega
    refine ⟨b, hunsat, hw3, ⟨pline.1, pline.2⟩, ⟨pdeg.1, by have := pdeg.2.1; omega, pdeg.2.2⟩,
      ?_, ?_⟩
    · intro F _ π
      obtain ⟨π_dag, hdag_le⟩ :=
        pcr_monomial_space_bounds_res_width F 3 (pcrMonomialSpace π) hw3 π (le_refl _)
      have hw := hdag π_dag
      omega
    · intro π_res
      refine ⟨resClauseSpace_ge_width_minus_cnfWidth 3 (m / 4832) hw3 hdag π_res, ?_⟩
      by_cases h3 : 3 ≤ m / 4832
      · exact res_total_space_quadratic_in_width 3 (m / 4832) hw3 h3 hdag π_res
      · have hz : (m / 4832 - 3) ^ 2 / 8 = 0 := by
          have : m / 4832 - 3 = 0 := by omega
          simp [this]
        rw [hz]; exact Nat.zero_le _
  · intro n
    exact pcr_const_monomial_space_vs_res_total_space n
  · intro n k Δ hn hk hΔ
    have h := bg_pcr_random_kcnf_whp_linear_monomial_space_lb hn hk hΔ
    exact ⟨fun F hF => ⟨(h.1 F hF).1, (h.1 F hF).2.2.2.1⟩, h.2.2⟩

end PNP.BonacinaGalesiRandomKCNFSpaceLB
