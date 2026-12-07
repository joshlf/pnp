/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.IPSKnapsackPCDegreeLowerBound
import PNP.PCRSizeDegreeTradeoff
import PNP.ExpanderCNFProofComplexityAtlas
import Mathlib.Tactic.Ring

/-!
# Impagliazzo–Pudlák–Sgall (1999) Size–Degree Trade-Off for Polynomial Calculus (`PC` & `PCR`)

This module formalizes the Impagliazzo–Pudlák–Sgall (*Computational Complexity* 8(2):127–144,
1999) Size–Degree Trade-Off Theorem for general Polynomial Calculus (`PC_R` and `PCR_R`) over
arbitrary nontrivial commutative rings `R` (and in particular every `[Field F]`), together with
unconditional `2 ^ Ω(n)` monomial-size lower bounds on Knapsack and published boundary expanders:

1. **Partial Boolean Restrictions & Exact `PC` Restriction Closure (`restrictPCProof`,
   `pc_restrict_degree_le`):**
   - Formalizes partial Boolean restrictions `ρ : PartialBoolRestrict n := Fin n → Option Bool`,
     their induced algebra homomorphisms `restrictPolyHom R ρ`, and one-to-one step compilation
     `restrictPCProof ρ π : PCProof R (axioms.map (restrictPolyHom R ρ))`.
   - Proves exact line correspondence (`pc_restrict_lines_eq`), degree closure bounded by the
     maximum surviving restricted monomial degree (`pc_restrict_degree_le`), and monomial-size
     monotonicity (`pc_restrict_size_le`).

2. **Monomial-Size Killing via Partial Boolean Restrictions (`ips_random_restriction_kills_high_deg`):**
   - Tracks fat monomials (`|μ.support| > d`) across all lines of a `PCProof` (`pcFatMonoSum`)
     and proves exact double-counting averaging (`pc_exists_heavy_var`) over active variables.
   - Proves that whenever `pcFatMonoSum lines d * (n - (d + 1)) ^ b < n ^ b` (in particular
     whenever `π.size < 2 ^ K` with `2 ^ K * (n - (d + 1)) ^ b ≤ n ^ b`), there exists a partial
     Boolean restriction `ρ` fixing at most `b` variables to `false` that kills EVERY monomial of
     support size `> d` in `restrictPCProof ρ π` (`pcFatMonoSum = 0`), with zero measure-theory
     overhead.

3. **Fat-Free `PC` Multilinearization & Asymmetric Restriction Stitching
   (`pc_multilinearize_of_fatZero`, `stitch_restricted_pc_proofs`):**
   - Compiles any fat-free `PCProof R axioms` (`pcFatLineCount p d = 0` for all lines `p`) into a
     `PCProof R axioms` of total degree `≤ max (axiomsMaxDeg axioms) (d + 1)`.
   - Stitches `π₀ : PCProof R (axioms.map (restrictVarHom R v false))` and
     `pf1 : PCProof R (axioms.map (restrictVarHom R v true))` into a `PCProof R axioms` of degree
     `≤ max (axiomsMaxDeg axioms + 1) (max (π₀.deg + 1) pf1.deg)`.

4. **General IPS Size–Degree Trade-Off Theorems (`ips_pc_size_degree_tradeoff`,
   `ips_pcr_poly_size_degree_tradeoff`, `ips_pcr_cnf_size_degree_tradeoff`):**
   - For ANY nontrivial commutative ring `R`, ANY polynomial system `axioms` over `Fin n` with
     maximum axiom degree `d₀ = axiomsMaxDeg axioms`, and ANY `w`:
     `(∀ π' : PCProof R axioms, w ≤ π'.deg) → ∀ π : PCProof R axioms,
       2 ^ ((w - (d₀ + 1)) ^ 2 / (4 * n)) ≤ π.size`.
   - Immediately yields the twin-variable `PCR` version for general polynomial systems
     (`2 ^ ((w - (d₀ + 1)) ^ 2 / (8 * n)) ≤ π.size`) and bridges to CNF `PCRProof R cnf`
     (`pcr_degree_to_monomial_size_lb`).

5. **Unconditional `2 ^ Ω(n)` Monomial-Size Lower Bounds on Knapsack & Boundary Expanders:**
   - Instantiates `ips_pc_size_degree_tradeoff` and `ips_pcr_poly_size_degree_tradeoff` directly
     on `knapsackPolySys F n k`, `knapsackLinSys F n k`, and `knapsackPCRPolySys F n k` over every
     field satisfying `KnapsackCharCondition F n` (including `ℚ`, every `[CharZero F]`, and
     `ZMod p` for prime `p > n`), obtaining explicit `2 ^ (n / 32) ≤ π.size` (`PC_F`, `n ≥ 16`)
     and `2 ^ (n / 64) ≤ π.size` (`PCR_F`, `n ≥ 16`).
   - Instantiates `ips_pc_size_degree_tradeoff` on `universalExpanderKCNF n` via degree-preserving
     `PC`-to-`PCR` compilation (`pc_cnf_to_pcr_deg_le`), yielding a **field-independent** constant
     `C` for BOTH `PC_F` and `PCR_F` monomial-size lower bounds `2 ^ (n / C) ≤ π.size` across ALL
     fields `[Field F]`.

## References

- Russell Impagliazzo, Pavel Pudlák, and Jiří Sgall, *Lower bounds for the polynomial calculus
  and the Gröbner basis algorithm*, Computational Complexity 8(2):127–144, 1999
  (`doi:10.1007/s000370050024`).
- Eli Ben-Sasson and Avi Wigderson, *Short proofs are narrow — resolution made simple*,
  J. ACM 48(2):149–169, 2001.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.IPSPCSizeDegreeTradeoff

open Classical in
attribute [local instance] Classical.propDecidable

open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize (cnfWidth)
open PNP.AlgebraicProofCore
open PNP.PCRMultilinearizationCore (cnfMaxLen length_le_cnfMaxLen)
open PNP.PCRSizeDegreeTradeoff (pcr_degree_to_monomial_size_lb pcr_degree_to_monomial_size_lb_nodup)
open PNP.IPSSymmetricPolynomialReductionCore
open PNP.IPSKnapsackPCDegreeLowerBound
open PNP.BoundaryExpanderKCNFCore (universalExpanderKCNF universalExpanderKCNF_props)
open PNP.AlekhnovichRazborovExpanderPC (universalExpanderKCNF_pcr_lower_bound_exact)
open PNP.ExpanderCNFProofComplexityAtlas (universalExpanderKCNF_all_systems_exp_lb)

/-! ## Section 1: Axiom Max Degree, Partial Boolean Restrictions, & `PC` Restriction Closure -/

/-- Maximum total degree `polyDeg f` across a list of polynomial axioms (`0` on `[]`). -/
noncomputable def axiomsMaxDeg {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) : Nat :=
  axioms.foldl (fun m f => max m (polyDeg f)) 0

/-- Every axiom `f ∈ axioms` has `polyDeg f ≤ axiomsMaxDeg axioms`. -/
theorem polyDeg_le_axiomsMaxDeg {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {f : MvPolynomial (Fin n) R} (hf : f ∈ axioms) :
    polyDeg f ≤ axiomsMaxDeg axioms := by
  suffices h : ∀ (fs : List (MvPolynomial (Fin n) R)) (init : Nat),
      (∀ x ∈ fs, polyDeg x ≤ fs.foldl (fun m g => max m (polyDeg g)) init) ∧
      init ≤ fs.foldl (fun m g => max m (polyDeg g)) init from
    (h axioms 0).1 f hf
  intro fs
  induction fs with
  | nil => intro init; exact ⟨(fun _ hx => by cases hx), le_rfl⟩
  | cons g gs ih =>
      intro init
      obtain ⟨ih1, ih2⟩ := ih (max init (polyDeg g))
      refine ⟨fun x hx => ?_, le_trans (le_max_left _ _) ih2⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact le_trans (le_max_right _ _) ih2
      · exact ih1 x hmem

/-- Upper bound criterion for `axiomsMaxDeg`. -/
theorem axiomsMaxDeg_le_of_all {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {w : Nat}
    (h : ∀ f ∈ axioms, polyDeg f ≤ w) : axiomsMaxDeg axioms ≤ w := by
  suffices hgen : ∀ (fs : List (MvPolynomial (Fin n) R)) (init : Nat),
      init ≤ w → (∀ f ∈ fs, polyDeg f ≤ w) →
      fs.foldl (fun m g => max m (polyDeg g)) init ≤ w from
    hgen axioms 0 (Nat.zero_le w) h
  intro fs
  induction fs with
  | nil => intro init hi _; exact hi
  | cons g gs ih =>
      intro init hi hfs
      exact ih (max init (polyDeg g)) (max_le hi (hfs g List.mem_cons_self))
        (fun f hf => hfs f (List.mem_cons_of_mem _ hf))

/-- A partial Boolean restriction on `n` variables (`none` = free, `some b` = fixed to `b`). -/
abbrev PartialBoolRestrict (n : Nat) : Type := Fin n → Option Bool

/-- Empty restriction leaving all `n` variables free. -/
def emptyRestrict (n : Nat) : PartialBoolRestrict n := fun _ => none

/-- Single-variable Boolean restriction fixing `v := b` and leaving all other variables free. -/
def singleRestrict {n : Nat} (v : Fin n) (b : Bool) : PartialBoolRestrict n :=
  fun u => if u = v then some b else none

/-- Extend a partial Boolean restriction `ρ` by additionally fixing `v := b`. -/
def updateRestrict {n : Nat} (ρ : PartialBoolRestrict n) (v : Fin n) (b : Bool) :
    PartialBoolRestrict n :=
  fun u => if u = v then some b else ρ u

/-- Number of variables fixed by a partial Boolean restriction `ρ`. -/
def PartialBoolRestrict.fixedCount {n : Nat} (ρ : PartialBoolRestrict n) : Nat :=
  (Finset.univ.filter fun v : Fin n => (ρ v).isSome).card

/-- `emptyRestrict n` fixes `0` variables. -/
@[simp] theorem emptyRestrict_fixedCount (n : Nat) :
    (emptyRestrict n).fixedCount = 0 := by
  simp [PartialBoolRestrict.fixedCount, emptyRestrict]

/-- Updating `ρ` at one variable increases `fixedCount` by at most `1`. -/
theorem updateRestrict_fixedCount_le {n : Nat} (ρ : PartialBoolRestrict n) (v : Fin n) (b : Bool) :
    (updateRestrict ρ v b).fixedCount ≤ ρ.fixedCount + 1 := by
  dsimp only [PartialBoolRestrict.fixedCount, updateRestrict]
  have hsub : (Finset.univ.filter fun u : Fin n => (if u = v then some b else ρ u).isSome) ⊆
      insert v (Finset.univ.filter fun u : Fin n => (ρ u).isSome) := by
    intro u hu
    have h1 := (Finset.mem_filter.mp hu).2
    by_cases huv : u = v
    · subst huv; exact Finset.mem_insert_self u _
    · simp only [huv, ↓reduceIte] at h1
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
  exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)

/-- Algebra homomorphism `MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R` induced by a
partial Boolean restriction `ρ`. -/
noncomputable def restrictPolyHom (R : Type) [CommRing R] {n : Nat}
    (ρ : PartialBoolRestrict n) :
    MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R :=
  MvPolynomial.aeval fun v =>
    match ρ v with
    | none => MvPolynomial.X v
    | some false => 0
    | some true => 1

/-- Single-variable Boolean substitution homomorphism `X v ↦ (if b then 1 else 0)`. -/
noncomputable abbrev restrictVarHom (R : Type) [CommRing R] {n : Nat}
    (v : Fin n) (b : Bool) :
    MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R :=
  restrictPolyHom R (singleRestrict v b)

/-- `restrictPolyHom R (emptyRestrict n)` is the identity homomorphism. -/
@[simp] theorem restrictPolyHom_empty (R : Type) [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) :
    restrictPolyHom R (emptyRestrict n) p = p := by
  have h : restrictPolyHom R (emptyRestrict n) = AlgHom.id R (MvPolynomial (Fin n) R) := by
    apply MvPolynomial.algHom_ext
    intro v
    simp [restrictPolyHom, emptyRestrict]
  exact congrArg (fun f => f p) h

/-- Composition law for `restrictPolyHom` when extending `ρ` at a free variable `v` (`ρ v = none`). -/
theorem restrictPolyHom_update (R : Type) [CommRing R] {n : Nat}
    (ρ : PartialBoolRestrict n) (v : Fin n) (b : Bool) (hfree : ρ v = none)
    (p : MvPolynomial (Fin n) R) :
    restrictPolyHom R (updateRestrict ρ v b) p =
      restrictVarHom R v b (restrictPolyHom R ρ p) := by
  have h : restrictPolyHom R (updateRestrict ρ v b) =
      (restrictVarHom R v b).comp (restrictPolyHom R ρ) := by
    apply MvPolynomial.algHom_ext
    intro u
    simp only [AlgHom.comp_apply, restrictPolyHom, restrictVarHom, singleRestrict, updateRestrict,
      MvPolynomial.aeval_X]
    by_cases huv : u = v
    · subst huv
      simp [hfree]
    · simp only [huv, ↓reduceIte]
      cases hρ : ρ u with
      | none => simp [huv]
      | some c => cases c <;> simp
  exact congrArg (fun f => f p) h

/-- Action of `restrictPolyHom R ρ` on a single monomial `MvPolynomial.monomial μ c`. -/
theorem restrictPolyHom_monomial (R : Type) [CommRing R] {n : Nat}
    (ρ : PartialBoolRestrict n) (μ : Fin n →₀ Nat) (c : R) :
    restrictPolyHom R ρ (MvPolynomial.monomial μ c) =
      if ∃ v ∈ μ.support, ρ v = some false then 0
      else MvPolynomial.monomial (μ.filter fun v => (ρ v).isNone) c := by
  have hmono : MvPolynomial.monomial μ c =
      MvPolynomial.C c * ∏ v ∈ μ.support, MvPolynomial.X v ^ (μ v) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
  have hC_map : restrictPolyHom R ρ (MvPolynomial.C c) = MvPolynomial.C c := by
    simp [restrictPolyHom]
  rw [hmono, map_mul, hC_map, map_prod]
  by_cases hkill : ∃ v ∈ μ.support, ρ v = some false
  · simp only [hkill, ↓reduceIte]
    rcases hkill with ⟨v₀, hv₀, hρ₀⟩
    have hzero : restrictPolyHom R ρ (MvPolynomial.X v₀ ^ μ v₀) = 0 := by
      rw [map_pow]
      have hX : restrictPolyHom R ρ (MvPolynomial.X v₀) = 0 := by simp [restrictPolyHom, hρ₀]
      rw [hX, zero_pow (Finsupp.mem_support_iff.mp hv₀)]
    rw [Finset.prod_eq_zero hv₀ hzero, mul_zero]
  · simp only [hkill, ↓reduceIte]
    have hprod_eq : ∏ v ∈ μ.support, restrictPolyHom R ρ (MvPolynomial.X v ^ μ v) =
        ∏ v ∈ (μ.filter fun v => (ρ v).isNone).support,
          MvPolynomial.X v ^ ((μ.filter fun v => (ρ v).isNone) v) := by
      have hsupp : (μ.filter fun v => (ρ v).isNone).support =
          μ.support.filter fun v => (ρ v).isNone := by
        ext v
        simp [Finsupp.mem_support_iff, Finsupp.filter_apply]
      rw [hsupp, ← Finset.prod_filter_mul_prod_filter_not μ.support (fun v => (ρ v).isNone)]
      have h1 : ∏ v ∈ μ.support.filter (fun v => (ρ v).isNone),
          restrictPolyHom R ρ (MvPolynomial.X v ^ μ v) =
          ∏ v ∈ μ.support.filter (fun v => (ρ v).isNone),
            MvPolynomial.X v ^ ((μ.filter fun v => (ρ v).isNone) v) := by
        refine Finset.prod_congr rfl fun v hv => ?_
        have hnone : (ρ v).isNone = true := (Finset.mem_filter.mp hv).2
        have hρv : ρ v = none := Option.isNone_iff_eq_none.mp hnone
        rw [map_pow]
        have hX : restrictPolyHom R ρ (MvPolynomial.X v) = MvPolynomial.X v := by
          simp [restrictPolyHom, hρv]
        rw [hX, Finsupp.filter_apply]
        simp [hnone]
      have h2 : ∏ v ∈ μ.support.filter (fun v => ¬ ((ρ v).isNone = true)),
          restrictPolyHom R ρ (MvPolynomial.X v ^ μ v) = 1 := by
        apply Finset.prod_eq_one
        intro v hv
        obtain ⟨hv_supp, hnot⟩ := Finset.mem_filter.mp hv
        cases hρv : ρ v with
        | none => simp [hρv] at hnot
        | some b =>
            cases b with
            | false => exact absurd ⟨v, hv_supp, hρv⟩ hkill
            | true =>
                rw [map_pow]
                have hX : restrictPolyHom R ρ (MvPolynomial.X v) = 1 := by
                  simp [restrictPolyHom, hρv]
                rw [hX, one_pow]
      rw [h1, h2, mul_one]
    rw [hprod_eq, MvPolynomial.monomial_eq, Finsupp.prod]

/-- Support containment for `restrictPolyHom R ρ p`: every surviving monomial exponent is a
`Finsupp.filter` of some monomial in `p.support` not killed by `ρ`. -/
theorem support_restrictPolyHom_subset {R : Type} [CommRing R] {n : Nat}
    (ρ : PartialBoolRestrict n) (p : MvPolynomial (Fin n) R) :
    (restrictPolyHom R ρ p).support ⊆
      (p.support.filter fun μ => ¬ ∃ v ∈ μ.support, ρ v = some false).image
        (fun μ => μ.filter fun v => (ρ v).isNone) := by
  intro τ hτ
  have hp_eq : restrictPolyHom R ρ p =
      ∑ μ ∈ p.support, restrictPolyHom R ρ (MvPolynomial.monomial μ (p.coeff μ)) := by
    nth_rw 1 [MvPolynomial.as_sum p]
    rw [map_sum]
  rw [hp_eq] at hτ
  have hmem := Finset.mem_of_subset MvPolynomial.support_sum hτ
  rcases Finset.mem_biUnion.mp hmem with ⟨μ, hμ, hτ'⟩
  rw [restrictPolyHom_monomial] at hτ'
  split_ifs at hτ' with hkill
  · simp at hτ'
  · have hτ_eq : τ = μ.filter fun v => (ρ v).isNone :=
      Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hτ')
    exact Finset.mem_image.mpr ⟨μ, Finset.mem_filter.mpr ⟨hμ, hkill⟩, hτ_eq.symm⟩

/-- `restrictPolyHom R ρ` never increases total degree. -/
theorem polyDeg_restrictPolyHom_le {R : Type} [CommRing R] {n : Nat}
    (ρ : PartialBoolRestrict n) (p : MvPolynomial (Fin n) R) :
    polyDeg (restrictPolyHom R ρ p) ≤ polyDeg p := by
  dsimp only [polyDeg, MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro τ hτ
  rcases Finset.mem_image.mp (support_restrictPolyHom_subset ρ p hτ) with ⟨μ, hμ, rfl⟩
  have hμ_supp : μ ∈ p.support := (Finset.mem_filter.mp hμ).1
  have hle_μ : ((μ.filter fun v => (ρ v).isNone).sum fun _ e => e) ≤ μ.sum fun _ e => e := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
    apply Finset.sum_le_sum
    intro v _
    dsimp only [Finsupp.filter_apply]
    split_ifs <;> omega
  exact le_trans hle_μ (Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ e => e) hμ_supp)

/-- `restrictPolyHom R ρ` never increases monomial support size. -/
theorem polySize_restrictPolyHom_le {R : Type} [CommRing R] {n : Nat}
    (ρ : PartialBoolRestrict n) (p : MvPolynomial (Fin n) R) :
    polySize (restrictPolyHom R ρ p) ≤ polySize p := by
  dsimp only [polySize]
  exact le_trans (Finset.card_le_card (support_restrictPolyHom_subset ρ p))
    (le_trans Finset.card_image_le (Finset.card_filter_le _ _))

/-- Restricting an axiom list never increases `axiomsMaxDeg`. -/
theorem axiomsMaxDeg_map_restrictPolyHom_le {R : Type} [CommRing R] {n : Nat}
    (ρ : PartialBoolRestrict n) (axioms : List (MvPolynomial (Fin n) R)) :
    axiomsMaxDeg (axioms.map (restrictPolyHom R ρ)) ≤ axiomsMaxDeg axioms := by
  apply axiomsMaxDeg_le_of_all
  intro g hg
  rcases List.mem_map.mp hg with ⟨f, hf, rfl⟩
  exact le_trans (polyDeg_restrictPolyHom_le ρ f) (polyDeg_le_axiomsMaxDeg hf)

/-- One-to-one `PCStep` compiler under a partial Boolean restriction `ρ`. -/
def restrictPCStep {R : Type} [CommRing R] {n : Nat} (ρ : PartialBoolRestrict n) :
    PCStep R n → PCStep R n
  | .axiomStep j => .axiomStep j
  | .boolStep i =>
      match ρ i with
      | none => .boolStep i
      | some _ => .lincomb 0 0 0 0
  | .lincomb a i₁ b i₂ => .lincomb a i₁ b i₂
  | .mulVar i v =>
      match ρ v with
      | none => .mulVar i v
      | some false => .lincomb 0 0 0 0
      | some true => .lincomb 1 i 0 0

/-- Exact line-by-line correspondence for `restrictPCStep` on `pcLinesAux`. -/
theorem pcLinesAux_restrictPCStep {R : Type} [CommRing R] {n : Nat}
    (ρ : PartialBoolRestrict n) (axioms : List (MvPolynomial (Fin n) R)) :
    ∀ (steps : List (PCStep R n)) (acc : List (MvPolynomial (Fin n) R)),
      pcLinesAux (axioms.map (restrictPolyHom R ρ)) (acc.map (restrictPolyHom R ρ))
        (steps.map (restrictPCStep ρ)) =
      (pcLinesAux axioms acc steps).map (restrictPolyHom R ρ) := by
  intro steps
  induction steps with
  | nil => intro acc; rfl
  | cons s ss ih =>
      intro acc
      simp only [List.map_cons, pcLinesAux]
      have hget : ∀ (l : List (MvPolynomial (Fin n) R)) (idx : Nat),
          (l.map (restrictPolyHom R ρ)).getD idx 0 = restrictPolyHom R ρ (l.getD idx 0) := by
        intro l idx
        by_cases hi : idx < l.length
        · have hi' : idx < (l.map (restrictPolyHom R ρ)).length := by simpa using hi
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some,
            List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
            Option.getD_some]
        · have hi' : (l.map (restrictPolyHom R ρ)).length ≤ idx := by simp; omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi', Option.getD_none,
            List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
            Option.getD_none, map_zero]
      have hev : pcEvalStep (axioms.map (restrictPolyHom R ρ)) (acc.map (restrictPolyHom R ρ))
          (restrictPCStep ρ s) =
          restrictPolyHom R ρ (pcEvalStep axioms acc s) := by
        cases s with
        | axiomStep j =>
            dsimp only [restrictPCStep, pcEvalStep]
            exact hget axioms j
        | boolStep i =>
            dsimp only [restrictPCStep, pcEvalStep]
            rw [map_sub, map_pow]
            cases hρ : ρ i with
            | none =>
                simp [pcEvalStep, restrictPolyHom, hρ]
            | some b =>
                cases b <;> simp [pcEvalStep, restrictPolyHom, hρ]
        | lincomb a i₁ b i₂ =>
            dsimp only [restrictPCStep, pcEvalStep]
            rw [map_add, map_smul, map_smul, hget acc i₁, hget acc i₂]
        | mulVar i v =>
            dsimp only [restrictPCStep, pcEvalStep]
            rw [map_mul]
            cases hρ : ρ v with
            | none =>
                simp only [pcEvalStep, hget acc i]
                have hX : restrictPolyHom R ρ (MvPolynomial.X v) = MvPolynomial.X v := by
                  simp [restrictPolyHom, hρ]
                rw [hX]
            | some b =>
                cases b with
                | false =>
                    simp only [pcEvalStep, zero_smul, add_zero]
                    have hX : restrictPolyHom R ρ (MvPolynomial.X v) = 0 := by
                      simp [restrictPolyHom, hρ]
                    rw [hX, zero_mul]
                | true =>
                    simp only [pcEvalStep, one_smul, zero_smul, add_zero, hget acc i]
                    have hX : restrictPolyHom R ρ (MvPolynomial.X v) = 1 := by
                      simp [restrictPolyHom, hρ]
                    rw [hX, one_mul]
      rw [hev, ← List.map_singleton, ← List.map_append]
      exact ih (acc ++ [pcEvalStep axioms acc s])

/-- Restrict a `PCProof R axioms` by any partial Boolean restriction `ρ : PartialBoolRestrict n`. -/
noncomputable def restrictPCProof {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (ρ : PartialBoolRestrict n)
    (π : PCProof R axioms) :
    PCProof R (axioms.map (restrictPolyHom R ρ)) where
  steps := π.steps.map (restrictPCStep ρ)
  last_one := by
    have hlines : pcLines (axioms.map (restrictPolyHom R ρ)) (π.steps.map (restrictPCStep ρ)) =
        (pcLines axioms π.steps).map (restrictPolyHom R ρ) :=
      pcLinesAux_restrictPCStep ρ axioms π.steps []
    rw [hlines, List.getLast?_map, π.last_one, Option.map_some, map_one]

/-- Exact line-list correspondence for `restrictPCProof`. -/
theorem pc_restrict_lines_eq {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (ρ : PartialBoolRestrict n)
    (π : PCProof R axioms) :
    pcLines (axioms.map (restrictPolyHom R ρ)) (restrictPCProof ρ π).steps =
      (pcLines axioms π.steps).map (restrictPolyHom R ρ) :=
  pcLinesAux_restrictPCStep ρ axioms π.steps []

/-- **Restriction Closure of `PC_R` (`pc_restrict_degree_le`):**
restricting `π : PCProof R axioms` by `ρ` produces a valid `PCProof` of `axioms|_ρ` whose degree
equals the maximum degree of surviving restricted lines (hence `≤ π.deg`), and whose monomial
size is at most `π.size`. -/
theorem pc_restrict_degree_le {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (ρ : PartialBoolRestrict n)
    (π : PCProof R axioms) :
    (restrictPCProof ρ π).deg =
      ((pcLines axioms π.steps).map fun p => polyDeg (restrictPolyHom R ρ p)).foldl max 0 ∧
    (restrictPCProof ρ π).deg ≤ π.deg ∧
    (restrictPCProof ρ π).size ≤ π.size := by
  have hlines := pc_restrict_lines_eq ρ π
  have hdeg_eq : (restrictPCProof ρ π).deg =
      ((pcLines axioms π.steps).map fun p => polyDeg (restrictPolyHom R ρ p)).foldl max 0 := by
    dsimp only [PCProof.deg]
    rw [hlines, List.map_map]
    rfl
  have hdeg_le : (restrictPCProof ρ π).deg ≤ π.deg := by
    rw [hdeg_eq]
    have hfold : ∀ (l : List (MvPolynomial (Fin n) R)) (a b : Nat), a ≤ b →
        (l.map fun p => polyDeg (restrictPolyHom R ρ p)).foldl max a ≤
          (l.map polyDeg).foldl max b := by
      intro l
      induction l with
      | nil => intro a b hab; exact hab
      | cons p ps ih =>
          intro a b hab
          simp only [List.map_cons, List.foldl_cons]
          exact ih _ _ (max_le (le_trans hab (le_max_left _ _))
            (le_trans (polyDeg_restrictPolyHom_le ρ p) (le_max_right _ _)))
    exact hfold (pcLines axioms π.steps) 0 0 le_rfl
  have hsz_le : (restrictPCProof ρ π).size ≤ π.size := by
    dsimp only [PCProof.size]
    rw [hlines, List.map_map]
    have hsum : ∀ l : List (MvPolynomial (Fin n) R),
        (l.map (polySize ∘ restrictPolyHom R ρ)).sum ≤ (l.map polySize).sum := by
      intro l
      induction l with
      | nil => simp
      | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons, Function.comp_apply]
          exact Nat.add_le_add (polySize_restrictPolyHom_le ρ p) ih
    have hs := hsum (pcLines axioms π.steps)
    omega
  exact ⟨hdeg_eq, hdeg_le, hsz_le⟩

/-! ## Section 2: Fat-Monomial Counting & Partial-Restriction Monomial Killing -/

/-- Set of fat monomials (mentioning strictly more than `d` distinct variables) in `p`. -/
noncomputable def pcFatMonos {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) (d : Nat) : Finset (Fin n →₀ Nat) :=
  p.support.filter fun μ => d < μ.support.card

/-- Number of fat monomials (support size `> d`) in polynomial `p`. -/
noncomputable def pcFatLineCount {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) (d : Nat) : Nat :=
  (pcFatMonos p d).card

/-- Total number of fat monomial occurrences across a list of polynomials `lines`. -/
noncomputable def pcFatMonoSum {R : Type} [CommRing R] {n : Nat}
    (lines : List (MvPolynomial (Fin n) R)) (d : Nat) : Nat :=
  (lines.map fun p => pcFatLineCount p d).sum

/-- Number of fat monomial occurrences in `lines` containing variable `v`. -/
noncomputable def pcVarHits {R : Type} [CommRing R] {n : Nat}
    (lines : List (MvPolynomial (Fin n) R)) (d : Nat) (v : Fin n) : Nat :=
  (lines.map fun p => ((pcFatMonos p d).filter fun μ => v ∈ μ.support).card).sum

/-- Predicate asserting that every variable appearing in any line of `lines` belongs to `S`. -/
def PCLinesVarsIn {R : Type} [CommRing R] {n : Nat} (S : Finset (Fin n))
    (lines : List (MvPolynomial (Fin n) R)) : Prop :=
  ∀ p ∈ lines, ∀ μ ∈ p.support, ∀ v ∈ μ.support, v ∈ S

/-- `pcFatMonoSum` of a `PCProof` is strictly less than `π.size`. -/
theorem pcFatMonoSum_lt_size {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : PCProof R axioms) (d : Nat) :
    pcFatMonoSum (pcLines axioms π.steps) d < π.size := by
  have hle : ∀ l : List (MvPolynomial (Fin n) R),
      pcFatMonoSum l d ≤ (l.map polySize).sum := by
    intro l
    induction l with
    | nil => simp [pcFatMonoSum]
    | cons p ps ih =>
        simp only [pcFatMonoSum, List.map_cons, List.sum_cons] at ih ⊢
        exact Nat.add_le_add (Finset.card_filter_le _ _) ih
  have h := hle (pcLines axioms π.steps)
  dsimp only [PCProof.size]
  omega

/-- No monomial over `Fin n` can mention more than `n` distinct variables, so `pcFatMonoSum` at
threshold `d = n` is identically `0`. -/
theorem pcFatMonoSum_n_eq_zero {R : Type} [CommRing R] {n : Nat}
    (lines : List (MvPolynomial (Fin n) R)) :
    pcFatMonoSum lines n = 0 := by
  induction lines with
  | nil => rfl
  | cons p ps ih =>
      simp only [pcFatMonoSum, List.map_cons, List.sum_cons] at ih ⊢
      have hp0 : pcFatLineCount p n = 0 := by
        dsimp only [pcFatLineCount, pcFatMonos]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro μ _
        have hle : μ.support.card ≤ n := by simpa using Finset.card_le_univ μ.support
        omega
      omega

/-- If `pcFatMonoSum lines d = 0`, then every line `p ∈ lines` has `pcFatLineCount p d = 0`. -/
theorem pcFatLineCount_eq_zero_of_sum_eq_zero {R : Type} [CommRing R] {n : Nat}
    {lines : List (MvPolynomial (Fin n) R)} {d : Nat} (h : pcFatMonoSum lines d = 0) :
    ∀ p ∈ lines, pcFatLineCount p d = 0 := by
  induction lines with
  | nil => intro _ hp; cases hp
  | cons q qs ih =>
      simp only [pcFatMonoSum, List.map_cons, List.sum_cons] at h
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hmem
      · omega
      · dsimp only [pcFatMonoSum] at ih
        exact ih (by omega) p hmem

/-- Restricting variable `v` (to either `false` or `true`) removes `v` from all active variables. -/
theorem pcLinesVarsIn_restrictVar {R : Type} [CommRing R] {n : Nat}
    {S : Finset (Fin n)} {lines : List (MvPolynomial (Fin n) R)} (v : Fin n) (b : Bool)
    (hS : PCLinesVarsIn S lines) :
    PCLinesVarsIn (S.erase v) (lines.map (restrictVarHom R v b)) := by
  intro q hq τ hτ u hu
  rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
  rcases Finset.mem_image.mp (support_restrictPolyHom_subset (singleRestrict v b) p hτ) with
    ⟨μ, hμ, rfl⟩
  have hμ_supp : μ ∈ p.support := (Finset.mem_filter.mp hμ).1
  have hu_pos : (μ.filter fun w => (singleRestrict v b w).isNone) u ≠ 0 :=
    Finsupp.mem_support_iff.mp hu
  rw [Finsupp.filter_apply] at hu_pos
  dsimp only [singleRestrict] at hu_pos
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, Option.isNone_some, Bool.false_eq_true] at hu_pos
    exact absurd rfl hu_pos
  · simp only [huv, ↓reduceIte, Option.isNone_none] at hu_pos
    exact Finset.mem_erase.mpr ⟨huv, hS p hp μ hμ_supp u (Finsupp.mem_support_iff.mpr hu_pos)⟩

/-- Setting `v := false` kills every fat monomial containing `v`:
`pcFatMonoSum (lines.map (restrictVarHom R v false)) d + pcVarHits lines d v ≤ pcFatMonoSum lines d`. -/
theorem pcFatMonoSum_restrictVar_false_le {R : Type} [CommRing R] {n : Nat}
    (lines : List (MvPolynomial (Fin n) R)) (d : Nat) (v : Fin n) :
    pcFatMonoSum (lines.map (restrictVarHom R v false)) d + pcVarHits lines d v ≤
      pcFatMonoSum lines d := by
  induction lines with
  | nil => simp [pcFatMonoSum, pcVarHits]
  | cons p ps ih =>
      simp only [List.map_cons, pcFatMonoSum, pcVarHits, List.sum_cons] at ih ⊢
      have hline : pcFatLineCount (restrictVarHom R v false p) d +
          ((pcFatMonos p d).filter fun μ => v ∈ μ.support).card ≤ pcFatLineCount p d := by
        have hsub : pcFatMonos (restrictVarHom R v false p) d ⊆
            ((pcFatMonos p d).filter fun μ => v ∉ μ.support).image
              (fun μ => μ.filter fun w => (singleRestrict v false w).isNone) := by
          intro τ hτ
          obtain ⟨hτ_supp, hτ_fat⟩ := Finset.mem_filter.mp hτ
          rcases Finset.mem_image.mp (support_restrictPolyHom_subset (singleRestrict v false) p hτ_supp)
            with ⟨μ, hμ, rfl⟩
          obtain ⟨hμ_supp, hμ_nkill⟩ := Finset.mem_filter.mp hμ
          have hv_not : v ∉ μ.support := fun hv => hμ_nkill ⟨v, hv, by simp [singleRestrict]⟩
          have hcard_le : (μ.filter fun w => (singleRestrict v false w).isNone).support.card ≤
              μ.support.card := by
            apply Finset.card_le_card
            intro w hw
            have hne := Finsupp.mem_support_iff.mp hw
            dsimp only [Finsupp.filter_apply] at hne
            split_ifs at hne
            · exact Finsupp.mem_support_iff.mpr hne
            · exact absurd rfl hne
          exact Finset.mem_image.mpr
            ⟨μ, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hμ_supp, by omega⟩, hv_not⟩, rfl⟩
        have hc1 : pcFatLineCount (restrictVarHom R v false p) d ≤
            ((pcFatMonos p d).filter fun μ => v ∉ μ.support).card :=
          le_trans (Finset.card_le_card hsub) Finset.card_image_le
        have hpart := Finset.card_filter_add_card_filter_not
          (s := pcFatMonos p d) (p := fun μ : Fin n →₀ Nat => v ∈ μ.support)
        dsimp only [pcFatLineCount] at hc1 ⊢
        omega
      omega

/-- Setting `v := true` never increases `pcFatMonoSum`. -/
theorem pcFatMonoSum_restrictVar_true_le {R : Type} [CommRing R] {n : Nat}
    (lines : List (MvPolynomial (Fin n) R)) (d : Nat) (v : Fin n) :
    pcFatMonoSum (lines.map (restrictVarHom R v true)) d ≤ pcFatMonoSum lines d := by
  induction lines with
  | nil => simp [pcFatMonoSum]
  | cons p ps ih =>
      simp only [List.map_cons, pcFatMonoSum, List.sum_cons] at ih ⊢
      have hline : pcFatLineCount (restrictVarHom R v true p) d ≤ pcFatLineCount p d := by
        have hsub : pcFatMonos (restrictVarHom R v true p) d ⊆
            (pcFatMonos p d).image
              (fun μ => μ.filter fun w => (singleRestrict v true w).isNone) := by
          intro τ hτ
          obtain ⟨hτ_supp, hτ_fat⟩ := Finset.mem_filter.mp hτ
          rcases Finset.mem_image.mp (support_restrictPolyHom_subset (singleRestrict v true) p hτ_supp)
            with ⟨μ, hμ, rfl⟩
          have hμ_supp : μ ∈ p.support := (Finset.mem_filter.mp hμ).1
          have hcard_le : (μ.filter fun w => (singleRestrict v true w).isNone).support.card ≤
              μ.support.card := by
            apply Finset.card_le_card
            intro w hw
            have hne := Finsupp.mem_support_iff.mp hw
            dsimp only [Finsupp.filter_apply] at hne
            split_ifs at hne
            · exact Finsupp.mem_support_iff.mpr hne
            · exact absurd rfl hne
          exact Finset.mem_image.mpr ⟨μ, Finset.mem_filter.mpr ⟨hμ_supp, by omega⟩, rfl⟩
        exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
      omega

/-- **Double-Counting Heavy-Variable Lemma (`pc_exists_heavy_var`):**
if all lines of `lines` only mention variables in a nonempty set `S : Finset (Fin n)`, then some
variable `v ∈ S` appears in at least `(d + 1) / |S|` fraction of all fat monomials. -/
theorem pc_exists_heavy_var {R : Type} [CommRing R] {n : Nat}
    {S : Finset (Fin n)} (hS_ne : S.Nonempty)
    {lines : List (MvPolynomial (Fin n) R)} (hvars : PCLinesVarsIn S lines) (d : Nat) :
    ∃ v ∈ S, (d + 1) * pcFatMonoSum lines d ≤ S.card * pcVarHits lines d v := by
  have hsum_lb : (d + 1) * pcFatMonoSum lines d ≤ ∑ v ∈ S, pcVarHits lines d v := by
    induction lines with
    | nil => simp [pcFatMonoSum, pcVarHits]
    | cons p ps ih =>
        have hvp : ∀ μ ∈ p.support, ∀ v ∈ μ.support, v ∈ S :=
          hvars p List.mem_cons_self
        have hih := ih (fun q hq => hvars q (List.mem_cons_of_mem _ hq))
        simp only [pcFatMonoSum, pcVarHits, List.map_cons, List.sum_cons] at hih ⊢
        rw [Finset.sum_add_distrib, Nat.mul_add]
        have hline : (d + 1) * pcFatLineCount p d ≤
            ∑ v ∈ S, ((pcFatMonos p d).filter fun μ => v ∈ μ.support).card := by
          have hswap : ∑ v ∈ S, ((pcFatMonos p d).filter fun μ => v ∈ μ.support).card =
              ∑ μ ∈ pcFatMonos p d, (S.filter fun v => v ∈ μ.support).card := by
            simp only [Finset.card_filter]
            rw [Finset.sum_comm]
          rw [hswap]
          calc
            (d + 1) * pcFatLineCount p d = ∑ _μ ∈ pcFatMonos p d, (d + 1) := by
              simp [pcFatLineCount, Nat.mul_comm]
            _ ≤ ∑ μ ∈ pcFatMonos p d, (S.filter fun v => v ∈ μ.support).card := by
              apply Finset.sum_le_sum
              intro μ hμ
              obtain ⟨hμ_supp, hμ_fat⟩ := Finset.mem_filter.mp hμ
              have hsub : μ.support ⊆ S.filter fun v => v ∈ μ.support := fun v hv =>
                Finset.mem_filter.mpr ⟨hvp μ hμ_supp v hv, hv⟩
              exact le_trans (Nat.succ_le_of_lt hμ_fat) (Finset.card_le_card hsub)
        omega
  by_contra hall
  push Not at hall
  have hsum_lt : ∑ v ∈ S, S.card * pcVarHits lines d v <
      ∑ _v ∈ S, (d + 1) * pcFatMonoSum lines d :=
    Finset.sum_lt_sum_of_nonempty hS_ne hall
  rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hsum_lt
  have hmul := Nat.mul_le_mul_left S.card hsum_lb
  exact Nat.lt_irrefl _ (lt_of_le_of_lt hmul hsum_lt)

private theorem pcFatMonoSum_eq_zero_of_forall {R : Type} [CommRing R] {n : Nat}
    {lines : List (MvPolynomial (Fin n) R)} {d : Nat}
    (h : ∀ p ∈ lines, pcFatLineCount p d = 0) : pcFatMonoSum lines d = 0 := by
  induction lines with
  | nil => rfl
  | cons p ps ih =>
      simp only [pcFatMonoSum, List.map_cons, List.sum_cons]
      rw [h p List.mem_cons_self, zero_add]
      exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))

private theorem exists_pos_pcFatLineCount {R : Type} [CommRing R] {n : Nat}
    {lines : List (MvPolynomial (Fin n) R)} {d : Nat}
    (h : pcFatMonoSum lines d ≠ 0) : ∃ p ∈ lines, 0 < pcFatLineCount p d := by
  by_contra hno
  push Not at hno
  apply h
  exact pcFatMonoSum_eq_zero_of_forall fun p hp => Nat.le_zero.mp (hno p hp)

/-- Auxiliary greedy killing recursion: fixes at most `b` variables from `S` to `false` until
`pcFatMonoSum` reaches `0`. -/
private theorem ips_greedy_kill_aux {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (d m : Nat) :
    ∀ (b : Nat) (ρ : PartialBoolRestrict n) (S : Finset (Fin n)) (π : PCProof R axioms),
      S.card ≤ m →
      (∀ v ∈ S, ρ v = none) →
      PCLinesVarsIn S (pcLines (axioms.map (restrictPolyHom R ρ)) (restrictPCProof ρ π).steps) →
      (0 < m → pcFatMonoSum (pcLines (axioms.map (restrictPolyHom R ρ))
          (restrictPCProof ρ π).steps) d * (m - (d + 1)) ^ b < m ^ b) →
      ∃ ρ' : PartialBoolRestrict n,
        ρ'.fixedCount ≤ ρ.fixedCount + b ∧
        (∀ v, (ρ' v).isSome → ρ' v = some false ∨ ρ' v = ρ v) ∧
        pcFatMonoSum (pcLines (axioms.map (restrictPolyHom R ρ')) (restrictPCProof ρ' π).steps) d = 0 := by
  intro b
  induction b with
  | zero =>
      intro ρ S π hSm _ hvars hcond
      refine ⟨ρ, by omega, fun _ _ => Or.inr rfl, ?_⟩
      by_cases hm0 : m = 0
      · have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
        subst hS0
        refine pcFatMonoSum_eq_zero_of_forall fun p hp => ?_
        dsimp only [pcFatLineCount, pcFatMonos]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro μ hμ hgt
        rcases Finset.card_pos.mp (by omega : 0 < μ.support.card) with ⟨v, hv⟩
        exact Finset.notMem_empty v (hvars p hp μ hμ v hv)
      · have hlt := hcond (Nat.pos_of_ne_zero hm0)
        simp only [Nat.pow_zero, Nat.mul_one] at hlt
        omega
  | succ b' ih =>
      intro ρ S π hSm hfree hvars hcond
      let lines := pcLines (axioms.map (restrictPolyHom R ρ)) (restrictPCProof ρ π).steps
      by_cases hfz : pcFatMonoSum lines d = 0
      · exact ⟨ρ, by omega, fun _ _ => Or.inr rfl, hfz⟩
      · have hS_ne : S.Nonempty := by
          by_contra hempty
          have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
          subst hS0
          apply hfz
          refine pcFatMonoSum_eq_zero_of_forall fun p hp => ?_
          dsimp only [pcFatLineCount, pcFatMonos]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro μ hμ hgt
          rcases Finset.card_pos.mp (by omega : 0 < μ.support.card) with ⟨v, hv⟩
          exact Finset.notMem_empty v (hvars p hp μ hμ v hv)
        have hm_pos : 0 < m := lt_of_lt_of_le (Finset.card_pos.mpr hS_ne) hSm
        obtain ⟨v, hvS, hv_heavy⟩ := pc_exists_heavy_var hS_ne hvars d
        have hv_free : ρ v = none := hfree v hvS
        let ρ₁ := updateRestrict ρ v false
        have hlines1 : pcLines (axioms.map (restrictPolyHom R ρ₁)) (restrictPCProof ρ₁ π).steps =
            lines.map (restrictVarHom R v false) := by
          dsimp only [lines]
          rw [pc_restrict_lines_eq, pc_restrict_lines_eq, List.map_map]
          refine List.map_congr_left fun p _ => ?_
          exact restrictPolyHom_update R ρ v false hv_free p
        have hvars1 : PCLinesVarsIn (S.erase v)
            (pcLines (axioms.map (restrictPolyHom R ρ₁)) (restrictPCProof ρ₁ π).steps) := by
          rw [hlines1]
          exact pcLinesVarsIn_restrictVar v false hvars
        have hfree1 : ∀ u ∈ S.erase v, ρ₁ u = none := by
          intro u hu
          obtain ⟨huv, huS⟩ := Finset.mem_erase.mp hu
          simp [ρ₁, updateRestrict, huv, hfree u huS]
        have hS1_le : (S.erase v).card ≤ m := le_trans (Finset.card_erase_le) hSm
        have hcond1 : 0 < m →
            pcFatMonoSum (pcLines (axioms.map (restrictPolyHom R ρ₁))
              (restrictPCProof ρ₁ π).steps) d * (m - (d + 1)) ^ b' < m ^ b' := by
          intro _
          rw [hlines1]
          have hkill := pcFatMonoSum_restrictVar_false_le lines d v
          have hmh : (d + 1) * pcFatMonoSum lines d ≤ m * pcVarHits lines d v :=
            le_trans hv_heavy (Nat.mul_le_mul_right _ hSm)
          have hstep : pcFatMonoSum (lines.map (restrictVarHom R v false)) d * m ≤
              pcFatMonoSum lines d * (m - (d + 1)) := by
            by_cases hdm : d + 1 ≤ m
            · have h1 : pcFatMonoSum (lines.map (restrictVarHom R v false)) d * m +
                  pcVarHits lines d v * m ≤ pcFatMonoSum lines d * m := by
                rw [← Nat.add_mul]
                exact Nat.mul_le_mul_right m hkill
              have h2 : pcFatMonoSum lines d * (d + 1) ≤ pcVarHits lines d v * m := by
                rw [Nat.mul_comm _ (d + 1), Nat.mul_comm _ m]
                exact hmh
              have h3 : pcFatMonoSum lines d * (m - (d + 1)) + pcFatMonoSum lines d * (d + 1) =
                  pcFatMonoSum lines d * m := by
                rw [← Nat.mul_add, Nat.sub_add_cancel hdm]
              omega
            · exfalso
              rcases exists_pos_pcFatLineCount hfz with ⟨p, hp, hpc⟩
              rcases Finset.card_pos.mp hpc with ⟨μ, hμ⟩
              obtain ⟨hμ_supp, hμ_fat⟩ := Finset.mem_filter.mp hμ
              have hsub : μ.support ⊆ S := fun u hu => hvars p hp μ hμ_supp u hu
              have hcard : μ.support.card ≤ m := le_trans (Finset.card_le_card hsub) hSm
              omega
          have hmul_lt : pcFatMonoSum (lines.map (restrictVarHom R v false)) d *
              (m - (d + 1)) ^ b' * m < m ^ b' * m := by
            calc
              pcFatMonoSum (lines.map (restrictVarHom R v false)) d * (m - (d + 1)) ^ b' * m
                  = (pcFatMonoSum (lines.map (restrictVarHom R v false)) d * m) *
                      (m - (d + 1)) ^ b' := by ring
              _ ≤ (pcFatMonoSum lines d * (m - (d + 1))) * (m - (d + 1)) ^ b' :=
                    Nat.mul_le_mul_right _ hstep
              _ = pcFatMonoSum lines d * (m - (d + 1)) ^ (b' + 1) := by
                    rw [Nat.pow_succ]; ring
              _ < m ^ (b' + 1) := hcond hm_pos
              _ = m ^ b' * m := Nat.pow_succ m b'
          exact Nat.lt_of_mul_lt_mul_right hmul_lt
        obtain ⟨ρ', hfix', hvals', hkill'⟩ := ih ρ₁ (S.erase v) π hS1_le hfree1 hvars1 hcond1
        refine ⟨ρ', ?_, ?_, hkill'⟩
        · have h1 := updateRestrict_fixedCount_le ρ v false
          dsimp only [ρ₁] at hfix'
          omega
        · intro u hu
          rcases hvals' u hu with hfalse | hρ1
          · exact Or.inl hfalse
          · by_cases huv : u = v
            · subst huv
              left
              simpa [ρ₁, updateRestrict] using hρ1
            · right
              simpa [ρ₁, updateRestrict, huv] using hρ1

/-- **Monomial-Size Killing via Partial Boolean Restrictions
(`ips_random_restriction_kills_high_deg`):**
given any `π : PCProof R axioms` over `n` variables, threshold `d`, and budget `b` such that
`pcFatMonoSum (pcLines axioms π.steps) d * (n - (d + 1)) ^ b < n ^ b` (in particular whenever
`π.size * (n - (d + 1)) ^ b ≤ n ^ b`), there exists a partial Boolean restriction
`ρ : PartialBoolRestrict n` fixing at most `b` variables (all to `false`) that kills EVERY
monomial of support size `> d` in `restrictPCProof ρ π`. -/
theorem ips_random_restriction_kills_high_deg {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : PCProof R axioms) (d b : Nat)
    (hcount : 0 < n → pcFatMonoSum (pcLines axioms π.steps) d * (n - (d + 1)) ^ b < n ^ b) :
    ∃ ρ : PartialBoolRestrict n,
      ρ.fixedCount ≤ b ∧
      (∀ v, (ρ v).isSome → ρ v = some false) ∧
      pcFatMonoSum (pcLines (axioms.map (restrictPolyHom R ρ)) (restrictPCProof ρ π).steps) d = 0 := by
  have hlines0 : pcLines (axioms.map (restrictPolyHom R (emptyRestrict n)))
      (restrictPCProof (emptyRestrict n) π).steps = pcLines axioms π.steps := by
    rw [pc_restrict_lines_eq]
    have hmap : (pcLines axioms π.steps).map (restrictPolyHom R (emptyRestrict n)) =
        pcLines axioms π.steps := by
      simpa using List.map_congr_left (l := pcLines axioms π.steps)
        (fun p _ => restrictPolyHom_empty R p)
    exact hmap
  have hcond0 : 0 < n →
      pcFatMonoSum (pcLines (axioms.map (restrictPolyHom R (emptyRestrict n)))
        (restrictPCProof (emptyRestrict n) π).steps) d * (n - (d + 1)) ^ b < n ^ b := by
    rw [hlines0]; exact hcount
  obtain ⟨ρ, hfix, hvals, hkill⟩ :=
    ips_greedy_kill_aux d n b (emptyRestrict n) Finset.univ π
      (by simp) (fun _ _ => rfl) (fun _ _ _ _ v _ => Finset.mem_univ v) hcond0
  refine ⟨ρ, by simpa using hfix, fun v hv => ?_, hkill⟩
  rcases hvals v hv with hfalse | hemp
  · exact hfalse
  · simp [emptyRestrict] at hemp
    simp [hemp] at hv

/-! ## Section 3: Fat-Free `PC` Multilinearization & Asymmetric Restriction Stitching -/

/-- Monomial-wise multilinearization difference `monomial μ 1 - monomial (clampMono μ) 1` is
derivable in `PC_R` in degree `≤ D` whenever `deg μ ≤ D` and `2 ≤ D`. -/
private theorem derivableInDeg_mono_sub_clamp {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) {D : Nat} (hD2 : 2 ≤ D) :
    ∀ (k : Nat) (μ : Fin n →₀ Nat),
      (μ.sum fun _ e => e) ≤ D →
      (μ.sum fun _ e => e) - ((clampMono μ).sum fun _ e => e) ≤ k →
      DerivableInDeg axioms D
        (MvPolynomial.monomial μ (1 : R) - MvPolynomial.monomial (clampMono μ) 1) := by
  intro k
  induction k with
  | zero =>
      intro μ _ hdiff0
      have heq : μ = clampMono μ := by
        ext i
        have hle : ∀ j : Fin n, clampMono μ j ≤ μ j := by
          intro j
          simp only [clampMono_apply]
          split_ifs <;> omega
        have hsum_le : (clampMono μ).sum (fun _ e => e) ≤ μ.sum (fun _ e => e) := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
          exact Finset.sum_le_sum fun j _ => hle j
        have hsum_eq : ∑ j : Fin n, clampMono μ j = ∑ j : Fin n, μ j := by
          have h1 : (clampMono μ).sum (fun _ e => e) = ∑ j : Fin n, clampMono μ j :=
            Finsupp.sum_fintype _ _ (fun _ => rfl)
          have h2 : μ.sum (fun _ e => e) = ∑ j : Fin n, μ j :=
            Finsupp.sum_fintype _ _ (fun _ => rfl)
          omega
        by_contra hne
        have hlt : clampMono μ i < μ i := Nat.lt_of_le_of_ne (hle i) (Ne.symm hne)
        have hsum_lt : ∑ j : Fin n, clampMono μ j < ∑ j : Fin n, μ j :=
          Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hlt⟩
        omega
      nth_rw 1 [heq]
      rw [sub_self]
      exact derivableInDeg_zero axioms D
  | succ k' ih =>
      intro μ hμD hdiff
      by_cases hall : ∀ i : Fin n, μ i ≤ 1
      · have heq : μ = clampMono μ := by
          ext i
          have hi := hall i
          simp only [clampMono_apply]
          split_ifs <;> omega
        nth_rw 1 [heq]
        rw [sub_self]
        exact derivableInDeg_zero axioms D
      · push Not at hall
        rcases hall with ⟨i, hi2⟩
        let μ' : Fin n →₀ Nat := μ - Finsupp.single i 1
        let μ'' : Fin n →₀ Nat := μ - Finsupp.single i 2
        have hclamp : clampMono μ' = clampMono μ := by
          ext j
          simp only [clampMono_apply, μ', Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hij : i = j
          · subst hij; simp only [↓reduceIte]; split_ifs <;> omega
          · simp [hij]
        have hadd1 : μ'' + Finsupp.single i 2 = μ := by
          ext j
          simp only [Finsupp.add_apply, μ'', Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hij : i = j
          · subst hij; simp only [↓reduceIte]; omega
          · simp [hij]
        have hadd2 : μ'' + Finsupp.single i 1 = μ' := by
          ext j
          simp only [Finsupp.add_apply, μ'', μ', Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hij : i = j
          · subst hij; simp only [↓reduceIte]; omega
          · simp [hij]
        have hsum_μ' : (μ'.sum fun _ e => e) + 1 = μ.sum fun _ e => e := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
          have h1 : (∑ j : Fin n, μ' j) + (∑ j : Fin n, Finsupp.single i 1 j) =
              ∑ j : Fin n, μ j := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [μ', Finsupp.tsub_apply, Finsupp.single_apply]
            by_cases hij : i = j
            · subst hij; simp only [↓reduceIte]; omega
            · simp [hij]
          have h2 : ∑ j : Fin n, Finsupp.single i 1 j = 1 := by
            simp [Finsupp.single_apply]
          omega
        have hsum_μ'' : (μ''.sum fun _ e => e) + 2 = μ.sum fun _ e => e := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
          have h1 : (∑ j : Fin n, μ'' j) + (∑ j : Fin n, Finsupp.single i 2 j) =
              ∑ j : Fin n, μ j := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [μ'', Finsupp.tsub_apply, Finsupp.single_apply]
            by_cases hij : i = j
            · subst hij; simp only [↓reduceIte]; omega
            · simp [hij]
          have h2 : ∑ j : Fin n, Finsupp.single i 2 j = 2 := by
            simp [Finsupp.single_apply]
          omega
        have hstep : MvPolynomial.monomial μ (1 : R) - MvPolynomial.monomial μ' 1 =
            MvPolynomial.monomial μ'' (1 : R) * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) := by
          have hX2 : (MvPolynomial.X i ^ 2 : MvPolynomial (Fin n) R) =
              MvPolynomial.monomial (Finsupp.single i 2) 1 := by
            rw [MvPolynomial.X_pow_eq_monomial]
          have hX1 : (MvPolynomial.X i : MvPolynomial (Fin n) R) =
              MvPolynomial.monomial (Finsupp.single i 1) 1 := by
            rw [← pow_one (MvPolynomial.X i), MvPolynomial.X_pow_eq_monomial]
          rw [hX2, hX1, mul_sub, MvPolynomial.monomial_mul_monomial,
            MvPolynomial.monomial_mul_monomial, mul_one, hadd1, hadd2]
        have hder_step : DerivableInDeg axioms D
            (MvPolynomial.monomial μ (1 : R) - MvPolynomial.monomial μ' 1) := by
          rw [hstep]
          refine derivableInDeg_mul_poly (derivableInDeg_bool axioms hD2 i) ?_
          have h1 : polyDeg (MvPolynomial.monomial μ'' (1 : R)) ≤ μ''.sum fun _ e => e :=
            MvPolynomial.totalDegree_monomial_le μ'' (1 : R)
          have h2 : polyDeg (MvPolynomial.X i ^ 2 - MvPolynomial.X i : MvPolynomial (Fin n) R) ≤ 2 := by
            dsimp only [polyDeg]
            rw [sub_eq_add_neg]
            have ha := MvPolynomial.totalDegree_add
              (MvPolynomial.X i ^ 2 : MvPolynomial (Fin n) R) (-MvPolynomial.X i)
            have hp := MvPolynomial.totalDegree_pow (MvPolynomial.X i : MvPolynomial (Fin n) R) 2
            have hx := polyDeg_X_le (R := R) i
            dsimp only [polyDeg] at hx
            have hn : (-MvPolynomial.X i : MvPolynomial (Fin n) R).totalDegree ≤ 1 := by
              have hsupp : (-MvPolynomial.X i : MvPolynomial (Fin n) R).support =
                  (MvPolynomial.X i : MvPolynomial (Fin n) R).support := by
                ext m; simp [MvPolynomial.mem_support_iff]
              dsimp only [MvPolynomial.totalDegree] at hx ⊢
              rw [hsupp]; exact hx
            omega
          omega
        have hder_rest := ih μ' (by omega) (by rw [hclamp]; omega)
        rw [hclamp] at hder_rest
        have hcomb : MvPolynomial.monomial μ (1 : R) - MvPolynomial.monomial (clampMono μ) 1 =
            (MvPolynomial.monomial μ (1 : R) - MvPolynomial.monomial μ' 1) +
            (MvPolynomial.monomial μ' (1 : R) - MvPolynomial.monomial (clampMono μ) 1) := by ring
        rw [hcomb]
        exact derivableInDeg_add hder_step hder_rest

/-- For any polynomial `p` of degree `≤ D` (with `2 ≤ D`), `p - mlPoly p` is derivable in `PC_R`
from the Boolean axioms alone in degree `≤ D`. -/
theorem derivableInDeg_sub_mlPoly {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) {D : Nat} (hD2 : 2 ≤ D)
    {p : MvPolynomial (Fin n) R} (hpD : polyDeg p ≤ D) :
    DerivableInDeg axioms D (p - mlPoly p) := by
  have heq : p - mlPoly p =
      ∑ μ ∈ p.support,
        p.coeff μ • (MvPolynomial.monomial μ (1 : R) - MvPolynomial.monomial (clampMono μ) 1) := by
    nth_rw 1 [MvPolynomial.as_sum p, mlPoly_eq_sum p, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [smul_sub, MvPolynomial.smul_monomial, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [heq]
  apply derivableInDeg_finset_sum
  intro μ hμ
  have hμD : (μ.sum fun _ e => e) ≤ D :=
    le_trans (Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ e => e) hμ) hpD
  exact derivableInDeg_smul (p.coeff μ)
    (derivableInDeg_mono_sub_clamp axioms hD2 _ μ hμD le_rfl)

/-- If `pcFatLineCount p d = 0`, then `polyDeg (mlPoly p) ≤ d`. -/
theorem polyDeg_mlPoly_le_of_pcFatZero {R : Type} [CommRing R] {n d : Nat}
    {p : MvPolynomial (Fin n) R} (hfz : pcFatLineCount p d = 0) :
    polyDeg (mlPoly p) ≤ d := by
  dsimp only [polyDeg, MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro τ hτ
  rw [mlPoly_eq_sum] at hτ
  rcases Finset.mem_biUnion.mp (Finset.mem_of_subset MvPolynomial.support_sum hτ) with ⟨μ, hμ, hτ'⟩
  have hτ_eq : τ = clampMono μ := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hτ')
  subst hτ_eq
  have hnot_fat : ¬ d < μ.support.card := by
    have hemp : pcFatMonos p d = ∅ := Finset.card_eq_zero.mp hfz
    intro hgt
    have hmem : μ ∈ pcFatMonos p d := Finset.mem_filter.mpr ⟨hμ, hgt⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty μ hmem
  have hsum_eq : (clampMono μ).sum (fun _ e => e) = μ.support.card := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    calc
      ∑ i : Fin n, clampMono μ i = ∑ i : Fin n, if i ∈ μ.support then (1 : Nat) else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [clampMono_apply, Finsupp.mem_support_iff]
        split_ifs <;> simp_all
      _ = (Finset.univ.filter fun i : Fin n => i ∈ μ.support).card := by
        rw [Finset.sum_boole]; simp
      _ = μ.support.card := by
        congr 1; ext i; simp
  omega

/-- **Fat-Free `PC_R` Multilinearization (`pc_multilinearize_of_fatZero`):**
any `π : PCProof R axioms` whose lines all have `pcFatLineCount p d = 0` compiles to a
`PCProof R axioms` of total degree `≤ max (axiomsMaxDeg axioms) (d + 1)`. -/
theorem pc_multilinearize_of_fatZero {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (d : Nat) (π : PCProof R axioms)
    (hfz : ∀ p ∈ pcLines axioms π.steps, pcFatLineCount p d = 0) :
    ∃ π' : PCProof R axioms, π'.deg ≤ max (axiomsMaxDeg axioms) (d + 1) := by
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨π, ?_⟩
    dsimp only [PCProof.deg]
    refine (by
      have hfold : ∀ (l : List Nat) (a M : Nat), a ≤ M → (∀ x ∈ l, x ≤ M) → l.foldl max a ≤ M := by
        intro l
        induction l with
        | nil => intro a M ha _; exact ha
        | cons x xs ih =>
            intro a M ha hxs
            simp only [List.foldl_cons]
            exact ih _ M (max_le ha (hxs x List.mem_cons_self))
              (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
      refine hfold _ 0 (max (axiomsMaxDeg axioms) 1) (Nat.zero_le _) fun x hx => ?_
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
      have hp0 : polyDeg p = 0 := by
        dsimp only [polyDeg, MvPolynomial.totalDegree]
        apply Nat.eq_zero_of_le_zero
        apply Finset.sup_le
        intro μ hμ
        have hcard0 : μ.support.card = 0 := by
          have hemp : pcFatMonos p 0 = ∅ := Finset.card_eq_zero.mp (hfz p hp)
          by_contra hne
          have hmem : μ ∈ pcFatMonos p 0 := Finset.mem_filter.mpr ⟨hμ, Nat.pos_of_ne_zero hne⟩
          rw [hemp] at hmem
          exact Finset.notMem_empty μ hmem
        have hμ0 : μ = 0 := Finsupp.support_eq_empty.mp (Finset.card_eq_zero.mp hcard0)
        subst hμ0
        simp
      omega)
  · let D := max (axiomsMaxDeg axioms) (d + 1)
    have hD2 : 2 ≤ D := by dsimp only [D]; omega
    have hml_smul : ∀ (a : R) (p : MvPolynomial (Fin n) R), mlPoly (a • p) = a • mlPoly p := by
      intro a p
      nth_rw 1 [MvPolynomial.as_sum p]
      rw [Finset.smul_sum, mlPoly_sum, mlPoly_eq_sum p, Finset.smul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [MvPolynomial.smul_monomial, mlPoly_monomial, MvPolynomial.smul_monomial]
    have hinv : ∀ (steps : List (PCStep R n)) (acc : List (MvPolynomial (Fin n) R)),
        (∀ p ∈ acc, pcFatLineCount p d = 0 ∧ DerivableInDeg axioms D (mlPoly p)) →
        (∀ p ∈ pcLinesAux axioms acc steps, pcFatLineCount p d = 0) →
        ∀ p ∈ pcLinesAux axioms acc steps, DerivableInDeg axioms D (mlPoly p) := by
      intro steps
      induction steps with
      | nil => intro acc hacc _ p hp; exact (hacc p hp).2
      | cons s ss ih =>
          intro acc hacc hfat p hp
          let p_new := pcEvalStep axioms acc s
          have hp_mem : p_new ∈ pcLinesAux axioms acc (s :: ss) :=
            pcLinesAux_prefix_mem axioms (acc ++ [p_new]) ss p_new (by simp)
          have hp_fz : pcFatLineCount p_new d = 0 := hfat p_new hp_mem
          have hp_der : DerivableInDeg axioms D (mlPoly p_new) := by
            cases s with
            | axiomStep j =>
                dsimp only [p_new, pcEvalStep]
                by_cases hj : j < axioms.length
                · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
                  have hax_deg : polyDeg axioms[j] ≤ D :=
                    le_trans (polyDeg_le_axiomsMaxDeg (List.getElem_mem hj)) (le_max_left _ _)
                  have h1 := derivableInDeg_axiom hj hax_deg
                  have h2 := derivableInDeg_sub_mlPoly axioms hD2 hax_deg
                  have heq : mlPoly axioms[j] = axioms[j] - (axioms[j] - mlPoly axioms[j]) := by ring
                  rw [heq]
                  exact derivableInDeg_sub h1 h2
                · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj),
                    Option.getD_none, mlPoly_zero]
                  exact derivableInDeg_zero axioms D
            | boolStep i =>
                dsimp only [p_new, pcEvalStep]
                have h0 : mlPoly (MvPolynomial.X i ^ 2 - MvPolynomial.X i : MvPolynomial (Fin n) R) =
                    0 := by simpa using mlPoly_mul_boolAx (1 : MvPolynomial (Fin n) R) i
                rw [h0]
                exact derivableInDeg_zero axioms D
            | lincomb a idx₁ b idx₂ =>
                dsimp only [p_new, pcEvalStep]
                have hget : ∀ idx, DerivableInDeg axioms D (mlPoly (acc.getD idx 0)) := by
                  intro idx
                  by_cases hi : idx < acc.length
                  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
                    exact (hacc _ (List.getElem_mem hi)).2
                  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
                      Option.getD_none, mlPoly_zero]
                    exact derivableInDeg_zero axioms D
                rw [mlPoly_add, hml_smul, hml_smul]
                exact derivableInDeg_lincomb a b (hget idx₁) (hget idx₂)
            | mulVar idx v =>
                dsimp only [p_new, pcEvalStep]
                by_cases hi : idx < acc.length
                · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
                  obtain ⟨hq_fz, hq_der⟩ := hacc _ (List.getElem_mem hi)
                  have hq_ml_deg : polyDeg (mlPoly acc[idx]) ≤ d :=
                    polyDeg_mlPoly_le_of_pcFatZero hq_fz
                  have hX_deg : polyDeg (MvPolynomial.X v * mlPoly acc[idx]) ≤ D := by
                    have hm := MvPolynomial.totalDegree_mul (MvPolynomial.X v) (mlPoly acc[idx])
                    have hx := polyDeg_X_le (R := R) v
                    dsimp only [polyDeg, D] at hx hq_ml_deg ⊢
                    omega
                  have hmul_der := derivableInDeg_mul_X v hq_der hX_deg
                  have hsub_der := derivableInDeg_sub_mlPoly axioms hD2 hX_deg
                  have hml_eq : mlPoly (MvPolynomial.X v * acc[idx]) =
                      mlPoly (MvPolynomial.X v * mlPoly acc[idx]) := by
                    rw [mul_comm (MvPolynomial.X v) acc[idx], mlPoly_mul_left,
                      mul_comm (mlPoly acc[idx]) (MvPolynomial.X v)]
                  have hcomb : mlPoly (MvPolynomial.X v * acc[idx]) =
                      MvPolynomial.X v * mlPoly acc[idx] -
                        (MvPolynomial.X v * mlPoly acc[idx] -
                          mlPoly (MvPolynomial.X v * mlPoly acc[idx])) := by
                    rw [hml_eq]; ring
                  rw [hcomb]
                  exact derivableInDeg_sub hmul_der hsub_der
                · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
                    Option.getD_none, mul_zero, mlPoly_zero]
                  exact derivableInDeg_zero axioms D
          apply ih (acc ++ [p_new]) _ hfat p hp
          intro q hq
          rcases List.mem_append.mp hq with hq0 | hq1
          · exact hacc q hq0
          · rw [List.mem_singleton.mp hq1]
            exact ⟨hp_fz, hp_der⟩
    have hmem1 : (1 : MvPolynomial (Fin n) R) ∈ pcLines axioms π.steps :=
      List.mem_of_getLast? π.last_one
    have hder1 := hinv π.steps [] (fun _ h => by cases h) hfz 1 hmem1
    rw [mlPoly_one] at hder1
    exact pcProof_of_derivableInDeg_one hder1

/-- **Asymmetric `PC_R` Restriction Stitching (`stitch_restricted_pc_proofs`):**
given refutations `π₀` of `axioms|_{v := false}` and `pf1` of `axioms|_{v := true}`, stitches them
into a single `PCProof R axioms` of degree `≤ max (axiomsMaxDeg axioms + 1) (max (π₀.deg + 1) pf1.deg)`. -/
theorem stitch_restricted_pc_proofs {R : Type} [CommRing R] [Nontrivial R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (v : Fin n)
    (π₀ : PCProof R (axioms.map (restrictVarHom R v false)))
    (pf1 : PCProof R (axioms.map (restrictVarHom R v true))) :
    ∃ π : PCProof R axioms,
      π.deg ≤ max (axiomsMaxDeg axioms + 1) (max (π₀.deg + 1) pf1.deg) := by
  let D := max (axiomsMaxDeg axioms + 1) (max (π₀.deg + 1) pf1.deg)
  by_cases hax0 : axiomsMaxDeg axioms = 0
  · have hmap_eq : axioms.map (restrictVarHom R v false) = axioms := by
      calc
        axioms.map (restrictVarHom R v false) = axioms.map id := by
          refine List.map_congr_left fun f hf => ?_
          have hdeg0 : polyDeg f = 0 := Nat.le_zero.mp (hax0 ▸ polyDeg_le_axiomsMaxDeg hf)
          have hf_C : f = MvPolynomial.C (f.coeff 0) :=
            MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
          rw [hf_C]
          simp [restrictVarHom, restrictPolyHom]
        _ = axioms := List.map_id axioms
    have hpc : pcLines axioms π₀.steps =
        pcLines (axioms.map (restrictVarHom R v false)) π₀.steps :=
      congrArg (fun a => pcLines a π₀.steps) hmap_eq.symm
    have hlast : (pcLines axioms π₀.steps).getLast? = some 1 := by
      rw [hpc]
      exact π₀.last_one
    refine ⟨⟨π₀.steps, hlast⟩, ?_⟩
    have hdeg_eq : (⟨π₀.steps, hlast⟩ : PCProof R axioms).deg = π₀.deg := by
      dsimp only [PCProof.deg]
      rw [hpc]
    rw [hdeg_eq]
    exact le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  · have hD2 : 2 ≤ D := by dsimp only [D]; omega
    let oneSub : MvPolynomial (Fin n) R := 1 - MvPolynomial.X v
    have honeSub_deg : polyDeg oneSub ≤ 1 := by
      dsimp only [oneSub, polyDeg]
      rw [sub_eq_add_neg]
      have ha := MvPolynomial.totalDegree_add (1 : MvPolynomial (Fin n) R) (-MvPolynomial.X v)
      have hx := polyDeg_X_le (R := R) v
      have hn : (-MvPolynomial.X v : MvPolynomial (Fin n) R).totalDegree ≤ 1 := by
        have hsupp : (-MvPolynomial.X v : MvPolynomial (Fin n) R).support =
            (MvPolynomial.X v : MvPolynomial (Fin n) R).support := by
          ext m; simp [MvPolynomial.mem_support_iff]
        dsimp only [MvPolynomial.totalDegree] at hx ⊢
        rw [hsupp]; exact hx
      rw [MvPolynomial.totalDegree_one] at ha
      omega
    -- Half 1: Derive `1 - X v` by lifting every line `p` of `π₀` to `(1 - X v) * p`.
    have hlift0_ax : ∀ (j : Nat) (hj : j < axioms.length),
        DerivableInDeg axioms D (oneSub * restrictVarHom R v false axioms[j]) := by
      intro j hj
      let f := axioms[j]
      have hf_deg : polyDeg f ≤ axiomsMaxDeg axioms := polyDeg_le_axiomsMaxDeg (List.getElem_mem hj)
      have hder_f : DerivableInDeg axioms D f :=
        derivableInDeg_axiom hj (le_trans hf_deg (by dsimp only [D]; omega))
      have hder_mul : DerivableInDeg axioms D (oneSub * f) :=
        derivableInDeg_mul_poly hder_f (by dsimp only [D]; omega)
      have hdiff : oneSub * f - oneSub * restrictVarHom R v false f =
          ∑ μ ∈ f.support.filter (fun μ => v ∈ μ.support),
            f.coeff μ • (-MvPolynomial.monomial (μ - Finsupp.single v 1) (1 : R) *
              (MvPolynomial.X v ^ 2 - MvPolynomial.X v)) := by
        rw [← mul_sub]
        have hres : restrictVarHom R v false f =
            ∑ μ ∈ f.support, restrictVarHom R v false (MvPolynomial.monomial μ (f.coeff μ)) := by
          nth_rw 1 [MvPolynomial.as_sum f]
          rw [map_sum]
        rw [hres]
        nth_rw 1 [MvPolynomial.as_sum f]
        rw [← Finset.sum_sub_distrib, Finset.mul_sum,
          ← Finset.sum_filter_add_sum_filter_not f.support (fun μ => v ∈ μ.support)]
        have hnot : ∑ μ ∈ f.support.filter (fun μ => v ∉ μ.support),
            oneSub * (MvPolynomial.monomial μ (f.coeff μ) -
              restrictVarHom R v false (MvPolynomial.monomial μ (f.coeff μ))) = 0 := by
          apply Finset.sum_eq_zero
          intro μ hμ
          have hvn : v ∉ μ.support := (Finset.mem_filter.mp hμ).2
          rw [restrictPolyHom_monomial]
          have hnk : ¬ ∃ u ∈ μ.support, singleRestrict v false u = some false := by
            rintro ⟨u, hu, hsu⟩
            dsimp only [singleRestrict] at hsu
            by_cases huv : u = v
            · exact hvn (huv ▸ hu)
            · simp [huv] at hsu
          have hflt : (μ.filter fun u => (singleRestrict v false u).isNone) = μ := by
            ext u
            rw [Finsupp.filter_apply]
            dsimp only [singleRestrict]
            by_cases huv : u = v
            · subst huv
              simp [Finsupp.notMem_support_iff.mp hvn]
            · simp [huv]
          simp only [hnk, ↓reduceIte, hflt, sub_self, mul_zero]
        rw [hnot, add_zero]
        refine Finset.sum_congr rfl fun μ hμ => ?_
        have hv : v ∈ μ.support := (Finset.mem_filter.mp hμ).2
        have hpos : 1 ≤ μ v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
        rw [restrictPolyHom_monomial]
        have hk : ∃ u ∈ μ.support, singleRestrict v false u = some false :=
          ⟨v, hv, by simp [singleRestrict]⟩
        simp only [hk, ↓reduceIte, sub_zero]
        have hadd1 : (μ - Finsupp.single v 1) + Finsupp.single v 1 = μ := by
          ext u
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases huv : v = u
          · subst huv; simp only [↓reduceIte]; omega
          · simp [huv]
        have hX1 : (MvPolynomial.X v : MvPolynomial (Fin n) R) =
            MvPolynomial.monomial (Finsupp.single v 1) 1 := by
          rw [← pow_one (MvPolynomial.X v), MvPolynomial.X_pow_eq_monomial]
        have hfac : MvPolynomial.monomial μ (f.coeff μ) =
            f.coeff μ • (MvPolynomial.monomial (μ - Finsupp.single v 1) 1 * MvPolynomial.X v) := by
          rw [hX1, MvPolynomial.monomial_mul_monomial, mul_one, hadd1, MvPolynomial.smul_monomial,
            smul_eq_mul, mul_one]
        rw [hfac, mul_smul_comm]
        congr 1
        dsimp only [oneSub]
        ring
      have hder_diff : DerivableInDeg axioms D (oneSub * f - oneSub * restrictVarHom R v false f) := by
        rw [hdiff]
        apply derivableInDeg_finset_sum
        intro μ hμ
        obtain ⟨hμ_supp, hv⟩ := Finset.mem_filter.mp hμ
        have hpos : 1 ≤ μ v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
        have hμ_le : (μ.sum fun _ e => e) ≤ axiomsMaxDeg axioms :=
          le_trans (Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ e => e) hμ_supp) hf_deg
        have hsub_sum : ((μ - Finsupp.single v 1).sum fun _ e => e) + 1 = μ.sum fun _ e => e := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
          have h1 : (∑ u : Fin n, (μ - Finsupp.single v 1 : Fin n →₀ Nat) u) +
              (∑ u : Fin n, Finsupp.single v 1 u) = ∑ u : Fin n, μ u := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u _ => ?_
            simp only [Finsupp.tsub_apply, Finsupp.single_apply]
            by_cases huv : v = u
            · subst huv; simp only [↓reduceIte]; omega
            · simp [huv]
          have h2 : ∑ u : Fin n, Finsupp.single v 1 u = 1 := by simp [Finsupp.single_apply]
          omega
        apply derivableInDeg_smul
        refine derivableInDeg_mul_poly (derivableInDeg_bool axioms hD2 v) ?_
        have h1 : polyDeg (-MvPolynomial.monomial (μ - Finsupp.single v 1) (1 : R)) ≤
            (μ - Finsupp.single v 1).sum fun _ e => e := by
          have hsupp : (-MvPolynomial.monomial (μ - Finsupp.single v 1) (1 : R)).support =
              (MvPolynomial.monomial (μ - Finsupp.single v 1) (1 : R)).support := by
            ext m; simp [MvPolynomial.mem_support_iff]
          dsimp only [polyDeg, MvPolynomial.totalDegree]
          rw [hsupp]
          exact MvPolynomial.totalDegree_monomial_le _ (1 : R)
        have h2 : polyDeg (MvPolynomial.X v ^ 2 - MvPolynomial.X v : MvPolynomial (Fin n) R) ≤ 2 := by
          dsimp only [polyDeg]
          rw [sub_eq_add_neg]
          have ha := MvPolynomial.totalDegree_add
            (MvPolynomial.X v ^ 2 : MvPolynomial (Fin n) R) (-MvPolynomial.X v)
          have hp := MvPolynomial.totalDegree_pow (MvPolynomial.X v : MvPolynomial (Fin n) R) 2
          have hx := polyDeg_X_le (R := R) v
          dsimp only [polyDeg] at hx
          have hn : (-MvPolynomial.X v : MvPolynomial (Fin n) R).totalDegree ≤ 1 := by
            have hsupp : (-MvPolynomial.X v : MvPolynomial (Fin n) R).support =
                (MvPolynomial.X v : MvPolynomial (Fin n) R).support := by
              ext m; simp [MvPolynomial.mem_support_iff]
            dsimp only [MvPolynomial.totalDegree] at hx ⊢
            rw [hsupp]; exact hx
          omega
        dsimp only [D]
        omega
      have heq : oneSub * restrictVarHom R v false f =
          oneSub * f - (oneSub * f - oneSub * restrictVarHom R v false f) := by ring
      change DerivableInDeg axioms D (oneSub * restrictVarHom R v false f)
      rw [heq]
      exact derivableInDeg_sub hder_mul hder_diff
    have hinv0 : ∀ (steps : List (PCStep R n)) (acc : List (MvPolynomial (Fin n) R)),
        (∀ p ∈ acc, DerivableInDeg axioms D (oneSub * p)) →
        (∀ p ∈ pcLinesAux (axioms.map (restrictVarHom R v false)) acc steps,
          polyDeg p ≤ π₀.deg) →
        ∀ p ∈ pcLinesAux (axioms.map (restrictVarHom R v false)) acc steps,
          DerivableInDeg axioms D (oneSub * p) := by
      intro steps
      induction steps with
      | nil => intro acc hacc _ p hp; exact hacc p hp
      | cons s ss ih =>
          intro acc hacc hdeg p hp
          let p_new := pcEvalStep (axioms.map (restrictVarHom R v false)) acc s
          have hp_mem : p_new ∈ pcLinesAux (axioms.map (restrictVarHom R v false)) acc (s :: ss) :=
            pcLinesAux_prefix_mem _ (acc ++ [p_new]) ss p_new (by simp)
          have hp_deg : polyDeg p_new ≤ π₀.deg := hdeg p_new hp_mem
          have hp_der : DerivableInDeg axioms D (oneSub * p_new) := by
            cases s with
            | axiomStep j =>
                dsimp only [p_new, pcEvalStep]
                by_cases hj : j < axioms.length
                · have hj' : j < (axioms.map (restrictVarHom R v false)).length := by simpa using hj
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some,
                    List.getElem_map]
                  exact hlift0_ax j hj
                · have hj' : (axioms.map (restrictVarHom R v false)).length ≤ j := by simp; omega
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hj', Option.getD_none,
                    mul_zero]
                  exact derivableInDeg_zero axioms D
            | boolStep i =>
                dsimp only [p_new, pcEvalStep] at hp_deg ⊢
                have h2_le : 2 ≤ π₀.deg := by
                  have hdeg2 : (MvPolynomial.X i ^ 2 - MvPolynomial.X i :
                      MvPolynomial (Fin n) R).totalDegree = 2 := by
                    have hle2 : (MvPolynomial.X i ^ 2 - MvPolynomial.X i :
                        MvPolynomial (Fin n) R).totalDegree ≤ 2 := by
                      rw [sub_eq_add_neg]
                      have ha := MvPolynomial.totalDegree_add
                        (MvPolynomial.X i ^ 2 : MvPolynomial (Fin n) R) (-MvPolynomial.X i)
                      have hp := MvPolynomial.totalDegree_pow
                        (MvPolynomial.X i : MvPolynomial (Fin n) R) 2
                      have hx := polyDeg_X_le (R := R) i
                      dsimp only [polyDeg] at hx
                      have hn : (-MvPolynomial.X i : MvPolynomial (Fin n) R).totalDegree ≤ 1 := by
                        have hsupp : (-MvPolynomial.X i : MvPolynomial (Fin n) R).support =
                            (MvPolynomial.X i : MvPolynomial (Fin n) R).support := by
                          ext m; simp [MvPolynomial.mem_support_iff]
                        dsimp only [MvPolynomial.totalDegree] at hx ⊢
                        rw [hsupp]; exact hx
                      omega
                    apply le_antisymm hle2
                    have hcoeff : (MvPolynomial.X i ^ 2 - MvPolynomial.X i :
                        MvPolynomial (Fin n) R).coeff (Finsupp.single i 2) = 1 := by
                      rw [MvPolynomial.coeff_sub, MvPolynomial.X_pow_eq_monomial,
                        MvPolynomial.coeff_monomial,
                        ← pow_one (MvPolynomial.X i), MvPolynomial.X_pow_eq_monomial,
                        MvPolynomial.coeff_monomial]
                      have hne : Finsupp.single i 1 ≠ Finsupp.single i 2 := by
                        intro h
                        have := congrFun (congrArg DFunLike.coe h) i
                        simp at this
                      simp [hne]
                    have hmem : Finsupp.single i 2 ∈ (MvPolynomial.X i ^ 2 - MvPolynomial.X i :
                        MvPolynomial (Fin n) R).support := by
                      rw [MvPolynomial.mem_support_iff, hcoeff]
                      exact one_ne_zero
                    have hsup := Finset.le_sup
                      (f := fun s : Fin n →₀ Nat => s.sum fun _ e => e) hmem
                    have hsum : (Finsupp.single i 2).sum (fun _ e => e) = 2 := by simp
                    dsimp only [MvPolynomial.totalDegree]
                    omega
                  dsimp only [polyDeg] at hp_deg
                  omega
                refine derivableInDeg_mul_poly (derivableInDeg_bool axioms hD2 i) ?_
                have hbi : polyDeg (MvPolynomial.X i ^ 2 - MvPolynomial.X i :
                    MvPolynomial (Fin n) R) ≤ 2 := by
                  dsimp only [polyDeg]
                  rw [sub_eq_add_neg]
                  have ha := MvPolynomial.totalDegree_add
                    (MvPolynomial.X i ^ 2 : MvPolynomial (Fin n) R) (-MvPolynomial.X i)
                  have hp := MvPolynomial.totalDegree_pow
                    (MvPolynomial.X i : MvPolynomial (Fin n) R) 2
                  have hx := polyDeg_X_le (R := R) i
                  dsimp only [polyDeg] at hx
                  have hn : (-MvPolynomial.X i : MvPolynomial (Fin n) R).totalDegree ≤ 1 := by
                    have hsupp : (-MvPolynomial.X i : MvPolynomial (Fin n) R).support =
                        (MvPolynomial.X i : MvPolynomial (Fin n) R).support := by
                      ext m; simp [MvPolynomial.mem_support_iff]
                    dsimp only [MvPolynomial.totalDegree] at hx ⊢
                    rw [hsupp]; exact hx
                  omega
                dsimp only [D]
                omega
            | lincomb a idx₁ b idx₂ =>
                dsimp only [p_new, pcEvalStep]
                have hget : ∀ idx, DerivableInDeg axioms D (oneSub * acc.getD idx 0) := by
                  intro idx
                  by_cases hi : idx < acc.length
                  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
                    exact hacc _ (List.getElem_mem hi)
                  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
                      Option.getD_none, mul_zero]
                    exact derivableInDeg_zero axioms D
                rw [mul_add, mul_smul_comm, mul_smul_comm]
                exact derivableInDeg_lincomb a b (hget idx₁) (hget idx₂)
            | mulVar idx u =>
                dsimp only [p_new, pcEvalStep] at hp_deg ⊢
                by_cases hi : idx < acc.length
                · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hp_deg ⊢
                  have hq := hacc _ (List.getElem_mem hi)
                  have hcomm : oneSub * (MvPolynomial.X u * acc[idx]) =
                      MvPolynomial.X u * (oneSub * acc[idx]) := by ring
                  rw [hcomm]
                  refine derivableInDeg_mul_X u hq ?_
                  rw [← hcomm]
                  have hm := MvPolynomial.totalDegree_mul oneSub (MvPolynomial.X u * acc[idx])
                  dsimp only [polyDeg, D] at honeSub_deg hp_deg ⊢
                  omega
                · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
                    Option.getD_none, mul_zero, mul_zero]
                  exact derivableInDeg_zero axioms D
          apply ih (acc ++ [p_new]) _ hdeg p hp
          intro q hq
          rcases List.mem_append.mp hq with hq0 | hq1
          · exact hacc q hq0
          · rw [List.mem_singleton.mp hq1]; exact hp_der
    have hder_oneSub : DerivableInDeg axioms D oneSub := by
      have h1 := hinv0 π₀.steps [] (fun _ h => by cases h)
        (fun p hp => totalDegree_le_pcProof_deg π₀ hp) 1 (List.mem_of_getLast? π₀.last_one)
      simpa using h1
    have hder_XvSub1 : DerivableInDeg axioms D (MvPolynomial.X v - 1) := by
      have hsc := derivableInDeg_smul (-1 : R) hder_oneSub
      have heq : (-1 : R) • oneSub = MvPolynomial.X v - 1 := by
        dsimp only [oneSub]
        rw [neg_smul, one_smul]
        ring
      rwa [heq] at hsc
    -- Half 2: Replay `pf1` using `X v - 1` to derive every restricted axiom `restrictVarHom R v true f`.
    have hlift1_ax : ∀ (j : Nat) (hj : j < axioms.length),
        DerivableInDeg axioms D (restrictVarHom R v true axioms[j]) := by
      intro j hj
      let f := axioms[j]
      have hf_deg : polyDeg f ≤ axiomsMaxDeg axioms := polyDeg_le_axiomsMaxDeg (List.getElem_mem hj)
      have hder_f : DerivableInDeg axioms D f :=
        derivableInDeg_axiom hj (le_trans hf_deg (by dsimp only [D]; omega))
      have hmono_diff : ∀ (μ : Fin n →₀ Nat), (μ.sum fun _ e => e) ≤ axiomsMaxDeg axioms →
          DerivableInDeg axioms D
            (MvPolynomial.monomial μ (1 : R) -
              MvPolynomial.monomial (μ.filter fun u => (singleRestrict v true u).isNone) 1) := by
        intro μ hμ_le
        let μ' := μ.filter fun u => (singleRestrict v true u).isNone
        have hμ'_eq : μ' + Finsupp.single v (μ v) = μ := by
          ext u
          simp only [Finsupp.add_apply, μ', Finsupp.filter_apply, singleRestrict,
            Finsupp.single_apply]
          by_cases huv : u = v
          · subst huv; simp
          · have hvu : v ≠ u := Ne.symm huv
            simp [huv, hvu]
        have hsum_μ' : (μ'.sum fun _ e => e) + μ v = μ.sum fun _ e => e := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
          have h1 : (∑ u : Fin n, μ' u) + (∑ u : Fin n, Finsupp.single v (μ v) u) =
              ∑ u : Fin n, μ u := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u _ => ?_
            have := congrFun (congrArg DFunLike.coe hμ'_eq) u
            simpa [Finsupp.add_apply] using this
          have h2 : ∑ u : Fin n, Finsupp.single v (μ v) u = μ v := by
            simp [Finsupp.single_apply]
          omega
        have hfac : MvPolynomial.monomial μ (1 : R) - MvPolynomial.monomial μ' 1 =
            (∑ t ∈ Finset.range (μ v),
              MvPolynomial.monomial μ' (1 : R) * MvPolynomial.X v ^ t) * (MvPolynomial.X v - 1) := by
          rw [← Finset.mul_sum]
          have hgeom : (∑ t ∈ Finset.range (μ v), (MvPolynomial.X v : MvPolynomial (Fin n) R) ^ t) *
              (MvPolynomial.X v - 1) = MvPolynomial.X v ^ (μ v) - 1 := by
            rw [mul_comm]
            exact mul_geom_sum (MvPolynomial.X v : MvPolynomial (Fin n) R) (μ v)
          rw [mul_assoc, hgeom, mul_sub, mul_one, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.monomial_mul_monomial, mul_one, hμ'_eq]
        change DerivableInDeg axioms D (MvPolynomial.monomial μ (1 : R) - MvPolynomial.monomial μ' 1)
        rw [hfac, Finset.sum_mul]
        apply derivableInDeg_finset_sum
        intro t ht
        have ht_lt : t < μ v := Finset.mem_range.mp ht
        refine derivableInDeg_mul_poly hder_XvSub1 ?_
        have h1 : polyDeg (MvPolynomial.monomial μ' (1 : R) * MvPolynomial.X v ^ t) ≤
            (μ'.sum fun _ e => e) + t := by
          have hm := MvPolynomial.totalDegree_mul (MvPolynomial.monomial μ' (1 : R))
            (MvPolynomial.X v ^ t)
          have hμ'd : (MvPolynomial.monomial μ' (1 : R)).totalDegree ≤ μ'.sum fun _ e => e :=
            MvPolynomial.totalDegree_monomial_le μ' (1 : R)
          have hpow := MvPolynomial.totalDegree_pow (MvPolynomial.X v : MvPolynomial (Fin n) R) t
          have hx := polyDeg_X_le (R := R) v
          dsimp only [polyDeg] at hx ⊢
          have hpt : (MvPolynomial.X v ^ t : MvPolynomial (Fin n) R).totalDegree ≤ t :=
            le_trans hpow (Nat.le_trans (Nat.mul_le_mul_left t hx) (by simp))
          omega
        have h2 : polyDeg (MvPolynomial.X v - 1 : MvPolynomial (Fin n) R) ≤ 1 := by
          have hneg : (-oneSub : MvPolynomial (Fin n) R) = MvPolynomial.X v - 1 := by
            dsimp only [oneSub]; ring
          rw [← hneg]
          have hsupp : (-oneSub).support = oneSub.support := by
            ext m; simp [MvPolynomial.mem_support_iff]
          dsimp only [polyDeg, MvPolynomial.totalDegree] at honeSub_deg ⊢
          rw [hsupp]; exact honeSub_deg
        dsimp only [D]
        omega
      have hdiff_eq : f - restrictVarHom R v true f =
          ∑ μ ∈ f.support,
            f.coeff μ • (MvPolynomial.monomial μ (1 : R) -
              MvPolynomial.monomial (μ.filter fun u => (singleRestrict v true u).isNone) 1) := by
        have hres : restrictVarHom R v true f =
            ∑ μ ∈ f.support, restrictVarHom R v true (MvPolynomial.monomial μ (f.coeff μ)) := by
          nth_rw 1 [MvPolynomial.as_sum f]
          rw [map_sum]
        rw [hres]
        nth_rw 1 [MvPolynomial.as_sum f]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [restrictPolyHom_monomial]
        have hnk : ¬ ∃ u ∈ μ.support, singleRestrict v true u = some false := by
          rintro ⟨u, _, hsu⟩
          dsimp only [singleRestrict] at hsu
          by_cases huv : u = v
          · simp [huv] at hsu
          · simp [huv] at hsu
        simp only [hnk, ↓reduceIte, smul_sub, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      have hder_diff : DerivableInDeg axioms D (f - restrictVarHom R v true f) := by
        rw [hdiff_eq]
        apply derivableInDeg_finset_sum
        intro μ hμ
        have hμ_le : (μ.sum fun _ e => e) ≤ axiomsMaxDeg axioms :=
          le_trans (Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ e => e) hμ) hf_deg
        exact derivableInDeg_smul (f.coeff μ) (hmono_diff μ hμ_le)
      have heq : restrictVarHom R v true f = f - (f - restrictVarHom R v true f) := by ring
      change DerivableInDeg axioms D (restrictVarHom R v true f)
      rw [heq]
      exact derivableInDeg_sub hder_f hder_diff
    have hinv1 : ∀ (steps : List (PCStep R n)) (acc : List (MvPolynomial (Fin n) R)),
        (∀ p ∈ acc, DerivableInDeg axioms D p) →
        (∀ p ∈ pcLinesAux (axioms.map (restrictVarHom R v true)) acc steps, polyDeg p ≤ pf1.deg) →
        ∀ p ∈ pcLinesAux (axioms.map (restrictVarHom R v true)) acc steps,
          DerivableInDeg axioms D p := by
      intro steps
      induction steps with
      | nil => intro acc hacc _ p hp; exact hacc p hp
      | cons s ss ih =>
          intro acc hacc hdeg p hp
          let p_new := pcEvalStep (axioms.map (restrictVarHom R v true)) acc s
          have hp_mem : p_new ∈ pcLinesAux (axioms.map (restrictVarHom R v true)) acc (s :: ss) :=
            pcLinesAux_prefix_mem _ (acc ++ [p_new]) ss p_new (by simp)
          have hp_deg : polyDeg p_new ≤ pf1.deg := hdeg p_new hp_mem
          have hp_der : DerivableInDeg axioms D p_new := by
            cases s with
            | axiomStep j =>
                dsimp only [p_new, pcEvalStep]
                by_cases hj : j < axioms.length
                · have hj' : j < (axioms.map (restrictVarHom R v true)).length := by simpa using hj
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some,
                    List.getElem_map]
                  exact hlift1_ax j hj
                · have hj' : (axioms.map (restrictVarHom R v true)).length ≤ j := by simp; omega
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hj', Option.getD_none]
                  exact derivableInDeg_zero axioms D
            | boolStep i =>
                exact derivableInDeg_bool axioms hD2 i
            | lincomb a idx₁ b idx₂ =>
                dsimp only [p_new, pcEvalStep]
                have hget : ∀ idx, DerivableInDeg axioms D (acc.getD idx 0) := by
                  intro idx
                  by_cases hi : idx < acc.length
                  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
                    exact hacc _ (List.getElem_mem hi)
                  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
                      Option.getD_none]
                    exact derivableInDeg_zero axioms D
                exact derivableInDeg_lincomb a b (hget idx₁) (hget idx₂)
            | mulVar idx u =>
                dsimp only [p_new, pcEvalStep] at hp_deg ⊢
                by_cases hi : idx < acc.length
                · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hp_deg ⊢
                  exact derivableInDeg_mul_X u (hacc _ (List.getElem_mem hi))
                    (le_trans hp_deg (by dsimp only [D]; omega))
                · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
                    Option.getD_none, mul_zero]
                  exact derivableInDeg_zero axioms D
          apply ih (acc ++ [p_new]) _ hdeg p hp
          intro q hq
          rcases List.mem_append.mp hq with hq0 | hq1
          · exact hacc q hq0
          · rw [List.mem_singleton.mp hq1]; exact hp_der
    have hder1 := hinv1 pf1.steps [] (fun _ h => by cases h)
      (fun p hp => totalDegree_le_pcProof_deg pf1 hp) 1 (List.mem_of_getLast? pf1.last_one)
    exact pcProof_of_derivableInDeg_one hder1

/-! ## Section 4: Impagliazzo–Pudlák–Sgall (1999) Size–Degree Trade-Off Theorems -/

/-- Bernoulli lower bound `(x + c) ^ t ≥ x ^ t + t * c * x ^ (t - 1)` for `1 ≤ t`. -/
private theorem pow_add_ge_bernoulli_pc (x c : Nat) :
    ∀ t : Nat, 1 ≤ t → x ^ t + t * c * x ^ (t - 1) ≤ (x + c) ^ t
  | 0, ht => by omega
  | 1, _ => by simp
  | t + 2, _ => by
      have ih := pow_add_ge_bernoulli_pc x c (t + 1) (by omega)
      have hstep : (x + c) ^ (t + 2) = (x + c) ^ (t + 1) * (x + c) := Nat.pow_succ (x + c) (t + 1)
      rw [hstep]
      have h1 : (x ^ (t + 1) + (t + 1) * c * x ^ t) * (x + c) ≤ (x + c) ^ (t + 1) * (x + c) :=
        Nat.mul_le_mul_right (x + c) (by simpa using ih)
      have h2 : x ^ (t + 2) + (t + 2) * c * x ^ (t + 1) ≤
          (x ^ (t + 1) + (t + 1) * c * x ^ t) * (x + c) := by
        have hpow1 : x ^ (t + 2) = x ^ (t + 1) * x := Nat.pow_succ x (t + 1)
        have hpow2 : x ^ (t + 1) = x ^ t * x := Nat.pow_succ x t
        have hexp : (x ^ (t + 1) + (t + 1) * c * x ^ t) * (x + c) =
            x ^ (t + 1) * x + (t + 2) * c * (x ^ t * x) + (t + 1) * c * c * x ^ t := by ring
        rw [hexp, hpow1, hpow2]
        omega
      exact le_trans h2 h1

/-- If `c ≤ m`, `1 ≤ t`, and `m ≤ (t + 1) * c`, then `2 * (m - c) ^ t ≤ m ^ t`. -/
private theorem two_mul_pow_le_of_mul_ge_pc {m c t : Nat}
    (hcm : c ≤ m) (ht : 1 ≤ t) (htc : m ≤ (t + 1) * c) :
    2 * (m - c) ^ t ≤ m ^ t := by
  let x := m - c
  have hxc : x + c = m := Nat.sub_add_cancel hcm
  have hle : x ≤ t * c := by
    have : t * c + c = (t + 1) * c := by ring
    omega
  have h1 : x ^ t = x * x ^ (t - 1) := by
    conv_lhs => rw [show t = (t - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have h2 : x * x ^ (t - 1) ≤ t * c * x ^ (t - 1) := Nat.mul_le_mul_right _ hle
  have h3 := pow_add_ge_bernoulli_pc x c t ht
  rw [hxc] at h3
  change 2 * x ^ t ≤ m ^ t
  omega

/-- Inductive IPS narrowing engine for arbitrary `PCProof R axioms` over `m` active variables
(`m ≤ n`), tracking fat-monomial budget `b` with asymmetric stitching (`+1` on `false`, `+0` on
`true`). -/
private theorem pc_narrow_aux {R : Type} [CommRing R] [Nontrivial R] {n : Nat}
    (d₀ d N : Nat) :
    ∀ (k : Nat) (b : Nat) (S : Finset (Fin n)) (axioms : List (MvPolynomial (Fin n) R))
      (π : PCProof R axioms),
      S.card + b ≤ k →
      S.card ≤ N →
      axiomsMaxDeg axioms ≤ d₀ →
      PCLinesVarsIn S (pcLines axioms π.steps) →
      (0 < N → pcFatMonoSum (pcLines axioms π.steps) d * (N - (d + 1)) ^ b < N ^ b) →
      ∃ π' : PCProof R axioms, π'.deg ≤ max (d₀ + 1) (d + 1) + b := by
  intro k
  induction k with
  | zero =>
      intro b S axioms π hk _ hax hvars _
      have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hS0
      have hfz : ∀ p ∈ pcLines axioms π.steps, pcFatLineCount p d = 0 := by
        intro p hp
        dsimp only [pcFatLineCount, pcFatMonos]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro μ hμ hgt
        rcases Finset.card_pos.mp (by omega : 0 < μ.support.card) with ⟨v, hv⟩
        exact Finset.notMem_empty v (hvars p hp μ hμ v hv)
      obtain ⟨π', hdeg'⟩ := pc_multilinearize_of_fatZero d π hfz
      exact ⟨π', by omega⟩
  | succ k' ih =>
      intro b S axioms π hk hSN hax hvars hcond
      by_cases hfz : pcFatMonoSum (pcLines axioms π.steps) d = 0
      · obtain ⟨π', hdeg'⟩ := pc_multilinearize_of_fatZero d π
          (pcFatLineCount_eq_zero_of_sum_eq_zero hfz)
        exact ⟨π', by omega⟩
      · have hS_ne : S.Nonempty := by
          by_contra hempty
          have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
          subst hS0
          apply hfz
          refine pcFatMonoSum_eq_zero_of_forall fun p hp => ?_
          dsimp only [pcFatLineCount, pcFatMonos]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro μ hμ hgt
          rcases Finset.card_pos.mp (by omega : 0 < μ.support.card) with ⟨v, hv⟩
          exact Finset.notMem_empty v (hvars p hp μ hμ v hv)
        have hN_pos : 0 < N := lt_of_lt_of_le (Finset.card_pos.mpr hS_ne) hSN
        have hb_pos : 1 ≤ b := by
          by_contra hb0
          have hbz : b = 0 := by omega
          subst hbz
          have hlt := hcond hN_pos
          simp only [Nat.pow_zero, Nat.mul_one] at hlt
          omega
        obtain ⟨v, hvS, hv_heavy⟩ := pc_exists_heavy_var hS_ne hvars d
        have hS_er_card : (S.erase v).card = S.card - 1 := Finset.card_erase_of_mem hvS
        have hS_pos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨v, hvS⟩
        -- Branch 0 (`v := false`): budget drops to `b - 1`.
        let π₀ := restrictPCProof (singleRestrict v false) π
        have hax0 : axiomsMaxDeg (axioms.map (restrictVarHom R v false)) ≤ d₀ :=
          le_trans (axiomsMaxDeg_map_restrictPolyHom_le _ axioms) hax
        have hvars0 : PCLinesVarsIn (S.erase v)
            (pcLines (axioms.map (restrictVarHom R v false)) π₀.steps) := by
          rw [pc_restrict_lines_eq]
          exact pcLinesVarsIn_restrictVar v false hvars
        have hcond0 : 0 < N →
            pcFatMonoSum (pcLines (axioms.map (restrictVarHom R v false)) π₀.steps) d *
              (N - (d + 1)) ^ (b - 1) < N ^ (b - 1) := by
          intro _
          rw [pc_restrict_lines_eq]
          have hkill := pcFatMonoSum_restrictVar_false_le (pcLines axioms π.steps) d v
          have hmh : (d + 1) * pcFatMonoSum (pcLines axioms π.steps) d ≤
              N * pcVarHits (pcLines axioms π.steps) d v :=
            le_trans hv_heavy (Nat.mul_le_mul_right _ hSN)
          have hd_le_N : d + 1 ≤ N := by
            by_contra hgt
            rcases exists_pos_pcFatLineCount hfz with ⟨p, hp, hpc⟩
            rcases Finset.card_pos.mp hpc with ⟨μ, hμ⟩
            obtain ⟨hμ_supp, hμ_fat⟩ := Finset.mem_filter.mp hμ
            have hsub : μ.support ⊆ S := fun u hu => hvars p hp μ hμ_supp u hu
            have hcard : μ.support.card ≤ N := le_trans (Finset.card_le_card hsub) hSN
            omega
          have hstep : pcFatMonoSum ((pcLines axioms π.steps).map (restrictVarHom R v false)) d * N ≤
              pcFatMonoSum (pcLines axioms π.steps) d * (N - (d + 1)) := by
            have h1 : pcFatMonoSum ((pcLines axioms π.steps).map (restrictVarHom R v false)) d * N +
                pcVarHits (pcLines axioms π.steps) d v * N ≤
                pcFatMonoSum (pcLines axioms π.steps) d * N := by
              rw [← Nat.add_mul]
              exact Nat.mul_le_mul_right N hkill
            have h2 : pcFatMonoSum (pcLines axioms π.steps) d * (d + 1) ≤
                pcVarHits (pcLines axioms π.steps) d v * N := by
              rw [Nat.mul_comm _ (d + 1), Nat.mul_comm _ N]
              exact hmh
            have h3 : pcFatMonoSum (pcLines axioms π.steps) d * (N - (d + 1)) +
                pcFatMonoSum (pcLines axioms π.steps) d * (d + 1) =
                pcFatMonoSum (pcLines axioms π.steps) d * N := by
              rw [← Nat.mul_add, Nat.sub_add_cancel hd_le_N]
            omega
          have hmul_lt : pcFatMonoSum ((pcLines axioms π.steps).map (restrictVarHom R v false)) d *
              (N - (d + 1)) ^ (b - 1) * N < N ^ (b - 1) * N := by
            calc
              pcFatMonoSum ((pcLines axioms π.steps).map (restrictVarHom R v false)) d *
                  (N - (d + 1)) ^ (b - 1) * N
                  = (pcFatMonoSum ((pcLines axioms π.steps).map (restrictVarHom R v false)) d * N) *
                      (N - (d + 1)) ^ (b - 1) := by ring
              _ ≤ (pcFatMonoSum (pcLines axioms π.steps) d * (N - (d + 1))) *
                    (N - (d + 1)) ^ (b - 1) := Nat.mul_le_mul_right _ hstep
              _ = pcFatMonoSum (pcLines axioms π.steps) d * (N - (d + 1)) ^ b := by
                    conv_rhs => rw [show b = (b - 1) + 1 by omega, Nat.pow_succ]
                    ring
              _ < N ^ b := hcond hN_pos
              _ = N ^ (b - 1) * N := by
                    conv_lhs => rw [show b = (b - 1) + 1 by omega, Nat.pow_succ]
          exact Nat.lt_of_mul_lt_mul_right hmul_lt
        obtain ⟨π₀', hdeg₀'⟩ := ih (b - 1) (S.erase v)
          (axioms.map (restrictVarHom R v false)) π₀ (by omega) (by omega) hax0 hvars0 hcond0
        -- Branch 1 (`v := true`): variable count drops by `1`, budget stays `b`.
        let pf1 := restrictPCProof (singleRestrict v true) π
        have hax1 : axiomsMaxDeg (axioms.map (restrictVarHom R v true)) ≤ d₀ :=
          le_trans (axiomsMaxDeg_map_restrictPolyHom_le _ axioms) hax
        have hvars1 : PCLinesVarsIn (S.erase v)
            (pcLines (axioms.map (restrictVarHom R v true)) pf1.steps) := by
          rw [pc_restrict_lines_eq]
          exact pcLinesVarsIn_restrictVar v true hvars
        have hcond1 : 0 < N →
            pcFatMonoSum (pcLines (axioms.map (restrictVarHom R v true)) pf1.steps) d *
              (N - (d + 1)) ^ b < N ^ b := by
          intro hpos
          rw [pc_restrict_lines_eq]
          exact lt_of_le_of_lt
            (Nat.mul_le_mul_right _ (pcFatMonoSum_restrictVar_true_le (pcLines axioms π.steps) d v))
            (hcond hpos)
        obtain ⟨pf1', hdeg₁'⟩ := ih b (S.erase v)
          (axioms.map (restrictVarHom R v true)) pf1 (by omega) (by omega) hax1 hvars1 hcond1
        -- Asymmetric stitch: `max (d₀ + 1) (max (π₀'.deg + 1) pf1'.deg) ≤ max (d₀ + 1) (d + 1) + b`.
        obtain ⟨π_st, hdeg_st⟩ := stitch_restricted_pc_proofs v π₀' pf1'
        exact ⟨π_st, by omega⟩

/-- **Impagliazzo–Pudlák–Sgall (1999) Size–Degree Trade-Off Theorem for Polynomial Calculus
(`ips_pc_size_degree_tradeoff`):**
over ANY nontrivial commutative ring `R` (and in particular every `[Field F]`), for ANY polynomial
system `axioms : List (MvPolynomial (Fin n) R)`, if every `PCProof R axioms` has degree at least
`w`, then every `π : PCProof R axioms` has monomial size
`2 ^ ((w - (axiomsMaxDeg axioms + 1)) ^ 2 / (4 * n)) ≤ π.size`. -/
theorem ips_pc_size_degree_tradeoff {R : Type} [CommRing R] [Nontrivial R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {w : Nat}
    (hmin : ∀ π' : PCProof R axioms, w ≤ π'.deg) (π : PCProof R axioms) :
    2 ^ ((w - (axiomsMaxDeg axioms + 1)) ^ 2 / (4 * n)) ≤ π.size := by
  by_cases hn : n = 0
  · subst hn
    have hz : (w - (axiomsMaxDeg axioms + 1)) ^ 2 / (4 * 0) = 0 := by rw [Nat.mul_zero, Nat.div_zero]
    rw [hz, Nat.pow_zero]
    exact π.one_le_size
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    let d₀ := axiomsMaxDeg axioms
    let Δ := w - (d₀ + 1)
    let K := Δ ^ 2 / (4 * n)
    change 2 ^ K ≤ π.size
    by_cases hK0 : K = 0
    · rw [hK0, Nat.pow_zero]; exact π.one_le_size
    · have hK_pos : 0 < K := Nat.pos_of_ne_zero hK0
      have h4n_le : 4 * n ≤ Δ ^ 2 := by
        have h1 : 4 * n ≤ K * (4 * n) := Nat.le_mul_of_pos_left (4 * n) hK_pos
        exact le_trans h1 (Nat.div_mul_le_self (Δ ^ 2) (4 * n))
      have hΔ_ge2 : 2 ≤ Δ := by
        by_contra hlt2
        have hle1 : Δ ≤ 1 := by omega
        have hsq1 : Δ ^ 2 ≤ 1 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hle1 hle1
        omega
      have hw_gt : d₀ + 1 < w := by dsimp only [Δ] at hΔ_ge2; omega
      obtain ⟨π_ml, hml_deg⟩ := pc_multilinearize_of_fatZero n π
        (pcFatLineCount_eq_zero_of_sum_eq_zero (pcFatMonoSum_n_eq_zero _))
      have hw_ub : w ≤ max d₀ (n + 1) := le_trans (hmin π_ml) hml_deg
      have hw_le_n1 : w ≤ n + 1 := by omega
      let a := (Δ - 1) / 2
      let b := Δ - 1 - a
      let d := d₀ + a
      let c := d + 1
      have ha_b : a + b = Δ - 1 := Nat.add_sub_cancel' (Nat.div_le_self _ 2)
      have hb_pos : 1 ≤ b := by dsimp only [b, a]; omega
      have hc_lt : c < n := by dsimp only [c, d, Δ] at ha_b hw_gt ⊢; omega
      have hcn_le : c ≤ n := Nat.le_of_lt hc_lt
      have hmax_db : max (d₀ + 1) (d + 1) + b = w - 1 := by
        dsimp only [d, Δ] at ha_b hw_gt ⊢; omega
      have h4bc : Δ ^ 2 < 4 * (b + 1) * c := by
        have hc_ge : a + 1 ≤ c := by dsimp only [c, d]; omega
        have h2a_eq : 2 * a + (Δ - 1) % 2 = Δ - 1 := Nat.div_add_mod (Δ - 1) 2
        have h_mod : (Δ - 1) % 2 = 0 ∨ (Δ - 1) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
        have h4sq : 4 * (a + 1) * (a + 1) = (2 * (a + 1)) ^ 2 := by ring
        rcases h_mod with hm0 | hm1
        · have hb_eq : b = a := by omega
          have hΔ_lt : Δ < 2 * (a + 1) := by omega
          have hsq_lt : Δ ^ 2 < 4 * (a + 1) * (a + 1) := by
            rw [h4sq, Nat.pow_two, Nat.pow_two]
            exact lt_of_le_of_lt (Nat.mul_le_mul_left Δ (Nat.le_of_lt hΔ_lt))
              (Nat.mul_lt_mul_of_pos_right hΔ_lt (Nat.succ_pos _))
          have hle : 4 * (a + 1) * (a + 1) ≤ 4 * (b + 1) * c := by
            rw [hb_eq]; exact Nat.mul_le_mul_left _ hc_ge
          exact lt_of_lt_of_le hsq_lt hle
        · have hb_eq : b = a + 1 := by omega
          have hΔ_eq : Δ = 2 * (a + 1) := by omega
          have hsq_eq : Δ ^ 2 = 4 * (a + 1) * (a + 1) := by rw [hΔ_eq, ← h4sq]
          have hlt1 : 4 * (a + 1) * (a + 1) < 4 * (a + 2) * (a + 1) := by
            have h4pos : 0 < 4 * (a + 1) := Nat.mul_pos (by decide) (Nat.succ_pos _)
            have h2 : 4 * (a + 2) * (a + 1) = 4 * (a + 1) * (a + 2) :=
              Nat.mul_right_comm 4 (a + 2) (a + 1)
            rw [h2]; exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) h4pos
          have hle2 : 4 * (a + 2) * (a + 1) ≤ 4 * (b + 1) * c := by
            rw [hb_eq]; exact Nat.mul_le_mul_left _ hc_ge
          exact lt_of_lt_of_le (hsq_eq ▸ hlt1) hle2
      have hnK : n * K < (b + 1) * c := by
        have hdm := Nat.div_mul_le_self (Δ ^ 2) (4 * n)
        have h4 : 4 * (n * K) < 4 * ((b + 1) * c) := by
          have h4nK : 4 * (n * K) = K * (4 * n) := by ring
          rw [h4nK, ← Nat.mul_assoc 4 (b + 1) c]
          exact lt_of_le_of_lt hdm h4bc
        exact Nat.lt_of_mul_lt_mul_left h4
      let t := b / K
      have hbt : b + 1 ≤ K * (t + 1) := by
        have hdm := Nat.div_add_mod b K
        have hmod := Nat.mod_lt b hK_pos
        dsimp only [t]; rw [Nat.mul_add, Nat.mul_one]; omega
      have htc_ge : n ≤ (t + 1) * c := by
        have hmul : n * K < K * (t + 1) * c :=
          lt_of_lt_of_le hnK (Nat.mul_le_mul_right c hbt)
        rw [Nat.mul_comm n K, Nat.mul_assoc] at hmul
        exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left hmul)
      have ht_pos : 1 ≤ t := by
        rcases Nat.lt_or_ge t 1 with hlt | hge
        · exfalso
          have ht0 : t = 0 := Nat.lt_one_iff.mp hlt
          rw [ht0, Nat.zero_add, Nat.one_mul] at htc_ge
          exact Nat.not_lt_of_le htc_ge hc_lt
        · exact hge
      have htwo_t : 2 * (n - c) ^ t ≤ n ^ t := two_mul_pow_le_of_mul_ge_pc hcn_le ht_pos htc_ge
      have hpow_tK : 2 ^ K * (n - c) ^ (t * K) ≤ n ^ (t * K) := by
        have h1 : (2 * (n - c) ^ t) ^ K ≤ (n ^ t) ^ K := Nat.pow_le_pow_left htwo_t K
        rwa [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h1
      have htk_le : t * K ≤ b := Nat.div_mul_le_self b K
      have hpow_b : 2 ^ K * (n - c) ^ b ≤ n ^ b := by
        let r := b - t * K
        have hbr : t * K + r = b := Nat.add_sub_cancel' htk_le
        have hr_le : (n - c) ^ r ≤ n ^ r := Nat.pow_le_pow_left (Nat.sub_le n c) r
        calc
          2 ^ K * (n - c) ^ b = 2 ^ K * ((n - c) ^ (t * K) * (n - c) ^ r) := by
            rw [← hbr, Nat.pow_add]
          _ = (2 ^ K * (n - c) ^ (t * K)) * (n - c) ^ r := (Nat.mul_assoc _ _ _).symm
          _ ≤ n ^ (t * K) * n ^ r := Nat.mul_le_mul hpow_tK hr_le
          _ = n ^ b := by rw [← Nat.pow_add, hbr]
      rcases Nat.lt_or_ge π.size (2 ^ K) with hS_lt | hge
      · exfalso
        have hfat_cond : 0 < n →
            pcFatMonoSum (pcLines axioms π.steps) d * (n - (d + 1)) ^ b < n ^ b := by
          intro _
          have hf_lt : pcFatMonoSum (pcLines axioms π.steps) d < 2 ^ K :=
            lt_trans (pcFatMonoSum_lt_size π d) hS_lt
          have hpos_base : 0 < (n - (d + 1)) ^ b := by
            dsimp only [c] at hc_lt
            exact Nat.pow_pos (by omega)
          exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hf_lt hpos_base) hpow_b
        obtain ⟨π', hdeg'⟩ := pc_narrow_aux d₀ d n (n + b) b Finset.univ axioms π
          (by simp) (by simp) le_rfl (fun _ _ _ _ v _ => Finset.mem_univ v) hfat_cond
        have hw_le := hmin π'
        rw [hmax_db] at hdeg'
        omega
      · exact hge

/-- **Impagliazzo–Pudlák–Sgall Size–Degree Trade-Off for Twin-Variable `PCR` Polynomial Systems
(`ips_pcr_poly_size_degree_tradeoff`):**
for any polynomial system `axioms` over `Fin (2 * n)` (e.g., `knapsackPCRPolySys F n k`),
`2 ^ ((w - (axiomsMaxDeg axioms + 1)) ^ 2 / (8 * n)) ≤ π.size`. -/
theorem ips_pcr_poly_size_degree_tradeoff {R : Type} [CommRing R] [Nontrivial R] {n : Nat}
    {axioms : List (MvPolynomial (Fin (2 * n)) R)} {w : Nat}
    (hmin : ∀ π' : PCProof R axioms, w ≤ π'.deg) (π : PCProof R axioms) :
    2 ^ ((w - (axiomsMaxDeg axioms + 1)) ^ 2 / (8 * n)) ≤ π.size := by
  have h := ips_pc_size_degree_tradeoff hmin π
  have h42 : 4 * (2 * n) = 8 * n := by ring
  rwa [h42] at h

/-- **IPS / CEI Size–Degree Trade-Off for `PCRProof R cnf` (`ips_pcr_cnf_size_degree_tradeoff`):**
direct bridge to `PNP.PCRSizeDegreeTradeoff.pcr_degree_to_monomial_size_lb`. -/
theorem ips_pcr_cnf_size_degree_tradeoff {R : Type} [CommRing R] [Nontrivial R] {n : Nat}
    {cnf : CNF n} {w : Nat}
    (hmin : ∀ π' : PCRProof R cnf, w ≤ π'.deg) (π : PCRProof R cnf) :
    2 ^ ((w - (cnfMaxLen cnf + 1)) ^ 2 / (8 * n)) ≤ π.size :=
  pcr_degree_to_monomial_size_lb hmin π

/-! ## Section 5: Unconditional `2 ^ Ω(n)` Lower Bounds on Knapsack & Published Expanders -/

/-- `axiomsMaxDeg (knapsackLinSys F n k) ≤ 1`. -/
theorem axiomsMaxDeg_knapsackLinSys_le (F : Type) [CommRing F] (n : Nat) (k : F) :
    axiomsMaxDeg (knapsackLinSys F n k) ≤ 1 := by
  apply axiomsMaxDeg_le_of_all
  intro f hf
  rw [knapsackLinSys, List.mem_singleton] at hf
  subst hf
  exact polyDeg_knapsackLinPoly_le F n k

/-- `axiomsMaxDeg (knapsackPolySys F n k) ≤ 2`. -/
theorem axiomsMaxDeg_knapsackPolySys_le (F : Type) [CommRing F] (n : Nat) (k : F) :
    axiomsMaxDeg (knapsackPolySys F n k) ≤ 2 := by
  apply axiomsMaxDeg_le_of_all
  intro f hf
  exact polyDeg_mem_knapsackPolySys_le F n k hf

/-- `axiomsMaxDeg (knapsackPCRPolySys F n k) ≤ 2`. -/
theorem axiomsMaxDeg_knapsackPCRPolySys_le (F : Type) [CommRing F] (n : Nat) (k : F) :
    axiomsMaxDeg (knapsackPCRPolySys F n k) ≤ 2 := by
  apply axiomsMaxDeg_le_of_all
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hrest
  · dsimp only [knapsackPCRLinPoly, polyDeg]
    rw [sub_eq_add_neg]
    have ha := MvPolynomial.totalDegree_add
      (∑ i : Fin n, (MvPolynomial.X (pcrVar i true) : MvPolynomial (Fin (2 * n)) F))
      (-MvPolynomial.C k)
    have hneg : (-MvPolynomial.C k : MvPolynomial (Fin (2 * n)) F).totalDegree = 0 := by
      rw [← map_neg, MvPolynomial.totalDegree_C]
    have hsum : (∑ i : Fin n, (MvPolynomial.X (pcrVar i true) : MvPolynomial (Fin (2 * n)) F)).totalDegree ≤ 1 := by
      refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
      apply Finset.sup_le
      intro i _
      exact polyDeg_X_le (R := F) (pcrVar i true)
    omega
  · rcases List.mem_append.mp hrest with htwin | hbool
    · rcases List.mem_map.mp htwin with ⟨i, _, rfl⟩
      dsimp only [twinBoolAx, polyDeg]
      rw [sub_eq_add_neg]
      have ha := MvPolynomial.totalDegree_add
        (MvPolynomial.X (pcrVar i true) + MvPolynomial.X (pcrVar i false) :
          MvPolynomial (Fin (2 * n)) F) (-1)
      have hb := MvPolynomial.totalDegree_add
        (MvPolynomial.X (pcrVar i true) : MvPolynomial (Fin (2 * n)) F)
        (MvPolynomial.X (pcrVar i false))
      have hx1 := polyDeg_X_le (R := F) (pcrVar i true)
      have hx2 := polyDeg_X_le (R := F) (pcrVar i false)
      have hneg1 : (-1 : MvPolynomial (Fin (2 * n)) F).totalDegree = 0 := by
        have h1 : (-1 : MvPolynomial (Fin (2 * n)) F) = MvPolynomial.C (-1) := by simp
        rw [h1, MvPolynomial.totalDegree_C]
      dsimp only [polyDeg] at hx1 hx2
      omega
    · rcases List.mem_map.mp hbool with ⟨idx, _, rfl⟩
      exact polyDeg_mem_knapsackPolySys_le F (2 * n) k
        (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨idx, List.mem_finRange idx, rfl⟩))

/-- **Unconditional `2 ^ Ω(n)` `PC_F` Monomial-Size Lower Bound for Knapsack
(`ips_knapsack_pc_exp_size_lb`):**
over any `[Field F]` satisfying `KnapsackCharCondition F n` (`n ≥ 1`), every
`π : PCProof F (knapsackPolySys F n k)` has monomial size
`2 ^ (((n + 1) / 2 - 2) ^ 2 / (4 * n)) ≤ π.size` (and `2 ^ (n / 32) ≤ π.size` for `n ≥ 16`). -/
theorem ips_knapsack_pc_exp_size_lb {F : Type} [Field F] {n : Nat} {k : F}
    (hn : 1 ≤ n) (hchar : KnapsackCharCondition F n)
    (π : PCProof F (knapsackPolySys F n k)) :
    2 ^ (((n + 1) / 2 - 2) ^ 2 / (4 * n)) ≤ π.size ∧
    (16 ≤ n → 2 ^ (n / 32) ≤ π.size) := by
  have hsd := ips_pc_size_degree_tradeoff (fun π' => ips_knapsack_pc_degree_lb hn hchar π') π
  have hax := axiomsMaxDeg_knapsackPolySys_le F n k
  have hsub : (n + 1) / 2 - 2 ≤ ((n + 1) / 2 + 1) - (axiomsMaxDeg (knapsackPolySys F n k) + 1) := by
    omega
  have hexp1 : ((n + 1) / 2 - 2) ^ 2 / (4 * n) ≤
      (((n + 1) / 2 + 1) - (axiomsMaxDeg (knapsackPolySys F n k) + 1)) ^ 2 / (4 * n) :=
    Nat.div_le_div_right (Nat.pow_le_pow_left hsub 2)
  have hmain : 2 ^ (((n + 1) / 2 - 2) ^ 2 / (4 * n)) ≤ π.size :=
    le_trans (Nat.pow_le_pow_right (by decide) hexp1) hsd
  refine ⟨hmain, fun hn16 => ?_⟩
  have hlin : n / 32 ≤ ((n + 1) / 2 - 2) ^ 2 / (4 * n) := by
    by_cases hn64 : n < 64
    · by_cases hn32 : n < 32
      · have h0 : n / 32 = 0 := by omega
        rw [h0]; exact Nat.zero_le _
      · have h1 : n / 32 = 1 := by omega
        rw [h1, Nat.le_div_iff_mul_le (by omega)]
        by_cases hn49 : n ≤ 49
        · have hlb : 14 ≤ (n + 1) / 2 - 2 := by omega
          have hsq : 14 * 14 ≤ ((n + 1) / 2 - 2) ^ 2 := by
            rw [Nat.pow_two]; exact Nat.mul_le_mul hlb hlb
          omega
        · have hlb2 : 23 ≤ (n + 1) / 2 - 2 := by omega
          have hsq2 : 23 * 23 ≤ ((n + 1) / 2 - 2) ^ 2 := by
            rw [Nat.pow_two]; exact Nat.mul_le_mul hlb2 hlb2
          omega
    · rw [Nat.le_div_iff_mul_le (by omega)]
      have hlb : 3 * n / 8 ≤ (n + 1) / 2 - 2 := by omega
      have hmul : (n / 32) * (4 * n) ≤ (3 * n / 8) * (3 * n / 8) := by
        have h1 : 32 * (n / 32) ≤ n := by omega
        have h2 : 8 * (3 * n / 8) + 7 ≥ 3 * n := by omega
        nlinarith
      have hsq : (3 * n / 8) * (3 * n / 8) ≤ ((n + 1) / 2 - 2) ^ 2 := by
        rw [Nat.pow_two]
        exact Nat.mul_le_mul hlb hlb
      exact le_trans hmul hsq
  exact le_trans (Nat.pow_le_pow_right (by decide) hlin) hmain

/-- **Unconditional `2 ^ Ω(n)` `PCR_F` Monomial-Size Lower Bound for Knapsack
(`ips_knapsack_pcr_exp_size_lb`):**
over any `[Field F]` satisfying `KnapsackCharCondition F n` (`n ≥ 1`), every twin-variable
`π : PCProof F (knapsackPCRPolySys F n k)` has monomial size
`2 ^ (((n + 1) / 2 - 2) ^ 2 / (8 * n)) ≤ π.size` (and `2 ^ (n / 64) ≤ π.size` for `n ≥ 16`). -/
theorem ips_knapsack_pcr_exp_size_lb {F : Type} [Field F] {n : Nat} {k : F}
    (hn : 1 ≤ n) (hchar : KnapsackCharCondition F n)
    (π : PCProof F (knapsackPCRPolySys F n k)) :
    2 ^ (((n + 1) / 2 - 2) ^ 2 / (8 * n)) ≤ π.size ∧
    (16 ≤ n → 2 ^ (n / 64) ≤ π.size) := by
  have hsd := ips_pcr_poly_size_degree_tradeoff
    (fun π' => ips_knapsack_pcr_degree_lb hn hchar π') π
  have hax := axiomsMaxDeg_knapsackPCRPolySys_le F n k
  have hsub : (n + 1) / 2 - 2 ≤ ((n + 1) / 2 + 1) - (axiomsMaxDeg (knapsackPCRPolySys F n k) + 1) := by
    omega
  have hexp1 : ((n + 1) / 2 - 2) ^ 2 / (8 * n) ≤
      (((n + 1) / 2 + 1) - (axiomsMaxDeg (knapsackPCRPolySys F n k) + 1)) ^ 2 / (8 * n) :=
    Nat.div_le_div_right (Nat.pow_le_pow_left hsub 2)
  have hmain : 2 ^ (((n + 1) / 2 - 2) ^ 2 / (8 * n)) ≤ π.size :=
    le_trans (Nat.pow_le_pow_right (by decide) hexp1) hsd
  refine ⟨hmain, fun hn16 => ?_⟩
  have hlin : n / 64 ≤ ((n + 1) / 2 - 2) ^ 2 / (8 * n) := by
    by_cases hn64 : n < 64
    · have h0 : n / 64 = 0 := by omega
      rw [h0]; exact Nat.zero_le _
    · rw [Nat.le_div_iff_mul_le (by omega)]
      have hlb : 3 * n / 8 ≤ (n + 1) / 2 - 2 := by omega
      have hmul : (n / 64) * (8 * n) ≤ (3 * n / 8) * (3 * n / 8) := by
        have h1 : 64 * (n / 64) ≤ n := by omega
        have h2 : 8 * (3 * n / 8) + 7 ≥ 3 * n := by omega
        nlinarith
      have hsq : (3 * n / 8) * (3 * n / 8) ≤ ((n + 1) / 2 - 2) ^ 2 := by
        rw [Nat.pow_two]
        exact Nat.mul_le_mul hlb hlb
      exact le_trans hmul hsq
  exact le_trans (Nat.pow_le_pow_right (by decide) hlin) hmain

/-- Concrete `[CharZero F]` and `ZMod p` (`p > n + 1`) instantiations of the unconditional
`2 ^ Ω(n)` Knapsack `PC_F` and `PCR_F` monomial-size lower bounds. -/
theorem ips_knapsack_charZero_and_zmod_exp_size_lb :
    (∀ (F : Type) [Field F] [CharZero F] (n : Nat), 16 ≤ n →
      (∀ π : PCProof F (knapsackPolySys F n ((n + 1 : Nat) : F)), 2 ^ (n / 32) ≤ π.size) ∧
      (∀ π : PCProof F (knapsackPCRPolySys F n ((n + 1 : Nat) : F)), 2 ^ (n / 64) ≤ π.size)) ∧
    (∀ (p : Nat) [Fact (Nat.Prime p)] (n : Nat), 16 ≤ n → n + 1 < p →
      (∀ π : PCProof (ZMod p) (knapsackPolySys (ZMod p) n ((n + 1 : Nat) : ZMod p)),
        2 ^ (n / 32) ≤ π.size) ∧
      (∀ π : PCProof (ZMod p) (knapsackPCRPolySys (ZMod p) n ((n + 1 : Nat) : ZMod p)),
        2 ^ (n / 64) ≤ π.size)) := by
  refine ⟨fun F _ _ n hn => ⟨fun π => (ips_knapsack_pc_exp_size_lb (by omega)
      (knapsackCharCondition_charZero F n) π).2 hn,
    fun π => (ips_knapsack_pcr_exp_size_lb (by omega)
      (knapsackCharCondition_charZero F n) π).2 hn⟩,
    fun p _ n hn hnp => ⟨fun π => (ips_knapsack_pc_exp_size_lb (by omega)
      (knapsackCharCondition_zmod (by omega)) π).2 hn,
    fun π => (ips_knapsack_pcr_exp_size_lb (by omega)
      (knapsackCharCondition_zmod (by omega)) π).2 hn⟩⟩

/-- Embedding `MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin (2 * n)) R` sending `X v` to the
positive twin variable `X (pcrVar v true)`. -/
noncomputable def pcToPcrEmb (R : Type) [CommRing R] (n : Nat) :
    MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin (2 * n)) R :=
  MvPolynomial.aeval fun v => MvPolynomial.X (pcrVar v true)

/-- `pcToPcrEmb R n` preserves total degree (`≤`). -/
private theorem polyDeg_pcToPcrEmb_le (R : Type) [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) :
    polyDeg (pcToPcrEmb R n p) ≤ polyDeg p := by
  nth_rw 1 [MvPolynomial.as_sum p]
  rw [map_sum]
  dsimp only [polyDeg]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
  apply Finset.sup_le
  intro μ hμ
  have hmono : MvPolynomial.monomial μ (p.coeff μ) =
      MvPolynomial.C (p.coeff μ) * ∏ v ∈ μ.support, MvPolynomial.X v ^ μ v := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
  have hC_map : pcToPcrEmb R n (MvPolynomial.C (p.coeff μ)) = MvPolynomial.C (p.coeff μ) := by
    simp [pcToPcrEmb]
  rw [hmono, map_mul, hC_map, map_prod]
  have hgen : ∀ s : Finset (Fin n),
      (∏ v ∈ s, (MvPolynomial.X (pcrVar v true) : MvPolynomial (Fin (2 * n)) R) ^ μ v).totalDegree ≤
        ∑ v ∈ s, μ v := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        have hm := MvPolynomial.totalDegree_mul
          ((MvPolynomial.X (pcrVar a true) : MvPolynomial (Fin (2 * n)) R) ^ μ a)
          (∏ v ∈ t, (MvPolynomial.X (pcrVar v true) : MvPolynomial (Fin (2 * n)) R) ^ μ v)
        have hp := MvPolynomial.totalDegree_pow
          (MvPolynomial.X (pcrVar a true) : MvPolynomial (Fin (2 * n)) R) (μ a)
        have hx := polyDeg_X_le (R := R) (pcrVar a true)
        dsimp only [polyDeg] at hx
        have hpa : ((MvPolynomial.X (pcrVar a true) : MvPolynomial (Fin (2 * n)) R) ^ μ a).totalDegree ≤ μ a :=
          le_trans hp (by simpa using Nat.mul_le_mul_left (μ a) hx)
        omega
  have hmap : ∏ v ∈ μ.support, pcToPcrEmb R n (MvPolynomial.X v ^ μ v) =
      ∏ v ∈ μ.support, (MvPolynomial.X (pcrVar v true) : MvPolynomial (Fin (2 * n)) R) ^ μ v :=
    Finset.prod_congr rfl fun v _ => by simp [pcToPcrEmb]
  rw [hmap]
  have hm := MvPolynomial.totalDegree_mul (MvPolynomial.C (p.coeff μ))
    (∏ v ∈ μ.support, (MvPolynomial.X (pcrVar v true) : MvPolynomial (Fin (2 * n)) R) ^ μ v)
  have hC : (MvPolynomial.C (p.coeff μ) : MvPolynomial (Fin (2 * n)) R).totalDegree = 0 :=
    MvPolynomial.totalDegree_C _
  have hsup : (μ.sum fun _ e => e) ≤ p.totalDegree :=
    Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ e => e) hμ
  have hprod := hgen μ.support
  have hsum_eq : ∑ v ∈ μ.support, μ v = μ.sum fun _ e => e := rfl
  omega

private theorem polyDeg_pcrClausePoly_le (R : Type) [CommRing R] {n : Nat} (c : Clause n) :
    polyDeg (pcrClausePoly R c) ≤ c.length := by
  dsimp only [pcrClausePoly]
  induction c with
  | nil => simp [polyDeg]
  | cons l ls ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      have hm := MvPolynomial.totalDegree_mul
        (MvPolynomial.X (pcrVar l.var (!l.sign)) : MvPolynomial (Fin (2 * n)) R)
        (ls.map fun l => MvPolynomial.X (pcrVar l.var (!l.sign))).prod
      have hx := polyDeg_X_le (R := R) (pcrVar l.var (!l.sign))
      dsimp only [polyDeg] at hx ih ⊢
      omega

/-- Degree-preserving compilation from `PCProof R (cnf.map (clausePoly R))` to `PCRProof R cnf`:
every `PC` refutation of a CNF compiles to a `PCR` refutation of degree `≤ max (cnfMaxLen cnf) π.deg`. -/
theorem pc_cnf_to_pcr_deg_le {R : Type} [CommRing R] {n : Nat} {cnf : CNF n}
    (π : PCProof R (cnf.map (clausePoly R))) :
    ∃ π' : PCRProof R cnf, π'.deg ≤ max (cnfMaxLen cnf) π.deg := by
  let D := max (cnfMaxLen cnf) π.deg
  let pcrAx := pcrAxioms R cnf
  have hclause : ∀ (j : Nat) (hj : j < cnf.length),
      DerivableInDeg pcrAx D (pcToPcrEmb R n (clausePoly R cnf[j])) := by
    intro j hj
    let c := cnf[j]
    have hc_le : c.length ≤ D := le_trans (length_le_cnfMaxLen (List.getElem_mem hj)) (le_max_left _ _)
    have hpcr_c : DerivableInDeg pcrAx D (pcrClausePoly R c) := by
      have hj' : j < pcrAx.length := by
        simp only [pcrAx, pcrAxioms, List.length_append, List.length_map, List.length_finRange]; omega
      have hget : pcrAx[j]'hj' = pcrClausePoly R c := by
        simp [pcrAx, pcrAxioms, List.getElem_append_left, hj, c]
      rw [← hget]
      exact derivableInDeg_axiom hj' (by rw [hget]; exact le_trans (polyDeg_pcrClausePoly_le R c) hc_le)
    have hdiff : ∀ (ls : Clause n), ls.length ≤ D →
        DerivableInDeg (pcrAxioms R cnf) D
          (pcToPcrEmb R n (clausePoly R ls) - pcrClausePoly R ls) := by
      intro ls
      induction ls with
      | nil =>
          intro _
          simp only [clausePoly, pcrClausePoly, List.map_nil, List.prod_nil, map_one, sub_self]
          exact derivableInDeg_zero _ _
      | cons l rest ih =>
          intro hlen
          simp only [List.length_cons] at hlen
          have hstep : pcToPcrEmb R n (clausePoly R (l :: rest)) - pcrClausePoly R (l :: rest) =
              pcToPcrEmb R n (litPoly R l) *
                (pcToPcrEmb R n (clausePoly R rest) - pcrClausePoly R rest) +
              (pcToPcrEmb R n (litPoly R l) - MvPolynomial.X (pcrVar l.var (!l.sign))) *
                pcrClausePoly R rest := by
            dsimp only [clausePoly, pcrClausePoly]
            simp only [List.map_cons, List.prod_cons, map_mul]
            ring
          rw [hstep]
          have h1 : DerivableInDeg (pcrAxioms R cnf) D
              (pcToPcrEmb R n (litPoly R l) *
                (pcToPcrEmb R n (clausePoly R rest) - pcrClausePoly R rest)) := by
            refine derivableInDeg_mul_poly (ih (by omega)) ?_
            have hlit : polyDeg (pcToPcrEmb R n (litPoly R l)) ≤ 1 :=
              le_trans (polyDeg_pcToPcrEmb_le R _) (polyDeg_litPoly_le R l)
            have hc1 : polyDeg (pcToPcrEmb R n (clausePoly R rest)) ≤ rest.length :=
              le_trans (polyDeg_pcToPcrEmb_le R _) (polyDeg_clausePoly_le R rest)
            have hc2 : polyDeg (pcrClausePoly R rest) ≤ rest.length := polyDeg_pcrClausePoly_le R rest
            have hsub : polyDeg (pcToPcrEmb R n (clausePoly R rest) - pcrClausePoly R rest) ≤
                rest.length := by
              rw [sub_eq_add_neg]
              have ha := MvPolynomial.totalDegree_add
                (pcToPcrEmb R n (clausePoly R rest)) (-pcrClausePoly R rest)
              have hneg : (-pcrClausePoly R rest).totalDegree = (pcrClausePoly R rest).totalDegree := by
                have hsupp : (-pcrClausePoly R rest).support = (pcrClausePoly R rest).support := by
                  ext m; simp [MvPolynomial.mem_support_iff]
                dsimp only [MvPolynomial.totalDegree]; rw [hsupp]
              dsimp only [polyDeg] at hc1 hc2 ⊢
              omega
            omega
          have h2 : DerivableInDeg (pcrAxioms R cnf) D
              ((pcToPcrEmb R n (litPoly R l) - MvPolynomial.X (pcrVar l.var (!l.sign))) *
                pcrClausePoly R rest) := by
            cases hsign : l.sign with
            | false =>
                have hz : pcToPcrEmb R n (litPoly R l) - MvPolynomial.X (pcrVar l.var (!false)) = 0 := by
                  simp [litPoly, hsign, pcToPcrEmb]
                rw [hz, zero_mul]
                exact derivableInDeg_zero _ _
            | true =>
                have htwin : pcToPcrEmb R n (litPoly R l) - MvPolynomial.X (pcrVar l.var (!true)) =
                    (-1 : R) • twinBoolAx R l.var := by
                  simp only [litPoly, hsign, ↓reduceIte, Bool.not_true, map_sub, map_one,
                    pcToPcrEmb, MvPolynomial.aeval_X, twinBoolAx, neg_smul, one_smul]
                  ring
                rw [htwin, smul_mul_assoc, mul_comm (twinBoolAx R l.var)]
                apply derivableInDeg_smul
                have hidx_lt : cnf.length + l.var.val < pcrAx.length := by
                  simp only [pcrAx, pcrAxioms, List.length_append, List.length_map, List.length_finRange]
                  omega
                have hax_eq : pcrAx[cnf.length + l.var.val]'hidx_lt =
                    twinBoolAx R l.var := by
                  simp [pcrAx, pcrAxioms, List.getElem_append_right]
                have htwin_deg : polyDeg (twinBoolAx R l.var) ≤ 1 := by
                  dsimp only [twinBoolAx, polyDeg]
                  rw [sub_eq_add_neg]
                  have ha := MvPolynomial.totalDegree_add
                    (MvPolynomial.X (pcrVar l.var true) + MvPolynomial.X (pcrVar l.var false) :
                      MvPolynomial (Fin (2 * n)) R) (-1)
                  have hb := MvPolynomial.totalDegree_add
                    (MvPolynomial.X (pcrVar l.var true) : MvPolynomial (Fin (2 * n)) R)
                    (MvPolynomial.X (pcrVar l.var false))
                  have hx1 := polyDeg_X_le (R := R) (pcrVar l.var true)
                  have hx2 := polyDeg_X_le (R := R) (pcrVar l.var false)
                  have hneg1 : (-1 : MvPolynomial (Fin (2 * n)) R).totalDegree = 0 := by
                    have h1 : (-1 : MvPolynomial (Fin (2 * n)) R) = MvPolynomial.C (-1) := by simp
                    rw [h1, MvPolynomial.totalDegree_C]
                  dsimp only [polyDeg] at hx1 hx2
                  omega
                have hder_twin : DerivableInDeg pcrAx D (twinBoolAx R l.var) := by
                  rw [← hax_eq]
                  exact derivableInDeg_axiom hidx_lt (by rw [hax_eq]; omega)
                refine derivableInDeg_mul_poly hder_twin ?_
                have hc2 : polyDeg (pcrClausePoly R rest) ≤ rest.length := polyDeg_pcrClausePoly_le R rest
                omega
          exact derivableInDeg_add h1 h2
    have hcomb : pcToPcrEmb R n (clausePoly R c) =
        (pcToPcrEmb R n (clausePoly R c) - pcrClausePoly R c) + pcrClausePoly R c := by ring
    change DerivableInDeg (pcrAxioms R cnf) D (pcToPcrEmb R n (clausePoly R c))
    rw [hcomb]
    exact derivableInDeg_add (hdiff c hc_le) hpcr_c
  have hinv : ∀ (steps : List (PCStep R n)) (acc : List (MvPolynomial (Fin n) R)),
      (∀ p ∈ acc, DerivableInDeg (pcrAxioms R cnf) D (pcToPcrEmb R n p)) →
      (∀ p ∈ pcLinesAux (cnf.map (clausePoly R)) acc steps, polyDeg p ≤ π.deg) →
      ∀ p ∈ pcLinesAux (cnf.map (clausePoly R)) acc steps,
        DerivableInDeg (pcrAxioms R cnf) D (pcToPcrEmb R n p) := by
    intro steps
    induction steps with
    | nil => intro acc hacc _ p hp; exact hacc p hp
    | cons s ss ih =>
        intro acc hacc hdeg p hp
        let p_new := pcEvalStep (cnf.map (clausePoly R)) acc s
        have hp_mem : p_new ∈ pcLinesAux (cnf.map (clausePoly R)) acc (s :: ss) :=
          pcLinesAux_prefix_mem _ (acc ++ [p_new]) ss p_new (by simp)
        have hp_deg : polyDeg p_new ≤ π.deg := hdeg p_new hp_mem
        have hp_der : DerivableInDeg (pcrAxioms R cnf) D (pcToPcrEmb R n p_new) := by
          cases s with
          | axiomStep j =>
              dsimp only [p_new, pcEvalStep]
              by_cases hj : j < cnf.length
              · have hj' : j < (cnf.map (clausePoly R)).length := by simpa using hj
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some,
                  List.getElem_map]
                exact hclause j hj
              · have hj' : (cnf.map (clausePoly R)).length ≤ j := by simp; omega
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hj', Option.getD_none,
                  map_zero]
                exact derivableInDeg_zero _ _
          | boolStep i =>
              dsimp only [p_new, pcEvalStep] at hp_deg ⊢
              rw [map_sub, map_pow]
              have hX : pcToPcrEmb R n (MvPolynomial.X i) = MvPolynomial.X (pcrVar i true) := by
                simp [pcToPcrEmb]
              rw [hX]
              by_cases hD2 : 2 ≤ D
              · exact derivableInDeg_bool (pcrAxioms R cnf) hD2 (pcrVar i true)
              · refine ⟨[.boolStep (pcrVar i true)], ?_, ?_⟩
                · intro q hq
                  simp only [pcLines, pcLinesAux, pcEvalStep, List.nil_append,
                    List.mem_singleton] at hq
                  subst hq
                  have hsub : polyDeg (MvPolynomial.X (pcrVar i true) ^ 2 -
                      MvPolynomial.X (pcrVar i true) : MvPolynomial (Fin (2 * n)) R) ≤
                      polyDeg (MvPolynomial.X i ^ 2 - MvPolynomial.X i : MvPolynomial (Fin n) R) := by
                    have h := polyDeg_pcToPcrEmb_le R (MvPolynomial.X i ^ 2 - MvPolynomial.X i)
                    simpa [pcToPcrEmb] using h
                  exact le_trans hsub (le_trans hp_deg (le_max_right _ _))
                · simp [pcLines, pcLinesAux, pcEvalStep]
          | lincomb a idx₁ b idx₂ =>
              dsimp only [p_new, pcEvalStep]
              have hget : ∀ idx, DerivableInDeg (pcrAxioms R cnf) D
                  (pcToPcrEmb R n (acc.getD idx 0)) := by
                intro idx
                by_cases hi : idx < acc.length
                · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
                  exact hacc _ (List.getElem_mem hi)
                · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
                    Option.getD_none, map_zero]
                  exact derivableInDeg_zero _ _
              rw [map_add, map_smul, map_smul]
              exact derivableInDeg_lincomb a b (hget idx₁) (hget idx₂)
          | mulVar idx v =>
              dsimp only [p_new, pcEvalStep] at hp_deg ⊢
              by_cases hi : idx < acc.length
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hp_deg ⊢
                rw [map_mul]
                have hX : pcToPcrEmb R n (MvPolynomial.X v) = MvPolynomial.X (pcrVar v true) := by
                  simp [pcToPcrEmb]
                rw [hX]
                refine derivableInDeg_mul_X (pcrVar v true) (hacc _ (List.getElem_mem hi)) ?_
                have hdeg_le := polyDeg_pcToPcrEmb_le R (MvPolynomial.X v * acc[idx])
                rw [map_mul, hX] at hdeg_le
                exact le_trans hdeg_le (le_trans hp_deg (le_max_right _ _))
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
                  Option.getD_none, mul_zero, map_zero]
                exact derivableInDeg_zero _ _
        apply ih (acc ++ [p_new]) _ hdeg p hp
        intro q hq
        rcases List.mem_append.mp hq with hq0 | hq1
        · exact hacc q hq0
        · rw [List.mem_singleton.mp hq1]; exact hp_der
  have hder1 := hinv π.steps [] (fun _ h => by cases h)
    (fun p hp => totalDegree_le_pcProof_deg π hp) 1 (List.mem_of_getLast? π.last_one)
  rw [map_one] at hder1
  exact pcProof_of_derivableInDeg_one hder1

/-- **Field-Independent All-Field `2 ^ Ω(n)` `PC_F` & `PCR_F` Lower Bound on Published Boundary
Expanders (`ips_expander_pc_and_pcr_exp_size_lb`):**
instantiates `ips_pc_size_degree_tradeoff` directly on `universalExpanderKCNF n` (upgrading the
field-dependent `PC_F` constant to a single field-independent constant `C` across EVERY `[Field F]`). -/
theorem ips_expander_pc_and_pcr_exp_size_lb :
    ∃ C : Nat, 1 ≤ C ∧ ∀ (F : Type) [Field F] (n : Nat), C ≤ n →
      (∀ π : PCProof F ((universalExpanderKCNF n).map (clausePoly F)),
        n / C < π.deg ∧ 2 ^ (n / C) ≤ π.size) ∧
      (∀ π : PCRProof F (universalExpanderKCNF n),
        n / C < π.deg ∧ 2 ^ (n / C) ≤ π.size) := by
  let C : Nat := 240500000
  refine ⟨C, by decide, fun F _ n hn => ?_⟩
  have hpc_deg : ∀ π : PCProof F ((universalExpanderKCNF n).map (clausePoly F)),
      (n / 604) / 3 - 1 ≤ π.deg := by
    intro π
    obtain ⟨π', hdeg'⟩ := pc_cnf_to_pcr_deg_le π
    have hlb := (universalExpanderKCNF_pcr_lower_bound_exact F (by omega) π').1
    have hmax_len : cnfMaxLen (universalExpanderKCNF n) ≤ 17 := by
      have hprops := universalExpanderKCNF_props n
      have hnd := hprops.1
      have hw := hprops.2.2.1
      have hlen_eq : cnfMaxLen (universalExpanderKCNF n) = cnfWidth (universalExpanderKCNF n) :=
        PNP.PCRMultilinearizationCore.cnfMaxLen_eq_cnfWidth_of_nodup hnd
      omega
    omega
  have hax_le : axiomsMaxDeg ((universalExpanderKCNF n).map (clausePoly F)) ≤ 17 := by
    apply axiomsMaxDeg_le_of_all
    intro f hf
    rcases List.mem_map.mp hf with ⟨c, hc, rfl⟩
    have hprops := universalExpanderKCNF_props n
    have hlen_eq : cnfMaxLen (universalExpanderKCNF n) = cnfWidth (universalExpanderKCNF n) :=
      PNP.PCRMultilinearizationCore.cnfMaxLen_eq_cnfWidth_of_nodup hprops.1
    exact le_trans (polyDeg_clausePoly_le F c)
      (le_trans (length_le_cnfMaxLen hc) (by omega))
  refine ⟨fun π => ?_, fun π => ?_⟩
  · have hdeg := hpc_deg π
    have hdeg_gt : n / C < π.deg := by
      dsimp only [C] at hn ⊢
      omega
    have hsd := ips_pc_size_degree_tradeoff hpc_deg π
    have hexp_le : n / C ≤
        (((n / 604) / 3 - 1) - (axiomsMaxDeg ((universalExpanderKCNF n).map (clausePoly F)) + 1)) ^ 2 /
          (4 * (3 * n + 1)) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have hsub : n / 1900 ≤ ((n / 604) / 3 - 1) -
          (axiomsMaxDeg ((universalExpanderKCNF n).map (clausePoly F)) + 1) := by
        dsimp only [C] at hn
        omega
      have hsq : (n / 1900) * (n / 1900) ≤
          (((n / 604) / 3 - 1) -
            (axiomsMaxDeg ((universalExpanderKCNF n).map (clausePoly F)) + 1)) ^ 2 := by
        rw [Nat.pow_two]
        exact Nat.mul_le_mul hsub hsub
      have hmul : (n / C) * (4 * (3 * n + 1)) ≤ (n / 1900) * (n / 1900) := by
        dsimp only [C] at hn ⊢
        have h1 : 240500000 * (n / 240500000) ≤ n := by omega
        have h2 : 1900 * (n / 1900) + 1899 ≥ n := by omega
        nlinarith
      exact le_trans hmul hsq
    exact ⟨hdeg_gt, le_trans (Nat.pow_le_pow_right (by decide) hexp_le) hsd⟩
  · obtain ⟨hd, hs⟩ := universalExpanderKCNF_pcr_lower_bound_exact F (by omega) π
    have hdeg_gt : n / C < π.deg := by
      dsimp only [C] at hn ⊢
      omega
    have hexp_le : n / C ≤ ((n / 604) / 3 - 18) ^ 2 / (16 * n) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have hsub : n / 1900 ≤ (n / 604) / 3 - 18 := by
        dsimp only [C] at hn
        omega
      have hsq : (n / 1900) * (n / 1900) ≤ ((n / 604) / 3 - 18) ^ 2 := by
        rw [Nat.pow_two]
        exact Nat.mul_le_mul hsub hsub
      have hmul : (n / C) * (16 * n) ≤ (n / 1900) * (n / 1900) := by
        dsimp only [C] at hn ⊢
        have h1 : 240500000 * (n / 240500000) ≤ n := by omega
        have h2 : 1900 * (n / 1900) + 1899 ≥ n := by omega
        nlinarith
      exact le_trans hmul hsq
    exact ⟨hdeg_gt, le_trans (Nat.pow_le_pow_right (by decide) hexp_le) hs⟩

end PNP.IPSPCSizeDegreeTradeoff
