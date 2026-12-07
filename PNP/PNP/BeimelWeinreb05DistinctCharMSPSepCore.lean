/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.KarchmerWigderson93SpanModPLCore
import PNP.Gal01SpanSizeCharCore
import PNP.Gal01SuperpolyMonoSpanLBTheorem
import PNP.StronglyExpMonotoneSpanAtlas
import PNP.BGIPDistinctPrimesLinearGapAndSizeLB
import Mathlib.Data.Nat.Prime.Basic

/-!
# Beimel–Weinreb (2003/2005) Distinct-Characteristic `mSP` Separations & Quasi-Linear Secret Sharing

This module closes the unconditional algebraic-gap conversion gap documented in
`PNP.StronglyExpMonotoneSpanAtlas` (lines 49–55) and establishes the unconditional distinct-prime
and all-field monotone span program (`mSP`) and secret-sharing separations of Beimel–Weinreb
(*FOCS* 2003 `doi:10.1109/SFCS.2003.1238216`; *SIAM J. Comput.* 2005
`doi:10.1137/S0097539704444038`) and Beimel–Ishai (*SIAM J. Discrete Math.* 2005
`doi:10.1137/S0895480102412868`):

1. **Bidirectional `CNF ↔ LocalCSP` and `AlgNSRefutation ↔ NSRefutation` Bridge (Section 1):**
   - Translates any propositional `CNF N` to `cnfToLocalCSP cnf : LocalCSP N (Fin cnf.length)`
     with `≤ 1` bad scope pattern per clause and exact equivalence of unsatisfiability.
   - Proves both directions between Hilbert-form `AlgNSRefutation F (cnf.map (clausePoly F))`
     (`PNP.AlgebraicProofCore`) and Boolean-cube multilinear `NSRefutation` / `NSCert`
     (`PNP.PitassiRobereNSLiftingCore`, `PNP.PitassiRobereStronglyExpMonoLB`):
     - `algNS_to_nsCert`: compiles any `AlgNSRefutation` of degree `d` and size `s` into an
       `NSCert` of degree `d` and at most `s` monomials per constraint.
     - `nsRefutation_to_algNS`: lifts any multilinear `NSRefutation` of degree `d` on a width-`≤ w`
       CNF into an `AlgNSRefutation` of degree `≤ d + w` via exact degree-preserving
       multilinearization modulo `⟨X_i^2 - X_i⟩`.

2. **Unconditional `¬ NSRefutation → AlgebraicGapWitness` & Lifting (Section 2):**
   - Proves `algebraicGapWitness_of_not_nsRefutation` unconditionally over **every** field `F`
     (arbitrary characteristic, including `char 2`) with ZERO `NSGapStep` hypothesis: from
     `¬ NSRefutation F Φ d`, finite-dimensional linear duality extracts a functional `ψ` with
     `∑_z ψ(z) = 1` orthogonal to every degree-`≤ d` constraint multiple; setting
     `h(z) = (-1)^{#false(z)} · ψ(z)` and applying Boolean-cube Möbius inversion yields an
     `AlgebraicGapWitness F Φ N (N - (d + 1)) (2 ^ N)`.
   - Plugging directly into `PitassiRobereNSLiftingCore.gap_lifting_of_separates` yields the
     unconditional degree-to-size theorem `ns_degree_lb_to_msp_lb`:
     `q ^ (d + 1) ≤ P.size * 4 ^ N` for every separating `MonotoneSpanProgram F`.

3. **Unconditional Strongly Exponential Distinct-Prime `mSP` Separation (Section 3):**
   - Instantiates Section 2 on `BGIPDistinctPrimesLinearGapAndSizeLB.explicitModMTseitinCNF p n`
     with a constant index gadget `Q_p = 2 ^ (9000 * p + 1)` (giving linear input size
     `bwVars p n = O_p(n)`), producing an explicit valid monotone access structure `bwFn p n`:
     - Cubic `O_p(n ^ 3)` `mSP_{𝔽_p}` upper bound (`bwFn_zmodP_poly_ub`) and polynomial-size
       `ModPBP (ZMod p)` (`Mod_p L / poly`) upper bound (`bwFn_modPL_poly_ub`).
     - Strongly exponential `2 ^ (n / 4) = 2 ^ Ω_p(bwVars p n)` `minMSPSize F (bwFn p n)` lower
       bound over **every** field `F` with `(p : F) ≠ 0` (`bwFn_exp_msp_lb`), yielding
       superpolynomial incomparability in BOTH directions for every pair of distinct primes
       `p ≠ q` (`beimel_weinreb_distinct_prime_msp_separation`).

4. **Explicit `Mod_2 L ∧ Mod_3 L ⊆ NC²` All-Field `mSP` Separation & `QuasiLinearSS ⊋ LSSS`
   (Section 4):**
   - Takes the disjoint conjunction `bwAllFieldHardFn n := disjointAndFn (bwFn 2 n) (bwFn 3 n)`.
   - Proves `bwAllFieldHardFn n` is a valid monotone access structure computed by a polynomial-size
     `(ModPBP (ZMod 2) × ModPBP (ZMod 3))` conjunction (`Mod_2 L ∧ Mod_3 L`), yet suffers a
     strongly exponential `2 ^ (n / 4)` lower bound on BOTH `minMSPSize F` and `minLSSSSize F` over
     **every** field `F` (`beimel_weinreb_nc2_all_field_msp_separation`).
   - Formalizes Beimel–Ishai (2005) quasi-linear secret sharing (`QuasiLinearSS n`) splitting a
     1-bit secret `s = r ⊕ (s ⊕ r)` across `LSSS (ZMod 2)` and `LSSS (ZMod 3)`, proves exact
     reconstruction and counting perfect privacy (`quasiLinearSS_perfect_privacy_card_eq`), and
     establishes the unconditional `O(n ^ 3)` vs. `2 ^ (n / 4)` separation `QuasiLinearSS ⊋ LSSS`
     over **every** field `F` (`beimel_ishai_quasiLinear_vs_lsss_separation`).

5. **Choice-Free `decide` Witnesses (Section 5):**
   - `u24_threshold_f3_vs_f2_witness`: ideal 4-row `mSP` for `2`-of-`4` threshold (`U_{2,4}`)
     over `ZMod 3` versus exhaustive impossibility of a 2-column ideal `mSP` over `ZMod 2`.
   - `fano_f2_vs_f3_coalition_witness`: exact `41 / 64` authorized coalition count on
     `fanoAccessFn` plus explicit verification that unauthorized triple `{(0,1,1),(1,0,1),(1,1,0)}`
     fails to span `(1,1,1)` over `ZMod 2` yet spans `(1,1,1)` over `ZMod 3`.

## Prior Art & External Credit

Related Lean 4 span-program and secret-sharing foundations appear in the open-source
`https://github.com/cslib-community/cslib-frontier` repository
(`Computability/Circuit/SpanProgram/*`, `Crypto/Protocols/SecretSharing/*`).

## Main References

- Amos Beimel and Enav Weinreb (2003/2005), *"Separating the power of monotone span programs over
  different fields"*, FOCS 2003 (`doi:10.1109/SFCS.2003.1238216`), journal version in *SIAM J.
  Comput.* **34**(5):1196–1215, 2005 (`doi:10.1137/S0097539704444038`).
- Amos Beimel and Yuval Ishai (2005), *"On the power of nonlinear secret-sharing"*, *SIAM J.
  Discrete Math.* **19**(1):258–280 (`doi:10.1137/S0895480102412868`).
- Toniann Pitassi and Robert Robere (2017), *"Strongly exponential lower bounds for monotone
  computation"*, STOC 2017, pp. 1246–1255 (`doi:10.1145/3055399.3055478`).
- Samuel R. Buss, Dima Grigoriev, Russell Impagliazzo, and Toniann Pitassi (2001), *"Linear gaps
  between degrees for the polynomial calculus modulo distinct primes"*, *JCSS* **62**(2):267–289
  (`doi:10.1006/jcss.2000.1726`).
-/

namespace PNP.BeimelWeinreb05DistinctCharMSPSepCore

open scoped BigOperators
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.BussFregePHP (cnfSize)
open PNP.GKRSTFNPBlackBoxAndMonotoneSeps (MonotoneSpanProgram mspAccepts mspEvalBool
  mspEvalBool_eq_true_iff mspAccepts_monotone)
open PNP.PudlakSgallSpanProgramCore (SpanProgram spAccepts mspToSpanProgram
  mspToSpanProgram_accepts_iff mspQuotientAlwaysActive mspQuotientAlwaysActive_spec)
open PNP.KarchmerWigderson93ModPBPDetCore (ModPBP)
open PNP.KarchmerWigderson93SpanModPLCore (spToModPBP_spec)
open PNP.MonotoneSpanProgramAndKWCore (IsMonotoneFn MSPComputes)
open PNP.Gal01SpanSizeCharCore (minMSPSize minLSSSSize IsValidAccessStructure LSSS
  minMSPSize_le_of_computes le_minMSPSize_of_lb minLSSSSize_eq_minMSPSize
  lsssSizeLE_iff_mspSizeLE lsss_realizes_iff_mspComputes lsss_perfect_privacy_card_eq)
open PNP.Gal01SuperpolyMonoSpanLBTheorem (fanoAccessFn fano_char2_vs_odd_char_separation)
open PNP.PitassiRobereNSLiftingCore (LocalCSP liftZ LiftVar liftNumVars aliceInput bobInput
  MSPSeparatesLift boolMonomial HasMonomialRep badPatterns override indexGadget AlgebraicGapWitness
  gap_lifting_of_separates HasDegLE hasDegLE_zero hasDegLE_monomial hasDegLE_sum hasDegLE_prod
  scopeInd hasDegLE_scopeInd violInd NSRefutation)
open PNP.PitassiRobereStronglyExpMonoLB (NSCert ns_upper_bound)
open PNP.AlgebraicProofCore (polyDeg polySize litPoly clausePoly boolAssign eval_litPoly
  eval_clausePoly polyDeg_clausePoly_le eval_boolAxiom AlgNSRefutation polySize_mul_le
  polyDeg_sum_le polyDeg_bind₁_le)
open PNP.BGIPDistinctPrimesLinearGapAndSizeLB (explicitModMTseitinVars explicitModMTseitinCNF
  explicitModMTseitinCNF_unsat explicitModMTseitinCNF_props explicitModMTseitinCNF_zmodM_ub
  explicitModMTseitinCNF_exp_size_lb explicitTseitinGraph_deg_and_edges)

/-! ## Section 1: `CNF ↔ LocalCSP` and Bidirectional `AlgNSRefutation ↔ NSRefutation` Bridge -/

/-- Convert a propositional `CNF N` into a `LocalCSP N (Fin cnf.length)`: each clause `c` has
scope equal to the set of its variables and is violated when all its literals evaluate to `false`. -/
def cnfToLocalCSP {N : Nat} (cnf : CNF N) : LocalCSP N (Fin cnf.length) where
  scope j := ((cnf.get j).map Lit.var).toFinset
  bad j β :=
    !(cnf.get j).eval
      (fun v => if h : v ∈ ((cnf.get j).map Lit.var).toFinset then β ⟨v, h⟩ else false)

private theorem clause_eval_eq_of_agree {N : Nat} (c : Clause N) (z₁ z₂ : Fin N → Bool)
    (h : ∀ l ∈ c, z₁ l.var = z₂ l.var) : c.eval z₁ = c.eval z₂ := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [Clause.eval, List.any_cons]
      have hl : l.eval z₁ = l.eval z₂ := by
        dsimp only [Lit.eval]; rw [h l List.mem_cons_self]
      have hls := ih (fun l' hl' => h l' (List.mem_cons_of_mem l hl'))
      dsimp only [Clause.eval] at hls
      rw [hl, hls]

/-- Exact violation equivalence for `cnfToLocalCSP`: `z` violates clause `j` iff `clause j`
evaluates to `false` on `z`. -/
theorem cnfToLocalCSP_violates_iff {N : Nat} (cnf : CNF N) (z : Fin N → Bool)
    (j : Fin cnf.length) :
    (cnfToLocalCSP cnf).Violates z j ↔ (cnf.get j).eval z = false := by
  dsimp only [LocalCSP.Violates, cnfToLocalCSP, LocalCSP.restrict]
  have hag : (cnf.get j).eval
      (fun v => if h : v ∈ ((cnf.get j).map Lit.var).toFinset then z v else false) =
      (cnf.get j).eval z := by
    refine clause_eval_eq_of_agree (cnf.get j) _ z fun l hl => ?_
    have hm : l.var ∈ ((cnf.get j).map Lit.var).toFinset :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)
    simp only [hm, ↓reduceDIte]
  rw [hag]
  cases (cnf.get j).eval z <;> simp

/-- Every clause constraint in `cnfToLocalCSP cnf` has scope size at most the clause length. -/
theorem cnfToLocalCSP_scope_card_le {N : Nat} (cnf : CNF N) (j : Fin cnf.length) :
    ((cnfToLocalCSP cnf).scope j).card ≤ (cnf.get j).length := by
  dsimp only [cnfToLocalCSP]
  exact le_trans (List.toFinset_card_le _) (by simp)

/-- Every clause constraint in `cnfToLocalCSP cnf` has at most `1` bad scope assignment. -/
theorem cnfToLocalCSP_badPatterns_card_le_one {N : Nat} (cnf : CNF N) (j : Fin cnf.length) :
    (badPatterns (cnfToLocalCSP cnf) j).card ≤ 1 := by
  classical
  refine Finset.card_le_one.mpr fun β₁ hβ₁ β₂ hβ₂ => ?_
  have hb1 : (cnfToLocalCSP cnf).bad j β₁ = true := (Finset.mem_filter.mp hβ₁).2
  have hb2 : (cnfToLocalCSP cnf).bad j β₂ = true := (Finset.mem_filter.mp hβ₂).2
  funext v
  have hv : v.val ∈ ((cnf.get j).map Lit.var).toFinset := v.property
  obtain ⟨l, hl, hlv⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  have hf1 : (cnf.get j).eval
      (fun u => if h : u ∈ ((cnf.get j).map Lit.var).toFinset then β₁ ⟨u, h⟩ else false) = false := by
    simpa [cnfToLocalCSP] using hb1
  have hf2 : (cnf.get j).eval
      (fun u => if h : u ∈ ((cnf.get j).map Lit.var).toFinset then β₂ ⟨u, h⟩ else false) = false := by
    simpa [cnfToLocalCSP] using hb2
  have hl1 : l.eval (fun u => if h : u ∈ ((cnf.get j).map Lit.var).toFinset then β₁ ⟨u, h⟩ else false) =
      false := by
    cases h : l.eval (fun u => if h : u ∈ ((cnf.get j).map Lit.var).toFinset then β₁ ⟨u, h⟩ else false)
    · rfl
    · exfalso
      have hany : (cnf.get j).eval
          (fun u => if h : u ∈ ((cnf.get j).map Lit.var).toFinset then β₁ ⟨u, h⟩ else false) = true :=
        List.any_eq_true.mpr ⟨l, hl, h⟩
      rw [hany] at hf1; cases hf1
  have hl2 : l.eval (fun u => if h : u ∈ ((cnf.get j).map Lit.var).toFinset then β₂ ⟨u, h⟩ else false) =
      false := by
    cases h : l.eval (fun u => if h : u ∈ ((cnf.get j).map Lit.var).toFinset then β₂ ⟨u, h⟩ else false)
    · rfl
    · exfalso
      have hany : (cnf.get j).eval
          (fun u => if h : u ∈ ((cnf.get j).map Lit.var).toFinset then β₂ ⟨u, h⟩ else false) = true :=
        List.any_eq_true.mpr ⟨l, hl, h⟩
      rw [hany] at hf2; cases hf2
  dsimp only [Lit.eval] at hl1 hl2
  have hmem_l : l.var ∈ ((cnf.get j).map Lit.var).toFinset := hlv.symm ▸ v.property
  simp only [hmem_l, ↓reduceDIte] at hl1 hl2
  have hβ1 : β₁ ⟨l.var, hmem_l⟩ = β₁ v := congrArg β₁ (Subtype.ext hlv)
  have hβ2 : β₂ ⟨l.var, hmem_l⟩ = β₂ v := congrArg β₂ (Subtype.ext hlv)
  rw [hβ1] at hl1; rw [hβ2] at hl2
  cases l.sign <;> cases h1 : β₁ v <;> cases h2 : β₂ v <;> simp_all

/-- Unsatisfiability equivalence between `cnf : CNF N` and `cnfToLocalCSP cnf`. -/
theorem cnfToLocalCSP_unsat_iff {N : Nat} (cnf : CNF N) :
    (cnfToLocalCSP cnf).Unsat ↔ cnf.Unsatisfiable := by
  constructor
  · intro hU z
    obtain ⟨j, hj⟩ := hU z
    have hfj := (cnfToLocalCSP_violates_iff cnf z j).mp hj
    cases hev : cnf.eval z with
    | false => rfl
    | true =>
        exfalso
        have hall := (CNF.eval_eq_true_iff cnf z).mp hev (cnf.get j) (List.get_mem cnf j)
        rw [hall] at hfj; cases hfj
  · intro hU z
    have hfz := hU z
    by_contra hno
    push Not at hno
    have hall : cnf.eval z = true := (CNF.eval_eq_true_iff cnf z).mpr fun c hc => by
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hc
      have hnv := hno ⟨idx, hidx⟩
      cases hce : (cnf.get ⟨idx, hidx⟩).eval z with
      | true => rfl
      | false => exact absurd ((cnfToLocalCSP_violates_iff cnf z ⟨idx, hidx⟩).mpr hce) hnv
    rw [hall] at hfz; cases hfz

/-- Evaluating a polynomial monomial on `boolAssign F z` collapses powers to `boolMonomial`. -/
theorem eval_monomial_boolAssign {F : Type} [Field F] {N : Nat} (μ : Fin N →₀ Nat) (a : F)
    (z : Fin N → Bool) :
    MvPolynomial.eval (boolAssign F z) (MvPolynomial.monomial μ a) =
      a * boolMonomial μ.support z := by
  rw [MvPolynomial.eval_monomial, Finsupp.prod, boolMonomial]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  have hne : μ i ≠ 0 := Finsupp.mem_support_iff.mp hi
  cases hz : z i <;> simp [boolAssign, hz, zero_pow hne]

/-- **Forward Bridge (`algNS_to_nsCert`):**
Every `AlgNSRefutation F (cnf.map (clausePoly F))` over a field `F` compiles directly into a
multilinear `NSCert F (cnfToLocalCSP cnf) π.deg π.size`. -/
noncomputable def algNS_to_nsCert {F : Type} [Field F] {N : Nat} {cnf : CNF N}
    (π : AlgNSRefutation F (cnf.map (clausePoly F))) :
    NSCert F (cnfToLocalCSP cnf) π.deg π.size := by
  classical
  let clPolys : List (MvPolynomial (Fin N) F) := cnf.map (clausePoly F)
  have hlen : clPolys.length = cnf.length := List.length_map _
  let axAt (j : Fin cnf.length) : MvPolynomial (Fin N) F :=
    π.axPolys[j.val]'(by rw [π.axLen]; exact hlen.symm ▸ j.isLt)
  let prodAt (j : Fin cnf.length) : MvPolynomial (Fin N) F :=
    axAt j * clausePoly F (cnf.get j)
  refine
    { p := fun j z => MvPolynomial.eval (boolAssign F z) (axAt j)
      sum_eq := fun z => ?_
      S := fun j => (prodAt j).support.image Finsupp.support
      coef := fun j T =>
        ∑ μ ∈ (prodAt j).support.filter (fun μ => μ.support = T), (prodAt j).coeff μ
      rep := fun j z => ?_
      deg_le := fun j T hT => ?_
      card_le := fun j => ?_ }
  · have hev := congrArg (MvPolynomial.eval (boolAssign F z)) π.sum_eq_one
    simp only [map_add, map_sum, map_mul, map_one] at hev
    have hbool0 : (∑ i : Fin N,
        MvPolynomial.eval (boolAssign F z) (π.boolPolys i) *
          MvPolynomial.eval (boolAssign F z) (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [eval_boolAxiom, mul_zero]
    rw [hbool0, add_zero] at hev
    rw [← hev]
    rw [← Equiv.sum_comp (finCongr hlen.symm)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcl : clPolys[(finCongr hlen.symm j).val] = clausePoly F (cnf.get j) := by
      simp [clPolys, List.get_eq_getElem]
    change MvPolynomial.eval (boolAssign F z) (axAt j) * violInd (cnfToLocalCSP cnf) j z =
      MvPolynomial.eval (boolAssign F z)
        (π.axPolys[(finCongr hlen.symm j).val]'(by rw [π.axLen]; exact (finCongr hlen.symm j).isLt)) *
        MvPolynomial.eval (boolAssign F z) clPolys[(finCongr hlen.symm j).val]
    rw [hcl, eval_clausePoly]
    congr 1
    dsimp only [violInd]
    by_cases hv : (cnfToLocalCSP cnf).Violates z j
    · have hf := (cnfToLocalCSP_violates_iff cnf z j).mp hv
      rw [hf]; simp [hv]
    · have ht : (cnf.get j).eval z = true := by
        cases h : (cnf.get j).eval z
        · exact absurd ((cnfToLocalCSP_violates_iff cnf z j).mpr h) hv
        · rfl
      rw [ht]; simp [hv]
  · have hviol : violInd (F := F) (cnfToLocalCSP cnf) j z =
        MvPolynomial.eval (boolAssign F z) (clausePoly F (cnf.get j)) := by
      rw [eval_clausePoly]
      dsimp only [violInd]
      by_cases hv : (cnfToLocalCSP cnf).Violates z j
      · have hf := (cnfToLocalCSP_violates_iff cnf z j).mp hv
        rw [hf]; simp [hv]
      · have ht : (cnf.get j).eval z = true := by
          cases h : (cnf.get j).eval z
          · exact absurd ((cnfToLocalCSP_violates_iff cnf z j).mpr h) hv
          · rfl
        rw [ht]; simp [hv]
    rw [hviol, ← map_mul]
    change MvPolynomial.eval (boolAssign F z) (prodAt j) = _
    nth_rw 1 [MvPolynomial.as_sum (prodAt j)]
    rw [map_sum]
    simp_rw [eval_monomial_boolAssign, Finset.sum_mul]
    symm
    rw [← Finset.sum_fiberwise_of_maps_to (s := (prodAt j).support)
      (t := (prodAt j).support.image Finsupp.support) (g := Finsupp.support)
      (fun μ hμ => Finset.mem_image_of_mem _ hμ)
      (fun μ => (prodAt j).coeff μ * boolMonomial μ.support z)]
    refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun μ hμ => ?_
    rw [(Finset.mem_filter.mp hμ).2]
  · obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.mp hT
    have hcard_le : μ.support.card ≤ μ.sum (fun _ e => e) := by
      rw [Finsupp.sum]
      calc μ.support.card = ∑ _i ∈ μ.support, (1 : Nat) := by simp
        _ ≤ ∑ i ∈ μ.support, μ i := Finset.sum_le_sum fun i hi =>
            Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    have hdeg_μ : μ.sum (fun _ e => e) ≤ (prodAt j).totalDegree :=
      Finset.le_sup (f := fun s : Fin N →₀ Nat => s.sum fun _ e => e) hμ
    have hprod_deg : (prodAt j).totalDegree ≤ π.deg := by
      have hne_prod : prodAt j ≠ 0 := by
        intro h0; rw [h0, MvPolynomial.support_zero] at hμ; exact Finset.notMem_empty _ hμ
      have hne_ax : axAt j ≠ 0 := fun h0 => hne_prod (by dsimp only [prodAt]; rw [h0, zero_mul])
      have hne_cl : clausePoly F (cnf.get j) ≠ 0 :=
        fun h0 => hne_prod (by dsimp only [prodAt]; rw [h0, mul_zero])
      have hmul := MvPolynomial.totalDegree_mul (axAt j) (clausePoly F (cnf.get j))
      let j' : Fin clPolys.length := finCongr hlen.symm j
      have hsup : (if axAt j = 0 ∨ clausePoly F (cnf.get j) = 0 then 0
            else polyDeg (axAt j) + polyDeg (clausePoly F (cnf.get j))) ≤ π.deg := by
        refine le_trans ?_ (le_max_left _ _)
        have hle := Finset.le_sup (s := (Finset.univ : Finset (Fin clPolys.length)))
          (f := fun k =>
            let p := π.axPolys[k.val]'(by rw [π.axLen]; exact k.isLt)
            if p = 0 ∨ clPolys[k.val] = 0 then 0
            else polyDeg p + polyDeg clPolys[k.val])
          (Finset.mem_univ j')
        have hcl : clPolys[j'.val] = clausePoly F (cnf.get j) := by
          simp [j', clPolys, List.get_eq_getElem]
        have hax : π.axPolys[j'.val]'(by rw [π.axLen]; exact j'.isLt) = axAt j := rfl
        dsimp only at hle
        rw [hax, hcl] at hle
        exact hle
      have hnor : ¬ (axAt j = 0 ∨ clausePoly F (cnf.get j) = 0) := by
        rintro (h | h); exact hne_ax h; exact hne_cl h
      simp only [hnor, ↓reduceIte] at hsup
      exact le_trans hmul hsup
    exact le_trans hcard_le (le_trans hdeg_μ hprod_deg)
  · calc ((prodAt j).support.image Finsupp.support).card
        ≤ (prodAt j).support.card := Finset.card_image_le
      _ = polySize (prodAt j) := rfl
      _ ≤ polySize (axAt j) * polySize (clausePoly F (cnf.get j)) :=
          polySize_mul_le (axAt j) (clausePoly F (cnf.get j))
      _ ≤ ∑ k : Fin clPolys.length,
            polySize (π.axPolys[k.val]'(by rw [π.axLen]; exact k.isLt)) *
              polySize clPolys[k.val] := by
          let j' : Fin clPolys.length := finCongr hlen.symm j
          have hle := Finset.single_le_sum (s := Finset.univ)
            (f := fun k : Fin clPolys.length =>
              polySize (π.axPolys[k.val]'(by rw [π.axLen]; exact k.isLt)) *
                polySize clPolys[k.val])
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j')
          have hcl : clPolys[j'.val] = clausePoly F (cnf.get j) := by
            simp [j', clPolys, List.get_eq_getElem]
          have hax : π.axPolys[j'.val]'(by rw [π.axLen]; exact j'.isLt) = axAt j := rfl
          rw [hax, hcl] at hle
          exact hle
      _ ≤ π.size := by dsimp only [AlgNSRefutation.size, clPolys]; omega

private theorem multilinear_reduce_monomial {F : Type} [Field F] {N : Nat} (D : Nat) :
    ∀ (exc : Nat) (μ : Fin N →₀ Nat) (c : F),
      μ.sum (fun _ e => e - 1) = exc →
      μ.sum (fun _ e => e) ≤ D →
      ∃ (M : MvPolynomial (Fin N) F) (B : Fin N → MvPolynomial (Fin N) F),
        (∀ ν ∈ M.support, ∀ i, ν i ≤ 1) ∧
        (∀ i, B i = 0 ∨ (B i).totalDegree + 2 ≤ D) ∧
        MvPolynomial.monomial μ c =
          M + ∑ i : Fin N, B i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) := by
  classical
  intro exc
  induction exc using Nat.strongRecOn with
  | ind exc ih =>
      intro μ c hexc hdeg
      by_cases hml : ∀ i : Fin N, μ i ≤ 1
      · refine ⟨MvPolynomial.monomial μ c, fun _ => 0, ?_, fun _ => Or.inl rfl, by simp⟩
        intro ν hν i
        have hEq : ν = μ := by
          by_contra hne
          have hc := MvPolynomial.mem_support_iff.mp hν
          simp [MvPolynomial.coeff_monomial, Ne.symm hne] at hc
        rw [hEq]; exact hml i
      · push Not at hml
        obtain ⟨i₀, hi₀⟩ := hml
        let μ' : Fin N →₀ Nat := μ - Finsupp.single i₀ 1
        let μ'' : Fin N →₀ Nat := μ' - Finsupp.single i₀ 1
        have hμ'_add : μ'' + Finsupp.single i₀ 1 = μ' := by
          ext j
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, μ'', μ']
          by_cases hj : i₀ = j
          · subst hj; simp; omega
          · simp [hj]
        have hμ_add : μ'' + Finsupp.single i₀ 2 = μ := by
          ext j
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, μ'', μ']
          by_cases hj : i₀ = j
          · subst hj; simp; omega
          · simp [hj]
        have hstep_eq : MvPolynomial.monomial μ c =
            MvPolynomial.monomial μ' c +
              MvPolynomial.monomial μ'' c * (MvPolynomial.X i₀ ^ 2 - MvPolynomial.X i₀) := by
          have hX1 : (MvPolynomial.X i₀ : MvPolynomial (Fin N) F) =
              MvPolynomial.monomial (Finsupp.single i₀ 1) 1 := rfl
          have hX2 : (MvPolynomial.X i₀ : MvPolynomial (Fin N) F) ^ 2 =
              MvPolynomial.monomial (Finsupp.single i₀ 2) 1 := by
            rw [sq, hX1, MvPolynomial.monomial_mul_monomial, mul_one, ← Finsupp.single_add]
          rw [mul_sub, hX2, hX1, MvPolynomial.monomial_mul_monomial,
            MvPolynomial.monomial_mul_monomial, mul_one, hμ_add, hμ'_add]
          ring
        have hsum_μ'' : μ''.sum (fun _ e => e) + 2 = μ.sum (fun _ e => e) := by
          have h1 : (μ'' + Finsupp.single i₀ 2).sum (fun _ e => e) =
              μ''.sum (fun _ e => e) + (Finsupp.single i₀ 2).sum (fun _ e => e) :=
            Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
          rw [hμ_add] at h1
          simpa [Finsupp.sum_single_index] using h1.symm
        have hsum_μ' : μ'.sum (fun _ e => e) ≤ D := by
          have h1 : (μ'' + Finsupp.single i₀ 1).sum (fun _ e => e) =
              μ''.sum (fun _ e => e) + 1 := by
            simpa [Finsupp.sum_single_index] using
              Finsupp.sum_add_index' (f := μ'') (g := Finsupp.single i₀ 1)
                (h := fun _ e => e) (fun _ => rfl) (fun _ _ _ => rfl)
          rw [hμ'_add] at h1
          omega
        have hexc_lt : μ'.sum (fun _ e => e - 1) < exc := by
          rw [← hexc]
          have hsub : ∀ j : Fin N, μ' j - 1 ≤ μ j - 1 := fun j => by
            simp only [μ', Finsupp.tsub_apply, Finsupp.single_apply]
            split_ifs <;> omega
          have hlt_i0 : μ' i₀ - 1 < μ i₀ - 1 := by
            simp only [μ', Finsupp.tsub_apply, Finsupp.single_apply, ↓reduceIte]; omega
          have h1 : μ'.sum (fun _ e => e - 1) = ∑ j : Fin N, (μ' j - 1) := by
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
          have h2 : μ.sum (fun _ e => e - 1) = ∑ j : Fin N, (μ j - 1) := by
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
          rw [h1, h2]
          exact Finset.sum_lt_sum (fun j _ => hsub j) ⟨i₀, Finset.mem_univ i₀, hlt_i0⟩
        obtain ⟨M, B, hMml, hBdeg, hMeq⟩ := ih (μ'.sum fun _ e => e - 1) hexc_lt μ' c rfl hsum_μ'
        let B' : Fin N → MvPolynomial (Fin N) F := fun i =>
          if i = i₀ then B i + MvPolynomial.monomial μ'' c else B i
        refine ⟨M, B', hMml, ?_, ?_⟩
        · intro i
          dsimp only [B']
          by_cases hi : i = i₀
          · simp only [hi, ↓reduceIte]
            right
            have hmdeg : (MvPolynomial.monomial μ'' c).totalDegree ≤ μ''.sum (fun _ e => e) := by
              by_cases hc0 : c = 0
              · subst hc0; simp
              · rw [MvPolynomial.totalDegree_monomial _ hc0]
            rcases hBdeg i₀ with h0 | hle
            · rw [h0, zero_add]; omega
            · have hadd := MvPolynomial.totalDegree_add (B i₀) (MvPolynomial.monomial μ'' c)
              omega
          · simp only [hi, ↓reduceIte]; exact hBdeg i
        · have hsum_diff : (∑ i : Fin N, B' i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) =
              (∑ i : Fin N, B i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) +
              MvPolynomial.monomial μ'' c * (MvPolynomial.X i₀ ^ 2 - MvPolynomial.X i₀) := by
            have h1 : ∀ i : Fin N, B' i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) =
                B i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) +
                (if i = i₀ then MvPolynomial.monomial μ'' c *
                  (MvPolynomial.X i₀ ^ 2 - MvPolynomial.X i₀) else 0) := fun i => by
              dsimp only [B']
              by_cases hi : i = i₀
              · subst hi; simp [add_mul]
              · simp [hi]
            simp_rw [h1, Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_eq_single i₀]
            · simp
            · intro i _ hne; simp [hne]
            · intro hm; exact absurd (Finset.mem_univ i₀) hm
          rw [hstep_eq, hMeq, hsum_diff]; ring

/-- Degree-preserving multilinearization modulo the Boolean ideal `⟨X_i^2 - X_i⟩`. -/
theorem multilinear_reduce_boolIdeal {F : Type} [Field F] {N : Nat} (D : Nat)
    (P : MvPolynomial (Fin N) F) (hdeg : P.totalDegree ≤ D) :
    ∃ (M : MvPolynomial (Fin N) F) (B : Fin N → MvPolynomial (Fin N) F),
      (∀ ν ∈ M.support, ∀ i, ν i ≤ 1) ∧
      (∀ i, B i = 0 ∨ (B i).totalDegree + 2 ≤ D) ∧
      P = M + ∑ i : Fin N, B i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) := by
  classical
  have hgen : ∀ (s : Finset (Fin N →₀ Nat)),
      (∀ μ ∈ s, μ.sum (fun _ e => e) ≤ D) →
      ∃ (M : MvPolynomial (Fin N) F) (B : Fin N → MvPolynomial (Fin N) F),
        (∀ ν ∈ M.support, ∀ i, ν i ≤ 1) ∧
        (∀ i, B i = 0 ∨ (B i).totalDegree + 2 ≤ D) ∧
        (∑ μ ∈ s, MvPolynomial.monomial μ (P.coeff μ)) =
          M + ∑ i : Fin N, B i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro _; exact ⟨0, fun _ => 0, by simp, fun _ => Or.inl rfl, by simp⟩
    | insert μ s hμs ih =>
        intro hsdeg
        obtain ⟨M₁, B₁, hM₁, hB₁, hEq₁⟩ := multilinear_reduce_monomial D (μ.sum fun _ e => e - 1)
          μ (P.coeff μ) rfl (hsdeg μ (Finset.mem_insert_self μ s))
        obtain ⟨M₂, B₂, hM₂, hB₂, hEq₂⟩ := ih (fun ν hν => hsdeg ν (Finset.mem_insert_of_mem hν))
        refine ⟨M₁ + M₂, fun i => B₁ i + B₂ i, ?_, ?_, ?_⟩
        · intro ν hν i
          rcases Finset.mem_union.mp (MvPolynomial.support_add hν) with h1 | h2
          · exact hM₁ ν h1 i
          · exact hM₂ ν h2 i
        · intro i
          dsimp only
          rcases hB₁ i with h1 | h1 <;> rcases hB₂ i with h2 | h2
          · left; rw [h1, h2, add_zero]
          · right; rw [h1, zero_add]; exact h2
          · right; rw [h2, add_zero]; exact h1
          · right; have hadd := MvPolynomial.totalDegree_add (B₁ i) (B₂ i); omega
        · rw [Finset.sum_insert hμs, hEq₁, hEq₂]
          simp_rw [add_mul, Finset.sum_add_distrib]; ring
  rw [MvPolynomial.as_sum P]
  exact hgen P.support fun μ hμ =>
    le_trans (Finset.le_sup (f := fun s : Fin N →₀ Nat => s.sum fun _ e => e) hμ) hdeg

/-- Any multilinear polynomial over a field `F` vanishing on all `{0, 1}^N` is identically `0`. -/
theorem multilinear_eq_zero_of_eval_bool_eq_zero {F : Type} [Field F] {N : Nat}
    (M : MvPolynomial (Fin N) F) (hml : ∀ ν ∈ M.support, ∀ i, ν i ≤ 1)
    (heval : ∀ z : Fin N → Bool, MvPolynomial.eval (boolAssign F z) M = 0) :
    M = 0 := by
  classical
  by_contra hne
  have hsupp_ne : M.support.Nonempty := MvPolynomial.support_nonempty.mpr hne
  obtain ⟨μ, hμ, hmin⟩ := Finset.exists_min_image M.support (fun ν => ν.support.card) hsupp_ne
  let z : Fin N → Bool := fun i => decide (i ∈ μ.support)
  have hz0 := heval z
  rw [MvPolynomial.as_sum M, map_sum] at hz0
  simp_rw [eval_monomial_boolAssign] at hz0
  have hsingle : (∑ ν ∈ M.support, M.coeff ν * boolMonomial ν.support z) = M.coeff μ := by
    rw [Finset.sum_eq_single μ]
    · have h1 : boolMonomial (F := F) μ.support z = 1 :=
        Finset.prod_eq_one fun i hi => by dsimp only [z]; simp [hi]
      rw [h1, mul_one]
    · intro ν hν hνne
      have hnsub : ¬ ν.support ⊆ μ.support := by
        intro hsub
        have hle := hmin ν hν
        have hcard_eq : ν.support.card = μ.support.card :=
          le_antisymm (Finset.card_le_card hsub) hle
        have hsup_eq : ν.support = μ.support := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
        apply hνne
        ext i
        by_cases hi : i ∈ μ.support
        · have hi' : i ∈ ν.support := hsup_eq.symm ▸ hi
          have h1 : 1 ≤ μ i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
          have h2 : 1 ≤ ν i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi')
          have h3 := hml μ hμ i
          have h4 := hml ν hν i
          omega
        · have hi' : i ∉ ν.support := fun h => hi (hsup_eq ▸ h)
          rw [Finsupp.notMem_support_iff.mp hi, Finsupp.notMem_support_iff.mp hi']
      obtain ⟨i, hiν, hiμ⟩ := Finset.not_subset.mp hnsub
      have h0 : boolMonomial (F := F) ν.support z = 0 :=
        Finset.prod_eq_zero hiν (by dsimp only [z]; simp [hiμ])
      rw [h0, mul_zero]
    · intro hnm; exact absurd hμ hnm
  rw [hsingle] at hz0
  exact (MvPolynomial.mem_support_iff.mp hμ) hz0

/-- **Reverse Bridge (`nsRefutation_to_algNS`):**
Every multilinear `NSRefutation F (cnfToLocalCSP cnf) d` on a width-`≤ w` CNF yields an
`AlgNSRefutation F (cnf.map (clausePoly F))` of degree `≤ d + w`. -/
theorem nsRefutation_to_algNS {F : Type} [Field F] {N d w : Nat} {cnf : CNF N}
    (hw : ∀ c ∈ cnf, c.length ≤ w)
    (hNS : NSRefutation F (cnfToLocalCSP cnf) d) :
    ∃ π : AlgNSRefutation F (cnf.map (clausePoly F)), π.deg ≤ d + w := by
  classical
  obtain ⟨p, hsum, hdeg⟩ := hNS
  let Φ := cnfToLocalCSP cnf
  -- For each clause `j`, build `Q j : MvPolynomial (Fin N) F` of degree `≤ d` such that
  -- `Q j * clausePoly F (cnf.get j)` agrees with `p j * violInd Φ j` on all of `{0, 1}^N`.
  have hexQ : ∀ j : Fin cnf.length,
      ∃ Q : MvPolynomial (Fin N) F,
        polyDeg Q ≤ d ∧
        ∀ z : Fin N → Bool,
          MvPolynomial.eval (boolAssign F z) (Q * clausePoly F (cnf.get j)) =
            p j z * violInd Φ j z := by
    intro j
    by_cases hsat : ∀ z : Fin N → Bool, (cnf.get j).eval z = true
    · refine ⟨0, by simp [polyDeg], fun z => ?_⟩
      have hnv : ¬ Φ.Violates z j := fun hv => by
        have hf := (cnfToLocalCSP_violates_iff cnf z j).mp hv
        rw [hsat z] at hf; cases hf
      simp [violInd, hnv]
    · push Not at hsat
      obtain ⟨z₀, hz₀⟩ := hsat
      have hz₀f : (cnf.get j).eval z₀ = false := Bool.eq_false_iff.mpr hz₀
      obtain ⟨S, hSdeg, coef, hrep⟩ := hdeg j
      let G : MvPolynomial (Fin N) F :=
        ∑ T ∈ S, MvPolynomial.C (coef T) * ∏ i ∈ T, MvPolynomial.X i
      have hGdeg : polyDeg G ≤ d := by
        refine le_trans (polyDeg_sum_le S _) (Finset.sup_le fun T hT => ?_)
        change (MvPolynomial.C (coef T) * ∏ i ∈ T, MvPolynomial.X i).totalDegree ≤ d
        refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        have hprod : ∀ U : Finset (Fin N),
            (∏ i ∈ U, (MvPolynomial.X i : MvPolynomial (Fin N) F)).totalDegree ≤ U.card := by
          intro U
          induction U using Finset.induction_on with
          | empty => simp
          | insert a t hat ih =>
              rw [Finset.prod_insert hat, Finset.card_insert_of_notMem hat]
              have hm := MvPolynomial.totalDegree_mul (MvPolynomial.X a : MvPolynomial (Fin N) F)
                (∏ i ∈ t, (MvPolynomial.X i : MvPolynomial (Fin N) F))
              have hx : (MvPolynomial.X a : MvPolynomial (Fin N) F).totalDegree ≤ 1 := by
                rw [MvPolynomial.totalDegree_X]
              have hadd := Nat.add_le_add hx ih
              rw [Nat.add_comm 1 t.card] at hadd
              exact le_trans hm hadd
        exact le_trans (hprod T) (hSdeg T hT)
      let sub : Fin N → MvPolynomial (Fin N) F := fun i =>
        if i ∈ Φ.scope j then MvPolynomial.C (boolAssign F z₀ i) else MvPolynomial.X i
      let Q : MvPolynomial (Fin N) F := MvPolynomial.bind₁ sub G
      have hQdeg : polyDeg Q ≤ d := by
        have hsub1 : (Finset.univ.sup fun i : Fin N => polyDeg (sub i)) ≤ 1 := by
          refine Finset.sup_le fun i _ => ?_
          dsimp only [sub]
          split_ifs
          · simp [polyDeg]
          · simp [polyDeg, MvPolynomial.totalDegree_X]
        calc polyDeg Q ≤ polyDeg G * (Finset.univ.sup fun i : Fin N => polyDeg (sub i)) :=
              polyDeg_bind₁_le sub G
          _ ≤ d * 1 := Nat.mul_le_mul hGdeg hsub1
          _ = d := Nat.mul_one d
      refine ⟨Q, hQdeg, fun z => ?_⟩
      rw [map_mul, eval_clausePoly]
      cases hcz : (cnf.get j).eval z with
      | true =>
          have hnv : ¬ Φ.Violates z j := fun hv => by
            have hf := (cnfToLocalCSP_violates_iff cnf z j).mp hv
            rw [hcz] at hf; cases hf
          simp [violInd, hnv]
      | false =>
          have hv : Φ.Violates z j := (cnfToLocalCSP_violates_iff cnf z j).mpr hcz
          have hv₀ : Φ.Violates z₀ j := (cnfToLocalCSP_violates_iff cnf z₀ j).mpr hz₀f
          -- `z` and `z₀` agree on `Φ.scope j` because `badPatterns` has card `≤ 1`.
          have huniq := Finset.card_le_one.mp (cnfToLocalCSP_badPatterns_card_le_one cnf j)
            (Φ.restrict j z) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
            (Φ.restrict j z₀) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀⟩)
          have hsub_ev : (fun i => MvPolynomial.eval (boolAssign F z) (sub i)) = boolAssign F z := by
            funext i
            dsimp only [sub]
            by_cases hi : i ∈ Φ.scope j
            · simp only [hi, ↓reduceIte, MvPolynomial.eval_C]
              have hzi : z i = z₀ i := congrFun huniq ⟨i, hi⟩
              dsimp only [boolAssign]; rw [hzi]
            · simp only [hi, ↓reduceIte, MvPolynomial.eval_X]
          have hQev : MvPolynomial.eval (boolAssign F z) Q = MvPolynomial.eval (boolAssign F z) G := by
            dsimp only [Q, G]
            simp only [map_sum, map_mul, map_prod, MvPolynomial.bind₁_C_right,
              MvPolynomial.bind₁_X_right, MvPolynomial.eval_C, MvPolynomial.eval_X]
            refine Finset.sum_congr rfl fun T _ => ?_
            congr 1
            refine Finset.prod_congr rfl fun i _ => congrFun hsub_ev i
          have hGev : MvPolynomial.eval (boolAssign F z) G = p j z * violInd Φ j z := by
            have hzrep := hrep z
            dsimp only at hzrep
            rw [hzrep]
            dsimp only [G]
            rw [map_sum]
            refine Finset.sum_congr rfl fun T _ => ?_
            rw [map_mul, MvPolynomial.eval_C, map_prod]
            congr 1
            refine Finset.prod_congr rfl fun i _ => by simp [MvPolynomial.eval_X, boolAssign]
          simp [hQev, hGev]
  let Q : Fin cnf.length → MvPolynomial (Fin N) F := fun j => Classical.choose (hexQ j)
  have hQdeg : ∀ j, polyDeg (Q j) ≤ d := fun j => (Classical.choose_spec (hexQ j)).1
  have hQev : ∀ j z, MvPolynomial.eval (boolAssign F z) (Q j * clausePoly F (cnf.get j)) =
      p j z * violInd Φ j z := fun j => (Classical.choose_spec (hexQ j)).2
  let Rem : MvPolynomial (Fin N) F := 1 - ∑ j : Fin cnf.length, Q j * clausePoly F (cnf.get j)
  have hRem_deg : Rem.totalDegree ≤ d + w := by
    have hsum_deg : (∑ j : Fin cnf.length, Q j * clausePoly F (cnf.get j)).totalDegree ≤ d + w := by
      refine le_trans (polyDeg_sum_le Finset.univ _) (Finset.sup_le fun j _ => ?_)
      change (Q j * clausePoly F (cnf.get j)).totalDegree ≤ d + w
      have h1 := MvPolynomial.totalDegree_mul (Q j) (clausePoly F (cnf.get j))
      have h2 := hQdeg j
      have h3 := le_trans (polyDeg_clausePoly_le F (cnf.get j)) (hw _ (List.get_mem cnf j))
      dsimp only [polyDeg] at h2 h3
      omega
    dsimp only [Rem]
    rw [sub_eq_add_neg]
    refine le_trans (MvPolynomial.totalDegree_add 1 _) ?_
    rw [MvPolynomial.totalDegree_one, MvPolynomial.totalDegree_neg]
    omega
  obtain ⟨M, B, hMml, hBdeg, hRem_eq⟩ := multilinear_reduce_boolIdeal (d + w) Rem hRem_deg
  have hMeval0 : ∀ z : Fin N → Bool, MvPolynomial.eval (boolAssign F z) M = 0 := by
    intro z
    have h1 := congrArg (MvPolynomial.eval (boolAssign F z)) hRem_eq
    have hRem0 : MvPolynomial.eval (boolAssign F z) Rem = 0 := by
      dsimp only [Rem]
      rw [map_sub, map_one, map_sum]
      simp_rw [hQev]
      rw [hsum z, sub_self]
    have hB0 : MvPolynomial.eval (boolAssign F z)
        (∑ i : Fin N, B i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun i _ => by rw [map_mul, eval_boolAxiom, mul_zero]
    rw [hRem0, map_add, hB0, add_zero] at h1
    exact h1.symm
  have hM0 : M = 0 := multilinear_eq_zero_of_eval_bool_eq_zero M hMml hMeval0
  rw [hM0, zero_add] at hRem_eq
  let clPolys : List (MvPolynomial (Fin N) F) := cnf.map (clausePoly F)
  let axList : List (MvPolynomial (Fin N) F) := (List.finRange cnf.length).map Q
  have hlen : clPolys.length = cnf.length := List.length_map _
  have haxLen : axList.length = clPolys.length := by simp [axList, hlen]
  let π : AlgNSRefutation F (cnf.map (clausePoly F)) :=
    { axPolys := axList
      axLen := haxLen
      boolPolys := B
      sum_eq_one := by
        have hsum_eq :
            (∑ j : Fin clPolys.length,
              (axList[j.val]'(by rw [haxLen]; exact j.isLt)) * clPolys[j.val]) =
            ∑ j : Fin cnf.length, Q j * clausePoly F (cnf.get j) := by
          rw [← Equiv.sum_comp (finCongr hlen.symm)]
          refine Finset.sum_congr rfl fun j _ => by simp [axList, clPolys, List.get_eq_getElem]
        change (∑ j : Fin clPolys.length,
            (axList[j.val]'(by rw [haxLen]; exact j.isLt)) * clPolys[j.val]) +
            (∑ i : Fin N, B i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) = 1
        rw [hsum_eq, ← hRem_eq]
        dsimp only [Rem]; ring }
  refine ⟨π, ?_⟩
  dsimp only [AlgNSRefutation.deg, π]
  refine max_le (Finset.sup_le fun j _ => ?_) (Finset.sup_le fun i _ => ?_)
  · split_ifs
    · exact Nat.zero_le _
    · have hjlt : j.val < cnf.length := hlen ▸ j.isLt
      let j₀ : Fin cnf.length := ⟨j.val, hjlt⟩
      have hQeq : axList[j.val]'(by simp [axList]; exact hjlt) = Q j₀ := by
        simp [axList, j₀]
      have hceq : clPolys[j.val]'(Nat.lt_of_lt_of_eq hjlt hlen.symm) =
          clausePoly F (cnf.get j₀) := by
        simp [clPolys, j₀, List.get_eq_getElem]
      change polyDeg (axList[j.val]'(by rw [haxLen]; exact j.isLt)) +
        polyDeg (clPolys[j.val]'(Nat.lt_of_lt_of_eq hjlt hlen.symm)) ≤ d + w
      rw [hQeq, hceq]
      exact Nat.add_le_add (hQdeg j₀)
        (le_trans (polyDeg_clausePoly_le F (cnf.get j₀)) (hw _ (List.get_mem cnf j₀)))
  · split_ifs with h0
    · exact Nat.zero_le _
    · exact (hBdeg i).resolve_left h0

/-! ## Section 2: Unconditional `¬ NSRefutation → AlgebraicGapWitness` & Lifting -/

/-- Boolean indicator assignment `i ↦ decide (i ∈ S)` of a subset `S : Finset (Fin N)`. -/
def indVec {N : Nat} (S : Finset (Fin N)) : Fin N → Bool :=
  fun i => decide (i ∈ S)

/-- Möbius coefficient of `boolMonomial T` in a Boolean-cube function `h : (Fin N → Bool) → F`. -/
def mobiusCoef {F : Type} [Field F] {N : Nat} (h : (Fin N → Bool) → F) (T : Finset (Fin N)) : F :=
  ∑ S ∈ T.powerset, (-1 : F) ^ (T.card - S.card) * h (indVec S)

private theorem sum_powerset_neg_one_pow {F : Type} [Field F] {N : Nat} (D : Finset (Fin N)) :
    (∑ R ∈ D.powerset, (-1 : F) ^ R.card) = if D = ∅ then 1 else 0 := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.powerset_insert, Finset.sum_union]
      · have himg : (∑ R ∈ s.powerset.image (insert a), (-1 : F) ^ R.card) =
            -(∑ R ∈ s.powerset, (-1 : F) ^ R.card) := by
          rw [Finset.sum_image]
          · rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun R hR => ?_
            have haR : a ∉ R := fun h => ha (Finset.mem_powerset.mp hR h)
            rw [Finset.card_insert_of_notMem haR, pow_succ]; ring
          · intro R₁ hR₁ R₂ hR₂ heq
            have ha₁ : a ∉ R₁ := fun h => ha (Finset.mem_powerset.mp hR₁ h)
            have ha₂ : a ∉ R₂ := fun h => ha (Finset.mem_powerset.mp hR₂ h)
            have := congrArg (fun t => Finset.erase t a) heq
            simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
        rw [himg, add_neg_cancel]; simp [Finset.insert_ne_empty]
      · rw [Finset.disjoint_left]
        intro R hR1 hR2
        obtain ⟨R', _, rfl⟩ := Finset.mem_image.mp hR2
        exact ha (Finset.mem_powerset.mp hR1 (Finset.mem_insert_self a R'))

/-- **Boolean-Cube Möbius Inversion (`mobius_inversion`):**
Every function `h : (Fin N → Bool) → F` over ANY field `F` (including `char 2`) expands uniquely
in the multilinear basis `boolMonomial T` with coefficients `mobiusCoef h T`. -/
theorem mobius_inversion {F : Type} [Field F] {N : Nat} (h : (Fin N → Bool) → F)
    (z : Fin N → Bool) :
    h z = ∑ T : Finset (Fin N), mobiusCoef h T * boolMonomial T z := by
  classical
  let Z : Finset (Fin N) := Finset.univ.filter fun i => z i = true
  have hbm : ∀ T : Finset (Fin N), boolMonomial (F := F) T z = if T ⊆ Z then 1 else 0 := fun T => by
    unfold boolMonomial
    by_cases hsub : T ⊆ Z
    · simp only [hsub, ↓reduceIte]
      exact Finset.prod_eq_one fun i hi => by
        have hzi := (Finset.mem_filter.mp (hsub hi)).2; simp [hzi]
    · simp only [hsub, ↓reduceIte]
      obtain ⟨i, hiT, hiZ⟩ := Finset.not_subset.mp hsub
      have hzi : z i = false := by
        cases h : z i
        · rfl
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩) hiZ
      exact Finset.prod_eq_zero hiT (by simp [hzi])
  have hz_eq : indVec Z = z := by
    funext i; dsimp only [indVec, Z]; cases h : z i <;> simp [h]
  simp_rw [hbm, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  have hfilt : (Finset.univ.filter fun T : Finset (Fin N) => T ⊆ Z) = Z.powerset := by
    ext T; simp
  rw [hfilt]
  dsimp only [mobiusCoef]
  have hswap : (∑ T ∈ Z.powerset, ∑ S ∈ T.powerset, (-1 : F) ^ (T.card - S.card) * h (indVec S)) =
      ∑ S ∈ Z.powerset, h (indVec S) *
        ∑ T ∈ Z.powerset.filter (fun T => S ⊆ T), (-1 : F) ^ (T.card - S.card) := by
    calc (∑ T ∈ Z.powerset, ∑ S ∈ T.powerset, (-1 : F) ^ (T.card - S.card) * h (indVec S))
        = ∑ T ∈ Z.powerset, ∑ S ∈ Z.powerset,
            if S ⊆ T then (-1 : F) ^ (T.card - S.card) * h (indVec S) else 0 := by
          refine Finset.sum_congr rfl fun T hT => ?_
          rw [← Finset.sum_filter]
          congr 1; ext S
          simp only [Finset.mem_powerset, Finset.mem_filter]
          exact ⟨fun hST => ⟨hST.trans (Finset.mem_powerset.mp hT), hST⟩, fun h => h.2⟩
      _ = ∑ S ∈ Z.powerset, ∑ T ∈ Z.powerset,
            if S ⊆ T then (-1 : F) ^ (T.card - S.card) * h (indVec S) else 0 := Finset.sum_comm
      _ = ∑ S ∈ Z.powerset, h (indVec S) *
            ∑ T ∈ Z.powerset.filter (fun T => S ⊆ T), (-1 : F) ^ (T.card - S.card) := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [← Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun T _ => mul_comm _ _
  rw [hswap]
  have hinner : ∀ S ∈ Z.powerset,
      (∑ T ∈ Z.powerset.filter (fun T => S ⊆ T), (-1 : F) ^ (T.card - S.card)) =
      if S = Z then 1 else 0 := by
    intro S hSZ
    have hSsub : S ⊆ Z := Finset.mem_powerset.mp hSZ
    have hbij : (∑ T ∈ Z.powerset.filter (fun T => S ⊆ T), (-1 : F) ^ (T.card - S.card)) =
        ∑ R ∈ (Z \ S).powerset, (-1 : F) ^ R.card := by
      refine Finset.sum_bij (fun T _ => T \ S) ?_ ?_ ?_ ?_
      · intro T hT
        rw [Finset.mem_powerset]
        exact Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) subset_rfl
      · intro T₁ hT₁ T₂ hT₂ heq
        have h1 : S ⊆ T₁ := (Finset.mem_filter.mp hT₁).2
        have h2 : S ⊆ T₂ := (Finset.mem_filter.mp hT₂).2
        rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, heq]
      · intro R hR
        have hRsub : R ⊆ Z \ S := Finset.mem_powerset.mp hR
        refine ⟨S ∪ R, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.union_subset hSsub (hRsub.trans Finset.sdiff_subset)), Finset.subset_union_left⟩, ?_⟩
        ext i
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hiS | hiR, hniS⟩
          · exact absurd hiS hniS
          · exact hiR
        · intro hiR
          exact ⟨Or.inr hiR, (Finset.mem_sdiff.mp (hRsub hiR)).2⟩
      · intro T hT
        have hST : S ⊆ T := (Finset.mem_filter.mp hT).2
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hST]
    rw [hbij, sum_powerset_neg_one_pow]
    by_cases hEq : S = Z
    · subst hEq; simp
    · have hne : Z \ S ≠ ∅ := by
        intro hemp
        exact hEq (Finset.Subset.antisymm hSsub (Finset.sdiff_eq_empty_iff_subset.mp hemp))
      simp [hEq, hne]
  rw [Finset.sum_congr rfl fun S hS => by rw [hinner S hS]]
  rw [Finset.sum_eq_single Z]
  · simp [hz_eq]
  · intro S _ hne; simp [hne]
  · intro hnm; exact absurd (Finset.mem_powerset.mpr subset_rfl) hnm

/-- Every unsatisfiable `LocalCSP N C` admits a trivial `NSRefutation` of degree `N`. -/
theorem nsRefutation_of_unsat_topDeg {F : Type} [Field F] {N : Nat} {C : Type} [Fintype C]
    {Φ : LocalCSP N C} (hU : Φ.Unsat) :
    NSRefutation F Φ N := by
  classical
  let pick (z : Fin N → Bool) : C := Classical.choose (hU z)
  have hpick : ∀ z, Φ.Violates z (pick z) := fun z => Classical.choose_spec (hU z)
  refine ⟨fun c z => if c = pick z then 1 else 0, fun z => ?_, fun c => ?_⟩
  · rw [Finset.sum_eq_single (pick z)]
    · simp [violInd, hpick z]
    · intro c _ hne; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ (pick z)) hm
  · refine ⟨Finset.univ, fun T _ => le_trans (Finset.card_le_univ T) (by simp),
      ⟨mobiusCoef (fun z => (if c = pick z then (1 : F) else 0) * violInd Φ c z),
       fun z => mobius_inversion (fun z => (if c = pick z then (1 : F) else 0) * violInd Φ c z) z⟩⟩

/-- Finite-dimensional linear duality over any field `F`: if `v₀ ∉ W` for a submodule `W` of
`(Fin N → Bool) → F`, there exists `ψ : (Fin N → Bool) → F` with `∑ z, ψ z * v₀ z = 1` and
`∀ w ∈ W, ∑ z, ψ z * w z = 0`. -/
private theorem exists_orth_functional_of_not_mem {F : Type} [Field F] {N : Nat}
    (W : Submodule F ((Fin N → Bool) → F)) (v₀ : (Fin N → Bool) → F) (hv₀ : v₀ ∉ W) :
    ∃ ψ : (Fin N → Bool) → F,
      (∑ z : Fin N → Bool, ψ z * v₀ z) = 1 ∧
      ∀ w ∈ W, (∑ z : Fin N → Bool, ψ z * w z) = 0 := by
  classical
  let E := (Fin N → Bool) → F
  obtain ⟨V, hWV⟩ := Submodule.exists_isCompl W
  let eWV : (W × V) ≃ₗ[F] E := Submodule.prodEquivOfIsCompl W V hWV
  let πV : E →ₗ[F] V := (LinearMap.snd F W V).comp eWV.symm.toLinearMap
  have hπV_W : ∀ w ∈ W, πV w = 0 := by
    intro w hw
    have heq : eWV (⟨w, hw⟩, 0) = w := by
      change (w : E) + (0 : E) = w; rw [add_zero]
    have hsym : eWV.symm w = (⟨w, hw⟩, 0) := by
      apply eWV.injective; rw [eWV.apply_symm_apply, heq]
    simp [πV, hsym]
  let u₀ : V := πV v₀
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    have hdecomp := eWV.apply_symm_apply v₀
    have hsnd : (eWV.symm v₀).2 = 0 := h0
    have hv_eq : ((eWV.symm v₀).1 : E) + ((eWV.symm v₀).2 : E) = v₀ := hdecomp
    rw [hsnd, Submodule.coe_zero, add_zero] at hv_eq
    exact hv₀ (hv_eq ▸ (eWV.symm v₀).1.property)
  let L : Submodule F V := Submodule.span F ({u₀} : Set V)
  obtain ⟨V', hLV'⟩ := Submodule.exists_isCompl L
  let eLV' : (L × V') ≃ₗ[F] V := Submodule.prodEquivOfIsCompl L V' hLV'
  let πL : V →ₗ[F] L := (LinearMap.fst F L V').comp eLV'.symm.toLinearMap
  have hu₀L : u₀ ∈ L := Submodule.subset_span (Set.mem_singleton u₀)
  have hπL_u₀ : πL u₀ = ⟨u₀, hu₀L⟩ := by
    have heq : eLV' (⟨u₀, hu₀L⟩, 0) = u₀ := by
      change (u₀ : V) + (0 : V) = u₀; rw [add_zero]
    have hsym : eLV'.symm u₀ = (⟨u₀, hu₀L⟩, 0) := by
      apply eLV'.injective; rw [eLV'.apply_symm_apply, heq]
    simp [πL, hsym]
  have hli : LinearIndependent F (fun _ : Unit => u₀) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg _
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at hg
    exact (smul_eq_zero.mp hg).resolve_right hu₀_ne
  have hspan_eq : Submodule.span F (Set.range (fun _ : Unit => u₀)) = L := by
    congr 1; ext v; simp
  let bL : Module.Basis Unit F L :=
    (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hspan_eq)
  let φL : L →ₗ[F] F := bL.constr F (fun _ => (1 : F))
  have hφL_u₀ : φL ⟨u₀, hu₀L⟩ = 1 := by
    have hb : bL () = ⟨u₀, hu₀L⟩ := by
      apply Subtype.ext
      change ((Module.Basis.span hli) () : V) = u₀
      exact congrArg Subtype.val (Module.Basis.span_apply hli ())
    rw [← hb]
    simp [φL]
  let φ : E →ₗ[F] F := φL.comp (πL.comp πV)
  let ψ : (Fin N → Bool) → F := fun z => φ (Pi.single z 1)
  have hφ_eq : ∀ g : E, φ g = ∑ z : Fin N → Bool, ψ z * g z := by
    intro g
    have hg : g = ∑ z : Fin N → Bool, g z • Pi.single z (1 : F) := by
      funext z'; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hg]
    rw [map_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  refine ⟨ψ, ?_, fun w hw => ?_⟩
  · rw [← hφ_eq v₀]
    change φL (πL u₀) = 1
    rw [hπL_u₀, hφL_u₀]
  · rw [← hφ_eq w]
    change φL (πL (πV w)) = 0
    rw [hπV_W w hw, map_zero, map_zero]

/-- **Unconditional `¬ NSRefutation → AlgebraicGapWitness` Theorem
(`algebraicGapWitness_of_not_nsRefutation`):**
Over EVERY field `F` (arbitrary characteristic, including `char 2`) and for ANY `LocalCSP N C`,
if `Φ` has no degree-`d` Nullstellensatz refutation over `F`, then `Φ` unconditionally admits an
`AlgebraicGapWitness F Φ N (N - (d + 1)) (2 ^ N)` (closing the `NSGapStep` gap of
`PNP.StronglyExpMonotoneSpanAtlas`). -/
theorem algebraicGapWitness_of_not_nsRefutation {F : Type} [Field F] {N d : Nat}
    {C : Type} [Fintype C] (Φ : LocalCSP N C) (hno : ¬ NSRefutation F Φ d) :
    Nonempty (AlgebraicGapWitness F Φ N (N - (d + 1)) (2 ^ N)) := by
  classical
  -- Submodule of degree-`≤ d` constraint multiples `W_c` and their sum `W = ⨆ c, W_c`.
  let Wc (c : C) : Submodule F ((Fin N → Bool) → F) :=
    { carrier := {g | HasDegLE g d ∧ ∀ z, ¬ Φ.Violates z c → g z = 0}
      zero_mem' := ⟨hasDegLE_zero d, fun _ _ => rfl⟩
      add_mem' := fun {f g} hf hg =>
        ⟨hf.1.add hg.1, fun z hz => by simp [hf.2 z hz, hg.2 z hz]⟩
      smul_mem' := fun a {g} hg => by
        refine ⟨?_, fun z hz => by simp [hg.2 z hz]⟩
        obtain ⟨S, hS, cf, hcf⟩ := hg.1
        exact ⟨S, hS, fun T => a * cf T, fun z => by
          simp only [Pi.smul_apply, smul_eq_mul, hcf z, Finset.mul_sum, mul_assoc]⟩ }
  let W : Submodule F ((Fin N → Bool) → F) := ⨆ c : C, Wc c
  have h1_not_mem : (fun _ : Fin N → Bool => (1 : F)) ∉ W := by
    intro hmem
    -- Express membership in `⨆ c : C, Wc c` as a finite sum `∑ c, g c` with `g c ∈ Wc c`.
    have hsup_eq : W = Finset.univ.sup Wc := by
      dsimp only [W]; rw [Finset.sup_eq_iSup]; simp
    have hsum_mem : ∀ (s : Finset C) (v : (Fin N → Bool) → F), v ∈ s.sup Wc →
        ∃ g : C → (Fin N → Bool) → F, (∀ c, g c ∈ Wc c) ∧ v = ∑ c ∈ s, g c := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          intro v hv
          have hv0 : v = 0 := by simpa using hv
          exact ⟨fun _ => 0, fun c => (Wc c).zero_mem, by simp [hv0]⟩
      | insert a s has ih =>
          intro v hv
          rw [Finset.sup_insert] at hv
          obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hv
          obtain ⟨g, hg, hu₂eq⟩ := ih u₂ hu₂
          refine ⟨fun c => if c = a then u₁ else g c, fun c => ?_, ?_⟩
          · dsimp only
            split_ifs with hca
            · subst hca; exact hu₁
            · exact hg c
          · rw [Finset.sum_insert has, hu₂eq]; simp only [↓reduceIte]
            congr 1
            refine Finset.sum_congr rfl fun c hc => ?_
            have hne : c ≠ a := fun h => has (h ▸ hc)
            simp [hne]
    rw [hsup_eq] at hmem
    obtain ⟨g, hg, h1eq⟩ := hsum_mem Finset.univ _ hmem
    apply hno
    refine ⟨g, fun z => ?_, fun c => ?_⟩
    · have hz := congrFun h1eq z
      rw [Finset.sum_apply] at hz
      rw [hz]
      refine Finset.sum_congr rfl fun c _ => ?_
      dsimp only [violInd]
      by_cases hv : Φ.Violates z c
      · simp [hv]
      · simp [hv, (hg c).2 z hv]
    · have heq : (fun z => g c z * violInd Φ c z) = g c := by
        funext z; dsimp only [violInd]
        by_cases hv : Φ.Violates z c
        · simp [hv]
        · simp [hv, (hg c).2 z hv]
      rw [heq]; exact (hg c).1
  obtain ⟨ψ, hψ1, hψW⟩ := exists_orth_functional_of_not_mem W (fun _ => 1) h1_not_mem
  have hψ_sum1 : (∑ z : Fin N → Bool, ψ z) = 1 := by simpa using hψ1
  have hψ_orth : ∀ (c : C) (g : (Fin N → Bool) → F),
      HasDegLE g d → (∀ z, ¬ Φ.Violates z c → g z = 0) →
      (∑ z : Fin N → Bool, ψ z * g z) = 0 := fun c g hd hsupp =>
    hψW g (Submodule.mem_iSup_of_mem c ⟨hd, hsupp⟩)
  -- Sign-twisted function `h z := (-1)^{#false(z)} * ψ z`.
  let falseCnt (z : Fin N → Bool) : Nat := (Finset.univ.filter fun i : Fin N => z i = false).card
  let h : (Fin N → Bool) → F := fun z => (-1 : F) ^ falseCnt z * ψ z
  have hfalseCnt_ind : ∀ S : Finset (Fin N), falseCnt (indVec S) = N - S.card := by
    intro S
    have hfilt : (Finset.univ.filter fun i : Fin N => indVec S i = false) = Finset.univ \ S := by
      ext i; simp [indVec]
    dsimp only [falseCnt]
    rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have htop_coef : mobiusCoef h Finset.univ = 1 := by
    dsimp only [mobiusCoef, h]
    have hpow : ∀ S ∈ (Finset.univ : Finset (Fin N)).powerset,
        (-1 : F) ^ ((Finset.univ : Finset (Fin N)).card - S.card) *
          ((-1 : F) ^ falseCnt (indVec S) * ψ (indVec S)) = ψ (indVec S) := by
      intro S _
      rw [hfalseCnt_ind S, Finset.card_univ, Fintype.card_fin, ← mul_assoc, ← pow_add,
        show (N - S.card) + (N - S.card) = 2 * (N - S.card) by ring, pow_mul]
      norm_num
    rw [Finset.sum_congr rfl hpow]
    let eInd : Finset (Fin N) ≃ (Fin N → Bool) :=
      { toFun := indVec
        invFun := fun z => Finset.univ.filter fun i => z i = true
        left_inv := fun S => by ext i; simp [indVec]
        right_inv := fun z => by funext i; dsimp only [indVec]; cases hzi : z i <;> simp [hzi] }
    have hall : (Finset.univ : Finset (Fin N)).powerset = Finset.univ := by ext S; simp
    rw [hall]
    exact (Equiv.sum_comp eInd ψ).trans hψ_sum1
  -- Key vanishing lemma for restricted Möbius coefficients of `h' z := h (override Φ c β z)`.
  have hrestrict_zero : ∀ (c : C) (β : Φ.scope c → Bool), β ∈ badPatterns Φ c →
      ∀ T : Finset (Fin N), ¬ (T.card ≤ N - (d + 1)) →
      mobiusCoef (fun z => h (override Φ c β z)) T = 0 := by
    intro c β hβ T hTgt
    have hNsub : N - T.card ≤ d := by omega
    by_cases hdisj : Disjoint T (Φ.scope c)
    · -- Disjoint case: `mobiusCoef` equals `± ∑ z, ψ z * g z` with `HasDegLE g d` supported on `Violates · c`.
      let U : Finset (Fin N) := Finset.univ \ (Φ.scope c ∪ T)
      let βFalse : Nat := (Finset.univ.filter fun i : Φ.scope c => β i = false).card
      have hcard_union : (Φ.scope c ∪ T).card = (Φ.scope c).card + T.card :=
        Finset.card_union_of_disjoint hdisj.symm
      have hU_card : (Φ.scope c).card + U.card = N - T.card := by
        have h1 : U.card = N - (Φ.scope c ∪ T).card := by
          dsimp only [U]
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        have hle : (Φ.scope c).card + T.card ≤ N := by
          rw [← hcard_union]
          exact le_trans (Finset.card_le_univ _) (by simp)
        omega
      have hfc_ov : ∀ S ∈ T.powerset,
          falseCnt (override Φ c β (indVec S)) = βFalse + (T.card - S.card) + U.card := by
        intro S hS
        have hST : S ⊆ T := Finset.mem_powerset.mp hS
        dsimp only [falseCnt]
        let A₁ : Finset (Fin N) := (Φ.scope c).filter fun i =>
          if h : i ∈ Φ.scope c then β ⟨i, h⟩ = false else false
        let A₂ : Finset (Fin N) := T \ S
        have hpart : (Finset.univ.filter fun i : Fin N => override Φ c β (indVec S) i = false) =
            (A₁ ∪ A₂) ∪ U := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_sdiff, A₁, A₂, U]
          by_cases hiC : i ∈ Φ.scope c
          · have hiT : i ∉ T := Finset.disjoint_right.mp hdisj hiC
            simp [override, hiC, hiT]
          · by_cases hiT : i ∈ T
            · simp [override, indVec, hiC, hiT]
            · have hiS : i ∉ S := fun hm => hiT (hST hm)
              simp [override, indVec, hiC, hiT, hiS]
        have hd12 : Disjoint A₁ A₂ := by
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          exact Finset.disjoint_right.mp hdisj (Finset.mem_filter.mp hi1).1 (Finset.mem_sdiff.mp hi2).1
        have hd12U : Disjoint (A₁ ∪ A₂) U := by
          rw [Finset.disjoint_left]
          intro i hi12 hiU
          have hnot := (Finset.mem_sdiff.mp hiU).2
          rcases Finset.mem_union.mp hi12 with hi1 | hi2
          · exact hnot (Finset.mem_union_left T (Finset.mem_filter.mp hi1).1)
          · exact hnot (Finset.mem_union_right (Φ.scope c) (Finset.mem_sdiff.mp hi2).1)
        have hA1_card : A₁.card = βFalse := by
          dsimp only [A₁, βFalse]
          refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).1⟩) ?_ ?_ ?_
          · intro i hi
            obtain ⟨hiC, hβf⟩ := Finset.mem_filter.mp hi
            simp only [hiC, ↓reduceDIte] at hβf
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβf⟩
          · intro _ _ _ _ heq; exact congrArg Subtype.val heq
          · intro b hb
            refine ⟨b.val, Finset.mem_filter.mpr ⟨b.property, ?_⟩, rfl⟩
            simp [b.property, (Finset.mem_filter.mp hb).2]
        rw [hpart, Finset.card_union_of_disjoint hd12U, Finset.card_union_of_disjoint hd12,
          hA1_card, Finset.card_sdiff, Finset.inter_eq_left.mpr hST]
      let g : (Fin N → Bool) → F := fun z =>
        scopeInd Φ c β z * ∏ i ∈ U, (if z i = false then (1 : F) else 0)
      have hg_deg : HasDegLE g d := by
        have h1 : HasDegLE (scopeInd (F := F) Φ c β) (Φ.scope c).card := hasDegLE_scopeInd Φ c β
        have h2 : HasDegLE (fun z => ∏ i ∈ U, (if z i = false then (1 : F) else 0)) U.card := by
          refine hasDegLE_prod U fun i _ => ?_
          refine ⟨{∅, {i}}, by simp, ⟨fun V => if V = ∅ then 1 else -1, fun z => ?_⟩⟩
          have hne : (∅ : Finset (Fin N)) ≠ {i} := by simp
          rw [Finset.sum_pair hne]
          cases hz : z i <;> simp [boolMonomial, hz]
        exact (h1.mul h2).mono (by omega)
      have hg_supp : ∀ z, ¬ Φ.Violates z c → g z = 0 := by
        intro z hnv
        dsimp only [g, scopeInd]
        have hne : Φ.restrict c z ≠ β := fun heq =>
          hnv (by dsimp only [LocalCSP.Violates]; rw [heq]; exact (Finset.mem_filter.mp hβ).2)
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
        have h0 : (∏ j : Φ.scope c, if z j = β j then (1 : F) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [LocalCSP.restrict] at hi; simp [hi])
        rw [h0, zero_mul]
      have hψg0 := hψ_orth c g hg_deg hg_supp
      -- Identify `∑ S ⊆ T, ψ (override Φ c β (indVec S))` with `∑ z, ψ z * g z`.
      have hg_val : ∀ z : Fin N → Bool,
          g z = if Φ.restrict c z = β ∧ ∀ i ∈ U, z i = false then 1 else 0 := by
        intro z
        dsimp only [g, scopeInd]
        by_cases hcond : Φ.restrict c z = β ∧ ∀ i ∈ U, z i = false
        · rw [ite_eq_left_iff.mpr fun h => absurd hcond h]
          have h1 : (∏ i : Φ.scope c, if z i = β i then (1 : F) else 0) = 1 :=
            Finset.prod_eq_one fun i _ => by
              have := congrFun hcond.1 i; simp [LocalCSP.restrict] at this; simp [this]
          have h2 : (∏ i ∈ U, if z i = false then (1 : F) else 0) = 1 :=
            Finset.prod_eq_one fun i hi => by simp [hcond.2 i hi]
          rw [h1, h2, mul_one]
        · simp only [hcond, ↓reduceIte]
          by_cases h1 : Φ.restrict c z = β
          · have h2 : ¬ ∀ i ∈ U, z i = false := fun h => hcond ⟨h1, h⟩
            push Not at h2
            obtain ⟨i, hiU, hzi⟩ := h2
            rw [Finset.prod_eq_zero hiU (by simp [hzi]), mul_zero]
          · obtain ⟨i, hi⟩ := Function.ne_iff.mp h1
            rw [Finset.prod_eq_zero (Finset.mem_univ i)
              (by simp [LocalCSP.restrict] at hi; simp [hi]), zero_mul]
      have hsum_eq : (∑ S ∈ T.powerset, ψ (override Φ c β (indVec S))) =
          ∑ z : Fin N → Bool, ψ z * g z := by
        simp_rw [hg_val, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
        refine Finset.sum_bij (fun S _ => override Φ c β (indVec S)) ?_ ?_ ?_ ?_
        · intro S hS
          have hST : S ⊆ T := Finset.mem_powerset.mp hS
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · funext i; simp [LocalCSP.restrict, override, i.property]
          · intro i hiU
            have hnot := (Finset.mem_sdiff.mp hiU).2
            have hniC : i ∉ Φ.scope c := fun h => hnot (Finset.mem_union_left T h)
            have hniT : i ∉ T := fun h => hnot (Finset.mem_union_right (Φ.scope c) h)
            have hniS : i ∉ S := fun h => hniT (hST h)
            simp [override, indVec, hniC, hniS]
        · intro S₁ hS₁ S₂ hS₂ heq
          ext i
          by_cases hiT : i ∈ T
          · have hiC : i ∉ Φ.scope c := Finset.disjoint_left.mp hdisj hiT
            have hzi := congrFun heq i
            simp only [override, hiC, ↓reduceDIte, indVec] at hzi
            simpa using hzi
          · exact ⟨fun h => absurd (Finset.mem_powerset.mp hS₁ h) hiT,
                   fun h => absurd (Finset.mem_powerset.mp hS₂ h) hiT⟩
        · intro z hz
          obtain ⟨hzβ, hzU⟩ := (Finset.mem_filter.mp hz).2
          refine ⟨T.filter fun i => z i = true, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
          funext i
          by_cases hiC : i ∈ Φ.scope c
          · have := congrFun hzβ ⟨i, hiC⟩
            simp [override, hiC, LocalCSP.restrict] at this ⊢; exact this.symm
          · by_cases hiT : i ∈ T
            · simp only [override, hiC, ↓reduceDIte, indVec, Finset.mem_filter, hiT, true_and]
              cases z i <;> rfl
            · have hiU : i ∈ U := Finset.mem_sdiff.mpr
                ⟨Finset.mem_univ i, fun hm => by rcases Finset.mem_union.mp hm with h | h <;> contradiction⟩
              have hzi := hzU i hiU
              simp [override, hiC, indVec, hiT, hzi]
        · intro _ _; rfl
      dsimp only [mobiusCoef, h]
      have hterm : ∀ S ∈ T.powerset,
          (-1 : F) ^ (T.card - S.card) *
            ((-1 : F) ^ falseCnt (override Φ c β (indVec S)) * ψ (override Φ c β (indVec S))) =
          (-1 : F) ^ (βFalse + U.card) * ψ (override Φ c β (indVec S)) := by
        intro S hS
        rw [hfc_ov S hS, ← mul_assoc, ← pow_add]
        have hexp : (T.card - S.card) + (βFalse + (T.card - S.card) + U.card) =
            (βFalse + U.card) + 2 * (T.card - S.card) := by ring
        rw [hexp, pow_add, pow_mul]
        norm_num
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hsum_eq, hψg0, mul_zero]
    · -- Non-disjoint case: pick `a ∈ T ∩ Φ.scope c` and cancel pairs `(S, insert a S)`.
      rw [Finset.not_disjoint_iff] at hdisj
      obtain ⟨a, haT, haC⟩ := hdisj
      let T' := T.erase a
      have haT' : a ∉ T' := Finset.notMem_erase a T
      have hTeq : insert a T' = T := Finset.insert_erase haT
      dsimp only [mobiusCoef]
      rw [← hTeq, Finset.powerset_insert, Finset.sum_union]
      · have himg : (∑ S ∈ T'.powerset.image (insert a),
            (-1 : F) ^ ((insert a T').card - S.card) * h (override Φ c β (indVec S))) =
            -(∑ S ∈ T'.powerset,
              (-1 : F) ^ ((insert a T').card - S.card) * h (override Φ c β (indVec S))) := by
          rw [Finset.sum_image]
          · rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun S hS => ?_
            have haS : a ∉ S := fun hm => haT' (Finset.mem_powerset.mp hS hm)
            have hScard : S.card ≤ T'.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
            have hov_eq : override Φ c β (indVec (insert a S)) = override Φ c β (indVec S) := by
              funext i
              by_cases hiC : i ∈ Φ.scope c
              · simp [override, hiC]
              · have hia : i ≠ a := fun heq => hiC (heq ▸ haC)
                simp [override, hiC, indVec, hia]
            rw [hov_eq, Finset.card_insert_of_notMem haT', Finset.card_insert_of_notMem haS]
            have hsub : T'.card + 1 - S.card = (T'.card + 1 - (S.card + 1)) + 1 := by omega
            rw [hsub, pow_succ]; ring
          · intro S₁ hS₁ S₂ hS₂ heq
            have ha₁ : a ∉ S₁ := fun hm => haT' (Finset.mem_powerset.mp hS₁ hm)
            have ha₂ : a ∉ S₂ := fun hm => haT' (Finset.mem_powerset.mp hS₂ hm)
            have := congrArg (fun t => Finset.erase t a) heq
            simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
        rw [himg, add_neg_cancel]
      · rw [Finset.disjoint_left]
        intro S hS1 hS2
        obtain ⟨S', _, rfl⟩ := Finset.mem_image.mp hS2
        exact haT' (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a S'))
  refine ⟨{
    h := h
    S := Finset.univ
    coef := mobiusCoef h
    rep := fun z => mobius_inversion h z
    K := Finset.univ
    K_mem := Finset.mem_univ _
    K_card := by simp
    coef_K := by rw [htop_coef]; exact one_ne_zero
    restrict_rep := fun c β hβ => ?_ }⟩
  let S' : Finset (Finset (Fin N)) := Finset.univ.filter fun T => T.card ≤ N - (d + 1)
  refine ⟨S', ⟨mobiusCoef (fun z => h (override Φ c β z)), fun z => ?_⟩,
    fun T hT => (Finset.mem_filter.mp hT).2,
    le_trans (Finset.card_le_univ S') (by simp)⟩
  dsimp only
  rw [mobius_inversion (fun z => h (override Φ c β z)) z]
  symm
  refine Finset.sum_subset (Finset.subset_univ S') fun T _ hTnot => ?_
  have hTgt : ¬ (T.card ≤ N - (d + 1)) := fun hle =>
    hTnot (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hle⟩)
  rw [hrestrict_zero c β hβ T hTgt, zero_mul]

/-- **Unconditional Nullstellensatz Degree-to-`mSP` Size Lifting (`ns_degree_lb_to_msp_lb`):**
For ANY field `F` (arbitrary characteristic), ANY unsatisfiable `LocalCSP N C` with at most `1`
bad pattern per constraint, ANY `d` with `¬ NSRefutation F Φ d`, and ANY gadget parameter `q ≥ 1`,
every `MonotoneSpanProgram F (liftNumVars Φ (Fin (q + 1)))` separating `Search(Φ) ∘ Ind_{q+1}^N`
satisfies `q ^ (d + 1) ≤ P.size * 4 ^ N`. -/
theorem ns_degree_lb_to_msp_lb {F : Type} [Field F] {N d q : Nat} {C : Type} [Fintype C]
    {Φ : LocalCSP N C} (hU : Φ.Unsat) (hB : ∀ c, (badPatterns Φ c).card ≤ 1)
    (hno : ¬ NSRefutation F Φ d) (hq : 1 ≤ q)
    {P : MonotoneSpanProgram F (liftNumVars Φ (Fin (q + 1)))}
    (hP : MSPSeparatesLift Φ (indexGadget q) P) :
    q ^ (d + 1) ≤ P.size * 4 ^ N := by
  have hd_lt : d + 1 ≤ N := by
    by_contra hge
    have hNd : N ≤ d := by omega
    obtain ⟨p, hsum, hdeg⟩ := nsRefutation_of_unsat_topDeg (F := F) hU
    exact hno ⟨p, hsum, fun c => (hdeg c).mono hNd⟩
  obtain ⟨W⟩ := algebraicGapWitness_of_not_nsRefutation (F := F) Φ hno
  have hlift := gap_lifting_of_separates W hB q hP
  have hq2 : q + 1 ≤ 2 * q := by omega
  have hpow_le : (q + 1) ^ (N - (d + 1)) ≤ 2 ^ N * q ^ (N - (d + 1)) := by
    calc (q + 1) ^ (N - (d + 1))
        ≤ (2 * q) ^ (N - (d + 1)) := Nat.pow_le_pow_left hq2 _
      _ = 2 ^ (N - (d + 1)) * q ^ (N - (d + 1)) := Nat.mul_pow 2 q _
      _ ≤ 2 ^ N * q ^ (N - (d + 1)) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le N _))
  have h4N : 2 ^ N * 2 ^ N = 4 ^ N := by
    rw [← Nat.mul_pow]
  have hsplit : q ^ (d + 1) * q ^ (N - (d + 1)) = q ^ N := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hd_lt]
  have hchain : q ^ (d + 1) * q ^ (N - (d + 1)) ≤ (P.size * 4 ^ N) * q ^ (N - (d + 1)) := by
    calc q ^ (d + 1) * q ^ (N - (d + 1))
        = q ^ N := hsplit
      _ ≤ P.size * (1 * (2 ^ N * (q + 1) ^ (N - (d + 1)))) := hlift
      _ ≤ P.size * (1 * (2 ^ N * (2 ^ N * q ^ (N - (d + 1))))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow_le))
      _ = P.size * (2 ^ N * 2 ^ N) * q ^ (N - (d + 1)) := by ring
      _ = (P.size * 4 ^ N) * q ^ (N - (d + 1)) := by rw [h4N]
  exact Nat.le_of_mul_le_mul_right hchain (Nat.pow_pos hq)

/-! ## Section 3: Unconditional Strongly Exponential Distinct-Prime `mSP` Separation -/

/-- Constant index-gadget size `Q_p = 2 ^ (9000 * p + 1)` chosen for prime `p` so that the lifted
`MOD_p` Tseitin family has linear variable count `O_p(n)`, cubic `mSP_{𝔽_p}` upper bound, and
unconditional `2 ^ (n / 4)` lower bound over every field `F` with `(p : F) ≠ 0`. -/
def bwGadget (p : Nat) : Nat :=
  2 ^ (9000 * p + 1)

/-- Local CSP of `explicitModMTseitinCNF p n`. -/
def bwCSP (p n : Nat) [Fact p.Prime] :
    LocalCSP (explicitModMTseitinVars p n) (Fin (explicitModMTseitinCNF p n).length) :=
  cnfToLocalCSP (explicitModMTseitinCNF p n)

/-- Number of input variables of the lifted `MOD_p` Tseitin family (`O_p(n)`). -/
abbrev bwVars (p n : Nat) [Fact p.Prime] : Nat :=
  liftNumVars (bwCSP p n) (Fin (bwGadget p + 1))

private theorem bwUB_exists (p : Nat) [Fact p.Prime] :
    ∃ C_ub : Nat, ∀ n : Nat,
      ∃ P : MonotoneSpanProgram (ZMod p) (bwVars p n),
        MSPSeparatesLift (bwCSP p n) (indexGadget (bwGadget p)) P ∧
        P.size ≤ C_ub * (n + 2) ^ 3 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨_, C_s, _, hw_all, hcs⟩ := explicitModMTseitinCNF_props (m := p) hp2
  obtain ⟨C_ns, hns_ub⟩ := explicitModMTseitinCNF_zmodM_ub (m := p) hp2
  let M_fac : Nat := (bwGadget p + 1) ^ (22 * (p - 1) + 22 * (p - 1))
  refine ⟨C_s * C_ns * M_fac, fun n => ?_⟩
  obtain ⟨π, hdeg, hsz⟩ := (hns_ub n).1
  let W := algNS_to_nsCert π
  have hscope : ∀ j : Fin (explicitModMTseitinCNF p n).length,
      ((bwCSP p n).scope j).card ≤ 22 * (p - 1) := fun j =>
    le_trans (cnfToLocalCSP_scope_card_le _ j) (hw_all n _ (List.get_mem _ j))
  obtain ⟨P, hPsep, hPsz⟩ := ns_upper_bound (bwCSP p n) W (indexGadget (bwGadget p)) hscope
    (by simp)
  refine ⟨P, hPsep, le_trans hPsz ?_⟩
  have hcardC : Fintype.card (Fin (explicitModMTseitinCNF p n).length) ≤ C_s * (n + 2) := by
    rw [Fintype.card_fin]
    have hlen_le : ∀ (f : CNF (explicitModMTseitinVars p n)), f.length ≤ cnfSize f := by
      intro f; induction f with
      | nil => simp [cnfSize]
      | cons c tl ih => simp only [List.length_cons, cnfSize]; omega
    exact le_trans (hlen_le _) (hcs n)
  have hcardX : Fintype.card (Fin (bwGadget p + 1)) = bwGadget p + 1 := Fintype.card_fin _
  rw [hcardX]
  have hpow : (bwGadget p + 1) ^ (22 * (p - 1) + π.deg) ≤ M_fac :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.add_le_add_left hdeg _)
  calc Fintype.card (Fin (explicitModMTseitinCNF p n).length) *
        (π.size * (bwGadget p + 1) ^ (22 * (p - 1) + π.deg))
      ≤ (C_s * (n + 2)) * ((C_ns * (n + 2) ^ 2) * M_fac) :=
        Nat.mul_le_mul hcardC (Nat.mul_le_mul hsz hpow)
    _ = C_s * C_ns * M_fac * (n + 2) ^ 3 := by ring

/-- Canonical polynomial-size `ZMod p` monotone span program separating the lifted `MOD_p`
Tseitin search problem `Search(explicitModMTseitinCNF p n) ∘ Ind_{Q_p + 1}^N`. -/
noncomputable def bwUBMSP (p n : Nat) [Fact p.Prime] :
    MonotoneSpanProgram (ZMod p) (bwVars p n) :=
  Classical.choose ((Classical.choose_spec (bwUB_exists p)) n)

/-- Canonical explicit valid monotone access structure `bwFn p n` for prime `p` and size `n`:
the exact monotone Boolean function computed by `bwUBMSP p n`. -/
noncomputable def bwFn (p n : Nat) [Fact p.Prime] : Assignment (bwVars p n) → Bool :=
  mspEvalBool (bwUBMSP p n)

/-- `bwUBMSP p n` computes `bwFn p n` and separates the lifted `MOD_p` Tseitin search problem. -/
theorem bwUBMSP_spec (p n : Nat) [Fact p.Prime] :
    MSPComputes (bwUBMSP p n) (bwFn p n) ∧
    MSPSeparatesLift (bwCSP p n) (indexGadget (bwGadget p)) (bwUBMSP p n) :=
  ⟨fun u => (mspEvalBool_eq_true_iff (bwUBMSP p n) u).symm,
   (Classical.choose_spec ((Classical.choose_spec (bwUB_exists p)) n)).1⟩

/-- `bwFn p n` is a valid monotone access structure (`IsValidAccessStructure`) and accepts the
all-`true` assignment (`bwFn p n (fun _ => true) = true`). -/
theorem bwFn_isValidAccessStructure (p n : Nat) [Fact p.Prime] :
    IsValidAccessStructure (bwFn p n) ∧ bwFn p n (fun _ => true) = true := by
  have hspec := bwUBMSP_spec p n
  have hmono : IsMonotoneFn (bwFn p n) := by
    intro u v hle hu
    rw [← hspec.1 v]
    exact mspAccepts_monotone (bwUBMSP p n) hle ((hspec.1 u).mpr hu)
  have hfalse : bwFn p n (fun _ => false) = false := by
    cases h : bwFn p n (fun _ => false) with
    | false => rfl
    | true =>
        exfalso
        have hbob := hspec.2.2 (fun _ _ => false)
        have hacc := mspAccepts_monotone (bwUBMSP p n)
          (v := bobInput (bwCSP p n) (indexGadget (bwGadget p)) (fun _ _ => false))
          (fun _ h0 => by cases h0) ((hspec.1 _).mpr h)
        exact hbob hacc
  have htrue : bwFn p n (fun _ => true) = true := by
    have halice := hspec.2.1 (fun _ => ⟨0, Nat.succ_pos _⟩)
    exact (hspec.1 _).mp (mspAccepts_monotone (bwUBMSP p n) (fun _ _ => rfl) halice)
  exact ⟨⟨hmono, hfalse⟩, htrue⟩

/-- Linear input-size bound and cubic `mSP_{𝔽_p}` upper bound for `bwFn p n`. -/
theorem bwFn_zmodP_poly_ub (p : Nat) [Fact p.Prime] :
    ∃ C_v C_ub : Nat,
      (∀ n : Nat, bwVars p n ≤ C_v * (n + 2)) ∧
      (∀ n : Nat, minMSPSize (ZMod p) (bwFn p n) ≤ C_ub * (n + 2) ^ 3) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨_, C_s, _, hw_all, hcs⟩ := explicitModMTseitinCNF_props (m := p) hp2
  let C_ub := Classical.choose (bwUB_exists p)
  refine ⟨C_s * (bwGadget p + 1) ^ (22 * (p - 1)), C_ub, fun n => ?_, fun n => ?_⟩
  · dsimp only [bwVars]
    rw [PNP.PitassiRobereNSLiftingCore.liftNumVars_eq]
    have hcardX : Fintype.card (Fin (bwGadget p + 1)) = bwGadget p + 1 := Fintype.card_fin _
    rw [hcardX]
    have hsum : (∑ c : Fin (explicitModMTseitinCNF p n).length,
        (bwGadget p + 1) ^ ((bwCSP p n).scope c).card) ≤
        (explicitModMTseitinCNF p n).length * (bwGadget p + 1) ^ (22 * (p - 1)) := by
      calc (∑ c : Fin (explicitModMTseitinCNF p n).length,
            (bwGadget p + 1) ^ ((bwCSP p n).scope c).card)
          ≤ ∑ _c : Fin (explicitModMTseitinCNF p n).length, (bwGadget p + 1) ^ (22 * (p - 1)) :=
            Finset.sum_le_sum fun j _ => Nat.pow_le_pow_right (Nat.succ_pos _)
              (le_trans (cnfToLocalCSP_scope_card_le _ j) (hw_all n _ (List.get_mem _ j)))
        _ = (explicitModMTseitinCNF p n).length * (bwGadget p + 1) ^ (22 * (p - 1)) := by simp
    have hlen_le : ∀ (f : CNF (explicitModMTseitinVars p n)), f.length ≤ cnfSize f := by
      intro f; induction f with
      | nil => simp [cnfSize]
      | cons c tl ih => simp only [List.length_cons, cnfSize]; omega
    calc (∑ c : Fin (explicitModMTseitinCNF p n).length,
          (bwGadget p + 1) ^ ((bwCSP p n).scope c).card)
        ≤ cnfSize (explicitModMTseitinCNF p n) * (bwGadget p + 1) ^ (22 * (p - 1)) :=
          le_trans hsum (Nat.mul_le_mul_right _ (hlen_le _))
      _ ≤ (C_s * (n + 2)) * (bwGadget p + 1) ^ (22 * (p - 1)) := Nat.mul_le_mul_right _ (hcs n)
      _ = C_s * (bwGadget p + 1) ^ (22 * (p - 1)) * (n + 2) := by ring
  · exact le_trans (minMSPSize_le_of_computes (bwUBMSP_spec p n).1)
      (Classical.choose_spec ((Classical.choose_spec (bwUB_exists p)) n)).2

/-- Polynomial-size `ModPBP (ZMod p)` (`Mod_p L / poly`) upper bound for `bwFn p n` via
`KarchmerWigderson93SpanModPLCore.spToModPBP_spec`. -/
theorem bwFn_modPL_poly_ub (p : Nat) [Fact p.Prime] :
    ∃ C_bp : Nat, ∀ n : Nat,
      ∃ B : ModPBP (ZMod p) (bwVars p n),
        B.size ≤ C_bp * (n + 2) ^ 22 ∧
        ∀ x : Assignment (bwVars p n), B.Accepts x ↔ bwFn p n x = true := by
  obtain ⟨C_v, C_ub, hCv, _⟩ := bwFn_zmodP_poly_ub p
  let C_ub' := Classical.choose (bwUB_exists p)
  let C_bp := 60 * p ^ 5 * (C_v + 1) * (C_ub' + 2) ^ 7
  refine ⟨C_bp, fun n => ?_⟩
  let S := mspToSpanProgram (bwUBMSP p n)
  obtain ⟨B, hBsz, hBacc⟩ := spToModPBP_spec S
  refine ⟨B, ?_, fun x => ?_⟩
  · have hP_le : (bwUBMSP p n).size ≤ C_ub' * (n + 2) ^ 3 :=
      (Classical.choose_spec ((Classical.choose_spec (bwUB_exists p)) n)).2
    have hS_rows : S.rows ≤ C_ub' * (n + 2) ^ 3 := hP_le
    have h1 : S.rows + 2 ≤ (C_ub' + 2) * (n + 2) ^ 3 := by
      have : 1 ≤ (n + 2) ^ 3 := Nat.one_le_pow 3 (n + 2) (Nat.succ_pos _)
      nlinarith
    have h7 : (S.rows + 2) ^ 7 ≤ (C_ub' + 2) ^ 7 * (n + 2) ^ 21 := by
      calc (S.rows + 2) ^ 7 ≤ ((C_ub' + 2) * (n + 2) ^ 3) ^ 7 := Nat.pow_le_pow_left h1 7
        _ = (C_ub' + 2) ^ 7 * ((n + 2) ^ 3) ^ 7 := Nat.mul_pow _ _ 7
        _ = (C_ub' + 2) ^ 7 * (n + 2) ^ 21 := by rw [← Nat.pow_mul]
    have hv1 : bwVars p n + 1 ≤ (C_v + 1) * (n + 2) := by
      have hvn := hCv n; nlinarith
    calc B.size ≤ 60 * p ^ 5 * (bwVars p n + 1) * (S.rows + 2) ^ 7 := hBsz
      _ ≤ 60 * p ^ 5 * ((C_v + 1) * (n + 2)) * ((C_ub' + 2) ^ 7 * (n + 2) ^ 21) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hv1) h7
      _ = C_bp * (n + 2) ^ 22 := by dsimp only [C_bp]; ring
  · rw [hBacc x, mspToSpanProgram_accepts_iff, (bwUBMSP_spec p n).1 x]

/-- **Unconditional Strongly Exponential `mSP_F` Lower Bound for `bwFn p n` (`bwFn_exp_msp_lb`):**
For EVERY prime `p` and EVERY field `F` with `(p : F) ≠ 0`, for all `n ≥ 200000000 * p ^ 2`,
EVERY monotone span program over `F` computing `bwFn p n` has size at least `2 ^ (n / 4)`
(and hence `2 ^ (n / 4) ≤ minMSPSize F (bwFn p n)`). -/
theorem bwFn_exp_msp_lb (p : Nat) [Fact p.Prime] (F : Type) [Field F] (hpF : (p : F) ≠ 0) :
    ∀ n : Nat, 200000000 * p ^ 2 ≤ n →
      2 ^ (n / 4) ≤ minMSPSize F (bwFn p n) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨_, _, _, hw_all, _⟩ := explicitModMTseitinCNF_props (m := p) hp2
  have hexp := explicitModMTseitinCNF_exp_size_lb (RingHom.id F) hp2 hpF
  intro n hn
  refine le_minMSPSize_of_lb (bwFn_isValidAccessStructure p n).1.1 fun Q hQ => ?_
  have hQsep : MSPSeparatesLift (bwCSP p n) (indexGadget (bwGadget p)) Q := by
    have hP := bwUBMSP_spec p n
    exact ⟨fun x => (hQ _).mpr ((hP.1 _).mp (hP.2.1 x)),
           fun y hy => hP.2.2 y ((hP.1 _).mpr ((hQ _).mp hy))⟩
  let w : Nat := 22 * (p - 1)
  let d : Nat := n / 200 - w - 1
  have hp_sq : p ≤ p ^ 2 := Nat.le_self_pow (by decide) p
  have hdiv200_ge : 22 * p + 1 ≤ n / 200 := by
    have hmul : 200 * (22 * p + 1) ≤ n := by nlinarith
    omega
  have hno_ns : ¬ NSRefutation F (bwCSP p n) d := by
    intro hns
    obtain ⟨π, hdeg⟩ := nsRefutation_to_algNS (hw_all n) hns
    have hlb := (hexp.2 n hn).2.2 π
    have hdw : d + w ≤ n / 200 := by dsimp only [d, w]; omega
    omega
  have hU : (bwCSP p n).Unsat := (cnfToLocalCSP_unsat_iff _).mpr (explicitModMTseitinCNF_unsat hp2 n)
  have hlift := ns_degree_lb_to_msp_lb hU (cnfToLocalCSP_badPatterns_card_le_one _) hno_ns
    (Nat.pow_pos (by decide)) hQsep
  have hn64 : 64 ≤ n := by nlinarith
  have hN_le : explicitModMTseitinVars p n ≤ 22 * p * n := by
    dsimp only [explicitModMTseitinVars]
    simp only [hn64, ↓reduceIte]
    have hE := (explicitTseitinGraph_deg_and_edges n hn64).2
    calc (p - 1) * _ ≤ p * (22 * n) := Nat.mul_le_mul (Nat.sub_le p 1) hE
      _ = 22 * p * n := by ring
  have hexp_ge : 2 * explicitModMTseitinVars p n + n / 4 ≤ (9000 * p + 1) * (d + 1) := by
    have hd1 : n / 200 - 22 * p ≤ d + 1 := by dsimp only [d, w]; omega
    have h1 : 9000 * p * (n / 200 - 22 * p) ≤ (9000 * p + 1) * (d + 1) :=
      Nat.mul_le_mul (Nat.le_add_right _ 1) hd1
    have h2 : 44 * p * n + n / 4 ≤ 9000 * p * (n / 200 - 22 * p) := by
      have hsub_mul : 9000 * p * (n / 200 - 22 * p) = 9000 * p * (n / 200) - 198000 * p ^ 2 := by
        rw [Nat.mul_sub]; congr 1; ring
      rw [hsub_mul]
      have h9000 : 45 * n ≤ 9000 * (n / 200) + 8955 := by omega
      have h9000p : 45 * p * n ≤ 9000 * p * (n / 200) + 8955 * p := by
        calc 45 * p * n = p * (45 * n) := by ring
          _ ≤ p * (9000 * (n / 200) + 8955) := Nat.mul_le_mul_left p h9000
          _ = 9000 * p * (n / 200) + 8955 * p := by ring
      have hndiv4 : 4 * (n / 4) ≤ n := Nat.mul_div_le n 4
      have hpn : 198000 * p ^ 2 + 8955 * p + n / 4 ≤ p * n := by nlinarith
      have h45 : 44 * p * n + p * n = 45 * p * n := by ring
      omega
    have h2N : 2 * explicitModMTseitinVars p n ≤ 44 * p * n := by linarith
    omega
  have hpow_chain : 2 ^ (n / 4) * 4 ^ explicitModMTseitinVars p n ≤
      Q.size * 4 ^ explicitModMTseitinVars p n := by
    have h4eq : 4 ^ explicitModMTseitinVars p n = 2 ^ (2 * explicitModMTseitinVars p n) := by
      rw [show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_mul]
    have hg : (bwGadget p) ^ (d + 1) = 2 ^ ((9000 * p + 1) * (d + 1)) := by
      dsimp only [bwGadget]; rw [← Nat.pow_mul]
    calc 2 ^ (n / 4) * 4 ^ explicitModMTseitinVars p n
        = 2 ^ (2 * explicitModMTseitinVars p n + n / 4) := by
            rw [h4eq, ← Nat.pow_add, Nat.add_comm]
      _ ≤ 2 ^ ((9000 * p + 1) * (d + 1)) := Nat.pow_le_pow_right (by decide) hexp_ge
      _ = (bwGadget p) ^ (d + 1) := hg.symm
      _ ≤ Q.size * 4 ^ explicitModMTseitinVars p n := hlift
  exact Nat.le_of_mul_le_mul_right hpow_chain (Nat.pow_pos (by decide))

/-- Helper: `2 ^ (n / 4)` eventually strictly exceeds `(C * (n + 2)) ^ k` for every `C, k`. -/
private theorem poly_lt_two_pow_div4 (C k : Nat) :
    ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n → (C * (n + 2)) ^ k < 2 ^ (n / 4) := by
  have hsq_lt : ∀ x : Nat, 5 ≤ x → x ^ 2 < 2 ^ x := by
    intro x hx
    induction x with
    | zero => omega
    | succ x ih =>
        by_cases h5 : x < 5
        · have hx5 : x = 4 := by omega
          subst hx5; decide
        · have hih := ih (by omega)
          have hstep : (x + 1) ^ 2 ≤ 2 * x ^ 2 := by nlinarith
          rw [Nat.pow_succ 2 x]; omega
  let A : Nat := max 1 (4 * (k + 1) * (C + 1))
  let n₀ : Nat := max (4 * (k + 1) * (2 * A + 10)) 20
  refine ⟨n₀, fun n hn => ?_⟩
  let x : Nat := n / (4 * (k + 1))
  have hx_ge : 2 * A + 10 ≤ x := by
    have h1 : 4 * (k + 1) * (2 * A + 10) ≤ n := le_trans (le_max_left _ _) hn
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [Nat.mul_comm]; exact h1)
  have hx5 : 5 ≤ x := by omega
  have hcn_lt : C * (n + 2) < 2 ^ x := by
    have hn_le : n ≤ 4 * (k + 1) * x + 4 * (k + 1) := by
      have hdm : 4 * (k + 1) * x + n % (4 * (k + 1)) = n := Nat.div_add_mod n (4 * (k + 1))
      have hmod := Nat.mod_lt n (show 0 < 4 * (k + 1) by positivity)
      omega
    have h1 : C * (n + 2) ≤ A * (x + 2) := by
      have hA : 4 * (k + 1) * C ≤ A := by
        have hle := le_max_right 1 (4 * (k + 1) * (C + 1))
        dsimp only [A]; nlinarith
      calc C * (n + 2) ≤ C * (4 * (k + 1) * (x + 2)) := by
            refine Nat.mul_le_mul_left C ?_; nlinarith
        _ = (4 * (k + 1) * C) * (x + 2) := by ring
        _ ≤ A * (x + 2) := Nat.mul_le_mul_right _ hA
    have h2 : A * (x + 2) ≤ x ^ 2 := by nlinarith
    exact lt_of_le_of_lt (le_trans h1 h2) (hsq_lt x hx5)
  have hkx_le : k * x ≤ n / 4 := by
    have h1 : 4 * (k * x) ≤ n := by
      have hdiv : 4 * (k + 1) * x ≤ n := Nat.mul_div_le n (4 * (k + 1))
      nlinarith
    exact (Nat.le_div_iff_mul_le (by decide)).mpr (by rw [Nat.mul_comm]; exact h1)
  by_cases hk0 : k = 0
  · subst hk0; simp only [Nat.pow_zero]
    have h1 : 1 ≤ n / 4 := by
      have : 20 ≤ n := le_trans (le_max_right _ _) hn; omega
    calc 1 < 2 ^ 1 := by decide
      _ ≤ 2 ^ (n / 4) := Nat.pow_le_pow_right (by decide) h1
  · have hpow_lt : (C * (n + 2)) ^ k < (2 ^ x) ^ k :=
      Nat.pow_lt_pow_left hcn_lt hk0
    calc (C * (n + 2)) ^ k < (2 ^ x) ^ k := hpow_lt
      _ = 2 ^ (k * x) := by rw [← Nat.pow_mul, Nat.mul_comm]
      _ ≤ 2 ^ (n / 4) := Nat.pow_le_pow_right (by decide) hkx_le

/-- Helper: distinct primes `p ≠ q` satisfy `(p : ZMod q) ≠ 0`. -/
private theorem prime_cast_ne_zero_zmod {p q : Nat} [Fact p.Prime] [Fact q.Prime] (hne : p ≠ q) :
    (p : ZMod q) ≠ 0 := by
  intro h0
  have hdvd : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp h0
  have hqp := (Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) (Fact.out : p.Prime)).mp hdvd
  exact hne hqp.symm

/-- **Beimel–Weinreb (2003/2005) Unconditional Two-Sided Distinct-Prime `mSP` Separation
(`beimel_weinreb_distinct_prime_msp_separation`):**
For EVERY pair of distinct primes `p ≠ q`:
1. `bwFn p n` (on `bwVars p n = O_p(n)` variables) has a cubic `O_p(n ^ 3)` monotone span program
   over `ZMod p` yet requires strongly exponential `2 ^ (n / 4)` rows (and superpolynomial
   `> (bwVars p n) ^ k` rows for every `k`) over `ZMod q` (and over every field of char `≠ p`);
2. Symmetrically, `bwFn q n` has a cubic `O_q(n ^ 3)` monotone span program over `ZMod q` yet
   requires strongly exponential `2 ^ (n / 4)` rows (and `> (bwVars q n) ^ k`) over `ZMod p`.
Thus `mSP_{𝔽_p}` and `mSP_{𝔽_q}` are unconditionally and superpolynomially incomparable in BOTH
directions for all distinct primes `p ≠ q`. -/
theorem beimel_weinreb_distinct_prime_msp_separation (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hne : p ≠ q) :
    (∃ C_v C_ub : Nat,
      (∀ n, bwVars p n ≤ C_v * (n + 2)) ∧
      (∀ n, minMSPSize (ZMod p) (bwFn p n) ≤ C_ub * (n + 2) ^ 3) ∧
      (∀ n ≥ 200000000 * p ^ 2, 2 ^ (n / 4) ≤ minMSPSize (ZMod q) (bwFn p n)) ∧
      (∀ k : Nat, ∃ n₀ : Nat, ∀ n ≥ n₀, (bwVars p n) ^ k < minMSPSize (ZMod q) (bwFn p n))) ∧
    (∃ C_v C_ub : Nat,
      (∀ n, bwVars q n ≤ C_v * (n + 2)) ∧
      (∀ n, minMSPSize (ZMod q) (bwFn q n) ≤ C_ub * (n + 2) ^ 3) ∧
      (∀ n ≥ 200000000 * q ^ 2, 2 ^ (n / 4) ≤ minMSPSize (ZMod p) (bwFn q n)) ∧
      (∀ k : Nat, ∃ n₀ : Nat, ∀ n ≥ n₀, (bwVars q n) ^ k < minMSPSize (ZMod p) (bwFn q n))) := by
  have hdir : ∀ (a b : Nat) [Fact a.Prime] [Fact b.Prime], a ≠ b →
      ∃ C_v C_ub : Nat,
        (∀ n, bwVars a n ≤ C_v * (n + 2)) ∧
        (∀ n, minMSPSize (ZMod a) (bwFn a n) ≤ C_ub * (n + 2) ^ 3) ∧
        (∀ n ≥ 200000000 * a ^ 2, 2 ^ (n / 4) ≤ minMSPSize (ZMod b) (bwFn a n)) ∧
        (∀ k : Nat, ∃ n₀ : Nat, ∀ n ≥ n₀, (bwVars a n) ^ k < minMSPSize (ZMod b) (bwFn a n)) := by
    intro a b _ _ hab
    obtain ⟨C_v, C_ub, hCv, hCub⟩ := bwFn_zmodP_poly_ub a
    have hlb := bwFn_exp_msp_lb a (ZMod b) (prime_cast_ne_zero_zmod hab)
    refine ⟨C_v, C_ub, hCv, hCub, hlb, fun k => ?_⟩
    obtain ⟨n₁, hn₁⟩ := poly_lt_two_pow_div4 C_v k
    refine ⟨max n₁ (200000000 * a ^ 2), fun n hn => ?_⟩
    have h1 := hn₁ n (le_trans (le_max_left _ _) hn)
    have h2 := hlb n (le_trans (le_max_right _ _) hn)
    exact lt_of_le_of_lt (Nat.pow_le_pow_left (hCv n) k) (lt_of_lt_of_le h1 h2)
  exact ⟨hdir p q hne, hdir q p hne.symm⟩

/-! ## Section 4: `Mod_2 L ∧ Mod_3 L` All-Field `mSP` Separation & Beimel–Ishai `QuasiLinearSS ⊋ LSSS` -/

/-- Disjoint conjunction `f(x) ∧ g(y)` on `n₁ + n₂` variables. -/
def disjointAndFn {n₁ n₂ : Nat} (f : Assignment n₁ → Bool) (g : Assignment n₂ → Bool) :
    Assignment (n₁ + n₂) → Bool :=
  fun z => f (fun i => z (Fin.castAdd n₂ i)) && g (fun j => z (Fin.natAdd n₁ j))

/-- Disjoint conjunction preserves valid monotone access structures. -/
theorem disjointAndFn_isValidAccessStructure {n₁ n₂ : Nat}
    {f : Assignment n₁ → Bool} {g : Assignment n₂ → Bool}
    (hf : IsValidAccessStructure f) (hg : IsValidAccessStructure g) :
    IsValidAccessStructure (disjointAndFn f g) := by
  refine ⟨fun u v hle hu => ?_, ?_⟩
  · dsimp only [disjointAndFn] at hu ⊢
    obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp hu
    rw [hf.1 _ _ (fun i => hle (Fin.castAdd n₂ i)) h1, hg.1 _ _ (fun j => hle (Fin.natAdd n₁ j)) h2]
    rfl
  · dsimp only [disjointAndFn]; rw [hf.2]; rfl

/-- Restricting a monotone span program for `disjointAndFn f g` by setting the right half to all
`true` (assuming `g (fun _ => true) = true`) yields a monotone span program of `≤ P.size` rows for
`f` via `mspQuotientAlwaysActive`. -/
theorem minMSPSize_left_le_disjointAnd {F : Type} [Field F] {n₁ n₂ : Nat}
    {f : Assignment n₁ → Bool} {g : Assignment n₂ → Bool}
    (hf : IsMonotoneFn f) (hg : IsMonotoneFn g) (hg1 : g (fun _ => true) = true) :
    minMSPSize F f ≤ minMSPSize F (disjointAndFn f g) := by
  classical
  have hmono : IsMonotoneFn (disjointAndFn f g) := fun u v hle hu => by
    dsimp only [disjointAndFn] at hu ⊢
    obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp hu
    rw [hf _ _ (fun i => hle (Fin.castAdd n₂ i)) h1, hg _ _ (fun j => hle (Fin.natAdd n₁ j)) h2]
    rfl
  refine le_minMSPSize_of_lb hmono fun P hP => ?_
  let leftIdxs : List (Fin P.rows) := (List.finRange P.rows).filter fun r => (P.label r).val < n₁
  let rightIdxs : List (Fin P.rows) := (List.finRange P.rows).filter fun r => !(P.label r).val < n₁
  let base : MonotoneSpanProgram F n₁ :=
    { rows := leftIdxs.length
      cols := P.cols
      label := fun i => ⟨(P.label (leftIdxs.get i)).val,
        of_decide_eq_true (List.mem_filter.mp (List.get_mem leftIdxs i)).2⟩
      mat := fun i => P.mat (leftIdxs.get i)
      target := P.target }
  let alwaysRows : Fin rightIdxs.length → Fin P.cols → F := fun j => P.mat (rightIdxs.get j)
  let Q := mspQuotientAlwaysActive base alwaysRows
  have hQ := mspQuotientAlwaysActive_spec base alwaysRows
  have hQcomp : MSPComputes Q f := by
    intro x
    let extX : Assignment (n₁ + n₂) := fun v => if hv : v.val < n₁ then x ⟨v.val, hv⟩ else true
    have hext_fg : disjointAndFn f g extX = f x := by
      dsimp only [disjointAndFn, extX]
      have hL : (fun i : Fin n₁ => if hv : (Fin.castAdd n₂ i).val < n₁ then x ⟨_, hv⟩ else true) = x := by
        funext i; simp [Fin.val_castAdd, i.isLt]
      have hR : (fun j : Fin n₂ => if hv : (Fin.natAdd n₁ j).val < n₁ then x ⟨_, hv⟩ else true) =
          fun _ => true := by
        funext j; have hnot : ¬ (n₁ + j.val < n₁) := by omega
        simp [Fin.val_natAdd, hnot]
      rw [hL, hR, hg1, Bool.and_true]
    rw [hQ.2.2 x, ← hext_fg, ← hP extX]
    have hndL : leftIdxs.Nodup := (List.nodup_finRange P.rows).filter _
    have hndR : rightIdxs.Nodup := (List.nodup_finRange P.rows).filter _
    constructor
    · rintro ⟨cL, cR, hsuppL, hspan⟩
      let c : Fin P.rows → F := fun r =>
        match (List.finRange leftIdxs.length).find? (fun i => leftIdxs.get i == r) with
        | some i => cL i
        | none =>
            match (List.finRange rightIdxs.length).find? (fun j => rightIdxs.get j == r) with
            | some j => cR j
            | none => 0
      have hfindL : ∀ i : Fin leftIdxs.length,
          (List.finRange leftIdxs.length).find? (fun i' => leftIdxs.get i' == leftIdxs.get i) = some i := by
        intro i
        cases hfnd : (List.finRange leftIdxs.length).find? (fun i' => leftIdxs.get i' == leftIdxs.get i) with
        | none => have := List.find?_eq_none.mp hfnd i (List.mem_finRange i); simp at this
        | some i' =>
            have hbeq := List.find?_some (p := fun i' => leftIdxs.get i' == leftIdxs.get i) hfnd
            have heq := (List.nodup_iff_injective_get.mp hndL) (beq_iff_eq.mp hbeq)
            subst heq; rfl
      have hfindR : ∀ j : Fin rightIdxs.length,
          (List.finRange rightIdxs.length).find? (fun j' => rightIdxs.get j' == rightIdxs.get j) = some j := by
        intro j
        cases hfnd : (List.finRange rightIdxs.length).find? (fun j' => rightIdxs.get j' == rightIdxs.get j) with
        | none => have := List.find?_eq_none.mp hfnd j (List.mem_finRange j); simp at this
        | some j' =>
            have hbeq := List.find?_some (p := fun j' => rightIdxs.get j' == rightIdxs.get j) hfnd
            have heq := (List.nodup_iff_injective_get.mp hndR) (beq_iff_eq.mp hbeq)
            subst heq; rfl
      have hnotL_of_R : ∀ j : Fin rightIdxs.length,
          (List.finRange leftIdxs.length).find? (fun i' => leftIdxs.get i' == rightIdxs.get j) = none := by
        intro j
        refine List.find?_eq_none.mpr fun i' _ => ?_
        simp only [beq_iff_eq]; intro heq
        have h1 : (P.label (rightIdxs.get j)).val < n₁ :=
          of_decide_eq_true (heq ▸ (List.mem_filter.mp (List.get_mem leftIdxs i')).2)
        have h2 := (List.mem_filter.mp (List.get_mem rightIdxs j)).2
        have hnot : ¬ (P.label (rightIdxs.get j)).val < n₁ := by simpa using h2
        exact hnot h1
      refine ⟨c, ?_, fun k => ?_⟩
      · intro r hrf
        dsimp only [extX] at hrf
        by_cases hlt : (P.label r).val < n₁
        · simp only [hlt, ↓reduceDIte] at hrf
          have hm : r ∈ leftIdxs := List.mem_filter.mpr ⟨List.mem_finRange r, decide_eq_true hlt⟩
          obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hm
          have hr_eq : leftIdxs.get ⟨idx, hidx⟩ = r := hget
          dsimp only [c]; rw [← hr_eq, hfindL ⟨idx, hidx⟩]
          apply hsuppL ⟨idx, hidx⟩
          dsimp only [base]
          convert hrf using 2
          exact Fin.ext (congrArg (fun u => (P.label u).val) hr_eq)
        · simp only [hlt, ↓reduceDIte] at hrf; cases hrf
      · let SL : Finset (Fin P.rows) := Finset.univ.filter fun r => (P.label r).val < n₁
        let SR : Finset (Fin P.rows) := Finset.univ.filter fun r => ¬ (P.label r).val < n₁
        have hsplit : (∑ r : Fin P.rows, c r * P.mat r k) =
            (∑ r ∈ SL, c r * P.mat r k) + (∑ r ∈ SR, c r * P.mat r k) := by
          rw [← Finset.sum_union]
          · congr 1; ext r
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, SL, SR]
            tauto
          · rw [Finset.disjoint_left]; intro r h1 h2
            exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        have hSL_eq : (∑ r ∈ SL, c r * P.mat r k) = ∑ i : Fin leftIdxs.length, cL i * base.mat i k := by
          have hSL_to : SL = leftIdxs.toFinset := by ext r; simp [SL, leftIdxs]
          rw [hSL_to]
          symm
          refine Finset.sum_bij (fun i _ => leftIdxs.get i) ?_ ?_ ?_ ?_
          · intro i _; exact List.mem_toFinset.mpr (List.get_mem leftIdxs i)
          · intro i₁ _ i₂ _ heq; exact (List.nodup_iff_injective_get.mp hndL) heq
          · intro r hr
            obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hr)
            exact ⟨⟨idx, hidx⟩, Finset.mem_univ _, hget⟩
          · intro i _; dsimp only [c, base]; rw [hfindL i]
        have hSR_eq : (∑ r ∈ SR, c r * P.mat r k) = ∑ j : Fin rightIdxs.length, cR j * alwaysRows j k := by
          have hSR_to : SR = rightIdxs.toFinset := by ext r; simp [SR, rightIdxs]
          rw [hSR_to]
          symm
          refine Finset.sum_bij (fun j _ => rightIdxs.get j) ?_ ?_ ?_ ?_
          · intro j _; exact List.mem_toFinset.mpr (List.get_mem rightIdxs j)
          · intro j₁ _ j₂ _ heq; exact (List.nodup_iff_injective_get.mp hndR) heq
          · intro r hr
            obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hr)
            exact ⟨⟨idx, hidx⟩, Finset.mem_univ _, hget⟩
          · intro j _; dsimp only [c, alwaysRows]; rw [hnotL_of_R j, hfindR j]
        rw [hsplit, hSL_eq, hSR_eq]; exact hspan k
    · rintro ⟨c, hsupp, hspan⟩
      refine ⟨fun i => c (leftIdxs.get i), fun j => c (rightIdxs.get j), ?_, fun k => ?_⟩
      · intro i hf
        apply hsupp (leftIdxs.get i)
        have hlt : (P.label (leftIdxs.get i)).val < n₁ :=
          of_decide_eq_true (List.mem_filter.mp (List.get_mem leftIdxs i)).2
        dsimp only [extX]; simp only [hlt, ↓reduceDIte]; exact hf
      · let SL : Finset (Fin P.rows) := Finset.univ.filter fun r => (P.label r).val < n₁
        let SR : Finset (Fin P.rows) := Finset.univ.filter fun r => ¬ (P.label r).val < n₁
        have hsplit : (∑ r : Fin P.rows, c r * P.mat r k) =
            (∑ r ∈ SL, c r * P.mat r k) + (∑ r ∈ SR, c r * P.mat r k) := by
          rw [← Finset.sum_union]
          · congr 1; ext r
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, SL, SR]
            tauto
          · rw [Finset.disjoint_left]; intro r h1 h2
            exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        have hSL_eq : (∑ i : Fin leftIdxs.length, c (leftIdxs.get i) * base.mat i k) =
            ∑ r ∈ SL, c r * P.mat r k := by
          refine Finset.sum_bij (fun i _ => leftIdxs.get i) ?_ ?_ ?_ ?_
          · intro i _
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              of_decide_eq_true (List.mem_filter.mp (List.get_mem leftIdxs i)).2⟩
          · intro i₁ _ i₂ _ heq; exact (List.nodup_iff_injective_get.mp hndL) heq
          · intro r hr
            have hm : r ∈ leftIdxs := List.mem_filter.mpr
              ⟨List.mem_finRange r, decide_eq_true (Finset.mem_filter.mp hr).2⟩
            obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hm
            exact ⟨⟨idx, hidx⟩, Finset.mem_univ _, hget⟩
          · intro _ _; rfl
        have hSR_eq : (∑ j : Fin rightIdxs.length, c (rightIdxs.get j) * alwaysRows j k) =
            ∑ r ∈ SR, c r * P.mat r k := by
          refine Finset.sum_bij (fun j _ => rightIdxs.get j) ?_ ?_ ?_ ?_
          · intro j _
            have h2 := (List.mem_filter.mp (List.get_mem rightIdxs j)).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using h2⟩
          · intro j₁ _ j₂ _ heq; exact (List.nodup_iff_injective_get.mp hndR) heq
          · intro r hr
            have hm : r ∈ rightIdxs := List.mem_filter.mpr
              ⟨List.mem_finRange r, by simp [(Finset.mem_filter.mp hr).2]⟩
            obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hm
            exact ⟨⟨idx, hidx⟩, Finset.mem_univ _, hget⟩
          · intro _ _; rfl
        rw [hSL_eq, hSR_eq, ← hsplit]; exact hspan k
  have hQsz : Q.size ≤ P.size := by
    rw [hQ.1]
    exact le_trans (List.length_filter_le _ _) (by simp [MonotoneSpanProgram.size])
  exact le_trans (minMSPSize_le_of_computes hQcomp) hQsz

/-- Symmetric restriction bound on the right factor of `disjointAndFn f g`. -/
theorem minMSPSize_right_le_disjointAnd {F : Type} [Field F] {n₁ n₂ : Nat}
    {f : Assignment n₁ → Bool} {g : Assignment n₂ → Bool}
    (hf : IsMonotoneFn f) (hg : IsMonotoneFn g) (hf1 : f (fun _ => true) = true) :
    minMSPSize F g ≤ minMSPSize F (disjointAndFn f g) := by
  classical
  have hmono : IsMonotoneFn (disjointAndFn f g) := fun u v hle hu => by
    dsimp only [disjointAndFn] at hu ⊢
    obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp hu
    rw [hf _ _ (fun i => hle (Fin.castAdd n₂ i)) h1, hg _ _ (fun j => hle (Fin.natAdd n₁ j)) h2]
    rfl
  refine le_minMSPSize_of_lb hmono fun P hP => ?_
  let swapInv : Fin (n₁ + n₂) → Fin (n₂ + n₁) := fun v =>
    if hv : v.val < n₁ then Fin.natAdd n₂ ⟨v.val, hv⟩
    else Fin.castAdd n₁ ⟨v.val - n₁, by omega⟩
  let Pswap : MonotoneSpanProgram F (n₂ + n₁) :=
    { rows := P.rows, cols := P.cols, label := fun r => swapInv (P.label r),
      mat := P.mat, target := P.target }
  have hPswap : MSPComputes Pswap (disjointAndFn g f) := by
    intro y
    let x : Assignment (n₁ + n₂) := fun v => y (swapInv v)
    have hacc : mspAccepts Pswap y ↔ mspAccepts P x := by
      simp [mspAccepts, Pswap, x]
    rw [hacc, hP x]
    have hxL : (fun i : Fin n₁ => x (Fin.castAdd n₂ i)) = fun i => y (Fin.natAdd n₂ i) := by
      funext i; dsimp only [x, swapInv]; simp [Fin.val_castAdd, i.isLt]
    have hxR : (fun j : Fin n₂ => x (Fin.natAdd n₁ j)) = fun j => y (Fin.castAdd n₁ j) := by
      funext j; dsimp only [x, swapInv]
      have hnot : ¬ (n₁ + j.val < n₁) := by omega
      simp [Fin.val_natAdd, hnot]
    dsimp only [disjointAndFn]; rw [hxL, hxR, Bool.and_comm]
  have hle := minMSPSize_left_le_disjointAnd (F := F) hg hf hf1
  exact le_trans hle (minMSPSize_le_of_computes hPswap)

/-- Number of input variables of the explicit all-field hard monotone access structure
`bwAllFieldHardFn n := disjointAndFn (bwFn 2 n) (bwFn 3 n)`. -/
abbrev bwAllFieldVars (n : Nat) : Nat :=
  bwVars 2 n + bwVars 3 n

/-- Explicit valid monotone access structure `f_2 ∧ f_3` separating `Mod_2 L ∧ Mod_3 L ⊆ NC²`
and `QuasiLinearSS` from `mSP_F` / `LSSS_F` over EVERY field `F`. -/
noncomputable def bwAllFieldHardFn (n : Nat) : Assignment (bwAllFieldVars n) → Bool :=
  disjointAndFn (bwFn 2 n) (bwFn 3 n)

/-- `bwAllFieldHardFn n` is a valid monotone access structure for every `n`. -/
theorem bwAllFieldHardFn_isValidAccessStructure (n : Nat) :
    IsValidAccessStructure (bwAllFieldHardFn n) :=
  disjointAndFn_isValidAccessStructure
    (bwFn_isValidAccessStructure 2 n).1 (bwFn_isValidAccessStructure 3 n).1

/-- **Beimel–Weinreb (2003/2005) Explicit `Mod_2 L ∧ Mod_3 L ⊆ NC²` All-Field `mSP` Separation
(`beimel_weinreb_nc2_all_field_msp_separation`):**
1. **Polynomial `Mod_2 L ∧ Mod_3 L` upper bound:** `bwAllFieldHardFn n` (on `O(n)` variables) is
   computed by the conjunction of a polynomial-size `ModPBP (ZMod 2)` and a polynomial-size
   `ModPBP (ZMod 3)` (hence lies in uniform `NC² / poly ⊆ P / poly`);
2. **Unconditional strongly exponential all-field `mSP_F` & `LSSS_F` lower bound:** over **EVERY**
   field `F` (arbitrary prime OR zero characteristic), for all `n ≥ 1800000000`,
   `2 ^ (n / 4) ≤ minMSPSize F (bwAllFieldHardFn n) = minLSSSSize F (bwAllFieldHardFn n)`,
   and for every degree `k`, eventually `(bwAllFieldVars n) ^ k < minMSPSize F (bwAllFieldHardFn n)`. -/
theorem beimel_weinreb_nc2_all_field_msp_separation :
    (∃ C_v C_bp : Nat,
      (∀ n, bwAllFieldVars n ≤ C_v * (n + 2)) ∧
      (∀ n, ∃ (B₂ : ModPBP (ZMod 2) (bwVars 2 n)) (B₃ : ModPBP (ZMod 3) (bwVars 3 n)),
        B₂.size + B₃.size ≤ C_bp * (n + 2) ^ 22 ∧
        ∀ z : Assignment (bwAllFieldVars n),
          (B₂.Accepts (fun i => z (Fin.castAdd (bwVars 3 n) i)) ∧
           B₃.Accepts (fun j => z (Fin.natAdd (bwVars 2 n) j))) ↔
          bwAllFieldHardFn n z = true)) ∧
    (∀ (F : Type) [Field F],
      (∀ n ≥ 1800000000,
        2 ^ (n / 4) ≤ minMSPSize F (bwAllFieldHardFn n) ∧
        2 ^ (n / 4) ≤ minLSSSSize F (bwAllFieldHardFn n)) ∧
      (∀ k : Nat, ∃ n₀ : Nat, ∀ n ≥ n₀,
        (bwAllFieldVars n) ^ k < minMSPSize F (bwAllFieldHardFn n))) := by
  obtain ⟨Cv2, _, hCv2, _⟩ := bwFn_zmodP_poly_ub 2
  obtain ⟨Cv3, _, hCv3, _⟩ := bwFn_zmodP_poly_ub 3
  obtain ⟨Cbp2, hbp2⟩ := bwFn_modPL_poly_ub 2
  obtain ⟨Cbp3, hbp3⟩ := bwFn_modPL_poly_ub 3
  have hCv_all : ∀ n, bwAllFieldVars n ≤ (Cv2 + Cv3) * (n + 2) := fun n => by
    dsimp only [bwAllFieldVars]
    calc bwVars 2 n + bwVars 3 n ≤ Cv2 * (n + 2) + Cv3 * (n + 2) := Nat.add_le_add (hCv2 n) (hCv3 n)
      _ = (Cv2 + Cv3) * (n + 2) := by ring
  refine ⟨⟨Cv2 + Cv3, Cbp2 + Cbp3, hCv_all, fun n => ?_⟩, fun F _ => ?_⟩
  · obtain ⟨B₂, hB₂sz, hB₂acc⟩ := hbp2 n
    obtain ⟨B₃, hB₃sz, hB₃acc⟩ := hbp3 n
    refine ⟨B₂, B₃, ?_, fun z => ?_⟩
    · calc B₂.size + B₃.size ≤ Cbp2 * (n + 2) ^ 22 + Cbp3 * (n + 2) ^ 22 :=
            Nat.add_le_add hB₂sz hB₃sz
        _ = (Cbp2 + Cbp3) * (n + 2) ^ 22 := by ring
    · rw [hB₂acc, hB₃acc]
      dsimp only [bwAllFieldHardFn, disjointAndFn]
      rw [Bool.and_eq_true]
  · have hlb_exp : ∀ n ≥ 1800000000, 2 ^ (n / 4) ≤ minMSPSize F (bwAllFieldHardFn n) := by
      intro n hn
      by_cases h2 : (2 : F) ≠ 0
      · have h2lb := bwFn_exp_msp_lb 2 F h2 n (by omega)
        have hmono := minMSPSize_left_le_disjointAnd (F := F)
          (bwFn_isValidAccessStructure 2 n).1.1 (bwFn_isValidAccessStructure 3 n).1.1
          (bwFn_isValidAccessStructure 3 n).2
        exact le_trans h2lb hmono
      · push Not at h2
        have h3 : (3 : F) ≠ 0 := by
          intro h30
          have h10 : (1 : F) = 0 := by
            have : (3 : F) = (2 : F) + 1 := by norm_num
            rw [h2, zero_add] at this; exact this.symm.trans h30
          exact one_ne_zero h10
        have h3lb := bwFn_exp_msp_lb 3 F h3 n (by omega)
        have hmono := minMSPSize_right_le_disjointAnd (F := F)
          (bwFn_isValidAccessStructure 2 n).1.1 (bwFn_isValidAccessStructure 3 n).1.1
          (bwFn_isValidAccessStructure 2 n).2
        exact le_trans h3lb hmono
    refine ⟨fun n hn => ?_, fun k => ?_⟩
    · have hm := hlb_exp n hn
      rw [minLSSSSize_eq_minMSPSize (bwAllFieldHardFn_isValidAccessStructure n)]
      exact ⟨hm, hm⟩
    · obtain ⟨n₁, hn₁⟩ := poly_lt_two_pow_div4 (Cv2 + Cv3) k
      refine ⟨max n₁ 1800000000, fun n hn => ?_⟩
      have h1 := hn₁ n (le_trans (le_max_left _ _) hn)
      have h2 := hlb_exp n (le_trans (le_max_right _ _) hn)
      exact lt_of_le_of_lt (Nat.pow_le_pow_left (hCv_all n) k) (lt_of_lt_of_le h1 h2)

/-- **Beimel–Ishai (2005) Quasi-Linear Secret-Sharing Scheme (`QuasiLinearSS n`):**
A 2-field additive-splitting secret-sharing scheme for 1-bit secrets `s : Bool` combining an
`LSSS (ZMod 2) n` sharing a random mask bit `r` and an `LSSS (ZMod 3) n` sharing `xor s r`. -/
structure QuasiLinearSS (n : Nat) where
  -- Linear secret-sharing component over `𝔽₂` sharing the mask bit `r`.
  scheme2 : LSSS (ZMod 2) n
  -- Linear secret-sharing component over `𝔽₃` sharing `xor s r`.
  scheme3 : LSSS (ZMod 3) n

/-- Total bit-length of all shares distributed by a `QuasiLinearSS n` (`1` bit per `𝔽₂` share,
`2` bits per `𝔽₃` share). -/
def QuasiLinearSS.bitSize {n : Nat} (Q : QuasiLinearSS n) : Nat :=
  Q.scheme2.size + 2 * Q.scheme3.size

/-- Randomness space of a `QuasiLinearSS n`: mask bit `r : Bool` plus both LSSS randomness vectors. -/
abbrev QuasiLinearSS.Rand {n : Nat} (Q : QuasiLinearSS n) : Type :=
  Bool × (Fin Q.scheme2.randDim → ZMod 2) × (Fin Q.scheme3.randDim → ZMod 3)

/-- Share view observed by coalition `u : Assignment n` under `Q.dealView u s rand`:
values of all `𝔽₂` and `𝔽₃` shares owned by parties in `u` (and `0` outside `u`). -/
def QuasiLinearSS.dealView {n : Nat} (Q : QuasiLinearSS n) (u : Assignment n)
    (s : Bool) (rand : Q.Rand) : (Fin Q.scheme2.shares → ZMod 2) × (Fin Q.scheme3.shares → ZMod 3) :=
  let r := rand.1
  let s₂ : ZMod 2 := if r then 1 else 0
  let s₃ : ZMod 3 := if xor s r then 1 else 0
  (fun j => if u (Q.scheme2.owner j) then Q.scheme2.deal s₂ rand.2.1 j else 0,
   fun j => if u (Q.scheme3.owner j) then Q.scheme3.deal s₃ rand.2.2 j else 0)

/-- Reconstruction property for `QuasiLinearSS` on coalition `u`: a deterministic function of
coalition `u`'s share view recovers every 1-bit secret `s` across all randomness. -/
def QuasiLinearSS.Reconstructs {n : Nat} (Q : QuasiLinearSS n) (u : Assignment n) : Prop :=
  ∃ rec : ((Fin Q.scheme2.shares → ZMod 2) × (Fin Q.scheme3.shares → ZMod 3)) → Bool,
    ∀ (s : Bool) (rand : Q.Rand), rec (Q.dealView u s rand) = s

/-- Exact counting perfect privacy for `QuasiLinearSS` on unauthorized coalition `u`: every
possible share view `v` occurs with the EXACT same multiplicity under `s = false` and `s = true`. -/
def QuasiLinearSS.PerfectlyPrivate {n : Nat} (Q : QuasiLinearSS n) (u : Assignment n) : Prop :=
  ∀ v : (Fin Q.scheme2.shares → ZMod 2) × (Fin Q.scheme3.shares → ZMod 3),
    (Finset.univ.filter fun rand : Q.Rand => Q.dealView u false rand = v).card =
    (Finset.univ.filter fun rand : Q.Rand => Q.dealView u true rand = v).card

/-- `Q` realizes access structure `f` when every authorized coalition reconstructs `s` and every
unauthorized coalition enjoys exact counting perfect privacy. -/
def QuasiLinearSS.Realizes {n : Nat} (Q : QuasiLinearSS n) (f : Assignment n → Bool) : Prop :=
  ∀ u : Assignment n, (f u = true → Q.Reconstructs u) ∧ (f u = false → Q.PerfectlyPrivate u)

/-- **Exact Reconstruction & Counting Perfect Privacy of `QuasiLinearSS`
(`quasiLinearSS_realizes_of_components`):**
If `Q.scheme2` realizes `f₂` and `Q.scheme3` realizes `f₃`, then `Q` realizes `fun u => f₂ u && f₃ u`
with deterministic reconstruction and exact counting perfect privacy. -/
theorem quasiLinearSS_realizes_of_components {n : Nat} (Q : QuasiLinearSS n)
    {f₂ f₃ : Assignment n → Bool}
    (h₂ : Q.scheme2.Realizes f₂) (h₃ : Q.scheme3.Realizes f₃) :
    Q.Realizes (fun u => f₂ u && f₃ u) := by
  classical
  intro u
  constructor
  · intro htrue
    obtain ⟨hf2, hf3⟩ := Bool.and_eq_true _ _ |>.mp htrue
    obtain ⟨lam₂, hsupp₂, hrec₂⟩ := (h₂ u).1 hf2
    obtain ⟨lam₃, hsupp₃, hrec₃⟩ := (h₃ u).1 hf3
    refine ⟨fun v =>
        let rRec := decide ((∑ j : Fin Q.scheme2.shares, lam₂ j * v.1 j) = 1)
        let xRec := decide ((∑ j : Fin Q.scheme3.shares, lam₃ j * v.2 j) = 1)
        xor xRec rRec,
      fun s ⟨r, ρ₂, ρ₃⟩ => ?_⟩
    have hsum2 : (∑ j : Fin Q.scheme2.shares,
        lam₂ j * (Q.dealView u s (r, ρ₂, ρ₃)).1 j) = if r then (1 : ZMod 2) else 0 := by
      rw [← hrec₂ (if r then 1 else 0) ρ₂]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [QuasiLinearSS.dealView]
      cases hu : u (Q.scheme2.owner j) with
      | true => simp
      | false => rw [hsupp₂ j hu, zero_mul, zero_mul]
    have hsum3 : (∑ j : Fin Q.scheme3.shares,
        lam₃ j * (Q.dealView u s (r, ρ₂, ρ₃)).2 j) = if xor s r then (1 : ZMod 3) else 0 := by
      rw [← hrec₃ (if xor s r then 1 else 0) ρ₃]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [QuasiLinearSS.dealView]
      cases hu : u (Q.scheme3.owner j) with
      | true => simp
      | false => rw [hsupp₃ j hu, zero_mul, zero_mul]
    dsimp only
    rw [hsum2, hsum3]
    cases s <;> cases r <;> decide
  · intro hfalse v
    have hor : f₂ u = false ∨ f₃ u = false := by
      cases h2v : f₂ u <;> cases h3v : f₃ u <;> simp_all
    rcases hor with hf2 | hf3
    · -- `scheme2` is perfectly private on `u`: flip `r ↦ !r` and shift `ρ₂`!
      have hpriv2 := (h₂ u).2 hf2
      obtain ⟨w₂, hw₂⟩ := (PNP.Gal01SpanSizeCharCore.lsss_perfectlyPrivate_iff_dual Q.scheme2 u).mp hpriv2
      -- Note `w₂` satisfies `secretCoeff j + ∑ k, randCoeff j k * w₂ k = 0` on `u`.
      refine Finset.card_bij
        (fun rand _ => (!rand.1, fun k => rand.2.1 k + w₂ k, rand.2.2)) ?_ ?_ ?_
      · intro ⟨r, ρ₂, ρ₃⟩ hmem
        have hv_eq := (Finset.mem_filter.mp hmem).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← hv_eq]
        refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
        · dsimp only [QuasiLinearSS.dealView]
          cases hu : u (Q.scheme2.owner j) with
          | false => rfl
          | true =>
              simp only [↓reduceIte, LSSS.deal]
              have hs_eq : (if !r then (1 : ZMod 2) else 0) = (if r then (1 : ZMod 2) else 0) + 1 := by
                cases r <;> decide
              rw [hs_eq]
              have hshift : Q.scheme2.secretCoeff j * ((if r then (1 : ZMod 2) else 0) + 1) +
                  ∑ k : Fin Q.scheme2.randDim, Q.scheme2.randCoeff j k * (ρ₂ k + w₂ k) =
                  (Q.scheme2.secretCoeff j * (if r then 1 else 0) +
                    ∑ k : Fin Q.scheme2.randDim, Q.scheme2.randCoeff j k * ρ₂ k) +
                  (Q.scheme2.secretCoeff j +
                    ∑ k : Fin Q.scheme2.randDim, Q.scheme2.randCoeff j k * w₂ k) := by
                simp_rw [mul_add, Finset.sum_add_distrib]; ring
              rw [hshift, hw₂ j hu, add_zero]
        · dsimp only [QuasiLinearSS.dealView]
          have hxor : xor true (!r) = xor false r := by cases r <;> rfl
          rw [hxor]
      · intro ⟨r₁, ρ₂₁, ρ₃₁⟩ _ ⟨r₂, ρ₂₂, ρ₃₂⟩ _ heq
        simp only [Prod.mk.injEq] at heq
        refine Prod.ext (by cases r₁ <;> cases r₂ <;> simp_all)
          (Prod.ext (funext fun k => by
            have := congrFun heq.2.1 k; linear_combination this) heq.2.2)
      · intro ⟨r, ρ₂, ρ₃⟩ hmem
        have hv_eq := (Finset.mem_filter.mp hmem).2
        refine ⟨(!r, fun k => ρ₂ k - w₂ k, ρ₃), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [← hv_eq]
          refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
          · dsimp only [QuasiLinearSS.dealView]
            cases hu : u (Q.scheme2.owner j) with
            | false => rfl
            | true =>
                simp only [↓reduceIte, LSSS.deal]
                have hs_eq : (if !r then (1 : ZMod 2) else 0) = (if r then (1 : ZMod 2) else 0) - 1 := by
                  cases r <;> decide
                rw [hs_eq]
                have hshift : Q.scheme2.secretCoeff j * ((if r then (1 : ZMod 2) else 0) - 1) +
                    ∑ k : Fin Q.scheme2.randDim, Q.scheme2.randCoeff j k * (ρ₂ k - w₂ k) =
                    (Q.scheme2.secretCoeff j * (if r then 1 else 0) +
                      ∑ k : Fin Q.scheme2.randDim, Q.scheme2.randCoeff j k * ρ₂ k) -
                    (Q.scheme2.secretCoeff j +
                      ∑ k : Fin Q.scheme2.randDim, Q.scheme2.randCoeff j k * w₂ k) := by
                  simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
                rw [hshift, hw₂ j hu, sub_zero]
          · dsimp only [QuasiLinearSS.dealView]
            have hxor : xor false (!r) = xor true r := by cases r <;> rfl
            rw [hxor]
        · refine Prod.ext (by simp) (Prod.ext (funext fun k => by ring) rfl)
    · -- `scheme3` is perfectly private on `u`: keep `(r, ρ₂)` fixed and shift `ρ₃` by `δ(r) • w₃`!
      have hpriv3 := (h₃ u).2 hf3
      obtain ⟨w₃, hw₃⟩ := (PNP.Gal01SpanSizeCharCore.lsss_perfectlyPrivate_iff_dual Q.scheme3 u).mp hpriv3
      let δ (r : Bool) : ZMod 3 :=
        (if xor true r then (1 : ZMod 3) else 0) - (if xor false r then (1 : ZMod 3) else 0)
      refine Finset.card_bij
        (fun rand _ => (rand.1, rand.2.1, fun k => rand.2.2 k + δ rand.1 * w₃ k)) ?_ ?_ ?_
      · intro ⟨r, ρ₂, ρ₃⟩ hmem
        have hv_eq := (Finset.mem_filter.mp hmem).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← hv_eq]
        refine Prod.ext rfl (funext fun j => ?_)
        dsimp only [QuasiLinearSS.dealView]
        cases hu : u (Q.scheme3.owner j) with
        | false => rfl
        | true =>
            simp only [↓reduceIte, LSSS.deal]
            have hs_eq : (if xor true r then (1 : ZMod 3) else 0) =
                (if xor false r then (1 : ZMod 3) else 0) + δ r := by
              dsimp only [δ]; ring
            rw [hs_eq]
            have hshift : Q.scheme3.secretCoeff j * ((if xor false r then (1 : ZMod 3) else 0) + δ r) +
                ∑ k : Fin Q.scheme3.randDim, Q.scheme3.randCoeff j k * (ρ₃ k + δ r * w₃ k) =
                (Q.scheme3.secretCoeff j * (if xor false r then 1 else 0) +
                  ∑ k : Fin Q.scheme3.randDim, Q.scheme3.randCoeff j k * ρ₃ k) +
                δ r * (Q.scheme3.secretCoeff j +
                  ∑ k : Fin Q.scheme3.randDim, Q.scheme3.randCoeff j k * w₃ k) := by
              simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]; ring_nf
            rw [hshift, hw₃ j hu, mul_zero, add_zero]
      · intro ⟨r₁, ρ₂₁, ρ₃₁⟩ _ ⟨r₂, ρ₂₂, ρ₃₂⟩ _ heq
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, h3eq⟩
        exact Prod.ext rfl (Prod.ext rfl (funext fun k => by
          have := congrFun h3eq k; linear_combination this))
      · intro ⟨r, ρ₂, ρ₃⟩ hmem
        have hv_eq := (Finset.mem_filter.mp hmem).2
        refine ⟨(r, ρ₂, fun k => ρ₃ k - δ r * w₃ k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [← hv_eq]
          refine Prod.ext rfl (funext fun j => ?_)
          dsimp only [QuasiLinearSS.dealView]
          cases hu : u (Q.scheme3.owner j) with
          | false => rfl
          | true =>
              simp only [↓reduceIte, LSSS.deal]
              have hs_eq : (if xor false r then (1 : ZMod 3) else 0) =
                  (if xor true r then (1 : ZMod 3) else 0) - δ r := by
                dsimp only [δ]; ring
              rw [hs_eq]
              have hshift : Q.scheme3.secretCoeff j * ((if xor true r then (1 : ZMod 3) else 0) - δ r) +
                  ∑ k : Fin Q.scheme3.randDim, Q.scheme3.randCoeff j k * (ρ₃ k - δ r * w₃ k) =
                  (Q.scheme3.secretCoeff j * (if xor true r then 1 else 0) +
                    ∑ k : Fin Q.scheme3.randDim, Q.scheme3.randCoeff j k * ρ₃ k) -
                  δ r * (Q.scheme3.secretCoeff j +
                    ∑ k : Fin Q.scheme3.randDim, Q.scheme3.randCoeff j k * w₃ k) := by
                have hmul_eq :
                    (∑ k : Fin Q.scheme3.randDim, Q.scheme3.randCoeff j k * (δ r * w₃ k)) =
                    ∑ k : Fin Q.scheme3.randDim, δ r * (Q.scheme3.randCoeff j k * w₃ k) :=
                  Finset.sum_congr rfl fun k _ => by ring
                simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.mul_sum, ← hmul_eq]
                ring
              rw [hshift, hw₃ j hu, mul_zero, sub_zero]
        · exact Prod.ext rfl (Prod.ext rfl (funext fun k => by ring))

/-- Embed an `LSSS F n₁` into `n₁ + n₂` parties via `Fin.castAdd n₂`. -/
def embedLSSSLeft {F : Type} [Field F] {n₁ n₂ : Nat} (L : LSSS F n₁) : LSSS F (n₁ + n₂) where
  shares := L.shares
  randDim := L.randDim
  owner := fun j => Fin.castAdd n₂ (L.owner j)
  secretCoeff := L.secretCoeff
  randCoeff := L.randCoeff

/-- Embed an `LSSS F n₂` into `n₁ + n₂` parties via `Fin.natAdd n₁`. -/
def embedLSSSRight {F : Type} [Field F] {n₁ n₂ : Nat} (L : LSSS F n₂) : LSSS F (n₁ + n₂) where
  shares := L.shares
  randDim := L.randDim
  owner := fun j => Fin.natAdd n₁ (L.owner j)
  secretCoeff := L.secretCoeff
  randCoeff := L.randCoeff

/-- **Beimel–Ishai (2005) Exponential `QuasiLinearSS ⊋ LSSS` Separation
(`beimel_ishai_quasiLinear_vs_lsss_separation`):**
1. `bwAllFieldHardFn n` (on `O(n)` parties) admits a `QuasiLinearSS` with cubic total share
   bit-size `O(n ^ 3)` (`realizing` the access structure with exact reconstruction and counting
   perfect privacy);
2. Yet over **EVERY** field `F`, EVERY linear secret-sharing scheme (`LSSS F`) realizing
   `bwAllFieldHardFn n` requires strongly exponential `2 ^ (n / 4)` total shares (exceeding
   `(bwAllFieldVars n) ^ k` for every `k`). -/
theorem beimel_ishai_quasiLinear_vs_lsss_separation :
    (∃ C_q : Nat, ∀ n : Nat, ∃ Q : QuasiLinearSS (bwAllFieldVars n),
      Q.Realizes (bwAllFieldHardFn n) ∧ Q.bitSize ≤ C_q * (n + 2) ^ 3) ∧
    (∀ (F : Type) [Field F],
      (∀ n ≥ 1800000000, 2 ^ (n / 4) ≤ minLSSSSize F (bwAllFieldHardFn n)) ∧
      (∀ k : Nat, ∃ n₀ : Nat, ∀ n ≥ n₀,
        (bwAllFieldVars n) ^ k < minLSSSSize F (bwAllFieldHardFn n))) := by
  obtain ⟨_, C₂, _, hC₂⟩ := bwFn_zmodP_poly_ub 2
  obtain ⟨_, C₃, _, hC₃⟩ := bwFn_zmodP_poly_ub 3
  refine ⟨⟨C₂ + 2 * C₃, fun n => ?_⟩, fun F _ => ?_⟩
  · have hm2 : ∃ m, PNP.MonotoneSpanProgramAndKWCore.MSPSizeLE (ZMod 2) (bwFn 2 n) m :=
      ⟨(bwUBMSP 2 n).size, bwUBMSP 2 n, (bwUBMSP_spec 2 n).1, le_rfl⟩
    have hm3 : ∃ m, PNP.MonotoneSpanProgramAndKWCore.MSPSizeLE (ZMod 3) (bwFn 3 n) m :=
      ⟨(bwUBMSP 3 n).size, bwUBMSP 3 n, (bwUBMSP_spec 3 n).1, le_rfl⟩
    have hl2 : PNP.Gal01SpanSizeCharCore.LSSSSizeLE (ZMod 2) (bwFn 2 n) (minMSPSize (ZMod 2) (bwFn 2 n)) :=
      (lsssSizeLE_iff_mspSizeLE (bwFn_isValidAccessStructure 2 n).1 _).mpr (Nat.sInf_mem hm2)
    have hl3 : PNP.Gal01SpanSizeCharCore.LSSSSizeLE (ZMod 3) (bwFn 3 n) (minMSPSize (ZMod 3) (bwFn 3 n)) :=
      (lsssSizeLE_iff_mspSizeLE (bwFn_isValidAccessStructure 3 n).1 _).mpr (Nat.sInf_mem hm3)
    obtain ⟨L₂, hL₂real, hL₂sz⟩ := hl2
    obtain ⟨L₃, hL₃real, hL₃sz⟩ := hl3
    let Q : QuasiLinearSS (bwAllFieldVars n) :=
      { scheme2 := embedLSSSLeft L₂, scheme3 := embedLSSSRight L₃ }
    have hQ2 : Q.scheme2.Realizes (fun z => bwFn 2 n (fun i => z (Fin.castAdd (bwVars 3 n) i))) := by
      intro u
      have h := hL₂real (fun i => u (Fin.castAdd (bwVars 3 n) i))
      exact ⟨fun ht => h.1 ht, fun hf => h.2 hf⟩
    have hQ3 : Q.scheme3.Realizes (fun z => bwFn 3 n (fun j => z (Fin.natAdd (bwVars 2 n) j))) := by
      intro u
      have h := hL₃real (fun j => u (Fin.natAdd (bwVars 2 n) j))
      exact ⟨fun ht => h.1 ht, fun hf => h.2 hf⟩
    refine ⟨Q, quasiLinearSS_realizes_of_components Q hQ2 hQ3, ?_⟩
    dsimp only [QuasiLinearSS.bitSize, Q, embedLSSSLeft, embedLSSSRight, LSSS.size]
    calc L₂.shares + 2 * L₃.shares
        ≤ minMSPSize (ZMod 2) (bwFn 2 n) + 2 * minMSPSize (ZMod 3) (bwFn 3 n) :=
          Nat.add_le_add hL₂sz (Nat.mul_le_mul_left 2 hL₃sz)
      _ ≤ C₂ * (n + 2) ^ 3 + 2 * (C₃ * (n + 2) ^ 3) :=
          Nat.add_le_add (hC₂ n) (Nat.mul_le_mul_left 2 (hC₃ n))
      _ = (C₂ + 2 * C₃) * (n + 2) ^ 3 := by ring
  · have hall := beimel_weinreb_nc2_all_field_msp_separation.2 F
    refine ⟨fun n hn => (hall.1 n hn).2, fun k => ?_⟩
    obtain ⟨n₀, hn₀⟩ := hall.2 k
    refine ⟨n₀, fun n hn => ?_⟩
    rw [minLSSSSize_eq_minMSPSize (bwAllFieldHardFn_isValidAccessStructure n)]
    exact hn₀ n hn

/-! ## Section 5: Choice-Free `decide` Witnesses (`U_{2,3}` / `U_{2,4}` & Fano `𝔽₂` vs. `𝔽₃`) -/

/-- `2`-of-`3` threshold function (`U_{2,3}` matroid port): accepts iff at least `2` of `3` bits are `true`. -/
def threshold2of3 (x : Assignment 3) : Bool :=
  2 ≤ ((List.finRange 3).countP fun i => x i)

/-- `2`-of-`4` threshold function (`U_{2,4}` matroid port): accepts iff at least `2` of `4` bits are `true`. -/
def threshold2of4 (x : Assignment 4) : Bool :=
  2 ≤ ((List.finRange 4).countP fun i => x i)

/-- Direct computable `3`-row `2`-column mod-`q` span test for `U_{2,3}` (pure `Nat` arithmetic). -/
def span3x2 (q : Nat) (r0 r1 r2 tgt : Nat × Nat) (x : Assignment 3) : Bool :=
  (List.range q).any fun a =>
    (List.range q).any fun b =>
      (List.range q).any fun c =>
        let a' := if x 0 then a else 0
        let b' := if x 1 then b else 0
        let c' := if x 2 then c else 0
        ((a' * r0.1 + b' * r1.1 + c' * r2.1) % q == tgt.1 % q) &&
        ((a' * r0.2 + b' * r1.2 + c' * r2.2) % q == tgt.2 % q)

/-- Direct computable `4`-row `2`-column mod-`q` span test for `U_{2,4}` (pure `Nat` arithmetic). -/
def span4x2 (q : Nat) (r0 r1 r2 r3 tgt : Nat × Nat) (x : Assignment 4) : Bool :=
  (List.range q).any fun a =>
    (List.range q).any fun b =>
      (List.range q).any fun c =>
        (List.range q).any fun d =>
          let a' := if x 0 then a else 0
          let b' := if x 1 then b else 0
          let c' := if x 2 then c else 0
          let d' := if x 3 then d else 0
          ((a' * r0.1 + b' * r1.1 + c' * r2.1 + d' * r3.1) % q == tgt.1 % q) &&
          ((a' * r0.2 + b' * r1.2 + c' * r2.2 + d' * r3.2) % q == tgt.2 % q)

/-- Enumerate all `3`-bit Boolean assignments. -/
def allAssign3 : List (Assignment 3) :=
  (List.range 8).map fun m i => (m / 2 ^ i.val) % 2 == 1

/-- Enumerate all `4`-bit Boolean assignments. -/
def allAssign4 : List (Assignment 4) :=
  (List.range 16).map fun m i => (m / 2 ^ i.val) % 2 == 1

/-- Enumerate all `6`-bit Boolean assignments. -/
def allAssign6 : List (Assignment 6) :=
  (List.range 64).map fun m i => (m / 2 ^ i.val) % 2 == 1

/-- All `4` vectors in `𝔽₂²` encoded as `Nat × Nat` pairs modulo `2`. -/
def allVec2F2 : List (Nat × Nat) :=
  [(0, 0), (1, 0), (0, 1), (1, 1)]

/-- **Choice-Free `decide` Witness 4 (`u24_threshold_f3_vs_f2_witness`):**
Verifies with ZERO `Classical.choice` (`[propext]` only) that:
1. `threshold2of3` (`U_{2,3}`) admits an ideal `3`-row `2`-column `mSP` mod `3`
   (`(0,1), (1,1), (1,2)` with target `(1,0)`), yet NO `3`-row `2`-column `mSP` with target
   `(1,0)` mod `2` (checked exhaustively over all `4^3 = 64` row triples);
2. `threshold2of4` (`U_{2,4}`) admits an ideal `4`-row `2`-column `mSP` mod `5`
   (`(0,1), (1,1), (1,2), (1,3)` with target `(1,0)`), yet NO `4`-row `2`-column `mSP` with
   target `(1,0)` mod `2` (checked exhaustively over all `4^4 = 256` row quadruples). -/
theorem u24_threshold_f3_vs_f2_witness :
    (allAssign3.all fun x =>
      span3x2 3 (0, 1) (1, 1) (1, 2) (1, 0) x == threshold2of3 x) = true ∧
    (allVec2F2.all fun r0 => allVec2F2.all fun r1 => allVec2F2.all fun r2 =>
      !(allAssign3.all fun x => span3x2 2 r0 r1 r2 (1, 0) x == threshold2of3 x)) = true ∧
    (allAssign4.all fun x =>
      span4x2 5 (0, 1) (1, 1) (1, 2) (1, 3) (1, 0) x == threshold2of4 x) = true ∧
    (allVec2F2.all fun r0 => allVec2F2.all fun r1 => allVec2F2.all fun r2 => allVec2F2.all fun r3 =>
      !(allAssign4.all fun x => span4x2 2 r0 r1 r2 r3 (1, 0) x == threshold2of4 x)) = true := by
  decide

/-- Check whether `(1, 1, 1)` lies in the mod-`q` span of the unauthorized Fano triple
`{(0, 1, 1), (1, 0, 1), (1, 1, 0)}` using pure `Nat` modular arithmetic. -/
def fanoTripleSpansTarget (q : Nat) : Bool :=
  (List.range q).any fun a =>
    (List.range q).any fun b =>
      (List.range q).any fun c =>
        ((b + c) % q == 1) && ((a + c) % q == 1) && ((a + b) % q == 1)

/-- **Live `fanoAccessFn` `decide` Witness 5 (`fano_f2_vs_f3_coalition_witness`):**
Verifies by `decide` (with pure-`Nat` mod-`q` span evaluation on the unauthorized triple) that:
1. `fanoAccessFn` (`PNP.Gal01SuperpolyMonoSpanLBTheorem`) has exactly `41` authorized coalitions
   out of `64`;
2. The unauthorized Fano triple `{(0, 1, 1), (1, 0, 1), (1, 1, 0)}` does NOT span `(1, 1, 1)` over
   `ZMod 2` (`fanoTripleSpansTarget 2 = false`), yet DOES span `(1, 1, 1)` over `ZMod 3`
   (`fanoTripleSpansTarget 3 = true`, witnessed by `2 * (0,1,1) + 2 * (1,0,1) + 2 * (1,1,0) = (1,1,1)`). -/
theorem fano_f2_vs_f3_coalition_witness :
    allAssign6.countP (fun x => fanoAccessFn x) = 41 ∧
    fanoTripleSpansTarget 2 = false ∧
    fanoTripleSpansTarget 3 = true := by
  decide

end PNP.BeimelWeinreb05DistinctCharMSPSepCore
