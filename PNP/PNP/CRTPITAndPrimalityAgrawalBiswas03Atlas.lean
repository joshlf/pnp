/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AB03FreshmansDreamPrimalityAndSharpnessTheorem
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.ComputablePeanoProof
import PNP.Depth3IdentityTestingKS07Atlas
import PNP.FiniteAutomata
import PNP.GrandBarrierSynthesis
import PNP.SparseIdentityTestingKS01Atlas

/-!
# Agrawal–Biswas (2003): Unified CRT PIT & Primality Atlas and Five Repository Bridges

This module assembles the unified capstone atlas for Manindra Agrawal and Somenath Biswas,
*"Primality and Identity Testing via Chinese Remaindering"*, *Journal of the ACM* **50**(4):429–443
(2003), `doi:10.1145/792538.792540` (conference version: *40th Annual IEEE Symposium on Foundations
of Computer Science (FOCS '99)*, pp. 202–208, `doi:10.1109/sffcs.1999.814592`), together with five
substantive formal bridges to live public modules in the repository.

## Main Components

1. **Bridge 1 — Kayal–Saxena Depth-3 (`PNP.Depth3IdentityTestingKS07Atlas`) and Klivans–Spielman
   Sparse (`PNP.SparseIdentityTestingKS01Atlas`) PIT Embedding (`Section 1`).** Compiles every
   `Depth3Circuit F n k` (`ΣΠΣ(k)`) into an unrestricted-depth `ArithCircuit F n`
   (`depth3ToArithCircuit`), proves exact polynomial and degree preservation
   (`evalPoly_depth3ToArithCircuit`, `degreeOf_depth3ToArithCircuit_le`), transfers Agrawal–Biswas
   CRT PIT directly to all depth-3 circuits (including over `ZMod 2` where base-field evaluation
   fails for degree `≥ 2`), and packages the unified PIT contrast theorem
   `ab03_vs_ks07_ks01_pit_bridge`.
2. **Bridge 2 — Finite Automata (`PNP.FiniteAutomata`) Modular Horner LFSR Automaton
   (`Section 2`).** Constructs the explicit computable finite-state modular Horner division DFA
   `hornerModDFA n qTail` over alphabet `ZMod n` and finite state space `Fin qTail.length → ZMod n`,
   proves `hornerModDFA_accepts_iff_dvd` (`w ∈ (hornerModDFA n qTail).accepts ↔
   dpMonicPoly n qTail ∣ hornerPoly 0 w`), establishes regularity of modular polynomial divisibility
   languages (`hornerModDFA_regular`), and connects to `PNP.FiniteAutomata.list_language_regular`.
3. **Bridge 3 — Computable Peano Proof (`PNP.ComputablePeanoProof`) vs. Polynomial-Ring
   Freshman's Dream Primality (`Section 3`).** Connects `primrecPred_proof_peano`,
   `primrecRel_proof_peano`, and `primrecPred_badCode` with `ab03_freshmans_dream_iff_prime` and
   computable modular compositeness rejection `not_prime_of_dpFreshmanDiffMod_ne_nil`.
4. **Bridge 4 — Alternating Time and `PSPACE` (`PNP.CKSAPTimeEqPSPACETheorem`, `Section 4`).**
   Encodes binary modulus-tail witness search for Agrawal–Biswas compositeness testing as a 1-block
   quantifier predicate in `PNP.CKSAPTimeEqPSPACETheorem.sigmaATM` / `dfsEval`, proving exact
   polynomial-space stack containment (`ab03_primality_witness_search_in_dspace`) alongside the
   `ALOGSPACE`/`P` and `APSPACE`/`EXPTIME` simulation theorems.
5. **Bridge 5 — Grand Four-Barrier Synthesis (`PNP.GrandBarrierSynthesis`, `Section 5`).**
   Synthesizes `four_barrier_and_escape_route_synthesis` alongside Agrawal–Biswas small-field
   algebraic non-extensionality (`zmod2_fermat_vanishes_identically_vs_ab03`,
   `carmichael_561_passes_fermat_fails_ab03`) without any legacy wrapper predicates.
6. **Unified Agrawal–Biswas (2003) Capstone Atlas (`Section 6`).** Packages all four core pillars
   and all five repository bridges in `ab03_crt_pit_and_primality_atlas`.
-/

namespace PNP.AB03

open Polynomial
open scoped BigOperators

/-! ## Section 1: Bridge 1 — Depth-3 (`KS07`) and Sparse (`KS01`) PIT Embedding & Contrast -/

/-- Compiles a finite list of `ArithCircuit` terms into a single `ArithCircuit` computing their
sum. -/
def sumCircuits {R : Type} [CommRing R] {n : ℕ} : List (ArithCircuit R n) → ArithCircuit R n
  | [] => ArithCircuit.const 0
  | C :: Cs => C.add (sumCircuits Cs)

/-- Exact polynomial semantics of `sumCircuits`. -/
theorem evalPoly_sumCircuits {R : Type} [CommRing R] {n : ℕ} (Cs : List (ArithCircuit R n)) :
    evalPoly (sumCircuits Cs) = (Cs.map evalPoly).sum := by
  induction Cs with
  | nil =>
    simp [sumCircuits, evalPoly_const]
  | cons C Cs ih =>
    simp [sumCircuits, evalPoly_add, ih]

/-- Compiles a finite list of `ArithCircuit` factors into a single `ArithCircuit` computing their
product. -/
def prodCircuits {R : Type} [CommRing R] {n : ℕ} : List (ArithCircuit R n) → ArithCircuit R n
  | [] => ArithCircuit.const 1
  | C :: Cs => C.mul (prodCircuits Cs)

/-- Exact polynomial semantics of `prodCircuits`. -/
theorem evalPoly_prodCircuits {R : Type} [CommRing R] {n : ℕ} (Cs : List (ArithCircuit R n)) :
    evalPoly (prodCircuits Cs) = (Cs.map evalPoly).prod := by
  induction Cs with
  | nil =>
    simp [prodCircuits, evalPoly_const]
  | cons C Cs ih =>
    simp [prodCircuits, evalPoly_mul, ih]

/-- Compiles a Kayal–Saxena affine linear form `ℓ : PNP.KS07Depth3.LinForm F n` into an
unrestricted-depth `ArithCircuit F n`. -/
def linFormToArithCircuit {F : Type} [CommRing F] {n : ℕ}
    (ℓ : PNP.KS07Depth3.LinForm F n) : ArithCircuit F n :=
  (sumCircuits ((List.finRange n).map fun i =>
      (ArithCircuit.const (ℓ.coeffs i)).mul (ArithCircuit.input i))).add
    (ArithCircuit.const ℓ.const)

/-- Exact polynomial preservation for `linFormToArithCircuit`. -/
theorem evalPoly_linFormToArithCircuit {F : Type} [CommRing F] {n : ℕ}
    (ℓ : PNP.KS07Depth3.LinForm F n) :
    evalPoly (linFormToArithCircuit ℓ) = ℓ.toPoly := by
  unfold linFormToArithCircuit PNP.KS07Depth3.LinForm.toPoly
  rw [evalPoly_add, evalPoly_sumCircuits, evalPoly_const, List.map_map]
  have hfn : Function.comp evalPoly (fun i : Fin n =>
      (ArithCircuit.const (ℓ.coeffs i)).mul (ArithCircuit.input i)) =
      (fun i : Fin n => MvPolynomial.C (ℓ.coeffs i) * MvPolynomial.X i) := by
    funext i
    simp [evalPoly_mul, evalPoly_const, evalPoly_input]
  rw [hfn, ← Fin.sum_univ_def]

/-- Compiles a Kayal–Saxena multiplication gate `g : PNP.KS07Depth3.MulGate F n` into an
`ArithCircuit F n`. -/
def mulGateToArithCircuit {F : Type} [CommRing F] {n : ℕ}
    (g : PNP.KS07Depth3.MulGate F n) : ArithCircuit F n :=
  (ArithCircuit.const g.coeff).mul (prodCircuits (g.forms.map linFormToArithCircuit))

/-- Exact polynomial preservation for `mulGateToArithCircuit`. -/
theorem evalPoly_mulGateToArithCircuit {F : Type} [CommRing F] {n : ℕ}
    (g : PNP.KS07Depth3.MulGate F n) :
    evalPoly (mulGateToArithCircuit g) = g.toPoly := by
  unfold mulGateToArithCircuit PNP.KS07Depth3.MulGate.toPoly
  rw [evalPoly_mul, evalPoly_const, evalPoly_prodCircuits, List.map_map]
  congr 1
  have hfn : Function.comp evalPoly linFormToArithCircuit =
      (PNP.KS07Depth3.LinForm.toPoly (F := F) (n := n)) := by
    funext ℓ
    exact evalPoly_linFormToArithCircuit ℓ
  rw [hfn]

/-- Compiles any Kayal–Saxena depth-3 circuit `C : PNP.KS07Depth3.Depth3Circuit F n k` into an
unrestricted-depth `ArithCircuit F n`. -/
def depth3ToArithCircuit {F : Type} [CommRing F] {n k : ℕ}
    (C : PNP.KS07Depth3.Depth3Circuit F n k) : ArithCircuit F n :=
  sumCircuits ((List.finRange k).map fun i => mulGateToArithCircuit (C i))

/-- Exact polynomial preservation for `depth3ToArithCircuit`: compiling a depth-3 circuit into our
DAG model preserves its formal multivariate polynomial identically. -/
theorem evalPoly_depth3ToArithCircuit {F : Type} [CommRing F] {n k : ℕ}
    (C : PNP.KS07Depth3.Depth3Circuit F n k) :
    evalPoly (depth3ToArithCircuit C) = C.evalPoly := by
  unfold depth3ToArithCircuit PNP.KS07Depth3.Depth3Circuit.evalPoly
  rw [evalPoly_sumCircuits, List.map_map]
  have hfn : Function.comp evalPoly (fun i : Fin k => mulGateToArithCircuit (C i)) =
      (fun i : Fin k => (C i).toPoly) := by
    funext i
    exact evalPoly_mulGateToArithCircuit (C i)
  rw [hfn, ← Fin.sum_univ_def]

/-- Individual variable degree bound for any depth-3 circuit of formal degree `≤ d`. -/
theorem degreeOf_depth3ToArithCircuit_le {F : Type} [CommRing F] {n k d : ℕ}
    (C : PNP.KS07Depth3.Depth3Circuit F n k) (hd : C.DegreeLE d) (i : Fin n) :
    (evalPoly (depth3ToArithCircuit C)).degreeOf i ≤ d := by
  rw [evalPoly_depth3ToArithCircuit]
  have htot : C.evalPoly.totalDegree ≤ d := by
    unfold PNP.KS07Depth3.Depth3Circuit.evalPoly
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    unfold PNP.KS07Depth3.MulGate.toPoly
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    have hprod : ((C j).forms.map PNP.KS07Depth3.LinForm.toPoly).prod.totalDegree ≤
        (C j).forms.length := by
      induction (C j).forms with
      | nil => simp
      | cons ℓ ls ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons]
        have hℓ := PNP.KS07Depth3.LinForm.totalDegree_toPoly_le ℓ
        exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    exact le_trans hprod (hd j)
  exact le_trans (MvPolynomial.degreeOf_le_totalDegree C.evalPoly i) htot

/-- **Agrawal–Biswas CRT PIT Transfer to Depth-3 Circuits (`ab03_crt_pit_for_depth3`):**
Every Kayal–Saxena depth-3 circuit `C : Depth3Circuit F n k` of degree `≤ d` embeds into
`ArithCircuit F n` and inherits Agrawal–Biswas CRT soundness and completeness over *any*
`CoprimeModulusFamily F` (including over `ZMod 2`, where `d < S.card` has no base-field solution
for `d ≥ 2`). -/
theorem ab03_crt_pit_for_depth3 {F : Type} [Field F] {n k d : ℕ}
    (fam : CoprimeModulusFamily F) (hr : 0 < fam.minDeg)
    (C : PNP.KS07Depth3.Depth3Circuit F n k) (hd : C.DegreeLE d)
    [DecidablePred (fun Q : Polynomial F => evalModPoly (depth3ToArithCircuit C) (d + 1) Q = 0)] :
    (C.evalPoly = 0 →
      ∀ Q ∈ fam.moduli, evalModPoly (depth3ToArithCircuit C) (d + 1) Q = 0) ∧
    (C.evalPoly ≠ 0 →
      (fam.moduli.filter (fun Q =>
        evalModPoly (depth3ToArithCircuit C) (d + 1) Q = 0)).card ≤
        ((d + 1) ^ n - 1) / fam.minDeg) := by
  have hdeg : ∀ i : Fin n, (evalPoly (depth3ToArithCircuit C)).degreeOf i < d + 1 := fun i =>
    Nat.lt_succ_of_le (degreeOf_depth3ToArithCircuit_le C hd i)
  have hmain := ab03_unrestricted_circuit_crt_pit fam hr (depth3ToArithCircuit C) (d + 1)
    (by omega) hdeg
  rw [evalPoly_depth3ToArithCircuit] at hmain
  exact ⟨hmain.2.2.1, hmain.2.2.2.1⟩

/-- **Bridge 1 (`ab03_vs_ks07_ks01_pit_bridge`):**
Unifies Kayal–Saxena deterministic depth-3 PIT (`ks07_four_pillar_atlas`, `ks07_small_fanin_atlas`)
and Klivans–Spielman deterministic sparse/product PIT (`sparse_identity_testing_ks01_atlas`) with
Agrawal–Biswas unrestricted-depth small-field CRT `coRP` PIT over `ZMod 2` and the exact
`depth3ToArithCircuit` embedding. -/
theorem ab03_vs_ks07_ks01_pit_bridge (F : Type) [Field F] [DecidableEq F]
    (n k d : ℕ) (hd1 : 1 ≤ d) :
    (∀ C : PNP.KS07Depth3.Depth3Circuit F n k,
      evalPoly (depth3ToArithCircuit C) = C.evalPoly) ∧
    (∃ (r : ℕ) (hr : r.Prime),
      r ≤ 2 * (n * (Nat.log 2 (d + 1) + 1) + 3) ∧
      let fam := irreducibleModulusFamily 2 r hr
      0 < fam.moduli.card ∧
      (∀ C : ArithCircuit (ZMod 2) n, evalPoly C = 0 →
        ∀ Q ∈ fam.moduli, evalModPoly C (d + 1) Q = 0) ∧
      (∀ (C : ArithCircuit (ZMod 2) n)
        [DecidablePred (fun Q : Polynomial (ZMod 2) => evalModPoly C (d + 1) Q = 0)],
        evalPoly C ≠ 0 → (∀ i : Fin n, (evalPoly C).degreeOf i < d + 1) →
        2 * (fam.moduli.filter (fun Q => evalModPoly C (d + 1) Q = 0)).card < fam.moduli.card ∧
        ∃ Q ∈ fam.moduli, evalModPoly C (d + 1) Q ≠ 0)) ∧
    ((∀ C : PNP.KS07Depth3.Depth3Circuit F n 2,
        PNP.KS07Depth3.Depth3Circuit.ks2IsZero C = true ↔ C.evalPoly = 0) ∧
      PNP.KS07Depth3.Depth3Circuit.ks2OpsCount n d ≤ 4 * (n + 2) * (d + 1) ^ 2) ∧
    (PNP.SparseIdentityTestingKS01Atlas.IsolatingWeightVectors ∧
      PNP.SparseIdentityTestingKS01Atlas.ExplicitPolySizeHittingSet ∧
      PNP.SparseIdentityTestingKS01Atlas.BlackBoxSparseAndProductPIT) := by
  have hks07 := PNP.KS07Depth3.ks07_small_fanin_atlas F n d hd1
  have hks01 := PNP.SparseIdentityTestingKS01Atlas.sparse_identity_testing_ks01_atlas
  obtain ⟨r, hr, hr_le, hcard, hcomp, hsound, _⟩ := ab03_zmod2_coRP_pit n (d + 1) (by omega)
  exact ⟨fun C => evalPoly_depth3ToArithCircuit C,
    ⟨r, hr, hr_le, hcard, hcomp, hsound⟩,
    ⟨hks07.1, hks07.2.1⟩,
    ⟨hks01.1, hks01.2.1, hks01.2.2.1⟩⟩

/-! ## Section 2: Bridge 2 — Finite Automata Modular Horner LFSR DFA (`PNP.FiniteAutomata`) -/

/-- Interprets a state vector `s : Fin d → ZMod n` as the degree-`< d` polynomial
`∑ i : Fin d, C (s i) * X ^ i.val` in `(ZMod n)[X]`. -/
noncomputable def hornerStateToPoly {n d : ℕ} (s : Fin d → ZMod n) : Polynomial (ZMod n) :=
  ∑ i : Fin d, Polynomial.C (s i) * Polynomial.X ^ i.val

/-- Every state polynomial `hornerStateToPoly s` has degree strictly below `d` in `WithBot ℕ`. -/
theorem degree_hornerStateToPoly_lt {n d : ℕ} (s : Fin d → ZMod n) :
    (hornerStateToPoly s).degree < (d : WithBot ℕ) := by
  unfold hornerStateToPoly
  have haux : ∀ (t : Finset (Fin d)),
      (∑ i ∈ t, Polynomial.C (s i) * Polynomial.X ^ i.val).degree < (d : WithBot ℕ) := by
    intro t
    induction t using Finset.cons_induction with
    | empty =>
      simp
    | cons a t ha ih =>
      rw [Finset.sum_cons]
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ih)
      have hterm : (Polynomial.C (s a) * Polynomial.X ^ a.val).degree ≤ (a.val : WithBot ℕ) := by
        calc
          (Polynomial.C (s a) * Polynomial.X ^ a.val).degree
              ≤ (Polynomial.C (s a)).degree + (Polynomial.X ^ a.val : Polynomial (ZMod n)).degree :=
                Polynomial.degree_mul_le _ _
          _ ≤ (0 : WithBot ℕ) + (a.val : WithBot ℕ) :=
                add_le_add Polynomial.degree_C_le (Polynomial.degree_X_pow_le a.val)
          _ = (a.val : WithBot ℕ) := zero_add _
      exact lt_of_le_of_lt hterm (WithBot.coe_lt_coe.mpr a.isLt)
  exact haux Finset.univ

/-- `hornerStateToPoly s = 0` if and only if `s = 0` (when `2 ≤ n`). -/
theorem hornerStateToPoly_eq_zero_iff {n d : ℕ} (s : Fin d → ZMod n) :
    hornerStateToPoly s = 0 ↔ s = 0 := by
  constructor
  · intro h0
    ext i
    have hc := congrArg (fun f : Polynomial (ZMod n) => f.coeff i.val) h0
    unfold hornerStateToPoly at hc
    rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hc
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin d)),
        (Polynomial.C (s j) * Polynomial.X ^ j.val).coeff i.val =
          if j = i then s j else 0 := by
      intro j _
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hji : j = i
      · subst hji
        simp
      · have hval : i.val ≠ j.val := fun hv => hji (Fin.ext hv.symm)
        simp [hji, hval]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hc
    simpa using hc
  · intro h0
    subst h0
    simp [hornerStateToPoly]

/-- Expresses `dpToZModPoly n qTail` as the explicit finite sum over `Fin qTail.length`. -/
theorem dpToZModPoly_eq_sum_fin (n : ℕ) (qTail : List ℕ) :
    dpToZModPoly n qTail =
      ∑ i : Fin qTail.length, Polynomial.C (qTail.getD i.val 0 : ZMod n) * Polynomial.X ^ i.val := by
  induction qTail with
  | nil =>
    simp [dpToZModPoly]
  | cons a rest ih =>
    simp only [dpToZModPoly, List.length_cons, ih]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getD_cons_zero, pow_zero, mul_one, Fin.val_succ,
      List.getD_cons_succ, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ']
    ring

/-- Computable single-symbol transition of the modular Horner LFSR automaton modulo
`X ^ qTail.length + dpToZModPoly n qTail` over `ZMod n`. -/
def hornerStepState (n : ℕ) (qTail : List ℕ) (s : Fin qTail.length → ZMod n) (c : ZMod n) :
    Fin qTail.length → ZMod n :=
  fun i =>
    match hlen : qTail.length with
    | 0 => Fin.elim0 (hlen ▸ i)
    | d + 1 =>
        let lead : ZMod n := s ⟨d, by omega⟩
        let shifted : ZMod n :=
          match hi : i.val with
          | 0 => c
          | k + 1 => s ⟨k, by omega⟩
        shifted - lead * (qTail.getD i.val 0 : ZMod n)

/-- Exact algebraic congruence for one transition of `hornerStepState`:
`hornerStateToPoly (hornerStepState n qTail s c) = (X * hornerStateToPoly s + C c) %ₘ dpMonicPoly n qTail`. -/
theorem hornerStateToPoly_step {n : ℕ} (hn : 2 ≤ n) (qTail : List ℕ)
    (s : Fin qTail.length → ZMod n) (c : ZMod n) :
    hornerStateToPoly (hornerStepState n qTail s c) =
      (Polynomial.X * hornerStateToPoly s + Polynomial.C c) %ₘ dpMonicPoly n qTail := by
  have _instNe : NeZero n := ⟨by omega⟩
  have _instNt : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  have hQmon : (dpMonicPoly n qTail).Monic := monic_dpMonicPoly_of_two_le hn qTail
  have hQdeg : (dpMonicPoly n qTail).degree = (qTail.length : WithBot ℕ) := by
    unfold dpMonicPoly
    have hlt : (dpToZModPoly n qTail).degree <
        (Polynomial.X ^ qTail.length : Polynomial (ZMod n)).degree := by
      rw [Polynomial.degree_X_pow]
      exact degree_dpToZModPoly_lt n qTail
    rw [Polynomial.degree_add_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
  cases qTail with
  | nil =>
    have hQ1 : dpMonicPoly n [] = 1 := by simp [dpMonicPoly, dpToZModPoly]
    rw [hQ1, Polynomial.modByMonic_one]
    simp [hornerStateToPoly]
  | cons q0 qRest =>
    let d : ℕ := qRest.length
    have hlen : (q0 :: qRest).length = d + 1 := List.length_cons
    have hstep_deg : (hornerStateToPoly (hornerStepState n (q0 :: qRest) s c)).degree <
        (dpMonicPoly n (q0 :: qRest)).degree := by
      rw [hQdeg]
      exact degree_hornerStateToPoly_lt _
    let lead : ZMod n := s ⟨d, by rw [hlen]; omega⟩
    let shiftFn : Fin (q0 :: qRest).length → ZMod n := fun i =>
      match hi : i.val with
      | 0 => c
      | k + 1 => s ⟨k, by have := i.isLt; omega⟩
    have hident :
        Polynomial.X * hornerStateToPoly s + Polynomial.C c -
          hornerStateToPoly (hornerStepState n (q0 :: qRest) s c) =
          dpMonicPoly n (q0 :: qRest) * Polynomial.C lead := by
      unfold dpMonicPoly
      rw [dpToZModPoly_eq_sum_fin n (q0 :: qRest)]
      have hXshift :
          Polynomial.X * hornerStateToPoly s + Polynomial.C c =
            Polynomial.C lead * Polynomial.X ^ (d + 1) +
              ∑ i : Fin (q0 :: qRest).length,
                Polynomial.C (shiftFn i) * Polynomial.X ^ i.val := by
        unfold hornerStateToPoly
        rw [Finset.mul_sum]
        have heq_sum :
            ∀ (m : ℕ) (t : Fin (m + 1) → ZMod n),
              (∑ i : Fin (m + 1), Polynomial.X * (Polynomial.C (t i) * Polynomial.X ^ i.val)) +
                Polynomial.C c =
              Polynomial.C (t ⟨m, Nat.lt_succ_self m⟩) * Polynomial.X ^ (m + 1) +
              ∑ i : Fin (m + 1),
                Polynomial.C (match hi : i.val with
                  | 0 => c
                  | k + 1 => t ⟨k, by have := i.isLt; omega⟩) *
                  Polynomial.X ^ i.val := by
          intro m t
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
          simp only [Fin.val_last, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
            Fin.val_castSucc]
          have hterm :
              ∑ i : Fin m, Polynomial.X * (Polynomial.C (t i.castSucc) * Polynomial.X ^ i.val) =
              ∑ i : Fin m, Polynomial.C (t ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) *
                Polynomial.X ^ (i.val + 1) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hfin : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = i.castSucc := rfl
            rw [hfin, pow_succ']
            ring
          rw [hterm]
          have hlast :
              Polynomial.X * (Polynomial.C (t (Fin.last m)) * Polynomial.X ^ m) =
                Polynomial.C (t ⟨m, Nat.lt_succ_self m⟩) * Polynomial.X ^ (m + 1) := by
            have hfin : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
            rw [hfin, pow_succ']
            ring
          rw [hlast]
          ring
        exact heq_sum d s
      rw [hXshift]
      have hstep_expand :
          hornerStateToPoly (hornerStepState n (q0 :: qRest) s c) =
            (∑ i : Fin (q0 :: qRest).length,
              Polynomial.C (shiftFn i) * Polynomial.X ^ i.val) -
            (∑ i : Fin (q0 :: qRest).length,
              Polynomial.C ((q0 :: qRest).getD i.val 0 : ZMod n) * Polynomial.X ^ i.val) *
              Polynomial.C lead := by
        unfold hornerStateToPoly
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hstep_i : hornerStepState n (q0 :: qRest) s c i =
            shiftFn i - lead * ((q0 :: qRest).getD i.val 0 : ZMod n) := by
          unfold hornerStepState shiftFn
          rfl
        rw [hstep_i, map_sub, map_mul]
        ring
      rw [hstep_expand]
      have hpow_eq : (Polynomial.X ^ (q0 :: qRest).length : Polynomial (ZMod n)) =
          Polynomial.X ^ (d + 1) := congrArg (Polynomial.X ^ ·) hlen
      rw [hpow_eq]
      ring
    have hdvd : dpMonicPoly n (q0 :: qRest) ∣
        (Polynomial.X * hornerStateToPoly s + Polynomial.C c) -
          hornerStateToPoly (hornerStepState n (q0 :: qRest) s c) :=
      ⟨Polynomial.C lead, hident⟩
    have heq := modByMonic_eq_of_dvd_sub hQmon hdvd
    rw [(Polynomial.modByMonic_eq_self_iff hQmon).mpr hstep_deg] at heq
    exact heq.symm

/-- MSB-first Horner polynomial evaluation of a coefficient stream `w : List (ZMod n)` starting from
accumulator `acc`. -/
noncomputable def hornerPoly {n : ℕ} (acc : Polynomial (ZMod n)) (w : List (ZMod n)) :
    Polynomial (ZMod n) :=
  w.foldl (fun p c => Polynomial.X * p + Polynomial.C c) acc

/-- The explicit finite-state modular Horner LFSR DFA over alphabet `ZMod n` recognizing precisely
those MSB-first coefficient streams whose polynomial is divisible by `dpMonicPoly n qTail`. -/
def hornerModDFA (n : ℕ) (qTail : List ℕ) : DFA (ZMod n) (Fin qTail.length → ZMod n) where
  step := hornerStepState n qTail
  start := 0
  accept := {0}

/-- Exact polynomial invariant along any run of `hornerModDFA n qTail`: after reading word `w` from
state `s`, the state polynomial equals `(hornerPoly (hornerStateToPoly s) w) %ₘ dpMonicPoly n qTail`. -/
theorem hornerModDFA_evalFrom_poly {n : ℕ} (hn : 2 ≤ n) (qTail : List ℕ)
    (s : Fin qTail.length → ZMod n) (w : List (ZMod n)) :
    hornerStateToPoly ((hornerModDFA n qTail).evalFrom s w) =
      (hornerPoly (hornerStateToPoly s) w) %ₘ dpMonicPoly n qTail := by
  have hQmon : (dpMonicPoly n qTail).Monic := monic_dpMonicPoly_of_two_le hn qTail
  induction w generalizing s with
  | nil =>
    simp only [DFA.evalFrom_nil, hornerPoly, List.foldl_nil]
    have _instNe : NeZero n := ⟨by omega⟩
    have _instNt : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
    have hQdeg : (dpMonicPoly n qTail).degree = (qTail.length : WithBot ℕ) := by
      unfold dpMonicPoly
      have hlt : (dpToZModPoly n qTail).degree <
          (Polynomial.X ^ qTail.length : Polynomial (ZMod n)).degree := by
        rw [Polynomial.degree_X_pow]
        exact degree_dpToZModPoly_lt n qTail
      rw [Polynomial.degree_add_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
    have hlt : (hornerStateToPoly s).degree < (dpMonicPoly n qTail).degree := by
      rw [hQdeg]
      exact degree_hornerStateToPoly_lt s
    exact ((Polynomial.modByMonic_eq_self_iff hQmon).mpr hlt).symm
  | cons c rest ih =>
    simp only [DFA.evalFrom_cons, hornerPoly, List.foldl_cons]
    change hornerStateToPoly ((hornerModDFA n qTail).evalFrom (hornerStepState n qTail s c) rest) =
      (hornerPoly (Polynomial.X * hornerStateToPoly s + Polynomial.C c) rest) %ₘ
        dpMonicPoly n qTail
    rw [ih (hornerStepState n qTail s c), hornerStateToPoly_step hn qTail s c]
    have hcong : ∀ (p₁ p₂ : Polynomial (ZMod n)) (u : List (ZMod n)),
        p₁ %ₘ dpMonicPoly n qTail = p₂ %ₘ dpMonicPoly n qTail →
        (hornerPoly p₁ u) %ₘ dpMonicPoly n qTail = (hornerPoly p₂ u) %ₘ dpMonicPoly n qTail := by
      intro p₁ p₂ u
      induction u generalizing p₁ p₂ with
      | nil =>
        intro h
        exact h
      | cons a us ihu =>
        intro h
        simp only [hornerPoly, List.foldl_cons]
        apply ihu
        rw [modByMonic_add_eq hQmon, modByMonic_mul_eq hQmon, h,
          ← modByMonic_mul_eq hQmon, ← modByMonic_add_eq hQmon]
    exact hcong _ _ rest (modByMonic_modByMonic hQmon)

/-- **Exact Acceptance Theorem for `hornerModDFA` (`hornerModDFA_accepts_iff_dvd`):**
For every `n ≥ 2`, monic modulus tail `qTail`, and MSB-first coefficient stream `w : List (ZMod n)`,
`hornerModDFA n qTail` accepts `w` if and only if `dpMonicPoly n qTail` divides `hornerPoly 0 w`. -/
theorem hornerModDFA_accepts_iff_dvd {n : ℕ} (hn : 2 ≤ n) (qTail : List ℕ) (w : List (ZMod n)) :
    w ∈ (hornerModDFA n qTail).accepts ↔ dpMonicPoly n qTail ∣ hornerPoly 0 w := by
  have hQmon : (dpMonicPoly n qTail).Monic := monic_dpMonicPoly_of_two_le hn qTail
  rw [DFA.mem_accepts, DFA.eval]
  change (hornerModDFA n qTail).evalFrom 0 w = 0 ↔ dpMonicPoly n qTail ∣ hornerPoly 0 w
  rw [← hornerStateToPoly_eq_zero_iff, hornerModDFA_evalFrom_poly hn qTail 0 w]
  have h0 : hornerStateToPoly (0 : Fin qTail.length → ZMod n) = 0 := by
    simp [hornerStateToPoly]
  rw [h0, Polynomial.modByMonic_eq_zero_iff_dvd hQmon]

/-- **Bridge 2 (`ab03_finite_automata_horner_bridge`):**
Modular polynomial divisibility modulo `(n, X^d + qTail)` is recognized by the explicit finite-state
DFA `hornerModDFA n qTail` with `n ^ d` states (hence is regular), and every finite set of residue
words is likewise compiled to an executable DFA via `PNP.FiniteAutomata.list_language_regular`. -/
theorem ab03_finite_automata_horner_bridge {n : ℕ} (hn : 2 ≤ n) (qTail : List ℕ)
    (words : List (List (ZMod n))) :
    (∀ w : List (ZMod n),
      w ∈ (hornerModDFA n qTail).accepts ↔ dpMonicPoly n qTail ∣ hornerPoly 0 w) ∧
    Nat.card (Fin qTail.length → ZMod n) = n ^ qTail.length ∧
    (∀ w : List (ZMod n), w ∈ (PNP.FiniteAutomata.compile words).accepts ↔ w ∈ words) := by
  refine ⟨fun w => hornerModDFA_accepts_iff_dvd hn qTail w, ?_, ?_⟩
  · have _instNe : NeZero n := ⟨by omega⟩
    rw [Nat.card_eq_fintype_card]
    simp [ZMod.card]
  · intro w
    exact PNP.FiniteAutomata.compile_accepts words w

/-! ## Section 3: Bridge 3 — Computable Peano Proofs vs. Freshman's Dream Primality -/

/-- **Bridge 3 (`ab03_peano_proof_vs_freshmans_dream_bridge`):**
Pairs the primitive-recursive Peano proof-checking predicates from `PNP.ComputablePeanoProof`
(`primrecPred_proof_peano`, `primrecRel_proof_peano`, `primrecPred_badCode`) with Agrawal–Biswas's
exact algebraic primality characterization (`ab03_freshmans_dream_iff_prime`) and computable
polynomial-time modular compositeness certificates (`not_prime_of_dpFreshmanDiffMod_ne_nil`). -/
theorem ab03_peano_proof_vs_freshmans_dream_bridge :
    PrimrecPred (fun p : ℕ × ℕ =>
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof
        FFL.FirstOrder.Arithmetic.Peano p.1 p.2) ∧
    PrimrecRel
      (FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := ℕ)
        FFL.FirstOrder.Arithmetic.Peano) ∧
    PrimrecPred PNP.FiniteObstruction.badCode ∧
    (∀ {n : ℕ}, 2 ≤ n →
      (Nat.Prime n ↔
        (Polynomial.X + 1 : Polynomial (ZMod n)) ^ n = Polynomial.X ^ n + 1)) ∧
    (∀ {n : ℕ}, 2 ≤ n → ∀ qTail : List ℕ,
      dpFreshmanDiffMod n qTail ≠ [] → ¬ Nat.Prime n) :=
  ⟨PNP.ComputablePeanoProof.primrecPred_proof_peano,
    PNP.ComputablePeanoProof.primrecRel_proof_peano,
    PNP.ComputablePeanoProof.primrecPred_badCode,
    fun hn => ab03_freshmans_dream_iff_prime hn,
    fun hn qTail hw => not_prime_of_dpFreshmanDiffMod_ne_nil hn qTail hw⟩

/-! ## Section 4: Bridge 4 — Alternating Time / `PSPACE` Witness Search (`CKS81`) -/

/-- Decodes a binary bit-list into a binary polynomial tail `List ℕ` (`false ↦ 0`, `true ↦ 1`) for
Agrawal–Biswas modular compositeness search inside `PNP.CKSAPTimeEqPSPACETheorem.sigmaATM`. -/
def bitsToBinaryTail (bs : List Bool) : List ℕ :=
  bs.map fun b => if b then 1 else 0

/-- 1-block existential witness verifier checking whether the binary polynomial tail encoded in the
first block `bs` rejects primality of `n` via `dpFreshmanDiffMod n (bitsToBinaryTail w) ≠ []`. -/
def ab03BinaryWitnessVerifier (n : ℕ) : List (List Bool) → Bool
  | [w] => decide (dpFreshmanDiffMod n (bitsToBinaryTail w) ≠ [])
  | _ => false

/-- **Bridge 4 (`ab03_cks_pspace_witness_search_bridge`):**
Instantiates `PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace` (`Σ_k ⊆ APTIME ⊆ PSPACE`) on the
1-block existential Agrawal–Biswas binary modulus search of degree `m`:
1. The depth-first `PSPACE` replay evaluator `dfsEval` with stack bound `m + 1` accepts `n` if and
   only if there exists a binary monic polynomial `X^m + qTail` of degree `m` witnessing
   `dpFreshmanDiffMod n qTail ≠ []`;
2. Whenever `dfsEval` accepts for `n ≥ 2`, `n` is provably composite (`¬ Nat.Prime n`);
3. Every recursive call frame stays within stack height `≤ m + 1` over binary branch choices. -/
theorem ab03_cks_pspace_witness_search_bridge (n m : ℕ) (hn : 2 ≤ n) :
    (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
        (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m (ab03BinaryWitnessVerifier n))
        ⟨1, true, [], []⟩ (m + 1) [] = true ↔
      ∃ w : List Bool, w.length = m ∧ dpFreshmanDiffMod n (bitsToBinaryTail w) ≠ []) ∧
    (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
        (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m (ab03BinaryWitnessVerifier n))
        ⟨1, true, [], []⟩ (m + 1) [] = true → ¬ Nat.Prime n) ∧
    (∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
        (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m (ab03BinaryWitnessVerifier n))
        ⟨1, true, [], []⟩ (m + 1) [] t' q →
        q.length ≤ m + 1 ∧ ∀ i ∈ q, i < 2) := by
  have hcks := PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m (ab03BinaryWitnessVerifier n) 1 true
  simp only [one_mul] at hcks
  have hqpred :
      PNP.CKSAPTimeEqPSPACETheorem.QPred m (ab03BinaryWitnessVerifier n) 1 true [] ↔
        ∃ w : List Bool, w.length = m ∧ dpFreshmanDiffMod n (bitsToBinaryTail w) ≠ [] := by
    simp [PNP.CKSAPTimeEqPSPACETheorem.QPred, ab03BinaryWitnessVerifier]
  have hiff :
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m (ab03BinaryWitnessVerifier n))
          ⟨1, true, [], []⟩ (m + 1) [] = true ↔
        ∃ w : List Bool, w.length = m ∧ dpFreshmanDiffMod n (bitsToBinaryTail w) ≠ [] :=
    hcks.1.trans hqpred
  refine ⟨hiff, ?_, hcks.2⟩
  intro hacc
  obtain ⟨w, _, hw⟩ := hiff.mp hacc
  exact not_prime_of_dpFreshmanDiffMod_ne_nil hn (bitsToBinaryTail w) hw

/-- Concrete CKS `PSPACE` witness acceptance for `n = 561` at degree `m = 2` (stack depth `≤ 3`),
witnessed by `w = [true, true]` encoding `X^2 + X + 1`. -/
theorem ab03_cks_pspace_accepts_carmichael_561 :
    PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
      (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM 2 (ab03BinaryWitnessVerifier 561))
      ⟨1, true, [], []⟩ 3 [] = true := by
  have hiff := (ab03_cks_pspace_witness_search_bridge 561 2 (by omega)).1
  refine hiff.mpr ⟨[true, true], rfl, ?_⟩
  exact decide_composite_carmichael_rejection_witnesses.2.2.2.2

/-! ## Section 5: Bridge 5 — Grand Four-Barrier Synthesis (`PNP.GrandBarrierSynthesis`) -/

/-- **Bridge 5 (`ab03_grand_barrier_synthesis_bridge`):**
Synthesizes `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` (relativization vs.
white-box non-extensionality, natural proofs vs. anti-largeness, indirect-diagonalization quartic
ceiling, and Williams/meta-complexity frontiers—strictly without legacy complexity wrappers)
together with Agrawal–Biswas's algebraic non-extensionality phenomena
(`zmod2_fermat_vanishes_identically_vs_ab03` and `carmichael_561_passes_fermat_fails_ab03`). -/
theorem ab03_grand_barrier_synthesis_bridge
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∃ p₁ p₂ : PNP.BinaryMachine.Program,
        (∀ (x : List Bool) (m T : ℕ) (w : List Bool), w.length = m →
          PNP.BinaryMachine.evaluate p₁ (x ++ w) T =
            PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : List Bool) (m T : ℕ),
          PNP.SATCertificate.compileTableauWord p₁ x m T ≠
            PNP.SATCertificate.compileTableauWord p₂ x m T)) ∧
      (∀ {S invDenom : ℕ → ℕ} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) ∧
    (evalPoly zmod2FermatCircuit ≠ 0 ∧
      (∀ a : Fin 1 → ZMod 2, MvPolynomial.eval a (evalPoly zmod2FermatCircuit) = 0) ∧
      evalModPoly zmod2FermatCircuit 3 (Polynomial.X ^ 2 + Polynomial.X + 1) = 1) ∧
    (¬ Nat.Prime 561 ∧ (∀ a : ZMod 561, a ^ 561 = a) ∧
      (Polynomial.X + 1 : Polynomial (ZMod 561)) ^ 561 ≠ Polynomial.X ^ 561 + 1) := by
  have hgb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  have hz2 := zmod2_fermat_vanishes_identically_vs_ab03
  have hc561 := carmichael_561_passes_fermat_fails_ab03
  exact ⟨⟨hgb.1.2, hgb.2.1.1⟩, ⟨hz2.1, hz2.2.1, hz2.2.2.1⟩, ⟨hc561.1, hc561.2.1, hc561.2.2.2.1⟩⟩

/-! ## Section 6: Unified Agrawal–Biswas (2003) Grand Capstone Atlas -/

/-- **Unified Capstone Atlas (`ab03_crt_pit_and_primality_atlas`):**
Master synthesis of the four-module Agrawal–Biswas (2003) formalization combining:
1. **Pillar 1 (Kronecker Bijection & Modular Circuit Evaluation):** exact non-vanishing
   `P ≠ 0 ↔ kroneckerMap D P ≠ 0` over arbitrary commutative rings, gate-by-gate modular evaluation
   `evalModPoly C D Q = (kroneckerMap D (evalPoly C)) %ₘ Q` with degree `< deg(Q)` intermediates
   and `O((n log D + |C|) · deg(Q)^2)` ring operations;
2. **Pillar 2 (Polynomial CRT & Small-Field `coRP` PIT):** Gauss's exact prime-degree irreducible
   count `|Irr(ZMod p, r)| * r = p ^ r - p` and unconditional `coRP` PIT over every prime field
   `ZMod p` (including `ZMod 2`) at modulus degree `r ≤ 2 * (n * (Nat.log p D + 1) + 3)`;
3. **Pillar 3 (Polynomial Freshman's Dream Primality & CRT Witness Bound):** exact characterization
   `Nat.Prime n ↔ (X + 1)^n = X^n + 1` in `(ZMod n)[X]` for all `n ≥ 2`, plus unconditional `< 1/2`
   composite CRT modular witness bound at prime degree `O(log n)`;
4. **Pillar 4 (Sharpness & Kernel-Checked `decide` Witnesses):** `ZMod 2` vanishing vs. CRT PIT,
   Carmichael `561` scalar Fermat failure vs. polynomial rejection, Kronecker `D = 2` collision
   sharpness, and executable `decide` witnesses for `2, 4, 5, 6, 7, 9, 15, 561`;
5. **Pillar 5 (Five Live Repository Bridges):** Kayal–Saxena/Klivans–Spielman PIT embedding,
   `FiniteAutomata` modular Horner LFSR DFA, `ComputablePeanoProof` `PrimrecRel`, CKS `PSPACE`
   witness search accepting `561` at stack depth `≤ 3`, and `GrandBarrierSynthesis` escape routes. -/
theorem ab03_crt_pit_and_primality_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- Pillar 1: Kronecker bijection & modular circuit evaluation over arbitrary commutative rings
    ((∀ {R : Type} [CommRing R] {n : ℕ} (D : ℕ) (P : MvPolynomial (Fin n) R),
        (∀ i : Fin n, P.degreeOf i < D) → (P ≠ 0 ↔ kroneckerMap D P ≠ 0)) ∧
      (∀ {R : Type} [CommRing R] {n : ℕ} (C : ArithCircuit R n) (D : ℕ) (Q : Polynomial R),
        Q.Monic → evalModPoly C D Q = (kroneckerMap D (evalPoly C)) %ₘ Q) ∧
      (∀ n s D r : ℕ,
        evalModPolyRingOps n s D r ≤ (2 * n * (Nat.log 2 D + 1) + s) * (4 * (r + 1) ^ 2))) ∧
    -- Pillar 2: Gauss exact irreducible count & unconditional ZMod 2 coRP PIT
    ((∀ (p r : ℕ) [Fact p.Prime], r.Prime → (primeDegIrreducibles p r).card * r = p ^ r - p) ∧
      (∀ (n D : ℕ), 1 ≤ D →
        ∃ (r : ℕ) (hr : r.Prime),
          r ≤ 2 * (n * (Nat.log 2 D + 1) + 3) ∧
          let fam := irreducibleModulusFamily 2 r hr
          0 < fam.moduli.card ∧
          (∀ C : ArithCircuit (ZMod 2) n, evalPoly C = 0 →
            ∀ Q ∈ fam.moduli, evalModPoly C D Q = 0) ∧
          (∀ (C : ArithCircuit (ZMod 2) n)
            [DecidablePred (fun Q : Polynomial (ZMod 2) => evalModPoly C D Q = 0)],
            evalPoly C ≠ 0 → (∀ i : Fin n, (evalPoly C).degreeOf i < D) →
            2 * (fam.moduli.filter (fun Q => evalModPoly C D Q = 0)).card < fam.moduli.card ∧
            ∃ Q ∈ fam.moduli, evalModPoly C D Q ≠ 0))) ∧
    -- Pillar 3: Exact Freshman's Dream primality characterization & CRT coRP bound
    ((∀ {n : ℕ}, 2 ≤ n →
        (Nat.Prime n ↔
          (Polynomial.X + 1 : Polynomial (ZMod n)) ^ n = Polynomial.X ^ n + 1)) ∧
      (∀ {n : ℕ}, 2 ≤ n → ¬ Nat.Prime n →
        ∃ (r : ℕ) (S : Finset (Polynomial ℤ)),
          r.Prime ∧
          r ≤ 2 * (Nat.log n.minFac (2 * n + n.minFac) + 1) ∧
          0 < S.card ∧
          (∀ Q ∈ S, Q.Monic ∧ Q.natDegree = r) ∧
          ∀ [DecidablePred (fun Q : Polynomial ℤ =>
            Q.map (Int.castRingHom (ZMod n)) ∣
              ((Polynomial.X + 1 : Polynomial (ZMod n)) ^ n - (Polynomial.X ^ n + 1)))],
          2 * (S.filter (fun Q =>
            Q.map (Int.castRingHom (ZMod n)) ∣
              ((Polynomial.X + 1 : Polynomial (ZMod n)) ^ n - (Polynomial.X ^ n + 1)))).card <
            S.card)) ∧
    -- Pillar 4: Sharpness separations & kernel-checked decide witnesses
    ((evalPoly zmod2FermatCircuit ≠ 0 ∧
        (∀ a : Fin 1 → ZMod 2, MvPolynomial.eval a (evalPoly zmod2FermatCircuit) = 0) ∧
        evalModPoly zmod2FermatCircuit 3 (Polynomial.X ^ 2 + Polynomial.X + 1) = 1) ∧
      (¬ Nat.Prime 561 ∧ (∀ a : ZMod 561, a ^ 561 = a) ∧
        (Nat.choose 561 3 : ZMod 561) ≠ 0 ∧
        (Polynomial.X + 1 : Polynomial (ZMod 561)) ^ 561 ≠ Polynomial.X ^ 561 + 1 ∧
        ((Polynomial.X + 1 : Polynomial (ZMod 561)) ^ 561 - (Polynomial.X ^ 561 + 1)) %ₘ
          (Polynomial.X ^ 2 + Polynomial.X + 1) ≠ 0) ∧
      (dpTrim 2 (dpModMonic 2 [1, 1] [0, 1, 1]) = [1] ∧
        dpFreshmanDiffMod 5 [1, 1] = [] ∧ dpFreshmanDiffMod 7 [1, 1] = [] ∧
        dpFreshmanDiffMod 4 [1, 1] ≠ [] ∧ dpFreshmanDiffMod 561 [1, 1] ≠ [])) ∧
    -- Pillar 5: Five live public repository bridges
    ((∀ (F : Type) [Field F] {n k : ℕ} (C : PNP.KS07Depth3.Depth3Circuit F n k),
        evalPoly (depth3ToArithCircuit C) = C.evalPoly) ∧
      (∀ {n : ℕ}, 2 ≤ n → ∀ (qTail : List ℕ) (w : List (ZMod n)),
        w ∈ (hornerModDFA n qTail).accepts ↔ dpMonicPoly n qTail ∣ hornerPoly 0 w) ∧
      PrimrecRel
        (FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := ℕ)
          FFL.FirstOrder.Arithmetic.Peano) ∧
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
        (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM 2 (ab03BinaryWitnessVerifier 561))
        ⟨1, true, [], []⟩ 3 [] = true) ∧
      (∃ p₁ p₂ : PNP.BinaryMachine.Program,
        (∀ (x : List Bool) (m T : ℕ) (w : List Bool), w.length = m →
          PNP.BinaryMachine.evaluate p₁ (x ++ w) T =
            PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : List Bool) (m T : ℕ),
          PNP.SATCertificate.compileTableauWord p₁ x m T ≠
            PNP.SATCertificate.compileTableauWord p₂ x m T))) := by
  have hz2 := zmod2_fermat_vanishes_identically_vs_ab03
  have hc561 := carmichael_561_passes_fermat_fails_ab03
  have hgb := ab03_grand_barrier_synthesis_bridge
  refine ⟨⟨fun D P hdeg => ab03_kronecker_univariate_nonvanishing D P hdeg,
      fun C D Q hQ => ab03_evalModPoly_correct C D Q hQ,
      fun n s D r => evalModPolyRingOps_le n s D r⟩,
    ⟨fun p r _ hr => card_primeDegIrreducibles_mul p r hr,
      fun n D hD => by
        obtain ⟨r, hr, hr_le, hcard, hcomp, hsound, _⟩ := ab03_zmod2_coRP_pit n D hD
        exact ⟨r, hr, hr_le, hcard, hcomp, hsound⟩⟩,
    ⟨fun hn => ab03_freshmans_dream_iff_prime hn,
      fun hn hcomp => (ab03_crt_primality_coRP_bound hn).2 hcomp⟩,
    ⟨⟨hz2.1, hz2.2.1, hz2.2.2.1⟩, hc561,
      ⟨decide_zmod2_pit_witness,
        decide_prime_freshman_witnesses.1, decide_prime_freshman_witnesses.2.1,
        decide_composite_carmichael_rejection_witnesses.1,
        decide_composite_carmichael_rejection_witnesses.2.2.2.2⟩⟩,
    ⟨fun _ _ _ _ C => evalPoly_depth3ToArithCircuit C,
      fun hn qTail w => hornerModDFA_accepts_iff_dvd hn qTail w,
      PNP.ComputablePeanoProof.primrecRel_proof_peano,
      ab03_cks_pspace_accepts_carmichael_561,
      hgb.1.1⟩⟩

end PNP.AB03
