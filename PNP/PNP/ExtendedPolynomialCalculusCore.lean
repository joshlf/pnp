/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.PolynomialCalculusPHPCore
import PNP.AlgebraicProofSimulations
import PNP.IdealProofSystemAndValiant
import PNP.ExtendedResEquivEF

/-!
# Extended Polynomial Calculus (`ExtPC`) Core, Soundness, and `ER`/`EF` Simulation

This module defines Cook–Reckhow / Impagliazzo–Segerlind / Hrubeš–Tzameret Extended Polynomial
Calculus (`ExtPCProof`, `extPCCNFSystem`) over arbitrary commutative rings `[CommRing R]`, proves
its unconditional soundness (`extPC_sound`), establishes a polynomial-size equivalence between the
two `PC` representations (`algCorePC_p_equiv_phpPC`), and proves polynomial simulations of `PC_R`,
`PCR_R`, Extended Resolution (`ER`), and Extended Frege (`EF`) inside `ExtPC_R`.

## Main Results

1. **Extended Polynomial Calculus (`ExtPCProof`, `extPCCNFSystem`, `extPC_sound`):**
   - Over `2 * (n + extCount)` twin variables, `extPCAxioms R cnf extDefs` encodes the lifted
     CNF clauses (`pcrClauseCircuit`), twin Boolean complementarity axioms (`pcrTwinCircuit`), and
     acyclic extension-gate constraints `x_z - x_{l₁} * x_{l₂} = 0` (`extGateAxioms`).
   - `extPC_sound`: every valid `ExtPCProof R cnf` over `[CommRing R] [Nontrivial R]` certifies
     `cnf.Unsatisfiable`.
2. **Zero-Compacting `AlgCore → PHP` Bridge and `PC_R, PCR_R ≤_p ExtPC_R`:**
   - `algCorePC_p_equiv_phpPC`: polynomial-size equivalence between `AlgebraicProofCore.PCProof`
     and `PolynomialCalculusPHP.PCProof`.
   - `pcr_p_simulates_in_extPC` & `pc_p_simulates_in_extPC`: `ExtPC_R` polynomially simulates
     `PCR_R` and `PC_R` over every `[CommRing R] [Nontrivial R]`.
3. **Polynomial Simulation of `ER` and `EF` in `ExtPC_R`:**
   - `er_p_simulates_in_extPC` & `ef_p_simulates_in_extPC`: `ExtPC_R` polynomially simulates
     Extended Resolution (`ER`) and Extended Frege (`EF`) over every nontrivial commutative ring `R`.

## References and Provenance

- Algebraic and Polynomial Calculus design patterns build on `cslib-community/cslib-frontier`
  (`CslibFrontier/Logics/Propositional/Algebraic/PolynomialCalculus/*`, `Nullstellensatz/*`)
  and `open-goat/pequalnp-proofs` (`Defs/ProofComplexity.lean`, `ProofComplexity/Helpers/L109.lean`).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

namespace PNP.ExtendedPolynomialCalculus

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing hiding Word
open PNP.BussFregePHP
open PNP.OptimalProofSystems
open PNP.IdealProofSystem
open PNP.ExtendedResAndPR

/-! ## Section 1: Extended Polynomial Calculus (`ExtPCProof`, `extPCCNFSystem`, `extPC_sound`) -/

private def emitPCRLits {R : Type} [CommRing R] {N : Nat}
    (b : AlgBuilder R (2 * N)) : List (Lit N) → AlgBuilder R (2 * N) × List Nat
  | [] => (b, [])
  | l :: ls =>
      let sv := b.emitVar (PNP.AlgebraicProofCore.pcrVar l.var (!l.sign))
      let rest := emitPCRLits sv.1 ls
      (rest.1, sv.2 :: rest.2)

private theorem emitPCRLits_spec {R S : Type} [CommRing R] [CommRing S] {N : Nat} :
    ∀ (c : List (Lit N)) {b : AlgBuilder R (2 * N)}, b.Seeded →
      ∀ (ι : R →+* S) (x : Fin (2 * N) → S),
        b.IsPrefix (emitPCRLits b c).1 ∧
        (emitPCRLits b c).1.gates.length = b.gates.length + c.length ∧
        (emitPCRLits b c).2.length = c.length ∧
        (∀ w ∈ (emitPCRLits b c).2, w < (emitPCRLits b c).1.gates.length) ∧
        (emitPCRLits b c).2.map ((emitPCRLits b c).1.evalWire ι x) =
          c.map (fun l => x (PNP.AlgebraicProofCore.pcrVar l.var (!l.sign)))
  | [], b, _, _, _ => by
      dsimp only [emitPCRLits]
      exact ⟨AlgBuilder.IsPrefix.refl b, Nat.add_zero _, rfl, (fun _ h => nomatch h), rfl⟩
  | l :: ls, b, hs, ι, x => by
      dsimp only [emitPCRLits]
      have sv := b.emitVar_spec (PNP.AlgebraicProofCore.pcrVar l.var (!l.sign)) ι x
      have hih := emitPCRLits_spec ls (hs.mono sv.1) ι x
      refine ⟨sv.1.trans hih.1, ?_, ?_, ?_, ?_⟩
      · rw [hih.2.1, sv.2.1]; simp only [List.length_cons]; omega
      · simp only [List.length_cons, hih.2.2.1]
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hmem
        · exact Nat.lt_of_lt_of_le sv.2.2.1 hih.1.length_le
        · exact hih.2.2.2.1 w hmem
      · simp only [List.map_cons]
        rw [hih.1.evalWire_eq sv.2.2.1 ι x, sv.2.2.2.1, hih.2.2.2.2]

/-- Single-monomial `PCR`-style circuit encoding clause `c : Clause N` over `2 * N` twin
variables: `∏_{l ∈ c} X (pcrVar l.var (!l.sign))`. -/
def pcrClauseCircuit (R : Type) [CommRing R] {N : Nat} (c : Clause N) : AlgCircuit R (2 * N) :=
  let s1 := emitPCRLits (AlgBuilder.init R (2 * N)) c
  let s2 := s1.1.emitProd s1.2
  s2.1.toCircuit s2.2

/-- Exact algebraic evaluation of `pcrClauseCircuit R c` in any `R`-algebra `S`. -/
theorem pcrClauseCircuit_evalHom {R S : Type} [CommRing R] [CommRing S] {N : Nat}
    (ι : R →+* S) (c : Clause N) (x : Fin (2 * N) → S) :
    (pcrClauseCircuit R c).evalHom ι x =
      (c.map fun l => x (PNP.AlgebraicProofCore.pcrVar l.var (!l.sign))).prod := by
  dsimp only [pcrClauseCircuit]
  rw [AlgBuilder.evalHom_toCircuit]
  have hs0 : (AlgBuilder.init R (2 * N)).Seeded := (AlgBuilder.init_seeded R (2 * N)).1
  have h1 := emitPCRLits_spec c hs0 ι x
  have h2 := AlgBuilder.emitProd_spec (emitPCRLits (AlgBuilder.init R (2 * N)) c).2
    (hs0.mono h1.1) h1.2.2.2.1 ι x
  rw [h2.2.2.2.1, h1.2.2.2.2]

/-- Multivariate polynomial represented by `pcrClauseCircuit R c` equals `pcrClausePoly R c`. -/
theorem pcrClauseCircuit_toMvPoly {R : Type} [CommRing R] {N : Nat} (c : Clause N) :
    (pcrClauseCircuit R c).toMvPoly = PNP.AlgebraicProofCore.pcrClausePoly R c := by
  dsimp only [AlgCircuit.toMvPoly, PNP.AlgebraicProofCore.pcrClausePoly]
  rw [pcrClauseCircuit_evalHom]

/-- Gate count bound `(pcrClauseCircuit R c).numGates = 3 + 2 * c.length`. -/
theorem pcrClauseCircuit_numGates {R : Type} [CommRing R] {N : Nat} (c : Clause N) :
    (pcrClauseCircuit R c).numGates = 3 + 2 * c.length := by
  dsimp only [pcrClauseCircuit, AlgCircuit.numGates, AlgBuilder.toCircuit]
  have hs0 : (AlgBuilder.init R (2 * N)).Seeded := (AlgBuilder.init_seeded R (2 * N)).1
  have hlen0 : (AlgBuilder.init R (2 * N)).gates.length = 3 := (AlgBuilder.init_seeded R (2 * N)).2
  have h1 := emitPCRLits_spec c hs0 (RingHom.id R) (fun _ => 0)
  have h2 := AlgBuilder.emitProd_spec (emitPCRLits (AlgBuilder.init R (2 * N)) c).2
    (hs0.mono h1.1) h1.2.2.2.1 (RingHom.id R) (fun _ => 0)
  rw [h2.2.1, h1.2.1, h1.2.2.1, hlen0]
  omega

/-- Twin complementarity circuit `X (pcrVar v true) + X (pcrVar v false) - 1` for `v : Fin N`. -/
def pcrTwinCircuit (R : Type) [CommRing R] {N : Nat} (v : Fin N) : AlgCircuit R (2 * N) :=
  let b0 := AlgBuilder.init R (2 * N)
  let s1 := b0.emitVar (PNP.AlgebraicProofCore.pcrVar v true)
  let s2 := s1.1.emitVar (PNP.AlgebraicProofCore.pcrVar v false)
  let s3 := s2.1.emitAdd s1.2 s2.2
  let s4 := s3.1.emitSub s3.2 1
  s4.1.toCircuit s4.2

/-- Exact algebraic evaluation of `pcrTwinCircuit R v` in any `R`-algebra `S`. -/
theorem pcrTwinCircuit_evalHom {R S : Type} [CommRing R] [CommRing S] {N : Nat}
    (ι : R →+* S) (v : Fin N) (x : Fin (2 * N) → S) :
    (pcrTwinCircuit R v).evalHom ι x =
      x (PNP.AlgebraicProofCore.pcrVar v true) + x (PNP.AlgebraicProofCore.pcrVar v false) - 1 := by
  dsimp only [pcrTwinCircuit]
  rw [AlgBuilder.evalHom_toCircuit]
  let b0 := AlgBuilder.init R (2 * N)
  let s1 := b0.emitVar (PNP.AlgebraicProofCore.pcrVar v true)
  let s2 := s1.1.emitVar (PNP.AlgebraicProofCore.pcrVar v false)
  let s3 := s2.1.emitAdd s1.2 s2.2
  have hs0 : b0.Seeded := (AlgBuilder.init_seeded R (2 * N)).1
  have h1 := b0.emitVar_spec (PNP.AlgebraicProofCore.pcrVar v true) ι x
  have h2 := s1.1.emitVar_spec (PNP.AlgebraicProofCore.pcrVar v false) ι x
  have h3 := s2.1.emitAdd_spec s1.2 s2.2 ι x
  have hs3 : s3.1.Seeded := ((hs0.mono h1.1).mono h2.1).mono h3.1
  have h4 := s3.1.emitSub_spec hs3 h3.2.2.1 1 ι x
  have hb3 := hs3.base_wires ι x
  rw [h4.2.2.2.1, hb3.2.2.1, h3.2.2.2.1, h2.1.evalWire_eq h1.2.2.1 ι x, h1.2.2.2.1, h2.2.2.2.1]

/-- Multivariate polynomial represented by `pcrTwinCircuit R v` equals `twinBoolAx R v`. -/
theorem pcrTwinCircuit_toMvPoly {R : Type} [CommRing R] {N : Nat} (v : Fin N) :
    (pcrTwinCircuit R v).toMvPoly = PNP.AlgebraicProofCore.twinBoolAx R v := by
  dsimp only [AlgCircuit.toMvPoly, PNP.AlgebraicProofCore.twinBoolAx]
  exact pcrTwinCircuit_evalHom MvPolynomial.C v MvPolynomial.X

/-- Degree bound `(pcrTwinCircuit R v).toMvPoly.totalDegree ≤ 1`. -/
theorem pcrTwinCircuit_totalDegree_le {R : Type} [CommRing R] {N : Nat} (v : Fin N) :
    (pcrTwinCircuit R v).toMvPoly.totalDegree ≤ 1 := by
  rw [pcrTwinCircuit_toMvPoly]
  dsimp only [PNP.AlgebraicProofCore.twinBoolAx]
  rw [sub_eq_add_neg]
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
  · refine le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le (PNP.PolynomialCalculusPHP.totalDegree_X_le_one _)
        (PNP.PolynomialCalculusPHP.totalDegree_X_le_one _))
  · rw [← map_one MvPolynomial.C, ← map_neg MvPolynomial.C, MvPolynomial.totalDegree_C]
    exact Nat.zero_le _

/-- Extension gate circuit `X (pcrVar z true) - X (pcrVar d.lit1.var d.lit1.sign) *
X (pcrVar d.lit2.var d.lit2.sign)` encoding `z ↔ (d.lit1 ∧ d.lit2)` algebraically. -/
def extGateCircuit (R : Type) [CommRing R] {N : Nat} (z : Fin N) (d : ERExtDef N) :
    AlgCircuit R (2 * N) :=
  let b0 := AlgBuilder.init R (2 * N)
  let s0 := b0.emitVar (PNP.AlgebraicProofCore.pcrVar z true)
  let s1 := s0.1.emitVar (PNP.AlgebraicProofCore.pcrVar d.lit1.var d.lit1.sign)
  let s2 := s1.1.emitVar (PNP.AlgebraicProofCore.pcrVar d.lit2.var d.lit2.sign)
  let s3 := s2.1.emitMul s1.2 s2.2
  let s4 := s3.1.emitSub s0.2 s3.2
  s4.1.toCircuit s4.2

/-- Exact algebraic evaluation of `extGateCircuit R z d` in any `R`-algebra `S`. -/
theorem extGateCircuit_evalHom {R S : Type} [CommRing R] [CommRing S] {N : Nat}
    (ι : R →+* S) (z : Fin N) (d : ERExtDef N) (x : Fin (2 * N) → S) :
    (extGateCircuit R z d).evalHom ι x =
      x (PNP.AlgebraicProofCore.pcrVar z true) -
        x (PNP.AlgebraicProofCore.pcrVar d.lit1.var d.lit1.sign) *
          x (PNP.AlgebraicProofCore.pcrVar d.lit2.var d.lit2.sign) := by
  dsimp only [extGateCircuit]
  rw [AlgBuilder.evalHom_toCircuit]
  let b0 := AlgBuilder.init R (2 * N)
  let s0 := b0.emitVar (PNP.AlgebraicProofCore.pcrVar z true)
  let s1 := s0.1.emitVar (PNP.AlgebraicProofCore.pcrVar d.lit1.var d.lit1.sign)
  let s2 := s1.1.emitVar (PNP.AlgebraicProofCore.pcrVar d.lit2.var d.lit2.sign)
  let s3 := s2.1.emitMul s1.2 s2.2
  let s4 := s3.1.emitSub s0.2 s3.2
  have h0 := b0.emitVar_spec (PNP.AlgebraicProofCore.pcrVar z true) ι x
  have h1 := s0.1.emitVar_spec (PNP.AlgebraicProofCore.pcrVar d.lit1.var d.lit1.sign) ι x
  have h2 := s1.1.emitVar_spec (PNP.AlgebraicProofCore.pcrVar d.lit2.var d.lit2.sign) ι x
  have h3 := s2.1.emitMul_spec s1.2 s2.2 ι x
  have hs0 : b0.Seeded := (AlgBuilder.init_seeded R (2 * N)).1
  have hs3 : s3.1.Seeded := (((hs0.mono h0.1).mono h1.1).mono h2.1).mono h3.1
  have hs03 : s0.1.IsPrefix s3.1 := h1.1.trans (h2.1.trans h3.1)
  have hw0 : s0.2 < s3.1.gates.length :=
    Nat.lt_of_lt_of_le h0.2.2.1 (by
      obtain ⟨extra, hex⟩ := hs03
      rw [hex, List.length_append]
      exact Nat.le_add_right _ _)
  have h4 := s3.1.emitSub_spec hs3 hw0 s3.2 ι x
  rw [h4.2.2.2.1]
  rw [hs03.evalWire_eq h0.2.2.1 ι x, h0.2.2.2.1, h3.2.2.2.1, h2.1.evalWire_eq h1.2.2.1 ι x,
    h1.2.2.2.1, h2.2.2.2.1]

/-- Degree bound `(extGateCircuit R z d).toMvPoly.totalDegree ≤ 2`. -/
theorem extGateCircuit_totalDegree_le {R : Type} [CommRing R] {N : Nat} (z : Fin N) (d : ERExtDef N) :
    (extGateCircuit R z d).toMvPoly.totalDegree ≤ 2 := by
  dsimp only [AlgCircuit.toMvPoly]
  rw [extGateCircuit_evalHom]
  rw [sub_eq_add_neg]
  refine le_trans (MvPolynomial.totalDegree_add _ _)
    (max_le (le_trans (PNP.PolynomialCalculusPHP.totalDegree_X_le_one _) (by decide)) ?_)
  rw [PNP.PolynomialCalculusPHP.totalDegree_neg_eq]
  exact le_trans (MvPolynomial.totalDegree_mul _ _)
    (Nat.add_le_add (PNP.PolynomialCalculusPHP.totalDegree_X_le_one _)
      (PNP.PolynomialCalculusPHP.totalDegree_X_le_one _))

/-- Generate the list of extension gate circuits for `extDefs` starting at extension offset `idx`. -/
def extGateAxioms (R : Type) [CommRing R] (n k : Nat) :
    Nat → List (ERExtDef (n + k)) → List (AlgCircuit R (2 * (n + k)))
  | _, [] => []
  | idx, d :: rest =>
      if h : n + idx < n + k then
        extGateCircuit R ⟨n + idx, h⟩ d :: extGateAxioms R n k (idx + 1) rest
      else []

/-- Exact length of `extGateAxioms R n k idx defs` when `idx + defs.length ≤ k`. -/
theorem extGateAxioms_length (R : Type) [CommRing R] (n k : Nat) :
    ∀ (idx : Nat) (defs : List (ERExtDef (n + k))), idx + defs.length ≤ k →
      (extGateAxioms R n k idx defs).length = defs.length
  | _, [], _ => rfl
  | idx, d :: rest, hlen => by
      have hlt : n + idx < n + k := by simp only [List.length_cons] at hlen; omega
      dsimp only [extGateAxioms]
      rw [dite_eq_left_of_eq_true (eq_true hlt), List.length_cons, List.length_cons,
        extGateAxioms_length R n k (idx + 1) rest (by simp only [List.length_cons] at hlen; omega)]

/-- Full `ExtPC` axiom system over `2 * (n + extDefs.length)` twin variables combining
lifted base CNF clauses, twin Boolean axioms, and acyclic extension gate definitions. -/
def extPCAxioms (R : Type) [CommRing R] {n k : Nat} (cnf : CNF n)
    (extDefs : List (ERExtDef (n + k))) : List (AlgCircuit R (2 * (n + k))) :=
  (liftCNF k cnf).map (pcrClauseCircuit R) ++
    (List.finRange (n + k)).map (pcrTwinCircuit R) ++
    extGateAxioms R n k 0 extDefs

/-- **Cook–Reckhow / Impagliazzo–Segerlind Extended Polynomial Calculus (`ExtPCProof`):**
introduces `extCount` acyclic conjunction extension variables `z_j ↔ (ℓ₁ ∧ ℓ₂)` and refutes the
extended twin-variable polynomial system in `PC`. -/
structure ExtPCProof (R : Type) [CommRing R] {n : Nat} (cnf : CNF n) where
  extCount : Nat
  extDefs : List (ERExtDef (n + extCount))
  extLen : extDefs.length = extCount
  extValid : erExtDefsValid n extCount 0 extDefs = true
  pcProof : PNP.PolynomialCalculusPHP.PCProof R (extPCAxioms R cnf extDefs)

/-- Syntactic symbol size of an Extended Polynomial Calculus refutation: `extCount + pcProof.size`. -/
def ExtPCProof.size {R : Type} [CommRing R] {n : Nat} {cnf : CNF n} (π : ExtPCProof R cnf) : Nat :=
  π.extCount + π.pcProof.size

/-- Every `ExtPCProof` has positive size (`1 ≤ π.size`). -/
theorem ExtPCProof.one_le_size {R : Type} [CommRing R] {n : Nat} {cnf : CNF n}
    (π : ExtPCProof R cnf) : 1 ≤ π.size := by
  have hne := π.pcProof.nonempty
  cases hls : π.pcProof.lines with
  | nil => exact absurd hls hne
  | cons l ls =>
      dsimp only [ExtPCProof.size, PNP.PolynomialCalculusPHP.PCProof.size]
      rw [hls]
      simp only [List.map_cons, List.sum_cons]
      omega

private theorem local_erExtendWordAux_prefix {N : Nat} (acc : List Bool) (defs : List (ERExtDef N))
    (i : Nat) (hi : i < acc.length) :
    (erExtendWordAux acc defs).getD i false = acc.getD i false := by
  induction defs generalizing acc with
  | nil => rfl
  | cons d rest ih =>
      dsimp only [erExtendWordAux]
      have hi' : i < (acc ++ [d.lit1.eval (wordToAssign N acc) &&
          d.lit2.eval (wordToAssign N acc)]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [ih _ hi', List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hi]

private theorem erExtendWordAux_ext_var_eq {n k : Nat} :
    ∀ (idx : Nat) (acc : List Bool) (defs : List (ERExtDef (n + k))),
      acc.length = n + idx → erExtDefsValid n k idx defs = true →
      (hLen : idx + defs.length ≤ k) →
      ∀ (j : Nat) (hj : j < defs.length),
        let full := wordToAssign (n + k) (erExtendWordAux acc defs)
        full ⟨n + idx + j, by omega⟩ =
          ((defs[j]'hj).lit1.eval full && (defs[j]'hj).lit2.eval full)
  | _, _, [], _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | idx, acc, d :: rest, hAcc, hVal, hLen, j, hj => by
      simp only [erExtDefsValid, Bool.and_eq_true, decide_eq_true_eq] at hVal
      obtain ⟨⟨hl1, hl2⟩, hrest⟩ := hVal
      set cur := wordToAssign (n + k) acc
      set bit := d.lit1.eval cur && d.lit2.eval cur
      set acc' := acc ++ [bit]
      have hAcc' : acc'.length = n + (idx + 1) := by
        rw [List.length_append, List.length_singleton, hAcc]; omega
      have hLen' : (idx + 1) + rest.length ≤ k := by simp only [List.length_cons] at hLen; omega
      cases j with
      | zero =>
          dsimp only [erExtendWordAux]
          set full := wordToAssign (n + k) (erExtendWordAux acc' rest)
          have hlt : n + idx < n + k := by simp only [List.length_cons] at hLen; omega
          have hlit_eq : ∀ (u : Fin (n + k)), u.val < n + idx → full u = cur u := fun u hu => by
            dsimp only [full, cur, wordToAssign]
            have hu' : u.val < acc'.length := by rw [hAcc']; omega
            have hu0 : u.val < acc.length := by rw [hAcc]; omega
            rw [← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD,
              local_erExtendWordAux_prefix acc' rest u.val hu',
              List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_append_left hu0]
          have hf_eq : full ⟨n + idx, hlt⟩ = bit := by
            dsimp only [full, wordToAssign]
            have hu' : n + idx < acc'.length := by rw [hAcc']; omega
            rw [← List.getD_eq_getElem?_getD,
              local_erExtendWordAux_prefix acc' rest (n + idx) hu',
              List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hAcc]),
              hAcc, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          have hev : ∀ l : Lit (n + k), l.var.val < n + idx → l.eval full = l.eval cur :=
            fun l hl => by dsimp only [Lit.eval]; rw [hlit_eq l.var hl]
          have hfull_z : full ⟨n + idx + 0, by omega⟩ = full ⟨n + idx, hlt⟩ := rfl
          rw [hfull_z, hf_eq]
          dsimp only [List.getElem_cons_zero]
          rw [hev d.lit1 hl1, hev d.lit2 hl2]
      | succ j' =>
          have hj' : j' < rest.length := by simp only [List.length_cons] at hj; omega
          have ih := erExtendWordAux_ext_var_eq (idx + 1) acc' rest hAcc' hrest hLen' j' hj'
          have hfin : (⟨n + idx + (j' + 1), by omega⟩ : Fin (n + k)) =
              ⟨n + (idx + 1) + j', by omega⟩ := by
            apply Fin.ext; simp only; omega
          dsimp only [erExtendWordAux]
          rw [hfin]
          exact ih

private theorem pcrBoolAssign_eval_lit {R : Type} [CommRing R] {N : Nat}
    (α : Assignment N) (l : Lit N) :
    PNP.AlgebraicProofCore.pcrBoolAssign R α (PNP.AlgebraicProofCore.pcrVar l.var l.sign) =
      if l.eval α then 1 else 0 := by
  dsimp only [PNP.AlgebraicProofCore.pcrBoolAssign]
  rw [PNP.AlgebraicProofCore.pcrPol_pcrVar, PNP.AlgebraicProofCore.pcrUnvar_pcrVar]
  rcases l with ⟨v, (_ | _)⟩ <;> cases ha : α v <;> simp [Lit.eval, ha]

private theorem extGateAxioms_eval_zero {R : Type} [CommRing R] {n k : Nat}
    (a : Assignment (n + k)) :
    ∀ (idx : Nat) (defs : List (ERExtDef (n + k))) (hlen : idx + defs.length ≤ k),
      (∀ (j : Nat) (hj : j < defs.length),
        a ⟨n + idx + j, by omega⟩ =
          ((defs[j]'hj).lit1.eval a && (defs[j]'hj).lit2.eval a)) →
      ∀ C ∈ extGateAxioms R n k idx defs,
        C.eval (PNP.AlgebraicProofCore.pcrBoolAssign R a) = 0
  | _, [], _, _, _, hmem => nomatch hmem
  | idx, d :: rest, hlen, ha_eq, C, hmem => by
      have hlt : n + idx < n + k := by simp only [List.length_cons] at hlen; omega
      have hlen' : (idx + 1) + rest.length ≤ k := by simp only [List.length_cons] at hlen; omega
      dsimp only [extGateAxioms] at hmem
      rw [dite_eq_left_of_eq_true (eq_true hlt)] at hmem
      rcases List.mem_cons.mp hmem with rfl | htail
      · dsimp only [AlgCircuit.eval]
        rw [extGateCircuit_evalHom]
        have hz0 := ha_eq 0 (Nat.zero_lt_succ _)
        dsimp only [List.getElem_cons_zero] at hz0
        have hz_eq : PNP.AlgebraicProofCore.pcrBoolAssign R a
            (PNP.AlgebraicProofCore.pcrVar ⟨n + idx, hlt⟩ true) =
            if a ⟨n + idx, hlt⟩ then 1 else 0 := by
          dsimp only [PNP.AlgebraicProofCore.pcrBoolAssign]
          rw [PNP.AlgebraicProofCore.pcrPol_pcrVar, PNP.AlgebraicProofCore.pcrUnvar_pcrVar]
          rfl
        rw [hz_eq, pcrBoolAssign_eval_lit a d.lit1, pcrBoolAssign_eval_lit a d.lit2]
        have hfin0 : (⟨n + idx + 0, by omega⟩ : Fin (n + k)) = ⟨n + idx, hlt⟩ := rfl
        rw [← hfin0, hz0]
        cases d.lit1.eval a <;> cases d.lit2.eval a <;> simp
      · refine extGateAxioms_eval_zero a (idx + 1) rest hlen' ?_ C htail
        intro j hj
        have hfin : (⟨n + idx + (j + 1), by omega⟩ : Fin (n + k)) =
            ⟨n + (idx + 1) + j, by omega⟩ := by
          apply Fin.ext; simp only; omega
        rw [← hfin]
        exact ha_eq (j + 1) (Nat.succ_lt_succ hj)

/-- **Soundness of Extended Polynomial Calculus (`extPC_sound`):**
Every valid `ExtPCProof R cnf` over `[CommRing R] [Nontrivial R]` certifies `cnf.Unsatisfiable`. -/
theorem extPC_sound {R : Type} [CommRing R] [Nontrivial R] {n : Nat} {cnf : CNF n}
    (π : ExtPCProof R cnf) : cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      exfalso
      let a' : Assignment (n + π.extCount) := erExtendAssign a π.extDefs
      let x := PNP.AlgebraicProofCore.pcrBoolAssign R a'
      have hbool : ∀ v : Fin (2 * (n + π.extCount)), x v ^ 2 - x v = 0 := by
        intro v
        dsimp only [x, PNP.AlgebraicProofCore.pcrBoolAssign]
        split_ifs <;> ring
      let axs := extPCAxioms R cnf π.extDefs
      have hax : ∀ j : Fin axs.length, (axs[j.val]'j.isLt).eval x = 0 := by
        intro j
        have hmem : axs[j.val]'j.isLt ∈ extPCAxioms R cnf π.extDefs :=
          List.getElem_mem j.isLt
        dsimp only [extPCAxioms] at hmem
        rcases List.mem_append.mp hmem with hleft | hgate
        · rcases List.mem_append.mp hleft with hclause | htwin
          · obtain ⟨c', hc', hce⟩ := List.mem_map.mp hclause
            obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
            rw [← hce]
            dsimp only [AlgCircuit.eval]
            rw [← AlgCircuit.eval₂Hom_toMvPoly (RingHom.id R), pcrClauseCircuit_toMvPoly]
            change MvPolynomial.eval x (PNP.AlgebraicProofCore.pcrClausePoly R (liftClause π.extCount c)) = 0
            rw [PNP.AlgebraicProofCore.eval_pcrClausePoly]
            have hceval : (liftClause π.extCount c).eval a' = true := by
              rw [PNP.ExtendedResAndPR.liftClause_eval]
              have hfn : (fun v => a' (Fin.castAdd π.extCount v)) = a :=
                funext (erExtendAssign_base a π.extDefs)
              rw [hfn]
              exact (CNF.eval_eq_true_iff cnf a).mp ha c hc
            simp [hceval]
          · obtain ⟨v, _, hve⟩ := List.mem_map.mp htwin
            rw [← hve]
            dsimp only [AlgCircuit.eval]
            rw [pcrTwinCircuit_evalHom]
            dsimp only [x, PNP.AlgebraicProofCore.pcrBoolAssign]
            rw [PNP.AlgebraicProofCore.pcrPol_pcrVar, PNP.AlgebraicProofCore.pcrUnvar_pcrVar,
              PNP.AlgebraicProofCore.pcrPol_pcrVar, PNP.AlgebraicProofCore.pcrUnvar_pcrVar]
            cases a' v <;> simp
        · refine extGateAxioms_eval_zero a' 0 π.extDefs (by rw [Nat.zero_add, π.extLen]) ?_ _ hgate
          intro j' hj'
          exact erExtendWordAux_ext_var_eq 0 ((List.finRange n).map a) π.extDefs
            (by simp) π.extValid (by rw [Nat.zero_add, π.extLen]) j' hj'
      obtain ⟨j, hj⟩ := PNP.PolynomialCalculusPHP.pcProof_sound π.pcProof x hbool
      exact hj (hax j)

/-- Extended Polynomial Calculus (`ExtPC_R`) packaged as a `CNFProofSystem` over any
nontrivial commutative ring `R`. -/
noncomputable def extPCCNFSystem (R : Type) [CommRing R] [Nontrivial R] : CNFProofSystem where
  Proof cnf := ExtPCProof R cnf
  size π := π.size
  sound π := extPC_sound π

/-! ## Section 2: Zero-Compacting `AlgCore → PHP` Bridge and `PC_R, PCR_R ≤_p ExtPC_R` -/

private theorem mvPolyToSparsePoly_symbolSize_le {R : Type} [CommRing R] {N : Nat}
    (p : MvPolynomial (Fin N) R) :
    (PNP.PolynomialCalculusPHP.mvPolyToSparsePoly p).symbolSize ≤
      p.support.card * (p.totalDegree + 1) := by
  classical
  let s := PNP.PolynomialCalculusPHP.mvPolyToSparsePoly p
  have hlen : s.length = p.support.card := by
    dsimp only [s, PNP.PolynomialCalculusPHP.mvPolyToSparsePoly]
    rw [List.length_map, Finset.length_toList]
  have heach : ∀ t ∈ s, t.2.length + 1 ≤ p.totalDegree + 1 := by
    intro t ht
    dsimp only [s, PNP.PolynomialCalculusPHP.mvPolyToSparsePoly] at ht
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    have he_supp : e ∈ p.support := Finset.mem_toList.mp he
    have hgen : ∀ (vs : List (Fin N)) (f : Fin N → Nat),
        (vs.flatMap fun v => List.replicate (f v) v).length = (vs.map f).sum := by
      intro vs f
      induction vs with
      | nil => simp
      | cons u us ihu => simp [List.flatMap_cons, List.length_replicate, ihu]
    have hlen_e : ((List.finRange N).flatMap fun v => List.replicate (e v) v).length =
        e.sum (fun _ k => k) := by
      rw [hgen (List.finRange N) e]
      have hfin : ((List.finRange N).map e).sum = ∑ v : Fin N, e v := by
        have hgo : ∀ (l : List (Fin N)), l.Nodup → (l.map e).sum = ∑ v ∈ l.toFinset, e v := by
          intro l hnd
          induction l with
          | nil => simp
          | cons u us ih =>
              rw [List.nodup_cons] at hnd
              have hu : u ∉ us.toFinset := by simpa [List.mem_toFinset] using hnd.1
              rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert hu, ih hnd.2]
        rw [hgo (List.finRange N) (List.nodup_finRange N)]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext x; simp
      rw [hfin]
      exact (Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => by
        simp only [Finsupp.mem_support_iff, not_not] at hv
        exact hv)).symm
    have hdeg := MvPolynomial.le_totalDegree he_supp
    dsimp only
    rw [hlen_e]
    exact Nat.succ_le_succ hdeg
  have hsum_gen : ∀ l : SparsePoly R N,
      (∀ t ∈ l, t.2.length + 1 ≤ p.totalDegree + 1) →
      (l.map fun t => t.2.length + 1).sum ≤ l.length * (p.totalDegree + 1) := by
    intro l hl
    induction l with
    | nil => simp
    | cons t ts ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
        exact Nat.add_le_add
          (ih (fun u hu => hl u (List.mem_cons_of_mem t hu)))
          (hl t List.mem_cons_self)
  have hsum := hsum_gen s heach
  rw [hlen] at hsum
  exact hsum

private structure CompactPCState (R : Type) [CommRing R] {N : Nat}
    (axiomsCore : List (MvPolynomial (Fin N) R))
    (axiomsPhp : List (AlgCircuit R N))
    (D : Nat) where
  prevAlg : List (MvPolynomial (Fin N) R)
  lines : List (PNP.PolynomialCalculusPHP.PCLine R N)
  nonempty : lines ≠ []
  valid : PNP.PolynomialCalculusPHP.PCValid axiomsPhp [] lines
  line0_zero : PNP.PolynomialCalculusPHP.sparsePolyToMvPoly (lines[0]'(List.length_pos_of_ne_nil nonempty)).poly = 0
  idxMap : Nat → Nat
  map_ok : ∀ k (hk : k < prevAlg.length),
    ∃ hlt : idxMap k < lines.length,
      PNP.PolynomialCalculusPHP.sparsePolyToMvPoly (lines[idxMap k]'hlt).poly = prevAlg[k]'hk
  deg_le : ∀ l ∈ lines,
    (PNP.PolynomialCalculusPHP.sparsePolyToMvPoly l.poly).totalDegree ≤
      D + (prevAlg.map PNP.AlgebraicProofCore.polySize).sum
  sym_le : (lines.map fun l => l.poly.symbolSize + 1).sum ≤
    lines.length + (prevAlg.map PNP.AlgebraicProofCore.polySize).sum *
      (D + (prevAlg.map PNP.AlgebraicProofCore.polySize).sum + 1)
  len_le : lines.length ≤ 1 + (prevAlg.map PNP.AlgebraicProofCore.polySize).sum

private theorem compactPC_emitLine_deg {R : Type} [CommRing R] {N : Nat}
    {axiomsCore : List (MvPolynomial (Fin N) R)} {axiomsPhp : List (AlgCircuit R N)} {D : Nat}
    (hD2 : 2 ≤ D) (hD_ax : ∀ j (hj : j < axiomsCore.length), (axiomsCore[j]'hj).totalDegree ≤ D)
    (st : CompactPCState R axiomsCore axiomsPhp D) (s : PNP.AlgebraicProofCore.PCStep R N) :
    (PNP.AlgebraicProofCore.pcEvalStep axiomsCore st.prevAlg s).totalDegree ≤
      D + (st.prevAlg.map PNP.AlgebraicProofCore.polySize).sum + 1 := by
  classical
  have hS0 : D + (st.prevAlg.map PNP.AlgebraicProofCore.polySize).sum ≤
      D + (st.prevAlg.map PNP.AlgebraicProofCore.polySize).sum + 1 := Nat.le_add_right _ 1
  cases s with
  | axiomStep j =>
      dsimp only [PNP.AlgebraicProofCore.pcEvalStep]
      by_cases hj : j < axiomsCore.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
        exact le_trans (hD_ax j hj) (by omega)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj), Option.getD_none]
        simp
  | boolStep i =>
      dsimp only [PNP.AlgebraicProofCore.pcEvalStep]
      rw [sub_eq_add_neg]
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · rw [sq]
        exact le_trans (MvPolynomial.totalDegree_mul _ _)
          (Nat.add_le_add (PNP.PolynomialCalculusPHP.totalDegree_X_le_one _)
            (PNP.PolynomialCalculusPHP.totalDegree_X_le_one _) |>.trans (by omega))
      · rw [PNP.PolynomialCalculusPHP.totalDegree_neg_eq]
        exact le_trans (PNP.PolynomialCalculusPHP.totalDegree_X_le_one _) (by omega)
  | lincomb a idx₁ b idx₂ =>
      dsimp only [PNP.AlgebraicProofCore.pcEvalStep]
      have hd_prev : ∀ idx, (st.prevAlg.getD idx 0).totalDegree ≤
          D + (st.prevAlg.map PNP.AlgebraicProofCore.polySize).sum := fun idx => by
        by_cases hi : idx < st.prevAlg.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
          obtain ⟨hlt, heq⟩ := st.map_ok idx hi
          rw [← heq]
          exact st.deg_le _ (List.getElem_mem hlt)
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none]
          simp
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · exact le_trans (MvPolynomial.totalDegree_smul_le _ _) (le_trans (hd_prev idx₁) (by omega))
      · exact le_trans (MvPolynomial.totalDegree_smul_le _ _) (le_trans (hd_prev idx₂) (by omega))
  | mulVar idx v =>
      dsimp only [PNP.AlgebraicProofCore.pcEvalStep]
      have hd_prev : (st.prevAlg.getD idx 0).totalDegree ≤
          D + (st.prevAlg.map PNP.AlgebraicProofCore.polySize).sum := by
        by_cases hi : idx < st.prevAlg.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
          obtain ⟨hlt, heq⟩ := st.map_ok idx hi
          rw [← heq]
          exact st.deg_le _ (List.getElem_mem hlt)
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none]
          simp
      exact le_trans (MvPolynomial.totalDegree_mul _ _)
        (Nat.add_le_add (PNP.PolynomialCalculusPHP.totalDegree_X_le_one _) hd_prev |>.trans (by omega))

private noncomputable def compactAlgPC_step {R : Type} [CommRing R] {N : Nat}
    {axiomsCore : List (MvPolynomial (Fin N) R)} {axiomsPhp : List (AlgCircuit R N)} {D : Nat}
    (hax_len : axiomsCore.length = axiomsPhp.length)
    (hax_eq : ∀ j (h1 : j < axiomsCore.length) (h2 : j < axiomsPhp.length),
      axiomsCore[j]'h1 = (axiomsPhp[j]'h2).toMvPoly)
    (hD2 : 2 ≤ D) (hD_ax : ∀ j (hj : j < axiomsCore.length), (axiomsCore[j]'hj).totalDegree ≤ D)
    (st : CompactPCState R axiomsCore axiomsPhp D) (s : PNP.AlgebraicProofCore.PCStep R N) :
    CompactPCState R axiomsCore axiomsPhp D :=
  letI := Classical.decEq (MvPolynomial (Fin N) R)
  let p := PNP.AlgebraicProofCore.pcEvalStep axiomsCore st.prevAlg s
  let prev' := st.prevAlg ++ [p]
  let idxLookup (idx : Nat) : Nat := if h : idx < st.prevAlg.length then st.idxMap idx else 0
  have hLookup_lt : ∀ idx, idxLookup idx < st.lines.length := fun idx => by
    dsimp only [idxLookup]
    split_ifs with h
    · exact (st.map_ok idx h).1
    · exact List.length_pos_of_ne_nil st.nonempty
  have hLookup_eq : ∀ idx,
      PNP.PolynomialCalculusPHP.sparsePolyToMvPoly
        (st.lines[idxLookup idx]'(hLookup_lt idx)).poly = st.prevAlg.getD idx 0 := fun idx => by
    dsimp only [idxLookup]
    split_ifs with h
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
      exact (st.map_ok idx h).2
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h), Option.getD_none]
      exact st.line0_zero
  if hp0 : p = 0 then
    { prevAlg := prev'
      lines := st.lines
      nonempty := st.nonempty
      valid := st.valid
      line0_zero := st.line0_zero
      idxMap := fun k => if k < st.prevAlg.length then st.idxMap k else 0
      map_ok := fun k hk => by
        simp only [prev', List.length_append, List.length_singleton] at hk
        by_cases hlt : k < st.prevAlg.length
        · simp only [hlt, ↓reduceIte, prev', List.getElem_append_left hlt]
          exact st.map_ok k hlt
        · have hkeq : k = st.prevAlg.length := by omega
          subst hkeq
          simp only [lt_irrefl, ↓reduceIte, prev', List.getElem_append_right (Nat.le_refl _),
            Nat.sub_self, List.getElem_cons_zero]
          exact ⟨List.length_pos_of_ne_nil st.nonempty, by rw [st.line0_zero, hp0]⟩
      deg_le := fun l hl => by
        have hps : PNP.AlgebraicProofCore.polySize p = 0 := by
          dsimp only [PNP.AlgebraicProofCore.polySize]; rw [hp0]; simp
        have hsum : (prev'.map PNP.AlgebraicProofCore.polySize).sum =
            (st.prevAlg.map PNP.AlgebraicProofCore.polySize).sum := by
          simp [prev', hps]
        rw [hsum]; exact st.deg_le l hl
      sym_le := by
        have hps : PNP.AlgebraicProofCore.polySize p = 0 := by
          dsimp only [PNP.AlgebraicProofCore.polySize]; rw [hp0]; simp
        have hsum : (prev'.map PNP.AlgebraicProofCore.polySize).sum =
            (st.prevAlg.map PNP.AlgebraicProofCore.polySize).sum := by
          simp [prev', hps]
        rw [hsum]; exact st.sym_le
      len_le := by
        have hps : PNP.AlgebraicProofCore.polySize p = 0 := by
          dsimp only [PNP.AlgebraicProofCore.polySize]; rw [hp0]; simp
        have hsum : (prev'.map PNP.AlgebraicProofCore.polySize).sum =
            (st.prevAlg.map PNP.AlgebraicProofCore.polySize).sum := by
          simp [prev', hps]
        rw [hsum]; exact st.len_le }
  else
    let rule : PNP.PolynomialCalculusPHP.PCRule R N :=
      match s with
      | .axiomStep j => if j < axiomsCore.length then .axiomStep j else .zeroStep
      | .boolStep i => .boolStep i
      | .lincomb a idx₁ b idx₂ => .linCombStep a b (idxLookup idx₁) (idxLookup idx₂)
      | .mulVar idx v => .mulVarStep v (idxLookup idx)
    let newLine : PNP.PolynomialCalculusPHP.PCLine R N :=
      { rule := rule, poly := PNP.PolynomialCalculusPHP.mvPolyToSparsePoly p }
    have hnewValid : newLine.Valid axiomsPhp (st.lines.map PNP.PolynomialCalculusPHP.PCLine.poly) := by
      cases s with
      | axiomStep j =>
          dsimp only [newLine, rule, p, PNP.AlgebraicProofCore.pcEvalStep]
          by_cases hj : j < axiomsCore.length
          · simp only [hj, ↓reduceIte]
            have hj2 : j < axiomsPhp.length := by omega
            refine ⟨hj2, ?_⟩
            rw [PNP.PolynomialCalculusPHP.sparsePolyToMvPoly_mvPolyToSparsePoly,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
              hax_eq j hj hj2]
          · simp only [hj, ↓reduceIte]
            dsimp only [PNP.PolynomialCalculusPHP.PCLine.Valid]
            rw [PNP.PolynomialCalculusPHP.sparsePolyToMvPoly_mvPolyToSparsePoly,
              List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj), Option.getD_none]
      | boolStep i =>
          dsimp only [newLine, rule, PNP.PolynomialCalculusPHP.PCLine.Valid, p,
            PNP.AlgebraicProofCore.pcEvalStep, AlgCircuit.toMvPoly]
          rw [PNP.PolynomialCalculusPHP.sparsePolyToMvPoly_mvPolyToSparsePoly,
            evalHom_boolAxiomCircuit]
      | lincomb a idx₁ b idx₂ =>
          dsimp only [newLine, rule, PNP.PolynomialCalculusPHP.PCLine.Valid]
          have hlt1 := hLookup_lt idx₁; have hlt2 := hLookup_lt idx₂
          refine ⟨by simpa using hlt1, by simpa using hlt2, ?_⟩
          rw [PNP.PolynomialCalculusPHP.sparsePolyToMvPoly_mvPolyToSparsePoly]
          simp only [List.getElem_map]
          rw [hLookup_eq idx₁, hLookup_eq idx₂]
          simp [p, PNP.AlgebraicProofCore.pcEvalStep, Algebra.smul_def]
      | mulVar idx v =>
          dsimp only [newLine, rule, PNP.PolynomialCalculusPHP.PCLine.Valid]
          have hlt1 := hLookup_lt idx
          refine ⟨by simpa using hlt1, ?_⟩
          rw [PNP.PolynomialCalculusPHP.sparsePolyToMvPoly_mvPolyToSparsePoly]
          simp only [List.getElem_map]
          rw [hLookup_eq idx]
          rfl
    have hps_pos : 1 ≤ PNP.AlgebraicProofCore.polySize p := by
      dsimp only [PNP.AlgebraicProofCore.polySize]
      exact Finset.card_pos.mpr (MvPolynomial.support_nonempty.mpr hp0)
    have hdeg_p : p.totalDegree ≤ D + (st.prevAlg.map PNP.AlgebraicProofCore.polySize).sum + 1 :=
      compactPC_emitLine_deg hD2 hD_ax st s
    have hsum_prev : (prev'.map PNP.AlgebraicProofCore.polySize).sum =
        (st.prevAlg.map PNP.AlgebraicProofCore.polySize).sum + PNP.AlgebraicProofCore.polySize p := by
      simp [prev']
    have hdeg_p' : p.totalDegree ≤ D + (prev'.map PNP.AlgebraicProofCore.polySize).sum := by
      omega
    { prevAlg := prev'
      lines := st.lines ++ [newLine]
      nonempty := by simp
      valid := PNP.PolynomialCalculusPHP.pcValid_append axiomsPhp [] st.lines [newLine]
        st.valid (by simpa using ⟨hnewValid, trivial⟩)
      line0_zero := by
        have h0 : 0 < st.lines.length := List.length_pos_of_ne_nil st.nonempty
        rw [List.getElem_append_left h0]
        exact st.line0_zero
      idxMap := fun k => if k < st.prevAlg.length then st.idxMap k else st.lines.length
      map_ok := fun k hk => by
        simp only [prev', List.length_append, List.length_singleton] at hk
        by_cases hlt : k < st.prevAlg.length
        · have hidx_lt := (st.map_ok k hlt).1
          simp only [hlt, ↓reduceIte, prev', List.length_append, List.length_singleton,
            List.getElem_append_left hidx_lt, List.getElem_append_left hlt]
          exact ⟨Nat.lt_succ_of_lt hidx_lt, (st.map_ok k hlt).2⟩
        · have hkeq : k = st.prevAlg.length := by omega
          subst hkeq
          simp only [lt_irrefl, ↓reduceIte, prev', List.length_append, List.length_singleton]
          refine ⟨Nat.lt_succ_self _, ?_⟩
          simp only [prev', newLine, List.getElem_append_right (Nat.le_refl _),
            Nat.sub_self, List.getElem_cons_zero,
            PNP.PolynomialCalculusPHP.sparsePolyToMvPoly_mvPolyToSparsePoly]
      deg_le := fun l hl => by
        rcases List.mem_append.mp hl with h1 | h2
        · exact le_trans (st.deg_le l h1) (by omega)
        · obtain rfl := List.mem_singleton.mp h2
          dsimp only [newLine]
          rw [PNP.PolynomialCalculusPHP.sparsePolyToMvPoly_mvPolyToSparsePoly]
          exact hdeg_p'
      sym_le := by
        rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
          List.length_append, List.length_singleton, hsum_prev]
        have hnew_sym : newLine.poly.symbolSize + 1 ≤
            PNP.AlgebraicProofCore.polySize p *
              (D + ((st.prevAlg.map PNP.AlgebraicProofCore.polySize).sum +
                PNP.AlgebraicProofCore.polySize p) + 1) + 1 := by
          have h1 := mvPolyToSparsePoly_symbolSize_le p
          have hmul : PNP.AlgebraicProofCore.polySize p * (p.totalDegree + 1) ≤
              PNP.AlgebraicProofCore.polySize p *
                (D + ((st.prevAlg.map PNP.AlgebraicProofCore.polySize).sum +
                  PNP.AlgebraicProofCore.polySize p) + 1) :=
            Nat.mul_le_mul_left _ (by omega)
          exact Nat.add_le_add_right (le_trans h1 hmul) 1
        have hold : (st.lines.map fun l => l.poly.symbolSize + 1).sum ≤
            st.lines.length + (st.prevAlg.map PNP.AlgebraicProofCore.polySize).sum *
              (D + ((st.prevAlg.map PNP.AlgebraicProofCore.polySize).sum +
                PNP.AlgebraicProofCore.polySize p) + 1) := by
          refine le_trans st.sym_le (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)
        have hdist : (st.prevAlg.map PNP.AlgebraicProofCore.polySize).sum *
              (D + ((st.prevAlg.map PNP.AlgebraicProofCore.polySize).sum +
                PNP.AlgebraicProofCore.polySize p) + 1) +
            PNP.AlgebraicProofCore.polySize p *
              (D + ((st.prevAlg.map PNP.AlgebraicProofCore.polySize).sum +
                PNP.AlgebraicProofCore.polySize p) + 1) =
            ((st.prevAlg.map PNP.AlgebraicProofCore.polySize).sum +
                PNP.AlgebraicProofCore.polySize p) *
              (D + ((st.prevAlg.map PNP.AlgebraicProofCore.polySize).sum +
                PNP.AlgebraicProofCore.polySize p) + 1) := by ring
        omega
      len_le := by
        rw [List.length_append, List.length_singleton, hsum_prev]
        have := st.len_le; omega }

private theorem compactAlgPC_step_prevAlg {R : Type} [CommRing R] {N : Nat}
    {axiomsCore : List (MvPolynomial (Fin N) R)} {axiomsPhp : List (AlgCircuit R N)} {D : Nat}
    (hax_len : axiomsCore.length = axiomsPhp.length)
    (hax_eq : ∀ j (h1 : j < axiomsCore.length) (h2 : j < axiomsPhp.length),
      axiomsCore[j]'h1 = (axiomsPhp[j]'h2).toMvPoly)
    (hD2 : 2 ≤ D) (hD_ax : ∀ j (hj : j < axiomsCore.length), (axiomsCore[j]'hj).totalDegree ≤ D)
    (st : CompactPCState R axiomsCore axiomsPhp D) (s : PNP.AlgebraicProofCore.PCStep R N) :
    (compactAlgPC_step hax_len hax_eq hD2 hD_ax st s).prevAlg =
      st.prevAlg ++ [PNP.AlgebraicProofCore.pcEvalStep axiomsCore st.prevAlg s] := by
  dsimp only [compactAlgPC_step]
  split_ifs <;> rfl

private noncomputable def compactAlgPC_loop {R : Type} [CommRing R] {N : Nat}
    {axiomsCore : List (MvPolynomial (Fin N) R)} {axiomsPhp : List (AlgCircuit R N)} {D : Nat}
    (hax_len : axiomsCore.length = axiomsPhp.length)
    (hax_eq : ∀ j (h1 : j < axiomsCore.length) (h2 : j < axiomsPhp.length),
      axiomsCore[j]'h1 = (axiomsPhp[j]'h2).toMvPoly)
    (hD2 : 2 ≤ D) (hD_ax : ∀ j (hj : j < axiomsCore.length), (axiomsCore[j]'hj).totalDegree ≤ D) :
    (steps : List (PNP.AlgebraicProofCore.PCStep R N)) →
    (st : CompactPCState R axiomsCore axiomsPhp D) →
    { st' : CompactPCState R axiomsCore axiomsPhp D //
      st'.prevAlg = PNP.AlgebraicProofCore.pcLinesAux axiomsCore st.prevAlg steps }
  | [], st => ⟨st, rfl⟩
  | s :: ss, st =>
      let st1 := compactAlgPC_step hax_len hax_eq hD2 hD_ax st s
      let ih := compactAlgPC_loop hax_len hax_eq hD2 hD_ax ss st1
      ⟨ih.1, by
        rw [ih.2, compactAlgPC_step_prevAlg]
        rfl⟩

/-- Zero-compacting compiler from `AlgebraicProofCore.PCProof` to `PolynomialCalculusPHP.PCProof`
over any aligned axiom list `axiomsPhp` with maximum axiom degree `D ≥ 2`. -/
noncomputable def compactAlgPC {R : Type} [CommRing R] {N : Nat}
    (axiomsCore : List (MvPolynomial (Fin N) R))
    (axiomsPhp : List (AlgCircuit R N))
    (hax_len : axiomsCore.length = axiomsPhp.length)
    (hax_eq : ∀ j (h1 : j < axiomsCore.length) (h2 : j < axiomsPhp.length),
      axiomsCore[j]'h1 = (axiomsPhp[j]'h2).toMvPoly)
    (D : Nat) (hD2 : 2 ≤ D)
    (hD_ax : ∀ j (hj : j < axiomsCore.length), (axiomsCore[j]'hj).totalDegree ≤ D)
    (π : PNP.AlgebraicProofCore.PCProof R axiomsCore) :
    { π' : PNP.PolynomialCalculusPHP.PCProof R axiomsPhp //
      π'.size ≤ π.size * (D + π.size + 2) + 4 } :=
  let zeroLine : PNP.PolynomialCalculusPHP.PCLine R N := { rule := .zeroStep, poly := [] }
  have hz0 : PNP.PolynomialCalculusPHP.sparsePolyToMvPoly zeroLine.poly = 0 := by
    simp [zeroLine, PNP.PolynomialCalculusPHP.sparsePolyToMvPoly, SparsePoly.evalHom]
  let st0 : CompactPCState R axiomsCore axiomsPhp D :=
    { prevAlg := []
      lines := [zeroLine]
      nonempty := by simp
      valid := ⟨hz0, trivial⟩
      line0_zero := hz0
      idxMap := fun _ => 0
      map_ok := fun _ hk => absurd hk (Nat.not_lt_zero _)
      deg_le := fun l hl => by
        obtain rfl := List.mem_singleton.mp hl
        rw [hz0]; simp
      sym_le := by simp [zeroLine, SparsePoly.symbolSize]
      len_le := by simp }
  let res := compactAlgPC_loop hax_len hax_eq hD2 hD_ax π.steps st0
  let stF := res.1
  have hprev : stF.prevAlg = PNP.AlgebraicProofCore.pcLines axiomsCore π.steps := res.2
  have hne_prev : stF.prevAlg ≠ [] := by
    intro hnil
    have hlast := π.last_one
    rw [← hprev, hnil] at hlast
    simp at hlast
  have hlen_pos : 0 < stF.prevAlg.length := List.length_pos_of_ne_nil hne_prev
  have hlast_one : stF.prevAlg[stF.prevAlg.length - 1]'(by omega) = 1 := by
    have hlast := π.last_one
    rw [← hprev, List.getLast?_eq_getLast_of_ne_nil hne_prev] at hlast
    have heq := Option.some.inj hlast
    rwa [List.getLast_eq_getElem] at heq
  let lastIdx := stF.idxMap (stF.prevAlg.length - 1)
  have hlast_map := stF.map_ok (stF.prevAlg.length - 1) (by omega)
  let finLine : PNP.PolynomialCalculusPHP.PCLine R N :=
    { rule := .linCombStep 1 0 lastIdx 0, poly := [(1, [])] }
  have hfin1 : PNP.PolynomialCalculusPHP.sparsePolyToMvPoly finLine.poly = 1 := by
    simp [finLine, PNP.PolynomialCalculusPHP.sparsePolyToMvPoly, SparsePoly.evalHom]
  have hfinValid : finLine.Valid axiomsPhp ([] ++ stF.lines.map PNP.PolynomialCalculusPHP.PCLine.poly) := by
    refine ⟨by simpa using hlast_map.1, by simp [List.length_pos_of_ne_nil stF.nonempty], ?_⟩
    rw [hfin1]
    simp only [List.nil_append, List.getElem_map]
    rw [hlast_map.2, hlast_one, map_one, map_zero, one_mul, zero_mul, add_zero]
  let allLines := stF.lines ++ [finLine]
  have hallValid : PNP.PolynomialCalculusPHP.PCValid axiomsPhp [] allLines :=
    PNP.PolynomialCalculusPHP.pcValid_append axiomsPhp [] stF.lines [finLine]
      stF.valid ⟨hfinValid, trivial⟩
  have hone : PNP.PolynomialCalculusPHP.sparsePolyToMvPoly (allLines.getLast (by simp [allLines])).poly = 1 := by
    simp only [allLines, List.getLast_append_singleton]
    exact hfin1
  let π' : PNP.PolynomialCalculusPHP.PCProof R axiomsPhp :=
    { lines := allLines, valid := hallValid, nonempty := by simp [allLines], derives_one := hone }
  ⟨π', by
    dsimp only [π', PNP.PolynomialCalculusPHP.PCProof.size, allLines]
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hfin_sym : finLine.poly.symbolSize + 1 = 2 := by
      simp [finLine, SparsePoly.symbolSize]
    set S := (stF.prevAlg.map PNP.AlgebraicProofCore.polySize).sum
    have hS_eq : S + 1 = π.size := by
      dsimp only [S, PNP.AlgebraicProofCore.PCProof.size]
      rw [hprev]
    have hsym := stF.sym_le
    have hlen := stF.len_le
    have hm : S * (D + S + 1) + π.size ≤ π.size * (D + π.size + 2) := by
      rw [← hS_eq]; nlinarith
    have hpi1 : 1 ≤ π.size := by omega
    rw [hfin_sym]
    change (stF.lines.map fun l => l.poly.symbolSize + 1).sum + 2 + 1 ≤ π.size * (D + π.size + 2) + 4
    have h1 : (stF.lines.map fun l => l.poly.symbolSize + 1).sum + 2 + 1 ≤
        stF.lines.length + S * (D + S + 1) + 2 + 1 :=
      Nat.add_le_add_right (Nat.add_le_add_right hsym 2) 1
    have h2 : stF.lines.length + S * (D + S + 1) + 2 + 1 ≤
        (1 + S) + S * (D + S + 1) + 2 + 1 :=
      Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hlen _) 2) 1
    omega⟩

private theorem clausePoly_eq_clauseToCircuit_toMvPoly {R : Type} [CommRing R] {n : Nat}
    (c : Clause n) :
    PNP.AlgebraicProofCore.clausePoly R c = (clauseToCircuit R c).toMvPoly := by
  dsimp only [PNP.AlgebraicProofCore.clausePoly, AlgCircuit.toMvPoly]
  rw [evalHom_clauseToCircuit]
  congr 1

private theorem clause_length_le_cnfSize {n : Nat} :
    ∀ {cnf : CNF n} {c : Clause n}, c ∈ cnf → c.length ≤ cnfSize cnf
  | [], _, h => nomatch h
  | d :: ds, c, h => by
      dsimp only [cnfSize]
      rcases List.mem_cons.mp h with rfl | hr
      · omega
      · have ih := clause_length_le_cnfSize hr; omega

private theorem clausePoly_totalDegree_le {R : Type} [CommRing R] {n : Nat} (c : Clause n) :
    (PNP.AlgebraicProofCore.clausePoly R c).totalDegree ≤ c.length := by
  dsimp only [PNP.AlgebraicProofCore.clausePoly]
  induction c with
  | nil => simp
  | cons l ls ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      have hl : (PNP.AlgebraicProofCore.litPoly R l).totalDegree ≤ 1 := by
        dsimp only [PNP.AlgebraicProofCore.litPoly]
        split_ifs
        · rw [sub_eq_add_neg]
          refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp) ?_)
          rw [PNP.PolynomialCalculusPHP.totalDegree_neg_eq]
          exact PNP.PolynomialCalculusPHP.totalDegree_X_le_one _
        · exact PNP.PolynomialCalculusPHP.totalDegree_X_le_one _
      exact le_trans (MvPolynomial.totalDegree_mul _ _)
        (by rw [Nat.add_comm ls.length 1]; exact Nat.add_le_add hl ih)

/-- **Zero-compacting polynomial equivalence `AlgebraicProofCore.PC_R ≡_p PolynomialCalculusPHP.PC_R`.** -/
theorem algCorePC_p_equiv_phpPC (R : Type) [CommRing R] [Nontrivial R] :
    PSimulates (PNP.PolynomialCalculusPHP.pcCNFSystem R) (PNP.AlgebraicProofCore.pcCNFSystem R) ∧
    PSimulates (PNP.AlgebraicProofCore.pcCNFSystem R) (PNP.PolynomialCalculusPHP.pcCNFSystem R) := by
  refine ⟨⟨4, 2, fun {n cnf} π => ?_⟩, ⟨2, 1, fun {n cnf} π => ?_⟩⟩
  · let D := cnfSize cnf + 2
    let coreAxs := cnf.map (PNP.AlgebraicProofCore.clausePoly R)
    have hD_ax : ∀ j (hj : j < coreAxs.length), (coreAxs[j]'hj).totalDegree ≤ D := fun j hj => by
      have hjc : j < cnf.length := by simpa [coreAxs] using hj
      simp only [coreAxs, List.getElem_map]
      exact le_trans (clausePoly_totalDegree_le cnf[j])
        (le_trans (clause_length_le_cnfSize (List.getElem_mem hjc)) (by omega))
    obtain ⟨π', hπ'⟩ := compactAlgPC coreAxs (cnfToPolySystem R cnf)
      (by simp [coreAxs, cnfToPolySystem])
      (fun j h1 _ => by
        have hj : j < cnf.length := by simpa [coreAxs] using h1
        simp only [coreAxs, cnfToPolySystem, List.getElem_map]
        exact clausePoly_eq_clauseToCircuit_toMvPoly cnf[j])
      D (by omega) hD_ax π
    refine ⟨π', ?_⟩
    have hpos : 1 ≤ π.size := by
      dsimp only [PNP.AlgebraicProofCore.PCProof.size]; omega
    have hz : π.size + D + 2 ≤ 2 * (π.size + cnfSize cnf + n + 2) := by
      dsimp only [D]; omega
    calc π'.size ≤ π.size * (D + π.size + 2) + 4 := hπ'
      _ ≤ 4 * (π.size + cnfSize cnf + n + 2) ^ 2 := by
          dsimp only [D]; nlinarith
  · let stepOfLine : PNP.PolynomialCalculusPHP.PCLine R n → PNP.AlgebraicProofCore.PCStep R n := fun l =>
      match l.rule with
      | .zeroStep => .lincomb 0 0 0 0
      | .axiomStep idx => if idx < cnf.length then .axiomStep idx else .lincomb 0 0 0 0
      | .boolStep v => .boolStep v
      | .linCombStep a b i j => .lincomb a i b j
      | .mulVarStep v i => .mulVar i v
    have hsim : ∀ (prevAlg : List (MvPolynomial (Fin n) R))
        (prevPhp : List (SparsePoly R n)) (lines : List (PNP.PolynomialCalculusPHP.PCLine R n)),
        prevAlg = prevPhp.map PNP.PolynomialCalculusPHP.sparsePolyToMvPoly →
        PNP.PolynomialCalculusPHP.PCValid (cnfToPolySystem R cnf) prevPhp lines →
        PNP.AlgebraicProofCore.pcLinesAux (cnf.map (PNP.AlgebraicProofCore.clausePoly R)) prevAlg
          (lines.map stepOfLine) =
          (prevPhp ++ lines.map PNP.PolynomialCalculusPHP.PCLine.poly).map
            PNP.PolynomialCalculusPHP.sparsePolyToMvPoly := by
      intro prevAlg prevPhp lines hprev hval
      induction lines generalizing prevAlg prevPhp with
      | nil => simp [PNP.AlgebraicProofCore.pcLinesAux, hprev]
      | cons l ls ih =>
          rw [List.map_cons, PNP.AlgebraicProofCore.pcLinesAux]
          have hstep : PNP.AlgebraicProofCore.pcEvalStep (cnf.map (PNP.AlgebraicProofCore.clausePoly R))
              prevAlg (stepOfLine l) = PNP.PolynomialCalculusPHP.sparsePolyToMvPoly l.poly := by
            cases hr : l.rule with
            | zeroStep =>
                have hl0 := hval.1
                dsimp only [PNP.PolynomialCalculusPHP.PCLine.Valid] at hl0
                rw [hr] at hl0
                simp only [stepOfLine, hr, PNP.AlgebraicProofCore.pcEvalStep, zero_smul, add_zero]
                exact hl0.symm
            | axiomStep idx =>
                have hl := hval.1
                dsimp only [PNP.PolynomialCalculusPHP.PCLine.Valid] at hl
                rw [hr] at hl
                obtain ⟨hidx, heq⟩ := hl
                have hc : idx < cnf.length := by simpa [cnfToPolySystem] using hidx
                simp only [stepOfLine, hr, hc, ↓reduceIte, PNP.AlgebraicProofCore.pcEvalStep,
                  List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hc,
                  Option.map_some, Option.getD_some]
                rw [heq, clausePoly_eq_clauseToCircuit_toMvPoly]
                simp [cnfToPolySystem]
            | boolStep v =>
                have hl := hval.1
                dsimp only [PNP.PolynomialCalculusPHP.PCLine.Valid] at hl
                rw [hr] at hl
                simp only [stepOfLine, hr, PNP.AlgebraicProofCore.pcEvalStep]
                rw [hl]
                dsimp only [AlgCircuit.toMvPoly]
                rw [evalHom_boolAxiomCircuit]
            | linCombStep a b i j =>
                have hl := hval.1
                dsimp only [PNP.PolynomialCalculusPHP.PCLine.Valid] at hl
                rw [hr] at hl
                obtain ⟨hi, hj, heq⟩ := hl
                simp only [stepOfLine, hr, PNP.AlgebraicProofCore.pcEvalStep, hprev,
                  List.getD_eq_getElem?_getD, List.getElem?_map,
                  List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
                  Option.map_some, Option.getD_some]
                rw [heq]; simp [MvPolynomial.smul_eq_C_mul]
            | mulVarStep v i =>
                have hl := hval.1
                dsimp only [PNP.PolynomialCalculusPHP.PCLine.Valid] at hl
                rw [hr] at hl
                obtain ⟨hi, heq⟩ := hl
                simp only [stepOfLine, hr, PNP.AlgebraicProofCore.pcEvalStep, hprev,
                  List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
                  Option.map_some, Option.getD_some]
                exact heq.symm
          rw [hstep]
          have hnext := ih (prevAlg ++ [PNP.PolynomialCalculusPHP.sparsePolyToMvPoly l.poly])
            (prevPhp ++ [l.poly]) (by simp [hprev]) hval.2
          simpa [List.append_assoc] using hnext
    have hlines := hsim [] [] π.lines rfl π.valid
    have hlast_one : (PNP.AlgebraicProofCore.pcLines (cnf.map (PNP.AlgebraicProofCore.clausePoly R))
        (π.lines.map stepOfLine)).getLast? = some 1 := by
      dsimp only [PNP.AlgebraicProofCore.pcLines]
      rw [hlines, List.nil_append, List.getLast?_map, List.getLast?_map,
        List.getLast?_eq_getLast_of_ne_nil π.nonempty, Option.map_some, Option.map_some]
      exact congrArg some π.derives_one
    let π' : PNP.AlgebraicProofCore.PCProof R (cnf.map (PNP.AlgebraicProofCore.clausePoly R)) :=
      { steps := π.lines.map stepOfLine, last_one := hlast_one }
    refine ⟨π', ?_⟩
    dsimp only [PNP.AlgebraicProofCore.pcCNFSystem, PNP.AlgebraicProofCore.PCProof.size,
      PNP.PolynomialCalculusPHP.pcCNFSystem, PNP.PolynomialCalculusPHP.PCProof.size]
    dsimp only [PNP.AlgebraicProofCore.pcLines] at hlines ⊢
    rw [hlines, List.nil_append, List.map_map, List.map_map]
    have hsum_le : (π.lines.map fun l =>
        PNP.AlgebraicProofCore.polySize (PNP.PolynomialCalculusPHP.sparsePolyToMvPoly l.poly)).sum ≤
        (π.lines.map fun l => l.poly.symbolSize + 1).sum := by
      clear * -
      induction π.lines with
      | nil => simp
      | cons l ls ih =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
          have h1 : PNP.AlgebraicProofCore.polySize (PNP.PolynomialCalculusPHP.sparsePolyToMvPoly l.poly) ≤
              l.poly.symbolSize + 1 := by
            dsimp only [PNP.AlgebraicProofCore.polySize]
            exact le_trans (PNP.PolynomialCalculusPHP.sparsePoly_support_card_le_length l.poly)
              (le_trans (PNP.PolynomialCalculusPHP.sparsePoly_length_le_symbolSize l.poly) (Nat.le_add_right _ 1))
          exact Nat.add_le_add h1 ih
    have hone : (π.lines.map fun l => l.poly.symbolSize + 1).sum + 1 ≤
        2 * (((π.lines.map fun l => l.poly.symbolSize + 1).sum + 1) + cnfSize cnf + n + 2) ^ 1 := by
      rw [Nat.pow_one]; omega
    exact le_trans (Nat.add_le_add_right hsum_le 1) hone

/-- **`PCR_R ≤_p ExtPC_R`:** `ExtPC_R` polynomially simulates `PCR_R` over every nontrivial
commutative ring `R` without introducing extension variables (`extCount = 0`). -/
theorem pcr_p_simulates_in_extPC (R : Type) [CommRing R] [Nontrivial R] :
    PSimulates (extPCCNFSystem R) (PNP.AlgebraicProofCore.pcrCNFSystem R) := by
  refine ⟨4, 2, fun {n cnf} π => ?_⟩
  change PNP.AlgebraicProofCore.PCRProof R cnf at π
  have hcast : ∀ c : Clause n, PNP.ExtendedResAndPR.liftClause 0 c = c := fun c => by
    induction c with
    | nil => rfl
    | cons l ls ih =>
        rcases l with ⟨v, s⟩
        have hv : (Fin.castAdd 0 v : Fin (n + 0)) = v := Fin.ext rfl
        have hl : PNP.ExtendedResAndPR.liftLit 0 ⟨v, s⟩ = ⟨v, s⟩ := by
          dsimp only [PNP.ExtendedResAndPR.liftLit]
          rw [hv]
        change PNP.ExtendedResAndPR.liftLit 0 ⟨v, s⟩ :: PNP.ExtendedResAndPR.liftClause 0 ls = ⟨v, s⟩ :: ls
        rw [hl, ih]
  have hax_len : (PNP.AlgebraicProofCore.pcrAxioms R cnf).length =
      (extPCAxioms R cnf ([] : List (ERExtDef (n + 0)))).length := by
    simp [PNP.AlgebraicProofCore.pcrAxioms, extPCAxioms, extGateAxioms, liftCNF]
  have hax_eq : ∀ j (h1 : j < (PNP.AlgebraicProofCore.pcrAxioms R cnf).length)
      (h2 : j < (extPCAxioms R cnf ([] : List (ERExtDef (n + 0)))).length),
      let pAxs := PNP.AlgebraicProofCore.pcrAxioms R cnf
      let eAxs := extPCAxioms R cnf ([] : List (ERExtDef (n + 0)))
      pAxs[j]'h1 = (eAxs[j]'h2).toMvPoly := by
    intro j h1 h2
    simp only [PNP.AlgebraicProofCore.pcrAxioms, extPCAxioms, extGateAxioms, List.append_nil, liftCNF,
      List.map_map] at h1 h2 ⊢
    by_cases hj : j < cnf.length
    · rw [List.getElem_append_left (by simpa using hj), List.getElem_append_left (by simpa using hj)]
      simp only [List.getElem_map, Function.comp]
      rw [hcast cnf[j], pcrClauseCircuit_toMvPoly]
    · have hj2 : j - cnf.length < n := by simp at h1; omega
      rw [List.getElem_append_right (by simpa using hj), List.getElem_append_right (by simpa using hj)]
      simp only [List.length_map, List.getElem_map, List.getElem_finRange]
      exact (pcrTwinCircuit_toMvPoly _).symm
  let D := cnfSize cnf + 2
  let pAxs := PNP.AlgebraicProofCore.pcrAxioms R cnf
  have hD_ax : ∀ j (hj : j < pAxs.length), (pAxs[j]'hj).totalDegree ≤ D := fun j hj => by
    dsimp only [pAxs, PNP.AlgebraicProofCore.pcrAxioms] at hj ⊢
    by_cases hjc : j < cnf.length
    · rw [List.getElem_append_left (by simpa using hjc)]
      simp only [List.getElem_map]
      have hdeg_p : (PNP.AlgebraicProofCore.pcrClausePoly R cnf[j]).totalDegree ≤ cnf[j].length := by
        dsimp only [PNP.AlgebraicProofCore.pcrClausePoly]
        clear * -
        induction cnf[j] with
        | nil => simp
        | cons l ls ih =>
            simp only [List.map_cons, List.prod_cons, List.length_cons]
            exact le_trans (MvPolynomial.totalDegree_mul _ _)
              (by
                rw [Nat.add_comm ls.length 1]
                exact Nat.add_le_add (PNP.PolynomialCalculusPHP.totalDegree_X_le_one _) ih)
      exact le_trans hdeg_p (le_trans (clause_length_le_cnfSize (List.getElem_mem hjc)) (by omega))
    · rw [List.getElem_append_right (by simpa using hjc)]
      simp only [List.length_map, List.getElem_map]
      rw [← pcrTwinCircuit_toMvPoly]
      exact le_trans (pcrTwinCircuit_totalDegree_le _) (by omega)
  obtain ⟨π', hπ'⟩ := compactAlgPC pAxs
    (extPCAxioms R cnf ([] : List (ERExtDef (n + 0)))) hax_len hax_eq D (by omega) hD_ax π
  refine ⟨⟨0, [], rfl, rfl, π'⟩, ?_⟩
  change 0 + π'.size ≤ 4 * (π.size + cnfSize cnf + n + 2) ^ 2
  have hpos : 1 ≤ π.size := by dsimp only [PNP.AlgebraicProofCore.PCProof.size]; omega
  set Z := π.size + cnfSize cnf + n + 2
  have hD : D + π.size + 2 ≤ 2 * Z := by dsimp only [D, Z]; omega
  have h4 : 4 ≤ 2 * Z ^ 2 := by
    have hZ2 : 2 ≤ Z := by dsimp only [Z]; omega
    nlinarith
  have hpiZ : π.size ≤ Z := by dsimp only [Z]; omega
  calc 0 + π'.size ≤ π.size * (D + π.size + 2) + 4 := by omega
    _ ≤ Z * (2 * Z) + 2 * Z ^ 2 := Nat.add_le_add (Nat.mul_le_mul hpiZ hD) h4
    _ = 4 * Z ^ 2 := by ring

/-- **`PC_R ≤_p ExtPC_R` (both `AlgebraicProofCore` and `PolynomialCalculusPHP`):**
over every `[CommRing R] [Nontrivial R]`, `ExtPC_R` polynomially simulates `PC_R`. -/
theorem pc_p_simulates_in_extPC (R : Type) [CommRing R] [Nontrivial R] :
    PSimulates (extPCCNFSystem R) (PNP.AlgebraicProofCore.pcCNFSystem R) ∧
    PSimulates (extPCCNFSystem R) (PNP.PolynomialCalculusPHP.pcCNFSystem R) := by
  have h1 : PSimulates (extPCCNFSystem R) (PNP.AlgebraicProofCore.pcCNFSystem R) :=
    pSimulates_trans (pcr_p_simulates_in_extPC R) (PNP.AlgebraicProofSimulations.pcr_p_simulates_pc R)
  have h2 : PSimulates (extPCCNFSystem R) (PNP.PolynomialCalculusPHP.pcCNFSystem R) :=
    pSimulates_trans h1 (algCorePC_p_equiv_phpPC R).2
  exact ⟨h1, h2⟩

/-! ## Section 3: Polynomial Simulation of `ER` and `EF` in `ExtPC_R` -/

private structure PCBuilder (R : Type) [CommRing R] {N : Nat}
    (axioms : List (AlgCircuit R N)) where
  lines : List (PNP.PolynomialCalculusPHP.PCLine R N)
  valid : PNP.PolynomialCalculusPHP.PCValid axioms [] lines

private def PCBuilder.HasLine {R : Type} [CommRing R] {N : Nat}
    {axioms : List (AlgCircuit R N)} (b : PCBuilder R axioms) (i : Nat)
    (sp : SparsePoly R N) : Prop :=
  ∃ hi : i < b.lines.length, (b.lines[i]'hi).poly = sp

private theorem PCBuilder.HasLine.mono {R : Type} [CommRing R] {N : Nat}
    {axioms : List (AlgCircuit R N)} {b₁ b₂ : PCBuilder R axioms}
    (hp : ∃ s, b₂.lines = b₁.lines ++ s) {i : Nat} {sp : SparsePoly R N}
    (h : b₁.HasLine i sp) : b₂.HasLine i sp := by
  obtain ⟨s, hs⟩ := hp
  obtain ⟨hi, heq⟩ := h
  refine ⟨by rw [hs, List.length_append]; omega, ?_⟩
  simp only [hs, List.getElem_append_left hi]
  exact heq

private def PCBuilder.push {R : Type} [CommRing R] {N : Nat}
    {axioms : List (AlgCircuit R N)} (b : PCBuilder R axioms)
    (l : PNP.PolynomialCalculusPHP.PCLine R N)
    (hl : l.Valid axioms ([] ++ b.lines.map PNP.PolynomialCalculusPHP.PCLine.poly)) :
    { p : PCBuilder R axioms × Nat //
      p.2 = b.lines.length ∧
      p.1.lines = b.lines ++ [l] ∧
      p.1.HasLine p.2 l.poly } :=
  let b' : PCBuilder R axioms :=
    { lines := b.lines ++ [l]
      valid := PNP.PolynomialCalculusPHP.pcValid_append axioms [] b.lines [l]
        b.valid ⟨hl, trivial⟩ }
  ⟨(b', b.lines.length), rfl, rfl,
    ⟨by simp [b'], by simp [b', List.getElem_append_right]⟩⟩

private structure PCStepOut {R : Type} [CommRing R] {N : Nat}
    {axioms : List (AlgCircuit R N)} (b : PCBuilder R axioms)
    (stepBd symBd : Nat) (sp : SparsePoly R N) where
  out : PCBuilder R axioms
  sfx : List (PNP.PolynomialCalculusPHP.PCLine R N)
  eq_app : out.lines = b.lines ++ sfx
  len_le : sfx.length ≤ stepBd
  sym_le : ∀ l ∈ sfx, l.poly.symbolSize + 1 ≤ symBd
  idx : Nat
  has : out.HasLine idx sp

private def pcOutSeq {R : Type} [CommRing R] {N : Nat}
    {axioms : List (AlgCircuit R N)} {b : PCBuilder R axioms}
    {s1 s2 B : Nat} {sp1 sp2 : SparsePoly R N}
    (r1 : PCStepOut b s1 B sp1)
    (r2 : (b1 : PCBuilder R axioms) → (∀ i sp, b.HasLine i sp → b1.HasLine i sp) →
      (i1 : Nat) → b1.HasLine i1 sp1 → PCStepOut b1 s2 B sp2) :
    PCStepOut b (s1 + s2) B sp2 :=
  let k := r2 r1.out (fun _ _ h => h.mono ⟨r1.sfx, r1.eq_app⟩) r1.idx r1.has
  { out := k.out
    sfx := r1.sfx ++ k.sfx
    eq_app := by rw [k.eq_app, r1.eq_app, List.append_assoc]
    len_le := by rw [List.length_append]; exact Nat.add_le_add r1.len_le k.len_le
    sym_le := fun l hl => by
      rcases List.mem_append.mp hl with h1 | h2
      · exact r1.sym_le l h1
      · exact k.sym_le l h2
    idx := k.idx
    has := k.has }

private def pcOutWeaken {R : Type} [CommRing R] {N : Nat}
    {axioms : List (AlgCircuit R N)} {b : PCBuilder R axioms}
    {s1 s2 B1 B2 : Nat} {sp : SparsePoly R N}
    (r : PCStepOut b s1 B1 sp) (hs : s1 ≤ s2) (hB : B1 ≤ B2) :
    PCStepOut b s2 B2 sp where
  out := r.out
  sfx := r.sfx
  eq_app := r.eq_app
  len_le := le_trans r.len_le hs
  sym_le := fun l hl => le_trans (r.sym_le l hl) hB
  idx := r.idx
  has := r.has

private def pcUseLine {R : Type} [CommRing R] {N : Nat}
    {axioms : List (AlgCircuit R N)} (b : PCBuilder R axioms)
    {i : Nat} {sp : SparsePoly R N} (hi : b.HasLine i sp) (B : Nat) :
    PCStepOut b 0 B sp where
  out := b
  sfx := []
  eq_app := (List.append_nil _).symm
  len_le := by simp
  sym_le := fun _ h => nomatch h
  idx := i
  has := hi

private def pcPushStep {R : Type} [CommRing R] {N : Nat}
    {axioms : List (AlgCircuit R N)} (b : PCBuilder R axioms)
    (l : PNP.PolynomialCalculusPHP.PCLine R N)
    (hl : l.Valid axioms ([] ++ b.lines.map PNP.PolynomialCalculusPHP.PCLine.poly))
    {B : Nat} (hB : l.poly.symbolSize + 1 ≤ B) :
    PCStepOut b 1 B l.poly :=
  let p := b.push l hl
  { out := p.1.1
    sfx := [l]
    eq_app := p.2.2.1
    len_le := by simp
    sym_le := fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact hB
    idx := p.1.2
    has := p.2.2.2 }

private noncomputable def pcPushAx {R : Type} [CommRing R] {N : Nat}
    {axioms : List (AlgCircuit R N)} (b : PCBuilder R axioms)
    (j : Nat) (hj : j < axioms.length) (poly : SparsePoly R N)
    (hpoly : PNP.PolynomialCalculusPHP.sparsePolyToMvPoly poly = (axioms[j]'hj).toMvPoly)
    {B : Nat} (hB : poly.symbolSize + 1 ≤ B) :
    PCStepOut b 1 B poly :=
  let l : PNP.PolynomialCalculusPHP.PCLine R N := { rule := .axiomStep j, poly := poly }
  pcPushStep b l ⟨hj, hpoly⟩ hB

private def pcPushBool {R : Type} [CommRing R] {N : Nat}
    {axioms : List (AlgCircuit R N)} (b : PCBuilder R axioms) (w : Fin N)
    {B : Nat} (hB : 6 ≤ B) :
    PCStepOut b 1 B ([(1, [w, w]), (-1, [w])] : SparsePoly R N) :=
  let poly : SparsePoly R N := [(1, [w, w]), (-1, [w])]
  let l : PNP.PolynomialCalculusPHP.PCLine R N := { rule := .boolStep w, poly := poly }
  have hval : PNP.PolynomialCalculusPHP.sparsePolyToMvPoly poly = (boolAxiomCircuit R w).toMvPoly := by
    dsimp only [AlgCircuit.toMvPoly]
    rw [evalHom_boolAxiomCircuit]
    simp only [poly, PNP.PolynomialCalculusPHP.sparsePolyToMvPoly, SparsePoly.evalHom,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil,
      map_one, map_neg]
    ring
  have hsym : poly.symbolSize + 1 ≤ B := by
    have : poly.symbolSize + 1 = 6 := by simp [poly, SparsePoly.symbolSize]
    omega
  pcPushStep b l hval hsym

private def pcPushLinComb {R : Type} [CommRing R] {N : Nat}
    {axioms : List (AlgCircuit R N)} (b : PCBuilder R axioms)
    (a c : R) {i j : Nat} {sp1 sp2 : SparsePoly R N}
    (hi : b.HasLine i sp1) (hj : b.HasLine j sp2) (outPoly : SparsePoly R N)
    (hout : PNP.PolynomialCalculusPHP.sparsePolyToMvPoly outPoly =
      a • PNP.PolynomialCalculusPHP.sparsePolyToMvPoly sp1 +
        c • PNP.PolynomialCalculusPHP.sparsePolyToMvPoly sp2)
    {B : Nat} (hB : outPoly.symbolSize + 1 ≤ B) :
    PCStepOut b 1 B outPoly :=
  let l : PNP.PolynomialCalculusPHP.PCLine R N := { rule := .linCombStep a c i j, poly := outPoly }
  have hval : l.Valid axioms ([] ++ b.lines.map PNP.PolynomialCalculusPHP.PCLine.poly) := by
    refine ⟨by simpa using hi.1, by simpa using hj.1, ?_⟩
    simp only [List.nil_append, List.getElem_map]
    rw [hi.2, hj.2, hout]
    simp [Algebra.smul_def]
  pcPushStep b l hval hB

private def pcPushMulVar {R : Type} [CommRing R] {N : Nat}
    {axioms : List (AlgCircuit R N)} (b : PCBuilder R axioms)
    (w : Fin N) {i : Nat} {sp : SparsePoly R N} (hi : b.HasLine i sp)
    {B : Nat} (hB : (PNP.PolynomialCalculusPHP.sparsePolyMulVar w sp).symbolSize + 1 ≤ B) :
    PCStepOut b 1 B (PNP.PolynomialCalculusPHP.sparsePolyMulVar w sp) :=
  let l : PNP.PolynomialCalculusPHP.PCLine R N :=
    { rule := .mulVarStep w i, poly := PNP.PolynomialCalculusPHP.sparsePolyMulVar w sp }
  have hval : l.Valid axioms ([] ++ b.lines.map PNP.PolynomialCalculusPHP.PCLine.poly) := by
    refine ⟨by simpa using hi.1, ?_⟩
    simp only [List.nil_append, List.getElem_map]
    rw [hi.2, PNP.PolynomialCalculusPHP.sparsePolyToMvPoly_mulVar]
  pcPushStep b l hval hB

private theorem symbolSize_mulVar_le {R : Type} {N : Nat} (w : Fin N) (p : SparsePoly R N) :
    (PNP.PolynomialCalculusPHP.sparsePolyMulVar w p).symbolSize ≤ p.symbolSize + p.length := by
  induction p with
  | nil => simp [PNP.PolynomialCalculusPHP.sparsePolyMulVar, SparsePoly.symbolSize]
  | cons t ts ih =>
      simp only [PNP.PolynomialCalculusPHP.sparsePolyMulVar, SparsePoly.symbolSize,
        List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      omega

private theorem sparsePolyMulVar_length {R : Type} {N : Nat} (w : Fin N) (p : SparsePoly R N) :
    (PNP.PolynomialCalculusPHP.sparsePolyMulVar w p).length = p.length := by
  simp [PNP.PolynomialCalculusPHP.sparsePolyMulVar]

private theorem symbolSize_mulVars_le {R : Type} {N : Nat} (ws : List (Fin N)) (p : SparsePoly R N) :
    (ws.foldr PNP.PolynomialCalculusPHP.sparsePolyMulVar p).symbolSize ≤
      p.symbolSize + ws.length * p.length := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
      simp only [List.foldr_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hlen : (ws.foldr PNP.PolynomialCalculusPHP.sparsePolyMulVar p).length = p.length := by
        clear ih
        induction ws with
        | nil => rfl
        | cons u us ihu => simp [PNP.PolynomialCalculusPHP.sparsePolyMulVar, ihu]
      have h1 := symbolSize_mulVar_le w (ws.foldr PNP.PolynomialCalculusPHP.sparsePolyMulVar p)
      omega

private def pcMulVarsOut {R : Type} [CommRing R] {N : Nat}
    {axioms : List (AlgCircuit R N)} (b : PCBuilder R axioms) :
    (ws : List (Fin N)) → {i : Nat} → {sp : SparsePoly R N} → b.HasLine i sp →
    {B : Nat} → (sp.symbolSize + ws.length * sp.length + 1 ≤ B) →
    PCStepOut b ws.length B (ws.foldr PNP.PolynomialCalculusPHP.sparsePolyMulVar sp)
  | [], _, _, hi, B, _ => pcUseLine b hi B
  | w :: ws, i, sp, hi, B, hB =>
      have hB_tail : sp.symbolSize + ws.length * sp.length + 1 ≤ B := by
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hB; omega
      pcOutSeq (pcMulVarsOut b ws hi hB_tail) fun b1 _ i1 hi1 =>
        pcPushMulVar b1 w hi1 (le_trans (Nat.add_le_add_right (symbolSize_mulVars_le (w :: ws) sp) 1) hB)

private theorem foldr_mulVar_mono {R : Type} {N : Nat} (c : R)
    (ws m : List (Fin N)) :
    ws.foldr PNP.PolynomialCalculusPHP.sparsePolyMulVar [(c, m)] = [(c, ws ++ m)] := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [PNP.PolynomialCalculusPHP.sparsePolyMulVar, ih]

/-- Twin `PCR` variable index falsified by literal `l : Lit N`. -/
def pcrLitIdx {N : Nat} (l : Lit N) : Fin (2 * N) :=
  PNP.AlgebraicProofCore.pcrVar l.var (!l.sign)

/-- Sparse single-monomial polynomial representation of `pcrClauseCircuit R c`. -/
theorem pcrClauseCircuit_eval_sparse {R : Type} [CommRing R] {N : Nat} (c : Clause N) :
    PNP.PolynomialCalculusPHP.sparsePolyToMvPoly [(1, c.map pcrLitIdx)] =
      (pcrClauseCircuit R c).toMvPoly := by
  rw [pcrClauseCircuit_toMvPoly]
  dsimp only [PNP.AlgebraicProofCore.pcrClausePoly, PNP.PolynomialCalculusPHP.sparsePolyToMvPoly,
    SparsePoly.evalHom]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, map_one, one_mul,
    List.map_map]
  exact congrArg List.prod (List.map_congr_left fun _ _ => rfl)

private theorem canonClause_nodup {N : Nat} (c : Clause N) : (canonClause c).Nodup := by
  dsimp only [canonClause]
  have hfin : (List.finRange N).Nodup := List.nodup_finRange N
  suffices h : ∀ (vs : List (Fin N)), vs.Nodup →
      (vs.flatMap fun v =>
        (if memBool ⟨v, true⟩ c then [(⟨v, true⟩ : Lit N)] else []) ++
        (if memBool ⟨v, false⟩ c then [(⟨v, false⟩ : Lit N)] else [])).Nodup from
    h (List.finRange N) hfin
  intro vs hnd
  induction vs with
  | nil => simp
  | cons v vs ih =>
      rw [List.nodup_cons] at hnd
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨?_, ih hnd.2, ?_⟩
      · cases memBool ⟨v, true⟩ c <;> cases memBool ⟨v, false⟩ c <;> simp
      · intro l hl1 l2 hl2 hne
        have hv1 : l.var = v := by
          rcases List.mem_append.mp hl1 with h1 | h2
          · by_cases ht : memBool ⟨v, true⟩ c = true
            · simp only [ht, ↓reduceIte] at h1; obtain rfl := List.mem_singleton.mp h1; rfl
            · simp only [ht, ↓reduceIte] at h1; cases h1
          · by_cases hf : memBool ⟨v, false⟩ c = true
            · simp only [hf, ↓reduceIte] at h2; obtain rfl := List.mem_singleton.mp h2; rfl
            · simp only [hf, ↓reduceIte] at h2; cases h2
        rw [List.mem_flatMap] at hl2
        obtain ⟨u, hu, hlu⟩ := hl2
        have hv2 : l2.var = u := by
          rcases List.mem_append.mp hlu with h1 | h2
          · by_cases ht : memBool ⟨u, true⟩ c = true
            · simp only [ht, ↓reduceIte] at h1; obtain rfl := List.mem_singleton.mp h1; rfl
            · simp only [ht, ↓reduceIte] at h1; cases h1
          · by_cases hf : memBool ⟨u, false⟩ c = true
            · simp only [hf, ↓reduceIte] at h2; obtain rfl := List.mem_singleton.mp h2; rfl
            · simp only [hf, ↓reduceIte] at h2; cases h2
        subst hne
        exact hnd.1 (hv1 ▸ hv2 ▸ hu)

private theorem pcrLitIdx_injective {N : Nat} : Function.Injective (@pcrLitIdx N) := by
  intro a b hab
  dsimp only [pcrLitIdx] at hab
  have hu := congrArg PNP.AlgebraicProofCore.pcrUnvar hab
  have hp := congrArg PNP.AlgebraicProofCore.pcrPol hab
  simp only [PNP.AlgebraicProofCore.pcrUnvar_pcrVar, PNP.AlgebraicProofCore.pcrPol_pcrVar] at hu hp
  rcases a with ⟨va, (_ | _)⟩ <;> rcases b with ⟨vb, (_ | _)⟩ <;> simp_all

private theorem perm_of_nodup_same_mem {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → ys.Nodup → (∀ x, x ∈ xs ↔ x ∈ ys) → List.Perm xs ys
  | [], [], _, _, _ => List.Perm.nil
  | [], y :: _, _, _, h => False.elim ((h y).mpr List.mem_cons_self |> List.not_mem_nil)
  | x :: xs, ys, hndx, hndy, h => by
      have hx_ys : x ∈ ys := (h x).mp List.mem_cons_self
      rw [List.nodup_cons] at hndx
      have hnd_er : (ys.erase x).Nodup := hndy.erase x
      have hmem_er : ∀ z, z ∈ xs ↔ z ∈ ys.erase x := fun z => by
        constructor
        · intro hz
          have hzx : z ≠ x := fun heq => hndx.1 (heq ▸ hz)
          exact List.mem_erase_of_ne hzx |>.mpr ((h z).mp (List.mem_cons_of_mem x hz))
        · intro hz
          have hzx : z ≠ x := fun heq => by
            subst heq
            exact hndy.not_mem_erase hz
          rcases List.mem_cons.mp ((h z).mpr (List.mem_of_mem_erase hz)) with rfl | hrest
          · exact absurd rfl hzx
          · exact hrest
      have hih := perm_of_nodup_same_mem hndx.2 hnd_er hmem_er
      exact List.Perm.trans (List.Perm.cons x hih) (List.perm_cons_erase hx_ys).symm

private theorem sparsePolyToMvPoly_mono_perm {R : Type} [CommRing R] {N : Nat}
    {m1 m2 : List (Fin N)} (hperm : List.Perm m1 m2) :
    PNP.PolynomialCalculusPHP.sparsePolyToMvPoly [((1 : R), m1)] =
      PNP.PolynomialCalculusPHP.sparsePolyToMvPoly [((1 : R), m2)] := by
  simp only [PNP.PolynomialCalculusPHP.sparsePolyToMvPoly, SparsePoly.evalHom,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, map_one, one_mul]
  exact (hperm.map MvPolynomial.X).prod_eq

private def erStepB (N cnfS : Nat) : Nat := 2 * cnfS + 12 * N + 32

private theorem pc_mul_bool_cancel {R : Type} [CommRing R] {M : Nat}
    (w : Fin M) (rest : List (Fin M)) :
    PNP.PolynomialCalculusPHP.sparsePolyToMvPoly ([((1 : R), w :: rest)] : SparsePoly R M) =
      (1 : R) • PNP.PolynomialCalculusPHP.sparsePolyToMvPoly [((1 : R), w :: w :: rest)] +
        (-1 : R) • PNP.PolynomialCalculusPHP.sparsePolyToMvPoly
          (rest.foldr PNP.PolynomialCalculusPHP.sparsePolyMulVar [((1 : R), [w, w]), (-1, [w])]) := by
  have hfold : PNP.PolynomialCalculusPHP.sparsePolyToMvPoly
      (rest.foldr PNP.PolynomialCalculusPHP.sparsePolyMulVar [((1 : R), [w, w]), (-1, [w])]) =
      (rest.map MvPolynomial.X).prod * (MvPolynomial.X w ^ 2 - MvPolynomial.X w) := by
    induction rest with
    | nil =>
        simp only [List.foldr_nil, List.map_nil, List.prod_nil, one_mul,
          PNP.PolynomialCalculusPHP.sparsePolyToMvPoly, SparsePoly.evalHom, List.map_cons,
          List.sum_cons, List.sum_nil, add_zero, map_one, one_mul, map_neg, List.prod_cons,
          List.prod_nil, mul_one]
        ring
    | cons u us ih =>
        rw [List.foldr_cons, PNP.PolynomialCalculusPHP.sparsePolyToMvPoly_mulVar, ih]
        simp only [List.map_cons, List.prod_cons]
        ring
  rw [hfold]
  simp only [PNP.PolynomialCalculusPHP.sparsePolyToMvPoly, SparsePoly.evalHom, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero, map_one, one_mul, List.prod_cons,
    one_smul, neg_smul]
  ring

private def pcDedupAux {R : Type} [CommRing R] {M : Nat}
    {axioms : List (AlgCircuit R M)} :
    (xs : List (Fin M)) → (seen : List (Fin M)) → seen.Nodup →
    (b : PCBuilder R axioms) → {i : Nat} → b.HasLine i [(1, seen ++ xs)] →
    {B : Nat} → (2 * (seen.length + xs.length) + 12 ≤ B) →
    Σ' (seen' : List (Fin M)), PLift (seen'.Nodup ∧ ∀ y, y ∈ seen' ↔ y ∈ seen ++ xs) ×
      PCStepOut b (xs.length * (seen.length + xs.length + 2)) B [(1, seen')]
  | [], seen, hnd, b, i, hi, B, _ =>
      ⟨seen, PLift.up ⟨hnd, fun y => by simp⟩,
        { out := b, sfx := [], eq_app := (List.append_nil _).symm,
          len_le := by simp, sym_le := fun _ h => (nomatch h),
          idx := i, has := by simpa using hi }⟩
  | x :: xs, seen, hnd, b, i, hi, B, hB =>
      if hx : x ∈ seen then
        let ctx := seen.erase x ++ xs
        have hB' : 2 * (seen.length + xs.length + 1) + 12 ≤ B := by
          simp only [List.length_cons] at hB; omega
        have hperm1 : List.Perm (seen ++ x :: xs) (x :: x :: ctx) :=
          ((List.perm_cons_erase hx).append_right (x :: xs)).trans
            (List.Perm.cons x List.perm_middle)
        have hperm2 : List.Perm (seen ++ xs) (x :: ctx) :=
          (List.perm_cons_erase hx).append_right xs
        have hctx_len : ctx.length + 1 = seen.length + xs.length := by
          dsimp only [ctx]
          rw [List.length_append, List.length_erase_of_mem hx]
          have hpos := List.length_pos_of_mem hx
          omega
        have hsym_mul : SparsePoly.symbolSize ([((1 : R), [x, x]), (-1, [x])] : SparsePoly R M) +
            ctx.length * 2 + 1 ≤ B := by
          simp only [SparsePoly.symbolSize, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, List.length_cons, List.length_nil]
          omega
        have hsym_out : SparsePoly.symbolSize ([((1 : R), seen ++ xs)] : SparsePoly R M) + 1 ≤ B := by
          simp only [SparsePoly.symbolSize, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, List.length_append]
          omega
        let step1 : PCStepOut b (ctx.length + 2) B [(1, seen ++ xs)] :=
          pcOutWeaken
            (pcOutSeq (pcPushBool b x (by omega)) fun b1 hmono1 iBool hBool =>
              pcOutSeq (pcMulVarsOut b1 ctx hBool hsym_mul) fun b2 hmono2 iMul hMul =>
                pcPushLinComb b2 1 (-1) (hmono2 _ _ (hmono1 _ _ hi)) hMul [(1, seen ++ xs)]
                  (by
                    have hm1 : PNP.PolynomialCalculusPHP.sparsePolyToMvPoly [((1 : R), seen ++ x :: xs)] =
                        PNP.PolynomialCalculusPHP.sparsePolyToMvPoly [((1 : R), x :: x :: ctx)] :=
                      sparsePolyToMvPoly_mono_perm hperm1
                    have hm2 : PNP.PolynomialCalculusPHP.sparsePolyToMvPoly [((1 : R), seen ++ xs)] =
                        PNP.PolynomialCalculusPHP.sparsePolyToMvPoly [((1 : R), x :: ctx)] :=
                      sparsePolyToMvPoly_mono_perm hperm2
                    rw [hm1, hm2]
                    have hfold : PNP.PolynomialCalculusPHP.sparsePolyToMvPoly
                        (ctx.foldr PNP.PolynomialCalculusPHP.sparsePolyMulVar [((1 : R), [x, x]), (-1, [x])]) =
                        (ctx.map MvPolynomial.X).prod * (MvPolynomial.X x ^ 2 - MvPolynomial.X x) := by
                      clear * -
                      induction ctx with
                      | nil =>
                          simp only [List.foldr_nil, List.map_nil, List.prod_nil, one_mul,
                            PNP.PolynomialCalculusPHP.sparsePolyToMvPoly, SparsePoly.evalHom,
                            List.map_cons, List.sum_cons, List.sum_nil, add_zero, map_one, one_mul,
                            map_neg, List.prod_cons, List.prod_nil, mul_one]
                          ring
                      | cons u us ih =>
                          rw [List.foldr_cons, PNP.PolynomialCalculusPHP.sparsePolyToMvPoly_mulVar, ih]
                          simp only [List.map_cons, List.prod_cons]
                          ring
                    simp only [PNP.PolynomialCalculusPHP.sparsePolyToMvPoly, SparsePoly.evalHom,
                      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, map_one,
                      one_mul, List.prod_cons, one_smul, neg_smul] at hfold ⊢
                    rw [hfold]
                    ring)
                  hsym_out)
            (by omega) (le_refl _)
        let ih := pcDedupAux xs seen hnd step1.out step1.has (B := B) (by omega)
        let comb : PCStepOut b ((ctx.length + 2) + xs.length * (seen.length + xs.length + 2)) B
            [(1, ih.1)] :=
          { out := ih.2.2.out
            sfx := step1.sfx ++ ih.2.2.sfx
            eq_app := by rw [ih.2.2.eq_app, step1.eq_app, List.append_assoc]
            len_le := by
              rw [List.length_append]
              exact Nat.add_le_add step1.len_le ih.2.2.len_le
            sym_le := fun l hl => by
              rcases List.mem_append.mp hl with h1 | h2
              · exact step1.sym_le l h1
              · exact ih.2.2.sym_le l h2
            idx := ih.2.2.idx
            has := ih.2.2.has }
        ⟨ih.1, PLift.up ⟨ih.2.1.down.1, fun y => by
          rw [ih.2.1.down.2]
          simp only [List.mem_append, List.mem_cons]
          constructor
          · rintro (hy | hy)
            · exact Or.inl hy
            · exact Or.inr (Or.inr hy)
          · rintro (hy | rfl | hy)
            · exact Or.inl hy
            · exact Or.inl hx
            · exact Or.inr hy⟩,
          pcOutWeaken comb (by
            simp only [List.length_cons]
            have hmul : (xs.length + 1) * (seen.length + (xs.length + 1) + 2) =
                (seen.length + xs.length + 1) + xs.length * (seen.length + xs.length + 2) +
                  xs.length + 2 := by ring
            omega) (le_refl _)⟩
      else
        let seen1 := seen ++ [x]
        have hnd1 : seen1.Nodup := by
          rw [List.nodup_append]
          exact ⟨hnd, List.nodup_singleton x, fun a ha b hb heq => by
            obtain rfl := List.mem_singleton.mp hb
            exact hx (heq ▸ ha)⟩
        have hi1 : b.HasLine i [(1, seen1 ++ xs)] := by
          simpa [seen1, List.append_assoc] using hi
        have hB1 : 2 * (seen1.length + xs.length) + 12 ≤ B := by
          dsimp only [seen1]
          rw [List.length_append, List.length_singleton]
          simp only [List.length_cons] at hB
          omega
        let ih := pcDedupAux xs seen1 hnd1 b hi1 hB1
        ⟨ih.1, PLift.up ⟨ih.2.1.down.1, fun y => by
          rw [ih.2.1.down.2]
          simp [seen1, List.append_assoc]⟩,
          pcOutWeaken ih.2.2 (by
            simp only [seen1, List.length_append, List.length_singleton, List.length_cons,
              List.length_nil]
            nlinarith) (le_refl _)⟩

/-- Indexing formula for `extGateAxioms R n k idx defs`. -/
theorem extGateAxioms_getElem {R : Type} [CommRing R] (n k : Nat) :
    ∀ (idx : Nat) (defs : List (ERExtDef (n + k))) (i : Nat)
      (hi : i < defs.length) (hlt_k : idx + defs.length ≤ k)
      (hax : i < (extGateAxioms R n k idx defs).length),
      let axs := extGateAxioms R n k idx defs
      axs[i]'hax = extGateCircuit R ⟨n + idx + i, by omega⟩ (defs[i]'hi)
  | _, [], i, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | idx, d :: rest, 0, _, hlt_k, hax => by
      have hlt : n + idx < n + k := by simp only [List.length_cons] at hlt_k; omega
      dsimp only [extGateAxioms] at hax ⊢
      simp only [hlt, ↓reduceDIte, List.getElem_cons_zero]
      rfl
  | idx, d :: rest, i + 1, hi, hlt_k, hax => by
      have hlt : n + idx < n + k := by simp only [List.length_cons] at hlt_k; omega
      have hlt_k' : (idx + 1) + rest.length ≤ k := by simp only [List.length_cons] at hlt_k; omega
      have hi' : i < rest.length := by simp only [List.length_cons] at hi; omega
      dsimp only [extGateAxioms] at hax ⊢
      simp only [hlt, ↓reduceDIte] at hax ⊢
      rw [List.getElem_cons_succ]
      have hih := extGateAxioms_getElem n k (idx + 1) rest i hi' hlt_k'
        (by simpa [extGateAxioms, hlt] using hax)
      rw [hih]
      congr 1
      apply Fin.ext; simp only; omega

private noncomputable def pcMonoReorder {R : Type} [CommRing R] {M : Nat}
    {axioms : List (AlgCircuit R M)} (b : PCBuilder R axioms)
    {i : Nat} {m1 : List (Fin M)} (hi : b.HasLine i [(1, m1)])
    (m2 : List (Fin M)) (hperm : List.Perm m1 m2)
    {B : Nat} (hB : m2.length + 2 ≤ B) :
    PCStepOut b 1 B [(1, m2)] :=
  pcPushLinComb b 1 0 hi hi [(1, m2)]
    (by
      simp only [one_smul, zero_smul, add_zero]
      exact (sparsePolyToMvPoly_mono_perm hperm).symm)
    (by simp [SparsePoly.symbolSize]; omega)

private noncomputable def pcToCanonMono {R : Type} [CommRing R] {N : Nat}
    {axioms : List (AlgCircuit R (2 * N))} (b : PCBuilder R axioms)
    {i : Nat} {m : List (Fin (2 * N))} (hi : b.HasLine i [(1, m)])
    (c : Clause N) (hsame : ∀ w, w ∈ m ↔ w ∈ (canonClause c).map pcrLitIdx)
    {B : Nat} (hB : 2 * m.length + 2 * N + 16 ≤ B) :
    PCStepOut b (m.length * (m.length + 2) + 1) B [(1, (canonClause c).map pcrLitIdx)] :=
  let ded := pcDedupAux m [] List.nodup_nil b (by simpa using hi) (by simp; omega)
  let mC := (canonClause c).map pcrLitIdx
  have hmC_nd : mC.Nodup := (canonClause_nodup c).map pcrLitIdx_injective
  have hperm : List.Perm ded.1 mC :=
    perm_of_nodup_same_mem ded.2.1.down.1 hmC_nd (fun w => by
      rw [ded.2.1.down.2, List.nil_append]
      exact hsame w)
  have hmC_B : mC.length + 2 ≤ B := by
    have := canonClause_length_le c
    dsimp only [mC]; rw [List.length_map]; omega
  pcOutSeq (pcOutWeaken ded.2.2 (by simp) (le_refl _)) fun b1 _ _ hded =>
    pcOutWeaken (pcMonoReorder b1 hded mC hperm hmC_B) (by omega) (le_refl _)

/-- Acyclicity index bound for each extension gate in `ERExtDef` list `defs`. -/
theorem erExtDefs_getElem_lt {n k : Nat} :
    ∀ (idx : Nat) (defs : List (ERExtDef (n + k))),
      erExtDefsValid n k idx defs = true →
      ∀ (j : Nat) (hj : j < defs.length),
        (defs[j]'hj).lit1.var.val < n + idx + j ∧
        (defs[j]'hj).lit2.var.val < n + idx + j
  | _, [], _, _, hj => absurd hj (Nat.not_lt_zero _)
  | idx, d :: rest, hv, 0, _ => by
      simp only [erExtDefsValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      simpa using hv.1
  | idx, d :: rest, hv, j + 1, hj => by
      simp only [erExtDefsValid, Bool.and_eq_true] at hv
      have hih := erExtDefs_getElem_lt (idx + 1) rest hv.2 j (by simpa using hj)
      exact ⟨Nat.lt_of_lt_of_eq hih.1 (by omega), Nat.lt_of_lt_of_eq hih.2 (by omega)⟩

private noncomputable def pcPairTseitin {R : Type} [CommRing R] {N : Nat}
    {axioms : List (AlgCircuit R (2 * N))} (b : PCBuilder R axioms)
    {iG iT : Nat} {zT pA nA pB : Fin (2 * N)} {spGate spTwinA : SparsePoly R (2 * N)}
    (hG : b.HasLine iG spGate)
    (hspG : PNP.PolynomialCalculusPHP.sparsePolyToMvPoly spGate =
      MvPolynomial.X zT - MvPolynomial.X pA * MvPolynomial.X pB)
    (hT : b.HasLine iT spTwinA)
    (hspT : PNP.PolynomialCalculusPHP.sparsePolyToMvPoly spTwinA =
      MvPolynomial.X pA + MvPolynomial.X nA - 1)
    {B : Nat}
    (hBG : (PNP.PolynomialCalculusPHP.sparsePolyMulVar nA spGate).symbolSize + 1 ≤ B)
    (hBT : (PNP.PolynomialCalculusPHP.sparsePolyMulVar pA spTwinA).symbolSize + 1 ≤ B)
    (hBB : 12 ≤ B) :
    PCStepOut b 6 B [(1, [zT, nA])] :=
  pcOutWeaken
    (pcOutSeq (pcPushMulVar b nA hG hBG) fun b1 hm1 iGn hGn =>
      pcOutSeq (pcPushMulVar b1 pA (hm1 _ _ hT) hBT) fun b2 hm2 iTp hTp =>
        pcOutSeq (pcPushBool b2 pA (by omega)) fun b3 hm3 iBo hBo =>
          pcOutSeq (pcPushLinComb b3 1 (-1) (hm3 _ _ hTp) hBo [(1, [pA, nA])]
            (by
              rw [PNP.PolynomialCalculusPHP.sparsePolyToMvPoly_mulVar, hspT]
              simp only [PNP.PolynomialCalculusPHP.sparsePolyToMvPoly, SparsePoly.evalHom,
                List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, map_one,
                one_mul, map_neg, neg_one_mul, List.prod_cons, List.prod_nil, mul_one,
                Algebra.smul_def]
              ring)
            (by simp [SparsePoly.symbolSize]; omega)) fun b4 hm4 iPn hPn =>
            pcOutSeq (pcPushMulVar b4 pB hPn (by
              simp [PNP.PolynomialCalculusPHP.sparsePolyMulVar, SparsePoly.symbolSize]; omega))
              fun b5 hm5 iPnb hPnb =>
              pcPushLinComb b5 1 1 (hm5 _ _ (hm4 _ _ (hm3 _ _ (hm2 _ _ hGn)))) hPnb
                [(1, [zT, nA])]
                (by
                  rw [PNP.PolynomialCalculusPHP.sparsePolyToMvPoly_mulVar,
                    PNP.PolynomialCalculusPHP.sparsePolyToMvPoly_mulVar, hspG]
                  simp only [PNP.PolynomialCalculusPHP.sparsePolyToMvPoly, SparsePoly.evalHom,
                    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, map_one,
                    one_mul, List.prod_cons, List.prod_nil, mul_one, Algebra.smul_def]
                  ring)
                (by simp [SparsePoly.symbolSize]; omega))
    (by decide) (le_refl _)

private noncomputable def pcBwdTseitin {R : Type} [CommRing R] {N : Nat}
    {axioms : List (AlgCircuit R (2 * N))} (b : PCBuilder R axioms)
    {iG iTz : Nat} {zT zF p1 p2 : Fin (2 * N)} {spGate spTwinZ : SparsePoly R (2 * N)}
    (hG : b.HasLine iG spGate)
    (hspG : PNP.PolynomialCalculusPHP.sparsePolyToMvPoly spGate =
      MvPolynomial.X zT - MvPolynomial.X p1 * MvPolynomial.X p2)
    (hTz : b.HasLine iTz spTwinZ)
    (hspTz : PNP.PolynomialCalculusPHP.sparsePolyToMvPoly spTwinZ =
      MvPolynomial.X zT + MvPolynomial.X zF - 1)
    {B : Nat}
    (hBG1 : spGate.symbolSize + 2 * spGate.length + 1 ≤ B)
    (hBT1 : spTwinZ.symbolSize + 2 * spTwinZ.length + 1 ≤ B)
    (hB32 : 32 ≤ B) :
    PCStepOut b 16 B [(1, [zF, p1, p2])] :=
  have hlenG : (PNP.PolynomialCalculusPHP.sparsePolyMulVar p1 spGate).length = spGate.length :=
    sparsePolyMulVar_length p1 spGate
  have hlenT : (PNP.PolynomialCalculusPHP.sparsePolyMulVar p1 spTwinZ).length = spTwinZ.length :=
    sparsePolyMulVar_length p1 spTwinZ
  have hmG1 : (PNP.PolynomialCalculusPHP.sparsePolyMulVar p1 spGate).symbolSize ≤
      spGate.symbolSize + spGate.length := symbolSize_mulVar_le p1 spGate
  have hmG2 : (PNP.PolynomialCalculusPHP.sparsePolyMulVar p2
      (PNP.PolynomialCalculusPHP.sparsePolyMulVar p1 spGate)).symbolSize ≤
      spGate.symbolSize + 2 * spGate.length := by
    have := symbolSize_mulVar_le p2 (PNP.PolynomialCalculusPHP.sparsePolyMulVar p1 spGate)
    omega
  have hmT1 : (PNP.PolynomialCalculusPHP.sparsePolyMulVar p1 spTwinZ).symbolSize ≤
      spTwinZ.symbolSize + spTwinZ.length := symbolSize_mulVar_le p1 spTwinZ
  have hmT2 : (PNP.PolynomialCalculusPHP.sparsePolyMulVar p2
      (PNP.PolynomialCalculusPHP.sparsePolyMulVar p1 spTwinZ)).symbolSize ≤
      spTwinZ.symbolSize + 2 * spTwinZ.length := by
    have := symbolSize_mulVar_le p2 (PNP.PolynomialCalculusPHP.sparsePolyMulVar p1 spTwinZ)
    omega
  pcOutWeaken
    (pcOutSeq (pcPushMulVar b p1 hTz (by omega)) fun b1 hm1 iTp hTp =>
      pcOutSeq (pcPushMulVar b1 p2 hTp (by omega)) fun b2 hm2 iTpq hTpq =>
        pcOutSeq (pcPushMulVar b2 p1 (hm2 _ _ (hm1 _ _ hG)) (by omega)) fun b3 hm3 iGp hGp =>
          pcOutSeq (pcPushMulVar b3 p2 hGp (by omega)) fun b4 hm4 iGpq hGpq =>
            pcOutSeq (pcPushLinComb b4 1 (-1) (hm4 _ _ (hm3 _ _ hTpq)) hGpq
                [(1, [zF, p1, p2]), (1, [p1, p1, p2, p2]), (-1, [p1, p2])]
                (by
                  rw [PNP.PolynomialCalculusPHP.sparsePolyToMvPoly_mulVar,
                    PNP.PolynomialCalculusPHP.sparsePolyToMvPoly_mulVar, hspTz,
                    PNP.PolynomialCalculusPHP.sparsePolyToMvPoly_mulVar,
                    PNP.PolynomialCalculusPHP.sparsePolyToMvPoly_mulVar, hspG]
                  simp only [PNP.PolynomialCalculusPHP.sparsePolyToMvPoly, SparsePoly.evalHom,
                    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, map_one,
                    one_mul, map_neg, neg_one_mul, List.prod_cons, List.prod_nil, mul_one,
                    Algebra.smul_def]
                  ring)
                (by simp [SparsePoly.symbolSize]; omega)) fun b5 hm5 iMid1 hMid1 =>
              pcOutSeq (pcPushBool b5 p1 (by omega)) fun b6 hm6 iB1 hB1 =>
                pcOutSeq (pcPushMulVar b6 p2 hB1 (by
                  simp [PNP.PolynomialCalculusPHP.sparsePolyMulVar, SparsePoly.symbolSize]; omega))
                  fun b7 hm7 iB1p2 hB1p2 =>
                  pcOutSeq (pcPushMulVar b7 p2 hB1p2 (by
                    simp [PNP.PolynomialCalculusPHP.sparsePolyMulVar, SparsePoly.symbolSize]; omega))
                    fun b8 hm8 iB1p22 hB1p22 =>
                    pcOutSeq (pcPushLinComb b8 1 (-1)
                        (hm8 _ _ (hm7 _ _ (hm6 _ _ hMid1))) hB1p22
                        [(1, [zF, p1, p2]), (1, [p1, p2, p2]), (-1, [p1, p2])]
                        (by
                          rw [PNP.PolynomialCalculusPHP.sparsePolyToMvPoly_mulVar,
                            PNP.PolynomialCalculusPHP.sparsePolyToMvPoly_mulVar]
                          simp only [PNP.PolynomialCalculusPHP.sparsePolyToMvPoly, SparsePoly.evalHom,
                            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                            map_one, one_mul, map_neg, neg_one_mul, List.prod_cons, List.prod_nil,
                            mul_one, Algebra.smul_def]
                          ring)
                        (by simp [SparsePoly.symbolSize]; omega)) fun b9 hm9 iMid2 hMid2 =>
                      pcOutSeq (pcPushBool b9 p2 (by omega)) fun b10 hm10 iB2 hB2 =>
                        pcOutSeq (pcPushMulVar b10 p1 hB2 (by
                          simp [PNP.PolynomialCalculusPHP.sparsePolyMulVar, SparsePoly.symbolSize];
                          omega)) fun b11 hm11 iB2p1 hB2p1 =>
                          pcPushLinComb b11 1 (-1) (hm11 _ _ (hm10 _ _ hMid2)) hB2p1
                            [(1, [zF, p1, p2])]
                            (by
                              rw [PNP.PolynomialCalculusPHP.sparsePolyToMvPoly_mulVar]
                              simp only [PNP.PolynomialCalculusPHP.sparsePolyToMvPoly,
                                SparsePoly.evalHom, List.map_cons, List.map_nil, List.sum_cons,
                                List.sum_nil, add_zero, map_one, one_mul, map_neg, neg_one_mul,
                                List.prod_cons, List.prod_nil, mul_one, Algebra.smul_def]
                              ring)
                            (by simp [SparsePoly.symbolSize]; omega))
    (by decide) (le_refl _)

private def local_findLiftedBaseClause {n k : Nat} :
    (cnf : CNF n) → (c : Clause (n + k)) → c ∈ liftCNF k cnf →
    { D : Clause n // D ∈ cnf ∧ liftClause k D = c }
  | [], _, hc => nomatch hc
  | D :: Ds, c, hc =>
      if h : liftClause k D = c then ⟨D, List.mem_cons_self, h⟩
      else
        have htail : c ∈ liftCNF k Ds :=
          (List.mem_cons.mp hc).resolve_left (Ne.symm h)
        let r := local_findLiftedBaseClause Ds c htail
        ⟨r.1, List.mem_cons_of_mem D r.2.1, r.2.2⟩

private def local_findTseitinExtClause {n k : Nat} (c : Clause (n + k)) :
    (idx : Nat) → (defs : List (ERExtDef (n + k))) →
    (hlen : idx + defs.length ≤ k) →
    c ∈ erAllExtClauses n k idx defs →
    { p : Fin k × ERExtDef (n + k) //
      defs[p.1.val - idx]? = some p.2 ∧ idx ≤ p.1.val ∧
      c ∈ tseitinAndClauses ⟨n + p.1.val, Nat.add_lt_add_left p.1.isLt n⟩ p.2 }
  | _, [], _, hc => by dsimp only [erAllExtClauses] at hc; exact False.elim (by cases hc)
  | idx, d :: rest, hlen, hc => by
      have hlt : n + idx < n + k := by simp only [List.length_cons] at hlen; omega
      have hlt_k : idx < k := by simp only [List.length_cons] at hlen; omega
      dsimp only [erAllExtClauses] at hc
      rw [dite_eq_left_of_eq_true (eq_true hlt)] at hc
      by_cases hm : c ∈ tseitinAndClauses ⟨n + idx, hlt⟩ d
      · exact ⟨(⟨idx, hlt_k⟩, d), by simp, le_refl _, hm⟩
      · have htail : c ∈ erAllExtClauses n k (idx + 1) rest :=
          (List.mem_append.mp hc).resolve_left hm
        let res := local_findTseitinExtClause c (idx + 1) rest
          (by simp only [List.length_cons] at hlen; omega) htail
        have hge : idx + 1 ≤ res.1.1.val := res.2.2.1
        have hsub : res.1.1.val - idx = (res.1.1.val - (idx + 1)) + 1 := by omega
        refine ⟨res.1, ?_, by omega, res.2.2.2⟩
        rw [hsub, List.getElem?_cons_succ]
        exact res.2.1

private noncomputable def emitExtPCAx {R : Type} [CommRing R] {n k : Nat}
    (cnf : CNF n) (extDefs : List (ERExtDef (n + k))) (hLen : extDefs.length = k)
    (b : PCBuilder R (extPCAxioms R cnf extDefs)) (c : Clause (n + k))
    (hc : c ∈ erExtendedCNF cnf extDefs) :
    PCStepOut b ((cnfSize cnf + 4) * (cnfSize cnf + 6) + 30) (erStepB (n + k) (cnfSize cnf))
      [(1, (canonClause c).map pcrLitIdx)] :=
  let N := n + k
  let axioms := extPCAxioms R cnf extDefs
  let B := erStepB N (cnfSize cnf)
  let mC := (canonClause c).map pcrLitIdx
  have hmC_len : mC.length ≤ 2 * N := by
    dsimp only [mC]; rw [List.length_map]; exact canonClause_length_le c
  have hBaseLen : (liftCNF k cnf).length = cnf.length := by simp [liftCNF]
  have hTwinLen : ((List.finRange N).map (pcrTwinCircuit R)).length = N := by simp
  if hc_base : memBool c (liftCNF k cnf) = true then
    let idx := (liftCNF k cnf).idxOf c
    have hc_mem : c ∈ liftCNF k cnf := memBool_iff.mp hc_base
    let exD := local_findLiftedBaseClause cnf c hc_mem
    have hc_len : c.length ≤ cnfSize cnf := by
      rw [← exD.2.2]
      dsimp only [PNP.ExtendedResAndPR.liftClause]
      rw [List.length_map]
      exact clause_length_le_cnfSize exD.2.1
    have hidx_lt : idx < (liftCNF k cnf).length := List.idxOf_lt_length_of_mem hc_mem
    have hidx_ax : idx < axioms.length := by
      dsimp only [axioms, extPCAxioms]
      rw [List.length_append, List.length_append, List.length_map]
      omega
    have hax_eq : axioms[idx]'hidx_ax = pcrClauseCircuit R c := by
      simp only [axioms, extPCAxioms]
      rw [List.getElem_append_left (by simp only [List.length_append, List.length_map]; omega),
        List.getElem_append_left (by simp only [List.length_map]; exact hidx_lt),
        List.getElem_map, List.getElem_idxOf]
    let mRaw := c.map pcrLitIdx
    have hmRaw_len : mRaw.length ≤ cnfSize cnf := by simp [mRaw, hc_len]
    have hax_sp : PNP.PolynomialCalculusPHP.sparsePolyToMvPoly [(1, mRaw)] =
        (axioms[idx]'hidx_ax).toMvPoly := by
      rw [hax_eq]; exact pcrClauseCircuit_eval_sparse c
    have hsym_ax : SparsePoly.symbolSize ([((1 : R), mRaw)] : SparsePoly R (2 * N)) + 1 ≤ B := by
      simp only [SparsePoly.symbolSize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        B, erStepB]
      omega
    have hsame : ∀ w, w ∈ mRaw ↔ w ∈ mC := fun w => by
      simp only [mRaw, mC, List.mem_map]
      constructor
      · rintro ⟨l, hl, rfl⟩; exact ⟨l, (mem_canonClause c l).mpr hl, rfl⟩
      · rintro ⟨l, hl, rfl⟩; exact ⟨l, (mem_canonClause c l).mp hl, rfl⟩
    pcOutWeaken
      (pcOutSeq (pcPushAx b idx hidx_ax [(1, mRaw)] hax_sp hsym_ax) fun b1 _ _ h1 =>
        pcToCanonMono b1 h1 c hsame (by dsimp only [B, erStepB]; omega))
      (by
        have hml : mRaw.length * (mRaw.length + 2) ≤ cnfSize cnf * (cnfSize cnf + 2) :=
          Nat.mul_le_mul hmRaw_len (by omega)
        nlinarith)
      (le_refl _)
  else
    have hc_ext : c ∈ erAllExtClauses n k 0 extDefs := by
      dsimp only [erExtendedCNF] at hc
      exact (List.mem_append.mp hc).resolve_left (fun hm => hc_base (memBool_iff.mpr hm))
    let res := local_findTseitinExtClause c 0 extDefs (by rw [Nat.zero_add, hLen]) hc_ext
    let j := res.1.1
    let d := res.1.2
    have hget_some : extDefs[j.val]? = some d := by simpa only [Nat.sub_zero] using res.2.1
    have hj_len : j.val < extDefs.length := by rw [hLen]; exact j.isLt
    have hget : extDefs[j.val]'hj_len = d := by
      have := List.getElem?_eq_getElem hj_len
      rw [hget_some] at this
      exact (Option.some.inj this).symm
    have hzlt : n + j.val < N := Nat.add_lt_add_left j.isLt n
    let z : Fin N := ⟨n + j.val, hzlt⟩
    let l1 := d.lit1; let l2 := d.lit2
    let p1 := PNP.AlgebraicProofCore.pcrVar l1.var l1.sign
    let n1 := PNP.AlgebraicProofCore.pcrVar l1.var (!l1.sign)
    let p2 := PNP.AlgebraicProofCore.pcrVar l2.var l2.sign
    let n2 := PNP.AlgebraicProofCore.pcrVar l2.var (!l2.sign)
    let zT := PNP.AlgebraicProofCore.pcrVar z true
    let zF := PNP.AlgebraicProofCore.pcrVar z false
    let gateIdx := (liftCNF k cnf).length + N + j.val
    have hGateLen : (extGateAxioms R n k 0 extDefs).length = extDefs.length :=
      extGateAxioms_length R n k 0 extDefs (by rw [Nat.zero_add, hLen])
    have hgate_ax : gateIdx < axioms.length := by
      dsimp only [axioms, extPCAxioms, gateIdx]
      rw [List.length_append, List.length_append, List.length_map, hTwinLen, hGateLen]
      omega
    have hgate_eq : axioms[gateIdx]'hgate_ax = extGateCircuit R z d := by
      simp only [axioms, extPCAxioms, gateIdx]
      rw [List.getElem_append_right (by
          simp only [List.length_append, List.length_map, List.length_finRange]; omega)]
      have hsub : (liftCNF k cnf).length + N + j.val -
          ((liftCNF k cnf).map (pcrClauseCircuit R) ++
            (List.finRange (n + k)).map (pcrTwinCircuit R)).length = j.val := by
        simp only [List.length_append, List.length_map, List.length_finRange]; omega
      simp only [hsub]
      rw [extGateAxioms_getElem n k 0 extDefs j.val hj_len (by rw [Nat.zero_add, hLen])]
      rw [hget]; rfl
    let spGate : SparsePoly R (2 * N) := [(1, [zT]), (-1, [p1, p2])]
    have hspGate : PNP.PolynomialCalculusPHP.sparsePolyToMvPoly spGate =
        (axioms[gateIdx]'hgate_ax).toMvPoly := by
      rw [hgate_eq]
      dsimp only [AlgCircuit.toMvPoly]
      rw [extGateCircuit_evalHom]
      simp only [spGate, zT, p1, p2, PNP.PolynomialCalculusPHP.sparsePolyToMvPoly, SparsePoly.evalHom,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, map_one, one_mul,
        map_neg, neg_one_mul, List.prod_cons, List.prod_nil, mul_one]
      ring
    have hB_gate : spGate.symbolSize + 1 ≤ B := by
      simp [spGate, SparsePoly.symbolSize, B, erStepB]
    let twinAxIdx (v : Fin N) : Nat := (liftCNF k cnf).length + v.val
    have hTwin_ax : ∀ v : Fin N, twinAxIdx v < axioms.length := fun v => by
      simp only [axioms, extPCAxioms, twinAxIdx, List.length_append, List.length_map,
        List.length_finRange]
      omega
    have hTwin_eq : ∀ v : Fin N, axioms[twinAxIdx v]'(hTwin_ax v) = pcrTwinCircuit R v := fun v => by
      simp only [axioms, extPCAxioms, twinAxIdx]
      rw [List.getElem_append_left (by
          simp only [List.length_append, List.length_map, List.length_finRange]; omega),
        List.getElem_append_right (by simp only [List.length_map]; omega)]
      have hsub : (liftCNF k cnf).length + v.val - ((liftCNF k cnf).map (pcrClauseCircuit R)).length = v.val := by
        simp only [List.length_map]; omega
      simp only [hsub, List.getElem_map, List.getElem_finRange]
      congr 1
    let spTwin (v : Fin N) : SparsePoly R (2 * N) :=
      [(1, [PNP.AlgebraicProofCore.pcrVar v true]),
       (1, [PNP.AlgebraicProofCore.pcrVar v false]), (-1, [])]
    have hspTwin : ∀ v : Fin N, PNP.PolynomialCalculusPHP.sparsePolyToMvPoly (spTwin v) =
        (axioms[twinAxIdx v]'(hTwin_ax v)).toMvPoly := fun v => by
      rw [hTwin_eq v, pcrTwinCircuit_toMvPoly]
      simp only [spTwin, PNP.AlgebraicProofCore.twinBoolAx,
        PNP.PolynomialCalculusPHP.sparsePolyToMvPoly, SparsePoly.evalHom,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, map_one, one_mul,
        map_neg, neg_one_mul, List.prod_cons, List.prod_nil, mul_one]
      ring
    have hB_twin : ∀ v : Fin N, (spTwin v).symbolSize + 1 ≤ B := fun v => by
      simp [spTwin, SparsePoly.symbolSize, B, erStepB]
    have hspGate_alg : PNP.PolynomialCalculusPHP.sparsePolyToMvPoly spGate =
        MvPolynomial.X zT - MvPolynomial.X p1 * MvPolynomial.X p2 := by
      simp only [spGate, PNP.PolynomialCalculusPHP.sparsePolyToMvPoly, SparsePoly.evalHom,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, map_one, one_mul,
        map_neg, neg_one_mul, List.prod_cons, List.prod_nil, mul_one]
      ring
    have hspTwin_alg : ∀ (l : Lit N), PNP.PolynomialCalculusPHP.sparsePolyToMvPoly (spTwin l.var) =
        MvPolynomial.X (PNP.AlgebraicProofCore.pcrVar l.var l.sign) +
          MvPolynomial.X (PNP.AlgebraicProofCore.pcrVar l.var (!l.sign)) - 1 := fun l => by
      simp only [spTwin, PNP.PolynomialCalculusPHP.sparsePolyToMvPoly, SparsePoly.evalHom,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, map_one, one_mul,
        map_neg, neg_one_mul, List.prod_cons, List.prod_nil, mul_one]
      cases l.sign <;> simp <;> ring
    if hc1 : c = [⟨z, false⟩, l1] then
      have hsame1 : ∀ w, w ∈ [zT, n1] ↔ w ∈ mC := fun w => by
        dsimp only [mC, zT, n1, pcrLitIdx]
        rw [hc1]
        simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_map, mem_canonClause]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨⟨z, false⟩, Or.inl rfl, rfl⟩
          · exact ⟨l1, Or.inr rfl, rfl⟩
        · rintro ⟨l, rfl | rfl, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
      pcOutWeaken
        (pcOutSeq (pcPushAx b gateIdx hgate_ax spGate hspGate hB_gate) fun b1 hm1 _ hG =>
          pcOutSeq (pcPushAx b1 (twinAxIdx l1.var) (hTwin_ax l1.var) (spTwin l1.var)
            (hspTwin l1.var) (hB_twin l1.var)) fun b2 hm2 _ hT =>
            pcOutSeq (pcPairTseitin b2 (hm2 _ _ hG) hspGate_alg hT (hspTwin_alg l1)
              (by simp [spGate, PNP.PolynomialCalculusPHP.sparsePolyMulVar, SparsePoly.symbolSize, B, erStepB])
              (by simp [spTwin, PNP.PolynomialCalculusPHP.sparsePolyMulVar, SparsePoly.symbolSize, B, erStepB])
              (by dsimp only [B, erStepB]; omega)) fun b3 _ _ hP =>
              pcToCanonMono b3 hP c hsame1
                (by dsimp only [N, B, erStepB]; simp only [List.length_cons, List.length_nil]; omega))
        (by
          simp only [List.length_cons, List.length_nil]
          have hlo : 24 ≤ (cnfSize cnf + 4) * (cnfSize cnf + 6) := by nlinarith
          omega) (le_refl _)
    else if hc2 : c = [⟨z, false⟩, l2] then
      have hspGate_comm : PNP.PolynomialCalculusPHP.sparsePolyToMvPoly spGate =
          MvPolynomial.X zT - MvPolynomial.X p2 * MvPolynomial.X p1 := by
        rw [hspGate_alg, mul_comm (MvPolynomial.X p1) (MvPolynomial.X p2)]
      have hsame2 : ∀ w, w ∈ [zT, n2] ↔ w ∈ mC := fun w => by
        dsimp only [mC, zT, n2, pcrLitIdx]
        rw [hc2]
        simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_map, mem_canonClause]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨⟨z, false⟩, Or.inl rfl, rfl⟩
          · exact ⟨l2, Or.inr rfl, rfl⟩
        · rintro ⟨l, rfl | rfl, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
      pcOutWeaken
        (pcOutSeq (pcPushAx b gateIdx hgate_ax spGate hspGate hB_gate) fun b1 hm1 _ hG =>
          pcOutSeq (pcPushAx b1 (twinAxIdx l2.var) (hTwin_ax l2.var) (spTwin l2.var)
            (hspTwin l2.var) (hB_twin l2.var)) fun b2 hm2 _ hT =>
            pcOutSeq (pcPairTseitin b2 (hm2 _ _ hG) hspGate_comm hT (hspTwin_alg l2)
              (by simp [spGate, PNP.PolynomialCalculusPHP.sparsePolyMulVar, SparsePoly.symbolSize, B, erStepB])
              (by simp [spTwin, PNP.PolynomialCalculusPHP.sparsePolyMulVar, SparsePoly.symbolSize, B, erStepB])
              (by dsimp only [B, erStepB]; omega)) fun b3 _ _ hP =>
              pcToCanonMono b3 hP c hsame2
                (by dsimp only [N, B, erStepB]; simp only [List.length_cons, List.length_nil]; omega))
        (by
          simp only [List.length_cons, List.length_nil]
          have hlo : 24 ≤ (cnfSize cnf + 4) * (cnfSize cnf + 6) := by nlinarith
          omega) (le_refl _)
    else
      have hc3 : c = [⟨z, true⟩, l1.neg, l2.neg] := by
        have htc := res.2.2.2; dsimp only [tseitinAndClauses] at htc
        rcases List.mem_cons.mp htc with h | h
        · exact False.elim (hc1 h)
        · rcases List.mem_cons.mp h with h | h
          · exact False.elim (hc2 h)
          · exact List.mem_singleton.mp h
      have hsame3 : ∀ w, w ∈ [zF, p1, p2] ↔ w ∈ mC := fun w => by
        dsimp only [mC, zF, p1, p2, pcrLitIdx]
        rw [hc3]
        simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_map, mem_canonClause]
        constructor
        · rintro (rfl | rfl | rfl)
          · exact ⟨⟨z, true⟩, Or.inl rfl, by rfl⟩
          · exact ⟨l1.neg, Or.inr (Or.inl rfl), by simp [Lit.neg, pcrLitIdx]⟩
          · exact ⟨l2.neg, Or.inr (Or.inr rfl), by simp [Lit.neg, pcrLitIdx]⟩
        · rintro ⟨l, rfl | rfl | rfl, rfl⟩
          · exact Or.inl (by rfl)
          · exact Or.inr (Or.inl (by simp [Lit.neg, pcrLitIdx]))
          · exact Or.inr (Or.inr (by simp [Lit.neg, pcrLitIdx]))
      have hspTwinZ : PNP.PolynomialCalculusPHP.sparsePolyToMvPoly (spTwin z) =
          MvPolynomial.X zT + MvPolynomial.X zF - 1 := by
        simp only [spTwin, zT, zF, PNP.PolynomialCalculusPHP.sparsePolyToMvPoly, SparsePoly.evalHom,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, map_one, one_mul,
          map_neg, neg_one_mul, List.prod_cons, List.prod_nil, mul_one]
        ring
      pcOutWeaken
        (pcOutSeq (pcPushAx b gateIdx hgate_ax spGate hspGate hB_gate) fun b1 hm1 _ hG =>
          pcOutSeq (pcPushAx b1 (twinAxIdx z) (hTwin_ax z) (spTwin z)
            (hspTwin z) (hB_twin z)) fun b2 hm2 _ hTz =>
            pcOutSeq (pcBwdTseitin b2 (hm2 _ _ hG) hspGate_alg hTz hspTwinZ
              (by simp [spGate, SparsePoly.symbolSize, B, erStepB])
              (by simp [spTwin, SparsePoly.symbolSize, B, erStepB])
              (by dsimp only [B, erStepB]; omega)) fun b3 _ _ hP =>
              pcToCanonMono b3 hP c hsame3
                (by dsimp only [N, B, erStepB]; simp only [List.length_cons, List.length_nil]; omega))
        (by
          simp only [List.length_cons, List.length_nil]
          have hlo : 24 ≤ (cnfSize cnf + 4) * (cnfSize cnf + 6) := by nlinarith
          omega) (le_refl _)

private noncomputable def emitExtPCWeaken {R : Type} [CommRing R] {N cnfS : Nat}
    {axioms : List (AlgCircuit R (2 * N))} (b : PCBuilder R axioms)
    (c1 c2 : Clause N) (hsub : ∀ l ∈ c1, l ∈ c2)
    {i1 : Nat} (hi1 : b.HasLine i1 [(1, (canonClause c1).map pcrLitIdx)]) :
    PCStepOut b (2 * N + 2) (erStepB N cnfS) [(1, (canonClause c2).map pcrLitIdx)] :=
  let B := erStepB N cnfS
  let m1 := (canonClause c1).map pcrLitIdx
  let m2 := (canonClause c2).map pcrLitIdx
  let missing := (canonClause c2).filter (fun l => !memBool l (canonClause c1))
  let ws := missing.map pcrLitIdx
  have hm1_len : m1.length ≤ 2 * N := by dsimp only [m1]; rw [List.length_map]; exact canonClause_length_le c1
  have hm2_len : m2.length ≤ 2 * N := by dsimp only [m2]; rw [List.length_map]; exact canonClause_length_le c2
  have hws_len : ws.length ≤ 2 * N := by
    have hfilt : missing.length ≤ (canonClause c2).length := List.length_filter_le _ _
    dsimp only [ws]; rw [List.length_map]; exact le_trans hfilt (canonClause_length_le c2)
  have hnd_missing : missing.Nodup := (canonClause_nodup c2).filter _
  have hnd_ws : ws.Nodup := hnd_missing.map pcrLitIdx_injective
  have hnd_m1 : m1.Nodup := (canonClause_nodup c1).map pcrLitIdx_injective
  have hnd_m2 : m2.Nodup := (canonClause_nodup c2).map pcrLitIdx_injective
  have hdisj : ∀ w, w ∈ ws → w ∉ m1 := fun w hw hm => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hw
    obtain ⟨_, hnot⟩ := List.mem_filter.mp hl
    obtain ⟨l', hl', hpl⟩ := List.mem_map.mp hm
    obtain rfl := pcrLitIdx_injective hpl
    rw [memBool_iff.mpr hl'] at hnot
    cases hnot
  have hnd_app : (ws ++ m1).Nodup :=
    List.nodup_append.mpr ⟨hnd_ws, hnd_m1, fun a ha b hb heq => hdisj a ha (heq ▸ hb)⟩
  have hsame : ∀ w, w ∈ ws ++ m1 ↔ w ∈ m2 := fun w => by
    simp only [ws, m1, m2, missing, List.mem_append, List.mem_map, List.mem_filter,
      Bool.not_eq_true']
    constructor
    · rintro (⟨l, ⟨hl2, _⟩, rfl⟩ | ⟨l, hl1, rfl⟩)
      · exact ⟨l, hl2, rfl⟩
      · exact ⟨l, (mem_canonClause c2 l).mpr (hsub l ((mem_canonClause c1 l).mp hl1)), rfl⟩
    · rintro ⟨l, hl2, rfl⟩
      by_cases hl1 : memBool l (canonClause c1) = true
      · exact Or.inr ⟨l, memBool_iff.mp hl1, rfl⟩
      · exact Or.inl ⟨l, ⟨hl2, Bool.eq_false_iff.mpr hl1⟩, rfl⟩
  have hperm : List.Perm (ws ++ m1) m2 := perm_of_nodup_same_mem hnd_app hnd_m2 hsame
  have hsym_mul : SparsePoly.symbolSize ([((1 : R), m1)] : SparsePoly R (2 * N)) + ws.length * 1 + 1 ≤ B := by
    simp only [SparsePoly.symbolSize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      B, erStepB]
    omega
  pcOutWeaken
    (pcOutSeq (pcMulVarsOut b ws hi1 hsym_mul) fun b1 _ iMul hMul =>
      have hMul' : b1.HasLine iMul [(1, ws ++ m1)] :=
        (congrArg (b1.HasLine iMul) (foldr_mulVar_mono (1 : R) ws m1)).mp hMul
      pcMonoReorder b1 hMul' m2 hperm (by dsimp only [B, erStepB]; omega))
    (by omega) (le_refl _)

private noncomputable def emitExtPCResolve {R : Type} [CommRing R] {n k : Nat}
    (cnf : CNF n) (extDefs : List (ERExtDef (n + k)))
    (b : PCBuilder R (extPCAxioms R cnf extDefs)) (v : Fin (n + k))
    (cL cR c : Clause (n + k))
    (hsL : ∀ l ∈ cL, l = ⟨v, true⟩ ∨ l ∈ c) (hsR : ∀ l ∈ cR, l = ⟨v, false⟩ ∨ l ∈ c)
    {iL iR : Nat}
    (hL : b.HasLine iL [(1, (canonClause cL).map pcrLitIdx)])
    (hR : b.HasLine iR [(1, (canonClause cR).map pcrLitIdx)]) :
    PCStepOut b (8 * (n + k) + 12) (erStepB (n + k) (cnfSize cnf))
      [(1, (canonClause c).map pcrLitIdx)] :=
  let N := n + k
  let B := erStepB N (cnfSize cnf)
  if hvt : memBool ⟨v, true⟩ c = true then
    have hsubL : ∀ l ∈ cL, l ∈ c := fun l hl => by
      rcases hsL l hl with rfl | hc
      · exact memBool_iff.mp hvt
      · exact hc
    pcOutWeaken (emitExtPCWeaken b cL c hsubL hL) (by omega) (le_refl _)
  else if hvf : memBool ⟨v, false⟩ c = true then
    have hsubR : ∀ l ∈ cR, l ∈ c := fun l hl => by
      rcases hsR l hl with rfl | hc
      · exact memBool_iff.mp hvf
      · exact hc
    pcOutWeaken (emitExtPCWeaken b cR c hsubR hR) (by omega) (le_refl _)
  else
    let cLt : Clause N := ⟨v, true⟩ :: c
    let cRf : Clause N := ⟨v, false⟩ :: c
    have hsubLt : ∀ l ∈ cL, l ∈ cLt := fun l hl => by
      rcases hsL l hl with rfl | hc
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ hc
    have hsubRf : ∀ l ∈ cR, l ∈ cRf := fun l hl => by
      rcases hsR l hl with rfl | hc
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ hc
    let mC := (canonClause c).map pcrLitIdx
    have hmC_len : mC.length ≤ 2 * N := by
      dsimp only [mC]; rw [List.length_map]; exact canonClause_length_le c
    let vT := PNP.AlgebraicProofCore.pcrVar v true
    let vF := PNP.AlgebraicProofCore.pcrVar v false
    have hvF_mem : vF ∈ (canonClause cLt).map pcrLitIdx := by
      refine List.mem_map.mpr ⟨⟨v, true⟩, (mem_canonClause cLt _).mpr List.mem_cons_self, rfl⟩
    have hvT_mem : vT ∈ (canonClause cRf).map pcrLitIdx := by
      refine List.mem_map.mpr ⟨⟨v, false⟩, (mem_canonClause cRf _).mpr List.mem_cons_self, rfl⟩
    have hmLt_eq : PNP.PolynomialCalculusPHP.sparsePolyToMvPoly
        ([((1 : R), (canonClause cLt).map pcrLitIdx)]) =
        MvPolynomial.X vF * PNP.PolynomialCalculusPHP.sparsePolyToMvPoly [(1, mC)] := by
      have hnd1 : ((canonClause cLt).map pcrLitIdx).Nodup :=
        (canonClause_nodup cLt).map pcrLitIdx_injective
      have hvF_nin : vF ∉ mC := fun hm => by
        obtain ⟨l, hl, hpl⟩ := List.mem_map.mp hm
        have hl_eq : l = ⟨v, true⟩ := pcrLitIdx_injective hpl
        subst hl_eq
        exact hvt (memBool_iff.mpr ((mem_canonClause c _).mp hl))
      have hnd2 : (vF :: mC).Nodup :=
        List.nodup_cons.mpr ⟨hvF_nin, (canonClause_nodup c).map pcrLitIdx_injective⟩
      have hsame : ∀ w, w ∈ (canonClause cLt).map pcrLitIdx ↔ w ∈ vF :: mC := fun w => by
        dsimp only [mC, cLt]
        simp only [List.mem_map, mem_canonClause, List.mem_cons]
        constructor
        · rintro ⟨l, rfl | hl, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨l, hl, rfl⟩
        · rintro (rfl | ⟨l, hl, rfl⟩)
          · exact ⟨⟨v, true⟩, Or.inl rfl, rfl⟩
          · exact ⟨l, Or.inr hl, rfl⟩
      have hperm := perm_of_nodup_same_mem hnd1 hnd2 hsame
      rw [sparsePolyToMvPoly_mono_perm hperm]
      simp only [PNP.PolynomialCalculusPHP.sparsePolyToMvPoly, SparsePoly.evalHom, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero, map_one, one_mul, List.prod_cons]
    have hmRf_eq : PNP.PolynomialCalculusPHP.sparsePolyToMvPoly
        ([((1 : R), (canonClause cRf).map pcrLitIdx)]) =
        MvPolynomial.X vT * PNP.PolynomialCalculusPHP.sparsePolyToMvPoly [(1, mC)] := by
      have hnd1 : ((canonClause cRf).map pcrLitIdx).Nodup :=
        (canonClause_nodup cRf).map pcrLitIdx_injective
      have hvT_nin : vT ∉ mC := fun hm => by
        obtain ⟨l, hl, hpl⟩ := List.mem_map.mp hm
        have hl_eq : l = ⟨v, false⟩ := pcrLitIdx_injective hpl
        subst hl_eq
        exact hvf (memBool_iff.mpr ((mem_canonClause c _).mp hl))
      have hnd2 : (vT :: mC).Nodup :=
        List.nodup_cons.mpr ⟨hvT_nin, (canonClause_nodup c).map pcrLitIdx_injective⟩
      have hsame : ∀ w, w ∈ (canonClause cRf).map pcrLitIdx ↔ w ∈ vT :: mC := fun w => by
        dsimp only [mC, cRf]
        simp only [List.mem_map, mem_canonClause, List.mem_cons]
        constructor
        · rintro ⟨l, rfl | hl, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨l, hl, rfl⟩
        · rintro (rfl | ⟨l, hl, rfl⟩)
          · exact ⟨⟨v, false⟩, Or.inl rfl, rfl⟩
          · exact ⟨l, Or.inr hl, rfl⟩
      have hperm := perm_of_nodup_same_mem hnd1 hnd2 hsame
      rw [sparsePolyToMvPoly_mono_perm hperm]
      simp only [PNP.PolynomialCalculusPHP.sparsePolyToMvPoly, SparsePoly.evalHom, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero, map_one, one_mul, List.prod_cons]
    let twinIdx := (liftCNF k cnf).length + v.val
    let allAxs := extPCAxioms R cnf extDefs
    have htwin_ax : twinIdx < allAxs.length := by
      simp only [allAxs, extPCAxioms, twinIdx, List.length_append, List.length_map,
        List.length_finRange]
      omega
    have htwin_eq : allAxs[twinIdx]'htwin_ax = pcrTwinCircuit R v := by
      simp only [allAxs, extPCAxioms, twinIdx]
      rw [List.getElem_append_left (by
          simp only [List.length_append, List.length_map, List.length_finRange]; omega),
        List.getElem_append_right (by simp only [List.length_map]; omega)]
      have hsub : (liftCNF k cnf).length + v.val - ((liftCNF k cnf).map (pcrClauseCircuit R)).length = v.val := by
        simp only [List.length_map]; omega
      simp only [hsub, List.getElem_map, List.getElem_finRange]
      congr 1
    let spTwin : SparsePoly R (2 * N) := [(1, [vT]), (1, [vF]), (-1, [])]
    have hspTwin : PNP.PolynomialCalculusPHP.sparsePolyToMvPoly spTwin =
        (allAxs[twinIdx]'htwin_ax).toMvPoly := by
      rw [htwin_eq, pcrTwinCircuit_toMvPoly]
      simp only [spTwin, vT, vF, PNP.AlgebraicProofCore.twinBoolAx,
        PNP.PolynomialCalculusPHP.sparsePolyToMvPoly, SparsePoly.evalHom, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero, map_one, one_mul, map_neg,
        neg_one_mul, List.prod_cons, List.prod_nil, mul_one]
      ring
    pcOutWeaken
      (pcOutSeq (emitExtPCWeaken b cL cLt hsubLt hL) fun b1 hm1 iLt hLt =>
        pcOutSeq (emitExtPCWeaken b1 cR cRf hsubRf (hm1 _ _ hR)) fun b2 hm2 iRf hRf =>
          pcOutSeq (pcPushAx b2 twinIdx htwin_ax spTwin hspTwin (by
              simp [spTwin, SparsePoly.symbolSize, B, erStepB])) fun b3 hm3 iTw hTw =>
            pcOutSeq (pcMulVarsOut b3 mC hTw (by
                simp only [spTwin, SparsePoly.symbolSize, List.map_cons, List.map_nil,
                  List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, B, erStepB]
                omega)) fun b4 hm4 iTwM hTwM =>
              pcOutSeq (pcPushLinComb b4 1 1 (hm4 _ _ (hm3 _ _ (hm2 _ _ hLt)))
                  (hm4 _ _ (hm3 _ _ hRf))
                  [(1, (canonClause cLt).map pcrLitIdx), (1, (canonClause cRf).map pcrLitIdx)]
                  (by
                    simp only [PNP.PolynomialCalculusPHP.sparsePolyToMvPoly, SparsePoly.evalHom,
                      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, map_one,
                      one_mul, one_smul])
                  (by
                    simp only [SparsePoly.symbolSize, List.map_cons, List.map_nil, List.sum_cons,
                      List.sum_nil, List.length_map]
                    have h1 := canonClause_length_le cLt
                    have h2 := canonClause_length_le cRf
                    dsimp only [B, erStepB]; omega)) fun b5 hm5 iSum hSum =>
                pcPushLinComb b5 1 (-1) hSum (hm5 _ _ hTwM) [(1, mC)]
                  (by
                    have hfold : PNP.PolynomialCalculusPHP.sparsePolyToMvPoly
                        (mC.foldr PNP.PolynomialCalculusPHP.sparsePolyMulVar spTwin) =
                        (mC.map MvPolynomial.X).prod * (MvPolynomial.X vT + MvPolynomial.X vF - 1) := by
                      clear * -
                      induction mC with
                      | nil =>
                          simp only [List.foldr_nil, List.map_nil, List.prod_nil, one_mul, spTwin,
                            PNP.PolynomialCalculusPHP.sparsePolyToMvPoly, SparsePoly.evalHom,
                            List.map_cons, List.sum_cons, List.sum_nil, add_zero, map_one, one_mul,
                            map_neg, neg_one_mul, List.prod_cons, mul_one]
                          ring
                      | cons u us ih =>
                          rw [List.foldr_cons, PNP.PolynomialCalculusPHP.sparsePolyToMvPoly_mulVar, ih]
                          simp only [List.map_cons, List.prod_cons]
                          ring
                    rw [hfold]
                    simp only [PNP.PolynomialCalculusPHP.sparsePolyToMvPoly, SparsePoly.evalHom,
                      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, map_one,
                      one_mul, one_smul, neg_smul] at hmLt_eq hmRf_eq ⊢
                    rw [hmLt_eq, hmRf_eq]
                    ring)
                  (by
                    have hcc := canonClause_length_le c
                    simp only [SparsePoly.symbolSize, List.map_cons, List.map_nil, List.sum_cons,
                      List.sum_nil, List.length_map, mC, B, erStepB] at hcc ⊢
                    omega))
      (by omega) (le_refl _)

private theorem erStepB_bound_sum {R : Type} [CommRing R] {N cnfS : Nat}
    (sfx : List (PNP.PolynomialCalculusPHP.PCLine R (2 * N)))
    (hsym : ∀ l ∈ sfx, l.poly.symbolSize + 1 ≤ erStepB N cnfS) :
    (sfx.map fun l => l.poly.symbolSize + 1).sum ≤ sfx.length * erStepB N cnfS := by
  induction sfx with
  | nil => simp
  | cons l ls ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      exact Nat.add_le_add (ih (fun x hx => hsym x (List.mem_cons_of_mem l hx)))
        (hsym l List.mem_cons_self)

private noncomputable def erStepsToExtPCLoop {R : Type} [CommRing R] {n k : Nat}
    (cnf : CNF n) (extDefs : List (ERExtDef (n + k))) (hLen : extDefs.length = k) :
    (ss : List (DAGResStep (n + k))) → (hne : ss ≠ []) → (prev : List (Clause (n + k))) →
    dagStepsValid (erExtendedCNF cnf extDefs) prev ss = true →
    (b : PCBuilder R (extPCAxioms R cnf extDefs)) →
    (idxMap : Nat → Nat) →
    (∀ i c, prev[i]? = some c → b.HasLine (idxMap i) [(1, (canonClause c).map pcrLitIdx)]) →
    PCStepOut b (ss.length * ((cnfSize cnf + 4) * (cnfSize cnf + 6) + 8 * (n + k) + 45))
      (erStepB (n + k) (cnfSize cnf)) [(1, (canonClause (ss.getLast hne).clause).map pcrLitIdx)]
  | [], hne, _, _, _, _, _ => False.elim (hne rfl)
  | s :: rest, hne, prev, hv, b, idxMap, hMap =>
      let K := (cnfSize cnf + 4) * (cnfSize cnf + 6) + 8 * (n + k) + 45
      have hv' := Bool.and_eq_true_iff.mp hv
      let stepOut : PCStepOut b K (erStepB (n + k) (cnfSize cnf))
          [(1, (canonClause s.clause).map pcrLitIdx)] :=
        match s with
        | .axiomClause c =>
            have hc : c ∈ erExtendedCNF cnf extDefs := by
              have h1 := hv'.1
              exact of_decide_eq_true h1
            pcOutWeaken (emitExtPCAx cnf extDefs hLen b c hc) (by dsimp only [K]; omega) (le_refl _)
        | .weaken idx c =>
            have hprev : ∃ c0, prev[idx]? = some c0 ∧ (∀ l ∈ c0, l ∈ c) := by
              have h1 := hv'.1
              dsimp only [DAGResStep.isValid] at h1
              cases hp : prev[idx]? with
              | none => rw [hp] at h1; cases h1
              | some c0 =>
                  rw [hp, List.all_eq_true] at h1
                  exact ⟨c0, rfl, fun l hl => of_decide_eq_true (h1 l hl)⟩
            let c0 := prev[idx]?.getD []
            have hc0_eq : prev[idx]? = some c0 := by
              obtain ⟨x, hx, _⟩ := hprev; dsimp only [c0]; rw [hx]; rfl
            have hsub0 : ∀ l ∈ c0, l ∈ c := by
              obtain ⟨x, hx, hsubx⟩ := hprev; rw [hc0_eq] at hx
              injection hx with heq; subst heq; exact hsubx
            pcOutWeaken (emitExtPCWeaken b c0 c hsub0 (hMap idx c0 hc0_eq))
              (by dsimp only [K]; omega) (le_refl _)
        | .resolve v iL iR c =>
            have hres : ∃ cL cR, prev[iL]? = some cL ∧ prev[iR]? = some cR ∧
                (∀ l ∈ cL, l = ⟨v, true⟩ ∨ l ∈ c) ∧ (∀ l ∈ cR, l = ⟨v, false⟩ ∨ l ∈ c) := by
              have h1 := hv'.1
              dsimp only [DAGResStep.isValid] at h1
              cases hpL : prev[iL]? with
              | none => rw [hpL] at h1; cases h1
              | some cL =>
                  cases hpR : prev[iR]? with
                  | none => rw [hpL, hpR] at h1; cases h1
                  | some cR =>
                      rw [hpL, hpR] at h1
                      simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
                        decide_eq_true_eq] at h1
                      exact ⟨cL, cR, rfl, rfl, h1.1.2, h1.2⟩
            let cL := prev[iL]?.getD []; let cR := prev[iR]?.getD []
            have hpL : prev[iL]? = some cL := by
              obtain ⟨x, _, hx, _⟩ := hres; dsimp only [cL]; rw [hx]; rfl
            have hpR : prev[iR]? = some cR := by
              obtain ⟨_, y, _, hy, _⟩ := hres; dsimp only [cR]; rw [hy]; rfl
            have hsL : ∀ l ∈ cL, l = ⟨v, true⟩ ∨ l ∈ c := by
              obtain ⟨x, _, hx, _, hsx, _⟩ := hres; rw [hpL] at hx
              injection hx with h; subst h; exact hsx
            have hsR : ∀ l ∈ cR, l = ⟨v, false⟩ ∨ l ∈ c := by
              obtain ⟨_, y, _, hy, _, hsy⟩ := hres; rw [hpR] at hy
              injection hy with h; subst h; exact hsy
            pcOutWeaken (emitExtPCResolve cnf extDefs b v cL cR c hsL hsR
              (hMap iL cL hpL) (hMap iR cR hpR)) (by dsimp only [K]; omega) (le_refl _)
      match rest with
      | [] =>
          pcOutWeaken stepOut (by simp [K]) (le_refl _)
      | s' :: rest' =>
          have hlast_eq : ((s :: s' :: rest').getLast hne) =
              ((s' :: rest').getLast (by simp)) := List.getLast_cons (by simp)
          let comb := pcOutSeq stepOut fun b1 hmono i1 hi1 =>
            let nextIdxMap : Nat → Nat := fun i => if i = prev.length then i1 else idxMap i
            let prev' := prev ++ [s.clause]
            have hNextMap : ∀ i c, prev'[i]? = some c →
                b1.HasLine (nextIdxMap i) [(1, (canonClause c).map pcrLitIdx)] := fun i c hic => by
              dsimp only [prev'] at hic
              by_cases hi : i < prev.length
              · have hne_len : i ≠ prev.length := by omega
                rw [List.getElem?_append_left hi] at hic
                simpa only [nextIdxMap, hne_len, ↓reduceIte] using hmono _ _ (hMap i c hic)
              · have hlt : i < (prev ++ [s.clause]).length := by
                  by_contra hge
                  rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hic
                  cases hic
                have hieq : i = prev.length := by
                  simp only [List.length_append, List.length_singleton] at hlt; omega
                subst hieq
                rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                  List.getElem?_cons_zero] at hic
                injection hic with heq; subst heq
                simpa only [nextIdxMap, ↓reduceIte] using hi1
            erStepsToExtPCLoop cnf extDefs hLen (s' :: rest') (by simp)
              (prev ++ [s.clause]) hv'.2 b1 nextIdxMap hNextMap
          { out := comb.out
            sfx := comb.sfx
            eq_app := comb.eq_app
            len_le := by
              have hlen := comb.len_le
              dsimp only [K] at hlen
              simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hlen ⊢
              omega
            sym_le := comb.sym_le
            idx := comb.idx
            has := by rw [hlast_eq]; exact comb.has }

/-- **`ER ≤_p ExtPC_R`:** `ExtPC_R` polynomially simulates Tseitin Extended Resolution (`erSystem`)
over every nontrivial commutative ring `R`, preserving `extDefs` identically. -/
theorem er_p_simulates_in_extPC (R : Type) [CommRing R] [Nontrivial R] :
    PSimulates (extPCCNFSystem R) erSystem := by
  refine ⟨2048, 4, fun {n cnf} π => ?_⟩
  change ERProof cnf at π
  let b0 : PCBuilder R (extPCAxioms R cnf π.extDefs) := ⟨[], trivial⟩
  let loop := erStepsToExtPCLoop cnf π.extDefs π.extLen π.resProof.steps π.resProof.nonempty
    [] π.resProof.valid b0 (fun _ => 0) (fun _ _ h => by simp at h)
  have hgoal : (canonClause (π.resProof.steps.getLast π.resProof.nonempty).clause).map pcrLitIdx =
      ([] : List (Fin (2 * (n + π.extCount)))) := by
    rw [π.resProof.last_nil, canonClause_nil]; rfl
  let finLine : PNP.PolynomialCalculusPHP.PCLine R (2 * (n + π.extCount)) :=
    { rule := .linCombStep 1 0 loop.idx loop.idx, poly := [(1, [])] }
  have hfinVal : finLine.Valid (extPCAxioms R cnf π.extDefs)
      ([] ++ loop.out.lines.map PNP.PolynomialCalculusPHP.PCLine.poly) := by
    refine ⟨by simpa using loop.has.1, by simpa using loop.has.1, ?_⟩
    simp only [finLine, List.nil_append, List.getElem_map]
    rw [loop.has.2, hgoal]
    simp [Algebra.smul_def]
  let pushed := loop.out.push finLine hfinVal
  let pcPf : PNP.PolynomialCalculusPHP.PCProof R (extPCAxioms R cnf π.extDefs) :=
    { lines := pushed.1.1.lines
      valid := pushed.1.1.valid
      nonempty := by rw [pushed.2.2.1]; simp
      derives_one := by
        simp only [pushed.2.2.1, List.getLast_append_singleton, finLine,
          PNP.PolynomialCalculusPHP.sparsePolyToMvPoly, SparsePoly.evalHom, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, add_zero, map_one, one_mul, List.prod_nil] }
  let π' : ExtPCProof R cnf :=
    { extCount := π.extCount
      extDefs := π.extDefs
      extLen := π.extLen
      extValid := π.extValid
      pcProof := pcPf }
  refine ⟨π', ?_⟩
  change π'.size ≤ 2048 * (π.size + cnfSize cnf + n + 2) ^ 4
  dsimp only [π', ExtPCProof.size, pcPf, PNP.PolynomialCalculusPHP.PCProof.size]
  have heq : pushed.1.1.lines = loop.sfx ++ [finLine] := by
    rw [pushed.2.2.1, loop.eq_app]; rfl
  rw [heq, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  have hfin_sym : finLine.poly.symbolSize + 1 = 2 := by
    simp [finLine, SparsePoly.symbolSize]
  have hsum_bd := erStepB_bound_sum loop.sfx loop.sym_le
  set Z := π.size + cnfSize cnf + n + 2
  have hZ2 : 2 ≤ Z := by dsimp only [Z]; omega
  have hExt : π.extCount ≤ Z := by
    have : π.extCount ≤ π.size := by dsimp only [ERProof.size]; omega
    omega
  have hSteps : π.resProof.steps.length ≤ Z := by
    have : π.resProof.steps.length ≤ π.size := by
      dsimp only [ERProof.size, DAGResProof.size]; omega
    omega
  have hCnf : cnfSize cnf ≤ Z := by dsimp only [Z]; omega
  have hn : n ≤ Z := by dsimp only [Z]; omega
  have hB_bd : erStepB (n + π.extCount) (cnfSize cnf) ≤ 32 * Z := by
    dsimp only [erStepB]; omega
  have hK_bd : (cnfSize cnf + 4) * (cnfSize cnf + 6) + 8 * (n + π.extCount) + 45 ≤ 32 * Z ^ 2 := by
    have h1 : cnfSize cnf + 4 ≤ 3 * Z := by omega
    have h2 : cnfSize cnf + 6 ≤ 4 * Z := by omega
    have hZ4 : 4 ≤ Z ^ 2 := by nlinarith
    calc (cnfSize cnf + 4) * (cnfSize cnf + 6) + 8 * (n + π.extCount) + 45
        ≤ 3 * Z * (4 * Z) + 16 * Z + 45 := by nlinarith
      _ = 12 * Z ^ 2 + 16 * Z + 45 := by ring
      _ ≤ 12 * Z ^ 2 + 8 * Z ^ 2 + 12 * Z ^ 2 := by nlinarith
      _ ≤ 32 * Z ^ 2 := by nlinarith
  have hlen_bd : loop.sfx.length ≤ 32 * Z ^ 3 := by
    calc loop.sfx.length
        ≤ π.resProof.steps.length *
            ((cnfSize cnf + 4) * (cnfSize cnf + 6) + 8 * (n + π.extCount) + 45) := loop.len_le
      _ ≤ Z * (32 * Z ^ 2) := Nat.mul_le_mul hSteps hK_bd
      _ = 32 * Z ^ 3 := by ring
  have hprod_bd : (loop.sfx.map fun l => l.poly.symbolSize + 1).sum ≤ 1024 * Z ^ 4 := by
    calc (loop.sfx.map fun l => l.poly.symbolSize + 1).sum
        ≤ loop.sfx.length * erStepB (n + π.extCount) (cnfSize cnf) := hsum_bd
      _ ≤ (32 * Z ^ 3) * (32 * Z) := Nat.mul_le_mul hlen_bd hB_bd
      _ = 1024 * Z ^ 4 := by ring
  have hZ16 : 16 ≤ Z ^ 4 := by nlinarith
  have hZ_Z4 : Z ≤ Z ^ 4 := by nlinarith
  rw [hfin_sym]
  omega

/-- **`EF ≤_p ExtPC_R`:** `ExtPC_R` polynomially simulates Extended Frege (`efSymbolSystem`) over
every nontrivial commutative ring `R`. -/
theorem ef_p_simulates_in_extPC (R : Type) [CommRing R] [Nontrivial R] :
    PSimulates (extPCCNFSystem R) PNP.ExtendedResAndPR.efSymbolSystem :=
  pSimulates_trans (er_p_simulates_in_extPC R) er_p_simulates_ef


end PNP.ExtendedPolynomialCalculus
