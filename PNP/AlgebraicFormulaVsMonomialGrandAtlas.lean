/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.GrigorievHirschPHPFormulaProof
import PNP.ExtendedPolynomialCalculusEquiv
import PNP.RestrictedVsGeneralIPSSeparations
import PNP.BCIPPebblingNSVsPCExponentialSep

/-!
# Algebraic Formula vs. Monomial Proof Complexity Grand Atlas

This module establishes the general-ring polynomial simulation `ExtPC_R ≤_p IPS_LIN,R ≤_p IPS_R`
(`ips_lin_p_simulates_extPC`, `ips_p_simulates_extPC`) and synthesizes the full algebraic
formula-size versus monomial-size proof complexity landscape
(`algebraic_formula_vs_monomial_grand_atlas`):

1. **Direct `ExtPC_R → IPS_LIN,R / IPS_R` Compilation (`Section 1`):**
   - Realizes every Boolean extension gate `z_j ↔ ℓ_{1,j} · ℓ_{2,j}` and twin literal `x̄_v ↔ 1 - x_v`
     of an `ExtPCProof R cnf` refutation as `PureInX` wires over `InitIPSBuilder`, inductively
     maintaining the `LinearInYZ` Boolean constraint `z_j^2 - z_j = ℓ_2^2(ℓ_1^2 - ℓ_1) + ℓ_1(ℓ_2^2 - ℓ_2)`.
   - Compiles every Polynomial Calculus step into `LinearInYZ` wires using `≤ 5` gates per line and
     extracts both an `IPSProof R` (`O(π.size)` gates) and a `LinearIPSProof R` (`O(π.size^2)` size)
     via `extractIPSAndLinearIPS` over every nontrivial commutative ring `R`.
2. **Unified Algebraic Formula vs. Monomial Grand Atlas (`Section 2`):**
   - Synthesizes the full simulation and strict separation lattice across:
     * `NS_F ⊊_p PC_F ≤_p PCR_F ⊊_p ExtPC_F ≤_p IPS_LIN,F ≤_p IPS_F` over every `[Field F]`,
     * Extension-free `PC_F ⊊_p AlgFrege_F ≤_p IPS_LIN,F ≤_p IPS_F` over `[Field F] [CharZero F]`
       via `grigoriev_hirsch_php_poly_algFrege`,
     * `DAG-Frege ≤_p AlgFrege_R` and `ExtPC_{ZMod 2} ≡_p EF`,
     * The `ℚ`-restricted `IPS_LIN` hierarchy (`fstw_restricted_ips_hierarchy_atlas`), and
     * The general `IPS` propositional simulation and Valiant `VNP` vs `VP` bridge (`ips_hierarchy_synthesis`).

## References and Provenance

- Algebraic and Polynomial Calculus design patterns build on `cslib-community/cslib-frontier`
  (`CslibFrontier/Logics/Propositional/Algebraic/PolynomialCalculus/*`, `Nullstellensatz/*`)
  and `open-goat/pequalnp-proofs` (`Defs/ProofComplexity.lean`, `ProofComplexity/Helpers/L109.lean`).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

namespace PNP.AlgebraicFormulaVsMonomialGrandAtlas

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.OptimalProofSystems
open PNP.BussFregePHP
open PNP.IdealProofSystem
open PNP.ExtendedResAndPR hiding liftLit liftClause liftCNF
open PNP.FregeTreeAndLogDepth
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.AlgebraicEquationalFrege
open PNP.GrigorievHirschPHPFormulaProof
open PNP.ExtendedPolynomialCalculus
open PNP.FunctionalLowerBoundMethodIPS
open PNP.RestrictedVsGeneralIPSSeparations

/-! ## Section 1: Direct `ExtPC_R → IPS_LIN,R / IPS_R` Compilation Over Arbitrary Rings -/

private theorem ipsAxiomSub_lt_eval_ext {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (axioms : List (AlgCircuit R n)) (ι : R →+* S) (x : Fin n → S) (v : Fin n) :
    (ipsAxiomSub R axioms ⟨v.val, by omega⟩).evalHom ι x = x v := by
  dsimp only [ipsAxiomSub]
  simp only [v.isLt, ↓reduceDIte, Fin.eta, AlgCircuit.evalHom_var]

private theorem ipsAxiomSub_mid_eval_ext {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (axioms : List (AlgCircuit R n)) (ι : R →+* S) (x : Fin n → S)
    (k : Nat) (hk : k < axioms.length) :
    (ipsAxiomSub R axioms ⟨n + k, by omega⟩).evalHom ι x = axioms[k].evalHom ι x := by
  dsimp only [ipsAxiomSub]
  have h1 : ¬ (n + k < n) := by omega
  have h2 : n + k < n + axioms.length := by omega
  simp only [h1, ↓reduceDIte, h2]
  have hidx : (⟨n + k - n, by omega⟩ : Fin axioms.length) = ⟨k, hk⟩ :=
    Fin.ext (by dsimp only; omega)
  exact congrArg (fun j : Fin axioms.length => axioms[j.val].evalHom ι x) hidx

private theorem ipsAxiomSub_right_eval_ext {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (axioms : List (AlgCircuit R n)) (ι : R →+* S) (x : Fin n → S) (i : Fin n) :
    (ipsAxiomSub R axioms ⟨n + axioms.length + i.val, by omega⟩).evalHom ι x =
      x i ^ 2 - x i := by
  dsimp only [ipsAxiomSub]
  have h1 : ¬ (n + axioms.length + i.val < n) := by omega
  have h2 : ¬ (n + axioms.length + i.val < n + axioms.length) := by omega
  simp only [h1, ↓reduceDIte, h2]
  have hidx : (⟨n + axioms.length + i.val - (n + axioms.length), by omega⟩ : Fin n) = i :=
    Fin.ext (by dsimp only; omega)
  rw [hidx, evalHom_boolAxiomCircuit]

private theorem cnfToPolySystem_length_le_ext {R : Type} [CommRing R] {n : Nat}
    (cnf : CNF n) : (cnfToPolySystem R cnf).length ≤ cnfSize cnf := by
  dsimp only [cnfToPolySystem]
  rw [List.length_map]
  induction cnf with
  | nil => exact Nat.zero_le _
  | cons _ tl ih =>
      simp only [List.length_cons, cnfSize]
      omega

private def emitOneSubList {R : Type} [CommRing R] {N : Nat} :
    AlgBuilder R N → List Nat → AlgBuilder R N × List Nat
  | b, [] => (b, [])
  | b, w :: ws =>
      let s1 := b.emitOneSub w
      let s2 := emitOneSubList s1.1 ws
      (s2.1, s1.2 :: s2.2)

@[simp] private theorem emitOneSubList_length {R : Type} [CommRing R] {N : Nat} :
    ∀ (b : AlgBuilder R N) (ws : List Nat), (emitOneSubList b ws).2.length = ws.length
  | _, [] => rfl
  | b, _ :: ws => by
      dsimp only [emitOneSubList, List.length_cons]
      rw [emitOneSubList_length _ ws]

private theorem emitOneSubList_spec {R : Type} [CommRing R] {N : Nat} :
    ∀ (ws : List Nat) {b : AlgBuilder R N},
      b.Seeded →
      (∀ w ∈ ws, w < b.gates.length) →
      b.IsPrefix (emitOneSubList b ws).1 ∧
      (emitOneSubList b ws).1.gates.length = b.gates.length + 2 * ws.length ∧
      (emitOneSubList b ws).2.length = ws.length ∧
      (∀ j (hj : j < ws.length),
        (emitOneSubList b ws).2[j]'(by rw [emitOneSubList_length]; exact hj) <
          (emitOneSubList b ws).1.gates.length) ∧
      (∀ j (hj : j < ws.length) {S : Type} [CommRing S] (ι : R →+* S) (xyz : Fin N → S),
        (emitOneSubList b ws).1.evalWire ι xyz
            ((emitOneSubList b ws).2[j]'(by rw [emitOneSubList_length]; exact hj)) =
          1 - b.evalWire ι xyz (ws[j]'hj))
  | [], b, _, _ => by
      refine ⟨AlgBuilder.IsPrefix.refl b, by simp [emitOneSubList], rfl, ?_, ?_⟩
      · intro j hj; exact absurd hj (Nat.not_lt_zero _)
      · intro j hj; exact absurd hj (Nat.not_lt_zero _)
  | w :: ws, b, hs, hws => by
      dsimp only [emitOneSubList]
      have hw : w < b.gates.length := hws w (List.mem_cons_self)
      have h1 := AlgBuilder.emitOneSub_spec hs w (RingHom.id R) (fun _ => 0)
      have hs1 : (b.emitOneSub w).1.Seeded := hs.mono h1.1
      have hws' : ∀ u ∈ ws, u < (b.emitOneSub w).1.gates.length := fun u hu =>
        Nat.lt_of_lt_of_le (hws u (List.mem_cons_of_mem _ hu)) h1.1.length_le
      have h2 := emitOneSubList_spec ws hs1 hws'
      refine ⟨h1.1.trans h2.1, ?_, congrArg Nat.succ h2.2.2.1, ?_, ?_⟩
      · rw [h2.2.1, h1.2.1, List.length_cons]; omega
      · intro j hj
        cases j with
        | zero =>
            change (b.emitOneSub w).2 < (emitOneSubList (b.emitOneSub w).1 ws).1.gates.length
            exact Nat.lt_of_lt_of_le h1.2.2.1 h2.1.length_le
        | succ k =>
            have hk : k < ws.length := by simp only [List.length_cons] at hj; omega
            change (emitOneSubList (b.emitOneSub w).1 ws).2[k]'(by
                rw [emitOneSubList_length]; exact hk) <
              (emitOneSubList (b.emitOneSub w).1 ws).1.gates.length
            exact h2.2.2.2.1 k hk
      · intro j hj S _ ι xyz
        cases j with
        | zero =>
            change (emitOneSubList (b.emitOneSub w).1 ws).1.evalWire ι xyz (b.emitOneSub w).2 =
              1 - b.evalWire ι xyz w
            rw [h2.1.evalWire_eq h1.2.2.1]
            exact (AlgBuilder.emitOneSub_spec hs w ι xyz).2.2.2.1
        | succ k =>
            have hk : k < ws.length := by simp only [List.length_cons] at hj; omega
            change (emitOneSubList (b.emitOneSub w).1 ws).1.evalWire ι xyz
                ((emitOneSubList (b.emitOneSub w).1 ws).2[k]'(by
                  rw [emitOneSubList_length]; exact hk)) =
              1 - b.evalWire ι xyz (ws[k]'hk)
            rw [h2.2.2.2.2 k hk ι xyz,
              h1.1.evalWire_eq (ι := ι) (x := xyz)
                (hws _ (List.mem_cons_of_mem _ (List.getElem_mem hk)))]

private theorem emitOneSubList_pure {R : Type} [CommRing R] {n m : Nat} :
    ∀ (ws : List Nat) {b : AlgBuilder R (n + m + n)},
      b.Seeded →
      (∀ w ∈ ws, w < b.gates.length ∧ PureInX b w) →
      ∀ j (hj : j < (emitOneSubList b ws).2.length),
        PureInX (emitOneSubList b ws).1 ((emitOneSubList b ws).2[j]'hj)
  | [], b, _, _, j, hj => absurd hj (by simp [emitOneSubList])
  | w :: ws, b, hs, hws, j, hj => by
      dsimp only [emitOneSubList] at hj ⊢
      have hwb := hws w List.mem_cons_self
      have h1 := AlgBuilder.emitOneSub_spec hs w (RingHom.id R) (fun _ => 0)
      have hs1 : (b.emitOneSub w).1.Seeded := hs.mono h1.1
      have hp1 : PureInX (b.emitOneSub w).1 (b.emitOneSub w).2 :=
        pureInX_emitOneSub hs hwb.2
      have hws' : ∀ u ∈ ws, u < (b.emitOneSub w).1.gates.length ∧ PureInX (b.emitOneSub w).1 u :=
        fun u hu =>
          have hub := hws u (List.mem_cons_of_mem _ hu)
          ⟨Nat.lt_of_lt_of_le hub.1 h1.1.length_le, pureInX_mono h1.1 hub.1 hub.2⟩
      have hspec := emitOneSubList_spec ws hs1 (fun u hu => (hws' u hu).1)
      cases j with
      | zero =>
          simp only [List.getElem_cons_zero]
          exact pureInX_mono hspec.1 h1.2.2.1 hp1
      | succ k =>
          simp only [List.getElem_cons_succ]
          exact emitOneSubList_pure ws hs1 hws' k (by simp only [List.length_cons] at hj; omega)

private def emitBoolZVars {R : Type} [CommRing R] (n m : Nat) :
    AlgBuilder R (n + m + n) → List (Fin n) → AlgBuilder R (n + m + n) × List Nat
  | b, [] => (b, [])
  | b, i :: is =>
      let s1 := b.emitVar ⟨n + m + i.val, by omega⟩
      let s2 := emitBoolZVars n m s1.1 is
      (s2.1, s1.2 :: s2.2)

@[simp] private theorem emitBoolZVars_length {R : Type} [CommRing R] (n m : Nat) :
    ∀ (b : AlgBuilder R (n + m + n)) (is : List (Fin n)),
      (emitBoolZVars n m b is).2.length = is.length
  | _, [] => rfl
  | b, _ :: is => by
      dsimp only [emitBoolZVars, List.length_cons]
      rw [emitBoolZVars_length n m _ is]

private theorem emitBoolZVars_spec {R : Type} [CommRing R] (n m : Nat) :
    ∀ (is : List (Fin n)) (b : AlgBuilder R (n + m + n)),
      b.IsPrefix (emitBoolZVars n m b is).1 ∧
      (emitBoolZVars n m b is).1.gates.length = b.gates.length + is.length ∧
      (emitBoolZVars n m b is).2.length = is.length ∧
      (∀ j (hj : j < is.length),
        (emitBoolZVars n m b is).2[j]'(by rw [emitBoolZVars_length]; exact hj) <
          (emitBoolZVars n m b is).1.gates.length ∧
        LinearInYZ (emitBoolZVars n m b is).1
          ((emitBoolZVars n m b is).2[j]'(by rw [emitBoolZVars_length]; exact hj))) ∧
      (∀ j (hj : j < is.length) {S : Type} [CommRing S]
        (ι : R →+* S) (xyz : Fin (n + m + n) → S),
        (emitBoolZVars n m b is).1.evalWire ι xyz
            ((emitBoolZVars n m b is).2[j]'(by rw [emitBoolZVars_length]; exact hj)) =
          xyz ⟨n + m + (is[j]'hj).val, by omega⟩)
  | [], b => by
      refine ⟨AlgBuilder.IsPrefix.refl b, by simp [emitBoolZVars], rfl, ?_, ?_⟩
      · intro j hj; exact absurd hj (Nat.not_lt_zero _)
      · intro j hj; exact absurd hj (Nat.not_lt_zero _)
  | i :: is, b => by
      dsimp only [emitBoolZVars]
      have h1 := b.emitVar_spec ⟨n + m + i.val, by omega⟩ (RingHom.id R) (fun _ => 0)
      have hl1 : LinearInYZ (b.emitVar ⟨n + m + i.val, by omega⟩).1
          (b.emitVar ⟨n + m + i.val, by omega⟩).2 := linearInYZ_emitVarZ b i
      have h2 := emitBoolZVars_spec n m is (b.emitVar ⟨n + m + i.val, by omega⟩).1
      refine ⟨h1.1.trans h2.1, ?_, congrArg Nat.succ h2.2.2.1, ?_, ?_⟩
      · rw [h2.2.1, h1.2.1, List.length_cons]; omega
      · intro j hj
        cases j with
        | zero =>
            change (b.emitVar ⟨n + m + i.val, by omega⟩).2 <
              (emitBoolZVars n m (b.emitVar ⟨n + m + i.val, by omega⟩).1 is).1.gates.length ∧
              LinearInYZ (emitBoolZVars n m (b.emitVar ⟨n + m + i.val, by omega⟩).1 is).1
                (b.emitVar ⟨n + m + i.val, by omega⟩).2
            exact ⟨Nat.lt_of_lt_of_le h1.2.2.1 h2.1.length_le,
              linearInYZ_mono h2.1 h1.2.2.1 hl1⟩
        | succ k =>
            have hk : k < is.length := by simp only [List.length_cons] at hj; omega
            change (emitBoolZVars n m (b.emitVar ⟨n + m + i.val, by omega⟩).1 is).2[k]'(by
                rw [emitBoolZVars_length]; exact hk) <
              (emitBoolZVars n m (b.emitVar ⟨n + m + i.val, by omega⟩).1 is).1.gates.length ∧
              LinearInYZ (emitBoolZVars n m (b.emitVar ⟨n + m + i.val, by omega⟩).1 is).1
                ((emitBoolZVars n m (b.emitVar ⟨n + m + i.val, by omega⟩).1 is).2[k]'(by
                  rw [emitBoolZVars_length]; exact hk))
            exact h2.2.2.2.1 k hk
      · intro j hj S _ ι xyz
        cases j with
        | zero =>
            change (emitBoolZVars n m (b.emitVar ⟨n + m + i.val, by omega⟩).1 is).1.evalWire ι xyz
                (b.emitVar ⟨n + m + i.val, by omega⟩).2 = xyz ⟨n + m + i.val, by omega⟩
            rw [h2.1.evalWire_eq h1.2.2.1]
            exact (b.emitVar_spec ⟨n + m + i.val, by omega⟩ ι xyz).2.2.2.1
        | succ k =>
            have hk : k < is.length := by simp only [List.length_cons] at hj; omega
            change (emitBoolZVars n m (b.emitVar ⟨n + m + i.val, by omega⟩).1 is).1.evalWire ι xyz
                ((emitBoolZVars n m (b.emitVar ⟨n + m + i.val, by omega⟩).1 is).2[k]'(by
                  rw [emitBoolZVars_length]; exact hk)) =
              xyz ⟨n + m + (is[k]'hk).val, by omega⟩
            exact h2.2.2.2.2 k hk ι xyz

private def extLitWire (ps ns : List Nat) {N : Nat} (l : Lit N) : Nat :=
  if l.sign then ps.getD l.var.val 0 else ns.getD l.var.val 0

private def extPCRLitWire (ps ns : List Nat) {N : Nat} (w : Fin (2 * N)) : Nat :=
  if PNP.AlgebraicProofCore.pcrPol w then
    ps.getD (PNP.AlgebraicProofCore.pcrUnvar w).val 0
  else
    ns.getD (PNP.AlgebraicProofCore.pcrUnvar w).val 0

private theorem extPCRLitWire_pcrVar (ps ns : List Nat) {N : Nat} (v : Fin N) (b : Bool) :
    extPCRLitWire ps ns (PNP.AlgebraicProofCore.pcrVar v b) =
      if b then ps.getD v.val 0 else ns.getD v.val 0 := by
  dsimp only [extPCRLitWire]
  rw [PNP.AlgebraicProofCore.pcrPol_pcrVar, PNP.AlgebraicProofCore.pcrUnvar_pcrVar]

private def emitExtDefsIPS {R : Type} [CommRing R] {n m N : Nat} :
    AlgBuilder R (n + m + n) × List Nat × List Nat × List Nat →
    List (ERExtDef N) →
    AlgBuilder R (n + m + n) × List Nat × List Nat × List Nat
  | st, [] => st
  | (b, ps, ns, bs), d :: rest =>
      let w1 := extLitWire ps ns d.lit1
      let w2 := extLitWire ps ns d.lit2
      let b1 := bs.getD d.lit1.var.val 0
      let b2 := bs.getD d.lit2.var.val 0
      let sPos := b.emitMul w1 w2
      let sNeg := sPos.1.emitOneSub sPos.2
      let sSq := sNeg.1.emitMul w2 w2
      let sT1 := sSq.1.emitMul sSq.2 b1
      let sT2 := sT1.1.emitMul w1 b2
      let sBool := sT2.1.emitAdd sT1.2 sT2.2
      emitExtDefsIPS (sBool.1, ps ++ [sPos.2], ns ++ [sNeg.2], bs ++ [sBool.2]) rest

private theorem list_getD_eq_getElem_of_lt (xs : List Nat) {i : Nat} (hi : i < xs.length) :
    xs.getD i 0 = xs[i]'hi := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem hi]
  rfl

private theorem list_getD_append_left_ext (xs ys : List Nat) {i : Nat} (hi : i < xs.length) :
    (xs ++ ys).getD i 0 = xs.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left hi]

private theorem list_getD_append_singleton_eq (xs : List Nat) (x : Nat) :
    (xs ++ [x]).getD xs.length 0 = x := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (le_refl _), Nat.sub_self]
  rfl

private def ExtWireInv {R : Type} [CommRing R] {n : Nat} (axioms : List (AlgCircuit R n))
    (st : AlgBuilder R (n + axioms.length + n) × List Nat × List Nat × List Nat) : Prop :=
  let b := st.1; let ps := st.2.1; let ns := st.2.2.1; let bs := st.2.2.2
  b.Seeded ∧
  ps.length = ns.length ∧ bs.length = ps.length ∧
  (∀ i < ps.length,
    ps.getD i 0 < b.gates.length ∧ ns.getD i 0 < b.gates.length ∧
      bs.getD i 0 < b.gates.length) ∧
  (∀ i < ps.length,
    PureInX b (ps.getD i 0) ∧ PureInX b (ns.getD i 0) ∧ LinearInYZ b (bs.getD i 0)) ∧
  ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
    let xyz := fun idx => (ipsAxiomSub R axioms idx).evalHom ι x
    (∀ i < ps.length, b.evalWire ι xyz (ns.getD i 0) = 1 - b.evalWire ι xyz (ps.getD i 0)) ∧
    (∀ i < ps.length, b.evalWire ι xyz (bs.getD i 0) =
      b.evalWire ι xyz (ps.getD i 0) ^ 2 - b.evalWire ι xyz (ps.getD i 0))

private theorem extLitWire_props {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)}
    {st : AlgBuilder R (n + axioms.length + n) × List Nat × List Nat × List Nat}
    (hinv : ExtWireInv axioms st) {N : Nat} (l : Lit N) (hl : l.var.val < st.2.1.length) :
    extLitWire st.2.1 st.2.2.1 l < st.1.gates.length ∧
    PureInX st.1 (extLitWire st.2.1 st.2.2.1 l) ∧
    (st.2.2.2.getD l.var.val 0 < st.1.gates.length ∧
      LinearInYZ st.1 (st.2.2.2.getD l.var.val 0)) ∧
    ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
      let xyz := fun idx => (ipsAxiomSub R axioms idx).evalHom ι x
      st.1.evalWire ι xyz (st.2.2.2.getD l.var.val 0) =
        st.1.evalWire ι xyz (extLitWire st.2.1 st.2.2.1 l) ^ 2 -
          st.1.evalWire ι xyz (extLitWire st.2.1 st.2.2.1 l) := by
  rcases hinv with ⟨_, _, _, hlt, hxy, hev⟩
  refine ⟨?_, ?_, ⟨(hlt l.var.val hl).2.2, (hxy l.var.val hl).2.2⟩, ?_⟩
  · dsimp only [extLitWire]
    cases l.sign
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact (hlt l.var.val hl).2.1
    · simp only [↓reduceIte]; exact (hlt l.var.val hl).1
  · dsimp only [extLitWire]
    cases l.sign
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact (hxy l.var.val hl).2.1
    · simp only [↓reduceIte]; exact (hxy l.var.val hl).1
  · intro S _ ι x xyz
    dsimp only [extLitWire]
    rw [(hev ι x).2 l.var.val hl]
    cases l.sign
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [(hev ι x).1 l.var.val hl]
      ring
    · simp only [↓reduceIte]; rfl

private theorem emitExtDefsIPS_step {R : Type} [CommRing R] {n : Nat}
    (axioms : List (AlgCircuit R n)) {N : Nat}
    (st : AlgBuilder R (n + axioms.length + n) × List Nat × List Nat × List Nat)
    (d : ERExtDef N) (hd1 : d.lit1.var.val < st.2.1.length) (hd2 : d.lit2.var.val < st.2.1.length)
    (hinv : ExtWireInv axioms st) :
    let b := st.1; let ps := st.2.1; let ns := st.2.2.1; let bs := st.2.2.2
    let w1 := extLitWire ps ns d.lit1
    let w2 := extLitWire ps ns d.lit2
    let b1 := bs.getD d.lit1.var.val 0
    let b2 := bs.getD d.lit2.var.val 0
    let sPos := b.emitMul w1 w2
    let sNeg := sPos.1.emitOneSub sPos.2
    let sSq := sNeg.1.emitMul w2 w2
    let sT1 := sSq.1.emitMul sSq.2 b1
    let sT2 := sT1.1.emitMul w1 b2
    let sBool := sT2.1.emitAdd sT1.2 sT2.2
    let st' := (sBool.1, ps ++ [sPos.2], ns ++ [sNeg.2], bs ++ [sBool.2])
    b.IsPrefix st'.1 ∧
    st'.1.gates.length = b.gates.length + 7 ∧
    ExtWireInv axioms st' ∧
    ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
      let xyz := fun idx => (ipsAxiomSub R axioms idx).evalHom ι x
      st'.1.evalWire ι xyz sPos.2 =
        b.evalWire ι xyz w1 * b.evalWire ι xyz w2 := by
  intro b ps ns bs w1 w2 b1 b2 sPos sNeg sSq sT1 sT2 sBool st'
  rcases hinv with ⟨hb, hns, hbs, hlt, hxy, hev⟩
  have hns' : ps.length = ns.length := hns
  have hbs' : bs.length = ps.length := hbs
  have h1 := extLitWire_props ⟨hb, hns, hbs, hlt, hxy, hev⟩ d.lit1 hd1
  have h2 := extLitWire_props ⟨hb, hns, hbs, hlt, hxy, hev⟩ d.lit2 hd2
  have p01 : b.IsPrefix sPos.1 := (b.emitMul_spec w1 w2 (RingHom.id R) (fun _ => 0)).1
  have l01 : sPos.1.gates.length = b.gates.length + 1 :=
    (b.emitMul_spec w1 w2 (RingHom.id R) (fun _ => 0)).2.1
  have sPos_lt : sPos.2 < sPos.1.gates.length :=
    (b.emitMul_spec w1 w2 (RingHom.id R) (fun _ => 0)).2.2.1
  have hs1 : sPos.1.Seeded := hb.mono p01
  have p12 : sPos.1.IsPrefix sNeg.1 :=
    (AlgBuilder.emitOneSub_spec hs1 sPos.2 (RingHom.id R) (fun _ => 0)).1
  have l12 : sNeg.1.gates.length = sPos.1.gates.length + 2 :=
    (AlgBuilder.emitOneSub_spec hs1 sPos.2 (RingHom.id R) (fun _ => 0)).2.1
  have sNeg_lt : sNeg.2 < sNeg.1.gates.length :=
    (AlgBuilder.emitOneSub_spec hs1 sPos.2 (RingHom.id R) (fun _ => 0)).2.2.1
  have p23 : sNeg.1.IsPrefix sSq.1 := (sNeg.1.emitMul_spec w2 w2 (RingHom.id R) (fun _ => 0)).1
  have l23 : sSq.1.gates.length = sNeg.1.gates.length + 1 :=
    (sNeg.1.emitMul_spec w2 w2 (RingHom.id R) (fun _ => 0)).2.1
  have sSq_lt : sSq.2 < sSq.1.gates.length :=
    (sNeg.1.emitMul_spec w2 w2 (RingHom.id R) (fun _ => 0)).2.2.1
  have p34 : sSq.1.IsPrefix sT1.1 := (sSq.1.emitMul_spec sSq.2 b1 (RingHom.id R) (fun _ => 0)).1
  have l34 : sT1.1.gates.length = sSq.1.gates.length + 1 :=
    (sSq.1.emitMul_spec sSq.2 b1 (RingHom.id R) (fun _ => 0)).2.1
  have sT1_lt : sT1.2 < sT1.1.gates.length :=
    (sSq.1.emitMul_spec sSq.2 b1 (RingHom.id R) (fun _ => 0)).2.2.1
  have p45 : sT1.1.IsPrefix sT2.1 := (sT1.1.emitMul_spec w1 b2 (RingHom.id R) (fun _ => 0)).1
  have l45 : sT2.1.gates.length = sT1.1.gates.length + 1 :=
    (sT1.1.emitMul_spec w1 b2 (RingHom.id R) (fun _ => 0)).2.1
  have sT2_lt : sT2.2 < sT2.1.gates.length :=
    (sT1.1.emitMul_spec w1 b2 (RingHom.id R) (fun _ => 0)).2.2.1
  have p56 : sT2.1.IsPrefix sBool.1 := (sT2.1.emitAdd_spec sT1.2 sT2.2 (RingHom.id R) (fun _ => 0)).1
  have l56 : sBool.1.gates.length = sT2.1.gates.length + 1 :=
    (sT2.1.emitAdd_spec sT1.2 sT2.2 (RingHom.id R) (fun _ => 0)).2.1
  have sBool_lt : sBool.2 < sBool.1.gates.length :=
    (sT2.1.emitAdd_spec sT1.2 sT2.2 (RingHom.id R) (fun _ => 0)).2.2.1
  have p02 : b.IsPrefix sNeg.1 := p01.trans p12
  have p03 : b.IsPrefix sSq.1 := p02.trans p23
  have p04 : b.IsPrefix sT1.1 := p03.trans p34
  have p16 : sPos.1.IsPrefix sBool.1 := p12.trans (p23.trans (p34.trans (p45.trans p56)))
  have p26 : sNeg.1.IsPrefix sBool.1 := p23.trans (p34.trans (p45.trans p56))
  have p46 : sT1.1.IsPrefix sBool.1 := p45.trans p56
  have p06 : b.IsPrefix sBool.1 := p01.trans p16
  have hsBool_len : sBool.1.gates.length = b.gates.length + 7 := by omega
  have hPos_lt_f : sPos.2 < sBool.1.gates.length := Nat.lt_of_lt_of_le sPos_lt p16.length_le
  have hNeg_lt_f : sNeg.2 < sBool.1.gates.length := Nat.lt_of_lt_of_le sNeg_lt p26.length_le
  have hPos_pure : PureInX sBool.1 sPos.2 :=
    pureInX_mono p16 sPos_lt (pureInX_emitMul h1.2.1 h2.2.1)
  have hNeg_pure : PureInX sBool.1 sNeg.2 :=
    pureInX_mono p26 sNeg_lt (pureInX_emitOneSub hs1 (pureInX_emitMul h1.2.1 h2.2.1))
  have hSq_pure : PureInX sSq.1 sSq.2 :=
    pureInX_emitMul (pureInX_mono p02 h2.1 h2.2.1) (pureInX_mono p02 h2.1 h2.2.1)
  have hT1_lin : LinearInYZ sT1.1 sT1.2 :=
    linearInYZ_emitMul_pure_left hSq_pure (linearInYZ_mono p03 h1.2.2.1.1 h1.2.2.1.2)
  have hT2_lin : LinearInYZ sT2.1 sT2.2 :=
    linearInYZ_emitMul_pure_left (pureInX_mono p04 h1.1 h1.2.1)
      (linearInYZ_mono p04 h2.2.2.1.1 h2.2.2.1.2)
  have hBool_lin : LinearInYZ sBool.1 sBool.2 :=
    linearInYZ_emitAdd (linearInYZ_mono p45 sT1_lt hT1_lin) hT2_lin
  have hpos_ev : ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
      let xyz := fun idx => (ipsAxiomSub R axioms idx).evalHom ι x
      sBool.1.evalWire ι xyz sPos.2 = b.evalWire ι xyz w1 * b.evalWire ι xyz w2 := by
    intro S _ ι x xyz
    rw [p16.evalWire_eq sPos_lt, (b.emitMul_spec w1 w2 ι xyz).2.2.2.1]
  have hns_app : (ns ++ [sNeg.2]).getD ps.length 0 = sNeg.2 := by
    rw [hns']; exact list_getD_append_singleton_eq ns sNeg.2
  have hbs_app : (bs ++ [sBool.2]).getD ps.length 0 = sBool.2 := by
    rw [← hbs']; exact list_getD_append_singleton_eq bs sBool.2
  refine ⟨p06, hsBool_len, ⟨hb.mono p06, ?_, ?_, ?_, ?_, ?_⟩, hpos_ev⟩
  · dsimp only [st']; simp only [List.length_append, List.length_singleton]; rw [hns']
  · dsimp only [st']; simp only [List.length_append, List.length_singleton]; rw [hbs']
  · intro i hi
    dsimp only [st'] at hi ⊢
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt_old : i < ps.length
    · rw [list_getD_append_left_ext ps [sPos.2] hlt_old,
        list_getD_append_left_ext ns [sNeg.2] (by rw [← hns']; exact hlt_old),
        list_getD_append_left_ext bs [sBool.2] (by rw [hbs']; exact hlt_old)]
      have hold := hlt i hlt_old
      exact ⟨Nat.lt_of_lt_of_le hold.1 p06.length_le,
        Nat.lt_of_lt_of_le hold.2.1 p06.length_le, Nat.lt_of_lt_of_le hold.2.2 p06.length_le⟩
    · have hi_eq : i = ps.length := by omega
      subst hi_eq
      rw [list_getD_append_singleton_eq ps sPos.2, hns_app, hbs_app]
      exact ⟨hPos_lt_f, hNeg_lt_f, sBool_lt⟩
  · intro i hi
    dsimp only [st'] at hi ⊢
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt_old : i < ps.length
    · rw [list_getD_append_left_ext ps [sPos.2] hlt_old,
        list_getD_append_left_ext ns [sNeg.2] (by rw [← hns']; exact hlt_old),
        list_getD_append_left_ext bs [sBool.2] (by rw [hbs']; exact hlt_old)]
      have hold := hlt i hlt_old; have holdxy := hxy i hlt_old
      exact ⟨pureInX_mono p06 hold.1 holdxy.1, pureInX_mono p06 hold.2.1 holdxy.2.1,
        linearInYZ_mono p06 hold.2.2 holdxy.2.2⟩
    · have hi_eq : i = ps.length := by omega
      subst hi_eq
      rw [list_getD_append_singleton_eq ps sPos.2, hns_app, hbs_app]
      exact ⟨hPos_pure, hNeg_pure, hBool_lin⟩
  · intro S _ ι x xyz
    dsimp only [st']
    constructor
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt_old : i < ps.length
      · rw [list_getD_append_left_ext ps [sPos.2] hlt_old,
          list_getD_append_left_ext ns [sNeg.2] (by rw [← hns']; exact hlt_old)]
        have hold := hlt i hlt_old
        rw [p06.evalWire_eq hold.2.1, p06.evalWire_eq hold.1]
        exact (hev ι x).1 i hlt_old
      · have hi_eq : i = ps.length := by omega
        subst hi_eq
        rw [list_getD_append_singleton_eq ps sPos.2, hns_app]
        rw [p26.evalWire_eq sNeg_lt, (AlgBuilder.emitOneSub_spec hs1 sPos.2 ι xyz).2.2.2.1,
          p16.evalWire_eq sPos_lt]
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt_old : i < ps.length
      · rw [list_getD_append_left_ext ps [sPos.2] hlt_old,
          list_getD_append_left_ext bs [sBool.2] (by rw [hbs']; exact hlt_old)]
        have hold := hlt i hlt_old
        rw [p06.evalWire_eq hold.2.2, p06.evalWire_eq hold.1]
        exact (hev ι x).2 i hlt_old
      · have hi_eq : i = ps.length := by omega
        subst hi_eq
        rw [list_getD_append_singleton_eq ps sPos.2, hbs_app]
        rw [(sT2.1.emitAdd_spec sT1.2 sT2.2 ι xyz).2.2.2.1, p45.evalWire_eq sT1_lt,
          (sSq.1.emitMul_spec sSq.2 b1 ι xyz).2.2.2.1,
          (sNeg.1.emitMul_spec w2 w2 ι xyz).2.2.2.1,
          (sT1.1.emitMul_spec w1 b2 ι xyz).2.2.2.1]
        rw [p02.evalWire_eq h2.1, p03.evalWire_eq h1.2.2.1.1, p04.evalWire_eq h1.1,
          p04.evalWire_eq h2.2.2.1.1, h1.2.2.2 ι x, h2.2.2.2 ι x, hpos_ev ι x]
        ring

private theorem emitExtDefsIPS_spec {R : Type} [CommRing R] {n : Nat}
    (axioms : List (AlgCircuit R n)) (k : Nat) :
    ∀ (idx : Nat) (defs : List (ERExtDef (n + k)))
      (st : AlgBuilder R (n + axioms.length + n) × List Nat × List Nat × List Nat),
      st.2.1.length = n + idx →
      idx + defs.length ≤ k →
      erExtDefsValid n k idx defs = true →
      ExtWireInv axioms st →
      let res := emitExtDefsIPS st defs
      st.1.IsPrefix res.1 ∧
      res.1.gates.length = st.1.gates.length + 7 * defs.length ∧
      (∃ sufP sufN sufB : List Nat,
        sufP.length = defs.length ∧ sufN.length = defs.length ∧ sufB.length = defs.length ∧
        res.2.1 = st.2.1 ++ sufP ∧ res.2.2.1 = st.2.2.1 ++ sufN ∧ res.2.2.2 = st.2.2.2 ++ sufB) ∧
      ExtWireInv axioms res ∧
      ∀ (j : Nat) (hj : j < defs.length) {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
        let xyz := fun idx => (ipsAxiomSub R axioms idx).evalHom ι x
        res.1.evalWire ι xyz (res.2.1.getD (st.2.1.length + j) 0) =
          res.1.evalWire ι xyz (extLitWire res.2.1 res.2.2.1 (defs[j]'hj).lit1) *
            res.1.evalWire ι xyz (extLitWire res.2.1 res.2.2.1 (defs[j]'hj).lit2)
  | idx, [], st, _, _, _, hinv => by
      refine ⟨AlgBuilder.IsPrefix.refl st.1, by simp [emitExtDefsIPS],
        ⟨[], [], [], rfl, rfl, rfl, by simp [emitExtDefsIPS], by simp [emitExtDefsIPS],
          by simp [emitExtDefsIPS]⟩, hinv, ?_⟩
      intro j hj; exact absurd hj (Nat.not_lt_zero _)
  | idx, d :: rest, st, hlen, hbd, hval, hinv => by
      simp only [erExtDefsValid, Bool.and_eq_true, decide_eq_true_eq] at hval
      have hd1 : d.lit1.var.val < st.2.1.length := by rw [hlen]; exact hval.1.1
      have hd2 : d.lit2.var.val < st.2.1.length := by rw [hlen]; exact hval.1.2
      have hstep := emitExtDefsIPS_step axioms st d hd1 hd2 hinv
      let w1 := extLitWire st.2.1 st.2.2.1 d.lit1
      let w2 := extLitWire st.2.1 st.2.2.1 d.lit2
      let b1 := st.2.2.2.getD d.lit1.var.val 0
      let b2 := st.2.2.2.getD d.lit2.var.val 0
      let sPos := st.1.emitMul w1 w2
      let sNeg := sPos.1.emitOneSub sPos.2
      let sSq := sNeg.1.emitMul w2 w2
      let sT1 := sSq.1.emitMul sSq.2 b1
      let sT2 := sT1.1.emitMul w1 b2
      let sBool := sT2.1.emitAdd sT1.2 sT2.2
      let st1 := (sBool.1, st.2.1 ++ [sPos.2], st.2.2.1 ++ [sNeg.2], st.2.2.2 ++ [sBool.2])
      have hlen1 : st1.2.1.length = n + (idx + 1) := by
        simp only [st1, List.length_append, List.length_singleton, hlen]; omega
      have hbd1 : (idx + 1) + rest.length ≤ k := by
        simp only [List.length_cons] at hbd; omega
      have hih := emitExtDefsIPS_spec axioms k (idx + 1) rest st1 hlen1 hbd1 hval.2 hstep.2.2.1
      rcases hih.2.2.1 with ⟨sufP, sufN, sufB, hpL, hnL, hbL, hpEq, hnEq, hbEq⟩
      dsimp only [emitExtDefsIPS]
      change st.1.IsPrefix (emitExtDefsIPS st1 rest).1 ∧
        (emitExtDefsIPS st1 rest).1.gates.length = st.1.gates.length + 7 * (d :: rest).length ∧
        (∃ sP sN sB : List Nat,
          sP.length = (d :: rest).length ∧ sN.length = (d :: rest).length ∧ sB.length = (d :: rest).length ∧
          (emitExtDefsIPS st1 rest).2.1 = st.2.1 ++ sP ∧
          (emitExtDefsIPS st1 rest).2.2.1 = st.2.2.1 ++ sN ∧
          (emitExtDefsIPS st1 rest).2.2.2 = st.2.2.2 ++ sB) ∧
        ExtWireInv axioms (emitExtDefsIPS st1 rest) ∧ _
      refine ⟨hstep.1.trans hih.1, ?_, ⟨sPos.2 :: sufP, sNeg.2 :: sufN, sBool.2 :: sufB, ?_⟩,
        hih.2.2.2.1, ?_⟩
      · rw [hih.2.1, hstep.2.1, List.length_cons]; omega
      · refine ⟨by simp [hpL], by simp [hnL], by simp [hbL], ?_, ?_, ?_⟩
        · rw [hpEq]; simp [st1]
        · rw [hnEq]; simp [st1]
        · rw [hbEq]; simp [st1]
      · intro j hj S _ ι x
        have hres1_pref := hih.1
        have hres_inv := hih.2.2.2.1
        have hresP_pref : (emitExtDefsIPS st1 rest).2.1 = st.2.1 ++ (sPos.2 :: sufP) := by
          rw [hpEq]; simp [st1]
        have hresN_pref : (emitExtDefsIPS st1 rest).2.2.1 = st.2.2.1 ++ (sNeg.2 :: sufN) := by
          rw [hnEq]; simp [st1]
        cases j with
        | zero =>
            simp only [Nat.add_zero, List.getElem_cons_zero]
            have hgetZ : (emitExtDefsIPS st1 rest).2.1.getD st.2.1.length 0 = sPos.2 := by
              rw [hresP_pref]
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
                Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            have hlt_sPos : sPos.2 < st1.1.gates.length := by
              have hlt1 := (hstep.2.2.1.2.2.2.1 st.2.1.length (by simp [st1])).1
              have hs_eq : st1.2.1.getD st.2.1.length 0 = sPos.2 :=
                list_getD_append_singleton_eq st.2.1 sPos.2
              rwa [hs_eq] at hlt1
            rw [hgetZ, hres1_pref.evalWire_eq hlt_sPos, hstep.2.2.2 ι x]
            have hlt_st1_1 : w1 < st1.1.gates.length := by
              have hp1 := (extLitWire_props hinv d.lit1 hd1).1
              exact Nat.lt_of_lt_of_le hp1 hstep.1.length_le
            have hlt_st1_2 : w2 < st1.1.gates.length := by
              have hp2 := (extLitWire_props hinv d.lit2 hd2).1
              exact Nat.lt_of_lt_of_le hp2 hstep.1.length_le
            have hlit1_eq : extLitWire (emitExtDefsIPS st1 rest).2.1 (emitExtDefsIPS st1 rest).2.2.1 d.lit1 = w1 := by
              dsimp only [extLitWire, w1]
              have hns := hinv.2.1
              rw [hresP_pref, hresN_pref]
              cases d.lit1.sign
              · simp [List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (by omega : d.lit1.var.val < st.2.2.1.length)]
              · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hd1]
            have hlit2_eq : extLitWire (emitExtDefsIPS st1 rest).2.1 (emitExtDefsIPS st1 rest).2.2.1 d.lit2 = w2 := by
              dsimp only [extLitWire, w2]
              have hns := hinv.2.1
              rw [hresP_pref, hresN_pref]
              cases d.lit2.sign
              · simp [List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (by omega : d.lit2.var.val < st.2.2.1.length)]
              · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hd2]
            rw [hlit1_eq, hlit2_eq, hres1_pref.evalWire_eq hlt_st1_1, hres1_pref.evalWire_eq hlt_st1_2,
              hstep.1.evalWire_eq (extLitWire_props hinv d.lit1 hd1).1,
              hstep.1.evalWire_eq (extLitWire_props hinv d.lit2 hd2).1]
        | succ j' =>
            simp only [List.getElem_cons_succ]
            have hj' : j' < rest.length := by simp only [List.length_cons] at hj; omega
            have heq : st.2.1.length + (j' + 1) = st1.2.1.length + j' := by
              simp only [st1, List.length_append, List.length_singleton]; omega
            rw [heq]
            exact hih.2.2.2.2 j' hj' ι x

private def emitExtPCStep {R : Type} [CommRing R] {n : Nat}
    (cnfLen m k : Nat) (hm : cnfLen ≤ m) (ps ns bs : List Nat)
    (b : AlgBuilder R (n + m + n)) (lineWires : List Nat)
    (line : PNP.PolynomialCalculusPHP.PCLine R (2 * (n + k))) :
    AlgBuilder R (n + m + n) × Nat :=
  match line.rule with
  | .zeroStep => (b, 0)
  | .axiomStep idx =>
      if hidx : idx < cnfLen then
        b.emitVar ⟨n + idx, by omega⟩
      else (b, 0)
  | .boolStep w =>
      (b, bs.getD (PNP.AlgebraicProofCore.pcrUnvar w).val 0)
  | .linCombStep a c i j =>
      if hi : i < lineWires.length then
        if hj : j < lineWires.length then
          let sA := b.emitConst a
          let s1 := sA.1.emitMul sA.2 (lineWires[i]'hi)
          let sB := s1.1.emitConst c
          let s2 := sB.1.emitMul sB.2 (lineWires[j]'hj)
          s2.1.emitAdd s1.2 s2.2
        else (b, 0)
      else (b, 0)
  | .mulVarStep w i =>
      if hi : i < lineWires.length then
        b.emitMul (extPCRLitWire ps ns w) (lineWires[i]'hi)
      else (b, 0)

private def emitExtPCSteps {R : Type} [CommRing R] {n : Nat}
    (cnfLen m k : Nat) (hm : cnfLen ≤ m) (ps ns bs : List Nat) :
    AlgBuilder R (n + m + n) → List Nat →
    List (PNP.PolynomialCalculusPHP.PCLine R (2 * (n + k))) →
    AlgBuilder R (n + m + n) × List Nat
  | b, lineWires, [] => (b, lineWires)
  | b, lineWires, line :: rest =>
      let step := emitExtPCStep cnfLen m k hm ps ns bs b lineWires line
      emitExtPCSteps cnfLen m k hm ps ns bs step.1 (lineWires ++ [step.2]) rest

private theorem extPCAxioms_eval_of_env {R : Type} [CommRing R] {n : Nat}
    (cnf : CNF n) (k : Nat) (extDefs : List (ERExtDef (n + k)))
    (hlen : extDefs.length = k) (_hval : erExtDefsValid n k 0 extDefs = true)
    (st : AlgBuilder R (n + (cnfToPolySystem R cnf).length + n) × List Nat × List Nat × List Nat)
    (hsz : st.2.1.length = n + k)
    (hinv : ExtWireInv (cnfToPolySystem R cnf) st)
    (hbase : ∀ (u : Fin n) {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
      st.1.evalWire ι (fun idx => (ipsAxiomSub R (cnfToPolySystem R cnf) idx).evalHom ι x)
        (st.2.1.getD u.val 0) = x u)
    (hext : ∀ (j : Nat) (hj : j < extDefs.length) {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
      let xyz := fun idx => (ipsAxiomSub R (cnfToPolySystem R cnf) idx).evalHom ι x
      st.1.evalWire ι xyz (st.2.1.getD (n + j) 0) =
        st.1.evalWire ι xyz (extLitWire st.2.1 st.2.2.1 (extDefs[j]'hj).lit1) *
          st.1.evalWire ι xyz (extLitWire st.2.1 st.2.2.1 (extDefs[j]'hj).lit2)) :
    ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
      let xyz := fun idx => (ipsAxiomSub R (cnfToPolySystem R cnf) idx).evalHom ι x
      let wAssign : Fin (2 * (n + k)) → S :=
        fun w => st.1.evalWire ι xyz (extPCRLitWire st.2.1 st.2.2.1 w)
      ∀ (idx : Nat) (hidx : idx < (extPCAxioms R cnf extDefs).length),
        let axs := extPCAxioms R cnf extDefs
        (axs[idx]'hidx).evalHom ι wAssign =
          if hc : idx < cnf.length then xyz ⟨n + idx, by simp [cnfToPolySystem]; omega⟩ else 0 := by
  intro S _ ι x xyz wAssign idx hidx axs
  have hax_eq : extPCAxioms R cnf extDefs =
      (PNP.ExtendedResAndPR.liftCNF k cnf).map (pcrClauseCircuit R) ++
        ((List.finRange (n + k)).map (pcrTwinCircuit R) ++ extGateAxioms R n k 0 extDefs) := by
    simp only [extPCAxioms, List.append_assoc]
  by_cases hc : idx < cnf.length
  · simp only [hc, ↓reduceDIte]
    have hl1 : ((PNP.ExtendedResAndPR.liftCNF k cnf).map (pcrClauseCircuit R)).length =
        cnf.length := by
      simp [PNP.ExtendedResAndPR.liftCNF]
    have hmem_ax : axs[idx]'hidx =
        pcrClauseCircuit R (PNP.ExtendedResAndPR.liftClause k (cnf[idx]'hc)) := by
      apply Option.some.inj
      dsimp only [axs]
      rw [← List.getElem?_eq_getElem hidx, hax_eq, List.getElem?_append_left (by rw [hl1]; exact hc)]
      simp [PNP.ExtendedResAndPR.liftCNF, List.getElem?_eq_getElem hc]
    rw [hmem_ax, pcrClauseCircuit_evalHom]
    have hmid := ipsAxiomSub_mid_eval_ext (cnfToPolySystem R cnf) ι x idx
      (by simp [cnfToPolySystem]; exact hc)
    let sys := cnfToPolySystem R cnf
    have hcl_eq : sys[idx]'(by simp [sys, cnfToPolySystem]; exact hc) =
        clauseToCircuit R (cnf[idx]'hc) := by simp [sys, cnfToPolySystem]
    change _ = xyz ⟨n + idx, by simp [cnfToPolySystem]; omega⟩
    dsimp only [xyz]
    rw [hmid]
    change _ = (sys[idx]'(by simp [sys, cnfToPolySystem]; exact hc)).evalHom ι x
    rw [hcl_eq, evalHom_clauseToCircuit]
    congr 1
    dsimp only [PNP.ExtendedResAndPR.liftClause]
    rw [List.map_map]
    apply List.map_congr_left
    intro l _
    dsimp only [Function.comp_apply, PNP.ExtendedResAndPR.liftLit, wAssign]
    rw [extPCRLitWire_pcrVar]
    have hneg_u : st.1.evalWire ι xyz (st.2.2.1.getD l.var.val 0) = 1 - x l.var := by
      have hlt_u : l.var.val < st.2.1.length := by rw [hsz]; omega
      rw [(hinv.2.2.2.2.2 ι x).1 l.var.val hlt_u, hbase l.var ι x]
    cases hl : l.sign
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      exact hbase l.var ι x
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ↓reduceIte]
      exact hneg_u
  · simp only [hc, ↓reduceDIte]
    have hl1 : ((PNP.ExtendedResAndPR.liftCNF k cnf).map (pcrClauseCircuit R)).length =
        cnf.length := by
      simp [PNP.ExtendedResAndPR.liftCNF]
    let idx' := idx - cnf.length
    let tailAx := (List.finRange (n + k)).map (pcrTwinCircuit R) ++ extGateAxioms R n k 0 extDefs
    have hlen_tail : idx' < tailAx.length := by
      have hlen_tot : (extPCAxioms R cnf extDefs).length = cnf.length + tailAx.length := by
        rw [hax_eq, List.length_append, hl1]
      omega
    have hax1 : axs[idx]'hidx = tailAx[idx']'hlen_tail := by
      apply Option.some.inj
      dsimp only [axs]
      rw [← List.getElem?_eq_getElem hidx, ← List.getElem?_eq_getElem hlen_tail, hax_eq,
        List.getElem?_append_right (by rw [hl1]; omega), hl1]
    rw [hax1]
    have hl2 : ((List.finRange (n + k)).map (pcrTwinCircuit R)).length = n + k := by simp
    by_cases htw : idx' < n + k
    · rw [List.getElem_append_left (by rw [hl2]; exact htw), List.getElem_map,
        List.getElem_finRange, pcrTwinCircuit_evalHom]
      have hlt_v : idx' < st.2.1.length := by rw [hsz]; exact htw
      dsimp only [wAssign]
      rw [extPCRLitWire_pcrVar, extPCRLitWire_pcrVar]
      simp only [↓reduceIte, Bool.false_eq_true, Fin.cast_mk]
      rw [(hinv.2.2.2.2.2 ι x).1 idx' hlt_v]
      ring
    · have hge : ((List.finRange (n + k)).map (pcrTwinCircuit R)).length ≤ idx' := by
        rw [hl2]; omega
      let j := idx' - (n + k)
      let gAx := extGateAxioms R n k 0 extDefs
      have hj_lt : j < extDefs.length := by
        have hgl := extGateAxioms_length R n k 0 extDefs (by omega)
        have hax_len : (extPCAxioms R cnf extDefs).length = cnf.length + (n + k) + extDefs.length := by
          rw [hax_eq, List.length_append, List.length_append, hl1, hl2, hgl]; omega
        omega
      have hj_ax : j < gAx.length := by
        simp only [gAx, extGateAxioms_length R n k 0 extDefs (by omega)]; exact hj_lt
      have hget_ext : tailAx[idx']'hlen_tail = gAx[j]'hj_ax := by
        apply Option.some.inj
        rw [← List.getElem?_eq_getElem hlen_tail, ← List.getElem?_eq_getElem hj_ax]
        dsimp only [tailAx, gAx]
        rw [List.getElem?_append_right hge, hl2]
      rw [hget_ext]
      have hgate_eq : gAx[j]'hj_ax =
          extGateCircuit R ⟨n + 0 + j, by omega⟩ (extDefs[j]'hj_lt) :=
        extGateAxioms_getElem (R := R) n k 0 extDefs j hj_lt (by omega) hj_ax
      have hfin : (⟨n + 0 + j, by omega⟩ : Fin (n + k)) = ⟨n + j, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hgate_eq, hfin, extGateCircuit_evalHom]
      have hd_eq := hext j hj_lt ι x
      have hwA_z : wAssign (PNP.AlgebraicProofCore.pcrVar ⟨n + j, by omega⟩ true) =
          st.1.evalWire ι xyz (st.2.1.getD (n + j) 0) := by
        dsimp only [wAssign]
        rw [extPCRLitWire_pcrVar]; rfl
      have hlit_w : ∀ l : Lit (n + k),
          wAssign (PNP.AlgebraicProofCore.pcrVar l.var l.sign) =
            st.1.evalWire ι xyz (extLitWire st.2.1 st.2.2.1 l) := fun l => by
        dsimp only [wAssign, extLitWire]
        rw [extPCRLitWire_pcrVar]
      rw [hwA_z, hlit_w (extDefs[j]'hj_lt).lit1, hlit_w (extDefs[j]'hj_lt).lit2, hd_eq]
      ring

@[simp] private theorem emitExtPCSteps_length {R : Type} [CommRing R] {n : Nat}
    (cnfLen m k : Nat) (hm : cnfLen ≤ m) (ps ns bs : List Nat) :
    ∀ (steps : List (PNP.PolynomialCalculusPHP.PCLine R (2 * (n + k))))
      (b : AlgBuilder R (n + m + n)) (lineWires : List Nat),
      (emitExtPCSteps cnfLen m k hm ps ns bs b lineWires steps).2.length =
        lineWires.length + steps.length
  | [], _, _ => by simp [emitExtPCSteps]
  | line :: rest, b, lineWires => by
      dsimp only [emitExtPCSteps]
      let step := emitExtPCStep cnfLen m k hm ps ns bs b lineWires line
      rw [emitExtPCSteps_length cnfLen m k hm ps ns bs rest step.1 (lineWires ++ [step.2])]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

private theorem emitExtPCSteps_spec {R : Type} [CommRing R] {n : Nat}
    (cnf : CNF n) (k : Nat) (extDefs : List (ERExtDef (n + k)))
    (hlen : extDefs.length = k) (hval : erExtDefsValid n k 0 extDefs = true)
    (st : AlgBuilder R (n + (cnfToPolySystem R cnf).length + n) × List Nat × List Nat × List Nat)
    (hsz : st.2.1.length = n + k)
    (hinv : ExtWireInv (cnfToPolySystem R cnf) st)
    (hbase : ∀ (u : Fin n) {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
      st.1.evalWire ι (fun idx => (ipsAxiomSub R (cnfToPolySystem R cnf) idx).evalHom ι x)
        (st.2.1.getD u.val 0) = x u)
    (hext : ∀ (j : Nat) (hj : j < extDefs.length) {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
      let xyz := fun idx => (ipsAxiomSub R (cnfToPolySystem R cnf) idx).evalHom ι x
      st.1.evalWire ι xyz (st.2.1.getD (n + j) 0) =
        st.1.evalWire ι xyz (extLitWire st.2.1 st.2.2.1 (extDefs[j]'hj).lit1) *
          st.1.evalWire ι xyz (extLitWire st.2.1 st.2.2.1 (extDefs[j]'hj).lit2)) :
    ∀ (steps : List (PNP.PolynomialCalculusPHP.PCLine R (2 * (n + k))))
      {b : AlgBuilder R (n + (cnfToPolySystem R cnf).length + n)}
      {prev : List (SparsePoly R (2 * (n + k)))} {lineWires : List Nat},
      st.1.IsPrefix b →
      ∀ (hlenW : lineWires.length = prev.length),
      (∀ w ∈ lineWires, w < b.gates.length ∧ LinearInYZ b w) →
      (∀ (i : Nat) (hi : i < prev.length) {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
        let xyz := fun idx => (ipsAxiomSub R (cnfToPolySystem R cnf) idx).evalHom ι x
        let wAssign : Fin (2 * (n + k)) → S :=
          fun w => st.1.evalWire ι xyz (extPCRLitWire st.2.1 st.2.2.1 w)
        b.evalWire ι xyz (lineWires[i]'(by rw [hlenW]; exact hi)) =
          MvPolynomial.eval₂Hom ι wAssign (PNP.PolynomialCalculusPHP.sparsePolyToMvPoly (prev[i]'hi))) →
      PNP.PolynomialCalculusPHP.PCValid (extPCAxioms R cnf extDefs) prev steps →
      let hm : cnf.length ≤ (cnfToPolySystem R cnf).length := by simp [cnfToPolySystem]
      let res := emitExtPCSteps cnf.length (cnfToPolySystem R cnf).length k hm
        st.2.1 st.2.2.1 st.2.2.2 b lineWires steps
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + 5 * steps.length ∧
      res.2.length = lineWires.length + steps.length ∧
      (∀ w ∈ res.2, w < res.1.gates.length ∧ LinearInYZ res.1 w) ∧
      (∀ (i : Nat) (hi : i < (prev ++ steps.map (fun l => l.poly)).length)
        {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
        let xyz := fun idx => (ipsAxiomSub R (cnfToPolySystem R cnf) idx).evalHom ι x
        let wAssign : Fin (2 * (n + k)) → S :=
          fun w => st.1.evalWire ι xyz (extPCRLitWire st.2.1 st.2.2.1 w)
        let ys := prev ++ steps.map (fun l => l.poly)
        res.1.evalWire ι xyz (res.2[i]'(by
            rw [emitExtPCSteps_length, hlenW]; rw [List.length_append, List.length_map] at hi; exact hi)) =
          MvPolynomial.eval₂Hom ι wAssign
            (PNP.PolynomialCalculusPHP.sparsePolyToMvPoly (ys[i]'hi)))
  | [], b, prev, lineWires, _, hlenW, hmemW, hevW, _ => by
      refine ⟨AlgBuilder.IsPrefix.refl b, by simp [emitExtPCSteps], by simp [emitExtPCSteps],
        hmemW, ?_⟩
      intro i hi S _ ι x xyz wAssign ys
      have hi' : i < prev.length := by simpa using hi
      have hys_item : ys[i]'hi = prev[i]'hi' := by
        apply Option.some.inj
        rw [← List.getElem?_eq_getElem hi, ← List.getElem?_eq_getElem hi']
        simp only [ys, List.map_nil, List.append_nil]
      have hl_eval := hevW i hi' ι x
      dsimp only [emitExtPCSteps]
      rw [hys_item]
      exact hl_eval
  | line :: rest, b, prev, lineWires, hpref, hlenW, hmemW, hevW, hvalid => by
      have hm : cnf.length ≤ (cnfToPolySystem R cnf).length := by simp [cnfToPolySystem]
      rcases hvalid with ⟨hline, hrest⟩
      have hbSeed : b.Seeded := hinv.1.mono hpref
      have hax_eval := @extPCAxioms_eval_of_env R _ n cnf k extDefs hlen hval st hsz hinv hbase hext
      let step := emitExtPCStep cnf.length (cnfToPolySystem R cnf).length k hm
        st.2.1 st.2.2.1 st.2.2.2 b lineWires line
      have hstep : b.IsPrefix step.1 ∧ step.1.gates.length ≤ b.gates.length + 5 ∧
          step.2 < step.1.gates.length ∧ LinearInYZ step.1 step.2 ∧
          ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
            let xyz := fun idx => (ipsAxiomSub R (cnfToPolySystem R cnf) idx).evalHom ι x
            let wAssign : Fin (2 * (n + k)) → S :=
              fun w => st.1.evalWire ι xyz (extPCRLitWire st.2.1 st.2.2.1 w)
            step.1.evalWire ι xyz step.2 =
              MvPolynomial.eval₂Hom ι wAssign (PNP.PolynomialCalculusPHP.sparsePolyToMvPoly line.poly) := by
        dsimp only [step, emitExtPCStep]
        cases hr : line.rule with
        | zeroStep =>
            dsimp only [PNP.PolynomialCalculusPHP.PCLine.Valid] at hline
            rw [hr] at hline
            dsimp only
            refine ⟨AlgBuilder.IsPrefix.refl b, Nat.le_add_right _ _,
              by have := hbSeed.base_wires (RingHom.id R) (fun _ => 0); omega,
              linearInYZ_zero hbSeed, fun {S} _ ι x => ?_⟩
            rw [(hbSeed.base_wires ι _).2.1, hline, map_zero]
        | axiomStep idx =>
            dsimp only [PNP.PolynomialCalculusPHP.PCLine.Valid] at hline
            rw [hr] at hline
            dsimp only
            rcases hline with ⟨hidx, hpoly⟩
            by_cases hc : idx < cnf.length
            · simp only [hc, ↓reduceDIte]
              have hv := b.emitVar_spec ⟨n + idx, by omega⟩ (RingHom.id R) (fun _ => 0)
              refine ⟨hv.1, by rw [hv.2.1]; omega, hv.2.2.1, linearInYZ_emitVarY b ⟨idx, by omega⟩,
                fun {S} _ ι x => ?_⟩
              rw [(b.emitVar_spec ⟨n + idx, by omega⟩ ι _).2.2.2.1, hpoly,
                AlgCircuit.eval₂Hom_toMvPoly, hax_eval ι x idx hidx]
              simp only [hc, ↓reduceDIte]
            · simp only [hc, ↓reduceDIte]
              refine ⟨AlgBuilder.IsPrefix.refl b, Nat.le_add_right _ _,
                by have := hbSeed.base_wires (RingHom.id R) (fun _ => 0); omega,
                linearInYZ_zero hbSeed, fun {S} _ ι x => ?_⟩
              rw [(hbSeed.base_wires ι _).2.1, hpoly,
                AlgCircuit.eval₂Hom_toMvPoly, hax_eval ι x idx hidx]
              simp only [hc, ↓reduceDIte]
        | boolStep w =>
            dsimp only [PNP.PolynomialCalculusPHP.PCLine.Valid] at hline
            rw [hr] at hline
            dsimp only
            let u := PNP.AlgebraicProofCore.pcrUnvar w
            have hu : u.val < st.2.1.length := by rw [hsz]; exact u.isLt
            have hlt_b : st.2.2.2.getD u.val 0 < st.1.gates.length := (hinv.2.2.2.1 u.val hu).2.2
            have hlin_b : LinearInYZ st.1 (st.2.2.2.getD u.val 0) := (hinv.2.2.2.2.1 u.val hu).2.2
            refine ⟨AlgBuilder.IsPrefix.refl b, Nat.le_add_right _ _,
              Nat.lt_of_lt_of_le hlt_b hpref.length_le, linearInYZ_mono hpref hlt_b hlin_b,
              fun {S} _ ι x => ?_⟩
            rw [hpref.evalWire_eq hlt_b, (hinv.2.2.2.2.2 ι x).2 u.val hu, hline,
              AlgCircuit.eval₂Hom_toMvPoly, evalHom_boolAxiomCircuit]
            have hwA : st.1.evalWire ι (fun idx =>
                  (ipsAxiomSub R (cnfToPolySystem R cnf) idx).evalHom ι x)
                (extPCRLitWire st.2.1 st.2.2.1 w) =
                if PNP.AlgebraicProofCore.pcrPol w then
                  st.1.evalWire ι (fun idx =>
                    (ipsAxiomSub R (cnfToPolySystem R cnf) idx).evalHom ι x) (st.2.1.getD u.val 0)
                else
                  1 - st.1.evalWire ι (fun idx =>
                    (ipsAxiomSub R (cnfToPolySystem R cnf) idx).evalHom ι x)
                    (st.2.1.getD u.val 0) := by
              dsimp only [extPCRLitWire, u]
              cases PNP.AlgebraicProofCore.pcrPol w
              · simp only [Bool.false_eq_true, ↓reduceIte]
                exact (hinv.2.2.2.2.2 ι x).1 u.val hu
              · simp only [↓reduceIte]
            change _ = (st.1.evalWire ι _ (extPCRLitWire st.2.1 st.2.2.1 w)) ^ 2 -
              st.1.evalWire ι _ (extPCRLitWire st.2.1 st.2.2.1 w)
            rw [hwA]
            cases PNP.AlgebraicProofCore.pcrPol w
            · simp only [Bool.false_eq_true, ↓reduceIte]; ring
            · simp only [↓reduceIte]
        | linCombStep a c i j =>
            dsimp only [PNP.PolynomialCalculusPHP.PCLine.Valid] at hline
            rw [hr] at hline
            dsimp only
            rcases hline with ⟨hi_p, hj_p, hpoly⟩
            have hi : i < lineWires.length := by omega
            have hj : j < lineWires.length := by omega
            simp only [hi, hj, ↓reduceDIte]
            let sA := b.emitConst a
            let s1 := sA.1.emitMul sA.2 (lineWires[i]'hi)
            let sB := s1.1.emitConst c
            let s2 := sB.1.emitMul sB.2 (lineWires[j]'hj)
            let s3 := s2.1.emitAdd s1.2 s2.2
            have hi_mem := hmemW (lineWires[i]'hi) (List.getElem_mem hi)
            have hj_mem := hmemW (lineWires[j]'hj) (List.getElem_mem hj)
            have pA : b.IsPrefix sA.1 := (b.emitConst_spec a (RingHom.id R) (fun _ => 0)).1
            have lA : sA.1.gates.length = b.gates.length + 1 :=
              (b.emitConst_spec a (RingHom.id R) (fun _ => 0)).2.1
            have sA_lt : sA.2 < sA.1.gates.length :=
              (b.emitConst_spec a (RingHom.id R) (fun _ => 0)).2.2.1
            have p1 : sA.1.IsPrefix s1.1 :=
              (sA.1.emitMul_spec sA.2 (lineWires[i]'hi) (RingHom.id R) (fun _ => 0)).1
            have l1 : s1.1.gates.length = sA.1.gates.length + 1 :=
              (sA.1.emitMul_spec sA.2 (lineWires[i]'hi) (RingHom.id R) (fun _ => 0)).2.1
            have s1_lt : s1.2 < s1.1.gates.length :=
              (sA.1.emitMul_spec sA.2 (lineWires[i]'hi) (RingHom.id R) (fun _ => 0)).2.2.1
            have pB : s1.1.IsPrefix sB.1 := (s1.1.emitConst_spec c (RingHom.id R) (fun _ => 0)).1
            have lB : sB.1.gates.length = s1.1.gates.length + 1 :=
              (s1.1.emitConst_spec c (RingHom.id R) (fun _ => 0)).2.1
            have sB_lt : sB.2 < sB.1.gates.length :=
              (s1.1.emitConst_spec c (RingHom.id R) (fun _ => 0)).2.2.1
            have p2 : sB.1.IsPrefix s2.1 :=
              (sB.1.emitMul_spec sB.2 (lineWires[j]'hj) (RingHom.id R) (fun _ => 0)).1
            have l2 : s2.1.gates.length = sB.1.gates.length + 1 :=
              (sB.1.emitMul_spec sB.2 (lineWires[j]'hj) (RingHom.id R) (fun _ => 0)).2.1
            have s2_lt : s2.2 < s2.1.gates.length :=
              (sB.1.emitMul_spec sB.2 (lineWires[j]'hj) (RingHom.id R) (fun _ => 0)).2.2.1
            have p3 : s2.1.IsPrefix s3.1 :=
              (s2.1.emitAdd_spec s1.2 s2.2 (RingHom.id R) (fun _ => 0)).1
            have l3 : s3.1.gates.length = s2.1.gates.length + 1 :=
              (s2.1.emitAdd_spec s1.2 s2.2 (RingHom.id R) (fun _ => 0)).2.1
            have s3_lt : s3.2 < s3.1.gates.length :=
              (s2.1.emitAdd_spec s1.2 s2.2 (RingHom.id R) (fun _ => 0)).2.2.1
            have p01 := pA.trans p1
            have p0B := p01.trans pB
            have p02 := p0B.trans p2
            have p03 := p02.trans p3
            have hlin1 : LinearInYZ s1.1 s1.2 :=
              linearInYZ_emitMul_pure_left (pureInX_emitConst b a) (linearInYZ_mono pA hi_mem.1 hi_mem.2)
            have hlin2 : LinearInYZ s2.1 s2.2 :=
              linearInYZ_emitMul_pure_left (pureInX_emitConst s1.1 c)
                (linearInYZ_mono (p01.trans pB) hj_mem.1 hj_mem.2)
            have hlin3 : LinearInYZ s3.1 s3.2 :=
              linearInYZ_emitAdd (linearInYZ_mono (pB.trans p2) s1_lt hlin1) hlin2
            have hle3 : s3.1.gates.length ≤ b.gates.length + 5 := by omega
            refine ⟨p03, hle3, s3_lt, hlin3, fun {S} _ ι x => ?_⟩
            rw [(s2.1.emitAdd_spec s1.2 s2.2 ι _).2.2.2.1, (pB.trans p2).evalWire_eq s1_lt,
              (sA.1.emitMul_spec sA.2 (lineWires[i]'hi) ι _).2.2.2.1,
              (b.emitConst_spec a ι _).2.2.2.1, pA.evalWire_eq hi_mem.1,
              (sB.1.emitMul_spec sB.2 (lineWires[j]'hj) ι _).2.2.2.1,
              (s1.1.emitConst_spec c ι _).2.2.2.1, p0B.evalWire_eq hj_mem.1,
              hevW i hi_p ι x, hevW j hj_p ι x, hpoly]
            simp [map_add, map_mul, MvPolynomial.eval₂Hom_C]
        | mulVarStep w i =>
            dsimp only [PNP.PolynomialCalculusPHP.PCLine.Valid] at hline
            rw [hr] at hline
            dsimp only
            rcases hline with ⟨hi_p, hpoly⟩
            have hi : i < lineWires.length := by omega
            simp only [hi, ↓reduceDIte]
            let lw := extPCRLitWire st.2.1 st.2.2.1 w
            have hw_lt : (PNP.AlgebraicProofCore.pcrUnvar w).val < st.2.1.length := by
              rw [hsz]; exact (PNP.AlgebraicProofCore.pcrUnvar w).isLt
            have hlw_b0 : lw < st.1.gates.length ∧ PureInX st.1 lw := by
              dsimp only [lw, extPCRLitWire]
              cases PNP.AlgebraicProofCore.pcrPol w
              · simp only [Bool.false_eq_true, ↓reduceIte]
                exact ⟨(hinv.2.2.2.1 _ hw_lt).2.1, (hinv.2.2.2.2.1 _ hw_lt).2.1⟩
              · simp only [↓reduceIte]
                exact ⟨(hinv.2.2.2.1 _ hw_lt).1, (hinv.2.2.2.2.1 _ hw_lt).1⟩
            have hi_mem := hmemW (lineWires[i]'hi) (List.getElem_mem hi)
            have pm := b.emitMul_spec lw (lineWires[i]'hi) (RingHom.id R) (fun _ => 0)
            have hlin_m : LinearInYZ (b.emitMul lw (lineWires[i]'hi)).1
                (b.emitMul lw (lineWires[i]'hi)).2 :=
              linearInYZ_emitMul_pure_left (pureInX_mono hpref hlw_b0.1 hlw_b0.2) hi_mem.2
            refine ⟨pm.1, by rw [pm.2.1]; omega, pm.2.2.1, hlin_m, fun {S} _ ι x => ?_⟩
            rw [(b.emitMul_spec lw (lineWires[i]'hi) ι _).2.2.2.1, hpref.evalWire_eq hlw_b0.1,
              hevW i hi_p ι x, hpoly]
            simp [map_mul, MvPolynomial.eval₂Hom_X', lw]
      have hmem1 : ∀ w ∈ lineWires ++ [step.2], w < step.1.gates.length ∧ LinearInYZ step.1 w := by
        intro w hw
        rcases List.mem_append.mp hw with hw' | hw'
        · have hm' := hmemW w hw'
          exact ⟨Nat.lt_of_lt_of_le hm'.1 hstep.1.length_le, linearInYZ_mono hstep.1 hm'.1 hm'.2⟩
        · rcases List.mem_singleton.mp hw' with rfl
          exact ⟨hstep.2.2.1, hstep.2.2.2.1⟩
      have hev1 : ∀ (i : Nat) (hi : i < (prev ++ [line.poly]).length)
          {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
          let xyz := fun idx => (ipsAxiomSub R (cnfToPolySystem R cnf) idx).evalHom ι x
          let wAssign : Fin (2 * (n + k)) → S :=
            fun w => st.1.evalWire ι xyz (extPCRLitWire st.2.1 st.2.2.1 w)
          let lw1 := lineWires ++ [step.2]
          let pv1 := prev ++ [line.poly]
          step.1.evalWire ι xyz (lw1[i]'(by
            dsimp only [lw1]; simp only [List.length_append, List.length_singleton] at hi ⊢; omega)) =
            MvPolynomial.eval₂Hom ι wAssign
              (PNP.PolynomialCalculusPHP.sparsePolyToMvPoly (pv1[i]'hi)) := by
        intro i hi S _ ι x xyz wAssign lw1 pv1
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hlt_p : i < prev.length
        · dsimp only [lw1, pv1]
          rw [List.getElem_append_left (by omega : i < lineWires.length),
            List.getElem_append_left hlt_p, hstep.1.evalWire_eq (hmemW _ (List.getElem_mem (by omega))).1]
          exact hevW i hlt_p ι x
        · have hi_eq : i = prev.length := by omega
          subst hi_eq
          dsimp only [lw1, pv1]
          rw [List.getElem_append_right (by omega : lineWires.length ≤ prev.length),
            List.getElem_append_right (le_refl _)]
          have hs1 : prev.length - lineWires.length = 0 := by omega
          have hs2 : prev.length - prev.length = 0 := Nat.sub_self _
          simp only [hs1, hs2, List.getElem_singleton]
          exact hstep.2.2.2.2 ι x
      have hih := emitExtPCSteps_spec cnf k extDefs hlen hval st hsz hinv hbase hext rest
        (hpref.trans hstep.1) (by simp [hlenW]) hmem1 hev1 hrest
      refine ⟨hstep.1.trans hih.1, ?_, ?_, hih.2.2.2.1, ?_⟩
      · have hg1 : (emitExtPCSteps cnf.length (cnfToPolySystem R cnf).length k hm
            st.2.1 st.2.2.1 st.2.2.2 step.1 (lineWires ++ [step.2]) rest).1.gates.length ≤
            step.1.gates.length + 5 * rest.length := hih.2.1
        have hg2 : step.1.gates.length ≤ b.gates.length + 5 := hstep.2.1
        dsimp only [emitExtPCSteps]
        change (emitExtPCSteps cnf.length (cnfToPolySystem R cnf).length k hm
            st.2.1 st.2.2.1 st.2.2.2 step.1 (lineWires ++ [step.2]) rest).1.gates.length ≤
          b.gates.length + 5 * (line :: rest).length
        simp only [List.length_cons]
        omega
      · dsimp only [emitExtPCSteps]
        change (emitExtPCSteps cnf.length (cnfToPolySystem R cnf).length k hm
            st.2.1 st.2.2.1 st.2.2.2 step.1 (lineWires ++ [step.2]) rest).2.length =
          lineWires.length + (line :: rest).length
        rw [hih.2.2.1, List.length_append, List.length_singleton, List.length_cons]; omega
      · intro i hi S _ ι x xyz wAssign ys
        let ys1 := (prev ++ [line.poly]) ++ rest.map (fun l => l.poly)
        have heq_list : ys1 = ys := by dsimp only [ys1, ys]; simp
        have hi' : i < ys1.length := by rw [heq_list]; exact hi
        have hres := hih.2.2.2.2 i hi' ι x
        have hys_item : ys1[i]'hi' = ys[i]'hi := by
          apply Option.some.inj
          rw [← List.getElem?_eq_getElem hi', ← List.getElem?_eq_getElem hi, heq_list]
        dsimp only [emitExtPCSteps]
        dsimp only at hres
        dsimp only [ys1] at hys_item
        rw [← hys_item]
        exact hres

private def extPCInitEnv {R : Type} [CommRing R] {n : Nat} (axioms : List (AlgCircuit R n)) :
    AlgBuilder R (n + axioms.length + n) × List Nat × List Nat × List Nat :=
  let b0 := initIPSBuilder R n axioms.length
  let ps0 := (List.finRange n).map fun v : Fin n => 3 + v.val
  let sNeg := emitOneSubList b0 ps0
  let sBool := emitBoolZVars n axioms.length sNeg.1 (List.finRange n)
  (sBool.1, ps0, sNeg.2, sBool.2)

private theorem extPCInitEnv_spec {R : Type} [CommRing R] {n : Nat}
    (axioms : List (AlgCircuit R n)) :
    let st0 := extPCInitEnv axioms
    st0.1.gates.length = 3 + 4 * n ∧
    st0.2.1.length = n ∧
    ExtWireInv axioms st0 ∧
    ∀ (u : Fin n) {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
      st0.1.evalWire ι (fun idx => (ipsAxiomSub R axioms idx).evalHom ι x)
        (st0.2.1.getD u.val 0) = x u := by
  dsimp only [extPCInitEnv]
  let b0 := initIPSBuilder R n axioms.length
  let ps0 := (List.finRange n).map fun v : Fin n => 3 + v.val
  have h0 := initIPSBuilder_spec R n axioms.length
  have hps0_len : ps0.length = n := by simp [ps0]
  have hps0_props : ∀ w ∈ ps0, w < b0.gates.length ∧ PureInX b0 w := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨u, _, rfl⟩
    exact ⟨by rw [h0.2.1]; omega, (h0.2.2.1 u).1⟩
  have hsNeg := emitOneSubList_spec ps0 h0.1 (fun w hw => (hps0_props w hw).1)
  have hsNeg_pure := emitOneSubList_pure ps0 h0.1 hps0_props
  have hsBool := emitBoolZVars_spec n axioms.length (List.finRange n) (emitOneSubList b0 ps0).1
  have hpref0 : b0.IsPrefix (emitBoolZVars n axioms.length (emitOneSubList b0 ps0).1
      (List.finRange n)).1 := hsNeg.1.trans hsBool.1
  have hst0_len : (emitBoolZVars n axioms.length (emitOneSubList b0 ps0).1
      (List.finRange n)).1.gates.length = 3 + 4 * n := by
    rw [hsBool.2.1, hsNeg.2.1, h0.2.1, hps0_len, List.length_finRange]; omega
  have hps0_getD : ∀ i (hi : i < n), ps0.getD i 0 = 3 + i := fun i hi => by
    rw [list_getD_eq_getElem_of_lt ps0 (by rw [hps0_len]; exact hi)]
    simp [ps0]
  have hpi_lt_fn : ∀ i (hi : i < n), ps0.getD i 0 < b0.gates.length := fun i hi => by
    rw [hps0_getD i hi]; change 3 + i < (initIPSBuilder R n axioms.length).gates.length
    rw [h0.2.1]; exact Nat.add_lt_add_left hi 3
  refine ⟨hst0_len, hps0_len, ⟨h0.1.mono hpref0, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hsNeg.2.2.1, hps0_len]
  · rw [hsBool.2.2.1, hps0_len, List.length_finRange]
  · intro i hi
    have hi' : i < n := by rw [hps0_len] at hi; exact hi
    have hni_len : i < (emitOneSubList b0 ps0).2.length := by rw [emitOneSubList_length, hps0_len]; exact hi'
    have hni : (emitOneSubList b0 ps0).2.getD i 0 < (emitOneSubList b0 ps0).1.gates.length := by
      rw [list_getD_eq_getElem_of_lt _ hni_len]
      exact hsNeg.2.2.2.1 i (by rw [hps0_len]; exact hi')
    have hbi_len : i < (emitBoolZVars n axioms.length (emitOneSubList b0 ps0).1
        (List.finRange n)).2.length := by
      rw [emitBoolZVars_length, List.length_finRange]; exact hi'
    have hbi : (emitBoolZVars n axioms.length (emitOneSubList b0 ps0).1
        (List.finRange n)).2.getD i 0 <
        (emitBoolZVars n axioms.length (emitOneSubList b0 ps0).1
          (List.finRange n)).1.gates.length := by
      rw [list_getD_eq_getElem_of_lt _ hbi_len]
      exact (hsBool.2.2.2.1 i (by rw [List.length_finRange]; exact hi')).1
    exact ⟨Nat.lt_of_lt_of_le (hpi_lt_fn i hi') hpref0.length_le,
      Nat.lt_of_lt_of_le hni hsBool.1.length_le, hbi⟩
  · intro i hi
    have hi' : i < n := by rw [hps0_len] at hi; exact hi
    have hpi_pure : PureInX b0 (ps0.getD i 0) := by
      rw [hps0_getD i hi']
      exact (h0.2.2.1 ⟨i, hi'⟩).1
    have hni_len : i < (emitOneSubList b0 ps0).2.length := by rw [emitOneSubList_length, hps0_len]; exact hi'
    have hni_lt : (emitOneSubList b0 ps0).2.getD i 0 <
        (emitOneSubList b0 ps0).1.gates.length := by
      rw [list_getD_eq_getElem_of_lt _ hni_len]
      exact hsNeg.2.2.2.1 i (by rw [hps0_len]; exact hi')
    have hni_pure : PureInX (emitOneSubList b0 ps0).1 ((emitOneSubList b0 ps0).2.getD i 0) := by
      rw [list_getD_eq_getElem_of_lt _ hni_len]
      exact hsNeg_pure i hni_len
    have hbi_len : i < (emitBoolZVars n axioms.length (emitOneSubList b0 ps0).1
        (List.finRange n)).2.length := by
      rw [emitBoolZVars_length, List.length_finRange]; exact hi'
    have hbi_lin : LinearInYZ (emitBoolZVars n axioms.length (emitOneSubList b0 ps0).1
        (List.finRange n)).1
        ((emitBoolZVars n axioms.length (emitOneSubList b0 ps0).1
          (List.finRange n)).2.getD i 0) := by
      rw [list_getD_eq_getElem_of_lt _ hbi_len]
      exact (hsBool.2.2.2.1 i (by rw [List.length_finRange]; exact hi')).2
    exact ⟨pureInX_mono hpref0 (hpi_lt_fn i hi') hpi_pure, pureInX_mono hsBool.1 hni_lt hni_pure, hbi_lin⟩
  · intro S _ ι x xyz
    constructor
    · intro i hi
      have hi' : i < n := by rw [hps0_len] at hi; exact hi
      have hni_len : i < (emitOneSubList b0 ps0).2.length := by rw [emitOneSubList_length, hps0_len]; exact hi'
      have hni_lt : (emitOneSubList b0 ps0).2.getD i 0 <
          (emitOneSubList b0 ps0).1.gates.length := by
        rw [list_getD_eq_getElem_of_lt _ hni_len]
        exact hsNeg.2.2.2.1 i (by rw [hps0_len]; exact hi')
      rw [hsBool.1.evalWire_eq hni_lt, list_getD_eq_getElem_of_lt _ hni_len,
        hsNeg.2.2.2.2 i (by rw [hps0_len]; exact hi') ι xyz,
        hpref0.evalWire_eq (hpi_lt_fn i hi'), list_getD_eq_getElem_of_lt ps0 hi]
    · intro i hi
      have hi' : i < n := by rw [hps0_len] at hi; exact hi
      have hbi_len : i < (emitBoolZVars n axioms.length (emitOneSubList b0 ps0).1
          (List.finRange n)).2.length := by
        rw [emitBoolZVars_length, List.length_finRange]; exact hi'
      rw [list_getD_eq_getElem_of_lt _ hbi_len,
        hsBool.2.2.2.2 i (by rw [List.length_finRange]; exact hi') ι xyz,
        hpref0.evalWire_eq (hpi_lt_fn i hi'), hps0_getD i hi']
      simp only [List.getElem_finRange, Fin.cast_mk]
      rw [h0.2.2.2 ι xyz ⟨i, hi'⟩]
      dsimp only [xyz]
      rw [ipsAxiomSub_right_eval_ext axioms ι x ⟨i, hi'⟩,
        ipsAxiomSub_lt_eval_ext axioms ι x ⟨i, hi'⟩]
  · intro u S _ ι x
    have hlt_u : 3 + u.val < b0.gates.length := by rw [← hps0_getD u.val u.isLt]; exact hpi_lt_fn u.val u.isLt
    rw [hps0_getD u.val u.isLt, hpref0.evalWire_eq hlt_u, h0.2.2.2 ι _ u]
    exact ipsAxiomSub_lt_eval_ext axioms ι x u

private def extPCBuildState {R : Type} [CommRing R] {n : Nat} {cnf : CNF n}
    (π : ExtPCProof R cnf) :
    AlgBuilder R (n + (cnfToPolySystem R cnf).length + n) × List Nat :=
  let axioms := cnfToPolySystem R cnf
  let st0 := extPCInitEnv axioms
  let stExt := emitExtDefsIPS st0 π.extDefs
  let hm : cnf.length ≤ axioms.length := by simp [axioms, cnfToPolySystem]
  emitExtPCSteps cnf.length axioms.length π.extCount hm
    stExt.2.1 stExt.2.2.1 stExt.2.2.2 stExt.1 [] π.pcProof.lines

private theorem extPCBuildState_spec_aux {R : Type} [CommRing R] {n : Nat} {cnf : CNF n}
    (π : ExtPCProof R cnf) :
    let res := extPCBuildState π
    res.1.gates.length ≤ 3 + 4 * n + 7 * π.extCount + 5 * π.pcProof.lines.length ∧
    res.2.length = π.pcProof.lines.length ∧
    (∀ w ∈ res.2, w < res.1.gates.length ∧ LinearInYZ res.1 w) ∧
    ∀ (hne : res.2 ≠ []) {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
      res.1.evalWire ι (fun idx => (ipsAxiomSub R (cnfToPolySystem R cnf) idx).evalHom ι x)
        (res.2.getLast hne) = 1 := by
  dsimp only [extPCBuildState]
  let axioms := cnfToPolySystem R cnf
  let st0 := extPCInitEnv axioms
  let stExt := emitExtDefsIPS st0 π.extDefs
  let hm : cnf.length ≤ axioms.length := by simp [axioms, cnfToPolySystem]
  let res := emitExtPCSteps cnf.length axioms.length π.extCount hm
    stExt.2.1 stExt.2.2.1 stExt.2.2.2 stExt.1 [] π.pcProof.lines
  have h0 := extPCInitEnv_spec axioms
  have hExt := emitExtDefsIPS_spec axioms π.extCount 0 π.extDefs st0
    (by rw [h0.2.1, Nat.add_zero]) (by rw [Nat.zero_add, π.extLen]) π.extValid h0.2.2.1
  rcases hExt.2.2.1 with ⟨sufP, sufN, sufB, hpL, hnL, hbL, hpEq, hnEq, hbEq⟩
  have hsz : stExt.2.1.length = n + π.extCount := by
    rw [hpEq, List.length_append, h0.2.1, hpL, π.extLen]
  have hbase : ∀ (u : Fin n) {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
      stExt.1.evalWire ι (fun idx => (ipsAxiomSub R axioms idx).evalHom ι x)
        (stExt.2.1.getD u.val 0) = x u := by
    intro u S _ ι x
    have hget_ext : stExt.2.1.getD u.val 0 = st0.2.1.getD u.val 0 := by
      rw [hpEq]
      exact list_getD_append_left_ext st0.2.1 sufP (by rw [h0.2.1]; exact u.isLt)
    have hlt_u : st0.2.1.getD u.val 0 < st0.1.gates.length :=
      (h0.2.2.1.2.2.2.1 u.val (by rw [h0.2.1]; exact u.isLt)).1
    rw [hget_ext, hExt.1.evalWire_eq hlt_u]
    exact h0.2.2.2 u ι x
  have hext : ∀ (j : Nat) (hj : j < π.extDefs.length) {S : Type} [CommRing S]
      (ι : R →+* S) (x : Fin n → S),
      let xyz := fun idx => (ipsAxiomSub R axioms idx).evalHom ι x
      stExt.1.evalWire ι xyz (stExt.2.1.getD (n + j) 0) =
        stExt.1.evalWire ι xyz (extLitWire stExt.2.1 stExt.2.2.1 (π.extDefs[j]'hj).lit1) *
          stExt.1.evalWire ι xyz (extLitWire stExt.2.1 stExt.2.2.1 (π.extDefs[j]'hj).lit2) := by
    intro j hj S _ ι x xyz
    have h := hExt.2.2.2.2 j hj ι x
    rw [h0.2.1] at h
    exact h
  have hPC := emitExtPCSteps_spec cnf π.extCount π.extDefs π.extLen π.extValid stExt hsz
    hExt.2.2.2.1 hbase hext π.pcProof.lines (AlgBuilder.IsPrefix.refl stExt.1) rfl
    (fun _ h => absurd h List.not_mem_nil) (fun _ hi => absurd hi (Nat.not_lt_zero _))
    π.pcProof.valid
  refine ⟨?_, ?_, hPC.2.2.2.1, ?_⟩
  · have h1 : res.1.gates.length ≤ stExt.1.gates.length + 5 * π.pcProof.lines.length := hPC.2.1
    have h2 : stExt.1.gates.length = st0.1.gates.length + 7 * π.extDefs.length := hExt.2.1
    have h3 : st0.1.gates.length = 3 + 4 * n := h0.1
    rw [π.extLen, h3] at h2
    rw [h2] at h1
    change res.1.gates.length ≤ _
    exact le_trans h1 (by omega)
  · rw [hPC.2.2.1, List.length_nil, Nat.zero_add]
  · intro hne S _ ι x
    let xyz := fun idx => (ipsAxiomSub R axioms idx).evalHom ι x
    have hlen_res : res.2.length = π.pcProof.lines.length := by
      rw [hPC.2.2.1, List.length_nil, Nat.zero_add]
    have hpos : 0 < π.pcProof.lines.length := List.length_pos_of_ne_nil π.pcProof.nonempty
    let lastIdx := π.pcProof.lines.length - 1
    let ys := [] ++ π.pcProof.lines.map (fun l => l.poly)
    have hlast_lt : lastIdx < ys.length := by
      simp [ys, lastIdx, hpos]
    have hget_res : res.2.getLast hne =
        res.2[lastIdx]'(by rw [hlen_res]; exact Nat.sub_lt hpos (by omega)) := by
      rw [List.getLast_eq_getElem]; congr 1; omega
    have hget_pc : π.pcProof.lines.getLast π.pcProof.nonempty =
        π.pcProof.lines[lastIdx]'(Nat.sub_lt hpos (by omega)) :=
      List.getLast_eq_getElem π.pcProof.nonempty
    rw [hget_res]
    have hev := hPC.2.2.2.2 lastIdx hlast_lt ι x
    let ys0 := π.pcProof.lines.map (fun l => l.poly)
    have hpoly_eq : ys0[lastIdx]'(by simpa [ys, ys0] using hlast_lt) =
        (π.pcProof.lines.getLast π.pcProof.nonempty).poly := by
      simp only [ys0, List.getElem_map, hget_pc]
    dsimp only at hev
    let wAssign : Fin (2 * (n + π.extCount)) → S :=
      fun w => stExt.1.evalWire ι xyz (extPCRLitWire stExt.2.1 stExt.2.2.1 w)
    change res.1.evalWire ι xyz _ = MvPolynomial.eval₂Hom ι wAssign
      (PNP.PolynomialCalculusPHP.sparsePolyToMvPoly
        (ys0[lastIdx]'(by simpa [ys, ys0] using hlast_lt))) at hev
    rw [hpoly_eq, π.pcProof.derives_one, map_one] at hev
    exact hev

private theorem extPCBuildState_ne {R : Type} [CommRing R] {n : Nat} {cnf : CNF n}
    (π : ExtPCProof R cnf) : (extPCBuildState π).2 ≠ [] := by
  intro hem
  have hlen : (extPCBuildState π).2.length = π.pcProof.lines.length :=
    (extPCBuildState_spec_aux π).2.1
  rw [hem, List.length_nil] at hlen
  exact π.pcProof.nonempty (List.eq_nil_of_length_eq_zero hlen.symm)

private def extPCOutWire {R : Type} [CommRing R] {n : Nat} {cnf : CNF n}
    (π : ExtPCProof R cnf) : Nat :=
  (extPCBuildState π).2.getLast (extPCBuildState_ne π)

private theorem extPCOutWire_lin {R : Type} [CommRing R] {n : Nat} {cnf : CNF n}
    (π : ExtPCProof R cnf) : LinearInYZ (extPCBuildState π).1 (extPCOutWire π) :=
  ((extPCBuildState_spec_aux π).2.2.1 (extPCOutWire π)
    (List.getLast_mem (extPCBuildState_ne π))).2

private theorem extPCOutWire_one {R : Type} [CommRing R] {n : Nat} {cnf : CNF n}
    (π : ExtPCProof R cnf) {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S) :
    (extPCBuildState π).1.evalWire ι
      (fun idx => (ipsAxiomSub R (cnfToPolySystem R cnf) idx).evalHom ι x)
      (extPCOutWire π) = 1 :=
  (extPCBuildState_spec_aux π).2.2.2 (extPCBuildState_ne π) ι x

/-- Direct compilation of an Extended Polynomial Calculus refutation `π : ExtPCProof R cnf`
over any commutative ring `R` into both a general `IPSProof R` of linear size `O(π.size + cnfSize)`
and a `LinearIPSProof R` of quadratic size `O((π.size + cnfSize)^2)`. -/
def extPC_to_ips_and_linearIPS {R : Type} [CommRing R] {n : Nat} {cnf : CNF n}
    (π : ExtPCProof R cnf) :
    IPSProof R (cnfToPolySystem R cnf) × LinearIPSProof R (cnfToPolySystem R cnf) :=
  extractIPSAndLinearIPS (cnfToPolySystem R cnf) (extPCBuildState π).1
    (extPCOutWire π) (extPCOutWire_lin π) (fun ι x => extPCOutWire_one π ι x)

/-- Linear size bound `O(π.size + cnfSize cnf + n)` for `IPSProof` compiled from `ExtPCProof`,
and quadratic size bound `O((π.size + cnfSize cnf + n)^2)` for `LinearIPSProof`. -/
theorem extPC_to_ips_and_linearIPS_size_le {R : Type} [CommRing R] {n : Nat} {cnf : CNF n}
    (π : ExtPCProof R cnf) :
    (extPC_to_ips_and_linearIPS π).1.size ≤ 7 * (π.size + cnfSize cnf + n + 2) ∧
    (extPC_to_ips_and_linearIPS π).2.size ≤ 12 * (π.size + cnfSize cnf + n + 2) ^ 2 := by
  dsimp only [extPC_to_ips_and_linearIPS]
  have hbd := extractIPSAndLinearIPS_size_bounds (cnfToPolySystem R cnf) (extPCBuildState π).1
    (extPCOutWire π) (extPCOutWire_lin π) (fun ι x => extPCOutWire_one π ι x)
  have hspec := extPCBuildState_spec_aux π
  have hg : (extPCBuildState π).1.gates.length ≤
      3 + 4 * n + 7 * π.extCount + 5 * π.pcProof.lines.length :=
    hspec.1
  have hlines := π.pcProof.lines_length_le_size
  have hsz : π.size = π.extCount + π.pcProof.size := rfl
  have hcnf := cnfToPolySystem_length_le_ext (R := R) cnf
  let Z : Nat := π.size + cnfSize cnf + n + 2
  have hg_le : (extPCBuildState π).1.gates.length + 1 ≤ 7 * Z := by
    dsimp only [Z]
    omega
  constructor
  · rw [hbd.1]; exact hg_le
  · have hm1 : (cnfToPolySystem R cnf).length + n ≤ Z := by
      dsimp only [Z]; omega
    have hm2 : (extPCBuildState π).1.gates.length + 3 * n + (cnfToPolySystem R cnf).length + 4 ≤
        11 * Z := by
      dsimp only [Z]; omega
    have hmul : ((cnfToPolySystem R cnf).length + n) *
        ((extPCBuildState π).1.gates.length + 3 * n + (cnfToPolySystem R cnf).length + 4) ≤
        Z * (11 * Z) :=
      Nat.mul_le_mul hm1 hm2
    have h1Z : 1 ≤ Z ^ 2 := by
      have : 2 ≤ Z := by dsimp only [Z]; omega
      nlinarith
    have hfin : Z * (11 * Z) + 1 ≤ 12 * Z ^ 2 := by
      have h11 : Z * (11 * Z) = 11 * Z ^ 2 := by ring
      rw [h11]; omega
    exact le_trans hbd.2 (le_trans (Nat.add_le_add_right hmul 1) hfin)

/-- Linear IPS polynomially simulates Extended Polynomial Calculus (`ExtPC_R ≤_p IPS_LIN,R`)
over every nontrivial commutative ring `R`. -/
theorem ips_lin_p_simulates_extPC (R : Type) [CommRing R] [Nontrivial R] :
    PSimulates (linearIPSCNFSystem R) (extPCCNFSystem R) := by
  refine ⟨12, 2, fun {n cnf} π => ?_⟩
  exact ⟨(extPC_to_ips_and_linearIPS π).2, (extPC_to_ips_and_linearIPS_size_le π).2⟩

/-- General IPS polynomially simulates Linear IPS (`IPS_LIN,R ≤_p IPS_R`) over every
nontrivial commutative ring `R`. -/
theorem ips_p_simulates_linearIPS (R : Type) [CommRing R] [Nontrivial R] :
    PSimulates (ipsCNFSystem R) (linearIPSCNFSystem R) := by
  refine ⟨8, 1, fun {n cnf} π => ?_⟩
  refine ⟨linearIPS_to_ips π, ?_⟩
  have h := linearIPS_to_ips_size_le π
  simp only [Nat.pow_one]
  exact le_trans h (by
    change 4 * π.size + 4 ≤ 8 * (π.size + cnfSize cnf + n + 2)
    omega)

/-- General IPS polynomially simulates Extended Polynomial Calculus (`ExtPC_R ≤_p IPS_R`)
over every nontrivial commutative ring `R`. -/
theorem ips_p_simulates_extPC (R : Type) [CommRing R] [Nontrivial R] :
    PSimulates (ipsCNFSystem R) (extPCCNFSystem R) := by
  refine ⟨7, 1, fun {n cnf} π => ?_⟩
  simpa only [Nat.pow_one] using ⟨(extPC_to_ips_and_linearIPS π).1,
    (extPC_to_ips_and_linearIPS_size_le π).1⟩

/-! ## Section 2: Algebraic Formula vs. Monomial Proof Complexity Grand Atlas -/

/-- Unified grand atlas theorem uniting the algebraic formula-size versus monomial-size proof
complexity hierarchy across arbitrary fields, characteristic-`0` fields, `𝔽_2`, and `ℚ`:

1. **All-Field Monomial-to-Formula Strict Lattice (`[Field F]`):**
   `NS_F ⊊_p PC_F ≤_p PCR_F ⊊_p ExtPC_F ≤_p IPS_LIN,F ≤_p IPS_F`, with `ExtPC_F` `p`-simulating
   `PK-Frege`, `EF`, and `PC_F` while exponentially beating `DAG-Res`, `PC_F`, `PCR_F`, and `NS_F`.
2. **General-Ring Algebraic Formula Lattice (`[CommRing R] [Nontrivial R]`):**
   `AlgFrege_R` simulates `PCR_R`, `PC_R`, and `DAG-Frege` while compiling polynomially into
   `IPS_LIN,R` and `IPS_R`; `ExtPC_R` simulates `ER`, `EF`, `PCR_R`, and `PC_R` while compiling
   polynomially into `IPS_LIN,R` and `IPS_R`.
3. **Characteristic-Zero Extension-Free Separation (`[Field F] [CharZero F]`):**
   Grigoriev–Hirsch polynomial-size extension-free `AlgFrege` refutations of `phpCNF n` together
   with Razborov's exponential monomial PC lower bound establish `PC_F ⊊_p AlgFrege_F`.
4. **Characteristic-Two Equivalence (`𝔽_2`):** `ExtPC_{ZMod 2} ≡_p EF` and `IPS_{ZMod 2}`
   strictly dominates `DAG-Res`.
5. **Restricted `IPS_LIN` Hierarchy (`ℚ`) & Valiant Synthesis:**
   `NS_ℚ ⊊_p FixedOrder-ROABP-IPS_LIN,ℚ ≤_p ROABP-IPS_LIN,ℚ ⊊_p IPS_LIN,ℚ`,
   `Depth3-ΣΠΣ-IPS_LIN,ℚ(d) ⊊_p IPS_LIN,ℚ`, `Multilinear-ΣΠΣ-IPS_LIN,ℚ ⊊_p IPS_LIN,ℚ`,
   `PC_ℚ ⊊_p IPS_LIN,ℚ`, plus `ips_hierarchy_synthesis` (`EF, Frege, PK-Frege ≤_p IPS_R`
   and superpolynomial `IPS` lower bounds imply `VNP ⊄ VP / poly` and `VP ≠ VNP`). -/
theorem algebraic_formula_vs_monomial_grand_atlas :
    (∀ (F : Type) [Field F],
      PSimulates (PNP.AlgebraicProofCore.pcCNFSystem F) (PNP.AlgebraicProofCore.algNSCNFSystem F) ∧
      ¬ PSimulates (PNP.AlgebraicProofCore.algNSCNFSystem F) (PNP.AlgebraicProofCore.pcCNFSystem F) ∧
      PSimulates (PNP.AlgebraicProofCore.pcrCNFSystem F) (PNP.AlgebraicProofCore.pcCNFSystem F) ∧
      PSimulates (extPCCNFSystem F) (PNP.AlgebraicProofCore.pcrCNFSystem F) ∧
      ¬ PSimulates (PNP.AlgebraicProofCore.pcrCNFSystem F) (extPCCNFSystem F) ∧
      PSimulates (linearIPSCNFSystem F) (extPCCNFSystem F) ∧
      PSimulates (ipsCNFSystem F) (linearIPSCNFSystem F) ∧
      PSimulates (ipsCNFSystem F) (extPCCNFSystem F) ∧
      PSimulates (extPCCNFSystem F) PNP.BussFregePHP.pkFregeSystem ∧
      ¬ PSimulates PNP.BoundedDepthFregeAndInterpolation.dagResSystem (extPCCNFSystem F)) ∧
    (∀ (R : Type) [CommRing R] [Nontrivial R],
      PSimulates (algFregeCNFSystem R) (PNP.AlgebraicProofCore.pcrCNFSystem R) ∧
      PSimulates (algFregeCNFSystem R) (PNP.PolynomialCalculusPHP.pcCNFSystem R) ∧
      PSimulates (algFregeCNFSystem R) dagFregeCNFSystem ∧
      PSimulates (linearIPSCNFSystem R) (algFregeCNFSystem R) ∧
      PSimulates (ipsCNFSystem R) (algFregeCNFSystem R) ∧
      PSimulates (extPCCNFSystem R) PNP.ExtendedResAndPR.efSymbolSystem ∧
      PSimulates (linearIPSCNFSystem R) (extPCCNFSystem R) ∧
      PSimulates (ipsCNFSystem R) (linearIPSCNFSystem R) ∧
      PSimulates (ipsCNFSystem R) (extPCCNFSystem R)) ∧
    (∀ (F : Type) [Field F] [CharZero F],
      (∃ C K : Nat, ∀ n : Nat,
        ∃ π : AlgFregeProof F (cnfToAlgAxioms F (phpCNF n)), π.size ≤ C * (n + 2) ^ K) ∧
      (PSimulates (algFregeCNFSystem F) (PNP.PolynomialCalculusPHP.pcCNFSystem F) ∧
        ¬ PSimulates (PNP.PolynomialCalculusPHP.pcCNFSystem F) (algFregeCNFSystem F)) ∧
      (PSimulates (algFregeCNFSystem F) (PNP.AlgebraicProofCore.pcCNFSystem F) ∧
        ¬ PSimulates (PNP.AlgebraicProofCore.pcCNFSystem F) (algFregeCNFSystem F))) ∧
    (PSimulates (extPCCNFSystem (ZMod 2)) PNP.ExtendedResAndPR.efSymbolSystem ∧
      PSimulates PNP.ExtendedResAndPR.efSymbolSystem (extPCCNFSystem (ZMod 2))) ∧
    (StrictlyPDominatesCircuit (fixedOrderROABPIPSCircuitSystem ℚ) (nsCircuitSystem ℚ) ∧
      StrictlyPDominatesCircuit (roabpIPSLinCircuitSystem ℚ) (nsCircuitSystem ℚ) ∧
      ¬ PSimulatesCircuit (pcCircuitSystem ℚ) (fixedOrderROABPIPSCircuitSystem ℚ) ∧
      ¬ PSimulatesCircuit (pcCircuitSystem ℚ) (roabpIPSLinCircuitSystem ℚ) ∧
      StrictlyPDominatesCircuit (linearIPSCircuitSystem ℚ) (pcCircuitSystem ℚ) ∧
      StrictlyPDominatesCircuit (linearIPSCircuitSystem ℚ) (nsCircuitSystem ℚ) ∧
      PSimulatesCircuit (roabpIPSLinCircuitSystem ℚ) (fixedOrderROABPIPSCircuitSystem ℚ) ∧
      StrictlyPDominatesCircuit (linearIPSCircuitSystem ℚ) (fixedOrderROABPIPSCircuitSystem ℚ) ∧
      StrictlyPDominatesCircuit (linearIPSCircuitSystem ℚ) (roabpIPSLinCircuitSystem ℚ) ∧
      (∀ d : Nat,
        StrictlyPDominatesCircuit (linearIPSCircuitSystem ℚ) (depth3SPSIPSLinCircuitSystem ℚ d)) ∧
      StrictlyPDominatesCircuit (linearIPSCircuitSystem ℚ) (multilinearSPSIPSLinCircuitSystem ℚ)) ∧
    ((∀ (R : Type) [CommRing R] [Nontrivial R],
        PSimulates (ipsCNFSystem R) PNP.IdealProofSystem.efSymbolSystem ∧
        PSimulates (ipsCNFSystem R) PNP.IdealProofSystem.fregeSymbolSystem ∧
        PSimulates (ipsCNFSystem R) PNP.BussFregePHP.pkFregeSystem) ∧
      (∀ n : Nat, ∃ π : IPSProof Rat (cnfToPolySystem Rat (phpCNF n)),
        π.size ≤ 49 * (n + 2) ^ 3) ∧
      (PSimulates (ipsCNFSystem Rat) PNP.BussFregePHP.treeResSystem ∧
        ¬ PSimulates PNP.BussFregePHP.treeResSystem (ipsCNFSystem Rat)) ∧
      (PSimulates (ipsCNFSystem (ZMod 2)) PNP.BoundedDepthFregeAndInterpolation.dagResSystem ∧
        ¬ PSimulates PNP.BoundedDepthFregeAndInterpolation.dagResSystem (ipsCNFSystem (ZMod 2))) ∧
      (∀ d : Nat, PSimulates (ipsCNFSystem Rat) (ac0PKFregeSystem d) ∧
        ¬ PSimulates (ac0PKFregeSystem d) (ipsCNFSystem Rat)) ∧
      (∀ (R : Type) [CommRing R], InVNP R (permanentFamily R)) ∧
      (∀ (R : Type) [CommRing R] (F : ExplicitUnsatCNFFamily),
        (RequiresSuperpolyIPS R F → VNPNotInAlgPolySize R ∧ VPNeVNP R) ∧
        (RequiresSuperpolyPolyDegIPS R F → VPNeVNP R)) ∧
      ((∃ S : CookReckhowSystem, PolyBoundedFor S) ↔ InNP unSatWord)) := by
  refine ⟨?_, ?_, ?_, extPC_zmod2_p_equiv_ef, fstw_restricted_ips_hierarchy_atlas, ?_⟩
  · intro F _
    have hns := PNP.BCIPPebblingNSVsPCExponentialSep.algNS_strictly_p_dominated_by_pc_all_fields F
    have hext := pc_strictly_p_dominated_by_extPC_all_fields F
    exact ⟨hns.1, hns.2.2.2.1, hns.2.1, hext.2.1.1, hext.2.1.2,
      ips_lin_p_simulates_extPC F, ips_p_simulates_linearIPS F, ips_p_simulates_extPC F,
      hext.2.2.2.2, hext.2.2.2.1⟩
  · intro R _ _
    have haf := algFrege_p_simulates_in_ips R
    have hpc := pc_p_simulates_in_algFrege R
    exact ⟨pcr_p_simulates_in_algFrege R, hpc.2, dagFrege_p_simulates_in_algFrege R,
      haf.2, haf.1, ef_p_simulates_in_extPC R,
      ips_lin_p_simulates_extPC R, ips_p_simulates_linearIPS R, ips_p_simulates_extPC R⟩
  · intro F _ _
    have hgh := pc_strictly_p_dominated_by_algFrege_charZero F
    exact ⟨grigoriev_hirsch_php_poly_algFrege F, hgh.1, hgh.2⟩
  · exact ips_hierarchy_synthesis

end PNP.AlgebraicFormulaVsMonomialGrandAtlas

