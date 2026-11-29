/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.IdealProofSystemSimulations

/-!
# Grochow–Pitassi `IPS`: `PK-Frege` Simulation, `VP` vs `VNP`, & Proof-Complexity Synthesis

This module completes the Grochow–Pitassi (*Circuit Complexity, Proof Complexity, and Polynomial
Identity Testing: The Ideal Proof System*, J. ACM 65(6), Article 37, 2018) mechanization atop
`PNP.IdealProofSystemCore` and `PNP.IdealProofSystemSimulations`:

1. **`IPS` & `IPS_LIN` Polynomial-Size Simulation of Gentzen `PK` (`pkFregeSystem`) and
   Unconditional Strict Dominance (`Section 1`):**
   - Proves general transitivity of `PSimulates` (`pSimulates_trans`).
   - Compiles unrestricted XOR-free Gentzen `PK` sequent refutations (`BussFregePHP.FregeRefutation`
     / `pkFregeSystem`) over **any** nontrivial commutative ring `R` into `IPSProof R` (`O(|π|^3)`
     gates) and `LinearIPSProof R` (`ips_simulates_pkFrege_poly`, `ips_p_simulates_pkFrege`),
     including full structural contraction/exchange/weakening absorption via `BoolWire` defects.
   - Deduces `p`-simulation of `ac0PKFregeSystem d`, `dagResSystem`, and `treeResSystem` over every
     nontrivial commutative ring `R`, together with **unconditional strict `p`-dominance** of
     `ipsCNFSystem` and `linearIPSCNFSystem` over `treeResSystem` (`Rat` and `ZMod 2`),
     `dagResSystem` (`ZMod 2`), and depth-`d` `ac0PKFregeSystem d` (`Rat`, for all `d : Nat`).

2. **Valiant's Algebraic Complexity Classes `VP` & `VNP`, Ryser's `Permanent`, and the
   Grochow–Pitassi Conditional `VP ≠ VNP` Lower-Bound Bridge (`Section 2`):**
   - Formalizes computable Yoneda-natural formal polynomial families (`PolyFamily R`) over any
     commutative ring `R`, proved canonically equivalent to `MvPolynomial` equality
     (`computesAt_iff_toMvPoly_eq`), together with `InVP R`, `InAlgPolySize R`, and `InVNP R`,
     proving `inVP_subset_inAlgPolySize` and `inVP_subset_inVNP`.
   - Defines the `n × n` Permanent polynomial family (`permanentFamily R`) over all bijections
     `Fin n → Fin n` and proves Valiant's `permanent_in_vnp` unconditionally over every commutative
     ring `R` via Ryser's inclusion-exclusion formula.
   - Constructs the canonical Grochow–Pitassi `VNP` certificate family (`canonicalIPSVNPFamily`)
     for any explicit polynomial-size unsatisfiable CNF family via Boolean-cube Lagrange
     interpolation and literal-falsity telescoping, proving that **superpolynomial `IPS` (resp.
     polynomial-formal-degree `IPS`) lower bounds on any polynomial-size `UNSAT` CNF family imply
     `VNPNotInAlgPolySize R` (resp. `VPNeVNP R`, i.e., `VP ≠ VNP`)**, plus the deterministic PIT to
     `CookReckhowSystem` / `OptimalProofSystems` bridge.

3. **Algebraic × Propositional Proof-Complexity Hierarchy Synthesis (`Section 3`):**
   - Packages the complete unconditional simulation, exponential separation, and conditional
     `VP ≠ VNP` bridge landscape into `ips_hierarchy_synthesis`.
-/

namespace PNP.IdealProofSystem

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing hiding Word
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.OptimalProofSystems
open PNP.BussFregePHP

/-! ## Section 1: `IPS` `p`-Simulation of Gentzen `PK` (`pkFregeSystem`) & Strict Dominance -/

private theorem list_getD_append_left {α : Type} {xs ys : List α} {i : Nat} {d : α}
    (h : i < xs.length) : (xs ++ ys).getD i d = xs.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private theorem list_getD_append_singleton_self {α : Type} {xs : List α} {x d : α} :
    (xs ++ [x]).getD xs.length d = x := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero]; rfl

private theorem getElem?_some_lt_and_getD {α : Type} {xs : List α} {i : Nat} {a d : α}
    (h : xs[i]? = some a) : i < xs.length ∧ xs.getD i d = a := by
  have hlt : i < xs.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h; cases h
  exact ⟨hlt, by simp only [List.getD_eq_getElem?_getD, h, Option.getD_some]⟩

private theorem cnf_length_le_cnfSize {n : Nat} :
    ∀ cs : CNF n, cs.length ≤ cnfSize cs
  | [] => Nat.zero_le _
  | _ :: tl => by
      simp only [List.length_cons, cnfSize]
      have := cnf_length_le_cnfSize tl; omega

private theorem poly_mono_add {c k n : Nat} (k' : Nat) (f : Nat → Nat)
    (hf : f n ≤ c * (n + 2) ^ k) (hk : k ≤ k') : f n ≤ c * (n + 2) ^ k' :=
  Nat.le_trans hf (Nat.mul_le_mul_left c (Nat.pow_le_pow_right (by omega) hk))

/-- **Transitivity of `PSimulates`:** if `S` `p`-simulates `T` and `T` `p`-simulates `U`, then `S`
`p`-simulates `U`. -/
theorem pSimulates_trans {S T U : CNFProofSystem}
    (hST : PSimulates S T) (hTU : PSimulates T U) : PSimulates S U := by
  obtain ⟨c₁, k₁, h₁⟩ := hST
  obtain ⟨c₂, k₂, h₂⟩ := hTU
  refine ⟨c₁ * (c₂ + 1) ^ k₁, (k₂ + 1) * k₁, fun {n cnf} πU => ?_⟩
  obtain ⟨πT, hπT⟩ := h₂ πU
  obtain ⟨πS, hπS⟩ := h₁ πT
  refine ⟨πS, ?_⟩
  let X := U.size πU + cnfSize cnf + n + 2
  have hpow_le : X ^ k₂ ≤ X ^ (k₂ + 1) := Nat.pow_le_pow_right (by dsimp only [X]; omega) (by omega)
  have hbase : T.size πT + cnfSize cnf + n + 2 ≤ (c₂ + 1) * X ^ (k₂ + 1) := by
    have hT_le : T.size πT ≤ c₂ * X ^ (k₂ + 1) :=
      Nat.le_trans hπT (Nat.mul_le_mul_left c₂ hpow_le)
    have hrem : cnfSize cnf + n + 2 ≤ X ^ (k₂ + 1) :=
      Nat.le_trans (by dsimp only [X]; omega) (Nat.le_self_pow (Nat.succ_ne_zero k₂) X)
    rw [Nat.add_mul, Nat.one_mul]; omega
  calc S.size πS
      ≤ c₁ * (T.size πT + cnfSize cnf + n + 2) ^ k₁ := hπS
    _ ≤ c₁ * ((c₂ + 1) * X ^ (k₂ + 1)) ^ k₁ :=
        Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left hbase k₁)
    _ = c₁ * (c₂ + 1) ^ k₁ * X ^ ((k₂ + 1) * k₁) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]

mutual
  private def ac0FalseVal {S : Type} [CommRing S] {n : Nat} (x : Fin n → S) :
      AC02Formula n → S
    | .var v => 1 - x v
    | .const b => if b then 0 else 1
    | .neg φ => 1 - ac0FalseVal x φ
    | .andList fs => 1 - ac0AndTrueVal x fs
    | .orList fs => ac0OrVal x fs
    | .xorList _ => 0

  private def ac0OrVal {S : Type} [CommRing S] {n : Nat} (x : Fin n → S) :
      List (AC02Formula n) → S
    | [] => 1
    | f :: fs => ac0FalseVal x f * ac0OrVal x fs

  private def ac0AndTrueVal {S : Type} [CommRing S] {n : Nat} (x : Fin n → S) :
      List (AC02Formula n) → S
    | [] => 1
    | f :: fs => (1 - ac0FalseVal x f) * ac0AndTrueVal x fs
end

private theorem ac0FalseVal_pos {n : Nat} : ∀ φ : AC02Formula n, 1 ≤ φ.size
  | .var _ | .const _ => Nat.le_refl 1
  | .neg _ | .andList _ | .orList _ | .xorList _ => by dsimp only [AC02Formula.size]; omega

private theorem ac0FalseVal_clauseToAC02 {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (x : Fin n → S) (c : Clause n) :
    ac0FalseVal x (clauseToAC02 c) = (clauseToCircuit R c).evalHom ι x := by
  rw [evalHom_clauseToCircuit]
  dsimp only [clauseToAC02, ac0FalseVal]
  induction c with
  | nil => simp [ac0OrVal]
  | cons l ls ih =>
      simp only [List.map_cons, List.prod_cons, ac0OrVal, ih]
      congr 1
      dsimp only [litToAC02]
      cases l.sign
      · simp only [Bool.false_eq_true, ↓reduceIte, ac0FalseVal]; ring
      · simp only [↓reduceIte, ac0FalseVal]

mutual
  private def emitAC0FormFalse {R : Type} {n : Nat} {axioms : List (AlgCircuit R n)}
      (dwBase : Fin n → Nat × Nat) (b : IPSBld R axioms) :
      AC02Formula n → IPSBld R axioms × (Nat × Nat)
    | .var v => (b, dwBase v)
    | .const true => (b, (0, 0))
    | .const false => (b, (1, 0))
    | .neg φ =>
        let s := emitAC0FormFalse dwBase b φ
        dwNot s.1 s.2
    | .andList fs =>
        let s := emitAC0AndTrueList dwBase b fs
        dwNot s.1 s.2
    | .orList fs => emitAC0OrList dwBase b fs
    | .xorList _ => (b, (0, 0))

  private def emitAC0OrList {R : Type} {n : Nat} {axioms : List (AlgCircuit R n)}
      (dwBase : Fin n → Nat × Nat) (b : IPSBld R axioms) :
      List (AC02Formula n) → IPSBld R axioms × (Nat × Nat)
    | [] => (b, (1, 0))
    | f :: fs =>
        let s1 := emitAC0FormFalse dwBase b f
        let s2 := emitAC0OrList dwBase s1.1 fs
        dwMul s2.1 s1.2 s2.2

  private def emitAC0AndTrueList {R : Type} {n : Nat} {axioms : List (AlgCircuit R n)}
      (dwBase : Fin n → Nat × Nat) (b : IPSBld R axioms) :
      List (AC02Formula n) → IPSBld R axioms × (Nat × Nat)
    | [] => (b, (1, 0))
    | f :: fs =>
        let s1 := emitAC0FormFalse dwBase b f
        let sn := dwNot s1.1 s1.2
        let s2 := emitAC0AndTrueList dwBase sn.1 fs
        dwMul s2.1 sn.2 s2.2
end

mutual
  private theorem emitAC0FormFalse_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
      {axioms : List (AlgCircuit R n)} {ι : R →+* S} {x : Fin n → S}
      (dwBase : Fin n → Nat × Nat) :
      ∀ (φ : AC02Formula n), φ.hasNoXor = true →
        ∀ {b : IPSBld R axioms}, b.Seeded →
        (∀ v : Fin n, BoolWire axioms ι x b (dwBase v) (1 - x v)) →
        let res := emitAC0FormFalse dwBase b φ
        b.IsPrefix res.1 ∧
        res.1.gates.length + 8 ≤ b.gates.length + 16 * φ.size ∧
        BoolWire axioms ι x res.1 res.2 (ac0FalseVal x φ)
    | .var v, _, b, _, hbase =>
        ⟨AlgBuilder.IsPrefix.refl b, by dsimp [emitAC0FormFalse, AC02Formula.size]; omega,
          hbase v⟩
    | .const true, _, b, hs, _ =>
        ⟨AlgBuilder.IsPrefix.refl b, by dsimp [emitAC0FormFalse, AC02Formula.size]; omega,
          dwTrue_spec hs⟩
    | .const false, _, b, hs, _ =>
        ⟨AlgBuilder.IsPrefix.refl b, by dsimp [emitAC0FormFalse, AC02Formula.size]; omega,
          dwFalse_spec hs⟩
    | .neg φ, hno, b, hs, hbase => by
        dsimp only [AC02Formula.hasNoXor] at hno
        dsimp only [emitAC0FormFalse, AC02Formula.size, ac0FalseVal]
        have hs1 := emitAC0FormFalse_spec dwBase φ hno hs hbase
        have hsn := dwNot_spec (hs.mono hs1.1) hs1.2.2
        refine ⟨hs1.1.trans hsn.1, ?_, hsn.2.2⟩
        have hl1 := hs1.2.1; have hl2 := hsn.2.1; omega
    | .andList fs, hno, b, hs, hbase => by
        dsimp only [AC02Formula.hasNoXor] at hno
        dsimp only [emitAC0FormFalse, AC02Formula.size, ac0FalseVal]
        have hs1 := emitAC0AndTrueList_spec dwBase fs hno hs hbase
        have hsn := dwNot_spec (hs.mono hs1.1) hs1.2.2
        refine ⟨hs1.1.trans hsn.1, ?_, hsn.2.2⟩
        have hl1 := hs1.2.1; have hl2 := hsn.2.1; omega
    | .orList fs, hno, b, hs, hbase => by
        dsimp only [AC02Formula.hasNoXor] at hno
        dsimp only [emitAC0FormFalse, AC02Formula.size, ac0FalseVal]
        have hs1 := emitAC0OrList_spec dwBase fs hno hs hbase
        refine ⟨hs1.1, ?_, hs1.2.2⟩
        have hl1 := hs1.2.1; omega
    | .xorList _, hno, _, _, _ => by cases hno

  private theorem emitAC0OrList_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
      {axioms : List (AlgCircuit R n)} {ι : R →+* S} {x : Fin n → S}
      (dwBase : Fin n → Nat × Nat) :
      ∀ (fs : List (AC02Formula n)), AC02Formula.hasNoXor.allNoXor fs = true →
        ∀ {b : IPSBld R axioms}, b.Seeded →
        (∀ v : Fin n, BoolWire axioms ι x b (dwBase v) (1 - x v)) →
        let res := emitAC0OrList dwBase b fs
        b.IsPrefix res.1 ∧
        res.1.gates.length ≤ b.gates.length + 16 * AC02Formula.size.sumSize fs ∧
        BoolWire axioms ι x res.1 res.2 (ac0OrVal x fs)
    | [], _, b, hs, _ =>
        ⟨AlgBuilder.IsPrefix.refl b, by dsimp [emitAC0OrList, AC02Formula.size.sumSize]; omega,
          dwFalse_spec hs⟩
    | f :: fs, hno, b, hs, hbase => by
        simp only [AC02Formula.hasNoXor.allNoXor, Bool.and_eq_true] at hno
        dsimp only [emitAC0OrList, AC02Formula.size.sumSize, ac0OrVal]
        have hs1 := emitAC0FormFalse_spec dwBase f hno.1 hs hbase
        have hs2 := emitAC0OrList_spec dwBase fs hno.2 (hs.mono hs1.1)
          (fun v => (hbase v).mono hs1.1)
        have hm := dwMul_spec (hs1.2.2.mono hs2.1) hs2.2.2
        refine ⟨hs1.1.trans (hs2.1.trans hm.1), ?_, hm.2.2⟩
        have hl1 := hs1.2.1; have hl2 := hs2.2.1; have hl3 := hm.2.1; omega

  private theorem emitAC0AndTrueList_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
      {axioms : List (AlgCircuit R n)} {ι : R →+* S} {x : Fin n → S}
      (dwBase : Fin n → Nat × Nat) :
      ∀ (fs : List (AC02Formula n)), AC02Formula.hasNoXor.allNoXor fs = true →
        ∀ {b : IPSBld R axioms}, b.Seeded →
        (∀ v : Fin n, BoolWire axioms ι x b (dwBase v) (1 - x v)) →
        let res := emitAC0AndTrueList dwBase b fs
        b.IsPrefix res.1 ∧
        res.1.gates.length ≤ b.gates.length + 16 * AC02Formula.size.sumSize fs ∧
        BoolWire axioms ι x res.1 res.2 (ac0AndTrueVal x fs)
    | [], _, b, hs, _ =>
        ⟨AlgBuilder.IsPrefix.refl b,
          by dsimp [emitAC0AndTrueList, AC02Formula.size.sumSize]; omega, dwFalse_spec hs⟩
    | f :: fs, hno, b, hs, hbase => by
        simp only [AC02Formula.hasNoXor.allNoXor, Bool.and_eq_true] at hno
        dsimp only [emitAC0AndTrueList, AC02Formula.size.sumSize, ac0AndTrueVal]
        have hs1 := emitAC0FormFalse_spec dwBase f hno.1 hs hbase
        have hsn := dwNot_spec (hs.mono hs1.1) hs1.2.2
        have hp1 := hs1.1.trans hsn.1
        have hs2 := emitAC0AndTrueList_spec dwBase fs hno.2 (hs.mono hp1)
          (fun v => (hbase v).mono hp1)
        have hm := dwMul_spec (hsn.2.2.mono hs2.1) hs2.2.2
        refine ⟨hp1.trans (hs2.1.trans hm.1), ?_, hm.2.2⟩
        have hl1 := hs1.2.1; have hl2 := hsn.2.1; have hl3 := hs2.2.1; have hl4 := hm.2.1; omega
end

private theorem allNoXor_of_list_all {n : Nat} :
    ∀ (fs : List (AC02Formula n)), fs.all AC02Formula.hasNoXor = true →
      AC02Formula.hasNoXor.allNoXor fs = true
  | [], _ => rfl
  | f :: fs, h => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      simp only [AC02Formula.hasNoXor.allNoXor, h.1, Bool.true_and]
      exact allNoXor_of_list_all fs h.2

private theorem list_all_of_allNoXor {n : Nat} :
    ∀ (fs : List (AC02Formula n)), AC02Formula.hasNoXor.allNoXor fs = true →
      fs.all AC02Formula.hasNoXor = true
  | [], _ => rfl
  | f :: fs, h => by
      simp only [AC02Formula.hasNoXor.allNoXor, Bool.and_eq_true] at h
      simp only [List.all_cons, h.1, Bool.true_and]
      exact list_all_of_allNoXor fs h.2

private def seqFalseVal {S : Type} [CommRing S] {n : Nat} (x : Fin n → S)
    (seq : AC0Sequent n) : S :=
  ac0AndTrueVal x seq.lhs * ac0OrVal x seq.rhs

private abbrev SideForm (n : Nat) := Bool × AC02Formula n

private def sideVal {S : Type} [CommRing S] {n : Nat} (x : Fin n → S)
    (sf : SideForm n) : S :=
  if sf.1 then 1 - ac0FalseVal x sf.2 else ac0FalseVal x sf.2

private def seqFactors {n : Nat} (seq : AC0Sequent n) : List (SideForm n) :=
  seq.lhs.map (true, ·) ++ seq.rhs.map (false, ·)

private theorem ac0AndTrueVal_eq_prod {S : Type} [CommRing S] {n : Nat} (x : Fin n → S) :
    ∀ (Γ : List (AC02Formula n)),
      ac0AndTrueVal x Γ = ((Γ.map (true, ·)).map (sideVal x)).prod
  | [] => rfl
  | φ :: Γ => by simp [ac0AndTrueVal, sideVal, ac0AndTrueVal_eq_prod x Γ]

private theorem ac0OrVal_eq_prod {S : Type} [CommRing S] {n : Nat} (x : Fin n → S) :
    ∀ (Δ : List (AC02Formula n)),
      ac0OrVal x Δ = ((Δ.map (false, ·)).map (sideVal x)).prod
  | [] => rfl
  | φ :: Δ => by simp [ac0OrVal, sideVal, ac0OrVal_eq_prod x Δ]

private theorem seqFalseVal_eq_factors_prod {S : Type} [CommRing S] {n : Nat}
    (x : Fin n → S) (seq : AC0Sequent n) :
    seqFalseVal x seq = ((seqFactors seq).map (sideVal x)).prod := by
  dsimp only [seqFalseVal, seqFactors]
  rw [List.map_append, List.prod_append, ← ac0AndTrueVal_eq_prod, ← ac0OrVal_eq_prod]

private theorem sumSize_length_le {n : Nat} :
    ∀ (fs : List (AC02Formula n)), fs.length ≤ AC02Formula.size.sumSize fs
  | [] => Nat.zero_le _
  | f :: fs => by
      have hf := ac0FalseVal_pos f
      have htl := sumSize_length_le fs
      dsimp only [AC02Formula.size.sumSize, List.length_cons]; omega

private def emitSideFormBool {R : Type} {n : Nat} {axioms : List (AlgCircuit R n)}
    (dwBase : Fin n → Nat × Nat) (b : IPSBld R axioms) (sf : SideForm n) :
    IPSBld R axioms × (Nat × Nat) :=
  let s := emitAC0FormFalse dwBase b sf.2
  if sf.1 then dwNot s.1 s.2 else s

private theorem emitSideFormBool_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    {axioms : List (AlgCircuit R n)} {ι : R →+* S} {x : Fin n → S}
    (dwBase : Fin n → Nat × Nat) (sf : SideForm n) (hno : sf.2.hasNoXor = true)
    {b : IPSBld R axioms} (hs : b.Seeded)
    (hbase : ∀ v : Fin n, BoolWire axioms ι x b (dwBase v) (1 - x v)) :
    let res := emitSideFormBool dwBase b sf
    b.IsPrefix res.1 ∧
    res.1.gates.length ≤ b.gates.length + 16 * sf.2.size ∧
    BoolWire axioms ι x res.1 res.2 (sideVal x sf) := by
  dsimp only [emitSideFormBool, sideVal]
  have hs1 := emitAC0FormFalse_spec dwBase sf.2 hno hs hbase
  cases hside : sf.1 with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨hs1.1, by have := hs1.2.1; omega, hs1.2.2⟩
  | true =>
      simp only [↓reduceIte]
      have hsn := dwNot_spec (hs.mono hs1.1) hs1.2.2
      exact ⟨hs1.1.trans hsn.1, by have := hs1.2.1; have := hsn.2.1; omega, hsn.2.2⟩

private def emitSideFormList {R : Type} {n : Nat} {axioms : List (AlgCircuit R n)}
    (dwBase : Fin n → Nat × Nat) (b : IPSBld R axioms) :
    List (SideForm n) → IPSBld R axioms × List (SideForm n × (Nat × Nat))
  | [] => (b, [])
  | sf :: sfs =>
      let s1 := emitSideFormBool dwBase b sf
      let s2 := emitSideFormList dwBase s1.1 sfs
      (s2.1, (sf, s1.2) :: s2.2)

private def sideFormSumSize {n : Nat} : List (SideForm n) → Nat
  | [] => 0
  | sf :: sfs => sf.2.size + sideFormSumSize sfs

private theorem sideFormSumSize_seqFactors {n : Nat} (seq : AC0Sequent n) :
    sideFormSumSize (seqFactors seq) + 1 = seq.size := by
  have hL : ∀ Γ : List (AC02Formula n),
      sideFormSumSize (Γ.map (true, ·)) = AC02Formula.size.sumSize Γ := by
    intro Γ; induction Γ with
    | nil => rfl
    | cons f fs ih => simp [sideFormSumSize, AC02Formula.size.sumSize, ih]
  have hR : ∀ Δ : List (AC02Formula n),
      sideFormSumSize (Δ.map (false, ·)) = AC02Formula.size.sumSize Δ := by
    intro Δ; induction Δ with
    | nil => rfl
    | cons f fs ih => simp [sideFormSumSize, AC02Formula.size.sumSize, ih]
  have happ : ∀ xs ys : List (SideForm n),
      sideFormSumSize (xs ++ ys) = sideFormSumSize xs + sideFormSumSize ys := by
    intro xs ys; induction xs with
    | nil => simp [sideFormSumSize]
    | cons a as ih => simp only [List.cons_append, sideFormSumSize, ih]; omega
  dsimp only [seqFactors, AC0Sequent.size]
  rw [happ, hL, hR]

private theorem emitSideFormList_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    {axioms : List (AlgCircuit R n)} {ι : R →+* S} {x : Fin n → S}
    (dwBase : Fin n → Nat × Nat) :
    ∀ (sfs : List (SideForm n)), (∀ sf ∈ sfs, sf.2.hasNoXor = true) →
      ∀ {b : IPSBld R axioms}, b.Seeded →
      (∀ v : Fin n, BoolWire axioms ι x b (dwBase v) (1 - x v)) →
      let res := emitSideFormList dwBase b sfs
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + 16 * sideFormSumSize sfs ∧
      res.2.map Prod.fst = sfs ∧
      (∀ p ∈ res.2, BoolWire axioms ι x res.1 p.2 (sideVal x p.1))
  | [], _, b, _, _ =>
      ⟨AlgBuilder.IsPrefix.refl b, by simp [emitSideFormList, sideFormSumSize], rfl,
        fun _ h => nomatch h⟩
  | sf :: sfs, hno, b, hs, hbase => by
      dsimp only [emitSideFormList, sideFormSumSize]
      have hs1 := emitSideFormBool_spec dwBase sf (hno sf List.mem_cons_self) hs hbase
      have hs2 := emitSideFormList_spec dwBase sfs
        (fun q hq => hno q (List.mem_cons_of_mem sf hq)) (hs.mono hs1.1)
        (fun v => (hbase v).mono hs1.1)
      refine ⟨hs1.1.trans hs2.1, ?_, by simp [hs2.2.2.1], ?_⟩
      · have hl1 := hs1.2.1; have hl2 := hs2.2.1; omega
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | htl
        · exact hs1.2.2.mono hs2.1
        · exact hs2.2.2.2 p htl

private def emitPureProdWires {R : Type} {n : Nat} {axioms : List (AlgCircuit R n)}
    (b : IPSBld R axioms) : List (SideForm n × (Nat × Nat)) → IPSBld R axioms × Nat
  | [] => (b, 1)
  | p :: ps =>
      let tl := emitPureProdWires b ps
      pureMul tl.1 p.2.1 tl.2

private theorem emitPureProdWires_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    {axioms : List (AlgCircuit R n)} {ι : R →+* S} {x : Fin n → S} :
    ∀ (ps : List (SideForm n × (Nat × Nat))) {b : IPSBld R axioms}, b.Seeded →
      (∀ p ∈ ps, BoolWire axioms ι x b p.2 (sideVal x p.1)) →
      let res := emitPureProdWires b ps
      b.IsPrefix res.1 ∧
      res.1.gates.length = b.gates.length + ps.length ∧
      PureWire axioms ι x res.1 res.2 (((ps.map Prod.fst).map (sideVal x)).prod)
  | [], b, hs, _ =>
      ⟨AlgBuilder.IsPrefix.refl b, by simp [emitPureProdWires], pureOne_spec hs⟩
  | p :: ps, b, hs, hps => by
      dsimp only [emitPureProdWires, List.map_cons, List.prod_cons]
      have htl := emitPureProdWires_spec ps hs (fun q hq => hps q (List.mem_cons_of_mem p hq))
      have hm := pureMul_spec ((hps p List.mem_cons_self).fP.mono htl.1) htl.2.2
      refine ⟨htl.1.trans hm.1, ?_, hm.2.2⟩
      rw [hm.2.1, htl.2.1, List.length_cons]; ring

-- Given `a ∈ ps.map Prod.fst`, emit `(wP_ps, wL_abs)` for `(P_ps, P_ps - sideVal a * P_ps)`.
private def emitMemberAbsorb {R : Type} {n : Nat} {axioms : List (AlgCircuit R n)}
    (a : SideForm n) (b : IPSBld R axioms) :
    List (SideForm n × (Nat × Nat)) → IPSBld R axioms × (Nat × Nat)
  | [] => (b, (1, 0))
  | p :: ps =>
      if p.1 = a then
        let stl := emitPureProdWires b ps
        let sP := pureMul stl.1 p.2.1 stl.2
        let sm := linMulPure sP.1 stl.2 p.2.2
        let sn := linNeg sm.1 sm.2
        (sn.1, (sP.2, sn.2))
      else
        let stl := emitMemberAbsorb a b ps
        let sP := pureMul stl.1 p.2.1 stl.2.1
        let sL := linMulPure sP.1 p.2.1 stl.2.2
        (sL.1, (sP.2, sL.2))

private theorem emitMemberAbsorb_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    {axioms : List (AlgCircuit R n)} {ι : R →+* S} {x : Fin n → S}
    (a : SideForm n) :
    ∀ (ps : List (SideForm n × (Nat × Nat))), a ∈ ps.map Prod.fst →
      ∀ {b : IPSBld R axioms}, b.Seeded →
      (∀ p ∈ ps, BoolWire axioms ι x b p.2 (sideVal x p.1)) →
      let res := emitMemberAbsorb a b ps
      let P_ps := ((ps.map Prod.fst).map (sideVal x)).prod
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + 3 * ps.length ∧
      PureWire axioms ι x res.1 res.2.1 P_ps ∧
      LinWire axioms ι x res.1 res.2.2 (P_ps - sideVal x a * P_ps)
  | [], hmem, _, _, _ => nomatch hmem
  | p :: ps, hmem, b, hs, hps => by
      dsimp only [emitMemberAbsorb]
      have hp_bw := hps p List.mem_cons_self
      by_cases hpa : p.1 = a
      · simp only [hpa, ↓reduceIte]
        have htl := emitPureProdWires_spec ps hs (fun q hq => hps q (List.mem_cons_of_mem p hq))
        have hsP := pureMul_spec (hp_bw.fP.mono htl.1) htl.2.2
        have hp1 := htl.1.trans hsP.1
        have hsm := linMulPure_spec (htl.2.2.mono hsP.1) (hp_bw.bL.mono hp1)
        have hp2 := hp1.trans hsm.1
        have hsn := linNeg_spec (hs.mono hp2) hsm.2.2
        refine ⟨hp2.trans hsn.1, ?_, hsP.2.2.mono (hsm.1.trans hsn.1),
          ⟨hsn.2.2.lt, hsn.2.2.lin, ?_⟩⟩
        · have hl1 := htl.2.1; have hl2 := hsP.2.1; have hl3 := hsm.2.1; have hl4 := hsn.2.1
          simp only [List.length_cons]; omega
        · rw [hsn.2.2.ev, hpa]; simp only [List.map_cons, List.prod_cons, hpa]; ring
      · simp only [hpa, ↓reduceIte]
        have hmem_tl : a ∈ ps.map Prod.fst := by
          rcases List.mem_cons.mp hmem with hhd | htl
          · exact False.elim (hpa hhd.symm)
          · exact htl
        have htl := emitMemberAbsorb_spec a ps hmem_tl hs
          (fun q hq => hps q (List.mem_cons_of_mem p hq))
        have hsP := pureMul_spec (hp_bw.fP.mono htl.1) htl.2.2.1
        have hp1 := htl.1.trans hsP.1
        have hsL := linMulPure_spec (hp_bw.fP.mono hp1) (htl.2.2.2.mono hsP.1)
        refine ⟨hp1.trans hsL.1, ?_, hsP.2.2.mono hsL.1, ⟨hsL.2.2.lt, hsL.2.2.lin, ?_⟩⟩
        · have hl1 := htl.2.1; have hl2 := hsP.2.1; have hl3 := hsL.2.1
          simp only [List.length_cons]; omega
        · rw [hsL.2.2.ev]; simp only [List.map_cons, List.prod_cons]; ring

-- Emit a `LinWire` for `P_ys - Q_xs * P_ys` given pre-emitted `xWires` (`⊆ yWires`).
private def emitSublistAbsorb {R : Type} {n : Nat} {axioms : List (AlgCircuit R n)}
    (yWires : List (SideForm n × (Nat × Nat))) (b : IPSBld R axioms) :
    List (SideForm n × (Nat × Nat)) → IPSBld R axioms × Nat
  | [] => (b, 0)
  | q :: qs =>
      let srest := emitSublistAbsorb yWires b qs
      let sabs := emitMemberAbsorb q.1 srest.1 yWires
      let sm := linMulPure sabs.1 q.2.1 srest.2
      linAdd sm.1 sm.2 sabs.2.2

private theorem emitSublistAbsorb_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    {axioms : List (AlgCircuit R n)} {ι : R →+* S} {x : Fin n → S}
    (yWires : List (SideForm n × (Nat × Nat))) :
    ∀ (xWires : List (SideForm n × (Nat × Nat))),
      (∀ q ∈ xWires, q.1 ∈ yWires.map Prod.fst) →
      ∀ {b : IPSBld R axioms}, b.Seeded →
      (∀ p ∈ yWires, BoolWire axioms ι x b p.2 (sideVal x p.1)) →
      (∀ q ∈ xWires, BoolWire axioms ι x b q.2 (sideVal x q.1)) →
      let res := emitSublistAbsorb yWires b xWires
      let P_ys := ((yWires.map Prod.fst).map (sideVal x)).prod
      let Q_xs := ((xWires.map Prod.fst).map (sideVal x)).prod
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + xWires.length * (3 * yWires.length + 2) ∧
      LinWire axioms ι x res.1 res.2 (P_ys - Q_xs * P_ys)
  | [], _, b, hs, _, _ => by
      dsimp only [emitSublistAbsorb]
      have hz := linZero_spec (axioms := axioms) (ι := ι) (x := x) hs
      exact ⟨AlgBuilder.IsPrefix.refl b, Nat.le_add_right _ _,
        ⟨hz.lt, hz.lin, by rw [hz.ev]; simp only [List.map_nil, List.prod_nil]; ring⟩⟩
  | q :: qs, hsub, b, hs, hy, hx => by
      dsimp only [emitSublistAbsorb]
      have hrest := emitSublistAbsorb_spec yWires qs
        (fun r hr => hsub r (List.mem_cons_of_mem q hr)) hs hy
        (fun r hr => hx r (List.mem_cons_of_mem q hr))
      have habs := emitMemberAbsorb_spec q.1 yWires (hsub q List.mem_cons_self)
        (hs.mono hrest.1) (fun p hp => (hy p hp).mono hrest.1)
      have hp1 := hrest.1.trans habs.1
      have hqP := (hx q List.mem_cons_self).fP.mono hp1
      have hsm := linMulPure_spec hqP (hrest.2.2.mono habs.1)
      have hsadd := linAdd_spec hsm.2.2 (habs.2.2.2.mono hsm.1)
      refine ⟨hp1.trans (hsm.1.trans hsadd.1), ?_, ⟨hsadd.2.2.lt, hsadd.2.2.lin, ?_⟩⟩
      · have hl1 := hrest.2.1; have hl2 := habs.2.1; have hl3 := hsm.2.1; have hl4 := hsadd.2.1
        have hm : (q :: qs).length * (3 * yWires.length + 2) =
            qs.length * (3 * yWires.length + 2) + (3 * yWires.length + 2) := by
          simp only [List.length_cons]; ring
        rw [hm]; omega
      · rw [hsadd.2.2.ev]; simp only [List.map_cons, List.prod_cons]; ring

private theorem ac0AndTrueVal_eraseIdx {S : Type} [CommRing S] {n : Nat} (x : Fin n → S) :
    ∀ (fs : List (AC02Formula n)) (k : Nat), k < fs.length →
      ac0AndTrueVal x fs =
        (1 - ac0FalseVal x (fs.getD k (.const false))) * ac0AndTrueVal x (fs.eraseIdx k)
  | [], _, hk => False.elim (Nat.not_lt_zero _ hk)
  | f :: fs, 0, _ => by simp [ac0AndTrueVal]
  | f :: fs, k + 1, hk => by
      have hk' : k < fs.length := Nat.lt_of_succ_lt_succ hk
      simp only [ac0AndTrueVal, List.getD_cons_succ, List.eraseIdx_cons_succ]
      rw [ac0AndTrueVal_eraseIdx x fs k hk']; ring

private theorem ac0OrVal_eraseIdx {S : Type} [CommRing S] {n : Nat} (x : Fin n → S) :
    ∀ (fs : List (AC02Formula n)) (k : Nat), k < fs.length →
      ac0OrVal x fs =
        ac0FalseVal x (fs.getD k (.const false)) * ac0OrVal x (fs.eraseIdx k)
  | [], _, hk => False.elim (Nat.not_lt_zero _ hk)
  | f :: fs, 0, _ => by simp [ac0OrVal]
  | f :: fs, k + 1, hk => by
      have hk' : k < fs.length := Nat.lt_of_succ_lt_succ hk
      simp only [ac0OrVal, List.getD_cons_succ, List.eraseIdx_cons_succ]
      rw [ac0OrVal_eraseIdx x fs k hk']; ring

private theorem eraseIdx_allNoXor {n : Nat} :
    ∀ (fs : List (AC02Formula n)) (k : Nat),
      AC02Formula.hasNoXor.allNoXor fs = true →
      AC02Formula.hasNoXor.allNoXor (fs.eraseIdx k) = true
  | [], _, _ => rfl
  | _ :: fs, 0, h => by simp only [AC02Formula.hasNoXor.allNoXor, Bool.and_eq_true] at h; exact h.2
  | f :: fs, k + 1, h => by
      simp only [AC02Formula.hasNoXor.allNoXor, Bool.and_eq_true] at h
      simp only [List.eraseIdx_cons_succ, AC02Formula.hasNoXor.allNoXor, h.1, Bool.true_and]
      exact eraseIdx_allNoXor fs k h.2

private theorem eraseIdx_sumSize_le {n : Nat} :
    ∀ (fs : List (AC02Formula n)) (k : Nat),
      AC02Formula.size.sumSize (fs.eraseIdx k) ≤ AC02Formula.size.sumSize fs
  | [], _ => Nat.le_refl 0
  | _ :: fs, 0 => by dsimp only [List.eraseIdx, AC02Formula.size.sumSize]; omega
  | f :: fs, k + 1 => by
      dsimp only [List.eraseIdx_cons_succ, AC02Formula.size.sumSize]
      have h := eraseIdx_sumSize_le fs k; omega

private def emitAndRTelescope {R : Type} {n : Nat} {axioms : List (AlgCircuit R n)}
    (dwBase : Fin n → Nat × Nat) (prevWires : List Nat) (b : IPSBld R axioms) :
    List Nat → List (AC02Formula n) → IPSBld R axioms × Nat
  | [], _ => (b, 0)
  | _, [] => (b, 0)
  | idx :: idxs, f :: fs =>
      let sf := emitAC0FormFalse dwBase b f
      let sn := dwNot sf.1 sf.2
      let srec := emitAndRTelescope dwBase prevWires sn.1 idxs fs
      let sm := linMulPure srec.1 sn.2.1 srec.2
      linAdd sm.1 (prevWires.getD idx 0) sm.2

private theorem emitAndRTelescope_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    {axioms : List (AlgCircuit R n)} {ι : R →+* S} {x : Fin n → S}
    (dwBase : Fin n → Nat × Nat) (prev : List (AC0Sequent n)) (prevWires : List Nat)
    (Γ Δ : List (AC02Formula n)) :
    ∀ (idxs : List Nat) (fs : List (AC02Formula n)), idxs.length = fs.length →
      (idxs.zip fs).all (fun p => decide (prev[p.1]? = some ⟨Γ, p.2 :: Δ⟩)) = true →
      AC02Formula.hasNoXor.allNoXor fs = true →
      ∀ {b : IPSBld R axioms}, b.Seeded →
      (∀ v : Fin n, BoolWire axioms ι x b (dwBase v) (1 - x v)) →
      prevWires.length = prev.length →
      (∀ idx < prev.length,
        LinWire axioms ι x b (prevWires.getD idx 0)
          (seqFalseVal x (prev.getD idx ⟨[], []⟩))) →
      let res := emitAndRTelescope dwBase prevWires b idxs fs
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + 16 * AC02Formula.size.sumSize fs ∧
      LinWire axioms ι x res.1 res.2 (seqFalseVal x ⟨Γ, .andList fs :: Δ⟩)
  | [], [], _, _, _, b, hs, _, _, _ => by
      dsimp only [emitAndRTelescope, seqFalseVal, ac0OrVal, ac0FalseVal, ac0AndTrueVal]
      have hz := linZero_spec (axioms := axioms) (ι := ι) (x := x) hs
      exact ⟨AlgBuilder.IsPrefix.refl b, by simp [AC02Formula.size.sumSize],
        ⟨hz.lt, hz.lin, by rw [hz.ev]; ring⟩⟩
  | [], _ :: _, hlen, _, _, _, _, _, _, _ => by cases hlen
  | _ :: _, [], hlen, _, _, _, _, _, _, _ => by cases hlen
  | idx :: idxs, f :: fs, hlen, hzip, hno, b, hs, hbase, hpw_len, hpw => by
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hzip
      simp only [AC02Formula.hasNoXor.allNoXor, Bool.and_eq_true] at hno
      have hp_eq : prev[idx]? = some ⟨Γ, f :: Δ⟩ := of_decide_eq_true hzip.1
      have hidx_lt : idx < prev.length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hp_eq; cases hp_eq
      have hp_getD : prev.getD idx ⟨[], []⟩ = ⟨Γ, f :: Δ⟩ := by
        simp [List.getD_eq_getElem?_getD, hp_eq]
      dsimp only [emitAndRTelescope, AC02Formula.size.sumSize]
      have hsf := emitAC0FormFalse_spec dwBase f hno.1 hs hbase
      have hsn := dwNot_spec (hs.mono hsf.1) hsf.2.2
      have hp1 := hsf.1.trans hsn.1
      have hrec := emitAndRTelescope_spec dwBase prev prevWires Γ Δ idxs fs
        (Nat.succ.inj hlen) hzip.2 hno.2 (hs.mono hp1) (fun v => (hbase v).mono hp1)
        hpw_len (fun j hj => (hpw j hj).mono hp1)
      have hsm := linMulPure_spec (hsn.2.2.fP.mono hrec.1) hrec.2.2
      have hp2 := hp1.trans (hrec.1.trans hsm.1)
      have hLidx := (hpw idx hidx_lt).mono hp2
      rw [hp_getD] at hLidx
      have hsadd := linAdd_spec hLidx hsm.2.2
      refine ⟨hp2.trans hsadd.1, ?_, ⟨hsadd.2.2.lt, hsadd.2.2.lin, ?_⟩⟩
      · have hl1 := hsf.2.1; have hl2 := hsn.2.1; have hl3 := hrec.2.1
        have hl4 := hsm.2.1; have hl5 := hsadd.2.1; omega
      · rw [hsadd.2.2.ev]; dsimp only [seqFalseVal, ac0OrVal, ac0FalseVal, ac0AndTrueVal]; ring

private def emitOrLTelescope {R : Type} {n : Nat} {axioms : List (AlgCircuit R n)}
    (dwBase : Fin n → Nat × Nat) (prevWires : List Nat) (b : IPSBld R axioms) :
    List Nat → List (AC02Formula n) → IPSBld R axioms × Nat
  | [], _ => (b, 0)
  | _, [] => (b, 0)
  | idx :: idxs, f :: fs =>
      let sf := emitAC0FormFalse dwBase b f
      let srec := emitOrLTelescope dwBase prevWires sf.1 idxs fs
      let sm := linMulPure srec.1 sf.2.1 srec.2
      linAdd sm.1 (prevWires.getD idx 0) sm.2

private theorem emitOrLTelescope_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    {axioms : List (AlgCircuit R n)} {ι : R →+* S} {x : Fin n → S}
    (dwBase : Fin n → Nat × Nat) (prev : List (AC0Sequent n)) (prevWires : List Nat)
    (Γ Δ : List (AC02Formula n)) :
    ∀ (idxs : List Nat) (fs : List (AC02Formula n)), idxs.length = fs.length →
      (idxs.zip fs).all (fun p => decide (prev[p.1]? = some ⟨p.2 :: Γ, Δ⟩)) = true →
      AC02Formula.hasNoXor.allNoXor fs = true →
      ∀ {b : IPSBld R axioms}, b.Seeded →
      (∀ v : Fin n, BoolWire axioms ι x b (dwBase v) (1 - x v)) →
      prevWires.length = prev.length →
      (∀ idx < prev.length,
        LinWire axioms ι x b (prevWires.getD idx 0)
          (seqFalseVal x (prev.getD idx ⟨[], []⟩))) →
      let res := emitOrLTelescope dwBase prevWires b idxs fs
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + 16 * AC02Formula.size.sumSize fs ∧
      LinWire axioms ι x res.1 res.2 (seqFalseVal x ⟨.orList fs :: Γ, Δ⟩)
  | [], [], _, _, _, b, hs, _, _, _ => by
      dsimp only [emitOrLTelescope, seqFalseVal, ac0OrVal, ac0FalseVal, ac0AndTrueVal]
      have hz := linZero_spec (axioms := axioms) (ι := ι) (x := x) hs
      exact ⟨AlgBuilder.IsPrefix.refl b, by simp [AC02Formula.size.sumSize],
        ⟨hz.lt, hz.lin, by rw [hz.ev]; ring⟩⟩
  | [], _ :: _, hlen, _, _, _, _, _, _, _ => by cases hlen
  | _ :: _, [], hlen, _, _, _, _, _, _, _ => by cases hlen
  | idx :: idxs, f :: fs, hlen, hzip, hno, b, hs, hbase, hpw_len, hpw => by
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hzip
      simp only [AC02Formula.hasNoXor.allNoXor, Bool.and_eq_true] at hno
      have hp_eq : prev[idx]? = some ⟨f :: Γ, Δ⟩ := of_decide_eq_true hzip.1
      have hidx_lt : idx < prev.length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hp_eq; cases hp_eq
      have hp_getD : prev.getD idx ⟨[], []⟩ = ⟨f :: Γ, Δ⟩ := by
        simp [List.getD_eq_getElem?_getD, hp_eq]
      dsimp only [emitOrLTelescope, AC02Formula.size.sumSize]
      have hsf := emitAC0FormFalse_spec dwBase f hno.1 hs hbase
      have hrec := emitOrLTelescope_spec dwBase prev prevWires Γ Δ idxs fs
        (Nat.succ.inj hlen) hzip.2 hno.2 (hs.mono hsf.1) (fun v => (hbase v).mono hsf.1)
        hpw_len (fun j hj => (hpw j hj).mono hsf.1)
      have hsm := linMulPure_spec (hsf.2.2.fP.mono hrec.1) hrec.2.2
      have hp2 := hsf.1.trans (hrec.1.trans hsm.1)
      have hLidx := (hpw idx hidx_lt).mono hp2
      rw [hp_getD] at hLidx
      have hsadd := linAdd_spec hLidx hsm.2.2
      refine ⟨hp2.trans hsadd.1, ?_, ⟨hsadd.2.2.lt, hsadd.2.2.lin, ?_⟩⟩
      · have hl1 := hsf.2.1; have hl2 := hrec.2.1; have hl3 := hsm.2.1; have hl4 := hsadd.2.1
        omega
      · rw [hsadd.2.2.ev]; dsimp only [seqFalseVal, ac0OrVal, ac0FalseVal, ac0AndTrueVal]; ring

private def emitPKStep {R : Type} [CommRing R] {n : Nat} (cnf : CNF n)
    (dwBase : Fin n → Nat × Nat) (prev : List (AC0Sequent n)) (prevWires : List Nat)
    (b : IPSBld R (cnfToPolySystem R cnf)) :
    AC0FregeStep n → IPSBld R (cnfToPolySystem R cnf) × Nat
  | .ax φ =>
      let s := emitAC0FormFalse dwBase b φ
      linNeg s.1 s.2.2
  | .hyp c => emitCNFClauseY R cnf b c
  | .constFalseL | .constTrueR => (b, 0)
  | .struct i Γ' Δ' =>
      match prev[i]? with
      | some S₀ =>
          let sy := emitSideFormList dwBase b (seqFactors ⟨Γ', Δ'⟩)
          let sx := emitSideFormList dwBase sy.1 (seqFactors S₀)
          let sPy := emitPureProdWires sx.1 sy.2
          let sdiff := emitSublistAbsorb sy.2 sPy.1 sx.2
          let sm := linMulPure sdiff.1 sPy.2 (prevWires.getD i 0)
          linAdd sm.1 sm.2 sdiff.2
      | none => (b, 0)
  | .cut i j _ _ _ => linAdd b (prevWires.getD i 0) (prevWires.getD j 0)
  | .negL i _ _ _ => (b, prevWires.getD i 0)
  | .negR i _ _ _ => (b, prevWires.getD i 0)
  | .andL i k fs _ _ =>
      let srem := emitAC0AndTrueList dwBase b (fs.eraseIdx k)
      linMulPure srem.1 srem.2.1 (prevWires.getD i 0)
  | .andR idxs fs _ _ => emitAndRTelescope dwBase prevWires b idxs fs
  | .orL idxs fs _ _ => emitOrLTelescope dwBase prevWires b idxs fs
  | .orR i k fs _ _ =>
      let srem := emitAC0OrList dwBase b (fs.eraseIdx k)
      linMulPure srem.1 srem.2.1 (prevWires.getD i 0)

private theorem hasNoXor_of_zip_rhs {n : Nat} {prev : List (AC0Sequent n)}
    (hprev : ∀ S₀ ∈ prev, S₀.hasNoXor = true) {Γ Δ : List (AC02Formula n)} :
    ∀ (idxs : List Nat) (fs : List (AC02Formula n)),
      idxs.length = fs.length →
      (idxs.zip fs).all (fun p => decide (prev[p.1]? = some ⟨Γ, p.2 :: Δ⟩)) = true →
      AC02Formula.hasNoXor.allNoXor fs = true
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | idx :: idxs, f :: fs, hlen, hz => by
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hz
      have hp : prev[idx]? = some ⟨Γ, f :: Δ⟩ := of_decide_eq_true hz.1
      have hmem : (⟨Γ, f :: Δ⟩ : AC0Sequent n) ∈ prev := List.mem_of_getElem? hp
      have hnx := hprev _ hmem
      simp only [AC0Sequent.hasNoXor, List.all_cons, Bool.and_eq_true] at hnx
      simp only [AC02Formula.hasNoXor.allNoXor, hnx.2.1, Bool.true_and]
      exact hasNoXor_of_zip_rhs hprev idxs fs (Nat.succ.inj hlen) hz.2

private theorem hasNoXor_of_zip_lhs {n : Nat} {prev : List (AC0Sequent n)}
    (hprev : ∀ S₀ ∈ prev, S₀.hasNoXor = true) {Γ Δ : List (AC02Formula n)} :
    ∀ (idxs : List Nat) (fs : List (AC02Formula n)),
      idxs.length = fs.length →
      (idxs.zip fs).all (fun p => decide (prev[p.1]? = some ⟨p.2 :: Γ, Δ⟩)) = true →
      AC02Formula.hasNoXor.allNoXor fs = true
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | idx :: idxs, f :: fs, hlen, hz => by
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hz
      have hp : prev[idx]? = some ⟨f :: Γ, Δ⟩ := of_decide_eq_true hz.1
      have hmem : (⟨f :: Γ, Δ⟩ : AC0Sequent n) ∈ prev := List.mem_of_getElem? hp
      have hnx := hprev _ hmem
      simp only [AC0Sequent.hasNoXor, List.all_cons, Bool.and_eq_true] at hnx
      simp only [AC02Formula.hasNoXor.allNoXor, hnx.1.1, Bool.true_and]
      exact hasNoXor_of_zip_lhs hprev idxs fs (Nat.succ.inj hlen) hz.2

private theorem seqFactors_hasNoXor {n : Nat} (S : AC0Sequent n)
    (hS : S.hasNoXor = true) : ∀ sf ∈ seqFactors S, sf.2.hasNoXor = true := by
  simp only [AC0Sequent.hasNoXor, Bool.and_eq_true] at hS
  intro sf hsf
  rcases List.mem_append.mp hsf with hL | hR
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hL; exact (List.all_eq_true.mp hS.1) f hf
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hR; exact (List.all_eq_true.mp hS.2) f hf

private theorem seqFactors_length_le_size {n : Nat} (S : AC0Sequent n) :
    (seqFactors S).length ≤ S.size := by
  dsimp only [seqFactors, AC0Sequent.size]
  have := sumSize_length_le S.lhs; have := sumSize_length_le S.rhs
  simp only [List.length_append, List.length_map]; omega

private theorem pkStruct_gate_bound (B gy gx gpy gdiff ly lx : Nat)
    (hB1 : 1 ≤ B) (hy : ly ≤ B) (hx : lx ≤ B) (hsy : gpy ≤ ly)
    (hgy : gy ≤ 16 * B) (hgx : gx ≤ 16 * B) (hgdiff : gdiff ≤ lx * (3 * ly + 2)) :
    gy + gx + gpy + gdiff + 2 ≤ 40 * B ^ 2 := by
  have hB_le : B ≤ B ^ 2 := by
    calc B = B ^ 1 := (Nat.pow_one B).symm
      _ ≤ B ^ 2 := Nat.pow_le_pow_right hB1 (by decide)
  have hquad : lx * (3 * ly + 2) ≤ 3 * B ^ 2 + 2 * B := by
    calc lx * (3 * ly + 2) ≤ B * (3 * B + 2) := Nat.mul_le_mul hx (by omega)
      _ = 3 * B ^ 2 + 2 * B := by ring
  omega

private theorem emitPKStep_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (cnf : CNF n) (dwBase : Fin n → Nat × Nat) (ι : R →+* S) (x : Fin n → S)
    (B : Nat) (hB1 : 1 ≤ B)
    (prev : List (AC0Sequent n)) (prevWires : List Nat)
    (hprev_nx : ∀ S₀ ∈ prev, S₀.hasNoXor = true)
    (hprev_sz : ∀ S₀ ∈ prev, S₀.size ≤ B)
    {b : IPSBld R (cnfToPolySystem R cnf)} (hs : b.Seeded)
    (hbase : ∀ v : Fin n, BoolWire (cnfToPolySystem R cnf) ι x b (dwBase v) (1 - x v))
    (hpw_len : prevWires.length = prev.length)
    (hpw : ∀ idx < prev.length,
      LinWire (cnfToPolySystem R cnf) ι x b (prevWires.getD idx 0)
        (seqFalseVal x (prev.getD idx ⟨[], []⟩)))
    (step : AC0FregeStep n) (hval : step.isValid cnf prev = true)
    (hstep_sz : step.sequent.size ≤ B) :
    let res := emitPKStep cnf dwBase prev prevWires b step
    b.IsPrefix res.1 ∧
    res.1.gates.length ≤ b.gates.length + 40 * B ^ 2 ∧
    LinWire (cnfToPolySystem R cnf) ι x res.1 res.2 (seqFalseVal x step.sequent) := by
  have hB_le_B2 : B ≤ B ^ 2 := by
    calc B = B ^ 1 := (Nat.pow_one B).symm
      _ ≤ B ^ 2 := Nat.pow_le_pow_right hB1 (by decide)
  cases step with
  | ax φ =>
      dsimp only [AC0FregeStep.isValid, AC0FregeStep.sequent, AC0Sequent.size,
        AC02Formula.size.sumSize] at hval hstep_sz ⊢
      dsimp only [emitPKStep]
      have hs1 := emitAC0FormFalse_spec dwBase φ hval hs hbase
      have hsn := linNeg_spec (hs.mono hs1.1) hs1.2.2.bL
      refine ⟨hs1.1.trans hsn.1, ?_, ⟨hsn.2.2.lt, hsn.2.2.lin, ?_⟩⟩
      · have := hs1.2.1; have := hsn.2.1; omega
      · rw [hsn.2.2.ev]; dsimp only [seqFalseVal, ac0AndTrueVal, ac0OrVal]; ring
  | hyp c =>
      have hc : c ∈ cnf := of_decide_eq_true hval
      dsimp only [emitPKStep, AC0FregeStep.sequent]
      have hy := emitCNFClauseY_spec cnf c hc b ι x
      refine ⟨hy.1, by have := hy.2.1; omega, ⟨hy.2.2.1, hy.2.2.2.1, ?_⟩⟩
      unfold ipsEvalAx
      rw [hy.2.2.2.2, ← ac0FalseVal_clauseToAC02 ι x c]
      dsimp only [seqFalseVal, ac0AndTrueVal, ac0OrVal]; ring
  | constFalseL | constTrueR =>
      dsimp only [emitPKStep, AC0FregeStep.sequent, seqFalseVal, ac0AndTrueVal, ac0OrVal,
        ac0FalseVal]
      have hz := linZero_spec (axioms := cnfToPolySystem R cnf) (ι := ι) (x := x) hs
      exact ⟨AlgBuilder.IsPrefix.refl b, by omega, ⟨hz.lt, hz.lin, by
        rw [hz.ev]; simp only [Bool.false_eq_true, ↓reduceIte]; ring⟩⟩
  | struct i Γ' Δ' =>
      dsimp only [AC0FregeStep.isValid, AC0FregeStep.sequent] at hval hstep_sz
      dsimp only [emitPKStep, AC0FregeStep.sequent]
      cases hpi : prev[i]? with
      | none => rw [hpi] at hval; cases hval
      | some S₀ =>
          rw [hpi] at hval
          simp only [Bool.and_eq_true] at hval
          dsimp only
          obtain ⟨hi_lt, hi_getD⟩ := getElem?_some_lt_and_getD (d := ⟨[], []⟩) hpi
          have hmem_S₀ : S₀ ∈ prev := List.mem_of_getElem? hpi
          have hS₀_nx := hprev_nx S₀ hmem_S₀
          have hS₀_sz := hprev_sz S₀ hmem_S₀
          have hsubL := (listSubsetBool_ac0_eq_true_iff S₀.lhs Γ').mp hval.1.1.1
          have hsubR := (listSubsetBool_ac0_eq_true_iff S₀.rhs Δ').mp hval.1.1.2
          let S' : AC0Sequent n := ⟨Γ', Δ'⟩
          have hy_nx : ∀ sf ∈ seqFactors S', sf.2.hasNoXor = true :=
            seqFactors_hasNoXor S' (by
              simp only [AC0Sequent.hasNoXor, Bool.and_eq_true, S']; exact ⟨hval.1.2, hval.2⟩)
          have hsy := emitSideFormList_spec dwBase (seqFactors S') hy_nx hs hbase
          let sy := emitSideFormList dwBase b (seqFactors S')
          have hsx := emitSideFormList_spec dwBase (seqFactors S₀) (seqFactors_hasNoXor S₀ hS₀_nx)
            (hs.mono hsy.1) (fun v => (hbase v).mono hsy.1)
          let sx := emitSideFormList dwBase sy.1 (seqFactors S₀)
          have hp1 := hsy.1.trans hsx.1
          have hsPy := emitPureProdWires_spec sy.2 (hs.mono hp1)
            (fun p hp => (hsy.2.2.2 p hp).mono hsx.1)
          let sPy := emitPureProdWires sx.1 sy.2
          have hp2 := hp1.trans hsPy.1
          have hsub_xy : ∀ q ∈ sx.2, q.1 ∈ sy.2.map Prod.fst := by
            intro q hq
            have hqx : q.1 ∈ seqFactors S₀ := hsx.2.2.1 ▸ List.mem_map_of_mem hq
            rw [hsy.2.2.1]
            rcases List.mem_append.mp hqx with hL | hR
            · obtain ⟨f, hf, hfq⟩ := List.mem_map.mp hL
              rw [← hfq]; exact List.mem_append_left _ (List.mem_map_of_mem (hsubL f hf))
            · obtain ⟨f, hf, hfq⟩ := List.mem_map.mp hR
              rw [← hfq]; exact List.mem_append_right _ (List.mem_map_of_mem (hsubR f hf))
          have hsdiff := emitSublistAbsorb_spec sy.2 sx.2 hsub_xy (hs.mono hp2)
            (fun p hp => ((hsy.2.2.2 p hp).mono hsx.1).mono hsPy.1)
            (fun q hq => (hsx.2.2.2 q hq).mono hsPy.1)
          let sdiff := emitSublistAbsorb sy.2 sPy.1 sx.2
          have hp3 := hp2.trans hsdiff.1
          have hLi := (hpw i hi_lt).mono hp3
          rw [hi_getD] at hLi
          have hsm := linMulPure_spec (hsPy.2.2.mono hsdiff.1) hLi
          have hsadd := linAdd_spec hsm.2.2 (hsdiff.2.2.mono hsm.1)
          refine ⟨hp3.trans (hsm.1.trans hsadd.1), ?_, ⟨hsadd.2.2.lt, hsadd.2.2.lin, ?_⟩⟩
          · have hsy_len : sy.2.length ≤ B := by
              rw [← List.length_map Prod.fst, hsy.2.2.1]
              exact (seqFactors_length_le_size S').trans hstep_sz
            have hsx_len : sx.2.length ≤ B := by
              rw [← List.length_map Prod.fst, hsx.2.2.1]
              exact (seqFactors_length_le_size S₀).trans hS₀_sz
            have hsum_y : sideFormSumSize (seqFactors S') ≤ B := by
              have := sideFormSumSize_seqFactors S'
              dsimp only [S'] at *; omega
            have hsum_x : sideFormSumSize (seqFactors S₀) ≤ B := by
              have := sideFormSumSize_seqFactors S₀; omega
            have hl1 := hsy.2.1; have hl2 := hsx.2.1; have hl3 := hsPy.2.1
            have hl4 := hsdiff.2.1; have hl5 := hsm.2.1; have hl6 := hsadd.2.1
            dsimp only [sy, sx, sPy, sdiff, S'] at *
            have hgb := pkStruct_gate_bound B (sy.1.gates.length - b.gates.length)
              (sx.1.gates.length - sy.1.gates.length) (sPy.1.gates.length - sx.1.gates.length)
              (sdiff.1.gates.length - sPy.1.gates.length) sy.2.length sx.2.length
              hB1 hsy_len hsx_len (by dsimp only [sy, sx, sPy, sdiff, S'] at *; omega)
              (by dsimp only [sy, sx, sPy, sdiff, S'] at *; omega)
              (by dsimp only [sy, sx, sPy, sdiff, S'] at *; omega)
              (by dsimp only [sy, sx, sPy, sdiff, S'] at *; omega)
            dsimp only [sy, sx, sPy, sdiff, S'] at hgb
            omega
          · rw [hsadd.2.2.ev, hsy.2.2.1, hsx.2.2.1, seqFalseVal_eq_factors_prod x S₀,
              seqFalseVal_eq_factors_prod x S']
            ring
  | cut i j φ Γ Δ =>
      simp only [AC0FregeStep.isValid, Bool.and_eq_true] at hval
      have hpi : prev[i]? = some ⟨Γ, φ :: Δ⟩ := of_decide_eq_true hval.1
      have hpj : prev[j]? = some ⟨φ :: Γ, Δ⟩ := of_decide_eq_true hval.2
      obtain ⟨hi, hgi⟩ := getElem?_some_lt_and_getD (d := ⟨[], []⟩) hpi
      obtain ⟨hj, hgj⟩ := getElem?_some_lt_and_getD (d := ⟨[], []⟩) hpj
      dsimp only [emitPKStep, AC0FregeStep.sequent]
      have hLi := hpw i hi; rw [hgi] at hLi
      have hLj := hpw j hj; rw [hgj] at hLj
      have ha := linAdd_spec hLi hLj
      refine ⟨ha.1, by rw [ha.2.1]; omega, ⟨ha.2.2.lt, ha.2.2.lin, ?_⟩⟩
      rw [ha.2.2.ev]; dsimp only [seqFalseVal, ac0AndTrueVal, ac0OrVal]; ring
  | negL i φ Γ Δ =>
      have hpi : prev[i]? = some ⟨Γ, φ :: Δ⟩ := of_decide_eq_true hval
      obtain ⟨hi, hgi⟩ := getElem?_some_lt_and_getD (d := ⟨[], []⟩) hpi
      dsimp only [emitPKStep, AC0FregeStep.sequent]
      have hLi := hpw i hi; rw [hgi] at hLi
      refine ⟨AlgBuilder.IsPrefix.refl b, by omega, ⟨hLi.lt, hLi.lin, ?_⟩⟩
      rw [hLi.ev]; dsimp only [seqFalseVal, ac0AndTrueVal, ac0OrVal, ac0FalseVal]; ring
  | negR i φ Γ Δ =>
      have hpi : prev[i]? = some ⟨φ :: Γ, Δ⟩ := of_decide_eq_true hval
      obtain ⟨hi, hgi⟩ := getElem?_some_lt_and_getD (d := ⟨[], []⟩) hpi
      dsimp only [emitPKStep, AC0FregeStep.sequent]
      have hLi := hpw i hi; rw [hgi] at hLi
      refine ⟨AlgBuilder.IsPrefix.refl b, by omega, ⟨hLi.lt, hLi.lin, ?_⟩⟩
      rw [hLi.ev]; dsimp only [seqFalseVal, ac0AndTrueVal, ac0OrVal, ac0FalseVal]; ring
  | andL i k fs Γ Δ =>
      simp only [AC0FregeStep.isValid, Bool.and_eq_true] at hval
      have hk : k < fs.length := of_decide_eq_true hval.1.1
      have hno : AC02Formula.hasNoXor.allNoXor fs = true := allNoXor_of_list_all fs hval.1.2
      have hpi : prev[i]? = some ⟨fs.getD k (.const false) :: Γ, Δ⟩ := of_decide_eq_true hval.2
      obtain ⟨hi, hgi⟩ := getElem?_some_lt_and_getD (d := ⟨[], []⟩) hpi
      dsimp only [emitPKStep, AC0FregeStep.sequent]
      have hsrem := emitAC0AndTrueList_spec dwBase (fs.eraseIdx k)
        (eraseIdx_allNoXor fs k hno) hs hbase
      have hLi := (hpw i hi).mono hsrem.1; rw [hgi] at hLi
      have hsm := linMulPure_spec hsrem.2.2.fP hLi
      refine ⟨hsrem.1.trans hsm.1, ?_, ⟨hsm.2.2.lt, hsm.2.2.lin, ?_⟩⟩
      · have := eraseIdx_sumSize_le fs k
        dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
          AC02Formula.size] at hstep_sz
        have := hsrem.2.1; have := hsm.2.1; omega
      · rw [hsm.2.2.ev]; dsimp only [seqFalseVal, ac0AndTrueVal, ac0FalseVal]
        rw [ac0AndTrueVal_eraseIdx x fs k hk]; ring
  | andR idxs fs Γ Δ =>
      simp only [AC0FregeStep.isValid, Bool.and_eq_true] at hval
      have hlen : idxs.length = fs.length := of_decide_eq_true hval.1.1.1
      have hno := hasNoXor_of_zip_rhs hprev_nx idxs fs hlen hval.2
      dsimp only [emitPKStep, AC0FregeStep.sequent]
      have htel := emitAndRTelescope_spec dwBase prev prevWires Γ Δ idxs fs hlen hval.2 hno
        hs hbase hpw_len hpw
      refine ⟨htel.1, ?_, htel.2.2⟩
      dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
        AC02Formula.size] at hstep_sz
      have := htel.2.1; omega
  | orL idxs fs Γ Δ =>
      simp only [AC0FregeStep.isValid, Bool.and_eq_true] at hval
      have hlen : idxs.length = fs.length := of_decide_eq_true hval.1.1.1
      have hno := hasNoXor_of_zip_lhs hprev_nx idxs fs hlen hval.2
      dsimp only [emitPKStep, AC0FregeStep.sequent]
      have htel := emitOrLTelescope_spec dwBase prev prevWires Γ Δ idxs fs hlen hval.2 hno
        hs hbase hpw_len hpw
      refine ⟨htel.1, ?_, htel.2.2⟩
      dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
        AC02Formula.size] at hstep_sz
      have := htel.2.1; omega
  | orR i k fs Γ Δ =>
      simp only [AC0FregeStep.isValid, Bool.and_eq_true] at hval
      have hk : k < fs.length := of_decide_eq_true hval.1.1
      have hno : AC02Formula.hasNoXor.allNoXor fs = true := allNoXor_of_list_all fs hval.1.2
      have hpi : prev[i]? = some ⟨Γ, fs.getD k (.const false) :: Δ⟩ := of_decide_eq_true hval.2
      obtain ⟨hi, hgi⟩ := getElem?_some_lt_and_getD (d := ⟨[], []⟩) hpi
      dsimp only [emitPKStep, AC0FregeStep.sequent]
      have hsrem := emitAC0OrList_spec dwBase (fs.eraseIdx k)
        (eraseIdx_allNoXor fs k hno) hs hbase
      have hLi := (hpw i hi).mono hsrem.1; rw [hgi] at hLi
      have hsm := linMulPure_spec hsrem.2.2.fP hLi
      refine ⟨hsrem.1.trans hsm.1, ?_, ⟨hsm.2.2.lt, hsm.2.2.lin, ?_⟩⟩
      · have := eraseIdx_sumSize_le fs k
        dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
          AC02Formula.size] at hstep_sz
        have := hsrem.2.1; have := hsm.2.1; omega
      · rw [hsm.2.2.ev]; dsimp only [seqFalseVal, ac0OrVal, ac0FalseVal]
        rw [ac0OrVal_eraseIdx x fs k hk]; ring

private def emitPKSteps {R : Type} [CommRing R] {n : Nat} (cnf : CNF n)
    (dwBase : Fin n → Nat × Nat) (prev : List (AC0Sequent n)) (prevWires : List Nat)
    (b : IPSBld R (cnfToPolySystem R cnf)) :
    List (AC0FregeStep n) → IPSBld R (cnfToPolySystem R cnf) × List Nat
  | [] => (b, prevWires)
  | s :: ss =>
      let stepOut := emitPKStep cnf dwBase prev prevWires b s
      emitPKSteps cnf dwBase (prev ++ [s.sequent]) (prevWires ++ [stepOut.2]) stepOut.1 ss

private theorem emitPKSteps_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (cnf : CNF n) (dwBase : Fin n → Nat × Nat) (ι : R →+* S) (x : Fin n → S)
    (B : Nat) (hB1 : 1 ≤ B) :
    ∀ (ss : List (AC0FregeStep n)) (prev : List (AC0Sequent n)) (prevWires : List Nat),
      (∀ S₀ ∈ prev, S₀.hasNoXor = true) →
      (∀ S₀ ∈ prev, S₀.size ≤ B) →
      (∀ S₁ ∈ ac0FregeRun prev ss, S₁.size ≤ B) →
      ∀ {b : IPSBld R (cnfToPolySystem R cnf)}, b.Seeded →
      (∀ v : Fin n, BoolWire (cnfToPolySystem R cnf) ι x b (dwBase v) (1 - x v)) →
      prevWires.length = prev.length →
      (∀ idx < prev.length,
        LinWire (cnfToPolySystem R cnf) ι x b (prevWires.getD idx 0)
          (seqFalseVal x (prev.getD idx ⟨[], []⟩))) →
      ac0FregeStepsValid cnf prev ss = true →
      let res := emitPKSteps cnf dwBase prev prevWires b ss
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + ss.length * (40 * B ^ 2) ∧
      res.2.length = (ac0FregeRun prev ss).length ∧
      ∀ idx < (ac0FregeRun prev ss).length,
        LinWire (cnfToPolySystem R cnf) ι x res.1 (res.2.getD idx 0)
          (seqFalseVal x ((ac0FregeRun prev ss).getD idx ⟨[], []⟩))
  | [], prev, prevWires, _, _, _, b, _, _, hpw_len, hpw, _ =>
      ⟨AlgBuilder.IsPrefix.refl b, Nat.le_add_right _ _, hpw_len, hpw⟩
  | s :: rest, prev, prevWires, hprev_nx, hprev_sz, hss_sz, b, hs, hbase, hpw_len, hpw, hval => by
      simp only [ac0FregeStepsValid, Bool.and_eq_true] at hval
      dsimp only [emitPKSteps, ac0FregeRun] at hss_sz ⊢
      have hs_mem : s.sequent ∈ ac0FregeRun (prev ++ [s.sequent]) rest := by
        rw [ac0FregeRun_eq_append_map]; exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
      have hstep := emitPKStep_spec cnf dwBase ι x B hB1 prev prevWires
        hprev_nx hprev_sz hs hbase hpw_len hpw s hval.1 (hss_sz s.sequent hs_mem)
      let stepOut := emitPKStep cnf dwBase prev prevWires b s
      have hs_nx := AC0FregeStep.hasNoXor_of_valid hval.1 hprev_nx
      have hprev_nx' : ∀ S₀ ∈ prev ++ [s.sequent], S₀.hasNoXor = true := by
        intro S₀ hS₀
        rcases List.mem_append.mp hS₀ with h1 | h2
        · exact hprev_nx S₀ h1
        · obtain rfl := List.mem_singleton.mp h2; exact hs_nx
      have hprev_sz' : ∀ S₀ ∈ prev ++ [s.sequent], S₀.size ≤ B := by
        intro S₀ hS₀
        rcases List.mem_append.mp hS₀ with h1 | h2
        · exact hprev_sz S₀ h1
        · obtain rfl := List.mem_singleton.mp h2; exact hss_sz s.sequent hs_mem
      have hpw' : ∀ idx < (prev ++ [s.sequent]).length,
          LinWire (cnfToPolySystem R cnf) ι x stepOut.1 ((prevWires ++ [stepOut.2]).getD idx 0)
            (seqFalseVal x ((prev ++ [s.sequent]).getD idx ⟨[], []⟩)) := by
        intro idx hidx
        by_cases hlt : idx < prev.length
        · rw [list_getD_append_left (hpw_len ▸ hlt), list_getD_append_left hlt]
          exact (hpw idx hlt).mono hstep.1
        · have heq : idx = prev.length := by
            rw [List.length_append, List.length_singleton] at hidx; omega
          subst heq
          have hgw : (prevWires ++ [stepOut.2]).getD prev.length 0 = stepOut.2 := by
            rw [← hpw_len]; exact list_getD_append_singleton_self
          rw [hgw, list_getD_append_singleton_self (xs := prev) (x := s.sequent) (d := ⟨[], []⟩)]
          exact hstep.2.2
      have hih := emitPKSteps_spec cnf dwBase ι x B hB1 rest
        (prev ++ [s.sequent]) (prevWires ++ [stepOut.2]) hprev_nx' hprev_sz' hss_sz
        (hs.mono hstep.1) (fun v => (hbase v).mono hstep.1)
        (by simp only [List.length_append, List.length_singleton, hpw_len]) hpw' hval.2
      refine ⟨hstep.1.trans hih.1, ?_, hih.2.2.1, hih.2.2.2⟩
      have hl1 := hstep.2.1; have hl2 := hih.2.1
      have hm : (s :: rest).length * (40 * B ^ 2) =
          rest.length * (40 * B ^ 2) + 40 * B ^ 2 := by
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      dsimp only [stepOut] at *
      rw [hm]; omega

private theorem foldl_add_size_bounds {n : Nat} :
    ∀ (ss : List (AC0Sequent n)) (acc : Nat),
      acc + ss.length ≤ ss.foldl (fun a S => a + S.size) acc ∧
      ∀ S₀ ∈ ss, S₀.size ≤ ss.foldl (fun a S => a + S.size) acc
  | [], acc => ⟨Nat.le_refl _, fun _ h => nomatch h⟩
  | S :: ss, acc => by
      have hS1 : 1 ≤ S.size := by dsimp [AC0Sequent.size]; omega
      have hih := foldl_add_size_bounds ss (acc + S.size)
      refine ⟨by dsimp only [List.foldl, List.length_cons]; omega, ?_⟩
      intro S₀ hS₀
      dsimp only [List.foldl]
      rcases List.mem_cons.mp hS₀ with rfl | htl
      · have := hih.1; omega
      · exact hih.2 S₀ htl

private def compilePKRefutationBuilder (R : Type) [CommRing R] {n : Nat} {cnf : CNF n}
    (π : FregeRefutation cnf) : IPSBld R (cnfToPolySystem R cnf) × Nat :=
  let base := initBaseBoolBuilder R (cnfToPolySystem R cnf)
  let stepsOut := emitPKSteps cnf (fun v => base.2.getD v.val (1, 0)) [] [] base.1 π.steps
  (stepsOut.1, stepsOut.2.getD (π.steps.length - 1) 0)

private theorem compilePKRefutationBuilder_spec (R : Type) [CommRing R] {n : Nat} {cnf : CNF n}
    (π : FregeRefutation cnf) :
    let out := compilePKRefutationBuilder R π
    out.1.gates.length ≤ 40 * π.symbolSize ^ 3 + 4 * n + 3 ∧
    LinearInYZ out.1 out.2 ∧
    ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
      out.1.evalWire ι (ipsEvalAx (cnfToPolySystem R cnf) ι x) out.2 = 1 := by
  have hspec : ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
      let out := compilePKRefutationBuilder R π
      out.1.gates.length ≤ 40 * π.symbolSize ^ 3 + 4 * n + 3 ∧
      LinearInYZ out.1 out.2 ∧
      out.1.evalWire ι (ipsEvalAx (cnfToPolySystem R cnf) ι x) out.2 = 1 := by
    intro S _ ι x
    dsimp only [compilePKRefutationBuilder]
    let B := π.symbolSize
    have hB1 : 1 ≤ B := by dsimp [B, FregeDerivation.symbolSize]; omega
    have hfold := foldl_add_size_bounds (ac0FregeRun [] π.steps) 0
    have hss_sz : ∀ S₁ ∈ ac0FregeRun [] π.steps, S₁.size ≤ B := by
      intro S₁ hS₁; have := hfold.2 S₁ hS₁; dsimp [B, FregeDerivation.symbolSize]; omega
    have hsteps_len_le : π.steps.length ≤ B := by
      have h1 := hfold.1
      rw [ac0FregeRun_length] at h1
      dsimp [B, FregeDerivation.symbolSize]; omega
    have hbase := initBaseBoolBuilder_spec (cnfToPolySystem R cnf) ι x
    let base := initBaseBoolBuilder R (cnfToPolySystem R cnf)
    have hsteps := emitPKSteps_spec cnf (fun v => base.2.getD v.val (1, 0)) ι x B hB1
      π.steps [] [] (fun _ h => nomatch h) (fun _ h => nomatch h) hss_sz
      hbase.1 hbase.2.2.2 rfl (fun _ h => False.elim (Nat.not_lt_zero _ h)) π.valid
    let stepsOut := emitPKSteps cnf (fun v => base.2.getD v.val (1, 0)) [] [] base.1 π.steps
    have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
    have hlast_lt : π.steps.length - 1 < (ac0FregeRun [] π.steps).length := by
      rw [ac0FregeRun_length, List.length_nil, Nat.zero_add]; omega
    have hlast := hsteps.2.2.2 (π.steps.length - 1) hlast_lt
    rw [π.last_eq] at hlast
    have hempty : seqFalseVal x (⟨[], []⟩ : AC0Sequent n) = 1 := by
      simp only [seqFalseVal, ac0AndTrueVal, ac0OrVal, one_mul]
    rw [hempty] at hlast
    refine ⟨?_, hlast.lin, hlast.ev⟩
    have hcub : π.steps.length * (40 * B ^ 2) ≤ 40 * B ^ 3 := by
      calc π.steps.length * (40 * B ^ 2)
          ≤ B * (40 * B ^ 2) := Nat.mul_le_mul_right _ hsteps_len_le
        _ = 40 * B ^ 3 := by ring
    have hl0 := hbase.2.1; have hl1 := hsteps.2.1
    dsimp only [base, stepsOut, B] at *
    omega
  have h0 := hspec (RingHom.id R) (fun _ => 0)
  exact ⟨h0.1, h0.2.1, fun ι x => (hspec ι x).2.2⟩

/-- Explicit compilation of any unrestricted Gentzen `PK` refutation `π : FregeRefutation cnf`
into both an `IPSProof R` and a `LinearIPSProof R` over any commutative ring `R`. -/
def pkRefutationToIPSAndLinearIPS (R : Type) [CommRing R] {n : Nat} {cnf : CNF n}
    (π : FregeRefutation cnf) :
    IPSProof R (cnfToPolySystem R cnf) × LinearIPSProof R (cnfToPolySystem R cnf) :=
  let out := compilePKRefutationBuilder R π
  let hs := compilePKRefutationBuilder_spec R π
  extractIPSAndLinearIPS (cnfToPolySystem R cnf) out.1 out.2 hs.2.1 hs.2.2

/-- **Explicit Polynomial-Size `IPS` & `IPS_LIN` Compilation of Gentzen `PK` (`pkFregeSystem`):**
Over every commutative ring `R`, any `π : FregeRefutation cnf` compiles to an `IPSProof R` of size
at most `40 * π.symbolSize ^ 3 + 4 * n + 4` and a `LinearIPSProof R` of size at most
`64 * (π.symbolSize + cnfSize cnf + n + 2) ^ 4`. -/
theorem ips_simulates_pkFrege_poly (R : Type) [CommRing R] {n : Nat} {cnf : CNF n}
    (π : FregeRefutation cnf) :
    (∃ πI : IPSProof R (cnfToPolySystem R cnf),
      πI.size ≤ 40 * π.symbolSize ^ 3 + 4 * n + 4) ∧
    (∃ πL : LinearIPSProof R (cnfToPolySystem R cnf),
      πL.size ≤ 64 * (π.symbolSize + cnfSize cnf + n + 2) ^ 4) := by
  let pair := pkRefutationToIPSAndLinearIPS R π
  have hs := compilePKRefutationBuilder_spec R π
  have hbnd := extractIPSAndLinearIPS_size_bounds (cnfToPolySystem R cnf)
    (compilePKRefutationBuilder R π).1 (compilePKRefutationBuilder R π).2 hs.2.1 hs.2.2
  have hax_len : (cnfToPolySystem R cnf).length ≤ cnfSize cnf := by
    unfold cnfToPolySystem; rw [List.length_map]
    exact cnf_length_le_cnfSize cnf
  constructor
  · refine ⟨pair.1, ?_⟩
    dsimp only [pair, pkRefutationToIPSAndLinearIPS]
    have := hbnd.1; have := hs.1; omega
  · refine ⟨pair.2, ?_⟩
    dsimp only [pair, pkRefutationToIPSAndLinearIPS]
    let Z := π.symbolSize + cnfSize cnf + n + 2
    have hZ1 : 1 ≤ Z := by dsimp only [Z]; omega
    have hA : (cnfToPolySystem R cnf).length + n ≤ Z := by dsimp only [Z]; omega
    have hS3 : π.symbolSize ^ 3 ≤ Z ^ 3 :=
      Nat.pow_le_pow_left (by dsimp only [Z]; omega) 3
    have hB : (compilePKRefutationBuilder R π).1.gates.length + 3 * n +
        (cnfToPolySystem R cnf).length + 4 ≤ 47 * Z ^ 3 := by
      have := hs.1
      have hrem : 7 * n + (cnfToPolySystem R cnf).length + 7 ≤ 7 * Z ^ 3 :=
        Nat.le_trans (by dsimp only [Z]; omega) (Nat.mul_le_mul_left 7 (Nat.le_self_pow (by decide) Z))
      omega
    have hmul := Nat.mul_le_mul hA hB
    have hr : Z * (47 * Z ^ 3) = 47 * Z ^ 4 := by ring
    rw [hr] at hmul
    have h1Z4 : 1 ≤ Z ^ 4 := Nat.one_le_pow 4 Z hZ1
    have hL := hbnd.2
    dsimp only [Z] at *
    omega

/-- **Grochow–Pitassi Theorem 1B (`IPS` & `IPS_LIN` `p`-Simulate `pkFregeSystem`):**
Over every nontrivial commutative ring `R`, both `ipsCNFSystem R` and `linearIPSCNFSystem R`
`p`-simulate unrestricted Gentzen `PK` (`pkFregeSystem`). -/
theorem ips_p_simulates_pkFrege (R : Type) [CommRing R] [Nontrivial R] :
    PSimulates (ipsCNFSystem R) pkFregeSystem ∧
    PSimulates (linearIPSCNFSystem R) pkFregeSystem := by
  constructor
  · refine ⟨44, 3, fun {n cnf} π => ?_⟩
    obtain ⟨⟨πI, hπI⟩, _⟩ := ips_simulates_pkFrege_poly R π
    refine ⟨πI, ?_⟩
    dsimp only [ipsCNFSystem, pkFregeSystem]
    let Z := π.symbolSize + cnfSize cnf + n + 2
    have hS3 : π.symbolSize ^ 3 ≤ Z ^ 3 :=
      Nat.pow_le_pow_left (by dsimp only [Z]; omega) 3
    have hrem : 4 * n + 4 ≤ 4 * Z ^ 3 :=
      Nat.le_trans (by dsimp only [Z]; omega) (Nat.mul_le_mul_left 4 (Nat.le_self_pow (by decide) Z))
    change πI.size ≤ 44 * Z ^ 3
    omega
  · refine ⟨64, 4, fun {n cnf} π => ?_⟩
    obtain ⟨_, ⟨πL, hπL⟩⟩ := ips_simulates_pkFrege_poly R π
    exact ⟨πL, hπL⟩

/-- **`IPS` & `IPS_LIN` `p`-Simulate Bounded-Depth `AC⁰`-Frege (`ac0PKFregeSystem d`):**
Holds over every nontrivial commutative ring `R` and every alternation depth `d : Nat`. -/
theorem ips_p_simulates_ac0PKFrege (R : Type) [CommRing R] [Nontrivial R] (d : Nat) :
    PSimulates (ipsCNFSystem R) (ac0PKFregeSystem d) ∧
    PSimulates (linearIPSCNFSystem R) (ac0PKFregeSystem d) :=
  ⟨pSimulates_trans (ips_p_simulates_pkFrege R).1 (frege_p_simulates_ac0_frege d),
   pSimulates_trans (ips_p_simulates_pkFrege R).2 (frege_p_simulates_ac0_frege d)⟩

/-- **`IPS` & `IPS_LIN` `p`-Simulate General `DAGRes` (`dagResSystem`):**
Holds over every nontrivial commutative ring `R`. -/
theorem ips_p_simulates_dagRes (R : Type) [CommRing R] [Nontrivial R] :
    PSimulates (ipsCNFSystem R) dagResSystem ∧
    PSimulates (linearIPSCNFSystem R) dagResSystem :=
  ⟨pSimulates_trans (ips_p_simulates_pkFrege R).1 frege_p_simulates_dagRes,
   pSimulates_trans (ips_p_simulates_pkFrege R).2 frege_p_simulates_dagRes⟩

/-- **`IPS` & `IPS_LIN` `p`-Simulate Tree Resolution (`treeResSystem`):**
Holds over every nontrivial commutative ring `R`. -/
theorem ips_p_simulates_treeRes (R : Type) [CommRing R] [Nontrivial R] :
    PSimulates (ipsCNFSystem R) treeResSystem ∧
    PSimulates (linearIPSCNFSystem R) treeResSystem :=
  ⟨pSimulates_trans (ips_p_simulates_pkFrege R).1 frege_p_simulates_treeRes,
   pSimulates_trans (ips_p_simulates_pkFrege R).2 frege_p_simulates_treeRes⟩

/-- **Unconditional Strict `p`-Dominance of `IPS Rat` & `IPS_LIN Rat` over `TreeRes`:**
`ipsCNFSystem Rat` and `linearIPSCNFSystem Rat` both `p`-simulate `treeResSystem`, while
`treeResSystem` cannot `p`-simulate either. -/
theorem ips_strictly_stronger_than_treeRes_rat :
    (PSimulates (ipsCNFSystem Rat) treeResSystem ∧
      ¬ PSimulates treeResSystem (ipsCNFSystem Rat)) ∧
    (PSimulates (linearIPSCNFSystem Rat) treeResSystem ∧
      ¬ PSimulates treeResSystem (linearIPSCNFSystem Rat)) :=
  ⟨⟨(ips_p_simulates_treeRes Rat).1, treeRes_cannot_p_simulate_ips_rat.1⟩,
   ⟨(ips_p_simulates_treeRes Rat).2, treeRes_cannot_p_simulate_ips_rat.2⟩⟩

/-- **Unconditional Strict `p`-Dominance of `IPS (ZMod 2)` & `IPS_LIN (ZMod 2)` over `DAGRes`:**
`ipsCNFSystem (ZMod 2)` and `linearIPSCNFSystem (ZMod 2)` both `p`-simulate `dagResSystem`, while
`dagResSystem` cannot `p`-simulate either (witnessed by 4D grid Tseitin formulas). -/
theorem ips_strictly_stronger_than_dagRes_zmod2 :
    (PSimulates (ipsCNFSystem (ZMod 2)) dagResSystem ∧
      ¬ PSimulates dagResSystem (ipsCNFSystem (ZMod 2))) ∧
    (PSimulates (linearIPSCNFSystem (ZMod 2)) dagResSystem ∧
      ¬ PSimulates dagResSystem (linearIPSCNFSystem (ZMod 2))) :=
  ⟨⟨(ips_p_simulates_dagRes (ZMod 2)).1, dagRes_cannot_p_simulate_ips_zmod2.2.2⟩,
   ⟨(ips_p_simulates_dagRes (ZMod 2)).2, dagRes_cannot_p_simulate_ips_zmod2.2.1⟩⟩

/-- **Unconditional Strict `p`-Dominance of `IPS Rat` & `IPS_LIN Rat` over Bounded-Depth `AC⁰`-Frege:**
For every alternation depth `d : Nat`, `ipsCNFSystem Rat` and `linearIPSCNFSystem Rat` both
`p`-simulate `ac0PKFregeSystem d`, while `ac0PKFregeSystem d` cannot `p`-simulate either. -/
theorem ips_strictly_stronger_than_ac0Frege_rat (d : Nat) :
    (PSimulates (ipsCNFSystem Rat) (ac0PKFregeSystem d) ∧
      ¬ PSimulates (ac0PKFregeSystem d) (ipsCNFSystem Rat)) ∧
    (PSimulates (linearIPSCNFSystem Rat) (ac0PKFregeSystem d) ∧
      ¬ PSimulates (ac0PKFregeSystem d) (linearIPSCNFSystem Rat)) :=
  ⟨⟨(ips_p_simulates_ac0PKFrege Rat d).1, (ac0Frege_cannot_p_simulate_ips_rat d).1⟩,
   ⟨(ips_p_simulates_ac0PKFrege Rat d).2, (ac0Frege_cannot_p_simulate_ips_rat d).2⟩⟩

/-! ## Section 2: Valiant's `VP` & `VNP`, Ryser's `Permanent`, & the `VP ≠ VNP` Bridge -/

/-! ### Part 2A: Tree Algebraic Expressions `AlgExpr`, `PolyFamily`, `InVP`, & `InVNP` -/

/-- Tree-structured algebraic expression AST over commutative ring `R` and `K` variables, compiling
directly to `AlgCircuit R K` with exact additive gate count and exact syntactic formal degree. -/
inductive AlgExpr (R : Type) (K : Nat) where
  | const (c : R)
  | var (v : Fin K)
  | add (e₁ e₂ : AlgExpr R K)
  | mul (e₁ e₂ : AlgExpr R K)

/-- Universal `R`-algebra evaluation of an `AlgExpr R K`. -/
def AlgExpr.evalHom {R S : Type} [CommRing R] [CommRing S] {K : Nat}
    (ι : R →+* S) (x : Fin K → S) : AlgExpr R K → S
  | .const c => ι c
  | .var v => x v
  | .add e₁ e₂ => e₁.evalHom ι x + e₂.evalHom ι x
  | .mul e₁ e₂ => e₁.evalHom ι x * e₂.evalHom ι x

/-- Gate count of an `AlgExpr R K` when compiled into an `AlgBuilder`. -/
def AlgExpr.numGates {R : Type} {K : Nat} : AlgExpr R K → Nat
  | .const _ | .var _ => 1
  | .add e₁ e₂ | .mul e₁ e₂ => e₁.numGates + e₂.numGates + 1

/-- Formal syntactic degree of an `AlgExpr R K`. -/
def AlgExpr.deg {R : Type} {K : Nat} : AlgExpr R K → Nat
  | .const _ => 0
  | .var _ => 1
  | .add e₁ e₂ => max e₁.deg e₂.deg
  | .mul e₁ e₂ => e₁.deg + e₂.deg

private def emitAlgExpr {R : Type} {K : Nat} (b : AlgBuilder R K) :
    AlgExpr R K → AlgBuilder R K × Nat
  | .const c => b.emitConst c
  | .var v => b.emitVar v
  | .add e₁ e₂ =>
      let s1 := emitAlgExpr b e₁
      let s2 := emitAlgExpr s1.1 e₂
      s2.1.emitAdd s1.2 s2.2
  | .mul e₁ e₂ =>
      let s1 := emitAlgExpr b e₁
      let s2 := emitAlgExpr s1.1 e₂
      s2.1.emitMul s1.2 s2.2

private theorem emitAlgExpr_spec {R S : Type} [CommRing R] [CommRing S] {K : Nat}
    (ι : R →+* S) (x : Fin K → S) :
    ∀ (e : AlgExpr R K) (b : AlgBuilder R K),
      let res := emitAlgExpr b e
      b.IsPrefix res.1 ∧
      res.1.gates.length = b.gates.length + e.numGates ∧
      res.2 < res.1.gates.length ∧
      res.1.evalWire ι x res.2 = e.evalHom ι x ∧
      res.1.wireDeg res.2 = e.deg
  | .const c, b => b.emitConst_spec c ι x
  | .var v, b => b.emitVar_spec v ι x
  | .add e₁ e₂, b => by
      dsimp only [emitAlgExpr, AlgExpr.numGates, AlgExpr.evalHom, AlgExpr.deg]
      have hs1 := emitAlgExpr_spec ι x e₁ b
      have hs2 := emitAlgExpr_spec ι x e₂ (emitAlgExpr b e₁).1
      have ha := (emitAlgExpr (emitAlgExpr b e₁).1 e₂).1.emitAdd_spec
        (emitAlgExpr b e₁).2 (emitAlgExpr (emitAlgExpr b e₁).1 e₂).2 ι x
      refine ⟨hs1.1.trans (hs2.1.trans ha.1), ?_, ha.2.2.1, ?_, ?_⟩
      · rw [ha.2.1, hs2.2.1, hs1.2.1]; omega
      · rw [ha.2.2.2.1, hs2.1.evalWire_eq hs1.2.2.1, hs1.2.2.2.1, hs2.2.2.2.1]
      · rw [ha.2.2.2.2, hs2.1.wireDeg_eq hs1.2.2.1, hs1.2.2.2.2, hs2.2.2.2.2]
  | .mul e₁ e₂, b => by
      dsimp only [emitAlgExpr, AlgExpr.numGates, AlgExpr.evalHom, AlgExpr.deg]
      have hs1 := emitAlgExpr_spec ι x e₁ b
      have hs2 := emitAlgExpr_spec ι x e₂ (emitAlgExpr b e₁).1
      have hm := (emitAlgExpr (emitAlgExpr b e₁).1 e₂).1.emitMul_spec
        (emitAlgExpr b e₁).2 (emitAlgExpr (emitAlgExpr b e₁).1 e₂).2 ι x
      refine ⟨hs1.1.trans (hs2.1.trans hm.1), ?_, hm.2.2.1, ?_, ?_⟩
      · rw [hm.2.1, hs2.2.1, hs1.2.1]; omega
      · rw [hm.2.2.2.1, hs2.1.evalWire_eq hs1.2.2.1, hs1.2.2.2.1, hs2.2.2.2.1]
      · rw [hm.2.2.2.2, hs2.1.wireDeg_eq hs1.2.2.1, hs1.2.2.2.2, hs2.2.2.2.2]

/-- Compile an `AlgExpr R K` directly into an `AlgCircuit R K`. -/
def AlgExpr.toCircuit {R : Type} {K : Nat} (e : AlgExpr R K) : AlgCircuit R K :=
  let s := emitAlgExpr { gates := [] } e
  s.1.toCircuit s.2

/-- Exact evaluation, size, and formal degree of `AlgExpr.toCircuit`. -/
theorem AlgExpr.toCircuit_spec {R : Type} [CommRing R] {K : Nat} (e : AlgExpr R K) :
    e.toCircuit.size = e.numGates + 1 ∧
    e.toCircuit.formalDegree = e.deg ∧
    ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin K → S),
      e.toCircuit.evalHom ι x = e.evalHom ι x := by
  have hs0 := emitAlgExpr_spec (RingHom.id R) (fun _ => 0) e { gates := [] }
  refine ⟨?_, ?_, fun {S} _ ι x => ?_⟩
  · unfold AlgExpr.toCircuit AlgCircuit.size AlgBuilder.toCircuit
    dsimp only; rw [hs0.2.1]; simp only [List.length_nil, Nat.zero_add]
  · unfold AlgExpr.toCircuit
    rw [AlgBuilder.formalDegree_toCircuit, hs0.2.2.2.2]
  · unfold AlgExpr.toCircuit
    rw [AlgBuilder.evalHom_toCircuit, (emitAlgExpr_spec ι x e { gates := [] }).2.2.2.1]

/-- Negation `-e` in `AlgExpr R K`. -/
def AlgExpr.neg {R : Type} [CommRing R] {K : Nat} (e : AlgExpr R K) : AlgExpr R K :=
  .mul (.const (-1)) e

/-- Subtraction `e₁ - e₂` in `AlgExpr R K`. -/
def AlgExpr.sub {R : Type} [CommRing R] {K : Nat} (e₁ e₂ : AlgExpr R K) : AlgExpr R K :=
  .add e₁ e₂.neg

/-- `1 - e` in `AlgExpr R K`. -/
def AlgExpr.oneSub {R : Type} [CommRing R] {K : Nat} (e : AlgExpr R K) : AlgExpr R K :=
  AlgExpr.sub (.const 1) e

/-- Sum of a list of `AlgExpr R K`s (`[] ↦ 0`). -/
def AlgExpr.sum {R : Type} [CommRing R] {K : Nat} : List (AlgExpr R K) → AlgExpr R K
  | [] => .const 0
  | e :: es => .add e (AlgExpr.sum es)

/-- Product of a list of `AlgExpr R K`s (`[] ↦ 1`). -/
def AlgExpr.prod {R : Type} [CommRing R] {K : Nat} : List (AlgExpr R K) → AlgExpr R K
  | [] => .const 1
  | e :: es => .mul e (AlgExpr.prod es)

private theorem evalHom_algExpr_neg {R S : Type} [CommRing R] [CommRing S] {K : Nat}
    (ι : R →+* S) (x : Fin K → S) (e : AlgExpr R K) :
    e.neg.evalHom ι x = -e.evalHom ι x := by
  simp only [AlgExpr.neg, AlgExpr.evalHom, map_neg, map_one, neg_mul, one_mul]

private theorem evalHom_algExpr_sub {R S : Type} [CommRing R] [CommRing S] {K : Nat}
    (ι : R →+* S) (x : Fin K → S) (e₁ e₂ : AlgExpr R K) :
    (e₁.sub e₂).evalHom ι x = e₁.evalHom ι x - e₂.evalHom ι x := by
  simp only [AlgExpr.sub, AlgExpr.evalHom, evalHom_algExpr_neg, sub_eq_add_neg]

private theorem evalHom_algExpr_oneSub {R S : Type} [CommRing R] [CommRing S] {K : Nat}
    (ι : R →+* S) (x : Fin K → S) (e : AlgExpr R K) :
    e.oneSub.evalHom ι x = 1 - e.evalHom ι x := by
  simp only [AlgExpr.oneSub, evalHom_algExpr_sub, AlgExpr.evalHom, map_one]

private theorem evalHom_algExpr_sum {R S : Type} [CommRing R] [CommRing S] {K : Nat}
    (ι : R →+* S) (x : Fin K → S) :
    ∀ (es : List (AlgExpr R K)),
      (AlgExpr.sum es).evalHom ι x = (es.map (fun e => e.evalHom ι x)).sum
  | [] => by simp only [AlgExpr.sum, AlgExpr.evalHom, map_zero, List.map_nil, List.sum_nil]
  | e :: es => by
      simp only [AlgExpr.sum, AlgExpr.evalHom, evalHom_algExpr_sum ι x es,
        List.map_cons, List.sum_cons]

private theorem evalHom_algExpr_prod {R S : Type} [CommRing R] [CommRing S] {K : Nat}
    (ι : R →+* S) (x : Fin K → S) :
    ∀ (es : List (AlgExpr R K)),
      (AlgExpr.prod es).evalHom ι x = (es.map (fun e => e.evalHom ι x)).prod
  | [] => by simp only [AlgExpr.prod, AlgExpr.evalHom, map_one, List.map_nil, List.prod_nil]
  | e :: es => by
      simp only [AlgExpr.prod, AlgExpr.evalHom, evalHom_algExpr_prod ι x es,
        List.map_cons, List.prod_cons]

private theorem algExpr_sum_bounds {R : Type} [CommRing R] {K : Nat} :
    ∀ (es : List (AlgExpr R K)) (G D : Nat),
      (∀ e ∈ es, e.numGates ≤ G ∧ e.deg ≤ D) →
      (AlgExpr.sum es).numGates ≤ es.length * (G + 1) + 1 ∧
      (AlgExpr.sum es).deg ≤ D
  | [], _, _, _ => ⟨by simp only [AlgExpr.sum, AlgExpr.numGates, List.length_nil, Nat.zero_mul,
      Nat.zero_add, Nat.le_refl], by simp only [AlgExpr.sum, AlgExpr.deg, Nat.zero_le]⟩
  | e :: es, G, D, h => by
      have he := h e List.mem_cons_self
      have htl := algExpr_sum_bounds es G D (fun a ha => h a (List.mem_cons_of_mem e ha))
      dsimp only [AlgExpr.sum, AlgExpr.numGates, AlgExpr.deg]
      refine ⟨?_, Nat.max_le.mpr ⟨he.2, htl.2⟩⟩
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega

private theorem algExpr_prod_bounds {R : Type} [CommRing R] {K : Nat} :
    ∀ (es : List (AlgExpr R K)) (G D : Nat),
      (∀ e ∈ es, e.numGates ≤ G ∧ e.deg ≤ D) →
      (AlgExpr.prod es).numGates ≤ es.length * (G + 1) + 1 ∧
      (AlgExpr.prod es).deg ≤ es.length * D
  | [], _, _, _ => ⟨by simp only [AlgExpr.prod, AlgExpr.numGates, List.length_nil, Nat.zero_mul,
      Nat.zero_add, Nat.le_refl], by simp only [AlgExpr.prod, AlgExpr.deg, List.length_nil,
      Nat.zero_mul, Nat.le_refl]⟩
  | e :: es, G, D, h => by
      have he := h e List.mem_cons_self
      have htl := algExpr_prod_bounds es G D (fun a ha => h a (List.mem_cons_of_mem e ha))
      dsimp only [AlgExpr.prod, AlgExpr.numGates, AlgExpr.deg]
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega

/-- Polynomial growth bound `f n ≤ c * (n + 2) ^ k`. -/
def IsPolyBounded (f : Nat → Nat) : Prop :=
  ∃ c k : Nat, ∀ n : Nat, f n ≤ c * (n + 2) ^ k

/-- **Formal Polynomial Family (`PolyFamily R`):**
A sequence of formal `numVars n`-variate polynomials over commutative ring `R`, represented
computably as a natural `R`-algebra evaluation functional commuting with ring homomorphisms
(canonically isomorphic by Yoneda's lemma to `(n : Nat) → MvPolynomial (Fin (numVars n)) R`). -/
structure PolyFamily (R : Type) [CommRing R] where
  numVars : Nat → Nat
  evalHom : ∀ {S : Type} [CommRing S], (R →+* S) → (n : Nat) → (Fin (numVars n) → S) → S
  map_evalHom : ∀ {S T : Type} [CommRing S] [CommRing T] (ι : R →+* S) (φ : S →+* T)
    (n : Nat) (x : Fin (numVars n) → S),
    φ (evalHom ι n x) = evalHom (φ.comp ι) n (fun v => φ (x v))

/-- An algebraic circuit `C` computes `P` at index `n` if `C.evalHom` agrees universally with
`P.evalHom` across all commutative `R`-algebras. -/
def AlgCircuit.ComputesAt {R : Type} [CommRing R] (P : PolyFamily R) (n : Nat)
    (C : AlgCircuit R (P.numVars n)) : Prop :=
  ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin (P.numVars n) → S),
    C.evalHom ι x = P.evalHom ι n x

/-- **Equivalence of `AlgCircuit.ComputesAt` and `MvPolynomial` Equality:**
`C.ComputesAt P n` holds if and only if `C.toMvPoly` equals the canonical `MvPolynomial` of `P` at
index `n`. -/
theorem computesAt_iff_toMvPoly_eq {R : Type} [CommRing R] (P : PolyFamily R) (n : Nat)
    (C : AlgCircuit R (P.numVars n)) :
    C.ComputesAt P n ↔ C.toMvPoly = P.evalHom MvPolynomial.C n MvPolynomial.X := by
  constructor
  · intro h
    exact h MvPolynomial.C MvPolynomial.X
  · intro h S _ ι x
    rw [← C.eval₂Hom_toMvPoly ι x, h]
    have hm := P.map_evalHom MvPolynomial.C (MvPolynomial.eval₂Hom ι x) n MvPolynomial.X
    have hc : (MvPolynomial.eval₂Hom ι x).comp MvPolynomial.C = ι := by
      ext r; simp only [RingHom.coe_comp, Function.comp_def, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_C]
    have hx : (fun v => (MvPolynomial.eval₂Hom ι x) (MvPolynomial.X v)) = x := by
      funext v; simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
    rw [hm, hc, hx]

/-- **Valiant's Class `VP` (`InVP R`):**
Polynomial families with polynomially many variables computed by polynomial-size algebraic circuits
of polynomial syntactic formal degree. -/
def InVP (R : Type) [CommRing R] (P : PolyFamily R) : Prop :=
  IsPolyBounded P.numVars ∧
  ∃ (C : (n : Nat) → AlgCircuit R (P.numVars n)) (cs ks cd kd : Nat),
    (∀ n : Nat, (C n).size ≤ cs * (n + 2) ^ ks) ∧
    (∀ n : Nat, (C n).formalDegree ≤ cd * (n + 2) ^ kd) ∧
    (∀ n : Nat, (C n).ComputesAt P n)

/-- **Unrestricted-Degree Polynomial-Size Algebraic Circuits (`InAlgPolySize R` / $\mathsf{VP}_{\mathrm{nb}}$):**
Polynomial families computed by polynomial-size algebraic circuits without syntactic degree bounds
(matching unrestricted Grochow–Pitassi `IPS`). -/
def InAlgPolySize (R : Type) [CommRing R] (P : PolyFamily R) : Prop :=
  IsPolyBounded P.numVars ∧
  ∃ (C : (n : Nat) → AlgCircuit R (P.numVars n)) (cs ks : Nat),
    (∀ n : Nat, (C n).size ≤ cs * (n + 2) ^ ks) ∧
    (∀ n : Nat, (C n).ComputesAt P n)

/-- Every polynomial family in `InVP R` lies in `InAlgPolySize R`. -/
theorem inVP_subset_inAlgPolySize {R : Type} [CommRing R] {P : PolyFamily R}
    (h : InVP R P) : InAlgPolySize R P := by
  obtain ⟨hv, C, cs, ks, _, _, hsize, _, hcomp⟩ := h
  exact ⟨hv, C, cs, ks, hsize, hcomp⟩

/-- Prepend a Boolean bit `b` to an `Assignment w` via `Fin.cases`. -/
def consAssign {w : Nat} (b : Bool) (e : Assignment w) : Assignment (w + 1) :=
  Fin.cases b e

/-- Enumerate all `2 ^ w` Boolean assignments `Assignment w`. -/
def allAssignments : (w : Nat) → List (Assignment w)
  | 0 => [fun i => i.elim0]
  | w + 1 =>
      (allAssignments w).map (consAssign false) ++
      (allAssignments w).map (consAssign true)

/-- `(allAssignments w)` has exact length `2 ^ w`. -/
@[simp] theorem allAssignments_length (w : Nat) : (allAssignments w).length = 2 ^ w := by
  induction w with
  | zero => rfl
  | succ w ih => simp only [allAssignments, List.length_append, List.length_map, ih, Nat.pow_succ]; omega

/-- Extend a ring input tuple `x : Fin v → S` by a `{0, 1}` witness assignment `e : Assignment w`. -/
def concatBoolWitness {S : Type} [Zero S] [One S] {v w : Nat}
    (x : Fin v → S) (e : Assignment w) (idx : Fin (v + w)) : S :=
  if h : idx.val < v then x ⟨idx.val, h⟩
  else if e ⟨idx.val - v, by omega⟩ then 1 else 0

/-- **Valiant's Class `VNP` (`InVNP R`):**
Polynomial families expressible as exponential Boolean-hypercube sums
`∑_{e ∈ {0, 1}^{w(n)}} C_n(x, e)` of a `VP` circuit family `C_n` with polynomially many witness
variables `w(n)`. -/
def InVNP (R : Type) [CommRing R] (P : PolyFamily R) : Prop :=
  IsPolyBounded P.numVars ∧
  ∃ (w : Nat → Nat) (C : (n : Nat) → AlgCircuit R (P.numVars n + w n))
    (cs ks cd kd : Nat),
    IsPolyBounded w ∧
    (∀ n : Nat, (C n).size ≤ cs * (n + 2) ^ ks) ∧
    (∀ n : Nat, (C n).formalDegree ≤ cd * (n + 2) ^ kd) ∧
    ∀ {S : Type} [CommRing S] (ι : R →+* S) (n : Nat) (x : Fin (P.numVars n) → S),
      P.evalHom ι n x =
        ((allAssignments (w n)).map fun e => (C n).evalHom ι (concatBoolWitness x e)).sum

/-- Valiant's separation proposition `VP ≠ VNP` over commutative ring `R`. -/
def VPNeVNP (R : Type) [CommRing R] : Prop :=
  ∃ P : PolyFamily R, InVNP R P ∧ ¬ InVP R P

/-- Stronger separation proposition `VNP ⊄ InAlgPolySize` ($\mathsf{VNP} \not\subseteq \mathsf{VP}_{\mathrm{nb}}$). -/
def VNPNotInAlgPolySize (R : Type) [CommRing R] : Prop :=
  ∃ P : PolyFamily R, InVNP R P ∧ ¬ InAlgPolySize R P

/-- `VNPNotInAlgPolySize R` implies `VPNeVNP R`. -/
theorem vnpNotInAlgPolySize_imp_vpNeVNP {R : Type} [CommRing R]
    (h : VNPNotInAlgPolySize R) : VPNeVNP R := by
  obtain ⟨P, hVNP, hnot⟩ := h
  exact ⟨P, hVNP, fun hVP => hnot (inVP_subset_inAlgPolySize hVP)⟩

/-- **`VP ⊆ VNP` (`inVP_subset_inVNP`):**
Every polynomial family in `InVP R` belongs to `InVNP R` (witnessed by `w(n) = 0`). -/
theorem inVP_subset_inVNP {R : Type} [CommRing R] {P : PolyFamily R}
    (h : InVP R P) : InVNP R P := by
  obtain ⟨hv, C, cs, ks, cd, kd, hsize, hdeg, hcomp⟩ := h
  refine ⟨hv, (fun _ => 0), C, cs, ks, cd, kd, ⟨0, 0, fun _ => Nat.zero_le _⟩, hsize, hdeg, ?_⟩
  intro S _ ι n x
  rw [← hcomp n ι x]
  change (C n).evalHom ι x =
    (C n).evalHom ι (concatBoolWitness (w := 0) x (fun i : Fin 0 => i.elim0)) + 0
  refine (congrArg ((C n).evalHom ι) ?_).trans (add_zero _).symm
  funext idx
  dsimp only [concatBoolWitness]
  simp only [idx.isLt, ↓reduceDIte]

private theorem list_mul_sum_distrib {S : Type} [CommRing S] {α : Type}
    (c : S) (xs : List α) (f : α → S) :
    c * (xs.map f).sum = (xs.map fun a => c * f a).sum := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, mul_zero]
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]

/-- **Master Hypercube Product-Sum Factorization Lemma:**
Summing `∏_{i < w} g i (e i)` over all `2 ^ w` Boolean assignments `e ∈ allAssignments w` equals
`∏_{i < w} (g i false + g i true)`. -/
theorem sum_allAssignments_prod {S : Type} [CommRing S] :
    ∀ (w : Nat) (g : Fin w → Bool → S),
      (((allAssignments w).map fun e =>
        ((List.finRange w).map fun i => g i (e i)).prod).sum) =
        ((List.finRange w).map fun i => g i false + g i true).prod
  | 0, _ => by simp only [allAssignments, List.map_singleton, List.finRange_zero,
      List.map_nil, List.prod_nil, List.sum_singleton]
  | w + 1, g => by
      simp only [allAssignments, List.map_append, List.sum_append]
      rw [List.map_map, List.map_map]
      have hF : (((allAssignments w).map
          ((fun e : Assignment (w + 1) =>
            ((List.finRange (w + 1)).map fun i => g i (e i)).prod) ∘
            consAssign false)).sum) =
          g 0 false * (((allAssignments w).map fun e =>
            ((List.finRange w).map fun i => g i.succ (e i)).prod).sum) := by
        rw [list_mul_sum_distrib]
        apply congrArg List.sum; apply List.map_congr_left; intro e _
        simp only [Function.comp_def, List.finRange_succ, List.map_cons, List.prod_cons,
          List.map_map, consAssign, Fin.cases_zero, Fin.cases_succ]
      have hT : (((allAssignments w).map
          ((fun e : Assignment (w + 1) =>
            ((List.finRange (w + 1)).map fun i => g i (e i)).prod) ∘
            consAssign true)).sum) =
          g 0 true * (((allAssignments w).map fun e =>
            ((List.finRange w).map fun i => g i.succ (e i)).prod).sum) := by
        rw [list_mul_sum_distrib]
        apply congrArg List.sum; apply List.map_congr_left; intro e _
        simp only [Function.comp_def, List.finRange_succ, List.map_cons, List.prod_cons,
          List.map_map, consAssign, Fin.cases_zero, Fin.cases_succ]
      rw [hF, hT, ← add_mul, sum_allAssignments_prod w (fun i b => g i.succ b)]
      simp only [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]; rfl

/-! ### Part 2B: The `n × n` Permanent & Valiant's `permanent_in_vnp` via Ryser's Formula -/

/-- Enumerate all `n ^ m` functions `Fin m → Fin n` computably. -/
def allFinFns : (m n : Nat) → List (Fin m → Fin n)
  | 0, _ => [fun i => i.elim0]
  | m + 1, n =>
      (List.finRange n).flatMap fun j => (allFinFns m n).map (Fin.cases j)

/-- Decidable surjectivity (hence bijectivity) check on `f : Fin n → Fin n`. -/
def isSurjBool (n : Nat) (f : Fin n → Fin n) : Bool :=
  (List.finRange n).all fun j => (List.finRange n).any fun i => decide (f i = j)

/-- A map `f : Fin n → Fin n` satisfies `isSurjBool n f = true` if and only if `Function.Bijective f`. -/
theorem isSurjBool_eq_true_iff_bijective {n : Nat} (f : Fin n → Fin n) :
    isSurjBool n f = true ↔ Function.Bijective f := by
  rw [Fintype.bijective_iff_surjective_and_card f]
  simp only [Fintype.card_fin, and_true, isSurjBool, List.all_eq_true, List.any_eq_true,
    List.mem_finRange, true_and, decide_eq_true_eq]
  exact ⟨fun h y => h y trivial, fun h y _ => h y⟩

/-- Every function `f : Fin m → Fin n` appears in `allFinFns m n`, and `allFinFns m n` is duplicate-free. -/
theorem allFinFns_mem_and_nodup (m n : Nat) :
    (∀ f : Fin m → Fin n, f ∈ allFinFns m n) ∧ (allFinFns m n).Nodup := by
  induction m with
  | zero =>
      refine ⟨fun f => ?_, List.nodup_singleton _⟩
      have heq : f = (fun i : Fin 0 => i.elim0) := by funext i; exact i.elim0
      rw [heq]; simp [allFinFns]
  | succ m ih =>
      constructor
      · intro f
        dsimp only [allFinFns]
        rw [List.mem_flatMap]
        refine ⟨f 0, List.mem_finRange (f 0), List.mem_map.mpr ⟨fun i => f i.succ, ih.1 _, ?_⟩⟩
        funext k; refine Fin.cases rfl (fun _ => rfl) k
      · dsimp only [allFinFns]
        rw [List.nodup_flatMap]
        refine ⟨fun j _ => ih.2.map fun g₁ g₂ h => ?_, ?_⟩
        · funext i
          exact congrFun h i.succ
        · apply (List.nodup_finRange n).pairwise_of_forall_ne
          intro j₁ _ j₂ _ hne
          dsimp only [Function.onFun]
          rw [List.disjoint_left]
          intro h fh₁ fh₂
          obtain ⟨g₁, _, rfl⟩ := List.mem_map.mp fh₁
          obtain ⟨g₂, _, heq⟩ := List.mem_map.mp fh₂
          have h0 := congrFun heq 0
          exact hne h0.symm

/-- Enumerate all `n!` permutations (bijections) `Fin n → Fin n` with multiplicity `1`. -/
def allPermFns (n : Nat) : List (Fin n → Fin n) :=
  (allFinFns n n).filter (isSurjBool n)

/-- Exact characterization of `allPermFns n`: duplicate-free and contains `σ` iff `Function.Bijective σ`. -/
theorem mem_allPermFns_iff_bijective {n : Nat} (σ : Fin n → Fin n) :
    (σ ∈ allPermFns n ↔ Function.Bijective σ) ∧ (allPermFns n).Nodup := by
  have hall := allFinFns_mem_and_nodup n n
  refine ⟨?_, hall.2.filter _⟩
  unfold allPermFns
  rw [List.mem_filter, ← isSurjBool_eq_true_iff_bijective]
  exact ⟨fun h => h.2, fun h => ⟨hall.1 σ, h⟩⟩

/-- Matrix entry index `(i, j) ↦ i * n + j` in `Fin (n * n)`. -/
def matEntryIdx (n : Nat) (i j : Fin n) : Fin (n * n) :=
  ⟨i.val * n + j.val, by
    have hi := i.isLt; have hj := j.isLt
    calc i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left hj _
      _ = (i.val + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n hi⟩

private theorem map_hom_sum {S T : Type} [CommRing S] [CommRing T] (φ : S →+* T) {α : Type}
    (xs : List α) (f : α → S) :
    φ (xs.map f).sum = (xs.map (fun a => φ (f a))).sum := by
  induction xs with
  | nil => exact map_zero φ
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, map_add, ih]

private theorem map_hom_prod {S T : Type} [CommRing S] [CommRing T] (φ : S →+* T) {α : Type}
    (xs : List α) (f : α → S) :
    φ (xs.map f).prod = (xs.map (fun a => φ (f a))).prod := by
  induction xs with
  | nil => exact map_one φ
  | cons x xs ih => simp only [List.map_cons, List.prod_cons, map_mul, ih]

/-- **The `n × n` Permanent Polynomial Family (`permanentFamily R`):**
`perm_n(X) = ∑_{σ ∈ S_n} ∏_{i < n} X_{i, σ(i)}` over `n^2` matrix variables. -/
def permanentFamily (R : Type) [CommRing R] : PolyFamily R where
  numVars n := n * n
  evalHom := fun _ n X =>
    ((allPermFns n).map fun σ =>
      ((List.finRange n).map fun i => X (matEntryIdx n i (σ i))).prod).sum
  map_evalHom := fun _ φ n X => by
    rw [map_hom_sum]
    apply congrArg List.sum; apply List.map_congr_left; intro σ _
    exact map_hom_prod φ _ _

private theorem concatBoolWitness_right {S : Type} [Zero S] [One S] {a w : Nat}
    (x : Fin a → S) (e : Assignment w) (j : Fin w) :
    concatBoolWitness x e ⟨a + j.val, by omega⟩ = if e j then 1 else 0 := by
  dsimp only [concatBoolWitness]
  have h : ¬ (a + j.val < a) := by omega
  simp only [h, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]

private theorem list_sum_mul_right {S : Type} [CommRing S] {α : Type}
    (xs : List α) (g : α → S) (c : S) :
    (xs.map fun a => g a * c).sum = (xs.map g).sum * c := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, zero_mul]
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]

private theorem list_prod_mul_fn {S : Type} [CommRing S] {α : Type}
    (xs : List α) (g₁ g₂ : α → S) :
    (xs.map fun a => g₁ a * g₂ a).prod = (xs.map g₁).prod * (xs.map g₂).prod := by
  induction xs with
  | nil => simp only [List.map_nil, List.prod_nil, mul_one]
  | cons a as ih => simp only [List.map_cons, List.prod_cons, ih]; ring

private theorem list_prod_ite_one_zero {S : Type} [CommRing S] {α : Type}
    (xs : List α) (p : α → Bool) :
    (xs.map fun a => if p a then (1 : S) else 0).prod = if xs.all p then 1 else 0 := by
  induction xs with
  | nil => simp only [List.map_nil, List.prod_nil, List.all_nil, ↓reduceIte]
  | cons a as ih =>
      rw [List.map_cons, List.prod_cons, List.all_cons, ih]
      cases p a <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.true_and,
        zero_mul, one_mul]

private theorem list_sum_swap {S : Type} [CommRing S] {α β : Type}
    (xs : List α) (ys : List β) (F : α → β → S) :
    (xs.map fun a => (ys.map fun b => F a b).sum).sum =
      (ys.map fun b => (xs.map fun a => F a b).sum).sum := by
  induction xs with
  | nil =>
      simp only [List.map_nil, List.sum_nil]
      induction ys with
      | nil => rfl
      | cons _ _ ihy => simp only [List.map_cons, List.sum_cons, add_zero, ← ihy]
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      clear ih
      induction ys with
      | nil => simp only [List.map_nil, List.sum_nil, add_zero]
      | cons y ys ihy => simp only [List.map_cons, List.sum_cons, ← ihy]; ring

private theorem list_sum_filter_eq {S : Type} [CommRing S] {α : Type}
    (xs : List α) (p : α → Bool) (g : α → S) :
    ((xs.filter p).map g).sum = (xs.map fun a => if p a then g a else 0).sum := by
  induction xs with
  | nil => simp only [List.filter_nil, List.map_nil, List.sum_nil]
  | cons a as ih =>
      rw [List.filter_cons, List.map_cons, List.sum_cons]
      cases p a
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, ih]
      · simp only [↓reduceIte, List.map_cons, List.sum_cons, ih]

private theorem prod_sum_eq_sum_allFinFns {S : Type} [CommRing S] :
    ∀ (m n : Nat) (A : Fin m → Fin n → S),
      (((List.finRange m).map fun i => ((List.finRange n).map fun j => A i j).sum).prod) =
        ((allFinFns m n).map fun f => ((List.finRange m).map fun i => A i (f i)).prod).sum
  | 0, _, _ => by
      simp only [List.finRange_zero, List.map_nil, List.prod_nil, allFinFns, List.map_singleton,
        List.sum_singleton]
  | m + 1, n, A => by
      simp only [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
      have hih := prod_sum_eq_sum_allFinFns m n (fun i j => A i.succ j)
      have hmap_eq : (List.map ((fun i => (List.map (fun j => A i j) (List.finRange n)).sum) ∘ Fin.succ)
          (List.finRange m)).prod =
          (((List.finRange m).map fun i => ((List.finRange n).map fun j => A i.succ j).sum).prod) := rfl
      rw [hmap_eq, hih]
      dsimp only [allFinFns]
      have hflat : ∀ {α β : Type} (xs : List α) (g : α → List β) (h : β → S),
          ((xs.flatMap g).map h).sum = (xs.map fun a => ((g a).map h).sum).sum := by
        intro α β xs g h; induction xs with
        | nil => simp only [List.flatMap_nil, List.map_nil, List.sum_nil]
        | cons x xs ih => simp only [List.flatMap_cons, List.map_append, List.sum_append,
            List.map_cons, List.sum_cons, ih]
      rw [hflat, ← list_sum_mul_right (List.finRange n)]
      apply congrArg List.sum; apply List.map_congr_left; intro j _
      rw [List.map_map, list_mul_sum_distrib]
      apply congrArg List.sum; apply List.map_congr_left; intro f _
      rfl

private def ryserSummandExpr (R : Type) [CommRing R] (n : Nat) :
    AlgExpr R (n * n + n) :=
  let signPart := AlgExpr.prod ((List.finRange n).map fun j =>
    let ej := AlgExpr.var ⟨n * n + j.val, by omega⟩
    AlgExpr.sub (.add ej ej) (.const 1))
  let rowPart := AlgExpr.prod ((List.finRange n).map fun i =>
    AlgExpr.sum ((List.finRange n).map fun j =>
      AlgExpr.mul (.var ⟨n * n + j.val, by omega⟩) (.var ⟨(matEntryIdx n i j).val, by
        have := (matEntryIdx n i j).isLt; omega⟩)))
  .mul signPart rowPart

private theorem ryser_coeff_identity {S : Type} [CommRing S] (n : Nat) (f : Fin n → Fin n) :
    (((allAssignments n).map fun e =>
      (((List.finRange n).map fun j => if e j then (1 : S) else -1).prod) *
      (((List.finRange n).map fun i => if e (f i) then (1 : S) else 0).prod)).sum) =
      if isSurjBool n f then 1 else 0 := by
  have he_im : ∀ e : Assignment n,
      (((List.finRange n).map fun i => if e (f i) then (1 : S) else 0).prod) =
        (((List.finRange n).map fun j =>
          if (List.finRange n).any (fun i => decide (f i = j)) then
            (if e j then (1 : S) else 0)
          else 1).prod) := by
    intro e
    have h1 := list_prod_ite_one_zero (S := S) (List.finRange n) (fun i => e (f i))
    have h2 := list_prod_ite_one_zero (S := S) (List.finRange n) (fun j =>
      !((List.finRange n).any (fun i => decide (f i = j))) || e j)
    have hmap2 : ((List.finRange n).map fun j =>
        if (List.finRange n).any (fun i => decide (f i = j)) then
          (if e j then (1 : S) else 0)
        else 1) =
        ((List.finRange n).map fun j =>
          if (!((List.finRange n).any (fun i => decide (f i = j))) || e j) then (1 : S) else 0) := by
      apply List.map_congr_left; intro j _
      cases (List.finRange n).any (fun i => decide (f i = j)) <;> cases e j <;> rfl
    rw [h1, hmap2, h2]
    have hall_iff : (List.finRange n).all (fun i => e (f i)) =
        (List.finRange n).all (fun j =>
          !((List.finRange n).any (fun i => decide (f i = j))) || e j) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, List.mem_finRange, Bool.or_eq_true, Bool.not_eq_true',
        List.any_eq_false, decide_eq_true_eq, true_implies]
      constructor
      · intro h j
        by_cases hj : ∃ i : Fin n, f i = j
        · obtain ⟨i, rfl⟩ := hj; exact Or.inr (h i)
        · exact Or.inl fun i hi => hj ⟨i, hi⟩
      · intro h i
        rcases h (f i) with hno | he
        · exact False.elim (hno i rfl)
        · exact he
    rw [hall_iff]
  have hcongr : (((allAssignments n).map fun e =>
      (((List.finRange n).map fun j => if e j then (1 : S) else -1).prod) *
      (((List.finRange n).map fun i => if e (f i) then (1 : S) else 0).prod))) =
      (((allAssignments n).map fun e =>
        ((List.finRange n).map fun j =>
          (if e j then (1 : S) else -1) *
          (if (List.finRange n).any (fun i => decide (f i = j)) then
            (if e j then (1 : S) else 0)
          else 1)).prod)) := by
    apply List.map_congr_left; intro e _
    rw [he_im e, ← list_prod_mul_fn]
  rw [hcongr, sum_allAssignments_prod n (fun j b =>
    (if b then (1 : S) else -1) *
    (if (List.finRange n).any (fun i => decide (f i = j)) then
      (if b then (1 : S) else 0)
    else 1))]
  have hfac : ((List.finRange n).map fun j =>
      (if false = true then (1 : S) else -1) *
        (if (List.finRange n).any (fun i => decide (f i = j)) then
          if false = true then 1 else 0
        else 1) +
      (if true = true then (1 : S) else -1) *
        (if (List.finRange n).any (fun i => decide (f i = j)) then
          if true = true then 1 else 0
        else 1)) =
      ((List.finRange n).map fun j =>
        if (List.finRange n).any (fun i => decide (f i = j)) then (1 : S) else 0) := by
    apply List.map_congr_left; intro j _
    cases (List.finRange n).any (fun i => decide (f i = j)) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, mul_one, zero_add, neg_add_cancel]
  rw [hfac]
  exact list_prod_ite_one_zero (List.finRange n) _

private theorem ryserSummand_subbounds (R : Type) [CommRing R] (n : Nat) :
    (AlgExpr.prod ((List.finRange n).map fun j =>
      AlgExpr.sub (.add (AlgExpr.var (R := R) (K := n * n + n) ⟨n * n + j.val, by omega⟩)
        (AlgExpr.var ⟨n * n + j.val, by omega⟩)) (.const 1))).numGates ≤ n * 8 + 1 ∧
    (AlgExpr.prod ((List.finRange n).map fun j =>
      AlgExpr.sub (.add (AlgExpr.var (R := R) (K := n * n + n) ⟨n * n + j.val, by omega⟩)
        (AlgExpr.var ⟨n * n + j.val, by omega⟩)) (.const 1))).deg ≤ n ∧
    (AlgExpr.prod ((List.finRange n).map fun i =>
      AlgExpr.sum ((List.finRange n).map fun j =>
        AlgExpr.mul (AlgExpr.var (R := R) (K := n * n + n) ⟨n * n + j.val, by omega⟩)
          (.var ⟨(matEntryIdx n i j).val, by have := (matEntryIdx n i j).isLt; omega⟩)))).numGates ≤
      n * (4 * n + 2) + 1 ∧
    (AlgExpr.prod ((List.finRange n).map fun i =>
      AlgExpr.sum ((List.finRange n).map fun j =>
        AlgExpr.mul (AlgExpr.var (R := R) (K := n * n + n) ⟨n * n + j.val, by omega⟩)
          (.var ⟨(matEntryIdx n i j).val, by have := (matEntryIdx n i j).isLt; omega⟩)))).deg ≤
      2 * n := by
  have hs1 := algExpr_prod_bounds (R := R) (K := n * n + n) ((List.finRange n).map fun j =>
    AlgExpr.sub (.add (AlgExpr.var ⟨n * n + j.val, by omega⟩)
      (AlgExpr.var ⟨n * n + j.val, by omega⟩)) (.const 1)) 7 1 (fun e he => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
      dsimp only [AlgExpr.sub, AlgExpr.neg, AlgExpr.numGates, AlgExpr.deg]
      decide)
  have hs2 := algExpr_prod_bounds (R := R) (K := n * n + n) ((List.finRange n).map fun i =>
    AlgExpr.sum ((List.finRange n).map fun j =>
      AlgExpr.mul (AlgExpr.var (R := R) (K := n * n + n) ⟨n * n + j.val, by omega⟩)
        (.var ⟨(matEntryIdx n i j).val, by have := (matEntryIdx n i j).isLt; omega⟩)))
    (4 * n + 1) 2 (fun e he => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
      have hsum := algExpr_sum_bounds (R := R) (K := n * n + n) ((List.finRange n).map fun j =>
        AlgExpr.mul (AlgExpr.var (R := R) (K := n * n + n) ⟨n * n + j.val, by omega⟩)
          (.var ⟨(matEntryIdx n i j).val, by have := (matEntryIdx n i j).isLt; omega⟩))
        3 2 (fun t ht => by
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
          simp only [AlgExpr.numGates, AlgExpr.deg, Nat.le_refl, and_self])
      rw [List.length_map, List.length_finRange] at hsum
      exact ⟨by have := hsum.1; omega, hsum.2⟩)
  rw [List.length_map, List.length_finRange] at hs1 hs2
  exact ⟨hs1.1, by simpa only [Nat.mul_one] using hs1.2, hs2.1, Nat.mul_comm n 2 ▸ hs2.2⟩

/-- **Valiant's Theorem (`permanent_in_vnp` via Ryser's Inclusion-Exclusion Formula):**
Over **every** commutative ring `R`, the `n × n` Permanent family `permanentFamily R` belongs to
`InVNP R`, witnessed by Ryser's circuit of size `≤ 12 * (n + 2) ^ 2` and formal degree `≤ 3 * (n + 2)`. -/
theorem permanent_in_vnp (R : Type) [CommRing R] : InVNP R (permanentFamily R) := by
  refine ⟨⟨1, 2, fun n => by
      dsimp only [permanentFamily]
      rw [Nat.one_mul]
      have hsq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
      omega⟩,
    (fun n => n), (fun n => (ryserSummandExpr R n).toCircuit),
    12, 2, 3, 1, ⟨1, 1, fun n => by dsimp only; rw [Nat.one_mul, Nat.pow_one]; omega⟩, ?_, ?_, ?_⟩
  · intro n
    dsimp only [permanentFamily]
    have hsp := (ryserSummandExpr R n).toCircuit_spec
    have hsub := ryserSummand_subbounds R n
    rw [hsp.1]
    dsimp only [ryserSummandExpr, AlgExpr.numGates]
    have hsq : 12 * (n + 2) ^ 2 = 12 * (n * n) + 48 * n + 48 := by ring
    have hl2 : n * (4 * n + 2) = 4 * (n * n) + 2 * n := by ring
    omega
  · intro n
    dsimp only [permanentFamily]
    have hsp := (ryserSummandExpr R n).toCircuit_spec
    have hsub := ryserSummand_subbounds R n
    rw [hsp.2.1, Nat.pow_one]
    dsimp only [ryserSummandExpr, AlgExpr.deg]
    omega
  · intro S _ ι n X
    dsimp only [permanentFamily] at X ⊢
    have hev_each : ∀ e : Assignment n,
        (ryserSummandExpr R n).toCircuit.evalHom ι (concatBoolWitness X e) =
          ((allFinFns n n).map fun f =>
            ((((List.finRange n).map fun j => if e j then (1 : S) else -1).prod) *
              (((List.finRange n).map fun i => if e (f i) then (1 : S) else 0).prod)) *
            (((List.finRange n).map fun i => X (matEntryIdx n i (f i))).prod)).sum := by
      intro e
      rw [(ryserSummandExpr R n).toCircuit_spec.2.2]
      dsimp only [ryserSummandExpr, AlgExpr.evalHom]
      rw [evalHom_algExpr_prod, evalHom_algExpr_prod, List.map_map, List.map_map]
      have hsign : ((List.finRange n).map
          ((fun e_1 => AlgExpr.evalHom ι (concatBoolWitness X e) e_1) ∘ fun j : Fin n =>
            let ej : AlgExpr R (n * n + n) := AlgExpr.var ⟨n * n + j.val, by omega⟩
            AlgExpr.sub (.add ej ej) (.const 1))) =
          ((List.finRange n).map fun j => if e j then (1 : S) else -1) := by
        apply List.map_congr_left; intro j _
        dsimp only [Function.comp_def]
        rw [evalHom_algExpr_sub]
        dsimp only [AlgExpr.evalHom]
        rw [concatBoolWitness_right X e j]
        cases e j <;> simp only [Bool.false_eq_true, ↓reduceIte, map_one, zero_add, zero_sub,
          one_add_one_eq_two, show (2 : S) - 1 = 1 by ring]
      have hrows : ((List.finRange n).map
          ((fun e_1 => AlgExpr.evalHom ι (concatBoolWitness X e) e_1) ∘ fun i : Fin n =>
            AlgExpr.sum ((List.finRange n).map fun j =>
              AlgExpr.mul (AlgExpr.var (R := R) ⟨n * n + j.val, by omega⟩)
                (.var ⟨(matEntryIdx n i j).val, by have := (matEntryIdx n i j).isLt; omega⟩)))) =
          ((List.finRange n).map fun i =>
            ((List.finRange n).map fun j =>
              (if e j then (1 : S) else 0) * X (matEntryIdx n i j)).sum) := by
        apply List.map_congr_left; intro i _
        dsimp only [Function.comp_def]
        rw [evalHom_algExpr_sum, List.map_map]
        apply congrArg List.sum; apply List.map_congr_left; intro j _
        dsimp only [Function.comp_def, AlgExpr.evalHom]
        rw [concatBoolWitness_right X e j]
        dsimp only [concatBoolWitness]
        simp only [(matEntryIdx n i j).isLt, ↓reduceDIte, Fin.eta]
      rw [hsign, hrows, prod_sum_eq_sum_allFinFns n n, list_mul_sum_distrib]
      apply congrArg List.sum; apply List.map_congr_left; intro f _
      rw [list_prod_mul_fn]; ring
    rw [List.map_congr_left (fun e _ => hev_each e), list_sum_swap]
    have hcoeff : ((allFinFns n n).map fun f =>
        (((allAssignments n).map fun e =>
          ((((List.finRange n).map fun j => if e j then (1 : S) else -1).prod) *
            (((List.finRange n).map fun i => if e (f i) then (1 : S) else 0).prod)) *
          (((List.finRange n).map fun i => X (matEntryIdx n i (f i))).prod)).sum)) =
        ((allFinFns n n).map fun f =>
          if isSurjBool n f then
            ((List.finRange n).map fun i => X (matEntryIdx n i (f i))).prod
          else 0) := by
      apply List.map_congr_left; intro f _
      rw [list_sum_mul_right, ryser_coeff_identity n f]
      cases isSurjBool n f <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, one_mul]
    rw [hcoeff]
    dsimp only [permanentFamily, allPermFns]
    exact list_sum_filter_eq _ _ _

/-! ### Part 2C: Grochow–Pitassi Canonical `VNP` Certificate & Conditional `VP ≠ VNP` Bridge -/

/-- Explicit polynomial-size family of unsatisfiable CNF formulas `cnf n` over `numVars n` variables. -/
structure ExplicitUnsatCNFFamily where
  numVars : Nat → Nat
  vars_poly : IsPolyBounded numVars
  cnf : (n : Nat) → CNF (numVars n)
  cnf_poly : IsPolyBounded (fun n => cnfSize (cnf n))
  unsat : ∀ n : Nat, (cnf n).Unsatisfiable

private def lagrangeFactorExpr (R : Type) [CommRing R] (v m : Nat) (i : Fin v) :
    AlgExpr R ((v + m + v) + v) :=
  let xi : AlgExpr R ((v + m + v) + v) := .var ⟨i.val, by omega⟩
  let ei : AlgExpr R ((v + m + v) + v) := .var ⟨(v + m + v) + i.val, by omega⟩
  .add (.mul ei xi) (.mul ei.oneSub xi.oneSub)

private def lagrangeFullExpr (R : Type) [CommRing R] (v m : Nat) :
    AlgExpr R ((v + m + v) + v) :=
  AlgExpr.prod ((List.finRange v).map (lagrangeFactorExpr R v m))

private def lagrangeSkipExpr (R : Type) [CommRing R] (v m : Nat) (u : Fin v) :
    AlgExpr R ((v + m + v) + v) :=
  AlgExpr.prod (((List.finRange v).filter (fun i => decide (i ≠ u))).map (lagrangeFactorExpr R v m))

private def litFalseXExpr (R : Type) [CommRing R] (v m : Nat) (l : Lit v) :
    AlgExpr R ((v + m + v) + v) :=
  let xv : AlgExpr R ((v + m + v) + v) := .var ⟨l.var.val, by omega⟩
  if l.sign then xv.oneSub else xv

private def litFalseEExpr (R : Type) [CommRing R] (v m : Nat) (l : Lit v) :
    AlgExpr R ((v + m + v) + v) :=
  let ev : AlgExpr R ((v + m + v) + v) := .var ⟨(v + m + v) + l.var.val, by omega⟩
  if l.sign then ev.oneSub else ev

private def clTelExpr (R : Type) [CommRing R] (v m : Nat) :
    List (Lit v) → AlgExpr R ((v + m + v) + v)
  | [] => .const 0
  | l :: ls =>
      let zv : AlgExpr R ((v + m + v) + v) := .var ⟨v + m + l.var.val, by omega⟩
      .add (.mul zv.neg (lagrangeSkipExpr R v m l.var))
        (.mul (litFalseXExpr R v m l) (clTelExpr R v m ls))

private def clauseCertExpr (R : Type) [CommRing R] (v m j : Nat) (c : Clause v) :
    AlgExpr R ((v + m + v) + v) :=
  let yj : AlgExpr R ((v + m + v) + v) :=
    if hj : j < m then .var ⟨v + j, by omega⟩ else .const 0
  .add (.mul yj (lagrangeFullExpr R v m)) (clTelExpr R v m c)

private def cnfTelExpr (R : Type) [CommRing R] (v m : Nat) :
    Nat → List (Clause v) → AlgExpr R ((v + m + v) + v)
  | _, [] => .const 0
  | j, c :: cs =>
      let cf := AlgExpr.prod (c.map (litFalseEExpr R v m))
      .add (.mul cf (clauseCertExpr R v m j c))
        (.mul cf.oneSub (cnfTelExpr R v m (j + 1) cs))

private def ipsVNPSummandExpr (R : Type) [CommRing R] {v : Nat} (cnf : CNF v) :
    AlgExpr R ((v + (cnfToPolySystem R cnf).length + v) + v) :=
  cnfTelExpr R v (cnfToPolySystem R cnf).length 0 cnf

private theorem prod_finRange_split {S : Type} [CommRing S] {v : Nat}
    (u : Fin v) (g : Fin v → S) :
    ((List.finRange v).map g).prod =
      g u * (((List.finRange v).filter (fun i => decide (i ≠ u))).map g).prod := by
  have hgen : ∀ (xs : List (Fin v)), xs.Nodup → u ∈ xs →
      (xs.map g).prod = g u * ((xs.filter (fun i => decide (i ≠ u))).map g).prod := by
    intro xs; induction xs with
    | nil => intro _ hm; nomatch hm
    | cons a as ih =>
        intro hnd hm
        rw [List.nodup_cons] at hnd
        by_cases hau : a = u
        · subst hau
          have hfilt : as.filter (fun i => decide (i ≠ a)) = as := by
            rw [List.filter_eq_self]
            intro b hb; exact decide_eq_true (fun hba => hnd.1 (hba ▸ hb))
          rw [List.map_cons, List.prod_cons, List.filter_cons]
          simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [hfilt]
        · have htl : u ∈ as := (List.mem_cons.mp hm).resolve_left (fun h => hau h.symm)
          simp only [List.map_cons, List.prod_cons, List.filter_cons, decide_eq_true hau,
            ↓reduceIte, ih hnd.2 htl]
          ring
  exact hgen (List.finRange v) (List.nodup_finRange v) (List.mem_finRange u)

private theorem ipsZeroSub_ge_eval {R S : Type} [CommRing R] [CommRing S] {v m : Nat}
    (ι : R →+* S) (x : Fin v → S) (k : Nat) (hk : k < v + m + v) (hge : v ≤ k) :
    (ipsZeroSub R (m := m) ⟨k, hk⟩).evalHom ι x = 0 := by
  dsimp only [ipsZeroSub]
  have hn : ¬ (k < v) := by omega
  simp only [hn, ↓reduceDIte, AlgCircuit.evalHom_const, map_zero]

private theorem lagrangeFactorExpr_eval {R S : Type} [CommRing R] [CommRing S] {v m : Nat}
    (ι : R →+* S) (x : Fin v → S) (e : Assignment v) (w : Fin ((v + m + v) + v) → S)
    (i : Fin v) (hxi : w ⟨i.val, by omega⟩ = x i)
    (hei : w ⟨(v + m + v) + i.val, by omega⟩ = if e i then 1 else 0) :
    (lagrangeFactorExpr R v m i).evalHom ι w = (if e i then x i else 1 - x i) := by
  dsimp only [lagrangeFactorExpr]
  simp only [AlgExpr.evalHom, evalHom_algExpr_oneSub, hxi, hei]
  cases e i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring

private theorem clTelExpr_zero_and_axiom {R S : Type} [CommRing R] [CommRing S] {v m : Nat}
    (ι : R →+* S) (x : Fin v → S) (e : Assignment v) :
    let wZero : Fin ((v + m + v) + v) → S :=
      concatBoolWitness (fun idx => (ipsZeroSub R (n := v) (m := m) idx).evalHom ι x) e
    ∀ (ls : List (Lit v)),
      (clTelExpr R v m ls).evalHom ι wZero = 0 ∧
      (∀ (axioms : List (AlgCircuit R v)) (hm : axioms.length = m),
        (∀ l ∈ ls, l.eval e = false) →
        let wAx : Fin ((v + m + v) + v) → S :=
          concatBoolWitness (fun idx =>
            (ipsAxiomSub R axioms ⟨idx.val, by omega⟩).evalHom ι x) e
        (clTelExpr R v m ls).evalHom ι wAx =
          (1 - (ls.map fun l => if l.sign then 1 - x l.var else x l.var).prod) *
            ((List.finRange v).map fun i => if e i then x i else 1 - x i).prod) := by
  intro wZero ls
  induction ls with
  | nil =>
      refine ⟨by dsimp only [clTelExpr, AlgExpr.evalHom]; exact map_zero ι, fun _ _ _ => ?_⟩
      simp only [clTelExpr, AlgExpr.evalHom, map_zero, List.map_nil, List.prod_nil, sub_self,
        zero_mul]
  | cons l rest ih =>
      refine ⟨?_, fun axioms hm hfalse => ?_⟩
      · dsimp only [clTelExpr, AlgExpr.evalHom]
        rw [evalHom_algExpr_neg, ih.1]
        have hz0 : (AlgExpr.var (R := R) (K := (v + m + v) + v)
            ⟨v + m + l.var.val, by omega⟩).evalHom ι wZero = 0 := by
          dsimp only [AlgExpr.evalHom, wZero, concatBoolWitness]
          have h1 : v + m + l.var.val < v + m + v := by omega
          simp only [h1, ↓reduceDIte]
          exact ipsZeroSub_ge_eval ι x (v + m + l.var.val) h1 (by omega)
        rw [hz0]; ring
      · intro wAx
        have hl_false : l.eval e = false := hfalse l List.mem_cons_self
        have hrest := ih.2 axioms hm (fun l' hl' => hfalse l' (List.mem_cons_of_mem l hl'))
        dsimp only [clTelExpr, AlgExpr.evalHom]
        rw [evalHom_algExpr_neg]
        have hz_ev : (AlgExpr.var (R := R) (K := (v + m + v) + v)
            ⟨v + m + l.var.val, by omega⟩).evalHom ι wAx = x l.var ^ 2 - x l.var := by
          dsimp only [AlgExpr.evalHom, wAx, concatBoolWitness, ipsAxiomSub]
          have h1 : v + m + l.var.val < v + m + v := by omega
          have h2 : ¬ (v + m + l.var.val < v) := by omega
          have h3 : ¬ (v + m + l.var.val < v + axioms.length) := by omega
          simp only [h1, h2, h3, ↓reduceDIte]
          have heq_sub : v + m + l.var.val - (v + axioms.length) = l.var.val := by omega
          have hfin : (⟨v + m + l.var.val - (v + axioms.length), by omega⟩ : Fin v) = l.var :=
            Fin.ext heq_sub
          rw [hfin, evalHom_boolAxiomCircuit]
        have hwAx_var : ∀ i : Fin v, wAx ⟨i.val, by omega⟩ = x i := by
          intro i; dsimp only [wAx, concatBoolWitness, ipsAxiomSub]
          have h1 : i.val < v + m + v := by omega
          simp only [h1, i.isLt, ↓reduceDIte, Fin.eta, AlgCircuit.evalHom_var]
        have hwAx_e : ∀ i : Fin v,
            wAx ⟨(v + m + v) + i.val, by omega⟩ = (if e i then 1 else 0) :=
          fun i => concatBoolWitness_right _ e i
        have hlit_ev : (litFalseXExpr R v m l).evalHom ι wAx =
            (if l.sign then 1 - x l.var else x l.var) := by
          dsimp only [litFalseXExpr]
          cases l.sign <;> simp only [↓reduceIte, Bool.false_eq_true,
            evalHom_algExpr_oneSub, AlgExpr.evalHom, hwAx_var l.var]
        have hskip_ev : (lagrangeSkipExpr R v m l.var).evalHom ι wAx =
            (((List.finRange v).filter (fun i => decide (i ≠ l.var))).map fun i =>
              if e i then x i else 1 - x i).prod := by
          dsimp only [lagrangeSkipExpr]
          rw [evalHom_algExpr_prod, List.map_map]
          apply congrArg List.prod; apply List.map_congr_left; intro i _
          exact lagrangeFactorExpr_eval ι x e wAx i (hwAx_var i) (hwAx_e i)
        rw [hz_ev, hlit_ev, hskip_ev, hrest]
        have hsplit := prod_finRange_split l.var (fun i : Fin v => if e i then x i else 1 - x i)
        rw [hsplit]
        simp only [List.map_cons, List.prod_cons]
        dsimp only [Lit.eval] at hl_false
        cases hsgn : l.sign
        · rw [hsgn] at hl_false
          cases he : e l.var
          · rw [he] at hl_false; cases hl_false
          · simp only [Bool.false_eq_true, ↓reduceIte]; ring
        · rw [hsgn] at hl_false
          cases he : e l.var
          · simp only [Bool.false_eq_true, ↓reduceIte]; ring
          · rw [he] at hl_false; cases hl_false

private theorem cnfTelExpr_zero_and_axiom {R S : Type} [CommRing R] [CommRing S] {v : Nat}
    (cnf₀ : CNF v) (ι : R →+* S) (x : Fin v → S) (e : Assignment v) :
    let m := (cnfToPolySystem R cnf₀).length
    let wZero : Fin ((v + m + v) + v) → S :=
      concatBoolWitness (fun idx => (ipsZeroSub R (n := v) (m := m) idx).evalHom ι x) e
    let wAx : Fin ((v + m + v) + v) → S :=
      concatBoolWitness (fun idx =>
        (ipsAxiomSub R (cnfToPolySystem R cnf₀) idx).evalHom ι x) e
    ∀ (cs : List (Clause v)) (j : Nat),
      (cnfTelExpr R v m j cs).evalHom ι wZero = 0 ∧
      ((∀ (k : Nat) (hk : k < cs.length), ∃ (hk₀ : j + k < cnf₀.length), cnf₀[j + k]'hk₀ = cs[k]'hk) →
        CNF.eval cs e = false →
        (cnfTelExpr R v m j cs).evalHom ι wAx =
          ((List.finRange v).map fun i => if e i then x i else 1 - x i).prod) := by
  intro m wZero wAx cs
  induction cs with
  | nil =>
      intro j
      exact ⟨by simp only [cnfTelExpr, AlgExpr.evalHom, map_zero], fun _ h => by cases h⟩
  | cons c rest ih =>
      intro j
      have hlag_factor : ∀ (w : Fin ((v + m + v) + v) → S),
          (∀ i : Fin v, w ⟨i.val, by omega⟩ = x i ∧
            w ⟨(v + m + v) + i.val, by omega⟩ = (if e i then 1 else 0)) →
          (lagrangeFullExpr R v m).evalHom ι w =
            ((List.finRange v).map fun i => if e i then x i else 1 - x i).prod := by
        intro w hw; dsimp only [lagrangeFullExpr]
        rw [evalHom_algExpr_prod, List.map_map]
        apply congrArg List.prod; apply List.map_congr_left; intro i _
        dsimp only [Function.comp_def]
        exact lagrangeFactorExpr_eval ι x e w i (hw i).1 (hw i).2
      have hcf_eval : ∀ (d : Clause v) (w : Fin ((v + m + v) + v) → S),
          (∀ i : Fin v, w ⟨(v + m + v) + i.val, by omega⟩ = (if e i then 1 else 0)) →
          (AlgExpr.prod (d.map (litFalseEExpr R v m))).evalHom ι w =
            (if d.eval e then 0 else 1) := by
        intro d w hw
        rw [evalHom_algExpr_prod, List.map_map]
        induction d with
        | nil => simp only [List.map_nil, List.prod_nil, Clause.eval_nil, Bool.false_eq_true, ↓reduceIte]
        | cons l ls ihl =>
            rw [List.map_cons, List.prod_cons, Clause.eval_cons, ihl]
            have hl : ((fun E => AlgExpr.evalHom ι w E) ∘ litFalseEExpr R v m) l =
                if l.eval e then 0 else 1 := by
              dsimp only [Function.comp_def, litFalseEExpr, Lit.eval]
              rcases Bool.dichotomy l.sign with hls | hls <;>
                rcases Bool.dichotomy (e l.var) with hel | hel <;>
                simp only [hls, hel, ↓reduceIte, Bool.false_eq_true, evalHom_algExpr_oneSub,
                  AlgExpr.evalHom, hw l.var, sub_zero, sub_self] <;> rfl
            rw [hl]
            cases l.eval e <;> cases Clause.eval ls e <;>
              simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_false, Bool.or_true,
                mul_zero, mul_one]
      refine ⟨?_, fun hidx hcs_false => ?_⟩
      · dsimp only [cnfTelExpr, AlgExpr.evalHom]
        rw [(ih (j + 1)).1, mul_zero, add_zero]
        dsimp only [clauseCertExpr, AlgExpr.evalHom]
        rw [(clTelExpr_zero_and_axiom (m := m) ι x e c).1, add_zero]
        have hy0 : (if hj : j < m then AlgExpr.var (R := R) (K := (v + m + v) + v) ⟨v + j, by omega⟩
            else .const 0).evalHom ι wZero = 0 := by
          by_cases hj : j < m
          · simp only [hj, ↓reduceDIte, AlgExpr.evalHom, wZero, concatBoolWitness]
            have h1 : v + j < v + m + v := by omega
            simp only [h1, ↓reduceDIte]; exact ipsZeroSub_ge_eval ι x (v + j) h1 (by omega)
          · simp only [hj, ↓reduceDIte, AlgExpr.evalHom, map_zero]
        rw [hy0, zero_mul, mul_zero]
      · have hcf_ax := hcf_eval c wAx (fun i => concatBoolWitness_right _ e i)
        dsimp only [cnfTelExpr, AlgExpr.evalHom]
        rw [evalHom_algExpr_oneSub, hcf_ax]
        cases hce : c.eval e with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, sub_self, zero_mul, add_zero, one_mul]
            obtain ⟨hj_cnf, hcj_eq⟩ := hidx 0 (List.length_pos_of_ne_nil (by intro h; cases h))
            have hj_m : j < m := by
              dsimp only [m]; unfold cnfToPolySystem; rw [List.length_map]; exact hj_cnf
            dsimp only [clauseCertExpr, AlgExpr.evalHom]
            simp only [hj_m, ↓reduceDIte, AlgExpr.evalHom]
            have hy_ax : wAx ⟨v + j, by omega⟩ = (clauseToCircuit R c).evalHom ι x := by
              dsimp only [wAx, concatBoolWitness, ipsAxiomSub]
              have h1 : v + j < v + m + v := by omega
              have h2 : ¬ (v + j < v) := by omega
              have h3 : v + j < v + (cnfToPolySystem R cnf₀).length := by omega
              simp only [h1, h2, h3, ↓reduceDIte, Nat.add_sub_cancel_left]
              unfold cnfToPolySystem
              simp only [List.getElem_map, Nat.add_zero] at hcj_eq ⊢
              rw [hcj_eq]; rfl
            have hlag_ax := hlag_factor wAx (fun i => by
              dsimp only [wAx, concatBoolWitness, ipsAxiomSub]
              have h1 : i.val < v + m + v := by omega
              have h2 : ¬ ((v + m + v) + i.val < v + m + v) := by omega
              simp only [h1, i.isLt, ↓reduceDIte, Fin.eta, h2, Nat.add_sub_cancel_left,
                AlgCircuit.evalHom_var, and_self])
            have hcl_false : ∀ l ∈ c, l.eval e = false := by
              intro l hl; by_contra hlt
              have hce_t : c.eval e = true :=
                List.any_eq_true.mpr ⟨l, hl, Bool.eq_true_of_not_eq_false hlt⟩
              rw [hce] at hce_t; cases hce_t
            have htel := (clTelExpr_zero_and_axiom (m := m) ι x e c).2
              (cnfToPolySystem R cnf₀) rfl hcl_false
            rw [hy_ax, hlag_ax, htel, evalHom_clauseToCircuit]; ring
        | true =>
            simp only [↓reduceIte, zero_mul, zero_add, sub_zero, one_mul]
            have hrest_false : CNF.eval rest e = false := by
              dsimp only [CNF.eval] at hcs_false ⊢
              rw [List.all_cons, hce, Bool.true_and] at hcs_false; exact hcs_false
            exact (ih (j + 1)).2 (fun k hk => by
              obtain ⟨hk1, hget⟩ := hidx (k + 1) (Nat.succ_lt_succ hk)
              have heq : j + 1 + k = j + (k + 1) := by omega
              exact ⟨heq ▸ hk1, by simpa only [heq, List.getElem_cons_succ] using hget⟩) hrest_false

/-- **Canonical Grochow–Pitassi `VNP` `IPS` Certificate Family (`canonicalIPSVNPFamily`):**
For any explicit polynomial-size unsatisfiable CNF family `F`, defines the formal polynomial family
over `(x, y, z)` (`v_n + m_n + v_n` variables) given by Boolean-cube Lagrange interpolation of the
first-falsified-clause refutation with Boolean-idempotence telescoping. -/
def canonicalIPSVNPFamily (R : Type) [CommRing R] (F : ExplicitUnsatCNFFamily) :
    PolyFamily R where
  numVars n := F.numVars n + (cnfToPolySystem R (F.cnf n)).length + F.numVars n
  evalHom := fun ι n xyz =>
    ((allAssignments (F.numVars n)).map fun e =>
      (ipsVNPSummandExpr R (F.cnf n)).evalHom ι (concatBoolWitness xyz e)).sum
  map_evalHom := fun ι φ n xyz => by
    rw [map_hom_sum]
    apply congrArg List.sum; apply List.map_congr_left; intro e _
    have hmap_expr : ∀ {K : Nat} (E : AlgExpr R K) (w : Fin K → _),
        φ (E.evalHom ι w) = E.evalHom (φ.comp ι) (fun u => φ (w u)) := by
      intro K E w; induction E with
      | const c => rfl
      | var u => rfl
      | add E₁ E₂ ih₁ ih₂ => simp only [AlgExpr.evalHom, map_add, ih₁, ih₂]
      | mul E₁ E₂ ih₁ ih₂ => simp only [AlgExpr.evalHom, map_mul, ih₁, ih₂]
    rw [hmap_expr]
    congr 1; funext idx
    dsimp only [concatBoolWitness]
    split_ifs <;> simp only [map_zero, map_one]

private theorem ips_vnp_step_arith (cl v cs_rest g0 g1 g2 g3 g4 : Nat)
    (h0 : g0 ≤ 6 * cl + 1) (h1 : g1 ≤ cl * (16 * v + 12) + 1)
    (h2 : g2 ≤ 16 * v + 1) (h3 : g3 = 1) (h4 : g4 ≤ 64 * cs_rest * (v + 2) + 1) :
    g0 + (g3 + g2 + 1 + g1 + 1) + 1 + (1 + (1 + g0 + 1) + 1 + g4 + 1) + 1 ≤
      64 * (cl + 1 + cs_rest) * (v + 2) + 1 := by
  have hdist : 64 * (cl + 1 + cs_rest) * (v + 2) =
      64 * cs_rest * (v + 2) + 64 * cl * v + 128 * cl + 64 * v + 128 := by ring
  have hmul : cl * (16 * v + 12) = 16 * (cl * v) + 12 * cl := by ring
  have hassoc : 64 * cl * v = 64 * (cl * v) := by ring
  rw [hdist, hassoc]; rw [hmul] at h1; omega

private theorem ipsVNPSummandExpr_bounds (R : Type) [CommRing R] {v : Nat} (cnf : CNF v) :
    (ipsVNPSummandExpr R cnf).numGates ≤ 64 * (cnfSize cnf + 1) * (v + 2) ∧
    (ipsVNPSummandExpr R cnf).deg ≤ 2 * cnfSize cnf + 2 * v + 2 := by
  let m := (cnfToPolySystem R cnf).length
  have hlag_f : ∀ i : Fin v,
      (lagrangeFactorExpr R v m i).numGates ≤ 15 ∧ (lagrangeFactorExpr R v m i).deg ≤ 2 := by
    intro i; dsimp only [lagrangeFactorExpr, AlgExpr.oneSub, AlgExpr.sub, AlgExpr.neg,
      AlgExpr.numGates, AlgExpr.deg]; decide
  have hlag_full : (lagrangeFullExpr R v m).numGates ≤ 16 * v + 1 ∧
      (lagrangeFullExpr R v m).deg ≤ 2 * v := by
    dsimp only [lagrangeFullExpr]
    have hb := algExpr_prod_bounds ((List.finRange v).map (lagrangeFactorExpr R v m)) 15 2
      (fun E hE => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hE; exact hlag_f i)
    rw [List.length_map, List.length_finRange] at hb
    exact ⟨by have := hb.1; omega, by have := hb.2; omega⟩
  have hlag_skip : ∀ u : Fin v,
      (lagrangeSkipExpr R v m u).numGates ≤ 16 * v + 1 ∧
      (lagrangeSkipExpr R v m u).deg ≤ 2 * v := by
    intro u; dsimp only [lagrangeSkipExpr]
    have hb := algExpr_prod_bounds
      (((List.finRange v).filter (fun i => decide (i ≠ u))).map (lagrangeFactorExpr R v m)) 15 2
      (fun E hE => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hE; exact hlag_f i)
    have hfl : ((List.finRange v).filter (fun i => decide (i ≠ u))).length ≤ v :=
      (List.length_filter_le _ _).trans_eq List.length_finRange
    rw [List.length_map] at hb
    have h1 : ((List.finRange v).filter (fun i => decide (i ≠ u))).length * 16 ≤ v * 16 :=
      Nat.mul_le_mul_right 16 hfl
    have h2 : ((List.finRange v).filter (fun i => decide (i ≠ u))).length * 2 ≤ v * 2 :=
      Nat.mul_le_mul_right 2 hfl
    exact ⟨by have := hb.1; omega, by have := hb.2; omega⟩
  have hclTel : ∀ ls : List (Lit v),
      (clTelExpr R v m ls).numGates ≤ ls.length * (16 * v + 12) + 1 ∧
      (clTelExpr R v m ls).deg ≤ ls.length + 2 * v + 1 := by
    intro ls; induction ls with
    | nil =>
        dsimp only [clTelExpr, AlgExpr.numGates, AlgExpr.deg, List.length_nil]
        exact ⟨Nat.le_add_left _ _, Nat.zero_le _⟩
    | cons l rest ih =>
        have hsk := hlag_skip l.var
        have hlit : (litFalseXExpr R v m l).numGates ≤ 5 ∧ (litFalseXExpr R v m l).deg ≤ 1 := by
          dsimp only [litFalseXExpr, AlgExpr.oneSub, AlgExpr.sub, AlgExpr.neg]
          cases l.sign <;> simp only [↓reduceIte, Bool.false_eq_true, AlgExpr.numGates,
            AlgExpr.deg] <;> decide
        dsimp only [clTelExpr, AlgExpr.neg, AlgExpr.numGates, AlgExpr.deg]
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        exact ⟨by have := hsk.1; have := hlit.1; have := ih.1; omega,
          Nat.max_le.mpr ⟨by have := hsk.2; omega, by have := hlit.2; have := ih.2; omega⟩⟩
  have hcs : ∀ (cs : List (Clause v)) (j : Nat),
      (cnfTelExpr R v m j cs).numGates ≤ 64 * cnfSize cs * (v + 2) + 1 ∧
      (cnfTelExpr R v m j cs).deg ≤ 2 * cnfSize cs + 2 * v + 2 := by
    intro cs; induction cs with
    | nil =>
        intro _; dsimp only [cnfTelExpr, cnfSize, AlgExpr.numGates, AlgExpr.deg]
        exact ⟨Nat.le_add_left _ _, Nat.zero_le _⟩
    | cons c rest ih =>
        intro j
        have hcf : (AlgExpr.prod (c.map (litFalseEExpr R v m))).numGates ≤ 6 * c.length + 1 ∧
            (AlgExpr.prod (c.map (litFalseEExpr R v m))).deg ≤ c.length := by
          have hb := algExpr_prod_bounds (c.map (litFalseEExpr R v m)) 5 1 (fun E hE => by
            obtain ⟨l, _, rfl⟩ := List.mem_map.mp hE
            dsimp only [litFalseEExpr, AlgExpr.oneSub, AlgExpr.sub, AlgExpr.neg]
            cases l.sign <;> simp only [↓reduceIte, Bool.false_eq_true, AlgExpr.numGates,
              AlgExpr.deg] <;> decide)
          rw [List.length_map] at hb
          exact ⟨by have := hb.1; omega, by simpa only [Nat.mul_one] using hb.2⟩
        have htel := hclTel c
        have hyj : (if hj : j < m then AlgExpr.var (R := R) (K := (v + m + v) + v) ⟨v + j, by omega⟩
            else .const 0).numGates = 1 ∧
            (if hj : j < m then AlgExpr.var (R := R) (K := (v + m + v) + v) ⟨v + j, by omega⟩
            else .const 0).deg ≤ 1 := by
          by_cases hj : j < m <;> simp only [hj, ↓reduceDIte, AlgExpr.numGates, AlgExpr.deg,
            Nat.zero_le, Nat.le_refl, and_self]
        have hrec := ih (j + 1)
        dsimp only [cnfTelExpr, clauseCertExpr, cnfSize, AlgExpr.oneSub, AlgExpr.sub,
          AlgExpr.neg, AlgExpr.numGates, AlgExpr.deg]
        refine ⟨ips_vnp_step_arith c.length v (cnfSize rest) _ _ _ _ _
            hcf.1 htel.1 hlag_full.1 hyj.1 hrec.1, Nat.max_le.mpr ⟨?_, ?_⟩⟩
        · have h1 := hcf.2
          have hc_cert : max ((if hj : j < m then AlgExpr.var (R := R) (K := (v + m + v) + v)
                ⟨v + j, by omega⟩ else .const 0).deg + (lagrangeFullExpr R v m).deg)
              (clTelExpr R v m c).deg ≤ c.length + 2 * v + 1 :=
            Nat.max_le.mpr ⟨by have := hyj.2; have := hlag_full.2; omega, htel.2⟩
          omega
        · have h1 := hcf.2; have h2 := hrec.2; omega
  have hmain := hcs cnf 0
  dsimp only [ipsVNPSummandExpr]
  refine ⟨?_, hmain.2⟩
  calc (cnfTelExpr R v (cnfToPolySystem R cnf).length 0 cnf).numGates
      ≤ 64 * cnfSize cnf * (v + 2) + 1 := hmain.1
    _ ≤ 64 * cnfSize cnf * (v + 2) + (64 * v + 128) := by omega
    _ = 64 * (cnfSize cnf + 1) * (v + 2) := by ring

/-- **Grochow–Pitassi `VNP` Membership Theorem (`canonicalIPSVNPFamily_in_vnp`):**
For every explicit polynomial-size unsatisfiable CNF family `F` and every commutative ring `R`,
`canonicalIPSVNPFamily R F` belongs unconditionally to `InVNP R`. -/
theorem canonicalIPSVNPFamily_in_vnp (R : Type) [CommRing R] (F : ExplicitUnsatCNFFamily) :
    InVNP R (canonicalIPSVNPFamily R F) := by
  obtain ⟨cv, kv, hv⟩ := F.vars_poly
  obtain ⟨cc, kc, hc⟩ := F.cnf_poly
  have hnumVars_poly : IsPolyBounded (canonicalIPSVNPFamily R F).numVars := by
    refine ⟨2 * cv + cc, kv + kc + 1, fun n => ?_⟩
    dsimp only [canonicalIPSVNPFamily]
    have hax : (cnfToPolySystem R (F.cnf n)).length ≤ cnfSize (F.cnf n) := by
      unfold cnfToPolySystem; rw [List.length_map]; exact cnf_length_le_cnfSize (F.cnf n)
    have h1 := poly_mono_add (kv + kc + 1) F.numVars (hv n) (by omega)
    have h2 := poly_mono_add (kv + kc + 1) (fun n => cnfSize (F.cnf n)) (hc n) (by omega)
    have hr : (2 * cv + cc) * (n + 2) ^ (kv + kc + 1) =
        2 * (cv * (n + 2) ^ (kv + kc + 1)) + cc * (n + 2) ^ (kv + kc + 1) := by ring
    omega
  refine ⟨hnumVars_poly, F.numVars, (fun n => (ipsVNPSummandExpr R (F.cnf n)).toCircuit),
    64 * (cc + 1) * (cv + 2) + 1, kv + kc + 2,
    2 * cc + 2 * cv + 2, kv + kc + 1, F.vars_poly, ?_, ?_, ?_⟩
  · intro n
    dsimp only [canonicalIPSVNPFamily]
    have hsp := (ipsVNPSummandExpr R (F.cnf n)).toCircuit_spec
    have hb := ipsVNPSummandExpr_bounds R (F.cnf n)
    rw [hsp.1]
    let Z := n + 2
    have hZ1 : 1 ≤ Z := by dsimp [Z]; omega
    have hc1 : cnfSize (F.cnf n) + 1 ≤ (cc + 1) * Z ^ (kc + 1) := by
      have hZ_pow : 1 ≤ Z ^ (kc + 1) := Nat.one_le_pow _ Z hZ1
      have h0 := poly_mono_add (kc + 1) (fun n => cnfSize (F.cnf n)) (hc n) (Nat.le_succ kc)
      rw [Nat.add_mul, Nat.one_mul]; dsimp [Z] at *; omega
    have hv2 : F.numVars n + 2 ≤ (cv + 2) * Z ^ (kv + 1) := by
      have hZ_pow : 1 ≤ Z ^ (kv + 1) := Nat.one_le_pow _ Z hZ1
      have h0 := poly_mono_add (kv + 1) F.numVars (hv n) (Nat.le_succ kv)
      rw [Nat.add_mul]; dsimp [Z] at *; omega
    have hprod := Nat.mul_le_mul (Nat.mul_le_mul_left 64 hc1) hv2
    have hr : 64 * ((cc + 1) * Z ^ (kc + 1)) * ((cv + 2) * Z ^ (kv + 1)) =
        64 * (cc + 1) * (cv + 2) * Z ^ (kv + kc + 2) := by
      have hexp : kc + 1 + (kv + 1) = kv + kc + 2 := by omega
      rw [← hexp, Nat.pow_add]; ring
    rw [hr] at hprod
    have h1pow : 1 ≤ Z ^ (kv + kc + 2) := Nat.one_le_pow _ Z hZ1
    rw [Nat.add_mul, Nat.one_mul]; dsimp [Z] at *; omega
  · intro n
    dsimp only [canonicalIPSVNPFamily]
    have hsp := (ipsVNPSummandExpr R (F.cnf n)).toCircuit_spec
    have hb := ipsVNPSummandExpr_bounds R (F.cnf n)
    rw [hsp.2.1]
    have h1pow : 1 ≤ (n + 2) ^ (kv + kc + 1) := Nat.one_le_pow _ _ (by omega)
    have h1 := poly_mono_add (kv + kc + 1) (fun n => cnfSize (F.cnf n)) (hc n) (by omega)
    have h2 := poly_mono_add (kv + kc + 1) F.numVars (hv n) (by omega)
    have hr : (2 * cc + 2 * cv + 2) * (n + 2) ^ (kv + kc + 1) =
        2 * (cc * (n + 2) ^ (kv + kc + 1)) + 2 * (cv * (n + 2) ^ (kv + kc + 1)) +
        2 * (n + 2) ^ (kv + kc + 1) := by ring
    omega
  · intro S _ ι n xyz
    dsimp only [canonicalIPSVNPFamily]
    apply congrArg List.sum; apply List.map_congr_left; intro e _
    exact ((ipsVNPSummandExpr R (F.cnf n)).toCircuit_spec.2.2 ι (concatBoolWitness xyz e)).symm

/-- **Exact `IPS` Certificate Identities of `canonicalIPSVNPFamily`:**
Any circuit `C` computing `canonicalIPSVNPFamily R F` at index `n` automatically satisfies both
defining `IPSProof` polynomial identities (`zero_at_origin` and `one_at_axioms`), forming a valid
`IPSProof R (cnfToPolySystem R (F.cnf n))` with `cert = C`. -/
def ipsProofOfComputesCanonical (R : Type) [CommRing R] (F : ExplicitUnsatCNFFamily)
    (n : Nat) (C : AlgCircuit R ((canonicalIPSVNPFamily R F).numVars n))
    (hcomp : C.ComputesAt (canonicalIPSVNPFamily R F) n) :
    IPSProof R (cnfToPolySystem R (F.cnf n)) where
  cert := C
  zero_at_origin := fun {S} [CommRing S] ι x => by
    dsimp only [AlgCircuit.ComputesAt, canonicalIPSVNPFamily] at C hcomp
    unfold substZeroPlaceholders
    rw [C.evalHom_subst, hcomp]
    apply List.sum_eq_zero; intro u hu
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hu
    exact (cnfTelExpr_zero_and_axiom (F.cnf n) ι x e (F.cnf n) 0).1
  one_at_axioms := fun {S} [CommRing S] ι x => by
    dsimp only [AlgCircuit.ComputesAt, canonicalIPSVNPFamily] at C hcomp
    unfold substAxioms
    rw [C.evalHom_subst, hcomp]
    dsimp only [ipsVNPSummandExpr]
    have heach : ((allAssignments (F.numVars n)).map fun e =>
        (cnfTelExpr R (F.numVars n) (cnfToPolySystem R (F.cnf n)).length 0 (F.cnf n)).evalHom ι
          (concatBoolWitness
            (fun v => (ipsAxiomSub R (cnfToPolySystem R (F.cnf n)) v).evalHom ι x) e)) =
        ((allAssignments (F.numVars n)).map fun e =>
          ((List.finRange (F.numVars n)).map fun i => if e i then x i else 1 - x i).prod) := by
      apply List.map_congr_left; intro e _
      exact (cnfTelExpr_zero_and_axiom (F.cnf n) ι x e (F.cnf n) 0).2
        (fun k hk => ⟨by simpa only [Nat.zero_add] using hk, by simp only [Nat.zero_add]⟩)
        (F.unsat n e)
    rw [heach, sum_allAssignments_prod (F.numVars n) (fun i b => if b then x i else 1 - x i)]
    have h1 : ((List.finRange (F.numVars n)).map fun i =>
        (if false = true then x i else 1 - x i) + (if true = true then x i else 1 - x i)) =
        List.replicate (F.numVars n) (1 : S) := by
      apply List.ext_getElem
        (by simp only [List.length_map, List.length_finRange, List.length_replicate])
      intro k _ _
      simp only [List.getElem_map, Bool.false_eq_true, ↓reduceIte, sub_add_cancel,
        List.getElem_replicate]
    rw [h1, List.prod_replicate, one_pow]

/-- Superpolynomial lower-bound predicate for unrestricted `IPS` over `R` on `F`. -/
def RequiresSuperpolyIPS (R : Type) [CommRing R] (F : ExplicitUnsatCNFFamily) : Prop :=
  ∀ cs ks : Nat, ∃ n : Nat,
    ∀ π : IPSProof R (cnfToPolySystem R (F.cnf n)), cs * (n + 2) ^ ks < π.size

/-- Superpolynomial lower-bound predicate for polynomial-formal-degree `IPS` over `R` on `F`. -/
def RequiresSuperpolyPolyDegIPS (R : Type) [CommRing R] (F : ExplicitUnsatCNFFamily) : Prop :=
  ∀ cs ks cd kd : Nat, ∃ n : Nat,
    ∀ π : IPSProof R (cnfToPolySystem R (F.cnf n)),
      π.formalDegree ≤ cd * (n + 2) ^ kd → cs * (n + 2) ^ ks < π.size

/-- **Grochow–Pitassi (2018, Theorem 3.1) Conditional Lower-Bound Bridge (Unrestricted `IPS`):**
If **any** explicit polynomial-size unsatisfiable CNF family `F` requires superpolynomial-size `IPS`
refutations over `R`, then `canonicalIPSVNPFamily R F` separates `InVNP R` from `InAlgPolySize R`
(and hence implies `VPNeVNP R`, i.e., $\mathsf{VP} \ne \mathsf{VNP}$). -/
theorem grochow_pitassi_ips_lb_implies_vp_ne_vnp (R : Type) [CommRing R]
    (F : ExplicitUnsatCNFFamily) (hlb : RequiresSuperpolyIPS R F) :
    VNPNotInAlgPolySize R ∧ VPNeVNP R := by
  have hvnp : VNPNotInAlgPolySize R := by
    refine ⟨canonicalIPSVNPFamily R F, canonicalIPSVNPFamily_in_vnp R F, ?_⟩
    rintro ⟨_, C, cs, ks, hsize, hcomp⟩
    obtain ⟨n, hn⟩ := hlb cs ks
    have hlt := hn (ipsProofOfComputesCanonical R F n (C n) (hcomp n))
    have hle := hsize n
    dsimp only [IPSProof.size, ipsProofOfComputesCanonical] at hlt
    dsimp only [canonicalIPSVNPFamily] at C hle
    omega
  exact ⟨hvnp, vnpNotInAlgPolySize_imp_vpNeVNP hvnp⟩

/-- **Grochow–Pitassi (2018) Polynomial-Degree `IPS` → `VP ≠ VNP` Bridge:**
Even superpolynomial size lower bounds restricted to polynomial-formal-degree `IPS` refutations of
any `F : ExplicitUnsatCNFFamily` unconditionally imply `VPNeVNP R` ($\mathsf{VP} \ne \mathsf{VNP}$). -/
theorem grochow_pitassi_polyDeg_ips_lb_implies_vp_ne_vnp (R : Type) [CommRing R]
    (F : ExplicitUnsatCNFFamily) (hlb : RequiresSuperpolyPolyDegIPS R F) :
    VPNeVNP R := by
  refine ⟨canonicalIPSVNPFamily R F, canonicalIPSVNPFamily_in_vnp R F, ?_⟩
  rintro ⟨_, C, cs, ks, cd, kd, hsize, hdeg, hcomp⟩
  obtain ⟨n, hn⟩ := hlb cs ks cd kd
  have hdeg_n : (ipsProofOfComputesCanonical R F n (C n) (hcomp n)).formalDegree ≤
      cd * (n + 2) ^ kd := by
    dsimp only [IPSProof.formalDegree, ipsProofOfComputesCanonical]
    exact hdeg n
  have hlt := hn (ipsProofOfComputesCanonical R F n (C n) (hcomp n)) hdeg_n
  have hle := hsize n
  dsimp only [IPSProof.size, ipsProofOfComputesCanonical] at hlt
  dsimp only [canonicalIPSVNPFamily] at C hle
  omega

/-! ### Part 2D: Deterministic PIT Oracle, Arithmetization of `Formula`, & `OptimalProofSystems` Bridge -/

/-- Exact Polynomial Identity Testing (PIT) oracle over commutative ring `R`: decides formal
polynomial zero (`AlgCircuit.IsZeroPoly`) across all variable counts. -/
structure PITOracle (R : Type) [CommRing R] where
  isZero : ∀ {n : Nat}, AlgCircuit R n → Bool
  spec : ∀ {n : Nat} (C : AlgCircuit R n), isZero C = true ↔ C.IsZeroPoly

private def formulaFalseExpr (R : Type) [CommRing R] {n : Nat} : Formula n → AlgExpr R n
  | .var v => (AlgExpr.var v).oneSub
  | .falsum => .const 1
  | .neg g => (formulaFalseExpr R g).oneSub
  | .conj g₁ g₂ =>
      let f₁ := formulaFalseExpr R g₁
      let f₂ := formulaFalseExpr R g₂
      (AlgExpr.mul f₁.oneSub f₂.oneSub).oneSub

/-- Arithmetize any propositional `Formula n` into a polynomial-size `AlgCircuit R n` computing its
Boolean falsity indicator (`0` when `f.eval a = true`, `1` when `f.eval a = false`). -/
def formulaToFalseCircuit (R : Type) [CommRing R] {n : Nat} (f : Formula n) : AlgCircuit R n :=
  (formulaFalseExpr R f).toCircuit

/-- On `{0, 1}^n`, `formulaToFalseCircuit R f` evaluates to `0` if `f.eval a = true` and `1` otherwise. -/
theorem formulaToFalseCircuit_eval_bool (R : Type) [CommRing R] {n : Nat}
    (f : Formula n) (a : Assignment n) :
    (formulaToFalseCircuit R f).eval (boolAssignToRing R a) = if f.eval a then 0 else 1 := by
  unfold formulaToFalseCircuit AlgCircuit.eval
  rw [(formulaFalseExpr R f).toCircuit_spec.2.2]
  induction f with
  | var v =>
      dsimp only [formulaFalseExpr]
      rw [evalHom_algExpr_oneSub, Formula.eval]
      dsimp only [AlgExpr.evalHom, boolAssignToRing]
      cases a v <;> simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, sub_self]
  | falsum => simp only [formulaFalseExpr, AlgExpr.evalHom, map_one, Formula.eval,
      Bool.false_eq_true, ↓reduceIte]
  | neg g ih =>
      dsimp only [formulaFalseExpr]
      rw [evalHom_algExpr_oneSub, ih, Formula.eval]
      cases g.eval a <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        Bool.not_true, sub_zero, sub_self]
  | conj g₁ g₂ ih₁ ih₂ =>
      dsimp only [formulaFalseExpr]
      rw [evalHom_algExpr_oneSub]
      dsimp only [AlgExpr.evalHom]
      rw [evalHom_algExpr_oneSub, evalHom_algExpr_oneSub, ih₁, ih₂, Formula.eval]
      cases g₁.eval a <;> cases g₂.eval a <;> simp only [Bool.false_eq_true, ↓reduceIte,
        Bool.and_false, Bool.false_and, Bool.true_and, sub_zero, sub_self, mul_zero, mul_one]

/-- **PIT Decision Procedure for `IPS` Validity (`pitChecksIPS`):**
Given a `PITOracle R`, two single calls to `pit.isZero` decide exact `IPSProof` validity of any
candidate certificate circuit `cert` for `axioms`. -/
def pitChecksIPS {R : Type} [CommRing R] {n : Nat} (pit : PITOracle R)
    (axioms : List (AlgCircuit R n)) (cert : AlgCircuit R (n + axioms.length + n)) : Bool :=
  let zeroCheck := substZeroPlaceholders cert
  let axSub := substAxioms axioms cert
  let oneDiff : AlgCircuit R n :=
    { gates := axSub.gates ++ [.const (-1), .add axSub.out axSub.gates.length]
      out := axSub.gates.length + 1 }
  pit.isZero zeroCheck && (decide (axSub.out < axSub.gates.length) && pit.isZero oneDiff)

private theorem evalAlgGates_len {R S : Type} [Zero S] [Add S] [Mul S] {n : Nat}
    (constMap : R → S) (varMap : Fin n → S) :
    ∀ (vals : List S) (gs : List (AlgGate R n)),
      (evalAlgGates constMap varMap vals gs).length = vals.length + gs.length
  | vals, [] => by simp [evalAlgGates]
  | vals, g :: gs => by
      rw [evalAlgGates, evalAlgGates_len constMap varMap _ gs, List.length_append,
        List.length_singleton, List.length_cons]
      omega

private theorem evalAlgGates_app {R S : Type} [Zero S] [Add S] [Mul S] {n : Nat}
    (constMap : R → S) (varMap : Fin n → S) :
    ∀ (vals : List S) (gs₁ gs₂ : List (AlgGate R n)),
      evalAlgGates constMap varMap vals (gs₁ ++ gs₂) =
        evalAlgGates constMap varMap (evalAlgGates constMap varMap vals gs₁) gs₂
  | vals, [], gs₂ => rfl
  | vals, g :: gs₁, gs₂ => by
      rw [List.cons_append, evalAlgGates, evalAlgGates, evalAlgGates_app constMap varMap _ gs₁ gs₂]

/-- **Soundness of `pitChecksIPS` Wired to `OptimalProofSystems.unSatWord`:**
Over any nontrivial commutative ring `R`, if `pitChecksIPS pit [formulaToFalseCircuit R f] cert`
accepts, then `unSatWord (encodeFormula f) = true`. -/
theorem pitChecksIPS_sound_unSatWord {R : Type} [CommRing R] [Nontrivial R]
    (pit : PITOracle R) {n : Nat} (f : Formula n)
    (cert : AlgCircuit R (n + [formulaToFalseCircuit R f].length + n))
    (hacc : pitChecksIPS pit [formulaToFalseCircuit R f] cert = true) :
    unSatWord (encodeFormula f) = true := by
  dsimp only [pitChecksIPS] at hacc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hacc
  obtain ⟨hz_b, hout_lt, hone_b⟩ := hacc
  have hz : (substZeroPlaceholders cert).IsZeroPoly := (pit.spec _).mp hz_b
  let axSub := substAxioms [formulaToFalseCircuit R f] cert
  let oneDiff : AlgCircuit R n :=
    { gates := axSub.gates ++ [.const (-1), .add axSub.out axSub.gates.length]
      out := axSub.gates.length + 1 }
  have hone_diff : oneDiff.IsZeroPoly := (pit.spec _).mp hone_b
  have hone : axSub.IsOnePoly := fun {S} [CommRing S] ι x => by
    have hd := hone_diff ι x
    unfold AlgCircuit.evalHom at hd ⊢
    dsimp only [oneDiff] at hd
    rw [evalAlgGates_app] at hd
    let vals := evalAlgGates ι x [] axSub.gates
    have hv_len : vals.length = axSub.gates.length := by
      dsimp only [vals]; rw [evalAlgGates_len, List.length_nil, Nat.zero_add]
    have hlt_v : axSub.out < vals.length := hv_len ▸ hout_lt
    dsimp only [evalAlgGates, evalAlgGate] at hd
    have hg1 : (vals ++ [ι (-1)]).getD axSub.out 0 = vals.getD axSub.out 0 :=
      list_getD_append_left hlt_v
    have hg2 : (vals ++ [ι (-1)]).getD axSub.gates.length 0 = -1 := by
      rw [← hv_len, list_getD_append_singleton_self, map_neg, map_one]
    have hg_out : ((vals ++ [ι (-1)]) ++
        [(vals ++ [ι (-1)]).getD axSub.out 0 +
          (vals ++ [ι (-1)]).getD axSub.gates.length 0]).getD (axSub.gates.length + 1) 0 =
        vals.getD axSub.out 0 + -1 := by
      have hl2 : (vals ++ [ι (-1)]).length = axSub.gates.length + 1 := by
        rw [List.length_append, List.length_singleton, hv_len]
      rw [← hl2, list_getD_append_singleton_self, hg1, hg2]
    change _ = (0 : S) at hd
    rw [hg_out] at hd
    calc vals.getD axSub.out 0 = (vals.getD axSub.out 0 + -1) + 1 := by ring
      _ = 0 + 1 := by rw [hd]
      _ = 1 := zero_add 1
  let π : IPSProof R [formulaToFalseCircuit R f] := ⟨cert, hz, hone⟩
  have hunsat : ∀ a : Assignment n, f.eval a = false := by
    intro a
    cases ha : f.eval a with
    | false => rfl
    | true =>
        exfalso
        refine ips_sound π a (fun F hF => ?_)
        rw [List.mem_singleton] at hF; subst hF
        rw [formulaToFalseCircuit_eval_bool, ha]; rfl
  have hsat : sat f = false := by
    cases hs : sat f with
    | false => rfl
    | true =>
        obtain ⟨a, ha⟩ := (sat_iff_satisfiable f).mp hs
        exact absurd (ha.symm.trans (hunsat a)) (by decide)
  have hdec := PigeonholeTreeResolution.decodeFormula_encodeFormula_cf f
  simp only [unSatWord, satWord, hdec, Option.isSome_some, Bool.true_and, hsat]
  rfl

/-- **Cook–Reckhow & Krajíček–Pudlák Optimality Bridge (`ips_cookReckhow_optimality_bridge`):**
Connects `CookReckhowSystem` / `CookReckhowVerifier` (`OptimalProofSystems`) to `unSatWord`:
if any `CookReckhowSystem` (such as an `IPS` verifier realized via a deterministic polynomial-time
PIT machine) has polynomially bounded proofs (`PolyBoundedFor`), then `InNP unSatWord` holds, and
any Krajíček–Pudlák optimal verifier `U` (`IsOptimalProofSystem U`, including any `p`-optimal `U`)
automatically admits polynomially bounded proofs (`PolyBoundedProofs U`). -/
theorem ips_cookReckhow_optimality_bridge :
    ((∃ S : CookReckhowSystem, PolyBoundedFor S) ↔ InNP unSatWord) ∧
    (∀ U : CookReckhowVerifier, IsOptimalProofSystem U →
      (∃ S : CookReckhowSystem, PolyBoundedFor S) → PolyBoundedProofs U) := by
  refine ⟨inNP_unSatWord_iff_polyBounded_proofSystem.symm, fun U hU hS => ?_⟩
  have hco : InNP coSatWord :=
    inNP_unSatWord_iff_inNP_coSatWord.mp (inNP_unSatWord_iff_polyBounded_proofSystem.mpr hS)
  exact optimal_proofSystem_witnesses_coNP_Q4 U hU
    (inNP_coSatWord_iff_exists_polyBounded_verifier.mp hco)

/-! ## Section 3: Algebraic × Propositional Proof-Complexity Hierarchy Synthesis -/

/-- **Algebraic × Propositional Proof-Complexity Hierarchy Synthesis (`ips_hierarchy_synthesis`):**
Unifies all flagship results of the Grochow–Pitassi Ideal Proof System mechanization:
1. Unconditional `IPS` soundness (`ips_cnf_sound`),
2. Polynomial-size `IPS` simulation of Hilbert Nullstellensatz (`ips_p_simulates_ns`) and `𝔽₂`-PC
   (`ips_p_simulates_f2pc`),
3. Polynomial-size `IPS` & `IPS_LIN` simulation of Extended Frege (`ips_p_simulates_ef`), Hilbert
   `FregeProof` (`ips_p_simulates_frege`), and Gentzen `PK` (`ips_p_simulates_pkFrege`),
4. Explicit `O(n^3)`-gate `IPS Rat` refutations of `PHP_n` (`ips_proves_php_poly_size`) and
   unconditional strict `p`-dominance over `treeResSystem`, `dagResSystem` (`ZMod 2`), and
   `ac0PKFregeSystem d` (`Rat`, for all depths `d`),
5. Valiant's `VP ⊆ VNP` (`inVP_subset_inVNP`) and Ryser's `permanent_in_vnp`,
6. Grochow–Pitassi conditional lower-bound bridge: superpolynomial `IPS` (or polynomial-degree `IPS`)
   lower bounds on any explicit polynomial-size `UNSAT` CNF family imply `VP ≠ VNP` (`VPNeVNP`),
7. PIT soundness (`pitChecksIPS_sound_unSatWord`) and Cook–Reckhow / Krajíček–Pudlák optimality
   bridge (`ips_cookReckhow_optimality_bridge`). -/
theorem ips_hierarchy_synthesis :
    (∀ (R : Type) [CommRing R] [Nontrivial R],
      PSimulates (ipsCNFSystem R) efSymbolSystem ∧
      PSimulates (ipsCNFSystem R) fregeSymbolSystem ∧
      PSimulates (ipsCNFSystem R) pkFregeSystem) ∧
    (∀ n : Nat, ∃ π : IPSProof Rat (cnfToPolySystem Rat (phpCNF n)),
      π.size ≤ 49 * (n + 2) ^ 3) ∧
    (PSimulates (ipsCNFSystem Rat) treeResSystem ∧
      ¬ PSimulates treeResSystem (ipsCNFSystem Rat)) ∧
    (PSimulates (ipsCNFSystem (ZMod 2)) dagResSystem ∧
      ¬ PSimulates dagResSystem (ipsCNFSystem (ZMod 2))) ∧
    (∀ d : Nat, PSimulates (ipsCNFSystem Rat) (ac0PKFregeSystem d) ∧
      ¬ PSimulates (ac0PKFregeSystem d) (ipsCNFSystem Rat)) ∧
    (∀ (R : Type) [CommRing R], InVNP R (permanentFamily R)) ∧
    (∀ (R : Type) [CommRing R] (F : ExplicitUnsatCNFFamily),
      (RequiresSuperpolyIPS R F → VNPNotInAlgPolySize R ∧ VPNeVNP R) ∧
      (RequiresSuperpolyPolyDegIPS R F → VPNeVNP R)) ∧
    ((∃ S : CookReckhowSystem, PolyBoundedFor S) ↔ InNP unSatWord) :=
  ⟨fun R _ _ =>
    ⟨(ips_p_simulates_ef R).1, (ips_p_simulates_frege R).1, (ips_p_simulates_pkFrege R).1⟩,
   ips_proves_php_poly_size,
   ips_strictly_stronger_than_treeRes_rat.1,
   ips_strictly_stronger_than_dagRes_zmod2.1,
   fun d => (ips_strictly_stronger_than_ac0Frege_rat d).1,
   fun R _ => permanent_in_vnp R,
   fun R _ F =>
    ⟨grochow_pitassi_ips_lb_implies_vp_ne_vnp R F,
     grochow_pitassi_polyDeg_ips_lb_implies_vp_ne_vnp R F⟩,
   ips_cookReckhow_optimality_bridge.1⟩

end PNP.IdealProofSystem
