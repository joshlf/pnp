/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.IdealProofSystemCore
import PNP.PolynomialCalculusPHPCore
import PNP.ROABPAndEvalDimensionCore

/-!
# Functional Lower Bound Method & Rank Transfer for Restricted Linear `IPS`

This module formalizes **Restricted Linear Ideal Proof Systems** (`ROABP-IPS_LIN`, both
fixed-order and per-multiplier-order variants, and depth-3 `ΣΠΣ-IPS_LIN`, both bounded-product-
degree and unbounded-degree multilinear variants) atop `PNP.IdealProofSystemCore`, and proves the
**FSTW Functional Lower Bound Method** (Forbes–Shpilka–Tzameret–Wigderson, *CCC 2016* / *ToC*
2021, `ECCC TR16-098`) transferring evaluation-dimension matrix rank lower bounds from Boolean
functional inverses `1 / f(x)` directly to proof size:

1. **Restricted Linear-`IPS` Proof Systems & Simulations (`Section 1`):**
   - Defines `FixedOrderROABPIPSProof` (single shared variable ordering across all multipliers),
     `ROABPIPSProof` (per-multiplier variable ordering), and `CircuitProofSystem` /
     `CNFProofSystem` wrappers (`fixedOrderROABPIPSCNFSystem`, `roabpIPSLinCNFSystem`,
     `fixedOrderROABPIPSCircuitSystem`, `roabpIPSLinCircuitSystem`, `nsCircuitSystem`,
     `linearIPSCircuitSystem`).
   - Compiles every `ROABP-IPS_LIN` refutation into an explicit `LinearIPSProof` of linear gate
     size, proving `PSimulates (linearIPSCNFSystem R) (roabpIPSLinCNFSystem R)`,
     `PSimulates (ipsCNFSystem R) (roabpIPSLinCNFSystem R)`, and `PSimulatesCircuit` counterparts.
   - Embeds every Hilbert Nullstellensatz refutation (`NSProof`) into `FixedOrderROABPIPSProof`
     via `sparsePolyToROABP` under **any** ordering `σ`, proving
     `fixedOrder_roabp_ips_lin_p_simulates_ns` and `roabp_ips_lin_p_simulates_ns`.

2. **Depth-3 `ΣΠΣ-IPS_LIN` & Multilinear `ΣΠΣ` Circuits (`Section 2`):**
   - Equips `Depth3SPS F n` (`PNP.AlgebraicNaturalProofsCore`) with universal ring evaluation
     (`evalHomDepth3SPS`), formal `eval₂Hom_depth3SPS_toMvPoly`, linear-size DAG compilation
     `depth3SPSToAlgCircuit`, syntactic `fullSizeDepth3SPS`, multilinear factor-disjointness
     (`IsMultilinearDepth3SPS`), and Boolean-compatible variable restriction (`restrictDepth3SPS`).
   - Defines `Depth3SPSIPSProof`, `depth3SPSIPSLinCNFSystem`, `spsIPSLinCircuitSystem`,
     `depth3SPSIPSLinCircuitSystem`, and `multilinearSPSIPSLinCircuitSystem`, proving compilation to
     `LinearIPSProof` (`ips_lin_p_simulates_sps_ips_lin`).

3. **Hadamard Rank Closure & `ΣΠΣ` Evaluation-Dimension Bounds (`Section 3`):**
   - Proves constructive `HasFactorRank` closure under zero, addition, scalar multiplication, and
     entrywise Hadamard product (`hasFactorRank_hadamard`).
   - Classifies each `LinearForm` relative to `(σ, t)` into left-only (rank `≤ 1`), right-only
     (rank `≤ 1`), or mixed (rank `≤ 2`), proving both the bounded-product-degree bound
     `depth3SPS_evalMatrix_rank_le` (`≤ C.size * 2 ^ d`) and the unbounded-degree multilinear
     bound `multilinearSPS_evalMatrix_rank_le` (`≤ ∑ G ∈ C.gates, 2 ^ mixedFactorCount σ t G`).

4. **FSTW Functional Lower Bound Method (`Section 4`):**
   - Constructs canonical Boolean functional-inverse interpolation `invBoolPoly f` agreeing with
     `(f.eval (boolVec a))⁻¹` everywhere on `{0, 1}^n` whenever `f` is Boolean-nonvanishing.
   - Proves **FSTW Rank Transfer** (`fstw_roabp_ips_evalMatrix_rank_le`,
     `fstw_roabp_ips_restrict_evalMatrix_rank_le`, `fstw_depth3_ips_restrict_evalMatrix_rank_le`,
     `fstw_multilinear_ips_restrict_evalMatrix_rank_le`): any restricted `IPS_LIN` refutation of a
     single Boolean-nonvanishing axiom `[f]` yields an upper bound on `evalMatrix` rank of the
     restricted functional inverse `invBoolPoly g`.

## Literature Context & Related Formalizations
Follows Forbes–Shpilka–Tzameret–Wigderson (*CCC 2016* / *Theory of Computing* 17(10):1–88, 2021,
`ECCC TR16-098`), building on Grochow–Pitassi (*J. ACM* 65(6), 2018), Nisan (*STOC 1991*), and
Raz–Yehudayoff (*Computational Complexity* 2009) multilinear depth-3 rank bounds, atop
`PNP.IdealProofSystemCore`, `PNP.PolynomialCalculusPHPCore`, `PNP.ROABPAndEvalDimensionCore`,
and `PNP.AlgebraicNaturalProofsCore` (with algebraic circuit context from Limaye–Srinivasan–
Tavenas, *FOCS 2021*, and `cslib-frontier` `Computability/Circuit/Arithmetic/ROABP*`).
-/

namespace PNP.FunctionalLowerBoundMethodIPS

open scoped BigOperators
open Matrix
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP
open PNP.IdealProofSystem
open PNP.AlgebraicNaturalProofsCore
open PNP.PolynomialCalculusPHP
open PNP.ROABPAndEvalDimension

/-! ## Section 1: Circuit Proof Systems, `ROABP-IPS_LIN`, & `NS` Simulation -/

/-- **Algebraic Circuit Proof System (`CircuitProofSystem R`):**
General refutational proof system over `R` operating on arbitrary finite lists of algebraic circuit
axioms `axioms : List (AlgCircuit R n)` with sound Boolean-cube refutation semantics. -/
structure CircuitProofSystem (R : Type) [CommRing R] where
  Proof : ∀ {n : Nat}, List (AlgCircuit R n) → Type
  size : ∀ {n : Nat} {axioms : List (AlgCircuit R n)}, Proof axioms → Nat
  sound : ∀ {n : Nat} {axioms : List (AlgCircuit R n)} (_π : Proof axioms)
    (x : Fin n → R), (∀ v : Fin n, x v ^ 2 - x v = 0) →
      ∃ j : Fin axioms.length, (axioms[j.val]'j.isLt).eval x ≠ 0

/-- Polynomial simulation (`S ≥_p T`) between two `CircuitProofSystem R` instances over all
variable counts `n` and axiom systems `axioms : List (AlgCircuit R n)`. -/
def PSimulatesCircuit {R : Type} [CommRing R] (S T : CircuitProofSystem R) : Prop :=
  ∃ c k : Nat, ∀ {n : Nat} {axioms : List (AlgCircuit R n)} (π : T.Proof axioms),
    ∃ π' : S.Proof axioms,
      S.size π' ≤ c * (T.size π + (axioms.map AlgCircuit.size).sum + n + 2) ^ k

/-- Strict polynomial dominance (`T ⊊_p S`) between two `CircuitProofSystem R` instances: `S`
polynomially simulates `T`, whereas `T` does not polynomially simulate `S`. -/
def StrictlyPDominatesCircuit {R : Type} [CommRing R] (S T : CircuitProofSystem R) : Prop :=
  PSimulatesCircuit S T ∧ ¬ PSimulatesCircuit T S

/-- Transitivity of `PSimulatesCircuit`. -/
theorem pSimulatesCircuit_trans {R : Type} [CommRing R] {S₁ S₂ S₃ : CircuitProofSystem R}
    (h12 : PSimulatesCircuit S₁ S₂) (h23 : PSimulatesCircuit S₂ S₃) :
    PSimulatesCircuit S₁ S₃ := by
  rcases h12 with ⟨c₁, k₁, h₁⟩
  rcases h23 with ⟨c₂, k₂, h₂⟩
  refine ⟨c₁ * (c₂ + 1) ^ k₁, (k₂ + 1) * k₁, fun {n axioms} π => ?_⟩
  rcases h₂ π with ⟨p2, hp2⟩
  rcases h₁ p2 with ⟨p1, hp1⟩
  refine ⟨p1, ?_⟩
  let B : Nat := S₃.size π + (axioms.map AlgCircuit.size).sum + n + 2
  have hB1 : 1 ≤ B := by dsimp only [B]; omega
  have hpow_le : ∀ a b : Nat, a ≤ b → a ^ k₁ ≤ b ^ k₁ := fun a b hab => Nat.pow_le_pow_left hab k₁
  have hp2' : S₂.size p2 ≤ c₂ * B ^ k₂ := hp2
  have hinner : S₂.size p2 + (axioms.map AlgCircuit.size).sum + n + 2 ≤ (c₂ + 1) * B ^ (k₂ + 1) := by
    have hZ : (axioms.map AlgCircuit.size).sum + n + 2 ≤ B := by dsimp only [B]; omega
    have hadd : S₂.size p2 + ((axioms.map AlgCircuit.size).sum + n + 2) ≤ c₂ * B ^ k₂ + B :=
      Nat.add_le_add hp2' hZ
    calc S₂.size p2 + (axioms.map AlgCircuit.size).sum + n + 2
        = S₂.size p2 + ((axioms.map AlgCircuit.size).sum + n + 2) := by omega
      _ ≤ c₂ * B ^ k₂ + B := hadd
      _ ≤ c₂ * B ^ (k₂ + 1) + B ^ (k₂ + 1) := by
          have hk : B ^ k₂ ≤ B ^ (k₂ + 1) := Nat.pow_le_pow_right hB1 (Nat.le_succ k₂)
          have h1k : B ≤ B ^ (k₂ + 1) := by
            calc B = B ^ 1 := (pow_one B).symm
              _ ≤ B ^ (k₂ + 1) := Nat.pow_le_pow_right hB1 (by omega)
          exact Nat.add_le_add (Nat.mul_le_mul_left c₂ hk) h1k
      _ = (c₂ + 1) * B ^ (k₂ + 1) := by ring
  calc S₁.size p1
      ≤ c₁ * (S₂.size p2 + (axioms.map AlgCircuit.size).sum + n + 2) ^ k₁ := hp1
    _ ≤ c₁ * ((c₂ + 1) * B ^ (k₂ + 1)) ^ k₁ := Nat.mul_le_mul_left c₁ (hpow_le _ _ hinner)
    _ = c₁ * (c₂ + 1) ^ k₁ * B ^ ((k₂ + 1) * k₁) := by rw [mul_pow, ← pow_mul]; ring

private theorem pSimulates_trans {S₁ S₂ S₃ : CNFProofSystem}
    (h12 : PSimulates S₁ S₂) (h23 : PSimulates S₂ S₃) : PSimulates S₁ S₃ := by
  rcases h12 with ⟨c₁, k₁, h₁⟩
  rcases h23 with ⟨c₂, k₂, h₂⟩
  refine ⟨c₁ * (c₂ + 1) ^ k₁, (k₂ + 1) * k₁, fun {n cnf} π => ?_⟩
  rcases h₂ π with ⟨p2, hp2⟩
  rcases h₁ p2 with ⟨p1, hp1⟩
  refine ⟨p1, ?_⟩
  let B : Nat := S₃.size π + cnfSize cnf + n + 2
  have hB1 : 1 ≤ B := by dsimp only [B]; omega
  have hpow_le : ∀ a b : Nat, a ≤ b → a ^ k₁ ≤ b ^ k₁ := fun a b hab => Nat.pow_le_pow_left hab k₁
  have hp2' : S₂.size p2 ≤ c₂ * B ^ k₂ := hp2
  have hinner : S₂.size p2 + cnfSize cnf + n + 2 ≤ (c₂ + 1) * B ^ (k₂ + 1) := by
    have hZ : cnfSize cnf + n + 2 ≤ B := by dsimp only [B]; omega
    have hadd : S₂.size p2 + (cnfSize cnf + n + 2) ≤ c₂ * B ^ k₂ + B := Nat.add_le_add hp2' hZ
    calc S₂.size p2 + cnfSize cnf + n + 2
        = S₂.size p2 + (cnfSize cnf + n + 2) := by omega
      _ ≤ c₂ * B ^ k₂ + B := hadd
      _ ≤ c₂ * B ^ (k₂ + 1) + B ^ (k₂ + 1) := by
          have hk : B ^ k₂ ≤ B ^ (k₂ + 1) := Nat.pow_le_pow_right hB1 (Nat.le_succ k₂)
          have h1k : B ≤ B ^ (k₂ + 1) := by
            calc B = B ^ 1 := (pow_one B).symm
              _ ≤ B ^ (k₂ + 1) := Nat.pow_le_pow_right hB1 (by omega)
          exact Nat.add_le_add (Nat.mul_le_mul_left c₂ hk) h1k
      _ = (c₂ + 1) * B ^ (k₂ + 1) := by ring
  calc S₁.size p1
      ≤ c₁ * (S₂.size p2 + cnfSize cnf + n + 2) ^ k₁ := hp1
    _ ≤ c₁ * ((c₂ + 1) * B ^ (k₂ + 1)) ^ k₁ := Nat.mul_le_mul_left c₁ (hpow_le _ _ hinner)
    _ = c₁ * (c₂ + 1) ^ k₁ * B ^ ((k₂ + 1) * k₁) := by rw [mul_pow, ← pow_mul]; ring

private theorem cnfToPolySystem_length_le_cnfSize (R : Type) [CommRing R] {n : Nat}
    (cnf : CNF n) : (cnfToPolySystem R cnf).length ≤ cnfSize cnf := by
  unfold cnfToPolySystem
  rw [List.length_map]
  induction cnf with
  | nil => simp [cnfSize]
  | cons c cs ih => simp only [cnfSize, List.length_cons]; omega

private theorem list_length_le_sum_algCircuit_size {R : Type} {n : Nat}
    (axioms : List (AlgCircuit R n)) : axioms.length ≤ (axioms.map AlgCircuit.size).sum := by
  induction axioms with
  | nil => simp
  | cons C cs ih =>
      have hC := AlgCircuit.one_le_size C
      change cs.length + 1 ≤ C.size + (cs.map AlgCircuit.size).sum
      omega

/-- Wait-free `FixedOrderROABPIPSProof`: `ROABP-IPS_LIN` refutation where **all** axiom and Boolean
multipliers share a single global variable ordering `order : VarOrder n`. -/
structure FixedOrderROABPIPSProof (R : Type) [CommRing R] {n : Nat}
    (axioms : List (AlgCircuit R n)) where
  order : VarOrder n
  axMultWidths : Fin axioms.length → Nat
  axMults : ∀ j : Fin axioms.length, ROABP R n (axMultWidths j)
  axOrder : ∀ j : Fin axioms.length, (axMults j).order = order
  boolMultWidths : Fin n → Nat
  boolMults : ∀ i : Fin n, ROABP R n (boolMultWidths i)
  boolOrder : ∀ i : Fin n, (boolMults i).order = order
  sum_eq_one : ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
    ((List.finRange axioms.length).map fun j =>
      (axMults j).evalHom ι x * (axioms[j.val]'j.isLt).evalHom ι x).sum +
    ((List.finRange n).map fun i =>
      (boolMults i).evalHom ι x * (x i ^ 2 - x i)).sum = 1

/-- Syntactic size of a `FixedOrderROABPIPSProof`. -/
def FixedOrderROABPIPSProof.size {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)} (π : FixedOrderROABPIPSProof R axioms) : Nat :=
  ((List.finRange axioms.length).map fun j => (π.axMults j).size).sum +
  ((List.finRange n).map fun i => (π.boolMults i).size).sum +
  axioms.length + n + 1

/-- **Per-Multiplier-Order `ROABP-IPS_LIN` Refutation (`ROABPIPSProof R axioms`):**
Each axiom multiplier `axMults j` and Boolean multiplier `boolMults i` is an explicit `ROABP`
in its own variable ordering. For single-axiom systems (`axioms = [f]`), its primary multiplier
has a single concrete `order := (π.axMults ⟨0, _⟩).order`. -/
structure ROABPIPSProof (R : Type) [CommRing R] {n : Nat}
    (axioms : List (AlgCircuit R n)) where
  axMultWidths : Fin axioms.length → Nat
  axMults : ∀ j : Fin axioms.length, ROABP R n (axMultWidths j)
  boolMultWidths : Fin n → Nat
  boolMults : ∀ i : Fin n, ROABP R n (boolMultWidths i)
  sum_eq_one : ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
    ((List.finRange axioms.length).map fun j =>
      (axMults j).evalHom ι x * (axioms[j.val]'j.isLt).evalHom ι x).sum +
    ((List.finRange n).map fun i =>
      (boolMults i).evalHom ι x * (x i ^ 2 - x i)).sum = 1

/-- Syntactic size of an `ROABPIPSProof`. -/
def ROABPIPSProof.size {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)} (π : ROABPIPSProof R axioms) : Nat :=
  ((List.finRange axioms.length).map fun j => (π.axMults j).size).sum +
  ((List.finRange n).map fun i => (π.boolMults i).size).sum +
  axioms.length + n + 1

/-- Forget the shared global ordering of a `FixedOrderROABPIPSProof` into a `ROABPIPSProof`,
preserving exact size. -/
def FixedOrderROABPIPSProof.toROABPIPSProof {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)} (π : FixedOrderROABPIPSProof R axioms) :
    ROABPIPSProof R axioms where
  axMultWidths := π.axMultWidths
  axMults := π.axMults
  boolMultWidths := π.boolMultWidths
  boolMults := π.boolMults
  sum_eq_one := π.sum_eq_one

/-- Exact size preservation of `FixedOrderROABPIPSProof.toROABPIPSProof`. -/
@[simp] theorem FixedOrderROABPIPSProof.toROABPIPSProof_size {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)} (π : FixedOrderROABPIPSProof R axioms) :
    π.toROABPIPSProof.size = π.size := rfl

private theorem list_map_sum_le_affine {α : Type} (xs : List α) (f g : α → Nat) (a c : Nat)
    (h : ∀ x ∈ xs, f x ≤ a * g x + c) :
    (xs.map f).sum ≤ a * (xs.map g).sum + xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hx := h x List.mem_cons_self
      have htl := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
      have hmul : (xs.length + 1) * c = c + xs.length * c := by ring
      have ha : a * (g x + (xs.map g).sum) = a * g x + a * (xs.map g).sum := by ring
      omega

private theorem list_map_finRange_getElem {α : Type} (xs : List α) :
    (List.finRange xs.length).map (fun j => xs[j.val]'j.isLt) = xs := by
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.val_mk]

/-- Compile any `ROABPIPSProof R axioms` into a general `LinearIPSProof R axioms` via
`ROABP.toAlgCircuit`. -/
def ROABPIPSProof.toLinearIPS {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)} (π : ROABPIPSProof R axioms) :
    LinearIPSProof R axioms where
  axMults := (List.finRange axioms.length).map fun j => (π.axMults j).toAlgCircuit
  axLen := by simp
  boolMults := fun i => (π.boolMults i).toAlgCircuit
  sum_eq_one := by
    intro S _ ι x
    let axM : List (AlgCircuit R n) :=
      (List.finRange axioms.length).map fun j' => (π.axMults j').toAlgCircuit
    have h1 : ((List.finRange axioms.length).map fun j =>
        (axM[j.val]'(by simp [axM])).evalHom ι x *
          (axioms[j.val]'j.isLt).evalHom ι x) =
        ((List.finRange axioms.length).map fun j =>
          (π.axMults j).evalHom ι x * (axioms[j.val]'j.isLt).evalHom ι x) := by
      apply List.map_congr_left
      intro j _
      let fr := List.finRange axioms.length
      have hj : fr[j.val]'(by simp [fr]) = j := Fin.ext (by simp [fr])
      have hax_eq : axM[j.val]'(by simp [axM]) = (π.axMults j).toAlgCircuit := by
        dsimp only [axM]
        rw [List.getElem_map]
        exact congrArg (fun k => (π.axMults k).toAlgCircuit) hj
      rw [hax_eq, (π.axMults j).toAlgCircuit_spec.2 ι x]
    have h2 : ((List.finRange n).map fun i =>
        ((π.boolMults i).toAlgCircuit).evalHom ι x * (x i ^ 2 - x i)) =
        ((List.finRange n).map fun i =>
          (π.boolMults i).evalHom ι x * (x i ^ 2 - x i)) := by
      apply List.map_congr_left
      intro i _
      rw [(π.boolMults i).toAlgCircuit_spec.2 ι x]
    change ((List.finRange axioms.length).map fun j =>
        (axM[j.val]'(by simp [axM])).evalHom ι x *
          (axioms[j.val]'j.isLt).evalHom ι x).sum +
      ((List.finRange n).map fun i =>
        ((π.boolMults i).toAlgCircuit).evalHom ι x * (x i ^ 2 - x i)).sum = 1
    rw [h1, h2]
    exact π.sum_eq_one ι x

/-- Explicit linear/bilinear size bound for `ROABPIPSProof.toLinearIPS`:
`π.toLinearIPS.size ≤ 6 * π.size + (axioms.length + n) * (n + 4)`. -/
theorem ROABPIPSProof.toLinearIPS_size_le {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)} (π : ROABPIPSProof R axioms) :
    π.toLinearIPS.size ≤ 6 * π.size + (axioms.length + n) * (n + 4) := by
  have hgate : ∀ {w : Nat} (B : ROABP R n w),
      B.toAlgCircuit.numGates ≤ 6 * B.size + (n + 4) := fun B => by
    have hsz := B.toAlgCircuit_spec.1
    change B.toAlgCircuit.gates.length + 1 ≤ _ at hsz
    change B.toAlgCircuit.gates.length ≤ _
    omega
  have hax : (((List.finRange axioms.length).map fun j =>
      (π.axMults j).toAlgCircuit).map AlgCircuit.numGates).sum ≤
      6 * ((List.finRange axioms.length).map fun j => (π.axMults j).size).sum +
        axioms.length * (n + 4) := by
    rw [List.map_map]
    simpa [List.length_finRange, Function.comp_def] using
      list_map_sum_le_affine (List.finRange axioms.length)
        (fun j => (π.axMults j).toAlgCircuit.numGates) (fun j => (π.axMults j).size) 6 (n + 4)
        (fun j _ => hgate (π.axMults j))
  have hbl : sumSubNumGates (fun i : Fin n => (π.boolMults i).toAlgCircuit) ≤
      6 * ((List.finRange n).map fun i => (π.boolMults i).size).sum + n * (n + 4) := by
    unfold sumSubNumGates
    simpa [List.length_finRange, Function.comp_def] using
      list_map_sum_le_affine (List.finRange n)
        (fun i => (π.boolMults i).toAlgCircuit.numGates) (fun i => (π.boolMults i).size) 6 (n + 4)
        (fun i _ => hgate (π.boolMults i))
  unfold LinearIPSProof.size ROABPIPSProof.toLinearIPS ROABPIPSProof.size
  dsimp only
  have hmul : (axioms.length + n) * (n + 4) =
      axioms.length * (n + 4) + n * (n + 4) := by ring
  omega

/-- Unconditional Boolean-cube soundness of `ROABPIPSProof`: no Boolean vector vanishes on all
axioms. -/
theorem ROABPIPSProof.sound {R : Type} [CommRing R] [Nontrivial R] {n : Nat}
    {axioms : List (AlgCircuit R n)} (π : ROABPIPSProof R axioms) :
    ∀ x : Fin n → R, (∀ v : Fin n, x v ^ 2 - x v = 0) →
      ∃ j : Fin axioms.length, (axioms[j.val]'j.isLt).eval x ≠ 0 := by
  intro x hbool
  by_contra hnone
  push Not at hnone
  have hsum := π.sum_eq_one (RingHom.id R) x
  have h1 : ((List.finRange axioms.length).map fun j =>
      (π.axMults j).evalHom (RingHom.id R) x * (axioms[j.val]'j.isLt).evalHom (RingHom.id R) x).sum =
      0 := by
    apply List.sum_eq_zero
    intro s hs
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs
    change _ * (axioms[j.val]'j.isLt).eval x = 0
    rw [hnone j, mul_zero]
  have h2 : ((List.finRange n).map fun i =>
      (π.boolMults i).evalHom (RingHom.id R) x * (x i ^ 2 - x i)).sum = 0 := by
    apply List.sum_eq_zero
    intro s hs
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs
    rw [hbool i, mul_zero]
  rw [h1, h2, add_zero] at hsum
  exact one_ne_zero hsum.symm

/-- Unconditional CNF soundness of `ROABPIPSProof`. -/
theorem ROABPIPSProof.cnf_sound {R : Type} [CommRing R] [Nontrivial R] {n : Nat}
    {cnf : CNF n} (π : ROABPIPSProof R (cnfToPolySystem R cnf)) : cnf.Unsatisfiable :=
  linearIPS_cnf_sound π.toLinearIPS

/-- Unconditional CNF soundness of `FixedOrderROABPIPSProof`. -/
theorem FixedOrderROABPIPSProof.cnf_sound {R : Type} [CommRing R] [Nontrivial R] {n : Nat}
    {cnf : CNF n} (π : FixedOrderROABPIPSProof R (cnfToPolySystem R cnf)) : cnf.Unsatisfiable :=
  π.toROABPIPSProof.cnf_sound

/-- Single-order `ROABP-IPS_LIN` as a `CNFProofSystem` over `[CommRing R] [Nontrivial R]`. -/
def fixedOrderROABPIPSCNFSystem (R : Type) [CommRing R] [Nontrivial R] : CNFProofSystem where
  Proof cnf := FixedOrderROABPIPSProof R (cnfToPolySystem R cnf)
  size π := π.size
  sound π := π.cnf_sound

/-- Per-multiplier-order `ROABP-IPS_LIN` as a `CNFProofSystem` over `[CommRing R] [Nontrivial R]`. -/
def roabpIPSLinCNFSystem (R : Type) [CommRing R] [Nontrivial R] : CNFProofSystem where
  Proof cnf := ROABPIPSProof R (cnfToPolySystem R cnf)
  size π := π.size
  sound π := π.cnf_sound

/-- General `IPS_LIN` as a `CircuitProofSystem R`. -/
def linearIPSCircuitSystem (R : Type) [CommRing R] [Nontrivial R] : CircuitProofSystem R where
  Proof axioms := LinearIPSProof R axioms
  size π := π.size
  sound {n axioms} π x hbool := by
    by_contra hnone
    push Not at hnone
    have hsum := π.sum_eq_one (RingHom.id R) x
    have h1 : ((List.finRange axioms.length).map fun j =>
        (π.axMults[j.val]'(by rw [π.axLen]; exact j.isLt)).evalHom (RingHom.id R) x *
          (axioms[j.val]'j.isLt).evalHom (RingHom.id R) x).sum = 0 := by
      apply List.sum_eq_zero; intro s hs; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs
      change _ * (axioms[j.val]'j.isLt).eval x = 0; rw [hnone j, mul_zero]
    have h2 : ((List.finRange n).map fun i =>
        (π.boolMults i).evalHom (RingHom.id R) x * (x i ^ 2 - x i)).sum = 0 := by
      apply List.sum_eq_zero; intro s hs; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs
      rw [hbool i, mul_zero]
    rw [h1, h2, add_zero] at hsum
    exact one_ne_zero hsum.symm

/-- Single-order `ROABP-IPS_LIN` as a `CircuitProofSystem R`. -/
def fixedOrderROABPIPSCircuitSystem (R : Type) [CommRing R] [Nontrivial R] :
    CircuitProofSystem R where
  Proof axioms := FixedOrderROABPIPSProof R axioms
  size π := π.size
  sound π := π.toROABPIPSProof.sound

/-- Per-multiplier-order `ROABP-IPS_LIN` as a `CircuitProofSystem R`. -/
def roabpIPSLinCircuitSystem (R : Type) [CommRing R] [Nontrivial R] :
    CircuitProofSystem R where
  Proof axioms := ROABPIPSProof R axioms
  size π := π.size
  sound π := π.sound

/-- Hilbert Nullstellensatz `NS_R` as a `CircuitProofSystem R`. -/
def nsCircuitSystem (R : Type) [CommRing R] [Nontrivial R] : CircuitProofSystem R where
  Proof axioms := NSProof R axioms
  size π := π.size
  sound π := nsProof_sound π

/-- `ROABP-IPS_LIN` polynomially simulates `FixedOrderROABP-IPS_LIN` on CNFs. -/
theorem roabp_ips_lin_p_simulates_fixedOrder (R : Type) [CommRing R] [Nontrivial R] :
    PSimulates (roabpIPSLinCNFSystem R) (fixedOrderROABPIPSCNFSystem R) :=
  ⟨1, 1, fun π => ⟨π.toROABPIPSProof, by
    dsimp only [roabpIPSLinCNFSystem, fixedOrderROABPIPSCNFSystem, ROABPIPSProof.size,
      FixedOrderROABPIPSProof.toROABPIPSProof, FixedOrderROABPIPSProof.size]
    simp only [Nat.one_mul, pow_one]
    omega⟩⟩

/-- `ROABP-IPS_LIN` polynomially simulates `FixedOrderROABP-IPS_LIN` on circuit systems. -/
theorem roabp_ips_lin_circuit_p_simulates_fixedOrder (R : Type) [CommRing R] [Nontrivial R] :
    PSimulatesCircuit (roabpIPSLinCircuitSystem R) (fixedOrderROABPIPSCircuitSystem R) :=
  ⟨1, 1, fun π => ⟨π.toROABPIPSProof, by
    dsimp only [roabpIPSLinCircuitSystem, fixedOrderROABPIPSCircuitSystem, ROABPIPSProof.size,
      FixedOrderROABPIPSProof.toROABPIPSProof, FixedOrderROABPIPSProof.size]
    simp only [Nat.one_mul, pow_one]
    omega⟩⟩

/-- General `IPS_LIN` polynomially simulates `ROABP-IPS_LIN` on CNFs (`c = 8, k = 2`). -/
theorem ips_lin_p_simulates_roabp_ips_lin (R : Type) [CommRing R] [Nontrivial R] :
    PSimulates (linearIPSCNFSystem R) (roabpIPSLinCNFSystem R) := by
  refine ⟨8, 2, fun {n cnf} π => ⟨π.toLinearIPS, ?_⟩⟩
  have hle := π.toLinearIPS_size_le
  have hlen := cnfToPolySystem_length_le_cnfSize R cnf
  let Z : Nat := π.size + cnfSize cnf + n + 2
  have h1 : (cnfToPolySystem R cnf).length + n ≤ Z := by dsimp only [Z]; omega
  have h2 : n + 4 ≤ 2 * Z := by dsimp only [Z]; omega
  have h3 : π.size ≤ Z ^ 2 := by
    have hZ : π.size ≤ Z := by dsimp only [Z]; omega
    exact le_trans hZ (Nat.le_self_pow (by omega) Z)
  calc π.toLinearIPS.size
      ≤ 6 * π.size + ((cnfToPolySystem R cnf).length + n) * (n + 4) := hle
    _ ≤ 6 * Z ^ 2 + Z * (2 * Z) :=
        Nat.add_le_add (Nat.mul_le_mul_left 6 h3) (Nat.mul_le_mul h1 h2)
    _ = 8 * Z ^ 2 := by ring

/-- General `IPS_LIN` polynomially simulates `FixedOrderROABP-IPS_LIN` on CNFs. -/
theorem ips_lin_p_simulates_fixedOrder_roabp_ips_lin (R : Type) [CommRing R] [Nontrivial R] :
    PSimulates (linearIPSCNFSystem R) (fixedOrderROABPIPSCNFSystem R) :=
  pSimulates_trans (ips_lin_p_simulates_roabp_ips_lin R) (roabp_ips_lin_p_simulates_fixedOrder R)

/-- General `IPS` polynomially simulates `ROABP-IPS_LIN` on CNFs. -/
theorem ips_p_simulates_roabp_ips_lin (R : Type) [CommRing R] [Nontrivial R] :
    PSimulates (ipsCNFSystem R) (roabpIPSLinCNFSystem R) := by
  refine pSimulates_trans ?_ (ips_lin_p_simulates_roabp_ips_lin R)
  refine ⟨4, 1, fun {n cnf} π => ⟨linearIPS_to_ips π, ?_⟩⟩
  have h := linearIPS_to_ips_size_le π
  dsimp only [ipsCNFSystem, linearIPSCNFSystem]
  simp only [Nat.pow_one]
  omega

/-- General `IPS_LIN` polynomially simulates `ROABP-IPS_LIN` on arbitrary algebraic axioms. -/
theorem ips_lin_circuit_p_simulates_roabp_ips_lin (R : Type) [CommRing R] [Nontrivial R] :
    PSimulatesCircuit (linearIPSCircuitSystem R) (roabpIPSLinCircuitSystem R) := by
  refine ⟨8, 2, fun {n axioms} π => ⟨π.toLinearIPS, ?_⟩⟩
  have hle := π.toLinearIPS_size_le
  have hlen := list_length_le_sum_algCircuit_size axioms
  let Z : Nat := π.size + (axioms.map AlgCircuit.size).sum + n + 2
  have h1 : axioms.length + n ≤ Z := by dsimp only [Z]; omega
  have h2 : n + 4 ≤ 2 * Z := by dsimp only [Z]; omega
  have h3 : π.size ≤ Z ^ 2 := by
    have hZ : π.size ≤ Z := by dsimp only [Z]; omega
    exact le_trans hZ (Nat.le_self_pow (by omega) Z)
  calc π.toLinearIPS.size
      ≤ 6 * π.size + (axioms.length + n) * (n + 4) := hle
    _ ≤ 6 * Z ^ 2 + Z * (2 * Z) :=
        Nat.add_le_add (Nat.mul_le_mul_left 6 h3) (Nat.mul_le_mul h1 h2)
    _ = 8 * Z ^ 2 := by ring

/-- General `IPS_LIN` polynomially simulates `FixedOrderROABP-IPS_LIN` on circuit axioms. -/
theorem ips_lin_circuit_p_simulates_fixedOrder_roabp_ips_lin (R : Type) [CommRing R] [Nontrivial R] :
    PSimulatesCircuit (linearIPSCircuitSystem R) (fixedOrderROABPIPSCircuitSystem R) :=
  pSimulatesCircuit_trans (ips_lin_circuit_p_simulates_roabp_ips_lin R)
    (roabp_ips_lin_circuit_p_simulates_fixedOrder R)

private theorem sparsePoly_length_le_symbolSize {R : Type} {n : Nat} (p : SparsePoly R n) :
    p.length ≤ p.symbolSize := by
  induction p with
  | nil => simp [SparsePoly.symbolSize]
  | cons hd tl ih =>
      have hlen : (hd :: tl).length = tl.length + 1 := List.length_cons
      have hsym : SparsePoly.symbolSize (hd :: tl) = (hd.2.length + 1) + SparsePoly.symbolSize tl := by
        simp only [SparsePoly.symbolSize, List.map_cons, List.sum_cons]
      omega

private theorem roabp_of_sparsePoly_size_le {R : Type} [CommRing R] {n : Nat}
    (σ : VarOrder n) (p : SparsePoly R n) :
    (sparsePolyToROABP R σ p).2.1.size ≤ (n + 2) * (p.symbolSize + 2) ^ 3 := by
  have hw : (sparsePolyToROABP R σ p).1 ≤ p.length + 1 := (sparsePolyToROABP R σ p).2.2.2.1
  have hml : (sparsePolyToROABP R σ p).2.1.maxLayerLen ≤ p.symbolSize + 1 :=
    (sparsePolyToROABP R σ p).2.2.2.2
  have hlen : p.length ≤ p.symbolSize := sparsePoly_length_le_symbolSize p
  let S := p.symbolSize + 2
  have hwS : (sparsePolyToROABP R σ p).1 ≤ S := by dsimp only [S]; omega
  have hmlS : (sparsePolyToROABP R σ p).2.1.maxLayerLen + 1 ≤ S := by dsimp only [S]; omega
  have h1S : 1 ≤ S := by dsimp only [S]; omega
  have hS3 : S ≤ S ^ 3 := Nat.le_self_pow (by omega) S
  have hww : (sparsePolyToROABP R σ p).1 * (sparsePolyToROABP R σ p).1 *
      ((sparsePolyToROABP R σ p).2.1.maxLayerLen + 1) ≤ S ^ 3 := by
    calc (sparsePolyToROABP R σ p).1 * (sparsePolyToROABP R σ p).1 *
          ((sparsePolyToROABP R σ p).2.1.maxLayerLen + 1)
        ≤ S * S * S := Nat.mul_le_mul (Nat.mul_le_mul hwS hwS) hmlS
      _ = S ^ 3 := by ring
  unfold ROABP.size
  calc n * ((sparsePolyToROABP R σ p).1 * (sparsePolyToROABP R σ p).1 *
        ((sparsePolyToROABP R σ p).2.1.maxLayerLen + 1)) +
      (sparsePolyToROABP R σ p).1 + 1
      ≤ n * S ^ 3 + S + S := by
        refine Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left n hww) hwS) h1S
    _ ≤ n * S ^ 3 + S ^ 3 + S ^ 3 := by
        exact Nat.add_le_add (Nat.add_le_add_left hS3 _) hS3
    _ = (n + 2) * S ^ 3 := by ring

private theorem sum_pow3_le_pow3_sum {α : Type} (xs : List α) (f : α → Nat) :
    (xs.map fun x => (f x + 2) ^ 3).sum ≤ ((xs.map f).sum + 2 * xs.length + 2) ^ 3 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      let A := f x
      let B := (xs.map f).sum
      let L := xs.length
      have hsub : (A + 2) ^ 3 + (B + 2 * L + 2) ^ 3 ≤ (A + B + 2 * (L + 1) + 2) ^ 3 := by
        have heq1 : A + B + 2 * (L + 1) + 2 = (A + 2) + (B + 2 * L + 2) := by ring
        have heq2 : ((A + 2) + (B + 2 * L + 2)) ^ 3 =
            (A + 2) ^ 3 + (B + 2 * L + 2) ^ 3 +
              3 * (A + 2) * (B + 2 * L + 2) * ((A + 2) + (B + 2 * L + 2)) := by ring
        rw [heq1, heq2]
        exact Nat.le_add_right _ _
      exact le_trans (Nat.add_le_add_left ih _) hsub

/-- **Compile Hilbert Nullstellensatz (`NSProof`) into `FixedOrderROABPIPSProof` under any `σ`:**
Every `π : NSProof R axioms` compiles to a single-order `ROABP-IPS_LIN` refutation in ordering
`σ`, with size polynomial in `π.size + axioms.length + n + 2`. -/
def ns_to_fixedOrderROABPIPS {R : Type} [CommRing R] {n : Nat}
    (σ : VarOrder n) {axioms : List (AlgCircuit R n)} (π : NSProof R axioms) :
    FixedOrderROABPIPSProof R axioms where
  order := σ
  axMultWidths := fun j =>
    (sparsePolyToROABP R σ (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt))).1
  axMults := fun j =>
    (sparsePolyToROABP R σ (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt))).2.1
  axOrder := fun j => (sparsePolyToROABP R σ _).2.2.1
  boolMultWidths := fun i => (sparsePolyToROABP R σ (π.boolPolys i)).1
  boolMults := fun i => (sparsePolyToROABP R σ (π.boolPolys i)).2.1
  boolOrder := fun i => (sparsePolyToROABP R σ (π.boolPolys i)).2.2.1
  sum_eq_one := by
    intro S _ ι x
    have hax : ((List.finRange axioms.length).map fun j =>
        (sparsePolyToROABP R σ (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt))).2.1.evalHom ι x *
          (axioms[j.val]'j.isLt).evalHom ι x) =
        ((List.finRange axioms.length).map fun j =>
          SparsePoly.evalHom ι (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) x *
            (axioms[j.val]'j.isLt).evalHom ι x) := by
      apply List.map_congr_left
      intro j _
      rw [sparsePolyToROABP_evalHom]
    have hbl : ((List.finRange n).map fun i =>
        (sparsePolyToROABP R σ (π.boolPolys i)).2.1.evalHom ι x * (x i ^ 2 - x i)) =
        ((List.finRange n).map fun i =>
          SparsePoly.evalHom ι (π.boolPolys i) x * (x i ^ 2 - x i)) := by
      apply List.map_congr_left
      intro i _
      rw [sparsePolyToROABP_evalHom]
    rw [hax, hbl]
    exact π.sum_eq_one ι x

/-- Polynomial size bound for `ns_to_fixedOrderROABPIPS`:
`(ns_to_fixedOrderROABPIPS σ π).size ≤ 4 * (π.size + axioms.length + n + 2) ^ 4`. -/
theorem ns_to_fixedOrderROABPIPS_size_le {R : Type} [CommRing R] {n : Nat}
    (σ : VarOrder n) {axioms : List (AlgCircuit R n)} (π : NSProof R axioms) :
    (ns_to_fixedOrderROABPIPS σ π).size ≤ 4 * (π.size + axioms.length + n + 2) ^ 4 := by
  let B := π.size + axioms.length + n + 2
  have hax : ((List.finRange axioms.length).map fun j =>
      ((ns_to_fixedOrderROABPIPS σ π).axMults j).size).sum ≤ (n + 2) * B ^ 3 := by
    have hsum_eq : ((List.finRange axioms.length).map fun j =>
        ((ns_to_fixedOrderROABPIPS σ π).axMults j).size).sum =
        (π.axPolys.map fun p => (sparsePolyToROABP R σ p).2.1.size).sum := by
      have hfin : π.axPolys = (List.finRange axioms.length).map
          (fun j => π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) := by
        apply List.ext_getElem (by simp [π.axLen])
        intro i hi1 hi2
        simp
      conv_rhs => rw [hfin, List.map_map]
      rfl
    rw [hsum_eq]
    have hle : (π.axPolys.map fun p => (sparsePolyToROABP R σ p).2.1.size).sum ≤
        (π.axPolys.map fun p => (n + 2) * (p.symbolSize + 2) ^ 3).sum := by
      clear * -
      induction π.axPolys with
      | nil => simp
      | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (roabp_of_sparsePoly_size_le σ p) ih
    have hmul_sum : (π.axPolys.map fun p => (n + 2) * (p.symbolSize + 2) ^ 3).sum =
        (n + 2) * (π.axPolys.map fun p => (p.symbolSize + 2) ^ 3).sum := by
      clear * -
      induction π.axPolys with
      | nil => simp
      | cons p ps ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]
    have hpow := sum_pow3_le_pow3_sum π.axPolys SparsePoly.symbolSize
    have hbase : (π.axPolys.map SparsePoly.symbolSize).sum + 2 * π.axPolys.length + 2 ≤ B := by
      dsimp only [B]
      unfold NSProof.size
      rw [π.axLen]
      omega
    exact le_trans hle (by
      rw [hmul_sum]
      exact Nat.mul_le_mul_left (n + 2) (le_trans hpow (Nat.pow_le_pow_left hbase 3)))
  have hbl : ((List.finRange n).map fun i => ((ns_to_fixedOrderROABPIPS σ π).boolMults i).size).sum ≤
      (n + 2) * B ^ 3 := by
    have hle : ((List.finRange n).map fun i => (sparsePolyToROABP R σ (π.boolPolys i)).2.1.size).sum ≤
        ((List.finRange n).map fun i => (n + 2) * ((π.boolPolys i).symbolSize + 2) ^ 3).sum := by
      have hgen : ∀ xs : List (Fin n),
          (xs.map fun i => (sparsePolyToROABP R σ (π.boolPolys i)).2.1.size).sum ≤
            (xs.map fun i => (n + 2) * ((π.boolPolys i).symbolSize + 2) ^ 3).sum := by
        intro xs
        induction xs with
        | nil => simp
        | cons i is ih =>
            simp only [List.map_cons, List.sum_cons]
            exact Nat.add_le_add (roabp_of_sparsePoly_size_le σ (π.boolPolys i)) ih
      exact hgen (List.finRange n)
    have hmul_sum : ((List.finRange n).map fun i =>
        (n + 2) * ((π.boolPolys i).symbolSize + 2) ^ 3).sum =
        (n + 2) * ((List.finRange n).map fun i => ((π.boolPolys i).symbolSize + 2) ^ 3).sum := by
      have hgen : ∀ xs : List (Fin n),
          (xs.map fun i => (n + 2) * ((π.boolPolys i).symbolSize + 2) ^ 3).sum =
            (n + 2) * (xs.map fun i => ((π.boolPolys i).symbolSize + 2) ^ 3).sum := by
        intro xs
        induction xs with
        | nil => simp
        | cons i is ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]
      exact hgen (List.finRange n)
    have hpow := sum_pow3_le_pow3_sum (List.finRange n) (fun i => (π.boolPolys i).symbolSize)
    have hbase : ((List.finRange n).map fun i => (π.boolPolys i).symbolSize).sum +
        2 * (List.finRange n).length + 2 ≤ B := by
      dsimp only [B]
      unfold NSProof.size
      rw [List.length_finRange]
      omega
    exact le_trans hle (by
      rw [hmul_sum]
      exact Nat.mul_le_mul_left (n + 2) (le_trans hpow (Nat.pow_le_pow_left hbase 3)))
  unfold FixedOrderROABPIPSProof.size
  have hnB : n + 2 ≤ B := by dsimp only [B]; omega
  have h1B : axioms.length + n + 1 ≤ B := by dsimp only [B]; omega
  have hB1 : 1 ≤ B := by dsimp only [B]; omega
  have hB4 : B ≤ B ^ 4 := Nat.le_self_pow (by omega) B
  have hB34 : (n + 2) * B ^ 3 ≤ B ^ 4 := by
    calc (n + 2) * B ^ 3 ≤ B * B ^ 3 := Nat.mul_le_mul_right _ hnB
      _ = B ^ 4 := by ring
  change ((List.finRange axioms.length).map fun j =>
      ((ns_to_fixedOrderROABPIPS σ π).axMults j).size).sum +
    ((List.finRange n).map fun i => ((ns_to_fixedOrderROABPIPS σ π).boolMults i).size).sum +
    axioms.length + n + 1 ≤ 4 * B ^ 4
  omega

/-- Single-order `ROABP-IPS_LIN` polynomially simulates Hilbert Nullstellensatz `NS_R` on CNFs. -/
theorem fixedOrder_roabp_ips_lin_p_simulates_ns (R : Type) [CommRing R] [Nontrivial R] :
    PSimulates (fixedOrderROABPIPSCNFSystem R) (nsCNFSystem R) := by
  refine ⟨4, 4, fun {n cnf} π => ⟨ns_to_fixedOrderROABPIPS (VarOrder.id n) π, ?_⟩⟩
  have hle := ns_to_fixedOrderROABPIPS_size_le (VarOrder.id n) π
  have hlen := cnfToPolySystem_length_le_cnfSize R cnf
  have hbase : π.size + (cnfToPolySystem R cnf).length + n + 2 ≤ π.size + cnfSize cnf + n + 2 := by
    omega
  exact le_trans hle (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hbase 4))

/-- Per-multiplier-order `ROABP-IPS_LIN` polynomially simulates `NS_R` on CNFs. -/
theorem roabp_ips_lin_p_simulates_ns (R : Type) [CommRing R] [Nontrivial R] :
    PSimulates (roabpIPSLinCNFSystem R) (nsCNFSystem R) :=
  pSimulates_trans (roabp_ips_lin_p_simulates_fixedOrder R)
    (fixedOrder_roabp_ips_lin_p_simulates_ns R)

/-- Single-order `ROABP-IPS_LIN` polynomially simulates `NS_R` on arbitrary algebraic axioms. -/
theorem fixedOrder_roabp_ips_lin_circuit_p_simulates_ns (R : Type) [CommRing R] [Nontrivial R] :
    PSimulatesCircuit (fixedOrderROABPIPSCircuitSystem R) (nsCircuitSystem R) := by
  refine ⟨4, 4, fun {n axioms} π => ⟨ns_to_fixedOrderROABPIPS (VarOrder.id n) π, ?_⟩⟩
  have hle := ns_to_fixedOrderROABPIPS_size_le (VarOrder.id n) π
  have hlen := list_length_le_sum_algCircuit_size axioms
  have hbase : π.size + axioms.length + n + 2 ≤ π.size + (axioms.map AlgCircuit.size).sum + n + 2 :=
    by omega
  exact le_trans hle (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hbase 4))

/-- Per-multiplier-order `ROABP-IPS_LIN` polynomially simulates `NS_R` on algebraic axioms. -/
theorem roabp_ips_lin_circuit_p_simulates_ns (R : Type) [CommRing R] [Nontrivial R] :
    PSimulatesCircuit (roabpIPSLinCircuitSystem R) (nsCircuitSystem R) :=
  pSimulatesCircuit_trans (roabp_ips_lin_circuit_p_simulates_fixedOrder R)
    (fixedOrder_roabp_ips_lin_circuit_p_simulates_ns R)

/-! ## Section 2: Depth-3 `ΣΠΣ` Circuits, Multilinearity, & `ΣΠΣ-IPS_LIN` -/

/-- Universal `R`-algebra evaluation of a `LinearForm R n` at `x : Fin n → S`. -/
def evalHomLinearForm {R S : Type} [CommSemiring R] [CommSemiring S] {n : Nat}
    (ι : R →+* S) (L : LinearForm R n) (x : Fin n → S) : S :=
  ι L.const + ∑ i : Fin n, ι (L.coeffs i) * x i

/-- Pointwise evaluation of a `LinearForm R n`. -/
def evalLinearForm {R : Type} [CommSemiring R] {n : Nat}
    (L : LinearForm R n) (x : Fin n → R) : R :=
  evalHomLinearForm (RingHom.id R) L x

/-- Evaluating `L.toMvPoly` via `MvPolynomial.eval₂Hom ι x` equals `evalHomLinearForm ι L x`. -/
theorem eval₂Hom_linearForm_toMvPoly {R S : Type} [CommSemiring R] [CommSemiring S] {n : Nat}
    (ι : R →+* S) (L : LinearForm R n) (x : Fin n → S) :
    (MvPolynomial.eval₂Hom ι x) L.toMvPoly = evalHomLinearForm ι L x := by
  simp [LinearForm.toMvPoly, evalHomLinearForm]

/-- Universal `R`-algebra evaluation of a `Depth3ProdGate R n`. -/
def evalHomDepth3ProdGate {R S : Type} [CommSemiring R] [CommSemiring S] {n : Nat}
    (ι : R →+* S) (G : Depth3ProdGate R n) (x : Fin n → S) : S :=
  ι G.coeff * (G.factors.map fun L => evalHomLinearForm ι L x).prod

/-- Pointwise evaluation of a `Depth3ProdGate R n`. -/
def evalDepth3ProdGate {R : Type} [CommSemiring R] {n : Nat}
    (G : Depth3ProdGate R n) (x : Fin n → R) : R :=
  evalHomDepth3ProdGate (RingHom.id R) G x

/-- Evaluating `G.toMvPoly` via `MvPolynomial.eval₂Hom ι x` equals
`evalHomDepth3ProdGate ι G x`. -/
theorem eval₂Hom_depth3ProdGate_toMvPoly {R S : Type} [CommSemiring R] [CommSemiring S] {n : Nat}
    (ι : R →+* S) (G : Depth3ProdGate R n) (x : Fin n → S) :
    (MvPolynomial.eval₂Hom ι x) G.toMvPoly = evalHomDepth3ProdGate ι G x := by
  simp only [Depth3ProdGate.toMvPoly, evalHomDepth3ProdGate, map_mul, MvPolynomial.eval₂Hom_C,
    map_list_prod, List.map_map]
  congr 2
  apply List.map_congr_left
  intro L _
  exact eval₂Hom_linearForm_toMvPoly ι L x

/-- Universal `R`-algebra evaluation of a `Depth3SPS R n` circuit. -/
def evalHomDepth3SPS {R S : Type} [CommSemiring R] [CommSemiring S] {n : Nat}
    (ι : R →+* S) (C : Depth3SPS R n) (x : Fin n → S) : S :=
  (C.gates.map fun G => evalHomDepth3ProdGate ι G x).sum

/-- Pointwise evaluation of a `Depth3SPS R n` circuit. -/
def evalDepth3SPS {R : Type} [CommSemiring R] {n : Nat}
    (C : Depth3SPS R n) (x : Fin n → R) : R :=
  evalHomDepth3SPS (RingHom.id R) C x

/-- Evaluating `C.toMvPoly` via `MvPolynomial.eval₂Hom ι x` equals `evalHomDepth3SPS ι C x`. -/
theorem eval₂Hom_depth3SPS_toMvPoly {R S : Type} [CommSemiring R] [CommSemiring S] {n : Nat}
    (ι : R →+* S) (C : Depth3SPS R n) (x : Fin n → S) :
    (MvPolynomial.eval₂Hom ι x) C.toMvPoly = evalHomDepth3SPS ι C x := by
  simp only [Depth3SPS.toMvPoly, evalHomDepth3SPS, map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro G _
  exact eval₂Hom_depth3ProdGate_toMvPoly ι G x

/-- Specialization of `eval₂Hom_depth3SPS_toMvPoly` at `ι = RingHom.id R`. -/
@[simp] theorem eval_depth3SPS_toMvPoly {R : Type} [CommSemiring R] {n : Nat}
    (C : Depth3SPS R n) (x : Fin n → R) :
    MvPolynomial.eval x C.toMvPoly = evalDepth3SPS C x :=
  eval₂Hom_depth3SPS_toMvPoly (RingHom.id R) C x

/-- Full syntactic gate/wire size of a `Depth3SPS R n` circuit accounting for both top fan-in and
all linear-form factor occurrences. -/
def fullSizeDepth3SPS {R : Type} {n : Nat} (C : Depth3SPS R n) : Nat :=
  (C.gates.map fun G => G.factors.length + 1).sum + 1

/-- Top fan-in `C.size` is always bounded above by `fullSizeDepth3SPS C`. -/
theorem depth3SPS_size_le_fullSize {R : Type} {n : Nat} (C : Depth3SPS R n) :
    C.size ≤ fullSizeDepth3SPS C := by
  unfold Depth3SPS.size fullSizeDepth3SPS
  induction C.gates with
  | nil => simp
  | cons G gs ih => simp only [List.length_cons, List.map_cons, List.sum_cons] at ih ⊢; omega

/-- **Multilinear Depth-3 Product Gate (`IsMultilinearProdGate`):**
Every variable `x_i` (`i : Fin n`) appears with nonzero coefficient in at most one linear-form
factor of `G`, guaranteeing pairwise-disjoint variable supports across factors (unbounded product
degree). -/
def IsMultilinearProdGate {R : Type} [Zero R] {n : Nat} (G : Depth3ProdGate R n) : Prop :=
  ∀ (i : Fin n) (a b : Nat) (ha : a < G.factors.length) (hb : b < G.factors.length),
    (G.factors[a]'ha).coeffs i ≠ 0 → (G.factors[b]'hb).coeffs i ≠ 0 → a = b

/-- **Multilinear Depth-3 `ΣΠΣ` Circuit (`IsMultilinearDepth3SPS`):**
Every product gate in `C` has pairwise-disjoint variable supports across its linear factors. -/
def IsMultilinearDepth3SPS {R : Type} [Zero R] {n : Nat} (C : Depth3SPS R n) : Prop :=
  ∀ G ∈ C.gates, IsMultilinearProdGate G

/-- Substitute fixed values `fixVal : Fin n → R` into inactive variables of a `LinearForm R n`,
keeping active variables `active : Fin m → Fin n`. -/
def restrictLinearForm {R : Type} [CommRing R] {n m : Nat}
    (active : Fin m → Fin n) (fixVal : Fin n → R) (L : LinearForm R n) : LinearForm R m where
  const := L.const + ((List.finRange n).map fun v =>
    if ∃ j : Fin m, active j = v then 0 else L.coeffs v * fixVal v).sum
  coeffs := fun j => L.coeffs (active j)

/-- Restrict a `Depth3ProdGate R n` onto `active : Fin m → Fin n` under `fixVal : Fin n → R`. -/
def restrictDepth3ProdGate {R : Type} [CommRing R] {n m : Nat}
    (active : Fin m → Fin n) (fixVal : Fin n → R) (G : Depth3ProdGate R n) :
    Depth3ProdGate R m where
  coeff := G.coeff
  factors := G.factors.map (restrictLinearForm active fixVal)

/-- Restrict a `Depth3SPS R n` onto `active : Fin m → Fin n` under `fixVal : Fin n → R`. -/
def restrictDepth3SPS {R : Type} [CommRing R] {n m : Nat}
    (active : Fin m → Fin n) (fixVal : Fin n → R) (C : Depth3SPS R n) : Depth3SPS R m where
  gates := C.gates.map (restrictDepth3ProdGate active fixVal)

/-- Restriction preserves `Depth3SPS.size`. -/
@[simp] theorem depth3SPS_size_restrict {R : Type} [CommRing R] {n m : Nat}
    (active : Fin m → Fin n) (fixVal : Fin n → R) (C : Depth3SPS R n) :
    (restrictDepth3SPS active fixVal C).size = C.size := by
  simp [Depth3SPS.size, restrictDepth3SPS]

/-- Restriction preserves `Depth3SPS.HasProdDegreeBound d`. -/
theorem depth3SPS_hasProdDegreeBound_restrict {R : Type} [CommRing R] {n m d : Nat}
    (active : Fin m → Fin n) (fixVal : Fin n → R) {C : Depth3SPS R n}
    (hdeg : C.HasProdDegreeBound d) :
    (restrictDepth3SPS active fixVal C).HasProdDegreeBound d := by
  intro G hG
  obtain ⟨G₀, hG₀, rfl⟩ := List.mem_map.mp hG
  simpa [restrictDepth3ProdGate] using hdeg G₀ hG₀

/-- Restriction preserves `IsMultilinearDepth3SPS` whenever `active` is injective (or even for
arbitrary `active`, since distinct indices in `Fin m` map to variables in `Fin n` whose supports
remain disjoint). -/
theorem depth3SPS_isMultilinear_restrict {R : Type} [CommRing R] {n m : Nat}
    (active : Fin m → Fin n) (fixVal : Fin n → R) {C : Depth3SPS R n}
    (hml : IsMultilinearDepth3SPS C) :
    IsMultilinearDepth3SPS (restrictDepth3SPS active fixVal C) := by
  intro G hG i a b ha hb hca hcb
  obtain ⟨G₀, hG₀, rfl⟩ := List.mem_map.mp hG
  simp only [restrictDepth3ProdGate, List.length_map] at ha hb
  simp only [restrictDepth3ProdGate, List.getElem_map, restrictLinearForm] at hca hcb
  exact hml G₀ hG₀ (active i) a b ha hb hca hcb

/-- Exact evaluation semantics of `restrictLinearForm` when `active` is injective and `x` extends
`y` via `fixVal`. -/
theorem evalHom_restrictLinearForm {R S : Type} [CommRing R] [CommRing S] {n m : Nat}
    (active : Fin m → Fin n) (hinj : Function.Injective active) (fixVal : Fin n → R)
    (L : LinearForm R n) (ι : R →+* S) (y : Fin m → S) (x : Fin n → S)
    (hact : ∀ j : Fin m, x (active j) = y j)
    (hinact : ∀ v : Fin n, (∀ j : Fin m, active j ≠ v) → x v = ι (fixVal v)) :
    evalHomLinearForm ι (restrictLinearForm active fixVal L) y = evalHomLinearForm ι L x := by
  classical
  unfold evalHomLinearForm restrictLinearForm
  simp only [map_add, map_list_sum, List.map_map]
  have hsum_n : (∑ v : Fin n, ι (L.coeffs v) * x v) =
      (∑ j : Fin m, ι (L.coeffs (active j)) * y j) +
      ((List.finRange n).map fun v =>
        ι (if ∃ j : Fin m, active j = v then 0 else L.coeffs v * fixVal v)).sum := by
    have hfin_split : (∑ v : Fin n, ι (L.coeffs v) * x v) =
        (∑ v : Fin n, if ∃ j : Fin m, active j = v then ι (L.coeffs v) * x v else 0) +
        (∑ v : Fin n, if ∃ j : Fin m, active j = v then 0 else ι (L.coeffs v) * x v) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      split_ifs <;> ring
    rw [hfin_split]
    congr 1
    · have himg : Finset.univ.image active = Finset.univ.filter (fun v : Fin n => ∃ j : Fin m, active j = v) := by
        ext v; simp
      calc (∑ v : Fin n, if ∃ j : Fin m, active j = v then ι (L.coeffs v) * x v else 0)
          = ∑ v ∈ Finset.univ.filter (fun v : Fin n => ∃ j : Fin m, active j = v),
              ι (L.coeffs v) * x v := by rw [← Finset.sum_filter]
        _ = ∑ v ∈ Finset.univ.image active, ι (L.coeffs v) * x v := by rw [himg]
        _ = ∑ j : Fin m, ι (L.coeffs (active j)) * x (active j) := by
            rw [Finset.sum_image (fun a _ b _ h => hinj h)]
        _ = ∑ j : Fin m, ι (L.coeffs (active j)) * y j := by
            apply Finset.sum_congr rfl; intro j _; rw [hact j]
    · have hlist : ∀ f : Fin n → S, ((List.finRange n).map f).sum = ∑ v : Fin n, f v := by
        intro f
        rw [← Fin.sum_ofFn]
        congr 1
        apply List.ext_getElem (by simp)
        intro i _ _; simp
      rw [hlist]
      apply Finset.sum_congr rfl
      intro v _
      by_cases hex : ∃ j : Fin m, active j = v
      · simp [hex]
      · have hnot : ∀ j : Fin m, active j ≠ v := fun j hj => hex ⟨j, hj⟩
        simp [hex, hinact v hnot, map_mul]
  rw [hsum_n]
  dsimp only [Function.comp_def]
  ring

/-- Exact evaluation semantics of `restrictDepth3SPS`. -/
theorem evalHom_restrictDepth3SPS {R S : Type} [CommRing R] [CommRing S] {n m : Nat}
    (active : Fin m → Fin n) (hinj : Function.Injective active) (fixVal : Fin n → R)
    (C : Depth3SPS R n) (ι : R →+* S) (y : Fin m → S) (x : Fin n → S)
    (hact : ∀ j : Fin m, x (active j) = y j)
    (hinact : ∀ v : Fin n, (∀ j : Fin m, active j ≠ v) → x v = ι (fixVal v)) :
    evalHomDepth3SPS ι (restrictDepth3SPS active fixVal C) y = evalHomDepth3SPS ι C x := by
  unfold evalHomDepth3SPS restrictDepth3SPS evalHomDepth3ProdGate restrictDepth3ProdGate
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro G _
  dsimp only [Function.comp_def]
  rw [List.map_map]
  congr 2
  apply List.map_congr_left
  intro L _
  exact evalHom_restrictLinearForm active hinj fixVal L ι y x hact hinact

private def emitDepth3BaseVars {R : Type} {n : Nat} (b : AlgBuilder R n) :
    List (Fin n) → AlgBuilder R n
  | [] => b
  | v :: vs => emitDepth3BaseVars (b.emitVar v).1 vs

private theorem emitDepth3BaseVars_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (x : Fin n → S) :
    let b₀ := emitDepth3BaseVars (AlgBuilder.init R n) (List.finRange n)
    b₀.Seeded ∧ b₀.gates.length = 3 + n ∧
    ∀ v : Fin n, b₀.evalWire ι x (3 + v.val) = x v := by
  have hgen : ∀ (vs : List (Fin n)) (b : AlgBuilder R n),
      b.IsPrefix (emitDepth3BaseVars b vs) ∧
      (emitDepth3BaseVars b vs).gates.length = b.gates.length + vs.length ∧
      ∀ (k : Nat) (hk : k < vs.length),
        (emitDepth3BaseVars b vs).evalWire ι x (b.gates.length + k) = x (vs[k]'hk) := by
    intro vs
    induction vs with
    | nil => intro b; exact ⟨AlgBuilder.IsPrefix.refl b, Nat.add_zero _, fun _ hk => nomatch hk⟩
    | cons v vs ih =>
        intro b
        dsimp only [emitDepth3BaseVars]
        have hv := b.emitVar_spec v ι x
        have hih := ih (b.emitVar v).1
        refine ⟨hv.1.trans hih.1, by rw [hih.2.1, hv.2.1]; simp only [List.length_cons]; omega,
          fun k hk => ?_⟩
        cases k with
        | zero =>
            simp only [Nat.add_zero, List.getElem_cons_zero]
            exact (hih.1.evalWire_eq hv.2.2.1 ι x).trans hv.2.2.2.1
        | succ k' =>
            have hk' : k' < vs.length := by simp only [List.length_cons] at hk; omega
            have heq : b.gates.length + (k' + 1) = (b.emitVar v).1.gates.length + k' := by
              rw [hv.2.1]; omega
            rw [heq]; exact hih.2.2 k' hk'
  have hinit := AlgBuilder.init_seeded R n
  have hg := hgen (List.finRange n) (AlgBuilder.init R n)
  refine ⟨hinit.1.mono hg.1, by rw [hg.2.1, hinit.2, List.length_finRange], fun v => ?_⟩
  have hlt : v.val < (List.finRange n).length := by rw [List.length_finRange]; exact v.isLt
  have he := hg.2.2 v.val hlt
  rw [hinit.2, List.getElem_finRange] at he
  exact he

private def emitLinearFormTerms {R : Type} {n : Nat} (b : AlgBuilder R n)
    (L : LinearForm R n) : List (Fin n) → AlgBuilder R n × Nat
  | [] => b.emitConst L.const
  | v :: vs =>
      let rest := emitLinearFormTerms b L vs
      let sc := rest.1.emitConst (L.coeffs v)
      let sm := sc.1.emitMul sc.2 (3 + v.val)
      sm.1.emitAdd sm.2 rest.2

private theorem emitLinearFormTerms_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (x : Fin n → S) (L : LinearForm R n) :
    ∀ (vs : List (Fin n)) {b : AlgBuilder R n},
      b.Seeded → 3 + n ≤ b.gates.length →
      (∀ v : Fin n, b.evalWire ι x (3 + v.val) = x v) →
      let res := emitLinearFormTerms b L vs
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + 3 * vs.length + 1 ∧
      res.2 < res.1.gates.length ∧
      res.1.evalWire ι x res.2 =
        ι L.const + (vs.map fun v => ι (L.coeffs v) * x v).sum := by
  intro vs
  induction vs with
  | nil =>
      intro b _ _ _
      dsimp only [emitLinearFormTerms]
      have h := b.emitConst_spec L.const ι x
      refine ⟨h.1, by rw [h.2.1]; simp, h.2.2.1, ?_⟩
      simp [h.2.2.2.1]
  | cons v vs ih =>
      intro b hs h3n hbase
      dsimp only [emitLinearFormTerms]
      have hih := ih hs h3n hbase
      let rest := emitLinearFormTerms b L vs
      have hsc := rest.1.emitConst_spec (L.coeffs v) ι x
      let sc := rest.1.emitConst (L.coeffs v)
      have hsm := sc.1.emitMul_spec sc.2 (3 + v.val) ι x
      let sm := sc.1.emitMul sc.2 (3 + v.val)
      have hsa := sm.1.emitAdd_spec sm.2 rest.2 ι x
      let sa := sm.1.emitAdd sm.2 rest.2
      refine ⟨hih.1.trans (hsc.1.trans (hsm.1.trans hsa.1)), ?_, hsa.2.2.1, ?_⟩
      · calc sa.1.gates.length
            = sm.1.gates.length + 1 := hsa.2.1
          _ = sc.1.gates.length + 2 := by rw [hsm.2.1]
          _ = rest.1.gates.length + 3 := by rw [hsc.2.1]
          _ ≤ (b.gates.length + 3 * vs.length + 1) + 3 := Nat.add_le_add_right hih.2.1 3
          _ = b.gates.length + 3 * (v :: vs).length + 1 := by rw [List.length_cons]; ring
      · rw [hsa.2.2.2.1, hsm.2.2.2.1, hsc.2.2.2.1,
          hsc.1.evalWire_eq (Nat.lt_of_lt_of_le (by omega) hih.1.length_le),
          hih.1.evalWire_eq (by omega), hbase v,
          (hsc.1.trans hsm.1).evalWire_eq hih.2.2.1, hih.2.2.2]
        simp only [List.map_cons, List.sum_cons]
        ring

private def emitDepth3Factors {R : Type} {n : Nat} (b : AlgBuilder R n) :
    List (LinearForm R n) → AlgBuilder R n × Nat
  | [] => (b, 1)
  | L :: Ls =>
      let sL := emitLinearFormTerms b L (List.finRange n)
      let rest := emitDepth3Factors sL.1 Ls
      rest.1.emitMul sL.2 rest.2

private theorem emitDepth3Factors_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (x : Fin n → S) :
    ∀ (Ls : List (LinearForm R n)) {b : AlgBuilder R n},
      b.Seeded → 3 + n ≤ b.gates.length →
      (∀ v : Fin n, b.evalWire ι x (3 + v.val) = x v) →
      let res := emitDepth3Factors b Ls
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + Ls.length * (3 * n + 2) ∧
      res.2 < res.1.gates.length ∧
      res.1.evalWire ι x res.2 = (Ls.map fun L => evalHomLinearForm ι L x).prod := by
  intro Ls
  induction Ls with
  | nil =>
      intro b hs h3n _
      dsimp only [emitDepth3Factors]
      have hb := hs.base_wires ι x
      refine ⟨AlgBuilder.IsPrefix.refl b, Nat.le_add_right _ _, by omega, ?_⟩
      simp [hb.2.2.1]
  | cons L Ls ih =>
      intro b hs h3n hbase
      dsimp only [emitDepth3Factors]
      have hsL := emitLinearFormTerms_spec ι x L (List.finRange n) hs h3n hbase
      let sL := emitLinearFormTerms b L (List.finRange n)
      have hih := ih (hs.mono hsL.1) (Nat.le_trans h3n hsL.1.length_le)
        (fun v => (hsL.1.evalWire_eq (by omega) ι x).trans (hbase v))
      let rest := emitDepth3Factors sL.1 Ls
      have hsm := rest.1.emitMul_spec sL.2 rest.2 ι x
      refine ⟨hsL.1.trans (hih.1.trans hsm.1), ?_, hsm.2.2.1, ?_⟩
      · have h1 : sL.1.gates.length ≤ b.gates.length + 3 * n + 1 := by
          have := hsL.2.1; rw [List.length_finRange] at this; exact this
        have h2 : rest.1.gates.length ≤ sL.1.gates.length + Ls.length * (3 * n + 2) := hih.2.1
        have h3 : (rest.1.emitMul sL.2 rest.2).1.gates.length = rest.1.gates.length + 1 := hsm.2.1
        have hlen : (L :: Ls).length * (3 * n + 2) =
            (3 * n + 2) + Ls.length * (3 * n + 2) := by
          rw [List.length_cons]; ring
        rw [hlen]
        change (rest.1.emitMul sL.2 rest.2).1.gates.length ≤ _
        omega
      · have hsL_eval : sL.1.evalWire ι x sL.2 = evalHomLinearForm ι L x := by
          rw [hsL.2.2.2]
          unfold evalHomLinearForm
          congr 1
        rw [hsm.2.2.2.1, hih.1.evalWire_eq hsL.2.2.1, hsL_eval, hih.2.2.2]
        simp [List.map_cons, List.prod_cons]

private def emitDepth3Gates {R : Type} {n : Nat} (b : AlgBuilder R n) :
    List (Depth3ProdGate R n) → AlgBuilder R n × Nat
  | [] => (b, 0)
  | G :: Gs =>
      let sc := b.emitConst G.coeff
      let sf := emitDepth3Factors sc.1 G.factors
      let sm := sf.1.emitMul sc.2 sf.2
      let rest := emitDepth3Gates sm.1 Gs
      rest.1.emitAdd sm.2 rest.2

private theorem emitDepth3Gates_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (x : Fin n → S) :
    ∀ (Gs : List (Depth3ProdGate R n)) {b : AlgBuilder R n},
      b.Seeded → 3 + n ≤ b.gates.length →
      (∀ v : Fin n, b.evalWire ι x (3 + v.val) = x v) →
      let res := emitDepth3Gates b Gs
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length +
        (Gs.map fun G => (G.factors.length + 1) * (3 * n + 3)).sum ∧
      res.2 < res.1.gates.length ∧
      res.1.evalWire ι x res.2 = (Gs.map fun G => evalHomDepth3ProdGate ι G x).sum := by
  intro Gs
  induction Gs with
  | nil =>
      intro b hs h3n _
      dsimp only [emitDepth3Gates]
      have hb := hs.base_wires ι x
      refine ⟨AlgBuilder.IsPrefix.refl b, Nat.le_add_right _ _, by omega, ?_⟩
      simp [hb.2.1]
  | cons G Gs ih =>
      intro b hs h3n hbase
      dsimp only [emitDepth3Gates]
      have hsc := b.emitConst_spec G.coeff ι x
      let sc := b.emitConst G.coeff
      have hsf := emitDepth3Factors_spec ι x G.factors (hs.mono hsc.1)
        (Nat.le_trans h3n hsc.1.length_le) (fun v => (hsc.1.evalWire_eq (by omega) ι x).trans (hbase v))
      let sf := emitDepth3Factors sc.1 G.factors
      have hsm := sf.1.emitMul_spec sc.2 sf.2 ι x
      let sm := sf.1.emitMul sc.2 sf.2
      have hp1 : b.IsPrefix sm.1 := hsc.1.trans (hsf.1.trans hsm.1)
      have hih := ih (hs.mono hp1) (Nat.le_trans h3n hp1.length_le)
        (fun v => (hp1.evalWire_eq (by omega) ι x).trans (hbase v))
      let rest := emitDepth3Gates sm.1 Gs
      have hsa := rest.1.emitAdd_spec sm.2 rest.2 ι x
      refine ⟨hp1.trans (hih.1.trans hsa.1), ?_, hsa.2.2.1, ?_⟩
      · have h1 : sc.1.gates.length = b.gates.length + 1 := hsc.2.1
        have h2 : sf.1.gates.length ≤ sc.1.gates.length + G.factors.length * (3 * n + 2) := hsf.2.1
        have h3 : sm.1.gates.length = sf.1.gates.length + 1 := hsm.2.1
        have h4 : rest.1.gates.length ≤ sm.1.gates.length +
            (Gs.map fun G => (G.factors.length + 1) * (3 * n + 3)).sum := hih.2.1
        have h5 : (rest.1.emitAdd sm.2 rest.2).1.gates.length = rest.1.gates.length + 1 := hsa.2.1
        have hmul_b : G.factors.length * (3 * n + 2) + 3 ≤
            (G.factors.length + 1) * (3 * n + 3) := by
          have : (G.factors.length + 1) * (3 * n + 3) =
              G.factors.length * (3 * n + 2) + G.factors.length + 3 * n + 3 := by ring
          omega
        simp only [List.map_cons, List.sum_cons]
        change (rest.1.emitAdd sm.2 rest.2).1.gates.length ≤ _
        omega
      · rw [hsa.2.2.2.1, hih.1.evalWire_eq hsm.2.2.1, hsm.2.2.2.1,
          (hsf.1.evalWire_eq hsc.2.2.1), hsc.2.2.2.1, hsf.2.2.2, hih.2.2.2]
        simp [evalHomDepth3ProdGate, List.map_cons, List.sum_cons]

/-- Compile any `Depth3SPS R n` circuit into an explicit straight-line DAG `AlgCircuit R n`. -/
def depth3SPSToAlgCircuit {R : Type} [CommRing R] {n : Nat} (C : Depth3SPS R n) : AlgCircuit R n :=
  let b₀ := emitDepth3BaseVars (AlgBuilder.init R n) (List.finRange n)
  let sg := emitDepth3Gates b₀ C.gates
  sg.1.toCircuit sg.2

/-- Exact evaluation and linear gate-size bound of `depth3SPSToAlgCircuit`:
`(depth3SPSToAlgCircuit C).size ≤ 3 * fullSizeDepth3SPS C * (n + 2) + 4` and
`evalHom = evalHomDepth3SPS`. -/
theorem depth3SPSToAlgCircuit_spec {R : Type} [CommRing R] {n : Nat} (C : Depth3SPS R n) :
    (depth3SPSToAlgCircuit C).size ≤ 3 * fullSizeDepth3SPS C * (n + 2) + 4 ∧
    ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
      (depth3SPSToAlgCircuit C).evalHom ι x = evalHomDepth3SPS ι C x := by
  have hsz : (depth3SPSToAlgCircuit C).size ≤ 3 * fullSizeDepth3SPS C * (n + 2) + 4 := by
    have hb₀ := emitDepth3BaseVars_spec (n := n) (RingHom.id R) (fun _ => (0 : R))
    let b₀ := emitDepth3BaseVars (AlgBuilder.init R n) (List.finRange n)
    have hsg := emitDepth3Gates_spec (RingHom.id R) (fun _ => (0 : R)) C.gates hb₀.1
      (by rw [hb₀.2.1]) hb₀.2.2
    have hsum : (C.gates.map fun G => (G.factors.length + 1) * (3 * n + 3)).sum =
        (3 * n + 3) * (C.gates.map fun G => G.factors.length + 1).sum := by
      clear * -
      induction C.gates with
      | nil => simp
      | cons G Gs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    unfold depth3SPSToAlgCircuit AlgCircuit.size AlgBuilder.toCircuit fullSizeDepth3SPS
    dsimp only
    have h1 := hsg.2.1
    rw [hb₀.2.1, hsum] at h1
    have hmul : (3 + n) + (3 * n + 3) * (C.gates.map fun G => G.factors.length + 1).sum ≤
        3 * ((C.gates.map fun G => G.factors.length + 1).sum + 1) * (n + 2) := by
      let S := (C.gates.map fun G => G.factors.length + 1).sum
      have heq : 3 * (S + 1) * (n + 2) =
          (3 + n) + (3 * n + 3) * S + (3 * S + 2 * n + 3) := by ring
      change (3 + n) + (3 * n + 3) * S ≤ 3 * (S + 1) * (n + 2)
      rw [heq]
      exact Nat.le_add_right _ _
    omega
  refine ⟨hsz, fun {S} _ ι x => ?_⟩
  have hb₀ := emitDepth3BaseVars_spec (n := n) ι x
  let b₀ := emitDepth3BaseVars (AlgBuilder.init R n) (List.finRange n)
  have hsg := emitDepth3Gates_spec ι x C.gates hb₀.1 (by rw [hb₀.2.1]) hb₀.2.2
  unfold depth3SPSToAlgCircuit
  dsimp only
  rw [AlgBuilder.evalHom_toCircuit]
  exact hsg.2.2.2

/-- **Depth-3 `ΣΠΣ-IPS_LIN` Refutation (`Depth3SPSIPSProof R axioms`):**
Linear-`IPS` refutation where every axiom multiplier and Boolean multiplier is an explicit
depth-3 `Depth3SPS R n` circuit (`∑_j C_j(x) · axioms[j](x) + ∑_i D_i(x) · (x_i² - x_i) = 1`). -/
structure Depth3SPSIPSProof (R : Type) [CommRing R] {n : Nat}
    (axioms : List (AlgCircuit R n)) where
  axMults : Fin axioms.length → Depth3SPS R n
  boolMults : Fin n → Depth3SPS R n
  sum_eq_one : ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
    ((List.finRange axioms.length).map fun j =>
      evalHomDepth3SPS ι (axMults j) x * (axioms[j.val]'j.isLt).evalHom ι x).sum +
    ((List.finRange n).map fun i =>
      evalHomDepth3SPS ι (boolMults i) x * (x i ^ 2 - x i)).sum = 1

/-- Syntactic size of a `Depth3SPSIPSProof`. -/
def Depth3SPSIPSProof.size {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)} (π : Depth3SPSIPSProof R axioms) : Nat :=
  ((List.finRange axioms.length).map fun j => fullSizeDepth3SPS (π.axMults j)).sum +
  ((List.finRange n).map fun i => fullSizeDepth3SPS (π.boolMults i)).sum +
  axioms.length + n + 1

/-- Bounded product-degree predicate (`HasProdDegreeBound d`) across all multipliers of a
`Depth3SPSIPSProof`. -/
def Depth3SPSIPSProof.HasProdDegreeBound {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)} (π : Depth3SPSIPSProof R axioms) (d : Nat) : Prop :=
  (∀ j : Fin axioms.length, (π.axMults j).HasProdDegreeBound d) ∧
  (∀ i : Fin n, (π.boolMults i).HasProdDegreeBound d)

/-- Multilinearity predicate (`IsMultilinear`) across all multipliers of a `Depth3SPSIPSProof`
(allowing unbounded product degree). -/
def Depth3SPSIPSProof.IsMultilinear {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)} (π : Depth3SPSIPSProof R axioms) : Prop :=
  (∀ j : Fin axioms.length, IsMultilinearDepth3SPS (π.axMults j)) ∧
  (∀ i : Fin n, IsMultilinearDepth3SPS (π.boolMults i))

/-- Compile any `Depth3SPSIPSProof R axioms` into a general `LinearIPSProof R axioms`. -/
def Depth3SPSIPSProof.toLinearIPS {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)} (π : Depth3SPSIPSProof R axioms) :
    LinearIPSProof R axioms where
  axMults := (List.finRange axioms.length).map fun j => depth3SPSToAlgCircuit (π.axMults j)
  axLen := by simp
  boolMults := fun i => depth3SPSToAlgCircuit (π.boolMults i)
  sum_eq_one := by
    intro S _ ι x
    let axM : List (AlgCircuit R n) :=
      (List.finRange axioms.length).map fun j' => depth3SPSToAlgCircuit (π.axMults j')
    have h1 : ((List.finRange axioms.length).map fun j =>
        (axM[j.val]'(by simp [axM])).evalHom ι x *
          (axioms[j.val]'j.isLt).evalHom ι x) =
        ((List.finRange axioms.length).map fun j =>
          evalHomDepth3SPS ι (π.axMults j) x * (axioms[j.val]'j.isLt).evalHom ι x) := by
      apply List.map_congr_left
      intro j _
      let fr := List.finRange axioms.length
      have hj : fr[j.val]'(by simp [fr]) = j := Fin.ext (by simp [fr])
      have hax_eq : axM[j.val]'(by simp [axM]) = depth3SPSToAlgCircuit (π.axMults j) := by
        dsimp only [axM]
        rw [List.getElem_map]
        exact congrArg (fun k => depth3SPSToAlgCircuit (π.axMults k)) hj
      rw [hax_eq, (depth3SPSToAlgCircuit_spec (π.axMults j)).2 ι x]
    have h2 : ((List.finRange n).map fun i =>
        (depth3SPSToAlgCircuit (π.boolMults i)).evalHom ι x * (x i ^ 2 - x i)) =
        ((List.finRange n).map fun i =>
          evalHomDepth3SPS ι (π.boolMults i) x * (x i ^ 2 - x i)) := by
      apply List.map_congr_left
      intro i _
      rw [(depth3SPSToAlgCircuit_spec (π.boolMults i)).2 ι x]
    change ((List.finRange axioms.length).map fun j =>
        (axM[j.val]'(by simp [axM])).evalHom ι x *
          (axioms[j.val]'j.isLt).evalHom ι x).sum +
      ((List.finRange n).map fun i =>
        (depth3SPSToAlgCircuit (π.boolMults i)).evalHom ι x * (x i ^ 2 - x i)).sum = 1
    rw [h1, h2]
    exact π.sum_eq_one ι x

/-- Linear/bilinear size bound for `Depth3SPSIPSProof.toLinearIPS`. -/
theorem Depth3SPSIPSProof.toLinearIPS_size_le {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)} (π : Depth3SPSIPSProof R axioms) :
    π.toLinearIPS.size ≤ 3 * (n + 2) * π.size + 4 * (axioms.length + n + 1) := by
  have hgate : ∀ C : Depth3SPS R n,
      (depth3SPSToAlgCircuit C).numGates ≤ (3 * (n + 2)) * fullSizeDepth3SPS C + 3 := fun C => by
    have hsz := (depth3SPSToAlgCircuit_spec C).1
    change (depth3SPSToAlgCircuit C).gates.length + 1 ≤ _ at hsz
    change (depth3SPSToAlgCircuit C).gates.length ≤ _
    have hmul : 3 * fullSizeDepth3SPS C * (n + 2) = 3 * (n + 2) * fullSizeDepth3SPS C := by ring
    omega
  have hax : (((List.finRange axioms.length).map fun j =>
      depth3SPSToAlgCircuit (π.axMults j)).map AlgCircuit.numGates).sum ≤
      (3 * (n + 2)) * ((List.finRange axioms.length).map fun j => fullSizeDepth3SPS (π.axMults j)).sum +
        axioms.length * 3 := by
    rw [List.map_map]
    simpa [List.length_finRange, Function.comp_def] using
      list_map_sum_le_affine (List.finRange axioms.length)
        (fun j => (depth3SPSToAlgCircuit (π.axMults j)).numGates)
        (fun j => fullSizeDepth3SPS (π.axMults j))
        (3 * (n + 2)) 3 (fun j _ => hgate (π.axMults j))
  have hbl : sumSubNumGates (fun i : Fin n => depth3SPSToAlgCircuit (π.boolMults i)) ≤
      (3 * (n + 2)) * ((List.finRange n).map fun i => fullSizeDepth3SPS (π.boolMults i)).sum +
        n * 3 := by
    unfold sumSubNumGates
    simpa [List.length_finRange, Function.comp_def] using
      list_map_sum_le_affine (List.finRange n)
        (fun i => (depth3SPSToAlgCircuit (π.boolMults i)).numGates)
        (fun i => fullSizeDepth3SPS (π.boolMults i))
        (3 * (n + 2)) 3 (fun i _ => hgate (π.boolMults i))
  unfold LinearIPSProof.size Depth3SPSIPSProof.toLinearIPS Depth3SPSIPSProof.size
  dsimp only
  have hdist : 3 * (n + 2) * (((List.finRange axioms.length).map fun j =>
        fullSizeDepth3SPS (π.axMults j)).sum +
      ((List.finRange n).map fun i => fullSizeDepth3SPS (π.boolMults i)).sum +
        axioms.length + n + 1) =
      3 * (n + 2) * ((List.finRange axioms.length).map fun j =>
        fullSizeDepth3SPS (π.axMults j)).sum +
      3 * (n + 2) * ((List.finRange n).map fun i =>
        fullSizeDepth3SPS (π.boolMults i)).sum +
      3 * (n + 2) * (axioms.length + n + 1) := by ring
  omega

/-- Unconditional Boolean-cube soundness of `Depth3SPSIPSProof`. -/
theorem Depth3SPSIPSProof.sound {R : Type} [CommRing R] [Nontrivial R] {n : Nat}
    {axioms : List (AlgCircuit R n)} (π : Depth3SPSIPSProof R axioms) :
    ∀ x : Fin n → R, (∀ v : Fin n, x v ^ 2 - x v = 0) →
      ∃ j : Fin axioms.length, (axioms[j.val]'j.isLt).eval x ≠ 0 :=
  (linearIPSCircuitSystem R).sound π.toLinearIPS

/-- Unbounded-degree `ΣΠΣ-IPS_LIN` as a `CircuitProofSystem R`. -/
def spsIPSLinCircuitSystem (R : Type) [CommRing R] [Nontrivial R] : CircuitProofSystem R where
  Proof axioms := Depth3SPSIPSProof R axioms
  size π := π.size
  sound π := π.sound

/-- Product-degree-`d` `ΣΠΣ-IPS_LIN` as a `CircuitProofSystem R`. -/
def depth3SPSIPSLinCircuitSystem (R : Type) [CommRing R] [Nontrivial R] (d : Nat) :
    CircuitProofSystem R where
  Proof axioms := { π : Depth3SPSIPSProof R axioms // π.HasProdDegreeBound d }
  size π := π.1.size
  sound π := π.1.sound

/-- Unbounded-degree multilinear `ΣΠΣ-IPS_LIN` as a `CircuitProofSystem R`. -/
def multilinearSPSIPSLinCircuitSystem (R : Type) [CommRing R] [Nontrivial R] :
    CircuitProofSystem R where
  Proof axioms := { π : Depth3SPSIPSProof R axioms // π.IsMultilinear }
  size π := π.1.size
  sound π := π.1.sound

/-- Product-degree-`d` `ΣΠΣ-IPS_LIN` as a `CNFProofSystem`. -/
def depth3SPSIPSLinCNFSystem (R : Type) [CommRing R] [Nontrivial R] (d : Nat) : CNFProofSystem where
  Proof cnf := { π : Depth3SPSIPSProof R (cnfToPolySystem R cnf) // π.HasProdDegreeBound d }
  size π := π.1.size
  sound π := linearIPS_cnf_sound π.1.toLinearIPS

/-- Multilinear `ΣΠΣ-IPS_LIN` as a `CNFProofSystem`. -/
def multilinearSPSIPSLinCNFSystem (R : Type) [CommRing R] [Nontrivial R] : CNFProofSystem where
  Proof cnf := { π : Depth3SPSIPSProof R (cnfToPolySystem R cnf) // π.IsMultilinear }
  size π := π.1.size
  sound π := linearIPS_cnf_sound π.1.toLinearIPS

/-- General `IPS_LIN` polynomially simulates `ΣΠΣ-IPS_LIN` on arbitrary algebraic axioms. -/
theorem ips_lin_circuit_p_simulates_sps_ips_lin (R : Type) [CommRing R] [Nontrivial R] :
    PSimulatesCircuit (linearIPSCircuitSystem R) (spsIPSLinCircuitSystem R) := by
  refine ⟨10, 2, fun {n axioms} π => ⟨π.toLinearIPS, ?_⟩⟩
  have hle := π.toLinearIPS_size_le
  have hlen := list_length_le_sum_algCircuit_size axioms
  let Z : Nat := π.size + (axioms.map AlgCircuit.size).sum + n + 2
  have hnZ : n + 2 ≤ Z := by dsimp only [Z]; omega
  have hpZ : π.size ≤ Z := by dsimp only [Z]; omega
  have haxZ : axioms.length + n + 1 ≤ Z := by dsimp only [Z]; omega
  have hZ1 : 1 ≤ Z := by dsimp only [Z]; omega
  have hZ2 : Z ≤ Z ^ 2 := Nat.le_self_pow (by omega) Z
  calc π.toLinearIPS.size
      ≤ 3 * (n + 2) * π.size + 4 * (axioms.length + n + 1) := hle
    _ ≤ 3 * Z * Z + 4 * Z := Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hnZ) hpZ)
        (Nat.mul_le_mul_left 4 haxZ)
    _ ≤ 3 * Z ^ 2 + 4 * Z ^ 2 := by
        have : 3 * Z * Z = 3 * Z ^ 2 := by ring
        omega
    _ ≤ 10 * Z ^ 2 := by omega

/-- General `IPS_LIN` polynomially simulates product-degree-`d` `ΣΠΣ-IPS_LIN` on circuit axioms. -/
theorem ips_lin_circuit_p_simulates_depth3_d (R : Type) [CommRing R] [Nontrivial R] (d : Nat) :
    PSimulatesCircuit (linearIPSCircuitSystem R) (depth3SPSIPSLinCircuitSystem R d) := by
  rcases ips_lin_circuit_p_simulates_sps_ips_lin R with ⟨c, k, h⟩
  exact ⟨c, k, fun π => h π.1⟩

/-- General `IPS_LIN` polynomially simulates multilinear `ΣΠΣ-IPS_LIN` on circuit axioms. -/
theorem ips_lin_circuit_p_simulates_multilinear_sps (R : Type) [CommRing R] [Nontrivial R] :
    PSimulatesCircuit (linearIPSCircuitSystem R) (multilinearSPSIPSLinCircuitSystem R) := by
  rcases ips_lin_circuit_p_simulates_sps_ips_lin R with ⟨c, k, h⟩
  exact ⟨c, k, fun π => h π.1⟩

/-- General `IPS_LIN` polynomially simulates `depth3SPSIPSLinCNFSystem R d` on CNFs. -/
theorem ips_lin_p_simulates_depth3_sps_ips_lin (R : Type) [CommRing R] [Nontrivial R] (d : Nat) :
    PSimulates (linearIPSCNFSystem R) (depth3SPSIPSLinCNFSystem R d) := by
  refine ⟨10, 2, fun {n cnf} π => ⟨π.1.toLinearIPS, ?_⟩⟩
  have hle := π.1.toLinearIPS_size_le
  have hlen := cnfToPolySystem_length_le_cnfSize R cnf
  let Z : Nat := π.1.size + cnfSize cnf + n + 2
  have hnZ : n + 2 ≤ Z := by dsimp only [Z]; omega
  have hpZ : π.1.size ≤ Z := by dsimp only [Z]; omega
  have haxZ : (cnfToPolySystem R cnf).length + n + 1 ≤ Z := by dsimp only [Z]; omega
  have hZ1 : 1 ≤ Z := by dsimp only [Z]; omega
  have hZ2 : Z ≤ Z ^ 2 := Nat.le_self_pow (by omega) Z
  calc π.1.toLinearIPS.size
      ≤ 3 * (n + 2) * π.1.size + 4 * ((cnfToPolySystem R cnf).length + n + 1) := hle
    _ ≤ 3 * Z * Z + 4 * Z := Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hnZ) hpZ)
        (Nat.mul_le_mul_left 4 haxZ)
    _ ≤ 10 * Z ^ 2 := by
        have : 3 * Z * Z = 3 * Z ^ 2 := by ring
        omega

/-- General `IPS_LIN` polynomially simulates `multilinearSPSIPSLinCNFSystem R` on CNFs. -/
theorem ips_lin_p_simulates_multilinear_sps_ips_lin (R : Type) [CommRing R] [Nontrivial R] :
    PSimulates (linearIPSCNFSystem R) (multilinearSPSIPSLinCNFSystem R) := by
  refine ⟨10, 2, fun {n cnf} π => ⟨π.1.toLinearIPS, ?_⟩⟩
  have hle := π.1.toLinearIPS_size_le
  have hlen := cnfToPolySystem_length_le_cnfSize R cnf
  let Z : Nat := π.1.size + cnfSize cnf + n + 2
  have hnZ : n + 2 ≤ Z := by dsimp only [Z]; omega
  have hpZ : π.1.size ≤ Z := by dsimp only [Z]; omega
  have haxZ : (cnfToPolySystem R cnf).length + n + 1 ≤ Z := by dsimp only [Z]; omega
  have hZ1 : 1 ≤ Z := by dsimp only [Z]; omega
  have hZ2 : Z ≤ Z ^ 2 := Nat.le_self_pow (by omega) Z
  calc π.1.toLinearIPS.size
      ≤ 3 * (n + 2) * π.1.size + 4 * ((cnfToPolySystem R cnf).length + n + 1) := hle
    _ ≤ 3 * Z * Z + 4 * Z := Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hnZ) hpZ)
        (Nat.mul_le_mul_left 4 haxZ)
    _ ≤ 10 * Z ^ 2 := by
        have : 3 * Z * Z = 3 * Z ^ 2 := by ring
        omega

/-! ## Section 3: Hadamard Rank Closure & `Depth3SPS` Evaluation-Matrix Rank Bounds -/

private def kronLeft {r₁ r₂ : Nat} (p : Fin (r₁ * r₂)) : Fin r₁ :=
  ⟨p.val / r₂, Nat.div_lt_of_lt_mul (Nat.mul_comm r₁ r₂ ▸ p.isLt)⟩

private def kronRight {r₁ r₂ : Nat} (p : Fin (r₁ * r₂)) : Fin r₂ :=
  ⟨p.val % r₂, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h => by
    subst h; exact Nat.not_lt_zero _ p.isLt))⟩

private def kronProdEquiv (r₁ r₂ : Nat) : Fin r₁ × Fin r₂ ≃ Fin (r₁ * r₂) where
  toFun p := ⟨p.1.val * r₂ + p.2.val, by
    have h1 : p.1.val + 1 ≤ r₁ := p.1.isLt
    have h2 : p.2.val < r₂ := p.2.isLt
    calc p.1.val * r₂ + p.2.val < p.1.val * r₂ + r₂ := Nat.add_lt_add_left h2 _
      _ = (p.1.val + 1) * r₂ := by ring
      _ ≤ r₁ * r₂ := Nat.mul_le_mul_right r₂ h1⟩
  invFun i := (kronLeft i, kronRight i)
  left_inv p := by
    have hr₂ : 0 < r₂ := lt_of_le_of_lt (Nat.zero_le _) p.2.isLt
    ext
    · dsimp only [kronLeft]
      rw [Nat.mul_comm p.1.val r₂, Nat.mul_add_div hr₂, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
    · dsimp only [kronRight]
      rw [Nat.mul_comm p.1.val r₂, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv i := by
    apply Fin.ext
    dsimp only [kronLeft, kronRight]
    rw [Nat.mul_comm (i.val / r₂) r₂, Nat.div_add_mod]

private theorem hasFactorRank_zero {m k F : Type} [CommSemiring F] :
    HasFactorRank (0 : Matrix m k F) 0 := by
  refine ⟨fun q => Fin.elim0 q, fun q => Fin.elim0 q, ?_⟩
  simp

private theorem hasFactorRank_mono {m k F : Type} [CommSemiring F]
    {A : Matrix m k F} {r₁ r₂ : Nat} (h : HasFactorRank A r₁) (hle : r₁ ≤ r₂) :
    HasFactorRank A r₂ := by
  classical
  rcases h with ⟨u, v, hA⟩
  refine ⟨fun q => if hq : q.val < r₁ then u ⟨q.val, hq⟩ else fun _ => 0,
    fun q => if hq : q.val < r₁ then v ⟨q.val, hq⟩ else fun _ => 0, ?_⟩
  ext i j
  rw [hA]
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply]
  have hpush : (∑ q : Fin r₂,
      (if hq : q.val < r₁ then u ⟨q.val, hq⟩ else fun _ => 0) i *
      (if hq : q.val < r₁ then v ⟨q.val, hq⟩ else fun _ => 0) j) =
      ∑ q : Fin r₂,
        (if hq : q.val < r₁ then u ⟨q.val, hq⟩ i else 0) *
        (if hq : q.val < r₁ then v ⟨q.val, hq⟩ j else 0) := by
    apply Finset.sum_congr rfl; intro q _; by_cases hq : q.val < r₁ <;> simp [hq]
  rw [hpush]
  have hsplit : (∑ q : Fin r₂,
      (if hq : q.val < r₁ then u ⟨q.val, hq⟩ i else 0) *
      (if hq : q.val < r₁ then v ⟨q.val, hq⟩ j else 0)) =
      ∑ q : Fin r₁, u q i * v q j := by
    let e : Fin r₁ ⊕ Fin (r₂ - r₁) ≃ Fin r₂ :=
      { toFun := Sum.elim (fun q => ⟨q.val, by omega⟩) (fun q => ⟨r₁ + q.val, by omega⟩)
        invFun := fun q => if hq : q.val < r₁ then Sum.inl ⟨q.val, hq⟩
          else Sum.inr ⟨q.val - r₁, by omega⟩
        left_inv := fun s => by
          cases s with
          | inl a =>
              dsimp only [Sum.elim]
              split_ifs with h
              · rfl
              · exfalso; exact h a.isLt
          | inr b =>
              dsimp only [Sum.elim]
              split_ifs with h
              · exfalso; omega
              · congr 1; apply Fin.ext; dsimp; omega
        right_inv := fun q => by
          dsimp only
          split_ifs with hq
          · rfl
          · apply Fin.ext; dsimp; omega }
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    have h1 : (∑ x : Fin r₁,
        (if hq : (e (Sum.inl x)).val < r₁ then u ⟨(e (Sum.inl x)).val, hq⟩ i else 0) *
        (if hq : (e (Sum.inl x)).val < r₁ then v ⟨(e (Sum.inl x)).val, hq⟩ j else 0)) =
        ∑ q : Fin r₁, u q i * v q j := by
      apply Finset.sum_congr rfl; intro x _; simp [e, x.isLt]
    have h2 : (∑ x : Fin (r₂ - r₁),
        (if hq : (e (Sum.inr x)).val < r₁ then u ⟨(e (Sum.inr x)).val, hq⟩ i else 0) *
        (if hq : (e (Sum.inr x)).val < r₁ then v ⟨(e (Sum.inr x)).val, hq⟩ j else 0)) = 0 := by
      apply Finset.sum_eq_zero; intro x _; have hnot : ¬ (r₁ + x.val < r₁) := by omega
      simp [e, hnot]
    dsimp only [e] at h1 h2
    rw [h1, h2, add_zero]
  exact hsplit.symm

/-- Constructive `HasFactorRank` is preserved by matrix addition (`r₁ + r₂`). -/
theorem hasFactorRank_add {m k F : Type} [CommSemiring F]
    {A B : Matrix m k F} {r₁ r₂ : Nat}
    (hA : HasFactorRank A r₁) (hB : HasFactorRank B r₂) :
    HasFactorRank (A + B) (r₁ + r₂) := by
  rcases hA with ⟨u₁, v₁, rfl⟩
  rcases hB with ⟨u₂, v₂, rfl⟩
  refine ⟨fun q => if hq : q.val < r₁ then u₁ ⟨q.val, hq⟩ else u₂ ⟨q.val - r₁, by omega⟩,
    fun q => if hq : q.val < r₁ then v₁ ⟨q.val, hq⟩ else v₂ ⟨q.val - r₁, by omega⟩, ?_⟩
  let e : Fin r₁ ⊕ Fin r₂ ≃ Fin (r₁ + r₂) :=
    { toFun := Sum.elim (fun q => ⟨q.val, by omega⟩) (fun q => ⟨r₁ + q.val, by omega⟩)
      invFun := fun q => if hq : q.val < r₁ then Sum.inl ⟨q.val, hq⟩
        else Sum.inr ⟨q.val - r₁, by omega⟩
      left_inv := fun s => by
        cases s with
        | inl a =>
            dsimp only [Sum.elim]
            split_ifs with h
            · rfl
            · exfalso; exact h a.isLt
        | inr b =>
            dsimp only [Sum.elim]
            split_ifs with h
            · exfalso; omega
            · congr 1; apply Fin.ext; dsimp; omega
      right_inv := fun q => by
        dsimp only
        split_ifs with hq
        · rfl
        · apply Fin.ext; dsimp; omega }
  ext i j
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl; intro q _; simp [e, q.isLt]
  · apply Finset.sum_congr rfl; intro q _; have hnot : ¬ (r₁ + q.val < r₁) := by omega
    simp [e, hnot]

/-- Constructive `HasFactorRank` is preserved by scalar multiplication. -/
theorem hasFactorRank_smul {m k F : Type} [CommSemiring F]
    {A : Matrix m k F} {r : Nat} (c : F) (hA : HasFactorRank A r) :
    HasFactorRank (c • A) r := by
  rcases hA with ⟨u, v, rfl⟩
  refine ⟨fun q i => c * u q i, v, ?_⟩
  ext i j
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

/-- **Constructive Hadamard Product Rank Bound (`hasFactorRank_hadamard`):**
If `A` has factor rank `r₁` and `B` has factor rank `r₂`, their entrywise Hadamard product
`Matrix.of (fun u v => A u v * B u v)` has factor rank at most `r₁ * r₂`. -/
theorem hasFactorRank_hadamard {m k F : Type} [CommSemiring F]
    {A B : Matrix m k F} {r₁ r₂ : Nat}
    (hA : HasFactorRank A r₁) (hB : HasFactorRank B r₂) :
    HasFactorRank (Matrix.of fun i j => A i j * B i j) (r₁ * r₂) := by
  rcases hA with ⟨u₁, v₁, rfl⟩
  rcases hB with ⟨u₂, v₂, rfl⟩
  refine ⟨fun p i => u₁ (kronLeft p) i * u₂ (kronRight p) i,
    fun p j => v₁ (kronLeft p) j * v₂ (kronRight p) j, ?_⟩
  ext i j
  simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
  rw [← Equiv.sum_comp (kronProdEquiv r₁ r₂), Fintype.sum_prod_type]
  have hterm : ∀ (a : Fin r₁) (b : Fin r₂),
      (u₁ (kronLeft (kronProdEquiv r₁ r₂ (a, b))) i *
        u₂ (kronRight (kronProdEquiv r₁ r₂ (a, b))) i) *
      (v₁ (kronLeft (kronProdEquiv r₁ r₂ (a, b))) j *
        v₂ (kronRight (kronProdEquiv r₁ r₂ (a, b))) j) =
      (u₁ a i * v₁ a j) * (u₂ b i * v₂ b j) := by
    intro a b
    have hinv := (kronProdEquiv r₁ r₂).left_inv (a, b)
    have hL : kronLeft (kronProdEquiv r₁ r₂ (a, b)) = a := congrArg Prod.fst hinv
    have hR : kronRight (kronProdEquiv r₁ r₂ (a, b)) = b := congrArg Prod.snd hinv
    rw [hL, hR]
    ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Helper rewriting `evalMatrix` of a polynomial product as the Hadamard product of `evalMatrix`s. -/
theorem evalMatrix_mul {n t : Nat} {F : Type} [CommSemiring F]
    (σ : VarOrder n) (P Q : MvPolynomial (Fin n) F) :
    evalMatrix σ (t := t) (P * Q) =
      Matrix.of (fun u v => evalMatrix σ (t := t) P u v * evalMatrix σ (t := t) Q u v) := by
  ext u v; simp [evalMatrix]

/-- Predicate: `LinearForm L` touches no suffix variable (`k.val ≥ t`) under ordering `σ`. -/
def linearFormIsLeft {R : Type} [Zero R] [DecidableEq R] {n : Nat}
    (σ : VarOrder n) (t : Nat) (L : LinearForm R n) : Bool :=
  (List.finRange n).all fun k => decide (k.val < t) || decide (L.coeffs (σ.posToVar k) = 0)

/-- Predicate: `LinearForm L` touches no prefix variable (`k.val < t`) under ordering `σ`. -/
def linearFormIsRight {R : Type} [Zero R] [DecidableEq R] {n : Nat}
    (σ : VarOrder n) (t : Nat) (L : LinearForm R n) : Bool :=
  (List.finRange n).all fun k => decide (t ≤ k.val) || decide (L.coeffs (σ.posToVar k) = 0)

/-- Predicate: `LinearForm L` touches both prefix (`k.val < t`) and suffix (`k.val ≥ t`)
variables under ordering `σ`. -/
def linearFormIsMixed {R : Type} [Zero R] [DecidableEq R] {n : Nat}
    (σ : VarOrder n) (t : Nat) (L : LinearForm R n) : Bool :=
  !linearFormIsLeft σ t L && !linearFormIsRight σ t L

/-- Number of `(σ, t)`-mixed factors inside a `Depth3ProdGate`. -/
def mixedFactorCount {R : Type} [Zero R] [DecidableEq R] {n : Nat}
    (σ : VarOrder n) (t : Nat) (G : Depth3ProdGate R n) : Nat :=
  (G.factors.filter (linearFormIsMixed σ t)).length

private theorem linearForm_eval_split {F : Type} [CommRing F] {n t : Nat}
    (σ : VarOrder n) (L : LinearForm F n) (u : Fin (2 ^ t)) (v : Fin (2 ^ (n - t))) :
    MvPolynomial.eval (combineSplitAssign (F := F) σ u v) L.toMvPoly =
      (L.const + ∑ k : Fin n, if k.val < t then
        L.coeffs (σ.posToVar k) * (if (u.val / 2 ^ k.val) % 2 = 1 then 1 else 0) else 0) +
      (∑ k : Fin n, if t ≤ k.val then
        L.coeffs (σ.posToVar k) * (if (v.val / 2 ^ (k.val - t)) % 2 = 1 then 1 else 0) else 0) := by
  simp only [LinearForm.toMvPoly, map_add, MvPolynomial.eval_C, map_sum, map_mul,
    MvPolynomial.eval_X]
  let e : Fin n ≃ Fin n :=
    { toFun := σ.posToVar
      invFun := σ.varToPos
      left_inv := σ.left_inv
      right_inv := σ.right_inv }
  rw [← Equiv.sum_comp e]
  have hsum_split : (∑ k : Fin n, L.coeffs (σ.posToVar k) *
      combineSplitAssign (F := F) σ u v (σ.posToVar k)) =
      (∑ k : Fin n, if k.val < t then
        L.coeffs (σ.posToVar k) * (if (u.val / 2 ^ k.val) % 2 = 1 then 1 else 0) else 0) +
      (∑ k : Fin n, if t ≤ k.val then
        L.coeffs (σ.posToVar k) * (if (v.val / 2 ^ (k.val - t)) % 2 = 1 then 1 else 0) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k.val < t
    · have hnot : ¬ (t ≤ k.val) := by omega
      simp [hk, hnot, combineSplitAssign_prefix σ u v k hk]
    · have hge : t ≤ k.val := by omega
      simp [hk, hge, combineSplitAssign_suffix σ u v k hge]
  dsimp only [e]
  simp only [Equiv.coe_fn_mk]
  rw [hsum_split]
  ring

/-- Every `LinearForm F n` has `evalMatrix` factor rank at most `2` under any `(σ, t)` split. -/
theorem evalMatrix_linearForm_hasFactorRank_two {F : Type} [CommRing F] {n t : Nat}
    (σ : VarOrder n) (L : LinearForm F n) :
    HasFactorRank (evalMatrix σ (t := t) L.toMvPoly) 2 := by
  let leftVal (u : Fin (2 ^ t)) : F :=
    L.const + ∑ k : Fin n, if k.val < t then
      L.coeffs (σ.posToVar k) * (if (u.val / 2 ^ k.val) % 2 = 1 then 1 else 0) else 0
  let rightVal (v : Fin (2 ^ (n - t))) : F :=
    ∑ k : Fin n, if t ≤ k.val then
      L.coeffs (σ.posToVar k) * (if (v.val / 2 ^ (k.val - t)) % 2 = 1 then 1 else 0) else 0
  refine ⟨fun q => if q.val = 0 then leftVal else fun _ => 1,
    fun q => if q.val = 0 then fun _ => 1 else rightVal, ?_⟩
  ext u v
  simp only [evalMatrix, Matrix.of_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    Fin.sum_univ_two, Fin.val_zero, Fin.val_one, ↓reduceIte, mul_one]
  norm_num
  exact linearForm_eval_split σ L u v

/-- A left-only `LinearForm` has `evalMatrix` factor rank at most `1`. -/
theorem evalMatrix_linearForm_hasFactorRank_one_of_left {F : Type} [CommRing F] {n t : Nat}
    (σ : VarOrder n) {L : LinearForm F n} [DecidableEq F]
    (hL : linearFormIsLeft σ t L = true) :
    HasFactorRank (evalMatrix σ (t := t) L.toMvPoly) 1 := by
  let leftVal (u : Fin (2 ^ t)) : F :=
    L.const + ∑ k : Fin n, if k.val < t then
      L.coeffs (σ.posToVar k) * (if (u.val / 2 ^ k.val) % 2 = 1 then 1 else 0) else 0
  refine ⟨fun _ => leftVal, fun _ _ => 1, ?_⟩
  ext u v
  simp only [evalMatrix, Matrix.of_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, mul_one]
  rw [linearForm_eval_split]
  have hzero : (∑ k : Fin n, if t ≤ k.val then
      L.coeffs (σ.posToVar k) * (if (v.val / 2 ^ (k.val - t)) % 2 = 1 then 1 else 0) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : t ≤ k.val
    · unfold linearFormIsLeft at hL
      have hmem := (List.all_eq_true.mp hL) k (List.mem_finRange k)
      have hnot : ¬ (k.val < t) := by omega
      simp only [Bool.or_eq_true, decide_eq_true_eq, hnot, false_or] at hmem
      simp [hk, hmem]
    · simp [hk]
  rw [hzero, add_zero]

/-- A right-only `LinearForm` has `evalMatrix` factor rank at most `1`. -/
theorem evalMatrix_linearForm_hasFactorRank_one_of_right {F : Type} [CommRing F] {n t : Nat}
    (σ : VarOrder n) {L : LinearForm F n} [DecidableEq F]
    (hR : linearFormIsRight σ t L = true) :
    HasFactorRank (evalMatrix σ (t := t) L.toMvPoly) 1 := by
  let rightVal (v : Fin (2 ^ (n - t))) : F :=
    L.const + ∑ k : Fin n, if t ≤ k.val then
      L.coeffs (σ.posToVar k) * (if (v.val / 2 ^ (k.val - t)) % 2 = 1 then 1 else 0) else 0
  refine ⟨fun _ _ => 1, fun _ => rightVal, ?_⟩
  ext u v
  simp only [evalMatrix, Matrix.of_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul]
  rw [linearForm_eval_split]
  have hzero : (∑ k : Fin n, if k.val < t then
      L.coeffs (σ.posToVar k) * (if (u.val / 2 ^ k.val) % 2 = 1 then 1 else 0) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k.val < t
    · unfold linearFormIsRight at hR
      have hmem := (List.all_eq_true.mp hR) k (List.mem_finRange k)
      have hnot : ¬ (t ≤ k.val) := by omega
      simp only [Bool.or_eq_true, decide_eq_true_eq, hnot, false_or] at hmem
      simp [hk, hmem]
    · simp [hk]
  rw [hzero, add_zero]

/-- Unified factor rank for any `LinearForm`: `1` if non-mixed, `2` if mixed. -/
theorem evalMatrix_linearForm_hasFactorRank_mixed {F : Type} [CommRing F] [DecidableEq F]
    {n t : Nat} (σ : VarOrder n) (L : LinearForm F n) :
    HasFactorRank (evalMatrix σ (t := t) L.toMvPoly) (if linearFormIsMixed σ t L then 2 else 1) := by
  cases hM : linearFormIsMixed σ t L
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hor : linearFormIsLeft σ t L = true ∨ linearFormIsRight σ t L = true := by
      unfold linearFormIsMixed at hM
      cases hl : linearFormIsLeft σ t L <;> cases hr : linearFormIsRight σ t L <;> simp_all
    rcases hor with hl | hr
    · exact evalMatrix_linearForm_hasFactorRank_one_of_left σ hl
    · exact evalMatrix_linearForm_hasFactorRank_one_of_right σ hr
  · simp only [↓reduceIte]
    exact evalMatrix_linearForm_hasFactorRank_two σ L

/-- Constructive factor rank `2 ^ G.factors.length` for any `Depth3ProdGate` at any `(σ, t)`. -/
theorem evalMatrix_depth3ProdGate_hasFactorRank {F : Type} [CommRing F] {n t : Nat}
    (σ : VarOrder n) (G : Depth3ProdGate F n) :
    HasFactorRank (evalMatrix σ (t := t) G.toMvPoly) (2 ^ G.factors.length) := by
  have hprod : ∀ Ls : List (LinearForm F n),
      HasFactorRank (evalMatrix σ (t := t) (Ls.map LinearForm.toMvPoly).prod) (2 ^ Ls.length) := by
    intro Ls
    induction Ls with
    | nil =>
        simp only [List.length_nil, pow_zero]
        refine ⟨fun _ _ => 1, fun _ _ => 1, ?_⟩
        ext u v
        simp [evalMatrix, Matrix.vecMulVec_apply]
    | cons L Ls ih =>
        rw [List.map_cons, List.prod_cons, evalMatrix_mul]
        have hL := evalMatrix_linearForm_hasFactorRank_two (t := t) σ L
        have hmul := hasFactorRank_hadamard hL ih
        have hpow : 2 * 2 ^ Ls.length = 2 ^ (L :: Ls).length := by
          rw [List.length_cons, pow_succ']
        rwa [hpow] at hmul
  have hsc : evalMatrix σ (t := t) G.toMvPoly =
      G.coeff • evalMatrix σ (t := t) (G.factors.map LinearForm.toMvPoly).prod := by
    ext u v; simp [Depth3ProdGate.toMvPoly, evalMatrix]
  rw [hsc]
  exact hasFactorRank_smul G.coeff (hprod G.factors)

/-- Constructive factor rank `2 ^ mixedFactorCount σ t G` for any `Depth3ProdGate` at `(σ, t)`
without needing any product-degree bound. -/
theorem evalMatrix_depth3ProdGate_mixed_hasFactorRank {F : Type} [CommRing F] [DecidableEq F]
    {n t : Nat} (σ : VarOrder n) (G : Depth3ProdGate F n) :
    HasFactorRank (evalMatrix σ (t := t) G.toMvPoly) (2 ^ mixedFactorCount σ t G) := by
  have hprod : ∀ Ls : List (LinearForm F n),
      HasFactorRank (evalMatrix σ (t := t) (Ls.map LinearForm.toMvPoly).prod)
        (2 ^ (Ls.filter (linearFormIsMixed σ t)).length) := by
    intro Ls
    induction Ls with
    | nil =>
        simp only [List.filter_nil, List.length_nil, pow_zero]
        refine ⟨fun _ _ => 1, fun _ _ => 1, ?_⟩
        ext u v
        simp [evalMatrix, Matrix.vecMulVec_apply]
    | cons L Ls ih =>
        rw [List.map_cons, List.prod_cons, evalMatrix_mul]
        have hL := evalMatrix_linearForm_hasFactorRank_mixed (t := t) σ L
        have hmul := hasFactorRank_hadamard hL ih
        rw [List.filter_cons]
        cases hm : linearFormIsMixed σ t L
        · simp only [hm, Bool.false_eq_true, ↓reduceIte, one_mul] at hmul ⊢
          exact hmul
        · simp only [hm, ↓reduceIte] at hmul
          have hpow : 2 * 2 ^ (Ls.filter (linearFormIsMixed σ t)).length =
              2 ^ (L :: Ls.filter (linearFormIsMixed σ t)).length := by
            rw [List.length_cons, pow_succ']
          simpa [hm, hpow] using hmul
  have hsc : evalMatrix σ (t := t) G.toMvPoly =
      G.coeff • evalMatrix σ (t := t) (G.factors.map LinearForm.toMvPoly).prod := by
    ext u v; simp [Depth3ProdGate.toMvPoly, evalMatrix]
  rw [hsc]
  exact hasFactorRank_smul G.coeff (hprod G.factors)

/-- **Bounded-Degree `ΣΠΣ` Evaluation-Matrix Rank Bound (`depth3SPS_evalMatrix_rank_le`):**
For any `Depth3SPS F n` circuit `C` with product-degree bound `d`, under **every** variable order
`σ` and cut `t`, `(evalMatrix σ (t := t) C.toMvPoly).rank ≤ C.size * 2 ^ d`. -/
theorem depth3SPS_evalMatrix_rank_le {F : Type} [Field F] {n d : Nat} (t : Nat)
    (σ : VarOrder n) {C : Depth3SPS F n} (hdeg : C.HasProdDegreeBound d) :
    (evalMatrix σ (t := t) C.toMvPoly).rank ≤ C.size * 2 ^ d := by
  have hgen : ∀ Gs : List (Depth3ProdGate F n),
      (∀ G ∈ Gs, G.factors.length ≤ d) →
      (evalMatrix σ (t := t) (Gs.map Depth3ProdGate.toMvPoly).sum).rank ≤ Gs.length * 2 ^ d := by
    intro Gs hGs
    induction Gs with
    | nil =>
        have hz : evalMatrix σ (t := t) (0 : MvPolynomial (Fin n) F) = 0 := by
          ext u v; simp [evalMatrix]
        simp [hz]
    | cons G Gs ih =>
        simp only [List.map_cons, List.sum_cons, evalMatrix_add, List.length_cons, Nat.succ_mul]
        have hadd := matrix_rank_add_le
          (evalMatrix σ (t := t) G.toMvPoly)
          (evalMatrix σ (t := t) (Gs.map Depth3ProdGate.toMvPoly).sum)
        have hG : (evalMatrix σ (t := t) G.toMvPoly).rank ≤ 2 ^ d := by
          have hr := Matrix.rank_le_of_hasFactorRank (evalMatrix_depth3ProdGate_hasFactorRank (t := t) σ G)
          have hpow : 2 ^ G.factors.length ≤ 2 ^ d :=
            Nat.pow_le_pow_right (by omega) (hGs G List.mem_cons_self)
          exact le_trans hr hpow
        have htl := ih (fun G' hG' => hGs G' (List.mem_cons_of_mem G hG'))
        omega
  exact hgen C.gates hdeg

/-- **Unbounded-Degree `ΣΠΣ` Mixed-Factor Evaluation-Matrix Rank Bound
(`multilinearSPS_evalMatrix_rank_le`):**
Under every variable ordering `σ` and cut `t`, for **any** `C : Depth3SPS F n` (regardless of
product degree), `(evalMatrix σ (t := t) C.toMvPoly).rank ≤ ∑ G ∈ C.gates, 2 ^ mixedFactorCount σ t G`. -/
theorem multilinearSPS_evalMatrix_rank_le {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (t : Nat) (σ : VarOrder n) (C : Depth3SPS F n) :
    (evalMatrix σ (t := t) C.toMvPoly).rank ≤
      (C.gates.map fun G => 2 ^ mixedFactorCount σ t G).sum := by
  have hgen : ∀ Gs : List (Depth3ProdGate F n),
      (evalMatrix σ (t := t) (Gs.map Depth3ProdGate.toMvPoly).sum).rank ≤
        (Gs.map fun G => 2 ^ mixedFactorCount σ t G).sum := by
    intro Gs
    induction Gs with
    | nil =>
        have hz : evalMatrix σ (t := t) (0 : MvPolynomial (Fin n) F) = 0 := by
          ext u v; simp [evalMatrix]
        simp [hz]
    | cons G Gs ih =>
        simp only [List.map_cons, List.sum_cons, evalMatrix_add]
        have hadd := matrix_rank_add_le
          (evalMatrix σ (t := t) G.toMvPoly)
          (evalMatrix σ (t := t) (Gs.map Depth3ProdGate.toMvPoly).sum)
        have hG := Matrix.rank_le_of_hasFactorRank
          (evalMatrix_depth3ProdGate_mixed_hasFactorRank (t := t) σ G)
        omega
  exact hgen C.gates

/-! ## Section 4: FSTW Functional Lower Bound Method & Rank Transfer Theorems -/

/-- Canonical multilinear Boolean indicator polynomial `∏_i (x_i if a_i else 1 - x_i)` on
`{0, 1}^n`. -/
noncomputable def boolIndicator {F : Type} [CommRing F] {n : Nat} (a : Fin n → Bool) :
    MvPolynomial (Fin n) F :=
  ∏ i : Fin n, if a i then MvPolynomial.X i else 1 - MvPolynomial.X i

/-- Exact `{0, 1}^n` indicator property of `boolIndicator`. -/
theorem boolIndicator_eval_boolVec {F : Type} [CommRing F] {n : Nat} (a b : Fin n → Bool) :
    MvPolynomial.eval (boolVec (F := F) b) (boolIndicator (F := F) a) =
      if b = a then (1 : F) else 0 := by
  unfold boolIndicator
  simp only [map_prod]
  by_cases hba : b = a
  · subst hba
    simp only [↓reduceIte]
    apply Finset.prod_eq_one
    intro i _
    cases ha : b i <;> simp [boolVec, ha]
  · have hex : ∃ i : Fin n, b i ≠ a i := by
      by_contra hnone; push Not at hnone; exact hba (funext hnone)
    obtain ⟨i₀, hi₀⟩ := hex
    simp only [hba, ↓reduceIte]
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    cases hb : b i₀ <;> cases ha : a i₀ <;> simp_all [boolVec]

/-- **Canonical Boolean Functional-Inverse Polynomial (`invBoolPoly f`):**
Multilinear polynomial on `Fin n` taking exact value `(f.eval (boolVec a))⁻¹` at every Boolean
assignment `boolVec a : Fin n → F`. -/
noncomputable def invBoolPoly {F : Type} [Field F] {n : Nat} (f : AlgCircuit F n) :
    MvPolynomial (Fin n) F :=
  ∑ a : Fin n → Bool, MvPolynomial.C (f.eval (boolVec a))⁻¹ * boolIndicator a

/-- For every Boolean assignment `a : Fin n → Bool`, `invBoolPoly f` evaluates at `boolVec a` to
`(f.eval (boolVec a))⁻¹`. -/
@[simp] theorem invBoolPoly_eval_boolVec {F : Type} [Field F] {n : Nat}
    (f : AlgCircuit F n) (a : Fin n → Bool) :
    MvPolynomial.eval (boolVec a) (invBoolPoly f) = (f.eval (boolVec a))⁻¹ := by
  classical
  unfold invBoolPoly
  simp only [map_sum, map_mul, MvPolynomial.eval_C, boolIndicator_eval_boolVec,
    mul_ite, mul_one, mul_zero]
  simp

/-- **Core FSTW Functional Identity for Single-Axiom `LinearIPSProof`:**
If `f : AlgCircuit F n` never vanishes on `{0, 1}^n`, then the primary axiom multiplier of **any**
`π : LinearIPSProof F [f]` computes `(f.eval (boolVec a))⁻¹` everywhere on `{0, 1}^n`. -/
theorem fstw_linear_ips_single_axiom_bool_eval {F : Type} [Field F] {n : Nat}
    {f : AlgCircuit F n} (_hnonvan : ∀ a : Fin n → Bool, f.eval (boolVec a) ≠ 0)
    (π : LinearIPSProof F [f]) (a : Fin n → Bool) :
    (π.axMults[0]'(by rw [π.axLen]; simp)).eval (boolVec a) = (f.eval (boolVec a))⁻¹ := by
  have hsum := π.sum_eq_one (RingHom.id F) (boolVec a)
  have hbool : ((List.finRange n).map fun i =>
      (π.boolMults i).evalHom (RingHom.id F) (boolVec a) *
        (boolVec (F := F) a i ^ 2 - boolVec (F := F) a i)).sum = 0 := by
    apply List.sum_eq_zero; intro s hs; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs
    have hi : boolVec (F := F) a i ^ 2 - boolVec (F := F) a i = 0 := by
      cases a i <;> simp [boolVec]
    rw [hi, mul_zero]
  have hfin1 : List.finRange ([f] : List (AlgCircuit F n)).length = [⟨0, by simp⟩] := by
    simp [List.finRange_succ]
  rw [hbool, add_zero, hfin1] at hsum
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
  change (π.axMults[0]'(by rw [π.axLen]; simp)).eval (boolVec a) * f.eval (boolVec a) = 1 at hsum
  exact eq_inv_of_mul_eq_one_left hsum

/-- Extend a Boolean assignment `b : Fin m → Bool` along active strictly-monotone order positions
`pos : Fin m → Fin n`, sub-order `subOrder : VarOrder m`, parent order `σ : VarOrder n`, and a
Boolean-valued fixing vector `fixBool : Fin n → Bool` into a full Boolean tuple `Fin n → Bool`. -/
def extendBoolFromPos {n m : Nat} (σ : VarOrder n) (subOrder : VarOrder m)
    (pos : Fin m → Fin n) (fixBool : Fin n → Bool) (b : Fin m → Bool) : Fin n → Bool :=
  fun v =>
    match (List.finRange m).find? (fun k => decide (pos k = σ.varToPos v)) with
    | some k => b (subOrder.posToVar k)
    | none => fixBool v

private theorem extendBoolFromPos_active {n m : Nat} (σ : VarOrder n) (subOrder : VarOrder m)
    (pos : Fin m → Fin n) (hmono : ∀ j₁ j₂ : Fin m, j₁.val < j₂.val → (pos j₁).val < (pos j₂).val)
    (fixBool : Fin n → Bool) (b : Fin m → Bool) (k : Fin m) :
    extendBoolFromPos σ subOrder pos fixBool b (σ.posToVar (pos k)) = b (subOrder.posToVar k) := by
  have hinj : Function.Injective pos := fun a b hab => by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · have := hmono a b hlt; rw [hab] at this; omega
    · have := hmono b a hgt; rw [hab] at this; omega
  unfold extendBoolFromPos
  rw [σ.left_inv]
  cases hfind : (List.finRange m).find? (fun k' => decide (pos k' = pos k)) with
  | some k' =>
      have hk' : pos k' = pos k :=
        of_decide_eq_true (List.find?_some (p := fun k' => decide (pos k' = pos k)) hfind)
      have heq : k' = k := hinj hk'
      subst heq
      rfl
  | none =>
      have hnone := List.find?_eq_none.mp hfind k (List.mem_finRange k)
      simp at hnone

private theorem extendBoolFromPos_inactive {n m : Nat} (σ : VarOrder n) (subOrder : VarOrder m)
    (pos : Fin m → Fin n) (fixBool : Fin n → Bool) (b : Fin m → Bool)
    (p : Fin n) (hp : ∀ k : Fin m, pos k ≠ p) :
    extendBoolFromPos σ subOrder pos fixBool b (σ.posToVar p) = fixBool (σ.posToVar p) := by
  unfold extendBoolFromPos
  rw [σ.left_inv]
  have hnone : (List.finRange m).find? (fun k => decide (pos k = p)) = none := by
    rw [List.find?_eq_none]
    intro k _
    simp [hp k]
  rw [hnone]

/-- **FSTW Rank Transfer for `ROABP-IPS_LIN` (No Restriction):**
For any single Boolean-nonvanishing axiom `[f]`, any `π : ROABPIPSProof F [f]`, and any cut `t`,
the evaluation matrix of `invBoolPoly f` under the primary multiplier's ordering `B.order` has
rank at most `B.width ≤ π.size`. -/
theorem fstw_roabp_ips_evalMatrix_rank_le {F : Type} [Field F] {n : Nat}
    {f : AlgCircuit F n} (_hnonvan : ∀ a : Fin n → Bool, f.eval (boolVec a) ≠ 0)
    (π : ROABPIPSProof F [f]) (t : Nat) :
    (evalMatrix (π.axMults ⟨0, by simp⟩).order (t := t) (invBoolPoly f)).rank ≤
      (π.axMults ⟨0, by simp⟩).width ∧
    (π.axMults ⟨0, by simp⟩).width ≤ π.size := by
  let B := π.axMults ⟨0, by simp⟩
  have hagree : ∀ a : Fin n → Bool,
      MvPolynomial.eval (boolVec a) (invBoolPoly f) = MvPolynomial.eval (boolVec a) B.toMvPoly := by
    intro a
    rw [invBoolPoly_eval_boolVec, B.eval_toMvPoly]
    have hsum := π.sum_eq_one (RingHom.id F) (boolVec a)
    have hbool : ((List.finRange n).map fun i =>
        (π.boolMults i).evalHom (RingHom.id F) (boolVec a) *
          (boolVec (F := F) a i ^ 2 - boolVec (F := F) a i)).sum = 0 := by
      apply List.sum_eq_zero; intro s hs; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs
      have hi : boolVec (F := F) a i ^ 2 - boolVec (F := F) a i = 0 := by
        cases a i <;> simp [boolVec]
      rw [hi, mul_zero]
    have hfin1 : List.finRange ([f] : List (AlgCircuit F n)).length = [⟨0, by simp⟩] := by
      simp [List.finRange_succ]
    rw [hbool, add_zero, hfin1] at hsum
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
    exact (eq_inv_of_mul_eq_one_left hsum).symm
  have hrank := nisan_roabp_width_ge_evalMatrix_rank B t hagree
  have hw_sz : B.width ≤ π.size := by
    have h1 := B.width_le_size.2
    have hfin1 : List.finRange ([f] : List (AlgCircuit F n)).length = [⟨0, by simp⟩] := by
      simp [List.finRange_succ]
    have hpi : B.size ≤ π.size := by
      unfold ROABPIPSProof.size
      rw [hfin1]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      dsimp only [B]
      omega
    exact le_trans h1 hpi
  exact ⟨hrank, hw_sz⟩

/-- **FSTW Universal Order-Preserving Restriction Rank Transfer for `ROABP-IPS_LIN`:**
Given any `π : ROABPIPSProof F [f]`, let `σ := (π.axMults ⟨0, _⟩).order`. For **any** strictly
monotone active position map `pos : Fin m → Fin n`, any target sub-ordering `subOrder : VarOrder m`,
any Boolean fixing `fixBool : Fin n → Bool`, and any cut `t`, if `g : AlgCircuit F m` agrees with
the restricted axiom `f` on `{0, 1}^m`, then:
`(evalMatrix subOrder (t := t) (invBoolPoly g)).rank ≤ (π.axMults ⟨0, _⟩).width ≤ π.size`. -/
theorem fstw_roabp_ips_restrict_evalMatrix_rank_le {F : Type} [Field F] {n m : Nat}
    {f : AlgCircuit F n} (hnonvan : ∀ a : Fin n → Bool, f.eval (boolVec a) ≠ 0)
    (π : ROABPIPSProof F [f])
    (subOrder : VarOrder m) (pos : Fin m → Fin n)
    (hmono : ∀ j₁ j₂ : Fin m, j₁.val < j₂.val → (pos j₁).val < (pos j₂).val)
    (fixBool : Fin n → Bool) (g : AlgCircuit F m)
    (hg : ∀ b : Fin m → Bool,
      g.eval (boolVec b) =
        f.eval (boolVec (extendBoolFromPos (π.axMults ⟨0, by simp⟩).order subOrder pos fixBool b)))
    (t : Nat) :
    (evalMatrix subOrder (t := t) (invBoolPoly g)).rank ≤ (π.axMults ⟨0, by simp⟩).width ∧
    (π.axMults ⟨0, by simp⟩).width ≤ π.size := by
  let B := π.axMults ⟨0, by simp⟩
  let B' := B.restrict subOrder pos (boolVec fixBool)
  have hagree : ∀ b : Fin m → Bool,
      MvPolynomial.eval (boolVec b) (invBoolPoly g) = MvPolynomial.eval (boolVec b) B'.toMvPoly := by
    intro b
    rw [invBoolPoly_eval_boolVec, B'.eval_toMvPoly, hg b]
    let a := extendBoolFromPos B.order subOrder pos fixBool b
    have hres : B'.eval (boolVec b) = B.eval (boolVec a) := by
      dsimp only [B', ROABP.eval]
      refine ROABP.evalHom_restrict B subOrder pos hmono (boolVec fixBool) (RingHom.id F)
        (boolVec b) (boolVec a) ?_ ?_
      · intro k
        dsimp only [a]
        simp only [boolVec]
        rw [extendBoolFromPos_active B.order subOrder pos hmono fixBool b k]
      · intro p hp
        dsimp only [a]
        simp only [boolVec]
        rw [extendBoolFromPos_inactive B.order subOrder pos fixBool b p hp]
        rfl
    rw [hres]
    have hsum := π.sum_eq_one (RingHom.id F) (boolVec a)
    have hbool : ((List.finRange n).map fun i =>
        (π.boolMults i).evalHom (RingHom.id F) (boolVec a) *
          (boolVec (F := F) a i ^ 2 - boolVec (F := F) a i)).sum = 0 := by
      apply List.sum_eq_zero; intro s hs; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs
      have hi : boolVec (F := F) a i ^ 2 - boolVec (F := F) a i = 0 := by
        cases a i <;> simp [boolVec]
      rw [hi, mul_zero]
    have hfin1 : List.finRange ([f] : List (AlgCircuit F n)).length = [⟨0, by simp⟩] := by
      simp [List.finRange_succ]
    rw [hbool, add_zero, hfin1] at hsum
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
    exact (eq_inv_of_mul_eq_one_left hsum).symm
  have hrank := nisan_roabp_width_ge_evalMatrix_rank B' t hagree
  change (evalMatrix subOrder (t := t) (invBoolPoly g)).rank ≤ B.width at hrank
  have hw_sz := (fstw_roabp_ips_evalMatrix_rank_le hnonvan π 0).2
  exact ⟨hrank, hw_sz⟩

/-- Extend a Boolean assignment `b : Fin m → Bool` along an injective variable map
`active : Fin m → Fin n` and a Boolean fixing `fixBool : Fin n → Bool`. -/
def extendBoolFromMap {n m : Nat} (active : Fin m → Fin n) (fixBool : Fin n → Bool)
    (b : Fin m → Bool) : Fin n → Bool :=
  fun v =>
    match (List.finRange m).find? (fun j => decide (active j = v)) with
    | some j => b j
    | none => fixBool v

private theorem extendBoolFromMap_active {n m : Nat} (active : Fin m → Fin n)
    (hinj : Function.Injective active) (fixBool : Fin n → Bool) (b : Fin m → Bool) (j : Fin m) :
    extendBoolFromMap active fixBool b (active j) = b j := by
  unfold extendBoolFromMap
  cases hfind : (List.finRange m).find? (fun j' => decide (active j' = active j)) with
  | some j' =>
      have hj' : active j' = active j :=
        of_decide_eq_true (List.find?_some (p := fun j' => decide (active j' = active j)) hfind)
      have heq : j' = j := hinj hj'
      subst heq
      rfl
  | none =>
      have hnone := List.find?_eq_none.mp hfind j (List.mem_finRange j)
      simp at hnone

private theorem extendBoolFromMap_inactive {n m : Nat} (active : Fin m → Fin n)
    (fixBool : Fin n → Bool) (b : Fin m → Bool) (v : Fin n) (hv : ∀ j : Fin m, active j ≠ v) :
    extendBoolFromMap active fixBool b v = fixBool v := by
  unfold extendBoolFromMap
  have hnone : (List.finRange m).find? (fun j => decide (active j = v)) = none := by
    rw [List.find?_eq_none]; intro j _; simp [hv j]
  rw [hnone]

private theorem depth3_ips_single_axiom_restrict_agree {F : Type} [Field F] {n m : Nat}
    {f : AlgCircuit F n} (_hnonvan : ∀ a : Fin n → Bool, f.eval (boolVec a) ≠ 0)
    (π : Depth3SPSIPSProof F [f])
    (active : Fin m → Fin n) (hinj : Function.Injective active)
    (fixBool : Fin n → Bool) (g : AlgCircuit F m)
    (hg : ∀ b : Fin m → Bool,
      g.eval (boolVec b) = f.eval (boolVec (extendBoolFromMap active fixBool b))) :
    let C' := restrictDepth3SPS active (boolVec fixBool) (π.axMults ⟨0, by simp⟩)
    ∀ b : Fin m → Bool,
      MvPolynomial.eval (boolVec b) (invBoolPoly g) = MvPolynomial.eval (boolVec b) C'.toMvPoly := by
  intro C' b
  rw [invBoolPoly_eval_boolVec, eval_depth3SPS_toMvPoly, hg b]
  let a := extendBoolFromMap active fixBool b
  have hres : evalDepth3SPS C' (boolVec b) =
      evalDepth3SPS (π.axMults ⟨0, by simp⟩) (boolVec a) := by
    dsimp only [C', evalDepth3SPS]
    refine evalHom_restrictDepth3SPS active hinj (boolVec fixBool)
      (π.axMults ⟨0, by simp⟩) (RingHom.id F) (boolVec b) (boolVec a) ?_ ?_
    · intro j; dsimp only [a]; simp only [boolVec]; rw [extendBoolFromMap_active active hinj fixBool b j]
    · intro v hv; dsimp only [a]; simp only [boolVec]; rw [extendBoolFromMap_inactive active fixBool b v hv]; rfl
  rw [hres]
  have hsum := π.sum_eq_one (RingHom.id F) (boolVec a)
  have hbool : ((List.finRange n).map fun i =>
      evalHomDepth3SPS (RingHom.id F) (π.boolMults i) (boolVec a) *
        (boolVec (F := F) a i ^ 2 - boolVec (F := F) a i)).sum = 0 := by
    apply List.sum_eq_zero; intro s hs; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs
    have hi : boolVec (F := F) a i ^ 2 - boolVec (F := F) a i = 0 := by
      cases a i <;> simp [boolVec]
    rw [hi, mul_zero]
  have hfin1 : List.finRange ([f] : List (AlgCircuit F n)).length = [⟨0, by simp⟩] := by
    simp [List.finRange_succ]
  rw [hbool, add_zero, hfin1] at hsum
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
  exact (eq_inv_of_mul_eq_one_left hsum).symm

/-- **FSTW Rank Transfer for Bounded-Degree `ΣΠΣ-IPS_LIN` under Variable Restriction:**
For any single Boolean-nonvanishing axiom `[f]`, any `π : Depth3SPSIPSProof F [f]` with product
degree bound `d`, any injective map `active : Fin m → Fin n`, Boolean fixing `fixBool`, and
restricted target `g : AlgCircuit F m`, under **every** variable ordering `σ : VarOrder m` and
cut `t`: `(evalMatrix σ (t := t) (invBoolPoly g)).rank ≤ (π.axMults ⟨0, _⟩).size * 2 ^ d`
and `(π.axMults ⟨0, _⟩).size ≤ π.size`. -/
theorem fstw_depth3_ips_restrict_evalMatrix_rank_le {F : Type} [Field F] {n m d : Nat}
    {f : AlgCircuit F n} (hnonvan : ∀ a : Fin n → Bool, f.eval (boolVec a) ≠ 0)
    (π : Depth3SPSIPSProof F [f]) (hdeg : (π.axMults ⟨0, by simp⟩).HasProdDegreeBound d)
    (active : Fin m → Fin n) (hinj : Function.Injective active)
    (fixBool : Fin n → Bool) (g : AlgCircuit F m)
    (hg : ∀ b : Fin m → Bool,
      g.eval (boolVec b) = f.eval (boolVec (extendBoolFromMap active fixBool b)))
    (σ : VarOrder m) (t : Nat) :
    (evalMatrix σ (t := t) (invBoolPoly g)).rank ≤
      (π.axMults ⟨0, by simp⟩).size * 2 ^ d ∧
    (π.axMults ⟨0, by simp⟩).size ≤ π.size := by
  let C' := restrictDepth3SPS active (boolVec fixBool) (π.axMults ⟨0, by simp⟩)
  have hagree := depth3_ips_single_axiom_restrict_agree hnonvan π active hinj fixBool g hg
  rw [evalMatrix_eq_of_bool_agree σ hagree]
  have hrank := depth3SPS_evalMatrix_rank_le t σ (C := C')
    (depth3SPS_hasProdDegreeBound_restrict active (boolVec fixBool) hdeg)
  rw [depth3SPS_size_restrict] at hrank
  have hsz : (π.axMults ⟨0, by simp⟩).size ≤ π.size := by
    have h1 := depth3SPS_size_le_fullSize (π.axMults ⟨0, by simp⟩)
    have hfin1 : List.finRange ([f] : List (AlgCircuit F n)).length = [⟨0, by simp⟩] := by
      simp [List.finRange_succ]
    have h2 : fullSizeDepth3SPS (π.axMults ⟨0, by simp⟩) ≤ π.size := by
      unfold Depth3SPSIPSProof.size
      rw [hfin1]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      omega
    exact le_trans h1 h2
  exact ⟨hrank, hsz⟩

/-- **FSTW Rank Transfer for Unbounded-Degree Multilinear `ΣΠΣ-IPS_LIN`:**
For any single Boolean-nonvanishing axiom `[f]`, any `π : Depth3SPSIPSProof F [f]`, any
injective map `active : Fin m → Fin n`, Boolean fixing `fixBool`, and restricted target
`g : AlgCircuit F m`, let `C' := restrictDepth3SPS active (boolVec fixBool) (π.axMults ⟨0, _⟩)`.
Then `C'` preserves multilinearity (`IsMultilinearDepth3SPS C'` if
`IsMultilinearDepth3SPS (π.axMults ⟨0, _⟩)`) and under **every** `(σ, t)`:
`(evalMatrix σ (t := t) (invBoolPoly g)).rank ≤ ∑ G ∈ C'.gates, 2 ^ mixedFactorCount σ t G`. -/
theorem fstw_multilinear_ips_restrict_evalMatrix_rank_le {F : Type} [Field F] [DecidableEq F]
    {n m : Nat} {f : AlgCircuit F n} (hnonvan : ∀ a : Fin n → Bool, f.eval (boolVec a) ≠ 0)
    (π : Depth3SPSIPSProof F [f])
    (active : Fin m → Fin n) (hinj : Function.Injective active)
    (fixBool : Fin n → Bool) (g : AlgCircuit F m)
    (hg : ∀ b : Fin m → Bool,
      g.eval (boolVec b) = f.eval (boolVec (extendBoolFromMap active fixBool b)))
    (σ : VarOrder m) (t : Nat) :
    (evalMatrix σ (t := t) (invBoolPoly g)).rank ≤
      ((restrictDepth3SPS active (boolVec fixBool) (π.axMults ⟨0, by simp⟩)).gates.map
        fun G => 2 ^ mixedFactorCount σ t G).sum := by
  have hagree := depth3_ips_single_axiom_restrict_agree hnonvan π active hinj fixBool g hg
  rw [evalMatrix_eq_of_bool_agree σ hagree]
  exact multilinearSPS_evalMatrix_rank_le t σ _

end PNP.FunctionalLowerBoundMethodIPS
