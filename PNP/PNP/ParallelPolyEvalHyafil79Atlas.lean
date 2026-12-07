/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Hyafil79ParallelPolyEvalTheorem
import PNP.VSBRDepthReductionCore
import PNP.VSBRMainTheorem
import PNP.AgrawalVinayTavenasDepth4Chasm
import PNP.AlgebraicChasmAndVPBarrierAtlas
import PNP.BasisFormulaBalancing
import PNP.IdealProofSystemAndValiant

/-!
# Parallel Polynomial Evaluation Atlas: Hyafil (1979), VSBR (1983), Algebraic Chasms, and Formula Balancing

This atlas connects our formalization of Laurent Hyafil's parallel polynomial evaluation theorem
(*SIAM J. Comput.* 8(2):120–123, 1979, doi:10.1137/0208010; *STOC '78*, pp. 193–195,
doi:10.1145/800133.804347) across six live complexity-theoretic pillars in `PNP`:

1. **Circuit Model Bridges (`Section 1`):**
   - Translates `PNP.IdealProofSystem.AlgCircuit R n` and `PNP.AlgebraicNaturalProofsCore.ArithDAG R n`
     into `PNP.Hyafil79.ArithCircuit R n` with exact gate-for-gate preservation of well-formedness,
     size, formal syntactic degree, universal `evalHom`, and `MvPolynomial` semantics
     (`algCircuitToHyafilCircuit_spec`, `arithDAGToHyafilCircuit_spec`).
2. **Valiant's `VP` Collapse to Arithmetic `NC²` (`Section 2`):**
   - Bridges directly to `PNP.IdealProofSystemAndValiant.InVP`: every polynomial family `P ∈ InVP R`
     over any commutative ring `[CommRing R]` compiles via Hyafil (1979) to well-formed arithmetic
     circuits and formulas of depth `O(log² m)` and quasipolynomial formula size `(m + 2)^{O(log m)}`
     (`hyafil_inVP_parallel_nc2_collapse`), without requiring fields or prior homogenization.
3. **Hyafil (1979) vs. VSBR (1983) Structural Contrast (`Section 3`):**
   - Bridges to `PNP.VSBRDepthReductionCore` and `PNP.VSBRMainTheorem`: for every homogeneous
     degree-`d` circuit `C : AlgCircuit R n` with `C.formalDegree ≤ d`, exhibits Hyafil's
     quasipolynomial-size formula (`O(log d · log S)` depth, `S^{O(log d)}` size) alongside VSBR's
     polynomial-size balanced DAG (`O(log d · log(S d))` binary depth, `≤ 3 * ceilLog2 d + 1`
     multiplicative depth, `poly(S, d)` size) computing the exact same polynomial
     (`hyafil_vs_vsbr_parallel_bridge`).
4. **Full Algebraic Depth-Reduction Cascade (`Section 4`):**
   - Bridges to `PNP.AgrawalVinayTavenasDepth4Chasm` and `PNP.AlgebraicChasmAndVPBarrierAtlas`:
     situates Hyafil (1979) at the foundation of the 4-stage `ℚ` depth-reduction tower
     `Hyafil79` (`O(log d · log S)` fan-in-2 formula) → `VSBR` (`O(log d · log(S d))` poly-size DAG)
     → `Agrawal–Vinay / Koiran / Tavenas` (depth-4 `ΣΠΣΠ^{[√d]}` chasm) → `GKKS` (depth-3 `ΣΠΣ`
     chasm) (`hyafil_to_algebraic_chasm_cascade`).
5. **Boolean vs. Arithmetic Formula Balancing (`Section 5`):**
   - Bridges to `PNP.BasisFormulaBalancing`: contrasts Spira/Brent/dyadic Boolean formula balancing
     over arbitrary finite bases (`O(log |φ|)` depth and polynomial size `poly(|φ|)`) against
     Hyafil's arithmetic circuit parallelization (`O(log d · log(S d))` depth and `S^{O(log d)}`
     formula size, with `iteratedSquaring_depth_lower_bound` explaining why formal degree `d`
     cannot be omitted in the arithmetic setting).
6. **Grand Synthesis & Honest Scope (`Section 6`):**
   - Combines all bridges into `parallel_poly_eval_hyafil79_atlas` and documents exact scope
     boundaries (quasipolynomial size vs. VSBR polynomial size; syntactic vs. semantic degree under
     cancellation).
-/

namespace PNP.ParallelPolyEvalHyafil79Atlas

open scoped BigOperators

/-! ## Section 1: Exact Circuit-Model Bridges (`AlgCircuit` & `ArithDAG` → `Hyafil79.ArithCircuit`) -/

/-- Translate an `IdealProofSystem.AlgGate R n` into a `Hyafil79.ArithGate R n`. -/
def algGateToHyafilGate {R : Type} {n : Nat} :
    PNP.IdealProofSystem.AlgGate R n → PNP.Hyafil79.ArithGate R n
  | .const c => .const c
  | .var v => .var v
  | .add i j => .add i j
  | .mul i j => .mul i j

/-- Translate an `IdealProofSystem.AlgCircuit R n` into a `Hyafil79.ArithCircuit R n` with
identical gate count, wire indices, formal degree, and algebraic semantics. -/
def algCircuitToHyafilCircuit {R : Type} {n : Nat}
    (C : PNP.IdealProofSystem.AlgCircuit R n) : PNP.Hyafil79.ArithCircuit R n :=
  ⟨C.gates.map algGateToHyafilGate, C.out⟩

private theorem algGateToHyafilGate_valid {R : Type} {n : Nat} (bound : Nat)
    (g : PNP.IdealProofSystem.AlgGate R n) :
    (algGateToHyafilGate g).valid bound = g.valid bound := by
  cases g <;> rfl

private theorem arithGatesValid_map_algGate {R : Type} {n : Nat} :
    ∀ (idx : Nat) (gs : List (PNP.IdealProofSystem.AlgGate R n)),
      PNP.Hyafil79.arithGatesValid idx (gs.map algGateToHyafilGate) =
        PNP.IdealProofSystem.algGatesValid idx gs
  | _, [] => rfl
  | idx, g :: gs => by
      simp [PNP.Hyafil79.arithGatesValid, PNP.IdealProofSystem.algGatesValid,
        algGateToHyafilGate_valid, arithGatesValid_map_algGate (idx + 1) gs]

private theorem evalAlgGates_len {R S : Type} [Zero S] [Add S] [Mul S] {n : Nat}
    (cM : R → S) (vM : Fin n → S) :
    ∀ (gs : List (PNP.IdealProofSystem.AlgGate R n)) (acc : List S),
      (PNP.IdealProofSystem.evalAlgGates cM vM acc gs).length = acc.length + gs.length
  | [], acc => by simp [PNP.IdealProofSystem.evalAlgGates]
  | g :: gs, acc => by
      simp only [PNP.IdealProofSystem.evalAlgGates, evalAlgGates_len, List.length_append,
        List.length_cons, List.length_nil]
      omega

private theorem evalAlgGates_prefix {R S : Type} [Zero S] [Add S] [Mul S] {n : Nat}
    (cM : R → S) (vM : Fin n → S) :
    ∀ (gs : List (PNP.IdealProofSystem.AlgGate R n)) (acc : List S) (u : Nat),
      u < acc.length →
      (PNP.IdealProofSystem.evalAlgGates cM vM acc gs).getD u 0 = acc.getD u 0
  | [], acc, u, _ => rfl
  | g :: gs, acc, u, hu => by
      have hu' : u < (acc ++ [PNP.IdealProofSystem.evalAlgGate cM vM acc g]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [PNP.IdealProofSystem.evalAlgGates, evalAlgGates_prefix cM vM gs _ u hu']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hu]

private theorem evalAlgGates_append' {R S : Type} [Zero S] [Add S] [Mul S] {n : Nat}
    (cM : R → S) (vM : Fin n → S) :
    ∀ (gs₁ gs₂ : List (PNP.IdealProofSystem.AlgGate R n)) (acc : List S),
      PNP.IdealProofSystem.evalAlgGates cM vM acc (gs₁ ++ gs₂) =
        PNP.IdealProofSystem.evalAlgGates cM vM
          (PNP.IdealProofSystem.evalAlgGates cM vM acc gs₁) gs₂
  | [], _, _ => rfl
  | _ :: gs₁, gs₂, _ => evalAlgGates_append' cM vM gs₁ gs₂ _

private theorem evalAlgGates_getD_eq_wireEvalHom {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (x : Fin n → S) (gs : List (PNP.IdealProofSystem.AlgGate R n)) :
    ∀ v : Nat,
      (PNP.IdealProofSystem.evalAlgGates ι x [] gs).getD v 0 =
        PNP.Hyafil79.wireEvalHom ι x (gs.map algGateToHyafilGate) v := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
      by_cases hv : v < gs.length
      · have hsplit : gs = gs.take v ++ [gs[v]] ++ gs.drop (v + 1) := by
          have h1 : gs.take (v + 1) = gs.take v ++ [gs[v]] := List.take_succ_eq_append_getElem hv
          rw [← h1, List.take_append_drop]
        set acc := PNP.IdealProofSystem.evalAlgGates ι x [] (gs.take v)
        have hacc_len : acc.length = v := by
          simp only [acc, evalAlgGates_len, List.length_nil, Nat.zero_add, List.length_take]
          omega
        have hacc_getD : ∀ u : Nat, acc.getD u 0 =
            if u < v then PNP.Hyafil79.wireEvalHom ι x (gs.map algGateToHyafilGate) u else 0 := by
          intro u
          by_cases hu : u < v
          · simp only [hu, ↓reduceIte]
            have hpre : (PNP.IdealProofSystem.evalAlgGates ι x [] gs).getD u 0 = acc.getD u 0 := by
              conv_lhs => rw [hsplit, List.append_assoc, evalAlgGates_append']
              exact evalAlgGates_prefix ι x ([gs[v]] ++ gs.drop (v + 1)) acc u (by omega)
            rw [← hpre]
            exact ih u hu
          · simp only [hu, ↓reduceIte]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        have hstep_val : (PNP.IdealProofSystem.evalAlgGates ι x [] gs).getD v 0 =
            PNP.IdealProofSystem.evalAlgGate ι x acc gs[v] := by
          conv_lhs => rw [hsplit, evalAlgGates_append', evalAlgGates_append']
          have h1 : PNP.IdealProofSystem.evalAlgGates ι x acc [gs[v]] =
              acc ++ [PNP.IdealProofSystem.evalAlgGate ι x acc gs[v]] := rfl
          rw [h1]
          have hv' : v < (acc ++ [PNP.IdealProofSystem.evalAlgGate ι x acc gs[v]]).length := by
            rw [List.length_append, List.length_singleton]; omega
          rw [evalAlgGates_prefix ι x (gs.drop (v + 1)) _ v hv']
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hacc_len,
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        rw [hstep_val]
        conv_rhs => rw [PNP.Hyafil79.wireEvalHom]
        rw [List.getElem?_map, List.getElem?_eq_getElem hv]
        cases hgv : gs[v] with
        | const c => rfl
        | var i => rfl
        | add i j =>
            dsimp only [Option.map, algGateToHyafilGate, PNP.IdealProofSystem.evalAlgGate]
            rw [hacc_getD i, hacc_getD j]
            simp
        | mul i j =>
            dsimp only [Option.map, algGateToHyafilGate, PNP.IdealProofSystem.evalAlgGate]
            rw [hacc_getD i, hacc_getD j]
            simp
      · have hlen : (PNP.IdealProofSystem.evalAlgGates ι x [] gs).length = gs.length := by
          rw [evalAlgGates_len]; simp
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        symm
        rw [PNP.Hyafil79.wireEvalHom, List.getElem?_map, List.getElem?_eq_none (by omega)]
        rfl

private theorem evalGateDegs_len {R : Type} {n : Nat} :
    ∀ (gs : List (PNP.IdealProofSystem.AlgGate R n)) (acc : List Nat),
      (PNP.IdealProofSystem.evalGateDegs acc gs).length = acc.length + gs.length
  | [], acc => by simp [PNP.IdealProofSystem.evalGateDegs]
  | g :: gs, acc => by
      simp only [PNP.IdealProofSystem.evalGateDegs, evalGateDegs_len, List.length_append,
        List.length_cons, List.length_nil]
      omega

private theorem evalGateDegs_prefix {R : Type} {n : Nat} :
    ∀ (gs : List (PNP.IdealProofSystem.AlgGate R n)) (acc : List Nat) (u : Nat),
      u < acc.length →
      (PNP.IdealProofSystem.evalGateDegs acc gs).getD u 0 = acc.getD u 0
  | [], acc, u, _ => rfl
  | g :: gs, acc, u, hu => by
      have hu' : u < (acc ++ [PNP.IdealProofSystem.evalGateDeg acc g]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [PNP.IdealProofSystem.evalGateDegs, evalGateDegs_prefix gs _ u hu']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hu]

private theorem evalGateDegs_append' {R : Type} {n : Nat} :
    ∀ (gs₁ gs₂ : List (PNP.IdealProofSystem.AlgGate R n)) (acc : List Nat),
      PNP.IdealProofSystem.evalGateDegs acc (gs₁ ++ gs₂) =
        PNP.IdealProofSystem.evalGateDegs (PNP.IdealProofSystem.evalGateDegs acc gs₁) gs₂
  | [], _, _ => rfl
  | _ :: gs₁, gs₂, _ => evalGateDegs_append' gs₁ gs₂ _

private theorem evalGateDegs_getD_eq_wireDeg {R : Type} {n : Nat}
    (gs : List (PNP.IdealProofSystem.AlgGate R n)) :
    ∀ v : Nat,
      (PNP.IdealProofSystem.evalGateDegs [] gs).getD v 0 =
        PNP.Hyafil79.wireDeg (gs.map algGateToHyafilGate) v := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
      by_cases hv : v < gs.length
      · have hsplit : gs = gs.take v ++ [gs[v]] ++ gs.drop (v + 1) := by
          have h1 : gs.take (v + 1) = gs.take v ++ [gs[v]] := List.take_succ_eq_append_getElem hv
          rw [← h1, List.take_append_drop]
        set acc := PNP.IdealProofSystem.evalGateDegs [] (gs.take v)
        have hacc_len : acc.length = v := by
          simp only [acc, evalGateDegs_len, List.length_nil, Nat.zero_add, List.length_take]
          omega
        have hacc_getD : ∀ u : Nat, acc.getD u 0 =
            if u < v then PNP.Hyafil79.wireDeg (gs.map algGateToHyafilGate) u else 0 := by
          intro u
          by_cases hu : u < v
          · simp only [hu, ↓reduceIte]
            have hpre : (PNP.IdealProofSystem.evalGateDegs [] gs).getD u 0 = acc.getD u 0 := by
              conv_lhs => rw [hsplit, List.append_assoc, evalGateDegs_append']
              exact evalGateDegs_prefix ([gs[v]] ++ gs.drop (v + 1)) acc u (by omega)
            rw [← hpre]
            exact ih u hu
          · simp only [hu, ↓reduceIte]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        have hstep_val : (PNP.IdealProofSystem.evalGateDegs [] gs).getD v 0 =
            PNP.IdealProofSystem.evalGateDeg acc gs[v] := by
          conv_lhs => rw [hsplit, evalGateDegs_append', evalGateDegs_append']
          have h1 : PNP.IdealProofSystem.evalGateDegs acc [gs[v]] =
              acc ++ [PNP.IdealProofSystem.evalGateDeg acc gs[v]] := rfl
          rw [h1]
          have hv' : v < (acc ++ [PNP.IdealProofSystem.evalGateDeg acc gs[v]]).length := by
            rw [List.length_append, List.length_singleton]; omega
          rw [evalGateDegs_prefix (gs.drop (v + 1)) _ v hv']
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hacc_len,
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        rw [hstep_val]
        conv_rhs => rw [PNP.Hyafil79.wireDeg]
        rw [List.getElem?_map, List.getElem?_eq_getElem hv]
        cases hgv : gs[v] with
        | const _ => rfl
        | var _ => rfl
        | add i j =>
            dsimp only [Option.map, algGateToHyafilGate, PNP.IdealProofSystem.evalGateDeg]
            rw [hacc_getD i, hacc_getD j]
            simp
        | mul i j =>
            dsimp only [Option.map, algGateToHyafilGate, PNP.IdealProofSystem.evalGateDeg]
            rw [hacc_getD i, hacc_getD j]
            simp
      · have hlen : (PNP.IdealProofSystem.evalGateDegs [] gs).length = gs.length := by
          rw [evalGateDegs_len]; simp
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        symm
        rw [PNP.Hyafil79.wireDeg, List.getElem?_map, List.getElem?_eq_none (by omega)]
        rfl

/-- **Exact `AlgCircuit` → `Hyafil79.ArithCircuit` Bridge (`algCircuitToHyafilCircuit_spec`):**
Preserves well-formedness, gate count, formal syntactic degree, universal `evalHom`, and
`MvPolynomial` semantics verbatim. -/
theorem algCircuitToHyafilCircuit_spec {R : Type} [CommRing R] {n : Nat}
    (C : PNP.IdealProofSystem.AlgCircuit R n) :
    (algCircuitToHyafilCircuit C).WellFormed = C.WellFormed ∧
    (algCircuitToHyafilCircuit C).size = C.numGates ∧
    (algCircuitToHyafilCircuit C).formalDegree = C.formalDegree ∧
    (∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
      (algCircuitToHyafilCircuit C).evalHom ι x = C.evalHom ι x) ∧
    (algCircuitToHyafilCircuit C).toMvPoly = C.toMvPoly := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold PNP.Hyafil79.ArithCircuit.WellFormed PNP.IdealProofSystem.AlgCircuit.WellFormed
      algCircuitToHyafilCircuit
    simp [arithGatesValid_map_algGate]
  · simp [PNP.Hyafil79.ArithCircuit.size, PNP.IdealProofSystem.AlgCircuit.numGates,
      algCircuitToHyafilCircuit]
  · exact (evalGateDegs_getD_eq_wireDeg C.gates C.out).symm
  · intro S _ ι x
    exact (evalAlgGates_getD_eq_wireEvalHom ι x C.gates C.out).symm
  · exact (evalAlgGates_getD_eq_wireEvalHom MvPolynomial.C MvPolynomial.X C.gates C.out).symm

/-- Translate an `AlgebraicNaturalProofsCore.ArithDAG R n` into a `Hyafil79.ArithCircuit R n`
via `VSBRDepthReduction.arithDAGToAlgCircuit`. -/
def arithDAGToHyafilCircuit {R : Type} {n : Nat}
    (C : PNP.AlgebraicNaturalProofsCore.ArithDAG R n) : PNP.Hyafil79.ArithCircuit R n :=
  algCircuitToHyafilCircuit (PNP.VSBRDepthReduction.arithDAGToAlgCircuit C)

/-- Exact specification of `arithDAGToHyafilCircuit`. -/
theorem arithDAGToHyafilCircuit_spec {R : Type} [CommRing R] {n : Nat}
    (C : PNP.AlgebraicNaturalProofsCore.ArithDAG R n) :
    (C.WellFormed → (arithDAGToHyafilCircuit C).WellFormed = true) ∧
    (arithDAGToHyafilCircuit C).size = C.size ∧
    (arithDAGToHyafilCircuit C).formalDegree = C.degree ∧
    (arithDAGToHyafilCircuit C).toMvPoly = C.toMvPoly := by
  obtain ⟨hD_wf, hD_sz, hD_deg, _, hD_pol⟩ :=
    PNP.VSBRDepthReduction.arithDAGToAlgCircuit_spec C
  obtain ⟨hH_wf, hH_sz, hH_deg, _, hH_pol⟩ :=
    algCircuitToHyafilCircuit_spec (PNP.VSBRDepthReduction.arithDAGToAlgCircuit C)
  have hsz : (arithDAGToHyafilCircuit C).size = C.size := by
    rw [arithDAGToHyafilCircuit, hH_sz]
    unfold PNP.IdealProofSystem.AlgCircuit.size PNP.IdealProofSystem.AlgCircuit.numGates at *
    omega
  exact ⟨fun h => hH_wf.trans (hD_wf h), hsz, hH_deg.trans hD_deg,
    hH_pol.trans hD_pol⟩

/-- `PNP.Hyafil79.ceilLog2` and `PNP.VSBRDepthReduction.ceilLog2` coincide definitionally. -/
theorem ceilLog2_eq_vsbr (n : Nat) :
    PNP.Hyafil79.ceilLog2 n = PNP.VSBRDepthReduction.ceilLog2 n :=
  rfl

/-! ## Section 2: Direct Valiant `VP` Collapse to Arithmetic `NC²` via Hyafil (1979) -/

/-- Safe Hyafil compilation for arbitrary (possibly out-of-range-output) `AlgCircuit R n`:
returns the 1-gate zero formula when `C.out ≥ C.gates.length` and `hyafilBalanceFormula`
otherwise. -/
def algCircuitToHyafilFormula {R : Type} [CommRing R] {n : Nat}
    (C : PNP.IdealProofSystem.AlgCircuit R n) : PNP.Hyafil79.ArithFormula R n :=
  if C.out < C.gates.length then
    PNP.Hyafil79.hyafilBalanceFormula (algCircuitToHyafilCircuit C)
  else
    .const 0

/-- **Hyafil `InVP` → Arithmetic `NC²` Collapse (`hyafil_inVP_parallel_nc2_collapse`):**
Every polynomial family `P ∈ PNP.IdealProofSystem.InVP R` over an arbitrary commutative ring
`[CommRing R]` is computed universally (`evalHom`) by an explicit family of well-formed arithmetic
circuits `C' m` (compiled from balanced arithmetic formulas `F' m`) of quadratic-logarithmic
parallel depth `O(log² m)` and quasipolynomial size `(m + 2)^{O(log m)}`. -/
theorem hyafil_inVP_parallel_nc2_collapse {R : Type} [CommRing R]
    (P : PNP.IdealProofSystem.PolyFamily R)
    (hVP : PNP.IdealProofSystem.InVP R P) :
    ∃ (cDepth cExp : Nat) (F' : (m : Nat) → PNP.Hyafil79.ArithFormula R (P.numVars m)),
      ∀ m : Nat,
        let C' := (F' m).toCircuit
        C'.WellFormed = true ∧
        C'.toMvPoly = P.evalHom MvPolynomial.C m MvPolynomial.X ∧
        (∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin (P.numVars m) → S),
          C'.evalHom ι x = P.evalHom ι m x) ∧
        C'.pdepth ≤ cDepth * (PNP.Hyafil79.ceilLog2 (m + 2)) ^ 2 ∧
        (F' m).size ≤ (m + 2) ^ (cExp * PNP.Hyafil79.ceilLog2 (m + 2)) ∧
        C'.size = (F' m).size := by
  obtain ⟨_, C, cs, ks, cd, kd, hSize, hDeg, hComp⟩ := hVP
  let cDepth := (PNP.Hyafil79.ceilLog2 cd + kd + 1) * (PNP.Hyafil79.ceilLog2 (cs + 3) + ks + 2)
  let cExp := (PNP.Hyafil79.ceilLog2 (4 * (cs + 3)) + ks) * (PNP.Hyafil79.ceilLog2 cd + kd + 1)
  refine ⟨cDepth, cExp, fun m => algCircuitToHyafilFormula (C m), fun m => ?_⟩
  have hP_mv : (C m).toMvPoly = P.evalHom MvPolynomial.C m MvPolynomial.X :=
    (PNP.IdealProofSystem.computesAt_iff_toMvPoly_eq P m (C m)).mp (hComp m)
  obtain ⟨_, hH_sz, hH_deg, _, hH_pol⟩ := algCircuitToHyafilCircuit_spec (C m)
  obtain ⟨hToC_wf, hToC_sz, hToC_dep, hToC_pol⟩ := (algCircuitToHyafilFormula (C m)).toCircuit_spec
  have hH_mv : (algCircuitToHyafilFormula (C m)).toMvPoly = (C m).toMvPoly := by
    unfold algCircuitToHyafilFormula
    split_ifs with hout
    · have hout' : (algCircuitToHyafilCircuit (C m)).out <
          (algCircuitToHyafilCircuit (C m)).gates.length := by
        simpa [algCircuitToHyafilCircuit] using hout
      exact (PNP.Hyafil79.hyafilBalanceFormula_spec _ hout').1.trans hH_pol
    · have hzero : (algCircuitToHyafilCircuit (C m)).toMvPoly = 0 := by
        unfold PNP.Hyafil79.ArithCircuit.toMvPoly PNP.Hyafil79.wirePoly
        rw [PNP.Hyafil79.wireEvalHom]
        have hnone : (algCircuitToHyafilCircuit (C m)).gates[(algCircuitToHyafilCircuit (C m)).out]? =
            none := List.getElem?_eq_none (by simp [algCircuitToHyafilCircuit]; omega)
        rw [hnone]
      rw [← hH_pol, hzero]
      simp [PNP.Hyafil79.ArithFormula.toMvPoly, PNP.Hyafil79.ArithFormula.evalHom]
  have hC'_mv : (algCircuitToHyafilFormula (C m)).toCircuit.toMvPoly =
      P.evalHom MvPolynomial.C m MvPolynomial.X :=
    hToC_pol.trans (hH_mv.trans hP_mv)
  have hC'_eval : ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin (P.numVars m) → S),
      (algCircuitToHyafilFormula (C m)).toCircuit.evalHom ι x = P.evalHom ι m x := by
    intro S _ ι x
    have hcomp_m := hComp m ι x
    have h1 := PNP.Hyafil79.ArithCircuit.evalHom_eq_of_toMvPoly_eq
      (hToC_pol.trans (hH_mv.trans hH_pol.symm)) ι x
    have h2 := (algCircuitToHyafilCircuit_spec (C m)).2.2.2.1 ι x
    exact h1.trans (h2.trans hcomp_m)
  have hdep_sz :
      (algCircuitToHyafilFormula (C m)).depth ≤ cDepth * (PNP.Hyafil79.ceilLog2 (m + 2)) ^ 2 ∧
      (algCircuitToHyafilFormula (C m)).size ≤ (m + 2) ^ (cExp * PNP.Hyafil79.ceilLog2 (m + 2)) := by
    unfold algCircuitToHyafilFormula
    split_ifs with hout
    · have hout' : (algCircuitToHyafilCircuit (C m)).out <
          (algCircuitToHyafilCircuit (C m)).gates.length := by
        simpa [algCircuitToHyafilCircuit] using hout
      obtain ⟨_, hdep0, hsz0⟩ :=
        PNP.Hyafil79.hyafilBalanceFormula_spec (algCircuitToHyafilCircuit (C m)) hout'
      have hsz_le : (algCircuitToHyafilCircuit (C m)).size ≤ cs * (m + 2) ^ ks := by
        rw [hH_sz]
        have := hSize m
        unfold PNP.IdealProofSystem.AlgCircuit.size PNP.IdealProofSystem.AlgCircuit.numGates at *
        omega
      have hdeg_le : (algCircuitToHyafilCircuit (C m)).formalDegree ≤ cd * (m + 2) ^ kd := by
        rw [hH_deg]; exact hDeg m
      have hlog1 : 1 ≤ PNP.Hyafil79.ceilLog2 (m + 2) := by
        have hp := PNP.Hyafil79.le_pow_ceilLog2 (m + 2)
        by_contra hlt
        have h0 : PNP.Hyafil79.ceilLog2 (m + 2) = 0 := by omega
        rw [h0] at hp; omega
      have hld : Nat.log 2 (algCircuitToHyafilCircuit (C m)).formalDegree + 1 ≤
          (PNP.Hyafil79.ceilLog2 cd + kd + 1) * PNP.Hyafil79.ceilLog2 (m + 2) := by
        have h1 : Nat.log 2 (algCircuitToHyafilCircuit (C m)).formalDegree ≤
            PNP.Hyafil79.ceilLog2 cd + kd * PNP.Hyafil79.ceilLog2 (m + 2) := by
          calc Nat.log 2 (algCircuitToHyafilCircuit (C m)).formalDegree
              ≤ Nat.log 2 (cd * (m + 2) ^ kd) := Nat.log_mono_right hdeg_le
            _ ≤ PNP.Hyafil79.ceilLog2 (cd * (m + 2) ^ kd) := PNP.Hyafil79.nat_log2_le_ceilLog2 _
            _ ≤ PNP.Hyafil79.ceilLog2 cd + PNP.Hyafil79.ceilLog2 ((m + 2) ^ kd) :=
                PNP.Hyafil79.ceilLog2_mul_le _ _
            _ ≤ PNP.Hyafil79.ceilLog2 cd + kd * PNP.Hyafil79.ceilLog2 (m + 2) :=
                Nat.add_le_add_left (PNP.Hyafil79.ceilLog2_pow_le _ _) _
        have hmul : (PNP.Hyafil79.ceilLog2 cd + kd + 1) * PNP.Hyafil79.ceilLog2 (m + 2) =
            (PNP.Hyafil79.ceilLog2 cd + 1) * PNP.Hyafil79.ceilLog2 (m + 2) +
              kd * PNP.Hyafil79.ceilLog2 (m + 2) := by ring
        have hge : PNP.Hyafil79.ceilLog2 cd + 1 ≤
            (PNP.Hyafil79.ceilLog2 cd + 1) * PNP.Hyafil79.ceilLog2 (m + 2) :=
          Nat.le_mul_of_pos_right _ hlog1
        omega
      have hpow_pos : 1 ≤ (m + 2) ^ ks := Nat.one_le_pow ks (m + 2) (by omega)
      have hcs_le : PNP.Hyafil79.ceilLog2 ((algCircuitToHyafilCircuit (C m)).size + 3) + 2 ≤
          (PNP.Hyafil79.ceilLog2 (cs + 3) + ks + 2) * PNP.Hyafil79.ceilLog2 (m + 2) := by
        have h1 : (algCircuitToHyafilCircuit (C m)).size + 3 ≤ (cs + 3) * (m + 2) ^ ks := by
          have h3 : 3 ≤ 3 * (m + 2) ^ ks := by omega
          calc (algCircuitToHyafilCircuit (C m)).size + 3
              ≤ cs * (m + 2) ^ ks + 3 * (m + 2) ^ ks := by omega
            _ = (cs + 3) * (m + 2) ^ ks := by ring
        have h2 : PNP.Hyafil79.ceilLog2 ((algCircuitToHyafilCircuit (C m)).size + 3) ≤
            PNP.Hyafil79.ceilLog2 (cs + 3) + ks * PNP.Hyafil79.ceilLog2 (m + 2) := by
          calc PNP.Hyafil79.ceilLog2 ((algCircuitToHyafilCircuit (C m)).size + 3)
              ≤ PNP.Hyafil79.ceilLog2 ((cs + 3) * (m + 2) ^ ks) := PNP.Hyafil79.ceilLog2_mono h1
            _ ≤ PNP.Hyafil79.ceilLog2 (cs + 3) + PNP.Hyafil79.ceilLog2 ((m + 2) ^ ks) :=
                PNP.Hyafil79.ceilLog2_mul_le _ _
            _ ≤ PNP.Hyafil79.ceilLog2 (cs + 3) + ks * PNP.Hyafil79.ceilLog2 (m + 2) :=
                Nat.add_le_add_left (PNP.Hyafil79.ceilLog2_pow_le _ _) _
        have hmul : (PNP.Hyafil79.ceilLog2 (cs + 3) + ks + 2) * PNP.Hyafil79.ceilLog2 (m + 2) =
            (PNP.Hyafil79.ceilLog2 (cs + 3) + 2) * PNP.Hyafil79.ceilLog2 (m + 2) +
              ks * PNP.Hyafil79.ceilLog2 (m + 2) := by ring
        have hge : PNP.Hyafil79.ceilLog2 (cs + 3) + 2 ≤
            (PNP.Hyafil79.ceilLog2 (cs + 3) + 2) * PNP.Hyafil79.ceilLog2 (m + 2) :=
          Nat.le_mul_of_pos_right _ hlog1
        omega
      constructor
      · calc (PNP.Hyafil79.hyafilBalanceFormula (algCircuitToHyafilCircuit (C m))).depth
            ≤ (Nat.log 2 (algCircuitToHyafilCircuit (C m)).formalDegree + 1) *
                (PNP.Hyafil79.ceilLog2 ((algCircuitToHyafilCircuit (C m)).size + 3) + 2) := hdep0
          _ ≤ ((PNP.Hyafil79.ceilLog2 cd + kd + 1) * PNP.Hyafil79.ceilLog2 (m + 2)) *
                ((PNP.Hyafil79.ceilLog2 (cs + 3) + ks + 2) * PNP.Hyafil79.ceilLog2 (m + 2)) :=
              Nat.mul_le_mul hld hcs_le
          _ = cDepth * (PNP.Hyafil79.ceilLog2 (m + 2)) ^ 2 := by dsimp only [cDepth]; ring
      · have hbase : 4 * ((algCircuitToHyafilCircuit (C m)).size + 3) ≤
            (m + 2) ^ (PNP.Hyafil79.ceilLog2 (4 * (cs + 3)) + ks) := by
          have h3 : 3 ≤ 3 * (m + 2) ^ ks := by omega
          have h1 : 4 * ((algCircuitToHyafilCircuit (C m)).size + 3) ≤
              4 * (cs + 3) * (m + 2) ^ ks := by
            calc 4 * ((algCircuitToHyafilCircuit (C m)).size + 3)
                ≤ 4 * (cs * (m + 2) ^ ks + 3 * (m + 2) ^ ks) := Nat.mul_le_mul_left 4 (by omega)
              _ = 4 * (cs + 3) * (m + 2) ^ ks := by ring
          have h2 : 4 * (cs + 3) ≤ (m + 2) ^ PNP.Hyafil79.ceilLog2 (4 * (cs + 3)) :=
            (PNP.Hyafil79.le_pow_ceilLog2 _).trans (Nat.pow_le_pow_left (by omega) _)
          calc 4 * ((algCircuitToHyafilCircuit (C m)).size + 3)
              ≤ 4 * (cs + 3) * (m + 2) ^ ks := h1
            _ ≤ (m + 2) ^ PNP.Hyafil79.ceilLog2 (4 * (cs + 3)) * (m + 2) ^ ks :=
                Nat.mul_le_mul_right _ h2
            _ = (m + 2) ^ (PNP.Hyafil79.ceilLog2 (4 * (cs + 3)) + ks) := (Nat.pow_add _ _ _).symm
        calc (PNP.Hyafil79.hyafilBalanceFormula (algCircuitToHyafilCircuit (C m))).size
            ≤ (4 * ((algCircuitToHyafilCircuit (C m)).size + 3)) ^
                (Nat.log 2 (algCircuitToHyafilCircuit (C m)).formalDegree + 1) := hsz0
          _ ≤ ((m + 2) ^ (PNP.Hyafil79.ceilLog2 (4 * (cs + 3)) + ks)) ^
                (Nat.log 2 (algCircuitToHyafilCircuit (C m)).formalDegree + 1) :=
              Nat.pow_le_pow_left hbase _
          _ = (m + 2) ^ ((PNP.Hyafil79.ceilLog2 (4 * (cs + 3)) + ks) *
                (Nat.log 2 (algCircuitToHyafilCircuit (C m)).formalDegree + 1)) :=
              (Nat.pow_mul _ _ _).symm
          _ ≤ (m + 2) ^ ((PNP.Hyafil79.ceilLog2 (4 * (cs + 3)) + ks) *
                ((PNP.Hyafil79.ceilLog2 cd + kd + 1) * PNP.Hyafil79.ceilLog2 (m + 2))) :=
              Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hld)
          _ = (m + 2) ^ (cExp * PNP.Hyafil79.ceilLog2 (m + 2)) := by
              dsimp only [cExp]; rw [Nat.mul_assoc]
    · exact ⟨by simp [PNP.Hyafil79.ArithFormula.depth],
        by simp only [PNP.Hyafil79.ArithFormula.size]; exact Nat.one_le_pow _ _ (by omega)⟩
  exact ⟨hToC_wf, hC'_mv, hC'_eval, hToC_dep ▸ hdep_sz.1, hdep_sz.2, hToC_sz⟩

/-! ## Section 3: Hyafil (1979) vs. VSBR (1983) Structural Contrast Bridge -/

/-- **Hyafil (1979) vs. VSBR (1983) Parallelization Bridge (`hyafil_vs_vsbr_parallel_bridge`):**
For any well-formed `AlgCircuit R n` over any commutative ring `[CommRing R]` computing a
homogeneous degree-`d` polynomial with formal syntactic degree `≤ d`, constructs simultaneously:
1. **Hyafil (1979)** (`H := hyafilBalanceCircuit (algCircuitToHyafilCircuit C)`):
   direct frontier recursion (without Strassen homogenization), yielding an equivalent balanced
   formula/circuit of parallel depth `≤ (Nat.log 2 d + 1) * (ceilLog2 (C.numGates + 3) + 2)` and
   quasipolynomial size `≤ (4 * (C.numGates + 3)) ^ (Nat.log 2 d + 1)`;
2. **VSBR (1983)** (`D := balancedHomogToArithDAG (vsbrCompile (strassenHomogenizeAt ...))`):
   Strassen homogenization + gate-pair path-value memoization, yielding an equivalent binary
   `ArithDAG` of multiplicative depth `≤ 3 * ceilLog2 d + 1`, binary depth `O(log d · log(S d))`,
   and **polynomial** size `poly(C.numGates, d)`. -/
theorem hyafil_vs_vsbr_parallel_bridge {R : Type} [CommRing R] {n : Nat}
    (C : PNP.IdealProofSystem.AlgCircuit R n) (hWF : C.WellFormed = true)
    (d : Nat) (hhom : C.toMvPoly.IsHomogeneous d) (hfdeg : C.formalDegree ≤ d) :
    let H := PNP.Hyafil79.hyafilBalanceCircuit (algCircuitToHyafilCircuit C)
    let A := PNP.VSBRDepthReduction.algCircuitToArithDAG C
    let M := PNP.VSBRDepthReduction.strassenHomogenizeAt A d d
    let D := PNP.VSBRBalancedCompilation.balancedHomogToArithDAG
      (PNP.VSBRMainTheorem.vsbrCompile M)
    (H.WellFormed = true ∧
      H.toMvPoly = C.toMvPoly ∧
      H.pdepth ≤ (Nat.log 2 d + 1) * (PNP.Hyafil79.ceilLog2 (C.numGates + 3) + 2) ∧
      H.size ≤ (4 * (C.numGates + 3)) ^ (Nat.log 2 d + 1)) ∧
    (D.WellFormed ∧
      D.toMvPoly = C.toMvPoly ∧
      D.size ≤ (M.size + M.size ^ 2) * (9 * (M.size ^ 4 + M.size ^ 2 + M.size + 1) + 9) ∧
      M.size ≤ C.numGates * (d + 1) ^ 2 + 1 ∧
      PNP.VSBRDepthReduction.arithDAGMultDepth D ≤ 3 * PNP.VSBRDepthReduction.ceilLog2 d + 1 ∧
      PNP.VSBRDepthReduction.arithDAGBinaryDepth D ≤
        (3 + PNP.VSBRDepthReduction.ceilLog2 (M.size ^ 4 + M.size ^ 2 + M.size + 2)) *
          PNP.VSBRDepthReduction.ceilLog2 d +
        PNP.VSBRDepthReduction.ceilLog2 (M.size ^ 4 + M.size ^ 2 + M.size + 2) + 1) ∧
    H.toMvPoly = D.toMvPoly := by
  obtain ⟨hC_wf, hC_sz, hC_deg, _, hC_pol⟩ := algCircuitToHyafilCircuit_spec C
  obtain ⟨hH_wf, hH_pol, _, _, _, hH_dep, hH_sz_eq, hF_sz⟩ :=
    PNP.Hyafil79.hyafil_1979_parallel_poly_eval (algCircuitToHyafilCircuit C)
      (hC_wf.trans hWF) (le_of_eq hC_sz) (hC_deg.symm ▸ hfdeg)
  obtain ⟨hD_wf, hD_sz, hM_sz, hD_md, hD_bd, hD_pol⟩ :=
    PNP.VSBRMainTheorem.vsbr_alg_circuit_log_depth_reduction C hWF d hhom
  have hH_mv : (PNP.Hyafil79.hyafilBalanceCircuit (algCircuitToHyafilCircuit C)).toMvPoly =
      C.toMvPoly := hH_pol.trans hC_pol
  exact ⟨⟨hH_wf, hH_mv, hH_dep, hH_sz_eq ▸ hF_sz⟩,
    ⟨hD_wf, hD_pol, hD_sz, hM_sz, hD_md, hD_bd⟩,
    hH_mv.trans hD_pol.symm⟩

/-! ## Section 4: Four-Stage Algebraic Depth-Reduction Cascade over `ℚ` -/

/-- **Four-Stage Algebraic Depth-Reduction Cascade (`hyafil_to_algebraic_chasm_cascade`):**
Bridges `Hyafil79` into `PNP.AlgebraicChasmAndVPBarrierAtlas.algCircuit_depth_reduction_cascade`
and `PNP.AgrawalVinayDepth4Chasm.agrawal_vinay_tavenas_sqrt_chasm`: any well-formed
`AlgCircuit ℚ n` computing a homogeneous degree-`d` polynomial with `C.formalDegree ≤ d` admits
all four historical depth reductions simultaneously:
1. **Hyafil (1979):** fan-in-2 parallel depth `O(log d · log S)`, quasipolynomial formula size
   `S^{O(log d)}`;
2. **VSBR (1983):** multiplicative depth `≤ 3 * ceilLog2 d + 1`, polynomial DAG size `poly(S, d)`;
3. **Agrawal–Vinay (2008) / Koiran (2012) / Tavenas (2013):** homogeneous depth-4 `ΣΠΣΠ^{[√d]}`
   formula of size `(S + d + 2)^{180 (√d + 1)}`;
4. **GKKS (2013):** characteristic-`0` depth-3 `ΣΠΣ` circuit of size `(S + d + 2)^{600 (√d + 1)}`. -/
theorem hyafil_to_algebraic_chasm_cascade {n : Nat}
    (C : PNP.IdealProofSystem.AlgCircuit ℚ n) (hWF : C.WellFormed = true)
    (d : Nat) (hhom : C.toMvPoly.IsHomogeneous d) (hfdeg : C.formalDegree ≤ d) :
    let H := PNP.Hyafil79.hyafilBalanceCircuit (algCircuitToHyafilCircuit C)
    let A := PNP.VSBRDepthReduction.algCircuitToArithDAG C
    let M := PNP.VSBRDepthReduction.strassenHomogenizeAt A d d
    let D := PNP.VSBRBalancedCompilation.balancedHomogToArithDAG
      (PNP.VSBRMainTheorem.vsbrCompile M)
    let D4 := PNP.AgrawalVinayDepth4Chasm.balancedHomogToDepth4
      (PNP.VSBRMainTheorem.vsbrCompile M) (max 1 (Nat.sqrt d))
    (H.WellFormed = true ∧
      H.pdepth ≤ (Nat.log 2 d + 1) * (PNP.Hyafil79.ceilLog2 (C.numGates + 3) + 2) ∧
      H.size ≤ (4 * (C.numGates + 3)) ^ (Nat.log 2 d + 1) ∧
      H.toMvPoly = C.toMvPoly) ∧
    (D.WellFormed ∧
      D.size ≤ (M.size + M.size ^ 2) * (9 * (M.size ^ 4 + M.size ^ 2 + M.size + 1) + 9) ∧
      M.size ≤ C.numGates * (d + 1) ^ 2 + 1 ∧
      PNP.VSBRDepthReduction.arithDAGMultDepth D ≤ 3 * PNP.VSBRDepthReduction.ceilLog2 d + 1 ∧
      D.toMvPoly = C.toMvPoly) ∧
    (D4.IsHomogeneous d ∧
      D4.HasFaninBounds (2 * Nat.sqrt d + 6) (Nat.sqrt d + 1) ∧
      D4.size ≤ (C.numGates + d + 2) ^ (180 * (Nat.sqrt d + 1)) ∧
      D4.toMvPoly = C.toMvPoly) ∧
    (∃ C3 : PNP.AlgebraicNaturalProofsCore.Depth3SPS ℚ n,
      C3.toMvPoly = C.toMvPoly ∧
      C3.HasProdDegreeBound ((C.numGates + d + 2) ^ (190 * (Nat.sqrt d + 1))) ∧
      C3.size ≤ (C.numGates + d + 2) ^ (600 * (Nat.sqrt d + 1))) := by
  obtain ⟨hH, _, _⟩ := hyafil_vs_vsbr_parallel_bridge C hWF d hhom hfdeg
  obtain ⟨hVSBR, hD4, hD3⟩ :=
    PNP.AlgebraicChasmAndVPBarrierAtlas.algCircuit_depth_reduction_cascade C hWF d hhom
  exact ⟨⟨hH.1, hH.2.2.1, hH.2.2.2, hH.2.1⟩, hVSBR, hD4, hD3⟩

/-! ## Section 5: Boolean vs. Arithmetic Formula Balancing Contrast (`BasisFormulaBalancing` vs. `Hyafil79`) -/

/-- **Boolean Formula Balancing vs. Arithmetic Circuit Parallelization
(`boolean_spira_brent_vs_arithmetic_hyafil_contrast`):**
Places Boolean formula balancing over arbitrary finite bases (`PNP.BasisFormulaBalancing`)
directly alongside arithmetic circuit parallelization (`PNP.Hyafil79`):
1. **Boolean Formulas (`BasisFormulaBalancing.dyadicToBForm`):** Every `BasisForm B` of size `L`
   balances to an equivalent binary `BForm` of logarithmic depth `≤ (12 + 3 * B.maxArity) * log₂ L`
   and **polynomial** size `≤ 40 * 3^{B.maxArity} * L^{8 + 2 * B.maxArity}` (no degree parameter).
2. **Arithmetic Circuits (`Hyafil79.hyafil_1979_parallel_poly_eval`):** Every well-formed size-`S`,
   formal-degree-`d` arithmetic circuit over any `[CommRing R]` balances to an equivalent formula
   and circuit of depth `≤ (log₂ d + 1) * (⌈log₂(S + 3)⌉ + 2)` and quasipolynomial size
   `≤ (4 * (S + 3))^{log₂ d + 1}`.
3. **Why Formal Degree `d` Is Essential in Arithmetic (`iteratedSquaring_depth_lower_bound`):**
   Over every nontrivial commutative ring `[CommRing R] [Nontrivial R]`, `X₀^(2^S)` has arithmetic
   circuit size `S + 1` yet forces parallel depth `≥ S` on EVERY equivalent arithmetic circuit,
   precluding any degree-free `O(log S)` balancing theorem for arithmetic DAGs. -/
theorem boolean_spira_brent_vs_arithmetic_hyafil_contrast :
    (∀ (B : PNP.GeneralFregeRobustness.ConnectiveSig) (φ : PNP.GeneralFregeRobustness.BasisForm B),
      (∀ ρ : Nat → Bool, (PNP.BasisFormulaBalancing.dyadicToBForm φ).bEval ρ = φ.eval ρ) ∧
      (PNP.BasisFormulaBalancing.dyadicToBForm φ).bDepth ≤
        (12 + 3 * B.maxArity) * Nat.log2 φ.formSize ∧
      (PNP.BasisFormulaBalancing.dyadicToBForm φ).bSize ≤
        40 * 3 ^ B.maxArity * φ.formSize ^ (8 + 2 * B.maxArity)) ∧
    (∀ {R : Type} [CommRing R] {n : Nat} (C : PNP.Hyafil79.ArithCircuit R n),
      C.WellFormed = true →
      let F' := PNP.Hyafil79.hyafilBalanceFormula C
      let C' := PNP.Hyafil79.hyafilBalanceCircuit C
      C'.WellFormed = true ∧
      C'.toMvPoly = C.toMvPoly ∧
      C'.pdepth ≤ (Nat.log 2 C.formalDegree + 1) * (PNP.Hyafil79.ceilLog2 (C.size + 3) + 2) ∧
      F'.size ≤ (4 * (C.size + 3)) ^ (Nat.log 2 C.formalDegree + 1)) ∧
    (∀ {R : Type} [CommRing R] [Nontrivial R] (S : Nat) (D : PNP.Hyafil79.ArithCircuit R 1),
      D.toMvPoly = (PNP.Hyafil79.iteratedSquaringCircuit R S).toMvPoly → S ≤ D.pdepth) := by
  refine ⟨fun B φ => ?_, fun C hWF => ?_, fun {R} _ _ S D hD => ?_⟩
  · have hb := PNP.BasisFormulaBalancing.dyadicToBForm_bounds φ
    exact ⟨fun ρ => PNP.BasisFormulaBalancing.bEval_dyadicToBForm ρ φ, hb.1, hb.2⟩
  · obtain ⟨hC_wf, hC_pol, _, _, _, hC_dep, _, hF_sz⟩ :=
      PNP.Hyafil79.hyafil_1979_parallel_poly_eval C hWF (le_refl _) (le_refl _)
    exact ⟨hC_wf, hC_pol, hC_dep, hF_sz⟩
  · exact (PNP.Hyafil79.iteratedSquaring_depth_lower_bound (R := R) S).2.2.2.2.2 D hD

/-! ## Section 6: Grand Synthesis Theorem & Honest Scope

### Honest Scope and Mathematical Boundaries

1. **Quasipolynomial Size (`S^{O(log d)}`) vs. Polynomial Size (`poly(S, d)`):**
   Hyafil's (1979) recursive frontier decomposition expands each of `O(log d)` degree-halving levels
   into a tree of up to `S` cut-gate subproblems, producing a balanced **formula** of size
   `≤ (4 * (S + 3))^{⌊log₂ d⌋ + 1} = S^{O(log d)}` (which is polynomial for constant degree `d`,
   as in `hyafil_constant_degree_nc1_collapse`, and quasipolynomial `n^{O(log n)}` across `VP`).
   Valiant–Skyum–Berkowitz–Rackoff (1983) (`PNP.VSBRMainTheorem`) preserves the `O(log d · log(S d))`
   parallel depth while improving circuit size to `poly(S, d)` by sharing all gate-pair quotient
   polynomials inside a DAG rather than unrolling them into a tree.
2. **Formal Syntactic Degree vs. Semantic `totalDegree`:**
   Hyafil's direct frontier construction is governed by the circuit's **formal syntactic degree**
   `C.formalDegree`, not its semantic polynomial degree `C.toMvPoly.totalDegree`. As witnessed by
   `canceledPowerCircuit_syntactic_vs_semantic_gap`, cancellations can force `C.formalDegree = 2^S`
   even when `C.toMvPoly = 0` (`totalDegree = 0`). Reducing arbitrary circuits parameterized solely
   by semantic degree requires Strassen homogenization first (implemented in
   `PNP.VSBRDepthReductionCore`).
3. **Characteristic-Free Commutative-Ring Generality & Sharpness:**
   Every theorem in `Hyafil79ArithCircuitDegreeCore`, `Hyafil79BalancedDecompositionCore`, and
   `Hyafil79ParallelPolyEvalTheorem` holds unconditionally over every `[CommRing R]` with zero
   characteristic or field-division assumptions. Over any `[CommRing R] [Nontrivial R]`,
   `iteratedSquaring_depth_lower_bound` shows that formal degree `d` cannot be dropped from the
   depth bound.
-/

/-- **Grand Hyafil (1979) Parallel Polynomial Evaluation Atlas (`parallel_poly_eval_hyafil79_atlas`):**
Master synthesis uniting:
1. Unconditional Hyafil (1979) parallel evaluation over any `[CommRing R]`;
2. `VP` (`IdealProofSystem.InVP`) → arithmetic `NC²` collapse with quasipolynomial formula size;
3. Hyafil (1979) vs. VSBR (1983) size/depth comparison on shared `AlgCircuit` instances;
4. Full 4-stage `ℚ` depth-reduction cascade (`Hyafil79` → `VSBR` → `Depth4SPSP` → `Depth3SPS`);
5. Boolean formula balancing (`BasisFormulaBalancing`) vs. arithmetic parallelization (`Hyafil79`);
6. Concrete strict depth-drop witnesses (`linearPowerCircuit`, `hornerPolyCircuit`, `det3x3Circuit`)
   and sharpness witnesses (`iteratedSquaring_depth_lower_bound`,
   `canceledPowerCircuit_syntactic_vs_semantic_gap`). -/
theorem parallel_poly_eval_hyafil79_atlas :
    -- Pillar I: Flagship Hyafil (1979) parallel evaluation over every commutative ring
    (∀ {R : Type} [CommRing R] {n : Nat} (C : PNP.Hyafil79.ArithCircuit R n),
      C.WellFormed = true →
      let F' := PNP.Hyafil79.hyafilBalanceFormula C
      let C' := PNP.Hyafil79.hyafilBalanceCircuit C
      C'.WellFormed = true ∧
      C'.toMvPoly = C.toMvPoly ∧
      C'.pdepth ≤ (Nat.log 2 C.formalDegree + 1) * (PNP.Hyafil79.ceilLog2 (C.size + 3) + 2) ∧
      F'.size ≤ (4 * (C.size + 3)) ^ (Nat.log 2 C.formalDegree + 1)) ∧
    -- Pillar II: Valiant's `InVP` collapses to arithmetic `NC²` + quasipolynomial formulas
    (∀ {R : Type} [CommRing R] (P : PNP.IdealProofSystem.PolyFamily R),
      PNP.IdealProofSystem.InVP R P →
      ∃ (cDepth cExp : Nat) (F' : (m : Nat) → PNP.Hyafil79.ArithFormula R (P.numVars m)),
        ∀ m : Nat,
          let C' := (F' m).toCircuit
          C'.WellFormed = true ∧
          C'.toMvPoly = P.evalHom MvPolynomial.C m MvPolynomial.X ∧
          C'.pdepth ≤ cDepth * (PNP.Hyafil79.ceilLog2 (m + 2)) ^ 2 ∧
          (F' m).size ≤ (m + 2) ^ (cExp * PNP.Hyafil79.ceilLog2 (m + 2))) ∧
    -- Pillar III: Hyafil (1979) vs. VSBR (1983) bridge on homogeneous `AlgCircuit`s
    (∀ {R : Type} [CommRing R] {n : Nat} (C : PNP.IdealProofSystem.AlgCircuit R n),
      C.WellFormed = true → ∀ d : Nat, C.toMvPoly.IsHomogeneous d → C.formalDegree ≤ d →
      let H := PNP.Hyafil79.hyafilBalanceCircuit (algCircuitToHyafilCircuit C)
      let M := PNP.VSBRDepthReduction.strassenHomogenizeAt
        (PNP.VSBRDepthReduction.algCircuitToArithDAG C) d d
      let D := PNP.VSBRBalancedCompilation.balancedHomogToArithDAG
        (PNP.VSBRMainTheorem.vsbrCompile M)
      H.toMvPoly = D.toMvPoly ∧
      H.pdepth ≤ (Nat.log 2 d + 1) * (PNP.Hyafil79.ceilLog2 (C.numGates + 3) + 2) ∧
      PNP.VSBRDepthReduction.arithDAGMultDepth D ≤ 3 * PNP.VSBRDepthReduction.ceilLog2 d + 1 ∧
      D.size ≤ (M.size + M.size ^ 2) * (9 * (M.size ^ 4 + M.size ^ 2 + M.size + 1) + 9)) ∧
    -- Pillar IV: 4-stage `ℚ` cascade into Depth-4 `ΣΠΣΠ^{[√d]}` and Depth-3 `ΣΠΣ` chasms
    (∀ {n : Nat} (C : PNP.IdealProofSystem.AlgCircuit ℚ n),
      C.WellFormed = true → ∀ d : Nat, C.toMvPoly.IsHomogeneous d → C.formalDegree ≤ d →
      let H := PNP.Hyafil79.hyafilBalanceCircuit (algCircuitToHyafilCircuit C)
      let M := PNP.VSBRDepthReduction.strassenHomogenizeAt
        (PNP.VSBRDepthReduction.algCircuitToArithDAG C) d d
      let D4 := PNP.AgrawalVinayDepth4Chasm.balancedHomogToDepth4
        (PNP.VSBRMainTheorem.vsbrCompile M) (max 1 (Nat.sqrt d))
      H.toMvPoly = C.toMvPoly ∧
      D4.toMvPoly = C.toMvPoly ∧
      D4.size ≤ (C.numGates + d + 2) ^ (180 * (Nat.sqrt d + 1)) ∧
      ∃ C3 : PNP.AlgebraicNaturalProofsCore.Depth3SPS ℚ n,
        C3.toMvPoly = C.toMvPoly ∧
        C3.size ≤ (C.numGates + d + 2) ^ (600 * (Nat.sqrt d + 1))) ∧
    -- Pillar V: Boolean `BasisFormulaBalancing` vs. Arithmetic `Hyafil79` + Sharpness
    ((∀ (B : PNP.GeneralFregeRobustness.ConnectiveSig) (φ : PNP.GeneralFregeRobustness.BasisForm B),
        (PNP.BasisFormulaBalancing.dyadicToBForm φ).bDepth ≤
          (12 + 3 * B.maxArity) * Nat.log2 φ.formSize ∧
        (PNP.BasisFormulaBalancing.dyadicToBForm φ).bSize ≤
          40 * 3 ^ B.maxArity * φ.formSize ^ (8 + 2 * B.maxArity)) ∧
      (∀ {R : Type} [CommRing R] [Nontrivial R] (S : Nat) (D : PNP.Hyafil79.ArithCircuit R 1),
        D.toMvPoly = (PNP.Hyafil79.iteratedSquaringCircuit R S).toMvPoly → S ≤ D.pdepth) ∧
      (∀ {R : Type} [CommRing R] (S : Nat),
        (PNP.Hyafil79.canceledPowerCircuit R S).formalDegree = 2 ^ S ∧
        (PNP.Hyafil79.canceledPowerCircuit R S).toMvPoly = 0)) := by
  have hcb := boolean_spira_brent_vs_arithmetic_hyafil_contrast
  refine ⟨hcb.2.1, ?_, ?_, ?_, ?_⟩
  · intro R _ P hVP
    obtain ⟨cD, cE, F', hF'⟩ := hyafil_inVP_parallel_nc2_collapse P hVP
    exact ⟨cD, cE, F', fun m => let h := hF' m; ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1⟩⟩
  · intro R _ n C hWF d hhom hfdeg
    obtain ⟨hH, hD, heq⟩ := hyafil_vs_vsbr_parallel_bridge C hWF d hhom hfdeg
    exact ⟨heq, hH.2.2.1, hD.2.2.2.2.1, hD.2.2.1⟩
  · intro n C hWF d hhom hfdeg
    obtain ⟨hH, _, hD4, C3, h3_pol, _, h3_sz⟩ :=
      hyafil_to_algebraic_chasm_cascade C hWF d hhom hfdeg
    exact ⟨hH.2.2.2, hD4.2.2.2, hD4.2.2.1, C3, h3_pol, h3_sz⟩
  · refine ⟨fun B φ => let h := hcb.1 B φ; ⟨h.2.1, h.2.2⟩, hcb.2.2, fun {R} _ S => ?_⟩
    have hc := PNP.Hyafil79.canceledPowerCircuit_syntactic_vs_semantic_gap (R := R) S
    exact ⟨hc.2.2.1, hc.2.2.2.1⟩

end PNP.ParallelPolyEvalHyafil79Atlas
