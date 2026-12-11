/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MRS25NonAssocAlgebraCore
import PNP.IdealProofSystemCore

/-!
# Associative Commutative DAG Circuits & Homogenization (`MRS25`)

This module formalizes the foundational associative circuit and homogenization layer for
Mukhopadhyay, Ramya, and Shastri (*APPROX/RANDOM 2025*), bridging directly to
`PNP.MRS25NonAssocAlgebraCore`, `PNP.IdealProofSystemCore`, and
`PNP.RestrictedParseTreeNCCircuitPITCore`:

1. **Associative Commutative DAG Circuits & `Definition 6` (`Section 1`):**
   - Defines `AssocGate F n` (`.zero`, `.const`, `.var`, `.smul`, `.add`, `.mul`) and
     `AssocDAGCircuit F n`, with bridges from `IdealProofSystem.AlgCircuit` and
     `RestrictedParseTreeNCCircuitPITCore.ParseNCCircuit`.
   - Defines `CommTree` syntactic parse trees `gateParseTrees`, `allParseTrees`, product depth
     `commTreeProdDepth`, `Definition 6` (`IsUnambiguous`), and the exact `[MRS25-E2]`
     multiplication coefficient recurrence (`evalMul_coeff_unambiguous`) separating `m₁ = m₂`
     from `m₁ ≠ m₂`.
2. **Ambiguity- & Depth-Preserving Homogenization & Constant Elimination (`Section 2`):**
   - Implements `homogNonAssoc` separating the scalar degree-`0` constant term `constPart` from
     homogeneous degree `1..d` subcircuits with `size ≤ d^2 * s`, `0` `.const` gates, and
     `prodDepth ≤ maxProdDepth ≤ Δ`.
-/

set_option autoImplicit false

namespace PNP.MRS25HomogenizationCore

open scoped BigOperators
open PNP.MRS25NonAssocAlgebraCore
open PNP.FLOS20NonAssocHankelRankCore
open PNP.RestrictedParseTreeNCCircuitPITCore
open PNP.Nisan91NonCommABPCore
open PNP.IdealProofSystem

/-! ## Section 1: Associative Commutative DAG Circuits & Definition 6 (`IsUnambiguous`) -/

/-- Single gate in an associative commutative arithmetic DAG circuit over `F` and `n` variables.
`zero` carries `∅` parse trees, separating missing wires from scalar constants `.const c`. -/
inductive AssocGate (F : Type) (n : Nat) where
  | zero
  | const (c : F)
  | var (i : Fin n)
  | smul (c : F) (a : Nat)
  | add (a b : Nat)
  | mul (a b : Nat)
  deriving DecidableEq, Repr

/-- Associative commutative straight-line arithmetic DAG circuit over `F` and `n` variables. -/
structure AssocDAGCircuit (F : Type) (n : Nat) where
  gates : List (AssocGate F n)
  out : Nat
  deriving DecidableEq, Repr

/-- Number of gates (`size`) of an `AssocDAGCircuit`. -/
def AssocDAGCircuit.size {F : Type} {n : Nat} (C : AssocDAGCircuit F n) : Nat :=
  C.gates.length

/-- Local acyclicity predicate for an `AssocGate` at gate index `bound`. -/
def AssocGate.valid {F : Type} {n : Nat} (bound : Nat) : AssocGate F n → Bool
  | .zero => true
  | .const _ => true
  | .var _ => true
  | .smul _ a => decide (a < bound)
  | .add a b => decide (a < bound) && decide (b < bound)
  | .mul a b => decide (a < bound) && decide (b < bound)

/-- Sequential acyclicity predicate across a gate list starting at index `idx`. -/
def assocGatesValid {F : Type} {n : Nat} : Nat → List (AssocGate F n) → Bool
  | _, [] => true
  | idx, g :: gs => g.valid idx && assocGatesValid (idx + 1) gs

/-- Well-formedness predicate for `AssocDAGCircuit`: acyclic wires and `out < gates.length`. -/
def AssocDAGCircuit.WellFormed {F : Type} {n : Nat} (C : AssocDAGCircuit F n) : Bool :=
  assocGatesValid 0 C.gates && decide (C.out < C.gates.length)

/-- Constant-freeness predicate (`0` `.const` gates anywhere in the circuit). -/
def AssocDAGCircuit.IsConstFree {F : Type} {n : Nat} (C : AssocDAGCircuit F n) : Prop :=
  ∀ g ∈ C.gates, ∀ c : F, g ≠ .const c

/-- Compute per-gate product depths across an `AssocGate` list. -/
def evalAssocProdDepths {F : Type} {n : Nat} (ds : List Nat) : List (AssocGate F n) → List Nat
  | [] => ds
  | g :: gs =>
      let d := match g with
        | .zero => 0
        | .const _ => 0
        | .var _ => 0
        | .smul _ a => ds.getD a 0
        | .add a b => max (ds.getD a 0) (ds.getD b 0)
        | .mul a b => 1 + max (ds.getD a 0) (ds.getD b 0)
      evalAssocProdDepths (ds ++ [d]) gs

/-- Product depth (`Δ`) at the output gate of `C : AssocDAGCircuit F n`. -/
def AssocDAGCircuit.prodDepth {F : Type} {n : Nat} (C : AssocDAGCircuit F n) : Nat :=
  (evalAssocProdDepths [] C.gates).getD C.out 0

/-- Maximum product depth across all gates of `C : AssocDAGCircuit F n`. -/
def AssocDAGCircuit.maxProdDepth {F : Type} {n : Nat} (C : AssocDAGCircuit F n) : Nat :=
  (evalAssocProdDepths [] C.gates).foldl max 0

private theorem foldEval_len {α β : Type} (ev : List α → List β → List α)
    {step : List α → β → α} (heq : ∀ acc g gs, ev acc (g :: gs) = ev (acc ++ [step acc g]) gs)
    (hnil : ∀ acc, ev acc [] = acc) (acc : List α) (gs : List β) :
    (ev acc gs).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => rw [hnil, List.length_nil, Nat.add_zero]
  | cons g gs ih => rw [heq, ih, List.length_append, List.length_singleton, List.length_cons]; omega

private theorem foldEval_append {α β : Type} (ev : List α → List β → List α)
    {step : List α → β → α} (heq : ∀ acc g gs, ev acc (g :: gs) = ev (acc ++ [step acc g]) gs)
    (hnil : ∀ acc, ev acc [] = acc) (acc : List α) (s₁ s₂ : List β) :
    ev acc (s₁ ++ s₂) = ev (ev acc s₁) s₂ := by
  induction s₁ generalizing acc with
  | nil => rw [List.nil_append, hnil]
  | cons g s₁ ih => rw [List.cons_append, heq, ih, ← heq]

private theorem foldEval_prefix_getD {α β : Type} (ev : List α → List β → List α)
    {step : List α → β → α} (heq : ∀ acc g gs, ev acc (g :: gs) = ev (acc ++ [step acc g]) gs)
    (hnil : ∀ acc, ev acc [] = acc) (acc : List α) (gs : List β) (d0 : α) {k : Nat}
    (hk : k < acc.length) : (ev acc gs).getD k d0 = acc.getD k d0 := by
  induction gs generalizing acc with
  | nil => rw [hnil]
  | cons g gs ih =>
      rw [heq, ih _ (by simp; omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

/-- Length invariant for `evalAssocProdDepths`: `(evalAssocProdDepths ds gs).length = ds.length + gs.length`. -/
theorem evalAssocProdDepths_len {F : Type} {n : Nat}
    (ds : List Nat) (gs : List (AssocGate F n)) :
    (evalAssocProdDepths ds gs).length = ds.length + gs.length :=
  foldEval_len evalAssocProdDepths (fun _ _ _ => rfl) (fun _ => rfl) ds gs

/-- Append distributivity for `evalAssocProdDepths`. -/
theorem evalAssocProdDepths_append {F : Type} {n : Nat}
    (ds : List Nat) (gs₁ gs₂ : List (AssocGate F n)) :
    evalAssocProdDepths ds (gs₁ ++ gs₂) = evalAssocProdDepths (evalAssocProdDepths ds gs₁) gs₂ :=
  foldEval_append evalAssocProdDepths (fun _ _ _ => rfl) (fun _ => rfl) ds gs₁ gs₂

/-- Prefix preservation for `evalAssocProdDepths`: earlier entries `< ds.length` stay unchanged. -/
theorem evalAssocProdDepths_prefix_getD {F : Type} {n : Nat}
    (ds : List Nat) (gs : List (AssocGate F n)) {k : Nat} (hk : k < ds.length) :
    (evalAssocProdDepths ds gs).getD k 0 = ds.getD k 0 :=
  foldEval_prefix_getD evalAssocProdDepths (fun _ _ _ => rfl) (fun _ => rfl) ds gs 0 hk

private theorem evalAssocProdDepths_le_length {F : Type} {n : Nat} :
    ∀ (gs : List (AssocGate F n)) (ds : List Nat),
      (∀ d ∈ ds, d ≤ ds.length) → ∀ d ∈ evalAssocProdDepths ds gs, d ≤ ds.length + gs.length
  | [], _, hds, d, hd => by simpa using hds d hd
  | g :: gs, ds, hds, d, hd => by
      simp only [evalAssocProdDepths] at hd
      have hget : ∀ a, ds.getD a 0 ≤ ds.length := fun a => by
        rw [List.getD_eq_getElem?_getD]
        cases h : ds[a]? with | none => exact Nat.zero_le _ | some v => exact hds v (List.mem_of_getElem? h)
      let dnew := match g with
        | .zero => 0 | .const _ => 0 | .var _ => 0
        | .smul _ a => ds.getD a 0
        | .add a b => max (ds.getD a 0) (ds.getD b 0)
        | .mul a b => 1 + max (ds.getD a 0) (ds.getD b 0)
      have hnew : dnew ≤ ds.length + 1 := by
        cases g with
        | zero | const _ | var _ => exact Nat.zero_le _
        | smul _ a => exact le_trans (hget a) (Nat.le_succ _)
        | add a b => exact le_trans (max_le (hget a) (hget b)) (Nat.le_succ _)
        | mul a b => dsimp only [dnew]; rw [Nat.add_comm 1 _]; exact Nat.succ_le_succ (max_le (hget a) (hget b))
      have hrec := evalAssocProdDepths_le_length gs (ds ++ [dnew]) (fun x hx => by
        rw [List.length_append, List.length_singleton]
        rcases List.mem_append.mp hx with hx | hx
        · exact le_trans (hds x hx) (Nat.le_succ _)
        · rw [List.mem_singleton.mp hx]; exact hnew) d hd
      rw [List.length_append, List.length_singleton] at hrec; rw [List.length_cons]; omega

/-- Upper bound for `List.foldl max acc l` whenever `acc ≤ B` and every element of `l` is `≤ B`. -/
theorem list_foldl_max_le (l : List Nat) (acc B : Nat) (hacc : acc ≤ B)
    (hl : ∀ x ∈ l, x ≤ B) : l.foldl max acc ≤ B := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons y ys ih => exact ih _ (max_le hacc (hl y List.mem_cons_self)) fun x hx => hl x (List.mem_cons_of_mem _ hx)

/-- Every `AssocDAGCircuit` has `C.maxProdDepth ≤ C.size`. -/
theorem AssocDAGCircuit.maxProdDepth_le_size {F : Type} {n : Nat} (C : AssocDAGCircuit F n) :
    C.maxProdDepth ≤ C.size :=
  list_foldl_max_le _ 0 C.size (Nat.zero_le _) fun d hd => by
    simpa [AssocDAGCircuit.size] using evalAssocProdDepths_le_length C.gates [] (fun _ h => nomatch h) d hd

/-- Evaluate an `AssocGate` list at scalar inputs `x : Fin n → F`. -/
def evalAssocGatesIn {F : Type} [CommSemiring F] {n : Nat}
    (x : Fin n → F) (vals : List F) : List (AssocGate F n) → List F
  | [] => vals
  | g :: gs =>
      let v : F := match g with
        | .zero => 0
        | .const c => c
        | .var i => x i
        | .smul c a => c * vals.getD a 0
        | .add a b => vals.getD a 0 + vals.getD b 0
        | .mul a b => vals.getD a 0 * vals.getD b 0
      evalAssocGatesIn x (vals ++ [v]) gs

/-- Evaluate `C : AssocDAGCircuit F n` at point `x : Fin n → F`. -/
def AssocDAGCircuit.evalIn {F : Type} [CommSemiring F] {n : Nat}
    (C : AssocDAGCircuit F n) (x : Fin n → F) : F :=
  (evalAssocGatesIn x [] C.gates).getD C.out 0

/-- Evaluate an `AssocGate` list formally in `MvPolynomial (Fin n) F`. -/
noncomputable def evalAssocGatesMv {F : Type} [CommSemiring F] {n : Nat}
    (vals : List (MvPolynomial (Fin n) F)) :
    List (AssocGate F n) → List (MvPolynomial (Fin n) F)
  | [] => vals
  | g :: gs =>
      let v : MvPolynomial (Fin n) F := match g with
        | .zero => 0
        | .const c => MvPolynomial.C c
        | .var i => MvPolynomial.X i
        | .smul c a => c • vals.getD a 0
        | .add a b => vals.getD a 0 + vals.getD b 0
        | .mul a b => vals.getD a 0 * vals.getD b 0
      evalAssocGatesMv (vals ++ [v]) gs

/-- Formal multivariate polynomial computed at gate `v` of `C`. -/
noncomputable def AssocDAGCircuit.evalGateMv {F : Type} [CommSemiring F] {n : Nat}
    (C : AssocDAGCircuit F n) (v : Nat) : MvPolynomial (Fin n) F :=
  (evalAssocGatesMv [] C.gates).getD v 0

/-- Formal multivariate polynomial computed at the output gate of `C`. -/
noncomputable def AssocDAGCircuit.toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (C : AssocDAGCircuit F n) : MvPolynomial (Fin n) F :=
  C.evalGateMv C.out

/-- Length invariant for `evalAssocGatesMv`: `(evalAssocGatesMv vals gs).length = vals.length + gs.length`. -/
theorem evalAssocGatesMv_len {F : Type} [CommSemiring F] {n : Nat}
    (vals : List (MvPolynomial (Fin n) F)) (gs : List (AssocGate F n)) :
    (evalAssocGatesMv vals gs).length = vals.length + gs.length :=
  foldEval_len evalAssocGatesMv (fun _ _ _ => rfl) (fun _ => rfl) vals gs

/-- Append distributivity for `evalAssocGatesMv`. -/
theorem evalAssocGatesMv_append {F : Type} [CommSemiring F] {n : Nat}
    (vals : List (MvPolynomial (Fin n) F)) (gs₁ gs₂ : List (AssocGate F n)) :
    evalAssocGatesMv vals (gs₁ ++ gs₂) = evalAssocGatesMv (evalAssocGatesMv vals gs₁) gs₂ :=
  foldEval_append evalAssocGatesMv (fun _ _ _ => rfl) (fun _ => rfl) vals gs₁ gs₂

/-- Prefix preservation for `evalAssocGatesMv`: earlier entries `< vals.length` stay unchanged. -/
theorem evalAssocGatesMv_prefix_getD {F : Type} [CommSemiring F] {n : Nat}
    (vals : List (MvPolynomial (Fin n) F)) (gs : List (AssocGate F n))
    {k : Nat} (hk : k < vals.length) : (evalAssocGatesMv vals gs).getD k 0 = vals.getD k 0 :=
  foldEval_prefix_getD evalAssocGatesMv (fun _ _ _ => rfl) (fun _ => rfl) vals gs 0 hk

/-- Evaluating `C.toMvPoly` at `x : Fin n → F` agrees identically with `C.evalIn x`. -/
theorem AssocDAGCircuit.eval_toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (C : AssocDAGCircuit F n) (x : Fin n → F) :
    MvPolynomial.eval x C.toMvPoly = C.evalIn x := by
  have hgen : ∀ (gs : List (AssocGate F n)) (vals : List (MvPolynomial (Fin n) F)),
      evalAssocGatesIn x (vals.map (MvPolynomial.eval x)) gs =
        (evalAssocGatesMv vals gs).map (MvPolynomial.eval x) := by
    intro gs; induction gs with
    | nil => intro _; rfl
    | cons g gs ih =>
        intro vals; simp only [evalAssocGatesIn, evalAssocGatesMv]
        have hget : ∀ k, (vals.map (MvPolynomial.eval x)).getD k 0 =
            MvPolynomial.eval x (vals.getD k 0) := fun k => by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
          cases vals[k]? with | none => simp | some _ => rfl
        have hstep :
            (match g with
            | .zero => 0 | .const c => c | .var i => x i
            | .smul c a => c * (vals.map (MvPolynomial.eval x)).getD a 0
            | .add a b => (vals.map (MvPolynomial.eval x)).getD a 0 +
                (vals.map (MvPolynomial.eval x)).getD b 0
            | .mul a b => (vals.map (MvPolynomial.eval x)).getD a 0 *
                (vals.map (MvPolynomial.eval x)).getD b 0) =
            MvPolynomial.eval x (match g with
            | .zero => 0 | .const c => MvPolynomial.C c | .var i => MvPolynomial.X i
            | .smul c a => c • vals.getD a 0
            | .add a b => vals.getD a 0 + vals.getD b 0
            | .mul a b => vals.getD a 0 * vals.getD b 0) := by
          cases g with
          | zero => simp
          | const c => simp
          | var i => simp
          | smul c a => dsimp only; rw [hget a]; simp [Algebra.smul_def]
          | add a b => dsimp only; rw [hget a, hget b, map_add]
          | mul a b => dsimp only; rw [hget a, hget b, map_mul]
        rw [hstep, ← List.map_singleton, ← List.map_append]; exact ih _
  have h := hgen C.gates []
  simp only [List.map_nil] at h
  unfold AssocDAGCircuit.evalIn AssocDAGCircuit.toMvPoly AssocDAGCircuit.evalGateMv
  rw [h]; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  let res := evalAssocGatesMv [] C.gates
  cases res[C.out]? with
  | none => simp
  | some _ => rfl

/-- Embed an `IdealProofSystem.AlgCircuit R n` into an `AssocDAGCircuit R n`. -/
def ofAlgCircuit {R : Type} {n : Nat} (C : IdealProofSystem.AlgCircuit R n) :
    AssocDAGCircuit R n :=
  { gates := C.gates.map fun g => match g with
      | .const c => .const c
      | .var v => .var v
      | .add i j => .add i j
      | .mul i j => .mul i j
    out := C.out }

/-- Size preservation for `ofAlgCircuit`. -/
theorem ofAlgCircuit_size {R : Type} {n : Nat} (C : IdealProofSystem.AlgCircuit R n) :
    (ofAlgCircuit C).size = C.numGates := by
  simp [ofAlgCircuit, AssocDAGCircuit.size, IdealProofSystem.AlgCircuit.numGates]

/-- Well-formedness preservation for `ofAlgCircuit`. -/
theorem ofAlgCircuit_wellFormed {R : Type} {n : Nat} (C : IdealProofSystem.AlgCircuit R n) :
    C.WellFormed = true → (ofAlgCircuit C).WellFormed = true := by
  intro hwf
  simp only [IdealProofSystem.AlgCircuit.WellFormed, Bool.and_eq_true] at hwf
  simp only [AssocDAGCircuit.WellFormed, ofAlgCircuit, Bool.and_eq_true, List.length_map]
  refine ⟨?_, hwf.2⟩
  have hseq : ∀ (gs : List (IdealProofSystem.AlgGate R n)) (idx : Nat),
      IdealProofSystem.algGatesValid idx gs = true →
      assocGatesValid idx (gs.map fun g => match g with
        | .const c => .const c | .var v => .var v
        | .add i j => .add i j | .mul i j => .mul i j) = true := by
    intro gs; induction gs with
    | nil => intro _ _; rfl
    | cons g gs ih =>
        intro idx h
        simp only [IdealProofSystem.algGatesValid, Bool.and_eq_true] at h
        simp only [List.map_cons, assocGatesValid, Bool.and_eq_true]
        refine ⟨?_, ih _ h.2⟩
        cases g with
        | const _ => exact h.1
        | var _ => exact h.1
        | add _ _ => exact h.1
        | mul _ _ => exact h.1
  exact hseq C.gates 0 hwf.1

/-- Semantic equivalence of `ofAlgCircuit`: `(ofAlgCircuit C).toMvPoly` evaluates at every `x`
to `C.eval x` (and agrees formally with `evalAlgGates MvPolynomial.C MvPolynomial.X`). -/
theorem ofAlgCircuit_eval_toMvPoly {R : Type} [CommRing R] {n : Nat}
    (C : IdealProofSystem.AlgCircuit R n) (x : Fin n → R) :
    MvPolynomial.eval x (ofAlgCircuit C).toMvPoly = C.eval x := by
  have hgen : ∀ (gs : List (IdealProofSystem.AlgGate R n)) (vals : List R),
      evalAssocGatesIn x vals (gs.map fun g => match g with
        | .const c => .const c | .var v => .var v
        | .add i j => .add i j | .mul i j => .mul i j) =
        evalAlgGates (RingHom.id R) x vals gs := by
    intro gs; induction gs with
    | nil => intro _; rfl
    | cons g gs ih =>
        intro vals
        simp only [List.map_cons, evalAssocGatesIn, evalAlgGates]
        have hstep :
            (match (match g with
              | .const c => AssocGate.const c | .var v => AssocGate.var v
              | .add i j => AssocGate.add i j | .mul i j => AssocGate.mul i j) with
            | .zero => (0 : R) | .const c => c | .var i => x i
            | .smul c a => c * vals.getD a 0 | .add a b => vals.getD a 0 + vals.getD b 0
            | .mul a b => vals.getD a 0 * vals.getD b 0) =
            evalAlgGate (RingHom.id R) x vals g := by
          cases g <;> rfl
        rw [hstep]; exact ih _
  rw [AssocDAGCircuit.eval_toMvPoly]
  unfold AssocDAGCircuit.evalIn IdealProofSystem.AlgCircuit.eval
    IdealProofSystem.AlgCircuit.evalHom ofAlgCircuit
  dsimp only; rw [hgen]

/-- Embed a `RestrictedParseTreeNCCircuitPITCore.ParseNCCircuit` sequentially as an
`AssocDAGCircuit` over its commutative variables. -/
def ofParseNCCircuit {F : Type} [Semiring F] {n : Nat} (C : ParseNCCircuit F n) :
    AssocDAGCircuit F n :=
  { gates := (List.finRange C.size).map fun v => match C.gate v with
      | .zero => .zero
      | .var i => .var i
      | .smul c a => .smul c a.val
      | .add a b => .add a.val b.val
      | .mul a b => .mul a.val b.val
    out := C.out.val }

/-- Semantic equivalence of `ofParseNCCircuit`: `toMvPoly` equals `ncToMvPoly C.evalOut`
over every `[CommSemiring F]`. -/
theorem ofParseNCCircuit_toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (C : ParseNCCircuit F n) : (ofParseNCCircuit C).toMvPoly = ncToMvPoly C.evalOut := by
  let convGate : Fin C.size → AssocGate F n := fun v => match C.gate v with
    | .zero => .zero | .var i => .var i | .smul c a => .smul c a.val
    | .add a b => .add a.val b.val | .mul a b => .mul a.val b.val
  have hprefix : ∀ (k : Nat) (hk : k ≤ C.size),
      (evalAssocGatesMv [] ((List.finRange k).map fun u : Fin k =>
        convGate ⟨u.val, Nat.lt_of_lt_of_le u.isLt hk⟩)).length = k ∧
      ∀ (j : Nat) (hj : j < k),
        (evalAssocGatesMv [] ((List.finRange k).map fun u : Fin k =>
          convGate ⟨u.val, Nat.lt_of_lt_of_le u.isLt hk⟩)).getD j 0 =
          ncToMvPoly (C.evalGate ⟨j, Nat.lt_of_lt_of_le hj hk⟩) := by
    intro k; induction k with
    | zero => intro hk; refine ⟨rfl, fun j hj => by omega⟩
    | succ k ih =>
        intro hk; have hk' := Nat.le_of_succ_le hk; obtain ⟨hlen, hev⟩ := ih hk'
        have hmap : (List.finRange (k + 1)).map
            (fun u : Fin (k + 1) => convGate ⟨u.val, Nat.lt_of_lt_of_le u.isLt hk⟩) =
            (List.finRange k).map (fun u : Fin k =>
              convGate ⟨u.val, Nat.lt_of_lt_of_le u.isLt hk'⟩) ++ [convGate ⟨k, hk⟩] := by
          rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.map_map]; rfl
        rw [hmap, evalAssocGatesMv_append]
        set prev := evalAssocGatesMv ([] : List (MvPolynomial (Fin n) F))
          ((List.finRange k).map fun u : Fin k => convGate ⟨u.val, Nat.lt_of_lt_of_le u.isLt hk'⟩)
        have hlen_succ : (evalAssocGatesMv prev [convGate ⟨k, hk⟩]).length = k + 1 := by
          rw [evalAssocGatesMv_len, hlen, List.length_singleton]
        refine ⟨hlen_succ, fun j hj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
        · rw [evalAssocGatesMv_prefix_getD _ _ (hlen ▸ hj'), hev j hj']
        · have hget : (evalAssocGatesMv prev [convGate ⟨j, hk⟩]).getD j 0 = match convGate ⟨j, hk⟩ with
              | .zero => 0 | .const c => MvPolynomial.C c | .var i => MvPolynomial.X i
              | .smul c a => c • prev.getD a 0 | .add a b => prev.getD a 0 + prev.getD b 0
              | .mul a b => prev.getD a 0 * prev.getD b 0 := by
            simp only [evalAssocGatesMv, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_right (le_of_eq hlen), hlen, Nat.sub_self]; rfl
          rw [hget]; dsimp only [convGate]
          cases hgate : C.gate ⟨j, hk⟩ with
          | zero => simp [C.evalGate_zero ⟨j, hk⟩ hgate]
          | var i => simp [C.evalGate_var ⟨j, hk⟩ i hgate]
          | smul c a => dsimp only; rw [hev a.val a.isLt, C.evalGate_smul ⟨j, hk⟩ c a hgate, map_smul]
          | add a b =>
              dsimp only; rw [hev a.val a.isLt, hev b.val b.isLt, C.evalGate_add ⟨j, hk⟩ a b hgate, map_add]
          | mul a b =>
              dsimp only; rw [hev a.val a.isLt, hev b.val b.isLt, C.evalGate_mul ⟨j, hk⟩ a b hgate, map_mul]
  exact (hprefix C.size (le_refl _)).2 C.out.val C.out.isLt

/-- Syntactic product depth (`0` for leaf variables, `1 + max ...` for internal products) on
`LabelTree X`. -/
def treeProdDepth {X : Type} : LabelTree X → Nat
  | .leaf _ => 0
  | .node l r => 1 + max (treeProdDepth l) (treeProdDepth r)

/-- `treeProdDepth` is invariant under `CommTreeRel`. -/
theorem treeProdDepth_eq_of_commTreeRel {X : Type} :
    ∀ {t₁ t₂ : LabelTree X}, CommTreeRel t₁ t₂ → treeProdDepth t₁ = treeProdDepth t₂
  | .leaf _, .leaf _, .leaf _ => rfl
  | .node _ _, .node _ _, .node hl hr => by
      simp only [treeProdDepth, treeProdDepth_eq_of_commTreeRel hl, treeProdDepth_eq_of_commTreeRel hr]
  | .node _ _, .node _ _, .swap hl hr => by
      simp only [treeProdDepth, treeProdDepth_eq_of_commTreeRel hl, treeProdDepth_eq_of_commTreeRel hr,
        max_comm]

/-- Product depth (`0`-based) of a commutative parse tree `u : CommTree X`. -/
def commTreeProdDepth {X : Type} : CommTree X → Nat :=
  Quotient.lift treeProdDepth fun _ _ h => treeProdDepth_eq_of_commTreeRel h

/-- Product depth (`0`-based) of a leaf is `0`. -/
@[simp] theorem commTreeProdDepth_leaf {X : Type} (x : X) :
    commTreeProdDepth (commTreeLeaf x) = 0 := rfl

/-- Product depth (`0`-based) of an internal node is `1 + max` of child depths. -/
@[simp] theorem commTreeProdDepth_node {X : Type} (u₁ u₂ : CommTree X) :
    commTreeProdDepth (commTreeNode u₁ u₂) = 1 + max (commTreeProdDepth u₁) (commTreeProdDepth u₂) :=
  Quotient.inductionOn₂ u₁ u₂ fun _ _ => rfl

/-- Commutative exponent vector `Fin m →₀ ℕ` of a `LabelTree (Fin m)`. -/
noncomputable def treeCommMonom {m : Nat} : LabelTree (Fin m) → (Fin m →₀ Nat)
  | .leaf i => Finsupp.single i 1
  | .node l r => treeCommMonom l + treeCommMonom r

/-- `treeCommMonom` is invariant under `CommTreeRel`. -/
theorem treeCommMonom_eq_of_commTreeRel {m : Nat} :
    ∀ {t₁ t₂ : LabelTree (Fin m)}, CommTreeRel t₁ t₂ → treeCommMonom t₁ = treeCommMonom t₂
  | .leaf _, .leaf _, .leaf _ => rfl
  | .node _ _, .node _ _, .node hl hr => by
      simp only [treeCommMonom, treeCommMonom_eq_of_commTreeRel hl, treeCommMonom_eq_of_commTreeRel hr]
  | .node _ _, .node _ _, .swap hl hr => by
      simp only [treeCommMonom, treeCommMonom_eq_of_commTreeRel hl, treeCommMonom_eq_of_commTreeRel hr,
        add_comm]

/-- Commutative exponent vector `Fin m →₀ ℕ` generated by `u : CommTree (Fin m)`. -/
noncomputable def commTreeMonom {m : Nat} : CommTree (Fin m) → (Fin m →₀ Nat) :=
  Quotient.lift treeCommMonom fun _ _ h => treeCommMonom_eq_of_commTreeRel h

/-- Commutative exponent vector of a leaf variable `i` is `Finsupp.single i 1`. -/
@[simp] theorem commTreeMonom_leaf {m : Nat} (i : Fin m) :
    commTreeMonom (commTreeLeaf i) = Finsupp.single i 1 := rfl

/-- Commutative exponent vector of an internal node adds its children's vectors. -/
@[simp] theorem commTreeMonom_node {m : Nat} (u₁ u₂ : CommTree (Fin m)) :
    commTreeMonom (commTreeNode u₁ u₂) = commTreeMonom u₁ + commTreeMonom u₂ :=
  Quotient.inductionOn₂ u₁ u₂ fun _ _ => rfl

/-- Sum of exponents of `commTreeMonom u` equals `u.deg` (`≥ 1`). -/
theorem commTreeMonom_sum_eq_deg {m : Nat} (u : CommTree (Fin m)) :
    (∑ i : Fin m, commTreeMonom u i) = u.deg := by
  refine Quotient.inductionOn u fun t => ?_
  change (∑ i : Fin m, treeCommMonom t i) = t.deg
  induction t with
  | leaf _ => simp [treeCommMonom, LabelTree.deg]
  | node l r ihl ihr =>
      simp only [treeCommMonom, Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib,
        LabelTree.deg, ihl, ihr]

/-- Finite set of `CommTree` parse trees generated at every gate of an `AssocGate` list. -/
def evalAssocParseTrees {F : Type} {m : Nat}
    (acc : List (Finset (CommTree (Fin m)))) :
    List (AssocGate F m) → List (Finset (CommTree (Fin m)))
  | [] => acc
  | g :: gs =>
      let S : Finset (CommTree (Fin m)) := match g with
        | .zero => ∅
        | .const _ => ∅
        | .var i => {commTreeLeaf i}
        | .smul _ a => acc.getD a ∅
        | .add a b => acc.getD a ∅ ∪ acc.getD b ∅
        | .mul a b =>
            (acc.getD a ∅ ×ˢ acc.getD b ∅).image fun p => commTreeNode p.1 p.2
      evalAssocParseTrees (acc ++ [S]) gs

/-- Syntactic parse trees reaching gate `v` of `C : AssocDAGCircuit F m`. -/
def AssocDAGCircuit.gateParseTrees {F : Type} {m : Nat}
    (C : AssocDAGCircuit F m) (v : Nat) : Finset (CommTree (Fin m)) :=
  (evalAssocParseTrees [] C.gates).getD v ∅

/-- Union of all syntactic parse trees occurring at any gate of `C : AssocDAGCircuit F m`. -/
def AssocDAGCircuit.allParseTrees {F : Type} {m : Nat}
    (C : AssocDAGCircuit F m) : Finset (CommTree (Fin m)) :=
  (Finset.range C.size).biUnion C.gateParseTrees

/-- Length invariant for `evalAssocParseTrees`. -/
theorem evalAssocParseTrees_len {F : Type} {m : Nat}
    (acc : List (Finset (CommTree (Fin m)))) (gs : List (AssocGate F m)) :
    (evalAssocParseTrees acc gs).length = acc.length + gs.length :=
  foldEval_len evalAssocParseTrees (fun _ _ _ => rfl) (fun _ => rfl) acc gs

/-- Append distributivity for `evalAssocParseTrees`. -/
theorem evalAssocParseTrees_append {F : Type} {m : Nat}
    (acc : List (Finset (CommTree (Fin m)))) (gs₁ gs₂ : List (AssocGate F m)) :
    evalAssocParseTrees acc (gs₁ ++ gs₂) = evalAssocParseTrees (evalAssocParseTrees acc gs₁) gs₂ :=
  foldEval_append evalAssocParseTrees (fun _ _ _ => rfl) (fun _ => rfl) acc gs₁ gs₂

/-- Prefix preservation for `evalAssocParseTrees`: earlier entries `< acc.length` stay unchanged. -/
theorem evalAssocParseTrees_prefix_getD {F : Type} {m : Nat}
    (acc : List (Finset (CommTree (Fin m)))) (gs : List (AssocGate F m))
    {k : Nat} (hk : k < acc.length) : (evalAssocParseTrees acc gs).getD k ∅ = acc.getD k ∅ :=
  foldEval_prefix_getD evalAssocParseTrees (fun _ _ _ => rfl) (fun _ => rfl) acc gs ∅ hk

/-- **MRS25 Definition 6 (`AssocDAGCircuit.IsUnambiguous`):**
A constant-free associative commutative circuit `C` is unambiguous if distinct parse trees across
all gates of `C` generate distinct commutative monomials `commTreeMonom`. -/
def AssocDAGCircuit.IsUnambiguous {F : Type} {m : Nat} (C : AssocDAGCircuit F m) : Prop :=
  C.IsConstFree ∧
  ∀ u₁ ∈ C.allParseTrees, ∀ u₂ ∈ C.allParseTrees,
    commTreeMonom u₁ = commTreeMonom u₂ → u₁ = u₂

/-- Vector of coefficients of monomial `α` across all gates `0..C.size-1` of `C`. -/
noncomputable def gateMonomVec {F : Type} [CommSemiring F] {m : Nat}
    (C : AssocDAGCircuit F m) (α : Fin m →₀ Nat) : Fin C.size → F :=
  fun v => (C.evalGateMv v.val).coeff α

private theorem list_getD_concat_len {α : Type*} (l : List α) (x d0 : α) {k : Nat} (hk : l.length = k) :
    (l ++ [x]).getD k d0 = x := by
  subst hk; simp

/-- In any constant-free `AssocDAGCircuit`, every monomial in `support (evalGateMv v)` comes from
some parse tree in `gateParseTrees v` (so in particular `coeff 0 = 0`, `[MRS25-E4]`). -/
theorem evalGateMv_support_subset_parseTrees {F : Type} [CommSemiring F] {m : Nat}
    (C : AssocDAGCircuit F m) (hcf : C.IsConstFree) (v : Nat) :
    ∀ α ∈ (C.evalGateMv v).support, ∃ u ∈ C.gateParseTrees v, commTreeMonom u = α := by
  have hgen : ∀ (gs : List (AssocGate F m)) (mvs : List (MvPolynomial (Fin m) F))
      (pts : List (Finset (CommTree (Fin m)))), (∀ g ∈ gs, ∀ c : F, g ≠ .const c) → mvs.length = pts.length →
      (∀ k, ∀ α ∈ (mvs.getD k 0).support, ∃ u ∈ pts.getD k ∅, commTreeMonom u = α) →
      ∀ k, ∀ α ∈ ((evalAssocGatesMv mvs gs).getD k 0).support,
        ∃ u ∈ (evalAssocParseTrees pts gs).getD k ∅, commTreeMonom u = α := by
    intro gs; induction gs with
    | nil => intro _ _ _ _ hm k α hα; exact hm k α hα
    | cons g gs ih =>
        intro mvs pts hcf' hlen hm k α hα
        simp only [evalAssocGatesMv, evalAssocParseTrees] at hα ⊢
        refine ih _ _ (fun g' hg' => hcf' g' (List.mem_cons_of_mem _ hg')) (by simp [hlen]) ?_ k α hα
        intro j β hβ; rcases lt_trichotomy j mvs.length with hj | rfl | hj
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj,
            List.getElem?_append_left (hlen ▸ hj)] at hβ ⊢; exact hm j β hβ
        · rw [list_getD_concat_len _ _ _ rfl] at hβ
          rw [list_getD_concat_len _ _ _ hlen.symm]
          cases g with
          | zero => simp at hβ
          | const c => exact absurd rfl (hcf' (.const c) List.mem_cons_self c)
          | var i =>
              have hβeq : β = Finsupp.single i 1 := by
                by_contra hne
                exact MvPolynomial.mem_support_iff.mp hβ (by simp [MvPolynomial.coeff_X, Ne.symm hne])
              exact ⟨commTreeLeaf i, Finset.mem_singleton_self _, by simp [hβeq]⟩
          | smul c a =>
              exact hm a β (MvPolynomial.mem_support_iff.mpr fun h0 =>
                MvPolynomial.mem_support_iff.mp hβ (by rw [MvPolynomial.coeff_smul, h0, smul_zero]))
          | add a b =>
              rcases Finset.mem_union.mp (MvPolynomial.support_add hβ) with ha | hb
              · obtain ⟨u, hu, heq⟩ := hm a β ha; exact ⟨u, Finset.mem_union_left _ hu, heq⟩
              · obtain ⟨u, hu, heq⟩ := hm b β hb; exact ⟨u, Finset.mem_union_right _ hu, heq⟩
          | mul a b =>
              have hne := MvPolynomial.mem_support_iff.mp hβ; rw [MvPolynomial.coeff_mul] at hne
              obtain ⟨⟨α₁, α₂⟩, hadd, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
              obtain ⟨u₁, hu₁, rfl⟩ := hm a α₁ (MvPolynomial.mem_support_iff.mpr fun h0 => hterm (by rw [h0, zero_mul]))
              obtain ⟨u₂, hu₂, rfl⟩ := hm b α₂ (MvPolynomial.mem_support_iff.mpr fun h0 => hterm (by rw [h0, mul_zero]))
              exact ⟨commTreeNode u₁ u₂, Finset.mem_image.mpr ⟨(u₁, u₂), Finset.mem_product.mpr ⟨hu₁, hu₂⟩, rfl⟩,
                by simp [Finset.mem_antidiagonal.mp hadd]⟩
        · simp only [List.getD_eq_getElem?_getD] at hβ
          rw [List.getElem?_eq_none (by simp; omega)] at hβ; simp at hβ
  exact fun α hα => hgen C.gates [] [] hcf rfl (fun _ _ h => by simp at h) v α hα

/-- In a constant-free `AssocDAGCircuit`, every gate has constant term `coeff 0 = 0` (`[MRS25-E4]`). -/
theorem evalGateMv_coeff_zero_of_constFree {F : Type} [CommSemiring F] {m : Nat}
    (C : AssocDAGCircuit F m) (hcf : C.IsConstFree) (v : Nat) :
    (C.evalGateMv v).coeff 0 = 0 := by
  by_contra hnz
  obtain ⟨u, _, hu⟩ := evalGateMv_support_subset_parseTrees C hcf v 0 (MvPolynomial.mem_support_iff.mpr hnz)
  have hsum := commTreeMonom_sum_eq_deg u; rw [hu] at hsum
  have h1 := commTree_one_le_deg u; simp at hsum; omega

/-- Every `u ∈ C.gateParseTrees v` has `commTreeProdDepth u ≤ depth(v)`. -/
theorem commTreeProdDepth_le_gateDepth {F : Type} {m : Nat}
    (C : AssocDAGCircuit F m) (v : Nat) :
    ∀ u ∈ C.gateParseTrees v, commTreeProdDepth u ≤ (evalAssocProdDepths [] C.gates).getD v 0 := by
  have hgen : ∀ (gs : List (AssocGate F m)) (pts : List (Finset (CommTree (Fin m)))) (ds : List Nat),
      pts.length = ds.length → (∀ k, ∀ u ∈ pts.getD k ∅, commTreeProdDepth u ≤ ds.getD k 0) →
      ∀ k, ∀ u ∈ (evalAssocParseTrees pts gs).getD k ∅,
        commTreeProdDepth u ≤ (evalAssocProdDepths ds gs).getD k 0 := by
    intro gs; induction gs with
    | nil => intro _ _ _ h k u hu; exact h k u hu
    | cons g gs ih =>
        intro pts ds hlen h k u hu; simp only [evalAssocParseTrees, evalAssocProdDepths] at hu ⊢
        refine ih _ _ (by simp [hlen]) ?_ k u hu
        intro j w hw; rcases lt_trichotomy j pts.length with hj | rfl | hj
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj,
            List.getElem?_append_left (hlen ▸ hj)] at hw ⊢; exact h j w hw
        · rw [list_getD_concat_len _ _ _ rfl] at hw
          rw [list_getD_concat_len _ _ _ hlen.symm]
          cases g with
          | zero | const _ => simp at hw
          | var i => rw [Finset.mem_singleton.mp hw]; simp
          | smul _ a => exact h a w hw
          | add a b =>
              rcases Finset.mem_union.mp hw with ha | hb
              · exact le_trans (h a w ha) (le_max_left _ _)
              · exact le_trans (h b w hb) (le_max_right _ _)
          | mul a b =>
              rcases Finset.mem_image.mp hw with ⟨⟨u₁, u₂⟩, hab, rfl⟩
              rcases Finset.mem_product.mp hab with ⟨hu₁, hu₂⟩
              simpa [commTreeProdDepth_node] using Nat.succ_le_succ (max_le_max (h a u₁ hu₁) (h b u₂ hu₂))
        · simp only [List.getD_eq_getElem?_getD] at hw
          rw [List.getElem?_eq_none (by simp; omega)] at hw; simp at hw
  exact hgen C.gates [] [] rfl (fun _ _ h => by simp at h) v

private theorem list_foldl_max_ge_init (xs : List Nat) (z : Nat) :
    z ≤ xs.foldl max z := by
  induction xs generalizing z with
  | nil => exact le_rfl
  | cons y ys ih => exact le_trans (le_max_left z y) (ih (max z y))

private theorem list_getD_le_foldl_max (l : List Nat) (acc i : Nat) :
    l.getD i 0 ≤ l.foldl max acc := by
  induction l generalizing acc i with
  | nil => simp [List.getD_eq_getElem?_getD]
  | cons x xs ih =>
      cases i with
      | zero =>
          simp only [List.foldl_cons, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
          exact le_trans (le_max_right acc x) (list_foldl_max_ge_init xs (max acc x))
      | succ j => simpa [List.foldl_cons, List.getD_eq_getElem?_getD] using ih (max acc x) j

/-- Every `u ∈ C.allParseTrees` has `commTreeProdDepth u ≤ C.maxProdDepth`. -/
theorem commTreeProdDepth_le_maxProdDepth {F : Type} {m : Nat}
    (C : AssocDAGCircuit F m) {u : CommTree (Fin m)} (hu : u ∈ C.allParseTrees) :
    commTreeProdDepth u ≤ C.maxProdDepth := by
  rcases Finset.mem_biUnion.mp hu with ⟨v, _, huv⟩
  exact (commTreeProdDepth_le_gateDepth C v u huv).trans (list_getD_le_foldl_max _ 0 v)

private theorem assocGate_valid_of_wellFormed {F : Type} {n : Nat} :
    ∀ (gs : List (AssocGate F n)) (idx : Nat), assocGatesValid idx gs = true →
      ∀ {k : Nat} (hk : k < gs.length), (gs[k]'hk).valid (idx + k) = true
  | [], _, _, k, hk => by simp at hk
  | g :: gs, idx, h, 0, _ => by
      simp only [assocGatesValid, Bool.and_eq_true] at h
      simpa using h.1
  | _ :: gs, idx, h, k + 1, hk => by
      simp only [assocGatesValid, Bool.and_eq_true] at h
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using
        assocGate_valid_of_wellFormed gs (idx + 1) h.2 (Nat.lt_of_succ_lt_succ hk)

private theorem list_split_at {α : Type*} (l : List α) {k : Nat} (hk : k < l.length) :
    (l.take k ++ [l[k]'hk]) ++ l.drop (k + 1) = l := by
  have h1 : l.drop k = l[k]'hk :: l.drop (k + 1) := List.drop_eq_getElem_cons hk
  calc (l.take k ++ [l[k]'hk]) ++ l.drop (k + 1)
      = l.take k ++ (l[k]'hk :: l.drop (k + 1)) := by simp
    _ = l.take k ++ l.drop k := by rw [h1]
    _ = l := List.take_append_drop k l

private theorem eval_prefix_gate_eq {α β : Type} (ev : List α → List β → List α)
    (step : List α → β → α) (heq : ∀ acc g rest, ev acc (g :: rest) = ev (acc ++ [step acc g]) rest)
    (hlen : ∀ acc rest, (ev acc rest).length = acc.length + rest.length)
    (happ : ∀ acc s₁ s₂, ev acc (s₁ ++ s₂) = ev (ev acc s₁) s₂) (d0 : α)
    (hpref : ∀ acc rest {x}, x < acc.length → (ev acc rest).getD x d0 = acc.getD x d0)
    (gs : List β) {v : Nat} (hv : v < gs.length) :
    (∀ x < v, (ev [] (gs.take v)).getD x d0 = (ev [] gs).getD x d0) ∧
    (ev [] gs).getD v d0 = step (ev [] (gs.take v)) (gs[v]'hv) := by
  have hsplit := list_split_at gs hv
  have hpre_len : (gs.take v).length = v := by simp [List.length_take, Nat.min_eq_left (le_of_lt hv)]
  have htop : ev [] gs = ev (ev (ev [] (gs.take v)) [gs[v]'hv]) (gs.drop (v + 1)) := by
    conv_lhs => rw [← hsplit, happ, happ]
  refine ⟨fun x hx => ?_, ?_⟩
  · conv_rhs =>
      rw [htop, hpref _ _ (by rw [hlen, hlen, List.length_nil, Nat.zero_add, hpre_len,
          List.length_singleton]; omega),
        hpref _ _ (by rw [hlen, List.length_nil, Nat.zero_add, hpre_len]; exact hx)]
  · conv_lhs =>
      rw [htop, hpref _ _ (by rw [hlen, hlen, List.length_nil, Nat.zero_add, hpre_len,
          List.length_singleton]; omega),
        heq, hpref _ _ (by rw [List.length_append, hlen, List.length_nil, Nat.zero_add, hpre_len,
          List.length_singleton]; omega)]
    have hplen : (ev [] (gs.take v)).length = v := by rw [hlen, List.length_nil, Nat.zero_add, hpre_len]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq hplen), hplen,
      Nat.sub_self, List.getElem?_singleton, ite_true, Option.getD_some]

/-- Unfolding formula for `evalGateMv` at any gate `v` of a well-formed `AssocDAGCircuit`. -/
theorem AssocDAGCircuit.evalGateMv_gate {F : Type} [CommSemiring F] {m : Nat}
    (C : AssocDAGCircuit F m) (hwf : C.WellFormed = true) (v : Fin C.size) :
    C.evalGateMv v.val = match C.gates[v.val]'v.isLt with
      | .zero => 0
      | .const c => MvPolynomial.C c
      | .var i => MvPolynomial.X i
      | .smul c a => c • C.evalGateMv a
      | .add a b => C.evalGateMv a + C.evalGateMv b
      | .mul a b => C.evalGateMv a * C.evalGateMv b := by
  have hval := assocGate_valid_of_wellFormed C.gates 0 (Bool.and_eq_true _ _ |>.mp hwf).1 v.isLt
  rw [Nat.zero_add] at hval
  obtain ⟨hmv, hv_eval⟩ := eval_prefix_gate_eq (evalAssocGatesMv (F := F) (n := m))
    (fun acc g => match g with
      | .zero => 0 | .const c => MvPolynomial.C c | .var i => MvPolynomial.X i
      | .smul c a => c • acc.getD a 0 | .add a b => acc.getD a 0 + acc.getD b 0
      | .mul a b => acc.getD a 0 * acc.getD b 0)
    (fun _ _ _ => rfl) evalAssocGatesMv_len evalAssocGatesMv_append 0
    (fun acc rest _ hx => evalAssocGatesMv_prefix_getD acc rest hx) C.gates v.isLt
  change (evalAssocGatesMv [] C.gates).getD v.val 0 = _
  rw [hv_eval]
  cases hgate : C.gates[v.val]'v.isLt with
  | zero => rfl | const _ => rfl | var _ => rfl
  | smul c a =>
      rw [hgate] at hval; simp only [AssocGate.valid, decide_eq_true_eq] at hval
      exact congrArg (c • ·) (hmv a hval)
  | add a b =>
      rw [hgate] at hval; simp only [AssocGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
      exact congrArg₂ (· + ·) (hmv a hval.1) (hmv b hval.2)
  | mul a b =>
      rw [hgate] at hval; simp only [AssocGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
      exact congrArg₂ (· * ·) (hmv a hval.1) (hmv b hval.2)

/-- Unfolding formula for `gateParseTrees` at any gate `v` of a well-formed `AssocDAGCircuit`. -/
theorem AssocDAGCircuit.gateParseTrees_gate {F : Type} {m : Nat}
    (C : AssocDAGCircuit F m) (hwf : C.WellFormed = true) (v : Fin C.size) :
    C.gateParseTrees v.val = match C.gates[v.val]'v.isLt with
      | .zero => ∅
      | .const _ => ∅
      | .var i => {commTreeLeaf i}
      | .smul _ a => C.gateParseTrees a
      | .add a b => C.gateParseTrees a ∪ C.gateParseTrees b
      | .mul a b => (C.gateParseTrees a ×ˢ C.gateParseTrees b).image fun p => commTreeNode p.1 p.2 := by
  have hval := assocGate_valid_of_wellFormed C.gates 0 (Bool.and_eq_true _ _ |>.mp hwf).1 v.isLt
  rw [Nat.zero_add] at hval
  obtain ⟨hmv, hv_eval⟩ := eval_prefix_gate_eq (evalAssocParseTrees (F := F) (m := m))
    (fun acc g => match g with
      | .zero => ∅ | .const _ => ∅ | .var i => {commTreeLeaf i}
      | .smul _ a => acc.getD a ∅ | .add a b => acc.getD a ∅ ∪ acc.getD b ∅
      | .mul a b => (acc.getD a ∅ ×ˢ acc.getD b ∅).image fun p => commTreeNode p.1 p.2)
    (fun _ _ _ => rfl) evalAssocParseTrees_len evalAssocParseTrees_append ∅
    (fun acc rest _ hx => evalAssocParseTrees_prefix_getD acc rest hx) C.gates v.isLt
  change (evalAssocParseTrees [] C.gates).getD v.val ∅ = _
  rw [hv_eval]
  cases hgate : C.gates[v.val]'v.isLt with
  | zero => rfl | const _ => rfl | var _ => rfl
  | smul _ a =>
      rw [hgate] at hval; simp only [AssocGate.valid, decide_eq_true_eq] at hval; exact hmv a hval
  | add a b =>
      rw [hgate] at hval; simp only [AssocGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
      exact congrArg₂ (· ∪ ·) (hmv a hval.1) (hmv b hval.2)
  | mul a b =>
      rw [hgate] at hval; simp only [AssocGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
      exact congrArg (Finset.image fun p => commTreeNode p.1 p.2) (congrArg₂ (· ×ˢ ·) (hmv a hval.1) (hmv b hval.2))

private theorem sum_antidiagonal_pair_or_self {F α : Type} [CommSemiring F] [AddCommMonoid α]
    [DecidableEq α] [Finset.HasAntidiagonal α] (f g : α → F) (a b : α)
    (hsupp : ∀ p ∈ Finset.antidiagonal (a + b), f p.1 ≠ 0 → g p.2 ≠ 0 → p = (a, b) ∨ p = (b, a)) :
    (∑ p ∈ Finset.antidiagonal (a + b), f p.1 * g p.2) =
      if a = b then f a * g a else f a * g b + f b * g a := by
  classical
  split_ifs with heq
  · trans f a * g b
    · refine Finset.sum_eq_single (a, b) ?_ ?_
      · intro p hp hne
        by_cases hpa : f p.1 = 0
        · rw [hpa, zero_mul]
        · by_cases hpb : g p.2 = 0
          · rw [hpb, mul_zero]
          · exfalso; rcases hsupp p hp hpa hpb with h1 | h2
            · exact hne h1
            · exact hne (by rw [h2, heq])
      · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr rfl) hnot
    · rw [heq]
  · have hne_p : (a, b) ≠ (b, a) := fun h => heq (congrArg Prod.fst h)
    rw [← Finset.sum_subset (s₁ := {(a, b), (b, a)}) (fun p hp => by
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact Finset.mem_antidiagonal.mpr rfl
      · rw [Finset.mem_singleton.mp hp']; exact Finset.mem_antidiagonal.mpr (add_comm _ _))]
    · exact Finset.sum_pair hne_p
    · intro p hp hnot
      by_cases hpa : f p.1 = 0
      · rw [hpa, zero_mul]
      · by_cases hpb : g p.2 = 0
        · rw [hpb, mul_zero]
        · exfalso; apply hnot; rcases hsupp p hp hpa hpb with h1 | h2
          · rw [h1]; exact Finset.mem_insert_self _ _
          · rw [h2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-- **`[MRS25-E2]` Unambiguous Product-Gate Coefficient Identity (`evalMul_coeff_unambiguous`):**
At any multiplication gate `v = .mul a b` of a well-formed, unambiguous circuit `C`, and any
parse tree `commTreeNode L R ∈ C.allParseTrees`, the coefficient of `commTreeMonom (commTreeNode L R)`
equals `v_L(a) * v_L(b)` when `m_L = m_R` (`[MRS25-E2]`, no factor-of-2 double counting!) and
`v_L(a) * v_R(b) + v_R(a) * v_L(b)` when `m_L ≠ m_R`. If `u = commTreeLeaf i`, the coefficient
at any `.mul` gate is `0`. -/
theorem evalMul_coeff_unambiguous {F : Type} [CommSemiring F] {m : Nat}
    (C : AssocDAGCircuit F m) (hwf : C.WellFormed = true) (huna : C.IsUnambiguous)
    (v : Fin C.size) {a b : Nat} (hv : C.gates[v.val]'v.isLt = .mul a b) :
    (∀ i : Fin m, (C.evalGateMv v.val).coeff (Finsupp.single i 1) = 0) ∧
    (∀ L R : CommTree (Fin m), commTreeNode L R ∈ C.allParseTrees →
      let mL := commTreeMonom L; let mR := commTreeMonom R
      (C.evalGateMv v.val).coeff (mL + mR) =
        if mL = mR then (C.evalGateMv a).coeff mL * (C.evalGateMv b).coeff mL
        else (C.evalGateMv a).coeff mL * (C.evalGateMv b).coeff mR +
             (C.evalGateMv a).coeff mR * (C.evalGateMv b).coeff mL) := by
  have hwf_gs : assocGatesValid 0 C.gates = true := (Bool.and_eq_true _ _ |>.mp hwf).1
  have hval := assocGate_valid_of_wellFormed C.gates 0 hwf_gs v.isLt
  rw [Nat.zero_add, hv] at hval
  simp only [AssocGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
  have ha_mem : ∀ u ∈ C.gateParseTrees a, u ∈ C.allParseTrees := fun u hu =>
    Finset.mem_biUnion.mpr ⟨a, Finset.mem_range.mpr (Nat.lt_trans hval.1 v.isLt), hu⟩
  have hb_mem : ∀ u ∈ C.gateParseTrees b, u ∈ C.allParseTrees := fun u hu =>
    Finset.mem_biUnion.mpr ⟨b, Finset.mem_range.mpr (Nat.lt_trans hval.2 v.isLt), hu⟩
  have hmul_eq : C.evalGateMv v.val = C.evalGateMv a * C.evalGateMv b := by
    rw [C.evalGateMv_gate hwf v, hv]
  constructor
  · intro i; rw [hmul_eq, MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    by_cases hpa : (C.evalGateMv a).coeff p.1 = 0
    · rw [hpa, zero_mul]
    · by_cases hpb : (C.evalGateMv b).coeff p.2 = 0
      · rw [hpb, mul_zero]
      · exfalso
        obtain ⟨u₁, _, hu₁⟩ := evalGateMv_support_subset_parseTrees C huna.1 a p.1
          (MvPolynomial.mem_support_iff.mpr hpa)
        obtain ⟨u₂, _, hu₂⟩ := evalGateMv_support_subset_parseTrees C huna.1 b p.2
          (MvPolynomial.mem_support_iff.mpr hpb)
        have hsum := congrArg (fun f : Fin m →₀ Nat => ∑ j : Fin m, f j)
          (Finset.mem_antidiagonal.mp hp)
        rw [← hu₁, ← hu₂] at hsum
        simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, commTreeMonom_sum_eq_deg,
          Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hsum
        have := commTree_one_le_deg u₁; have := commTree_one_le_deg u₂; omega
  · intro L R hLR
    dsimp only
    rw [hmul_eq, MvPolynomial.coeff_mul]
    have hp_classify : ∀ p ∈ Finset.antidiagonal (commTreeMonom L + commTreeMonom R),
        (C.evalGateMv a).coeff p.1 ≠ 0 → (C.evalGateMv b).coeff p.2 ≠ 0 →
        p = (commTreeMonom L, commTreeMonom R) ∨ p = (commTreeMonom R, commTreeMonom L) := by
      intro p hp hpa hpb
      obtain ⟨u₁, hu₁, heq₁⟩ := evalGateMv_support_subset_parseTrees C huna.1 a p.1
        (MvPolynomial.mem_support_iff.mpr hpa)
      obtain ⟨u₂, hu₂, heq₂⟩ := evalGateMv_support_subset_parseTrees C huna.1 b p.2
        (MvPolynomial.mem_support_iff.mpr hpb)
      have hunode_v : commTreeNode u₁ u₂ ∈ C.gateParseTrees v.val := by
        rw [C.gateParseTrees_gate hwf v, hv]
        exact Finset.mem_image.mpr ⟨(u₁, u₂), Finset.mem_product.mpr ⟨hu₁, hu₂⟩, rfl⟩
      have hunode_all : commTreeNode u₁ u₂ ∈ C.allParseTrees :=
        Finset.mem_biUnion.mpr ⟨v.val, Finset.mem_range.mpr v.isLt, hunode_v⟩
      have hmeq : commTreeMonom (commTreeNode u₁ u₂) = commTreeMonom (commTreeNode L R) := by
        rw [commTreeMonom_node, commTreeMonom_node, heq₁, heq₂, Finset.mem_antidiagonal.mp hp]
      have hueq : commTreeNode u₁ u₂ = commTreeNode L R := huna.2 _ hunode_all _ hLR hmeq
      rcases commTreeNode_eq_iff.mp hueq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (Prod.ext heq₁.symm heq₂.symm)
      · exact Or.inr (Prod.ext heq₁.symm heq₂.symm)
    exact sum_antidiagonal_pair_or_self (fun q => (C.evalGateMv a).coeff q)
      (fun q => (C.evalGateMv b).coeff q) (commTreeMonom L) (commTreeMonom R) hp_classify

/-! ## Section 2: Ambiguity- & Depth-Preserving Homogenization & Constant Elimination -/

/-- Degree-`0` constant evaluation along `NonAssocGate`s of `C`. -/
def evalNonAssocConstPart {F : Type} [CommSemiring F] {n : Nat}
    (vals : List F) : List (NonAssocGate F n) → List F
  | [] => vals
  | g :: gs =>
      let c : F := match g with
        | .const x => x
        | .var _ => 0
        | .linComb c₁ a c₂ b => c₁ * vals.getD a 0 + c₂ * vals.getD b 0
        | .mul a b => vals.getD a 0 * vals.getD b 0
      evalNonAssocConstPart (vals ++ [c]) gs

/-- Evaluate `NonAssocGate` wire `v` of `C` in `NonAssocPoly F n`. -/
noncomputable def evalNonCommGate {F : Type} [CommSemiring F] {n : Nat}
    (C : NonAssocArithCircuit F n) (v : Nat) : NonAssocPoly F n :=
  (evalNonCommGates [] C.gates).getD v (NonAssocPoly.const 0)

private theorem evalNonAssocConstPart_len {F : Type} [CommSemiring F] {n : Nat}
    (vals : List F) (gs : List (NonAssocGate F n)) :
    (evalNonAssocConstPart vals gs).length = vals.length + gs.length := by
  induction gs generalizing vals with
  | nil => exact (Nat.add_zero _).symm
  | cons _ _ ih =>
      simp only [evalNonAssocConstPart]; rw [ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- Constant-term identity: `(evalNonAssocConstPart [] gs).getD v 0 =
((evalNonCommGates [] gs).getD v (0, 0)).1`. -/
theorem evalNonAssocConstPart_eq_fst {F : Type} [CommSemiring F] {n : Nat}
    (gs : List (NonAssocGate F n)) (v : Nat) :
    (evalNonAssocConstPart [] gs).getD v 0 =
      ((evalNonCommGates [] gs).getD v (NonAssocPoly.const 0)).1 := by
  have hgen : ∀ (gs : List (NonAssocGate F n)) (vals : List (NonAssocPoly F n)),
      evalNonAssocConstPart (vals.map Prod.fst) gs = (evalNonCommGates vals gs).map Prod.fst := by
    intro gs; induction gs with
    | nil => intro _; rfl
    | cons g gs ih =>
        intro vals; simp only [evalNonAssocConstPart, evalNonCommGates]
        have hget : ∀ k, (vals.map Prod.fst).getD k 0 = (vals.getD k (NonAssocPoly.const 0)).1 := fun k => by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases vals[k]? <;> rfl
        have hstep :
            (match g with
            | .const x => x | .var _ => 0
            | .linComb c₁ a c₂ b => c₁ * (vals.map Prod.fst).getD a 0 + c₂ * (vals.map Prod.fst).getD b 0
            | .mul a b => (vals.map Prod.fst).getD a 0 * (vals.map Prod.fst).getD b 0) =
            (match g with
            | .const c => NonAssocPoly.const c | .var i => NonAssocPoly.var i
            | .linComb c₁ a c₂ b => NonAssocPoly.add (NonAssocPoly.smul c₁ (vals.getD a (NonAssocPoly.const 0)))
                (NonAssocPoly.smul c₂ (vals.getD b (NonAssocPoly.const 0)))
            | .mul a b => NonAssocPoly.mul (vals.getD a (NonAssocPoly.const 0))
                (vals.getD b (NonAssocPoly.const 0))).1 := by
          cases g with | const _ | var _ => rfl | linComb _ a _ b | mul a b => dsimp only; rw [hget a, hget b]; rfl
        rw [hstep, ← List.map_singleton, ← List.map_append]; exact ih _
  have h := hgen gs []; simp only [List.map_nil] at h; rw [h]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  let res := evalNonCommGates ([] : List (NonAssocPoly F n)) gs
  cases res[v]? <;> rfl

/-- Homogeneous degree-annotated nonassociative gate state produced by `homogNonAssoc`. -/
structure HomogNonAssocData (F : Type) (n d : Nat) where
  -- Static scalar constant terms `(evalNonCommGate C v).1` per gate `v`.
  constTerms : List F
  -- Per-gate homogeneous wire table `k : Fin d ↦ Option Nat` (for degrees `1..d`).
  wires : List (Fin d → Option Nat)
  -- Constant-free homogenized gate list of total size `≤ d^2 * C.gates.length`.
  gates : List (NonAssocGate F n)
  -- Exact homogeneous degree (`1 ≤ deg ≤ d`) assigned to each gate in `gates`.
  gateDegs : List Nat

-- Combine optional homogeneous wires `(c₁ • w₁ + c₂ • w₂)` emitting `≤ 1` gate (`0` `.const`).
private def homogCombineOpt {F : Type} [Zero F] {n : Nat}
    (c₁ : F) (w₁ : Option Nat) (c₂ : F) (w₂ : Option Nat) (deg : Nat)
    (gs : List (NonAssocGate F n)) (ds : List Nat) :
    List (NonAssocGate F n) × List Nat × Option Nat :=
  match w₁, w₂ with
  | none, none => (gs, ds, none)
  | some a, none => (gs ++ [.linComb c₁ a 0 a], ds ++ [deg], some gs.length)
  | none, some b => (gs ++ [.linComb c₂ b 0 b], ds ++ [deg], some gs.length)
  | some a, some b => (gs ++ [.linComb c₁ a c₂ b], ds ++ [deg], some gs.length)

-- Inner prefix-loop for `homogMulDegStep`: accumulates pairs `(j', k - 1 - j')` for `0 ≤ j' < j`.
private def homogMulDegStepLoop {F : Type} [Zero F] [One F] {n d : Nat}
    (wa wb : Fin d → Option Nat) (k : Nat) (hk : k < d) :
    (j : Nat) → j ≤ k → List (NonAssocGate F n) → List Nat → Option Nat →
      List (NonAssocGate F n) × List Nat × Option Nat
  | 0, _, curGs, curDs, acc => (curGs, curDs, acc)
  | j' + 1, hj, curGs, curDs, acc =>
      let prev := homogMulDegStepLoop wa wb k hk j' (Nat.le_of_succ_le hj) curGs curDs acc
      match wa ⟨j', by omega⟩, wb ⟨k - 1 - j', by omega⟩ with
      | some x, some y =>
          let mWire := prev.1.length
          let gsM := prev.1 ++ [.mul x y]
          let dsM := prev.2.1 ++ [k + 1]
          homogCombineOpt 1 prev.2.2 1 (some mWire) (k + 1) gsM dsM
      | _, _ => prev

-- Emit degree-`k + 1` multiplication component for gate `.mul a b` (`≤ 1 + 2 * k` gates).
private def homogMulDegStep {F : Type} [Zero F] [One F] {n d : Nat}
    (ca cb : F) (wa wb : Fin d → Option Nat) (k : Nat) (hk : k < d)
    (gs : List (NonAssocGate F n)) (ds : List Nat) :
    List (NonAssocGate F n) × List Nat × Option Nat :=
  let init := homogCombineOpt cb (wa ⟨k, hk⟩) ca (wb ⟨k, hk⟩) (k + 1) gs ds
  homogMulDegStepLoop wa wb k hk k (le_refl k) init.1 init.2.1 init.2.2

private def homogBuildSlots {F : Type} [Zero F] {n d : Nat}
    (step : Fin d → List (NonAssocGate F n) → List Nat →
      List (NonAssocGate F n) × List Nat × Option Nat) :
    (k : Nat) → k ≤ d → List (NonAssocGate F n) → List Nat →
      List (NonAssocGate F n) × List Nat × (Fin k → Option Nat)
  | 0, _, gs, ds => (gs, ds, fun i => Fin.elim0 i)
  | k + 1, hk, gs, ds =>
      let prev := homogBuildSlots step k (Nat.le_of_succ_le hk) gs ds
      let cur := step ⟨k, hk⟩ prev.1 prev.2.1
      (cur.1, cur.2.1, Fin.snoc prev.2.2 cur.2.2)

-- Accumulate homogenized gates across a `NonAssocGate` suffix.
private def homogNonAssocGo {F : Type} [CommSemiring F] {n : Nat} (d : Nat) :
    List (NonAssocGate F n) → List F → List (Fin d → Option Nat) →
      List (NonAssocGate F n) → List Nat → HomogNonAssocData F n d
  | [], cs, ws, gs, ds => ⟨cs, ws, gs, ds⟩
  | g :: rest, cs, ws, gs, ds =>
      let cNew : F := match g with
        | .const c => c
        | .var _ => 0
        | .linComb c₁ a c₂ b => c₁ * cs.getD a 0 + c₂ * cs.getD b 0
        | .mul a b => cs.getD a 0 * cs.getD b 0
      let built := match g with
        | .const _ => (gs, ds, fun _ : Fin d => none)
        | .var i =>
            if _hd0 : 0 < d then
              let gs' : List (NonAssocGate F n) := gs ++ [NonAssocGate.var i]
              let ds' : List Nat := ds ++ [1]
              (gs', ds', fun k : Fin d => if k.val = 0 then some gs.length else none)
            else (gs, ds, fun _ : Fin d => none)
        | .linComb c₁ a c₂ b =>
            let wa := ws.getD a (fun _ => none)
            let wb := ws.getD b (fun _ => none)
            homogBuildSlots (fun k gs' ds' =>
              homogCombineOpt c₁ (wa k) c₂ (wb k) (k.val + 1) gs' ds') d (le_refl d) gs ds
        | .mul a b =>
            let ca := cs.getD a 0
            let cb := cs.getD b 0
            let wa := ws.getD a (fun _ => none)
            let wb := ws.getD b (fun _ => none)
            homogBuildSlots (fun k gs' ds' =>
              homogMulDegStep ca cb wa wb k.val k.isLt gs' ds') d (le_refl d) gs ds
      homogNonAssocGo d rest (cs ++ [cNew]) (ws ++ [built.2.2]) built.1 built.2.1

/-- Ambiguity- and depth-preserving homogenization + constant-leaf elimination of `C` up to degree `d`.
Computes constant terms purely in `constTerms` (`0` `.const` gates in `gates`), builds `d` homogeneous
degree slots `1..d` per original gate, and uses at most `d^2 * C.gates.length` total gates. -/
def homogNonAssoc {F : Type} [CommSemiring F] {n : Nat}
    (C : NonAssocArithCircuit F n) (d : Nat) : HomogNonAssocData F n d :=
  homogNonAssocGo d C.gates [] [] [] []

private theorem nonAssocGatesValid_append_singleton {F : Type} {n : Nat} :
    ∀ (idx : Nat) (gs : List (NonAssocGate F n)) (g : NonAssocGate F n),
      nonAssocGatesValid idx gs = true → g.valid (idx + gs.length) = true →
      nonAssocGatesValid idx (gs ++ [g]) = true
  | idx, [], g, _, hg => by simpa [nonAssocGatesValid] using hg
  | idx, h :: hs, g, hh, hg => by
      simp only [List.cons_append, nonAssocGatesValid, Bool.and_eq_true] at hh ⊢
      refine ⟨hh.1, ?_⟩
      exact nonAssocGatesValid_append_singleton (idx + 1) hs g hh.2
        (by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 hs.length] using hg)

private theorem evalNonAssocProdDepths_len {F : Type} {n : Nat}
    (ds : List Nat) (gs : List (NonAssocGate F n)) :
    (evalNonAssocProdDepths ds gs).length = ds.length + gs.length :=
  foldEval_len evalNonAssocProdDepths (fun _ _ _ => rfl) (fun _ => rfl) ds gs

private theorem evalNonAssocProdDepths_append {F : Type} {n : Nat}
    (ds : List Nat) (gs₁ gs₂ : List (NonAssocGate F n)) :
    evalNonAssocProdDepths ds (gs₁ ++ gs₂) = evalNonAssocProdDepths (evalNonAssocProdDepths ds gs₁) gs₂ :=
  foldEval_append evalNonAssocProdDepths (fun _ _ _ => rfl) (fun _ => rfl) ds gs₁ gs₂

private theorem evalNonAssocProdDepths_prefix_getD {F : Type} {n : Nat}
    (ds : List Nat) (gs : List (NonAssocGate F n)) {k : Nat} (hk : k < ds.length) :
    (evalNonAssocProdDepths ds gs).getD k 0 = ds.getD k 0 :=
  foldEval_prefix_getD evalNonAssocProdDepths (fun _ _ _ => rfl) (fun _ => rfl) ds gs 0 hk

private theorem evalNonCommGates_len {F : Type} [CommSemiring F] {n : Nat}
    (vals : List (NonAssocPoly F n)) (gs : List (NonAssocGate F n)) :
    (evalNonCommGates vals gs).length = vals.length + gs.length :=
  foldEval_len evalNonCommGates (fun _ _ _ => rfl) (fun _ => rfl) vals gs

private theorem evalNonCommGates_append {F : Type} [CommSemiring F] {n : Nat}
    (vals : List (NonAssocPoly F n)) (gs₁ gs₂ : List (NonAssocGate F n)) :
    evalNonCommGates vals (gs₁ ++ gs₂) = evalNonCommGates (evalNonCommGates vals gs₁) gs₂ :=
  foldEval_append evalNonCommGates (fun _ _ _ => rfl) (fun _ => rfl) vals gs₁ gs₂

private theorem evalNonCommGates_prefix_getD {F : Type} [CommSemiring F] {n : Nat}
    (vals : List (NonAssocPoly F n)) (gs : List (NonAssocGate F n)) {k : Nat} (hk : k < vals.length) :
    (evalNonCommGates vals gs).getD k (NonAssocPoly.const 0) = vals.getD k (NonAssocPoly.const 0) :=
  foldEval_prefix_getD evalNonCommGates (fun _ _ _ => rfl) (fun _ => rfl) vals gs (NonAssocPoly.const 0) hk

/-- Every gate `k < gs.length` in an acyclic `NonAssocGate` list satisfies `.valid (idx + k)`. -/
theorem nonAssocGate_valid_of_wellFormed {F : Type} {n : Nat} :
    ∀ (gs : List (NonAssocGate F n)) (idx : Nat), nonAssocGatesValid idx gs = true →
      ∀ {k : Nat} (hk : k < gs.length), (gs[k]'hk).valid (idx + k) = true
  | [], _, _, k, hk => by simp at hk
  | g :: gs, idx, h, 0, _ => by simp only [nonAssocGatesValid, Bool.and_eq_true] at h; simpa using h.1
  | _ :: gs, idx, h, k + 1, hk => by
      simp only [nonAssocGatesValid, Bool.and_eq_true] at h
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using
        nonAssocGate_valid_of_wellFormed gs (idx + 1) h.2 (Nat.lt_of_succ_lt_succ hk)

/-- Single-gate evaluation recurrence for `evalNonCommGates` at any gate `v < C.gates.length`. -/
theorem evalNonCommGates_gate {F : Type} [CommSemiring F] {n : Nat}
    (C : NonAssocArithCircuit F n) (hwf : C.WellFormed = true) (v : Nat) (hv : v < C.gates.length) :
    (evalNonCommGates [] C.gates).getD v (NonAssocPoly.const 0) =
      match C.gates[v]'hv with
      | .const c => NonAssocPoly.const c
      | .var i => NonAssocPoly.var i
      | .linComb c₁ a c₂ b => NonAssocPoly.add
          (NonAssocPoly.smul c₁ ((evalNonCommGates [] C.gates).getD a (NonAssocPoly.const 0)))
          (NonAssocPoly.smul c₂ ((evalNonCommGates [] C.gates).getD b (NonAssocPoly.const 0)))
      | .mul a b => NonAssocPoly.mul
          ((evalNonCommGates [] C.gates).getD a (NonAssocPoly.const 0))
          ((evalNonCommGates [] C.gates).getD b (NonAssocPoly.const 0)) := by
  have hval := nonAssocGate_valid_of_wellFormed C.gates 0 (Bool.and_eq_true _ _ |>.mp hwf).1 hv
  rw [Nat.zero_add] at hval
  obtain ⟨hmv, hv_eval⟩ := eval_prefix_gate_eq (evalNonCommGates (F := F) (n := n))
    (fun acc g => match g with
      | .const c => NonAssocPoly.const c | .var i => NonAssocPoly.var i
      | .linComb c₁ a c₂ b => NonAssocPoly.add (NonAssocPoly.smul c₁ (acc.getD a (NonAssocPoly.const 0)))
          (NonAssocPoly.smul c₂ (acc.getD b (NonAssocPoly.const 0)))
      | .mul a b => NonAssocPoly.mul (acc.getD a (NonAssocPoly.const 0)) (acc.getD b (NonAssocPoly.const 0)))
    (fun _ _ _ => rfl) evalNonCommGates_len evalNonCommGates_append (NonAssocPoly.const 0)
    (fun acc rest _ hx => evalNonCommGates_prefix_getD acc rest hx) C.gates hv
  rw [hv_eval]
  cases hgate : C.gates[v]'hv with
  | const _ | var _ => rfl
  | linComb _ a _ b | mul a b =>
      rw [hgate] at hval; simp only [NonAssocGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
      dsimp only; rw [hmv a hval.1, hmv b hval.2]

/-- Single-gate product-depth recurrence for `evalNonAssocProdDepths` at `v < C.gates.length`. -/
theorem evalNonAssocProdDepths_gate {F : Type} {n : Nat}
    (C : NonAssocArithCircuit F n) (hwf : C.WellFormed = true) (v : Nat) (hv : v < C.gates.length) :
    (evalNonAssocProdDepths [] C.gates).getD v 0 =
      match C.gates[v]'hv with
      | .const _ => 0 | .var _ => 0
      | .linComb _ a _ b =>
          max ((evalNonAssocProdDepths [] C.gates).getD a 0) ((evalNonAssocProdDepths [] C.gates).getD b 0)
      | .mul a b =>
          1 + max ((evalNonAssocProdDepths [] C.gates).getD a 0) ((evalNonAssocProdDepths [] C.gates).getD b 0) := by
  have hval := nonAssocGate_valid_of_wellFormed C.gates 0 (Bool.and_eq_true _ _ |>.mp hwf).1 hv
  rw [Nat.zero_add] at hval
  obtain ⟨hmv, hv_eval⟩ := eval_prefix_gate_eq (evalNonAssocProdDepths (F := F) (n := n))
    (fun acc g => match g with
      | .const _ => 0 | .var _ => 0
      | .linComb _ a _ b => max (acc.getD a 0) (acc.getD b 0)
      | .mul a b => 1 + max (acc.getD a 0) (acc.getD b 0))
    (fun _ _ _ => rfl) evalNonAssocProdDepths_len evalNonAssocProdDepths_append 0
    (fun acc rest _ hx => evalNonAssocProdDepths_prefix_getD acc rest hx) C.gates hv
  rw [hv_eval]
  cases hgate : C.gates[v]'hv with
  | const _ | var _ => rfl
  | linComb _ a _ b | mul a b =>
      rw [hgate] at hval; simp only [NonAssocGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
      dsimp only; rw [hmv a hval.1, hmv b hval.2]

private theorem maxProdDepth_ge_gate {F : Type} {n : Nat}
    (C : NonAssocArithCircuit F n) (v : Nat) (hv : v < C.gates.length) :
    (evalNonAssocProdDepths [] C.gates).getD v 0 ≤ C.maxProdDepth := by
  have hmem : (evalNonAssocProdDepths [] C.gates).getD v 0 ∈ evalNonAssocProdDepths [] C.gates := by
    rw [List.getD_eq_getElem?_getD]
    have hlt : v < (evalNonAssocProdDepths [] C.gates).length := by
      rw [evalNonAssocProdDepths_len, List.length_nil, Nat.zero_add]; exact hv
    rw [List.getElem?_eq_getElem hlt]; exact List.getElem_mem hlt
  have hfold : ∀ (l : List Nat) (acc x : Nat), x ∈ l → x ≤ l.foldl max acc := by
    intro l; induction l with
    | nil => intro _ _ h; simp at h
    | cons y ys ih =>
        intro acc x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · have hmono : ∀ (l' : List Nat) (a : Nat), a ≤ l'.foldl max a := by
            intro l'; induction l' with
            | nil => intro _; exact le_rfl
            | cons z zs ihz => intro a; exact le_trans (le_max_left a z) (ihz _)
          exact le_trans (le_max_right acc x) (hmono ys _)
        · exact ih _ _ hx
  exact hfold _ 0 _ hmem

/-- Structural invariant for a constant-free homogeneous degree-annotated nonassociative gate list
`(gs, ds)` of degree `≤ d` and product depth `≤ M`. -/
def HomogGatesOK {F : Type} [CommSemiring F] {n : Nat}
    (gs : List (NonAssocGate F n)) (ds : List Nat) (d M : Nat) : Prop :=
  nonAssocGatesValid 0 gs = true ∧
  (∀ g ∈ gs, ∀ c : F, g ≠ .const c) ∧
  ds.length = gs.length ∧
  ∀ u (hu : u < gs.length),
    1 ≤ ds.getD u 0 ∧ ds.getD u 0 ≤ d ∧
    (evalNonAssocProdDepths [] gs).getD u 0 ≤ M ∧
    ((evalNonCommGates [] gs).getD u (NonAssocPoly.const 0)).1 = 0 ∧
    (∀ t ∈ ((evalNonCommGates [] gs).getD u (NonAssocPoly.const 0)).2.support,
      t.deg = ds.getD u 0) ∧
    (match gs[u]'hu with
    | .const _ => False
    | .var _ => ds.getD u 0 = 1
    | .linComb _ a _ b => ds.getD a 0 = ds.getD u 0 ∧ ds.getD b 0 = ds.getD u 0
    | .mul a b => ds.getD a 0 + ds.getD b 0 = ds.getD u 0)

private theorem list_getD_append_last {α : Type} (l : List α) (x d0 : α) (n : Nat) (hn : l.length = n) :
    (l ++ [x]).getD n d0 = x := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq hn), hn,
    Nat.sub_self, List.getElem?_singleton, ite_true, Option.getD_some]

private theorem homog_prefix_mono {F : Type} [CommSemiring F] {n : Nat}
    (gs suf : List (NonAssocGate F n)) (ds sufd : List Nat) (hlen : ds.length = gs.length)
    {x : Nat} (hx : x < gs.length) :
    (evalNonCommGates [] (gs ++ suf)).getD x (NonAssocPoly.const 0) =
      (evalNonCommGates [] gs).getD x (NonAssocPoly.const 0) ∧
    (evalNonAssocProdDepths [] (gs ++ suf)).getD x 0 = (evalNonAssocProdDepths [] gs).getD x 0 ∧
    (ds ++ sufd).getD x 0 = ds.getD x 0 :=
  ⟨by rw [evalNonCommGates_append, evalNonCommGates_prefix_getD _ _
        (by rw [evalNonCommGates_len, List.length_nil, Nat.zero_add]; exact hx)],
   by rw [evalNonAssocProdDepths_append, evalNonAssocProdDepths_prefix_getD _ _
        (by rw [evalNonAssocProdDepths_len, List.length_nil, Nat.zero_add]; exact hx)],
   by simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen ▸ hx)]⟩

private theorem homogGatesOK_push {F : Type} [CommSemiring F] {n d M : Nat}
    {gs : List (NonAssocGate F n)} {ds : List Nat}
    (hok : HomogGatesOK gs ds d M) (g : NonAssocGate F n) (deg : Nat)
    (hnc : ∀ c : F, g ≠ .const c) (hdeg1 : 1 ≤ deg) (hdegd : deg ≤ d)
    (hval : g.valid gs.length = true)
    (hcompat : match g with
      | .const _ => False | .var _ => deg = 1
      | .linComb _ a _ b => ds.getD a 0 = deg ∧ ds.getD b 0 = deg
      | .mul a b => ds.getD a 0 + ds.getD b 0 = deg)
    (hmul_depth : ∀ a b, g = .mul a b →
      1 + max ((evalNonAssocProdDepths [] gs).getD a 0) ((evalNonAssocProdDepths [] gs).getD b 0) ≤ M) :
    HomogGatesOK (gs ++ [g]) (ds ++ [deg]) d M := by
  rcases hok with ⟨hvg, hcfg, hlen, hu_all⟩
  have hlen_dp : (evalNonAssocProdDepths [] gs).length = gs.length := by
    rw [evalNonAssocProdDepths_len, List.length_nil, Nat.zero_add]
  have hlen_nc : (evalNonCommGates ([] : List (NonAssocPoly F n)) gs).length = gs.length := by
    rw [evalNonCommGates_len, List.length_nil, Nat.zero_add]
  have hmono : ∀ x < gs.length,
      (evalNonCommGates [] (gs ++ [g])).getD x (NonAssocPoly.const 0) =
        (evalNonCommGates [] gs).getD x (NonAssocPoly.const 0) ∧
      (evalNonAssocProdDepths [] (gs ++ [g])).getD x 0 = (evalNonAssocProdDepths [] gs).getD x 0 ∧
      (ds ++ [deg]).getD x 0 = ds.getD x 0 := fun x hx => homog_prefix_mono gs [g] ds [deg] hlen hx
  have hlast_dp : (evalNonAssocProdDepths [] (gs ++ [g])).getD gs.length 0 = match g with
      | .const _ | .var _ => 0
      | .linComb _ a _ b => max ((evalNonAssocProdDepths [] gs).getD a 0) ((evalNonAssocProdDepths [] gs).getD b 0)
      | .mul a b => 1 + max ((evalNonAssocProdDepths [] gs).getD a 0) ((evalNonAssocProdDepths [] gs).getD b 0) := by
    rw [evalNonAssocProdDepths_append]; simp only [evalNonAssocProdDepths]
    rw [list_getD_append_last _ _ 0 gs.length hlen_dp]; cases g <;> rfl
  have hlast_nc : (evalNonCommGates [] (gs ++ [g])).getD gs.length (NonAssocPoly.const 0) = match g with
      | .const c => NonAssocPoly.const c | .var i => NonAssocPoly.var i
      | .linComb c₁ a c₂ b => NonAssocPoly.add
          (NonAssocPoly.smul c₁ ((evalNonCommGates [] gs).getD a (NonAssocPoly.const 0)))
          (NonAssocPoly.smul c₂ ((evalNonCommGates [] gs).getD b (NonAssocPoly.const 0)))
      | .mul a b => NonAssocPoly.mul
          ((evalNonCommGates [] gs).getD a (NonAssocPoly.const 0))
          ((evalNonCommGates [] gs).getD b (NonAssocPoly.const 0)) := by
    rw [evalNonCommGates_append]; simp only [evalNonCommGates]
    rw [list_getD_append_last _ _ _ gs.length hlen_nc]; cases g <;> rfl
  refine ⟨nonAssocGatesValid_append_singleton 0 gs g hvg (by simpa using hval), ?_, by simp [hlen], ?_⟩
  · intro g' hg' c; rcases List.mem_append.mp hg' with h | h
    · exact hcfg g' h c
    · exact (List.mem_singleton.mp h) ▸ hnc c
  · intro u hu; rw [List.length_append, List.length_singleton] at hu
    rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu' | rfl
    · obtain ⟨hd1, hdd, hdp, hfst, hsupp, hcomp⟩ := hu_all u hu'
      obtain ⟨hnc_u, hdp_u, hd_u⟩ := hmono u hu'
      rw [hd_u, hdp_u, hnc_u]
      refine ⟨hd1, hdd, hdp, hfst, hsupp, ?_⟩
      let gs1 := gs ++ [g]
      have hu_gs1 : u < gs1.length := by simp [gs1, Nat.lt_succ_of_lt hu']
      have hg_val := nonAssocGate_valid_of_wellFormed gs 0 hvg hu'; rw [Nat.zero_add] at hg_val
      change match gs1[u]'hu_gs1 with
        | .const _ => False | .var _ => ds.getD u 0 = 1
        | .linComb _ a _ b => (ds ++ [deg]).getD a 0 = ds.getD u 0 ∧ (ds ++ [deg]).getD b 0 = ds.getD u 0
        | .mul a b => (ds ++ [deg]).getD a 0 + (ds ++ [deg]).getD b 0 = ds.getD u 0
      rw [List.getElem_append_left hu']; cases hgu : gs[u]'hu' with
      | const _ => rw [hgu] at hcomp; exact False.elim hcomp
      | var _ => rw [hgu] at hcomp; exact hcomp
      | linComb _ a _ b | mul a b =>
          rw [hgu] at hcomp hg_val
          simp only [NonAssocGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hg_val
          dsimp only; rw [(hmono a (Nat.lt_trans hg_val.1 hu')).2.2, (hmono b (Nat.lt_trans hg_val.2 hu')).2.2]
          exact hcomp
    · rw [list_getD_append_last ds deg 0 gs.length hlen, hlast_dp, hlast_nc]
      refine ⟨hdeg1, hdegd, ?_, ?_, ?_, ?_⟩
      · cases g with
        | const c => exact absurd rfl (hnc c)
        | var _ => exact Nat.zero_le _
        | linComb _ a _ b =>
            simp only [NonAssocGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
            exact max_le (hu_all a hval.1).2.2.1 (hu_all b hval.2).2.2.1
        | mul a b => exact hmul_depth a b rfl
      · cases g with
        | const c => exact absurd rfl (hnc c)
        | var _ => rfl
        | linComb _ a _ b | mul a b =>
            simp only [NonAssocGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
            simp only [NonAssocPoly.add, NonAssocPoly.smul, NonAssocPoly.mul,
              (hu_all a hval.1).2.2.2.1, (hu_all b hval.2).2.2.2.1, mul_zero, add_zero]
      · intro t ht; cases g with
        | const c => exact absurd rfl (hnc c)
        | var i =>
            dsimp only at hcompat; have hteq : t = .leaf i := by
              by_contra hne; apply Finsupp.mem_support_iff.mp ht; simp [NonAssocPoly.var, Ne.symm hne]
            rw [hteq, hcompat]; rfl
        | linComb c₁ a _ b =>
            dsimp only at hcompat; simp only [NonAssocGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
            rcases Finset.mem_union.mp (Finsupp.support_add ht) with ha | hb
            · have ha' : t ∈ ((evalNonCommGates [] gs).getD a (NonAssocPoly.const 0)).2.support :=
                Finsupp.mem_support_iff.mpr fun h0 => Finsupp.mem_support_iff.mp ha
                  (by rw [NonAssocPoly.smul]; simp only [Finsupp.coe_smul, Pi.smul_apply, h0, smul_zero])
              rw [(hu_all a hval.1).2.2.2.2.1 t ha']; exact hcompat.1
            · have hb' : t ∈ ((evalNonCommGates [] gs).getD b (NonAssocPoly.const 0)).2.support :=
                Finsupp.mem_support_iff.mpr fun h0 => Finsupp.mem_support_iff.mp hb
                  (by rw [NonAssocPoly.smul]; simp only [Finsupp.coe_smul, Pi.smul_apply, h0, smul_zero])
              rw [(hu_all b hval.2).2.2.2.2.1 t hb']; exact hcompat.2
        | mul a b =>
            dsimp only at hcompat; simp only [NonAssocGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
            dsimp only [NonAssocPoly.mul] at ht
            rw [(hu_all a hval.1).2.2.2.1, (hu_all b hval.2).2.2.2.1, zero_smul, zero_smul, zero_add, zero_add] at ht
            cases t with
            | leaf _ => exfalso; exact Finsupp.mem_support_iff.mp ht (by simp [mulNonConst])
            | node l r =>
                have hne : ((evalNonCommGates [] gs).getD a (NonAssocPoly.const 0)).2 l *
                    ((evalNonCommGates [] gs).getD b (NonAssocPoly.const 0)).2 r ≠ 0 := by
                  simpa [mulNonConst_apply_node] using Finsupp.mem_support_iff.mp ht
                have hla : l ∈ ((evalNonCommGates [] gs).getD a (NonAssocPoly.const 0)).2.support :=
                  Finsupp.mem_support_iff.mpr fun h0 => hne (by rw [h0, zero_mul])
                have hrb : r ∈ ((evalNonCommGates [] gs).getD b (NonAssocPoly.const 0)).2.support :=
                  Finsupp.mem_support_iff.mpr fun h0 => hne (by rw [h0, mul_zero])
                rw [LabelTree.deg, (hu_all a hval.1).2.2.2.2.1 l hla,
                  (hu_all b hval.2).2.2.2.2.1 r hrb]; exact hcompat
      · simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
        cases g with
        | const c => exact absurd rfl (hnc c)
        | var _ => dsimp only at hcompat ⊢; exact hcompat
        | linComb _ a _ b | mul a b =>
            dsimp only at hcompat ⊢; simp only [NonAssocGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
            rw [(hmono a hval.1).2.2, (hmono b hval.2).2.2]; exact hcompat

private theorem homogCombineOpt_ok {F : Type} [CommSemiring F] {n d M Mg : Nat}
    (c₁ : F) (w₁ : Option Nat) (c₂ : F) (w₂ : Option Nat) (deg : Nat)
    (hdeg1 : 1 ≤ deg) (hdegd : deg ≤ d) (gs : List (NonAssocGate F n)) (ds : List Nat) (hok : HomogGatesOK gs ds d M)
    (hw₁ : ∀ a, w₁ = some a → a < gs.length ∧ ds.getD a 0 = deg ∧ (evalNonAssocProdDepths [] gs).getD a 0 ≤ Mg)
    (hw₂ : ∀ b, w₂ = some b → b < gs.length ∧ ds.getD b 0 = deg ∧ (evalNonAssocProdDepths [] gs).getD b 0 ≤ Mg) :
    let res := homogCombineOpt c₁ w₁ c₂ w₂ deg gs ds
    HomogGatesOK res.1 res.2.1 d M ∧ res.1.length ≤ gs.length + 1 ∧
    (∃ suf, res.1 = gs ++ suf ∧ res.2.1 = ds ++ List.replicate suf.length deg) ∧
    (∀ u, res.2.2 = some u → u < res.1.length ∧ res.2.1.getD u 0 = deg ∧
      (evalNonAssocProdDepths [] res.1).getD u 0 ≤ Mg ∧ (∀ t : LabelTree (Fin n),
        ((evalNonCommGates [] res.1).getD u (NonAssocPoly.const 0)).2 t =
          c₁ * Option.elim w₁ 0 (fun a => ((evalNonCommGates [] gs).getD a (NonAssocPoly.const 0)).2 t) +
          c₂ * Option.elim w₂ 0 (fun b => ((evalNonCommGates [] gs).getD b (NonAssocPoly.const 0)).2 t))) ∧
    (res.2.2 = none → w₁ = none ∧ w₂ = none) := by
  have hlen_nc : (evalNonCommGates ([] : List (NonAssocPoly F n)) gs).length = gs.length := by
    rw [evalNonCommGates_len, List.length_nil, Nat.zero_add]
  have hlen_dp : (evalNonAssocProdDepths [] gs).length = gs.length := by
    rw [evalNonAssocProdDepths_len, List.length_nil, Nat.zero_add]
  have hpush : ∀ (c₁' c₂' : F) (i₁ i₂ : Nat),
      i₁ < gs.length → ds.getD i₁ 0 = deg → (evalNonAssocProdDepths [] gs).getD i₁ 0 ≤ Mg →
      i₂ < gs.length → ds.getD i₂ 0 = deg → (evalNonAssocProdDepths [] gs).getD i₂ 0 ≤ Mg →
      let g := NonAssocGate.linComb c₁' i₁ c₂' i₂
      HomogGatesOK (gs ++ [g]) (ds ++ [deg]) d M ∧ (gs ++ [g]).length ≤ gs.length + 1 ∧
      (∃ suf, gs ++ [g] = gs ++ suf ∧ ds ++ [deg] = ds ++ List.replicate suf.length deg) ∧
      (∀ u, some gs.length = some u → u < (gs ++ [g]).length ∧ (ds ++ [deg]).getD u 0 = deg ∧
        (evalNonAssocProdDepths [] (gs ++ [g])).getD u 0 ≤ Mg ∧
        (∀ t : LabelTree (Fin n), ((evalNonCommGates [] (gs ++ [g])).getD u (NonAssocPoly.const 0)).2 t =
          c₁' * ((evalNonCommGates [] gs).getD i₁ (NonAssocPoly.const 0)).2 t +
          c₂' * ((evalNonCommGates [] gs).getD i₂ (NonAssocPoly.const 0)).2 t)) := by
    intro c₁' c₂' i₁ i₂ hi₁ hd₁ hdp₁ hi₂ hd₂ hdp₂
    have hok' := homogGatesOK_push hok (.linComb c₁' i₁ c₂' i₂) deg (fun _ h => by cases h)
      hdeg1 hdegd (by simp [NonAssocGate.valid, hi₁, hi₂]) ⟨hd₁, hd₂⟩ (fun _ _ h => by cases h)
    refine ⟨hok', by simp, ⟨[.linComb c₁' i₁ c₂' i₂], ⟨rfl, rfl⟩⟩, fun u hu => ?_⟩
    cases hu; refine ⟨by simp, list_getD_append_last ds deg 0 gs.length hok.2.2.1, ?_, fun t => ?_⟩
    · rw [evalNonAssocProdDepths_append]; simp only [evalNonAssocProdDepths]
      rw [list_getD_append_last _ _ 0 gs.length hlen_dp]; exact max_le hdp₁ hdp₂
    · rw [evalNonCommGates_append]; simp only [evalNonCommGates]
      rw [list_getD_append_last _ _ _ gs.length hlen_nc]; rfl
  cases w₁ with
  | none => cases w₂ with
    | none =>
        dsimp only [homogCombineOpt]
        exact ⟨hok, Nat.le_succ _, ⟨[], ⟨by simp, by simp⟩⟩, (fun _ h => by cases h), fun _ => ⟨rfl, rfl⟩⟩
    | some b =>
        dsimp only [homogCombineOpt]; obtain ⟨hb1, hb2, hb3⟩ := hw₂ b rfl
        rcases hpush c₂ 0 b b hb1 hb2 hb3 hb1 hb2 hb3 with ⟨h1, h2, h3, h4⟩
        exact ⟨h1, h2, h3, fun u hu => by simpa [Option.elim] using h4 u hu, fun h => by cases h⟩
  | some a => cases w₂ with
    | none =>
        dsimp only [homogCombineOpt]; obtain ⟨ha1, ha2, ha3⟩ := hw₁ a rfl
        rcases hpush c₁ 0 a a ha1 ha2 ha3 ha1 ha2 ha3 with ⟨h1, h2, h3, h4⟩
        exact ⟨h1, h2, h3, fun u hu => by simpa [Option.elim] using h4 u hu, fun h => by cases h⟩
    | some b =>
        dsimp only [homogCombineOpt]; obtain ⟨ha1, ha2, ha3⟩ := hw₁ a rfl; obtain ⟨hb1, hb2, hb3⟩ := hw₂ b rfl
        rcases hpush c₁ c₂ a b ha1 ha2 ha3 hb1 hb2 hb3 with ⟨h1, h2, h3, h4⟩
        exact ⟨h1, h2, h3, fun u hu => by simpa [Option.elim] using h4 u hu, fun h => by cases h⟩

private theorem homogMulDegStep_ok {F : Type} [CommSemiring F] {n d M Mg : Nat}
    (hMg : Mg ≤ M) (ca cb : F) (wa wb : Fin d → Option Nat) (pA pB : NonAssocPoly F n)
    (k : Nat) (hk : k < d) (gs : List (NonAssocGate F n)) (ds : List Nat) (hok : HomogGatesOK gs ds d M)
    (hslot : ∀ (m : Fin d) (u : Nat), (wa m = some u → u < gs.length ∧ ds.getD u 0 = m.val + 1 ∧
        (evalNonAssocProdDepths [] gs).getD u 0 + 1 ≤ Mg ∧
        ∀ t : LabelTree (Fin n), t.deg = m.val + 1 →
          ((evalNonCommGates [] gs).getD u (NonAssocPoly.const 0)).2 t = pA.2 t) ∧
      (wb m = some u → u < gs.length ∧ ds.getD u 0 = m.val + 1 ∧
        (evalNonAssocProdDepths [] gs).getD u 0 + 1 ≤ Mg ∧
        ∀ t : LabelTree (Fin n), t.deg = m.val + 1 →
          ((evalNonCommGates [] gs).getD u (NonAssocPoly.const 0)).2 t = pB.2 t))
    (hnoneA : ∀ m : Fin d, wa m = none → ∀ t : LabelTree (Fin n), t.deg = m.val + 1 → pA.2 t = 0)
    (hnoneB : ∀ m : Fin d, wb m = none → ∀ t : LabelTree (Fin n), t.deg = m.val + 1 → pB.2 t = 0)
    (hca : ca = pA.1) (hcb : cb = pB.1) :
    let res := homogMulDegStep ca cb wa wb k hk gs ds
    HomogGatesOK res.1 res.2.1 d M ∧ res.1.length ≤ gs.length + 1 + 2 * k ∧
    (∃ suf, res.1 = gs ++ suf) ∧ (∃ sufd, res.2.1 = ds ++ sufd) ∧
    (∀ u, res.2.2 = some u → u < res.1.length ∧ res.2.1.getD u 0 = k + 1 ∧
      (evalNonAssocProdDepths [] res.1).getD u 0 ≤ Mg) ∧
    (∀ t : LabelTree (Fin n), t.deg = k + 1 →
      (match res.2.2 with
       | none => 0
       | some u => ((evalNonCommGates [] res.1).getD u (NonAssocPoly.const 0)).2 t) =
        (NonAssocPoly.mul pA pB).2 t) := by
  dsimp only [homogMulDegStep]
  have hwA_k : ∀ a, wa ⟨k, hk⟩ = some a → a < gs.length ∧ ds.getD a 0 = k + 1 ∧
      (evalNonAssocProdDepths [] gs).getD a 0 ≤ Mg := fun a ha =>
    let h := (hslot ⟨k, hk⟩ a).1 ha; ⟨h.1, h.2.1, Nat.le_of_succ_le h.2.2.1⟩
  have hwB_k : ∀ b, wb ⟨k, hk⟩ = some b → b < gs.length ∧ ds.getD b 0 = k + 1 ∧
      (evalNonAssocProdDepths [] gs).getD b 0 ≤ Mg := fun b hb =>
    let h := (hslot ⟨k, hk⟩ b).2 hb; ⟨h.1, h.2.1, Nat.le_of_succ_le h.2.2.1⟩
  obtain ⟨hok0, hlen0, ⟨suf0, hsuf0, hds0⟩, hval0, hnone0⟩ :=
    homogCombineOpt_ok (Mg := Mg) cb (wa ⟨k, hk⟩) ca (wb ⟨k, hk⟩) (k + 1) (by omega) hk gs ds hok hwA_k hwB_k
  set init := homogCombineOpt cb (wa ⟨k, hk⟩) ca (wb ⟨k, hk⟩) (k + 1) gs ds
  have hloop : ∀ (j : Nat) (hj : j ≤ k),
      let r := homogMulDegStepLoop wa wb k hk j hj init.1 init.2.1 init.2.2
      HomogGatesOK r.1 r.2.1 d M ∧ r.1.length ≤ init.1.length + 2 * j ∧
      (∃ suf, r.1 = init.1 ++ suf) ∧ (∃ sufd, r.2.1 = init.2.1 ++ sufd) ∧
      (∀ u, r.2.2 = some u → u < r.1.length ∧ r.2.1.getD u 0 = k + 1 ∧
        (evalNonAssocProdDepths [] r.1).getD u 0 ≤ Mg) ∧
      (∀ t : LabelTree (Fin n), t.deg = k + 1 →
        (match r.2.2 with
          | none => 0
          | some u => ((evalNonCommGates [] r.1).getD u (NonAssocPoly.const 0)).2 t) =
          cb * pA.2 t + ca * pB.2 t +
            (match t with | .leaf _ => 0 | .node l r' => if l.deg ≤ j then pA.2 l * pB.2 r' else 0)) := by
    intro j; induction j with
    | zero =>
        intro hj; dsimp only [homogMulDegStepLoop]
        refine ⟨hok0, by omega, ⟨[], by simp⟩, ⟨[], by simp⟩, fun u hu =>
          ⟨(hval0 u hu).1, (hval0 u hu).2.1, (hval0 u hu).2.2.1⟩, fun t ht => ?_⟩
        have hnode0 : (match t with
            | .leaf _ => (0 : F) | .node l r' => if l.deg ≤ 0 then pA.2 l * pB.2 r' else 0) = 0 := by
          cases t with | leaf _ => rfl | node l _ => simp [Nat.not_le_of_gt l.one_le_deg]
        rw [hnode0, add_zero]
        have hA_val : (match wa ⟨k, hk⟩ with
            | none => (0 : F) | some a => ((evalNonCommGates [] gs).getD a (NonAssocPoly.const 0)).2 t) = pA.2 t := by
          cases hwa : wa ⟨k, hk⟩ with
          | none => exact (hnoneA ⟨k, hk⟩ hwa t ht).symm | some a => exact (hslot ⟨k, hk⟩ a).1 hwa |>.2.2.2 t ht
        have hB_val : (match wb ⟨k, hk⟩ with
            | none => (0 : F) | some b => ((evalNonCommGates [] gs).getD b (NonAssocPoly.const 0)).2 t) = pB.2 t := by
          cases hwb : wb ⟨k, hk⟩ with
          | none => exact (hnoneB ⟨k, hk⟩ hwb t ht).symm | some b => exact (hslot ⟨k, hk⟩ b).2 hwb |>.2.2.2 t ht
        cases hacc : init.2.2 with
        | none => obtain ⟨ha0, hb0⟩ := hnone0 hacc; rw [ha0] at hA_val; rw [hb0] at hB_val; simp [← hA_val, ← hB_val]
        | some u =>
            dsimp only; rw [(hval0 u hacc).2.2.2 t]
            cases hwa' : wa ⟨k, hk⟩ <;> cases hwb' : wb ⟨k, hk⟩ <;>
              rw [hwa'] at hA_val <;> rw [hwb'] at hB_val <;> dsimp only at hA_val hB_val <;>
              simp only [Option.elim_none, Option.elim_some] <;>
              (conv_rhs => arg 1; arg 2; rw [← hA_val]) <;> (conv_rhs => arg 2; arg 2; rw [← hB_val])
    | succ j' ih =>
        intro hj; obtain ⟨hokP, hlenP, ⟨sufP, hsufP⟩, ⟨sufdP, hsufdP⟩, hwireP, hevP⟩ := ih (Nat.le_of_succ_le hj)
        set prev := homogMulDegStepLoop wa wb k hk j' (Nat.le_of_succ_le hj) init.1 init.2.1 init.2.2
        have hgs_sub : ∀ x < gs.length,
            (evalNonCommGates [] prev.1).getD x (NonAssocPoly.const 0) =
              (evalNonCommGates [] gs).getD x (NonAssocPoly.const 0) ∧
            (evalNonAssocProdDepths [] prev.1).getD x 0 = (evalNonAssocProdDepths [] gs).getD x 0 ∧
            prev.2.1.getD x 0 = ds.getD x 0 := fun x hx => by
          rw [show prev.1 = gs ++ (suf0 ++ sufP) by rw [hsufP, hsuf0, List.append_assoc],
              show prev.2.1 = ds ++ (List.replicate suf0.length (k + 1) ++ sufdP) by
                rw [hsufdP, hds0, List.append_assoc]]
          exact homog_prefix_mono gs (suf0 ++ sufP) ds (List.replicate suf0.length (k + 1) ++ sufdP) hok.2.2.1 hx
        have hmiss_step : ∀ (hnone : ∀ t : LabelTree (Fin n), t.deg = k + 1 →
            ∀ l r', t = .node l r' → l.deg = j' + 1 → pA.2 l * pB.2 r' = 0),
            HomogGatesOK prev.1 prev.2.1 d M ∧ prev.1.length ≤ init.1.length + 2 * (j' + 1) ∧
            (∃ suf, prev.1 = init.1 ++ suf) ∧ (∃ sufd, prev.2.1 = init.2.1 ++ sufd) ∧
            (∀ u, prev.2.2 = some u → u < prev.1.length ∧ prev.2.1.getD u 0 = k + 1 ∧
              (evalNonAssocProdDepths [] prev.1).getD u 0 ≤ Mg) ∧
            (∀ t : LabelTree (Fin n), t.deg = k + 1 →
              (match prev.2.2 with
                | none => 0
                | some u => ((evalNonCommGates [] prev.1).getD u (NonAssocPoly.const 0)).2 t) =
                cb * pA.2 t + ca * pB.2 t + (match t with
                  | .leaf _ => 0 | .node l r' => if l.deg ≤ j' + 1 then pA.2 l * pB.2 r' else 0)) := fun hnone => by
          refine ⟨hokP, le_trans hlenP (by omega), ⟨sufP, hsufP⟩, ⟨sufdP, hsufdP⟩, hwireP, fun t ht => ?_⟩
          rw [hevP t ht]
          cases t with
          | leaf _ => rfl
          | node l r' =>
              by_cases hl : l.deg = j' + 1
              · have h0 := hnone (.node l r') ht l r' rfl hl
                simp [show ¬(l.deg ≤ j') by omega, show l.deg ≤ j' + 1 by omega, h0]
              · exact congrArg (cb * pA.2 (.node l r') + ca * pB.2 (.node l r') + ·)
                  (by simp [show (l.deg ≤ j' + 1) ↔ (l.deg ≤ j') by omega])
        dsimp only [homogMulDegStepLoop]
        cases hwa : wa ⟨j', by omega⟩ with
        | none =>
            exact hmiss_step fun _ _ l _ h hld => by cases h; rw [hnoneA ⟨j', by omega⟩ hwa l hld, zero_mul]
        | some x =>
            cases hwb : wb ⟨k - 1 - j', by omega⟩ with
            | none =>
                exact hmiss_step fun t ht l r' h hld => by
                  cases h
                  rw [hnoneB ⟨k - 1 - j', by omega⟩ hwb r' (by dsimp only; simp only [LabelTree.deg] at ht; omega),
                    mul_zero]
            | some y =>
              obtain ⟨hx_lt, hx_deg, hx_dp, hx_ev⟩ := (hslot ⟨j', by omega⟩ x).1 hwa
              obtain ⟨hy_lt, hy_deg, hy_dp, hy_ev⟩ := (hslot ⟨k - 1 - j', by omega⟩ y).2 hwb
              obtain ⟨hx_evP, hx_dpP, hx_dsP⟩ := hgs_sub x hx_lt
              obtain ⟨hy_evP, hy_dpP, hy_dsP⟩ := hgs_sub y hy_lt
              have hlen_pre_le : gs.length ≤ prev.1.length := by rw [hsufP, hsuf0]; simp
              have hx_ltP := Nat.lt_of_lt_of_le hx_lt hlen_pre_le
              have hy_ltP := Nat.lt_of_lt_of_le hy_lt hlen_pre_le
              have hm_dp_le : 1 + max ((evalNonAssocProdDepths [] prev.1).getD x 0)
                  ((evalNonAssocProdDepths [] prev.1).getD y 0) ≤ Mg := by rw [hx_dpP, hy_dpP]; omega
              have hm_ok := homogGatesOK_push hokP (.mul x y) (k + 1) (fun _ h => by cases h) (by omega) hk
                (by simp [NonAssocGate.valid, hx_ltP, hy_ltP])
                (by dsimp only; rw [hx_dsP, hy_dsP, hx_deg, hy_deg]; dsimp only; omega)
                (fun _ _ h => by cases h; exact hm_dp_le.trans hMg)
              have hlen_nc_P : (evalNonCommGates ([] : List (NonAssocPoly F n)) prev.1).length =
                  prev.1.length := by rw [evalNonCommGates_len, List.length_nil, Nat.zero_add]
              have hlen_dp_P : (evalNonAssocProdDepths [] prev.1).length = prev.1.length := by
                rw [evalNonAssocProdDepths_len, List.length_nil, Nat.zero_add]
              have hm_dp : (evalNonAssocProdDepths [] (prev.1 ++ [.mul x y])).getD prev.1.length 0 ≤ Mg := by
                rw [evalNonAssocProdDepths_append]; simp only [evalNonAssocProdDepths]
                rw [list_getD_append_last _ _ 0 prev.1.length hlen_dp_P]; exact hm_dp_le
              have hmul_val : ((evalNonCommGates [] (prev.1 ++ [.mul x y])).getD prev.1.length
                  (NonAssocPoly.const 0)) = NonAssocPoly.mul
                    ((evalNonCommGates [] gs).getD x (NonAssocPoly.const 0))
                    ((evalNonCommGates [] gs).getD y (NonAssocPoly.const 0)) := by
                rw [evalNonCommGates_append]; simp only [evalNonCommGates]
                rw [list_getD_append_last _ _ _ prev.1.length hlen_nc_P, hx_evP, hy_evP]
              obtain ⟨hokR, hlenR, ⟨sufR, hsufR, hdsR⟩, hvalR, hnoneR⟩ :=
                homogCombineOpt_ok (Mg := Mg) (1 : F) prev.2.2 (1 : F) (some prev.1.length) (k + 1) (by omega) hk
                  (prev.1 ++ [.mul x y]) (prev.2.1 ++ [k + 1]) hm_ok
                  (fun u hu => by
                    let h := hwireP u hu
                    let hp := homog_prefix_mono prev.1 [.mul x y] prev.2.1 [k + 1] hokP.2.2.1 h.1
                    exact ⟨by simp; omega, hp.2.2 ▸ h.2.1, hp.2.1 ▸ h.2.2⟩)
                  (fun u hu => by cases hu; exact ⟨by simp, list_getD_append_last _ _ 0 _ hokP.2.2.1, hm_dp⟩)
              set res := homogCombineOpt (1 : F) prev.2.2 (1 : F) (some prev.1.length) (k + 1)
                (prev.1 ++ [.mul x y]) (prev.2.1 ++ [k + 1])
              refine ⟨hokR, ?_,
                ⟨sufP ++ [.mul x y] ++ sufR, by rw [hsufR, hsufP]; simp [List.append_assoc]⟩,
                ⟨sufdP ++ [k + 1] ++ List.replicate sufR.length (k + 1),
                  by rw [hdsR, hsufdP]; simp [List.append_assoc]⟩,
                fun u hu => ⟨(hvalR u hu).1, (hvalR u hu).2.1, (hvalR u hu).2.2.1⟩, fun t ht => ?_⟩
              · change res.1.length ≤ init.1.length + 2 * (j' + 1)
                rw [List.length_append, List.length_singleton] at hlenR; omega
              cases hres : res.2.2 with
              | none => exact absurd (hnoneR hres).2 (by simp)
              | some w =>
                  dsimp only
                  have hprev_eq : Option.elim prev.2.2 (0 : F) (fun u =>
                      ((evalNonCommGates [] (prev.1 ++ [.mul x y])).getD u (NonAssocPoly.const 0)).2 t) =
                      Option.elim prev.2.2 (0 : F) (fun u =>
                        ((evalNonCommGates [] prev.1).getD u (NonAssocPoly.const 0)).2 t) := by
                    cases hpu : prev.2.2 with
                    | none => rfl
                    | some u =>
                        dsimp only [Option.elim]
                        rw [(homog_prefix_mono prev.1 [.mul x y] prev.2.1 [k + 1]
                          hokP.2.2.1 (hwireP u hpu).1).1]
                  have hp := hevP t ht
                  have hprev_val : Option.elim prev.2.2 (0 : F) (fun u =>
                      ((evalNonCommGates [] prev.1).getD u (NonAssocPoly.const 0)).2 t) =
                      cb * pA.2 t + ca * pB.2 t + (match t with
                        | .leaf _ => 0 | .node l r' => if l.deg ≤ j' then pA.2 l * pB.2 r' else 0) := by
                    cases hpu : prev.2.2 <;> rw [hpu] at hp <;> exact hp
                  rw [(hvalR w hres).2.2.2 t, Option.elim_some, one_mul, one_mul, hprev_eq, hmul_val]
                  have hx0 := (hok.2.2.2 x hx_lt).2.2.2.1; have hy0 := (hok.2.2.2 y hy_lt).2.2.2.1
                  cases t with
                  | leaf _ =>
                      dsimp only at hprev_val ⊢; rw [hprev_val]
                      simp only [NonAssocPoly.mul, hx0, hy0, zero_smul, zero_add,
                        mulNonConst_apply_leaf, add_zero]
                  | node l r' =>
                      dsimp only at hprev_val ⊢; rw [hprev_val]
                      have hmnode : (NonAssocPoly.mul ((evalNonCommGates [] gs).getD x (NonAssocPoly.const 0))
                          ((evalNonCommGates [] gs).getD y (NonAssocPoly.const 0))).2 (.node l r') =
                          ((evalNonCommGates [] gs).getD x (NonAssocPoly.const 0)).2 l *
                          ((evalNonCommGates [] gs).getD y (NonAssocPoly.const 0)).2 r' := by
                        simp only [NonAssocPoly.mul, hx0, hy0, zero_smul, zero_add, mulNonConst_apply_node]
                      rw [hmnode]; by_cases hl : l.deg = j' + 1
                      · have hr : r'.deg = (k - 1 - j') + 1 := by simp only [LabelTree.deg] at ht; omega
                        rw [hx_ev l hl, hy_ev r' hr]
                        simp [show ¬(l.deg ≤ j') by omega, show l.deg ≤ j' + 1 by omega, add_assoc]
                      · have hx_miss : ((evalNonCommGates [] gs).getD x (NonAssocPoly.const 0)).2 l = 0 := by
                          by_contra hnz
                          exact hl ((hok.2.2.2 x hx_lt).2.2.2.2.1 l (Finsupp.mem_support_iff.mpr hnz) ▸ hx_deg)
                        rw [hx_miss, zero_mul, add_zero]; simp [show (l.deg ≤ j' + 1) ↔ (l.deg ≤ j') by omega]
  obtain ⟨hokF, hlenF, ⟨sufF, hsufF⟩, ⟨sufdF, hsufdF⟩, hwireF, hevF⟩ := hloop k (le_refl k)
  refine ⟨hokF, by omega, ⟨suf0 ++ sufF, by rw [hsufF, hsuf0, List.append_assoc]⟩,
    ⟨List.replicate suf0.length (k + 1) ++ sufdF, by rw [hsufdF, hds0, List.append_assoc]⟩, hwireF, fun t ht => ?_⟩
  rw [hevF t ht, hca, hcb]; cases t with
  | leaf _ => simp only [NonAssocPoly.mul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, mulNonConst_apply_leaf]; ring
  | node l r' =>
      have hlk : l.deg ≤ k := by simp only [LabelTree.deg] at ht; have := r'.one_le_deg; omega
      simp only [hlk, ↓reduceIte, NonAssocPoly.mul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, mulNonConst_apply_node]; ring

private theorem sum_odd_fin (k : Nat) : (∑ j ∈ Finset.range k, (1 + 2 * j)) = k * k := by
  induction k with | zero => rfl | succ k ih => rw [Finset.sum_range_succ, ih]; ring

private theorem homogBuildSlots_ok {F : Type} [CommSemiring F] {n d M : Nat}
    (step : Fin d → List (NonAssocGate F n) → List Nat → List (NonAssocGate F n) × List Nat × Option Nat)
    (bound : Nat → Nat) (gs0 : List (NonAssocGate F n)) (ds0 : List Nat)
    (slotSpec : Fin d → List (NonAssocGate F n) → List Nat → Option Nat → Prop)
    (hslot_mono : ∀ k gs ds gs' ds' w,
      (∀ x < gs.length, (evalNonCommGates [] gs').getD x (NonAssocPoly.const 0) =
          (evalNonCommGates [] gs).getD x (NonAssocPoly.const 0) ∧
        (evalNonAssocProdDepths [] gs').getD x 0 = (evalNonAssocProdDepths [] gs).getD x 0 ∧
        ds'.getD x 0 = ds.getD x 0) →
      (∀ u, w = some u → u < gs.length) → slotSpec k gs ds w → slotSpec k gs' ds' w)
    (hstep : ∀ (k : Fin d) (gs : List (NonAssocGate F n)) (ds : List Nat),
      HomogGatesOK gs ds d M → (∃ suf, gs = gs0 ++ suf) → (∃ sufd, ds = ds0 ++ sufd) →
      (let cur := step k gs ds; HomogGatesOK cur.1 cur.2.1 d M ∧ cur.1.length ≤ gs.length + bound k.val ∧
        (∃ suf, cur.1 = gs ++ suf) ∧ (∃ sufd, cur.2.1 = ds ++ sufd) ∧
        (∀ u, cur.2.2 = some u → u < cur.1.length ∧ cur.2.1.getD u 0 = k.val + 1) ∧
        slotSpec k cur.1 cur.2.1 cur.2.2)) :
    ∀ (m : Nat) (hm : m ≤ d), HomogGatesOK gs0 ds0 d M →
      let res := homogBuildSlots step m hm gs0 ds0
      HomogGatesOK res.1 res.2.1 d M ∧ res.1.length ≤ gs0.length + ∑ j ∈ Finset.range m, bound j ∧
      (∃ suf, res.1 = gs0 ++ suf) ∧ (∃ sufd, res.2.1 = ds0 ++ sufd) ∧
      (∀ i : Fin m, (∀ u, res.2.2 i = some u → u < res.1.length ∧ res.2.1.getD u 0 = i.val + 1) ∧
        slotSpec ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ res.1 res.2.1 (res.2.2 i)) := by
  intro m; induction m with
  | zero =>
      intro hm hok; dsimp only [homogBuildSlots]
      exact ⟨hok, by simp, ⟨[], by simp⟩, ⟨[], by simp⟩, fun i => Fin.elim0 i⟩
  | succ m ih =>
      intro hm hok
      obtain ⟨hokP, hlenP, ⟨sufP, hsufP⟩, ⟨sufdP, hsufdP⟩, hslotsP⟩ := ih (Nat.le_of_succ_le hm) hok
      set prev := homogBuildSlots step m (Nat.le_of_succ_le hm) gs0 ds0
      obtain ⟨hokC, hlenC, ⟨sufC, hsufC⟩, ⟨sufdC, hsufdC⟩, hwireC, hspecC⟩ :=
        hstep ⟨m, hm⟩ prev.1 prev.2.1 hokP ⟨sufP, hsufP⟩ ⟨sufdP, hsufdP⟩
      set cur := step ⟨m, hm⟩ prev.1 prev.2.1
      have hmono_p : ∀ x < prev.1.length,
          (evalNonCommGates [] cur.1).getD x (NonAssocPoly.const 0) =
            (evalNonCommGates [] prev.1).getD x (NonAssocPoly.const 0) ∧
          (evalNonAssocProdDepths [] cur.1).getD x 0 = (evalNonAssocProdDepths [] prev.1).getD x 0 ∧
          cur.2.1.getD x 0 = prev.2.1.getD x 0 := fun x hx => by
        rw [hsufC, hsufdC]; exact homog_prefix_mono prev.1 sufC prev.2.1 sufdC hokP.2.2.1 hx
      dsimp only [homogBuildSlots]
      refine ⟨hokC, ?_, ⟨sufP ++ sufC, by rw [hsufC, hsufP, List.append_assoc]⟩,
        ⟨sufdP ++ sufdC, by rw [hsufdC, hsufdP, List.append_assoc]⟩, fun i => ?_⟩
      · calc cur.1.length ≤ prev.1.length + bound m := hlenC
          _ ≤ gs0.length + (∑ j ∈ Finset.range m, bound j) + bound m := Nat.add_le_add_right hlenP _
          _ = gs0.length + ∑ j ∈ Finset.range (m + 1), bound j := by rw [Finset.sum_range_succ, Nat.add_assoc]
      · refine Fin.lastCases ⟨by simp; exact hwireC, by simp; exact hspecC⟩ (fun j => ?_) i
        obtain ⟨hwj, hsj⟩ := hslotsP j; simp only [Fin.snoc_castSucc, Fin.val_castSucc]
        refine ⟨fun u hu => ?_, hslot_mono _ prev.1 prev.2.1 cur.1 cur.2.1 _ hmono_p (fun u hu => (hwj u hu).1) hsj⟩
        obtain ⟨hu1, hu2⟩ := hwj u hu; have hlen_le : prev.1.length ≤ cur.1.length := by rw [hsufC]; simp
        exact ⟨Nat.lt_of_lt_of_le hu1 hlen_le, (hmono_p u hu1).2.2 ▸ hu2⟩

/-- Exact specification of `homogNonAssoc C d`:
1. `H.gates` is well-formed, constant-free (`0` `.const` gates), and size `≤ d^2 * C.gates.length`.
2. Every gate in `H` is strictly homogeneous of degree `1 ≤ deg ≤ d` and has depth `≤ C.maxProdDepth`.
3. `H.constTerms[v] = (evalNonCommGate C v).1` and `H.wires[v] k` computes the exact
   degree-`(k + 1)` homogeneous component of `(evalNonCommGate C v).2`. -/
theorem homogNonAssoc_spec {F : Type} [CommSemiring F] {n d : Nat}
    (C : NonAssocArithCircuit F n) (hwf : C.WellFormed = true) :
    let H := homogNonAssoc C d
    HomogGatesOK H.gates H.gateDegs d C.maxProdDepth ∧ H.gates.length ≤ d * d * C.gates.length ∧
    H.constTerms.length = C.gates.length ∧ H.wires.length = C.gates.length ∧
    (∀ v < C.gates.length, H.constTerms.getD v 0 = (evalNonCommGate C v).1) ∧
    (∀ v < C.gates.length, ∀ k : Fin d,
      (∀ u, H.wires.getD v (fun _ => none) k = some u → u < H.gates.length ∧ H.gateDegs.getD u 0 = k.val + 1) ∧
      (∀ t : LabelTree (Fin n), t.deg = k.val + 1 →
        (match H.wires.getD v (fun _ => none) k with
          | none => 0 | some u => ((evalNonCommGates [] H.gates).getD u (NonAssocPoly.const 0)).2 t) =
          (evalNonCommGate C v).2 t)) := by
  let M := C.maxProdDepth
  let SlotPred : Nat → (Fin d → Option Nat) → List (NonAssocGate F n) → List Nat → Prop := fun j w gs ds =>
    ∀ k : Fin d, (∀ u, w k = some u → u < gs.length ∧ ds.getD u 0 = k.val + 1 ∧
        (evalNonAssocProdDepths [] gs).getD u 0 ≤ (evalNonAssocProdDepths [] C.gates).getD j 0) ∧
      (∀ t : LabelTree (Fin n), t.deg = k.val + 1 →
        (match w k with | none => 0 | some u => ((evalNonCommGates [] gs).getD u (NonAssocPoly.const 0)).2 t) =
          (evalNonCommGate C j).2 t)
  have hgo : ∀ (rest : List (NonAssocGate F n)) (v : Nat) (hdrop : C.gates.drop v = rest) (hv : v ≤ C.gates.length)
      (cs : List F) (ws : List (Fin d → Option Nat)) (gs : List (NonAssocGate F n)) (ds : List Nat),
      cs.length = v → ws.length = v → HomogGatesOK gs ds d M → gs.length ≤ d * d * v →
      (∀ j < v, cs.getD j 0 = (evalNonCommGate C j).1) →
      (∀ j < v, SlotPred j (ws.getD j (fun _ => none)) gs ds) →
      let H := homogNonAssocGo d rest cs ws gs ds
      HomogGatesOK H.gates H.gateDegs d M ∧ H.gates.length ≤ d * d * C.gates.length ∧
      H.constTerms.length = C.gates.length ∧ H.wires.length = C.gates.length ∧
      (∀ j < C.gates.length, H.constTerms.getD j 0 = (evalNonCommGate C j).1) ∧
      (∀ j < C.gates.length, SlotPred j (H.wires.getD j (fun _ => none)) H.gates H.gateDegs) := by
    intro rest; induction rest with
    | nil =>
        intro v hdrop _ cs ws gs ds hcl hwl hok hlen hcs hws
        have hve : v = C.gates.length := by
          have h1 := congrArg List.length hdrop; simp only [List.length_drop, List.length_nil] at h1; omega
        subst hve; exact ⟨hok, hlen, hcl, hwl, hcs, hws⟩
    | cons g rest ih =>
        intro v hdrop hv cs ws gs ds hcl hwl hok hlen hcs hws
        have hv_lt : v < C.gates.length := by
          by_contra hge; rw [List.drop_of_length_le (Nat.le_of_not_lt hge)] at hdrop; cases hdrop
        have h1 := List.drop_eq_getElem_cons hv_lt; rw [hdrop] at h1
        have hg_eq : C.gates[v]'hv_lt = g := (List.cons.inj h1).1.symm
        have hdrop' : C.gates.drop (v + 1) = rest := (List.cons.inj h1).2.symm
        have hval_g := nonAssocGate_valid_of_wellFormed C.gates 0 (Bool.and_eq_true _ _ |>.mp hwf).1 hv_lt
        rw [Nat.zero_add, hg_eq] at hval_g
        have hMg_le := maxProdDepth_ge_gate C v hv_lt
        have hevC_v := evalNonCommGates_gate C hwf v hv_lt; rw [hg_eq] at hevC_v
        have hdpC_v := evalNonAssocProdDepths_gate C hwf v hv_lt; rw [hg_eq] at hdpC_v
        dsimp only [homogNonAssocGo]
        let cNew : F := match (generalizing := false) g with
          | .const c => c | .var _ => 0
          | .linComb c₁ a c₂ b => c₁ * cs.getD a 0 + c₂ * cs.getD b 0
          | .mul a b => cs.getD a 0 * cs.getD b 0
        have hcs_next : ∀ j < v + 1, (cs ++ [cNew]).getD j 0 = (evalNonCommGate C j).1 := fun j hj => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hcl ▸ hj')]; exact hcs j hj'
          · rw [list_getD_append_last cs cNew 0 j hcl]; unfold evalNonCommGate; rw [hevC_v]
            cases g with | const _ | var _ => rfl | linComb _ a _ b | mul a b =>
              simp only [NonAssocGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval_g
              dsimp only [cNew]; rw [hcs a hval_g.1, hcs b hval_g.2]; rfl
        let slotSpec : Fin d → List (NonAssocGate F n) → List Nat → Option Nat → Prop := fun k gs' ds' w =>
          (∀ u, w = some u → (evalNonAssocProdDepths [] gs').getD u 0 ≤ (evalNonAssocProdDepths [] C.gates).getD v 0) ∧
          (∀ t : LabelTree (Fin n), t.deg = k.val + 1 →
            (match w with | none => 0 | some u => ((evalNonCommGates [] gs').getD u (NonAssocPoly.const 0)).2 t) =
              (evalNonCommGate C v).2 t)
        have hspec_mono : ∀ k gs1 ds1 gs2 ds2 w,
            (∀ x < gs1.length, (evalNonCommGates [] gs2).getD x (NonAssocPoly.const 0) =
                (evalNonCommGates [] gs1).getD x (NonAssocPoly.const 0) ∧
              (evalNonAssocProdDepths [] gs2).getD x 0 = (evalNonAssocProdDepths [] gs1).getD x 0 ∧
              ds2.getD x 0 = ds1.getD x 0) →
            (∀ u, w = some u → u < gs1.length) → slotSpec k gs1 ds1 w → slotSpec k gs2 ds2 w :=
          fun _ _ _ _ _ w hmon hw ⟨hs1, hs2⟩ => ⟨fun u hu => (hmon u (hw u hu)).2.1 ▸ hs1 u hu, fun t ht => by
            rw [← hs2 t ht]; cases w with | none => rfl | some u => dsimp only; rw [(hmon u (hw u rfl)).1]⟩
        have hsub_gs : ∀ {gs1 : List (NonAssocGate F n)} {ds1 : List Nat} {hlen1 : ds.length = gs.length},
            (∃ suf1, gs1 = gs ++ suf1) → (∃ sufd1, ds1 = ds ++ sufd1) → ∀ x < gs.length,
              (evalNonCommGates [] gs1).getD x (NonAssocPoly.const 0) =
                (evalNonCommGates [] gs).getD x (NonAssocPoly.const 0) ∧
              (evalNonAssocProdDepths [] gs1).getD x 0 = (evalNonAssocProdDepths [] gs).getD x 0 ∧
              ds1.getD x 0 = ds.getD x 0 := fun {gs1} {ds1} {hlen1} ⟨suf1, hs1⟩ ⟨sufd1, hsd1⟩ x hx => by
          rw [hs1, hsd1]; exact homog_prefix_mono gs suf1 ds sufd1 hlen1 hx
        let built := match (generalizing := false) g with
          | .const _ => (gs, ds, fun _ : Fin d => none)
          | .var i => if _hd0 : 0 < d then
              let gs' : List (NonAssocGate F n) := gs ++ [NonAssocGate.var i]
              let ds' : List Nat := ds ++ [1]
              (gs', ds', fun k : Fin d => if k.val = 0 then some gs.length else none)
            else (gs, ds, fun _ : Fin d => none)
          | .linComb c₁ a c₂ b =>
              let wa := ws.getD a (fun _ => none)
              let wb := ws.getD b (fun _ => none)
              homogBuildSlots (fun k gs' ds' =>
                homogCombineOpt c₁ (wa k) c₂ (wb k) (k.val + 1) gs' ds') d (le_refl d) gs ds
          | .mul a b =>
              let ca := cs.getD a 0
              let cb := cs.getD b 0
              let wa := ws.getD a (fun _ => none)
              let wb := ws.getD b (fun _ => none)
              homogBuildSlots (fun k gs' ds' =>
                homogMulDegStep ca cb wa wb k.val k.isLt gs' ds') d (le_refl d) gs ds
        have hbuilt : HomogGatesOK built.1 built.2.1 d M ∧ built.1.length ≤ gs.length + d * d ∧
            (∃ suf, built.1 = gs ++ suf) ∧ (∃ sufd, built.2.1 = ds ++ sufd) ∧
            SlotPred v built.2.2 built.1 built.2.1 := by
          dsimp only [built]; cases g with
          | const c => exact ⟨hok, Nat.le_add_right _ _, ⟨[], by simp⟩, ⟨[], by simp⟩, fun k =>
              ⟨(fun _ h => by cases h), fun t _ => by unfold evalNonCommGate; rw [hevC_v]; simp [NonAssocPoly.const]⟩⟩
          | var i =>
              dsimp only [SlotPred]; split_ifs with hd0
              · have hok' := homogGatesOK_push hok (.var i) 1 (fun _ h => by cases h) (le_refl 1) hd0
                  (by simp [NonAssocGate.valid]) rfl (fun _ _ h => by cases h)
                have hln : (evalNonCommGates ([] : List (NonAssocPoly F n)) gs).length = gs.length := by
                  rw [evalNonCommGates_len, List.length_nil, Nat.zero_add]
                have hld : (evalNonAssocProdDepths [] gs).length = gs.length := by
                  rw [evalNonAssocProdDepths_len, List.length_nil, Nat.zero_add]
                refine ⟨hok', by rw [List.length_append, List.length_singleton]; nlinarith,
                  ⟨[.var i], rfl⟩, ⟨[1], rfl⟩, fun k => ⟨fun u hu => ?_, fun t ht => ?_⟩⟩
                · dsimp only at hu ⊢; split_ifs at hu with hk0; cases hu
                  have hds := list_getD_append_last ds 1 0 gs.length hok.2.2.1
                  have hdp : (evalNonAssocProdDepths [] (gs ++ [.var i])).getD gs.length 0 = 0 := by
                    rw [evalNonAssocProdDepths_append]; simp only [evalNonAssocProdDepths]
                    exact list_getD_append_last _ 0 0 gs.length hld
                  exact ⟨by simp, by rw [hds, hk0], hdp.symm ▸ Nat.zero_le _⟩
                · unfold evalNonCommGate; rw [hevC_v]; dsimp only; split_ifs with hk0
                  · rw [evalNonCommGates_append]; simp only [evalNonCommGates]
                    exact (list_getD_append_last _ (NonAssocPoly.var i) _ gs.length hln).symm ▸ rfl
                  · have hne : t ≠ .leaf i := fun h => by
                      have := congrArg LabelTree.deg h; simp [LabelTree.deg] at this; omega
                    simp [NonAssocPoly.var, Ne.symm hne]
              · have hd0' : d = 0 := by omega
                subst hd0'; exact ⟨hok, by simp, ⟨[], by simp⟩, ⟨[], by simp⟩, fun k => Fin.elim0 k⟩
          | linComb c₁ a c₂ b =>
              simp only [NonAssocGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval_g
              have hwa := hws a hval_g.1; have hwb := hws b hval_g.2
              have hbs := homogBuildSlots_ok (M := M) (fun k gs' ds' =>
                  homogCombineOpt c₁ (ws.getD a _ k) c₂ (ws.getD b _ k) (k.val + 1) gs' ds')
                (fun _ => 1) gs ds slotSpec hspec_mono
                (fun k gs1 ds1 hok1 s1 sd1 => by
                  have hl1 := hsub_gs (hlen1 := hok.2.2.1) s1 sd1
                  have hlen1 : gs.length ≤ gs1.length := by rcases s1 with ⟨_, rfl⟩; simp
                  have hslot_c : ∀ (c : Nat) (hwc : SlotPred c (ws.getD c (fun _ => none)) gs ds)
                      (hle : (evalNonAssocProdDepths [] C.gates).getD c 0 ≤
                        max ((evalNonAssocProdDepths [] C.gates).getD a 0)
                          ((evalNonAssocProdDepths [] C.gates).getD b 0)),
                      ∀ x, ws.getD c _ k = some x → x < gs1.length ∧ ds1.getD x 0 = k.val + 1 ∧
                        (evalNonAssocProdDepths [] gs1).getD x 0 ≤ (evalNonAssocProdDepths [] C.gates).getD v 0 :=
                    fun c hwc hle x hx => by
                      obtain ⟨hx1, hx2, hx3⟩ := (hwc k).1 x hx; obtain ⟨_, hdx, hdsx⟩ := hl1 x hx1
                      exact ⟨Nat.lt_of_lt_of_le hx1 hlen1, hdsx ▸ hx2, by rw [hdx, hdpC_v]; exact le_trans hx3 hle⟩
                  obtain ⟨hokC, hlenC, ⟨sufC, hsufC, hdsC⟩, hvalC, hnoneC⟩ := homogCombineOpt_ok
                    (Mg := (evalNonAssocProdDepths [] C.gates).getD v 0) c₁ (ws.getD a _ k) c₂ (ws.getD b _ k)
                    (k.val + 1) (by omega) k.isLt gs1 ds1 hok1
                    (hslot_c a hwa (le_max_left _ _)) (hslot_c b hwb (le_max_right _ _))
                  refine ⟨hokC, hlenC, ⟨sufC, hsufC⟩, ⟨List.replicate sufC.length (k.val + 1), hdsC⟩,
                    fun u hu => ⟨(hvalC u hu).1, (hvalC u hu).2.1⟩, fun u hu => (hvalC u hu).2.2.1, fun t ht => ?_⟩
                  have hslot_val : ∀ (c : Nat) (hwc : SlotPred c (ws.getD c (fun _ => none)) gs ds),
                      (match ws.getD c (fun _ => none) k with
                        | none => (0 : F)
                        | some x => ((evalNonCommGates [] gs1).getD x (NonAssocPoly.const 0)).2 t) =
                        (evalNonCommGate C c).2 t := fun c hwc => by
                    cases hx : ws.getD c (fun _ => none) k with
                    | none => rw [← (hwc k).2 t ht, hx]
                    | some x => dsimp only; rw [(hl1 x ((hwc k).1 x hx).1).1, ← (hwc k).2 t ht, hx]
                  have hA_val := hslot_val a hwa; have hB_val := hslot_val b hwb
                  unfold evalNonCommGate at hA_val hB_val ⊢; rw [hevC_v]
                  cases hres : (homogCombineOpt c₁ (ws.getD a _ k) c₂ (ws.getD b _ k) (k.val + 1) gs1 ds1).2.2 with
                  | none =>
                      obtain ⟨ha0, hb0⟩ := hnoneC hres; rw [ha0] at hA_val; rw [hb0] at hB_val
                      simp only [NonAssocPoly.add, NonAssocPoly.smul, ← hA_val, ← hB_val,
                        Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero, add_zero]
                  | some u =>
                      dsimp only; rw [(hvalC u hres).2.2.2 t]
                      cases hxa' : ws.getD a (fun _ => none) k <;> cases hyb' : ws.getD b (fun _ => none) k <;>
                        rw [hxa'] at hA_val <;> rw [hyb'] at hB_val <;> dsimp only at hA_val hB_val <;>
                        simp only [Option.elim_none, Option.elim_some, NonAssocPoly.add, NonAssocPoly.smul,
                          Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
                        (conv_rhs => arg 1; arg 2; rw [← hA_val]) <;> (conv_rhs => arg 2; arg 2; rw [← hB_val]))
                d (le_refl d) hok
              rcases hbs with ⟨hokB, hlenB, ⟨sufB, hsufB⟩, ⟨sufdB, hsufdB⟩, hslotsB⟩
              have hsum1 : (∑ _j ∈ Finset.range d, 1) ≤ d * d := by simpa using Nat.le_mul_self d
              exact ⟨hokB, le_trans hlenB (Nat.add_le_add_left hsum1 _), ⟨sufB, hsufB⟩, ⟨sufdB, hsufdB⟩,
                fun k => ⟨fun u hu => ⟨((hslotsB k).1 u hu).1, ((hslotsB k).1 u hu).2, (hslotsB k).2.1 u hu⟩,
                  (hslotsB k).2.2⟩⟩
          | mul a b =>
              simp only [NonAssocGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval_g
              have hwa := hws a hval_g.1; have hwb := hws b hval_g.2
              have hbs := homogBuildSlots_ok (M := M) (fun k gs' ds' =>
                  homogMulDegStep (cs.getD a 0) (cs.getD b 0) (ws.getD a (fun _ => none))
                    (ws.getD b (fun _ => none)) k.val k.isLt gs' ds')
                (fun j => 1 + 2 * j) gs ds slotSpec hspec_mono
                (fun k gs1 ds1 hok1 s1 sd1 => by
                  have hl1 := hsub_gs (hlen1 := hok.2.2.1) s1 sd1
                  have hlen1 : gs.length ≤ gs1.length := by rcases s1 with ⟨_, rfl⟩; simp
                  have hslot1 : ∀ (c : Nat) (hwc : SlotPred c (ws.getD c (fun _ => none)) gs ds)
                      (hle : (evalNonAssocProdDepths [] C.gates).getD c 0 ≤
                        max ((evalNonAssocProdDepths [] C.gates).getD a 0)
                          ((evalNonAssocProdDepths [] C.gates).getD b 0))
                      (m : Fin d) (u : Nat), ws.getD c (fun _ => none) m = some u →
                        u < gs1.length ∧ ds1.getD u 0 = m.val + 1 ∧
                        (evalNonAssocProdDepths [] gs1).getD u 0 + 1 ≤ (evalNonAssocProdDepths [] C.gates).getD v 0 ∧
                        ∀ t : LabelTree (Fin n), t.deg = m.val + 1 →
                          ((evalNonCommGates [] gs1).getD u (NonAssocPoly.const 0)).2 t = (evalNonCommGate C c).2 t :=
                    fun c hwc hle m u hu => by
                      obtain ⟨hu1, hu2, hu3⟩ := (hwc m).1 u hu; obtain ⟨hevx, hdp, hds⟩ := hl1 u hu1
                      exact ⟨Nat.lt_of_lt_of_le hu1 hlen1, hds ▸ hu2, by
                        rw [hdp, hdpC_v]; dsimp only; rw [Nat.add_comm _ 1]
                        exact Nat.add_le_add_left (le_trans hu3 hle) 1, fun t ht => by rw [hevx, ← (hwc m).2 t ht, hu]⟩
                  obtain ⟨hokM, hlenM, ⟨sufM, hsufM⟩, ⟨sufdM, hsufdM⟩, hwireM, hevM⟩ :=
                    homogMulDegStep_ok (Mg := (evalNonAssocProdDepths [] C.gates).getD v 0) hMg_le
                      (cs.getD a 0) (cs.getD b 0) (ws.getD a (fun _ => none)) (ws.getD b (fun _ => none))
                      (evalNonCommGate C a) (evalNonCommGate C b) k.val k.isLt gs1 ds1 hok1
                      (fun m u => ⟨hslot1 a hwa (le_max_left _ _) m u, hslot1 b hwb (le_max_right _ _) m u⟩)
                      (fun m hm t ht => by have h := (hwa m).2 t ht; rw [hm] at h; exact h.symm)
                      (fun m hm t ht => by have h := (hwb m).2 t ht; rw [hm] at h; exact h.symm)
                      (hcs a hval_g.1) (hcs b hval_g.2)
                  refine ⟨hokM, by simpa [add_assoc] using hlenM, ⟨sufM, hsufM⟩, ⟨sufdM, hsufdM⟩,
                    fun u hu => ⟨(hwireM u hu).1, (hwireM u hu).2.1⟩, fun u hu => (hwireM u hu).2.2, fun t ht => ?_⟩
                  rw [hevM t ht]; unfold evalNonCommGate; rw [hevC_v])
                d (le_refl d) hok
              rcases hbs with ⟨hokB, hlenB, ⟨sufB, hsufB⟩, ⟨sufdB, hsufdB⟩, hslotsB⟩
              rw [sum_odd_fin] at hlenB
              exact ⟨hokB, hlenB, ⟨sufB, hsufB⟩, ⟨sufdB, hsufdB⟩, fun k =>
                ⟨fun u hu => ⟨((hslotsB k).1 u hu).1, ((hslotsB k).1 u hu).2, (hslotsB k).2.1 u hu⟩, (hslotsB k).2.2⟩⟩
        rcases hbuilt with ⟨hokB, hlenB, ⟨sufB, hsufB⟩, ⟨sufdB, hsufdB⟩, hslotV⟩
        have hlen_pre_le : gs.length ≤ built.1.length := by rw [hsufB]; simp
        have hws_next : ∀ j < v + 1, SlotPred j ((ws ++ [built.2.2]).getD j (fun _ => none)) built.1 built.2.1 := by
          intro j hj; rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hwl ▸ hj')]
            rw [← List.getD_eq_getElem?_getD]; intro k; obtain ⟨hwj1, hwj2⟩ := hws j hj' k
            refine ⟨fun u hu => ?_, fun t ht => ?_⟩
            · obtain ⟨hu1, hu2, hu3⟩ := hwj1 u hu
              have hm := hsub_gs (hlen1 := hok.2.2.1) ⟨sufB, hsufB⟩ ⟨sufdB, hsufdB⟩ u hu1
              exact ⟨Nat.lt_of_lt_of_le hu1 hlen_pre_le, hm.2.2 ▸ hu2, hm.2.1 ▸ hu3⟩
            · rw [← hwj2 t ht]; cases hwk : ws.getD j (fun _ => none) k with
              | none => rfl
              | some u =>
                  dsimp only
                  rw [(hsub_gs (hlen1 := hok.2.2.1) ⟨sufB, hsufB⟩ ⟨sufdB, hsufdB⟩ u (hwj1 u hwk).1).1]
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq hwl), hwl,
              Nat.sub_self, List.getElem?_singleton]; exact hslotV
        exact ih (v + 1) hdrop' hv_lt (cs ++ [cNew]) (ws ++ [built.2.2]) built.1 built.2.1
          (by simp [hcl]) (by simp [hwl]) hokB (by calc built.1.length ≤ gs.length + d * d := hlenB
            _ ≤ d * d * v + d * d := Nat.add_le_add_right hlen _
            _ = d * d * (v + 1) := by ring)
          hcs_next hws_next
  obtain ⟨hok, hlen, hcl, hwl, hcs, hws⟩ := hgo C.gates 0 (by simp) (Nat.zero_le _) [] [] [] [] rfl rfl
    ⟨rfl, fun _ h => by simp at h, rfl, fun _ hu => by simp at hu⟩ (by simp) (fun _ h => by omega) (fun _ h => by omega)
  exact ⟨hok, hlen, hcl, hwl, hcs, fun v hv k => ⟨fun u hu => ⟨((hws v hv k).1 u hu).1, ((hws v hv k).1 u hu).2.1⟩,
    (hws v hv k).2⟩⟩

/-- Nonzero-detection equivalence for `homogNonAssoc` on both `evalNonComm` and `evalComm` over any
degree `0 ≤ deg(f) ≤ d`: `f ≠ (0, 0)` iff its scalar constant term is nonzero OR some degree slot
`1 ≤ k + 1 ≤ d` has a nonzero homogeneous wire (`[MRS25-E3]` unknown-degree union). -/
theorem homogNonAssoc_nonzero_iff {F : Type} [CommSemiring F] {n d : Nat}
    (C : NonAssocArithCircuit F n) (hwf : C.WellFormed = true) (hdeg : C.evalNonComm.HasDegreeLe d) :
    let H := homogNonAssoc C d
    (C.evalNonComm ≠ (0, 0) ↔ H.constTerms.getD C.out 0 ≠ 0 ∨ ∃ k : Fin d, ∃ u : Nat,
        H.wires.getD C.out (fun _ => none) k = some u ∧
          (evalNonCommGates [] H.gates).getD u (NonAssocPoly.const 0) ≠ (0, 0)) ∧
    (C.evalComm ≠ (0, 0) ↔ H.constTerms.getD C.out 0 ≠ 0 ∨ ∃ k : Fin d, ∃ u : Nat,
        H.wires.getD C.out (fun _ => none) k = some u ∧
          projToComm ((evalNonCommGates [] H.gates).getD u (NonAssocPoly.const 0)) ≠ (0, 0)) := by
  have hout : C.out < C.gates.length := (Bool.and_eq_true _ _ |>.mp hwf).2 |> of_decide_eq_true
  obtain ⟨hok, _, _, _, hcs, hws⟩ := homogNonAssoc_spec C hwf
  have hev_out : C.evalNonComm = evalNonCommGate C C.out := rfl
  have hconst_out : (homogNonAssoc C d).constTerms.getD C.out 0 = C.evalNonComm.1 := hcs C.out hout
  have hfib_sum : ∀ (u₀ : CommTree (Fin n)) (k : Fin d) (u : Nat),
      (homogNonAssoc C d).wires.getD C.out (fun _ => none) k = some u → u₀.deg = k.val + 1 →
      (projToComm (0, ((evalNonCommGates [] (homogNonAssoc C d).gates).getD u
        (NonAssocPoly.const 0)).2)).2 u₀ = (projToComm (0, C.evalNonComm.2)).2 u₀ := fun u₀ k u hw hdu => by
    rw [projToComm_eq_commProject, projToComm_eq_commProject]
    exact Finset.sum_congr rfl fun t'' _ => by have h := (hws C.out hout k).2 t'' (t''.2.trans hdu); rwa [hw] at h
  have hcomm : C.evalComm = projToComm C.evalNonComm := C.evalComm_eq_projToComm
  refine ⟨⟨fun hne => ?_, ?_⟩, ⟨fun hne => ?_, ?_⟩⟩
  · by_cases hc : C.evalNonComm.1 ≠ 0
    · exact Or.inl (hconst_out ▸ hc)
    · push Not at hc
      obtain ⟨t₀, ht₀⟩ := Finsupp.support_nonempty_iff.mpr fun h0 => hne (Prod.ext hc h0)
      have := t₀.one_le_deg; have := hdeg t₀ ht₀; let k : Fin d := ⟨t₀.deg - 1, by omega⟩
      have hcomp := (hws C.out hout k).2 t₀ (by simp [k]; omega)
      cases hw : (homogNonAssoc C d).wires.getD C.out (fun _ => none) k with
      | none => rw [hw] at hcomp; exact absurd hcomp.symm (Finsupp.mem_support_iff.mp ht₀)
      | some u =>
          exact Or.inr ⟨k, u, hw, fun h0 => Finsupp.mem_support_iff.mp ht₀
            (by rw [hw] at hcomp; dsimp only at hcomp; rw [h0] at hcomp; exact hcomp.symm)⟩
  · rintro (hc | ⟨k, u, hw, hne⟩)
    · exact fun h0 => (hconst_out ▸ hc) (congrArg Prod.fst h0)
    · obtain ⟨hw1, hw2⟩ := hws C.out hout k; have hu_lt := (hw1 u hw).1
      obtain ⟨t₀, ht₀⟩ := Finsupp.support_nonempty_iff.mpr fun h0 => hne (Prod.ext (hok.2.2.2 u hu_lt).2.2.2.1 h0)
      have hcomp := hw2 t₀ ((hw1 u hw).2 ▸ (hok.2.2.2 u hu_lt).2.2.2.2.1 t₀ ht₀)
      rw [hw] at hcomp; dsimp only at hcomp; intro h0
      apply Finsupp.mem_support_iff.mp ht₀; rw [hcomp, ← hev_out, h0]; rfl
  · by_cases hc : C.evalComm.1 ≠ 0
    · exact Or.inl (hconst_out ▸ (by rw [hcomm] at hc; exact hc))
    · push Not at hc
      obtain ⟨u₀, hu₀⟩ := Finsupp.support_nonempty_iff.mpr fun h0 => hne (Prod.ext hc h0)
      have hfib_nz : (projToComm (0, C.evalNonComm.2)).2 u₀ ≠ 0 := by
        change (projToComm C.evalNonComm).2 u₀ ≠ 0; rw [← hcomm]; exact Finsupp.mem_support_iff.mp hu₀
      have hcp := hfib_nz; rw [projToComm_eq_commProject] at hcp
      obtain ⟨t₀, _, ht₀_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcp
      have := t₀.1.one_le_deg; have := hdeg t₀.1 (Finsupp.mem_support_iff.mpr ht₀_nz)
      let k : Fin d := ⟨t₀.1.deg - 1, by omega⟩
      cases hw : (homogNonAssoc C d).wires.getD C.out (fun _ => none) k with
      | none =>
          have hcomp := (hws C.out hout k).2 t₀.1 (by simp [k]; omega); rw [hw] at hcomp
          exact absurd hcomp.symm ht₀_nz
      | some u =>
          refine Or.inr ⟨k, u, hw, fun h0 => hfib_nz ?_⟩
          have hdu : u₀.deg = k.val + 1 := by have := t₀.2; simp [k]; omega
          rw [← hfib_sum u₀ k u hw hdu]
          have hu_fst := (hok.2.2.2 u ((hws C.out hout k).1 u hw).1).2.2.2.1
          have hp0 : (0, ((evalNonCommGates [] (homogNonAssoc C d).gates).getD u (NonAssocPoly.const 0)).2) =
              (evalNonCommGates [] (homogNonAssoc C d).gates).getD u (NonAssocPoly.const 0) :=
            Prod.ext hu_fst.symm rfl
          change (projToComm (0, _)).2 u₀ = 0; rw [hp0, h0]; rfl
  · rintro (hc | ⟨k, u, hw, hne⟩)
    · rw [hconst_out] at hc; intro h0; apply hc
      have h1 : C.evalComm.1 = 0 := by rw [h0]
      rw [hcomm] at h1; exact h1
    · obtain ⟨hw1, _⟩ := hws C.out hout k; have hu_lt := (hw1 u hw).1
      obtain ⟨u₀, hu₀⟩ := Finsupp.support_nonempty_iff.mpr fun h0 => hne (Prod.ext (hok.2.2.2 u hu_lt).2.2.2.1 h0)
      have hu0_nz : (projToComm (0, ((evalNonCommGates [] (homogNonAssoc C d).gates).getD u
          (NonAssocPoly.const 0)).2)).2 u₀ ≠ 0 := Finsupp.mem_support_iff.mp hu₀
      have hdu : u₀.deg = k.val + 1 := by
        have hcp := hu0_nz; rw [projToComm_eq_commProject] at hcp
        obtain ⟨t₀, _, ht₀_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcp
        rw [← (hw1 u hw).2, ← t₀.2]; exact (hok.2.2.2 u hu_lt).2.2.2.2.1 t₀.1 (Finsupp.mem_support_iff.mpr ht₀_nz)
      rw [hfib_sum u₀ k u hw hdu] at hu0_nz
      intro h0; apply hu0_nz; change (projToComm C.evalNonComm).2 u₀ = 0; rw [← hcomm, h0]; rfl


end PNP.MRS25HomogenizationCore
