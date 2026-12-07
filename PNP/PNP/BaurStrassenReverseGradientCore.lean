/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AlgebraicNaturalProofsCore
import PNP.IdealProofSystemCore
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.Ring

/-!
# Baur–Strassen Reverse-Mode Algebraic Gradient Theorem (`L(f, ∇f) ≤ 5 · L(f)`)

This module mechanizes the constructive reverse-mode automatic differentiation theorem of
Walter Baur and Volker Strassen (*Theoret. Comput. Sci.* 22(3):317–330, 1983, *"The complexity
of partial derivatives"*) over arbitrary commutative rings `[CommRing R]`:

1. **Linear-Operation Straight-Line Arithmetic Circuits (`LinArithDAG`, `MultiOutLinArithDAG`):**
   - Straight-line DAG circuits over any ring `R` with constant (`const`), input (`var`),
     addition (`add`), subtraction (`sub`), scalar multiplication (`smul`), and non-scalar
     multiplication (`mul`) gates, equipped with explicit `size` (total gate count) and
     `multCost` (non-scalar `mul` gate count), universal `R`-algebra semantics (`evalRing`),
     and formal multivariate polynomial semantics (`toMvPoly` in `MvPolynomial (Fin n) R`).
   - Exact embeddings from `PNP.AlgebraicNaturalProofsCore.ArithDAG` and
     `PNP.IdealProofSystem.AlgCircuit`, together with a pure `ArithGate` extraction
     (`MultiOutArithDAG`) whenever the input circuit uses no `sub` or `smul` gates.
2. **Constructive Adjoint DAG Compiler (`gradCircuit`):**
   - Compiles any well-formed `C : LinArithDAG R n` computing `f(x_0, ..., x_{n-1})` into a
     multi-output DAG `gradCircuit C : MultiOutLinArithDAG R n (n + 1)` computing
     `(f, ∂f/∂x_0, ..., ∂f/∂x_{n-1})` over `MvPolynomial (Fin n) R` (without analytic limits
     or division) with:
     - `size ≤ 5 * C.size`, and
     - `multCost ≤ 3 * C.multCost`.
   - When `C` uses only `const`, `var`, `add`, `mul`, the compiled `gradCircuit C` also uses only
     those gates, yielding a pure `ArithDAG`-gate multi-output gradient circuit
     (`baur_strassen_reverse_gradient_arithDAG`) with the same `5 * L` and `3 * multCost` bounds.
3. **Gradient Rescaling & Power-Sum Reduction (`baur_strassen_powerSum_reduction`):**
   - Appends scalar-multiplication output layers with `0` additional non-scalar multiplications,
     reducing `(X_0^d, ..., X_{n-1}^d)` to a single-output circuit for `∑ i, X_i^{d+1}` with at
     most `3 * C.multCost` non-scalar multiplications and `5 * C.size + n` total gates whenever
     `(d + 1 : R)` is invertible.
-/

namespace PNP.BaurStrassenReverseGradientCore

open scoped BigOperators
open PNP.AlgebraicNaturalProofsCore

/-! ## Section 1: Straight-Line Arithmetic Circuits & Cost Metrics -/

/-- Single gate in a division-free straight-line arithmetic DAG circuit over `R` in `n` input
variables `Fin n`. Wire indices `u, v : Nat` reference strictly earlier gates. -/
inductive LinArithGate (R : Type) (n : Nat) where
  | const (c : R)
  | var   (i : Fin n)
  | add   (u v : Nat)
  | sub   (u v : Nat)
  | smul  (c : R) (u : Nat)
  | mul   (u v : Nat)
  deriving DecidableEq

namespace LinArithGate

/-- Local acyclicity check ensuring every referenced wire index is strictly smaller than `idx`. -/
def valid {R : Type} {n : Nat} (idx : Nat) : LinArithGate R n → Bool
  | .const _  => true
  | .var _    => true
  | .add u v  => decide (u < idx) && decide (v < idx)
  | .sub u v  => decide (u < idx) && decide (v < idx)
  | .smul _ u => decide (u < idx)
  | .mul u v  => decide (u < idx) && decide (v < idx)

/-- Non-scalar multiplication indicator: `1` for `.mul`, `0` for constants, inputs, and linear
operations (`add`, `sub`, `smul`). -/
def mulWeight {R : Type} {n : Nat} : LinArithGate R n → Nat
  | .mul _ _ => 1
  | _        => 0

/-- Predicate indicating whether a gate uses only `const`, `var`, `add`, and `mul`. -/
def isBasic {R : Type} {n : Nat} : LinArithGate R n → Bool
  | .const _  => true
  | .var _    => true
  | .add _ _  => true
  | .sub _ _  => false
  | .smul _ _ => false
  | .mul _ _  => true

/-- Evaluate one `LinArithGate` in any ring `S` via scalar map `φ : R → S` and prior wire
values `vals : List S`. Out-of-range wires default to `0`. -/
def evalStep {R S : Type} [Ring S] {n : Nat}
    (φ : R → S) (x : Fin n → S) (vals : List S) : LinArithGate R n → S
  | .const c  => φ c
  | .var i    => x i
  | .add u v  => vals.getD u 0 + vals.getD v 0
  | .sub u v  => vals.getD u 0 - vals.getD v 0
  | .smul c u => φ c * vals.getD u 0
  | .mul u v  => vals.getD u 0 * vals.getD v 0

/-- Formal syntactic degree of one `LinArithGate` given prior wire degrees `degs : List Nat`. -/
def degStep {R : Type} {n : Nat} (degs : List Nat) : LinArithGate R n → Nat
  | .const _  => 0
  | .var _    => 1
  | .add u v  => max (degs.getD u 0) (degs.getD v 0)
  | .sub u v  => max (degs.getD u 0) (degs.getD v 0)
  | .smul _ u => degs.getD u 0
  | .mul u v  => degs.getD u 0 + degs.getD v 0

/-- Convert a pure `ArithGate R n` into a `LinArithGate R n`. -/
def ofArithGate {R : Type} {n : Nat} : ArithGate R n → LinArithGate R n
  | .const c => .const c
  | .var i   => .var i
  | .add u v => .add u v
  | .mul u v => .mul u v

/-- Convert an `IdealProofSystem.AlgGate R n` into a `LinArithGate R n`. -/
def ofAlgGate {R : Type} {n : Nat} : PNP.IdealProofSystem.AlgGate R n → LinArithGate R n
  | .const c => .const c
  | .var i   => .var i
  | .add u v => .add u v
  | .mul u v => .mul u v

/-- Convert a basic `LinArithGate R n` into an `ArithGate R n` (mapping unsupported `sub`/`smul`
to `const 0` safely). -/
def toArithGate {R : Type} [Zero R] {n : Nat} : LinArithGate R n → ArithGate R n
  | .const c  => .const c
  | .var i    => .var i
  | .add u v  => .add u v
  | .sub _ _  => .const 0
  | .smul _ _ => .const 0
  | .mul u v  => .mul u v

/-- `ofArithGate` always produces a basic gate. -/
@[simp] theorem isBasic_ofArithGate {R : Type} {n : Nat} (g : ArithGate R n) :
    (ofArithGate g).isBasic = true := by
  cases g <;> rfl

/-- `ofAlgGate` always produces a basic gate. -/
@[simp] theorem isBasic_ofAlgGate {R : Type} {n : Nat} (g : PNP.IdealProofSystem.AlgGate R n) :
    (ofAlgGate g).isBasic = true := by
  cases g <;> rfl

/-- `toArithGate` cancels `ofArithGate`. -/
@[simp] theorem toArithGate_ofArithGate {R : Type} [Zero R] {n : Nat} (g : ArithGate R n) :
    (ofArithGate g).toArithGate = g := by
  cases g <;> rfl

/-- `ofArithGate` cancels `toArithGate` on every basic gate. -/
theorem ofArithGate_toArithGate {R : Type} [Zero R] {n : Nat} {g : LinArithGate R n}
    (hg : g.isBasic = true) : ofArithGate g.toArithGate = g := by
  cases g <;> simp_all [isBasic, toArithGate, ofArithGate]

end LinArithGate

/-- Non-scalar multiplication count across a gate list. -/
def countMulGates {R : Type} {n : Nat} : List (LinArithGate R n) → Nat
  | []      => 0
  | g :: gs => g.mulWeight + countMulGates gs

/-- Non-scalar multiplication count distributes over list concatenation. -/
@[simp] theorem countMulGates_append {R : Type} {n : Nat}
    (gs₁ gs₂ : List (LinArithGate R n)) :
    countMulGates (gs₁ ++ gs₂) = countMulGates gs₁ + countMulGates gs₂ := by
  induction gs₁ with
  | nil => simp [countMulGates]
  | cons g gs ih => simp [countMulGates, ih, Nat.add_assoc]

/-- Non-scalar multiplication count is always bounded by gate-list length. -/
theorem countMulGates_le_length {R : Type} {n : Nat} :
    ∀ gs : List (LinArithGate R n), countMulGates gs ≤ gs.length
  | [] => Nat.zero_le _
  | g :: gs => by
      have hw : g.mulWeight ≤ 1 := by cases g <;> simp [LinArithGate.mulWeight]
      have ih := countMulGates_le_length gs
      simp only [countMulGates, List.length_cons]
      omega

/-- Sequential acyclicity check on a list of `LinArithGate`s starting at wire offset `idx`. -/
def linGatesValidFrom {R : Type} {n : Nat} : Nat → List (LinArithGate R n) → Bool
  | _, []      => true
  | idx, g :: gs => g.valid idx && linGatesValidFrom (idx + 1) gs

/-- Splitting `linGatesValidFrom` across list concatenation. -/
theorem linGatesValidFrom_append {R : Type} {n : Nat} :
    ∀ (gs₁ gs₂ : List (LinArithGate R n)) (idx : Nat),
      linGatesValidFrom idx (gs₁ ++ gs₂) =
        (linGatesValidFrom idx gs₁ && linGatesValidFrom (idx + gs₁.length) gs₂)
  | [], gs₂, idx => by simp [linGatesValidFrom]
  | g :: gs₁, gs₂, idx => by
      simp only [List.cons_append, linGatesValidFrom,
        linGatesValidFrom_append gs₁ gs₂ (idx + 1), List.length_cons, Bool.and_assoc]
      rw [show idx + 1 + gs₁.length = idx + (gs₁.length + 1) by omega]

/-- Lookup of an individual gate's validity inside a valid gate list. -/
theorem linGatesValidFrom_getElem {R : Type} {n : Nat} :
    ∀ {gs : List (LinArithGate R n)} {idx k : Nat},
      linGatesValidFrom idx gs = true → (hk : k < gs.length) →
      (gs[k]'hk).valid (idx + k) = true
  | [], _, k, _, hk => by simp at hk
  | g :: gs, idx, 0, hv, _ => by
      simp only [linGatesValidFrom, Bool.and_eq_true] at hv
      simpa using hv.1
  | g :: gs, idx, k + 1, hv, hk => by
      simp only [linGatesValidFrom, Bool.and_eq_true] at hv
      have hk' : k < gs.length := Nat.lt_of_succ_lt_succ hk
      have ih := linGatesValidFrom_getElem hv.2 hk'
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

/-- Sequential wire evaluation for a list of `LinArithGate`s. -/
def evalLinWires {R S : Type} [Ring S] {n : Nat}
    (φ : R → S) (x : Fin n → S) (gs : List (LinArithGate R n)) : List S :=
  gs.foldl (fun vals g => vals ++ [g.evalStep φ x vals]) []

/-- Sequential formal syntactic degree evaluation for a list of `LinArithGate`s. -/
def degLinWires {R : Type} {n : Nat} (gs : List (LinArithGate R n)) : List Nat :=
  gs.foldl (fun degs g => degs ++ [g.degStep degs]) []

private theorem foldl_snoc_length {α β : Type} (step : List β → α → β) :
    ∀ (gs : List α) (acc : List β),
      (gs.foldl (fun vs g => vs ++ [step vs g]) acc).length = acc.length + gs.length
  | [], acc => by simp
  | g :: gs, acc => by
      simp only [List.foldl_cons, foldl_snoc_length step gs (acc ++ [step acc g]),
        List.length_append, List.length_cons, List.length_nil]
      omega

private theorem foldl_snoc_prefix_ext {α β : Type} (step : List β → α → β) :
    ∀ (gs : List α) (acc : List β),
      ∃ ext : List β, gs.foldl (fun vs g => vs ++ [step vs g]) acc = acc ++ ext
  | [], acc => ⟨[], by simp⟩
  | g :: gs, acc => by
      obtain ⟨ext, hext⟩ := foldl_snoc_prefix_ext step gs (acc ++ [step acc g])
      exact ⟨step acc g :: ext, by simpa [List.append_assoc] using hext⟩

private theorem list_getD_append_left {α : Type} (xs ys : List α) (d : α) {u : Nat}
    (hu : u < xs.length) : (xs ++ ys).getD u d = xs.getD u d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hu]

private theorem list_getD_snoc_self {α : Type} (xs : List α) (v d : α) :
    (xs ++ [v]).getD xs.length d = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _)]
  simp

/-- `evalLinWires` produces one value per gate. -/
@[simp] theorem evalLinWires_length {R S : Type} [Ring S] {n : Nat}
    (φ : R → S) (x : Fin n → S) (gs : List (LinArithGate R n)) :
    (evalLinWires φ x gs).length = gs.length := by
  simpa [evalLinWires] using foldl_snoc_length (LinArithGate.evalStep φ x) gs []

/-- `degLinWires` produces one degree per gate. -/
@[simp] theorem degLinWires_length {R : Type} {n : Nat} (gs : List (LinArithGate R n)) :
    (degLinWires gs).length = gs.length := by
  simpa [degLinWires] using foldl_snoc_length LinArithGate.degStep gs []

/-- Appending gates preserves all earlier wire values in `evalLinWires`. -/
theorem evalLinWires_getD_append_left {R S : Type} [Ring S] {n : Nat}
    (φ : R → S) (x : Fin n → S) (gs₁ gs₂ : List (LinArithGate R n)) {u : Nat}
    (hu : u < gs₁.length) :
    (evalLinWires φ x (gs₁ ++ gs₂)).getD u 0 = (evalLinWires φ x gs₁).getD u 0 := by
  unfold evalLinWires
  rw [List.foldl_append]
  obtain ⟨ext, hext⟩ := foldl_snoc_prefix_ext (LinArithGate.evalStep φ x) gs₂
    (gs₁.foldl (fun vals g => vals ++ [g.evalStep φ x vals]) [])
  rw [hext, list_getD_append_left]
  rw [foldl_snoc_length, List.length_nil, Nat.zero_add]
  exact hu

/-- Evaluating wire `gs.length` after appending `g` to `gs` computes `g.evalStep` on `gs`. -/
theorem evalLinWires_getD_snoc_self {R S : Type} [Ring S] {n : Nat}
    (φ : R → S) (x : Fin n → S) (gs : List (LinArithGate R n)) (g : LinArithGate R n) :
    (evalLinWires φ x (gs ++ [g])).getD gs.length 0 =
      g.evalStep φ x (evalLinWires φ x gs) := by
  unfold evalLinWires
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hlen : (gs.foldl (fun vals h => vals ++ [h.evalStep φ x vals]) []).length = gs.length := by
    rw [foldl_snoc_length, List.length_nil, Nat.zero_add]
  rw [← hlen, list_getD_snoc_self]

/-- Single-gate evaluation identity for wire `k < gs.length`. -/
theorem evalLinWires_getD_eq_evalStep {R S : Type} [Ring S] {n : Nat}
    (φ : R → S) (x : Fin n → S) (gs : List (LinArithGate R n)) {k : Nat}
    (hk : k < gs.length) :
    (evalLinWires φ x gs).getD k 0 =
      (gs[k]'hk).evalStep φ x (evalLinWires φ x (gs.take k)) := by
  have htake : gs.take (k + 1) = gs.take k ++ [gs[k]'hk] :=
    List.take_succ_eq_append_getElem hk
  have hsplit : gs = (gs.take k ++ [gs[k]'hk]) ++ gs.drop (k + 1) := by
    conv_lhs => rw [← List.take_append_drop (k + 1) gs, htake]
  have hk_take : (gs.take k).length = k := List.length_take_of_le (Nat.le_of_lt hk)
  have hlt_pref : k < (gs.take k ++ [gs[k]'hk]).length := by
    rw [List.length_append, List.length_singleton, hk_take]; omega
  conv_lhs => rw [hsplit]
  rw [evalLinWires_getD_append_left φ x (gs.take k ++ [gs[k]'hk]) _ hlt_pref]
  have hsnoc := evalLinWires_getD_snoc_self φ x (gs.take k) (gs[k]'hk)
  rw [hk_take] at hsnoc
  exact hsnoc

private theorem evalLinWires_hom {R S T : Type} [Ring S] [Ring T] {n : Nat}
    (ψ : S →+* T) (φ : R → S) (x : Fin n → S) (gs : List (LinArithGate R n)) :
    (evalLinWires φ x gs).map ψ = evalLinWires (ψ ∘ φ) (ψ ∘ x) gs := by
  unfold evalLinWires
  suffices h : ∀ (gs : List (LinArithGate R n)) (acc : List S),
      (gs.foldl (fun vals g => vals ++ [g.evalStep φ x vals]) acc).map ψ =
        gs.foldl (fun vals g => vals ++ [g.evalStep (ψ ∘ φ) (ψ ∘ x) vals]) (acc.map ψ) by
    simpa using h gs []
  intro gs
  induction gs with
  | nil => intro _; rfl
  | cons g gs ih =>
      intro acc
      have hget : ∀ u : Nat, ψ (acc.getD u 0) = (acc.map ψ).getD u 0 := fun u => by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases acc[u]? <;> simp
      have hstep : ψ (g.evalStep φ x acc) = g.evalStep (ψ ∘ φ) (ψ ∘ x) (acc.map ψ) := by
        cases g with
        | const _  => rfl
        | var _    => rfl
        | add u v  => simp only [LinArithGate.evalStep, map_add]; rw [hget u, hget v]
        | sub u v  => simp only [LinArithGate.evalStep, map_sub]; rw [hget u, hget v]
        | smul _ u => simp only [LinArithGate.evalStep, map_mul]; rw [hget u]; rfl
        | mul u v  => simp only [LinArithGate.evalStep, map_mul]; rw [hget u, hget v]
      simp only [List.foldl_cons, ih, List.map_append, List.map_singleton, hstep]

/-- Single-output division-free linear-operation straight-line circuit over `R` in `n` variables. -/
structure LinArithDAG (R : Type) (n : Nat) where
  gates  : List (LinArithGate R n)
  output : Nat
  deriving DecidableEq

namespace LinArithDAG

/-- Well-formedness check: every gate reads only strictly earlier wires and `output < gates.length`. -/
def WellFormed {R : Type} {n : Nat} (C : LinArithDAG R n) : Bool :=
  linGatesValidFrom 0 C.gates && decide (C.output < C.gates.length)

/-- Total gate count `L` of `C`. -/
def size {R : Type} {n : Nat} (C : LinArithDAG R n) : Nat :=
  C.gates.length

/-- Non-scalar multiplication complexity `L_*` of `C` (counting only `.mul` gates). -/
def multCost {R : Type} {n : Nat} (C : LinArithDAG R n) : Nat :=
  countMulGates C.gates

/-- Non-scalar multiplication cost is always at most total gate size. -/
theorem multCost_le_size {R : Type} {n : Nat} (C : LinArithDAG R n) : C.multCost ≤ C.size :=
  countMulGates_le_length C.gates

/-- Every well-formed `LinArithDAG` has at least one gate (`1 ≤ C.size`). -/
theorem one_le_size_of_wellFormed {R : Type} {n : Nat} {C : LinArithDAG R n}
    (hWF : C.WellFormed = true) : 1 ≤ C.size := by
  simp only [WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) hWF.2

/-- Predicate stating that `C` uses only basic gates (`const`, `var`, `add`, `mul`). -/
def HasNoSubSmul {R : Type} {n : Nat} (C : LinArithDAG R n) : Bool :=
  C.gates.all LinArithGate.isBasic

/-- Formal syntactic degree of the output wire of `C`. -/
def degree {R : Type} {n : Nat} (C : LinArithDAG R n) : Nat :=
  (degLinWires C.gates).getD C.output 0

/-- Evaluate `C` in any ring `S` via a ring homomorphism `φ : R →+* S`. -/
def evalRing {R S : Type} [Ring R] [Ring S] {n : Nat}
    (C : LinArithDAG R n) (φ : R →+* S) (x : Fin n → S) : S :=
  (evalLinWires φ x C.gates).getD C.output 0

/-- Semantic evaluation of `C` at point `x : Fin n → R`. -/
def eval {R : Type} [Ring R] {n : Nat} (C : LinArithDAG R n) (x : Fin n → R) : R :=
  C.evalRing (RingHom.id R) x

/-- Formal multivariate polynomial in `MvPolynomial (Fin n) R` computed by `C`. -/
noncomputable def toMvPoly {R : Type} [CommRing R] {n : Nat}
    (C : LinArithDAG R n) : MvPolynomial (Fin n) R :=
  C.evalRing MvPolynomial.C MvPolynomial.X

/-- Ring-homomorphism naturality of `LinArithDAG.evalRing`. -/
theorem map_evalRing {R S T : Type} [Ring R] [Ring S] [Ring T] {n : Nat}
    (C : LinArithDAG R n) (ψ : S →+* T) (φ : R →+* S) (x : Fin n → S) :
    ψ (C.evalRing φ x) = C.evalRing (ψ.comp φ) (ψ ∘ x) := by
  unfold evalRing
  rw [RingHom.coe_comp, ← evalLinWires_hom ψ φ x C.gates]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  let ws := evalLinWires φ x C.gates
  cases ws[C.output]? <;> simp

/-- Pointwise evaluation of `C.toMvPoly` agrees with `C.eval`. -/
@[simp] theorem eval_toMvPoly {R : Type} [CommRing R] {n : Nat}
    (C : LinArithDAG R n) (x : Fin n → R) :
    MvPolynomial.eval x C.toMvPoly = C.eval x := by
  have h := map_evalRing C (MvPolynomial.eval x) MvPolynomial.C MvPolynomial.X
  have hcomp : (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id R := by
    ext c; simp
  have hx : (MvPolynomial.eval x ∘ MvPolynomial.X) = x := by
    funext i; simp
  simpa [toMvPoly, eval, hcomp, hx] using h

/-- Embed an `ArithDAG R n` into `LinArithDAG R n` with identical gate count and semantics. -/
def ofArithDAG {R : Type} {n : Nat} (C : ArithDAG R n) : LinArithDAG R n where
  gates  := C.gates.map LinArithGate.ofArithGate
  output := C.output

/-- Size is preserved identically by `ofArithDAG`. -/
@[simp] theorem ofArithDAG_size {R : Type} {n : Nat} (C : ArithDAG R n) :
    (ofArithDAG C).size = C.size := by
  simp [size, ofArithDAG, ArithDAG.size]

/-- `ofArithDAG C` never introduces `sub` or `smul` gates. -/
theorem ofArithDAG_hasNoSubSmul {R : Type} {n : Nat} (C : ArithDAG R n) :
    (ofArithDAG C).HasNoSubSmul = true := by
  simp [HasNoSubSmul, ofArithDAG, List.all_map]

private theorem linGatesValidFrom_map_ofArithGate {R : Type} {n : Nat} :
    ∀ (idx : Nat) (gs : List (ArithGate R n)),
      linGatesValidFrom idx (gs.map LinArithGate.ofArithGate) = ArithDAG.gatesValidFrom idx gs
  | _, [] => rfl
  | idx, g :: gs => by
      have hv : (LinArithGate.ofArithGate g).valid idx = g.valid idx := by
        cases g <;> rfl
      simp [linGatesValidFrom, ArithDAG.gatesValidFrom, hv, linGatesValidFrom_map_ofArithGate]

/-- `ofArithDAG` preserves well-formedness iff `C.WellFormed`. -/
theorem ofArithDAG_wellFormed {R : Type} {n : Nat} (C : ArithDAG R n) :
    (ofArithDAG C).WellFormed = true ↔ C.WellFormed := by
  simp [WellFormed, ArithDAG.WellFormed, ofArithDAG, linGatesValidFrom_map_ofArithGate]

private theorem evalLinWires_map_ofArithGate {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (φ : R →+* S) (x : Fin n → S) (gs : List (ArithGate R n)) :
    evalLinWires φ x (gs.map LinArithGate.ofArithGate) = ArithDAG.evalWires φ x gs := by
  unfold evalLinWires ArithDAG.evalWires
  suffices h : ∀ (gs : List (ArithGate R n)) (acc : List S),
      (gs.map LinArithGate.ofArithGate).foldl (fun vals g => vals ++ [g.evalStep φ x vals]) acc =
        gs.foldl (fun vals g => vals ++ [g.evalStep φ x vals]) acc by
    exact h gs []
  intro gs
  induction gs with
  | nil => intro _; rfl
  | cons g gs ih =>
      intro acc
      have hg : (LinArithGate.ofArithGate g).evalStep φ x acc = g.evalStep φ x acc := by
        cases g <;> rfl
      simp only [List.map_cons, List.foldl_cons, hg, ih]

/-- `ofArithDAG` preserves `toMvPoly` identically over every `[CommRing R]`. -/
theorem ofArithDAG_toMvPoly {R : Type} [CommRing R] {n : Nat} (C : ArithDAG R n) :
    (ofArithDAG C).toMvPoly = C.toMvPoly := by
  simp [toMvPoly, evalRing, ArithDAG.toMvPoly, ArithDAG.evalRing, ofArithDAG,
    evalLinWires_map_ofArithGate]

/-- Embed an `IdealProofSystem.AlgCircuit R n` into `LinArithDAG R n`. -/
def ofAlgCircuit {R : Type} {n : Nat} (C : PNP.IdealProofSystem.AlgCircuit R n) :
    LinArithDAG R n where
  gates  := C.gates.map LinArithGate.ofAlgGate
  output := C.out

/-- Gate count of `ofAlgCircuit C` equals `C.numGates`. -/
@[simp] theorem ofAlgCircuit_size {R : Type} {n : Nat}
    (C : PNP.IdealProofSystem.AlgCircuit R n) :
    (ofAlgCircuit C).size = C.numGates := by
  simp [size, ofAlgCircuit, PNP.IdealProofSystem.AlgCircuit.numGates]

private theorem linGatesValidFrom_map_ofAlgGate {R : Type} {n : Nat} :
    ∀ (idx : Nat) (gs : List (PNP.IdealProofSystem.AlgGate R n)),
      linGatesValidFrom idx (gs.map LinArithGate.ofAlgGate) =
        PNP.IdealProofSystem.algGatesValid idx gs
  | _, [] => rfl
  | idx, g :: gs => by
      have hv : (LinArithGate.ofAlgGate g).valid idx = g.valid idx := by
        cases g <;> rfl
      simp [linGatesValidFrom, PNP.IdealProofSystem.algGatesValid, hv,
        linGatesValidFrom_map_ofAlgGate]

/-- `ofAlgCircuit` preserves well-formedness identically. -/
theorem ofAlgCircuit_wellFormed {R : Type} {n : Nat}
    (C : PNP.IdealProofSystem.AlgCircuit R n) :
    (ofAlgCircuit C).WellFormed = C.WellFormed := by
  simp [WellFormed, PNP.IdealProofSystem.AlgCircuit.WellFormed, ofAlgCircuit,
    linGatesValidFrom_map_ofAlgGate]

private theorem evalLinWires_map_ofAlgGate {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (x : Fin n → S) (gs : List (PNP.IdealProofSystem.AlgGate R n)) :
    evalLinWires ι x (gs.map LinArithGate.ofAlgGate) =
      PNP.IdealProofSystem.evalAlgGates ι x [] gs := by
  unfold evalLinWires
  suffices h : ∀ (gs : List (PNP.IdealProofSystem.AlgGate R n)) (acc : List S),
      (gs.map LinArithGate.ofAlgGate).foldl (fun vals g => vals ++ [g.evalStep ι x vals]) acc =
        PNP.IdealProofSystem.evalAlgGates ι x acc gs by
    exact h gs []
  intro gs
  induction gs with
  | nil => intro _; rfl
  | cons g gs ih =>
      intro acc
      have hg : (LinArithGate.ofAlgGate g).evalStep ι x acc =
          PNP.IdealProofSystem.evalAlgGate ι x acc g := by
        cases g <;> rfl
      simp only [List.map_cons, List.foldl_cons, PNP.IdealProofSystem.evalAlgGates, hg, ih]

/-- `ofAlgCircuit` preserves `evalHom` identically over all `R`-algebras. -/
theorem ofAlgCircuit_evalRing {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (C : PNP.IdealProofSystem.AlgCircuit R n) (x : Fin n → S) :
    (ofAlgCircuit C).evalRing ι x = C.evalHom ι x := by
  simp [evalRing, PNP.IdealProofSystem.AlgCircuit.evalHom, ofAlgCircuit,
    evalLinWires_map_ofAlgGate]

/-- `ofAlgCircuit` preserves `toMvPoly` identically. -/
theorem ofAlgCircuit_toMvPoly {R : Type} [CommRing R] {n : Nat}
    (C : PNP.IdealProofSystem.AlgCircuit R n) :
    (ofAlgCircuit C).toMvPoly = C.toMvPoly :=
  ofAlgCircuit_evalRing MvPolynomial.C C MvPolynomial.X

end LinArithDAG

/-- Multi-output straight-line linear-operation arithmetic circuit computing `m` outputs over `R`
in `n` variables, sharing a single topological gate array. -/
structure MultiOutLinArithDAG (R : Type) (n m : Nat) where
  gates   : List (LinArithGate R n)
  outputs : Fin m → Nat

namespace MultiOutLinArithDAG

/-- Well-formedness check for a multi-output DAG: acyclic gates and every output wire `< gates.length`. -/
def WellFormed {R : Type} {n m : Nat} (C : MultiOutLinArithDAG R n m) : Bool :=
  linGatesValidFrom 0 C.gates &&
    (List.finRange m).all fun i => decide (C.outputs i < C.gates.length)

/-- Total gate count `L` of `C`. -/
def size {R : Type} {n m : Nat} (C : MultiOutLinArithDAG R n m) : Nat :=
  C.gates.length

/-- Non-scalar multiplication cost `L_*` of `C` (number of `.mul` gates). -/
def multCost {R : Type} {n m : Nat} (C : MultiOutLinArithDAG R n m) : Nat :=
  countMulGates C.gates

/-- Non-scalar multiplication cost is always at most total gate size. -/
theorem multCost_le_size {R : Type} {n m : Nat} (C : MultiOutLinArithDAG R n m) :
    C.multCost ≤ C.size :=
  countMulGates_le_length C.gates

/-- Predicate checking whether every gate in `C` is basic (`const`, `var`, `add`, `mul`). -/
def HasNoSubSmul {R : Type} {n m : Nat} (C : MultiOutLinArithDAG R n m) : Bool :=
  C.gates.all LinArithGate.isBasic

/-- Evaluate all `m` outputs of `C` in an `R`-algebra `S` via `φ : R →+* S`. -/
def evalRingVec {R S : Type} [Ring R] [Ring S] {n m : Nat}
    (C : MultiOutLinArithDAG R n m) (φ : R →+* S) (x : Fin n → S) : Fin m → S :=
  let ws := evalLinWires φ x C.gates
  fun j => ws.getD (C.outputs j) 0

/-- Pointwise evaluation of all `m` outputs of `C` at `x : Fin n → R`. -/
def evalVec {R : Type} [Ring R] {n m : Nat}
    (C : MultiOutLinArithDAG R n m) (x : Fin n → R) : Fin m → R :=
  C.evalRingVec (RingHom.id R) x

/-- Vector of formal multivariate polynomials in `MvPolynomial (Fin n) R` computed by `C`. -/
noncomputable def toMvPolyVec {R : Type} [CommRing R] {n m : Nat}
    (C : MultiOutLinArithDAG R n m) : Fin m → MvPolynomial (Fin n) R :=
  C.evalRingVec MvPolynomial.C MvPolynomial.X

/-- Ring-homomorphism naturality for each output wire of `MultiOutLinArithDAG`. -/
theorem map_evalRingVec {R S T : Type} [Ring R] [Ring S] [Ring T] {n m : Nat}
    (C : MultiOutLinArithDAG R n m) (ψ : S →+* T) (φ : R →+* S) (x : Fin n → S)
    (j : Fin m) :
    ψ (C.evalRingVec φ x j) = C.evalRingVec (ψ.comp φ) (ψ ∘ x) j := by
  unfold evalRingVec
  rw [RingHom.coe_comp, ← evalLinWires_hom ψ φ x C.gates]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  let ws := evalLinWires φ x C.gates
  cases ws[C.outputs j]? <;> simp

/-- Pointwise evaluation of `C.toMvPolyVec j` agrees with `C.evalVec x j`. -/
@[simp] theorem eval_toMvPolyVec {R : Type} [CommRing R] {n m : Nat}
    (C : MultiOutLinArithDAG R n m) (x : Fin n → R) (j : Fin m) :
    MvPolynomial.eval x (C.toMvPolyVec j) = C.evalVec x j := by
  have h := map_evalRingVec C (MvPolynomial.eval x) MvPolynomial.C MvPolynomial.X j
  have hcomp : (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id R := by
    ext c; simp
  have hx : (MvPolynomial.eval x ∘ MvPolynomial.X) = x := by
    funext i; simp
  simpa [toMvPolyVec, evalVec, hcomp, hx] using h

end MultiOutLinArithDAG

/-- Multi-output pure `ArithGate` straight-line DAG circuit over `R` in `n` variables. -/
structure MultiOutArithDAG (R : Type) (n m : Nat) where
  gates   : List (ArithGate R n)
  outputs : Fin m → Nat

namespace MultiOutArithDAG

/-- Well-formedness of a multi-output pure `ArithGate` DAG. -/
def WellFormed {R : Type} {n m : Nat} (C : MultiOutArithDAG R n m) : Prop :=
  ArithDAG.gatesValidFrom 0 C.gates = true ∧ ∀ j : Fin m, C.outputs j < C.gates.length

/-- Gate count of `C`. -/
def size {R : Type} {n m : Nat} (C : MultiOutArithDAG R n m) : Nat :=
  C.gates.length

/-- Non-scalar multiplication count of `C`. -/
def multCost {R : Type} {n m : Nat} (C : MultiOutArithDAG R n m) : Nat :=
  countMulGates (C.gates.map LinArithGate.ofArithGate)

/-- Formal multivariate polynomial vector computed by `C`. -/
noncomputable def toMvPolyVec {R : Type} [CommRing R] {n m : Nat}
    (C : MultiOutArithDAG R n m) : Fin m → MvPolynomial (Fin n) R :=
  fun j => (ArithDAG.evalWires (R := MvPolynomial (Fin n) R) MvPolynomial.C MvPolynomial.X
    C.gates).getD (C.outputs j) 0

/-- Extract a `MultiOutArithDAG` from a basic `MultiOutLinArithDAG` (`HasNoSubSmul = true`). -/
def ofMultiOutLin {R : Type} [Zero R] {n m : Nat}
    (C : MultiOutLinArithDAG R n m) : MultiOutArithDAG R n m where
  gates   := C.gates.map LinArithGate.toArithGate
  outputs := C.outputs

private theorem gatesValidFrom_map_toArithGate {R : Type} [Zero R] {n : Nat} :
    ∀ (idx : Nat) (gs : List (LinArithGate R n)),
      gs.all LinArithGate.isBasic = true →
      ArithDAG.gatesValidFrom idx (gs.map LinArithGate.toArithGate) = linGatesValidFrom idx gs
  | _, [], _ => rfl
  | idx, g :: gs, hbasic => by
      simp only [List.all_cons, Bool.and_eq_true] at hbasic
      have hv : g.toArithGate.valid idx = g.valid idx := by
        cases g <;> simp_all [LinArithGate.isBasic, LinArithGate.toArithGate,
          ArithGate.valid, LinArithGate.valid]
      simp [List.map_cons, ArithDAG.gatesValidFrom, linGatesValidFrom, hv,
        gatesValidFrom_map_toArithGate (idx + 1) gs hbasic.2]

private theorem map_ofArithGate_toArithGate {R : Type} [Zero R] {n : Nat} :
    ∀ (gs : List (LinArithGate R n)),
      gs.all LinArithGate.isBasic = true →
      (gs.map LinArithGate.toArithGate).map LinArithGate.ofArithGate = gs
  | [], _ => rfl
  | g :: gs, hb => by
      simp only [List.all_cons, Bool.and_eq_true] at hb
      simp [LinArithGate.ofArithGate_toArithGate hb.1, map_ofArithGate_toArithGate gs hb.2]

/-- Specification of `MultiOutArithDAG.ofMultiOutLin` when `C.HasNoSubSmul = true`: exact
preservation of `WellFormed`, `size`, `multCost`, and `toMvPolyVec`. -/
theorem ofMultiOutLin_spec {R : Type} [CommRing R] {n m : Nat}
    {C : MultiOutLinArithDAG R n m} (hWF : C.WellFormed = true)
    (hbasic : C.HasNoSubSmul = true) :
    (ofMultiOutLin C).WellFormed ∧
    (ofMultiOutLin C).size = C.size ∧
    (ofMultiOutLin C).multCost = C.multCost ∧
    (ofMultiOutLin C).toMvPolyVec = C.toMvPolyVec := by
  have hWF' := hWF
  simp only [MultiOutLinArithDAG.WellFormed, Bool.and_eq_true, List.all_eq_true,
    List.mem_finRange, decide_eq_true_eq, true_implies] at hWF'
  have hmap := map_ofArithGate_toArithGate C.gates hbasic
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · dsimp only [ofMultiOutLin]
    rw [gatesValidFrom_map_toArithGate 0 C.gates hbasic]
    exact hWF'.1
  · intro j; simpa [ofMultiOutLin] using hWF'.2 j
  · simp [size, ofMultiOutLin, MultiOutLinArithDAG.size]
  · simp [multCost, ofMultiOutLin, MultiOutLinArithDAG.multCost, hmap]
  · funext j
    simp only [toMvPolyVec, MultiOutArithDAG.ofMultiOutLin, MultiOutLinArithDAG.toMvPolyVec,
      MultiOutLinArithDAG.evalRingVec]
    rw [← LinArithDAG.evalLinWires_map_ofArithGate (R := R) MvPolynomial.C MvPolynomial.X, hmap]

end MultiOutArithDAG

/-! ## Section 2: Constructive Reverse-Mode Automatic Differentiation Compiler (`gradCircuit`) -/

/-- Internal compiler state during the reverse pass of Baur–Strassen differentiation. -/
structure GradState (R : Type) (n : Nat) where
  gates    : List (LinArithGate R n)
  zeroWire : Nat
  oneWire  : Nat
  adjWires : List (Option Nat)
  inWires  : List (Option Nat)

private def setOptList : List (Option Nat) → Nat → Option Nat → List (Option Nat)
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, k + 1, v => x :: setOptList xs k v

private theorem setOptList_length (xs : List (Option Nat)) (k : Nat) (v : Option Nat) :
    (setOptList xs k v).length = xs.length := by
  induction xs generalizing k with
  | nil => rfl
  | cons _ _ ih => cases k <;> simp [setOptList, ih]

private theorem setOptList_getD_self (xs : List (Option Nat)) (k : Nat) (hk : k < xs.length)
    (v : Option Nat) : (setOptList xs k v).getD k none = v := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
      cases k with
      | zero => rfl
      | succ k =>
          have hk' : k < xs.length := Nat.lt_of_succ_lt_succ hk
          exact ih k hk'

private theorem setOptList_getD_ne (xs : List (Option Nat)) (k j : Nat) (hne : j ≠ k)
    (v : Option Nat) : (setOptList xs k v).getD j none = xs.getD j none := by
  induction xs generalizing k j with
  | nil => rfl
  | cons x xs ih =>
      cases k with
      | zero =>
          cases j with
          | zero => exact absurd rfl hne
          | succ j => rfl
      | succ k =>
          cases j with
          | zero => rfl
          | succ j => exact ih k j (fun h => hne (congrArg Nat.succ h))

private noncomputable def evalOptWire {R : Type} [CommRing R] {n : Nat}
    (ws : List (MvPolynomial (Fin n) R)) : Option Nat → MvPolynomial (Fin n) R
  | none   => 0
  | some w => ws.getD w 0

private def addAdjWire {R : Type} {n : Nat}
    (gs : List (LinArithGate R n)) (acc : Option Nat) (w : Nat) :
    List (LinArithGate R n) × Nat :=
  match acc with
  | none   => (gs, w)
  | some a => (gs ++ [.add a w], gs.length)

private def subAdjWire {R : Type} [One R] [Neg R] {n : Nat}
    (gs : List (LinArithGate R n)) (acc : Option Nat) (w : Nat) :
    List (LinArithGate R n) × Nat :=
  match acc with
  | none   => (gs ++ [.smul (-1 : R) w], gs.length)
  | some a => (gs ++ [.sub a w], gs.length)

/-- Gate-level adjoint update given active adjoint wire `ak` and forward gate `g`. -/
def gradRevGate {R : Type} [One R] [Neg R] {n : Nat}
    (st : GradState R n) (ak : Nat) : LinArithGate R n → GradState R n
  | .const _ => st
  | .var i =>
      let (gs', w') := addAdjWire st.gates (st.inWires.getD i.val none) ak
      { st with gates := gs', inWires := setOptList st.inWires i.val (some w') }
  | .add u v =>
      let (gs1, wu) := addAdjWire st.gates (st.adjWires.getD u none) ak
      let adj1 := setOptList st.adjWires u (some wu)
      let (gs2, wv) := addAdjWire gs1 (adj1.getD v none) ak
      { st with gates := gs2, adjWires := setOptList adj1 v (some wv) }
  | .sub u v =>
      let (gs1, wu) := addAdjWire st.gates (st.adjWires.getD u none) ak
      let adj1 := setOptList st.adjWires u (some wu)
      let (gs2, wv) := subAdjWire gs1 (adj1.getD v none) ak
      { st with gates := gs2, adjWires := setOptList adj1 v (some wv) }
  | .smul c u =>
      let p := st.gates.length
      let gs1 := st.gates ++ [.smul c ak]
      let (gs2, wu) := addAdjWire gs1 (st.adjWires.getD u none) p
      { st with gates := gs2, adjWires := setOptList st.adjWires u (some wu) }
  | .mul u v =>
      let t1 := st.gates.length
      let gs1 := st.gates ++ [.mul ak v]
      let (gs2, wu) := addAdjWire gs1 (st.adjWires.getD u none) t1
      let adj1 := setOptList st.adjWires u (some wu)
      let t2 := gs2.length
      let gs3 := gs2 ++ [.mul ak u]
      let (gs4, wv) := addAdjWire gs3 (adj1.getD v none) t2
      { st with gates := gs4, adjWires := setOptList adj1 v (some wv) }

/-- Reverse-pass compilation step for forward gate `t` (`fgates[t]`), updating the adjoints
of its child wires (or accumulating into `inWires` at `.var` gates). -/
def gradRevStep {R : Type} [One R] [Neg R] {n : Nat}
    (fgates : List (LinArithGate R n)) (t : Nat) (st : GradState R n) : GradState R n :=
  match st.adjWires.getD t none with
  | none    => st
  | some ak =>
      match fgates[t]? with
      | none   => st
      | some g => gradRevGate st ak g

/-- Reverse-mode traversal across forward gates `t - 1` down to `0`. -/
def gradRevLoop {R : Type} [One R] [Neg R] {n : Nat}
    (fgates : List (LinArithGate R n)) : Nat → GradState R n → GradState R n
  | 0, st     => st
  | t + 1, st => gradRevLoop fgates t (gradRevStep fgates t st)

/-- Initial reverse-mode state after copying forward gates and emitting a single shared `.const 0`
and `.const 1` wire. -/
def gradInitState {R : Type} [Zero R] [One R] {n : Nat} (C : LinArithDAG R n) : GradState R n :=
  let zeroW := C.gates.length
  let oneW := C.gates.length + 1
  let adj0 := setOptList (List.replicate C.gates.length none) C.output (some oneW)
  { gates    := C.gates ++ [.const 0, .const 1]
    zeroWire := zeroW
    oneWire  := oneW
    adjWires := adj0
    inWires  := List.replicate n none }

/-- Constructive Baur–Strassen reverse-mode gradient DAG compiler: given a single-output
`C : LinArithDAG R n` computing `f`, produces an `(n + 1)`-output `MultiOutLinArithDAG R n (n + 1)`
computing `(f, ∂f/∂x_0, ..., ∂f/∂x_{n-1})`. Completely computable and `Classical.choice`-free. -/
def gradCircuit {R : Type} [Zero R] [One R] [Neg R] {n : Nat}
    (C : LinArithDAG R n) : MultiOutLinArithDAG R n (n + 1) :=
  let st := gradRevLoop C.gates C.gates.length (gradInitState C)
  { gates   := st.gates
    outputs := fun j =>
      if j.val = 0 then
        C.output
      else
        (st.inWires.getD (j.val - 1) none).getD st.zeroWire }

/-! ### Part 2A: Structural, Validity, Gate-Count, and Multiplication-Cost Invariants -/

private structure GradStateInv {R : Type} {n : Nat}
    (C : LinArithDAG R n) (t : Nat) (st : GradState R n) : Prop where
  pref_ext   : ∃ ext : List (LinArithGate R n), st.gates = C.gates ++ ext
  valid      : linGatesValidFrom 0 st.gates = true
  zero_lt    : st.zeroWire < st.gates.length
  one_lt     : st.oneWire < st.gates.length
  adj_len    : st.adjWires.length = C.gates.length
  in_len     : st.inWires.length = n
  adj_bnd    : ∀ k w, st.adjWires.getD k none = some w → w < st.gates.length
  in_bnd     : ∀ i w, st.inWires.getD i none = some w → w < st.gates.length
  basic_pres : C.HasNoSubSmul = true → st.gates.all LinArithGate.isBasic = true

private theorem all_isBasic_append {R : Type} {n : Nat}
    (gs₁ gs₂ : List (LinArithGate R n)) :
    (gs₁ ++ gs₂).all LinArithGate.isBasic =
      (gs₁.all LinArithGate.isBasic && gs₂.all LinArithGate.isBasic) :=
  List.all_append

private theorem gradInitState_inv {R : Type} [Zero R] [One R] {n : Nat}
    {C : LinArithDAG R n} (hWF : C.WellFormed = true) :
    GradStateInv C C.gates.length (gradInitState C) := by
  have hWF' := hWF
  simp only [LinArithDAG.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF'
  dsimp only [gradInitState]
  refine ⟨⟨[.const 0, .const 1], rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [linGatesValidFrom_append]
    simp [hWF'.1, linGatesValidFrom, LinArithGate.valid]
  · simp
  · simp
  · simp [setOptList_length]
  · simp
  · intro k w hkw
    by_cases hk : k < C.gates.length
    · by_cases hkc : k = C.output
      · subst hkc
        rw [setOptList_getD_self _ _ (by simpa using hWF'.2)] at hkw
        injection hkw with hw; subst hw; simp
      · rw [setOptList_getD_ne _ _ _ hkc] at hkw
        have hrep : (List.replicate C.gates.length (none : Option Nat)).getD k none = none := by
          simp [List.getD_eq_getElem?_getD, hk]
        rw [hrep] at hkw; cases hkw
    · let adj0 := setOptList (List.replicate C.gates.length (none : Option Nat))
        C.output (some (C.gates.length + 1))
      have hlen : adj0.length ≤ k := by
        dsimp only [adj0]
        rw [setOptList_length, List.length_replicate]; omega
      have hn : adj0[k]? = none := List.getElem?_eq_none hlen
      change adj0.getD k none = some w at hkw
      simp [List.getD_eq_getElem?_getD, hn] at hkw
  · intro i w hiw
    by_cases hi : i < n
    · have hrep : (List.replicate n (none : Option Nat)).getD i none = none := by
        simp [List.getD_eq_getElem?_getD, hi]
      rw [hrep] at hiw; cases hiw
    · have hlen : (List.replicate n (none : Option Nat)).length ≤ i := by
        rw [List.length_replicate]; omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen] at hiw
  · intro hb
    simp only [LinArithDAG.HasNoSubSmul, List.all_eq_true] at hb
    rw [all_isBasic_append]
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨fun x hx => ?_, ?_⟩
    · have hbx := hb x hx
      cases x <;> exact hbx
    · rintro x (rfl | rfl) <;> rfl

private theorem addAdjWire_spec {R : Type} {n : Nat}
    (gs : List (LinArithGate R n)) (hv : linGatesValidFrom 0 gs = true)
    (acc : Option Nat) (hacc : ∀ a, acc = some a → a < gs.length)
    (w : Nat) (hw : w < gs.length) :
    let res := addAdjWire gs acc w
    (∃ ext, res.1 = gs ++ ext ∧ ext.length ≤ 1 ∧ countMulGates ext = 0 ∧
      ext.all LinArithGate.isBasic = true) ∧
    linGatesValidFrom 0 res.1 = true ∧
    res.2 < res.1.length := by
  cases acc with
  | none =>
      refine ⟨⟨[], by simp [addAdjWire], by simp, rfl, rfl⟩, hv, hw⟩
  | some a =>
      have ha : a < gs.length := hacc a rfl
      refine ⟨⟨[.add a w], rfl, by simp, rfl, rfl⟩, ?_, ?_⟩
      · simp only [addAdjWire]
        rw [linGatesValidFrom_append]
        simp [hv, linGatesValidFrom, LinArithGate.valid, ha, hw]
      · simp [addAdjWire]

private theorem subAdjWire_spec {R : Type} [One R] [Neg R] {n : Nat}
    (gs : List (LinArithGate R n)) (hv : linGatesValidFrom 0 gs = true)
    (acc : Option Nat) (hacc : ∀ a, acc = some a → a < gs.length)
    (w : Nat) (hw : w < gs.length) :
    let res := subAdjWire gs acc w
    (∃ ext, res.1 = gs ++ ext ∧ ext.length ≤ 1 ∧ countMulGates ext = 0) ∧
    linGatesValidFrom 0 res.1 = true ∧
    res.2 < res.1.length := by
  cases acc with
  | none =>
      refine ⟨⟨[.smul (-1 : R) w], rfl, by simp, rfl⟩, ?_, ?_⟩
      · simp only [subAdjWire]
        rw [linGatesValidFrom_append]
        simp [hv, linGatesValidFrom, LinArithGate.valid, hw]
      · simp [subAdjWire]
  | some a =>
      have ha : a < gs.length := hacc a rfl
      refine ⟨⟨[.sub a w], rfl, by simp, rfl⟩, ?_, ?_⟩
      · simp only [subAdjWire]
        rw [linGatesValidFrom_append]
        simp [hv, linGatesValidFrom, LinArithGate.valid, ha, hw]
      · simp [subAdjWire]

private theorem pref_ext_len {R : Type} {n : Nat} {C : LinArithDAG R n}
    {gs : List (LinArithGate R n)} (h : ∃ ext, gs = C.gates ++ ext) :
    C.gates.length ≤ gs.length := by
  obtain ⟨ext, rfl⟩ := h
  simp

private theorem gradRevGate_inv_and_cost {R : Type} [One R] [Neg R] {n : Nat}
    {C : LinArithDAG R n} (hWF : C.WellFormed = true)
    {t : Nat} (ht : t < C.gates.length) {st : GradState R n}
    (hinv : GradStateInv C (t + 1) st)
    (ak : Nat) (hak : ak < st.gates.length)
    (g : LinArithGate R n) (hg_eq : g = C.gates[t]'ht) :
    let st' := gradRevGate st ak g
    GradStateInv C t st' ∧
    (∃ ext : List (LinArithGate R n),
      st'.gates = st.gates ++ ext ∧
      ext.length ≤ (if t = 0 then 1 else 4) ∧
      countMulGates ext ≤ 2 * g.mulWeight) := by
  have hWF' := hWF
  simp only [LinArithDAG.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF'
  have hgt_valid := linGatesValidFrom_getElem hWF'.1 ht
  rw [← hg_eq] at hgt_valid
  have hc_le : C.gates.length ≤ st.gates.length := pref_ext_len hinv.pref_ext
  cases g with
  | const c =>
      refine ⟨⟨hinv.pref_ext, hinv.valid, hinv.zero_lt, hinv.one_lt, hinv.adj_len,
          hinv.in_len, hinv.adj_bnd, hinv.in_bnd, hinv.basic_pres⟩,
        ⟨[], by simp [gradRevGate], Nat.zero_le _, Nat.zero_le _⟩⟩
  | var i =>
      have hsp := addAdjWire_spec st.gates hinv.valid (st.inWires.getD i.val none)
        (fun a ha => hinv.in_bnd i.val a ha) ak hak
      obtain ⟨ext, hext, hlen, hmul, hbas⟩ := hsp.1
      have hi_lt : i.val < st.inWires.length := by rw [hinv.in_len]; exact i.isLt
      have hsz_le : st.gates.length ≤
          (addAdjWire st.gates (st.inWires.getD i.val none) ak).1.length := by
        rw [hext, List.length_append]; omega
      refine ⟨⟨?_, hsp.2.1, Nat.lt_of_lt_of_le hinv.zero_lt hsz_le,
          Nat.lt_of_lt_of_le hinv.one_lt hsz_le, hinv.adj_len, ?_, ?_, ?_, ?_⟩,
        ⟨ext, hext, ?_, by rw [hmul]; exact Nat.zero_le _⟩⟩
      · obtain ⟨pext, hpext⟩ := hinv.pref_ext
        exact ⟨pext ++ ext, by dsimp [gradRevGate]; rw [hext, hpext, List.append_assoc]⟩
      · dsimp [gradRevGate]; rw [setOptList_length, hinv.in_len]
      · intro k w hkw; exact Nat.lt_of_lt_of_le (hinv.adj_bnd k w hkw) hsz_le
      · intro j w hjw
        dsimp [gradRevGate] at hjw ⊢
        by_cases hj : j = i.val
        · subst hj; rw [setOptList_getD_self _ _ hi_lt] at hjw
          injection hjw with hw; subst hw; exact hsp.2.2
        · rw [setOptList_getD_ne _ _ _ hj] at hjw
          exact Nat.lt_of_lt_of_le (hinv.in_bnd j w hjw) hsz_le
      · intro hb
        dsimp [gradRevGate]
        rw [hext, all_isBasic_append, hinv.basic_pres hb, hbas]; rfl
      · split_ifs <;> omega
  | add u v =>
      have hnot0 : t ≠ 0 := by intro h0; subst h0; simp [LinArithGate.valid] at hgt_valid
      have huv : u < t ∧ v < t := by
        simpa [LinArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] using hgt_valid
      have hsp1 := addAdjWire_spec st.gates hinv.valid (st.adjWires.getD u none)
        (fun a ha => hinv.adj_bnd u a ha) ak hak
      obtain ⟨ext1, hext1, hlen1, hmul1, hbas1⟩ := hsp1.1
      let gs1 := (addAdjWire st.gates (st.adjWires.getD u none) ak).1
      let wu := (addAdjWire st.gates (st.adjWires.getD u none) ak).2
      have hsz1 : st.gates.length ≤ gs1.length := by dsimp [gs1]; rw [hext1, List.length_append]; omega
      have hak1 : ak < gs1.length := Nat.lt_of_lt_of_le hak hsz1
      let adj1 := setOptList st.adjWires u (some wu)
      have hadj1_bnd : ∀ k w, adj1.getD k none = some w → w < gs1.length := by
        intro k w hkw; dsimp [adj1] at hkw
        by_cases hku : k = u
        · subst hku; rw [setOptList_getD_self _ _ (by rw [hinv.adj_len]; omega)] at hkw
          injection hkw with hw; subst hw; exact hsp1.2.2
        · rw [setOptList_getD_ne _ _ _ hku] at hkw
          exact Nat.lt_of_lt_of_le (hinv.adj_bnd k w hkw) hsz1
      have hsp2 := addAdjWire_spec gs1 hsp1.2.1 (adj1.getD v none)
        (fun a ha => hadj1_bnd v a ha) ak hak1
      obtain ⟨ext2, hext2, hlen2, hmul2, hbas2⟩ := hsp2.1
      let gs2 := (addAdjWire gs1 (adj1.getD v none) ak).1
      have hsz2 : gs1.length ≤ gs2.length := by dsimp [gs2]; rw [hext2, List.length_append]; omega
      refine ⟨⟨?_, hsp2.2.1, Nat.lt_of_lt_of_le hinv.zero_lt (hsz1.trans hsz2),
          Nat.lt_of_lt_of_le hinv.one_lt (hsz1.trans hsz2), ?_, hinv.in_len, ?_, ?_, ?_⟩,
        ⟨ext1 ++ ext2, ?_, ?_, ?_⟩⟩
      · obtain ⟨pext, hpext⟩ := hinv.pref_ext
        refine ⟨pext ++ (ext1 ++ ext2), ?_⟩
        dsimp [gradRevGate]; rw [hext2]; dsimp only [gs1]
        rw [hext1, hpext, List.append_assoc, List.append_assoc]
      · dsimp [gradRevGate]; rw [setOptList_length, setOptList_length, hinv.adj_len]
      · intro k w hkw; dsimp [gradRevGate] at hkw ⊢
        change (setOptList adj1 v (some (addAdjWire gs1 (adj1.getD v none) ak).2)).getD k none =
          some w at hkw
        by_cases hkv : k = v
        · subst hkv
          rw [setOptList_getD_self _ _
            (by dsimp [adj1]; rw [setOptList_length, hinv.adj_len]; omega)] at hkw
          injection hkw with hw; subst hw; exact hsp2.2.2
        · rw [setOptList_getD_ne _ _ _ hkv] at hkw
          exact Nat.lt_of_lt_of_le (hadj1_bnd k w hkw) hsz2
      · intro i w hiw; exact Nat.lt_of_lt_of_le (hinv.in_bnd i w hiw) (hsz1.trans hsz2)
      · intro hb; dsimp [gradRevGate]; rw [hext2]; dsimp only [gs1]
        rw [hext1, all_isBasic_append, all_isBasic_append, hinv.basic_pres hb, hbas1, hbas2]; rfl
      · dsimp [gradRevGate]; rw [hext2]; dsimp only [gs1]
        rw [hext1, List.append_assoc]
      · simp [hnot0]; omega
      · rw [countMulGates_append, hmul1, hmul2]; exact Nat.zero_le _
  | sub u v =>
      have hnot0 : t ≠ 0 := by intro h0; subst h0; simp [LinArithGate.valid] at hgt_valid
      have huv : u < t ∧ v < t := by
        simpa [LinArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] using hgt_valid
      have hsp1 := addAdjWire_spec st.gates hinv.valid (st.adjWires.getD u none)
        (fun a ha => hinv.adj_bnd u a ha) ak hak
      obtain ⟨ext1, hext1, hlen1, hmul1, _⟩ := hsp1.1
      let gs1 := (addAdjWire st.gates (st.adjWires.getD u none) ak).1
      let wu := (addAdjWire st.gates (st.adjWires.getD u none) ak).2
      have hsz1 : st.gates.length ≤ gs1.length := by dsimp [gs1]; rw [hext1, List.length_append]; omega
      have hak1 : ak < gs1.length := Nat.lt_of_lt_of_le hak hsz1
      let adj1 := setOptList st.adjWires u (some wu)
      have hadj1_bnd : ∀ k w, adj1.getD k none = some w → w < gs1.length := by
        intro k w hkw; dsimp [adj1] at hkw
        by_cases hku : k = u
        · subst hku; rw [setOptList_getD_self _ _ (by rw [hinv.adj_len]; omega)] at hkw
          injection hkw with hw; subst hw; exact hsp1.2.2
        · rw [setOptList_getD_ne _ _ _ hku] at hkw
          exact Nat.lt_of_lt_of_le (hinv.adj_bnd k w hkw) hsz1
      have hsp2 := subAdjWire_spec gs1 hsp1.2.1 (adj1.getD v none)
        (fun a ha => hadj1_bnd v a ha) ak hak1
      obtain ⟨ext2, hext2, hlen2, hmul2⟩ := hsp2.1
      let gs2 := (subAdjWire gs1 (adj1.getD v none) ak).1
      have hsz2 : gs1.length ≤ gs2.length := by dsimp [gs2]; rw [hext2, List.length_append]; omega
      refine ⟨⟨?_, hsp2.2.1, Nat.lt_of_lt_of_le hinv.zero_lt (hsz1.trans hsz2),
          Nat.lt_of_lt_of_le hinv.one_lt (hsz1.trans hsz2), ?_, hinv.in_len, ?_, ?_, ?_⟩,
        ⟨ext1 ++ ext2, ?_, ?_, ?_⟩⟩
      · obtain ⟨pext, hpext⟩ := hinv.pref_ext
        refine ⟨pext ++ (ext1 ++ ext2), ?_⟩
        dsimp [gradRevGate]; rw [hext2]; dsimp only [gs1]
        rw [hext1, hpext, List.append_assoc, List.append_assoc]
      · dsimp [gradRevGate]; rw [setOptList_length, setOptList_length, hinv.adj_len]
      · intro k w hkw; dsimp [gradRevGate] at hkw ⊢
        change (setOptList adj1 v (some (subAdjWire gs1 (adj1.getD v none) ak).2)).getD k none =
          some w at hkw
        by_cases hkv : k = v
        · subst hkv
          rw [setOptList_getD_self _ _
            (by dsimp [adj1]; rw [setOptList_length, hinv.adj_len]; omega)] at hkw
          injection hkw with hw; subst hw; exact hsp2.2.2
        · rw [setOptList_getD_ne _ _ _ hkv] at hkw
          exact Nat.lt_of_lt_of_le (hadj1_bnd k w hkw) hsz2
      · intro i w hiw; exact Nat.lt_of_lt_of_le (hinv.in_bnd i w hiw) (hsz1.trans hsz2)
      · intro hb
        have hmem : C.gates[t]'ht ∈ C.gates := List.getElem_mem ht
        simp only [LinArithDAG.HasNoSubSmul, List.all_eq_true] at hb
        have hbad := hb _ hmem
        rw [← hg_eq] at hbad; cases hbad
      · dsimp [gradRevGate]; rw [hext2]; dsimp only [gs1]
        rw [hext1, List.append_assoc]
      · simp [hnot0]; omega
      · rw [countMulGates_append, hmul1, hmul2]; exact Nat.zero_le _
  | smul c u =>
      have hnot0 : t ≠ 0 := by intro h0; subst h0; simp [LinArithGate.valid] at hgt_valid
      have hu : u < t := by simpa [LinArithGate.valid, decide_eq_true_eq] using hgt_valid
      let p := st.gates.length
      let gs1 := st.gates ++ [.smul c ak]
      have hv1 : linGatesValidFrom 0 gs1 = true := by
        dsimp [gs1]; rw [linGatesValidFrom_append]
        simp [hinv.valid, linGatesValidFrom, LinArithGate.valid, hak]
      have hp1 : p < gs1.length := by simp [gs1, p]
      have hsp2 := addAdjWire_spec gs1 hv1 (st.adjWires.getD u none)
        (fun a ha => Nat.lt_of_lt_of_le (hinv.adj_bnd u a ha) (by simp [gs1])) p hp1
      obtain ⟨ext2, hext2, hlen2, hmul2, _⟩ := hsp2.1
      let gs2 := (addAdjWire gs1 (st.adjWires.getD u none) p).1
      have hsz2 : gs1.length ≤ gs2.length := by
        dsimp [gs2]; rw [hext2]; simp only [List.length_append]; omega
      have hsz12 : st.gates.length ≤ gs2.length := Nat.le_trans (by simp [gs1]) hsz2
      refine ⟨⟨?_, hsp2.2.1, Nat.lt_of_lt_of_le hinv.zero_lt hsz12,
          Nat.lt_of_lt_of_le hinv.one_lt hsz12, ?_, hinv.in_len, ?_, ?_, ?_⟩,
        ⟨[.smul c ak] ++ ext2, ?_, ?_, ?_⟩⟩
      · obtain ⟨pext, hpext⟩ := hinv.pref_ext
        refine ⟨pext ++ ([.smul c ak] ++ ext2), ?_⟩
        dsimp [gradRevGate]; rw [hext2]; dsimp only [gs1]
        rw [hpext]; simp [List.append_assoc]
      · dsimp [gradRevGate]; rw [setOptList_length, hinv.adj_len]
      · intro k w hkw; dsimp [gradRevGate] at hkw ⊢
        by_cases hku : k = u
        · subst hku; rw [setOptList_getD_self _ _ (by rw [hinv.adj_len]; omega)] at hkw
          injection hkw with hw; subst hw; exact hsp2.2.2
        · rw [setOptList_getD_ne _ _ _ hku] at hkw
          exact Nat.lt_of_lt_of_le (hinv.adj_bnd k w hkw) hsz12
      · intro i w hiw; exact Nat.lt_of_lt_of_le (hinv.in_bnd i w hiw) hsz12
      · intro hb
        have hmem : C.gates[t]'ht ∈ C.gates := List.getElem_mem ht
        simp only [LinArithDAG.HasNoSubSmul, List.all_eq_true] at hb
        have hbad := hb _ hmem
        rw [← hg_eq] at hbad; cases hbad
      · dsimp [gradRevGate]; rw [hext2]; dsimp only [gs1]
        simp [List.append_assoc]
      · simp [hnot0]; omega
      · rw [countMulGates_append, hmul2]; simp [countMulGates, LinArithGate.mulWeight]
  | mul u v =>
      have hnot0 : t ≠ 0 := by intro h0; subst h0; simp [LinArithGate.valid] at hgt_valid
      have huv : u < t ∧ v < t := by
        simpa [LinArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] using hgt_valid
      have hu_st : u < st.gates.length := lt_of_lt_of_le (lt_trans huv.1 ht) hc_le
      have hv_st : v < st.gates.length := lt_of_lt_of_le (lt_trans huv.2 ht) hc_le
      let t1 := st.gates.length
      let gs1 := st.gates ++ [.mul ak v]
      have hval1 : linGatesValidFrom 0 gs1 = true := by
        dsimp [gs1]; rw [linGatesValidFrom_append]
        simp [hinv.valid, linGatesValidFrom, LinArithGate.valid, hak, hv_st]
      have ht1 : t1 < gs1.length := by simp [gs1, t1]
      have hsp2 := addAdjWire_spec gs1 hval1 (st.adjWires.getD u none)
        (fun a ha => Nat.lt_of_lt_of_le (hinv.adj_bnd u a ha) (by simp [gs1])) t1 ht1
      obtain ⟨ext2, hext2, hlen2, hmul2, hbas2⟩ := hsp2.1
      let gs2 := (addAdjWire gs1 (st.adjWires.getD u none) t1).1
      let wu := (addAdjWire gs1 (st.adjWires.getD u none) t1).2
      have hsz2 : gs1.length ≤ gs2.length := by
        dsimp [gs2]; rw [hext2]; simp only [List.length_append]; omega
      have hsz12 : st.gates.length ≤ gs2.length := Nat.le_trans (by simp [gs1]) hsz2
      have hak2 : ak < gs2.length := Nat.lt_of_lt_of_le hak hsz12
      have hu2 : u < gs2.length := Nat.lt_of_lt_of_le hu_st hsz12
      let adj1 := setOptList st.adjWires u (some wu)
      have hadj1_bnd : ∀ k w, adj1.getD k none = some w → w < gs2.length := by
        intro k w hkw; dsimp [adj1] at hkw
        by_cases hku : k = u
        · subst hku; rw [setOptList_getD_self _ _ (by rw [hinv.adj_len]; omega)] at hkw
          injection hkw with hw; subst hw; exact hsp2.2.2
        · rw [setOptList_getD_ne _ _ _ hku] at hkw
          exact Nat.lt_of_lt_of_le (hinv.adj_bnd k w hkw) hsz12
      let t2 := gs2.length
      let gs3 := gs2 ++ [.mul ak u]
      have hval3 : linGatesValidFrom 0 gs3 = true := by
        dsimp [gs3]; rw [linGatesValidFrom_append]
        have hgs2 : linGatesValidFrom 0 gs2 = true := hsp2.2.1
        simp [hgs2, linGatesValidFrom, LinArithGate.valid, hak2, hu2]
      have ht2 : t2 < gs3.length := by simp [gs3, t2]
      have hsp4 := addAdjWire_spec gs3 hval3 (adj1.getD v none)
        (fun a ha => Nat.lt_of_lt_of_le (hadj1_bnd v a ha) (by simp [gs3])) t2 ht2
      obtain ⟨ext4, hext4, hlen4, hmul4, hbas4⟩ := hsp4.1
      let gs4 := (addAdjWire gs3 (adj1.getD v none) t2).1
      have hsz4 : gs3.length ≤ gs4.length := by
        dsimp [gs4]; rw [hext4]; simp only [List.length_append]; omega
      have hsz34 : gs2.length ≤ gs4.length := Nat.le_trans (by simp [gs3]) hsz4
      have hsz_all : st.gates.length ≤ gs4.length := Nat.le_trans hsz12 hsz34
      refine ⟨⟨?_, hsp4.2.1, Nat.lt_of_lt_of_le hinv.zero_lt hsz_all,
          Nat.lt_of_lt_of_le hinv.one_lt hsz_all, ?_, hinv.in_len, ?_, ?_, ?_⟩,
        ⟨[.mul ak v] ++ ext2 ++ [.mul ak u] ++ ext4, ?_, ?_, ?_⟩⟩
      · obtain ⟨pext, hpext⟩ := hinv.pref_ext
        refine ⟨pext ++ ([.mul ak v] ++ ext2 ++ [.mul ak u] ++ ext4), ?_⟩
        dsimp [gradRevGate]; rw [hext4]; dsimp only [gs3, gs2]; rw [hext2]; dsimp only [gs1]
        rw [hpext]; simp [List.append_assoc]
      · dsimp [gradRevGate]; rw [setOptList_length, setOptList_length, hinv.adj_len]
      · intro k w hkw; dsimp [gradRevGate] at hkw ⊢
        change (setOptList adj1 v (some (addAdjWire gs3 (adj1.getD v none) t2).2)).getD k none =
          some w at hkw
        by_cases hkv : k = v
        · subst hkv
          rw [setOptList_getD_self _ _
            (by dsimp [adj1]; rw [setOptList_length, hinv.adj_len]; omega)] at hkw
          injection hkw with hw; subst hw; exact hsp4.2.2
        · rw [setOptList_getD_ne _ _ _ hkv] at hkw
          exact Nat.lt_of_lt_of_le (hadj1_bnd k w hkw) hsz34
      · intro i w hiw; exact Nat.lt_of_lt_of_le (hinv.in_bnd i w hiw) hsz_all
      · intro hb; dsimp [gradRevGate]; rw [hext4]; dsimp only [gs3, gs2]; rw [all_isBasic_append]
        rw [all_isBasic_append, hext2]; dsimp only [gs1]
        rw [all_isBasic_append, all_isBasic_append, hinv.basic_pres hb, hbas2, hbas4]
        simp [LinArithGate.isBasic]
      · dsimp [gradRevGate]; rw [hext4]; dsimp only [gs3, gs2]; rw [hext2]; dsimp only [gs1]
        simp [List.append_assoc]
      · simp [hnot0]; omega
      · simp only [countMulGates_append, hmul2, hmul4, countMulGates, LinArithGate.mulWeight]
        omega

private theorem gradRevStep_inv_and_cost {R : Type} [One R] [Neg R] {n : Nat}
    {C : LinArithDAG R n} (hWF : C.WellFormed = true)
    {t : Nat} (ht : t < C.gates.length) {st : GradState R n}
    (hinv : GradStateInv C (t + 1) st) :
    let st' := gradRevStep C.gates t st
    GradStateInv C t st' ∧
    (∃ ext : List (LinArithGate R n),
      st'.gates = st.gates ++ ext ∧
      ext.length ≤ (if t = 0 then 1 else 4) ∧
      countMulGates ext ≤ 2 * (C.gates[t]'ht).mulWeight) := by
  have hg_some : C.gates[t]? = some (C.gates[t]'ht) := List.getElem?_eq_getElem ht
  dsimp only [gradRevStep]
  rw [hg_some]
  cases hadj : st.adjWires.getD t none with
  | none =>
      exact ⟨⟨hinv.pref_ext, hinv.valid, hinv.zero_lt, hinv.one_lt, hinv.adj_len,
        hinv.in_len, hinv.adj_bnd, hinv.in_bnd, hinv.basic_pres⟩,
        ⟨[], by simp, Nat.zero_le _, Nat.zero_le _⟩⟩
  | some ak =>
      exact gradRevGate_inv_and_cost hWF ht hinv ak (hinv.adj_bnd t ak hadj) (C.gates[t]'ht) rfl

private theorem gradRevLoop_inv_and_cost {R : Type} [One R] [Neg R] {n : Nat}
    {C : LinArithDAG R n} (hWF : C.WellFormed = true) :
    ∀ (t : Nat), t ≤ C.gates.length → ∀ (st : GradState R n),
      GradStateInv C t st →
      let st' := gradRevLoop C.gates t st
      GradStateInv C 0 st' ∧
      (∃ ext : List (LinArithGate R n),
        st'.gates = st.gates ++ ext ∧
        ext.length ≤ (if t = 0 then 0 else 4 * t - 3) ∧
        countMulGates ext ≤ 2 * countMulGates (C.gates.take t))
  | 0, _, st, hinv => ⟨hinv, ⟨[], by simp [gradRevLoop], Nat.zero_le _, Nat.zero_le _⟩⟩
  | t + 1, ht, st, hinv => by
      have ht_lt : t < C.gates.length := ht
      have hstep := gradRevStep_inv_and_cost hWF ht_lt hinv
      obtain ⟨ext1, hext1, hlen1, hmul1⟩ := hstep.2
      have hrec := gradRevLoop_inv_and_cost hWF t (Nat.le_of_lt ht_lt)
        (gradRevStep C.gates t st) hstep.1
      obtain ⟨ext2, hext2, hlen2, hmul2⟩ := hrec.2
      refine ⟨hrec.1, ⟨ext1 ++ ext2, ?_, ?_, ?_⟩⟩
      · rw [gradRevLoop, hext2, hext1, List.append_assoc]
      · cases t with
        | zero =>
            simp only [↓reduceIte, Nat.zero_add, Nat.one_ne_zero, Nat.mul_one] at hlen1 hlen2 ⊢
            rw [List.length_append]; omega
        | succ m =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hlen1 hlen2 ⊢
            rw [List.length_append]; omega
      · rw [countMulGates_append, List.take_succ_eq_append_getElem ht_lt, countMulGates_append]
        simp only [countMulGates, Nat.add_zero]
        omega

/-! ### Part 2B: Algebraic Derivative Invariant & Correctness Proof -/

private noncomputable def wirePoly {R : Type} [CommRing R] {n : Nat}
    (gs : List (LinArithGate R n)) (k : Nat) : MvPolynomial (Fin n) R :=
  (evalLinWires MvPolynomial.C MvPolynomial.X gs).getD k 0

private def DerivInv {R : Type} [CommRing R] {n : Nat}
    (C : LinArithDAG R n) (t : Nat) (st : GradState R n) : Prop :=
  ∀ i : Fin n,
    (∑ k ∈ Finset.range t,
      evalOptWire (evalLinWires MvPolynomial.C MvPolynomial.X st.gates)
        (st.adjWires.getD k none) *
      MvPolynomial.pderiv i (wirePoly C.gates k)) +
    evalOptWire (evalLinWires MvPolynomial.C MvPolynomial.X st.gates)
      (st.inWires.getD i.val none) =
    MvPolynomial.pderiv i C.toMvPoly

private theorem evalOptWire_ext {R : Type} [CommRing R] {n : Nat}
    {gs₁ gs₂ : List (LinArithGate R n)}
    (hpref : ∀ w < gs₁.length,
      (evalLinWires (R := R) MvPolynomial.C MvPolynomial.X gs₂).getD w 0 =
        (evalLinWires (R := R) MvPolynomial.C MvPolynomial.X gs₁).getD w 0)
    (opt : Option Nat) (hb : ∀ w, opt = some w → w < gs₁.length) :
    evalOptWire (evalLinWires MvPolynomial.C MvPolynomial.X gs₂) opt =
      evalOptWire (evalLinWires MvPolynomial.C MvPolynomial.X gs₁) opt := by
  cases opt with
  | none => rfl
  | some w => exact hpref w (hb w rfl)

private theorem wirePoly_eq_step {R : Type} [CommRing R] {n : Nat}
    (gs : List (LinArithGate R n)) (hval : linGatesValidFrom 0 gs = true)
    {t : Nat} (ht : t < gs.length) :
    match gs[t]'ht with
    | .const c  => wirePoly gs t = MvPolynomial.C c
    | .var j    => wirePoly gs t = MvPolynomial.X j
    | .add u v  => wirePoly gs t = wirePoly gs u + wirePoly gs v
    | .sub u v  => wirePoly gs t = wirePoly gs u - wirePoly gs v
    | .smul c u => wirePoly gs t = MvPolynomial.C c * wirePoly gs u
    | .mul u v  => wirePoly gs t = wirePoly gs u * wirePoly gs v := by
  have hv := linGatesValidFrom_getElem hval ht
  simp only [Nat.zero_add] at hv
  have hget := evalLinWires_getD_eq_evalStep MvPolynomial.C MvPolynomial.X gs ht
  have htake : ∀ u, u < t →
      (evalLinWires (R := R) MvPolynomial.C MvPolynomial.X (gs.take t)).getD u 0 =
        wirePoly gs u := fun u hu => by
    have hsp : gs = gs.take t ++ gs.drop t := (List.take_append_drop t gs).symm
    have hut : u < (gs.take t).length := by
      rw [List.length_take_of_le (Nat.le_of_lt ht)]; exact hu
    conv_rhs => unfold wirePoly; rw [hsp]
    exact (evalLinWires_getD_append_left MvPolynomial.C MvPolynomial.X (gs.take t) _ hut).symm
  cases hg : gs[t]'ht with
  | const c => simpa [wirePoly, hg, LinArithGate.evalStep] using hget
  | var j => simpa [wirePoly, hg, LinArithGate.evalStep] using hget
  | add u v =>
      simp only [hg, LinArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
      rw [wirePoly, hget, hg]; simp only [LinArithGate.evalStep]
      rw [htake u hv.1, htake v hv.2]
  | sub u v =>
      simp only [hg, LinArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
      rw [wirePoly, hget, hg]; simp only [LinArithGate.evalStep]
      rw [htake u hv.1, htake v hv.2]
  | smul c u =>
      simp only [hg, LinArithGate.valid, decide_eq_true_eq] at hv
      rw [wirePoly, hget, hg]; simp only [LinArithGate.evalStep]
      rw [htake u hv]
  | mul u v =>
      simp only [hg, LinArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
      rw [wirePoly, hget, hg]; simp only [LinArithGate.evalStep]
      rw [htake u hv.1, htake v hv.2]

private theorem addAdjWire_eval {R : Type} [CommRing R] {n : Nat}
    (gs : List (LinArithGate R n)) (acc : Option Nat) (w : Nat) :
    let res := addAdjWire gs acc w
    (evalLinWires (R := R) MvPolynomial.C MvPolynomial.X res.1).getD res.2 0 =
      evalOptWire (evalLinWires MvPolynomial.C MvPolynomial.X gs) acc +
        (evalLinWires (R := R) MvPolynomial.C MvPolynomial.X gs).getD w 0 := by
  cases acc with
  | none => simp [addAdjWire, evalOptWire]
  | some a =>
      simp only [addAdjWire, evalOptWire]
      rw [evalLinWires_getD_snoc_self]
      rfl

private theorem subAdjWire_eval {R : Type} [CommRing R] {n : Nat}
    (gs : List (LinArithGate R n)) (acc : Option Nat) (w : Nat) :
    let res := subAdjWire gs acc w
    (evalLinWires (R := R) MvPolynomial.C MvPolynomial.X res.1).getD res.2 0 =
      evalOptWire (evalLinWires MvPolynomial.C MvPolynomial.X gs) acc -
        (evalLinWires (R := R) MvPolynomial.C MvPolynomial.X gs).getD w 0 := by
  cases acc with
  | none =>
      simp only [subAdjWire, evalOptWire]
      rw [evalLinWires_getD_snoc_self]
      simp [LinArithGate.evalStep]
  | some a =>
      simp only [subAdjWire, evalOptWire]
      rw [evalLinWires_getD_snoc_self]
      rfl

private theorem gradInitState_derivInv {R : Type} [CommRing R] {n : Nat}
    {C : LinArithDAG R n} (hWF : C.WellFormed = true) :
    DerivInv C C.gates.length (gradInitState C) := by
  have hWF' := hWF
  simp only [LinArithDAG.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF'
  intro i
  dsimp only [gradInitState]
  have hsplit01 : C.gates ++ [LinArithGate.const (0 : R), LinArithGate.const (1 : R)] =
      (C.gates ++ [LinArithGate.const (0 : R)]) ++ [LinArithGate.const (1 : R)] := by simp
  have hone : (evalLinWires (R := R) MvPolynomial.C MvPolynomial.X
      (C.gates ++ [LinArithGate.const (0 : R), LinArithGate.const (1 : R)])).getD
      (C.gates.length + 1) 0 = 1 := by
    rw [hsplit01]
    have hlen : (C.gates ++ [LinArithGate.const (0 : R)]).length = C.gates.length + 1 := by simp
    rw [← hlen, evalLinWires_getD_snoc_self]
    simp [LinArithGate.evalStep]
  have hin0 : evalOptWire (evalLinWires (R := R) MvPolynomial.C MvPolynomial.X
      (C.gates ++ [LinArithGate.const (0 : R), LinArithGate.const (1 : R)]))
      ((List.replicate n none).getD i.val none) = 0 := by
    have hrep : (List.replicate n (none : Option Nat)).getD i.val none = none := by
      simp [List.getD_eq_getElem?_getD, i.isLt]
    rw [hrep]; rfl
  rw [hin0, add_zero]
  set ws0 := evalLinWires (R := R) MvPolynomial.C MvPolynomial.X
    (C.gates ++ [LinArithGate.const (0 : R), LinArithGate.const (1 : R)])
  set adj0 := setOptList (List.replicate C.gates.length none) C.output (some (C.gates.length + 1))
  have hsum : ∑ k ∈ Finset.range C.gates.length,
      evalOptWire ws0 (adj0.getD k none) * MvPolynomial.pderiv i (wirePoly C.gates k) =
      evalOptWire ws0 (some (C.gates.length + 1)) *
        MvPolynomial.pderiv i (wirePoly C.gates C.output) := by
    have hzero : ∀ k ∈ Finset.range C.gates.length, k ≠ C.output →
        evalOptWire ws0 (adj0.getD k none) * MvPolynomial.pderiv i (wirePoly C.gates k) = 0 := by
      intro k hk hne
      have hk_lt : k < C.gates.length := Finset.mem_range.mp hk
      dsimp only [adj0]
      rw [setOptList_getD_ne _ _ _ hne]
      have hrep : (List.replicate C.gates.length (none : Option Nat)).getD k none = none := by
        simp [List.getD_eq_getElem?_getD, hk_lt]
      rw [hrep]; simp [evalOptWire]
    rw [Finset.sum_eq_single C.output hzero (fun hnot => absurd (Finset.mem_range.mpr hWF'.2) hnot)]
    have hrep_out : adj0.getD C.output none = some (C.gates.length + 1) := by
      dsimp only [adj0]
      exact setOptList_getD_self _ C.output (by rw [List.length_replicate]; exact hWF'.2)
        (some (C.gates.length + 1))
    rw [hrep_out]
  rw [hsum]
  dsimp only [evalOptWire]
  rw [hone, one_mul]
  rfl

private theorem finset_sum_range_add_update {R : Type} [CommRing R] {n : Nat}
    (t : Nat) (f : Nat → MvPolynomial (Fin n) R) (g : Nat → MvPolynomial (Fin n) R)
    (u : Nat) (hu : u < t) (δ : MvPolynomial (Fin n) R) :
    (∑ k ∈ Finset.range t, (if k = u then f k + δ else f k) * g k) =
      (∑ k ∈ Finset.range t, f k * g k) + δ * g u := by
  have hrew : ∀ k ∈ Finset.range t,
      (if k = u then f k + δ else f k) * g k =
        f k * g k + (if k = u then δ * g u else 0) := fun k _ => by
    split_ifs with h
    · subst h; ring
    · ring
  rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_ite_eq']
  simp [Finset.mem_range.mpr hu]

private theorem gradRevGate_derivInv {R : Type} [CommRing R] {n : Nat}
    {C : LinArithDAG R n} (hWF : C.WellFormed = true)
    {t : Nat} (ht : t < C.gates.length) {st : GradState R n}
    (hinv : GradStateInv C (t + 1) st) (hd : DerivInv C (t + 1) st)
    (ak : Nat) (hadj : st.adjWires.getD t none = some ak)
    (g : LinArithGate R n) (hg_eq : g = C.gates[t]'ht) :
    DerivInv C t (gradRevGate st ak g) := by
  have hWF' := hWF
  simp only [LinArithDAG.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF'
  have hgt_valid := linGatesValidFrom_getElem hWF'.1 ht
  rw [← hg_eq] at hgt_valid
  have hc_le : C.gates.length ≤ st.gates.length := pref_ext_len hinv.pref_ext
  have hstep_poly := wirePoly_eq_step C.gates hWF'.1 ht
  rw [← hg_eq] at hstep_poly
  have hak : ak < st.gates.length := hinv.adj_bnd t ak hadj
  intro i
  have hdi := hd i
  rw [Finset.sum_range_succ] at hdi
  let ws := evalLinWires (R := R) MvPolynomial.C MvPolynomial.X st.gates
  let adj : Nat → MvPolynomial (Fin n) R := fun k => evalOptWire ws (st.adjWires.getD k none)
  let inV : Nat → MvPolynomial (Fin n) R := fun j => evalOptWire ws (st.inWires.getD j none)
  have hadj_t : adj t = ws.getD ak 0 := by
    dsimp only [adj]; rw [hadj]; rfl
  cases g with
  | const c =>
      dsimp only at hstep_poly
      rw [hstep_poly, MvPolynomial.pderiv_C, mul_zero, add_zero] at hdi
      exact hdi
  | var j =>
      dsimp only at hstep_poly
      have hsp := addAdjWire_spec st.gates hinv.valid (st.inWires.getD j.val none)
        (fun a ha => hinv.in_bnd j.val a ha) ak hak
      obtain ⟨ext, hext, _, _, _⟩ := hsp.1
      let res := addAdjWire st.gates (st.inWires.getD j.val none) ak
      let ws' := evalLinWires (R := R) MvPolynomial.C MvPolynomial.X res.1
      have hws_pref : ∀ w < st.gates.length, ws'.getD w 0 = ws.getD w 0 := fun w hw => by
        dsimp only [ws', ws]; rw [hext]
        exact evalLinWires_getD_append_left MvPolynomial.C MvPolynomial.X st.gates ext hw
      have hadj' : ∀ k, evalOptWire ws' (st.adjWires.getD k none) = adj k := fun k =>
        evalOptWire_ext hws_pref _ (hinv.adj_bnd k)
      have hin' : evalOptWire ws' ((setOptList st.inWires j.val (some res.2)).getD i.val none) =
          inV i.val + (if i = j then ws.getD ak 0 else 0) := by
        by_cases hij : i = j
        · subst hij
          rw [setOptList_getD_self _ _ (by rw [hinv.in_len]; exact i.isLt)]
          simp only [↓reduceIte]; dsimp only [evalOptWire, inV, ws', res]
          exact addAdjWire_eval st.gates (st.inWires.getD i.val none) ak
        · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
          rw [setOptList_getD_ne _ _ _ hne]
          simp only [hij, ↓reduceIte, add_zero]
          exact evalOptWire_ext hws_pref _ (hinv.in_bnd i.val)
      dsimp only [gradRevGate]
      change (∑ k ∈ Finset.range t, evalOptWire ws' (st.adjWires.getD k none) *
        MvPolynomial.pderiv i (wirePoly C.gates k)) +
        evalOptWire ws' ((setOptList st.inWires j.val (some res.2)).getD i.val none) = _
      rw [Finset.sum_congr rfl (fun k _ => by rw [hadj' k]), hin']
      change (∑ k ∈ Finset.range t, adj k * MvPolynomial.pderiv i (wirePoly C.gates k)) +
        adj t * MvPolynomial.pderiv i (wirePoly C.gates t) + inV i.val = _ at hdi
      rw [hstep_poly, hadj_t] at hdi
      by_cases hij : i = j
      · subst hij
        simp only [MvPolynomial.pderiv_X_self, mul_one, ↓reduceIte] at hdi ⊢
        rw [← hdi]; ring
      · simp only [MvPolynomial.pderiv_X_of_ne (Ne.symm hij), mul_zero, add_zero,
          hij, ↓reduceIte] at hdi ⊢
        exact hdi
  | add u v =>
      dsimp only at hstep_poly
      have huv : u < t ∧ v < t := by
        simpa [LinArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] using hgt_valid
      let res1 := addAdjWire st.gates (st.adjWires.getD u none) ak
      let adj1 := setOptList st.adjWires u (some res1.2)
      let res2 := addAdjWire res1.1 (adj1.getD v none) ak
      let adj2 := setOptList adj1 v (some res2.2)
      have hsp1 := addAdjWire_spec st.gates hinv.valid (st.adjWires.getD u none)
        (fun a ha => hinv.adj_bnd u a ha) ak hak
      obtain ⟨ext1, hext1, _, _, _⟩ := hsp1.1
      have hsz1 : st.gates.length ≤ res1.1.length := by
        dsimp [res1]; rw [hext1, List.length_append]; omega
      have hak1 : ak < res1.1.length := lt_of_lt_of_le hak hsz1
      have hadj1_bnd : ∀ k w, adj1.getD k none = some w → w < res1.1.length := by
        intro k w hkw; dsimp [adj1] at hkw
        by_cases hku : k = u
        · subst hku; rw [setOptList_getD_self _ _ (by rw [hinv.adj_len]; omega)] at hkw
          injection hkw with hw; subst hw; exact hsp1.2.2
        · rw [setOptList_getD_ne _ _ _ hku] at hkw
          exact Nat.lt_of_lt_of_le (hinv.adj_bnd k w hkw) hsz1
      have hsp2 := addAdjWire_spec res1.1 hsp1.2.1 (adj1.getD v none)
        (fun a ha => hadj1_bnd v a ha) ak hak1
      obtain ⟨ext2, hext2, _, _, _⟩ := hsp2.1
      let ws1 := evalLinWires (R := R) MvPolynomial.C MvPolynomial.X res1.1
      let ws2 := evalLinWires (R := R) MvPolynomial.C MvPolynomial.X res2.1
      have hws1_pref : ∀ w < st.gates.length, ws1.getD w 0 = ws.getD w 0 := fun w hw => by
        dsimp only [ws1, ws, res1]; rw [hext1]
        exact evalLinWires_getD_append_left MvPolynomial.C MvPolynomial.X st.gates ext1 hw
      have hws2_pref1 : ∀ w < res1.1.length, ws2.getD w 0 = ws1.getD w 0 := fun w hw => by
        dsimp only [ws2, ws1, res2]; rw [hext2]
        exact evalLinWires_getD_append_left MvPolynomial.C MvPolynomial.X res1.1 ext2 hw
      have hws2_pref0 : ∀ w < st.gates.length, ws2.getD w 0 = ws.getD w 0 := fun w hw =>
        (hws2_pref1 w (lt_of_lt_of_le hw hsz1)).trans (hws1_pref w hw)
      have hin' : evalOptWire ws2 (st.inWires.getD i.val none) = inV i.val :=
        evalOptWire_ext hws2_pref0 _ (hinv.in_bnd i.val)
      have heval1 : ∀ k, evalOptWire ws1 (adj1.getD k none) =
          if k = u then adj k + ws.getD ak 0 else adj k := fun k => by
        by_cases hku : k = u
        · subst hku
          dsimp only [adj1]; rw [setOptList_getD_self _ _ (by rw [hinv.adj_len]; omega)]
          simp only [↓reduceIte]; dsimp only [evalOptWire, adj, ws1, res1, ws]
          exact addAdjWire_eval st.gates (st.adjWires.getD k none) ak
        · dsimp only [adj1]; rw [setOptList_getD_ne _ _ _ hku]
          simp only [hku, ↓reduceIte]
          exact evalOptWire_ext hws1_pref _ (hinv.adj_bnd k)
      have heval2 : ∀ k, evalOptWire ws2 (adj2.getD k none) =
          if k = v then evalOptWire ws1 (adj1.getD k none) + ws.getD ak 0
          else evalOptWire ws1 (adj1.getD k none) := fun k => by
        by_cases hkv : k = v
        · subst hkv
          dsimp only [adj2]
          rw [setOptList_getD_self _ _
            (by dsimp [adj1]; rw [setOptList_length, hinv.adj_len]; omega)]
          simp only [↓reduceIte]
          change ws2.getD res2.2 0 = evalOptWire ws1 (adj1.getD k none) + ws.getD ak 0
          have hev2 := addAdjWire_eval res1.1 (adj1.getD k none) ak
          change ws2.getD res2.2 0 = evalOptWire ws1 (adj1.getD k none) + ws1.getD ak 0 at hev2
          rw [hev2, hws1_pref ak hak]
        · dsimp only [adj2]; rw [setOptList_getD_ne _ _ _ hkv]
          simp only [hkv, ↓reduceIte]
          exact evalOptWire_ext hws2_pref1 _ (hadj1_bnd k)
      dsimp only [gradRevGate]
      change (∑ k ∈ Finset.range t, evalOptWire ws2 (adj2.getD k none) *
        MvPolynomial.pderiv i (wirePoly C.gates k)) +
        evalOptWire ws2 (st.inWires.getD i.val none) = _
      rw [hin', Finset.sum_congr rfl (fun k _ => by rw [heval2 k])]
      rw [finset_sum_range_add_update t (fun k => evalOptWire ws1 (adj1.getD k none))
        (fun k => MvPolynomial.pderiv i (wirePoly C.gates k)) v huv.2 (ws.getD ak 0)]
      rw [Finset.sum_congr rfl (fun k _ => by rw [heval1 k])]
      rw [finset_sum_range_add_update t adj
        (fun k => MvPolynomial.pderiv i (wirePoly C.gates k)) u huv.1 (ws.getD ak 0)]
      change (∑ k ∈ Finset.range t, adj k * MvPolynomial.pderiv i (wirePoly C.gates k)) +
        adj t * MvPolynomial.pderiv i (wirePoly C.gates t) + inV i.val = _ at hdi
      rw [hstep_poly, map_add, hadj_t] at hdi
      rw [← hdi]; ring
  | sub u v =>
      dsimp only at hstep_poly
      have huv : u < t ∧ v < t := by
        simpa [LinArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] using hgt_valid
      let res1 := addAdjWire st.gates (st.adjWires.getD u none) ak
      let adj1 := setOptList st.adjWires u (some res1.2)
      let res2 := subAdjWire res1.1 (adj1.getD v none) ak
      let adj2 := setOptList adj1 v (some res2.2)
      have hsp1 := addAdjWire_spec st.gates hinv.valid (st.adjWires.getD u none)
        (fun a ha => hinv.adj_bnd u a ha) ak hak
      obtain ⟨ext1, hext1, _, _, _⟩ := hsp1.1
      have hsz1 : st.gates.length ≤ res1.1.length := by
        dsimp [res1]; rw [hext1, List.length_append]; omega
      have hak1 : ak < res1.1.length := lt_of_lt_of_le hak hsz1
      have hadj1_bnd : ∀ k w, adj1.getD k none = some w → w < res1.1.length := by
        intro k w hkw; dsimp [adj1] at hkw
        by_cases hku : k = u
        · subst hku; rw [setOptList_getD_self _ _ (by rw [hinv.adj_len]; omega)] at hkw
          injection hkw with hw; subst hw; exact hsp1.2.2
        · rw [setOptList_getD_ne _ _ _ hku] at hkw
          exact Nat.lt_of_lt_of_le (hinv.adj_bnd k w hkw) hsz1
      have hsp2 := subAdjWire_spec res1.1 hsp1.2.1 (adj1.getD v none)
        (fun a ha => hadj1_bnd v a ha) ak hak1
      obtain ⟨ext2, hext2, _, _⟩ := hsp2.1
      let ws1 := evalLinWires (R := R) MvPolynomial.C MvPolynomial.X res1.1
      let ws2 := evalLinWires (R := R) MvPolynomial.C MvPolynomial.X res2.1
      have hws1_pref : ∀ w < st.gates.length, ws1.getD w 0 = ws.getD w 0 := fun w hw => by
        dsimp only [ws1, ws, res1]; rw [hext1]
        exact evalLinWires_getD_append_left MvPolynomial.C MvPolynomial.X st.gates ext1 hw
      have hws2_pref1 : ∀ w < res1.1.length, ws2.getD w 0 = ws1.getD w 0 := fun w hw => by
        dsimp only [ws2, ws1, res2]; rw [hext2]
        exact evalLinWires_getD_append_left MvPolynomial.C MvPolynomial.X res1.1 ext2 hw
      have hws2_pref0 : ∀ w < st.gates.length, ws2.getD w 0 = ws.getD w 0 := fun w hw =>
        (hws2_pref1 w (lt_of_lt_of_le hw hsz1)).trans (hws1_pref w hw)
      have hin' : evalOptWire ws2 (st.inWires.getD i.val none) = inV i.val :=
        evalOptWire_ext hws2_pref0 _ (hinv.in_bnd i.val)
      have heval1 : ∀ k, evalOptWire ws1 (adj1.getD k none) =
          if k = u then adj k + ws.getD ak 0 else adj k := fun k => by
        by_cases hku : k = u
        · subst hku
          dsimp only [adj1]; rw [setOptList_getD_self _ _ (by rw [hinv.adj_len]; omega)]
          simp only [↓reduceIte]; dsimp only [evalOptWire, adj, ws1, res1, ws]
          exact addAdjWire_eval st.gates (st.adjWires.getD k none) ak
        · dsimp only [adj1]; rw [setOptList_getD_ne _ _ _ hku]
          simp only [hku, ↓reduceIte]
          exact evalOptWire_ext hws1_pref _ (hinv.adj_bnd k)
      have heval2 : ∀ k, evalOptWire ws2 (adj2.getD k none) =
          if k = v then evalOptWire ws1 (adj1.getD k none) + (-ws.getD ak 0)
          else evalOptWire ws1 (adj1.getD k none) := fun k => by
        by_cases hkv : k = v
        · subst hkv
          dsimp only [adj2]
          rw [setOptList_getD_self _ _
            (by dsimp [adj1]; rw [setOptList_length, hinv.adj_len]; omega)]
          simp only [↓reduceIte]
          change ws2.getD res2.2 0 = evalOptWire ws1 (adj1.getD k none) + (-ws.getD ak 0)
          have hev2 := subAdjWire_eval res1.1 (adj1.getD k none) ak
          change ws2.getD res2.2 0 = evalOptWire ws1 (adj1.getD k none) - ws1.getD ak 0 at hev2
          rw [hev2, hws1_pref ak hak, sub_eq_add_neg]
        · dsimp only [adj2]; rw [setOptList_getD_ne _ _ _ hkv]
          simp only [hkv, ↓reduceIte]
          exact evalOptWire_ext hws2_pref1 _ (hadj1_bnd k)
      dsimp only [gradRevGate]
      change (∑ k ∈ Finset.range t, evalOptWire ws2 (adj2.getD k none) *
        MvPolynomial.pderiv i (wirePoly C.gates k)) +
        evalOptWire ws2 (st.inWires.getD i.val none) = _
      rw [hin', Finset.sum_congr rfl (fun k _ => by rw [heval2 k])]
      rw [finset_sum_range_add_update t (fun k => evalOptWire ws1 (adj1.getD k none))
        (fun k => MvPolynomial.pderiv i (wirePoly C.gates k)) v huv.2 (-ws.getD ak 0)]
      rw [Finset.sum_congr rfl (fun k _ => by rw [heval1 k])]
      rw [finset_sum_range_add_update t adj
        (fun k => MvPolynomial.pderiv i (wirePoly C.gates k)) u huv.1 (ws.getD ak 0)]
      change (∑ k ∈ Finset.range t, adj k * MvPolynomial.pderiv i (wirePoly C.gates k)) +
        adj t * MvPolynomial.pderiv i (wirePoly C.gates t) + inV i.val = _ at hdi
      rw [hstep_poly, map_sub, hadj_t] at hdi
      rw [← hdi]; ring
  | smul c u =>
      dsimp only at hstep_poly
      have hu : u < t := by simpa [LinArithGate.valid, decide_eq_true_eq] using hgt_valid
      let p := st.gates.length
      let gs1 := st.gates ++ [.smul c ak]
      have hv1 : linGatesValidFrom 0 gs1 = true := by
        dsimp [gs1]; rw [linGatesValidFrom_append]
        simp [hinv.valid, linGatesValidFrom, LinArithGate.valid, hak]
      have hp1 : p < gs1.length := by simp [gs1, p]
      let res2 := addAdjWire gs1 (st.adjWires.getD u none) p
      let adj2 := setOptList st.adjWires u (some res2.2)
      have hsp2 := addAdjWire_spec gs1 hv1 (st.adjWires.getD u none)
        (fun a ha => Nat.lt_of_lt_of_le (hinv.adj_bnd u a ha) (by simp [gs1])) p hp1
      obtain ⟨ext2, hext2, _, _, _⟩ := hsp2.1
      let ws1 := evalLinWires (R := R) MvPolynomial.C MvPolynomial.X gs1
      let ws2 := evalLinWires (R := R) MvPolynomial.C MvPolynomial.X res2.1
      have hws1_pref : ∀ w < st.gates.length, ws1.getD w 0 = ws.getD w 0 := fun w hw => by
        dsimp only [ws1, ws, gs1]
        exact evalLinWires_getD_append_left MvPolynomial.C MvPolynomial.X st.gates [.smul c ak] hw
      have hws2_pref1 : ∀ w < gs1.length, ws2.getD w 0 = ws1.getD w 0 := fun w hw => by
        dsimp only [ws2, ws1, res2]; rw [hext2]
        exact evalLinWires_getD_append_left MvPolynomial.C MvPolynomial.X gs1 ext2 hw
      have hws2_pref0 : ∀ w < st.gates.length, ws2.getD w 0 = ws.getD w 0 := fun w hw =>
        (hws2_pref1 w (by simp [gs1]; omega)).trans (hws1_pref w hw)
      have hp_eval : ws1.getD p 0 = MvPolynomial.C c * ws.getD ak 0 := by
        dsimp only [ws1, gs1, p]; rw [evalLinWires_getD_snoc_self]; rfl
      have hin' : evalOptWire ws2 (st.inWires.getD i.val none) = inV i.val :=
        evalOptWire_ext hws2_pref0 _ (hinv.in_bnd i.val)
      have heval2 : ∀ k, evalOptWire ws2 (adj2.getD k none) =
          if k = u then adj k + MvPolynomial.C c * ws.getD ak 0 else adj k := fun k => by
        by_cases hku : k = u
        · subst hku
          dsimp only [adj2]; rw [setOptList_getD_self _ _ (by rw [hinv.adj_len]; omega)]
          simp only [↓reduceIte]
          change ws2.getD res2.2 0 = adj k + MvPolynomial.C c * ws.getD ak 0
          have hev2 := addAdjWire_eval gs1 (st.adjWires.getD k none) p
          change ws2.getD res2.2 0 = evalOptWire ws1 (st.adjWires.getD k none) + ws1.getD p 0 at hev2
          rw [hev2, evalOptWire_ext hws1_pref _ (hinv.adj_bnd k), hp_eval]
        · dsimp only [adj2]; rw [setOptList_getD_ne _ _ _ hku]
          simp only [hku, ↓reduceIte]
          exact evalOptWire_ext hws2_pref0 _ (hinv.adj_bnd k)
      dsimp only [gradRevGate]
      change (∑ k ∈ Finset.range t, evalOptWire ws2 (adj2.getD k none) *
        MvPolynomial.pderiv i (wirePoly C.gates k)) +
        evalOptWire ws2 (st.inWires.getD i.val none) = _
      rw [hin', Finset.sum_congr rfl (fun k _ => by rw [heval2 k])]
      rw [finset_sum_range_add_update t adj
        (fun k => MvPolynomial.pderiv i (wirePoly C.gates k)) u hu _]
      change (∑ k ∈ Finset.range t, adj k * MvPolynomial.pderiv i (wirePoly C.gates k)) +
        adj t * MvPolynomial.pderiv i (wirePoly C.gates t) + inV i.val = _ at hdi
      rw [hstep_poly, MvPolynomial.pderiv_C_mul, hadj_t] at hdi
      rw [← hdi]; ring
  | mul u v =>
      dsimp only at hstep_poly
      have huv : u < t ∧ v < t := by
        simpa [LinArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] using hgt_valid
      have hu_st : u < st.gates.length := lt_of_lt_of_le (lt_trans huv.1 ht) hc_le
      have hv_st : v < st.gates.length := lt_of_lt_of_le (lt_trans huv.2 ht) hc_le
      have hwu_eq : ws.getD u 0 = wirePoly C.gates u := by
        obtain ⟨pext, hpext⟩ := hinv.pref_ext
        dsimp only [ws]; rw [hpext]
        exact evalLinWires_getD_append_left MvPolynomial.C MvPolynomial.X C.gates pext (lt_trans huv.1 ht)
      have hwv_eq : ws.getD v 0 = wirePoly C.gates v := by
        obtain ⟨pext, hpext⟩ := hinv.pref_ext
        dsimp only [ws]; rw [hpext]
        exact evalLinWires_getD_append_left MvPolynomial.C MvPolynomial.X C.gates pext (lt_trans huv.2 ht)
      let t1 := st.gates.length
      let gs1 := st.gates ++ [.mul ak v]
      have hval1 : linGatesValidFrom 0 gs1 = true := by
        dsimp [gs1]; rw [linGatesValidFrom_append]
        simp [hinv.valid, linGatesValidFrom, LinArithGate.valid, hak, hv_st]
      have ht1 : t1 < gs1.length := by simp [gs1, t1]
      let res2 := addAdjWire gs1 (st.adjWires.getD u none) t1
      let adj1 := setOptList st.adjWires u (some res2.2)
      have hsp2 := addAdjWire_spec gs1 hval1 (st.adjWires.getD u none)
        (fun a ha => Nat.lt_of_lt_of_le (hinv.adj_bnd u a ha) (by simp [gs1])) t1 ht1
      obtain ⟨ext2, hext2, _, _, _⟩ := hsp2.1
      have hsz12 : st.gates.length ≤ res2.1.length := by
        have h1 : gs1.length ≤ res2.1.length := by
          change res2.1.length ≥ gs1.length
          dsimp [res2]; rw [hext2, List.length_append]; omega
        have h0 : st.gates.length ≤ gs1.length := by simp [gs1]
        exact h0.trans h1
      have hak2 : ak < res2.1.length := lt_of_lt_of_le hak hsz12
      have hu2 : u < res2.1.length := lt_of_lt_of_le hu_st hsz12
      have hadj1_bnd : ∀ k w, adj1.getD k none = some w → w < res2.1.length := by
        intro k w hkw; dsimp [adj1] at hkw
        by_cases hku : k = u
        · subst hku; rw [setOptList_getD_self _ _ (by rw [hinv.adj_len]; omega)] at hkw
          injection hkw with hw; subst hw; exact hsp2.2.2
        · rw [setOptList_getD_ne _ _ _ hku] at hkw
          exact Nat.lt_of_lt_of_le (hinv.adj_bnd k w hkw) hsz12
      let t2 := res2.1.length
      let gs3 := res2.1 ++ [.mul ak u]
      have hval3 : linGatesValidFrom 0 gs3 = true := by
        dsimp [gs3]; rw [linGatesValidFrom_append]
        have hres2 : linGatesValidFrom 0 res2.1 = true := hsp2.2.1
        simp [hres2, linGatesValidFrom, LinArithGate.valid, hak2, hu2]
      have ht2 : t2 < gs3.length := by simp [gs3, t2]
      let res4 := addAdjWire gs3 (adj1.getD v none) t2
      let adj2 := setOptList adj1 v (some res4.2)
      have hsp4 := addAdjWire_spec gs3 hval3 (adj1.getD v none)
        (fun a ha => Nat.lt_of_lt_of_le (hadj1_bnd v a ha) (by simp [gs3])) t2 ht2
      obtain ⟨ext4, hext4, _, _, _⟩ := hsp4.1
      let ws1 := evalLinWires (R := R) MvPolynomial.C MvPolynomial.X gs1
      let ws2 := evalLinWires (R := R) MvPolynomial.C MvPolynomial.X res2.1
      let ws3 := evalLinWires (R := R) MvPolynomial.C MvPolynomial.X gs3
      let ws4 := evalLinWires (R := R) MvPolynomial.C MvPolynomial.X res4.1
      have hws1_pref : ∀ w < st.gates.length, ws1.getD w 0 = ws.getD w 0 := fun w hw => by
        dsimp only [ws1, ws, gs1]
        exact evalLinWires_getD_append_left MvPolynomial.C MvPolynomial.X st.gates [.mul ak v] hw
      have hws2_pref1 : ∀ w < gs1.length, ws2.getD w 0 = ws1.getD w 0 := fun w hw => by
        dsimp only [ws2, ws1, res2]; rw [hext2]
        exact evalLinWires_getD_append_left MvPolynomial.C MvPolynomial.X gs1 ext2 hw
      have hws2_pref0 : ∀ w < st.gates.length, ws2.getD w 0 = ws.getD w 0 := fun w hw =>
        (hws2_pref1 w (by simp [gs1]; omega)).trans (hws1_pref w hw)
      have hws3_pref2 : ∀ w < res2.1.length, ws3.getD w 0 = ws2.getD w 0 := fun w hw => by
        dsimp only [ws3, ws2, gs3]
        exact evalLinWires_getD_append_left MvPolynomial.C MvPolynomial.X res2.1 [.mul ak u] hw
      have hws4_pref3 : ∀ w < gs3.length, ws4.getD w 0 = ws3.getD w 0 := fun w hw => by
        dsimp only [ws4, ws3, res4]; rw [hext4]
        exact evalLinWires_getD_append_left MvPolynomial.C MvPolynomial.X gs3 ext4 hw
      have hws4_pref2 : ∀ w < res2.1.length, ws4.getD w 0 = ws2.getD w 0 := fun w hw =>
        (hws4_pref3 w (by simp [gs3]; omega)).trans (hws3_pref2 w hw)
      have hws4_pref0 : ∀ w < st.gates.length, ws4.getD w 0 = ws.getD w 0 := fun w hw =>
        (hws4_pref2 w (lt_of_lt_of_le hw hsz12)).trans (hws2_pref0 w hw)
      have ht1_eval : ws1.getD t1 0 = ws.getD ak 0 * wirePoly C.gates v := by
        dsimp only [ws1, gs1, t1]; rw [evalLinWires_getD_snoc_self]
        simp only [LinArithGate.evalStep]; rw [hwv_eq]
      have ht2_eval : ws3.getD t2 0 = ws.getD ak 0 * wirePoly C.gates u := by
        dsimp only [ws3, gs3, t2]; rw [evalLinWires_getD_snoc_self]
        simp only [LinArithGate.evalStep]
        change ws2.getD ak 0 * ws2.getD u 0 = _
        rw [hws2_pref0 ak hak, hws2_pref0 u hu_st, hwu_eq]
      have hin' : evalOptWire ws4 (st.inWires.getD i.val none) = inV i.val :=
        evalOptWire_ext hws4_pref0 _ (hinv.in_bnd i.val)
      have heval2 : ∀ k, evalOptWire ws2 (adj1.getD k none) =
          if k = u then adj k + ws.getD ak 0 * wirePoly C.gates v else adj k := fun k => by
        by_cases hku : k = u
        · subst hku
          dsimp only [adj1]; rw [setOptList_getD_self _ _ (by rw [hinv.adj_len]; omega)]
          simp only [↓reduceIte]
          change ws2.getD res2.2 0 = adj k + ws.getD ak 0 * wirePoly C.gates v
          have hev2 := addAdjWire_eval gs1 (st.adjWires.getD k none) t1
          change ws2.getD res2.2 0 = evalOptWire ws1 (st.adjWires.getD k none) + ws1.getD t1 0 at hev2
          rw [hev2, evalOptWire_ext hws1_pref _ (hinv.adj_bnd k), ht1_eval]
        · dsimp only [adj1]; rw [setOptList_getD_ne _ _ _ hku]
          simp only [hku, ↓reduceIte]
          exact evalOptWire_ext hws2_pref0 _ (hinv.adj_bnd k)
      have heval4 : ∀ k, evalOptWire ws4 (adj2.getD k none) =
          if k = v then evalOptWire ws2 (adj1.getD k none) + ws.getD ak 0 * wirePoly C.gates u
          else evalOptWire ws2 (adj1.getD k none) := fun k => by
        by_cases hkv : k = v
        · subst hkv
          dsimp only [adj2]
          rw [setOptList_getD_self _ _
            (by dsimp [adj1]; rw [setOptList_length, hinv.adj_len]; omega)]
          simp only [↓reduceIte]
          change ws4.getD res4.2 0 = evalOptWire ws2 (adj1.getD k none) + ws.getD ak 0 * wirePoly C.gates u
          have hev4 := addAdjWire_eval gs3 (adj1.getD k none) t2
          change ws4.getD res4.2 0 = evalOptWire ws3 (adj1.getD k none) + ws3.getD t2 0 at hev4
          rw [hev4, evalOptWire_ext hws3_pref2 _ (hadj1_bnd k), ht2_eval]
        · dsimp only [adj2]; rw [setOptList_getD_ne _ _ _ hkv]
          simp only [hkv, ↓reduceIte]
          exact evalOptWire_ext hws4_pref2 _ (hadj1_bnd k)
      dsimp only [gradRevGate]
      change (∑ k ∈ Finset.range t, evalOptWire ws4 (adj2.getD k none) *
        MvPolynomial.pderiv i (wirePoly C.gates k)) +
        evalOptWire ws4 (st.inWires.getD i.val none) = _
      rw [hin', Finset.sum_congr rfl (fun k _ => by rw [heval4 k])]
      rw [finset_sum_range_add_update t (fun k => evalOptWire ws2 (adj1.getD k none))
        (fun k => MvPolynomial.pderiv i (wirePoly C.gates k)) v huv.2
        (ws.getD ak 0 * wirePoly C.gates u)]
      rw [Finset.sum_congr rfl (fun k _ => by rw [heval2 k])]
      rw [finset_sum_range_add_update t adj
        (fun k => MvPolynomial.pderiv i (wirePoly C.gates k)) u huv.1
        (ws.getD ak 0 * wirePoly C.gates v)]
      change (∑ k ∈ Finset.range t, adj k * MvPolynomial.pderiv i (wirePoly C.gates k)) +
        adj t * MvPolynomial.pderiv i (wirePoly C.gates t) + inV i.val = _ at hdi
      rw [hstep_poly, MvPolynomial.pderiv_mul, hadj_t] at hdi
      rw [← hdi]; ring

private theorem gradRevStep_derivInv {R : Type} [CommRing R] {n : Nat}
    {C : LinArithDAG R n} (hWF : C.WellFormed = true)
    {t : Nat} (ht : t < C.gates.length) {st : GradState R n}
    (hinv : GradStateInv C (t + 1) st) (hd : DerivInv C (t + 1) st) :
    DerivInv C t (gradRevStep C.gates t st) := by
  have hg_some : C.gates[t]? = some (C.gates[t]'ht) := List.getElem?_eq_getElem ht
  dsimp only [gradRevStep]
  rw [hg_some]
  cases hadj : st.adjWires.getD t none with
  | none =>
      intro i
      have hdi := hd i
      rw [Finset.sum_range_succ] at hdi
      have h0 : evalOptWire (evalLinWires MvPolynomial.C MvPolynomial.X st.gates)
          (st.adjWires.getD t none) = 0 := by rw [hadj]; rfl
      rw [h0, zero_mul, add_zero] at hdi
      exact hdi
  | some ak =>
      exact gradRevGate_derivInv hWF ht hinv hd ak hadj (C.gates[t]'ht) rfl

private theorem gradRevLoop_derivInv {R : Type} [CommRing R] {n : Nat}
    {C : LinArithDAG R n} (hWF : C.WellFormed = true) :
    ∀ (t : Nat), t ≤ C.gates.length → ∀ (st : GradState R n),
      GradStateInv C t st → DerivInv C t st →
      DerivInv C 0 (gradRevLoop C.gates t st)
  | 0, _, _, _, hd => hd
  | t + 1, ht, st, hinv, hd =>
      gradRevLoop_derivInv hWF t (Nat.le_of_lt ht) (gradRevStep C.gates t st)
        (gradRevStep_inv_and_cost hWF ht hinv).1
        (gradRevStep_derivInv hWF ht hinv hd)

/-- **Baur–Strassen (1983) Reverse-Mode Algebraic Gradient Theorem
(`baur_strassen_reverse_gradient`):**
Over every commutative ring `[CommRing R]`, given any well-formed straight-line circuit
`C : LinArithDAG R n` of total size `L = C.size` and non-scalar multiplication count
`M = C.multCost`, `gradCircuit C` is a well-formed `(n + 1)`-output straight-line circuit
computing `(C.toMvPoly, ∂_0 C.toMvPoly, ..., ∂_{n-1} C.toMvPoly)` with:
- `(gradCircuit C).size ≤ 5 * C.size` (total arithmetic operations `≤ 5 · L`),
- `(gradCircuit C).multCost ≤ 3 * C.multCost` (non-scalar multiplications `≤ 3 · L_*`), and
- `HasNoSubSmul` preservation when `C` has no subtraction or scalar-multiplication gates. -/
theorem baur_strassen_reverse_gradient {R : Type} [CommRing R] {n : Nat}
    (C : LinArithDAG R n) (hWF : C.WellFormed = true) :
    let G := gradCircuit C
    G.WellFormed = true ∧
    G.size ≤ 5 * C.size ∧
    G.multCost ≤ 3 * C.multCost ∧
    G.toMvPolyVec 0 = C.toMvPoly ∧
    (∀ i : Fin n, G.toMvPolyVec i.succ = MvPolynomial.pderiv i C.toMvPoly) ∧
    (C.HasNoSubSmul = true → G.HasNoSubSmul = true) := by
  have hWF' := hWF
  simp only [LinArithDAG.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF'
  have hinit_inv := gradInitState_inv hWF
  have hinit_der := gradInitState_derivInv hWF
  have hloop_inv := gradRevLoop_inv_and_cost hWF C.gates.length (Nat.le_refl _)
    (gradInitState C) hinit_inv
  have hloop_der := gradRevLoop_derivInv hWF C.gates.length (Nat.le_refl _)
    (gradInitState C) hinit_inv hinit_der
  set st := gradRevLoop C.gates C.gates.length (gradInitState C)
  have hinv : GradStateInv C 0 st := hloop_inv.1
  obtain ⟨ext, hext, hlen_ext, hmul_ext⟩ := hloop_inv.2
  have hC_pos : 1 ≤ C.gates.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hWF'.2
  have hsz_le : st.gates.length ≤ 5 * C.gates.length := by
    rw [hext, List.length_append]
    dsimp only [gradInitState]
    rw [List.length_append]
    simp only [List.length_cons, List.length_nil]
    split_ifs at hlen_ext <;> omega
  have hmul_le : countMulGates st.gates ≤ 3 * C.multCost := by
    rw [hext, countMulGates_append]
    dsimp only [gradInitState]
    rw [countMulGates_append]
    have hm0 : countMulGates
        ([LinArithGate.const (0 : R), LinArithGate.const (1 : R)] : List (LinArithGate R n)) =
        0 := rfl
    rw [hm0, Nat.add_zero]
    have htake : C.gates.take C.gates.length = C.gates := List.take_length
    rw [htake] at hmul_ext
    change countMulGates C.gates + countMulGates ext ≤ 3 * countMulGates C.gates
    omega
  refine ⟨?_, hsz_le, hmul_le, ?_, ?_, hinv.basic_pres⟩
  · simp only [gradCircuit, MultiOutLinArithDAG.WellFormed, Bool.and_eq_true,
      List.all_eq_true, List.mem_finRange, true_implies]
    refine ⟨hinv.valid, fun j => ?_⟩
    split_ifs
    · exact decide_eq_true (lt_of_lt_of_le hWF'.2 (pref_ext_len hinv.pref_ext))
    · cases hopt : st.inWires.getD (j.val - 1) none with
      | none => exact decide_eq_true hinv.zero_lt
      | some w => exact decide_eq_true (hinv.in_bnd (j.val - 1) w hopt)
  · dsimp only [gradCircuit, MultiOutLinArithDAG.toMvPolyVec, MultiOutLinArithDAG.evalRingVec]
    simp only [Fin.val_zero, ↓reduceIte]
    obtain ⟨pext, hpext⟩ := hinv.pref_ext
    rw [hpext]
    exact evalLinWires_getD_append_left MvPolynomial.C MvPolynomial.X C.gates pext hWF'.2
  · intro i
    dsimp only [gradCircuit, MultiOutLinArithDAG.toMvPolyVec, MultiOutLinArithDAG.evalRingVec]
    simp only [Fin.val_succ, Nat.add_sub_cancel]
    have hdi := hloop_der i
    simp only [Finset.range_zero, Finset.sum_empty, zero_add] at hdi
    rw [← hdi]
    cases hopt : st.inWires.getD i.val none with
    | none =>
        simp only [Option.getD_none, evalOptWire]
        have hz_val : (evalLinWires (R := R) MvPolynomial.C MvPolynomial.X st.gates).getD
            st.zeroWire 0 = 0 := by
          have hz_eq : st.zeroWire = C.gates.length := by
            clear hdi hinv hloop_inv hloop_der hinit_inv hinit_der
            have hloop_z : ∀ (t : Nat) (s : GradState R n),
                (gradRevLoop C.gates t s).zeroWire = s.zeroWire := fun t => by
              induction t with
              | zero => intro _; rfl
              | succ t ih =>
                  intro s
                  rw [gradRevLoop, ih]
                  dsimp only [gradRevStep]
                  cases s.adjWires.getD t none <;> try rfl
                  cases C.gates[t]? <;> try rfl
                  rename_i g
                  cases g <;> rfl
            exact hloop_z C.gates.length (gradInitState C)
          have hinit_pref : ∃ ext0, st.gates = (C.gates ++ [LinArithGate.const (0 : R)]) ++ ext0 := by
            obtain ⟨ext0, hex0, _, _⟩ := hloop_inv.2
            refine ⟨[LinArithGate.const (1 : R)] ++ ext0, ?_⟩
            rw [hex0]; dsimp only [gradInitState]; simp [List.append_assoc]
          obtain ⟨ext0, hex0⟩ := hinit_pref
          rw [hz_eq, hex0, evalLinWires_getD_append_left MvPolynomial.C MvPolynomial.X
            (C.gates ++ [LinArithGate.const (0 : R)]) ext0 (by simp), evalLinWires_getD_snoc_self]
          simp [LinArithGate.evalStep]
        exact hz_val
    | some w =>
        rfl

/-- **Pure `ArithDAG` Baur–Strassen Reverse-Mode Theorem (`baur_strassen_reverse_gradient_arithDAG`):**
Every well-formed `C : ArithDAG R n` compiles to a pure `ArithGate` multi-output DAG
`MultiOutArithDAG R n (n + 1)` computing `(C.toMvPoly, ∂_0 C.toMvPoly, ..., ∂_{n-1} C.toMvPoly)`
with `size ≤ 5 * C.size` and `multCost ≤ 3 * (LinArithDAG.ofArithDAG C).multCost`. -/
theorem baur_strassen_reverse_gradient_arithDAG {R : Type} [CommRing R] {n : Nat}
    (C : ArithDAG R n) (hWF : C.WellFormed) :
    let G := MultiOutArithDAG.ofMultiOutLin (gradCircuit (LinArithDAG.ofArithDAG C))
    G.WellFormed ∧
    G.size ≤ 5 * C.size ∧
    G.multCost ≤ 3 * (LinArithDAG.ofArithDAG C).multCost ∧
    G.toMvPolyVec 0 = C.toMvPoly ∧
    (∀ i : Fin n, G.toMvPolyVec i.succ = MvPolynomial.pderiv i C.toMvPoly) := by
  have hWF' : (LinArithDAG.ofArithDAG C).WellFormed = true :=
    (LinArithDAG.ofArithDAG_wellFormed C).mpr hWF
  have hbas : (LinArithDAG.ofArithDAG C).HasNoSubSmul = true :=
    LinArithDAG.ofArithDAG_hasNoSubSmul C
  have hbs := baur_strassen_reverse_gradient (LinArithDAG.ofArithDAG C) hWF'
  dsimp only at hbs
  have hsp := MultiOutArithDAG.ofMultiOutLin_spec hbs.1 (hbs.2.2.2.2.2 hbas)
  refine ⟨hsp.1, ?_, ?_, ?_, ?_⟩
  · rw [hsp.2.1]; simpa using hbs.2.1
  · rw [hsp.2.2.1]; exact hbs.2.2.1
  · rw [congrFun hsp.2.2.2 0, hbs.2.2.2.1, LinArithDAG.ofArithDAG_toMvPoly]
  · intro i
    rw [congrFun hsp.2.2.2 i.succ, hbs.2.2.2.2.1 i, LinArithDAG.ofArithDAG_toMvPoly]

/-! ## Section 3: Output Rescaling, Power-Sum Reduction, & Verified Example -/

/-- Append a layer of `m` scalar multiplications `c j • (G.outputs j)` to a multi-output circuit
`G`, adding at most `m` gates and `0` non-scalar multiplications. -/
def scaleOutputs {R : Type} {n m : Nat}
    (G : MultiOutLinArithDAG R n m) (c : Fin m → R) : MultiOutLinArithDAG R n m where
  gates   := G.gates ++ (List.finRange m).map fun j => .smul (c j) (G.outputs j)
  outputs := fun j => G.gates.length + j.val

/-- Specification of `scaleOutputs`: preserves `WellFormed`, increases `size` by `m`, adds `0`
to `multCost`, and scales each formal output polynomial by `MvPolynomial.C (c j)`. -/
theorem scaleOutputs_spec {R : Type} [CommRing R] {n m : Nat}
    (G : MultiOutLinArithDAG R n m) (hWF : G.WellFormed = true) (c : Fin m → R) :
    let S := scaleOutputs G c
    S.WellFormed = true ∧
    S.size = G.size + m ∧
    S.multCost = G.multCost ∧
    (∀ j : Fin m, S.toMvPolyVec j = MvPolynomial.C (c j) * G.toMvPolyVec j) := by
  have hWF' := hWF
  simp only [MultiOutLinArithDAG.WellFormed, Bool.and_eq_true, List.all_eq_true,
    List.mem_finRange, decide_eq_true_eq, true_implies] at hWF'
  have hmul_ext : countMulGates ((List.finRange m).map fun j =>
      (LinArithGate.smul (c j) (G.outputs j) : LinArithGate R n)) = 0 := by
    clear hWF hWF'
    induction List.finRange m with
    | nil => rfl
    | cons j xs ih => simp [countMulGates, LinArithGate.mulWeight, ih]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [scaleOutputs, MultiOutLinArithDAG.WellFormed, Bool.and_eq_true,
      List.all_eq_true, List.mem_finRange, true_implies]
    refine ⟨?_, fun j => ?_⟩
    · rw [linGatesValidFrom_append, hWF'.1, Bool.true_and]
      have h0 : ∀ j ∈ List.finRange m, G.outputs j < G.gates.length := fun j _ => hWF'.2 j
      have hsub : ∀ (k : Nat) (xs : List (Fin m)),
          (∀ j ∈ xs, G.outputs j < G.gates.length) →
          linGatesValidFrom (G.gates.length + k)
            (xs.map fun j => (LinArithGate.smul (c j) (G.outputs j) : LinArithGate R n)) =
            true := by
        intro k xs hxs
        induction xs generalizing k with
        | nil => rfl
        | cons j xs ih =>
            have hj := hxs j List.mem_cons_self
            simp only [List.map_cons, linGatesValidFrom, Bool.and_eq_true]
            refine ⟨by simp [LinArithGate.valid]; omega, ?_⟩
            rw [Nat.add_assoc]
            exact ih (k + 1) (fun j' hj' => hxs j' (List.mem_cons_of_mem j hj'))
      simpa using hsub 0 (List.finRange m) h0
    · simp [List.length_append, List.length_map, List.length_finRange]
  · simp [scaleOutputs, MultiOutLinArithDAG.size, List.length_append, List.length_map,
      List.length_finRange]
  · simp [scaleOutputs, MultiOutLinArithDAG.multCost, countMulGates_append, hmul_ext]
  · intro j
    dsimp only [scaleOutputs, MultiOutLinArithDAG.toMvPolyVec, MultiOutLinArithDAG.evalRingVec]
    set ext := (List.finRange m).map fun j => LinArithGate.smul (c j) (G.outputs j)
    have hj_len : j.val < ext.length := by simp [ext, j.isLt]
    have hsplit : ext = (ext.take j.val ++ [ext[j.val]'hj_len]) ++ ext.drop (j.val + 1) := by
      have htake : ext.take (j.val + 1) = ext.take j.val ++ [ext[j.val]'hj_len] :=
        List.take_succ_eq_append_getElem hj_len
      conv_lhs => rw [← List.take_append_drop (j.val + 1) ext, htake]
    have hj_take : (ext.take j.val).length = j.val :=
      List.length_take_of_le (by simp [ext, Nat.le_of_lt j.isLt])
    have hlt_pref : G.gates.length + j.val <
        (G.gates ++ (ext.take j.val ++ [ext[j.val]'hj_len])).length := by
      rw [List.length_append, List.length_append, List.length_singleton, hj_take]; omega
    conv_lhs => rw [hsplit]
    rw [show G.gates ++ ((ext.take j.val ++ [ext[j.val]'hj_len]) ++ ext.drop (j.val + 1)) =
      (G.gates ++ (ext.take j.val ++ [ext[j.val]'hj_len])) ++ ext.drop (j.val + 1) by
      simp [List.append_assoc]]
    rw [evalLinWires_getD_append_left MvPolynomial.C MvPolynomial.X _ _ hlt_pref]
    rw [show G.gates ++ (ext.take j.val ++ [ext[j.val]'hj_len]) =
      (G.gates ++ ext.take j.val) ++ [ext[j.val]'hj_len] by simp [List.append_assoc]]
    have hlen_pre : (G.gates ++ ext.take j.val).length = G.gates.length + j.val := by
      rw [List.length_append, hj_take]
    have hsnoc := evalLinWires_getD_snoc_self (R := R) MvPolynomial.C MvPolynomial.X
      (G.gates ++ ext.take j.val) (ext[j.val]'hj_len)
    rw [hlen_pre] at hsnoc
    rw [hsnoc]
    have helem : ext[j.val]'hj_len = LinArithGate.smul (c j) (G.outputs j) := by
      simp [ext]
    rw [helem]
    simp only [LinArithGate.evalStep]
    congr 1
    exact evalLinWires_getD_append_left MvPolynomial.C MvPolynomial.X G.gates (ext.take j.val)
      (hWF'.2 j)

/-- Restrict an `(n + 1)`-output gradient circuit to its `n` partial-derivative outputs
`(∂_0 f, ..., ∂_{n-1} f)`. -/
def dropFirstOutput {R : Type} {n : Nat}
    (G : MultiOutLinArithDAG R n (n + 1)) : MultiOutLinArithDAG R n n where
  gates   := G.gates
  outputs := fun i => G.outputs i.succ

/-- `dropFirstOutput` preserves well-formedness, size, and `multCost`. -/
theorem dropFirstOutput_spec {R : Type} [CommRing R] {n : Nat}
    (G : MultiOutLinArithDAG R n (n + 1)) (hWF : G.WellFormed = true) :
    (dropFirstOutput G).WellFormed = true ∧
    (dropFirstOutput G).size = G.size ∧
    (dropFirstOutput G).multCost = G.multCost ∧
    (∀ i : Fin n, (dropFirstOutput G).toMvPolyVec i = G.toMvPolyVec i.succ) := by
  simp only [MultiOutLinArithDAG.WellFormed, Bool.and_eq_true, List.all_eq_true,
    List.mem_finRange, decide_eq_true_eq, true_implies] at hWF ⊢
  refine ⟨⟨hWF.1, fun i => hWF.2 i.succ⟩, rfl, rfl, fun i => rfl⟩

/-- **Baur–Strassen Power-Sum to Monomial-Powers Reduction (`baur_strassen_powerSum_reduction`):**
Given any well-formed circuit `C : LinArithDAG R n` computing the degree-`(d + 1)` power sum
`∑ i : Fin n, X i ^ (d + 1)` over a `[CommRing R]` in which `(d + 1 : R)` has a multiplicative
inverse `inv`, constructs a well-formed `n`-output circuit computing `(X_0^d, ..., X_{n-1}^d)`
with `multCost ≤ 3 * C.multCost` and `size ≤ 5 * C.size + n`. -/
theorem baur_strassen_powerSum_reduction {R : Type} [CommRing R] {n d : Nat}
    (C : LinArithDAG R n) (hWF : C.WellFormed = true)
    (hpow : C.toMvPoly = ∑ i : Fin n, MvPolynomial.X i ^ (d + 1))
    (inv : R) (hinv : (d + 1 : R) * inv = 1) :
    ∃ G : MultiOutLinArithDAG R n n,
      G.WellFormed = true ∧
      G.size ≤ 5 * C.size + n ∧
      G.multCost ≤ 3 * C.multCost ∧
      (∀ i : Fin n, G.toMvPolyVec i = MvPolynomial.X i ^ d) := by
  have hbs := baur_strassen_reverse_gradient C hWF
  dsimp only at hbs
  have hd_spec := dropFirstOutput_spec (gradCircuit C) hbs.1
  set D := dropFirstOutput (gradCircuit C)
  have hscale := scaleOutputs_spec D hd_spec.1 (fun _ => inv)
  dsimp only at hscale
  refine ⟨scaleOutputs D (fun _ => inv), hscale.1, ?_, ?_, fun i => ?_⟩
  · rw [hscale.2.1, hd_spec.2.1]; omega
  · rw [hscale.2.2.1, hd_spec.2.2.1]; exact hbs.2.2.1
  · rw [hscale.2.2.2 i, hd_spec.2.2.2 i, hbs.2.2.2.2.1 i, hpow, map_sum]
    have hp : ∀ j : Fin n, MvPolynomial.pderiv i
        ((MvPolynomial.X j : MvPolynomial (Fin n) R) ^ (d + 1)) =
        if j = i then ((d + 1 : Nat) : MvPolynomial (Fin n) R) * MvPolynomial.X i ^ d else 0 := by
      intro j
      rw [MvPolynomial.pderiv_pow]
      simp only [Nat.add_sub_cancel]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    rw [Finset.sum_congr rfl (fun j _ => hp j)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hnat : ((d + 1 : Nat) : MvPolynomial (Fin n) R) =
        MvPolynomial.C ((d + 1 : Nat) : R) := (map_natCast MvPolynomial.C (d + 1)).symm
    rw [hnat]
    have hmul : MvPolynomial.C inv * (MvPolynomial.C ((d + 1 : Nat) : R) * MvPolynomial.X i ^ d) =
        MvPolynomial.C ((d + 1 : R) * inv) * MvPolynomial.X i ^ d := by
      rw [← mul_assoc, ← map_mul, mul_comm inv, Nat.cast_add, Nat.cast_one]
    rw [hmul, hinv, map_one, one_mul]

/-- Explicit sample circuit computing `X 0 * X 1 + X 0 * X 0` over `Int` in `2` variables. -/
def sampleQuadCirc : LinArithDAG Int 2 where
  gates := [.var 0, .var 1, .mul 0 1, .mul 0 0, .add 2 3]
  output := 4

/-- Verification of `gradCircuit sampleQuadCirc`: computable evaluation, size `≤ 5 * 5`, and
`multCost ≤ 3 * 2`, yielding `(X 0 * X 1 + X 0 ^ 2, X 1 + 2 * X 0, X 0)`. -/
theorem sampleQuadCirc_grad_verified :
    let G := gradCircuit sampleQuadCirc
    G.WellFormed = true ∧
    G.size ≤ 5 * sampleQuadCirc.size ∧
    G.multCost ≤ 3 * sampleQuadCirc.multCost ∧
    G.toMvPolyVec 0 = MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 ^ 2 ∧
    G.toMvPolyVec 1 = MvPolynomial.X 1 + 2 * MvPolynomial.X 0 ∧
    G.toMvPolyVec 2 = MvPolynomial.X 0 := by
  have hWF : sampleQuadCirc.WellFormed = true := by decide
  have hbs := baur_strassen_reverse_gradient sampleQuadCirc hWF
  dsimp only at hbs
  have hpoly : sampleQuadCirc.toMvPoly =
      MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 ^ 2 := by
    simp only [sampleQuadCirc, LinArithDAG.toMvPoly, LinArithDAG.evalRing, evalLinWires,
      List.foldl_cons, List.foldl_nil, LinArithGate.evalStep]
    simp [List.getD]
    ring
  refine ⟨hbs.1, hbs.2.1, hbs.2.2.1, hbs.2.2.2.1.trans hpoly, ?_, ?_⟩
  · have h1 := hbs.2.2.2.2.1 0
    change (gradCircuit sampleQuadCirc).toMvPolyVec 1 = _ at h1
    rw [h1, hpoly]
    simp only [map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), MvPolynomial.pderiv_pow]
    ring
  · have h2 := hbs.2.2.2.2.1 1
    change (gradCircuit sampleQuadCirc).toMvPolyVec 2 = _ at h2
    rw [h2, hpoly]
    simp only [map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), MvPolynomial.pderiv_pow]
    ring

end PNP.BaurStrassenReverseGradientCore
