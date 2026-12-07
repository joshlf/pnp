/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Fan-in-2 Arithmetic Circuits, Parallel Matrix Powering, and Parallel Triangular Inversion

This module constructs concrete, executable fan-in-2 arithmetic circuit DAGs (`ArithDAG K`,
`ArithCircuit K`, `VecCircuit K n`, `MatCircuit K m n`) with exact syntactic depth (`depthWire`),
exact gate count (`size`), and exact field evaluation (`evalWire`), and builds the four parallel
primitives underlying L. Csanky's `NC²` algorithm (*Fast parallel matrix inversion algorithms*,
*FOCS '75*, pp. 11–12, `doi:10.1109/sfcs.1975.14`):

1. **Balanced Sum Tree (`parSumTree`):**
   - Sums `m` wires in depth `≤ D + log2Ceil m` and at most `m + 1` gates (`m - 1` gates for
     `m ≥ 1`, `1` gate for `m = 0`), with zero variable-division gates.
2. **Parallel Rectangular & Square Matrix Multiplication (`parMatMul`):**
   - Multiplies `p × q` and `q × r` wire matrices in depth `≤ max D₁ D₂ + 1 + log2Ceil q` and
     at most `p * r * (2 * q + 1)` gates (for `n × n`, depth `1 + log2Ceil n` and size `O(n³)`).
3. **Parallel Matrix Powering (`parMatPow`):**
   - Computes all powers `A^1, A^2, ..., A^n` simultaneously by divide-and-conquer repeated
     doubling (`half = (m + 1) / 2`) in depth `≤ D + log2Ceil n * (1 + log2Ceil n)`
     (`≤ (log2Ceil n + 1)²` from depth-0 inputs) and at most `(n - 1) * n² * (2 * n + 1) ≤ 3 * n⁴`
     gates (`parMatPow_correct`, `parMatPow_depth_le`, `parMatPow_size_le`).
4. **Csanky's Divide-and-Conquer Parallel Triangular Inversion (`parTriInv`):**
   - Proves the exact block lower-triangular inversion identities (`blockTriInv_mul_eq_one`,
     `mul_blockTriInv_eq_one`) for `[[L₁, 0], [B, L₂]]` and `[[L₁⁻¹, 0], [-L₂⁻¹ B L₁⁻¹, L₂⁻¹]]`.
   - Builds `parTriInv` over arbitrary `n : ℕ` for lower-triangular matrices with known nonzero
     diagonal constants `d : Fin n → K`, using only `const`, `add`, `sub`, `mul`, and `divConst`
     (`NoVarDiv`), in depth `≤ D + 1 + log2Ceil n * (2 * log2Ceil n + 1)` (`O(log² n)`) and
     size `≤ 3 * n³` (`O(n³) ⊆ O(n⁴)`).
-/

namespace PNP.Csanky75ParallelMatPowAndTriCore

open Finset Matrix

/-! ## Section 1: Ceiling Base-2 Logarithm Helpers -/

/-- Ceiling base-2 logarithm `⌈log₂ n⌉`, defined via Mathlib's `Nat.clog 2 n`. -/
abbrev log2Ceil (n : ℕ) : ℕ := Nat.clog 2 n

/-- `log2Ceil 0 = 0`. -/
@[simp]
theorem log2Ceil_zero : log2Ceil 0 = 0 := Nat.clog_zero_right 2

/-- `log2Ceil 1 = 0`. -/
@[simp]
theorem log2Ceil_one : log2Ceil 1 = 0 := Nat.clog_one_right 2

/-- Monotonicity of `log2Ceil`. -/
theorem log2Ceil_mono {a b : ℕ} (h : a ≤ b) : log2Ceil a ≤ log2Ceil b :=
  Nat.clog_mono_right 2 h

/-- Exact halving recurrence: for `m ≥ 2`, `log2Ceil ((m + 1) / 2) + 1 = log2Ceil m`. -/
theorem log2Ceil_half_add_one {m : ℕ} (hm : 2 ≤ m) :
    log2Ceil ((m + 1) / 2) + 1 = log2Ceil m := by
  have h1 : 1 < m := by omega
  have hrec := Nat.clog_of_one_lt (b := 2) (n := m) (by decide) h1
  simpa using hrec.symm

/-- For `m ≥ 2`, `log2Ceil m ≥ 1`. -/
theorem one_le_log2Ceil {m : ℕ} (hm : 2 ≤ m) : 1 ≤ log2Ceil m := by
  rw [← log2Ceil_half_add_one hm]
  omega

/-- For `m ≥ 2`, `log2Ceil (m / 2) + 1 ≤ log2Ceil m`. -/
theorem log2Ceil_div_two_add_one_le {m : ℕ} (hm : 2 ≤ m) :
    log2Ceil (m / 2) + 1 ≤ log2Ceil m := by
  have hle : m / 2 ≤ (m + 1) / 2 := by omega
  have hmono := log2Ceil_mono hle
  rw [← log2Ceil_half_add_one hm]
  omega

/-! ## Section 2: Concrete Fan-in-2 Arithmetic Circuit DAGs -/

/-- A single fan-in-2 arithmetic gate over a scalar type `K`, referencing earlier wires by index.
The `divConst` gate divides by a fixed scalar constant; `div` is reserved for an optional final
variable-denominator normalization layer (`NoVarDiv` rules out `div` gates). -/
inductive ArithGate (K : Type) : Type
  | const (c : K)
  | input (idx : ℕ)
  | add (lhs rhs : ℕ)
  | sub (lhs rhs : ℕ)
  | mul (lhs rhs : ℕ)
  | divConst (wire : ℕ) (denom : K)
  | div (num den : ℕ)
  deriving DecidableEq, Repr

/-- A fan-in-2 arithmetic circuit DAG stored in reverse topological order: the head gate has wire
index `tail.length`, so prepending new gates preserves the indices, values, and depths of all
previously constructed wires. -/
abbrev ArithDAG (K : Type) : Type := List (ArithGate K)

/-- Wire handles representing an `m × n` matrix of outputs inside an `ArithDAG`. -/
abbrev MatWires (m n : ℕ) : Type := Fin m → Fin n → ℕ

/-- Evaluate a single gate given the input environment `env` and an oracle `val` for earlier wires. -/
def evalGate {K : Type} [Field K] (env : ℕ → K) (val : ℕ → K) : ArithGate K → K
  | .const c => c
  | .input idx => env idx
  | .add a b => val a + val b
  | .sub a b => val a - val b
  | .mul a b => val a * val b
  | .divConst a d => val a / d
  | .div a b => val a / val b

/-- Syntactic depth of a single gate given the depths `dep` of earlier wires. -/
def depthGate {K : Type} (dep : ℕ → ℕ) : ArithGate K → ℕ
  | .const _ => 0
  | .input _ => 0
  | .add a b => max (dep a) (dep b) + 1
  | .sub a b => max (dep a) (dep b) + 1
  | .mul a b => max (dep a) (dep b) + 1
  | .divConst a _ => dep a + 1
  | .div a b => max (dep a) (dep b) + 1

/-- Linear-time evaluation of all wires in an `ArithDAG`, returned in reverse wire order. -/
def evalAll {K : Type} [Field K] (env : ℕ → K) : ArithDAG K → List K
  | [] => []
  | g :: rest =>
    let prev := evalAll env rest
    let get (w : ℕ) : K := prev.getD (rest.length - 1 - w) 0
    evalGate env get g :: prev

/-- Linear-time computation of syntactic depths for all wires in an `ArithDAG`. -/
def depthAll {K : Type} : ArithDAG K → List ℕ
  | [] => []
  | g :: rest =>
    let prev := depthAll rest
    let get (w : ℕ) : ℕ := prev.getD (rest.length - 1 - w) 0
    depthGate get g :: prev

/-- Value of wire `w` in `dag` under input assignment `env`. -/
def evalWire {K : Type} [Field K] (dag : ArithDAG K) (env : ℕ → K) (w : ℕ) : K :=
  (evalAll env dag).getD (dag.length - 1 - w) 0

/-- Exact syntactic depth of wire `w` in `dag`. -/
def depthWire {K : Type} (dag : ArithDAG K) (w : ℕ) : ℕ :=
  (depthAll dag).getD (dag.length - 1 - w) 0

/-- Evaluate an `m × n` wire matrix in `dag` under `env`. -/
def evalMat {K : Type} [Field K] {m n : ℕ} (dag : ArithDAG K) (env : ℕ → K)
    (W : MatWires m n) : Matrix (Fin m) (Fin n) K :=
  Matrix.of fun i j => evalWire dag env (W i j)

/-- A gate is well-formed at wire count `n` if all referenced wires are `< n` and any `divConst`
denominator is nonzero. -/
def WellFormedGate {K : Type} [Zero K] (n : ℕ) : ArithGate K → Prop
  | .const _ => True
  | .input _ => True
  | .add a b => a < n ∧ b < n
  | .sub a b => a < n ∧ b < n
  | .mul a b => a < n ∧ b < n
  | .divConst a d => a < n ∧ d ≠ 0
  | .div a b => a < n ∧ b < n

/-- A gate uses no variable-denominator `div` instruction (only `const`, `input`, `add`, `sub`,
`mul`, and nonzero `divConst`). -/
def NoVarDivGate {K : Type} [Zero K] : ArithGate K → Prop
  | .const _ => True
  | .input _ => True
  | .add _ _ => True
  | .sub _ _ => True
  | .mul _ _ => True
  | .divConst _ d => d ≠ 0
  | .div _ _ => False

/-- Topological well-formedness of an `ArithDAG`. -/
def WellFormed {K : Type} [Zero K] : ArithDAG K → Prop
  | [] => True
  | g :: rest => WellFormedGate rest.length g ∧ WellFormed rest

/-- An `ArithDAG` uses no variable-denominator `div` gates anywhere. -/
def NoVarDiv {K : Type} [Zero K] : ArithDAG K → Prop
  | [] => True
  | g :: rest => NoVarDivGate g ∧ NoVarDiv rest

/-- `Extends d₁ d₂` states that `d₂` was obtained from `d₁` purely by prepending new gates. -/
def Extends {K : Type} (d₁ d₂ : ArithDAG K) : Prop :=
  ∃ extra : List (ArithGate K), d₂ = extra ++ d₁

/-- Reflexivity of `Extends`. -/
theorem Extends.refl {K : Type} (d : ArithDAG K) : Extends d d := ⟨[], rfl⟩

/-- Transitivity of `Extends`. -/
theorem Extends.trans {K : Type} {d₁ d₂ d₃ : ArithDAG K}
    (h₁₂ : Extends d₁ d₂) (h₂₃ : Extends d₂ d₃) : Extends d₁ d₃ := by
  rcases h₁₂ with ⟨e₁, rfl⟩
  rcases h₂₃ with ⟨e₂, rfl⟩
  exact ⟨e₂ ++ e₁, by rw [List.append_assoc]⟩

/-- Prepending a single gate yields an extension. -/
theorem Extends.cons {K : Type} (g : ArithGate K) (d : ArithDAG K) : Extends d (g :: d) :=
  ⟨[g], rfl⟩

/-- An extended DAG has at least as many gates as the original DAG. -/
theorem Extends.length_le {K : Type} {d₁ d₂ : ArithDAG K} (h : Extends d₁ d₂) :
    d₁.length ≤ d₂.length := by
  rcases h with ⟨extra, rfl⟩
  simp

/-- Prepending a gate preserves `evalWire` on all existing wires `w < d.length`. -/
theorem evalWire_cons_of_lt {K : Type} [Field K] (g : ArithGate K) (d : ArithDAG K)
    (env : ℕ → K) {w : ℕ} (hw : w < d.length) :
    evalWire (g :: d) env w = evalWire d env w := by
  have hidx : (g :: d).length - 1 - w = (d.length - 1 - w) + 1 := by
    simp only [List.length_cons]
    omega
  change (evalAll env (g :: d)).getD ((g :: d).length - 1 - w) 0 =
    (evalAll env d).getD (d.length - 1 - w) 0
  rw [hidx]
  rfl

/-- Evaluating the newly pushed head gate at index `d.length`. -/
theorem evalWire_cons_self {K : Type} [Field K] (g : ArithGate K) (d : ArithDAG K)
    (env : ℕ → K) :
    evalWire (g :: d) env d.length = evalGate env (evalWire d env) g := by
  have hidx : (g :: d).length - 1 - d.length = 0 := by
    simp only [List.length_cons]
    omega
  change (evalAll env (g :: d)).getD ((g :: d).length - 1 - d.length) 0 = _
  rw [hidx]
  rfl

/-- Any DAG extension preserves `evalWire` on every previously existing wire. -/
theorem evalWire_extends {K : Type} [Field K] {d₁ d₂ : ArithDAG K} (h : Extends d₁ d₂)
    {env : ℕ → K} {w : ℕ} (hw : w < d₁.length) :
    evalWire d₂ env w = evalWire d₁ env w := by
  rcases h with ⟨extra, rfl⟩
  induction extra with
  | nil => rfl
  | cons g rest ih =>
    have hlt : w < (rest ++ d₁).length := by
      simp only [List.length_append]
      omega
    rw [List.cons_append, evalWire_cons_of_lt g (rest ++ d₁) env hlt, ih]

/-- Prepending a gate preserves `depthWire` on all existing wires `w < d.length`. -/
theorem depthWire_cons_of_lt {K : Type} (g : ArithGate K) (d : ArithDAG K)
    {w : ℕ} (hw : w < d.length) :
    depthWire (g :: d) w = depthWire d w := by
  have hidx : (g :: d).length - 1 - w = (d.length - 1 - w) + 1 := by
    simp only [List.length_cons]
    omega
  change (depthAll (g :: d)).getD ((g :: d).length - 1 - w) 0 =
    (depthAll d).getD (d.length - 1 - w) 0
  rw [hidx]
  rfl

/-- Syntactic depth of the newly pushed head gate at index `d.length`. -/
theorem depthWire_cons_self {K : Type} (g : ArithGate K) (d : ArithDAG K) :
    depthWire (g :: d) d.length = depthGate (depthWire d) g := by
  have hidx : (g :: d).length - 1 - d.length = 0 := by
    simp only [List.length_cons]
    omega
  change (depthAll (g :: d)).getD ((g :: d).length - 1 - d.length) 0 = _
  rw [hidx]
  rfl

/-- Any DAG extension preserves `depthWire` on every previously existing wire. -/
theorem depthWire_extends {K : Type} {d₁ d₂ : ArithDAG K} (h : Extends d₁ d₂)
    {w : ℕ} (hw : w < d₁.length) :
    depthWire d₂ w = depthWire d₁ w := by
  rcases h with ⟨extra, rfl⟩
  induction extra with
  | nil => rfl
  | cons g rest ih =>
    have hlt : w < (rest ++ d₁).length := by
      simp only [List.length_append]
      omega
    rw [List.cons_append, depthWire_cons_of_lt g (rest ++ d₁) hlt, ih]

/-- A packaged single-output fan-in-2 arithmetic circuit over `K`. -/
structure ArithCircuit (K : Type) where
  -- Underlying gate DAG in reverse topological order.
  dag : ArithDAG K
  -- Wire index of the scalar output.
  output : ℕ

/-- Gate count (size) of an `ArithCircuit`. -/
def ArithCircuit.size {K : Type} (C : ArithCircuit K) : ℕ := C.dag.length

/-- Syntactic depth of an `ArithCircuit`. -/
def ArithCircuit.depth {K : Type} (C : ArithCircuit K) : ℕ := depthWire C.dag C.output

/-- Field evaluation of an `ArithCircuit`. -/
def ArithCircuit.eval {K : Type} [Field K] (C : ArithCircuit K) (env : ℕ → K) : K :=
  evalWire C.dag env C.output

/-- A packaged `n`-output vector fan-in-2 arithmetic circuit over `K`. -/
structure VecCircuit (K : Type) (n : ℕ) where
  -- Underlying gate DAG in reverse topological order.
  dag : ArithDAG K
  -- Wire indices of the `n` outputs.
  outputs : Fin n → ℕ

/-- Gate count (size) of a `VecCircuit`. -/
def VecCircuit.size {K : Type} {n : ℕ} (C : VecCircuit K n) : ℕ := C.dag.length

/-- Syntactic depth (maximum over all `n` output wires) of a `VecCircuit`. -/
def VecCircuit.depth {K : Type} {n : ℕ} (C : VecCircuit K n) : ℕ :=
  Finset.univ.sup fun i => depthWire C.dag (C.outputs i)

/-- Field evaluation of a `VecCircuit`. -/
def VecCircuit.eval {K : Type} [Field K] {n : ℕ} (C : VecCircuit K n) (env : ℕ → K) : Fin n → K :=
  fun i => evalWire C.dag env (C.outputs i)

/-- A packaged `m × n` matrix-output fan-in-2 arithmetic circuit over `K`. -/
structure MatCircuit (K : Type) (m n : ℕ) where
  -- Underlying gate DAG in reverse topological order.
  dag : ArithDAG K
  -- Wire indices of the `m × n` matrix outputs.
  outputs : MatWires m n

/-- Gate count (size) of a `MatCircuit`. -/
def MatCircuit.size {K : Type} {m n : ℕ} (C : MatCircuit K m n) : ℕ := C.dag.length

/-- Syntactic depth (maximum over all `m × n` output wires) of a `MatCircuit`. -/
def MatCircuit.depth {K : Type} {m n : ℕ} (C : MatCircuit K m n) : ℕ :=
  Finset.univ.sup fun p : Fin m × Fin n => depthWire C.dag (C.outputs p.1 p.2)

/-- Field evaluation of a `MatCircuit`. -/
def MatCircuit.eval {K : Type} [Field K] {m n : ℕ} (C : MatCircuit K m n) (env : ℕ → K) :
    Matrix (Fin m) (Fin n) K :=
  evalMat C.dag env C.outputs

/-! ## Section 3: Reusable Indexed DAG Builder (`buildFin`) -/

/-- Thread an `ArithDAG` through an indexed family of builders `f : Fin k → ArithDAG K → α × ArithDAG K`. -/
def buildFin {K α : Type} :
    (k : ℕ) → (Fin k → ArithDAG K → α × ArithDAG K) → ArithDAG K → (Fin k → α) × ArithDAG K
  | 0, _, dag => (Fin.elim0, dag)
  | k + 1, f, dag =>
    let (prev, dag₁) := buildFin k (fun i => f i.castSucc) dag
    let (last, dag₂) := f (Fin.last k) dag₁
    (Fin.snoc prev last, dag₂)

/-- Generic specification theorem for `buildFin`: preserves `Extends`, `WellFormed`, `NoVarDiv`,
adds at most `k * stepSize` gates, and establishes any extension-monotone property `P i` on every
output `i : Fin k`. -/
theorem buildFin_spec {K α : Type} [Zero K] (k stepSize : ℕ)
    (f : Fin k → ArithDAG K → α × ArithDAG K)
    (P : Fin k → α → ArithDAG K → Prop)
    (dag : ArithDAG K) (hwf : WellFormed dag) (hnvd : NoVarDiv dag)
    (hmono : ∀ i a d₁ d₂, Extends d₁ d₂ → P i a d₁ → P i a d₂)
    (hstep : ∀ (i : Fin k) (d : ArithDAG K),
      Extends dag d → WellFormed d → NoVarDiv d →
      let r := f i d
      Extends d r.2 ∧ WellFormed r.2 ∧ NoVarDiv r.2 ∧
        r.2.length ≤ d.length + stepSize ∧ P i r.1 r.2) :
    let res := buildFin k f dag
    Extends dag res.2 ∧ WellFormed res.2 ∧ NoVarDiv res.2 ∧
      res.2.length ≤ dag.length + k * stepSize ∧ ∀ i : Fin k, P i (res.1 i) res.2 := by
  induction k with
  | zero =>
    exact ⟨Extends.refl dag, hwf, hnvd, by simp [buildFin], fun i => Fin.elim0 i⟩
  | succ k ih =>
    dsimp only [buildFin]
    have hprev := ih (fun i => f i.castSucc) (fun i => P i.castSucc)
      (fun i a d₁ d₂ hex hp => hmono i.castSucc a d₁ d₂ hex hp)
      (fun i d hexd hwd hnd => hstep i.castSucc d hexd hwd hnd)
    set r₁ := buildFin k (fun i => f i.castSucc) dag
    obtain ⟨hex₁, hwf₁, hnvd₁, hlen₁, hP₁⟩ := hprev
    have hlast := hstep (Fin.last k) r₁.2 hex₁ hwf₁ hnvd₁
    set r₂ := f (Fin.last k) r₁.2
    obtain ⟨hex₂, hwf₂, hnvd₂, hlen₂, hP₂⟩ := hlast
    refine ⟨hex₁.trans hex₂, hwf₂, hnvd₂, ?_, ?_⟩
    · calc r₂.2.length ≤ r₁.2.length + stepSize := hlen₂
        _ ≤ dag.length + k * stepSize + stepSize := by omega
        _ = dag.length + (k + 1) * stepSize := by ring
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa [Fin.snoc_last] using hP₂
      · intro j
        simpa [Fin.snoc_castSucc] using hmono j.castSucc (r₁.1 j) r₁.2 r₂.2 hex₂ (hP₁ j)

/-- Sum of `List.ofFn f` equals `∑ i : Fin q, f i`. -/
theorem list_sum_ofFn {M : Type*} [AddCommMonoid M] :
    ∀ {q : ℕ} (f : Fin q → M), (List.ofFn f).sum = ∑ i : Fin q, f i
  | 0, _ => by simp
  | q + 1, f => by
    rw [List.ofFn_succ, List.sum_cons, list_sum_ofFn (fun i => f i.succ), Fin.sum_univ_succ]

/-! ## Section 4: Balanced Sum Tree (`parSumTree`) -/

/-- One parallel pairwise addition layer over a list of wires (carrying an unpaired tail wire
unchanged). -/
def parSumLayer {K : Type} : List ℕ → ArithDAG K → List ℕ × ArithDAG K
  | [], dag => ([], dag)
  | [w], dag => ([w], dag)
  | w₁ :: w₂ :: rest, dag =>
    let w := dag.length
    let dag₁ := ArithGate.add w₁ w₂ :: dag
    let (ws', dag₂) := parSumLayer rest dag₁
    (w :: ws', dag₂)

/-- Output wire count of `parSumLayer` is `(ws.length + 1) / 2`. -/
theorem parSumLayer_length {K : Type} :
    ∀ (ws : List ℕ) (dag : ArithDAG K),
      (parSumLayer ws dag).1.length = (ws.length + 1) / 2
  | [], _ => rfl
  | [_], _ => by simp [parSumLayer]
  | w₁ :: w₂ :: rest, dag => by
    simp only [parSumLayer, List.length_cons]
    have ih := parSumLayer_length rest (ArithGate.add w₁ w₂ :: dag)
    omega

/-- Exact specification of a single `parSumLayer` pass: preserves extensions, well-formedness,
division-freeness, exact sum conservation (`dag'.length + ws'.length = dag.length + ws.length`),
exact algebraic sum, and increments maximum depth by at most `1`. -/
theorem parSumLayer_spec {K : Type} [Field K] :
    ∀ (ws : List ℕ) (dag : ArithDAG K) (env : ℕ → K) (D : ℕ),
      WellFormed dag → NoVarDiv dag →
      (∀ w ∈ ws, w < dag.length ∧ depthWire dag w ≤ D) →
      let res := parSumLayer ws dag
      Extends dag res.2 ∧ WellFormed res.2 ∧ NoVarDiv res.2 ∧
        res.2.length + res.1.length = dag.length + ws.length ∧
        (∀ w ∈ res.1, w < res.2.length ∧ depthWire res.2 w ≤ D + 1) ∧
        (res.1.map (evalWire res.2 env)).sum = (ws.map (evalWire dag env)).sum
  | [], dag, _, _, hwf, hnvd, _ => by
    exact ⟨Extends.refl dag, hwf, hnvd, by simp [parSumLayer], by simp [parSumLayer],
      by simp [parSumLayer]⟩
  | [w], dag, _, _, hwf, hnvd, hws => by
    obtain ⟨hw, hd⟩ := hws w (List.mem_singleton_self w)
    dsimp only [parSumLayer]
    refine ⟨Extends.refl dag, hwf, hnvd, by simp, ?_, by simp⟩
    intro u hu
    rw [List.mem_singleton] at hu
    subst hu
    exact ⟨hw, by omega⟩
  | w₁ :: w₂ :: rest, dag, env, D, hwf, hnvd, hws => by
    obtain ⟨hw₁, hd₁⟩ := hws w₁ (by simp)
    obtain ⟨hw₂, hd₂⟩ := hws w₂ (by simp)
    let g : ArithGate K := ArithGate.add w₁ w₂
    let dag₁ : ArithDAG K := g :: dag
    have hwf₁ : WellFormed dag₁ := ⟨⟨hw₁, hw₂⟩, hwf⟩
    have hnvd₁ : NoVarDiv dag₁ := ⟨trivial, hnvd⟩
    have hrest : ∀ w ∈ rest, w < dag₁.length ∧ depthWire dag₁ w ≤ D := by
      intro w hw
      obtain ⟨hlt, hd⟩ := hws w (by simp [hw])
      refine ⟨by simp [dag₁]; omega, ?_⟩
      rwa [depthWire_cons_of_lt g dag hlt]
    have ih := parSumLayer_spec rest dag₁ env D hwf₁ hnvd₁ hrest
    rcases hres : parSumLayer rest dag₁ with ⟨ws', dag₂⟩
    rw [hres] at ih
    dsimp only at ih
    obtain ⟨hex, hwf₂, hnvd₂, hsz, hbd, hsum⟩ := ih
    have hex_full : Extends dag dag₂ := (Extends.cons g dag).trans hex
    have hw_lt₁ : dag.length < dag₁.length := by simp [dag₁]
    have hw_lt₂ : dag.length < dag₂.length := lt_of_lt_of_le hw_lt₁ hex.length_le
    have hdepth_new : depthWire dag₂ dag.length ≤ D + 1 := by
      rw [depthWire_extends hex hw_lt₁, depthWire_cons_self, depthGate]
      omega
    have heval_new : evalWire dag₂ env dag.length =
        evalWire dag env w₁ + evalWire dag env w₂ := by
      rw [evalWire_extends hex hw_lt₁, evalWire_cons_self, evalGate]
    have hsum_rest : (rest.map (evalWire dag₁ env)).sum = (rest.map (evalWire dag env)).sum := by
      congr 1
      apply List.map_congr_left
      intro w hw
      exact evalWire_cons_of_lt g dag env (hws w (by simp [hw])).1
    have hstep : parSumLayer (w₁ :: w₂ :: rest) dag = (dag.length :: ws', dag₂) := by
      simp only [parSumLayer]
      change (let p := parSumLayer rest dag₁; (dag.length :: p.1, p.2)) = _
      rw [hres]
    rw [hstep]
    refine ⟨hex_full, hwf₂, hnvd₂, ?_, ?_, ?_⟩
    · have hlen1 : dag₁.length = dag.length + 1 := rfl
      simp only [List.length_cons] at hsz ⊢
      omega
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact ⟨hw_lt₂, hdepth_new⟩
      · exact hbd u hu'
    · simp only [List.map_cons, List.sum_cons, heval_new, hsum, hsum_rest, add_assoc]

/-- Balanced binary-tree parallel summation of a list of wires `ws` in `dag`. -/
def parSumTree {K : Type} [Zero K] : List ℕ → ArithDAG K → ℕ × ArithDAG K
  | [], dag => (dag.length, ArithGate.const 0 :: dag)
  | [w], dag => (w, dag)
  | w₁ :: w₂ :: rest, dag =>
    let p := parSumLayer (w₁ :: w₂ :: rest) dag
    parSumTree p.1 p.2
termination_by ws => ws.length
decreasing_by
  have h := parSumLayer_length (w₁ :: w₂ :: rest) dag
  simp only [List.length_cons] at h ⊢
  omega

/-- Complete correctness, depth (`≤ D + log2Ceil ws.length`), and size (`≤ dag.length + ws.length`,
or `+ 1` for empty lists) theorem for `parSumTree`. -/
theorem parSumTree_spec {K : Type} [Field K] :
    ∀ (ws : List ℕ) (dag : ArithDAG K) (env : ℕ → K) (D : ℕ),
      WellFormed dag → NoVarDiv dag →
      (∀ w ∈ ws, w < dag.length ∧ depthWire dag w ≤ D) →
      let res := parSumTree ws dag
      Extends dag res.2 ∧ WellFormed res.2 ∧ NoVarDiv res.2 ∧
        res.1 < res.2.length ∧
        depthWire res.2 res.1 ≤ D + log2Ceil ws.length ∧
        res.2.length ≤ dag.length + (if ws.isEmpty then 1 else ws.length - 1) ∧
        evalWire res.2 env res.1 = (ws.map (evalWire dag env)).sum
  | [], dag, env, D, hwf, hnvd, _ => by
    rw [parSumTree]
    refine ⟨Extends.cons _ dag, ⟨trivial, hwf⟩, ⟨trivial, hnvd⟩, by simp, ?_, by simp, ?_⟩
    · rw [depthWire_cons_self, depthGate]
      omega
    · rw [evalWire_cons_self, evalGate]
      simp
  | [w], dag, env, D, hwf, hnvd, hws => by
    rw [parSumTree]
    obtain ⟨hw, hd⟩ := hws w (List.mem_singleton_self w)
    refine ⟨Extends.refl dag, hwf, hnvd, hw, ?_, by simp, by simp⟩
    simp only [List.length_singleton, log2Ceil_one, add_zero]
    exact hd
  | w₁ :: w₂ :: rest, dag, env, D, hwf, hnvd, hws => by
    have hlayer := parSumLayer_spec (w₁ :: w₂ :: rest) dag env D hwf hnvd hws
    rcases hlay : parSumLayer (w₁ :: w₂ :: rest) dag with ⟨ws', dag₁⟩
    rw [hlay] at hlayer
    dsimp only at hlayer
    obtain ⟨hex₁, hwf₁, hnvd₁, hsz₁, hbd₁, hsum₁⟩ := hlayer
    have hlen_lay : ws'.length = ((w₁ :: w₂ :: rest).length + 1) / 2 := by
      have h := parSumLayer_length (w₁ :: w₂ :: rest) dag
      rwa [hlay] at h
    have hpos_lay : 1 ≤ ws'.length := by
      simp only [List.length_cons] at hlen_lay
      omega
    have hne_lay : ws'.isEmpty = false := by
      cases ws' with
      | nil => simp at hpos_lay
      | cons _ _ => rfl
    have ih := parSumTree_spec ws' dag₁ env (D + 1) hwf₁ hnvd₁ hbd₁
    rcases hres : parSumTree ws' dag₁ with ⟨outW, dag₂⟩
    rw [hres] at ih
    dsimp only at ih
    obtain ⟨hex₂, hwf₂, hnvd₂, hlt₂, hdep₂, hsz₂, heval₂⟩ := ih
    have hge2 : 2 ≤ (w₁ :: w₂ :: rest).length := by simp
    have hlog : log2Ceil ws'.length + 1 = log2Ceil (w₁ :: w₂ :: rest).length := by
      rw [hlen_lay]
      exact log2Ceil_half_add_one hge2
    have hrec_eq : parSumTree (w₁ :: w₂ :: rest) dag = (outW, dag₂) := by
      rw [parSumTree]
      rw [hlay]
      exact hres
    rw [hrec_eq]
    dsimp only
    refine ⟨hex₁.trans hex₂, hwf₂, hnvd₂, hlt₂, ?_, ?_, ?_⟩
    · omega
    · simp only [hne_lay, Bool.false_eq_true, ↓reduceIte] at hsz₂
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      omega
    · rw [heval₂, hsum₁]
termination_by ws => ws.length
decreasing_by
  have h := parSumLayer_length (w₁ :: w₂ :: rest) dag
  rw [hlay] at h
  simp only [List.length_cons] at h ⊢
  omega

/-- Simplified size corollary for `parSumTree`: always adds at most `ws.length + 1` gates
(and `≤ 2 * ws.length` whenever `ws.length ≥ 1`). -/
theorem parSumTree_size_le {K : Type} [Field K] (ws : List ℕ) (dag : ArithDAG K)
    (env : ℕ → K) (D : ℕ) (hwf : WellFormed dag) (hnvd : NoVarDiv dag)
    (hws : ∀ w ∈ ws, w < dag.length ∧ depthWire dag w ≤ D) :
    (parSumTree ws dag).2.length ≤ dag.length + ws.length + 1 := by
  have h := (parSumTree_spec ws dag env D hwf hnvd hws).2.2.2.2.2.1
  split_ifs at h <;> omega

/-! ## Section 5: Parallel Matrix Multiplication (`parMatMul`) and Negation (`parMatNeg`) -/

/-- Parallel inner product of two length-`q` wire vectors in depth `1 + log2Ceil q` and at most
`2 * q + 1` gates. -/
def parDot {K : Type} [Zero K] (q : ℕ) (u v : Fin q → ℕ) (dag : ArithDAG K) :
    ℕ × ArithDAG K :=
  let (prods, dag₁) := buildFin q (fun j d => (d.length, ArithGate.mul (u j) (v j) :: d)) dag
  parSumTree (List.ofFn prods) dag₁

/-- Exact correctness, depth (`≤ D + 1 + log2Ceil q`), and size (`≤ dag.length + 2 * q + 1`)
specification of `parDot`. -/
theorem parDot_spec {K : Type} [Field K] (q : ℕ) (u v : Fin q → ℕ) (dag : ArithDAG K)
    (env : ℕ → K) (D : ℕ) (hwf : WellFormed dag) (hnvd : NoVarDiv dag)
    (hu : ∀ j, u j < dag.length ∧ depthWire dag (u j) ≤ D)
    (hv : ∀ j, v j < dag.length ∧ depthWire dag (v j) ≤ D) :
    let res := parDot q u v dag
    Extends dag res.2 ∧ WellFormed res.2 ∧ NoVarDiv res.2 ∧
      res.1 < res.2.length ∧
      depthWire res.2 res.1 ≤ D + 1 + log2Ceil q ∧
      res.2.length ≤ dag.length + 2 * q + 1 ∧
      evalWire res.2 env res.1 = ∑ j : Fin q, evalWire dag env (u j) * evalWire dag env (v j) := by
  have hprods := buildFin_spec q 1
    (fun j d => (d.length, ArithGate.mul (u j) (v j) :: d))
    (fun j w d => w < d.length ∧ depthWire d w ≤ D + 1 ∧
      evalWire d env w = evalWire dag env (u j) * evalWire dag env (v j))
    dag hwf hnvd
    (fun j w d₁ d₂ hex ⟨hlt, hdep, hev⟩ =>
      ⟨lt_of_lt_of_le hlt hex.length_le,
        by rwa [depthWire_extends hex hlt], by rwa [evalWire_extends hex hlt]⟩)
    (fun j d hexd hwd hnd => by
      have huj : u j < d.length := lt_of_lt_of_le (hu j).1 hexd.length_le
      have hvj : v j < d.length := lt_of_lt_of_le (hv j).1 hexd.length_le
      refine ⟨Extends.cons _ d, ⟨⟨huj, hvj⟩, hwd⟩, ⟨trivial, hnd⟩, by simp, by simp, ?_, ?_⟩
      · rw [depthWire_cons_self, depthGate,
          depthWire_extends hexd (hu j).1, depthWire_extends hexd (hv j).1]
        have := (hu j).2
        have := (hv j).2
        omega
      · rw [evalWire_cons_self, evalGate,
          evalWire_extends hexd (hu j).1, evalWire_extends hexd (hv j).1])
  rcases hp : buildFin q (fun j d => (d.length, ArithGate.mul (u j) (v j) :: d)) dag with ⟨prods, dag₁⟩
  rw [hp] at hprods
  dsimp only at hprods
  obtain ⟨hex₁, hwf₁, hnvd₁, hlen₁, hP₁⟩ := hprods
  have hmem : ∀ w ∈ List.ofFn prods, w < dag₁.length ∧ depthWire dag₁ w ≤ D + 1 := by
    intro w hw
    rw [List.mem_ofFn] at hw
    rcases hw with ⟨j, rfl⟩
    exact ⟨(hP₁ j).1, (hP₁ j).2.1⟩
  have htree := parSumTree_spec (List.ofFn prods) dag₁ env (D + 1) hwf₁ hnvd₁ hmem
  rcases hres : parSumTree (List.ofFn prods) dag₁ with ⟨outW, dag₂⟩
  rw [hres] at htree
  dsimp only at htree
  obtain ⟨hex₂, hwf₂, hnvd₂, hlt₂, hdep₂, hsz₂, heval₂⟩ := htree
  have hlen_ofFn : (List.ofFn prods).length = q := List.length_ofFn
  have hdot_eq : parDot q u v dag = (outW, dag₂) := by
    unfold parDot
    rw [hp]
    exact hres
  rw [hdot_eq]
  dsimp only
  refine ⟨hex₁.trans hex₂, hwf₂, hnvd₂, hlt₂, ?_, ?_, ?_⟩
  · rw [hlen_ofFn] at hdep₂
    exact hdep₂
  · have hsz' : dag₂.length ≤ dag₁.length + q + 1 := by
      rw [hlen_ofFn] at hsz₂
      split_ifs at hsz₂ <;> omega
    have hq1 : q * 1 = q := Nat.mul_one q
    omega
  · rw [heval₂, List.map_ofFn, list_sum_ofFn]
    apply Finset.sum_congr rfl
    intro j _
    exact (hP₁ j).2.2

/-- Parallel rectangular matrix multiplication `parMatMul p q r A B dag`, computing the `p × r`
product of `p × q` wire matrix `A` and `q × r` wire matrix `B` in depth `1 + log2Ceil q` and
at most `p * r * (2 * q + 1)` gates. -/
def parMatMul {K : Type} [Zero K] (p q r : ℕ) (A : MatWires p q) (B : MatWires q r)
    (dag : ArithDAG K) : MatWires p r × ArithDAG K :=
  buildFin p
    (fun i d =>
      buildFin r (fun k d' => parDot q (fun j => A i j) (fun j => B j k) d') d)
    dag

/-- Complete specification of rectangular `parMatMul`: exact matrix product `evalMat A * evalMat B`,
depth `≤ D + 1 + log2Ceil q`, and size `≤ dag.length + p * r * (2 * q + 1)`. -/
theorem parMatMul_spec {K : Type} [Field K] (p q r : ℕ) (A : MatWires p q) (B : MatWires q r)
    (dag : ArithDAG K) (env : ℕ → K) (D : ℕ) (hwf : WellFormed dag) (hnvd : NoVarDiv dag)
    (hA : ∀ i j, A i j < dag.length ∧ depthWire dag (A i j) ≤ D)
    (hB : ∀ j k, B j k < dag.length ∧ depthWire dag (B j k) ≤ D) :
    let res := parMatMul p q r A B dag
    Extends dag res.2 ∧ WellFormed res.2 ∧ NoVarDiv res.2 ∧
      (∀ i k, res.1 i k < res.2.length ∧ depthWire res.2 (res.1 i k) ≤ D + 1 + log2Ceil q) ∧
      res.2.length ≤ dag.length + p * r * (2 * q + 1) ∧
      evalMat res.2 env res.1 = evalMat dag env A * evalMat dag env B := by
  have houter := buildFin_spec p (r * (2 * q + 1))
    (fun i d =>
      buildFin r (fun k d' => parDot q (fun j => A i j) (fun j => B j k) d') d)
    (fun i row d => ∀ k : Fin r,
      row k < d.length ∧ depthWire d (row k) ≤ D + 1 + log2Ceil q ∧
      evalWire d env (row k) = (evalMat dag env A * evalMat dag env B) i k)
    dag hwf hnvd
    (fun i row d₁ d₂ hex hrow k =>
      ⟨lt_of_lt_of_le (hrow k).1 hex.length_le,
        by rw [depthWire_extends hex (hrow k).1]; exact (hrow k).2.1,
        by rw [evalWire_extends hex (hrow k).1]; exact (hrow k).2.2⟩)
    (fun i d hexd hwd hnd => by
      have hinner := buildFin_spec r (2 * q + 1)
        (fun k d' => parDot q (fun j => A i j) (fun j => B j k) d')
        (fun k w d' => w < d'.length ∧ depthWire d' w ≤ D + 1 + log2Ceil q ∧
          evalWire d' env w = (evalMat dag env A * evalMat dag env B) i k)
        d hwd hnd
        (fun k w d₁ d₂ hex ⟨hlt, hdep, hev⟩ =>
          ⟨lt_of_lt_of_le hlt hex.length_le,
            by rwa [depthWire_extends hex hlt], by rwa [evalWire_extends hex hlt]⟩)
        (fun k d' hexd' hwd' hnd' => by
          have hex_all : Extends dag d' := hexd.trans hexd'
          have hdot := parDot_spec q (fun j => A i j) (fun j => B j k) d' env D hwd' hnd'
            (fun j => ⟨lt_of_lt_of_le (hA i j).1 hex_all.length_le,
              by rw [depthWire_extends hex_all (hA i j).1]; exact (hA i j).2⟩)
            (fun j => ⟨lt_of_lt_of_le (hB j k).1 hex_all.length_le,
              by rw [depthWire_extends hex_all (hB j k).1]; exact (hB j k).2⟩)
          obtain ⟨hex'', hwf'', hnvd'', hlt'', hdep'', hsz'', hev''⟩ := hdot
          refine ⟨hex'', hwf'', hnvd'', by omega, hlt'', hdep'', ?_⟩
          rw [hev'', Matrix.mul_apply]
          apply Finset.sum_congr rfl
          intro j _
          rw [evalWire_extends hex_all (hA i j).1, evalWire_extends hex_all (hB j k).1]
          rfl)
      exact hinner)
  obtain ⟨hex, hwf', hnvd', hsz, hrows⟩ := houter
  refine ⟨hex, hwf', hnvd', fun i k => ⟨(hrows i k).1, (hrows i k).2.1⟩, ?_, ?_⟩
  · have hassoc : p * (r * (2 * q + 1)) = p * r * (2 * q + 1) := (Nat.mul_assoc _ _ _).symm
    rwa [hassoc] at hsz
  · ext i k
    exact (hrows i k).2.2

/-- Parallel entrywise negation of a `p × q` wire matrix in depth `+ 1` and `p * q + 1` gates. -/
def parMatNeg {K : Type} [Zero K] (p q : ℕ) (A : MatWires p q) (dag : ArithDAG K) :
    MatWires p q × ArithDAG K :=
  let zWire := dag.length
  let dag₀ := ArithGate.const 0 :: dag
  buildFin p
    (fun i d =>
      buildFin q (fun j d' => (d'.length, ArithGate.sub zWire (A i j) :: d')) d)
    dag₀

/-- Exact specification of `parMatNeg`: evaluates to `-evalMat dag env A`, increases depth by at
most `1`, and adds at most `p * q + 1` gates. -/
theorem parMatNeg_spec {K : Type} [Field K] (p q : ℕ) (A : MatWires p q) (dag : ArithDAG K)
    (env : ℕ → K) (D : ℕ) (hwf : WellFormed dag) (hnvd : NoVarDiv dag)
    (hA : ∀ i j, A i j < dag.length ∧ depthWire dag (A i j) ≤ D) :
    let res := parMatNeg p q A dag
    Extends dag res.2 ∧ WellFormed res.2 ∧ NoVarDiv res.2 ∧
      (∀ i j, res.1 i j < res.2.length ∧ depthWire res.2 (res.1 i j) ≤ D + 1) ∧
      res.2.length ≤ dag.length + p * q + 1 ∧
      evalMat res.2 env res.1 = -evalMat dag env A := by
  let zWire : ℕ := dag.length
  let dag₀ : ArithDAG K := ArithGate.const 0 :: dag
  have hex₀ : Extends dag dag₀ := Extends.cons _ dag
  have hwf₀ : WellFormed dag₀ := ⟨trivial, hwf⟩
  have hnvd₀ : NoVarDiv dag₀ := ⟨trivial, hnvd⟩
  have hz_lt : zWire < dag₀.length := by simp [dag₀, zWire]
  have hz_dep : depthWire dag₀ zWire = 0 := by
    rw [depthWire_cons_self, depthGate]
  have hz_ev : evalWire dag₀ env zWire = 0 := by
    rw [evalWire_cons_self, evalGate]
  have houter := buildFin_spec p q
    (fun i d =>
      buildFin q (fun j d' => (d'.length, ArithGate.sub zWire (A i j) :: d')) d)
    (fun i row d => ∀ j : Fin q,
      row j < d.length ∧ depthWire d (row j) ≤ D + 1 ∧
      evalWire d env (row j) = -(evalMat dag env A i j))
    dag₀ hwf₀ hnvd₀
    (fun i row d₁ d₂ hex hrow j =>
      ⟨lt_of_lt_of_le (hrow j).1 hex.length_le,
        by rw [depthWire_extends hex (hrow j).1]; exact (hrow j).2.1,
        by rw [evalWire_extends hex (hrow j).1]; exact (hrow j).2.2⟩)
    (fun i d hexd hwd hnd => by
      have hinner := buildFin_spec q 1
        (fun j d' => (d'.length, ArithGate.sub zWire (A i j) :: d'))
        (fun j w d' => w < d'.length ∧ depthWire d' w ≤ D + 1 ∧
          evalWire d' env w = -(evalMat dag env A i j))
        d hwd hnd
        (fun j w d₁ d₂ hex ⟨hlt, hdep, hev⟩ =>
          ⟨lt_of_lt_of_le hlt hex.length_le,
            by rwa [depthWire_extends hex hlt], by rwa [evalWire_extends hex hlt]⟩)
        (fun j d' hexd' hwd' hnd' => by
          have hex_d0 : Extends dag₀ d' := hexd.trans hexd'
          have hex_all : Extends dag d' := hex₀.trans hex_d0
          have hz' : zWire < d'.length := lt_of_lt_of_le hz_lt hex_d0.length_le
          have hAj' : A i j < d'.length := lt_of_lt_of_le (hA i j).1 hex_all.length_le
          refine ⟨Extends.cons _ d', ⟨⟨hz', hAj'⟩, hwd'⟩, ⟨trivial, hnd'⟩, by simp, by simp, ?_, ?_⟩
          · rw [depthWire_cons_self, depthGate,
              depthWire_extends hex_d0 hz_lt, hz_dep,
              depthWire_extends hex_all (hA i j).1]
            have := (hA i j).2
            omega
          · rw [evalWire_cons_self, evalGate,
              evalWire_extends hex_d0 hz_lt, hz_ev,
              evalWire_extends hex_all (hA i j).1, zero_sub]
            rfl)
      simpa [Nat.mul_one] using hinner)
  obtain ⟨hex₁, hwf₁, hnvd₁, hsz₁, hrows⟩ := houter
  dsimp only [parMatNeg]
  refine ⟨hex₀.trans hex₁, hwf₁, hnvd₁, fun i j => ⟨(hrows i j).1, (hrows i j).2.1⟩, ?_, ?_⟩
  · dsimp only [zWire, dag₀] at hsz₁
    simp only [List.length_cons] at hsz₁
    omega
  · ext i j
    exact (hrows i j).2.2

/-! ## Section 6: Parallel Matrix Powering (`parMatPow`) -/

/-- Recursive divide-and-conquer parallel computation of all powers `A^1, A^2, ..., A^m` (`m ≥ 1`):
splits at `half = (m + 1) / 2`, recursively builds `A^1..A^half`, and computes `A^{half + j}` for
all `1 ≤ j ≤ m - half` simultaneously as `A^half * A^j`. -/
def parMatPowAux {K : Type} [Zero K] (n : ℕ) (A : MatWires n n) :
    (m : ℕ) → 1 ≤ m → ArithDAG K → (Fin m → MatWires n n) × ArithDAG K
  | m, hm, dag =>
    if h1 : m = 1 then
      (fun _ => A, dag)
    else
      let half := (m + 1) / 2
      let (low, dag₁) := parMatPowAux n A half (by omega) dag
      let (high, dag₂) :=
        buildFin (m - half)
          (fun j d =>
            parMatMul n n n (low ⟨half - 1, by omega⟩) (low ⟨j.val, by omega⟩) d)
          dag₁
      let out : Fin m → MatWires n n := fun k =>
        if hk : k.val < half then low ⟨k.val, hk⟩
        else high ⟨k.val - half, by omega⟩
      (out, dag₂)
termination_by m => m
decreasing_by omega

/-- Complete specification of `parMatPowAux`: computes `M^1, ..., M^m` simultaneously in depth
`≤ D + log2Ceil m * (1 + log2Ceil n)` and at most `(m - 1) * (n * n * (2 * n + 1))` gates. -/
theorem parMatPowAux_spec {K : Type} [Field K] (n : ℕ) (A : MatWires n n) :
    ∀ (m : ℕ) (hm : 1 ≤ m) (dag : ArithDAG K) (env : ℕ → K) (D : ℕ),
      WellFormed dag → NoVarDiv dag →
      (∀ i j, A i j < dag.length ∧ depthWire dag (A i j) ≤ D) →
      let res := parMatPowAux n A m hm dag
      Extends dag res.2 ∧ WellFormed res.2 ∧ NoVarDiv res.2 ∧
        (∀ (k : Fin m) (i j : Fin n),
          res.1 k i j < res.2.length ∧
          depthWire res.2 (res.1 k i j) ≤ D + log2Ceil m * (1 + log2Ceil n)) ∧
        res.2.length ≤ dag.length + (m - 1) * (n * n * (2 * n + 1)) ∧
        ∀ (k : Fin m), evalMat res.2 env (res.1 k) = (evalMat dag env A) ^ (k.val + 1)
  | m, hm, dag, env, D, hwf, hnvd, hA => by
    unfold parMatPowAux
    by_cases h1 : m = 1
    · simp only [h1, ↓reduceDIte]
      subst h1
      refine ⟨Extends.refl dag, hwf, hnvd, ?_, by simp, ?_⟩
      · intro k i j
        simp only [log2Ceil_one, zero_mul, add_zero]
        exact hA i j
      · intro k
        simp
    · simp only [h1, ↓reduceDIte]
      let half := (m + 1) / 2
      have hge2 : 2 ≤ m := by omega
      have hhalf_ge1 : 1 ≤ half := by omega
      have hih := parMatPowAux_spec n A half hhalf_ge1 dag env D hwf hnvd hA
      rcases hlow : parMatPowAux n A half hhalf_ge1 dag with ⟨low, dag₁⟩
      rw [hlow] at hih
      dsimp only at hih
      obtain ⟨hex₁, hwf₁, hnvd₁, hbd₁, hsz₁, hev₁⟩ := hih
      let D₁ := D + log2Ceil half * (1 + log2Ceil n)
      have hlog : log2Ceil half + 1 = log2Ceil m := log2Ceil_half_add_one hge2
      have hD₂ : D₁ + 1 + log2Ceil n = D + log2Ceil m * (1 + log2Ceil n) := by
        dsimp only [D₁]
        rw [← hlog]
        ring
      have hhigh := buildFin_spec (m - half) (n * n * (2 * n + 1))
        (fun j d =>
          parMatMul n n n (low ⟨half - 1, by omega⟩) (low ⟨j.val, by omega⟩) d)
        (fun j M d =>
          (∀ i r, M i r < d.length ∧ depthWire d (M i r) ≤ D + log2Ceil m * (1 + log2Ceil n)) ∧
          evalMat d env M = (evalMat dag env A) ^ (half + j.val + 1))
        dag₁ hwf₁ hnvd₁
        (fun j M d₁ d₂ hex ⟨hM, hevM⟩ => by
          refine ⟨fun i r => ⟨lt_of_lt_of_le (hM i r).1 hex.length_le,
            by rw [depthWire_extends hex (hM i r).1]; exact (hM i r).2⟩, ?_⟩
          rw [← hevM]
          ext i r
          exact evalWire_extends hex (hM i r).1)
        (fun j d hexd hwd hnd => by
          have hmul := parMatMul_spec n n n
            (low ⟨half - 1, by omega⟩) (low ⟨j.val, by omega⟩) d env D₁ hwd hnd
            (fun i r => ⟨lt_of_lt_of_le (hbd₁ ⟨half - 1, by omega⟩ i r).1 hexd.length_le,
              by rw [depthWire_extends hexd (hbd₁ ⟨half - 1, by omega⟩ i r).1]
                 exact (hbd₁ ⟨half - 1, by omega⟩ i r).2⟩)
            (fun i r => ⟨lt_of_lt_of_le (hbd₁ ⟨j.val, by omega⟩ i r).1 hexd.length_le,
              by rw [depthWire_extends hexd (hbd₁ ⟨j.val, by omega⟩ i r).1]
                 exact (hbd₁ ⟨j.val, by omega⟩ i r).2⟩)
          obtain ⟨hex'', hwf'', hnvd'', hbd'', hsz'', hev''⟩ := hmul
          refine ⟨hex'', hwf'', hnvd'', hsz'', ?_, ?_⟩
          · intro i r
            refine ⟨(hbd'' i r).1, ?_⟩
            have hdep := (hbd'' i r).2
            omega
          · have hleft : evalMat d env (low ⟨half - 1, by omega⟩) =
                (evalMat dag env A) ^ half := by
              have hcongr : evalMat d env (low ⟨half - 1, by omega⟩) =
                  evalMat dag₁ env (low ⟨half - 1, by omega⟩) := by
                ext i r
                exact evalWire_extends hexd (hbd₁ ⟨half - 1, by omega⟩ i r).1
              rw [hcongr, hev₁ ⟨half - 1, by omega⟩]
              congr 1
              dsimp only
              omega
            have hright : evalMat d env (low ⟨j.val, by omega⟩) =
                (evalMat dag env A) ^ (j.val + 1) := by
              have hcongr : evalMat d env (low ⟨j.val, by omega⟩) =
                  evalMat dag₁ env (low ⟨j.val, by omega⟩) := by
                ext i r
                exact evalWire_extends hexd (hbd₁ ⟨j.val, by omega⟩ i r).1
              rw [hcongr, hev₁ ⟨j.val, by omega⟩]
            rw [hev'', hleft, hright, ← pow_add, Nat.add_assoc])
      rcases hhi : buildFin (m - half)
        (fun j d =>
          parMatMul n n n (low ⟨half - 1, by omega⟩) (low ⟨j.val, by omega⟩) d)
        dag₁ with ⟨high, dag₂⟩
      rw [hhi] at hhigh
      dsimp only at hhigh
      obtain ⟨hex₂, hwf₂, hnvd₂, hsz₂, hP₂⟩ := hhigh
      dsimp only
      refine ⟨hex₁.trans hex₂, hwf₂, hnvd₂, ?_, ?_, ?_⟩
      · intro k i j
        by_cases hk : k.val < (m + 1) / 2
        · simp only [hk, ↓reduceDIte]
          have hlt := (hbd₁ ⟨k.val, hk⟩ i j).1
          refine ⟨lt_of_lt_of_le hlt hex₂.length_le, ?_⟩
          rw [depthWire_extends hex₂ hlt]
          have hdep := (hbd₁ ⟨k.val, hk⟩ i j).2
          have hmono : log2Ceil half ≤ log2Ceil m := by omega
          have hmul_le : log2Ceil half * (1 + log2Ceil n) ≤ log2Ceil m * (1 + log2Ceil n) :=
            Nat.mul_le_mul_right _ hmono
          omega
        · simp only [hk, ↓reduceDIte]
          exact (hP₂ ⟨k.val - half, by omega⟩).1 i j
      · have hcombine : (half - 1) + (m - half) = m - 1 := by omega
        calc dag₂.length
            ≤ dag₁.length + (m - half) * (n * n * (2 * n + 1)) := hsz₂
          _ ≤ dag.length + (half - 1) * (n * n * (2 * n + 1)) +
              (m - half) * (n * n * (2 * n + 1)) := by omega
          _ = dag.length + ((half - 1) + (m - half)) * (n * n * (2 * n + 1)) := by ring
          _ = dag.length + (m - 1) * (n * n * (2 * n + 1)) := by rw [hcombine]
      · intro k
        by_cases hk : k.val < (m + 1) / 2
        · simp only [hk, ↓reduceDIte]
          have hcongr : evalMat dag₂ env (low ⟨k.val, hk⟩) =
              evalMat dag₁ env (low ⟨k.val, hk⟩) := by
            ext i j
            exact evalWire_extends hex₂ (hbd₁ ⟨k.val, hk⟩ i j).1
          rw [hcongr, hev₁ ⟨k.val, hk⟩]
        · simp only [hk, ↓reduceDIte]
          rw [(hP₂ ⟨k.val - half, by omega⟩).2]
          congr 1
          dsimp only
          omega
termination_by m => m
decreasing_by omega

/-- Parallel computation of all `n` matrix powers `A^1, A^2, ..., A^n` simultaneously for any
dimension `n : ℕ`. -/
def parMatPow {K : Type} [Zero K] :
    (n : ℕ) → MatWires n n → ArithDAG K → (Fin n → MatWires n n) × ArithDAG K
  | 0, _, dag => (Fin.elim0, dag)
  | n + 1, A, dag => parMatPowAux (n + 1) A (n + 1) (Nat.succ_pos n) dag

/-- Exact correctness of `parMatPow`: wire matrix `k : Fin n` evaluates to `(evalMat dag env A)^(k+1)`. -/
theorem parMatPow_correct {K : Type} [Field K] :
    ∀ (n : ℕ) (A : MatWires n n) (dag : ArithDAG K) (env : ℕ → K) (D : ℕ),
      WellFormed dag → NoVarDiv dag →
      (∀ i j, A i j < dag.length ∧ depthWire dag (A i j) ≤ D) →
      let res := parMatPow n A dag
      Extends dag res.2 ∧ WellFormed res.2 ∧ NoVarDiv res.2 ∧
        (∀ k i j, res.1 k i j < res.2.length) ∧
        ∀ k : Fin n, evalMat res.2 env (res.1 k) = (evalMat dag env A) ^ (k.val + 1)
  | 0, _, dag, _, _, hwf, hnvd, _ =>
    ⟨Extends.refl dag, hwf, hnvd, fun k => Fin.elim0 k, fun k => Fin.elim0 k⟩
  | n + 1, A, dag, env, D, hwf, hnvd, hA => by
    have hs := parMatPowAux_spec (n + 1) A (n + 1) (Nat.succ_pos n) dag env D hwf hnvd hA
    exact ⟨hs.1, hs.2.1, hs.2.2.1, fun k i j => (hs.2.2.2.1 k i j).1, hs.2.2.2.2.2⟩

/-- Depth bound for `parMatPow`: `depth ≤ D + log2Ceil n * (1 + log2Ceil n) ≤ D + (log2Ceil n + 1)²`. -/
theorem parMatPow_depth_le {K : Type} [Field K] :
    ∀ (n : ℕ) (A : MatWires n n) (dag : ArithDAG K) (D : ℕ),
      WellFormed dag → NoVarDiv dag →
      (∀ i j, A i j < dag.length ∧ depthWire dag (A i j) ≤ D) →
      let res := parMatPow n A dag
      ∀ (k : Fin n) (i j : Fin n),
        depthWire res.2 (res.1 k i j) ≤ D + log2Ceil n * (1 + log2Ceil n) ∧
        depthWire res.2 (res.1 k i j) ≤ D + (log2Ceil n + 1) ^ 2
  | 0, _, _, _, _, _, _ => by
    dsimp only
    intro k
    exact Fin.elim0 k
  | n + 1, A, dag, D, hwf, hnvd, hA => by
    dsimp only [parMatPow]
    have hs := parMatPowAux_spec (n + 1) A (n + 1) (Nat.succ_pos n) dag (fun _ => 0) D hwf hnvd hA
    intro k i j
    have hd := (hs.2.2.2.1 k i j).2
    exact ⟨hd, by nlinarith⟩

/-- Polynomial size bound for `parMatPow`: adds at most `(n - 1) * n² * (2 * n + 1) ≤ 3 * n⁴` gates. -/
theorem parMatPow_size_le {K : Type} [Field K] :
    ∀ (n : ℕ) (A : MatWires n n) (dag : ArithDAG K) (D : ℕ),
      WellFormed dag → NoVarDiv dag →
      (∀ i j, A i j < dag.length ∧ depthWire dag (A i j) ≤ D) →
      (parMatPow n A dag).2.length ≤ dag.length + 3 * n ^ 4
  | 0, _, dag, _, _, _, _ => by simp [parMatPow]
  | n + 1, A, dag, D, hwf, hnvd, hA => by
    have hs :=
      (parMatPowAux_spec (n + 1) A (n + 1) (Nat.succ_pos n) dag (fun _ => 0) D hwf hnvd hA).2.2.2.2.1
    have hpoly : ((n + 1) - 1) * ((n + 1) * (n + 1) * (2 * (n + 1) + 1)) ≤ 3 * (n + 1) ^ 4 := by
      have h1 : (n + 1) - 1 ≤ n + 1 := Nat.sub_le (n + 1) 1
      have h2 : 2 * (n + 1) + 1 ≤ 3 * (n + 1) := by omega
      calc ((n + 1) - 1) * ((n + 1) * (n + 1) * (2 * (n + 1) + 1))
          ≤ (n + 1) * ((n + 1) * (n + 1) * (3 * (n + 1))) :=
            Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ h2)
        _ = 3 * (n + 1) ^ 4 := by ring
    change (parMatPowAux (n + 1) A (n + 1) (Nat.succ_pos n) dag).2.length ≤ _
    omega

/-! ## Section 7: Block Lower-Triangular Inversion and Csanky's `parTriInv` -/

/-- **Algebraic Block Lower-Triangular Right-Inverse Identity:**
For any invertible lower-triangular block matrix `[[L₁, 0], [B, L₂]]`,
`[[L₁, 0], [B, L₂]] * [[L₁⁻¹, 0], [-L₂⁻¹ B L₁⁻¹, L₂⁻¹]] = I`. -/
theorem blockTriInv_mul_eq_one {m₁ m₂ R : Type*} [Fintype m₁] [Fintype m₂]
    [DecidableEq m₁] [DecidableEq m₂] [CommRing R]
    (L₁ L₁_inv : Matrix m₁ m₁ R) (L₂ L₂_inv : Matrix m₂ m₂ R) (B : Matrix m₂ m₁ R)
    (h₁ : L₁ * L₁_inv = 1) (h₂ : L₂ * L₂_inv = 1) :
    Matrix.fromBlocks L₁ 0 B L₂ *
      Matrix.fromBlocks L₁_inv 0 (-(L₂_inv * B * L₁_inv)) L₂_inv = 1 := by
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1
  · simp [h₁]
  · simp
  · calc B * L₁_inv + L₂ * -(L₂_inv * B * L₁_inv)
        = B * L₁_inv - (L₂ * L₂_inv) * (B * L₁_inv) := by
          simp only [Matrix.mul_neg, sub_eq_add_neg, Matrix.mul_assoc]
      _ = 0 := by rw [h₂, Matrix.one_mul, sub_self]
  · simp [h₂]

/-- **Algebraic Block Lower-Triangular Left-Inverse Identity:**
`[[L₁⁻¹, 0], [-L₂⁻¹ B L₁⁻¹, L₂⁻¹]] * [[L₁, 0], [B, L₂]] = I`. -/
theorem mul_blockTriInv_eq_one {m₁ m₂ R : Type*} [Fintype m₁] [Fintype m₂]
    [DecidableEq m₁] [DecidableEq m₂] [CommRing R]
    (L₁ L₁_inv : Matrix m₁ m₁ R) (L₂ L₂_inv : Matrix m₂ m₂ R) (B : Matrix m₂ m₁ R)
    (h₁ : L₁_inv * L₁ = 1) (h₂ : L₂_inv * L₂ = 1) :
    Matrix.fromBlocks L₁_inv 0 (-(L₂_inv * B * L₁_inv)) L₂_inv *
      Matrix.fromBlocks L₁ 0 B L₂ = 1 := by
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1
  · simp [h₁]
  · simp
  · calc -(L₂_inv * B * L₁_inv) * L₁ + L₂_inv * B
        = -(L₂_inv * B * (L₁_inv * L₁)) + L₂_inv * B := by
          simp only [Matrix.neg_mul, Matrix.mul_assoc]
      _ = 0 := by rw [h₁, Matrix.mul_one, neg_add_cancel]
  · simp [h₂]

/-- Helper equivalence splitting `Fin n` into `Fin m₁ ⊕ Fin m₂` when `m₁ + m₂ = n`. -/
private def finSplitEquiv {m₁ m₂ n : ℕ} (h : m₁ + m₂ = n) : Fin m₁ ⊕ Fin m₂ ≃ Fin n :=
  finSumFinEquiv.trans (finCongr h)

/-- Helper lifting a `fromBlocks` inverse equation on `Fin m₁ ⊕ Fin m₂` back to `Fin n`. -/
private theorem reindex_blockTriInv_eq_one {K : Type*} [CommRing K] {m₁ m₂ n : ℕ}
    (h : m₁ + m₂ = n) (M N : Matrix (Fin n) (Fin n) K)
    (L₁ L₁_inv : Matrix (Fin m₁) (Fin m₁) K)
    (L₂ L₂_inv : Matrix (Fin m₂) (Fin m₂) K)
    (B : Matrix (Fin m₂) (Fin m₁) K)
    (hM : M = Matrix.reindex (finSplitEquiv h) (finSplitEquiv h) (Matrix.fromBlocks L₁ 0 B L₂))
    (hN : N = Matrix.reindex (finSplitEquiv h) (finSplitEquiv h)
      (Matrix.fromBlocks L₁_inv 0 (-(L₂_inv * B * L₁_inv)) L₂_inv))
    (h₁r : L₁ * L₁_inv = 1) (h₂r : L₂ * L₂_inv = 1)
    (h₁l : L₁_inv * L₁ = 1) (h₂l : L₂_inv * L₂ = 1) :
    M * N = 1 ∧ N * M = 1 := by
  rw [hM, hN]
  constructor
  · rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      blockTriInv_mul_eq_one L₁ L₁_inv L₂ L₂_inv B h₁r h₂r,
      Matrix.submatrix_one_equiv]
  · rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      mul_blockTriInv_eq_one L₁ L₁_inv L₂ L₂_inv B h₁l h₂l,
      Matrix.submatrix_one_equiv]

/-- Helper expressing any `Fin n` matrix as a `fromBlocks` reindex when its four quadrants match. -/
private theorem mat_eq_reindex_fromBlocks {K : Type*} {m₁ m₂ n : ℕ} (h : m₁ + m₂ = n)
    (M : Matrix (Fin n) (Fin n) K)
    (A : Matrix (Fin m₁) (Fin m₁) K) (B : Matrix (Fin m₁) (Fin m₂) K)
    (C : Matrix (Fin m₂) (Fin m₁) K) (D : Matrix (Fin m₂) (Fin m₂) K)
    (h11 : ∀ (i : Fin m₁) (j : Fin m₁), M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = A i j)
    (h12 : ∀ (i : Fin m₁) (j : Fin m₂), M ⟨i.val, by omega⟩ ⟨m₁ + j.val, by omega⟩ = B i j)
    (h21 : ∀ (i : Fin m₂) (j : Fin m₁), M ⟨m₁ + i.val, by omega⟩ ⟨j.val, by omega⟩ = C i j)
    (h22 : ∀ (i : Fin m₂) (j : Fin m₂),
      M ⟨m₁ + i.val, by omega⟩ ⟨m₁ + j.val, by omega⟩ = D i j) :
    M = Matrix.reindex (finSplitEquiv h) (finSplitEquiv h) (Matrix.fromBlocks A B C D) := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  let e := finSplitEquiv h
  have he_left : ∀ a : Fin m₁, e.symm ⟨a.val, by omega⟩ = Sum.inl a := fun a => by
    apply e.injective
    ext
    simp [e, finSplitEquiv]
  have he_right : ∀ b : Fin m₂, e.symm ⟨m₁ + b.val, by omega⟩ = Sum.inr b := fun b => by
    apply e.injective
    ext
    simp [e, finSplitEquiv]
  by_cases hi : i.val < m₁
  · let a₁ : Fin m₁ := ⟨i.val, hi⟩
    have hi_eq : i = ⟨a₁.val, by omega⟩ := rfl
    have hei : e.symm i = Sum.inl a₁ := by
      rw [hi_eq]; exact he_left a₁
    by_cases hj : j.val < m₁
    · let b₁ : Fin m₁ := ⟨j.val, hj⟩
      have hj_eq : j = ⟨b₁.val, by omega⟩ := rfl
      have hej : e.symm j = Sum.inl b₁ := by
        rw [hj_eq]; exact he_left b₁
      rw [hei, hej, Matrix.fromBlocks_apply₁₁]
      exact h11 a₁ b₁
    · let b₂ : Fin m₂ := ⟨j.val - m₁, by omega⟩
      have hj_eq : j = ⟨m₁ + b₂.val, by omega⟩ := by
        ext; dsimp [b₂]; omega
      have hej : e.symm j = Sum.inr b₂ := by
        rw [hj_eq]; exact he_right b₂
      rw [hei, hej, Matrix.fromBlocks_apply₁₂, hj_eq]
      exact h12 a₁ b₂
  · let a₂ : Fin m₂ := ⟨i.val - m₁, by omega⟩
    have hi_eq : i = ⟨m₁ + a₂.val, by omega⟩ := by
      ext; dsimp [a₂]; omega
    have hei : e.symm i = Sum.inr a₂ := by
      rw [hi_eq]; exact he_right a₂
    by_cases hj : j.val < m₁
    · let b₁ : Fin m₁ := ⟨j.val, hj⟩
      have hj_eq : j = ⟨b₁.val, by omega⟩ := rfl
      have hej : e.symm j = Sum.inl b₁ := by
        rw [hj_eq]; exact he_left b₁
      rw [hei, hej, Matrix.fromBlocks_apply₂₁, hi_eq]
      exact h21 a₂ b₁
    · let b₂ : Fin m₂ := ⟨j.val - m₁, by omega⟩
      have hj_eq : j = ⟨m₁ + b₂.val, by omega⟩ := by
        ext; dsimp [b₂]; omega
      have hej : e.symm j = Sum.inr b₂ := by
        rw [hj_eq]; exact he_right b₂
      rw [hei, hej, Matrix.fromBlocks_apply₂₂, hi_eq, hj_eq]
      exact h22 a₂ b₂

/-- **Csanky's Divide-and-Conquer Parallel Triangular Matrix Inversion Circuit (`parTriInv`):**
Given a lower-triangular `n × n` wire matrix `L` with known nonzero diagonal constants
`d : Fin n → K`, builds an `O(log² n)`-depth, `O(n³)`-size division-free (`NoVarDiv`) circuit
computing `L⁻¹`. -/
def parTriInv {K : Type} [Field K] :
    (n : ℕ) → (Fin n → K) → MatWires n n → ArithDAG K → MatWires n n × ArithDAG K
  | 0, _, _, dag => (Fin.elim0, dag)
  | 1, d, _, dag =>
    let w1 := dag.length
    let dag₁ := ArithGate.const 1 :: dag
    let w2 := dag₁.length
    let dag₂ := ArithGate.divConst w1 (d 0) :: dag₁
    (fun _ _ => w2, dag₂)
  | n + 2, d, L, dag =>
    let m := n + 2
    let m₁ := m / 2
    let m₂ := m - m₁
    let d₁ : Fin m₁ → K := fun i => d ⟨i.val, by omega⟩
    let d₂ : Fin m₂ → K := fun i => d ⟨m₁ + i.val, by omega⟩
    let L₁ : MatWires m₁ m₁ := fun i j => L ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
    let L₂ : MatWires m₂ m₂ := fun i j => L ⟨m₁ + i.val, by omega⟩ ⟨m₁ + j.val, by omega⟩
    let B : MatWires m₂ m₁ := fun i j => L ⟨m₁ + i.val, by omega⟩ ⟨j.val, by omega⟩
    let (inv₁, dag₁) := parTriInv m₁ d₁ L₁ dag
    let (inv₂, dag₂) := parTriInv m₂ d₂ L₂ dag₁
    let (T, dag₃) := parMatMul m₂ m₁ m₁ B inv₁ dag₂
    let (U, dag₄) := parMatMul m₂ m₂ m₁ inv₂ T dag₃
    let (W, dag₅) := parMatNeg m₂ m₁ U dag₄
    let zWire := dag₅.length
    let dag₆ := ArithGate.const 0 :: dag₅
    let out : MatWires m m := fun i j =>
      if hi : i.val < m₁ then
        if hj : j.val < m₁ then inv₁ ⟨i.val, hi⟩ ⟨j.val, hj⟩ else zWire
      else
        if hj : j.val < m₁ then W ⟨i.val - m₁, by omega⟩ ⟨j.val, hj⟩
        else inv₂ ⟨i.val - m₁, by omega⟩ ⟨j.val - m₁, by omega⟩
    (out, dag₆)
termination_by n => n
decreasing_by all_goals omega

/-- Complete correctness, `O(log² n)` depth (`≤ D + 1 + log2Ceil n * (2 * log2Ceil n + 1)`), and
`O(n³)` size (`≤ dag.length + 3 * n³`) specification of `parTriInv`. -/
theorem parTriInv_spec {K : Type} [Field K] :
    ∀ (n : ℕ) (d : Fin n → K) (L : MatWires n n) (dag : ArithDAG K) (env : ℕ → K) (D : ℕ),
      WellFormed dag → NoVarDiv dag →
      (∀ i, d i ≠ 0) →
      (∀ i j, L i j < dag.length ∧ depthWire dag (L i j) ≤ D) →
      (evalMat dag env L).IsLowerTriangular →
      (∀ i, evalMat dag env L i i = d i) →
      let res := parTriInv n d L dag
      Extends dag res.2 ∧ WellFormed res.2 ∧ NoVarDiv res.2 ∧
        (∀ i j, res.1 i j < res.2.length ∧
          depthWire res.2 (res.1 i j) ≤ D + 1 + log2Ceil n * (2 * log2Ceil n + 1)) ∧
        res.2.length ≤ dag.length + 3 * n ^ 3 ∧
        evalMat dag env L * evalMat res.2 env res.1 = 1 ∧
        evalMat res.2 env res.1 * evalMat dag env L = 1 ∧
        evalMat res.2 env res.1 = (evalMat dag env L)⁻¹
  | 0, _, _, dag, env, _, hwf, hnvd, _, _, _, _ => by
    rw [parTriInv]
    refine ⟨Extends.refl dag, hwf, hnvd, fun i => Fin.elim0 i, by simp, ?_, ?_, ?_⟩
    · ext i; exact Fin.elim0 i
    · ext i; exact Fin.elim0 i
    · ext i; exact Fin.elim0 i
  | 1, d, L, dag, env, D, hwf, hnvd, hd, _, _, hdiag => by
    rw [parTriInv]
    dsimp only
    let w1 := dag.length
    let dag₁ := ArithGate.const (1 : K) :: dag
    let w2 := dag₁.length
    let dag₂ := ArithGate.divConst w1 (d 0) :: dag₁
    have hex : Extends dag dag₂ := (Extends.cons _ dag).trans (Extends.cons _ dag₁)
    have hwf₁ : WellFormed dag₁ := ⟨trivial, hwf⟩
    have hwf₂ : WellFormed dag₂ := ⟨⟨by simp [dag₁, w1], hd 0⟩, hwf₁⟩
    have hnvd₂ : NoVarDiv dag₂ := ⟨hd 0, ⟨trivial, hnvd⟩⟩
    have hw2_lt : w2 < dag₂.length := by simp [dag₂, w2]
    have hw2_dep : depthWire dag₂ w2 = 1 := by
      rw [depthWire_cons_self, depthGate, depthWire_cons_self, depthGate]
    have hw2_ev : evalWire dag₂ env w2 = (d 0)⁻¹ := by
      rw [evalWire_cons_self, evalGate, evalWire_cons_self, evalGate, one_div]
    have hmr : evalMat dag env L * evalMat dag₂ env (fun _ _ => w2) = 1 := by
      ext i j
      have hi : i = 0 := Subsingleton.elim _ _
      have hj : j = 0 := Subsingleton.elim _ _
      subst hi; subst hj
      simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.one_apply_eq, evalMat, Matrix.of_apply]
      have h0 := hdiag 0
      simp only [evalMat, Matrix.of_apply] at h0
      rw [h0, hw2_ev, mul_inv_cancel₀ (hd 0)]
    have hml : evalMat dag₂ env (fun _ _ => w2) * evalMat dag env L = 1 := by
      ext i j
      have hi : i = 0 := Subsingleton.elim _ _
      have hj : j = 0 := Subsingleton.elim _ _
      subst hi; subst hj
      simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.one_apply_eq, evalMat, Matrix.of_apply]
      have h0 := hdiag 0
      simp only [evalMat, Matrix.of_apply] at h0
      rw [h0, hw2_ev, inv_mul_cancel₀ (hd 0)]
    refine ⟨hex, hwf₂, hnvd₂, ?_, ?_, hmr, hml,
      (Matrix.inv_eq_right_inv hmr).symm⟩
    · intro i j
      refine ⟨hw2_lt, ?_⟩
      change depthWire dag₂ w2 ≤ _
      rw [hw2_dep]
      omega
    · change dag.length + 2 ≤ dag.length + 3 * 1 ^ 3
      omega
  | n + 2, d, L, dag, env, D, hwf, hnvd, hd, hL, htri, hdiag => by
    let m := n + 2
    let m₁ := m / 2
    let m₂ := m - m₁
    have hm_ge2 : 2 ≤ m := by omega
    have hm1_pos : 1 ≤ m₁ := by omega
    have hm2_pos : 1 ≤ m₂ := by omega
    have hsum_m : m₁ + m₂ = m := by omega
    have hm2_eq : m₂ = (m + 1) / 2 := by omega
    let d₁ : Fin m₁ → K := fun i => d ⟨i.val, by omega⟩
    let d₂ : Fin m₂ → K := fun i => d ⟨m₁ + i.val, by omega⟩
    let L₁ : MatWires m₁ m₁ := fun i j => L ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
    let L₂ : MatWires m₂ m₂ := fun i j => L ⟨m₁ + i.val, by omega⟩ ⟨m₁ + j.val, by omega⟩
    let B : MatWires m₂ m₁ := fun i j => L ⟨m₁ + i.val, by omega⟩ ⟨j.val, by omega⟩
    -- Recursive call 1 on L₁
    have htri₁ : (evalMat dag env L₁).IsLowerTriangular := by
      intro i j hij
      exact htri (show (⟨i.val, by omega⟩ : Fin m) < ⟨j.val, by omega⟩ from hij)
    have hdiag₁ : ∀ i, evalMat dag env L₁ i i = d₁ i := fun i => hdiag ⟨i.val, by omega⟩
    have hih₁ := parTriInv_spec m₁ d₁ L₁ dag env D hwf hnvd
      (fun i => hd ⟨i.val, by omega⟩) (fun i j => hL ⟨i.val, by omega⟩ ⟨j.val, by omega⟩)
      htri₁ hdiag₁
    rcases hr₁ : parTriInv m₁ d₁ L₁ dag with ⟨inv₁, dag₁⟩
    rw [hr₁] at hih₁
    dsimp only at hih₁
    obtain ⟨hex₁, hwf₁, hnvd₁, hbd₁, hsz₁, hmr₁, hml₁, _⟩ := hih₁
    -- Recursive call 2 on L₂
    have hL₂_d1 : ∀ i j, L₂ i j < dag₁.length ∧ depthWire dag₁ (L₂ i j) ≤ D := by
      intro i j
      have h0 := hL ⟨m₁ + i.val, by omega⟩ ⟨m₁ + j.val, by omega⟩
      exact ⟨lt_of_lt_of_le h0.1 hex₁.length_le,
        by rw [depthWire_extends hex₁ h0.1]; exact h0.2⟩
    have hL₂_eval : evalMat dag₁ env L₂ = evalMat dag env L₂ := by
      ext i j
      exact evalWire_extends hex₁ (hL ⟨m₁ + i.val, by omega⟩ ⟨m₁ + j.val, by omega⟩).1
    have htri₂ : (evalMat dag₁ env L₂).IsLowerTriangular := by
      rw [hL₂_eval]
      intro i j hij
      exact htri (show (⟨m₁ + i.val, by omega⟩ : Fin m) < ⟨m₁ + j.val, by omega⟩ by
        exact Nat.add_lt_add_left hij m₁)
    have hdiag₂ : ∀ i, evalMat dag₁ env L₂ i i = d₂ i := by
      intro i
      rw [hL₂_eval]
      exact hdiag ⟨m₁ + i.val, by omega⟩
    have hih₂ := parTriInv_spec m₂ d₂ L₂ dag₁ env D hwf₁ hnvd₁
      (fun i => hd ⟨m₁ + i.val, by omega⟩) hL₂_d1 htri₂ hdiag₂
    rcases hr₂ : parTriInv m₂ d₂ L₂ dag₁ with ⟨inv₂, dag₂⟩
    rw [hr₂] at hih₂
    dsimp only at hih₂
    obtain ⟨hex₂, hwf₂, hnvd₂, hbd₂, hsz₂, hmr₂, hml₂, _⟩ := hih₂
    -- Common depth bound D_sub after recursive inversions
    let r := log2Ceil m
    have hr_pos : 1 ≤ r := one_le_log2Ceil hm_ge2
    have hlog₁ : log2Ceil m₁ + 1 ≤ r := log2Ceil_div_two_add_one_le hm_ge2
    have hlog₂ : log2Ceil m₂ + 1 = r := by
      rw [hm2_eq]
      exact log2Ceil_half_add_one hm_ge2
    let D_sub := D + 1 + (r - 1) * (2 * (r - 1) + 1)
    have hinv₁_sub : ∀ i j, inv₁ i j < dag₂.length ∧ depthWire dag₂ (inv₁ i j) ≤ D_sub := by
      intro i j
      have h0 := hbd₁ i j
      refine ⟨lt_of_lt_of_le h0.1 hex₂.length_le, ?_⟩
      rw [depthWire_extends hex₂ h0.1]
      have hle : log2Ceil m₁ ≤ r - 1 := by omega
      have hmul : log2Ceil m₁ * (2 * log2Ceil m₁ + 1) ≤ (r - 1) * (2 * (r - 1) + 1) :=
        Nat.mul_le_mul hle (by omega)
      omega
    have hinv₂_sub : ∀ i j, inv₂ i j < dag₂.length ∧ depthWire dag₂ (inv₂ i j) ≤ D_sub := by
      intro i j
      have h0 := hbd₂ i j
      refine ⟨h0.1, ?_⟩
      have hle : log2Ceil m₂ = r - 1 := by omega
      rw [hle] at h0
      exact h0.2
    have hB_sub : ∀ i j, B i j < dag₂.length ∧ depthWire dag₂ (B i j) ≤ D_sub := by
      intro i j
      have hex₁₂ := hex₁.trans hex₂
      have h0 := hL ⟨m₁ + i.val, by omega⟩ ⟨j.val, by omega⟩
      refine ⟨lt_of_lt_of_le h0.1 hex₁₂.length_le, ?_⟩
      rw [depthWire_extends hex₁₂ h0.1]
      omega
    -- Step 3: T = B * inv₁
    have hT := parMatMul_spec m₂ m₁ m₁ B inv₁ dag₂ env D_sub hwf₂ hnvd₂ hB_sub hinv₁_sub
    rcases hr₃ : parMatMul m₂ m₁ m₁ B inv₁ dag₂ with ⟨T, dag₃⟩
    rw [hr₃] at hT
    dsimp only at hT
    obtain ⟨hex₃, hwf₃, hnvd₃, hbd₃, hsz₃, hev₃⟩ := hT
    let D_T := D_sub + r
    have hT_bd : ∀ i j, T i j < dag₃.length ∧ depthWire dag₃ (T i j) ≤ D_T := by
      intro i j
      have h0 := hbd₃ i j
      exact ⟨h0.1, by omega⟩
    have hinv₂_r3 : ∀ i j, inv₂ i j < dag₃.length ∧ depthWire dag₃ (inv₂ i j) ≤ D_T := by
      intro i j
      have h0 := hinv₂_sub i j
      refine ⟨lt_of_lt_of_le h0.1 hex₃.length_le, ?_⟩
      rw [depthWire_extends hex₃ h0.1]
      omega
    -- Step 4: U = inv₂ * T
    have hU := parMatMul_spec m₂ m₂ m₁ inv₂ T dag₃ env D_T hwf₃ hnvd₃ hinv₂_r3 hT_bd
    rcases hr₄ : parMatMul m₂ m₂ m₁ inv₂ T dag₃ with ⟨U, dag₄⟩
    rw [hr₄] at hU
    dsimp only at hU
    obtain ⟨hex₄, hwf₄, hnvd₄, hbd₄, hsz₄, hev₄⟩ := hU
    let D_U := D_T + r
    have hU_bd : ∀ i j, U i j < dag₄.length ∧ depthWire dag₄ (U i j) ≤ D_U := by
      intro i j
      have h0 := hbd₄ i j
      exact ⟨h0.1, by omega⟩
    -- Step 5: W = -U
    have hW := parMatNeg_spec m₂ m₁ U dag₄ env D_U hwf₄ hnvd₄ hU_bd
    rcases hr₅ : parMatNeg m₂ m₁ U dag₄ with ⟨W, dag₅⟩
    rw [hr₅] at hW
    dsimp only at hW
    obtain ⟨hex₅, hwf₅, hnvd₅, hbd₅, hsz₅, hev₅⟩ := hW
    -- Step 6: constant 0 wire
    let zWire := dag₅.length
    let dag₆ := ArithGate.const (0 : K) :: dag₅
    have hex₆ : Extends dag₅ dag₆ := Extends.cons _ dag₅
    have hwf₆ : WellFormed dag₆ := ⟨trivial, hwf₅⟩
    have hnvd₆ : NoVarDiv dag₆ := ⟨trivial, hnvd₅⟩
    have hex_all : Extends dag dag₆ :=
      ((((hex₁.trans hex₂).trans hex₃).trans hex₄).trans hex₅).trans hex₆
    have hdepth_total : D_U + 1 ≤ D + 1 + r * (2 * r + 1) := by
      dsimp only [D_U, D_T, D_sub]
      have hstep : (r - 1) * (2 * (r - 1) + 1) + r + r + 1 ≤ r * (2 * r + 1) := by
        rcases Nat.exists_eq_add_of_le hr_pos with ⟨r', hr'⟩
        have hr'' : r = r' + 1 := by omega
        rw [hr'']
        simp only [Nat.add_sub_cancel]
        nlinarith
      omega
    -- Assemble output wires and unfold recursive step
    let out : MatWires m m := fun i j =>
      if hi : i.val < m₁ then
        if hj : j.val < m₁ then inv₁ ⟨i.val, hi⟩ ⟨j.val, hj⟩ else zWire
      else
        if hj : j.val < m₁ then W ⟨i.val - m₁, by omega⟩ ⟨j.val, hj⟩
        else inv₂ ⟨i.val - m₁, by omega⟩ ⟨j.val - m₁, by omega⟩
    have hrec_eq : parTriInv (n + 2) d L dag = (out, dag₆) := by
      rw [parTriInv]
      dsimp only
      rw [hr₁]
      dsimp only
      rw [hr₂]
      dsimp only
      rw [hr₃]
      dsimp only
      rw [hr₄]
      dsimp only
      rw [hr₅]
    rw [hrec_eq]
    dsimp only
    -- Algebraic correctness via `reindex_blockTriInv_eq_one`
    let L₁_mat := evalMat dag env L₁
    let L₂_mat := evalMat dag env L₂
    let B_mat := evalMat dag env B
    let inv₁_mat := evalMat dag₁ env inv₁
    let inv₂_mat := evalMat dag₂ env inv₂
    have hmr₂' : L₂_mat * inv₂_mat = 1 := by rwa [hL₂_eval] at hmr₂
    have hml₂' : inv₂_mat * L₂_mat = 1 := by rwa [hL₂_eval] at hml₂
    have hW_eq : evalMat dag₆ env W = -(inv₂_mat * B_mat * inv₁_mat) := by
      have h1 : evalMat dag₆ env W = evalMat dag₅ env W := by
        ext i j; exact evalWire_extends hex₆ (hbd₅ i j).1
      have h2 : evalMat dag₃ env inv₂ = inv₂_mat := by
        ext i j; exact evalWire_extends hex₃ (hbd₂ i j).1
      have h3 : evalMat dag₂ env B = B_mat := by
        ext i j
        exact evalWire_extends (hex₁.trans hex₂) (hL ⟨m₁ + i.val, by omega⟩ ⟨j.val, by omega⟩).1
      have h4 : evalMat dag₂ env inv₁ = inv₁_mat := by
        ext i j; exact evalWire_extends hex₂ (hbd₁ i j).1
      rw [h1, hev₅, hev₄, h2, hev₃, h3, h4, Matrix.mul_assoc]
    have hinv₁_eq : ∀ i j, evalWire dag₆ env (inv₁ i j) = inv₁_mat i j := fun i j =>
      evalWire_extends ((((hex₂.trans hex₃).trans hex₄).trans hex₅).trans hex₆) (hbd₁ i j).1
    have hinv₂_eq : ∀ i j, evalWire dag₆ env (inv₂ i j) = inv₂_mat i j := fun i j =>
      evalWire_extends (((hex₃.trans hex₄).trans hex₅).trans hex₆) (hbd₂ i j).1
    have hz_eq : evalWire dag₆ env zWire = 0 := by
      rw [evalWire_cons_self, evalGate]
    have hM_block : evalMat dag env L =
        Matrix.reindex (finSplitEquiv hsum_m) (finSplitEquiv hsum_m)
          (Matrix.fromBlocks L₁_mat 0 B_mat L₂_mat) := by
      apply mat_eq_reindex_fromBlocks hsum_m
      · intro i j; rfl
      · intro i j
        exact htri (show (⟨i.val, by omega⟩ : Fin m) < ⟨m₁ + j.val, by omega⟩ by
          exact Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m₁ j.val))
      · intro i j; rfl
      · intro i j; rfl
    have hN_block : evalMat dag₆ env out =
        Matrix.reindex (finSplitEquiv hsum_m) (finSplitEquiv hsum_m)
          (Matrix.fromBlocks inv₁_mat 0 (-(inv₂_mat * B_mat * inv₁_mat)) inv₂_mat) := by
      apply mat_eq_reindex_fromBlocks hsum_m
      · intro i j
        simp only [evalMat, Matrix.of_apply, out, i.isLt, j.isLt, ↓reduceDIte]
        exact hinv₁_eq i j
      · intro i j
        have hnot : ¬ (m₁ + j.val < m₁) := by omega
        simp only [evalMat, Matrix.of_apply, out, i.isLt, hnot, ↓reduceDIte]
        exact hz_eq
      · intro i j
        have hnot : ¬ (m₁ + i.val < m₁) := by omega
        simp only [evalMat, Matrix.of_apply, out, hnot, j.isLt, ↓reduceDIte, Nat.add_sub_cancel_left]
        exact congrFun (congrFun hW_eq i) j
      · intro i j
        have hnoti : ¬ (m₁ + i.val < m₁) := by omega
        have hnotj : ¬ (m₁ + j.val < m₁) := by omega
        simp only [evalMat, Matrix.of_apply, out, hnoti, hnotj, ↓reduceDIte, Nat.add_sub_cancel_left]
        exact hinv₂_eq i j
    have ⟨hmr, hml⟩ := reindex_blockTriInv_eq_one hsum_m (evalMat dag env L) (evalMat dag₆ env out)
      L₁_mat inv₁_mat L₂_mat inv₂_mat B_mat hM_block hN_block hmr₁ hmr₂' hml₁ hml₂'
    refine ⟨hex_all, hwf₆, hnvd₆, ?_, ?_, hmr, hml, (Matrix.inv_eq_right_inv hmr).symm⟩
    · intro i j
      dsimp only [out]
      have hdt : D_U + 1 ≤ D + 1 + log2Ceil (n + 2) * (2 * log2Ceil (n + 2) + 1) := hdepth_total
      by_cases hi : i.val < m₁
      · by_cases hj : j.val < m₁
        · simp only [hi, hj, ↓reduceDIte]
          have hex_rem := (((hex₂.trans hex₃).trans hex₄).trans hex₅).trans hex₆
          have hlt := (hbd₁ ⟨i.val, hi⟩ ⟨j.val, hj⟩).1
          refine ⟨lt_of_lt_of_le hlt hex_rem.length_le, ?_⟩
          rw [depthWire_extends hex_rem hlt]
          have h0 := (hinv₁_sub ⟨i.val, hi⟩ ⟨j.val, hj⟩).2
          rw [depthWire_extends hex₂ hlt] at h0
          dsimp only [D_U, D_T] at hdt
          omega
        · simp only [hi, hj, ↓reduceDIte]
          refine ⟨by simp [dag₆, zWire], ?_⟩
          rw [depthWire_cons_self, depthGate]
          omega
      · by_cases hj : j.val < m₁
        · simp only [hi, hj, ↓reduceDIte]
          have h0 := hbd₅ ⟨i.val - m₁, by omega⟩ ⟨j.val, hj⟩
          refine ⟨lt_of_lt_of_le h0.1 hex₆.length_le, ?_⟩
          rw [depthWire_extends hex₆ h0.1]
          omega
        · simp only [hi, hj, ↓reduceDIte]
          have hex_rem := ((hex₃.trans hex₄).trans hex₅).trans hex₆
          have hlt := (hbd₂ ⟨i.val - m₁, by omega⟩ ⟨j.val - m₁, by omega⟩).1
          refine ⟨lt_of_lt_of_le hlt hex_rem.length_le, ?_⟩
          rw [depthWire_extends hex_rem hlt]
          have h0 := (hinv₂_sub ⟨i.val - m₁, by omega⟩ ⟨j.val - m₁, by omega⟩).2
          dsimp only [D_U, D_T] at hdt
          omega
    · have hlen₆ : dag₆.length = dag₅.length + 1 := rfl
      have hcubic :
          3 * m₁ ^ 3 + 3 * m₂ ^ 3 + m₂ * m₁ * (2 * m₁ + 1) +
            m₂ * m₁ * (2 * m₂ + 1) + m₂ * m₁ + 2 ≤ 3 * m ^ 3 := by
        have h3 : 3 * m ^ 3 = 3 * m₁ ^ 3 + 3 * m₂ ^ 3 + 9 * m₁ * m₂ * (m₁ + m₂) := by
          rw [← hsum_m]; ring
        have hmid : m₂ * m₁ * (2 * m₁ + 1) + m₂ * m₁ * (2 * m₂ + 1) + m₂ * m₁ =
            2 * m₁ * m₂ * (m₁ + m₂) + 3 * m₁ * m₂ := by ring
        have hprod : 1 ≤ m₁ * m₂ := Nat.mul_pos hm1_pos hm2_pos
        have hsum_ge2 : 2 ≤ m₁ + m₂ := by omega
        nlinarith
      change dag₆.length ≤ dag.length + 3 * m ^ 3
      omega
termination_by n => n
decreasing_by all_goals omega

end PNP.Csanky75ParallelMatPowAndTriCore
