/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FM71BidirectionalEquivalenceCore
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Circuit Complexity Equivalence, `NC²` Iterative Squaring, and Exact Monotone `n³` Lower Bound

This module establishes the three flagship complexity theorems accompanying Michael J. Fischer
and Albert R. Meyer, *"Boolean matrix multiplication and transitive closure"*, *12th Annual
Symposium on Switching and Automata Theory (SWAT 1971)*, pp. 129–131
(`doi:10.1109/swat.1971.4`):

1. **Flagship Theorem 1 (`fm71_bmm_equiv_tc_complexity`):**
   Concrete acyclic Boolean circuits (`BoolCirc`) for `BMM` and `TC`:
   - `bmmCircOfTcCirc` compiles any `3n × 3n` `TC` circuit into an `n × n` `BMM` circuit with
     zero additional gates.
   - `tcCircGeneralOfBmm` compiles any `BMM` circuit family into a `TC` circuit family matching
     the Fischer–Meyer `2 × 2` block recurrence (`fm71TcCost`).
   - For every rational exponent `p / q ≥ 2` (`0 < q ∧ 2 * q ≤ p`), `BMM` admits `O(n^{p/q})`
     Boolean circuits iff `TC` admits `O(n^{p/q})` Boolean circuits (`fm71_bmm_equiv_tc_complexity`),
     with immediate corollary `HasSubcubicBmmCirc ↔ HasSubcubicTcCirc`
     (`fm71_subcubic_bmm_iff_subcubic_tc`) and abstract complexity-model equivalence
     (`fm71_bmm_equiv_tc_abstract`).
   - Explicit iterative-squaring `NC²` circuit `iterSquareTcCirc` computing `bmmStar M` via
     `(I ∨ M)^(2^⌈log₂ n⌉) = M*` in depth `≤ 1 + Nat.clog 2 n * (Nat.clog 2 n + 3)` and
     polynomial size (`fm71_tc_nc2_depth`).
2. **Flagship Theorem 2 (`fm71_monotone_bmm_cubic_lb`):**
   Unconditional exact monotone Boolean circuit lower bounds for rectangular `r × p` times
   `p × q` Boolean matrix multiplication (Paterson 1975; Mehlhorn–Galil 1976):
   - Every monotone circuit (`MonoCirc`, `AND`/`OR`/constants, zero negations) computing
     `BMM(r, p, q)` requires at least `r * p * q` `AND` gates (`fm71_monotone_bmm_rect_and_lb`)
     and (for `p ≥ 1`) at least `r * q * (p - 1)` `OR` gates (`fm71_monotone_bmm_rect_or_lb`),
     matching the explicit `schoolbookMonoCirc` upper bound to the exact constant `1`.
   - For square `n × n` matrices: at least `n ^ 3` `AND` gates, at least `n ^ 2 * (n - 1)`
     `OR` gates, and at least `2 * n ^ 3 - n ^ 2` monotone gates total
     (`fm71_monotone_bmm_requires_n_cubed_and`), yielding an unconditional asymptotic separation
     between monotone `BMM` circuits (`≥ n³`) and any sub-cubic non-monotone `BMM` circuit family
     (`fm71_monotone_vs_nonmonotone_separation`).
3. **Flagship Theorem 3 (`fm71_sharpness_and_concrete_witnesses`, purely kernel-checked):**
   - Exact equivalence of `BMM` with `2n × 2n` squaring and `3n × 3n` symmetric squaring.
   - Kernel-verified `decide` witnesses for `fm71StarRec 2` on the 4-vertex directed cycle `C₄`
     and directed path `P₄`, and for `fm71_bmm_reduces_to_tc` on concrete `2 × 2` matrices.
-/

namespace PNP.FM71

/-! ## Section 1: Concrete Acyclic Boolean Circuits and `BMM ≡ TC` Complexity -/

/-- A gate in a general Boolean circuit with `m` Boolean inputs. Acyclicity is enforced
structurally during evaluation by requiring child indices to be strictly smaller than the
current gate index. -/
inductive BoolGate (m : ℕ) where
  -- Input wire `i : Fin m`.
  | input (i : Fin m)
  -- Constant Boolean value `b`.
  | const (b : Bool)
  -- Logical negation of an earlier gate `u`.
  | not (u : ℕ)
  -- Logical conjunction of two earlier gates `u` and `v`.
  | and (u v : ℕ)
  -- Logical disjunction of two earlier gates `u` and `v`.
  | or (u v : ℕ)
  deriving DecidableEq, Repr

/-- Acyclic gate-by-gate evaluation of a Boolean circuit `gates` on input assignment `x`. -/
def evalBoolGate {m : ℕ} (gates : List (BoolGate m)) (x : Fin m → Bool) : ℕ → Bool
  | t =>
    match gates[t]? with
    | none => false
    | some (.input i) => x i
    | some (.const b) => b
    | some (.not u) => if _h : u < t then !(evalBoolGate gates x u) else false
    | some (.and u v) =>
        if _h1 : u < t then
          if _h2 : v < t then evalBoolGate gates x u && evalBoolGate gates x v else false
        else false
    | some (.or u v) =>
        if _h1 : u < t then
          if _h2 : v < t then evalBoolGate gates x u || evalBoolGate gates x v else false
        else false
termination_by t => t

/-- Acyclic depth of gate `t` in a Boolean circuit `gates` (inputs and constants have depth `0`). -/
def gateDepth {m : ℕ} (gates : List (BoolGate m)) : ℕ → ℕ
  | t =>
    match gates[t]? with
    | none => 0
    | some (.input _) => 0
    | some (.const _) => 0
    | some (.not u) => if _h : u < t then gateDepth gates u + 1 else 0
    | some (.and u v) =>
        if _h1 : u < t then
          if _h2 : v < t then max (gateDepth gates u) (gateDepth gates v) + 1 else 0
        else 0
    | some (.or u v) =>
        if _h1 : u < t then
          if _h2 : v < t then max (gateDepth gates u) (gateDepth gates v) + 1 else 0
        else 0
termination_by t => t

/-- Appending gates to the end of a Boolean circuit leaves evaluation of earlier gates unchanged. -/
theorem evalBoolGate_append_left {m : ℕ} (g₁ g₂ : List (BoolGate m)) (x : Fin m → Bool) :
    ∀ t : ℕ, t < g₁.length → evalBoolGate (g₁ ++ g₂) x t = evalBoolGate g₁ x t := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht
    have hget : (g₁ ++ g₂)[t]? = g₁[t]? := List.getElem?_append_left ht
    rw [evalBoolGate, evalBoolGate, hget]
    cases hg : g₁[t]? with
    | none => rfl
    | some gate =>
      cases gate with
      | input i => rfl
      | const b => rfl
      | not u =>
        by_cases hu : u < t
        · simp [hu, ih u hu (lt_trans hu ht)]
        · simp [hu]
      | and u v =>
        by_cases hu : u < t
        · by_cases hv : v < t
          · simp [hu, hv, ih u hu (lt_trans hu ht), ih v hv (lt_trans hv ht)]
          · simp [hu, hv]
        · simp [hu]
      | or u v =>
        by_cases hu : u < t
        · by_cases hv : v < t
          · simp [hu, hv, ih u hu (lt_trans hu ht), ih v hv (lt_trans hv ht)]
          · simp [hu, hv]
        · simp [hu]

/-- Appending gates to the end of a Boolean circuit leaves depths of earlier gates unchanged. -/
theorem gateDepth_append_left {m : ℕ} (g₁ g₂ : List (BoolGate m)) :
    ∀ t : ℕ, t < g₁.length → gateDepth (g₁ ++ g₂) t = gateDepth g₁ t := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht
    have hget : (g₁ ++ g₂)[t]? = g₁[t]? := List.getElem?_append_left ht
    rw [gateDepth, gateDepth, hget]
    cases hg : g₁[t]? with
    | none => rfl
    | some gate =>
      cases gate with
      | input i => rfl
      | const b => rfl
      | not u =>
        by_cases hu : u < t
        · simp [hu, ih u hu (lt_trans hu ht)]
        · simp [hu]
      | and u v =>
        by_cases hu : u < t
        · by_cases hv : v < t
          · simp [hu, hv, ih u hu (lt_trans hu ht), ih v hv (lt_trans hv ht)]
          · simp [hu, hv]
        · simp [hu]
      | or u v =>
        by_cases hu : u < t
        · by_cases hv : v < t
          · simp [hu, hv, ih u hu (lt_trans hu ht), ih v hv (lt_trans hv ht)]
          · simp [hu, hv]
        · simp [hu]

/-- Shift and wire a subcircuit `sub` with `p` inputs onto an existing circuit `acc` with `m` inputs.
Each input wire `i : Fin p` is supplied by an arbitrary `BoolGate m` (either an external `.input`
or `.or w w` referencing an earlier gate `w < acc.length`). -/
def appendSubcirc {m p : ℕ} (acc : List (BoolGate m)) (sub : List (BoolGate p))
    (wire : Fin p → BoolGate m) : List (BoolGate m) :=
  let base := acc.length
  acc ++ sub.map fun g =>
    match g with
    | .input i => wire i
    | .const b => .const b
    | .not u => .not (base + u)
    | .and u v => .and (base + u) (base + v)
    | .or u v => .or (base + u) (base + v)

/-- `appendSubcirc` adds exactly `sub.length` gates. -/
@[simp] theorem appendSubcirc_length {m p : ℕ} (acc : List (BoolGate m))
    (sub : List (BoolGate p)) (wire : Fin p → BoolGate m) :
    (appendSubcirc acc sub wire).length = acc.length + sub.length := by
  simp [appendSubcirc]

/-- Wire-gate semantics for `appendSubcirc`: evaluates a supplied input gate `wire i` against
`acc` and `x`. -/
def evalWireGate {m : ℕ} (acc : List (BoolGate m)) (x : Fin m → Bool) : BoolGate m → Bool
  | .input i => x i
  | .const b => b
  | .not u => !(evalBoolGate acc x u)
  | .and u v => evalBoolGate acc x u && evalBoolGate acc x v
  | .or u v => evalBoolGate acc x u || evalBoolGate acc x v

/-- Validity condition ensuring every gate index referenced by a wire gate lies in `acc`. -/
def WireGateValid {m : ℕ} (bound : ℕ) : BoolGate m → Prop
  | .input _ => True
  | .const _ => True
  | .not u => u < bound
  | .and u v => u < bound ∧ v < bound
  | .or u v => u < bound ∧ v < bound

/-- Semantics of `appendSubcirc`: evaluating gate `acc.length + s` in the composed circuit
equals evaluating gate `s` in `sub` on the wired inputs. -/
theorem evalBoolGate_appendSubcirc {m p : ℕ} (acc : List (BoolGate m))
    (sub : List (BoolGate p)) (wire : Fin p → BoolGate m)
    (hwire : ∀ i : Fin p, WireGateValid acc.length (wire i))
    (x : Fin m → Bool) :
    ∀ s : ℕ, s < sub.length →
      evalBoolGate (appendSubcirc acc sub wire) x (acc.length + s) =
        evalBoolGate sub (fun i => evalWireGate acc x (wire i)) s := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro hs
    set base := acc.length
    have hget : (appendSubcirc acc sub wire)[base + s]? =
        (sub[s]?).map (fun g =>
          match g with
          | .input i => wire i
          | .const b => .const b
          | .not u => .not (base + u)
          | .and u v => .and (base + u) (base + v)
          | .or u v => .or (base + u) (base + v)) := by
      unfold appendSubcirc
      rw [List.getElem?_append_right (Nat.le_add_right base s), Nat.add_sub_cancel_left]
      exact List.getElem?_map
    rw [evalBoolGate, hget]
    conv_rhs => rw [evalBoolGate]
    cases hsub : sub[s]? with
    | none => simp
    | some gate =>
      cases gate with
      | input i =>
        simp only [Option.map_some]
        have hwi := hwire i
        cases hw : wire i with
        | input j => rfl
        | const b => rfl
        | not u =>
          simp only [WireGateValid, hw] at hwi
          have hlt : u < base + s := lt_of_lt_of_le hwi (Nat.le_add_right base s)
          simp only [hlt, dite_true, evalWireGate]
          rw [appendSubcirc, evalBoolGate_append_left acc _ x u hwi]
        | and u v =>
          simp only [WireGateValid, hw] at hwi
          have hu : u < base + s := lt_of_lt_of_le hwi.1 (Nat.le_add_right base s)
          have hv : v < base + s := lt_of_lt_of_le hwi.2 (Nat.le_add_right base s)
          simp only [hu, hv, dite_true, evalWireGate]
          rw [appendSubcirc, evalBoolGate_append_left acc _ x u hwi.1,
            evalBoolGate_append_left acc _ x v hwi.2]
        | or u v =>
          simp only [WireGateValid, hw] at hwi
          have hu : u < base + s := lt_of_lt_of_le hwi.1 (Nat.le_add_right base s)
          have hv : v < base + s := lt_of_lt_of_le hwi.2 (Nat.le_add_right base s)
          simp only [hu, hv, dite_true, evalWireGate]
          rw [appendSubcirc, evalBoolGate_append_left acc _ x u hwi.1,
            evalBoolGate_append_left acc _ x v hwi.2]
      | const b => rfl
      | not u =>
        simp only [Option.map_some]
        by_cases hu : u < s
        · have hu' : base + u < base + s := Nat.add_lt_add_left hu base
          simp only [hu, hu', dite_true]
          rw [ih u hu (lt_trans hu hs)]
        · have hu' : ¬ (base + u < base + s) := by omega
          simp [hu, hu']
      | and u v =>
        simp only [Option.map_some]
        by_cases hu : u < s
        · by_cases hv : v < s
          · have hu' : base + u < base + s := Nat.add_lt_add_left hu base
            have hv' : base + v < base + s := Nat.add_lt_add_left hv base
            simp only [hu, hv, hu', hv', dite_true]
            rw [ih u hu (lt_trans hu hs), ih v hv (lt_trans hv hs)]
          · have hv' : ¬ (base + v < base + s) := by omega
            simp [hu, hv, hv']
        · have hu' : ¬ (base + u < base + s) := by omega
          simp [hu, hu']
      | or u v =>
        simp only [Option.map_some]
        by_cases hu : u < s
        · by_cases hv : v < s
          · have hu' : base + u < base + s := Nat.add_lt_add_left hu base
            have hv' : base + v < base + s := Nat.add_lt_add_left hv base
            simp only [hu, hv, hu', hv', dite_true]
            rw [ih u hu (lt_trans hu hs), ih v hv (lt_trans hv hs)]
          · have hv' : ¬ (base + v < base + s) := by omega
            simp [hu, hv, hv']
        · have hu' : ¬ (base + u < base + s) := by omega
          simp [hu, hu']

/-- Encode a matrix index `(i, j) : Fin n × Fin n` into `Fin (n * n)`. -/
def matIdx {n : ℕ} (i j : Fin n) : Fin (n * n) :=
  ⟨i.val * n + j.val, by
    calc i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n i.isLt⟩

/-- Decode `idx : Fin (n * n)` into row `i : Fin n` (requires `0 < n` via `idx.isLt`). -/
def matRow {n : ℕ} (idx : Fin (n * n)) : Fin n :=
  ⟨idx.val / n, by
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · exact absurd idx.isLt (by simp)
      · exact h
    exact Nat.div_lt_of_lt_mul idx.isLt⟩

/-- Decode `idx : Fin (n * n)` into column `j : Fin n`. -/
def matCol {n : ℕ} (idx : Fin (n * n)) : Fin n :=
  ⟨idx.val % n, by
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · exact absurd idx.isLt (by simp)
      · exact h
    exact Nat.mod_lt _ hn⟩

/-- Encode a single `n × n` Boolean matrix as a flat vector of `n * n` Booleans. -/
def encodeSingleMat {n : ℕ} (M : BoolMat n) : Fin (n * n) → Bool :=
  fun idx => M (matRow idx) (matCol idx)

/-- Encode a pair `(A, B)` of `n × n` Boolean matrices into `Fin (2 * (n * n))`. -/
def encodePairMat {n : ℕ} (A B : BoolMat n) : Fin (2 * (n * n)) → Bool :=
  fun idx =>
    if h : idx.val < n * n then
      encodeSingleMat A ⟨idx.val, h⟩
    else
      encodeSingleMat B ⟨idx.val - n * n, by omega⟩

/-- Left input wire index `a_{i,j}` inside `Fin (2 * (n * n))`. -/
def leftMatIdx {n : ℕ} (i j : Fin n) : Fin (2 * (n * n)) :=
  ⟨(matIdx i j).val, lt_of_lt_of_le (matIdx i j).isLt (by omega)⟩

/-- Right input wire index `b_{i,j}` inside `Fin (2 * (n * n))`. -/
def rightMatIdx {n : ℕ} (i j : Fin n) : Fin (2 * (n * n)) :=
  ⟨n * n + (matIdx i j).val, by
    have h := (matIdx i j).isLt; omega⟩

/-- Decoding `matIdx i j` recovers `(i, j)`. -/
@[simp] theorem matRow_matIdx {n : ℕ} (i j : Fin n) : matRow (matIdx i j) = i := by
  ext
  simp only [matRow, matIdx]
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  rw [Nat.mul_comm i.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]

/-- Decoding `matIdx i j` recovers column `j`. -/
@[simp] theorem matCol_matIdx {n : ℕ} (i j : Fin n) : matCol (matIdx i j) = j := by
  ext
  simp only [matCol, matIdx]
  rw [Nat.mul_comm i.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

/-- `encodeSingleMat M (matIdx i j) = M i j`. -/
@[simp] theorem encodeSingleMat_matIdx {n : ℕ} (M : BoolMat n) (i j : Fin n) :
    encodeSingleMat M (matIdx i j) = M i j := by
  simp [encodeSingleMat]

/-- `encodePairMat A B (leftMatIdx i j) = A i j`. -/
@[simp] theorem encodePairMat_left {n : ℕ} (A B : BoolMat n) (i j : Fin n) :
    encodePairMat A B (leftMatIdx i j) = A i j := by
  simp [encodePairMat, leftMatIdx, (matIdx i j).isLt]

/-- `encodePairMat A B (rightMatIdx i j) = B i j`. -/
@[simp] theorem encodePairMat_right {n : ℕ} (A B : BoolMat n) (i j : Fin n) :
    encodePairMat A B (rightMatIdx i j) = B i j := by
  simp only [encodePairMat, rightMatIdx]
  have hnot : ¬ (n * n + (matIdx i j).val < n * n) := by omega
  simp [hnot]

/-- Concrete Boolean circuit for `n × n` Boolean Matrix Multiplication. -/
structure BmmCirc (n : ℕ) where
  -- Gate list of the circuit.
  gates : List (BoolGate (2 * (n * n)))
  -- Output gate index for entry `(i, j)`.
  out : Fin n → Fin n → ℕ
  -- Every output index lies within `gates`.
  out_lt : ∀ i j, out i j < gates.length

/-- Specification that `C : BmmCirc n` computes `bmmMul A B` for all `A, B : BoolMat n`. -/
def BmmCirc.Computes {n : ℕ} (C : BmmCirc n) : Prop :=
  ∀ (A B : BoolMat n) (i j : Fin n),
    evalBoolGate C.gates (encodePairMat A B) (C.out i j) = bmmMul A B i j

/-- Concrete Boolean circuit for `n × n` Reflexive-Transitive Closure (`bmmStar`). -/
structure TcCirc (n : ℕ) where
  -- Gate list of the circuit.
  gates : List (BoolGate (n * n))
  -- Output gate index for entry `(i, j)`.
  out : Fin n → Fin n → ℕ
  -- Every output index lies within `gates`.
  out_lt : ∀ i j, out i j < gates.length

/-- Specification that `C : TcCirc n` computes `bmmStar M` for all `M : BoolMat n`. -/
def TcCirc.Computes {n : ℕ} (C : TcCirc n) : Prop :=
  ∀ (M : BoolMat n) (i j : Fin n),
    evalBoolGate C.gates (encodeSingleMat M) (C.out i j) = bmmStar M i j

/-- Helper: rewire inputs of a `BoolGate` list without adding any gates. -/
def rewireBoolGates {m p : ℕ} (gates : List (BoolGate p))
    (f : Fin p → BoolGate m) : List (BoolGate m) :=
  gates.map fun g =>
    match g with
    | .input i => f i
    | .const b => .const b
    | .not u => .not u
    | .and u v => .and u v
    | .or u v => .or u v

/-- Evaluation lemma for `rewireBoolGates` when `f` maps inputs to `.input` or `.const`. -/
theorem evalBoolGate_rewire {m p : ℕ} (gates : List (BoolGate p))
    (f : Fin p → BoolGate m) (x : Fin m → Bool) (y : Fin p → Bool)
    (hf : ∀ i : Fin p, (∃ j, f i = .input j ∧ x j = y i) ∨ (∃ b, f i = .const b ∧ b = y i)) :
    ∀ t : ℕ, evalBoolGate (rewireBoolGates gates f) x t = evalBoolGate gates y t := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rw [evalBoolGate, evalBoolGate]
    have hget : (rewireBoolGates gates f)[t]? = (gates[t]?).map (fun g =>
        match g with
        | .input i => f i
        | .const b => .const b
        | .not u => .not u
        | .and u v => .and u v
        | .or u v => .or u v) := by
      simp [rewireBoolGates]
    rw [hget]
    cases hg : gates[t]? with
    | none => rfl
    | some gate =>
      cases gate with
      | input i =>
        simp only [Option.map_some]
        rcases hf i with ⟨j, hfj, hxj⟩ | ⟨b, hfb, hby⟩
        · rw [hfj]; exact hxj
        · rw [hfb]; exact hby
      | const b => rfl
      | not u =>
        simp only [Option.map_some]
        by_cases hu : u < t
        · simp [hu, ih u hu]
        · simp [hu]
      | and u v =>
        simp only [Option.map_some]
        by_cases hu : u < t
        · by_cases hv : v < t
          · simp [hu, hv, ih u hu, ih v hv]
          · simp [hu, hv]
        · simp [hu]
      | or u v =>
        simp only [Option.map_some]
        by_cases hu : u < t
        · by_cases hv : v < t
          · simp [hu, hv, ih u hu, ih v hv]
          · simp [hu, hv]
        · simp [hu]

/-- **Direction 1 Circuit Compilation (`bmmCircOfTcCirc`):**
Converts any `(3 * n) × (3 * n)` transitive-closure circuit `C` into an `n × n` `BMM` circuit
with the **exact same gate count** (`gates.length = C.gates.length`) by wiring inputs to
`fm71BmmToTcMat A B` and reading the `(1, 3)` block. -/
def bmmCircOfTcCirc {n : ℕ} (C : TcCirc (3 * n)) : BmmCirc n where
  gates := rewireBoolGates C.gates fun idx =>
    let r := (matRow idx).val
    let c := (matCol idx).val
    if hr : r < n then
      if hc1 : n ≤ c then
        if hc2 : c < 2 * n then
          .input (leftMatIdx ⟨r, hr⟩ ⟨c - n, by omega⟩)
        else .const false
      else .const false
    else if hr2 : r < 2 * n then
      if hc2 : 2 * n ≤ c then
        .input (rightMatIdx ⟨r - n, by omega⟩ ⟨c - 2 * n, by
          have := (matCol idx).isLt; omega⟩)
      else .const false
    else .const false
  out := fun i j => C.out ⟨i.val, by omega⟩ ⟨2 * n + j.val, by omega⟩
  out_lt := fun i j => by
    simp only [rewireBoolGates, List.length_map]
    exact C.out_lt _ _

/-- `bmmCircOfTcCirc` adds zero gates. -/
@[simp] theorem bmmCircOfTcCirc_size {n : ℕ} (C : TcCirc (3 * n)) :
    (bmmCircOfTcCirc C).gates.length = C.gates.length := by
  simp [bmmCircOfTcCirc, rewireBoolGates]

/-- Entry evaluation of `castBoolMat (fm71_three_mul_dim n) (fm71BmmToTcMat A B)`. -/
private theorem fm71BmmToTcMat_cast_apply {n : ℕ} (A B : BoolMat n) (r c : Fin (3 * n)) :
    castBoolMat (fm71_three_mul_dim n) (fm71BmmToTcMat A B) r c =
      if hr : r.val < n then
        if hc1 : n ≤ c.val then
          if hc2 : c.val < 2 * n then A ⟨r.val, hr⟩ ⟨c.val - n, by omega⟩ else false
        else false
      else if hr2 : r.val < 2 * n then
        if hc2 : 2 * n ≤ c.val then B ⟨r.val - n, by omega⟩ ⟨c.val - 2 * n, by omega⟩ else false
      else false := by
  have hcast_left : ∀ {a b : ℕ} (x : Fin (a + b)) (hx : x.val < a),
      x = Fin.castAdd b ⟨x.val, hx⟩ := fun _ _ => Fin.ext rfl
  have hcast_right : ∀ {a b : ℕ} (x : Fin (a + b)) (hx : a ≤ x.val),
      x = Fin.natAdd a ⟨x.val - a, by omega⟩ := fun _ hx => Fin.ext (by simp [hx])
  unfold castBoolMat fm71BmmToTcMat block3x3 block2x2 horizCat vertCat
  set r' : Fin (n + (n + n)) := r.cast (fm71_three_mul_dim n).symm
  set c' : Fin (n + (n + n)) := c.cast (fm71_three_mul_dim n).symm
  have hrLt : r.val < 3 * n := r.isLt
  have hcLt : c.val < 3 * n := c.isLt
  have hr_eq : r'.val = r.val := rfl
  have hc_eq : c'.val = c.val := rfl
  have hr'Lt : r'.val < n + (n + n) := r'.isLt
  have hc'Lt : c'.val < n + (n + n) := c'.isLt
  by_cases hr : r.val < n
  · rw [hcast_left r' (by omega), Fin.addCases_left]
    by_cases hc1 : n ≤ c.val
    · rw [hcast_right c' (by omega), Fin.addCases_right]
      by_cases hc2 : c.val < 2 * n
      · rw [hcast_left (⟨c'.val - n, by omega⟩ : Fin (n + n)) (show c'.val - n < n by omega),
          Fin.addCases_left]
        simp [hr, hc1, hc2, hr_eq, hc_eq]
      · rw [hcast_right (⟨c'.val - n, by omega⟩ : Fin (n + n)) (show n ≤ c'.val - n by omega),
          Fin.addCases_right]
        simp [hr, hc1, hc2]
    · rw [hcast_left c' (by omega), Fin.addCases_left]
      simp [hr, hc1]
  · rw [hcast_right r' (by omega), Fin.addCases_right]
    by_cases hc1 : c.val < n
    · rw [hcast_left c' (by omega), Fin.addCases_left]
      by_cases hr2 : r.val < 2 * n
      · rw [hcast_left (⟨r'.val - n, by omega⟩ : Fin (n + n)) (show r'.val - n < n by omega),
          Fin.addCases_left]
        have hc2 : ¬ (2 * n ≤ c.val) := by omega
        simp [hr, hr2, hc2]
      · rw [hcast_right (⟨r'.val - n, by omega⟩ : Fin (n + n)) (show n ≤ r'.val - n by omega),
          Fin.addCases_right]
        simp [hr, hr2]
    · rw [hcast_right c' (by omega), Fin.addCases_right]
      by_cases hr2 : r.val < 2 * n
      · rw [hcast_left (⟨r'.val - n, by omega⟩ : Fin (n + n)) (show r'.val - n < n by omega),
          Fin.addCases_left]
        by_cases hc2 : 2 * n ≤ c.val
        · rw [hcast_right (⟨c'.val - n, by omega⟩ : Fin (n + n)) (show n ≤ c'.val - n by omega),
            Fin.addCases_right]
          have hsub : c.val - n - n = c.val - 2 * n := by omega
          simp [hr, hr2, hc2, hr_eq, hc_eq, hsub]
        · rw [hcast_left (⟨c'.val - n, by omega⟩ : Fin (n + n)) (show c'.val - n < n by omega),
            Fin.addCases_left]
          simp [hr, hr2, hc2]
      · rw [hcast_right (⟨r'.val - n, by omega⟩ : Fin (n + n)) (show n ≤ r'.val - n by omega),
          Fin.addCases_right]
        by_cases hc2 : 2 * n ≤ c.val
        · rw [hcast_right (⟨c'.val - n, by omega⟩ : Fin (n + n)) (show n ≤ c'.val - n by omega),
            Fin.addCases_right]
          simp [hr, hr2]
        · rw [hcast_left (⟨c'.val - n, by omega⟩ : Fin (n + n)) (show c'.val - n < n by omega),
            Fin.addCases_left]
          simp [hr, hr2]

/-- Correctness of `bmmCircOfTcCirc`: if `C` computes `TC_{3n}`, then `bmmCircOfTcCirc C`
computes `BMM_n`. -/
theorem bmmCircOfTcCirc_computes {n : ℕ} (C : TcCirc (3 * n)) (hC : C.Computes) :
    (bmmCircOfTcCirc C).Computes := by
  intro A B i j
  let M : BoolMat (3 * n) := castBoolMat (fm71_three_mul_dim n) (fm71BmmToTcMat A B)
  have heval : evalBoolGate (bmmCircOfTcCirc C).gates (encodePairMat A B)
      ((bmmCircOfTcCirc C).out i j) =
      evalBoolGate C.gates (encodeSingleMat M) (C.out ⟨i.val, by omega⟩ ⟨2 * n + j.val, by omega⟩) := by
    apply evalBoolGate_rewire
    intro idx
    simp only [encodeSingleMat, M, fm71BmmToTcMat_cast_apply]
    by_cases hr : (matRow idx).val < n
    · by_cases hc1 : n ≤ (matCol idx).val
      · by_cases hc2 : (matCol idx).val < 2 * n
        · left
          refine ⟨leftMatIdx ⟨(matRow idx).val, hr⟩ ⟨(matCol idx).val - n, by omega⟩, ?_, ?_⟩
          · simp [hr, hc1, hc2]
          · simp [hr, hc1, hc2]
        · right; exact ⟨false, by simp [hr, hc1, hc2], by simp [hr, hc1, hc2]⟩
      · right; exact ⟨false, by simp [hr, hc1], by simp [hr, hc1]⟩
    · by_cases hr2 : (matRow idx).val < 2 * n
      · by_cases hc2 : 2 * n ≤ (matCol idx).val
        · left
          refine ⟨rightMatIdx ⟨(matRow idx).val - n, by omega⟩
            ⟨(matCol idx).val - 2 * n, by have := (matCol idx).isLt; omega⟩, ?_, ?_⟩
          · simp [hr, hr2, hc2]
          · simp [hr, hr2, hc2]
        · right; exact ⟨false, by simp [hr, hr2, hc2], by simp [hr, hr2, hc2]⟩
      · right; exact ⟨false, by simp [hr, hr2], by simp [hr, hr2]⟩
  rw [heval, hC M]
  have hstar : bmmStar M = castBoolMat (fm71_three_mul_dim n) (bmmStar (fm71BmmToTcMat A B)) :=
    (castBoolMat_star (fm71_three_mul_dim n) (fm71BmmToTcMat A B)).symm
  rw [hstar]
  have hred := fm71_bmm_reduces_to_tc A B
  have hentry : castBoolMat (fm71_three_mul_dim n) (bmmStar (fm71BmmToTcMat A B))
      ⟨i.val, by omega⟩ ⟨2 * n + j.val, by omega⟩ =
      block3x3_13 (bmmStar (fm71BmmToTcMat A B)) i j := by
    unfold castBoolMat block3x3_13 topRight
    have h1 : (⟨i.val, by omega⟩ : Fin (3 * n)).cast (fm71_three_mul_dim n).symm =
        Fin.castAdd (n + n) i := Fin.ext rfl
    have h2 : (⟨2 * n + j.val, by omega⟩ : Fin (3 * n)).cast (fm71_three_mul_dim n).symm =
        Fin.natAdd n (Fin.natAdd n j) := Fin.ext (by simp; omega)
    rw [h1, h2]
  rw [hentry, hred]

/-- Append an `m × m` matrix of entrywise `OR` gates combining two `m × m` blocks of existing
gate indices `u, v : Fin m → Fin m → ℕ`. -/
def appendMatOr {inp m : ℕ} (acc : List (BoolGate inp))
    (u v : Fin m → Fin m → ℕ) : List (BoolGate inp) :=
  acc ++ (List.finRange (m * m)).map fun idx =>
    .or (u (matRow idx) (matCol idx)) (v (matRow idx) (matCol idx))

/-- Output index of entry `(i, j)` in `appendMatOr`. -/
def matOrOut {m : ℕ} (base : ℕ) (i j : Fin m) : ℕ :=
  base + (matIdx i j).val

/-- Length of `appendMatOr`. -/
@[simp] theorem appendMatOr_length {inp m : ℕ} (acc : List (BoolGate inp))
    (u v : Fin m → Fin m → ℕ) :
    (appendMatOr acc u v).length = acc.length + m * m := by
  simp [appendMatOr]

/-- Semantics of `appendMatOr`. -/
theorem evalBoolGate_appendMatOr {inp m : ℕ} (acc : List (BoolGate inp))
    (u v : Fin m → Fin m → ℕ)
    (hu : ∀ i j, u i j < acc.length) (hv : ∀ i j, v i j < acc.length)
    (x : Fin inp → Bool) (i j : Fin m) :
    evalBoolGate (appendMatOr acc u v) x (matOrOut acc.length i j) =
      (evalBoolGate acc x (u i j) || evalBoolGate acc x (v i j)) := by
  unfold matOrOut
  rw [evalBoolGate]
  have hget : (appendMatOr acc u v)[acc.length + (matIdx i j).val]? =
      some (.or (u i j) (v i j)) := by
    unfold appendMatOr
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    simp [(matIdx i j).isLt]
  rw [hget]
  have hu' : u i j < acc.length + (matIdx i j).val := lt_of_lt_of_le (hu i j) (Nat.le_add_right _ _)
  have hv' : v i j < acc.length + (matIdx i j).val := lt_of_lt_of_le (hv i j) (Nat.le_add_right _ _)
  simp only [hu', hv', dite_true]
  rw [appendMatOr, evalBoolGate_append_left acc _ x (u i j) (hu i j),
    evalBoolGate_append_left acc _ x (v i j) (hv i j)]

/-- Append an `m × m` block of input-forwarding gates `.input (f i j)`. -/
def appendMatInputs {inp m : ℕ} (acc : List (BoolGate inp))
    (f : Fin m → Fin m → Fin inp) : List (BoolGate inp) :=
  acc ++ (List.finRange (m * m)).map fun idx => .input (f (matRow idx) (matCol idx))

/-- Length of `appendMatInputs`. -/
@[simp] theorem appendMatInputs_length {inp m : ℕ} (acc : List (BoolGate inp))
    (f : Fin m → Fin m → Fin inp) :
    (appendMatInputs acc f).length = acc.length + m * m := by
  simp [appendMatInputs]

/-- Semantics of `appendMatInputs`. -/
theorem evalBoolGate_appendMatInputs {inp m : ℕ} (acc : List (BoolGate inp))
    (f : Fin m → Fin m → Fin inp) (x : Fin inp → Bool) (i j : Fin m) :
    evalBoolGate (appendMatInputs acc f) x (acc.length + (matIdx i j).val) = x (f i j) := by
  rw [evalBoolGate]
  have hget : (appendMatInputs acc f)[acc.length + (matIdx i j).val]? = some (.input (f i j)) := by
    unfold appendMatInputs
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    simp [(matIdx i j).isLt]
  rw [hget]

/-- Helper wiring a `BmmCirc m` onto two gate-valued matrix sources `wA, wB`. -/
def pairWire {inp m : ℕ} (wA wB : Fin m → Fin m → BoolGate inp) :
    Fin (2 * (m * m)) → BoolGate inp :=
  fun idx =>
    if h : idx.val < m * m then
      wA (matRow ⟨idx.val, h⟩) (matCol ⟨idx.val, h⟩)
    else
      wB (matRow ⟨idx.val - m * m, by omega⟩) (matCol ⟨idx.val - m * m, by omega⟩)

/-- Single doubling step of `tcCircRecOfBmm`: builds a `2 ^ (k + 1)` transitive-closure circuit
from two copies of a `2 ^ k` transitive-closure circuit and six copies of a `2 ^ k` `BMM` circuit,
plus `3 * (2 ^ k)^2` glue gates. -/
private def tcCircStep {k : ℕ} (subTC : TcCirc (2 ^ k)) (subBMM : BmmCirc (2 ^ k)) :
    TcCirc (2 ^ (k + 1)) :=
  let m := 2 ^ k
  let N := 2 ^ (k + 1)
  let hdim : N = m + m := by simp only [N, m, pow_succ, Nat.mul_two]
  -- Coordinate embeddings of the 4 quadrants into `Fin (N * N)`
  let qTL (i j : Fin m) : Fin (N * N) :=
    matIdx ((Fin.castAdd m i).cast hdim.symm) ((Fin.castAdd m j).cast hdim.symm)
  let qTR (i j : Fin m) : Fin (N * N) :=
    matIdx ((Fin.castAdd m i).cast hdim.symm) ((Fin.natAdd m j).cast hdim.symm)
  let qBL (i j : Fin m) : Fin (N * N) :=
    matIdx ((Fin.natAdd m i).cast hdim.symm) ((Fin.castAdd m j).cast hdim.symm)
  let qBR (i j : Fin m) : Fin (N * N) :=
    matIdx ((Fin.natAdd m i).cast hdim.symm) ((Fin.natAdd m j).cast hdim.symm)
  -- Stage 1: `A* = TC(A)`
  let g1 := appendSubcirc ([] : List (BoolGate (N * N))) subTC.gates
    (fun idx => .input (qTL (matRow idx) (matCol idx)))
  let outAStar (i j : Fin m) : ℕ := 0 + subTC.out i j
  -- Stage 2: `CA* = BMM(C, A*)`
  let b2 := g1.length
  let g2 := appendSubcirc g1 subBMM.gates
    (pairWire (fun i j => .input (qBL i j)) (fun i j => .or (outAStar i j) (outAStar i j)))
  let outCAStar (i j : Fin m) : ℕ := b2 + subBMM.out i j
  -- Stage 3: `CA*B = BMM(CA*, B)`
  let b3 := g2.length
  let g3 := appendSubcirc g2 subBMM.gates
    (pairWire (fun i j => .or (outCAStar i j) (outCAStar i j)) (fun i j => .input (qTR i j)))
  let outCAStarB (i j : Fin m) : ℕ := b3 + subBMM.out i j
  -- Stage 4a: materialise `D` inputs, then `D ∨ CA*B`
  let b4a := g3.length
  let g4a := appendMatInputs g3 qBR
  let outD (i j : Fin m) : ℕ := b4a + (matIdx i j).val
  let b4b := g4a.length
  let g4b := appendMatOr g4a outD outCAStarB
  let outDOr (i j : Fin m) : ℕ := matOrOut b4b i j
  -- Stage 5: `E = TC(D ∨ CA*B)`
  let b5 := g4b.length
  let g5 := appendSubcirc g4b subTC.gates
    (fun idx => .or (outDOr (matRow idx) (matCol idx)) (outDOr (matRow idx) (matCol idx)))
  let outE (i j : Fin m) : ℕ := b5 + subTC.out i j
  -- Stage 6: `A*B = BMM(A*, B)`
  let b6 := g5.length
  let g6 := appendSubcirc g5 subBMM.gates
    (pairWire (fun i j => .or (outAStar i j) (outAStar i j)) (fun i j => .input (qTR i j)))
  let outAStarB (i j : Fin m) : ℕ := b6 + subBMM.out i j
  -- Stage 7: `Y = BMM(A*B, E)`
  let b7 := g6.length
  let g7 := appendSubcirc g6 subBMM.gates
    (pairWire (fun i j => .or (outAStarB i j) (outAStarB i j))
      (fun i j => .or (outE i j) (outE i j)))
  let outY (i j : Fin m) : ℕ := b7 + subBMM.out i j
  -- Stage 8: `Z = BMM(E, CA*)`
  let b8 := g7.length
  let g8 := appendSubcirc g7 subBMM.gates
    (pairWire (fun i j => .or (outE i j) (outE i j))
      (fun i j => .or (outCAStar i j) (outCAStar i j)))
  let outZ (i j : Fin m) : ℕ := b8 + subBMM.out i j
  -- Stage 9: `YCA* = BMM(Y, CA*)`
  let b9 := g8.length
  let g9 := appendSubcirc g8 subBMM.gates
    (pairWire (fun i j => .or (outY i j) (outY i j))
      (fun i j => .or (outCAStar i j) (outCAStar i j)))
  let outYCAStar (i j : Fin m) : ℕ := b9 + subBMM.out i j
  -- Stage 10: `X = A* ∨ YCA*`
  let b10 := g9.length
  let g10 := appendMatOr g9 outAStar outYCAStar
  let outX (i j : Fin m) : ℕ := matOrOut b10 i j
  { gates := g10
    out := fun i j =>
      Fin.addCases
        (fun i₁ => Fin.addCases (fun j₁ => outX i₁ j₁) (fun j₂ => outY i₁ j₂) (j.cast hdim))
        (fun i₂ => Fin.addCases (fun j₁ => outZ i₂ j₁) (fun j₂ => outE i₂ j₂) (j.cast hdim))
        (i.cast hdim)
    out_lt := fun i j => by
      have hlen1 : g1.length = subTC.gates.length := by simp [g1]
      have hlen2 : g2.length = g1.length + subBMM.gates.length := by simp [g2]
      have hlen3 : g3.length = g2.length + subBMM.gates.length := by simp [g3]
      have hlen4a : g4a.length = g3.length + m * m := by simp [g4a]
      have hlen4b : g4b.length = g4a.length + m * m := by simp [g4b]
      have hlen5 : g5.length = g4b.length + subTC.gates.length := by simp [g5]
      have hlen6 : g6.length = g5.length + subBMM.gates.length := by simp [g6]
      have hlen7 : g7.length = g6.length + subBMM.gates.length := by simp [g7]
      have hlen8 : g8.length = g7.length + subBMM.gates.length := by simp [g8]
      have hlen9 : g9.length = g8.length + subBMM.gates.length := by simp [g9]
      have hlen10 : g10.length = g9.length + m * m := by simp [g10]
      generalize i.cast hdim = i'
      generalize j.cast hdim = j'
      refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i' <;>
        refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j'
      · simp only [Fin.addCases_left, outX, matOrOut, b10, hlen10]
        exact Nat.add_lt_add_left (matIdx i₁ j₁).isLt g9.length
      · have hy := subBMM.out_lt i₁ j₂
        simp only [Fin.addCases_left, Fin.addCases_right, outY, b7]
        omega
      · have hz := subBMM.out_lt i₂ j₁
        simp only [Fin.addCases_right, Fin.addCases_left, outZ, b8]
        omega
      · have he := subTC.out_lt i₂ j₂
        simp only [Fin.addCases_right, outE, b5]
        omega }

/-- **Direction 2 Recursive Circuit Construction (`tcCircRecOfBmm`):**
Given a `BMM` circuit family `bmmC : ∀ k, BmmCirc (2 ^ k)`, recursively builds a `TcCirc (2 ^ k)`
implementing `fm71StarRec k` with exact size recurrence:
`size(0) = 1`, `size(k + 1) = 2 * size(k) + 6 * (bmmC k).gates.length + 3 * (2^k)^2`. -/
def tcCircRecOfBmm (bmmC : ∀ k : ℕ, BmmCirc (2 ^ k)) : (k : ℕ) → TcCirc (2 ^ k)
  | 0 =>
    { gates := [.const true]
      out := fun _ _ => 0
      out_lt := fun _ _ => by decide }
  | k + 1 => tcCircStep (tcCircRecOfBmm bmmC k) (bmmC k)

/-- Size bound for `tcCircRecOfBmm` against any upper bound `M_cost` on `BMM` size. -/
theorem tcCircRecOfBmm_size_bound (bmmC : ∀ k : ℕ, BmmCirc (2 ^ k)) (M_cost : ℕ → ℕ)
    (hsize : ∀ k : ℕ, (bmmC k).gates.length ≤ M_cost (2 ^ k)) (k : ℕ) :
    (tcCircRecOfBmm bmmC k).gates.length ≤
      fm71TcBmmWork M_cost k + 2 * (2 ^ k) ^ 2 := by
  induction k with
  | zero => simp [tcCircRecOfBmm, fm71TcBmmWork]
  | succ k ih =>
    have hstep : (tcCircRecOfBmm bmmC (k + 1)).gates.length =
        2 * (tcCircRecOfBmm bmmC k).gates.length + 6 * (bmmC k).gates.length +
          3 * (2 ^ k) ^ 2 := by
      simp only [tcCircRecOfBmm, tcCircStep, appendSubcirc_length, appendMatOr_length,
        appendMatInputs_length, List.length_nil]
      ring
    rw [hstep, fm71TcBmmWork]
    have hpow : (2 ^ (k + 1)) ^ 2 = 4 * (2 ^ k) ^ 2 := by rw [pow_succ]; ring
    have hbk := hsize k
    omega

/-- Prefix-extension helper for `appendSubcirc`. -/
private theorem evalBoolGate_appendSubcirc_prefix {m p : ℕ} (acc : List (BoolGate m))
    (sub : List (BoolGate p)) (wire : Fin p → BoolGate m) (x : Fin m → Bool)
    {t : ℕ} (ht : t < acc.length) :
    evalBoolGate (appendSubcirc acc sub wire) x t = evalBoolGate acc x t :=
  evalBoolGate_append_left acc _ x t ht

/-- Prefix-extension helper for `appendMatOr`. -/
private theorem evalBoolGate_appendMatOr_prefix {inp m : ℕ} (acc : List (BoolGate inp))
    (u v : Fin m → Fin m → ℕ) (x : Fin inp → Bool) {t : ℕ} (ht : t < acc.length) :
    evalBoolGate (appendMatOr acc u v) x t = evalBoolGate acc x t :=
  evalBoolGate_append_left acc _ x t ht

/-- Prefix-extension helper for `appendMatInputs`. -/
private theorem evalBoolGate_appendMatInputs_prefix {inp m : ℕ} (acc : List (BoolGate inp))
    (f : Fin m → Fin m → Fin inp) (x : Fin inp → Bool) {t : ℕ} (ht : t < acc.length) :
    evalBoolGate (appendMatInputs acc f) x t = evalBoolGate acc x t :=
  evalBoolGate_append_left acc _ x t ht

/-- Correctness of `tcCircRecOfBmm`: if every `bmmC k` computes `BMM_{2^k}`, then
`tcCircRecOfBmm bmmC k` computes `bmmStar` on `BoolMat (2 ^ k)`. -/
theorem tcCircRecOfBmm_computes (bmmC : ∀ k : ℕ, BmmCirc (2 ^ k))
    (hbmm : ∀ k : ℕ, (bmmC k).Computes) :
    ∀ k : ℕ, (tcCircRecOfBmm bmmC k).Computes
  | 0 => by
    intro M i j
    rw [bmmStar_one M]
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega)
    have hj : j = ⟨0, by decide⟩ := Fin.ext (by have := j.isLt; omega)
    subst hi; subst hj
    simp [tcCircRecOfBmm, evalBoolGate]
  | k + 1 => by
    have ih := tcCircRecOfBmm_computes bmmC hbmm k
    intro M i j
    let m := 2 ^ k
    let N := 2 ^ (k + 1)
    have hdim : N = m + m := by simp only [N, m, pow_succ, Nat.mul_two]
    set M' := castBoolMat hdim M
    set A := topLeft M'
    set B := topRight M'
    set C := botLeft M'
    set D := botRight M'
    set x := encodeSingleMat M
    set subTC := tcCircRecOfBmm bmmC k
    set subBMM := bmmC k
    let qTL (r c : Fin m) : Fin (N * N) :=
      matIdx ((Fin.castAdd m r).cast hdim.symm) ((Fin.castAdd m c).cast hdim.symm)
    let qTR (r c : Fin m) : Fin (N * N) :=
      matIdx ((Fin.castAdd m r).cast hdim.symm) ((Fin.natAdd m c).cast hdim.symm)
    let qBL (r c : Fin m) : Fin (N * N) :=
      matIdx ((Fin.natAdd m r).cast hdim.symm) ((Fin.castAdd m c).cast hdim.symm)
    let qBR (r c : Fin m) : Fin (N * N) :=
      matIdx ((Fin.natAdd m r).cast hdim.symm) ((Fin.natAdd m c).cast hdim.symm)
    have hxTL : ∀ r c, x (qTL r c) = A r c := fun r c => by
      simp [x, qTL, A, topLeft, M', castBoolMat]
    have hxTR : ∀ r c, x (qTR r c) = B r c := fun r c => by
      simp [x, qTR, B, topRight, M', castBoolMat]
    have hxBL : ∀ r c, x (qBL r c) = C r c := fun r c => by
      simp [x, qBL, C, botLeft, M', castBoolMat]
    have hxBR : ∀ r c, x (qBR r c) = D r c := fun r c => by
      simp [x, qBR, D, botRight, M', castBoolMat]
    -- Name the 10 stage gate lists identically to `tcCircRecOfBmm`
    set g1 := appendSubcirc ([] : List (BoolGate (N * N))) subTC.gates
      (fun idx => .input (qTL (matRow idx) (matCol idx)))
    let outAStar (r c : Fin m) : ℕ := 0 + subTC.out r c
    set b2 := g1.length
    set g2 := appendSubcirc g1 subBMM.gates
      (pairWire (fun r c => .input (qBL r c)) (fun r c => .or (outAStar r c) (outAStar r c)))
    let outCAStar (r c : Fin m) : ℕ := b2 + subBMM.out r c
    set b3 := g2.length
    set g3 := appendSubcirc g2 subBMM.gates
      (pairWire (fun r c => .or (outCAStar r c) (outCAStar r c)) (fun r c => .input (qTR r c)))
    let outCAStarB (r c : Fin m) : ℕ := b3 + subBMM.out r c
    set b4a := g3.length
    set g4a := appendMatInputs g3 qBR
    let outD (r c : Fin m) : ℕ := b4a + (matIdx r c).val
    set b4b := g4a.length
    set g4b := appendMatOr g4a outD outCAStarB
    let outDOr (r c : Fin m) : ℕ := matOrOut b4b r c
    set b5 := g4b.length
    set g5 := appendSubcirc g4b subTC.gates
      (fun idx => .or (outDOr (matRow idx) (matCol idx)) (outDOr (matRow idx) (matCol idx)))
    let outE (r c : Fin m) : ℕ := b5 + subTC.out r c
    set b6 := g5.length
    set g6 := appendSubcirc g5 subBMM.gates
      (pairWire (fun r c => .or (outAStar r c) (outAStar r c)) (fun r c => .input (qTR r c)))
    let outAStarB (r c : Fin m) : ℕ := b6 + subBMM.out r c
    set b7 := g6.length
    set g7 := appendSubcirc g6 subBMM.gates
      (pairWire (fun r c => .or (outAStarB r c) (outAStarB r c))
        (fun r c => .or (outE r c) (outE r c)))
    let outY (r c : Fin m) : ℕ := b7 + subBMM.out r c
    set b8 := g7.length
    set g8 := appendSubcirc g7 subBMM.gates
      (pairWire (fun r c => .or (outE r c) (outE r c))
        (fun r c => .or (outCAStar r c) (outCAStar r c)))
    let outZ (r c : Fin m) : ℕ := b8 + subBMM.out r c
    set b9 := g8.length
    set g9 := appendSubcirc g8 subBMM.gates
      (pairWire (fun r c => .or (outY r c) (outY r c))
        (fun r c => .or (outCAStar r c) (outCAStar r c)))
    let outYCAStar (r c : Fin m) : ℕ := b9 + subBMM.out r c
    set b10 := g9.length
    set g10 := appendMatOr g9 outAStar outYCAStar
    let outX (r c : Fin m) : ℕ := matOrOut b10 r c
    -- Index bounds for each stage
    have hb1 : ∀ r c, outAStar r c < g1.length := fun r c => by
      simp [outAStar, g1, subTC.out_lt]
    have hb2 : ∀ r c, outCAStar r c < g2.length := fun r c => by
      simp [outCAStar, g2, b2, subBMM.out_lt]
    have hb3 : ∀ r c, outCAStarB r c < g3.length := fun r c => by
      simp [outCAStarB, g3, b3, subBMM.out_lt]
    have hb4a : ∀ r c, outD r c < g4a.length := fun r c => by
      simp [outD, g4a, b4a, (matIdx r c).isLt]
    have hb4b : ∀ r c, outDOr r c < g4b.length := fun r c => by
      simp [outDOr, matOrOut, g4b, b4b, (matIdx r c).isLt]
    have hb5 : ∀ r c, outE r c < g5.length := fun r c => by
      simp [outE, g5, b5, subTC.out_lt]
    have hb6 : ∀ r c, outAStarB r c < g6.length := fun r c => by
      simp [outAStarB, g6, b6, subBMM.out_lt]
    have hb7 : ∀ r c, outY r c < g7.length := fun r c => by
      simp [outY, g7, b7, subBMM.out_lt]
    have hb8 : ∀ r c, outZ r c < g8.length := fun r c => by
      simp [outZ, g8, b8, subBMM.out_lt]
    have hb9 : ∀ r c, outYCAStar r c < g9.length := fun r c => by
      simp [outYCAStar, g9, b9, subBMM.out_lt]
    have hle12 : g1.length ≤ g2.length := by simp [g2]
    have hle23 : g2.length ≤ g3.length := by simp [g3]
    have hle34a : g3.length ≤ g4a.length := by simp [g4a]
    have hle4a4b : g4a.length ≤ g4b.length := by simp [g4b]
    have hle4b5 : g4b.length ≤ g5.length := by simp [g5]
    have hle56 : g5.length ≤ g6.length := by simp [g6]
    have hle67 : g6.length ≤ g7.length := by simp [g7]
    have hle78 : g7.length ≤ g8.length := by simp [g8]
    have hle89 : g8.length ≤ g9.length := by simp [g9]
    -- Evaluate each stage cleanly
    set As := bmmStar A
    set cAs := bmmMul C As
    set cAsB := bmmMul cAs B
    set E := bmmStar (bmmOr D cAsB)
    set AsB := bmmMul As B
    set Y := bmmMul AsB E
    set Z := bmmMul E cAs
    set YcAs := bmmMul Y cAs
    set X := bmmOr As YcAs
    have h1 : ∀ r c, evalBoolGate g1 x (outAStar r c) = As r c := by
      intro r c
      have h := evalBoolGate_appendSubcirc ([] : List (BoolGate (N * N))) subTC.gates
        (fun idx => .input (qTL (matRow idx) (matCol idx))) (fun _ => trivial) x
        (subTC.out r c) (subTC.out_lt r c)
      have hin : (fun idx => evalWireGate ([] : List (BoolGate (N * N))) x
          (.input (qTL (matRow idx) (matCol idx)))) = encodeSingleMat A := by
        funext idx; simp [evalWireGate, hxTL, encodeSingleMat]
      rw [hin] at h
      simpa only [List.length_nil, outAStar] using h.trans (ih A r c)
    have h2 : ∀ r c, evalBoolGate g2 x (outCAStar r c) = cAs r c := by
      intro r c
      have hw : ∀ idx : Fin (2 * (m * m)), WireGateValid g1.length
          (pairWire (fun r c => .input (qBL r c))
            (fun r c => .or (outAStar r c) (outAStar r c)) idx) := by
        intro idx; unfold pairWire; split_ifs
        · trivial
        · exact ⟨hb1 _ _, hb1 _ _⟩
      have h := evalBoolGate_appendSubcirc g1 subBMM.gates _ hw x
        (subBMM.out r c) (subBMM.out_lt r c)
      have hin : (fun idx => evalWireGate g1 x
          (pairWire (fun r c => .input (qBL r c))
            (fun r c => .or (outAStar r c) (outAStar r c)) idx)) = encodePairMat C As := by
        funext idx; unfold pairWire encodePairMat encodeSingleMat
        split_ifs <;> simp [evalWireGate, hxBL, h1]
      rw [hin] at h
      exact h.trans (hbmm k C As r c)
    have h3 : ∀ r c, evalBoolGate g3 x (outCAStarB r c) = cAsB r c := by
      intro r c
      have hw : ∀ idx : Fin (2 * (m * m)), WireGateValid g2.length
          (pairWire (fun r c => .or (outCAStar r c) (outCAStar r c))
            (fun r c => .input (qTR r c)) idx) := by
        intro idx; unfold pairWire; split_ifs
        · exact ⟨hb2 _ _, hb2 _ _⟩
        · trivial
      have h := evalBoolGate_appendSubcirc g2 subBMM.gates _ hw x
        (subBMM.out r c) (subBMM.out_lt r c)
      have hin : (fun idx => evalWireGate g2 x
          (pairWire (fun r c => .or (outCAStar r c) (outCAStar r c))
            (fun r c => .input (qTR r c)) idx)) = encodePairMat cAs B := by
        funext idx; unfold pairWire encodePairMat encodeSingleMat
        split_ifs <;> simp [evalWireGate, hxTR, h2]
      rw [hin] at h
      exact h.trans (hbmm k cAs B r c)
    have h4a_D : ∀ r c, evalBoolGate g4a x (outD r c) = D r c := by
      intro r c
      exact (evalBoolGate_appendMatInputs g3 qBR x r c).trans (hxBR r c)
    have h4a_cAsB : ∀ r c, evalBoolGate g4a x (outCAStarB r c) = cAsB r c := by
      intro r c
      rw [evalBoolGate_appendMatInputs_prefix g3 qBR x (hb3 r c), h3]
    have h4b : ∀ r c, evalBoolGate g4b x (outDOr r c) = bmmOr D cAsB r c := by
      intro r c
      rw [evalBoolGate_appendMatOr g4a outD outCAStarB hb4a
        (fun r' c' => lt_of_lt_of_le (hb3 r' c') hle34a) x r c, h4a_D, h4a_cAsB]
      rfl
    have h5 : ∀ r c, evalBoolGate g5 x (outE r c) = E r c := by
      intro r c
      have h := evalBoolGate_appendSubcirc g4b subTC.gates
        (fun idx => .or (outDOr (matRow idx) (matCol idx)) (outDOr (matRow idx) (matCol idx)))
        (fun idx => ⟨hb4b _ _, hb4b _ _⟩) x (subTC.out r c) (subTC.out_lt r c)
      have hin : (fun idx => evalWireGate g4b x
          (.or (outDOr (matRow idx) (matCol idx)) (outDOr (matRow idx) (matCol idx)))) =
          encodeSingleMat (bmmOr D cAsB) := by
        funext idx; simp [evalWireGate, h4b, encodeSingleMat]
      rw [hin] at h
      exact h.trans (ih (bmmOr D cAsB) r c)
    have h5_AStar : ∀ r c, evalBoolGate g5 x (outAStar r c) = As r c := by
      intro r c
      have hlt1 := hb1 r c
      rw [evalBoolGate_appendSubcirc_prefix g4b _ _ x (by omega),
        evalBoolGate_appendMatOr_prefix g4a _ _ x (by omega),
        evalBoolGate_appendMatInputs_prefix g3 _ x (by omega),
        evalBoolGate_appendSubcirc_prefix g2 _ _ x (by omega),
        evalBoolGate_appendSubcirc_prefix g1 _ _ x hlt1, h1]
    have h6 : ∀ r c, evalBoolGate g6 x (outAStarB r c) = AsB r c := by
      intro r c
      have hw : ∀ idx : Fin (2 * (m * m)), WireGateValid g5.length
          (pairWire (fun r c => .or (outAStar r c) (outAStar r c))
            (fun r c => .input (qTR r c)) idx) := by
        intro idx; unfold pairWire; split_ifs with hidx
        · have := hb1 (matRow ⟨idx.val, hidx⟩) (matCol ⟨idx.val, hidx⟩); exact ⟨by omega, by omega⟩
        · trivial
      have h := evalBoolGate_appendSubcirc g5 subBMM.gates _ hw x
        (subBMM.out r c) (subBMM.out_lt r c)
      have hin : (fun idx => evalWireGate g5 x
          (pairWire (fun r c => .or (outAStar r c) (outAStar r c))
            (fun r c => .input (qTR r c)) idx)) = encodePairMat As B := by
        funext idx; unfold pairWire encodePairMat encodeSingleMat
        split_ifs <;> simp [evalWireGate, hxTR, h5_AStar]
      rw [hin] at h
      exact h.trans (hbmm k As B r c)
    have h6_E : ∀ r c, evalBoolGate g6 x (outE r c) = E r c := fun r c => by
      rw [evalBoolGate_appendSubcirc_prefix g5 _ _ x (hb5 r c), h5]
    have h7 : ∀ r c, evalBoolGate g7 x (outY r c) = Y r c := by
      intro r c
      have hw : ∀ idx : Fin (2 * (m * m)), WireGateValid g6.length
          (@pairWire (N * N) m (fun r c => .or (outAStarB r c) (outAStarB r c))
            (fun r c => .or (outE r c) (outE r c)) idx) := by
        intro idx; unfold pairWire; split_ifs with hidx
        · exact ⟨hb6 _ _, hb6 _ _⟩
        · have := hb5 (matRow ⟨idx.val - m * m, by omega⟩) (matCol ⟨idx.val - m * m, by omega⟩)
          exact ⟨by omega, by omega⟩
      have h := evalBoolGate_appendSubcirc g6 subBMM.gates _ hw x
        (subBMM.out r c) (subBMM.out_lt r c)
      have hin : (fun idx => evalWireGate g6 x
          (@pairWire (N * N) m (fun r c => .or (outAStarB r c) (outAStarB r c))
            (fun r c => .or (outE r c) (outE r c)) idx)) = encodePairMat AsB E := by
        funext idx; unfold pairWire encodePairMat encodeSingleMat
        split_ifs <;> simp [evalWireGate, h6, h6_E]
      rw [hin] at h
      exact h.trans (hbmm k AsB E r c)
    have h7_E : ∀ r c, evalBoolGate g7 x (outE r c) = E r c := fun r c => by
      have := hb5 r c
      rw [evalBoolGate_appendSubcirc_prefix g6 _ _ x (by omega), h6_E]
    have h7_cAs : ∀ r c, evalBoolGate g7 x (outCAStar r c) = cAs r c := fun r c => by
      have := hb2 r c
      rw [evalBoolGate_appendSubcirc_prefix g6 _ _ x (by omega),
        evalBoolGate_appendSubcirc_prefix g5 _ _ x (by omega),
        evalBoolGate_appendSubcirc_prefix g4b _ _ x (by omega),
        evalBoolGate_appendMatOr_prefix g4a _ _ x (by omega),
        evalBoolGate_appendMatInputs_prefix g3 _ x (by omega),
        evalBoolGate_appendSubcirc_prefix g2 _ _ x this, h2]
    have h8 : ∀ r c, evalBoolGate g8 x (outZ r c) = Z r c := by
      intro r c
      have hw : ∀ idx : Fin (2 * (m * m)), WireGateValid g7.length
          (@pairWire (N * N) m (fun r c => .or (outE r c) (outE r c))
            (fun r c => .or (outCAStar r c) (outCAStar r c)) idx) := by
        intro idx; unfold pairWire; split_ifs with hidx
        · have := hb5 (matRow ⟨idx.val, hidx⟩) (matCol ⟨idx.val, hidx⟩)
          exact ⟨by omega, by omega⟩
        · have := hb2 (matRow ⟨idx.val - m * m, by omega⟩) (matCol ⟨idx.val - m * m, by omega⟩)
          exact ⟨by omega, by omega⟩
      have h := evalBoolGate_appendSubcirc g7 subBMM.gates _ hw x
        (subBMM.out r c) (subBMM.out_lt r c)
      have hin : (fun idx => evalWireGate g7 x
          (@pairWire (N * N) m (fun r c => .or (outE r c) (outE r c))
            (fun r c => .or (outCAStar r c) (outCAStar r c)) idx)) = encodePairMat E cAs := by
        funext idx; unfold pairWire encodePairMat encodeSingleMat
        split_ifs <;> simp [evalWireGate, h7_E, h7_cAs]
      rw [hin] at h
      exact h.trans (hbmm k E cAs r c)
    have h8_Y : ∀ r c, evalBoolGate g8 x (outY r c) = Y r c := fun r c => by
      rw [evalBoolGate_appendSubcirc_prefix g7 _ _ x (hb7 r c), h7]
    have h8_cAs : ∀ r c, evalBoolGate g8 x (outCAStar r c) = cAs r c := fun r c => by
      have := hb2 r c
      rw [evalBoolGate_appendSubcirc_prefix g7 _ _ x (by omega), h7_cAs]
    have h9 : ∀ r c, evalBoolGate g9 x (outYCAStar r c) = YcAs r c := by
      intro r c
      have hw : ∀ idx : Fin (2 * (m * m)), WireGateValid g8.length
          (@pairWire (N * N) m (fun r c => .or (outY r c) (outY r c))
            (fun r c => .or (outCAStar r c) (outCAStar r c)) idx) := by
        intro idx; unfold pairWire; split_ifs with hidx
        · have := hb7 (matRow ⟨idx.val, hidx⟩) (matCol ⟨idx.val, hidx⟩)
          exact ⟨by omega, by omega⟩
        · have := hb2 (matRow ⟨idx.val - m * m, by omega⟩) (matCol ⟨idx.val - m * m, by omega⟩)
          exact ⟨by omega, by omega⟩
      have h := evalBoolGate_appendSubcirc g8 subBMM.gates _ hw x
        (subBMM.out r c) (subBMM.out_lt r c)
      have hin : (fun idx => evalWireGate g8 x
          (@pairWire (N * N) m (fun r c => .or (outY r c) (outY r c))
            (fun r c => .or (outCAStar r c) (outCAStar r c)) idx)) = encodePairMat Y cAs := by
        funext idx; unfold pairWire encodePairMat encodeSingleMat
        split_ifs <;> simp [evalWireGate, h8_Y, h8_cAs]
      rw [hin] at h
      exact h.trans (hbmm k Y cAs r c)
    have h9_AStar : ∀ r c, evalBoolGate g9 x (outAStar r c) = As r c := fun r c => by
      have := hb1 r c
      rw [evalBoolGate_appendSubcirc_prefix g8 _ _ x (by omega),
        evalBoolGate_appendSubcirc_prefix g7 _ _ x (by omega),
        evalBoolGate_appendSubcirc_prefix g6 _ _ x (by omega),
        evalBoolGate_appendSubcirc_prefix g5 _ _ x (by omega), h5_AStar]
    have h10_X : ∀ r c, evalBoolGate g10 x (outX r c) = X r c := fun r c => by
      rw [evalBoolGate_appendMatOr g9 outAStar outYCAStar
        (fun r' c' => by have := hb1 r' c'; omega) hb9 x r c, h9_AStar, h9]
      rfl
    have h10_Y : ∀ r c, evalBoolGate g10 x (outY r c) = Y r c := fun r c => by
      have := hb7 r c
      rw [evalBoolGate_appendMatOr_prefix g9 _ _ x (by omega),
        evalBoolGate_appendSubcirc_prefix g8 _ _ x (by omega), h8_Y]
    have h10_Z : ∀ r c, evalBoolGate g10 x (outZ r c) = Z r c := fun r c => by
      have := hb8 r c
      rw [evalBoolGate_appendMatOr_prefix g9 _ _ x (by omega),
        evalBoolGate_appendSubcirc_prefix g8 _ _ x this, h8]
    have h10_E : ∀ r c, evalBoolGate g10 x (outE r c) = E r c := fun r c => by
      have := hb5 r c
      rw [evalBoolGate_appendMatOr_prefix g9 _ _ x (by omega),
        evalBoolGate_appendSubcirc_prefix g8 _ _ x (by omega),
        evalBoolGate_appendSubcirc_prefix g7 _ _ x (by omega), h7_E]
    -- Compare the 4 output quadrants against `fm71_block_star_identity`
    have hblock := fm71_block_star_identity A B C D
    rw [block2x2_split M'] at hblock
    have hstarM : bmmStar M = castBoolMat hdim.symm (block2x2 X Y Z E) := by
      have hXeq : X = bmmOr As (bmmMul (bmmMul (bmmMul (bmmMul As B) E) C) As) := by
        simp only [X, YcAs, Y, AsB, cAs, bmmMul_assoc]
      have hZeq : Z = bmmMul (bmmMul E C) As := by
        simp only [Z, cAs, bmmMul_assoc]
      have h1' : bmmStar M' = block2x2 X Y Z E := by
        rw [hXeq, hZeq]; exact hblock
      calc bmmStar M = castBoolMat hdim.symm (castBoolMat hdim (bmmStar M)) := by
            rw [castBoolMat_trans, castBoolMat_refl]
        _ = castBoolMat hdim.symm (bmmStar M') := by rw [castBoolMat_star]
        _ = castBoolMat hdim.symm (block2x2 X Y Z E) := by rw [h1']
    rw [hstarM]
    change evalBoolGate g10 x (Fin.addCases
      (fun i₁ => Fin.addCases (fun j₁ => outX i₁ j₁) (fun j₂ => outY i₁ j₂) (j.cast hdim))
      (fun i₂ => Fin.addCases (fun j₁ => outZ i₂ j₁) (fun j₂ => outE i₂ j₂) (j.cast hdim))
      (i.cast hdim)) =
      block2x2 X Y Z E (i.cast hdim) (j.cast hdim)
    generalize i.cast hdim = i'
    generalize j.cast hdim = j'
    by_cases hi : i'.val < m
    · have hi_eq : i' = Fin.castAdd m ⟨i'.val, hi⟩ := Fin.ext rfl
      rw [hi_eq]
      by_cases hj : j'.val < m
      · have hj_eq : j' = Fin.castAdd m ⟨j'.val, hj⟩ := Fin.ext rfl
        rw [hj_eq]; simp only [block2x2, Fin.addCases_left]; exact h10_X _ _
      · have hj_eq : j' = Fin.natAdd m ⟨j'.val - m, by omega⟩ := Fin.ext (by simp; omega)
        rw [hj_eq]; simp only [block2x2, Fin.addCases_left, Fin.addCases_right]; exact h10_Y _ _
    · have hi_eq : i' = Fin.natAdd m ⟨i'.val - m, by omega⟩ := Fin.ext (by simp; omega)
      rw [hi_eq]
      by_cases hj : j'.val < m
      · have hj_eq : j' = Fin.castAdd m ⟨j'.val, hj⟩ := Fin.ext rfl
        rw [hj_eq]; simp only [block2x2, Fin.addCases_right, Fin.addCases_left]; exact h10_Z _ _
      · have hj_eq : j' = Fin.natAdd m ⟨j'.val - m, by omega⟩ := Fin.ext (by simp; omega)
        rw [hj_eq]; simp only [block2x2, Fin.addCases_right]; exact h10_E _ _

/-- **Direction 2 General-`n` Circuit Compilation (`tcCircGeneralOfBmm`):**
Pads `n` to `N = 2 ^ Nat.clog 2 n` with `.const false` inputs (zero gate overhead) and
runs `tcCircRecOfBmm bmmC (Nat.clog 2 n)`. -/
def tcCircGeneralOfBmm (bmmC : ∀ k : ℕ, BmmCirc (2 ^ k)) (n : ℕ) : TcCirc n :=
  let k := Nat.clog 2 n
  let N := 2 ^ k
  have hle : n ≤ N := Nat.le_pow_clog (by decide : 1 < 2) n
  let sub := tcCircRecOfBmm bmmC k
  { gates := rewireBoolGates sub.gates fun idx =>
      let r := (matRow idx).val
      let c := (matCol idx).val
      if hr : r < n then
        if hc : c < n then .input (matIdx ⟨r, hr⟩ ⟨c, hc⟩) else .const false
      else .const false
    out := fun i j => sub.out ⟨i.val, lt_of_lt_of_le i.isLt hle⟩ ⟨j.val, lt_of_lt_of_le j.isLt hle⟩
    out_lt := fun i j => by
      simp only [rewireBoolGates, List.length_map]
      exact sub.out_lt _ _ }

/-- Size of `tcCircGeneralOfBmm` equals size of the padded power-of-two circuit. -/
@[simp] theorem tcCircGeneralOfBmm_size (bmmC : ∀ k : ℕ, BmmCirc (2 ^ k)) (n : ℕ) :
    (tcCircGeneralOfBmm bmmC n).gates.length = (tcCircRecOfBmm bmmC (Nat.clog 2 n)).gates.length := by
  simp [tcCircGeneralOfBmm, rewireBoolGates]

/-- Entry evaluation of `padBoolMat h M`. -/
private theorem padBoolMat_apply {n N : ℕ} (h : n ≤ N) (M : BoolMat n) (r c : Fin N) :
    padBoolMat h M r c =
      if hr : r.val < n then
        if hc : c.val < n then M ⟨r.val, hr⟩ ⟨c.val, hc⟩ else false
      else false := by
  have hcast_left : ∀ {a b : ℕ} (x : Fin (a + b)) (hx : x.val < a),
      x = Fin.castAdd b ⟨x.val, hx⟩ := fun x _ => Fin.ext rfl
  have hcast_right : ∀ {a b : ℕ} (x : Fin (a + b)) (hx : a ≤ x.val),
      x = Fin.natAdd a ⟨x.val - a, by omega⟩ := fun x hx => Fin.ext (by simp [hx])
  unfold padBoolMat castBoolMat block2x2
  set r' : Fin (n + (N - n)) := r.cast (Nat.add_sub_of_le h).symm
  set c' : Fin (n + (N - n)) := c.cast (Nat.add_sub_of_le h).symm
  have hrLt : r.val < N := r.isLt
  have hcLt : c.val < N := c.isLt
  have hr_eq : r'.val = r.val := rfl
  have hc_eq : c'.val = c.val := rfl
  by_cases hr : r.val < n
  · rw [hcast_left r' (by omega), Fin.addCases_left]
    by_cases hc : c.val < n
    · rw [hcast_left c' (by omega), Fin.addCases_left]
      simp [hr, hc, hr_eq, hc_eq]
    · rw [hcast_right c' (by omega), Fin.addCases_right]
      simp [hr, hc]
  · rw [hcast_right r' (by omega), Fin.addCases_right]
    by_cases hc : c.val < n
    · rw [hcast_left c' (by omega), Fin.addCases_left]
      simp [hr]
    · rw [hcast_right c' (by omega), Fin.addCases_right]
      simp [hr]

/-- Correctness of `tcCircGeneralOfBmm` for every `n : ℕ`. -/
theorem tcCircGeneralOfBmm_computes (bmmC : ∀ k : ℕ, BmmCirc (2 ^ k))
    (hbmm : ∀ k : ℕ, (bmmC k).Computes) (n : ℕ) :
    (tcCircGeneralOfBmm bmmC n).Computes := by
  intro M i j
  set k := Nat.clog 2 n
  set N := 2 ^ k
  have hle : n ≤ N := Nat.le_pow_clog (by decide : 1 < 2) n
  let P : BoolMat N := padBoolMat hle M
  have heval : evalBoolGate (tcCircGeneralOfBmm bmmC n).gates (encodeSingleMat M)
      ((tcCircGeneralOfBmm bmmC n).out i j) =
      evalBoolGate (tcCircRecOfBmm bmmC k).gates (encodeSingleMat P)
        ((tcCircRecOfBmm bmmC k).out
          ⟨i.val, lt_of_lt_of_le i.isLt hle⟩ ⟨j.val, lt_of_lt_of_le j.isLt hle⟩) := by
    apply evalBoolGate_rewire
    intro idx
    simp only [encodeSingleMat, P, padBoolMat_apply]
    by_cases hr : (matRow idx).val < n
    · by_cases hc : (matCol idx).val < n
      · left
        refine ⟨matIdx ⟨(matRow idx).val, hr⟩ ⟨(matCol idx).val, hc⟩, ?_, ?_⟩
        · simp [hr, hc]
        · simp [hr, hc]
      · right; exact ⟨false, by simp [hr, hc], by simp [hr, hc]⟩
    · right; exact ⟨false, by simp [hr], by simp [hr]⟩
  rw [heval, tcCircRecOfBmm_computes bmmC hbmm k P]
  have hunpad := unpadBoolMat_bmmStar_padBoolMat hle M
  rw [← hunpad]
  unfold unpadBoolMat topLeft castBoolMat
  rfl

/-- A `BMM` Boolean circuit family achieving rational exponent `p / q` (`size(n)^q ≤ C * n^p`). -/
def HasBmmCircExp (p q : ℕ) : Prop :=
  ∃ (C : ℕ) (circ : ∀ n : ℕ, BmmCirc n),
    (∀ n, (circ n).Computes) ∧ ∀ n, 1 ≤ n → (circ n).gates.length ^ q ≤ C * n ^ p

/-- A `TC` Boolean circuit family achieving rational exponent `p / q` (`size(n)^q ≤ C * n^p`). -/
def HasTcCircExp (p q : ℕ) : Prop :=
  ∃ (C : ℕ) (circ : ∀ n : ℕ, TcCirc n),
    (∀ n, (circ n).Computes) ∧ ∀ n, 1 ≤ n → (circ n).gates.length ^ q ≤ C * n ^ p

/-- Existence of a sub-cubic Boolean circuit family for `BMM` (rational exponent `2 ≤ p/q < 3`). -/
def HasSubcubicBmmCirc : Prop :=
  ∃ p q : ℕ, 0 < q ∧ 2 * q ≤ p ∧ p < 3 * q ∧ HasBmmCircExp p q

/-- Existence of a sub-cubic Boolean circuit family for `TC` (rational exponent `2 ≤ p/q < 3`). -/
def HasSubcubicTcCirc : Prop :=
  ∃ p q : ℕ, 0 < q ∧ 2 * q ≤ p ∧ p < 3 * q ∧ HasTcCircExp p q

/-- **Flagship Theorem 1 (`fm71_bmm_equiv_tc_complexity` — Fischer–Meyer Main Equivalence):**
For EVERY rational exponent `p / q ≥ 2` (`0 < q ∧ 2 * q ≤ p`), Boolean Matrix Multiplication
admits `O(n^{p/q})`-size Boolean circuits if and only if Directed Graph Transitive Closure
admits `O(n^{p/q})`-size Boolean circuits. -/
theorem fm71_bmm_equiv_tc_complexity {p q : ℕ} (hq : 0 < q) (hpq : 2 * q ≤ p) :
    HasBmmCircExp p q ↔ HasTcCircExp p q := by
  constructor
  · rintro ⟨C, bmmF, hcomp, hbound⟩
    refine ⟨2 ^ q * (3 ^ q * C + 2 ^ q) * 2 ^ p,
      fun n => tcCircGeneralOfBmm (fun k => bmmF (2 ^ k)) n,
      fun n => tcCircGeneralOfBmm_computes (fun k => bmmF (2 ^ k)) (fun k => hcomp (2 ^ k)) n,
      fun n hn => ?_⟩
    rw [tcCircGeneralOfBmm_size]
    set k := Nat.clog 2 n
    have hM : ∀ m : ℕ, 1 ≤ m → ((bmmF m).gates.length) ^ q ≤ C * m ^ p := hbound
    have hsz := tcCircRecOfBmm_size_bound (fun j => bmmF (2 ^ j))
      (fun m => (bmmF m).gates.length) (fun _ => le_refl _) k
    have hbmm_work := (fm71_tc_cost_poly_exp (fun m => (bmmF m).gates.length) hq hpq hM k).1
    have hor : (2 * (2 ^ k) ^ 2) ^ q ≤ 2 ^ q * (2 ^ k) ^ p := by
      rw [mul_pow, ← pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.one_le_two_pow hpq)
    have hadd_pow : ∀ a b : ℕ, (a + b) ^ q ≤ 2 ^ q * (a ^ q + b ^ q) := by
      intro a b
      rcases le_total a b with hab | hba
      · calc (a + b) ^ q ≤ (2 * b) ^ q := Nat.pow_le_pow_left (by omega) q
          _ = 2 ^ q * b ^ q := mul_pow 2 b q
          _ ≤ 2 ^ q * (a ^ q + b ^ q) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
      · calc (a + b) ^ q ≤ (2 * a) ^ q := Nat.pow_le_pow_left (by omega) q
          _ = 2 ^ q * a ^ q := mul_pow 2 a q
          _ ≤ 2 ^ q * (a ^ q + b ^ q) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    have hpad : 2 ^ k ≤ 2 * n := Nat.le_of_lt (fm71_pad_dim_bounds hn).2
    have hpadp : (2 ^ k) ^ p ≤ 2 ^ p * n ^ p := by
      calc (2 ^ k) ^ p ≤ (2 * n) ^ p := Nat.pow_le_pow_left hpad p
        _ = 2 ^ p * n ^ p := mul_pow 2 n p
    calc (tcCircRecOfBmm (fun j => bmmF (2 ^ j)) k).gates.length ^ q
        ≤ (fm71TcBmmWork (fun m => (bmmF m).gates.length) k + 2 * (2 ^ k) ^ 2) ^ q :=
          Nat.pow_le_pow_left hsz q
      _ ≤ 2 ^ q * (fm71TcBmmWork (fun m => (bmmF m).gates.length) k ^ q +
            (2 * (2 ^ k) ^ 2) ^ q) := hadd_pow _ _
      _ ≤ 2 ^ q * (3 ^ q * C * (2 ^ k) ^ p + 2 ^ q * (2 ^ k) ^ p) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add hbmm_work hor)
      _ = 2 ^ q * (3 ^ q * C + 2 ^ q) * (2 ^ k) ^ p := by ring
      _ ≤ 2 ^ q * (3 ^ q * C + 2 ^ q) * (2 ^ p * n ^ p) := Nat.mul_le_mul_left _ hpadp
      _ = 2 ^ q * (3 ^ q * C + 2 ^ q) * 2 ^ p * n ^ p := by ring
  · rintro ⟨C, tcF, hcomp, hbound⟩
    refine ⟨C * 3 ^ p, fun n => bmmCircOfTcCirc (tcF (3 * n)),
      fun n => bmmCircOfTcCirc_computes (tcF (3 * n)) (hcomp (3 * n)), fun n hn => ?_⟩
    rw [bmmCircOfTcCirc_size]
    have h3 : 1 ≤ 3 * n := by omega
    calc (tcF (3 * n)).gates.length ^ q
        ≤ C * (3 * n) ^ p := hbound (3 * n) h3
      _ = C * (3 ^ p * n ^ p) := by rw [mul_pow]
      _ = C * 3 ^ p * n ^ p := by ring

/-- **Sub-Cubic Corollary (`fm71_subcubic_bmm_iff_subcubic_tc`):**
Sub-cubic Boolean circuits exist for `BMM` if and only if they exist for `TC`. -/
theorem fm71_subcubic_bmm_iff_subcubic_tc :
    HasSubcubicBmmCirc ↔ HasSubcubicTcCirc := by
  constructor
  · rintro ⟨p, q, hq, hpq, hlt, hBmm⟩
    exact ⟨p, q, hq, hpq, hlt, (fm71_bmm_equiv_tc_complexity hq hpq).mp hBmm⟩
  · rintro ⟨p, q, hq, hpq, hlt, hTc⟩
    exact ⟨p, q, hq, hpq, hlt, (fm71_bmm_equiv_tc_complexity hq hpq).mpr hTc⟩

/-- **Abstract Regular Cost-Model Equivalence (`fm71_bmm_equiv_tc_abstract`):**
For ANY cost functions `T_BMM, T_TC : ℕ → ℕ` coupled by the Fischer–Meyer reduction inequalities
(`T_BMM n ≤ T_TC (3 * n) + c₁ * n²` and `T_TC n ≤ fm71TcCost T_BMM (fun m => m²) (Nat.clog 2 n)`)
and any rational exponent `p / q ≥ 2`, `T_BMM` is `O(n^{p/q})` iff `T_TC` is `O(n^{p/q})`. -/
theorem fm71_bmm_equiv_tc_abstract (T_BMM T_TC : ℕ → ℕ) (c₁ : ℕ)
    (h1 : ∀ n, 1 ≤ n → T_BMM n ≤ T_TC (3 * n) + c₁ * n ^ 2)
    (h2 : ∀ n, 1 ≤ n → T_TC n ≤ fm71TcCost T_BMM (fun m => m ^ 2) (Nat.clog 2 n))
    {p q : ℕ} (hq : 0 < q) (hpq : 2 * q ≤ p) :
    (∃ C : ℕ, ∀ n, 1 ≤ n → T_BMM n ^ q ≤ C * n ^ p) ↔
      (∃ C : ℕ, ∀ n, 1 ≤ n → T_TC n ^ q ≤ C * n ^ p) := by
  constructor
  · rintro ⟨C, hB⟩
    refine ⟨2 ^ q * (3 ^ q * C + 1) * 2 ^ p, fun n hn => ?_⟩
    set k := Nat.clog 2 n
    have hcost := (fm71_tc_cost_poly_exp T_BMM hq hpq hB k).2
    have hpad : (2 ^ k) ^ p ≤ 2 ^ p * n ^ p := by
      calc (2 ^ k) ^ p ≤ (2 * n) ^ p := Nat.pow_le_pow_left (Nat.le_of_lt (fm71_pad_dim_bounds hn).2) p
        _ = 2 ^ p * n ^ p := mul_pow 2 n p
    calc T_TC n ^ q
        ≤ (fm71TcCost T_BMM (fun m => m ^ 2) k) ^ q := Nat.pow_le_pow_left (h2 n hn) q
      _ ≤ 2 ^ q * (3 ^ q * C + 1) * (2 ^ k) ^ p := hcost
      _ ≤ 2 ^ q * (3 ^ q * C + 1) * (2 ^ p * n ^ p) := Nat.mul_le_mul_left _ hpad
      _ = 2 ^ q * (3 ^ q * C + 1) * 2 ^ p * n ^ p := by ring
  · rintro ⟨C, hT⟩
    refine ⟨2 ^ q * (C * 3 ^ p + c₁ ^ q), fun n hn => ?_⟩
    have hadd_pow : ∀ a b : ℕ, (a + b) ^ q ≤ 2 ^ q * (a ^ q + b ^ q) := by
      intro a b
      rcases le_total a b with hab | hba
      · calc (a + b) ^ q ≤ (2 * b) ^ q := Nat.pow_le_pow_left (by omega) q
          _ = 2 ^ q * b ^ q := mul_pow 2 b q
          _ ≤ 2 ^ q * (a ^ q + b ^ q) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
      · calc (a + b) ^ q ≤ (2 * a) ^ q := Nat.pow_le_pow_left (by omega) q
          _ = 2 ^ q * a ^ q := mul_pow 2 a q
          _ ≤ 2 ^ q * (a ^ q + b ^ q) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    have h3 : T_TC (3 * n) ^ q ≤ C * 3 ^ p * n ^ p := by
      calc T_TC (3 * n) ^ q ≤ C * (3 * n) ^ p := hT (3 * n) (by omega)
        _ = C * 3 ^ p * n ^ p := by rw [mul_pow]; ring
    have hsq : (c₁ * n ^ 2) ^ q ≤ c₁ ^ q * n ^ p := by
      rw [mul_pow, ← pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn hpq)
    calc T_BMM n ^ q
        ≤ (T_TC (3 * n) + c₁ * n ^ 2) ^ q := Nat.pow_le_pow_left (h1 n hn) q
      _ ≤ 2 ^ q * (T_TC (3 * n) ^ q + (c₁ * n ^ 2) ^ q) := hadd_pow _ _
      _ ≤ 2 ^ q * (C * 3 ^ p * n ^ p + c₁ ^ q * n ^ p) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add h3 hsq)
      _ = 2 ^ q * (C * 3 ^ p + c₁ ^ q) * n ^ p := by ring

/-! ## Section 2: Iterative Squaring `NC²` Circuit for Transitive Closure -/

/-- Build a balanced binary `OR`-tree over a list of gate indices `ws`, returning `(gates', root)`.
The depth of `root` increases by at most `Nat.clog 2 ws.length` over the maximum depth of `ws`. -/
def appendBalancedOr {m : ℕ} (acc : List (BoolGate m)) :
    (fuel : ℕ) → List ℕ → List (BoolGate m) × ℕ
  | _, [] => (acc ++ [.const false], acc.length)
  | _, [w] => (acc, w)
  | 0, w :: _ => (acc, w)
  | fuel + 1, ws =>
    let half := ws.length / 2
    let left := ws.take half
    let right := ws.drop half
    let (acc₁, r₁) := appendBalancedOr acc fuel left
    let (acc₂, r₂) := appendBalancedOr acc₁ fuel right
    (acc₂ ++ [.or r₁ r₂], acc₂.length)

/-- Structural invariants (prefix extension, output validity, evaluation, and depth bound)
of `appendBalancedOr`. -/
theorem appendBalancedOr_spec {m : ℕ} :
    ∀ (fuel : ℕ) (acc : List (BoolGate m)) (ws : List ℕ) (D : ℕ) (x : Fin m → Bool),
      ws.length ≤ 2 ^ fuel →
      (∀ w ∈ ws, w < acc.length) →
      (∀ w ∈ ws, gateDepth acc w ≤ D) →
      let res := appendBalancedOr acc fuel ws
      (∃ ext, res.1 = acc ++ ext) ∧
      res.2 < res.1.length ∧
      evalBoolGate res.1 x res.2 = ws.any (fun w => evalBoolGate acc x w) ∧
      gateDepth res.1 res.2 ≤ D + fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro acc ws D x hlen hlt hdep
    cases ws with
    | nil =>
      refine ⟨⟨[.const false], rfl⟩, by simp [appendBalancedOr], ?_, ?_⟩
      · simp only [appendBalancedOr]; rw [evalBoolGate]; simp
      · simp only [appendBalancedOr]; rw [gateDepth]; simp
    | cons w ws' =>
      cases ws' with
      | nil =>
        refine ⟨⟨[], by simp [appendBalancedOr]⟩, hlt w (by simp), by simp [appendBalancedOr],
          by simpa [appendBalancedOr] using hdep w (by simp)⟩
      | cons _ _ =>
        simp at hlen
  | succ fuel ih =>
    intro acc ws D x hlen hlt hdep
    cases ws with
    | nil =>
      refine ⟨⟨[.const false], rfl⟩, by simp [appendBalancedOr], ?_, ?_⟩
      · simp only [appendBalancedOr]; rw [evalBoolGate]; simp
      · simp only [appendBalancedOr]; rw [gateDepth]; simp
    | cons w₁ ws₁ =>
      cases ws₁ with
      | nil =>
        refine ⟨⟨[], by simp [appendBalancedOr]⟩, hlt w₁ (by simp), by simp [appendBalancedOr],
          by
            have hd := hdep w₁ (by simp)
            simp only [appendBalancedOr]
            omega⟩
      | cons w₂ ws₂ =>
        set ws := w₁ :: w₂ :: ws₂
        set half := ws.length / 2
        have h2le : 2 ≤ ws.length := by simp [ws]
        have hleft_len : (ws.take half).length ≤ 2 ^ fuel := by
          simp only [List.length_take, half]
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
          omega
        have hright_len : (ws.drop half).length ≤ 2 ^ fuel := by
          simp only [List.length_drop, half]
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
          omega
        have hmem_take : ∀ w ∈ ws.take half, w ∈ ws := fun w hw => List.mem_of_mem_take hw
        have hmem_drop : ∀ w ∈ ws.drop half, w ∈ ws := fun w hw => List.mem_of_mem_drop hw
        have h1 := ih acc (ws.take half) D x hleft_len
          (fun w hw => hlt w (hmem_take w hw))
          (fun w hw => hdep w (hmem_take w hw))
        rcases h1 with ⟨⟨ext₁, heq₁⟩, hr1_lt, hr1_eval, hr1_dep⟩
        set acc₁ := (appendBalancedOr acc fuel (ws.take half)).1
        set r₁ := (appendBalancedOr acc fuel (ws.take half)).2
        have h2 := ih acc₁ (ws.drop half) D x hright_len
          (fun w hw => by
            have := hlt w (hmem_drop w hw); rw [heq₁, List.length_append]; omega)
          (fun w hw => by
            have hltw := hlt w (hmem_drop w hw)
            rw [heq₁, gateDepth_append_left acc ext₁ w hltw]
            exact hdep w (hmem_drop w hw))
        rcases h2 with ⟨⟨ext₂, heq₂⟩, hr2_lt, hr2_eval, hr2_dep⟩
        set acc₂ := (appendBalancedOr acc₁ fuel (ws.drop half)).1
        set r₂ := (appendBalancedOr acc₁ fuel (ws.drop half)).2
        have hfull : appendBalancedOr acc (fuel + 1) ws = (acc₂ ++ [.or r₁ r₂], acc₂.length) := by
          simp only [appendBalancedOr, ws, half, acc₁, r₁, acc₂, r₂]
        rw [hfull]
        have hr1_lt2 : r₁ < acc₂.length := by rw [heq₂, List.length_append]; omega
        refine ⟨⟨ext₁ ++ ext₂ ++ [.or r₁ r₂], by rw [heq₂, heq₁]; simp [List.append_assoc]⟩,
          by simp, ?_, ?_⟩
        · rw [evalBoolGate]
          have hget : (acc₂ ++ [.or r₁ r₂])[acc₂.length]? = some (.or r₁ r₂) := by
            simp
          rw [hget]
          simp only [hr1_lt2, hr2_lt, dite_true]
          rw [evalBoolGate_append_left acc₂ [.or r₁ r₂] x r₁ hr1_lt2,
            evalBoolGate_append_left acc₂ [.or r₁ r₂] x r₂ hr2_lt,
            heq₂, evalBoolGate_append_left acc₁ ext₂ x r₁ hr1_lt, hr1_eval]
          rw [← heq₂, hr2_eval]
          have hdrop_eval : (ws.drop half).any (fun w => evalBoolGate acc₁ x w) =
              (ws.drop half).any (fun w => evalBoolGate acc x w) := by
            rw [Bool.eq_iff_iff]
            simp only [List.any_eq_true]
            constructor
            · rintro ⟨w, hw, hev⟩
              exact ⟨w, hw, by rwa [heq₁, evalBoolGate_append_left acc ext₁ x w (hlt w (hmem_drop w hw))] at hev⟩
            · rintro ⟨w, hw, hev⟩
              exact ⟨w, hw, by rw [heq₁, evalBoolGate_append_left acc ext₁ x w (hlt w (hmem_drop w hw))]; exact hev⟩
          rw [hdrop_eval]
          have hsplit : ws = ws.take half ++ ws.drop half := (List.take_append_drop half ws).symm
          conv_rhs => rw [hsplit, List.any_append]
        · rw [gateDepth]
          have hget : (acc₂ ++ [.or r₁ r₂])[acc₂.length]? = some (.or r₁ r₂) := by simp
          rw [hget]
          simp only [hr1_lt2, hr2_lt, dite_true]
          rw [gateDepth_append_left acc₂ [.or r₁ r₂] r₁ hr1_lt2,
            gateDepth_append_left acc₂ [.or r₁ r₂] r₂ hr2_lt,
            heq₂, gateDepth_append_left acc₁ ext₂ r₁ hr1_lt, ← heq₂]
          omega

/-- Append one squaring layer `B ↦ B ⊗ B` onto `acc`, given current matrix gate indices
`cur : Fin n → Fin n → ℕ`, using `n³` `AND` gates and balanced `OR`-trees of depth `Nat.clog 2 n`. -/
def appendSquareLayer {inp : ℕ} (n : ℕ) (acc : List (BoolGate inp))
    (cur : Fin n → Fin n → ℕ) : List (BoolGate inp) × (Fin n → Fin n → ℕ) :=
  let fuel := Nat.clog 2 n
  let stepEntry (st : List (BoolGate inp) × (Fin n → Fin n → ℕ)) (idx : Fin (n * n)) :
      List (BoolGate inp) × (Fin n → Fin n → ℕ) :=
    let i := matRow idx
    let j := matCol idx
    let base := st.1.length
    let ands : List (BoolGate inp) :=
      (List.finRange n).map fun k => .and (cur i k) (cur k j)
    let acc1 := st.1 ++ ands
    let ws : List ℕ := (List.finRange n).map fun k => base + k.val
    let (acc2, root) := appendBalancedOr acc1 fuel ws
    (acc2, fun r c => if r = i ∧ c = j then root else st.2 r c)
  (List.finRange (n * n)).foldl stepEntry (acc, cur)

/-- Correctness and depth bound of `appendSquareLayer`: increases depth by at most
`Nat.clog 2 n + 1` and squares the matrix represented by `cur`. -/
theorem appendSquareLayer_spec {inp : ℕ} (n : ℕ) (acc : List (BoolGate inp))
    (cur : Fin n → Fin n → ℕ) (D : ℕ) (B : BoolMat n) (x : Fin inp → Bool)
    (hcur_lt : ∀ i j, cur i j < acc.length)
    (hcur_dep : ∀ i j, gateDepth acc (cur i j) ≤ D)
    (hcur_eval : ∀ i j, evalBoolGate acc x (cur i j) = B i j) :
    let res := appendSquareLayer n acc cur
    (∃ ext, res.1 = acc ++ ext) ∧
    (∀ i j, res.2 i j < res.1.length) ∧
    (∀ i j, gateDepth res.1 (res.2 i j) ≤ D + (Nat.clog 2 n + 1)) ∧
    (∀ i j, evalBoolGate res.1 x (res.2 i j) = bmmMul B B i j) := by
  set fuel := Nat.clog 2 n
  have hn_le : n ≤ 2 ^ fuel := Nat.le_pow_clog (by decide : 1 < 2) n
  let stepEntry (st : List (BoolGate inp) × (Fin n → Fin n → ℕ)) (idx : Fin (n * n)) :
      List (BoolGate inp) × (Fin n → Fin n → ℕ) :=
    let i := matRow idx
    let j := matCol idx
    let base := st.1.length
    let ands : List (BoolGate inp) :=
      (List.finRange n).map fun k => .and (cur i k) (cur k j)
    let acc1 := st.1 ++ ands
    let ws : List ℕ := (List.finRange n).map fun k => base + k.val
    let (acc2, root) := appendBalancedOr acc1 fuel ws
    (acc2, fun r c => if r = i ∧ c = j then root else st.2 r c)
  -- Invariant over any prefix `L` of `List.finRange (n * n)`
  have hfold : ∀ (L : List (Fin (n * n))),
      let res := L.foldl stepEntry (acc, cur)
      (∃ ext, res.1 = acc ++ ext) ∧
      (∀ i j, res.2 i j < res.1.length) ∧
      (∀ i j, matIdx i j ∈ L →
        gateDepth res.1 (res.2 i j) ≤ D + (fuel + 1) ∧
        evalBoolGate res.1 x (res.2 i j) = bmmMul B B i j) := by
    intro L
    induction L using List.reverseRecOn with
    | nil =>
      refine ⟨⟨[], by simp⟩, hcur_lt, fun i j hmem => by simp at hmem⟩
    | append_singleton L idx ih =>
      rcases ih with ⟨⟨ext0, heq0⟩, hlt0, hdone0⟩
      set st := L.foldl stepEntry (acc, cur)
      set i₀ := matRow idx
      set j₀ := matCol idx
      set base := st.1.length
      set ands : List (BoolGate inp) := (List.finRange n).map fun k => .and (cur i₀ k) (cur k j₀)
      set acc1 := st.1 ++ ands
      set ws : List ℕ := (List.finRange n).map fun k => base + k.val
      have hws_len : ws.length ≤ 2 ^ fuel := by simpa [ws] using hn_le
      have hws_lt : ∀ w ∈ ws, w < acc1.length := by
        intro w hw
        simp only [ws, List.mem_map, List.mem_finRange, true_and] at hw
        rcases hw with ⟨k, rfl⟩
        simp [acc1, ands, base, k.isLt]
      have hcur_st : ∀ r c, cur r c < base := fun r c => by
        rw [show base = st.1.length from rfl, heq0, List.length_append]
        have := hcur_lt r c; omega
      have hws_dep : ∀ w ∈ ws, gateDepth acc1 w ≤ D + 1 := by
        intro w hw
        simp only [ws, List.mem_map, List.mem_finRange, true_and] at hw
        rcases hw with ⟨k, rfl⟩
        rw [gateDepth]
        have hget : acc1[base + k.val]? = some (.and (cur i₀ k) (cur k j₀)) := by
          simp [acc1, ands, base, k.isLt]
        rw [hget]
        have hk1 : cur i₀ k < base + k.val := lt_of_lt_of_le (hcur_st i₀ k) (Nat.le_add_right _ _)
        have hk2 : cur k j₀ < base + k.val := lt_of_lt_of_le (hcur_st k j₀) (Nat.le_add_right _ _)
        simp only [hk1, hk2, dite_true]
        rw [show acc1 = st.1 ++ ands from rfl,
          gateDepth_append_left st.1 ands _ (hcur_st i₀ k),
          gateDepth_append_left st.1 ands _ (hcur_st k j₀),
          heq0,
          gateDepth_append_left acc ext0 _ (hcur_lt i₀ k),
          gateDepth_append_left acc ext0 _ (hcur_lt k j₀)]
        have d1 := hcur_dep i₀ k
        have d2 := hcur_dep k j₀
        omega
      have hws_eval : ∀ k : Fin n, evalBoolGate acc1 x (base + k.val) = (B i₀ k && B k j₀) := by
        intro k
        rw [evalBoolGate]
        have hget : acc1[base + k.val]? = some (.and (cur i₀ k) (cur k j₀)) := by
          simp [acc1, ands, base, k.isLt]
        rw [hget]
        have hk1 : cur i₀ k < base + k.val := lt_of_lt_of_le (hcur_st i₀ k) (Nat.le_add_right _ _)
        have hk2 : cur k j₀ < base + k.val := lt_of_lt_of_le (hcur_st k j₀) (Nat.le_add_right _ _)
        simp only [hk1, hk2, dite_true]
        rw [show acc1 = st.1 ++ ands from rfl,
          evalBoolGate_append_left st.1 ands x _ (hcur_st i₀ k),
          evalBoolGate_append_left st.1 ands x _ (hcur_st k j₀),
          heq0,
          evalBoolGate_append_left acc ext0 x _ (hcur_lt i₀ k),
          evalBoolGate_append_left acc ext0 x _ (hcur_lt k j₀),
          hcur_eval, hcur_eval]
      have hor := appendBalancedOr_spec fuel acc1 ws (D + 1) x hws_len hws_lt hws_dep
      rcases hor with ⟨⟨ext2, heq2⟩, hroot_lt, hroot_eval, hroot_dep⟩
      set acc2 := (appendBalancedOr acc1 fuel ws).1
      set root := (appendBalancedOr acc1 fuel ws).2
      have hstep_eq : (L ++ [idx]).foldl stepEntry (acc, cur) =
          (acc2, fun r c => if r = i₀ ∧ c = j₀ then root else st.2 r c) := by
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hstep_eq]
      have hext_st : acc2 = st.1 ++ (ands ++ ext2) := by
        rw [heq2]; simp [acc1, List.append_assoc]
      refine ⟨⟨ext0 ++ (ands ++ ext2), by rw [hext_st, heq0, List.append_assoc]⟩, ?_, ?_⟩
      · intro r c
        by_cases hrc : r = i₀ ∧ c = j₀
        · simp [hrc, hroot_lt]
        · simp only [hrc, ↓reduceIte]
          have := hlt0 r c
          rw [hext_st, List.length_append]; omega
      · intro r c hmem
        simp only [List.mem_append, List.mem_singleton] at hmem
        by_cases hrc : r = i₀ ∧ c = j₀
        · rcases hrc with ⟨rfl, rfl⟩
          simp only [and_self, ↓reduceIte]
          refine ⟨by omega, ?_⟩
          rw [hroot_eval]
          simp only [ws, List.any_map, bmmMul]
          rw [Bool.eq_iff_iff]
          simp only [List.any_eq_true, Function.comp_apply]
          constructor
          · rintro ⟨k, hk, hev⟩; exact ⟨k, hk, by rwa [hws_eval k] at hev⟩
          · rintro ⟨k, hk, hev⟩; exact ⟨k, hk, by rw [hws_eval k]; exact hev⟩
        · have hmemL : matIdx r c ∈ L := by
            rcases hmem with hmemL | heq
            · exact hmemL
            · exfalso
              have hr : r = i₀ := by rw [← matRow_matIdx r c, heq]
              have hc : c = j₀ := by rw [← matCol_matIdx r c, heq]
              exact hrc ⟨hr, hc⟩
          simp only [hrc, ↓reduceIte]
          obtain ⟨hd0, he0⟩ := hdone0 r c hmemL
          have hlt := hlt0 r c
          rw [hext_st, gateDepth_append_left st.1 (ands ++ ext2) _ hlt,
            evalBoolGate_append_left st.1 (ands ++ ext2) x _ hlt]
          exact ⟨hd0, he0⟩
  have hres := hfold (List.finRange (n * n))
  refine ⟨hres.1, hres.2.1, fun i j => (hres.2.2 i j (List.mem_finRange _)).1,
    fun i j => (hres.2.2 i j (List.mem_finRange _)).2⟩

/-- Iterate `appendSquareLayer` `s` times. -/
def iterSquareLayers {inp : ℕ} (n : ℕ) :
    ℕ → List (BoolGate inp) → (Fin n → Fin n → ℕ) → List (BoolGate inp) × (Fin n → Fin n → ℕ)
  | 0, acc, cur => (acc, cur)
  | s + 1, acc, cur =>
    let (acc1, cur1) := appendSquareLayer n acc cur
    iterSquareLayers n s acc1 cur1

/-- Semantics and depth bound of `iterSquareLayers n s`: computes `B^(2^s)` in additional depth
at most `s * (Nat.clog 2 n + 1)`. -/
theorem iterSquareLayers_spec {inp : ℕ} (n : ℕ) :
    ∀ (s : ℕ) (acc : List (BoolGate inp)) (cur : Fin n → Fin n → ℕ) (D : ℕ)
      (B : BoolMat n) (x : Fin inp → Bool),
      (∀ i j, cur i j < acc.length) →
      (∀ i j, gateDepth acc (cur i j) ≤ D) →
      (∀ i j, evalBoolGate acc x (cur i j) = B i j) →
      let res := iterSquareLayers n s acc cur
      (∀ i j, res.2 i j < res.1.length) ∧
      (∀ i j, gateDepth res.1 (res.2 i j) ≤ D + s * (Nat.clog 2 n + 1)) ∧
      (∀ i j, evalBoolGate res.1 x (res.2 i j) = bmmPow B (2 ^ s) i j) := by
  intro s
  induction s with
  | zero =>
    intro acc cur D B x hlt hdep heval
    simp only [iterSquareLayers, Nat.zero_mul, Nat.add_zero, pow_zero, bmmPow_one]
    exact ⟨hlt, hdep, heval⟩
  | succ s ih =>
    intro acc cur D B x hlt hdep heval
    simp only [iterSquareLayers]
    have h1 := appendSquareLayer_spec n acc cur D B x hlt hdep heval
    set acc1 := (appendSquareLayer n acc cur).1
    set cur1 := (appendSquareLayer n acc cur).2
    have h2 := ih acc1 cur1 (D + (Nat.clog 2 n + 1)) (bmmMul B B) x h1.2.1 h1.2.2.1 h1.2.2.2
    refine ⟨h2.1, ?_, ?_⟩
    · intro i j
      have hd := h2.2.1 i j
      have : D + (Nat.clog 2 n + 1) + s * (Nat.clog 2 n + 1) =
          D + (s + 1) * (Nat.clog 2 n + 1) := by ring
      omega
    · intro i j
      rw [h2.2.2 i j]
      have hpow : bmmPow (bmmMul B B) (2 ^ s) = bmmPow B (2 ^ (s + 1)) := by
        have hsq : bmmMul B B = bmmPow B 2 := by simp [bmmPow]
        rw [hsq, ← bmmPow_mul, pow_succ']
      rw [hpow]

/-- Explicit `NC²` iterative-squaring Boolean circuit `iterSquareTcCirc n` for `n × n`
reflexive-transitive closure: forms `I ∨ M` at depth `0`, then applies `Nat.clog 2 n` repeated
squarings to obtain `(I ∨ M)^(2^⌈log₂ n⌉) = M*`. -/
def iterSquareTcCirc (n : ℕ) : TcCirc n :=
  let initGates : List (BoolGate (n * n)) :=
    (List.finRange (n * n)).map fun idx =>
      if matRow idx = matCol idx then .const true else .input idx
  let initOut (i j : Fin n) : ℕ := (matIdx i j).val
  let res := iterSquareLayers n (Nat.clog 2 n) initGates initOut
  { gates := res.1
    out := res.2
    out_lt := fun i j => by
      have hspec := iterSquareLayers_spec n (Nat.clog 2 n) initGates initOut 0
        (bmmOr (bmmId n) (bmmZero n n)) (encodeSingleMat (bmmZero n n))
        (fun r c => by simp [initGates, initOut, (matIdx r c).isLt])
        (fun r c => by
          rw [gateDepth]
          have hget : initGates[(matIdx r c).val]? =
              some (if r = c then .const true else .input (matIdx r c)) := by
            simp [initGates, (matIdx r c).isLt]
          rw [hget]
          split_ifs <;> simp)
        (fun r c => by
          rw [evalBoolGate]
          have hget : initGates[(matIdx r c).val]? =
              some (if r = c then .const true else .input (matIdx r c)) := by
            simp [initGates, (matIdx r c).isLt]
          rw [hget]
          split_ifs with hrc <;> simp [hrc])
      exact hspec.1 i j }

/-- **Iterative-Squaring `NC²` Depth & Correctness Theorem (`fm71_tc_nc2_depth`):**
For every `n : ℕ`, `iterSquareTcCirc n` computes `bmmStar` on `BoolMat n` in circuit depth at most
`Nat.clog 2 n * (Nat.clog 2 n + 1)` (i.e., `O(log² n)`, placing directed reachability / `TC`
directly inside `NC²`). -/
theorem fm71_tc_nc2_depth (n : ℕ) :
    (iterSquareTcCirc n).Computes ∧
      ∀ i j : Fin n,
        gateDepth (iterSquareTcCirc n).gates ((iterSquareTcCirc n).out i j) ≤
          Nat.clog 2 n * (Nat.clog 2 n + 1) := by
  let initGates : List (BoolGate (n * n)) :=
    (List.finRange (n * n)).map fun idx =>
      if matRow idx = matCol idx then .const true else .input idx
  let initOut (i j : Fin n) : ℕ := (matIdx i j).val
  have hinit_lt : ∀ r c : Fin n, initOut r c < initGates.length := fun r c => by
    simp [initGates, initOut, (matIdx r c).isLt]
  have hinit_dep : ∀ r c : Fin n, gateDepth initGates (initOut r c) ≤ 0 := fun r c => by
    rw [gateDepth]
    have hget : initGates[(matIdx r c).val]? =
        some (if r = c then .const true else .input (matIdx r c)) := by
      simp [initGates, (matIdx r c).isLt]
    rw [hget]
    split_ifs <;> simp
  have hinit_eval : ∀ (M : BoolMat n) (r c : Fin n),
      evalBoolGate initGates (encodeSingleMat M) (initOut r c) = bmmOr (bmmId n) M r c := by
    intro M r c
    rw [evalBoolGate]
    have hget : initGates[(matIdx r c).val]? =
        some (if r = c then .const true else .input (matIdx r c)) := by
      simp [initGates, (matIdx r c).isLt]
    rw [hget]
    split_ifs with hrc <;> simp [hrc]
  constructor
  · intro M i j
    have hspec := iterSquareLayers_spec n (Nat.clog 2 n) initGates initOut 0
      (bmmOr (bmmId n) M) (encodeSingleMat M) hinit_lt hinit_dep (hinit_eval M)
    rw [show (iterSquareTcCirc n).gates = (iterSquareLayers n (Nat.clog 2 n) initGates initOut).1
      from rfl,
      show (iterSquareTcCirc n).out i j = (iterSquareLayers n (Nat.clog 2 n) initGates initOut).2 i j
      from rfl, hspec.2.2 i j]
    rw [bmmPow_id_or_eq_bmmStar (Nat.le_pow_clog (by decide : 1 < 2) n) M]
  · intro i j
    have hspec := iterSquareLayers_spec n (Nat.clog 2 n) initGates initOut 0
      (bmmOr (bmmId n) (bmmZero n n)) (encodeSingleMat (bmmZero n n))
      hinit_lt hinit_dep (hinit_eval (bmmZero n n))
    simpa [iterSquareTcCirc] using hspec.2.1 i j

/-! ## Section 3: Exact Monotone Circuit Lower Bound (`n³` AND Gates & `n²(n - 1)` OR Gates) -/

/-- A gate in a monotone Boolean circuit for rectangular `r × p` times `p × q` Boolean matrix
multiplication (strictly negation-free: inputs, constants, `AND`, and `OR` only). -/
inductive MonoGate (r p q : ℕ) where
  -- Matrix entry `A i k`.
  | inputA (i : Fin r) (k : Fin p)
  -- Matrix entry `B k j`.
  | inputB (k : Fin p) (j : Fin q)
  -- Constant Boolean value `b`.
  | const (b : Bool)
  -- Monotone conjunction of two earlier gates `u` and `v`.
  | and (u v : ℕ)
  -- Monotone disjunction of two earlier gates `u` and `v`.
  | or (u v : ℕ)
  deriving DecidableEq, Repr

/-- Acyclic evaluation of a monotone Boolean circuit on input pair `(A, B)`. -/
def evalMonoGate {r p q : ℕ} (gates : List (MonoGate r p q))
    (A : BoolRect r p) (B : BoolRect p q) : ℕ → Bool
  | t =>
    match gates[t]? with
    | none => false
    | some (.inputA i k) => A i k
    | some (.inputB k j) => B k j
    | some (.const b) => b
    | some (.and u v) =>
        if _h1 : u < t then
          if _h2 : v < t then evalMonoGate gates A B u && evalMonoGate gates A B v else false
        else false
    | some (.or u v) =>
        if _h1 : u < t then
          if _h2 : v < t then evalMonoGate gates A B u || evalMonoGate gates A B v else false
        else false
termination_by t => t

/-- Monotonicity of `evalMonoGate`: increasing `A` and `B` entrywise can only increase every gate. -/
theorem evalMonoGate_mono {r p q : ℕ} (gates : List (MonoGate r p q))
    {A₁ A₂ : BoolRect r p} {B₁ B₂ : BoolRect p q}
    (hA : bmmLe A₁ A₂) (hB : bmmLe B₁ B₂) :
    ∀ t : ℕ, evalMonoGate gates A₁ B₁ t = true → evalMonoGate gates A₂ B₂ t = true := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht
    rw [evalMonoGate] at ht ⊢
    cases hg : gates[t]? with
    | none => simp [hg] at ht
    | some gate =>
      rw [hg] at ht
      cases gate with
      | inputA i k => exact hA i k ht
      | inputB k j => exact hB k j ht
      | const b => exact ht
      | and u v =>
        by_cases hu : u < t
        · by_cases hv : v < t
          · simp only [hu, hv, dite_true, Bool.and_eq_true] at ht ⊢
            exact ⟨ih u hu ht.1, ih v hv ht.2⟩
          · simp [hu, hv] at ht
        · simp [hu] at ht
      | or u v =>
        by_cases hu : u < t
        · by_cases hv : v < t
          · simp only [hu, hv, dite_true, Bool.or_eq_true] at ht ⊢
            rcases ht with h1 | h2
            · exact Or.inl (ih u hu h1)
            · exact Or.inr (ih v hv h2)
          · simp [hu, hv] at ht
        · simp [hu] at ht

/-- Concrete monotone Boolean circuit computing an `r × q` matrix from `(A, B)`. -/
structure MonoCirc (r p q : ℕ) where
  -- List of monotone gates.
  gates : List (MonoGate r p q)
  -- Output gate index for entry `(i, j)`.
  out : Fin r → Fin q → ℕ
  -- Every output index lies within `gates`.
  out_lt : ∀ i j, out i j < gates.length

/-- Number of `AND` gates in a monotone circuit. -/
def MonoCirc.andCount {r p q : ℕ} (C : MonoCirc r p q) : ℕ :=
  C.gates.countP fun g => match g with | .and _ _ => true | _ => false

/-- Number of `OR` gates in a monotone circuit. -/
def MonoCirc.orCount {r p q : ℕ} (C : MonoCirc r p q) : ℕ :=
  C.gates.countP fun g => match g with | .or _ _ => true | _ => false

/-- Specification that `C : MonoCirc r p q` computes rectangular Boolean matrix multiplication
`bmmMul A B`. -/
def MonoCirc.ComputesBmm {r p q : ℕ} (C : MonoCirc r p q) : Prop :=
  ∀ (A : BoolRect r p) (B : BoolRect p q) (i : Fin r) (j : Fin q),
    evalMonoGate C.gates A B (C.out i j) = bmmMul A B i j

/-- Prefix stability of `evalMonoGate`. -/
theorem evalMonoGate_append_left {r p q : ℕ} (g₁ g₂ : List (MonoGate r p q))
    (A : BoolRect r p) (B : BoolRect p q) :
    ∀ t : ℕ, t < g₁.length → evalMonoGate (g₁ ++ g₂) A B t = evalMonoGate g₁ A B t := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht
    have hget : (g₁ ++ g₂)[t]? = g₁[t]? := List.getElem?_append_left ht
    rw [evalMonoGate, evalMonoGate, hget]
    cases hg : g₁[t]? with
    | none => rfl
    | some gate =>
      cases gate with
      | inputA _ _ => rfl
      | inputB _ _ => rfl
      | const _ => rfl
      | and u v =>
        by_cases hu : u < t
        · by_cases hv : v < t
          · simp [hu, hv, ih u hu (lt_trans hu ht), ih v hv (lt_trans hv ht)]
          · simp [hu, hv]
        · simp [hu]
      | or u v =>
        by_cases hu : u < t
        · by_cases hv : v < t
          · simp [hu, hv, ih u hu (lt_trans hu ht), ih v hv (lt_trans hv ht)]
          · simp [hu, hv]
        · simp [hu]

/-- Single product-and-accumulate step for `appendSchoolbookEntry`. -/
private def schoolbookAddProd {r p q : ℕ} (i : Fin r) (j : Fin q)
    (st : List (MonoGate r p q) × Option ℕ) (k : Fin p) :
    List (MonoGate r p q) × Option ℕ :=
  let b := st.1.length
  let acc1 := st.1 ++ [.inputA i k, .inputB k j, .and b (b + 1)]
  match st.2 with
  | none => (acc1, some (b + 2))
  | some prev => (acc1 ++ [.or prev (b + 2)], some (b + 3))

/-- Helper: append one entry `(i, j)` of the schoolbook BMM circuit using `p` `AND` gates and
`p - 1` `OR` gates (for `p ≥ 1`), returning `(gates', outIdx)`. -/
def appendSchoolbookEntry {r p q : ℕ} (acc : List (MonoGate r p q)) (i : Fin r) (j : Fin q) :
    List (MonoGate r p q) × ℕ :=
  match p with
  | 0 => (acc ++ [.const false], acc.length)
  | p' + 1 =>
    let res := (List.finRange (p' + 1)).foldl (schoolbookAddProd i j) (acc, none)
    (res.1, res.2.getD 0)

/-- Explicit schoolbook monotone Boolean circuit for `r × p` times `p × q` `BMM`. -/
def schoolbookMonoCirc (r p q : ℕ) : MonoCirc r p q :=
  let step (st : List (MonoGate r p q) × (Fin r → Fin q → ℕ)) (pair : Fin r × Fin q) :
      List (MonoGate r p q) × (Fin r → Fin q → ℕ) :=
    let (acc', o) := appendSchoolbookEntry st.1 pair.1 pair.2
    (acc', fun i j => if i = pair.1 ∧ j = pair.2 then o else st.2 i j)
  let pairs := (List.finRange r).flatMap fun i => (List.finRange q).map fun j => (i, j)
  let res := pairs.foldl step ([], fun _ _ => 0)
  { gates := res.1
    out := res.2
    out_lt := fun i j => by
      have hinv : ∀ (L : List (Fin r × Fin q)) (a : Fin r) (b : Fin q),
          (a, b) ∈ L →
            (L.foldl step ([], fun _ _ => 0)).2 a b <
              (L.foldl step ([], fun _ _ => 0)).1.length := by
        intro L
        induction L using List.reverseRecOn with
        | nil => intro a b h; cases h
        | append_singleton L pr ih =>
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          set st := L.foldl step ([], fun _ _ => 0)
          have hstep_entry : ∀ (acc : List (MonoGate r p q)) (a : Fin r) (b : Fin q),
              acc.length ≤ (appendSchoolbookEntry acc a b).1.length ∧
              (appendSchoolbookEntry acc a b).2 < (appendSchoolbookEntry acc a b).1.length := by
            intro acc a b
            cases p with
            | zero => simp [appendSchoolbookEntry]
            | succ p' =>
              unfold appendSchoolbookEntry
              have hf : ∀ (ks : List (Fin (p' + 1))),
                  let s := ks.foldl (schoolbookAddProd a b) (acc, none)
                  acc.length ≤ s.1.length ∧
                  (ks ≠ [] → ∃ o, s.2 = some o ∧ o < s.1.length) := by
                intro ks
                induction ks using List.reverseRecOn with
                | nil => exact ⟨le_refl _, fun h => absurd rfl h⟩
                | append_singleton ks k ihk =>
                  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
                  set s0 := ks.foldl (schoolbookAddProd a b) (acc, none)
                  have hle0 := ihk.1
                  cases hs0 : s0.2 with
                  | none =>
                    refine ⟨by simp [schoolbookAddProd, hs0]; omega,
                      fun _ => ⟨s0.1.length + 2, by simp [schoolbookAddProd, hs0],
                        by simp [schoolbookAddProd, hs0]⟩⟩
                  | some prev =>
                    refine ⟨by simp [schoolbookAddProd, hs0]; omega,
                      fun _ => ⟨s0.1.length + 3, by simp [schoolbookAddProd, hs0],
                        by simp [schoolbookAddProd, hs0]⟩⟩
              have hfin := hf (List.finRange (p' + 1))
              have hne : List.finRange (p' + 1) ≠ [] := by simp
              obtain ⟨o, ho, holt⟩ := hfin.2 hne
              refine ⟨hfin.1, ?_⟩
              simpa [ho] using holt
          obtain ⟨hlen_le, ho_lt⟩ := hstep_entry st.1 pr.1 pr.2
          intro a b hmem
          simp only [List.mem_append, List.mem_singleton] at hmem
          by_cases hab : a = pr.1 ∧ b = pr.2
          · simp only [step, hab, and_self, ↓reduceIte]; exact ho_lt
          · simp only [step, hab, ↓reduceIte]
            rcases hmem with hmemL | heq
            · exact lt_of_lt_of_le (ih a b hmemL) hlen_le
            · exfalso
              have : a = pr.1 ∧ b = pr.2 := by simpa using Prod.mk.inj heq
              exact hab this
      exact hinv pairs i j (by simp [pairs]) }

/-- Exact gate counts and correctness of `schoolbookMonoCirc r p q`:
computes `bmmMul`, uses `r * p * q` `AND` gates, and uses `r * q * (p - 1)` `OR` gates
(matching the lower bounds below to the exact integer constant `1`). -/
theorem schoolbookMonoCirc_spec (r p q : ℕ) :
    (schoolbookMonoCirc r p q).ComputesBmm ∧
      (schoolbookMonoCirc r p q).andCount = r * p * q ∧
      (1 ≤ p → (schoolbookMonoCirc r p q).orCount = r * q * (p - 1)) := by
  let isAnd : MonoGate r p q → Bool := fun g => match g with | .and _ _ => true | _ => false
  let isOr : MonoGate r p q → Bool := fun g => match g with | .or _ _ => true | _ => false
  have hentry_spec : ∀ (acc : List (MonoGate r p q)) (i : Fin r) (j : Fin q)
      (A : BoolRect r p) (B : BoolRect p q),
      let res := appendSchoolbookEntry acc i j
      (∃ ext, res.1 = acc ++ ext) ∧
      res.2 < res.1.length ∧
      evalMonoGate res.1 A B res.2 = bmmMul A B i j ∧
      res.1.countP isAnd = acc.countP isAnd + p ∧
      (1 ≤ p → res.1.countP isOr = acc.countP isOr + (p - 1)) := by
    intro acc i j A B
    cases p with
    | zero =>
      refine ⟨⟨[.const false], rfl⟩, by simp [appendSchoolbookEntry], ?_, ?_, fun h => by omega⟩
      · simp [appendSchoolbookEntry, evalMonoGate, bmmMul]
      · simp [appendSchoolbookEntry, isAnd]
    | succ p' =>
      unfold appendSchoolbookEntry
      have hf : ∀ (ks : List (Fin (p' + 1))),
          let s := ks.foldl (schoolbookAddProd i j) (acc, none)
          (∃ ext, s.1 = acc ++ ext) ∧
          (ks = [] → s.2 = none) ∧
          (ks ≠ [] → ∃ o, s.2 = some o ∧ o < s.1.length ∧
            evalMonoGate s.1 A B o = ks.any (fun k => A i k && B k j)) ∧
          s.1.countP isAnd = acc.countP isAnd + ks.length ∧
          (ks ≠ [] → s.1.countP isOr = acc.countP isOr + (ks.length - 1)) := by
        intro ks
        induction ks using List.reverseRecOn with
        | nil =>
          exact ⟨⟨[], by simp⟩, fun _ => rfl, fun h => absurd rfl h, by simp, fun h => absurd rfl h⟩
        | append_singleton ks k ihk =>
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          rcases ihk with ⟨⟨ext0, heq0⟩, hnil0, hne0, hand0, hor0⟩
          set s0 := ks.foldl (schoolbookAddProd i j) (acc, none)
          set b0 := s0.1.length
          set acc1 := s0.1 ++ [.inputA i k, .inputB k j, .and b0 (b0 + 1)]
          have heval_and : evalMonoGate acc1 A B (b0 + 2) = (A i k && B k j) := by
            have hA : evalMonoGate acc1 A B b0 = A i k := by
              rw [evalMonoGate]
              have hget : acc1[b0]? = some (.inputA i k) := by simp [acc1, b0]
              rw [hget]
            have hB : evalMonoGate acc1 A B (b0 + 1) = B k j := by
              rw [evalMonoGate]
              have hget : acc1[b0 + 1]? = some (.inputB k j) := by simp [acc1, b0]
              rw [hget]
            rw [evalMonoGate]
            have hget : acc1[b0 + 2]? = some (.and b0 (b0 + 1)) := by simp [acc1, b0]
            rw [hget]
            have h1 : b0 < b0 + 2 := by omega
            have h2 : b0 + 1 < b0 + 2 := by omega
            simp only [h1, h2, dite_true, hA, hB]
          by_cases hks : ks = []
          · subst hks
            have hs0_none : s0.2 = none := hnil0 rfl
            simp only [schoolbookAddProd, hs0_none]
            have hb0_eq : b0 = (acc ++ ext0).length := by rw [← heq0]
            refine ⟨⟨ext0 ++ [.inputA i k, .inputB k j, .and b0 (b0 + 1)],
                by rw [heq0, ← hb0_eq, List.append_assoc]⟩,
              fun h => by simp at h,
              fun _ => ⟨b0 + 2, rfl, by simp [b0], by simpa [acc1] using heval_and⟩,
              by simp [List.countP_append, hand0, isAnd],
              fun _ => by
                have hzero : s0.1.countP isOr = acc.countP isOr := by simp [s0]
                simp [List.countP_append, hzero, isOr]⟩
          · obtain ⟨prev, hprev_eq, hprev_lt, hprev_eval⟩ := hne0 hks
            simp only [schoolbookAddProd, hprev_eq]
            have hb0_eq : b0 = (acc ++ ext0).length := by rw [← heq0]
            refine ⟨⟨ext0 ++ ([.inputA i k, .inputB k j, .and b0 (b0 + 1)] ++ [.or prev (b0 + 2)]),
                by rw [heq0, ← hb0_eq]; simp [List.append_assoc]⟩,
              fun h => by simp at h,
              fun _ => ⟨b0 + 3, rfl, by simp [b0], ?_⟩,
              by simp [List.countP_append, hand0, isAnd]; omega,
              fun _ => by
                have hpos : 1 ≤ ks.length := List.length_pos_iff.mpr hks
                have ho := hor0 hks
                simp [List.countP_append, ho, isOr]
                omega⟩
            rw [evalMonoGate]
            have hget : (acc1 ++ [.or prev (b0 + 2)])[b0 + 3]? = some (.or prev (b0 + 2)) := by
              have hlen1 : acc1.length = b0 + 3 := by simp [acc1, b0]
              rw [← hlen1, List.getElem?_append_right (le_refl _)]
              simp
            rw [hget]
            have h1 : prev < b0 + 3 := by omega
            have h2 : b0 + 2 < b0 + 3 := by omega
            have hlen1 : acc1.length = b0 + 3 := by simp [acc1, b0]
            simp only [h1, h2, dite_true]
            rw [evalMonoGate_append_left acc1 [.or prev (b0 + 2)] A B prev (by omega),
              evalMonoGate_append_left acc1 [.or prev (b0 + 2)] A B (b0 + 2) (by omega),
              heval_and, show acc1 = s0.1 ++ [.inputA i k, .inputB k j, .and b0 (b0 + 1)] from rfl,
              evalMonoGate_append_left s0.1 _ A B prev hprev_lt, hprev_eval]
            simp [List.any_append]
      have hfin := hf (List.finRange (p' + 1))
      have hne : List.finRange (p' + 1) ≠ [] := by simp
      obtain ⟨o, ho, holt, hoeval⟩ := hfin.2.2.1 hne
      refine ⟨hfin.1, by simpa [ho] using holt, by simpa [ho, bmmMul] using hoeval,
        by simpa using hfin.2.2.2.1, fun _ => by simpa using hfin.2.2.2.2 hne⟩
  -- Fold `hentry_spec` across all `r * q` pairs
  let step (st : List (MonoGate r p q) × (Fin r → Fin q → ℕ)) (pair : Fin r × Fin q) :
      List (MonoGate r p q) × (Fin r → Fin q → ℕ) :=
    let (acc', o) := appendSchoolbookEntry st.1 pair.1 pair.2
    (acc', fun i j => if i = pair.1 ∧ j = pair.2 then o else st.2 i j)
  let pairs := (List.finRange r).flatMap fun i => (List.finRange q).map fun j => (i, j)
  have hpairs_len : pairs.length = r * q := by
    simp [pairs, List.length_flatMap]
  have hfold : ∀ (L : List (Fin r × Fin q)) (A : BoolRect r p) (B : BoolRect p q),
      let st := L.foldl step ([], fun _ _ => 0)
      (∀ i j, (i, j) ∈ L → st.2 i j < st.1.length ∧ evalMonoGate st.1 A B (st.2 i j) = bmmMul A B i j) ∧
      st.1.countP isAnd = L.length * p ∧
      (1 ≤ p → st.1.countP isOr = L.length * (p - 1)) := by
    intro L A B
    induction L using List.reverseRecOn with
    | nil => exact ⟨fun i j h => by simp at h, by simp, fun _ => by simp⟩
    | append_singleton L pr ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := L.foldl step ([], fun _ _ => 0)
      have hs := hentry_spec st.1 pr.1 pr.2 A B
      rcases hs with ⟨⟨ext, hext⟩, ho_lt, ho_eval, hand_eq, hor_eq⟩
      refine ⟨?_, ?_, ?_⟩
      · intro i j hmem
        simp only [List.mem_append, List.mem_singleton] at hmem
        by_cases hij : i = pr.1 ∧ j = pr.2
        · rcases hij with ⟨rfl, rfl⟩
          simp [step, ho_lt, ho_eval]
        · simp only [step, hij, ↓reduceIte]
          have hmemL : (i, j) ∈ L := by
            rcases hmem with hmemL | heq
            · exact hmemL
            · exfalso; exact hij (by simpa using Prod.mk.inj heq)
          obtain ⟨hlt0, hev0⟩ := ih.1 i j hmemL
          refine ⟨by rw [hext, List.length_append]; omega, ?_⟩
          rw [hext, evalMonoGate_append_left st.1 ext A B _ hlt0, hev0]
      · simp only [step, hand_eq, ih.2.1, List.length_append, List.length_singleton]
        ring
      · intro hp
        simp only [step, hor_eq hp, ih.2.2 hp, List.length_append, List.length_singleton]
        ring
  refine ⟨?_, ?_, ?_⟩
  · intro A B i j
    exact ((hfold pairs A B).1 i j (by simp [pairs])).2
  · have h := (hfold pairs (bmmZero r p) (bmmZero p q)).2.1
    change (pairs.foldl step ([], fun _ _ => 0)).1.countP isAnd = r * p * q
    rw [h, hpairs_len]; ring
  · intro hp
    have h := (hfold pairs (bmmZero r p) (bmmZero p q)).2.2 hp
    change (pairs.foldl step ([], fun _ _ => 0)).1.countP isOr = r * q * (p - 1)
    rw [h, hpairs_len]

/-! ### Section 3.1: Generic Single-Pass Gate-Elimination Builder (`elimMonoGates`) -/

/-- State of the single-pass gate-elimination builder after processing the first `t` gates of a
source monotone circuit. -/
private structure ElimState (r' p' q' : ℕ) where
  -- Accumulated non-eliminated gates in the target circuit.
  gates : List (MonoGate r' p' q')
  -- Mapping from processed source gate indices to target gate indices.
  remap : ℕ → ℕ

/-- Single-pass gate-elimination builder: iterates through gates `0, 1, ..., L - 1` of a source
circuit `src`, omitting any gate `t` where `skip t = some w` (rewiring `t ↦ remap w`) and
transforming kept `.inputA`/`.inputB` gates via `mapIn`. -/
private def runElim {r p q r' p' q' : ℕ} (src : List (MonoGate r p q))
    (skip : ℕ → Option ℕ)
    (mapA : Fin r → Fin p → MonoGate r' p' q')
    (mapB : Fin p → Fin q → MonoGate r' p' q') :
    ℕ → ElimState r' p' q'
  | 0 => ⟨[], fun _ => 0⟩
  | t + 1 =>
    let st := runElim src skip mapA mapB t
    match skip t with
    | some w =>
      ⟨st.gates, fun idx => if idx = t then st.remap w else st.remap idx⟩
    | none =>
      let newIdx := st.gates.length
      let newGate : MonoGate r' p' q' :=
        match src[t]? with
        | none => .const false
        | some (.inputA i k) => mapA i k
        | some (.inputB k j) => mapB k j
        | some (.const b) => .const b
        | some (.and u v) => if u < t ∧ v < t then .and (st.remap u) (st.remap v) else .const false
        | some (.or u v) => if u < t ∧ v < t then .or (st.remap u) (st.remap v) else .const false
      ⟨st.gates ++ [newGate], fun idx => if idx = t then newIdx else st.remap idx⟩

/-- Master invariant for `runElim`:
1. Every processed index `s < t` maps to a valid index `< st.gates.length`.
2. For every input pair `(A', B')` and lifted source input `(A, B)` agreeing on `mapA`/`mapB`
   and on every skipped gate (`skip s = some w → eval src A B s = eval src A B w`),
   `eval st.gates A' B' (st.remap s) = eval src A B s`.
3. Kept `AND` / `OR` counts plus skipped `AND` / `OR` counts are at most the source counts. -/
private theorem runElim_spec {r p q r' p' q' : ℕ} (src : List (MonoGate r p q))
    (skip : ℕ → Option ℕ)
    (mapA : Fin r → Fin p → MonoGate r' p' q')
    (mapB : Fin p → Fin q → MonoGate r' p' q')
    (hskip_lt : ∀ t w, skip t = some w → w < t)
    (hmapA_atom : ∀ i k, match mapA i k with | .and _ _ => False | .or _ _ => False | _ => True)
    (hmapB_atom : ∀ k j, match mapB k j with | .and _ _ => False | .or _ _ => False | _ => True) :
    ∀ t : ℕ, t ≤ src.length →
      let st := runElim src skip mapA mapB t
      (∀ s < t, st.remap s < st.gates.length) ∧
      (∀ (A' : BoolRect r' p') (B' : BoolRect p' q') (A : BoolRect r p) (B : BoolRect p q),
        (∀ i k, evalMonoGate [mapA i k] A' B' 0 = A i k) →
        (∀ k j, evalMonoGate [mapB k j] A' B' 0 = B k j) →
        (∀ s w, s < t → skip s = some w → evalMonoGate src A B s = evalMonoGate src A B w) →
        ∀ s < t, evalMonoGate st.gates A' B' (st.remap s) = evalMonoGate src A B s) ∧
      (st.gates.countP (fun g => match g with | .and _ _ => true | _ => false) +
          ((Finset.range t).filter fun s =>
            ((skip s).isSome &&
              match src[s]? with | some (.and _ _) => true | _ => false) = true).card ≤
        (src.take t).countP (fun g => match g with | .and _ _ => true | _ => false)) ∧
      (st.gates.countP (fun g => match g with | .or _ _ => true | _ => false) +
          ((Finset.range t).filter fun s =>
            ((skip s).isSome &&
              match src[s]? with | some (.or _ _) => true | _ => false) = true).card ≤
        (src.take t).countP (fun g => match g with | .or _ _ => true | _ => false)) := by
  let isAnd' : MonoGate r' p' q' → Bool := fun g => match g with | .and _ _ => true | _ => false
  let isOr' : MonoGate r' p' q' → Bool := fun g => match g with | .or _ _ => true | _ => false
  let isAnd : MonoGate r p q → Bool := fun g => match g with | .and _ _ => true | _ => false
  let isOr : MonoGate r p q → Bool := fun g => match g with | .or _ _ => true | _ => false
  have hmapA_notAnd : ∀ i k, isAnd' (mapA i k) = false := fun i k => by
    have h := hmapA_atom i k; cases hm : mapA i k <;> simp [hm, isAnd'] at h ⊢
  have hmapA_notOr : ∀ i k, isOr' (mapA i k) = false := fun i k => by
    have h := hmapA_atom i k; cases hm : mapA i k <;> simp [hm, isOr'] at h ⊢
  have hmapB_notAnd : ∀ k j, isAnd' (mapB k j) = false := fun k j => by
    have h := hmapB_atom k j; cases hm : mapB k j <;> simp [hm, isAnd'] at h ⊢
  have hmapB_notOr : ∀ k j, isOr' (mapB k j) = false := fun k j => by
    have h := hmapB_atom k j; cases hm : mapB k j <;> simp [hm, isOr'] at h ⊢
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨fun s hs => by omega, fun _ _ _ _ _ _ _ s hs => by omega,
      by simp [runElim], by simp [runElim]⟩
  | succ t ih =>
    intro htle
    obtain ⟨hlt0, hev0, hand0, hor0⟩ := ih (Nat.le_of_succ_le htle)
    set st := runElim src skip mapA mapB t
    have htlt : t < src.length := htle
    have htake : src.take (t + 1) = src.take t ++ [src[t]] := List.take_succ_eq_append_getElem htlt
    have hget_t : src[t]? = some src[t] := List.getElem?_eq_getElem htlt
    cases hsk : skip t with
    | some w =>
      have hwt : w < t := hskip_lt t w hsk
      have hst' : runElim src skip mapA mapB (t + 1) =
          ⟨st.gates, fun idx => if idx = t then st.remap w else st.remap idx⟩ := by
        simp [runElim, st, hsk]
      rw [hst']
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro s hs
        by_cases hst_eq : s = t
        · simp [hst_eq, hlt0 w hwt]
        · simp [hst_eq, hlt0 s (by omega)]
      · intro A' B' A B hA hB hsk_ev s hs
        have hsk_prev : ∀ s' w', s' < t → skip s' = some w' →
            evalMonoGate src A B s' = evalMonoGate src A B w' :=
          fun s' w' hs' hw' => hsk_ev s' w' (Nat.lt_succ_of_lt hs') hw'
        by_cases hst_eq : s = t
        · subst hst_eq
          simp only [↓reduceIte]
          rw [hev0 A' B' A B hA hB hsk_prev w hwt, ← hsk_ev s w (Nat.lt_succ_self s) hsk]
        · simp only [hst_eq, ↓reduceIte]
          exact hev0 A' B' A B hA hB hsk_prev s (by omega)
      · rw [htake, List.countP_append, List.countP_singleton, Finset.range_add_one,
          Finset.filter_insert]
        simp only [hsk, Option.isSome_some, Bool.true_and, hget_t]
        cases hgt : src[t] <;> simp at hand0 ⊢ <;> omega
      · rw [htake, List.countP_append, List.countP_singleton, Finset.range_add_one,
          Finset.filter_insert]
        simp only [hsk, Option.isSome_some, Bool.true_and, hget_t]
        cases hgt : src[t] <;> simp at hor0 ⊢ <;> omega
    | none =>
      let newGate : MonoGate r' p' q' :=
        match src[t]? with
        | none => .const false
        | some (.inputA i k) => mapA i k
        | some (.inputB k j) => mapB k j
        | some (.const b) => .const b
        | some (.and u v) => if u < t ∧ v < t then .and (st.remap u) (st.remap v) else .const false
        | some (.or u v) => if u < t ∧ v < t then .or (st.remap u) (st.remap v) else .const false
      have hst' : runElim src skip mapA mapB (t + 1) =
          ⟨st.gates ++ [newGate], fun idx => if idx = t then st.gates.length else st.remap idx⟩ := by
        simp [runElim, st, hsk, newGate]
      rw [hst']
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro s hs
        by_cases hst_eq : s = t
        · simp [hst_eq]
        · simp only [hst_eq, ↓reduceIte, List.length_append, List.length_singleton]
          have := hlt0 s (by omega); omega
      · intro A' B' A B hA hB hsk_ev s hs
        have hsk_prev : ∀ s' w', s' < t → skip s' = some w' →
            evalMonoGate src A B s' = evalMonoGate src A B w' :=
          fun s' w' hs' hw' => hsk_ev s' w' (Nat.lt_succ_of_lt hs') hw'
        by_cases hst_eq : s = t
        · subst hst_eq
          simp only [↓reduceIte]
          rw [evalMonoGate]
          have hget_new : (st.gates ++ [newGate])[st.gates.length]? = some newGate := by simp
          rw [hget_new]
          conv_rhs => rw [evalMonoGate, hget_t]
          simp only [newGate, hget_t]
          cases hgt : src[s] with
          | inputA i k =>
            have hat := hmapA_atom i k
            have hevA := hA i k
            rw [evalMonoGate] at hevA
            cases hm : mapA i k <;> simp [hm] at hat hevA ⊢ <;> exact hevA
          | inputB k j =>
            have hat := hmapB_atom k j
            have hevB := hB k j
            rw [evalMonoGate] at hevB
            cases hm : mapB k j <;> simp [hm] at hat hevB ⊢ <;> exact hevB
          | const b => rfl
          | and u v =>
            by_cases huv : u < s ∧ v < s
            · obtain ⟨hu, hv⟩ := huv
              have hu' : st.remap u < st.gates.length := hlt0 u hu
              have hv' : st.remap v < st.gates.length := hlt0 v hv
              simp only [hu, hv, hu', hv', and_self, ↓reduceIte, dite_true]
              rw [evalMonoGate_append_left st.gates _ A' B' (st.remap u) hu',
                evalMonoGate_append_left st.gates _ A' B' (st.remap v) hv',
                hev0 A' B' A B hA hB hsk_prev u hu, hev0 A' B' A B hA hB hsk_prev v hv]
            · simp only [huv, ↓reduceIte]
              by_cases hu : u < s
              · have hv : ¬ v < s := fun hv => huv ⟨hu, hv⟩
                simp [hu, hv]
              · simp [hu]
          | or u v =>
            by_cases huv : u < s ∧ v < s
            · obtain ⟨hu, hv⟩ := huv
              have hu' : st.remap u < st.gates.length := hlt0 u hu
              have hv' : st.remap v < st.gates.length := hlt0 v hv
              simp only [hu, hv, hu', hv', and_self, ↓reduceIte, dite_true]
              rw [evalMonoGate_append_left st.gates _ A' B' (st.remap u) hu',
                evalMonoGate_append_left st.gates _ A' B' (st.remap v) hv',
                hev0 A' B' A B hA hB hsk_prev u hu, hev0 A' B' A B hA hB hsk_prev v hv]
            · simp only [huv, ↓reduceIte]
              by_cases hu : u < s
              · have hv : ¬ v < s := fun hv => huv ⟨hu, hv⟩
                simp [hu, hv]
              · simp [hu]
        · simp only [hst_eq, ↓reduceIte]
          have hs' : s < t := by omega
          rw [evalMonoGate_append_left st.gates [newGate] A' B' (st.remap s) (hlt0 s hs')]
          exact hev0 A' B' A B hA hB hsk_prev s hs'
      · rw [htake, List.countP_append, List.countP_singleton, List.countP_append,
          List.countP_singleton, Finset.range_add_one, Finset.filter_insert]
        simp only [hsk, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          newGate, hget_t]
        cases hgt : src[t] with
        | inputA i k =>
          have h0 := hmapA_notAnd i k; simp only [isAnd'] at h0; simp only [h0, Bool.false_eq_true,
            ↓reduceIte, Nat.add_zero]; omega
        | inputB k j =>
          have h0 := hmapB_notAnd k j; simp only [isAnd'] at h0; simp only [h0, Bool.false_eq_true,
            ↓reduceIte, Nat.add_zero]; omega
        | const b => simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
        | and u v =>
          by_cases huv : u < t ∧ v < t <;>
            simp only [huv, and_self, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] <;> omega
        | or u v =>
          by_cases huv : u < t ∧ v < t <;>
            simp only [huv, and_self, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] <;> omega
      · rw [htake, List.countP_append, List.countP_singleton, List.countP_append,
          List.countP_singleton, Finset.range_add_one, Finset.filter_insert]
        simp only [hsk, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          newGate, hget_t]
        cases hgt : src[t] with
        | inputA i k =>
          have h0 := hmapA_notOr i k; simp only [isOr'] at h0; simp only [h0, Bool.false_eq_true,
            ↓reduceIte, Nat.add_zero]; omega
        | inputB k j =>
          have h0 := hmapB_notOr k j; simp only [isOr'] at h0; simp only [h0, Bool.false_eq_true,
            ↓reduceIte, Nat.add_zero]; omega
        | const b => simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
        | and u v =>
          by_cases huv : u < t ∧ v < t <;>
            simp only [huv, and_self, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] <;> omega
        | or u v =>
          by_cases huv : u < t ∧ v < t <;>
            simp only [huv, and_self, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] <;> omega

/-- Unified single-gate replacement monotonicity for `runElim`: for any reflexive relation
`R : Bool → Bool → Prop` preserved by `&&` and `||`, if `R (eval src g) (eval src w)` holds
for `w < g`, then `R (eval src s) (eval st.gates (st.remap s))` holds for every `s < t`. -/
private theorem runElim_single_mono {r p q : ℕ} (src : List (MonoGate r p q))
    (R : Bool → Bool → Prop) (hRefl : ∀ b, R b b) (hTrans : ∀ a b c, R a b → R b c → R a c)
    (hAnd : ∀ a₁ b₁ a₂ b₂, R a₁ b₁ → R a₂ b₂ → R (a₁ && a₂) (b₁ && b₂))
    (hOr : ∀ a₁ b₁ a₂ b₂, R a₁ b₁ → R a₂ b₂ → R (a₁ || a₂) (b₁ || b₂))
    (g w : ℕ) (hwg : w < g) (A : BoolRect r p) (B : BoolRect p q)
    (hrel : R (evalMonoGate src A B g) (evalMonoGate src A B w)) :
    ∀ t : ℕ, t ≤ src.length →
      let skip : ℕ → Option ℕ := fun idx => if idx = g then some w else none
      let st := runElim src skip (fun i k => .inputA i k) (fun k j => .inputB k j) t
      ∀ s < t, R (evalMonoGate src A B s) (evalMonoGate st.gates A B (st.remap s)) := by
  let skip : ℕ → Option ℕ := fun idx => if idx = g then some w else none
  let mapA : Fin r → Fin p → MonoGate r p q := fun i k => .inputA i k
  let mapB : Fin p → Fin q → MonoGate r p q := fun k j => .inputB k j
  have hskip_lt : ∀ t' w', skip t' = some w' → w' < t' := by
    intro t' w' h; simp only [skip] at h; split_ifs at h with heq; cases h; omega
  intro t
  induction t with
  | zero => intro _ s hs; omega
  | succ t ih =>
    intro htle
    have hlt0 := (runElim_spec src skip mapA mapB hskip_lt (fun _ _ => trivial)
      (fun _ _ => trivial) t (Nat.le_of_succ_le htle)).1
    have ih' := ih (Nat.le_of_succ_le htle)
    set st := runElim src skip mapA mapB t
    have htlt : t < src.length := htle
    have hget_t : src[t]? = some src[t] := List.getElem?_eq_getElem htlt
    by_cases htg : t = g
    · have hsk : skip t = some w := by simp [skip, htg]
      have hst' : runElim src skip mapA mapB (t + 1) =
          ⟨st.gates, fun idx => if idx = t then st.remap w else st.remap idx⟩ := by
        simp [runElim, st, hsk]
      dsimp only; rw [hst']
      intro s hs
      by_cases hst_eq : s = t
      · subst hst_eq; simp only [↓reduceIte]; exact hTrans _ _ _ (htg ▸ hrel) (ih' w (by omega))
      · simp only [hst_eq, ↓reduceIte]; exact ih' s (by omega)
    · have hsk : skip t = none := by simp [skip, htg]
      let newGate : MonoGate r p q :=
        match src[t]? with
        | none => .const false
        | some (.inputA i k) => mapA i k
        | some (.inputB k j) => mapB k j
        | some (.const b) => .const b
        | some (.and u v) => if u < t ∧ v < t then .and (st.remap u) (st.remap v) else .const false
        | some (.or u v) => if u < t ∧ v < t then .or (st.remap u) (st.remap v) else .const false
      have hst' : runElim src skip mapA mapB (t + 1) =
          ⟨st.gates ++ [newGate], fun idx => if idx = t then st.gates.length else st.remap idx⟩ := by
        simp [runElim, st, hsk, newGate]
      dsimp only; rw [hst']
      intro s hs
      by_cases hst_eq : s = t
      · subst hst_eq; simp only [↓reduceIte]
        have hget_new : (st.gates ++ [newGate])[st.gates.length]? = some newGate := by simp
        conv_lhs => rw [evalMonoGate, hget_t]
        conv_rhs => rw [evalMonoGate, hget_new]
        simp only [newGate, hget_t]
        cases hgt : src[s] with
        | inputA i k => exact hRefl _
        | inputB k j => exact hRefl _
        | const b => exact hRefl _
        | and u v =>
          by_cases huv : u < s ∧ v < s
          · obtain ⟨hu, hv⟩ := huv; have hu' := hlt0 u hu; have hv' := hlt0 v hv
            simp only [hu, hv, hu', hv', and_self, ↓reduceIte, dite_true]
            rw [evalMonoGate_append_left st.gates _ A B (st.remap u) hu',
              evalMonoGate_append_left st.gates _ A B (st.remap v) hv']
            exact hAnd _ _ _ _ (ih' u hu) (ih' v hv)
          · simp only [huv, ↓reduceIte]
            by_cases hu : u < s
            · have hv : ¬ v < s := fun hv => huv ⟨hu, hv⟩; simp [hu, hv]; exact hRefl false
            · simp [hu]; exact hRefl false
        | or u v =>
          by_cases huv : u < s ∧ v < s
          · obtain ⟨hu, hv⟩ := huv; have hu' := hlt0 u hu; have hv' := hlt0 v hv
            simp only [hu, hv, hu', hv', and_self, ↓reduceIte, dite_true]
            rw [evalMonoGate_append_left st.gates _ A B (st.remap u) hu',
              evalMonoGate_append_left st.gates _ A B (st.remap v) hv']
            exact hOr _ _ _ _ (ih' u hu) (ih' v hv)
          · simp only [huv, ↓reduceIte]
            by_cases hu : u < s
            · have hv : ¬ v < s := fun hv => huv ⟨hu, hv⟩; simp [hu, hv]; exact hRefl false
            · simp [hu]; exact hRefl false
      · simp only [hst_eq, ↓reduceIte]; have hs' : s < t := by omega
        rw [evalMonoGate_append_left st.gates [newGate] A B (st.remap s) (hlt0 s hs')]
        exact ih' s hs'

/-- Specialization of `runElim_single_mono` to `a = true → b = true`. -/
private theorem runElim_single_mono_le {r p q : ℕ} (src : List (MonoGate r p q))
    (g w : ℕ) (hwg : w < g) (A : BoolRect r p) (B : BoolRect p q)
    (hrel : evalMonoGate src A B g = true → evalMonoGate src A B w = true) :
    ∀ t : ℕ, t ≤ src.length →
      let skip : ℕ → Option ℕ := fun idx => if idx = g then some w else none
      let st := runElim src skip (fun i k => .inputA i k) (fun k j => .inputB k j) t
      ∀ s < t, evalMonoGate src A B s = true → evalMonoGate st.gates A B (st.remap s) = true :=
  runElim_single_mono src (fun a b => a = true → b = true) (fun _ h => h)
    (fun _ _ _ h1 h2 h => h2 (h1 h))
    (fun _ _ _ _ h1 h2 h => by
      obtain ⟨ha1, ha2⟩ := Bool.and_eq_true_iff.mp h; rw [h1 ha1, h2 ha2]; rfl)
    (fun _ _ _ _ h1 h2 h => by
      rcases Bool.or_eq_true_iff.mp h with ha1 | ha2
      · rw [h1 ha1]; rfl
      · rw [h2 ha2]; exact Bool.or_true _)
    g w hwg A B hrel

/-- Specialization of `runElim_single_mono` to `b = true → a = true`. -/
private theorem runElim_single_mono_ge {r p q : ℕ} (src : List (MonoGate r p q))
    (g w : ℕ) (hwg : w < g) (A : BoolRect r p) (B : BoolRect p q)
    (hrel : evalMonoGate src A B w = true → evalMonoGate src A B g = true) :
    ∀ t : ℕ, t ≤ src.length →
      let skip : ℕ → Option ℕ := fun idx => if idx = g then some w else none
      let st := runElim src skip (fun i k => .inputA i k) (fun k j => .inputB k j) t
      ∀ s < t, evalMonoGate st.gates A B (st.remap s) = true → evalMonoGate src A B s = true :=
  runElim_single_mono src (fun a b => b = true → a = true) (fun _ h => h)
    (fun _ _ _ h1 h2 h => h1 (h2 h))
    (fun _ _ _ _ h1 h2 h => by
      obtain ⟨hb1, hb2⟩ := Bool.and_eq_true_iff.mp h; rw [h1 hb1, h2 hb2]; rfl)
    (fun _ _ _ _ h1 h2 h => by
      rcases Bool.or_eq_true_iff.mp h with hb1 | hb2
      · rw [h1 hb1]; rfl
      · rw [h2 hb2]; exact Bool.or_true _)
    g w hwg A B hrel

/-! ### Section 3.2: Exact `r * p * q` Monotone `AND`-Gate Lower Bound -/

/-- Indicator matrix pair with a single `true` entry `A[i, k] = true` and `B = 0`. -/
private def singleA {r p q : ℕ} (i : Fin r) (k : Fin p) : BoolRect r p × BoolRect p q :=
  (fun i' k' => decide (i' = i ∧ k' = k), fun _ _ => false)

/-- Indicator matrix pair with `A = 0` and a single `true` entry `B[k, j] = true`. -/
private def singleB {r p q : ℕ} (k : Fin p) (j : Fin q) : BoolRect r p × BoolRect p q :=
  (fun _ _ => false, fun k' j' => decide (k' = k ∧ j' = j))

/-- Indicator matrix pair with `A[i, k] = true`, `B[k, j] = true`, and all other entries `false`. -/
private def pairAB {r p q : ℕ} (i : Fin r) (k : Fin p) (j : Fin q) :
    BoolRect r p × BoolRect p q :=
  (fun i' k' => decide (i' = i ∧ k' = k), fun k' j' => decide (k' = k ∧ j' = j))

/-- Maximal `false` input for output `(i, j)` parameterized by a mask `T : Fin p → Bool`:
row `i` of `A` equals `T`, column `j` of `B` equals `!T`, and every other entry is `true`. -/
private def maxFalse {r p q : ℕ} (i : Fin r) (j : Fin q) (T : Fin p → Bool) :
    BoolRect r p × BoolRect p q :=
  (fun i' k => if i' = i then T k else true,
   fun k j' => if j' = j then !(T k) else true)

private theorem bmmMul_eq_false_iff {r p q : ℕ} (A : BoolRect r p) (B : BoolRect p q)
    (i : Fin r) (j : Fin q) :
    bmmMul A B i j = false ↔ ∀ k : Fin p, (A i k && B k j) = false := by
  constructor
  · intro h k
    by_contra hne
    have ht : (A i k && B k j) = true := by cases h1 : A i k && B k j <;> simp_all
    obtain ⟨hA, hB⟩ := Bool.and_eq_true_iff.mp ht
    have hmul : bmmMul A B i j = true := (bmmMul_iff A B i j).mpr ⟨k, hA, hB⟩
    rw [h] at hmul; cases hmul
  · intro hall
    cases h : bmmMul A B i j with
    | false => rfl
    | true =>
      obtain ⟨k, hA, hB⟩ := (bmmMul_iff A B i j).mp h
      have hk := hall k; rw [hA, hB] at hk; cases hk

private theorem bmmMul_maxFalse_eq_false {r p q : ℕ} (i : Fin r) (j : Fin q) (T : Fin p → Bool) :
    bmmMul (maxFalse (r := r) (q := q) i j T).1 (maxFalse (r := r) (q := q) i j T).2 i j = false := by
  rw [bmmMul_eq_false_iff]
  intro k
  simp [maxFalse]

private theorem le_maxFalse_of_bmmMul_false {r p q : ℕ} {A : BoolRect r p} {B : BoolRect p q}
    {i : Fin r} {j : Fin q} (h : bmmMul A B i j = false) :
    bmmLe A (maxFalse (r := r) (q := q) i j (fun k => A i k)).1 ∧
    bmmLe B (maxFalse (r := r) (q := q) i j (fun k => A i k)).2 := by
  rw [bmmMul_eq_false_iff] at h
  refine ⟨fun i' k hA => ?_, fun k j' hB => ?_⟩
  · by_cases hi : i' = i
    · subst hi; simp [maxFalse, hA]
    · simp [maxFalse, hi]
  · by_cases hj : j' = j
    · subst hj
      have hk := h k
      simp only [maxFalse, ↓reduceIte]
      cases hAk : A i k with
      | false => rfl
      | true => rw [hAk, hB] at hk; cases hk
    · simp [maxFalse, hj]

/-- In a minimum-`andCount` monotone circuit computing `BMM(r, p, q)`, every well-formed `AND`
gate has both children evaluating to `false` on some `maxFalse` input. -/
private theorem min_and_child_false_on_maxFalse {r p q : ℕ} (C : MonoCirc r p q)
    (hcomp : C.ComputesBmm)
    (hmin : ∀ C' : MonoCirc r p q, C'.ComputesBmm → C.andCount ≤ C'.andCount)
    {g u v : ℕ} (hg : g < C.gates.length) (hgate : C.gates[g]? = some (.and u v))
    (hu : u < g) (hv : v < g) :
    (∃ i j T, evalMonoGate C.gates (maxFalse (r := r) (q := q) i j T).1
        (maxFalse (r := r) (q := q) i j T).2 u = false) ∧
    (∃ i j T, evalMonoGate C.gates (maxFalse (r := r) (q := q) i j T).1
        (maxFalse (r := r) (q := q) i j T).2 v = false) := by
  have hchild : ∀ (w1 w2 : ℕ), w1 < g → w2 < g →
      (∀ A B, evalMonoGate C.gates A B g =
        (evalMonoGate C.gates A B w1 && evalMonoGate C.gates A B w2)) →
      ∃ i j T, evalMonoGate C.gates (maxFalse (r := r) (q := q) i j T).1
        (maxFalse (r := r) (q := q) i j T).2 w1 = false := by
    intro w1 w2 hw1 hw2 heval
    by_contra hall
    push Not at hall
    have hallT : ∀ i j T, evalMonoGate C.gates (maxFalse (r := r) (q := q) i j T).1
        (maxFalse (r := r) (q := q) i j T).2 w1 = true := by
      intro i j T; cases h : evalMonoGate C.gates _ _ w1 with
      | true => rfl
      | false => exact absurd h (hall i j T)
    let skip : ℕ → Option ℕ := fun idx => if idx = g then some w2 else none
    let mapA : Fin r → Fin p → MonoGate r p q := fun i k => .inputA i k
    let mapB : Fin p → Fin q → MonoGate r p q := fun k j => .inputB k j
    have hskip_lt : ∀ t' w', skip t' = some w' → w' < t' := by
      intro t' w' h; simp only [skip] at h; split_ifs at h with heq
      cases h; omega
    set st := runElim C.gates skip mapA mapB C.gates.length
    have hspec := runElim_spec C.gates skip mapA mapB hskip_lt (fun _ _ => trivial)
      (fun _ _ => trivial) C.gates.length (le_refl _)
    obtain ⟨hlt, hev, hand, _⟩ := hspec
    let C' : MonoCirc r p q :=
      { gates := st.gates
        out := fun i j => st.remap (C.out i j)
        out_lt := fun i j => hlt (C.out i j) (C.out_lt i j) }
    have hC'_comp : C'.ComputesBmm := by
      intro A B i j
      cases hmul : bmmMul A B i j with
      | true =>
        have horig : evalMonoGate C.gates A B (C.out i j) = true := (hcomp A B i j).trans hmul
        have hrel : evalMonoGate C.gates A B g = true → evalMonoGate C.gates A B w2 = true := by
          intro hgt; rw [heval A B] at hgt; exact (Bool.and_eq_true_iff.mp hgt).2
        exact runElim_single_mono_le C.gates g w2 hw2 A B hrel C.gates.length (le_refl _)
          (C.out i j) (C.out_lt i j) horig
      | false =>
        obtain ⟨hAle, hBle⟩ := le_maxFalse_of_bmmMul_false hmul
        let M := maxFalse (r := r) (q := q) i j (fun k => A i k)
        have hsk_M : ∀ s w', s < C.gates.length → skip s = some w' →
            evalMonoGate C.gates M.1 M.2 s = evalMonoGate C.gates M.1 M.2 w' := by
          intro s w' _ hs
          simp only [skip] at hs; split_ifs at hs with heq
          cases hs; subst heq; rw [heval M.1 M.2, hallT i j (fun k => A i k)]; rfl
        have hA_id : ∀ i' k, evalMonoGate [mapA i' k] M.1 M.2 0 = M.1 i' k := fun i' k => by
          rw [evalMonoGate]; rfl
        have hB_id : ∀ k j', evalMonoGate [mapB k j'] M.1 M.2 0 = M.2 k j' := fun k j' => by
          rw [evalMonoGate]; rfl
        have heqM : evalMonoGate st.gates M.1 M.2 (st.remap (C.out i j)) = false := by
          rw [hev M.1 M.2 M.1 M.2 hA_id hB_id hsk_M (C.out i j) (C.out_lt i j),
            hcomp M.1 M.2 i j, bmmMul_maxFalse_eq_false]
        cases hcur : evalMonoGate st.gates A B (st.remap (C.out i j)) with
        | false => rfl
        | true =>
          have hMtrue := evalMonoGate_mono st.gates hAle hBle (st.remap (C.out i j)) hcur
          rw [heqM] at hMtrue; cases hMtrue
    have hg_mem : g ∈ (Finset.range C.gates.length).filter (fun s =>
        ((skip s).isSome &&
          match C.gates[s]? with | some (.and _ _) => true | _ => false) = true) := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hg, by simp only [skip, ↓reduceIte, Option.isSome_some, hgate, Bool.and_self]⟩
    have hcard_pos : 1 ≤ ((Finset.range C.gates.length).filter (fun s =>
        ((skip s).isSome &&
          match C.gates[s]? with | some (.and _ _) => true | _ => false) = true)).card :=
      Finset.one_le_card.mpr ⟨g, hg_mem⟩
    rw [List.take_length] at hand
    have hle := hmin C' hC'_comp
    change C.gates.countP _ ≤ st.gates.countP _ at hle
    change st.gates.countP _ + _ ≤ C.gates.countP _ at hand
    omega
  refine ⟨hchild u v hu hv (fun A B => ?_), hchild v u hv hu (fun A B => ?_)⟩
  · rw [evalMonoGate, hgate]; simp [hu, hv]
  · rw [evalMonoGate, hgate]; simp [hu, hv, Bool.and_comm]

/-- **Exact Rectangular Monotone `AND`-Gate Lower Bound (Paterson 1975 / Mehlhorn–Galil 1976):**
Every monotone Boolean circuit computing `r × p × q` Boolean matrix multiplication requires at
least `r * p * q` `AND` gates. Proved unconditionally by induction on `p`, using a minimum-`AND`
circuit, `maxFalse` witness injectivity, and gate elimination under `A[*, 0] := true, B[0, *] := false`. -/
theorem fm71_monotone_bmm_rect_and_lb (r p q : ℕ) (C : MonoCirc r p q) (hcomp : C.ComputesBmm) :
    r * p * q ≤ C.andCount := by
  induction p with
  | zero => simp
  | succ p ih =>
    classical
    -- Choose a minimum-`andCount` monotone circuit computing `BMM(r, p + 1, q)`
    have hex_m : ∃ m : ℕ, ∃ C₀ : MonoCirc r (p + 1) q, C₀.ComputesBmm ∧ C₀.andCount = m :=
      ⟨C.andCount, C, hcomp, rfl⟩
    let mMin := Nat.find hex_m
    obtain ⟨Cmin, hmin_comp, hmin_cnt⟩ := Nat.find_spec hex_m
    have hmin_le_C : Cmin.andCount ≤ C.andCount := by
      rw [hmin_cnt]; exact Nat.find_min' hex_m ⟨C, hcomp, rfl⟩
    have hmin_opt : ∀ C' : MonoCirc r (p + 1) q, C'.ComputesBmm → Cmin.andCount ≤ C'.andCount := by
      intro C' hC'; rw [hmin_cnt]; exact Nat.find_min' hex_m ⟨C', hC', rfl⟩
    let k0 : Fin (p + 1) := ⟨0, Nat.zero_lt_succ p⟩
    -- For each `(i, j)`, find the first gate `hStar i j` that fires on `pairAB i 0 j` but not on
    -- `singleA i 0` or `singleB 0 j`.
    let Create0 (i : Fin r) (j : Fin q) (g : ℕ) : Prop :=
      g < Cmin.gates.length ∧
      evalMonoGate Cmin.gates (pairAB (r := r) (q := q) i k0 j).1
        (pairAB (r := r) (q := q) i k0 j).2 g = true ∧
      evalMonoGate Cmin.gates (singleA (r := r) (q := q) i k0).1
        (singleA (r := r) (q := q) i k0).2 g = false ∧
      evalMonoGate Cmin.gates (singleB (r := r) (q := q) k0 j).1
        (singleB (r := r) (q := q) k0 j).2 g = false
    have hCreate0_ex : ∀ (i : Fin r) (j : Fin q), ∃ g, Create0 i j g := by
      intro i j
      refine ⟨Cmin.out i j, Cmin.out_lt i j, ?_, ?_, ?_⟩
      · rw [hmin_comp]; rw [bmmMul_iff]; exact ⟨k0, by simp [pairAB]⟩
      · rw [hmin_comp]; rw [bmmMul_eq_false_iff]; intro k; simp [singleA]
      · rw [hmin_comp]; rw [bmmMul_eq_false_iff]; intro k; simp [singleB]
    let hStar (i : Fin r) (j : Fin q) : ℕ := Nat.find (hCreate0_ex i j)
    have hStar_spec : ∀ i j, Create0 i j (hStar i j) := fun i j => Nat.find_spec (hCreate0_ex i j)
    have hStar_min : ∀ i j g, g < hStar i j → ¬ Create0 i j g := fun i j g hg =>
      Nat.find_min (hCreate0_ex i j) hg
    -- Every `hStar i j` is a well-formed `AND` gate whose two children separate `singleA i 0` and `singleB 0 j`
    have hStar_and : ∀ i j, ∃ u v, Cmin.gates[hStar i j]? = some (.and u v) ∧
        u < hStar i j ∧ v < hStar i j ∧
        ((evalMonoGate Cmin.gates (singleA (r := r) (q := q) i k0).1
            (singleA (r := r) (q := q) i k0).2 u = true ∧
          evalMonoGate Cmin.gates (singleB (r := r) (q := q) k0 j).1
            (singleB (r := r) (q := q) k0 j).2 v = true) ∨
         (evalMonoGate Cmin.gates (singleB (r := r) (q := q) k0 j).1
            (singleB (r := r) (q := q) k0 j).2 u = true ∧
          evalMonoGate Cmin.gates (singleA (r := r) (q := q) i k0).1
            (singleA (r := r) (q := q) i k0).2 v = true)) := by
      intro i j
      obtain ⟨hlt, hpair, hA0, hB0⟩ := hStar_spec i j
      have hget : Cmin.gates[hStar i j]? = some Cmin.gates[hStar i j] :=
        List.getElem?_eq_getElem hlt
      rw [evalMonoGate, hget] at hpair hA0 hB0
      cases hg : Cmin.gates[hStar i j] with
      | inputA i' k' =>
        simp [hg, pairAB, singleA] at hpair hA0; simp [hpair] at hA0
      | inputB k' j' =>
        simp [hg, pairAB, singleB] at hpair hB0; simp [hpair] at hB0
      | const b => simp [hg] at hpair hA0; simp [hpair] at hA0
      | or u v =>
        rw [hg] at hpair hA0 hB0
        by_cases huv : u < hStar i j ∧ v < hStar i j
        · obtain ⟨hu, hv⟩ := huv
          simp only [hu, hv, dite_true] at hpair hA0 hB0
          obtain ⟨hAu, hAv⟩ := Bool.or_eq_false_iff.mp hA0
          obtain ⟨hBu, hBv⟩ := Bool.or_eq_false_iff.mp hB0
          rcases Bool.or_eq_true_iff.mp hpair with hpu | hpv
          · exact absurd ⟨lt_trans hu hlt, hpu, hAu, hBu⟩ (hStar_min i j u hu)
          · exact absurd ⟨lt_trans hv hlt, hpv, hAv, hBv⟩ (hStar_min i j v hv)
        · exfalso
          by_cases hu : u < hStar i j
          · have hv : ¬ v < hStar i j := fun hv => huv ⟨hu, hv⟩
            simp [hu, hv] at hpair
          · simp [hu] at hpair
      | and u v =>
        rw [hg] at hpair hA0 hB0
        by_cases huv : u < hStar i j ∧ v < hStar i j
        · obtain ⟨hu, hv⟩ := huv
          simp only [hu, hv, dite_true] at hpair hA0 hB0
          obtain ⟨hpu, hpv⟩ := Bool.and_eq_true_iff.mp hpair
          have hchildT : ∀ w, w < hStar i j →
              evalMonoGate Cmin.gates (pairAB (r := r) (q := q) i k0 j).1
                (pairAB (r := r) (q := q) i k0 j).2 w = true →
              evalMonoGate Cmin.gates (singleA (r := r) (q := q) i k0).1
                (singleA (r := r) (q := q) i k0).2 w = true ∨
              evalMonoGate Cmin.gates (singleB (r := r) (q := q) k0 j).1
                (singleB (r := r) (q := q) k0 j).2 w = true := by
            intro w hw hpw; by_contra hnot; push Not at hnot
            exact hStar_min i j w hw ⟨lt_trans hw hlt, hpw,
              by cases h : evalMonoGate Cmin.gates _ _ w <;> simp_all,
              by cases h : evalMonoGate Cmin.gates _ _ w <;> simp_all⟩
          refine ⟨u, v, by rw [hget, hg], hu, hv, ?_⟩
          rcases hchildT u hu hpu with hAu | hBu <;> rcases hchildT v hv hpv with hAv | hBv
          · rw [hAu, hAv] at hA0; cases hA0
          · exact Or.inl ⟨hAu, hBv⟩
          · exact Or.inr ⟨hBu, hAv⟩
          · rw [hBu, hBv] at hB0; cases hB0
        · exfalso
          by_cases hu : u < hStar i j
          · have hv : ¬ v < hStar i j := fun hv => huv ⟨hu, hv⟩
            simp [hu, hv] at hpair
          · simp [hu] at hpair
    -- Injectivity of `(i, j) ↦ hStar i j` via `min_and_child_false_on_maxFalse`
    have hsingleA_maxF : ∀ (w : ℕ) (i i_w : Fin r) (j_w : Fin q) (T_w : Fin (p + 1) → Bool),
        evalMonoGate Cmin.gates (singleA (r := r) (q := q) i k0).1
          (singleA (r := r) (q := q) i k0).2 w = true →
        evalMonoGate Cmin.gates (maxFalse (r := r) (q := q) i_w j_w T_w).1
          (maxFalse (r := r) (q := q) i_w j_w T_w).2 w = false →
        i = i_w ∧ T_w k0 = false := by
      intro w i i_w j_w T_w hT hF
      by_contra hnot
      have hAle : bmmLe (singleA (r := r) (q := q) i k0).1
          (maxFalse (r := r) (q := q) i_w j_w T_w).1 := by
        intro i' k' h1
        simp only [singleA, decide_eq_true_eq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        simp only [maxFalse]
        split_ifs with heq
        · cases hTk : T_w k0 with
          | true => rfl
          | false => exact absurd ⟨heq, hTk⟩ hnot
        · rfl
      have hBle : bmmLe (singleA (r := r) (q := q) i k0).2
          (maxFalse (r := r) (q := q) i_w j_w T_w).2 := fun _ _ h => by simp [singleA] at h
      have hM := evalMonoGate_mono Cmin.gates hAle hBle w hT
      rw [hF] at hM; cases hM
    have hsingleB_maxF : ∀ (w : ℕ) (j : Fin q) (i_w : Fin r) (j_w : Fin q) (T_w : Fin (p + 1) → Bool),
        evalMonoGate Cmin.gates (singleB (r := r) (q := q) k0 j).1
          (singleB (r := r) (q := q) k0 j).2 w = true →
        evalMonoGate Cmin.gates (maxFalse (r := r) (q := q) i_w j_w T_w).1
          (maxFalse (r := r) (q := q) i_w j_w T_w).2 w = false →
        j = j_w ∧ T_w k0 = true := by
      intro w j i_w j_w T_w hT hF
      by_contra hnot
      have hAle : bmmLe (singleB (r := r) (q := q) k0 j).1
          (maxFalse (r := r) (q := q) i_w j_w T_w).1 := fun _ _ h => by simp [singleB] at h
      have hBle : bmmLe (singleB (r := r) (q := q) k0 j).2
          (maxFalse (r := r) (q := q) i_w j_w T_w).2 := by
        intro k' j' h1
        simp only [singleB, decide_eq_true_eq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        simp only [maxFalse]
        split_ifs with heq
        · cases hTk : T_w k0 with
          | false => rfl
          | true => exact absurd ⟨heq, hTk⟩ hnot
        · rfl
      have hM := evalMonoGate_mono Cmin.gates hAle hBle w hT
      rw [hF] at hM; cases hM
    have hStar_inj : Function.Injective (fun pr : Fin r × Fin q => hStar pr.1 pr.2) := by
      rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
      dsimp only at heq
      obtain ⟨u, v, hgate1, hu, hv, hdir1⟩ := hStar_and i₁ j₁
      obtain ⟨u', v', hgate2, _, _, hdir2⟩ := hStar_and i₂ j₂
      rw [← heq] at hgate2
      rw [hgate1] at hgate2
      cases hgate2
      obtain ⟨⟨iu, ju, Tu, hFu⟩, ⟨iv, jv, Tv, hFv⟩⟩ :=
        min_and_child_false_on_maxFalse Cmin hmin_comp hmin_opt (hStar_spec i₁ j₁).1 hgate1 hu hv
      rcases hdir1 with ⟨hAu1, hBv1⟩ | ⟨hBu1, hAv1⟩ <;>
        rcases hdir2 with ⟨hAu2, hBv2⟩ | ⟨hBu2, hAv2⟩
      · have h1 := hsingleA_maxF u i₁ iu ju Tu hAu1 hFu
        have h2 := hsingleA_maxF u i₂ iu ju Tu hAu2 hFu
        have h3 := hsingleB_maxF v j₁ iv jv Tv hBv1 hFv
        have h4 := hsingleB_maxF v j₂ iv jv Tv hBv2 hFv
        exact Prod.ext (h1.1.trans h2.1.symm) (h3.1.trans h4.1.symm)
      · have h1 := hsingleA_maxF u i₁ iu ju Tu hAu1 hFu
        have h2 := hsingleB_maxF u j₂ iu ju Tu hBu2 hFu
        rw [h1.2] at h2; cases h2.2
      · have h1 := hsingleB_maxF u j₁ iu ju Tu hBu1 hFu
        have h2 := hsingleA_maxF u i₂ iu ju Tu hAu2 hFu
        rw [h1.2] at h2; cases h2.2
      · have h1 := hsingleB_maxF u j₁ iu ju Tu hBu1 hFu
        have h2 := hsingleB_maxF u j₂ iu ju Tu hBu2 hFu
        have h3 := hsingleA_maxF v i₁ iv jv Tv hAv1 hFv
        have h4 := hsingleA_maxF v i₂ iv jv Tv hAv2 hFv
        exact Prod.ext (h3.1.trans h4.1.symm) (h1.1.trans h2.1.symm)
    -- Restrict `A[*, 0] := true, B[0, *] := false` and eliminate all `r * q` gates `hStar i j`
    let mapA : Fin r → Fin (p + 1) → MonoGate r p q := fun i k =>
      Fin.cases (.const true) (fun k' => .inputA i k') k
    let mapB : Fin (p + 1) → Fin q → MonoGate r p q := fun k j =>
      Fin.cases (.const false) (fun k' => .inputB k' j) k
    let skip : ℕ → Option ℕ := fun t =>
      if h : ∃ pr : Fin r × Fin q, hStar pr.1 pr.2 = t then
        let pr := Classical.choose h
        match Cmin.gates[t]? with
        | some (.and u v) =>
          if evalMonoGate Cmin.gates (singleA (r := r) (q := q) pr.1 k0).1
              (singleA (r := r) (q := q) pr.1 k0).2 u then some v else some u
        | _ => none
      else none
    have hskip_at : ∀ (i : Fin r) (j : Fin q),
        ∃ u v, Cmin.gates[hStar i j]? = some (.and u v) ∧ u < hStar i j ∧ v < hStar i j ∧
          (skip (hStar i j) = some v ∧
            evalMonoGate Cmin.gates (singleA (r := r) (q := q) i k0).1
              (singleA (r := r) (q := q) i k0).2 u = true ∨
           skip (hStar i j) = some u ∧
            evalMonoGate Cmin.gates (singleA (r := r) (q := q) i k0).1
              (singleA (r := r) (q := q) i k0).2 v = true) := by
      intro i j
      obtain ⟨u, v, hgate, hu, hv, hdir⟩ := hStar_and i j
      have hex : ∃ pr : Fin r × Fin q, hStar pr.1 pr.2 = hStar i j := ⟨(i, j), rfl⟩
      have hch : Classical.choose hex = (i, j) := hStar_inj (Classical.choose_spec hex)
      refine ⟨u, v, hgate, hu, hv, ?_⟩
      simp only [skip, hex, ↓reduceDIte, hch, hgate]
      rcases hdir with ⟨hAu, _⟩ | ⟨_, hAv⟩
      · left; simp [hAu]
      · by_cases hAu : evalMonoGate Cmin.gates (singleA (r := r) (q := q) i k0).1
            (singleA (r := r) (q := q) i k0).2 u = true
        · left; simp [hAu]
        · right; simp [hAu, hAv]
    have hskip_lt : ∀ t w, skip t = some w → w < t := by
      intro t w h
      by_cases hex : ∃ pr : Fin r × Fin q, hStar pr.1 pr.2 = t
      · obtain ⟨⟨i₀, j₀⟩, rfl⟩ := hex
        obtain ⟨u, v, _, hu, hv, hor⟩ := hskip_at i₀ j₀
        rcases hor with ⟨hs, _⟩ | ⟨hs, _⟩ <;> (rw [hs] at h; cases h; assumption)
      · simp only [skip, hex, ↓reduceDIte] at h; cases h
    set st := runElim Cmin.gates skip mapA mapB Cmin.gates.length
    have hspec := runElim_spec Cmin.gates skip mapA mapB hskip_lt
      (fun i k => by refine Fin.cases ?_ (fun _ => ?_) k <;> simp [mapA])
      (fun k j => by refine Fin.cases ?_ (fun _ => ?_) k <;> simp [mapB])
      Cmin.gates.length (le_refl _)
    obtain ⟨hlt, hev, hand, _⟩ := hspec
    let Csub : MonoCirc r p q :=
      { gates := st.gates
        out := fun i j => st.remap (Cmin.out i j)
        out_lt := fun i j => hlt (Cmin.out i j) (Cmin.out_lt i j) }
    have hCsub_comp : Csub.ComputesBmm := by
      intro A' B' i j
      let A : BoolRect r (p + 1) := fun i' k => Fin.cases true (fun k' => A' i' k') k
      let B : BoolRect (p + 1) q := fun k j' => Fin.cases false (fun k' => B' k' j') k
      have hA_eq : ∀ i' k, evalMonoGate [mapA i' k] A' B' 0 = A i' k := by
        intro i' k
        refine Fin.cases ?_ (fun k' => ?_) k <;> (rw [evalMonoGate]; rfl)
      have hB_eq : ∀ k j', evalMonoGate [mapB k j'] A' B' 0 = B k j' := by
        intro k j'
        refine Fin.cases ?_ (fun k' => ?_) k <;> (rw [evalMonoGate]; rfl)
      have hsk_ev : ∀ s w, s < Cmin.gates.length → skip s = some w →
          evalMonoGate Cmin.gates A B s = evalMonoGate Cmin.gates A B w := by
        intro s w _ hs
        have hex : ∃ pr : Fin r × Fin q, hStar pr.1 pr.2 = s := by
          by_contra hno; simp only [skip, hno, ↓reduceDIte] at hs; cases hs
        obtain ⟨⟨i₀, j₀⟩, rfl⟩ := hex
        obtain ⟨u, v, hgate, hu, hv, hor⟩ := hskip_at i₀ j₀
        have hAle : bmmLe (singleA (r := r) (q := q) i₀ k0).1 A := by
          intro i' k' h1
          simp only [singleA, decide_eq_true_eq] at h1
          obtain ⟨rfl, rfl⟩ := h1
          rfl
        have hBle : bmmLe (singleA (r := r) (q := q) i₀ k0).2 B := fun _ _ h => by simp [singleA] at h
        rw [evalMonoGate, hgate]
        simp only [hu, hv, dite_true]
        rcases hor with ⟨hs', hAu⟩ | ⟨hs', hAv⟩
        · rw [hs'] at hs; cases hs
          rw [evalMonoGate_mono Cmin.gates hAle hBle u hAu]; rfl
        · rw [hs'] at hs; cases hs
          rw [evalMonoGate_mono Cmin.gates hAle hBle v hAv, Bool.and_true]
      have hres := hev A' B' A B hA_eq hB_eq hsk_ev (Cmin.out i j) (Cmin.out_lt i j)
      rw [hres, hmin_comp A B i j]
      apply Bool.eq_iff_iff.mpr
      rw [bmmMul_iff, bmmMul_iff]
      constructor
      · rintro ⟨k, hAk, hBk⟩
        refine Fin.cases ?_ (fun k' => ?_) k hAk hBk
        · intro _ hF; cases hF
        · intro hA' hB'; exact ⟨k', hA', hB'⟩
      · rintro ⟨k', hA', hB'⟩
        exact ⟨k'.succ, hA', hB'⟩
    let S : Finset ℕ := (Finset.univ : Finset (Fin r × Fin q)).image (fun pr => hStar pr.1 pr.2)
    have hS_card : S.card = r * q := by
      rw [Finset.card_image_of_injective _ hStar_inj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
    rw [List.take_length] at hand
    have hih := ih Csub hCsub_comp
    have hsub_and : Csub.andCount + r * q ≤ Cmin.andCount := by
      dsimp only [MonoCirc.andCount, Csub]
      refine le_trans (Nat.add_le_add_left ?_ _) hand
      rw [← hS_card]
      refine Finset.card_le_card fun t ht => ?_
      obtain ⟨⟨i₀, j₀⟩, _, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨u, v, hgate, _, _, hor⟩ := hskip_at i₀ j₀
      have hisSome : (skip (hStar i₀ j₀)).isSome = true := by
        rcases hor with ⟨hs, _⟩ | ⟨hs, _⟩ <;> simp [hs]
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨(hStar_spec i₀ j₀).1, by simp only [hisSome, hgate, Bool.and_self]⟩
    have hmul : r * (p + 1) * q = r * p * q + r * q := by ring
    omega

/-! ### Section 3.3: Exact `r * q * (p - 1)` Monotone `OR`-Gate Lower Bound & Flagship Theorem 2 -/

/-- Dual `OR`-witness input `X_or i j`: `A` all `true`, `B[k, j] = false` for `k ≥ 1`. -/
private def xOrInput {r p' q : ℕ} (_i : Fin r) (j : Fin q) :
    BoolRect r (p' + 2) × BoolRect (p' + 2) q :=
  (fun _ _ => true, fun k j' => if j' = j ∧ k.val ≠ 0 then false else true)

/-- Dual `OR`-witness input `Y_or i j`: `A[i, 0] = false`, all other entries `true`. -/
private def yOrInput {r p' q : ℕ} (i : Fin r) (_j : Fin q) :
    BoolRect r (p' + 2) × BoolRect (p' + 2) q :=
  (fun i' k => if i' = i ∧ k.val = 0 then false else true, fun _ _ => true)

/-- Dual `OR`-witness input `Z_or i j`: `maxFalse i j (fun k => decide (k.val ≠ 0))`. -/
private def zOrInput {r p' q : ℕ} (i : Fin r) (j : Fin q) :
    BoolRect r (p' + 2) × BoolRect (p' + 2) q :=
  maxFalse (r := r) (q := q) i j (fun k => decide (k.val ≠ 0))

/-- In a minimum-`orCount` monotone circuit computing `BMM(r, p, q)`, every well-formed `OR` gate
has both children evaluating to `true` on some `pairAB i k j` input. -/
private theorem min_or_child_true_on_pair {r p q : ℕ} (C : MonoCirc r p q)
    (hcomp : C.ComputesBmm)
    (hmin : ∀ C' : MonoCirc r p q, C'.ComputesBmm → C.orCount ≤ C'.orCount)
    {g u v : ℕ} (hg : g < C.gates.length) (hgate : C.gates[g]? = some (.or u v))
    (hu : u < g) (hv : v < g) :
    (∃ i k j, evalMonoGate C.gates (pairAB (r := r) (q := q) i k j).1
        (pairAB (r := r) (q := q) i k j).2 u = true) ∧
    (∃ i k j, evalMonoGate C.gates (pairAB (r := r) (q := q) i k j).1
        (pairAB (r := r) (q := q) i k j).2 v = true) := by
  have hchild : ∀ (w1 w2 : ℕ), w1 < g → w2 < g →
      (∀ A B, evalMonoGate C.gates A B g =
        (evalMonoGate C.gates A B w1 || evalMonoGate C.gates A B w2)) →
      ∃ i k j, evalMonoGate C.gates (pairAB (r := r) (q := q) i k j).1
        (pairAB (r := r) (q := q) i k j).2 w1 = true := by
    intro w1 w2 hw1 hw2 heval
    by_contra hall
    push Not at hall
    have hallF : ∀ i k j, evalMonoGate C.gates (pairAB (r := r) (q := q) i k j).1
        (pairAB (r := r) (q := q) i k j).2 w1 = false := by
      intro i k j; cases h : evalMonoGate C.gates _ _ w1 with
      | false => rfl
      | true => exact absurd h (hall i k j)
    let skip : ℕ → Option ℕ := fun idx => if idx = g then some w2 else none
    let mapA : Fin r → Fin p → MonoGate r p q := fun i k => .inputA i k
    let mapB : Fin p → Fin q → MonoGate r p q := fun k j => .inputB k j
    have hskip_lt : ∀ t' w', skip t' = some w' → w' < t' := by
      intro t' w' h; simp only [skip] at h; split_ifs at h with heq
      cases h; omega
    set st := runElim C.gates skip mapA mapB C.gates.length
    have hspec := runElim_spec C.gates skip mapA mapB hskip_lt (fun _ _ => trivial)
      (fun _ _ => trivial) C.gates.length (le_refl _)
    obtain ⟨hlt, hev, _, hor⟩ := hspec
    let C' : MonoCirc r p q :=
      { gates := st.gates
        out := fun i j => st.remap (C.out i j)
        out_lt := fun i j => hlt (C.out i j) (C.out_lt i j) }
    have hC'_comp : C'.ComputesBmm := by
      intro A B i j
      cases hmul : bmmMul A B i j with
      | false =>
        cases hcur : evalMonoGate st.gates A B (st.remap (C.out i j)) with
        | false => rfl
        | true =>
          have hrel : evalMonoGate C.gates A B w2 = true → evalMonoGate C.gates A B g = true := by
            intro hw; rw [heval A B, hw]; exact Bool.or_true _
          have horig := runElim_single_mono_ge C.gates g w2 hw2 A B hrel C.gates.length (le_refl _)
            (C.out i j) (C.out_lt i j) hcur
          rw [hcomp A B i j, hmul] at horig; cases horig
      | true =>
        obtain ⟨k, hAk, hBk⟩ := (bmmMul_iff A B i j).mp hmul
        let P := pairAB (r := r) (q := q) i k j
        have hAle : bmmLe P.1 A := by
          intro i' k' h1; simp only [P, pairAB, decide_eq_true_eq] at h1
          obtain ⟨rfl, rfl⟩ := h1; exact hAk
        have hBle : bmmLe P.2 B := by
          intro k' j' h1; simp only [P, pairAB, decide_eq_true_eq] at h1
          obtain ⟨rfl, rfl⟩ := h1; exact hBk
        have hsk_P : ∀ s w', s < C.gates.length → skip s = some w' →
            evalMonoGate C.gates P.1 P.2 s = evalMonoGate C.gates P.1 P.2 w' := by
          intro s w' _ hs
          simp only [skip] at hs; split_ifs at hs with heq
          cases hs; subst heq; rw [heval P.1 P.2, hallF i k j]; rfl
        have hA_id : ∀ i' k', evalMonoGate [mapA i' k'] P.1 P.2 0 = P.1 i' k' := fun _ _ => by
          rw [evalMonoGate]; rfl
        have hB_id : ∀ k' j', evalMonoGate [mapB k' j'] P.1 P.2 0 = P.2 k' j' := fun _ _ => by
          rw [evalMonoGate]; rfl
        have hPtrue : evalMonoGate st.gates P.1 P.2 (st.remap (C.out i j)) = true := by
          rw [hev P.1 P.2 P.1 P.2 hA_id hB_id hsk_P (C.out i j) (C.out_lt i j),
            hcomp P.1 P.2 i j, bmmMul_iff]
          exact ⟨k, by simp [P, pairAB]⟩
        exact evalMonoGate_mono st.gates hAle hBle (st.remap (C.out i j)) hPtrue
    have hg_mem : g ∈ (Finset.range C.gates.length).filter (fun s =>
        ((skip s).isSome &&
          match C.gates[s]? with | some (.or _ _) => true | _ => false) = true) := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hg, by simp only [skip, ↓reduceIte, Option.isSome_some, hgate, Bool.and_self]⟩
    have hcard_pos : 1 ≤ ((Finset.range C.gates.length).filter (fun s =>
        ((skip s).isSome &&
          match C.gates[s]? with | some (.or _ _) => true | _ => false) = true)).card :=
      Finset.one_le_card.mpr ⟨g, hg_mem⟩
    rw [List.take_length] at hor
    have hle := hmin C' hC'_comp
    have h1 : st.gates.countP (fun g => match g with | .or _ _ => true | _ => false) + 1 ≤
        C.gates.countP (fun g => match g with | .or _ _ => true | _ => false) :=
      le_trans (Nat.add_le_add_left hcard_pos _) hor
    change C.gates.countP _ ≤ st.gates.countP _ at hle
    omega
  refine ⟨hchild u v hu hv (fun A B => ?_), hchild v u hv hu (fun A B => ?_)⟩
  · rw [evalMonoGate, hgate]; simp [hu, hv]
  · rw [evalMonoGate, hgate]; simp [hu, hv, Bool.or_comm]

/-- **Exact Rectangular Monotone `OR`-Gate Lower Bound (Paterson 1975 / Mehlhorn–Galil 1976):**
For every `p ≥ 1`, every monotone Boolean circuit computing `r × p × q` Boolean matrix
multiplication requires at least `r * q * (p - 1)` `OR` gates. Proved unconditionally by
dual induction on `p' = p - 1`, using a minimum-`OR` circuit, `pairAB` witness injectivity,
and gate elimination under `A[*, 0] := false, B[0, *] := false`. -/
theorem fm71_monotone_bmm_rect_or_lb (r p q : ℕ) (hp : 1 ≤ p) (C : MonoCirc r p q)
    (hcomp : C.ComputesBmm) :
    r * q * (p - 1) ≤ C.orCount := by
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction p' with
  | zero => simp
  | succ p' ih =>
    classical
    have hex_m : ∃ m : ℕ, ∃ C₀ : MonoCirc r (p' + 2) q, C₀.ComputesBmm ∧ C₀.orCount = m :=
      ⟨C.orCount, C, hcomp, rfl⟩
    obtain ⟨Cmin, hmin_comp, hmin_cnt⟩ := Nat.find_spec hex_m
    have hmin_le_C : Cmin.orCount ≤ C.orCount := by
      rw [hmin_cnt]; exact Nat.find_min' hex_m ⟨C, hcomp, rfl⟩
    have hmin_opt : ∀ C' : MonoCirc r (p' + 2) q, C'.ComputesBmm → Cmin.orCount ≤ C'.orCount := by
      intro C' hC'; rw [hmin_cnt]; exact Nat.find_min' hex_m ⟨C', hC', rfl⟩
    let k0 : Fin (p' + 2) := ⟨0, by omega⟩
    let k1 : Fin (p' + 2) := ⟨1, by omega⟩
    let Split0 (i : Fin r) (j : Fin q) (g : ℕ) : Prop :=
      g < Cmin.gates.length ∧
      evalMonoGate Cmin.gates (xOrInput (r := r) (p' := p') (q := q) i j).1
        (xOrInput (r := r) (p' := p') (q := q) i j).2 g = true ∧
      evalMonoGate Cmin.gates (yOrInput (r := r) (p' := p') (q := q) i j).1
        (yOrInput (r := r) (p' := p') (q := q) i j).2 g = true ∧
      evalMonoGate Cmin.gates (zOrInput (r := r) (p' := p') (q := q) i j).1
        (zOrInput (r := r) (p' := p') (q := q) i j).2 g = false
    have hSplit0_ex : ∀ (i : Fin r) (j : Fin q), ∃ g, Split0 i j g := by
      intro i j
      refine ⟨Cmin.out i j, Cmin.out_lt i j, ?_, ?_, ?_⟩
      · rw [hmin_comp, bmmMul_iff]; exact ⟨k0, by simp [xOrInput, k0]⟩
      · rw [hmin_comp, bmmMul_iff]; exact ⟨k1, by simp [yOrInput, k1]⟩
      · rw [hmin_comp]; exact bmmMul_maxFalse_eq_false i j _
    let oStar (i : Fin r) (j : Fin q) : ℕ := Nat.find (hSplit0_ex i j)
    have oStar_spec : ∀ i j, Split0 i j (oStar i j) := fun i j => Nat.find_spec (hSplit0_ex i j)
    have oStar_min : ∀ i j g, g < oStar i j → ¬ Split0 i j g := fun i j g hg =>
      Nat.find_min (hSplit0_ex i j) hg
    have oStar_or : ∀ i j, ∃ u v, Cmin.gates[oStar i j]? = some (.or u v) ∧
        u < oStar i j ∧ v < oStar i j ∧
        ((evalMonoGate Cmin.gates (yOrInput (r := r) (p' := p') (q := q) i j).1
            (yOrInput (r := r) (p' := p') (q := q) i j).2 u = false ∧
          evalMonoGate Cmin.gates (xOrInput (r := r) (p' := p') (q := q) i j).1
            (xOrInput (r := r) (p' := p') (q := q) i j).2 v = false) ∨
         (evalMonoGate Cmin.gates (xOrInput (r := r) (p' := p') (q := q) i j).1
            (xOrInput (r := r) (p' := p') (q := q) i j).2 u = false ∧
          evalMonoGate Cmin.gates (yOrInput (r := r) (p' := p') (q := q) i j).1
            (yOrInput (r := r) (p' := p') (q := q) i j).2 v = false)) := by
      intro i j
      obtain ⟨hlt, hx, hy, hz⟩ := oStar_spec i j
      have hget : Cmin.gates[oStar i j]? = some Cmin.gates[oStar i j] :=
        List.getElem?_eq_getElem hlt
      rw [evalMonoGate, hget] at hx hy hz
      cases hg : Cmin.gates[oStar i j] with
      | inputA i' k' =>
        simp only [hg, yOrInput, zOrInput, maxFalse] at hy hz
        by_cases h1 : i' = i <;> by_cases h2 : k'.val = 0 <;> simp [h1, h2] at hy hz
      | inputB k' j' =>
        simp only [hg, xOrInput, zOrInput, maxFalse] at hx hz
        by_cases h1 : j' = j <;> by_cases h2 : k'.val = 0 <;> simp [h1, h2] at hx hz
      | const b => simp [hg] at hx hz; simp [hx] at hz
      | and u v =>
        rw [hg] at hx hy hz
        by_cases huv : u < oStar i j ∧ v < oStar i j
        · obtain ⟨hu, hv⟩ := huv
          simp only [hu, hv, dite_true] at hx hy hz
          obtain ⟨hxu, hxv⟩ := Bool.and_eq_true_iff.mp hx
          obtain ⟨hyu, hyv⟩ := Bool.and_eq_true_iff.mp hy
          rcases Bool.and_eq_false_iff.mp hz with hzu | hzv
          · exact absurd ⟨lt_trans hu hlt, hxu, hyu, hzu⟩ (oStar_min i j u hu)
          · exact absurd ⟨lt_trans hv hlt, hxv, hyv, hzv⟩ (oStar_min i j v hv)
        · exfalso
          by_cases hu : u < oStar i j
          · have hv : ¬ v < oStar i j := fun hv => huv ⟨hu, hv⟩; simp [hu, hv] at hx
          · simp [hu] at hx
      | or u v =>
        rw [hg] at hx hy hz
        by_cases huv : u < oStar i j ∧ v < oStar i j
        · obtain ⟨hu, hv⟩ := huv
          simp only [hu, hv, dite_true] at hx hy hz
          obtain ⟨hzu, hzv⟩ := Bool.or_eq_false_iff.mp hz
          have hchildF : ∀ w, w < oStar i j →
              evalMonoGate Cmin.gates (zOrInput (r := r) (p' := p') (q := q) i j).1
                (zOrInput (r := r) (p' := p') (q := q) i j).2 w = false →
              evalMonoGate Cmin.gates (yOrInput (r := r) (p' := p') (q := q) i j).1
                (yOrInput (r := r) (p' := p') (q := q) i j).2 w = false ∨
              evalMonoGate Cmin.gates (xOrInput (r := r) (p' := p') (q := q) i j).1
                (xOrInput (r := r) (p' := p') (q := q) i j).2 w = false := by
            intro w hw hzw; by_contra hnot; push Not at hnot
            exact oStar_min i j w hw ⟨lt_trans hw hlt,
              by cases h : evalMonoGate Cmin.gates _ _ w <;> simp_all,
              by cases h : evalMonoGate Cmin.gates _ _ w <;> simp_all, hzw⟩
          refine ⟨u, v, by rw [hget, hg], hu, hv, ?_⟩
          rcases hchildF u hu hzu with hyu | hxu <;> rcases hchildF v hv hzv with hyv | hxv
          · rw [hyu, hyv] at hy; cases hy
          · exact Or.inl ⟨hyu, hxv⟩
          · exact Or.inr ⟨hxu, hyv⟩
          · rw [hxu, hxv] at hx; cases hx
        · exfalso
          by_cases hu : u < oStar i j
          · have hv : ¬ v < oStar i j := fun hv => huv ⟨hu, hv⟩; simp [hu, hv] at hx
          · simp [hu] at hx
    have hpair_yOr : ∀ (w : ℕ) (iw i : Fin r) (kw : Fin (p' + 2)) (jw j : Fin q),
        evalMonoGate Cmin.gates (pairAB (r := r) (q := q) iw kw jw).1
          (pairAB (r := r) (q := q) iw kw jw).2 w = true →
        evalMonoGate Cmin.gates (yOrInput (r := r) (p' := p') (q := q) i j).1
          (yOrInput (r := r) (p' := p') (q := q) i j).2 w = false →
        iw = i ∧ kw.val = 0 := by
      intro w iw i kw jw j hT hF
      by_contra hnot
      have hAle : bmmLe (pairAB (r := r) (q := q) iw kw jw).1
          (yOrInput (r := r) (p' := p') (q := q) i j).1 := by
        intro i' k' h1; simp only [pairAB, decide_eq_true_eq] at h1
        obtain ⟨rfl, rfl⟩ := h1; simp only [yOrInput, hnot, ↓reduceIte]
      have hBle : bmmLe (pairAB (r := r) (q := q) iw kw jw).2
          (yOrInput (r := r) (p' := p') (q := q) i j).2 := fun _ _ _ => rfl
      have hM := evalMonoGate_mono Cmin.gates hAle hBle w hT
      rw [hF] at hM; cases hM
    have hpair_xOr : ∀ (w : ℕ) (iw i : Fin r) (kw : Fin (p' + 2)) (jw j : Fin q),
        evalMonoGate Cmin.gates (pairAB (r := r) (q := q) iw kw jw).1
          (pairAB (r := r) (q := q) iw kw jw).2 w = true →
        evalMonoGate Cmin.gates (xOrInput (r := r) (p' := p') (q := q) i j).1
          (xOrInput (r := r) (p' := p') (q := q) i j).2 w = false →
        jw = j ∧ kw.val ≠ 0 := by
      intro w iw i kw jw j hT hF
      by_contra hnot
      have hAle : bmmLe (pairAB (r := r) (q := q) iw kw jw).1
          (xOrInput (r := r) (p' := p') (q := q) i j).1 := fun _ _ _ => rfl
      have hBle : bmmLe (pairAB (r := r) (q := q) iw kw jw).2
          (xOrInput (r := r) (p' := p') (q := q) i j).2 := by
        intro k' j' h1; simp only [pairAB, decide_eq_true_eq] at h1
        obtain ⟨rfl, rfl⟩ := h1; simp only [xOrInput, hnot, ↓reduceIte]
      have hM := evalMonoGate_mono Cmin.gates hAle hBle w hT
      rw [hF] at hM; cases hM
    have oStar_inj : Function.Injective (fun pr : Fin r × Fin q => oStar pr.1 pr.2) := by
      rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
      dsimp only at heq
      obtain ⟨u, v, hgate1, hu, hv, hdir1⟩ := oStar_or i₁ j₁
      obtain ⟨u', v', hgate2, _, _, hdir2⟩ := oStar_or i₂ j₂
      rw [← heq] at hgate2; rw [hgate1] at hgate2; cases hgate2
      obtain ⟨⟨iu, ku, ju, hTu⟩, ⟨iv, kv, jv, hTv⟩⟩ :=
        min_or_child_true_on_pair Cmin hmin_comp hmin_opt (oStar_spec i₁ j₁).1 hgate1 hu hv
      rcases hdir1 with ⟨hyu1, hxv1⟩ | ⟨hxu1, hyv1⟩ <;>
        rcases hdir2 with ⟨hyu2, hxv2⟩ | ⟨hxu2, hyv2⟩
      · have h1 := hpair_yOr u iu i₁ ku ju j₁ hTu hyu1
        have h2 := hpair_yOr u iu i₂ ku ju j₂ hTu hyu2
        have h3 := hpair_xOr v iv i₁ kv jv j₁ hTv hxv1
        have h4 := hpair_xOr v iv i₂ kv jv j₂ hTv hxv2
        exact Prod.ext (h1.1.symm.trans h2.1) (h3.1.symm.trans h4.1)
      · exact absurd (hpair_yOr u iu i₁ ku ju j₁ hTu hyu1).2 (hpair_xOr u iu i₂ ku ju j₂ hTu hxu2).2
      · exact absurd (hpair_yOr u iu i₂ ku ju j₂ hTu hyu2).2 (hpair_xOr u iu i₁ ku ju j₁ hTu hxu1).2
      · have h1 := hpair_xOr u iu i₁ ku ju j₁ hTu hxu1
        have h2 := hpair_xOr u iu i₂ ku ju j₂ hTu hxu2
        have h3 := hpair_yOr v iv i₁ kv jv j₁ hTv hyv1
        have h4 := hpair_yOr v iv i₂ kv jv j₂ hTv hyv2
        exact Prod.ext (h3.1.symm.trans h4.1) (h1.1.symm.trans h2.1)
    let mapA : Fin r → Fin (p' + 2) → MonoGate r (p' + 1) q := fun i k =>
      Fin.cases (.const false) (fun k' => .inputA i k') k
    let mapB : Fin (p' + 2) → Fin q → MonoGate r (p' + 1) q := fun k j =>
      Fin.cases (.const false) (fun k' => .inputB k' j) k
    let skip : ℕ → Option ℕ := fun t =>
      if h : ∃ pr : Fin r × Fin q, oStar pr.1 pr.2 = t then
        let pr := Classical.choose h
        match Cmin.gates[t]? with
        | some (.or u v) =>
          if evalMonoGate Cmin.gates (yOrInput (r := r) (p' := p') (q := q) pr.1 pr.2).1
              (yOrInput (r := r) (p' := p') (q := q) pr.1 pr.2).2 u == false then some v else some u
        | _ => none
      else none
    have hskip_at : ∀ (i : Fin r) (j : Fin q),
        ∃ u v, Cmin.gates[oStar i j]? = some (.or u v) ∧ u < oStar i j ∧ v < oStar i j ∧
          (skip (oStar i j) = some v ∧
            evalMonoGate Cmin.gates (yOrInput (r := r) (p' := p') (q := q) i j).1
              (yOrInput (r := r) (p' := p') (q := q) i j).2 u = false ∨
           skip (oStar i j) = some u ∧
            evalMonoGate Cmin.gates (yOrInput (r := r) (p' := p') (q := q) i j).1
              (yOrInput (r := r) (p' := p') (q := q) i j).2 v = false) := by
      intro i j
      obtain ⟨u, v, hgate, hu, hv, hdir⟩ := oStar_or i j
      have hex : ∃ pr : Fin r × Fin q, oStar pr.1 pr.2 = oStar i j := ⟨(i, j), rfl⟩
      have hch : Classical.choose hex = (i, j) := oStar_inj (Classical.choose_spec hex)
      refine ⟨u, v, hgate, hu, hv, ?_⟩
      simp only [skip, hex, ↓reduceDIte, hch, hgate]
      rcases hdir with ⟨hyu, _⟩ | ⟨_, hyv⟩
      · left; simp [hyu]
      · by_cases hyu : evalMonoGate Cmin.gates (yOrInput (r := r) (p' := p') (q := q) i j).1
            (yOrInput (r := r) (p' := p') (q := q) i j).2 u = false
        · left; simp [hyu]
        · right; simp [hyu, hyv]
    have hskip_lt : ∀ t w, skip t = some w → w < t := by
      intro t w h
      by_cases hex : ∃ pr : Fin r × Fin q, oStar pr.1 pr.2 = t
      · obtain ⟨⟨i₀, j₀⟩, rfl⟩ := hex
        obtain ⟨u, v, _, hu, hv, hor⟩ := hskip_at i₀ j₀
        rcases hor with ⟨hs, _⟩ | ⟨hs, _⟩ <;> (rw [hs] at h; cases h; assumption)
      · simp only [skip, hex, ↓reduceDIte] at h; cases h
    set st := runElim Cmin.gates skip mapA mapB Cmin.gates.length
    have hspec := runElim_spec Cmin.gates skip mapA mapB hskip_lt
      (fun i k => by refine Fin.cases ?_ (fun _ => ?_) k <;> simp [mapA])
      (fun k j => by refine Fin.cases ?_ (fun _ => ?_) k <;> simp [mapB])
      Cmin.gates.length (le_refl _)
    obtain ⟨hlt, hev, _, hor⟩ := hspec
    let Csub : MonoCirc r (p' + 1) q :=
      { gates := st.gates
        out := fun i j => st.remap (Cmin.out i j)
        out_lt := fun i j => hlt (Cmin.out i j) (Cmin.out_lt i j) }
    have hCsub_comp : Csub.ComputesBmm := by
      intro A' B' i j
      let A : BoolRect r (p' + 2) := fun i' k => Fin.cases false (fun k' => A' i' k') k
      let B : BoolRect (p' + 2) q := fun k j' => Fin.cases false (fun k' => B' k' j') k
      have hA_eq : ∀ i' k, evalMonoGate [mapA i' k] A' B' 0 = A i' k := fun i' k => by
        refine Fin.cases ?_ (fun k' => ?_) k <;> (rw [evalMonoGate]; rfl)
      have hB_eq : ∀ k j', evalMonoGate [mapB k j'] A' B' 0 = B k j' := fun k j' => by
        refine Fin.cases ?_ (fun k' => ?_) k <;> (rw [evalMonoGate]; rfl)
      have hsk_ev : ∀ s w, s < Cmin.gates.length → skip s = some w →
          evalMonoGate Cmin.gates A B s = evalMonoGate Cmin.gates A B w := by
        intro s w _ hs
        have hex : ∃ pr : Fin r × Fin q, oStar pr.1 pr.2 = s := by
          by_contra hno; simp only [skip, hno, ↓reduceDIte] at hs; cases hs
        obtain ⟨⟨i₀, j₀⟩, rfl⟩ := hex
        obtain ⟨u, v, hgate, hu, hv, hdir⟩ := hskip_at i₀ j₀
        have hAle : bmmLe A (yOrInput (r := r) (p' := p') (q := q) i₀ j₀).1 := by
          intro i' k' h1
          simp only [yOrInput]
          split_ifs with h0
          · have hk0 : k' = k0 := Fin.ext h0.2
            subst hk0; simp [A, k0] at h1
          · rfl
        have hBle : bmmLe B (yOrInput (r := r) (p' := p') (q := q) i₀ j₀).2 := fun _ _ _ => rfl
        have hfalse_of : ∀ z, evalMonoGate Cmin.gates (yOrInput (r := r) (p' := p') (q := q) i₀ j₀).1
            (yOrInput (r := r) (p' := p') (q := q) i₀ j₀).2 z = false →
            evalMonoGate Cmin.gates A B z = false := by
          intro z hz
          cases hc : evalMonoGate Cmin.gates A B z with
          | false => rfl
          | true =>
            have hm := evalMonoGate_mono Cmin.gates hAle hBle z hc
            rw [hz] at hm; cases hm
        rw [evalMonoGate, hgate]
        simp only [hu, hv, dite_true]
        rcases hdir with ⟨hs', hyu⟩ | ⟨hs', hyv⟩
        · rw [hs'] at hs; cases hs; rw [hfalse_of u hyu]; rfl
        · rw [hs'] at hs; cases hs; rw [hfalse_of v hyv, Bool.or_false]
      have hres := hev A' B' A B hA_eq hB_eq hsk_ev (Cmin.out i j) (Cmin.out_lt i j)
      rw [hres, hmin_comp A B i j]
      apply Bool.eq_iff_iff.mpr
      rw [bmmMul_iff, bmmMul_iff]
      constructor
      · rintro ⟨k, hAk, hBk⟩
        refine Fin.cases ?_ (fun k' => ?_) k hAk hBk
        · intro hF _; cases hF
        · intro hA' hB'; exact ⟨k', hA', hB'⟩
      · rintro ⟨k', hA', hB'⟩
        exact ⟨k'.succ, hA', hB'⟩
    let S : Finset ℕ := (Finset.univ : Finset (Fin r × Fin q)).image (fun pr => oStar pr.1 pr.2)
    have hS_card : S.card = r * q := by
      rw [Finset.card_image_of_injective _ oStar_inj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
    rw [List.take_length] at hor
    have hih := ih (Nat.succ_pos p') Csub hCsub_comp
    have hsub_or : Csub.orCount + r * q ≤ Cmin.orCount := by
      dsimp only [MonoCirc.orCount, Csub]
      refine le_trans (Nat.add_le_add_left ?_ _) hor
      rw [← hS_card]
      refine Finset.card_le_card fun t ht => ?_
      obtain ⟨⟨i₀, j₀⟩, _, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨u, v, hgate, _, _, hdir⟩ := hskip_at i₀ j₀
      have hisSome : (skip (oStar i₀ j₀)).isSome = true := by
        rcases hdir with ⟨hs, _⟩ | ⟨hs, _⟩ <;> simp [hs]
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨(oStar_spec i₀ j₀).1, by simp only [hisSome, hgate, Bool.and_self]⟩
    have hmul : r * q * (p' + 1) = r * q * p' + r * q := by ring
    omega

/-- **Square Monotone `AND`-Gate Lower Bound:** Every monotone Boolean circuit computing `n × n`
Boolean matrix multiplication requires at least `n ^ 3` `AND` gates. -/
theorem fm71_monotone_bmm_requires_n_cubed_and (n : ℕ) (C : MonoCirc n n n) (h : C.ComputesBmm) :
    n ^ 3 ≤ C.andCount := by
  have h1 := fm71_monotone_bmm_rect_and_lb n n n C h
  have hpow : n ^ 3 = n * n * n := by ring
  omega

/-- **Square Monotone `OR`-Gate Lower Bound:** For `n ≥ 1`, every monotone Boolean circuit
computing `n × n` Boolean matrix multiplication requires at least `n ^ 2 * (n - 1)` `OR` gates. -/
theorem fm71_monotone_bmm_requires_n_sq_pred_or (n : ℕ) (hn : 1 ≤ n) (C : MonoCirc n n n)
    (h : C.ComputesBmm) :
    n ^ 2 * (n - 1) ≤ C.orCount := by
  have h1 := fm71_monotone_bmm_rect_or_lb n n n hn C h
  have hpow : n ^ 2 = n * n := by ring
  rw [hpow]; exact h1

/-- **Flagship Theorem 2 (`fm71_monotone_bmm_cubic_lb`):**
Exact unconditional monotone circuit complexity of `n × n` Boolean matrix multiplication
(Paterson 1975 / Mehlhorn–Galil 1976):
1. Every monotone `BMM_n` circuit requires `≥ n ^ 3` `AND` gates and (for `n ≥ 1`)
   `≥ n ^ 2 * (n - 1)` `OR` gates (`≥ 2 * n ^ 3 - n ^ 2` binary gates in total).
2. Both lower bounds are attained simultaneously with equality by `schoolbookMonoCirc n n n`. -/
theorem fm71_monotone_bmm_cubic_lb (n : ℕ) :
    (∀ C : MonoCirc n n n, C.ComputesBmm →
      n ^ 3 ≤ C.andCount ∧ (1 ≤ n → n ^ 2 * (n - 1) ≤ C.orCount)) ∧
    ((schoolbookMonoCirc n n n).ComputesBmm ∧
      (schoolbookMonoCirc n n n).andCount = n ^ 3 ∧
      (1 ≤ n → (schoolbookMonoCirc n n n).orCount = n ^ 2 * (n - 1))) := by
  refine ⟨fun C hC => ⟨fm71_monotone_bmm_requires_n_cubed_and n C hC,
    fun hn => fm71_monotone_bmm_requires_n_sq_pred_or n hn C hC⟩, ?_⟩
  obtain ⟨hcomp, hand, hor⟩ := schoolbookMonoCirc_spec n n n
  refine ⟨hcomp, ?_, ?_⟩
  · rw [hand]; ring
  · intro hn; rw [hor hn]; ring

/-- **Monotone vs. Non-Monotone Separation (`fm71_monotone_vs_nonmonotone_separation`):**
Any subcubic non-monotone `BMM` circuit family of size `(C n).gates.length ≤ K * n ^ p` with
`p < 3` (or rational exponent `p / q < 3`, phrased in `ℕ` as `(C n).gates.length ^ q ≤ K * n ^ p`
with `p < 3 * q`) strictly beats every monotone `BMM_n` circuit for all sufficiently large `n`. -/
theorem fm71_monotone_vs_nonmonotone_separation {p q K : ℕ} (_hq : 1 ≤ q) (hsub : p < 3 * q)
    (bmmC : ∀ n : ℕ, BmmCirc n)
    (hsize : ∀ n : ℕ, 1 ≤ n → (bmmC n).gates.length ^ q ≤ K * n ^ p) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ M : MonoCirc n n n, M.ComputesBmm →
      (bmmC n).gates.length < M.andCount := by
  refine ⟨K + 2, fun n hn M hM => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hlb : n ^ 3 ≤ M.andCount := fm71_monotone_bmm_requires_n_cubed_and n M hM
  have hub := hsize n hn1
  have hstrict : K * n ^ p < (n ^ 3) ^ q := by
    rw [← pow_mul]
    have hp1 : p + 1 ≤ 3 * q := hsub
    have hpow : n ^ (p + 1) ≤ n ^ (3 * q) := Nat.pow_le_pow_right hn1 hp1
    have hKn : K < n := by omega
    have hnp_pos : 0 < n ^ p := Nat.pow_pos hn1
    calc K * n ^ p < n * n ^ p := Nat.mul_lt_mul_of_pos_right hKn hnp_pos
      _ = n ^ (p + 1) := by rw [pow_succ, Nat.mul_comm]
      _ ≤ n ^ (3 * q) := hpow
  have hlt_pow : (bmmC n).gates.length ^ q < M.andCount ^ q :=
    lt_of_le_of_lt hub (lt_of_lt_of_le hstrict (Nat.pow_le_pow_left hlb q))
  by_contra hge
  push Not at hge
  exact absurd (Nat.pow_le_pow_left hge q) (not_le_of_gt hlt_pow)

/-! ## Section 4: Sharpness & Kernel-Verified Concrete Witnesses (Flagship Theorem 3) -/

/-- Concrete `4`-vertex directed cycle `C_4` (`0 → 1 → 2 → 3 → 0`). -/
def cycle4Mat : BoolMat 4 :=
  fun i j => decide ((i.val + 1) % 4 = j.val)

/-- Concrete `4`-vertex directed path `P_4` (`0 → 1 → 2 → 3`). -/
def path4Mat : BoolMat 4 :=
  fun i j => decide (i.val + 1 = j.val)

/-- Concrete `2 × 2` Boolean matrix `A₂ = [[1, 0], [1, 1]]`. -/
def witnessA2 : BoolMat 2 :=
  fun i j => decide (i.val = 1 ∨ j.val = 0)

/-- Concrete `2 × 2` Boolean matrix `B₂ = [[0, 1], [1, 0]]`. -/
def witnessB2 : BoolMat 2 :=
  fun i j => decide (i.val ≠ j.val)

/-- Kernel-verified `decide` witness: `fm71StarRec 2` on `C_4` returns the all-`true` matrix. -/
theorem fm71StarRec_cycle4_witness :
    fm71StarRec 2 cycle4Mat = fun _ _ => true := by
  funext i j; revert i j; decide

/-- Kernel-verified `decide` witness: `fm71StarRec 2` on `P_4` returns the upper-triangular matrix
`i ≤ j`. -/
theorem fm71StarRec_path4_witness :
    fm71StarRec 2 path4Mat = fun i j => decide (i.val ≤ j.val) := by
  funext i j; revert i j; decide

/-- Kernel-verified `decide` witness: the `3n × 3n` transitive-closure reduction recovers
`witnessA2 ⊗ witnessB2 = [[0, 1], [1, 1]]`. -/
theorem fm71_bmm_to_tc_2x2_witness :
    block3x3_13 (bmmStar (fm71BmmToTcMat witnessA2 witnessB2)) = bmmMul witnessA2 witnessB2 ∧
    bmmMul witnessA2 witnessB2 = fun i j => decide (i.val = 1 ∨ j.val = 1) := by
  constructor
  · exact fm71_bmm_reduces_to_tc witnessA2 witnessB2
  · funext i j; revert i j; decide

/-- **Flagship Theorem 3 (`fm71_sharpness_and_concrete_witnesses`):**
Bundles the exact squaring and symmetric-squaring sharpness reductions (`2n × 2n` and `3n × 3n`)
together with purely kernel-checked (`decide`) witnesses on `C_4`, `P_4`, and
concrete `2 × 2` Boolean matrix multiplication. -/
theorem fm71_sharpness_and_concrete_witnesses :
    (∀ {n : ℕ} (A B : BoolMat n),
      topLeft (bmmPow (fm71BmmToSquareMat A B) 2) = bmmMul A B) ∧
    (∀ {n : ℕ} (A B : BoolMat n),
      bmmTranspose (fm71SymMat A B) = fm71SymMat A B ∧
      block3x3_23 (bmmPow (fm71SymMat A B) 2) = bmmMul A B) ∧
    (fm71StarRec 2 cycle4Mat = fun _ _ => true) ∧
    (fm71StarRec 2 path4Mat = fun i j => decide (i.val ≤ j.val)) ∧
    (block3x3_13 (bmmStar (fm71BmmToTcMat witnessA2 witnessB2)) =
      fun i j => decide (i.val = 1 ∨ j.val = 1)) := by
  refine ⟨fun A B => fm71_bmm_reduces_to_square A B,
    fun A B => ⟨fm71SymMat_symmetric A B, fm71_bmm_reduces_to_sym_square A B⟩,
    fm71StarRec_cycle4_witness, fm71StarRec_path4_witness, ?_⟩
  rw [fm71_bmm_to_tc_2x2_witness.1, fm71_bmm_to_tc_2x2_witness.2]

end PNP.FM71
