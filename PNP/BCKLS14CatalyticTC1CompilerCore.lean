/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BCKLS14TransparentRegisterCore
import PNP.BenOrCleveThreeRegisterCore
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Finite.Basic

/-!
# Compiling Formulas and Layered Threshold Circuits into Transparent Programs

This module builds the compilers behind Buhrman, Cleve, Koucký, Loff, and Speelman, *Computing
with a full memory: catalytic space* (*STOC 2014*), on top of the register model of
`PNP.BCKLS14TransparentRegisterCore`.

1. **Formulas with three registers (`compileFormula`, `nc1_to_transparent_prog`).** Every
   algebraic formula `F` of `PNP.BenOrCleveThreeRegisterCore` (constants, variables, addition,
   negation, ordered multiplication) over any ring compiles into a program over three registers
   that cleanly computes `F` into one of them, with length `< 3 · 4 ^ depth F`. Addition is
   concatenation, negation is inversion, and multiplication is the four-call product identity
   `transparent_mul_compress`, in which each subprogram uses the other two registers as
   catalytic scratch.

2. **Threshold indicator polynomials (`thrPoly`).** Over the prime field `ZMod p`, the polynomial
   `∑_{j=k}^{F} (1 - (X - j) ^ (p - 1))` has degree `≤ p - 1` and, by Fermat's little theorem,
   evaluates to `[k ≤ s]` at every `s ≤ F < p` (`thrPoly_eval`).

3. **The powering gadget (`polyProg`, `translates_polyProg`).** Given a program `S` that cleanly
   adds a value `s_g` to a register `a_g` for every gate `g` of a layer at once, the program
   `B₁ ; S ; B₂ ; S⁻¹ ; B₁⁻¹ ; S ; B₂⁻¹ ; S⁻¹` cleanly adds `q_g(s_g)` to the output register of
   every gate, for arbitrary polynomials `q_g` of degree `≤ D` over a commutative ring. Block `B₁`
   copies the powers `a_g ^ i` of the *initial* register contents into auxiliary registers, and
   block `B₂` combines them with powers of the shifted contents through the binomial expansion of
   `((a_g + s_g) - a_g) ^ e`. This is a four-call variant of the Powering Lemma of Buhrman et al.
   (their Lemma 10), restoring every auxiliary register exactly.

4. **Layered threshold circuits (`LayeredTC`, `compileTC`, `compileTC_correct`).** A layered
   circuit with unbounded fan-in threshold gates over literals of the previous layer compiles,
   layer by layer, into a single transparent program over `ZMod p` for any prime `p` exceeding
   every fan-in. The program for layer `ℓ + 1` calls the program for layer `ℓ` (or its inverse)
   exactly eight times, independently of the number of gates, so the length is at most
   `8 ^ d · (n + 16 · d · W · p²)` for depth `d`, width `W`, and `n` inputs
   (`length_compileTC_le`), and every mentioned register lies in a box of
   `(d + 1) · W · (p + 2)` registers (`compileTC_usesOnly`, `card_regBox`). For depth
   `O(log n)` and polynomial width this is a polynomial-length program over polynomially many
   registers, the content of Theorem 13 of Buhrman et al.
-/

namespace PNP.BCKLS14

open PNP.BenOrCleveThreeRegister (AlgFormula)

/-! ### 0. Small list lemmas -/

section ListLemmas

variable {R : Type*} [AddCommMonoid R]

/-- Evaluation of a sum of functions at a point. -/
theorem list_sum_apply {α : Type*} (l : List (α → R)) (a : α) :
    l.sum a = (l.map fun f => f a).sum := by
  induction l with
  | nil => simp
  | cons f l ih => simp [ih]

/-- A sum over `List.range n` with at most one non-zero term. -/
theorem sum_range_eq_single (n i₀ : ℕ) (φ : ℕ → R) (h : ∀ i, i ≠ i₀ → φ i = 0) :
    ((List.range n).map φ).sum = if i₀ < n then φ i₀ else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    by_cases h1 : i₀ < n
    · have h2 : i₀ < n + 1 := by omega
      have h3 : φ n = 0 := h n (by omega)
      simp [h1, h2, h3]
    · by_cases h2 : i₀ = n
      · subst h2
        simp
      · have h3 : ¬ i₀ < n + 1 := by omega
        simp [h1, h3, h n (Ne.symm h2)]

/-- Sum of a pointwise difference. -/
theorem list_sum_map_sub {R : Type*} [AddCommGroup R] {α : Type*} (l : List α) (f g : α → R) :
    (l.map fun a => f a - g a).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; abel

/-- Sum of a pointwise sum. -/
theorem list_sum_map_add {α : Type*} (l : List α) (f g : α → R) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; abel

/-- Sum over a `flatMap`. -/
theorem list_sum_flatMap {α β : Type*} (l : List α) (f : α → List β) (h : β → R) :
    ((l.flatMap f).map h).sum = (l.map fun a => ((f a).map h).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

/-- A list sum over `List.range n` is the corresponding finset sum. -/
theorem list_range_sum_eq (n : ℕ) (f : ℕ → R) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

end ListLemmas

/-! ### 1. Formulas with three registers -/

section Formula

variable {R : Type*} {ι : Type*} {ρ : Type*}

/-- Compile a formula into a program computing it into register `t`, using `u` and `v` as
catalytic scratch registers. -/
def compileFormula [Ring R] : AlgFormula R ι → (t u v : ρ) → t ≠ u → t ≠ v → u ≠ v → Prog R ι ρ
  | .const c, t, _, _, _, _, _ => [Instr.addConst t c]
  | .var k, t, _, _, _, _, _ => [Instr.addInput t k 1]
  | .add F G, t, u, v, htu, htv, huv =>
      compileFormula F t u v htu htv huv ++ compileFormula G t u v htu htv huv
  | .neg F, t, u, v, htu, htv, huv => Prog.inv (compileFormula F t u v htu htv huv)
  | .mul F G, t, u, v, htu, htv, huv =>
      compress (compileFormula F u t v (Ne.symm htu) huv htv)
        (compileFormula G v t u (Ne.symm htv) (Ne.symm huv) htu) t u v htu htv 1

/-- Rewriting the computed function of a single-target computation. -/
theorem ComputesInto.of_eq [DecidableEq ρ] [Ring R] {P : Prog R ι ρ} {t : ρ}
    {f g : (ι → R) → R} (hP : ComputesInto P t f) (h : ∀ x, f x = g x) : ComputesInto P t g := by
  have hfg : f = g := funext h
  subst hfg
  exact hP

/-- **Correctness of the formula compiler.** The compiled program cleanly computes the formula
into `t`: register `t` gains `F.eval x`, and `u`, `v`, and every other register are restored. -/
theorem compileFormula_computes [DecidableEq ρ] [Ring R] (F : AlgFormula R ι) (t u v : ρ)
    (htu : t ≠ u) (htv : t ≠ v) (huv : u ≠ v) :
    ComputesInto (compileFormula F t u v htu htv huv) t fun x => F.eval x := by
  induction F generalizing t u v with
  | const c => exact computesInto_addConst t c
  | var k => exact (computesInto_addInput t k 1).of_eq (fun x => by simp [AlgFormula.eval])
  | add F G ihF ihG => exact (ihF t u v htu htv huv).append (ihG t u v htu htv huv)
  | neg F ihF => exact (ihF t u v htu htv huv).inv
  | mul F G ihF ihG =>
    exact (transparent_mul_compress htu htv huv 1 (ihF u t v (Ne.symm htu) huv htv)
      (ihG v t u (Ne.symm htv) (Ne.symm huv) htu)).of_eq (fun x => by simp [AlgFormula.eval])

/-- **Length of the formula compiler:** `|P| + 2 ≤ 3 · 4 ^ depth F`. -/
theorem length_compileFormula_add_two_le [Ring R] (F : AlgFormula R ι) (t u v : ρ)
    (htu : t ≠ u) (htv : t ≠ v) (huv : u ≠ v) :
    (compileFormula F t u v htu htv huv).length + 2 ≤ 3 * 4 ^ F.depth := by
  induction F generalizing t u v with
  | const c => simp [compileFormula, AlgFormula.depth]
  | var k => simp [compileFormula, AlgFormula.depth]
  | add F G ihF ihG =>
    have h1 := ihF t u v htu htv huv
    have h2 := ihG t u v htu htv huv
    have h3 : 4 ^ F.depth ≤ 4 ^ max F.depth G.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have h4 : 4 ^ G.depth ≤ 4 ^ max F.depth G.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    simp only [compileFormula, List.length_append, AlgFormula.depth, pow_succ]
    generalize 4 ^ F.depth = a at *
    generalize 4 ^ G.depth = b at *
    generalize 4 ^ max F.depth G.depth = m at *
    omega
  | neg F ihF =>
    have h1 := ihF t u v htu htv huv
    simp only [compileFormula, Prog.length_inv, AlgFormula.depth, pow_succ]
    generalize 4 ^ F.depth = a at *
    omega
  | mul F G ihF ihG =>
    have h1 := ihF u t v (Ne.symm htu) huv htv
    have h2 := ihG v t u (Ne.symm htv) (Ne.symm huv) htu
    have h3 : 4 ^ F.depth ≤ 4 ^ max F.depth G.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have h4 : 4 ^ G.depth ≤ 4 ^ max F.depth G.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    simp only [compileFormula, length_compress, AlgFormula.depth, pow_succ]
    generalize 4 ^ F.depth = a at *
    generalize 4 ^ G.depth = b at *
    generalize 4 ^ max F.depth G.depth = m at *
    omega

/-- **Formulas compile into three-register transparent programs.** Every algebraic formula over
an arbitrary ring is cleanly computed into register `0` of a program over `Fin 3` of length
`< 3 · 4 ^ depth F`. For depth `O(log n)` this length is polynomial in `n`. -/
theorem nc1_to_transparent_prog [Ring R] (F : AlgFormula R ι) :
    ∃ P : Prog R ι (Fin 3), ComputesInto P 0 (fun x => F.eval x) ∧
      P.length + 2 ≤ 3 * 4 ^ F.depth :=
  ⟨compileFormula F 0 1 2 (by decide) (by decide) (by decide),
    compileFormula_computes F 0 1 2 _ _ _, length_compileFormula_add_two_le F 0 1 2 _ _ _⟩

/-- Logarithmic depth gives polynomial length: if `depth ≤ K · log₂ n` then
`4 ^ depth ≤ n ^ (2 K)`. -/
theorem four_pow_le_of_le_mul_log {d K n : ℕ} (hn : n ≠ 0) (hd : d ≤ K * Nat.log 2 n) :
    4 ^ d ≤ n ^ (2 * K) := by
  have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn
  calc 4 ^ d ≤ 4 ^ (K * Nat.log 2 n) := Nat.pow_le_pow_right (by norm_num) hd
    _ = (2 ^ Nat.log 2 n) ^ (2 * K) := by
        rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
        ring_nf
    _ ≤ n ^ (2 * K) := Nat.pow_le_pow_left h1 _

end Formula

/-! ### 2. Threshold indicator polynomials -/

section ThresholdPoly

open Polynomial

/-- The threshold indicator polynomial `∑_{j=k}^{F} (1 - (X - j) ^ (p - 1))` over `ZMod p`. -/
noncomputable def thrPoly (p k F : ℕ) : (ZMod p)[X] :=
  ∑ j ∈ Finset.Icc k F, (1 - (X - C (j : ZMod p)) ^ (p - 1))

/-- The threshold polynomial has degree at most `p - 1`. -/
theorem natDegree_thrPoly_le (p k F : ℕ) : (thrPoly p k F).natDegree ≤ p - 1 := by
  refine natDegree_sum_le_of_forall_le _ _ (fun j _ => ?_)
  refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  refine natDegree_pow_le.trans ?_
  have h := natDegree_X_sub_C_le (R := ZMod p) (j : ZMod p)
  calc (p - 1) * (X - C (j : ZMod p)).natDegree ≤ (p - 1) * 1 := Nat.mul_le_mul_left _ h
    _ = p - 1 := by ring

/-- Distinct naturals below `p` stay distinct in `ZMod p`. -/
theorem natCast_sub_ne_zero {p s j : ℕ} (hs : s < p) (hj : j < p) (hsj : s ≠ j) :
    ((s : ZMod p) - (j : ZMod p)) ≠ 0 := by
  rw [sub_ne_zero]
  intro h
  have := (ZMod.natCast_eq_natCast_iff' s j p).1 h
  rw [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hj] at this
  exact hsj this

/-- **Fermat threshold identity.** For a prime `p` and `s ≤ F < p`, the threshold polynomial
evaluates to `1` if `k ≤ s` and to `0` otherwise. -/
theorem thrPoly_eval {p : ℕ} [hp : Fact p.Prime] {k F s : ℕ} (hFp : F < p) (hs : s ≤ F) :
    (thrPoly p k F).eval (s : ZMod p) = if k ≤ s then 1 else 0 := by
  have hp1 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
  have term_zero : ∀ j ∈ Finset.Icc k F, j ≠ s →
      (1 - ((s : ZMod p) - (j : ZMod p)) ^ (p - 1)) = 0 := by
    intro j hj hjs
    have hjF : j ≤ F := (Finset.mem_Icc.1 hj).2
    rw [ZMod.pow_card_sub_one_eq_one (natCast_sub_ne_zero (by omega) (by omega) (Ne.symm hjs)),
      sub_self]
  simp only [thrPoly, eval_finsetSum, eval_sub, eval_one, eval_pow, eval_X, eval_C]
  by_cases hks : k ≤ s
  · rw [Finset.sum_eq_single s (fun j hj hjs => term_zero j hj hjs)
      (fun h => absurd (Finset.mem_Icc.2 ⟨hks, hs⟩) h)]
    simp [hks, zero_pow hp1]
  · rw [Finset.sum_eq_zero (fun j hj => term_zero j hj (by
      have := (Finset.mem_Icc.1 hj).1; omega))]
    simp [hks]

end ThresholdPoly

/-! ### 3. Registers, gates, and layered circuits -/

/-- The role of a register attached to a gate: the output register, the accumulator for the sum
of the gate's literals, or the `i`-th auxiliary power register. -/
inductive Role : Type where
  -- The output register of a gate.
  | out : Role
  -- The accumulator for the sum of the gate's literals.
  | sum : Role
  -- The `i`-th auxiliary power register.
  | pow (i : ℕ) : Role
  deriving DecidableEq

/-- Registers are indexed by `(layer, gate, role)`. -/
abbrev Reg : Type := ℕ × ℕ × Role

/-- A threshold gate over literals of the previous layer: it outputs `1` iff at least
`threshold` of its literals are true. A literal `(c, true)` is the value of gate `c` of the
previous layer and `(c, false)` is its negation. -/
structure ThrGate : Type where
  -- The literals read by the gate.
  children : List (ℕ × Bool)
  -- The threshold.
  threshold : ℕ

/-- The truth value of a literal under the previous-layer values `v`. -/
def litVal (v : ℕ → Bool) (c : ℕ × Bool) : Bool := if c.2 then v c.1 else !(v c.1)

namespace ThrGate

/-- The number of true literals. -/
def count (g : ThrGate) (v : ℕ → Bool) : ℕ := g.children.countP (litVal v)

/-- The output of the gate. -/
def eval (g : ThrGate) (v : ℕ → Bool) : Bool := decide (g.threshold ≤ g.count v)

/-- The fan-in of the gate. -/
def fanin (g : ThrGate) : ℕ := g.children.length

/-- The number of negated literals. -/
def negCount (g : ThrGate) : ℕ := g.children.countP fun c => !c.2

/-- The count of true literals is at most the fan-in. -/
theorem count_le_fanin (g : ThrGate) (v : ℕ → Bool) : g.count v ≤ g.fanin :=
  List.countP_le_length

end ThrGate

/-- The default gate (no literals, threshold `0`), used for out-of-range lookups. -/
def ThrGate.dflt : ThrGate := ⟨[], 0⟩

/-- The `g`-th gate of a layer. -/
def gateAt (layer : List ThrGate) (g : ℕ) : ThrGate := layer.getD g ThrGate.dflt

/-- An in-range gate lookup is a member of the layer. -/
theorem gateAt_mem {layer : List ThrGate} {g : ℕ} (hg : g < layer.length) :
    gateAt layer g ∈ layer := by
  rw [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg, Option.getD_some]
  exact List.getElem_mem hg

/-- Evaluate a layer on the previous-layer values; out-of-range gates read `false`. -/
def layerEval (layer : List ThrGate) (v : ℕ → Bool) : ℕ → Bool :=
  fun g => if g < layer.length then (gateAt layer g).eval v else false

/-- A layered threshold circuit: `inputs` input bits followed by a list of layers. -/
structure LayeredTC : Type where
  -- The number of input bits.
  inputs : ℕ
  -- The layers, from the first layer above the inputs to the output layer.
  layers : List (List ThrGate)

/-- The input layer: bit `i` for `i < n`, and `false` beyond. -/
def inputVals (n : ℕ) (b : ℕ → Bool) : ℕ → Bool := fun i => decide (i < n) && b i

/-- Evaluate a list of layers on initial values `v`. -/
def evalLayers (v : ℕ → Bool) (layers : List (List ThrGate)) : ℕ → Bool :=
  layers.foldl (fun w layer => layerEval layer w) v

namespace LayeredTC

/-- The values of the output layer on input `b`. -/
def eval (C : LayeredTC) (b : ℕ → Bool) : ℕ → Bool := evalLayers (inputVals C.inputs b) C.layers

/-- The depth: the number of layers. -/
def depth (C : LayeredTC) : ℕ := C.layers.length

/-- The size: the total number of gates. -/
def size (C : LayeredTC) : ℕ := (C.layers.map List.length).sum

/-- Every gate has fan-in below `p`. -/
def FaninLT (C : LayeredTC) (p : ℕ) : Prop := ∀ layer ∈ C.layers, ∀ g ∈ layer, g.fanin < p

/-- Width bound `W`: at most `W` inputs, at most `W` gates per layer, and every literal refers to
an index below `W`. -/
def WidthLE (C : LayeredTC) (W : ℕ) : Prop :=
  C.inputs ≤ W ∧ ∀ layer ∈ C.layers, layer.length ≤ W ∧ ∀ g ∈ layer, ∀ c ∈ g.children, c.1 < W

end LayeredTC

/-! ### 4. Vectors and gate blocks -/

section Vectors

variable {R : Type*} [Ring R]

/-- The encoding of a bit in a ring. -/
def encB (b : Bool) : R := if b then 1 else 0

/-- The vector with value `v g` at the output register of gate `g` of layer `L`. -/
def outVec (L : ℕ) (v : ℕ → R) : Reg → R :=
  fun r => if r.1 = L ∧ r.2.2 = Role.out then v r.2.1 else 0

/-- The vector with value `v g` at the accumulator register of gate `g` of layer `L`. -/
def sumVec (L : ℕ) (v : ℕ → R) : Reg → R :=
  fun r => if r.1 = L ∧ r.2.2 = Role.sum then v r.2.1 else 0

/-- The block delta of a mapped block. -/
theorem blockDelta_map {α ι : Type*} (l : List α) (f : α → Instr R ι Reg) (x : ι → R)
    (σ : Reg → R) :
    blockDelta (l.map f) x σ = (l.map fun a => (f a).delta x σ).sum := by
  simp [blockDelta, Function.comp_def]

/-- The block delta of a gate-indexed block is the sum of the per-gate deltas. -/
theorem blockDelta_flatMap {α ι : Type*} (l : List α) (blk : α → Prog R ι Reg) (x : ι → R)
    (σ : Reg → R) :
    blockDelta (l.flatMap blk) x σ = (l.map fun a => blockDelta (blk a) x σ).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

/-- A block all of whose instructions write one register acts on that register only. -/
theorem blockDelta_of_target_eq {ι : Type*} (B : Prog R ι Reg) (x : ι → R) (σ : Reg → R)
    {t : Reg} (h : ∀ I ∈ B, I.target = t) :
    blockDelta B x σ = Pi.single t ((B.map fun I => I.val x σ).sum) := by
  induction B with
  | nil => simp
  | cons I B ih =>
    rw [blockDelta_cons, ih (fun J hJ => h J (by simp [hJ])), Instr.delta, h I (by simp)]
    simp [Pi.single_add]

/-- **Gate blocks.** If the block of gate `g` writes only register `(L, g, role)`, the whole
layer block adds, at `(L, g, role)` for `g < n`, the sum of the increments of gate `g`. -/
theorem blockDelta_gateBlock {ι : Type*} (L n : ℕ) (role : Role) (blk : ℕ → Prog R ι Reg)
    (hblk : ∀ g, ∀ I ∈ blk g, I.target = (L, g, role)) (x : ι → R) (σ : Reg → R) :
    blockDelta ((List.range n).flatMap blk) x σ =
      fun r => if r.1 = L ∧ r.2.2 = role ∧ r.2.1 < n then
        ((blk r.2.1).map fun I => I.val x σ).sum else 0 := by
  funext r
  obtain ⟨L', g', role'⟩ := r
  rw [blockDelta_flatMap, list_sum_apply, List.map_map]
  rw [sum_range_eq_single n g' _ (fun g hg => by
    simp [blockDelta_of_target_eq _ x σ (hblk g), Ne.symm hg])]
  simp only [Function.comp_apply, blockDelta_of_target_eq _ x σ (hblk g'), Pi.single_apply,
    Prod.mk.injEq]
  by_cases h1 : L' = L <;> by_cases h2 : role' = role <;> by_cases h3 : g' < n <;> simp [h1, h2, h3]

end Vectors

/-! ### 5. The powering gadget -/

section Powering

variable {R : Type*} [CommRing R] {ι : Type*}

/-- The index pairs `(e, m)` with `m ≤ e ≤ D`. -/
def pairs (D : ℕ) : List (ℕ × ℕ) :=
  (List.range (D + 1)).flatMap fun e => (List.range (e + 1)).map fun m => (e, m)

/-- Block `B₁`: copy `a_g ^ i` into the power registers, for `i ≤ D` and gates `g < n`. -/
def powBlock (L D n : ℕ) : Prog R ι Reg :=
  (List.range n).flatMap fun g => (List.range (D + 1)).map fun i =>
    Instr.addPowMul (L, g, Role.pow i) (L, g, Role.sum) (L, g, Role.sum) (by simp) (by simp) 0 i 1

/-- The coefficient used by block `B₂` for the pair `(e, m)`. -/
def polyCoef (coeff : ℕ → ℕ → R) (g : ℕ) (em : ℕ × ℕ) : R :=
  coeff g em.1 * (em.1.choose em.2 : R) * (-1) ^ (em.1 - em.2)

/-- Block `B₂`: add `∑_{e, m} q_{g,e} · C(e, m) · (-1)^(e-m) · pow_{e-m} · a_g ^ m` to the
output register of every gate `g < n`. -/
def polyBlock (L D n : ℕ) (coeff : ℕ → ℕ → R) : Prog R ι Reg :=
  (List.range n).flatMap fun g => (pairs D).map fun em =>
    Instr.addPowMul (L, g, Role.out) (L, g, Role.pow (em.1 - em.2)) (L, g, Role.sum) (by simp)
      (by simp) 1 em.2 (polyCoef coeff g em)

/-- The powering gadget `B₁ ; S ; B₂ ; S⁻¹ ; B₁⁻¹ ; S ; B₂⁻¹ ; S⁻¹`. -/
def polyProg (L D n : ℕ) (coeff : ℕ → ℕ → R) (S : Prog R ι Reg) : Prog R ι Reg :=
  powBlock L D n ++ S ++ polyBlock L D n coeff ++ Prog.inv S ++ Prog.inv (powBlock L D n) ++ S ++
    Prog.inv (polyBlock L D n coeff) ++ Prog.inv S

/-- Membership in the power block. -/
theorem mem_powBlock {L D n : ℕ} {I : Instr R ι Reg} (hI : I ∈ (powBlock L D n : Prog R ι Reg)) :
    ∃ g < n, ∃ i < D + 1, I = Instr.addPowMul (L, g, Role.pow i) (L, g, Role.sum) (L, g, Role.sum)
      (by simp) (by simp) 0 i 1 := by
  simp only [powBlock, List.mem_flatMap, List.mem_range, List.mem_map] at hI
  obtain ⟨g, hg, i, hi, rfl⟩ := hI
  exact ⟨g, hg, i, hi, rfl⟩

/-- Membership in the polynomial block. -/
theorem mem_polyBlock {L D n : ℕ} {coeff : ℕ → ℕ → R} {I : Instr R ι Reg}
    (hI : I ∈ (polyBlock L D n coeff : Prog R ι Reg)) :
    ∃ g < n, ∃ em ∈ pairs D, I = Instr.addPowMul (L, g, Role.out) (L, g, Role.pow (em.1 - em.2))
      (L, g, Role.sum) (by simp) (by simp) 1 em.2 (polyCoef coeff g em) := by
  simp only [polyBlock, List.mem_flatMap, List.mem_range, List.mem_map] at hI
  obtain ⟨g, hg, em, hem, rfl⟩ := hI
  exact ⟨g, hg, em, hem, rfl⟩

/-- Membership in `pairs D`. -/
theorem mem_pairs {D : ℕ} {em : ℕ × ℕ} : em ∈ pairs D ↔ em.2 ≤ em.1 ∧ em.1 ≤ D := by
  obtain ⟨e, m⟩ := em
  simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨e', he', m', hm', rfl, rfl⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨e, by omega, m, by omega, rfl, rfl⟩

/-- The power block is flat. -/
theorem flat_powBlock (L D n : ℕ) : Flat (powBlock L D n : Prog R ι Reg) := by
  intro I hI J hJ
  obtain ⟨g, -, i, -, rfl⟩ := mem_powBlock hI
  obtain ⟨g', -, i', -, rfl⟩ := mem_powBlock hJ
  simp [Instr.Reads, Instr.target]

/-- The polynomial block is flat. -/
theorem flat_polyBlock (L D n : ℕ) (coeff : ℕ → ℕ → R) :
    Flat (polyBlock L D n coeff : Prog R ι Reg) := by
  intro I hI J hJ
  obtain ⟨g, -, em, -, rfl⟩ := mem_polyBlock hI
  obtain ⟨g', -, em', -, rfl⟩ := mem_polyBlock hJ
  simp [Instr.Reads, Instr.target]

/-- The power block reads no output register. -/
theorem powBlock_not_reads_polyBlock (L D n : ℕ) (coeff : ℕ → ℕ → R) :
    ∀ I ∈ (polyBlock L D n coeff : Prog R ι Reg), ∀ J ∈ (powBlock L D n : Prog R ι Reg),
      ¬ J.Reads I.target := by
  intro I hI J hJ
  obtain ⟨g, -, em, -, rfl⟩ := mem_polyBlock hI
  obtain ⟨g', -, i', -, rfl⟩ := mem_powBlock hJ
  simp [Instr.Reads, Instr.target]

/-- The delta of the power block at a power register. -/
theorem blockDelta_powBlock_pow (L D n : ℕ) (x : ι → R) (σ : Reg → R) {g i : ℕ} (hg : g < n)
    (hi : i ≤ D) :
    blockDelta (powBlock L D n : Prog R ι Reg) x σ (L, g, Role.pow i) = σ (L, g, Role.sum) ^ i := by
  rw [powBlock, blockDelta_flatMap, list_sum_apply, List.map_map]
  rw [sum_range_eq_single n g _ (fun g' hg' => by
    refine blockDelta_apply_of_not_target _ x σ (fun I hI hIt => ?_)
    simp only [List.mem_map, List.mem_range] at hI
    obtain ⟨i', -, rfl⟩ := hI
    simp [Instr.target] at hIt
    exact hg' hIt.1)]
  simp only [hg, ite_true, Function.comp_apply, blockDelta_map, list_sum_apply, List.map_map]
  rw [sum_range_eq_single (D + 1) i _ (fun i' hi' => by
    simp [Instr.delta, Instr.target, Ne.symm hi'])]
  simp [Instr.delta, Instr.target, Instr.val, show i < D + 1 by omega]

/-- The delta of the power block vanishes at every non-power register. -/
theorem blockDelta_powBlock_of_not_pow (L D n : ℕ) (x : ι → R) (σ : Reg → R) {r : Reg}
    (hr : ∀ i, r.2.2 ≠ Role.pow i) : blockDelta (powBlock L D n : Prog R ι Reg) x σ r = 0 := by
  refine blockDelta_apply_of_not_target _ x σ (fun I hI hIt => ?_)
  obtain ⟨g, -, i, -, rfl⟩ := mem_powBlock hI
  subst hIt
  exact hr i rfl

/-- The per-gate increment of the polynomial block. -/
def polyVal (D : ℕ) (coeff : ℕ → ℕ → R) (L g : ℕ) (σ : Reg → R) : R :=
  ((pairs D).map fun em =>
    polyCoef coeff g em * σ (L, g, Role.pow (em.1 - em.2)) ^ 1 * σ (L, g, Role.sum) ^ em.2).sum

/-- The delta of the polynomial block. -/
theorem blockDelta_polyBlock (L D n : ℕ) (coeff : ℕ → ℕ → R) (x : ι → R) (σ : Reg → R) :
    blockDelta (polyBlock L D n coeff : Prog R ι Reg) x σ =
      outVec L (fun g => if g < n then polyVal D coeff L g σ else 0) := by
  rw [polyBlock, blockDelta_gateBlock L n Role.out _ (fun g I hI => by
    simp only [List.mem_map] at hI
    obtain ⟨em, -, rfl⟩ := hI
    rfl)]
  funext r
  obtain ⟨L', g', role'⟩ := r
  simp only [outVec, List.map_map]
  by_cases h1 : L' = L <;> by_cases h2 : role' = Role.out <;> by_cases h3 : g' < n <;>
    simp [h1, h2, h3, polyVal, Function.comp_def, Instr.val]

/-- The double sum over `pairs D` as an iterated finset sum. -/
theorem pairs_sum (D : ℕ) (f : ℕ × ℕ → R) :
    ((pairs D).map f).sum = ∑ e ∈ Finset.range (D + 1), ∑ m ∈ Finset.range (e + 1), f (e, m) := by
  rw [pairs, list_sum_flatMap, list_range_sum_eq]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [List.map_map, list_range_sum_eq]
  rfl

/-- The binomial core of the powering gadget: combining the powers of the initial content `v`
with the powers of the shifted content `v + s` recovers `∑_e q_e s^e`. -/
theorem binomial_core (D : ℕ) (q : ℕ → R) (v s : R) :
    ∑ e ∈ Finset.range (D + 1), ∑ m ∈ Finset.range (e + 1),
        q e * (e.choose m : R) * (-1) ^ (e - m) * v ^ (e - m) * (v + s) ^ m =
      ∑ e ∈ Finset.range (D + 1), q e * s ^ e := by
  refine Finset.sum_congr rfl (fun e _ => ?_)
  have h : s = (v + s) + -v := by ring
  conv_rhs => rw [h, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [neg_pow]
  ring

/-- **The powering gadget.** Let `S` cleanly add `s_g` to the accumulator `(L, g, sum)` of every
gate. Then `polyProg L D n coeff S` cleanly adds `∑_{e ≤ D} coeff g e · s_g ^ e` to the output
register `(L, g, out)` of every gate `g < n`, and restores every other register exactly. -/
theorem translates_polyProg (L D n : ℕ) (coeff : ℕ → ℕ → R) {S : Prog R ι Reg} {x : ι → R}
    {sv : ℕ → R} (hS : Translates S x (sumVec L sv)) :
    Translates (polyProg L D n coeff S) x
      (outVec L fun g => if g < n then ∑ e ∈ Finset.range (D + 1), coeff g e * sv g ^ e else 0) := by
  intro τ
  rw [polyProg, exec_double_sandwich (flat_powBlock L D n) (flat_polyBlock L D n coeff)
    (powBlock_not_reads_polyBlock L D n coeff) hS τ, blockDelta_polyBlock, blockDelta_polyBlock]
  funext r
  obtain ⟨L', g', role'⟩ := r
  simp only [Pi.add_apply, Pi.sub_apply, outVec]
  by_cases h1 : L' = L
  swap
  · simp [h1]
  by_cases h2 : role' = Role.out
  swap
  · simp [h1, h2]
  by_cases h3 : g' < n
  swap
  · simp [h1, h2, h3]
  subst h1 h2
  simp only [and_self, ite_true, h3]
  rw [add_sub_assoc, add_right_inj, polyVal, polyVal, ← list_sum_map_sub]
  have key : ∀ em ∈ pairs D,
      polyCoef coeff g' em * (τ + sumVec L' sv + blockDelta (powBlock L' D n) x τ)
          (L', g', Role.pow (em.1 - em.2)) ^ 1 *
          (τ + sumVec L' sv + blockDelta (powBlock L' D n) x τ) (L', g', Role.sum) ^ em.2 -
        polyCoef coeff g' em * (τ + sumVec L' sv) (L', g', Role.pow (em.1 - em.2)) ^ 1 *
          (τ + sumVec L' sv) (L', g', Role.sum) ^ em.2 =
      coeff g' em.1 * (em.1.choose em.2 : R) * (-1) ^ (em.1 - em.2) *
        τ (L', g', Role.sum) ^ (em.1 - em.2) * (τ (L', g', Role.sum) + sv g') ^ em.2 := by
    intro em hem
    have hle := (mem_pairs.1 hem).2
    have hpow := blockDelta_powBlock_pow L' D n x τ h3 (show em.1 - em.2 ≤ D by omega)
    have hsum := blockDelta_powBlock_of_not_pow L' D n x τ (r := (L', g', Role.sum))
      (fun i h => by cases h)
    simp only [Pi.add_apply, hpow, hsum, sumVec, and_true, ite_true, add_zero,
      pow_one, polyCoef]
    simp
    ring
  rw [List.map_congr_left key, pairs_sum]
  exact binomial_core D (coeff g') _ _

end Powering

/-! ### 6. Sum layers and the layer compiler -/

section Layers

variable {R : Type*} [CommRing R]

/-- The weight of a literal: `1` for a positive literal and `-1` for a negated one. -/
def litWeight (c : ℕ × Bool) : R := if c.2 then 1 else -1

/-- The linear block adding `∑_c weight(c) · (L, c, out)` to the accumulator of every gate of the
next layer. -/
def sumBlock (L : ℕ) (layer : List ThrGate) : Prog R ℕ Reg :=
  (List.range layer.length).flatMap fun g => (gateAt layer g).children.map fun c =>
    Instr.addLin (L + 1, g, Role.sum) (L, c.1, Role.out) (by simp) (litWeight c)

/-- The constant block adding the number of negated literals to every accumulator. -/
def negBlock (L : ℕ) (layer : List ThrGate) : Prog R ℕ Reg :=
  (List.range layer.length).flatMap fun g =>
    [Instr.addConst (L + 1, g, Role.sum) ((gateAt layer g).negCount : R)]

/-- The sum program `A⁻¹ ; Q ; A ; Q⁻¹ ; K`, adding to every accumulator the number of true
literals of its gate. -/
def sumProg (L : ℕ) (layer : List ThrGate) (Q : Prog R ℕ Reg) : Prog R ℕ Reg :=
  Prog.inv (sumBlock L layer) ++ Q ++ sumBlock L layer ++ Prog.inv Q ++ negBlock L layer

/-- The sum block is flat. -/
theorem flat_sumBlock (L : ℕ) (layer : List ThrGate) : Flat (sumBlock L layer : Prog R ℕ Reg) := by
  intro I hI J hJ
  simp only [sumBlock, List.mem_flatMap, List.mem_map, List.mem_range] at hI hJ
  obtain ⟨g, -, c, -, rfl⟩ := hI
  obtain ⟨g', -, c', -, rfl⟩ := hJ
  simp [Instr.Reads, Instr.target]

/-- The delta of the sum block. -/
theorem blockDelta_sumBlock (L : ℕ) (layer : List ThrGate) (x : ℕ → R) (σ : Reg → R) :
    blockDelta (sumBlock L layer : Prog R ℕ Reg) x σ =
      sumVec (L + 1) (fun g => if g < layer.length then
        ((gateAt layer g).children.map fun c => litWeight c * σ (L, c.1, Role.out)).sum else 0) := by
  rw [sumBlock, blockDelta_gateBlock (L + 1) layer.length Role.sum _ (fun g I hI => by
    simp only [List.mem_map] at hI
    obtain ⟨c, -, rfl⟩ := hI
    rfl)]
  funext r
  obtain ⟨L', g', role'⟩ := r
  simp only [sumVec, List.map_map]
  by_cases h1 : L' = L + 1 <;> by_cases h2 : role' = Role.sum <;>
    by_cases h3 : g' < layer.length <;> simp [h1, h2, h3, Function.comp_def, Instr.val]

/-- The constant block translates the accumulators by the negated-literal counts. -/
theorem translates_negBlock (L : ℕ) (layer : List ThrGate) (x : ℕ → R) :
    Translates (negBlock L layer : Prog R ℕ Reg) x
      (sumVec (L + 1) fun g => if g < layer.length then ((gateAt layer g).negCount : R) else 0) := by
  intro τ
  have hflat : Flat (negBlock L layer : Prog R ℕ Reg) := by
    intro I hI J hJ
    simp only [negBlock, List.mem_flatMap, List.mem_singleton, List.mem_range] at hJ
    obtain ⟨g, -, rfl⟩ := hJ
    simp [Instr.Reads]
  rw [exec_flat hflat, negBlock, blockDelta_gateBlock (L + 1) layer.length Role.sum _
    (fun g I hI => by
      simp only [List.mem_singleton] at hI
      subst hI
      rfl)]
  congr 1
  funext r
  obtain ⟨L', g', role'⟩ := r
  simp only [sumVec]
  by_cases h1 : L' = L + 1 <;> by_cases h2 : role' = Role.sum <;>
    by_cases h3 : g' < layer.length <;> simp [h1, h2, h3, Instr.val]

/-- **Unbounded sum.** If `Q` cleanly adds `w c` to every output register `(L, c, out)`, then the
sum program cleanly adds `∑_c weight(c) · w c + #negated literals` to the accumulator of every
gate of the next layer. -/
theorem translates_sumProg (L : ℕ) (layer : List ThrGate) {Q : Prog R ℕ Reg} {x : ℕ → R}
    {w : ℕ → R} (hQ : Translates Q x (outVec L w)) :
    Translates (sumProg L layer Q) x (sumVec (L + 1) fun g => if g < layer.length then
      ((gateAt layer g).children.map fun c => litWeight c * w c.1).sum +
        ((gateAt layer g).negCount : R) else 0) := by
  intro τ
  rw [sumProg, exec_append, exec_sandwich (flat_sumBlock L layer) hQ τ,
    translates_negBlock L layer x, blockDelta_sumBlock, blockDelta_sumBlock]
  funext r
  obtain ⟨L', g', role'⟩ := r
  simp only [Pi.add_apply, Pi.sub_apply, sumVec]
  by_cases h1 : L' = L + 1 <;> by_cases h2 : role' = Role.sum <;>
    by_cases h3 : g' < layer.length <;> simp only [h1, h2, h3, and_self, and_true, and_false,
      ite_true, ite_false, sub_zero, add_zero]
  have hsum : ((gateAt layer g').children.map fun c =>
      litWeight c * (τ (L, c.1, Role.out) + outVec L w (L, c.1, Role.out))).sum =
      ((gateAt layer g').children.map fun c => litWeight c * τ (L, c.1, Role.out)).sum +
        ((gateAt layer g').children.map fun c => litWeight c * w c.1).sum := by
    rw [← list_sum_map_add]
    refine congrArg List.sum (List.map_congr_left (fun c _ => ?_))
    simp [outVec]
    ring
  rw [hsum]
  ring

/-- The accumulated value of a gate on Boolean previous-layer values is its count of true
literals. -/
theorem sum_litWeight_eq_count (g : ThrGate) (v : ℕ → Bool) :
    (g.children.map fun c => litWeight c * (encB (v c.1) : R)).sum + (g.negCount : R) =
      (g.count v : R) := by
  unfold ThrGate.negCount ThrGate.count
  induction g.children with
  | nil => simp
  | cons c l ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons]
    push_cast
    rw [← ih]
    obtain ⟨i, s⟩ := c
    cases s <;> cases hv : v i <;> simp [litWeight, encB, litVal, hv] <;> ring

/-- The polynomial coefficients used for a layer of threshold gates over `ZMod p`. -/
noncomputable def layerCoeff (p : ℕ) (layer : List ThrGate) (g e : ℕ) : ZMod p :=
  (thrPoly p (gateAt layer g).threshold (gateAt layer g).fanin).coeff e

/-- The program for the next layer, built from the program `Q` for the current layer. -/
noncomputable def layerProg (p L : ℕ) (layer : List ThrGate) (Q : Prog (ZMod p) ℕ Reg) :
    Prog (ZMod p) ℕ Reg :=
  polyProg (L + 1) (p - 1) layer.length (layerCoeff p layer) (sumProg L layer Q)

/-- **One layer.** If `Q` cleanly adds the encoded values `v` of layer `L` to the output registers
of layer `L`, and every gate of the next layer has fan-in below the prime `p`, then
`layerProg p L layer Q` cleanly adds the encoded values of the next layer to the output registers
of layer `L + 1`. -/
theorem translates_layerProg {p : ℕ} [hp : Fact p.Prime] (L : ℕ) (layer : List ThrGate)
    (hfan : ∀ g ∈ layer, g.fanin < p) {Q : Prog (ZMod p) ℕ Reg} {x : ℕ → ZMod p} {v : ℕ → Bool}
    (hQ : Translates Q x (outVec L fun i => encB (v i))) :
    Translates (layerProg p L layer Q) x (outVec (L + 1) fun g => encB (layerEval layer v g)) := by
  refine (translates_polyProg (L + 1) (p - 1) layer.length (layerCoeff p layer)
    (translates_sumProg L layer hQ)).congr ?_
  congr 1
  funext g
  by_cases hg : g < layer.length
  · simp only [hg, ite_true, layerEval]
    rw [sum_litWeight_eq_count]
    have hgf : (gateAt layer g).fanin < p := hfan _ (gateAt_mem hg)
    have hcnt := (gateAt layer g).count_le_fanin v
    have hdeg : (thrPoly p (gateAt layer g).threshold (gateAt layer g).fanin).natDegree <
        p - 1 + 1 := by
      have := natDegree_thrPoly_le p (gateAt layer g).threshold (gateAt layer g).fanin
      omega
    simp only [layerCoeff]
    rw [← Polynomial.eval_eq_sum_range' hdeg, thrPoly_eval hgf hcnt]
    simp [ThrGate.eval, encB]
  · simp [hg, layerEval, encB]

/-- **Threshold gates, a whole layer at a time.** Restatement of `translates_layerProg` under the
name used for the compilation of unbounded fan-in threshold gates: the gates of `layer` are
computed transparently over `ZMod p` from a program for the previous layer. -/
theorem threshold_gate_to_transparent_prog {p : ℕ} [Fact p.Prime] (L : ℕ) (layer : List ThrGate)
    (hfan : ∀ g ∈ layer, g.fanin < p) {Q : Prog (ZMod p) ℕ Reg} {x : ℕ → ZMod p} {v : ℕ → Bool}
    (hQ : Translates Q x (outVec L fun i => encB (v i))) :
    Translates (layerProg p L layer Q) x (outVec (L + 1) fun g => encB (layerEval layer v g)) :=
  translates_layerProg L layer hfan hQ

/-- Compile a list of layers on top of a program `Q` for layer `L`. -/
noncomputable def compileLayers (p : ℕ) : ℕ → Prog (ZMod p) ℕ Reg → List (List ThrGate) →
    Prog (ZMod p) ℕ Reg
  | _, Q, [] => Q
  | L, Q, layer :: rest => compileLayers p (L + 1) (layerProg p L layer Q) rest

/-- Correctness of the layer-by-layer compiler. -/
theorem translates_compileLayers {p : ℕ} [Fact p.Prime] (layers : List (List ThrGate))
    (hfan : ∀ layer ∈ layers, ∀ g ∈ layer, g.fanin < p) (L : ℕ) {Q : Prog (ZMod p) ℕ Reg}
    {x : ℕ → ZMod p} {v : ℕ → Bool} (hQ : Translates Q x (outVec L fun i => encB (v i))) :
    Translates (compileLayers p L Q layers) x
      (outVec (L + layers.length) fun g => encB (evalLayers v layers g)) := by
  induction layers generalizing L Q v with
  | nil => simpa [compileLayers, evalLayers] using hQ
  | cons layer rest ih =>
    have h1 := translates_layerProg L layer (hfan layer (by simp)) hQ
    have h2 := ih (fun l hl => hfan l (by simp [hl])) (L + 1) h1
    simp only [compileLayers, List.length_cons, evalLayers, List.foldl_cons]
    rw [show L + (rest.length + 1) = L + 1 + rest.length by omega]
    exact h2

/-- The input program: add input `x i` to register `(0, i, out)` for every `i < n`. -/
def inputProg {R : Type*} [Ring R] (n : ℕ) : Prog R ℕ Reg :=
  (List.range n).flatMap fun i => [Instr.addInput (0, i, Role.out) i 1]

/-- The input program cleanly writes the inputs into layer `0`. -/
theorem translates_inputProg {R : Type*} [Ring R] (n : ℕ) (x : ℕ → R) :
    Translates (inputProg n : Prog R ℕ Reg) x (outVec 0 fun i => if i < n then x i else 0) := by
  intro τ
  have hflat : Flat (inputProg n : Prog R ℕ Reg) := by
    intro I hI J hJ
    simp only [inputProg, List.mem_flatMap, List.mem_singleton, List.mem_range] at hJ
    obtain ⟨g, -, rfl⟩ := hJ
    simp [Instr.Reads]
  rw [exec_flat hflat, inputProg, blockDelta_gateBlock 0 n Role.out _ (fun g I hI => by
    simp only [List.mem_singleton] at hI
    subst hI
    rfl)]
  congr 1
  funext r
  obtain ⟨L', g', role'⟩ := r
  simp only [outVec]
  by_cases h1 : L' = 0 <;> by_cases h2 : role' = Role.out <;>
    by_cases h3 : g' < n <;> simp [h1, h2, h3, Instr.val]

/-- Compile a layered threshold circuit over `ZMod p`. -/
noncomputable def compileTC (p : ℕ) (C : LayeredTC) : Prog (ZMod p) ℕ Reg :=
  compileLayers p 0 (inputProg C.inputs) C.layers

/-- **Correctness of the threshold-circuit compiler.** For a prime `p` exceeding every fan-in and
any Boolean input `b`, encoded as `0/1` in `ZMod p`, the compiled program cleanly adds the encoded
output of gate `g` to register `(depth, g, out)` for every `g`, and returns every other register,
whatever its initial content, to that content. -/
theorem compileTC_correct {p : ℕ} [Fact p.Prime] (C : LayeredTC) (hfan : C.FaninLT p)
    (b : ℕ → Bool) :
    Translates (compileTC p C) (fun i => encB (b i))
      (outVec C.depth fun g => encB (C.eval b g)) := by
  have h0 : Translates (inputProg C.inputs : Prog (ZMod p) ℕ Reg) (fun i => encB (b i))
      (outVec 0 fun i => encB (inputVals C.inputs b i)) := by
    refine (translates_inputProg C.inputs _).congr ?_
    congr 1
    funext i
    by_cases hi : i < C.inputs <;> simp [hi, inputVals, encB]
  have h := translates_compileLayers C.layers hfan 0 h0
  simpa [compileTC, LayeredTC.depth, LayeredTC.eval] using h

end Layers

/-! ### 7. Length accounting -/

section Length

/-- Length of a gate-indexed block. -/
theorem length_flatMap_range_le {α : Type*} (n B : ℕ) (blk : ℕ → List α)
    (h : ∀ g < n, (blk g).length ≤ B) : ((List.range n).flatMap blk).length ≤ n * B := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih (fun g hg => h g (by omega))
    have h2 := h n (by omega)
    simp only [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    rw [Nat.succ_mul]
    omega

/-- The number of index pairs is at most `(D + 1)²`. -/
theorem length_pairs_le (D : ℕ) : (pairs D).length ≤ (D + 1) * (D + 1) :=
  length_flatMap_range_le (D + 1) (D + 1) _ (fun e he => by simp; omega)

variable {R : Type*} [CommRing R] {ι : Type*}

/-- Length of the power block. -/
theorem length_powBlock_le (L D n : ℕ) : (powBlock L D n : Prog R ι Reg).length ≤ n * (D + 1) :=
  length_flatMap_range_le _ _ _ (fun g _ => by simp)

/-- Length of the polynomial block. -/
theorem length_polyBlock_le (L D n : ℕ) (coeff : ℕ → ℕ → R) :
    (polyBlock L D n coeff : Prog R ι Reg).length ≤ n * ((D + 1) * (D + 1)) :=
  length_flatMap_range_le _ _ _ (fun g _ => by simpa using length_pairs_le D)

/-- Exact length of the powering gadget. -/
theorem length_polyProg (L D n : ℕ) (coeff : ℕ → ℕ → R) (S : Prog R ι Reg) :
    (polyProg L D n coeff S).length =
      2 * (powBlock L D n : Prog R ι Reg).length +
        2 * (polyBlock L D n coeff : Prog R ι Reg).length +
        4 * S.length := by
  simp [polyProg]
  omega

/-- Length of the sum block. -/
theorem length_sumBlock_le {p : ℕ} (L : ℕ) (layer : List ThrGate)
    (hfan : ∀ g ∈ layer, g.fanin < p) :
    (sumBlock L layer : Prog R ℕ Reg).length ≤ layer.length * p :=
  length_flatMap_range_le _ _ _ (fun g hg => by
    simpa [ThrGate.fanin] using (hfan _ (gateAt_mem hg)).le)

/-- Length of the constant block. -/
theorem length_negBlock_le (L : ℕ) (layer : List ThrGate) :
    (negBlock L layer : Prog R ℕ Reg).length ≤ layer.length * 1 :=
  length_flatMap_range_le _ _ _ (fun g _ => by simp)

/-- Exact length of the sum program. -/
theorem length_sumProg (L : ℕ) (layer : List ThrGate) (Q : Prog R ℕ Reg) :
    (sumProg L layer Q).length =
      2 * (sumBlock L layer : Prog R ℕ Reg).length + 2 * Q.length +
        (negBlock L layer : Prog R ℕ Reg).length := by
  simp [sumProg]
  omega

/-- **Eight calls per layer.** The program for the next layer has length at most
`8 · |Q| + 16 · (width · p²)`. -/
theorem length_layerProg_le {p : ℕ} (hp : 1 ≤ p) (L : ℕ) (layer : List ThrGate)
    (hfan : ∀ g ∈ layer, g.fanin < p) (Q : Prog (ZMod p) ℕ Reg) :
    (layerProg p L layer Q).length ≤ 8 * Q.length + 16 * (layer.length * p ^ 2) := by
  rw [layerProg, length_polyProg, length_sumProg]
  have h1 := length_powBlock_le (R := ZMod p) (ι := ℕ) (L + 1) (p - 1) layer.length
  have h2 := length_polyBlock_le (R := ZMod p) (ι := ℕ) (L + 1) (p - 1) layer.length
    (layerCoeff p layer)
  have h3 := length_sumBlock_le (R := ZMod p) L layer hfan
  have h4 := length_negBlock_le (R := ZMod p) L layer
  rw [Nat.sub_add_cancel hp] at h1 h2
  have h5 : layer.length * p ≤ layer.length * p ^ 2 :=
    Nat.mul_le_mul_left _ (by nlinarith)
  have h6 : layer.length * 1 ≤ layer.length * p ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hp)
  have h7 : layer.length * (p * p) = layer.length * p ^ 2 := by ring
  rw [h7] at h2
  generalize layer.length * p ^ 2 = A at *
  generalize layer.length * p = B at *
  generalize layer.length * 1 = C at *
  omega

/-- Length of the layer-by-layer compiler: at most `8 ^ k · (|Q| + k · 16 · W · p²)` for `k`
layers of width at most `W`. -/
theorem length_compileLayers_le {p : ℕ} (hp : 1 ≤ p) (W : ℕ) (layers : List (List ThrGate))
    (hfan : ∀ layer ∈ layers, ∀ g ∈ layer, g.fanin < p)
    (hW : ∀ layer ∈ layers, layer.length ≤ W) (L : ℕ) (Q : Prog (ZMod p) ℕ Reg) :
    (compileLayers p L Q layers).length ≤
      8 ^ layers.length * (Q.length + layers.length * (16 * (W * p ^ 2))) := by
  induction layers generalizing L Q with
  | nil => simp [compileLayers]
  | cons layer rest ih =>
    have h1 := length_layerProg_le hp L layer (hfan layer (by simp)) Q
    have h2 : 16 * (layer.length * p ^ 2) ≤ 16 * (W * p ^ 2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hW layer (by simp)))
    have h3 := ih (fun l hl => hfan l (by simp [hl])) (fun l hl => hW l (by simp [hl])) (L + 1)
      (layerProg p L layer Q)
    simp only [compileLayers, List.length_cons]
    generalize 16 * (W * p ^ 2) = c at *
    generalize rest.length = k at *
    calc (compileLayers p (L + 1) (layerProg p L layer Q) rest).length
        ≤ 8 ^ k * ((layerProg p L layer Q).length + k * c) := h3
      _ ≤ 8 ^ k * (8 * (Q.length + (k + 1) * c)) := by
          apply Nat.mul_le_mul_left
          nlinarith
      _ = 8 ^ (k + 1) * (Q.length + (k + 1) * c) := by ring

/-- **Length of the threshold-circuit compiler:** at most `8 ^ d · (n + d · 16 · W · p²)` for
depth `d`, width `W`, and `n` inputs. -/
theorem length_compileTC_le {p : ℕ} (hp : 1 ≤ p) (C : LayeredTC) {W : ℕ} (hW : C.WidthLE W)
    (hfan : C.FaninLT p) :
    (compileTC p C).length ≤ 8 ^ C.depth * (C.inputs + C.depth * (16 * (W * p ^ 2))) := by
  have h1 := length_compileLayers_le hp W C.layers hfan (fun l hl => (hW.2 l hl).1) 0
    (inputProg C.inputs)
  have h2 : (inputProg C.inputs : Prog (ZMod p) ℕ Reg).length ≤ C.inputs := by
    have h := length_flatMap_range_le (α := Instr (ZMod p) ℕ Reg) C.inputs 1
      (fun i => [Instr.addInput (0, i, Role.out) i 1]) (fun g _ => by simp)
    rw [Nat.mul_one] at h
    exact h
  calc (compileTC p C).length
      ≤ 8 ^ C.layers.length * ((inputProg C.inputs : Prog (ZMod p) ℕ Reg).length +
          C.layers.length * (16 * (W * p ^ 2))) := h1
    _ ≤ 8 ^ C.depth * (C.inputs + C.depth * (16 * (W * p ^ 2))) :=
        Nat.mul_le_mul_left _ (by simp only [LayeredTC.depth]; omega)

end Length

/-! ### 8. Register accounting -/

section Registers

/-- An enumeration of roles: `0 ↦ out`, `1 ↦ sum`, `k + 2 ↦ pow k`. -/
def roleOfNat : ℕ → Role
  | 0 => Role.out
  | 1 => Role.sum
  | k + 2 => Role.pow k

/-- The enumeration of roles is injective. -/
theorem roleOfNat_injective : Function.Injective roleOfNat := by
  intro a b h
  rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> simp_all [roleOfNat]

/-- The roles used with degree bound `D`: `out`, `sum`, and `pow i` for `i ≤ D`. -/
def roleSet (D : ℕ) : Finset Role := (Finset.range (D + 3)).image roleOfNat

/-- Membership in the role set. -/
theorem mem_roleSet {D : ℕ} {r : Role} :
    r ∈ roleSet D ↔ r = Role.out ∨ r = Role.sum ∨ ∃ i ≤ D, r = Role.pow i := by
  simp only [roleSet, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rcases k with _ | _ | k
    · simp [roleOfNat]
    · simp [roleOfNat]
    · exact Or.inr (Or.inr ⟨k, by omega, rfl⟩)
  · rintro (rfl | rfl | ⟨i, hi, rfl⟩)
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨i + 2, by omega, rfl⟩

/-- The role set has `D + 3` elements. -/
theorem card_roleSet (D : ℕ) : (roleSet D).card = D + 3 := by
  rw [roleSet, Finset.card_image_of_injective _ roleOfNat_injective, Finset.card_range]

/-- The register box of layers `≤ d`, gates `< W`, and roles in `roleSet D`. -/
def regBox (d W D : ℕ) : Finset Reg := Finset.range (d + 1) ×ˢ (Finset.range W ×ˢ roleSet D)

/-- The register box has `(d + 1) · W · (D + 3)` registers. -/
theorem card_regBox (d W D : ℕ) : (regBox d W D).card = (d + 1) * (W * (D + 3)) := by
  simp [regBox, Finset.card_product, card_roleSet]

/-- Membership in the register box. -/
theorem mem_regBox {d W D : ℕ} {r : Reg} :
    r ∈ regBox d W D ↔
      r.1 ≤ d ∧ r.2.1 < W ∧ (r.2.2 = Role.out ∨ r.2.2 = Role.sum ∨ ∃ i ≤ D, r.2.2 = Role.pow i) := by
  simp [regBox, mem_roleSet]

/-- The register box grows with the depth. -/
theorem regBox_mono {d d' W D : ℕ} (h : d ≤ d') : regBox d W D ⊆ regBox d' W D := by
  intro r hr
  rw [mem_regBox] at hr ⊢
  exact ⟨hr.1.trans h, hr.2⟩

variable {R : Type*} {ι : Type*} {ρ : Type*}

/-- `UsesOnly P S`: every register mentioned by `P` lies in `S`. -/
def UsesOnly (P : Prog R ι ρ) (S : Finset ρ) : Prop := ∀ I ∈ P, ∀ r ∈ I.regs, r ∈ S

/-- Register usage of a concatenation. -/
theorem UsesOnly.append {P Q : Prog R ι ρ} {S : Finset ρ} (hP : UsesOnly P S) (hQ : UsesOnly Q S) :
    UsesOnly (P ++ Q) S := by
  intro I hI
  rcases List.mem_append.1 hI with h | h
  · exact hP I h
  · exact hQ I h

/-- Register usage of an inverse. -/
theorem UsesOnly.inv [Neg R] {P : Prog R ι ρ} {S : Finset ρ} (hP : UsesOnly P S) :
    UsesOnly (Prog.inv P) S := by
  intro I hI r hr
  obtain ⟨J, hJ, rfl⟩ := Prog.mem_inv.1 hI
  exact hP J hJ r (by simpa using hr)

/-- Register usage is monotone. -/
theorem UsesOnly.mono {P : Prog R ι ρ} {S T : Finset ρ} (hP : UsesOnly P S) (h : S ⊆ T) :
    UsesOnly P T :=
  fun I hI r hr => h (hP I hI r hr)

/-- **Catalytic frame.** A program never changes a register outside the set it uses. -/
theorem exec_apply_of_not_mem [DecidableEq ρ] [Ring R] {P : Prog R ι ρ} {S : Finset ρ}
    (hP : UsesOnly P S) (x : ι → R) (τ : ρ → R) {r : ρ} (hr : r ∉ S) : exec P x τ r = τ r := by
  induction P generalizing τ with
  | nil => rfl
  | cons I P ih =>
    rw [exec_cons, ih (fun J hJ => hP J (by simp [hJ]))]
    refine I.step_apply_of_ne x τ (fun h => hr ?_)
    exact h ▸ hP I (by simp) _ I.target_mem_regs

variable [CommRing R]

/-- The layer program only mentions registers of the box of layer `L + 1`. -/
theorem layerProg_usesOnly {p : ℕ} (L W : ℕ) (layer : List ThrGate) (hlen : layer.length ≤ W)
    (hch : ∀ g ∈ layer, ∀ c ∈ g.children, c.1 < W) {Q : Prog (ZMod p) ℕ Reg}
    (hQ : UsesOnly Q (regBox L W (p - 1))) :
    UsesOnly (layerProg p L layer Q) (regBox (L + 1) W (p - 1)) := by
  have hQ' : UsesOnly Q (regBox (L + 1) W (p - 1)) := hQ.mono (regBox_mono (by omega))
  have hpow : UsesOnly (powBlock (L + 1) (p - 1) layer.length : Prog (ZMod p) ℕ Reg)
      (regBox (L + 1) W (p - 1)) := by
    intro I hI r hr
    obtain ⟨g, hg, i, hi, rfl⟩ := mem_powBlock hI
    simp only [Instr.regs, List.mem_cons, List.mem_nil_iff, or_false] at hr
    rw [mem_regBox]
    rcases hr with rfl | rfl | rfl <;> simp <;> omega
  have hpoly : UsesOnly (polyBlock (L + 1) (p - 1) layer.length (layerCoeff p layer) :
      Prog (ZMod p) ℕ Reg) (regBox (L + 1) W (p - 1)) := by
    intro I hI r hr
    obtain ⟨g, hg, em, hem, rfl⟩ := mem_polyBlock hI
    have hle := mem_pairs.1 hem
    simp only [Instr.regs, List.mem_cons, List.mem_nil_iff, or_false] at hr
    rw [mem_regBox]
    rcases hr with rfl | rfl | rfl
    · simp
      omega
    · exact ⟨le_rfl, show g < W by omega, Or.inr (Or.inr ⟨em.1 - em.2, by omega, rfl⟩)⟩
    · simp
      omega
  have hsumB : UsesOnly (sumBlock L layer : Prog (ZMod p) ℕ Reg) (regBox (L + 1) W (p - 1)) := by
    intro I hI r hr
    simp only [sumBlock, List.mem_flatMap, List.mem_map, List.mem_range] at hI
    obtain ⟨g, hg, c, hc, rfl⟩ := hI
    have hcW := hch _ (gateAt_mem hg) c hc
    simp only [Instr.regs, List.mem_cons, List.mem_nil_iff, or_false] at hr
    rw [mem_regBox]
    rcases hr with rfl | rfl
    · simp
      omega
    · simp
      omega
  have hneg : UsesOnly (negBlock L layer : Prog (ZMod p) ℕ Reg) (regBox (L + 1) W (p - 1)) := by
    intro I hI r hr
    simp only [negBlock, List.mem_flatMap, List.mem_singleton, List.mem_range] at hI
    obtain ⟨g, hg, rfl⟩ := hI
    simp only [Instr.regs, List.mem_cons, List.mem_nil_iff, or_false] at hr
    subst hr
    rw [mem_regBox]
    simp
    omega
  have hS : UsesOnly (sumProg L layer Q) (regBox (L + 1) W (p - 1)) :=
    (((hsumB.inv.append hQ').append hsumB).append hQ'.inv).append hneg
  exact (((((((hpow.append hS).append hpoly).append hS.inv).append hpow.inv).append hS).append
    hpoly.inv).append hS.inv)

/-- The layer-by-layer compiler stays inside the register box. -/
theorem compileLayers_usesOnly {p : ℕ} (W : ℕ) (layers : List (List ThrGate))
    (hW : ∀ layer ∈ layers, layer.length ≤ W ∧ ∀ g ∈ layer, ∀ c ∈ g.children, c.1 < W) (L : ℕ)
    {Q : Prog (ZMod p) ℕ Reg} (hQ : UsesOnly Q (regBox L W (p - 1))) :
    UsesOnly (compileLayers p L Q layers) (regBox (L + layers.length) W (p - 1)) := by
  induction layers generalizing L Q with
  | nil => simpa [compileLayers] using hQ
  | cons layer rest ih =>
    have h1 := layerProg_usesOnly L W layer (hW layer (by simp)).1 (hW layer (by simp)).2 hQ
    have h2 := ih (fun l hl => hW l (by simp [hl])) (L + 1) h1
    simp only [compileLayers, List.length_cons]
    rw [show L + (rest.length + 1) = L + 1 + rest.length by omega]
    exact h2

/-- **Polynomially many catalytic registers.** The compiled program only mentions registers in
the box of `(d + 1) · W · (p + 2)` registers, where `d` is the depth and `W` the width. -/
theorem compileTC_usesOnly {p : ℕ} (C : LayeredTC) {W : ℕ} (hW : C.WidthLE W) :
    UsesOnly (compileTC p C) (regBox C.depth W (p - 1)) := by
  have h0 : UsesOnly (inputProg C.inputs : Prog (ZMod p) ℕ Reg) (regBox 0 W (p - 1)) := by
    intro I hI r hr
    simp only [inputProg, List.mem_flatMap, List.mem_singleton, List.mem_range] at hI
    obtain ⟨i, hi, rfl⟩ := hI
    simp only [Instr.regs, List.mem_cons, List.mem_nil_iff, or_false] at hr
    subst hr
    rw [mem_regBox]
    simp
    exact lt_of_lt_of_le hi hW.1
  have h := compileLayers_usesOnly W C.layers hW.2 0 h0
  simpa [compileTC, LayeredTC.depth] using h

end Registers

/-! ### 9. Summary -/

/-- **Layered threshold circuits compile into polynomial-length transparent programs.** For a
prime `p` exceeding every fan-in and a width bound `W`, there is a program over `ZMod p` that,
on every Boolean input, cleanly writes the encoded outputs into the output registers of the last
layer, has length at most `8 ^ d · (n + 16 · d · W · p²)`, and only mentions registers in a box
of `(d + 1) · W · (p + 2)` registers. -/
theorem tc1_to_transparent_poly_prog {p : ℕ} [hp : Fact p.Prime] (C : LayeredTC) {W : ℕ}
    (hW : C.WidthLE W) (hfan : C.FaninLT p) :
    ∃ P : Prog (ZMod p) ℕ Reg,
      (∀ b : ℕ → Bool, Translates P (fun i => encB (b i))
        (outVec C.depth fun g => encB (C.eval b g))) ∧
      P.length ≤ 8 ^ C.depth * (C.inputs + C.depth * (16 * (W * p ^ 2))) ∧
      UsesOnly P (regBox C.depth W (p - 1)) ∧
      (regBox C.depth W (p - 1)).card = (C.depth + 1) * (W * (p + 2)) := by
  refine ⟨compileTC p C, compileTC_correct C hfan, length_compileTC_le hp.out.one_lt.le C hW hfan,
    compileTC_usesOnly C hW, ?_⟩
  rw [card_regBox]
  have := hp.out.one_lt
  congr 2
  omega

end PNP.BCKLS14
