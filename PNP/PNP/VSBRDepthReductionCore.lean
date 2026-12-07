/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AlgebraicNaturalProofsCore
import PNP.MonotoneAlgebraicCore
import PNP.IdealProofSystemCore
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Nat.Log

/-!
# Homogeneous Arithmetic DAGs, Circuit Bridges, and Strassen Homogenization

This module provides the circuit models and Strassen homogenization foundation for
algebraic depth reduction:

1. **Circuit Model Bridges & Depth Metrics (`Section 1`):**
   - Translates between `MonotoneAlgebraicCore.GenAlgCirc`, `IdealProofSystem.AlgCircuit`,
     and `AlgebraicNaturalProofsCore.ArithDAG` with linear gate overhead and exact polynomial
     preservation.
   - Defines multiplicative depth (`arithDAGMultDepth`) and binary depth
     (`arithDAGBinaryDepth`), computable `ceilLog2`, and a reusable straight-line DAG
     builder (`emitArithGate`, `emitBalancedSum`).
2. **Homogeneous Arithmetic DAGs (`Section 2`):**
   - Defines `HomogGate F n` and `HomogArithDAG F n` (`zero`, `const`, `var`, `smul`,
     `add`, `mul`) with decidable `WellFormed` checking equal-degree addition and positive-degree
     multiplication (`1 ≤ deg u`, `1 ≤ deg w`), proving every wire evaluates to an exact
     `MvPolynomial.IsHomogeneous` polynomial of degree `gateDeg`.
3. **Strassen Homogenization (`Section 3`):**
   - Constructs `strassenHomogenizeAt` and `strassenHomogenizeSum` compiling any well-formed
     `ArithDAG F n` of size `s` and target degree `d` into a well-formed `HomogArithDAG` of
     size at most `s * (d + 1)^2 + 1` computing exact `MvPolynomial.homogeneousComponent k C.toMvPoly`
     for every `k ≤ d` (`strassen_homogenization`), with no syntactic degree restriction on
     intermediate wires, preparing the VSBR frontier decomposition in
     `PNP.VSBRFrontierDecomp` and balanced log-depth compilation in `PNP.VSBRBalancedCompilation`.
-/

namespace PNP.VSBRDepthReduction

open scoped BigOperators
open PNP.AlgebraicNaturalProofsCore

/-! ## Section 1: Depth Metrics, Balanced Summation, and Circuit Model Bridges -/

/-- Ceiling binary logarithm `⌈log₂ n⌉`: returns `0` for `n ≤ 1`, and the smallest `k` with
`n ≤ 2 ^ k` for `n ≥ 1`. -/
def ceilLog2 (n : Nat) : Nat :=
  if n ≤ 1 then 0 else Nat.log 2 (n - 1) + 1

/-- `ceilLog2 0 = 0`. -/
@[simp] theorem ceilLog2_zero : ceilLog2 0 = 0 := by simp [ceilLog2]

/-- `ceilLog2 1 = 0`. -/
@[simp] theorem ceilLog2_one : ceilLog2 1 = 0 := by simp [ceilLog2]

/-- For every `n`, `n ≤ 2 ^ ceilLog2 n`. -/
theorem le_pow_ceilLog2 (n : Nat) : n ≤ 2 ^ ceilLog2 n := by
  unfold ceilLog2
  split_ifs with h
  · simpa using h
  · have hm : n - 1 ≠ 0 := by omega
    have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (n - 1)
    omega

/-- Monotonicity of `ceilLog2`. -/
theorem ceilLog2_mono {a b : Nat} (h : a ≤ b) : ceilLog2 a ≤ ceilLog2 b := by
  unfold ceilLog2
  split_ifs with ha hb hb
  · exact Nat.le_refl 0
  · exact Nat.zero_le _
  · omega
  · exact Nat.succ_le_succ (Nat.log_mono_right (Nat.sub_le_sub_right h 1))

/-- If `n ≤ 2 ^ k`, then `ceilLog2 n ≤ k`. -/
theorem ceilLog2_le_of_le_pow {n k : Nat} (h : n ≤ 2 ^ k) : ceilLog2 n ≤ k := by
  unfold ceilLog2
  split_ifs with hn
  · exact Nat.zero_le _
  · have hk : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp at h; omega
      · exact hk
    have hlt : n - 1 < 2 ^ k := by omega
    have hlog : Nat.log 2 (n - 1) < k := Nat.log_lt_of_lt_pow (by omega) hlt
    omega

/-- Splitting step for balanced binary trees: if `2 ≤ m`, then
`ceilLog2 ((m + 1) / 2) + 1 ≤ ceilLog2 m`. -/
theorem ceilLog2_half_add_one_le {m : Nat} (hm : 2 ≤ m) :
    ceilLog2 ((m + 1) / 2) + 1 ≤ ceilLog2 m := by
  have h1 : 1 ≤ ceilLog2 m := by
    have : 1 < 2 ^ ceilLog2 m := lt_of_lt_of_le (by omega) (le_pow_ceilLog2 m)
    by_contra hc
    have h0 : ceilLog2 m = 0 := by omega
    rw [h0] at this; omega
  have hpow := le_pow_ceilLog2 m
  have hpow2 : 2 ^ ceilLog2 m = 2 * 2 ^ (ceilLog2 m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel h1]
  have hhalf : (m + 1) / 2 ≤ 2 ^ (ceilLog2 m - 1) := by omega
  have hc := ceilLog2_le_of_le_pow hhalf
  omega

/-- Upper bound `ceilLog2 n ≤ n` for all `n`. -/
theorem ceilLog2_le_self (n : Nat) : ceilLog2 n ≤ n := by
  refine ceilLog2_le_of_le_pow ?_
  induction n with
  | zero => simp
  | succ k ih =>
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [Nat.pow_succ]; omega

/-- Multiplicative depth step of an `ArithGate`: `mul` adds `1`, `add` takes `max`, leaves are `0`. -/
def arithGateMultDepthStep {F : Type} {n : Nat} (depths : List Nat) : ArithGate F n → Nat
  | .const _ => 0
  | .var _   => 0
  | .add u v => max (depths.getD u 0) (depths.getD v 0)
  | .mul u v => 1 + max (depths.getD u 0) (depths.getD v 0)

/-- Binary depth step of an `ArithGate`: both `add` and `mul` add `1`, leaves are `0`. -/
def arithGateBinDepthStep {F : Type} {n : Nat} (depths : List Nat) : ArithGate F n → Nat
  | .const _ => 0
  | .var _   => 0
  | .add u v => 1 + max (depths.getD u 0) (depths.getD v 0)
  | .mul u v => 1 + max (depths.getD u 0) (depths.getD v 0)

/-- Sequential multiplicative depths of all wires in an `ArithGate` list. -/
def multDepthWires {F : Type} {n : Nat} (gs : List (ArithGate F n)) : List Nat :=
  gs.foldl (fun ds g => ds ++ [arithGateMultDepthStep ds g]) []

/-- Sequential binary depths of all wires in an `ArithGate` list. -/
def binDepthWires {F : Type} {n : Nat} (gs : List (ArithGate F n)) : List Nat :=
  gs.foldl (fun ds g => ds ++ [arithGateBinDepthStep ds g]) []

/-- Multiplicative depth of an `ArithDAG`: maximum number of `mul` gates along any path from
output to leaves. -/
def arithDAGMultDepth {F : Type} {n : Nat} (C : ArithDAG F n) : Nat :=
  (multDepthWires C.gates).getD C.output 0

/-- Binary circuit depth of an `ArithDAG`: longest path of `add`/`mul` gates from output to
leaves. -/
def arithDAGBinaryDepth {F : Type} {n : Nat} (C : ArithDAG F n) : Nat :=
  (binDepthWires C.gates).getD C.output 0

private theorem foldl_snoc_len {α β : Type} (step : List β → α → β) :
    ∀ (gs : List α) (acc : List β),
      (gs.foldl (fun vs g => vs ++ [step vs g]) acc).length = acc.length + gs.length
  | [], acc => by simp
  | g :: gs, acc => by
      simp only [List.foldl_cons, foldl_snoc_len step gs (acc ++ [step acc g]),
        List.length_append, List.length_cons, List.length_nil]
      omega

/-- Length of `multDepthWires gs` equals `gs.length`. -/
@[simp] theorem multDepthWires_length {F : Type} {n : Nat} (gs : List (ArithGate F n)) :
    (multDepthWires gs).length = gs.length := by
  simpa [multDepthWires] using foldl_snoc_len arithGateMultDepthStep gs []

/-- Length of `binDepthWires gs` equals `gs.length`. -/
@[simp] theorem binDepthWires_length {F : Type} {n : Nat} (gs : List (ArithGate F n)) :
    (binDepthWires gs).length = gs.length := by
  simpa [binDepthWires] using foldl_snoc_len arithGateBinDepthStep gs []

private theorem getD_append_left' {α : Type} (xs ys : List α) (d : α) {u : Nat} (hu : u < xs.length) :
    (xs ++ ys).getD u d = xs.getD u d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hu]

private theorem getD_snoc_self' {α : Type} (xs : List α) (v d : α) :
    (xs ++ [v]).getD xs.length d = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _)]
  simp

private theorem gatesValidFrom_append' {F : Type} {n : Nat} :
    ∀ (gs₁ gs₂ : List (ArithGate F n)) (idx : Nat),
      ArithDAG.gatesValidFrom idx (gs₁ ++ gs₂) =
        (ArithDAG.gatesValidFrom idx gs₁ && ArithDAG.gatesValidFrom (idx + gs₁.length) gs₂)
  | [], gs₂, idx => by simp [ArithDAG.gatesValidFrom]
  | g :: gs₁, gs₂, idx => by
      simp only [List.cons_append, ArithDAG.gatesValidFrom,
        gatesValidFrom_append' gs₁ gs₂ (idx + 1), List.length_cons, Bool.and_assoc]
      rw [show idx + 1 + gs₁.length = idx + (gs₁.length + 1) by omega]

private theorem foldl_snoc_prefix_ext {α β : Type} (step : List β → α → β) :
    ∀ (gs : List α) (acc : List β),
      ∃ ext : List β, gs.foldl (fun vs g => vs ++ [step vs g]) acc = acc ++ ext
  | [], acc => ⟨[], by simp⟩
  | g :: gs, acc => by
      obtain ⟨ext, hext⟩ := foldl_snoc_prefix_ext step gs (acc ++ [step acc g])
      exact ⟨step acc g :: ext, by simpa [List.append_assoc] using hext⟩

/-- Wire-preservation invariant for `evalWires` when appending gates. -/
theorem evalWires_getD_append_left {F R : Type} [CommSemiring R] {n : Nat}
    (φ : F → R) (x : Fin n → R) (gs₁ gs₂ : List (ArithGate F n)) {u : Nat} (hu : u < gs₁.length) :
    (ArithDAG.evalWires φ x (gs₁ ++ gs₂)).getD u 0 = (ArithDAG.evalWires φ x gs₁).getD u 0 := by
  unfold ArithDAG.evalWires
  rw [List.foldl_append]
  obtain ⟨ext, hext⟩ := foldl_snoc_prefix_ext (ArithGate.evalStep φ x) gs₂
    (gs₁.foldl (fun vals g => vals ++ [g.evalStep φ x vals]) [])
  rw [hext, getD_append_left']
  rw [show (gs₁.foldl (fun vals g => vals ++ [g.evalStep φ x vals]) []).length = gs₁.length by
    rw [foldl_snoc_len, List.length_nil, Nat.zero_add]]
  exact hu

/-- Wire-preservation invariant for `degWires` when appending gates. -/
theorem degWires_getD_append_left {F : Type} {n : Nat}
    (gs₁ gs₂ : List (ArithGate F n)) {u : Nat} (hu : u < gs₁.length) :
    (ArithDAG.degWires (gs₁ ++ gs₂)).getD u 0 = (ArithDAG.degWires gs₁).getD u 0 := by
  unfold ArithDAG.degWires
  rw [List.foldl_append]
  obtain ⟨ext, hext⟩ := foldl_snoc_prefix_ext ArithGate.degStep gs₂
    (gs₁.foldl (fun ds g => ds ++ [g.degStep ds]) [])
  rw [hext, getD_append_left']
  rw [show (gs₁.foldl (fun ds g => ds ++ [g.degStep ds]) []).length = gs₁.length by
    rw [foldl_snoc_len, List.length_nil, Nat.zero_add]]
  exact hu

/-- Wire-preservation invariant for `multDepthWires` when appending gates. -/
theorem multDepthWires_getD_append_left {F : Type} {n : Nat}
    (gs₁ gs₂ : List (ArithGate F n)) {u : Nat} (hu : u < gs₁.length) :
    (multDepthWires (gs₁ ++ gs₂)).getD u 0 = (multDepthWires gs₁).getD u 0 := by
  unfold multDepthWires
  rw [List.foldl_append]
  obtain ⟨ext, hext⟩ := foldl_snoc_prefix_ext arithGateMultDepthStep gs₂
    (gs₁.foldl (fun ds g => ds ++ [arithGateMultDepthStep ds g]) [])
  rw [hext, getD_append_left']
  rw [show (gs₁.foldl (fun ds g => ds ++ [arithGateMultDepthStep ds g]) []).length = gs₁.length by
    rw [foldl_snoc_len, List.length_nil, Nat.zero_add]]
  exact hu

/-- Wire-preservation invariant for `binDepthWires` when appending gates. -/
theorem binDepthWires_getD_append_left {F : Type} {n : Nat}
    (gs₁ gs₂ : List (ArithGate F n)) {u : Nat} (hu : u < gs₁.length) :
    (binDepthWires (gs₁ ++ gs₂)).getD u 0 = (binDepthWires gs₁).getD u 0 := by
  unfold binDepthWires
  rw [List.foldl_append]
  obtain ⟨ext, hext⟩ := foldl_snoc_prefix_ext arithGateBinDepthStep gs₂
    (gs₁.foldl (fun ds g => ds ++ [arithGateBinDepthStep ds g]) [])
  rw [hext, getD_append_left']
  rw [show (gs₁.foldl (fun ds g => ds ++ [arithGateBinDepthStep ds g]) []).length = gs₁.length by
    rw [foldl_snoc_len, List.length_nil, Nat.zero_add]]
  exact hu

/-- Append one `ArithGate` to an `ArithDAG` gate list, returning the new list and wire index. -/
def emitArithGate {F : Type} {n : Nat} (gs : List (ArithGate F n)) (g : ArithGate F n) :
    List (ArithGate F n) × Nat :=
  (gs ++ [g], gs.length)

/-- Specification record for appending one valid `ArithGate` to `gs`. -/
structure EmitArithSpec {F : Type} [CommSemiring F] {n : Nat}
    (gs : List (ArithGate F n)) (g : ArithGate F n) : Prop where
  eq_snoc  : (emitArithGate gs g).1 = gs ++ [g]
  len_eq   : (emitArithGate gs g).1.length = gs.length + 1
  out_eq   : (emitArithGate gs g).2 = gs.length
  out_lt   : (emitArithGate gs g).2 < (emitArithGate gs g).1.length
  valid    : ArithDAG.gatesValidFrom 0 (emitArithGate gs g).1 = true
  mdep_old : ∀ u < gs.length,
    (multDepthWires (emitArithGate gs g).1).getD u 0 = (multDepthWires gs).getD u 0
  mdep_out : (multDepthWires (emitArithGate gs g).1).getD (emitArithGate gs g).2 0 =
    arithGateMultDepthStep (multDepthWires gs) g
  bdep_old : ∀ u < gs.length,
    (binDepthWires (emitArithGate gs g).1).getD u 0 = (binDepthWires gs).getD u 0
  bdep_out : (binDepthWires (emitArithGate gs g).1).getD (emitArithGate gs g).2 0 =
    arithGateBinDepthStep (binDepthWires gs) g
  eval_old : ∀ {R : Type} [CommSemiring R] (φ : F →+* R) (x : Fin n → R) (u : Nat),
    u < gs.length →
    (ArithDAG.evalWires φ x (emitArithGate gs g).1).getD u 0 =
      (ArithDAG.evalWires φ x gs).getD u 0
  eval_out : ∀ {R : Type} [CommSemiring R] (φ : F →+* R) (x : Fin n → R),
    (ArithDAG.evalWires φ x (emitArithGate gs g).1).getD (emitArithGate gs g).2 0 =
      g.evalStep φ x (ArithDAG.evalWires φ x gs)

/-- Soundness lemma for `emitArithGate`. -/
theorem emitArithGate_spec {F : Type} [CommSemiring F] {n : Nat}
    (gs : List (ArithGate F n)) (g : ArithGate F n)
    (hval : ArithDAG.gatesValidFrom 0 gs = true) (hg : g.valid gs.length = true) :
    EmitArithSpec gs g := by
  refine ⟨rfl, by simp [emitArithGate], rfl, by simp [emitArithGate], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [emitArithGate]
    rw [gatesValidFrom_append']
    simp [hval, ArithDAG.gatesValidFrom, hg]
  · intro u hu; exact multDepthWires_getD_append_left gs [g] hu
  · dsimp only [emitArithGate]
    have hm : multDepthWires (gs ++ [g]) =
        multDepthWires gs ++ [arithGateMultDepthStep (multDepthWires gs) g] := by
      simp [multDepthWires]
    rw [hm, ← multDepthWires_length gs, getD_snoc_self']
  · intro u hu; exact binDepthWires_getD_append_left gs [g] hu
  · dsimp only [emitArithGate]
    have hb : binDepthWires (gs ++ [g]) =
        binDepthWires gs ++ [arithGateBinDepthStep (binDepthWires gs) g] := by
      simp [binDepthWires]
    rw [hb, ← binDepthWires_length gs, getD_snoc_self']
  · intro R _ φ x u hu; exact evalWires_getD_append_left φ x gs [g] hu
  · intro R _ φ x
    dsimp only [emitArithGate]
    have he : ArithDAG.evalWires φ x (gs ++ [g]) =
        ArithDAG.evalWires φ x gs ++ [g.evalStep φ x (ArithDAG.evalWires φ x gs)] := by
      simp [ArithDAG.evalWires]
    rw [he, ← ArithDAG.evalWires_length φ x gs, getD_snoc_self']

/-- Balanced binary addition tree over a list of existing wires `ws`, adding `1` gate when
empty and at most `ws.length - 1` gates otherwise, preserving multiplicative depth, and
increasing binary depth by at most `ceilLog2 ws.length`. -/
def emitBalancedSum {F : Type} [Zero F] {n : Nat} :
    List (ArithGate F n) → List Nat → List (ArithGate F n) × Nat
  | gs, [] => emitArithGate gs (.const 0)
  | gs, [w] => (gs, w)
  | gs, a :: b :: rest =>
      let ws := a :: b :: rest
      let mid := ws.length / 2
      let (gs₁, l) := emitBalancedSum gs (ws.take mid)
      let (gs₂, r) := emitBalancedSum gs₁ (ws.drop mid)
      emitArithGate gs₂ (.add l r)
termination_by _ ws => ws.length
decreasing_by
  · simp_wf; omega
  · simp_wf; omega

/-- Tight specification of `emitBalancedSum`: exact polynomial sum, tight gate overhead
(`1` if empty, `ws.length - 1` otherwise), zero multiplicative-depth overhead, and logarithmic
binary-depth overhead `ceilLog2 ws.length`. -/
theorem emitBalancedSum_spec {F : Type} [CommSemiring F] {n : Nat}
    (ws : List Nat) (M B : Nat) :
    ∀ (gs : List (ArithGate F n)),
      ArithDAG.gatesValidFrom 0 gs = true →
      (∀ w ∈ ws, w < gs.length ∧
        (multDepthWires gs).getD w 0 ≤ M ∧
        (binDepthWires gs).getD w 0 ≤ B) →
      ∃ ext : List (ArithGate F n),
        (emitBalancedSum gs ws).1 = gs ++ ext ∧
        ext.length ≤ (if ws.isEmpty then 1 else ws.length - 1) ∧
        (emitBalancedSum gs ws).2 < (emitBalancedSum gs ws).1.length ∧
        ArithDAG.gatesValidFrom 0 (emitBalancedSum gs ws).1 = true ∧
        (multDepthWires (emitBalancedSum gs ws).1).getD (emitBalancedSum gs ws).2 0 ≤ M ∧
        (binDepthWires (emitBalancedSum gs ws).1).getD (emitBalancedSum gs ws).2 0 ≤
          B + ceilLog2 ws.length ∧
        (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
          (emitBalancedSum gs ws).1).getD (emitBalancedSum gs ws).2 0 =
          (ws.map fun w => (ArithDAG.evalWires (R := MvPolynomial (Fin n) F)
            MvPolynomial.C MvPolynomial.X gs).getD w 0).sum := by
  suffices hgen : ∀ (len : Nat) (ws : List Nat), ws.length = len →
      ∀ (gs : List (ArithGate F n)),
        ArithDAG.gatesValidFrom 0 gs = true →
        (∀ w ∈ ws, w < gs.length ∧
          (multDepthWires gs).getD w 0 ≤ M ∧
          (binDepthWires gs).getD w 0 ≤ B) →
        ∃ ext : List (ArithGate F n),
          (emitBalancedSum gs ws).1 = gs ++ ext ∧
          ext.length ≤ (if ws.isEmpty then 1 else ws.length - 1) ∧
          (emitBalancedSum gs ws).2 < (emitBalancedSum gs ws).1.length ∧
          ArithDAG.gatesValidFrom 0 (emitBalancedSum gs ws).1 = true ∧
          (multDepthWires (emitBalancedSum gs ws).1).getD (emitBalancedSum gs ws).2 0 ≤ M ∧
          (binDepthWires (emitBalancedSum gs ws).1).getD (emitBalancedSum gs ws).2 0 ≤
            B + ceilLog2 ws.length ∧
          (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
            (emitBalancedSum gs ws).1).getD (emitBalancedSum gs ws).2 0 =
            (ws.map fun w => (ArithDAG.evalWires (R := MvPolynomial (Fin n) F)
              MvPolynomial.C MvPolynomial.X gs).getD w 0).sum from
    hgen ws.length ws rfl
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
      intro ws hlen gs hval hws
      cases ws with
      | nil =>
          have hs := emitArithGate_spec gs (.const 0) hval rfl
          refine ⟨[.const 0], ?_⟩
          rw [emitBalancedSum]
          refine ⟨hs.eq_snoc, by simp, hs.out_lt, hs.valid, ?_, ?_, ?_⟩
          · rw [hs.mdep_out]; simp [arithGateMultDepthStep]
          · rw [hs.bdep_out]; simp [arithGateBinDepthStep]
          · rw [hs.eval_out MvPolynomial.C MvPolynomial.X]; simp [ArithGate.evalStep]
      | cons a tl =>
          cases tl with
          | nil =>
              have ha := hws a List.mem_cons_self
              rw [emitBalancedSum]
              refine ⟨[], by simp, by simp, ha.1, hval, ha.2.1, ?_, by simp⟩
              simp only [List.length_singleton, ceilLog2_one, Nat.add_zero]
              exact ha.2.2
          | cons b rest =>
              let ws := a :: b :: rest
              have hws_len : ws.length = len := hlen
              have hws_ge : 2 ≤ ws.length := by simp [ws]
              let mid := ws.length / 2
              let ws₁ := ws.take mid
              let ws₂ := ws.drop mid
              have hlen1 : ws₁.length = mid := by
                simp only [ws₁, List.length_take]; omega
              have hlen2 : ws₂.length = ws.length - mid := by
                simp only [ws₂, List.length_drop]
              have hlt1 : ws₁.length < len := by rw [← hws_len, hlen1]; omega
              have hlt2 : ws₂.length < len := by rw [← hws_len, hlen2]; omega
              have h1 := ih ws₁.length hlt1 ws₁ rfl gs hval fun w hw =>
                hws w (List.mem_of_mem_take hw)
              obtain ⟨ext₁, heq₁, hsz₁, hout₁, hval₁, hm₁, hb₁, hp₁⟩ := h1
              set gs₁ := (emitBalancedSum gs ws₁).1
              set l := (emitBalancedSum gs ws₁).2
              have hws₂ : ∀ w ∈ ws₂, w < gs₁.length ∧
                  (multDepthWires gs₁).getD w 0 ≤ M ∧
                  (binDepthWires gs₁).getD w 0 ≤ B := by
                intro w hw
                have hw0 := hws w (List.mem_of_mem_drop hw)
                refine ⟨by rw [heq₁, List.length_append]; omega, ?_, ?_⟩
                · rw [heq₁, multDepthWires_getD_append_left _ _ hw0.1]; exact hw0.2.1
                · rw [heq₁, binDepthWires_getD_append_left _ _ hw0.1]; exact hw0.2.2
              have h2 := ih ws₂.length hlt2 ws₂ rfl gs₁ hval₁ hws₂
              obtain ⟨ext₂, heq₂, hsz₂, hout₂, hval₂, hm₂, hb₂, hp₂⟩ := h2
              set gs₂ := (emitBalancedSum gs₁ ws₂).1
              set r := (emitBalancedSum gs₁ ws₂).2
              have hl_lt2 : l < gs₂.length := by rw [heq₂, List.length_append]; omega
              have hg_val : (ArithGate.add (F := F) (n := n) l r).valid gs₂.length = true := by
                simp [ArithGate.valid, hl_lt2, hout₂]
              have hs := emitArithGate_spec gs₂ (.add l r) hval₂ hg_val
              have hstep : emitBalancedSum gs ws = emitArithGate gs₂ (.add l r) := by
                dsimp only [ws]
                rw [emitBalancedSum]
              refine ⟨ext₁ ++ ext₂ ++ [.add l r], ?_⟩
              rw [hstep]
              refine ⟨?_, ?_, hs.out_lt, hs.valid, ?_, ?_, ?_⟩
              · rw [hs.eq_snoc, heq₂, heq₁]; simp [List.append_assoc]
              · have hne1 : ws₁.isEmpty = false := by
                  cases h : ws₁ with
                  | nil => simp only [h, List.length_nil] at hlen1; omega
                  | cons _ _ => rfl
                have hne2 : ws₂.isEmpty = false := by
                  cases h : ws₂ with
                  | nil => simp only [h, List.length_nil] at hlen2; omega
                  | cons _ _ => rfl
                have hne : ws.isEmpty = false := rfl
                rw [hne1] at hsz₁
                rw [hne2] at hsz₂
                rw [hne]
                simp only [Bool.false_eq_true, ↓reduceIte, List.length_append,
                  List.length_singleton] at hsz₁ hsz₂ ⊢
                omega
              · rw [hs.mdep_out]
                simp only [arithGateMultDepthStep]
                have hml : (multDepthWires gs₂).getD l 0 ≤ M := by
                  rw [heq₂, multDepthWires_getD_append_left _ _ hout₁]; exact hm₁
                exact max_le hml hm₂
              · rw [hs.bdep_out]
                simp only [arithGateBinDepthStep]
                have hbl : (binDepthWires gs₂).getD l 0 ≤ B + ceilLog2 ws₁.length := by
                  rw [heq₂, binDepthWires_getD_append_left _ _ hout₁]; exact hb₁
                have hmax_len : max ws₁.length ws₂.length ≤ (ws.length + 1) / 2 := by omega
                have hc1 : ceilLog2 ws₁.length ≤ ceilLog2 ((ws.length + 1) / 2) :=
                  ceilLog2_mono (le_trans (le_max_left _ _) hmax_len)
                have hc2 : ceilLog2 ws₂.length ≤ ceilLog2 ((ws.length + 1) / 2) :=
                  ceilLog2_mono (le_trans (le_max_right _ _) hmax_len)
                have hlog := ceilLog2_half_add_one_le hws_ge
                have hmax_b : max ((binDepthWires gs₂).getD l 0) ((binDepthWires gs₂).getD r 0) ≤
                    B + ceilLog2 ((ws.length + 1) / 2) :=
                  max_le (by omega) (by omega)
                calc 1 + max ((binDepthWires gs₂).getD l 0) ((binDepthWires gs₂).getD r 0)
                    ≤ 1 + (B + ceilLog2 ((ws.length + 1) / 2)) := Nat.add_le_add_left hmax_b 1
                  _ ≤ B + ceilLog2 (a :: b :: rest).length := by
                      change 1 + (B + ceilLog2 ((ws.length + 1) / 2)) ≤ B + ceilLog2 ws.length
                      omega
              · rw [hs.eval_out MvPolynomial.C MvPolynomial.X]
                simp only [ArithGate.evalStep]
                have hpl : (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C
                    MvPolynomial.X gs₂).getD l 0 =
                    (ws₁.map fun w => (ArithDAG.evalWires (R := MvPolynomial (Fin n) F)
                      MvPolynomial.C MvPolynomial.X gs).getD w 0).sum := by
                  rw [heq₂, evalWires_getD_append_left _ _ _ _ hout₁, hp₁]
                have hpr_map : (ws₂.map fun w => (ArithDAG.evalWires (R := MvPolynomial (Fin n) F)
                    MvPolynomial.C MvPolynomial.X gs₁).getD w 0) =
                    (ws₂.map fun w => (ArithDAG.evalWires (R := MvPolynomial (Fin n) F)
                      MvPolynomial.C MvPolynomial.X gs).getD w 0) := by
                  refine List.map_congr_left fun w hw => ?_
                  rw [heq₁, evalWires_getD_append_left _ _ _ _ (hws w (List.mem_of_mem_drop hw)).1]
                rw [hpl, hp₂, hpr_map, ← List.sum_append, ← List.map_append,
                  List.take_append_drop]

/-! ### Circuit Model Bridges (`AlgCircuit` ↔ `ArithDAG` and `GenAlgCirc` → `ArithDAG`) -/

/-- Translate an `IdealProofSystem.AlgGate F n` directly to `ArithGate F n`. -/
def algGateToArithGate {F : Type} {n : Nat} :
    PNP.IdealProofSystem.AlgGate F n → ArithGate F n
  | .const c => .const c
  | .var v   => .var v
  | .add i j => .add i j
  | .mul i j => .mul i j

/-- Translate an `ArithGate F n` directly to `IdealProofSystem.AlgGate F n`. -/
def arithGateToAlgGate {F : Type} {n : Nat} :
    ArithGate F n → PNP.IdealProofSystem.AlgGate F n
  | .const c => .const c
  | .var v   => .var v
  | .add i j => .add i j
  | .mul i j => .mul i j

/-- Translate an `IdealProofSystem.AlgCircuit F n` to `ArithDAG F n` with identical gates. -/
def algCircuitToArithDAG {F : Type} {n : Nat} (C : PNP.IdealProofSystem.AlgCircuit F n) :
    ArithDAG F n :=
  ⟨C.gates.map algGateToArithGate, C.out⟩

/-- Translate an `ArithDAG F n` to `IdealProofSystem.AlgCircuit F n` with identical gates. -/
def arithDAGToAlgCircuit {F : Type} {n : Nat} (C : ArithDAG F n) :
    PNP.IdealProofSystem.AlgCircuit F n :=
  ⟨C.gates.map arithGateToAlgGate, C.output⟩

private theorem algGate_valid_eq {F : Type} {n : Nat} (bound : Nat)
    (g : PNP.IdealProofSystem.AlgGate F n) :
    (algGateToArithGate g).valid bound = g.valid bound := by
  cases g <;> rfl

private theorem algGatesValid_eq {F : Type} {n : Nat} :
    ∀ (idx : Nat) (gs : List (PNP.IdealProofSystem.AlgGate F n)),
      ArithDAG.gatesValidFrom idx (gs.map algGateToArithGate) =
        PNP.IdealProofSystem.algGatesValid idx gs
  | _, [] => rfl
  | idx, g :: gs => by
      simp [PNP.IdealProofSystem.algGatesValid, ArithDAG.gatesValidFrom, algGate_valid_eq,
        algGatesValid_eq (idx + 1) gs]

private theorem arithGate_valid_eq {F : Type} {n : Nat} (bound : Nat) (g : ArithGate F n) :
    (arithGateToAlgGate g).valid bound = g.valid bound := by
  cases g <;> rfl

private theorem arithGatesValid_eq {F : Type} {n : Nat} :
    ∀ (idx : Nat) (gs : List (ArithGate F n)),
      PNP.IdealProofSystem.algGatesValid idx (gs.map arithGateToAlgGate) =
        ArithDAG.gatesValidFrom idx gs
  | _, [] => rfl
  | idx, g :: gs => by
      simp [PNP.IdealProofSystem.algGatesValid, ArithDAG.gatesValidFrom, arithGate_valid_eq,
        arithGatesValid_eq (idx + 1) gs]

private theorem evalWires_algGate_eq {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (ι : F →+* R) (x : Fin n → R) :
    ∀ (gs : List (PNP.IdealProofSystem.AlgGate F n)) (acc : List R),
      gs.foldl (fun vals g => vals ++ [(algGateToArithGate g).evalStep ι x vals]) acc =
        PNP.IdealProofSystem.evalAlgGates ι x acc gs
  | [], _ => rfl
  | g :: gs, acc => by
      have hg : (algGateToArithGate g).evalStep ι x acc =
          PNP.IdealProofSystem.evalAlgGate ι x acc g := by
        cases g <;> rfl
      rw [List.foldl_cons, PNP.IdealProofSystem.evalAlgGates, hg, evalWires_algGate_eq]

private theorem evalAlgGates_arithGate_eq {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (ι : F →+* R) (x : Fin n → R) :
    ∀ (gs : List (ArithGate F n)) (acc : List R),
      PNP.IdealProofSystem.evalAlgGates ι x acc (gs.map arithGateToAlgGate) =
        gs.foldl (fun vals g => vals ++ [g.evalStep ι x vals]) acc
  | [], _ => rfl
  | g :: gs, acc => by
      have hg : PNP.IdealProofSystem.evalAlgGate ι x acc (arithGateToAlgGate g) =
          g.evalStep ι x acc := by
        cases g <;> rfl
      rw [List.map_cons, PNP.IdealProofSystem.evalAlgGates, List.foldl_cons, hg,
        evalAlgGates_arithGate_eq]

private theorem degWires_algGate_eq {F : Type} {n : Nat} :
    ∀ (gs : List (PNP.IdealProofSystem.AlgGate F n)) (acc : List Nat),
      gs.foldl (fun ds g => ds ++ [(algGateToArithGate g).degStep ds]) acc =
        PNP.IdealProofSystem.evalGateDegs acc gs
  | [], _ => rfl
  | g :: gs, acc => by
      have hg : (algGateToArithGate g).degStep acc =
          PNP.IdealProofSystem.evalGateDeg acc g := by
        cases g <;> rfl
      rw [List.foldl_cons, PNP.IdealProofSystem.evalGateDegs, hg, degWires_algGate_eq]

private theorem evalGateDegs_arithGate_eq {F : Type} {n : Nat} :
    ∀ (gs : List (ArithGate F n)) (acc : List Nat),
      PNP.IdealProofSystem.evalGateDegs acc (gs.map arithGateToAlgGate) =
        gs.foldl (fun ds g => ds ++ [g.degStep ds]) acc
  | [], _ => rfl
  | g :: gs, acc => by
      have hg : PNP.IdealProofSystem.evalGateDeg acc (arithGateToAlgGate g) =
          g.degStep acc := by
        cases g <;> rfl
      rw [List.map_cons, PNP.IdealProofSystem.evalGateDegs, List.foldl_cons, hg,
        evalGateDegs_arithGate_eq]

/-- Exact equivalence between `algCircuitToArithDAG C` and `C : AlgCircuit F n`. -/
theorem algCircuitToArithDAG_spec {F : Type} [CommRing F] {n : Nat}
    (C : PNP.IdealProofSystem.AlgCircuit F n) :
    (C.WellFormed = true → (algCircuitToArithDAG C).WellFormed) ∧
    (algCircuitToArithDAG C).size = C.numGates ∧
    (algCircuitToArithDAG C).degree = C.formalDegree ∧
    (∀ {R : Type} [CommRing R] (ι : F →+* R) (x : Fin n → R),
      (algCircuitToArithDAG C).evalRing ι x = C.evalHom ι x) ∧
    (algCircuitToArithDAG C).toMvPoly = C.toMvPoly := by
  refine ⟨?_, by simp [algCircuitToArithDAG, ArithDAG.size, PNP.IdealProofSystem.AlgCircuit.numGates],
    ?_, ?_, ?_⟩
  · intro hwf
    simp only [PNP.IdealProofSystem.AlgCircuit.WellFormed, Bool.and_eq_true,
      decide_eq_true_eq] at hwf
    exact ⟨by simpa [algCircuitToArithDAG, algGatesValid_eq] using hwf.1,
      by simpa [algCircuitToArithDAG] using hwf.2⟩
  · simp [algCircuitToArithDAG, ArithDAG.degree, ArithDAG.degWires,
      PNP.IdealProofSystem.AlgCircuit.formalDegree, List.foldl_map, degWires_algGate_eq]
  · intro R _ ι x
    simp [algCircuitToArithDAG, ArithDAG.evalRing, ArithDAG.evalWires,
      PNP.IdealProofSystem.AlgCircuit.evalHom, List.foldl_map, evalWires_algGate_eq]
  · simp [ArithDAG.toMvPoly, PNP.IdealProofSystem.AlgCircuit.toMvPoly, ArithDAG.evalRing,
      ArithDAG.evalWires, PNP.IdealProofSystem.AlgCircuit.evalHom, algCircuitToArithDAG,
      List.foldl_map, evalWires_algGate_eq]

/-- Exact equivalence between `arithDAGToAlgCircuit C` and `C : ArithDAG F n`. -/
theorem arithDAGToAlgCircuit_spec {F : Type} [CommRing F] {n : Nat} (C : ArithDAG F n) :
    (C.WellFormed → (arithDAGToAlgCircuit C).WellFormed = true) ∧
    (arithDAGToAlgCircuit C).size = C.size + 1 ∧
    (arithDAGToAlgCircuit C).formalDegree = C.degree ∧
    (∀ {R : Type} [CommRing R] (ι : F →+* R) (x : Fin n → R),
      (arithDAGToAlgCircuit C).evalHom ι x = C.evalRing ι x) ∧
    (arithDAGToAlgCircuit C).toMvPoly = C.toMvPoly := by
  refine ⟨?_, by simp [arithDAGToAlgCircuit, PNP.IdealProofSystem.AlgCircuit.size, ArithDAG.size],
    ?_, ?_, ?_⟩
  · rintro ⟨hv, ho⟩
    simp [arithDAGToAlgCircuit, PNP.IdealProofSystem.AlgCircuit.WellFormed, arithGatesValid_eq,
      hv, ho]
  · simp [arithDAGToAlgCircuit, PNP.IdealProofSystem.AlgCircuit.formalDegree, ArithDAG.degree,
      ArithDAG.degWires, evalGateDegs_arithGate_eq]
  · intro R _ ι x
    simp [arithDAGToAlgCircuit, PNP.IdealProofSystem.AlgCircuit.evalHom, ArithDAG.evalRing,
      ArithDAG.evalWires, evalAlgGates_arithGate_eq]
  · simp [arithDAGToAlgCircuit, PNP.IdealProofSystem.AlgCircuit.toMvPoly, ArithDAG.toMvPoly,
      PNP.IdealProofSystem.AlgCircuit.evalHom, ArithDAG.evalRing, ArithDAG.evalWires,
      evalAlgGates_arithGate_eq]

-- Helper emitting a `GenAlgWire` into `ArithDAG` given wire mapping `wmap`.
private def emitGenWire {F : Type} {n : Nat} (wmap : List Nat) (gs : List (ArithGate F n)) :
    PNP.MonotoneAlgebraicCore.GenAlgWire F n → List (ArithGate F n) × Nat
  | .const c => emitArithGate gs (.const c)
  | .var i   => emitArithGate gs (.var i)
  | .gate k  => (gs, wmap.getD k 0)

private def emitGenGate {F : Type} [CommRing F] {n : Nat} (wmap : List Nat)
    (gs : List (ArithGate F n)) :
    PNP.MonotoneAlgebraicCore.GenAlgGate F n → List (ArithGate F n) × Nat
  | .neg w =>
      let (gs₁, uw) := emitGenWire wmap gs w
      let (gs₂, cm1) := emitArithGate gs₁ (.const (-1))
      emitArithGate gs₂ (.mul cm1 uw)
  | .add l r =>
      let (gs₁, ul) := emitGenWire wmap gs l
      let (gs₂, ur) := emitGenWire wmap gs₁ r
      emitArithGate gs₂ (.add ul ur)
  | .sub l r =>
      let (gs₁, ul) := emitGenWire wmap gs l
      let (gs₂, ur) := emitGenWire wmap gs₁ r
      let (gs₃, cm1) := emitArithGate gs₂ (.const (-1))
      let (gs₄, nr) := emitArithGate gs₃ (.mul cm1 ur)
      emitArithGate gs₄ (.add ul nr)
  | .mul l r =>
      let (gs₁, ul) := emitGenWire wmap gs l
      let (gs₂, ur) := emitGenWire wmap gs₁ r
      emitArithGate gs₂ (.mul ul ur)

private def emitGenGatesLoop {F : Type} [CommRing F] {n : Nat} :
    List (PNP.MonotoneAlgebraicCore.GenAlgGate F n) →
    List Nat → List (ArithGate F n) → List Nat × List (ArithGate F n)
  | [], wmap, gs => (wmap, gs)
  | g :: rest, wmap, gs =>
      let (gs', w') := emitGenGate wmap gs g
      emitGenGatesLoop rest (wmap ++ [w']) gs'

/-- Compile a `MonotoneAlgebraicCore.GenAlgCirc F n` into an equivalent `ArithDAG F n` of linear
size `≤ 5 * C.size + 1`. -/
def genAlgCircToArithDAG {F : Type} [CommRing F] {n : Nat}
    (C : PNP.MonotoneAlgebraicCore.GenAlgCirc F n) : ArithDAG F n :=
  let (wmap, gs₁) := emitGenGatesLoop C.gates [] []
  let (gs₂, out) := emitGenWire wmap gs₁ C.output
  ⟨gs₂, out⟩

private theorem emitGenWire_spec {F : Type} [CommRing F] {n : Nat}
    (wmap : List Nat) (gs : List (ArithGate F n))
    (w : PNP.MonotoneAlgebraicCore.GenAlgWire F n)
    (hval : ArithDAG.gatesValidFrom 0 gs = true)
    (hw : w.valid wmap.length = true)
    (hwmap : ∀ k < wmap.length, wmap.getD k 0 < gs.length) :
    ∃ ext : List (ArithGate F n),
      (emitGenWire wmap gs w).1 = gs ++ ext ∧
      ext.length ≤ 1 ∧
      (emitGenWire wmap gs w).2 < (emitGenWire wmap gs w).1.length ∧
      ArithDAG.gatesValidFrom 0 (emitGenWire wmap gs w).1 = true ∧
      ∀ {R : Type} [CommRing R] (φ : F →+* R) (x : Fin n → R) (gvals : List R),
        (∀ k < wmap.length,
          (ArithDAG.evalWires φ x gs).getD (wmap.getD k 0) 0 = gvals.getD k 0) →
        (ArithDAG.evalWires φ x (emitGenWire wmap gs w).1).getD
          (emitGenWire wmap gs w).2 0 =
          (w.mapConsts φ).eval x gvals := by
  cases w with
  | const c =>
      have hs := emitArithGate_spec gs (.const c) hval rfl
      refine ⟨[.const c], hs.eq_snoc, by simp, hs.out_lt, hs.valid, ?_⟩
      intro R _ φ x gvals _
      simp only [emitGenWire]
      rw [hs.eval_out φ x]
      rfl
  | var i =>
      have hs := emitArithGate_spec gs (.var i) hval rfl
      refine ⟨[.var i], hs.eq_snoc, by simp, hs.out_lt, hs.valid, ?_⟩
      intro R _ φ x gvals _
      simp only [emitGenWire]
      rw [hs.eval_out φ x]
      rfl
  | gate idx =>
      simp only [PNP.MonotoneAlgebraicCore.GenAlgWire.valid, decide_eq_true_eq] at hw
      refine ⟨[], by simp [emitGenWire], by simp, hwmap idx hw, hval, ?_⟩
      intro R _ φ x gvals hgvals
      exact hgvals idx hw

private theorem emitGenGate_spec {F : Type} [CommRing F] {n : Nat}
    (wmap : List Nat) (gs : List (ArithGate F n))
    (g : PNP.MonotoneAlgebraicCore.GenAlgGate F n)
    (hval : ArithDAG.gatesValidFrom 0 gs = true)
    (hg : g.valid wmap.length = true)
    (hwmap : ∀ k < wmap.length, wmap.getD k 0 < gs.length) :
    ∃ ext : List (ArithGate F n),
      (emitGenGate wmap gs g).1 = gs ++ ext ∧
      ext.length ≤ 5 ∧
      (emitGenGate wmap gs g).2 < (emitGenGate wmap gs g).1.length ∧
      ArithDAG.gatesValidFrom 0 (emitGenGate wmap gs g).1 = true ∧
      ∀ {R : Type} [CommRing R] (φ : F →+* R) (x : Fin n → R) (gvals : List R),
        (∀ k < wmap.length,
          (ArithDAG.evalWires φ x gs).getD (wmap.getD k 0) 0 = gvals.getD k 0) →
        (ArithDAG.evalWires φ x (emitGenGate wmap gs g).1).getD
          (emitGenGate wmap gs g).2 0 =
          (g.mapConsts φ).eval x gvals := by
  cases g with
  | neg w =>
      simp only [PNP.MonotoneAlgebraicCore.GenAlgGate.valid] at hg
      obtain ⟨e1, heq1, hsz1, hout1, hval1, hev1⟩ := emitGenWire_spec wmap gs w hval hg hwmap
      set gs1 := (emitGenWire wmap gs w).1
      set uw := (emitGenWire wmap gs w).2
      have hs2 := emitArithGate_spec gs1 (.const (-1)) hval1 rfl
      set gs2 := (emitArithGate gs1 (.const (-1))).1
      set cm1 := (emitArithGate gs1 (.const (-1))).2
      have hcm1_lt : cm1 < gs2.length := hs2.out_lt
      have hgs2_eq : gs2 = gs1 ++ [.const (-1)] := hs2.eq_snoc
      have huw_lt2 : uw < gs2.length := by rw [hs2.len_eq]; omega
      have hgm : (ArithGate.mul (F := F) (n := n) cm1 uw).valid gs2.length = true := by
        simp [ArithGate.valid, hcm1_lt, huw_lt2]
      have hs3 := emitArithGate_spec gs2 (.mul cm1 uw) hs2.valid hgm
      refine ⟨e1 ++ [.const (-1), .mul cm1 uw], ?_, ?_, hs3.out_lt, hs3.valid, ?_⟩
      · change (emitArithGate gs2 (.mul cm1 uw)).1 = gs ++ (e1 ++ [.const (-1), .mul cm1 uw])
        rw [hs3.eq_snoc, hgs2_eq, heq1]; simp [List.append_assoc]
      · simp; omega
      · intro R _ φ x gvals hgvals
        change (ArithDAG.evalWires φ x (emitArithGate gs2 (.mul cm1 uw)).1).getD
            (emitArithGate gs2 (.mul cm1 uw)).2 0 = _
        rw [hs3.eval_out φ x]
        simp only [ArithGate.evalStep, PNP.MonotoneAlgebraicCore.GenAlgGate.mapConsts,
          PNP.MonotoneAlgebraicCore.GenAlgGate.eval]
        have hcm1_ev : (ArithDAG.evalWires φ x gs2).getD cm1 0 = φ (-1) := by
          simpa [ArithGate.evalStep] using hs2.eval_out φ x
        have huw_ev : (ArithDAG.evalWires φ x gs2).getD uw 0 =
            (w.mapConsts φ).eval x gvals := by
          have := hs2.eval_old φ x uw hout1
          change (ArithDAG.evalWires φ x gs2).getD uw 0 =
            (ArithDAG.evalWires φ x gs1).getD uw 0 at this
          rw [this]
          exact hev1 φ x gvals hgvals
        rw [hcm1_ev, huw_ev, map_neg, map_one, neg_mul, one_mul]
  | add l r =>
      simp only [PNP.MonotoneAlgebraicCore.GenAlgGate.valid, Bool.and_eq_true] at hg
      obtain ⟨e1, heq1, hsz1, hout1, hval1, hev1⟩ := emitGenWire_spec wmap gs l hval hg.1 hwmap
      set gs1 := (emitGenWire wmap gs l).1
      set ul := (emitGenWire wmap gs l).2
      have hwmap1 : ∀ k < wmap.length, wmap.getD k 0 < gs1.length := fun k hk => by
        rw [heq1, List.length_append]; exact Nat.lt_of_lt_of_le (hwmap k hk) (Nat.le_add_right _ _)
      obtain ⟨e2, heq2, hsz2, hout2, hval2, hev2⟩ := emitGenWire_spec wmap gs1 r hval1 hg.2 hwmap1
      set gs2 := (emitGenWire wmap gs1 r).1
      set ur := (emitGenWire wmap gs1 r).2
      have hur_lt2 : ur < gs2.length := hout2
      have hul_lt2 : ul < gs2.length := by rw [heq2, List.length_append]; omega
      have hga : (ArithGate.add (F := F) (n := n) ul ur).valid gs2.length = true := by
        simp [ArithGate.valid, hul_lt2, hur_lt2]
      have hs3 := emitArithGate_spec gs2 (.add ul ur) hval2 hga
      refine ⟨e1 ++ e2 ++ [.add ul ur], ?_, ?_, hs3.out_lt, hs3.valid, ?_⟩
      · change (emitArithGate gs2 (.add ul ur)).1 = gs ++ (e1 ++ e2 ++ [.add ul ur])
        rw [hs3.eq_snoc, heq2, heq1]; simp [List.append_assoc]
      · simp; omega
      · intro R _ φ x gvals hgvals
        change (ArithDAG.evalWires φ x (emitArithGate gs2 (.add ul ur)).1).getD
            (emitArithGate gs2 (.add ul ur)).2 0 = _
        rw [hs3.eval_out φ x]
        simp only [ArithGate.evalStep, PNP.MonotoneAlgebraicCore.GenAlgGate.mapConsts,
          PNP.MonotoneAlgebraicCore.GenAlgGate.eval]
        have hul_ev : (ArithDAG.evalWires φ x gs2).getD ul 0 =
            (l.mapConsts φ).eval x gvals := by
          rw [heq2, evalWires_getD_append_left φ x gs1 e2 hout1]
          exact hev1 φ x gvals hgvals
        have hgvals1 : ∀ k < wmap.length,
            (ArithDAG.evalWires φ x gs1).getD (wmap.getD k 0) 0 = gvals.getD k 0 := fun k hk => by
          rw [heq1, evalWires_getD_append_left φ x gs e1 (hwmap k hk)]
          exact hgvals k hk
        have hur_ev : (ArithDAG.evalWires φ x gs2).getD ur 0 =
            (r.mapConsts φ).eval x gvals := hev2 φ x gvals hgvals1
        rw [hul_ev, hur_ev]
  | sub l r =>
      simp only [PNP.MonotoneAlgebraicCore.GenAlgGate.valid, Bool.and_eq_true] at hg
      obtain ⟨e1, heq1, hsz1, hout1, hval1, hev1⟩ := emitGenWire_spec wmap gs l hval hg.1 hwmap
      set gs1 := (emitGenWire wmap gs l).1
      set ul := (emitGenWire wmap gs l).2
      have hwmap1 : ∀ k < wmap.length, wmap.getD k 0 < gs1.length := fun k hk => by
        rw [heq1, List.length_append]; exact Nat.lt_of_lt_of_le (hwmap k hk) (Nat.le_add_right _ _)
      obtain ⟨e2, heq2, hsz2, hout2, hval2, hev2⟩ := emitGenWire_spec wmap gs1 r hval1 hg.2 hwmap1
      set gs2 := (emitGenWire wmap gs1 r).1
      set ur := (emitGenWire wmap gs1 r).2
      have hs3 := emitArithGate_spec gs2 (.const (-1)) hval2 rfl
      set gs3 := (emitArithGate gs2 (.const (-1))).1
      set cm1 := (emitArithGate gs2 (.const (-1))).2
      have hcm1_lt3 : cm1 < gs3.length := hs3.out_lt
      have hgs3_eq : gs3 = gs2 ++ [.const (-1)] := hs3.eq_snoc
      have hur_lt3 : ur < gs3.length := by rw [hs3.len_eq]; omega
      have hgm : (ArithGate.mul (F := F) (n := n) cm1 ur).valid gs3.length = true := by
        simp [ArithGate.valid, hcm1_lt3, hur_lt3]
      have hs4 := emitArithGate_spec gs3 (.mul cm1 ur) hs3.valid hgm
      set gs4 := (emitArithGate gs3 (.mul cm1 ur)).1
      set nr := (emitArithGate gs3 (.mul cm1 ur)).2
      have hnr_lt4 : nr < gs4.length := hs4.out_lt
      have hgs4_eq : gs4 = gs3 ++ [.mul cm1 ur] := hs4.eq_snoc
      have hul_lt2 : ul < gs2.length := by rw [heq2, List.length_append]; omega
      have hul_lt3 : ul < gs3.length := by rw [hs3.len_eq]; omega
      have hul_lt4 : ul < gs4.length := by rw [hs4.len_eq]; omega
      have hga : (ArithGate.add (F := F) (n := n) ul nr).valid gs4.length = true := by
        simp [ArithGate.valid, hul_lt4, hnr_lt4]
      have hs5 := emitArithGate_spec gs4 (.add ul nr) hs4.valid hga
      refine ⟨e1 ++ e2 ++ [.const (-1), .mul cm1 ur, .add ul nr], ?_, ?_, hs5.out_lt,
        hs5.valid, ?_⟩
      · change (emitArithGate gs4 (.add ul nr)).1 =
          gs ++ (e1 ++ e2 ++ [.const (-1), .mul cm1 ur, .add ul nr])
        rw [hs5.eq_snoc, hgs4_eq, hgs3_eq, heq2, heq1]; simp [List.append_assoc]
      · simp; omega
      · intro R _ φ x gvals hgvals
        change (ArithDAG.evalWires φ x (emitArithGate gs4 (.add ul nr)).1).getD
            (emitArithGate gs4 (.add ul nr)).2 0 = _
        rw [hs5.eval_out φ x]
        simp only [ArithGate.evalStep, PNP.MonotoneAlgebraicCore.GenAlgGate.mapConsts,
          PNP.MonotoneAlgebraicCore.GenAlgGate.eval]
        have hgvals1 : ∀ k < wmap.length,
            (ArithDAG.evalWires φ x gs1).getD (wmap.getD k 0) 0 = gvals.getD k 0 := fun k hk => by
          rw [heq1, evalWires_getD_append_left φ x gs e1 (hwmap k hk)]
          exact hgvals k hk
        have hul_ev : (ArithDAG.evalWires φ x gs4).getD ul 0 =
            (l.mapConsts φ).eval x gvals := by
          have h4 := hs4.eval_old φ x ul hul_lt3
          have h3 := hs3.eval_old φ x ul hul_lt2
          change (ArithDAG.evalWires φ x gs4).getD ul 0 =
            (ArithDAG.evalWires φ x gs3).getD ul 0 at h4
          change (ArithDAG.evalWires φ x gs3).getD ul 0 =
            (ArithDAG.evalWires φ x gs2).getD ul 0 at h3
          rw [h4, h3, heq2, evalWires_getD_append_left φ x gs1 e2 hout1]
          exact hev1 φ x gvals hgvals
        have hnr_ev : (ArithDAG.evalWires φ x gs4).getD nr 0 =
            -((r.mapConsts φ).eval x gvals) := by
          have h4 : (ArithDAG.evalWires φ x gs4).getD nr 0 =
              (ArithDAG.evalWires φ x gs3).getD cm1 0 * (ArithDAG.evalWires φ x gs3).getD ur 0 := by
            simpa [ArithGate.evalStep] using hs4.eval_out φ x
          have h3 : (ArithDAG.evalWires φ x gs3).getD cm1 0 = φ (-1) := by
            simpa [ArithGate.evalStep] using hs3.eval_out φ x
          have h3o : (ArithDAG.evalWires φ x gs3).getD ur 0 =
              (ArithDAG.evalWires φ x gs2).getD ur 0 := by
            simpa using hs3.eval_old φ x ur hout2
          rw [h4, h3, h3o, map_neg, map_one, neg_mul, one_mul]
          congr 1
          exact hev2 φ x gvals hgvals1
        rw [hul_ev, hnr_ev, sub_eq_add_neg]
  | mul l r =>
      simp only [PNP.MonotoneAlgebraicCore.GenAlgGate.valid, Bool.and_eq_true] at hg
      obtain ⟨e1, heq1, hsz1, hout1, hval1, hev1⟩ := emitGenWire_spec wmap gs l hval hg.1 hwmap
      set gs1 := (emitGenWire wmap gs l).1
      set ul := (emitGenWire wmap gs l).2
      have hwmap1 : ∀ k < wmap.length, wmap.getD k 0 < gs1.length := fun k hk => by
        rw [heq1, List.length_append]; exact Nat.lt_of_lt_of_le (hwmap k hk) (Nat.le_add_right _ _)
      obtain ⟨e2, heq2, hsz2, hout2, hval2, hev2⟩ := emitGenWire_spec wmap gs1 r hval1 hg.2 hwmap1
      set gs2 := (emitGenWire wmap gs1 r).1
      set ur := (emitGenWire wmap gs1 r).2
      have hur_lt2 : ur < gs2.length := hout2
      have hul_lt2 : ul < gs2.length := by rw [heq2, List.length_append]; omega
      have hgm : (ArithGate.mul (F := F) (n := n) ul ur).valid gs2.length = true := by
        simp [ArithGate.valid, hul_lt2, hur_lt2]
      have hs3 := emitArithGate_spec gs2 (.mul ul ur) hval2 hgm
      refine ⟨e1 ++ e2 ++ [.mul ul ur], ?_, ?_, hs3.out_lt, hs3.valid, ?_⟩
      · change (emitArithGate gs2 (.mul ul ur)).1 = gs ++ (e1 ++ e2 ++ [.mul ul ur])
        rw [hs3.eq_snoc, heq2, heq1]; simp [List.append_assoc]
      · simp; omega
      · intro R _ φ x gvals hgvals
        change (ArithDAG.evalWires φ x (emitArithGate gs2 (.mul ul ur)).1).getD
            (emitArithGate gs2 (.mul ul ur)).2 0 = _
        rw [hs3.eval_out φ x]
        simp only [ArithGate.evalStep, PNP.MonotoneAlgebraicCore.GenAlgGate.mapConsts,
          PNP.MonotoneAlgebraicCore.GenAlgGate.eval]
        have hul_ev : (ArithDAG.evalWires φ x gs2).getD ul 0 =
            (l.mapConsts φ).eval x gvals := by
          rw [heq2, evalWires_getD_append_left φ x gs1 e2 hout1]
          exact hev1 φ x gvals hgvals
        have hgvals1 : ∀ k < wmap.length,
            (ArithDAG.evalWires φ x gs1).getD (wmap.getD k 0) 0 = gvals.getD k 0 := fun k hk => by
          rw [heq1, evalWires_getD_append_left φ x gs e1 (hwmap k hk)]
          exact hgvals k hk
        have hur_ev : (ArithDAG.evalWires φ x gs2).getD ur 0 =
            (r.mapConsts φ).eval x gvals := hev2 φ x gvals hgvals1
        rw [hul_ev, hur_ev]

private theorem emitGenGatesLoop_spec {F : Type} [CommRing F] {n : Nat}
    (rest : List (PNP.MonotoneAlgebraicCore.GenAlgGate F n)) :
    ∀ (wmap : List Nat) (gs : List (ArithGate F n)),
      ArithDAG.gatesValidFrom 0 gs = true →
      (∀ k < wmap.length, wmap.getD k 0 < gs.length) →
      (∀ (i : Nat) (hi : i < rest.length), rest[i].valid (wmap.length + i) = true) →
      ∃ (wext : List Nat) (gext : List (ArithGate F n)),
        (emitGenGatesLoop rest wmap gs).1 = wmap ++ wext ∧
        wext.length = rest.length ∧
        (emitGenGatesLoop rest wmap gs).2 = gs ++ gext ∧
        gext.length ≤ 5 * rest.length ∧
        ArithDAG.gatesValidFrom 0 (emitGenGatesLoop rest wmap gs).2 = true ∧
        (∀ k < (emitGenGatesLoop rest wmap gs).1.length,
          (emitGenGatesLoop rest wmap gs).1.getD k 0 < (emitGenGatesLoop rest wmap gs).2.length) ∧
        ∀ {R : Type} [CommRing R] (φ : F →+* R) (x : Fin n → R) (gvals : List R),
          gvals.length = wmap.length →
          (∀ k < wmap.length,
            (ArithDAG.evalWires φ x gs).getD (wmap.getD k 0) 0 = gvals.getD k 0) →
          ∀ k < (emitGenGatesLoop rest wmap gs).1.length,
            (ArithDAG.evalWires φ x (emitGenGatesLoop rest wmap gs).2).getD
              ((emitGenGatesLoop rest wmap gs).1.getD k 0) 0 =
              (PNP.MonotoneAlgebraicCore.evalGenAlgGates x
                (rest.map (PNP.MonotoneAlgebraicCore.GenAlgGate.mapConsts φ)) gvals).getD k 0 := by
  induction rest with
  | nil =>
      intro wmap gs hval hwmap _
      refine ⟨[], [], by simp [emitGenGatesLoop], rfl, by simp [emitGenGatesLoop], by simp,
        hval, hwmap, ?_⟩
      intro R _ φ x gvals _ hgvals k hk
      simpa [emitGenGatesLoop, PNP.MonotoneAlgebraicCore.evalGenAlgGates] using hgvals k hk
  | cons g rest ih =>
      intro wmap gs hval hwmap hrest
      have hg_val : g.valid wmap.length = true := by
        have hg0 : g.valid (wmap.length + 0) = true := hrest 0 (by simp)
        simpa using hg0
      obtain ⟨e1, heq1, hsz1, hout1, hval1, hev1⟩ := emitGenGate_spec wmap gs g hval hg_val hwmap
      set gs1 := (emitGenGate wmap gs g).1
      set w1 := (emitGenGate wmap gs g).2
      have hwmap1 : ∀ k < (wmap ++ [w1]).length, (wmap ++ [w1]).getD k 0 < gs1.length := by
        intro k hk
        rw [List.length_append, List.length_singleton] at hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · rw [getD_append_left' wmap [w1] 0 hlt, heq1, List.length_append]
          exact Nat.lt_of_lt_of_le (hwmap k hlt) (Nat.le_add_right _ _)
        · rw [getD_snoc_self']; exact hout1
      have hrest1 : ∀ (i : Nat) (hi : i < rest.length),
          rest[i].valid ((wmap ++ [w1]).length + i) = true := by
        intro i hi
        rw [List.length_append, List.length_singleton, Nat.add_assoc, Nat.add_comm 1 i,
          ← Nat.add_assoc]
        exact hrest (i + 1) (Nat.succ_lt_succ hi)
      obtain ⟨wext, gext, hw_eq, hw_len, hg_eq, hg_len, hval2, hwmap2, hev2⟩ :=
        ih (wmap ++ [w1]) gs1 hval1 hwmap1 hrest1
      refine ⟨w1 :: wext, e1 ++ gext, ?_, ?_, ?_, ?_, hval2, hwmap2, ?_⟩
      · simpa [emitGenGatesLoop, List.append_assoc] using hw_eq
      · simp [hw_len]
      · change (emitGenGatesLoop rest (wmap ++ [w1]) gs1).2 = gs ++ (e1 ++ gext)
        rw [hg_eq, heq1, List.append_assoc]
      · simp only [List.length_append, List.length_cons]
        omega
      · intro R _ φ x gvals hlen_g hgvals k hk
        let v1 : R := (g.mapConsts φ).eval x gvals
        have hlen_g1 : (gvals ++ [v1]).length = (wmap ++ [w1]).length := by simp [hlen_g]
        have hgvals1 : ∀ j < (wmap ++ [w1]).length,
            (ArithDAG.evalWires φ x gs1).getD ((wmap ++ [w1]).getD j 0) 0 =
              (gvals ++ [v1]).getD j 0 := by
          intro j hj
          rw [List.length_append, List.length_singleton] at hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · rw [getD_append_left' wmap [w1] 0 hlt,
              getD_append_left' gvals [v1] 0 (hlen_g ▸ hlt),
              heq1, evalWires_getD_append_left φ x gs e1 (hwmap j hlt)]
            exact hgvals j hlt
          · rw [getD_snoc_self', ← hlen_g, getD_snoc_self']
            exact hev1 φ x gvals hgvals
        have h2 := hev2 φ x (gvals ++ [v1]) hlen_g1 hgvals1 k (by simpa [emitGenGatesLoop] using hk)
        simpa [emitGenGatesLoop, PNP.MonotoneAlgebraicCore.evalGenAlgGates, List.map_cons, v1] using h2

/-- Equivalence theorem for `genAlgCircToArithDAG`: preserves `WellFormed`, increases gate
count by at most `5 * C.size + 1`, and preserves ring/polynomial evaluation via `mapConsts`. -/
theorem genAlgCircToArithDAG_spec {F : Type} [CommRing F] {n : Nat}
    (C : PNP.MonotoneAlgebraicCore.GenAlgCirc F n) (hWF : C.WellFormed) :
    (genAlgCircToArithDAG C).WellFormed ∧
    (genAlgCircToArithDAG C).size ≤ 5 * C.size + 1 ∧
    ∀ {R : Type} [CommRing R] (φ : F →+* R) (x : Fin n → R),
      (genAlgCircToArithDAG C).evalRing φ x =
        PNP.MonotoneAlgebraicCore.evalGen (C.mapConsts φ) x := by
  have hloop := emitGenGatesLoop_spec C.gates [] [] rfl (fun _ hk => by simp at hk) (by
    intro i hi; simpa using hWF.2 i hi)
  obtain ⟨wext, gext, hw_eq, hw_len, hg_eq, hg_len, hval1, hwmap1, hev1⟩ := hloop
  set wmap := (emitGenGatesLoop C.gates [] []).1
  set gs1 := (emitGenGatesLoop C.gates [] []).2
  have hw_out : C.output.valid wmap.length = true := by
    simpa [wmap, hw_eq, hw_len] using hWF.1
  obtain ⟨e2, heq2, hsz2, hout2, hval2, hev2⟩ :=
    emitGenWire_spec wmap gs1 C.output hval1 hw_out hwmap1
  refine ⟨⟨hval2, hout2⟩, ?_, ?_⟩
  · change (emitGenWire wmap gs1 C.output).1.length ≤ 5 * C.gates.length + 1
    rw [heq2, hg_eq, List.length_append, List.length_append, List.length_nil, Nat.zero_add]
    omega
  · intro R _ φ x
    change (ArithDAG.evalWires φ x (emitGenWire wmap gs1 C.output).1).getD
        (emitGenWire wmap gs1 C.output).2 0 =
      (C.output.mapConsts φ).eval x
        (PNP.MonotoneAlgebraicCore.evalGenAlgGates x
          (C.gates.map (PNP.MonotoneAlgebraicCore.GenAlgGate.mapConsts φ)) [])
    exact hev2 φ x (PNP.MonotoneAlgebraicCore.evalGenAlgGates x
      (C.gates.map (PNP.MonotoneAlgebraicCore.GenAlgGate.mapConsts φ)) []) fun k hk =>
      hev1 φ x [] rfl (fun _ h0 => by simp at h0) k hk

/-! ## Section 2: Homogeneous Arithmetic DAGs (`HomogArithDAG`) -/

/-- Gate in a homogeneous arithmetic DAG (`HomogArithDAG F n`). Every gate computes a
homogeneous polynomial of its syntactic degree: `zero d` (`0` of degree `d`), `const c`
(degree `0`), `var i` (degree `1`), scalar multiplication `smul c u`, equal-degree `add u w`,
and positive-degree `mul u w` (`1 ≤ deg u` and `1 ≤ deg w`). -/
inductive HomogGate (F : Type) (n : Nat) where
  | zero  : Nat → HomogGate F n
  | const : F → HomogGate F n
  | var   : Fin n → HomogGate F n
  | smul  : F → Nat → HomogGate F n
  | add   : Nat → Nat → HomogGate F n
  | mul   : Nat → Nat → HomogGate F n
  deriving DecidableEq

namespace HomogGate

/-- Syntactic degree assigned to a `HomogGate` given prior gate degrees `degs`. -/
def degStep {F : Type} {n : Nat} (degs : List Nat) : HomogGate F n → Nat
  | .zero d   => d
  | .const _  => 0
  | .var _    => 1
  | .smul _ u => degs.getD u 0
  | .add u _  => degs.getD u 0
  | .mul u w  => degs.getD u 0 + degs.getD w 0

/-- Acyclicity and homogeneity validity check for a `HomogGate` at position `degs.length`. -/
def valid {F : Type} {n : Nat} (degs : List Nat) : HomogGate F n → Bool
  | .zero _   => true
  | .const _  => true
  | .var _    => true
  | .smul _ u => decide (u < degs.length)
  | .add u w  =>
      decide (u < degs.length) && decide (w < degs.length) &&
        decide (degs.getD u 0 = degs.getD w 0)
  | .mul u w  =>
      decide (u < degs.length) && decide (w < degs.length) &&
        decide (1 ≤ degs.getD u 0) && decide (1 ≤ degs.getD w 0)

/-- Evaluate one `HomogGate` in an `MvPolynomial (Fin n) F` list (or any `F`-algebra). -/
noncomputable def evalPolyStep {F : Type} [CommSemiring F] {n : Nat}
    (vals : List (MvPolynomial (Fin n) F)) : HomogGate F n → MvPolynomial (Fin n) F
  | .zero _   => 0
  | .const c  => MvPolynomial.C c
  | .var i    => MvPolynomial.X i
  | .smul c u => MvPolynomial.C c * vals.getD u 0
  | .add u w  => vals.getD u 0 + vals.getD w 0
  | .mul u w  => vals.getD u 0 * vals.getD w 0

end HomogGate

/-- Directed acyclic homogeneous arithmetic circuit over `F` in `n` variables. -/
structure HomogArithDAG (F : Type) (n : Nat) where
  gates  : List (HomogGate F n)
  output : Nat
  deriving DecidableEq

namespace HomogArithDAG

/-- Sequential syntactic degrees starting from an initial degree prefix `degs`. -/
def degWiresFrom {F : Type} {n : Nat} (degs : List Nat) (gs : List (HomogGate F n)) :
    List Nat :=
  gs.foldl (fun ds g => ds ++ [g.degStep ds]) degs

/-- Sequential syntactic degrees of all gates in `gs`. -/
def degWires {F : Type} {n : Nat} (gs : List (HomogGate F n)) : List Nat :=
  degWiresFrom [] gs

/-- Sequential homogeneity and acyclicity check starting from prefix `degs`. -/
def gatesValidFrom {F : Type} {n : Nat} : List Nat → List (HomogGate F n) → Bool
  | _, [] => true
  | degs, g :: gs => g.valid degs && gatesValidFrom (degs ++ [g.degStep degs]) gs

/-- Well-formedness of a `HomogArithDAG`: every gate is locally valid and homogeneous, and
`output < gates.length`. -/
def WellFormed {F : Type} {n : Nat} (C : HomogArithDAG F n) : Bool :=
  gatesValidFrom [] C.gates && decide (C.output < C.gates.length)

/-- Gate count of a `HomogArithDAG`. -/
def size {F : Type} {n : Nat} (C : HomogArithDAG F n) : Nat :=
  C.gates.length

/-- Syntactic degree of wire `u` in `C : HomogArithDAG F n`. -/
def gateDeg {F : Type} {n : Nat} (C : HomogArithDAG F n) (u : Nat) : Nat :=
  (degWires C.gates).getD u 0

/-- Syntactic degree of the output gate of `C`. -/
def degree {F : Type} {n : Nat} (C : HomogArithDAG F n) : Nat :=
  C.gateDeg C.output

/-- Sequential polynomial evaluation of a `HomogGate` list from initial prefix `vals`. -/
noncomputable def polyWiresFrom {F : Type} [CommSemiring F] {n : Nat}
    (vals : List (MvPolynomial (Fin n) F)) (gs : List (HomogGate F n)) :
    List (MvPolynomial (Fin n) F) :=
  gs.foldl (fun vs g => vs ++ [g.evalPolyStep vs]) vals

/-- Sequential `MvPolynomial` evaluation of all wires in `gs`. -/
noncomputable def polyWires {F : Type} [CommSemiring F] {n : Nat}
    (gs : List (HomogGate F n)) : List (MvPolynomial (Fin n) F) :=
  polyWiresFrom [] gs

/-- Formal polynomial computed at wire `u` of `C : HomogArithDAG F n`. -/
noncomputable def wirePoly {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (u : Nat) : MvPolynomial (Fin n) F :=
  (polyWires C.gates).getD u 0

/-- Formal polynomial computed at the output wire of `C`. -/
noncomputable def toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) : MvPolynomial (Fin n) F :=
  C.wirePoly C.output

/-- Length of `degWiresFrom degs gs`. -/
@[simp] theorem degWiresFrom_length {F : Type} {n : Nat} (degs : List Nat)
    (gs : List (HomogGate F n)) :
    (degWiresFrom degs gs).length = degs.length + gs.length :=
  foldl_snoc_len HomogGate.degStep gs degs

/-- Length of `degWires gs`. -/
@[simp] theorem degWires_length {F : Type} {n : Nat} (gs : List (HomogGate F n)) :
    (degWires gs).length = gs.length := by
  simp [degWires]

/-- Length of `polyWiresFrom vals gs`. -/
@[simp] theorem polyWiresFrom_length {F : Type} [CommSemiring F] {n : Nat}
    (vals : List (MvPolynomial (Fin n) F)) (gs : List (HomogGate F n)) :
    (polyWiresFrom vals gs).length = vals.length + gs.length :=
  foldl_snoc_len HomogGate.evalPolyStep gs vals

/-- Length of `polyWires gs`. -/
@[simp] theorem polyWires_length {F : Type} [CommSemiring F] {n : Nat}
    (gs : List (HomogGate F n)) :
    (polyWires gs).length = gs.length := by
  simp [polyWires]

/-- `degWiresFrom` distributes over append. -/
theorem degWiresFrom_append {F : Type} {n : Nat} (degs : List Nat)
    (gs₁ gs₂ : List (HomogGate F n)) :
    degWiresFrom degs (gs₁ ++ gs₂) = degWiresFrom (degWiresFrom degs gs₁) gs₂ := by
  unfold degWiresFrom; rw [List.foldl_append]

/-- `polyWiresFrom` distributes over append. -/
theorem polyWiresFrom_append {F : Type} [CommSemiring F] {n : Nat}
    (vals : List (MvPolynomial (Fin n) F)) (gs₁ gs₂ : List (HomogGate F n)) :
    polyWiresFrom vals (gs₁ ++ gs₂) = polyWiresFrom (polyWiresFrom vals gs₁) gs₂ := by
  unfold polyWiresFrom; rw [List.foldl_append]

/-- `gatesValidFrom` distributes over append. -/
theorem gatesValidFrom_append {F : Type} {n : Nat} :
    ∀ (gs₁ gs₂ : List (HomogGate F n)) (degs : List Nat),
      gatesValidFrom degs (gs₁ ++ gs₂) =
        (gatesValidFrom degs gs₁ && gatesValidFrom (degWiresFrom degs gs₁) gs₂)
  | [], gs₂, degs => by simp [gatesValidFrom, degWiresFrom]
  | g :: gs₁, gs₂, degs => by
      simp only [List.cons_append, gatesValidFrom, degWiresFrom, List.foldl_cons,
        Bool.and_assoc]
      congr 1
      exact gatesValidFrom_append gs₁ gs₂ (degs ++ [g.degStep degs])

/-- Prefix wire preservation for `degWires` under `++`. -/
theorem degWires_getD_append_left {F : Type} {n : Nat}
    (gs₁ gs₂ : List (HomogGate F n)) {u : Nat} (hu : u < gs₁.length) :
    (degWires (gs₁ ++ gs₂)).getD u 0 = (degWires gs₁).getD u 0 := by
  unfold degWires degWiresFrom
  rw [List.foldl_append]
  obtain ⟨ext, hext⟩ := foldl_snoc_prefix_ext HomogGate.degStep gs₂
    (gs₁.foldl (fun ds g => ds ++ [g.degStep ds]) [])
  rw [hext, getD_append_left']
  rw [show (gs₁.foldl (fun ds g => ds ++ [g.degStep ds]) []).length = gs₁.length by
    rw [foldl_snoc_len, List.length_nil, Nat.zero_add]]
  exact hu

/-- Prefix wire preservation for `polyWires` under `++`. -/
theorem polyWires_getD_append_left {F : Type} [CommSemiring F] {n : Nat}
    (gs₁ gs₂ : List (HomogGate F n)) {u : Nat} (hu : u < gs₁.length) :
    (polyWires (gs₁ ++ gs₂)).getD u 0 = (polyWires gs₁).getD u 0 := by
  unfold polyWires polyWiresFrom
  rw [List.foldl_append]
  obtain ⟨ext, hext⟩ := foldl_snoc_prefix_ext HomogGate.evalPolyStep gs₂
    (gs₁.foldl (fun vs g => vs ++ [g.evalPolyStep vs]) [])
  rw [hext, getD_append_left']
  rw [show (gs₁.foldl (fun vs g => vs ++ [g.evalPolyStep vs]) []).length = gs₁.length by
    rw [foldl_snoc_len, List.length_nil, Nat.zero_add]]
  exact hu

/-- Homogeneity invariant for `HomogArithDAG`: every wire `u < C.gates.length` in a well-formed
`HomogArithDAG` computes an `MvPolynomial.IsHomogeneous` polynomial of exact degree `C.gateDeg u`. -/
theorem wirePoly_isHomogeneous {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (hval : gatesValidFrom [] C.gates = true) :
    ∀ u < C.gates.length, (C.wirePoly u).IsHomogeneous (C.gateDeg u) := by
  suffices h : ∀ (gs : List (HomogGate F n)), gatesValidFrom [] gs = true →
      ∀ u < gs.length, ((polyWires gs).getD u 0).IsHomogeneous ((degWires gs).getD u 0) from
    h C.gates hval
  intro gs
  induction gs using List.reverseRecOn with
  | nil => intro _ u hu; cases hu
  | append_singleton gs g ih =>
      intro hvg
      rw [gatesValidFrom_append] at hvg
      simp only [Bool.and_eq_true, gatesValidFrom, Bool.and_true] at hvg
      obtain ⟨hval_gs, hg_val⟩ := hvg
      have hdg_prefix : degWiresFrom [] gs = degWires gs := rfl
      rw [hdg_prefix] at hg_val
      have ih' := ih hval_gs
      have hdg_snoc : degWires (gs ++ [g]) = degWires gs ++ [g.degStep (degWires gs)] := by
        simp [degWires, degWiresFrom]
      have hpl_snoc : polyWires (gs ++ [g]) =
          polyWires gs ++ [g.evalPolyStep (polyWires gs)] := by
        simp [polyWires, polyWiresFrom]
      intro u hu
      rw [List.length_append, List.length_singleton] at hu
      rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
      · rw [polyWires_getD_append_left gs [g] hlt, degWires_getD_append_left gs [g] hlt]
        exact ih' u hlt
      · rw [hpl_snoc, hdg_snoc, ← polyWires_length gs, getD_snoc_self',
          polyWires_length gs, ← degWires_length gs, getD_snoc_self']
        cases g with
        | zero d =>
            simpa [HomogGate.evalPolyStep, HomogGate.degStep] using
              MvPolynomial.isHomogeneous_zero (Fin n) F d
        | const c =>
            simpa [HomogGate.evalPolyStep, HomogGate.degStep] using
              MvPolynomial.isHomogeneous_C (σ := Fin n) c
        | var i =>
            simpa [HomogGate.evalPolyStep, HomogGate.degStep] using
              MvPolynomial.isHomogeneous_X F i
        | smul c a =>
            simp only [HomogGate.valid, degWires_length, decide_eq_true_eq] at hg_val
            simpa [HomogGate.evalPolyStep, HomogGate.degStep] using (ih' a hg_val).C_mul c
        | add a b =>
            simp only [HomogGate.valid, degWires_length, Bool.and_eq_true,
              decide_eq_true_eq] at hg_val
            rcases hg_val with ⟨⟨ha, hb⟩, hab⟩
            simpa [HomogGate.evalPolyStep, HomogGate.degStep, hab] using
              (ih' a ha).add (hab ▸ ih' b hb)
        | mul a b =>
            simp only [HomogGate.valid, degWires_length, Bool.and_eq_true,
              decide_eq_true_eq] at hg_val
            rcases hg_val with ⟨⟨⟨ha, hb⟩, _⟩, _⟩
            simpa [HomogGate.evalPolyStep, HomogGate.degStep] using (ih' a ha).mul (ih' b hb)

/-- Output homogeneity corollary for a well-formed `HomogArithDAG`. -/
theorem toMvPoly_isHomogeneous {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (hWF : C.WellFormed = true) :
    C.toMvPoly.IsHomogeneous C.degree := by
  simp only [WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF
  exact wirePoly_isHomogeneous C hWF.1 C.output hWF.2

/-- Append one `HomogGate` to a `HomogArithDAG` gate list. -/
def emitGate {F : Type} {n : Nat} (gs : List (HomogGate F n)) (g : HomogGate F n) :
    List (HomogGate F n) × Nat :=
  (gs ++ [g], gs.length)

/-- Soundness record for appending one `HomogGate`. -/
structure EmitHomogSpec {F : Type} [CommSemiring F] {n : Nat}
    (gs : List (HomogGate F n)) (g : HomogGate F n) : Prop where
  eq_snoc  : (emitGate gs g).1 = gs ++ [g]
  len_eq   : (emitGate gs g).1.length = gs.length + 1
  out_eq   : (emitGate gs g).2 = gs.length
  out_lt   : (emitGate gs g).2 < (emitGate gs g).1.length
  valid    : gatesValidFrom [] (emitGate gs g).1 = true
  deg_old  : ∀ u < gs.length,
    (degWires (emitGate gs g).1).getD u 0 = (degWires gs).getD u 0
  deg_out  : (degWires (emitGate gs g).1).getD (emitGate gs g).2 0 = g.degStep (degWires gs)
  poly_old : ∀ u < gs.length,
    (polyWires (emitGate gs g).1).getD u 0 = (polyWires gs).getD u 0
  poly_out : (polyWires (emitGate gs g).1).getD (emitGate gs g).2 0 =
    g.evalPolyStep (polyWires gs)

/-- Soundness lemma for `HomogArithDAG.emitGate`. -/
theorem emitGate_spec {F : Type} [CommSemiring F] {n : Nat}
    (gs : List (HomogGate F n)) (g : HomogGate F n)
    (hval : gatesValidFrom [] gs = true) (hg : g.valid (degWires gs) = true) :
    EmitHomogSpec gs g := by
  have hdg : degWires (gs ++ [g]) = degWires gs ++ [g.degStep (degWires gs)] := by
    simp [degWires, degWiresFrom]
  have hpl : polyWires (gs ++ [g]) = polyWires gs ++ [g.evalPolyStep (polyWires gs)] := by
    simp [polyWires, polyWiresFrom]
  refine ⟨rfl, by simp [emitGate], rfl, by simp [emitGate], ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [emitGate]
    rw [gatesValidFrom_append]
    simp [hval, gatesValidFrom, hg, degWires] at *
  · intro u hu; exact degWires_getD_append_left gs [g] hu
  · dsimp only [emitGate]; rw [hdg, ← degWires_length gs, getD_snoc_self']
  · intro u hu; exact polyWires_getD_append_left gs [g] hu
  · dsimp only [emitGate]; rw [hpl, ← polyWires_length gs, getD_snoc_self']

end HomogArithDAG

private def compileHomogGatesLoop {F : Type} [Zero F] {n : Nat} :
    List (HomogGate F n) → List Nat → List (ArithGate F n) → List Nat × List (ArithGate F n)
  | [], wmap, gs => (wmap, gs)
  | h :: rest, wmap, gs =>
      let (gs', w') := match h with
        | .zero _   => emitArithGate gs (.const 0)
        | .const c  => emitArithGate gs (.const c)
        | .var i    => emitArithGate gs (.var i)
        | .smul c u =>
            let (gs1, cw) := emitArithGate gs (.const c)
            emitArithGate gs1 (.mul cw (wmap.getD u 0))
        | .add u w  => emitArithGate gs (.add (wmap.getD u 0) (wmap.getD w 0))
        | .mul u w  => emitArithGate gs (.mul (wmap.getD u 0) (wmap.getD w 0))
      compileHomogGatesLoop rest (wmap ++ [w']) gs'

/-- Compile a `HomogArithDAG F n` into an equivalent `ArithDAG F n` of size at most
`2 * C.size + 1`. -/
def homogArithDAGToArithDAG {F : Type} [Zero F] {n : Nat} (C : HomogArithDAG F n) :
    ArithDAG F n :=
  let (wmap, gs) := compileHomogGatesLoop C.gates [] []
  ⟨gs, wmap.getD C.output 0⟩

private theorem compileHomogGatesLoop_spec {F : Type} [CommSemiring F] {n : Nat}
    (rest : List (HomogGate F n)) :
    ∀ (degs : List Nat) (hvals : List (MvPolynomial (Fin n) F))
      (wmap : List Nat) (gs : List (ArithGate F n)),
      degs.length = wmap.length →
      hvals.length = wmap.length →
      HomogArithDAG.gatesValidFrom degs rest = true →
      ArithDAG.gatesValidFrom 0 gs = true →
      (∀ k < wmap.length, wmap.getD k 0 < gs.length) →
      (∀ k < wmap.length,
        (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X gs).getD
          (wmap.getD k 0) 0 = hvals.getD k 0) →
      ∃ (wext : List Nat) (gext : List (ArithGate F n)),
        (compileHomogGatesLoop rest wmap gs).1 = wmap ++ wext ∧
        wext.length = rest.length ∧
        (compileHomogGatesLoop rest wmap gs).2 = gs ++ gext ∧
        gext.length ≤ 2 * rest.length ∧
        ArithDAG.gatesValidFrom 0 (compileHomogGatesLoop rest wmap gs).2 = true ∧
        (∀ k < (compileHomogGatesLoop rest wmap gs).1.length,
          (compileHomogGatesLoop rest wmap gs).1.getD k 0 <
            (compileHomogGatesLoop rest wmap gs).2.length) ∧
        ∀ k < (compileHomogGatesLoop rest wmap gs).1.length,
          (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
            (compileHomogGatesLoop rest wmap gs).2).getD
              ((compileHomogGatesLoop rest wmap gs).1.getD k 0) 0 =
            (HomogArithDAG.polyWiresFrom hvals rest).getD k 0 := by
  induction rest with
  | nil =>
      intro degs hvals wmap gs _ _ _ hval hwmap hpol
      refine ⟨[], [], by simp [compileHomogGatesLoop], rfl, by simp [compileHomogGatesLoop],
        by simp, hval, hwmap, ?_⟩
      intro k hk
      simpa [compileHomogGatesLoop, HomogArithDAG.polyWiresFrom] using hpol k hk
  | cons h rest ih =>
      intro degs hvals wmap gs hdl hhl hvalid hval hwmap hpol
      simp only [HomogArithDAG.gatesValidFrom, Bool.and_eq_true] at hvalid
      rcases hvalid with ⟨hh_val, hrest_val⟩
      let step := match h with
        | .zero _   => emitArithGate gs (.const 0)
        | .const c  => emitArithGate gs (.const c)
        | .var i    => emitArithGate gs (.var i)
        | .smul c u =>
            let (gs1, cw) := emitArithGate gs (.const c)
            emitArithGate gs1 (.mul cw (wmap.getD u 0))
        | .add u w  => emitArithGate gs (.add (wmap.getD u 0) (wmap.getD w 0))
        | .mul u w  => emitArithGate gs (.mul (wmap.getD u 0) (wmap.getD w 0))
      have hstep_spec : ∃ ext : List (ArithGate F n),
          step.1 = gs ++ ext ∧ ext.length ≤ 2 ∧ step.2 < step.1.length ∧
          ArithDAG.gatesValidFrom 0 step.1 = true ∧
          (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X step.1).getD
            step.2 0 = h.evalPolyStep hvals := by
        cases h with
        | zero d =>
            have hs := emitArithGate_spec gs (.const 0) hval rfl
            exact ⟨[.const 0], hs.eq_snoc, by simp, hs.out_lt, hs.valid, by
              rw [hs.eval_out MvPolynomial.C MvPolynomial.X]; simp [ArithGate.evalStep,
                HomogGate.evalPolyStep]⟩
        | const c =>
            have hs := emitArithGate_spec gs (.const c) hval rfl
            exact ⟨[.const c], hs.eq_snoc, by simp, hs.out_lt, hs.valid, by
              rw [hs.eval_out MvPolynomial.C MvPolynomial.X]; simp [ArithGate.evalStep,
                HomogGate.evalPolyStep]⟩
        | var i =>
            have hs := emitArithGate_spec gs (.var i) hval rfl
            exact ⟨[.var i], hs.eq_snoc, by simp, hs.out_lt, hs.valid, by
              rw [hs.eval_out MvPolynomial.C MvPolynomial.X]; simp [ArithGate.evalStep,
                HomogGate.evalPolyStep]⟩
        | smul c u =>
            simp only [HomogGate.valid, hdl, decide_eq_true_eq] at hh_val
            have hs1 := emitArithGate_spec gs (.const c) hval rfl
            set gs1 := (emitArithGate gs (.const c)).1
            set cw := (emitArithGate gs (.const c)).2
            have hcw_lt : cw < gs1.length := hs1.out_lt
            have hgs1_eq : gs1 = gs ++ [.const c] := hs1.eq_snoc
            have hu_lt : wmap.getD u 0 < gs1.length := by
              rw [hs1.len_eq]; exact Nat.lt_succ_of_lt (hwmap u hh_val)
            have hgm : (ArithGate.mul (F := F) (n := n) cw (wmap.getD u 0)).valid gs1.length = true := by
              simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨hcw_lt, hu_lt⟩
            have hs2 := emitArithGate_spec gs1 (.mul cw (wmap.getD u 0)) hs1.valid hgm
            refine ⟨[.const c, .mul cw (wmap.getD u 0)], ?_, by simp, hs2.out_lt, hs2.valid, ?_⟩
            · change (emitArithGate gs1 (.mul cw (wmap.getD u 0))).1 = _
              rw [hs2.eq_snoc, hgs1_eq]; simp [List.append_assoc]
            · change (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
                  (emitArithGate gs1 (.mul cw (wmap.getD u 0))).1).getD
                  (emitArithGate gs1 (.mul cw (wmap.getD u 0))).2 0 = _
              rw [hs2.eval_out MvPolynomial.C MvPolynomial.X]
              simp only [ArithGate.evalStep, HomogGate.evalPolyStep]
              have hcw_ev : (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C
                  MvPolynomial.X gs1).getD cw 0 = MvPolynomial.C c := by
                simpa [ArithGate.evalStep] using hs1.eval_out MvPolynomial.C MvPolynomial.X
              have hu_ev : (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C
                  MvPolynomial.X gs1).getD (wmap.getD u 0) 0 = hvals.getD u 0 := by
                have h := hs1.eval_old MvPolynomial.C MvPolynomial.X (wmap.getD u 0) (hwmap u hh_val)
                change (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C
                    MvPolynomial.X gs1).getD (wmap.getD u 0) 0 = _ at h
                rw [h, hpol u hh_val]
              rw [hcw_ev, hu_ev]
        | add u w =>
            simp only [HomogGate.valid, hdl, Bool.and_eq_true, decide_eq_true_eq] at hh_val
            have hu := hh_val.1.1; have hw := hh_val.1.2
            have hga : (ArithGate.add (F := F) (n := n) (wmap.getD u 0) (wmap.getD w 0)).valid
                gs.length = true := by
              simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨hwmap u hu, hwmap w hw⟩
            have hs := emitArithGate_spec gs (.add (wmap.getD u 0) (wmap.getD w 0)) hval hga
            exact ⟨[.add (wmap.getD u 0) (wmap.getD w 0)], hs.eq_snoc, by simp, hs.out_lt, hs.valid,
              by rw [hs.eval_out MvPolynomial.C MvPolynomial.X]
                 simp only [ArithGate.evalStep, HomogGate.evalPolyStep, hpol u hu, hpol w hw]⟩
        | mul u w =>
            simp only [HomogGate.valid, hdl, Bool.and_eq_true, decide_eq_true_eq] at hh_val
            have hu := hh_val.1.1.1; have hw := hh_val.1.1.2
            have hgm : (ArithGate.mul (F := F) (n := n) (wmap.getD u 0) (wmap.getD w 0)).valid
                gs.length = true := by
              simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨hwmap u hu, hwmap w hw⟩
            have hs := emitArithGate_spec gs (.mul (wmap.getD u 0) (wmap.getD w 0)) hval hgm
            exact ⟨[.mul (wmap.getD u 0) (wmap.getD w 0)], hs.eq_snoc, by simp, hs.out_lt, hs.valid,
              by rw [hs.eval_out MvPolynomial.C MvPolynomial.X]
                 simp only [ArithGate.evalStep, HomogGate.evalPolyStep, hpol u hu, hpol w hw]⟩
      obtain ⟨ext1, heq1, hsz1, hout1, hval1, hev1⟩ := hstep_spec
      have hwmap1 : ∀ k < (wmap ++ [step.2]).length, (wmap ++ [step.2]).getD k 0 < step.1.length := by
        intro k hk
        rw [List.length_append, List.length_singleton] at hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · rw [getD_append_left' wmap [step.2] 0 hlt, heq1, List.length_append]
          exact Nat.lt_of_lt_of_le (hwmap k hlt) (Nat.le_add_right _ _)
        · rw [getD_snoc_self']; exact hout1
      have hpol1 : ∀ k < (wmap ++ [step.2]).length,
          (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X step.1).getD
            ((wmap ++ [step.2]).getD k 0) 0 =
            (hvals ++ [h.evalPolyStep hvals]).getD k 0 := by
        intro k hk
        rw [List.length_append, List.length_singleton] at hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · rw [getD_append_left' wmap [step.2] 0 hlt,
            getD_append_left' hvals [h.evalPolyStep hvals] 0 (hhl ▸ hlt),
            heq1, evalWires_getD_append_left _ _ gs ext1 (hwmap k hlt)]
          exact hpol k hlt
        · rw [getD_snoc_self', ← hhl, getD_snoc_self']; exact hev1
      obtain ⟨wext, gext, hw_eq, hw_len, hg_eq, hg_len, hval2, hwmap2, hev2⟩ :=
        ih (degs ++ [h.degStep degs]) (hvals ++ [h.evalPolyStep hvals]) (wmap ++ [step.2]) step.1
          (by simp [hdl]) (by simp [hhl]) hrest_val hval1 hwmap1 hpol1
      refine ⟨step.2 :: wext, ext1 ++ gext, ?_, ?_, ?_, ?_, hval2, hwmap2, ?_⟩
      · simpa [compileHomogGatesLoop, step, List.append_assoc] using hw_eq
      · simp [hw_len]
      · change (compileHomogGatesLoop rest (wmap ++ [step.2]) step.1).2 = gs ++ (ext1 ++ gext)
        rw [hg_eq, heq1, List.append_assoc]
      · simp only [List.length_append, List.length_cons]; omega
      · intro k hk
        simpa [compileHomogGatesLoop, step, HomogArithDAG.polyWiresFrom] using hev2 k hk

/-- Equivalence theorem for `homogArithDAGToArithDAG`: preserves `WellFormed` and `toMvPoly`
with size at most `2 * C.size`. -/
theorem homogArithDAGToArithDAG_spec {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (hWF : C.WellFormed = true) :
    (homogArithDAGToArithDAG C).WellFormed ∧
    (homogArithDAGToArithDAG C).size ≤ 2 * C.size ∧
    (homogArithDAGToArithDAG C).toMvPoly = C.toMvPoly := by
  simp only [HomogArithDAG.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF
  obtain ⟨wext, gext, hw_eq, hw_len, hg_eq, hg_len, hval, hwmap, hev⟩ :=
    compileHomogGatesLoop_spec C.gates [] [] [] [] rfl rfl hWF.1 rfl
      (fun _ hk => by simp at hk) (fun _ hk => by simp at hk)
  have hout_lt : C.output < (compileHomogGatesLoop C.gates [] []).1.length := by
    rw [hw_eq, List.nil_append, hw_len]; exact hWF.2
  refine ⟨⟨hval, hwmap C.output hout_lt⟩, ?_, ?_⟩
  · simp [homogArithDAGToArithDAG, ArithDAG.size, HomogArithDAG.size, hg_eq]
    omega
  · exact hev C.output hout_lt

/-! ## Section 3: Strassen Homogenization (`O(s · d²)`) -/

private theorem homogeneousComponent_mul_split {F : Type} [CommSemiring F] {n : Nat}
    (P Q : MvPolynomial (Fin n) F) (k : Nat) (hk : 1 ≤ k) :
    MvPolynomial.homogeneousComponent k (P * Q) =
      MvPolynomial.C (P.coeff 0) * MvPolynomial.homogeneousComponent k Q +
        MvPolynomial.C (Q.coeff 0) * MvPolynomial.homogeneousComponent k P +
        ∑ a ∈ Finset.Ico 1 k,
          MvPolynomial.homogeneousComponent a P * MvPolynomial.homogeneousComponent (k - a) Q := by
  classical
  have hmul : MvPolynomial.homogeneousComponent k (P * Q) =
      ∑ a ∈ Finset.range (k + 1),
        MvPolynomial.homogeneousComponent a P * MvPolynomial.homogeneousComponent (k - a) Q := by
    ext d
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_homogeneousComponent]
    by_cases hd : d.degree = k
    · simp only [hd, ↓reduceIte]
      have hswap : (∑ a ∈ Finset.range (k + 1),
          ∑ x ∈ Finset.antidiagonal d,
            (if x.1.degree = a then P.coeff x.1 else 0) *
              (if x.2.degree = k - a then Q.coeff x.2 else 0)) =
          ∑ x ∈ Finset.antidiagonal d, P.coeff x.1 * Q.coeff x.2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hsum_deg : x.1.degree + x.2.degree = k := by
          have := (Finset.mem_antidiagonal.mp hx)
          rw [← map_add, this, hd]
        have hx1_lt : x.1.degree ∈ Finset.range (k + 1) :=
          Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single x.1.degree]
        · have hx2 : x.2.degree = k - x.1.degree := by omega
          simp [hx2]
        · intro a _ hne
          simp [hne.symm]
        · intro hnot; exact absurd hx1_lt hnot
      exact hswap.symm
    · simp only [hd, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun x hx => ?_
      have hsum_deg : x.1.degree + x.2.degree = d.degree := by
        have := Finset.mem_antidiagonal.mp hx
        rw [← map_add, this]
      have ha_le : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      by_cases h1 : x.1.degree = a <;> by_cases h2 : x.2.degree = k - a
      · exfalso; apply hd; omega
      · simp [h1, h2]
      · simp [h1]
      · simp [h1]
  rw [hmul, Finset.sum_range_succ, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot hk, Nat.sub_self, Nat.sub_zero,
    MvPolynomial.homogeneousComponent_zero P, MvPolynomial.homogeneousComponent_zero Q]
  have hc : MvPolynomial.homogeneousComponent k P * MvPolynomial.C (Q.coeff 0) =
      MvPolynomial.C (Q.coeff 0) * MvPolynomial.homogeneousComponent k P := mul_comm _ _
  rw [hc]
  abel

/-- Computable degree-`0` constant-term evaluation along an `ArithGate` list. -/
def arithConstWires {F : Type} [CommSemiring F] {n : Nat} (gs : List (ArithGate F n)) :
    List F :=
  gs.foldl (fun cs g => cs ++ [match g with
    | .const c => c
    | .var _   => 0
    | .add u w => cs.getD u 0 + cs.getD w 0
    | .mul u w => cs.getD u 0 * cs.getD w 0]) []

/-- Length of `arithConstWires gs` equals `gs.length`. -/
@[simp] theorem arithConstWires_length {F : Type} [CommSemiring F] {n : Nat}
    (gs : List (ArithGate F n)) :
    (arithConstWires gs).length = gs.length := by
  unfold arithConstWires
  rw [foldl_snoc_len _ gs []]
  simp

/-- Every entry `v < gs.length` in `arithConstWires gs` equals `(wirePoly v).coeff 0`. -/
theorem arithConstWires_eq_coeff_zero {F : Type} [CommSemiring F] {n : Nat}
    (gs : List (ArithGate F n)) :
    ∀ v < gs.length,
      (arithConstWires gs).getD v 0 =
        ((ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X gs).getD
          v 0).coeff 0 := by
  induction gs using List.reverseRecOn with
  | nil => intro v hv; cases hv
  | append_singleton gs g ih =>
      have hev : ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
          (gs ++ [g]) =
          ArithDAG.evalWires MvPolynomial.C MvPolynomial.X gs ++
            [g.evalStep MvPolynomial.C MvPolynomial.X
              (ArithDAG.evalWires MvPolynomial.C MvPolynomial.X gs)] := by
        simp [ArithDAG.evalWires]
      let step : List F → ArithGate F n → F := fun cs g => match g with
        | .const c => c
        | .var _   => 0
        | .add u w => cs.getD u 0 + cs.getD w 0
        | .mul u w => cs.getD u 0 * cs.getD w 0
      have hcs : arithConstWires (gs ++ [g]) = arithConstWires gs ++ [step (arithConstWires gs) g] := by
        simp [arithConstWires, step]
      intro v hv
      rw [List.length_append, List.length_singleton] at hv
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
      · rw [evalWires_getD_append_left MvPolynomial.C MvPolynomial.X gs [g] hlt]
        have hca : (arithConstWires (gs ++ [g])).getD v 0 = (arithConstWires gs).getD v 0 := by
          rw [hcs, getD_append_left' _ _ _ (by simpa using hlt)]
        rw [hca]
        exact ih v hlt
      · have hev_len : (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C
            MvPolynomial.X gs).length = gs.length := ArithDAG.evalWires_length _ _ gs
        rw [hev, hcs, ← arithConstWires_length gs, getD_snoc_self', arithConstWires_length gs,
          ← hev_len, getD_snoc_self']
        have hget : ∀ w : Nat,
            (arithConstWires gs).getD w 0 =
              ((ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
                gs).getD w 0).coeff 0 := by
          intro w
          by_cases hw : w < gs.length
          · exact ih w hw
          · have hge : gs.length ≤ w := Nat.le_of_not_lt hw
            have hn1 := List.getElem?_eq_none
              (by simpa using hge : (arithConstWires gs).length ≤ w)
            have hn2 := List.getElem?_eq_none (by simpa using hge :
              (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C
                MvPolynomial.X gs).length ≤ w)
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hn1, hn2]
            rfl
        cases g with
        | const c => simp [step, ArithGate.evalStep]
        | var i   => simp [step, ArithGate.evalStep]
        | add u w =>
            simp only [step, ArithGate.evalStep]
            rw [← MvPolynomial.lcoeff_apply, map_add, MvPolynomial.lcoeff_apply,
              MvPolynomial.lcoeff_apply, hget u, hget w]
        | mul u w =>
            simp only [step, ArithGate.evalStep, MvPolynomial.coeff_mul]
            rw [hget u, hget w]
            simp

private def emitStrassenMulBody {F : Type} {n : Nat}
    (uWires wWires : List Nat) (k : Nat) :
    Nat → List (HomogGate F n) → Nat → List (HomogGate F n) × Nat
  | 0, hgs, acc => (hgs, acc)
  | rem + 1, hgs, acc =>
      -- `a` runs from `1` to `k - 1` when called with `rem = k - 1`, or track `a` directly.
      let a := k - (rem + 1)
      let b := k - a
      let (hgs1, p) := HomogArithDAG.emitGate hgs (.mul (uWires.getD a 0) (wWires.getD b 0))
      let (hgs2, acc2) := HomogArithDAG.emitGate hgs1 (.add acc p)
      emitStrassenMulBody uWires wWires k rem hgs2 acc2

private def emitStrassenMulK {F : Type} {n : Nat} (cu cw : F)
    (uWires wWires : List Nat) (k : Nat) (hgs : List (HomogGate F n)) :
    List (HomogGate F n) × Nat :=
  let (hgs1, t1) := HomogArithDAG.emitGate hgs (.smul cu (wWires.getD k 0))
  let (hgs2, t2) := HomogArithDAG.emitGate hgs1 (.smul cw (uWires.getD k 0))
  let (hgs3, acc0) := HomogArithDAG.emitGate hgs2 (.add t1 t2)
  emitStrassenMulBody uWires wWires k (k - 1) hgs3 acc0

private def emitStrassenDegsStep {F : Type} [Zero F] {n : Nat}
    (cvals : List F) (wmap : List (List Nat)) (g : ArithGate F n)
    (k : Nat) (hgs : List (HomogGate F n)) : List (HomogGate F n) × Nat :=
  if k = 0 then
    HomogArithDAG.emitGate hgs (.const (cvals.getD wmap.length 0))
  else
    match g with
    | .const _ => HomogArithDAG.emitGate hgs (.zero k)
    | .var i   =>
        if k = 1 then HomogArithDAG.emitGate hgs (.var i)
        else HomogArithDAG.emitGate hgs (.zero k)
    | .add u w =>
        HomogArithDAG.emitGate hgs
          (.add ((wmap.getD u []).getD k 0) ((wmap.getD w []).getD k 0))
    | .mul u w =>
        emitStrassenMulK (cvals.getD u 0) (cvals.getD w 0)
          (wmap.getD u []) (wmap.getD w []) k hgs

private def emitStrassenDegsLoop {F : Type} [Zero F] {n : Nat} (d : Nat)
    (cvals : List F) (wmap : List (List Nat)) (g : ArithGate F n) :
    Nat → List (HomogGate F n) → List Nat → List (HomogGate F n) × List Nat
  | 0, hgs, acc => (hgs, acc)
  | rem + 1, hgs, acc =>
      let res := emitStrassenDegsStep cvals wmap g ((d + 1) - (rem + 1)) hgs
      emitStrassenDegsLoop d cvals wmap g rem res.1 (acc ++ [res.2])

private def strassenLoop {F : Type} [Zero F] {n : Nat} (d : Nat) (cvals : List F) :
    List (ArithGate F n) → List (List Nat) → List (HomogGate F n) →
    List (List Nat) × List (HomogGate F n)
  | [], wmap, hgs => (wmap, hgs)
  | g :: rest, wmap, hgs =>
      let res := emitStrassenDegsLoop d cvals wmap g (d + 1) hgs []
      strassenLoop d cvals rest (wmap ++ [res.2]) res.1

/-- Strassen homogenization compiling an `ArithDAG F n` up to homogeneous degree `k ≤ d` into
a `HomogArithDAG F n` of size at most `C.size * (d + 1)^2 + 1`. -/
def strassenHomogenizeAt {F : Type} [CommSemiring F] {n : Nat}
    (C : ArithDAG F n) (d k : Nat) : HomogArithDAG F n :=
  let cvals := arithConstWires C.gates
  let st := strassenLoop d cvals C.gates [] []
  if st.2.isEmpty then ⟨[.zero k], 0⟩
  else ⟨st.2, (st.1.getD C.output []).getD k 0⟩

/-- Strassen homogenization summed over degrees `0 ≤ k ≤ d` into an equivalent `ArithDAG F n`. -/
def strassenHomogenizeSum {F : Type} [CommSemiring F] {n : Nat}
    (C : ArithDAG F n) (d : Nat) : ArithDAG F n :=
  let cvals := arithConstWires C.gates
  let st := strassenLoop d cvals C.gates [] []
  let cg := compileHomogGatesLoop st.2 [] []
  let outWires := (List.range (d + 1)).map fun k =>
    cg.1.getD ((st.1.getD C.output []).getD k 0) 0
  let eb := emitBalancedSum cg.2 outWires
  ⟨eb.1, eb.2⟩

private theorem emitStrassenMulBody_spec {F : Type} [CommSemiring F] {n : Nat}
    (uWires wWires : List Nat) (k : Nat) (P Q : MvPolynomial (Fin n) F) :
    ∀ (rem : Nat), rem ≤ k - 1 → 1 ≤ k →
      ∀ (hgs : List (HomogGate F n)) (acc : Nat),
      HomogArithDAG.gatesValidFrom [] hgs = true →
      acc < hgs.length →
      (HomogArithDAG.degWires hgs).getD acc 0 = k →
      (∀ a, 1 ≤ a → a < k →
        uWires.getD a 0 < hgs.length ∧
        (HomogArithDAG.degWires hgs).getD (uWires.getD a 0) 0 = a ∧
        (HomogArithDAG.polyWires hgs).getD (uWires.getD a 0) 0 =
          MvPolynomial.homogeneousComponent a P) →
      (∀ b, 1 ≤ b → b < k →
        wWires.getD b 0 < hgs.length ∧
        (HomogArithDAG.degWires hgs).getD (wWires.getD b 0) 0 = b ∧
        (HomogArithDAG.polyWires hgs).getD (wWires.getD b 0) 0 =
          MvPolynomial.homogeneousComponent b Q) →
      ∃ ext : List (HomogGate F n),
        (emitStrassenMulBody uWires wWires k rem hgs acc).1 = hgs ++ ext ∧
        ext.length = 2 * rem ∧
        (emitStrassenMulBody uWires wWires k rem hgs acc).2 <
          (emitStrassenMulBody uWires wWires k rem hgs acc).1.length ∧
        HomogArithDAG.gatesValidFrom [] (emitStrassenMulBody uWires wWires k rem hgs acc).1 = true ∧
        (HomogArithDAG.degWires (emitStrassenMulBody uWires wWires k rem hgs acc).1).getD
          (emitStrassenMulBody uWires wWires k rem hgs acc).2 0 = k ∧
        (HomogArithDAG.polyWires (emitStrassenMulBody uWires wWires k rem hgs acc).1).getD
          (emitStrassenMulBody uWires wWires k rem hgs acc).2 0 =
          (HomogArithDAG.polyWires hgs).getD acc 0 +
            ∑ a ∈ Finset.Ico (k - rem) k,
              MvPolynomial.homogeneousComponent a P *
                MvPolynomial.homogeneousComponent (k - a) Q := by
  intro rem
  induction rem with
  | zero =>
      intro _ _ hgs acc hval hacc hdeg _ _
      refine ⟨[], by simp [emitStrassenMulBody], by simp, hacc, hval, hdeg, by
        simp [emitStrassenMulBody]⟩
  | succ rem ih =>
      intro hrem hk hgs acc hval hacc hdeg hu hw
      let a := k - (rem + 1)
      let b := k - a
      have ha1 : 1 ≤ a := by omega
      have hak : a < k := by omega
      have hb1 : 1 ≤ b := by omega
      have hbk : b < k := by omega
      have hua := hu a ha1 hak
      have hwb := hw b hb1 hbk
      have hgm : (HomogGate.mul (F := F) (n := n) (uWires.getD a 0) (wWires.getD b 0)).valid
          (HomogArithDAG.degWires hgs) = true := by
        simp only [HomogGate.valid, Bool.and_eq_true, decide_eq_true_eq, HomogArithDAG.degWires_length]
        exact ⟨⟨⟨hua.1, hwb.1⟩, by rw [hua.2.1]; exact ha1⟩, by rw [hwb.2.1]; exact hb1⟩
      have hs1 := HomogArithDAG.emitGate_spec hgs
        (.mul (uWires.getD a 0) (wWires.getD b 0)) hval hgm
      set hgs1 := (HomogArithDAG.emitGate hgs (.mul (uWires.getD a 0) (wWires.getD b 0))).1
      set p := (HomogArithDAG.emitGate hgs (.mul (uWires.getD a 0) (wWires.getD b 0))).2
      have hp_lt1 : p < hgs1.length := hs1.out_lt
      have hgs1_eq : hgs1 = hgs ++ [.mul (uWires.getD a 0) (wWires.getD b 0)] := hs1.eq_snoc
      have hacc1 : acc < hgs1.length := by rw [hs1.len_eq]; omega
      have hacc_deg1 : (HomogArithDAG.degWires hgs1).getD acc 0 = k := by
        rw [hs1.deg_old acc hacc]; exact hdeg
      have hp_deg1 : (HomogArithDAG.degWires hgs1).getD p 0 = k := by
        rw [hs1.deg_out]; simp only [HomogGate.degStep, hua.2.1, hwb.2.1]; omega
      have hga : (HomogGate.add (F := F) (n := n) acc p).valid
          (HomogArithDAG.degWires hgs1) = true := by
        simp only [HomogGate.valid, Bool.and_eq_true, decide_eq_true_eq,
          HomogArithDAG.degWires_length]
        exact ⟨⟨hacc1, hp_lt1⟩, by omega⟩
      have hs2 := HomogArithDAG.emitGate_spec hgs1 (.add acc p) hs1.valid hga
      set hgs2 := (HomogArithDAG.emitGate hgs1 (.add acc p)).1
      set acc2 := (HomogArithDAG.emitGate hgs1 (.add acc p)).2
      have hacc2_lt : acc2 < hgs2.length := hs2.out_lt
      have hgs2_eq : hgs2 = hgs1 ++ [.add acc p] := hs2.eq_snoc
      have hacc2_deg : (HomogArithDAG.degWires hgs2).getD acc2 0 = k := by
        rw [hs2.deg_out]; simp only [HomogGate.degStep, hacc_deg1]
      have hu2 : ∀ a', 1 ≤ a' → a' < k →
          uWires.getD a' 0 < hgs2.length ∧
          (HomogArithDAG.degWires hgs2).getD (uWires.getD a' 0) 0 = a' ∧
          (HomogArithDAG.polyWires hgs2).getD (uWires.getD a' 0) 0 =
            MvPolynomial.homogeneousComponent a' P := by
        intro a' ha'1 ha'k
        have h0 := hu a' ha'1 ha'k
        have h1 : uWires.getD a' 0 < hgs1.length := by rw [hs1.len_eq]; omega
        refine ⟨by rw [hs2.len_eq]; omega, ?_, ?_⟩
        · rw [hs2.deg_old _ h1, hs1.deg_old _ h0.1]; exact h0.2.1
        · rw [hs2.poly_old _ h1, hs1.poly_old _ h0.1]; exact h0.2.2
      have hw2 : ∀ b', 1 ≤ b' → b' < k →
          wWires.getD b' 0 < hgs2.length ∧
          (HomogArithDAG.degWires hgs2).getD (wWires.getD b' 0) 0 = b' ∧
          (HomogArithDAG.polyWires hgs2).getD (wWires.getD b' 0) 0 =
            MvPolynomial.homogeneousComponent b' Q := by
        intro b' hb'1 hb'k
        have h0 := hw b' hb'1 hb'k
        have h1 : wWires.getD b' 0 < hgs1.length := by rw [hs1.len_eq]; omega
        refine ⟨by rw [hs2.len_eq]; omega, ?_, ?_⟩
        · rw [hs2.deg_old _ h1, hs1.deg_old _ h0.1]; exact h0.2.1
        · rw [hs2.poly_old _ h1, hs1.poly_old _ h0.1]; exact h0.2.2
      obtain ⟨ext_tl, heq_tl, hlen_tl, hout_tl, hval_tl, hdeg_tl, hpol_tl⟩ :=
        ih (by omega) hk hgs2 acc2 hs2.valid hacc2_lt hacc2_deg hu2 hw2
      refine ⟨[.mul (uWires.getD a 0) (wWires.getD b 0), .add acc p] ++ ext_tl, ?_, ?_,
        hout_tl, hval_tl, hdeg_tl, ?_⟩
      · change (emitStrassenMulBody uWires wWires k rem hgs2 acc2).1 = _
        rw [heq_tl, hgs2_eq, hgs1_eq]; simp [List.append_assoc]
      · simp [hlen_tl]; omega
      · change (HomogArithDAG.polyWires (emitStrassenMulBody uWires wWires k rem hgs2 acc2).1).getD
            (emitStrassenMulBody uWires wWires k rem hgs2 acc2).2 0 = _
        rw [hpol_tl, hs2.poly_out]
        simp only [HomogGate.evalPolyStep]
        have hp_ev : (HomogArithDAG.polyWires hgs1).getD p 0 =
            MvPolynomial.homogeneousComponent a P * MvPolynomial.homogeneousComponent b Q := by
          have h := hs1.poly_out
          change (HomogArithDAG.polyWires hgs1).getD p 0 = _ at h
          rw [h]; simp only [HomogGate.evalPolyStep, hua.2.2, hwb.2.2]
        have hacc_ev : (HomogArithDAG.polyWires hgs1).getD acc 0 =
            (HomogArithDAG.polyWires hgs).getD acc 0 := hs1.poly_old acc hacc
        rw [hp_ev, hacc_ev]
        have hico : Finset.Ico (k - (rem + 1)) k = insert a (Finset.Ico (k - rem) k) := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_Ico, a]
          omega
        have hanot : a ∉ Finset.Ico (k - rem) k := by simp [a]; omega
        rw [hico, Finset.sum_insert hanot]
        dsimp only [b]
        abel

private theorem emitStrassenMulK_spec {F : Type} [CommSemiring F] {n : Nat}
    (cu cw : F) (uWires wWires : List Nat) (k : Nat) (hk : 1 ≤ k)
    (P Q : MvPolynomial (Fin n) F) (hcu : cu = P.coeff 0) (hcw : cw = Q.coeff 0)
    (hgs : List (HomogGate F n))
    (hval : HomogArithDAG.gatesValidFrom [] hgs = true)
    (hu : ∀ a, 1 ≤ a → a ≤ k →
      uWires.getD a 0 < hgs.length ∧
      (HomogArithDAG.degWires hgs).getD (uWires.getD a 0) 0 = a ∧
      (HomogArithDAG.polyWires hgs).getD (uWires.getD a 0) 0 =
        MvPolynomial.homogeneousComponent a P)
    (hw : ∀ b, 1 ≤ b → b ≤ k →
      wWires.getD b 0 < hgs.length ∧
      (HomogArithDAG.degWires hgs).getD (wWires.getD b 0) 0 = b ∧
      (HomogArithDAG.polyWires hgs).getD (wWires.getD b 0) 0 =
        MvPolynomial.homogeneousComponent b Q) :
    ∃ ext : List (HomogGate F n),
      (emitStrassenMulK cu cw uWires wWires k hgs).1 = hgs ++ ext ∧
      ext.length = 2 * k + 1 ∧
      (emitStrassenMulK cu cw uWires wWires k hgs).2 <
        (emitStrassenMulK cu cw uWires wWires k hgs).1.length ∧
      HomogArithDAG.gatesValidFrom [] (emitStrassenMulK cu cw uWires wWires k hgs).1 = true ∧
      (HomogArithDAG.degWires (emitStrassenMulK cu cw uWires wWires k hgs).1).getD
        (emitStrassenMulK cu cw uWires wWires k hgs).2 0 = k ∧
      (HomogArithDAG.polyWires (emitStrassenMulK cu cw uWires wWires k hgs).1).getD
        (emitStrassenMulK cu cw uWires wWires k hgs).2 0 =
        MvPolynomial.homogeneousComponent k (P * Q) := by
  have huk := hu k hk (le_refl k)
  have hwk := hw k hk (le_refl k)
  have hg1 : (HomogGate.smul (F := F) (n := n) cu (wWires.getD k 0)).valid
      (HomogArithDAG.degWires hgs) = true := by
    simp only [HomogGate.valid, decide_eq_true_eq]; rw [HomogArithDAG.degWires_length]; exact hwk.1
  have hs1 := HomogArithDAG.emitGate_spec hgs (.smul cu (wWires.getD k 0)) hval hg1
  set hgs1 := (HomogArithDAG.emitGate hgs (.smul cu (wWires.getD k 0))).1
  set t1 := (HomogArithDAG.emitGate hgs (.smul cu (wWires.getD k 0))).2
  have ht1_lt1 : t1 < hgs1.length := hs1.out_lt
  have hgs1_eq : hgs1 = hgs ++ [.smul cu (wWires.getD k 0)] := hs1.eq_snoc
  have huk_lt1 : uWires.getD k 0 < hgs1.length := by rw [hs1.len_eq]; omega
  have hg2 : (HomogGate.smul (F := F) (n := n) cw (uWires.getD k 0)).valid
      (HomogArithDAG.degWires hgs1) = true := by
    simp only [HomogGate.valid, decide_eq_true_eq]; rw [HomogArithDAG.degWires_length]; exact huk_lt1
  have hs2 := HomogArithDAG.emitGate_spec hgs1 (.smul cw (uWires.getD k 0)) hs1.valid hg2
  set hgs2 := (HomogArithDAG.emitGate hgs1 (.smul cw (uWires.getD k 0))).1
  set t2 := (HomogArithDAG.emitGate hgs1 (.smul cw (uWires.getD k 0))).2
  have ht2_lt2 : t2 < hgs2.length := hs2.out_lt
  have hgs2_eq : hgs2 = hgs1 ++ [.smul cw (uWires.getD k 0)] := hs2.eq_snoc
  have ht1_lt2 : t1 < hgs2.length := by rw [hgs2_eq, List.length_append]; omega
  have ht1_deg2 : (HomogArithDAG.degWires hgs2).getD t1 0 = k := by
    have h2 := hs2.deg_old t1 ht1_lt1
    have h1 := hs1.deg_out
    change (HomogArithDAG.degWires hgs2).getD t1 0 = (HomogArithDAG.degWires hgs1).getD t1 0 at h2
    change (HomogArithDAG.degWires hgs1).getD t1 0 = _ at h1
    rw [h2, h1]; simp only [HomogGate.degStep, hwk.2.1]
  have ht2_deg2 : (HomogArithDAG.degWires hgs2).getD t2 0 = k := by
    have h2 := hs2.deg_out
    change (HomogArithDAG.degWires hgs2).getD t2 0 = _ at h2
    rw [h2]
    simp only [HomogGate.degStep]
    have h1 := hs1.deg_old (uWires.getD k 0) huk.1
    change (HomogArithDAG.degWires hgs1).getD (uWires.getD k 0) 0 = _ at h1
    rw [h1]
    exact huk.2.1
  have hg3 : (HomogGate.add (F := F) (n := n) t1 t2).valid
      (HomogArithDAG.degWires hgs2) = true := by
    simp only [HomogGate.valid, Bool.and_eq_true, decide_eq_true_eq]
    rw [HomogArithDAG.degWires_length]
    exact ⟨⟨ht1_lt2, ht2_lt2⟩, ht1_deg2.trans ht2_deg2.symm⟩
  have hs3 := HomogArithDAG.emitGate_spec hgs2 (.add t1 t2) hs2.valid hg3
  set hgs3 := (HomogArithDAG.emitGate hgs2 (.add t1 t2)).1
  set acc0 := (HomogArithDAG.emitGate hgs2 (.add t1 t2)).2
  have hacc0_lt3 : acc0 < hgs3.length := hs3.out_lt
  have hgs3_eq : hgs3 = hgs2 ++ [.add t1 t2] := hs3.eq_snoc
  have hacc0_deg3 : (HomogArithDAG.degWires hgs3).getD acc0 0 = k := by
    have h3 := hs3.deg_out
    change (HomogArithDAG.degWires hgs3).getD acc0 0 = _ at h3
    rw [h3]; simp only [HomogGate.degStep, ht1_deg2]
  have hu3 : ∀ a, 1 ≤ a → a < k →
      uWires.getD a 0 < hgs3.length ∧
      (HomogArithDAG.degWires hgs3).getD (uWires.getD a 0) 0 = a ∧
      (HomogArithDAG.polyWires hgs3).getD (uWires.getD a 0) 0 =
        MvPolynomial.homogeneousComponent a P := by
    intro a ha1 hak
    have h0 := hu a ha1 (le_of_lt hak)
    have h1 : uWires.getD a 0 < hgs1.length := by rw [hs1.len_eq]; omega
    have h2 : uWires.getD a 0 < hgs2.length := by rw [hs2.len_eq]; omega
    refine ⟨by rw [hs3.len_eq]; omega, ?_, ?_⟩
    · rw [hs3.deg_old _ h2, hs2.deg_old _ h1, hs1.deg_old _ h0.1]; exact h0.2.1
    · rw [hs3.poly_old _ h2, hs2.poly_old _ h1, hs1.poly_old _ h0.1]; exact h0.2.2
  have hw3 : ∀ b, 1 ≤ b → b < k →
      wWires.getD b 0 < hgs3.length ∧
      (HomogArithDAG.degWires hgs3).getD (wWires.getD b 0) 0 = b ∧
      (HomogArithDAG.polyWires hgs3).getD (wWires.getD b 0) 0 =
        MvPolynomial.homogeneousComponent b Q := by
    intro b hb1 hbk
    have h0 := hw b hb1 (le_of_lt hbk)
    have h1 : wWires.getD b 0 < hgs1.length := by rw [hs1.len_eq]; omega
    have h2 : wWires.getD b 0 < hgs2.length := by rw [hs2.len_eq]; omega
    refine ⟨by rw [hs3.len_eq]; omega, ?_, ?_⟩
    · rw [hs3.deg_old _ h2, hs2.deg_old _ h1, hs1.deg_old _ h0.1]; exact h0.2.1
    · rw [hs3.poly_old _ h2, hs2.poly_old _ h1, hs1.poly_old _ h0.1]; exact h0.2.2
  obtain ⟨ext_b, heq_b, hlen_b, hout_b, hval_b, hdeg_b, hpol_b⟩ :=
    emitStrassenMulBody_spec uWires wWires k P Q (k - 1) (le_refl _) hk hgs3 acc0
      hs3.valid hacc0_lt3 hacc0_deg3 hu3 hw3
  refine ⟨[.smul cu (wWires.getD k 0), .smul cw (uWires.getD k 0), .add t1 t2] ++ ext_b,
    ?_, ?_, hout_b, hval_b, hdeg_b, ?_⟩
  · change (emitStrassenMulBody uWires wWires k (k - 1) hgs3 acc0).1 = _
    rw [heq_b, hgs3_eq, hgs2_eq, hgs1_eq]; simp [List.append_assoc]
  · simp [hlen_b]; omega
  · change (HomogArithDAG.polyWires
        (emitStrassenMulBody uWires wWires k (k - 1) hgs3 acc0).1).getD
        (emitStrassenMulBody uWires wWires k (k - 1) hgs3 acc0).2 0 = _
    rw [hpol_b]
    have h3_out := hs3.poly_out
    change (HomogArithDAG.polyWires hgs3).getD acc0 0 = _ at h3_out
    have ht1_ev : (HomogArithDAG.polyWires hgs2).getD t1 0 =
        MvPolynomial.C cu * MvPolynomial.homogeneousComponent k Q := by
      have h2 := hs2.poly_old t1 ht1_lt1
      have h1 := hs1.poly_out
      change (HomogArithDAG.polyWires hgs2).getD t1 0 =
        (HomogArithDAG.polyWires hgs1).getD t1 0 at h2
      change (HomogArithDAG.polyWires hgs1).getD t1 0 = _ at h1
      rw [h2, h1]; simp only [HomogGate.evalPolyStep, hwk.2.2]
    have ht2_ev : (HomogArithDAG.polyWires hgs2).getD t2 0 =
        MvPolynomial.C cw * MvPolynomial.homogeneousComponent k P := by
      have h2 := hs2.poly_out
      have h1 := hs1.poly_old (uWires.getD k 0) huk.1
      change (HomogArithDAG.polyWires hgs2).getD t2 0 = _ at h2
      change (HomogArithDAG.polyWires hgs1).getD (uWires.getD k 0) 0 = _ at h1
      rw [h2]; simp only [HomogGate.evalPolyStep]; rw [h1, huk.2.2]
    rw [h3_out]
    simp only [HomogGate.evalPolyStep]
    rw [ht1_ev, ht2_ev, hcu, hcw]
    have hico_eq : k - (k - 1) = 1 := by omega
    rw [hico_eq, ← homogeneousComponent_mul_split P Q k hk]

private theorem emitStrassenDegsLoop_spec {F : Type} [CommSemiring F] {n : Nat}
    (d : Nat) (cvals : List F) (wmap : List (List Nat)) (g : ArithGate F n)
    (Pvals : List (MvPolynomial (Fin n) F))
    (hg_valid : g.valid wmap.length = true)
    (hcval_cur : cvals.getD wmap.length 0 = (g.evalStep MvPolynomial.C MvPolynomial.X Pvals).coeff 0)
    (hcval_prev : ∀ u < wmap.length, cvals.getD u 0 = (Pvals.getD u 0).coeff 0) :
    ∀ (rem : Nat), rem ≤ d + 1 →
      ∀ (hgs : List (HomogGate F n)) (acc : List Nat),
      HomogArithDAG.gatesValidFrom [] hgs = true →
      acc.length = (d + 1) - rem →
      (∀ k < acc.length,
        acc.getD k 0 < hgs.length ∧
        (HomogArithDAG.degWires hgs).getD (acc.getD k 0) 0 = k ∧
        (HomogArithDAG.polyWires hgs).getD (acc.getD k 0) 0 =
          MvPolynomial.homogeneousComponent k (g.evalStep MvPolynomial.C MvPolynomial.X Pvals)) →
      (∀ u < wmap.length, ∀ k ≤ d,
        (wmap.getD u []).getD k 0 < hgs.length ∧
        (HomogArithDAG.degWires hgs).getD ((wmap.getD u []).getD k 0) 0 = k ∧
        (HomogArithDAG.polyWires hgs).getD ((wmap.getD u []).getD k 0) 0 =
          MvPolynomial.homogeneousComponent k (Pvals.getD u 0)) →
      ∃ ext : List (HomogGate F n),
        (emitStrassenDegsLoop d cvals wmap g rem hgs acc).1 = hgs ++ ext ∧
        ext.length ≤ (d + 1)^2 - ((d + 1) - rem)^2 ∧
        (emitStrassenDegsLoop d cvals wmap g rem hgs acc).2.length = d + 1 ∧
        HomogArithDAG.gatesValidFrom [] (emitStrassenDegsLoop d cvals wmap g rem hgs acc).1 = true ∧
        (∀ u < wmap.length, ∀ k ≤ d,
          (wmap.getD u []).getD k 0 < (emitStrassenDegsLoop d cvals wmap g rem hgs acc).1.length ∧
          (HomogArithDAG.degWires (emitStrassenDegsLoop d cvals wmap g rem hgs acc).1).getD
            ((wmap.getD u []).getD k 0) 0 = k ∧
          (HomogArithDAG.polyWires (emitStrassenDegsLoop d cvals wmap g rem hgs acc).1).getD
            ((wmap.getD u []).getD k 0) 0 =
            MvPolynomial.homogeneousComponent k (Pvals.getD u 0)) ∧
        (∀ k ≤ d,
          ((emitStrassenDegsLoop d cvals wmap g rem hgs acc).2).getD k 0 <
            (emitStrassenDegsLoop d cvals wmap g rem hgs acc).1.length ∧
          (HomogArithDAG.degWires (emitStrassenDegsLoop d cvals wmap g rem hgs acc).1).getD
            (((emitStrassenDegsLoop d cvals wmap g rem hgs acc).2).getD k 0) 0 = k ∧
          (HomogArithDAG.polyWires (emitStrassenDegsLoop d cvals wmap g rem hgs acc).1).getD
            (((emitStrassenDegsLoop d cvals wmap g rem hgs acc).2).getD k 0) 0 =
            MvPolynomial.homogeneousComponent k (g.evalStep MvPolynomial.C MvPolynomial.X Pvals)) := by
  -- Note: let's prove exact size `ext.length ≤ ∑_{j = d+1-rem}^{d} (2j + 1) ≤ (d+1)^2` cleanly by induction on `rem`!
  intro rem
  induction rem with
  | zero =>
      intro _ hgs acc hval hlen hacc hwmap
      refine ⟨[], by simp [emitStrassenDegsLoop], by simp, by simpa [emitStrassenDegsLoop] using hlen,
        hval, hwmap, ?_⟩
      intro k hk
      have hkl : k < acc.length := by omega
      exact hacc k hkl
  | succ rem ih =>
      intro hrem hgs acc hval hlen hacc hwmap
      let k := (d + 1) - (rem + 1)
      have hkd : k ≤ d := by omega
      have hstep : ∃ (ext1 : List (HomogGate F n)),
          let res := emitStrassenDegsStep cvals wmap g k hgs
          res.1 = hgs ++ ext1 ∧
          ext1.length ≤ 2 * k + 1 ∧
          res.2 < res.1.length ∧
          HomogArithDAG.gatesValidFrom [] res.1 = true ∧
          (HomogArithDAG.degWires res.1).getD res.2 0 = k ∧
          (HomogArithDAG.polyWires res.1).getD res.2 0 =
            MvPolynomial.homogeneousComponent k (g.evalStep MvPolynomial.C MvPolynomial.X Pvals) := by
        by_cases hk0 : k = 0
        · have hs := HomogArithDAG.emitGate_spec hgs (.const (cvals.getD wmap.length 0)) hval rfl
          refine ⟨[.const (cvals.getD wmap.length 0)], ?_⟩
          simp only [emitStrassenDegsStep, hk0, ↓reduceIte]
          refine ⟨hs.eq_snoc, by simp, hs.out_lt, hs.valid, ?_, ?_⟩
          · rw [hs.deg_out]; rfl
          · rw [hs.poly_out]
            simp only [HomogGate.evalPolyStep, MvPolynomial.homogeneousComponent_zero, hcval_cur]
        · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
          cases g with
          | const c =>
              have hs := HomogArithDAG.emitGate_spec hgs (.zero k) hval rfl
              refine ⟨[.zero k], ?_⟩
              simp only [emitStrassenDegsStep, hk0, ↓reduceIte]
              refine ⟨hs.eq_snoc, by simp, hs.out_lt, hs.valid, ?_, ?_⟩
              · rw [hs.deg_out]; rfl
              · rw [hs.poly_out]
                simp only [HomogGate.evalPolyStep, ArithGate.evalStep]
                symm
                refine MvPolynomial.homogeneousComponent_eq_zero _ _ ?_
                calc (MvPolynomial.C c : MvPolynomial (Fin n) F).totalDegree = 0 :=
                      MvPolynomial.totalDegree_C c
                  _ < k := hk1
          | var i =>
              by_cases hkeq1 : k = 1
              · have hs := HomogArithDAG.emitGate_spec hgs (.var i) hval rfl
                refine ⟨[.var i], ?_⟩
                simp only [emitStrassenDegsStep, hkeq1, Nat.one_ne_zero, ↓reduceIte]
                refine ⟨hs.eq_snoc, by simp, hs.out_lt, hs.valid, ?_, ?_⟩
                · rw [hs.deg_out]; rfl
                · rw [hs.poly_out]
                  simp only [HomogGate.evalPolyStep, ArithGate.evalStep]
                  exact (MvPolynomial.homogeneousComponent_eq_self
                    (MvPolynomial.isHomogeneous_X F i)).symm
              · have hs := HomogArithDAG.emitGate_spec hgs (.zero k) hval rfl
                refine ⟨[.zero k], ?_⟩
                simp only [emitStrassenDegsStep, hk0, hkeq1, ↓reduceIte]
                refine ⟨hs.eq_snoc, by simp, hs.out_lt, hs.valid, ?_, ?_⟩
                · rw [hs.deg_out]; rfl
                · rw [hs.poly_out]
                  simp only [HomogGate.evalPolyStep, ArithGate.evalStep]
                  symm
                  refine MvPolynomial.homogeneousComponent_eq_zero' _ _ fun d hd => ?_
                  have hd0 : (MvPolynomial.X i : MvPolynomial (Fin n) F).coeff d ≠ 0 :=
                    MvPolynomial.mem_support_iff.mp hd
                  rw [MvPolynomial.coeff_X] at hd0
                  split_ifs at hd0 with h
                  · rw [← h]
                    simp only [Finsupp.degree_single]
                    omega
                  · exact absurd rfl hd0
          | add u w =>
              simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hg_valid
              have hu := hwmap u hg_valid.1 k hkd
              have hw := hwmap w hg_valid.2 k hkd
              have hga : (HomogGate.add (F := F) (n := n) ((wmap.getD u []).getD k 0)
                  ((wmap.getD w []).getD k 0)).valid (HomogArithDAG.degWires hgs) = true := by
                simp only [HomogGate.valid, Bool.and_eq_true, decide_eq_true_eq,
                  HomogArithDAG.degWires_length]
                exact ⟨⟨hu.1, hw.1⟩, hu.2.1.trans hw.2.1.symm⟩
              have hs := HomogArithDAG.emitGate_spec hgs
                (.add ((wmap.getD u []).getD k 0) ((wmap.getD w []).getD k 0)) hval hga
              refine ⟨[.add ((wmap.getD u []).getD k 0) ((wmap.getD w []).getD k 0)], ?_⟩
              simp only [emitStrassenDegsStep, hk0, ↓reduceIte]
              refine ⟨hs.eq_snoc, by simp, hs.out_lt, hs.valid, ?_, ?_⟩
              · rw [hs.deg_out]; simp only [HomogGate.degStep]; exact hu.2.1
              · rw [hs.poly_out]
                simp only [HomogGate.evalPolyStep, ArithGate.evalStep, hu.2.2, hw.2.2, map_add]
          | mul u w =>
              simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hg_valid
              obtain ⟨extm, heqm, hlenm, houtm, hvalm, hdegm, hpolm⟩ :=
                emitStrassenMulK_spec (cvals.getD u 0) (cvals.getD w 0)
                  (wmap.getD u []) (wmap.getD w []) k hk1 (Pvals.getD u 0) (Pvals.getD w 0)
                  (hcval_prev u hg_valid.1) (hcval_prev w hg_valid.2) hgs hval
                  (fun a ha1 hak => hwmap u hg_valid.1 a (le_trans hak hkd))
                  (fun b hb1 hbk => hwmap w hg_valid.2 b (le_trans hbk hkd))
              refine ⟨extm, ?_⟩
              simp only [emitStrassenDegsStep, hk0, ↓reduceIte]
              exact ⟨heqm, by omega, houtm, hvalm, hdegm, by simpa [ArithGate.evalStep] using hpolm⟩
      obtain ⟨ext1, heq1, hsz1, hout1, hval1, hdeg1, hpol1⟩ := hstep
      set res := emitStrassenDegsStep cvals wmap g k hgs
      set hgs1 := res.1
      set wk := res.2
      have hwmap1 : ∀ u < wmap.length, ∀ k' ≤ d,
          (wmap.getD u []).getD k' 0 < hgs1.length ∧
          (HomogArithDAG.degWires hgs1).getD ((wmap.getD u []).getD k' 0) 0 = k' ∧
          (HomogArithDAG.polyWires hgs1).getD ((wmap.getD u []).getD k' 0) 0 =
            MvPolynomial.homogeneousComponent k' (Pvals.getD u 0) := by
        intro u hu k' hk'
        have h0 := hwmap u hu k' hk'
        refine ⟨by rw [heq1, List.length_append]; omega, ?_, ?_⟩
        · rw [heq1, HomogArithDAG.degWires_getD_append_left _ _ h0.1]; exact h0.2.1
        · rw [heq1, HomogArithDAG.polyWires_getD_append_left _ _ h0.1]; exact h0.2.2
      have hacc1 : ∀ k' < (acc ++ [wk]).length,
          (acc ++ [wk]).getD k' 0 < hgs1.length ∧
          (HomogArithDAG.degWires hgs1).getD ((acc ++ [wk]).getD k' 0) 0 = k' ∧
          (HomogArithDAG.polyWires hgs1).getD ((acc ++ [wk]).getD k' 0) 0 =
            MvPolynomial.homogeneousComponent k' (g.evalStep MvPolynomial.C MvPolynomial.X Pvals) := by
        intro k' hk'
        rw [List.length_append, List.length_singleton] at hk'
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hlt | rfl
        · have h0 := hacc k' hlt
          rw [getD_append_left' acc [wk] 0 hlt]
          refine ⟨by rw [heq1, List.length_append]; omega, ?_, ?_⟩
          · rw [heq1, HomogArithDAG.degWires_getD_append_left _ _ h0.1]; exact h0.2.1
          · rw [heq1, HomogArithDAG.polyWires_getD_append_left _ _ h0.1]; exact h0.2.2
        · rw [getD_snoc_self', hlen]
          exact ⟨hout1, hdeg1, hpol1⟩
      have hlen1 : (acc ++ [wk]).length = (d + 1) - rem := by
        rw [List.length_append, List.length_singleton, hlen]; omega
      obtain ⟨ext2, heq2, hsz2, hlen2, hval2, hwmap2, hres2⟩ :=
        ih (by omega) hgs1 (acc ++ [wk]) hval1 hlen1 hacc1 hwmap1
      have hloop_eq : emitStrassenDegsLoop d cvals wmap g (rem + 1) hgs acc =
          emitStrassenDegsLoop d cvals wmap g rem hgs1 (acc ++ [wk]) := by
        rw [emitStrassenDegsLoop]
      simp only [hloop_eq]
      refine ⟨ext1 ++ ext2, ?_, ?_, hlen2, hval2, hwmap2, hres2⟩
      · rw [heq2, heq1, List.append_assoc]
      · have hk_eq : (d + 1) - rem = k + 1 := by omega
        have hk1_le : k + 1 ≤ d + 1 := by omega
        have hsq1 : (k + 1) ^ 2 ≤ (d + 1) ^ 2 := Nat.pow_le_pow_left hk1_le 2
        have hsq0 : k ^ 2 ≤ (d + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have hlin : (2 * k + 1) + ((d + 1) ^ 2 - (k + 1) ^ 2) = (d + 1) ^ 2 - k ^ 2 := by
          zify [hsq1, hsq0]; ring
        rw [hk_eq] at hsz2
        calc (ext1 ++ ext2).length = ext1.length + ext2.length := List.length_append
          _ ≤ (2 * k + 1) + ((d + 1) ^ 2 - (k + 1) ^ 2) := Nat.add_le_add hsz1 hsz2
          _ = (d + 1) ^ 2 - ((d + 1) - (rem + 1)) ^ 2 := hlin

private theorem strassenLoop_spec {F : Type} [CommSemiring F] {n : Nat}
    (d : Nat) (cvals : List F) (rest : List (ArithGate F n)) :
    ∀ (pref : List (ArithGate F n)) (wmap : List (List Nat)) (hgs : List (HomogGate F n)),
      wmap.length = pref.length →
      ArithDAG.gatesValidFrom pref.length rest = true →
      (∀ u < pref.length + rest.length,
        cvals.getD u 0 =
          ((ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
            (pref ++ rest)).getD u 0).coeff 0) →
      HomogArithDAG.gatesValidFrom [] hgs = true →
      (∀ u < wmap.length, ∀ k ≤ d,
        (wmap.getD u []).getD k 0 < hgs.length ∧
        (HomogArithDAG.degWires hgs).getD ((wmap.getD u []).getD k 0) 0 = k ∧
        (HomogArithDAG.polyWires hgs).getD ((wmap.getD u []).getD k 0) 0 =
          MvPolynomial.homogeneousComponent k
            ((ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
              pref).getD u 0)) →
      ∃ ext : List (HomogGate F n),
        (strassenLoop d cvals rest wmap hgs).2 = hgs ++ ext ∧
        ext.length ≤ rest.length * (d + 1) ^ 2 ∧
        (strassenLoop d cvals rest wmap hgs).1.length = wmap.length + rest.length ∧
        HomogArithDAG.gatesValidFrom [] (strassenLoop d cvals rest wmap hgs).2 = true ∧
        ∀ u < wmap.length + rest.length, ∀ k ≤ d,
          ((strassenLoop d cvals rest wmap hgs).1.getD u []).getD k 0 <
            (strassenLoop d cvals rest wmap hgs).2.length ∧
          (HomogArithDAG.degWires (strassenLoop d cvals rest wmap hgs).2).getD
            (((strassenLoop d cvals rest wmap hgs).1.getD u []).getD k 0) 0 = k ∧
          (HomogArithDAG.polyWires (strassenLoop d cvals rest wmap hgs).2).getD
            (((strassenLoop d cvals rest wmap hgs).1.getD u []).getD k 0) 0 =
            MvPolynomial.homogeneousComponent k
              ((ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
                (pref ++ rest)).getD u 0) := by
  induction rest with
  | nil =>
      intro pref wmap hgs _ _ _ hval hwmap
      refine ⟨[], by simp [strassenLoop], by simp, by simp [strassenLoop], hval, ?_⟩
      simpa [strassenLoop] using hwmap
  | cons g rest ih =>
      intro pref wmap hgs hwlen hrest_val hcvals hval hwmap
      simp only [ArithDAG.gatesValidFrom, Bool.and_eq_true] at hrest_val
      have hg_valid : g.valid wmap.length = true := by simpa [hwlen] using hrest_val.1
      let Pvals := ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X pref
      have hev_snoc :
          ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
            (pref ++ [g]) =
            Pvals ++ [g.evalStep MvPolynomial.C MvPolynomial.X Pvals] := by
        simp [Pvals, ArithDAG.evalWires]
      have hsplit : pref ++ g :: rest = (pref ++ [g]) ++ rest := by simp [List.append_assoc]
      have hcval_cur :
          cvals.getD wmap.length 0 =
            (g.evalStep MvPolynomial.C MvPolynomial.X Pvals).coeff 0 := by
        have hlt : pref.length < pref.length + (g :: rest).length := by simp
        have h0 := hcvals pref.length hlt
        rw [hsplit, evalWires_getD_append_left MvPolynomial.C MvPolynomial.X (pref ++ [g]) rest
          (by simp), hev_snoc, ← ArithDAG.evalWires_length MvPolynomial.C MvPolynomial.X pref,
          getD_snoc_self'] at h0
        simpa [hwlen] using h0
      have hcval_prev : ∀ u < wmap.length, cvals.getD u 0 = (Pvals.getD u 0).coeff 0 := by
        intro u hu
        have hlt : u < pref.length + (g :: rest).length := by omega
        have h0 := hcvals u hlt
        have hu_pref : u < pref.length := by omega
        rwa [hsplit, evalWires_getD_append_left MvPolynomial.C MvPolynomial.X (pref ++ [g]) rest
          (by simp; omega), evalWires_getD_append_left MvPolynomial.C MvPolynomial.X pref [g]
          hu_pref] at h0
      obtain ⟨ext1, heq1, hsz1, hrow_len, hval1, hwmap_old, hrow⟩ :=
        emitStrassenDegsLoop_spec d cvals wmap g Pvals hg_valid hcval_cur hcval_prev (d + 1)
          (le_refl _) hgs [] hval (by simp) (fun k hk => by cases hk) hwmap
      set hgs1 := (emitStrassenDegsLoop d cvals wmap g (d + 1) hgs []).1
      set row := (emitStrassenDegsLoop d cvals wmap g (d + 1) hgs []).2
      have hwmap1 : ∀ u < (wmap ++ [row]).length, ∀ k ≤ d,
          ((wmap ++ [row]).getD u []).getD k 0 < hgs1.length ∧
          (HomogArithDAG.degWires hgs1).getD (((wmap ++ [row]).getD u []).getD k 0) 0 = k ∧
          (HomogArithDAG.polyWires hgs1).getD (((wmap ++ [row]).getD u []).getD k 0) 0 =
            MvPolynomial.homogeneousComponent k
              ((ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
                (pref ++ [g])).getD u 0) := by
        intro u hu k hk
        rw [List.length_append, List.length_singleton] at hu
        rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
        · rw [getD_append_left' wmap [row] [] hlt,
            evalWires_getD_append_left MvPolynomial.C MvPolynomial.X pref [g] (by omega)]
          exact hwmap_old u hlt k hk
        · rw [getD_snoc_self', hev_snoc, hwlen,
            ← ArithDAG.evalWires_length MvPolynomial.C MvPolynomial.X pref, getD_snoc_self']
          exact hrow k hk
      have hrest1 : ArithDAG.gatesValidFrom (pref ++ [g]).length rest = true := by
        simpa [hwlen, List.length_append] using hrest_val.2
      have hcvals1 : ∀ u < (pref ++ [g]).length + rest.length,
          cvals.getD u 0 =
            ((ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
              ((pref ++ [g]) ++ rest)).getD u 0).coeff 0 := by
        intro u hu
        rw [← hsplit]
        exact hcvals u (by simp only [List.length_append, List.length_cons,
          List.length_nil] at hu ⊢; omega)
      obtain ⟨ext2, heq2, hsz2, hlen2, hval2, hwmap2⟩ :=
        ih (pref ++ [g]) (wmap ++ [row]) hgs1 (by simp [hwlen]) hrest1 hcvals1 hval1 hwmap1
      refine ⟨ext1 ++ ext2, ?_, ?_, ?_, hval2, ?_⟩
      · change (strassenLoop d cvals rest (wmap ++ [row]) hgs1).2 = _
        rw [heq2, heq1, List.append_assoc]
      · simp only [List.length_append, List.length_cons]
        rw [Nat.succ_mul, Nat.add_comm (rest.length * (d + 1) ^ 2)]
        have h1 : ext1.length ≤ (d + 1) ^ 2 := by simpa using hsz1
        omega
      · change (strassenLoop d cvals rest (wmap ++ [row]) hgs1).1.length = _
        rw [hlen2]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · intro u hu k hk
        change ((strassenLoop d cvals rest (wmap ++ [row]) hgs1).1.getD u []).getD k 0 <
            (strassenLoop d cvals rest (wmap ++ [row]) hgs1).2.length ∧ _
        rw [hsplit]
        exact hwmap2 u (by simp only [List.length_append, List.length_cons,
          List.length_nil, hwlen] at hu ⊢; omega) k hk

private theorem list_map_range_sum {M : Type} [AddCommMonoid M] (f : Nat → M) :
    ∀ n : Nat, ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i
  | 0 => by simp
  | n + 1 => by
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, Finset.sum_range_succ, list_map_range_sum f n]

private theorem getD_le_sum_of_lt {xs : List Nat} {w : Nat} (hw : w < xs.length) :
    xs.getD w 0 ≤ xs.sum := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw, Option.getD_some]
  exact List.le_sum_of_mem (List.getElem_mem hw)

/-- **Strassen Homogenization Theorem (`strassen_homogenization`):**
For every well-formed `ArithDAG F n` `C` of size `s` and target degree `d`:
1. Each `strassenHomogenizeAt C d k` (`k ≤ d`) is a well-formed `HomogArithDAG F n` of size
   at most `s * (d + 1) ^ 2 + 1` and exact syntactic degree `k`, computing
   `MvPolynomial.homogeneousComponent k C.toMvPoly`.
2. If `C.toMvPoly.totalDegree ≤ d`, then `strassenHomogenizeSum C d` is a well-formed
   `ArithDAG F n` of size at most `2 * C.size * (d + 1) ^ 2 + d + 2` computing `C.toMvPoly`.
3. If `C.toMvPoly.IsHomogeneous d`, then `(strassenHomogenizeAt C d d).toMvPoly = C.toMvPoly`. -/
theorem strassen_homogenization {F : Type} [CommSemiring F] {n : Nat}
    (C : ArithDAG F n) (hWF : C.WellFormed) (d : Nat) :
    (∀ k ≤ d,
      (strassenHomogenizeAt C d k).WellFormed = true ∧
      (strassenHomogenizeAt C d k).size ≤ C.size * (d + 1) ^ 2 + 1 ∧
      (strassenHomogenizeAt C d k).degree = k ∧
      (strassenHomogenizeAt C d k).toMvPoly = MvPolynomial.homogeneousComponent k C.toMvPoly) ∧
    (C.toMvPoly.totalDegree ≤ d →
      (strassenHomogenizeSum C d).WellFormed ∧
      (strassenHomogenizeSum C d).size ≤ 2 * C.size * (d + 1) ^ 2 + d + 2 ∧
      (strassenHomogenizeSum C d).toMvPoly = C.toMvPoly) ∧
    (C.toMvPoly.IsHomogeneous d →
      (strassenHomogenizeAt C d d).toMvPoly = C.toMvPoly) := by
  have hcvals : ∀ u < ([] : List (ArithGate F n)).length + C.gates.length,
      (arithConstWires C.gates).getD u 0 =
        ((ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
          ([] ++ C.gates)).getD u 0).coeff 0 := by
    intro u hu
    simp only [List.length_nil, Nat.zero_add, List.nil_append] at hu ⊢
    exact arithConstWires_eq_coeff_zero C.gates u hu
  have hloop := strassenLoop_spec d (arithConstWires C.gates) C.gates [] [] [] rfl hWF.1 hcvals
    rfl (fun _ h0 => by cases h0)
  obtain ⟨ext, heq, hsz, hwlen, hval, hwmap⟩ := hloop
  set wmap := (strassenLoop d (arithConstWires C.gates) C.gates [] []).1
  set hgs := (strassenLoop d (arithConstWires C.gates) C.gates [] []).2
  have hout_spec : ∀ k ≤ d,
      (wmap.getD C.output []).getD k 0 < hgs.length ∧
      (HomogArithDAG.degWires hgs).getD ((wmap.getD C.output []).getD k 0) 0 = k ∧
      (HomogArithDAG.polyWires hgs).getD ((wmap.getD C.output []).getD k 0) 0 =
        MvPolynomial.homogeneousComponent k C.toMvPoly := by
    intro k hk
    have h0 := hwmap C.output (by simpa using hWF.2) k hk
    simpa [ArithDAG.toMvPoly, ArithDAG.evalRing] using h0
  have hne : hgs.isEmpty = false := by
    have hlt0 := (hout_spec 0 (Nat.zero_le d)).1
    by_contra h
    simp only [Bool.not_eq_false, List.isEmpty_iff] at h
    rw [h, List.length_nil] at hlt0
    exact Nat.not_lt_zero _ hlt0
  have hpart1 : ∀ k ≤ d,
      (strassenHomogenizeAt C d k).WellFormed = true ∧
      (strassenHomogenizeAt C d k).size ≤ C.size * (d + 1) ^ 2 + 1 ∧
      (strassenHomogenizeAt C d k).degree = k ∧
      (strassenHomogenizeAt C d k).toMvPoly = MvPolynomial.homogeneousComponent k C.toMvPoly := by
    intro k hk
    have hok := hout_spec k hk
    have hne' : (strassenLoop d (arithConstWires C.gates) C.gates [] []).2.isEmpty = false := hne
    simp only [strassenHomogenizeAt, hne', Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_, hok.2.1, hok.2.2⟩
    · simp only [HomogArithDAG.WellFormed, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hval, hok.1⟩
    · change hgs.length ≤ C.gates.length * (d + 1) ^ 2 + 1
      rw [heq, List.nil_append]; omega
  refine ⟨hpart1, ?_, ?_⟩
  · intro hdeg
    dsimp only [strassenHomogenizeSum]
    obtain ⟨cwext, cgext, hcw_eq, hcw_len, hcg_eq, hcg_len, hag_val, hcwm, hcev⟩ :=
      compileHomogGatesLoop_spec hgs [] [] [] [] rfl rfl hval rfl
        (fun _ h0 => by cases h0) (fun _ h0 => by cases h0)
    set cwmap := (compileHomogGatesLoop hgs [] []).1
    set ags := (compileHomogGatesLoop hgs [] []).2
    let outWires := (List.range (d + 1)).map fun k =>
      cwmap.getD ((wmap.getD C.output []).getD k 0) 0
    let M := (multDepthWires ags).sum
    let B := (binDepthWires ags).sum
    have hout_mem : ∀ w ∈ outWires, w < ags.length ∧
        (multDepthWires ags).getD w 0 ≤ M ∧ (binDepthWires ags).getD w 0 ≤ B := by
      intro w hw
      simp only [outWires, List.mem_map, List.mem_range] at hw
      obtain ⟨k, hk, rfl⟩ := hw
      have hkd : k ≤ d := Nat.lt_succ_iff.mp hk
      have hok := hout_spec k hkd
      have hw_lt : cwmap.getD ((wmap.getD C.output []).getD k 0) 0 < ags.length :=
        hcwm _ (by rw [hcw_eq, List.nil_append, hcw_len]; exact hok.1)
      refine ⟨hw_lt, getD_le_sum_of_lt (by simpa using hw_lt),
        getD_le_sum_of_lt (by simpa using hw_lt)⟩
    obtain ⟨bext, hb_eq, hb_len, hb_out, hb_val, _, _, hb_pol⟩ :=
      emitBalancedSum_spec outWires M B ags hag_val hout_mem
    refine ⟨⟨hb_val, hb_out⟩, ?_, ?_⟩
    · change (emitBalancedSum ags outWires).1.length ≤ 2 * C.gates.length * (d + 1) ^ 2 + d + 2
      have hne_out : outWires.isEmpty = false := by simp [outWires]
      rw [hne_out] at hb_len
      have hags_len : ags.length ≤ 2 * (C.gates.length * (d + 1) ^ 2) := by
        rw [hcg_eq, List.nil_append]
        have hhgs_len : hgs.length ≤ C.gates.length * (d + 1) ^ 2 := by
          rw [heq, List.nil_append]; exact hsz
        omega
      rw [hb_eq, List.length_append]
      have hout_len : outWires.length = d + 1 := by simp [outWires]
      simp only [Bool.false_eq_true, ↓reduceIte, hout_len] at hb_len
      rw [← Nat.mul_assoc] at hags_len
      omega
    · change (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
          (emitBalancedSum ags outWires).1).getD (emitBalancedSum ags outWires).2 0 =
        C.toMvPoly
      rw [hb_pol]
      have hmap : outWires.map (fun w =>
            (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
              ags).getD w 0) =
          (List.range (d + 1)).map fun k => MvPolynomial.homogeneousComponent k C.toMvPoly := by
        simp only [outWires, List.map_map]
        refine List.map_congr_left fun k hk => ?_
        dsimp only [Function.comp_apply]
        have hkd : k ≤ d := Nat.lt_succ_iff.mp (List.mem_range.mp hk)
        have hok := hout_spec k hkd
        have hu_cw : (wmap.getD C.output []).getD k 0 < cwmap.length := by
          rw [hcw_eq, List.nil_append, hcw_len]; exact hok.1
        have hev_k := hcev _ hu_cw
        change (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
            ags).getD (cwmap.getD ((wmap.getD C.output []).getD k 0) 0) 0 =
          (HomogArithDAG.polyWires hgs).getD ((wmap.getD C.output []).getD k 0) 0 at hev_k
        rw [hev_k, hok.2.2]
      rw [hmap, list_map_range_sum]
      have hsub : Finset.range (C.toMvPoly.totalDegree + 1) ⊆ Finset.range (d + 1) :=
        fun x hx => Finset.mem_range.mpr
          (Nat.lt_of_lt_of_le (Finset.mem_range.mp hx) (Nat.succ_le_succ hdeg))
      calc ∑ i ∈ Finset.range (d + 1), MvPolynomial.homogeneousComponent i C.toMvPoly
          = ∑ i ∈ Finset.range (C.toMvPoly.totalDegree + 1),
              MvPolynomial.homogeneousComponent i C.toMvPoly := by
              symm
              refine Finset.sum_subset hsub fun i _ hni => ?_
              have hlt : C.toMvPoly.totalDegree < i := by
                by_contra hc
                exact hni (Finset.mem_range.mpr (by omega))
              exact MvPolynomial.homogeneousComponent_eq_zero i C.toMvPoly hlt
        _ = C.toMvPoly := MvPolynomial.sum_homogeneousComponent C.toMvPoly
  · intro hhom
    rw [(hpart1 d (le_refl d)).2.2.2]
    exact MvPolynomial.homogeneousComponent_eq_self hhom
