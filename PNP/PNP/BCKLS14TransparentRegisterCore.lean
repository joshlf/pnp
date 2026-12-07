/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Ring.Pi
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Transparent Register Programs and Catalytic Restoration

This module sets up the register model of Buhrman, Cleve, Koucký, Loff, and Speelman,
*Computing with a full memory: catalytic space* (*STOC 2014*, pp. 857–866), over an arbitrary,
possibly non-commutative, ring `R`.

1. **Instructions (`Instr R ι ρ`).** Registers are indexed by an arbitrary type `ρ` (the usual
   `m`-register case is `ρ = Fin m`) and inputs by `ι`. Every instruction adds a quantity to a
   single target register `t`:
   * `addConst t c`: `τ t ← τ t + c`;
   * `addInput t k c`: `τ t ← τ t + c · x k` (read-only input access);
   * `addLin t i c`: `τ t ← τ t + c · τ i` with `t ≠ i`;
   * `addMul t i j c`: `τ t ← τ t + c · τ i · τ j` with `t ≠ i` and `t ≠ j`;
   * `addPowMul t i j e₁ e₂ c`: `τ t ← τ t + c · τ i ^ e₁ · τ j ^ e₂` with `t ≠ i`, `t ≠ j`.
   The side conditions are part of the syntax, so every instruction is reversible: its inverse
   `Instr.inv` negates the coefficient.

2. **Programs and exact reversibility.** A program is a list of instructions executed from head
   to tail (`exec`). Its syntactic inverse `Prog.inv` has the same length, and
   `exec_inv_exec`/`exec_exec_inv` show that `exec (Prog.inv P)` and `exec P` are mutually inverse for
   every input and every initial register state.

3. **Transparent computation (`Translates`, `Computes`, `ComputesInto`).** A program
   transparently and cleanly computes a vector `v` if it maps *every* initial state `τ` to
   `τ + v`. For a single target `t` this is `ComputesInto P t f`: register `t` gains `f x` and
   every other register returns to its exact initial content (`computesInto_iff`). Translations
   add under concatenation and negate under inversion.

4. **The four-call product identity (`transparent_mul_compress`).** If `P_A` computes `A` into
   `a` and `P_B` computes `B` into `b`, the program
   `addMul t a b c ; P_A ; addMul t a b (-c) ; P_B ; addMul t a b c ; P_A⁻¹ ; addMul t a b (-c) ;
   P_B⁻¹` computes `c · A · B` into `t` and restores every other register. It has length
   `2 (|P_A| + |P_B|) + 4` and uses only the two auxiliary registers `a` and `b`.

5. **Clean restoration of garbage (`computesInto_cleanup`).** A program that adds `f` to one
   register but leaves garbage elsewhere becomes clean when sandwiched as
   `r ← r - t ; Q ; r ← r + t ; Q⁻¹` for a register `r` that `Q` avoids; this is the cleaning step
   described by Buhrman et al. right after their Definition 1.

6. **Flat blocks (`Flat`, `exec_flat`) and sandwiches.** A block whose instructions never read a
   register written by the block acts as one simultaneous update. `exec_sandwich` and
   `exec_double_sandwich` evaluate the two- and four-call patterns behind the unbounded-sum and
   powering constructions of Buhrman et al. (their Lemmas 5 and 10) in terms of block deltas.
-/

namespace PNP.BCKLS14

/-! ### 1. Instructions -/

/-- Reversible register instructions over a ring `R`, with inputs indexed by `ι` and registers
indexed by `ρ`. Each instruction adds a quantity to one target register; the inequality
hypotheses guarantee that the target is never read by its own instruction. -/
inductive Instr (R : Type*) (ι : Type*) (ρ : Type*) : Type _ where
  -- `τ t ← τ t + c`.
  | addConst (t : ρ) (c : R) : Instr R ι ρ
  -- `τ t ← τ t + c · x k`.
  | addInput (t : ρ) (k : ι) (c : R) : Instr R ι ρ
  -- `τ t ← τ t + c · τ i`.
  | addLin (t i : ρ) (hi : t ≠ i) (c : R) : Instr R ι ρ
  -- `τ t ← τ t + c · τ i · τ j`.
  | addMul (t i j : ρ) (hi : t ≠ i) (hj : t ≠ j) (c : R) : Instr R ι ρ
  -- `τ t ← τ t + c · τ i ^ e₁ · τ j ^ e₂`.
  | addPowMul (t i j : ρ) (hi : t ≠ i) (hj : t ≠ j) (e₁ e₂ : ℕ) (c : R) : Instr R ι ρ

namespace Instr

variable {R : Type*} {ι : Type*} {ρ : Type*}

/-- The register written by an instruction. -/
def target (I : Instr R ι ρ) : ρ :=
  match I with
  | addConst t _ => t
  | addInput t _ _ => t
  | addLin t _ _ _ => t
  | addMul t _ _ _ _ _ => t
  | addPowMul t _ _ _ _ _ _ _ => t

/-- `I.Reads r` holds when the increment computed by `I` depends on register `r`. -/
def Reads (I : Instr R ι ρ) (r : ρ) : Prop :=
  match I with
  | addConst _ _ => False
  | addInput _ _ _ => False
  | addLin _ i _ _ => r = i
  | addMul _ i j _ _ _ => r = i ∨ r = j
  | addPowMul _ i j _ _ _ _ _ => r = i ∨ r = j

/-- The registers mentioned by an instruction: its target followed by the registers it reads. -/
def regs (I : Instr R ι ρ) : List ρ :=
  match I with
  | addConst t _ => [t]
  | addInput t _ _ => [t]
  | addLin t i _ _ => [t, i]
  | addMul t i j _ _ _ => [t, i, j]
  | addPowMul t i j _ _ _ _ _ => [t, i, j]

/-- The quantity added to the target register, as a function of the input and current state. -/
def val [Ring R] (I : Instr R ι ρ) (x : ι → R) (τ : ρ → R) : R :=
  match I with
  | addConst _ c => c
  | addInput _ k c => c * x k
  | addLin _ i _ c => c * τ i
  | addMul _ i j _ _ c => c * τ i * τ j
  | addPowMul _ i j _ _ e₁ e₂ c => c * τ i ^ e₁ * τ j ^ e₂

/-- The inverse instruction: the same target and operands with the coefficient negated. -/
def inv [Neg R] (I : Instr R ι ρ) : Instr R ι ρ :=
  match I with
  | addConst t c => addConst t (-c)
  | addInput t k c => addInput t k (-c)
  | addLin t i hi c => addLin t i hi (-c)
  | addMul t i j hi hj c => addMul t i j hi hj (-c)
  | addPowMul t i j hi hj e₁ e₂ c => addPowMul t i j hi hj e₁ e₂ (-c)

/-- An instruction never reads its own target register. -/
theorem not_reads_target (I : Instr R ι ρ) : ¬ I.Reads I.target := by
  cases I with
  | addConst t c => simp [Reads]
  | addInput t k c => simp [Reads]
  | addLin t i hi c => simpa [Reads, target] using hi
  | addMul t i j hi hj c => simp [Reads, target, hi, hj]
  | addPowMul t i j hi hj e₁ e₂ c => simp [Reads, target, hi, hj]

/-- The target is the first mentioned register. -/
theorem target_mem_regs (I : Instr R ι ρ) : I.target ∈ I.regs := by
  cases I <;> simp [regs, target]

/-- Every register read by an instruction is mentioned by it. -/
theorem mem_regs_of_reads {I : Instr R ι ρ} {r : ρ} (h : I.Reads r) : r ∈ I.regs := by
  cases I <;> simp_all [Reads, regs]

/-- The increment depends only on the registers the instruction reads. -/
theorem val_congr [Ring R] (I : Instr R ι ρ) (x : ι → R) {τ τ' : ρ → R}
    (h : ∀ r, I.Reads r → τ r = τ' r) : I.val x τ = I.val x τ' := by
  cases I with
  | addConst t c => rfl
  | addInput t k c => rfl
  | addLin t i hi c => simp [val, h i (by simp [Reads])]
  | addMul t i j hi hj c =>
    simp [val, h i (by simp [Reads]), h j (by simp [Reads])]
  | addPowMul t i j hi hj e₁ e₂ c =>
    simp [val, h i (by simp [Reads]), h j (by simp [Reads])]

/-- Inversion preserves the target register. -/
@[simp] theorem target_inv [Neg R] (I : Instr R ι ρ) : I.inv.target = I.target := by
  cases I <;> rfl

/-- Inversion preserves the read set. -/
@[simp] theorem reads_inv [Neg R] (I : Instr R ι ρ) (r : ρ) : I.inv.Reads r ↔ I.Reads r := by
  cases I <;> rfl

/-- Inversion preserves the mentioned registers. -/
@[simp] theorem regs_inv [Neg R] (I : Instr R ι ρ) : I.inv.regs = I.regs := by
  cases I <;> rfl

/-- The inverse instruction adds the negated increment. -/
@[simp] theorem val_inv [Ring R] (I : Instr R ι ρ) (x : ι → R) (τ : ρ → R) :
    I.inv.val x τ = -I.val x τ := by
  cases I <;> simp [inv, val, neg_mul]

/-- Inversion is an involution. -/
@[simp] theorem inv_inv [InvolutiveNeg R] (I : Instr R ι ρ) : I.inv.inv = I := by
  cases I <;> simp [inv]

variable [DecidableEq ρ]

/-- One execution step: add the increment to the target register. -/
def step [Ring R] (I : Instr R ι ρ) (x : ι → R) (τ : ρ → R) : ρ → R :=
  Function.update τ I.target (τ I.target + I.val x τ)

/-- A step is the translation of the state by a single-register vector. -/
theorem step_eq_add_single [Ring R] (I : Instr R ι ρ) (x : ι → R) (τ : ρ → R) :
    I.step x τ = τ + Pi.single I.target (I.val x τ) := by
  funext r
  by_cases hr : r = I.target
  · subst hr
    simp [step]
  · simp [step, hr]

/-- A step changes only the target register. -/
theorem step_apply_of_ne [Ring R] (I : Instr R ι ρ) (x : ι → R) (τ : ρ → R) {r : ρ}
    (hr : r ≠ I.target) : I.step x τ r = τ r := by
  simp [step, Function.update_of_ne hr]

/-- The value of the target after a step. -/
@[simp] theorem step_apply_target [Ring R] (I : Instr R ι ρ) (x : ι → R) (τ : ρ → R) :
    I.step x τ I.target = τ I.target + I.val x τ := by
  simp [step]

/-- Running an instruction and then its inverse restores every register. -/
theorem inv_step_step [Ring R] (I : Instr R ι ρ) (x : ι → R) (τ : ρ → R) :
    I.inv.step x (I.step x τ) = τ := by
  have hval : I.val x (I.step x τ) = I.val x τ := by
    refine I.val_congr x (fun r hr => ?_)
    refine I.step_apply_of_ne x τ ?_
    rintro rfl
    exact I.not_reads_target hr
  rw [step_eq_add_single I.inv, target_inv, val_inv, hval, step_eq_add_single, add_assoc,
    ← Pi.single_add, add_neg_cancel, Pi.single_zero, add_zero]

/-- Running the inverse of an instruction and then the instruction restores every register. -/
theorem step_inv_step [Ring R] (I : Instr R ι ρ) (x : ι → R) (τ : ρ → R) :
    I.step x (I.inv.step x τ) = τ := by
  simpa using I.inv.inv_step_step x τ

end Instr

/-! ### 2. Programs and reversibility -/

/-- A register program is a list of instructions, executed from head to tail. -/
abbrev Prog (R : Type*) (ι : Type*) (ρ : Type*) : Type _ := List (Instr R ι ρ)

variable {R : Type*} {ι : Type*} {ρ : Type*}

section Exec

variable [DecidableEq ρ] [Ring R]

/-- Execute a program on input `x` and initial register state `τ`. -/
def exec (P : Prog R ι ρ) (x : ι → R) (τ : ρ → R) : ρ → R :=
  P.foldl (fun σ I => I.step x σ) τ

/-- The empty program is the identity. -/
@[simp] theorem exec_nil (x : ι → R) (τ : ρ → R) : exec ([] : Prog R ι ρ) x τ = τ := rfl

/-- Executing `I :: P` runs `I` first. -/
@[simp] theorem exec_cons (I : Instr R ι ρ) (P : Prog R ι ρ) (x : ι → R) (τ : ρ → R) :
    exec (I :: P) x τ = exec P x (I.step x τ) := rfl

/-- Concatenation is sequential composition. -/
@[simp] theorem exec_append (P Q : Prog R ι ρ) (x : ι → R) (τ : ρ → R) :
    exec (P ++ Q) x τ = exec Q x (exec P x τ) := by
  simp [exec, List.foldl_append]

/-- A one-instruction program is one step. -/
theorem exec_singleton (I : Instr R ι ρ) (x : ι → R) (τ : ρ → R) :
    exec [I] x τ = I.step x τ := rfl

end Exec

namespace Prog

/-- The syntactic inverse: invert every instruction and reverse the order. -/
def inv [Neg R] (P : Prog R ι ρ) : Prog R ι ρ := (P.map Instr.inv).reverse

/-- The inverse has the same length. -/
@[simp] theorem length_inv [Neg R] (P : Prog R ι ρ) : (Prog.inv P).length = P.length := by
  simp [inv]

/-- Inverse of the empty program. -/
@[simp] theorem inv_nil [Neg R] : Prog.inv ([] : Prog R ι ρ) = [] := rfl

/-- Inverse of a cons. -/
@[simp] theorem inv_cons [Neg R] (I : Instr R ι ρ) (P : Prog R ι ρ) :
    Prog.inv (I :: P) = (Prog.inv P) ++ [I.inv] := by
  simp [inv]

/-- Inverse of a concatenation reverses the order of the pieces. -/
@[simp] theorem inv_append [Neg R] (P Q : Prog R ι ρ) : Prog.inv (P ++ Q) = (Prog.inv Q) ++ (Prog.inv P) := by
  simp [inv]

/-- Program inversion is an involution. -/
@[simp] theorem inv_inv [InvolutiveNeg R] (P : Prog R ι ρ) : Prog.inv (Prog.inv P) = P := by
  simp [inv, List.map_reverse, Function.comp_def]

/-- Membership in the inverse program. -/
theorem mem_inv [Neg R] {P : Prog R ι ρ} {J : Instr R ι ρ} :
    J ∈ (Prog.inv P) ↔ ∃ I ∈ P, I.inv = J := by
  simp [inv]

end Prog

section Reversibility

variable [DecidableEq ρ] [Ring R]

/-- **Exact reversibility.** The inverse program undoes the program on every state. -/
theorem exec_inv_exec (P : Prog R ι ρ) (x : ι → R) (τ : ρ → R) :
    exec (Prog.inv P) x (exec P x τ) = τ := by
  induction P generalizing τ with
  | nil => rfl
  | cons I P ih =>
    simp only [exec_cons, Prog.inv_cons, exec_append, ih]
    exact I.inv_step_step x τ

/-- The program undoes its inverse on every state. -/
theorem exec_exec_inv (P : Prog R ι ρ) (x : ι → R) (τ : ρ → R) :
    exec P x (exec (Prog.inv P) x τ) = τ := by
  simpa using exec_inv_exec (Prog.inv P) x τ

/-- Exact reversibility in the form used in the literature: `P⁻¹` undoes `P`. -/
theorem exec_rev_inv (P : Prog R ι ρ) (x : ι → R) (τ : ρ → R) :
    exec (Prog.inv P) x (exec P x τ) = τ :=
  exec_inv_exec P x τ

/-- Every program acts as a bijection of the register states. -/
theorem exec_bijective (P : Prog R ι ρ) (x : ι → R) : Function.Bijective (exec P x) :=
  ⟨Function.LeftInverse.injective (g := exec (Prog.inv P) x) (exec_inv_exec P x),
    Function.RightInverse.surjective (g := exec (Prog.inv P) x) (exec_exec_inv P x)⟩

end Reversibility

/-! ### 3. Transparent computation -/

section Transparent

variable [DecidableEq ρ] [Ring R]

/-- `Translates P x v`: on input `x`, the program maps every initial state `τ` to `τ + v`. -/
def Translates (P : Prog R ι ρ) (x : ι → R) (v : ρ → R) : Prop :=
  ∀ τ : ρ → R, exec P x τ = τ + v

/-- `Computes P f`: on every input `x`, the program transparently and cleanly adds the vector
`f x` to the registers, whatever their initial content. -/
def Computes (P : Prog R ι ρ) (f : (ι → R) → ρ → R) : Prop :=
  ∀ x, Translates P x (f x)

/-- `ComputesInto P t f`: the program adds `f x` to register `t` and restores every other
register, for every input `x` and every initial state. -/
def ComputesInto (P : Prog R ι ρ) (t : ρ) (f : (ι → R) → R) : Prop :=
  Computes P fun x => Pi.single t (f x)

/-- The empty program translates by zero. -/
theorem translates_nil (x : ι → R) : Translates ([] : Prog R ι ρ) x 0 := by
  intro τ
  simp

/-- Translations add under concatenation. -/
theorem Translates.append {P Q : Prog R ι ρ} {x : ι → R} {v w : ρ → R}
    (hP : Translates P x v) (hQ : Translates Q x w) : Translates (P ++ Q) x (v + w) := by
  intro τ
  rw [exec_append, hP, hQ, add_assoc]

/-- The inverse program translates by the negated vector. -/
theorem Translates.inv {P : Prog R ι ρ} {x : ι → R} {v : ρ → R} (hP : Translates P x v) :
    Translates (Prog.inv P) x (-v) := by
  intro τ
  have h := exec_inv_exec P x (τ - v)
  rw [hP, sub_add_cancel] at h
  rw [h, sub_eq_add_neg]

/-- A translation vector is determined by the program. -/
theorem Translates.unique {P : Prog R ι ρ} {x : ι → R} {v w : ρ → R}
    (hv : Translates P x v) (hw : Translates P x w) : v = w := by
  have h := (hv 0).symm.trans (hw 0)
  simpa using h

/-- Rewriting the translation vector. -/
theorem Translates.congr {P : Prog R ι ρ} {x : ι → R} {v w : ρ → R}
    (hP : Translates P x v) (h : v = w) : Translates P x w := h ▸ hP

/-- Computations add under concatenation. -/
theorem Computes.append {P Q : Prog R ι ρ} {f g : (ι → R) → ρ → R}
    (hP : Computes P f) (hQ : Computes Q g) : Computes (P ++ Q) fun x => f x + g x :=
  fun x => (hP x).append (hQ x)

/-- The inverse program computes the negated vector. -/
theorem Computes.inv {P : Prog R ι ρ} {f : (ι → R) → ρ → R} (hP : Computes P f) :
    Computes (Prog.inv P) fun x => -f x :=
  fun x => (hP x).inv

/-- Characterisation of transparent single-target computation: the target gains `f x` and every
other register returns to its exact initial content. -/
theorem computesInto_iff (P : Prog R ι ρ) (t : ρ) (f : (ι → R) → R) :
    ComputesInto P t f ↔
      ∀ x τ, exec P x τ t = τ t + f x ∧ ∀ j, j ≠ t → exec P x τ j = τ j := by
  constructor
  · intro h x τ
    refine ⟨?_, fun j hj => ?_⟩
    · simp [h x τ]
    · simp [h x τ, hj]
  · intro h x τ
    funext j
    by_cases hj : j = t
    · subst hj
      simp [(h x τ).1]
    · simp [(h x τ).2 j hj, hj]

/-- `IsTransparent P t f`: for every input and every initial state, register `t` gains `f x` and
every other register keeps its initial content. -/
def IsTransparent (P : Prog R ι ρ) (t : ρ) (f : (ι → R) → R) : Prop :=
  ∀ x τ, exec P x τ t = τ t + f x ∧ ∀ j, j ≠ t → exec P x τ j = τ j

/-- Transparency is single-target clean computation. -/
theorem isTransparent_iff_computesInto (P : Prog R ι ρ) (t : ρ) (f : (ι → R) → R) :
    IsTransparent P t f ↔ ComputesInto P t f :=
  (computesInto_iff P t f).symm

/-- Single-target computations add under concatenation. -/
theorem ComputesInto.append {P Q : Prog R ι ρ} {t : ρ} {f g : (ι → R) → R}
    (hP : ComputesInto P t f) (hQ : ComputesInto Q t g) :
    ComputesInto (P ++ Q) t fun x => f x + g x := by
  intro x
  refine ((hP x).append (hQ x)).congr ?_
  simp [Pi.single_add]

/-- The inverse of a single-target computation subtracts. -/
theorem ComputesInto.inv {P : Prog R ι ρ} {t : ρ} {f : (ι → R) → R}
    (hP : ComputesInto P t f) : ComputesInto (Prog.inv P) t fun x => -f x := by
  intro x
  refine (hP x).inv.congr ?_
  simp [Pi.single_neg]

/-- The constant instruction computes its constant. -/
theorem computesInto_addConst (t : ρ) (c : R) :
    ComputesInto ([Instr.addConst t c] : Prog R ι ρ) t fun _ => c := by
  intro x τ
  simp [Instr.step_eq_add_single, Instr.val, Instr.target]

/-- The input instruction computes a scaled input bit. -/
theorem computesInto_addInput (t : ρ) (k : ι) (c : R) :
    ComputesInto ([Instr.addInput t k c] : Prog R ι ρ) t fun x => c * x k := by
  intro x τ
  simp [Instr.step_eq_add_single, Instr.val, Instr.target]

/-- A clean computation leaves untouched every register outside the support of its vector. -/
theorem Translates.apply_of_eq_zero {P : Prog R ι ρ} {x : ι → R} {v : ρ → R}
    (hP : Translates P x v) (τ : ρ → R) {j : ρ} (hj : v j = 0) : exec P x τ j = τ j := by
  simp [hP τ, hj]

end Transparent

/-! ### 4. The four-call product identity -/

section Compress

variable [DecidableEq ρ] [Ring R]

/-- The four-call product program: from programs `PA` and `PB` computing into `a` and `b`, add
`c · A · B` to `t`. -/
def compress (PA PB : Prog R ι ρ) (t a b : ρ) (hta : t ≠ a) (htb : t ≠ b) (c : R) :
    Prog R ι ρ :=
  [Instr.addMul t a b hta htb c] ++ PA ++ [Instr.addMul t a b hta htb (-c)] ++ PB ++
    [Instr.addMul t a b hta htb c] ++ (Prog.inv PA) ++ [Instr.addMul t a b hta htb (-c)] ++ (Prog.inv PB)

omit [DecidableEq ρ] in
/-- Length of the four-call product program: `2 (|P_A| + |P_B|) + 4`. -/
theorem length_compress (PA PB : Prog R ι ρ) (t a b : ρ) (hta : t ≠ a) (htb : t ≠ b) (c : R) :
    (compress PA PB t a b hta htb c).length = 2 * (PA.length + PB.length) + 4 := by
  simp [compress]
  omega

/-- The step of a product instruction, written as a translation. -/
private theorem step_addMul (t a b : ρ) (hta : t ≠ a) (htb : t ≠ b) (c : R) (x : ι → R)
    (τ : ρ → R) :
    (Instr.addMul t a b hta htb c : Instr R ι ρ).step x τ = τ + Pi.single t (c * τ a * τ b) := by
  simp [Instr.step_eq_add_single, Instr.val, Instr.target]

/-- **The four-call product identity.** If `PA` cleanly computes `A` into `a` and `PB` cleanly
computes `B` into `b`, with `t`, `a`, `b` pairwise distinct, then `compress PA PB t a b c`
cleanly computes `c · A · B` into `t`: register `t` gains exactly `c · A · B` and every other
register returns to its initial content. The product keeps its order, so the identity holds over
non-commutative rings. -/
theorem transparent_mul_compress {PA PB : Prog R ι ρ} {t a b : ρ} (hta : t ≠ a) (htb : t ≠ b)
    (hab : a ≠ b) (c : R) {A B : (ι → R) → R}
    (hA : ComputesInto PA a A) (hB : ComputesInto PB b B) :
    ComputesInto (compress PA PB t a b hta htb c) t fun x => c * A x * B x := by
  intro x τ
  have hA' := hA.inv x
  have hB' := hB.inv x
  simp only [compress, exec_append, exec_singleton, step_addMul, hA x _, hB x _, hA' _, hB' _]
  have hat : a ≠ t := Ne.symm hta
  have hbt : b ≠ t := Ne.symm htb
  have hba : b ≠ a := Ne.symm hab
  funext j
  by_cases hjt : j = t
  · subst hjt
    simp [hta, htb, hat, hbt, hab, hba]
    noncomm_ring
  · by_cases hja : j = a
    · subst hja
      simp [hat, hbt, hab, hba]
    · by_cases hjb : j = b
      · subst hjb
        simp [hat, hbt, hab, hba]
      · simp [Pi.single_apply, hjt, hja, hjb]

end Compress

/-! ### 5. Avoided registers and clean restoration -/

section Cleanup

variable [DecidableEq ρ] [Ring R]

/-- `Avoids P r`: the program neither reads nor writes register `r`, i.e. it commutes with
overwriting `r`. -/
def Avoids (P : Prog R ι ρ) (r : ρ) : Prop :=
  ∀ x τ v, exec P x (Function.update τ r v) = Function.update (exec P x τ) r v

/-- An instruction that does not mention `r` avoids it. -/
theorem avoids_singleton {I : Instr R ι ρ} {r : ρ} (hr : r ∉ I.regs) : Avoids [I] r := by
  intro x τ v
  have ht : I.target ≠ r := fun h => hr (h ▸ I.target_mem_regs)
  have hval : I.val x (Function.update τ r v) = I.val x τ := by
    refine I.val_congr x (fun s hs => ?_)
    have : s ≠ r := fun h => hr (h ▸ Instr.mem_regs_of_reads hs)
    simp [Function.update_of_ne this]
  simp only [exec_singleton, Instr.step, hval, Function.update_of_ne ht]
  exact Function.update_comm (Ne.symm ht) _ _ _

/-- The empty program avoids every register. -/
theorem avoids_nil (r : ρ) : Avoids ([] : Prog R ι ρ) r := by
  intro x τ v
  rfl

/-- Avoidance is preserved by concatenation. -/
theorem Avoids.append {P Q : Prog R ι ρ} {r : ρ} (hP : Avoids P r) (hQ : Avoids Q r) :
    Avoids (P ++ Q) r := by
  intro x τ v
  simp [hP x τ v, hQ x _ v]

/-- A program avoids every register that none of its instructions mentions. -/
theorem avoids_of_forall {P : Prog R ι ρ} {r : ρ} (h : ∀ I ∈ P, r ∉ I.regs) : Avoids P r := by
  induction P with
  | nil => exact avoids_nil r
  | cons I P ih =>
    have h1 : Avoids [I] r := avoids_singleton (h I (by simp))
    have h2 : Avoids P r := ih (fun J hJ => h J (by simp [hJ]))
    simpa using h1.append h2

/-- Avoidance passes to the inverse program. -/
theorem Avoids.inv {P : Prog R ι ρ} {r : ρ} (hP : Avoids P r) : Avoids (Prog.inv P) r := by
  intro x τ v
  have h := hP x (exec (Prog.inv P) x τ) v
  rw [exec_exec_inv] at h
  calc exec (Prog.inv P) x (Function.update τ r v)
      = exec (Prog.inv P) x (exec P x (Function.update (exec (Prog.inv P) x τ) r v)) := by rw [h]
    _ = Function.update (exec (Prog.inv P) x τ) r v := exec_inv_exec _ _ _

/-- A clean computation avoids every register outside the support of its vectors. -/
theorem Computes.avoids {P : Prog R ι ρ} {f : (ι → R) → ρ → R} (hP : Computes P f) {r : ρ}
    (hr : ∀ x, f x r = 0) : Avoids P r := by
  intro x τ v
  rw [hP x, hP x]
  funext j
  by_cases hj : j = r
  · subst hj
    simp [hr x]
  · simp [Function.update_of_ne hj]

/-- The cleaning sandwich `r ← r - t ; Q ; r ← r + t ; Q⁻¹`. -/
def cleanup (Q : Prog R ι ρ) (t r : ρ) (hrt : r ≠ t) : Prog R ι ρ :=
  [Instr.addLin r t hrt (-1)] ++ Q ++ [Instr.addLin r t hrt 1] ++ (Prog.inv Q)

omit [DecidableEq ρ] in
/-- Length of the cleaning sandwich. -/
theorem length_cleanup (Q : Prog R ι ρ) (t r : ρ) (hrt : r ≠ t) :
    (cleanup Q t r hrt).length = 2 * Q.length + 2 := by
  simp [cleanup]
  omega

/-- **Clean restoration.** If `Q` adds `f x` to register `t` for every initial state, possibly
leaving garbage in other registers, and `Q` avoids the fresh register `r`, then the cleaning
sandwich adds `f x` to `r` and restores *every* other register, including all of the garbage
written by `Q`. -/
theorem computesInto_cleanup {Q : Prog R ι ρ} {t r : ρ} (hrt : r ≠ t) {f : (ι → R) → R}
    (hQ : ∀ x τ, exec Q x τ t = τ t + f x) (hav : Avoids Q r) :
    ComputesInto (cleanup Q t r hrt) r f := by
  intro x τ
  have htr : t ≠ r := Ne.symm hrt
  simp only [cleanup, exec_append, exec_singleton, Instr.step, Instr.target, Instr.val]
  rw [hav x τ]
  have h1 : Function.update (exec Q x τ) r (τ r + -1 * τ t) t = τ t + f x := by
    simp [Function.update_of_ne htr, hQ x τ]
  rw [h1, Function.update_idem]
  rw [hav.inv x (exec Q x τ), exec_inv_exec]
  funext j
  by_cases hj : j = r
  · subst hj
    simp
  · simp [hj]

end Cleanup

/-! ### 6. Flat blocks -/

section Flat

variable [DecidableEq ρ] [Ring R]

/-- The update vector of one instruction at state `τ`. -/
def Instr.delta (I : Instr R ι ρ) (x : ι → R) (τ : ρ → R) : ρ → R :=
  Pi.single I.target (I.val x τ)

/-- A block is flat if no instruction of the block reads a register written by the block. -/
def Flat (B : Prog R ι ρ) : Prop := ∀ I ∈ B, ∀ J ∈ B, ¬ J.Reads I.target

/-- The total update of a flat block at state `τ`. -/
def blockDelta (B : Prog R ι ρ) (x : ι → R) (τ : ρ → R) : ρ → R :=
  (B.map fun I => I.delta x τ).sum

/-- The block delta of a concatenation. -/
@[simp] theorem blockDelta_append (B C : Prog R ι ρ) (x : ι → R) (τ : ρ → R) :
    blockDelta (B ++ C) x τ = blockDelta B x τ + blockDelta C x τ := by
  simp [blockDelta]

/-- The block delta of a cons. -/
@[simp] theorem blockDelta_cons (I : Instr R ι ρ) (B : Prog R ι ρ) (x : ι → R) (τ : ρ → R) :
    blockDelta (I :: B) x τ = I.delta x τ + blockDelta B x τ := by
  simp [blockDelta]

/-- The block delta of the empty block. -/
@[simp] theorem blockDelta_nil (x : ι → R) (τ : ρ → R) :
    blockDelta ([] : Prog R ι ρ) x τ = 0 := by
  simp [blockDelta]

/-- The block delta vanishes off the targets of the block. -/
theorem blockDelta_apply_of_not_target (B : Prog R ι ρ) (x : ι → R) (τ : ρ → R) {r : ρ}
    (hr : ∀ I ∈ B, I.target ≠ r) : blockDelta B x τ r = 0 := by
  induction B with
  | nil => simp
  | cons I B ih =>
    have h1 : I.target ≠ r := hr I (by simp)
    have h2 := ih (fun J hJ => hr J (by simp [hJ]))
    simp [Instr.delta, Ne.symm h1, h2]

/-- The block delta only depends on the registers read by the block. -/
theorem blockDelta_congr (B : Prog R ι ρ) (x : ι → R) {τ τ' : ρ → R}
    (h : ∀ I ∈ B, ∀ r, I.Reads r → τ r = τ' r) : blockDelta B x τ = blockDelta B x τ' := by
  induction B with
  | nil => simp
  | cons I B ih =>
    have h1 : I.val x τ = I.val x τ' := I.val_congr x (h I (by simp))
    have h2 := ih (fun J hJ => h J (by simp [hJ]))
    simp [Instr.delta, h1, h2]

omit [DecidableEq ρ] [Ring R] in
/-- Sub-blocks of flat blocks are flat. -/
theorem Flat.of_cons {I : Instr R ι ρ} {B : Prog R ι ρ} (h : Flat (I :: B)) : Flat B :=
  fun J hJ K hK => h J (by simp [hJ]) K (by simp [hK])

/-- **Flat-block semantics.** A flat block acts as one simultaneous update evaluated at the
initial state. -/
theorem exec_flat {B : Prog R ι ρ} (hB : Flat B) (x : ι → R) (τ : ρ → R) :
    exec B x τ = τ + blockDelta B x τ := by
  induction B generalizing τ with
  | nil => simp
  | cons I B ih =>
    rw [exec_cons, ih hB.of_cons, Instr.step_eq_add_single, blockDelta_cons]
    have hcongr : blockDelta B x (τ + Pi.single I.target (I.val x τ)) = blockDelta B x τ := by
      refine blockDelta_congr B x (fun J hJ r hr => ?_)
      have hne : r ≠ I.target := by
        rintro rfl
        exact hB I (by simp) J (by simp [hJ]) hr
      simp [hne]
    rw [hcongr, Instr.delta, add_assoc]

omit [DecidableEq ρ] in
/-- The inverse of a flat block is flat. -/
theorem Flat.inv {B : Prog R ι ρ} (hB : Flat B) : Flat (Prog.inv B) := by
  intro I hI J hJ
  obtain ⟨I', hI', rfl⟩ := Prog.mem_inv.1 hI
  obtain ⟨J', hJ', rfl⟩ := Prog.mem_inv.1 hJ
  simpa using hB I' hI' J' hJ'

/-- The block delta of an inverse block is the negated block delta. -/
theorem blockDelta_inv (B : Prog R ι ρ) (x : ι → R) (τ : ρ → R) :
    blockDelta (Prog.inv B) x τ = -blockDelta B x τ := by
  induction B with
  | nil => simp
  | cons I B ih =>
    simp only [Prog.inv_cons, blockDelta_append, ih, blockDelta_cons, blockDelta_nil, add_zero,
      neg_add_rev]
    simp [Instr.delta, Pi.single_neg]

/-- Semantics of the inverse of a flat block. -/
theorem exec_flat_inv {B : Prog R ι ρ} (hB : Flat B) (x : ι → R) (τ : ρ → R) :
    exec (Prog.inv B) x τ = τ - blockDelta B x τ := by
  rw [exec_flat hB.inv, blockDelta_inv, sub_eq_add_neg]

/-- Changing a state only on registers that a block does not read leaves its delta unchanged. -/
theorem blockDelta_add_of_not_reads (B : Prog R ι ρ) (x : ι → R) (τ w : ρ → R)
    (hw : ∀ I ∈ B, ∀ r, I.Reads r → w r = 0) : blockDelta B x (τ + w) = blockDelta B x τ := by
  refine blockDelta_congr B x (fun I hI r hr => ?_)
  simp [hw I hI r hr]

/-- **Two-call sandwich.** For a flat block `A` and a program `Q` translating by `V`, the program
`A⁻¹ ; Q ; A ; Q⁻¹` adds
`Δ_A(τ + V) - Δ_A(τ)`. -/
theorem exec_sandwich {A Q : Prog R ι ρ} (hA : Flat A) {x : ι → R} {V : ρ → R}
    (hQ : Translates Q x V) (τ : ρ → R) :
    exec ((Prog.inv A) ++ Q ++ A ++ (Prog.inv Q)) x τ = τ - blockDelta A x τ + blockDelta A x (τ + V) := by
  have hQi := hQ.inv
  simp only [exec_append, exec_flat_inv hA, hQ _, exec_flat hA, hQi _]
  have hcongr : blockDelta A x (τ - blockDelta A x τ + V) = blockDelta A x (τ + V) := by
    have : τ - blockDelta A x τ + V = (τ + V) + (-blockDelta A x τ) := by abel
    rw [this]
    refine blockDelta_add_of_not_reads A x _ _ (fun I hI r hr => ?_)
    have : blockDelta A x τ r = 0 := by
      refine blockDelta_apply_of_not_target A x τ (fun J hJ hJr => ?_)
      exact hA J hJ I hI (hJr ▸ hr)
    simp [this]
  rw [hcongr]
  abel

/-- **Four-call sandwich.** Let `B₁` and `B₂` be flat blocks with `B₁` reading no target of
`B₂`, and let `S` translate by `V`. Then
`B₁ ; S ; B₂ ; S⁻¹ ; B₁⁻¹ ; S ; B₂⁻¹ ; S⁻¹` adds `Δ₂(τ + V + Δ₁(τ)) - Δ₂(τ + V)`. -/
theorem exec_double_sandwich {B₁ B₂ S : Prog R ι ρ} (h₁ : Flat B₁) (h₂ : Flat B₂)
    (h₁₂ : ∀ I ∈ B₂, ∀ J ∈ B₁, ¬ J.Reads I.target) {x : ι → R} {V : ρ → R}
    (hS : Translates S x V) (τ : ρ → R) :
    exec (B₁ ++ S ++ B₂ ++ (Prog.inv S) ++ (Prog.inv B₁) ++ S ++ (Prog.inv B₂) ++ (Prog.inv S)) x τ =
      τ + blockDelta B₂ x (τ + V + blockDelta B₁ x τ) - blockDelta B₂ x (τ + V) := by
  have hSi := hS.inv
  simp only [exec_append, exec_flat h₁, hS _, exec_flat h₂, hSi _, exec_flat_inv h₁,
    exec_flat_inv h₂]
  set D₁ := blockDelta B₁ x τ with hD₁
  set D₂ := blockDelta B₂ x (τ + D₁ + V) with hD₂
  have e1 : τ + D₁ + V + D₂ + -V = τ + (D₁ + D₂) := by abel
  have hB1 : blockDelta B₁ x (τ + (D₁ + D₂)) = D₁ := by
    refine blockDelta_add_of_not_reads B₁ x _ _ (fun J hJ r hr => ?_)
    have a1 : D₁ r = 0 :=
      blockDelta_apply_of_not_target B₁ x τ (fun K hK hKr => h₁ K hK J hJ (hKr ▸ hr))
    have a2 : D₂ r = 0 :=
      blockDelta_apply_of_not_target B₂ x _ (fun K hK hKr => h₁₂ K hK J hJ (hKr ▸ hr))
    simp [a1, a2]
  rw [e1, hB1]
  have e2 : τ + (D₁ + D₂) - D₁ + V = (τ + V) + D₂ := by abel
  have hB2 : blockDelta B₂ x ((τ + V) + D₂) = blockDelta B₂ x (τ + V) := by
    refine blockDelta_add_of_not_reads B₂ x _ _ (fun J hJ r hr => ?_)
    exact blockDelta_apply_of_not_target B₂ x _ (fun K hK hKr => h₂ K hK J hJ (hKr ▸ hr))
  rw [e2, hB2]
  have e3 : τ + D₁ + V = τ + V + D₁ := by abel
  rw [hD₂, e3]
  abel

end Flat

end PNP.BCKLS14
