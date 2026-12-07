/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Nat.Log
import PNP.CF91A5CommutatorAndSafeStorageCore
import PNP.CF91QBFBase4TreeCompilerCore

/-!
# Cai–Furst (1991) Sharpness: Width-`2` Impossibility, Solvable-Group Collapse, and Executable `decide` Witnesses

This module establishes the algebraic and computational sharpness of the `5`-state (`3`-bit)
bottleneck threshold of Cai and Furst (1991)
(Jin-Yi Cai and Merrick Furst, *"PSPACE Survives Constant-Width Bottlenecks"*,
*International Journal of Foundations of Computer Science* 2(1):67–76, 1991,
`doi:10.1142/s0129054191000054`; conference version *"PSPACE Survives Three-Bit Bottlenecks"*,
*2nd IEEE Structure in Complexity Theory Conference (SCT '87)*, pp. 94–102,
`doi:10.1109/psct.1987.10319258`).

## Contents

1. **Width-`2` (`1`-Bit, `S₂ ≅ ℤ/2ℤ`) Permutation Branching Program Impossibility:**
   Formalizes arbitrary-length `W`-width permutation branching programs (`PermBranchingProg W n`)
   and proves that every width-`2` permutation branching program computes only a `GF(2)`-affine
   Boolean function `x ↦ c ⊕ (⨁_{i} m_i · x_i)`. Using the discrete second-derivative parity
   invariant, proves unconditionally that NO width-`2` permutation branching program of ANY length
   (even exponential or larger) computes `AND₂`, `OR₂`, or `MAJ₃`
   (`cf91_width2_perm_cannot_compute_and2`), alongside width-`1` bottleneck constancy
   (`cf91_width1_bottleneck_constant`).
2. **Solvable-Group Commutator Depth Ceilings (`S₂`, `S₃`, `S₄`) versus `A₅` Unbounded Depth:**
   Defines balanced depth-`d` group commutator trees (`CommTree G d`), proves `T.eval ∈ derivedSeries G d`,
   and derives exact collapse ceilings: every commutator tree of depth `≥ 1` in `S₂`, depth `≥ 2`
   in `S₃`, and depth `≥ 3` in `S₄` evaluates identically to `1`, whereas in `S₅` (`W = 5`,
   `Nat.clog 2 5 = 3` bits!) there exists an explicit `A₅` five-cycle commutator tree of EVERY
   depth `d` evaluating to `γ ≠ 1` (`cf91_three_bit_width5_sharpness`).
3. **Executable `decide` Witnesses:**
   Kernel-checked `decide` verifications of:
   - the `5`-cycle commutator identity `[α, β] = γ` in `Equiv.Perm (Fin 5)`,
   - end-to-end execution of `evalStepQBF` over all `16` passes for depth-`2` true and false QBFs
     (`∃ x₀, ∀ x₁, x₀ ∨ x₁` outputting `γ` / state `3` vs `∀ x₀, ∃ x₁, x₀ ∧ x₁` outputting `1` /
     state `0`) and over all `64` passes for a depth-`3` QBF,
   - exhaustive verification that all `8` `GF(2)`-affine functions on `{0, 1}²` disagree with `AND₂`,
   - concrete depth-`3` commutator collapse in `S₄` versus non-vanishing depth-`3` commutator in `A₅`.
-/

namespace PNP.CF91SolvableObstructionsAndSharpnessTheorem

open PNP.CF91A5CommutatorAndSafeStorageCore
open PNP.CF91QBFBase4TreeCompilerCore
open PNP.FiniteSearch
open PNP.SelfReduciblePSPACE

/-! ## Section 1: Width-`2` (`1`-Bit) Permutation Impossibility and Width-`1` Degeneracy -/

/-- A single instruction in a width-`W` permutation branching program on `n` Boolean inputs:
queries input variable `var : Fin n` and applies `onFalse` when `x var = false` or `onTrue`
when `x var = true`. -/
structure PermInst (W n : ℕ) where
  -- Input variable index queried by this instruction.
  var : Fin n
  -- Permutation applied when `x var = false`.
  onFalse : Equiv.Perm (Fin W)
  -- Permutation applied when `x var = true`.
  onTrue : Equiv.Perm (Fin W)

/-- Evaluates the permutation selected by a single `PermInst` on input `x : Fin n → Bool`. -/
def PermInst.eval {W n : ℕ} (inst : PermInst W n) (x : Fin n → Bool) : Equiv.Perm (Fin W) :=
  if x inst.var then inst.onTrue else inst.onFalse

/-- Evaluates the composed permutation of an arbitrary-length sequence of width-`W` permutation
instructions on input `x : Fin n → Bool`. -/
def evalInstList {W n : ℕ} : List (PermInst W n) → (Fin n → Bool) → Equiv.Perm (Fin W)
  | [], _ => 1
  | inst :: rest, x => evalInstList rest x * inst.eval x

/-- A width-`W` permutation branching program of arbitrary length on `n` Boolean variables. -/
structure PermBranchingProg (W n : ℕ) where
  -- Finite instruction sequence of arbitrary length.
  insts : List (PermInst W n)
  -- Initial state in `Fin W`.
  init : Fin W
  -- Accepting state predicate on `Fin W`.
  accept : Fin W → Bool

/-- Evaluates a `PermBranchingProg W n` on input `x : Fin n → Bool`. -/
def PermBranchingProg.eval {W n : ℕ} (P : PermBranchingProg W n) (x : Fin n → Bool) : Bool :=
  P.accept ((evalInstList P.insts x) P.init)

/-- Exact parity map `S₂ → Bool`: sends the identity `1` to `false` and the swap `(0 1)` to `true`. -/
def perm2Bit (σ : Equiv.Perm (Fin 2)) : Bool :=
  decide (σ 0 = 1)

/-- `perm2Bit` maps the identity permutation in `S₂` to `false`. -/
@[simp] theorem perm2Bit_one : perm2Bit 1 = false := by
  decide

/-- Every permutation in `S₂` is either `1` or the transposition `Equiv.swap 0 1`. -/
theorem perm2_eq_one_or_swap (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap (0 : Fin 2) 1 := by
  have h0 : σ 0 = 0 ∨ σ 0 = 1 := by rcases σ 0 with ⟨v, hv⟩; omega
  rcases h0 with h0 | h0
  · left
    have h1 : σ 1 = 1 := by
      have h1c : σ 1 = 0 ∨ σ 1 = 1 := by rcases σ 1 with ⟨v, hv⟩; omega
      rcases h1c with h1 | h1
      · exact absurd (σ.injective (h1.trans h0.symm)) (by decide)
      · exact h1
    ext x; fin_cases x <;> simp [h0, h1]
  · right
    have h1 : σ 1 = 0 := by
      have h1c : σ 1 = 0 ∨ σ 1 = 1 := by rcases σ 1 with ⟨v, hv⟩; omega
      rcases h1c with h1 | h1
      · exact h1
      · exact absurd (σ.injective (h1.trans h0.symm)) (by decide)
    ext x; fin_cases x <;> simp [h0, h1]

/-- `perm2Bit` is a group homomorphism from `(Equiv.Perm (Fin 2), *)` to `(Bool, xor)`. -/
theorem perm2Bit_mul (a b : Equiv.Perm (Fin 2)) :
    perm2Bit (a * b) = xor (perm2Bit a) (perm2Bit b) := by
  rcases perm2_eq_one_or_swap a with rfl | rfl <;>
  rcases perm2_eq_one_or_swap b with rfl | rfl <;> decide

/-- `perm2Bit` is injective on `Equiv.Perm (Fin 2)`. -/
theorem perm2Bit_injective : Function.Injective perm2Bit := by
  intro a b h
  rcases perm2_eq_one_or_swap a with rfl | rfl <;>
  rcases perm2_eq_one_or_swap b with rfl | rfl <;> simp_all [perm2Bit]

/-- Action of `σ ∈ S₂` on any state `q : Fin 2` in terms of `perm2Bit σ`. -/
theorem perm2_apply_eq (σ : Equiv.Perm (Fin 2)) (q : Fin 2) :
    σ q = if xor (perm2Bit σ) (decide (q = 1)) then 1 else 0 := by
  rcases perm2_eq_one_or_swap σ with rfl | rfl <;> fin_cases q <;> decide

/-- Evaluates a `GF(2)`-affine Boolean function `x ↦ c ⊕ (⨁_{i ∈ Fin n} mask i && x i)`. -/
def evalAffine {n : ℕ} (c : Bool) (mask : Fin n → Bool) (x : Fin n → Bool) : Bool :=
  (List.finRange n).foldl (fun acc i => xor acc (mask i && x i)) c

/-- Helper: `foldl xor` pulls out the initial accumulator bit. -/
theorem foldl_xor_init {α : Type*} (f : α → Bool) :
    ∀ (l : List α) (c : Bool),
      l.foldl (fun acc a => xor acc (f a)) c = xor c (l.foldl (fun acc a => xor acc (f a)) false)
  | [], c => by simp
  | a :: l, c => by
    simp only [List.foldl_cons, Bool.false_xor]
    rw [foldl_xor_init f l (xor c (f a)), foldl_xor_init f l (f a)]
    cases c <;> cases f a <;> cases l.foldl (fun acc b => xor acc (f b)) false <;> rfl

/-- Helper: `foldl xor` distributes over pointwise `xor` of masks. -/
theorem foldl_xor_pointwise {α : Type*} (f g : α → Bool) :
    ∀ (l : List α),
      l.foldl (fun acc a => xor acc (xor (f a) (g a))) false =
        xor (l.foldl (fun acc a => xor acc (f a)) false)
            (l.foldl (fun acc a => xor acc (g a)) false)
  | [] => rfl
  | a :: l => by
    simp only [List.foldl_cons, Bool.false_xor]
    rw [foldl_xor_init (fun b => xor (f b) (g b)) l (xor (f a) (g a)),
      foldl_xor_init f l (f a), foldl_xor_init g l (g a), foldl_xor_pointwise f g l]
    cases f a <;> cases g a <;>
      cases l.foldl (fun acc b => xor acc (f b)) false <;>
      cases l.foldl (fun acc b => xor acc (g b)) false <;> rfl

/-- Pointwise `xor` of two `GF(2)`-affine functions is `GF(2)`-affine. -/
theorem evalAffine_xor {n : ℕ} (c₁ c₂ : Bool) (m₁ m₂ : Fin n → Bool) (x : Fin n → Bool) :
    xor (evalAffine c₁ m₁ x) (evalAffine c₂ m₂ x) =
      evalAffine (xor c₁ c₂) (fun i => xor (m₁ i) (m₂ i)) x := by
  unfold evalAffine
  rw [foldl_xor_init _ _ c₁, foldl_xor_init _ _ c₂, foldl_xor_init _ _ (xor c₁ c₂)]
  have hpt : (fun acc (i : Fin n) => xor acc ((fun j => xor (m₁ j) (m₂ j)) i && x i)) =
      (fun acc (i : Fin n) => xor acc (xor (m₁ i && x i) (m₂ i && x i))) := by
    funext acc i
    dsimp only
    cases m₁ i <;> cases m₂ i <;> cases x i <;> rfl
  rw [hpt, foldl_xor_pointwise]
  cases c₁ <;> cases c₂ <;>
    cases (List.finRange n).foldl (fun acc i => xor acc (m₁ i && x i)) false <;>
    cases (List.finRange n).foldl (fun acc i => xor acc (m₂ i && x i)) false <;> rfl

/-- Constant Boolean functions are `GF(2)`-affine (with zero mask). -/
theorem evalAffine_const {n : ℕ} (c : Bool) (x : Fin n → Bool) :
    evalAffine c (fun _ => false) x = c := by
  unfold evalAffine
  have h0 : ∀ (l : List (Fin n)) (b : Bool),
      l.foldl (fun acc i => xor acc (false && x i)) b = b := by
    intro l
    induction l with
    | nil => intro b; rfl
    | cons _ l ih =>
      intro b
      rw [List.foldl_cons, Bool.false_and, Bool.xor_false]
      exact ih b
  exact h0 (List.finRange n) c

/-- Helper: folding `xor` over a list containing `i` with `Nodup` picks out `f i` for a
Kronecker-delta mask. -/
theorem foldl_xor_indicator {α : Type*} [DecidableEq α] (i : α) (v : Bool) :
    ∀ (l : List α), l.Nodup →
      l.foldl (fun acc a => xor acc (decide (a = i) && v)) false =
        if i ∈ l then v else false
  | [], _ => rfl
  | a :: l, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.foldl_cons, Bool.false_xor]
    rw [foldl_xor_init _ l _, foldl_xor_indicator i v l hnd.2]
    by_cases hai : a = i
    · subst hai
      simp [hnd.1]
    · have hia : i ≠ a := Ne.symm hai
      simp [hai, hia]

/-- Single-variable projection `x ↦ x i` is `GF(2)`-affine. -/
theorem evalAffine_var {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    evalAffine false (fun j => decide (j = i)) x = x i := by
  unfold evalAffine
  have h := foldl_xor_indicator i (x i) (List.finRange n) (List.nodup_finRange n)
  have hfun : (fun acc (j : Fin n) => xor acc (decide (j = i) && x j)) =
      (fun acc (j : Fin n) => xor acc (decide (j = i) && x i)) := by
    funext acc j
    by_cases hji : j = i
    · subst hji; rfl
    · simp [hji]
  rw [hfun, h]
  simp

/-- A single width-`2` permutation instruction's parity bit is `GF(2)`-affine. -/
theorem perm2Bit_inst_affine {n : ℕ} (inst : PermInst 2 n) :
    ∃ (c : Bool) (mask : Fin n → Bool),
      ∀ x : Fin n → Bool, perm2Bit (inst.eval x) = evalAffine c mask x := by
  let b0 := perm2Bit inst.onFalse
  let b1 := perm2Bit inst.onTrue
  let diff := xor b0 b1
  refine ⟨b0, fun j => if diff then decide (j = inst.var) else false, fun x => ?_⟩
  have hspec : perm2Bit (inst.eval x) = xor b0 (diff && x inst.var) := by
    unfold PermInst.eval
    dsimp only [b0, b1, diff]
    cases x inst.var <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;>
      cases perm2Bit inst.onFalse <;> cases perm2Bit inst.onTrue <;> rfl
  rw [hspec]
  cases hdiff : diff
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.xor_false]
    exact (evalAffine_const b0 x).symm
  · simp only [↓reduceIte, Bool.true_and]
    have h1 := evalAffine_xor b0 false (fun _ => false) (fun j => decide (j = inst.var)) x
    rw [evalAffine_const, evalAffine_var] at h1
    have hmask : (fun j : Fin n => xor false (decide (j = inst.var))) =
        (fun j : Fin n => decide (j = inst.var)) := by
      funext j; simp
    simpa [hmask] using h1

/-- Every arbitrary-length sequence of width-`2` permutation instructions computes a `GF(2)`-affine
parity bit. -/
theorem perm2Bit_evalInstList_affine {n : ℕ} (insts : List (PermInst 2 n)) :
    ∃ (c : Bool) (mask : Fin n → Bool),
      ∀ x : Fin n → Bool, perm2Bit (evalInstList insts x) = evalAffine c mask x := by
  induction insts with
  | nil =>
    exact ⟨false, fun _ => false, fun x => by simp [evalInstList, evalAffine_const]⟩
  | cons inst rest ih =>
    obtain ⟨c₁, m₁, h₁⟩ := ih
    obtain ⟨c₂, m₂, h₂⟩ := perm2Bit_inst_affine inst
    refine ⟨xor c₁ c₂, fun i => xor (m₁ i) (m₂ i), fun x => ?_⟩
    simp only [evalInstList, perm2Bit_mul, h₁ x, h₂ x]
    exact evalAffine_xor c₁ c₂ m₁ m₂ x

/-- **Width-`2` Permutation Branching Program Classification:**
Every width-`2` permutation branching program of ANY length computes a `GF(2)`-affine function. -/
theorem width2_pbp_computes_affine {n : ℕ} (P : PermBranchingProg 2 n) :
    ∃ (c : Bool) (mask : Fin n → Bool),
      ∀ x : Fin n → Bool, P.eval x = evalAffine c mask x := by
  obtain ⟨c, mask, hcm⟩ := perm2Bit_evalInstList_affine P.insts
  have hbit : ∀ x : Fin n → Bool,
      P.eval x = P.accept (if xor (evalAffine c mask x) (decide (P.init = 1)) then 1 else 0) := by
    intro x
    unfold PermBranchingProg.eval
    rw [perm2_apply_eq, hcm x]
  -- Analyze the `4` possible `Bool` predicates `P.accept : Fin 2 → Bool`
  cases ha0 : P.accept 0 <;> cases ha1 : P.accept 1
  · exact ⟨false, fun _ => false, fun x => by
      rw [hbit x, evalAffine_const]; split_ifs <;> assumption⟩
  · refine ⟨xor c (decide (P.init = 1)), mask, fun x => ?_⟩
    rw [hbit x]
    have hx := evalAffine_xor c (decide (P.init = 1)) mask (fun _ => false) x
    rw [evalAffine_const] at hx
    have hm : (fun i : Fin n => xor (mask i) false) = mask := by funext i; simp
    rw [hm] at hx
    rw [hx]
    cases evalAffine (xor c (decide (P.init = 1))) mask x <;> simp [ha0, ha1]
  · refine ⟨xor c (!decide (P.init = 1)), mask, fun x => ?_⟩
    rw [hbit x]
    have hx := evalAffine_xor c (!decide (P.init = 1)) mask (fun _ => false) x
    rw [evalAffine_const] at hx
    have hm : (fun i : Fin n => xor (mask i) false) = mask := by funext i; simp
    rw [hm] at hx
    have hflip : xor (evalAffine c mask x) (decide (P.init = 1)) =
        !(evalAffine (xor c (!decide (P.init = 1))) mask x) := by
      rw [← hx]
      cases evalAffine c mask x <;> cases decide (P.init = 1) <;> rfl
    rw [hflip]
    cases evalAffine (xor c (!decide (P.init = 1))) mask x <;> simp [ha0, ha1]
  · exact ⟨true, fun _ => false, fun x => by
      rw [hbit x, evalAffine_const]; split_ifs <;> assumption⟩

/-- Two-variable conjunction `AND₂(x₀, x₁) = x₀ && x₁`. -/
def and2 (x : Fin 2 → Bool) : Bool :=
  x 0 && x 1

/-- Two-variable disjunction `OR₂(x₀, x₁) = x₀ || x₁`. -/
def or2 (x : Fin 2 → Bool) : Bool :=
  x 0 || x 1

/-- Three-variable majority `MAJ₃(x₀, x₁, x₂)`. -/
def maj3 (x : Fin 3 → Bool) : Bool :=
  (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2)

/-- Helper input vector `(b₀, b₁) : Fin 2 → Bool`. -/
def vec2 (b₀ b₁ : Bool) : Fin 2 → Bool
  | 0 => b₀
  | 1 => b₁

/-- Helper input vector `(b₀, b₁, b₂) : Fin 3 → Bool`. -/
def vec3 (b₀ b₁ b₂ : Bool) : Fin 3 → Bool
  | 0 => b₀
  | 1 => b₁
  | 2 => b₂

/-- Discrete second-derivative parity invariant: every `GF(2)`-affine function on `Fin 2 → Bool`
sums to `false` (mod `2`) over all four inputs `{0, 1}²`. -/
theorem affine_fin2_parity_sum_false (c : Bool) (mask : Fin 2 → Bool) :
    xor (xor (evalAffine c mask (vec2 false false)) (evalAffine c mask (vec2 false true)))
        (xor (evalAffine c mask (vec2 true false)) (evalAffine c mask (vec2 true true))) =
      false := by
  have hm : ∀ x : Fin 2 → Bool,
      evalAffine c mask x = xor (xor c (mask 0 && x 0)) (mask 1 && x 1) := by
    intro x
    rfl
  simp only [hm, vec2]
  cases c <;> cases mask 0 <;> cases mask 1 <;> rfl

/-- No `GF(2)`-affine function on `Fin 2 → Bool` equals `AND₂`. -/
theorem affine_ne_and2 (c : Bool) (mask : Fin 2 → Bool) :
    ∃ x : Fin 2 → Bool, evalAffine c mask x ≠ and2 x := by
  by_contra h
  push Not at h
  have hsum := affine_fin2_parity_sum_false c mask
  rw [h (vec2 false false), h (vec2 false true), h (vec2 true false), h (vec2 true true)] at hsum
  exact absurd hsum (by decide)

/-- No `GF(2)`-affine function on `Fin 2 → Bool` equals `OR₂`. -/
theorem affine_ne_or2 (c : Bool) (mask : Fin 2 → Bool) :
    ∃ x : Fin 2 → Bool, evalAffine c mask x ≠ or2 x := by
  by_contra h
  push Not at h
  have hsum := affine_fin2_parity_sum_false c mask
  rw [h (vec2 false false), h (vec2 false true), h (vec2 true false), h (vec2 true true)] at hsum
  exact absurd hsum (by decide)

/-- No `GF(2)`-affine function on `Fin 3 → Bool` equals `MAJ₃`. -/
theorem affine_ne_maj3 (c : Bool) (mask : Fin 3 → Bool) :
    ∃ x : Fin 3 → Bool, evalAffine c mask x ≠ maj3 x := by
  by_contra h
  push Not at h
  have hparity :
      xor (xor (evalAffine c mask (vec3 false false false))
               (evalAffine c mask (vec3 false true false)))
          (xor (evalAffine c mask (vec3 true false false))
               (evalAffine c mask (vec3 true true false))) = false := by
    have hm : ∀ x : Fin 3 → Bool,
        evalAffine c mask x =
          xor (xor (xor c (mask 0 && x 0)) (mask 1 && x 1)) (mask 2 && x 2) := by
      intro x; rfl
    simp only [hm, vec3]
    cases c <;> cases mask 0 <;> cases mask 1 <;> cases mask 2 <;> rfl
  rw [h (vec3 false false false), h (vec3 false true false),
    h (vec3 true false false), h (vec3 true true false)] at hparity
  exact absurd hparity (by decide)

/-- **Width-`2` (`1`-Bit) Permutation Branching Program Impossibility (`AND₂`):**
No width-`2` permutation branching program of ANY length (even exponential or unbounded) can
compute `AND₂(x₀, x₁)`. -/
theorem cf91_width2_perm_cannot_compute_and2 (P : PermBranchingProg 2 2) :
    ∃ x : Fin 2 → Bool, P.eval x ≠ and2 x := by
  obtain ⟨c, mask, hcm⟩ := width2_pbp_computes_affine P
  obtain ⟨x, hx⟩ := affine_ne_and2 c mask
  exact ⟨x, by rw [hcm x]; exact hx⟩

/-- **Width-`2` (`1`-Bit) Permutation Branching Program Impossibility (`OR₂`):**
No width-`2` permutation branching program of ANY length can compute `OR₂(x₀, x₁)`. -/
theorem cf91_width2_perm_cannot_compute_or2 (P : PermBranchingProg 2 2) :
    ∃ x : Fin 2 → Bool, P.eval x ≠ or2 x := by
  obtain ⟨c, mask, hcm⟩ := width2_pbp_computes_affine P
  obtain ⟨x, hx⟩ := affine_ne_or2 c mask
  exact ⟨x, by rw [hcm x]; exact hx⟩

/-- **Width-`2` (`1`-Bit) Permutation Branching Program Impossibility (`MAJ₃`):**
No width-`2` permutation branching program of ANY length can compute `MAJ₃(x₀, x₁, x₂)`. -/
theorem cf91_width2_perm_cannot_compute_maj3 (P : PermBranchingProg 2 3) :
    ∃ x : Fin 3 → Bool, P.eval x ≠ maj3 x := by
  obtain ⟨c, mask, hcm⟩ := width2_pbp_computes_affine P
  obtain ⟨x, hx⟩ := affine_ne_maj3 c mask
  exact ⟨x, by rw [hcm x]; exact hx⟩

/-- **Width-`1` (`0`-Bit) Bottleneck Degeneracy:**
Every `1`-state uniform bottleneck machine computes a constant language (`∀ x y, M.run x = M.run y`),
because `Fin 1` has only one state `0`. -/
theorem cf91_width1_bottleneck_constant (M : UniformBottleneckMachine 1) (x y : List Bool) :
    M.run x = M.run y := by
  unfold UniformBottleneckMachine.run
  have h1 : runBottleneck 1 (M.numPasses x) (M.passEval.eval x) M.init = 0 :=
    Subsingleton.elim _ _
  have h2 : runBottleneck 1 (M.numPasses y) (M.passEval.eval y) M.init = 0 :=
    Subsingleton.elim _ _
  rw [h1, h2]

/-- No `1`-state uniform bottleneck machine decides the `1`-bit head language `fun x => x.headD false`. -/
theorem cf91_width1_cannot_decide_headBit :
    ¬ InUniformBottleneck 1 (fun x => x.headD false) := by
  rintro ⟨M, hM⟩
  have hconst := cf91_width1_bottleneck_constant M [false] [true]
  rw [hM [false], hM [true]] at hconst
  exact absurd hconst (by decide)

/-! ## Section 2: `S₃`/`S₄` Derived-Series Collapse, Commutator-Tree Ceilings, and `3`-Bit Sharpness -/

/-- Balanced binary commutator expression tree of depth `d` over a group `G`. -/
inductive CommTree (G : Type*) : ℕ → Type _ where
  | leaf (g : G) : CommTree G 0
  | node {d : ℕ} (left right : CommTree G d) : CommTree G (d + 1)

/-- Evaluates a balanced depth-`d` commutator tree in group `G` by recursively taking group
commutators `gcomm l.eval r.eval`. -/
def CommTree.eval {G : Type*} [Group G] : {d : ℕ} → CommTree G d → G
  | 0, .leaf g => g
  | _ + 1, .node l r => gcomm l.eval r.eval

/-- Every depth-`d` balanced commutator tree over any group `G` evaluates inside `derivedSeries G d`. -/
theorem CommTree.eval_mem_derivedSeries {G : Type*} [Group G] :
    ∀ {d : ℕ} (T : CommTree G d), T.eval ∈ derivedSeries G d
  | 0, .leaf _ => by rw [derivedSeries_zero]; trivial
  | _ + 1, .node l r =>
    gcomm_mem_derivedSeries l.eval_mem_derivedSeries r.eval_mem_derivedSeries

/-- `S₂ = Equiv.Perm (Fin 2)` is Abelian, so its first derived subgroup is trivial. -/
theorem s2_derivedSeries_one_eq_bot :
    derivedSeries (Equiv.Perm (Fin 2)) 1 = ⊥ := by
  rw [eq_bot_iff, derivedSeries_succ, derivedSeries_zero, Subgroup.commutator_le]
  intro a _ b _
  rw [Subgroup.mem_bot]
  rcases perm2_eq_one_or_swap a with rfl | rfl <;>
  rcases perm2_eq_one_or_swap b with rfl | rfl <;> decide

/-- Every commutator tree of depth `≥ 1` in `S₂` collapses to `1`. -/
theorem cf91_commTree_s2_collapse (d : ℕ) (T : CommTree (Equiv.Perm (Fin 2)) (d + 1)) :
    T.eval = 1 := by
  have hmem : T.eval ∈ derivedSeries (Equiv.Perm (Fin 2)) (d + 1) := T.eval_mem_derivedSeries
  have hle : derivedSeries (Equiv.Perm (Fin 2)) (d + 1) ≤ derivedSeries (Equiv.Perm (Fin 2)) 1 :=
    derivedSeries_antitone (Equiv.Perm (Fin 2)) (Nat.succ_le_succ (Nat.zero_le d))
  have hbot := hle hmem
  rw [s2_derivedSeries_one_eq_bot, Subgroup.mem_bot] at hbot
  exact hbot

/-- Every commutator tree of depth `≥ 2` in `S₃` collapses to `1`. -/
theorem cf91_commTree_s3_collapse (d : ℕ) (T : CommTree (Equiv.Perm (Fin 3)) (d + 2)) :
    T.eval = 1 := by
  have hmem : T.eval ∈ derivedSeries (Equiv.Perm (Fin 3)) (d + 2) := T.eval_mem_derivedSeries
  have hle : derivedSeries (Equiv.Perm (Fin 3)) (d + 2) ≤ derivedSeries (Equiv.Perm (Fin 3)) 2 :=
    derivedSeries_antitone (Equiv.Perm (Fin 3)) (by omega)
  have hbot := hle hmem
  rw [s3_derivedSeries_two_eq_bot, Subgroup.mem_bot] at hbot
  exact hbot

/-- Every commutator tree of depth `≥ 3` in `S₄` collapses to `1`. -/
theorem cf91_commTree_s4_collapse (d : ℕ) (T : CommTree (Equiv.Perm (Fin 4)) (d + 3)) :
    T.eval = 1 := by
  have hmem : T.eval ∈ derivedSeries (Equiv.Perm (Fin 4)) (d + 3) := T.eval_mem_derivedSeries
  have hle : derivedSeries (Equiv.Perm (Fin 4)) (d + 3) ≤ derivedSeries (Equiv.Perm (Fin 4)) 3 :=
    derivedSeries_antitone (Equiv.Perm (Fin 4)) (by omega)
  have hbot := hle hmem
  rw [s4_derivedSeries_three_eq_bot, Subgroup.mem_bot] at hbot
  exact hbot

/-- Builds an explicit depth-`d` balanced commutator tree in `S₅` evaluating to any target
`5`-cycle `c`, using only `5`-cycles at all `2 ^ d` leaves. -/
def fiveCycleCommTree : (d : ℕ) → Equiv.Perm (Fin 5) → CommTree (Equiv.Perm (Fin 5)) d
  | 0, c => .leaf c
  | d + 1, c =>
    .node (fiveCycleCommTree d (fiveCycleCommLeft c))
          (fiveCycleCommTree d (fiveCycleCommRight c))

/-- Predicate asserting that every leaf of a `CommTree (Equiv.Perm (Fin 5)) d` is a `5`-cycle in `A₅`. -/
def CommTree.AllFiveCycles : {d : ℕ} → CommTree (Equiv.Perm (Fin 5)) d → Prop
  | 0, .leaf g => IsFiveCycle g ∧ g ∈ alternatingGroup (Fin 5)
  | _ + 1, .node l r => l.AllFiveCycles ∧ r.AllFiveCycles

/-- `fiveCycleCommTree d c` has `5`-cycles in `A₅` at every leaf and evaluates to `c`. -/
theorem fiveCycleCommTree_spec :
    ∀ (d : ℕ) (c : Equiv.Perm (Fin 5)), IsFiveCycle c →
      (fiveCycleCommTree d c).AllFiveCycles ∧ (fiveCycleCommTree d c).eval = c
  | 0, c, hc => ⟨⟨hc, isFiveCycle_mem_alternatingGroup hc⟩, rfl⟩
  | d + 1, c, hc => by
    have hL := fiveCycleCommTree_spec d (fiveCycleCommLeft c) (fiveCycleCommLeft_isFiveCycle c)
    have hR := fiveCycleCommTree_spec d (fiveCycleCommRight c) (fiveCycleCommRight_isFiveCycle c)
    refine ⟨⟨hL.1, hR.1⟩, ?_⟩
    simp only [fiveCycleCommTree, CommTree.eval, hL.2, hR.2]
    exact fiveCycleComm_spec hc

/-- **Unbounded Commutator Depth in `A₅ ⊆ S₅`:**
For EVERY depth `d : ℕ`, there exists an explicit depth-`d` balanced commutator tree whose leaves
are `5`-cycles in `A₅` and whose value is `γ ≠ 1`. -/
theorem cf91_commTree_s5_unbounded (d : ℕ) :
    ∃ T : CommTree (Equiv.Perm (Fin 5)) d, T.AllFiveCycles ∧ T.eval = gamma5 ∧ T.eval ≠ 1 :=
  ⟨fiveCycleCommTree d gamma5, (fiveCycleCommTree_spec d gamma5 isFiveCycle_gamma5).1,
    (fiveCycleCommTree_spec d gamma5 isFiveCycle_gamma5).2,
    by rw [(fiveCycleCommTree_spec d gamma5 isFiveCycle_gamma5).2]; exact gamma5_ne_one⟩

/-- **Theorem 2 (`cf91_s3_s4_derived_series_trivial`):**
`S₃` has derived length `2` (`derivedSeries 2 S₃ = ⊥`) and `S₄` has derived length `3`
(`derivedSeries 3 S₄ = ⊥`), so both `S₃` and `S₄` are solvable and vanish on commutator trees
of depth `≥ 2` and `≥ 3` respectively. -/
theorem cf91_s3_s4_derived_series_trivial :
    derivedSeries (Equiv.Perm (Fin 3)) 2 = ⊥ ∧
    derivedSeries (Equiv.Perm (Fin 4)) 3 = ⊥ ∧
    Group.IsSolvable (Equiv.Perm (Fin 3)) ∧
    Group.IsSolvable (Equiv.Perm (Fin 4)) ∧
    (∀ (d : ℕ) (T : CommTree (Equiv.Perm (Fin 3)) (d + 2)), T.eval = 1) ∧
    (∀ (d : ℕ) (T : CommTree (Equiv.Perm (Fin 4)) (d + 3)), T.eval = 1) :=
  ⟨s3_derivedSeries_two_eq_bot, s4_derivedSeries_three_eq_bot, s3_isSolvable, s4_isSolvable,
    cf91_commTree_s3_collapse, cf91_commTree_s4_collapse⟩

/-- **`A₅` Self-Reproducing Five-Cycle Commutator Engine (`cf91_a5_commutator_self_reproducing`):**
`S₅` is non-solvable, `A₅` is perfect (`derivedSeries n A₅ = ⊤` for all `n`), every `5`-cycle is
a commutator of two `5`-cycles in `A₅`, and `A₅` supports non-vanishing commutator trees of
arbitrary depth `d`. -/
theorem cf91_a5_commutator_self_reproducing :
    ¬ Group.IsSolvable (Equiv.Perm (Fin 5)) ∧
    (∀ n : ℕ, derivedSeries (Equiv.Perm (Fin 5)) n ≠ ⊥) ∧
    (∀ n : ℕ, derivedSeries (alternatingGroup (Fin 5)) n = ⊤) ∧
    (∀ c : Equiv.Perm (Fin 5), IsFiveCycle c →
      ∃ a b : Equiv.Perm (Fin 5), IsFiveCycle a ∧ IsFiveCycle b ∧ gcomm a b = c) ∧
    (∀ d : ℕ, ∃ T : CommTree (Equiv.Perm (Fin 5)) d,
      T.AllFiveCycles ∧ T.eval = gamma5 ∧ T.eval ≠ 1) := by
  refine ⟨s5_not_isSolvable, s5_derivedSeries_ne_bot, a5_derivedSeries_eq_top, ?_,
    cf91_commTree_s5_unbounded⟩
  intro c hc
  obtain ⟨a, b, ha, hb, _, _, hab⟩ := a5_fiveCycles_self_reproducing c hc
  exact ⟨a, b, ha, hb, hab⟩

/-- **Three-Bit (`5`-State) Bottleneck Minimality & Sharpness (`cf91_three_bit_width5_sharpness`):**
`2` bits provide at most `2² = 4` states (`S₄`, solvable with derived length `3`), while `3` bits
(`Nat.clog 2 5 = 3`, `4 < 5 ≤ 2³`) suffice for `5` states (`S₅ ⊇ A₅`), crossing the solvability
threshold and achieving full `PSPACE` universality for every `W ≥ 5`. -/
theorem cf91_three_bit_width5_sharpness :
    (Nat.clog 2 5 = 3 ∧ 2 ^ 2 = 4 ∧ 4 < 5 ∧ 5 ≤ 2 ^ 3) ∧
    (Group.IsSolvable (Equiv.Perm (Fin 3)) ∧ Group.IsSolvable (Equiv.Perm (Fin 4)) ∧
      ¬ Group.IsSolvable (Equiv.Perm (Fin 5))) ∧
    (∀ P : PermBranchingProg 2 2, ∃ x : Fin 2 → Bool, P.eval x ≠ and2 x) ∧
    (∀ W : ℕ, 5 ≤ W → ∀ L : List Bool → Bool, InPSPACE L ↔ InUniformBottleneck W L) ∧
    (∀ W : ℕ, 5 ≤ W → ∀ L : List Bool → Bool, InPSPACE L ↔ InUniformPermBottleneck W L) :=
  ⟨by decide,
   ⟨s3_isSolvable, s4_isSolvable, s5_not_isSolvable⟩,
   cf91_width2_perm_cannot_compute_and2,
   fun _ hW L => cf91_pspace_eq_widthW_bottleneck hW L,
   fun _ hW L => cf91_pspace_eq_widthW_perm_bottleneck hW L⟩

/-! ## Section 3: Executable Kernel-Checked `decide` Witnesses -/

/-- Propositional matrix `x₀ ∨ x₁` encoded in `Formula 2` as `¬(¬x₀ ∧ ¬x₁)`. -/
def phiOr2 : Formula 2 :=
  .neg (.conj (.neg (.var 0)) (.neg (.var 1)))

/-- Propositional matrix `x₀ ∧ x₁` encoded in `Formula 2`. -/
def phiAnd2 : Formula 2 :=
  .conj (.var 0) (.var 1)

/-- Propositional matrix `(x₀ ∧ x₂) ∨ (¬x₀ ∧ x₁)` encoded in `Formula 3`. -/
def phiMux3 : Formula 3 :=
  .neg (.conj (.neg (.conj (.var 0) (.var 2)))
              (.neg (.conj (.neg (.var 0)) (.var 1))))

/-- **Executable `decide` Witness 1 (`A₅` Five-Cycle Commutator):**
Verifies `[α, β] = γ`, `γ ≠ 1`, `γ 0 = 3 ≠ 0`, `IsFiveCycle α`, `IsFiveCycle β`,
`IsFiveCycle γ`, and `sign α = sign β = sign γ = 1`. -/
theorem cf91_five_cycle_commutator_witness_decide :
    gcomm alpha5 beta5 = gamma5 ∧
    gamma5 ≠ 1 ∧
    gamma5 0 = 3 ∧
    gamma5 0 ≠ 0 ∧
    IsFiveCycle alpha5 ∧
    IsFiveCycle beta5 ∧
    IsFiveCycle gamma5 ∧
    Equiv.Perm.sign alpha5 = 1 ∧
    Equiv.Perm.sign beta5 = 1 ∧
    Equiv.Perm.sign gamma5 = 1 := by
  decide

/-- **Executable `decide` Witness 2a (True Depth-`2` QBF `∃ x₀, ∀ x₁, x₀ ∨ x₁`):**
Compiles `∃ x₀, ∀ x₁, x₀ ∨ x₁` via `evalStepQBF` and executes all `4² = 16` sequential passes,
confirming `evalQBF = true`, product `= γ`, and final `5`-state bottleneck register `= 3 ≠ 0`. -/
theorem cf91_qbf_depth2_true_witness_decide :
    evalQBF [true, false] phiOr2 = true ∧
    prodRev 16 (evalStepQBF [true, false] phiOr2 gamma5) = gamma5 ∧
    runBottleneck 5 16 (fun t q => evalStepQBF [true, false] phiOr2 gamma5 t q) 0 = 3 := by
  decide

/-- **Executable `decide` Witness 2b (False Depth-`2` QBF `∀ x₀, ∃ x₁, x₀ ∧ x₁`):**
Compiles `∀ x₀, ∃ x₁, x₀ ∧ x₁` via `evalStepQBF` and executes all `4² = 16` sequential passes,
confirming `evalQBF = false`, product `= 1`, and final `5`-state bottleneck register `= 0`. -/
theorem cf91_qbf_depth2_false_witness_decide :
    evalQBF [false, true] phiAnd2 = false ∧
    prodRev 16 (evalStepQBF [false, true] phiAnd2 gamma5) = 1 ∧
    runBottleneck 5 16 (fun t q => evalStepQBF [false, true] phiAnd2 gamma5 t q) 0 = 0 := by
  decide

/-- **Concrete Depth-`3` QBF Witness (`∃ x₀, ∀ x₁, ∃ x₂, (x₀ ∧ x₂) ∨ (¬x₀ ∧ x₁)`):**
Confirms `evalQBF = true` by `decide`, then applies `prodRev_evalStepQBF` and
`runBottleneck_perm_eq_prodRev` to certify all `4³ = 64` sequential passes yield `γ` and state `3`. -/
theorem cf91_qbf_depth3_true_witness :
    evalQBF [true, false, true] phiMux3 = true ∧
    prodRev 64 (evalStepQBF [true, false, true] phiMux3 gamma5) = gamma5 ∧
    runBottleneck 5 64 (fun t q => evalStepQBF [true, false, true] phiMux3 gamma5 t q) 0 = 3 := by
  have hev : evalQBF [true, false, true] phiMux3 = true := by decide
  have hpr : prodRev 64 (evalStepQBF [true, false, true] phiMux3 gamma5) = gamma5 := by
    simpa [hev] using prodRev_evalStepQBF [true, false, true] phiMux3 isFiveCycle_gamma5
  refine ⟨hev, hpr, ?_⟩
  rw [runBottleneck_perm_eq_prodRev, hpr]
  exact gamma5_zero_eq

/-- **Executable `decide` Witness 3 (All `8` `GF(2)`-Affine Functions on `{0, 1}²` Disagree with `AND₂`):**
Exhaustively checks every triple `(c, m₀, m₁) ∈ Bool³` against the four inputs of `Fin 2 → Bool`. -/
theorem cf91_gf2_affine_disagrees_and2_decide :
    ∀ c m0 m1 : Bool,
      ∃ b0 b1 : Bool,
        evalAffine c (fun i : Fin 2 => match i with | 0 => m0 | 1 => m1) (vec2 b0 b1) ≠
          and2 (vec2 b0 b1) := by
  decide

/-- Concrete transposition `(0 1) ∈ S₄` for depth-`2` / depth-`3` commutator witnesses. -/
def s4Swap01 : Equiv.Perm (Fin 4) :=
  mkInv4 (fun i => match i with | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3) (by decide)

/-- Concrete transposition `(1 2) ∈ S₄`. -/
def s4Swap12 : Equiv.Perm (Fin 4) :=
  mkInv4 (fun i => match i with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3) (by decide)

/-- Concrete transposition `(2 3) ∈ S₄`. -/
def s4Swap23 : Equiv.Perm (Fin 4) :=
  mkInv4 (fun i => match i with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2) (by decide)

/-- Concrete transposition `(0 3) ∈ S₄`. -/
def s4Swap03 : Equiv.Perm (Fin 4) :=
  mkInv4 (fun i => match i with | 0 => 3 | 1 => 1 | 2 => 2 | 3 => 0) (by decide)

/-- **Executable `decide` Witness 4 (Depth-`2` `S₄` Commutators Land in `V₄` and Commute,
Contrasted with Depth-`2` Non-Vanishing in `A₅`):**
Verifies purely by `decide` that two explicit depth-`2` commutators in `S₄` equal the distinct
non-identity Klein four-elements `v4Elem 2 = (0 3)(1 2)` and `v4Elem 1 = (0 2)(1 3)` whose
commutator is `1`, while `fiveCycleCommTree 2 gamma5` in `A₅` evaluates to `γ ≠ 1`. -/
theorem cf91_s4_depth2_v4_vs_a5_depth2_witness_decide :
    gcomm (gcomm s4Swap01 s4Swap12) (gcomm s4Swap23 s4Swap03) = v4Elem 2 ∧
    gcomm (gcomm s4Swap12 s4Swap23) (gcomm s4Swap01 s4Swap03) = v4Elem 1 ∧
    IsKleinV4 (v4Elem 2) ∧
    IsKleinV4 (v4Elem 1) ∧
    v4Elem 2 ≠ 1 ∧
    v4Elem 1 ≠ 1 ∧
    gcomm (v4Elem 2) (v4Elem 1) = 1 ∧
    (fiveCycleCommTree 2 gamma5).eval = gamma5 ∧
    (fiveCycleCommTree 2 gamma5).eval ≠ 1 := by
  decide

/-- **Depth-`3` Contrast Witness (`S₄` Collapse versus `A₅` Non-Vanishing):**
Combines the depth-`3` commutator collapse in `S₄` (`= 1`) with the non-vanishing depth-`3` `A₅`
five-cycle commutator tree `fiveCycleCommTree 3 gamma5` (`= γ ≠ 1`). -/
theorem cf91_s4_vs_a5_depth3_commutator_witness :
    gcomm
      (gcomm (gcomm s4Swap01 s4Swap12) (gcomm s4Swap23 s4Swap03))
      (gcomm (gcomm s4Swap12 s4Swap23) (gcomm s4Swap01 s4Swap03)) = 1 ∧
    (fiveCycleCommTree 3 gamma5).eval = gamma5 ∧
    (fiveCycleCommTree 3 gamma5).eval ≠ 1 := by
  have hs4 := s4_depth3_commutator_eq_one
    s4Swap01 s4Swap12 s4Swap23 s4Swap03 s4Swap12 s4Swap23 s4Swap01 s4Swap03
  have ha5 := (fiveCycleCommTree_spec 3 gamma5 isFiveCycle_gamma5).2
  exact ⟨hs4, ha5, by rw [ha5]; exact gamma5_ne_one⟩

end PNP.CF91SolvableObstructionsAndSharpnessTheorem
