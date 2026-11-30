/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VTC0AndVNC1KPTWitnessingCore

/-!
# Multi-String `SOWit` Circuit & Formula Compilers (`V⁰ → AC⁰`, `VTC⁰ → TC⁰`, `VNC¹ → NC¹`)

This module builds on `PNP.VTC0AndVNC1KPTWitnessingCore` to compile arbitrary multi-string
second-order witness DAGs (`SOWit .v0`, `SOWit .vtc0`, `SOWit .vnc1`) over packed multi-string
environments into:

1. **Multi-String `V⁰ → AC⁰` (`Section 1.1`):**
   `AC0EnvOk`, `multiAC0CompileForm`, `multiAC0CompileSOWit`, and `multiAC0CompileSOWit_spec`
   (constant-depth, polynomial-size, XOR-free `AC02Formula` outputs).
2. **Multi-String `VTC⁰ → TC⁰` (`Section 1.2`):**
   `tc0NumOnesBitOuter` (3-layer unit-weight Hamming-weight bit gadget), `TC0MultiEnvOk`,
   `multiTC0CompileForm`, `multiTC0CompileSOWit`, and `multiTC0CompileSOWit_spec`
   (constant-depth, polynomial-size, unit-weight `TC0Circuit` outputs).
3. **Multi-String `VNC¹ → NC¹` (`Section 1.3`):**
   Balanced binary-tree `nc1CombineList` (via `ac02ToNC1` + `composeNC1`), constant-depth
   10-wire `nc1BfvGateOuter`, `NC1MultiEnvOk`, `multiNC1CompileForm`, `multiNC1CompileBFV`,
   `multiNC1CompileSOWit`, and `multiNC1CompileSOWit_spec` (`O(log n)`-depth, polynomial-size
   fan-in-2 `NC1Formula` outputs), together with packed slice-environment constructors.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.VTC0AndVNC1KPTWitnessing

open PNP.SecondOrderBoundedArith
open PNP.ParisWilkieAC0FregeIndependence
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ThresholdAndNaturalProofsFrontier hiding Word
open PNP.Depth3TC0AndPRFFrontier hiding Word
open PNP.ConstructiveKarpLipton hiding Word
open PNP.NaturalProofsBarrier hiding Word

/-! ## Section 1: Multi-String `SOWit` Compilers (`V⁰ → AC⁰`, `VTC⁰ → TC⁰`, `VNC¹ → NC¹`) -/

private theorem numTerm_evalLen_le_pow_here (t : NumTerm) (B : Nat) (hB : 2 ≤ B)
    (ρ L : Nat → Nat) (hρ : ∀ y, ρ y ≤ B) (hL : ∀ U, L U ≤ B) :
    t.evalLen ρ L ≤ B ^ t.polyExp :=
  numTerm_evalLen_le_pow_bound t B hB ρ L hρ hL

private theorem nat_log2_mul_le_here (a b : Nat) :
    Nat.log 2 (a * b) ≤ Nat.log 2 a + Nat.log 2 b + 1 := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · have h1 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) a
      have h2 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) b
      have hprod : a * b < 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) := by
        rw [show Nat.log 2 a + Nat.log 2 b + 2 = (Nat.log 2 a + 1) + (Nat.log 2 b + 1) by omega,
          Nat.pow_add]
        exact Nat.mul_lt_mul'' h1 h2
      have hle : 2 ^ Nat.log 2 (a * b) ≤ a * b := Nat.pow_log_le_self 2 (Nat.mul_ne_zero ha hb)
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_le_of_lt hle hprod)
      omega

private theorem nat_log2_pow_le_here (a : Nat) :
    ∀ k : Nat, Nat.log 2 (a ^ k) ≤ k * (Nat.log 2 a + 1)
  | 0 => by simp
  | k + 1 => by
      rw [Nat.pow_succ]
      have h1 := nat_log2_mul_le_here (a ^ k) a
      have ih := nat_log2_pow_le_here a k
      rw [Nat.add_mul, Nat.one_mul]; omega

private theorem nat_log_two_le_log2_here (m : Nat) : Nat.log 2 m ≤ Nat.log2 m := by
  by_cases hm : m = 0
  · subst hm; simp
  · exact (Nat.le_log2 hm).mpr (Nat.pow_log_le_self 2 hm)

/-! ### 1.1: Multi-String `V⁰ → AC⁰` Compilation -/

/-- Multi-string `AC⁰` environment invariant: every formula in `senv U` is XOR-free of depth `≤ D`
and size `≤ S`, and evaluates on `n`-bit inputs `x` to `σFn x U`. -/
def AC0EnvOk (n D S : Nat) (senv : Nat → List (AC02Formula n)) (σFn : Word → Nat → Word) : Prop :=
  (∀ U, ∀ f ∈ senv U, f.hasNoXor = true ∧ f.depth ≤ D ∧ f.size ≤ S) ∧
  (∀ x : Word, x.length = n → ∀ U, (senv U).map (·.eval (wordAssignment x)) = σFn x U)

private theorem AC0EnvOk.len_eq {n D S : Nat} {senv : Nat → List (AC02Formula n)}
    {σFn : Word → Nat → Word} (h : AC0EnvOk n D S senv σFn) {x : Word} (hx : x.length = n)
    (U : Nat) : (σFn x U).length = (senv U).length := by
  rw [← h.2 x hx U, List.length_map]

private theorem AC0EnvOk.evalTerm_eq {n D S : Nat} {senv : Nat → List (AC02Formula n)}
    {σFn : Word → Nat → Word} (h : AC0EnvOk n D S senv σFn) {x : Word} (hx : x.length = n)
    (ρ : Nat → Nat) (t : NumTerm) :
    t.eval ρ (σFn x) = t.evalLen ρ (fun U => (senv U).length) := by
  dsimp only [NumTerm.eval]
  have hfun : (fun U => (σFn x U).length) = (fun U => (senv U).length) :=
    funext fun U => h.len_eq hx U
  rw [hfun]

/-- Compiles a `SigmaB0Form` over a multi-string `AC02Formula n` environment `senv`. -/
def multiAC0CompileForm {n : Nat} (ρ : Nat → Nat) (senv : Nat → List (AC02Formula n)) :
    SigmaB0Form → AC02Formula n
  | .eq t₁ t₂ =>
      .const (decide (t₁.evalLen ρ (fun U => (senv U).length) =
        t₂.evalLen ρ (fun U => (senv U).length)))
  | .le t₁ t₂ =>
      .const (decide (t₁.evalLen ρ (fun U => (senv U).length) ≤
        t₂.evalLen ρ (fun U => (senv U).length)))
  | .lt t₁ t₂ =>
      .const (decide (t₁.evalLen ρ (fun U => (senv U).length) <
        t₂.evalLen ρ (fun U => (senv U).length)))
  | .const b => .const b
  | .mem t U => (senv U).getD (t.evalLen ρ (fun V => (senv V).length)) (.const false)
  | .neg φ => .neg (multiAC0CompileForm ρ senv φ)
  | .and φ ψ => .andList [multiAC0CompileForm ρ senv φ, multiAC0CompileForm ρ senv ψ]
  | .or φ ψ => .orList [multiAC0CompileForm ρ senv φ, multiAC0CompileForm ρ senv ψ]
  | .bAll x b φ =>
      let bound := b.evalLen ρ (fun U => (senv U).length)
      .andList ((List.range bound).map fun k => multiAC0CompileForm (updateEnv ρ x k) senv φ)
  | .bEx x b φ =>
      let bound := b.evalLen ρ (fun U => (senv U).length)
      .orList ((List.range bound).map fun k => multiAC0CompileForm (updateEnv ρ x k) senv φ)

private theorem ac02_allNoXor_of_mem {n : Nat} :
    ∀ fs : List (AC02Formula n), (∀ f ∈ fs, f.hasNoXor = true) →
      AC02Formula.hasNoXor.allNoXor fs = true
  | [], _ => rfl
  | f :: fs, h => by
      simp only [AC02Formula.hasNoXor.allNoXor, Bool.and_eq_true]
      exact ⟨h f List.mem_cons_self, ac02_allNoXor_of_mem fs fun g hg => h g (List.mem_cons_of_mem _ hg)⟩

private theorem ac02_maxDepth_le_of_mem {n D : Nat} :
    ∀ fs : List (AC02Formula n), (∀ f ∈ fs, f.depth ≤ D) →
      AC02Formula.depth.maxDepth fs ≤ D
  | [], _ => Nat.zero_le _
  | f :: fs, h => by
      dsimp only [AC02Formula.depth.maxDepth]
      exact Nat.max_le.mpr
        ⟨h f List.mem_cons_self, ac02_maxDepth_le_of_mem fs fun g hg => h g (List.mem_cons_of_mem _ hg)⟩

private theorem ac02_sumSize_le_of_mem {n S : Nat} :
    ∀ fs : List (AC02Formula n), (∀ f ∈ fs, f.size ≤ S) →
      AC02Formula.size.sumSize fs ≤ fs.length * S
  | [], _ => by simp [AC02Formula.size.sumSize]
  | f :: fs, h => by
      have h1 := h f List.mem_cons_self
      have h2 := ac02_sumSize_le_of_mem fs fun g hg => h g (List.mem_cons_of_mem _ hg)
      simp only [AC02Formula.size.sumSize, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

private theorem ac02_evalAnd_eq_all {n : Nat} (a : Fin n → Bool) :
    ∀ fs : List (AC02Formula n), AC02Formula.eval.evalAnd a fs = fs.all (AC02Formula.eval a)
  | [] => rfl
  | f :: fs => by simp [AC02Formula.eval.evalAnd, ac02_evalAnd_eq_all a fs]

private theorem ac02_evalOr_eq_any {n : Nat} (a : Fin n → Bool) :
    ∀ fs : List (AC02Formula n), AC02Formula.eval.evalOr a fs = fs.any (AC02Formula.eval a)
  | [] => rfl
  | f :: fs => by simp [AC02Formula.eval.evalOr, ac02_evalOr_eq_any a fs]

/-- Specification of `multiAC0CompileForm`: constant depth increment, polynomial size multiplier,
XOR-free, and exact semantic agreement with `satSigmaB0`. -/
theorem multiAC0CompileForm_spec (φ : SigmaB0Form) :
    ∃ (dF kF : Nat), ∀ (n B D S : Nat) (_hB : 2 ≤ B) (_hS : 1 ≤ S)
      (ρ : Nat → Nat) (senv : Nat → List (AC02Formula n)) (σFn : Word → Nat → Word),
      (∀ y, ρ y ≤ B) → (∀ U, (senv U).length ≤ B) →
      AC0EnvOk n D S senv σFn →
      let r := multiAC0CompileForm ρ senv φ
      r.hasNoXor = true ∧
      r.depth ≤ D + dF ∧
      r.size ≤ B ^ kF * S ∧
      ∀ x : Word, x.length = n → r.eval (wordAssignment x) = satSigmaB0 ρ (σFn x) φ := by
  induction φ with
  | eq t₁ t₂ | le t₁ t₂ | lt t₁ t₂ | const b =>
      refine ⟨0, 0, fun n B D S _ hS ρ senv σFn _ _ hEnv => ?_⟩
      dsimp only [multiAC0CompileForm]
      refine ⟨rfl, Nat.zero_le _, by simp [AC02Formula.size]; exact hS, fun x hx => ?_⟩
      dsimp only [AC02Formula.eval, satSigmaB0]
      try rw [hEnv.evalTerm_eq hx ρ t₁, hEnv.evalTerm_eq hx ρ t₂]
  | mem t U =>
      refine ⟨0, 0, fun n B D S _ hS ρ senv σFn _ _ hEnv => ?_⟩
      dsimp only [multiAC0CompileForm]
      let idx := t.evalLen ρ (fun V => (senv V).length)
      by_cases hlt : idx < (senv U).length
      · have hmem : (senv U).getD idx (.const false) ∈ senv U := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          exact List.getElem_mem _
        have ⟨h1, h2, h3⟩ := hEnv.1 U _ hmem
        refine ⟨h1, by omega, by simpa using h3, fun x hx => ?_⟩
        dsimp only [satSigmaB0]
        rw [hEnv.evalTerm_eq hx ρ t, ← hEnv.2 x hx U]
        dsimp only [OracleCircuit.lookup]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
          List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
      · have hgd : (senv U).getD idx (.const false) = .const false := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        rw [hgd]
        refine ⟨rfl, Nat.zero_le _, by simp [AC02Formula.size]; exact hS, fun x hx => ?_⟩
        dsimp only [AC02Formula.eval, satSigmaB0]
        rw [hEnv.evalTerm_eq hx ρ t, ← hEnv.2 x hx U]
        dsimp only [OracleCircuit.lookup]
        rw [List.getElem?_eq_none (by simp; omega)]; rfl
  | neg φ ih =>
      obtain ⟨d₁, k₁, h₁⟩ := ih
      refine ⟨d₁, k₁ + 1, fun n B D S hB hS ρ senv σFn hρ hL hEnv => ?_⟩
      obtain ⟨hno, hdep, hsz, hev⟩ := h₁ n B D S hB hS ρ senv σFn hρ hL hEnv
      have hp : 1 ≤ B ^ k₁ * S := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      refine ⟨hno, hdep, ?_, fun x hx => by
        dsimp only [multiAC0CompileForm, AC02Formula.eval, satSigmaB0]; rw [hev x hx]⟩
      dsimp only [multiAC0CompileForm, AC02Formula.size]
      calc 1 + (multiAC0CompileForm ρ senv φ).size ≤ 2 * (B ^ k₁ * S) := by omega
        _ ≤ B * (B ^ k₁ * S) := Nat.mul_le_mul_right _ hB
        _ = B ^ (k₁ + 1) * S := by rw [← Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm B]
  | and φ ψ ih₁ ih₂ =>
      obtain ⟨d₁, k₁, h₁⟩ := ih₁
      obtain ⟨d₂, k₂, h₂⟩ := ih₂
      refine ⟨max d₁ d₂ + 1, max k₁ k₂ + 2, fun n B D S hB hS ρ senv σFn hρ hL hEnv => ?_⟩
      obtain ⟨hno₁, hd₁, hs₁, he₁⟩ := h₁ n B D S hB hS ρ senv σFn hρ hL hEnv
      obtain ⟨hno₂, hd₂, hs₂, he₂⟩ := h₂ n B D S hB hS ρ senv σFn hρ hL hEnv
      let m := max k₁ k₂
      have hm1 : B ^ k₁ * S ≤ B ^ m * S :=
        Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
      have hm2 : B ^ k₂ * S ≤ B ^ m * S :=
        Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
      have hp : 1 ≤ B ^ m * S := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      have h4 : 4 ≤ B ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hB hB
      refine ⟨by simp [multiAC0CompileForm, AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor, hno₁, hno₂],
        by dsimp only [multiAC0CompileForm, AC02Formula.depth, AC02Formula.depth.maxDepth]; omega, ?_,
        fun x hx => by
          dsimp only [multiAC0CompileForm, AC02Formula.eval, AC02Formula.eval.evalAnd, satSigmaB0]
          rw [he₁ x hx, he₂ x hx, Bool.and_true]⟩
      dsimp only [multiAC0CompileForm, AC02Formula.size, AC02Formula.size.sumSize]
      calc 1 + ((multiAC0CompileForm ρ senv φ).size + ((multiAC0CompileForm ρ senv ψ).size + 0))
            ≤ 4 * (B ^ m * S) := by omega
        _ ≤ B ^ 2 * (B ^ m * S) := Nat.mul_le_mul_right _ h4
        _ = B ^ (m + 2) * S := by rw [← Nat.mul_assoc, Nat.pow_add, Nat.mul_comm (B ^ 2)]
  | or φ ψ ih₁ ih₂ =>
      obtain ⟨d₁, k₁, h₁⟩ := ih₁
      obtain ⟨d₂, k₂, h₂⟩ := ih₂
      refine ⟨max d₁ d₂ + 1, max k₁ k₂ + 2, fun n B D S hB hS ρ senv σFn hρ hL hEnv => ?_⟩
      obtain ⟨hno₁, hd₁, hs₁, he₁⟩ := h₁ n B D S hB hS ρ senv σFn hρ hL hEnv
      obtain ⟨hno₂, hd₂, hs₂, he₂⟩ := h₂ n B D S hB hS ρ senv σFn hρ hL hEnv
      let m := max k₁ k₂
      have hm1 : B ^ k₁ * S ≤ B ^ m * S :=
        Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
      have hm2 : B ^ k₂ * S ≤ B ^ m * S :=
        Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
      have hp : 1 ≤ B ^ m * S := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      have h4 : 4 ≤ B ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hB hB
      refine ⟨by simp [multiAC0CompileForm, AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor, hno₁, hno₂],
        by dsimp only [multiAC0CompileForm, AC02Formula.depth, AC02Formula.depth.maxDepth]; omega, ?_,
        fun x hx => by
          dsimp only [multiAC0CompileForm, AC02Formula.eval, AC02Formula.eval.evalOr, satSigmaB0]
          rw [he₁ x hx, he₂ x hx, Bool.or_false]⟩
      dsimp only [multiAC0CompileForm, AC02Formula.size, AC02Formula.size.sumSize]
      calc 1 + ((multiAC0CompileForm ρ senv φ).size + ((multiAC0CompileForm ρ senv ψ).size + 0))
            ≤ 4 * (B ^ m * S) := by omega
        _ ≤ B ^ 2 * (B ^ m * S) := Nat.mul_le_mul_right _ h4
        _ = B ^ (m + 2) * S := by rw [← Nat.mul_assoc, Nat.pow_add, Nat.mul_comm (B ^ 2)]
  | bAll x b φ ih =>
      obtain ⟨d₁, k₁, h₁⟩ := ih
      let eb := b.polyExp
      refine ⟨d₁ + 1, eb * (k₁ + 1) + 1, fun n B D S hB hS ρ senv σFn hρ hL hEnv => ?_⟩
      let bound := b.evalLen ρ (fun U => (senv U).length)
      let B' := B ^ eb
      have hbound : bound ≤ B' := numTerm_evalLen_le_pow_here b B hB ρ _ hρ hL
      have hB' : 2 ≤ B' := Nat.le_trans hB (Nat.le_self_pow (Nat.ne_of_gt b.polyExp_pos) B)
      have hBB' : B ≤ B' := Nat.le_self_pow (Nat.ne_of_gt b.polyExp_pos) B
      let fs := (List.range bound).map fun k => multiAC0CompileForm (updateEnv ρ x k) senv φ
      have hmem : ∀ f ∈ fs, f.hasNoXor = true ∧ f.depth ≤ D + d₁ ∧ f.size ≤ B' ^ k₁ * S := by
        intro f hf
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hf
        have hklt : k < bound := List.mem_range.mp hk
        have hρ' : ∀ y, updateEnv ρ x k y ≤ B' := fun y => by
          by_cases hy : y = x
          · subst hy; rw [updateEnv_same]; omega
          · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB'
        have ⟨r1, r2, r3, _⟩ := h₁ n B' D S hB' hS _ senv σFn hρ' (fun U => Nat.le_trans (hL U) hBB') hEnv
        exact ⟨r1, r2, r3⟩
      refine ⟨ac02_allNoXor_of_mem fs fun f hf => (hmem f hf).1,
        by dsimp only [multiAC0CompileForm, AC02Formula.depth]
           have hmd := ac02_maxDepth_le_of_mem fs fun f hf => (hmem f hf).2.1
           dsimp only [fs, bound] at hmd; omega,
        ?_, fun xw hxw => ?_⟩
      · dsimp only [multiAC0CompileForm, AC02Formula.size]
        have hsum := ac02_sumSize_le_of_mem fs fun f hf => (hmem f hf).2.2
        have hlen : fs.length = bound := by simp [fs]
        have hprod : bound * (B' ^ k₁ * S) ≤ B ^ (eb * (k₁ + 1)) * S := by
          have h1 : B' * B' ^ k₁ = B ^ (eb * (k₁ + 1)) := by
            dsimp only [B']; rw [← Nat.pow_succ', ← Nat.pow_mul]
          rw [← Nat.mul_assoc]
          exact Nat.mul_le_mul_right S (Nat.le_trans (Nat.mul_le_mul_right _ hbound) (Nat.le_of_eq h1))
        have hp : 1 ≤ B ^ (eb * (k₁ + 1)) * S := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
        calc 1 + AC02Formula.size.sumSize fs
              ≤ 1 + bound * (B' ^ k₁ * S) := by rw [← hlen]; omega
          _ ≤ 2 * (B ^ (eb * (k₁ + 1)) * S) := by omega
          _ ≤ B * (B ^ (eb * (k₁ + 1)) * S) := Nat.mul_le_mul_right _ hB
          _ = B ^ (eb * (k₁ + 1) + 1) * S := by rw [← Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm B]
      · dsimp only [multiAC0CompileForm, AC02Formula.eval, satSigmaB0]
        rw [ac02_evalAnd_eq_all, hEnv.evalTerm_eq hxw ρ b, List.all_map]
        refine Bool.eq_iff_iff.mpr ?_
        simp only [List.all_eq_true, List.mem_range, Function.comp_apply]
        refine forall₂_congr fun k hk => ?_
        have hρ' : ∀ y, updateEnv ρ x k y ≤ B' := fun y => by
          by_cases hy : y = x
          · subst hy; rw [updateEnv_same]; omega
          · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB'
        rw [(h₁ n B' D S hB' hS _ senv σFn hρ' (fun U => Nat.le_trans (hL U) hBB') hEnv).2.2.2 xw hxw]
  | bEx x b φ ih =>
      obtain ⟨d₁, k₁, h₁⟩ := ih
      let eb := b.polyExp
      refine ⟨d₁ + 1, eb * (k₁ + 1) + 1, fun n B D S hB hS ρ senv σFn hρ hL hEnv => ?_⟩
      let bound := b.evalLen ρ (fun U => (senv U).length)
      let B' := B ^ eb
      have hbound : bound ≤ B' := numTerm_evalLen_le_pow_here b B hB ρ _ hρ hL
      have hB' : 2 ≤ B' := Nat.le_trans hB (Nat.le_self_pow (Nat.ne_of_gt b.polyExp_pos) B)
      have hBB' : B ≤ B' := Nat.le_self_pow (Nat.ne_of_gt b.polyExp_pos) B
      let fs := (List.range bound).map fun k => multiAC0CompileForm (updateEnv ρ x k) senv φ
      have hmem : ∀ f ∈ fs, f.hasNoXor = true ∧ f.depth ≤ D + d₁ ∧ f.size ≤ B' ^ k₁ * S := by
        intro f hf
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hf
        have hklt : k < bound := List.mem_range.mp hk
        have hρ' : ∀ y, updateEnv ρ x k y ≤ B' := fun y => by
          by_cases hy : y = x
          · subst hy; rw [updateEnv_same]; omega
          · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB'
        have ⟨r1, r2, r3, _⟩ := h₁ n B' D S hB' hS _ senv σFn hρ' (fun U => Nat.le_trans (hL U) hBB') hEnv
        exact ⟨r1, r2, r3⟩
      refine ⟨ac02_allNoXor_of_mem fs fun f hf => (hmem f hf).1,
        by dsimp only [multiAC0CompileForm, AC02Formula.depth]
           have hmd := ac02_maxDepth_le_of_mem fs fun f hf => (hmem f hf).2.1
           dsimp only [fs, bound] at hmd; omega,
        ?_, fun xw hxw => ?_⟩
      · dsimp only [multiAC0CompileForm, AC02Formula.size]
        have hsum := ac02_sumSize_le_of_mem fs fun f hf => (hmem f hf).2.2
        have hlen : fs.length = bound := by simp [fs]
        have hprod : bound * (B' ^ k₁ * S) ≤ B ^ (eb * (k₁ + 1)) * S := by
          have h1 : B' * B' ^ k₁ = B ^ (eb * (k₁ + 1)) := by
            dsimp only [B']; rw [← Nat.pow_succ', ← Nat.pow_mul]
          rw [← Nat.mul_assoc]
          exact Nat.mul_le_mul_right S (Nat.le_trans (Nat.mul_le_mul_right _ hbound) (Nat.le_of_eq h1))
        have hp : 1 ≤ B ^ (eb * (k₁ + 1)) * S := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
        calc 1 + AC02Formula.size.sumSize fs
              ≤ 1 + bound * (B' ^ k₁ * S) := by rw [← hlen]; omega
          _ ≤ 2 * (B ^ (eb * (k₁ + 1)) * S) := by omega
          _ ≤ B * (B ^ (eb * (k₁ + 1)) * S) := Nat.mul_le_mul_right _ hB
          _ = B ^ (eb * (k₁ + 1) + 1) * S := by rw [← Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm B]
      · dsimp only [multiAC0CompileForm, AC02Formula.eval, satSigmaB0]
        rw [ac02_evalOr_eq_any, hEnv.evalTerm_eq hxw ρ b, List.any_map]
        refine Bool.eq_iff_iff.mpr ?_
        simp only [List.any_eq_true, List.mem_range, Function.comp_apply]
        refine exists_congr fun k => and_congr_right fun hk => ?_
        have hρ' : ∀ y, updateEnv ρ x k y ≤ B' := fun y => by
          by_cases hy : y = x
          · subst hy; rw [updateEnv_same]; omega
          · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB'
        rw [(h₁ n B' D S hB' hS _ senv σFn hρ' (fun U => Nat.le_trans (hL U) hBB') hEnv).2.2.2 xw hxw]

/-- Compiles any `SOWit .v0` witness DAG over a multi-string `AC02Formula n` environment `senv`. -/
def multiAC0CompileSOWit {n : Nat} (ρ : Nat → Nat) (senv : Nat → List (AC02Formula n)) :
    SOWit .v0 → List (AC02Formula n)
  | .constFalse t => List.replicate (t.evalLen ρ (fun U => (senv U).length)) (.const false)
  | .strVarClamp Z t =>
      let L := t.evalLen ρ (fun U => (senv U).length)
      (senv Z).take L ++ List.replicate (L - (senv Z).length) (.const false)
  | .strDef F =>
      let L := F.lenTerm.evalLen ρ (fun U => (senv U).length)
      (List.range L).map fun i => multiAC0CompileForm (updateEnv ρ F.bitVar i) senv F.bitForm
  | .ite cond t w₁ w₂ =>
      let L := t.evalLen ρ (fun U => (senv U).length)
      let fc := multiAC0CompileForm ρ senv cond
      let o₁ := multiAC0CompileSOWit ρ senv w₁
      let o₂ := multiAC0CompileSOWit ρ senv w₂
      (List.range L).map fun i => ac02Mux fc (o₁.getD i (.const false)) (o₂.getD i (.const false))
  | .iteSat Y cand φ t w₁ w₂ =>
      let L := t.evalLen ρ (fun U => (senv U).length)
      let oC := multiAC0CompileSOWit ρ senv cand
      let fc := multiAC0CompileForm ρ (updateEnv senv Y oC) φ
      let o₁ := multiAC0CompileSOWit ρ senv w₁
      let o₂ := multiAC0CompileSOWit ρ senv w₂
      (List.range L).map fun i => ac02Mux fc (o₁.getD i (.const false)) (o₂.getD i (.const false))
  | .letStr Z t _ g body =>
      let L := t.evalLen ρ (fun U => (senv U).length)
      let og := multiAC0CompileSOWit ρ senv g
      let ob := multiAC0CompileSOWit ρ (updateEnv senv Z og) body
      ob.take L ++ List.replicate (L - ob.length) (.const false)
  | .numOnes hT .. => by cases hT
  | .bfv hT .. => by cases hT
  | .iterHead hT .. => by cases hT
  | .iterTail hT .. => by cases hT

/-- Exact specification of `multiAC0CompileSOWit`: every `SOWit .v0` compiles to constant-depth,
polynomial-size, XOR-free `AC02Formula n` outputs matching `w.eval ρ (σFn x)`. -/
theorem multiAC0CompileSOWit_spec (w : SOWit .v0) :
    ∃ (dW lW kW : Nat), ∀ (n B D S : Nat) (_hB : 2 ≤ B) (_hS : 1 ≤ S)
      (ρ : Nat → Nat) (senv : Nat → List (AC02Formula n)) (σFn : Word → Nat → Word),
      (∀ y, ρ y ≤ B) → (∀ U, (senv U).length ≤ B) →
      AC0EnvOk n D S senv σFn →
      let outs := multiAC0CompileSOWit ρ senv w
      outs.length = w.lenTerm.evalLen ρ (fun U => (senv U).length) ∧
      outs.length ≤ B ^ lW ∧
      (∀ f ∈ outs, f.hasNoXor = true ∧ f.depth ≤ D + dW ∧ f.size ≤ B ^ kW * S) ∧
      ∀ x : Word, x.length = n → outs.map (·.eval (wordAssignment x)) = w.eval ρ (σFn x) := by
  induction w with
  | constFalse t =>
      refine ⟨0, t.polyExp, 0, fun n B D S hB hS ρ senv σFn hρ hL hEnv => ?_⟩
      dsimp only [multiAC0CompileSOWit, SOWit.lenTerm]
      refine ⟨List.length_replicate,
        by rw [List.length_replicate]; exact numTerm_evalLen_le_pow_here t B hB ρ _ hρ hL,
        fun f hf => by
          obtain ⟨_, rfl⟩ := List.mem_replicate.mp hf
          exact ⟨rfl, Nat.zero_le _, by simp [AC02Formula.size]; exact hS⟩,
        fun x hx => by dsimp only [SOWit.eval]; rw [hEnv.evalTerm_eq hx ρ t, List.map_replicate]; rfl⟩
  | strVarClamp Z t =>
      refine ⟨0, t.polyExp, 0, fun n B D S hB hS ρ senv σFn hρ hL hEnv => ?_⟩
      dsimp only [multiAC0CompileSOWit, SOWit.lenTerm]
      have hlen : ((senv Z).take (t.evalLen ρ fun U => (senv U).length) ++
          List.replicate ((t.evalLen ρ fun U => (senv U).length) - (senv Z).length)
            (AC02Formula.const false)).length = t.evalLen ρ (fun U => (senv U).length) := by
        rw [List.length_append, List.length_take, List.length_replicate]; omega
      refine ⟨hlen, by rw [hlen]; exact numTerm_evalLen_le_pow_here t B hB ρ _ hρ hL,
        fun f hf => ?_, fun x hx => ?_⟩
      · rcases List.mem_append.mp hf with h1 | h2
        · have ⟨r1, r2, r3⟩ := hEnv.1 Z f (List.mem_of_mem_take h1)
          exact ⟨r1, by omega, by simpa using r3⟩
        · obtain ⟨_, rfl⟩ := List.mem_replicate.mp h2
          exact ⟨rfl, Nat.zero_le _, by simp [AC02Formula.size]; exact hS⟩
      · dsimp only [SOWit.eval, padToLen]
        rw [hEnv.evalTerm_eq hx ρ t, List.map_append, List.map_take, List.map_replicate,
          hEnv.2 x hx Z, hEnv.len_eq hx Z]; rfl
  | strDef F =>
      obtain ⟨dF, kF, hF⟩ := multiAC0CompileForm_spec F.bitForm
      let eL := F.lenTerm.polyExp
      refine ⟨dF, eL, eL * kF, fun n B D S hB hS ρ senv σFn hρ hL hEnv => ?_⟩
      let L := F.lenTerm.evalLen ρ (fun U => (senv U).length)
      let B' := B ^ eL
      have hL_le : L ≤ B' := numTerm_evalLen_le_pow_here F.lenTerm B hB ρ _ hρ hL
      have hB' : 2 ≤ B' := Nat.le_trans hB (Nat.le_self_pow (Nat.ne_of_gt F.lenTerm.polyExp_pos) B)
      have hBB' : B ≤ B' := Nat.le_self_pow (Nat.ne_of_gt F.lenTerm.polyExp_pos) B
      dsimp only [multiAC0CompileSOWit, SOWit.lenTerm]
      refine ⟨by simp, by simp; exact hL_le, fun f hf => ?_, fun x hx => ?_⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
        have hilt : i < L := List.mem_range.mp hi
        have hρ' : ∀ y, updateEnv ρ F.bitVar i y ≤ B' := fun y => by
          by_cases hy : y = F.bitVar
          · subst hy; rw [updateEnv_same]; omega
          · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB'
        obtain ⟨r1, r2, r3, _⟩ := hF n B' D S hB' hS _ senv σFn hρ'
          (fun U => Nat.le_trans (hL U) hBB') hEnv
        have hpow : B' ^ kF = B ^ (eL * kF) := by dsimp only [B']; rw [← Nat.pow_mul]
        exact ⟨r1, r2, by rw [hpow] at r3; exact r3⟩
      · dsimp only [SOWit.eval, SigmaB0StrDef.eval]
        rw [hEnv.evalTerm_eq hx ρ F.lenTerm, List.map_map]
        apply List.map_congr_left; intro i hi
        have hilt : i < L := List.mem_range.mp hi
        have hρ' : ∀ y, updateEnv ρ F.bitVar i y ≤ B' := fun y => by
          by_cases hy : y = F.bitVar
          · subst hy; rw [updateEnv_same]; omega
          · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB'
        exact (hF n B' D S hB' hS _ senv σFn hρ'
          (fun U => Nat.le_trans (hL U) hBB') hEnv).2.2.2 x hx
  | ite cond t w₁ w₂ ih₁ ih₂ =>
      obtain ⟨dc, kc, hc⟩ := multiAC0CompileForm_spec cond
      obtain ⟨d₁, _, k₁, h₁⟩ := ih₁
      obtain ⟨d₂, _, k₂, h₂⟩ := ih₂
      let dM := max dc (max d₁ d₂)
      let kM := max kc (max k₁ k₂)
      refine ⟨dM + 2, t.polyExp, kM + 3, fun n B D S hB hS ρ senv σFn hρ hL hEnv => ?_⟩
      obtain ⟨hnoc, hdc, hszc, hevc⟩ := hc n B D S hB hS ρ senv σFn hρ hL hEnv
      obtain ⟨_, _, ho₁, hev₁⟩ := h₁ n B D S hB hS ρ senv σFn hρ hL hEnv
      obtain ⟨_, _, ho₂, hev₂⟩ := h₂ n B D S hB hS ρ senv σFn hρ hL hEnv
      let L := t.evalLen ρ (fun U => (senv U).length)
      let SM := B ^ kM * S
      have hSM_pos : 1 ≤ SM := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      have h8 : 8 ≤ B ^ 3 := Nat.pow_le_pow_left hB 3
      have hfc_sz : (multiAC0CompileForm ρ senv cond).size ≤ SM :=
        Nat.le_trans hszc (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [kM]; omega)))
      have hget_ok : ∀ (o : List (AC02Formula n)) (d' k' : Nat), d' ≤ dM → k' ≤ kM →
          (∀ f ∈ o, f.hasNoXor = true ∧ f.depth ≤ D + d' ∧ f.size ≤ B ^ k' * S) →
          ∀ i, (o.getD i (.const false)).hasNoXor = true ∧ (o.getD i (.const false)).depth ≤ D + dM ∧
            (o.getD i (.const false)).size ≤ SM := fun o d' k' hdm hkm ho i => by
        by_cases hlt : i < o.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          have ⟨r1, r2, r3⟩ := ho _ (List.getElem_mem hlt)
          exact ⟨r1, by omega,
            Nat.le_trans r3 (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) hkm))⟩
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
          exact ⟨rfl, Nat.zero_le _, hSM_pos⟩
      dsimp only [multiAC0CompileSOWit, SOWit.lenTerm]
      refine ⟨by simp, by simp; exact numTerm_evalLen_le_pow_here t B hB ρ _ hρ hL,
        fun f hf => ?_, fun x hx => ?_⟩
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
        have g1 := hget_ok _ d₁ k₁ (by dsimp only [dM]; omega) (by dsimp only [kM]; omega) ho₁ i
        have g2 := hget_ok _ d₂ k₂ (by dsimp only [dM]; omega) (by dsimp only [kM]; omega) ho₂ i
        have hdm_c : (multiAC0CompileForm ρ senv cond).depth ≤ D + dM := by dsimp only [dM]; omega
        refine ⟨by rw [ac02Mux_hasNoXor, hnoc, g1.1, g2.1]; rfl,
          Nat.le_trans (ac02Mux_depth_le _ _ _) (by omega), ?_⟩
        rw [ac02Mux_size]
        calc 2 * (multiAC0CompileForm ρ senv cond).size + _ + _ + 4
              ≤ 8 * SM := by omega
          _ ≤ B ^ 3 * SM := Nat.mul_le_mul_right SM h8
          _ = B ^ (kM + 3) * S := by dsimp only [SM]; rw [← Nat.mul_assoc, Nat.pow_add, Nat.mul_comm (B ^ 3)]
      · dsimp only [SOWit.eval]
        rw [hEnv.evalTerm_eq hx ρ t]
        apply List.ext_getElem (by simp)
        intro i h1 h2
        have hilt : i < L := by simp at h1; exact h1
        let l2 := padToLen (if satSigmaB0 ρ (σFn x) cond then w₁.eval ρ (σFn x) else w₂.eval ρ (σFn x)) L
        have hR : l2[i]'h2 = OracleCircuit.lookup l2 i := by
          dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_getElem h2, Option.getD_some]
        change _ = l2[i]'h2
        rw [hR, padToLen_lookup _ hilt]
        simp only [List.getElem_map, List.getElem_range]
        have hget_ev : ∀ o : List (AC02Formula n),
            (o.getD i (.const false)).eval (wordAssignment x) =
              OracleCircuit.lookup (o.map (·.eval (wordAssignment x))) i := fun o => by
          by_cases hlt : i < o.length
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
            dsimp only [OracleCircuit.lookup]
            rw [List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
            dsimp only [AC02Formula.eval, OracleCircuit.lookup]
            rw [List.getElem?_eq_none (by simp; omega)]; rfl
        rw [ac02Mux_eval, hevc x hx, hget_ev, hget_ev, hev₁ x hx, hev₂ x hx]
        cases satSigmaB0 ρ (σFn x) cond <;> rfl
  | iteSat Y cand φ t w₁ w₂ ihC ih₁ ih₂ =>
      obtain ⟨dC, lC, kC, hC⟩ := ihC
      obtain ⟨dφ, kφ, hφ⟩ := multiAC0CompileForm_spec φ
      obtain ⟨d₁, _, k₁, h₁⟩ := ih₁
      obtain ⟨d₂, _, k₂, h₂⟩ := ih₂
      let eC := max 1 lC
      let dM := max (dC + dφ) (max d₁ d₂)
      let kM := max (eC * kφ + kC) (max k₁ k₂)
      refine ⟨dM + 2, t.polyExp, kM + 3, fun n B D S hB hS ρ senv σFn hρ hL hEnv => ?_⟩
      obtain ⟨_, hlC, hoC, hevC⟩ := hC n B D S hB hS ρ senv σFn hρ hL hEnv
      set oC := multiAC0CompileSOWit ρ senv cand
      let B' := B ^ eC
      have hB' : 2 ≤ B' := Nat.le_trans hB (Nat.le_self_pow (by omega) B)
      have hBB' : B ≤ B' := Nat.le_self_pow (by omega) B
      have hSC_pos : 1 ≤ B ^ kC * S := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      have hEnvC : AC0EnvOk n (D + dC) (B ^ kC * S) (updateEnv senv Y oC)
          (fun x => updateEnv (σFn x) Y (cand.eval ρ (σFn x))) := by
        refine ⟨fun U f hf => ?_, fun x hx U => ?_⟩
        · by_cases hUY : U = Y
          · subst hUY; rw [updateEnv_same] at hf; exact hoC f hf
          · rw [updateEnv_ne _ _ hUY] at hf
            have ⟨r1, r2, r3⟩ := hEnv.1 U f hf
            exact ⟨r1, by omega, Nat.le_trans r3 (Nat.le_mul_of_pos_left S (Nat.pow_pos (by omega)))⟩
        · by_cases hUY : U = Y
          · subst hUY; dsimp only; rw [updateEnv_same, updateEnv_same]; exact hevC x hx
          · dsimp only; rw [updateEnv_ne _ _ hUY, updateEnv_ne _ _ hUY]; exact hEnv.2 x hx U
      have hLC : ∀ U, (updateEnv senv Y oC U).length ≤ B' := fun U => by
        by_cases hUY : U = Y
        · subst hUY; rw [updateEnv_same]
          exact Nat.le_trans hlC (Nat.pow_le_pow_right (by omega) (Nat.le_max_right 1 lC))
        · rw [updateEnv_ne _ _ hUY]; exact Nat.le_trans (hL U) hBB'
      obtain ⟨hnoφ, hdφ, hszφ, hevφ⟩ := hφ n B' (D + dC) (B ^ kC * S) hB' hSC_pos ρ
        (updateEnv senv Y oC) _ (fun y => Nat.le_trans (hρ y) hBB') hLC hEnvC
      obtain ⟨_, _, ho₁, hev₁⟩ := h₁ n B D S hB hS ρ senv σFn hρ hL hEnv
      obtain ⟨_, _, ho₂, hev₂⟩ := h₂ n B D S hB hS ρ senv σFn hρ hL hEnv
      let L := t.evalLen ρ (fun U => (senv U).length)
      let SM := B ^ kM * S
      have hSM_pos : 1 ≤ SM := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      have h8 : 8 ≤ B ^ 3 := Nat.pow_le_pow_left hB 3
      have hφ_sz : (multiAC0CompileForm ρ (updateEnv senv Y oC) φ).size ≤ SM := by
        have hpow : B' ^ kφ * (B ^ kC * S) = B ^ (eC * kφ + kC) * S := by
          dsimp only [B']; rw [← Nat.mul_assoc, ← Nat.pow_mul, ← Nat.pow_add]
        rw [hpow] at hszφ
        exact Nat.le_trans hszφ (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [kM]; omega)))
      have hget_ok : ∀ (o : List (AC02Formula n)) (d' k' : Nat), d' ≤ dM → k' ≤ kM →
          (∀ f ∈ o, f.hasNoXor = true ∧ f.depth ≤ D + d' ∧ f.size ≤ B ^ k' * S) →
          ∀ i, (o.getD i (.const false)).hasNoXor = true ∧ (o.getD i (.const false)).depth ≤ D + dM ∧
            (o.getD i (.const false)).size ≤ SM := fun o d' k' hdm hkm ho i => by
        by_cases hlt : i < o.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          have ⟨r1, r2, r3⟩ := ho _ (List.getElem_mem hlt)
          exact ⟨r1, by omega,
            Nat.le_trans r3 (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) hkm))⟩
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
          exact ⟨rfl, Nat.zero_le _, hSM_pos⟩
      dsimp only [multiAC0CompileSOWit, SOWit.lenTerm]
      refine ⟨by simp, by simp; exact numTerm_evalLen_le_pow_here t B hB ρ _ hρ hL,
        fun f hf => ?_, fun x hx => ?_⟩
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
        have g1 := hget_ok _ d₁ k₁ (by dsimp only [dM]; omega) (by dsimp only [kM]; omega) ho₁ i
        have g2 := hget_ok _ d₂ k₂ (by dsimp only [dM]; omega) (by dsimp only [kM]; omega) ho₂ i
        have hdm_φ : (multiAC0CompileForm ρ (updateEnv senv Y oC) φ).depth ≤ D + dM := by
          dsimp only [dM]; omega
        have hdm_φ' : (multiAC0CompileForm ρ (updateEnv senv Y (multiAC0CompileSOWit ρ senv cand)) φ).depth ≤ D + dM :=
          hdm_φ
        have hsz_φ' : (multiAC0CompileForm ρ (updateEnv senv Y (multiAC0CompileSOWit ρ senv cand)) φ).size ≤ SM :=
          hφ_sz
        refine ⟨by rw [ac02Mux_hasNoXor, hnoφ, g1.1, g2.1]; rfl,
          Nat.le_trans (ac02Mux_depth_le _ _ _) (by omega), ?_⟩
        rw [ac02Mux_size]
        calc 2 * (multiAC0CompileForm ρ (updateEnv senv Y (multiAC0CompileSOWit ρ senv cand)) φ).size + _ + _ + 4
              ≤ 8 * SM := by omega
          _ ≤ B ^ 3 * SM := Nat.mul_le_mul_right SM h8
          _ = B ^ (kM + 3) * S := by dsimp only [SM]; rw [← Nat.mul_assoc, Nat.pow_add, Nat.mul_comm (B ^ 3)]
      · dsimp only [SOWit.eval]
        rw [hEnv.evalTerm_eq hx ρ t]
        apply List.ext_getElem (by simp)
        intro i h1 h2
        have hilt : i < L := by simp at h1; exact h1
        let l2 := padToLen (if satSigmaB0 ρ (updateEnv (σFn x) Y (cand.eval ρ (σFn x))) φ
            then w₁.eval ρ (σFn x) else w₂.eval ρ (σFn x)) L
        have hR : l2[i]'h2 = OracleCircuit.lookup l2 i := by
          dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_getElem h2, Option.getD_some]
        change _ = l2[i]'h2
        rw [hR, padToLen_lookup _ hilt]
        simp only [List.getElem_map, List.getElem_range]
        have hget_ev : ∀ o : List (AC02Formula n),
            (o.getD i (.const false)).eval (wordAssignment x) =
              OracleCircuit.lookup (o.map (·.eval (wordAssignment x))) i := fun o => by
          by_cases hlt : i < o.length
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
            dsimp only [OracleCircuit.lookup]
            rw [List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
            dsimp only [AC02Formula.eval, OracleCircuit.lookup]
            rw [List.getElem?_eq_none (by simp; omega)]; rfl
        rw [ac02Mux_eval, hevφ x hx, hget_ev, hget_ev, hev₁ x hx, hev₂ x hx]
        cases satSigmaB0 ρ (updateEnv (σFn x) Y (cand.eval ρ (σFn x))) φ <;> rfl
  | letStr Z t _ g body ihg ihb =>
      obtain ⟨dg, lg, kg, hg⟩ := ihg
      obtain ⟨db, _, kb, hb⟩ := ihb
      let eg := max 1 lg
      refine ⟨dg + db, t.polyExp, eg * kb + kg, fun n B D S hB hS ρ senv σFn hρ hL hEnv => ?_⟩
      obtain ⟨_, hlg, hog, hevg⟩ := hg n B D S hB hS ρ senv σFn hρ hL hEnv
      set og := multiAC0CompileSOWit ρ senv g
      let B' := B ^ eg
      have hB' : 2 ≤ B' := Nat.le_trans hB (Nat.le_self_pow (by omega) B)
      have hBB' : B ≤ B' := Nat.le_self_pow (by omega) B
      have hSg_pos : 1 ≤ B ^ kg * S := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      have hEnvg : AC0EnvOk n (D + dg) (B ^ kg * S) (updateEnv senv Z og)
          (fun x => updateEnv (σFn x) Z (g.eval ρ (σFn x))) := by
        refine ⟨fun U f hf => ?_, fun x hx U => ?_⟩
        · by_cases hUZ : U = Z
          · subst hUZ; rw [updateEnv_same] at hf; exact hog f hf
          · rw [updateEnv_ne _ _ hUZ] at hf
            have ⟨r1, r2, r3⟩ := hEnv.1 U f hf
            exact ⟨r1, by omega, Nat.le_trans r3 (Nat.le_mul_of_pos_left S (Nat.pow_pos (by omega)))⟩
        · by_cases hUZ : U = Z
          · subst hUZ; dsimp only; rw [updateEnv_same, updateEnv_same]; exact hevg x hx
          · dsimp only; rw [updateEnv_ne _ _ hUZ, updateEnv_ne _ _ hUZ]; exact hEnv.2 x hx U
      have hLg : ∀ U, (updateEnv senv Z og U).length ≤ B' := fun U => by
        by_cases hUZ : U = Z
        · subst hUZ; rw [updateEnv_same]
          exact Nat.le_trans hlg (Nat.pow_le_pow_right (by omega) (Nat.le_max_right 1 lg))
        · rw [updateEnv_ne _ _ hUZ]; exact Nat.le_trans (hL U) hBB'
      obtain ⟨_, _, hob, hevb⟩ := hb n B' (D + dg) (B ^ kg * S) hB' hSg_pos ρ
        (updateEnv senv Z og) _ (fun y => Nat.le_trans (hρ y) hBB') hLg hEnvg
      set ob := multiAC0CompileSOWit ρ (updateEnv senv Z og) body
      let L := t.evalLen ρ (fun U => (senv U).length)
      have hlen : (ob.take L ++ List.replicate (L - ob.length) (AC02Formula.const false)).length = L := by
        rw [List.length_append, List.length_take, List.length_replicate]; omega
      have hpow : B' ^ kb * (B ^ kg * S) = B ^ (eg * kb + kg) * S := by
        dsimp only [B']; rw [← Nat.mul_assoc, ← Nat.pow_mul, ← Nat.pow_add]
      dsimp only [multiAC0CompileSOWit, SOWit.lenTerm]
      refine ⟨hlen, by rw [hlen]; exact numTerm_evalLen_le_pow_here t B hB ρ _ hρ hL,
        fun f hf => ?_, fun x hx => ?_⟩
      · rcases List.mem_append.mp hf with h1 | h2
        · have ⟨r1, r2, r3⟩ := hob f (List.mem_of_mem_take h1)
          exact ⟨r1, by omega, by rwa [hpow] at r3⟩
        · obtain ⟨_, rfl⟩ := List.mem_replicate.mp h2
          exact ⟨rfl, Nat.zero_le _, Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)⟩
      · dsimp only [SOWit.eval, padToLen]
        rw [hEnv.evalTerm_eq hx ρ t, List.map_append, List.map_take, List.map_replicate, hevb x hx]
        have hblen : (body.eval ρ (updateEnv (σFn x) Z (g.eval ρ (σFn x)))).length = ob.length := by
          rw [← hevb x hx, List.length_map]
        rw [hblen]; rfl
  | numOnes hT _ _ _ => cases hT
  | bfv hT _ => cases hT
  | iterHead hT _ _ _ _ _ _ _ _ => cases hT
  | iterTail hT _ _ _ _ _ _ _ _ _ _ _ => cases hT

/-! ### 1.2: Multi-String `VTC⁰ → TC⁰` Compilation -/

/-- Constant-output `TC0Circuit` of `varCount = n`, depth `0`, `1` gate, weight `0`. -/
def tc0ConstCircuit (n : Nat) (b : Bool) : TC0Circuit :=
  { varCount := n, gates := [.const b], output := 0 }

private theorem tc0ConstCircuit_spec (n : Nat) (b : Bool) :
    (tc0ConstCircuit n b).WellFormed ∧
    (tc0ConstCircuit n b).varCount = n ∧
    (tc0ConstCircuit n b).depth ≤ 0 ∧
    (tc0ConstCircuit n b).gates.length ≤ 1 ∧
    (tc0ConstCircuit n b).maxAbsWeight ≤ 1 ∧
    ∀ x : Word, (tc0ConstCircuit n b).eval x = b := by
  refine ⟨⟨Nat.zero_lt_one, fun ⟨i, hi⟩ => by
      have hi0 : i = 0 := by simp [tc0ConstCircuit] at hi; omega
      subst hi0; rfl⟩,
    rfl, by simp [tc0ConstCircuit, TC0Circuit.depth, tc0Depths, tc0GateDepth],
    by simp [tc0ConstCircuit], by simp [tc0ConstCircuit, TC0Circuit.maxAbsWeight],
    fun _ => rfl⟩

/-- Negation wrapper over an `n`-input `TC0Circuit` via `composeTC0` and `ac02ToTC0`. -/
def tc0NegCircuit (n : Nat) (C : TC0Circuit) : TC0Circuit :=
  composeTC0 (ac02ToTC0 (n := n + 1) (.neg (.var ⟨n, by omega⟩))) n [C]

private theorem tc0NegCircuit_spec (n D S W : Nat) (C : TC0Circuit)
    (hwf : C.WellFormed) (hvc : C.varCount = n) (hdep : C.depth ≤ D)
    (hsz : C.gates.length ≤ S) (hwt : C.maxAbsWeight ≤ W) :
    let R := tc0NegCircuit n C
    R.WellFormed ∧ R.varCount = n ∧ R.depth ≤ D + 1 ∧ R.gates.length ≤ S + 2 ∧
    R.maxAbsWeight ≤ max W 1 ∧ ∀ x : Word, x.length = n → R.eval x = !(C.eval x) := by
  let φ : AC02Formula (n + 1) := .neg (.var ⟨n, by omega⟩)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ac02ToTC0_spec φ rfl
  have h3' : (ac02ToTC0 φ).depth ≤ 0 := h3
  have h4' : (ac02ToTC0 φ).gates.length ≤ 2 := h4
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := composeTC0_spec (ac02ToTC0 φ) n [C] D W S 0 1 2
    h1 h2 h3' h4' h5
    (fun c hc => by rw [List.mem_singleton.mp hc]; exact hwf)
    (fun c hc => by rw [List.mem_singleton.mp hc]; exact hvc)
    (fun c hc => by rw [List.mem_singleton.mp hc]; exact hdep)
    (fun c hc => by rw [List.mem_singleton.mp hc]; exact hsz)
    (fun c hc => by rw [List.mem_singleton.mp hc]; exact hwt)
  refine ⟨r1, r2, by dsimp only [tc0NegCircuit]; omega, by
      dsimp only [tc0NegCircuit]; simpa [φ] using r4, r5, fun x hx => ?_⟩
  dsimp only [tc0NegCircuit]
  rw [r6 x hx, h6]
  simp [φ, AC02Formula.eval, wordAssignment, OracleCircuit.lookup,
    List.getElem?_append_right (by omega : x.length ≤ n), hx]

private def tc0CombineCircuit (n : Nat) (isAnd : Bool) (cs : List TC0Circuit) : TC0Circuit :=
  let vars : List (AC02Formula (n + cs.length)) :=
    (List.finRange cs.length).map fun j => .var ⟨n + j.val, by omega⟩
  let φ : AC02Formula (n + cs.length) := if isAnd then .andList vars else .orList vars
  composeTC0 (ac02ToTC0 φ) n cs

private theorem tc0CombineCircuit_spec (n D S W : Nat) (isAnd : Bool) (cs : List TC0Circuit)
    (hwf : ∀ C ∈ cs, C.WellFormed) (hvc : ∀ C ∈ cs, C.varCount = n)
    (hdep : ∀ C ∈ cs, C.depth ≤ D) (hsz : ∀ C ∈ cs, C.gates.length ≤ S)
    (hwt : ∀ C ∈ cs, C.maxAbsWeight ≤ W) :
    let R := tc0CombineCircuit n isAnd cs
    R.WellFormed ∧ R.varCount = n ∧ R.depth ≤ D + 2 ∧
    R.gates.length ≤ cs.length * S + cs.length + 1 ∧ R.maxAbsWeight ≤ max W 1 ∧
    ∀ x : Word, x.length = n →
      R.eval x = if isAnd then cs.all (·.eval x) else cs.any (·.eval x) := by
  let vars : List (AC02Formula (n + cs.length)) :=
    (List.finRange cs.length).map fun j => .var ⟨n + j.val, by omega⟩
  let φ : AC02Formula (n + cs.length) := if isAnd then .andList vars else .orList vars
  have hnox_vars : AC02Formula.hasNoXor.allNoXor vars = true :=
    ac02_allNoXor_of_mem vars fun f hf => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; rfl
  have hnox : φ.hasNoXor = true := by
    dsimp only [φ]; cases isAnd <;> simpa [AC02Formula.hasNoXor] using hnox_vars
  have hdep_vars : AC02Formula.depth.maxDepth vars ≤ 0 :=
    ac02_maxDepth_le_of_mem vars fun f hf => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; exact le_rfl
  have hdep_φ : φ.depth ≤ 1 := by
    dsimp only [φ]; cases isAnd <;> simp only [ite_true, ite_false, Bool.false_eq_true, AC02Formula.depth] <;> omega
  have hsz_vars : AC02Formula.size.sumSize vars ≤ cs.length := by
    have h1 := ac02_sumSize_le_of_mem (S := 1) vars fun f hf => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; exact le_rfl
    have hlen : vars.length = cs.length := by simp [vars]
    rw [hlen, Nat.mul_one] at h1; exact h1
  have hsz_φ : φ.size ≤ cs.length + 1 := by
    dsimp only [φ]; cases isAnd <;> simp only [ite_true, ite_false, Bool.false_eq_true, AC02Formula.size] <;> omega
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ac02ToTC0_spec φ hnox
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := composeTC0_spec (ac02ToTC0 φ) n cs D W S 1 1 (cs.length + 1)
    h1 h2 (Nat.le_trans h3 hdep_φ) (Nat.le_trans h4 hsz_φ) h5 hwf hvc hdep hsz hwt
  refine ⟨r1, r2, by dsimp only [tc0CombineCircuit]; omega, by dsimp only [tc0CombineCircuit]; omega,
    r5, fun x hx => ?_⟩
  dsimp only [tc0CombineCircuit]
  rw [r6 x hx, h6]
  have hpt : ∀ j : Fin cs.length,
      (AC02Formula.var (n := n + cs.length) ⟨n + j.val, by omega⟩).eval
        (wordAssignment (x ++ cs.map (·.eval x))) = (cs[j.val]).eval x := fun j => by
    dsimp only [AC02Formula.eval, wordAssignment, OracleCircuit.lookup]
    rw [List.getElem?_append_right (by omega), hx, Nat.add_sub_cancel_left,
      List.getElem?_map, List.getElem?_eq_getElem j.isLt, Option.map_some, Option.getD_some]
  cases isAnd
  · simp only [φ, Bool.false_eq_true, ↓reduceIte, AC02Formula.eval, ac02_evalOr_eq_any, vars, List.any_map]
    refine Bool.eq_iff_iff.mpr ?_
    simp only [List.any_eq_true, List.mem_finRange, true_and, Function.comp_apply]
    constructor
    · rintro ⟨j, hj⟩; rw [hpt j] at hj; exact ⟨cs[j.val], List.getElem_mem j.isLt, hj⟩
    · rintro ⟨c, hc, hce⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      exact ⟨⟨i, hi⟩, by rw [hpt ⟨i, hi⟩]; exact hce⟩
  · simp only [φ, ↓reduceIte, AC02Formula.eval, ac02_evalAnd_eq_all, vars, List.all_map]
    refine Bool.eq_iff_iff.mpr ?_
    simp only [List.all_eq_true, List.mem_finRange, true_imp_iff, Function.comp_apply]
    constructor
    · intro hall c hc
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      have := hall ⟨i, hi⟩; rwa [hpt ⟨i, hi⟩] at this
    · intro hall j; rw [hpt j]; exact hall _ (List.getElem_mem j.isLt)

/-- Depth-3 unit-weight outer `TC0Circuit` of `varCount = n + m` evaluating bit `k` of the
Hamming weight of wires `n .. n + m - 1`. -/
def tc0NumOnesBitOuter (n m k : Nat) : TC0Circuit :=
  let gsIn := (List.range m).map fun j => TC0GateOp.input (n + j)
  let gsGe := (List.range (m + 1)).map fun c =>
    TC0GateOp.ltf (List.range m) (List.replicate m 1) (Int.ofNat c)
  let gsLe := (List.range (m + 1)).map fun c =>
    TC0GateOp.ltf (List.range m) (List.replicate m (-1)) (-(Int.ofNat c))
  let gsEq := (List.range (m + 1)).map fun c =>
    TC0GateOp.ltf [m + c, 2 * m + 1 + c] [1, 1] 2
  let ones := ((List.range (m + 1)).filter fun c => c.testBit k).map fun c => 3 * m + 2 + c
  let gOr := TC0GateOp.ltf ones (List.replicate ones.length 1) 1
  { varCount := n + m
    gates := gsIn ++ gsGe ++ gsLe ++ gsEq ++ [gOr]
    output := 4 * m + 3 }

private theorem ltfWireSum_ones_here (prev : Word) :
    ∀ ws : List Nat,
      ltfWireSum prev ws (List.replicate ws.length (1 : Int)) =
        Int.ofNat (ws.filter (OracleCircuit.lookup prev)).length := by
  intro ws
  dsimp only [ltfWireSum, intSum]
  suffices h : ∀ (l : List Nat) (init : Int),
      (l.zip (List.replicate l.length (1 : Int))).foldl
          (fun acc a => acc + if OracleCircuit.lookup prev a.1 = true then a.2 else 0) init =
        init + Int.ofNat (l.filter (OracleCircuit.lookup prev)).length from by
    simpa using h ws 0
  intro l; induction l with
  | nil => intro init; simp
  | cons o l ih =>
      intro init
      simp only [List.length_cons, List.replicate_succ, List.zip_cons_cons, List.foldl_cons, List.filter_cons]
      rw [ih]; cases OracleCircuit.lookup prev o <;> [simp; (simp; omega)]

private theorem ltfWireSum_negOnes_here (prev : Word) :
    ∀ ws : List Nat,
      ltfWireSum prev ws (List.replicate ws.length (-1 : Int)) =
        -(Int.ofNat (ws.filter (OracleCircuit.lookup prev)).length) := by
  intro ws
  dsimp only [ltfWireSum, intSum]
  suffices h : ∀ (l : List Nat) (init : Int),
      (l.zip (List.replicate l.length (-1 : Int))).foldl
          (fun acc a => acc + if OracleCircuit.lookup prev a.1 = true then a.2 else 0) init =
        init - Int.ofNat (l.filter (OracleCircuit.lookup prev)).length from by
    simpa using h ws 0
  intro l; induction l with
  | nil => intro init; simp
  | cons o l ih =>
      intro init
      simp only [List.length_cons, List.replicate_succ, List.zip_cons_cons, List.foldl_cons, List.filter_cons]
      rw [ih]; cases OracleCircuit.lookup prev o <;> [simp; (simp; omega)]

private theorem countOnesPrefix_eq_filter_range (y : Word) :
    ∀ m : Nat, m ≤ y.length →
      countOnesPrefix y m = ((List.range m).filter (OracleCircuit.lookup y)).length
  | 0, _ => rfl
  | m + 1, hm => by
      rw [List.range_succ, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
      dsimp only [countOnesPrefix]
      rw [countOnesPrefix_eq_filter_range y m (by omega)]
      cases OracleCircuit.lookup y m <;> simp

private theorem tc0Depths_append_ext (gs₁ gs₂ : List TC0GateOp) :
    ∃ sfx, tc0Depths (gs₁ ++ gs₂) = tc0Depths gs₁ ++ sfx := by
  dsimp only [tc0Depths]; rw [List.foldl_append]
  suffices h : ∀ (l : List TC0GateOp) (ds : List Nat),
      ∃ sfx, l.foldl (fun acc g => acc ++ [tc0GateDepth acc g]) ds = ds ++ sfx from h gs₂ _
  intro l; induction l with
  | nil => intro ds; exact ⟨[], by simp⟩
  | cons g l ih =>
      intro ds; rw [List.foldl_cons]
      obtain ⟨sfx, hsfx⟩ := ih (ds ++ [tc0GateDepth ds g])
      exact ⟨tc0GateDepth ds g :: sfx, by simpa [List.append_assoc] using hsfx⟩

private theorem tc0Depths_length_here (gs : List TC0GateOp) : (tc0Depths gs).length = gs.length := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
      dsimp only [tc0Depths] at ih ⊢
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
        List.length_append, List.length_singleton, List.length_singleton, ih]

private theorem tc0Depths_append_bound (gs extra : List TC0GateOp) (D : Nat)
    (hgs : ∀ d ∈ tc0Depths gs, d ≤ D)
    (hextra : ∀ (g : TC0GateOp) (sfx : List Nat), g ∈ extra →
      (∀ d ∈ sfx, d ≤ D) → tc0GateDepth (tc0Depths gs ++ sfx) g ≤ D) :
    ∀ d ∈ tc0Depths (gs ++ extra), d ≤ D := by
  have hfold_eq : tc0Depths (gs ++ extra) =
      extra.foldl (fun acc g => acc ++ [tc0GateDepth acc g]) (tc0Depths gs) := by
    dsimp only [tc0Depths]; rw [List.foldl_append]
  rw [hfold_eq]
  suffices h : ∀ (l : List TC0GateOp) (sfx : List Nat),
      (∀ d ∈ sfx, d ≤ D) →
      (∀ g ∈ l, ∀ sfx', (∀ d ∈ sfx', d ≤ D) → tc0GateDepth (tc0Depths gs ++ sfx') g ≤ D) →
      ∀ d ∈ l.foldl (fun acc g => acc ++ [tc0GateDepth acc g]) (tc0Depths gs ++ sfx), d ≤ D by
    simpa only [List.append_nil] using
      h extra [] (fun _ h => by cases h) fun g hg sfx' hs => hextra g sfx' hg hs
  intro l; induction l with
  | nil =>
      intro sfx hsfx _ d hd
      rcases List.mem_append.mp hd with h1 | h2; exact hgs d h1; exact hsfx d h2
  | cons g l ih =>
      intro sfx hsfx hl d hd
      rw [List.foldl_cons] at hd
      have hdg := hl g List.mem_cons_self sfx hsfx
      rw [List.append_assoc] at hd
      refine ih (sfx ++ [tc0GateDepth (tc0Depths gs ++ sfx) g]) ?_
        (fun g' hg' => hl g' (List.mem_cons_of_mem _ hg')) d hd
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact hsfx x h1
      · rw [List.mem_singleton.mp h2]; exact hdg

private theorem tc0GateDepth_ltf_le_of_all (ds : List Nat) (srcs : List Nat) (ws : List Int)
    (th : Int) (D : Nat) (h : ∀ s ∈ srcs, ds.getD s 0 ≤ D) :
    tc0GateDepth ds (.ltf srcs ws th) ≤ D + 1 := by
  dsimp only [tc0GateDepth]
  suffices hf : ∀ (l : List Nat) (init : Nat), init ≤ D → (∀ s ∈ l, ds.getD s 0 ≤ D) →
      l.foldl (fun acc s => max acc (ds.getD s 0)) init ≤ D from by
    have := hf srcs 0 (Nat.zero_le D) h; omega
  intro l; induction l with
  | nil => intro init hi _; exact hi
  | cons a l ih =>
      intro init hi hl
      rw [List.foldl_cons]
      exact ih _ (Nat.max_le.mpr ⟨hi, hl a List.mem_cons_self⟩)
        fun b hb => hl b (List.mem_cons_of_mem _ hb)

private theorem tc0Depths_getD_le_of_mem (ds : List Nat) (D : Nat) (h : ∀ d ∈ ds, d ≤ D) (s : Nat) :
    ds.getD s 0 ≤ D := by
  rw [List.getD_eq_getElem?_getD]
  cases hget : ds[s]? with
  | none => exact Nat.zero_le D
  | some v => exact h v (List.mem_of_getElem? hget)

private theorem tc0EvalGates_map_const_step (z : Word) (base : Word) (gs : List TC0GateOp)
    (f : TC0GateOp → Bool)
    (hf : ∀ (g : TC0GateOp) (acc : Word), g ∈ gs → (∃ sfx, acc = base ++ sfx) →
      g.eval z acc = f g) :
    tc0EvalGates z gs base = base ++ gs.map f := by
  suffices h : ∀ (l : List TC0GateOp) (sfx : Word),
      (∀ g ∈ l, ∀ acc, (∃ t, acc = base ++ t) → g.eval z acc = f g) →
      tc0EvalGates z l (base ++ sfx) = base ++ (sfx ++ l.map f) by
    simpa using h gs [] fun g hg acc hacc => hf g acc hg hacc
  intro l; induction l with
  | nil => intro sfx _; simp [tc0EvalGates]
  | cons g l ih =>
      intro sfx hl
      dsimp only [tc0EvalGates]
      rw [List.foldl_cons]
      have hge := hl g List.mem_cons_self (base ++ sfx) ⟨sfx, rfl⟩
      rw [hge, List.append_assoc]
      have := ih (sfx ++ [f g]) fun g' hg' => hl g' (List.mem_cons_of_mem _ hg')
      change tc0EvalGates z l (base ++ (sfx ++ [f g])) = _
      simpa [List.append_assoc] using this

private theorem foldl_max_le_of_all_here (D : Nat) :
    ∀ (l : List Nat) (init : Nat), init ≤ D → (∀ d ∈ l, d ≤ D) → l.foldl max init ≤ D
  | [], init, hi, _ => hi
  | a :: l, init, hi, hl => by
      rw [List.foldl_cons]
      exact foldl_max_le_of_all_here D l (max init a) (Nat.max_le.mpr ⟨hi, hl a List.mem_cons_self⟩)
        fun b hb => hl b (List.mem_cons_of_mem _ hb)

private theorem tc0MaxAbsWeight_le_one_of_all (n o : Nat) (gs : List TC0GateOp)
    (h : ∀ g ∈ gs, match g with | .ltf _ ws _ => ∀ w ∈ ws, w.natAbs ≤ 1 | _ => True) :
    (TC0Circuit.mk n gs o).maxAbsWeight ≤ 1 := by
  dsimp only [TC0Circuit.maxAbsWeight]
  have hfw : ∀ (ws : List Int) (init : Nat), init ≤ 1 → (∀ w ∈ ws, w.natAbs ≤ 1) →
      ws.foldl (fun m w => max m w.natAbs) init ≤ 1 := by
    intro ws; induction ws with
    | nil => intro init hi _; exact hi
    | cons a ws ih =>
        intro init hi hl; rw [List.foldl_cons]
        exact ih _ (Nat.max_le.mpr ⟨hi, hl a List.mem_cons_self⟩)
          fun b hb => hl b (List.mem_cons_of_mem _ hb)
  suffices hfg : ∀ (l : List TC0GateOp) (init : Nat), init ≤ 1 →
      (∀ g ∈ l, match g with | .ltf _ ws _ => ∀ w ∈ ws, w.natAbs ≤ 1 | _ => True) →
      l.foldl (fun acc g => match g with
        | .ltf _ ws _ => max acc (ws.foldl (fun m w => max m w.natAbs) 0)
        | _ => acc) init ≤ 1 from hfg gs 0 (Nat.zero_le 1) h
  intro l; induction l with
  | nil => intro init hi _; exact hi
  | cons g l ih =>
      intro init hi hl; rw [List.foldl_cons]
      refine ih _ ?_ fun g' hg' => hl g' (List.mem_cons_of_mem _ hg')
      cases g with
      | const _ | input _ | neg _ | maj _ => exact hi
      | ltf _ ws _ => exact Nat.max_le.mpr ⟨hi, hfw ws 0 (Nat.zero_le 1) (hl _ List.mem_cons_self)⟩

/-- Exact specification of `tc0NumOnesBitOuter`: well-formed, depth `≤ 3`, `4 * m + 4` gates,
unit weight (`maxAbsWeight ≤ 1`), and exact Hamming-weight bit evaluation on `x ++ y`. -/
theorem tc0NumOnesBitOuter_spec (n m k : Nat) :
    let C := tc0NumOnesBitOuter n m k
    C.WellFormed ∧ C.varCount = n + m ∧ C.depth ≤ 3 ∧ C.gates.length ≤ 4 * m + 4 ∧
    C.maxAbsWeight ≤ 1 ∧
    ∀ (x y : Word), x.length = n → y.length = m →
      C.eval (x ++ y) = (countOnesPrefix y m).testBit k := by
  let gsIn := (List.range m).map fun j => TC0GateOp.input (n + j)
  let gsGe := (List.range (m + 1)).map fun c =>
    TC0GateOp.ltf (List.range m) (List.replicate m 1) (Int.ofNat c)
  let gsLe := (List.range (m + 1)).map fun c =>
    TC0GateOp.ltf (List.range m) (List.replicate m (-1)) (-(Int.ofNat c))
  let gsEq := (List.range (m + 1)).map fun c =>
    TC0GateOp.ltf [m + c, 2 * m + 1 + c] [1, 1] 2
  let ones := ((List.range (m + 1)).filter fun c => c.testBit k).map fun c => 3 * m + 2 + c
  let gOr := TC0GateOp.ltf ones (List.replicate ones.length 1) 1
  have hlenIn : gsIn.length = m := by simp [gsIn]
  have hlenGe : gsGe.length = m + 1 := by simp [gsGe]
  have hlenLe : gsLe.length = m + 1 := by simp [gsLe]
  have hlenEq : gsEq.length = m + 1 := by simp [gsEq]
  let allGs := gsIn ++ gsGe ++ gsLe ++ gsEq ++ [gOr]
  have hlenAll : allGs.length = 4 * m + 4 := by
    simp only [allGs, List.length_append, List.length_singleton, hlenIn, hlenGe, hlenLe, hlenEq]; omega
  refine ⟨?_, rfl, ?_, by change allGs.length ≤ 4 * m + 4; omega, ?_, fun x y hx hy => ?_⟩
  · refine ⟨by change 4 * m + 3 < allGs.length; omega, fun ⟨i, hi⟩ => ?_⟩
    have hi' : i < allGs.length := hi
    change (allGs[i]'hi').valid (n + m) i = true
    dsimp only [allGs]
    rcases Nat.lt_or_ge i m with h1 | h1
    · have ha : i < (gsIn ++ gsGe ++ gsLe ++ gsEq).length := by simp [hlenIn, hlenGe, hlenLe, hlenEq]; omega
      rw [List.getElem_append_left ha, List.getElem_append_left (by simp [hlenIn, hlenGe, hlenLe]; omega),
        List.getElem_append_left (by simp [hlenIn, hlenGe]; omega), List.getElem_append_left (by omega)]
      simp [gsIn, TC0GateOp.valid]; omega
    · rcases Nat.lt_or_ge i (2 * m + 1) with h2 | h2
      · rw [List.getElem_append_left (by simp [hlenIn, hlenGe, hlenLe, hlenEq]; omega),
          List.getElem_append_left (by simp [hlenIn, hlenGe, hlenLe]; omega),
          List.getElem_append_left (by simp [hlenIn, hlenGe]; omega),
          List.getElem_append_right (by omega)]
        simp only [hlenIn, gsGe, List.getElem_map, List.getElem_range, TC0GateOp.valid,
          List.length_range, List.length_replicate, Bool.and_eq_true, List.all_eq_true,
          List.mem_range, decide_eq_true_eq]
        exact ⟨trivial, fun s hs => by omega⟩
      · rcases Nat.lt_or_ge i (3 * m + 2) with h3 | h3
        · rw [List.getElem_append_left (by simp [hlenIn, hlenGe, hlenLe, hlenEq]; omega),
            List.getElem_append_left (by simp [hlenIn, hlenGe, hlenLe]; omega),
            List.getElem_append_right (by simp [hlenIn, hlenGe]; omega)]
          simp only [List.length_append, hlenIn, hlenGe, gsLe, List.getElem_map, List.getElem_range,
            TC0GateOp.valid, List.length_range, List.length_replicate, Bool.and_eq_true,
            List.all_eq_true, List.mem_range, decide_eq_true_eq]
          exact ⟨trivial, fun s hs => by omega⟩
        · rcases Nat.lt_or_ge i (4 * m + 3) with h4 | h4
          · rw [List.getElem_append_left (by simp [hlenIn, hlenGe, hlenLe, hlenEq]; omega),
              List.getElem_append_right (by simp [hlenIn, hlenGe, hlenLe]; omega)]
            simp only [List.length_append, hlenIn, hlenGe, hlenLe, gsEq, List.getElem_map,
              List.getElem_range, TC0GateOp.valid, List.length_cons, List.length_nil,
              Bool.and_eq_true, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false,
              decide_eq_true_eq]
            exact ⟨trivial, fun s hs => by rcases hs with rfl | rfl <;> omega⟩
          · have hi_eq : i = 4 * m + 3 := by omega
            rw [List.getElem_append_right (by simp [hlenIn, hlenGe, hlenLe, hlenEq]; omega),
              List.getElem_singleton]
            simp only [gOr, TC0GateOp.valid, List.length_replicate, Bool.and_eq_true,
              List.all_eq_true, decide_eq_true_eq]
            refine ⟨trivial, fun s hs => ?_⟩
            obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
            have hcm : c < m + 1 := List.mem_range.mp (List.mem_filter.mp hc).1
            omega
  · dsimp only [tc0NumOnesBitOuter, TC0Circuit.depth]
    have hd0 : ∀ d ∈ tc0Depths gsIn, d ≤ 0 := by
      have := tc0Depths_append_bound [] gsIn 0 (fun _ h => by cases h)
        fun g _ hg _ => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; exact le_rfl
      simpa using this
    have hd1 : ∀ d ∈ tc0Depths (gsIn ++ (gsGe ++ gsLe)), d ≤ 1 := by
      refine tc0Depths_append_bound gsIn (gsGe ++ gsLe) 1
        (fun d hd => Nat.le_trans (hd0 d hd) (Nat.zero_le 1)) fun g sfx hg _ => ?_
      have hsrc0 : ∀ s ∈ List.range m, (tc0Depths gsIn ++ sfx).getD s 0 ≤ 0 := fun s hs => by
        have hsm : s < (tc0Depths gsIn).length := by rw [tc0Depths_length_here, hlenIn]; exact List.mem_range.mp hs
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hsm, ← List.getD_eq_getElem?_getD]
        exact tc0Depths_getD_le_of_mem _ 0 hd0 s
      rcases List.mem_append.mp hg with h1 | h2
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; exact tc0GateDepth_ltf_le_of_all _ _ _ _ 0 hsrc0
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; exact tc0GateDepth_ltf_le_of_all _ _ _ _ 0 hsrc0
    have hd1' : ∀ d ∈ tc0Depths (gsIn ++ gsGe ++ gsLe), d ≤ 1 := by
      simpa [List.append_assoc] using hd1
    have hd2 : ∀ d ∈ tc0Depths ((gsIn ++ gsGe ++ gsLe) ++ gsEq), d ≤ 2 := by
      refine tc0Depths_append_bound (gsIn ++ gsGe ++ gsLe) gsEq 2
        (fun d hd => Nat.le_trans (hd1' d hd) (by omega)) fun g sfx hg _ => ?_
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
      have hcm : c < m + 1 := List.mem_range.mp hc
      refine tc0GateDepth_ltf_le_of_all _ _ _ _ 1 fun s hs => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      have hslt : s < (tc0Depths (gsIn ++ gsGe ++ gsLe)).length := by
        rw [tc0Depths_length_here, List.length_append, List.length_append, hlenIn, hlenGe, hlenLe]
        rcases hs with rfl | rfl <;> omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hslt, ← List.getD_eq_getElem?_getD]
      exact tc0Depths_getD_le_of_mem _ 1 hd1' s
    have hd3 : ∀ d ∈ tc0Depths ((gsIn ++ gsGe ++ gsLe ++ gsEq) ++ [gOr]), d ≤ 3 := by
      refine tc0Depths_append_bound (gsIn ++ gsGe ++ gsLe ++ gsEq) [gOr] 3
        (fun d hd => Nat.le_trans (hd2 d hd) (by omega)) fun g sfx hg _ => ?_
      rw [List.mem_singleton.mp hg]
      refine tc0GateDepth_ltf_le_of_all _ _ _ _ 2 fun s hs => ?_
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
      have hcm : c < m + 1 := List.mem_range.mp (List.mem_filter.mp hc).1
      have hslt : 3 * m + 2 + c < (tc0Depths (gsIn ++ gsGe ++ gsLe ++ gsEq)).length := by
        rw [tc0Depths_length_here, List.length_append, List.length_append, List.length_append,
          hlenIn, hlenGe, hlenLe, hlenEq]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hslt, ← List.getD_eq_getElem?_getD]
      exact tc0Depths_getD_le_of_mem _ 2 hd2 _
    exact foldl_max_le_of_all_here 3 _ 0 (Nat.zero_le 3) hd3
  · dsimp only [tc0NumOnesBitOuter]
    refine tc0MaxAbsWeight_le_one_of_all _ _ _ fun g hg => ?_
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with (((h1 | h2) | h3) | h4) | rfl
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; trivial
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2
      intro w hw; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hw; decide
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h3
      intro w hw; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hw; decide
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h4
      intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> decide
    · intro w hw; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hw; decide
  · dsimp only [tc0NumOnesBitOuter, TC0Circuit.eval]
    set z := x ++ y
    set cnt := countOnesPrefix y m
    have hcnt_eq : ((List.range m).filter (OracleCircuit.lookup y)).length = cnt :=
      (countOnesPrefix_eq_filter_range y m (le_of_eq hy.symm)).symm
    have hcnt_le : cnt ≤ m := by
      rw [← hcnt_eq]
      exact Nat.le_trans (List.length_filter_le _ _) (by simp)
    have hevIn : tc0EvalGates z gsIn [] = y := by
      have h := tc0EvalGates_map_const_step z [] gsIn
        (fun g => match g with | .input idx => OracleCircuit.lookup z idx | _ => false)
        fun g acc hg _ => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg; rfl
      rw [h, List.nil_append]
      apply List.ext_getElem (by simp [gsIn, hy])
      intro j hj1 hj2
      simp only [gsIn, List.map_map, List.getElem_map, List.getElem_range, Function.comp_apply]
      dsimp only [OracleCircuit.lookup, z]
      rw [List.getElem?_append_right (by omega), hx, Nat.add_sub_cancel_left,
        List.getElem?_eq_getElem hj2, Option.getD_some]
    let vGe : Word := (List.range (m + 1)).map fun c => decide (Int.ofNat c ≤ Int.ofNat cnt)
    let vLe : Word := (List.range (m + 1)).map fun c => decide (-(Int.ofNat c) ≤ -(Int.ofNat cnt))
    let vEq : Word := (List.range (m + 1)).map fun c => decide (cnt = c)
    have hlookup_pref : ∀ (base sfx : Word) (u : Nat), u < base.length →
        OracleCircuit.lookup (base ++ sfx) u = OracleCircuit.lookup base u := fun base sfx u hu => by
      dsimp only [OracleCircuit.lookup]; rw [List.getElem?_append_left hu]
    have hevGe : tc0EvalGates z gsGe y = y ++ vGe := by
      have h := tc0EvalGates_map_const_step z y gsGe
        (fun g => match g with | .ltf _ _ th => decide (th ≤ Int.ofNat cnt) | _ => false)
        fun g acc hg ⟨sfx, hsfx⟩ => by
          obtain ⟨c, _, rfl⟩ := List.mem_map.mp hg
          dsimp only [TC0GateOp.eval]
          have hltf := ltfWireSum_ones_here acc (List.range m)
          simp only [List.length_range] at hltf
          rw [hltf, hsfx]
          have hf : (List.range m).filter (OracleCircuit.lookup (y ++ sfx)) =
              (List.range m).filter (OracleCircuit.lookup y) :=
            List.filter_congr fun u hu => hlookup_pref y sfx u (by rw [hy]; exact List.mem_range.mp hu)
          rw [hf, hcnt_eq]
      rw [h]; congr 1
      dsimp only [gsGe, vGe]; rw [List.map_map]; rfl
    have hevLe : tc0EvalGates z gsLe (y ++ vGe) = (y ++ vGe) ++ vLe := by
      have h := tc0EvalGates_map_const_step z (y ++ vGe) gsLe
        (fun g => match g with | .ltf _ _ th => decide (th ≤ -(Int.ofNat cnt)) | _ => false)
        fun g acc hg ⟨sfx, hsfx⟩ => by
          obtain ⟨c, _, rfl⟩ := List.mem_map.mp hg
          dsimp only [TC0GateOp.eval]
          have hltf := ltfWireSum_negOnes_here acc (List.range m)
          simp only [List.length_range] at hltf
          rw [hltf, hsfx, List.append_assoc]
          have hf : (List.range m).filter (OracleCircuit.lookup (y ++ (vGe ++ sfx))) =
              (List.range m).filter (OracleCircuit.lookup y) :=
            List.filter_congr fun u hu => hlookup_pref y _ u (by rw [hy]; exact List.mem_range.mp hu)
          rw [hf, hcnt_eq]
      rw [h]; congr 1
      dsimp only [gsLe, vLe]; rw [List.map_map]; rfl
    have hevEq : tc0EvalGates z gsEq (y ++ vGe ++ vLe) = (y ++ vGe ++ vLe) ++ vEq := by
      have h := tc0EvalGates_map_const_step z (y ++ vGe ++ vLe) gsEq
        (fun g => match g with | .ltf (w₁ :: _) _ _ => decide (cnt = w₁ - m) | _ => false)
        fun g acc hg ⟨sfx, hsfx⟩ => by
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
          have hcm : c < m + 1 := List.mem_range.mp hc
          dsimp only [TC0GateOp.eval, ltfWireSum, intSum]
          simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil, hsfx]
          have hlk1 : OracleCircuit.lookup ((y ++ vGe ++ vLe) ++ sfx) (m + c) =
              decide (Int.ofNat c ≤ Int.ofNat cnt) := by
            rw [hlookup_pref _ _ _ (by simp [hy, vGe, vLe]; omega)]
            dsimp only [OracleCircuit.lookup]
            rw [List.getElem?_append_left (by simp [hy, vGe]; omega),
              List.getElem?_append_right (by omega), hy, Nat.add_sub_cancel_left]
            simp [vGe, List.getElem?_map, List.getElem?_range hcm]
          have hlk2 : OracleCircuit.lookup ((y ++ vGe ++ vLe) ++ sfx) (2 * m + 1 + c) =
              decide (-(Int.ofNat c) ≤ -(Int.ofNat cnt)) := by
            rw [hlookup_pref _ _ _ (by simp [hy, vGe, vLe]; omega)]
            dsimp only [OracleCircuit.lookup]
            rw [List.getElem?_append_right (by simp [hy, vGe]; omega), List.length_append, hy,
              show vGe.length = m + 1 by simp [vGe], show 2 * m + 1 + c - (m + (m + 1)) = c by omega]
            simp [vLe, List.getElem?_map, List.getElem?_range hcm]
          rw [hlk1, hlk2, Nat.add_sub_cancel_left]
          by_cases heqc : cnt = c
          · subst heqc; simp
          · simp only [decide_eq_false heqc]
            by_cases hltc : cnt < c
            · have hnot : ¬ (Int.ofNat c ≤ Int.ofNat cnt) := fun h => by
                have := Int.ofNat_le.mp h; omega
              rw [decide_eq_false hnot]
              cases decide (-(Int.ofNat c) ≤ -(Int.ofNat cnt)) <;> decide
            · have hnot : ¬ (-(Int.ofNat c) ≤ -(Int.ofNat cnt)) := fun h => by
                have := Int.ofNat_le.mp (Int.neg_le_neg_iff.mp h); omega
              rw [decide_eq_false hnot]
              cases decide (Int.ofNat c ≤ Int.ofNat cnt) <;> decide
      rw [h]; congr 1
      dsimp only [gsEq, vEq]; rw [List.map_map]
      apply List.map_congr_left; intro c _
      simp only [Function.comp_apply, Nat.add_sub_cancel_left]
    have hall_ev : tc0EvalGates z (gsIn ++ gsGe ++ gsLe ++ gsEq ++ [gOr]) [] =
        (y ++ vGe ++ vLe ++ vEq) ++ [gOr.eval z (y ++ vGe ++ vLe ++ vEq)] := by
      dsimp only [tc0EvalGates]
      rw [List.foldl_append, List.foldl_append, List.foldl_append, List.foldl_append]
      change tc0EvalGates z [gOr] (tc0EvalGates z gsEq (tc0EvalGates z gsLe
        (tc0EvalGates z gsGe (tc0EvalGates z gsIn [])))) = _
      rw [hevIn, hevGe, hevLe, hevEq]; rfl
    rw [hall_ev]
    have hpre_len : (y ++ vGe ++ vLe ++ vEq).length = 4 * m + 3 := by
      simp [hy, vGe, vLe, vEq]; omega
    dsimp only [OracleCircuit.lookup]
    rw [List.getElem?_append_right (by omega), hpre_len, Nat.sub_self, List.getElem?_cons_zero,
      Option.getD_some]
    dsimp only [gOr, TC0GateOp.eval]
    rw [ltfWireSum_ones_here]
    have hones_lk : ∀ c < m + 1,
        OracleCircuit.lookup (y ++ vGe ++ vLe ++ vEq) (3 * m + 2 + c) = decide (cnt = c) := fun c hc => by
      dsimp only [OracleCircuit.lookup]
      rw [List.getElem?_append_right (by simp [hy, vGe, vLe]; omega), List.length_append,
        List.length_append, hy, show vGe.length = m + 1 by simp [vGe],
        show vLe.length = m + 1 by simp [vLe],
        show 3 * m + 2 + c - (m + (m + 1) + (m + 1)) = c by omega]
      simp [vEq, List.getElem?_map, List.getElem?_range hc]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    constructor
    · intro hge
      have hpos : 0 < (ones.filter (OracleCircuit.lookup (y ++ vGe ++ vLe ++ vEq))).length := by
        have h1 : 1 ≤ (ones.filter (OracleCircuit.lookup (y ++ vGe ++ vLe ++ vEq))).length :=
          Int.ofNat_le.mp hge
        omega
      have hne : ones.filter (OracleCircuit.lookup (y ++ vGe ++ vLe ++ vEq)) ≠ [] :=
        fun h => by rw [h] at hpos; simp at hpos
      obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨hw1, hw2⟩ := List.mem_filter.mp hw
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hw1
      obtain ⟨hcr, hcb⟩ := List.mem_filter.mp hc
      rw [hones_lk c (List.mem_range.mp hcr)] at hw2
      rw [of_decide_eq_true hw2]; exact hcb
    · intro hbit
      have hmem : 3 * m + 2 + cnt ∈ ones.filter (OracleCircuit.lookup (y ++ vGe ++ vLe ++ vEq)) := by
        refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨cnt, List.mem_filter.mpr
          ⟨List.mem_range.mpr (by omega), hbit⟩, rfl⟩, ?_⟩
        rw [hones_lk cnt (by omega)]; exact decide_eq_true rfl
      have hpos : 1 ≤ (ones.filter (OracleCircuit.lookup (y ++ vGe ++ vLe ++ vEq))).length :=
        Nat.succ_le_of_lt (List.length_pos_of_mem hmem)
      exact Int.ofNat_le.mpr hpos

/-- Multi-string unit-weight `TC⁰` environment invariant: every circuit in `senv U` is well-formed
over `n` inputs, has depth `≤ D`, size `≤ S`, unit weight (`≤ 1`), and evaluates on `n`-bit inputs
`x` to `σFn x U`. -/
def TC0MultiEnvOk (n D S : Nat) (senv : Nat → List TC0Circuit) (σFn : Word → Nat → Word) : Prop :=
  (∀ U, ∀ C ∈ senv U, C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ D ∧ C.gates.length ≤ S ∧
    C.maxAbsWeight ≤ 1) ∧
  (∀ x : Word, x.length = n → ∀ U, (senv U).map (·.eval x) = σFn x U)

private theorem TC0MultiEnvOk.len_eq {n D S : Nat} {senv : Nat → List TC0Circuit}
    {σFn : Word → Nat → Word} (h : TC0MultiEnvOk n D S senv σFn) {x : Word} (hx : x.length = n)
    (U : Nat) : (σFn x U).length = (senv U).length := by
  rw [← h.2 x hx U, List.length_map]

private theorem TC0MultiEnvOk.evalTerm_eq {n D S : Nat} {senv : Nat → List TC0Circuit}
    {σFn : Word → Nat → Word} (h : TC0MultiEnvOk n D S senv σFn) {x : Word} (hx : x.length = n)
    (ρ : Nat → Nat) (t : NumTerm) :
    t.eval ρ (σFn x) = t.evalLen ρ (fun U => (senv U).length) := by
  dsimp only [NumTerm.eval]
  have hfun : (fun U => (σFn x U).length) = (fun U => (senv U).length) :=
    funext fun U => h.len_eq hx U
  rw [hfun]

/-- Compiles a `SigmaB0Form` over a multi-string `TC0Circuit` environment `senv`. -/
def multiTC0CompileForm (n : Nat) (ρ : Nat → Nat) (senv : Nat → List TC0Circuit) :
    SigmaB0Form → TC0Circuit
  | .eq t₁ t₂ =>
      tc0ConstCircuit n (decide (t₁.evalLen ρ (fun U => (senv U).length) =
        t₂.evalLen ρ (fun U => (senv U).length)))
  | .le t₁ t₂ =>
      tc0ConstCircuit n (decide (t₁.evalLen ρ (fun U => (senv U).length) ≤
        t₂.evalLen ρ (fun U => (senv U).length)))
  | .lt t₁ t₂ =>
      tc0ConstCircuit n (decide (t₁.evalLen ρ (fun U => (senv U).length) <
        t₂.evalLen ρ (fun U => (senv U).length)))
  | .const b => tc0ConstCircuit n b
  | .mem t U => (senv U).getD (t.evalLen ρ (fun V => (senv V).length)) (tc0ConstCircuit n false)
  | .neg φ => tc0NegCircuit n (multiTC0CompileForm n ρ senv φ)
  | .and φ ψ => tc0CombineCircuit n true [multiTC0CompileForm n ρ senv φ, multiTC0CompileForm n ρ senv ψ]
  | .or φ ψ => tc0CombineCircuit n false [multiTC0CompileForm n ρ senv φ, multiTC0CompileForm n ρ senv ψ]
  | .bAll x b φ =>
      let bound := b.evalLen ρ (fun U => (senv U).length)
      tc0CombineCircuit n true ((List.range bound).map fun k => multiTC0CompileForm n (updateEnv ρ x k) senv φ)
  | .bEx x b φ =>
      let bound := b.evalLen ρ (fun U => (senv U).length)
      tc0CombineCircuit n false ((List.range bound).map fun k => multiTC0CompileForm n (updateEnv ρ x k) senv φ)

/-- Exact specification of `multiTC0CompileForm`: constant depth increment, polynomial size
multiplier, unit weight, and exact agreement with `satSigmaB0`. -/
theorem multiTC0CompileForm_spec (φ : SigmaB0Form) :
    ∃ (dF kF : Nat), ∀ (n B D S : Nat) (_hB : 2 ≤ B) (_hS : 1 ≤ S)
      (ρ : Nat → Nat) (senv : Nat → List TC0Circuit) (σFn : Word → Nat → Word),
      (∀ y, ρ y ≤ B) → (∀ U, (senv U).length ≤ B) →
      TC0MultiEnvOk n D S senv σFn →
      let C := multiTC0CompileForm n ρ senv φ
      C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ D + dF ∧ C.gates.length ≤ B ^ kF * S ∧
      C.maxAbsWeight ≤ 1 ∧ ∀ x : Word, x.length = n → C.eval x = satSigmaB0 ρ (σFn x) φ := by
  induction φ with
  | eq t₁ t₂ | le t₁ t₂ | lt t₁ t₂ | const b =>
      refine ⟨0, 0, fun n B D S _ hS ρ senv σFn _ _ hEnv => ?_⟩
      dsimp only [multiTC0CompileForm]
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := tc0ConstCircuit_spec n _
      refine ⟨h1, h2, by omega, by simpa using Nat.le_trans h4 hS, h5, fun x hx => ?_⟩
      dsimp only [satSigmaB0]
      rw [h6 x]
      try rw [hEnv.evalTerm_eq hx ρ t₁, hEnv.evalTerm_eq hx ρ t₂]
  | mem t U =>
      refine ⟨0, 0, fun n B D S _ hS ρ senv σFn _ _ hEnv => ?_⟩
      dsimp only [multiTC0CompileForm]
      let idx := t.evalLen ρ (fun V => (senv V).length)
      by_cases hlt : idx < (senv U).length
      · have hmem : (senv U).getD idx (tc0ConstCircuit n false) ∈ senv U := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          exact List.getElem_mem _
        obtain ⟨h1, h2, h3, h4, h5⟩ := hEnv.1 U _ hmem
        refine ⟨h1, h2, by omega, by simpa using h4, h5, fun x hx => ?_⟩
        dsimp only [satSigmaB0]
        rw [hEnv.evalTerm_eq hx ρ t, ← hEnv.2 x hx U]
        dsimp only [OracleCircuit.lookup]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
          List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
      · have hgd : (senv U).getD idx (tc0ConstCircuit n false) = tc0ConstCircuit n false := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        rw [hgd]
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := tc0ConstCircuit_spec n false
        refine ⟨h1, h2, by omega, by simpa using Nat.le_trans h4 hS, h5, fun x hx => ?_⟩
        dsimp only [satSigmaB0]
        rw [h6 x, hEnv.evalTerm_eq hx ρ t, ← hEnv.2 x hx U]
        dsimp only [OracleCircuit.lookup]
        rw [List.getElem?_eq_none (by simp; omega)]; rfl
  | neg φ ih =>
      obtain ⟨d₁, k₁, h₁⟩ := ih
      refine ⟨d₁ + 1, k₁ + 2, fun n B D S hB hS ρ senv σFn hρ hL hEnv => ?_⟩
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h₁ n B D S hB hS ρ senv σFn hρ hL hEnv
      obtain ⟨r1, r2, r3, r4, r5, r6⟩ :=
        tc0NegCircuit_spec n (D + d₁) (B ^ k₁ * S) 1 (multiTC0CompileForm n ρ senv φ) h1 h2 h3 h4 h5
      have hp : 1 ≤ B ^ k₁ * S := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      have h4B : 4 ≤ B ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hB hB
      dsimp only [multiTC0CompileForm]
      refine ⟨r1, r2, by omega, ?_, by simpa using r5, fun x hx => ?_⟩
      · calc (tc0NegCircuit n (multiTC0CompileForm n ρ senv φ)).gates.length
              ≤ B ^ k₁ * S + 2 := r4
          _ ≤ 4 * (B ^ k₁ * S) := by omega
          _ ≤ B ^ 2 * (B ^ k₁ * S) := Nat.mul_le_mul_right _ h4B
          _ = B ^ (k₁ + 2) * S := by rw [← Nat.mul_assoc, Nat.pow_add, Nat.mul_comm (B ^ 2)]
      · dsimp only [satSigmaB0]; rw [r6 x hx, h6 x hx]
  | and φ ψ ih₁ ih₂ =>
      obtain ⟨d₁, k₁, h₁⟩ := ih₁
      obtain ⟨d₂, k₂, h₂⟩ := ih₂
      refine ⟨max d₁ d₂ + 2, max k₁ k₂ + 3, fun n B D S hB hS ρ senv σFn hρ hL hEnv => ?_⟩
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h₁ n B D S hB hS ρ senv σFn hρ hL hEnv
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h₂ n B D S hB hS ρ senv σFn hρ hL hEnv
      let m := max k₁ k₂
      let SM := B ^ m * S
      have hm1 : B ^ k₁ * S ≤ SM :=
        Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
      have hm2 : B ^ k₂ * S ≤ SM :=
        Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
      have hp : 1 ≤ SM := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      have h8 : 8 ≤ B ^ 3 := Nat.pow_le_pow_left hB 3
      let cs := [multiTC0CompileForm n ρ senv φ, multiTC0CompileForm n ρ senv ψ]
      obtain ⟨r1, r2, r3, r4, r5, r6⟩ := tc0CombineCircuit_spec n (D + max d₁ d₂) SM 1 true cs
        (fun C hC => by
          simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hC
          rcases hC with rfl | rfl <;> assumption)
        (fun C hC => by
          simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hC
          rcases hC with rfl | rfl <;> assumption)
        (fun C hC => by
          simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hC
          rcases hC with rfl | rfl <;> omega)
        (fun C hC => by
          simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hC
          rcases hC with rfl | rfl <;> omega)
        (fun C hC => by
          simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hC
          rcases hC with rfl | rfl <;> assumption)
      dsimp only [multiTC0CompileForm]
      refine ⟨r1, r2, by omega, ?_, by simpa using r5, fun x hx => ?_⟩
      · simp only [cs, List.length_cons, List.length_nil] at r4
        calc (tc0CombineCircuit n true cs).gates.length ≤ 2 * SM + 2 + 1 := r4
          _ ≤ 8 * SM := by omega
          _ ≤ B ^ 3 * SM := Nat.mul_le_mul_right SM h8
          _ = B ^ (m + 3) * S := by dsimp only [SM]; rw [← Nat.mul_assoc, Nat.pow_add, Nat.mul_comm (B ^ 3)]
      · dsimp only [satSigmaB0]
        rw [r6 x hx]; simp [cs, a6 x hx, b6 x hx]
  | or φ ψ ih₁ ih₂ =>
      obtain ⟨d₁, k₁, h₁⟩ := ih₁
      obtain ⟨d₂, k₂, h₂⟩ := ih₂
      refine ⟨max d₁ d₂ + 2, max k₁ k₂ + 3, fun n B D S hB hS ρ senv σFn hρ hL hEnv => ?_⟩
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h₁ n B D S hB hS ρ senv σFn hρ hL hEnv
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h₂ n B D S hB hS ρ senv σFn hρ hL hEnv
      let m := max k₁ k₂
      let SM := B ^ m * S
      have hm1 : B ^ k₁ * S ≤ SM :=
        Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
      have hm2 : B ^ k₂ * S ≤ SM :=
        Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
      have hp : 1 ≤ SM := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      have h8 : 8 ≤ B ^ 3 := Nat.pow_le_pow_left hB 3
      let cs := [multiTC0CompileForm n ρ senv φ, multiTC0CompileForm n ρ senv ψ]
      obtain ⟨r1, r2, r3, r4, r5, r6⟩ := tc0CombineCircuit_spec n (D + max d₁ d₂) SM 1 false cs
        (fun C hC => by
          simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hC
          rcases hC with rfl | rfl <;> assumption)
        (fun C hC => by
          simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hC
          rcases hC with rfl | rfl <;> assumption)
        (fun C hC => by
          simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hC
          rcases hC with rfl | rfl <;> omega)
        (fun C hC => by
          simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hC
          rcases hC with rfl | rfl <;> omega)
        (fun C hC => by
          simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hC
          rcases hC with rfl | rfl <;> assumption)
      dsimp only [multiTC0CompileForm]
      refine ⟨r1, r2, by omega, ?_, by simpa using r5, fun x hx => ?_⟩
      · simp only [cs, List.length_cons, List.length_nil] at r4
        calc (tc0CombineCircuit n false cs).gates.length ≤ 2 * SM + 2 + 1 := r4
          _ ≤ 8 * SM := by omega
          _ ≤ B ^ 3 * SM := Nat.mul_le_mul_right SM h8
          _ = B ^ (m + 3) * S := by dsimp only [SM]; rw [← Nat.mul_assoc, Nat.pow_add, Nat.mul_comm (B ^ 3)]
      · dsimp only [satSigmaB0]
        rw [r6 x hx]; simp [cs, a6 x hx, b6 x hx]
  | bAll x b φ ih =>
      obtain ⟨d₁, k₁, h₁⟩ := ih
      let eb := b.polyExp
      refine ⟨d₁ + 2, eb * (k₁ + 1) + 2, fun n B D S hB hS ρ senv σFn hρ hL hEnv => ?_⟩
      let bound := b.evalLen ρ (fun U => (senv U).length)
      let B' := B ^ eb
      have hbound : bound ≤ B' := numTerm_evalLen_le_pow_here b B hB ρ _ hρ hL
      have hB' : 2 ≤ B' := Nat.le_trans hB (Nat.le_self_pow (Nat.ne_of_gt b.polyExp_pos) B)
      have hBB' : B ≤ B' := Nat.le_self_pow (Nat.ne_of_gt b.polyExp_pos) B
      let cs := (List.range bound).map fun k => multiTC0CompileForm n (updateEnv ρ x k) senv φ
      have hmem : ∀ C ∈ cs, C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ D + d₁ ∧
          C.gates.length ≤ B' ^ k₁ * S ∧ C.maxAbsWeight ≤ 1 := by
        intro C hC
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hC
        have hklt : k < bound := List.mem_range.mp hk
        have hρ' : ∀ y, updateEnv ρ x k y ≤ B' := fun y => by
          by_cases hy : y = x
          · subst hy; rw [updateEnv_same]; omega
          · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB'
        obtain ⟨a1, a2, a3, a4, a5, _⟩ := h₁ n B' D S hB' hS _ senv σFn hρ' (fun U => Nat.le_trans (hL U) hBB') hEnv
        exact ⟨a1, a2, a3, a4, a5⟩
      obtain ⟨r1, r2, r3, r4, r5, r6⟩ := tc0CombineCircuit_spec n (D + d₁) (B' ^ k₁ * S) 1 true cs
        (fun C hC => (hmem C hC).1) (fun C hC => (hmem C hC).2.1)
        (fun C hC => (hmem C hC).2.2.1) (fun C hC => (hmem C hC).2.2.2.1)
        (fun C hC => (hmem C hC).2.2.2.2)
      dsimp only [multiTC0CompileForm]
      refine ⟨r1, r2, by omega, ?_, by simpa using r5, fun xw hxw => ?_⟩
      · have hlen : cs.length = bound := by simp [cs]
        have hprod : bound * (B' ^ k₁ * S) ≤ B ^ (eb * (k₁ + 1)) * S := by
          have h1 : B' * B' ^ k₁ = B ^ (eb * (k₁ + 1)) := by
            dsimp only [B']; rw [← Nat.pow_succ', ← Nat.pow_mul]
          rw [← Nat.mul_assoc]
          exact Nat.mul_le_mul_right S (Nat.le_trans (Nat.mul_le_mul_right _ hbound) (Nat.le_of_eq h1))
        have hble : bound ≤ B ^ (eb * (k₁ + 1)) * S := by
          have h1 : 1 ≤ B' ^ k₁ * S := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
          exact Nat.le_trans (Nat.le_mul_of_pos_right bound h1) hprod
        have hp : 1 ≤ B ^ (eb * (k₁ + 1)) * S := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
        have h4B : 4 ≤ B ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hB hB
        rw [hlen] at r4
        calc (tc0CombineCircuit n true cs).gates.length
              ≤ bound * (B' ^ k₁ * S) + bound + 1 := r4
          _ ≤ 4 * (B ^ (eb * (k₁ + 1)) * S) := by omega
          _ ≤ B ^ 2 * (B ^ (eb * (k₁ + 1)) * S) := Nat.mul_le_mul_right _ h4B
          _ = B ^ (eb * (k₁ + 1) + 2) * S := by rw [← Nat.mul_assoc, Nat.pow_add, Nat.mul_comm (B ^ 2)]
      · dsimp only [satSigmaB0]
        rw [r6 xw hxw, hEnv.evalTerm_eq hxw ρ b]
        simp only [cs, ite_true, List.all_map]
        refine Bool.eq_iff_iff.mpr ?_
        simp only [List.all_eq_true, List.mem_range, Function.comp_apply]
        refine forall₂_congr fun k hk => ?_
        have hρ' : ∀ y, updateEnv ρ x k y ≤ B' := fun y => by
          by_cases hy : y = x
          · subst hy; rw [updateEnv_same]; omega
          · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB'
        rw [(h₁ n B' D S hB' hS _ senv σFn hρ' (fun U => Nat.le_trans (hL U) hBB') hEnv).2.2.2.2.2 xw hxw]
  | bEx x b φ ih =>
      obtain ⟨d₁, k₁, h₁⟩ := ih
      let eb := b.polyExp
      refine ⟨d₁ + 2, eb * (k₁ + 1) + 2, fun n B D S hB hS ρ senv σFn hρ hL hEnv => ?_⟩
      let bound := b.evalLen ρ (fun U => (senv U).length)
      let B' := B ^ eb
      have hbound : bound ≤ B' := numTerm_evalLen_le_pow_here b B hB ρ _ hρ hL
      have hB' : 2 ≤ B' := Nat.le_trans hB (Nat.le_self_pow (Nat.ne_of_gt b.polyExp_pos) B)
      have hBB' : B ≤ B' := Nat.le_self_pow (Nat.ne_of_gt b.polyExp_pos) B
      let cs := (List.range bound).map fun k => multiTC0CompileForm n (updateEnv ρ x k) senv φ
      have hmem : ∀ C ∈ cs, C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ D + d₁ ∧
          C.gates.length ≤ B' ^ k₁ * S ∧ C.maxAbsWeight ≤ 1 := by
        intro C hC
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hC
        have hklt : k < bound := List.mem_range.mp hk
        have hρ' : ∀ y, updateEnv ρ x k y ≤ B' := fun y => by
          by_cases hy : y = x
          · subst hy; rw [updateEnv_same]; omega
          · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB'
        obtain ⟨a1, a2, a3, a4, a5, _⟩ := h₁ n B' D S hB' hS _ senv σFn hρ' (fun U => Nat.le_trans (hL U) hBB') hEnv
        exact ⟨a1, a2, a3, a4, a5⟩
      obtain ⟨r1, r2, r3, r4, r5, r6⟩ := tc0CombineCircuit_spec n (D + d₁) (B' ^ k₁ * S) 1 false cs
        (fun C hC => (hmem C hC).1) (fun C hC => (hmem C hC).2.1)
        (fun C hC => (hmem C hC).2.2.1) (fun C hC => (hmem C hC).2.2.2.1)
        (fun C hC => (hmem C hC).2.2.2.2)
      dsimp only [multiTC0CompileForm]
      refine ⟨r1, r2, by omega, ?_, by simpa using r5, fun xw hxw => ?_⟩
      · have hlen : cs.length = bound := by simp [cs]
        have hprod : bound * (B' ^ k₁ * S) ≤ B ^ (eb * (k₁ + 1)) * S := by
          have h1 : B' * B' ^ k₁ = B ^ (eb * (k₁ + 1)) := by
            dsimp only [B']; rw [← Nat.pow_succ', ← Nat.pow_mul]
          rw [← Nat.mul_assoc]
          exact Nat.mul_le_mul_right S (Nat.le_trans (Nat.mul_le_mul_right _ hbound) (Nat.le_of_eq h1))
        have hble : bound ≤ B ^ (eb * (k₁ + 1)) * S := by
          have h1 : 1 ≤ B' ^ k₁ * S := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
          exact Nat.le_trans (Nat.le_mul_of_pos_right bound h1) hprod
        have hp : 1 ≤ B ^ (eb * (k₁ + 1)) * S := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
        have h4B : 4 ≤ B ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hB hB
        rw [hlen] at r4
        calc (tc0CombineCircuit n false cs).gates.length
              ≤ bound * (B' ^ k₁ * S) + bound + 1 := r4
          _ ≤ 4 * (B ^ (eb * (k₁ + 1)) * S) := by omega
          _ ≤ B ^ 2 * (B ^ (eb * (k₁ + 1)) * S) := Nat.mul_le_mul_right _ h4B
          _ = B ^ (eb * (k₁ + 1) + 2) * S := by rw [← Nat.mul_assoc, Nat.pow_add, Nat.mul_comm (B ^ 2)]
      · dsimp only [multiTC0CompileForm, satSigmaB0]
        rw [r6 xw hxw, hEnv.evalTerm_eq hxw ρ b]
        simp only [cs, Bool.false_eq_true, ↓reduceIte, List.any_map]
        refine Bool.eq_iff_iff.mpr ?_
        simp only [List.any_eq_true, List.mem_range, Function.comp_apply]
        refine exists_congr fun k => and_congr_right fun hk => ?_
        have hρ' : ∀ y, updateEnv ρ x k y ≤ B' := fun y => by
          by_cases hy : y = x
          · subst hy; rw [updateEnv_same]; omega
          · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB'
        rw [(h₁ n B' D S hB' hS _ senv σFn hρ' (fun U => Nat.le_trans (hL U) hBB') hEnv).2.2.2.2.2 xw hxw]

private theorem countOnesPrefix_take_eq (w : Word) :
    ∀ i : Nat, countOnesPrefix (w.take i) (w.take i).length = countOnesPrefix w i := by
  intro i
  induction i with
  | zero => simp [countOnesPrefix]
  | succ i ih =>
      rw [countOnesPrefix]
      by_cases hi : i < w.length
      · have hlen1 : (w.take (i + 1)).length = i + 1 := by rw [List.length_take]; omega
        have hlen0 : (w.take i).length = i := by rw [List.length_take]; omega
        rw [hlen1, countOnesPrefix]
        have hstep : ∀ j ≤ i, countOnesPrefix (w.take (i + 1)) j = countOnesPrefix w j := by
          intro j hj
          induction j with
          | zero => rfl
          | succ j ihj =>
              dsimp only [countOnesPrefix]
              rw [ihj (by omega)]
              have hlk : OracleCircuit.lookup (w.take (i + 1)) j = OracleCircuit.lookup w j := by
                dsimp only [OracleCircuit.lookup]; rw [List.getElem?_take_of_lt (by omega)]
              rw [hlk]
        rw [hstep i le_rfl]
        have hlki : OracleCircuit.lookup (w.take (i + 1)) i = OracleCircuit.lookup w i := by
          dsimp only [OracleCircuit.lookup]; rw [List.getElem?_take_of_lt (by omega)]
        rw [hlki]
      · have hge : w.length ≤ i := by omega
        rw [List.take_of_length_le hge] at ih
        rw [List.take_of_length_le (by omega)]
        have hlk : OracleCircuit.lookup w i = false := by
          dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_none hge]; rfl
        rw [hlk, ih]; simp

/-- Compiles any `SOWit .vtc0` witness DAG over a multi-string `TC0Circuit` environment `senv`. -/
def multiTC0CompileSOWit (n : Nat) (ρ : Nat → Nat) (senv : Nat → List TC0Circuit) :
    SOWit .vtc0 → List TC0Circuit
  | .constFalse t => List.replicate (t.evalLen ρ (fun U => (senv U).length)) (tc0ConstCircuit n false)
  | .strVarClamp Z t =>
      let L := t.evalLen ρ (fun U => (senv U).length)
      (senv Z).take L ++ List.replicate (L - (senv Z).length) (tc0ConstCircuit n false)
  | .strDef F =>
      let L := F.lenTerm.evalLen ρ (fun U => (senv U).length)
      (List.range L).map fun i => multiTC0CompileForm n (updateEnv ρ F.bitVar i) senv F.bitForm
  | .ite cond t w₁ w₂ =>
      let L := t.evalLen ρ (fun U => (senv U).length)
      let fc := multiTC0CompileForm n ρ senv cond
      let o₁ := multiTC0CompileSOWit n ρ senv w₁
      let o₂ := multiTC0CompileSOWit n ρ senv w₂
      (List.range L).map fun i =>
        tc0Mux n fc (o₁.getD i (tc0ConstCircuit n false)) (o₂.getD i (tc0ConstCircuit n false))
  | .iteSat Y cand φ t w₁ w₂ =>
      let L := t.evalLen ρ (fun U => (senv U).length)
      let oC := multiTC0CompileSOWit n ρ senv cand
      let fc := multiTC0CompileForm n ρ (updateEnv senv Y oC) φ
      let o₁ := multiTC0CompileSOWit n ρ senv w₁
      let o₂ := multiTC0CompileSOWit n ρ senv w₂
      (List.range L).map fun i =>
        tc0Mux n fc (o₁.getD i (tc0ConstCircuit n false)) (o₂.getD i (tc0ConstCircuit n false))
  | .letStr Z t _ g body =>
      let L := t.evalLen ρ (fun U => (senv U).length)
      let og := multiTC0CompileSOWit n ρ senv g
      let ob := multiTC0CompileSOWit n ρ (updateEnv senv Z og) body
      ob.take L ++ List.replicate (L - ob.length) (tc0ConstCircuit n false)
  | .numOnes _ X nTerm wTerm =>
      let N := nTerm.evalLen ρ (fun U => (senv U).length)
      let W := wTerm.evalLen ρ (fun U => (senv U).length)
      ((List.range (N + 1)).map fun i =>
        let pref := (senv X).take i
        (List.range W).map fun k => composeTC0 (tc0NumOnesBitOuter n pref.length k) n pref).flatten
  | .bfv hT .. => by cases hT
  | .iterHead hT .. => by cases hT
  | .iterTail hT .. => by cases hT

/-- Exact specification of `multiTC0CompileSOWit`: every `SOWit .vtc0` compiles to constant-depth,
polynomial-size, unit-weight `TC0Circuit` outputs matching `w.eval ρ (σFn x)`. -/
theorem multiTC0CompileSOWit_spec (w : SOWit .vtc0) :
    ∃ (dW lW kW : Nat), ∀ (n B D S : Nat) (_hB : 2 ≤ B) (_hS : 1 ≤ S)
      (ρ : Nat → Nat) (senv : Nat → List TC0Circuit) (σFn : Word → Nat → Word),
      (∀ y, ρ y ≤ B) → (∀ U, (senv U).length ≤ B) →
      TC0MultiEnvOk n D S senv σFn →
      let outs := multiTC0CompileSOWit n ρ senv w
      outs.length = w.lenTerm.evalLen ρ (fun U => (senv U).length) ∧
      outs.length ≤ B ^ lW ∧
      (∀ C ∈ outs, C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ D + dW ∧
        C.gates.length ≤ B ^ kW * S ∧ C.maxAbsWeight ≤ 1) ∧
      ∀ x : Word, x.length = n → outs.map (·.eval x) = w.eval ρ (σFn x) := by
  induction w with
  | constFalse t =>
      refine ⟨0, t.polyExp, 0, fun n B D S hB hS ρ senv σFn hρ hL hEnv => ?_⟩
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := tc0ConstCircuit_spec n false
      dsimp only [multiTC0CompileSOWit, SOWit.lenTerm]
      refine ⟨List.length_replicate,
        by rw [List.length_replicate]; exact numTerm_evalLen_le_pow_here t B hB ρ _ hρ hL,
        fun C hC => by
          obtain ⟨_, rfl⟩ := List.mem_replicate.mp hC
          exact ⟨h1, h2, by omega, by simpa using Nat.le_trans h4 hS, h5⟩,
        fun x hx => by
          dsimp only [SOWit.eval]; rw [hEnv.evalTerm_eq hx ρ t, List.map_replicate, h6 x]⟩
  | strVarClamp Z t =>
      refine ⟨0, t.polyExp, 0, fun n B D S hB hS ρ senv σFn hρ hL hEnv => ?_⟩
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := tc0ConstCircuit_spec n false
      dsimp only [multiTC0CompileSOWit, SOWit.lenTerm]
      have hlen : ((senv Z).take (t.evalLen ρ fun U => (senv U).length) ++
          List.replicate ((t.evalLen ρ fun U => (senv U).length) - (senv Z).length)
            (tc0ConstCircuit n false)).length = t.evalLen ρ (fun U => (senv U).length) := by
        rw [List.length_append, List.length_take, List.length_replicate]; omega
      refine ⟨hlen, by rw [hlen]; exact numTerm_evalLen_le_pow_here t B hB ρ _ hρ hL,
        fun C hC => ?_, fun x hx => ?_⟩
      · rcases List.mem_append.mp hC with hA | hB'
        · obtain ⟨r1, r2, r3, r4, r5⟩ := hEnv.1 Z C (List.mem_of_mem_take hA)
          exact ⟨r1, r2, by omega, by simpa using r4, r5⟩
        · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hB'
          exact ⟨h1, h2, by omega, by simpa using Nat.le_trans h4 hS, h5⟩
      · dsimp only [SOWit.eval, padToLen]
        rw [hEnv.evalTerm_eq hx ρ t, List.map_append, List.map_take, List.map_replicate,
          h6 x, hEnv.2 x hx Z, hEnv.len_eq hx Z]
  | strDef F =>
      obtain ⟨dF, kF, hF⟩ := multiTC0CompileForm_spec F.bitForm
      let eL := F.lenTerm.polyExp
      refine ⟨dF, eL, eL * kF, fun n B D S hB hS ρ senv σFn hρ hL hEnv => ?_⟩
      let L := F.lenTerm.evalLen ρ (fun U => (senv U).length)
      let B' := B ^ eL
      have hL_le : L ≤ B' := numTerm_evalLen_le_pow_here F.lenTerm B hB ρ _ hρ hL
      have hB' : 2 ≤ B' := Nat.le_trans hB (Nat.le_self_pow (Nat.ne_of_gt F.lenTerm.polyExp_pos) B)
      have hBB' : B ≤ B' := Nat.le_self_pow (Nat.ne_of_gt F.lenTerm.polyExp_pos) B
      dsimp only [multiTC0CompileSOWit, SOWit.lenTerm]
      refine ⟨by simp, by simp; exact hL_le, fun C hC => ?_, fun x hx => ?_⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hC
        have hilt : i < L := List.mem_range.mp hi
        have hρ' : ∀ y, updateEnv ρ F.bitVar i y ≤ B' := fun y => by
          by_cases hy : y = F.bitVar
          · subst hy; rw [updateEnv_same]; omega
          · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB'
        obtain ⟨r1, r2, r3, r4, r5, _⟩ := hF n B' D S hB' hS _ senv σFn hρ'
          (fun U => Nat.le_trans (hL U) hBB') hEnv
        have hpow : B' ^ kF = B ^ (eL * kF) := by dsimp only [B']; rw [← Nat.pow_mul]
        exact ⟨r1, r2, r3, by rw [hpow] at r4; exact r4, r5⟩
      · dsimp only [SOWit.eval, SigmaB0StrDef.eval]
        rw [hEnv.evalTerm_eq hx ρ F.lenTerm, List.map_map]
        apply List.map_congr_left; intro i hi
        have hilt : i < L := List.mem_range.mp hi
        have hρ' : ∀ y, updateEnv ρ F.bitVar i y ≤ B' := fun y => by
          by_cases hy : y = F.bitVar
          · subst hy; rw [updateEnv_same]; omega
          · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB'
        exact (hF n B' D S hB' hS _ senv σFn hρ'
          (fun U => Nat.le_trans (hL U) hBB') hEnv).2.2.2.2.2 x hx
  | ite cond t w₁ w₂ ih₁ ih₂ =>
      obtain ⟨dc, kc, hc⟩ := multiTC0CompileForm_spec cond
      obtain ⟨d₁, _, k₁, h₁⟩ := ih₁
      obtain ⟨d₂, _, k₂, h₂⟩ := ih₂
      let dM := max dc (max d₁ d₂)
      let kM := max kc (max k₁ k₂)
      refine ⟨dM + 2, t.polyExp, kM + 3, fun n B D S hB hS ρ senv σFn hρ hL hEnv => ?_⟩
      obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc n B D S hB hS ρ senv σFn hρ hL hEnv
      obtain ⟨_, _, ho₁, hev₁⟩ := h₁ n B D S hB hS ρ senv σFn hρ hL hEnv
      obtain ⟨_, _, ho₂, hev₂⟩ := h₂ n B D S hB hS ρ senv σFn hρ hL hEnv
      obtain ⟨z1, z2, z3, z4, z5, z6⟩ := tc0ConstCircuit_spec n false
      let L := t.evalLen ρ (fun U => (senv U).length)
      let SM := B ^ kM * S
      have hSM_pos : 1 ≤ SM := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      have h8 : 8 ≤ B ^ 3 := Nat.pow_le_pow_left hB 3
      have hfc_sz : (multiTC0CompileForm n ρ senv cond).gates.length ≤ SM :=
        Nat.le_trans c4 (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [kM]; omega)))
      have hget_ok : ∀ (o : List TC0Circuit) (d' k' : Nat), d' ≤ dM → k' ≤ kM →
          (∀ C ∈ o, C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ D + d' ∧
            C.gates.length ≤ B ^ k' * S ∧ C.maxAbsWeight ≤ 1) →
          ∀ i, (o.getD i (tc0ConstCircuit n false)).WellFormed ∧
            (o.getD i (tc0ConstCircuit n false)).varCount = n ∧
            (o.getD i (tc0ConstCircuit n false)).depth ≤ D + dM ∧
            (o.getD i (tc0ConstCircuit n false)).gates.length ≤ SM ∧
            (o.getD i (tc0ConstCircuit n false)).maxAbsWeight ≤ 1 := fun o d' k' hdm hkm ho i => by
        by_cases hlt : i < o.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          obtain ⟨r1, r2, r3, r4, r5⟩ := ho _ (List.getElem_mem hlt)
          exact ⟨r1, r2, by omega,
            Nat.le_trans r4 (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) hkm)), r5⟩
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
          exact ⟨z1, z2, by omega, Nat.le_trans z4 hSM_pos, z5⟩
      dsimp only [multiTC0CompileSOWit, SOWit.lenTerm]
      refine ⟨by simp, by simp; exact numTerm_evalLen_le_pow_here t B hB ρ _ hρ hL,
        fun C hC => ?_, fun x hx => ?_⟩
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hC
        have g1 := hget_ok _ d₁ k₁ (by dsimp only [dM]; omega) (by dsimp only [kM]; omega) ho₁ i
        have g2 := hget_ok _ d₂ k₂ (by dsimp only [dM]; omega) (by dsimp only [kM]; omega) ho₂ i
        obtain ⟨m1, m2, m3, m4, m5, _⟩ := tc0Mux_spec n _ _ _ (D + dM) 1 SM c1 g1.1 g2.1 c2 g1.2.1 g2.2.1
          ⟨by dsimp only [dM]; omega, g1.2.2.1, g2.2.2.1⟩ ⟨hfc_sz, g1.2.2.2.1, g2.2.2.2.1⟩
          ⟨c5, g1.2.2.2.2, g2.2.2.2.2⟩
        refine ⟨m1, m2, by omega, ?_, by simpa using m5⟩
        calc _ ≤ 3 * SM + 4 := m4
          _ ≤ 8 * SM := by omega
          _ ≤ B ^ 3 * SM := Nat.mul_le_mul_right SM h8
          _ = B ^ (kM + 3) * S := by dsimp only [SM]; rw [← Nat.mul_assoc, Nat.pow_add, Nat.mul_comm (B ^ 3)]
      · dsimp only [SOWit.eval]
        rw [hEnv.evalTerm_eq hx ρ t]
        apply List.ext_getElem (by simp)
        intro i h1 h2
        have hilt : i < L := by simp at h1; exact h1
        let l2 := padToLen (if satSigmaB0 ρ (σFn x) cond then w₁.eval ρ (σFn x) else w₂.eval ρ (σFn x)) L
        have hR : l2[i]'h2 = OracleCircuit.lookup l2 i := by
          dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_getElem h2, Option.getD_some]
        change _ = l2[i]'h2
        rw [hR, padToLen_lookup _ hilt]
        simp only [List.getElem_map, List.getElem_range]
        have g1 := hget_ok _ d₁ k₁ (by dsimp only [dM]; omega) (by dsimp only [kM]; omega) ho₁ i
        have g2 := hget_ok _ d₂ k₂ (by dsimp only [dM]; omega) (by dsimp only [kM]; omega) ho₂ i
        have hm := (tc0Mux_spec n _ _ _ (D + dM) 1 SM c1 g1.1 g2.1 c2 g1.2.1 g2.2.1
          ⟨by dsimp only [dM]; omega, g1.2.2.1, g2.2.2.1⟩ ⟨hfc_sz, g1.2.2.2.1, g2.2.2.2.1⟩
          ⟨c5, g1.2.2.2.2, g2.2.2.2.2⟩).2.2.2.2.2 x
        have hget_ev : ∀ o : List TC0Circuit,
            (o.getD i (tc0ConstCircuit n false)).eval x =
              OracleCircuit.lookup (o.map (·.eval x)) i := fun o => by
          by_cases hlt : i < o.length
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
            dsimp only [OracleCircuit.lookup]
            rw [List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none, z6 x]
            dsimp only [OracleCircuit.lookup]
            rw [List.getElem?_eq_none (by simp; omega)]; rfl
        rw [hm, c6 x hx, hget_ev, hget_ev, hev₁ x hx, hev₂ x hx]
        cases satSigmaB0 ρ (σFn x) cond <;> rfl
  | iteSat Y cand φ t w₁ w₂ ihC ih₁ ih₂ =>
      obtain ⟨dC, lC, kC, hC⟩ := ihC
      obtain ⟨dφ, kφ, hφ⟩ := multiTC0CompileForm_spec φ
      obtain ⟨d₁, _, k₁, h₁⟩ := ih₁
      obtain ⟨d₂, _, k₂, h₂⟩ := ih₂
      let eC := max 1 lC
      let dM := max (dC + dφ) (max d₁ d₂)
      let kM := max (eC * kφ + kC) (max k₁ k₂)
      refine ⟨dM + 2, t.polyExp, kM + 3, fun n B D S hB hS ρ senv σFn hρ hL hEnv => ?_⟩
      obtain ⟨_, hlC, hoC, hevC⟩ := hC n B D S hB hS ρ senv σFn hρ hL hEnv
      set oC := multiTC0CompileSOWit n ρ senv cand
      let B' := B ^ eC
      have hB' : 2 ≤ B' := Nat.le_trans hB (Nat.le_self_pow (by omega) B)
      have hBB' : B ≤ B' := Nat.le_self_pow (by omega) B
      have hSC_pos : 1 ≤ B ^ kC * S := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      have hEnvC : TC0MultiEnvOk n (D + dC) (B ^ kC * S) (updateEnv senv Y oC)
          (fun x => updateEnv (σFn x) Y (cand.eval ρ (σFn x))) := by
        refine ⟨fun U C hC' => ?_, fun x hx U => ?_⟩
        · by_cases hUY : U = Y
          · subst hUY; rw [updateEnv_same] at hC'; exact hoC C hC'
          · rw [updateEnv_ne _ _ hUY] at hC'
            obtain ⟨r1, r2, r3, r4, r5⟩ := hEnv.1 U C hC'
            exact ⟨r1, r2, by omega, Nat.le_trans r4 (Nat.le_mul_of_pos_left S (Nat.pow_pos (by omega))), r5⟩
        · by_cases hUY : U = Y
          · subst hUY; dsimp only; rw [updateEnv_same, updateEnv_same]; exact hevC x hx
          · dsimp only; rw [updateEnv_ne _ _ hUY, updateEnv_ne _ _ hUY]; exact hEnv.2 x hx U
      have hLC : ∀ U, (updateEnv senv Y oC U).length ≤ B' := fun U => by
        by_cases hUY : U = Y
        · subst hUY; rw [updateEnv_same]
          exact Nat.le_trans hlC (Nat.pow_le_pow_right (by omega) (Nat.le_max_right 1 lC))
        · rw [updateEnv_ne _ _ hUY]; exact Nat.le_trans (hL U) hBB'
      obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hφ n B' (D + dC) (B ^ kC * S) hB' hSC_pos ρ
        (updateEnv senv Y oC) _ (fun y => Nat.le_trans (hρ y) hBB') hLC hEnvC
      obtain ⟨_, _, ho₁, hev₁⟩ := h₁ n B D S hB hS ρ senv σFn hρ hL hEnv
      obtain ⟨_, _, ho₂, hev₂⟩ := h₂ n B D S hB hS ρ senv σFn hρ hL hEnv
      obtain ⟨z1, z2, z3, z4, z5, z6⟩ := tc0ConstCircuit_spec n false
      let L := t.evalLen ρ (fun U => (senv U).length)
      let SM := B ^ kM * S
      have hSM_pos : 1 ≤ SM := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      have h8 : 8 ≤ B ^ 3 := Nat.pow_le_pow_left hB 3
      have hfc_sz : (multiTC0CompileForm n ρ (updateEnv senv Y oC) φ).gates.length ≤ SM := by
        have hpow : B' ^ kφ * (B ^ kC * S) = B ^ (eC * kφ + kC) * S := by
          dsimp only [B']; rw [← Nat.mul_assoc, ← Nat.pow_mul, ← Nat.pow_add]
        rw [hpow] at c4
        exact Nat.le_trans c4 (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [kM]; omega)))
      have hget_ok : ∀ (o : List TC0Circuit) (d' k' : Nat), d' ≤ dM → k' ≤ kM →
          (∀ C ∈ o, C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ D + d' ∧
            C.gates.length ≤ B ^ k' * S ∧ C.maxAbsWeight ≤ 1) →
          ∀ i, (o.getD i (tc0ConstCircuit n false)).WellFormed ∧
            (o.getD i (tc0ConstCircuit n false)).varCount = n ∧
            (o.getD i (tc0ConstCircuit n false)).depth ≤ D + dM ∧
            (o.getD i (tc0ConstCircuit n false)).gates.length ≤ SM ∧
            (o.getD i (tc0ConstCircuit n false)).maxAbsWeight ≤ 1 := fun o d' k' hdm hkm ho i => by
        by_cases hlt : i < o.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          obtain ⟨r1, r2, r3, r4, r5⟩ := ho _ (List.getElem_mem hlt)
          exact ⟨r1, r2, by omega,
            Nat.le_trans r4 (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) hkm)), r5⟩
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
          exact ⟨z1, z2, by omega, Nat.le_trans z4 hSM_pos, z5⟩
      dsimp only [multiTC0CompileSOWit, SOWit.lenTerm]
      refine ⟨by simp, by simp; exact numTerm_evalLen_le_pow_here t B hB ρ _ hρ hL,
        fun C hC => ?_, fun x hx => ?_⟩
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hC
        have g1 := hget_ok _ d₁ k₁ (by dsimp only [dM]; omega) (by dsimp only [kM]; omega) ho₁ i
        have g2 := hget_ok _ d₂ k₂ (by dsimp only [dM]; omega) (by dsimp only [kM]; omega) ho₂ i
        obtain ⟨m1, m2, m3, m4, m5, _⟩ := tc0Mux_spec n _ _ _ (D + dM) 1 SM c1 g1.1 g2.1 c2 g1.2.1 g2.2.1
          ⟨by dsimp only [dM]; omega, g1.2.2.1, g2.2.2.1⟩ ⟨hfc_sz, g1.2.2.2.1, g2.2.2.2.1⟩
          ⟨c5, g1.2.2.2.2, g2.2.2.2.2⟩
        refine ⟨m1, m2, by omega, ?_, by simpa using m5⟩
        calc _ ≤ 3 * SM + 4 := m4
          _ ≤ 8 * SM := by omega
          _ ≤ B ^ 3 * SM := Nat.mul_le_mul_right SM h8
          _ = B ^ (kM + 3) * S := by dsimp only [SM]; rw [← Nat.mul_assoc, Nat.pow_add, Nat.mul_comm (B ^ 3)]
      · dsimp only [SOWit.eval]
        rw [hEnv.evalTerm_eq hx ρ t]
        apply List.ext_getElem (by simp)
        intro i h1 h2
        have hilt : i < L := by simp at h1; exact h1
        let l2 := padToLen (if satSigmaB0 ρ (updateEnv (σFn x) Y (cand.eval ρ (σFn x))) φ
            then w₁.eval ρ (σFn x) else w₂.eval ρ (σFn x)) L
        have hR : l2[i]'h2 = OracleCircuit.lookup l2 i := by
          dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_getElem h2, Option.getD_some]
        change _ = l2[i]'h2
        rw [hR, padToLen_lookup _ hilt]
        simp only [List.getElem_map, List.getElem_range]
        have g1 := hget_ok _ d₁ k₁ (by dsimp only [dM]; omega) (by dsimp only [kM]; omega) ho₁ i
        have g2 := hget_ok _ d₂ k₂ (by dsimp only [dM]; omega) (by dsimp only [kM]; omega) ho₂ i
        have hm := (tc0Mux_spec n _ _ _ (D + dM) 1 SM c1 g1.1 g2.1 c2 g1.2.1 g2.2.1
          ⟨by dsimp only [dM]; omega, g1.2.2.1, g2.2.2.1⟩ ⟨hfc_sz, g1.2.2.2.1, g2.2.2.2.1⟩
          ⟨c5, g1.2.2.2.2, g2.2.2.2.2⟩).2.2.2.2.2 x
        have hget_ev : ∀ o : List TC0Circuit,
            (o.getD i (tc0ConstCircuit n false)).eval x =
              OracleCircuit.lookup (o.map (·.eval x)) i := fun o => by
          by_cases hlt : i < o.length
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
            dsimp only [OracleCircuit.lookup]
            rw [List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none, z6 x]
            dsimp only [OracleCircuit.lookup]
            rw [List.getElem?_eq_none (by simp; omega)]; rfl
        rw [hm, c6 x hx, hget_ev, hget_ev, hev₁ x hx, hev₂ x hx]
        cases satSigmaB0 ρ (updateEnv (σFn x) Y (cand.eval ρ (σFn x))) φ <;> rfl
  | letStr Z t _ g body ihg ihb =>
      obtain ⟨dg, lg, kg, hg⟩ := ihg
      obtain ⟨db, _, kb, hb⟩ := ihb
      let eg := max 1 lg
      refine ⟨dg + db, t.polyExp, eg * kb + kg, fun n B D S hB hS ρ senv σFn hρ hL hEnv => ?_⟩
      obtain ⟨_, hlg, hog, hevg⟩ := hg n B D S hB hS ρ senv σFn hρ hL hEnv
      set og := multiTC0CompileSOWit n ρ senv g
      let B' := B ^ eg
      have hB' : 2 ≤ B' := Nat.le_trans hB (Nat.le_self_pow (by omega) B)
      have hBB' : B ≤ B' := Nat.le_self_pow (by omega) B
      have hSg_pos : 1 ≤ B ^ kg * S := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      have hEnvg : TC0MultiEnvOk n (D + dg) (B ^ kg * S) (updateEnv senv Z og)
          (fun x => updateEnv (σFn x) Z (g.eval ρ (σFn x))) := by
        refine ⟨fun U C hC => ?_, fun x hx U => ?_⟩
        · by_cases hUZ : U = Z
          · subst hUZ; rw [updateEnv_same] at hC; exact hog C hC
          · rw [updateEnv_ne _ _ hUZ] at hC
            obtain ⟨r1, r2, r3, r4, r5⟩ := hEnv.1 U C hC
            exact ⟨r1, r2, by omega, Nat.le_trans r4 (Nat.le_mul_of_pos_left S (Nat.pow_pos (by omega))), r5⟩
        · by_cases hUZ : U = Z
          · subst hUZ; dsimp only; rw [updateEnv_same, updateEnv_same]; exact hevg x hx
          · dsimp only; rw [updateEnv_ne _ _ hUZ, updateEnv_ne _ _ hUZ]; exact hEnv.2 x hx U
      have hLg : ∀ U, (updateEnv senv Z og U).length ≤ B' := fun U => by
        by_cases hUZ : U = Z
        · subst hUZ; rw [updateEnv_same]
          exact Nat.le_trans hlg (Nat.pow_le_pow_right (by omega) (Nat.le_max_right 1 lg))
        · rw [updateEnv_ne _ _ hUZ]; exact Nat.le_trans (hL U) hBB'
      obtain ⟨_, _, hob, hevb⟩ := hb n B' (D + dg) (B ^ kg * S) hB' hSg_pos ρ
        (updateEnv senv Z og) _ (fun y => Nat.le_trans (hρ y) hBB') hLg hEnvg
      obtain ⟨z1, z2, z3, z4, z5, z6⟩ := tc0ConstCircuit_spec n false
      set ob := multiTC0CompileSOWit n ρ (updateEnv senv Z og) body
      let L := t.evalLen ρ (fun U => (senv U).length)
      have hlen : (ob.take L ++ List.replicate (L - ob.length) (tc0ConstCircuit n false)).length = L := by
        rw [List.length_append, List.length_take, List.length_replicate]; omega
      have hpow : B' ^ kb * (B ^ kg * S) = B ^ (eg * kb + kg) * S := by
        dsimp only [B']; rw [← Nat.mul_assoc, ← Nat.pow_mul, ← Nat.pow_add]
      dsimp only [multiTC0CompileSOWit, SOWit.lenTerm]
      refine ⟨hlen, by rw [hlen]; exact numTerm_evalLen_le_pow_here t B hB ρ _ hρ hL,
        fun C hC => ?_, fun x hx => ?_⟩
      · rcases List.mem_append.mp hC with h1 | h2
        · obtain ⟨r1, r2, r3, r4, r5⟩ := hob C (List.mem_of_mem_take h1)
          exact ⟨r1, r2, by omega, by rwa [hpow] at r4, r5⟩
        · obtain ⟨_, rfl⟩ := List.mem_replicate.mp h2
          exact ⟨z1, z2, by omega, Nat.le_trans z4 (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)), z5⟩
      · dsimp only [SOWit.eval, padToLen]
        rw [hEnv.evalTerm_eq hx ρ t, List.map_append, List.map_take, List.map_replicate, z6 x, hevb x hx]
        have hblen : (body.eval ρ (updateEnv (σFn x) Z (g.eval ρ (σFn x)))).length = ob.length := by
          rw [← hevb x hx, List.length_map]
        rw [hblen]
  | numOnes _ X nTerm wTerm =>
      refine ⟨4, nTerm.polyExp + wTerm.polyExp + 1, 5,
        fun n B D S hB hS ρ senv σFn hρ hL hEnv => ?_⟩
      let N := nTerm.evalLen ρ (fun U => (senv U).length)
      let W := wTerm.evalLen ρ (fun U => (senv U).length)
      have hN := numTerm_evalLen_le_pow_here nTerm B hB ρ _ hρ hL
      have hW := numTerm_evalLen_le_pow_here wTerm B hB ρ _ hρ hL
      have hflat_len : ∀ l : List Nat,
          (l.map fun i =>
            let pref := (senv X).take i
            (List.range W).map fun k => composeTC0 (tc0NumOnesBitOuter n pref.length k) n pref).flatten.length =
            l.length * W := by
        intro l; induction l with
        | nil => simp
        | cons i ls ih =>
            simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_map,
              List.length_range, List.length_cons, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      dsimp only [multiTC0CompileSOWit, SOWit.lenTerm, NumTerm.evalLen]
      refine ⟨by rw [hflat_len, List.length_range], ?_, fun C hC => ?_, fun x hx => ?_⟩
      · rw [hflat_len, List.length_range]
        have hpN : 1 ≤ B ^ nTerm.polyExp := Nat.pow_pos (by omega)
        have hN1 : N + 1 ≤ B ^ (nTerm.polyExp + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm]
          exact Nat.le_trans (by omega : N + 1 ≤ 2 * B ^ nTerm.polyExp) (Nat.mul_le_mul_right _ hB)
        rw [show nTerm.polyExp + wTerm.polyExp + 1 = (nTerm.polyExp + 1) + wTerm.polyExp by omega, Nat.pow_add]
        exact Nat.mul_le_mul hN1 hW
      · obtain ⟨row, hrow, hCrow⟩ := List.mem_flatten.mp hC
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hrow
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hCrow
        let pref := (senv X).take i
        have hpref_len : pref.length ≤ B := by
          dsimp only [pref]; rw [List.length_take]; exact Nat.le_trans (Nat.min_le_right _ _) (hL X)
        obtain ⟨o1, o2, o3, o4, o5, _⟩ := tc0NumOnesBitOuter_spec n pref.length k
        obtain ⟨r1, r2, r3, r4, r5, _⟩ := composeTC0_spec (tc0NumOnesBitOuter n pref.length k) n pref
          D 1 S 3 1 (4 * pref.length + 4) o1 o2 o3 o4 o5
          (fun C' hC' => (hEnv.1 X C' (List.mem_of_mem_take hC')).1)
          (fun C' hC' => (hEnv.1 X C' (List.mem_of_mem_take hC')).2.1)
          (fun C' hC' => (hEnv.1 X C' (List.mem_of_mem_take hC')).2.2.1)
          (fun C' hC' => (hEnv.1 X C' (List.mem_of_mem_take hC')).2.2.2.1)
          (fun C' hC' => (hEnv.1 X C' (List.mem_of_mem_take hC')).2.2.2.2)
        refine ⟨r1, r2, by omega, ?_, Nat.le_trans r5 (by decide)⟩
        have hBS : pref.length * S ≤ B * S := Nat.mul_le_mul_right S hpref_len
        have h4m : 4 * pref.length + 4 ≤ 8 * (B * S) := by
          have : 1 ≤ B * S := Nat.mul_pos (by omega) (by omega)
          have : pref.length ≤ B * S := Nat.le_trans hpref_len (Nat.le_mul_of_pos_right B (by omega))
          omega
        have h16 : 9 ≤ B ^ 4 := by
          have : 2 ^ 4 ≤ B ^ 4 := Nat.pow_le_pow_left hB 4; omega
        calc (composeTC0 (tc0NumOnesBitOuter n pref.length k) n pref).gates.length
              ≤ pref.length * S + (4 * pref.length + 4) := r4
          _ ≤ 9 * (B * S) := by omega
          _ ≤ B ^ 4 * (B * S) := Nat.mul_le_mul_right _ h16
          _ = B ^ 5 * S := by rw [← Nat.mul_assoc, ← Nat.pow_succ]
      · dsimp only [SOWit.eval, evalNumOnes]
        rw [hEnv.evalTerm_eq hx ρ nTerm, hEnv.evalTerm_eq hx ρ wTerm, List.map_flatten, List.map_map]
        congr 1
        apply List.map_congr_left; intro i _
        dsimp only [Function.comp_apply]
        rw [List.map_map]
        apply List.map_congr_left; intro k _
        let pref := (senv X).take i
        obtain ⟨o1, o2, o3, o4, o5, o6⟩ := tc0NumOnesBitOuter_spec n pref.length k
        obtain ⟨_, _, _, _, _, r6⟩ := composeTC0_spec (tc0NumOnesBitOuter n pref.length k) n pref
          D 1 S 3 1 (4 * pref.length + 4) o1 o2 o3 o4 o5
          (fun C' hC' => (hEnv.1 X C' (List.mem_of_mem_take hC')).1)
          (fun C' hC' => (hEnv.1 X C' (List.mem_of_mem_take hC')).2.1)
          (fun C' hC' => (hEnv.1 X C' (List.mem_of_mem_take hC')).2.2.1)
          (fun C' hC' => (hEnv.1 X C' (List.mem_of_mem_take hC')).2.2.2.1)
          (fun C' hC' => (hEnv.1 X C' (List.mem_of_mem_take hC')).2.2.2.2)
        dsimp only [Function.comp_apply]
        rw [r6 x hx, o6 x (pref.map (·.eval x)) hx (by simp)]
        have hmap_eq : pref.map (·.eval x) = (σFn x X).take i := by
          dsimp only [pref]; rw [← hEnv.2 x hx X, List.map_take]
        have hlen_eq : pref.length = ((σFn x X).take i).length := by
          rw [← hmap_eq, List.length_map]
        rw [hmap_eq, hlen_eq, countOnesPrefix_take_eq]
  | bfv hT _ => cases hT
  | iterHead hT _ _ _ _ _ _ _ _ => cases hT
  | iterTail hT _ _ _ _ _ _ _ _ _ _ _ => cases hT

/-! ### 1.3: Multi-String `VNC¹ → NC¹` Compilation -/

/-- Multi-string `NC¹` environment invariant: every formula in `fenv U` is well-formed over `n`
inputs, has depth `≤ D` and size `≤ S`, and evaluates on `n`-bit inputs `x` to `σFn x U`. -/
def NC1MultiEnvOk (n D S : Nat) (fenv : Nat → List NC1Formula) (σFn : Word → Nat → Word) : Prop :=
  (∀ U, ∀ f ∈ fenv U, f.WellFormed n ∧ f.depth ≤ D ∧ f.size ≤ S) ∧
  (∀ x : Word, x.length = n → ∀ U, (fenv U).map (·.eval x) = σFn x U)

private theorem NC1MultiEnvOk.len_eq {n D S : Nat} {fenv : Nat → List NC1Formula}
    {σFn : Word → Nat → Word} (h : NC1MultiEnvOk n D S fenv σFn) {x : Word} (hx : x.length = n)
    (U : Nat) : (σFn x U).length = (fenv U).length := by
  rw [← h.2 x hx U, List.length_map]

private theorem NC1MultiEnvOk.evalTerm_eq {n D S : Nat} {fenv : Nat → List NC1Formula}
    {σFn : Word → Nat → Word} (h : NC1MultiEnvOk n D S fenv σFn) {x : Word} (hx : x.length = n)
    (ρ : Nat → Nat) (t : NumTerm) :
    t.eval ρ (σFn x) = t.evalLen ρ (fun U => (fenv U).length) := by
  dsimp only [NumTerm.eval]
  have hfun : (fun U => (σFn x U).length) = (fun U => (fenv U).length) :=
    funext fun U => h.len_eq hx U
  rw [hfun]

/-- Balanced `NC¹` conjunction (`isAnd = true`) or disjunction (`isAnd = false`) tree over `fs`
built via `ac02ToNC1` and `composeNC1`. -/
def nc1CombineList (isAnd : Bool) (fs : List NC1Formula) : NC1Formula :=
  let vars : List (AC02Formula fs.length) := (List.finRange fs.length).map .var
  let outer : AC02Formula fs.length := if isAnd then .andList vars else .orList vars
  composeNC1 (fun idx => fs.getD idx (.const isAnd)) (ac02ToNC1 outer)

private theorem nc1CombineList_spec (n D S : Nat) (hS : 1 ≤ S) (isAnd : Bool) (fs : List NC1Formula)
    (hwf : ∀ f ∈ fs, f.WellFormed n) (hdep : ∀ f ∈ fs, f.depth ≤ D)
    (hsz : ∀ f ∈ fs, f.size ≤ S) :
    let R := nc1CombineList isAnd fs
    R.WellFormed n ∧
    R.depth ≤ D + Nat.log 2 (fs.length + 1) + 1 ∧
    R.size ≤ 2 * (fs.length + 1) * S ∧
    ∀ x : Word, R.eval x = if isAnd then fs.all (·.eval x) else fs.any (·.eval x) := by
  let vars : List (AC02Formula fs.length) := (List.finRange fs.length).map .var
  let outer : AC02Formula fs.length := if isAnd then .andList vars else .orList vars
  have hnox_v : AC02Formula.hasNoXor.allNoXor vars = true :=
    ac02_allNoXor_of_mem vars fun f hf => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; rfl
  have hnox : outer.hasNoXor = true := by
    dsimp only [outer]; cases isAnd <;> simpa [AC02Formula.hasNoXor] using hnox_v
  have hdep_v : AC02Formula.depth.maxDepth vars ≤ 0 :=
    ac02_maxDepth_le_of_mem vars fun f hf => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; exact le_rfl
  have hdep_o : outer.depth ≤ 1 := by
    dsimp only [outer]; cases isAnd <;> simp only [ite_true, ite_false, Bool.false_eq_true, AC02Formula.depth] <;> omega
  have hsz_v : AC02Formula.size.sumSize vars ≤ fs.length := by
    have h1 := ac02_sumSize_le_of_mem (S := 1) vars fun f hf => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; exact le_rfl
    have hlen : vars.length = fs.length := by simp [vars]
    rw [hlen, Nat.mul_one] at h1; exact h1
  have hsz_o : outer.size ≤ fs.length + 1 := by
    dsimp only [outer]; cases isAnd <;> simp only [ite_true, ite_false, Bool.false_eq_true, AC02Formula.size] <;> omega
  obtain ⟨o1, o2, o3, o4⟩ := ac02ToNC1_spec outer hnox
  have hgs_wf : ∀ idx < fs.length, (fs.getD idx (.const isAnd)).WellFormed n := fun idx hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact hwf _ (List.getElem_mem hi)
  have hgs_d : ∀ idx < fs.length, (fs.getD idx (.const isAnd)).depth ≤ D := fun idx hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact hdep _ (List.getElem_mem hi)
  have hgs_s : ∀ idx < fs.length, (fs.getD idx (.const isAnd)).size ≤ S := fun idx hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact hsz _ (List.getElem_mem hi)
  dsimp only [nc1CombineList]
  refine ⟨composeNC1_wellFormed _ hgs_wf _ o1, ?_, ?_, fun x => ?_⟩
  · have h1 := composeNC1_depth_le (fun idx => fs.getD idx (.const isAnd)) fs.length D hgs_d _ o1
    have hlog : Nat.log 2 outer.size ≤ Nat.log 2 (fs.length + 1) := Nat.log_mono_right hsz_o
    have h2 : (ac02ToNC1 outer).depth ≤ Nat.log 2 (fs.length + 1) + 1 :=
      Nat.le_trans o2 (Nat.le_trans (Nat.mul_le_mul hdep_o (Nat.add_le_add_right hlog 1)) (by omega))
    exact Nat.le_trans h1 (by omega)
  · have h1 := composeNC1_size_le (fun idx => fs.getD idx (.const isAnd)) fs.length S hS hgs_s _ o1
    have h2 : (ac02ToNC1 outer).size ≤ 2 * (fs.length + 1) :=
      Nat.le_trans o3 (Nat.mul_le_mul_left 2 hsz_o)
    exact Nat.le_trans h1 (Nat.mul_le_mul_right S h2)
  · have hcomp := composeNC1_eval (fun idx => fs.getD idx (.const isAnd))
      (fs.map (·.eval x)) x (fun idx hi => by
        dsimp only [OracleCircuit.lookup]
        rw [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]) _ o1
    rw [hcomp, o4]
    have hpt : ∀ j : Fin fs.length,
        (AC02Formula.var j).eval (wordAssignment (fs.map (·.eval x))) = (fs[j.val]).eval x := fun j => by
      dsimp only [AC02Formula.eval, wordAssignment, OracleCircuit.lookup]
      rw [List.getElem?_map, List.getElem?_eq_getElem j.isLt, Option.map_some, Option.getD_some]
    cases isAnd
    · simp only [outer, Bool.false_eq_true, ↓reduceIte, AC02Formula.eval, ac02_evalOr_eq_any, vars, List.any_map]
      refine Bool.eq_iff_iff.mpr ?_
      simp only [List.any_eq_true, List.mem_finRange, true_and, Function.comp_apply]
      constructor
      · rintro ⟨j, hj⟩; rw [hpt j] at hj; exact ⟨fs[j.val], List.getElem_mem j.isLt, hj⟩
      · rintro ⟨f, hf, hfe⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
        exact ⟨⟨i, hi⟩, by rw [hpt ⟨i, hi⟩]; exact hfe⟩
    · simp only [outer, ↓reduceIte, AC02Formula.eval, ac02_evalAnd_eq_all, vars, List.all_map]
      refine Bool.eq_iff_iff.mpr ?_
      simp only [List.all_eq_true, List.mem_finRange, true_imp_iff, Function.comp_apply]
      constructor
      · intro hall f hf
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
        have := hall ⟨i, hi⟩; rwa [hpt ⟨i, hi⟩] at this
      · intro hall j; rw [hpt j]; exact hall _ (List.getElem_mem j.isLt)

/-- Compiles a `SigmaB0Form` over a multi-string `NC1Formula` environment `fenv`. -/
def multiNC1CompileForm (ρ : Nat → Nat) (fenv : Nat → List NC1Formula) : SigmaB0Form → NC1Formula
  | .eq t₁ t₂ =>
      .const (decide (t₁.evalLen ρ (fun U => (fenv U).length) =
        t₂.evalLen ρ (fun U => (fenv U).length)))
  | .le t₁ t₂ =>
      .const (decide (t₁.evalLen ρ (fun U => (fenv U).length) ≤
        t₂.evalLen ρ (fun U => (fenv U).length)))
  | .lt t₁ t₂ =>
      .const (decide (t₁.evalLen ρ (fun U => (fenv U).length) <
        t₂.evalLen ρ (fun U => (fenv U).length)))
  | .const b => .const b
  | .mem t U => (fenv U).getD (t.evalLen ρ (fun V => (fenv V).length)) (.const false)
  | .neg φ => .neg (multiNC1CompileForm ρ fenv φ)
  | .and φ ψ => .and (multiNC1CompileForm ρ fenv φ) (multiNC1CompileForm ρ fenv ψ)
  | .or φ ψ => .or (multiNC1CompileForm ρ fenv φ) (multiNC1CompileForm ρ fenv ψ)
  | .bAll x b φ =>
      let bound := b.evalLen ρ (fun U => (fenv U).length)
      nc1CombineList true ((List.range bound).map fun k => multiNC1CompileForm (updateEnv ρ x k) fenv φ)
  | .bEx x b φ =>
      let bound := b.evalLen ρ (fun U => (fenv U).length)
      nc1CombineList false ((List.range bound).map fun k => multiNC1CompileForm (updateEnv ρ x k) fenv φ)

/-- Exact specification of `multiNC1CompileForm`: `O(log n)` depth increment, polynomial size
multiplier, and exact semantic agreement with `satSigmaB0`. -/
theorem multiNC1CompileForm_spec (φ : SigmaB0Form) :
    ∃ (cF dF kF : Nat), ∀ (n eB D S : Nat) (_he : 1 ≤ eB) (_hS : 1 ≤ S)
      (ρ : Nat → Nat) (fenv : Nat → List NC1Formula) (σFn : Word → Nat → Word),
      (∀ y, ρ y ≤ (n + 2) ^ eB) → (∀ U, (fenv U).length ≤ (n + 2) ^ eB) →
      NC1MultiEnvOk n D S fenv σFn →
      let r := multiNC1CompileForm ρ fenv φ
      r.WellFormed n ∧
      r.depth ≤ D + cF * eB * (Nat.log 2 (n + 2) + 1) + dF ∧
      r.size ≤ (n + 2) ^ (eB * kF) * S ∧
      ∀ x : Word, x.length = n → r.eval x = satSigmaB0 ρ (σFn x) φ := by
  induction φ with
  | eq t₁ t₂ | le t₁ t₂ | lt t₁ t₂ | const b =>
      refine ⟨0, 0, 0, fun n eB D S _ hS ρ fenv σFn _ _ hEnv => ?_⟩
      dsimp only [multiNC1CompileForm]
      refine ⟨rfl, Nat.zero_le _, by simp [NC1Formula.size]; exact hS, fun x hx => ?_⟩
      dsimp only [NC1Formula.eval, satSigmaB0]
      try rw [hEnv.evalTerm_eq hx ρ t₁, hEnv.evalTerm_eq hx ρ t₂]
  | mem t U =>
      refine ⟨0, 0, 0, fun n eB D S _ hS ρ fenv σFn _ _ hEnv => ?_⟩
      dsimp only [multiNC1CompileForm]
      let idx := t.evalLen ρ (fun V => (fenv V).length)
      by_cases hlt : idx < (fenv U).length
      · have hmem : (fenv U).getD idx (.const false) ∈ fenv U := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          exact List.getElem_mem _
        obtain ⟨h1, h2, h3⟩ := hEnv.1 U _ hmem
        refine ⟨h1, Nat.le_trans h2 (by omega), by simpa using h3, fun x hx => ?_⟩
        dsimp only [satSigmaB0]
        rw [hEnv.evalTerm_eq hx ρ t, ← hEnv.2 x hx U]
        dsimp only [OracleCircuit.lookup]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
          List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
      · have hgd : (fenv U).getD idx (.const false) = .const false := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        rw [hgd]
        refine ⟨rfl, Nat.zero_le _, by simp [NC1Formula.size]; exact hS, fun x hx => ?_⟩
        dsimp only [NC1Formula.eval, satSigmaB0]
        rw [hEnv.evalTerm_eq hx ρ t, ← hEnv.2 x hx U]
        dsimp only [OracleCircuit.lookup]
        rw [List.getElem?_eq_none (by simp; omega)]; rfl
  | neg φ ih =>
      obtain ⟨c₁, d₁, k₁, h₁⟩ := ih
      refine ⟨c₁, d₁, k₁ + 1, fun n eB D S he hS ρ fenv σFn hρ hL hEnv => ?_⟩
      obtain ⟨h1, h2, h3, h4⟩ := h₁ n eB D S he hS ρ fenv σFn hρ hL hEnv
      have hB2 : 2 ≤ (n + 2) ^ eB := Nat.le_trans (by omega) (Nat.le_self_pow (by omega) (n + 2))
      have hp : 1 ≤ (n + 2) ^ (eB * k₁) * S := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      dsimp only [multiNC1CompileForm]
      refine ⟨h1, h2, ?_, fun x hx => by dsimp only [NC1Formula.eval, satSigmaB0]; rw [h4 x hx]⟩
      dsimp only [NC1Formula.size]
      calc 1 + (multiNC1CompileForm ρ fenv φ).size ≤ 2 * ((n + 2) ^ (eB * k₁) * S) := by omega
        _ ≤ (n + 2) ^ eB * ((n + 2) ^ (eB * k₁) * S) := Nat.mul_le_mul_right _ hB2
        _ = (n + 2) ^ (eB * (k₁ + 1)) * S := by
            rw [← Nat.mul_assoc, ← Nat.pow_add]; congr 2; rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
  | and φ ψ ih₁ ih₂ =>
      obtain ⟨c₁, d₁, k₁, h₁⟩ := ih₁
      obtain ⟨c₂, d₂, k₂, h₂⟩ := ih₂
      refine ⟨max c₁ c₂, max d₁ d₂ + 1, max k₁ k₂ + 2, fun n eB D S he hS ρ fenv σFn hρ hL hEnv => ?_⟩
      obtain ⟨a1, a2, a3, a4⟩ := h₁ n eB D S he hS ρ fenv σFn hρ hL hEnv
      obtain ⟨b1, b2, b3, b4⟩ := h₂ n eB D S he hS ρ fenv σFn hρ hL hEnv
      have hB2 : 2 ≤ (n + 2) ^ eB := Nat.le_trans (by omega) (Nat.le_self_pow (by omega) (n + 2))
      let m := max k₁ k₂
      have hm1 : (n + 2) ^ (eB * k₁) * S ≤ (n + 2) ^ (eB * m) * S :=
        Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left eB (Nat.le_max_left _ _)))
      have hm2 : (n + 2) ^ (eB * k₂) * S ≤ (n + 2) ^ (eB * m) * S :=
        Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left eB (Nat.le_max_right _ _)))
      have hp : 1 ≤ (n + 2) ^ (eB * m) * S := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      have h4B : 4 ≤ (n + 2) ^ (eB * 2) := by
        rw [Nat.pow_mul, Nat.pow_two]; exact Nat.mul_le_mul hB2 hB2
      dsimp only [multiNC1CompileForm]
      refine ⟨by simp only [NC1Formula.WellFormed, NC1Formula.valid, Bool.and_eq_true]; exact ⟨a1, b1⟩,
        ?_, ?_, fun x hx => by dsimp only [NC1Formula.eval, satSigmaB0]; rw [a4 x hx, b4 x hx]⟩
      · dsimp only [NC1Formula.depth]
        have hc1 := Nat.mul_le_mul_right (Nat.log 2 (n + 2) + 1) (Nat.mul_le_mul_right eB (Nat.le_max_left c₁ c₂))
        have hc2 := Nat.mul_le_mul_right (Nat.log 2 (n + 2) + 1) (Nat.mul_le_mul_right eB (Nat.le_max_right c₁ c₂))
        omega
      · dsimp only [NC1Formula.size]
        calc 1 + (multiNC1CompileForm ρ fenv φ).size + (multiNC1CompileForm ρ fenv ψ).size
              ≤ 4 * ((n + 2) ^ (eB * m) * S) := by omega
          _ ≤ (n + 2) ^ (eB * 2) * ((n + 2) ^ (eB * m) * S) := Nat.mul_le_mul_right _ h4B
          _ = (n + 2) ^ (eB * (m + 2)) * S := by
              rw [← Nat.mul_assoc, ← Nat.pow_add]; congr 2; rw [Nat.mul_add, Nat.add_comm]
  | or φ ψ ih₁ ih₂ =>
      obtain ⟨c₁, d₁, k₁, h₁⟩ := ih₁
      obtain ⟨c₂, d₂, k₂, h₂⟩ := ih₂
      refine ⟨max c₁ c₂, max d₁ d₂ + 1, max k₁ k₂ + 2, fun n eB D S he hS ρ fenv σFn hρ hL hEnv => ?_⟩
      obtain ⟨a1, a2, a3, a4⟩ := h₁ n eB D S he hS ρ fenv σFn hρ hL hEnv
      obtain ⟨b1, b2, b3, b4⟩ := h₂ n eB D S he hS ρ fenv σFn hρ hL hEnv
      have hB2 : 2 ≤ (n + 2) ^ eB := Nat.le_trans (by omega) (Nat.le_self_pow (by omega) (n + 2))
      let m := max k₁ k₂
      have hm1 : (n + 2) ^ (eB * k₁) * S ≤ (n + 2) ^ (eB * m) * S :=
        Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left eB (Nat.le_max_left _ _)))
      have hm2 : (n + 2) ^ (eB * k₂) * S ≤ (n + 2) ^ (eB * m) * S :=
        Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left eB (Nat.le_max_right _ _)))
      have hp : 1 ≤ (n + 2) ^ (eB * m) * S := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      have h4B : 4 ≤ (n + 2) ^ (eB * 2) := by
        rw [Nat.pow_mul, Nat.pow_two]; exact Nat.mul_le_mul hB2 hB2
      dsimp only [multiNC1CompileForm]
      refine ⟨by simp only [NC1Formula.WellFormed, NC1Formula.valid, Bool.and_eq_true]; exact ⟨a1, b1⟩,
        ?_, ?_, fun x hx => by dsimp only [NC1Formula.eval, satSigmaB0]; rw [a4 x hx, b4 x hx]⟩
      · dsimp only [NC1Formula.depth]
        have hc1 := Nat.mul_le_mul_right (Nat.log 2 (n + 2) + 1) (Nat.mul_le_mul_right eB (Nat.le_max_left c₁ c₂))
        have hc2 := Nat.mul_le_mul_right (Nat.log 2 (n + 2) + 1) (Nat.mul_le_mul_right eB (Nat.le_max_right c₁ c₂))
        omega
      · dsimp only [NC1Formula.size]
        calc 1 + (multiNC1CompileForm ρ fenv φ).size + (multiNC1CompileForm ρ fenv ψ).size
              ≤ 4 * ((n + 2) ^ (eB * m) * S) := by omega
          _ ≤ (n + 2) ^ (eB * 2) * ((n + 2) ^ (eB * m) * S) := Nat.mul_le_mul_right _ h4B
          _ = (n + 2) ^ (eB * (m + 2)) * S := by
              rw [← Nat.mul_assoc, ← Nat.pow_add]; congr 2; rw [Nat.mul_add, Nat.add_comm]
  | bAll x b φ ih =>
      obtain ⟨c₁, d₁, k₁, h₁⟩ := ih
      let eb := b.polyExp
      refine ⟨c₁ * eb + eb + 1, d₁ + 1, eb * k₁ + eb + 2,
        fun n eB D S he hS ρ fenv σFn hρ hL hEnv => ?_⟩
      let B := (n + 2) ^ eB
      have hB2 : 2 ≤ B := Nat.le_trans (by omega) (Nat.le_self_pow (by omega) (n + 2))
      let bound := b.evalLen ρ (fun U => (fenv U).length)
      have hbound : bound ≤ (n + 2) ^ (eB * eb) := by
        rw [Nat.pow_mul]; exact numTerm_evalLen_le_pow_here b B hB2 ρ _ hρ hL
      have heB' : 1 ≤ eB * eb := Nat.mul_pos he b.polyExp_pos
      have hBB' : (n + 2) ^ eB ≤ (n + 2) ^ (eB * eb) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right eB b.polyExp_pos)
      let fs := (List.range bound).map fun k => multiNC1CompileForm (updateEnv ρ x k) fenv φ
      let D₁ := D + c₁ * (eB * eb) * (Nat.log 2 (n + 2) + 1) + d₁
      let S₁ := (n + 2) ^ (eB * eb * k₁) * S
      have hS₁_pos : 1 ≤ S₁ := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      have hmem : ∀ f ∈ fs, f.WellFormed n ∧ f.depth ≤ D₁ ∧ f.size ≤ S₁ := by
        intro f hf
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hf
        have hklt : k < bound := List.mem_range.mp hk
        have hρ' : ∀ y, updateEnv ρ x k y ≤ (n + 2) ^ (eB * eb) := fun y => by
          by_cases hy : y = x
          · subst hy; rw [updateEnv_same]; omega
          · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB'
        obtain ⟨r1, r2, r3, _⟩ := h₁ n (eB * eb) D S heB' hS _ fenv σFn hρ'
          (fun U => Nat.le_trans (hL U) hBB') hEnv
        exact ⟨r1, r2, r3⟩
      obtain ⟨r1, r2, r3, r4⟩ := nc1CombineList_spec n D₁ S₁ hS₁_pos true fs
        (fun f hf => (hmem f hf).1) (fun f hf => (hmem f hf).2.1) (fun f hf => (hmem f hf).2.2)
      dsimp only [multiNC1CompileForm]
      refine ⟨r1, ?_, ?_, fun xw hxw => ?_⟩
      · have hlen : fs.length = bound := by simp [fs]
        have hb1 : bound + 1 ≤ (n + 2) ^ (eB * eb + eB) := by
          have hp : 1 ≤ (n + 2) ^ (eB * eb) := Nat.pow_pos (by omega)
          calc bound + 1 ≤ 2 * (n + 2) ^ (eB * eb) := by omega
            _ ≤ B * (n + 2) ^ (eB * eb) := Nat.mul_le_mul_right _ hB2
            _ = (n + 2) ^ (eB * eb + eB) := by dsimp only [B]; rw [Nat.mul_comm, ← Nat.pow_add]
        have hlog : Nat.log 2 (fs.length + 1) ≤ (eB * eb + eB) * (Nat.log 2 (n + 2) + 1) := by
          rw [hlen]; exact Nat.le_trans (Nat.log_mono_right hb1) (nat_log2_pow_le_here (n + 2) _)
        have hdist : (c₁ * eb + eb + 1) * eB * (Nat.log 2 (n + 2) + 1) =
            c₁ * (eB * eb) * (Nat.log 2 (n + 2) + 1) + (eB * eb + eB) * (Nat.log 2 (n + 2) + 1) := by
          simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
          rw [Nat.mul_left_comm eb eB, Nat.add_assoc]
        exact Nat.le_trans r2 (by dsimp only [D₁]; omega)
      · have hlen : fs.length = bound := by simp [fs]
        have hp : 1 ≤ (n + 2) ^ (eB * eb) := Nat.pow_pos (by omega)
        have h4 : 4 ≤ (n + 2) ^ (eB * 2) := by rw [Nat.pow_mul, Nat.pow_two]; exact Nat.mul_le_mul hB2 hB2
        have hfac : 2 * (fs.length + 1) ≤ (n + 2) ^ (eB * (eb + 2)) := by
          rw [hlen]
          calc 2 * (bound + 1) ≤ 4 * (n + 2) ^ (eB * eb) := by omega
            _ ≤ (n + 2) ^ (eB * 2) * (n + 2) ^ (eB * eb) := Nat.mul_le_mul_right _ h4
            _ = (n + 2) ^ (eB * (eb + 2)) := by rw [← Nat.pow_add, Nat.mul_add]; congr 1; omega
        calc (nc1CombineList true fs).size ≤ 2 * (fs.length + 1) * S₁ := r3
          _ ≤ (n + 2) ^ (eB * (eb + 2)) * ((n + 2) ^ (eB * eb * k₁) * S) := Nat.mul_le_mul_right S₁ hfac
          _ = (n + 2) ^ (eB * (eb * k₁ + eb + 2)) * S := by
              rw [← Nat.mul_assoc, ← Nat.pow_add]; congr 2
              simp only [Nat.mul_add, Nat.mul_assoc]; omega
      · dsimp only [satSigmaB0]
        rw [r4 xw, hEnv.evalTerm_eq hxw ρ b]
        simp only [fs, ite_true, List.all_map]
        refine Bool.eq_iff_iff.mpr ?_
        simp only [List.all_eq_true, List.mem_range, Function.comp_apply]
        refine forall₂_congr fun k hk => ?_
        have hρ' : ∀ y, updateEnv ρ x k y ≤ (n + 2) ^ (eB * eb) := fun y => by
          by_cases hy : y = x
          · subst hy; rw [updateEnv_same]; omega
          · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB'
        rw [(h₁ n (eB * eb) D S heB' hS _ fenv σFn hρ' (fun U => Nat.le_trans (hL U) hBB') hEnv).2.2.2 xw hxw]
  | bEx x b φ ih =>
      obtain ⟨c₁, d₁, k₁, h₁⟩ := ih
      let eb := b.polyExp
      refine ⟨c₁ * eb + eb + 1, d₁ + 1, eb * k₁ + eb + 2,
        fun n eB D S he hS ρ fenv σFn hρ hL hEnv => ?_⟩
      let B := (n + 2) ^ eB
      have hB2 : 2 ≤ B := Nat.le_trans (by omega) (Nat.le_self_pow (by omega) (n + 2))
      let bound := b.evalLen ρ (fun U => (fenv U).length)
      have hbound : bound ≤ (n + 2) ^ (eB * eb) := by
        rw [Nat.pow_mul]; exact numTerm_evalLen_le_pow_here b B hB2 ρ _ hρ hL
      have heB' : 1 ≤ eB * eb := Nat.mul_pos he b.polyExp_pos
      have hBB' : (n + 2) ^ eB ≤ (n + 2) ^ (eB * eb) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right eB b.polyExp_pos)
      let fs := (List.range bound).map fun k => multiNC1CompileForm (updateEnv ρ x k) fenv φ
      let D₁ := D + c₁ * (eB * eb) * (Nat.log 2 (n + 2) + 1) + d₁
      let S₁ := (n + 2) ^ (eB * eb * k₁) * S
      have hS₁_pos : 1 ≤ S₁ := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      have hmem : ∀ f ∈ fs, f.WellFormed n ∧ f.depth ≤ D₁ ∧ f.size ≤ S₁ := by
        intro f hf
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hf
        have hklt : k < bound := List.mem_range.mp hk
        have hρ' : ∀ y, updateEnv ρ x k y ≤ (n + 2) ^ (eB * eb) := fun y => by
          by_cases hy : y = x
          · subst hy; rw [updateEnv_same]; omega
          · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB'
        obtain ⟨r1, r2, r3, _⟩ := h₁ n (eB * eb) D S heB' hS _ fenv σFn hρ'
          (fun U => Nat.le_trans (hL U) hBB') hEnv
        exact ⟨r1, r2, r3⟩
      obtain ⟨r1, r2, r3, r4⟩ := nc1CombineList_spec n D₁ S₁ hS₁_pos false fs
        (fun f hf => (hmem f hf).1) (fun f hf => (hmem f hf).2.1) (fun f hf => (hmem f hf).2.2)
      dsimp only [multiNC1CompileForm]
      refine ⟨r1, ?_, ?_, fun xw hxw => ?_⟩
      · have hlen : fs.length = bound := by simp [fs]
        have hb1 : bound + 1 ≤ (n + 2) ^ (eB * eb + eB) := by
          have hp : 1 ≤ (n + 2) ^ (eB * eb) := Nat.pow_pos (by omega)
          calc bound + 1 ≤ 2 * (n + 2) ^ (eB * eb) := by omega
            _ ≤ B * (n + 2) ^ (eB * eb) := Nat.mul_le_mul_right _ hB2
            _ = (n + 2) ^ (eB * eb + eB) := by dsimp only [B]; rw [Nat.mul_comm, ← Nat.pow_add]
        have hlog : Nat.log 2 (fs.length + 1) ≤ (eB * eb + eB) * (Nat.log 2 (n + 2) + 1) := by
          rw [hlen]; exact Nat.le_trans (Nat.log_mono_right hb1) (nat_log2_pow_le_here (n + 2) _)
        have hdist : (c₁ * eb + eb + 1) * eB * (Nat.log 2 (n + 2) + 1) =
            c₁ * (eB * eb) * (Nat.log 2 (n + 2) + 1) + (eB * eb + eB) * (Nat.log 2 (n + 2) + 1) := by
          simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
          rw [Nat.mul_left_comm eb eB, Nat.add_assoc]
        exact Nat.le_trans r2 (by dsimp only [D₁]; omega)
      · have hlen : fs.length = bound := by simp [fs]
        have hp : 1 ≤ (n + 2) ^ (eB * eb) := Nat.pow_pos (by omega)
        have h4 : 4 ≤ (n + 2) ^ (eB * 2) := by rw [Nat.pow_mul, Nat.pow_two]; exact Nat.mul_le_mul hB2 hB2
        have hfac : 2 * (fs.length + 1) ≤ (n + 2) ^ (eB * (eb + 2)) := by
          rw [hlen]
          calc 2 * (bound + 1) ≤ 4 * (n + 2) ^ (eB * eb) := by omega
            _ ≤ (n + 2) ^ (eB * 2) * (n + 2) ^ (eB * eb) := Nat.mul_le_mul_right _ h4
            _ = (n + 2) ^ (eB * (eb + 2)) := by rw [← Nat.pow_add, Nat.mul_add]; congr 1; omega
        calc (nc1CombineList false fs).size ≤ 2 * (fs.length + 1) * S₁ := r3
          _ ≤ (n + 2) ^ (eB * (eb + 2)) * ((n + 2) ^ (eB * eb * k₁) * S) := Nat.mul_le_mul_right S₁ hfac
          _ = (n + 2) ^ (eB * (eb * k₁ + eb + 2)) * S := by
              rw [← Nat.mul_assoc, ← Nat.pow_add]; congr 2
              simp only [Nat.mul_add, Nat.mul_assoc]; omega
      · dsimp only [satSigmaB0]
        rw [r4 xw, hEnv.evalTerm_eq hxw ρ b]
        simp only [fs, Bool.false_eq_true, ↓reduceIte, List.any_map]
        refine Bool.eq_iff_iff.mpr ?_
        simp only [List.any_eq_true, List.mem_range, Function.comp_apply]
        refine exists_congr fun k => and_congr_right fun hk => ?_
        have hρ' : ∀ y, updateEnv ρ x k y ≤ (n + 2) ^ (eB * eb) := fun y => by
          by_cases hy : y = x
          · subst hy; rw [updateEnv_same]; omega
          · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB'
        rw [(h₁ n (eB * eb) D S heB' hS _ fenv σFn hρ' (fun U => Nat.le_trans (hL U) hBB') hEnv).2.2.2 xw hxw]

/-- Fixed 10-input `NC1Formula` template realizing `bfvGateEval`. -/
def nc1BfvGateOuter : NC1Formula :=
  let g0 := NC1Formula.input 0; let g1 := NC1Formula.input 1; let g2 := NC1Formula.input 2
  let c0 := NC1Formula.input 3; let c1 := NC1Formula.input 4; let c2 := NC1Formula.input 5
  let c3 := NC1Formula.input 6; let c4 := NC1Formula.input 7; let c5 := NC1Formula.input 8
  let c6 := NC1Formula.input 9
  let xF (a b : NC1Formula) : NC1Formula := .or (.and a (.neg b)) (.and (.neg a) b)
  let mF (a b c : NC1Formula) : NC1Formula := .or (.and a b) (.and (xF a b) c)
  let lo0 := nc1Mux g0 (.or c0 c1) (.and c0 c1)
  let lo1 := nc1Mux g0 (xF c0 c1) (.neg c0)
  let lo := nc1Mux g1 lo1 lo0
  let s1 := xF (xF c0 c1) c2
  let m1 := mF c4 c5 c6
  let hi0 := nc1Mux g0 (mF s1 m1 c3) (xF (xF s1 m1) c3)
  let hi1 := nc1Mux g0 (.const false) c0
  let hi := nc1Mux g1 hi1 hi0
  nc1Mux g2 hi lo

private theorem nc1BfvGateOuter_spec :
    nc1BfvGateOuter.WellFormed 10 ∧
    nc1BfvGateOuter.depth ≤ 14 ∧
    nc1BfvGateOuter.size ≤ 512 ∧
    ∀ (x : Word),
      nc1BfvGateOuter.eval x =
        bfvGateEval (OracleCircuit.lookup x 0) (OracleCircuit.lookup x 1)
          (OracleCircuit.lookup x 2) (OracleCircuit.lookup x 3) (OracleCircuit.lookup x 4)
          (OracleCircuit.lookup x 5) (OracleCircuit.lookup x 6) (OracleCircuit.lookup x 7)
          (OracleCircuit.lookup x 8) (OracleCircuit.lookup x 9) := by
  refine ⟨rfl, by decide, by decide, fun x => ?_⟩
  dsimp only [nc1BfvGateOuter, nc1Mux, NC1Formula.eval, bfvGateEval]
  cases OracleCircuit.lookup x 2 <;> cases OracleCircuit.lookup x 1 <;> cases OracleCircuit.lookup x 0 <;>
    cases OracleCircuit.lookup x 3 <;> cases OracleCircuit.lookup x 4 <;>
    cases OracleCircuit.lookup x 5 <;> cases OracleCircuit.lookup x 6 <;>
    cases OracleCircuit.lookup x 7 <;> cases OracleCircuit.lookup x 8 <;>
    cases OracleCircuit.lookup x 9 <;> rfl

/-- Instantiates `nc1BfvGateOuter` on 10 arbitrary `NC1Formula` subtrees via `composeNC1`. -/
def multiNC1BfvGate (g0 g1 g2 c0 c1 c2 c3 c4 c5 c6 : NC1Formula) : NC1Formula :=
  composeNC1 (fun idx => [g0, g1, g2, c0, c1, c2, c3, c4, c5, c6].getD idx (.const false))
    nc1BfvGateOuter

private theorem multiNC1BfvGate_spec (n D S : Nat) (hS : 1 ≤ S)
    (g0 g1 g2 c0 c1 c2 c3 c4 c5 c6 : NC1Formula)
    (hAll : ∀ f ∈ [g0, g1, g2, c0, c1, c2, c3, c4, c5, c6],
      f.WellFormed n ∧ f.depth ≤ D ∧ f.size ≤ S) :
    let r := multiNC1BfvGate g0 g1 g2 c0 c1 c2 c3 c4 c5 c6
    r.WellFormed n ∧ r.depth ≤ D + 14 ∧ r.size ≤ 512 * S ∧
    ∀ x : Word, r.eval x =
      bfvGateEval (g0.eval x) (g1.eval x) (g2.eval x)
        (c0.eval x) (c1.eval x) (c2.eval x) (c3.eval x) (c4.eval x) (c5.eval x) (c6.eval x) := by
  obtain ⟨o1, o2, o3, o4⟩ := nc1BfvGateOuter_spec
  let xs := [g0, g1, g2, c0, c1, c2, c3, c4, c5, c6]
  have hxs_len : xs.length = 10 := rfl
  have hgs : ∀ idx < 10, (xs.getD idx (.const false)).WellFormed n ∧
      (xs.getD idx (.const false)).depth ≤ D ∧ (xs.getD idx (.const false)).size ≤ S := fun idx hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hxs_len]; exact hi), Option.getD_some]
    exact hAll _ (List.getElem_mem _)
  dsimp only [multiNC1BfvGate]
  refine ⟨composeNC1_wellFormed _ (fun i hi => (hgs i hi).1) _ o1,
    Nat.le_trans
      (composeNC1_depth_le (fun idx => xs.getD idx (.const false)) 10 D (fun i hi => (hgs i hi).2.1) _ o1)
      (by omega),
    Nat.le_trans (composeNC1_size_le _ 10 S hS (fun i hi => (hgs i hi).2.2) _ o1) (Nat.mul_le_mul_right S o3),
    fun x => ?_⟩
  have hcomp := composeNC1_eval (fun idx => xs.getD idx (.const false)) (xs.map (·.eval x)) x
    (fun idx hi => by
      dsimp only [OracleCircuit.lookup]
      rw [List.getElem?_map, List.getElem?_eq_getElem (by rw [hxs_len]; exact hi), Option.map_some,
        Option.getD_some, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [hxs_len]; exact hi), Option.getD_some]) _ o1
  rw [hcomp, o4]; rfl

/-- Unfolds a `BFVSpec` tree node `m` over `rem` binary-tree levels into `W` `NC1Formula` trees. -/
def multiNC1BFVNode (spec : BFVSpec) (ρ : Nat → Nat) (fenv : Nat → List NC1Formula) (a W : Nat) :
    Nat → Nat → List NC1Formula
  | 0, m =>
      if a ≤ m then
        (List.range W).map fun j =>
          multiNC1CompileForm (updateEnv (updateEnv ρ spec.mVar m) spec.jVar j) fenv spec.leaf
      else List.replicate W (.const false)
  | rem + 1, m =>
      if a ≤ m then
        (List.range W).map fun j =>
          multiNC1CompileForm (updateEnv (updateEnv ρ spec.mVar m) spec.jVar j) fenv spec.leaf
      else if 0 < m then
        let left := multiNC1BFVNode spec ρ fenv a W rem (2 * m)
        let right := multiNC1BFVNode spec ρ fenv a W rem (2 * m + 1)
        let child := left ++ right
        (List.range W).map fun j =>
          let ρ' := updateEnv (updateEnv ρ spec.mVar m) spec.jVar j
          let tapF (r : Fin 7) : NC1Formula :=
            match (List.range (2 * W)).find? (fun d =>
              satArithOnly (updateEnv ρ' spec.dVar d) (fun U => (fenv U).length) (spec.sel r)) with
            | none => .const false
            | some d => child.getD d (.const false)
          multiNC1BfvGate
            (multiNC1CompileForm ρ' fenv spec.g0) (multiNC1CompileForm ρ' fenv spec.g1)
            (multiNC1CompileForm ρ' fenv spec.g2)
            (tapF 0) (tapF 1) (tapF 2) (tapF 3) (tapF 4) (tapF 5) (tapF 6)
      else List.replicate W (.const false)

/-- Compiles a `BFVSpec` over a multi-string `NC1Formula` environment `fenv`. -/
def multiNC1CompileBFV (spec : BFVSpec) (ρ : Nat → Nat) (fenv : Nat → List NC1Formula) :
    List NC1Formula :=
  let a := spec.aTerm.evalLen ρ (fun U => (fenv U).length)
  let W := spec.wTerm.evalLen ρ (fun U => (fenv U).length)
  let H := Nat.log 2 a + 1
  ((List.range (2 * a)).map fun m => multiNC1BFVNode spec ρ fenv a W H m).flatten

private theorem multiNC1BFVNode_length (spec : BFVSpec) (ρ : Nat → Nat)
    (fenv : Nat → List NC1Formula) (a W : Nat) :
    ∀ rem m : Nat, (multiNC1BFVNode spec ρ fenv a W rem m).length = W
  | 0, m => by dsimp only [multiNC1BFVNode]; split_ifs <;> simp
  | _ + 1, m => by dsimp only [multiNC1BFVNode]; split_ifs <;> simp

/-- Exact specification of `multiNC1CompileBFV`: `O(log n)` depth, polynomial size, and exact
agreement with `evalBFV spec ρ (σFn x)`. -/
theorem multiNC1CompileBFV_spec (spec : BFVSpec) :
    ∃ (cB dB lB kB : Nat), ∀ (n eB D S : Nat) (_he : 1 ≤ eB) (_hS : 1 ≤ S)
      (ρ : Nat → Nat) (fenv : Nat → List NC1Formula) (σFn : Word → Nat → Word),
      (∀ y, ρ y ≤ (n + 2) ^ eB) → (∀ U, (fenv U).length ≤ (n + 2) ^ eB) →
      NC1MultiEnvOk n D S fenv σFn →
      let outs := multiNC1CompileBFV spec ρ fenv
      outs.length = spec.lenTerm.evalLen ρ (fun U => (fenv U).length) ∧
      outs.length ≤ (n + 2) ^ (eB * lB) ∧
      (∀ f ∈ outs, f.WellFormed n ∧
        f.depth ≤ D + cB * eB * (Nat.log 2 (n + 2) + 1) + dB ∧
        f.size ≤ (n + 2) ^ (eB * kB) * S) ∧
      ∀ x : Word, x.length = n → outs.map (·.eval x) = evalBFV spec ρ (σFn x) := by
  obtain ⟨cL, dL, kL, hL_f⟩ := multiNC1CompileForm_spec spec.leaf
  obtain ⟨c0, d0, k0, h0_f⟩ := multiNC1CompileForm_spec spec.g0
  obtain ⟨c1, d1, k1, h1_f⟩ := multiNC1CompileForm_spec spec.g1
  obtain ⟨c2, d2, k2, h2_f⟩ := multiNC1CompileForm_spec spec.g2
  let eA := spec.aTerm.polyExp
  let eW := spec.wTerm.polyExp
  let eM := max (eA + 1) eW
  let cG := max cL (max c0 (max c1 c2))
  let dG := max dL (max d0 (max d1 d2))
  let kG := max kL (max k0 (max k1 k2))
  refine ⟨cG * eM + 14 * eA, dG + 14, eA + eW + 1, eM * kG + 9 * eA + 18,
    fun n eB D S he hS ρ fenv σFn hρ hL hEnv => ?_⟩
  let B := (n + 2) ^ eB
  have hB2 : 2 ≤ B := Nat.le_trans (by omega) (Nat.le_self_pow (by omega) (n + 2))
  let a := spec.aTerm.evalLen ρ (fun U => (fenv U).length)
  let W := spec.wTerm.evalLen ρ (fun U => (fenv U).length)
  let H := Nat.log 2 a + 1
  have ha_le : a ≤ (n + 2) ^ (eB * eA) := by
    rw [Nat.pow_mul]; exact numTerm_evalLen_le_pow_here spec.aTerm B hB2 ρ _ hρ hL
  have hW_le : W ≤ (n + 2) ^ (eB * eW) := by
    rw [Nat.pow_mul]; exact numTerm_evalLen_le_pow_here spec.wTerm B hB2 ρ _ hρ hL
  have h2a_le : 2 * a ≤ (n + 2) ^ (eB * (eA + 1)) := by
    calc 2 * a ≤ B * (n + 2) ^ (eB * eA) := Nat.mul_le_mul hB2 ha_le
      _ = (n + 2) ^ (eB * (eA + 1)) := by
          dsimp only [B]; rw [← Nat.pow_add, Nat.mul_add, Nat.mul_one]; congr 1; omega
  have heM_pos : 1 ≤ eM := by dsimp only [eM]; omega
  have heBM : 1 ≤ eB * eM := Nat.mul_pos he heM_pos
  have hBBM : (n + 2) ^ eB ≤ (n + 2) ^ (eB * eM) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right eB heM_pos)
  have h2aM : 2 * a ≤ (n + 2) ^ (eB * eM) :=
    Nat.le_trans h2a_le (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left eB (Nat.le_max_left _ _)))
  have hWM : W ≤ (n + 2) ^ (eB * eM) :=
    Nat.le_trans hW_le (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left eB (Nat.le_max_right _ _)))
  have hρmj : ∀ m j, m < 2 * a → j < W →
      ∀ y, updateEnv (updateEnv ρ spec.mVar m) spec.jVar j y ≤ (n + 2) ^ (eB * eM) := by
    intro m j hm hj y
    by_cases hyj : y = spec.jVar
    · subst hyj; rw [updateEnv_same]; omega
    · rw [updateEnv_ne _ _ hyj]
      by_cases hym : y = spec.mVar
      · subst hym; rw [updateEnv_same]; omega
      · rw [updateEnv_ne _ _ hym]; exact Nat.le_trans (hρ y) hBBM
  have hL_M : ∀ U, (fenv U).length ≤ (n + 2) ^ (eB * eM) := fun U => Nat.le_trans (hL U) hBBM
  let Dg := D + cG * (eB * eM) * (Nat.log 2 (n + 2) + 1) + dG
  let Sg := (n + 2) ^ (eB * eM * kG) * S
  have hSg_pos : 1 ≤ Sg := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  have hleaf_ok : ∀ m j, m < 2 * a → j < W →
      let ρ' := updateEnv (updateEnv ρ spec.mVar m) spec.jVar j
      let r := multiNC1CompileForm ρ' fenv spec.leaf
      r.WellFormed n ∧ r.depth ≤ Dg ∧ r.size ≤ Sg ∧
      ∀ x : Word, x.length = n → r.eval x = satSigmaB0 ρ' (σFn x) spec.leaf := fun m j hm hj => by
    obtain ⟨r1, r2, r3, r4⟩ := hL_f n (eB * eM) D S heBM hS _ fenv σFn (hρmj m j hm hj) hL_M hEnv
    have hc := Nat.mul_le_mul_right (Nat.log 2 (n + 2) + 1)
      (Nat.mul_le_mul_right (eB * eM) (show cL ≤ cG by dsimp only [cG]; omega))
    have hk := Nat.pow_le_pow_right (n := n + 2) (by omega)
      (Nat.mul_le_mul_left (eB * eM) (show kL ≤ kG by dsimp only [kG]; omega))
    exact ⟨r1, by dsimp only [Dg, dG]; omega, Nat.le_trans r3 (Nat.mul_le_mul_right S hk), r4⟩
  have hg_ok : ∀ m j, m < 2 * a → j < W →
      let ρ' := updateEnv (updateEnv ρ spec.mVar m) spec.jVar j
      ((multiNC1CompileForm ρ' fenv spec.g0).WellFormed n ∧ (multiNC1CompileForm ρ' fenv spec.g0).depth ≤ Dg ∧
        (multiNC1CompileForm ρ' fenv spec.g0).size ≤ Sg ∧
        ∀ x : Word, x.length = n → (multiNC1CompileForm ρ' fenv spec.g0).eval x = satSigmaB0 ρ' (σFn x) spec.g0) ∧
      ((multiNC1CompileForm ρ' fenv spec.g1).WellFormed n ∧ (multiNC1CompileForm ρ' fenv spec.g1).depth ≤ Dg ∧
        (multiNC1CompileForm ρ' fenv spec.g1).size ≤ Sg ∧
        ∀ x : Word, x.length = n → (multiNC1CompileForm ρ' fenv spec.g1).eval x = satSigmaB0 ρ' (σFn x) spec.g1) ∧
      ((multiNC1CompileForm ρ' fenv spec.g2).WellFormed n ∧ (multiNC1CompileForm ρ' fenv spec.g2).depth ≤ Dg ∧
        (multiNC1CompileForm ρ' fenv spec.g2).size ≤ Sg ∧
        ∀ x : Word, x.length = n → (multiNC1CompileForm ρ' fenv spec.g2).eval x = satSigmaB0 ρ' (σFn x) spec.g2) := by
    intro m j hm hj
    obtain ⟨a1, a2, a3, a4⟩ := h0_f n (eB * eM) D S heBM hS _ fenv σFn (hρmj m j hm hj) hL_M hEnv
    obtain ⟨b1, b2, b3, b4⟩ := h1_f n (eB * eM) D S heBM hS _ fenv σFn (hρmj m j hm hj) hL_M hEnv
    obtain ⟨e1, e2, e3, e4⟩ := h2_f n (eB * eM) D S heBM hS _ fenv σFn (hρmj m j hm hj) hL_M hEnv
    refine ⟨⟨a1, ?_, ?_, a4⟩, ⟨b1, ?_, ?_, b4⟩, ⟨e1, ?_, ?_, e4⟩⟩
    · have := Nat.mul_le_mul_right (Nat.log 2 (n + 2) + 1)
        (Nat.mul_le_mul_right (eB * eM) (show c0 ≤ cG by dsimp only [cG]; omega))
      dsimp only [Dg, dG]; omega
    · exact Nat.le_trans a3 (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega)
        (Nat.mul_le_mul_left _ (show k0 ≤ kG by dsimp only [kG]; omega))))
    · have := Nat.mul_le_mul_right (Nat.log 2 (n + 2) + 1)
        (Nat.mul_le_mul_right (eB * eM) (show c1 ≤ cG by dsimp only [cG]; omega))
      dsimp only [Dg, dG]; omega
    · exact Nat.le_trans b3 (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega)
        (Nat.mul_le_mul_left _ (show k1 ≤ kG by dsimp only [kG]; omega))))
    · have := Nat.mul_le_mul_right (Nat.log 2 (n + 2) + 1)
        (Nat.mul_le_mul_right (eB * eM) (show c2 ≤ cG by dsimp only [cG]; omega))
      dsimp only [Dg, dG]; omega
    · exact Nat.le_trans e3 (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega)
        (Nat.mul_le_mul_left _ (show k2 ≤ kG by dsimp only [kG]; omega))))
  have hnode : ∀ (rem m : Nat), m < 2 * a → (m = 0 ∨ a ≤ 2 ^ rem * m) →
      let out := multiNC1BFVNode spec ρ fenv a W rem m
      (∀ f ∈ out, f.WellFormed n ∧ f.depth ≤ Dg + 14 * rem ∧ f.size ≤ 512 ^ rem * Sg) ∧
      ∀ x : Word, x.length = n →
        out.map (·.eval x) = evalBFVNode spec ρ (σFn x) a W (2 * a - m) m := by
    intro rem; induction rem with
    | zero =>
        intro m hm hcond; dsimp only [multiNC1BFVNode]
        by_cases ham : a ≤ m
        · simp only [ham, ↓reduceIte]
          refine ⟨fun f hf => ?_, fun x hx => ?_⟩
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hf
            obtain ⟨r1, r2, r3, _⟩ := hleaf_ok m j hm (List.mem_range.mp hj)
            exact ⟨r1, by omega, by simpa using r3⟩
          · rw [show 2 * a - m = (2 * a - m - 1) + 1 by omega]
            dsimp only [evalBFVNode]; simp only [ham, ↓reduceIte, List.map_map]
            apply List.map_congr_left; intro j hj
            exact (hleaf_ok m j hm (List.mem_range.mp hj)).2.2.2 x hx
        · have hm0 : m = 0 := by rcases hcond with rfl | hge; rfl; simp at hge; omega
          subst hm0; simp only [ham, ↓reduceIte]
          refine ⟨fun f hf => ?_, fun x _ => ?_⟩
          · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hf
            exact ⟨rfl, Nat.zero_le _, by simp [NC1Formula.size]; exact hSg_pos⟩
          · rw [show 2 * a - 0 = (2 * a - 1) + 1 by omega]
            dsimp only [evalBFVNode]; simp only [ham, ↓reduceIte, Nat.lt_irrefl, List.map_replicate]; rfl
    | succ rem ih =>
        intro m hm hcond; dsimp only [multiNC1BFVNode]
        by_cases ham : a ≤ m
        · simp only [ham, ↓reduceIte]
          refine ⟨fun f hf => ?_, fun x hx => ?_⟩
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hf
            obtain ⟨r1, r2, r3, _⟩ := hleaf_ok m j hm (List.mem_range.mp hj)
            exact ⟨r1, by omega, Nat.le_trans r3 (Nat.le_mul_of_pos_left Sg (Nat.pow_pos (by decide)))⟩
          · rw [show 2 * a - m = (2 * a - m - 1) + 1 by omega]
            dsimp only [evalBFVNode]; simp only [ham, ↓reduceIte, List.map_map]
            apply List.map_congr_left; intro j hj
            exact (hleaf_ok m j hm (List.mem_range.mp hj)).2.2.2 x hx
        · by_cases hmpos : 0 < m
          · simp only [ham, hmpos, ↓reduceIte]
            have hge : a ≤ 2 ^ (rem + 1) * m := by rcases hcond with rfl | hge; omega; exact hge
            have h2m : a ≤ 2 ^ rem * (2 * m) := by
              rw [Nat.pow_succ] at hge
              calc a ≤ 2 ^ rem * 2 * m := hge
                _ = 2 ^ rem * (2 * m) := Nat.mul_assoc _ _ _
            have h2m1 : a ≤ 2 ^ rem * (2 * m + 1) :=
              Nat.le_trans h2m (Nat.mul_le_mul_left (2 ^ rem) (by omega))
            obtain ⟨hL_ok, hL_ev⟩ := ih (2 * m) (by omega) (Or.inr h2m)
            obtain ⟨hR_ok, hR_ev⟩ := ih (2 * m + 1) (by omega) (Or.inr h2m1)
            let left := multiNC1BFVNode spec ρ fenv a W rem (2 * m)
            let right := multiNC1BFVNode spec ρ fenv a W rem (2 * m + 1)
            let child := left ++ right
            have hchild_ok : ∀ f ∈ child, f.WellFormed n ∧ f.depth ≤ Dg + 14 * rem ∧
                f.size ≤ 512 ^ rem * Sg := fun f hf => by
              rcases List.mem_append.mp hf with h1 | h2; exact hL_ok f h1; exact hR_ok f h2
            have h512_pos : 1 ≤ 512 ^ rem * Sg := Nat.mul_pos (Nat.pow_pos (by decide)) hSg_pos
            have htap_ok : ∀ (m' j : Nat) (r : Fin 7),
                let ρ' := updateEnv (updateEnv ρ spec.mVar m') spec.jVar j
                let tf := match (List.range (2 * W)).find? (fun d =>
                    satArithOnly (updateEnv ρ' spec.dVar d) (fun U => (fenv U).length) (spec.sel r)) with
                  | none => NC1Formula.const false
                  | some d => child.getD d (.const false)
                tf.WellFormed n ∧ tf.depth ≤ Dg + 14 * rem ∧ tf.size ≤ 512 ^ rem * Sg := by
              intro m' j r; dsimp only
              cases (List.range (2 * W)).find? _ with
              | none => exact ⟨rfl, Nat.zero_le _, h512_pos⟩
              | some d =>
                  dsimp only
                  by_cases hdlt : d < child.length
                  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdlt, Option.getD_some]
                    exact hchild_ok _ (List.getElem_mem hdlt)
                  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
                    exact ⟨rfl, Nat.zero_le _, h512_pos⟩
            refine ⟨fun f hf => ?_, fun x hx => ?_⟩
            · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hf
              obtain ⟨g0k, g1k, g2k⟩ := hg_ok m j hm (List.mem_range.mp hj)
              have hS_le : Sg ≤ 512 ^ rem * Sg := Nat.le_mul_of_pos_left Sg (Nat.pow_pos (by decide))
              have hspec := multiNC1BfvGate_spec n (Dg + 14 * rem) (512 ^ rem * Sg) h512_pos
                _ _ _ _ _ _ _ _ _ _ fun u hu => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨g0k.1, by omega, Nat.le_trans g0k.2.2.1 hS_le⟩
                  · exact ⟨g1k.1, by omega, Nat.le_trans g1k.2.2.1 hS_le⟩
                  · exact ⟨g2k.1, by omega, Nat.le_trans g2k.2.2.1 hS_le⟩
                  · exact htap_ok m j 0
                  · exact htap_ok m j 1
                  · exact htap_ok m j 2
                  · exact htap_ok m j 3
                  · exact htap_ok m j 4
                  · exact htap_ok m j 5
                  · exact htap_ok m j 6
              refine ⟨hspec.1, by have := hspec.2.1; omega, ?_⟩
              calc _ ≤ 512 * (512 ^ rem * Sg) := hspec.2.2.1
                _ = 512 ^ (rem + 1) * Sg := by rw [← Nat.mul_assoc, ← Nat.pow_succ']
            · rw [show 2 * a - m = (2 * a - m - 1) + 1 by omega]
              dsimp only [evalBFVNode]; simp only [ham, hmpos, ↓reduceIte, List.map_map]
              have hL_f : left.map (·.eval x) = evalBFVNode spec ρ (σFn x) a W (2 * a - m - 1) (2 * m) := by
                rw [hL_ev x hx]
                exact evalBFVNode_fuel_irrel spec ρ (σFn x) a W _ _ (2 * m) (Nat.le_refl _) (by omega) (by omega)
              have hR_f : right.map (·.eval x) = evalBFVNode spec ρ (σFn x) a W (2 * a - m - 1) (2 * m + 1) := by
                rw [hR_ev x hx]
                exact evalBFVNode_fuel_irrel spec ρ (σFn x) a W _ _ (2 * m + 1) (Nat.le_refl _) (by omega) (by omega)
              have hC_f : child.map (·.eval x) =
                  evalBFVNode spec ρ (σFn x) a W (2 * a - m - 1) (2 * m) ++
                  evalBFVNode spec ρ (σFn x) a W (2 * a - m - 1) (2 * m + 1) := by
                dsimp only [child]; rw [List.map_append, hL_f, hR_f]
              have hL_eq : (fun U => (σFn x U).length) = (fun U => (fenv U).length) :=
                funext fun U => hEnv.len_eq hx U
              apply List.map_congr_left; intro j hj
              obtain ⟨g0k, g1k, g2k⟩ := hg_ok m j hm (List.mem_range.mp hj)
              have hS_le : Sg ≤ 512 ^ rem * Sg := Nat.le_mul_of_pos_left Sg (Nat.pow_pos (by decide))
              have hspec := multiNC1BfvGate_spec n (Dg + 14 * rem) (512 ^ rem * Sg) h512_pos
                _ _ _ _ _ _ _ _ _ _ fun u hu => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨g0k.1, by omega, Nat.le_trans g0k.2.2.1 hS_le⟩
                  · exact ⟨g1k.1, by omega, Nat.le_trans g1k.2.2.1 hS_le⟩
                  · exact ⟨g2k.1, by omega, Nat.le_trans g2k.2.2.1 hS_le⟩
                  · exact htap_ok m j 0
                  · exact htap_ok m j 1
                  · exact htap_ok m j 2
                  · exact htap_ok m j 3
                  · exact htap_ok m j 4
                  · exact htap_ok m j 5
                  · exact htap_ok m j 6
              dsimp only [Function.comp_apply]
              rw [hspec.2.2.2 x, g0k.2.2.2 x hx, g1k.2.2.2 x hx, g2k.2.2.2 x hx, hL_eq]
              have htap_ev : ∀ r : Fin 7,
                  (match (List.range (2 * W)).find? (fun d =>
                    satArithOnly (updateEnv (updateEnv (updateEnv ρ spec.mVar m) spec.jVar j) spec.dVar d)
                      (fun U => (fenv U).length) (spec.sel r)) with
                  | none => NC1Formula.const false
                  | some d => child.getD d (.const false)).eval x =
                  match (List.range (2 * W)).find? (fun d =>
                    satArithOnly (updateEnv (updateEnv (updateEnv ρ spec.mVar m) spec.jVar j) spec.dVar d)
                      (fun U => (fenv U).length) (spec.sel r)) with
                  | none => false
                  | some d => OracleCircuit.lookup (child.map (·.eval x)) d := fun r => by
                cases (List.range (2 * W)).find? _ with
                | none => rfl
                | some d =>
                    dsimp only [OracleCircuit.lookup]
                    by_cases hdlt : d < child.length
                    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdlt, Option.getD_some,
                        List.getElem?_map, List.getElem?_eq_getElem hdlt, Option.map_some, Option.getD_some]
                    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none,
                        List.getElem?_eq_none (by simp; omega)]; rfl
              rw [← hC_f, htap_ev 0, htap_ev 1, htap_ev 2, htap_ev 3, htap_ev 4, htap_ev 5, htap_ev 6]; rfl
          · simp only [ham, hmpos, ↓reduceIte]
            refine ⟨fun f hf => ?_, fun x _ => ?_⟩
            · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hf
              exact ⟨rfl, Nat.zero_le _, Nat.le_trans hSg_pos (Nat.le_mul_of_pos_left Sg (Nat.pow_pos (by decide)))⟩
            · rw [show 2 * a - m = (2 * a - m - 1) + 1 by omega]
              dsimp only [evalBFVNode]; simp only [ham, hmpos, ↓reduceIte, List.map_replicate]; rfl
  have hflat_len : ∀ l : List Nat,
      (l.map fun m => multiNC1BFVNode spec ρ fenv a W H m).flatten.length = l.length * W := by
    intro l; induction l with
    | nil => simp
    | cons m ls ih =>
        simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
          multiNC1BFVNode_length, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  dsimp only [multiNC1CompileBFV]
  refine ⟨?_, ?_, fun f hf => ?_, fun x hx => ?_⟩
  · rw [hflat_len, List.length_range]
    dsimp only [BFVSpec.lenTerm, NumTerm.evalLen, a, W]
    have h2 : spec.aTerm.evalLen ρ (fun U => (fenv U).length) +
        spec.aTerm.evalLen ρ (fun U => (fenv U).length) =
        2 * spec.aTerm.evalLen ρ (fun U => (fenv U).length) := by omega
    rw [h2]
  · rw [hflat_len, List.length_range]
    calc 2 * a * W ≤ (n + 2) ^ (eB * (eA + 1)) * (n + 2) ^ (eB * eW) := Nat.mul_le_mul h2a_le hW_le
      _ = (n + 2) ^ (eB * (eA + eW + 1)) := by
          rw [← Nat.pow_add]; congr 1; simp only [Nat.mul_add, Nat.mul_one]; omega
  · obtain ⟨row, hrow, hfrow⟩ := List.mem_flatten.mp hf
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hrow
    have hmlt : m < 2 * a := List.mem_range.mp hm
    have hcond : m = 0 ∨ a ≤ 2 ^ H * m := by
      by_cases hm0 : m = 0
      · exact Or.inl hm0
      · right
        have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) a
        exact Nat.le_trans (Nat.le_of_lt hlt) (Nat.le_mul_of_pos_right _ (by omega))
    obtain ⟨h1, h2, h3⟩ := (hnode H m hmlt hcond).1 f hfrow
    have hlogA : Nat.log 2 a ≤ eB * eA * (Nat.log 2 (n + 2) + 1) :=
      Nat.le_trans (Nat.log_mono_right ha_le) (nat_log2_pow_le_here (n + 2) _)
    refine ⟨h1, ?_, ?_⟩
    · have hdist : (cG * eM + 14 * eA) * eB * (Nat.log 2 (n + 2) + 1) =
          cG * (eB * eM) * (Nat.log 2 (n + 2) + 1) + 14 * (eB * eA * (Nat.log 2 (n + 2) + 1)) := by
        rw [Nat.add_mul, Nat.add_mul]; congr 1
        · congr 1; rw [Nat.mul_assoc, Nat.mul_comm eM eB]
        · rw [Nat.mul_assoc 14 eA eB, Nat.mul_comm eA eB, Nat.mul_assoc]
      have h14 : 14 * H ≤ 14 * (eB * eA * (Nat.log 2 (n + 2) + 1)) + 14 := by dsimp only [H]; omega
      dsimp only [Dg] at h2; omega
    · have h512H : 512 ^ H ≤ (n + 2) ^ (eB * (9 * eA + 18)) := by
        have h2p : 2 ^ Nat.log 2 a ≤ a + 1 := by
          by_cases ha0 : a = 0
          · rw [ha0]; decide
          · exact Nat.le_trans (Nat.pow_log_le_self 2 ha0) (Nat.le_succ a)
        have ha1 : a + 1 ≤ (n + 2) ^ (eB * eA + 1) := by
          have hp : 1 ≤ (n + 2) ^ (eB * eA) := Nat.pow_pos (by omega)
          calc a + 1 ≤ 2 * (n + 2) ^ (eB * eA) := by omega
            _ ≤ (n + 2) * (n + 2) ^ (eB * eA) := Nat.mul_le_mul_right _ (by omega)
            _ = (n + 2) ^ (eB * eA + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        have h512 : 512 ≤ (n + 2) ^ 9 := Nat.pow_le_pow_left (by omega : 2 ≤ n + 2) 9
        have hpow9 : 512 ^ Nat.log 2 a ≤ (n + 2) ^ (9 * (eB * eA + 1)) := by
          calc 512 ^ Nat.log 2 a = (2 ^ 9) ^ Nat.log 2 a := rfl
            _ = (2 ^ Nat.log 2 a) ^ 9 := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
            _ ≤ (a + 1) ^ 9 := Nat.pow_le_pow_left h2p 9
            _ ≤ ((n + 2) ^ (eB * eA + 1)) ^ 9 := Nat.pow_le_pow_left ha1 9
            _ = (n + 2) ^ (9 * (eB * eA + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm]
        have hexp : 9 * (eB * eA + 1) + 9 ≤ eB * (9 * eA + 18) := by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm 9 eB eA]; omega
        calc 512 ^ H = 512 ^ Nat.log 2 a * 512 := Nat.pow_succ _ _
          _ ≤ (n + 2) ^ (9 * (eB * eA + 1)) * (n + 2) ^ 9 := Nat.mul_le_mul hpow9 h512
          _ = (n + 2) ^ (9 * (eB * eA + 1) + 9) := (Nat.pow_add _ _ _).symm
          _ ≤ (n + 2) ^ (eB * (9 * eA + 18)) := Nat.pow_le_pow_right (by omega) hexp
      calc f.size ≤ 512 ^ H * Sg := h3
        _ ≤ (n + 2) ^ (eB * (9 * eA + 18)) * Sg := Nat.mul_le_mul_right Sg h512H
        _ = (n + 2) ^ (eB * (eM * kG + 9 * eA + 18)) * S := by
            dsimp only [Sg]; rw [← Nat.mul_assoc, ← Nat.pow_add]; congr 2
            simp only [Nat.mul_add, Nat.mul_assoc]; omega
  · dsimp only [evalBFV]
    rw [hEnv.evalTerm_eq hx ρ spec.aTerm, hEnv.evalTerm_eq hx ρ spec.wTerm, List.map_flatten, List.map_map]
    congr 1; apply List.map_congr_left; intro m hm
    have hmlt : m < 2 * a := List.mem_range.mp hm
    have hcond : m = 0 ∨ a ≤ 2 ^ H * m := by
      by_cases hm0 : m = 0
      · exact Or.inl hm0
      · right
        have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) a
        exact Nat.le_trans (Nat.le_of_lt hlt) (Nat.le_mul_of_pos_right _ (by omega))
    exact (hnode H m hmlt hcond).2 x hx

/-- Compiles any `SOWit .vnc1` witness DAG over a multi-string `NC1Formula` environment `fenv`. -/
def multiNC1CompileSOWit (ρ : Nat → Nat) (fenv : Nat → List NC1Formula) :
    SOWit .vnc1 → List NC1Formula
  | .constFalse t => List.replicate (t.evalLen ρ (fun U => (fenv U).length)) (.const false)
  | .strVarClamp Z t =>
      let L := t.evalLen ρ (fun U => (fenv U).length)
      (fenv Z).take L ++ List.replicate (L - (fenv Z).length) (.const false)
  | .strDef F =>
      let L := F.lenTerm.evalLen ρ (fun U => (fenv U).length)
      (List.range L).map fun i => multiNC1CompileForm (updateEnv ρ F.bitVar i) fenv F.bitForm
  | .ite cond t w₁ w₂ =>
      let L := t.evalLen ρ (fun U => (fenv U).length)
      let fc := multiNC1CompileForm ρ fenv cond
      let o₁ := multiNC1CompileSOWit ρ fenv w₁
      let o₂ := multiNC1CompileSOWit ρ fenv w₂
      (List.range L).map fun i => nc1Mux fc (o₁.getD i (.const false)) (o₂.getD i (.const false))
  | .iteSat Y cand φ t w₁ w₂ =>
      let L := t.evalLen ρ (fun U => (fenv U).length)
      let oC := multiNC1CompileSOWit ρ fenv cand
      let fc := multiNC1CompileForm ρ (updateEnv fenv Y oC) φ
      let o₁ := multiNC1CompileSOWit ρ fenv w₁
      let o₂ := multiNC1CompileSOWit ρ fenv w₂
      (List.range L).map fun i => nc1Mux fc (o₁.getD i (.const false)) (o₂.getD i (.const false))
  | .letStr Z t _ g body =>
      let L := t.evalLen ρ (fun U => (fenv U).length)
      let og := multiNC1CompileSOWit ρ fenv g
      let ob := multiNC1CompileSOWit ρ (updateEnv fenv Z og) body
      ob.take L ++ List.replicate (L - ob.length) (.const false)
  | .bfv _ spec => multiNC1CompileBFV spec ρ fenv
  | .numOnes hT .. => by cases hT
  | .iterHead hT .. => by cases hT
  | .iterTail hT .. => by cases hT

/-- Exact specification of `multiNC1CompileSOWit`: every `SOWit .vnc1` compiles to `O(log n)`-depth,
polynomial-size `NC1Formula` outputs matching `w.eval ρ (σFn x)`. -/
theorem multiNC1CompileSOWit_spec (w : SOWit .vnc1) :
    ∃ (cW dW lW kW : Nat), ∀ (n eB D S : Nat) (_he : 1 ≤ eB) (_hS : 1 ≤ S)
      (ρ : Nat → Nat) (fenv : Nat → List NC1Formula) (σFn : Word → Nat → Word),
      (∀ y, ρ y ≤ (n + 2) ^ eB) → (∀ U, (fenv U).length ≤ (n + 2) ^ eB) →
      NC1MultiEnvOk n D S fenv σFn →
      let outs := multiNC1CompileSOWit ρ fenv w
      outs.length = w.lenTerm.evalLen ρ (fun U => (fenv U).length) ∧
      outs.length ≤ (n + 2) ^ (eB * lW) ∧
      (∀ f ∈ outs, f.WellFormed n ∧
        f.depth ≤ D + cW * eB * (Nat.log 2 (n + 2) + 1) + dW ∧
        f.size ≤ (n + 2) ^ (eB * kW) * S) ∧
      ∀ x : Word, x.length = n → outs.map (·.eval x) = w.eval ρ (σFn x) := by
  induction w with
  | constFalse t =>
      refine ⟨0, 0, t.polyExp, 0, fun n eB D S he hS ρ fenv σFn hρ hL hEnv => ?_⟩
      have hB2 : 2 ≤ (n + 2) ^ eB := Nat.le_trans (by omega) (Nat.le_self_pow (by omega) (n + 2))
      dsimp only [multiNC1CompileSOWit, SOWit.lenTerm]
      refine ⟨List.length_replicate,
        by rw [List.length_replicate, Nat.pow_mul]; exact numTerm_evalLen_le_pow_here t _ hB2 ρ _ hρ hL,
        fun f hf => by
          obtain ⟨_, rfl⟩ := List.mem_replicate.mp hf
          exact ⟨rfl, Nat.zero_le _, by simp [NC1Formula.size]; exact hS⟩,
        fun x hx => by dsimp only [SOWit.eval]; rw [hEnv.evalTerm_eq hx ρ t, List.map_replicate]; rfl⟩
  | strVarClamp Z t =>
      refine ⟨0, 0, t.polyExp, 0, fun n eB D S he hS ρ fenv σFn hρ hL hEnv => ?_⟩
      have hB2 : 2 ≤ (n + 2) ^ eB := Nat.le_trans (by omega) (Nat.le_self_pow (by omega) (n + 2))
      dsimp only [multiNC1CompileSOWit, SOWit.lenTerm]
      have hlen : ((fenv Z).take (t.evalLen ρ fun U => (fenv U).length) ++
          List.replicate ((t.evalLen ρ fun U => (fenv U).length) - (fenv Z).length)
            (NC1Formula.const false)).length = t.evalLen ρ (fun U => (fenv U).length) := by
        rw [List.length_append, List.length_take, List.length_replicate]; omega
      refine ⟨hlen, by rw [hlen, Nat.pow_mul]; exact numTerm_evalLen_le_pow_here t _ hB2 ρ _ hρ hL,
        fun f hf => ?_, fun x hx => ?_⟩
      · rcases List.mem_append.mp hf with h1 | h2
        · obtain ⟨r1, r2, r3⟩ := hEnv.1 Z f (List.mem_of_mem_take h1)
          exact ⟨r1, by omega, by simpa using r3⟩
        · obtain ⟨_, rfl⟩ := List.mem_replicate.mp h2
          exact ⟨rfl, Nat.zero_le _, by simp [NC1Formula.size]; exact hS⟩
      · dsimp only [SOWit.eval, padToLen]
        rw [hEnv.evalTerm_eq hx ρ t, List.map_append, List.map_take, List.map_replicate,
          hEnv.2 x hx Z, hEnv.len_eq hx Z]; rfl
  | strDef F =>
      obtain ⟨cF, dF, kF, hF⟩ := multiNC1CompileForm_spec F.bitForm
      let eL := F.lenTerm.polyExp
      refine ⟨cF * eL, dF, eL, eL * kF, fun n eB D S he hS ρ fenv σFn hρ hL hEnv => ?_⟩
      have hB2 : 2 ≤ (n + 2) ^ eB := Nat.le_trans (by omega) (Nat.le_self_pow (by omega) (n + 2))
      let L := F.lenTerm.evalLen ρ (fun U => (fenv U).length)
      have hL_le : L ≤ (n + 2) ^ (eB * eL) := by
        rw [Nat.pow_mul]; exact numTerm_evalLen_le_pow_here F.lenTerm _ hB2 ρ _ hρ hL
      have heBL : 1 ≤ eB * eL := Nat.mul_pos he F.lenTerm.polyExp_pos
      have hBBL : (n + 2) ^ eB ≤ (n + 2) ^ (eB * eL) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right eB F.lenTerm.polyExp_pos)
      dsimp only [multiNC1CompileSOWit, SOWit.lenTerm]
      refine ⟨by simp, by simp; exact hL_le, fun f hf => ?_, fun x hx => ?_⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
        have hilt : i < L := List.mem_range.mp hi
        have hρ' : ∀ y, updateEnv ρ F.bitVar i y ≤ (n + 2) ^ (eB * eL) := fun y => by
          by_cases hy : y = F.bitVar
          · subst hy; rw [updateEnv_same]; omega
          · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBBL
        obtain ⟨r1, r2, r3, _⟩ := hF n (eB * eL) D S heBL hS _ fenv σFn hρ'
          (fun U => Nat.le_trans (hL U) hBBL) hEnv
        have hc : cF * (eB * eL) = cF * eL * eB := by rw [Nat.mul_assoc, Nat.mul_comm eB eL, ← Nat.mul_assoc]
        have hk : eB * eL * kF = eB * (eL * kF) := Nat.mul_assoc _ _ _
        exact ⟨r1, by rw [hc] at r2; exact r2, by rw [hk] at r3; exact r3⟩
      · dsimp only [SOWit.eval, SigmaB0StrDef.eval]
        rw [hEnv.evalTerm_eq hx ρ F.lenTerm, List.map_map]
        apply List.map_congr_left; intro i hi
        have hilt : i < L := List.mem_range.mp hi
        have hρ' : ∀ y, updateEnv ρ F.bitVar i y ≤ (n + 2) ^ (eB * eL) := fun y => by
          by_cases hy : y = F.bitVar
          · subst hy; rw [updateEnv_same]; omega
          · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBBL
        exact (hF n (eB * eL) D S heBL hS _ fenv σFn hρ'
          (fun U => Nat.le_trans (hL U) hBBL) hEnv).2.2.2 x hx
  | ite cond t w₁ w₂ ih₁ ih₂ =>
      obtain ⟨cc, dc, kc, hc⟩ := multiNC1CompileForm_spec cond
      obtain ⟨c₁, d₁, _, k₁, h₁⟩ := ih₁
      obtain ⟨c₂, d₂, _, k₂, h₂⟩ := ih₂
      let cM := max cc (max c₁ c₂)
      let dM := max dc (max d₁ d₂)
      let kM := max kc (max k₁ k₂)
      refine ⟨cM, dM + 2, t.polyExp, kM + 3, fun n eB D S he hS ρ fenv σFn hρ hL hEnv => ?_⟩
      have hB2 : 2 ≤ (n + 2) ^ eB := Nat.le_trans (by omega) (Nat.le_self_pow (by omega) (n + 2))
      obtain ⟨hwfc, hdc, hszc, hevc⟩ := hc n eB D S he hS ρ fenv σFn hρ hL hEnv
      obtain ⟨_, _, ho₁, hev₁⟩ := h₁ n eB D S he hS ρ fenv σFn hρ hL hEnv
      obtain ⟨_, _, ho₂, hev₂⟩ := h₂ n eB D S he hS ρ fenv σFn hρ hL hEnv
      let L := t.evalLen ρ (fun U => (fenv U).length)
      let DM := D + cM * eB * (Nat.log 2 (n + 2) + 1) + dM
      let SM := (n + 2) ^ (eB * kM) * S
      have hSM_pos : 1 ≤ SM := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      have h8 : 8 ≤ (n + 2) ^ (eB * 3) := by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left hB2 3
      have hfc_d : (multiNC1CompileForm ρ fenv cond).depth ≤ DM := by
        have := Nat.mul_le_mul_right (Nat.log 2 (n + 2) + 1)
          (Nat.mul_le_mul_right eB (show cc ≤ cM by dsimp only [cM]; omega))
        dsimp only [DM, dM]; omega
      have hfc_s : (multiNC1CompileForm ρ fenv cond).size ≤ SM :=
        Nat.le_trans hszc (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega)
          (Nat.mul_le_mul_left eB (show kc ≤ kM by dsimp only [kM]; omega))))
      have hget_ok : ∀ (o : List NC1Formula) (c' d' k' : Nat), c' ≤ cM → d' ≤ dM → k' ≤ kM →
          (∀ f ∈ o, f.WellFormed n ∧ f.depth ≤ D + c' * eB * (Nat.log 2 (n + 2) + 1) + d' ∧
            f.size ≤ (n + 2) ^ (eB * k') * S) →
          ∀ i, (o.getD i (.const false)).WellFormed n ∧ (o.getD i (.const false)).depth ≤ DM ∧
            (o.getD i (.const false)).size ≤ SM := fun o c' d' k' hcm hdm hkm ho i => by
        by_cases hlt : i < o.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          obtain ⟨r1, r2, r3⟩ := ho _ (List.getElem_mem hlt)
          have hcm' := Nat.mul_le_mul_right (Nat.log 2 (n + 2) + 1) (Nat.mul_le_mul_right eB hcm)
          exact ⟨r1, by dsimp only [DM]; omega,
            Nat.le_trans r3 (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left eB hkm)))⟩
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
          exact ⟨rfl, Nat.zero_le _, hSM_pos⟩
      dsimp only [multiNC1CompileSOWit, SOWit.lenTerm]
      refine ⟨by simp, by simp; rw [Nat.pow_mul]; exact numTerm_evalLen_le_pow_here t _ hB2 ρ _ hρ hL,
        fun f hf => ?_, fun x hx => ?_⟩
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
        have g1 := hget_ok _ c₁ d₁ k₁ (by dsimp only [cM]; omega)
          (by dsimp only [dM]; omega) (by dsimp only [kM]; omega) ho₁ i
        have g2 := hget_ok _ c₂ d₂ k₂ (by dsimp only [cM]; omega)
          (by dsimp only [dM]; omega) (by dsimp only [kM]; omega) ho₂ i
        refine ⟨nc1Mux_wellFormed hwfc g1.1 g2.1,
          Nat.le_trans (nc1Mux_depth_le _ _ _) (by dsimp only [DM] at hfc_d g1 g2; omega), ?_⟩
        rw [nc1Mux_size]
        calc 2 * (multiNC1CompileForm ρ fenv cond).size + _ + _ + 4 ≤ 8 * SM := by omega
          _ ≤ (n + 2) ^ (eB * 3) * SM := Nat.mul_le_mul_right SM h8
          _ = (n + 2) ^ (eB * (kM + 3)) * S := by
              dsimp only [SM]; rw [← Nat.mul_assoc, ← Nat.pow_add]; congr 2; rw [Nat.mul_add, Nat.add_comm]
      · dsimp only [SOWit.eval]
        rw [hEnv.evalTerm_eq hx ρ t]
        apply List.ext_getElem (by simp)
        intro i h1 h2
        have hilt : i < L := by simp at h1; exact h1
        let l2 := padToLen (if satSigmaB0 ρ (σFn x) cond then w₁.eval ρ (σFn x) else w₂.eval ρ (σFn x)) L
        have hR : l2[i]'h2 = OracleCircuit.lookup l2 i := by
          dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_getElem h2, Option.getD_some]
        change _ = l2[i]'h2
        rw [hR, padToLen_lookup _ hilt]
        simp only [List.getElem_map, List.getElem_range]
        have hget_ev : ∀ o : List NC1Formula, (o.getD i (.const false)).eval x =
            OracleCircuit.lookup (o.map (·.eval x)) i := fun o => by
          by_cases hlt : i < o.length
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
            dsimp only [OracleCircuit.lookup]
            rw [List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
            dsimp only [NC1Formula.eval, OracleCircuit.lookup]
            rw [List.getElem?_eq_none (by simp; omega)]; rfl
        rw [nc1Mux_eval, hevc x hx, hget_ev, hget_ev, hev₁ x hx, hev₂ x hx]
        cases satSigmaB0 ρ (σFn x) cond <;> rfl
  | iteSat Y cand φ t w₁ w₂ ihC ih₁ ih₂ =>
      obtain ⟨cC, dC, lC, kC, hC⟩ := ihC
      obtain ⟨cφ, dφ, kφ, hφ⟩ := multiNC1CompileForm_spec φ
      obtain ⟨c₁, d₁, _, k₁, h₁⟩ := ih₁
      obtain ⟨c₂, d₂, _, k₂, h₂⟩ := ih₂
      let eC := max 1 lC
      let cM := max (cC + cφ * eC) (max c₁ c₂)
      let dM := max (dC + dφ) (max d₁ d₂)
      let kM := max (eC * kφ + kC) (max k₁ k₂)
      refine ⟨cM, dM + 2, t.polyExp, kM + 3, fun n eB D S he hS ρ fenv σFn hρ hL hEnv => ?_⟩
      have hB2 : 2 ≤ (n + 2) ^ eB := Nat.le_trans (by omega) (Nat.le_self_pow (by omega) (n + 2))
      obtain ⟨_, hlC, hoC, hevC⟩ := hC n eB D S he hS ρ fenv σFn hρ hL hEnv
      set oC := multiNC1CompileSOWit ρ fenv cand
      have heBC : 1 ≤ eB * eC := Nat.mul_pos he (by dsimp only [eC]; omega)
      have hBBC : (n + 2) ^ eB ≤ (n + 2) ^ (eB * eC) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right eB (by dsimp only [eC]; omega))
      let DC := D + cC * eB * (Nat.log 2 (n + 2) + 1) + dC
      let SC := (n + 2) ^ (eB * kC) * S
      have hSC_pos : 1 ≤ SC := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      have hEnvC : NC1MultiEnvOk n DC SC (updateEnv fenv Y oC)
          (fun x => updateEnv (σFn x) Y (cand.eval ρ (σFn x))) := by
        refine ⟨fun U f hf => ?_, fun x hx U => ?_⟩
        · by_cases hUY : U = Y
          · subst hUY; rw [updateEnv_same] at hf; exact hoC f hf
          · rw [updateEnv_ne _ _ hUY] at hf
            obtain ⟨r1, r2, r3⟩ := hEnv.1 U f hf
            exact ⟨r1, by dsimp only [DC]; omega,
              Nat.le_trans r3 (Nat.le_mul_of_pos_left S (Nat.pow_pos (by omega)))⟩
        · by_cases hUY : U = Y
          · subst hUY; dsimp only; rw [updateEnv_same, updateEnv_same]; exact hevC x hx
          · dsimp only; rw [updateEnv_ne _ _ hUY, updateEnv_ne _ _ hUY]; exact hEnv.2 x hx U
      have hLC : ∀ U, (updateEnv fenv Y oC U).length ≤ (n + 2) ^ (eB * eC) := fun U => by
        by_cases hUY : U = Y
        · subst hUY; rw [updateEnv_same]
          exact Nat.le_trans hlC (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left eB (Nat.le_max_right 1 lC)))
        · rw [updateEnv_ne _ _ hUY]; exact Nat.le_trans (hL U) hBBC
      obtain ⟨hwfφ, hdφ, hszφ, hevφ⟩ := hφ n (eB * eC) DC SC heBC hSC_pos ρ (updateEnv fenv Y oC) _
        (fun y => Nat.le_trans (hρ y) hBBC) hLC hEnvC
      obtain ⟨_, _, ho₁, hev₁⟩ := h₁ n eB D S he hS ρ fenv σFn hρ hL hEnv
      obtain ⟨_, _, ho₂, hev₂⟩ := h₂ n eB D S he hS ρ fenv σFn hρ hL hEnv
      let L := t.evalLen ρ (fun U => (fenv U).length)
      let DM := D + cM * eB * (Nat.log 2 (n + 2) + 1) + dM
      let SM := (n + 2) ^ (eB * kM) * S
      have hSM_pos : 1 ≤ SM := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      have h8 : 8 ≤ (n + 2) ^ (eB * 3) := by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left hB2 3
      have hφ_d : (multiNC1CompileForm ρ (updateEnv fenv Y (multiNC1CompileSOWit ρ fenv cand)) φ).depth ≤ DM := by
        have h1 : (cC + cφ * eC) * eB = cC * eB + cφ * (eB * eC) := by
          rw [Nat.add_mul]; congr 1; rw [Nat.mul_assoc, Nat.mul_comm eC eB, ← Nat.mul_assoc]
        have h2 := Nat.mul_le_mul_right (Nat.log 2 (n + 2) + 1)
          (Nat.mul_le_mul_right eB (show cC + cφ * eC ≤ cM by dsimp only [cM]; omega))
        rw [h1, Nat.add_mul] at h2
        dsimp only [DM, dM, DC, oC] at hdφ ⊢; omega
      have hφ_s : (multiNC1CompileForm ρ (updateEnv fenv Y (multiNC1CompileSOWit ρ fenv cand)) φ).size ≤ SM := by
        have hpow : (n + 2) ^ (eB * eC * kφ) * SC = (n + 2) ^ (eB * (eC * kφ + kC)) * S := by
          dsimp only [SC]; rw [← Nat.mul_assoc, ← Nat.pow_add]; congr 2
          simp only [Nat.mul_add, Nat.mul_assoc]
        rw [hpow] at hszφ
        exact Nat.le_trans hszφ (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega)
          (Nat.mul_le_mul_left eB (show eC * kφ + kC ≤ kM by dsimp only [kM]; omega))))
      have hget_ok : ∀ (o : List NC1Formula) (c' d' k' : Nat), c' ≤ cM → d' ≤ dM → k' ≤ kM →
          (∀ f ∈ o, f.WellFormed n ∧ f.depth ≤ D + c' * eB * (Nat.log 2 (n + 2) + 1) + d' ∧
            f.size ≤ (n + 2) ^ (eB * k') * S) →
          ∀ i, (o.getD i (.const false)).WellFormed n ∧ (o.getD i (.const false)).depth ≤ DM ∧
            (o.getD i (.const false)).size ≤ SM := fun o c' d' k' hcm hdm hkm ho i => by
        by_cases hlt : i < o.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          obtain ⟨r1, r2, r3⟩ := ho _ (List.getElem_mem hlt)
          have hcm' := Nat.mul_le_mul_right (Nat.log 2 (n + 2) + 1) (Nat.mul_le_mul_right eB hcm)
          exact ⟨r1, by dsimp only [DM]; omega,
            Nat.le_trans r3 (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left eB hkm)))⟩
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
          exact ⟨rfl, Nat.zero_le _, hSM_pos⟩
      dsimp only [multiNC1CompileSOWit, SOWit.lenTerm]
      refine ⟨by simp, by simp; rw [Nat.pow_mul]; exact numTerm_evalLen_le_pow_here t _ hB2 ρ _ hρ hL,
        fun f hf => ?_, fun x hx => ?_⟩
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
        have g1 := hget_ok _ c₁ d₁ k₁ (by dsimp only [cM]; omega)
          (by dsimp only [dM]; omega) (by dsimp only [kM]; omega) ho₁ i
        have g2 := hget_ok _ c₂ d₂ k₂ (by dsimp only [cM]; omega)
          (by dsimp only [dM]; omega) (by dsimp only [kM]; omega) ho₂ i
        refine ⟨nc1Mux_wellFormed hwfφ g1.1 g2.1,
          Nat.le_trans (nc1Mux_depth_le _ _ _) (by dsimp only [DM] at hφ_d g1 g2; omega), ?_⟩
        rw [nc1Mux_size]
        calc 2 * (multiNC1CompileForm ρ (updateEnv fenv Y (multiNC1CompileSOWit ρ fenv cand)) φ).size + _ + _ + 4
              ≤ 8 * SM := by omega
          _ ≤ (n + 2) ^ (eB * 3) * SM := Nat.mul_le_mul_right SM h8
          _ = (n + 2) ^ (eB * (kM + 3)) * S := by
              dsimp only [SM]; rw [← Nat.mul_assoc, ← Nat.pow_add]; congr 2; rw [Nat.mul_add, Nat.add_comm]
      · dsimp only [SOWit.eval]
        rw [hEnv.evalTerm_eq hx ρ t]
        apply List.ext_getElem (by simp)
        intro i h1 h2
        have hilt : i < L := by simp at h1; exact h1
        let l2 := padToLen (if satSigmaB0 ρ (updateEnv (σFn x) Y (cand.eval ρ (σFn x))) φ
            then w₁.eval ρ (σFn x) else w₂.eval ρ (σFn x)) L
        have hR : l2[i]'h2 = OracleCircuit.lookup l2 i := by
          dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_getElem h2, Option.getD_some]
        change _ = l2[i]'h2
        rw [hR, padToLen_lookup _ hilt]
        simp only [List.getElem_map, List.getElem_range]
        have hget_ev : ∀ o : List NC1Formula, (o.getD i (.const false)).eval x =
            OracleCircuit.lookup (o.map (·.eval x)) i := fun o => by
          by_cases hlt : i < o.length
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
            dsimp only [OracleCircuit.lookup]
            rw [List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
            dsimp only [NC1Formula.eval, OracleCircuit.lookup]
            rw [List.getElem?_eq_none (by simp; omega)]; rfl
        rw [nc1Mux_eval, hevφ x hx, hget_ev, hget_ev, hev₁ x hx, hev₂ x hx]
        cases satSigmaB0 ρ (updateEnv (σFn x) Y (cand.eval ρ (σFn x))) φ <;> rfl
  | letStr Z t _ g body ihg ihb =>
      obtain ⟨cg, dg, lg, kg, hg⟩ := ihg
      obtain ⟨cb, db, _, kb, hb⟩ := ihb
      let eg := max 1 lg
      refine ⟨cg + cb * eg, dg + db, t.polyExp, eg * kb + kg,
        fun n eB D S he hS ρ fenv σFn hρ hL hEnv => ?_⟩
      have hB2 : 2 ≤ (n + 2) ^ eB := Nat.le_trans (by omega) (Nat.le_self_pow (by omega) (n + 2))
      obtain ⟨_, hlg, hog, hevg⟩ := hg n eB D S he hS ρ fenv σFn hρ hL hEnv
      set og := multiNC1CompileSOWit ρ fenv g
      have heBg : 1 ≤ eB * eg := Nat.mul_pos he (by dsimp only [eg]; omega)
      have hBBg : (n + 2) ^ eB ≤ (n + 2) ^ (eB * eg) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right eB (by dsimp only [eg]; omega))
      let Dg := D + cg * eB * (Nat.log 2 (n + 2) + 1) + dg
      let Sg := (n + 2) ^ (eB * kg) * S
      have hSg_pos : 1 ≤ Sg := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      have hEnvg : NC1MultiEnvOk n Dg Sg (updateEnv fenv Z og)
          (fun x => updateEnv (σFn x) Z (g.eval ρ (σFn x))) := by
        refine ⟨fun U f hf => ?_, fun x hx U => ?_⟩
        · by_cases hUZ : U = Z
          · subst hUZ; rw [updateEnv_same] at hf; exact hog f hf
          · rw [updateEnv_ne _ _ hUZ] at hf
            obtain ⟨r1, r2, r3⟩ := hEnv.1 U f hf
            exact ⟨r1, by dsimp only [Dg]; omega,
              Nat.le_trans r3 (Nat.le_mul_of_pos_left S (Nat.pow_pos (by omega)))⟩
        · by_cases hUZ : U = Z
          · subst hUZ; dsimp only; rw [updateEnv_same, updateEnv_same]; exact hevg x hx
          · dsimp only; rw [updateEnv_ne _ _ hUZ, updateEnv_ne _ _ hUZ]; exact hEnv.2 x hx U
      have hLg : ∀ U, (updateEnv fenv Z og U).length ≤ (n + 2) ^ (eB * eg) := fun U => by
        by_cases hUZ : U = Z
        · subst hUZ; rw [updateEnv_same]
          exact Nat.le_trans hlg (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left eB (Nat.le_max_right 1 lg)))
        · rw [updateEnv_ne _ _ hUZ]; exact Nat.le_trans (hL U) hBBg
      obtain ⟨_, _, hob, hevb⟩ := hb n (eB * eg) Dg Sg heBg hSg_pos ρ (updateEnv fenv Z og) _
        (fun y => Nat.le_trans (hρ y) hBBg) hLg hEnvg
      set ob := multiNC1CompileSOWit ρ (updateEnv fenv Z og) body
      let L := t.evalLen ρ (fun U => (fenv U).length)
      have hlen : (ob.take L ++ List.replicate (L - ob.length) (NC1Formula.const false)).length = L := by
        rw [List.length_append, List.length_take, List.length_replicate]; omega
      have hpow : (n + 2) ^ (eB * eg * kb) * Sg = (n + 2) ^ (eB * (eg * kb + kg)) * S := by
        dsimp only [Sg]; rw [← Nat.mul_assoc, ← Nat.pow_add]; congr 2
        simp only [Nat.mul_add, Nat.mul_assoc]
      have hcd : (cg + cb * eg) * eB * (Nat.log 2 (n + 2) + 1) =
          cg * eB * (Nat.log 2 (n + 2) + 1) + cb * (eB * eg) * (Nat.log 2 (n + 2) + 1) := by
        rw [Nat.add_mul, Nat.add_mul]; congr 1
        congr 1; rw [Nat.mul_assoc, Nat.mul_comm eg eB, ← Nat.mul_assoc]
      dsimp only [multiNC1CompileSOWit, SOWit.lenTerm]
      refine ⟨hlen, by rw [hlen, Nat.pow_mul]; exact numTerm_evalLen_le_pow_here t _ hB2 ρ _ hρ hL,
        fun f hf => ?_, fun x hx => ?_⟩
      · rcases List.mem_append.mp hf with h1 | h2
        · obtain ⟨r1, r2, r3⟩ := hob f (List.mem_of_mem_take h1)
          exact ⟨r1, by dsimp only [Dg] at r2; rw [hcd]; omega, by rwa [hpow] at r3⟩
        · obtain ⟨_, rfl⟩ := List.mem_replicate.mp h2
          exact ⟨rfl, Nat.zero_le _, Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)⟩
      · dsimp only [SOWit.eval, padToLen]
        rw [hEnv.evalTerm_eq hx ρ t, List.map_append, List.map_take, List.map_replicate, hevb x hx]
        have hblen : (body.eval ρ (updateEnv (σFn x) Z (g.eval ρ (σFn x)))).length = ob.length := by
          rw [← hevb x hx, List.length_map]
        rw [hblen]; rfl
  | bfv _ spec => exact multiNC1CompileBFV_spec spec
  | numOnes hT _ _ _ => cases hT
  | iterHead hT _ _ _ _ _ _ _ _ => cases hT
  | iterTail hT _ _ _ _ _ _ _ _ _ _ _ => cases hT

/-! ### 1.4: Packed Input-Slice Environments for Multi-String Compilation -/

/-- Builds an `AC02Formula N` input slice reading bits `off .. off + len - 1` of an `N`-bit word. -/
def ac0InputSlice (N off len : Nat) (h : off + len ≤ N) : List (AC02Formula N) :=
  (List.finRange len).map fun j => .var ⟨off + j.val, by omega⟩

/-- Exact specification of `ac0InputSlice`: XOR-free, depth `0`, size `1`, reads `(x.drop off).take len`. -/
theorem ac0InputSlice_spec (N off len : Nat) (h : off + len ≤ N) :
    (ac0InputSlice N off len h).length = len ∧
    (∀ f ∈ ac0InputSlice N off len h, f.hasNoXor = true ∧ f.depth ≤ 0 ∧ f.size ≤ 1) ∧
    ∀ x : Word, x.length = N →
      (ac0InputSlice N off len h).map (·.eval (wordAssignment x)) = (x.drop off).take len := by
  refine ⟨by simp [ac0InputSlice], fun f hf => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; exact ⟨rfl, le_rfl, le_rfl⟩,
    fun x hx => ?_⟩
  apply List.ext_getElem (by simp [ac0InputSlice, hx]; omega)
  intro j hj1 hj2
  have hjlen : j < len := by simp [ac0InputSlice] at hj1; exact hj1
  simp only [ac0InputSlice, List.map_map, List.getElem_map, List.getElem_finRange,
    Function.comp_apply, AC02Formula.eval, wordAssignment, OracleCircuit.lookup,
    List.getElem_take, List.getElem_drop]
  rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; rfl

/-- Builds a `TC0Circuit` input slice reading bits `off .. off + len - 1` of an `N`-bit word. -/
def tc0InputSlice (N off len : Nat) : List TC0Circuit :=
  (List.range len).map fun j => { varCount := N, gates := [.input (off + j)], output := 0 }

/-- Exact specification of `tc0InputSlice`: well-formed, depth `0`, size `1`, weight `0`,
reads `(x.drop off).take len`. -/
theorem tc0InputSlice_spec (N off len : Nat) (h : off + len ≤ N) :
    (tc0InputSlice N off len).length = len ∧
    (∀ C ∈ tc0InputSlice N off len, C.WellFormed ∧ C.varCount = N ∧ C.depth ≤ 0 ∧
      C.gates.length ≤ 1 ∧ C.maxAbsWeight ≤ 1) ∧
    ∀ x : Word, x.length = N →
      (tc0InputSlice N off len).map (·.eval x) = (x.drop off).take len := by
  refine ⟨by simp [tc0InputSlice], fun C hC => ?_, fun x hx => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hC
    have hjlt : j < len := List.mem_range.mp hj
    refine ⟨⟨Nat.zero_lt_one, fun ⟨i, hi⟩ => by
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; dsimp only [TC0GateOp.valid]; exact decide_eq_true (by omega)⟩,
      rfl, by simp [TC0Circuit.depth, tc0Depths, tc0GateDepth], le_rfl,
      by simp [TC0Circuit.maxAbsWeight]⟩
  · apply List.ext_getElem (by simp [tc0InputSlice, hx]; omega)
    intro j hj1 hj2
    have hjlen : j < len := by simp [tc0InputSlice] at hj1; exact hj1
    simp only [tc0InputSlice, List.map_map, List.getElem_map, List.getElem_range,
      Function.comp_apply, TC0Circuit.eval, tc0EvalGates, List.foldl_cons, List.foldl_nil,
      TC0GateOp.eval, OracleCircuit.lookup, List.getElem_take, List.getElem_drop,
      List.nil_append, List.getElem?_cons_zero, Option.getD_some]
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]

/-- Builds an `NC1Formula` input slice reading bits `off .. off + len - 1` of an `N`-bit word. -/
def nc1InputSlice (off len : Nat) : List NC1Formula :=
  (List.range len).map fun j => .input (off + j)

/-- Exact specification of `nc1InputSlice`: well-formed over `N`, depth `0`, size `1`, reads `(x.drop off).take len`. -/
theorem nc1InputSlice_spec (N off len : Nat) (h : off + len ≤ N) :
    (nc1InputSlice off len).length = len ∧
    (∀ f ∈ nc1InputSlice off len, f.WellFormed N ∧ f.depth ≤ 0 ∧ f.size ≤ 1) ∧
    ∀ x : Word, x.length = N →
      (nc1InputSlice off len).map (·.eval x) = (x.drop off).take len := by
  refine ⟨by simp [nc1InputSlice], fun f hf => ?_, fun x hx => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hf
    have hjlt : j < len := List.mem_range.mp hj
    exact ⟨decide_eq_true (by omega), le_rfl, le_rfl⟩
  · apply List.ext_getElem (by simp [nc1InputSlice, hx]; omega)
    intro j hj1 hj2
    have hjlen : j < len := by simp [nc1InputSlice] at hj1; exact hj1
    simp only [nc1InputSlice, List.map_map, List.getElem_map, List.getElem_range,
      Function.comp_apply, NC1Formula.eval, OracleCircuit.lookup, List.getElem_take, List.getElem_drop]
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]

end PNP.VTC0AndVNC1KPTWitnessing

