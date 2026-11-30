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

private theorem updateEnv_le_bound (ρ : Nat → Nat) (x v B B' : Nat)
    (hρ : ∀ y, ρ y ≤ B) (hBB' : B ≤ B') (hv : v ≤ B') (y : Nat) :
    updateEnv ρ x v y ≤ B' := by
  by_cases hy : y = x
  · subst hy; rw [updateEnv_same]; exact hv
  · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB'

private theorem getD_eval_eq_lookup {α : Type} (ev : α → Bool) (defv : α) (hdef : ev defv = false)
    (o : List α) (i : Nat) : ev (o.getD i defv) = OracleCircuit.lookup (o.map ev) i := by
  by_cases hlt : i < o.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    dsimp only [OracleCircuit.lookup]
    rw [List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none, hdef]
    dsimp only [OracleCircuit.lookup]
    rw [List.getElem?_eq_none (by simp; omega)]; rfl

private theorem ite_mux_list_eval {α : Type} (ev : α → Bool) (mux : α → α → α → α) (defv : α)
    (hdef : ev defv = false)
    (hmux : ∀ c a b, ev (mux c a b) = if ev c then ev a else ev b)
    (fc : α) (o₁ o₂ : List α) (L : Nat) (condVal : Bool) (w₁Val w₂Val : Word)
    (hfc : ev fc = condVal) (ho₁ : o₁.map ev = w₁Val) (ho₂ : o₂.map ev = w₂Val) :
    ((List.range L).map fun i => mux fc (o₁.getD i defv) (o₂.getD i defv)).map ev =
      padToLen (if condVal then w₁Val else w₂Val) L := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have hilt : i < L := by simp at h1; exact h1
  let l2 := padToLen (if condVal then w₁Val else w₂Val) L
  have hR : l2[i]'h2 = OracleCircuit.lookup l2 i := by
    dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_getElem h2, Option.getD_some]
  change _ = l2[i]'h2
  rw [hR, padToLen_lookup _ hilt]
  simp only [List.getElem_map, List.getElem_range]
  rw [hmux, hfc, getD_eval_eq_lookup ev defv hdef o₁ i, getD_eval_eq_lookup ev defv hdef o₂ i,
    ho₁, ho₂]
  cases condVal <;> rfl

private theorem padToLen_eval_take_rep {α : Type} (ev : α → Bool) (defv : α)
    (hdef : ev defv = false) (ob : List α) (L : Nat) (wVal : Word) (hevb : ob.map ev = wVal) :
    (ob.take L ++ List.replicate (L - ob.length) defv).map ev = padToLen wVal L := by
  have hlen : wVal.length = ob.length := by rw [← hevb, List.length_map]
  simp only [List.map_append, List.map_take, List.map_replicate, hdef, hevb, padToLen, hlen]

private theorem pow_add_mul_left (b e k : Nat) : b ^ e * b ^ (e * k) = b ^ (e * (k + 1)) := by
  rw [← Nat.pow_add, show e + e * k = e * (k + 1) by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]]

private theorem max3_le (a b c : Nat) :
    a ≤ max a (max b c) ∧ b ≤ max a (max b c) ∧ c ≤ max a (max b c) :=
  ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩

private theorem max4_le (a b c d : Nat) :
    a ≤ max a (max b (max c d)) ∧ b ≤ max a (max b (max c d)) ∧
    c ≤ max a (max b (max c d)) ∧ d ≤ max a (max b (max c d)) :=
  let h := max3_le b c d
  ⟨Nat.le_max_left _ _, Nat.le_trans h.1 (Nat.le_max_right _ _),
    Nat.le_trans h.2.1 (Nat.le_max_right _ _), Nat.le_trans h.2.2 (Nat.le_max_right _ _)⟩

private theorem quant_range_eval (isAll : Bool) (bound : Nat) (f g : Nat → Bool)
    (h : ∀ k < bound, f k = g k) :
    (if isAll then (List.range bound).all f else (List.range bound).any f) =
      if isAll then (List.range bound).all g else (List.range bound).any g := by
  cases isAll <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> refine Bool.eq_iff_iff.mpr ?_
  · simp only [List.any_eq_true, List.mem_range]
    exact exists_congr fun k => and_congr_right fun hk => by rw [h k hk]
  · simp only [List.all_eq_true, List.mem_range]
    exact forall₂_congr fun k hk => by rw [h k hk]

private theorem mem_getD_bounds {α : Type} {P : α → Prop} (o : List α) (i : Nat) (defv : α)
    (ho : ∀ x ∈ o, P x) (hd : P defv) : P (o.getD i defv) := by
  by_cases hlt : i < o.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact ho _ (List.getElem_mem hlt)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]; exact hd

private theorem all_take_append_rep {α : Type} {P : α → Prop} (o : List α) (L : Nat) (defv : α)
    (ho : ∀ x ∈ o, P x) (hd : P defv) :
    ∀ x ∈ o.take L ++ List.replicate (L - o.length) defv, P x := fun x hx => by
  rcases List.mem_append.mp hx with h1 | h2
  · exact ho x (List.mem_of_mem_take h1)
  · obtain ⟨_, rfl⟩ := List.mem_replicate.mp h2; exact hd

private theorem len_take_rep {α : Type} (o : List α) (L : Nat) (defv : α) :
    (o.take L ++ List.replicate (L - o.length) defv).length = L := by
  rw [List.length_append, List.length_take, List.length_replicate]; omega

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

private theorem updateEnv_len_le {α : Type} (senv : Nat → List α) (Y : Nat) (o : List α)
    (B lC : Nat) (hB : 1 ≤ B) (hL : ∀ U, (senv U).length ≤ B) (hlC : o.length ≤ B ^ lC) (U : Nat) :
    (updateEnv senv Y o U).length ≤ B ^ max 1 lC := by
  by_cases hUY : U = Y
  · subst hUY; rw [updateEnv_same]; exact Nat.le_trans hlC (Nat.pow_le_pow_right hB (Nat.le_max_right 1 lC))
  · rw [updateEnv_ne _ _ hUY]
    exact Nat.le_trans (hL U) (Nat.le_self_pow (by have := Nat.le_max_left 1 lC; omega) B)

private theorem nc1_update_len_le {α : Type} (fenv : Nat → List α) (Y : Nat) (o : List α)
    (n eB lC : Nat) (hL : ∀ U, (fenv U).length ≤ (n + 2) ^ eB)
    (hlC : o.length ≤ (n + 2) ^ (eB * lC)) (U : Nat) :
    (updateEnv fenv Y o U).length ≤ (n + 2) ^ (eB * max 1 lC) := by
  rw [Nat.pow_mul]
  exact updateEnv_len_le fenv Y o ((n + 2) ^ eB) lC (Nat.pow_pos (by omega)) hL
    (by rw [← Nat.pow_mul]; exact hlC) U

private theorem AC0EnvOk.update {n D S dO kO B : Nat} {senv : Nat → List (AC02Formula n)}
    {σFn : Word → Nat → Word} (hEnv : AC0EnvOk n D S senv σFn) (Y : Nat)
    (o : List (AC02Formula n)) (oVal : Word → Word) (hkO : 1 ≤ B ^ kO)
    (ho : ∀ f ∈ o, f.hasNoXor = true ∧ f.depth ≤ D + dO ∧ f.size ≤ B ^ kO * S)
    (hev : ∀ x : Word, x.length = n → o.map (·.eval (wordAssignment x)) = oVal x) :
    AC0EnvOk n (D + dO) (B ^ kO * S) (updateEnv senv Y o)
      (fun x => updateEnv (σFn x) Y (oVal x)) := by
  refine ⟨fun U f hf => ?_, fun x hx U => ?_⟩
  · by_cases hUY : U = Y
    · subst hUY; rw [updateEnv_same] at hf; exact ho f hf
    · rw [updateEnv_ne _ _ hUY] at hf
      have ⟨r1, r2, r3⟩ := hEnv.1 U f hf
      exact ⟨r1, by omega, Nat.le_trans r3 (Nat.le_mul_of_pos_left S hkO)⟩
  · by_cases hUY : U = Y
    · subst hUY; dsimp only; rw [updateEnv_same, updateEnv_same]; exact hev x hx
    · dsimp only; rw [updateEnv_ne _ _ hUY, updateEnv_ne _ _ hUY]; exact hEnv.2 x hx U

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

private theorem ac02_combine_outer_ok {m : Nat} (isAnd : Bool) (vars : List (AC02Formula m))
    (hv : ∀ f ∈ vars, f.hasNoXor = true ∧ f.depth ≤ 0 ∧ f.size ≤ 1) :
    let outer := if isAnd then AC02Formula.andList vars else .orList vars
    outer.hasNoXor = true ∧ outer.depth ≤ 1 ∧ outer.size ≤ vars.length + 1 := by
  have h1 := ac02_allNoXor_of_mem vars fun f hf => (hv f hf).1
  have h2 := ac02_maxDepth_le_of_mem vars fun f hf => (hv f hf).2.1
  have h3 := ac02_sumSize_le_of_mem (S := 1) vars fun f hf => (hv f hf).2.2
  rw [Nat.mul_one] at h3
  cases isAnd <;> simp only [ite_true, ite_false, Bool.false_eq_true, AC02Formula.depth, AC02Formula.size] <;>
    exact ⟨by simpa [AC02Formula.hasNoXor] using h1, by omega, by omega⟩

private theorem eval_combine_fin_eq {α : Type} (isAnd : Bool) (xs : List α) (ev : α → Bool)
    {m : Nat} (idx : Fin xs.length → Fin m) (w : Word)
    (hpt : ∀ j : Fin xs.length, (AC02Formula.var (idx j)).eval (wordAssignment w) = ev xs[j.val]) :
    (if isAnd then AC02Formula.andList ((List.finRange xs.length).map fun j => .var (idx j))
      else .orList ((List.finRange xs.length).map fun j => .var (idx j))).eval (wordAssignment w) =
      if isAnd then xs.all ev else xs.any ev := by
  cases isAnd
  · simp only [Bool.false_eq_true, ↓reduceIte, AC02Formula.eval, ac02_evalOr_eq_any, List.any_map]
    refine Bool.eq_iff_iff.mpr ?_
    simp only [List.any_eq_true, List.mem_finRange, true_and, Function.comp_apply]
    exact ⟨fun ⟨j, hj⟩ => ⟨xs[j.val], List.getElem_mem j.isLt, (hpt j) ▸ hj⟩,
      fun ⟨x, hx, hxe⟩ => let ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hx
        ⟨⟨i, hi⟩, (hpt ⟨i, hi⟩).symm ▸ he ▸ hxe⟩⟩
  · simp only [↓reduceIte, AC02Formula.eval, ac02_evalAnd_eq_all, List.all_map]
    refine Bool.eq_iff_iff.mpr ?_
    simp only [List.all_eq_true, List.mem_finRange, true_imp_iff, Function.comp_apply]
    exact ⟨fun hall x hx => let ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hx
        he ▸ (hpt ⟨i, hi⟩ ▸ hall ⟨i, hi⟩),
      fun hall j => (hpt j).symm ▸ hall _ (List.getElem_mem j.isLt)⟩

private abbrev AC0FormSpec (φ : SigmaB0Form) (dF kF : Nat) : Prop :=
  ∀ (n B D S : Nat), 2 ≤ B → 1 ≤ S → ∀ (ρ : Nat → Nat) (senv : Nat → List (AC02Formula n))
    (σFn : Word → Nat → Word), (∀ y, ρ y ≤ B) → (∀ U, (senv U).length ≤ B) →
    AC0EnvOk n D S senv σFn →
    let r := multiAC0CompileForm ρ senv φ
    r.hasNoXor = true ∧ r.depth ≤ D + dF ∧ r.size ≤ B ^ kF * S ∧
    ∀ x : Word, x.length = n → r.eval (wordAssignment x) = satSigmaB0 ρ (σFn x) φ

private theorem multiAC0_bin_spec (isAnd : Bool) (φ ψ : SigmaB0Form) (d₁ k₁ d₂ k₂ : Nat)
    (h₁ : AC0FormSpec φ d₁ k₁) (h₂ : AC0FormSpec ψ d₂ k₂) :
    ∀ (n B D S : Nat), 2 ≤ B → 1 ≤ S → ∀ (ρ : Nat → Nat) (senv : Nat → List (AC02Formula n))
      (σFn : Word → Nat → Word), (∀ y, ρ y ≤ B) → (∀ U, (senv U).length ≤ B) →
      AC0EnvOk n D S senv σFn →
      let r := if isAnd then AC02Formula.andList [multiAC0CompileForm ρ senv φ, multiAC0CompileForm ρ senv ψ]
        else .orList [multiAC0CompileForm ρ senv φ, multiAC0CompileForm ρ senv ψ]
      r.hasNoXor = true ∧ r.depth ≤ D + (max d₁ d₂ + 1) ∧ r.size ≤ B ^ (max k₁ k₂ + 2) * S ∧
      ∀ x : Word, x.length = n →
        r.eval (wordAssignment x) =
          if isAnd then satSigmaB0 ρ (σFn x) φ && satSigmaB0 ρ (σFn x) ψ
          else satSigmaB0 ρ (σFn x) φ || satSigmaB0 ρ (σFn x) ψ := by
  intro n B D S hB hS ρ senv σFn hρ hL hEnv
  obtain ⟨hno₁, hd₁, hs₁, he₁⟩ := h₁ n B D S hB hS ρ senv σFn hρ hL hEnv
  obtain ⟨hno₂, hd₂, hs₂, he₂⟩ := h₂ n B D S hB hS ρ senv σFn hρ hL hEnv
  let m := max k₁ k₂
  have hm1 : B ^ k₁ * S ≤ B ^ m * S :=
    Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
  have hm2 : B ^ k₂ * S ≤ B ^ m * S :=
    Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
  have hp : 1 ≤ B ^ m * S := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  have h4 : 4 ≤ B ^ 2 := Nat.pow_le_pow_left hB 2
  have hsz_common : 1 + ((multiAC0CompileForm ρ senv φ).size + ((multiAC0CompileForm ρ senv ψ).size + 0)) ≤
      B ^ (m + 2) * S := by
    calc _ ≤ 4 * (B ^ m * S) := by omega
      _ ≤ B ^ 2 * (B ^ m * S) := Nat.mul_le_mul_right _ h4
      _ = B ^ (m + 2) * S := by rw [← Nat.mul_assoc, Nat.pow_add, Nat.mul_comm (B ^ 2)]
  cases isAnd <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;>
    exact ⟨by simp [AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor, hno₁, hno₂],
      by dsimp only [AC02Formula.depth, AC02Formula.depth.maxDepth]; omega, hsz_common,
      fun x hx => by
        dsimp only [AC02Formula.eval, AC02Formula.eval.evalOr, AC02Formula.eval.evalAnd]
        rw [he₁ x hx, he₂ x hx]; first | rw [Bool.or_false] | rw [Bool.and_true]⟩

private theorem multiAC0_quant_spec (isAll : Bool) (x : Nat) (b : NumTerm) (φ : SigmaB0Form)
    (d₁ k₁ : Nat) (h₁ : AC0FormSpec φ d₁ k₁) :
    ∀ (n B D S : Nat), 2 ≤ B → 1 ≤ S → ∀ (ρ : Nat → Nat) (senv : Nat → List (AC02Formula n))
      (σFn : Word → Nat → Word), (∀ y, ρ y ≤ B) → (∀ U, (senv U).length ≤ B) →
      AC0EnvOk n D S senv σFn →
      let bound := b.evalLen ρ (fun U => (senv U).length)
      let fs := (List.range bound).map fun k => multiAC0CompileForm (updateEnv ρ x k) senv φ
      let r := if isAll then AC02Formula.andList fs else .orList fs
      r.hasNoXor = true ∧ r.depth ≤ D + (d₁ + 1) ∧ r.size ≤ B ^ (b.polyExp * (k₁ + 1) + 1) * S ∧
      ∀ xw : Word, xw.length = n →
        r.eval (wordAssignment xw) =
          if isAll then satSigmaB0 ρ (σFn xw) (.bAll x b φ)
          else satSigmaB0 ρ (σFn xw) (.bEx x b φ) := by
  intro n B D S hB hS ρ senv σFn hρ hL hEnv
  let eb := b.polyExp
  let bound := b.evalLen ρ (fun U => (senv U).length)
  let B' := B ^ eb
  have hbound : bound ≤ B' := numTerm_evalLen_le_pow_here b B hB ρ _ hρ hL
  have hB' : 2 ≤ B' := Nat.le_trans hB (Nat.le_self_pow (Nat.ne_of_gt b.polyExp_pos) B)
  have hBB' : B ≤ B' := Nat.le_self_pow (Nat.ne_of_gt b.polyExp_pos) B
  let fs := (List.range bound).map fun k => multiAC0CompileForm (updateEnv ρ x k) senv φ
  have hk_spec := fun k (hk : k < bound) =>
    h₁ n B' D S hB' hS _ senv σFn (updateEnv_le_bound ρ x k B B' hρ hBB' (by omega))
      (fun U => Nat.le_trans (hL U) hBB') hEnv
  have hmem : ∀ f ∈ fs, f.hasNoXor = true ∧ f.depth ≤ D + d₁ ∧ f.size ≤ B' ^ k₁ * S := by
    intro f hf; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hf
    have h := hk_spec k (List.mem_range.mp hk); exact ⟨h.1, h.2.1, h.2.2.1⟩
  have hsz_sum : ∀ {l : AC02Formula n → Nat},
      1 + AC02Formula.size.sumSize fs ≤ B ^ (eb * (k₁ + 1) + 1) * S := by
    intro _; have hsum := ac02_sumSize_le_of_mem fs fun f hf => (hmem f hf).2.2
    have hlen : fs.length = bound := by simp [fs]
    have hprod : bound * (B' ^ k₁ * S) ≤ B ^ (eb * (k₁ + 1)) * S := by
      have h1 : B' * B' ^ k₁ = B ^ (eb * (k₁ + 1)) := by
        dsimp only [B']; rw [← Nat.pow_succ', ← Nat.pow_mul]
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right S (Nat.le_trans (Nat.mul_le_mul_right _ hbound) (Nat.le_of_eq h1))
    have hp : 1 ≤ B ^ (eb * (k₁ + 1)) * S := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    calc 1 + AC02Formula.size.sumSize fs ≤ 1 + bound * (B' ^ k₁ * S) := by rw [← hlen]; omega
      _ ≤ 2 * (B ^ (eb * (k₁ + 1)) * S) := by omega
      _ ≤ B * (B ^ (eb * (k₁ + 1)) * S) := Nat.mul_le_mul_right _ hB
      _ = B ^ (eb * (k₁ + 1) + 1) * S := by rw [← Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm B]
  have hdep_le : 1 + AC02Formula.depth.maxDepth fs ≤ D + (d₁ + 1) := by
    have hmd := ac02_maxDepth_le_of_mem fs fun f hf => (hmem f hf).2.1; omega
  cases isAll <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;>
    refine ⟨ac02_allNoXor_of_mem fs fun f hf => (hmem f hf).1, hdep_le,
      hsz_sum (l := AC02Formula.size), fun xw hxw => ?_⟩
  · dsimp only [AC02Formula.eval, satSigmaB0]
    rw [ac02_evalOr_eq_any, hEnv.evalTerm_eq hxw ρ b, List.any_map]
    exact quant_range_eval false bound _ _ fun k hk => (hk_spec k hk).2.2.2 xw hxw
  · dsimp only [AC02Formula.eval, satSigmaB0]
    rw [ac02_evalAnd_eq_all, hEnv.evalTerm_eq hxw ρ b, List.all_map]
    exact quant_range_eval true bound _ _ fun k hk => (hk_spec k hk).2.2.2 xw hxw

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
      have hgb := mem_getD_bounds (P := fun f => f.hasNoXor = true ∧ f.depth ≤ D ∧ f.size ≤ S)
        (senv U) (t.evalLen ρ fun V => (senv V).length) (.const false)
        (fun f hf => hEnv.1 U f hf) ⟨rfl, Nat.zero_le _, by simp [AC02Formula.size]; exact hS⟩
      refine ⟨hgb.1, hgb.2.1, by simpa using hgb.2.2, fun x hx => ?_⟩
      dsimp only [satSigmaB0]
      rw [hEnv.evalTerm_eq hx ρ t, ← hEnv.2 x hx U,
        getD_eval_eq_lookup (fun f : AC02Formula n => f.eval (wordAssignment x)) (.const false) rfl]
  | neg φ ih =>
      obtain ⟨d₁, k₁, h₁⟩ := ih
      refine ⟨d₁, k₁ + 1, fun n B D S hB hS ρ senv σFn hρ hL hEnv => ?_⟩
      obtain ⟨hno, hdep, hsz, hev⟩ := h₁ n B D S hB hS ρ senv σFn hρ hL hEnv
      have hp : 1 ≤ B ^ k₁ * S := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      refine ⟨hno, hdep, ?_, fun x hx => by
        dsimp only [multiAC0CompileForm, AC02Formula.eval, satSigmaB0]; rw [hev x hx]⟩
      dsimp only [multiAC0CompileForm, AC02Formula.size]
      calc _ ≤ 2 * (B ^ k₁ * S) := by omega
        _ ≤ B * (B ^ k₁ * S) := Nat.mul_le_mul_right _ hB
        _ = B ^ (k₁ + 1) * S := by rw [← Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm B]
  | and φ ψ ih₁ ih₂ =>
      obtain ⟨d₁, k₁, h₁⟩ := ih₁; obtain ⟨d₂, k₂, h₂⟩ := ih₂
      exact ⟨max d₁ d₂ + 1, max k₁ k₂ + 2, multiAC0_bin_spec true φ ψ d₁ k₁ d₂ k₂ h₁ h₂⟩
  | or φ ψ ih₁ ih₂ =>
      obtain ⟨d₁, k₁, h₁⟩ := ih₁; obtain ⟨d₂, k₂, h₂⟩ := ih₂
      exact ⟨max d₁ d₂ + 1, max k₁ k₂ + 2, multiAC0_bin_spec false φ ψ d₁ k₁ d₂ k₂ h₁ h₂⟩
  | bAll x b φ ih =>
      obtain ⟨d₁, k₁, h₁⟩ := ih
      exact ⟨d₁ + 1, b.polyExp * (k₁ + 1) + 1, multiAC0_quant_spec true x b φ d₁ k₁ h₁⟩
  | bEx x b φ ih =>
      obtain ⟨d₁, k₁, h₁⟩ := ih
      exact ⟨d₁ + 1, b.polyExp * (k₁ + 1) + 1, multiAC0_quant_spec false x b φ d₁ k₁ h₁⟩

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

private theorem multiAC0_getD_ok {n D dM kM k' B S : Nat}
    (o : List (AC02Formula n)) (d' : Nat) (hdm : d' ≤ dM) (hkm : k' ≤ kM)
    (hB : 1 ≤ B ^ kM * S) (hBpos : 1 ≤ B)
    (ho : ∀ f ∈ o, f.hasNoXor = true ∧ f.depth ≤ D + d' ∧ f.size ≤ B ^ k' * S) (i : Nat) :
    (o.getD i (.const false)).hasNoXor = true ∧ (o.getD i (.const false)).depth ≤ D + dM ∧
      (o.getD i (.const false)).size ≤ B ^ kM * S := by
  by_cases hlt : i < o.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    have ⟨r1, r2, r3⟩ := ho _ (List.getElem_mem hlt)
    exact ⟨r1, by omega, Nat.le_trans r3 (Nat.mul_le_mul_right S (Nat.pow_le_pow_right hBpos hkm))⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    exact ⟨rfl, Nat.zero_le _, hB⟩

private theorem multiAC0_ite_body {n B D S dM kM d₁ k₁ d₂ k₂ eT : Nat} (hB : 2 ≤ B) (hS : 1 ≤ S)
    (L : Nat) (hL_le : L ≤ B ^ eT)
    (fc : AC02Formula n) (o₁ o₂ : List (AC02Formula n))
    (hdM₁ : d₁ ≤ dM) (hdM₂ : d₂ ≤ dM) (hkM₁ : k₁ ≤ kM) (hkM₂ : k₂ ≤ kM)
    (hnoc : fc.hasNoXor = true) (hdc : fc.depth ≤ D + dM) (hszc : fc.size ≤ B ^ kM * S)
    (ho₁ : ∀ f ∈ o₁, f.hasNoXor = true ∧ f.depth ≤ D + d₁ ∧ f.size ≤ B ^ k₁ * S)
    (ho₂ : ∀ f ∈ o₂, f.hasNoXor = true ∧ f.depth ≤ D + d₂ ∧ f.size ≤ B ^ k₂ * S) :
    let outs := (List.range L).map fun i => ac02Mux fc (o₁.getD i (.const false)) (o₂.getD i (.const false))
    outs.length = L ∧ outs.length ≤ B ^ eT ∧
    ∀ f ∈ outs, f.hasNoXor = true ∧ f.depth ≤ D + (dM + 2) ∧ f.size ≤ B ^ (kM + 3) * S := by
  let SM := B ^ kM * S
  have hSM_pos : 1 ≤ SM := Nat.mul_pos (Nat.pow_pos (by omega)) hS
  have h8 : 8 ≤ B ^ 3 := Nat.pow_le_pow_left hB 3
  refine ⟨by simp, by simp; exact hL_le, fun f hf => ?_⟩
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
  have g1 := multiAC0_getD_ok o₁ d₁ hdM₁ hkM₁ hSM_pos (by omega) ho₁ i
  have g2 := multiAC0_getD_ok o₂ d₂ hdM₂ hkM₂ hSM_pos (by omega) ho₂ i
  refine ⟨by rw [ac02Mux_hasNoXor, hnoc, g1.1, g2.1]; rfl,
    Nat.le_trans (ac02Mux_depth_le _ _ _) (by omega), ?_⟩
  rw [ac02Mux_size]
  calc 2 * fc.size + (o₁.getD i (.const false)).size + (o₂.getD i (.const false)).size + 4
        ≤ 8 * SM := by omega
    _ ≤ B ^ 3 * SM := Nat.mul_le_mul_right SM h8
    _ = B ^ (kM + 3) * S := by dsimp only [SM]; rw [← Nat.mul_assoc, Nat.pow_add, Nat.mul_comm (B ^ 3)]

private abbrev AC0WitSpec (w : SOWit .v0) (dW lW kW : Nat) : Prop :=
  ∀ (n B D S : Nat), 2 ≤ B → 1 ≤ S → ∀ (ρ : Nat → Nat) (senv : Nat → List (AC02Formula n))
    (σFn : Word → Nat → Word), (∀ y, ρ y ≤ B) → (∀ U, (senv U).length ≤ B) →
    AC0EnvOk n D S senv σFn →
    let outs := multiAC0CompileSOWit ρ senv w
    outs.length = w.lenTerm.evalLen ρ (fun U => (senv U).length) ∧ outs.length ≤ B ^ lW ∧
    (∀ f ∈ outs, f.hasNoXor = true ∧ f.depth ≤ D + dW ∧ f.size ≤ B ^ kW * S) ∧
    ∀ x : Word, x.length = n → outs.map (·.eval (wordAssignment x)) = w.eval ρ (σFn x)

private theorem multiAC0_strDef_spec (F : SigmaB0StrDef) (dF kF : Nat) (hF : AC0FormSpec F.bitForm dF kF) :
    AC0WitSpec (.strDef F) dF F.lenTerm.polyExp (F.lenTerm.polyExp * kF) := by
  intro n B D S hB hS ρ senv σFn hρ hL hEnv
  let eL := F.lenTerm.polyExp; let L := F.lenTerm.evalLen ρ (fun U => (senv U).length); let B' := B ^ eL
  have hL_le : L ≤ B' := numTerm_evalLen_le_pow_here F.lenTerm B hB ρ _ hρ hL
  have hB' : 2 ≤ B' := Nat.le_trans hB (Nat.le_self_pow (Nat.ne_of_gt F.lenTerm.polyExp_pos) B)
  have hBB' : B ≤ B' := Nat.le_self_pow (Nat.ne_of_gt F.lenTerm.polyExp_pos) B
  have hi_spec := fun i (hilt : i < L) =>
    hF n B' D S hB' hS _ senv σFn
      (updateEnv_le_bound ρ F.bitVar i B B' hρ hBB' (by omega)) (fun U => Nat.le_trans (hL U) hBB') hEnv
  dsimp only [multiAC0CompileSOWit, SOWit.lenTerm]
  refine ⟨by simp, by simp; exact hL_le, fun f hf => ?_, fun x hx => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
    obtain ⟨r1, r2, r3, _⟩ := hi_spec i (List.mem_range.mp hi)
    have hpow : B' ^ kF = B ^ (eL * kF) := by dsimp only [B']; rw [← Nat.pow_mul]
    exact ⟨r1, r2, by rw [hpow] at r3; exact r3⟩
  · dsimp only [SOWit.eval, SigmaB0StrDef.eval]
    rw [hEnv.evalTerm_eq hx ρ F.lenTerm, List.map_map]
    exact List.map_congr_left fun i hi => (hi_spec i (List.mem_range.mp hi)).2.2.2 x hx

private theorem multiAC0_ite_spec (cond : SigmaB0Form) (t : NumTerm) (w₁ w₂ : SOWit .v0)
    (dc kc d₁ l₁ k₁ d₂ l₂ k₂ : Nat)
    (hc : AC0FormSpec cond dc kc) (h₁ : AC0WitSpec w₁ d₁ l₁ k₁) (h₂ : AC0WitSpec w₂ d₂ l₂ k₂) :
    AC0WitSpec (.ite cond t w₁ w₂) (max dc (max d₁ d₂) + 2) t.polyExp (max kc (max k₁ k₂) + 3) := by
  intro n B D S hB hS ρ senv σFn hρ hL hEnv
  let dM := max dc (max d₁ d₂); let kM := max kc (max k₁ k₂)
  obtain ⟨hnoc, hdc, hszc, hevc⟩ := hc n B D S hB hS ρ senv σFn hρ hL hEnv
  obtain ⟨_, _, ho₁, hev₁⟩ := h₁ n B D S hB hS ρ senv σFn hρ hL hEnv
  obtain ⟨_, _, ho₂, hev₂⟩ := h₂ n B D S hB hS ρ senv σFn hρ hL hEnv
  have hfc_sz : (multiAC0CompileForm ρ senv cond).size ≤ B ^ kM * S :=
    Nat.le_trans hszc (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (max3_le kc k₁ k₂).1))
  have hbd := multiAC0_ite_body (dM := dM) (kM := kM) (eT := t.polyExp) hB hS
    (t.evalLen ρ fun U => (senv U).length) (numTerm_evalLen_le_pow_here t B hB ρ _ hρ hL)
    (multiAC0CompileForm ρ senv cond) (multiAC0CompileSOWit ρ senv w₁) (multiAC0CompileSOWit ρ senv w₂)
    (max3_le dc d₁ d₂).2.1 (max3_le dc d₁ d₂).2.2 (max3_le kc k₁ k₂).2.1 (max3_le kc k₁ k₂).2.2
    hnoc (Nat.le_trans hdc (by have := (max3_le dc d₁ d₂).1; omega)) hfc_sz ho₁ ho₂
  dsimp only [multiAC0CompileSOWit, SOWit.lenTerm]
  refine ⟨hbd.1, hbd.2.1, hbd.2.2, fun x hx => ?_⟩
  dsimp only [SOWit.eval]; rw [hEnv.evalTerm_eq hx ρ t]
  exact ite_mux_list_eval (·.eval (wordAssignment x)) ac02Mux (.const false) rfl
    (fun c a b => ac02Mux_eval (wordAssignment x) c a b) _ _ _ _ _ _ _ (hevc x hx) (hev₁ x hx) (hev₂ x hx)

private theorem multiAC0_iteSat_spec (Y : Nat) (cand : SOWit .v0) (φ : SigmaB0Form)
    (t : NumTerm) (w₁ w₂ : SOWit .v0) (dC lC kC dφ kφ d₁ l₁ k₁ d₂ l₂ k₂ : Nat)
    (hC : AC0WitSpec cand dC lC kC) (hφ : AC0FormSpec φ dφ kφ)
    (h₁ : AC0WitSpec w₁ d₁ l₁ k₁) (h₂ : AC0WitSpec w₂ d₂ l₂ k₂) :
    AC0WitSpec (.iteSat Y cand φ t w₁ w₂)
      (max (dC + dφ) (max d₁ d₂) + 2) t.polyExp (max (max 1 lC * kφ + kC) (max k₁ k₂) + 3) := by
  intro n B D S hB hS ρ senv σFn hρ hL hEnv
  let eC := max 1 lC; let dM := max (dC + dφ) (max d₁ d₂); let kM := max (eC * kφ + kC) (max k₁ k₂)
  obtain ⟨_, hlC, hoC, hevC⟩ := hC n B D S hB hS ρ senv σFn hρ hL hEnv
  set oC := multiAC0CompileSOWit ρ senv cand; let B' := B ^ eC
  have hB' : 2 ≤ B' := Nat.le_trans hB (Nat.le_self_pow (by omega) B)
  have hBB' : B ≤ B' := Nat.le_self_pow (by omega) B
  have hSC_pos : 1 ≤ B ^ kC * S := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  have hEnvC := hEnv.update Y oC (fun x => cand.eval ρ (σFn x)) (Nat.pow_pos (by omega)) hoC hevC
  have hLC := updateEnv_len_le senv Y oC B lC (by omega) hL hlC
  obtain ⟨hnoφ, hdφ, hszφ, hevφ⟩ := hφ n B' (D + dC) (B ^ kC * S) hB' hSC_pos ρ
    (updateEnv senv Y oC) _ (fun y => Nat.le_trans (hρ y) hBB') hLC hEnvC
  obtain ⟨_, _, ho₁, hev₁⟩ := h₁ n B D S hB hS ρ senv σFn hρ hL hEnv
  obtain ⟨_, _, ho₂, hev₂⟩ := h₂ n B D S hB hS ρ senv σFn hρ hL hEnv
  have hφ_sz : (multiAC0CompileForm ρ (updateEnv senv Y oC) φ).size ≤ B ^ kM * S := by
    have hpow : B' ^ kφ * (B ^ kC * S) = B ^ (eC * kφ + kC) * S := by
      dsimp only [B']; rw [← Nat.mul_assoc, ← Nat.pow_mul, ← Nat.pow_add]
    rw [hpow] at hszφ
    exact Nat.le_trans hszφ (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)))
  have hbd := multiAC0_ite_body (dM := dM) (kM := kM) (eT := t.polyExp) hB hS
    (t.evalLen ρ fun U => (senv U).length) (numTerm_evalLen_le_pow_here t B hB ρ _ hρ hL)
    (multiAC0CompileForm ρ (updateEnv senv Y oC) φ) (multiAC0CompileSOWit ρ senv w₁) (multiAC0CompileSOWit ρ senv w₂)
    (max3_le _ d₁ d₂).2.1 (max3_le _ d₁ d₂).2.2 (max3_le _ k₁ k₂).2.1 (max3_le _ k₁ k₂).2.2
    hnoφ (by have hdm : dC + dφ ≤ dM := Nat.le_max_left _ _; omega) hφ_sz ho₁ ho₂
  dsimp only [multiAC0CompileSOWit, SOWit.lenTerm]
  refine ⟨hbd.1, hbd.2.1, hbd.2.2, fun x hx => ?_⟩
  dsimp only [SOWit.eval]; rw [hEnv.evalTerm_eq hx ρ t]
  exact ite_mux_list_eval (·.eval (wordAssignment x)) ac02Mux (.const false) rfl
    (fun c a b => ac02Mux_eval (wordAssignment x) c a b) _ _ _ _ _ _ _ (hevφ x hx) (hev₁ x hx) (hev₂ x hx)

private theorem multiAC0_letStr_spec (Z : Nat) (t : NumTerm) (ht : NumTerm.hasStrVar Z t = false)
    (g body : SOWit .v0) (dg lg kg db lb kb : Nat)
    (hg : AC0WitSpec g dg lg kg) (hb : AC0WitSpec body db lb kb) :
    AC0WitSpec (.letStr Z t ht g body) (dg + db) t.polyExp (max 1 lg * kb + kg) := by
  intro n B D S hB hS ρ senv σFn hρ hL hEnv
  let eg := max 1 lg
  obtain ⟨_, hlg, hog, hevg⟩ := hg n B D S hB hS ρ senv σFn hρ hL hEnv
  set og := multiAC0CompileSOWit ρ senv g; let B' := B ^ eg
  have hB' : 2 ≤ B' := Nat.le_trans hB (Nat.le_self_pow (by omega) B)
  have hBB' : B ≤ B' := Nat.le_self_pow (by omega) B
  have hSg_pos : 1 ≤ B ^ kg * S := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  have hEnvg := hEnv.update Z og (fun x => g.eval ρ (σFn x)) (Nat.pow_pos (by omega)) hog hevg
  have hLg := updateEnv_len_le senv Z og B lg (by omega) hL hlg
  obtain ⟨_, _, hob, hevb⟩ := hb n B' (D + dg) (B ^ kg * S) hB' hSg_pos ρ
    (updateEnv senv Z og) _ (fun y => Nat.le_trans (hρ y) hBB') hLg hEnvg
  set ob := multiAC0CompileSOWit ρ (updateEnv senv Z og) body
  let L := t.evalLen ρ (fun U => (senv U).length)
  have hlen : (ob.take L ++ List.replicate (L - ob.length) (AC02Formula.const false)).length = L :=
    len_take_rep ob L _
  have hpow : B' ^ kb * (B ^ kg * S) = B ^ (eg * kb + kg) * S := by
    dsimp only [B']; rw [← Nat.mul_assoc, ← Nat.pow_mul, ← Nat.pow_add]
  dsimp only [multiAC0CompileSOWit, SOWit.lenTerm]
  refine ⟨hlen, by rw [hlen]; exact numTerm_evalLen_le_pow_here t B hB ρ _ hρ hL,
    all_take_append_rep ob L (.const false)
      (fun f hf => have ⟨r1, r2, r3⟩ := hob f hf; ⟨r1, by omega, by rwa [hpow] at r3⟩)
      ⟨rfl, Nat.zero_le _, Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)⟩,
    fun x hx => ?_⟩
  · dsimp only [SOWit.eval]; rw [hEnv.evalTerm_eq hx ρ t]
    exact padToLen_eval_take_rep (·.eval (wordAssignment x)) (.const false) rfl ob L _ (hevb x hx)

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
            (AC02Formula.const false)).length = t.evalLen ρ (fun U => (senv U).length) :=
        len_take_rep (senv Z) _ _
      refine ⟨hlen, by rw [hlen]; exact numTerm_evalLen_le_pow_here t B hB ρ _ hρ hL,
        all_take_append_rep (senv Z) _ (.const false)
          (fun f hf => have ⟨r1, r2, r3⟩ := hEnv.1 Z f hf; ⟨r1, by omega, by simpa using r3⟩)
          ⟨rfl, Nat.zero_le _, by simp [AC02Formula.size]; exact hS⟩,
        fun x hx => ?_⟩
      · dsimp only [SOWit.eval]; rw [hEnv.evalTerm_eq hx ρ t]
        exact padToLen_eval_take_rep (·.eval (wordAssignment x)) (.const false) rfl (senv Z) _ _ (hEnv.2 x hx Z)
  | strDef F =>
      obtain ⟨dF, kF, hF⟩ := multiAC0CompileForm_spec F.bitForm
      exact ⟨dF, F.lenTerm.polyExp, F.lenTerm.polyExp * kF, multiAC0_strDef_spec F dF kF hF⟩
  | ite cond t w₁ w₂ ih₁ ih₂ =>
      obtain ⟨dc, kc, hc⟩ := multiAC0CompileForm_spec cond
      obtain ⟨d₁, l₁, k₁, h₁⟩ := ih₁; obtain ⟨d₂, l₂, k₂, h₂⟩ := ih₂
      exact ⟨_, _, _, multiAC0_ite_spec cond t w₁ w₂ dc kc d₁ l₁ k₁ d₂ l₂ k₂ hc h₁ h₂⟩
  | iteSat Y cand φ t w₁ w₂ ihC ih₁ ih₂ =>
      obtain ⟨dC, lC, kC, hC⟩ := ihC; obtain ⟨dφ, kφ, hφ⟩ := multiAC0CompileForm_spec φ
      obtain ⟨d₁, l₁, k₁, h₁⟩ := ih₁; obtain ⟨d₂, l₂, k₂, h₂⟩ := ih₂
      exact ⟨_, _, _, multiAC0_iteSat_spec Y cand φ t w₁ w₂ dC lC kC dφ kφ d₁ l₁ k₁ d₂ l₂ k₂ hC hφ h₁ h₂⟩
  | letStr Z t hC g body ihg ihb =>
      obtain ⟨dg, lg, kg, hg⟩ := ihg; obtain ⟨db, lb, kb, hb⟩ := ihb
      exact ⟨_, _, _, multiAC0_letStr_spec Z t hC g body dg lg kg db lb kb hg hb⟩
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
  obtain ⟨hnox, hdep_φ, hsz_φ⟩ := ac02_combine_outer_ok isAnd vars
    fun f hf => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; exact ⟨rfl, le_rfl, le_rfl⟩
  have hlen_v : vars.length = cs.length := by simp [vars]
  rw [hlen_v] at hsz_φ
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ac02ToTC0_spec _ hnox
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := composeTC0_spec (ac02ToTC0 _) n cs D W S 1 1 (cs.length + 1)
    h1 h2 (Nat.le_trans h3 hdep_φ) (Nat.le_trans h4 hsz_φ) h5 hwf hvc hdep hsz hwt
  refine ⟨r1, r2, by dsimp only [tc0CombineCircuit]; omega, by dsimp only [tc0CombineCircuit]; omega,
    r5, fun x hx => ?_⟩
  dsimp only [tc0CombineCircuit]; rw [r6 x hx, h6]
  exact eval_combine_fin_eq isAnd cs (·.eval x) (fun j => ⟨n + j.val, by omega⟩) _ fun j => by
    dsimp only [AC02Formula.eval, wordAssignment, OracleCircuit.lookup]
    rw [List.getElem?_append_right (by omega), hx, Nat.add_sub_cancel_left,
      List.getElem?_map, List.getElem?_eq_getElem j.isLt, Option.map_some, Option.getD_some]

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

private theorem tc0NumOnesBitOuter_wf (n m k : Nat) :
    (tc0NumOnesBitOuter n m k).WellFormed := by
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
  have hL1 : (gsIn ++ gsGe).length = 2 * m + 1 := by simp [hlenIn, hlenGe]; omega
  have hL2 : (gsIn ++ gsGe ++ gsLe).length = 3 * m + 2 := by simp [List.length_append, hL1, hlenLe]; omega
  have hL3 : (gsIn ++ gsGe ++ gsLe ++ gsEq).length = 4 * m + 3 := by simp [List.length_append, hL2, hlenEq]; omega
  have hlenAll : allGs.length = 4 * m + 4 := by dsimp only [allGs]; rw [List.length_append, hL3]; rfl
  refine ⟨by change 4 * m + 3 < allGs.length; omega, fun ⟨i, hi⟩ => ?_⟩
  have hi' : i < allGs.length := hi
  change (allGs[i]'hi').valid (n + m) i = true
  dsimp only [allGs]
  rcases Nat.lt_or_ge i m with h1 | h1
  · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
      List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
    simp [gsIn, TC0GateOp.valid]; omega
  · rcases Nat.lt_or_ge i (2 * m + 1) with h2 | h2
    · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
        List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      simp only [hlenIn, gsGe, List.getElem_map, List.getElem_range, TC0GateOp.valid,
        List.length_range, List.length_replicate, Bool.and_eq_true, List.all_eq_true,
        List.mem_range, decide_eq_true_eq]
      exact ⟨trivial, fun s hs => by omega⟩
    · rcases Nat.lt_or_ge i (3 * m + 2) with h3 | h3
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
          List.getElem_append_right (by omega)]
        simp only [hL1, gsLe, List.getElem_map, List.getElem_range, TC0GateOp.valid,
          List.length_range, List.length_replicate, Bool.and_eq_true,
          List.all_eq_true, List.mem_range, decide_eq_true_eq]
        exact ⟨trivial, fun s hs => by omega⟩
      · rcases Nat.lt_or_ge i (4 * m + 3) with h4 | h4
        · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          simp only [hL2, gsEq, List.getElem_map, List.getElem_range, TC0GateOp.valid,
            List.length_cons, List.length_nil, Bool.and_eq_true, List.all_eq_true,
            List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
          exact ⟨trivial, fun s hs => by rcases hs with rfl | rfl <;> omega⟩
        · have hi_eq : i = 4 * m + 3 := by omega
          rw [List.getElem_append_right (by omega), List.getElem_singleton]
          simp only [gOr, TC0GateOp.valid, List.length_replicate, Bool.and_eq_true,
            List.all_eq_true, decide_eq_true_eq]
          refine ⟨trivial, fun s hs => ?_⟩
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
          have hcm : c < m + 1 := List.mem_range.mp (List.mem_filter.mp hc).1; omega

private theorem tc0NumOnesBitOuter_depth (n m k : Nat) :
    (tc0NumOnesBitOuter n m k).depth ≤ 3 := by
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
  dsimp only [tc0NumOnesBitOuter, TC0Circuit.depth]
  have hd0 : ∀ d ∈ tc0Depths gsIn, d ≤ 0 := by
    have := tc0Depths_append_bound [] gsIn 0 (fun _ h => by cases h)
      fun g _ hg _ => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; exact le_rfl
    simpa using this
  have hgetD_le : ∀ (base : List TC0GateOp) (sfx : List Nat) (d0 : Nat),
      (∀ d ∈ tc0Depths base, d ≤ d0) → ∀ s < base.length, (tc0Depths base ++ sfx).getD s 0 ≤ d0 :=
    fun base sfx d0 h s hs => by
      have hslt : s < (tc0Depths base).length := by rw [tc0Depths_length_here]; exact hs
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hslt, ← List.getD_eq_getElem?_getD]
      exact tc0Depths_getD_le_of_mem _ d0 h s
  have hd1 : ∀ d ∈ tc0Depths (gsIn ++ (gsGe ++ gsLe)), d ≤ 1 := by
    refine tc0Depths_append_bound gsIn (gsGe ++ gsLe) 1
      (fun d hd => Nat.le_trans (hd0 d hd) (Nat.zero_le 1)) fun g sfx hg _ => ?_
    have hsrc0 : ∀ s ∈ List.range m, (tc0Depths gsIn ++ sfx).getD s 0 ≤ 0 := fun s hs =>
      hgetD_le gsIn sfx 0 hd0 s (by rw [hlenIn]; exact List.mem_range.mp hs)
    rcases List.mem_append.mp hg with h1 | h2 <;>
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ‹_› <;> exact tc0GateDepth_ltf_le_of_all _ _ _ _ 0 hsrc0
  have hd1' : ∀ d ∈ tc0Depths (gsIn ++ gsGe ++ gsLe), d ≤ 1 := by simpa [List.append_assoc] using hd1
  have hd2 : ∀ d ∈ tc0Depths ((gsIn ++ gsGe ++ gsLe) ++ gsEq), d ≤ 2 := by
    refine tc0Depths_append_bound (gsIn ++ gsGe ++ gsLe) gsEq 2
      (fun d hd => Nat.le_trans (hd1' d hd) (by omega)) fun g sfx hg _ => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
    have hcm : c < m + 1 := List.mem_range.mp hc
    refine tc0GateDepth_ltf_le_of_all _ _ _ _ 1 fun s hs =>
      hgetD_le _ sfx 1 hd1' s (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rw [List.length_append, List.length_append, hlenIn, hlenGe, hlenLe]
        rcases hs with rfl | rfl <;> omega)
  have hd3 : ∀ d ∈ tc0Depths ((gsIn ++ gsGe ++ gsLe ++ gsEq) ++ [gOr]), d ≤ 3 := by
    refine tc0Depths_append_bound (gsIn ++ gsGe ++ gsLe ++ gsEq) [gOr] 3
      (fun d hd => Nat.le_trans (hd2 d hd) (by omega)) fun g sfx hg _ => ?_
    rw [List.mem_singleton.mp hg]
    refine tc0GateDepth_ltf_le_of_all _ _ _ _ 2 fun s hs => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
      have hcm : c < m + 1 := List.mem_range.mp (List.mem_filter.mp hc).1
      exact hgetD_le _ sfx 2 hd2 _ (by
        rw [List.length_append, List.length_append, List.length_append, hlenIn, hlenGe, hlenLe, hlenEq]; omega)
  exact foldl_max_le_of_all_here 3 _ 0 (Nat.zero_le 3) hd3

private theorem tc0NumOnesBitOuter_weight (n m k : Nat) :
    (tc0NumOnesBitOuter n m k).maxAbsWeight ≤ 1 := by
  dsimp only [tc0NumOnesBitOuter]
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

/-- Exact specification of `tc0NumOnesBitOuter`: well-formed, depth `≤ 3`, `4 * m + 4` gates,
unit weight (`maxAbsWeight ≤ 1`), and exact Hamming-weight bit evaluation on `x ++ y`. -/
theorem tc0NumOnesBitOuter_spec (n m k : Nat) :
    let C := tc0NumOnesBitOuter n m k
    C.WellFormed ∧ C.varCount = n + m ∧ C.depth ≤ 3 ∧ C.gates.length ≤ 4 * m + 4 ∧
    C.maxAbsWeight ≤ 1 ∧
    ∀ (x y : Word), x.length = n → y.length = m →
      C.eval (x ++ y) = (countOnesPrefix y m).testBit k := by
  have heval (n m k : Nat) (x y : Word) (hx : x.length = n) (hy : y.length = m) :
      (tc0NumOnesBitOuter n m k).eval (x ++ y) = (countOnesPrefix y m).testBit k := by
    let gsIn := (List.range m).map fun j => TC0GateOp.input (n + j)
    let gsGe := (List.range (m + 1)).map fun c =>
      TC0GateOp.ltf (List.range m) (List.replicate m 1) (Int.ofNat c)
    let gsLe := (List.range (m + 1)).map fun c =>
      TC0GateOp.ltf (List.range m) (List.replicate m (-1)) (-(Int.ofNat c))
    let gsEq := (List.range (m + 1)).map fun c =>
      TC0GateOp.ltf [m + c, 2 * m + 1 + c] [1, 1] 2
    let ones := ((List.range (m + 1)).filter fun c => c.testBit k).map fun c => 3 * m + 2 + c
    let gOr := TC0GateOp.ltf ones (List.replicate ones.length 1) 1
    dsimp only [tc0NumOnesBitOuter, TC0Circuit.eval]
    set z := x ++ y; set cnt := countOnesPrefix y m
    have hcnt_eq : ((List.range m).filter (OracleCircuit.lookup y)).length = cnt :=
      (countOnesPrefix_eq_filter_range y m (le_of_eq hy.symm)).symm
    have hcnt_le : cnt ≤ m := by rw [← hcnt_eq]; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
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
    have hfil : ∀ sfx, (List.range m).filter (OracleCircuit.lookup (y ++ sfx)) =
        (List.range m).filter (OracleCircuit.lookup y) := fun sfx =>
      List.filter_congr fun u hu => hlookup_pref y sfx u (by rw [hy]; exact List.mem_range.mp hu)
    have hevGe : tc0EvalGates z gsGe y = y ++ vGe := by
      have h := tc0EvalGates_map_const_step z y gsGe
        (fun g => match g with | .ltf _ _ th => decide (th ≤ Int.ofNat cnt) | _ => false)
        fun g acc hg ⟨sfx, hsfx⟩ => by
          obtain ⟨c, _, rfl⟩ := List.mem_map.mp hg
          dsimp only [TC0GateOp.eval]
          have hltf := ltfWireSum_ones_here acc (List.range m); simp only [List.length_range] at hltf
          rw [hltf, hsfx, hfil, hcnt_eq]
      rw [h]; exact congrArg (y ++ ·) (by dsimp only [gsGe, vGe]; rw [List.map_map]; rfl)
    have hevLe : tc0EvalGates z gsLe (y ++ vGe) = (y ++ vGe) ++ vLe := by
      have h := tc0EvalGates_map_const_step z (y ++ vGe) gsLe
        (fun g => match g with | .ltf _ _ th => decide (th ≤ -(Int.ofNat cnt)) | _ => false)
        fun g acc hg ⟨sfx, hsfx⟩ => by
          obtain ⟨c, _, rfl⟩ := List.mem_map.mp hg
          dsimp only [TC0GateOp.eval]
          have hltf := ltfWireSum_negOnes_here acc (List.range m); simp only [List.length_range] at hltf
          rw [hltf, hsfx, List.append_assoc, hfil, hcnt_eq]
      rw [h]; exact congrArg ((y ++ vGe) ++ ·) (by dsimp only [gsLe, vLe]; rw [List.map_map]; rfl)
    have hevEq : tc0EvalGates z gsEq (y ++ vGe ++ vLe) = (y ++ vGe ++ vLe) ++ vEq := by
      have h := tc0EvalGates_map_const_step z (y ++ vGe ++ vLe) gsEq
        (fun g => match g with | .ltf (w₁ :: _) _ _ => decide (cnt = w₁ - m) | _ => false)
        fun g acc hg ⟨sfx, hsfx⟩ => by
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
          have hcm : c < m + 1 := List.mem_range.mp hc
          dsimp only [TC0GateOp.eval, ltfWireSum, intSum]
          simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil, hsfx]
          have hlen_ygl : (y ++ vGe ++ vLe).length = 3 * m + 2 := by simp [hy, vGe, vLe]; omega
          have hlk1 : OracleCircuit.lookup ((y ++ vGe ++ vLe) ++ sfx) (m + c) =
              decide (Int.ofNat c ≤ Int.ofNat cnt) := by
            rw [hlookup_pref _ _ _ (by omega)]
            dsimp only [OracleCircuit.lookup]
            rw [List.getElem?_append_left (by simp [hy, vGe]; omega),
              List.getElem?_append_right (by omega), hy, Nat.add_sub_cancel_left]
            simp [vGe, List.getElem?_map, List.getElem?_range hcm]
          have hlk2 : OracleCircuit.lookup ((y ++ vGe ++ vLe) ++ sfx) (2 * m + 1 + c) =
              decide (-(Int.ofNat c) ≤ -(Int.ofNat cnt)) := by
            rw [hlookup_pref _ _ _ (by omega)]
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
      rw [h]
      exact congrArg ((y ++ vGe ++ vLe) ++ ·) (by
        dsimp only [gsEq, vEq]; rw [List.map_map]; apply List.map_congr_left; intro c _
        simp only [Function.comp_apply, Nat.add_sub_cancel_left])
    have hall_ev : tc0EvalGates z (gsIn ++ gsGe ++ gsLe ++ gsEq ++ [gOr]) [] =
        (y ++ vGe ++ vLe ++ vEq) ++ [gOr.eval z (y ++ vGe ++ vLe ++ vEq)] := by
      dsimp only [tc0EvalGates]
      rw [List.foldl_append, List.foldl_append, List.foldl_append, List.foldl_append]
      change tc0EvalGates z [gOr] (tc0EvalGates z gsEq (tc0EvalGates z gsLe
        (tc0EvalGates z gsGe (tc0EvalGates z gsIn [])))) = _
      rw [hevIn, hevGe, hevLe, hevEq]; rfl
    rw [hall_ev]
    have hpre_len : (y ++ vGe ++ vLe ++ vEq).length = 4 * m + 3 := by simp [hy, vGe, vLe, vEq]; omega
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
    apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq]
    constructor
    · intro hge
      have hne : ones.filter (OracleCircuit.lookup (y ++ vGe ++ vLe ++ vEq)) ≠ [] := fun h => by
        have h1 := Int.ofNat_le.mp hge; rw [h] at h1; simp at h1
      obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨hw1, hw2⟩ := List.mem_filter.mp hw
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hw1
      obtain ⟨hcr, hcb⟩ := List.mem_filter.mp hc
      rw [hones_lk c (List.mem_range.mp hcr)] at hw2
      exact (of_decide_eq_true hw2) ▸ hcb
    · intro hbit
      have hmem : 3 * m + 2 + cnt ∈ ones.filter (OracleCircuit.lookup (y ++ vGe ++ vLe ++ vEq)) :=
        List.mem_filter.mpr ⟨List.mem_map.mpr ⟨cnt, List.mem_filter.mpr
          ⟨List.mem_range.mpr (by omega), hbit⟩, rfl⟩,
          by rw [hones_lk cnt (by omega)]; exact decide_eq_true rfl⟩
      exact Int.ofNat_le.mpr (Nat.succ_le_of_lt (List.length_pos_of_mem hmem))
  exact ⟨tc0NumOnesBitOuter_wf n m k, rfl, tc0NumOnesBitOuter_depth n m k,
    by dsimp only [tc0NumOnesBitOuter]; simp; omega,
    tc0NumOnesBitOuter_weight n m k, heval n m k⟩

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

private theorem TC0MultiEnvOk.update {n D S dO kO B : Nat} {senv : Nat → List TC0Circuit}
    {σFn : Word → Nat → Word} (hEnv : TC0MultiEnvOk n D S senv σFn) (Y : Nat)
    (o : List TC0Circuit) (oVal : Word → Word) (hkO : 1 ≤ B ^ kO)
    (ho : ∀ C ∈ o, C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ D + dO ∧
      C.gates.length ≤ B ^ kO * S ∧ C.maxAbsWeight ≤ 1)
    (hev : ∀ x : Word, x.length = n → o.map (·.eval x) = oVal x) :
    TC0MultiEnvOk n (D + dO) (B ^ kO * S) (updateEnv senv Y o)
      (fun x => updateEnv (σFn x) Y (oVal x)) := by
  refine ⟨fun U C hC => ?_, fun x hx U => ?_⟩
  · by_cases hUY : U = Y
    · subst hUY; rw [updateEnv_same] at hC; exact ho C hC
    · rw [updateEnv_ne _ _ hUY] at hC
      obtain ⟨r1, r2, r3, r4, r5⟩ := hEnv.1 U C hC
      exact ⟨r1, r2, by omega, Nat.le_trans r4 (Nat.le_mul_of_pos_left S hkO), r5⟩
  · by_cases hUY : U = Y
    · subst hUY; dsimp only; rw [updateEnv_same, updateEnv_same]; exact hev x hx
    · dsimp only; rw [updateEnv_ne _ _ hUY, updateEnv_ne _ _ hUY]; exact hEnv.2 x hx U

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

private abbrev TC0FormSpec (φ : SigmaB0Form) (dF kF : Nat) : Prop :=
  ∀ (n B D S : Nat), 2 ≤ B → 1 ≤ S → ∀ (ρ : Nat → Nat) (senv : Nat → List TC0Circuit)
    (σFn : Word → Nat → Word), (∀ y, ρ y ≤ B) → (∀ U, (senv U).length ≤ B) →
    TC0MultiEnvOk n D S senv σFn →
    let C := multiTC0CompileForm n ρ senv φ
    C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ D + dF ∧ C.gates.length ≤ B ^ kF * S ∧
    C.maxAbsWeight ≤ 1 ∧ ∀ x : Word, x.length = n → C.eval x = satSigmaB0 ρ (σFn x) φ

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
  have hbin (isAnd : Bool) (φ ψ : SigmaB0Form) (d₁ k₁ d₂ k₂ : Nat)
      (h₁ : TC0FormSpec φ d₁ k₁) (h₂ : TC0FormSpec ψ d₂ k₂) :
      ∀ (n B D S : Nat), 2 ≤ B → 1 ≤ S → ∀ (ρ : Nat → Nat) (senv : Nat → List TC0Circuit)
        (σFn : Word → Nat → Word), (∀ y, ρ y ≤ B) → (∀ U, (senv U).length ≤ B) →
        TC0MultiEnvOk n D S senv σFn →
        let C := tc0CombineCircuit n isAnd [multiTC0CompileForm n ρ senv φ, multiTC0CompileForm n ρ senv ψ]
        C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ D + (max d₁ d₂ + 2) ∧
        C.gates.length ≤ B ^ (max k₁ k₂ + 3) * S ∧ C.maxAbsWeight ≤ 1 ∧
        ∀ x : Word, x.length = n →
          C.eval x =
            if isAnd then satSigmaB0 ρ (σFn x) φ && satSigmaB0 ρ (σFn x) ψ
            else satSigmaB0 ρ (σFn x) φ || satSigmaB0 ρ (σFn x) ψ := by
    intro n B D S hB hS ρ senv σFn hρ hL hEnv
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h₁ n B D S hB hS ρ senv σFn hρ hL hEnv
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h₂ n B D S hB hS ρ senv σFn hρ hL hEnv
    let m := max k₁ k₂
    have hm1 : B ^ k₁ * S ≤ B ^ m * S :=
      Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
    have hm2 : B ^ k₂ * S ≤ B ^ m * S :=
      Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
    have hp : 1 ≤ B ^ m * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
    have h8 : 8 ≤ B ^ 3 := Nat.pow_le_pow_left hB 3
    let cs := [multiTC0CompileForm n ρ senv φ, multiTC0CompileForm n ρ senv ψ]
    have hcs : ∀ C ∈ cs, C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ D + max d₁ d₂ ∧
        C.gates.length ≤ B ^ m * S ∧ C.maxAbsWeight ≤ 1 := fun C hC => by
      simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl
      · exact ⟨a1, a2, by omega, Nat.le_trans a4 hm1, a5⟩
      · exact ⟨b1, b2, by omega, Nat.le_trans b4 hm2, b5⟩
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := tc0CombineCircuit_spec n (D + max d₁ d₂) (B ^ m * S) 1 isAnd cs
      (fun C h => (hcs C h).1) (fun C h => (hcs C h).2.1) (fun C h => (hcs C h).2.2.1)
      (fun C h => (hcs C h).2.2.2.1) (fun C h => (hcs C h).2.2.2.2)
    have hclen : cs.length = 2 := rfl
    refine ⟨r1, r2, by omega, ?_, by simpa using r5, fun x hx => ?_⟩
    · rw [hclen] at r4
      calc _ ≤ 2 * (B ^ m * S) + 2 + 1 := r4
        _ ≤ 8 * (B ^ m * S) := by omega
        _ ≤ B ^ 3 * (B ^ m * S) := Nat.mul_le_mul_right _ h8
        _ = B ^ (m + 3) * S := by rw [← Nat.mul_assoc, Nat.pow_add, Nat.mul_comm (B ^ 3)]
    · rw [r6 x hx]; cases isAnd <;> simp [cs, a6 x hx, b6 x hx]
  have hquant (isAll : Bool) (x : Nat) (b : NumTerm) (φ : SigmaB0Form)
      (d₁ k₁ : Nat) (h₁ : TC0FormSpec φ d₁ k₁) :
      ∀ (n B D S : Nat), 2 ≤ B → 1 ≤ S → ∀ (ρ : Nat → Nat) (senv : Nat → List TC0Circuit)
        (σFn : Word → Nat → Word), (∀ y, ρ y ≤ B) → (∀ U, (senv U).length ≤ B) →
        TC0MultiEnvOk n D S senv σFn →
        let bound := b.evalLen ρ (fun U => (senv U).length)
        let cs := (List.range bound).map fun k => multiTC0CompileForm n (updateEnv ρ x k) senv φ
        let C := tc0CombineCircuit n isAll cs
        C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ D + (d₁ + 2) ∧
        C.gates.length ≤ B ^ (b.polyExp * (k₁ + 1) + 2) * S ∧ C.maxAbsWeight ≤ 1 ∧
        ∀ xw : Word, xw.length = n →
          C.eval xw = if isAll then satSigmaB0 ρ (σFn xw) (.bAll x b φ) else satSigmaB0 ρ (σFn xw) (.bEx x b φ) := by
    intro n B D S hB hS ρ senv σFn hρ hL hEnv
    let eb := b.polyExp; let bound := b.evalLen ρ (fun U => (senv U).length); let B' := B ^ eb
    have hbound : bound ≤ B' := numTerm_evalLen_le_pow_here b B hB ρ _ hρ hL
    have hB' : 2 ≤ B' := Nat.le_trans hB (Nat.le_self_pow (Nat.ne_of_gt b.polyExp_pos) B)
    have hBB' : B ≤ B' := Nat.le_self_pow (Nat.ne_of_gt b.polyExp_pos) B
    let cs := (List.range bound).map fun k => multiTC0CompileForm n (updateEnv ρ x k) senv φ
    have hk_spec := fun k (hk : k < bound) =>
      h₁ n B' D S hB' hS _ senv σFn (updateEnv_le_bound ρ x k B B' hρ hBB' (by omega))
        (fun U => Nat.le_trans (hL U) hBB') hEnv
    have hmem : ∀ C ∈ cs, C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ D + d₁ ∧
        C.gates.length ≤ B' ^ k₁ * S ∧ C.maxAbsWeight ≤ 1 := by
      intro C hC; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hC
      have h := hk_spec k (List.mem_range.mp hk); exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := tc0CombineCircuit_spec n (D + d₁) (B' ^ k₁ * S) 1 isAll cs
      (fun C hC => (hmem C hC).1) (fun C hC => (hmem C hC).2.1) (fun C hC => (hmem C hC).2.2.1)
      (fun C hC => (hmem C hC).2.2.2.1) (fun C hC => (hmem C hC).2.2.2.2)
    refine ⟨r1, r2, by omega, ?_, by simpa using r5, fun xw hxw => ?_⟩
    · have hlen : cs.length = bound := by simp [cs]
      have hprod : bound * (B' ^ k₁ * S) ≤ B ^ (eb * (k₁ + 1)) * S := by
        have h1 : B' * B' ^ k₁ = B ^ (eb * (k₁ + 1)) := by dsimp only [B']; rw [← Nat.pow_succ', ← Nat.pow_mul]
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right S (Nat.le_trans (Nat.mul_le_mul_right _ hbound) (Nat.le_of_eq h1))
      have hp : 1 ≤ B ^ (eb * (k₁ + 1)) * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
      have h4 : 4 ≤ B ^ 2 := Nat.pow_le_pow_left hB 2
      have hbn : bound ≤ B ^ (eb * (k₁ + 1)) * S := Nat.le_trans hbound (Nat.le_trans
        (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.pow_pos (a := B) (by omega)) hS))
        (by dsimp only [B']; rw [← Nat.mul_assoc, pow_add_mul_left]))
      rw [hlen] at r4
      calc _ ≤ bound * (B' ^ k₁ * S) + bound + 1 := r4
        _ ≤ 4 * (B ^ (eb * (k₁ + 1)) * S) := by omega
        _ ≤ B ^ 2 * (B ^ (eb * (k₁ + 1)) * S) := Nat.mul_le_mul_right _ h4
        _ = B ^ (eb * (k₁ + 1) + 2) * S := by rw [← Nat.mul_assoc, Nat.pow_add, Nat.mul_comm (B ^ 2)]
    · have hev : ∀ k < bound, (multiTC0CompileForm n (updateEnv ρ x k) senv φ).eval xw =
          satSigmaB0 (updateEnv ρ x k) (σFn xw) φ := fun k hk => (hk_spec k hk).2.2.2.2.2 xw hxw
      rw [r6 xw hxw]; cases isAll <;> simp only [ite_true, ite_false, Bool.false_eq_true, satSigmaB0,
        hEnv.evalTerm_eq hxw ρ b, cs]
      · rw [List.any_map]; exact quant_range_eval false bound _ _ hev
      · rw [List.all_map]; exact quant_range_eval true bound _ _ hev
  induction φ with
  | eq t₁ t₂ | le t₁ t₂ | lt t₁ t₂ | const b =>
      refine ⟨0, 0, fun n B D S _ hS ρ senv σFn _ _ hEnv => ?_⟩
      dsimp only [multiTC0CompileForm]
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := tc0ConstCircuit_spec n _
      refine ⟨h1, h2, by omega, by simpa using Nat.le_trans h4 hS, h5, fun x hx => ?_⟩
      dsimp only [satSigmaB0]; rw [h6 x]
      try rw [hEnv.evalTerm_eq hx ρ t₁, hEnv.evalTerm_eq hx ρ t₂]
  | mem t U =>
      refine ⟨0, 0, fun n B D S _ hS ρ senv σFn _ _ hEnv => ?_⟩
      dsimp only [multiTC0CompileForm]
      obtain ⟨z1, z2, _, z4, z5, z6⟩ := tc0ConstCircuit_spec n false
      have hgb := mem_getD_bounds (P := fun C : TC0Circuit => C.WellFormed ∧ C.varCount = n ∧
          C.depth ≤ D ∧ C.gates.length ≤ S ∧ C.maxAbsWeight ≤ 1)
        (senv U) (t.evalLen ρ fun V => (senv V).length) (tc0ConstCircuit n false)
        (fun C hC => hEnv.1 U C hC) ⟨z1, z2, Nat.zero_le _, Nat.le_trans z4 hS, z5⟩
      refine ⟨hgb.1, hgb.2.1, hgb.2.2.1, by simpa using hgb.2.2.2.1, hgb.2.2.2.2, fun x hx => ?_⟩
      dsimp only [satSigmaB0]
      rw [hEnv.evalTerm_eq hx ρ t, ← hEnv.2 x hx U,
        getD_eval_eq_lookup (fun C : TC0Circuit => C.eval x) _ (z6 x)]
  | neg φ ih =>
      obtain ⟨d₁, k₁, h₁⟩ := ih
      refine ⟨d₁ + 1, k₁ + 2, fun n B D S hB hS ρ senv σFn hρ hL hEnv => ?_⟩
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h₁ n B D S hB hS ρ senv σFn hρ hL hEnv
      obtain ⟨r1, r2, r3, r4, r5, r6⟩ :=
        tc0NegCircuit_spec n (D + d₁) (B ^ k₁ * S) 1 (multiTC0CompileForm n ρ senv φ) h1 h2 h3 h4 h5
      have hp : 1 ≤ B ^ k₁ * S := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      have h4B : 4 ≤ B ^ 2 := Nat.pow_le_pow_left hB 2
      dsimp only [multiTC0CompileForm]
      refine ⟨r1, r2, by omega, ?_, by simpa using r5, fun x hx => ?_⟩
      · calc _ ≤ B ^ k₁ * S + 2 := r4
          _ ≤ 4 * (B ^ k₁ * S) := by omega
          _ ≤ B ^ 2 * (B ^ k₁ * S) := Nat.mul_le_mul_right _ h4B
          _ = B ^ (k₁ + 2) * S := by rw [← Nat.mul_assoc, Nat.pow_add, Nat.mul_comm (B ^ 2)]
      · dsimp only [satSigmaB0]; rw [r6 x hx, h6 x hx]
  | and φ ψ ih₁ ih₂ =>
      obtain ⟨d₁, k₁, h₁⟩ := ih₁; obtain ⟨d₂, k₂, h₂⟩ := ih₂
      exact ⟨max d₁ d₂ + 2, max k₁ k₂ + 3, hbin true φ ψ d₁ k₁ d₂ k₂ h₁ h₂⟩
  | or φ ψ ih₁ ih₂ =>
      obtain ⟨d₁, k₁, h₁⟩ := ih₁; obtain ⟨d₂, k₂, h₂⟩ := ih₂
      exact ⟨max d₁ d₂ + 2, max k₁ k₂ + 3, hbin false φ ψ d₁ k₁ d₂ k₂ h₁ h₂⟩
  | bAll x b φ ih =>
      obtain ⟨d₁, k₁, h₁⟩ := ih
      exact ⟨d₁ + 2, b.polyExp * (k₁ + 1) + 2, hquant true x b φ d₁ k₁ h₁⟩
  | bEx x b φ ih =>
      obtain ⟨d₁, k₁, h₁⟩ := ih
      exact ⟨d₁ + 2, b.polyExp * (k₁ + 1) + 2, hquant false x b φ d₁ k₁ h₁⟩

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

private abbrev TC0WitSpec (w : SOWit .vtc0) (dW lW kW : Nat) : Prop :=
  ∀ (n B D S : Nat), 2 ≤ B → 1 ≤ S → ∀ (ρ : Nat → Nat) (senv : Nat → List TC0Circuit)
    (σFn : Word → Nat → Word), (∀ y, ρ y ≤ B) → (∀ U, (senv U).length ≤ B) →
    TC0MultiEnvOk n D S senv σFn →
    let outs := multiTC0CompileSOWit n ρ senv w
    outs.length = w.lenTerm.evalLen ρ (fun U => (senv U).length) ∧ outs.length ≤ B ^ lW ∧
    (∀ C ∈ outs, C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ D + dW ∧
      C.gates.length ≤ B ^ kW * S ∧ C.maxAbsWeight ≤ 1) ∧
    ∀ x : Word, x.length = n → outs.map (·.eval x) = w.eval ρ (σFn x)

private theorem multiTC0_strDef_spec (F : SigmaB0StrDef) (dF kF : Nat) (hF : TC0FormSpec F.bitForm dF kF) :
    TC0WitSpec (.strDef F) dF F.lenTerm.polyExp (F.lenTerm.polyExp * kF) := by
  intro n B D S hB hS ρ senv σFn hρ hL hEnv
  let eL := F.lenTerm.polyExp; let L := F.lenTerm.evalLen ρ (fun U => (senv U).length); let B' := B ^ eL
  have hL_le : L ≤ B' := numTerm_evalLen_le_pow_here F.lenTerm B hB ρ _ hρ hL
  have hB' : 2 ≤ B' := Nat.le_trans hB (Nat.le_self_pow (Nat.ne_of_gt F.lenTerm.polyExp_pos) B)
  have hBB' : B ≤ B' := Nat.le_self_pow (Nat.ne_of_gt F.lenTerm.polyExp_pos) B
  have hi_spec := fun i (hilt : i < L) =>
    hF n B' D S hB' hS _ senv σFn
      (updateEnv_le_bound ρ F.bitVar i B B' hρ hBB' (by omega)) (fun U => Nat.le_trans (hL U) hBB') hEnv
  dsimp only [multiTC0CompileSOWit, SOWit.lenTerm]
  refine ⟨by simp, by simp; exact hL_le, fun C hC => ?_, fun x hx => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hC
    obtain ⟨r1, r2, r3, r4, r5, _⟩ := hi_spec i (List.mem_range.mp hi)
    have hpow : B' ^ kF = B ^ (eL * kF) := by dsimp only [B']; rw [← Nat.pow_mul]
    exact ⟨r1, r2, r3, by rw [hpow] at r4; exact r4, r5⟩
  · dsimp only [SOWit.eval, SigmaB0StrDef.eval]
    rw [hEnv.evalTerm_eq hx ρ F.lenTerm, List.map_map]
    exact List.map_congr_left fun i hi => (hi_spec i (List.mem_range.mp hi)).2.2.2.2.2 x hx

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
  have hgetD_ok {n D dM kM k' B S : Nat}
      (o : List TC0Circuit) (d' : Nat) (hdm : d' ≤ dM) (hkm : k' ≤ kM)
      (hSM : 1 ≤ B ^ kM * S) (hBpos : 1 ≤ B)
      (ho : ∀ C ∈ o, C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ D + d' ∧
        C.gates.length ≤ B ^ k' * S ∧ C.maxAbsWeight ≤ 1) (i : Nat) :
      (o.getD i (tc0ConstCircuit n false)).WellFormed ∧
      (o.getD i (tc0ConstCircuit n false)).varCount = n ∧
      (o.getD i (tc0ConstCircuit n false)).depth ≤ D + dM ∧
      (o.getD i (tc0ConstCircuit n false)).gates.length ≤ B ^ kM * S ∧
      (o.getD i (tc0ConstCircuit n false)).maxAbsWeight ≤ 1 := by
    obtain ⟨z1, z2, _, z4, z5, _⟩ := tc0ConstCircuit_spec n false
    by_cases hlt : i < o.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      obtain ⟨r1, r2, r3, r4, r5⟩ := ho _ (List.getElem_mem hlt)
      exact ⟨r1, r2, by omega, Nat.le_trans r4 (Nat.mul_le_mul_right S (Nat.pow_le_pow_right hBpos hkm)), r5⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
      exact ⟨z1, z2, by omega, Nat.le_trans z4 hSM, z5⟩
  have hite_body {n B D S dM kM d₁ k₁ d₂ k₂ eT : Nat} (hB : 2 ≤ B) (hS : 1 ≤ S)
      (L : Nat) (hL_le : L ≤ B ^ eT) (fc : TC0Circuit) (o₁ o₂ : List TC0Circuit)
      (hdM₁ : d₁ ≤ dM) (hdM₂ : d₂ ≤ dM) (hkM₁ : k₁ ≤ kM) (hkM₂ : k₂ ≤ kM)
      (c1 : fc.WellFormed) (c2 : fc.varCount = n) (c3 : fc.depth ≤ D + dM)
      (c4 : fc.gates.length ≤ B ^ kM * S) (c5 : fc.maxAbsWeight ≤ 1)
      (ho₁ : ∀ C ∈ o₁, C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ D + d₁ ∧
        C.gates.length ≤ B ^ k₁ * S ∧ C.maxAbsWeight ≤ 1)
      (ho₂ : ∀ C ∈ o₂, C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ D + d₂ ∧
        C.gates.length ≤ B ^ k₂ * S ∧ C.maxAbsWeight ≤ 1) :
      let outs := (List.range L).map fun i =>
        tc0Mux n fc (o₁.getD i (tc0ConstCircuit n false)) (o₂.getD i (tc0ConstCircuit n false))
      outs.length = L ∧ outs.length ≤ B ^ eT ∧
      (∀ C ∈ outs, C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ D + (dM + 2) ∧
        C.gates.length ≤ B ^ (kM + 3) * S ∧ C.maxAbsWeight ≤ 1) ∧
      ∀ (x : Word) (condVal : Bool) (w₁Val w₂Val : Word),
        fc.eval x = condVal → o₁.map (·.eval x) = w₁Val → o₂.map (·.eval x) = w₂Val →
        outs.map (·.eval x) = padToLen (if condVal then w₁Val else w₂Val) L := by
    let SM := B ^ kM * S
    have hSM_pos : 1 ≤ SM := Nat.mul_pos (Nat.pow_pos (by omega)) hS
    have h8 : 8 ≤ B ^ 3 := Nat.pow_le_pow_left hB 3
    have hm_spec : ∀ i,
        let m := tc0Mux n fc (o₁.getD i (tc0ConstCircuit n false)) (o₂.getD i (tc0ConstCircuit n false))
        m.WellFormed ∧ m.varCount = n ∧ m.depth ≤ D + dM + 2 ∧ m.gates.length ≤ 3 * SM + 4 ∧
        m.maxAbsWeight ≤ max 1 1 ∧ ∀ x : Word, m.eval x =
          if fc.eval x then (o₁.getD i (tc0ConstCircuit n false)).eval x
          else (o₂.getD i (tc0ConstCircuit n false)).eval x := fun i => by
      have g1 := hgetD_ok o₁ d₁ hdM₁ hkM₁ hSM_pos (by omega) ho₁ i
      have g2 := hgetD_ok o₂ d₂ hdM₂ hkM₂ hSM_pos (by omega) ho₂ i
      exact tc0Mux_spec n _ _ _ (D + dM) 1 SM c1 g1.1 g2.1 c2 g1.2.1 g2.2.1
        ⟨c3, g1.2.2.1, g2.2.2.1⟩ ⟨c4, g1.2.2.2.1, g2.2.2.2.1⟩ ⟨c5, g1.2.2.2.2, g2.2.2.2.2⟩
    refine ⟨by simp, by simp; exact hL_le, fun C hC => ?_, fun x condVal w₁Val w₂Val hfc ho1e ho2e => ?_⟩
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hC
      obtain ⟨m1, m2, m3, m4, m5, _⟩ := hm_spec i
      refine ⟨m1, m2, by omega, ?_, by simpa using m5⟩
      calc _ ≤ 3 * SM + 4 := m4
        _ ≤ 8 * SM := by omega
        _ ≤ B ^ 3 * SM := Nat.mul_le_mul_right SM h8
        _ = B ^ (kM + 3) * S := by dsimp only [SM]; rw [← Nat.mul_assoc, Nat.pow_add, Nat.mul_comm (B ^ 3)]
    · obtain ⟨_, _, _, _, _, hz⟩ := tc0ConstCircuit_spec n false
      apply List.ext_getElem (by simp)
      intro i h1 h2
      have hilt : i < L := by simp at h1; exact h1
      let l2 := padToLen (if condVal then w₁Val else w₂Val) L
      have hR : l2[i]'h2 = OracleCircuit.lookup l2 i := by
        dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_getElem h2, Option.getD_some]
      change _ = l2[i]'h2
      rw [hR, padToLen_lookup _ hilt]
      simp only [List.getElem_map, List.getElem_range]
      rw [(hm_spec i).2.2.2.2.2 x, hfc, getD_eval_eq_lookup (·.eval x) _ (hz x) o₁ i,
        getD_eval_eq_lookup (·.eval x) _ (hz x) o₂ i, ho1e, ho2e]
      cases condVal <;> rfl
  have hite (cond : SigmaB0Form) (t : NumTerm) (w₁ w₂ : SOWit .vtc0)
      (dc kc d₁ l₁ k₁ d₂ l₂ k₂ : Nat)
      (hc : TC0FormSpec cond dc kc) (h₁ : TC0WitSpec w₁ d₁ l₁ k₁) (h₂ : TC0WitSpec w₂ d₂ l₂ k₂) :
      TC0WitSpec (.ite cond t w₁ w₂) (max dc (max d₁ d₂) + 2) t.polyExp (max kc (max k₁ k₂) + 3) := by
    intro n B D S hB hS ρ senv σFn hρ hL hEnv
    let dM := max dc (max d₁ d₂); let kM := max kc (max k₁ k₂)
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc n B D S hB hS ρ senv σFn hρ hL hEnv
    obtain ⟨_, _, ho₁, hev₁⟩ := h₁ n B D S hB hS ρ senv σFn hρ hL hEnv
    obtain ⟨_, _, ho₂, hev₂⟩ := h₂ n B D S hB hS ρ senv σFn hρ hL hEnv
    have hfc_sz : (multiTC0CompileForm n ρ senv cond).gates.length ≤ B ^ kM * S :=
      Nat.le_trans c4 (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (max3_le kc k₁ k₂).1))
    have hbd := hite_body (dM := dM) (kM := kM) (eT := t.polyExp) hB hS
      (t.evalLen ρ fun U => (senv U).length) (numTerm_evalLen_le_pow_here t B hB ρ _ hρ hL)
      (multiTC0CompileForm n ρ senv cond) (multiTC0CompileSOWit n ρ senv w₁) (multiTC0CompileSOWit n ρ senv w₂)
      (max3_le dc d₁ d₂).2.1 (max3_le dc d₁ d₂).2.2 (max3_le kc k₁ k₂).2.1 (max3_le kc k₁ k₂).2.2
      c1 c2 (Nat.le_trans c3 (by have := (max3_le dc d₁ d₂).1; omega)) hfc_sz c5 ho₁ ho₂
    dsimp only [multiTC0CompileSOWit, SOWit.lenTerm]
    refine ⟨hbd.1, hbd.2.1, hbd.2.2.1, fun x hx => ?_⟩
    dsimp only [SOWit.eval]; rw [hEnv.evalTerm_eq hx ρ t]
    exact hbd.2.2.2 x _ _ _ (c6 x hx) (hev₁ x hx) (hev₂ x hx)
  have hiteSat (Y : Nat) (cand : SOWit .vtc0) (φ : SigmaB0Form)
      (t : NumTerm) (w₁ w₂ : SOWit .vtc0) (dC lC kC dφ kφ d₁ l₁ k₁ d₂ l₂ k₂ : Nat)
      (hC : TC0WitSpec cand dC lC kC) (hφ : TC0FormSpec φ dφ kφ)
      (h₁ : TC0WitSpec w₁ d₁ l₁ k₁) (h₂ : TC0WitSpec w₂ d₂ l₂ k₂) :
      TC0WitSpec (.iteSat Y cand φ t w₁ w₂)
        (max (dC + dφ) (max d₁ d₂) + 2) t.polyExp (max (max 1 lC * kφ + kC) (max k₁ k₂) + 3) := by
    intro n B D S hB hS ρ senv σFn hρ hL hEnv
    let eC := max 1 lC; let dM := max (dC + dφ) (max d₁ d₂); let kM := max (eC * kφ + kC) (max k₁ k₂)
    obtain ⟨_, hlC, hoC, hevC⟩ := hC n B D S hB hS ρ senv σFn hρ hL hEnv
    set oC := multiTC0CompileSOWit n ρ senv cand; let B' := B ^ eC
    have hB' : 2 ≤ B' := Nat.le_trans hB (Nat.le_self_pow (by omega) B)
    have hBB' : B ≤ B' := Nat.le_self_pow (by omega) B
    have hSC_pos : 1 ≤ B ^ kC * S := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    have hEnvC := hEnv.update Y oC (fun x => cand.eval ρ (σFn x)) (Nat.pow_pos (by omega)) hoC hevC
    have hLC := updateEnv_len_le senv Y oC B lC (by omega) hL hlC
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hφ n B' (D + dC) (B ^ kC * S) hB' hSC_pos ρ
      (updateEnv senv Y oC) _ (fun y => Nat.le_trans (hρ y) hBB') hLC hEnvC
    obtain ⟨_, _, ho₁, hev₁⟩ := h₁ n B D S hB hS ρ senv σFn hρ hL hEnv
    obtain ⟨_, _, ho₂, hev₂⟩ := h₂ n B D S hB hS ρ senv σFn hρ hL hEnv
    have hfc_sz : (multiTC0CompileForm n ρ (updateEnv senv Y oC) φ).gates.length ≤ B ^ kM * S := by
      have hpow : B' ^ kφ * (B ^ kC * S) = B ^ (eC * kφ + kC) * S := by
        dsimp only [B']; rw [← Nat.mul_assoc, ← Nat.pow_mul, ← Nat.pow_add]
      rw [hpow] at c4
      exact Nat.le_trans c4 (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)))
    have hbd := hite_body (dM := dM) (kM := kM) (eT := t.polyExp) hB hS
      (t.evalLen ρ fun U => (senv U).length) (numTerm_evalLen_le_pow_here t B hB ρ _ hρ hL)
      (multiTC0CompileForm n ρ (updateEnv senv Y oC) φ)
      (multiTC0CompileSOWit n ρ senv w₁) (multiTC0CompileSOWit n ρ senv w₂)
      (max3_le _ d₁ d₂).2.1 (max3_le _ d₁ d₂).2.2 (max3_le _ k₁ k₂).2.1 (max3_le _ k₁ k₂).2.2
      c1 c2 (by have hdm : dC + dφ ≤ dM := Nat.le_max_left _ _; omega) hfc_sz c5 ho₁ ho₂
    dsimp only [multiTC0CompileSOWit, SOWit.lenTerm]
    refine ⟨hbd.1, hbd.2.1, hbd.2.2.1, fun x hx => ?_⟩
    dsimp only [SOWit.eval]; rw [hEnv.evalTerm_eq hx ρ t]
    exact hbd.2.2.2 x _ _ _ (c6 x hx) (hev₁ x hx) (hev₂ x hx)
  have hletStr (Z : Nat) (t : NumTerm) (ht : NumTerm.hasStrVar Z t = false)
      (g body : SOWit .vtc0) (dg lg kg db lb kb : Nat)
      (hg : TC0WitSpec g dg lg kg) (hb : TC0WitSpec body db lb kb) :
      TC0WitSpec (.letStr Z t ht g body) (dg + db) t.polyExp (max 1 lg * kb + kg) := by
    intro n B D S hB hS ρ senv σFn hρ hL hEnv
    let eg := max 1 lg
    obtain ⟨_, hlg, hog, hevg⟩ := hg n B D S hB hS ρ senv σFn hρ hL hEnv
    set og := multiTC0CompileSOWit n ρ senv g; let B' := B ^ eg
    have hB' : 2 ≤ B' := Nat.le_trans hB (Nat.le_self_pow (by omega) B)
    have hBB' : B ≤ B' := Nat.le_self_pow (by omega) B
    have hSg_pos : 1 ≤ B ^ kg * S := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    have hEnvg := hEnv.update Z og (fun x => g.eval ρ (σFn x)) (Nat.pow_pos (by omega)) hog hevg
    have hLg := updateEnv_len_le senv Z og B lg (by omega) hL hlg
    obtain ⟨_, _, hob, hevb⟩ := hb n B' (D + dg) (B ^ kg * S) hB' hSg_pos ρ
      (updateEnv senv Z og) _ (fun y => Nat.le_trans (hρ y) hBB') hLg hEnvg
    obtain ⟨z1, z2, _, z4, z5, z6⟩ := tc0ConstCircuit_spec n false
    set ob := multiTC0CompileSOWit n ρ (updateEnv senv Z og) body
    let L := t.evalLen ρ (fun U => (senv U).length)
    have hlen : (ob.take L ++ List.replicate (L - ob.length) (tc0ConstCircuit n false)).length = L :=
      len_take_rep ob L _
    have hpow : B' ^ kb * (B ^ kg * S) = B ^ (eg * kb + kg) * S := by
      dsimp only [B']; rw [← Nat.mul_assoc, ← Nat.pow_mul, ← Nat.pow_add]
    dsimp only [multiTC0CompileSOWit, SOWit.lenTerm]
    refine ⟨hlen, by rw [hlen]; exact numTerm_evalLen_le_pow_here t B hB ρ _ hρ hL,
      all_take_append_rep ob L _
        (fun C hC => by
          obtain ⟨r1, r2, r3, r4, r5⟩ := hob C hC
          exact ⟨r1, r2, by omega, by rwa [hpow] at r4, r5⟩)
        ⟨z1, z2, by omega, Nat.le_trans z4 (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)), z5⟩,
      fun x hx => ?_⟩
    · dsimp only [SOWit.eval]; rw [hEnv.evalTerm_eq hx ρ t]
      exact padToLen_eval_take_rep (·.eval x) (tc0ConstCircuit n false) (z6 x) ob L _ (hevb x hx)
  have hnumOnes (X : Nat) (nTerm wTerm : NumTerm) :
      TC0WitSpec (.numOnes rfl X nTerm wTerm) 4 (nTerm.polyExp + wTerm.polyExp + 1) 5 := by
    intro n B D S hB hS ρ senv σFn hρ hL hEnv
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
    have hcomp : ∀ i k,
        let pref := (senv X).take i
        let C := composeTC0 (tc0NumOnesBitOuter n pref.length k) n pref
        C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ D + 4 ∧
        C.gates.length ≤ pref.length * S + (4 * pref.length + 4) ∧ C.maxAbsWeight ≤ max 1 1 ∧
        ∀ x : Word, x.length = n → C.eval x =
          (tc0NumOnesBitOuter n pref.length k).eval (x ++ pref.map (·.eval x)) := fun i k => by
      let pref := (senv X).take i
      obtain ⟨o1, o2, o3, o4, o5, _⟩ := tc0NumOnesBitOuter_spec n pref.length k
      have hp : ∀ C' ∈ pref, C'.WellFormed ∧ C'.varCount = n ∧ C'.depth ≤ D ∧
          C'.gates.length ≤ S ∧ C'.maxAbsWeight ≤ 1 := fun C' hC' => hEnv.1 X C' (List.mem_of_mem_take hC')
      exact composeTC0_spec (tc0NumOnesBitOuter n pref.length k) n pref
        D 1 S 3 1 (4 * pref.length + 4) o1 o2 o3 o4 o5
        (fun C' h => (hp C' h).1) (fun C' h => (hp C' h).2.1) (fun C' h => (hp C' h).2.2.1)
        (fun C' h => (hp C' h).2.2.2.1) (fun C' h => (hp C' h).2.2.2.2)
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
      obtain ⟨r1, r2, r3, r4, r5, _⟩ := hcomp i k
      refine ⟨r1, r2, r3, ?_, Nat.le_trans r5 (by decide)⟩
      have hBS : pref.length * S ≤ B * S := Nat.mul_le_mul_right S hpref_len
      have h4m : 4 * pref.length + 4 ≤ 8 * (B * S) := by
        have : pref.length ≤ B * S := Nat.le_trans hpref_len (Nat.le_mul_of_pos_right B hS)
        have : 1 ≤ B * S := Nat.mul_pos (by omega) hS; omega
      have h16 : 9 ≤ B ^ 4 := by have := Nat.pow_le_pow_left hB 4; omega
      calc _ ≤ pref.length * S + (4 * pref.length + 4) := r4
        _ ≤ 9 * (B * S) := by omega
        _ ≤ B ^ 4 * (B * S) := Nat.mul_le_mul_right _ h16
        _ = B ^ 5 * S := by rw [← Nat.mul_assoc, ← Nat.pow_succ]
    · dsimp only [SOWit.eval, evalNumOnes]
      rw [hEnv.evalTerm_eq hx ρ nTerm, hEnv.evalTerm_eq hx ρ wTerm, List.map_flatten, List.map_map]
      refine congrArg List.flatten (List.map_congr_left fun i _ => ?_)
      dsimp only [Function.comp_apply]; rw [List.map_map]
      apply List.map_congr_left; intro k _
      let pref := (senv X).take i
      have hmap_eq : pref.map (·.eval x) = (σFn x X).take i := by
        dsimp only [pref]; rw [← hEnv.2 x hx X, List.map_take]
      have hlen_eq : pref.length = ((σFn x X).take i).length := by simp [← hmap_eq]
      dsimp only [Function.comp_apply]
      rw [(hcomp i k).2.2.2.2.2 x hx, (tc0NumOnesBitOuter_spec n pref.length k).2.2.2.2.2 x
        (pref.map (·.eval x)) hx (by simp), hmap_eq, hlen_eq, countOnesPrefix_take_eq]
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
        fun x hx => by dsimp only [SOWit.eval]; rw [hEnv.evalTerm_eq hx ρ t, List.map_replicate, h6 x]⟩
  | strVarClamp Z t =>
      refine ⟨0, t.polyExp, 0, fun n B D S hB hS ρ senv σFn hρ hL hEnv => ?_⟩
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := tc0ConstCircuit_spec n false
      dsimp only [multiTC0CompileSOWit, SOWit.lenTerm]
      have hlen := len_take_rep (senv Z) (t.evalLen ρ fun U => (senv U).length) (tc0ConstCircuit n false)
      refine ⟨hlen, by rw [hlen]; exact numTerm_evalLen_le_pow_here t B hB ρ _ hρ hL,
        all_take_append_rep (senv Z) _ _
          (fun C hC => by
            obtain ⟨r1, r2, r3, r4, r5⟩ := hEnv.1 Z C hC
            exact ⟨r1, r2, by omega, by simpa using r4, r5⟩)
          ⟨h1, h2, by omega, by simpa using Nat.le_trans h4 hS, h5⟩,
        fun x hx => ?_⟩
      · dsimp only [SOWit.eval]; rw [hEnv.evalTerm_eq hx ρ t]
        exact padToLen_eval_take_rep (·.eval x) (tc0ConstCircuit n false) (h6 x) (senv Z) _ _ (hEnv.2 x hx Z)
  | strDef F =>
      obtain ⟨dF, kF, hF⟩ := multiTC0CompileForm_spec F.bitForm
      exact ⟨dF, F.lenTerm.polyExp, F.lenTerm.polyExp * kF, multiTC0_strDef_spec F dF kF hF⟩
  | ite cond t w₁ w₂ ih₁ ih₂ =>
      obtain ⟨dc, kc, hc⟩ := multiTC0CompileForm_spec cond
      obtain ⟨d₁, l₁, k₁, h₁⟩ := ih₁; obtain ⟨d₂, l₂, k₂, h₂⟩ := ih₂
      exact ⟨_, _, _, hite cond t w₁ w₂ dc kc d₁ l₁ k₁ d₂ l₂ k₂ hc h₁ h₂⟩
  | iteSat Y cand φ t w₁ w₂ ihC ih₁ ih₂ =>
      obtain ⟨dC, lC, kC, hC⟩ := ihC; obtain ⟨dφ, kφ, hφ⟩ := multiTC0CompileForm_spec φ
      obtain ⟨d₁, l₁, k₁, h₁⟩ := ih₁; obtain ⟨d₂, l₂, k₂, h₂⟩ := ih₂
      exact ⟨_, _, _, hiteSat Y cand φ t w₁ w₂ dC lC kC dφ kφ d₁ l₁ k₁ d₂ l₂ k₂ hC hφ h₁ h₂⟩
  | letStr Z t hC g body ihg ihb =>
      obtain ⟨dg, lg, kg, hg⟩ := ihg; obtain ⟨db, lb, kb, hb⟩ := ihb
      exact ⟨_, _, _, hletStr Z t hC g body dg lg kg db lb kb hg hb⟩
  | numOnes hT X nTerm wTerm =>
      cases hT
      exact ⟨_, _, _, hnumOnes X nTerm wTerm⟩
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

private theorem NC1MultiEnvOk.update {n D S dO D' kO B : Nat} {fenv : Nat → List NC1Formula}
    {σFn : Word → Nat → Word} (hEnv : NC1MultiEnvOk n D S fenv σFn) (Y : Nat)
    (o : List NC1Formula) (oVal : Word → Word) (hDD' : D + dO ≤ D') (hkO : 1 ≤ B ^ kO)
    (ho : ∀ f ∈ o, f.WellFormed n ∧ f.depth ≤ D' ∧ f.size ≤ B ^ kO * S)
    (hev : ∀ x : Word, x.length = n → o.map (·.eval x) = oVal x) :
    NC1MultiEnvOk n D' (B ^ kO * S) (updateEnv fenv Y o)
      (fun x => updateEnv (σFn x) Y (oVal x)) := by
  refine ⟨fun U f hf => ?_, fun x hx U => ?_⟩
  · by_cases hUY : U = Y
    · subst hUY; rw [updateEnv_same] at hf; exact ho f hf
    · rw [updateEnv_ne _ _ hUY] at hf
      obtain ⟨r1, r2, r3⟩ := hEnv.1 U f hf
      exact ⟨r1, by omega, Nat.le_trans r3 (Nat.le_mul_of_pos_left S hkO)⟩
  · by_cases hUY : U = Y
    · subst hUY; dsimp only; rw [updateEnv_same, updateEnv_same]; exact hev x hx
    · dsimp only; rw [updateEnv_ne _ _ hUY, updateEnv_ne _ _ hUY]; exact hEnv.2 x hx U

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
  obtain ⟨hnox, hdep_o, hsz_o⟩ := ac02_combine_outer_ok isAnd vars
    fun f hf => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; exact ⟨rfl, le_rfl, le_rfl⟩
  have hlen_v : vars.length = fs.length := by simp [vars]
  rw [hlen_v] at hsz_o
  obtain ⟨o1, o2, o3, o4⟩ := ac02ToNC1_spec _ hnox
  have hgs : ∀ idx < fs.length, (fs.getD idx (.const isAnd)).WellFormed n ∧
      (fs.getD idx (.const isAnd)).depth ≤ D ∧ (fs.getD idx (.const isAnd)).size ≤ S := fun idx hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact ⟨hwf _ (List.getElem_mem hi), hdep _ (List.getElem_mem hi), hsz _ (List.getElem_mem hi)⟩
  dsimp only [nc1CombineList]
  refine ⟨composeNC1_wellFormed _ (fun i hi => (hgs i hi).1) _ o1, ?_, ?_, fun x => ?_⟩
  · have h1 := composeNC1_depth_le (fun idx => fs.getD idx (.const isAnd)) fs.length D
      (fun i hi => (hgs i hi).2.1) _ o1
    have hlog : Nat.log 2 _ ≤ Nat.log 2 (fs.length + 1) := Nat.log_mono_right hsz_o
    have h2 : (ac02ToNC1 _).depth ≤ Nat.log 2 (fs.length + 1) + 1 :=
      Nat.le_trans o2 (Nat.le_trans (Nat.mul_le_mul hdep_o (Nat.add_le_add_right hlog 1)) (by omega))
    exact Nat.le_trans h1 (by omega)
  · have h1 := composeNC1_size_le (fun idx => fs.getD idx (.const isAnd)) fs.length S hS
      (fun i hi => (hgs i hi).2.2) _ o1
    exact Nat.le_trans h1 (Nat.mul_le_mul_right S (Nat.le_trans o3 (Nat.mul_le_mul_left 2 hsz_o)))
  · have hcomp := composeNC1_eval (fun idx => fs.getD idx (.const isAnd))
      (fs.map (·.eval x)) x (fun idx hi => by
        dsimp only [OracleCircuit.lookup]
        rw [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]) _ o1
    rw [hcomp, o4]
    exact eval_combine_fin_eq isAnd fs (·.eval x) id _ fun j => by
      dsimp only [AC02Formula.eval, wordAssignment, OracleCircuit.lookup, id]
      rw [List.getElem?_map, List.getElem?_eq_getElem j.isLt, Option.map_some, Option.getD_some]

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

private abbrev NC1FormSpec (φ : SigmaB0Form) (cF dF kF : Nat) : Prop :=
  ∀ (n eB D S : Nat), 1 ≤ eB → 1 ≤ S → ∀ (ρ : Nat → Nat) (fenv : Nat → List NC1Formula)
    (σFn : Word → Nat → Word), (∀ y, ρ y ≤ (n + 2) ^ eB) → (∀ U, (fenv U).length ≤ (n + 2) ^ eB) →
    NC1MultiEnvOk n D S fenv σFn →
    let r := multiNC1CompileForm ρ fenv φ
    r.WellFormed n ∧ r.depth ≤ D + cF * eB * (Nat.log 2 (n + 2) + 1) + dF ∧
    r.size ≤ (n + 2) ^ (eB * kF) * S ∧ ∀ x : Word, x.length = n → r.eval x = satSigmaB0 ρ (σFn x) φ

private theorem multiNC1_bin_spec (isAnd : Bool) (φ ψ : SigmaB0Form) (c₁ d₁ k₁ c₂ d₂ k₂ : Nat)
    (h₁ : NC1FormSpec φ c₁ d₁ k₁) (h₂ : NC1FormSpec ψ c₂ d₂ k₂) :
    ∀ (n eB D S : Nat), 1 ≤ eB → 1 ≤ S → ∀ (ρ : Nat → Nat) (fenv : Nat → List NC1Formula)
      (σFn : Word → Nat → Word), (∀ y, ρ y ≤ (n + 2) ^ eB) → (∀ U, (fenv U).length ≤ (n + 2) ^ eB) →
      NC1MultiEnvOk n D S fenv σFn →
      let r := if isAnd then NC1Formula.and (multiNC1CompileForm ρ fenv φ) (multiNC1CompileForm ρ fenv ψ)
        else .or (multiNC1CompileForm ρ fenv φ) (multiNC1CompileForm ρ fenv ψ)
      r.WellFormed n ∧ r.depth ≤ D + max c₁ c₂ * eB * (Nat.log 2 (n + 2) + 1) + (max d₁ d₂ + 1) ∧
      r.size ≤ (n + 2) ^ (eB * (max k₁ k₂ + 2)) * S ∧
      ∀ x : Word, x.length = n →
        r.eval x = if isAnd then satSigmaB0 ρ (σFn x) φ && satSigmaB0 ρ (σFn x) ψ
          else satSigmaB0 ρ (σFn x) φ || satSigmaB0 ρ (σFn x) ψ := by
  intro n eB D S he hS ρ fenv σFn hρ hL hEnv
  obtain ⟨a1, a2, a3, a4⟩ := h₁ n eB D S he hS ρ fenv σFn hρ hL hEnv
  obtain ⟨b1, b2, b3, b4⟩ := h₂ n eB D S he hS ρ fenv σFn hρ hL hEnv
  have hB2 : 2 ≤ (n + 2) ^ eB := Nat.le_trans (by omega) (Nat.le_self_pow (by omega) (n + 2))
  let m := max k₁ k₂
  have hm1 : (n + 2) ^ (eB * k₁) * S ≤ (n + 2) ^ (eB * m) * S :=
    Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left eB (Nat.le_max_left _ _)))
  have hm2 : (n + 2) ^ (eB * k₂) * S ≤ (n + 2) ^ (eB * m) * S :=
    Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left eB (Nat.le_max_right _ _)))
  have hp : 1 ≤ (n + 2) ^ (eB * m) * S := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  have h4B : 4 ≤ (n + 2) ^ (eB * 2) := by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left hB2 2
  have hc1 := Nat.mul_le_mul_right (Nat.log 2 (n + 2) + 1) (Nat.mul_le_mul_right eB (Nat.le_max_left c₁ c₂))
  have hc2 := Nat.mul_le_mul_right (Nat.log 2 (n + 2) + 1) (Nat.mul_le_mul_right eB (Nat.le_max_right c₁ c₂))
  have hsz_common : 1 + (multiNC1CompileForm ρ fenv φ).size + (multiNC1CompileForm ρ fenv ψ).size ≤
      (n + 2) ^ (eB * (m + 2)) * S := by
    calc _ ≤ 4 * ((n + 2) ^ (eB * m) * S) := by omega
      _ ≤ (n + 2) ^ (eB * 2) * ((n + 2) ^ (eB * m) * S) := Nat.mul_le_mul_right _ h4B
      _ = (n + 2) ^ (eB * (m + 2)) * S := by
          rw [← Nat.mul_assoc, ← Nat.pow_add, show eB * 2 + eB * m = eB * (m + 2) by rw [Nat.mul_add, Nat.add_comm]]
  cases isAnd <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;>
    exact ⟨by simp only [NC1Formula.WellFormed, NC1Formula.valid, Bool.and_eq_true]; exact ⟨a1, b1⟩,
      by dsimp only [NC1Formula.depth]; omega, hsz_common,
      fun x hx => by dsimp only [NC1Formula.eval]; rw [a4 x hx, b4 x hx]⟩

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
  have hquant (isAll : Bool) (x : Nat) (b : NumTerm) (φ : SigmaB0Form)
      (c₁ d₁ k₁ : Nat) (h₁ : NC1FormSpec φ c₁ d₁ k₁) :
      ∀ (n eB D S : Nat), 1 ≤ eB → 1 ≤ S → ∀ (ρ : Nat → Nat) (fenv : Nat → List NC1Formula)
        (σFn : Word → Nat → Word), (∀ y, ρ y ≤ (n + 2) ^ eB) → (∀ U, (fenv U).length ≤ (n + 2) ^ eB) →
        NC1MultiEnvOk n D S fenv σFn →
        let bound := b.evalLen ρ (fun U => (fenv U).length)
        let eb := b.polyExp
        let r := nc1CombineList isAll ((List.range bound).map fun k => multiNC1CompileForm (updateEnv ρ x k) fenv φ)
        r.WellFormed n ∧
        r.depth ≤ D + (c₁ * eb + eb + 1) * eB * (Nat.log 2 (n + 2) + 1) + (d₁ + 1) ∧
        r.size ≤ (n + 2) ^ (eB * (eb * k₁ + eb + 2)) * S ∧
        ∀ xw : Word, xw.length = n →
          r.eval xw = if isAll then satSigmaB0 ρ (σFn xw) (.bAll x b φ) else satSigmaB0 ρ (σFn xw) (.bEx x b φ) := by
    intro n eB D S he hS ρ fenv σFn hρ hL hEnv
    let eb := b.polyExp; let B := (n + 2) ^ eB
    have hB2 : 2 ≤ B := Nat.le_trans (by omega) (Nat.le_self_pow (by omega) (n + 2))
    let bound := b.evalLen ρ (fun U => (fenv U).length)
    have hbound : bound ≤ (n + 2) ^ (eB * eb) := by
      rw [Nat.pow_mul]; exact numTerm_evalLen_le_pow_here b B hB2 ρ _ hρ hL
    have heB' : 1 ≤ eB * eb := Nat.mul_pos he b.polyExp_pos
    have hBB' : (n + 2) ^ eB ≤ (n + 2) ^ (eB * eb) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right eB b.polyExp_pos)
    let fs := (List.range bound).map fun k => multiNC1CompileForm (updateEnv ρ x k) fenv φ
    have hk_spec := fun k (hk : k < bound) =>
      h₁ n (eB * eb) D S heB' hS _ fenv σFn (updateEnv_le_bound ρ x k _ _ hρ hBB' (by omega))
        (fun U => Nat.le_trans (hL U) hBB') hEnv
    let D₁ := D + c₁ * (eB * eb) * (Nat.log 2 (n + 2) + 1) + d₁
    let S₁ := (n + 2) ^ (eB * eb * k₁) * S
    have hS₁_pos : 1 ≤ S₁ := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    have hmem : ∀ f ∈ fs, f.WellFormed n ∧ f.depth ≤ D₁ ∧ f.size ≤ S₁ := by
      intro f hf; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hf
      have h := hk_spec k (List.mem_range.mp hk); exact ⟨h.1, h.2.1, h.2.2.1⟩
    obtain ⟨r1, r2, r3, r4⟩ := nc1CombineList_spec n D₁ S₁ hS₁_pos isAll fs
      (fun f hf => (hmem f hf).1) (fun f hf => (hmem f hf).2.1) (fun f hf => (hmem f hf).2.2)
    have hlen : fs.length = bound := by simp [fs]
    have hp : 1 ≤ (n + 2) ^ (eB * eb) := Nat.pow_pos (by omega)
    refine ⟨r1, ?_, ?_, fun xw hxw => ?_⟩
    · have hb1 : bound + 1 ≤ (n + 2) ^ (eB * eb + eB) := by
        calc bound + 1 ≤ 2 * (n + 2) ^ (eB * eb) := by omega
          _ ≤ B * (n + 2) ^ (eB * eb) := Nat.mul_le_mul_right _ hB2
          _ = (n + 2) ^ (eB * eb + eB) := by dsimp only [B]; rw [Nat.mul_comm, ← Nat.pow_add]
      have hlog : Nat.log 2 (fs.length + 1) ≤ (eB * eb + eB) * (Nat.log 2 (n + 2) + 1) := by
        rw [hlen]; exact Nat.le_trans (Nat.log_mono_right hb1) (nat_log2_pow_le_here (n + 2) _)
      have hdist : (c₁ * eb + eb + 1) * eB * (Nat.log 2 (n + 2) + 1) =
          c₁ * (eB * eb) * (Nat.log 2 (n + 2) + 1) + (eB * eb + eB) * (Nat.log 2 (n + 2) + 1) := by
        simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]; rw [Nat.mul_left_comm eb eB, Nat.add_assoc]
      rw [hdist]; exact Nat.le_trans r2 (by dsimp only [D₁]; omega)
    · have h4 : 4 ≤ (n + 2) ^ (eB * 2) := by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left hB2 2
      have hfac : 2 * (fs.length + 1) ≤ (n + 2) ^ (eB * (eb + 2)) := by
        rw [hlen]
        calc 2 * (bound + 1) ≤ 4 * (n + 2) ^ (eB * eb) := by omega
          _ ≤ (n + 2) ^ (eB * 2) * (n + 2) ^ (eB * eb) := Nat.mul_le_mul_right _ h4
          _ = (n + 2) ^ (eB * (eb + 2)) := by
              rw [← Nat.pow_add, show eB * 2 + eB * eb = eB * (eb + 2) by rw [Nat.mul_add, Nat.add_comm]]
      calc _ ≤ 2 * (fs.length + 1) * S₁ := r3
        _ ≤ (n + 2) ^ (eB * (eb + 2)) * ((n + 2) ^ (eB * eb * k₁) * S) := Nat.mul_le_mul_right S₁ hfac
        _ = (n + 2) ^ (eB * (eb * k₁ + eb + 2)) * S := by
            rw [← Nat.mul_assoc, ← Nat.pow_add,
              show eB * (eb + 2) + eB * eb * k₁ = eB * (eb * k₁ + eb + 2) by
                simp only [Nat.mul_add, Nat.mul_assoc]; omega]
    · have hev : ∀ k < bound, (multiNC1CompileForm (updateEnv ρ x k) fenv φ).eval xw =
          satSigmaB0 (updateEnv ρ x k) (σFn xw) φ := fun k hk => (hk_spec k hk).2.2.2 xw hxw
      rw [r4 xw]; cases isAll <;> simp only [ite_true, ite_false, Bool.false_eq_true, satSigmaB0,
        hEnv.evalTerm_eq hxw ρ b, fs]
      · rw [List.any_map]; exact quant_range_eval false bound _ _ hev
      · rw [List.all_map]; exact quant_range_eval true bound _ _ hev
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
      have hgb := mem_getD_bounds (P := fun f : NC1Formula => f.WellFormed n ∧ f.depth ≤ D ∧ f.size ≤ S)
        (fenv U) (t.evalLen ρ fun V => (fenv V).length) (.const false)
        (fun f hf => hEnv.1 U f hf) ⟨rfl, Nat.zero_le _, by simp [NC1Formula.size]; exact hS⟩
      refine ⟨hgb.1, by simpa using hgb.2.1, by simpa using hgb.2.2, fun x hx => ?_⟩
      dsimp only [satSigmaB0]
      rw [hEnv.evalTerm_eq hx ρ t, ← hEnv.2 x hx U, getD_eval_eq_lookup (NC1Formula.eval x) (.const false) rfl]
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
        _ = (n + 2) ^ (eB * (k₁ + 1)) * S := by rw [← Nat.mul_assoc, pow_add_mul_left]
  | and φ ψ ih₁ ih₂ =>
      obtain ⟨c₁, d₁, k₁, h₁⟩ := ih₁; obtain ⟨c₂, d₂, k₂, h₂⟩ := ih₂
      exact ⟨max c₁ c₂, max d₁ d₂ + 1, max k₁ k₂ + 2, multiNC1_bin_spec true φ ψ c₁ d₁ k₁ c₂ d₂ k₂ h₁ h₂⟩
  | or φ ψ ih₁ ih₂ =>
      obtain ⟨c₁, d₁, k₁, h₁⟩ := ih₁; obtain ⟨c₂, d₂, k₂, h₂⟩ := ih₂
      exact ⟨max c₁ c₂, max d₁ d₂ + 1, max k₁ k₂ + 2, multiNC1_bin_spec false φ ψ c₁ d₁ k₁ c₂ d₂ k₂ h₁ h₂⟩
  | bAll x b φ ih =>
      obtain ⟨c₁, d₁, k₁, h₁⟩ := ih
      exact ⟨c₁ * b.polyExp + b.polyExp + 1, d₁ + 1, b.polyExp * k₁ + b.polyExp + 2,
        hquant true x b φ c₁ d₁ k₁ h₁⟩
  | bEx x b φ ih =>
      obtain ⟨c₁, d₁, k₁, h₁⟩ := ih
      exact ⟨c₁ * b.polyExp + b.polyExp + 1, d₁ + 1, b.polyExp * k₁ + b.polyExp + 2,
        hquant false x b φ c₁ d₁ k₁ h₁⟩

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

private theorem nc1BfvGateOuter_eval_bool :
    ∀ g0 g1 g2 c0 c1 c2 c3 c4 c5 c6 : Bool,
      (let xF (a b : Bool) := (a && !b) || (!a && b)
       let mF (a b c : Bool) := (a && b) || (xF a b && c)
       let mux (s a b : Bool) := (s && a) || (!s && b)
       let s1 := xF (xF c0 c1) c2
       let m1 := mF c4 c5 c6
       mux g2 (mux g1 (mux g0 false c0) (mux g0 (mF s1 m1 c3) (xF (xF s1 m1) c3)))
         (mux g1 (mux g0 (xF c0 c1) (!c0)) (mux g0 (c0 || c1) (c0 && c1)))) =
      bfvGateEval g0 g1 g2 c0 c1 c2 c3 c4 c5 c6 := by
  intro g0 g1 g2 c0 c1 c2 c3 c4 c5 c6
  have hxF : ∀ a b : Bool, ((a && !b) || (!a && b)) = xor a b := by decide
  cases g2 <;> cases g1 <;> cases g0 <;> simp only [bfvGateEval, hxF]
  · cases c0 <;> cases c1 <;> rfl
  · cases c0 <;> cases c1 <;> rfl
  · cases c0 <;> rfl
  · cases c0 <;> cases c1 <;> rfl
  · generalize (xor (xor c0 c1) c2) = s1; generalize ((c4 && c5) || (xor c4 c5 && c6)) = m1
    cases s1 <;> cases m1 <;> cases c3 <;> rfl
  · generalize (xor (xor c0 c1) c2) = s1; generalize ((c4 && c5) || (xor c4 c5 && c6)) = m1
    cases s1 <;> cases m1 <;> cases c3 <;> rfl
  · cases c0 <;> rfl
  · rfl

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
  dsimp only [nc1BfvGateOuter, nc1Mux, NC1Formula.eval]
  exact nc1BfvGateOuter_eval_bool _ _ _ _ _ _ _ _ _ _

/-- Instantiates `nc1BfvGateOuter` on 10 arbitrary `NC1Formula` subtrees via `composeNC1`. -/
def multiNC1BfvGate (g0 g1 g2 c0 c1 c2 c3 c4 c5 c6 : NC1Formula) : NC1Formula :=
  composeNC1 (fun idx => [g0, g1, g2, c0, c1, c2, c3, c4, c5, c6].getD idx (.const false))
    nc1BfvGateOuter

private theorem multiNC1BfvGate_spec (n D S : Nat) (hS : 1 ≤ S)
    (g0 g1 g2 : NC1Formula) (c : Fin 7 → NC1Formula)
    (hg0 : g0.WellFormed n ∧ g0.depth ≤ D ∧ g0.size ≤ S)
    (hg1 : g1.WellFormed n ∧ g1.depth ≤ D ∧ g1.size ≤ S)
    (hg2 : g2.WellFormed n ∧ g2.depth ≤ D ∧ g2.size ≤ S)
    (hc : ∀ r : Fin 7, (c r).WellFormed n ∧ (c r).depth ≤ D ∧ (c r).size ≤ S) :
    let r := multiNC1BfvGate g0 g1 g2 (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6)
    r.WellFormed n ∧ r.depth ≤ D + 14 ∧ r.size ≤ 512 * S ∧
    ∀ x : Word, r.eval x =
      bfvGateEval (g0.eval x) (g1.eval x) (g2.eval x)
        ((c 0).eval x) ((c 1).eval x) ((c 2).eval x) ((c 3).eval x)
        ((c 4).eval x) ((c 5).eval x) ((c 6).eval x) := by
  obtain ⟨o1, _, o3, o4⟩ := nc1BfvGateOuter_spec
  let xs := [g0, g1, g2, c 0, c 1, c 2, c 3, c 4, c 5, c 6]
  have hxs_len : xs.length = 10 := rfl
  have hgs : ∀ idx < 10, (xs.getD idx (.const false)).WellFormed n ∧
      (xs.getD idx (.const false)).depth ≤ D ∧ (xs.getD idx (.const false)).size ≤ S := fun idx hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hxs_len]; exact hi), Option.getD_some]
    match idx with
    | 0 => exact hg0 | 1 => exact hg1 | 2 => exact hg2 | 3 => exact hc 0 | 4 => exact hc 1
    | 5 => exact hc 2 | 6 => exact hc 3 | 7 => exact hc 4 | 8 => exact hc 5 | 9 => exact hc 6
    | k + 10 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 10 k) hi)
  dsimp only [multiNC1BfvGate]
  refine ⟨composeNC1_wellFormed _ (fun i hi => (hgs i hi).1) _ o1,
    Nat.le_trans
      (composeNC1_depth_le (fun idx => xs.getD idx (.const false)) 10 D (fun i hi => (hgs i hi).2.1) _ o1)
      (by omega),
    Nat.le_trans (composeNC1_size_le _ 10 S hS (fun i hi => (hgs i hi).2.2) _ o1) (Nat.mul_le_mul_right S o3),
    fun x => ?_⟩
  have hcomp := composeNC1_eval (fun idx => xs.getD idx (.const false)) (xs.map (·.eval x)) x
    (fun idx hi => by
      have hget := List.getElem?_eq_getElem (by rw [hxs_len]; exact hi)
      dsimp only [OracleCircuit.lookup]
      rw [List.getElem?_map, hget, Option.map_some, Option.getD_some, List.getD_eq_getElem?_getD, hget,
        Option.getD_some]) _ o1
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

private theorem multiNC1BFV_form_ok (φ : SigmaB0Form) (n eB eM D S cG dG kG cφ dφ kφ : Nat)
    (heBM : 1 ≤ eB * eM) (hS : 1 ≤ S) (hc : cφ ≤ cG) (hd : dφ ≤ dG) (hk : kφ ≤ kG)
    (hφ : NC1FormSpec φ cφ dφ kφ)
    (ρ' : Nat → Nat) (fenv : Nat → List NC1Formula) (σFn : Word → Nat → Word)
    (hρ' : ∀ y, ρ' y ≤ (n + 2) ^ (eB * eM)) (hLM : ∀ U, (fenv U).length ≤ (n + 2) ^ (eB * eM))
    (hEnv : NC1MultiEnvOk n D S fenv σFn) :
    let r := multiNC1CompileForm ρ' fenv φ
    r.WellFormed n ∧ r.depth ≤ D + cG * (eB * eM) * (Nat.log 2 (n + 2) + 1) + dG ∧
    r.size ≤ (n + 2) ^ (eB * eM * kG) * S ∧ ∀ x : Word, x.length = n → r.eval x = satSigmaB0 ρ' (σFn x) φ := by
  obtain ⟨r1, r2, r3, r4⟩ := hφ n (eB * eM) D S heBM hS ρ' fenv σFn hρ' hLM hEnv
  have hc' := Nat.mul_le_mul_right (Nat.log 2 (n + 2) + 1) (Nat.mul_le_mul_right (eB * eM) hc)
  have hk' := Nat.pow_le_pow_right (n := n + 2) (by omega) (Nat.mul_le_mul_left (eB * eM) hk)
  exact ⟨r1, by omega, Nat.le_trans r3 (Nat.mul_le_mul_right S hk'), r4⟩

private theorem multiNC1BFV_tap_spec (n D S : Nat) (hS : 1 ≤ S) (child : List NC1Formula)
    (hchild : ∀ f ∈ child, f.WellFormed n ∧ f.depth ≤ D ∧ f.size ≤ S) (od : Option Nat) :
    let tf := match od with | none => NC1Formula.const false | some d => child.getD d (.const false)
    (tf.WellFormed n ∧ tf.depth ≤ D ∧ tf.size ≤ S) ∧
    ∀ x : Word, tf.eval x = match od with
      | none => false
      | some d => OracleCircuit.lookup (child.map (·.eval x)) d := by
  dsimp only
  cases od with
  | none => exact ⟨⟨rfl, Nat.zero_le _, hS⟩, fun _ => rfl⟩
  | some d =>
      dsimp only
      refine ⟨?_, fun x => getD_eval_eq_lookup (NC1Formula.eval x) (.const false) rfl child d⟩
      by_cases hdlt : d < child.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdlt, Option.getD_some]
        exact hchild _ (List.getElem_mem hdlt)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        exact ⟨rfl, Nat.zero_le _, hS⟩

private abbrev NC1BFVFormOk (spec : BFVSpec) (φ : SigmaB0Form) (n Dg Sg a W : Nat)
    (ρ : Nat → Nat) (fenv : Nat → List NC1Formula) (σFn : Word → Nat → Word) : Prop :=
  ∀ m j, m < 2 * a → j < W →
    let ρ' := updateEnv (updateEnv ρ spec.mVar m) spec.jVar j
    let r := multiNC1CompileForm ρ' fenv φ
    r.WellFormed n ∧ r.depth ≤ Dg ∧ r.size ≤ Sg ∧
    ∀ x : Word, x.length = n → r.eval x = satSigmaB0 ρ' (σFn x) φ

private theorem multiNC1BFV_leaf_spec (spec : BFVSpec) (n Dg Sg' rem a W m : Nat)
    (ρ : Nat → Nat) (fenv : Nat → List NC1Formula) (σFn : Word → Nat → Word)
    (hm : m < 2 * a) (ham : a ≤ m) (hleaf : NC1BFVFormOk spec spec.leaf n Dg Sg' a W ρ fenv σFn) :
    let out := (List.range W).map fun j =>
      multiNC1CompileForm (updateEnv (updateEnv ρ spec.mVar m) spec.jVar j) fenv spec.leaf
    (∀ f ∈ out, f.WellFormed n ∧ f.depth ≤ Dg + 14 * rem ∧ f.size ≤ Sg') ∧
    ∀ x : Word, x.length = n →
      out.map (·.eval x) = evalBFVNode spec ρ (σFn x) a W (2 * a - m) m := by
  refine ⟨fun f hf => ?_, fun x hx => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hf
    obtain ⟨r1, r2, r3, _⟩ := hleaf m j hm (List.mem_range.mp hj)
    exact ⟨r1, by omega, r3⟩
  · rw [show 2 * a - m = (2 * a - m - 1) + 1 by omega]
    dsimp only [evalBFVNode]; simp only [ham, ↓reduceIte, List.map_map]
    apply List.map_congr_left; intro j hj
    exact (hleaf m j hm (List.mem_range.mp hj)).2.2.2 x hx

private theorem multiNC1BFV_flat_len (spec : BFVSpec) (ρ : Nat → Nat) (fenv : Nat → List NC1Formula)
    (a W H : Nat) (l : List Nat) :
    (l.map fun m => multiNC1BFVNode spec ρ fenv a W H m).flatten.length = l.length * W := by
  induction l with
  | nil => simp
  | cons m ls ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
        multiNC1BFVNode_length, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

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
  have hnode_spec (spec : BFVSpec) (n Dg Sg a W : Nat) (hSg : 1 ≤ Sg)
      (ρ : Nat → Nat) (fenv : Nat → List NC1Formula) (σFn : Word → Nat → Word)
      (hLen : ∀ x : Word, x.length = n → ∀ U, (σFn x U).length = (fenv U).length)
      (hleaf : NC1BFVFormOk spec spec.leaf n Dg Sg a W ρ fenv σFn)
      (hg0 : NC1BFVFormOk spec spec.g0 n Dg Sg a W ρ fenv σFn)
      (hg1 : NC1BFVFormOk spec spec.g1 n Dg Sg a W ρ fenv σFn)
      (hg2 : NC1BFVFormOk spec spec.g2 n Dg Sg a W ρ fenv σFn) :
      ∀ (rem m : Nat), m < 2 * a → (m = 0 ∨ a ≤ 2 ^ rem * m) →
        let out := multiNC1BFVNode spec ρ fenv a W rem m
        (∀ f ∈ out, f.WellFormed n ∧ f.depth ≤ Dg + 14 * rem ∧ f.size ≤ 512 ^ rem * Sg) ∧
        ∀ x : Word, x.length = n →
          out.map (·.eval x) = evalBFVNode spec ρ (σFn x) a W (2 * a - m) m := by
    intro rem; induction rem with
    | zero =>
        intro m hm hcond; dsimp only [multiNC1BFVNode]
        by_cases ham : a ≤ m
        · simp only [ham, ↓reduceIte]
          simpa using multiNC1BFV_leaf_spec spec n Dg Sg 0 a W m ρ fenv σFn hm ham hleaf
        · have hm0 : m = 0 := by rcases hcond with rfl | hge; rfl; simp at hge; omega
          subst hm0; simp only [ham, ↓reduceIte]
          refine ⟨fun f hf => ?_, fun x _ => ?_⟩
          · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hf
            exact ⟨rfl, Nat.zero_le _, by simp [NC1Formula.size]; exact hSg⟩
          · rw [show 2 * a - 0 = (2 * a - 1) + 1 by omega]
            dsimp only [evalBFVNode]; simp only [ham, ↓reduceIte, Nat.lt_irrefl, List.map_replicate]; rfl
    | succ rem ih =>
        intro m hm hcond; dsimp only [multiNC1BFVNode]
        have h512_pos : 1 ≤ 512 ^ rem * Sg := Nat.mul_pos (Nat.pow_pos (by decide)) hSg
        have hS_le : Sg ≤ 512 ^ rem * Sg := Nat.le_mul_of_pos_left Sg (Nat.pow_pos (by decide))
        have hS_succ : Sg ≤ 512 ^ (rem + 1) * Sg := Nat.le_mul_of_pos_left Sg (Nat.pow_pos (by decide))
        by_cases ham : a ≤ m
        · simp only [ham, ↓reduceIte]
          exact multiNC1BFV_leaf_spec spec n Dg (512 ^ (rem + 1) * Sg) (rem + 1) a W m
            ρ fenv σFn hm ham fun m' j hm' hj' => by
              obtain ⟨r1, r2, r3, r4⟩ := hleaf m' j hm' hj'
              exact ⟨r1, r2, Nat.le_trans r3 hS_succ, r4⟩
        · by_cases hmpos : 0 < m
          · simp only [ham, hmpos, ↓reduceIte]
            have hge : a ≤ 2 ^ (rem + 1) * m := by rcases hcond with rfl | hge; omega; exact hge
            have h2m : a ≤ 2 ^ rem * (2 * m) := by rw [Nat.pow_succ, Nat.mul_assoc] at hge; exact hge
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
            let ρ' (j : Nat) := updateEnv (updateEnv ρ spec.mVar m) spec.jVar j
            let tapF (j : Nat) (r : Fin 7) : NC1Formula :=
              match (List.range (2 * W)).find? (fun d =>
                satArithOnly (updateEnv (ρ' j) spec.dVar d) (fun U => (fenv U).length) (spec.sel r)) with
              | none => .const false | some d => child.getD d (.const false)
            let mkG (j : Nat) := multiNC1BfvGate
              (multiNC1CompileForm (ρ' j) fenv spec.g0) (multiNC1CompileForm (ρ' j) fenv spec.g1)
              (multiNC1CompileForm (ρ' j) fenv spec.g2)
              (tapF j 0) (tapF j 1) (tapF j 2) (tapF j 3) (tapF j 4) (tapF j 5) (tapF j 6)
            have hgate : ∀ j ∈ List.range W, (mkG j).WellFormed n ∧
                (mkG j).depth ≤ Dg + 14 * (rem + 1) ∧ (mkG j).size ≤ 512 ^ (rem + 1) * Sg ∧
                ∀ x : Word, (mkG j).eval x = bfvGateEval
                  ((multiNC1CompileForm (ρ' j) fenv spec.g0).eval x)
                  ((multiNC1CompileForm (ρ' j) fenv spec.g1).eval x)
                  ((multiNC1CompileForm (ρ' j) fenv spec.g2).eval x)
                  ((tapF j 0).eval x) ((tapF j 1).eval x) ((tapF j 2).eval x)
                  ((tapF j 3).eval x) ((tapF j 4).eval x) ((tapF j 5).eval x) ((tapF j 6).eval x) := by
              intro j hj
              have hj' := List.mem_range.mp hj
              obtain ⟨a1, a2, a3, _⟩ := hg0 m j hm hj'
              obtain ⟨b1, b2, b3, _⟩ := hg1 m j hm hj'
              obtain ⟨e1, e2, e3, _⟩ := hg2 m j hm hj'
              have hspec := multiNC1BfvGate_spec n (Dg + 14 * rem) (512 ^ rem * Sg) h512_pos
                (multiNC1CompileForm (ρ' j) fenv spec.g0) (multiNC1CompileForm (ρ' j) fenv spec.g1)
                (multiNC1CompileForm (ρ' j) fenv spec.g2) (tapF j)
                ⟨a1, Nat.le_trans a2 (Nat.le_add_right _ _), Nat.le_trans a3 hS_le⟩
                ⟨b1, Nat.le_trans b2 (Nat.le_add_right _ _), Nat.le_trans b3 hS_le⟩
                ⟨e1, Nat.le_trans e2 (Nat.le_add_right _ _), Nat.le_trans e3 hS_le⟩
                fun r => (multiNC1BFV_tap_spec n (Dg + 14 * rem) (512 ^ rem * Sg) h512_pos child hchild_ok _).1
              refine ⟨hspec.1, by have := hspec.2.1; omega, ?_, hspec.2.2.2⟩
              calc _ ≤ 512 * (512 ^ rem * Sg) := hspec.2.2.1
                _ = 512 ^ (rem + 1) * Sg := by rw [← Nat.mul_assoc, ← Nat.pow_succ']
            refine ⟨fun f hf => ?_, fun x hx => ?_⟩
            · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hf
              obtain ⟨g1, g2, g3, _⟩ := hgate j hj; exact ⟨g1, g2, g3⟩
            · rw [show 2 * a - m = (2 * a - m - 1) + 1 by omega]
              dsimp only [evalBFVNode]; simp only [ham, hmpos, ↓reduceIte, List.map_map]
              have hC_f : child.map (·.eval x) =
                  evalBFVNode spec ρ (σFn x) a W (2 * a - m - 1) (2 * m) ++
                  evalBFVNode spec ρ (σFn x) a W (2 * a - m - 1) (2 * m + 1) := by
                dsimp only [child]; rw [List.map_append, hL_ev x hx, hR_ev x hx]
                exact congrArg₂ (· ++ ·)
                  (evalBFVNode_fuel_irrel spec ρ (σFn x) a W _ _ (2 * m) (Nat.le_refl _) (by omega) (by omega))
                  (evalBFVNode_fuel_irrel spec ρ (σFn x) a W _ _ (2 * m + 1) (Nat.le_refl _) (by omega) (by omega))
              have hL_eq : (fun U => (σFn x U).length) = (fun U => (fenv U).length) :=
                funext fun U => hLen x hx U
              apply List.map_congr_left; intro j hj
              have hj' := List.mem_range.mp hj
              dsimp only [Function.comp_apply]
              rw [(hgate j hj).2.2.2 x, (hg0 m j hm hj').2.2.2 x hx, (hg1 m j hm hj').2.2.2 x hx,
                (hg2 m j hm hj').2.2.2 x hx, hL_eq]
              have htap := fun r : Fin 7 =>
                (multiNC1BFV_tap_spec n (Dg + 14 * rem) (512 ^ rem * Sg) h512_pos child hchild_ok
                  ((List.range (2 * W)).find? (fun d => satArithOnly
                    (updateEnv (ρ' j) spec.dVar d) (fun U => (fenv U).length) (spec.sel r)))).2 x
              rw [← hC_f, htap 0, htap 1, htap 2, htap 3, htap 4, htap 5, htap 6]; rfl
          · simp only [ham, hmpos, ↓reduceIte]
            refine ⟨fun f hf => ?_, fun x _ => ?_⟩
            · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hf
              exact ⟨rfl, Nat.zero_le _, Nat.le_trans hSg hS_succ⟩
            · rw [show 2 * a - m = (2 * a - m - 1) + 1 by omega]
              dsimp only [evalBFVNode]; simp only [ham, hmpos, ↓reduceIte, List.map_replicate]; rfl
  have h512_bound (n eB eA a : Nat) (he : 1 ≤ eB) (ha : a ≤ (n + 2) ^ (eB * eA)) :
      512 ^ (Nat.log 2 a + 1) ≤ (n + 2) ^ (eB * (9 * eA + 18)) := by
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
    calc 512 ^ (Nat.log 2 a + 1) = 512 ^ Nat.log 2 a * 512 := Nat.pow_succ _ _
      _ ≤ (n + 2) ^ (9 * (eB * eA + 1)) * (n + 2) ^ 9 := Nat.mul_le_mul hpow9 h512
      _ = (n + 2) ^ (9 * (eB * eA + 1) + 9) := (Nat.pow_add _ _ _).symm
      _ ≤ (n + 2) ^ (eB * (9 * eA + 18)) := Nat.pow_le_pow_right (by omega) hexp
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
          dsimp only [B]; rw [← Nat.pow_add, show eB + eB * eA = eB * (eA + 1) by
            rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]]
  have heM_pos : 1 ≤ eM := by dsimp only [eM]; omega
  have heBM : 1 ≤ eB * eM := Nat.mul_pos he heM_pos
  have hBBM : (n + 2) ^ eB ≤ (n + 2) ^ (eB * eM) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right eB heM_pos)
  have h2aM : 2 * a ≤ (n + 2) ^ (eB * eM) :=
    Nat.le_trans h2a_le (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left eB (Nat.le_max_left _ _)))
  have hWM : W ≤ (n + 2) ^ (eB * eM) :=
    Nat.le_trans hW_le (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left eB (Nat.le_max_right _ _)))
  have hρmj : ∀ m j, m < 2 * a → j < W →
      ∀ y, updateEnv (updateEnv ρ spec.mVar m) spec.jVar j y ≤ (n + 2) ^ (eB * eM) := fun m j hm hj =>
    updateEnv_le_bound _ spec.jVar j _ _
      (updateEnv_le_bound ρ spec.mVar m _ _ hρ hBBM (by omega)) (Nat.le_refl _) (by omega)
  have hL_M : ∀ U, (fenv U).length ≤ (n + 2) ^ (eB * eM) := fun U => Nat.le_trans (hL U) hBBM
  let Dg := D + cG * (eB * eM) * (Nat.log 2 (n + 2) + 1) + dG
  let Sg := (n + 2) ^ (eB * eM * kG) * S
  have hSg_pos : 1 ≤ Sg := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  have hc4 := max4_le cL c0 c1 c2; have hd4 := max4_le dL d0 d1 d2; have hk4 := max4_le kL k0 k1 k2
  have hok : ∀ φ cφ dφ kφ, cφ ≤ cG → dφ ≤ dG → kφ ≤ kG → NC1FormSpec φ cφ dφ kφ →
      NC1BFVFormOk spec φ n Dg Sg a W ρ fenv σFn := fun φ cφ dφ kφ hc hd hk hφ m j hm hj =>
    multiNC1BFV_form_ok φ n eB eM D S cG dG kG cφ dφ kφ heBM hS hc hd hk hφ _ fenv σFn
      (hρmj m j hm hj) hL_M hEnv
  have hnode := hnode_spec spec n Dg Sg a W hSg_pos ρ fenv σFn (fun x hx => hEnv.len_eq hx)
    (hok spec.leaf cL dL kL hc4.1 hd4.1 hk4.1 hL_f)
    (hok spec.g0 c0 d0 k0 hc4.2.1 hd4.2.1 hk4.2.1 h0_f)
    (hok spec.g1 c1 d1 k1 hc4.2.2.1 hd4.2.2.1 hk4.2.2.1 h1_f)
    (hok spec.g2 c2 d2 k2 hc4.2.2.2 hd4.2.2.2 hk4.2.2.2 h2_f)
  have hcond : ∀ m, m = 0 ∨ a ≤ 2 ^ H * m := fun m =>
    (Nat.eq_zero_or_pos m).imp id fun hm0 =>
      Nat.le_trans (Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide) a)) (Nat.le_mul_of_pos_right _ hm0)
  dsimp only [multiNC1CompileBFV]
  refine ⟨?_, ?_, fun f hf => ?_, fun x hx => ?_⟩
  · rw [multiNC1BFV_flat_len, List.length_range]
    dsimp only [BFVSpec.lenTerm, NumTerm.evalLen, a, W]; rw [Nat.two_mul]
  · rw [multiNC1BFV_flat_len, List.length_range]
    calc _ ≤ (n + 2) ^ (eB * (eA + 1)) * (n + 2) ^ (eB * eW) := Nat.mul_le_mul h2a_le hW_le
      _ = (n + 2) ^ (eB * (eA + eW + 1)) := by
          rw [← Nat.pow_add, show eB * (eA + 1) + eB * eW = eB * (eA + eW + 1) by
            simp only [Nat.mul_add, Nat.mul_one]; omega]
  · obtain ⟨row, hrow, hfrow⟩ := List.mem_flatten.mp hf
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hrow
    obtain ⟨h1, h2, h3⟩ := (hnode H m (List.mem_range.mp hm) (hcond m)).1 f hfrow
    have hlogA : Nat.log 2 a ≤ eB * eA * (Nat.log 2 (n + 2) + 1) :=
      Nat.le_trans (Nat.log_mono_right ha_le) (nat_log2_pow_le_here (n + 2) _)
    refine ⟨h1, ?_, ?_⟩
    · have hdist : (cG * eM + 14 * eA) * eB * (Nat.log 2 (n + 2) + 1) =
          cG * (eB * eM) * (Nat.log 2 (n + 2) + 1) + 14 * (eB * eA * (Nat.log 2 (n + 2) + 1)) := by
        simp only [Nat.add_mul, Nat.mul_assoc]; rw [Nat.mul_left_comm eM eB, Nat.mul_left_comm eA eB]
      have h14 : 14 * H ≤ 14 * (eB * eA * (Nat.log 2 (n + 2) + 1)) + 14 := by dsimp only [H]; omega
      dsimp only [Dg] at h2; omega
    · calc _ ≤ 512 ^ H * Sg := h3
        _ ≤ (n + 2) ^ (eB * (9 * eA + 18)) * Sg := Nat.mul_le_mul_right Sg (h512_bound n eB eA a he ha_le)
        _ = (n + 2) ^ (eB * (eM * kG + 9 * eA + 18)) * S := by
            dsimp only [Sg]; rw [← Nat.mul_assoc, ← Nat.pow_add,
              show eB * (9 * eA + 18) + eB * eM * kG = eB * (eM * kG + 9 * eA + 18) by
                simp only [Nat.mul_add, Nat.mul_assoc]; omega]
  · dsimp only [evalBFV]
    rw [hEnv.evalTerm_eq hx ρ spec.aTerm, hEnv.evalTerm_eq hx ρ spec.wTerm, List.map_flatten, List.map_map]
    exact congrArg List.flatten (List.map_congr_left fun m hm =>
      (hnode H m (List.mem_range.mp hm) (hcond m)).2 x hx)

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

private theorem multiNC1_getD_ok {n eB D S cM dM kM c' d' k' : Nat}
    (o : List NC1Formula) (hcm : c' ≤ cM) (hdm : d' ≤ dM) (hkm : k' ≤ kM)
    (hSM : 1 ≤ (n + 2) ^ (eB * kM) * S)
    (ho : ∀ f ∈ o, f.WellFormed n ∧ f.depth ≤ D + c' * eB * (Nat.log 2 (n + 2) + 1) + d' ∧
      f.size ≤ (n + 2) ^ (eB * k') * S) (i : Nat) :
    (o.getD i (.const false)).WellFormed n ∧
    (o.getD i (.const false)).depth ≤ D + cM * eB * (Nat.log 2 (n + 2) + 1) + dM ∧
    (o.getD i (.const false)).size ≤ (n + 2) ^ (eB * kM) * S := by
  by_cases hlt : i < o.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    obtain ⟨r1, r2, r3⟩ := ho _ (List.getElem_mem hlt)
    have hcm' := Nat.mul_le_mul_right (Nat.log 2 (n + 2) + 1) (Nat.mul_le_mul_right eB hcm)
    exact ⟨r1, by omega,
      Nat.le_trans r3 (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left eB hkm)))⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    exact ⟨rfl, Nat.zero_le _, hSM⟩

private theorem multiNC1_ite_body {n eB D S cM dM kM c₁ d₁ k₁ c₂ d₂ k₂ eT : Nat}
    (hB2 : 2 ≤ (n + 2) ^ eB) (hS : 1 ≤ S) (L : Nat) (hL_le : L ≤ (n + 2) ^ (eB * eT))
    (fc : NC1Formula) (o₁ o₂ : List NC1Formula)
    (hc₁ : c₁ ≤ cM) (hc₂ : c₂ ≤ cM) (hd₁ : d₁ ≤ dM) (hd₂ : d₂ ≤ dM) (hk₁ : k₁ ≤ kM) (hk₂ : k₂ ≤ kM)
    (hwfc : fc.WellFormed n) (hfc_d : fc.depth ≤ D + cM * eB * (Nat.log 2 (n + 2) + 1) + dM)
    (hfc_s : fc.size ≤ (n + 2) ^ (eB * kM) * S)
    (ho₁ : ∀ f ∈ o₁, f.WellFormed n ∧ f.depth ≤ D + c₁ * eB * (Nat.log 2 (n + 2) + 1) + d₁ ∧
      f.size ≤ (n + 2) ^ (eB * k₁) * S)
    (ho₂ : ∀ f ∈ o₂, f.WellFormed n ∧ f.depth ≤ D + c₂ * eB * (Nat.log 2 (n + 2) + 1) + d₂ ∧
      f.size ≤ (n + 2) ^ (eB * k₂) * S) :
    let outs := (List.range L).map fun i => nc1Mux fc (o₁.getD i (.const false)) (o₂.getD i (.const false))
    outs.length = L ∧ outs.length ≤ (n + 2) ^ (eB * eT) ∧
    (∀ f ∈ outs, f.WellFormed n ∧ f.depth ≤ D + cM * eB * (Nat.log 2 (n + 2) + 1) + (dM + 2) ∧
      f.size ≤ (n + 2) ^ (eB * (kM + 3)) * S) ∧
    ∀ (x : Word) (condVal : Bool) (w₁Val w₂Val : Word),
      fc.eval x = condVal → o₁.map (·.eval x) = w₁Val → o₂.map (·.eval x) = w₂Val →
      outs.map (·.eval x) = padToLen (if condVal then w₁Val else w₂Val) L := by
  let SM := (n + 2) ^ (eB * kM) * S
  have hSM_pos : 1 ≤ SM := Nat.mul_pos (Nat.pow_pos (by omega)) hS
  have h8 : 8 ≤ (n + 2) ^ (eB * 3) := by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left hB2 3
  refine ⟨by simp, by simp; exact hL_le, fun f hf => ?_, fun x condVal w₁Val w₂Val hfc hev₁ hev₂ =>
    ite_mux_list_eval (NC1Formula.eval x) nc1Mux (.const false) rfl (fun c a b => nc1Mux_eval x c a b)
      fc o₁ o₂ L condVal w₁Val w₂Val hfc hev₁ hev₂⟩
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
  have g1 := multiNC1_getD_ok o₁ hc₁ hd₁ hk₁ hSM_pos ho₁ i
  have g2 := multiNC1_getD_ok o₂ hc₂ hd₂ hk₂ hSM_pos ho₂ i
  refine ⟨nc1Mux_wellFormed hwfc g1.1 g2.1, Nat.le_trans (nc1Mux_depth_le _ _ _) (by omega), ?_⟩
  rw [nc1Mux_size]
  calc 2 * fc.size + (o₁.getD i (.const false)).size + (o₂.getD i (.const false)).size + 4 ≤ 8 * SM := by omega
    _ ≤ (n + 2) ^ (eB * 3) * SM := Nat.mul_le_mul_right SM h8
    _ = (n + 2) ^ (eB * (kM + 3)) * S := by
        dsimp only [SM]; rw [← Nat.mul_assoc, ← Nat.pow_add,
          show eB * 3 + eB * kM = eB * (kM + 3) by rw [Nat.mul_add, Nat.add_comm]]

private abbrev NC1WitSpec (w : SOWit .vnc1) (cW dW lW kW : Nat) : Prop :=
  ∀ (n eB D S : Nat), 1 ≤ eB → 1 ≤ S → ∀ (ρ : Nat → Nat) (fenv : Nat → List NC1Formula)
    (σFn : Word → Nat → Word), (∀ y, ρ y ≤ (n + 2) ^ eB) → (∀ U, (fenv U).length ≤ (n + 2) ^ eB) →
    NC1MultiEnvOk n D S fenv σFn →
    let outs := multiNC1CompileSOWit ρ fenv w
    outs.length = w.lenTerm.evalLen ρ (fun U => (fenv U).length) ∧ outs.length ≤ (n + 2) ^ (eB * lW) ∧
    (∀ f ∈ outs, f.WellFormed n ∧ f.depth ≤ D + cW * eB * (Nat.log 2 (n + 2) + 1) + dW ∧
      f.size ≤ (n + 2) ^ (eB * kW) * S) ∧
    ∀ x : Word, x.length = n → outs.map (·.eval x) = w.eval ρ (σFn x)

private theorem multiNC1_strDef_spec (F : SigmaB0StrDef) (cF dF kF : Nat) (hF : NC1FormSpec F.bitForm cF dF kF) :
    NC1WitSpec (.strDef F) (cF * F.lenTerm.polyExp) dF F.lenTerm.polyExp (F.lenTerm.polyExp * kF) := by
  intro n eB D S he hS ρ fenv σFn hρ hL hEnv
  let eL := F.lenTerm.polyExp
  have hB2 : 2 ≤ (n + 2) ^ eB := Nat.le_trans (by omega) (Nat.le_self_pow (by omega) (n + 2))
  let L := F.lenTerm.evalLen ρ (fun U => (fenv U).length)
  have hL_le : L ≤ (n + 2) ^ (eB * eL) := by
    rw [Nat.pow_mul]; exact numTerm_evalLen_le_pow_here F.lenTerm _ hB2 ρ _ hρ hL
  have heBL : 1 ≤ eB * eL := Nat.mul_pos he F.lenTerm.polyExp_pos
  have hBBL : (n + 2) ^ eB ≤ (n + 2) ^ (eB * eL) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right eB F.lenTerm.polyExp_pos)
  have hL_B : ∀ U, (fenv U).length ≤ (n + 2) ^ (eB * eL) := fun U => Nat.le_trans (hL U) hBBL
  have hi_spec := fun i (hilt : i < L) =>
    hF n (eB * eL) D S heBL hS _ fenv σFn
      (updateEnv_le_bound ρ F.bitVar i _ _ hρ hBBL (by omega)) hL_B hEnv
  dsimp only [multiNC1CompileSOWit, SOWit.lenTerm]
  refine ⟨by simp, by simp; exact hL_le, fun f hf => ?_, fun x hx => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
    obtain ⟨r1, r2, r3, _⟩ := hi_spec i (List.mem_range.mp hi)
    have hc : cF * (eB * eL) = cF * eL * eB := by rw [Nat.mul_assoc, Nat.mul_comm eB eL, ← Nat.mul_assoc]
    have hk : eB * eL * kF = eB * (eL * kF) := Nat.mul_assoc _ _ _
    exact ⟨r1, by rw [hc] at r2; exact r2, by rw [hk] at r3; exact r3⟩
  · dsimp only [SOWit.eval, SigmaB0StrDef.eval]
    rw [hEnv.evalTerm_eq hx ρ F.lenTerm, List.map_map]
    exact List.map_congr_left fun i hi => (hi_spec i (List.mem_range.mp hi)).2.2.2 x hx

private theorem multiNC1_letStr_spec (Z : Nat) (t : NumTerm) (ht : NumTerm.hasStrVar Z t = false)
    (g body : SOWit .vnc1) (cg dg lg kg cb db lb kb : Nat)
    (hg : NC1WitSpec g cg dg lg kg) (hb : NC1WitSpec body cb db lb kb) :
    NC1WitSpec (.letStr Z t ht g body) (cg + cb * max 1 lg) (dg + db) t.polyExp (max 1 lg * kb + kg) := by
  intro n eB D S he hS ρ fenv σFn hρ hL hEnv
  let eg := max 1 lg
  have hB2 : 2 ≤ (n + 2) ^ eB := Nat.le_trans (by omega) (Nat.le_self_pow (by omega) (n + 2))
  obtain ⟨_, hlg, hog, hevg⟩ := hg n eB D S he hS ρ fenv σFn hρ hL hEnv
  set og := multiNC1CompileSOWit ρ fenv g
  have heBg : 1 ≤ eB * eg := Nat.mul_pos he (by dsimp only [eg]; omega)
  have hBBg : (n + 2) ^ eB ≤ (n + 2) ^ (eB * eg) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right eB (by dsimp only [eg]; omega))
  let Dg := D + cg * eB * (Nat.log 2 (n + 2) + 1) + dg
  let Sg := (n + 2) ^ (eB * kg) * S
  have hSg_pos : 1 ≤ Sg := Nat.mul_pos (Nat.pow_pos (by omega)) hS
  have hEnvg := hEnv.update Z og (fun x => g.eval ρ (σFn x)) (B := n + 2) (kO := eB * kg)
    (show D + (cg * eB * (Nat.log 2 (n + 2) + 1) + dg) ≤ Dg by dsimp only [Dg]; omega)
    (Nat.pow_pos (by omega)) hog hevg
  have hLg := nc1_update_len_le fenv Z og n eB lg hL hlg
  obtain ⟨_, _, hob, hevb⟩ := hb n (eB * eg) Dg Sg heBg hSg_pos ρ (updateEnv fenv Z og) _
    (fun y => Nat.le_trans (hρ y) hBBg) hLg hEnvg
  set ob := multiNC1CompileSOWit ρ (updateEnv fenv Z og) body
  let L := t.evalLen ρ (fun U => (fenv U).length)
  have hlen := len_take_rep ob L (NC1Formula.const false)
  have hpow : (n + 2) ^ (eB * eg * kb) * Sg = (n + 2) ^ (eB * (eg * kb + kg)) * S := by
    dsimp only [Sg]; rw [← Nat.mul_assoc, ← Nat.pow_add,
      show eB * eg * kb + eB * kg = eB * (eg * kb + kg) by simp only [Nat.mul_add, Nat.mul_assoc]]
  have hcd : (cg + cb * eg) * eB * (Nat.log 2 (n + 2) + 1) =
      cg * eB * (Nat.log 2 (n + 2) + 1) + cb * (eB * eg) * (Nat.log 2 (n + 2) + 1) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc cb eg eB, Nat.mul_comm eg eB, ← Nat.mul_assoc cb]
  dsimp only [multiNC1CompileSOWit, SOWit.lenTerm]
  refine ⟨hlen, by rw [hlen, Nat.pow_mul]; exact numTerm_evalLen_le_pow_here t _ hB2 ρ _ hρ hL,
    all_take_append_rep ob L (.const false)
      (fun f hf => have ⟨r1, r2, r3⟩ := hob f hf; ⟨r1, by dsimp only [Dg] at r2; rw [hcd]; omega, by rwa [hpow] at r3⟩)
      ⟨rfl, Nat.zero_le _, Nat.mul_pos (Nat.pow_pos (by omega)) hS⟩,
    fun x hx => ?_⟩
  · dsimp only [SOWit.eval]; rw [hEnv.evalTerm_eq hx ρ t]
    exact padToLen_eval_take_rep (NC1Formula.eval x) (.const false) rfl ob L _ (hevb x hx)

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
  have hite (cond : SigmaB0Form) (t : NumTerm) (w₁ w₂ : SOWit .vnc1)
      (cc dc kc c₁ d₁ l₁ k₁ c₂ d₂ l₂ k₂ : Nat)
      (hc : NC1FormSpec cond cc dc kc) (h₁ : NC1WitSpec w₁ c₁ d₁ l₁ k₁) (h₂ : NC1WitSpec w₂ c₂ d₂ l₂ k₂) :
      NC1WitSpec (.ite cond t w₁ w₂) (max cc (max c₁ c₂)) (max dc (max d₁ d₂) + 2) t.polyExp
        (max kc (max k₁ k₂) + 3) := by
    intro n eB D S he hS ρ fenv σFn hρ hL hEnv
    let cM := max cc (max c₁ c₂); let dM := max dc (max d₁ d₂); let kM := max kc (max k₁ k₂)
    have hB2 : 2 ≤ (n + 2) ^ eB := Nat.le_trans (by omega) (Nat.le_self_pow (by omega) (n + 2))
    obtain ⟨hwfc, hdc, hszc, hevc⟩ := hc n eB D S he hS ρ fenv σFn hρ hL hEnv
    obtain ⟨_, _, ho₁, hev₁⟩ := h₁ n eB D S he hS ρ fenv σFn hρ hL hEnv
    obtain ⟨_, _, ho₂, hev₂⟩ := h₂ n eB D S he hS ρ fenv σFn hρ hL hEnv
    have hL_le : t.evalLen ρ (fun U => (fenv U).length) ≤ (n + 2) ^ (eB * t.polyExp) := by
      rw [Nat.pow_mul]; exact numTerm_evalLen_le_pow_here t _ hB2 ρ _ hρ hL
    have hcc : cc * eB * (Nat.log 2 (n + 2) + 1) ≤ cM * eB * (Nat.log 2 (n + 2) + 1) :=
      Nat.mul_le_mul_right (Nat.log 2 (n + 2) + 1) (Nat.mul_le_mul_right eB (max3_le cc c₁ c₂).1)
    have hfc_s : (multiNC1CompileForm ρ fenv cond).size ≤ (n + 2) ^ (eB * kM) * S :=
      Nat.le_trans hszc (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega)
        (Nat.mul_le_mul_left eB (max3_le kc k₁ k₂).1)))
    have hb := multiNC1_ite_body (cM := cM) (dM := dM) (kM := kM) hB2 hS _ hL_le
      (multiNC1CompileForm ρ fenv cond) _ _ (max3_le _ c₁ c₂).2.1 (max3_le _ c₁ c₂).2.2
      (max3_le _ d₁ d₂).2.1 (max3_le _ d₁ d₂).2.2 (max3_le _ k₁ k₂).2.1 (max3_le _ k₁ k₂).2.2
      hwfc (Nat.le_trans hdc (Nat.add_le_add (Nat.add_le_add_left hcc D) (max3_le dc d₁ d₂).1))
      hfc_s ho₁ ho₂
    dsimp only [multiNC1CompileSOWit, SOWit.lenTerm]
    refine ⟨hb.1, hb.2.1, hb.2.2.1, fun x hx => ?_⟩
    dsimp only [SOWit.eval]; rw [hEnv.evalTerm_eq hx ρ t]
    exact hb.2.2.2 x (satSigmaB0 ρ (σFn x) cond) _ _ (hevc x hx) (hev₁ x hx) (hev₂ x hx)
  have hiteSat (Y : Nat) (cand : SOWit .vnc1) (φ : SigmaB0Form) (t : NumTerm)
      (w₁ w₂ : SOWit .vnc1) (cC dC lC kC cφ dφ kφ c₁ d₁ l₁ k₁ c₂ d₂ l₂ k₂ : Nat)
      (hC : NC1WitSpec cand cC dC lC kC) (hφ : NC1FormSpec φ cφ dφ kφ)
      (h₁ : NC1WitSpec w₁ c₁ d₁ l₁ k₁) (h₂ : NC1WitSpec w₂ c₂ d₂ l₂ k₂) :
      NC1WitSpec (.iteSat Y cand φ t w₁ w₂) (max (cC + cφ * max 1 lC) (max c₁ c₂))
        (max (dC + dφ) (max d₁ d₂) + 2) t.polyExp (max (max 1 lC * kφ + kC) (max k₁ k₂) + 3) := by
    intro n eB D S he hS ρ fenv σFn hρ hL hEnv
    let eC := max 1 lC
    let cM := max (cC + cφ * eC) (max c₁ c₂)
    let dM := max (dC + dφ) (max d₁ d₂)
    let kM := max (eC * kφ + kC) (max k₁ k₂)
    have hB2 : 2 ≤ (n + 2) ^ eB := Nat.le_trans (by omega) (Nat.le_self_pow (by omega) (n + 2))
    obtain ⟨_, hlC, hoC, hevC⟩ := hC n eB D S he hS ρ fenv σFn hρ hL hEnv
    set oC := multiNC1CompileSOWit ρ fenv cand
    have heBC : 1 ≤ eB * eC := Nat.mul_pos he (Nat.le_trans (by decide) (Nat.le_max_left 1 lC))
    have hBBC : (n + 2) ^ eB ≤ (n + 2) ^ (eB * eC) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right eB (Nat.le_trans (by decide) (Nat.le_max_left 1 lC)))
    let DC := D + cC * eB * (Nat.log 2 (n + 2) + 1) + dC
    let SC := (n + 2) ^ (eB * kC) * S
    have hSC_pos : 1 ≤ SC := Nat.mul_pos (Nat.pow_pos (by omega)) hS
    have hEnvC := hEnv.update Y oC (fun x => cand.eval ρ (σFn x)) (B := n + 2) (kO := eB * kC)
      (show D + (cC * eB * (Nat.log 2 (n + 2) + 1) + dC) ≤ DC by dsimp only [DC]; omega)
      (Nat.pow_pos (by omega)) hoC hevC
    have hLC := nc1_update_len_le fenv Y oC n eB lC hL hlC
    obtain ⟨hwfφ, hdφ, hszφ, hevφ⟩ := hφ n (eB * eC) DC SC heBC hSC_pos ρ (updateEnv fenv Y oC) _
      (fun y => Nat.le_trans (hρ y) hBBC) hLC hEnvC
    obtain ⟨_, _, ho₁, hev₁⟩ := h₁ n eB D S he hS ρ fenv σFn hρ hL hEnv
    obtain ⟨_, _, ho₂, hev₂⟩ := h₂ n eB D S he hS ρ fenv σFn hρ hL hEnv
    have hL_le : t.evalLen ρ (fun U => (fenv U).length) ≤ (n + 2) ^ (eB * t.polyExp) := by
      rw [Nat.pow_mul]; exact numTerm_evalLen_le_pow_here t _ hB2 ρ _ hρ hL
    have hφ_d : (multiNC1CompileForm ρ (updateEnv fenv Y oC) φ).depth ≤
        D + cM * eB * (Nat.log 2 (n + 2) + 1) + dM := by
      have hcd1 : (cC + cφ * eC) * eB = cC * eB + cφ * (eB * eC) := by
        rw [Nat.add_mul, Nat.mul_assoc cφ eC eB, Nat.mul_comm eC eB, ← Nat.mul_assoc]
      have hcd2 := Nat.mul_le_mul_right (Nat.log 2 (n + 2) + 1)
        (Nat.mul_le_mul_right eB (Nat.le_max_left (cC + cφ * eC) (max c₁ c₂)))
      rw [hcd1, Nat.add_mul] at hcd2
      have hd_φ : dC + dφ ≤ max (dC + dφ) (max d₁ d₂) := Nat.le_max_left _ _
      dsimp only [DC] at hdφ; dsimp only [cM, dM]; omega
    have hφ_s : (multiNC1CompileForm ρ (updateEnv fenv Y oC) φ).size ≤ (n + 2) ^ (eB * kM) * S := by
      have hpow : (n + 2) ^ (eB * eC * kφ) * SC = (n + 2) ^ (eB * (eC * kφ + kC)) * S := by
        dsimp only [SC]; rw [← Nat.mul_assoc, ← Nat.pow_add,
          show eB * eC * kφ + eB * kC = eB * (eC * kφ + kC) by simp only [Nat.mul_add, Nat.mul_assoc]]
      rw [hpow] at hszφ
      exact Nat.le_trans hszφ (Nat.mul_le_mul_right S
        (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left eB (Nat.le_max_left _ _))))
    have hb := multiNC1_ite_body (cM := cM) (dM := dM) (kM := kM) hB2 hS _ hL_le
      (multiNC1CompileForm ρ (updateEnv fenv Y oC) φ) _ _
      (max3_le _ c₁ c₂).2.1 (max3_le _ c₁ c₂).2.2
      (max3_le _ d₁ d₂).2.1 (max3_le _ d₁ d₂).2.2
      (max3_le _ k₁ k₂).2.1 (max3_le _ k₁ k₂).2.2
      hwfφ hφ_d hφ_s ho₁ ho₂
    dsimp only [multiNC1CompileSOWit, SOWit.lenTerm]
    refine ⟨hb.1, hb.2.1, hb.2.2.1, fun x hx => ?_⟩
    dsimp only [SOWit.eval]; rw [hEnv.evalTerm_eq hx ρ t]
    exact hb.2.2.2 x (satSigmaB0 ρ (updateEnv (σFn x) Y (cand.eval ρ (σFn x))) φ) _ _
      (hevφ x hx) (hev₁ x hx) (hev₂ x hx)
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
            (NC1Formula.const false)).length = t.evalLen ρ (fun U => (fenv U).length) :=
        len_take_rep (fenv Z) _ _
      refine ⟨hlen, by rw [hlen, Nat.pow_mul]; exact numTerm_evalLen_le_pow_here t _ hB2 ρ _ hρ hL,
        all_take_append_rep (fenv Z) _ (.const false)
          (fun f hf => have ⟨r1, r2, r3⟩ := hEnv.1 Z f hf; ⟨r1, by omega, by simpa using r3⟩)
          ⟨rfl, Nat.zero_le _, by simp [NC1Formula.size]; exact hS⟩,
        fun x hx => ?_⟩
      · dsimp only [SOWit.eval]; rw [hEnv.evalTerm_eq hx ρ t]
        exact padToLen_eval_take_rep (NC1Formula.eval x) (.const false) rfl (fenv Z) _ _ (hEnv.2 x hx Z)
  | strDef F =>
      obtain ⟨cF, dF, kF, hF⟩ := multiNC1CompileForm_spec F.bitForm
      exact ⟨_, _, _, _, multiNC1_strDef_spec F cF dF kF hF⟩
  | ite cond t w₁ w₂ ih₁ ih₂ =>
      obtain ⟨cc, dc, kc, hc⟩ := multiNC1CompileForm_spec cond
      obtain ⟨c₁, d₁, l₁, k₁, h₁⟩ := ih₁
      obtain ⟨c₂, d₂, l₂, k₂, h₂⟩ := ih₂
      exact ⟨_, _, _, _, hite cond t w₁ w₂ cc dc kc c₁ d₁ l₁ k₁ c₂ d₂ l₂ k₂ hc h₁ h₂⟩
  | iteSat Y cand φ t w₁ w₂ ihC ih₁ ih₂ =>
      obtain ⟨cC, dC, lC, kC, hC⟩ := ihC
      obtain ⟨cφ, dφ, kφ, hφ⟩ := multiNC1CompileForm_spec φ
      obtain ⟨c₁, d₁, l₁, k₁, h₁⟩ := ih₁
      obtain ⟨c₂, d₂, l₂, k₂, h₂⟩ := ih₂
      exact ⟨_, _, _, _, hiteSat Y cand φ t w₁ w₂
        cC dC lC kC cφ dφ kφ c₁ d₁ l₁ k₁ c₂ d₂ l₂ k₂ hC hφ h₁ h₂⟩
  | letStr Z t hC g body ihg ihb =>
      obtain ⟨cg, dg, lg, kg, hg⟩ := ihg
      obtain ⟨cb, db, lb, kb, hb⟩ := ihb
      exact ⟨_, _, _, _, multiNC1_letStr_spec Z t hC g body cg dg lg kg cb db lb kb hg hb⟩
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
  simp only [ac0InputSlice, List.map_map, List.getElem_map, List.getElem_finRange,
    Function.comp_apply, AC02Formula.eval, wordAssignment, OracleCircuit.lookup,
    List.getElem_take, List.getElem_drop]
  rw [List.getElem?_eq_getElem (by simp [ac0InputSlice] at hj1; omega), Option.getD_some]; rfl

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
    simp only [tc0InputSlice, List.map_map, List.getElem_map, List.getElem_range,
      Function.comp_apply, TC0Circuit.eval, tc0EvalGates, List.foldl_cons, List.foldl_nil,
      TC0GateOp.eval, OracleCircuit.lookup, List.getElem_take, List.getElem_drop,
      List.nil_append, List.getElem?_cons_zero, Option.getD_some]
    rw [List.getElem?_eq_getElem (by simp [tc0InputSlice] at hj1; omega), Option.getD_some]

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
    simp only [nc1InputSlice, List.map_map, List.getElem_map, List.getElem_range,
      Function.comp_apply, NC1Formula.eval, OracleCircuit.lookup, List.getElem_take, List.getElem_drop]
    rw [List.getElem?_eq_getElem (by simp [nc1InputSlice] at hj1; omega), Option.getD_some]

end PNP.VTC0AndVNC1KPTWitnessing

