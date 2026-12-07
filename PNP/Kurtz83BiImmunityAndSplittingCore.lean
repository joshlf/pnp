/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Kurtz83CantorMeasureOracleCore

/-!
# Kurtz (1983) Core Refutations: Collapsing Base Oracles, Split-Oracle Independence, and Immunity

This module develops the core constructions and Cantor-space measure-one proofs for
Stuart A. Kurtz (1983), *"On the random oracle hypothesis"*, *Information and Control*
**57**(1):40–47 (April 1983, `doi:10.1016/s0019-9958(83)80023-0`).

## Contents

1. **Query Rewriting, Reducibility Closure, and Finite-Perturbation Invariance (`Section 1`):**
   - Generic query-substitution compiler `mapQueryTerm` with factor-`K` operational simulation
     (`evalTerm_mapQuery`), unifying `liftLeftTerm` (`RedM A L₁ L₂ → RedT A L₁ L₂`) and
     `patchTerm` (finite-patch lookup tables).
   - Constructive finite-list decidability (`inP_mem_list`) and downward closure of `P^A` under
     `≤_m^{p,A}` (`inP_of_redM`).
   - Exact finite-perturbation invariance of `InP`, `InNP`, `InCoNP`, `InPSPACE`, `IsPImmune`,
     and `IsPBiImmune`, proving `IsAcceptableRelativization` for all Kurtz (1983) predicates.
2. **Computable Collapsing Base Oracle `collapseOracle` (`Section 2`):**
   - Explicit computable `PSPACE`-universal fixed-point oracle `collapseOracle : Oracle` defined
     by well-founded recursion on query length `q.length`.
   - Proves `P^{collapseOracle} = NP^{collapseOracle} = co-NP^{collapseOracle} =
     PSPACE^{collapseOracle}` and hence `collapseOracle` admits zero `P`-immune languages in `NP`.
3. **Split-Oracle Independence and `P^{A_1}`-Bi-Immunity (`Section 3`):**
   - Exact XOR-bijection fiber counting (`card_filter_free_coords`) on finite Boolean cubes.
   - Proves with Cantor measure `1` that `L_left_only A ∈ P^{A_0}` lies outside `NP^{A_1}` (so
     `P^{A_0} ≠ P^{A_1}` and `NP^{A_0} ≠ NP^{A_1}` hold with measure `1`, despite being false at
     `emptyOracle` and invariant under all finite perturbations of `A`) and is `P^{A_1}`-bi-immune.
4. **Tower-Sparsified Block Language `L_Kurtz` (`Section 4`):**
   - Super-polynomial tower lengths `towerLen k` (`towerLen 0 = 4`, `towerLen (k + 1) = 2 ^ towerLen k`)
     with polynomial-time syntactic recognizer `isTowerTerm`, defining sparse `L_Kurtz X ∈ NP^X`
     and `coL_Kurtz X ∈ co-NP^X`.
   - Exact zero-free block counting bounds (`one_sub_inv_pow_le_half`,
     `one_sub_inv_two_pow_ge_quarter`, `card_filter_avoid_blocks`) and word-index bijection
     `wordOfFin`, preparing the measure-1 infinitude, `P`-immunity, and `NP ≠ co-NP` theorems in
     `PNP.Kurtz83ROHCounterexamplesAndSharpnessTheorem`.
-/

set_option autoImplicit false

namespace PNP.Kurtz83BiImmunityAndSplittingCore

open scoped BigOperators
open PNP.Kurtz83CantorMeasureOracleCore

/-- Helper: `List.any` agrees when predicates agree on all list elements. -/
private theorem list_any_congr {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.any_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

/-- Helper: `List.all` agrees when predicates agree on all list elements. -/
private theorem list_all_congr {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.all_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

/-- Helper: finite sum over a pair-indexed cover is bounded by a double rectangle sum. -/
private theorem sum_pair_cover_le (f : Nat → Nat → ℚ) (hf : ∀ a b, 0 ≤ f a b) (N : Nat) :
    (Finset.range N).sum (fun k => f (Nat.unpair k).1 (Nat.unpair k).2) ≤
      (Finset.range N).sum (fun a => (Finset.range N).sum (fun b => f a b)) := by
  rw [← Finset.sum_product']
  have hsub : (Finset.range N).image Nat.unpair ⊆ Finset.range N ×ˢ Finset.range N := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
    have hk' : k < N := Finset.mem_range.mp hk
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩
    · exact lt_of_le_of_lt (Nat.unpair_left_le k) hk'
    · exact lt_of_le_of_lt (Nat.unpair_right_le k) hk'
  have hinj : Set.InjOn Nat.unpair (Finset.range N : Set Nat) :=
    fun a _ b _ h => by
      have := congrArg (fun p => Nat.pair p.1 p.2) h
      simpa [Nat.pair_unpair] using this
  calc (Finset.range N).sum (fun k => f (Nat.unpair k).1 (Nat.unpair k).2)
      = ((Finset.range N).image Nat.unpair).sum (fun p => f p.1 p.2) := by
          rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
    _ ≤ (Finset.range N ×ˢ Finset.range N).sum (fun p => f p.1 p.2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hf p.1 p.2)

/-! ## Section 1: Query Rewriting, Reducibility Closure, and Finite-Perturbation Invariance -/

/-- Generic syntactic query rewriter replacing every `.query e` node with
`.letIn (mapQueryTerm h e) h`, where `h` receives the queried word at `var 0`. -/
def mapQueryTerm (h : OracleTerm) : OracleTerm → OracleTerm
  | .var i => .var i
  | .constWord w => .constWord w
  | .consBit b e => .consBit b (mapQueryTerm h e)
  | .tailWord e => .tailWord (mapQueryTerm h e)
  | .headWord e => .headWord (mapQueryTerm h e)
  | .eqWord e₁ e₂ => .eqWord (mapQueryTerm h e₁) (mapQueryTerm h e₂)
  | .ite c t e => .ite (mapQueryTerm h c) (mapQueryTerm h t) (mapQueryTerm h e)
  | .letIn e₁ e₂ => .letIn (mapQueryTerm h e₁) (mapQueryTerm h e₂)
  | .query e => .letIn (mapQueryTerm h e) h
  | .call2 e₁ e₂ sub => .call2 (mapQueryTerm h e₁) (mapQueryTerm h e₂) (mapQueryTerm h sub)
  | .repFalse p e => .repFalse p (mapQueryTerm h e)
  | .iter2 cnt i1 i2 s1 s2 =>
      .iter2 (mapQueryTerm h cnt) (mapQueryTerm h i1) (mapQueryTerm h i2)
        (mapQueryTerm h s1) (mapQueryTerm h s2)

/-- Unified factor-`K` operational simulation theorem for `mapQueryTerm h`: whenever `h` simulates
oracle `A` under oracle `A'` using at most `K - 1` units of fuel, `mapQueryTerm h t` simulates
every halting evaluation of `t` on `A` within `K * fuel` steps on `A'`. -/
theorem evalTerm_mapQuery (A A' : Oracle) (h : OracleTerm) (K : Nat) (hK : 2 ≤ K)
    (hsim : ∀ (env : List Word) (q : Word) (f : Nat), K - 1 ≤ f →
      ∃ tr rem, evalTerm A' f (q :: env) h = some (if A q then [true] else [], tr, rem) ∧
        f - (K - 1) ≤ rem) :
    ∀ fuel : Nat,
      (∀ env t v tr rem, evalTerm A fuel env t = some (v, tr, rem) →
        ∃ tr' rem', evalTerm A' (K * fuel) env (mapQueryTerm h t) = some (v, tr', rem') ∧
          K * rem ≤ rem') ∧
      (∀ env s1 s2 vc a1 a2 tr0 tr0' v tr rem,
        evalIter2 A fuel env s1 s2 vc a1 a2 tr0 = some (v, tr, rem) →
        ∃ tr' rem', evalIter2 A' (K * fuel) env (mapQueryTerm h s1) (mapQueryTerm h s2)
          vc a1 a2 tr0' = some (v, tr', rem') ∧ K * rem ≤ rem') := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    constructor
    · intro env t v tr rem hev
      cases fuel with
      | zero => simp [evalTerm] at hev
      | succ fuel =>
        have hstep : K * (fuel + 1) = (K * fuel + (K - 1)) + 1 := by rw [Nat.mul_succ]; omega
        rw [hstep]
        cases t with
        | var i =>
          simp only [evalTerm, mapQueryTerm, Option.some.injEq, Prod.mk.injEq] at hev ⊢
          rcases hev with ⟨rfl, rfl, rfl⟩; exact ⟨[], K * fuel + (K - 1), ⟨rfl, rfl, rfl⟩, by omega⟩
        | constWord w =>
          simp only [evalTerm, mapQueryTerm, Option.some.injEq, Prod.mk.injEq] at hev ⊢
          rcases hev with ⟨rfl, rfl, rfl⟩; exact ⟨[], K * fuel + (K - 1), ⟨rfl, rfl, rfl⟩, by omega⟩
        | consBit b e =>
          simp only [evalTerm, mapQueryTerm] at hev ⊢
          cases h1 : evalTerm A fuel env e with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨v1, tr1, f1⟩; rw [h1] at hev; dsimp only at hev
            simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
            have hf1 := evalTerm_rem_le h1
            obtain ⟨tr1', r1', h1', hr1'⟩ := (ih fuel (by omega)).1 env e v1 tr1 f1 h1
            have h1m := (evalTerm_and_iter_fuel_mono A' (K * fuel)).1 (K - 1) _ _ _ _ _ h1'
            have h1m_le := evalTerm_rem_le h1m
            rw [h1m]; dsimp only; rw [Nat.min_eq_left hf1, Nat.min_eq_left h1m_le]; exact ⟨_, _, rfl, by omega⟩
        | tailWord e =>
          simp only [evalTerm, mapQueryTerm] at hev ⊢
          cases h1 : evalTerm A fuel env e with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨v1, tr1, f1⟩; rw [h1] at hev; dsimp only at hev
            simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
            have hf1 := evalTerm_rem_le h1
            obtain ⟨tr1', r1', h1', hr1'⟩ := (ih fuel (by omega)).1 env e v1 tr1 f1 h1
            have h1m := (evalTerm_and_iter_fuel_mono A' (K * fuel)).1 (K - 1) _ _ _ _ _ h1'
            have h1m_le := evalTerm_rem_le h1m
            rw [h1m]; dsimp only; rw [Nat.min_eq_left hf1, Nat.min_eq_left h1m_le]; exact ⟨_, _, rfl, by omega⟩
        | headWord e =>
          simp only [evalTerm, mapQueryTerm] at hev ⊢
          cases h1 : evalTerm A fuel env e with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨v1, tr1, f1⟩; rw [h1] at hev; dsimp only at hev
            simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
            have hf1 := evalTerm_rem_le h1
            obtain ⟨tr1', r1', h1', hr1'⟩ := (ih fuel (by omega)).1 env e v1 tr1 f1 h1
            have h1m := (evalTerm_and_iter_fuel_mono A' (K * fuel)).1 (K - 1) _ _ _ _ _ h1'
            have h1m_le := evalTerm_rem_le h1m
            rw [h1m]; dsimp only; rw [Nat.min_eq_left hf1, Nat.min_eq_left h1m_le]; exact ⟨_, _, rfl, by omega⟩
        | eqWord e₁ e₂ =>
          simp only [evalTerm, mapQueryTerm] at hev ⊢
          cases h1 : evalTerm A fuel env e₁ with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨v1, tr1, f1⟩; rw [h1] at hev; dsimp only at hev
            have hf1 := evalTerm_rem_le h1; rw [Nat.min_eq_left hf1] at hev
            cases h2 : evalTerm A f1 env e₂ with
            | none => rw [h2] at hev; cases hev
            | some r2 =>
              rcases r2 with ⟨v2, tr2, f2⟩; rw [h2] at hev; dsimp only at hev
              simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
              have hf2 := evalTerm_rem_le h2
              obtain ⟨tr1', r1', h1', hr1'⟩ := (ih fuel (by omega)).1 env e₁ v1 tr1 f1 h1
              obtain ⟨tr2', r2', h2', hr2'⟩ := (ih f1 (by omega)).1 env e₂ v2 tr2 f2 h2
              have h1m := (evalTerm_and_iter_fuel_mono A' (K * fuel)).1 (K - 1) _ _ _ _ _ h1'
              have h1m_le := evalTerm_rem_le h1m
              have h2m := evalTerm_fuel_mono (show K * f1 ≤ r1' + (K - 1) by omega) h2'
              have h2m_le := evalTerm_rem_le h2m
              rw [h1m]; dsimp only; rw [Nat.min_eq_left h1m_le, h2m]; dsimp only
              rw [Nat.min_eq_left hf2, Nat.min_eq_left h2m_le]; exact ⟨_, _, rfl, by omega⟩
        | ite c t e =>
          simp only [evalTerm, mapQueryTerm] at hev ⊢
          cases h1 : evalTerm A fuel env c with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨vc, trc, fc⟩; rw [h1] at hev; dsimp only at hev
            have hfc := evalTerm_rem_le h1; rw [Nat.min_eq_left hfc] at hev
            cases h2 : evalTerm A fc env (if vc.isEmpty then e else t) with
            | none => rw [h2] at hev; cases hev
            | some r2 =>
              rcases r2 with ⟨v2, tr2, f2⟩; rw [h2] at hev; dsimp only at hev
              simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
              have hf2 := evalTerm_rem_le h2
              obtain ⟨tr1', r1', h1', hr1'⟩ := (ih fuel (by omega)).1 env c vc trc fc h1
              obtain ⟨tr2', r2', h2', hr2'⟩ :=
                (ih fc (by omega)).1 env (if vc.isEmpty then e else t) v2 tr2 f2 h2
              have h1m := (evalTerm_and_iter_fuel_mono A' (K * fuel)).1 (K - 1) _ _ _ _ _ h1'
              have h1m_le := evalTerm_rem_le h1m
              have h2m := evalTerm_fuel_mono (show K * fc ≤ r1' + (K - 1) by omega) h2'
              have h2m_le := evalTerm_rem_le h2m
              rw [h1m]; dsimp only; rw [Nat.min_eq_left h1m_le]
              have hbr : (if vc.isEmpty then mapQueryTerm h e else mapQueryTerm h t) =
                  mapQueryTerm h (if vc.isEmpty then e else t) := by split_ifs <;> rfl
              rw [hbr, h2m]; dsimp only
              rw [Nat.min_eq_left hf2, Nat.min_eq_left h2m_le]; exact ⟨_, _, rfl, by omega⟩
        | letIn e₁ e₂ =>
          simp only [evalTerm, mapQueryTerm] at hev ⊢
          cases h1 : evalTerm A fuel env e₁ with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨v1, tr1, f1⟩; rw [h1] at hev; dsimp only at hev
            have hf1 := evalTerm_rem_le h1; rw [Nat.min_eq_left hf1] at hev
            cases h2 : evalTerm A f1 (v1 :: env) e₂ with
            | none => rw [h2] at hev; cases hev
            | some r2 =>
              rcases r2 with ⟨v2, tr2, f2⟩; rw [h2] at hev; dsimp only at hev
              simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
              have hf2 := evalTerm_rem_le h2
              obtain ⟨tr1', r1', h1', hr1'⟩ := (ih fuel (by omega)).1 env e₁ v1 tr1 f1 h1
              obtain ⟨tr2', r2', h2', hr2'⟩ := (ih f1 (by omega)).1 (v1 :: env) e₂ v2 tr2 f2 h2
              have h1m := (evalTerm_and_iter_fuel_mono A' (K * fuel)).1 (K - 1) _ _ _ _ _ h1'
              have h1m_le := evalTerm_rem_le h1m
              have h2m := evalTerm_fuel_mono (show K * f1 ≤ r1' + (K - 1) by omega) h2'
              have h2m_le := evalTerm_rem_le h2m
              rw [h1m]; dsimp only; rw [Nat.min_eq_left h1m_le, h2m]; dsimp only
              rw [Nat.min_eq_left hf2, Nat.min_eq_left h2m_le]; exact ⟨_, _, rfl, by omega⟩
        | query e =>
          simp only [evalTerm, mapQueryTerm] at hev ⊢
          cases h1 : evalTerm A fuel env e with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨q, tr1, f1⟩; rw [h1] at hev; dsimp only at hev
            simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
            have hf1 := evalTerm_rem_le h1
            obtain ⟨tr1', r1', h1', hr1'⟩ := (ih fuel (by omega)).1 env e q tr1 f1 h1
            have h1m := (evalTerm_and_iter_fuel_mono A' (K * fuel)).1 (K - 1) _ _ _ _ _ h1'
            have h1m_le := evalTerm_rem_le h1m
            rw [h1m]; dsimp only; rw [Nat.min_eq_left h1m_le]
            obtain ⟨tr2', r2', hlk, hrlk⟩ := hsim env q (r1' + (K - 1)) (by omega)
            rw [hlk]; dsimp only
            have hlk_le := evalTerm_rem_le hlk
            rw [Nat.min_eq_left hf1, Nat.min_eq_left hlk_le]; exact ⟨_, _, rfl, by omega⟩
        | call2 e₁ e₂ sub =>
          simp only [evalTerm, mapQueryTerm] at hev ⊢
          cases h1 : evalTerm A fuel env e₁ with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨v1, tr1, f1⟩; rw [h1] at hev; dsimp only at hev
            have hf1 := evalTerm_rem_le h1; rw [Nat.min_eq_left hf1] at hev
            cases h2 : evalTerm A f1 env e₂ with
            | none => rw [h2] at hev; cases hev
            | some r2 =>
              rcases r2 with ⟨v2, tr2, f2⟩; rw [h2] at hev; dsimp only at hev
              have hf2 := evalTerm_rem_le h2; rw [Nat.min_eq_left hf2] at hev
              cases h3 : evalTerm A f2 [v1, v2] sub with
              | none => rw [h3] at hev; cases hev
              | some r3 =>
                rcases r3 with ⟨v3, tr3, f3⟩; rw [h3] at hev; dsimp only at hev
                simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                have hf3 := evalTerm_rem_le h3
                obtain ⟨tr1', r1', h1', hr1'⟩ := (ih fuel (by omega)).1 env e₁ v1 tr1 f1 h1
                obtain ⟨tr2', r2', h2', hr2'⟩ := (ih f1 (by omega)).1 env e₂ v2 tr2 f2 h2
                obtain ⟨tr3', r3', h3', hr3'⟩ := (ih f2 (by omega)).1 [v1, v2] sub v3 tr3 f3 h3
                have h1m := (evalTerm_and_iter_fuel_mono A' (K * fuel)).1 (K - 1) _ _ _ _ _ h1'
                have h1m_le := evalTerm_rem_le h1m
                have h2m := evalTerm_fuel_mono (show K * f1 ≤ r1' + (K - 1) by omega) h2'
                have h2m_le := evalTerm_rem_le h2m
                have h3m := evalTerm_fuel_mono
                  (show K * f2 ≤ r2' + (r1' + (K - 1) - K * f1) by omega) h3'
                have h3m_le := evalTerm_rem_le h3m
                rw [h1m]; dsimp only; rw [Nat.min_eq_left h1m_le, h2m]; dsimp only
                rw [Nat.min_eq_left h2m_le, h3m]; dsimp only
                rw [Nat.min_eq_left hf3, Nat.min_eq_left h3m_le]; exact ⟨_, _, rfl, by omega⟩
        | repFalse p e =>
          simp only [evalTerm, mapQueryTerm] at hev ⊢
          cases h1 : evalTerm A fuel env e with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨v1, tr1, f1⟩; rw [h1] at hev; dsimp only at hev
            have hf1 := evalTerm_rem_le h1; rw [Nat.min_eq_left hf1] at hev
            split_ifs at hev with hk
            simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
            obtain ⟨tr1', r1', h1', hr1'⟩ := (ih fuel (by omega)).1 env e v1 tr1 f1 h1
            have h1m := (evalTerm_and_iter_fuel_mono A' (K * fuel)).1 (K - 1) _ _ _ _ _ h1'
            have h1m_le := evalTerm_rem_le h1m
            rw [h1m]; dsimp only; rw [Nat.min_eq_left h1m_le]
            have hk' : p.eval v1.length + 1 ≤ r1' + (K - 1) := by nlinarith
            simp only [hk', ↓reduceIte]
            have hdist : K * (f1 - (p.eval v1.length + 1)) =
                K * f1 - K * (p.eval v1.length + 1) := Nat.mul_sub_left_distrib K f1 _
            have hmul_ge : p.eval v1.length + 1 ≤ K * (p.eval v1.length + 1) :=
              Nat.le_mul_of_pos_left _ (by omega)
            exact ⟨_, _, rfl, by omega⟩
        | iter2 cnt i1 i2 s1 s2 =>
          simp only [evalTerm, mapQueryTerm] at hev ⊢
          cases hc : evalTerm A fuel env cnt with
          | none => rw [hc] at hev; cases hev
          | some rc =>
            rcases rc with ⟨vc, trc, fc⟩; rw [hc] at hev; dsimp only at hev
            have hfc := evalTerm_rem_le hc; rw [Nat.min_eq_left hfc] at hev
            cases hi1 : evalTerm A fc env i1 with
            | none => rw [hi1] at hev; cases hev
            | some r1 =>
              rcases r1 with ⟨v1, tr1, f1⟩; rw [hi1] at hev; dsimp only at hev
              have hf1 := evalTerm_rem_le hi1; rw [Nat.min_eq_left hf1] at hev
              cases hi2 : evalTerm A f1 env i2 with
              | none => rw [hi2] at hev; cases hev
              | some r2 =>
                rcases r2 with ⟨v2, tr2, f2⟩; rw [hi2] at hev; dsimp only at hev
                have hf2 := evalTerm_rem_le hi2; rw [Nat.min_eq_left hf2] at hev
                obtain ⟨trc', rc', hc', hrc'⟩ := (ih fuel (by omega)).1 env cnt vc trc fc hc
                obtain ⟨tr1', r1', h1', hr1'⟩ := (ih fc (by omega)).1 env i1 v1 tr1 f1 hi1
                obtain ⟨tr2', r2', h2', hr2'⟩ := (ih f1 (by omega)).1 env i2 v2 tr2 f2 hi2
                have hcm := (evalTerm_and_iter_fuel_mono A' (K * fuel)).1 (K - 1) _ _ _ _ _ hc'
                have hcm_le := evalTerm_rem_le hcm
                have h1m := evalTerm_fuel_mono (show K * fc ≤ rc' + (K - 1) by omega) h1'
                have h1m_le := evalTerm_rem_le h1m
                have h2m := evalTerm_fuel_mono
                  (show K * f1 ≤ r1' + (rc' + (K - 1) - K * fc) by omega) h2'
                have h2m_le := evalTerm_rem_le h2m
                obtain ⟨trit', rit', hit', hrit'⟩ :=
                  (ih f2 (by omega)).2 env s1 s2 vc v1 v2 (trc ++ tr1 ++ tr2)
                    (trc' ++ tr1' ++ tr2') v tr rem hev
                have hitm := (evalTerm_and_iter_fuel_mono A' (K * f2)).2
                  ((r2' + (r1' + (rc' + (K - 1) - K * fc) - K * f1)) - K * f2) env
                  (mapQueryTerm h s1) (mapQueryTerm h s2) vc v1 v2
                  (trc' ++ tr1' ++ tr2') v trit' rit' hit'
                have hadd : K * f2 +
                    ((r2' + (r1' + (rc' + (K - 1) - K * fc) - K * f1)) - K * f2) =
                    r2' + (r1' + (rc' + (K - 1) - K * fc) - K * f1) := by omega
                rw [hadd] at hitm
                rw [hcm]; dsimp only; rw [Nat.min_eq_left hcm_le, h1m]; dsimp only
                rw [Nat.min_eq_left h1m_le, h2m]; dsimp only; rw [Nat.min_eq_left h2m_le, hitm]
                exact ⟨_, _, rfl, by omega⟩
    · intro env s1 s2 vc a1 a2 tr0 tr0' v tr rem hev
      cases vc with
      | nil =>
        simp only [evalIter2, Option.some.injEq, Prod.mk.injEq] at hev
        rcases hev with ⟨rfl, rfl, rfl⟩
        exact ⟨tr0', K * fuel, by simp [evalIter2], le_refl _⟩
      | cons b vc' =>
        cases fuel with
        | zero => simp [evalIter2] at hev
        | succ fuel =>
          simp only [evalIter2] at hev
          cases h1 : evalTerm A fuel (a1 :: a2 :: (b :: vc') :: env) s1 with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨a1', tr1, f1⟩; rw [h1] at hev; dsimp only at hev
            have hf1 := evalTerm_rem_le h1; rw [Nat.min_eq_left hf1] at hev
            cases h2 : evalTerm A f1 (a1 :: a2 :: (b :: vc') :: env) s2 with
            | none => rw [h2] at hev; cases hev
            | some r2 =>
              rcases r2 with ⟨a2', tr2, f2⟩; rw [h2] at hev; dsimp only at hev
              have hf2 := evalTerm_rem_le h2; rw [Nat.min_eq_left hf2] at hev
              have hstep : K * (fuel + 1) = (K * fuel + (K - 1)) + 1 := by rw [Nat.mul_succ]; omega
              rw [hstep]; simp only [evalIter2]
              obtain ⟨tr1', r1', h1', hr1'⟩ := (ih fuel (by omega)).1 _ s1 a1' tr1 f1 h1
              obtain ⟨tr2', r2', h2', hr2'⟩ := (ih f1 (by omega)).1 _ s2 a2' tr2 f2 h2
              have h1m := (evalTerm_and_iter_fuel_mono A' (K * fuel)).1 (K - 1) _ _ _ _ _ h1'
              have h1m_le := evalTerm_rem_le h1m
              have h2m := evalTerm_fuel_mono (show K * f1 ≤ r1' + (K - 1) by omega) h2'
              have h2m_le := evalTerm_rem_le h2m
              obtain ⟨trit', rit', hit', hrit'⟩ :=
                (ih f2 (by omega)).2 env s1 s2 vc' a1' a2' (tr0 ++ tr1 ++ tr2)
                  (tr0' ++ tr1' ++ tr2') v tr rem hev
              have hitm := (evalTerm_and_iter_fuel_mono A' (K * f2)).2
                ((r2' + (r1' + (K - 1) - K * f1)) - K * f2) env
                (mapQueryTerm h s1) (mapQueryTerm h s2) vc' a1' a2'
                (tr0' ++ tr1' ++ tr2') v trit' rit' hit'
              have hadd : K * f2 + ((r2' + (r1' + (K - 1) - K * f1)) - K * f2) =
                  r2' + (r1' + (K - 1) - K * f1) := by omega
              rw [hadd] at hitm
              rw [h1m]; dsimp only; rw [Nat.min_eq_left h1m_le, h2m]; dsimp only
              rw [Nat.min_eq_left h2m_le, hitm]
              exact ⟨_, _, rfl, by omega⟩

/-- Finite-list membership syntactic term. -/
def listMemTerm : List Word → OracleTerm
  | [] => .constWord []
  | w :: ws => .ite (.eqWord (.var 0) (.constWord w)) (.constWord [true]) (listMemTerm ws)

/-- Operational correctness of `listMemTerm`. -/
theorem evalTerm_listMem (A : Oracle) (x : Word) :
    ∀ (ws : List Word) (fuel : Nat), 5 * ws.length + 1 ≤ fuel →
      ∃ rem, evalTerm A fuel [x] (listMemTerm ws) =
        some (if x ∈ ws then [true] else [], [], rem) := by
  intro ws
  induction ws with
  | nil =>
    intro fuel hf
    obtain ⟨f0, rfl⟩ : ∃ f0, fuel = f0 + 1 := ⟨fuel - 1, by omega⟩
    exact ⟨f0, by simp [listMemTerm, evalTerm]⟩
  | cons w ws ih =>
    intro fuel hf
    have hge5 : 5 ≤ fuel := by simp at hf; omega
    obtain ⟨f0, rfl⟩ : ∃ f0, fuel = f0 + 5 := ⟨fuel - 5, by omega⟩
    simp only [listMemTerm, evalTerm, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
      Option.getD_some, Nat.min_eq_left (show f0 + 2 ≤ f0 + 3 by omega),
      Nat.min_eq_left (show f0 + 1 ≤ f0 + 2 by omega), List.nil_append]
    by_cases hxw : x = w
    · subst hxw
      simp only [beq_self_eq_true, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true,
        Nat.min_eq_left (show f0 + 1 ≤ f0 + 4 by omega), evalTerm, List.mem_cons, true_or]
      exact ⟨min f0 (f0 + 1), rfl⟩
    · have hbeq : (x == w) = false := beq_false_of_ne hxw
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil,
        Nat.min_eq_left (show f0 + 1 ≤ f0 + 4 by omega)]
      obtain ⟨rem, hrem⟩ := ih (f0 + 1) (by simp at hf; omega)
      rw [hrem]
      simp [hxw]

/-- Every finite list language belongs to `P^A` for every oracle `A`. -/
theorem inP_mem_list (A : Oracle) (ws : List Word) : InP A (fun x => x ∈ ws) := by
  refine ⟨⟨listMemTerm ws, ⟨5 * ws.length + 1, 0⟩⟩, fun x => ?_⟩
  obtain ⟨rem, hrem⟩ := evalTerm_listMem A x ws ((PolyBound.mk (5 * ws.length + 1) 0).eval x.length)
    (by simp [PolyBound.eval])
  refine ⟨if x ∈ ws then [true] else [], [], rem, hrem, ?_⟩
  split_ifs <;> simp_all

/-- `RedM A` is reflexive. -/
theorem redM_refl (A : Oracle) (L : Word → Prop) : RedM A L L :=
  ⟨⟨.var 0, ⟨1, 0⟩⟩, fun x => ⟨x, [], 1,
    by simp [DetOracleProg.run, PolyBound.eval, evalTerm], Iff.rfl⟩⟩

/-- `RedT A` is reflexive. -/
theorem redT_refl (A : Oracle) (L : Word → Prop) : RedT A L L := by
  classical
  refine ⟨fun w => decide (L w), fun w => by simp,
    ⟨⟨.query (.consBit true (.var 0)), ⟨3, 0⟩⟩, fun x => ?_⟩⟩
  refine ⟨if decide (L x) then [true] else [], [true :: x], 3, ?_, ?_⟩
  · simp [DetOracleProg.run, PolyBound.eval, evalTerm, oracleJoin]
  · by_cases hx : L x <;> simp [hx]

/-- `InP A` is closed downward under `RedM A`. -/
theorem inP_of_redM {A : Oracle} {L₁ L₂ : Word → Prop}
    (hred : RedM A L₁ L₂) (hP : InP A L₂) : InP A L₁ := by
  rcases hred with ⟨R, hR⟩
  rcases hP with ⟨M, hM⟩
  let lenBound : PolyBound := (R.clock.add ⟨1, 1⟩).add ⟨maxConstLen R.body, 0⟩
  let clk : PolyBound := (R.clock.add (M.clock.comp lenBound)).add ⟨5, 0⟩
  refine ⟨⟨.call2 R.body (.constWord []) M.body, clk⟩, fun x => ?_⟩
  rcases hR x with ⟨v, trR, remR, hrunR, hiffR⟩
  rcases hM v with ⟨vM, trM, remM, hrunM, hiffM⟩
  have hv_len : v.length ≤ lenBound.eval x.length := by
    have hb := (evalTerm_and_iter_bounds A (R.clock.eval x.length)).1 [x] R.body v trR remR hrunR
    have h1 : (R.clock.add ⟨1, 1⟩).eval x.length + (PolyBound.mk (maxConstLen R.body) 0).eval x.length ≤
        lenBound.eval x.length := PolyBound.le_add (R.clock.add ⟨1, 1⟩) ⟨maxConstLen R.body, 0⟩ x.length
    have h2 : R.clock.eval x.length + (PolyBound.mk 1 1).eval x.length ≤
        (R.clock.add ⟨1, 1⟩).eval x.length := PolyBound.le_add R.clock ⟨1, 1⟩ x.length
    have h3 : (PolyBound.mk 1 1).eval x.length = x.length + 2 := by simp [PolyBound.eval]
    have h4 : (PolyBound.mk (maxConstLen R.body) 0).eval x.length = 2 * maxConstLen R.body := by
      simp [PolyBound.eval]; omega
    have hv_b : v.length ≤ max x.length (maxConstLen R.body) + R.clock.eval x.length := by
      have := hb.2.1; simp [maxEnvLen] at this; omega
    omega
  have hMclk_le : M.clock.eval v.length ≤ (M.clock.comp lenBound).eval x.length :=
    le_trans (M.clock.eval_mono hv_len) (PolyBound.le_comp M.clock lenBound x.length)
  have hclk_ge : R.clock.eval x.length + M.clock.eval v.length + 4 ≤ clk.eval x.length := by
    have h1 : (R.clock.add (M.clock.comp lenBound)).eval x.length + (PolyBound.mk 5 0).eval x.length ≤
        clk.eval x.length := PolyBound.le_add (R.clock.add (M.clock.comp lenBound)) ⟨5, 0⟩ x.length
    have h2 : R.clock.eval x.length + (M.clock.comp lenBound).eval x.length ≤
        (R.clock.add (M.clock.comp lenBound)).eval x.length := PolyBound.le_add R.clock (M.clock.comp lenBound) x.length
    have h3 : (PolyBound.mk 5 0).eval x.length = 10 := by simp [PolyBound.eval]
    omega
  set F := clk.eval x.length
  obtain ⟨F0, hF0⟩ : ∃ F0, F = F0 + 1 := ⟨F - 1, by omega⟩
  have hR' := evalTerm_fuel_mono (show R.clock.eval x.length ≤ F0 by omega) hrunR
  have hremR := evalTerm_rem_le hrunR
  set f1 := remR + (F0 - R.clock.eval x.length)
  obtain ⟨f1a, hf1a⟩ : ∃ f1a, f1 = f1a + 1 := ⟨f1 - 1, by omega⟩
  have hM' := evalTerm_fuel_mono (show M.clock.eval v.length ≤ f1a by omega) hrunM
  have hget : ∀ i : Nat, ([v] : List Word).getD i [] = ([v, []] : List Word).getD i [] := by
    intro i; cases i with | zero => rfl | succ j => cases j <;> rfl
  have hM_pad : evalTerm A f1a [v, []] M.body =
      some (vM, trM, remM + (f1a - M.clock.eval v.length)) := by
    rw [← (evalTerm_env_ext A f1a).1 [v] [v, []] M.body hget]; exact hM'
  have hremM := evalTerm_rem_le hrunM
  refine ⟨vM, trR ++ [] ++ trM, min (remM + (f1a - M.clock.eval v.length)) f1a, ?_, hiffR.trans hiffM⟩
  unfold DetOracleProg.run
  show evalTerm A F [x] (.call2 R.body (.constWord []) M.body) = _
  rw [hF0]
  simp only [evalTerm, hR', Nat.min_eq_left (show f1 ≤ F0 by omega)]
  rw [hf1a]
  simp only [evalTerm, Nat.min_eq_left (show f1a ≤ f1a + 1 by omega), hM_pad]

/-- Lift an `OracleTerm` so every query `q` routes to `false :: q` inside `oracleJoin A B`. -/
def liftLeftTerm : OracleTerm → OracleTerm :=
  mapQueryTerm (.query (.consBit false (.var 0)))

/-- Every polynomial-time many-one reduction implies Turing reduction (`RedM A → RedT A`). -/
theorem redM_imp_redT {A : Oracle} {L₁ L₂ : Word → Prop} (h : RedM A L₁ L₂) : RedT A L₁ L₂ := by
  classical
  rcases h with ⟨R, hR⟩
  let B : Oracle := fun w => decide (L₂ w)
  have hsim : ∀ (env : List Word) (q : Word) (f : Nat), 3 ≤ f →
      ∃ tr rem, evalTerm (oracleJoin A B) f (q :: env) (.query (.consBit false (.var 0))) =
        some (if A q then [true] else [], tr, rem) ∧ f - 3 ≤ rem := by
    intro env q f hf
    obtain ⟨f0, rfl⟩ : ∃ f0, f = f0 + 3 := ⟨f - 3, by omega⟩
    exact ⟨[false :: q], f0, by simp [evalTerm, oracleJoin]; rfl, by omega⟩
  refine ⟨B, fun w => by simp [B],
    ⟨⟨.query (.consBit true (liftLeftTerm R.body)), (R.clock.scale 4).add ⟨4, 0⟩⟩, fun x => ?_⟩⟩
  rcases hR x with ⟨v, tr, rem, hrun, hiff⟩
  obtain ⟨tr', rem', hlift, _⟩ :=
    (evalTerm_mapQuery A (oracleJoin A B) (.query (.consBit false (.var 0))) 4 (by omega) hsim
      (R.clock.eval x.length)).1 [x] R.body v tr rem hrun
  have hle : 4 * R.clock.eval x.length + 2 ≤ ((R.clock.scale 4).add ⟨4, 0⟩).eval x.length := by
    have h1 := PolyBound.le_add (R.clock.scale 4) ⟨4, 0⟩ x.length
    rw [PolyBound.eval_scale] at h1
    have h2 : (PolyBound.mk 4 0).eval x.length = 8 := by simp [PolyBound.eval]
    omega
  set F := ((R.clock.scale 4).add ⟨4, 0⟩).eval x.length
  obtain ⟨F0, hF0⟩ : ∃ F0, F = F0 + 2 := ⟨F - 2, by omega⟩
  have hlift' := evalTerm_fuel_mono (show 4 * R.clock.eval x.length ≤ F0 by omega) hlift
  have hrem'_le := evalTerm_rem_le hlift'
  refine ⟨if B v then [true] else [], tr' ++ [true :: v],
    min (rem' + (F0 - 4 * R.clock.eval x.length)) F0, ?_, ?_⟩
  · unfold DetOracleProg.run liftLeftTerm
    show evalTerm (oracleJoin A B) F [x] (.query (.consBit true (mapQueryTerm _ R.body))) = _
    rw [hF0]
    simp only [evalTerm, hlift', Nat.min_eq_left hrem'_le, oracleJoin,
      Nat.min_eq_left (show rem' + (F0 - 4 * R.clock.eval x.length) ≤ F0 + 1 by omega)]
    rfl
  · rw [hiff]; by_cases hv : L₂ v <;> simp [B, hv]

/-- Finite lookup-table query handler overriding oracle answers on `pts`. -/
def patchLookup (pts : List (Word × Bool)) : OracleTerm :=
  pts.foldr (fun kv acc =>
    .ite (.eqWord (.var 0) (.constWord kv.1))
      (if kv.2 then .constWord [true] else .constWord [])
      acc)
    (.query (.var 0))

/-- Rewrite every oracle query in `t` through `patchLookup pts`. -/
def patchTerm (pts : List (Word × Bool)) : OracleTerm → OracleTerm :=
  mapQueryTerm (patchLookup pts)

/-- Operational evaluation of `patchLookup pts` on `(q :: env)`. -/
theorem evalTerm_patchLookup (A A' : Oracle) (env : List Word) (q : Word) :
    ∀ (pts : List (Word × Bool)) (fuel : Nat),
      (match pts.find? (fun kv => kv.1 == q) with | some kv => kv.2 | none => A' q) = A q →
      5 * pts.length + 2 ≤ fuel →
      ∃ tr rem, evalTerm A' fuel (q :: env) (patchLookup pts) =
        some (if A q then [true] else [], tr, rem) ∧
        fuel - (5 * pts.length + 2) ≤ rem := by
  intro pts
  induction pts with
  | nil =>
    intro fuel hagr hf
    obtain ⟨f0, rfl⟩ : ∃ f0, fuel = f0 + 2 := ⟨fuel - 2, by omega⟩
    simp only [List.find?_nil] at hagr
    exact ⟨[q], f0, by simp [patchLookup, evalTerm, hagr], by omega⟩
  | cons kv rest ih =>
    intro fuel hagr hf
    have hge5 : 5 ≤ fuel := by simp at hf; omega
    obtain ⟨f0, rfl⟩ : ∃ f0, fuel = f0 + 5 := ⟨fuel - 5, by omega⟩
    simp only [patchLookup, List.foldr_cons, evalTerm, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, Option.getD_some, List.nil_append,
      Nat.min_eq_left (show f0 + 2 ≤ f0 + 3 by omega),
      Nat.min_eq_left (show f0 + 1 ≤ f0 + 2 by omega),
      Nat.min_eq_left (show f0 + 1 ≤ f0 + 4 by omega)]
    by_cases hqk : q = kv.1
    · subst hqk
      simp [List.find?] at hagr
      simp only [beq_self_eq_true, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true]
      rw [← hagr]
      cases kv.2 <;>
        exact ⟨[], min f0 (f0 + 1), by simp [evalTerm], by simp at hf ⊢; omega⟩
    · have hbeq1 : (q == kv.1) = false := beq_false_of_ne hqk
      have hbeq2 : (kv.1 == q) = false := beq_false_of_ne (Ne.symm hqk)
      simp [List.find?, hbeq2] at hagr
      simp only [hbeq1, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil]
      obtain ⟨tr, rem, hrec, hrem⟩ := ih (f0 + 1) hagr (by simp at hf; omega)
      change ∃ tr rem, (match evalTerm A' (f0 + 1) (q :: env) (patchLookup rest) with
        | none => none | some (v, tr, f') => some (v, tr, min f' (f0 + 1))) =
        some (if A q = true then [true] else [], tr, rem) ∧ _
      rw [hrec]
      have hrem_le := evalTerm_rem_le hrec
      exact ⟨tr, min rem (f0 + 1), rfl, by simp at hf ⊢; omega⟩

/-- Extract a finite patch table `pts` from `FinitePerturb A A'`. -/
theorem exists_patch_list_of_finitePerturb {A A' : Oracle} (h : FinitePerturb A A') :
    ∃ pts : List (Word × Bool), ∀ q : Word,
      (match pts.find? (fun kv => kv.1 == q) with | some kv => kv.2 | none => A' q) = A q := by
  rcases h with ⟨S, hS⟩
  refine ⟨S.toList.map (fun w => (w, A w)), fun q => ?_⟩
  by_cases hq : q ∈ S
  · have hsome : ((S.toList.map (fun w => (w, A w))).find? (fun kv => kv.1 == q)).isSome :=
      List.find?_isSome.mpr ⟨(q, A q), List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hq, rfl⟩,
        by simp⟩
    rcases Option.isSome_iff_exists.mp hsome with ⟨kv, hkv⟩
    rw [hkv]
    have hmem := List.mem_of_find?_eq_some hkv
    rcases List.mem_map.mp hmem with ⟨w, _, rfl⟩
    have hwq : w = q := of_decide_eq_true (by simpa using List.find?_some hkv)
    simp [hwq]
  · have hnone : (S.toList.map (fun w => (w, A w))).find? (fun kv => kv.1 == q) = none := by
      rw [List.find?_eq_none]
      intro kv hkv
      rcases List.mem_map.mp hkv with ⟨w, hw, rfl⟩
      have hwS : w ∈ S := Finset.mem_toList.mp hw
      have hne : w ≠ q := fun heq => hq (heq ▸ hwS)
      simp [hne]
    rw [hnone]
    exact (hS q hq).symm

/-- `InP` is preserved under finite oracle perturbations. -/
theorem inP_of_finitePerturb {A A' : Oracle} (h : FinitePerturb A A') {L : Word → Prop}
    (hP : InP A L) : InP A' L := by
  obtain ⟨pts, hpts⟩ := exists_patch_list_of_finitePerturb h
  rcases hP with ⟨M, hM⟩
  let K := 5 * pts.length + 3
  refine ⟨⟨patchTerm pts M.body, M.clock.scale K⟩, fun x => ?_⟩
  rcases hM x with ⟨v, tr, rem, hrun, hiff⟩
  obtain ⟨tr', rem', hp, _⟩ :=
    (evalTerm_mapQuery A A' (patchLookup pts) K (by omega)
      (fun env q f hf => evalTerm_patchLookup A A' env q pts f (hpts q) (by omega))
      (M.clock.eval x.length)).1 [x] M.body v tr rem hrun
  exact ⟨v, tr', rem', by simpa [DetOracleProg.run, patchTerm, PolyBound.eval_scale] using hp, hiff⟩

/-- `InP A L ↔ InP A' L` whenever `FinitePerturb A A'`. -/
theorem inP_iff_of_finitePerturb {A A' : Oracle} (h : FinitePerturb A A') (L : Word → Prop) :
    InP A L ↔ InP A' L :=
  ⟨inP_of_finitePerturb h, inP_of_finitePerturb (finitePerturb_symm h)⟩

/-- `InNP` is preserved under finite oracle perturbations. -/
theorem inNP_of_finitePerturb {A A' : Oracle} (h : FinitePerturb A A') {L : Word → Prop}
    (hNP : InNP A L) : InNP A' L := by
  obtain ⟨pts, hpts⟩ := exists_patch_list_of_finitePerturb h
  rcases hNP with ⟨M, htot, hdec⟩
  let K := 5 * pts.length + 3
  have hsim := fun env q f (hf : K - 1 ≤ f) =>
    evalTerm_patchLookup A A' env q pts f (hpts q) (by omega)
  refine ⟨⟨patchTerm pts M.body, M.clock.scale K, M.witBound⟩, ?_, ?_⟩
  · intro x w hw
    rcases htot x w hw with ⟨v, tr, rem, hrun⟩
    obtain ⟨tr', rem', hp, _⟩ :=
      (evalTerm_mapQuery A A' (patchLookup pts) K (by omega) hsim (M.clock.eval x.length)).1
        [x, w] M.body v tr rem hrun
    exact ⟨v, tr', rem', by simpa [patchTerm, PolyBound.eval_scale] using hp⟩
  · intro x
    rw [hdec x]
    unfold NPOracleProg.accepts NPOracleProg.verify
    apply exists_congr; intro w; apply and_congr_right; intro hw
    rcases htot x w hw with ⟨v, tr, rem, hrun⟩
    obtain ⟨tr', rem', hp, _⟩ :=
      (evalTerm_mapQuery A A' (patchLookup pts) K (by omega) hsim (M.clock.eval x.length)).1
        [x, w] M.body v tr rem hrun
    have hp' : evalTerm A' ((M.clock.scale K).eval x.length) [x, w] (patchTerm pts M.body) =
        some (v, tr', rem') := by simpa [patchTerm, PolyBound.eval_scale] using hp
    rw [hrun, hp']

/-- `InNP A L ↔ InNP A' L` whenever `FinitePerturb A A'`. -/
theorem inNP_iff_of_finitePerturb {A A' : Oracle} (h : FinitePerturb A A') (L : Word → Prop) :
    InNP A L ↔ InNP A' L :=
  ⟨inNP_of_finitePerturb h, inNP_of_finitePerturb (finitePerturb_symm h)⟩

/-- `InCoNP A L ↔ InCoNP A' L` whenever `FinitePerturb A A'`. -/
theorem inCoNP_iff_of_finitePerturb {A A' : Oracle} (h : FinitePerturb A A') (L : Word → Prop) :
    InCoNP A L ↔ InCoNP A' L :=
  inNP_iff_of_finitePerturb h (fun x => ¬ L x)

/-- `IsPImmune A L ↔ IsPImmune A' L` whenever `FinitePerturb A A'`. -/
theorem isPImmune_iff_of_finitePerturb {A A' : Oracle} (h : FinitePerturb A A') (L : Word → Prop) :
    IsPImmune A L ↔ IsPImmune A' L := by
  unfold IsPImmune
  constructor
  · rintro ⟨hinf, himm⟩
    exact ⟨hinf, fun L' hP' hsub => himm L' ((inP_iff_of_finitePerturb h L').mpr hP') hsub⟩
  · rintro ⟨hinf, himm⟩
    exact ⟨hinf, fun L' hP hsub => himm L' ((inP_iff_of_finitePerturb h L').mp hP) hsub⟩

/-- `P^A ≠ NP^A` is an acceptable finite-perturbation-invariant relativization. -/
theorem acceptable_P_ne_NP :
    IsAcceptableRelativization (fun A => ¬ (∀ L : Word → Prop, InP A L ↔ InNP A L)) := by
  intro A A' h
  apply not_congr
  apply forall_congr'; intro L
  rw [inP_iff_of_finitePerturb h L, inNP_iff_of_finitePerturb h L]

/-- `NP^A ≠ co-NP^A` is an acceptable finite-perturbation-invariant relativization. -/
theorem acceptable_NP_ne_coNP :
    IsAcceptableRelativization (fun A => ¬ (∀ L : Word → Prop, InNP A L ↔ InCoNP A L)) := by
  intro A A' h
  apply not_congr
  apply forall_congr'; intro L
  rw [inNP_iff_of_finitePerturb h L, inCoNP_iff_of_finitePerturb h L]

/-- Existence of a `P^A`-immune language in `NP^A` is an acceptable relativization. -/
theorem acceptable_has_PImmune_in_NP :
    IsAcceptableRelativization (fun A => ∃ L : Word → Prop, InNP A L ∧ IsPImmune A L) := by
  intro A A' h
  apply exists_congr; intro L
  rw [inNP_iff_of_finitePerturb h L, isPImmune_iff_of_finitePerturb h L]

/-- `P^{A_0} ≠ P^{A_1}` is an acceptable finite-perturbation-invariant relativization. -/
theorem acceptable_P_halves_ne :
    IsAcceptableRelativization
      (fun A => ¬ (∀ L : Word → Prop, InP (leftHalf A) L ↔ InP (rightHalf A) L)) := by
  intro A A' h
  apply not_congr
  apply forall_congr'; intro L
  rw [inP_iff_of_finitePerturb (finitePerturb_leftHalf h) L,
      inP_iff_of_finitePerturb (finitePerturb_rightHalf h) L]

/-- `NP^{A_0} ≠ NP^{A_1}` is an acceptable finite-perturbation-invariant relativization. -/
theorem acceptable_NP_halves_ne :
    IsAcceptableRelativization
      (fun A => ¬ (∀ L : Word → Prop, InNP (leftHalf A) L ↔ InNP (rightHalf A) L)) := by
  intro A A' h
  apply not_congr
  apply forall_congr'; intro L
  rw [inNP_iff_of_finitePerturb (finitePerturb_leftHalf h) L,
      inNP_iff_of_finitePerturb (finitePerturb_rightHalf h) L]

/-! ## Section 2: Computable Collapsing Base Oracle `collapseOracle` -/

/-- Canonical self-delimiting query encoding `(code, pad, x)` for the universal `PSPACE` oracle. -/
def encodeUniv (code pad : Nat) (x : Word) : Word :=
  List.replicate code false ++ (true :: (List.replicate pad false ++ (true :: x)))

/-- Count leading `false` bits and return the suffix following the first `true` bit. -/
def splitFalseTrue : Word → Option (Nat × Word)
  | [] => none
  | true :: rest => some (0, rest)
  | false :: rest =>
      match splitFalseTrue rest with
      | none => none
      | some (k, tl) => some (k + 1, tl)

/-- `splitFalseTrue` inverts `List.replicate k false ++ (true :: rest)`. -/
theorem splitFalseTrue_rep (k : Nat) (rest : Word) :
    splitFalseTrue (List.replicate k false ++ (true :: rest)) = some (k, rest) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, splitFalseTrue, ih]

/-- Inverse decoder for `encodeUniv`. -/
def decodeUniv (q : Word) : Option (Nat × Nat × Word) :=
  match splitFalseTrue q with
  | none => none
  | some (code, rest1) =>
      match splitFalseTrue rest1 with
      | none => none
      | some (pad, x) => some (code, pad, x)

/-- `decodeUniv` is a left inverse of `encodeUniv`. -/
theorem decodeUniv_encodeUniv (code pad : Nat) (x : Word) :
    decodeUniv (encodeUniv code pad x) = some (code, pad, x) := by
  unfold decodeUniv encodeUniv
  rw [splitFalseTrue_rep]; dsimp only; rw [splitFalseTrue_rep]

/-- Length of `encodeUniv code pad x` strictly exceeds `pad`. -/
theorem pad_lt_encodeUniv_length (code pad : Nat) (x : Word) :
    pad < (encodeUniv code pad x).length := by
  simp only [encodeUniv, List.length_append, List.length_cons, List.length_replicate]; omega

/-- Computable universal collapsing base oracle defined by strong recursion on `q.length`.
On a query `q` decoding to `(code, _pad, x)` whose length strictly exceeds the maximum query
length of `M = decodePSPACEProg code` on `x`, returns `M.accepts collapseOracle x`. -/
def collapseOracle (q : Word) : Bool :=
  match decodeUniv q with
  | none => false
  | some (code, _pad, x) =>
      let M := decodePSPACEProg code
      let m := M.altBound.eval x.length
      let clk := M.clock.eval x.length
      if max (max x.length m) (maxConstLen M.body) + clk < q.length then
        let B_lt : Oracle := fun q' =>
          if _h : q'.length < q.length then collapseOracle q' else false
        M.accepts B_lt x
      else
        false
termination_by q.length

/-- Self-consistency of `collapseOracle`: for every `PSPACEOracleProg` `M`, every input `x`,
and every padding length `pad` above `M`'s query-length bound on `x`, `collapseOracle` answers
the universal query `encodeUniv (encodePSPACEProg M) pad x` with `M.accepts collapseOracle x`. -/
theorem collapseOracle_encodeUniv (M : PSPACEOracleProg) (pad : Nat) (x : Word)
    (hpad : max (max x.length (M.altBound.eval x.length)) (maxConstLen M.body) +
      M.clock.eval x.length ≤ pad) :
    collapseOracle (encodeUniv (encodePSPACEProg M) pad x) = M.accepts collapseOracle x := by
  let q := encodeUniv (encodePSPACEProg M) pad x
  have hlt : max (max x.length (M.altBound.eval x.length)) (maxConstLen M.body) +
      M.clock.eval x.length < q.length :=
    lt_of_le_of_lt hpad (pad_lt_encodeUniv_length (encodePSPACEProg M) pad x)
  rw [collapseOracle]
  simp only [decodeUniv_encodeUniv, decodePSPACEProg_encodePSPACEProg]
  change (if max (max x.length (M.altBound.eval x.length)) (maxConstLen M.body) +
      M.clock.eval x.length < q.length then _ else false) = M.accepts collapseOracle x
  simp only [hlt, ↓reduceIte]
  let B_lt : Oracle := fun q' => if h : q'.length < q.length then collapseOracle q' else false
  have heq_leaf : ∀ w : Word, w.length ≤ M.altBound.eval x.length →
      evalTerm B_lt (M.clock.eval x.length) [x, w] M.body =
        evalTerm collapseOracle (M.clock.eval x.length) [x, w] M.body := by
    intro w hw
    apply evalTerm_oracle_agree_le_len
    intro q' hq'
    have hq'_lt : q'.length < q.length := by
      have hmax : maxEnvLen [x, w] ≤ max x.length (M.altBound.eval x.length) := by
        simp only [maxEnvLen]; omega
      omega
    simp [B_lt, hq'_lt]
  unfold PSPACEOracleProg.accepts
  cases M.mode with
  | existLe =>
    apply list_any_congr; intro w hw
    have hwl : w.length ≤ M.altBound.eval x.length := (mem_allWordsLe_iff _ _).mp hw
    rw [heq_leaf w hwl]
  | forallLe =>
    apply list_all_congr; intro w hw
    have hwl : w.length ≤ M.altBound.eval x.length := (mem_allWordsLe_iff _ _).mp hw
    rw [heq_leaf w hwl]
  | alternating =>
    apply evalAltBits_congr
    intro w hw
    rw [heq_leaf w (by simp at hw; omega)]

/-- Syntactic helper prepending `|cnt|` `false` bits onto `base`. -/
def prependFalseTerm (cnt base : OracleTerm) : OracleTerm :=
  .iter2 cnt base (.constWord []) (.consBit false (.var 0)) (.constWord [])

/-- Operational correctness of `prependFalseTerm` loop. -/
theorem evalIter2_prependFalse (A : Oracle) (env : List Word) :
    ∀ (cnt acc : Word) (tr0 : List Word) (fuel : Nat),
      5 * cnt.length ≤ fuel →
      ∃ rem, evalIter2 A fuel env (.consBit false (.var 0)) (.constWord []) cnt acc [] tr0 =
        some (List.replicate cnt.length false ++ acc, tr0, rem) ∧
        fuel - 5 * cnt.length ≤ rem := by
  intro cnt
  induction cnt with
  | nil =>
    intro acc tr0 fuel _
    exact ⟨fuel, by simp [evalIter2], by omega⟩
  | cons b cs ih =>
    intro acc tr0 fuel hf
    obtain ⟨f0, rfl⟩ : ∃ f0, fuel = f0 + 5 := ⟨fuel - 5, by simp at hf; omega⟩
    simp only [evalIter2, evalTerm, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
      Option.getD_some, List.append_nil,
      Nat.min_eq_left (show f0 + 2 ≤ f0 + 3 by omega),
      Nat.min_eq_left (show f0 + 2 ≤ f0 + 4 by omega),
      Nat.min_eq_left (show f0 + 1 ≤ f0 + 2 by omega)]
    obtain ⟨rem, hrec, hrem⟩ := ih (false :: acc) tr0 (f0 + 1) (by simp at hf; omega)
    refine ⟨rem, ?_, by simp at hf ⊢; omega⟩
    have hrep : List.replicate (b :: cs).length false ++ acc =
        List.replicate cs.length false ++ (false :: acc) := by
      simp only [List.length_cons]
      rw [List.replicate_succ', List.append_assoc]
      rfl
    rw [hrep]
    exact hrec

/-- Every `PSPACE^{collapseOracle}` language is decidable in `P^{collapseOracle}` via a single
universal query to `collapseOracle`. -/
theorem collapseOracle_PSPACE_in_P {L : Word → Prop} (h : InPSPACE collapseOracle L) :
    InP collapseOracle L := by
  rcases h with ⟨M, _htot, hdec⟩
  let code := encodePSPACEProg M
  let ppad : PolyBound :=
    ((M.altBound.add M.clock).add ⟨1, 1⟩).add ⟨maxConstLen M.body + 1, 0⟩
  have hpad_ge : ∀ n : Nat,
      max (max n (M.altBound.eval n)) (maxConstLen M.body) + M.clock.eval n ≤ ppad.eval n := by
    intro n
    have h1 : ((M.altBound.add M.clock).add ⟨1, 1⟩).eval n +
        (PolyBound.mk (maxConstLen M.body + 1) 0).eval n ≤ ppad.eval n :=
      PolyBound.le_add ((M.altBound.add M.clock).add ⟨1, 1⟩) ⟨maxConstLen M.body + 1, 0⟩ n
    have h2 : (M.altBound.add M.clock).eval n + (PolyBound.mk 1 1).eval n ≤
        ((M.altBound.add M.clock).add ⟨1, 1⟩).eval n :=
      PolyBound.le_add (M.altBound.add M.clock) ⟨1, 1⟩ n
    have h3 : M.altBound.eval n + M.clock.eval n ≤ (M.altBound.add M.clock).eval n :=
      PolyBound.le_add M.altBound M.clock n
    have h4 : (PolyBound.mk 1 1).eval n = n + 2 := by simp [PolyBound.eval]
    have h5 : (PolyBound.mk (maxConstLen M.body + 1) 0).eval n = 2 * (maxConstLen M.body + 1) := by
      simp [PolyBound.eval]; omega
    omega
  let inner : OracleTerm := prependFalseTerm (.repFalse ppad (.var 0)) (.consBit true (.var 0))
  let qExpr : OracleTerm := prependFalseTerm (.constWord (List.replicate code false))
    (.consBit true inner)
  let clk : PolyBound := (ppad.scale 8).add ⟨8 * code + 30, 0⟩
  refine ⟨⟨.query qExpr, clk⟩, fun x => ?_⟩
  have hclk_ge : 8 * ppad.eval x.length + 8 * code + 30 ≤ clk.eval x.length := by
    have h1 : (ppad.scale 8).eval x.length + (PolyBound.mk (8 * code + 30) 0).eval x.length ≤
        clk.eval x.length := PolyBound.le_add (ppad.scale 8) ⟨8 * code + 30, 0⟩ x.length
    rw [PolyBound.eval_scale] at h1
    have h2 : (PolyBound.mk (8 * code + 30) 0).eval x.length = 2 * (8 * code + 30) := by
      simp [PolyBound.eval]; omega
    omega
  set F := clk.eval x.length
  obtain ⟨F0, hF0⟩ : ∃ F0, F = F0 + 4 := ⟨F - 4, by omega⟩
  have hinner : ∃ rem1, evalTerm collapseOracle F0 [x] inner =
      some (List.replicate (ppad.eval x.length) false ++ (true :: x), [], rem1) ∧
      F0 - (6 * ppad.eval x.length + 10) ≤ rem1 := by
    obtain ⟨G, hG⟩ : ∃ G, F0 = G + 7 := ⟨F0 - 7, by omega⟩
    rw [hG]
    have hrep_ok : ppad.eval x.length + 1 ≤ G + 4 := by omega
    simp only [inner, prependFalseTerm, evalTerm, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, Option.getD_some,
      Nat.min_eq_left (show G + 4 ≤ G + 5 by omega),
      hrep_ok, ↓reduceIte, List.nil_append]
    set r1 := G + 4 - (ppad.eval x.length + 1)
    have hr1_le : r1 ≤ G + 6 := by omega
    rw [Nat.min_eq_left hr1_le]
    obtain ⟨r1a, hr1a⟩ : ∃ r1a, r1 = r1a + 3 := ⟨r1 - 3, by omega⟩
    rw [hr1a]
    simp only [evalTerm, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
      Nat.min_eq_left (show r1a + 1 ≤ r1a + 2 by omega),
      Nat.min_eq_left (show r1a + 1 ≤ r1a + 3 by omega),
      Nat.min_eq_left (show r1a ≤ r1a + 1 by omega), List.nil_append]
    obtain ⟨rem1, hrec1, hrem1⟩ :=
      evalIter2_prependFalse collapseOracle [x] (List.replicate (ppad.eval x.length) false)
        (true :: x) [] r1a (by simp; omega)
    refine ⟨rem1, ?_, by simp at hrem1; omega⟩
    simpa [List.length_replicate] using hrec1
  obtain ⟨rem1, hinner_eq, hrem1⟩ := hinner
  have hrem1_le := evalTerm_rem_le hinner_eq
  have hqeval : ∃ rem2, evalTerm collapseOracle (F0 + 3) [x] qExpr =
      some (encodeUniv code (ppad.eval x.length) x, [], rem2) := by
    have hmin1 : min rem1 F0 = rem1 := Nat.min_eq_left hrem1_le
    have hmin2 : min rem1 (F0 + 1) = rem1 := by omega
    simp only [qExpr, prependFalseTerm, evalTerm,
      Nat.min_eq_left (show F0 + 1 ≤ F0 + 2 by omega), hinner_eq, hmin1, hmin2, List.nil_append]
    obtain ⟨r2, hr2⟩ : ∃ r2, rem1 = r2 + 1 := ⟨rem1 - 1, by omega⟩
    rw [hr2]
    simp only [evalTerm, Nat.min_eq_left (show r2 ≤ r2 + 1 by omega)]
    obtain ⟨rem2, hrec2, _⟩ :=
      evalIter2_prependFalse collapseOracle [x] (List.replicate code false)
        (true :: (List.replicate (ppad.eval x.length) false ++ (true :: x))) [] r2
        (by simp; omega)
    refine ⟨rem2, ?_⟩
    simpa [encodeUniv, List.length_replicate] using hrec2
  obtain ⟨rem2, hqeval_eq⟩ := hqeval
  have hrem2_le := evalTerm_rem_le hqeval_eq
  refine ⟨if collapseOracle (encodeUniv code (ppad.eval x.length) x) then [true] else [],
    [encodeUniv code (ppad.eval x.length) x], min rem2 (F0 + 3), ?_, ?_⟩
  · unfold DetOracleProg.run
    show evalTerm collapseOracle F [x] (.query qExpr) = _
    rw [hF0]
    simp only [evalTerm, hqeval_eq, List.nil_append]
  · rw [collapseOracle_encodeUniv M (ppad.eval x.length) x (hpad_ge x.length), hdec x]
    cases M.accepts collapseOracle x <;> simp

/-- At `collapseOracle`, `P^B = NP^B`. -/
theorem collapseOracle_P_eq_NP :
    ∀ L : Word → Prop, InP collapseOracle L ↔ InNP collapseOracle L := fun _ =>
  ⟨inP_imp_inNP, fun h => collapseOracle_PSPACE_in_P (inNP_imp_inPSPACE h)⟩

/-- At `collapseOracle`, `NP^B = co-NP^B`. -/
theorem collapseOracle_NP_eq_coNP :
    ∀ L : Word → Prop, InNP collapseOracle L ↔ InCoNP collapseOracle L := fun L =>
  ⟨fun h => inP_imp_inCoNP ((collapseOracle_P_eq_NP L).mpr h),
   fun h => inP_imp_inNP (collapseOracle_PSPACE_in_P (inCoNP_imp_inPSPACE h))⟩

/-- At `collapseOracle`, `P^B = PSPACE^B`. -/
theorem collapseOracle_P_eq_PSPACE :
    ∀ L : Word → Prop, InP collapseOracle L ↔ InPSPACE collapseOracle L := fun _ =>
  ⟨fun h => inNP_imp_inPSPACE (inP_imp_inNP h), collapseOracle_PSPACE_in_P⟩

/-- At `collapseOracle`, `NP^B` contains zero `P^B`-immune languages. -/
theorem collapseOracle_no_PImmune_in_NP :
    ¬ ∃ L : Word → Prop, InNP collapseOracle L ∧ IsPImmune collapseOracle L := by
  rintro ⟨L, hNP, himm⟩
  exact isPImmune_not_inP himm ((collapseOracle_P_eq_NP L).mpr hNP)

/-! ## Section 3: Split-Oracle Independence (`P^{A_0} ⊄ NP^{A_1}`) and `P^{A_1}`-Bi-Immunity -/

/-- Test language reading the left half `A_0` of an oracle `A`: `x ∈ L_left_only A ↔ A (false :: x)`. -/
def L_left_only (A : Oracle) (x : Word) : Prop :=
  leftHalf A x = true

/-- `L_left_only A` belongs to `P^{leftHalf A}` for every oracle `A`. -/
theorem L_left_only_in_P_left (A : Oracle) : InP (leftHalf A) (L_left_only A) := by
  refine ⟨⟨.query (.var 0), ⟨3, 0⟩⟩, fun x => ?_⟩
  refine ⟨if leftHalf A x then [true] else [], [x], 4, ?_, ?_⟩
  · simp [DetOracleProg.run, PolyBound.eval, evalTerm]
  · unfold L_left_only; cases leftHalf A x <;> simp

/-- `L_left_only A` belongs to `NP^{leftHalf A}` for every oracle `A`. -/
theorem L_left_only_in_NP_left (A : Oracle) : InNP (leftHalf A) (L_left_only A) :=
  inP_imp_inNP (L_left_only_in_P_left A)

/-- Helper: override coordinates `I k` (`k : Fin T`) of `f : Fin N → Bool` using `g : Fin T → Bool`. -/
def setAt {N T : Nat} (I : Fin T ↪ Fin N) (f : Fin N → Bool) (g : Fin T → Bool) : Fin N → Bool :=
  fun j =>
    match (List.finRange T).find? (fun k => decide (I k = j)) with
    | some k => g k
    | none => f j

/-- `setAt` assigns `g k` at every image index `I k`. -/
theorem setAt_apply_img {N T : Nat} (I : Fin T ↪ Fin N) (f : Fin N → Bool) (g : Fin T → Bool)
    (k : Fin T) : setAt I f g (I k) = g k := by
  unfold setAt
  have hsome : ((List.finRange T).find? (fun k' => decide (I k' = I k))).isSome :=
    List.find?_isSome.mpr ⟨k, List.mem_finRange k, by simp⟩
  rcases Option.isSome_iff_exists.mp hsome with ⟨k', hk'⟩
  rw [hk']
  have heq : I k' = I k := of_decide_eq_true (by simpa using List.find?_some hk')
  rw [I.injective heq]

/-- `setAt` leaves every coordinate outside `range I` unchanged. -/
theorem setAt_apply_other {N T : Nat} (I : Fin T ↪ Fin N) (f : Fin N → Bool) (g : Fin T → Bool)
    {j : Fin N} (hj : ∀ k : Fin T, I k ≠ j) : setAt I f g j = f j := by
  unfold setAt
  have hnone : (List.finRange T).find? (fun k' => decide (I k' = j)) = none := by
    rw [List.find?_eq_none]
    intro k' _
    simp [hj k']
  rw [hnone]

/-- Exact fiber-counting lemma on `{0,1}^N`: if a target bit vector `pred f : Fin T → Bool`
depends only on coordinates outside `range I`, then the fraction of `f : Fin N → Bool` matching
`∀ k, f (I k) = pred f k` (inside any `range I`-independent event `P`) is at most `2^{-T}` of `P`. -/
theorem card_filter_free_coords {N T : Nat} (I : Fin T ↪ Fin N)
    (P : (Fin N → Bool) → Bool)
    (hP : ∀ f g, (∀ j, (∀ k : Fin T, I k ≠ j) → f j = g j) → P f = P g)
    (pred : (Fin N → Bool) → Fin T → Bool)
    (hpred : ∀ f g, (∀ j, (∀ k : Fin T, I k ≠ j) → f j = g j) → pred f = pred g) :
    (Finset.univ.filter (fun f : Fin N → Bool =>
      P f && decide (∀ k : Fin T, f (I k) = pred f k))).card * 2 ^ T =
      (Finset.univ.filter (fun f : Fin N → Bool => P f)).card := by
  classical
  let Good := Finset.univ.filter (fun f : Fin N → Bool =>
    P f && decide (∀ k : Fin T, f (I k) = pred f k))
  let Base := Finset.univ.filter (fun f : Fin N → Bool => P f)
  let φ : (Fin N → Bool) × (Fin T → Bool) → (Fin N → Bool) :=
    fun fg => setAt I fg.1 fg.2
  have hcard_prod : (Good ×ˢ (Finset.univ : Finset (Fin T → Bool))).card =
      Good.card * 2 ^ T := by
    simp [Finset.card_product, Fintype.card_bool, Fintype.card_fin]
  rw [← hcard_prod]
  apply Finset.card_bij (fun p _ => φ p)
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hpG, _⟩
    have hPf : P p.1 = true := (Bool.and_eq_true _ _ |>.mp (Finset.mem_filter.mp hpG).2).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← hP p.1 (φ p) (fun j hj => (setAt_apply_other I p.1 p.2 hj).symm)]
    exact hPf
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_product.mp hp₁ with ⟨h1G, _⟩
    rcases Finset.mem_product.mp hp₂ with ⟨h2G, _⟩
    have h1m : ∀ k, p₁.1 (I k) = pred p₁.1 k :=
      of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (Finset.mem_filter.mp h1G).2).2
    have h2m : ∀ k, p₂.1 (I k) = pred p₂.1 k :=
      of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (Finset.mem_filter.mp h2G).2).2
    have h2eq : p₁.2 = p₂.2 := by
      funext k
      have hk := congrFun heq (I k)
      simpa [φ, setAt_apply_img] using hk
    have hoff : ∀ j, (∀ k : Fin T, I k ≠ j) → p₁.1 j = p₂.1 j := by
      intro j hj
      have hj' := congrFun heq j
      simpa [φ, setAt_apply_other I _ _ hj] using hj'
    have h1eq : p₁.1 = p₂.1 := by
      funext j
      by_cases hex : ∃ k : Fin T, I k = j
      · rcases hex with ⟨k, rfl⟩
        rw [h1m k, h2m k, hpred p₁.1 p₂.1 hoff]
      · exact hoff j (fun k hk => hex ⟨k, hk⟩)
    exact Prod.ext h1eq h2eq
  · intro g hg
    have hPg : P g = true := (Finset.mem_filter.mp hg).2
    let f₀ : Fin N → Bool := setAt I g (pred g)
    let v₀ : Fin T → Bool := fun k => g (I k)
    refine ⟨(f₀, v₀), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Finset.mem_univ _⟩, ?_⟩
    · have hoff : ∀ j, (∀ k : Fin T, I k ≠ j) → g j = f₀ j :=
        fun j hj => (setAt_apply_other I g (pred g) hj).symm
      rw [Bool.and_eq_true, ← hP g f₀ hoff, hPg]
      refine ⟨rfl, decide_eq_true fun k => ?_⟩
      dsimp only [f₀]; rw [setAt_apply_img, ← congrFun (hpred g f₀ hoff) k]
    · funext j
      by_cases hex : ∃ k : Fin T, I k = j
      · rcases hex with ⟨k, rfl⟩
        simp [φ, v₀, setAt_apply_img]
      · have hj : ∀ k : Fin T, I k ≠ j := fun k hk => hex ⟨k, hk⟩
        simp [φ, f₀, setAt_apply_other I _ _ hj]

/-- Extend a finite prefix `f : Fin N → Bool` by `false` to a full `Oracle`. -/
def extendPrefix {N : Nat} (f : Fin N → Bool) : Oracle :=
  fun w => if h : wordToNat w < N then f ⟨wordToNat w, h⟩ else false

/-- `extendPrefix (oraclePrefix N A)` agrees with `A` on all words with `wordToNat w < N`. -/
theorem extendPrefix_oraclePrefix_agree {N : Nat} (A : Oracle) {w : Word} (hw : wordToNat w < N) :
    extendPrefix (oraclePrefix N A) w = A w := by
  simp [extendPrefix, oraclePrefix, hw, natToWord_wordToNat]

/-- Any `NPOracleProg` `M` running on `rightHalf A` agrees with `L_left_only A` on a set of
oracles of Cantor measure zero. -/
theorem hasMeasureZero_NP_right_decides_left (M : NPOracleProg) :
    HasMeasureZero {A : Oracle | M.decides (rightHalf A) (L_left_only A)} := by
  apply hasMeasureZero_of_prefix_cubes
  intro ε hε
  obtain ⟨T, hT⟩ := exists_half_pow_lt hε
  -- Choose `Lmax` strictly larger than all queries of `M` on `x_k = 1^k` (`k < T`) and `false :: x_k`.
  let qLenMax : Nat := max T (M.witBound.eval T) + maxConstLen M.body + M.clock.eval T + 2
  let N : Nat := 2 ^ (qLenMax + 2)
  let I : Fin T ↪ Fin N :=
    ⟨fun k => ⟨wordToNat (false :: List.replicate k.val true), by
        have hlen : (false :: List.replicate k.val true).length ≤ qLenMax := by
          simp only [List.length_cons, List.length_replicate]; omega
        have hlt := wordToNat_lt_pow_succ_sub_one hlen
        have hpow : 2 ^ (qLenMax + 1) ≤ 2 ^ (qLenMax + 2) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        omega⟩,
     fun k₁ k₂ h => by
       have h1 : wordToNat (false :: List.replicate k₁.val true) =
           wordToNat (false :: List.replicate k₂.val true) := congrArg Fin.val h
       have h2 := wordToNat_injective h1
       have h3 : (List.replicate k₁.val true).length = (List.replicate k₂.val true).length :=
         congrArg List.length (List.cons.inj h2).2
       simp only [List.length_replicate] at h3
       exact Fin.ext h3⟩
  let pred : (Fin N → Bool) → Fin T → Bool := fun f k =>
    (allWordsLe (M.witBound.eval k.val)).any (fun w =>
      M.verify (rightHalf (extendPrefix f)) (List.replicate k.val true) w)
  have hpred_indep : ∀ f g : Fin N → Bool,
      (∀ j, (∀ k : Fin T, I k ≠ j) → f j = g j) → pred f = pred g := by
    intro f g hfg
    funext k
    unfold pred
    apply list_any_congr; intro w hw
    unfold NPOracleProg.verify
    have hagree : evalTerm (rightHalf (extendPrefix f)) (M.clock.eval k.val)
        [List.replicate k.val true, w] M.body =
        evalTerm (rightHalf (extendPrefix g)) (M.clock.eval k.val)
          [List.replicate k.val true, w] M.body := by
      apply evalTerm_oracle_agree_le_len
      intro q hq
      have hwl : w.length ≤ M.witBound.eval k.val := (mem_allWordsLe_iff _ _).mp hw
      have hwb_le : M.witBound.eval k.val ≤ M.witBound.eval T := M.witBound.eval_mono (by omega)
      have hck_le : M.clock.eval k.val ≤ M.clock.eval T := M.clock.eval_mono (by omega)
      have hqlen : (true :: q).length ≤ qLenMax := by
        simp only [List.length_cons, maxEnvLen, List.length_replicate] at hq ⊢
        omega
      have hlt : wordToNat (true :: q) < N := by
        have h1 := wordToNat_lt_pow_succ_sub_one hqlen
        have hpow : 2 ^ (qLenMax + 1) ≤ 2 ^ (qLenMax + 2) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        omega
      simp only [rightHalf, extendPrefix, hlt, ↓reduceDIte]
      apply hfg ⟨wordToNat (true :: q), hlt⟩
      intro k' hk'
      have hwn : wordToNat (false :: List.replicate k'.val true) = wordToNat (true :: q) :=
        congrArg Fin.val hk'
      have hcons := wordToNat_injective hwn
      cases hcons
    simp only [List.length_replicate]
    rw [hagree]
  let B : Finset (Fin N → Bool) :=
    Finset.univ.filter (fun f : Fin N → Bool =>
      true && decide (∀ k : Fin T, f (I k) = pred f k))
  refine ⟨N, B, ?_, ?_⟩
  · intro A hA
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [Bool.true_and, decide_eq_true_eq]
    intro k
    have hdec := hA.2 (List.replicate k.val true)
    have hLHS : oraclePrefix N A (I k) = leftHalf A (List.replicate k.val true) := by
      change A (natToWord (wordToNat (false :: List.replicate k.val true))) =
        A (false :: List.replicate k.val true)
      rw [natToWord_wordToNat]
    rw [hLHS]
    have hRHS : pred (oraclePrefix N A) k = true ↔ M.accepts (rightHalf A) (List.replicate k.val true) := by
      unfold pred NPOracleProg.accepts
      simp only [List.any_eq_true, mem_allWordsLe_iff, List.length_replicate]
      apply exists_congr; intro w; apply and_congr_right; intro hw
      unfold NPOracleProg.verify
      have hagree : evalTerm (rightHalf (extendPrefix (oraclePrefix N A))) (M.clock.eval k.val)
          [List.replicate k.val true, w] M.body =
          evalTerm (rightHalf A) (M.clock.eval k.val) [List.replicate k.val true, w] M.body := by
        apply evalTerm_oracle_agree_le_len
        intro q hq
        have hwb_le : M.witBound.eval k.val ≤ M.witBound.eval T := M.witBound.eval_mono (by omega)
        have hck_le : M.clock.eval k.val ≤ M.clock.eval T := M.clock.eval_mono (by omega)
        have hqlen : (true :: q).length ≤ qLenMax := by
          simp only [List.length_cons, maxEnvLen, List.length_replicate] at hq ⊢
          omega
        have hlt : wordToNat (true :: q) < N := by
          have h1 := wordToNat_lt_pow_succ_sub_one hqlen
          have hpow : 2 ^ (qLenMax + 1) ≤ 2 ^ (qLenMax + 2) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          omega
        exact extendPrefix_oraclePrefix_agree A hlt
      simp only [List.length_replicate]
      rw [hagree]
    cases hb : pred (oraclePrefix N A) k with
    | true => exact hdec.mpr (hRHS.mp hb)
    | false =>
      by_contra hne
      have ht : leftHalf A (List.replicate k.val true) = true := Bool.eq_true_of_not_eq_false hne
      have hacc : M.accepts (rightHalf A) (List.replicate k.val true) := hdec.mp ht
      have htrue := hRHS.mpr hacc
      rw [hb] at htrue; cases htrue
  · have hcard := card_filter_free_coords I (fun _ => true) (fun _ _ _ => rfl) pred hpred_indep
    have hbase : (Finset.univ.filter (fun _ : Fin N → Bool => true)).card = 2 ^ N := by
      simp [Fintype.card_bool, Fintype.card_fin]
    rw [hbase] at hcard
    have hcardQ : (B.card : ℚ) * (2 : ℚ) ^ T = (2 : ℚ) ^ N := by exact_mod_cast hcard
    have hdiv : (B.card : ℚ) / (2 : ℚ) ^ N = (1 / 2 : ℚ) ^ T := by
      have h2N : (2 : ℚ) ^ N ≠ 0 := by positivity
      have h2T : (2 : ℚ) ^ T ≠ 0 := by positivity
      rw [one_div, inv_pow, div_eq_iff h2N]
      calc (B.card : ℚ) = (B.card : ℚ) * (2 : ℚ) ^ T * ((2 : ℚ) ^ T)⁻¹ := by field_simp
        _ = (2 : ℚ) ^ N * ((2 : ℚ) ^ T)⁻¹ := by rw [hcardQ]
        _ = ((2 : ℚ) ^ T)⁻¹ * (2 : ℚ) ^ N := mul_comm _ _
    rw [hdiv]
    exact hT

/-- With Cantor measure `1`, `L_left_only A ∈ P^{A_0}` does not belong to `NP^{A_1}`. -/
theorem hasMeasureOne_P_left_not_in_NP_right :
    HasMeasureOne (fun A => InP (leftHalf A) (L_left_only A) ∧
      ¬ InNP (rightHalf A) (L_left_only A)) := by
  unfold HasMeasureOne
  have hsub : {A : Oracle | ¬ (InP (leftHalf A) (L_left_only A) ∧
      ¬ InNP (rightHalf A) (L_left_only A))} ⊆
      ⋃ M : NPOracleProg, {A : Oracle | M.decides (rightHalf A) (L_left_only A)} := by
    intro A hA
    have hNP : InNP (rightHalf A) (L_left_only A) := by
      by_contra hnot
      exact hA ⟨L_left_only_in_P_left A, hnot⟩
    rcases hNP with ⟨M, hM⟩
    exact Set.mem_iUnion.mpr ⟨M, hM⟩
  exact hasMeasureZero_mono hsub
    (hasMeasureZero_iUnion_equiv npProgEquivNat hasMeasureZero_NP_right_decides_left)

/-- With Cantor measure `1`, `P^{A_0} ≠ P^{A_1}`. -/
theorem hasMeasureOne_P_halves_ne :
    HasMeasureOne (fun A => ¬ (∀ L : Word → Prop, InP (leftHalf A) L ↔ InP (rightHalf A) L)) := by
  refine hasMeasureOne_mono (fun A hA heq => ?_) hasMeasureOne_P_left_not_in_NP_right
  exact hA.2 (inP_imp_inNP ((heq (L_left_only A)).mp hA.1))

/-- With Cantor measure `1`, `NP^{A_0} ≠ NP^{A_1}`. -/
theorem hasMeasureOne_NP_halves_ne :
    HasMeasureOne (fun A => ¬ (∀ L : Word → Prop, InNP (leftHalf A) L ↔ InNP (rightHalf A) L)) := by
  refine hasMeasureOne_mono (fun A hA heq => ?_) hasMeasureOne_P_left_not_in_NP_right
  exact hA.2 ((heq (L_left_only A)).mp (inP_imp_inNP hA.1))

/-- With Cantor measure `1`, both `L_left_only A` and its complement are infinite. -/
theorem hasMeasureOne_L_left_only_infinite_both :
    HasMeasureOne (fun A => IsInfinite (L_left_only A) ∧
      IsInfinite (fun x => ¬ L_left_only A x)) := by
  have hone : ∀ (target : Bool) (N₀ : Nat),
      HasMeasureZero {A : Oracle | ∀ x : Word, N₀ ≤ x.length → leftHalf A x ≠ target} := by
    intro target N₀
    apply hasMeasureZero_of_prefix_cubes
    intro ε hε
    obtain ⟨T, hT⟩ := exists_half_pow_lt hε
    let N : Nat := 2 ^ (N₀ + T + 3)
    let I : Fin T ↪ Fin N :=
      ⟨fun k => ⟨wordToNat (false :: List.replicate (N₀ + k.val) true), by
          have hlen : (false :: List.replicate (N₀ + k.val) true).length ≤ N₀ + T + 1 := by
            have hk := k.isLt; simp only [List.length_cons, List.length_replicate]; omega
          have h1 := wordToNat_lt_pow_succ_sub_one hlen
          have hpow : 2 ^ (N₀ + T + 1 + 1) ≤ N :=
            Nat.pow_le_pow_right (by omega) (by omega)
          omega⟩,
       fun k₁ k₂ h => by
         have h2 := wordToNat_injective (congrArg Fin.val h)
         have h3 := congrArg List.length (List.cons.inj h2).2
         simp only [List.length_replicate] at h3
         exact Fin.ext (by omega)⟩
    let B := Finset.univ.filter (fun f : Fin N → Bool =>
      true && decide (∀ k : Fin T, f (I k) = !target))
    refine ⟨N, B, ?_, ?_⟩
    · intro A hA
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [Bool.true_and, decide_eq_true_eq]
      intro k
      have hne := hA (List.replicate (N₀ + k.val) true) (by simp)
      have hLHS : oraclePrefix N A (I k) = leftHalf A (List.replicate (N₀ + k.val) true) := by
        change A (natToWord (wordToNat (false :: List.replicate (N₀ + k.val) true))) =
          A (false :: List.replicate (N₀ + k.val) true)
        rw [natToWord_wordToNat]
      rw [hLHS]
      cases ht : target <;> cases hl : leftHalf A (List.replicate (N₀ + k.val) true) <;>
        simp_all
    · have hcard := card_filter_free_coords I (fun _ => true) (fun _ _ _ => rfl)
        (fun _ _ => !target) (fun _ _ _ => rfl)
      have hbase : (Finset.univ.filter (fun _ : Fin N → Bool => true)).card = 2 ^ N := by
        simp [Fintype.card_bool, Fintype.card_fin]
      rw [hbase] at hcard
      have hcardQ : (B.card : ℚ) * (2 : ℚ) ^ T = (2 : ℚ) ^ N := by exact_mod_cast hcard
      have hdiv : (B.card : ℚ) / (2 : ℚ) ^ N = (1 / 2 : ℚ) ^ T := by
        have h2N : (2 : ℚ) ^ N ≠ 0 := by positivity
        have h2T : (2 : ℚ) ^ T ≠ 0 := by positivity
        rw [one_div, inv_pow, div_eq_iff h2N]
        calc (B.card : ℚ) = (B.card : ℚ) * (2 : ℚ) ^ T * ((2 : ℚ) ^ T)⁻¹ := by field_simp
          _ = (2 : ℚ) ^ N * ((2 : ℚ) ^ T)⁻¹ := by rw [hcardQ]
          _ = ((2 : ℚ) ^ T)⁻¹ * (2 : ℚ) ^ N := mul_comm _ _
      rw [hdiv]; exact hT
  apply hasMeasureOne_and
  · unfold HasMeasureOne
    have hsub : {A : Oracle | ¬ IsInfinite (L_left_only A)} ⊆
        ⋃ N₀ : Nat, {A : Oracle | ∀ x : Word, N₀ ≤ x.length → leftHalf A x ≠ true} := by
      intro A hA
      unfold IsInfinite L_left_only at hA
      push Not at hA
      rcases hA with ⟨N₀, hN₀⟩
      exact Set.mem_iUnion.mpr ⟨N₀, hN₀⟩
    exact hasMeasureZero_mono hsub (hasMeasureZero_iUnion (hone true))
  · unfold HasMeasureOne
    have hsub : {A : Oracle | ¬ IsInfinite (fun x => ¬ L_left_only A x)} ⊆
        ⋃ N₀ : Nat, {A : Oracle | ∀ x : Word, N₀ ≤ x.length → leftHalf A x ≠ false} := by
      intro A hA
      unfold IsInfinite L_left_only at hA
      push Not at hA
      rcases hA with ⟨N₀, hN₀⟩
      refine Set.mem_iUnion.mpr ⟨N₀, fun x hx hfalse => ?_⟩
      have htrue := hN₀ x hx
      rw [hfalse] at htrue; cases htrue
    exact hasMeasureZero_mono hsub (hasMeasureZero_iUnion (hone false))

/-- For any fixed `DetOracleProg` `M` and target bit `target`, the set of oracles `A` where `M`
(running on `rightHalf A`) accepts an infinite subset of `{x | leftHalf A x = target}` has
Cantor measure zero. -/
theorem hasMeasureZero_Det_right_infinite_subset_left (M : DetOracleProg) (target : Bool) :
    HasMeasureZero {A : Oracle |
      IsInfinite (fun x => M.accepts (rightHalf A) x = true) ∧
      ∀ x : Word, M.accepts (rightHalf A) x = true → leftHalf A x = target} := by
  apply hasMeasureZero_of_le_covers
  intro ε hε
  obtain ⟨T, hT⟩ := exists_half_pow_lt hε
  -- For each `K : Nat`, define the stopping-time event `E K` that the `T`-th accepted word of `M`
  -- (in `wordToNat` order) is `natToWord K`, and all `T` accepted words have `leftHalf A x = target`.
  -- Cut off finite prefixes at `cut K` covering all queries of `M` on `natToWord 0 .. natToWord K`
  -- and all `false :: natToWord j` (`j ≤ K`).
  let maxLen : Nat → Nat := fun K => K + maxConstLen M.body + M.clock.eval K + 2
  let cut : Nat → Nat := fun K => 2 ^ (maxLen K + 2)
  have hword_len_le : ∀ j : Nat, (natToWord j).length ≤ j := by
    intro j
    have h1 := pow_two_sub_one_le_wordToNat (natToWord j)
    rw [wordToNat_natToWord] at h1
    have h2 : (natToWord j).length ≤ 2 ^ (natToWord j).length - 1 := by
      have hlt : (natToWord j).length < 2 ^ (natToWord j).length := Nat.lt_two_pow_self
      omega
    omega
  have hfalse_lt_cut : ∀ {K j : Nat}, j ≤ K → wordToNat (false :: natToWord j) < cut K := by
    intro K j hj
    have hlen : (false :: natToWord j).length ≤ maxLen K := by
      have := hword_len_le j
      simp only [List.length_cons, maxLen]; omega
    have h1 := wordToNat_lt_pow_succ_sub_one hlen
    have hpow : 2 ^ (maxLen K + 1) ≤ cut K := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hquery_lt_cut : ∀ {K j : Nat} {q : Word}, j ≤ K →
      q.length ≤ max (natToWord j).length (maxConstLen M.body) + M.clock.eval (natToWord j).length →
      wordToNat (true :: q) < cut K := by
    intro K j q hj hq
    have hjl := hword_len_le j
    have hck := M.clock.eval_mono (show (natToWord j).length ≤ K by omega)
    have hlen : (true :: q).length ≤ maxLen K := by
      simp only [List.length_cons, maxLen]; omega
    have h1 := wordToNat_lt_pow_succ_sub_one hlen
    have hpow : 2 ^ (maxLen K + 1) ≤ cut K := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  -- Accepted words among `{0, ..., K}` for a finite prefix `f : Fin (cut K) → Bool`.
  let accList : (K : Nat) → (Fin (cut K) → Bool) → List Nat := fun K f =>
    (List.range (K + 1)).filter (fun j =>
      M.accepts (rightHalf (extendPrefix f)) (natToWord j))
  -- Exact stopping event at `K`: `K` is the `(T+1)`-th accepted index (`T + 1` total, `K` accepted).
  let isStop : (K : Nat) → (Fin (cut K) → Bool) → Bool := fun K f =>
    decide ((accList K f).length = T + 1) &&
    M.accepts (rightHalf (extendPrefix f)) (natToWord K)
  let isHit : (K : Nat) → (Fin (cut K) → Bool) → Bool := fun K f =>
    isStop K f &&
    (accList K f).all (fun j =>
      if h : wordToNat (false :: natToWord j) < cut K then
        f ⟨wordToNat (false :: natToWord j), h⟩ == target
      else false)
  -- For each `K`, list of cylinders in `isHit K`.
  let hitCyls : Nat → List Cylinder := fun K =>
    (Finset.univ.filter (fun f : Fin (cut K) → Bool => isHit K f = true)).toList.map
      (prefixCylinder (cut K))
  -- Crucial: for any `K`, `|isHit K| * 2^(T+1) = |isStop K|`!
  have hhit_card : ∀ K : Nat,
      (Finset.univ.filter (fun f : Fin (cut K) → Bool => isHit K f = true)).card * 2 ^ (T + 1) ≤
      (Finset.univ.filter (fun f : Fin (cut K) → Bool => isStop K f = true)).card := by
    intro K
    -- Partition `isStop K` by the exact accepted list `L` of length `T + 1`!
    -- Every `f` in `isStop K` has `accList K f` of length `T + 1` with distinct elements `≤ K`.
    -- Even cleaner: group by `accList K f : List Nat`, then apply `card_filter_free_coords` on
    -- the `T + 1` coordinates `false :: natToWord L[k]`!
    let allLists := (Finset.univ.filter (fun f : Fin (cut K) → Bool => isStop K f = true)).image
      (accList K)
    have hsum_hit :
        (Finset.univ.filter (fun f : Fin (cut K) → Bool => isHit K f = true)).card =
        allLists.sum (fun L =>
          (Finset.univ.filter (fun f : Fin (cut K) → Bool =>
            isHit K f = true ∧ accList K f = L)).card) := by
      rw [← Finset.card_biUnion]
      · congr 1; ext f
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, allLists,
          Finset.mem_image]
        constructor
        · intro h
          have hs : isStop K f = true := (Bool.and_eq_true _ _ |>.mp h).1
          exact ⟨accList K f, ⟨f, hs, rfl⟩, h, rfl⟩
        · rintro ⟨_, _, h, _⟩; exact h
      · intro L₁ _ L₂ _ hne
        exact Finset.disjoint_left.mpr fun f hf1 hf2 =>
          hne ((Finset.mem_filter.mp hf1).2.2.symm.trans (Finset.mem_filter.mp hf2).2.2)
    have hsum_stop :
        (Finset.univ.filter (fun f : Fin (cut K) → Bool => isStop K f = true)).card =
        allLists.sum (fun L =>
          (Finset.univ.filter (fun f : Fin (cut K) → Bool =>
            isStop K f = true ∧ accList K f = L)).card) := by
      rw [← Finset.card_biUnion]
      · congr 1; ext f
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, allLists,
          Finset.mem_image]
        constructor
        · intro hs; exact ⟨accList K f, ⟨f, hs, rfl⟩, hs, rfl⟩
        · rintro ⟨_, _, hs, _⟩; exact hs
      · intro L₁ _ L₂ _ hne
        exact Finset.disjoint_left.mpr fun f hf1 hf2 =>
          hne ((Finset.mem_filter.mp hf1).2.2.symm.trans (Finset.mem_filter.mp hf2).2.2)
    rw [hsum_hit, hsum_stop, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro L hL
    rcases Finset.mem_image.mp hL with ⟨f₀, hf₀_stop, rfl⟩
    have hstop_f0 : isStop K f₀ = true := (Finset.mem_filter.mp hf₀_stop).2
    have hlenL : (accList K f₀).length = T + 1 :=
      of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hstop_f0).1
    have hndL : (accList K f₀).Nodup := List.Nodup.filter _ List.nodup_range
    have hmemL : ∀ j ∈ accList K f₀, j ≤ K := by
      intro j hj
      have hr := List.mem_range.mp (List.mem_filter.mp hj).1
      omega
    let I : Fin (T + 1) ↪ Fin (cut K) :=
      ⟨fun k => ⟨wordToNat (false :: natToWord ((accList K f₀)[k.val]'(by omega))),
          hfalse_lt_cut (hmemL _ (List.getElem_mem (by omega)))⟩,
       fun k₁ k₂ h => by
         have h1 := wordToNat_injective (congrArg Fin.val h)
         have h2 := natToWord_injective (List.cons.inj h1).2
         have hfin : (⟨k₁.val, by omega⟩ : Fin (accList K f₀).length) =
             ⟨k₂.val, by omega⟩ := (List.nodup_iff_injective_getElem.mp hndL) h2
         exact Fin.ext (congrArg (@Fin.val (accList K f₀).length) hfin)⟩
    let P_L : (Fin (cut K) → Bool) → Bool := fun f =>
      isStop K f && decide (accList K f = accList K f₀)
    have hacc_indep : ∀ f g : Fin (cut K) → Bool,
        (∀ j, (∀ k : Fin (T + 1), I k ≠ j) → f j = g j) → accList K f = accList K g := by
      intro f g hfg
      unfold accList
      apply List.filter_congr
      intro j hj
      have hjK : j ≤ K := by have := List.mem_range.mp hj; omega
      unfold DetOracleProg.accepts DetOracleProg.run
      have hagr : evalTerm (rightHalf (extendPrefix f)) (M.clock.eval (natToWord j).length)
          [natToWord j] M.body =
          evalTerm (rightHalf (extendPrefix g)) (M.clock.eval (natToWord j).length)
            [natToWord j] M.body := by
        apply evalTerm_oracle_agree_le_len
        intro q hq
        have hq' : q.length ≤ max (natToWord j).length (maxConstLen M.body) +
            M.clock.eval (natToWord j).length := by
          simp only [maxEnvLen] at hq; omega
        have hlt := hquery_lt_cut hjK hq'
        simp only [rightHalf, extendPrefix, hlt, ↓reduceDIte]
        apply hfg ⟨wordToNat (true :: q), hlt⟩
        intro k hk
        have hcons := wordToNat_injective (congrArg Fin.val hk)
        cases hcons
      rw [hagr]
    have hP_indep : ∀ f g : Fin (cut K) → Bool,
        (∀ j, (∀ k : Fin (T + 1), I k ≠ j) → f j = g j) → P_L f = P_L g := by
      intro f g hfg
      have hac := hacc_indep f g hfg
      have hK_acc : M.accepts (rightHalf (extendPrefix f)) (natToWord K) =
          M.accepts (rightHalf (extendPrefix g)) (natToWord K) := by
        unfold DetOracleProg.accepts DetOracleProg.run
        have hagr : evalTerm (rightHalf (extendPrefix f)) (M.clock.eval (natToWord K).length)
            [natToWord K] M.body =
            evalTerm (rightHalf (extendPrefix g)) (M.clock.eval (natToWord K).length)
              [natToWord K] M.body := by
          apply evalTerm_oracle_agree_le_len
          intro q hq
          have hq' : q.length ≤ max (natToWord K).length (maxConstLen M.body) +
              M.clock.eval (natToWord K).length := by simp only [maxEnvLen] at hq; omega
          have hlt := hquery_lt_cut (le_refl K) hq'
          simp only [rightHalf, extendPrefix, hlt, ↓reduceDIte]
          apply hfg ⟨wordToNat (true :: q), hlt⟩
          intro k hk
          have hcons := wordToNat_injective (congrArg Fin.val hk)
          cases hcons
        rw [hagr]
      simp [P_L, isStop, hac, hK_acc]
    have hcard_L := card_filter_free_coords I P_L hP_indep (fun _ _ => target) (fun _ _ _ => rfl)
    have hsub_hit :
        Finset.univ.filter (fun f : Fin (cut K) → Bool =>
          isHit K f = true ∧ accList K f = accList K f₀) ⊆
        Finset.univ.filter (fun f : Fin (cut K) → Bool =>
          P_L f && decide (∀ k : Fin (T + 1), f (I k) = target)) := by
      intro f hf
      rcases (Finset.mem_filter.mp hf).2 with ⟨hhit, hacc_eq⟩
      rcases Bool.and_eq_true _ _ |>.mp hhit with ⟨hstop, hall⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [Bool.and_eq_true]
      refine ⟨by simp [P_L, hstop, hacc_eq], decide_eq_true fun k => ?_⟩
      have hmem_k : (accList K f₀)[k.val]'(by omega) ∈ accList K f := by
        rw [hacc_eq]; exact List.getElem_mem (by omega)
      have hall_k := List.all_eq_true.mp hall _ hmem_k
      have hk_lt : k.val < (accList K f₀).length := by omega
      have hlt_k := hfalse_lt_cut (hmemL _ (List.getElem_mem hk_lt))
      simp only [hlt_k, ↓reduceDIte] at hall_k
      change f ⟨wordToNat (false :: natToWord ((accList K f₀)[k.val]'hk_lt)), hlt_k⟩ = target
      exact of_decide_eq_true (by simpa using hall_k)
    have hsub_stop :
        Finset.univ.filter (fun f : Fin (cut K) → Bool => P_L f = true) =
        Finset.univ.filter (fun f : Fin (cut K) → Bool =>
          isStop K f = true ∧ accList K f = accList K f₀) := by
      ext f; simp [P_L, Bool.and_eq_true]
    rw [hsub_stop] at hcard_L
    exact le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card hsub_hit)) (le_of_eq hcard_L)
  -- Flatten `hitCyls 0, hitCyls 1, ...` into a single countable sequence `cover : Nat → Cylinder`
  -- using `Nat.unpair` (padding out-of-bounds indices with tiny `zeroPrefixCylinder`? Better:
  -- since `∑_{K < R} weight(isStop K) ≤ 1` by pairwise disjointness of `isStop K`, we just need
  -- `(1/2)^(T+1) + (ε/2) < ε`, wait: `hasMeasureZero_of_le_covers` lets us pick `T` with
  -- `(1/2)^T < ε / 2` and pad the out-of-bounds pair slots with geometric tail `< ε / 2`!).
  -- Actually even cleaner: choose `T` for `ε / 2` directly!
  have hT_half : (1 / 2 : ℚ) ^ (T + 1) < ε / 2 := by
    rw [pow_succ]; linarith [hT]
  obtain ⟨m, hm⟩ := exists_half_pow_lt (show (0 : ℚ) < ε / 2 by linarith)
  let cover : Nat → Cylinder := fun n =>
    let K := (Nat.unpair n).1
    let idx := (Nat.unpair n).2
    if h : idx < (hitCyls K).length then (hitCyls K)[idx]
    else zeroPrefixCylinder (m + n + 1)
  -- Helper: the stopping events `isStop K` are pairwise disjoint in Cantor space!
  have hstop_disj : ∀ K₁ K₂ : Nat, K₁ < K₂ → ∀ A : Oracle,
      ¬ (isStop K₁ (oraclePrefix (cut K₁) A) = true ∧
         isStop K₂ (oraclePrefix (cut K₂) A) = true) := by
    intro K₁ K₂ hlt A ⟨h1, h2⟩
    have hacc_eq : ∀ K : Nat, ∀ j ≤ K,
        M.accepts (rightHalf (extendPrefix (oraclePrefix (cut K) A))) (natToWord j) =
        M.accepts (rightHalf A) (natToWord j) := by
      intro K j hj
      unfold DetOracleProg.accepts DetOracleProg.run
      have hagr : evalTerm (rightHalf (extendPrefix (oraclePrefix (cut K) A)))
          (M.clock.eval (natToWord j).length) [natToWord j] M.body =
          evalTerm (rightHalf A) (M.clock.eval (natToWord j).length) [natToWord j] M.body := by
        apply evalTerm_oracle_agree_le_len
        intro q hq
        have hq' : q.length ≤ max (natToWord j).length (maxConstLen M.body) +
            M.clock.eval (natToWord j).length := by simp only [maxEnvLen] at hq; omega
        exact extendPrefix_oraclePrefix_agree A (hquery_lt_cut hj hq')
      rw [hagr]
    have hL1 : accList K₁ (oraclePrefix (cut K₁) A) =
        (List.range (K₁ + 1)).filter (fun j => M.accepts (rightHalf A) (natToWord j)) :=
      List.filter_congr fun j hj => hacc_eq K₁ j (by have := List.mem_range.mp hj; omega)
    have hL2 : accList K₂ (oraclePrefix (cut K₂) A) =
        (List.range (K₂ + 1)).filter (fun j => M.accepts (rightHalf A) (natToWord j)) :=
      List.filter_congr fun j hj => hacc_eq K₂ j (by have := List.mem_range.mp hj; omega)
    have hlen1 : ((List.range (K₁ + 1)).filter
        (fun j => M.accepts (rightHalf A) (natToWord j))).length = T + 1 := by
      rw [← hL1]; exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h1).1
    have hlen2 : ((List.range (K₂ + 1)).filter
        (fun j => M.accepts (rightHalf A) (natToWord j))).length = T + 1 := by
      rw [← hL2]; exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h2).1
    have hK2_acc : M.accepts (rightHalf A) (natToWord K₂) = true := by
      rw [← hacc_eq K₂ K₂ (le_refl K₂)]
      exact (Bool.and_eq_true _ _ |>.mp h2).2
    -- Split `range (K₂ + 1)` into `range (K₁ + 1)` and the suffix containing `K₂`:
    have hsplit : List.range (K₂ + 1) =
        List.range (K₁ + 1) ++ ((List.range (K₂ - K₁)).map (fun d => K₁ + 1 + d)) := by
      have hEq : K₂ + 1 = (K₁ + 1) + (K₂ - K₁) := by omega
      rw [hEq, List.range_add]
    have hK2_in_suf : K₂ ∈ ((List.range (K₂ - K₁)).map (fun d => K₁ + 1 + d)).filter
        (fun j => M.accepts (rightHalf A) (natToWord j)) := by
      rw [List.mem_filter]
      refine ⟨List.mem_map.mpr ⟨K₂ - K₁ - 1, List.mem_range.mpr (by omega), by omega⟩, hK2_acc⟩
    have hsuf_pos : 0 < (((List.range (K₂ - K₁)).map (fun d => K₁ + 1 + d)).filter
        (fun j => M.accepts (rightHalf A) (natToWord j))).length :=
      List.length_pos_of_mem hK2_in_suf
    rw [hsplit, List.filter_append, List.length_append, hlen1] at hlen2
    omega
  -- Sum of weights of `isStop K` over `K < R` is `≤ 1` (by embedding into `Fin (cut R) → Bool`).
  have hstop_weight_sum : ∀ R : Nat,
      (Finset.range R).sum (fun K =>
        ((Finset.univ.filter (fun f : Fin (cut K) → Bool => isStop K f = true)).card : ℚ) /
          (2 : ℚ) ^ cut K) ≤ 1 := by
    intro R
    have hcut_mono : ∀ {a b : Nat}, a ≤ b → cut a ≤ cut b := by
      intro a b hab
      apply Nat.pow_le_pow_right (by omega)
      have hck := M.clock.eval_mono hab
      simp only [maxLen]; omega
    let M0 := cut R
    let lift : (K : Nat) → K < R → (Fin M0 → Bool) → (Fin (cut K) → Bool) :=
      fun K hKR f i => f ⟨i.val, lt_of_lt_of_le i.isLt (hcut_mono (le_of_lt hKR))⟩
    -- For each `K < R`, the preimage of `isStop K` inside `Fin M0 → Bool` has exact cardinality
    -- `|isStop K| * 2^(M0 - cut K)`.
    have hpre_card : ∀ K (hKR : K < R),
        (Finset.univ.filter (fun f : Fin M0 → Bool => isStop K (lift K hKR f) = true)).card =
        (Finset.univ.filter (fun g : Fin (cut K) → Bool => isStop K g = true)).card *
          2 ^ (M0 - cut K) := by
      intro K hKR
      have hle : cut K ≤ M0 := hcut_mono (le_of_lt hKR)
      let S := Finset.univ.filter (fun g : Fin (cut K) → Bool => isStop K g = true)
      have hprod : (S ×ˢ (Finset.univ : Finset (Fin (M0 - cut K) → Bool))).card =
          S.card * 2 ^ (M0 - cut K) := by
        simp [Finset.card_product, Fintype.card_bool, Fintype.card_fin]
      rw [← hprod]
      apply Finset.card_bij (fun f _ =>
        (lift K hKR f, fun j : Fin (M0 - cut K) => f ⟨cut K + j.val, by omega⟩))
      · intro f hf
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hf).2⟩, Finset.mem_univ _⟩
      · intro f₁ _ f₂ _ heq
        rcases Prod.mk.inj heq with ⟨h1, h2⟩
        funext i
        by_cases hi : i.val < cut K
        · exact congrFun h1 ⟨i.val, hi⟩
        · have hj : i.val - cut K < M0 - cut K := by omega
          have h2' := congrFun h2 ⟨i.val - cut K, hj⟩
          have hidx : cut K + (i.val - cut K) = i.val := by omega
          simpa [hidx] using h2'
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨hpS, _⟩
        let f : Fin M0 → Bool := fun i =>
          if hi : i.val < cut K then p.1 ⟨i.val, hi⟩ else p.2 ⟨i.val - cut K, by omega⟩
        have hlift : lift K hKR f = p.1 := by
          funext i; simp [lift, f, i.isLt]
        refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [hlift]; exact (Finset.mem_filter.mp hpS).2
        · apply Prod.ext hlift
          funext j
          have hnot : ¬ (cut K + j.val < cut K) := by omega
          simp [f, hnot]
    -- The lifted sets for `K < R` are pairwise disjoint in `Fin M0 → Bool`!
    have hdisj_pre : Set.PairwiseDisjoint (Finset.range R : Set Nat)
        (fun K => Finset.univ.filter (fun f : Fin M0 → Bool =>
          if hKR : K < R then isStop K (lift K hKR f) = true else False)) := by
      intro K₁ hK₁ K₂ hK₂ hne
      refine Finset.disjoint_left.mpr fun f hf1 hf2 => ?_
      have h1lt : K₁ < R := Finset.mem_range.mp hK₁
      have h2lt : K₂ < R := Finset.mem_range.mp hK₂
      have hs1 : isStop K₁ (lift K₁ h1lt f) = true := by
        simpa [h1lt] using (Finset.mem_filter.mp hf1).2
      have hs2 : isStop K₂ (lift K₂ h2lt f) = true := by
        simpa [h2lt] using (Finset.mem_filter.mp hf2).2
      let A := extendPrefix f
      have hpref : ∀ K (hKR : K < R), oraclePrefix (cut K) A = lift K hKR f := by
        intro K hKR; funext i
        have hiM : i.val < M0 := lt_of_lt_of_le i.isLt (hcut_mono (le_of_lt hKR))
        simp [oraclePrefix, A, extendPrefix, wordToNat_natToWord, hiM, lift]
      rw [← hpref K₁ h1lt] at hs1
      rw [← hpref K₂ h2lt] at hs2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hstop_disj K₁ K₂ hlt A ⟨hs1, hs2⟩
      · exact hstop_disj K₂ K₁ hgt A ⟨hs2, hs1⟩
    have hcard_tot :
        (Finset.range R).sum (fun K =>
          (Finset.univ.filter (fun f : Fin M0 → Bool =>
            if hKR : K < R then isStop K (lift K hKR f) = true else False)).card) ≤ 2 ^ M0 := by
      rw [← Finset.card_biUnion hdisj_pre]
      calc ((Finset.range R).biUnion _).card ≤ (Finset.univ : Finset (Fin M0 → Bool)).card :=
            Finset.card_le_univ _
        _ = 2 ^ M0 := by simp
    have hsum_eq :
        (Finset.range R).sum (fun K =>
          ((Finset.univ.filter (fun f : Fin (cut K) → Bool => isStop K f = true)).card : ℚ) /
            (2 : ℚ) ^ cut K) =
        ((Finset.range R).sum (fun K =>
          (Finset.univ.filter (fun f : Fin M0 → Bool =>
            if hKR : K < R then isStop K (lift K hKR f) = true else False)).card) : ℚ) /
          (2 : ℚ) ^ M0 := by
      simp only [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro K hK
      have hKR : K < R := Finset.mem_range.mp hK
      have hle : cut K ≤ M0 := hcut_mono (le_of_lt hKR)
      have hfeq : (Finset.univ.filter (fun f : Fin M0 → Bool =>
          if hKR' : K < R then isStop K (lift K hKR' f) = true else False)) =
          Finset.univ.filter (fun f : Fin M0 → Bool => isStop K (lift K hKR f) = true) := by
        ext f; simp [hKR]
      rw [hfeq, hpre_card K hKR, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hpow_eq : (2 : ℚ) ^ M0 = (2 : ℚ) ^ cut K * (2 : ℚ) ^ (M0 - cut K) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      rw [hpow_eq]
      have hne1 : (2 : ℚ) ^ cut K ≠ 0 := by positivity
      have hne2 : (2 : ℚ) ^ (M0 - cut K) ≠ 0 := by positivity
      field_simp
    rw [hsum_eq]
    have hcardQ : ((Finset.range R).sum (fun K =>
        (Finset.univ.filter (fun f : Fin M0 → Bool =>
          if hKR : K < R then isStop K (lift K hKR f) = true else False)).card) : ℚ) ≤
        (2 : ℚ) ^ M0 := by exact_mod_cast hcard_tot
    exact (div_le_one (by positivity)).mpr hcardQ
  -- Now verify `cover` covers the target set and has every partial sum `≤ ε`!
  refine ⟨cover, ?_, ?_⟩
  · intro A ⟨hinf, hsub⟩
    -- Since `M` accepts infinitely many words, the set `{j | M.accepts (rightHalf A) (natToWord j)}`
    -- is infinite, so there exists a minimal `K` where `((List.range (K+1)).filter ...).length = T + 1`.
    have hex_ge : ∀ m : Nat, ∃ B : Nat,
        m ≤ ((List.range (B + 1)).filter
          (fun j => M.accepts (rightHalf A) (natToWord j))).length := by
      intro m
      induction m with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ m ih =>
        rcases ih with ⟨B, hB⟩
        obtain ⟨x, hxlen, hxacc⟩ := hinf (B + 1)
        let j := wordToNat x
        have hj_gt : B < j := by
          have h1 := pow_two_sub_one_le_wordToNat x
          have h2 : x.length ≤ 2 ^ x.length - 1 := by
            have := Nat.lt_two_pow_self (n := x.length); omega
          omega
        refine ⟨j, ?_⟩
        have hsplit : List.range (j + 1) =
            List.range (B + 1) ++ ((List.range (j - B)).map (fun d => B + 1 + d)) := by
          rw [show j + 1 = (B + 1) + (j - B) by omega, List.range_add]
        have hj_in : j ∈ ((List.range (j - B)).map (fun d => B + 1 + d)).filter
            (fun i => M.accepts (rightHalf A) (natToWord i)) := by
          rw [List.mem_filter]
          refine ⟨List.mem_map.mpr ⟨j - B - 1, List.mem_range.mpr (by omega), by omega⟩, ?_⟩
          simpa [j, natToWord_wordToNat] using hxacc
        have hpos := List.length_pos_of_mem hj_in
        rw [hsplit, List.filter_append, List.length_append]
        omega
    let P_K : Nat → Prop := fun B =>
      T + 1 ≤ ((List.range (B + 1)).filter
        (fun j => M.accepts (rightHalf A) (natToWord j))).length
    classical
    have hex_P : ∃ B, P_K B := hex_ge (T + 1)
    let K := Nat.find hex_P
    have hK_ge : P_K K := Nat.find_spec hex_P
    have hK_acc : M.accepts (rightHalf A) (natToWord K) = true ∧
        ((List.range (K + 1)).filter
          (fun j => M.accepts (rightHalf A) (natToWord j))).length = T + 1 := by
      cases hK0 : K with
      | zero =>
        rw [hK0] at hK_ge
        simp only [P_K, Nat.zero_add, List.range_one, List.filter_cons, List.filter_nil] at hK_ge
        cases ha0 : M.accepts (rightHalf A) (natToWord 0) with
        | false => simp [ha0] at hK_ge
        | true =>
          simp only [ha0, ↓reduceIte, List.length_singleton] at hK_ge
          have hT0 : T = 0 := by omega
          simp [List.range_one, ha0, hT0]
      | succ K' =>
        have hlt_min : ¬ P_K K' := Nat.find_min hex_P (by omega)
        simp only [P_K, not_le] at hlt_min
        rw [hK0] at hK_ge
        have hstep_len : ((List.range (K' + 1 + 1)).filter
            (fun j => M.accepts (rightHalf A) (natToWord j))).length =
            ((List.range (K' + 1)).filter
              (fun j => M.accepts (rightHalf A) (natToWord j))).length +
            (if M.accepts (rightHalf A) (natToWord (K' + 1)) then 1 else 0) := by
          rw [List.range_succ, List.filter_append, List.length_append]
          simp only [List.filter_cons, List.filter_nil]
          split_ifs <;> simp
        simp only [P_K] at hK_ge
        rw [hstep_len] at hK_ge
        cases ha : M.accepts (rightHalf A) (natToWord (K' + 1)) with
        | false => simp [ha] at hK_ge; omega
        | true =>
          simp only [ha, ↓reduceIte] at hK_ge
          refine ⟨rfl, ?_⟩
          rw [hstep_len, ha]; simp; omega
    have hacc_eq : ∀ j ≤ K,
        M.accepts (rightHalf (extendPrefix (oraclePrefix (cut K) A))) (natToWord j) =
        M.accepts (rightHalf A) (natToWord j) := by
      intro j hj
      unfold DetOracleProg.accepts DetOracleProg.run
      have hagr : evalTerm (rightHalf (extendPrefix (oraclePrefix (cut K) A)))
          (M.clock.eval (natToWord j).length) [natToWord j] M.body =
          evalTerm (rightHalf A) (M.clock.eval (natToWord j).length) [natToWord j] M.body := by
        apply evalTerm_oracle_agree_le_len
        intro q hq
        have hq' : q.length ≤ max (natToWord j).length (maxConstLen M.body) +
            M.clock.eval (natToWord j).length := by simp only [maxEnvLen] at hq; omega
        exact extendPrefix_oraclePrefix_agree A (hquery_lt_cut hj hq')
      rw [hagr]
    have hL_eq : accList K (oraclePrefix (cut K) A) =
        (List.range (K + 1)).filter (fun j => M.accepts (rightHalf A) (natToWord j)) :=
      List.filter_congr fun j hj => hacc_eq j (by have := List.mem_range.mp hj; omega)
    have hhit_A : isHit K (oraclePrefix (cut K) A) = true := by
      unfold isHit isStop
      rw [hL_eq, hK_acc.2, hacc_eq K (le_refl K), hK_acc.1]
      simp only [decide_true, Bool.and_self, Bool.true_and, List.all_eq_true]
      intro j hj
      have hjK : j ≤ K := by have := List.mem_range.mp (List.mem_filter.mp hj).1; omega
      have hj_acc : M.accepts (rightHalf A) (natToWord j) = true := (List.mem_filter.mp hj).2
      have hlt_j := hfalse_lt_cut hjK
      simp only [hlt_j, ↓reduceDIte, oraclePrefix, natToWord_wordToNat]
      have htar := hsub (natToWord j) hj_acc
      unfold leftHalf at htar
      simp [htar]
    have hcyl_mem : prefixCylinder (cut K) (oraclePrefix (cut K) A) ∈ hitCyls K :=
      List.mem_map.mpr ⟨oraclePrefix (cut K) A,
        Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhit_A⟩), rfl⟩
    rcases List.getElem_of_mem hcyl_mem with ⟨idx, hidx, heq_c⟩
    refine ⟨Nat.pair K idx, ?_⟩
    simp only [cover, Nat.unpair_pair, hidx, ↓reduceDIte, heq_c]
    exact mem_prefixCylinder_oraclePrefix (cut K) A
  · intro N
    have hsplit_le : (Finset.range N).sum (fun n => (cover n).weight) ≤
        (Finset.range N).sum (fun K => ((hitCyls K).map Cylinder.weight).sum) +
        (Finset.range N).sum (fun n => (zeroPrefixCylinder (m + n + 1)).weight) := by
      have h1 : (Finset.range N).sum (fun n => (cover n).weight) ≤
          (Finset.range N).sum (fun n =>
            (if h : (Nat.unpair n).2 < (hitCyls (Nat.unpair n).1).length
              then ((hitCyls (Nat.unpair n).1)[(Nat.unpair n).2]'h).weight else 0) +
            (zeroPrefixCylinder (m + n + 1)).weight) := by
        apply Finset.sum_le_sum
        intro n _
        simp only [cover]
        split_ifs with h
        · linarith [(zeroPrefixCylinder (m + n + 1)).weight_nonneg]
        · linarith
      rw [Finset.sum_add_distrib] at h1
      have h2 : (Finset.range N).sum (fun n =>
          if h : (Nat.unpair n).2 < (hitCyls (Nat.unpair n).1).length
            then ((hitCyls (Nat.unpair n).1)[(Nat.unpair n).2]'h).weight else 0) ≤
          (Finset.range N).sum (fun K => ((hitCyls K).map Cylinder.weight).sum) := by
        let g : Nat → Nat → ℚ := fun K idx =>
          if h : idx < (hitCyls K).length then ((hitCyls K)[idx]'h).weight else 0
        have hpair := sum_pair_cover_le g (fun K idx => by
          dsimp only [g]; split_ifs; exact Cylinder.weight_nonneg _; exact le_refl 0) N
        refine le_trans hpair (Finset.sum_le_sum fun K _ => ?_)
        have hrow : ∀ M : Nat, (Finset.range M).sum (fun idx => g K idx) ≤
            ((hitCyls K).map Cylinder.weight).sum := by
          intro M
          have hgen : ∀ k ≤ (hitCyls K).length,
              (Finset.range k).sum (fun idx => g K idx) =
                (((hitCyls K).take k).map Cylinder.weight).sum := by
            intro k hk
            induction k with
            | zero => simp
            | succ j ih =>
              have hj : j < (hitCyls K).length := by omega
              rw [Finset.sum_range_succ, ih (by omega), List.take_succ_eq_append_getElem hj,
                  List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
              simp [g, hj]
          by_cases hM : M ≤ (hitCyls K).length
          · rw [hgen M hM]
            have htot : ((hitCyls K).map Cylinder.weight).sum =
                (((hitCyls K).take M).map Cylinder.weight).sum +
                (((hitCyls K).drop M).map Cylinder.weight).sum := by
              conv_lhs => rw [← List.take_append_drop M (hitCyls K)]
              rw [List.map_append, List.sum_append]
            have hnn : 0 ≤ (((hitCyls K).drop M).map Cylinder.weight).sum :=
              List.sum_nonneg fun x hx => by
                rcases List.mem_map.mp hx with ⟨c, _, rfl⟩; exact c.weight_nonneg
            linarith
          · have hsplitM : (Finset.range M).sum (fun idx => g K idx) =
                (Finset.range (hitCyls K).length).sum (fun idx => g K idx) +
                (Finset.range (M - (hitCyls K).length)).sum
                  (fun d => g K ((hitCyls K).length + d)) := by
              conv_lhs => rw [show M = (hitCyls K).length + (M - (hitCyls K).length) by omega]
              exact Finset.sum_range_add _ _ _
            rw [hsplitM, hgen _ (le_refl _), List.take_length]
            have hzero : (Finset.range (M - (hitCyls K).length)).sum
                (fun d => g K ((hitCyls K).length + d)) = 0 := by
              apply Finset.sum_eq_zero; intro d _
              have hnot : ¬ ((hitCyls K).length + d < (hitCyls K).length) := by omega
              simp [g, hnot]
            linarith
        exact hrow N
      linarith
    have hhit_sum_le : (Finset.range N).sum (fun K => ((hitCyls K).map Cylinder.weight).sum) ≤
        (1 / 2 : ℚ) ^ (T + 1) := by
      have hterm : ∀ K : Nat, ((hitCyls K).map Cylinder.weight).sum ≤
          (1 / 2 : ℚ) ^ (T + 1) *
            (((Finset.univ.filter (fun f : Fin (cut K) → Bool => isStop K f = true)).card : ℚ) /
              (2 : ℚ) ^ cut K) := by
        intro K
        have hmap : (hitCyls K).map Cylinder.weight =
            List.replicate (Finset.univ.filter (fun f : Fin (cut K) → Bool => isHit K f = true)).toList.length
              ((1 / 2 : ℚ) ^ cut K) := by
          apply List.ext_getElem
          · simp [hitCyls]
          · intro i h1 h2; simp [hitCyls, prefixCylinder_weight]
        rw [hmap, List.sum_replicate, nsmul_eq_mul, Finset.length_toList]
        have hcQ : ((Finset.univ.filter (fun f : Fin (cut K) → Bool => isHit K f = true)).card : ℚ) *
            (2 : ℚ) ^ (T + 1) ≤
            ((Finset.univ.filter (fun f : Fin (cut K) → Bool => isStop K f = true)).card : ℚ) := by
          exact_mod_cast hhit_card K
        have h2T : (0 : ℚ) < (2 : ℚ) ^ (T + 1) := by positivity
        have h2C : (0 : ℚ) < (2 : ℚ) ^ cut K := by positivity
        have h12 : (1 / 2 : ℚ) = (2 : ℚ)⁻¹ := one_div 2
        simp only [h12, inv_pow]
        have hstep : ((Finset.univ.filter (fun f : Fin (cut K) → Bool => isHit K f = true)).card : ℚ) ≤
            ((2 : ℚ) ^ (T + 1))⁻¹ *
              ((Finset.univ.filter (fun f : Fin (cut K) → Bool => isStop K f = true)).card : ℚ) := by
          rw [← div_eq_inv_mul, le_div_iff₀ h2T]; exact hcQ
        calc ((Finset.univ.filter (fun f : Fin (cut K) → Bool => isHit K f = true)).card : ℚ) *
              ((2 : ℚ) ^ cut K)⁻¹
            ≤ (((2 : ℚ) ^ (T + 1))⁻¹ *
                ((Finset.univ.filter (fun f : Fin (cut K) → Bool => isStop K f = true)).card : ℚ)) *
                ((2 : ℚ) ^ cut K)⁻¹ :=
              mul_le_mul_of_nonneg_right hstep (by positivity)
          _ = ((2 : ℚ) ^ (T + 1))⁻¹ *
                (((Finset.univ.filter (fun f : Fin (cut K) → Bool => isStop K f = true)).card : ℚ) /
                  (2 : ℚ) ^ cut K) := by rw [div_eq_mul_inv]; ring
      have h1 : (Finset.range N).sum (fun K => ((hitCyls K).map Cylinder.weight).sum) ≤
          (Finset.range N).sum (fun K => (1 / 2 : ℚ) ^ (T + 1) *
            (((Finset.univ.filter (fun f : Fin (cut K) → Bool => isStop K f = true)).card : ℚ) /
              (2 : ℚ) ^ cut K)) :=
        Finset.sum_le_sum fun K _ => hterm K
      rw [← Finset.mul_sum] at h1
      have h2 := hstop_weight_sum N
      have hnn : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ (T + 1) := by positivity
      exact le_trans h1 (by nlinarith)
    have hpad_sum : (Finset.range N).sum (fun n => (zeroPrefixCylinder (m + n + 1)).weight) <
        ε / 2 := by
      have heq : (Finset.range N).sum (fun n => (zeroPrefixCylinder (m + n + 1)).weight) =
          (1 / 2 : ℚ) ^ m * (Finset.range N).sum (fun n => (1 / 2 : ℚ) ^ (n + 1)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro n _
        rw [zeroPrefixCylinder_weight, show m + n + 1 = m + (n + 1) by omega, pow_add]
      rw [heq]
      have h1 := sum_half_pow_succ_lt_one N
      have hnn : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ m := by positivity
      nlinarith
    linarith

/-- With Cantor measure `1`, `L_left_only A ∈ P^{A_0}` is `P^{A_1}`-bi-immune! -/
theorem hasMeasureOne_L_left_only_PBiImmune_right :
    HasMeasureOne (fun A => IsPBiImmune (rightHalf A) (L_left_only A)) := by
  have himm_side : ∀ target : Bool,
      HasMeasureZero {A : Oracle | ∃ L' : Word → Prop,
        InP (rightHalf A) L' ∧ (∀ x, L' x → leftHalf A x = target) ∧ IsInfinite L'} := by
    intro target
    have hsub : {A : Oracle | ∃ L' : Word → Prop,
        InP (rightHalf A) L' ∧ (∀ x, L' x → leftHalf A x = target) ∧ IsInfinite L'} ⊆
        ⋃ M : DetOracleProg, {A : Oracle |
          IsInfinite (fun x => M.accepts (rightHalf A) x = true) ∧
          ∀ x : Word, M.accepts (rightHalf A) x = true → leftHalf A x = target} := by
      intro A ⟨L', ⟨M, hM⟩, hsubL, hinfL⟩
      refine Set.mem_iUnion.mpr ⟨M, ?_, ?_⟩
      · intro N
        obtain ⟨x, hxlen, hxL⟩ := hinfL N
        exact ⟨x, hxlen, (M.decides_iff_accepts hM x).mp hxL⟩
      · intro x hxacc
        exact hsubL x ((M.decides_iff_accepts hM x).mpr hxacc)
    exact hasMeasureZero_mono hsub
      (hasMeasureZero_iUnion_equiv detProgEquivNat
        (fun M => hasMeasureZero_Det_right_infinite_subset_left M target))
  have h1 : HasMeasureOne (fun A => ∀ L' : Word → Prop,
      InP (rightHalf A) L' → (∀ x, L' x → L_left_only A x) → ¬ IsInfinite L') := by
    unfold HasMeasureOne L_left_only
    have hsub : {A : Oracle | ¬ ∀ L', InP (rightHalf A) L' →
        (∀ x, L' x → leftHalf A x = true) → ¬ IsInfinite L'} ⊆
        {A : Oracle | ∃ L', InP (rightHalf A) L' ∧
          (∀ x, L' x → leftHalf A x = true) ∧ IsInfinite L'} := by
      intro A hA; push Not at hA; exact hA
    exact hasMeasureZero_mono hsub (himm_side true)
  have h2 : HasMeasureOne (fun A => ∀ L' : Word → Prop,
      InP (rightHalf A) L' → (∀ x, L' x → ¬ L_left_only A x) → ¬ IsInfinite L') := by
    unfold HasMeasureOne L_left_only
    have hsub : {A : Oracle | ¬ ∀ L', InP (rightHalf A) L' →
        (∀ x, L' x → ¬ leftHalf A x = true) → ¬ IsInfinite L'} ⊆
        {A : Oracle | ∃ L', InP (rightHalf A) L' ∧
          (∀ x, L' x → leftHalf A x = false) ∧ IsInfinite L'} := by
      intro A hA; push Not at hA
      rcases hA with ⟨L', hP, hsub', hinf⟩
      exact ⟨L', hP, fun x hx => Bool.eq_false_iff.mpr (hsub' x hx), hinf⟩
    exact hasMeasureZero_mono hsub (himm_side false)
  refine hasMeasureOne_mono (fun A ⟨⟨hinf1, hinf2⟩, hm1, hm2⟩ =>
    ⟨⟨hinf1, hm1⟩, ⟨hinf2, hm2⟩⟩)
    (hasMeasureOne_and hasMeasureOne_L_left_only_infinite_both (hasMeasureOne_and h1 h2))

/-!
## Section 4: Tower-Sparsified Block Language `L_Kurtz`, `P`-Immunity, and `NP ≠ co-NP`

We define Kurtz's tower-sparsified block-search language `L_Kurtz X ∈ NP^X` (with super-exponential
lengths `towerLen 0 = 4`, `towerLen (k + 1) = 2 ^ towerLen k`), prove `L_Kurtz X ∈ NP^X` and
`IsSparse (L_Kurtz X)`, and establish uniformly for both bare random oracles (`base = none`) and
relativized random extensions (`base = some B`, corresponding to `B ⊕ A`) that with Cantor measure
`1` over `A`:
- `L_Kurtz (oracleWith base A)` is infinite and `P^{oracleWith base A}`-immune, and
- `coL_Kurtz (oracleWith base A) ∉ NP^{oracleWith base A}` (hence `NP ≠ co-NP`).
-/

/-- Super-exponential tower lengths starting at `towerLen 0 = 4` so that
`2 * towerLen k + 2 ≤ towerLen (k + 1)` holds for every `k : Nat`. -/
def towerLen : Nat → Nat
  | 0 => 4
  | k + 1 => 2 ^ towerLen k

/-- Every tower length is at least `4`. -/
theorem towerLen_ge_four : ∀ k : Nat, 4 ≤ towerLen k
  | 0 => le_refl 4
  | k + 1 => by
      have ih := towerLen_ge_four k
      have h1 : 2 ^ 4 ≤ 2 ^ towerLen k := Nat.pow_le_pow_right (by omega) ih
      dsimp only [towerLen]; omega

/-- For every `n ≥ 4`, `2 * n + 2 ≤ 2 ^ n`. -/
private theorem two_mul_add_two_le_two_pow : ∀ n : Nat, 4 ≤ n → 2 * n + 2 ≤ 2 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
      rw [pow_succ]
      omega

/-- Adjacent tower lengths satisfy `2 * towerLen k + 2 ≤ towerLen (k + 1)`. -/
theorem two_mul_towerLen_add_two_le (k : Nat) : 2 * towerLen k + 2 ≤ towerLen (k + 1) :=
  two_mul_add_two_le_two_pow (towerLen k) (towerLen_ge_four k)

/-- `towerLen` is strictly monotone (`towerLen k < towerLen (k + 1)`). -/
theorem towerLen_lt_succ (k : Nat) : towerLen k < towerLen (k + 1) := by
  have h := two_mul_towerLen_add_two_le k
  have h4 := towerLen_ge_four k
  omega

/-- `towerLen` is strictly increasing. -/
theorem towerLen_strictMono : StrictMono towerLen :=
  strictMono_nat_of_lt_succ towerLen_lt_succ

/-- `k + 4 ≤ towerLen k` for every `k : Nat`. -/
theorem add_four_le_towerLen : ∀ k : Nat, k + 4 ≤ towerLen k
  | 0 => le_refl 4
  | k + 1 => by
      have ih := add_four_le_towerLen k
      have hlt := towerLen_lt_succ k
      omega

/-- Every `PolyBound` is eventually strictly dominated by `towerLen (k + 1)` evaluated at
`towerLen k`. -/
theorem exists_poly_lt_towerLen (p : PolyBound) :
    ∃ k₀ : Nat, ∀ k ≥ k₀, p.eval (towerLen k) < towerLen (k + 1) := by
  obtain ⟨n₀, hn₀⟩ := p.exists_lt_two_pow
  refine ⟨n₀, fun k hk => ?_⟩
  have hge : n₀ ≤ towerLen k := le_trans hk (le_trans (Nat.le_add_right k 4) (add_four_le_towerLen k))
  exact hn₀ (towerLen k) hge

/-- For every `PolyBound`, `2 ^ (k + 1) * (p.eval (towerLen k) + 1) ≤ 2 ^ (towerLen k)`
for all sufficiently large `k`. -/
theorem exists_two_pow_mul_poly_le_towerLen (p : PolyBound) :
    ∃ k₀ : Nat, ∀ k ≥ k₀, 2 ^ (k + 1) * (p.eval (towerLen k) + 1) ≤ 2 ^ (towerLen k) := by
  let lin : PolyBound := ⟨1, 1⟩
  let q : PolyBound := PolyBound.mul lin (PolyBound.add p (PolyBound.const 1))
  obtain ⟨n₀, hn₀⟩ := q.exists_lt_two_pow
  refine ⟨max 1 n₀, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_left 1 n₀) hk
  have hkn : n₀ ≤ towerLen k :=
    le_trans (le_trans (le_max_right 1 n₀) hk)
      (le_trans (Nat.le_add_right k 4) (add_four_le_towerLen k))
  have hprev : k + 1 ≤ towerLen (k - 1) := by
    have h4 := add_four_le_towerLen (k - 1)
    omega
  have h2k : 2 ^ (k + 1) ≤ towerLen k := by
    have hkm : k - 1 + 1 = k := Nat.sub_add_cancel hk1
    calc 2 ^ (k + 1) ≤ 2 ^ towerLen (k - 1) := Nat.pow_le_pow_right (by omega) hprev
      _ = towerLen (k - 1 + 1) := rfl
      _ = towerLen k := by rw [hkm]
  have h1 : 2 ^ (k + 1) * (p.eval (towerLen k) + 1) ≤
      towerLen k * (p.eval (towerLen k) + 1) := Nat.mul_le_mul_right _ h2k
  have h2 : towerLen k * (p.eval (towerLen k) + 1) ≤ q.eval (towerLen k) := by
    have hid : towerLen k ≤ lin.eval (towerLen k) := by simp [lin, PolyBound.eval]; omega
    have hadd : p.eval (towerLen k) + 1 ≤
        (PolyBound.add p (PolyBound.const 1)).eval (towerLen k) := by
      have hpa := PolyBound.le_add p (PolyBound.const 1) (towerLen k)
      have hc : 1 ≤ (PolyBound.const 1).eval (towerLen k) := by simp [PolyBound.const, PolyBound.eval]
      omega
    exact le_trans (Nat.mul_le_mul hid hadd)
      (PolyBound.le_mul lin (PolyBound.add p (PolyBound.const 1)) (towerLen k))
  exact le_of_lt (lt_of_le_of_lt (le_trans h1 h2) (hn₀ (towerLen k) hkn))

/-- Query encoding for block `y` and index `j`: `true :: (0^j ++ (true :: y))`. -/
def blockQuery (y : Word) (j : Nat) : Word :=
  true :: (List.replicate j false ++ (true :: y))

/-- Unified oracle wrapper supporting both bare random oracles (`base = none`, returning `A`)
and relativized random extensions (`base = some B`, returning `oracleJoin B A`). -/
def oracleWith (base : Option Oracle) (A : Oracle) : Oracle :=
  match base with
  | none => A
  | some B => oracleJoin B A

/-- Underlying coordinate of `A` read by `oracleWith base A (blockQuery y j)`. -/
def blockCoordWord (base : Option Oracle) (y : Word) (j : Nat) : Word :=
  match base with
  | none => blockQuery y j
  | some _ => List.replicate j false ++ (true :: y)

/-- `oracleWith base A` reads `A` at `blockCoordWord base y j` on query `blockQuery y j`. -/
theorem oracleWith_blockQuery (base : Option Oracle) (A : Oracle) (y : Word) (j : Nat) :
    oracleWith base A (blockQuery y j) = A (blockCoordWord base y j) := by
  cases base <;> rfl

private theorem replicate_false_cons_true_inj :
    ∀ {j₁ j₂ : Nat} {y₁ y₂ : Word},
      List.replicate j₁ false ++ (true :: y₁) = List.replicate j₂ false ++ (true :: y₂) →
      j₁ = j₂ ∧ y₁ = y₂
  | 0, 0, _, _, h => ⟨rfl, (List.cons.inj h).2⟩
  | 0, _ + 1, _, _, h => by simp [List.replicate_succ] at h
  | _ + 1, 0, _, _, h => by simp [List.replicate_succ] at h
  | j₁ + 1, j₂ + 1, _, _, h => by
      simp only [List.replicate_succ, List.cons_append] at h
      have ih := replicate_false_cons_true_inj (List.cons.inj h).2
      exact ⟨congrArg Nat.succ ih.1, ih.2⟩

/-- `blockQuery` is injective in `(y, j)`. -/
theorem blockQuery_injective {y₁ y₂ : Word} {j₁ j₂ : Nat}
    (h : blockQuery y₁ j₁ = blockQuery y₂ j₂) : y₁ = y₂ ∧ j₁ = j₂ := by
  have h' := replicate_false_cons_true_inj (List.cons.inj h).2
  exact ⟨h'.2, h'.1⟩

/-- `blockCoordWord base` is injective in `(y, j)`. -/
theorem blockCoordWord_injective (base : Option Oracle) {y₁ y₂ : Word} {j₁ j₂ : Nat}
    (h : blockCoordWord base y₁ j₁ = blockCoordWord base y₂ j₂) : y₁ = y₂ ∧ j₁ = j₂ := by
  cases base with
  | none => exact blockQuery_injective h
  | some _ =>
      have h' := replicate_false_cons_true_inj h
      exact ⟨h'.2, h'.1⟩

/-- Length bounds for `blockCoordWord base y j`. -/
theorem blockCoordWord_length_bounds (base : Option Oracle) (y : Word) (j : Nat) :
    y.length + 1 ≤ (blockCoordWord base y j).length ∧
    (blockCoordWord base y j).length ≤ j + y.length + 2 := by
  cases base <;> simp [blockCoordWord, blockQuery] <;> omega

/-- If `A` and `A'` agree outside `S`, then `oracleWith base A q = oracleWith base A' q`
whenever `q` does not query a coordinate in `S`. -/
theorem oracleWith_eq_of_agree_outside (base : Option Oracle) (A A' : Oracle)
    (S : Word → Prop) (hagree : ∀ w, ¬ S w → A w = A' w)
    (q : Word) (hq : match base with
      | none => ¬ S q
      | some _ => ∀ w, q = true :: w → ¬ S w) :
    oracleWith base A q = oracleWith base A' q := by
  cases base with
  | none => exact hagree q hq
  | some B =>
      cases q with
      | nil => rfl
      | cons b w =>
          cases b with
          | false => rfl
          | true => exact hagree w (hq w rfl)

/-- Kurtz's tower-sparsified block-search language `L_Kurtz X`: accepts `1^{towerLen k}` iff
there exists a block `y ∈ {0, 1}^{towerLen k}` whose `towerLen k` oracle bits are all `false`. -/
def L_Kurtz (X : Oracle) (x : Word) : Prop :=
  (∃ k : Nat, x = List.replicate (towerLen k) true) ∧
  ∃ y : Word, y.length = x.length ∧ ∀ j < x.length, X (blockQuery y j) = false

/-- Complement of `L_Kurtz X`. -/
def coL_Kurtz (X : Oracle) (x : Word) : Prop := ¬ L_Kurtz X x

/-- `L_Kurtz X` is sparse for every oracle `X` (at most one string of each length). -/
theorem L_Kurtz_isSparse (X : Oracle) : IsSparse (L_Kurtz X) := by
  classical
  refine ⟨PolyBound.const 1, fun n => ?_⟩
  have hsub : (Finset.univ.filter (fun f : Fin n → Bool => L_Kurtz X (List.ofFn f))) ⊆
      ({(fun _ : Fin n => true)} : Finset (Fin n → Bool)) := by
    intro f hf
    rw [Finset.mem_singleton]
    have hL : L_Kurtz X (List.ofFn f) := (Finset.mem_filter.mp hf).2
    rcases hL.1 with ⟨k, hk⟩
    have hlen : n = towerLen k := by
      have := congrArg List.length hk
      simpa using this
    funext i
    have hget := congrArg (fun l => l[i.val]?) hk
    simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, List.getElem?_replicate,
      (by omega : i.val < towerLen k), ↓reduceIte, Option.some.injEq] at hget
    exact hget
  have hle := Finset.card_le_card hsub
  simp only [Finset.card_singleton] at hle
  have hc : 1 ≤ (PolyBound.const 1).eval n := by simp [PolyBound.const, PolyBound.eval]
  exact le_trans hle hc

private theorem sub_mul_succ_le {fuel C k r rem : Nat}
    (h1 : fuel - C ≤ r) (h2 : r - C * k ≤ rem) :
    fuel - C * (k + 1) ≤ rem := by
  have : C * (k + 1) = C + C * k := by ring
  omega

private theorem evalTerm_ite_step {A : Oracle} {f : Nat} {env : List Word} {c t e : OracleTerm}
    {vc : Word} {trc : List Word} {fc : Nat} (hc : evalTerm A f env c = some (vc, trc, fc)) :
    evalTerm A (f + 1) env (.ite c t e) =
      match evalTerm A fc env (if vc.isEmpty then e else t) with
      | none => none
      | some (v, tr, f') => some (v, trc ++ tr, min f' fc) := by
  have hfc : fc ≤ f := evalTerm_rem_le hc
  simp only [evalTerm, hc, Nat.min_eq_left hfc]
  rfl

private theorem evalTerm_call2_var0 (A : Oracle) (f : Nat) (x w : Word) (sub : OracleTerm)
    (v : Word) (tr : List Word) (r : Nat) (h : evalTerm A f [x, []] sub = some (v, tr, r)) :
    evalTerm A (f + 3) [x, w] (.call2 (.var 0) (.constWord []) sub) = some (v, tr, r) := by
  have hr : r ≤ f := evalTerm_rem_le h
  simp [evalTerm, h, Nat.min_eq_left hr]

private theorem evalTerm_call2_var1 (A : Oracle) (f : Nat) (a1 w : Word) (rest : List Word)
    (sub : OracleTerm) (v : Word) (tr : List Word) (r : Nat)
    (h : evalTerm A f [w, []] sub = some (v, tr, r)) :
    evalTerm A (f + 3) (a1 :: w :: rest) (.call2 (.var 1) (.constWord []) sub) =
      some (v, tr, r) := by
  have hr : r ≤ f := evalTerm_rem_le h
  simp [evalTerm, h, Nat.min_eq_left hr]

/-- `OracleTerm` testing whether `var 0` consists exclusively of `true` bits (`[]` if not). -/
def mkAllTrueTerm : OracleTerm :=
  .eqWord (.var 0)
    (.iter2 (.var 0) (.constWord []) (.constWord [])
      (.consBit true (.var 0)) (.constWord []))

private theorem evalIter2_mkAllTrue (A : Oracle) (env : List Word) :
    ∀ (vc a1 : Word) (tr0 : List Word) (fuel : Nat),
      4 * vc.length + 1 ≤ fuel →
      ∃ rem, evalIter2 A fuel env (.consBit true (.var 0)) (.constWord []) vc a1 [] tr0 =
        some (List.replicate vc.length true ++ a1, tr0, rem) ∧
        fuel - 4 * vc.length ≤ rem := by
  intro vc
  induction vc with
  | nil =>
      intro a1 tr0 fuel _
      exact ⟨fuel, by simp [evalIter2], by omega⟩
  | cons b vc' ih =>
      intro a1 tr0 fuel hfuel
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 4 := ⟨fuel - 4, by simp at hfuel; omega⟩
      have hstep : evalIter2 A (f + 4) env (.consBit true (.var 0)) (.constWord [])
          (b :: vc') a1 [] tr0 =
          evalIter2 A f env (.consBit true (.var 0)) (.constWord []) vc' (true :: a1) [] tr0 := by
        simp [evalIter2, evalTerm]
      rw [hstep]
      obtain ⟨rem, hrem, hle⟩ := ih (true :: a1) tr0 f (by simp at hfuel; omega)
      refine ⟨rem, ?_, by simp; omega⟩
      rw [hrem]
      congr 2
      simp [List.replicate_succ', List.append_assoc]

/-- `mkAllTrueTerm` returns `[true]` iff `x = List.replicate x.length true`, using `≤ 4|x| + 10`
fuel and zero oracle queries. -/
theorem evalTerm_mkAllTrue (A : Oracle) (x : Word) (fuel : Nat) (hfuel : 4 * x.length + 10 ≤ fuel) :
    ∃ rem, evalTerm A fuel [x, []] mkAllTrueTerm =
      some (if x = List.replicate x.length true then [true] else [], [], rem) ∧
      fuel - (4 * x.length + 10) ≤ rem := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 6 := ⟨fuel - 6, by omega⟩
  obtain ⟨rem, hrem, hle⟩ := evalIter2_mkAllTrue A [x, []] x [] [] f (by omega)
  have hrem_le : rem ≤ f := (evalTerm_and_iter_rem_le A f).2 _ _ _ _ _ _ _ _ _ _ hrem
  have h1 : evalTerm A (f + 6) [x, []] mkAllTrueTerm =
      some (if x = List.replicate x.length true then [true] else [], [], rem) := by
    have hev : evalTerm A (f + 6) [x, []] mkAllTrueTerm =
        match evalIter2 A f [x, []] (.consBit true (.var 0)) (.constWord []) x [] [] [] with
        | none => none
        | some (v₂, tr₂, f₂) => some (if x = v₂ then [true] else [], tr₂, min f₂ (f + 4)) := by
      simp [mkAllTrueTerm, evalTerm]; rfl
    rw [hev, hrem]
    simp only [List.append_nil, Nat.min_eq_left (by omega : rem ≤ f + 4)]
  exact ⟨rem, h1, by omega⟩

/-- `OracleTerm` halving the length of `var 0` if it is a positive even integer, returning `[]`
otherwise. -/
def halveExactTerm : OracleTerm :=
  .iter2 (.var 0) (.constWord []) (.var 0)
    (.ite (.var 1)
      (.ite (.tailWord (.var 1)) (.consBit false (.var 0)) (.constWord []))
      (.var 0))
    (.tailWord (.tailWord (.var 1)))

private theorem evalIter2_halveExact (A : Oracle) (env : List Word) :
    ∀ (vc a1 a2 : Word) (tr0 : List Word) (fuel : Nat),
      12 * vc.length + 1 ≤ fuel →
      a2.length ≤ 2 * vc.length →
      ∃ rem, evalIter2 A fuel env
          (.ite (.var 1)
            (.ite (.tailWord (.var 1)) (.consBit false (.var 0)) (.constWord []))
            (.var 0))
          (.tailWord (.tailWord (.var 1)))
          vc a1 a2 tr0 =
        some (if a2.length % 2 = 0 then List.replicate (a2.length / 2) false ++ a1 else [],
          tr0, rem) ∧
        fuel - 12 * vc.length ≤ rem := by
  intro vc
  induction vc with
  | nil =>
      intro a1 a2 tr0 fuel _ hlen
      have ha2 : a2 = [] := by simpa using hlen
      subst ha2
      simp [evalIter2]
  | cons b vc' ih =>
      intro a1 a2 tr0 fuel hfuel hlen
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 12 := ⟨fuel - 12, by simp at hfuel; omega⟩
      cases a2 with
      | nil =>
          have hstep : evalIter2 A (f + 12) env
              (.ite (.var 1)
                (.ite (.tailWord (.var 1)) (.consBit false (.var 0)) (.constWord []))
                (.var 0))
              (.tailWord (.tailWord (.var 1))) (b :: vc') a1 [] tr0 =
              evalIter2 A (f + 5) env
                (.ite (.var 1)
                  (.ite (.tailWord (.var 1)) (.consBit false (.var 0)) (.constWord []))
                  (.var 0))
                (.tailWord (.tailWord (.var 1))) vc' a1 [] tr0 := by
            simp [evalIter2, evalTerm]
          rw [hstep]
          obtain ⟨rem, hrem, hle⟩ := ih a1 [] tr0 (f + 5) (by simp at hfuel; omega) (by simp)
          exact ⟨rem, by simpa using hrem, by simp; omega⟩
      | cons c1 rest1 =>
          cases rest1 with
          | nil =>
              have hstep : evalIter2 A (f + 12) env
                  (.ite (.var 1)
                    (.ite (.tailWord (.var 1)) (.consBit false (.var 0)) (.constWord []))
                    (.var 0))
                  (.tailWord (.tailWord (.var 1))) (b :: vc') a1 [c1] tr0 =
                  evalIter2 A (f + 2) env
                    (.ite (.var 1)
                      (.ite (.tailWord (.var 1)) (.consBit false (.var 0)) (.constWord []))
                      (.var 0))
                    (.tailWord (.tailWord (.var 1))) vc' [] [] tr0 := by
                simp [evalIter2, evalTerm]
              rw [hstep]
              obtain ⟨rem, hrem, hle⟩ := ih [] [] tr0 (f + 2) (by simp at hfuel; omega) (by simp)
              exact ⟨rem, by simpa using hrem, by simp; omega⟩
          | cons c2 rest2 =>
              have hstep : evalIter2 A (f + 12) env
                  (.ite (.var 1)
                    (.ite (.tailWord (.var 1)) (.consBit false (.var 0)) (.constWord []))
                    (.var 0))
                  (.tailWord (.tailWord (.var 1))) (b :: vc') a1 (c1 :: c2 :: rest2) tr0 =
                  evalIter2 A (f + 1) env
                    (.ite (.var 1)
                      (.ite (.tailWord (.var 1)) (.consBit false (.var 0)) (.constWord []))
                      (.var 0))
                    (.tailWord (.tailWord (.var 1))) vc' (false :: a1) rest2 tr0 := by
                simp [evalIter2, evalTerm]
              rw [hstep]
              obtain ⟨rem, hrem, hle⟩ := ih (false :: a1) rest2 tr0 (f + 1)
                (by simp at hfuel; omega) (by simp at hlen; omega)
              refine ⟨rem, ?_, by simp; omega⟩
              rw [hrem]
              have hmod : (c1 :: c2 :: rest2).length % 2 = rest2.length % 2 := by simp; omega
              have hdiv : (c1 :: c2 :: rest2).length / 2 = rest2.length / 2 + 1 := by simp; omega
              by_cases hp : rest2.length % 2 = 0
              · have hp' : (c1 :: c2 :: rest2).length % 2 = 0 := by omega
                simp only [hp, hp', ↓reduceIte, hdiv, List.replicate_succ', List.append_assoc,
                  List.singleton_append]
              · have hp' : (c1 :: c2 :: rest2).length % 2 ≠ 0 := by omega
                simp only [hp, hp', ↓reduceIte]

/-- `halveExactTerm` halves the length of `w` iff `w.length` is even (returning `[]` on odd or
empty `w`), using `≤ 12|w| + 6` fuel and zero oracle queries. -/
theorem evalTerm_halveExact (A : Oracle) (w : Word) (fuel : Nat)
    (hfuel : 12 * w.length + 6 ≤ fuel) :
    ∃ rem, evalTerm A fuel [w, []] halveExactTerm =
      some (if w.length % 2 = 0 then List.replicate (w.length / 2) false else [], [], rem) ∧
      fuel - (12 * w.length + 6) ≤ rem := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 4 := ⟨fuel - 4, by omega⟩
  have h1 : evalTerm A (f + 4) [w, []] halveExactTerm =
      evalIter2 A f [w, []]
        (.ite (.var 1)
          (.ite (.tailWord (.var 1)) (.consBit false (.var 0)) (.constWord []))
          (.var 0))
        (.tailWord (.tailWord (.var 1))) w [] w [] := by
    simp [halveExactTerm, evalTerm]
  rw [h1]
  obtain ⟨rem, hrem, hle⟩ := evalIter2_halveExact A [w, []] w [] w [] f (by omega) (by omega)
  exact ⟨rem, by simpa using hrem, by omega⟩

private def log2Step1 : OracleTerm :=
  .ite (.var 1)
    (.ite (.tailWord (.var 1))
      (.ite (.call2 (.var 1) (.constWord []) halveExactTerm)
        (.consBit false (.var 0))
        (.constWord []))
      (.var 0))
    (.constWord [])

private def log2Step2 : OracleTerm :=
  .ite (.var 1)
    (.ite (.tailWord (.var 1))
      (.call2 (.var 1) (.constWord []) halveExactTerm)
      (.var 1))
    (.constWord [])

/-- `OracleTerm` computing exact base-2 logarithm in unary: returns `0^k` iff `|var 0| = 2 ^ k`
with `k ≥ 1`, and `[]` otherwise. -/
def log2ExactTerm : OracleTerm :=
  .iter2 (.var 0) (.constWord []) (.var 0) log2Step1 log2Step2

private def exactLog2Nat : Nat → Option Nat
  | 0 => none
  | 1 => some 0
  | n + 2 =>
      if (n + 2) % 2 = 0 then
        match exactLog2Nat ((n + 2) / 2) with
        | none => none
        | some k => some (k + 1)
      else
        none
termination_by n => n

private theorem exactLog2Nat_eq_some_iff : ∀ n k : Nat, exactLog2Nat n = some k ↔ n = 2 ^ k := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro k
      match n with
      | 0 =>
          simp only [exactLog2Nat, reduceCtorEq, false_iff]
          exact Nat.ne_of_lt (Nat.two_pow_pos k)
      | 1 =>
          simp only [exactLog2Nat, Option.some.injEq]
          constructor
          · rintro rfl; rfl
          · intro h
            cases k with
            | zero => rfl
            | succ k' =>
                have : 2 ≤ 2 ^ (k' + 1) := by
                  rw [pow_succ]; have := Nat.two_pow_pos k'; omega
                omega
      | m + 2 =>
          rw [exactLog2Nat]
          by_cases heven : (m + 2) % 2 = 0
          · simp only [heven, ↓reduceIte]
            have hlt : (m + 2) / 2 < m + 2 := by omega
            cases hrec : exactLog2Nat ((m + 2) / 2) with
            | none =>
                simp only [reduceCtorEq, false_iff]
                intro hpow
                cases k with
                | zero => simp at hpow
                | succ k' =>
                    have hhalf : (m + 2) / 2 = 2 ^ k' := by rw [hpow, pow_succ]; omega
                    have hsome := (ih _ hlt k').mpr hhalf
                    rw [hrec] at hsome; cases hsome
            | some r =>
                simp only [Option.some.injEq]
                have hhalf := (ih _ hlt r).mp hrec
                constructor
                · rintro rfl; rw [pow_succ]; omega
                · intro hpow
                  have h2 : 2 ^ (r + 1) = 2 ^ k := by rw [pow_succ]; omega
                  exact (Nat.pow_right_injective (by omega : 2 ≤ 2)) h2
          · simp only [heven, ↓reduceIte, reduceCtorEq, false_iff]
            intro hpow
            cases k with
            | zero => simp at hpow
            | succ k' => rw [pow_succ] at hpow; omega

private theorem evalIter2_log2Exact (A : Oracle) (env : List Word) (B : Nat) :
    ∀ (vc a1 a2 : Word) (tr0 : List Word) (fuel : Nat),
      a2.length ≤ B →
      a2.length ≤ vc.length + 1 →
      (a2 = [] → a1 = []) →
      (24 * B + 40) * vc.length + 1 ≤ fuel →
      ∃ rem, evalIter2 A fuel env log2Step1 log2Step2 vc a1 a2 tr0 =
        some (match exactLog2Nat a2.length with
          | none => []
          | some k => List.replicate k false ++ a1, tr0, rem) ∧
        fuel - (24 * B + 40) * vc.length ≤ rem := by
  intro vc
  induction vc with
  | nil =>
      intro a1 a2 tr0 fuel _ hle hnil _
      cases a2 with
      | nil =>
          have ha1 := hnil rfl; subst ha1
          exact ⟨fuel, by simp [evalIter2, exactLog2Nat], by omega⟩
      | cons c rest =>
          have h1 : rest.length + 1 ≤ 1 := by simpa using hle
          have hr : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hr
          exact ⟨fuel, by simp [evalIter2, exactLog2Nat], by omega⟩
  | cons b vc' ih =>
      intro a1 a2 tr0 fuel hB hle _ hfuel
      have hfuel_ge : 24 * B + 40 ≤ fuel := by
        have hmul : (24 * B + 40) * (vc'.length + 1) + 1 ≤ fuel := by simpa using hfuel
        nlinarith
      cases a2 with
      | nil =>
          obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 10 := ⟨fuel - 10, by omega⟩
          have hstep : evalIter2 A (f + 10) env log2Step1 log2Step2 (b :: vc') a1 [] tr0 =
              evalIter2 A (f + 3) env log2Step1 log2Step2 vc' [] [] tr0 := by
            simp [evalIter2, log2Step1, log2Step2, evalTerm]
          rw [hstep]
          have hf' : (24 * B + 40) * vc'.length + 1 ≤ f + 3 := by
            have hmul : (24 * B + 40) * (vc'.length + 1) + 1 ≤ f + 10 := by simpa using hfuel
            nlinarith
          obtain ⟨rem, hrem, hrem_le⟩ := ih [] [] tr0 (f + 3) (by simp) (by simp) (fun _ => rfl) hf'
          exact ⟨rem, by simpa [exactLog2Nat] using hrem,
            sub_mul_succ_le (by omega : f + 10 - (24 * B + 40) ≤ f + 3) hrem_le⟩
      | cons c1 rest1 =>
          cases rest1 with
          | nil =>
              obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 14 := ⟨fuel - 14, by omega⟩
              have hstep : evalIter2 A (f + 14) env log2Step1 log2Step2 (b :: vc') a1 [c1] tr0 =
                  evalIter2 A (f + 1) env log2Step1 log2Step2 vc' a1 [c1] tr0 := by
                simp [evalIter2, log2Step1, log2Step2, evalTerm]
              rw [hstep]
              have hf' : (24 * B + 40) * vc'.length + 1 ≤ f + 1 := by
                have hmul : (24 * B + 40) * (vc'.length + 1) + 1 ≤ f + 14 := by simpa using hfuel
                nlinarith
              obtain ⟨rem, hrem, hrem_le⟩ := ih a1 [c1] tr0 (f + 1) hB (by simp) (by simp) hf'
              exact ⟨rem, by simpa [exactLog2Nat] using hrem,
                sub_mul_succ_le (by omega : f + 14 - (24 * B + 40) ≤ f + 1) hrem_le⟩
          | cons c2 rest2 =>
              let w : Word := c1 :: c2 :: rest2
              have hw_len : w.length = rest2.length + 2 := rfl
              have hw_B : w.length ≤ B := hB
              obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
              obtain ⟨g1, hg1⟩ : ∃ g1, f = g1 + 9 := ⟨f - 9, by omega⟩
              obtain ⟨r1, hr1, hr1_le⟩ := evalTerm_halveExact A w g1 (by omega)
              have hr1_le_g1 : r1 ≤ g1 := evalTerm_rem_le hr1
              have hcall1 := evalTerm_call2_var1 A g1 a1 w ((b :: vc') :: env) halveExactTerm
                _ _ r1 hr1
              have hr1_ge : 2 ≤ r1 := by omega
              obtain ⟨r1', hr1'⟩ : ∃ r1', r1 = r1' + 2 := ⟨r1 - 2, by omega⟩
              let f1 : Nat := if w.length % 2 = 0 then r1' else r1' + 1
              have hf1_le_g1 : f1 ≤ g1 := by dsimp [f1]; split <;> omega
              have hstep1 : evalTerm A f (a1 :: w :: (b :: vc') :: env) log2Step1 =
                  some (if w.length % 2 = 0 then false :: a1 else [], [], f1) := by
                rw [hg1, log2Step1]
                have hinner : evalTerm A (g1 + 4) (a1 :: w :: (b :: vc') :: env)
                    (.ite (.call2 (.var 1) (.constWord []) halveExactTerm)
                      (.consBit false (.var 0)) (.constWord [])) =
                    some (if w.length % 2 = 0 then false :: a1 else [], [], f1) := by
                  rw [evalTerm_ite_step hcall1]
                  by_cases heven : w.length % 2 = 0
                  · have hne : (List.replicate (w.length / 2) false).isEmpty = false := by
                      cases hd : w.length / 2 with
                      | zero => omega
                      | succ _ => simp
                    simp only [heven, ↓reduceIte, hne, Bool.false_eq_true, hr1', evalTerm,
                      List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
                      List.nil_append, f1]
                    simp
                  · simp only [heven, ↓reduceIte, List.isEmpty_nil, hr1', evalTerm,
                      List.nil_append, f1]
                    simp
                have hite2 : evalTerm A (g1 + 7) (a1 :: w :: (b :: vc') :: env)
                    (.ite (.tailWord (.var 1))
                      (.ite (.call2 (.var 1) (.constWord []) halveExactTerm)
                        (.consBit false (.var 0)) (.constWord []))
                      (.var 0)) =
                    some (if w.length % 2 = 0 then false :: a1 else [], [], f1) := by
                  have htail : evalTerm A (g1 + 6) (a1 :: w :: (b :: vc') :: env)
                      (.tailWord (.var 1)) = some (c2 :: rest2, [], g1 + 4) := by
                    simp [evalTerm, w]
                  rw [evalTerm_ite_step htail]
                  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hinner,
                    List.nil_append, Nat.min_eq_left (by omega : f1 ≤ g1 + 4)]
                have hv1 : evalTerm A (g1 + 8) (a1 :: w :: (b :: vc') :: env) (.var 1) =
                    some (w, [], g1 + 7) := by simp [evalTerm]
                rw [evalTerm_ite_step hv1]
                simp only [w, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hite2,
                  List.nil_append, Nat.min_eq_left (by omega : f1 ≤ g1 + 7)]
              have hf1_le_f : f1 ≤ f := by omega
              have hf1_lb : f - (12 * B + 18) ≤ f1 := by dsimp [f1]; split <;> omega
              obtain ⟨g2, hg2⟩ : ∃ g2, f1 = g2 + 8 := ⟨f1 - 8, by omega⟩
              obtain ⟨r2, hr2, hr2_le⟩ := evalTerm_halveExact A w g2 (by omega)
              have hr2_le_g2 : r2 ≤ g2 := evalTerm_rem_le hr2
              have hcall2 := evalTerm_call2_var1 A g2 a1 w ((b :: vc') :: env) halveExactTerm
                _ _ r2 hr2
              have hstep2 : evalTerm A f1 (a1 :: w :: (b :: vc') :: env) log2Step2 =
                  some (if w.length % 2 = 0 then List.replicate (w.length / 2) false else [],
                    [], r2) := by
                rw [hg2, log2Step2]
                have hite2 : evalTerm A (g2 + 6) (a1 :: w :: (b :: vc') :: env)
                    (.ite (.tailWord (.var 1))
                      (.call2 (.var 1) (.constWord []) halveExactTerm) (.var 1)) =
                    some (if w.length % 2 = 0 then List.replicate (w.length / 2) false else [],
                      [], r2) := by
                  have htail : evalTerm A (g2 + 5) (a1 :: w :: (b :: vc') :: env)
                      (.tailWord (.var 1)) = some (c2 :: rest2, [], g2 + 3) := by
                    simp [evalTerm, w]
                  rw [evalTerm_ite_step htail]
                  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hcall2,
                    List.nil_append, Nat.min_eq_left (by omega : r2 ≤ g2 + 3)]
                have hv1 : evalTerm A (g2 + 7) (a1 :: w :: (b :: vc') :: env) (.var 1) =
                    some (w, [], g2 + 6) := by simp [evalTerm]
                rw [evalTerm_ite_step hv1]
                simp only [w, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hite2,
                  List.nil_append, Nat.min_eq_left (by omega : r2 ≤ g2 + 6)]
              have hiter : evalIter2 A (f + 1) env log2Step1 log2Step2 (b :: vc') a1 w tr0 =
                  evalIter2 A r2 env log2Step1 log2Step2 vc'
                    (if w.length % 2 = 0 then false :: a1 else [])
                    (if w.length % 2 = 0 then List.replicate (w.length / 2) false else []) tr0 := by
                rw [evalIter2, hstep1]
                simp only [Nat.min_eq_left hf1_le_f]
                rw [hstep2]
                simp only [Nat.min_eq_left (by omega : r2 ≤ f1), List.append_nil]
              rw [hiter]
              have hr2_lb : f + 1 - (24 * B + 40) ≤ r2 := by omega
              have hr2_fuel : (24 * B + 40) * vc'.length + 1 ≤ r2 := by
                have hmul : (24 * B + 40) * (vc'.length + 1) + 1 ≤ f + 1 := by simpa using hfuel
                have hexp : (24 * B + 40) * (vc'.length + 1) =
                    (24 * B + 40) * vc'.length + (24 * B + 40) := by ring
                omega
              by_cases heven : w.length % 2 = 0
              · simp only [heven, ↓reduceIte]
                have hdiv_ne : List.replicate (w.length / 2) false ≠ [] := by
                  intro h0; have := congrArg List.length h0; simp at this; omega
                obtain ⟨rem, hrem, hrem_le⟩ := ih (false :: a1)
                  (List.replicate (w.length / 2) false) tr0 r2 (by simp; omega)
                  (by simp at hle ⊢; omega) (fun h => absurd h hdiv_ne) hr2_fuel
                refine ⟨rem, ?_, sub_mul_succ_le hr2_lb hrem_le⟩
                rw [hrem, hw_len, exactLog2Nat]
                have heven' : (rest2.length + 2) % 2 = 0 := by simpa [hw_len] using heven
                simp only [heven', ↓reduceIte, List.length_replicate]
                cases exactLog2Nat ((rest2.length + 2) / 2) with
                | none => rfl
                | some k => simp [List.replicate_succ', List.append_assoc]
              · simp only [heven, ↓reduceIte]
                obtain ⟨rem, hrem, hrem_le⟩ := ih [] [] tr0 r2 (by simp) (by simp)
                  (fun _ => rfl) hr2_fuel
                refine ⟨rem, ?_, sub_mul_succ_le hr2_lb hrem_le⟩
                rw [hrem, hw_len, exactLog2Nat]
                have heven' : ¬ (rest2.length + 2) % 2 = 0 := by simpa [hw_len] using heven
                simp only [heven', ↓reduceIte, List.length_nil, exactLog2Nat]

/-- `log2ExactTerm` returns `0^k` when `w.length = 2 ^ k` (including `[]` for `k = 0`) and `[]`
otherwise, using `≤ (24 * |w| + 40) * |w| + 10` fuel and zero oracle queries. -/
theorem evalTerm_log2Exact (A : Oracle) (w : Word) (fuel : Nat)
    (hfuel : (24 * w.length + 40) * w.length + 10 ≤ fuel) :
    ∃ rem, evalTerm A fuel [w, []] log2ExactTerm =
      some (match exactLog2Nat w.length with
        | none => []
        | some k => List.replicate k false, [], rem) ∧
      fuel - ((24 * w.length + 40) * w.length + 10) ≤ rem := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 4 := ⟨fuel - 4, by omega⟩
  have h1 : evalTerm A (f + 4) [w, []] log2ExactTerm =
      evalIter2 A f [w, []] log2Step1 log2Step2 w [] w [] := by
    simp [log2ExactTerm, evalTerm]
  rw [h1]
  obtain ⟨rem, hrem, hle⟩ := evalIter2_log2Exact A [w, []] w.length w [] w [] f
    (le_refl _) (by omega) (fun _ => rfl) (by omega)
  refine ⟨rem, ?_, by omega⟩
  rw [hrem]
  cases exactLog2Nat w.length <;> simp

private def isTowerStep1 : OracleTerm :=
  .ite (.var 0) (.var 0)
    (.ite (.tailWord (.tailWord (.tailWord (.var 1))))
      (.ite (.tailWord (.tailWord (.tailWord (.tailWord (.var 1)))))
        (.constWord [])
        (.constWord [true]))
      (.constWord []))

private def isTowerStep2 : OracleTerm :=
  .ite (.var 0) (.var 1)
    (.ite (.tailWord (.tailWord (.tailWord (.tailWord (.var 1)))))
      (.call2 (.var 1) (.constWord []) log2ExactTerm)
      (.constWord []))

/-- `OracleTerm` deciding whether `|var 0| = towerLen k` for some `k : Nat`, returning `[true]`
if so and `[]` otherwise. -/
def isTowerTerm : OracleTerm :=
  .iter2 (.var 0) (.constWord []) (.var 0) isTowerStep1 isTowerStep2

private def isTowerNat (n : Nat) : Bool :=
  if n < 4 then false
  else if n = 4 then true
  else
    match exactLog2Nat n with
    | none => false
    | some k =>
        if k < n then isTowerNat k else false
termination_by n

private theorem isTowerNat_eq_true_iff : ∀ n : Nat, isTowerNat n = true ↔ ∃ k, n = towerLen k := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rw [isTowerNat]
      by_cases hlt : n < 4
      · simp only [hlt, ↓reduceIte, Bool.false_eq_true, false_iff]
        rintro ⟨k, rfl⟩; have := towerLen_ge_four k; omega
      · simp only [hlt, ↓reduceIte]
        by_cases h4 : n = 4
        · subst h4; simp only [↓reduceIte, true_iff]; exact ⟨0, rfl⟩
        · simp only [h4, ↓reduceIte]
          cases hlog : exactLog2Nat n with
          | none =>
              simp only [Bool.false_eq_true, false_iff]
              rintro ⟨k, rfl⟩
              cases k with
              | zero => exact h4 rfl
              | succ k' =>
                  have hsome := (exactLog2Nat_eq_some_iff (towerLen (k' + 1)) (towerLen k')).mpr rfl
                  rw [hlog] at hsome; cases hsome
          | some m =>
              have hn_pow : n = 2 ^ m := (exactLog2Nat_eq_some_iff n m).mp hlog
              have hm_lt : m < n := by rw [hn_pow]; exact Nat.lt_two_pow_self
              simp only [hm_lt, ↓reduceIte]
              rw [ih m hm_lt]
              constructor
              · rintro ⟨k', rfl⟩; exact ⟨k' + 1, hn_pow⟩
              · rintro ⟨k, hk⟩
                cases k with
                | zero => exact absurd hk h4
                | succ k' =>
                    have heq : 2 ^ m = 2 ^ towerLen k' := by rw [← hn_pow, hk]; rfl
                    exact ⟨k', Nat.pow_right_injective (by omega : 2 ≤ 2) heq⟩

private theorem evalIter2_isTower (A : Oracle) (env : List Word) (B : Nat) :
    ∀ (vc a1 a2 : Word) (tr0 : List Word) (fuel : Nat),
      a2.length ≤ B →
      (a1 = [true] ∨ (a1 = [] ∧ a2.length ≤ vc.length)) →
      ((24 * B + 40) * B + 40) * vc.length + 1 ≤ fuel →
      ∃ rem, evalIter2 A fuel env isTowerStep1 isTowerStep2 vc a1 a2 tr0 =
        some (if a1 = [true] ∨ isTowerNat a2.length = true then [true] else [], tr0, rem) ∧
        fuel - ((24 * B + 40) * B + 40) * vc.length ≤ rem := by
  intro vc
  induction vc with
  | nil =>
      intro a1 a2 tr0 fuel _ hinv _
      rcases hinv with rfl | ⟨rfl, hle⟩
      · exact ⟨fuel, by simp [evalIter2], by omega⟩
      · have ha2 : a2 = [] := by simpa using hle
        subst ha2
        have hnt : isTowerNat 0 = false := by rw [isTowerNat]; decide
        exact ⟨fuel, by simp [evalIter2, hnt], by omega⟩
  | cons b vc' ih =>
      intro a1 a2 tr0 fuel hB hinv hfuel
      let stepCost := (24 * B + 40) * B + 40
      have hsc_ge : 40 ≤ stepCost := by dsimp [stepCost]; omega
      have hfuel_ge : stepCost ≤ fuel := by
        have hmul : stepCost * (vc'.length + 1) + 1 ≤ fuel := by simpa [stepCost] using hfuel
        nlinarith
      rcases hinv with rfl | ⟨rfl, hle⟩
      · obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 8 := ⟨fuel - 8, by omega⟩
        have hstep : evalIter2 A (f + 8) env isTowerStep1 isTowerStep2 (b :: vc') [true] a2 tr0 =
            evalIter2 A (f + 1) env isTowerStep1 isTowerStep2 vc' [true] a2 tr0 := by
          simp [evalIter2, isTowerStep1, isTowerStep2, evalTerm]
        rw [hstep]
        have hf' : stepCost * vc'.length + 1 ≤ f + 1 := by
          have hmul : stepCost * (vc'.length + 1) + 1 ≤ f + 8 := by simpa [stepCost] using hfuel
          nlinarith
        obtain ⟨rem, hrem, hrem_le⟩ := ih [true] a2 tr0 (f + 1) hB (Or.inl rfl) hf'
        exact ⟨rem, by simpa using hrem,
          sub_mul_succ_le (by omega : f + 8 - stepCost ≤ f + 1) hrem_le⟩
      · by_cases hlt4 : a2.length < 4
        · have ht3 : a2.tail.tail.tail = [] := by
            rcases a2 with _ | ⟨_, _ | ⟨_, _ | ⟨_, rest3⟩⟩⟩
            · rfl
            · rfl
            · rfl
            · have : rest3 = [] := List.eq_nil_of_length_eq_zero (by simp at hlt4; omega)
              subst this; rfl
          obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 24 := ⟨fuel - 24, by omega⟩
          have hstep : evalIter2 A (f + 24) env isTowerStep1 isTowerStep2 (b :: vc') [] a2 tr0 =
              evalIter2 A (f + 6) env isTowerStep1 isTowerStep2 vc' [] [] tr0 := by
            simp [evalIter2, isTowerStep1, isTowerStep2, evalTerm, ht3]
          rw [hstep]
          have hf' : stepCost * vc'.length + 1 ≤ f + 6 := by
            have hmul : stepCost * (vc'.length + 1) + 1 ≤ f + 24 := by simpa [stepCost] using hfuel
            nlinarith
          obtain ⟨rem, hrem, hrem_le⟩ := ih [] [] tr0 (f + 6) (by simp)
            (Or.inr ⟨rfl, by simp⟩) hf'
          have hnt : isTowerNat a2.length = false := by rw [isTowerNat]; simp [hlt4]
          have hnt0 : isTowerNat 0 = false := by rw [isTowerNat]; decide
          exact ⟨rem, by simpa [hnt, hnt0] using hrem,
            sub_mul_succ_le (by omega : f + 24 - stepCost ≤ f + 6) hrem_le⟩
        · by_cases h4 : a2.length = 4
          · rcases a2 with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, rest4⟩⟩⟩⟩ <;> (try simp at h4)
            have hr4 : rest4 = [] := h4
            subst hr4
            obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 30 := ⟨fuel - 30, by omega⟩
            have hstep : evalIter2 A (f + 30) env isTowerStep1 isTowerStep2
                (b :: vc') [] [c1, c2, c3, c4] tr0 =
                evalIter2 A (f + 6) env isTowerStep1 isTowerStep2 vc' [true] [] tr0 := by
              simp [evalIter2, isTowerStep1, isTowerStep2, evalTerm]
            rw [hstep]
            have hf' : stepCost * vc'.length + 1 ≤ f + 6 := by
              have hmul : stepCost * (vc'.length + 1) + 1 ≤ f + 30 := by simpa [stepCost] using hfuel
              nlinarith
            obtain ⟨rem, hrem, hrem_le⟩ := ih [true] [] tr0 (f + 6) (by simp) (Or.inl rfl) hf'
            have ht4_true : isTowerNat 4 = true := by rw [isTowerNat]; decide
            exact ⟨rem, by simpa [ht4_true] using hrem,
              sub_mul_succ_le (by omega : f + 30 - stepCost ≤ f + 6) hrem_le⟩
          · have hge5 : 5 ≤ a2.length := by omega
            rcases a2 with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5, rest5⟩⟩⟩⟩⟩ <;>
              (try simp at hge5)
            let w : Word := c1 :: c2 :: c3 :: c4 :: c5 :: rest5
            have hw_B : w.length ≤ B := hB
            obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 26 := ⟨fuel - 26, by omega⟩
            have hlog_fuel : (24 * w.length + 40) * w.length + 10 ≤ f := by
              have h1 : (24 * w.length + 40) * w.length ≤ (24 * B + 40) * B :=
                Nat.mul_le_mul (by omega) hw_B
              nlinarith
            obtain ⟨r2, hr2, hr2_le⟩ := evalTerm_log2Exact A w f hlog_fuel
            have hr2_le_f : r2 ≤ f := evalTerm_rem_le hr2
            have hcall2 := evalTerm_call2_var1 A f [] w ((b :: vc') :: env) log2ExactTerm _ _ r2 hr2
            have hstep : evalIter2 A (f + 26) env isTowerStep1 isTowerStep2 (b :: vc') [] w tr0 =
                evalIter2 A r2 env isTowerStep1 isTowerStep2 vc' []
                  (match exactLog2Nat w.length with
                    | none => []
                    | some k => List.replicate k false) tr0 := by
              have h1 : evalTerm A (f + 25) ([] :: w :: (b :: vc') :: env) isTowerStep1 =
                  some ([], [], f + 11) := by
                simp [isTowerStep1, evalTerm, w]
              have h2 : evalTerm A (f + 11) ([] :: w :: (b :: vc') :: env) isTowerStep2 =
                  some (match exactLog2Nat w.length with
                    | none => []
                    | some k => List.replicate k false, [], r2) := by
                rw [isTowerStep2]
                have ht4 : evalTerm A (f + 8) ([] :: w :: (b :: vc') :: env)
                    (.tailWord (.tailWord (.tailWord (.tailWord (.var 1))))) =
                    some (c5 :: rest5, [], f + 3) := by
                  simp [evalTerm, w]
                have hite2 : evalTerm A (f + 9) ([] :: w :: (b :: vc') :: env)
                    (.ite (.tailWord (.tailWord (.tailWord (.tailWord (.var 1)))))
                      (.call2 (.var 1) (.constWord []) log2ExactTerm) (.constWord [])) =
                    some (match exactLog2Nat w.length with
                      | none => []
                      | some k => List.replicate k false, [], r2) := by
                  rw [evalTerm_ite_step ht4]
                  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hcall2,
                    List.nil_append, Nat.min_eq_left (by omega : r2 ≤ f + 3)]
                have hv0 : evalTerm A (f + 10) ([] :: w :: (b :: vc') :: env) (.var 0) =
                    some ([], [], f + 9) := by simp [evalTerm]
                rw [evalTerm_ite_step hv0]
                simp only [List.isEmpty_nil, ↓reduceIte, hite2, List.nil_append,
                  Nat.min_eq_left (by omega : r2 ≤ f + 9)]
              rw [evalIter2, h1]
              simp only [Nat.min_eq_left (by omega : f + 11 ≤ f + 25)]
              rw [h2]
              simp only [Nat.min_eq_left (by omega : r2 ≤ f + 11), List.append_nil]
            rw [hstep]
            have hr2_lb : f + 26 - stepCost ≤ r2 := by
              have h1 : (24 * w.length + 40) * w.length ≤ (24 * B + 40) * B :=
                Nat.mul_le_mul (by omega) hw_B
              dsimp only [stepCost]; omega
            have hr2_fuel : stepCost * vc'.length + 1 ≤ r2 := by
              have hmul : stepCost * (vc'.length + 1) + 1 ≤ f + 26 := by simpa [stepCost] using hfuel
              have hexp : stepCost * (vc'.length + 1) = stepCost * vc'.length + stepCost := by ring
              omega
            have hwlt4 : ¬ w.length < 4 := hlt4
            have hw4 : w.length ≠ 4 := h4
            cases hlog : exactLog2Nat w.length with
            | none =>
                obtain ⟨rem, hrem, hrem_le⟩ := ih [] [] tr0 r2 (by simp)
                  (Or.inr ⟨rfl, by simp⟩) hr2_fuel
                have hnt : isTowerNat w.length = false := by
                  rw [isTowerNat]; simp [hwlt4, hw4, hlog]
                have hnt0 : isTowerNat 0 = false := by rw [isTowerNat]; decide
                refine ⟨rem, ?_, sub_mul_succ_le hr2_lb hrem_le⟩
                change evalIter2 A r2 env isTowerStep1 isTowerStep2 vc' [] [] tr0 =
                  some (if [] = [true] ∨ isTowerNat w.length = true then [true] else [], tr0, rem)
                simpa [hnt, hnt0] using hrem
            | some k =>
                have hw_pow : w.length = 2 ^ k := (exactLog2Nat_eq_some_iff w.length k).mp hlog
                have hk_lt : k < w.length := by rw [hw_pow]; exact Nat.lt_two_pow_self
                have hk_le_vc : k ≤ vc'.length := by
                  have hle' : w.length ≤ vc'.length + 1 := by simpa [w] using hle
                  omega
                obtain ⟨rem, hrem, hrem_le⟩ := ih [] (List.replicate k false) tr0 r2
                  (by simp; omega) (Or.inr ⟨rfl, by simp [hk_le_vc]⟩) hr2_fuel
                have hnt : isTowerNat w.length = isTowerNat k := by
                  rw [isTowerNat]; simp [hwlt4, hw4, hlog, hk_lt]
                refine ⟨rem, ?_, sub_mul_succ_le hr2_lb hrem_le⟩
                change evalIter2 A r2 env isTowerStep1 isTowerStep2 vc' [] (List.replicate k false)
                    tr0 =
                  some (if [] = [true] ∨ isTowerNat w.length = true then [true] else [], tr0, rem)
                simpa [hnt] using hrem

/-- `isTowerTerm` decides `∃ k, x.length = towerLen k` in polynomial fuel and zero queries. -/
theorem evalTerm_isTower (A : Oracle) (x : Word) (fuel : Nat)
    (hfuel : ((24 * x.length + 40) * x.length + 40) * x.length + 10 ≤ fuel) :
    ∃ rem, evalTerm A fuel [x, []] isTowerTerm =
      some (if isTowerNat x.length = true then [true] else [], [], rem) ∧
      fuel - (((24 * x.length + 40) * x.length + 40) * x.length + 10) ≤ rem := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 4 := ⟨fuel - 4, by omega⟩
  have h1 : evalTerm A (f + 4) [x, []] isTowerTerm =
      evalIter2 A f [x, []] isTowerStep1 isTowerStep2 x [] x [] := by
    simp [isTowerTerm, evalTerm]
  rw [h1]
  obtain ⟨rem, hrem, hle⟩ := evalIter2_isTower A [x, []] x.length x [] x [] f
    (le_refl _) (Or.inr ⟨rfl, le_refl _⟩) (by omega)
  exact ⟨rem, by simpa using hrem, by omega⟩

private def blockAllFalseStep1 : OracleTerm :=
  .ite (.var 0)
    (.ite (.query (.consBit true (.var 1))) (.constWord []) (.constWord [true]))
    (.constWord [])

/-- `OracleTerm` checking that `X (blockQuery y j) = false` for all `j < x.length` given
`env = [x, y]`. -/
def blockAllFalseTerm : OracleTerm :=
  .iter2 (.var 0) (.constWord [true]) (.consBit true (.var 1))
    blockAllFalseStep1 (.consBit false (.var 1))

private theorem evalIter2_blockAllFalse (X : Oracle) (env : List Word) (y : Word) :
    ∀ (vc : Word) (j : Nat) (acc : Bool) (tr0 : List Word) (fuel : Nat),
      12 * vc.length + 1 ≤ fuel →
      ∃ tr rem, evalIter2 X fuel env blockAllFalseStep1 (.consBit false (.var 1))
          vc (if acc then [true] else []) (List.replicate j false ++ (true :: y)) tr0 =
        some (if acc && decide (∀ i < vc.length, X (blockQuery y (j + i)) = false)
          then [true] else [], tr, rem) ∧
        fuel - 12 * vc.length ≤ rem := by
  intro vc
  induction vc with
  | nil =>
      intro j acc tr0 fuel _
      refine ⟨tr0, fuel, ?_, by omega⟩
      cases acc <;> simp [evalIter2]
  | cons b vc' ih =>
      intro j acc tr0 fuel hfuel
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 12 := ⟨fuel - 12, by simp at hfuel; omega⟩
      cases acc with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
          have hstep : evalIter2 X (f + 12) env blockAllFalseStep1 (.consBit false (.var 1))
              (b :: vc') [] (List.replicate j false ++ (true :: y)) tr0 =
              evalIter2 X (f + 6) env blockAllFalseStep1 (.consBit false (.var 1))
                vc' [] (List.replicate (j + 1) false ++ (true :: y)) tr0 := by
            simp [evalIter2, blockAllFalseStep1, evalTerm, List.replicate_succ]
          rw [hstep]
          obtain ⟨tr, rem, hrem, hle⟩ := ih (j + 1) false tr0 (f + 6) (by simp at hfuel; omega)
          exact ⟨tr, rem, by simpa using hrem, by simp; omega⟩
      | true =>
          simp only [↓reduceIte, Bool.true_and]
          have hstep : evalIter2 X (f + 12) env blockAllFalseStep1 (.consBit false (.var 1))
              (b :: vc') [true] (List.replicate j false ++ (true :: y)) tr0 =
              evalIter2 X (f + 2) env blockAllFalseStep1 (.consBit false (.var 1))
                vc' (if (!X (blockQuery y j)) = true then [true] else [])
                (List.replicate (j + 1) false ++ (true :: y))
                (tr0 ++ [blockQuery y j]) := by
            have hq_eval : evalTerm X (f + 8)
                ([true] :: (List.replicate j false ++ true :: y) :: (b :: vc') :: env)
                (.query (.consBit true (.var 1))) =
                some (if X (blockQuery y j) then [true] else [], [blockQuery y j], f + 5) := by
              simp [evalTerm, blockQuery]
              rfl
            have hs1 : evalTerm X (f + 11)
                ([true] :: (List.replicate j false ++ true :: y) :: (b :: vc') :: env)
                blockAllFalseStep1 =
                some (if (!X (blockQuery y j)) = true then [true] else [], [blockQuery y j],
                  f + 4) := by
              rw [blockAllFalseStep1]
              have hv0 : evalTerm X (f + 10)
                  ([true] :: (List.replicate j false ++ true :: y) :: (b :: vc') :: env) (.var 0) =
                  some ([true], [], f + 9) := by simp [evalTerm]
              rw [evalTerm_ite_step hv0]
              simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.nil_append]
              rw [evalTerm_ite_step hq_eval]
              cases hq : X (blockQuery y j) <;> simp [evalTerm]
            rw [evalIter2, hs1]
            simp only [Nat.min_eq_left (by omega : f + 4 ≤ f + 11)]
            have hs2 : evalTerm X (f + 4)
                ([true] :: (List.replicate j false ++ true :: y) :: (b :: vc') :: env)
                (.consBit false (.var 1)) =
                some (List.replicate (j + 1) false ++ (true :: y), [], f + 2) := by
              simp [evalTerm, List.replicate_succ]
            rw [hs2]
            simp only [Nat.min_eq_left (by omega : f + 2 ≤ f + 4), List.append_nil]
          rw [hstep]
          obtain ⟨tr, rem, hrem, hle⟩ := ih (j + 1) (!X (blockQuery y j))
            (tr0 ++ [blockQuery y j]) (f + 2) (by simp at hfuel; omega)
          refine ⟨tr, rem, ?_, by simp; omega⟩
          rw [hrem]
          congr 2
          by_cases hnow : X (blockQuery y j) = false
          · simp only [hnow, Bool.not_false, Bool.true_and]
            have hiff : (∀ i < vc'.length, X (blockQuery y (j + 1 + i)) = false) ↔
                (∀ i < vc'.length + 1, X (blockQuery y (j + i)) = false) := by
              constructor
              · intro hall i hi
                cases i with
                | zero => simpa using hnow
                | succ i' =>
                    have h1 : j + (i' + 1) = j + 1 + i' := by omega
                    rw [h1]; exact hall i' (by omega)
              · intro hall i hi
                have h1 : j + 1 + i = j + (i + 1) := by omega
                rw [h1]; exact hall (i + 1) (by omega)
            simp only [List.length_cons]
            by_cases hrest : ∀ i < vc'.length, X (blockQuery y (j + 1 + i)) = false
            · have hrest2 := hiff.mp hrest
              simp only [decide_eq_true hrest, decide_eq_true hrest2, ↓reduceIte]
            · have hrest2 : ¬ ∀ i < vc'.length + 1, X (blockQuery y (j + i)) = false :=
                fun h => hrest (hiff.mpr h)
              simp only [decide_eq_false hrest, decide_eq_false hrest2, Bool.false_eq_true,
                ↓reduceIte]
          · have htrue : X (blockQuery y j) = true := Bool.eq_true_of_not_eq_false hnow
            have hnotall : ¬ ∀ i < vc'.length + 1, X (blockQuery y (j + i)) = false := by
              intro hall; have h0 := hall 0 (by omega); simp [htrue] at h0
            simp only [htrue, Bool.not_true, Bool.false_and, List.length_cons, hnotall,
              decide_false, Bool.false_eq_true, ↓reduceIte]

/-- Concrete syntactic `NPOracleProg` verifying membership in `L_Kurtz X` for every oracle `X`. -/
def L_Kurtz_npProg : NPOracleProg where
  body :=
    .ite (.call2 (.var 0) (.constWord []) mkAllTrueTerm)
      (.ite (.call2 (.var 0) (.constWord []) isTowerTerm)
        (.ite (.eqWord (.repFalse ⟨1, 1⟩ (.var 0)) (.repFalse ⟨1, 1⟩ (.var 1)))
          blockAllFalseTerm
          (.constWord []))
        (.constWord []))
      (.constWord [])
  clock := ⟨100, 3⟩
  witBound := ⟨1, 1⟩

private theorem evalTerm_L_Kurtz_body (X : Oracle) (x w : Word)
    (hwlen : w.length ≤ L_Kurtz_npProg.witBound.eval x.length) :
    ∃ tr rem, evalTerm X (L_Kurtz_npProg.clock.eval x.length) [x, w] L_Kurtz_npProg.body =
      some (if x = List.replicate x.length true ∧ isTowerNat x.length = true ∧
        w.length = x.length ∧ ∀ j < x.length, X (blockQuery w j) = false
        then [true] else [], tr, rem) := by
  have hw : w.length ≤ x.length + 2 := by
    simpa [L_Kurtz_npProg, PolyBound.eval] using hwlen
  have hclock_eq : L_Kurtz_npProg.clock.eval x.length = 100 * (x.length + 1) ^ 3 + 100 := rfl
  have hfuel : ((24 * x.length + 40) * x.length + 40) * x.length + 24 * x.length +
      2 * w.length + 80 ≤ L_Kurtz_npProg.clock.eval x.length := by
    rw [hclock_eq]
    have h1 : (x.length + 1) ^ 3 = x.length ^ 3 + 3 * x.length ^ 2 + 3 * x.length + 1 := by ring
    rw [h1]; nlinarith
  obtain ⟨f1, hf1⟩ : ∃ f1, L_Kurtz_npProg.clock.eval x.length = f1 + 4 := ⟨_, by omega⟩
  rw [hf1, L_Kurtz_npProg]
  obtain ⟨r1, hr1, hr1_le⟩ := evalTerm_mkAllTrue X x f1 (by omega)
  have hcall1 := evalTerm_call2_var0 X f1 x w mkAllTrueTerm _ _ r1 hr1
  rw [evalTerm_ite_step hcall1]
  simp only [List.nil_append]
  by_cases hall : x = List.replicate x.length true
  · rw [ite_eq_left_iff.mpr (fun h => absurd hall h)]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨g1, hg1⟩ : ∃ g1, r1 = g1 + 4 := ⟨r1 - 4, by omega⟩
    obtain ⟨r2, hr2, hr2_le⟩ := evalTerm_isTower X x g1 (by omega)
    have hcall2 := evalTerm_call2_var0 X g1 x w isTowerTerm _ _ r2 hr2
    rw [hg1, evalTerm_ite_step hcall2]
    simp only [List.nil_append]
    by_cases htow : isTowerNat x.length = true
    · rw [ite_eq_left_iff.mpr (fun h => absurd htow h)]
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      have hr2_ge : x.length + w.length + 13 ≤ r2 := by omega
      obtain ⟨h0, hh0⟩ : ∃ h0, r2 = h0 + (x.length + w.length + 13) :=
        ⟨r2 - (x.length + w.length + 13), by omega⟩
      have heq_step : evalTerm X (h0 + (x.length + w.length + 12)) [x, w]
          (.eqWord (.repFalse ⟨1, 1⟩ (.var 0)) (.repFalse ⟨1, 1⟩ (.var 1))) =
          some (if List.replicate (x.length + 2) false == List.replicate (w.length + 2) false
            then [true] else [], [], h0 + 1) := by
        have hx_ev : (⟨1, 1⟩ : PolyBound).eval x.length = x.length + 2 := by
          simp [PolyBound.eval]
        have hw_ev : (⟨1, 1⟩ : PolyBound).eval w.length = w.length + 2 := by
          simp [PolyBound.eval]
        have he1 : evalTerm X (h0 + (x.length + w.length + 11)) [x, w]
            (.repFalse ⟨1, 1⟩ (.var 0)) =
            some (List.replicate (x.length + 2) false, [], h0 + w.length + 6) := by
          have hs : h0 + (x.length + w.length + 11) = (h0 + (x.length + w.length + 9)) + 2 := by
            omega
          rw [hs]
          simp only [evalTerm, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
            hx_ev]
          have hmin1 : min (h0 + (x.length + w.length + 9)) (h0 + (x.length + w.length + 9) + 1) =
              h0 + (x.length + w.length + 9) := Nat.min_eq_left (by omega)
          rw [hmin1]
          have hle1 : x.length + 2 + 1 ≤ h0 + (x.length + w.length + 9) := by omega
          simp only [hle1, ↓reduceIte]
          have hsub1 : h0 + (x.length + w.length + 9) - (x.length + 2 + 1) = h0 + w.length + 6 := by
            omega
          rw [hsub1]
        have he2 : evalTerm X (h0 + w.length + 6) [x, w]
            (.repFalse ⟨1, 1⟩ (.var 1)) =
            some (List.replicate (w.length + 2) false, [], h0 + 1) := by
          have hs : h0 + w.length + 6 = (h0 + w.length + 4) + 2 := by omega
          rw [hs]
          simp only [evalTerm, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
            List.getElem?_cons_zero, Option.getD_some, hw_ev]
          have hmin2 : min (h0 + w.length + 4) (h0 + w.length + 4 + 1) =
              h0 + w.length + 4 := Nat.min_eq_left (by omega)
          rw [hmin2]
          have hle2 : w.length + 2 + 1 ≤ h0 + w.length + 4 := by omega
          simp only [hle2, ↓reduceIte]
          have hsub2 : h0 + w.length + 4 - (w.length + 2 + 1) = h0 + 1 := by omega
          rw [hsub2]
        have hu : h0 + (x.length + w.length + 12) = (h0 + (x.length + w.length + 11)) + 1 := by
          omega
        rw [hu, evalTerm, he1]
        simp only [Nat.min_eq_left (by omega : h0 + w.length + 6 ≤ h0 + (x.length + w.length + 11))]
        rw [he2]
        simp only [List.append_nil, Nat.min_eq_left (by omega : h0 + 1 ≤ h0 + w.length + 6)]
      have hh0' : h0 + (x.length + w.length + 13) = (h0 + (x.length + w.length + 12)) + 1 := by
        omega
      rw [hh0, hh0', evalTerm_ite_step heq_step]
      simp only [List.nil_append]
      by_cases hlen : w.length = x.length
      · have hrep_eq :
            (List.replicate (x.length + 2) false == List.replicate (w.length + 2) false) = true := by
          rw [hlen]; exact beq_self_eq_true _
        simp only [hrep_eq, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true]
        obtain ⟨k0, hk0⟩ : ∃ k0, h0 + 1 = k0 + 5 := ⟨h0 - 4, by omega⟩
        rw [hk0]
        have hblk : evalTerm X (k0 + 5) [x, w] blockAllFalseTerm =
            evalIter2 X k0 [x, w] blockAllFalseStep1 (.consBit false (.var 1))
              x [true] (true :: w) [] := by
          simp [blockAllFalseTerm, evalTerm]
        rw [hblk]
        obtain ⟨tr, rem, hrem, _⟩ :=
          evalIter2_blockAllFalse X [x, w] w x 0 true [] k0 (by omega)
        have hrem' : evalIter2 X k0 [x, w] blockAllFalseStep1 (.consBit false (.var 1))
            x [true] (true :: w) [] =
            some (if decide (∀ i < x.length, X (blockQuery w i) = false) then [true] else [],
              tr, rem) := by
          simpa using hrem
        rw [hrem']
        dsimp only
        by_cases hbf : ∀ j < x.length, X (blockQuery w j) = false
        · refine ⟨tr, ?_, ?_⟩
          swap
          · simp only [decide_eq_true hbf, ↓reduceIte]
            rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hall, htow, hlen, hbf⟩ h)]
        · refine ⟨tr, ?_, ?_⟩
          swap
          · simp only [decide_eq_false hbf, Bool.false_eq_true, ↓reduceIte]
            rw [ite_eq_right_iff.mpr (fun h => absurd h.2.2.2 hbf)]
      · have hrep_ne :
            (List.replicate (x.length + 2) false == List.replicate (w.length + 2) false) = false := by
          rw [beq_eq_false_iff_ne]
          intro heq; have := congrArg List.length heq; simp at this; omega
        simp only [hrep_ne, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil]
        rw [evalTerm]
        dsimp only
        refine ⟨[], ?_, ?_⟩
        swap
        · rw [ite_eq_right_iff.mpr (fun h => absurd h.2.2.1 hlen)]
    · obtain ⟨r2', hr2'⟩ : ∃ r2', r2 = r2' + 1 := ⟨r2 - 1, by omega⟩
      rw [ite_eq_right_iff.mpr (fun h => absurd h htow)]
      simp only [List.isEmpty_nil, ↓reduceIte]
      rw [hr2', evalTerm]
      dsimp only
      refine ⟨[], ?_, ?_⟩
      swap
      · rw [ite_eq_right_iff.mpr (fun h => absurd h.2.1 htow)]
  · obtain ⟨r1', hr1'⟩ : ∃ r1', r1 = r1' + 1 := ⟨r1 - 1, by omega⟩
    rw [ite_eq_right_iff.mpr (fun h => absurd h hall)]
    simp only [List.isEmpty_nil, ↓reduceIte]
    rw [hr1', evalTerm]
    dsimp only
    refine ⟨[], ?_, ?_⟩
    swap
    · rw [ite_eq_right_iff.mpr (fun h => absurd h.1 hall)]

/-- `L_Kurtz X` belongs to `NP^X` for every oracle `X`. -/
theorem L_Kurtz_in_NP (X : Oracle) : InNP X (L_Kurtz X) := by
  refine ⟨L_Kurtz_npProg, ?_, ?_⟩
  · intro x w hwlen
    obtain ⟨tr, rem, h⟩ := evalTerm_L_Kurtz_body X x w hwlen
    exact ⟨_, tr, rem, h⟩
  · intro x
    unfold NPOracleProg.accepts NPOracleProg.verify L_Kurtz
    constructor
    · rintro ⟨⟨k, rfl⟩, y, hylen, hbf⟩
      have hwlen : y.length ≤ L_Kurtz_npProg.witBound.eval
          (List.replicate (towerLen k) true).length := by
        simp only [L_Kurtz_npProg, PolyBound.eval, pow_one, hylen, List.length_replicate]
        omega
      refine ⟨y, hwlen, ?_⟩
      obtain ⟨tr, rem, hev⟩ := evalTerm_L_Kurtz_body X (List.replicate (towerLen k) true) y hwlen
      have htow : isTowerNat (towerLen k) = true := (isTowerNat_eq_true_iff _).mpr ⟨k, rfl⟩
      rw [hev]
      simp only [List.length_replicate] at hylen hbf ⊢
      rw [ite_eq_left_iff.mpr (fun h => absurd ⟨trivial, htow, hylen, hbf⟩ h)]
      rfl
    · rintro ⟨y, hwlen, hacc⟩
      obtain ⟨tr, rem, hev⟩ := evalTerm_L_Kurtz_body X x y hwlen
      rw [hev] at hacc
      dsimp only at hacc
      split at hacc
      · rename_i hcond
        rcases hcond with ⟨hall, htow, hylen, hbf⟩
        obtain ⟨k, hk⟩ := (isTowerNat_eq_true_iff x.length).mp htow
        exact ⟨⟨k, by rw [← hk]; exact hall⟩, y, hylen, hbf⟩
      · simp at hacc

/-- `coL_Kurtz X` belongs to `co-NP^X` for every oracle `X`. -/
theorem coL_Kurtz_in_CoNP (X : Oracle) : InCoNP X (coL_Kurtz X) := by
  unfold InCoNP coL_Kurtz
  have heq : (fun x => ¬ ¬ L_Kurtz X x) = L_Kurtz X := by
    funext x; exact propext not_not
  rw [heq]
  exact L_Kurtz_in_NP X

/-- Bernoulli's inequality over `ℚ`: `1 + m * x ≤ (1 + x) ^ m` for `0 ≤ x`. -/
theorem one_add_mul_le_pow (x : ℚ) (hx : 0 ≤ x) :
    ∀ m : Nat, 1 + (m : ℚ) * x ≤ (1 + x) ^ m
  | 0 => by simp
  | m + 1 => by
      have ih := one_add_mul_le_pow x hx m
      have hm : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
      have hsq : (0 : ℚ) ≤ (m : ℚ) * x * x := by positivity
      rw [pow_succ]
      push_cast
      nlinarith

/-- Sub-Bernoulli inequality over `ℚ`: `1 - m * x ≤ (1 - x) ^ m` for `0 ≤ x ≤ 1`. -/
theorem one_sub_mul_le_pow (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ m : Nat, 1 - (m : ℚ) * x ≤ (1 - x) ^ m
  | 0 => by simp
  | m + 1 => by
      have ih := one_sub_mul_le_pow x hx0 hx1 m
      have h1x : 0 ≤ 1 - x := by linarith
      have hm : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
      have hsq : (0 : ℚ) ≤ (m : ℚ) * x * x := by positivity
      rw [pow_succ]
      push_cast
      nlinarith

/-- For every `m ≥ 2`, `((m - 1 : ℚ) / m) ^ m ≤ 1 / 2`. -/
theorem one_sub_inv_pow_le_half (m : Nat) (hm : 2 ≤ m) :
    (((m : ℚ) - 1) / (m : ℚ)) ^ m ≤ 1 / 2 := by
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
  have h1 : (((m : ℚ) - 1) / (m : ℚ)) * (1 + 1 / (m : ℚ)) ≤ 1 := by
    have hmul : (((m : ℚ) - 1) / (m : ℚ)) * (1 + 1 / (m : ℚ)) =
        1 - 1 / ((m : ℚ) * (m : ℚ)) := by
      field_simp; ring
    rw [hmul]
    have hpos : (0 : ℚ) ≤ 1 / ((m : ℚ) * (m : ℚ)) := by positivity
    linarith
  have hpow : ((((m : ℚ) - 1) / (m : ℚ)) ^ m) * ((1 + 1 / (m : ℚ)) ^ m) ≤ 1 := by
    rw [← mul_pow]
    have hnn : 0 ≤ (((m : ℚ) - 1) / (m : ℚ)) * (1 + 1 / (m : ℚ)) := by
      have hm1 : (0 : ℚ) ≤ (m : ℚ) - 1 := by
        have : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast (by omega : 1 ≤ m)
        linarith
      positivity
    exact le_trans (pow_le_pow_left₀ hnn h1 m) (by simp)
  have hbern : (2 : ℚ) ≤ (1 + 1 / (m : ℚ)) ^ m := by
    have hb := one_add_mul_le_pow (1 / (m : ℚ)) (by positivity) m
    have hsimp : (m : ℚ) * (1 / (m : ℚ)) = 1 := by field_simp
    linarith
  have hnn_lhs : 0 ≤ (((m : ℚ) - 1) / (m : ℚ)) ^ m := by
    have hm1 : (0 : ℚ) ≤ (m : ℚ) - 1 := by
      have : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast (by omega : 1 ≤ m)
      linarith
    positivity
  nlinarith

/-- For every `n ≥ 1`, `1 / 4 ≤ ((2 ^ n - 1 : ℚ) / 2 ^ n) ^ (2 ^ n)`. -/
theorem one_sub_inv_two_pow_ge_quarter (n : Nat) (hn : 1 ≤ n) :
    (1 / 4 : ℚ) ≤ (((2 ^ n : ℚ) - 1) / (2 ^ n : ℚ)) ^ (2 ^ n) := by
  let h : Nat := 2 ^ (n - 1)
  have h2n : 2 ^ n = 2 * h := by
    have : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    conv_lhs => rw [this, pow_succ]
    dsimp only [h]; ring
  have hpos : (0 : ℚ) < (2 ^ n : ℚ) := by positivity
  have hx : 1 - (1 / (2 ^ n : ℚ)) = ((2 ^ n : ℚ) - 1) / (2 ^ n : ℚ) := by field_simp
  have hbern := one_sub_mul_le_pow (1 / (2 ^ n : ℚ)) (by positivity)
    (by
      have hge1 : (1 : ℚ) ≤ (2 ^ n : ℚ) := by
        exact_mod_cast (Nat.one_le_pow n 2 (by omega))
      exact (div_le_one hpos).mpr hge1) h
  have hh_half : (h : ℚ) * (1 / (2 ^ n : ℚ)) = 1 / 2 := by
    have h2nQ : (2 ^ n : ℚ) = 2 * (h : ℚ) := by exact_mod_cast h2n
    rw [h2nQ]
    have hhpos : (0 : ℚ) < (h : ℚ) := by exact_mod_cast (Nat.two_pow_pos (n - 1))
    field_simp
  have hhalf : (1 / 2 : ℚ) ≤ (((2 ^ n : ℚ) - 1) / (2 ^ n : ℚ)) ^ h := by
    rw [← hx]; linarith
  have hsq : (1 / 4 : ℚ) ≤ ((((2 ^ n : ℚ) - 1) / (2 ^ n : ℚ)) ^ h) ^ 2 := by nlinarith
  rw [← pow_mul] at hsq
  have hm : h * 2 = 2 ^ n := by omega
  rwa [hm] at hsq

/-- Exact coordinate-counting lemma: if a predicate `P` on `Fin N → Bool` depends only on
coordinates outside a disjoint embedding `I : Fin m ↪ Fin N`, then restricting those `m`
coordinates to satisfy a non-all-false condition multiplies the cardinality by `2 ^ m - 1`
(scaling by `(2 ^ m - 1) / 2 ^ m`). -/
theorem card_filter_avoid_all_false {N m : Nat} (I : Fin m ↪ Fin N)
    (P : (Fin N → Bool) → Bool)
    (hP_indep : ∀ f₁ f₂ : Fin N → Bool, (∀ j, (∀ k, j ≠ I k) → f₁ j = f₂ j) → P f₁ = P f₂) :
    (Finset.univ.filter (fun f : Fin N → Bool =>
      P f && decide (∃ k : Fin m, f (I k) = true))).card * 2 ^ m =
    (Finset.univ.filter (fun f : Fin N → Bool => P f)).card * (2 ^ m - 1) := by
  let S := Finset.univ.filter (fun f : Fin N → Bool => P f)
  let Aset := Finset.univ.filter (fun f : Fin N → Bool =>
    P f && decide (∀ k : Fin m, f (I k) = false))
  let Bset := Finset.univ.filter (fun f : Fin N → Bool =>
    P f && decide (∃ k : Fin m, f (I k) = true))
  have hdisj : Disjoint Aset Bset := by
    rw [Finset.disjoint_left]
    intro f hfA hfB
    simp only [Aset, Bset, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.and_eq_true, decide_eq_true_eq] at hfA hfB
    rcases hfB.2 with ⟨k, hk⟩
    have := hfA.2 k
    simp [hk] at this
  have hunion : Aset ∪ Bset = S := by
    ext f
    simp only [Aset, Bset, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hall : ∀ k : Fin m, f (I k) = false
      · exact Or.inl ⟨h, hall⟩
      · push Not at hall
        rcases hall with ⟨k, hk⟩
        exact Or.inr ⟨h, k, Bool.eq_true_of_not_eq_false hk⟩
  have hsum : Aset.card + Bset.card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hA := card_filter_free_coords I P
    (fun f g hfg => hP_indep f g (fun j hj => hfg j (fun k h => hj k h.symm)))
    (fun _ _ => false) (fun _ _ _ => rfl)
  have hA_eq : Aset.card * 2 ^ m = S.card := hA
  have h2m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
  have hmul : Bset.card * 2 ^ m + Aset.card * 2 ^ m = S.card * 2 ^ m := by
    rw [← Nat.add_mul, Nat.add_comm, hsum]
  rw [hA_eq] at hmul
  have hsub : S.card * (2 ^ m - 1) + S.card = S.card * 2 ^ m := by
    calc S.card * (2 ^ m - 1) + S.card = S.card * (2 ^ m - 1) + S.card * 1 := by ring
      _ = S.card * (2 ^ m - 1 + 1) := (Nat.mul_add _ _ _).symm
      _ = S.card * 2 ^ m := by rw [Nat.sub_add_cancel h2m]
  exact Nat.add_right_cancel (hmul.trans hsub.symm)

/-- Iterated block avoidance over `r` disjoint `m`-bit blocks: requiring each of `r` disjoint
`m`-bit blocks to avoid all-false multiplies the cardinality of an independent predicate by
`(2 ^ m - 1) ^ r / (2 ^ m) ^ r`. -/
theorem card_filter_avoid_blocks {N m : Nat} :
    ∀ (r : Nat) (I : Fin r × Fin m ↪ Fin N)
      (P : (Fin N → Bool) → Bool)
      (_hP_indep : ∀ f₁ f₂ : Fin N → Bool,
        (∀ j, (∀ p : Fin r × Fin m, j ≠ I p) → f₁ j = f₂ j) → P f₁ = P f₂),
      (Finset.univ.filter (fun f : Fin N → Bool =>
        P f && decide (∀ i : Fin r, ∃ k : Fin m, f (I (i, k)) = true))).card * (2 ^ m) ^ r =
      (Finset.univ.filter (fun f : Fin N → Bool => P f)).card * (2 ^ m - 1) ^ r
  | 0, _, P, _ => by
      simp
  | r + 1, I, P, hP_indep => by
      let I_init : Fin r × Fin m ↪ Fin N :=
        ⟨fun p => I (p.1.castSucc, p.2), by
          intro p₁ p₂ h
          have h' := Prod.mk.inj (I.injective h)
          exact Prod.ext (Fin.castSucc_injective r h'.1) h'.2⟩
      let I_last : Fin m ↪ Fin N :=
        ⟨fun k => I (Fin.last r, k), by
          intro k₁ k₂ h
          exact congrArg Prod.snd (I.injective h)⟩
      let P' : (Fin N → Bool) → Bool := fun f =>
        P f && decide (∀ i : Fin r, ∃ k : Fin m, f (I_init (i, k)) = true)
      have hP'_indep : ∀ f₁ f₂ : Fin N → Bool,
          (∀ j, (∀ k : Fin m, j ≠ I_last k) → f₁ j = f₂ j) → P' f₁ = P' f₂ := by
        intro f₁ f₂ hfg
        have hP_eq : P f₁ = P f₂ := hP_indep f₁ f₂ (fun j hj => hfg j (fun k => hj (Fin.last r, k)))
        have hdec : (∀ i : Fin r, ∃ k : Fin m, f₁ (I_init (i, k)) = true) ↔
            (∀ i : Fin r, ∃ k : Fin m, f₂ (I_init (i, k)) = true) := by
          constructor <;> intro h i <;> rcases h i with ⟨k, hk⟩ <;> refine ⟨k, ?_⟩
          · rw [← hfg (I_init (i, k)) (fun k' hEq => by
              have h1 := congrArg Prod.fst (I.injective hEq)
              exact Fin.castSucc_ne_last i h1)]
            exact hk
          · rw [hfg (I_init (i, k)) (fun k' hEq => by
              have h1 := congrArg Prod.fst (I.injective hEq)
              exact Fin.castSucc_ne_last i h1)]
            exact hk
        simp only [P', hP_eq]
        congr 1
        exact propext hdec |> fun heq => by simp [heq]
      have hstep := card_filter_avoid_all_false I_last P' hP'_indep
      have hfilt_eq : Finset.univ.filter (fun f : Fin N → Bool =>
            P' f && decide (∃ k : Fin m, f (I_last k) = true)) =
          Finset.univ.filter (fun f : Fin N → Bool =>
            P f && decide (∀ i : Fin (r + 1), ∃ k : Fin m, f (I (i, k)) = true)) := by
        ext f
        simp only [P', I_init, I_last, Finset.mem_filter, Finset.mem_univ, true_and,
          Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨hP, hinit⟩, hlast⟩
          refine ⟨hP, fun i => Fin.lastCases hlast hinit i⟩
        · rintro ⟨hP, hall⟩
          exact ⟨⟨hP, fun i => hall i.castSucc⟩, hall (Fin.last r)⟩
      rw [hfilt_eq] at hstep
      have hih := card_filter_avoid_blocks r I_init P
        (fun f₁ f₂ hfg => hP_indep f₁ f₂ (fun j hj => hfg j (fun p => hj (p.1.castSucc, p.2))))
      have hih' : (Finset.univ.filter (fun f : Fin N → Bool => P' f)).card * (2 ^ m) ^ r =
          (Finset.univ.filter (fun f : Fin N → Bool => P f)).card * (2 ^ m - 1) ^ r := hih
      rw [pow_succ, pow_succ]
      calc (Finset.univ.filter (fun f : Fin N → Bool =>
              P f && decide (∀ i : Fin (r + 1), ∃ k : Fin m, f (I (i, k)) = true))).card *
              ((2 ^ m) ^ r * 2 ^ m)
          = ((Finset.univ.filter (fun f : Fin N → Bool =>
              P f && decide (∀ i : Fin (r + 1), ∃ k : Fin m, f (I (i, k)) = true))).card *
              2 ^ m) * (2 ^ m) ^ r := by ring
        _ = ((Finset.univ.filter (fun f : Fin N → Bool => P' f)).card * (2 ^ m - 1)) *
              (2 ^ m) ^ r := by rw [hstep]
        _ = ((Finset.univ.filter (fun f : Fin N → Bool => P' f)).card * (2 ^ m) ^ r) *
              (2 ^ m - 1) := by ring
        _ = ((Finset.univ.filter (fun f : Fin N → Bool => P f)).card * (2 ^ m - 1) ^ r) *
              (2 ^ m - 1) := by rw [hih']
        _ = (Finset.univ.filter (fun f : Fin N → Bool => P f)).card *
              ((2 ^ m - 1) ^ r * (2 ^ m - 1)) := by ring

/-- Canonical bijection between `Fin (2 ^ n)` and binary words of length `n`. -/
def wordOfFin (n : Nat) (i : Fin (2 ^ n)) : Word :=
  List.ofFn (fun j : Fin n => Nat.testBit i.val j.val)

/-- `wordOfFin n i` has length `n`. -/
theorem wordOfFin_length (n : Nat) (i : Fin (2 ^ n)) : (wordOfFin n i).length = n := by
  simp [wordOfFin]

/-- `wordOfFin n` is injective on `Fin (2 ^ n)`. -/
theorem wordOfFin_injective (n : Nat) : Function.Injective (wordOfFin n) := by
  intro i₁ i₂ h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · have hget := congrArg (fun w => w[k]?) h
    simp only [wordOfFin, List.getElem?_ofFn, hk, ↓reduceDIte, Option.some.injEq] at hget
    exact hget
  · have h1 : Nat.testBit i₁.val k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le i₁.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
    have h2 : Nat.testBit i₂.val k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le i₂.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [h1, h2]

/-- Every word of length `n` equals `wordOfFin n i` for some `i : Fin (2 ^ n)`. -/
theorem exists_wordOfFin (w : Word) : ∃ i : Fin (2 ^ w.length), wordOfFin w.length i = w := by
  let rec aux : ∀ (l : Word), ∃ v : Nat, v < 2 ^ l.length ∧
      ∀ j : Fin l.length, Nat.testBit v j.val = l[j.val]
    | [] => ⟨0, by simp, fun j => Fin.elim0 j⟩
    | b :: rest => by
        obtain ⟨v, hv, hbits⟩ := aux rest
        refine ⟨2 * v + (if b then 1 else 0), ?_, ?_⟩
        · simp only [List.length_cons, pow_succ]
          cases b <;> simp <;> omega
        · rintro ⟨j, hj⟩
          cases j with
          | zero =>
              cases b <;> simp [Nat.testBit_zero]
          | succ j' =>
              have hj' : j' < rest.length := by simp at hj; omega
              have hbit : Nat.testBit (2 * v + if b then 1 else 0) (j' + 1) = Nat.testBit v j' := by
                cases b
                · simp [Nat.testBit_succ]
                · simp only [↓reduceIte, Nat.testBit_succ]
                  have : (2 * v + 1) / 2 = v := by omega
                  rw [this]
              rw [hbit]
              exact hbits ⟨j', hj'⟩
  obtain ⟨v, hv, hbits⟩ := aux w
  refine ⟨⟨v, hv⟩, ?_⟩
  apply List.ext_getElem (by simp [wordOfFin])
  intro k hk1 hk2
  simp only [wordOfFin, List.getElem_ofFn]
  exact hbits ⟨k, hk2⟩

end PNP.Kurtz83BiImmunityAndSplittingCore
