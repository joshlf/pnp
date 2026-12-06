/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.GPWQueryToCommLiftingTheorem
import PNP.SemiMonotoneKRWComposition
import PNP.KRWMonotoneVsNonMonotoneBarrier
import PNP.RazMcKenzieLiftingTheorem

/-!
# Lifting-Based Monotone and Semi-Monotone KRW Composition (`dRMNPR` / `KW^+`)

This module formalizes the query-to-communication lifting approach to monotone and
semi-monotone Karchmer–Wigderson (`KRW`) composition theorems due to de Rezende, Meir,
Nordström, Pitassi, and Robere (*FOCS 2020*, `doi:10.1109/focs46700.2020.00013`;
*Comput. Complex.* 2024, `doi:10.1007/s00037-024-00250-7`, `arXiv:2007.02740`).

## Main Results

1. **Exact Deterministic Query Composition and Direct-Sum Laws (`Section 1`):**
   - Defines partial restrictions `PartialAssign n`, exact minimum restricted decision-tree
     depth `minDTDepthRestr`, and exact minimum relation decision-tree depth `minRelDTDepthRestr`.
   - Proves the exact multiplicative query-composition identity
     `dtDepth_blockComp_eq : minDTDepth (blockComp f g) = minDTDepth f * minDTDepth g`
     for arbitrary Boolean functions `f : Assignment m → Bool` and `g : Assignment k → Bool`
     via an adversary potential invariant.
   - Proves the exact additive query direct-sum identity
     `dtDepth_relDirectSum_eq : minRelDTDepth (relDirectSum R₁ R₂) = minRelDTDepth R₁ + minRelDTDepth R₂`
     for arbitrary total search relations `R₁`, `R₂`.
2. **GPW-Lifted Block-Composition and Direct-Sum Communication Bounds (`Section 2`):**
   - Combines the exact query composition and direct-sum identities with
     `GPWQueryToCommLiftingTheorem` (`gpw_lifting_bool_fn`, `gpw_lifting_rel`) to prove
     two-sided lifted communication bounds:
     `drmnpr_lifted_blockComp_cc_lb`, `drmnpr_lifted_blockComp_cc_ub`,
     `drmnpr_lifted_directSum_cc_lb`, and `drmnpr_lifted_directSum_cc_ub`.
3. **Monotone `KW^+` Lifting Reduction and Semi-Monotone KRW Bridge (`Section 3`):**
   - Defines the lifted monotone `KW^+` composition game (`kwPlusCompRel`, `SolvesKWPlusComp`)
     combining an outer monotone Karchmer–Wigderson relation with an inner indexing-lifted
     search relation, proving zero-bit projections and additive lifting lower bounds
     (`drmnpr_monotone_kw_lifting_composition`, `drmnpr_semi_monotone_lifting_krw`,
     `drmnpr_pyrGen_semi_monotone_depth_lb`).
4. **Choice-Free Sharpness Witnesses (`Section 4`):**
   - Verifies exact query composition (`OR₂ ⋄ AND₂`) and query direct-sum (`OR₂ × AND₂`)
     witnesses purely by finite computation without classical choice.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.DRMNPRMonotoneLiftingKRWCore

open PNP.FiniteSearch (Assignment)
open PNP.DeterministicQueryLiftingCore
open PNP.GPWQueryToCommLiftingTheorem
open PNP.KRWBlockCompositionCore
open PNP.KRWMonotoneVsNonMonotoneBarrier
open PNP.SemiMonotoneKRWComposition
open PNP.MonotoneKWAndRazborovBarrier (KWProtocol MonoFormula cliqueAssign coloringAssign)
open PNP.MonotoneNCHierarchyCore (pyrGenVars pyrGenEval)
open PNP.TreeCPDensityCore (XDom YDom tri tri_pos)
open PNP.RazMcKenzieLiftingTheorem (razMcKenzie_kw_pyrGen_depth_lb)

/-! ## Section 1: Exact Query Composition and Direct-Sum Identities -/

/-- Partial Boolean assignment over `n` coordinates (`none` denotes an unqueried bit). -/
abbrev PartialAssign (n : Nat) := Fin n → Option Bool

/-- Empty partial assignment leaving all `n` coordinates unqueried. -/
def emptyPartial (n : Nat) : PartialAssign n := fun _ => none

/-- Consistency predicate: total assignment `x` extends partial assignment `ρ`. -/
def ExtendsPartial {n : Nat} (x : Assignment n) (ρ : PartialAssign n) : Prop :=
  ∀ i : Fin n, ∀ b : Bool, ρ i = some b → x i = b

/-- Update a partial assignment `ρ` at coordinate `i` with value `b`. -/
def updatePartial {n : Nat} (ρ : PartialAssign n) (i : Fin n) (b : Bool) : PartialAssign n :=
  fun j => if j = i then some b else ρ j

/-- Every assignment `x` extends `emptyPartial n`. -/
theorem extendsPartial_empty {n : Nat} (x : Assignment n) : ExtendsPartial x (emptyPartial n) := by
  intro _ _ h
  simp [emptyPartial] at h

/-- Updating an already-matching coordinate preserves `ExtendsPartial`. -/
theorem extendsPartial_update_iff {n : Nat} {x : Assignment n} {ρ : PartialAssign n}
    {i : Fin n} {b : Bool} (hnone : ρ i = none) :
    ExtendsPartial x (updatePartial ρ i b) ↔ ExtendsPartial x ρ ∧ x i = b := by
  constructor
  · intro h
    refine ⟨fun j c hj => h j c ?_, h i b (by simp [updatePartial])⟩
    by_cases hji : j = i
    · subst hji; rw [hnone] at hj; cases hj
    · simpa [updatePartial, hji] using hj
  · rintro ⟨hρ, hxi⟩ j c hj
    by_cases hji : j = i
    · subst hji
      simp only [updatePartial, ↓reduceIte, Option.some.injEq] at hj
      exact hxi.trans hj
    · simp only [updatePartial, hji, ↓reduceIte] at hj
      exact hρ j c hj

/-- Every partial assignment admits at least one total completion (defaulting `none` to `false`). -/
def defaultCompletion {n : Nat} (ρ : PartialAssign n) : Assignment n :=
  fun i => (ρ i).getD false

/-- `defaultCompletion ρ` always extends `ρ`. -/
theorem defaultCompletion_extends {n : Nat} (ρ : PartialAssign n) :
    ExtendsPartial (defaultCompletion ρ) ρ := by
  intro i b h
  simp [defaultCompletion, h]

/-- Count of currently unqueried (`none`) coordinates in `ρ`. -/
def unqueriedCount {n : Nat} (ρ : PartialAssign n) : Nat :=
  (Finset.univ.filter fun i : Fin n => (ρ i).isNone).card

/-- Updating a `none` coordinate strictly decreases `unqueriedCount` by `1`. -/
theorem unqueriedCount_update {n : Nat} {ρ : PartialAssign n} {i : Fin n} (hnone : ρ i = none)
    (b : Bool) :
    unqueriedCount (updatePartial ρ i b) + 1 = unqueriedCount ρ := by
  have hsub :
      (Finset.univ.filter fun j : Fin n => (updatePartial ρ i b j).isNone) =
        (Finset.univ.filter fun j : Fin n => (ρ j).isNone).erase i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, updatePartial]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  have hmem : i ∈ Finset.univ.filter fun j : Fin n => (ρ j).isNone := by
    simp [hnone]
  dsimp only [unqueriedCount]
  rw [hsub, Finset.card_erase_add_one hmem]

/-- A decision tree computes `f` on all completions of partial assignment `ρ`. -/
def dtComputesOn {n : Nat} {α : Type} (t : QueryDT n α) (f : Assignment n → α)
    (ρ : PartialAssign n) : Prop :=
  ∀ x : Assignment n, ExtendsPartial x ρ → t.eval x = f x

/-- A decision tree solves search relation `R` on all completions of partial assignment `ρ`. -/
def dtSolvesRelOn {n : Nat} {α : Type} (t : QueryDT n α) (R : Assignment n → α → Prop)
    (ρ : PartialAssign n) : Prop :=
  ∀ x : Assignment n, ExtendsPartial x ρ → R x (t.eval x)

/-- Restricted function decision-tree depth predicate: `f|_ρ` has a decision tree of depth `≤ d`. -/
def HasDTDepthOn {n : Nat} {α : Type} (f : Assignment n → α) (ρ : PartialAssign n) (d : Nat) :
    Prop :=
  ∃ t : QueryDT n α, dtDepth t ≤ d ∧ dtComputesOn t f ρ

/-- Restricted relation decision-tree depth predicate: `R|_ρ` has a decision tree of depth `≤ d`. -/
def HasRelDTDepthOn {n : Nat} {α : Type} (R : Assignment n → α → Prop) (ρ : PartialAssign n)
    (d : Nat) : Prop :=
  ∃ t : QueryDT n α, dtDepth t ≤ d ∧ dtSolvesRelOn t R ρ

/-- Every function `f : Assignment n → α` has restricted decision-tree depth at most `n`. -/
theorem hasDTDepthOn_full {n : Nat} {α : Type} (f : Assignment n → α) (ρ : PartialAssign n) :
    HasDTDepthOn f ρ n := by
  refine ⟨fullQueryDT f, (fullQueryDT_spec f).1, fun x _ => (fullQueryDT_spec f).2 x⟩

/-- Every total search relation `R : Assignment n → α → Prop` has restricted depth at most `n`. -/
theorem hasRelDTDepthOn_full {n : Nat} {α : Type} (R : Assignment n → α → Prop)
    (htot : ∀ x : Assignment n, ∃ a : α, R x a) (ρ : PartialAssign n) :
    HasRelDTDepthOn R ρ n := by
  classical
  let w : Assignment n → α := fun x => Classical.choose (htot x)
  refine ⟨fullQueryDT w, (fullQueryDT_spec w).1, fun x _ => ?_⟩
  rw [(fullQueryDT_spec w).2 x]
  exact Classical.choose_spec (htot x)

/-- Exact minimum deterministic decision-tree depth of `f` restricted to partial assignment `ρ`. -/
noncomputable def minDTDepthOn {n : Nat} {α : Type} (f : Assignment n → α)
    (ρ : PartialAssign n) : Nat :=
  letI := Classical.decPred (HasDTDepthOn f ρ)
  Nat.find (⟨n, hasDTDepthOn_full f ρ⟩ : ∃ d, HasDTDepthOn f ρ d)

/-- Exact minimum deterministic decision-tree depth of `f : Assignment n → α`. -/
noncomputable def minDTDepth {n : Nat} {α : Type} (f : Assignment n → α) : Nat :=
  minDTDepthOn f (emptyPartial n)

/-- `minDTDepthOn f ρ` is achievable by an actual decision tree. -/
theorem minDTDepthOn_spec {n : Nat} {α : Type} (f : Assignment n → α) (ρ : PartialAssign n) :
    HasDTDepthOn f ρ (minDTDepthOn f ρ) := by
  classical
  exact Nat.find_spec (⟨n, hasDTDepthOn_full f ρ⟩ : ∃ d, HasDTDepthOn f ρ d)

/-- `minDTDepthOn f ρ` lower-bounds the depth of every decision tree computing `f` on `ρ`. -/
theorem minDTDepthOn_le {n : Nat} {α : Type} {f : Assignment n → α} {ρ : PartialAssign n}
    {d : Nat} (hd : HasDTDepthOn f ρ d) : minDTDepthOn f ρ ≤ d := by
  classical
  exact Nat.find_min' (⟨n, hasDTDepthOn_full f ρ⟩ : ∃ k, HasDTDepthOn f ρ k) hd

/-- `minDTDepthOn f ρ = 0` holds iff `f` is constant across all completions of `ρ`. -/
theorem minDTDepthOn_eq_zero_iff {n : Nat} {α : Type} (f : Assignment n → α)
    (ρ : PartialAssign n) :
    minDTDepthOn f ρ = 0 ↔ ∀ x y : Assignment n, ExtendsPartial x ρ → ExtendsPartial y ρ →
      f x = f y := by
  constructor
  · intro h0 x y hx hy
    obtain ⟨t, ht, hcomp⟩ := minDTDepthOn_spec f ρ
    rw [h0] at ht
    cases t with
    | leaf a =>
        have h1 := hcomp x hx
        have h2 := hcomp y hy
        exact h1.symm.trans h2
    | branch _ _ =>
        dsimp only [dtDepth] at ht
        omega
  · intro hconst
    apply Nat.eq_zero_of_le_zero
    apply minDTDepthOn_le
    refine ⟨.leaf (f (defaultCompletion ρ)), Nat.le_refl 0, fun x hx => ?_⟩
    exact hconst (defaultCompletion ρ) x (defaultCompletion_extends ρ) hx

/-- Fixing an unqueried coordinate cannot increase `minDTDepthOn`. -/
theorem minDTDepthOn_update_le {n : Nat} {α : Type} (f : Assignment n → α)
    (ρ : PartialAssign n) (i : Fin n) (hnone : ρ i = none) (b : Bool) :
    minDTDepthOn f (updatePartial ρ i b) ≤ minDTDepthOn f ρ := by
  obtain ⟨t, ht, hcomp⟩ := minDTDepthOn_spec f ρ
  exact minDTDepthOn_le ⟨t, ht, fun x hx =>
    hcomp x ((extendsPartial_update_iff hnone).mp hx).1⟩

/-- Query-step adversary lemma: querying any unqueried coordinate `i` drops `minDTDepthOn` by
at most `1` on at least one branch `b ∈ {false, true}`. -/
theorem exists_branch_minDTDepthOn_ge {n : Nat} {α : Type} (f : Assignment n → α)
    (ρ : PartialAssign n) (i : Fin n) (hnone : ρ i = none) :
    ∃ b : Bool, minDTDepthOn f ρ ≤ minDTDepthOn f (updatePartial ρ i b) + 1 := by
  obtain ⟨tF, htF, hcompF⟩ := minDTDepthOn_spec f (updatePartial ρ i false)
  obtain ⟨tT, htT, hcompT⟩ := minDTDepthOn_spec f (updatePartial ρ i true)
  let t : QueryDT n α := .branch i (fun b => if b then tT else tF)
  have hcomp : dtComputesOn t f ρ := by
    intro x hx
    dsimp only [t, PNP.QueryTFNP.QueryDT.eval]
    cases hxi : x i with
    | false =>
        exact hcompF x ((extendsPartial_update_iff hnone).mpr ⟨hx, hxi⟩)
    | true =>
        exact hcompT x ((extendsPartial_update_iff hnone).mpr ⟨hx, hxi⟩)
  have hle : minDTDepthOn f ρ ≤ dtDepth t := minDTDepthOn_le ⟨t, Nat.le_refl _, hcomp⟩
  dsimp only [t, dtDepth] at hle
  simp only [↓reduceIte, Bool.false_eq_true] at hle
  by_cases hcmp : minDTDepthOn f (updatePartial ρ i false) ≤
      minDTDepthOn f (updatePartial ρ i true)
  · refine ⟨true, ?_⟩
    omega
  · refine ⟨false, ?_⟩
    omega

/-- Plug a continuation `cont : Bool → QueryDT (m * k) Bool` at the leaves of an inner decision
tree `u : QueryDT k Bool` queried on block `i : Fin m`. -/
def plugQueryDT {m k : Nat} (i : Fin m) (cont : Bool → QueryDT (m * k) Bool) :
    QueryDT k Bool → QueryDT (m * k) Bool
  | .leaf b => cont b
  | .branch j kcont => .branch (blockCoord i j) (fun b => plugQueryDT i cont (kcont b))

/-- Exact evaluation semantics of `plugQueryDT`. -/
theorem plugQueryDT_eval {m k : Nat} (i : Fin m) (cont : Bool → QueryDT (m * k) Bool)
    (x : Assignment (m * k)) :
    ∀ u : QueryDT k Bool,
      (plugQueryDT i cont u).eval x = (cont (u.eval (blockSlice x i))).eval x
  | .leaf _ => rfl
  | .branch j kcont => by
      dsimp only [plugQueryDT, PNP.QueryTFNP.QueryDT.eval, blockSlice]
      exact plugQueryDT_eval i cont x (kcont (x (blockCoord i j)))

/-- Depth bound for `plugQueryDT`. -/
theorem plugQueryDT_depth_le {m k : Nat} (i : Fin m) (cont : Bool → QueryDT (m * k) Bool) :
    ∀ u : QueryDT k Bool,
      dtDepth (plugQueryDT i cont u) ≤
        dtDepth u + max (dtDepth (cont false)) (dtDepth (cont true))
  | .leaf b => by
      cases b <;> dsimp only [plugQueryDT, dtDepth] <;> omega
  | .branch j kcont => by
      dsimp only [plugQueryDT, dtDepth]
      have hF := plugQueryDT_depth_le i cont (kcont false)
      have hT := plugQueryDT_depth_le i cont (kcont true)
      omega

/-- Substituting an inner decision tree `t_g` at every variable query of an outer decision tree `t_f`. -/
def composeQueryDT {m k : Nat} : QueryDT m Bool → QueryDT k Bool → QueryDT (m * k) Bool
  | .leaf b, _ => .leaf b
  | .branch i cont, tg => plugQueryDT i (fun b => composeQueryDT (cont b) tg) tg

/-- Exact evaluation semantics of `composeQueryDT`: evaluates `t_f` on the block outputs of `t_g`. -/
theorem composeQueryDT_eval {m k : Nat} (tf : QueryDT m Bool) (tg : QueryDT k Bool)
    (x : Assignment (m * k)) :
    (composeQueryDT tf tg).eval x = tf.eval (fun i => tg.eval (blockSlice x i)) := by
  induction tf with
  | leaf b => rfl
  | branch i cont ih =>
      dsimp only [composeQueryDT, PNP.QueryTFNP.QueryDT.eval]
      rw [plugQueryDT_eval i _ x tg]
      exact ih (tg.eval (blockSlice x i))

/-- Multiplicative upper bound on `dtDepth (composeQueryDT tf tg)`. -/
theorem composeQueryDT_depth_le {m k : Nat} (tf : QueryDT m Bool) (tg : QueryDT k Bool) :
    dtDepth (composeQueryDT tf tg) ≤ dtDepth tf * dtDepth tg := by
  induction tf with
  | leaf _ => simp [composeQueryDT, dtDepth]
  | branch i cont ih =>
      dsimp only [composeQueryDT, dtDepth]
      have hplug := plugQueryDT_depth_le i (fun b => composeQueryDT (cont b) tg) tg
      have hF := ih false
      have hT := ih true
      have hmax : max (dtDepth (composeQueryDT (cont false) tg))
          (dtDepth (composeQueryDT (cont true) tg)) ≤
          max (dtDepth (cont false)) (dtDepth (cont true)) * dtDepth tg := by
        apply max_le
        · exact Nat.le_trans hF (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))
        · exact Nat.le_trans hT (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))
      calc dtDepth (plugQueryDT i (fun b => composeQueryDT (cont b) tg) tg)
          ≤ dtDepth tg + max (dtDepth (composeQueryDT (cont false) tg))
              (dtDepth (composeQueryDT (cont true) tg)) := hplug
        _ ≤ dtDepth tg + max (dtDepth (cont false)) (dtDepth (cont true)) * dtDepth tg :=
            Nat.add_le_add_left hmax _
        _ = (max (dtDepth (cont false)) (dtDepth (cont true)) + 1) * dtDepth tg := by ring

/-- Upper bound for query block composition: `minDTDepth (blockComp f g) ≤ minDTDepth f * minDTDepth g`. -/
theorem minDTDepth_blockComp_le {m k : Nat} (_hk : 0 < k)
    (f : Assignment m → Bool) (g : Assignment k → Bool) :
    minDTDepth (blockComp f g) ≤ minDTDepth f * minDTDepth g := by
  obtain ⟨tf, htf, hcf⟩ := minDTDepthOn_spec f (emptyPartial m)
  obtain ⟨tg, htg, hcg⟩ := minDTDepthOn_spec g (emptyPartial k)
  apply minDTDepthOn_le
  refine ⟨composeQueryDT tf tg, ?_, fun x _ => ?_⟩
  · exact Nat.le_trans (composeQueryDT_depth_le tf tg) (Nat.mul_le_mul htf htg)
  · rw [composeQueryDT_eval tf tg x]
    have hg_eq : (fun i => tg.eval (blockSlice x i)) = (fun i => g (blockSlice x i)) := by
      funext i; exact hcg (blockSlice x i) (extendsPartial_empty _)
    rw [hg_eq]
    exact hcf _ (extendsPartial_empty _)

-- Adversary state invariant for the exact query composition lower bound
-- `D^{dt}(f ⋄ g) ≥ D^{dt}(f) · D^{dt}(g)`: fixed outer blocks force `g`
-- to the recorded Boolean value, while open outer blocks keep `g` non-constant.
private structure CompAdvState {m k : Nat} (f : Assignment m → Bool) (g : Assignment k → Bool)
    (ρ : PartialAssign m) (σ : Fin m → PartialAssign k) : Prop where
  fixed_val : ∀ i b, ρ i = some b → ∀ u, ExtendsPartial u (σ i) → g u = b
  open_nonconst : ∀ i, ρ i = none → 1 ≤ minDTDepthOn g (σ i)

-- Integer adversary potential `D(f|_ρ) · D(g) - ∑_{i : ρ i = none} (D(g) - D(g|_{σ i}))`.
private noncomputable def compAdvPotential {m k : Nat} (f : Assignment m → Bool)
    (g : Assignment k → Bool) (ρ : PartialAssign m) (σ : Fin m → PartialAssign k) : Int :=
  (minDTDepthOn f ρ : Int) * (minDTDepth g : Int) -
    ∑ i ∈ Finset.univ.filter (fun i : Fin m => (ρ i).isNone),
      ((minDTDepth g : Int) - (minDTDepthOn g (σ i) : Int))

private theorem minDTDepthOn_le_empty {n : Nat} {α : Type} (g : Assignment n → α)
    (σ : PartialAssign n) : minDTDepthOn g σ ≤ minDTDepth g := by
  obtain ⟨t, ht, hcomp⟩ := minDTDepthOn_spec g (emptyPartial n)
  exact minDTDepthOn_le ⟨t, ht, fun x _ => hcomp x (extendsPartial_empty x)⟩

private theorem compAdv_leaf_zero {m k : Nat} (hk : 0 < k)
    {f : Assignment m → Bool} {g : Assignment k → Bool}
    {ρ : PartialAssign m} {σ : Fin m → PartialAssign k}
    (hst : CompAdvState f g ρ σ) {bOut : Bool}
    (hleaf : ∀ X : Assignment (m * k),
      (∀ i : Fin m, ExtendsPartial (blockSlice X i) (σ i)) →
      blockComp f g X = bOut) :
    minDTDepthOn f ρ = 0 := by
  rw [minDTDepthOn_eq_zero_iff]
  intro a₁ a₂ ha₁ ha₂
  have hrealize : ∀ a : Assignment m, ExtendsPartial a ρ →
      ∃ X : Assignment (m * k),
        (∀ i : Fin m, ExtendsPartial (blockSlice X i) (σ i)) ∧
        ∀ i : Fin m, g (blockSlice X i) = a i := by
    intro a ha
    have hblk : ∀ i : Fin m, ∃ u : Assignment k, ExtendsPartial u (σ i) ∧ g u = a i := by
      intro i
      cases hρi : ρ i with
      | some b =>
          refine ⟨defaultCompletion (σ i), defaultCompletion_extends (σ i), ?_⟩
          rw [hst.fixed_val i b hρi _ (defaultCompletion_extends (σ i)), ha i b hρi]
      | none =>
          have hge1 := hst.open_nonconst i hρi
          have hnc : ¬ (∀ u v, ExtendsPartial u (σ i) → ExtendsPartial v (σ i) → g u = g v) := by
            intro hconst
            have h0 := (minDTDepthOn_eq_zero_iff g (σ i)).mpr hconst
            omega
          push Not at hnc
          rcases hnc with ⟨u₁, u₂, hu₁, hu₂, hne⟩
          by_cases h1 : g u₁ = a i
          · exact ⟨u₁, hu₁, h1⟩
          · refine ⟨u₂, hu₂, ?_⟩
            cases ha_i : a i <;> cases hgu₁ : g u₁ <;> cases hgu₂ : g u₂ <;> simp_all
    let chooseU : Fin m → Assignment k := fun i => Classical.choose (hblk i)
    refine ⟨blockJoin hk chooseU, ?_, ?_⟩
    · intro i
      rw [blockSlice_blockJoin]
      exact (Classical.choose_spec (hblk i)).1
    · intro i
      rw [blockSlice_blockJoin]
      exact (Classical.choose_spec (hblk i)).2
  obtain ⟨X₁, hX₁ext, hX₁g⟩ := hrealize a₁ ha₁
  obtain ⟨X₂, hX₂ext, hX₂g⟩ := hrealize a₂ ha₂
  have he1 : f a₁ = blockComp f g X₁ := by
    dsimp only [blockComp]
    congr 1; funext i; exact (hX₁g i).symm
  have he2 : f a₂ = blockComp f g X₂ := by
    dsimp only [blockComp]
    congr 1; funext i; exact (hX₂g i).symm
  rw [he1, he2, hleaf X₁ hX₁ext, hleaf X₂ hX₂ext]

private theorem compAdv_potential_le_depth {m k : Nat} (hk : 0 < k)
    (f : Assignment m → Bool) (g : Assignment k → Bool) :
    ∀ (T : QueryDT (m * k) Bool) (ρ : PartialAssign m) (σ : Fin m → PartialAssign k),
      CompAdvState f g ρ σ →
      (∀ X : Assignment (m * k),
        (∀ i : Fin m, ExtendsPartial (blockSlice X i) (σ i)) →
        T.eval X = blockComp f g X) →
      compAdvPotential f g ρ σ ≤ (dtDepth T : Int)
  | .leaf bOut, ρ, σ, hst, hcomp => by
      have hf0 : minDTDepthOn f ρ = 0 :=
        compAdv_leaf_zero hk hst (fun X hX => (hcomp X hX).symm)
      dsimp only [compAdvPotential, dtDepth]
      rw [hf0]
      simp only [Nat.cast_zero, zero_mul, zero_sub]
      have hsum_nn :
          (0 : Int) ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m => (ρ i).isNone),
            ((minDTDepth g : Int) - (minDTDepthOn g (σ i) : Int)) := by
        apply Finset.sum_nonneg
        intro i _
        have hle := minDTDepthOn_le_empty g (σ i)
        omega
      linarith
  | .branch e cont, ρ, σ, hst, hcomp => by
      let i0 : Fin m := blockIdx hk e
      let j0 : Fin k := blockOff hk e
      have he_eq : blockCoord i0 j0 = e := blockCoord_blockIdx_blockOff hk e
      have hbranch : ∀ (b : Bool) (ρ' : PartialAssign m) (σ' : Fin m → PartialAssign k),
          CompAdvState f g ρ' σ' →
          (∀ X : Assignment (m * k),
            (∀ i, ExtendsPartial (blockSlice X i) (σ' i)) →
            (∀ i, ExtendsPartial (blockSlice X i) (σ i)) ∧ X e = b) →
          compAdvPotential f g ρ' σ' ≤ (dtDepth (cont b) : Int) := by
        intro b ρ' σ' hst' hlift
        exact compAdv_potential_le_depth hk f g (cont b) ρ' σ' hst' fun X hX => by
          obtain ⟨hXold, hXe⟩ := hlift X hX
          have h := hcomp X hXold
          dsimp only [PNP.QueryTFNP.QueryDT.eval] at h
          rw [hXe] at h
          exact h
      have hdt_step : ∀ b : Bool, (dtDepth (cont b) : Int) + 1 ≤ (dtDepth (.branch e cont) : Int) := by
        intro b
        dsimp only [dtDepth]
        cases b
        · have := Nat.le_max_left (dtDepth (cont false)) (dtDepth (cont true)); omega
        · have := Nat.le_max_right (dtDepth (cont false)) (dtDepth (cont true)); omega
      -- Case 1: coordinate `j0` in block `i0` was already queried under `σ i0`.
      cases hσ0 : σ i0 j0 with
      | some b =>
          have ih := hbranch b ρ σ hst fun X hX => ⟨hX, by
            have := hX i0 j0 b hσ0
            simpa [blockSlice, he_eq] using this⟩
          linarith [hdt_step b]
      | none =>
          -- Case 2: outer block `i0` is already fixed (`ρ i0 = some c`).
          cases hρ0 : ρ i0 with
          | some c =>
              let σ' : Fin m → PartialAssign k :=
                fun i => if i = i0 then updatePartial (σ i0) j0 false else σ i
              have hst' : CompAdvState f g ρ σ' := by
                refine ⟨fun i b hρi u hu => ?_, fun i hρi => ?_⟩
                · by_cases hi : i = i0
                  · subst hi
                    simp only [σ', ↓reduceIte] at hu
                    exact hst.fixed_val i0 b hρi u ((extendsPartial_update_iff hσ0).mp hu).1
                  · simp only [σ', hi, ↓reduceIte] at hu
                    exact hst.fixed_val i b hρi u hu
                · have hne : i ≠ i0 := fun heq => by rw [heq, hρ0] at hρi; cases hρi
                  simpa [σ', hne] using hst.open_nonconst i hρi
              have hpot : compAdvPotential f g ρ σ' = compAdvPotential f g ρ σ := by
                dsimp only [compAdvPotential]
                congr 1
                refine Finset.sum_congr rfl fun i hi => ?_
                have hnone : (ρ i).isNone = true := (Finset.mem_filter.mp hi).2
                have hne : i ≠ i0 := fun heq => by rw [heq, hρ0] at hnone; simp at hnone
                simp [σ', hne]
              have ih := hbranch false ρ σ' hst' fun X hX => by
                refine ⟨fun i => ?_, ?_⟩
                · by_cases hi : i = i0
                  · subst hi
                    have := hX i0
                    simp only [σ', ↓reduceIte] at this
                    exact ((extendsPartial_update_iff hσ0).mp this).1
                  · simpa [σ', hi] using hX i
                · have := hX i0
                  simp only [σ', ↓reduceIte] at this
                  have hb := ((extendsPartial_update_iff hσ0).mp this).2
                  simpa [blockSlice, he_eq] using hb
              linarith [hdt_step false]
          | none =>
              -- Case 3: `ρ i0 = none` and `σ i0 j0 = none`.
              have hopen0 : 1 ≤ minDTDepthOn g (σ i0) := hst.open_nonconst i0 hρ0
              obtain ⟨bBest, hbBest⟩ := exists_branch_minDTDepthOn_ge g (σ i0) j0 hσ0
              by_cases hstill : 1 ≤ minDTDepthOn g (updatePartial (σ i0) j0 bBest)
              · -- Subcase 3A: branch `bBest` keeps block `i0` non-constant and drops `D(g|_{σ i0})` by ≤ 1.
                let σ' : Fin m → PartialAssign k :=
                  fun i => if i = i0 then updatePartial (σ i0) j0 bBest else σ i
                have hst' : CompAdvState f g ρ σ' := by
                  refine ⟨fun i b hρi u hu => ?_, fun i hρi => ?_⟩
                  · have hne : i ≠ i0 := fun heq => by rw [heq, hρ0] at hρi; cases hρi
                    simp only [σ', hne, ↓reduceIte] at hu
                    exact hst.fixed_val i b hρi u hu
                  · by_cases hi : i = i0
                    · subst hi; simpa [σ'] using hstill
                    · simpa [σ', hi] using hst.open_nonconst i hρi
                have hmem0 : i0 ∈ Finset.univ.filter (fun i : Fin m => (ρ i).isNone) := by
                  simp [hρ0]
                have hsum_diff :
                    (∑ i ∈ Finset.univ.filter (fun i : Fin m => (ρ i).isNone),
                      ((minDTDepth g : Int) - (minDTDepthOn g (σ' i) : Int))) ≤
                    (∑ i ∈ Finset.univ.filter (fun i : Fin m => (ρ i).isNone),
                      ((minDTDepth g : Int) - (minDTDepthOn g (σ i) : Int))) + 1 := by
                  rw [← Finset.add_sum_erase _ _ hmem0, ← Finset.add_sum_erase _ _ hmem0]
                  have hrest :
                      (∑ i ∈ (Finset.univ.filter (fun i : Fin m => (ρ i).isNone)).erase i0,
                        ((minDTDepth g : Int) - (minDTDepthOn g (σ' i) : Int))) =
                      (∑ i ∈ (Finset.univ.filter (fun i : Fin m => (ρ i).isNone)).erase i0,
                        ((minDTDepth g : Int) - (minDTDepthOn g (σ i) : Int))) := by
                    refine Finset.sum_congr rfl fun i hi => ?_
                    have hne := (Finset.mem_erase.mp hi).1
                    simp [σ', hne]
                  rw [hrest]
                  simp only [σ', ↓reduceIte]
                  omega
                have hpot : compAdvPotential f g ρ σ ≤ compAdvPotential f g ρ σ' + 1 := by
                  dsimp only [compAdvPotential]; linarith
                have ih := hbranch bBest ρ σ' hst' fun X hX => by
                  refine ⟨fun i => ?_, ?_⟩
                  · by_cases hi : i = i0
                    · subst hi
                      have := hX i0
                      simp only [σ', ↓reduceIte] at this
                      exact ((extendsPartial_update_iff hσ0).mp this).1
                    · simpa [σ', hi] using hX i
                  · have := hX i0
                    simp only [σ', ↓reduceIte] at this
                    have hb := ((extendsPartial_update_iff hσ0).mp this).2
                    simpa [blockSlice, he_eq] using hb
                linarith [hdt_step bBest]
              · -- Subcase 3B: `minDTDepthOn g (σ i0) = 1`; both branches collapse `g`, to opposite values.
                have h0_bBest : minDTDepthOn g (updatePartial (σ i0) j0 bBest) = 0 := by omega
                have h1_i0 : minDTDepthOn g (σ i0) = 1 := by omega
                by_cases hother : 1 ≤ minDTDepthOn g (updatePartial (σ i0) j0 (!bBest))
                · -- The other branch keeps `g` non-constant without decreasing `D(g|_{σ i0}) = 1`!
                  let σ' : Fin m → PartialAssign k :=
                    fun i => if i = i0 then updatePartial (σ i0) j0 (!bBest) else σ i
                  have hst' : CompAdvState f g ρ σ' := by
                    refine ⟨fun i b hρi u hu => ?_, fun i hρi => ?_⟩
                    · have hne : i ≠ i0 := fun heq => by rw [heq, hρ0] at hρi; cases hρi
                      simp only [σ', hne, ↓reduceIte] at hu
                      exact hst.fixed_val i b hρi u hu
                    · by_cases hi : i = i0
                      · subst hi; simpa [σ'] using hother
                      · simpa [σ', hi] using hst.open_nonconst i hρi
                  have hmem0 : i0 ∈ Finset.univ.filter (fun i : Fin m => (ρ i).isNone) := by
                    simp [hρ0]
                  have hsum_le :
                      (∑ i ∈ Finset.univ.filter (fun i : Fin m => (ρ i).isNone),
                        ((minDTDepth g : Int) - (minDTDepthOn g (σ' i) : Int))) ≤
                      (∑ i ∈ Finset.univ.filter (fun i : Fin m => (ρ i).isNone),
                        ((minDTDepth g : Int) - (minDTDepthOn g (σ i) : Int))) := by
                    rw [← Finset.add_sum_erase _ _ hmem0, ← Finset.add_sum_erase _ _ hmem0]
                    have hrest :
                        (∑ i ∈ (Finset.univ.filter (fun i : Fin m => (ρ i).isNone)).erase i0,
                          ((minDTDepth g : Int) - (minDTDepthOn g (σ' i) : Int))) =
                        (∑ i ∈ (Finset.univ.filter (fun i : Fin m => (ρ i).isNone)).erase i0,
                          ((minDTDepth g : Int) - (minDTDepthOn g (σ i) : Int))) := by
                      refine Finset.sum_congr rfl fun i hi => ?_
                      have hne := (Finset.mem_erase.mp hi).1
                      simp [σ', hne]
                    rw [hrest]
                    simp only [σ', ↓reduceIte]
                    omega
                  have hpot : compAdvPotential f g ρ σ ≤ compAdvPotential f g ρ σ' := by
                    dsimp only [compAdvPotential]; linarith
                  have ih := hbranch (!bBest) ρ σ' hst' fun X hX => by
                    refine ⟨fun i => ?_, ?_⟩
                    · by_cases hi : i = i0
                      · subst hi
                        have := hX i0
                        simp only [σ', ↓reduceIte] at this
                        exact ((extendsPartial_update_iff hσ0).mp this).1
                      · simpa [σ', hi] using hX i
                    · have := hX i0
                      simp only [σ', ↓reduceIte] at this
                      have hb := ((extendsPartial_update_iff hσ0).mp this).2
                      simpa [blockSlice, he_eq] using hb
                  linarith [hdt_step (!bBest)]
                · -- Both `false` and `true` branches make `g` constant, to distinct Boolean outputs.
                  have h0F : minDTDepthOn g (updatePartial (σ i0) j0 false) = 0 := by
                    cases bBest <;> simp at h0_bBest hother <;> omega
                  have h0T : minDTDepthOn g (updatePartial (σ i0) j0 true) = 0 := by
                    cases bBest <;> simp at h0_bBest hother <;> omega
                  have hcF := (minDTDepthOn_eq_zero_iff g _).mp h0F
                  have hcT := (minDTDepthOn_eq_zero_iff g _).mp h0T
                  let vF := g (defaultCompletion (updatePartial (σ i0) j0 false))
                  let vT := g (defaultCompletion (updatePartial (σ i0) j0 true))
                  have hne_v : vF ≠ vT := by
                    intro heq
                    have hconst : ∀ u v, ExtendsPartial u (σ i0) → ExtendsPartial v (σ i0) →
                        g u = g v := by
                      intro u v hu hv
                      have hu_eq : g u = vF := by
                        cases huj : u j0 with
                        | false =>
                            exact hcF u _ ((extendsPartial_update_iff hσ0).mpr ⟨hu, huj⟩)
                              (defaultCompletion_extends _)
                        | true =>
                            rw [heq]
                            exact hcT u _ ((extendsPartial_update_iff hσ0).mpr ⟨hu, huj⟩)
                              (defaultCompletion_extends _)
                      have hv_eq : g v = vF := by
                        cases hvj : v j0 with
                        | false =>
                            exact hcF v _ ((extendsPartial_update_iff hσ0).mpr ⟨hv, hvj⟩)
                              (defaultCompletion_extends _)
                        | true =>
                            rw [heq]
                            exact hcT v _ ((extendsPartial_update_iff hσ0).mpr ⟨hv, hvj⟩)
                              (defaultCompletion_extends _)
                      exact hu_eq.trans hv_eq.symm
                    have := (minDTDepthOn_eq_zero_iff g (σ i0)).mpr hconst
                    omega
                  obtain ⟨aOut, haOut⟩ := exists_branch_minDTDepthOn_ge f ρ i0 hρ0
                  let bPick : Bool := if vF = aOut then false else true
                  have hbPick_val : ∀ u, ExtendsPartial u (updatePartial (σ i0) j0 bPick) →
                      g u = aOut := by
                    intro u hu
                    dsimp only [bPick] at hu
                    by_cases hvFa : vF = aOut
                    · simp only [hvFa, ↓reduceIte] at hu
                      rw [← hvFa]
                      exact hcF u _ hu (defaultCompletion_extends _)
                    · simp only [hvFa, ↓reduceIte] at hu
                      have hvTa : vT = aOut := by
                        cases hvf : vF <;> cases hvt : vT <;> cases ha : aOut <;> simp_all
                      rw [← hvTa]
                      exact hcT u _ hu (defaultCompletion_extends _)
                  let ρ' : PartialAssign m := updatePartial ρ i0 aOut
                  let σ' : Fin m → PartialAssign k :=
                    fun i => if i = i0 then updatePartial (σ i0) j0 bPick else σ i
                  have hst' : CompAdvState f g ρ' σ' := by
                    refine ⟨fun i b hρi u hu => ?_, fun i hρi => ?_⟩
                    · by_cases hi : i = i0
                      · subst hi
                        simp only [ρ', updatePartial, ↓reduceIte, Option.some.injEq] at hρi
                        subst hρi
                        simp only [σ', ↓reduceIte] at hu
                        exact hbPick_val u hu
                      · simp only [ρ', updatePartial, hi, ↓reduceIte] at hρi
                        simp only [σ', hi, ↓reduceIte] at hu
                        exact hst.fixed_val i b hρi u hu
                    · have hne : i ≠ i0 := fun heq => by
                        subst heq; simp [ρ', updatePartial] at hρi
                      simp only [ρ', updatePartial, hne, ↓reduceIte] at hρi
                      simpa [σ', hne] using hst.open_nonconst i hρi
                  have hmem0 : i0 ∈ Finset.univ.filter (fun i : Fin m => (ρ i).isNone) := by
                    simp [hρ0]
                  have hfilt_eq :
                      Finset.univ.filter (fun i : Fin m => (ρ' i).isNone) =
                        (Finset.univ.filter (fun i : Fin m => (ρ i).isNone)).erase i0 := by
                    ext i
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
                      ρ', updatePartial]
                    by_cases hi : i = i0
                    · subst hi; simp
                    · simp [hi]
                  have hsum_drop :
                      (∑ i ∈ Finset.univ.filter (fun i : Fin m => (ρ i).isNone),
                        ((minDTDepth g : Int) - (minDTDepthOn g (σ i) : Int))) =
                      ((minDTDepth g : Int) - 1) +
                      (∑ i ∈ Finset.univ.filter (fun i : Fin m => (ρ' i).isNone),
                        ((minDTDepth g : Int) - (minDTDepthOn g (σ' i) : Int))) := by
                    rw [← Finset.add_sum_erase _ _ hmem0, hfilt_eq, h1_i0]
                    congr 1
                    refine Finset.sum_congr rfl fun i hi => ?_
                    have hne := (Finset.mem_erase.mp hi).1
                    simp [σ', hne]
                  have hpot : compAdvPotential f g ρ σ ≤ compAdvPotential f g ρ' σ' + 1 := by
                    dsimp only [compAdvPotential]
                    rw [hsum_drop]
                    have hmul : (minDTDepthOn f ρ : Int) * (minDTDepth g : Int) ≤
                        ((minDTDepthOn f ρ' : Int) + 1) * (minDTDepth g : Int) := by
                      have hdg : (0 : Int) ≤ (minDTDepth g : Int) := Int.natCast_nonneg _
                      have hfa : (minDTDepthOn f ρ : Int) ≤ (minDTDepthOn f ρ' : Int) + 1 := by
                        exact_mod_cast haOut
                      exact mul_le_mul_of_nonneg_right hfa hdg
                    linarith
                  have ih := hbranch bPick ρ' σ' hst' fun X hX => by
                    refine ⟨fun i => ?_, ?_⟩
                    · by_cases hi : i = i0
                      · subst hi
                        have := hX i0
                        simp only [σ', ↓reduceIte] at this
                        exact ((extendsPartial_update_iff hσ0).mp this).1
                      · simpa [σ', hi] using hX i
                    · have := hX i0
                      simp only [σ', ↓reduceIte] at this
                      have hb := ((extendsPartial_update_iff hσ0).mp this).2
                      simpa [blockSlice, he_eq] using hb
                  linarith [hdt_step bPick]

/-- **Exact Query Composition Identity (`dtDepth_blockComp_eq`):**
For every `0 < k` and arbitrary Boolean functions `f : Assignment m → Bool` and
`g : Assignment k → Bool`, deterministic decision-tree depth composes exactly multiplicatively:
`minDTDepth (blockComp f g) = minDTDepth f * minDTDepth g`. -/
theorem dtDepth_blockComp_eq {m k : Nat} (hk : 0 < k)
    (f : Assignment m → Bool) (g : Assignment k → Bool) :
    minDTDepth (blockComp f g) = minDTDepth f * minDTDepth g := by
  apply Nat.le_antisymm (minDTDepth_blockComp_le hk f g)
  by_cases hg0 : minDTDepth g = 0
  · rw [hg0, Nat.mul_zero]; exact Nat.zero_le _
  · have hge1 : 1 ≤ minDTDepth g := by omega
    obtain ⟨T, hTdep, hTcomp⟩ := minDTDepthOn_spec (blockComp f g) (emptyPartial (m * k))
    have hst : CompAdvState f g (emptyPartial m) (fun _ => emptyPartial k) :=
      ⟨fun _ _ h => by simp [emptyPartial] at h, fun _ _ => hge1⟩
    have hpot := compAdv_potential_le_depth hk f g T (emptyPartial m) (fun _ => emptyPartial k) hst
      (fun X _ => hTcomp X (extendsPartial_empty X))
    have hsum0 :
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => (emptyPartial m i).isNone),
          ((minDTDepthOn g (emptyPartial k) : Int) - (minDTDepthOn g (emptyPartial k) : Int))) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      omega
    dsimp only [compAdvPotential, minDTDepth] at hpot ⊢
    rw [hsum0, sub_zero] at hpot
    have hcast : ((minDTDepthOn f (emptyPartial m) * minDTDepthOn g (emptyPartial k) : Nat) : Int) ≤
        (dtDepth T : Int) := by
      simpa [minDTDepth] using hpot
    exact Nat.le_trans (Int.ofNat_le.mp hcast) hTdep

/-- Exact minimum deterministic decision-tree depth of a total search relation `R` restricted to `ρ`. -/
noncomputable def minRelDTDepthOn {n : Nat} {α : Type} (R : Assignment n → α → Prop)
    (htot : ∀ x : Assignment n, ∃ a : α, R x a) (ρ : PartialAssign n) : Nat :=
  letI := Classical.decPred (HasRelDTDepthOn R ρ)
  Nat.find (⟨n, hasRelDTDepthOn_full R htot ρ⟩ : ∃ d, HasRelDTDepthOn R ρ d)

/-- Exact minimum deterministic decision-tree depth of a total search relation `R`. -/
noncomputable def minRelDTDepth {n : Nat} {α : Type} (R : Assignment n → α → Prop)
    (htot : ∀ x : Assignment n, ∃ a : α, R x a) : Nat :=
  minRelDTDepthOn R htot (emptyPartial n)

/-- `minRelDTDepthOn R htot ρ` is achieved by an actual decision tree. -/
theorem minRelDTDepthOn_spec {n : Nat} {α : Type} (R : Assignment n → α → Prop)
    (htot : ∀ x : Assignment n, ∃ a : α, R x a) (ρ : PartialAssign n) :
    HasRelDTDepthOn R ρ (minRelDTDepthOn R htot ρ) := by
  classical
  exact Nat.find_spec (⟨n, hasRelDTDepthOn_full R htot ρ⟩ : ∃ d, HasRelDTDepthOn R ρ d)

/-- `minRelDTDepthOn R htot ρ` lower-bounds any decision tree solving `R` on `ρ`. -/
theorem minRelDTDepthOn_le {n : Nat} {α : Type} {R : Assignment n → α → Prop}
    {htot : ∀ x : Assignment n, ∃ a : α, R x a} {ρ : PartialAssign n} {d : Nat}
    (hd : HasRelDTDepthOn R ρ d) : minRelDTDepthOn R htot ρ ≤ d := by
  classical
  exact Nat.find_min' (⟨n, hasRelDTDepthOn_full R htot ρ⟩ : ∃ k, HasRelDTDepthOn R ρ k) hd

/-- Query-step adversary lemma for search relations: querying `i` drops `minRelDTDepthOn` by ≤ 1 on some branch. -/
theorem exists_branch_minRelDTDepthOn_ge {n : Nat} {α : Type} (R : Assignment n → α → Prop)
    (htot : ∀ x : Assignment n, ∃ a : α, R x a) (ρ : PartialAssign n) (i : Fin n)
    (hnone : ρ i = none) :
    ∃ b : Bool, minRelDTDepthOn R htot ρ ≤ minRelDTDepthOn R htot (updatePartial ρ i b) + 1 := by
  obtain ⟨tF, htF, hsolF⟩ := minRelDTDepthOn_spec R htot (updatePartial ρ i false)
  obtain ⟨tT, htT, hsolT⟩ := minRelDTDepthOn_spec R htot (updatePartial ρ i true)
  let t : QueryDT n α := .branch i (fun b => if b then tT else tF)
  have hsol : dtSolvesRelOn t R ρ := by
    intro x hx
    dsimp only [t, PNP.QueryTFNP.QueryDT.eval]
    cases hxi : x i with
    | false => exact hsolF x ((extendsPartial_update_iff hnone).mpr ⟨hx, hxi⟩)
    | true => exact hsolT x ((extendsPartial_update_iff hnone).mpr ⟨hx, hxi⟩)
  have hle : minRelDTDepthOn R htot ρ ≤ dtDepth t :=
    minRelDTDepthOn_le ⟨t, Nat.le_refl _, hsol⟩
  dsimp only [t, dtDepth] at hle
  simp only [↓reduceIte, Bool.false_eq_true] at hle
  by_cases hcmp : minRelDTDepthOn R htot (updatePartial ρ i false) ≤
      minRelDTDepthOn R htot (updatePartial ρ i true)
  · exact ⟨true, by omega⟩
  · exact ⟨false, by omega⟩

/-- Left slice of an `(m + k)`-bit assignment. -/
def leftSlice {m k : Nat} (xy : Assignment (m + k)) : Assignment m :=
  fun i => xy ⟨i.1, by omega⟩

/-- Right slice of an `(m + k)`-bit assignment. -/
def rightSlice {m k : Nat} (xy : Assignment (m + k)) : Assignment k :=
  fun j => xy ⟨m + j.1, by omega⟩

/-- Concatenate an `m`-bit assignment and a `k`-bit assignment into `Assignment (m + k)`. -/
def joinAssign {m k : Nat} (x : Assignment m) (y : Assignment k) : Assignment (m + k) :=
  fun e => if h : e.1 < m then x ⟨e.1, h⟩ else y ⟨e.1 - m, by omega⟩

/-- `leftSlice (joinAssign x y) = x`. -/
@[simp] theorem leftSlice_joinAssign {m k : Nat} (x : Assignment m) (y : Assignment k) :
    leftSlice (joinAssign x y) = x := by
  funext i
  simp [leftSlice, joinAssign, i.isLt]

/-- `rightSlice (joinAssign x y) = y`. -/
@[simp] theorem rightSlice_joinAssign {m k : Nat} (x : Assignment m) (y : Assignment k) :
    rightSlice (joinAssign x y) = y := by
  funext j
  have hnot : ¬ (m + j.1 < m) := by omega
  simp [rightSlice, joinAssign, hnot]

/-- Direct-sum search relation `R₁ × R₂` on `Assignment (m + k)`: output `(a, b)` solving both. -/
def relDirectSum {m k : Nat} {α β : Type}
    (R₁ : Assignment m → α → Prop) (R₂ : Assignment k → β → Prop) :
    Assignment (m + k) → α × β → Prop :=
  fun xy ab => R₁ (leftSlice xy) ab.1 ∧ R₂ (rightSlice xy) ab.2

/-- Direct sum of two total search relations is total. -/
theorem relDirectSum_total {m k : Nat} {α β : Type}
    {R₁ : Assignment m → α → Prop} {R₂ : Assignment k → β → Prop}
    (h₁ : ∀ x, ∃ a, R₁ x a) (h₂ : ∀ y, ∃ b, R₂ y b) :
    ∀ xy : Assignment (m + k), ∃ ab : α × β, relDirectSum R₁ R₂ xy ab := fun xy => by
  obtain ⟨a, ha⟩ := h₁ (leftSlice xy)
  obtain ⟨b, hb⟩ := h₂ (rightSlice xy)
  exact ⟨(a, b), ha, hb⟩

/-- Sequential direct-sum decision tree: runs `t₁` on the left `m` bits, then `t₂` on the right `k` bits. -/
def seqQueryDT {m k : Nat} {α β : Type} :
    QueryDT m α → QueryDT k β → QueryDT (m + k) (α × β)
  | .leaf a, t₂ =>
      let rec mapRight : QueryDT k β → QueryDT (m + k) (α × β)
        | .leaf b => .leaf (a, b)
        | .branch j cont => .branch ⟨m + j.1, by omega⟩ (fun b => mapRight (cont b))
      mapRight t₂
  | .branch i cont, t₂ =>
      .branch ⟨i.1, by omega⟩ (fun b => seqQueryDT (cont b) t₂)

private theorem seqQueryDT_mapRight_eval {m k : Nat} {α β : Type} (a : α)
    (xy : Assignment (m + k)) :
    ∀ t₂ : QueryDT k β, (seqQueryDT.mapRight (m := m) a t₂).eval xy = (a, t₂.eval (rightSlice xy))
  | .leaf _ => rfl
  | .branch j cont => by
      dsimp only [seqQueryDT.mapRight, PNP.QueryTFNP.QueryDT.eval, rightSlice]
      exact seqQueryDT_mapRight_eval a xy (cont (xy ⟨m + j.1, by omega⟩))

private theorem seqQueryDT_mapRight_depth {m k : Nat} {α β : Type} (a : α) :
    ∀ t₂ : QueryDT k β, dtDepth (seqQueryDT.mapRight (m := m) a t₂) = dtDepth t₂
  | .leaf _ => rfl
  | .branch _ cont => by
      dsimp only [seqQueryDT.mapRight, dtDepth]
      rw [seqQueryDT_mapRight_depth a (cont false), seqQueryDT_mapRight_depth a (cont true)]

/-- Exact evaluation semantics of `seqQueryDT`. -/
theorem seqQueryDT_eval {m k : Nat} {α β : Type} (t₁ : QueryDT m α) (t₂ : QueryDT k β)
    (xy : Assignment (m + k)) :
    (seqQueryDT t₁ t₂).eval xy = (t₁.eval (leftSlice xy), t₂.eval (rightSlice xy)) := by
  induction t₁ with
  | leaf a => exact seqQueryDT_mapRight_eval a xy t₂
  | branch i cont ih =>
      dsimp only [seqQueryDT, PNP.QueryTFNP.QueryDT.eval, leftSlice]
      exact ih (xy ⟨i.1, by omega⟩)

/-- Exact additive depth of `seqQueryDT`: `dtDepth (seqQueryDT t₁ t₂) = dtDepth t₁ + dtDepth t₂`. -/
theorem seqQueryDT_depth {m k : Nat} {α β : Type} (t₁ : QueryDT m α) (t₂ : QueryDT k β) :
    dtDepth (seqQueryDT t₁ t₂) = dtDepth t₁ + dtDepth t₂ := by
  induction t₁ with
  | leaf a => simp [seqQueryDT, dtDepth, seqQueryDT_mapRight_depth]
  | branch _ cont ih =>
      dsimp only [seqQueryDT, dtDepth]
      rw [ih false, ih true]
      omega

private theorem directSum_adv_lb {m k : Nat} {α β : Type}
    (R₁ : Assignment m → α → Prop) (R₂ : Assignment k → β → Prop)
    (h₁ : ∀ x, ∃ a, R₁ x a) (h₂ : ∀ y, ∃ b, R₂ y b) :
    ∀ (T : QueryDT (m + k) (α × β)) (ρ₁ : PartialAssign m) (ρ₂ : PartialAssign k),
      (∀ xy : Assignment (m + k),
        ExtendsPartial (leftSlice xy) ρ₁ → ExtendsPartial (rightSlice xy) ρ₂ →
        relDirectSum R₁ R₂ xy (T.eval xy)) →
      minRelDTDepthOn R₁ h₁ ρ₁ + minRelDTDepthOn R₂ h₂ ρ₂ ≤ dtDepth T
  | .leaf ab, ρ₁, ρ₂, hsol => by
      have h1_0 : minRelDTDepthOn R₁ h₁ ρ₁ ≤ 0 :=
        minRelDTDepthOn_le ⟨.leaf ab.1, Nat.le_refl 0, fun x hx => by
          have h := hsol (joinAssign x (defaultCompletion ρ₂))
            (by simpa using hx) (by simpa using defaultCompletion_extends ρ₂)
          simpa [relDirectSum, PNP.QueryTFNP.QueryDT.eval] using h.1⟩
      have h2_0 : minRelDTDepthOn R₂ h₂ ρ₂ ≤ 0 :=
        minRelDTDepthOn_le ⟨.leaf ab.2, Nat.le_refl 0, fun y hy => by
          have h := hsol (joinAssign (defaultCompletion ρ₁) y)
            (by simpa using defaultCompletion_extends ρ₁) (by simpa using hy)
          simpa [relDirectSum, PNP.QueryTFNP.QueryDT.eval] using h.2⟩
      dsimp only [dtDepth]; omega
  | .branch e cont, ρ₁, ρ₂, hsol => by
      have hdt_step : ∀ b : Bool, dtDepth (cont b) + 1 ≤ dtDepth (.branch e cont) := by
        intro b; dsimp only [dtDepth]
        cases b
        · have := Nat.le_max_left (dtDepth (cont false)) (dtDepth (cont true)); omega
        · have := Nat.le_max_right (dtDepth (cont false)) (dtDepth (cont true)); omega
      by_cases he : e.1 < m
      · let i : Fin m := ⟨e.1, he⟩
        cases hρ : ρ₁ i with
        | some b =>
            have ih := directSum_adv_lb R₁ R₂ h₁ h₂ (cont b) ρ₁ ρ₂ fun xy hx hy => by
              have hxe : xy e = b := by
                have := hx i b hρ
                simpa [leftSlice, i] using this
              have h := hsol xy hx hy
              dsimp only [PNP.QueryTFNP.QueryDT.eval] at h
              rwa [hxe] at h
            have := hdt_step b; omega
        | none =>
            obtain ⟨b, hb⟩ := exists_branch_minRelDTDepthOn_ge R₁ h₁ ρ₁ i hρ
            have ih := directSum_adv_lb R₁ R₂ h₁ h₂ (cont b) (updatePartial ρ₁ i b) ρ₂
              fun xy hx hy => by
                obtain ⟨hx0, hxi⟩ := (extendsPartial_update_iff hρ).mp hx
                have hxe : xy e = b := by simpa [leftSlice, i] using hxi
                have h := hsol xy hx0 hy
                dsimp only [PNP.QueryTFNP.QueryDT.eval] at h
                rwa [hxe] at h
            have := hdt_step b; omega
      · let j : Fin k := ⟨e.1 - m, by omega⟩
        have he_eq : (⟨m + j.1, by omega⟩ : Fin (m + k)) = e := Fin.ext (by dsimp [j]; omega)
        cases hρ : ρ₂ j with
        | some b =>
            have ih := directSum_adv_lb R₁ R₂ h₁ h₂ (cont b) ρ₁ ρ₂ fun xy hx hy => by
              have hxe : xy e = b := by
                have := hy j b hρ
                simpa [rightSlice, he_eq] using this
              have h := hsol xy hx hy
              dsimp only [PNP.QueryTFNP.QueryDT.eval] at h
              rwa [hxe] at h
            have := hdt_step b; omega
        | none =>
            obtain ⟨b, hb⟩ := exists_branch_minRelDTDepthOn_ge R₂ h₂ ρ₂ j hρ
            have ih := directSum_adv_lb R₁ R₂ h₁ h₂ (cont b) ρ₁ (updatePartial ρ₂ j b)
              fun xy hx hy => by
                obtain ⟨hy0, hyj⟩ := (extendsPartial_update_iff hρ).mp hy
                have hxe : xy e = b := by simpa [rightSlice, he_eq] using hyj
                have h := hsol xy hx hy0
                dsimp only [PNP.QueryTFNP.QueryDT.eval] at h
                rwa [hxe] at h
            have := hdt_step b; omega

/-- **Exact Query Direct-Sum Identity (`dtDepth_relDirectSum_eq`):**
For arbitrary total search relations `R₁ : Assignment m → α → Prop` and
`R₂ : Assignment k → β → Prop`, deterministic decision-tree depth is strictly additive:
`minRelDTDepth (relDirectSum R₁ R₂) = minRelDTDepth R₁ + minRelDTDepth R₂`. -/
theorem dtDepth_relDirectSum_eq {m k : Nat} {α β : Type}
    (R₁ : Assignment m → α → Prop) (R₂ : Assignment k → β → Prop)
    (h₁ : ∀ x, ∃ a, R₁ x a) (h₂ : ∀ y, ∃ b, R₂ y b) :
    minRelDTDepth (relDirectSum R₁ R₂) (relDirectSum_total h₁ h₂) =
      minRelDTDepth R₁ h₁ + minRelDTDepth R₂ h₂ := by
  apply Nat.le_antisymm
  · obtain ⟨t₁, ht₁, hs₁⟩ := minRelDTDepthOn_spec R₁ h₁ (emptyPartial m)
    obtain ⟨t₂, ht₂, hs₂⟩ := minRelDTDepthOn_spec R₂ h₂ (emptyPartial k)
    apply minRelDTDepthOn_le
    refine ⟨seqQueryDT t₁ t₂, by
      dsimp only [minRelDTDepth]
      rw [seqQueryDT_depth]; omega, fun xy _ => ?_⟩
    rw [seqQueryDT_eval]
    exact ⟨hs₁ (leftSlice xy) (extendsPartial_empty _),
      hs₂ (rightSlice xy) (extendsPartial_empty _)⟩
  · obtain ⟨T, hTdep, hTsol⟩ :=
      minRelDTDepthOn_spec (relDirectSum R₁ R₂) (relDirectSum_total h₁ h₂) (emptyPartial (m + k))
    have hlb := directSum_adv_lb R₁ R₂ h₁ h₂ T (emptyPartial m) (emptyPartial k)
      (fun xy _ _ => hTsol xy (extendsPartial_empty xy))
    exact Nat.le_trans hlb hTdep

/-! ## Section 2: GPW-Lifted Block-Composition and Direct-Sum Communication Bounds -/

/-- **Lifted Block-Composition Lower Bound (`drmnpr_lifted_blockComp_cc_lb`):**
Combining `dtDepth_blockComp_eq` with `GPWQueryToCommLiftingTheorem.gpw_lifting_bool_fn`, every
cost-`c` deterministic communication protocol computing `(f ⋄ g) ∘ Ind_{M^5}^{m·k}`
(`1 ≤ m`, `1 ≤ k`, `256 * (m * k) ≤ M`) satisfies
`(minDTDepth f * minDTDepth g) * Nat.log 2 (M ^ 5) ≤ 12 * c`. -/
theorem drmnpr_lifted_blockComp_cc_lb {m k M c : Nat} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hM : 256 * (m * k) ≤ M)
    (f : Assignment m → Bool) (g : Assignment k → Bool)
    (hcc : HasCCCost (liftedFn (blockComp f g) (M ^ 5)) c) :
    (minDTDepth f * minDTDepth g) * Nat.log 2 (M ^ 5) ≤ 12 * c := by
  have hmk : 1 ≤ m * k := Nat.mul_pos hm hk
  obtain ⟨d, hdt, _, hmul5⟩ := gpw_lifting_bool_fn hmk hM hcc
  have hmin_le : minDTDepth (blockComp f g) ≤ d := by
    obtain ⟨t, ht, hc⟩ := hdt
    exact minDTDepthOn_le ⟨t, ht, fun x _ => hc x⟩
  rw [dtDepth_blockComp_eq hk f g] at hmin_le
  exact Nat.le_trans (Nat.mul_le_mul_right _ hmin_le) hmul5

/-- Matching pointer-transmission upper bound for `(f ⋄ g) ∘ Ind_m^{m·k}`. -/
theorem drmnpr_lifted_blockComp_cc_ub {m k gsz : Nat} (hk : 0 < k) (hgsz : 0 < gsz)
    (f : Assignment m → Bool) (g : Assignment k → Bool) :
    HasCCCost (liftedFn (blockComp f g) gsz)
      ((minDTDepth f * minDTDepth g) * (Nat.log 2 gsz + 2)) := by
  obtain ⟨t, ht, hc⟩ := minDTDepthOn_spec (blockComp f g) (emptyPartial (m * k))
  have hdt : HasDTDepth (blockComp f g) (minDTDepth f * minDTDepth g) :=
    ⟨t, by
      have hmin : minDTDepth (blockComp f g) = minDTDepth f * minDTDepth g :=
        dtDepth_blockComp_eq hk f g
      dsimp only [minDTDepth] at hmin ⊢
      omega, fun x => hc x (extendsPartial_empty x)⟩
  exact gpw_trivial_cc_upper_bound_fn hgsz hdt

/-- **Lifted Additive Direct-Sum Lower Bound (`drmnpr_lifted_directSum_cc_lb`):**
Combining `dtDepth_relDirectSum_eq` with `GPWQueryToCommLiftingTheorem.gpw_lifting_rel`, every
cost-`c` deterministic communication protocol solving `(R₁ × R₂) ∘ Ind_{M^5}^{m + k}`
(`1 ≤ m + k`, `256 * (m + k) ≤ M`) satisfies
`(minRelDTDepth R₁ + minRelDTDepth R₂) * Nat.log 2 (M ^ 5) ≤ 12 * c`. -/
theorem drmnpr_lifted_directSum_cc_lb {m k M c : Nat} {α β : Type}
    (hmk : 1 ≤ m + k) (hM : 256 * (m + k) ≤ M)
    (R₁ : Assignment m → α → Prop) (R₂ : Assignment k → β → Prop)
    (h₁ : ∀ x, ∃ a, R₁ x a) (h₂ : ∀ y, ∃ b, R₂ y b)
    (hcc : HasRelCCCost (liftedRel (relDirectSum R₁ R₂) (M ^ 5)) c) :
    (minRelDTDepth R₁ h₁ + minRelDTDepth R₂ h₂) * Nat.log 2 (M ^ 5) ≤ 12 * c := by
  obtain ⟨d, hdt, _, hmul5⟩ := gpw_lifting_rel hmk hM hcc
  have hmin_le : minRelDTDepth (relDirectSum R₁ R₂) (relDirectSum_total h₁ h₂) ≤ d := by
    obtain ⟨t, ht, hs⟩ := hdt
    exact minRelDTDepthOn_le ⟨t, ht, fun xy _ => hs xy⟩
  rw [dtDepth_relDirectSum_eq R₁ R₂ h₁ h₂] at hmin_le
  exact Nat.le_trans (Nat.mul_le_mul_right _ hmin_le) hmul5

/-- Matching pointer-transmission upper bound for `(R₁ × R₂) ∘ Ind_gsz^{m + k}`. -/
theorem drmnpr_lifted_directSum_cc_ub {m k gsz : Nat} {α β : Type} (hgsz : 0 < gsz)
    (R₁ : Assignment m → α → Prop) (R₂ : Assignment k → β → Prop)
    (h₁ : ∀ x, ∃ a, R₁ x a) (h₂ : ∀ y, ∃ b, R₂ y b) :
    HasRelCCCost (liftedRel (relDirectSum R₁ R₂) gsz)
      ((minRelDTDepth R₁ h₁ + minRelDTDepth R₂ h₂) * (Nat.log 2 gsz + 2)) := by
  obtain ⟨t, ht, hs⟩ :=
    minRelDTDepthOn_spec (relDirectSum R₁ R₂) (relDirectSum_total h₁ h₂) (emptyPartial (m + k))
  have hdt : HasRelDTDepth (relDirectSum R₁ R₂) (minRelDTDepth R₁ h₁ + minRelDTDepth R₂ h₂) :=
    ⟨t, by
      have hmin : minRelDTDepth (relDirectSum R₁ R₂) (relDirectSum_total h₁ h₂) =
          minRelDTDepth R₁ h₁ + minRelDTDepth R₂ h₂ :=
        dtDepth_relDirectSum_eq R₁ R₂ h₁ h₂
      dsimp only [minRelDTDepth] at hmin ⊢
      omega, fun xy => hs xy (extendsPartial_empty xy)⟩
  exact gpw_trivial_cc_upper_bound_rel hgsz hdt

/-! ## Section 3: dRMNPR Monotone `KW^+` Lifting and Semi-Monotone KRW Bridge -/

/-- Convert a `CommProtocol` to a `DetCommProtocol` preserving communication depth identically. -/
def commToDetComm {X Y α : Type} : CommProtocol X Y α → DetCommProtocol X Y α
  | .leaf a => .leaf a
  | .alice bit onF onT => .alice bit (commToDetComm onF) (commToDetComm onT)
  | .bob bit onF onT => .bob bit (commToDetComm onF) (commToDetComm onT)

/-- `commToDetComm` preserves protocol outputs identically. -/
@[simp] theorem commToDetComm_eval {X Y α : Type} (p : CommProtocol X Y α) (x : X) (y : Y) :
    (commToDetComm p).eval x y = p.run x y := by
  induction p with
  | leaf _ => rfl
  | alice bit onF onT ihF ihT =>
      dsimp only [commToDetComm, DetCommProtocol.eval, CommProtocol.run]
      cases bit x <;> simp [ihF, ihT]
  | bob bit onF onT ihF ihT =>
      dsimp only [commToDetComm, DetCommProtocol.eval, CommProtocol.run]
      cases bit y <;> simp [ihF, ihT]

/-- `commToDetComm` preserves depth (`ccCost = depth`) identically. -/
@[simp] theorem commToDetComm_ccCost {X Y α : Type} (p : CommProtocol X Y α) :
    (commToDetComm p).ccCost = p.depth := by
  induction p with
  | leaf _ => rfl
  | alice _ _ _ ihF ihT => simp [commToDetComm, DetCommProtocol.ccCost, CommProtocol.depth, ihF, ihT]
  | bob _ _ _ ihF ihT => simp [commToDetComm, DetCommProtocol.ccCost, CommProtocol.depth, ihF, ihT]

/-- The dRMNPR `KW^+` composed search game `mKW(f) ⋄ (R ∘ Ind_gsz^n)`: Alice holds `(a, X)` with
`f a = true` and `m` pointer blocks `X i : XDom n gsz`; Bob holds `(b, Y)` with `f b = false` and
`m` table blocks `Y i : YDom n gsz`. Valid outputs `(i, o)` must satisfy both `a i = true ∧ b i = false`
and `liftedRel R gsz (X i) (Y i) o`. -/
def kwPlusCompRel {m n gsz : Nat} {Out : Type}
    (R : Assignment n → Out → Prop)
    (ax : Assignment m × (Fin m → XDom n gsz))
    (by_ : Assignment m × (Fin m → YDom n gsz))
    (ans : Fin m × Out) : Prop :=
  semiMonoRelComp (liftedRel R gsz) ax by_ ans

/-- Correctness predicate for a protocol solving the dRMNPR `KW^+` game `mKW(f) ⋄ (R ∘ Ind_gsz^n)`. -/
def SolvesKWPlusComp {m n gsz : Nat} {Out : Type}
    (f : Assignment m → Bool) (R : Assignment n → Out → Prop)
    (p : CommProtocol (Assignment m × (Fin m → XDom n gsz))
      (Assignment m × (Fin m → YDom n gsz)) (Fin m × Out)) : Prop :=
  SolvesSemiMonoRelComp f (fun _ _ => True) (liftedRel R gsz) p

/-- **Zero-Bit Outer Monotone Projection for `KW^+` (`kwPlusComp_outer_projection`):**
For any non-empty `XDom n gsz`, `YDom n gsz` (`0 < gsz`) and total `R`, any protocol solving
`mKW(f) ⋄ (R ∘ Ind_gsz^n)` projects in `0` bits to a monotone `KWProtocol m` for `f`. -/
theorem kwPlusComp_outer_projection {m n gsz : Nat} {Out : Type} (hgsz : 0 < gsz)
    (f : Assignment m → Bool) (R : Assignment n → Out → Prop)
    (p : CommProtocol (Assignment m × (Fin m → XDom n gsz))
      (Assignment m × (Fin m → YDom n gsz)) (Fin m × Out))
    (hsol : SolvesKWPlusComp f R p) :
    ∃ πf : KWProtocol m, πf.depth ≤ p.depth ∧ πf.SolvesMonoKW f := by
  let x0 : Fin m → XDom n gsz := fun _ _ => ⟨0, hgsz⟩
  let y0 : Fin m → YDom n gsz := fun _ _ _ => false
  let πf : KWProtocol m :=
    commToKWProtocol ((p.pullback (fun a => (a, x0)) (fun b => (b, y0))).mapOut Prod.fst)
  refine ⟨πf, by simp [πf], fun a b ha hb => ?_⟩
  have hbf : f b = false := by cases h : f b <;> simp_all
  have hres := hsol (a, x0) (b, y0) ⟨⟨ha, hbf⟩, fun _ _ _ => trivial⟩
  have hrun : πf.run a b = (p.run (a, x0) (b, y0)).1 := by simp [πf]
  rw [hrun]
  exact ⟨hres.1, hres.2.1⟩

/-- **Zero-Bit Inner Lifted Projection for `KW^+` (`kwPlusComp_inner_lifted_projection`):**
For any non-constant outer `f : Assignment m → Bool`, any protocol solving
`mKW(f) ⋄ (R ∘ Ind_gsz^n)` projects in `0` bits to a deterministic communication protocol solving
`liftedRel R gsz`, yielding `minRelDTDepth R · log₂(M^5) ≤ 12 · p.depth` via GPW lifting. -/
theorem kwPlusComp_inner_lifted_projection {m n M : Nat} {Out : Type}
    (hn : 1 ≤ n) (hM : 256 * n ≤ M)
    (f : Assignment m → Bool) (hfNC : NonConstant f)
    (R : Assignment n → Out → Prop) (htot : ∀ z, ∃ o, R z o)
    (p : CommProtocol (Assignment m × (Fin m → XDom n (M ^ 5)))
      (Assignment m × (Fin m → YDom n (M ^ 5))) (Fin m × Out))
    (hsol : SolvesKWPlusComp f R p) :
    minRelDTDepth R htot * Nat.log 2 (M ^ 5) ≤ 12 * p.depth := by
  rcases hfNC with ⟨a₀, b₀, ha₀, hb₀⟩
  let pIn : CommProtocol (XDom n (M ^ 5)) (YDom n (M ^ 5)) Out :=
    (p.pullback (fun x => (a₀, fun _ => x)) (fun y => (b₀, fun _ => y))).mapOut Prod.snd
  have hcc : HasRelCCCost (liftedRel R (M ^ 5)) p.depth := by
    refine ⟨commToDetComm pIn, by simp [pIn], fun x y => ?_⟩
    rw [commToDetComm_eval]
    have hres := hsol (a₀, fun _ => x) (b₀, fun _ => y) ⟨⟨ha₀, hb₀⟩, fun _ _ _ => trivial⟩
    simpa [pIn] using hres.2.2
  obtain ⟨d, hdt, _, hmul5⟩ := gpw_lifting_rel hn hM hcc
  have hmin_le : minRelDTDepth R htot ≤ d := by
    obtain ⟨t, ht, hs⟩ := hdt
    exact minRelDTDepthOn_le ⟨t, ht, fun z _ => hs z⟩
  exact Nat.le_trans (Nat.mul_le_mul_right _ hmin_le) hmul5

/-- **dRMNPR Monotone `KW^+` Lifting Composition Bridge (`drmnpr_monotone_kw_lifting_composition`):**
Packages the three pillars of lifting-based monotone KRW composition:
1. Monotone `0`-bit block reduction `KW_m(f) ⋄ KW_m(g) ≤ KW_m(f ⋄ g)` for any monotone
   non-constant `g`;
2. Exact lifted direct-sum communication bound
   `(minRelDTDepth R₁ + minRelDTDepth R₂) · log₂(M^5) ≤ 12 · c` for `(R₁ × R₂) ∘ Ind_{M^5}^{m+k}`;
3. Simultaneous outer `minMonoDepth f ≤ p.depth` and inner lifted
   `minRelDTDepth R · log₂(M^5) ≤ 12 · p.depth` bounds for `KW^+` composition `mKW(f) ⋄ (R ∘ Ind)`. -/
theorem drmnpr_monotone_kw_lifting_composition {m k n M : Nat} {α β Out : Type}
    (hk : 0 < k) (hmk : 1 ≤ m + k) (hMmk : 256 * (m + k) ≤ M)
    (hn : 1 ≤ n) (hMn : 256 * n ≤ M)
    (f : Assignment m → Bool) (hfMono : IsMonotone f) (hfNC : NonConstant f)
    (g : Assignment k → Bool) (hgMono : IsMonotone g) (hgNC : NonConstant g)
    (R₁ : Assignment m → α → Prop) (hR₁ : ∀ x, ∃ a, R₁ x a)
    (R₂ : Assignment k → β → Prop) (hR₂ : ∀ y, ∃ b, R₂ y b)
    (R : Assignment n → Out → Prop) (hR : ∀ z, ∃ o, R z o) :
    (∀ π : KWProtocol (m * k), π.SolvesMonoKW (blockComp f g) →
      ∃ p : CommProtocol (Assignment m × (Fin m → Assignment k))
          (Assignment m × (Fin m → Assignment k)) (Fin m × Fin k),
        p.depth ≤ π.depth ∧ p.leafCount ≤ kwProtocolLeafCount π ∧
        p.SolvesRel (fun ax by_ => monoCompDomainA f g ax ∧ monoCompDomainB f g by_)
          (relComp (fun a b i => kwMonoRel a b i) (fun u v j => kwMonoRel u v j))) ∧
    (∀ c : Nat, HasRelCCCost (liftedRel (relDirectSum R₁ R₂) (M ^ 5)) c →
      (minRelDTDepth R₁ hR₁ + minRelDTDepth R₂ hR₂) * Nat.log 2 (M ^ 5) ≤ 12 * c) ∧
    (∀ p : CommProtocol (Assignment m × (Fin m → XDom n (M ^ 5)))
        (Assignment m × (Fin m → YDom n (M ^ 5))) (Fin m × Out),
      SolvesKWPlusComp f R p →
      minMonoDepth f ≤ p.depth ∧ minRelDTDepth R hR * Nat.log 2 (M ^ 5) ≤ 12 * p.depth) := by
  have hm : 0 < m := by
    rcases hfNC with ⟨x, y, hx, hy⟩
    by_contra hm0
    have h0 : m = 0 := by omega
    subst h0
    have : x = y := funext fun i => Fin.elim0 i
    rw [this, hy] at hx
    exact Bool.false_ne_true hx
  have hMpos : 0 < M ^ 5 := Nat.pow_pos (by omega)
  refine ⟨fun π hsol => monoKW_relComp_reduces_to_blockComp hk f g hgMono hgNC π hsol,
    fun c hcc => drmnpr_lifted_directSum_cc_lb hmk hMmk R₁ R₂ hR₁ hR₂ hcc,
    fun p hsol => ?_⟩
  obtain ⟨πf, hdep, hsolf⟩ := kwPlusComp_outer_projection hMpos f R p hsol
  have hmono_le : minMonoDepth f ≤ πf.depth := by
    have hiff := (PNP.MonotoneKWAndRazborovBarrier.kw_monotone_depth_iff hm f πf.depth).mp
      ⟨πf, Nat.le_refl _, hsolf⟩
    obtain ⟨φ, hφd, hφe⟩ := hiff
    exact Nat.le_trans (minMonoDepth_le_depth φ hφe) hφd
  exact ⟨Nat.le_trans hmono_le hdep,
    kwPlusComp_inner_lifted_projection hn hMn f hfNC R hR p hsol⟩

/-- **dRMNPR Semi-Monotone Lifting Composition Theorem (`drmnpr_semi_monotone_lifting_krw`):**
Pairs an outer monotone `mKW(f)` with an inner non-monotone universal relation `U_k` via
`SemiMonotoneKRWComposition.semiMono_gmww_depth_lower_bound`, yielding an unconditional additive
depth bound `minMonoDepth f + 4 * k ≤ 4 * p.depth + 4 * ((8 * (m / k) + 8) * (Nat.clog 2 m + 3)) + 5`,
and instantiates it with Raz–McKenzie lifted `pyrGenEval h (M^5)` (`drmnpr_pyrGen_semi_monotone_depth_lb`). -/
theorem drmnpr_semi_monotone_lifting_krw {m k : Nat} (hm : 0 < m) (hk : 0 < k)
    (f : Assignment m → Bool) (hfMono : IsMonotone f) (hfNC : NonConstant f)
    (p : CommProtocol ((Fin m → Assignment k) × Assignment m)
      ((Fin m → Assignment k) × Assignment m) (Option (Fin m × Fin k)))
    (hsol : SolvesSemiMonoUniv f k p) :
    minMonoDepth f + 4 * k ≤
      4 * p.depth + 4 * ((8 * (m / k) + 8) * (Nat.clog 2 m + 3)) + 5 :=
  semiMono_gmww_depth_lower_bound hm hk f hfMono hfNC p hsol

/-- Concrete lifted semi-monotone depth bound for `mKW(PyrGen(h, M^5)) ⋄ U_k`: combines
Raz–McKenzie lifting (`razMcKenzie_kw_pyrGen_depth_lb`) with semi-monotone GMWW composition
(`semiMono_pyrGen_univRel_depth_lb`). -/
theorem drmnpr_pyrGen_semi_monotone_depth_lb (h M k : Nat) (hh : 4 ≤ h) (hM : 256 * tri h ≤ M)
    (hk : 0 < k)
    (p : CommProtocol ((Fin (pyrGenVars h (M ^ 5)) → Assignment k) ×
        Assignment (pyrGenVars h (M ^ 5)))
      ((Fin (pyrGenVars h (M ^ 5)) → Assignment k) ×
        Assignment (pyrGenVars h (M ^ 5)))
      (Option (Fin (pyrGenVars h (M ^ 5)) × Fin k)))
    (hsol : SolvesSemiMonoUniv
      (pyrGenEval h (M ^ 5) (by omega)
        (Nat.pow_pos (by have := tri_pos (show 1 ≤ h by omega); omega))) k p) :
    (h - 1) * Nat.log 2 M + 8 * k ≤
      8 * p.depth +
        8 * ((8 * (pyrGenVars h (M ^ 5) / k) + 8) *
          (Nat.clog 2 (pyrGenVars h (M ^ 5)) + 3)) + 10 :=
  semiMono_pyrGen_univRel_depth_lb hh hM hk p hsol

/-! ## Section 4: Choice-Free Sharpness Witnesses (`decide`) -/

/-- Two-bit conjunction `AND₂`. -/
def and2Fn (u : Assignment 2) : Bool := u 0 && u 1

/-- Explicit optimal depth-`2` decision tree for `or2Fn`. -/
def or2DT : QueryDT 2 Bool :=
  .branch ⟨0, by decide⟩ fun b0 =>
    if b0 then .leaf true
    else .branch ⟨1, by decide⟩ fun b1 => .leaf b1

/-- Explicit optimal depth-`2` decision tree for `and2Fn`. -/
def and2DT : QueryDT 2 Bool :=
  .branch ⟨0, by decide⟩ fun b0 =>
    if b0 then .branch ⟨1, by decide⟩ fun b1 => .leaf b1
    else .leaf false

/-- Choice-free finite witness: `or2DT` and `and2DT` have depth `2`, compute `or2Fn`/`and2Fn`,
their block composition `composeQueryDT` computes `OR₂ ⋄ AND₂` in depth `4 = 2 * 2`, and their
sequential direct sum `seqQueryDT` computes `(OR₂, AND₂)` in depth `4 = 2 + 2`. -/
theorem drmnpr_query_comp_sharpness_decide :
    dtDepth or2DT = 2 ∧
    dtDepth and2DT = 2 ∧
    dtDepth (composeQueryDT or2DT and2DT) = 4 ∧
    dtDepth (seqQueryDT or2DT and2DT) = 4 ∧
    (∀ x : Assignment 2, or2DT.eval x = or2Fn x) ∧
    (∀ u : Assignment 2, and2DT.eval u = and2Fn u) ∧
    (∀ X : Assignment (2 * 2),
      (composeQueryDT or2DT and2DT).eval X = blockComp or2Fn and2Fn X) ∧
    (∀ xy : Assignment (2 + 2),
      (seqQueryDT or2DT and2DT).eval xy = (or2Fn (leftSlice xy), and2Fn (rightSlice xy))) := by
  have h1 : dtDepth or2DT = 2 ∧ dtDepth and2DT = 2 ∧
      dtDepth (composeQueryDT or2DT and2DT) = 4 ∧
      dtDepth (seqQueryDT or2DT and2DT) = 4 := by decide
  have h2 : ∀ b0 b1 : Bool,
      let x : Assignment 2 := fun i => match i.1 with | 0 => b0 | _ => b1
      or2DT.eval x = or2Fn x ∧ and2DT.eval x = and2Fn x := by decide
  have h4 : ∀ b0 b1 b2 b3 : Bool,
      let X : Assignment (2 * 2) := fun i =>
        match i.1 with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3
      (composeQueryDT or2DT and2DT).eval X = blockComp or2Fn and2Fn X := by decide
  have h5 : ∀ b0 b1 b2 b3 : Bool,
      let xy : Assignment (2 + 2) := fun i =>
        match i.1 with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3
      (seqQueryDT or2DT and2DT).eval xy = (or2Fn (leftSlice xy), and2Fn (rightSlice xy)) := by
    decide
  have eq2 : ∀ x : Assignment 2, x = (fun i => match i.1 with | 0 => x 0 | _ => x 1) := by
    intro x; funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have eq4 : ∀ {n : Nat} (hn : n = 4) (x : Assignment n),
      x = (fun i => match i.1 with
        | 0 => x ⟨0, by omega⟩ | 1 => x ⟨1, by omega⟩
        | 2 => x ⟨2, by omega⟩ | _ => x ⟨3, by omega⟩) := by
    intro n hn x; subst hn; funext i
    match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
  refine ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, ?_, ?_, ?_, ?_⟩
  · intro x; rw [eq2 x]; exact (h2 (x 0) (x 1)).1
  · intro u; rw [eq2 u]; exact (h2 (u 0) (u 1)).2
  · intro X; rw [eq4 rfl X]; exact h4 _ _ _ _
  · intro xy; rw [eq4 rfl xy]; exact h5 _ _ _ _

end PNP.DRMNPRMonotoneLiftingKRWCore
