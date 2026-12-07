/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Miller91PatternSyntaxCore
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Miller (1991) Flex–Flex Intersection, Flex–Rigid Pruning, MGU Minimality & Termination Measure

This module formalizes Dale Miller's three canonical higher-order pattern unification operations
for the `L_λ` fragment, proving soundness, Most General Unifier (`MGU`) minimality, and strict
decrease of the lexicographic termination measure `(mvarWeight ar E, eqsSize E)` (along with
free meta-variable elimination counts):

- **Dale Miller**, *"A Logic Programming Language with Lambda-Abstraction, Function Variables,
  and Simple Unification"*, *Journal of Logic and Computation* **1**(4):497–536 (July 1991),
  `doi:10.1093/logcom/1.4.497`.

## Main Operations & Theorems

1. **Equation Systems, `applyVar` Normalization & Termination Measure:**
   - Equation lists `Eqs := List (PTerm × PTerm)`, substitution application `psubstEqs`,
     unifier predicate `IsUnifier`, pattern & arity invariants (`IsPatternEqs`, `HasArityEqs`,
     `AllMVarsLtEqs`), and deduplicated meta-variable weight
     `mvarWeight ar E := (fmvEqsFinset E).sum (fun F => 1 + ar F)`.
   - Uniform `applyVar` characterization (`psubst_mvar_eq_applySpine_applyVar`,
     `applyVar_comp_eq_psubst`, `psubst_eq_of_applyVar_eq`) handling both bound and unbound
     meta-variables identically via `η`-expanded identity terms.
   - Strict Finset-weight decrease theorems for eliminating one meta-variable, shrinking one
     meta-variable's arity, and merging two meta-variables into one fresh intersection variable.
2. **Operation 1 — Flex–Flex Same-Head Intersection (`flexSameSubst`):**
   - For `F(x₁..x_n) =?= F(y₁..y_n)` (`xs.length = ys.length`, `xs ≠ ys`), binds
     `F ↦ λz₁..z_n. H(samePosRev xs ys)` retaining only positions where `x_i = y_i`.
   - Proves validity (`flexSameSubst_valid`), soundness (`flexSameSubst_sound`), strict arity
     reduction (`samePosRev_length_lt`), and MGU factoring (`flexSameSubst_mgu`).
3. **Operation 2 — Flex–Flex Distinct-Head Intersection (`flexDiffSubst`):**
   - For `F(x̄) =?= G(ȳ)` (`F ≠ G`), introduces fresh `H` over `commonBVars xs ys = xs ∩ ys`,
     binding both `F` and `G` to project onto the common bound variables.
   - Proves validity (`flexDiffSubst_valid`), soundness (`flexDiffSubst_sound`), strict meta-
     variable count and weight drop, and MGU factoring (`flexDiffSubst_mgu`).
4. **Operation 3 — Flex–Rigid Pruning, Occurs Check & Direct Solve (`scanPrune`,
   `pruneSingleSubst`, `flexRigidSolveSubst`, `prune`):**
   - `scanPrune d xs t` classifies a pattern term `t` into: (i) `ok` (`FreeBVarsIn d xs t`),
     (ii) `rigidEscape v d'` (provably zero unifiers: `rigidEscape_no_unifier`), or
     (iii) `needPrune G ys d'` (emits `pruneSingleSubst G ys d' xs H` strictly shrinking `G`'s
     arity while preserving MGU minimality: `pruneSingleSubst_mgu`).
   - Occurs-check impossibility (`occurs_no_unifier`): `F(xs) =?= t` has zero valid unifiers
     whenever `F ∈ fmv t` and `t` is not itself a meta-variable application.
   - Direct flex–rigid solve (`flexRigidSolveSubst`): when `F ∉ fmv t` and `scanPrune 0 xs t = .ok`,
     abstracts `t` over `xs` and binds `F ↦ λx̄. body`, proving soundness, MGU minimality, and
     elimination of `F` from `fmvEqs`.

## Prior Art & Credit

The three pattern-unification rules (flex–flex same-head, flex–flex distinct-head, and flex–rigid
pruning/occurs-check) originate in Dale Miller (1991 JLC, 1992) and were formulated functionally
by Tobias Nipkow (LICS 1993; Isabelle `Pattern`), Zhenyu Qian (1996), and Andreas Abel &
Brigitte Pientka (2011).
-/

namespace PNP.Miller91PruningRaisingMGUCore

open PNP.Miller91PatternSyntaxCore

/-- A finite unification problem: a list of term equations `s =?= t`. -/
abbrev Eqs := List (PTerm × PTerm)

/-- Apply substitution `σ` to every equation in `E`. -/
def psubstEqs (σ : PSubst) (E : Eqs) : Eqs :=
  E.map (fun p => (psubst σ p.1, psubst σ p.2))

/-- `σ` unifies equation system `E` iff `psubst σ s = psubst σ t` for every `(s, t) ∈ E`. -/
def IsUnifier (σ : PSubst) (E : Eqs) : Prop :=
  ∀ p ∈ E, psubst σ p.1 = psubst σ p.2

/-- Every term occurring on either side of every equation in `E` is a Miller `L_λ` pattern. -/
def IsPatternEqs (E : Eqs) : Prop :=
  ∀ p ∈ E, IsPattern p.1 ∧ IsPattern p.2

/-- Every term occurring in `E` respects arity assignment `ar`. -/
def HasArityEqs (ar : MVarId → Nat) (E : Eqs) : Prop :=
  ∀ p ∈ E, HasArity ar p.1 ∧ HasArity ar p.2

/-- List of all free meta-variables occurring across all equations in `E`. -/
def fmvEqs : Eqs → List MVarId
  | [] => []
  | (s, t) :: rest => fmv s ++ fmv t ++ fmvEqs rest

/-- Deduplicated finite set of free meta-variables occurring in `E`. -/
def fmvEqsFinset (E : Eqs) : Finset MVarId :=
  (fmvEqs E).toFinset

/-- Watermark bound: every meta-variable occurring in `E` is strictly below `bound`. -/
def AllMVarsLtEqs (bound : Nat) (E : Eqs) : Prop :=
  ∀ F ∈ fmvEqs E, F < bound

/-- Total syntactic term size across all equations in `E`. -/
def eqsSize : Eqs → Nat
  | [] => 0
  | (s, t) :: rest => termSize s + termSize t + eqsSize rest

/-- Meta-variable weight of `E` under arity map `ar`: `∑_{F ∈ fmv(E)} (1 + ar F)`.
Every substitution step strictly decreases `mvarWeight`. -/
def mvarWeight (ar : MVarId → Nat) (E : Eqs) : Nat :=
  (fmvEqsFinset E).sum (fun F => 1 + ar F)

/-- Membership characterization for `fmvEqs`. -/
theorem mem_fmvEqs_iff {F : MVarId} {E : Eqs} :
    F ∈ fmvEqs E ↔ ∃ p ∈ E, F ∈ fmv p.1 ∨ F ∈ fmv p.2 := by
  induction E with
  | nil => simp [fmvEqs]
  | cons p rest ih =>
    rcases p with ⟨s, t⟩
    simp only [fmvEqs, List.mem_append, ih, List.mem_cons, exists_eq_or_imp]

/-- Membership in `fmvEqsFinset E` iff membership in `fmvEqs E`. -/
@[simp] theorem mem_fmvEqsFinset_iff {F : MVarId} {E : Eqs} :
    F ∈ fmvEqsFinset E ↔ F ∈ fmvEqs E := by
  simp [fmvEqsFinset]

/-- `eqsSize` is additive over list append. -/
theorem eqsSize_append (E₁ E₂ : Eqs) :
    eqsSize (E₁ ++ E₂) = eqsSize E₁ + eqsSize E₂ := by
  induction E₁ with
  | nil => simp [eqsSize]
  | cons p rest ih =>
    rcases p with ⟨s, t⟩
    simp [eqsSize, ih]
    omega

/-- `eqsSize` of `args₁.zip args₂` is bounded by `termSizeList args₁ + termSizeList args₂`. -/
theorem eqsSize_zip_le (args₁ args₂ : List PTerm) :
    eqsSize (args₁.zip args₂) ≤
      termSize.termSizeList args₁ + termSize.termSizeList args₂ := by
  induction args₁ generalizing args₂ with
  | nil => simp [eqsSize]
  | cons a as ih =>
    cases args₂ with
    | nil => simp [eqsSize]
    | cons b bs =>
      simp only [List.zip_cons_cons, eqsSize, termSize.termSizeList]
      have := ih bs
      omega

/-- `fmvEqs (E₁ ++ E₂) = fmvEqs E₁ ++ fmvEqs E₂`. -/
theorem fmvEqs_append (E₁ E₂ : Eqs) :
    fmvEqs (E₁ ++ E₂) = fmvEqs E₁ ++ fmvEqs E₂ := by
  induction E₁ with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨s, t⟩
    simp [fmvEqs, ih, List.append_assoc]

/-- Updating `ar` at a fresh meta-variable `H ≥ bound` preserves `HasArityEqs`. -/
theorem hasArityEqs_update_fresh {ar : MVarId → Nat} {H k : Nat} {E : Eqs}
    (hlt : AllMVarsLtEqs H E) (ha : HasArityEqs ar E) :
    HasArityEqs (Function.update ar H k) E := by
  intro p hp
  have h1 : ∀ F ∈ fmv p.1, ar F = Function.update ar H k F := fun F hF => by
    have hltF : F < H := hlt F (mem_fmvEqs_iff.mpr ⟨p, hp, Or.inl hF⟩)
    exact (Function.update_of_ne (Nat.ne_of_lt hltF) k ar).symm
  have h2 : ∀ F ∈ fmv p.2, ar F = Function.update ar H k F := fun F hF => by
    have hltF : F < H := hlt F (mem_fmvEqs_iff.mpr ⟨p, hp, Or.inr hF⟩)
    exact (Function.update_of_ne (Nat.ne_of_lt hltF) k ar).symm
  exact ⟨(hasArity_congr h1).mp (ha p hp).1, (hasArity_congr h2).mp (ha p hp).2⟩

/-- `psubstEqs` preserves `IsPatternEqs`. -/
theorem isPatternEqs_psubstEqs {arIn arOut : MVarId → Nat} {σ : PSubst}
    (hσ : ValidSubst arIn arOut σ) {E : Eqs}
    (ha : HasArityEqs arIn E) (hp : IsPatternEqs E) :
    IsPatternEqs (psubstEqs σ E) := by
  intro q hq
  rcases List.mem_map.mp hq with ⟨p, hpE, rfl⟩
  exact ⟨isPattern_psubst hσ (ha p hpE).1 (hp p hpE).1,
         isPattern_psubst hσ (ha p hpE).2 (hp p hpE).2⟩

/-- `psubstEqs` maps `HasArityEqs arIn E` to `HasArityEqs arOut (psubstEqs σ E)`. -/
theorem hasArityEqs_psubstEqs {arIn arOut : MVarId → Nat} {σ : PSubst}
    (hσ : ValidSubst arIn arOut σ) {E : Eqs}
    (ha : HasArityEqs arIn E) (hp : IsPatternEqs E) :
    HasArityEqs arOut (psubstEqs σ E) := by
  intro q hq
  rcases List.mem_map.mp hq with ⟨p, hpE, rfl⟩
  exact ⟨hasArity_psubst hσ (ha p hpE).1 (hp p hpE).1,
         hasArity_psubst hσ (ha p hpE).2 (hp p hpE).2⟩

/-- `psubstEqs` commutes with `compSubst` on pattern equations. -/
theorem isUnifier_psubstEqs_iff {ar₁ ar₂ ar₃ : MVarId → Nat} {σ δ : PSubst}
    (hσ : ValidSubst ar₁ ar₂ σ) (hδ : ValidSubst ar₂ ar₃ δ) {E : Eqs}
    (ha : HasArityEqs ar₁ E) (hp : IsPatternEqs E) :
    IsUnifier δ (psubstEqs σ E) ↔ IsUnifier (compSubst δ σ) E := by
  constructor
  · intro h p hpE
    have hq := h (psubst σ p.1, psubst σ p.2) (List.mem_map_of_mem hpE)
    dsimp only at hq
    rw [← psubst_comp hσ hδ (ha p hpE).1 (hp p hpE).1,
        ← psubst_comp hσ hδ (ha p hpE).2 (hp p hpE).2]
    exact hq
  · intro h q hq
    rcases List.mem_map.mp hq with ⟨p, hpE, rfl⟩
    dsimp only
    rw [psubst_comp hσ hδ (ha p hpE).1 (hp p hpE).1,
        psubst_comp hσ hδ (ha p hpE).2 (hp p hpE).2]
    exact h p hpE

/-! ### Uniform `applyVar` Algebra (Unifying Bound and Unbound Meta-Variables) -/

/-- Helper: mapping a function that fixes every member of `l` returns `l`. -/
private theorem list_map_self {α : Type*} {f : α → α} {l : List α}
    (h : ∀ a ∈ l, f a = a) : l.map f = l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp [h a (by simp), ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

/-- The `η`-expanded identity term `λu₀..u_{n-1}. F(u₀..u_{n-1})`. -/
def idTerm (F : MVarId) (n : Nat) : PTerm :=
  PTerm.lams n (.mvar F ((List.range n).reverse.map PTerm.bvar))

/-- Instantiating `b` with the identity bound-variable environment `[0, 1, ..., n-1]` is the
identity on every `ClosedAt (d + n)` term `b`. -/
theorem substEnv_range_id {d n : Nat} {b : PTerm} (hc : ClosedAt (d + n) b) :
    substEnv d ((List.range n).map PTerm.bvar) b = b := by
  match b with
  | .lam body =>
    simp only [ClosedAt] at hc
    simp only [substEnv]
    have hc' : ClosedAt ((d + 1) + n) body := by
      have : d + 1 + n = d + n + 1 := by omega
      rw [this]; exact hc
    exact congrArg PTerm.lam (substEnv_range_id (b := body) hc')
  | .rigid (.const c) args =>
    simp only [ClosedAt, closedAtList_iff] at hc
    simp only [substEnv, substEnvList_eq_map]
    congr 1
    exact list_map_self (fun a ha => substEnv_range_id (b := a) (hc a ha))
  | .mvar mv args =>
    simp only [ClosedAt, closedAtList_iff] at hc
    simp only [substEnv, substEnvList_eq_map]
    congr 1
    exact list_map_self (fun a ha => substEnv_range_id (b := a) (hc a ha))
  | .rigid (.bvar i) args =>
    simp only [ClosedAt, closedAtList_iff] at hc
    rw [substEnv_bvars_rigid_bvar]
    congr 1
    · congr 1
      dsimp only [BVarId] at i hc ⊢
      simp only [renBVar, List.length_range]
      by_cases hi : i < d
      · simp [hi]
      · have hlt : i - d < n := by have := hc.1; omega
        simp only [hi, ↓reduceIte, hlt, ↓reduceDIte, List.getElem_range]
        omega
    · exact list_map_self (fun a ha => substEnv_range_id (b := a) (hc.2 a ha))
termination_by sizeOf b

/-- Applying `idTerm F xs.length` to `xs.map PTerm.bvar` yields `.mvar F (xs.map PTerm.bvar)`. -/
theorem applySpine_idTerm (F : MVarId) (xs : List BVarId) :
    applySpine (idTerm F xs.length) (xs.map PTerm.bvar) = .mvar F (xs.map PTerm.bvar) := by
  unfold idTerm
  have hlen : xs.length = (xs.map PTerm.bvar).length := by simp
  rw [hlen, applySpine_lams]
  have hrx : (xs.map PTerm.bvar).reverse = xs.reverse.map PTerm.bvar := (List.map_reverse).symm
  rw [hrx]
  simp only [substEnv, substEnvList_eq_map, List.map_map]
  congr 1
  refine List.ext_getElem (by simp) (fun k h1 h2 => ?_)
  simp only [List.getElem_map, Function.comp, substEnv_bvars_bvar]
  congr 1
  have hk : k < xs.length := by simpa using h2
  have hrev_get : (List.range (xs.map PTerm.bvar).length).reverse[k]'(by simpa using hk) =
      xs.length - 1 - k := by
    rw [List.getElem_reverse]
    simp [List.getElem_range]
  rw [hrev_get]
  have hlt : xs.length - 1 - k < xs.reverse.length := by simp; omega
  simp only [renBVar, Nat.not_lt_zero, ↓reduceIte, hlt, ↓reduceDIte, Nat.sub_zero, Nat.add_zero]
  rw [List.getElem_reverse]
  congr 1
  omega

/-- Applying a valid substitution `θ` to `idTerm v (ar v)` equals `applyVar θ ar v`. -/
theorem psubst_idTerm_eq_applyVar {ar arOut : MVarId → Nat} {θ : PSubst}
    (hθ : ValidSubst ar arOut θ) (v : MVarId) :
    psubst θ (idTerm v (ar v)) = applyVar θ ar v := by
  simp only [idTerm, applyVar, psubst_lams, psubst, psubstList_eq_map, psubst_map_bvar]
  cases hlook : lookupSubst θ v with
  | none => rfl
  | some u =>
    dsimp only
    obtain ⟨hcu, _, _, hlamu⟩ := hθ.bound_ok v u hlook
    have hlamu' : ((List.range (ar v)).reverse.map PTerm.bvar).length ≤ leadingLams u := by
      simpa using hlamu
    obtain ⟨bv, rfl, happv⟩ := applySpine_of_le_leadingLams hlamu'
    rw [happv]
    have hlenv : ((List.range (ar v)).reverse.map PTerm.bvar).length = ar v := by simp
    rw [hlenv] at hcu ⊢
    rw [closedAt_lams, Nat.zero_add] at hcu
    have hrevv : ((List.range (ar v)).reverse.map PTerm.bvar).reverse =
        (List.range (ar v)).map PTerm.bvar := by
      rw [← List.map_reverse, List.reverse_reverse]
    rw [hrevv]
    have hcv' : ClosedAt (0 + ar v) bv := by simpa using hcu
    rw [substEnv_range_id hcv']

/-- Every `applyVar θ ar F` for a valid substitution `θ` is closed, a pattern, respects `arOut`,
and has at least `ar F` leading `λ`s. -/
theorem applyVar_valid {ar arOut : MVarId → Nat} {θ : PSubst}
    (hθ : ValidSubst ar arOut θ) (F : MVarId) :
    ClosedAt 0 (applyVar θ ar F) ∧
      IsPattern (applyVar θ ar F) ∧
      HasArity arOut (applyVar θ ar F) ∧
      ar F ≤ leadingLams (applyVar θ ar F) := by
  unfold applyVar
  cases hlook : lookupSubst θ F with
  | some u => exact hθ.bound_ok F u hlook
  | none =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [closedAt_lams, Nat.zero_add]
      simp only [ClosedAt, closedAtList_iff]
      intro a ha
      rcases List.mem_map.mp ha with ⟨i, hi, rfl⟩
      exact ⟨List.mem_range.mp (List.mem_reverse.mp hi), trivial⟩
    · rw [isPattern_lams]
      exact ⟨(List.range (ar F)).reverse, rfl, List.nodup_reverse.mpr List.nodup_range⟩
    · rw [hasArity_lams]
      simp only [HasArity, hasArityList_iff, List.length_map, List.length_reverse,
        List.length_range]
      refine ⟨hθ.unbound_arity F hlook, fun a ha => ?_⟩
      rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
      exact hasArity_bvar arOut i
    · rw [leadingLams_lams]; omega

/-- Uniform action of `psubst θ` on a pattern meta-variable application via `applyVar`. -/
theorem psubst_mvar_eq_applySpine_applyVar {ar : MVarId → Nat} (θ : PSubst) (F : MVarId)
    {xs : List BVarId} (hlen : xs.length = ar F) :
    psubst θ (.mvar F (xs.map PTerm.bvar)) = applySpine (applyVar θ ar F) (xs.map PTerm.bvar) := by
  simp only [psubst, psubstList_eq_map, psubst_map_bvar, applyVar]
  cases hlook : lookupSubst θ F with
  | some u => rfl
  | none =>
    rw [← hlen]
    exact (applySpine_idTerm F xs).symm

/-- `psubst δ (applyVar σ ar₁ F) = applyVar (compSubst δ σ) ar₁ F` for valid substitutions. -/
theorem psubst_applyVar_eq_comp {ar₁ ar₂ ar₃ : MVarId → Nat} {σ δ : PSubst}
    (hσ : ValidSubst ar₁ ar₂ σ) (hδ : ValidSubst ar₂ ar₃ δ) (F : MVarId) :
    psubst δ (applyVar σ ar₁ F) = applyVar (compSubst δ σ) ar₁ F := by
  unfold applyVar
  rw [lookupSubst_comp]
  cases h1 : lookupSubst σ F with
  | some u => rfl
  | none =>
    have harEq : ar₁ F = ar₂ F := hσ.unbound_arity F h1
    rw [harEq]
    exact psubst_idTerm_eq_applyVar hδ F

/-- Two valid substitutions with identical `applyVar` across potentially distinct arity maps
agreeing on `fmv t` act identically on `t`. -/
theorem psubst_eq_of_applyVar_eq_across {a₁ a₂ b₁ b₂ : MVarId → Nat} {s₁ s₂ : PSubst}
    (hs₁ : ValidSubst a₁ b₁ s₁) (hs₂ : ValidSubst a₂ b₂ s₂)
    {t : PTerm} (ha₁ : HasArity a₁ t) (ha₂ : HasArity a₂ t) (hp : IsPattern t)
    (heq : ∀ v ∈ fmv t, applyVar s₁ a₁ v = applyVar s₂ a₂ v) :
    psubst s₁ t = psubst s₂ t := by
  match t with
  | .lam body =>
    simp only [psubst]
    exact congrArg PTerm.lam
      (psubst_eq_of_applyVar_eq_across hs₁ hs₂ (t := body) ha₁ ha₂ hp heq)
  | .rigid hd args =>
    simp only [HasArity, hasArityList_iff] at ha₁ ha₂
    simp only [IsPattern, isPatternList_iff] at hp
    simp only [psubst, psubstList_eq_map]
    congr 1
    exact List.map_congr_left (fun a hmem =>
      psubst_eq_of_applyVar_eq_across hs₁ hs₂ (t := a) (ha₁ a hmem) (ha₂ a hmem) (hp a hmem)
        (fun v hv => heq v (mem_fmvList_iff.mpr ⟨a, hmem, hv⟩)))
  | .mvar mv args =>
    rcases hp with ⟨zs, rfl, _⟩
    have hl1 : zs.length = a₁ mv := by simpa using ha₁.1
    have hl2 : zs.length = a₂ mv := by simpa using ha₂.1
    rw [psubst_mvar_eq_applySpine_applyVar s₁ mv hl1,
        psubst_mvar_eq_applySpine_applyVar s₂ mv hl2,
        heq mv (by simp [fmv])]
termination_by sizeOf t

/-- `FreeBVarsIn d zs s` with all `z ∈ zs` strictly below `n` implies `ClosedAt (d + n) s`. -/
theorem freeBVarsIn_lt_imp_closedAt {d n : Nat} {zs : List BVarId} {s : PTerm}
    (hf : FreeBVarsIn d zs s) (hbnd : ∀ z ∈ zs, z < n) : ClosedAt (d + n) s := by
  match s with
  | .lam body =>
    simp only [FreeBVarsIn] at hf
    simp only [ClosedAt]
    have h1 := freeBVarsIn_lt_imp_closedAt (s := body) hf hbnd
    have heq : d + 1 + n = d + n + 1 := by omega
    rwa [← heq]
  | .rigid (.bvar i) args =>
    simp only [FreeBVarsIn, freeBVarsInList_iff] at hf
    simp only [ClosedAt, closedAtList_iff]
    refine ⟨?_, fun a ha => freeBVarsIn_lt_imp_closedAt (s := a) (hf.2 a ha) hbnd⟩
    dsimp only [BVarId] at i zs hf hbnd ⊢
    rcases hf.1 with hlt | hmem
    · omega
    · have := hbnd (i - d) hmem; omega
  | .rigid (.const _) args =>
    simp only [FreeBVarsIn, freeBVarsInList_iff] at hf
    simp only [ClosedAt, closedAtList_iff]
    exact fun a ha => freeBVarsIn_lt_imp_closedAt (s := a) (hf a ha) hbnd
  | .mvar _ args =>
    simp only [FreeBVarsIn, freeBVarsInList_iff] at hf
    simp only [ClosedAt, closedAtList_iff]
    exact fun a ha => freeBVarsIn_lt_imp_closedAt (s := a) (hf a ha) hbnd
termination_by sizeOf s

/-- Two valid substitutions with identical `applyVar` on every `F ∈ fmv t` act identically on `t`. -/
theorem psubst_eq_of_applyVar_eq {ar ar₁ ar₂ : MVarId → Nat} {σ₁ σ₂ : PSubst}
    (hσ₁ : ValidSubst ar ar₁ σ₁) (hσ₂ : ValidSubst ar ar₂ σ₂)
    {t : PTerm} (ha : HasArity ar t) (hp : IsPattern t)
    (heq : ∀ F ∈ fmv t, applyVar σ₁ ar F = applyVar σ₂ ar F) :
    psubst σ₁ t = psubst σ₂ t :=
  psubst_eq_of_applyVar_eq_across hσ₁ hσ₂ ha ha hp heq

/-! ### Meta-Variable Occurrence & Weight-Decrease Lemmas -/

/-- Any meta-variable occurring in `psubst σ t` either was unbound in `σ` and occurred in `t`,
or occurred in the RHS `u` of some binding `(F, u)` of `σ` with `F ∈ fmv t`. -/
theorem mem_fmv_psubst {arIn arOut : MVarId → Nat} {σ : PSubst}
    (hσ : ValidSubst arIn arOut σ) {t : PTerm}
    (ha : HasArity arIn t) (hp : IsPattern t) {K : MVarId}
    (hK : K ∈ fmv (psubst σ t)) :
    (K ∈ fmv t ∧ lookupSubst σ K = none) ∨
      ∃ F ∈ fmv t, ∃ u, lookupSubst σ F = some u ∧ K ∈ fmv u := by
  match t with
  | .lam body =>
    exact mem_fmv_psubst hσ (t := body) ha hp hK
  | .rigid hd args =>
    simp only [HasArity, hasArityList_iff] at ha
    simp only [IsPattern, isPatternList_iff] at hp
    simp only [psubst, psubstList_eq_map, fmv, mem_fmvList_iff] at hK
    rcases hK with ⟨a', ha', hKa'⟩
    rcases List.mem_map.mp ha' with ⟨a, haE, rfl⟩
    rcases mem_fmv_psubst hσ (t := a) (ha a haE) (hp a haE) hKa' with
      ⟨hKa, hnone⟩ | ⟨F, hFa, u, hlook, hKu⟩
    · exact Or.inl ⟨mem_fmvList_iff.mpr ⟨a, haE, hKa⟩, hnone⟩
    · exact Or.inr ⟨F, mem_fmvList_iff.mpr ⟨a, haE, hFa⟩, u, hlook, hKu⟩
  | .mvar mv args =>
    rcases hp with ⟨xs, rfl, _⟩
    simp only [psubst, psubstList_eq_map, psubst_map_bvar] at hK
    cases hlook : lookupSubst σ mv with
    | none =>
      rw [hlook] at hK
      dsimp only at hK
      simp only [fmv, fmvList_map_bvar, List.mem_singleton] at hK
      subst hK
      exact Or.inl ⟨by simp [fmv], hlook⟩
    | some u =>
      rw [hlook] at hK
      dsimp only at hK
      obtain ⟨_, _, _, hlam⟩ := hσ.bound_ok mv u hlook
      have hlen : (xs.map PTerm.bvar).length = arIn mv := ha.1
      rw [← hlen] at hlam
      obtain ⟨body, rfl, happ⟩ := applySpine_of_le_leadingLams hlam
      rw [happ] at hK
      have hrev : (xs.map PTerm.bvar).reverse = xs.reverse.map PTerm.bvar :=
        (List.map_reverse).symm
      rw [hrev, fmv_substEnv_bvars] at hK
      refine Or.inr ⟨mv, by simp [fmv], PTerm.lams (xs.map PTerm.bvar).length body, hlook, ?_⟩
      simpa [fmv_lams] using hK
termination_by sizeOf t

/-- Corollary of `mem_fmv_psubst` lifted to equation lists. -/
theorem mem_fmvEqs_psubstEqs {arIn arOut : MVarId → Nat} {σ : PSubst}
    (hσ : ValidSubst arIn arOut σ) {E : Eqs}
    (ha : HasArityEqs arIn E) (hp : IsPatternEqs E) {K : MVarId}
    (hK : K ∈ fmvEqs (psubstEqs σ E)) :
    (K ∈ fmvEqs E ∧ lookupSubst σ K = none) ∨
      ∃ F ∈ fmvEqs E, ∃ u, lookupSubst σ F = some u ∧ K ∈ fmv u := by
  rw [mem_fmvEqs_iff] at hK
  rcases hK with ⟨q, hq, hKq⟩
  rcases List.mem_map.mp hq with ⟨p, hpE, rfl⟩
  dsimp only at hKq
  rcases hKq with h1 | h2
  · rcases mem_fmv_psubst hσ (ha p hpE).1 (hp p hpE).1 h1 with
      ⟨hKp, hnone⟩ | ⟨F, hFp, u, hlook, hKu⟩
    · exact Or.inl ⟨mem_fmvEqs_iff.mpr ⟨p, hpE, Or.inl hKp⟩, hnone⟩
    · exact Or.inr ⟨F, mem_fmvEqs_iff.mpr ⟨p, hpE, Or.inl hFp⟩, u, hlook, hKu⟩
  · rcases mem_fmv_psubst hσ (ha p hpE).2 (hp p hpE).2 h2 with
      ⟨hKp, hnone⟩ | ⟨F, hFp, u, hlook, hKu⟩
    · exact Or.inl ⟨mem_fmvEqs_iff.mpr ⟨p, hpE, Or.inr hKp⟩, hnone⟩
    · exact Or.inr ⟨F, mem_fmvEqs_iff.mpr ⟨p, hpE, Or.inr hFp⟩, u, hlook, hKu⟩

/-- **Weight Decrease 1 (Monotonicity):** `fmvEqsFinset E' ⊆ fmvEqsFinset E` implies
`mvarWeight ar E' ≤ mvarWeight ar E`. -/
theorem mvarWeight_le_of_subset {ar : MVarId → Nat} {E E' : Eqs}
    (hsub : fmvEqsFinset E' ⊆ fmvEqsFinset E) :
    mvarWeight ar E' ≤ mvarWeight ar E :=
  Finset.sum_le_sum_of_subset hsub

/-- **Weight Decrease 2 (Eliminate One Meta-Variable):** Removing `F ∈ fmvEqsFinset E` without
introducing new variables strictly decreases both `mvarWeight` and `(fmvEqsFinset E).card`. -/
theorem mvarWeight_lt_of_elim_one {ar : MVarId → Nat} {E E' : Eqs} {F : MVarId}
    (hF : F ∈ fmvEqsFinset E)
    (hsub : fmvEqsFinset E' ⊆ (fmvEqsFinset E).erase F) :
    mvarWeight ar E' < mvarWeight ar E ∧
      (fmvEqsFinset E').card < (fmvEqsFinset E).card := by
  have hsum : (fmvEqsFinset E').sum (fun v => 1 + ar v) ≤
      ((fmvEqsFinset E).erase F).sum (fun v => 1 + ar v) :=
    Finset.sum_le_sum_of_subset hsub
  have hadd := Finset.add_sum_erase (fmvEqsFinset E) (fun v => 1 + ar v) hF
  have hcard : (fmvEqsFinset E').card ≤ ((fmvEqsFinset E).erase F).card :=
    Finset.card_le_card hsub
  have herase : ((fmvEqsFinset E).erase F).card = (fmvEqsFinset E).card - 1 :=
    Finset.card_erase_of_mem hF
  have hpos : 0 < (fmvEqsFinset E).card := Finset.card_pos.mpr ⟨F, hF⟩
  constructor
  · unfold mvarWeight; omega
  · omega

/-- **Weight Decrease 3 (Shrink One Meta-Variable's Arity):** Replacing `F ∈ fmvEqsFinset E`
with fresh `H ∉ fmvEqsFinset E` of strictly smaller arity `ar' H < ar F` strictly decreases
`mvarWeight`. -/
theorem mvarWeight_lt_of_shrink_one {ar ar' : MVarId → Nat} {E E' : Eqs} {F H : MVarId}
    (hF : F ∈ fmvEqsFinset E) (hH : H ∉ fmvEqsFinset E)
    (har' : ∀ v, v ≠ H → ar' v = ar v)
    (hlt : ar' H < ar F)
    (hsub : fmvEqsFinset E' ⊆ insert H ((fmvEqsFinset E).erase F)) :
    mvarWeight ar' E' < mvarWeight ar E := by
  have hsum1 : (fmvEqsFinset E').sum (fun v => 1 + ar' v) ≤
      (insert H ((fmvEqsFinset E).erase F)).sum (fun v => 1 + ar' v) :=
    Finset.sum_le_sum_of_subset hsub
  have hHnot : H ∉ (fmvEqsFinset E).erase F := fun h => hH (Finset.mem_of_mem_erase h)
  rw [Finset.sum_insert hHnot] at hsum1
  have hcongr : ((fmvEqsFinset E).erase F).sum (fun v => 1 + ar' v) =
      ((fmvEqsFinset E).erase F).sum (fun v => 1 + ar v) := by
    refine Finset.sum_congr rfl (fun v hv => ?_)
    have hne : v ≠ H := fun heq => hHnot (heq ▸ hv)
    rw [har' v hne]
  rw [hcongr] at hsum1
  have hadd := Finset.add_sum_erase (fmvEqsFinset E) (fun v => 1 + ar v) hF
  unfold mvarWeight
  omega

/-- **Weight Decrease 4 (Merge Two Distinct Meta-Variables):** Replacing distinct
`F, G ∈ fmvEqsFinset E` with fresh `H ∉ fmvEqsFinset E` of arity `ar' H ≤ ar F` strictly
decreases BOTH `mvarWeight` and `(fmvEqsFinset E).card`. -/
theorem mvarWeight_lt_of_merge_two {ar ar' : MVarId → Nat} {E E' : Eqs} {F G H : MVarId}
    (hF : F ∈ fmvEqsFinset E) (hG : G ∈ fmvEqsFinset E) (hFG : F ≠ G)
    (hH : H ∉ fmvEqsFinset E)
    (har' : ∀ v, v ≠ H → ar' v = ar v)
    (hle : ar' H ≤ ar F)
    (hsub : fmvEqsFinset E' ⊆ insert H (((fmvEqsFinset E).erase F).erase G)) :
    mvarWeight ar' E' < mvarWeight ar E ∧
      (fmvEqsFinset E').card < (fmvEqsFinset E).card := by
  have hG' : G ∈ (fmvEqsFinset E).erase F := Finset.mem_erase.mpr ⟨hFG.symm, hG⟩
  have hHnot : H ∉ ((fmvEqsFinset E).erase F).erase G := fun h =>
    hH (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  have hsum1 : (fmvEqsFinset E').sum (fun v => 1 + ar' v) ≤
      (insert H (((fmvEqsFinset E).erase F).erase G)).sum (fun v => 1 + ar' v) :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_insert hHnot] at hsum1
  have hcongr : (((fmvEqsFinset E).erase F).erase G).sum (fun v => 1 + ar' v) =
      (((fmvEqsFinset E).erase F).erase G).sum (fun v => 1 + ar v) := by
    refine Finset.sum_congr rfl (fun v hv => ?_)
    have hne : v ≠ H := fun heq => hHnot (heq ▸ hv)
    rw [har' v hne]
  rw [hcongr] at hsum1
  have hadd1 := Finset.add_sum_erase (fmvEqsFinset E) (fun v => 1 + ar v) hF
  have hadd2 := Finset.add_sum_erase ((fmvEqsFinset E).erase F) (fun v => 1 + ar v) hG'
  have hcard1 : (fmvEqsFinset E').card ≤ (insert H (((fmvEqsFinset E).erase F).erase G)).card :=
    Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hHnot, Finset.card_erase_of_mem hG',
      Finset.card_erase_of_mem hF] at hcard1
  have hcard_ge : 2 ≤ (fmvEqsFinset E).card := by
    have hpair : ({F, G} : Finset MVarId) ⊆ fmvEqsFinset E := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have := Finset.card_le_card hpair
    rw [Finset.card_pair hFG] at this
    exact this
  constructor
  · unfold mvarWeight; omega
  · omega

/-! ### Helper Lemmas on `FreeBVarsIn` and Bound-Variable Spines -/

/-- If `FreeBVarsIn d xs t` and `FreeBVarsIn d ys t`, then `FreeBVarsIn d (xs ∩ ys) t`. -/
theorem freeBVarsIn_inter {d : Nat} {xs ys : List BVarId} {t : PTerm}
    (hx : FreeBVarsIn d xs t) (hy : FreeBVarsIn d ys t) :
    FreeBVarsIn d (xs.filter (fun x => ys.contains x)) t := by
  match t with
  | .lam body =>
    simp only [FreeBVarsIn] at hx hy ⊢
    exact freeBVarsIn_inter (t := body) hx hy
  | .rigid (.const _) args =>
    simp only [FreeBVarsIn, freeBVarsInList_iff] at hx hy ⊢
    exact fun a ha => freeBVarsIn_inter (t := a) (hx a ha) (hy a ha)
  | .mvar _ args =>
    simp only [FreeBVarsIn, freeBVarsInList_iff] at hx hy ⊢
    exact fun a ha => freeBVarsIn_inter (t := a) (hx a ha) (hy a ha)
  | .rigid (.bvar i) args =>
    simp only [FreeBVarsIn, freeBVarsInList_iff] at hx hy ⊢
    refine ⟨?_, fun a ha => freeBVarsIn_inter (t := a) (hx.2 a ha) (hy.2 a ha)⟩
    rcases hx.1 with h1 | h1
    · exact Or.inl h1
    · rcases hy.1 with h2 | h2
      · exact Or.inl h2
      · right
        exact List.mem_filter.mpr ⟨h1, by simp [h2]⟩
termination_by sizeOf t

/-- **Operation 1 Core Lemma:** If instantiating a closed term `b` with two equal-length
bound-variable lists `vs₁, vs₂` yields the same term, then every free de Bruijn index `j`
occurring in `b` satisfies `vs₁[j]? = vs₂[j]?`. -/
theorem freeBVarsIn_of_substEnv_eq {d : Nat} {vs₁ vs₂ : List BVarId}
    (hlen : vs₁.length = vs₂.length) {b : PTerm}
    (hc : ClosedAt (d + vs₁.length) b)
    (heq : substEnv d (vs₁.map PTerm.bvar) b = substEnv d (vs₂.map PTerm.bvar) b) :
    FreeBVarsIn d ((List.range vs₁.length).filter (fun j => vs₁[j]? == vs₂[j]?)) b := by
  match b with
  | .lam body =>
    simp only [ClosedAt] at hc
    simp only [substEnv, PTerm.lam.injEq] at heq
    simp only [FreeBVarsIn]
    have hc' : ClosedAt ((d + 1) + vs₁.length) body := by
      have : d + 1 + vs₁.length = d + vs₁.length + 1 := by omega
      rw [this]; exact hc
    exact freeBVarsIn_of_substEnv_eq hlen (b := body) hc' heq
  | .rigid (.const c) args =>
    simp only [ClosedAt, closedAtList_iff] at hc
    simp only [substEnv, substEnvList_eq_map, PTerm.rigid.injEq, true_and] at heq
    simp only [FreeBVarsIn, freeBVarsInList_iff]
    intro a ha
    have ha_eq : substEnv d (vs₁.map PTerm.bvar) a = substEnv d (vs₂.map PTerm.bvar) a := by
      rcases List.mem_iff_getElem.mp ha with ⟨k, hk, rfl⟩
      have hget := congrArg (fun l => l[k]?) heq
      simp only [List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some,
        Option.some.injEq] at hget
      exact hget
    exact freeBVarsIn_of_substEnv_eq hlen (b := a) (hc a ha) ha_eq
  | .mvar mv args =>
    simp only [ClosedAt, closedAtList_iff] at hc
    simp only [substEnv, substEnvList_eq_map, PTerm.mvar.injEq, true_and] at heq
    simp only [FreeBVarsIn, freeBVarsInList_iff]
    intro a ha
    have ha_eq : substEnv d (vs₁.map PTerm.bvar) a = substEnv d (vs₂.map PTerm.bvar) a := by
      rcases List.mem_iff_getElem.mp ha with ⟨k, hk, rfl⟩
      have hget := congrArg (fun l => l[k]?) heq
      simp only [List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some,
        Option.some.injEq] at hget
      exact hget
    exact freeBVarsIn_of_substEnv_eq hlen (b := a) (hc a ha) ha_eq
  | .rigid (.bvar i) args =>
    simp only [ClosedAt, closedAtList_iff] at hc
    rw [substEnv_bvars_rigid_bvar, substEnv_bvars_rigid_bvar] at heq
    injection heq with hhd hargs
    injection hhd with hren
    simp only [FreeBVarsIn, freeBVarsInList_iff]
    refine ⟨?_, fun a ha => ?_⟩
    · dsimp only [BVarId] at i vs₁ vs₂ hlen hc hren ⊢
      by_cases hi : i < d
      · exact Or.inl hi
      · right
        have hlt1 : i - d < vs₁.length := by have := hc.1; omega
        have hlt2 : i - d < vs₂.length := by omega
        simp only [renBVar, hi, ↓reduceIte, hlt1, hlt2, ↓reduceDIte] at hren
        have hval : vs₁[i - d] = vs₂[i - d] := by omega
        refine List.mem_filter.mpr ⟨List.mem_range.mpr hlt1, ?_⟩
        simp [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2, hval]
    · have ha_eq : substEnv d (vs₁.map PTerm.bvar) a = substEnv d (vs₂.map PTerm.bvar) a := by
        rcases List.mem_iff_getElem.mp ha with ⟨k, hk, rfl⟩
        have hget := congrArg (fun l => l[k]?) hargs
        simp only [List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some,
          Option.some.injEq] at hget
        exact hget
      exact freeBVarsIn_of_substEnv_eq hlen (b := a) (hc.2 a ha) ha_eq
termination_by sizeOf b

/-- **Operation 3 Core Lemma:** If `FreeBVarsIn (d + d') xs (substEnv d (vs.map bvar) b)` holds
for a closed `b` (`ClosedAt (d + vs.length) b`), then every free index `j` of `b` maps into a
bound variable allowed at depth `d'` by `xs`. -/
theorem freeBVarsIn_of_substEnv_freeBVarsIn {d d' : Nat} {xs vs : List BVarId} {b : PTerm}
    (hc : ClosedAt (d + vs.length) b)
    (hf : FreeBVarsIn (d + d') xs (substEnv d (vs.map PTerm.bvar) b)) :
    FreeBVarsIn d
      ((List.range vs.length).filter (fun j =>
        match vs[j]? with
        | some y => decide (y < d') || xs.contains (y - d')
        | none => false)) b := by
  match b with
  | .lam body =>
    simp only [ClosedAt] at hc
    simp only [substEnv, FreeBVarsIn] at hf ⊢
    have hc' : ClosedAt ((d + 1) + vs.length) body := by
      have : d + 1 + vs.length = d + vs.length + 1 := by omega
      rw [this]; exact hc
    have hf' : FreeBVarsIn ((d + 1) + d') xs (substEnv (d + 1) (vs.map PTerm.bvar) body) := by
      have : (d + 1) + d' = (d + d') + 1 := by omega
      rw [this]; exact hf
    exact freeBVarsIn_of_substEnv_freeBVarsIn (b := body) hc' hf'
  | .rigid (.const c) args =>
    simp only [ClosedAt, closedAtList_iff] at hc
    simp only [substEnv, substEnvList_eq_map, FreeBVarsIn, freeBVarsInList_iff] at hf ⊢
    intro a ha
    exact freeBVarsIn_of_substEnv_freeBVarsIn (b := a) (hc a ha) (hf _ (List.mem_map_of_mem ha))
  | .mvar mv args =>
    simp only [ClosedAt, closedAtList_iff] at hc
    simp only [substEnv, substEnvList_eq_map, FreeBVarsIn, freeBVarsInList_iff] at hf ⊢
    intro a ha
    exact freeBVarsIn_of_substEnv_freeBVarsIn (b := a) (hc a ha) (hf _ (List.mem_map_of_mem ha))
  | .rigid (.bvar i) args =>
    simp only [ClosedAt, closedAtList_iff] at hc
    rw [substEnv_bvars_rigid_bvar] at hf
    simp only [FreeBVarsIn, freeBVarsInList_iff] at hf ⊢
    refine ⟨?_, fun a ha =>
      freeBVarsIn_of_substEnv_freeBVarsIn (b := a) (hc.2 a ha) (hf.2 _ (List.mem_map_of_mem ha))⟩
    dsimp only [BVarId] at i xs vs hc hf ⊢
    by_cases hi : i < d
    · exact Or.inl hi
    · right
      have hlt : i - d < vs.length := by have := hc.1; omega
      have hren : renBVar d vs i = vs[i - d] + d := by simp [renBVar, hi, hlt]
      rw [hren] at hf
      refine List.mem_filter.mpr ⟨List.mem_range.mpr hlt, ?_⟩
      rw [List.getElem?_eq_getElem hlt]
      dsimp only
      rcases hf.1 with hlt' | hmem'
      · have : vs[i - d] < d' := by omega
        simp [this]
      · have hsub : vs[i - d] + d - (d + d') = vs[i - d] - d' := by omega
        rw [hsub] at hmem'
        simp [hmem']
termination_by sizeOf b

/-- Filtering a list strictly decreases its length when at least one element fails the predicate. -/
theorem filter_length_lt_of_exists_false {α : Type*} {l : List α} {p : α → Bool}
    (hex : ∃ x ∈ l, p x = false) :
    (l.filter p).length < l.length := by
  induction l with
  | nil => rcases hex with ⟨_, h, _⟩; cases h
  | cons a as ih =>
    rcases hex with ⟨x, hx, hpx⟩
    simp only [List.filter_cons, List.length_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · simp only [hpx, Bool.false_eq_true, ↓reduceIte]
      have := List.length_filter_le p as
      omega
    · have hlt := ih ⟨x, hmem, hpx⟩
      cases hpa : p a
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [↓reduceIte, List.length_cons]; omega

/-! ### Operation 1: Flex–Flex Same-Head Intersection (`flexSameSubst`) -/

/-- Reversed-position indices `j < xs.length` where `xs.reverse[j]? = ys.reverse[j]?`. -/
def samePosRev (xs ys : List BVarId) : List BVarId :=
  (List.range xs.length).filter (fun j => xs.reverse[j]? == ys.reverse[j]?)

/-- `samePosRev xs ys` is duplicate-free. -/
theorem samePosRev_nodup (xs ys : List BVarId) : (samePosRev xs ys).Nodup :=
  List.Nodup.filter _ List.nodup_range

/-- Every index in `samePosRev xs ys` is strictly below `xs.length`. -/
theorem samePosRev_lt {xs ys : List BVarId} {j : BVarId} (hj : j ∈ samePosRev xs ys) :
    j < xs.length :=
  List.mem_range.mp (List.mem_filter.mp hj).1

/-- When `xs.length = ys.length` and `xs ≠ ys`, `samePosRev xs ys` has strictly smaller length
than `xs`. -/
theorem samePosRev_length_lt {xs ys : List BVarId} (hlen : xs.length = ys.length) (hne : xs ≠ ys) :
    (samePosRev xs ys).length < xs.length := by
  have hrev_ne : xs.reverse ≠ ys.reverse := fun h => hne (List.reverse_injective h)
  have hrev_len : xs.reverse.length = ys.reverse.length := by simp [hlen]
  have hex : ∃ j ∈ List.range xs.length, (xs.reverse[j]? == ys.reverse[j]?) = false := by
    by_contra hall
    push Not at hall
    apply hrev_ne
    refine List.ext_getElem hrev_len (fun j h1 h2 => ?_)
    have hj : j ∈ List.range xs.length := List.mem_range.mpr (by simpa using h1)
    have hnotf := hall j hj
    have htrue : (xs.reverse[j]? == ys.reverse[j]?) = true := by
      cases hb : (xs.reverse[j]? == ys.reverse[j]?)
      · exact absurd hb hnotf
      · rfl
    have heq := eq_of_beq htrue
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at heq
    exact Option.some.inj heq
  have hlt := filter_length_lt_of_exists_false hex
  simpa [samePosRev, List.length_range] using hlt

/-- **Miller's Flex–Flex Same-Head Intersection Substitution (`flexSameSubst`):**
Binds `F ↦ λz₁..z_n. H(samePosRev xs ys)` for `F(xs) =?= F(ys)`. -/
def flexSameSubst (F : MVarId) (xs ys : List BVarId) (H : MVarId) : PSubst :=
  singleSubst F (PTerm.lams xs.length (.mvar H ((samePosRev xs ys).map PTerm.bvar)))

/-- `flexSameSubst` is a valid pattern substitution on `ar' := Function.update ar H k`
whenever `xs.length = ar F` and `H ≠ F`. -/
theorem flexSameSubst_valid {ar : MVarId → Nat} {F H : MVarId} {xs ys : List BVarId}
    (harF : xs.length = ar F) (hHF : H ≠ F) :
    let ar' := Function.update ar H (samePosRev xs ys).length
    ValidSubst ar' ar' (flexSameSubst F xs ys H) := by
  intro ar'
  refine ⟨fun G u hlook => ?_, fun _ _ => rfl⟩
  simp only [flexSameSubst, lookupSubst_single] at hlook
  split_ifs at hlook with hGF
  · injection hlook with hEq
    subst hEq; rw [hGF]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [closedAt_lams, Nat.zero_add]
      simp only [ClosedAt, closedAtList_iff]
      intro a ha
      rcases List.mem_map.mp ha with ⟨j, hj, rfl⟩
      exact ⟨samePosRev_lt hj, trivial⟩
    · rw [isPattern_lams]
      exact ⟨samePosRev xs ys, rfl, samePosRev_nodup xs ys⟩
    · rw [hasArity_lams]
      simp only [HasArity, hasArityList_iff, List.length_map, ar', Function.update_self, true_and]
      intro a ha
      rcases List.mem_map.mp ha with ⟨j, _, rfl⟩
      exact hasArity_bvar _ j
    · rw [leadingLams_lams]
      have har'F : ar' F = ar F := Function.update_of_ne hHF.symm _ ar
      rw [har'F, ← harF]
      omega

/-- **Soundness of `flexSameSubst`:** `flexSameSubst F xs ys H` unifies `F(xs) =?= F(ys)`. -/
theorem flexSameSubst_sound (F H : MVarId) {xs ys : List BVarId} (hlen : xs.length = ys.length) :
    psubst (flexSameSubst F xs ys H) (.mvar F (xs.map PTerm.bvar)) =
      psubst (flexSameSubst F xs ys H) (.mvar F (ys.map PTerm.bvar)) := by
  simp only [psubst, psubstList_eq_map, psubst_map_bvar, flexSameSubst, lookupSubst_single,
    ↓reduceIte]
  have hxlen : xs.length = (xs.map PTerm.bvar).length := by simp
  have hylen : xs.length = (ys.map PTerm.bvar).length := by simp [hlen]
  rw [hxlen, applySpine_lams, ← hxlen, hylen, applySpine_lams]
  have hrx : (xs.map PTerm.bvar).reverse = xs.reverse.map PTerm.bvar := (List.map_reverse).symm
  have hry : (ys.map PTerm.bvar).reverse = ys.reverse.map PTerm.bvar := (List.map_reverse).symm
  rw [hrx, hry]
  simp only [substEnv, substEnvList_eq_map, List.map_map]
  congr 1
  refine List.map_congr_left (fun j hj => ?_)
  simp only [Function.comp, substEnv_bvars_bvar]
  congr 1
  have hlt : j < xs.length := samePosRev_lt hj
  have hltx : j < xs.reverse.length := by simpa using hlt
  have hlty : j < ys.reverse.length := by simpa [hlen] using hlt
  have heq : xs.reverse[j]? = ys.reverse[j]? := eq_of_beq (List.mem_filter.mp hj).2
  rw [List.getElem?_eq_getElem hltx, List.getElem?_eq_getElem hlty] at heq
  have hval := Option.some.inj heq
  simp only [renBVar, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, hltx, hlty, ↓reduceDIte,
    Nat.add_zero, hval]

/-- **MGU Minimality of `flexSameSubst`:** Any valid unifier `θ` of `F(xs) =?= F(ys)` factors
through `flexSameSubst F xs ys H` via an explicit extension `δ` assigning the fresh variable `H`. -/
theorem flexSameSubst_mgu {ar arOut : MVarId → Nat} {θ : PSubst}
    (hθ : ValidSubst ar arOut θ) {F H : MVarId} {xs ys : List BVarId}
    (harF : xs.length = ar F) (hlen : xs.length = ys.length)
    (hFlt : F < H)
    (hunif : psubst θ (.mvar F (xs.map PTerm.bvar)) = psubst θ (.mvar F (ys.map PTerm.bvar))) :
    ∃ δ : PSubst,
      ValidSubst (Function.update ar H (samePosRev xs ys).length) arOut δ ∧
      (∀ v, v < H → applyVar (compSubst δ (flexSameSubst F xs ys H))
          (Function.update ar H (samePosRev xs ys).length) v = applyVar θ ar v) ∧
      (∀ t, AllMVarsLt H t → HasArity ar t → IsPattern t →
        psubst δ (psubst (flexSameSubst F xs ys H) t) = psubst θ t) := by
  let ar' := Function.update ar H (samePosRev xs ys).length
  have hσ : ValidSubst ar' ar' (flexSameSubst F xs ys H) :=
    flexSameSubst_valid harF (Nat.ne_of_gt hFlt)
  obtain ⟨hcF, hpF, haF, hlamF⟩ := applyVar_valid hθ F
  have hlamF' : (xs.map PTerm.bvar).length ≤ leadingLams (applyVar θ ar F) := by
    simp [harF, hlamF]
  obtain ⟨bodyF, hFbody, happX⟩ := applySpine_of_le_leadingLams hlamF'
  have hylen : ys.length = ar F := hlen.symm.trans harF
  rw [psubst_mvar_eq_applySpine_applyVar θ F harF,
      psubst_mvar_eq_applySpine_applyVar θ F hylen] at hunif
  have hmaplen : (ys.map PTerm.bvar).length = (xs.map PTerm.bvar).length := by simp [hlen]
  rw [happX, hFbody, ← hmaplen, applySpine_lams] at hunif
  have hrx : (xs.map PTerm.bvar).reverse = xs.reverse.map PTerm.bvar := (List.map_reverse).symm
  have hry : (ys.map PTerm.bvar).reverse = ys.reverse.map PTerm.bvar := (List.map_reverse).symm
  rw [hrx, hry] at hunif
  rw [hFbody, closedAt_lams, Nat.zero_add] at hcF
  rw [hFbody, isPattern_lams] at hpF
  rw [hFbody, hasArity_lams] at haF
  have hcF' : ClosedAt (0 + xs.reverse.length) bodyF := by simpa using hcF
  have hrev_len : xs.reverse.length = ys.reverse.length := by simp [hlen]
  have hfb : FreeBVarsIn 0 (samePosRev xs ys) bodyF := by
    have h0 := freeBVarsIn_of_substEnv_eq hrev_len hcF' hunif
    simpa [samePosRev, List.length_reverse] using h0
  obtain ⟨bodyH, habs⟩ := exists_abstractOver_of_freeBVarsIn hfb
  obtain ⟨hcH, hsubH, _⟩ := abstractOver_spec habs
  have hpH : IsPattern bodyH := isPattern_abstractOver hpF habs
  have haH : HasArity arOut bodyH := hasArity_abstractOver haF habs
  let uH := PTerm.lams (samePosRev xs ys).length bodyH
  let δ : PSubst := (H, uH) :: θ
  have hδ : ValidSubst ar' arOut δ := by
    refine ⟨fun G u hlook => ?_, fun G hnone => ?_⟩
    · simp only [δ, lookupSubst_cons] at hlook
      split_ifs at hlook with hGH
      · injection hlook with hEq; subst hGH; subst hEq
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [closedAt_lams, Nat.zero_add]; simpa using hcH
        · rw [isPattern_lams]; exact hpH
        · rw [hasArity_lams]; exact haH
        · rw [leadingLams_lams]; simp [ar']
      · have harEq : ar' G = ar G := Function.update_of_ne hGH _ ar
        rw [harEq]; exact hθ.bound_ok G u hlook
    · simp only [δ, lookupSubst_cons] at hnone
      by_cases hGH : G = H
      · simp [hGH] at hnone
      · simp only [hGH, ↓reduceIte] at hnone
        have harEq : ar' G = ar G := Function.update_of_ne hGH _ ar
        rw [harEq]; exact hθ.unbound_arity G hnone
  have happ_eq : ∀ v, v < H →
      applyVar (compSubst δ (flexSameSubst F xs ys H)) ar' v = applyVar θ ar v := by
    intro v hv
    have hvH : v ≠ H := Nat.ne_of_lt hv
    have harv : ar' v = ar v := Function.update_of_ne hvH _ ar
    rw [← psubst_applyVar_eq_comp hσ hδ v]
    by_cases hvF : v = F
    · rw [hvF]
      have hlenH : (samePosRev xs ys).length = ((samePosRev xs ys).map PTerm.bvar).length := by
        simp
      have hFbody' : applyVar θ ar F = PTerm.lams xs.length bodyF := by
        simpa [List.length_map] using hFbody
      have hstep : applyVar (flexSameSubst F xs ys H) ar' F =
          PTerm.lams xs.length (.mvar H ((samePosRev xs ys).map PTerm.bvar)) := by
        simp [applyVar, flexSameSubst]
      rw [hstep, psubst_lams, hFbody']
      congr 1
      simp only [psubst, psubstList_eq_map, psubst_map_bvar, δ, lookupSubst_cons, ↓reduceIte]
      dsimp only [uH]
      rw [hlenH, applySpine_lams]
      have hrp : ((samePosRev xs ys).map PTerm.bvar).reverse =
          (samePosRev xs ys).reverse.map PTerm.bvar := (List.map_reverse).symm
      rw [hrp]
      exact hsubH
    · have h1 : applyVar (flexSameSubst F xs ys H) ar' v = idTerm v (ar v) := by
        simp [applyVar, flexSameSubst, hvF, idTerm, harv]
      rw [h1]
      have h2 : psubst δ (idTerm v (ar v)) = psubst θ (idTerm v (ar v)) := by
        refine psubst_eq_of_eq_on_fmv (fun K hK => ?_)
        simp only [idTerm, fmv_lams, fmv, fmvList_map_bvar, List.mem_singleton] at hK
        subst hK
        simp [δ, hvH]
      rw [h2]
      exact psubst_idTerm_eq_applyVar hθ v
  refine ⟨δ, hδ, happ_eq, fun t hlt hat hpt => ?_⟩
  have hat' : HasArity ar' t := (hasArity_congr (fun v hv =>
    (Function.update_of_ne (Nat.ne_of_lt (hlt v hv)) _ ar).symm)).mp hat
  rw [psubst_comp hσ hδ hat' hpt]
  exact psubst_eq_of_applyVar_eq_across (validSubst_comp hσ hδ) hθ hat' hat hpt
    (fun v hv => happ_eq v (hlt v hv))

/-! ### Operation 2: Flex–Flex Distinct-Head Intersection (`flexDiffSubst`) -/

/-- Common bound variables shared by spines `xs` and `ys`, preserving `xs` order. -/
def commonBVars (xs ys : List BVarId) : List BVarId :=
  xs.filter (fun x => ys.contains x)

/-- De Bruijn parameter index of `x` inside `xs.reverse` (returns `0` if absent). -/
def posInRev (xs : List BVarId) (x : BVarId) : BVarId :=
  (xs.reverse.idxOf? x).getD 0

/-- If `x ∈ xs`, then `posInRev xs x < xs.length` and `xs.reverse[posInRev xs x] = x`. -/
theorem posInRev_spec {xs : List BVarId} {x : BVarId} (hx : x ∈ xs) :
    ∃ hlt : posInRev xs x < xs.reverse.length, xs.reverse[posInRev xs x] = x := by
  have his : (xs.reverse.idxOf? x).isSome := idxOf?_isSome_iff_mem.mpr (List.mem_reverse.mpr hx)
  rcases Option.isSome_iff_exists.mp his with ⟨j, hj⟩
  obtain ⟨hjlt, hjget⟩ := getElem_of_idxOf?_eq_some hj
  have hpos : posInRev xs x = j := by simp [posInRev, hj]
  refine ⟨hpos ▸ hjlt, ?_⟩
  simpa [hpos] using hjget

/-- `commonBVars xs ys` is duplicate-free whenever `xs.Nodup`. -/
theorem commonBVars_nodup {xs ys : List BVarId} (hxs : xs.Nodup) :
    (commonBVars xs ys).Nodup :=
  List.Nodup.filter _ hxs

/-- `(commonBVars xs ys).length ≤ xs.length`. -/
theorem commonBVars_length_le (xs ys : List BVarId) :
    (commonBVars xs ys).length ≤ xs.length :=
  List.length_filter_le _ xs

/-- Mapping `posInRev xs` over `commonBVars xs ys` is duplicate-free when `xs.Nodup`. -/
theorem nodup_map_posInRev {xs ys : List BVarId} (hxs : xs.Nodup)
    (hsub : ∀ x ∈ commonBVars xs ys, x ∈ xs) :
    ((commonBVars xs ys).map (posInRev xs)).Nodup := by
  have hinj : ∀ x ∈ commonBVars xs ys, ∀ y ∈ commonBVars xs ys,
      posInRev xs x = posInRev xs y → x = y := by
    intro x hx y hy heq
    obtain ⟨h1, hg1⟩ := posInRev_spec (hsub x hx)
    obtain ⟨h2, hg2⟩ := posInRev_spec (hsub y hy)
    rw [← hg1, ← hg2]
    congr 1
  exact List.Nodup.map_on hinj (commonBVars_nodup hxs)

/-- Mapping `posInRev ys` over `commonBVars xs ys` is duplicate-free when `xs.Nodup`. -/
theorem nodup_map_posInRev_right {xs ys : List BVarId} (hxs : xs.Nodup) :
    ((commonBVars xs ys).map (posInRev ys)).Nodup := by
  have hsub : ∀ x ∈ commonBVars xs ys, x ∈ ys := fun x hx => by
    have := (List.mem_filter.mp hx).2
    simpa using this
  have hinj : ∀ x ∈ commonBVars xs ys, ∀ y ∈ commonBVars xs ys,
      posInRev ys x = posInRev ys y → x = y := by
    intro x hx y hy heq
    obtain ⟨h1, hg1⟩ := posInRev_spec (hsub x hx)
    obtain ⟨h2, hg2⟩ := posInRev_spec (hsub y hy)
    rw [← hg1, ← hg2]
    congr 1
  exact List.Nodup.map_on hinj (commonBVars_nodup hxs)

/-- **Miller's Flex–Flex Distinct-Head Intersection Substitution (`flexDiffSubst`):**
For `F(xs) =?= G(ys)` with `F ≠ G`, introduces fresh `H` over `commonBVars xs ys` and binds
both `F` and `G` to project onto the shared bound variables. -/
def flexDiffSubst (F : MVarId) (xs : List BVarId) (G : MVarId) (ys : List BVarId)
    (H : MVarId) : PSubst :=
  let cs := commonBVars xs ys
  [ (F, PTerm.lams xs.length (.mvar H (cs.map (fun x => PTerm.bvar (posInRev xs x))))),
    (G, PTerm.lams ys.length (.mvar H (cs.map (fun x => PTerm.bvar (posInRev ys x))))) ]

/-- `flexDiffSubst` is a valid pattern substitution on `ar' := Function.update ar H |cs|`. -/
theorem flexDiffSubst_valid {ar : MVarId → Nat} {F G H : MVarId} {xs ys : List BVarId}
    (hxs : xs.Nodup) (harF : xs.length = ar F) (harG : ys.length = ar G)
    (hHF : H ≠ F) (hHG : H ≠ G) :
    let ar' := Function.update ar H (commonBVars xs ys).length
    ValidSubst ar' ar' (flexDiffSubst F xs G ys H) := by
  intro ar'
  refine ⟨fun K u hlook => ?_, fun _ _ => rfl⟩
  simp only [flexDiffSubst, lookupSubst_cons] at hlook
  by_cases hKF : K = F
  · simp only [hKF, ↓reduceIte, Option.some.injEq] at hlook
    subst hlook; rw [hKF]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [closedAt_lams, Nat.zero_add]
      simp only [ClosedAt, closedAtList_iff]
      intro a ha
      rcases List.mem_map.mp ha with ⟨x, hx, rfl⟩
      obtain ⟨hlt, _⟩ := posInRev_spec (List.mem_filter.mp hx).1
      exact ⟨by simpa using hlt, trivial⟩
    · rw [isPattern_lams]
      refine ⟨(commonBVars xs ys).map (posInRev xs), by rw [List.map_map]; rfl, ?_⟩
      exact nodup_map_posInRev hxs (fun x hx => (List.mem_filter.mp hx).1)
    · rw [hasArity_lams]
      simp only [HasArity, hasArityList_iff, List.length_map, ar', Function.update_self, true_and]
      intro a ha
      rcases List.mem_map.mp ha with ⟨x, _, rfl⟩
      exact hasArity_bvar _ _
    · rw [leadingLams_lams]
      have har'F : ar' F = ar F := Function.update_of_ne hHF.symm _ ar
      rw [har'F, ← harF]; omega
  · simp only [hKF, ↓reduceIte] at hlook
    by_cases hKG : K = G
    · simp only [hKG, ↓reduceIte, Option.some.injEq] at hlook
      subst hlook; rw [hKG]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [closedAt_lams, Nat.zero_add]
        simp only [ClosedAt, closedAtList_iff]
        intro a ha
        rcases List.mem_map.mp ha with ⟨x, hx, rfl⟩
        have hxy : x ∈ ys := by simpa using (List.mem_filter.mp hx).2
        obtain ⟨hlt, _⟩ := posInRev_spec hxy
        exact ⟨by simpa using hlt, trivial⟩
      · rw [isPattern_lams]
        refine ⟨(commonBVars xs ys).map (posInRev ys), by rw [List.map_map]; rfl, ?_⟩
        exact nodup_map_posInRev_right hxs
      · rw [hasArity_lams]
        simp only [HasArity, hasArityList_iff, List.length_map, ar', Function.update_self, true_and]
        intro a ha
        rcases List.mem_map.mp ha with ⟨x, _, rfl⟩
        exact hasArity_bvar _ _
      · rw [leadingLams_lams]
        have har'G : ar' G = ar G := Function.update_of_ne hHG.symm _ ar
        rw [har'G, ← harG]; omega
    · simp [hKG, lookupSubst] at hlook

/-- Helper: instantiating `cs.map (fun x => PTerm.bvar (posInRev zs x))` with `zs.reverse`
recovers `cs.map PTerm.bvar` whenever `cs ⊆ zs`. -/
private theorem substEnv_posInRev_eq (zs cs : List BVarId) (hsub : ∀ x ∈ cs, x ∈ zs) :
    (cs.map (fun x => PTerm.bvar (posInRev zs x))).map (substEnv 0 (zs.reverse.map PTerm.bvar)) =
      cs.map PTerm.bvar := by
  rw [List.map_map]
  refine List.map_congr_left (fun x hx => ?_)
  simp only [Function.comp, substEnv_bvars_bvar]
  congr 1
  obtain ⟨hlt, hget⟩ := posInRev_spec (hsub x hx)
  simp only [renBVar, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, hlt, ↓reduceDIte,
    Nat.add_zero, hget]

/-- **Soundness of `flexDiffSubst`:** `flexDiffSubst F xs G ys H` unifies `F(xs) =?= G(ys)`. -/
theorem flexDiffSubst_sound {F G H : MVarId} (hFG : F ≠ G) (xs ys : List BVarId) :
    psubst (flexDiffSubst F xs G ys H) (.mvar F (xs.map PTerm.bvar)) =
      psubst (flexDiffSubst F xs G ys H) (.mvar G (ys.map PTerm.bvar)) := by
  simp only [psubst, psubstList_eq_map, psubst_map_bvar, flexDiffSubst, lookupSubst_cons,
    ↓reduceIte, hFG.symm]
  have hxlen : xs.length = (xs.map PTerm.bvar).length := by simp
  have hylen : ys.length = (ys.map PTerm.bvar).length := by simp
  rw [hxlen, applySpine_lams, hylen, applySpine_lams]
  have hrx : (xs.map PTerm.bvar).reverse = xs.reverse.map PTerm.bvar := (List.map_reverse).symm
  have hry : (ys.map PTerm.bvar).reverse = ys.reverse.map PTerm.bvar := (List.map_reverse).symm
  rw [hrx, hry]
  simp only [substEnv, substEnvList_eq_map]
  congr 1
  rw [substEnv_posInRev_eq xs (commonBVars xs ys) (fun x hx => (List.mem_filter.mp hx).1),
      substEnv_posInRev_eq ys (commonBVars xs ys) (fun x hx => by simpa using (List.mem_filter.mp hx).2)]

/-- **MGU Minimality of `flexDiffSubst`:** Any valid unifier `θ` of `F(xs) =?= G(ys)` (`F ≠ G`)
factors through `flexDiffSubst F xs G ys H` via an explicit extension `δ` assigning `H`. -/
theorem flexDiffSubst_mgu {ar arOut : MVarId → Nat} {θ : PSubst}
    (hθ : ValidSubst ar arOut θ) {F G H : MVarId} {xs ys : List BVarId}
    (hxs : xs.Nodup) (hys : ys.Nodup)
    (harF : xs.length = ar F) (harG : ys.length = ar G)
    (hFG : F ≠ G) (hFlt : F < H) (hGlt : G < H)
    (hunif : psubst θ (.mvar F (xs.map PTerm.bvar)) = psubst θ (.mvar G (ys.map PTerm.bvar))) :
    ∃ δ : PSubst,
      ValidSubst (Function.update ar H (commonBVars xs ys).length) arOut δ ∧
      (∀ v, v < H → applyVar (compSubst δ (flexDiffSubst F xs G ys H))
          (Function.update ar H (commonBVars xs ys).length) v = applyVar θ ar v) ∧
      (∀ t, AllMVarsLt H t → HasArity ar t → IsPattern t →
        psubst δ (psubst (flexDiffSubst F xs G ys H) t) = psubst θ t) := by
  let cs := commonBVars xs ys
  let ar' := Function.update ar H cs.length
  have hσ : ValidSubst ar' ar' (flexDiffSubst F xs G ys H) :=
    flexDiffSubst_valid hxs harF harG (Nat.ne_of_gt hFlt) (Nat.ne_of_gt hGlt)
  obtain ⟨hcF, hpF, haF, hlamF⟩ := applyVar_valid hθ F
  obtain ⟨hcG, _, _, hlamG⟩ := applyVar_valid hθ G
  have hlamF' : (xs.map PTerm.bvar).length ≤ leadingLams (applyVar θ ar F) := by
    simp [harF, hlamF]
  have hlamG' : (ys.map PTerm.bvar).length ≤ leadingLams (applyVar θ ar G) := by
    simp [harG, hlamG]
  obtain ⟨bodyF, hFbody, happF⟩ := applySpine_of_le_leadingLams hlamF'
  obtain ⟨bodyG, hGbody, happG⟩ := applySpine_of_le_leadingLams hlamG'
  rw [psubst_mvar_eq_applySpine_applyVar θ F harF,
      psubst_mvar_eq_applySpine_applyVar θ G harG,
      happF, happG] at hunif
  have hrx : (xs.map PTerm.bvar).reverse = xs.reverse.map PTerm.bvar := (List.map_reverse).symm
  have hry : (ys.map PTerm.bvar).reverse = ys.reverse.map PTerm.bvar := (List.map_reverse).symm
  rw [hrx, hry] at hunif
  rw [hFbody, closedAt_lams, Nat.zero_add] at hcF
  rw [hFbody, isPattern_lams] at hpF
  rw [hFbody, hasArity_lams] at haF
  rw [hGbody, closedAt_lams, Nat.zero_add] at hcG
  have hcF' : ClosedAt (0 + xs.reverse.length) bodyF := by simpa using hcF
  have hcG' : ClosedAt (0 + ys.reverse.length) bodyG := by simpa using hcG
  let T := substEnv 0 (xs.reverse.map PTerm.bvar) bodyF
  have hfbX : FreeBVarsIn 0 xs T := by
    have h0 := freeBVarsIn_substEnv_bvars hcF'
    exact freeBVarsIn_subset (fun z hz => List.mem_reverse.mp hz) h0
  have hfbY : FreeBVarsIn 0 ys T := by
    have h0 : FreeBVarsIn 0 ys.reverse (substEnv 0 (ys.reverse.map PTerm.bvar) bodyG) :=
      freeBVarsIn_substEnv_bvars hcG'
    rw [← hunif] at h0
    exact freeBVarsIn_subset (fun z hz => List.mem_reverse.mp hz) h0
  have hfbC : FreeBVarsIn 0 cs T := freeBVarsIn_inter hfbX hfbY
  obtain ⟨bodyH, habs⟩ := exists_abstractOver_of_freeBVarsIn hfbC
  obtain ⟨hcH, hsubH, _⟩ := abstractOver_spec habs
  have hpT : IsPattern T := isPattern_substEnv_bvars (List.nodup_reverse.mpr hxs) hcF' hpF
  have haT : HasArity arOut T := hasArity_substEnv_bvars arOut 0 xs.reverse haF
  have hpH : IsPattern bodyH := isPattern_abstractOver hpT habs
  have haH : HasArity arOut bodyH := hasArity_abstractOver haT habs
  let uH := PTerm.lams cs.length bodyH
  let δ : PSubst := (H, uH) :: θ
  have hδ : ValidSubst ar' arOut δ := by
    refine ⟨fun K u hlook => ?_, fun K hnone => ?_⟩
    · simp only [δ, lookupSubst_cons] at hlook
      split_ifs at hlook with hKH
      · injection hlook with hEq; subst hKH; subst hEq
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [closedAt_lams, Nat.zero_add]; simpa using hcH
        · rw [isPattern_lams]; exact hpH
        · rw [hasArity_lams]; exact haH
        · rw [leadingLams_lams]; simp [ar']
      · have harEq : ar' K = ar K := Function.update_of_ne hKH _ ar
        rw [harEq]; exact hθ.bound_ok K u hlook
    · simp only [δ, lookupSubst_cons] at hnone
      by_cases hKH : K = H
      · simp [hKH] at hnone
      · simp only [hKH, ↓reduceIte] at hnone
        have harEq : ar' K = ar K := Function.update_of_ne hKH _ ar
        rw [harEq]; exact hθ.unbound_arity K hnone
  have hfactor : ∀ (zs : List BVarId) (hzs : zs.Nodup) (hsub : ∀ x ∈ cs, x ∈ zs)
      (bodyZ : PTerm) (hcZ : ClosedAt (0 + zs.length) bodyZ)
      (hTz : T = substEnv 0 (zs.reverse.map PTerm.bvar) bodyZ),
      substEnv 0 ((cs.map (posInRev zs)).reverse.map PTerm.bvar) bodyH = bodyZ := by
    intro zs hzs hsub bodyZ hcZ hTz
    have hcInst : ClosedAt (0 + zs.length)
        (substEnv 0 ((cs.map (posInRev zs)).reverse.map PTerm.bvar) bodyH) := by
      have hfb1 : FreeBVarsIn 0 (cs.map (posInRev zs)).reverse
          (substEnv 0 ((cs.map (posInRev zs)).reverse.map PTerm.bvar) bodyH) :=
        freeBVarsIn_substEnv_bvars (by simpa using hcH)
      exact freeBVarsIn_lt_imp_closedAt hfb1 (fun p hp => by
        have hp' : p ∈ cs.map (posInRev zs) := List.mem_reverse.mp hp
        rcases List.mem_map.mp hp' with ⟨x, hx, rfl⟩
        obtain ⟨hlt, _⟩ := posInRev_spec (hsub x hx)
        simpa using hlt)
    refine substEnv_bvars_injective hzs hcInst hcZ ?_
    rw [substEnv_bvars_comp_zero 0 zs.reverse (cs.map (posInRev zs)).reverse (by simpa using hcH)]
    have hrenMap : ((cs.map (posInRev zs)).reverse.map (renBVar 0 zs.reverse)) = cs.reverse := by
      rw [← List.map_reverse, List.map_map]
      refine List.ext_getElem (by simp) (fun k h1 h2 => ?_)
      simp only [List.getElem_map, Function.comp]
      have hx : cs.reverse[k]'(by simpa using h1) ∈ cs := List.mem_reverse.mp (List.getElem_mem _)
      obtain ⟨hlt, hget⟩ := posInRev_spec (hsub _ hx)
      simp only [renBVar, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, hlt, ↓reduceDIte,
        Nat.add_zero, hget]
    rw [hrenMap, hsubH, hTz]
  have happ_eq : ∀ v, v < H →
      applyVar (compSubst δ (flexDiffSubst F xs G ys H)) ar' v = applyVar θ ar v := by
    intro v hv
    have hvH : v ≠ H := Nat.ne_of_lt hv
    have harv : ar' v = ar v := Function.update_of_ne hvH _ ar
    rw [← psubst_applyVar_eq_comp hσ hδ v]
    by_cases hvF : v = F
    · rw [hvF]
      have hFbody' : applyVar θ ar F = PTerm.lams xs.length bodyF := by
        simpa [List.length_map] using hFbody
      have hstep : applyVar (flexDiffSubst F xs G ys H) ar' F =
          PTerm.lams xs.length (.mvar H (cs.map (fun x => PTerm.bvar (posInRev xs x)))) := by
        simp [applyVar, flexDiffSubst, cs]
      rw [hstep, psubst_lams, hFbody']
      congr 1
      have hmb : (cs.map (fun x => PTerm.bvar (posInRev xs x))).map (psubst δ) =
          cs.map (fun x => PTerm.bvar (posInRev xs x)) := by
        rw [List.map_map]; congr 1
      simp only [psubst, psubstList_eq_map, hmb, δ, lookupSubst_cons, ↓reduceIte]
      have hclen : cs.length = (cs.map (fun x => PTerm.bvar (posInRev xs x))).length := by simp
      dsimp only [uH]
      rw [hclen, applySpine_lams]
      have hrevC : (cs.map (fun x => PTerm.bvar (posInRev xs x))).reverse =
          (cs.map (posInRev xs)).reverse.map PTerm.bvar := by
        rw [← List.map_reverse, ← List.map_reverse, List.map_map]; rfl
      rw [hrevC]
      exact hfactor xs hxs (fun x hx => (List.mem_filter.mp hx).1) bodyF
        (by simpa using hcF) rfl
    · by_cases hvG : v = G
      · rw [hvG]
        have hGbody' : applyVar θ ar G = PTerm.lams ys.length bodyG := by
          simpa [List.length_map] using hGbody
        have hstep : applyVar (flexDiffSubst F xs G ys H) ar' G =
            PTerm.lams ys.length (.mvar H (cs.map (fun x => PTerm.bvar (posInRev ys x)))) := by
          simp [applyVar, flexDiffSubst, hFG.symm, cs]
        rw [hstep, psubst_lams, hGbody']
        congr 1
        have hmb : (cs.map (fun x => PTerm.bvar (posInRev ys x))).map (psubst δ) =
            cs.map (fun x => PTerm.bvar (posInRev ys x)) := by
          rw [List.map_map]; congr 1
        simp only [psubst, psubstList_eq_map, hmb, δ, lookupSubst_cons, ↓reduceIte]
        have hclen : cs.length = (cs.map (fun x => PTerm.bvar (posInRev ys x))).length := by simp
        dsimp only [uH]
        rw [hclen, applySpine_lams]
        have hrevC : (cs.map (fun x => PTerm.bvar (posInRev ys x))).reverse =
            (cs.map (posInRev ys)).reverse.map PTerm.bvar := by
          rw [← List.map_reverse, ← List.map_reverse, List.map_map]; rfl
        rw [hrevC]
        exact hfactor ys hys (fun x hx => by simpa using (List.mem_filter.mp hx).2) bodyG
          (by simpa using hcG) hunif
      · have h1 : applyVar (flexDiffSubst F xs G ys H) ar' v = idTerm v (ar v) := by
          simp [applyVar, flexDiffSubst, lookupSubst, hvF, hvG, idTerm, harv]
        rw [h1]
        have h2 : psubst δ (idTerm v (ar v)) = psubst θ (idTerm v (ar v)) := by
          refine psubst_eq_of_eq_on_fmv (fun K hK => ?_)
          simp only [idTerm, fmv_lams, fmv, fmvList_map_bvar, List.mem_singleton] at hK
          subst hK
          simp [δ, hvH]
        rw [h2]
        exact psubst_idTerm_eq_applyVar hθ v
  refine ⟨δ, hδ, happ_eq, fun t hlt hat hpt => ?_⟩
  have hat' : HasArity ar' t := (hasArity_congr (fun v hv =>
    (Function.update_of_ne (Nat.ne_of_lt (hlt v hv)) _ ar).symm)).mp hat
  rw [psubst_comp hσ hδ hat' hpt]
  exact psubst_eq_of_applyVar_eq_across (validSubst_comp hσ hδ) hθ hat' hat hpt
    (fun v hv => happ_eq v (hlt v hv))

/-! ### Operation 3: Flex–Rigid Pruning, Occurs Check & Direct Solve -/

/-- Whether bound variable `y` at local binder depth `d` is permitted by outer spine `xs`:
either locally bound (`y < d`) or present in `xs` (`y - d ∈ xs`). -/
def allowedAt (d : Nat) (xs : List BVarId) (y : BVarId) : Bool :=
  decide (y < d) || xs.contains (y - d)

/-- `allowedAt d xs y = true` iff `y < d ∨ y - d ∈ xs`. -/
theorem allowedAt_eq_true_iff (d : Nat) (xs : List BVarId) (y : BVarId) :
    allowedAt d xs y = true ↔ y < d ∨ y - d ∈ xs := by
  simp [allowedAt]

/-- Classification of a flex–rigid RHS `t` against outer spine `xs` at binder depth `d`. -/
inductive PruneScan : Type
  | ok
  | rigidEscape (v : BVarId) (depth : Nat)
  | needPrune (G : MVarId) (ys : List BVarId) (depth : Nat)
  deriving DecidableEq, Repr

/-- Scan `t` at binder depth `d` against allowed bound variables `xs`:
- returns `.rigidEscape v d'` if a rigid bound variable `v` escapes `xs`,
- returns `.needPrune G ys d'` if a meta-variable `G(ys)` carries a forbidden bound variable,
- returns `.ok` iff `FreeBVarsIn d xs t` holds (ready for `abstractOver d xs t`). -/
def scanPrune (d : Nat) (xs : List BVarId) : PTerm → PruneScan
  | .lam body => scanPrune (d + 1) xs body
  | .rigid (.const _) args => scanPruneList d xs args
  | .rigid (.bvar i) args =>
    if allowedAt d xs i then scanPruneList d xs args else .rigidEscape i d
  | .mvar G args =>
    match asBVarList args with
    | some ys => if ys.all (allowedAt d xs) then .ok else .needPrune G ys d
    | none => .ok
where
  -- Helper scanning a list of spine arguments left-to-right.
  scanPruneList (d : Nat) (xs : List BVarId) : List PTerm → PruneScan
    | [] => .ok
    | a :: as =>
      match scanPrune d xs a with
      | .ok => scanPruneList d xs as
      | res => res

/-- Reversed-position indices `j < ys.length` whose bound variable `ys.reverse[j]` is allowed
by `xs` at depth `d`. -/
def keptPrunePosRev (d : Nat) (xs ys : List BVarId) : List BVarId :=
  (List.range ys.length).filter (fun j =>
    match ys.reverse[j]? with
    | some y => allowedAt d xs y
    | none => false)

/-- `keptPrunePosRev d xs ys` is duplicate-free. -/
theorem keptPrunePosRev_nodup (d : Nat) (xs ys : List BVarId) :
    (keptPrunePosRev d xs ys).Nodup :=
  List.Nodup.filter _ List.nodup_range

/-- Every index in `keptPrunePosRev d xs ys` is strictly below `ys.length`. -/
theorem keptPrunePosRev_lt {d : Nat} {xs ys : List BVarId} {j : BVarId}
    (hj : j ∈ keptPrunePosRev d xs ys) : j < ys.length :=
  List.mem_range.mp (List.mem_filter.mp hj).1

/-- When some `y ∈ ys` fails `allowedAt d xs`, `keptPrunePosRev d xs ys` is strictly shorter
than `ys`. -/
theorem keptPrunePosRev_length_lt {d : Nat} {xs ys : List BVarId}
    (hfail : ys.all (allowedAt d xs) = false) :
    (keptPrunePosRev d xs ys).length < ys.length := by
  have hex_y : ∃ y ∈ ys, allowedAt d xs y = false := by
    by_contra hall
    push Not at hall
    have : ys.all (allowedAt d xs) = true := List.all_eq_true.mpr (fun y hy => by
      cases hb : allowedAt d xs y
      · exact absurd hb (hall y hy)
      · rfl)
    rw [this] at hfail; cases hfail
  rcases hex_y with ⟨y, hy, hny⟩
  have hyr : y ∈ ys.reverse := List.mem_reverse.mpr hy
  rcases List.mem_iff_getElem.mp hyr with ⟨j, hj, rfl⟩
  have hlt : j < ys.length := by simpa using hj
  have hcond := filter_length_lt_of_exists_false (l := List.range ys.length)
    (p := fun k => match ys.reverse[k]? with | some z => allowedAt d xs z | none => false)
    ⟨j, List.mem_range.mpr hlt, by rw [List.getElem?_eq_getElem hj]; exact hny⟩
  simpa [keptPrunePosRev, List.length_range] using hcond

/-- **Single-Step Flex–Rigid Pruning Substitution (`pruneSingleSubst`):**
Prunes meta-variable `G(ys)` at depth `d` to retain only positions allowed by `xs`. -/
def pruneSingleSubst (G : MVarId) (ys : List BVarId) (d : Nat) (xs : List BVarId)
    (H : MVarId) : PSubst :=
  singleSubst G (PTerm.lams ys.length (.mvar H ((keptPrunePosRev d xs ys).map PTerm.bvar)))

/-- `pruneSingleSubst` is a valid pattern substitution on `ar' := Function.update ar H k`. -/
theorem pruneSingleSubst_valid {ar : MVarId → Nat} {G H : MVarId} {d : Nat}
    {xs ys : List BVarId} (harG : ys.length = ar G) (hHG : H ≠ G) :
    let ar' := Function.update ar H (keptPrunePosRev d xs ys).length
    ValidSubst ar' ar' (pruneSingleSubst G ys d xs H) := by
  intro ar'
  refine ⟨fun K u hlook => ?_, fun _ _ => rfl⟩
  simp only [pruneSingleSubst, lookupSubst_single] at hlook
  split_ifs at hlook with hKG
  · injection hlook with hEq
    subst hEq; rw [hKG]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [closedAt_lams, Nat.zero_add]
      simp only [ClosedAt, closedAtList_iff]
      intro a ha
      rcases List.mem_map.mp ha with ⟨j, hj, rfl⟩
      exact ⟨keptPrunePosRev_lt hj, trivial⟩
    · rw [isPattern_lams]
      exact ⟨keptPrunePosRev d xs ys, rfl, keptPrunePosRev_nodup d xs ys⟩
    · rw [hasArity_lams]
      simp only [HasArity, hasArityList_iff, List.length_map, ar', Function.update_self, true_and]
      intro a ha
      rcases List.mem_map.mp ha with ⟨j, _, rfl⟩
      exact hasArity_bvar _ j
    · rw [leadingLams_lams]
      have har'G : ar' G = ar G := Function.update_of_ne hHG.symm _ ar
      rw [har'G, ← harG]; omega

/-- **Theorem 3a (`scanPrune_ok_imp_freeBVarsIn`):** When `scanPrune d xs t = .ok` on a pattern
`t`, `FreeBVarsIn d xs t` holds (so `abstractOver d xs t` is guaranteed to succeed). -/
theorem scanPrune_ok_imp_freeBVarsIn {d : Nat} {xs : List BVarId} {t : PTerm}
    (hp : IsPattern t) (hok : scanPrune d xs t = .ok) :
    FreeBVarsIn d xs t := by
  match t with
  | .lam body =>
    simp only [scanPrune] at hok
    simp only [FreeBVarsIn]
    exact scanPrune_ok_imp_freeBVarsIn (t := body) hp hok
  | .rigid (.const c) args =>
    simp only [IsPattern, isPatternList_iff] at hp
    simp only [scanPrune] at hok
    simp only [FreeBVarsIn, freeBVarsInList_iff]
    exact list_ok d xs args (fun a ha => scanPrune_ok_imp_freeBVarsIn (t := a) (hp a ha)) hok
  | .rigid (.bvar i) args =>
    simp only [IsPattern, isPatternList_iff] at hp
    simp only [scanPrune] at hok
    split_ifs at hok with hall
    · simp only [FreeBVarsIn, freeBVarsInList_iff]
      exact ⟨(allowedAt_eq_true_iff d xs i).mp hall,
             list_ok d xs args (fun a ha => scanPrune_ok_imp_freeBVarsIn (t := a) (hp a ha)) hok⟩
  | .mvar mv args =>
    rcases hp with ⟨ys, rfl, _⟩
    simp only [scanPrune, asBVarList_map_bvar] at hok
    split_ifs at hok with hall
    · simp only [FreeBVarsIn, freeBVarsInList_iff]
      intro a ha
      rcases List.mem_map.mp ha with ⟨y, hy, rfl⟩
      exact ⟨(allowedAt_eq_true_iff d xs y).mp (List.all_eq_true.mp hall y hy), trivial⟩
termination_by sizeOf t
where
  -- Helper lifting `scanPruneList = .ok` to every argument in the list.
  list_ok (d : Nat) (xs : List BVarId) (args : List PTerm)
      (ih : ∀ a ∈ args, scanPrune d xs a = .ok → FreeBVarsIn d xs a)
      (hok : scanPrune.scanPruneList d xs args = .ok) :
      ∀ a ∈ args, FreeBVarsIn d xs a := by
    induction args with
    | nil => intro a ha; cases ha
    | cons a as ihas =>
      simp only [scanPrune.scanPruneList] at hok
      cases ha' : scanPrune d xs a with
      | ok =>
        rw [ha'] at hok
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact ih x List.mem_cons_self ha'
        · exact ihas (fun b hb => ih b (List.mem_cons_of_mem a hb)) hok x hmem
      | rigidEscape _ _ => rw [ha'] at hok; cases hok
      | needPrune _ _ _ => rw [ha'] at hok; cases hok

/-- **Theorem 3b (`scanPrune_rigidEscape_not_freeBVarsIn`):** If `scanPrune d xs t = .rigidEscape`,
then NO substitution `θ` can make `FreeBVarsIn d xs (psubst θ t)` hold! -/
theorem scanPrune_rigidEscape_not_freeBVarsIn {d : Nat} {xs : List BVarId} {t : PTerm}
    {v : BVarId} {d' : Nat} (hesc : scanPrune d xs t = .rigidEscape v d')
    (θ : PSubst) :
    ¬ FreeBVarsIn d xs (psubst θ t) := by
  match t with
  | .lam body =>
    simp only [scanPrune] at hesc
    simp only [psubst, FreeBVarsIn]
    exact scanPrune_rigidEscape_not_freeBVarsIn (t := body) hesc θ
  | .rigid (.const c) args =>
    simp only [scanPrune] at hesc
    simp only [psubst, psubstList_eq_map, FreeBVarsIn, freeBVarsInList_iff]
    intro hf
    exact list_esc d xs args
      (fun a _ h => scanPrune_rigidEscape_not_freeBVarsIn (t := a) h θ)
      hesc (fun a ha => hf _ (List.mem_map_of_mem ha))
  | .rigid (.bvar i) args =>
    simp only [scanPrune] at hesc
    simp only [psubst, psubstList_eq_map, FreeBVarsIn, freeBVarsInList_iff]
    intro hf
    by_cases hall : allowedAt d xs i = true
    · simp only [hall, ↓reduceIte] at hesc
      exact list_esc d xs args
        (fun a _ h => scanPrune_rigidEscape_not_freeBVarsIn (t := a) h θ)
        hesc (fun a ha => hf.2 _ (List.mem_map_of_mem ha))
    · have hok := (allowedAt_eq_true_iff d xs i).mpr hf.1
      exact hall hok
  | .mvar mv args =>
    simp only [scanPrune] at hesc
    cases h : asBVarList args with
    | none => simp [h] at hesc
    | some ys =>
      simp only [h] at hesc
      split_ifs at hesc
termination_by sizeOf t
where
  -- Helper propagating `scanPruneList = .rigidEscape` to a failing argument.
  list_esc (d : Nat) (xs : List BVarId) (args : List PTerm)
      (ih : ∀ a ∈ args, scanPrune d xs a = .rigidEscape v d' → ¬ FreeBVarsIn d xs (psubst θ a))
      (hesc : scanPrune.scanPruneList d xs args = .rigidEscape v d')
      (hf : ∀ a ∈ args, FreeBVarsIn d xs (psubst θ a)) : False := by
    induction args with
    | nil => simp [scanPrune.scanPruneList] at hesc
    | cons a as ihas =>
      simp only [scanPrune.scanPruneList] at hesc
      cases ha' : scanPrune d xs a with
      | ok =>
        rw [ha'] at hesc
        exact ihas (fun b hb => ih b (List.mem_cons_of_mem a hb)) hesc
          (fun b hb => hf b (List.mem_cons_of_mem a hb))
      | rigidEscape v0 d0 =>
        rw [ha'] at hesc
        injection hesc with hv hd
        subst hv; subst hd
        exact ih a List.mem_cons_self ha' (hf a List.mem_cons_self)
      | needPrune _ _ _ => rw [ha'] at hesc; cases hesc

/-- **Scope-Escape Impossibility (`rigidEscape_no_unifier`):** If `scanPrune 0 xs t = .rigidEscape`,
then `F(xs) =?= t` has ZERO valid unifiers. -/
theorem rigidEscape_no_unifier {ar arOut : MVarId → Nat} {θ : PSubst}
    (hθ : ValidSubst ar arOut θ) {F : MVarId} {xs : List BVarId} {t : PTerm}
    {v : BVarId} {d' : Nat}
    (harF : xs.length = ar F)
    (hesc : scanPrune 0 xs t = .rigidEscape v d') :
    psubst θ (.mvar F (xs.map PTerm.bvar)) ≠ psubst θ t := by
  intro hunif
  obtain ⟨hcF, _, _, hlamF⟩ := applyVar_valid hθ F
  have hlamF' : (xs.map PTerm.bvar).length ≤ leadingLams (applyVar θ ar F) := by
    simp [harF, hlamF]
  obtain ⟨bodyF, hFbody, happF⟩ := applySpine_of_le_leadingLams hlamF'
  rw [psubst_mvar_eq_applySpine_applyVar θ F harF, happF] at hunif
  have hrx : (xs.map PTerm.bvar).reverse = xs.reverse.map PTerm.bvar := (List.map_reverse).symm
  rw [hrx] at hunif
  rw [hFbody, closedAt_lams, Nat.zero_add] at hcF
  have hfb : FreeBVarsIn 0 xs (psubst θ t) := by
    rw [← hunif]
    have h0 := freeBVarsIn_substEnv_bvars (d := 0) (vs := xs.reverse) (by simpa using hcF)
    exact freeBVarsIn_subset (fun z hz => List.mem_reverse.mp hz) h0
  exact scanPrune_rigidEscape_not_freeBVarsIn hesc θ hfb

/-- **Occurs-Check Impossibility (`occurs_no_unifier`):** If `F ∈ fmv t` and `t` is not itself
a meta-variable application, then `F(xs) =?= t` has ZERO valid unifiers. -/
theorem occurs_no_unifier {ar arOut : MVarId → Nat} {θ : PSubst}
    (hθ : ValidSubst ar arOut θ) {F : MVarId} {xs : List BVarId} {t : PTerm}
    (harF : xs.length = ar F) (hat : HasArity ar t) (hpt : IsPattern t)
    (hocc : F ∈ fmv t) (hnon : ∀ mv args, t ≠ .mvar mv args) :
    psubst θ (.mvar F (xs.map PTerm.bvar)) ≠ psubst θ t := by
  intro hunif
  obtain ⟨_, _, _, hlamF⟩ := applyVar_valid hθ F
  have hlamF' : (xs.map PTerm.bvar).length ≤ leadingLams (applyVar θ ar F) := by
    simp [harF, hlamF]
  obtain ⟨bodyF, hFbody, happF⟩ := applySpine_of_le_leadingLams hlamF'
  rw [psubst_mvar_eq_applySpine_applyVar θ F harF, happF] at hunif
  have hrx : (xs.map PTerm.bvar).reverse = xs.reverse.map PTerm.bvar := (List.map_reverse).symm
  rw [hrx] at hunif
  have hsizeL : termSize (substEnv 0 (xs.reverse.map PTerm.bvar) bodyF) = termSize bodyF :=
    termSize_substEnv_bvars 0 xs.reverse bodyF
  have hlt : termSize bodyF < termSize (psubst θ t) := by
    cases hlookF : lookupSubst θ F with
    | some u =>
      have hFbody' : u = PTerm.lams (ar F) bodyF := by
        simpa [applyVar, hlookF, List.length_map, harF] using hFbody
      exact termSize_psubst_lt_of_mem_fmv_nonMVar hθ (hFbody' ▸ hlookF) hat hpt hocc hnon
    | none =>
      let θ' : PSubst := (F, PTerm.lams (ar F) bodyF) :: θ
      have hθ' : ValidSubst ar arOut θ' := by
        refine ⟨fun K u hlook => ?_, fun K hnone => ?_⟩
        · simp only [θ', lookupSubst_cons] at hlook
          by_cases hKF : K = F
          · simp only [hKF, ↓reduceIte, Option.some.injEq] at hlook
            subst hlook; rw [hKF]
            have hEq' : PTerm.lams (ar F) bodyF = applyVar θ ar F := by
              simpa [List.length_map, harF] using hFbody.symm
            rw [hEq']; exact applyVar_valid hθ F
          · simp only [hKF, ↓reduceIte] at hlook
            exact hθ.bound_ok K u hlook
        · simp only [θ', lookupSubst_cons] at hnone
          by_cases hKF : K = F
          · simp [hKF] at hnone
          · simp only [hKF, ↓reduceIte] at hnone
            exact hθ.unbound_arity K hnone
      have happ_same : ∀ K ∈ fmv t, applyVar θ' ar K = applyVar θ ar K := by
        intro K _
        by_cases hKF : K = F
        · rw [hKF]
          simp only [applyVar, θ', lookupSubst_cons, ↓reduceIte]
          simpa [applyVar, List.length_map, harF] using hFbody.symm
        · simp [applyVar, θ', lookupSubst_cons, hKF]
      have hpt_eq : psubst θ' t = psubst θ t :=
        psubst_eq_of_applyVar_eq hθ' hθ hat hpt happ_same
      rw [← hpt_eq]
      exact termSize_psubst_lt_of_mem_fmv_nonMVar hθ' (by simp [θ']) hat hpt hocc hnon
  rw [hunif] at hsizeL
  omega

/-- **Theorem 3c (`scanPrune_needPrune_spec`):** If `scanPrune d xs t = .needPrune G ys d'`, then:
1. `G ∈ fmv t`, `ys.length = ar G`, `ys.Nodup`, and `ys.all (allowedAt d' xs) = false`, and
2. For any valid `θ`, `FreeBVarsIn d xs (psubst θ t)` implies
   `FreeBVarsIn d' xs (psubst θ (.mvar G (ys.map PTerm.bvar)))`. -/
theorem scanPrune_needPrune_spec {ar arOut : MVarId → Nat} {d d' : Nat} {xs ys : List BVarId}
    {G : MVarId} {t : PTerm}
    (ha : HasArity ar t) (hp : IsPattern t)
    (hnp : scanPrune d xs t = .needPrune G ys d') :
    G ∈ fmv t ∧ ys.length = ar G ∧ ys.Nodup ∧ ys.all (allowedAt d' xs) = false ∧
      ∀ {θ : PSubst}, ValidSubst ar arOut θ → FreeBVarsIn d xs (psubst θ t) →
        FreeBVarsIn d' xs (psubst θ (.mvar G (ys.map PTerm.bvar))) := by
  match t with
  | .lam body =>
    simp only [scanPrune] at hnp
    exact scanPrune_needPrune_spec (t := body) ha hp hnp
  | .rigid (.const c) args =>
    simp only [HasArity, hasArityList_iff] at ha
    simp only [IsPattern, isPatternList_iff] at hp
    simp only [scanPrune] at hnp
    obtain ⟨a, hma, hnp_a⟩ := list_need d xs args hnp
    obtain ⟨hG, hlen, hnd, hfail, hfree⟩ :=
      scanPrune_needPrune_spec (arOut := arOut) (t := a) (ha a hma) (hp a hma) hnp_a
    refine ⟨mem_fmvList_iff.mpr ⟨a, hma, hG⟩, hlen, hnd, hfail, fun hθ hf => ?_⟩
    simp only [psubst, psubstList_eq_map, FreeBVarsIn, freeBVarsInList_iff] at hf
    exact hfree hθ (hf _ (List.mem_map_of_mem hma))
  | .rigid (.bvar i) args =>
    simp only [HasArity, hasArityList_iff] at ha
    simp only [IsPattern, isPatternList_iff] at hp
    simp only [scanPrune] at hnp
    split_ifs at hnp with hall
    · obtain ⟨a, hma, hnp_a⟩ := list_need d xs args hnp
      obtain ⟨hG, hlen, hnd, hfail, hfree⟩ :=
        scanPrune_needPrune_spec (arOut := arOut) (t := a) (ha a hma) (hp a hma) hnp_a
      refine ⟨mem_fmvList_iff.mpr ⟨a, hma, hG⟩, hlen, hnd, hfail, fun hθ hf => ?_⟩
      simp only [psubst, psubstList_eq_map, FreeBVarsIn, freeBVarsInList_iff] at hf
      exact hfree hθ (hf.2 _ (List.mem_map_of_mem hma))
  | .mvar mv args =>
    rcases hp with ⟨zs, rfl, hzs⟩
    simp only [scanPrune, asBVarList_map_bvar] at hnp
    by_cases hall : zs.all (allowedAt d xs) = true
    · simp [hall] at hnp
    · have hfalse : zs.all (allowedAt d xs) = false := by
        cases hb : zs.all (allowedAt d xs)
        · rfl
        · exact absurd hb hall
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, PruneScan.needPrune.injEq] at hnp
      rcases hnp with ⟨rfl, rfl, rfl⟩
      refine ⟨by simp [fmv], by simpa using ha.1, hzs, hfalse, fun _ hf => hf⟩
termination_by sizeOf t
where
  -- Helper extracting the failing argument from `scanPruneList = .needPrune`.
  list_need (d : Nat) (xs : List BVarId) (args : List PTerm)
      (hnp : scanPrune.scanPruneList d xs args = .needPrune G ys d') :
      ∃ a ∈ args, scanPrune d xs a = .needPrune G ys d' := by
    induction args with
    | nil => simp [scanPrune.scanPruneList] at hnp
    | cons a as ih =>
      simp only [scanPrune.scanPruneList] at hnp
      cases ha' : scanPrune d xs a with
      | ok =>
        rw [ha'] at hnp
        obtain ⟨b, hb, hnb⟩ := ih hnp
        exact ⟨b, List.mem_cons_of_mem a hb, hnb⟩
      | rigidEscape _ _ => rw [ha'] at hnp; cases hnp
      | needPrune G0 ys0 d0 =>
        rw [ha'] at hnp
        injection hnp with h1 h2 h3
        subst h1; subst h2; subst h3
        exact ⟨a, List.mem_cons_self, ha'⟩

/-- **MGU Minimality of `pruneSingleSubst`:** Whenever `scanPrune 0 xs t = .needPrune G ys d'`,
any valid unifier `θ` of `F(xs) =?= t` factors through `pruneSingleSubst G ys d' xs H` via an
explicit extension `δ` assigning `H`. -/
theorem pruneSingleSubst_mgu {ar arOut : MVarId → Nat} {θ : PSubst}
    (hθ : ValidSubst ar arOut θ) {F G H : MVarId} {d' : Nat}
    {xs ys : List BVarId} {t : PTerm}
    (harF : xs.length = ar F) (hat : HasArity ar t) (hpt : IsPattern t)
    (hnp : scanPrune 0 xs t = .needPrune G ys d')
    (hGlt : G < H)
    (hunif : psubst θ (.mvar F (xs.map PTerm.bvar)) = psubst θ t) :
    ∃ δ : PSubst,
      ValidSubst (Function.update ar H (keptPrunePosRev d' xs ys).length) arOut δ ∧
      (∀ v, v < H → applyVar (compSubst δ (pruneSingleSubst G ys d' xs H))
          (Function.update ar H (keptPrunePosRev d' xs ys).length) v = applyVar θ ar v) ∧
      (∀ s, AllMVarsLt H s → HasArity ar s → IsPattern s →
        psubst δ (psubst (pruneSingleSubst G ys d' xs H) s) = psubst θ s) := by
  obtain ⟨_, harG, _, _, hfreeG⟩ := scanPrune_needPrune_spec (arOut := arOut) hat hpt hnp
  let kp := keptPrunePosRev d' xs ys
  let ar' := Function.update ar H kp.length
  have hσ : ValidSubst ar' ar' (pruneSingleSubst G ys d' xs H) :=
    pruneSingleSubst_valid harG (Nat.ne_of_gt hGlt)
  obtain ⟨hcF, _, _, hlamF⟩ := applyVar_valid hθ F
  have hlamF' : (xs.map PTerm.bvar).length ≤ leadingLams (applyVar θ ar F) := by
    simp [harF, hlamF]
  obtain ⟨bodyF, hFbody, happF⟩ := applySpine_of_le_leadingLams hlamF'
  rw [psubst_mvar_eq_applySpine_applyVar θ F harF, happF] at hunif
  have hrx : (xs.map PTerm.bvar).reverse = xs.reverse.map PTerm.bvar := (List.map_reverse).symm
  rw [hrx] at hunif
  rw [hFbody, closedAt_lams, Nat.zero_add] at hcF
  have hfbT : FreeBVarsIn 0 xs (psubst θ t) := by
    rw [← hunif]
    have h0 := freeBVarsIn_substEnv_bvars (d := 0) (vs := xs.reverse) (by simpa using hcF)
    exact freeBVarsIn_subset (fun z hz => List.mem_reverse.mp hz) h0
  have hfbG : FreeBVarsIn d' xs (psubst θ (.mvar G (ys.map PTerm.bvar))) := hfreeG hθ hfbT
  obtain ⟨hcG, hpG, haG, hlamG⟩ := applyVar_valid hθ G
  have hlamG' : (ys.map PTerm.bvar).length ≤ leadingLams (applyVar θ ar G) := by
    simp [harG, hlamG]
  obtain ⟨bodyG, hGbody, happG⟩ := applySpine_of_le_leadingLams hlamG'
  rw [psubst_mvar_eq_applySpine_applyVar θ G harG, happG] at hfbG
  have hry : (ys.map PTerm.bvar).reverse = ys.reverse.map PTerm.bvar := (List.map_reverse).symm
  rw [hry] at hfbG
  rw [hGbody, closedAt_lams, Nat.zero_add] at hcG
  rw [hGbody, isPattern_lams] at hpG
  rw [hGbody, hasArity_lams] at haG
  have hcG' : ClosedAt (0 + ys.reverse.length) bodyG := by simpa using hcG
  have hfbBody : FreeBVarsIn 0 kp bodyG := by
    have h0 := freeBVarsIn_of_substEnv_freeBVarsIn (d := 0) (d' := d') hcG' (by simpa using hfbG)
    simpa [kp, keptPrunePosRev, allowedAt, List.length_reverse] using h0
  obtain ⟨bodyH, habs⟩ := exists_abstractOver_of_freeBVarsIn hfbBody
  obtain ⟨hcH, hsubH, _⟩ := abstractOver_spec habs
  have hpH : IsPattern bodyH := isPattern_abstractOver hpG habs
  have haH : HasArity arOut bodyH := hasArity_abstractOver haG habs
  let uH := PTerm.lams kp.length bodyH
  let δ : PSubst := (H, uH) :: θ
  have hδ : ValidSubst ar' arOut δ := by
    refine ⟨fun K u hlook => ?_, fun K hnone => ?_⟩
    · simp only [δ, lookupSubst_cons] at hlook
      split_ifs at hlook with hKH
      · injection hlook with hEq; subst hKH; subst hEq
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [closedAt_lams, Nat.zero_add]; simpa using hcH
        · rw [isPattern_lams]; exact hpH
        · rw [hasArity_lams]; exact haH
        · rw [leadingLams_lams]; simp [ar']
      · have harEq : ar' K = ar K := Function.update_of_ne hKH _ ar
        rw [harEq]; exact hθ.bound_ok K u hlook
    · simp only [δ, lookupSubst_cons] at hnone
      by_cases hKH : K = H
      · simp [hKH] at hnone
      · simp only [hKH, ↓reduceIte] at hnone
        have harEq : ar' K = ar K := Function.update_of_ne hKH _ ar
        rw [harEq]; exact hθ.unbound_arity K hnone
  have happ_eq : ∀ v, v < H →
      applyVar (compSubst δ (pruneSingleSubst G ys d' xs H)) ar' v = applyVar θ ar v := by
    intro v hv
    have hvH : v ≠ H := Nat.ne_of_lt hv
    have harv : ar' v = ar v := Function.update_of_ne hvH _ ar
    rw [← psubst_applyVar_eq_comp hσ hδ v]
    by_cases hvG : v = G
    · rw [hvG]
      have hGbody' : applyVar θ ar G = PTerm.lams ys.length bodyG := by
        simpa [List.length_map] using hGbody
      have hstep : applyVar (pruneSingleSubst G ys d' xs H) ar' G =
          PTerm.lams ys.length (.mvar H (kp.map PTerm.bvar)) := by
        simp [applyVar, pruneSingleSubst, kp]
      rw [hstep, psubst_lams, hGbody']
      congr 1
      simp only [psubst, psubstList_eq_map, psubst_map_bvar, δ, lookupSubst_cons, ↓reduceIte]
      have hlenK : kp.length = (kp.map PTerm.bvar).length := by simp
      dsimp only [uH]
      rw [hlenK, applySpine_lams]
      have hrk : (kp.map PTerm.bvar).reverse = kp.reverse.map PTerm.bvar := (List.map_reverse).symm
      rw [hrk]
      exact hsubH
    · have h1 : applyVar (pruneSingleSubst G ys d' xs H) ar' v = idTerm v (ar v) := by
        simp [applyVar, pruneSingleSubst, hvG, idTerm, harv]
      rw [h1]
      have h2 : psubst δ (idTerm v (ar v)) = psubst θ (idTerm v (ar v)) := by
        refine psubst_eq_of_eq_on_fmv (fun K hK => ?_)
        simp only [idTerm, fmv_lams, fmv, fmvList_map_bvar, List.mem_singleton] at hK
        subst hK
        simp [δ, hvH]
      rw [h2]
      exact psubst_idTerm_eq_applyVar hθ v
  refine ⟨δ, hδ, happ_eq, fun s hlt has hps => ?_⟩
  have has' : HasArity ar' s := (hasArity_congr (fun v hv =>
    (Function.update_of_ne (Nat.ne_of_lt (hlt v hv)) _ ar).symm)).mp has
  rw [psubst_comp hσ hδ has' hps]
  exact psubst_eq_of_applyVar_eq_across (validSubst_comp hσ hδ) hθ has' has hps
    (fun v hv => happ_eq v (hlt v hv))

/-- **Direct Flex–Rigid Solve Substitution (`flexRigidSolveSubst`):**
When `F ∉ fmv t` and `abstractOver 0 xs t = some body`, binds `F ↦ λx̄. body`. -/
def flexRigidSolveSubst (F : MVarId) (xs : List BVarId) (body : PTerm) : PSubst :=
  singleSubst F (PTerm.lams xs.length body)

/-- `flexRigidSolveSubst` is a valid pattern substitution from `ar` to `ar`. -/
theorem flexRigidSolveSubst_valid {ar : MVarId → Nat} {F : MVarId} {xs : List BVarId}
    {t body : PTerm}
    (harF : xs.length = ar F) (hat : HasArity ar t) (hpt : IsPattern t)
    (habs : abstractOver 0 xs t = some body) :
    ValidSubst ar ar (flexRigidSolveSubst F xs body) := by
  obtain ⟨hc, _, _⟩ := abstractOver_spec habs
  refine ⟨fun K u hlook => ?_, fun _ _ => rfl⟩
  simp only [flexRigidSolveSubst, lookupSubst_single] at hlook
  split_ifs at hlook with hKF
  · injection hlook with hEq
    subst hEq; rw [hKF]
    exact ⟨by rw [closedAt_lams, Nat.zero_add]; simpa using hc,
           by rw [isPattern_lams]; exact isPattern_abstractOver hpt habs,
           by rw [hasArity_lams]; exact hasArity_abstractOver hat habs,
           by rw [leadingLams_lams, harF]; omega⟩

/-- **Soundness of `flexRigidSolveSubst`:** When `F ∉ fmv t` and `abstractOver 0 xs t = some body`,
`flexRigidSolveSubst F xs body` unifies `F(xs) =?= t`. -/
theorem flexRigidSolveSubst_sound {F : MVarId} {xs : List BVarId} {t body : PTerm}
    (hnot : F ∉ fmv t) (habs : abstractOver 0 xs t = some body) :
    psubst (flexRigidSolveSubst F xs body) (.mvar F (xs.map PTerm.bvar)) =
      psubst (flexRigidSolveSubst F xs body) t := by
  obtain ⟨_, hsub, _⟩ := abstractOver_spec habs
  have hrhs : psubst (flexRigidSolveSubst F xs body) t = t :=
    psubst_eq_self_of_disjoint (fun K hK => by
      have hne : K ≠ F := fun h => hnot (h ▸ hK)
      simp [flexRigidSolveSubst, hne])
  rw [hrhs]
  simp only [psubst, psubstList_eq_map, psubst_map_bvar, flexRigidSolveSubst, lookupSubst_single,
    ↓reduceIte]
  have hxlen : xs.length = (xs.map PTerm.bvar).length := by simp
  rw [hxlen, applySpine_lams]
  have hrx : (xs.map PTerm.bvar).reverse = xs.reverse.map PTerm.bvar := (List.map_reverse).symm
  rw [hrx]
  exact hsub

/-- **MGU Minimality of `flexRigidSolveSubst`:** Any valid unifier `θ` of `F(xs) =?= t`
already factors `θ = θ ∘ flexRigidSolveSubst F xs body` (with `δ := θ`!). -/
theorem flexRigidSolveSubst_mgu {ar arOut : MVarId → Nat} {θ : PSubst}
    (hθ : ValidSubst ar arOut θ) {F : MVarId} {xs : List BVarId} {t body : PTerm}
    (hxs : xs.Nodup) (harF : xs.length = ar F) (hat : HasArity ar t) (hpt : IsPattern t)
    (habs : abstractOver 0 xs t = some body)
    (hunif : psubst θ (.mvar F (xs.map PTerm.bvar)) = psubst θ t) :
    (∀ v, applyVar (compSubst θ (flexRigidSolveSubst F xs body)) ar v = applyVar θ ar v) ∧
      (∀ s, HasArity ar s → IsPattern s →
        psubst θ (psubst (flexRigidSolveSubst F xs body) s) = psubst θ s) := by
  have hσ : ValidSubst ar ar (flexRigidSolveSubst F xs body) :=
    flexRigidSolveSubst_valid harF hat hpt habs
  obtain ⟨hc, hsub, _⟩ := abstractOver_spec habs
  have hpB : IsPattern body := isPattern_abstractOver hpt habs
  have haB : HasArity ar body := hasArity_abstractOver hat habs
  obtain ⟨hcF, _, _, hlamF⟩ := applyVar_valid hθ F
  have hlamF' : (xs.map PTerm.bvar).length ≤ leadingLams (applyVar θ ar F) := by
    simp [harF, hlamF]
  obtain ⟨bodyF, hFbody, happF⟩ := applySpine_of_le_leadingLams hlamF'
  rw [psubst_mvar_eq_applySpine_applyVar θ F harF, happF] at hunif
  have hrx : (xs.map PTerm.bvar).reverse = xs.reverse.map PTerm.bvar := (List.map_reverse).symm
  rw [hrx] at hunif
  rw [hFbody, closedAt_lams, Nat.zero_add] at hcF
  have heq_sub : substEnv 0 (xs.reverse.map PTerm.bvar) (psubst θ body) =
      substEnv 0 (xs.reverse.map PTerm.bvar) bodyF := by
    rw [← psubst_substEnv_comm hθ 0 xs.reverse haB hpB, hsub, ← hunif]
  have hcPB : ClosedAt (0 + xs.length) (psubst θ body) :=
    closedAt_psubst hθ haB hpB hc
  have hbody_eq : psubst θ body = bodyF :=
    substEnv_bvars_injective hxs hcPB (by simpa using hcF) heq_sub
  have happ_eq : ∀ v, applyVar (compSubst θ (flexRigidSolveSubst F xs body)) ar v =
      applyVar θ ar v := by
    intro v
    rw [← psubst_applyVar_eq_comp hσ hθ v]
    by_cases hvF : v = F
    · rw [hvF]
      have hFbody' : applyVar θ ar F = PTerm.lams xs.length bodyF := by
        simpa [List.length_map] using hFbody
      have hstep : applyVar (flexRigidSolveSubst F xs body) ar F = PTerm.lams xs.length body := by
        simp [applyVar, flexRigidSolveSubst]
      rw [hstep, psubst_lams, hbody_eq, hFbody']
    · have h1 : applyVar (flexRigidSolveSubst F xs body) ar v = idTerm v (ar v) := by
        simp [applyVar, flexRigidSolveSubst, hvF, idTerm]
      rw [h1]
      exact psubst_idTerm_eq_applyVar hθ v
  refine ⟨happ_eq, fun s has hps => ?_⟩
  rw [psubst_comp hσ hθ has hps]
  exact psubst_eq_of_applyVar_eq (validSubst_comp hσ hθ) hθ has hps (fun v _ => happ_eq v)

/-- **Composite Flex–Rigid Pruning & Solving Driver (`pruneAndSolveFuel`):**
Iterates `pruneSingleSubst` until `t` contains no forbidden meta-variable arguments and then
binds `F ↦ λx̄. body`, returning `(nextId', σ)` or `none` on occurs-check / rigid scope escape. -/
def pruneAndSolveFuel : Nat → MVarId → List BVarId → PTerm → Nat → Option (Nat × PSubst)
  | 0, _, _, _, _ => none
  | fuel + 1, F, xs, t, nextId =>
    if (fmv t).contains F then
      none
    else
      match scanPrune 0 xs t with
      | .rigidEscape _ _ => none
      | .needPrune G ys d' =>
        let σ₁ := pruneSingleSubst G ys d' xs nextId
        match pruneAndSolveFuel fuel F xs (psubst σ₁ t) (nextId + 1) with
        | some (nextId', σ₂) => some (nextId', compSubst σ₂ σ₁)
        | none => none
      | .ok =>
        match abstractOver 0 xs t with
        | some body => some (nextId, flexRigidSolveSubst F xs body)
        | none => none

end PNP.Miller91PruningRaisingMGUCore
