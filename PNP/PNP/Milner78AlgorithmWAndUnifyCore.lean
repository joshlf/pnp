/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Milner78TypeSystemAndSubstCore
import Mathlib.Data.Finset.Card

/-!
# Milner (1978) Robinson Unification (MGU) and Algorithm `W` Soundness, Completeness & Principality

This module constructs self-contained computable Robinson unification (`hmUnify`) with occurs-check
and Milner's polymorphic type-inference algorithm `W` (`algoW`), proving exact soundness,
completeness, idempotent Most General Unifier (`MGU`), and principal-type inference for Core ML
(Robin Milner, *"A theory of type polymorphism in programming"*, *J. Comput. System Sci.*
**17**(3):348–375, 1978, `doi:10.1016/0022-0000(78)90014-4`; Luis Damas & Robin Milner,
*"Principal type-schemes for functional programs"*, POPL 1982).

## Main Contents

1. **Occurs-Check and Structural Robinson Unification (`hmUnify`):**
   - Pure primitive-recursive Martelli–Montanari unification `unifyStep` / `unifyVars` indexed
     by explicit variable-count and term-size fuel, enabling kernel-level `rfl`/`decide` reduction
     without `WellFounded.fix` overhead.
   - Occurs-check impossibility (`not_unifiable_of_occurs`) via strict monotype size growth.
   - Full MGU theorem (`hmUnify_mgu`): soundness, completeness, idempotence (`compSubst S S = S`),
     universal most-general property (`compSubst U S = U` for every unifier `U`), and variable-
     support confinement (`SubstSupport`).
2. **Fresh-Variable Threading Invariants (`BoundedMono`, `BoundedEnv`, `SubstClosed`):**
   - Tracks upper bounds on free type variables and substitution domains/ranges across recursive
     calls of Algorithm `W`.
3. **Milner's Algorithm `W` (`algoW`):**
   - Computable `algoW (n : ℕ) (Γ : TypeEnv) (e : Expr) : Option (TSubst × MonoType × ℕ)`.
   - Freshness invariant (`algoW_fresh`): `n ≤ n'`, `BoundedMono n' τ`, `SubstClosed n' S`.
   - Unconditional Soundness (`milner78_algoW_sound`):
     `algoW n Γ e = some (S, τ, n') → HMHasType (applyEnv S Γ) e τ`.
   - Completeness & Principality (`milner78_algoW_complete_principal`):
     if `HMHasType (applyEnv S₀ Γ) e τ₀` under a well-formed `n`-bounded environment `Γ`, then
     `algoW n Γ e` succeeds with `(S, τ, n')` and there exists `R : TSubst` satisfying
     `∀ v < n, applySubst R (S v) = S₀ v` (hence `applyEnv R (applyEnv S Γ) = applyEnv S₀ Γ`)
     and `applySubst R τ = τ₀`.
-/

namespace PNP.Milner78AlgorithmWAndUnifyCore

open PNP.Milner78TypeSystemAndSubstCore

/-! ## Section 1: Occurs-Check and Monotype Size Lower Bounds -/

/-- Decidable occurs-check: returns `true` iff type variable `v` occurs in monotype `τ`. -/
def occurs (v : ℕ) : MonoType → Bool
  | .tVar u => u == v
  | .tBase _ => false
  | .tArr a b => occurs v a || occurs v b
  | .tProd a b => occurs v a || occurs v b

/-- `occurs v τ = true` iff `v ∈ ftvMono τ`. -/
theorem occurs_eq_true_iff {v : ℕ} : ∀ {τ : MonoType}, occurs v τ = true ↔ v ∈ ftvMono τ
  | .tVar u => by
    simp only [occurs, ftvMono, List.mem_singleton, beq_iff_eq]
    exact eq_comm
  | .tBase _ => by simp [occurs, ftvMono]
  | .tArr a b => by
    simp only [occurs, Bool.or_eq_true, ftvMono, List.mem_append, occurs_eq_true_iff]
  | .tProd a b => by
    simp only [occurs, Bool.or_eq_true, ftvMono, List.mem_append, occurs_eq_true_iff]

/-- `occurs v τ = false` iff `v ∉ ftvMono τ`. -/
theorem occurs_eq_false_iff {v : ℕ} {τ : MonoType} : occurs v τ = false ↔ v ∉ ftvMono τ := by
  rw [← occurs_eq_true_iff]
  cases occurs v τ <;> simp

/-- If `v ∈ ftvMono τ`, then `monoSize (S v) ≤ monoSize (applySubst S τ)`. -/
theorem monoSize_le_applySubst_of_mem {S : TSubst} {v : ℕ} :
    ∀ {τ : MonoType}, v ∈ ftvMono τ → monoSize (S v) ≤ monoSize (applySubst S τ)
  | .tVar u, hv => by
    simp only [ftvMono, List.mem_singleton] at hv
    subst hv
    exact Nat.le_refl _
  | .tBase _, hv => by simp [ftvMono] at hv
  | .tArr a b, hv => by
    simp only [ftvMono, List.mem_append] at hv
    simp only [applySubst, monoSize]
    rcases hv with ha | hb
    · have h := monoSize_le_applySubst_of_mem (S := S) ha; omega
    · have h := monoSize_le_applySubst_of_mem (S := S) hb; omega
  | .tProd a b, hv => by
    simp only [ftvMono, List.mem_append] at hv
    simp only [applySubst, monoSize]
    rcases hv with ha | hb
    · have h := monoSize_le_applySubst_of_mem (S := S) ha; omega
    · have h := monoSize_le_applySubst_of_mem (S := S) hb; omega

/-- Strict occurs-check size growth: if `v ∈ ftvMono τ` and `τ ≠ .tVar v`, then
`monoSize (S v) < monoSize (applySubst S τ)` for every substitution `S`. -/
theorem monoSize_lt_applySubst_of_occurs {S : TSubst} {v : ℕ} :
    ∀ {τ : MonoType}, v ∈ ftvMono τ → τ ≠ .tVar v → monoSize (S v) < monoSize (applySubst S τ)
  | .tVar u, hv, hne => by
    simp only [ftvMono, List.mem_singleton] at hv
    exact absurd (congrArg MonoType.tVar hv.symm) hne
  | .tBase _, hv, _ => by simp [ftvMono] at hv
  | .tArr a b, hv, _ => by
    simp only [ftvMono, List.mem_append] at hv
    simp only [applySubst, monoSize]
    have hpa := monoSize_pos (applySubst S a)
    have hpb := monoSize_pos (applySubst S b)
    rcases hv with ha | hb
    · have h := monoSize_le_applySubst_of_mem (S := S) ha; omega
    · have h := monoSize_le_applySubst_of_mem (S := S) hb; omega
  | .tProd a b, hv, _ => by
    simp only [ftvMono, List.mem_append] at hv
    simp only [applySubst, monoSize]
    have hpa := monoSize_pos (applySubst S a)
    have hpb := monoSize_pos (applySubst S b)
    rcases hv with ha | hb
    · have h := monoSize_le_applySubst_of_mem (S := S) ha; omega
    · have h := monoSize_le_applySubst_of_mem (S := S) hb; omega

/-- Occurs-check impossibility: if `v ∈ ftvMono τ` and `τ ≠ .tVar v`, no substitution can unify
`tVar v` with `τ`. -/
theorem not_unifiable_of_occurs {v : ℕ} {τ : MonoType}
    (hv : v ∈ ftvMono τ) (hne : τ ≠ .tVar v) (U : TSubst) :
    applySubst U (.tVar v) ≠ applySubst U τ := by
  intro heq
  have hlt := monoSize_lt_applySubst_of_occurs (S := U) hv hne
  simp only [applySubst] at heq
  rw [heq] at hlt
  exact Nat.lt_irrefl _ hlt

/-! ## Section 2: Single-Variable Elimination and Equation-List Helpers -/

/-- A finite list of monotype unification constraints. -/
abbrev EqList := List (MonoType × MonoType)

/-- Applies substitution `S` to both sides of every equation in `eqs`. -/
def applyEqs (S : TSubst) (eqs : EqList) : EqList :=
  eqs.map (fun p => (applySubst S p.1, applySubst S p.2))

/-- Total monotype node size across all equations in `eqs`. -/
def sizeEqs : EqList → ℕ
  | [] => 0
  | (a, b) :: rest => monoSize a + monoSize b + sizeEqs rest

/-- List of all type variables occurring anywhere in `eqs` (with possible duplicates). -/
def ftvEqs (eqs : EqList) : List ℕ :=
  eqs.flatMap (fun p => ftvMono p.1 ++ ftvMono p.2)

/-- Finite set of distinct type variables occurring in `eqs`. -/
def varsEqs (eqs : EqList) : Finset ℕ :=
  (ftvEqs eqs).toFinset

/-- `S` is a unifier of equation list `eqs` when `applySubst S p.1 = applySubst S p.2` for all
`p ∈ eqs`. -/
def IsUnifier (S : TSubst) (eqs : EqList) : Prop :=
  ∀ p ∈ eqs, applySubst S p.1 = applySubst S p.2

/-- Support confinement: `S` fixes every variable outside `V` and maps variables inside `V` to
monotypes whose free variables all lie inside `V`. -/
def SubstSupport (V : Finset ℕ) (S : TSubst) : Prop :=
  (∀ v, v ∉ V → S v = .tVar v) ∧ (∀ v ∈ V, ∀ w ∈ ftvMono (S v), w ∈ V)

/-- Identity substitution is supported on every variable set `V`. -/
theorem substSupport_id (V : Finset ℕ) : SubstSupport V idSubst :=
  ⟨fun _ _ => rfl, fun v hv w hw => by simp [idSubst, ftvMono] at hw; exact hw ▸ hv⟩

/-- Monotonicity of `SubstSupport` under enlarging the allowed variable set. -/
theorem substSupport_mono {V₁ V₂ : Finset ℕ} {S : TSubst}
    (hsub : V₁ ⊆ V₂) (hS : SubstSupport V₁ S) : SubstSupport V₂ S := by
  refine ⟨fun v hv => hS.1 v (fun hm => hv (hsub hm)), fun v hv w hw => ?_⟩
  by_cases h1 : v ∈ V₁
  · exact hsub (hS.2 v h1 w hw)
  · rw [hS.1 v h1] at hw
    simp only [ftvMono, List.mem_singleton] at hw
    exact hw ▸ hv

/-- Composition of two substitutions supported on `V` remains supported on `V`. -/
theorem substSupport_comp {V : Finset ℕ} {S₂ S₁ : TSubst}
    (h₂ : SubstSupport V S₂) (h₁ : SubstSupport V S₁) : SubstSupport V (compSubst S₂ S₁) := by
  constructor
  · intro v hv
    simp only [compSubst, h₁.1 v hv, applySubst, h₂.1 v hv]
  · intro v hv w hw
    simp only [compSubst, mem_ftvMono_applySubst] at hw
    rcases hw with ⟨u, hu, hwu⟩
    exact h₂.2 u (h₁.2 v hv u hu) w hwu

/-- `singleSubst v τ` is supported on `V` when `v ∈ V` and `ftvMono τ ⊆ V`. -/
theorem substSupport_singleSubst {V : Finset ℕ} {v : ℕ} {τ : MonoType}
    (hv : v ∈ V) (hτ : ∀ w ∈ ftvMono τ, w ∈ V) : SubstSupport V (singleSubst v τ) := by
  constructor
  · intro u hu
    have hne : u ≠ v := fun heq => hu (heq ▸ hv)
    simp [singleSubst, hne]
  · intro u hu w hw
    simp only [singleSubst] at hw
    by_cases huv : u = v
    · simp only [huv, ↓reduceIte] at hw; exact hτ w hw
    · simp only [huv, ↓reduceIte, ftvMono, List.mem_singleton] at hw
      exact hw ▸ hu

/-- Eliminating variable `v` via `singleSubst v τ` with `v ∉ ftvMono τ` removes `v` from the
free variables of any monotype. -/
theorem not_mem_ftvMono_applySubst_singleSubst {v : ℕ} {τ : MonoType}
    (hnot : v ∉ ftvMono τ) (σ : MonoType) :
    v ∉ ftvMono (applySubst (singleSubst v τ) σ) := by
  rw [mem_ftvMono_applySubst]
  rintro ⟨u, _, hvu⟩
  simp only [singleSubst] at hvu
  by_cases huv : u = v
  · simp only [huv, ↓reduceIte] at hvu; exact hnot hvu
  · simp only [huv, ↓reduceIte, ftvMono, List.mem_singleton] at hvu
    exact huv hvu.symm

/-- If `U v = applySubst U τ`, then `compSubst U (singleSubst v τ) = U`. -/
theorem compSubst_singleSubst_eq {U : TSubst} {v : ℕ} {τ : MonoType}
    (h : U v = applySubst U τ) : compSubst U (singleSubst v τ) = U := by
  funext u
  simp only [compSubst, singleSubst]
  by_cases huv : u = v
  · subst huv; simp [h]
  · simp [huv, applySubst]

/-- `singleSubst v τ` leaves `τ` unchanged when `v ∉ ftvMono τ`. -/
theorem applySubst_singleSubst_self_of_not_mem {v : ℕ} {τ : MonoType}
    (hnot : v ∉ ftvMono τ) : applySubst (singleSubst v τ) τ = τ := by
  trans applySubst idSubst τ
  · apply applySubst_eq_of_eq_on_ftv
    intro u hu
    have hne : u ≠ v := fun heq => hnot (heq ▸ hu)
    simp [singleSubst, hne, idSubst]
  · exact applySubst_id τ

/-- Membership characterization for `varsEqs eqs`. -/
theorem mem_varsEqs_iff {w : ℕ} {eqs : EqList} :
    w ∈ varsEqs eqs ↔ ∃ p ∈ eqs, w ∈ ftvMono p.1 ∨ w ∈ ftvMono p.2 := by
  simp [varsEqs, ftvEqs]

/-- Eliminating `v` via `singleSubst v τ` (with `v ∉ ftvMono τ`, `v ∈ varsEqs eqs`, and
`ftvMono τ ⊆ varsEqs eqs`) strictly reduces the distinct variable count of `rest ⊆ eqs`. -/
theorem varsEqs_applyEqs_singleSubst_ssubset {v : ℕ} {τ : MonoType} {rest eqs : EqList}
    (hnot : v ∉ ftvMono τ)
    (hv : v ∈ varsEqs eqs)
    (hτ : ∀ w ∈ ftvMono τ, w ∈ varsEqs eqs)
    (hrest : ∀ p ∈ rest, p ∈ eqs) :
    varsEqs (applyEqs (singleSubst v τ) rest) ⊂ varsEqs eqs := by
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro w hw
    rw [mem_varsEqs_iff] at hw
    rcases hw with ⟨p, hp, hwp⟩
    simp only [applyEqs, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩
    rcases hwp with hw₁ | hw₂
    · rw [mem_ftvMono_applySubst] at hw₁
      rcases hw₁ with ⟨u, hu, hwu⟩
      simp only [singleSubst] at hwu
      by_cases huv : u = v
      · simp only [huv, ↓reduceIte] at hwu; exact hτ w hwu
      · simp only [huv, ↓reduceIte, ftvMono, List.mem_singleton] at hwu
        rw [hwu]
        exact mem_varsEqs_iff.mpr ⟨q, hrest q hq, Or.inl hu⟩
    · rw [mem_ftvMono_applySubst] at hw₂
      rcases hw₂ with ⟨u, hu, hwu⟩
      simp only [singleSubst] at hwu
      by_cases huv : u = v
      · simp only [huv, ↓reduceIte] at hwu; exact hτ w hwu
      · simp only [huv, ↓reduceIte, ftvMono, List.mem_singleton] at hwu
        rw [hwu]
        exact mem_varsEqs_iff.mpr ⟨q, hrest q hq, Or.inr hu⟩
  · intro heq
    have hv' : v ∈ varsEqs (applyEqs (singleSubst v τ) rest) := heq ▸ hv
    rw [mem_varsEqs_iff] at hv'
    rcases hv' with ⟨p, hp, hvp⟩
    simp only [applyEqs, List.mem_map] at hp
    rcases hp with ⟨q, _, rfl⟩
    rcases hvp with hv₁ | hv₂
    · exact not_mem_ftvMono_applySubst_singleSubst hnot q.1 hv₁
    · exact not_mem_ftvMono_applySubst_singleSubst hnot q.2 hv₂

/-- Composing a unifier `S₂` of `applyEqs S₁ rest` with `S₁` yields a unifier of `rest`. -/
theorem isUnifier_comp_of_applyEqs {S₂ S₁ : TSubst} {rest : EqList}
    (h : IsUnifier S₂ (applyEqs S₁ rest)) : IsUnifier (compSubst S₂ S₁) rest := by
  intro p hp
  rw [applySubst_comp, applySubst_comp]
  exact h (applySubst S₁ p.1, applySubst S₁ p.2) (List.mem_map.mpr ⟨p, hp, rfl⟩)

/-- If `U` unifies `rest` and `compSubst U S₁ = U`, then `U` unifies `applyEqs S₁ rest`. -/
theorem isUnifier_applyEqs_of_comp {U S₁ : TSubst} {rest : EqList}
    (hU : IsUnifier U rest) (hcomp : compSubst U S₁ = U) :
    IsUnifier U (applyEqs S₁ rest) := by
  intro p hp
  simp only [applyEqs, List.mem_map] at hp
  rcases hp with ⟨q, hq, rfl⟩
  rw [← applySubst_comp, ← applySubst_comp, hcomp]
  exact hU q hq

/-! ## Section 3: Primitive-Recursive Robinson Unification (`hmUnify`) and MGU Proof -/

/-- Inner structurally recursive step of Martelli–Montanari unification, consuming `sFuel` on
constructor decomposition, identical-variable deletion, and base-type matching, and delegating
variable-elimination steps to `cont` (which consumes one variable-fuel unit). -/
def unifyStep (cont : EqList → Option TSubst) : ℕ → EqList → Option TSubst
  | 0, [] => some idSubst
  | 0, _ :: _ => none
  | _ + 1, [] => some idSubst
  | sFuel + 1, (τ₁, τ₂) :: rest =>
    match τ₁, τ₂ with
    | .tVar v, .tVar u =>
      if v = u then unifyStep cont sFuel rest
      else
        let S₁ := singleSubst v (.tVar u)
        (cont (applyEqs S₁ rest)).map (fun S₂ => compSubst S₂ S₁)
    | .tVar v, τ =>
      if occurs v τ then none
      else
        let S₁ := singleSubst v τ
        (cont (applyEqs S₁ rest)).map (fun S₂ => compSubst S₂ S₁)
    | τ, .tVar v =>
      if occurs v τ then none
      else
        let S₁ := singleSubst v τ
        (cont (applyEqs S₁ rest)).map (fun S₂ => compSubst S₂ S₁)
    | .tBase b₁, .tBase b₂ =>
      if b₁ = b₂ then unifyStep cont sFuel rest else none
    | .tArr a₁ b₁, .tArr a₂ b₂ =>
      unifyStep cont sFuel ((a₁, a₂) :: (b₁, b₂) :: rest)
    | .tProd a₁ b₁, .tProd a₂ b₂ =>
      unifyStep cont sFuel ((a₁, a₂) :: (b₁, b₂) :: rest)
    | _, _ => none

/-- Outer structurally recursive Robinson unification bounded by variable-elimination fuel
`vFuel`. -/
def unifyVars : ℕ → EqList → Option TSubst
  | 0, eqs => unifyStep (fun _ => none) (sizeEqs eqs) eqs
  | vFuel + 1, eqs => unifyStep (fun eqs' => unifyVars vFuel eqs') (sizeEqs eqs) eqs

/-- Computable Robinson unification `hmUnify τ₁ τ₂` with occurs-check. -/
def hmUnify (τ₁ τ₂ : MonoType) : Option TSubst :=
  unifyVars (ftvMono τ₁ ++ ftvMono τ₂).length [(τ₁, τ₂)]

/-- Unified soundness, completeness, variable-support, and universal-MGU specification for
unification of equation list `eqs`. -/
def UnifySpec (eqs : EqList) (res : Option TSubst) : Prop :=
  (∀ S, res = some S →
    IsUnifier S eqs ∧
    SubstSupport (varsEqs eqs) S ∧
    ∀ U, IsUnifier U eqs → compSubst U S = U) ∧
  (∀ U, IsUnifier U eqs → ∃ S, res = some S)

/-- Helper proving `UnifySpec` for a variable-elimination step given `UnifySpec` on the
substituted tail `applyEqs (singleSubst v τ) rest`. -/
private theorem unifySpec_of_elim {v : ℕ} {τ : MonoType} {rest eqs : EqList}
    {res' : Option TSubst}
    (hnot : v ∉ ftvMono τ)
    (heq_vars : varsEqs eqs = varsEqs ((.tVar v, τ) :: rest))
    (hiff_unif : ∀ U, IsUnifier U eqs ↔ (U v = applySubst U τ ∧ IsUnifier U rest))
    (hspec : UnifySpec (applyEqs (singleSubst v τ) rest) res') :
    UnifySpec eqs (res'.map (fun S₂ => compSubst S₂ (singleSubst v τ))) := by
  let S₁ := singleSubst v τ
  have hv_mem : v ∈ varsEqs eqs :=
    heq_vars ▸ mem_varsEqs_iff.mpr ⟨(.tVar v, τ), List.mem_cons_self, Or.inl (by simp [ftvMono])⟩
  have hτ_mem : ∀ w ∈ ftvMono τ, w ∈ varsEqs eqs := fun w hw =>
    heq_vars ▸ mem_varsEqs_iff.mpr ⟨(.tVar v, τ), List.mem_cons_self, Or.inr hw⟩
  have hss : varsEqs (applyEqs S₁ rest) ⊂ varsEqs eqs := by
    rw [heq_vars]
    exact varsEqs_applyEqs_singleSubst_ssubset hnot (heq_vars ▸ hv_mem)
      (fun w hw => heq_vars ▸ hτ_mem w hw) (fun _ hp => List.mem_cons_of_mem _ hp)
  have hS₁_supp : SubstSupport (varsEqs eqs) S₁ := substSupport_singleSubst hv_mem hτ_mem
  constructor
  · intro S hS
    simp only [Option.map_eq_some_iff] at hS
    rcases hS with ⟨S₂, hres', rfl⟩
    rcases hspec.1 S₂ hres' with ⟨hU₂, hsupp₂, hmgu₂⟩
    have hS_head : compSubst S₂ S₁ v = applySubst (compSubst S₂ S₁) τ := by
      simp only [compSubst, S₁, singleSubst, ↓reduceIte, applySubst_comp]
      rw [applySubst_singleSubst_self_of_not_mem hnot]
    have hS_rest : IsUnifier (compSubst S₂ S₁) rest := isUnifier_comp_of_applyEqs hU₂
    refine ⟨(hiff_unif _).mpr ⟨hS_head, hS_rest⟩,
      substSupport_comp (substSupport_mono hss.subset hsupp₂) hS₁_supp, ?_⟩
    intro U hU
    rcases (hiff_unif U).mp hU with ⟨hUv, hUrest⟩
    have hcomp₁ : compSubst U S₁ = U := compSubst_singleSubst_eq hUv
    have hU_tail : IsUnifier U (applyEqs S₁ rest) := isUnifier_applyEqs_of_comp hUrest hcomp₁
    have hcomp₂ : compSubst U S₂ = U := hmgu₂ U hU_tail
    rw [compSubst_assoc, hcomp₂, hcomp₁]
  · intro U hU
    rcases (hiff_unif U).mp hU with ⟨hUv, hUrest⟩
    have hcomp₁ : compSubst U S₁ = U := compSubst_singleSubst_eq hUv
    rcases hspec.2 U (isUnifier_applyEqs_of_comp hUrest hcomp₁) with ⟨S₂, hres'⟩
    exact ⟨compSubst S₂ S₁, by simp [hres', S₁]⟩

/-- Helper: `varsEqs ((τ, .tVar v) :: rest) = varsEqs ((.tVar v, τ) :: rest)`. -/
private theorem varsEqs_swap_head (τ₁ τ₂ : MonoType) (rest : EqList) :
    varsEqs ((τ₁, τ₂) :: rest) = varsEqs ((τ₂, τ₁) :: rest) := by
  ext w
  simp only [mem_varsEqs_iff, List.mem_cons]
  constructor
  · rintro ⟨p, rfl | hp, h⟩
    · exact ⟨(τ₂, τ₁), Or.inl rfl, h.symm⟩
    · exact ⟨p, Or.inr hp, h⟩
  · rintro ⟨p, rfl | hp, h⟩
    · exact ⟨(τ₁, τ₂), Or.inl rfl, h.symm⟩
    · exact ⟨p, Or.inr hp, h⟩

/-- Helper: decomposing `tArr` preserves `varsEqs`. -/
private theorem varsEqs_tArr_cons (a₁ b₁ a₂ b₂ : MonoType) (rest : EqList) :
    varsEqs ((.tArr a₁ b₁, .tArr a₂ b₂) :: rest) = varsEqs ((a₁, a₂) :: (b₁, b₂) :: rest) := by
  ext w
  simp only [mem_varsEqs_iff, List.mem_cons]
  constructor
  · rintro ⟨p, rfl | hp, h⟩
    · simp only [ftvMono, List.mem_append] at h
      rcases h with (ha | hb) | (ha | hb)
      · exact ⟨(a₁, a₂), Or.inl rfl, Or.inl ha⟩
      · exact ⟨(b₁, b₂), Or.inr (Or.inl rfl), Or.inl hb⟩
      · exact ⟨(a₁, a₂), Or.inl rfl, Or.inr ha⟩
      · exact ⟨(b₁, b₂), Or.inr (Or.inl rfl), Or.inr hb⟩
    · exact ⟨p, Or.inr (Or.inr hp), h⟩
  · rintro ⟨p, rfl | rfl | hp, h⟩
    · exact ⟨(.tArr a₁ b₁, .tArr a₂ b₂), Or.inl rfl, by
        simp only [ftvMono, List.mem_append]; tauto⟩
    · exact ⟨(.tArr a₁ b₁, .tArr a₂ b₂), Or.inl rfl, by
        simp only [ftvMono, List.mem_append]; tauto⟩
    · exact ⟨p, Or.inr hp, h⟩

/-- Helper: decomposing `tProd` preserves `varsEqs`. -/
private theorem varsEqs_tProd_cons (a₁ b₁ a₂ b₂ : MonoType) (rest : EqList) :
    varsEqs ((.tProd a₁ b₁, .tProd a₂ b₂) :: rest) = varsEqs ((a₁, a₂) :: (b₁, b₂) :: rest) := by
  ext w
  simp only [mem_varsEqs_iff, List.mem_cons]
  constructor
  · rintro ⟨p, rfl | hp, h⟩
    · simp only [ftvMono, List.mem_append] at h
      rcases h with (ha | hb) | (ha | hb)
      · exact ⟨(a₁, a₂), Or.inl rfl, Or.inl ha⟩
      · exact ⟨(b₁, b₂), Or.inr (Or.inl rfl), Or.inl hb⟩
      · exact ⟨(a₁, a₂), Or.inl rfl, Or.inr ha⟩
      · exact ⟨(b₁, b₂), Or.inr (Or.inl rfl), Or.inr hb⟩
    · exact ⟨p, Or.inr (Or.inr hp), h⟩
  · rintro ⟨p, rfl | rfl | hp, h⟩
    · exact ⟨(.tProd a₁ b₁, .tProd a₂ b₂), Or.inl rfl, by
        simp only [ftvMono, List.mem_append]; tauto⟩
    · exact ⟨(.tProd a₁ b₁, .tProd a₂ b₂), Or.inl rfl, by
        simp only [ftvMono, List.mem_append]; tauto⟩
    · exact ⟨p, Or.inr hp, h⟩

/-- Helper: `UnifySpec` is invariant under replacing `eqs` by an equivalent equation list with
identical unifiers and subset of variables. -/
private theorem unifySpec_of_sub {eqs₁ eqs₂ : EqList} {res : Option TSubst}
    (hvars : varsEqs eqs₂ ⊆ varsEqs eqs₁)
    (hunif : ∀ U, IsUnifier U eqs₁ ↔ IsUnifier U eqs₂)
    (hspec : UnifySpec eqs₂ res) : UnifySpec eqs₁ res := by
  refine ⟨fun S hS => ?_, fun U hU => hspec.2 U ((hunif U).mp hU)⟩
  rcases hspec.1 S hS with ⟨hUS, hsupp, hmgu⟩
  exact ⟨(hunif S).mpr hUS, substSupport_mono hvars hsupp,
    fun U hU => hmgu U ((hunif U).mp hU)⟩

/-- Helper: `UnifySpec` for an impossible equation list (no unifier exists) when returning `none`. -/
private theorem unifySpec_none {eqs : EqList} (hnone : ∀ U, ¬ IsUnifier U eqs) :
    UnifySpec eqs none :=
  ⟨(fun _ h => nomatch h), fun U hU => absurd hU (hnone U)⟩

/-- Inductive correctness of `unifyStep`: assuming `cont` satisfies `UnifySpec` on every equation
list with strictly fewer than `vFuel` distinct variables, `unifyStep cont sFuel eqs` satisfies
`UnifySpec` whenever `(varsEqs eqs).card ≤ vFuel` and `sizeEqs eqs ≤ sFuel`. -/
theorem unifyStep_spec {cont : EqList → Option TSubst} {vFuel : ℕ}
    (hcont : ∀ eqs', (varsEqs eqs').card < vFuel → UnifySpec eqs' (cont eqs')) :
    ∀ (sFuel : ℕ) (eqs : EqList),
      (varsEqs eqs).card ≤ vFuel → sizeEqs eqs ≤ sFuel →
      UnifySpec eqs (unifyStep cont sFuel eqs)
  | 0, [], _, _ => by
    refine ⟨fun S hS => ?_, fun _ _ => ⟨idSubst, rfl⟩⟩
    simp only [unifyStep, Option.some.injEq] at hS
    subst hS
    exact ⟨(fun _ hp => nomatch hp), substSupport_id _, fun U _ => compSubst_id_right U⟩
  | 0, (a, b) :: rest, _, hsize => by
    have ha := monoSize_pos a
    simp only [sizeEqs] at hsize
    omega
  | sFuel + 1, [], _, _ => by
    refine ⟨fun S hS => ?_, fun _ _ => ⟨idSubst, rfl⟩⟩
    simp only [unifyStep, Option.some.injEq] at hS
    subst hS
    exact ⟨(fun _ hp => nomatch hp), substSupport_id _, fun U _ => compSubst_id_right U⟩
  | sFuel + 1, (τ₁, τ₂) :: rest, hvars, hsize => by
    have hrest_vars_sub : varsEqs rest ⊆ varsEqs ((τ₁, τ₂) :: rest) := fun w hw => by
      rw [mem_varsEqs_iff] at hw ⊢
      rcases hw with ⟨p, hp, h⟩
      exact ⟨p, List.mem_cons_of_mem _ hp, h⟩
    have hrest_card : (varsEqs rest).card ≤ vFuel :=
      Nat.le_trans (Finset.card_le_card hrest_vars_sub) hvars
    cases τ₁ with
    | tVar v =>
      cases τ₂ with
      | tVar u =>
        simp only [unifyStep]
        by_cases hvu : v = u
        · subst hvu
          simp only [↓reduceIte]
          have hsz : sizeEqs rest ≤ sFuel := by simp only [sizeEqs, monoSize] at hsize; omega
          refine unifySpec_of_sub hrest_vars_sub ?_ (unifyStep_spec hcont sFuel rest hrest_card hsz)
          intro U
          simp only [IsUnifier, List.mem_cons, forall_eq_or_imp, true_and]
        · simp only [hvu, ↓reduceIte]
          have hnot : v ∉ ftvMono (.tVar u) := by simp [ftvMono, hvu]
          have hv_mem : v ∈ varsEqs ((.tVar v, .tVar u) :: rest) :=
            mem_varsEqs_iff.mpr ⟨(.tVar v, .tVar u), List.mem_cons_self, Or.inl (by simp [ftvMono])⟩
          have hu_mem : ∀ w ∈ ftvMono (.tVar u), w ∈ varsEqs ((.tVar v, .tVar u) :: rest) :=
            fun w hw => mem_varsEqs_iff.mpr ⟨(.tVar v, .tVar u), List.mem_cons_self, Or.inr hw⟩
          have hlt := Finset.card_lt_card
            (varsEqs_applyEqs_singleSubst_ssubset hnot hv_mem hu_mem
              (fun _ hp => List.mem_cons_of_mem _ hp))
          exact unifySpec_of_elim hnot rfl
            (fun U => by simp only [IsUnifier, List.mem_cons, forall_eq_or_imp, applySubst])
            (hcont _ (Nat.lt_of_lt_of_le hlt hvars))
      | tBase b =>
        simp only [unifyStep, occurs, Bool.false_eq_true, ↓reduceIte]
        have hnot : v ∉ ftvMono (.tBase b) := by simp [ftvMono]
        have hv_mem : v ∈ varsEqs ((.tVar v, .tBase b) :: rest) :=
          mem_varsEqs_iff.mpr ⟨(.tVar v, .tBase b), List.mem_cons_self, Or.inl (by simp [ftvMono])⟩
        have hlt := Finset.card_lt_card
          (varsEqs_applyEqs_singleSubst_ssubset hnot hv_mem (fun _ hw => by simp [ftvMono] at hw)
            (fun _ hp => List.mem_cons_of_mem _ hp))
        exact unifySpec_of_elim hnot rfl
          (fun U => by simp only [IsUnifier, List.mem_cons, forall_eq_or_imp, applySubst])
          (hcont _ (Nat.lt_of_lt_of_le hlt hvars))
      | tArr a b =>
        simp only [unifyStep]
        cases hocc : occurs v (.tArr a b) with
        | true =>
          simp only [↓reduceIte]
          apply unifySpec_none
          intro U hU
          have hhead := hU (.tVar v, .tArr a b) List.mem_cons_self
          exact not_unifiable_of_occurs (occurs_eq_true_iff.mp hocc) (by intro hc; cases hc) U hhead
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hnot : v ∉ ftvMono (.tArr a b) := occurs_eq_false_iff.mp hocc
          have hv_mem : v ∈ varsEqs ((.tVar v, .tArr a b) :: rest) :=
            mem_varsEqs_iff.mpr ⟨_, List.mem_cons_self, Or.inl (by simp [ftvMono])⟩
          have hτ_mem : ∀ w ∈ ftvMono (.tArr a b), w ∈ varsEqs ((.tVar v, .tArr a b) :: rest) :=
            fun w hw => mem_varsEqs_iff.mpr ⟨_, List.mem_cons_self, Or.inr hw⟩
          have hlt := Finset.card_lt_card
            (varsEqs_applyEqs_singleSubst_ssubset hnot hv_mem hτ_mem
              (fun _ hp => List.mem_cons_of_mem _ hp))
          exact unifySpec_of_elim hnot rfl
            (fun U => by simp only [IsUnifier, List.mem_cons, forall_eq_or_imp, applySubst])
            (hcont _ (Nat.lt_of_lt_of_le hlt hvars))
      | tProd a b =>
        simp only [unifyStep]
        cases hocc : occurs v (.tProd a b) with
        | true =>
          simp only [↓reduceIte]
          apply unifySpec_none
          intro U hU
          have hhead := hU (.tVar v, .tProd a b) List.mem_cons_self
          exact not_unifiable_of_occurs (occurs_eq_true_iff.mp hocc) (by intro hc; cases hc) U hhead
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hnot : v ∉ ftvMono (.tProd a b) := occurs_eq_false_iff.mp hocc
          have hv_mem : v ∈ varsEqs ((.tVar v, .tProd a b) :: rest) :=
            mem_varsEqs_iff.mpr ⟨_, List.mem_cons_self, Or.inl (by simp [ftvMono])⟩
          have hτ_mem : ∀ w ∈ ftvMono (.tProd a b), w ∈ varsEqs ((.tVar v, .tProd a b) :: rest) :=
            fun w hw => mem_varsEqs_iff.mpr ⟨_, List.mem_cons_self, Or.inr hw⟩
          have hlt := Finset.card_lt_card
            (varsEqs_applyEqs_singleSubst_ssubset hnot hv_mem hτ_mem
              (fun _ hp => List.mem_cons_of_mem _ hp))
          exact unifySpec_of_elim hnot rfl
            (fun U => by simp only [IsUnifier, List.mem_cons, forall_eq_or_imp, applySubst])
            (hcont _ (Nat.lt_of_lt_of_le hlt hvars))
    | tBase b₁ =>
      cases τ₂ with
      | tVar v =>
        simp only [unifyStep, occurs, Bool.false_eq_true, ↓reduceIte]
        have hnot : v ∉ ftvMono (.tBase b₁) := by simp [ftvMono]
        have hswap := varsEqs_swap_head (.tBase b₁) (.tVar v) rest
        have hv_mem : v ∈ varsEqs ((.tVar v, .tBase b₁) :: rest) :=
          mem_varsEqs_iff.mpr ⟨_, List.mem_cons_self, Or.inl (by simp [ftvMono])⟩
        have hlt : (varsEqs (applyEqs (singleSubst v (.tBase b₁)) rest)).card <
            (varsEqs ((.tBase b₁, .tVar v) :: rest)).card := by
          rw [hswap]
          exact Finset.card_lt_card
            (varsEqs_applyEqs_singleSubst_ssubset hnot hv_mem (fun _ hw => by simp [ftvMono] at hw)
              (fun _ hp => List.mem_cons_of_mem _ hp))
        exact unifySpec_of_elim hnot hswap
          (fun U => by
            simp only [IsUnifier, List.mem_cons, forall_eq_or_imp, applySubst]
            exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₁.symm, h₂⟩, fun ⟨h₁, h₂⟩ => ⟨h₁.symm, h₂⟩⟩)
          (hcont _ (Nat.lt_of_lt_of_le hlt hvars))
      | tBase b₂ =>
        simp only [unifyStep]
        by_cases hb : b₁ = b₂
        · subst hb
          simp only [↓reduceIte]
          have hsz : sizeEqs rest ≤ sFuel := by simp only [sizeEqs, monoSize] at hsize; omega
          refine unifySpec_of_sub hrest_vars_sub ?_ (unifyStep_spec hcont sFuel rest hrest_card hsz)
          intro U
          simp only [IsUnifier, List.mem_cons, forall_eq_or_imp, true_and]
        · simp only [hb, ↓reduceIte]
          apply unifySpec_none
          intro U hU
          have hhead := hU (.tBase b₁, .tBase b₂) List.mem_cons_self
          simp only [applySubst, MonoType.tBase.injEq] at hhead
          exact hb hhead
      | tArr a₂ b₂ =>
        simp only [unifyStep]
        apply unifySpec_none
        intro U hU
        have hhead := hU (.tBase b₁, .tArr a₂ b₂) List.mem_cons_self
        simp only [applySubst] at hhead
        exact MonoType.noConfusion hhead
      | tProd a₂ b₂ =>
        simp only [unifyStep]
        apply unifySpec_none
        intro U hU
        have hhead := hU (.tBase b₁, .tProd a₂ b₂) List.mem_cons_self
        simp only [applySubst] at hhead
        exact MonoType.noConfusion hhead
    | tArr a₁ b₁ =>
      cases τ₂ with
      | tVar v =>
        simp only [unifyStep]
        cases hocc : occurs v (.tArr a₁ b₁) with
        | true =>
          simp only [↓reduceIte]
          apply unifySpec_none
          intro U hU
          have hhead := hU (.tArr a₁ b₁, .tVar v) List.mem_cons_self
          exact not_unifiable_of_occurs (occurs_eq_true_iff.mp hocc) (by intro hc; cases hc) U
            hhead.symm
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hnot : v ∉ ftvMono (.tArr a₁ b₁) := occurs_eq_false_iff.mp hocc
          have hswap := varsEqs_swap_head (.tArr a₁ b₁) (.tVar v) rest
          have hv_mem : v ∈ varsEqs ((.tVar v, .tArr a₁ b₁) :: rest) :=
            mem_varsEqs_iff.mpr ⟨_, List.mem_cons_self, Or.inl (by simp [ftvMono])⟩
          have hτ_mem : ∀ w ∈ ftvMono (.tArr a₁ b₁), w ∈ varsEqs ((.tVar v, .tArr a₁ b₁) :: rest) :=
            fun w hw => mem_varsEqs_iff.mpr ⟨_, List.mem_cons_self, Or.inr hw⟩
          have hlt : (varsEqs (applyEqs (singleSubst v (.tArr a₁ b₁)) rest)).card <
              (varsEqs ((.tArr a₁ b₁, .tVar v) :: rest)).card := by
            rw [hswap]
            exact Finset.card_lt_card
              (varsEqs_applyEqs_singleSubst_ssubset hnot hv_mem hτ_mem
                (fun _ hp => List.mem_cons_of_mem _ hp))
          exact unifySpec_of_elim hnot hswap
            (fun U => by
              simp only [IsUnifier, List.mem_cons, forall_eq_or_imp, applySubst]
              exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₁.symm, h₂⟩, fun ⟨h₁, h₂⟩ => ⟨h₁.symm, h₂⟩⟩)
            (hcont _ (Nat.lt_of_lt_of_le hlt hvars))
      | tBase b₂ =>
        simp only [unifyStep]
        apply unifySpec_none
        intro U hU
        have hhead := hU (.tArr a₁ b₁, .tBase b₂) List.mem_cons_self
        simp only [applySubst] at hhead
        exact MonoType.noConfusion hhead
      | tArr a₂ b₂ =>
        simp only [unifyStep]
        have hveq := varsEqs_tArr_cons a₁ b₁ a₂ b₂ rest
        have hsz : sizeEqs ((a₁, a₂) :: (b₁, b₂) :: rest) ≤ sFuel := by
          simp only [sizeEqs, monoSize] at hsize ⊢; omega
        have hcard' : (varsEqs ((a₁, a₂) :: (b₁, b₂) :: rest)).card ≤ vFuel := hveq ▸ hvars
        refine unifySpec_of_sub (by rw [hveq]) ?_
          (unifyStep_spec hcont sFuel ((a₁, a₂) :: (b₁, b₂) :: rest) hcard' hsz)
        intro U
        simp only [IsUnifier, List.mem_cons, forall_eq_or_imp, applySubst, MonoType.tArr.injEq,
          and_assoc]
      | tProd a₂ b₂ =>
        simp only [unifyStep]
        apply unifySpec_none
        intro U hU
        have hhead := hU (.tArr a₁ b₁, .tProd a₂ b₂) List.mem_cons_self
        simp only [applySubst] at hhead
        exact MonoType.noConfusion hhead
    | tProd a₁ b₁ =>
      cases τ₂ with
      | tVar v =>
        simp only [unifyStep]
        cases hocc : occurs v (.tProd a₁ b₁) with
        | true =>
          simp only [↓reduceIte]
          apply unifySpec_none
          intro U hU
          have hhead := hU (.tProd a₁ b₁, .tVar v) List.mem_cons_self
          exact not_unifiable_of_occurs (occurs_eq_true_iff.mp hocc) (by intro hc; cases hc) U
            hhead.symm
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hnot : v ∉ ftvMono (.tProd a₁ b₁) := occurs_eq_false_iff.mp hocc
          have hswap := varsEqs_swap_head (.tProd a₁ b₁) (.tVar v) rest
          have hv_mem : v ∈ varsEqs ((.tVar v, .tProd a₁ b₁) :: rest) :=
            mem_varsEqs_iff.mpr ⟨_, List.mem_cons_self, Or.inl (by simp [ftvMono])⟩
          have hτ_mem : ∀ w ∈ ftvMono (.tProd a₁ b₁),
              w ∈ varsEqs ((.tVar v, .tProd a₁ b₁) :: rest) :=
            fun w hw => mem_varsEqs_iff.mpr ⟨_, List.mem_cons_self, Or.inr hw⟩
          have hlt : (varsEqs (applyEqs (singleSubst v (.tProd a₁ b₁)) rest)).card <
              (varsEqs ((.tProd a₁ b₁, .tVar v) :: rest)).card := by
            rw [hswap]
            exact Finset.card_lt_card
              (varsEqs_applyEqs_singleSubst_ssubset hnot hv_mem hτ_mem
                (fun _ hp => List.mem_cons_of_mem _ hp))
          exact unifySpec_of_elim hnot hswap
            (fun U => by
              simp only [IsUnifier, List.mem_cons, forall_eq_or_imp, applySubst]
              exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₁.symm, h₂⟩, fun ⟨h₁, h₂⟩ => ⟨h₁.symm, h₂⟩⟩)
            (hcont _ (Nat.lt_of_lt_of_le hlt hvars))
      | tBase b₂ =>
        simp only [unifyStep]
        apply unifySpec_none
        intro U hU
        have hhead := hU (.tProd a₁ b₁, .tBase b₂) List.mem_cons_self
        simp only [applySubst] at hhead
        exact MonoType.noConfusion hhead
      | tArr a₂ b₂ =>
        simp only [unifyStep]
        apply unifySpec_none
        intro U hU
        have hhead := hU (.tProd a₁ b₁, .tArr a₂ b₂) List.mem_cons_self
        simp only [applySubst] at hhead
        exact MonoType.noConfusion hhead
      | tProd a₂ b₂ =>
        simp only [unifyStep]
        have hveq := varsEqs_tProd_cons a₁ b₁ a₂ b₂ rest
        have hsz : sizeEqs ((a₁, a₂) :: (b₁, b₂) :: rest) ≤ sFuel := by
          simp only [sizeEqs, monoSize] at hsize ⊢; omega
        have hcard' : (varsEqs ((a₁, a₂) :: (b₁, b₂) :: rest)).card ≤ vFuel := hveq ▸ hvars
        refine unifySpec_of_sub (by rw [hveq]) ?_
          (unifyStep_spec hcont sFuel ((a₁, a₂) :: (b₁, b₂) :: rest) hcard' hsz)
        intro U
        simp only [IsUnifier, List.mem_cons, forall_eq_or_imp, applySubst, MonoType.tProd.injEq,
          and_assoc]

/-- Outer inductive correctness of `unifyVars`: whenever `(varsEqs eqs).card ≤ vFuel`,
`unifyVars vFuel eqs` satisfies `UnifySpec`. -/
theorem unifyVars_spec :
    ∀ (vFuel : ℕ) (eqs : EqList), (varsEqs eqs).card ≤ vFuel →
      UnifySpec eqs (unifyVars vFuel eqs)
  | 0, eqs, hvars =>
    unifyStep_spec (vFuel := 0) (fun _ hlt => absurd hlt (Nat.not_lt_zero _))
      (sizeEqs eqs) eqs hvars (Nat.le_refl _)
  | vFuel + 1, eqs, hvars =>
    unifyStep_spec (vFuel := vFuel + 1)
      (fun eqs' hlt => unifyVars_spec vFuel eqs' (Nat.lt_succ_iff.mp hlt))
      (sizeEqs eqs) eqs hvars (Nat.le_refl _)

/-- **Robinson Unification Most General Unifier Theorem (`hmUnify_mgu`):**
For any two monotypes `τ₁, τ₂`:
1. **Soundness:** `hmUnify τ₁ τ₂ = some S → applySubst S τ₁ = applySubst S τ₂`.
2. **Idempotence:** `hmUnify τ₁ τ₂ = some S → IsIdempotentSubst S`.
3. **Most General Unifier:** if `applySubst U τ₁ = applySubst U τ₂`, then `hmUnify τ₁ τ₂ = some S`
   for some `S` with `compSubst U S = U` (hence `∃ R, compSubst R S = U`).
4. **Support Confinement:** `hmUnify τ₁ τ₂ = some S → SubstSupport (varsEqs [(τ₁, τ₂)]) S`. -/
theorem hmUnify_mgu (τ₁ τ₂ : MonoType) :
    (∀ S, hmUnify τ₁ τ₂ = some S →
      applySubst S τ₁ = applySubst S τ₂ ∧
      IsIdempotentSubst S ∧
      SubstSupport (varsEqs [(τ₁, τ₂)]) S ∧
      ∀ U, applySubst U τ₁ = applySubst U τ₂ → compSubst U S = U) ∧
    (∀ U, applySubst U τ₁ = applySubst U τ₂ → ∃ S, hmUnify τ₁ τ₂ = some S) := by
  have hcard : (varsEqs [(τ₁, τ₂)]).card ≤ (ftvMono τ₁ ++ ftvMono τ₂).length := by
    have hftv : ftvEqs [(τ₁, τ₂)] = ftvMono τ₁ ++ ftvMono τ₂ := by simp [ftvEqs]
    simpa [varsEqs, hftv] using List.toFinset_card_le (ftvMono τ₁ ++ ftvMono τ₂)
  have hspec := unifyVars_spec (ftvMono τ₁ ++ ftvMono τ₂).length [(τ₁, τ₂)] hcard
  have hiff : ∀ U, IsUnifier U [(τ₁, τ₂)] ↔ applySubst U τ₁ = applySubst U τ₂ := by
    intro U; simp [IsUnifier]
  constructor
  · intro S hS
    rcases hspec.1 S hS with ⟨hUS, hsupp, hmgu⟩
    have hunif : applySubst S τ₁ = applySubst S τ₂ := (hiff S).mp hUS
    exact ⟨hunif, hmgu S hUS, hsupp, fun U hU => hmgu U ((hiff U).mpr hU)⟩
  · intro U hU
    exact hspec.2 U ((hiff U).mpr hU)

/-! ## Section 4: Freshness Bounds and Substitution Closure -/

/-- Every free type variable in `τ` is strictly less than `n`. -/
def BoundedMono (n : ℕ) (τ : MonoType) : Prop :=
  ∀ v ∈ ftvMono τ, v < n

/-- Every free type variable in `σ` is strictly less than `n`. -/
def BoundedScheme (n : ℕ) (σ : TypeScheme) : Prop :=
  ∀ v ∈ ftvScheme σ, v < n

/-- Every free type variable in `Γ` is strictly less than `n`. -/
def BoundedEnv (n : ℕ) (Γ : TypeEnv) : Prop :=
  ∀ v ∈ ftvEnv Γ, v < n

/-- Substitution `S` is closed under fresh counter `n`: fixes all `v ≥ n` and maps `v < n` to
`n`-bounded monotypes. -/
def SubstClosed (n : ℕ) (S : TSubst) : Prop :=
  (∀ v, n ≤ v → S v = .tVar v) ∧ (∀ v, v < n → BoundedMono n (S v))

/-- Monotonicity of `BoundedMono`. -/
theorem boundedMono_mono {n m : ℕ} {τ : MonoType} (hnm : n ≤ m) (h : BoundedMono n τ) :
    BoundedMono m τ := fun v hv => Nat.lt_of_lt_of_le (h v hv) hnm

/-- Monotonicity of `BoundedEnv`. -/
theorem boundedEnv_mono {n m : ℕ} {Γ : TypeEnv} (hnm : n ≤ m) (h : BoundedEnv n Γ) :
    BoundedEnv m Γ := fun v hv => Nat.lt_of_lt_of_le (h v hv) hnm

/-- Identity substitution is `SubstClosed n` for every `n`. -/
theorem substClosed_id (n : ℕ) : SubstClosed n idSubst :=
  ⟨fun _ _ => rfl, fun v hv w hw => by simp [idSubst, ftvMono] at hw; exact hw ▸ hv⟩

/-- Monotonicity of `SubstClosed` when enlarging the fresh counter. -/
theorem substClosed_mono {n m : ℕ} {S : TSubst} (hnm : n ≤ m) (hS : SubstClosed n S) :
    SubstClosed m S := by
  refine ⟨fun v hv => hS.1 v (Nat.le_trans hnm hv), fun v hv w hw => ?_⟩
  by_cases hvn : v < n
  · exact Nat.lt_of_lt_of_le (hS.2 v hvn w hw) hnm
  · rw [hS.1 v (Nat.not_lt.mp hvn)] at hw
    simp only [ftvMono, List.mem_singleton] at hw
    exact hw ▸ hv

/-- Applying an `n`-closed substitution preserves `BoundedMono n`. -/
theorem boundedMono_applySubst {n : ℕ} {S : TSubst} {τ : MonoType}
    (hS : SubstClosed n S) (hτ : BoundedMono n τ) : BoundedMono n (applySubst S τ) := by
  intro w hw
  rcases mem_ftvMono_applySubst.mp hw with ⟨v, hv, hwu⟩
  exact hS.2 v (hτ v hv) w hwu

/-- Applying an `n`-closed substitution preserves `BoundedEnv n`. -/
theorem boundedEnv_applyEnv {n : ℕ} {S : TSubst} {Γ : TypeEnv}
    (hS : SubstClosed n S) (hΓ : BoundedEnv n Γ) : BoundedEnv n (applyEnv S Γ) := by
  intro w hw
  rcases mem_ftvEnv_applyEnv.mp hw with ⟨v, hv, hwu⟩
  exact hS.2 v (hΓ v hv) w hwu

/-- Composition of two `n`-closed substitutions is `n`-closed. -/
theorem substClosed_comp {n : ℕ} {S₂ S₁ : TSubst}
    (h₂ : SubstClosed n S₂) (h₁ : SubstClosed n S₁) : SubstClosed n (compSubst S₂ S₁) := by
  constructor
  · intro v hv
    simp only [compSubst, h₁.1 v hv, applySubst, h₂.1 v hv]
  · intro v hv
    exact boundedMono_applySubst h₂ (h₁.2 v hv)

/-- Unifying two `n`-bounded monotypes produces an `n`-closed substitution. -/
theorem substClosed_of_hmUnify {n : ℕ} {τ₁ τ₂ : MonoType} {S : TSubst}
    (h₁ : BoundedMono n τ₁) (h₂ : BoundedMono n τ₂) (hU : hmUnify τ₁ τ₂ = some S) :
    SubstClosed n S := by
  have hsupp := ((hmUnify_mgu τ₁ τ₂).1 S hU).2.2.1
  have hall : ∀ v ∈ varsEqs [(τ₁, τ₂)], v < n := by
    intro v hv
    rw [mem_varsEqs_iff] at hv
    rcases hv with ⟨p, hp, hvp⟩
    simp only [List.mem_singleton] at hp
    subst hp
    rcases hvp with h | h
    · exact h₁ v h
    · exact h₂ v h
  constructor
  · intro v hv
    exact hsupp.1 v (fun hmem => Nat.not_lt.mpr hv (hall v hmem))
  · intro v hv w hw
    by_cases hmem : v ∈ varsEqs [(τ₁, τ₂)]
    · exact hall w (hsupp.2 v hmem w hw)
    · rw [hsupp.1 v hmem] at hw
      simp only [ftvMono, List.mem_singleton] at hw
      exact hw ▸ hv

/-- Instantiating a well-formed `n`-bounded scheme body with fresh variables `n, n+1, ..., n+k-1`
produces an `(n + k)`-bounded monotype. -/
theorem boundedMono_instBody_fresh {n k : ℕ} :
    ∀ {b : SchemeBody}, WFBound k b → (∀ v ∈ ftvBody b, v < n) →
      BoundedMono (n + k) (instBody (fun i => .tVar (n + i)) b)
  | .fVar v, _, hbd => fun w hw => by
    simp only [instBody, ftvMono, List.mem_singleton] at hw
    subst hw
    exact Nat.lt_of_lt_of_le (hbd w (by simp [ftvBody])) (Nat.le_add_right n k)
  | .bVar i, hwf, _ => fun w hw => by
    simp only [instBody, ftvMono, List.mem_singleton] at hw
    subst hw
    exact Nat.add_lt_add_left hwf n
  | .tBase _, _, _ => fun _ hw => by simp [instBody, ftvMono] at hw
  | .tArr a b, ⟨ha, hb⟩, hbd => fun w hw => by
    simp only [instBody, ftvMono, List.mem_append] at hw
    rcases hw with h | h
    · exact boundedMono_instBody_fresh ha (fun v hv => hbd v (by simp [ftvBody, hv])) w h
    · exact boundedMono_instBody_fresh hb (fun v hv => hbd v (by simp [ftvBody, hv])) w h
  | .tProd a b, ⟨ha, hb⟩, hbd => fun w hw => by
    simp only [instBody, ftvMono, List.mem_append] at hw
    rcases hw with h | h
    · exact boundedMono_instBody_fresh ha (fun v hv => hbd v (by simp [ftvBody, hv])) w h
    · exact boundedMono_instBody_fresh hb (fun v hv => hbd v (by simp [ftvBody, hv])) w h

/-! ## Section 5: Milner's Algorithm `W` (`algoW`) — Soundness, Completeness & Principality -/

/-- Computable Milner Algorithm `W` (Milner 1978, Damas–Milner 1982): given a fresh-variable
counter `n`, typing environment `Γ`, and expression `e`, infers a substitution `S`, principal
monotype `τ`, and updated counter `n'`, or returns `none` if `e` is untypable. -/
def algoW (n : ℕ) (Γ : TypeEnv) : Expr → Option (TSubst × MonoType × ℕ)
  | .var x =>
    match lookupEnv Γ x with
    | none => none
    | some σ => some (idSubst, instBody (fun i => .tVar (n + i)) σ.body, n + σ.arity)
  | .litBool _ => some (idSubst, .tBase .bool, n)
  | .litInt _ => some (idSubst, .tBase .int, n)
  | .lam x body =>
    match algoW (n + 1) ((x, monoToScheme (.tVar n)) :: Γ) body with
    | none => none
    | some (S₁, τ₁, n₁) => some (S₁, .tArr (S₁ n) τ₁, n₁)
  | .app e₁ e₂ =>
    match algoW n Γ e₁ with
    | none => none
    | some (S₁, τ₁, n₁) =>
      match algoW n₁ (applyEnv S₁ Γ) e₂ with
      | none => none
      | some (S₂, τ₂, n₂) =>
        match hmUnify (applySubst S₂ τ₁) (.tArr τ₂ (.tVar n₂)) with
        | none => none
        | some S₃ => some (compSubst S₃ (compSubst S₂ S₁), S₃ n₂, n₂ + 1)
  | .letIn x e₁ e₂ =>
    match algoW n Γ e₁ with
    | none => none
    | some (S₁, τ₁, n₁) =>
      let Γ₁ := applyEnv S₁ Γ
      let σ₁ := gen Γ₁ τ₁
      match algoW n₁ ((x, σ₁) :: Γ₁) e₂ with
      | none => none
      | some (S₂, τ₂, n₂) => some (compSubst S₂ S₁, τ₂, n₂)
  | .pair e₁ e₂ =>
    match algoW n Γ e₁ with
    | none => none
    | some (S₁, τ₁, n₁) =>
      match algoW n₁ (applyEnv S₁ Γ) e₂ with
      | none => none
      | some (S₂, τ₂, n₂) => some (compSubst S₂ S₁, .tProd (applySubst S₂ τ₁) τ₂, n₂)
  | .fst e =>
    match algoW n Γ e with
    | none => none
    | some (S₁, τ₁, n₁) =>
      match hmUnify τ₁ (.tProd (.tVar n₁) (.tVar (n₁ + 1))) with
      | none => none
      | some S₂ => some (compSubst S₂ S₁, S₂ n₁, n₁ + 2)
  | .snd e =>
    match algoW n Γ e with
    | none => none
    | some (S₁, τ₁, n₁) =>
      match hmUnify τ₁ (.tProd (.tVar n₁) (.tVar (n₁ + 1))) with
      | none => none
      | some S₂ => some (compSubst S₂ S₁, S₂ (n₁ + 1), n₁ + 2)

/-- Helper: every scheme looked up in a well-formed environment is well-formed. -/
theorem wfScheme_of_lookup {Γ : TypeEnv} {x : VarName} {σ : TypeScheme}
    (hWF : WFEnv Γ) (hlook : lookupEnv Γ x = some σ) : WFScheme σ := by
  induction Γ with
  | nil => simp [lookupEnv] at hlook
  | cons p rest ih =>
    rcases p with ⟨y, σ'⟩
    simp only [lookupEnv] at hlook
    by_cases hyx : (y == x) = true
    · rw [hyx] at hlook
      simp only [↓reduceIte, Option.some.injEq] at hlook
      subst hlook
      exact hWF (y, σ') List.mem_cons_self
    · simp only [Bool.not_eq_true] at hyx
      rw [hyx] at hlook
      simp only [Bool.false_eq_true, ↓reduceIte] at hlook
      exact ih (fun q hq => hWF q (List.mem_cons_of_mem _ hq)) hlook

/-- Fresh-variable threading invariant of Algorithm `W`: under a well-formed `n`-bounded
environment `Γ`, every successful run `algoW n Γ e = some (S, τ, n')` yields `n ≤ n'`,
`BoundedMono n' τ`, and `SubstClosed n' S`. -/
theorem algoW_fresh {e : Expr} :
    ∀ {n n' : ℕ} {Γ : TypeEnv} {S : TSubst} {τ : MonoType},
      WFEnv Γ → BoundedEnv n Γ → algoW n Γ e = some (S, τ, n') →
      n ≤ n' ∧ BoundedMono n' τ ∧ SubstClosed n' S := by
  induction e with
  | var x =>
    intro n n' Γ S τ hWF hBd hW
    simp only [algoW] at hW
    cases hlook : lookupEnv Γ x with
    | none => rw [hlook] at hW; cases hW
    | some σ =>
      rw [hlook] at hW
      simp only [Option.some.injEq, Prod.mk.injEq] at hW
      rcases hW with ⟨rfl, rfl, rfl⟩
      have hwfσ := wfScheme_of_lookup hWF hlook
      have hbdσ : ∀ v ∈ ftvBody σ.body, v < n := fun v hv =>
        hBd v (ftvScheme_subset_ftvEnv_of_lookup hlook hv)
      exact ⟨Nat.le_add_right n σ.arity, boundedMono_instBody_fresh hwfσ hbdσ,
        substClosed_id (n + σ.arity)⟩
  | litBool b =>
    intro n n' Γ S τ _ _ hW
    simp only [algoW, Option.some.injEq, Prod.mk.injEq] at hW
    rcases hW with ⟨rfl, rfl, rfl⟩
    exact ⟨Nat.le_refl n, fun _ hv => by simp [ftvMono] at hv, substClosed_id n⟩
  | litInt z =>
    intro n n' Γ S τ _ _ hW
    simp only [algoW, Option.some.injEq, Prod.mk.injEq] at hW
    rcases hW with ⟨rfl, rfl, rfl⟩
    exact ⟨Nat.le_refl n, fun _ hv => by simp [ftvMono] at hv, substClosed_id n⟩
  | lam x body ih =>
    intro n n' Γ S τ hWF hBd hW
    simp only [algoW] at hW
    cases h1 : algoW (n + 1) ((x, monoToScheme (.tVar n)) :: Γ) body with
    | none => rw [h1] at hW; cases hW
    | some r =>
      rcases r with ⟨S₁, τ₁, n₁⟩
      rw [h1] at hW
      simp only [Option.some.injEq, Prod.mk.injEq] at hW
      rcases hW with ⟨rfl, rfl, rfl⟩
      have hWF' : WFEnv ((x, monoToScheme (.tVar n)) :: Γ) := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact wfScheme_monoToScheme _
        · exact hWF p hp'
      have hBd' : BoundedEnv (n + 1) ((x, monoToScheme (.tVar n)) :: Γ) := by
        intro v hv
        simp only [ftvEnv, List.flatMap_cons, List.mem_append, ftvScheme, monoToScheme,
          ftvBody_monoToBody, ftvMono, List.mem_singleton] at hv
        rcases hv with rfl | hv'
        · exact Nat.lt_succ_self v
        · exact Nat.lt_succ_of_lt (hBd v hv')
      rcases ih hWF' hBd' h1 with ⟨hle, hbdτ₁, hclS₁⟩
      refine ⟨Nat.le_trans (Nat.le_succ n) hle, ?_, hclS₁⟩
      intro v hv
      simp only [ftvMono, List.mem_append] at hv
      rcases hv with hv₁ | hv₂
      · exact hclS₁.2 n (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hle) v hv₁
      · exact hbdτ₁ v hv₂
  | app e₁ e₂ ih₁ ih₂ =>
    intro n n' Γ S τ hWF hBd hW
    simp only [algoW] at hW
    cases h1 : algoW n Γ e₁ with
    | none => simp only [h1] at hW; cases hW
    | some r₁ =>
      rcases r₁ with ⟨S₁, τ₁, n₁⟩
      simp only [h1] at hW
      cases h2 : algoW n₁ (applyEnv S₁ Γ) e₂ with
      | none => simp only [h2] at hW; cases hW
      | some r₂ =>
        rcases r₂ with ⟨S₂, τ₂, n₂⟩
        simp only [h2] at hW
        cases h3 : hmUnify (applySubst S₂ τ₁) (.tArr τ₂ (.tVar n₂)) with
        | none => simp only [h3] at hW; cases hW
        | some S₃ =>
          simp only [h3, Option.some.injEq, Prod.mk.injEq] at hW
          rcases hW with ⟨rfl, rfl, rfl⟩
          rcases ih₁ hWF hBd h1 with ⟨hle₁, hbdτ₁, hclS₁⟩
          have hWF₁ := wfEnv_applyEnv S₁ hWF
          have hBd₁ := boundedEnv_applyEnv hclS₁ (boundedEnv_mono hle₁ hBd)
          rcases ih₂ hWF₁ hBd₁ h2 with ⟨hle₂, hbdτ₂, hclS₂⟩
          have hbd_lhs : BoundedMono (n₂ + 1) (applySubst S₂ τ₁) :=
            boundedMono_mono (Nat.le_succ n₂)
              (boundedMono_applySubst hclS₂ (boundedMono_mono hle₂ hbdτ₁))
          have hbd_rhs : BoundedMono (n₂ + 1) (.tArr τ₂ (.tVar n₂)) := by
            intro v hv
            simp only [ftvMono, List.mem_append, List.mem_singleton] at hv
            rcases hv with h | rfl
            · exact Nat.lt_succ_of_lt (hbdτ₂ v h)
            · exact Nat.lt_succ_self v
          have hclS₃ := substClosed_of_hmUnify hbd_lhs hbd_rhs h3
          have hcl21 := substClosed_comp (substClosed_mono (Nat.le_succ n₂) hclS₂)
            (substClosed_mono (Nat.le_trans hle₂ (Nat.le_succ n₂)) hclS₁)
          exact ⟨Nat.le_trans hle₁ (Nat.le_trans hle₂ (Nat.le_succ n₂)),
            hclS₃.2 n₂ (Nat.lt_succ_self n₂), substClosed_comp hclS₃ hcl21⟩
  | letIn x e₁ e₂ ih₁ ih₂ =>
    intro n n' Γ S τ hWF hBd hW
    simp only [algoW] at hW
    cases h1 : algoW n Γ e₁ with
    | none => simp only [h1] at hW; cases hW
    | some r₁ =>
      rcases r₁ with ⟨S₁, τ₁, n₁⟩
      simp only [h1] at hW
      cases h2 : algoW n₁ ((x, gen (applyEnv S₁ Γ) τ₁) :: applyEnv S₁ Γ) e₂ with
      | none => simp only [h2] at hW; cases hW
      | some r₂ =>
        rcases r₂ with ⟨S₂, τ₂, n₂⟩
        simp only [h2, Option.some.injEq, Prod.mk.injEq] at hW
        rcases hW with ⟨rfl, rfl, rfl⟩
        rcases ih₁ hWF hBd h1 with ⟨hle₁, _, hclS₁⟩
        have hWF₁ := wfEnv_applyEnv S₁ hWF
        have hBd₁ := boundedEnv_applyEnv hclS₁ (boundedEnv_mono hle₁ hBd)
        have hWF' : WFEnv ((x, gen (applyEnv S₁ Γ) τ₁) :: applyEnv S₁ Γ) := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact wfScheme_gen _ _
          · exact hWF₁ p hp'
        have hBd' : BoundedEnv n₁ ((x, gen (applyEnv S₁ Γ) τ₁) :: applyEnv S₁ Γ) := by
          intro v hv
          simp only [ftvEnv, List.flatMap_cons, List.mem_append] at hv
          rcases hv with hv₁ | hv₂
          · exact hBd₁ v (ftvScheme_gen_subset _ _ hv₁)
          · exact hBd₁ v hv₂
        rcases ih₂ hWF' hBd' h2 with ⟨hle₂, hbdτ₂, hclS₂⟩
        exact ⟨Nat.le_trans hle₁ hle₂, hbdτ₂,
          substClosed_comp hclS₂ (substClosed_mono hle₂ hclS₁)⟩
  | pair e₁ e₂ ih₁ ih₂ =>
    intro n n' Γ S τ hWF hBd hW
    simp only [algoW] at hW
    cases h1 : algoW n Γ e₁ with
    | none => simp only [h1] at hW; cases hW
    | some r₁ =>
      rcases r₁ with ⟨S₁, τ₁, n₁⟩
      simp only [h1] at hW
      cases h2 : algoW n₁ (applyEnv S₁ Γ) e₂ with
      | none => simp only [h2] at hW; cases hW
      | some r₂ =>
        rcases r₂ with ⟨S₂, τ₂, n₂⟩
        simp only [h2, Option.some.injEq, Prod.mk.injEq] at hW
        rcases hW with ⟨rfl, rfl, rfl⟩
        rcases ih₁ hWF hBd h1 with ⟨hle₁, hbdτ₁, hclS₁⟩
        have hWF₁ := wfEnv_applyEnv S₁ hWF
        have hBd₁ := boundedEnv_applyEnv hclS₁ (boundedEnv_mono hle₁ hBd)
        rcases ih₂ hWF₁ hBd₁ h2 with ⟨hle₂, hbdτ₂, hclS₂⟩
        refine ⟨Nat.le_trans hle₁ hle₂, ?_,
          substClosed_comp hclS₂ (substClosed_mono hle₂ hclS₁)⟩
        intro v hv
        simp only [ftvMono, List.mem_append] at hv
        rcases hv with hv₁ | hv₂
        · exact boundedMono_applySubst hclS₂ (boundedMono_mono hle₂ hbdτ₁) v hv₁
        · exact hbdτ₂ v hv₂
  | fst e ih =>
    intro n n' Γ S τ hWF hBd hW
    simp only [algoW] at hW
    cases h1 : algoW n Γ e with
    | none => simp only [h1] at hW; cases hW
    | some r₁ =>
      rcases r₁ with ⟨S₁, τ₁, n₁⟩
      simp only [h1] at hW
      cases h2 : hmUnify τ₁ (.tProd (.tVar n₁) (.tVar (n₁ + 1))) with
      | none => simp only [h2] at hW; cases hW
      | some S₂ =>
        simp only [h2, Option.some.injEq, Prod.mk.injEq] at hW
        rcases hW with ⟨rfl, rfl, rfl⟩
        rcases ih hWF hBd h1 with ⟨hle₁, hbdτ₁, hclS₁⟩
        have hbd_lhs : BoundedMono (n₁ + 2) τ₁ := boundedMono_mono (by omega) hbdτ₁
        have hbd_rhs : BoundedMono (n₁ + 2) (.tProd (.tVar n₁) (.tVar (n₁ + 1))) := by
          intro v hv
          simp only [ftvMono, List.mem_append, List.mem_singleton] at hv
          rcases hv with rfl | rfl <;> omega
        have hclS₂ := substClosed_of_hmUnify hbd_lhs hbd_rhs h2
        exact ⟨by omega, hclS₂.2 n₁ (by omega),
          substClosed_comp hclS₂ (substClosed_mono (by omega) hclS₁)⟩
  | snd e ih =>
    intro n n' Γ S τ hWF hBd hW
    simp only [algoW] at hW
    cases h1 : algoW n Γ e with
    | none => simp only [h1] at hW; cases hW
    | some r₁ =>
      rcases r₁ with ⟨S₁, τ₁, n₁⟩
      simp only [h1] at hW
      cases h2 : hmUnify τ₁ (.tProd (.tVar n₁) (.tVar (n₁ + 1))) with
      | none => simp only [h2] at hW; cases hW
      | some S₂ =>
        simp only [h2, Option.some.injEq, Prod.mk.injEq] at hW
        rcases hW with ⟨rfl, rfl, rfl⟩
        rcases ih hWF hBd h1 with ⟨hle₁, hbdτ₁, hclS₁⟩
        have hbd_lhs : BoundedMono (n₁ + 2) τ₁ := boundedMono_mono (by omega) hbdτ₁
        have hbd_rhs : BoundedMono (n₁ + 2) (.tProd (.tVar n₁) (.tVar (n₁ + 1))) := by
          intro v hv
          simp only [ftvMono, List.mem_append, List.mem_singleton] at hv
          rcases hv with rfl | rfl <;> omega
        have hclS₂ := substClosed_of_hmUnify hbd_lhs hbd_rhs h2
        exact ⟨by omega, hclS₂.2 (n₁ + 1) (by omega),
          substClosed_comp hclS₂ (substClosed_mono (by omega) hclS₁)⟩

/-- **Soundness of Milner's Algorithm `W` (`milner78_algoW_sound`):**
whenever `algoW n Γ e = some (S, τ, n')`, the declarative Hindley–Milner judgment
`applyEnv S Γ ⊢ e : τ` holds unconditionally. -/
theorem milner78_algoW_sound {e : Expr} :
    ∀ {n n' : ℕ} {Γ : TypeEnv} {S : TSubst} {τ : MonoType},
      algoW n Γ e = some (S, τ, n') → HMHasType (applyEnv S Γ) e τ := by
  induction e with
  | var x =>
    intro n n' Γ S τ hW
    simp only [algoW] at hW
    cases hlook : lookupEnv Γ x with
    | none => rw [hlook] at hW; cases hW
    | some σ =>
      rw [hlook] at hW
      simp only [Option.some.injEq, Prod.mk.injEq] at hW
      rcases hW with ⟨rfl, rfl, rfl⟩
      rw [applyEnv_id]
      exact HMHasType.var hlook ⟨fun i => .tVar (n + i), rfl⟩
  | litBool b =>
    intro n n' Γ S τ hW
    simp only [algoW, Option.some.injEq, Prod.mk.injEq] at hW
    rcases hW with ⟨rfl, rfl, rfl⟩
    exact HMHasType.litBool b
  | litInt z =>
    intro n n' Γ S τ hW
    simp only [algoW, Option.some.injEq, Prod.mk.injEq] at hW
    rcases hW with ⟨rfl, rfl, rfl⟩
    exact HMHasType.litInt z
  | lam x body ih =>
    intro n n' Γ S τ hW
    simp only [algoW] at hW
    cases h1 : algoW (n + 1) ((x, monoToScheme (.tVar n)) :: Γ) body with
    | none => rw [h1] at hW; cases hW
    | some r =>
      rcases r with ⟨S₁, τ₁, n₁⟩
      rw [h1] at hW
      simp only [Option.some.injEq, Prod.mk.injEq] at hW
      rcases hW with ⟨rfl, rfl, rfl⟩
      have hbody := ih h1
      simp only [applyEnv, List.map_cons, applyScheme_monoToScheme, applySubst] at hbody
      exact HMHasType.lam hbody
  | app e₁ e₂ ih₁ ih₂ =>
    intro n n' Γ S τ hW
    simp only [algoW] at hW
    cases h1 : algoW n Γ e₁ with
    | none => simp only [h1] at hW; cases hW
    | some r₁ =>
      rcases r₁ with ⟨S₁, τ₁, n₁⟩
      simp only [h1] at hW
      cases h2 : algoW n₁ (applyEnv S₁ Γ) e₂ with
      | none => simp only [h2] at hW; cases hW
      | some r₂ =>
        rcases r₂ with ⟨S₂, τ₂, n₂⟩
        simp only [h2] at hW
        cases h3 : hmUnify (applySubst S₂ τ₁) (.tArr τ₂ (.tVar n₂)) with
        | none => simp only [h3] at hW; cases hW
        | some S₃ =>
          simp only [h3, Option.some.injEq, Prod.mk.injEq] at hW
          rcases hW with ⟨rfl, rfl, rfl⟩
          have ht₁ := hmHasType_subst (compSubst S₃ S₂) (ih₁ h1)
          have ht₂ := hmHasType_subst S₃ (ih₂ h2)
          rw [← applyEnv_comp, ← compSubst_assoc] at ht₁
          rw [← applyEnv_comp, ← applyEnv_comp, ← compSubst_assoc] at ht₂
          have hunif := ((hmUnify_mgu _ _).1 S₃ h3).1
          rw [applySubst_comp, hunif] at ht₁
          simp only [applySubst] at ht₁
          exact HMHasType.app ht₁ ht₂
  | letIn x e₁ e₂ ih₁ ih₂ =>
    intro n n' Γ S τ hW
    simp only [algoW] at hW
    cases h1 : algoW n Γ e₁ with
    | none => simp only [h1] at hW; cases hW
    | some r₁ =>
      rcases r₁ with ⟨S₁, τ₁, n₁⟩
      simp only [h1] at hW
      cases h2 : algoW n₁ ((x, gen (applyEnv S₁ Γ) τ₁) :: applyEnv S₁ Γ) e₂ with
      | none => simp only [h2] at hW; cases hW
      | some r₂ =>
        rcases r₂ with ⟨S₂, τ₂, n₂⟩
        simp only [h2, Option.some.injEq, Prod.mk.injEq] at hW
        rcases hW with ⟨rfl, rfl, rfl⟩
        have ht₁ := ih₁ h1
        have ht₂ := ih₂ h2
        simp only [applyEnv, List.map_cons] at ht₂
        rcases gen_subst_fresh_moreGeneral S₂ (applyEnv S₁ Γ) τ₁ with ⟨S₂', hagree, hmore⟩
        have ht₁' := hmHasType_subst S₂' ht₁
        rw [applyEnv_eq_of_eq_on_ftv hagree] at ht₁'
        rw [applyEnv_comp]
        apply HMHasType.letIn ht₁'
        refine hmHasType_env_more_general ht₂
          (envMoreGeneral_cons ⟨fun _ _ hl => ⟨_, hl, schemeMoreGeneral_refl _⟩, fun _ hv => hv⟩
            hmore ?_)
        intro v hv
        exact Or.inr (ftvScheme_gen_subset (applyEnv S₂ (applyEnv S₁ Γ)) _ hv)
  | pair e₁ e₂ ih₁ ih₂ =>
    intro n n' Γ S τ hW
    simp only [algoW] at hW
    cases h1 : algoW n Γ e₁ with
    | none => simp only [h1] at hW; cases hW
    | some r₁ =>
      rcases r₁ with ⟨S₁, τ₁, n₁⟩
      simp only [h1] at hW
      cases h2 : algoW n₁ (applyEnv S₁ Γ) e₂ with
      | none => simp only [h2] at hW; cases hW
      | some r₂ =>
        rcases r₂ with ⟨S₂, τ₂, n₂⟩
        simp only [h2, Option.some.injEq, Prod.mk.injEq] at hW
        rcases hW with ⟨rfl, rfl, rfl⟩
        have ht₁ := hmHasType_subst S₂ (ih₁ h1)
        have ht₂ := ih₂ h2
        rw [← applyEnv_comp] at ht₁ ht₂
        exact HMHasType.pair ht₁ ht₂
  | fst e ih =>
    intro n n' Γ S τ hW
    simp only [algoW] at hW
    cases h1 : algoW n Γ e with
    | none => simp only [h1] at hW; cases hW
    | some r₁ =>
      rcases r₁ with ⟨S₁, τ₁, n₁⟩
      simp only [h1] at hW
      cases h2 : hmUnify τ₁ (.tProd (.tVar n₁) (.tVar (n₁ + 1))) with
      | none => simp only [h2] at hW; cases hW
      | some S₂ =>
        simp only [h2, Option.some.injEq, Prod.mk.injEq] at hW
        rcases hW with ⟨rfl, rfl, rfl⟩
        have ht := hmHasType_subst S₂ (ih h1)
        rw [← applyEnv_comp] at ht
        have hunif := ((hmUnify_mgu _ _).1 S₂ h2).1
        rw [hunif] at ht
        simp only [applySubst] at ht
        exact HMHasType.fst ht
  | snd e ih =>
    intro n n' Γ S τ hW
    simp only [algoW] at hW
    cases h1 : algoW n Γ e with
    | none => simp only [h1] at hW; cases hW
    | some r₁ =>
      rcases r₁ with ⟨S₁, τ₁, n₁⟩
      simp only [h1] at hW
      cases h2 : hmUnify τ₁ (.tProd (.tVar n₁) (.tVar (n₁ + 1))) with
      | none => simp only [h2] at hW; cases hW
      | some S₂ =>
        simp only [h2, Option.some.injEq, Prod.mk.injEq] at hW
        rcases hW with ⟨rfl, rfl, rfl⟩
        have ht := hmHasType_subst S₂ (ih h1)
        rw [← applyEnv_comp] at ht
        have hunif := ((hmUnify_mgu _ _).1 S₂ h2).1
        rw [hunif] at ht
        simp only [applySubst] at ht
        exact HMHasType.snd ht

/-- Helper for the `var` case of completeness: instantiating `b` with fresh variables `n + i`
and then applying `R` (matching `S₀` on `< n` and `ts (v - n)` on `≥ n`) matches
`instBody ts (applySchemeBody S₀ b)`. -/
private theorem applySubst_instBody_fresh_eq {n : ℕ} {S₀ : TSubst} {ts : ℕ → MonoType} :
    ∀ {b : SchemeBody}, (∀ v ∈ ftvBody b, v < n) →
      applySubst (fun v => if v < n then S₀ v else ts (v - n))
        (instBody (fun i => .tVar (n + i)) b) =
      instBody ts (applySchemeBody S₀ b)
  | .fVar v, hbd => by
    have hlt : v < n := hbd v (by simp [ftvBody])
    simp [instBody, applySubst, hlt, applySchemeBody]
  | .bVar i, _ => by
    have hnot : ¬ (n + i < n) := by omega
    simp [instBody, applySubst, hnot, applySchemeBody]
  | .tBase _, _ => rfl
  | .tArr a b, hbd => by
    simp only [instBody, applySubst, applySchemeBody]
    congr 1
    · exact applySubst_instBody_fresh_eq (fun v hv => hbd v (by simp [ftvBody, hv]))
    · exact applySubst_instBody_fresh_eq (fun v hv => hbd v (by simp [ftvBody, hv]))
  | .tProd a b, hbd => by
    simp only [instBody, applySubst, applySchemeBody]
    congr 1
    · exact applySubst_instBody_fresh_eq (fun v hv => hbd v (by simp [ftvBody, hv]))
    · exact applySubst_instBody_fresh_eq (fun v hv => hbd v (by simp [ftvBody, hv]))

/-- **Completeness & Principality of Milner's Algorithm `W` (`milner78_algoW_complete_principal`):**
If `Γ` is well-formed and `n`-bounded, and `applyEnv S₀ Γ ⊢ e : τ₀` for ANY substitution `S₀` and
monotype `τ₀`, then `algoW n Γ e` succeeds with `(S, τ, n')` and there exists a substitution `R`
satisfying `∀ v < n, applySubst R (S v) = S₀ v` and `applySubst R τ = τ₀`. -/
theorem milner78_algoW_complete_principal {e : Expr} :
    ∀ {n : ℕ} {Γ : TypeEnv} {S₀ : TSubst} {τ₀ : MonoType},
      WFEnv Γ → BoundedEnv n Γ → HMHasType (applyEnv S₀ Γ) e τ₀ →
      ∃ S τ n',
        algoW n Γ e = some (S, τ, n') ∧
        ∃ R : TSubst,
          (∀ v, v < n → applySubst R (S v) = S₀ v) ∧
          applySubst R τ = τ₀ := by
  induction e with
  | var x =>
    intro n Γ S₀ τ₀ _ hBd ht
    cases ht with
    | @var _ _ σ₀ _ hlook hinst =>
      rw [lookupEnv_applyEnv] at hlook
      cases hlookΓ : lookupEnv Γ x with
      | none => rw [hlookΓ] at hlook; cases hlook
      | some σ =>
        rw [hlookΓ] at hlook
        simp only [Option.map_some, Option.some.injEq] at hlook
        subst hlook
        rcases hinst with ⟨ts, hts⟩
        refine ⟨idSubst, instBody (fun i => .tVar (n + i)) σ.body, n + σ.arity,
          by simp [algoW, hlookΓ],
          fun v => if v < n then S₀ v else ts (v - n), ?_, ?_⟩
        · intro v hv
          simp [idSubst, applySubst, hv]
        · rw [← hts]
          exact applySubst_instBody_fresh_eq
            (fun v hv => hBd v (ftvScheme_subset_ftvEnv_of_lookup hlookΓ hv))
  | litBool b =>
    intro n Γ S₀ τ₀ _ _ ht
    cases ht
    exact ⟨idSubst, .tBase .bool, n, rfl, S₀, fun _ _ => rfl, rfl⟩
  | litInt z =>
    intro n Γ S₀ τ₀ _ _ ht
    cases ht
    exact ⟨idSubst, .tBase .int, n, rfl, S₀, fun _ _ => rfl, rfl⟩
  | lam x body ih =>
    intro n Γ S₀ τ₀ hWF hBd ht
    cases ht with
    | @lam _ _ _ α₀ β₀ hbody =>
      let S₀' : TSubst := fun v => if v = n then α₀ else S₀ v
      have hWF' : WFEnv ((x, monoToScheme (.tVar n)) :: Γ) := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact wfScheme_monoToScheme _
        · exact hWF p hp'
      have hBd' : BoundedEnv (n + 1) ((x, monoToScheme (.tVar n)) :: Γ) := by
        intro v hv
        simp only [ftvEnv, List.flatMap_cons, List.mem_append, ftvScheme, monoToScheme,
          ftvBody_monoToBody, ftvMono, List.mem_singleton] at hv
        rcases hv with rfl | hv'
        · exact Nat.lt_succ_self v
        · exact Nat.lt_succ_of_lt (hBd v hv')
      have hEnvEq : applyEnv S₀' ((x, monoToScheme (.tVar n)) :: Γ) =
          (x, monoToScheme α₀) :: applyEnv S₀ Γ := by
        simp only [applyEnv, List.map_cons, applyScheme_monoToScheme, applySubst, S₀', ↓reduceIte,
          List.cons.injEq, true_and]
        exact applyEnv_eq_of_eq_on_ftv (fun v hv => by
          have hne : v ≠ n := Nat.ne_of_lt (hBd v hv)
          simp [hne])
      rw [← hEnvEq] at hbody
      rcases ih hWF' hBd' hbody with ⟨S₁, τ₁, n₁, hW₁, R, hR_lt, hR_τ₁⟩
      refine ⟨S₁, .tArr (S₁ n) τ₁, n₁, by simp [algoW, hW₁], R, ?_, ?_⟩
      · intro v hv
        have h := hR_lt v (Nat.lt_succ_of_lt hv)
        have hne : v ≠ n := Nat.ne_of_lt hv
        simpa [S₀', hne] using h
      · simp only [applySubst, hR_τ₁]
        have hn := hR_lt n (Nat.lt_succ_self n)
        simp only [S₀', ↓reduceIte] at hn
        rw [hn]
  | app e₁ e₂ ih₁ ih₂ =>
    intro n Γ S₀ τ₀ hWF hBd ht
    cases ht with
    | @app _ _ _ τ₂₀ _ hfun harg =>
      rcases ih₁ hWF hBd hfun with ⟨S₁, τ₁, n₁, hW₁, R₁, hR₁_lt, hR₁_τ₁⟩
      rcases algoW_fresh hWF hBd hW₁ with ⟨hle₁, hbdτ₁, hclS₁⟩
      have hWF₁ := wfEnv_applyEnv S₁ hWF
      have hBd₁ := boundedEnv_applyEnv hclS₁ (boundedEnv_mono hle₁ hBd)
      have hEnv₁ : applyEnv R₁ (applyEnv S₁ Γ) = applyEnv S₀ Γ := by
        rw [← applyEnv_comp]
        exact applyEnv_eq_of_eq_on_ftv (fun v hv => hR₁_lt v (hBd v hv))
      rw [← hEnv₁] at harg
      rcases ih₂ hWF₁ hBd₁ harg with ⟨S₂, τ₂, n₂, hW₂, R₂, hR₂_lt, hR₂_τ₂⟩
      rcases algoW_fresh hWF₁ hBd₁ hW₂ with ⟨hle₂, hbdτ₂, hclS₂⟩
      let U : TSubst := fun v => if v = n₂ then τ₀ else R₂ v
      have hU_eq_R₂ : ∀ v, v < n₂ → U v = R₂ v := fun v hv => by
        simp [U, Nat.ne_of_lt hv]
      have hU_lhs : applySubst U (applySubst S₂ τ₁) = .tArr τ₂₀ τ₀ := by
        have hbdS₂τ₁ : BoundedMono n₂ (applySubst S₂ τ₁) :=
          boundedMono_applySubst hclS₂ (boundedMono_mono hle₂ hbdτ₁)
        rw [applySubst_eq_of_eq_on_ftv (S₂ := R₂) (fun v hv => hU_eq_R₂ v (hbdS₂τ₁ v hv))]
        rw [← applySubst_comp]
        rw [applySubst_eq_of_eq_on_ftv (S₁ := compSubst R₂ S₂) (S₂ := R₁)
          (fun v hv => hR₂_lt v (hbdτ₁ v hv))]
        exact hR₁_τ₁
      have hU_rhs : applySubst U (.tArr τ₂ (.tVar n₂)) = .tArr τ₂₀ τ₀ := by
        simp only [applySubst, U, ↓reduceIte]
        congr 1
        rw [applySubst_eq_of_eq_on_ftv (S₂ := R₂) (fun v hv => hU_eq_R₂ v (hbdτ₂ v hv))]
        exact hR₂_τ₂
      have hU_unif : applySubst U (applySubst S₂ τ₁) = applySubst U (.tArr τ₂ (.tVar n₂)) := by
        rw [hU_lhs, hU_rhs]
      rcases (hmUnify_mgu _ _).2 U hU_unif with ⟨S₃, hS₃⟩
      have hcomp₃ : compSubst U S₃ = U := ((hmUnify_mgu _ _).1 S₃ hS₃).2.2.2 U hU_unif
      refine ⟨compSubst S₃ (compSubst S₂ S₁), S₃ n₂, n₂ + 1,
        by simp [algoW, hW₁, hW₂, hS₃], U, ?_, ?_⟩
      · intro v hv
        have hvn₁ : v < n₁ := Nat.lt_of_lt_of_le hv hle₁
        have hbdS₁v : BoundedMono n₁ (S₁ v) := hclS₁.2 v hvn₁
        have hbdS₂S₁v : BoundedMono n₂ (applySubst S₂ (S₁ v)) :=
          boundedMono_applySubst hclS₂ (boundedMono_mono hle₂ hbdS₁v)
        calc
          applySubst U (compSubst S₃ (compSubst S₂ S₁) v)
              = applySubst (compSubst U S₃) (applySubst S₂ (S₁ v)) := by
                simp [compSubst, applySubst_comp]
          _ = applySubst U (applySubst S₂ (S₁ v)) := by rw [hcomp₃]
          _ = applySubst R₂ (applySubst S₂ (S₁ v)) :=
                applySubst_eq_of_eq_on_ftv (fun w hw => hU_eq_R₂ w (hbdS₂S₁v w hw))
          _ = applySubst (compSubst R₂ S₂) (S₁ v) := (applySubst_comp R₂ S₂ (S₁ v)).symm
          _ = applySubst R₁ (S₁ v) :=
                applySubst_eq_of_eq_on_ftv (fun w hw => hR₂_lt w (hbdS₁v w hw))
          _ = S₀ v := hR₁_lt v hv
      · change compSubst U S₃ n₂ = τ₀
        rw [hcomp₃]
        simp [U]
  | letIn x e₁ e₂ ih₁ ih₂ =>
    intro n Γ S₀ τ₀ hWF hBd ht
    cases ht with
    | @letIn _ _ _ _ τ₁₀ _ h₁ h₂ =>
      rcases ih₁ hWF hBd h₁ with ⟨S₁, τ₁, n₁, hW₁, R₁, hR₁_lt, hR₁_τ₁⟩
      rcases algoW_fresh hWF hBd hW₁ with ⟨hle₁, _, hclS₁⟩
      have hWF₁ := wfEnv_applyEnv S₁ hWF
      have hBd₁ := boundedEnv_applyEnv hclS₁ (boundedEnv_mono hle₁ hBd)
      have hEnv₁ : applyEnv R₁ (applyEnv S₁ Γ) = applyEnv S₀ Γ := by
        rw [← applyEnv_comp]
        exact applyEnv_eq_of_eq_on_ftv (fun v hv => hR₁_lt v (hBd v hv))
      have hmore := applyScheme_gen_moreGeneral R₁ (applyEnv S₁ Γ) τ₁
      rw [hEnv₁, hR₁_τ₁] at hmore
      have h₂' : HMHasType (applyEnv R₁ ((x, gen (applyEnv S₁ Γ) τ₁) :: applyEnv S₁ Γ)) e₂ τ₀ := by
        change HMHasType
          ((x, applyScheme R₁ (gen (applyEnv S₁ Γ) τ₁)) :: applyEnv R₁ (applyEnv S₁ Γ)) e₂ τ₀
        rw [hEnv₁]
        refine hmHasType_env_more_general h₂
          (envMoreGeneral_cons ⟨fun _ _ hl => ⟨_, hl, schemeMoreGeneral_refl _⟩, fun _ hv => hv⟩
            hmore ?_)
        intro w hw
        simp only [ftvScheme, applyScheme, mem_ftvBody_applySchemeBody] at hw
        rcases hw with ⟨u, hu, hwu⟩
        have hu_env : u ∈ ftvEnv (applyEnv S₁ Γ) := ftvScheme_gen_subset (applyEnv S₁ Γ) τ₁ hu
        have hw_env : w ∈ ftvEnv (applyEnv R₁ (applyEnv S₁ Γ)) :=
          mem_ftvEnv_applyEnv.mpr ⟨u, hu_env, hwu⟩
        rw [hEnv₁] at hw_env
        exact Or.inr hw_env
      have hWF' : WFEnv ((x, gen (applyEnv S₁ Γ) τ₁) :: applyEnv S₁ Γ) := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact wfScheme_gen _ _
        · exact hWF₁ p hp'
      have hBd' : BoundedEnv n₁ ((x, gen (applyEnv S₁ Γ) τ₁) :: applyEnv S₁ Γ) := by
        intro v hv
        simp only [ftvEnv, List.flatMap_cons, List.mem_append] at hv
        rcases hv with hv₁ | hv₂
        · exact hBd₁ v (ftvScheme_gen_subset _ _ hv₁)
        · exact hBd₁ v hv₂
      rcases ih₂ hWF' hBd' h₂' with ⟨S₂, τ₂, n₂, hW₂, R₂, hR₂_lt, hR₂_τ₂⟩
      refine ⟨compSubst S₂ S₁, τ₂, n₂, by simp [algoW, hW₁, hW₂], R₂, ?_, hR₂_τ₂⟩
      intro v hv
      have hbdS₁v : BoundedMono n₁ (S₁ v) := hclS₁.2 v (Nat.lt_of_lt_of_le hv hle₁)
      calc
        applySubst R₂ (compSubst S₂ S₁ v)
            = applySubst (compSubst R₂ S₂) (S₁ v) := by simp [compSubst, applySubst_comp]
        _ = applySubst R₁ (S₁ v) :=
              applySubst_eq_of_eq_on_ftv (fun w hw => hR₂_lt w (hbdS₁v w hw))
        _ = S₀ v := hR₁_lt v hv
  | pair e₁ e₂ ih₁ ih₂ =>
    intro n Γ S₀ τ₀ hWF hBd ht
    cases ht with
    | @pair _ _ _ τ₁₀ τ₂₀ h₁ h₂ =>
      rcases ih₁ hWF hBd h₁ with ⟨S₁, τ₁, n₁, hW₁, R₁, hR₁_lt, hR₁_τ₁⟩
      rcases algoW_fresh hWF hBd hW₁ with ⟨hle₁, hbdτ₁, hclS₁⟩
      have hWF₁ := wfEnv_applyEnv S₁ hWF
      have hBd₁ := boundedEnv_applyEnv hclS₁ (boundedEnv_mono hle₁ hBd)
      have hEnv₁ : applyEnv R₁ (applyEnv S₁ Γ) = applyEnv S₀ Γ := by
        rw [← applyEnv_comp]
        exact applyEnv_eq_of_eq_on_ftv (fun v hv => hR₁_lt v (hBd v hv))
      rw [← hEnv₁] at h₂
      rcases ih₂ hWF₁ hBd₁ h₂ with ⟨S₂, τ₂, n₂, hW₂, R₂, hR₂_lt, hR₂_τ₂⟩
      refine ⟨compSubst S₂ S₁, .tProd (applySubst S₂ τ₁) τ₂, n₂,
        by simp [algoW, hW₁, hW₂], R₂, ?_, ?_⟩
      · intro v hv
        have hbdS₁v : BoundedMono n₁ (S₁ v) := hclS₁.2 v (Nat.lt_of_lt_of_le hv hle₁)
        calc
          applySubst R₂ (compSubst S₂ S₁ v)
              = applySubst (compSubst R₂ S₂) (S₁ v) := by simp [compSubst, applySubst_comp]
          _ = applySubst R₁ (S₁ v) :=
                applySubst_eq_of_eq_on_ftv (fun w hw => hR₂_lt w (hbdS₁v w hw))
          _ = S₀ v := hR₁_lt v hv
      · simp only [applySubst, hR₂_τ₂, ← applySubst_comp]
        congr 1
        rw [applySubst_eq_of_eq_on_ftv (S₁ := compSubst R₂ S₂) (S₂ := R₁)
          (fun w hw => hR₂_lt w (hbdτ₁ w hw))]
        exact hR₁_τ₁
  | fst e ih =>
    intro n Γ S₀ τ₀ hWF hBd ht
    cases ht with
    | @fst _ _ _ τ₂₀ he =>
      rcases ih hWF hBd he with ⟨S₁, τ₁, n₁, hW₁, R₁, hR₁_lt, hR₁_τ₁⟩
      rcases algoW_fresh hWF hBd hW₁ with ⟨hle₁, hbdτ₁, hclS₁⟩
      let U : TSubst := fun v => if v = n₁ then τ₀ else if v = n₁ + 1 then τ₂₀ else R₁ v
      have hU_eq_R₁ : ∀ v, v < n₁ → U v = R₁ v := fun v hv => by
        simp [U, Nat.ne_of_lt hv, show v ≠ n₁ + 1 by omega]
      have hU_unif : applySubst U τ₁ = applySubst U (.tProd (.tVar n₁) (.tVar (n₁ + 1))) := by
        rw [applySubst_eq_of_eq_on_ftv (S₂ := R₁) (fun v hv => hU_eq_R₁ v (hbdτ₁ v hv)), hR₁_τ₁]
        simp [applySubst, U]
      rcases (hmUnify_mgu _ _).2 U hU_unif with ⟨S₂, hS₂⟩
      have hcomp₂ : compSubst U S₂ = U := ((hmUnify_mgu _ _).1 S₂ hS₂).2.2.2 U hU_unif
      refine ⟨compSubst S₂ S₁, S₂ n₁, n₁ + 2, by simp [algoW, hW₁, hS₂], U, ?_, ?_⟩
      · intro v hv
        have hbdS₁v : BoundedMono n₁ (S₁ v) := hclS₁.2 v (Nat.lt_of_lt_of_le hv hle₁)
        calc
          applySubst U (compSubst S₂ S₁ v)
              = applySubst (compSubst U S₂) (S₁ v) := by simp [compSubst, applySubst_comp]
          _ = applySubst U (S₁ v) := by rw [hcomp₂]
          _ = applySubst R₁ (S₁ v) :=
                applySubst_eq_of_eq_on_ftv (fun w hw => hU_eq_R₁ w (hbdS₁v w hw))
          _ = S₀ v := hR₁_lt v hv
      · change compSubst U S₂ n₁ = τ₀
        rw [hcomp₂]; simp [U]
  | snd e ih =>
    intro n Γ S₀ τ₀ hWF hBd ht
    cases ht with
    | @snd _ _ τ₁₀ _ he =>
      rcases ih hWF hBd he with ⟨S₁, τ₁, n₁, hW₁, R₁, hR₁_lt, hR₁_τ₁⟩
      rcases algoW_fresh hWF hBd hW₁ with ⟨hle₁, hbdτ₁, hclS₁⟩
      let U : TSubst := fun v => if v = n₁ then τ₁₀ else if v = n₁ + 1 then τ₀ else R₁ v
      have hU_eq_R₁ : ∀ v, v < n₁ → U v = R₁ v := fun v hv => by
        simp [U, Nat.ne_of_lt hv, show v ≠ n₁ + 1 by omega]
      have hU_unif : applySubst U τ₁ = applySubst U (.tProd (.tVar n₁) (.tVar (n₁ + 1))) := by
        rw [applySubst_eq_of_eq_on_ftv (S₂ := R₁) (fun v hv => hU_eq_R₁ v (hbdτ₁ v hv)), hR₁_τ₁]
        simp [applySubst, U]
      rcases (hmUnify_mgu _ _).2 U hU_unif with ⟨S₂, hS₂⟩
      have hcomp₂ : compSubst U S₂ = U := ((hmUnify_mgu _ _).1 S₂ hS₂).2.2.2 U hU_unif
      refine ⟨compSubst S₂ S₁, S₂ (n₁ + 1), n₁ + 2, by simp [algoW, hW₁, hS₂], U, ?_, ?_⟩
      · intro v hv
        have hbdS₁v : BoundedMono n₁ (S₁ v) := hclS₁.2 v (Nat.lt_of_lt_of_le hv hle₁)
        calc
          applySubst U (compSubst S₂ S₁ v)
              = applySubst (compSubst U S₂) (S₁ v) := by simp [compSubst, applySubst_comp]
          _ = applySubst U (S₁ v) := by rw [hcomp₂]
          _ = applySubst R₁ (S₁ v) :=
                applySubst_eq_of_eq_on_ftv (fun w hw => hU_eq_R₁ w (hbdS₁v w hw))
          _ = S₀ v := hR₁_lt v hv
      · change compSubst U S₂ (n₁ + 1) = τ₀
        rw [hcomp₂]; simp [U]

/-- Environment-level principality corollary: for any typing `applyEnv S₀ Γ ⊢ e : τ₀` under a
well-formed `n`-bounded environment `Γ`, `algoW n Γ e` returns `(S, τ, n')` together with `R`
satisfying `applyEnv R (applyEnv S Γ) = applyEnv S₀ Γ` and `applySubst R τ = τ₀`. -/
theorem milner78_algoW_principal_env {n : ℕ} {Γ : TypeEnv} {e : Expr} {S₀ : TSubst} {τ₀ : MonoType}
    (hWF : WFEnv Γ) (hBd : BoundedEnv n Γ) (ht : HMHasType (applyEnv S₀ Γ) e τ₀) :
    ∃ S τ n',
      algoW n Γ e = some (S, τ, n') ∧
      ∃ R : TSubst,
        applyEnv R (applyEnv S Γ) = applyEnv S₀ Γ ∧
        applySubst R τ = τ₀ := by
  rcases milner78_algoW_complete_principal hWF hBd ht with ⟨S, τ, n', hW, R, hR_lt, hR_τ⟩
  refine ⟨S, τ, n', hW, R, ?_, hR_τ⟩
  rw [← applyEnv_comp]
  exact applyEnv_eq_of_eq_on_ftv (fun v hv => hR_lt v (hBd v hv))

end PNP.Milner78AlgorithmWAndUnifyCore
