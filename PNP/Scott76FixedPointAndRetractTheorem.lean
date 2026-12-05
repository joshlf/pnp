/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Scott76GraphModelLambdaCore

/-!
# Scott (1976) Least Fixed Point (`Y = fix`), Data-Type Retracts, and Concrete Witnesses

This module formalizes Sections 3–5 of Dana S. Scott, *Data Types as Lattices*, *SIAM Journal
on Computing* 5(3):522–587 (September 1976), `doi:10.1137/0205037`:

1. **Kleene–Tarski Fixed-Point Theorem in `Pω`:** `fixPomega f = ⋃ n, f^[n] ∅` is the exact
   least fixed point of every Scott-continuous `f : Pω → Pω`, satisfies fixed-point induction,
   and is itself Scott-continuous on `[Pω →_cont Pω]` (and via `fixGraph` on `Pω`).
2. **Flagship Theorem 3 (Scott–Park–Wadsworth `Y = fix` Theorem in `Pω`):** Curry's paradoxical
   combinator `lamY = λf. (λx. f (x x)) (λx. f (x x))` denotes the exact least fixed-point
   operator in `Pω`:
   - `pApp (denoteList [] lamY) (graph f) = fixPomega f` for every Scott-continuous `f : Pω → Pω`,
   - `pApp (denote ρ lamY) u = fixPomega (pApp u)` for every `u : Pω`,
   - `denote ρ lamY = fixGraph` (not merely *a* fixed point, the exact *least* fixed point!).
   The proof uses Scott's finitary rank induction on finite sub-approximations `finSet k ⊆ d_u`,
   avoiding any approximation-theory axioms via the strict inequality `pair n m ∈ e_k → n < k`.
3. **Data types as retracts and closure operators (Scott 1976 §§4–5):**
   - `IsRetract a`, `retractRange a = { x | pApp a x = x }`, `IsClosure a`, and `IsFunClosure a`.
   - Function-space retract combinator `funRetract a b` (`a ↦ b`), proving preservation of
     retracts (`isRetract_funRetract`) and exact range characterization
     (`mem_retractRange_funRetract_iff`).
   - Explicit retracts for **Booleans** (`boolRetract`), **Flat Naturals** (`natRetract`),
     **Disjoint Sum (`a ⊕ b`)** (`sumRetract`), **Cartesian Product (`a × b`)** (`prodRetract`),
     and **Recursive Domain Equation `X ≅ Nat + (X → X)`** (`recNatFunDomain`) solved as the
     exact least fixed point of a Scott-continuous retract transformer (`recNatFunDomain_isRetract`
     and `recNatFunDomain_unfold`).
   - Scott's **Closure-Operator Function-Space Retract `funClosureRetract`** (`V_cl`) whose range
     characterizes continuous closure operators, plus the exact closure retract
     `retractOfClosures` and its fixed-point universal closure property.
4. **Kernel-verified concrete witnesses (`decide` / `rfl`):**
   - Computable `pair`/`unpair` and `finSetOf`/`codeOfFinset` round-trips,
   - Explicit finite `graph`/`pApp` evaluation witnesses, and
   - Concrete decidable non-extensionality witness separating `{pair 0 0}` from `graph (pApp {pair 0 0})`.

## Prior-Art Credit

The `Y = fix` theorem in `Pω` is due to Dana Scott (1976, `doi:10.1137/0205037`, Theorem 3.1),
building on David Park's `Y`-induction method and Christopher Wadsworth's approximation
characterization. Retracts as data types (`a ↦ b`, sums, products, and recursive domain equations
via `fix`) follow Scott (1976, §§4–5).
-/

namespace PNP.Scott76FixedPointAndRetractTheorem

open PNP.Scott76PomegaLatticeCore
open PNP.Scott76GraphModelLambdaCore

/-! ## Section 1: Kleene–Tarski Least Fixed Point in `Pω` -/

/-- The Kleene ascending chain `f^[n] ∅` is monotone in `n` whenever `f` is monotone. -/
theorem iterate_empty_mono {f : Pomega → Pomega} (hf : Monotone f) {m n : ℕ} (hmn : m ≤ n) :
    f^[m] ∅ ⊆ f^[n] ∅ := by
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih =>
    have hstep : ∀ j : ℕ, f^[j] ∅ ⊆ f^[j + 1] ∅ := by
      intro j
      induction j with
      | zero => exact Set.empty_subset _
      | succ j ihj =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact hf ihj
    exact ih.trans (hstep k)

/-- The Kleene ascending chain is directed. -/
theorem iterate_empty_directed {f : Pomega → Pomega} (hf : Monotone f) :
    ∀ i j : ℕ, ∃ k : ℕ, f^[i] ∅ ⊆ f^[k] ∅ ∧ f^[j] ∅ ⊆ f^[k] ∅ := fun i j =>
  ⟨max i j, iterate_empty_mono hf (le_max_left i j), iterate_empty_mono hf (le_max_right i j)⟩

/-- Kleene least fixed point `fixPomega f = ⋃ n, f^[n] ∅` in `Pω`. -/
def fixPomega (f : Pomega → Pomega) : Pomega :=
  ⋃ n : ℕ, f^[n] ∅

/-- Every Kleene iterate `f^[n] ∅` is contained in `fixPomega f`. -/
theorem iterate_empty_subset_fixPomega (f : Pomega → Pomega) (n : ℕ) :
    f^[n] ∅ ⊆ fixPomega f :=
  Set.subset_iUnion (fun k => f^[k] ∅) n

/-- **Fixed-Point Property:** for every Scott-continuous `f : Pω → Pω`,
`f (fixPomega f) = fixPomega f`. -/
theorem fixPomega_is_fixed {f : Pomega → Pomega} (hf : ScottCont f) :
    f (fixPomega f) = fixPomega f := by
  have hmono := scottCont_mono hf
  unfold fixPomega
  rw [scottCont_iSup_of_directed hf (iterate_empty_directed hmono)]
  ext m
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨n, hm⟩
    exact ⟨n + 1, by rwa [Function.iterate_succ_apply']⟩
  · rintro ⟨n, hm⟩
    cases n with
    | zero => exact hm.elim
    | succ k =>
      exact ⟨k, by rwa [Function.iterate_succ_apply'] at hm⟩

/-- **Least Pre-Fixed Point Property:** if `f` is monotone and `f x ⊆ x`, then
`fixPomega f ⊆ x`. -/
theorem fixPomega_le_of_prefix {f : Pomega → Pomega} (hf : Monotone f) {x : Pomega}
    (hx : f x ⊆ x) : fixPomega f ⊆ x := by
  apply Set.iUnion_subset
  intro n
  induction n with
  | zero => exact Set.empty_subset x
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (hf ih).trans hx

/-- **Least Fixed Point Property:** if `f` is monotone and `f x = x`, then `fixPomega f ⊆ x`. -/
theorem fixPomega_least {f : Pomega → Pomega} (hf : Monotone f) {x : Pomega}
    (hx : f x = x) : fixPomega f ⊆ x :=
  fixPomega_le_of_prefix hf hx.le

/-- Monotonicity of `fixPomega` with respect to pointwise order of monotone maps. -/
theorem fixPomega_mono {f g : Pomega → Pomega} (hf : Monotone f)
    (hfg : ∀ x, f x ⊆ g x) : fixPomega f ⊆ fixPomega g := by
  apply Set.iUnion_subset
  intro n
  have hiter : f^[n] ∅ ⊆ g^[n] ∅ := by
    induction n with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (hf ih).trans (hfg (g^[k] ∅))
  exact hiter.trans (iterate_empty_subset_fixPomega g n)

/-- Iterated application `u ↦ (pApp u)^[n] ∅` is Scott-continuous in `u` for every `n : ℕ`. -/
theorem scottCont_iter_pApp_empty (n : ℕ) :
    ScottCont (fun u : Pomega => (pApp u)^[n] ∅) := by
  induction n with
  | zero =>
    exact scottCont_const ∅
  | succ k ih =>
    have hfun : (fun u : Pomega => (pApp u)^[k + 1] ∅) =
        (fun u : Pomega => pApp u ((pApp u)^[k] ∅)) := by
      funext u
      rw [Function.iterate_succ_apply']
    rw [hfun]
    exact scottCont_comp2 scottCont2_pApp scottCont_id ih

/-- **Scott Continuity of `u ↦ fixPomega (pApp u)`:** the fixed-point operator on `Pω` is
Scott-continuous. -/
theorem scottCont_fixPomega_pApp :
    ScottCont (fun u : Pomega => fixPomega (pApp u)) :=
  scottCont_iSup (fun n => scottCont_iter_pApp_empty n)

/-- **Continuity of `fixPomega` on `[Pω →_cont Pω]`:** `fixPomega` preserves directed suprema
of Scott-continuous functions. -/
theorem fixPomega_preserves_directed {ι : Type*} [Nonempty ι] {F : ι → ContFun}
    (hdir : ∀ i j, ∃ k, F i ≤ F k ∧ F j ≤ F k) :
    fixPomega (contFunSup F).toFun = ⋃ i, fixPomega (F i).toFun := by
  have hdir_g : ∀ i j, ∃ k, graphHom (F i) ⊆ graphHom (F k) ∧ graphHom (F j) ⊆ graphHom (F k) := by
    intro i j
    rcases hdir i j with ⟨k, hik, hjk⟩
    exact ⟨k, graphHom_mono hik, graphHom_mono hjk⟩
  have hsup : graphHom (contFunSup F) = ⋃ i, graphHom (F i) := by
    ext m
    simp [graphHom, contFunSup, graph]
  have hlhs : fixPomega (contFunSup F).toFun = fixPomega (pApp (graphHom (contFunSup F))) := by
    change fixPomega (contFunSup F).toFun = fixPomega (pApp (graph (contFunSup F).toFun))
    rw [pApp_graph_fun (contFunSup F).cont]
  rw [hlhs, hsup, scottCont_iSup_of_directed scottCont_fixPomega_pApp hdir_g]
  congr 1
  funext i
  change fixPomega (pApp (graph (F i).toFun)) = fixPomega (F i).toFun
  rw [pApp_graph_fun (F i).cont]

/-- The graph of the least fixed-point operator in `Pω`: `fixGraph = graph (u ↦ fixPomega (pApp u))`. -/
def fixGraph : Pomega := graph (fun u => fixPomega (pApp u))

/-- Applying `fixGraph` to any `u : Pω` yields `fixPomega (pApp u)`. -/
theorem pApp_fixGraph (u : Pomega) : pApp fixGraph u = fixPomega (pApp u) :=
  pApp_graph scottCont_fixPomega_pApp u

/-- Applying `fixGraph` to `graph f` for Scott-continuous `f` yields `fixPomega f`. -/
theorem pApp_fixGraph_graph {f : Pomega → Pomega} (hf : ScottCont f) :
    pApp fixGraph (graph f) = fixPomega f := by
  rw [pApp_fixGraph, pApp_graph_fun hf]

/-! ## Section 2: Flagship Theorem 3 — Scott–Park–Wadsworth `Y = fix` Theorem in `Pω` -/

/-- Curry's paradoxical fixed-point combinator `Y = λf. (λx. f (x x)) (λx. f (x x))`. -/
def lamY : LamTerm :=
  let selfApp : LamTerm := .lam (.app (.var 1) (.app (.var 0) (.var 0)))
  .lam (.app selfApp selfApp)

/-- `lamY` is a closed untyped `λ`-term. -/
theorem closed_lamY : Closed 0 lamY := by
  simp [lamY, Closed]

/-- Auxiliary self-application graph `yHalf u = graph (fun x => pApp u (pApp x x))`. -/
def yHalf (u : Pomega) : Pomega :=
  graph (fun x => pApp u (pApp x x))

/-- The body `x ↦ pApp u (pApp x x)` of `yHalf u` is Scott-continuous for every `u : Pω`. -/
theorem scottCont_yHalf_body (u : Pomega) :
    ScottCont (fun x => pApp u (pApp x x)) :=
  scottCont_comp (scottCont_pApp u) (scottCont_comp2 scottCont2_pApp scottCont_id scottCont_id)

/-- Self-application of `yHalf u` satisfies the unfolding equation
`pApp (yHalf u) (yHalf u) = pApp u (pApp (yHalf u) (yHalf u))`. -/
theorem yHalf_selfApp_fixed (u : Pomega) :
    pApp (yHalf u) (yHalf u) = pApp u (pApp (yHalf u) (yHalf u)) :=
  pApp_graph (scottCont_yHalf_body u) (yHalf u)

/-- **Key Scott–Park Rank-Induction Lemma:** for every finite code `k : ℕ`, if
`finSet k ⊆ yHalf u`, then `pApp (finSet k) (finSet k) ⊆ (pApp u)^[k] ∅`.

Proof: by strong induction on `k`. Any `m ∈ pApp (finSet k) (finSet k)` is witnessed by some
`n` with `pair n m ∈ finSet k` and `finSet n ⊆ finSet k`. By the binary-bit rank bound
`lt_code_of_pair_mem_finSet`, strictly `n < k`. Since `finSet k ⊆ yHalf u`, membership
`pair n m ∈ yHalf u` unfolds to `m ∈ pApp u (pApp (finSet n) (finSet n))`. By the induction
hypothesis at `n < k`, `pApp (finSet n) (finSet n) ⊆ (pApp u)^[n] ∅ ⊆ (pApp u)^[k - 1] ∅`, so
monotonicity of `pApp u` places `m ∈ (pApp u)^[k] ∅`. -/
theorem pApp_finSet_self_subset_iterate (u : Pomega) (k : ℕ)
    (hk : finSet k ⊆ yHalf u) :
    pApp (finSet k) (finSet k) ⊆ (pApp u)^[k] ∅ := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro m hm
    rcases hm with ⟨n, hnm, hnk⟩
    have hlt : n < k := lt_code_of_pair_mem_finSet hnm
    have hpair_mem : pair n m ∈ yHalf u := hk hnm
    rw [yHalf, pair_mem_graph_iff] at hpair_mem
    have hih : pApp (finSet n) (finSet n) ⊆ (pApp u)^[n] ∅ := ih n hlt (hnk.trans hk)
    have hmono : Monotone (pApp u) := scottCont_mono (scottCont_pApp u)
    have hstep : m ∈ (pApp u)^[n + 1] ∅ := by
      rw [Function.iterate_succ_apply']
      exact hmono hih hpair_mem
    exact iterate_empty_mono hmono hlt hstep

/-- Upper bound `pApp (yHalf u) (yHalf u) ⊆ fixPomega (pApp u)` via finite-subset witnesses. -/
theorem yHalf_selfApp_subset_fixPomega (u : Pomega) :
    pApp (yHalf u) (yHalf u) ⊆ fixPomega (pApp u) := by
  intro m hm
  rcases hm with ⟨n, hnm, hnsub⟩
  classical
  let k := codeOfFinset (insert (pair n m) (finSetOf n))
  have hk_sub : finSet k ⊆ yHalf u := by
    intro a ha
    rw [finSet_codeOfFinset] at ha
    simp only [Finset.coe_insert, Set.mem_insert_iff] at ha
    rcases ha with rfl | han
    · exact hnm
    · exact hnsub han
  have hm_k : m ∈ pApp (finSet k) (finSet k) := by
    refine ⟨n, ?_, ?_⟩
    · rw [finSet_codeOfFinset]
      simp
    · intro a ha
      rw [finSet_codeOfFinset]
      simp only [Finset.coe_insert, Set.mem_insert_iff]
      exact Or.inr ha
  exact iterate_empty_subset_fixPomega (pApp u) k (pApp_finSet_self_subset_iterate u k hk_sub hm_k)

/-- Exact equality `pApp (yHalf u) (yHalf u) = fixPomega (pApp u)` for every `u : Pω`. -/
theorem yHalf_selfApp_eq_fixPomega (u : Pomega) :
    pApp (yHalf u) (yHalf u) = fixPomega (pApp u) := by
  apply Set.Subset.antisymm (yHalf_selfApp_subset_fixPomega u)
  exact fixPomega_least (scottCont_mono (scottCont_pApp u)) (yHalf_selfApp_fixed u).symm

/-- Exact evaluation of `denote ρ lamY` on any `u : Pω`: `pApp (denote ρ lamY) u = fixPomega (pApp u)`. -/
theorem pApp_denote_lamY (ρ : Env) (u : Pomega) :
    pApp (denote ρ lamY) u = fixPomega (pApp u) := by
  unfold lamY
  let selfApp : LamTerm := .lam (.app (.var 1) (.app (.var 0) (.var 0)))
  change pApp (graph (fun d => denote (consEnv d ρ) (.app selfApp selfApp))) u = fixPomega (pApp u)
  rw [pApp_graph (denote_scottCont_head (.app selfApp selfApp) ρ)]
  have hself : denote (consEnv u ρ) selfApp = yHalf u := by
    rfl
  change pApp (denote (consEnv u ρ) selfApp) (denote (consEnv u ρ) selfApp) = fixPomega (pApp u)
  rw [hself]
  exact yHalf_selfApp_eq_fixPomega u

/-- **Exact Graph Equality `denote ρ lamY = fixGraph`:** in `Pω`, Curry's `Y` combinator denotes
the exact graph of the Kleene least fixed-point operator. -/
theorem denote_lamY_eq_fixGraph (ρ : Env) : denote ρ lamY = fixGraph := by
  unfold lamY fixGraph
  let selfApp : LamTerm := .lam (.app (.var 1) (.app (.var 0) (.var 0)))
  change graph (fun d => denote (consEnv d ρ) (.app selfApp selfApp)) =
    graph (fun u => fixPomega (pApp u))
  congr 1
  funext u
  exact yHalf_selfApp_eq_fixPomega u

/-- **Flagship Theorem 3 (Scott–Park–Wadsworth `Y = fix` Theorem in `Pω`, Scott 1976 §3):**
For every Scott-continuous `f : Pω → Pω`, applying Curry's untyped `λ`-term
`Y = λf. (λx. f (x x)) (λx. f (x x))` to `graph f` produces the exact least fixed point
`fixPomega f = ⋃ n, f^[n] ∅` (not merely an arbitrary fixed point). -/
theorem scott76_Y_eq_fix {f : Pomega → Pomega} (hf : ScottCont f) :
    pApp (denoteList [] lamY) (graph f) = fixPomega f := by
  rw [denoteList, pApp_denote_lamY, pApp_graph_fun hf]

/-- Generalized environment-free form of `scott76_Y_eq_fix` for any environment `ρ`. -/
theorem scott76_Y_eq_fix_env (ρ : Env) {f : Pomega → Pomega} (hf : ScottCont f) :
    pApp (denote ρ lamY) (graph f) = fixPomega f := by
  rw [pApp_denote_lamY, pApp_graph_fun hf]

/-! ## Section 3: Data Types as Retracts and Closure Operators (Scott 1976 §§4–5) -/

/-- A retract in `Pω` is an element `a : Pω` whose induced continuous map `pApp a` is idempotent:
`pApp a (pApp a x) = pApp a x` for all `x : Pω` (Scott 1976 §4). -/
def IsRetract (a : Pomega) : Prop :=
  ∀ x : Pomega, pApp a (pApp a x) = pApp a x

/-- The range (data type) determined by a retract `a : Pω`: `{ x | pApp a x = x }`. -/
def retractRange (a : Pomega) : Set Pomega :=
  { x | pApp a x = x }

/-- Membership in `retractRange a` is exact fixed-point membership `pApp a x = x`. -/
theorem mem_retractRange_iff (a x : Pomega) : x ∈ retractRange a ↔ pApp a x = x :=
  Iff.rfl

/-- For any retract `a`, `pApp a x` always lies in `retractRange a`. -/
theorem pApp_mem_retractRange {a : Pomega} (ha : IsRetract a) (x : Pomega) :
    pApp a x ∈ retractRange a :=
  ha x

/-- The image of `pApp a` coincides with `retractRange a` whenever `IsRetract a`. -/
theorem retractRange_eq_range_pApp {a : Pomega} (ha : IsRetract a) :
    retractRange a = Set.range (pApp a) := by
  ext x
  constructor
  · intro hx
    exact ⟨x, hx⟩
  · rintro ⟨y, rfl⟩
    exact ha y

/-- Every retract range is closed under directed suprema in `Pω`. -/
theorem retractRange_closed_directed {a : Pomega} (D : Set Pomega) (hD : IsDirectedSet D)
    (hsub : ∀ x ∈ D, x ∈ retractRange a) : ⋃₀ D ∈ retractRange a := by
  rw [mem_retractRange_iff, (scottCont_iff_directed_sup (pApp a)).mp (scottCont_pApp a) D hD]
  ext m
  simp only [Set.mem_iUnion, Set.mem_sUnion, exists_prop]
  constructor
  · rintro ⟨x, hx, hm⟩
    rw [hsub x hx] at hm
    exact ⟨x, hx, hm⟩
  · rintro ⟨x, hx, hm⟩
    exact ⟨x, hx, by rwa [hsub x hx]⟩

/-- A closure operator in `Pω` is a retract `a` that is also extensive (`x ⊆ pApp a x`). -/
def IsClosure (a : Pomega) : Prop :=
  IsRetract a ∧ ∀ x : Pomega, x ⊆ pApp a x

/-- The range of a closure operator is closed under arbitrary intersections (and thus forms a
complete lattice in its own right). -/
theorem closureRange_closed_sInter {a : Pomega} (ha : IsClosure a) (S : Set Pomega)
    (hsub : ∀ x ∈ S, x ∈ retractRange a) : ⋂₀ S ∈ retractRange a := by
  rw [mem_retractRange_iff]
  apply Set.Subset.antisymm _ (ha.2 (⋂₀ S))
  intro m hm x hx
  have hle : pApp a (⋂₀ S) ⊆ pApp a x := pApp_mono_right a (Set.sInter_subset_of_mem hx)
  rw [← hsub x hx]
  exact hle hm

/-- Scott's **Function-Space Retract Combinator** `a ↦ b` (Scott 1976 §4):
`funRetract a b = graph (fun u => graph (fun x => pApp b (pApp u (pApp a x))))`. -/
def funRetract (a b : Pomega) : Pomega :=
  graph (fun u => graph (fun x => pApp b (pApp u (pApp a x))))

/-- Inner Scott continuity of `x ↦ pApp b (pApp u (pApp a x))`. -/
theorem scottCont_funRetract_inner (a b u : Pomega) :
    ScottCont (fun x => pApp b (pApp u (pApp a x))) :=
  scottCont_comp (scottCont_pApp b) (scottCont_comp (scottCont_pApp u) (scottCont_pApp a))

/-- Outer Scott continuity of `u ↦ graph (fun x => pApp b (pApp u (pApp a x)))`. -/
theorem scottCont_funRetract_outer (a b : Pomega) :
    ScottCont (fun u => graph (fun x => pApp b (pApp u (pApp a x)))) :=
  scottCont_graph_param fun x =>
    scottCont_comp (scottCont_pApp b) (scottCont_pApp_left (pApp a x))

/-- Exact evaluation formula for `funRetract a b`:
`pApp (funRetract a b) u = graph (fun x => pApp b (pApp u (pApp a x)))`. -/
theorem pApp_funRetract (a b u : Pomega) :
    pApp (funRetract a b) u = graph (fun x => pApp b (pApp u (pApp a x))) :=
  pApp_graph (scottCont_funRetract_outer a b) u

/-- Pointwise evaluation of `pApp (funRetract a b) u` on any input `x : Pω`. -/
theorem pApp_pApp_funRetract (a b u x : Pomega) :
    pApp (pApp (funRetract a b) u) x = pApp b (pApp u (pApp a x)) := by
  rw [pApp_funRetract, pApp_graph (scottCont_funRetract_inner a b u)]

/-- **Function-Space Retract Closure (Scott 1976 §4):** if `a` and `b` are retracts, then
`funRetract a b` is a retract. -/
theorem isRetract_funRetract {a b : Pomega} (ha : IsRetract a) (hb : IsRetract b) :
    IsRetract (funRetract a b) := by
  intro u
  rw [pApp_funRetract, pApp_funRetract]
  congr 1
  funext x
  rw [pApp_graph (scottCont_funRetract_inner a b u), ha x, hb _]

/-- **Exact Range Characterization of `funRetract a b` (Scott 1976 §4):**
`u ∈ retractRange (funRetract a b)` iff `u` is a graph (`u = graph (pApp u)`) that maps every
input into `retractRange b` and depends on its argument only through `pApp a`. -/
theorem mem_retractRange_funRetract_iff {a b : Pomega} (ha : IsRetract a) (hb : IsRetract b)
    (u : Pomega) :
    u ∈ retractRange (funRetract a b) ↔
      u = graph (pApp u) ∧
        (∀ y : Pomega, pApp u y ∈ retractRange b ∧ pApp u (pApp a y) = pApp u y) := by
  constructor
  · intro hu
    rw [mem_retractRange_iff, pApp_funRetract] at hu
    have hact : ∀ y, pApp u y = pApp b (pApp u (pApp a y)) := by
      intro y
      have := congrArg (fun v => pApp v y) hu
      rw [pApp_graph (scottCont_funRetract_inner a b u)] at this
      exact this.symm
    refine ⟨?_, ?_⟩
    · calc u = graph (fun x => pApp b (pApp u (pApp a x))) := hu.symm
        _ = graph (pApp u) := by
          congr 1
          funext x
          exact (hact x).symm
    · intro y
      constructor
      · rw [mem_retractRange_iff, hact y, hb _]
      · rw [hact (pApp a y), ha y, ← hact y]
  · rintro ⟨hgraph, hprop⟩
    rw [mem_retractRange_iff, pApp_funRetract]
    calc graph (fun x => pApp b (pApp u (pApp a x)))
        = graph (fun x => pApp u x) := by
          congr 1
          funext x
          rw [(hprop x).2, (hprop x).1]
      _ = u := hgraph.symm

/-- `funRetract` is Scott-continuous in its first (domain) retract argument. -/
theorem scottCont_funRetract_left (b : Pomega) :
    ScottCont (fun a => funRetract a b) := by
  apply scottCont_graph_param
  intro u
  apply scottCont_graph_param
  intro x
  exact scottCont_comp (scottCont_pApp b) (scottCont_comp (scottCont_pApp u) (scottCont_pApp_left x))

/-- `funRetract` is Scott-continuous in its second (codomain) retract argument. -/
theorem scottCont_funRetract_right (a : Pomega) :
    ScottCont (fun b => funRetract a b) := by
  apply scottCont_graph_param
  intro u
  apply scottCont_graph_param
  intro x
  exact scottCont_pApp_left (pApp u (pApp a x))

/-- `funRetract` is jointly Scott-continuous in both retract arguments. -/
theorem scottCont2_funRetract : ScottCont2 funRetract :=
  (scottCont2_iff_separate funRetract).mpr ⟨scottCont_funRetract_left, scottCont_funRetract_right⟩

/-! ### Explicit Data-Type Retracts: Booleans, Flat Naturals, Sums, Products -/

/-- **Boolean Retract (`boolRetract`):** restricts `Pω` to subsets of `{0, 1}`, modelling the
4-element flat-with-top Boolean lattice `{⊥ = ∅, false = {0}, true = {1}, ⊤_Bool = {0, 1}}`. -/
def boolRetract : Pomega :=
  graph (fun x => x ∩ ({0, 1} : Pomega))

/-- `x ↦ x ∩ {0, 1}` is Scott-continuous. -/
theorem scottCont_boolMask : ScottCont (fun x : Pomega => x ∩ ({0, 1} : Pomega)) :=
  scottCont_inter scottCont_id (scottCont_const {0, 1})

/-- Exact evaluation of `boolRetract`: `pApp boolRetract x = x ∩ {0, 1}`. -/
theorem pApp_boolRetract (x : Pomega) : pApp boolRetract x = x ∩ ({0, 1} : Pomega) :=
  pApp_graph scottCont_boolMask x

/-- `boolRetract` is a retract in `Pω`. -/
theorem isRetract_boolRetract : IsRetract boolRetract := by
  intro x
  rw [pApp_boolRetract, pApp_boolRetract, Set.inter_assoc, Set.inter_self]

/-- Exact range of `boolRetract`: subsets of `{0, 1}`. -/
theorem mem_retractRange_boolRetract_iff (x : Pomega) :
    x ∈ retractRange boolRetract ↔ x ⊆ ({0, 1} : Pomega) := by
  rw [mem_retractRange_iff, pApp_boolRetract, Set.inter_eq_left]

/-- **Flat Natural-Number Retract (`natRetract`):** collapses any set containing `≥ 2` distinct
naturals to `⊤ = Set.univ`, while fixing `∅` and every singleton `{n}` (Scott 1976 §4). -/
def natMask (x : Pomega) : Pomega :=
  { m | m ∈ x ∨ ∃ a b : ℕ, a ∈ x ∧ b ∈ x ∧ a ≠ b }

/-- `natMask` is Scott-continuous on `Pω`. -/
theorem scottCont_natMask : ScottCont natMask := by
  apply scottCont_of_mono_finWitness
  · intro x y hxy m hm
    rcases hm with hmx | ⟨a, b, ha, hb, hab⟩
    · exact Or.inl (hxy hmx)
    · exact Or.inr ⟨a, b, hxy ha, hxy hb, hab⟩
  · intro x m hm
    rcases hm with hmx | ⟨a, b, ha, hb, hab⟩
    · refine ⟨codeOfFinset {m}, ?_, ?_⟩
      · rw [finSet_singleton]
        exact Set.singleton_subset_iff.mpr hmx
      · exact Or.inl (by rw [finSet_singleton]; exact rfl)
    · refine ⟨codeOfFinset ({a, b} : Finset ℕ), ?_, ?_⟩
      · rw [finSet_codeOfFinset]
        intro k hk
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hk
        rcases hk with rfl | rfl <;> assumption
      · refine Or.inr ⟨a, b, ?_, ?_, hab⟩ <;> rw [finSet_codeOfFinset] <;> simp

/-- The flat natural-number retract `natRetract = graph natMask`. -/
def natRetract : Pomega := graph natMask

/-- Exact evaluation of `natRetract`. -/
theorem pApp_natRetract (x : Pomega) : pApp natRetract x = natMask x :=
  pApp_graph scottCont_natMask x

/-- `natRetract` is a closure operator (and hence a retract) in `Pω`. -/
theorem isClosure_natRetract : IsClosure natRetract := by
  refine ⟨?_, ?_⟩
  · intro x
    rw [pApp_natRetract, pApp_natRetract]
    ext m
    simp only [natMask, Set.mem_ofPred_eq]
    constructor
    · rintro ((hm | ⟨a, b, ha, hb, hab⟩) | ⟨a, b, ha, hb, hab⟩)
      · exact Or.inl hm
      · exact Or.inr ⟨a, b, ha, hb, hab⟩
      · rcases ha with hax | ⟨u, v, hu, hv, huv⟩
        · rcases hb with hbx | ⟨u, v, hu, hv, huv⟩
          · exact Or.inr ⟨a, b, hax, hbx, hab⟩
          · exact Or.inr ⟨u, v, hu, hv, huv⟩
        · exact Or.inr ⟨u, v, hu, hv, huv⟩
    · intro h
      exact Or.inl h
  · intro x m hm
    rw [pApp_natRetract]
    exact Or.inl hm

/-- `natRetract` is a retract in `Pω`. -/
theorem isRetract_natRetract : IsRetract natRetract := isClosure_natRetract.1

/-- Exact range of `natRetract`: the flat lattice `{∅, {0}, {1}, {2}, ..., Set.univ}`. -/
theorem mem_retractRange_natRetract_iff (x : Pomega) :
    x ∈ retractRange natRetract ↔ x = ∅ ∨ (∃ n : ℕ, x = {n}) ∨ x = Set.univ := by
  rw [mem_retractRange_iff, pApp_natRetract]
  constructor
  · intro hx
    by_cases htwo : ∃ a b : ℕ, a ∈ x ∧ b ∈ x ∧ a ≠ b
    · right; right
      ext m
      simp only [Set.mem_univ, iff_true]
      rw [← hx]
      exact Or.inr htwo
    · push Not at htwo
      by_cases hne : x.Nonempty
      · rcases hne with ⟨n, hn⟩
        right; left
        refine ⟨n, ?_⟩
        ext m
        simp only [Set.mem_singleton_iff]
        exact ⟨fun hm => htwo m n hm hn, fun h => h ▸ hn⟩
      · left
        exact Set.not_nonempty_iff_eq_empty.mp hne
  · rintro (rfl | ⟨n, rfl⟩ | rfl)
    · ext m; simp [natMask]
    · ext m
      simp only [natMask, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | ⟨a, b, rfl, rfl, hab⟩)
        · rfl
        · exact (hab rfl).elim
      · intro h; exact Or.inl h
    · ext m; simp [natMask]

/-- Left projection of an even/odd-tagged pair `x : Pω`: `{ k | 2 * k ∈ x }`. -/
def projFst (x : Pomega) : Pomega := { k | 2 * k ∈ x }

/-- Right projection of an even/odd-tagged pair `x : Pω`: `{ k | 2 * k + 1 ∈ x }`. -/
def projSnd (x : Pomega) : Pomega := { k | 2 * k + 1 ∈ x }

/-- Even/odd-tagged pairing of two elements `x, y : Pω`:
`mkPair x y = { 2 * k | k ∈ x } ∪ { 2 * k + 1 | k ∈ y }`. -/
def mkPair (x y : Pomega) : Pomega :=
  { m | (m % 2 = 0 ∧ m / 2 ∈ x) ∨ (m % 2 = 1 ∧ m / 2 ∈ y) }

/-- First projection recovers `x` from `mkPair x y`. -/
@[simp] theorem projFst_mkPair (x y : Pomega) : projFst (mkPair x y) = x := by
  ext k
  simp [projFst, mkPair]

/-- Second projection recovers `y` from `mkPair x y`. -/
@[simp] theorem projSnd_mkPair (x y : Pomega) : projSnd (mkPair x y) = y := by
  ext k
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [projSnd, mkPair, hdiv]

/-- Surjective pairing identity: `mkPair (projFst z) (projSnd z) = z`. -/
@[simp] theorem mkPair_projFst_projSnd (z : Pomega) : mkPair (projFst z) (projSnd z) = z := by
  ext m
  simp only [mkPair, projFst, projSnd, Set.mem_ofPred_eq]
  rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
  · have hm : 2 * (m / 2) = m := by omega
    simp [h0, hm]
  · have hm : 2 * (m / 2) + 1 = m := by omega
    simp [h1, hm]

/-- `projFst` is Scott-continuous. -/
theorem scottCont_projFst : ScottCont projFst := by
  apply scottCont_of_mono_finWitness
  · intro _ _ h _ hk
    exact h hk
  · intro x k hk
    refine ⟨codeOfFinset {2 * k}, ?_, ?_⟩
    · rw [finSet_singleton]
      exact Set.singleton_subset_iff.mpr hk
    · rw [projFst, Set.mem_ofPred_eq, finSet_singleton]
      exact rfl

/-- `projSnd` is Scott-continuous. -/
theorem scottCont_projSnd : ScottCont projSnd := by
  apply scottCont_of_mono_finWitness
  · intro _ _ h _ hk
    exact h hk
  · intro x k hk
    refine ⟨codeOfFinset {2 * k + 1}, ?_, ?_⟩
    · rw [finSet_singleton]
      exact Set.singleton_subset_iff.mpr hk
    · rw [projSnd, Set.mem_ofPred_eq, finSet_singleton]
      exact rfl

/-- `mkPair` is jointly Scott-continuous. -/
theorem scottCont2_mkPair : ScottCont2 mkPair := by
  rw [scottCont2_iff_separate]
  constructor
  · intro y
    apply scottCont_of_mono_finWitness
    · intro x₁ x₂ h m hm
      rcases hm with ⟨h0, hx⟩ | ⟨h1, hy⟩
      · exact Or.inl ⟨h0, h hx⟩
      · exact Or.inr ⟨h1, hy⟩
    · intro x m hm
      rcases hm with ⟨h0, hx⟩ | ⟨h1, hy⟩
      · refine ⟨codeOfFinset {m / 2}, ?_, Or.inl ⟨h0, ?_⟩⟩
        · rw [finSet_singleton]
          exact Set.singleton_subset_iff.mpr hx
        · rw [finSet_singleton]; exact rfl
      · exact ⟨0, by simp, Or.inr ⟨h1, hy⟩⟩
  · intro x
    apply scottCont_of_mono_finWitness
    · intro y₁ y₂ h m hm
      rcases hm with ⟨h0, hx⟩ | ⟨h1, hy⟩
      · exact Or.inl ⟨h0, hx⟩
      · exact Or.inr ⟨h1, h hy⟩
    · intro y m hm
      rcases hm with ⟨h0, hx⟩ | ⟨h1, hy⟩
      · exact ⟨0, by simp, Or.inl ⟨h0, hx⟩⟩
      · refine ⟨codeOfFinset {m / 2}, ?_, Or.inr ⟨h1, ?_⟩⟩
        · rw [finSet_singleton]
          exact Set.singleton_subset_iff.mpr hy
        · rw [finSet_singleton]; exact rfl

/-- **Cartesian Product Retract (`prodRetract a b` = `a × b`):** applies `a` to the even
projection and `b` to the odd projection (Scott 1976 §4). -/
def prodRetract (a b : Pomega) : Pomega :=
  graph (fun z => mkPair (pApp a (projFst z)) (pApp b (projSnd z)))

/-- Scott continuity of the body of `prodRetract a b`. -/
theorem scottCont_prodRetract_body (a b : Pomega) :
    ScottCont (fun z => mkPair (pApp a (projFst z)) (pApp b (projSnd z))) :=
  scottCont_comp2 scottCont2_mkPair
    (scottCont_comp (scottCont_pApp a) scottCont_projFst)
    (scottCont_comp (scottCont_pApp b) scottCont_projSnd)

/-- Exact evaluation of `prodRetract a b`. -/
theorem pApp_prodRetract (a b z : Pomega) :
    pApp (prodRetract a b) z = mkPair (pApp a (projFst z)) (pApp b (projSnd z)) :=
  pApp_graph (scottCont_prodRetract_body a b) z

/-- `prodRetract` preserves retracts: `IsRetract a → IsRetract b → IsRetract (prodRetract a b)`. -/
theorem isRetract_prodRetract {a b : Pomega} (ha : IsRetract a) (hb : IsRetract b) :
    IsRetract (prodRetract a b) := by
  intro z
  rw [pApp_prodRetract, pApp_prodRetract, projFst_mkPair, projSnd_mkPair, ha _, hb _]

/-- Exact range of `prodRetract a b`: elements whose projections lie in `retractRange a` and
`retractRange b`. -/
theorem mem_retractRange_prodRetract_iff (a b z : Pomega) :
    z ∈ retractRange (prodRetract a b) ↔
      projFst z ∈ retractRange a ∧ projSnd z ∈ retractRange b := by
  rw [mem_retractRange_iff, pApp_prodRetract]
  constructor
  · intro hz
    have h1 := congrArg projFst hz
    have h2 := congrArg projSnd hz
    rw [projFst_mkPair] at h1
    rw [projSnd_mkPair] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    rw [mem_retractRange_iff] at h1 h2
    rw [h1, h2, mkPair_projFst_projSnd]

/-- `prodRetract` is jointly Scott-continuous in both retract arguments. -/
theorem scottCont2_prodRetract : ScottCont2 prodRetract := by
  rw [scottCont2_iff_separate]
  constructor
  · intro b
    apply scottCont_graph_param
    intro z
    exact scottCont_comp2 scottCont2_mkPair (scottCont_pApp_left (projFst z))
      (scottCont_const (pApp b (projSnd z)))
  · intro a
    apply scottCont_graph_param
    intro z
    exact scottCont_comp2 scottCont2_mkPair (scottCont_const (pApp a (projFst z)))
      (scottCont_pApp_left (projSnd z))

/-- **Coalesced Sum Retract Body (`sumBody a b z`):** uses bit `0` as left tag, bit `1`
as right tag, and shifts payloads by `+2`; colliding tags collapse to `⊤ = Set.univ`
(Scott 1976 §4). -/
def sumBody (a b z : Pomega) : Pomega :=
  { m | (0 ∈ z ∧ 1 ∈ z) ∨
        (0 ∈ z ∧ (m = 0 ∨ ∃ k, m = k + 2 ∧ k ∈ pApp a { j | j + 2 ∈ z })) ∨
        (1 ∈ z ∧ (m = 1 ∨ ∃ k, m = k + 2 ∧ k ∈ pApp b { j | j + 2 ∈ z })) }

/-- Colliding-tag evaluation of `sumBody`: if `0 ∈ z` and `1 ∈ z`, then `sumBody a b z = Set.univ`. -/
theorem sumBody_both (a b z : Pomega) (h0 : 0 ∈ z) (h1 : 1 ∈ z) :
    sumBody a b z = Set.univ := by
  ext m
  simp [sumBody, h0, h1]

/-- Left-tagged evaluation of `sumBody`. -/
theorem sumBody_left (a b z : Pomega) (h0 : 0 ∈ z) (h1 : 1 ∉ z) :
    sumBody a b z = insert 0 ((fun k => k + 2) '' pApp a { j | j + 2 ∈ z }) := by
  ext m
  simp only [sumBody, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_image, h0, h1,
    and_false, false_and, true_and, false_or, or_false]
  constructor
  · rintro (rfl | ⟨k, rfl, hk⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨k, hk, rfl⟩
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨k, rfl, hk⟩

/-- Right-tagged evaluation of `sumBody`. -/
theorem sumBody_right (a b z : Pomega) (h0 : 0 ∉ z) (h1 : 1 ∈ z) :
    sumBody a b z = insert 1 ((fun k => k + 2) '' pApp b { j | j + 2 ∈ z }) := by
  ext m
  simp only [sumBody, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_image, h0, h1,
    false_and, true_and, false_or]
  constructor
  · rintro (rfl | ⟨k, rfl, hk⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨k, hk, rfl⟩
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨k, rfl, hk⟩

/-- Untagged evaluation of `sumBody`: if neither `0` nor `1` lies in `z`, `sumBody a b z = ∅`. -/
theorem sumBody_neither (a b z : Pomega) (h0 : 0 ∉ z) (h1 : 1 ∉ z) :
    sumBody a b z = ∅ := by
  ext m
  simp [sumBody, h0, h1]

/-- Monotonicity of `sumBody a b` in `z`. -/
theorem sumBody_mono_z (a b : Pomega) : Monotone (sumBody a b) := by
  intro x y hxy m hm
  have hpay : { j | j + 2 ∈ x } ⊆ { j | j + 2 ∈ y } := fun _ hj => hxy hj
  rcases hm with ⟨h0, h1⟩ | ⟨h0, rfl | ⟨k, rfl, hk⟩⟩ | ⟨h1, rfl | ⟨k, rfl, hk⟩⟩
  · exact Or.inl ⟨hxy h0, hxy h1⟩
  · exact Or.inr (Or.inl ⟨hxy h0, Or.inl rfl⟩)
  · exact Or.inr (Or.inl ⟨hxy h0, Or.inr ⟨k, rfl, pApp_mono_right a hpay hk⟩⟩)
  · exact Or.inr (Or.inr ⟨hxy h1, Or.inl rfl⟩)
  · exact Or.inr (Or.inr ⟨hxy h1, Or.inr ⟨k, rfl, pApp_mono_right b hpay hk⟩⟩)

/-- Scott continuity of `sumBody a b` in `z`. -/
theorem scottCont_sumBody_z (a b : Pomega) : ScottCont (sumBody a b) := by
  apply scottCont_of_mono_finWitness (sumBody_mono_z a b)
  intro x m hm
  rcases hm with ⟨h0, h1⟩ | ⟨h0, rfl | ⟨k, rfl, ⟨n, hnk, hnsub⟩⟩⟩ |
      ⟨h1, rfl | ⟨k, rfl, ⟨n, hnk, hnsub⟩⟩⟩
  · refine ⟨codeOfFinset ({0, 1} : Finset ℕ), ?_, ?_⟩
    · rw [finSet_codeOfFinset]
      intro j hj
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hj
      rcases hj with rfl | rfl <;> assumption
    · left
      rw [finSet_codeOfFinset]
      simp
  · refine ⟨codeOfFinset {0}, ?_, ?_⟩
    · rw [finSet_singleton]; exact Set.singleton_subset_iff.mpr h0
    · right; left
      exact ⟨by rw [finSet_singleton]; rfl, Or.inl rfl⟩
  · classical
    let F : Finset ℕ := insert 0 ((finSetOf n).image (fun j => j + 2))
    refine ⟨codeOfFinset F, ?_, ?_⟩
    · rw [finSet_codeOfFinset]
      intro j hj
      simp only [F, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
        Set.mem_image] at hj
      rcases hj with rfl | ⟨r, hr, rfl⟩
      · exact h0
      · exact hnsub hr
    · right; left
      refine ⟨by rw [finSet_codeOfFinset]; simp [F], Or.inr ⟨k, rfl, ⟨n, hnk, ?_⟩⟩⟩
      intro r hr
      rw [Set.mem_ofPred_eq, finSet_codeOfFinset]
      simp only [F, Finset.mem_coe, Finset.mem_insert, Finset.mem_image]
      exact Or.inr ⟨r, hr, rfl⟩
  · refine ⟨codeOfFinset {1}, ?_, ?_⟩
    · rw [finSet_singleton]; exact Set.singleton_subset_iff.mpr h1
    · right; right
      exact ⟨by rw [finSet_singleton]; rfl, Or.inl rfl⟩
  · classical
    let F : Finset ℕ := insert 1 ((finSetOf n).image (fun j => j + 2))
    refine ⟨codeOfFinset F, ?_, ?_⟩
    · rw [finSet_codeOfFinset]
      intro j hj
      simp only [F, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
        Set.mem_image] at hj
      rcases hj with rfl | ⟨r, hr, rfl⟩
      · exact h1
      · exact hnsub hr
    · right; right
      refine ⟨by rw [finSet_codeOfFinset]; simp [F], Or.inr ⟨k, rfl, ⟨n, hnk, ?_⟩⟩⟩
      intro r hr
      rw [Set.mem_ofPred_eq, finSet_codeOfFinset]
      simp only [F, Finset.mem_coe, Finset.mem_insert, Finset.mem_image]
      exact Or.inr ⟨r, hr, rfl⟩

/-- The coalesced sum retract `sumRetract a b = graph (sumBody a b)`. -/
def sumRetract (a b : Pomega) : Pomega := graph (sumBody a b)

/-- Exact evaluation of `sumRetract a b`. -/
theorem pApp_sumRetract (a b z : Pomega) : pApp (sumRetract a b) z = sumBody a b z :=
  pApp_graph (scottCont_sumBody_z a b) z

/-- `sumRetract` preserves retracts: `IsRetract a → IsRetract b → IsRetract (sumRetract a b)`. -/
theorem isRetract_sumRetract {a b : Pomega} (ha : IsRetract a) (hb : IsRetract b) :
    IsRetract (sumRetract a b) := by
  intro z
  rw [pApp_sumRetract, pApp_sumRetract]
  by_cases h0 : 0 ∈ z
  · by_cases h1 : 1 ∈ z
    · rw [sumBody_both a b z h0 h1, sumBody_both a b Set.univ (Set.mem_univ 0) (Set.mem_univ 1)]
    · rw [sumBody_left a b z h0 h1]
      set S := insert 0 ((fun k => k + 2) '' pApp a { j | j + 2 ∈ z })
      have h0' : (0 : ℕ) ∈ S := by simp [S]
      have h1' : (1 : ℕ) ∉ S := by
        simp only [S, Set.mem_insert_iff, Set.mem_image]
        rintro (h | ⟨k, _, hk⟩) <;> omega
      have hpay : { j | j + 2 ∈ S } = pApp a { j | j + 2 ∈ z } := by
        ext k
        simp only [S, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_image]
        constructor
        · rintro (h | ⟨r, hr, heq⟩)
          · omega
          · have : r = k := by omega
            rwa [← this]
        · intro hk
          exact Or.inr ⟨k, hk, rfl⟩
      rw [sumBody_left a b S h0' h1', hpay, ha _]
  · by_cases h1 : 1 ∈ z
    · rw [sumBody_right a b z h0 h1]
      set S := insert 1 ((fun k => k + 2) '' pApp b { j | j + 2 ∈ z })
      have h0' : (0 : ℕ) ∉ S := by
        simp only [S, Set.mem_insert_iff, Set.mem_image]
        rintro (h | ⟨k, _, hk⟩) <;> omega
      have h1' : (1 : ℕ) ∈ S := by simp [S]
      have hpay : { j | j + 2 ∈ S } = pApp b { j | j + 2 ∈ z } := by
        ext k
        simp only [S, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_image]
        constructor
        · rintro (h | ⟨r, hr, heq⟩)
          · omega
          · have : r = k := by omega
            rwa [← this]
        · intro hk
          exact Or.inr ⟨k, hk, rfl⟩
      rw [sumBody_right a b S h0' h1', hpay, hb _]
    · rw [sumBody_neither a b z h0 h1, sumBody_neither a b ∅ (by simp) (by simp)]

/-- `sumRetract` is Scott-continuous in its second retract argument `b`. -/
theorem scottCont_sumRetract_right (a : Pomega) : ScottCont (fun b => sumRetract a b) := by
  apply scottCont_graph_param
  intro z
  apply scottCont_of_mono_finWitness
  · intro b₁ b₂ hb m hm
    rcases hm with ⟨h0, h1⟩ | ⟨h0, hm0⟩ | ⟨h1, rfl | ⟨k, rfl, hk⟩⟩
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inr (Or.inl ⟨h0, hm0⟩)
    · exact Or.inr (Or.inr ⟨h1, Or.inl rfl⟩)
    · exact Or.inr (Or.inr ⟨h1, Or.inr ⟨k, rfl, pApp_mono_left hb _ hk⟩⟩)
  · intro b m hm
    rcases hm with ⟨h0, h1⟩ | ⟨h0, hm0⟩ | ⟨h1, rfl | ⟨k, rfl, ⟨n, hnk, hnsub⟩⟩⟩
    · exact ⟨0, by simp, Or.inl ⟨h0, h1⟩⟩
    · exact ⟨0, by simp, Or.inr (Or.inl ⟨h0, hm0⟩)⟩
    · exact ⟨0, by simp, Or.inr (Or.inr ⟨h1, Or.inl rfl⟩)⟩
    · refine ⟨codeOfFinset {pair n k}, ?_, ?_⟩
      · rw [finSet_singleton]; exact Set.singleton_subset_iff.mpr hnk
      · exact Or.inr (Or.inr ⟨h1, Or.inr ⟨k, rfl, ⟨n, by rw [finSet_singleton]; rfl, hnsub⟩⟩⟩)

/-- `sumRetract` is Scott-continuous in its first retract argument `a`. -/
theorem scottCont_sumRetract_left (b : Pomega) : ScottCont (fun a => sumRetract a b) := by
  apply scottCont_graph_param
  intro z
  apply scottCont_of_mono_finWitness
  · intro a₁ a₂ ha m hm
    rcases hm with ⟨h0, h1⟩ | ⟨h0, rfl | ⟨k, rfl, hk⟩⟩ | ⟨h1, hm1⟩
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inr (Or.inl ⟨h0, Or.inl rfl⟩)
    · exact Or.inr (Or.inl ⟨h0, Or.inr ⟨k, rfl, pApp_mono_left ha _ hk⟩⟩)
    · exact Or.inr (Or.inr ⟨h1, hm1⟩)
  · intro a m hm
    rcases hm with ⟨h0, h1⟩ | ⟨h0, rfl | ⟨k, rfl, ⟨n, hnk, hnsub⟩⟩⟩ | ⟨h1, hm1⟩
    · exact ⟨0, by simp, Or.inl ⟨h0, h1⟩⟩
    · exact ⟨0, by simp, Or.inr (Or.inl ⟨h0, Or.inl rfl⟩)⟩
    · refine ⟨codeOfFinset {pair n k}, ?_, ?_⟩
      · rw [finSet_singleton]; exact Set.singleton_subset_iff.mpr hnk
      · exact Or.inr (Or.inl ⟨h0, Or.inr ⟨k, rfl, ⟨n, by rw [finSet_singleton]; rfl, hnsub⟩⟩⟩)
    · exact ⟨0, by simp, Or.inr (Or.inr ⟨h1, hm1⟩)⟩

/-! ### Solving Recursive Domain Equations via `fixPomega` and Closure Retracts -/

/-- The bottom retract `∅` is a retract (with singleton range `{∅}`). -/
theorem isRetract_empty : IsRetract ∅ := by
  intro x
  simp

/-- Retracts are closed under directed suprema in `Pω` (Scott 1976 §4). -/
theorem isRetract_iSup_of_directed {ι : Type*} [Nonempty ι] {A : ι → Pomega}
    (hdir : ∀ i j, ∃ k, A i ⊆ A k ∧ A j ⊆ A k)
    (hret : ∀ i, IsRetract (A i)) :
    IsRetract (⋃ i, A i) := by
  intro x
  have hstep1 : pApp (⋃ i, A i) x = ⋃ i, pApp (A i) x :=
    scottCont_iSup_of_directed (scottCont_pApp_left x) hdir
  rw [hstep1]
  have hstep2 : pApp (⋃ i, A i) (⋃ i, pApp (A i) x) =
      ⋃ i, pApp (A i) (⋃ j, pApp (A j) x) :=
    scottCont_iSup_of_directed (scottCont_pApp_left _) hdir
  rw [hstep2]
  have hdir_x : ∀ i j, ∃ k, pApp (A i) x ⊆ pApp (A k) x ∧ pApp (A j) x ⊆ pApp (A k) x := by
    intro i j
    rcases hdir i j with ⟨k, hik, hjk⟩
    exact ⟨k, pApp_mono_left hik x, pApp_mono_left hjk x⟩
  ext m
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i, hm⟩
    rw [scottCont_iSup_of_directed (scottCont_pApp (A i)) hdir_x] at hm
    rcases Set.mem_iUnion.mp hm with ⟨j, hmj⟩
    rcases hdir i j with ⟨k, hik, hjk⟩
    have h1 : m ∈ pApp (A k) (pApp (A k) x) :=
      pApp_mono_left hik _ (pApp_mono_right (A i) (pApp_mono_left hjk x) hmj)
    rw [hret k x] at h1
    exact ⟨k, h1⟩
  · rintro ⟨i, hm⟩
    refine ⟨i, ?_⟩
    rw [← hret i x] at hm
    exact pApp_mono_right (A i) (Set.subset_iUnion (fun j => pApp (A j) x) i) hm

/-- Domain equation functor `F(X) = Nat + (X → X)` on retracts in `Pω` (Scott 1976 §5). -/
def natPlusFunFunctor (X : Pomega) : Pomega :=
  sumRetract natRetract (funRetract X X)

/-- `natPlusFunFunctor` is Scott-continuous on `Pω`. -/
theorem scottCont_natPlusFunFunctor : ScottCont natPlusFunFunctor := by
  unfold natPlusFunFunctor
  exact scottCont_comp (f := fun b => sumRetract natRetract b) (g := fun X => funRetract X X)
    (scottCont_sumRetract_right natRetract)
    (scottCont_comp2 scottCont2_funRetract scottCont_id scottCont_id)

/-- `natPlusFunFunctor` preserves the retract property. -/
theorem isRetract_natPlusFunFunctor {X : Pomega} (hX : IsRetract X) :
    IsRetract (natPlusFunFunctor X) :=
  isRetract_sumRetract isRetract_natRetract (isRetract_funRetract hX hX)

/-- **Recursive Domain Solution `D = fix (λX. Nat + (X → X))`:** exact least solution of
`X = Nat + (X → X)` in `Pω` (Scott 1976 §5). -/
def recNatFunDomain : Pomega := fixPomega natPlusFunFunctor

/-- **Unfolding Equation for `recNatFunDomain`:**
`recNatFunDomain = sumRetract natRetract (funRetract recNatFunDomain recNatFunDomain)`. -/
theorem recNatFunDomain_unfold :
    recNatFunDomain = sumRetract natRetract (funRetract recNatFunDomain recNatFunDomain) :=
  (fixPomega_is_fixed scottCont_natPlusFunFunctor).symm

/-- `recNatFunDomain` is itself a retract in `Pω`, obtained as the directed supremum of the
Kleene retract chain `(natPlusFunFunctor)^[n] ∅`. -/
theorem recNatFunDomain_isRetract : IsRetract recNatFunDomain := by
  have hret_iter : ∀ n : ℕ, IsRetract (natPlusFunFunctor^[n] ∅) := by
    intro n
    induction n with
    | zero => exact isRetract_empty
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact isRetract_natPlusFunFunctor ih
  exact isRetract_iSup_of_directed
    (iterate_empty_directed (scottCont_mono scottCont_natPlusFunFunctor)) hret_iter

/-- Scott's **Closure-Operator Retract** `V_cl` (Scott 1976 §5, Theorem 5.2):
maps any `a : Pω` to the least closure operator above `pApp a`, defined via
`closureOf a = graph (fun x => fixPomega (fun y => x ∪ pApp a y))`. -/
def closureOf (a : Pomega) : Pomega :=
  graph (fun x => fixPomega (fun y => x ∪ pApp a y))

/-- For fixed `a, x : Pω`, `y ↦ x ∪ pApp a y` is Scott-continuous. -/
theorem scottCont_closureStep (a x : Pomega) :
    ScottCont (fun y => x ∪ pApp a y) :=
  scottCont_union (scottCont_const x) (scottCont_pApp a)

/-- The `n`-th iterate `(fun y => x ∪ pApp a y)^[n] ∅` is jointly Scott-continuous in `(a, x)`. -/
theorem scottCont2_closureIter (n : ℕ) :
    ScottCont2 (fun a x => (fun y => x ∪ pApp a y)^[n] ∅) := by
  induction n with
  | zero =>
    rw [scottCont2_iff_separate]
    exact ⟨fun _ => scottCont_const ∅, fun _ => scottCont_const ∅⟩
  | succ k ih =>
    rcases (scottCont2_iff_separate _).mp ih with ⟨ihL, ihR⟩
    rw [scottCont2_iff_separate]
    constructor
    · intro x
      have hfun : (fun a => (fun y => x ∪ pApp a y)^[k + 1] ∅) =
          (fun a => x ∪ pApp a ((fun y => x ∪ pApp a y)^[k] ∅)) := by
        funext a
        rw [Function.iterate_succ_apply']
      rw [hfun]
      exact scottCont_union (scottCont_const x) (scottCont_comp2 scottCont2_pApp scottCont_id (ihL x))
    · intro a
      have hfun : (fun x => (fun y => x ∪ pApp a y)^[k + 1] ∅) =
          (fun x => x ∪ pApp a ((fun y => x ∪ pApp a y)^[k] ∅)) := by
        funext x
        rw [Function.iterate_succ_apply']
      rw [hfun]
      exact scottCont_union scottCont_id (scottCont_comp (scottCont_pApp a) (ihR a))

/-- `x ↦ fixPomega (fun y => x ∪ pApp a y)` is Scott-continuous in `x`. -/
theorem scottCont_closureApply (a : Pomega) :
    ScottCont (fun x => fixPomega (fun y => x ∪ pApp a y)) :=
  scottCont_iSup fun n => ((scottCont2_iff_separate _).mp (scottCont2_closureIter n)).2 a

/-- `a ↦ closureOf a` is Scott-continuous on `Pω`. -/
theorem scottCont_closureOf : ScottCont closureOf :=
  scottCont_graph_param fun x =>
    scottCont_iSup fun n => ((scottCont2_iff_separate _).mp (scottCont2_closureIter n)).1 x

/-- Scott's universal retract of closure operators `universalClosureRetract = graph closureOf`. -/
def universalClosureRetract : Pomega := graph closureOf

/-- Evaluation of `universalClosureRetract` on `a : Pω`. -/
theorem pApp_universalClosureRetract (a : Pomega) :
    pApp universalClosureRetract a = closureOf a :=
  pApp_graph scottCont_closureOf a

/-- Evaluation of `closureOf a` on `x : Pω`. -/
theorem pApp_closureOf (a x : Pomega) :
    pApp (closureOf a) x = fixPomega (fun y => x ∪ pApp a y) :=
  pApp_graph (scottCont_closureApply a) x

/-- For every `a : Pω`, `closureOf a` is a closure operator (`IsClosure (closureOf a)`). -/
theorem isClosure_closureOf (a : Pomega) : IsClosure (closureOf a) := by
  have hext : ∀ x, x ⊆ pApp (closureOf a) x := by
    intro x
    rw [pApp_closureOf]
    have h1 := iterate_empty_subset_fixPomega (fun y => x ∪ pApp a y) 1
    simpa using (Set.subset_union_left (s := x) (t := pApp a ∅)).trans h1
  refine ⟨?_, hext⟩
  intro x
  apply Set.Subset.antisymm _ (hext (pApp (closureOf a) x))
  rw [pApp_closureOf, pApp_closureOf]
  apply fixPomega_le_of_prefix (scottCont_mono (scottCont_closureStep a _))
  have hfix : x ∪ pApp a (fixPomega (fun y => x ∪ pApp a y)) =
      fixPomega (fun y => x ∪ pApp a y) :=
    fixPomega_is_fixed (scottCont_closureStep a x)
  apply Set.union_subset le_rfl
  exact (Set.subset_union_right (s := x)).trans hfix.le

/-- `closureOf a = a` whenever `a` is a graph-represented closure operator
(`IsClosure a ∧ a = graph (pApp a)`). -/
theorem closureOf_eq_self_of_isClosure {a : Pomega} (ha : IsClosure a)
    (hgraph : a = graph (pApp a)) : closureOf a = a := by
  have heq : closureOf a = graph (pApp a) := by
    unfold closureOf
    congr 1
    funext x
    apply Set.Subset.antisymm
    · apply fixPomega_le_of_prefix (scottCont_mono (scottCont_closureStep a x))
      exact Set.union_subset (ha.2 x) (ha.1 x).le
    · have hfix := fixPomega_is_fixed (scottCont_closureStep a x)
      have hx_sub : x ⊆ fixPomega (fun y => x ∪ pApp a y) :=
        (Set.subset_union_left (s := x) (t := pApp a _)).trans hfix.le
      have ha_sub : pApp a (fixPomega (fun y => x ∪ pApp a y)) ⊆
          fixPomega (fun y => x ∪ pApp a y) :=
        (Set.subset_union_right (s := x)).trans hfix.le
      exact (pApp_mono_right a hx_sub).trans ha_sub
  exact heq.trans hgraph.symm

/-- **Universal Closure Retract Theorem (Scott 1976 §5):**
`universalClosureRetract` is itself a retract in `Pω`, and its range consists of **precisely**
the graph-represented continuous closure operators on `Pω`. -/
theorem universalClosureRetract_spec :
    IsRetract universalClosureRetract ∧
      ∀ a : Pomega, a ∈ retractRange universalClosureRetract ↔
        IsClosure a ∧ a = graph (pApp a) := by
  have hret : IsRetract universalClosureRetract := by
    intro a
    rw [pApp_universalClosureRetract, pApp_universalClosureRetract]
    exact closureOf_eq_self_of_isClosure (isClosure_closureOf a)
      (by unfold closureOf; rw [pApp_graph_fun (scottCont_closureApply a)])
  refine ⟨hret, ?_⟩
  intro a
  rw [mem_retractRange_iff, pApp_universalClosureRetract]
  constructor
  · intro ha
    rw [← ha]
    exact ⟨isClosure_closureOf a,
      by unfold closureOf; rw [pApp_graph_fun (scottCont_closureApply a)]⟩
  · rintro ⟨hcl, hgr⟩
    exact closureOf_eq_self_of_isClosure hcl hgr

/-! ## Section 4: Kernel-Verified Concrete Witnesses (`decide` / `rfl`) -/

/-- Concrete Cantor pairing values and round-trip witnesses verified by the Lean kernel. -/
theorem concrete_pair_witnesses :
    pair 0 0 = 0 ∧
    pair 1 0 = 1 ∧
    pair 0 1 = 2 ∧
    pair 2 0 = 3 ∧
    pair 1 1 = 4 ∧
    pair 0 2 = 5 ∧
    unpair 0 = (0, 0) ∧
    unpair 1 = (1, 0) ∧
    unpair 2 = (0, 1) ∧
    unpair 4 = (1, 1) ∧
    unpair 5 = (0, 2) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · exact (show pair 0 0 = 0 by decide) ▸ unpair_pair 0 0
  · exact (show pair 1 0 = 1 by decide) ▸ unpair_pair 1 0
  · exact (show pair 0 1 = 2 by decide) ▸ unpair_pair 0 1
  · exact (show pair 1 1 = 4 by decide) ▸ unpair_pair 1 1
  · exact (show pair 0 2 = 5 by decide) ▸ unpair_pair 0 2

/-- Concrete finite-subset Gödel coding witnesses verified by the Lean kernel. -/
theorem concrete_finSet_witnesses :
    finSetOf 0 = ∅ ∧
    finSetOf 1 = {0} ∧
    finSetOf 2 = {1} ∧
    finSetOf 5 = {0, 2} ∧
    finSetOf 13 = {0, 2, 3} ∧
    codeOfFinset ∅ = 0 ∧
    codeOfFinset {0, 2} = 5 ∧
    codeOfFinset {0, 2, 3} = 13 := by
  have hc0 : codeOfFinset ∅ = 0 := by decide
  have hc1 : codeOfFinset ({0} : Finset ℕ) = 1 := by decide
  have hc2 : codeOfFinset ({1} : Finset ℕ) = 2 := by decide
  have hc5 : codeOfFinset ({0, 2} : Finset ℕ) = 5 := by decide
  have hc13 : codeOfFinset ({0, 2, 3} : Finset ℕ) = 13 := by decide
  exact ⟨finSetOf_zero,
    hc1 ▸ finSetOf_codeOfFinset {0},
    hc2 ▸ finSetOf_codeOfFinset {1},
    hc5 ▸ finSetOf_codeOfFinset {0, 2},
    hc13 ▸ finSetOf_codeOfFinset {0, 2, 3},
    hc0, hc5, hc13⟩

/-- Concrete finite `graph`/`pApp` evaluation witnesses: evaluating the 2-entry graph
`u = {pair 1 2, pair 2 3}` on `∅`, `{0}`, `{1}`, `{0, 1}`, and evaluating `boolRetract` on
`{0, 2}`. -/
theorem concrete_graph_pApp_witness :
    let u : Pomega := {pair 1 2, pair 2 3}
    pApp u ∅ = ∅ ∧
    pApp u {0} = {2} ∧
    pApp u {1} = {3} ∧
    pApp u {0, 1} = {2, 3} ∧
    pApp boolRetract {0, 2} = {0} := by
  have h1 : finSet 1 = ({0} : Pomega) := by
    rw [finSet, concrete_finSet_witnesses.2.1]; simp
  have h2 : finSet 2 = ({1} : Pomega) := by
    rw [finSet, concrete_finSet_witnesses.2.2.1]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext m
    simp only [pApp, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro n hpair hsub
    rcases hpair with h | h
    · rcases pair_injective h with ⟨rfl, rfl⟩
      rw [h1] at hsub
      exact hsub (Set.mem_singleton 0)
    · rcases pair_injective h with ⟨rfl, rfl⟩
      rw [h2] at hsub
      exact hsub (Set.mem_singleton 1)
  · ext m
    simp only [pApp, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, h | h, hsub⟩
      · exact (pair_injective h).2
      · rcases pair_injective h with ⟨rfl, rfl⟩
        rw [h2] at hsub
        have h10 : (1 : ℕ) = 0 := Set.mem_singleton_iff.mp (hsub (Set.mem_singleton 1))
        omega
    · rintro rfl
      exact ⟨1, Or.inl rfl, by rw [h1]⟩
  · ext m
    simp only [pApp, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, h | h, hsub⟩
      · rcases pair_injective h with ⟨rfl, rfl⟩
        rw [h1] at hsub
        have h01 : (0 : ℕ) = 1 := Set.mem_singleton_iff.mp (hsub (Set.mem_singleton 0))
        omega
      · exact (pair_injective h).2
    · rintro rfl
      exact ⟨2, Or.inr rfl, by rw [h2]⟩
  · ext m
    simp only [pApp, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, h | h, _⟩
      · exact Or.inl (pair_injective h).2
      · exact Or.inr (pair_injective h).2
    · rintro (rfl | rfl)
      · exact ⟨1, Or.inl rfl, by rw [h1]; exact Set.singleton_subset_iff.mpr (Or.inl rfl)⟩
      · exact ⟨2, Or.inr rfl, by rw [h2]; exact Set.singleton_subset_iff.mpr (Or.inr rfl)⟩
  · rw [pApp_boolRetract]
    ext m
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega

/-- Concrete graph-application witness on the finite witness `etaCounterexample = {pair 0 0}`:
`(0, 0) ∈ {0}`, `(1, 0) = 1 ∉ {0}`, yet `(1, 0) ∈ graph (pApp {0})`, separating `u` from
`graph (pApp u)` directly by kernel-verified arithmetic. -/
theorem concrete_eta_separation_witness :
    pair 0 0 = 0 ∧
    pair 1 0 = 1 ∧
    pair 0 0 ∈ etaCounterexample ∧
    pair 1 0 ∉ etaCounterexample ∧
    pair 1 0 ∈ graph (pApp etaCounterexample) ∧
    etaCounterexample ≠ graph (pApp etaCounterexample) :=
  ⟨by decide,
   by decide,
   Set.mem_singleton (pair 0 0),
   pair_one_zero_not_mem_etaCounterexample,
   pair_one_zero_mem_graph_pApp_etaCounterexample,
   etaCounterexample_ne_graph_pApp⟩

/-- **Flagship Summary Theorem for Fixed Points and Retracts (Scott 1976 §§3–5):**
Combines Kleene–Tarski least fixed points, the Scott–Park–Wadsworth `Y = fix` theorem,
function-space retract closure and range characterization, Boolean/flat-Nat/product/sum retracts,
the recursive domain solution `recNatFunDomain = Nat + (recNatFunDomain → recNatFunDomain)`, and
the universal closure retract `universalClosureRetract`. -/
theorem scott76_fixed_point_and_retract_summary :
    (∀ {f : Pomega → Pomega}, ScottCont f →
      f (fixPomega f) = fixPomega f ∧
      (∀ x, f x = x → fixPomega f ⊆ x) ∧
      pApp (denoteList [] lamY) (graph f) = fixPomega f) ∧
    (∀ ρ : Env, denote ρ lamY = fixGraph) ∧
    (∀ {a b : Pomega}, IsRetract a → IsRetract b →
      IsRetract (funRetract a b) ∧
      IsRetract (prodRetract a b) ∧
      IsRetract (sumRetract a b)) ∧
    IsRetract boolRetract ∧
    IsClosure natRetract ∧
    (IsRetract recNatFunDomain ∧
      recNatFunDomain = sumRetract natRetract (funRetract recNatFunDomain recNatFunDomain)) ∧
    (IsRetract universalClosureRetract ∧
      ∀ a : Pomega, a ∈ retractRange universalClosureRetract ↔
        IsClosure a ∧ a = graph (pApp a)) :=
  ⟨fun hf => ⟨fixPomega_is_fixed hf, fun _ hx => fixPomega_least (scottCont_mono hf) hx,
    scott76_Y_eq_fix hf⟩,
   denote_lamY_eq_fixGraph,
   fun ha hb => ⟨isRetract_funRetract ha hb, isRetract_prodRetract ha hb,
     isRetract_sumRetract ha hb⟩,
   isRetract_boolRetract,
   isClosure_natRetract,
   ⟨recNatFunDomain_isRetract, recNatFunDomain_unfold⟩,
   universalClosureRetract_spec⟩

end PNP.Scott76FixedPointAndRetractTheorem
