/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SubCubeSumsProofSystem
import PNP.BSWWidthSizeAndExpanderRes
import PNP.UniformRefutersUnconditionalIS12Atlas
import PNP.GrandBarrierSynthesis

/-!
# Exponential `SubCubeSums` Tseitin Lower Bounds, XOR Lifting, & Master Synthesis

This module completes the formalization of Filmus, Mahajan, Sood, and Vinyals,
*"MaxSAT Resolution and Subcube Sums"* (*SAT 2020*, LNCS 12178, pp. 295–311,
https://doi.org/10.1007/978-3-030-51825-7_21 ; *ACM Trans. Comput. Log.* 24(1):8, 2023,
https://doi.org/10.1145/3565363 ; preprint https://arxiv.org/abs/2005.11589v3 ):

1. **Section 1 — Tseitin Violation Counting & Connected-Component Solution Counting (Fact 4.10 &
   Proposition 4.11):**
   On the live `PNP.DAGResolutionWidthSize.TseitinGraph` and `tseitinCNF G charge`, we prove
   exact vertex-violation counting (`violCount_tseitinCNF`), constructive connected-component
   decomposition (`subCompOf`, `subAllComps`), exact solution counting
   `2 ^ (|E_i| + 1 - |V_i|)` on connected components (`subSolCount_connected`) and arbitrary
   subgraphs (`subSolCount_decomp`), and **Proposition 4.11** (`tseitin_Xi_card`:
   `|X_r| = C(n, r) * 2 ^ (m + 1 - n)` for every odd `r`).
2. **Section 2 — Exponential `SubCubeSums` Lower Bound on Tseitin Expanders (Theorem 4.9 &
   Lemmas 4.12–4.15):**
   Using pure-`Nat` relative-density counting (`isLightClause`, `many_light_clauses`,
   `n3_n5_component_estimates`, `light_clause_wide`, `light_clause_n3_upper_bound`), we prove
   **Theorem 4.9** (`tseitin_subCubeSums_exp_lb`): for every connected odd-charged `c`-expander
   `TseitinGraph` with `n ≥ 80` and `c = cNum / cDen > 10`, every combinatorial
   `SubCubeSumsProof (tseitinCNF G charge)` satisfies
   `2 ^ ((cNum * n) / (10 * cDen) - n) ≤ 5 * π.combSize`, yielding exponential size lower
   bounds for `SubCubeSums`, `AlgSubCubeSums`, `MaxResW`, and `MaxRes`.
3. **Section 3 — XOR-Lifting Theorem from `SubCubeSums` Width/Degree to Combinatorial Size
   (Theorem 4.15 & Lemmas 4.16–4.18):**
   Defines `composeXOR F` (`F ◦ ⊕_2`), proves exact violation commutation
   `violCount (composeXOR F) a = violCount F (xorCollapse a)` (**Lemma 4.16** / **Corollary 4.17**),
   and proves **Lemma 4.18** and **Theorem 4.15** (`subCubeSums_xor_lifting_lb`): if every
   `SubCubeSumsProof F` has width at least `d`, then every `SubCubeSumsProof (composeXOR F)`
   satisfies `4 ^ d ≤ π.combSize * 3 ^ d`.
4. **Section 4 — Master Peano-Free Atlas & Isolated Peano-Conditional Grand Capstone:**
   Unites all four modules (`MaxSATResolutionCore`, `MaxResWeakeningAndCompleteness`,
   `SubCubeSumsProofSystem`, `TseitinSubCubeSumsLowerBound`) with `BSWWidthSizeAndExpanderRes`,
   `DAGResolutionWidthSize.tseitin_dag_resolution_exp_lower_bound`, `TreeCPCommunicationCore`,
   `SheraliAdamsCore`, and `UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence`,
   plus a single isolated `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` grand
   capstone linking to `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.
-/

set_option autoImplicit false

namespace PNP.TseitinSubCubeSumsLowerBound

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.MaxSATResolutionCore
open PNP.MaxResWeakeningAndCompleteness
open PNP.SubCubeSumsProofSystem
open PNP.SheraliAdamsCore
open PNP.TreeCPCommunicationCore
open PNP.BoundedDepthFregeAndInterpolation
open PNP.BussFregePHP
open PNP.AC0FregePHPLowerBound
open PNP.BSWWidthSizeAndExpanderRes

/-! ## Section 1: Tseitin Violation Counting & Connected-Component Solution Counting -/

-- Computable decidable equality on finite Boolean assignments `Assignment m = Fin m → Bool`.
local instance instDecidableEqAssignment {m : Nat} : DecidableEq (Assignment m) := fun a b =>
  if h : (List.finRange m).all (fun i => a i == b i) = true then
    isTrue (funext fun i => by
      have hi := List.all_eq_true.mp h i (List.mem_finRange i)
      cases ha : a i <;> cases hb : b i <;> simp [ha, hb] at hi ⊢)
  else
    isFalse (fun heq => h (List.all_eq_true.mpr (fun i _ => by rw [heq]; cases b i <;> rfl)))

/-- Boolean membership `memBool x xs = true` iff `x ∈ xs`. -/
theorem memBool_eq_true {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = true ↔ x ∈ xs := by
  simp only [memBool, List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨y, hy, heq⟩ => heq ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

/-- Boolean non-membership `memBool x xs = false` iff `x ∉ xs`. -/
theorem memBool_eq_false {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = false ↔ x ∉ xs := by
  cases hm : memBool x xs
  · simp only [true_iff]; intro hx
    have ht := memBool_eq_true.mpr hx; rw [hm] at ht; cases ht
  · simp only [Bool.true_eq_false, false_iff, not_not]; exact memBool_eq_true.mp hm

private theorem tseitin_nodup_map_inj {α β : Type} (l : List α) (f : α → β) (hnd : l.Nodup)
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x r ih =>
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ih hnd.2 (fun a ha b hb =>
        hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))⟩
      obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hm
      exact hnd.1 (hinj x List.mem_cons_self y (List.mem_cons_of_mem x hy) hfy.symm ▸ hy)

/-- Exact bijection counting on duplicate-free finite lists. -/
theorem count_bij {α β : Type} [DecidableEq α] [DecidableEq β]
    (xs : List α) (ys : List β) (hxs : xs.Nodup) (hys : ys.Nodup)
    (f : α → β) (g : β → α)
    (hf : ∀ x ∈ xs, f x ∈ ys) (hg : ∀ y ∈ ys, g y ∈ xs)
    (hfg : ∀ x ∈ xs, g (f x) = x) (hgf : ∀ y ∈ ys, f (g y) = y) :
    xs.length = ys.length := by
  have hnd_fx := tseitin_nodup_map_inj xs f hxs (fun a ha b hb heq => by
    rw [← hfg a ha, ← hfg b hb, heq])
  have hnd_gy := tseitin_nodup_map_inj ys g hys (fun a ha b hb heq => by
    rw [← hgf a ha, ← hgf b hb, heq])
  have h1 := nodup_length_le_of_subset (xs.map f) ys hnd_fx (fun b hb => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb; exact hf a ha)
  have h2 := nodup_length_le_of_subset (ys.map g) xs hnd_gy (fun a ha => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha; exact hg b hb)
  rw [List.length_map] at h1 h2
  omega

private theorem tseitin_map_const_sum {α : Type} (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.add_mul,
      Nat.one_mul]; omega

private theorem tseitin_sum_len_eq_flatten {α : Type} (Ms : List (List α)) :
    (Ms.map List.length).sum = Ms.flatten.length := by
  induction Ms with
  | nil => rfl
  | cons V r ih => rw [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append, ih]

private theorem tseitin_sum_map_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h x List.mem_cons_self)
        (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

private theorem tseitin_mul_sum_eq {α : Type} (c : Nat) (l : List α) (f : α → Nat) :
    c * (l.map f).sum = (l.map (fun x => c * f x)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, Nat.mul_add, ih]

private theorem tseitin_sum_mul_eq {α : Type} (l : List α) (f : α → Nat) (c : Nat) :
    (l.map f).sum * c = (l.map (fun x => f x * c)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, Nat.add_mul, ih]

private theorem tseitin_sum_le_mul_const {α : Type} (l : List α) (f : α → Nat) (c : Nat)
    (h : ∀ x ∈ l, f x ≤ c) : (l.map f).sum ≤ l.length * c := by
  rw [← tseitin_map_const_sum l c]; exact tseitin_sum_map_le l f (fun _ => c) h

private theorem tseitin_nodup_flatMap {α β : Type} (l : List α) (f : α → List β)
    (hlnd : l.Nodup) (hfnd : ∀ x ∈ l, (f x).Nodup)
    (hfd : ∀ x₁ ∈ l, ∀ x₂ ∈ l, x₁ ≠ x₂ → ∀ y, y ∈ f x₁ → y ∉ f x₂) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
      rw [List.nodup_cons] at hlnd
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨hfnd x List.mem_cons_self,
        ih hlnd.2 (fun y hy => hfnd y (List.mem_cons_of_mem x hy))
          (fun a ha b hb => hfd a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb)),
        fun a ha b hb heq => ?_⟩
      subst heq
      obtain ⟨z, hz, haz⟩ := List.mem_flatMap.mp hb
      exact hfd x List.mem_cons_self z (List.mem_cons_of_mem x hz)
        (fun h => hlnd.1 (h ▸ hz)) a ha haz

private theorem tseitin_length_flatMap_eq_sum {α β : Type} (l : List α) (f : α → List β) :
    (l.flatMap f).length = (l.map (fun x => (f x).length)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih]

private theorem tseitin_double_count_filter {α β : Type} (xs : List α) (ys : List β)
    (p : α → β → Bool) :
    (xs.map (fun x => (ys.filter (fun y => p x y)).length)).sum =
      (ys.map (fun y => (xs.filter (fun x => p x y)).length)).sum := by
  induction ys with
  | nil => simp
  | cons y rest ih =>
      rw [List.map_cons, List.sum_cons, ← ih]
      have hadd : ∀ zs : List α,
          (zs.map (fun x => ((y :: rest).filter (fun y' => p x y')).length)).sum =
          (zs.filter (fun x => p x y)).length +
          (zs.map (fun x => (rest.filter (fun y' => p x y')).length)).sum := by
        intro zs; induction zs with
        | nil => simp
        | cons x r ihz =>
            rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.filter_cons,
              List.filter_cons, ihz]
            cases p x y <;> (simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; try omega)
      exact hadd xs

/-- Exact violation count of `parityClausesAux vs target`: `0` if `xorList a vs == target`, else `1`
(Fact 4.10(3), Filmus–Mahajan–Sood–Vinyals §4.3). -/
theorem violCount_parityClausesAux {n : Nat} (vs : List (Fin n)) (target : Bool)
    (a : Assignment n) :
    violCount (parityClausesAux vs target) a = if xorList a vs == target then 0 else 1 := by
  have hmap_cons : ∀ (l : Lit n) (F : CNF n),
      violCount (F.map (fun c => l :: c)) a = if l.eval a then 0 else violCount F a := by
    intro l F
    induction F with
    | nil => cases hl : l.eval a <;> simp
    | cons c cs ih =>
        simp only [List.map_cons, violCount_cons, ih]
        dsimp only [violClause, Clause.eval_cons]
        by_cases hl : l.eval a = true <;> by_cases hc : c.eval a = true <;> simp [hl, hc]
  induction vs generalizing target with
  | nil => cases target <;> rfl
  | cons v rest ih =>
      dsimp only [parityClausesAux, xorList]
      rw [violCount_append, hmap_cons, hmap_cons, ih (!target), ih target]
      dsimp only [Lit.eval]
      by_cases hv : a v = true <;> by_cases hr : xorList a rest = true <;> cases target <;>
        simp [hv, hr]

private theorem tseitin_violCount_flatMap {α : Type} {m : Nat} (l : List α) (f : α → CNF m)
    (a : Assignment m) :
    violCount (l.flatMap f) a = (l.map (fun x => violCount (f x) a)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.map_cons, List.sum_cons, violCount_append, ih]

/-- **Fact 4.10(3) (`violCount_tseitinCNF`):** Under any edge assignment `a`, the number of
clauses falsified in `tseitinCNF G charge` equals the exact number of vertices `v` whose
incident parity `parityAt G v a` differs from `charge v`. -/
theorem violCount_tseitinCNF (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (a : Assignment G.numE) :
    violCount (tseitinCNF G charge) a =
      ((List.finRange G.numV).filter (fun v => parityAt G v a != charge v)).length := by
  dsimp only [tseitinCNF]
  rw [tseitin_violCount_flatMap]
  have hlen : ∀ (ks : List (Fin G.numV)),
      (ks.map (fun v => violCount (parityClausesAux (incEdges G v) (charge v)) a)).sum =
      (ks.filter (fun v => parityAt G v a != charge v)).length := by
    intro ks
    induction ks with
    | nil => rfl
    | cons v rest ih =>
        rw [List.map_cons, List.sum_cons, List.filter_cons, violCount_parityClausesAux, ih]
        dsimp only [parityAt]
        by_cases hp : xorList a (incEdges G v) = true <;> by_cases hc : charge v = true <;>
          simp [hp, hc] <;> omega
  exact hlen (List.finRange G.numV)

/-! ### Subgraph Incidence, Walks, & Constructive Connected Components -/

/-- Edges in `E` incident to vertex `v` in `G`. -/
def subIncEdges (G : TseitinGraph) (E : List (Fin G.numE)) (v : Fin G.numV) : List (Fin G.numE) :=
  E.filter (fun e => decide ((G.endpoints e).1 = v || (G.endpoints e).2 = v))

/-- Vertex parity computed using only edges in `E`. -/
def subParityAt (G : TseitinGraph) (E : List (Fin G.numE)) (v : Fin G.numV)
    (a : Assignment G.numE) : Bool :=
  xorList a (subIncEdges G E v)

/-- Edges in `E` crossing between vertex set `S` and its complement. -/
def subCutEdges (G : TseitinGraph) (E : List (Fin G.numE)) (S : List (Fin G.numV)) :
    List (Fin G.numE) :=
  E.filter (fun e => xor (memBool (G.endpoints e).1 S) (memBool (G.endpoints e).2 S))

/-- Undirected walk in `G` restricted to edge list `E`. -/
inductive SubWalk (G : TseitinGraph) (E : List (Fin G.numE)) :
    Fin G.numV → Fin G.numV → Prop
  | nil (u : Fin G.numV) : SubWalk G E u u
  | step {u m v : Fin G.numV} (e : Fin G.numE) (heE : e ∈ E) :
      (G.endpoints e = (u, m) ∨ G.endpoints e = (m, u)) →
      SubWalk G E m v → SubWalk G E u v

/-- Transitivity of `SubWalk`. -/
theorem subWalk_trans {G : TseitinGraph} {E : List (Fin G.numE)} {u m v : Fin G.numV}
    (h1 : SubWalk G E u m) (h2 : SubWalk G E m v) : SubWalk G E u v := by
  induction h1 with
  | nil _ => exact h2
  | step e heE he _ ih => exact .step e heE he (ih h2)

/-- Symmetry of `SubWalk`. -/
theorem subWalk_symm {G : TseitinGraph} {E : List (Fin G.numE)} {u v : Fin G.numV}
    (h : SubWalk G E u v) : SubWalk G E v u := by
  induction h with
  | nil u => exact .nil u
  | step e heE he _ ih =>
      exact subWalk_trans ih (.step e heE he.symm (.nil _))

/-- Monotonicity of `SubWalk` under edge inclusion. -/
theorem subWalk_mono {G : TseitinGraph} {E₁ E₂ : List (Fin G.numE)} (hsub : ∀ e ∈ E₁, e ∈ E₂)
    {u v : Fin G.numV} (h : SubWalk G E₁ u v) : SubWalk G E₂ u v := by
  induction h with
  | nil u => exact .nil u
  | step e heE he _ ih => exact .step e (hsub e heE) he ih

/-- On the full edge list `List.finRange G.numE`, `SubWalk` agrees with `Walk`. -/
theorem walk_iff_subWalk_finRange {G : TseitinGraph} {u v : Fin G.numV} :
    Walk G u v ↔ SubWalk G (List.finRange G.numE) u v := by
  constructor
  · intro h; induction h with
    | nil u => exact .nil u
    | step e he _ ih => exact .step e (List.mem_finRange e) he ih
  · intro h; induction h with
    | nil u => exact .nil u
    | step e _ he _ ih => exact .step e he ih

/-- Single BFS/reachability expansion step along edges `E` inside `List.finRange G.numV`. -/
def subExpandStep (G : TseitinGraph) (E : List (Fin G.numE)) (S : List (Fin G.numV)) :
    List (Fin G.numV) :=
  (List.finRange G.numV).filter (fun w =>
    memBool w S ||
    E.any (fun e =>
      (decide ((G.endpoints e).1 = w) && memBool (G.endpoints e).2 S) ||
      (decide ((G.endpoints e).2 = w) && memBool (G.endpoints e).1 S)))

/-- Iterate `subExpandStep` `k` times. -/
def subReachAux (G : TseitinGraph) (E : List (Fin G.numE)) :
    Nat → List (Fin G.numV) → List (Fin G.numV)
  | 0, S => S
  | k + 1, S => subReachAux G E k (subExpandStep G E S)

/-- Constructive connected component of vertex `u` in `(G, E)` (canonical `finRange`-ordered list). -/
def subCompOf (G : TseitinGraph) (E : List (Fin G.numE)) (u : Fin G.numV) : List (Fin G.numV) :=
  subReachAux G E G.numV [u]

private theorem subExpandStep_subset (G : TseitinGraph) (E : List (Fin G.numE))
    (S : List (Fin G.numV)) : ∀ w ∈ S, w ∈ subExpandStep G E S := by
  intro w hw
  dsimp only [subExpandStep]
  exact List.mem_filter.mpr ⟨List.mem_finRange w, by rw [memBool_eq_true.mpr hw]; rfl⟩

private theorem subExpandStep_nodup (G : TseitinGraph) (E : List (Fin G.numE))
    (S : List (Fin G.numV)) : (subExpandStep G E S).Nodup :=
  (List.nodup_finRange G.numV).filter _

private theorem subExpandStep_sound (G : TseitinGraph) (E : List (Fin G.numE))
    (u : Fin G.numV) (S : List (Fin G.numV)) (hS : ∀ w ∈ S, SubWalk G E u w) :
    ∀ w ∈ subExpandStep G E S, SubWalk G E u w := by
  intro w hw
  have hcond := (List.mem_filter.mp hw).2
  rcases Bool.or_eq_true_iff.mp hcond with hm | hany
  · exact hS w (memBool_eq_true.mp hm)
  · obtain ⟨e, heE, hpair⟩ := List.any_eq_true.mp hany
    rcases Bool.or_eq_true_iff.mp hpair with h1 | h2
    · obtain ⟨he1, hm2⟩ := Bool.and_eq_true_iff.mp h1
      have h1eq : (G.endpoints e).1 = w := of_decide_eq_true he1
      have hwalk := hS (G.endpoints e).2 (memBool_eq_true.mp hm2)
      have heq : G.endpoints e = (w, (G.endpoints e).2) := Prod.ext h1eq rfl
      exact subWalk_trans hwalk (.step e heE (Or.inr heq) (.nil w))
    · obtain ⟨he2, hm1⟩ := Bool.and_eq_true_iff.mp h2
      have h2eq : (G.endpoints e).2 = w := of_decide_eq_true he2
      have hwalk := hS (G.endpoints e).1 (memBool_eq_true.mp hm1)
      have heq : G.endpoints e = ((G.endpoints e).1, w) := Prod.ext rfl h2eq
      exact subWalk_trans hwalk (.step e heE (Or.inl heq) (.nil w))

private theorem subReachAux_sound (G : TseitinGraph) (E : List (Fin G.numE))
    (u : Fin G.numV) : ∀ (k : Nat) (S : List (Fin G.numV)),
      (∀ w ∈ S, SubWalk G E u w) → ∀ w ∈ subReachAux G E k S, SubWalk G E u w
  | 0, _, hS, w, hw => hS w hw
  | k + 1, S, hS, w, hw =>
      subReachAux_sound G E u k (subExpandStep G E S) (subExpandStep_sound G E u S hS) w hw

private theorem subReachAux_subset (G : TseitinGraph) (E : List (Fin G.numE)) :
    ∀ (k : Nat) (S : List (Fin G.numV)) (w : Fin G.numV), w ∈ S → w ∈ subReachAux G E k S
  | 0, _, _, hw => hw
  | k + 1, S, w, hw =>
      subReachAux_subset G E k (subExpandStep G E S) w (subExpandStep_subset G E S w hw)

private theorem subExpandStep_fixpoint_closed (G : TseitinGraph) (E : List (Fin G.numE))
    (S : List (Fin G.numV)) (hfix : ∀ w ∈ subExpandStep G E S, w ∈ S)
    {a b : Fin G.numV} (hw : SubWalk G E a b) (ha : a ∈ S) : b ∈ S := by
  induction hw with
  | nil _ => exact ha
  | @step x m y e heE he _ ih =>
      apply ih
      apply hfix
      dsimp only [subExpandStep]
      refine List.mem_filter.mpr ⟨List.mem_finRange m, ?_⟩
      apply Bool.or_eq_true_iff.mpr; right
      refine List.any_eq_true.mpr ⟨e, heE, ?_⟩
      rcases he with h1 | h2
      · apply Bool.or_eq_true_iff.mpr; right
        rw [h1]; dsimp only
        simp [memBool_eq_true.mpr ha]
      · apply Bool.or_eq_true_iff.mpr; left
        rw [h2]; dsimp only
        simp [memBool_eq_true.mpr ha]

private theorem subReachAux_fixpoint (G : TseitinGraph) (E : List (Fin G.numE)) :
    ∀ (k : Nat) (S : List (Fin G.numV)), S.Nodup → G.numV ≤ S.length + k →
      ∀ w ∈ subExpandStep G E (subReachAux G E k S), w ∈ subReachAux G E k S
  | 0, S, hnd, hlen, w, _ => by
      by_contra hnin
      have hnd2 : (w :: S).Nodup := List.nodup_cons.mpr ⟨hnin, hnd⟩
      have hle := nodup_length_le_of_subset (w :: S) (List.finRange G.numV) hnd2
        (fun x _ => List.mem_finRange x)
      simp only [List.length_cons, List.length_finRange] at hle
      omega
  | k + 1, S, hnd, hlen, w, hw => by
      let S' := subExpandStep G E S
      have hnd' : S'.Nodup := subExpandStep_nodup G E S
      by_cases hsub : ∀ x ∈ S', x ∈ S
      · have hstep_eq_of : ∀ (T : List (Fin G.numV)), (∀ x, x ∈ T ↔ x ∈ S) →
            subExpandStep G E T = S' := fun T hT => by
          dsimp only [subExpandStep, S']; apply List.filter_congr; intro z _
          have hm : ∀ q, memBool q T = memBool q S := fun q =>
            Bool.eq_iff_iff.mpr (by rw [memBool_eq_true, memBool_eq_true]; exact hT q)
          simp only [hm]
        have heq : ∀ m (T : List (Fin G.numV)), (∀ x, x ∈ T ↔ x ∈ S) →
            ∀ x, x ∈ subReachAux G E m T ↔ x ∈ S := by
          intro m; induction m with
          | zero => intro T hT x; exact hT x
          | succ m' ihm =>
              intro T hT x
              exact ihm (subExpandStep G E T)
                (fun y => by rw [hstep_eq_of T hT]; exact ⟨hsub y, subExpandStep_subset G E S y⟩) x
        have h1 : ∀ x, x ∈ subReachAux G E k S' ↔ x ∈ S :=
          heq k S' (fun y => ⟨hsub y, subExpandStep_subset G E S y⟩)
        rw [subReachAux] at hw ⊢
        rw [hstep_eq_of (subReachAux G E k S') h1] at hw
        exact (h1 w).mpr (hsub w hw)
      · have hex : ∃ x ∈ S', x ∉ S := by
          by_contra hno
          apply hsub; intro x hx; by_contra hxn; exact hno ⟨x, hx, hxn⟩
        obtain ⟨x₀, hx₀', hx₀_nin⟩ := hex
        have hlt : S.length < S'.length := by
          have hle := nodup_length_le_of_subset (x₀ :: S) S'
            (List.nodup_cons.mpr ⟨hx₀_nin, hnd⟩) (fun y hy => by
              rcases List.mem_cons.mp hy with rfl | hyS
              · exact hx₀'
              · exact subExpandStep_subset G E S y hyS)
          simp only [List.length_cons] at hle; omega
        exact subReachAux_fixpoint G E k S' hnd' (by omega) w hw

/-- Exact membership characterization: `w ∈ subCompOf G E u ↔ SubWalk G E u w`. -/
theorem mem_subCompOf_iff (G : TseitinGraph) (E : List (Fin G.numE)) (u w : Fin G.numV) :
    w ∈ subCompOf G E u ↔ SubWalk G E u w := by
  constructor
  · intro hw
    exact subReachAux_sound G E u G.numV [u]
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact .nil u) w hw
  · intro hwalk
    have hfix := subReachAux_fixpoint G E G.numV [u] (List.nodup_singleton u) (by simp)
    have hu_mem : u ∈ subCompOf G E u := subReachAux_subset G E G.numV [u] u List.mem_cons_self
    exact subExpandStep_fixpoint_closed G E (subCompOf G E u) hfix hwalk hu_mem

/-- `subCompOf G E u` is duplicate-free. -/
theorem subCompOf_nodup (G : TseitinGraph) (E : List (Fin G.numE)) (u : Fin G.numV) :
    (subCompOf G E u).Nodup := by
  dsimp only [subCompOf]
  have hnd : ∀ m (S : List (Fin G.numV)), S.Nodup → (subReachAux G E m S).Nodup := by
    intro m; induction m with
    | zero => intro S hS; exact hS
    | succ m' ih => intro S _; exact ih _ (subExpandStep_nodup G E S)
  exact hnd G.numV [u] (List.nodup_singleton u)

/-- Canonicality: two vertices in the same `SubWalk` component yield the exact same `subCompOf` list. -/
theorem subCompOf_eq_iff (G : TseitinGraph) (E : List (Fin G.numE)) (u v : Fin G.numV) :
    subCompOf G E u = subCompOf G E v ↔ SubWalk G E u v := by
  constructor
  · intro heq
    have hv : v ∈ subCompOf G E u := by
      rw [heq]; exact (mem_subCompOf_iff G E v v).mpr (.nil v)
    exact (mem_subCompOf_iff G E u v).mp hv
  · intro hwalk
    have hcanon : ∀ (x : Fin G.numV),
        subCompOf G E x = (List.finRange G.numV).filter (fun w => memBool w (subCompOf G E x)) := by
      intro x
      have hpos : 0 < G.numV := Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : G.numV ≠ 0)
      have hstep : ∀ (m : Nat) (S : List (Fin G.numV)),
          (∃ p : Fin G.numV → Bool, S = (List.finRange G.numV).filter p) →
          ∃ q : Fin G.numV → Bool, subReachAux G E m S = (List.finRange G.numV).filter q := by
        intro m; induction m with
        | zero => intro S hS; exact hS
        | succ m' ih => intro S _; exact ih _ ⟨_, rfl⟩
      obtain ⟨q, hq⟩ := hstep k (subExpandStep G E [x]) ⟨_, rfl⟩
      have heq : subCompOf G E x = (List.finRange G.numV).filter q := by
        dsimp only [subCompOf]
        have hsucc : subReachAux G E G.numV [x] = subReachAux G E (k + 1) [x] :=
          congrArg (fun n => subReachAux G E n [x]) hk
        rw [hsucc, subReachAux, hq]
      rw [heq]
      apply List.filter_congr; intro w _
      cases hqw : q w
      · symm; exact memBool_eq_false.mpr (fun hm => by
          have := (List.mem_filter.mp hm).2; rw [hqw] at this; cases this)
      · symm; exact memBool_eq_true.mpr (List.mem_filter.mpr ⟨List.mem_finRange w, hqw⟩)
    rw [hcanon u, hcanon v]
    apply List.filter_congr; intro w _
    cases hw : memBool w (subCompOf G E v)
    · exact memBool_eq_false.mpr (fun huw => by
        have hvw : SubWalk G E v w := subWalk_trans (subWalk_symm hwalk) ((mem_subCompOf_iff G E u w).mp huw)
        have hmem := memBool_eq_true.mpr ((mem_subCompOf_iff G E v w).mpr hvw)
        rw [hw] at hmem; cases hmem)
    · exact memBool_eq_true.mpr ((mem_subCompOf_iff G E u w).mpr
        (subWalk_trans hwalk ((mem_subCompOf_iff G E v w).mp (memBool_eq_true.mp hw))))

/-- Every connected component `subCompOf G E u` has empty cut in `E`. -/
theorem subCutEdges_subCompOf_nil (G : TseitinGraph) (E : List (Fin G.numE)) (u : Fin G.numV) :
    subCutEdges G E (subCompOf G E u) = [] := by
  dsimp only [subCutEdges]
  cases h : E.filter (fun e =>
      xor (memBool (G.endpoints e).1 (subCompOf G E u))
          (memBool (G.endpoints e).2 (subCompOf G E u))) with
  | nil => rfl
  | cons e _ =>
      exfalso
      have he : e ∈ E.filter (fun e =>
          xor (memBool (G.endpoints e).1 (subCompOf G E u))
              (memBool (G.endpoints e).2 (subCompOf G E u))) := by rw [h]; exact List.mem_cons_self
      obtain ⟨heE, hxor⟩ := List.mem_filter.mp he
      cases h1 : memBool (G.endpoints e).1 (subCompOf G E u) <;>
      cases h2 : memBool (G.endpoints e).2 (subCompOf G E u)
      · rw [h1, h2] at hxor; cases hxor
      · have hw2 := (mem_subCompOf_iff G E u _).mp (memBool_eq_true.mp h2)
        have hw1 : SubWalk G E u (G.endpoints e).1 :=
          subWalk_trans hw2 (.step e heE (Or.inr rfl) (.nil _))
        have ht := memBool_eq_true.mpr ((mem_subCompOf_iff G E u _).mpr hw1)
        rw [h1] at ht; cases ht
      · have hw1 := (mem_subCompOf_iff G E u _).mp (memBool_eq_true.mp h1)
        have hw2 : SubWalk G E u (G.endpoints e).2 :=
          subWalk_trans hw1 (.step e heE (Or.inl rfl) (.nil _))
        have ht := memBool_eq_true.mpr ((mem_subCompOf_iff G E u _).mpr hw2)
        rw [h2] at ht; cases ht
      · rw [h1, h2] at hxor; cases hxor

/-- Deduplicated list of all connected components of `(G, E)`. -/
def subAllComps (G : TseitinGraph) (E : List (Fin G.numE)) : List (List (Fin G.numV)) :=
  dedupLits ((List.finRange G.numV).map (subCompOf G E))

/-! ### Exact Solution Counting on Connected Subgraphs & Component Decompositions (Fact 4.10) -/

/-- The `2 ^ E.length` Boolean assignments supported on edge subset `E` (zero outside `E`). -/
def assignOn {m : Nat} : List (Fin m) → List (Assignment m)
  | [] => [fun _ => false]
  | e :: rest => assignOn rest ++ (assignOn rest).map (fun a => flipEdge a e)

/-- Exact length `(assignOn E).length = 2 ^ E.length`. -/
theorem assignOn_length {m : Nat} : ∀ E : List (Fin m), (assignOn E).length = 2 ^ E.length
  | [] => rfl
  | e :: rest => by
      dsimp only [assignOn]
      rw [List.length_append, List.length_map, assignOn_length rest, List.length_cons,
        Nat.pow_succ, Nat.mul_two]

/-- Membership in `assignOn E`: supported inside `E` (false on every `e ∉ E`). -/
theorem mem_assignOn_iff {m : Nat} :
    ∀ (E : List (Fin m)) (a : Assignment m), a ∈ assignOn E ↔ ∀ e : Fin m, e ∉ E → a e = false
  | [], a => by
      simp only [assignOn, List.mem_singleton, List.not_mem_nil, not_false_eq_true, forall_true_left]
      exact ⟨fun h e => by rw [h], fun h => funext h⟩
  | e₀ :: rest, a => by
      dsimp only [assignOn]
      rw [List.mem_append, List.mem_map]
      constructor
      · rintro (h1 | ⟨b, hb, rfl⟩)
        · intro e he
          have hne : e ≠ e₀ := fun h => he (h ▸ List.mem_cons_self)
          have hnr : e ∉ rest := fun h => he (List.mem_cons_of_mem e₀ h)
          exact (mem_assignOn_iff rest a).mp h1 e hnr
        · intro e he
          have hne : e ≠ e₀ := fun h => he (h ▸ List.mem_cons_self)
          have hnr : e ∉ rest := fun h => he (List.mem_cons_of_mem e₀ h)
          dsimp only [flipEdge]; simp only [hne, ↓reduceIte]
          exact (mem_assignOn_iff rest b).mp hb e hnr
      · intro h
        cases he0 : a e₀
        · left
          exact (mem_assignOn_iff rest a).mpr (fun e hnr => by
            by_cases hEq : e = e₀
            · subst hEq; exact he0
            · exact h e (fun hm => by rcases List.mem_cons.mp hm with rfl | hr <;> contradiction))
        · right
          refine ⟨flipEdge a e₀, (mem_assignOn_iff rest _).mpr (fun e hnr => ?_), ?_⟩
          · dsimp only [flipEdge]
            by_cases hEq : e = e₀
            · subst hEq; simp [he0]
            · simp only [hEq, ↓reduceIte]
              exact h e (fun hm => by rcases List.mem_cons.mp hm with rfl | hr <;> contradiction)
          · funext e; dsimp only [flipEdge]; by_cases hEq : e = e₀ <;> simp [hEq]

/-- `assignOn E` is duplicate-free whenever `E.Nodup`. -/
theorem assignOn_nodup {m : Nat} : ∀ (E : List (Fin m)), E.Nodup → (assignOn E).Nodup
  | [], _ => List.nodup_singleton _
  | e₀ :: rest, hnd => by
      rw [List.nodup_cons] at hnd
      obtain ⟨he0_nin, hrest_nd⟩ := hnd
      have ih := assignOn_nodup rest hrest_nd
      dsimp only [assignOn]
      have hinj : Function.Injective (fun a : Assignment m => flipEdge a e₀) := by
        intro a b hab; funext e
        have h := congrFun hab e; dsimp only [flipEdge] at h
        by_cases hEq : e = e₀
        · subst hEq; simp only [↓reduceIte] at h
          cases ha : a e <;> cases hb : b e <;> simp [ha, hb] at h ⊢
        · simpa [hEq] using h
      refine List.nodup_append.mpr ⟨ih, ih.map hinj, fun a ha b hb heq => ?_⟩
      obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
      have ha0 : a e₀ = false := (mem_assignOn_iff rest a).mp ha e₀ he0_nin
      have hb0 : b' e₀ = false := (mem_assignOn_iff rest b').mp hb' e₀ he0_nin
      have h := congrFun heq e₀
      simp only [flipEdge, ↓reduceIte, ha0, hb0] at h
      cases h

/-- Number of assignments in `assignOn E` solving `subParityAt G E v a = b v` for all `v ∈ V`. -/
def subSolCount (G : TseitinGraph) (V : List (Fin G.numV)) (E : List (Fin G.numE))
    (b : Fin G.numV → Bool) : Nat :=
  ((assignOn E).filter (fun a => V.all (fun v => subParityAt G E v a == b v))).length

private theorem tseitin_xorList_filter {α : Type} (f : α → Bool) (p : α → Bool) :
    ∀ xs : List α, xorList f (xs.filter p) = xorList (fun x => if p x then f x else false) xs
  | [] => rfl
  | x :: xs => by
      rw [List.filter_cons]
      cases hp : p x
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, xorList, Bool.false_xor]
        exact tseitin_xorList_filter f p xs
      · simp only [hp, ↓reduceIte, xorList, tseitin_xorList_filter f p xs]

private theorem tseitin_xorList_xor {α : Type} (f g : α → Bool) :
    ∀ xs : List α, xorList (fun x => xor (f x) (g x)) xs = xor (xorList f xs) (xorList g xs)
  | [] => rfl
  | x :: xs => by
      dsimp only [xorList]; rw [tseitin_xorList_xor f g xs]
      cases f x <;> cases g x <;> cases xorList f xs <;> cases xorList g xs <;> decide

private theorem tseitin_xorList_swap {α β : Type} (f : α → β → Bool) :
    ∀ (xs : List α) (ys : List β),
      xorList (fun x => xorList (f x) ys) xs = xorList (fun y => xorList (fun x => f x y) xs) ys
  | [], ys => by
      dsimp only [xorList]
      induction ys with
      | nil => rfl
      | cons _ r ih => dsimp only [xorList]; rw [← ih]; rfl
  | x :: xs, ys => by
      dsimp only [xorList]
      rw [tseitin_xorList_swap f xs ys, ← tseitin_xorList_xor]

/-- Subgraph double-counting cut-parity lemma: for any `V.Nodup`, `E.Nodup`,
`xorList (subParityAt G E · a) V = xorList a (subCutEdges G E V)`. -/
theorem xor_subParityAt_eq_subCutEdges (G : TseitinGraph) (V : List (Fin G.numV))
    (E : List (Fin G.numE)) (hV : V.Nodup) (a : Assignment G.numE) :
    xorList (fun v => subParityAt G E v a) V = xorList a (subCutEdges G E V) := by
  have h1 : xorList (fun v => subParityAt G E v a) V =
      xorList (fun v => xorList (fun e =>
        if decide ((G.endpoints e).1 = v || (G.endpoints e).2 = v) then a e else false) E) V := by
    congr 1; funext v; exact tseitin_xorList_filter a _ E
  rw [h1, tseitin_xorList_swap]
  have hinner : ∀ (e : Fin G.numE) (vs : List (Fin G.numV)), vs.Nodup →
      xorList (fun v => if decide ((G.endpoints e).1 = v || (G.endpoints e).2 = v) then a e else false) vs =
        if xor (memBool (G.endpoints e).1 vs) (memBool (G.endpoints e).2 vs) then a e else false := by
    intro e vs hvs
    induction vs with
    | nil => rfl
    | cons v rest ih =>
        rw [List.nodup_cons] at hvs
        dsimp only [xorList]; rw [ih hvs.2]
        have hmb1 : memBool (G.endpoints e).1 (v :: rest) =
            (decide ((G.endpoints e).1 = v) || memBool (G.endpoints e).1 rest) := rfl
        have hmb2 : memBool (G.endpoints e).2 (v :: rest) =
            (decide ((G.endpoints e).2 = v) || memBool (G.endpoints e).2 rest) := rfl
        rw [hmb1, hmb2]
        by_cases h1 : (G.endpoints e).1 = v <;> by_cases h2 : (G.endpoints e).2 = v
        · exact False.elim (G.no_self_loop e (h1.trans h2.symm))
        · have hm1v : memBool (G.endpoints e).1 rest = false := memBool_eq_false.mpr (h1 ▸ hvs.1)
          rw [hm1v]
          simp only [h1, h2, decide_true, decide_false, Bool.false_or, Bool.or_false,
            ↓reduceIte]
          cases a e <;> cases memBool (G.endpoints e).2 rest <;> decide
        · have hm2v : memBool (G.endpoints e).2 rest = false := memBool_eq_false.mpr (h2 ▸ hvs.1)
          rw [hm2v]
          simp only [h1, h2, decide_true, decide_false, Bool.true_or, Bool.false_or, Bool.or_true,
            ↓reduceIte]
          cases a e <;> cases memBool (G.endpoints e).1 rest <;> decide
        · simp only [h1, h2, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
            Bool.false_xor]
  have h2 : xorList (fun e => xorList (fun v =>
      if decide ((G.endpoints e).1 = v || (G.endpoints e).2 = v) then a e else false) V) E =
      xorList (fun e =>
        if xor (memBool (G.endpoints e).1 V) (memBool (G.endpoints e).2 V) then a e else false) E := by
    congr 1; funext e; exact hinner e V hV
  rw [h2, ← tseitin_xorList_filter]; rfl

/-- Helper: `xorList` is invariant under `List.Perm`. -/
theorem xorList_perm {α : Type} (f : α → Bool) {xs ys : List α} (hp : xs.Perm ys) :
    xorList f xs = xorList f ys := by
  induction hp with
  | nil => rfl
  | cons a _ ih => dsimp only [xorList]; rw [ih]
  | swap a b rest =>
      dsimp only [xorList]
      cases f a <;> cases f b <;> cases xorList f rest <;> decide
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Helper: `xorList` distributes over `++`. -/
theorem xorList_append {α : Type} (f : α → Bool) (xs ys : List α) :
    xorList f (xs ++ ys) = xor (xorList f xs) (xorList f ys) := by
  induction xs with
  | nil => simp [xorList]
  | cons x rest ih =>
      dsimp only [List.cons_append, xorList]; rw [ih]
      cases f x <;> cases xorList f rest <;> cases xorList f ys <;> decide

/-- Helper: `subParityAt` on `e₀ :: E'` with `a e₀ = false` equals `subParityAt` on `E'`. -/
private theorem subParityAt_cons_false (G : TseitinGraph) (e₀ : Fin G.numE)
    (E' : List (Fin G.numE)) (v : Fin G.numV) (a : Assignment G.numE) (ha0 : a e₀ = false) :
    subParityAt G (e₀ :: E') v a = subParityAt G E' v a := by
  dsimp only [subParityAt, subIncEdges]
  rw [List.filter_cons]
  split_ifs <;> simp [xorList, ha0]

/-- Helper: `subParityAt` on `e₀ :: E'` under `flipEdge a e₀` (when `e₀ ∉ E'`, `a e₀ = false`)
flips the endpoints of `e₀`. -/
private theorem subParityAt_cons_flip (G : TseitinGraph) (e₀ : Fin G.numE)
    (E' : List (Fin G.numE)) (hnot : e₀ ∉ E') (v : Fin G.numV)
    (a : Assignment G.numE) (ha0 : a e₀ = false) :
    subParityAt G (e₀ :: E') v (flipEdge a e₀) =
      xor (decide ((G.endpoints e₀).1 = v || (G.endpoints e₀).2 = v)) (subParityAt G E' v a) := by
  have hrest : subParityAt G E' v (flipEdge a e₀) = subParityAt G E' v a := by
    dsimp only [subParityAt]
    have hcongr : ∀ xs : List (Fin G.numE), e₀ ∉ xs →
        xorList (flipEdge a e₀) xs = xorList a xs := by
      intro xs hnx
      induction xs with
      | nil => rfl
      | cons e r ih =>
          have hne : e ≠ e₀ := fun h => hnx (h ▸ List.mem_cons_self)
          dsimp only [xorList, flipEdge]
          simp only [hne, ↓reduceIte]
          rw [ih (fun hm => hnx (List.mem_cons_of_mem e hm))]
    apply hcongr
    intro hm; exact hnot (List.mem_filter.mp hm).1
  dsimp only [subParityAt, subIncEdges] at hrest ⊢
  rw [List.filter_cons]
  cases hc : decide ((G.endpoints e₀).1 = v || (G.endpoints e₀).2 = v)
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
    exact hrest
  · simp only [↓reduceIte, xorList, flipEdge, ha0, Bool.not_false]
    rw [hrest]

/-- Helper: `subSolCount` is invariant under `List.Perm` of edges `E`. -/
theorem subSolCount_perm_edges (G : TseitinGraph) (V : List (Fin G.numV))
    {E₁ E₂ : List (Fin G.numE)} (hnd₁ : E₁.Nodup) (hnd₂ : E₂.Nodup) (hp : E₁.Perm E₂)
    (b : Fin G.numV → Bool) :
    subSolCount G V E₁ b = subSolCount G V E₂ b := by
  dsimp only [subSolCount]
  apply count_bij _ _ ((assignOn_nodup E₁ hnd₁).filter _) ((assignOn_nodup E₂ hnd₂).filter _)
    id id
  · intro a ha
    obtain ⟨ha_on, ha_sol⟩ := List.mem_filter.mp ha
    refine List.mem_filter.mpr ⟨(mem_assignOn_iff E₂ a).mpr (fun e hne =>
      (mem_assignOn_iff E₁ a).mp ha_on e (fun h1 => hne (hp.subset h1))), ?_⟩
    rw [List.all_eq_true] at ha_sol ⊢
    intro v hv
    have hpar : subParityAt G E₁ v a = subParityAt G E₂ v a :=
      xorList_perm a (hp.filter _)
    dsimp only [id]; rw [← hpar]; exact ha_sol v hv
  · intro a ha
    obtain ⟨ha_on, ha_sol⟩ := List.mem_filter.mp ha
    refine List.mem_filter.mpr ⟨(mem_assignOn_iff E₁ a).mpr (fun e hne =>
      (mem_assignOn_iff E₂ a).mp ha_on e (fun h2 => hne (hp.symm.subset h2))), ?_⟩
    rw [List.all_eq_true] at ha_sol ⊢
    intro v hv
    have hpar : subParityAt G E₁ v a = subParityAt G E₂ v a :=
      xorList_perm a (hp.filter _)
    dsimp only [id]; rw [hpar]; exact ha_sol v hv
  · intro _ _; rfl
  · intro _ _; rfl

/-- Helper: product of `subSolCount` over two disjoint closed subgraphs `(V₁, E₁)` and `(V₂, E₂)`. -/
theorem subSolCount_disjoint_union (G : TseitinGraph)
    (V₁ V₂ : List (Fin G.numV)) (E₁ E₂ : List (Fin G.numE))
    (hE₁ : E₁.Nodup) (hE₂ : E₂.Nodup)
    (hE_disj : ∀ e, e ∈ E₁ → e ∉ E₂)
    (hcl₁ : ∀ e ∈ E₁, (G.endpoints e).1 ∈ V₁ ∧ (G.endpoints e).2 ∈ V₁)
    (hcl₂ : ∀ e ∈ E₂, (G.endpoints e).1 ∈ V₂ ∧ (G.endpoints e).2 ∈ V₂)
    (hV_disj : ∀ v, v ∈ V₁ → v ∉ V₂)
    (b : Fin G.numV → Bool) :
    subSolCount G (V₁ ++ V₂) (E₁ ++ E₂) b =
      subSolCount G V₁ E₁ b * subSolCount G V₂ E₂ b := by
  let S₁ := (assignOn E₁).filter (fun a => V₁.all (fun v => subParityAt G E₁ v a == b v))
  let S₂ := (assignOn E₂).filter (fun a => V₂.all (fun v => subParityAt G E₂ v a == b v))
  let S := (assignOn (E₁ ++ E₂)).filter
    (fun a => (V₁ ++ V₂).all (fun v => subParityAt G (E₁ ++ E₂) v a == b v))
  let prod := S₁.flatMap (fun a₁ => S₂.map (fun a₂ => (a₁, a₂)))
  have hnd₁ : S₁.Nodup := (assignOn_nodup E₁ hE₁).filter _
  have hnd₂ : S₂.Nodup := (assignOn_nodup E₂ hE₂).filter _
  have hE12_nd : (E₁ ++ E₂).Nodup :=
    List.nodup_append.mpr ⟨hE₁, hE₂, fun a ha b hb heq => hE_disj a ha (heq ▸ hb)⟩
  have hndS : S.Nodup := (assignOn_nodup (E₁ ++ E₂) hE12_nd).filter _
  have hndP : prod.Nodup :=
    tseitin_nodup_flatMap S₁ _ hnd₁ (fun _ _ => hnd₂.map (fun _ _ h => by cases h; rfl))
      (fun a₁ _ b₁ _ hne p h1 h2 => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; obtain ⟨_, _, heq⟩ := List.mem_map.mp h2
        cases heq; exact hne rfl)
  have hlenP : prod.length = S₁.length * S₂.length := by
    dsimp only [prod]; rw [tseitin_length_flatMap_eq_sum,
      List.map_congr_left (g := fun _ => S₂.length) (fun _ _ => List.length_map ..),
      tseitin_map_const_sum]
  have hinc_nil : ∀ (E₀ : List (Fin G.numE)) (v : Fin G.numV),
      (∀ e ∈ E₀, (G.endpoints e).1 ≠ v ∧ (G.endpoints e).2 ≠ v) →
      E₀.filter (fun e => decide ((G.endpoints e).1 = v || (G.endpoints e).2 = v)) = [] :=
    fun E₀ v hall => List.filter_eq_nil_iff.mpr (fun e he => by
      obtain ⟨h1, h2⟩ := hall e he; simp [h1, h2])
  have hinc₁ : ∀ v ∈ V₁, subIncEdges G (E₁ ++ E₂) v = subIncEdges G E₁ v := fun v hv => by
    dsimp only [subIncEdges]; rw [List.filter_append,
      hinc_nil E₂ v (fun e he => ⟨fun h => hV_disj v hv (h ▸ (hcl₂ e he).1),
        fun h => hV_disj v hv (h ▸ (hcl₂ e he).2)⟩), List.append_nil]
  have hinc₂ : ∀ v ∈ V₂, subIncEdges G (E₁ ++ E₂) v = subIncEdges G E₂ v := fun v hv => by
    dsimp only [subIncEdges]; rw [List.filter_append,
      hinc_nil E₁ v (fun e he => ⟨fun h => hV_disj _ (h ▸ (hcl₁ e he).1) hv,
        fun h => hV_disj _ (h ▸ (hcl₁ e he).2) hv⟩), List.nil_append]
  have hxor_congr : ∀ (a₁ a₂ : Assignment G.numE) (es : List (Fin G.numE)),
      (∀ e ∈ es, a₁ e = a₂ e) → xorList a₁ es = xorList a₂ es := by
    intro a₁ a₂ es hEq; induction es with
    | nil => rfl
    | cons e r ih =>
        dsimp only [xorList]
        rw [hEq e List.mem_cons_self, ih (fun x hx => hEq x (List.mem_cons_of_mem e hx))]
  let combine : Assignment G.numE × Assignment G.numE → Assignment G.numE :=
    fun p e => if memBool e E₁ then p.1 e else p.2 e
  let splitA : Assignment G.numE → Assignment G.numE × Assignment G.numE :=
    fun a => (fun e => if memBool e E₁ then a e else false,
              fun e => if memBool e E₂ then a e else false)
  have hbij : S.length = prod.length := by
    apply count_bij S prod hndS hndP splitA combine
    · intro a ha
      obtain ⟨_, ha_sol⟩ := List.mem_filter.mp ha
      rw [List.all_append, Bool.and_eq_true_iff, List.all_eq_true, List.all_eq_true] at ha_sol
      refine List.mem_flatMap.mpr ⟨(splitA a).1, List.mem_filter.mpr ⟨?_, ?_⟩,
        List.mem_map.mpr ⟨(splitA a).2, List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩⟩
      · exact (mem_assignOn_iff E₁ _).mpr (fun e hne => by
          dsimp only [splitA]; rw [memBool_eq_false.mpr hne]; rfl)
      · rw [List.all_eq_true]; intro v hv
        have hpar : subParityAt G E₁ v (splitA a).1 = subParityAt G (E₁ ++ E₂) v a := by
          dsimp only [subParityAt]; rw [hinc₁ v hv]
          exact hxor_congr _ _ _ (fun e he => by
            dsimp only [splitA]; rw [memBool_eq_true.mpr (List.mem_filter.mp he).1]; rfl)
        rw [hpar]; exact ha_sol.1 v hv
      · exact (mem_assignOn_iff E₂ _).mpr (fun e hne => by
          dsimp only [splitA]; rw [memBool_eq_false.mpr hne]; rfl)
      · rw [List.all_eq_true]; intro v hv
        have hpar : subParityAt G E₂ v (splitA a).2 = subParityAt G (E₁ ++ E₂) v a := by
          dsimp only [subParityAt]; rw [hinc₂ v hv]
          exact hxor_congr _ _ _ (fun e he => by
            dsimp only [splitA]; rw [memBool_eq_true.mpr (List.mem_filter.mp he).1]; rfl)
        rw [hpar]; exact ha_sol.2 v hv
    · intro p hp
      obtain ⟨a₁, ha₁, hp2⟩ := List.mem_flatMap.mp hp; obtain ⟨a₂, ha₂, rfl⟩ := List.mem_map.mp hp2
      obtain ⟨_, h1_sol⟩ := List.mem_filter.mp ha₁; obtain ⟨h2_on, h2_sol⟩ := List.mem_filter.mp ha₂
      rw [List.all_eq_true] at h1_sol h2_sol
      refine List.mem_filter.mpr ⟨(mem_assignOn_iff (E₁ ++ E₂) _).mpr (fun e hne => by
        dsimp only [combine]; rw [memBool_eq_false.mpr (fun h => hne (List.mem_append_left _ h))]
        exact (mem_assignOn_iff E₂ a₂).mp h2_on e (fun h => hne (List.mem_append_right _ h))), ?_⟩
      rw [List.all_append, Bool.and_eq_true_iff, List.all_eq_true, List.all_eq_true]
      refine ⟨fun v hv => ?_, fun v hv => ?_⟩
      · have hpar : subParityAt G (E₁ ++ E₂) v (combine (a₁, a₂)) = subParityAt G E₁ v a₁ := by
          dsimp only [subParityAt]; rw [hinc₁ v hv]
          exact hxor_congr _ _ _ (fun e he => by
            dsimp only [combine]; rw [memBool_eq_true.mpr (List.mem_filter.mp he).1]; rfl)
        rw [hpar]; exact h1_sol v hv
      · have hpar : subParityAt G (E₁ ++ E₂) v (combine (a₁, a₂)) = subParityAt G E₂ v a₂ := by
          dsimp only [subParityAt]; rw [hinc₂ v hv]
          exact hxor_congr _ _ _ (fun e he => by
            dsimp only [combine]
            rw [memBool_eq_false.mpr (fun h1 => hE_disj e h1 (List.mem_filter.mp he).1)]; rfl)
        rw [hpar]; exact h2_sol v hv
    · intro a ha; have ha_on := (List.mem_filter.mp ha).1
      funext e; dsimp only [combine, splitA]
      by_cases h1 : e ∈ E₁
      · rw [memBool_eq_true.mpr h1]; rfl
      · rw [memBool_eq_false.mpr h1]
        by_cases h2 : e ∈ E₂
        · rw [memBool_eq_true.mpr h2]; rfl
        · rw [memBool_eq_false.mpr h2]; symm
          exact (mem_assignOn_iff (E₁ ++ E₂) a).mp ha_on e (fun hm => by
            rcases List.mem_append.mp hm with h | h <;> contradiction)
    · intro p hp
      obtain ⟨a₁, ha₁, hp2⟩ := List.mem_flatMap.mp hp; obtain ⟨a₂, ha₂, rfl⟩ := List.mem_map.mp hp2
      apply Prod.ext <;> (funext e; dsimp only [splitA, combine])
      · by_cases h1 : e ∈ E₁
        · rw [memBool_eq_true.mpr h1]; rfl
        · rw [memBool_eq_false.mpr h1]; symm
          exact (mem_assignOn_iff E₁ a₁).mp (List.mem_filter.mp ha₁).1 e h1
      · by_cases h2 : e ∈ E₂
        · rw [memBool_eq_true.mpr h2, memBool_eq_false.mpr (fun h1 => hE_disj e h1 h2)]; rfl
        · rw [memBool_eq_false.mpr h2]; symm
          exact (mem_assignOn_iff E₂ a₂).mp (List.mem_filter.mp ha₂).1 e h2
  change S.length = S₁.length * S₂.length; rw [hbij, hlenP]

/-- Flipping a single entry `u` in `b` toggles `xorList b vs` iff `u ∈ vs` (for `vs.Nodup`). -/
private theorem xorList_flip_one {α : Type} [DecidableEq α] (u : α) (b : α → Bool) :
    ∀ (vs : List α), vs.Nodup →
      xorList (fun v => xor (decide (u = v)) (b v)) vs = xor (memBool u vs) (xorList b vs)
  | [], _ => rfl
  | x :: r, hnd => by
      rw [List.nodup_cons] at hnd
      dsimp only [xorList]
      rw [xorList_flip_one u b r hnd.2]
      have hmb : memBool u (x :: r) = (decide (u = x) || memBool u r) := rfl
      rw [hmb]
      by_cases hux : u = x
      · have hnr : memBool u r = false := memBool_eq_false.mpr (hux ▸ hnd.1)
        rw [hnr]
        simp only [hux, decide_true, Bool.true_or]
        cases b x <;> cases xorList b r <;> decide
      · simp only [hux, decide_false, Bool.false_or, Bool.false_xor]
        cases b x <;> cases memBool u r <;> cases xorList b r <;> decide

/-- Flipping two distinct entries `u ≠ w` in `b` toggles `xorList b vs` by `memBool u vs ^^ memBool w vs`. -/
private theorem xorList_flip_two {α : Type} [DecidableEq α] {u w : α} (hne : u ≠ w) (b : α → Bool)
    (vs : List α) (hnd : vs.Nodup) :
    xorList (fun v => xor (decide (u = v || w = v)) (b v)) vs =
      xor (xor (memBool u vs) (memBool w vs)) (xorList b vs) := by
  have heq : (fun v => xor (decide (u = v || w = v)) (b v)) =
      (fun v => xor (decide (u = v)) (xor (decide (w = v)) (b v))) := by
    funext v
    by_cases h1 : u = v <;> by_cases h2 : w = v
    · exact False.elim (hne (h1.trans h2.symm))
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  rw [heq, xorList_flip_one u _ vs hnd, xorList_flip_one w b vs hnd]
  cases memBool u vs <;> cases memBool w vs <;> cases xorList b vs <;> decide

private theorem list_filter_split_perm {α : Type} (l : List α) (p : α → Bool) :
    l.Perm (l.filter p ++ l.filter (fun x => !p x)) := by
  induction l with
  | nil => exact List.Perm.nil
  | cons x xs ih =>
      rw [List.filter_cons, List.filter_cons]
      cases p x
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
        exact List.Perm.trans (List.Perm.cons x ih) List.perm_middle.symm
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        exact List.Perm.cons x ih

private theorem list_all_congr_eq {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = q x) : l.all p = l.all q :=
  Bool.eq_iff_iff.mpr (by
    rw [List.all_eq_true, List.all_eq_true]
    exact ⟨fun hp x hx => h x hx ▸ hp x hx, fun hq x hx => (h x hx).symm ▸ hq x hx⟩)

private theorem subSolCount_perm_vertices (G : TseitinGraph) {V₁ V₂ : List (Fin G.numV)}
    (hp : V₁.Perm V₂) (E : List (Fin G.numE)) (b : Fin G.numV → Bool) :
    subSolCount G V₁ E b = subSolCount G V₂ E b := by
  dsimp only [subSolCount]; congr 1; apply List.filter_congr; intro a _
  exact Bool.eq_iff_iff.mpr (by
    rw [List.all_eq_true, List.all_eq_true]
    exact ⟨fun h v hv => h v (hp.symm.subset hv), fun h v hv => h v (hp.subset hv)⟩)

private theorem subSolCount_cons_split (G : TseitinGraph) (V : List (Fin G.numV))
    (e₀ : Fin G.numE) (E' : List (Fin G.numE)) (he0_nin : e₀ ∉ E') (b : Fin G.numV → Bool) :
    subSolCount G V (e₀ :: E') b =
      subSolCount G V E' b +
      subSolCount G V E' (fun v => xor (decide ((G.endpoints e₀).1 = v || (G.endpoints e₀).2 = v)) (b v)) := by
  dsimp only [subSolCount, assignOn]
  rw [List.filter_append, List.length_append, List.filter_map, List.length_map]
  congr 1
  · congr 1; apply List.filter_congr; intro a ha
    have ha0 : a e₀ = false := (mem_assignOn_iff E' a).mp ha e₀ he0_nin
    exact list_all_congr_eq V _ _ (fun v _ => by rw [subParityAt_cons_false G e₀ E' v a ha0])
  · congr 1; apply List.filter_congr; intro a ha
    have ha0 : a e₀ = false := (mem_assignOn_iff E' a).mp ha e₀ he0_nin
    dsimp only [Function.comp_def]
    exact list_all_congr_eq V _ _ (fun v _ => by
      rw [subParityAt_cons_flip G e₀ E' he0_nin v a ha0]
      cases decide ((G.endpoints e₀).1 = v || (G.endpoints e₀).2 = v) <;>
        cases subParityAt G E' v a <;> cases b v <;> decide)

/-- **Fact 4.10(1)-(2) (`subSolCount_connected`):**
On any connected closed subgraph `(V, E)` (`V ≠ []`, `V.Nodup`, `E.Nodup`):
1. `V.length - 1 ≤ E.length`, and
2. `subSolCount G V E b = if xorList b V then 0 else 2 ^ (E.length + 1 - V.length)`.
Proved constructively by strong induction on `E.length` (splitting on whether the head edge `e₀`
is a bridge or non-bridge). -/
theorem subSolCount_connected (G : TseitinGraph) :
    ∀ (m : Nat) (V : List (Fin G.numV)) (E : List (Fin G.numE)) (b : Fin G.numV → Bool),
      E.length = m → V.Nodup → E.Nodup → V ≠ [] →
      (∀ e ∈ E, (G.endpoints e).1 ∈ V ∧ (G.endpoints e).2 ∈ V) →
      (∀ u ∈ V, ∀ v ∈ V, SubWalk G E u v) →
      V.length - 1 ≤ E.length ∧
      subSolCount G V E b = if xorList b V then 0 else 2 ^ (E.length + 1 - V.length) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro V E b hm hVnd hEnd hVne hcl hconn
    cases E with
    | nil =>
        rcases V with _ | ⟨v₀, rest⟩
        · exact False.elim (hVne rfl)
        · cases rest with
          | nil =>
              refine ⟨by simp, ?_⟩
              by_cases hv : b v₀ = true <;>
                simp [subSolCount, assignOn, subParityAt, subIncEdges, xorList, hv]
          | cons v₁ _ =>
              exfalso
              have hw := hconn v₀ List.mem_cons_self v₁ (List.mem_cons_of_mem v₀ List.mem_cons_self)
              cases hw with
              | nil =>
                  rw [List.nodup_cons] at hVnd
                  exact hVnd.1 List.mem_cons_self
              | step _ heE => cases heE
    | cons e₀ E' =>
        rw [List.nodup_cons] at hEnd
        obtain ⟨he0_nin, hE'nd⟩ := hEnd
        obtain ⟨huV, hwV⟩ := hcl e₀ List.mem_cons_self
        let u := (G.endpoints e₀).1
        let w := (G.endpoints e₀).2
        have huw_ne : u ≠ w := G.no_self_loop e₀
        have hcl' : ∀ e ∈ E', (G.endpoints e).1 ∈ V ∧ (G.endpoints e).2 ∈ V :=
          fun e he => hcl e (List.mem_cons_of_mem e₀ he)
        by_cases hbridge : SubWalk G E' u w
        · -- Case A: `e₀` is NOT a bridge, so `(V, E')` remains connected!
          have hconn' : ∀ x ∈ V, ∀ y ∈ V, SubWalk G E' x y := by
            intro x hx y hy
            suffices hgen : ∀ a d, SubWalk G (e₀ :: E') a d → SubWalk G E' a d from
              hgen x y (hconn x hx y hy)
            intro a d hwalk
            induction hwalk with
            | nil z => exact .nil z
            | @step a c d e heE he _ ihw =>
                rcases List.mem_cons.mp heE with rfl | he'
                · rcases he with h1 | h2
                  · have ha : a = u := (congrArg Prod.fst h1).symm
                    have hc : c = w := (congrArg Prod.snd h1).symm
                    subst ha; subst hc; exact subWalk_trans hbridge ihw
                  · have hc : c = u := (congrArg Prod.fst h2).symm
                    have ha : a = w := (congrArg Prod.snd h2).symm
                    subst ha; subst hc; exact subWalk_trans (subWalk_symm hbridge) ihw
                · exact .step e he' he ihw
          let bFlip : Fin G.numV → Bool :=
            fun v => xor (decide (u = v || w = v)) (b v)
          have hxor_flip : xorList bFlip V = xorList b V := by
            dsimp only [bFlip]
            rw [xorList_flip_two huw_ne b V hVnd, memBool_eq_true.mpr huV, memBool_eq_true.mpr hwV]
            simp
          have hm' : E'.length < m := by simp only [List.length_cons] at hm; omega
          obtain ⟨hlen', hcnt0⟩ := ih E'.length hm' V E' b rfl hVnd hE'nd hVne hcl' hconn'
          obtain ⟨_, hcnt1⟩ := ih E'.length hm' V E' bFlip rfl hVnd hE'nd hVne hcl' hconn'
          have hsplit := subSolCount_cons_split G V e₀ E' he0_nin b
          refine ⟨by simp only [List.length_cons]; omega, ?_⟩
          rw [hsplit, hcnt0, hcnt1, hxor_flip]
          cases xorList b V
          · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
            have hVpos : 1 ≤ V.length := List.length_pos_of_mem huV
            have hexp : E'.length + 1 + 1 - V.length = (E'.length + 1 - V.length) + 1 := by omega
            rw [hexp, Nat.pow_succ, Nat.mul_two]
          · rfl
        · -- Case B: `e₀` IS a bridge! Split `V` into `V₁ = comp(u)` and `V₂ = comp(w)` in `E'`.
          let C₁ := subCompOf G E' u
          let V₁ := V.filter (fun v => memBool v C₁)
          let V₂ := V.filter (fun v => !memBool v C₁)
          let E₁ := E'.filter (fun e => memBool (G.endpoints e).1 C₁)
          let E₂ := E'.filter (fun e => !memBool (G.endpoints e).1 C₁)
          have hreach_or : ∀ x ∈ V, SubWalk G E' u x ∨ SubWalk G E' w x := by
            intro x hx
            have hwalk := hconn u huV x hx
            suffices hgen : ∀ a c, SubWalk G (e₀ :: E') a c →
                (SubWalk G E' u a ∨ SubWalk G E' w a) → (SubWalk G E' u c ∨ SubWalk G E' w c) from
              hgen u x hwalk (Or.inl (.nil u))
            intro a c hw
            induction hw with
            | nil _ => exact id
            | @step p q r e heE he _ ihw =>
                intro hp; apply ihw
                rcases List.mem_cons.mp heE with rfl | he'
                · rcases he with h1 | h2
                  · have hq : q = w := (congrArg Prod.snd h1).symm
                    exact Or.inr (hq ▸ (SubWalk.nil w : SubWalk G E' w w))
                  · have hq : q = u := (congrArg Prod.fst h2).symm
                    exact Or.inl (hq ▸ (SubWalk.nil u : SubWalk G E' u u))
                · rcases hp with hpu | hpw
                  · exact Or.inl (subWalk_trans hpu (.step e he' he (.nil q)))
                  · exact Or.inr (subWalk_trans hpw (.step e he' he (.nil q)))
          have hmemV₁ : ∀ v, v ∈ V₁ ↔ v ∈ V ∧ SubWalk G E' u v := fun v => by
            dsimp only [V₁, C₁]; rw [List.mem_filter, memBool_eq_true, mem_subCompOf_iff]
          have hmemV₂ : ∀ v, v ∈ V₂ ↔ v ∈ V ∧ ¬ SubWalk G E' u v := fun v => by
            dsimp only [V₂, C₁]; rw [List.mem_filter, Bool.not_eq_true', memBool_eq_false, mem_subCompOf_iff]
          have huV₁ : u ∈ V₁ := (hmemV₁ u).mpr ⟨huV, .nil u⟩
          have hwV₂ : w ∈ V₂ := (hmemV₂ w).mpr ⟨hwV, hbridge⟩
          have hV₁ne : V₁ ≠ [] := fun h => by rw [h] at huV₁; cases huV₁
          have hV₂ne : V₂ ≠ [] := fun h => by rw [h] at hwV₂; cases hwV₂
          have hV₁nd : V₁.Nodup := hVnd.filter _; have hV₂nd : V₂.Nodup := hVnd.filter _
          have hE₁nd : E₁.Nodup := hE'nd.filter _; have hE₂nd : E₂.Nodup := hE'nd.filter _
          have hV_perm : V.Perm (V₁ ++ V₂) := list_filter_split_perm V (fun v => memBool v C₁)
          have hE'_perm : E'.Perm (E₁ ++ E₂) :=
            list_filter_split_perm E' (fun e => memBool (G.endpoints e).1 C₁)
          have hcut_E' : ∀ e ∈ E',
              (SubWalk G E' u (G.endpoints e).1 ↔ SubWalk G E' u (G.endpoints e).2) := fun e he =>
            ⟨fun h1 => subWalk_trans h1 (.step e he (Or.inl rfl) (.nil _)),
             fun h2 => subWalk_trans h2 (.step e he (Or.inr rfl) (.nil _))⟩
          have hcl₁ : ∀ e ∈ E₁, (G.endpoints e).1 ∈ V₁ ∧ (G.endpoints e).2 ∈ V₁ := fun e he => by
            obtain ⟨he', hm1⟩ := List.mem_filter.mp he
            have hw1 := (mem_subCompOf_iff G E' u _).mp (memBool_eq_true.mp hm1)
            obtain ⟨hv1, hv2⟩ := hcl' e he'
            exact ⟨(hmemV₁ _).mpr ⟨hv1, hw1⟩, (hmemV₁ _).mpr ⟨hv2, (hcut_E' e he').mp hw1⟩⟩
          have hcl₂ : ∀ e ∈ E₂, (G.endpoints e).1 ∈ V₂ ∧ (G.endpoints e).2 ∈ V₂ := fun e he => by
            obtain ⟨he', hm1⟩ := List.mem_filter.mp he
            have hnw1 : ¬ SubWalk G E' u (G.endpoints e).1 := fun h => by
              have ht := memBool_eq_true.mpr ((mem_subCompOf_iff G E' u _).mpr h); rw [ht] at hm1; cases hm1
            obtain ⟨hv1, hv2⟩ := hcl' e he'
            exact ⟨(hmemV₂ _).mpr ⟨hv1, hnw1⟩, (hmemV₂ _).mpr ⟨hv2, fun h => hnw1 ((hcut_E' e he').mpr h)⟩⟩
          have hwalk_lift : ∀ (x y : Fin G.numV), SubWalk G E' x y →
              (SubWalk G E' u x → SubWalk G E₁ x y) ∧ (¬ SubWalk G E' u x → SubWalk G E₂ x y) := by
            intro x y hxy; induction hxy with
            | nil z => exact ⟨fun _ => .nil z, fun _ => .nil z⟩
            | @step p q r e he' he _ ihw =>
                have hpq : SubWalk G E' u p ↔ SubWalk G E' u q := by
                  rcases he with h1 | h2
                  · rw [show p = (G.endpoints e).1 by rw [h1], show q = (G.endpoints e).2 by rw [h1]]
                    exact hcut_E' e he'
                  · rw [show q = (G.endpoints e).1 by rw [h2], show p = (G.endpoints e).2 by rw [h2]]
                    exact (hcut_E' e he').symm
                have he1_iff : SubWalk G E' u (G.endpoints e).1 ↔ SubWalk G E' u p := by
                  rcases he with h1 | h2
                  · rw [h1]
                  · rw [h2]; exact hpq.symm
                exact ⟨fun hup => .step e (List.mem_filter.mpr ⟨he', memBool_eq_true.mpr
                          ((mem_subCompOf_iff G E' u _).mpr (he1_iff.mpr hup))⟩) he (ihw.1 (hpq.mp hup)),
                       fun hnup => .step e (List.mem_filter.mpr ⟨he', by
                          rw [memBool_eq_false.mpr
                            (fun hm => hnup (he1_iff.mp ((mem_subCompOf_iff G E' u _).mp hm)))]; rfl⟩)
                          he (ihw.2 (fun h => hnup (hpq.mpr h)))⟩
          have hconn₁ : ∀ x ∈ V₁, ∀ y ∈ V₁, SubWalk G E₁ x y := fun x hx y hy =>
            (hwalk_lift x y (subWalk_trans (subWalk_symm ((hmemV₁ x).mp hx).2)
              ((hmemV₁ y).mp hy).2)).1 ((hmemV₁ x).mp hx).2
          have hconn₂ : ∀ x ∈ V₂, ∀ y ∈ V₂, SubWalk G E₂ x y := fun x hx y hy => by
            obtain ⟨hxV, hnux⟩ := (hmemV₂ x).mp hx; obtain ⟨hyV, hnuy⟩ := (hmemV₂ y).mp hy
            exact (hwalk_lift x y (subWalk_trans (subWalk_symm ((hreach_or x hxV).resolve_left hnux))
              ((hreach_or y hyV).resolve_left hnuy))).2 hnux
          have hE_lt : E₁.length < m ∧ E₂.length < m := by
            have h1 := hE'_perm.length_eq; rw [List.length_append] at h1
            simp only [List.length_cons] at hm; omega
          let bFlip : Fin G.numV → Bool := fun v => xor (decide (u = v || w = v)) (b v)
          have hsub_eq : ∀ f : Fin G.numV → Bool,
              subSolCount G V E' f = subSolCount G V₁ E₁ f * subSolCount G V₂ E₂ f := fun f => by
            have hE_disj : ∀ e, e ∈ E₁ → e ∉ E₂ := fun e h1 h2 => by
              have m1 := (List.mem_filter.mp h1).2; have m2 := (List.mem_filter.mp h2).2
              rw [m1] at m2; cases m2
            have hV_disj : ∀ v, v ∈ V₁ → v ∉ V₂ := fun v h1 h2 => by
              have m1 := (List.mem_filter.mp h1).2; have m2 := (List.mem_filter.mp h2).2
              rw [m1] at m2; cases m2
            have hE12_nd : (E₁ ++ E₂).Nodup :=
              List.nodup_append.mpr ⟨hE₁nd, hE₂nd, fun a ha b hb heq => hE_disj a ha (heq ▸ hb)⟩
            rw [subSolCount_perm_vertices G hV_perm E' f,
              subSolCount_perm_edges G (V₁ ++ V₂) hE'nd hE12_nd hE'_perm f,
              subSolCount_disjoint_union G V₁ V₂ E₁ E₂ hE₁nd hE₂nd hE_disj hcl₁ hcl₂ hV_disj f]
          obtain ⟨hL1, hC1_0⟩ := ih E₁.length hE_lt.1 V₁ E₁ b rfl hV₁nd hE₁nd hV₁ne hcl₁ hconn₁
          obtain ⟨hL2, hC2_0⟩ := ih E₂.length hE_lt.2 V₂ E₂ b rfl hV₂nd hE₂nd hV₂ne hcl₂ hconn₂
          obtain ⟨_, hC1_1⟩ := ih E₁.length hE_lt.1 V₁ E₁ bFlip rfl hV₁nd hE₁nd hV₁ne hcl₁ hconn₁
          obtain ⟨_, hC2_1⟩ := ih E₂.length hE_lt.2 V₂ E₂ bFlip rfl hV₂nd hE₂nd hV₂ne hcl₂ hconn₂
          have hVlen : V.length = V₁.length + V₂.length := by
            have := hV_perm.length_eq; rwa [List.length_append] at this
          have hElen : E'.length = E₁.length + E₂.length := by
            have := hE'_perm.length_eq; rwa [List.length_append] at this
          have hV₁pos : 1 ≤ V₁.length := List.length_pos_of_mem huV₁
          have hV₂pos : 1 ≤ V₂.length := List.length_pos_of_mem hwV₂
          have hxor_f1 : xorList bFlip V₁ = !(xorList b V₁) := by
            dsimp only [bFlip]
            rw [xorList_flip_two huw_ne b V₁ hV₁nd, memBool_eq_true.mpr huV₁,
              memBool_eq_false.mpr (fun hm => hbridge ((hmemV₁ w).mp hm).2)]
            cases xorList b V₁ <;> decide
          have hxor_f2 : xorList bFlip V₂ = !(xorList b V₂) := by
            dsimp only [bFlip]
            rw [xorList_flip_two huw_ne b V₂ hV₂nd,
              memBool_eq_false.mpr (fun hm => ((hmemV₂ u).mp hm).2 (.nil u)),
              memBool_eq_true.mpr hwV₂]
            cases xorList b V₂ <;> decide
          refine ⟨by simp only [List.length_cons]; omega, ?_⟩
          rw [subSolCount_cons_split G V e₀ E' he0_nin b, hsub_eq b, hsub_eq bFlip,
            hC1_0, hC2_0, hC1_1, hC2_1, hxor_f1, hxor_f2, xorList_perm b hV_perm, xorList_append]
          have hexp : (E₁.length + 1 - V₁.length) + (E₂.length + 1 - V₂.length) =
              (e₀ :: E').length + 1 - V.length := by simp only [List.length_cons]; omega
          cases xorList b V₁ <;> cases xorList b V₂ <;>
            simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add] <;>
            rw [← Nat.pow_add, hexp]


/-! ### Component Decomposition Formula, `k`-Subsets, & Proposition 4.11 -/

/-- Structural properties of `subAllComps G E`: duplicate-free partition of `List.finRange G.numV`
into nonempty, pairwise-disjoint, connected closed components. -/
theorem subAllComps_props (G : TseitinGraph) (E : List (Fin G.numE)) :
    (subAllComps G E).Nodup ∧
    (∀ V ∈ subAllComps G E,
      V.Nodup ∧ V ≠ [] ∧ (∀ u ∈ V, ∀ v ∈ V, SubWalk G E u v) ∧ subCutEdges G E V = []) ∧
    (∀ V₁ ∈ subAllComps G E, ∀ V₂ ∈ subAllComps G E, V₁ ≠ V₂ → ∀ v, v ∈ V₁ → v ∉ V₂) ∧
    (∀ v : Fin G.numV, subCompOf G E v ∈ subAllComps G E ∧ v ∈ subCompOf G E v) ∧
    ((subAllComps G E).flatten).Perm (List.finRange G.numV) := by
  have hnd : (subAllComps G E).Nodup := nodup_dedupLits _
  have hmem_comp : ∀ v : Fin G.numV, subCompOf G E v ∈ subAllComps G E ∧ v ∈ subCompOf G E v := by
    intro v
    exact ⟨mem_dedupLits.mpr (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩),
           (mem_subCompOf_iff G E v v).mpr (.nil v)⟩
  have hprops : ∀ V ∈ subAllComps G E,
      V.Nodup ∧ V ≠ [] ∧ (∀ u ∈ V, ∀ v ∈ V, SubWalk G E u v) ∧ subCutEdges G E V = [] := by
    intro V hV
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp (mem_dedupLits.mp hV)
    refine ⟨subCompOf_nodup G E w, ?_, ?_, subCutEdges_subCompOf_nil G E w⟩
    · intro hnil
      have hw := (hmem_comp w).2; rw [hnil] at hw; cases hw
    · intro u hu v hv
      exact subWalk_trans (subWalk_symm ((mem_subCompOf_iff G E w u).mp hu))
        ((mem_subCompOf_iff G E w v).mp hv)
  have hdisj : ∀ V₁ ∈ subAllComps G E, ∀ V₂ ∈ subAllComps G E,
      V₁ ≠ V₂ → ∀ v, v ∈ V₁ → v ∉ V₂ := by
    intro V₁ hV₁ V₂ hV₂ hne v hv₁ hv₂
    obtain ⟨w₁, _, rfl⟩ := List.mem_map.mp (mem_dedupLits.mp hV₁)
    obtain ⟨w₂, _, rfl⟩ := List.mem_map.mp (mem_dedupLits.mp hV₂)
    have hw : SubWalk G E w₁ w₂ :=
      subWalk_trans ((mem_subCompOf_iff G E w₁ v).mp hv₁)
        (subWalk_symm ((mem_subCompOf_iff G E w₂ v).mp hv₂))
    exact hne ((subCompOf_eq_iff G E w₁ w₂).mpr hw)
  have hflat_nd : ((subAllComps G E).flatten).Nodup := by
    have hgen : ∀ (Cs : List (List (Fin G.numV))), Cs.Nodup →
        (∀ V ∈ Cs, V.Nodup) →
        (∀ V₁ ∈ Cs, ∀ V₂ ∈ Cs, V₁ ≠ V₂ → ∀ v, v ∈ V₁ → v ∉ V₂) →
        Cs.flatten.Nodup := by
      intro Cs hCnd hVnd hCd
      induction Cs with
      | nil => exact List.nodup_nil
      | cons V rest ih =>
          rw [List.nodup_cons] at hCnd
          rw [List.flatten_cons, List.nodup_append]
          refine ⟨hVnd V List.mem_cons_self,
            ih hCnd.2 (fun W hW => hVnd W (List.mem_cons_of_mem V hW))
              (fun W₁ h1 W₂ h2 => hCd W₁ (List.mem_cons_of_mem V h1) W₂ (List.mem_cons_of_mem V h2)),
            fun a ha b hb heq => ?_⟩
          subst heq
          obtain ⟨W, hW, haW⟩ := List.mem_flatten.mp hb
          have hne : V ≠ W := fun h => hCnd.1 (h ▸ hW)
          exact hCd V List.mem_cons_self W (List.mem_cons_of_mem V hW) hne a ha haW
    exact hgen (subAllComps G E) hnd (fun V hV => (hprops V hV).1) hdisj
  have hperm : ((subAllComps G E).flatten).Perm (List.finRange G.numV) := by
    rw [List.perm_ext_iff_of_nodup hflat_nd (List.nodup_finRange G.numV)]
    intro v
    exact ⟨fun _ => List.mem_finRange v,
           fun _ => List.mem_flatten.mpr ⟨subCompOf G E v, (hmem_comp v).1, (hmem_comp v).2⟩⟩
  exact ⟨hnd, hprops, hdisj, hmem_comp, hperm⟩

/-- General component-decomposition solution formula: for any `E.Nodup`,
`G.numV - (subAllComps G E).length ≤ E.length` and
`subSolCount G (List.finRange G.numV) E b =
  if (subAllComps G E).all (fun V => !xorList b V) then
    2 ^ (E.length + (subAllComps G E).length - G.numV)
  else 0`. -/
theorem subSolCount_decomp (G : TseitinGraph) (E : List (Fin G.numE)) (hE : E.Nodup)
    (b : Fin G.numV → Bool) :
    G.numV - (subAllComps G E).length ≤ E.length ∧
    subSolCount G (List.finRange G.numV) E b =
      if (subAllComps G E).all (fun V => !xorList b V) then
        2 ^ (E.length + (subAllComps G E).length - G.numV)
      else 0 := by
  obtain ⟨hCnd, hCprops, hCdisj, _, hCperm⟩ := subAllComps_props G E
  have hrec : ∀ (Cs : List (List (Fin G.numV))) (Es : List (Fin G.numE)),
      Cs.Nodup → Es.Nodup →
      (∀ V ∈ Cs, V.Nodup ∧ V ≠ [] ∧ (∀ u ∈ V, ∀ v ∈ V, SubWalk G Es u v) ∧ subCutEdges G Es V = []) →
      (∀ V₁ ∈ Cs, ∀ V₂ ∈ Cs, V₁ ≠ V₂ → ∀ v, v ∈ V₁ → v ∉ V₂) →
      (∀ e ∈ Es, (G.endpoints e).1 ∈ Cs.flatten ∧ (G.endpoints e).2 ∈ Cs.flatten) →
      Cs.flatten.length - Cs.length ≤ Es.length ∧
      subSolCount G Cs.flatten Es b =
        if Cs.all (fun V => !xorList b V) then
          2 ^ (Es.length + Cs.length - Cs.flatten.length)
        else 0 := by
    intro Cs
    induction Cs with
    | nil =>
        intro Es _ _ _ _ hcl
        cases Es with
        | nil => simp [subSolCount, assignOn]
        | cons e _ =>
            have := (hcl e List.mem_cons_self).1; cases this
    | cons V rest ih =>
        intro Es hCsnd hEsnd hprops hdisj hcl
        rw [List.nodup_cons] at hCsnd
        obtain ⟨hVnd, hVne, hVconn, hVcut⟩ := hprops V List.mem_cons_self
        let E₁ := Es.filter (fun e => memBool (G.endpoints e).1 V)
        let E₂ := Es.filter (fun e => !memBool (G.endpoints e).1 V)
        have hE₁nd : E₁.Nodup := hEsnd.filter _
        have hE₂nd : E₂.Nodup := hEsnd.filter _
        have hE_perm : Es.Perm (E₁ ++ E₂) :=
          list_filter_split_perm Es (fun e => memBool (G.endpoints e).1 V)
        have hcut_iff : ∀ e ∈ Es, (G.endpoints e).1 ∈ V ↔ (G.endpoints e).2 ∈ V := by
          intro e he
          have hxf : xor (memBool (G.endpoints e).1 V) (memBool (G.endpoints e).2 V) = false := by
            cases hx : xor (memBool (G.endpoints e).1 V) (memBool (G.endpoints e).2 V)
            · rfl
            · exfalso; have hm : e ∈ subCutEdges G Es V := List.mem_filter.mpr ⟨he, hx⟩
              rw [hVcut] at hm; cases hm
          rw [← memBool_eq_true, ← memBool_eq_true]
          cases h1 : memBool (G.endpoints e).1 V <;> cases h2 : memBool (G.endpoints e).2 V <;>
            simp [h1, h2] at hxf ⊢
        have hcl₁ : ∀ e ∈ E₁, (G.endpoints e).1 ∈ V ∧ (G.endpoints e).2 ∈ V := fun e he => by
          obtain ⟨heEs, hm1⟩ := List.mem_filter.mp he
          have h1 := memBool_eq_true.mp hm1; exact ⟨h1, (hcut_iff e heEs).mp h1⟩
        have hcl₂ : ∀ e ∈ E₂, (G.endpoints e).1 ∈ rest.flatten ∧ (G.endpoints e).2 ∈ rest.flatten := fun e he => by
          obtain ⟨heEs, hnm1⟩ := List.mem_filter.mp he
          have h1not : (G.endpoints e).1 ∉ V :=
            memBool_eq_false.mp (by cases h : memBool (G.endpoints e).1 V <;> simp [h] at hnm1 ⊢)
          have h2not : (G.endpoints e).2 ∉ V := fun h => h1not ((hcut_iff e heEs).mpr h)
          obtain ⟨ha, hb⟩ := hcl e heEs
          rw [List.flatten_cons, List.mem_append] at ha hb
          exact ⟨ha.resolve_left h1not, hb.resolve_left h2not⟩
        have hE_disj : ∀ e, e ∈ E₁ → e ∉ E₂ := fun e h1 h2 => by
          have m1 := (List.mem_filter.mp h1).2; have m2 := (List.mem_filter.mp h2).2
          rw [m1] at m2; cases m2
        have hV_disj : ∀ v, v ∈ V → v ∉ rest.flatten := fun v hv hr => by
          obtain ⟨W, hW, hvW⟩ := List.mem_flatten.mp hr
          exact hdisj V List.mem_cons_self W (List.mem_cons_of_mem V hW)
            (fun h => hCsnd.1 (h ▸ hW)) v hv hvW
        have hwalk_split : ∀ (a d : Fin G.numV), SubWalk G Es a d →
            (a ∈ V → SubWalk G E₁ a d) ∧ (a ∉ V → SubWalk G E₂ a d) := by
          intro a d hw; induction hw with
          | nil z => exact ⟨fun _ => .nil z, fun _ => .nil z⟩
          | @step p q r e heEs he _ ihw =>
              have hiff : p ∈ V ↔ q ∈ V := by
                rcases he with h1 | h2
                · rw [show p = (G.endpoints e).1 by rw [h1], show q = (G.endpoints e).2 by rw [h1]]
                  exact hcut_iff e heEs
                · rw [show q = (G.endpoints e).1 by rw [h2], show p = (G.endpoints e).2 by rw [h2]]
                  exact (hcut_iff e heEs).symm
              have he1_iff : (G.endpoints e).1 ∈ V ↔ p ∈ V := by
                rcases he with h1 | h2
                · rw [h1]
                · rw [h2]; exact hiff.symm
              exact ⟨fun hp => .step e (List.mem_filter.mpr ⟨heEs, memBool_eq_true.mpr (he1_iff.mpr hp)⟩)
                       he (ihw.1 (hiff.mp hp)),
                     fun hnp => .step e (List.mem_filter.mpr ⟨heEs, by
                       rw [memBool_eq_false.mpr (fun h => hnp (he1_iff.mp h))]; rfl⟩)
                       he (ihw.2 (fun h => hnp (hiff.mpr h)))⟩
        have hVconn₁ : ∀ u ∈ V, ∀ v ∈ V, SubWalk G E₁ u v := fun u hu v hv =>
          (hwalk_split u v (hVconn u hu v hv)).1 hu
        have hrest_props : ∀ W ∈ rest, W.Nodup ∧ W ≠ [] ∧
            (∀ u ∈ W, ∀ v ∈ W, SubWalk G E₂ u v) ∧ subCutEdges G E₂ W = [] := by
          intro W hW
          obtain ⟨hWnd, hWne, hWconn, hWcut⟩ := hprops W (List.mem_cons_of_mem V hW)
          refine ⟨hWnd, hWne, fun u hu v hv => (hwalk_split u v (hWconn u hu v hv)).2
            (fun huV => hV_disj u huV (List.mem_flatten.mpr ⟨W, hW, hu⟩)), ?_⟩
          exact List.filter_eq_nil_iff.mpr (fun e he hxor => by
            have hm : e ∈ subCutEdges G Es W := List.mem_filter.mpr ⟨(List.mem_filter.mp he).1, hxor⟩
            rw [hWcut] at hm; cases hm)
        obtain ⟨hL1, hC1⟩ := subSolCount_connected G E₁.length V E₁ b rfl hVnd hE₁nd hVne hcl₁ hVconn₁
        obtain ⟨hL2, hC2⟩ := ih E₂ hCsnd.2 hE₂nd hrest_props
          (fun W₁ h1 W₂ h2 => hdisj W₁ (List.mem_cons_of_mem V h1) W₂ (List.mem_cons_of_mem V h2)) hcl₂
        have hElen : Es.length = E₁.length + E₂.length := by
          have := hE_perm.length_eq; rwa [List.length_append] at this
        have hVpos : 1 ≤ V.length := by cases V with | nil => exact False.elim (hVne rfl) | cons _ _ => simp
        have hE12_nd : (E₁ ++ E₂).Nodup :=
          List.nodup_append.mpr ⟨hE₁nd, hE₂nd, fun a ha b hb heq => hE_disj a ha (heq ▸ hb)⟩
        have hcnt : subSolCount G (V :: rest).flatten Es b =
            subSolCount G V E₁ b * subSolCount G rest.flatten E₂ b := by
          rw [List.flatten_cons, subSolCount_perm_edges G (V ++ rest.flatten) hEsnd hE12_nd hE_perm b]
          exact subSolCount_disjoint_union G V rest.flatten E₁ E₂ hE₁nd hE₂nd hE_disj hcl₁ hcl₂ hV_disj b
        have hflat_len : (V :: rest).flatten.length = V.length + rest.flatten.length := by
          rw [List.flatten_cons, List.length_append]
        refine ⟨by rw [hflat_len, List.length_cons]; omega, ?_⟩
        rw [hcnt, hC1, hC2, List.all_cons]
        cases hxb : xorList b V <;> cases hxr : rest.all (fun W => !xorList b W) <;>
          simp only [Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.mul_zero]
        rw [← Nat.pow_add]
        congr 1
        rw [hflat_len, List.length_cons]
        omega
  have hcl_all : ∀ e ∈ E, (G.endpoints e).1 ∈ (subAllComps G E).flatten ∧
      (G.endpoints e).2 ∈ (subAllComps G E).flatten := fun e _ =>
    ⟨hCperm.symm.subset (List.mem_finRange _), hCperm.symm.subset (List.mem_finRange _)⟩
  obtain ⟨hlen, hcnt⟩ := hrec (subAllComps G E) E hCnd hE hCprops hCdisj hcl_all
  have hflen : (subAllComps G E).flatten.length = G.numV := by
    rw [hCperm.length_eq, List.length_finRange]
  rw [hflen] at hlen hcnt
  rw [subSolCount_perm_vertices G hCperm.symm E b]
  exact ⟨hlen, hcnt⟩

/-- Binomial coefficient `chooseNat n k = C(n, k)` via Pascal's recurrence. -/
def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseNat n k + chooseNat n (k + 1)

private def factNat : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * factNat k

private def fallFact : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => (n + 1) * fallFact n k

private theorem fallFact_zero (n : Nat) : fallFact n 0 = 1 := by cases n <;> rfl

private theorem fallFact_succ_right : ∀ n k : Nat, fallFact n (k + 1) = fallFact n k * (n - k)
  | 0, 0 => rfl
  | 0, k + 1 => by simp [fallFact]
  | n + 1, 0 => by dsimp only [fallFact]; rw [fallFact_zero n]; omega
  | n + 1, k + 1 => by
      dsimp only [fallFact]
      rw [fallFact_succ_right n k]
      have hsub : n + 1 - (k + 1) = n - k := by omega
      rw [hsub, Nat.mul_assoc]

private theorem fact_mul_chooseNat : ∀ n k : Nat, factNat k * chooseNat n k = fallFact n k
  | n, 0 => by cases n <;> rfl
  | 0, k + 1 => by dsimp only [chooseNat, fallFact]; omega
  | n + 1, k + 1 => by
      dsimp only [chooseNat, fallFact]
      rw [Nat.mul_add]
      have h1 : factNat (k + 1) * chooseNat n k = (k + 1) * fallFact n k := by
        dsimp only [factNat]; rw [Nat.mul_assoc, fact_mul_chooseNat n k]
      rw [h1, fact_mul_chooseNat n (k + 1), fallFact_succ_right n k]
      by_cases hkn : k ≤ n
      · calc (k + 1) * fallFact n k + fallFact n k * (n - k)
            = fallFact n k * (k + 1) + fallFact n k * (n - k) := by rw [Nat.mul_comm (k + 1)]
          _ = fallFact n k * ((k + 1) + (n - k)) := (Nat.mul_add _ _ _).symm
          _ = (n + 1) * fallFact n k := by rw [Nat.mul_comm]; congr 1; omega
      · have hz : ∀ m j : Nat, m < j → fallFact m j = 0 := by
          intro m; induction m with
          | zero => intro j hj; cases j with | zero => omega | succ _ => rfl
          | succ m' ih =>
              intro j hj; cases j with
              | zero => omega
              | succ j' => dsimp only [fallFact]; rw [ih j' (by omega), Nat.mul_zero]
        rw [hz n k (by omega)]; simp

/-- `C(n, 0) = 1`. -/
theorem chooseNat_zero (n : Nat) : chooseNat n 0 = 1 := by cases n <;> rfl

/-- `2 * C(n, 2) = n * (n - 1)`. -/
theorem two_mul_chooseNat_two (n : Nat) : 2 * chooseNat n 2 = n * (n - 1) := by
  have h := fact_mul_chooseNat n 2
  have hf : fallFact n 2 = n * (n - 1) := by
    rw [fallFact_succ_right n 1, fallFact_succ_right n 0, fallFact_zero n]
    simp only [Nat.sub_zero, Nat.one_mul]
  simpa [factNat, hf] using h

/-- `6 * C(n, 3) = n * (n - 1) * (n - 2)`. -/
theorem six_mul_chooseNat_three (n : Nat) : 6 * chooseNat n 3 = n * (n - 1) * (n - 2) := by
  have h := fact_mul_chooseNat n 3
  have hf : fallFact n 3 = n * (n - 1) * (n - 2) := by
    rw [fallFact_succ_right n 2, fallFact_succ_right n 1, fallFact_succ_right n 0, fallFact_zero n]
    simp only [Nat.sub_zero, Nat.one_mul]
  simpa [factNat, hf] using h

/-- `20 * C(n, 5) ≤ n^2 * C(n, 3)`. -/
theorem twenty_mul_chooseNat_five_le (n : Nat) :
    20 * chooseNat n 5 ≤ n * n * chooseNat n 3 := by
  have h3 := fact_mul_chooseNat n 3
  have h5 := fact_mul_chooseNat n 5
  have hf5 : fallFact n 5 = fallFact n 3 * ((n - 3) * (n - 4)) := by
    rw [fallFact_succ_right n 4, fallFact_succ_right n 3, Nat.mul_assoc]
  have hmul : 6 * (20 * chooseNat n 5) ≤ 6 * (n * n * chooseNat n 3) := by
    have hL : 6 * (20 * chooseNat n 5) = fallFact n 3 * ((n - 3) * (n - 4)) := by
      have h120 : 6 * (20 * chooseNat n 5) = factNat 5 * chooseNat n 5 := by
        dsimp only [factNat]; omega
      rw [h120, h5, hf5]
    have hR : 6 * (n * n * chooseNat n 3) = fallFact n 3 * (n * n) := by
      have h6 : 6 * (n * n * chooseNat n 3) = (factNat 3 * chooseNat n 3) * (n * n) := by
        dsimp only [factNat]; ac_rfl
      rw [h6, h3]
    rw [hL, hR]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.sub_le n 3) (Nat.sub_le n 4))
  omega

/-- All `k`-element order-preserving sublists of `l`. -/
def kSubsets {α : Type} : List α → Nat → List (List α)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | x :: xs, k + 1 => (kSubsets xs k).map (x :: ·) ++ kSubsets xs (k + 1)

/-- Exact cardinality `(kSubsets l k).length = chooseNat l.length k`. -/
theorem kSubsets_length {α : Type} : ∀ (l : List α) (k : Nat),
    (kSubsets l k).length = chooseNat l.length k
  | l, 0 => by simp [kSubsets, chooseNat_zero]
  | [], _ + 1 => rfl
  | _ :: xs, k + 1 => by
      dsimp only [kSubsets, List.length_cons, chooseNat]
      rw [List.length_append, List.length_map, kSubsets_length xs k, kSubsets_length xs (k + 1)]

/-- Every `S ∈ kSubsets l k` has length `k`, is a subset of `l`, and is `Nodup` if `l.Nodup`. -/
theorem mem_kSubsets_props {α : Type} : ∀ (l : List α) (k : Nat), l.Nodup →
    ∀ S ∈ kSubsets l k, S.length = k ∧ S.Nodup ∧ ∀ x ∈ S, x ∈ l
  | _, 0, _, S, hS => by
      rw [kSubsets, List.mem_singleton] at hS; subst hS
      exact ⟨rfl, List.nodup_nil, fun _ h => by cases h⟩
  | [], _ + 1, _, _, hS => by cases hS
  | x :: xs, k + 1, hnd, S, hS => by
      rw [List.nodup_cons] at hnd
      dsimp only [kSubsets] at hS
      rcases List.mem_append.mp hS with hL | hR
      · obtain ⟨S', hS', rfl⟩ := List.mem_map.mp hL
        obtain ⟨hl, hS'nd, hsub⟩ := mem_kSubsets_props xs k hnd.2 S' hS'
        refine ⟨by simp [hl], List.nodup_cons.mpr ⟨fun hx => hnd.1 (hsub x hx), hS'nd⟩,
          fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem x (hsub y hy')
      · obtain ⟨hl, hSnd, hsub⟩ := mem_kSubsets_props xs (k + 1) hnd.2 S hR
        exact ⟨hl, hSnd, fun y hy => List.mem_cons_of_mem x (hsub y hy)⟩

/-- `kSubsets l k` is duplicate-free whenever `l.Nodup`. -/
theorem kSubsets_nodup {α : Type} : ∀ (l : List α) (k : Nat), l.Nodup → (kSubsets l k).Nodup
  | _, 0, _ => by simp [kSubsets]
  | [], _ + 1, _ => List.nodup_nil
  | x :: xs, k + 1, hnd => by
      rw [List.nodup_cons] at hnd
      dsimp only [kSubsets]
      refine List.nodup_append.mpr ⟨(kSubsets_nodup xs k hnd.2).map (fun _ _ h => by cases h; rfl),
        kSubsets_nodup xs (k + 1) hnd.2, fun A hA B hB heq => ?_⟩
      obtain ⟨A', _, rfl⟩ := List.mem_map.mp hA
      have hxB : x ∈ B := by rw [← heq]; exact List.mem_cons_self
      exact hnd.1 ((mem_kSubsets_props xs (k + 1) hnd.2 B hB).2.2 x hxB)

/-- Every filter `l.filter p` of length `k` belongs to `kSubsets l k`. -/
theorem filter_mem_kSubsets {α : Type} : ∀ (l : List α) (p : α → Bool) (k : Nat),
    (l.filter p).length = k → l.filter p ∈ kSubsets l k
  | [], _, 0, _ => List.mem_cons_self
  | [], _, _ + 1, h => by simp at h
  | x :: xs, p, k, h => by
      rw [List.filter_cons] at h ⊢
      cases hp : p x
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases k with
        | zero =>
            have hnil : xs.filter p = [] := List.eq_nil_of_length_eq_zero h
            rw [hnil]; exact List.mem_cons_self
        | succ k' =>
            exact List.mem_append_right _ (filter_mem_kSubsets xs p (k' + 1) h)
      · simp only [hp, ↓reduceIte, List.length_cons] at h ⊢
        cases k with
        | zero => omega
        | succ k' =>
            exact List.mem_append_left _ (List.mem_map.mpr
              ⟨xs.filter p, filter_mem_kSubsets xs p k' (by omega), rfl⟩)

private theorem kSubsets_canon_eq {α : Type} [DecidableEq α] :
    ∀ (l : List α) (k : Nat) (T : List α),
      l.Nodup → T ∈ kSubsets l k → l.filter (fun v => memBool v T) = T
  | [], 0, T, _, hT => by rw [kSubsets, List.mem_singleton] at hT; subst hT; rfl
  | [], _ + 1, _, _, hT => by cases hT
  | x :: xs, 0, T, _, hT => by
      rw [kSubsets, List.mem_singleton] at hT; subst hT
      rw [List.filter_cons]; simp [memBool]
  | x :: xs, k' + 1, T, hnd, hT => by
      rw [List.nodup_cons] at hnd
      dsimp only [kSubsets] at hT
      rcases List.mem_append.mp hT with hL | hR
      · obtain ⟨T', hT', rfl⟩ := List.mem_map.mp hL
        rw [List.filter_cons, memBool_eq_true.mpr List.mem_cons_self]
        simp only [↓reduceIte]; congr 1
        have hcongr : xs.filter (fun v => memBool v (x :: T')) =
            xs.filter (fun v => memBool v T') := by
          apply List.filter_congr; intro y hy
          have hne : y ≠ x := fun h => hnd.1 (h ▸ hy)
          have hmb : memBool y (x :: T') = (decide (y = x) || memBool y T') := rfl
          rw [hmb, decide_eq_false hne, Bool.false_or]
        rw [hcongr]; exact kSubsets_canon_eq xs k' T' hnd.2 hT'
      · have hxnot : x ∉ T := fun hx =>
          hnd.1 ((mem_kSubsets_props xs (k' + 1) hnd.2 T hR).2.2 x hx)
        rw [List.filter_cons, memBool_eq_false.mpr hxnot]
        exact kSubsets_canon_eq xs (k' + 1) T hnd.2 hR

/-- Flip a charge vector `b` on every vertex in `S`. -/
def flipChargeSet {n : Nat} (b : Fin n → Bool) (S : List (Fin n)) : Fin n → Bool :=
  fun v => xor (memBool v S) (b v)

/-- Flipping charge on a duplicate-free subset `S ⊆ V` toggles `xorList b V` by `(S ∩ V).length % 2`. -/
theorem xorList_flipChargeSet {n : Nat} (b : Fin n → Bool) (V : List (Fin n)) (hV : V.Nodup) :
    ∀ S : List (Fin n), S.Nodup →
      xorList (flipChargeSet b S) V =
        xor (decide ((S.filter (fun v => memBool v V)).length % 2 = 1)) (xorList b V)
  | [], _ => by
      have heq : flipChargeSet b [] = b := funext fun v => by simp [flipChargeSet, memBool]
      rw [heq]; simp
  | x :: xs, hSnd => by
      rw [List.nodup_cons] at hSnd
      have ih := xorList_flipChargeSet b V hV xs hSnd.2
      have hstep : flipChargeSet b (x :: xs) =
          fun v => xor (decide (x = v)) (flipChargeSet b xs v) := by
        funext v; dsimp only [flipChargeSet]
        have hmb : memBool v (x :: xs) = (decide (v = x) || memBool v xs) := rfl
        rw [hmb]
        by_cases hvx : x = v
        · subst hvx
          have hnx : memBool x xs = false := memBool_eq_false.mpr hSnd.1
          rw [hnx]; simp
        · have hne : v ≠ x := fun h => hvx h.symm
          simp [hvx, hne]
      rw [hstep, xorList_flip_one x (flipChargeSet b xs) V hV, ih, List.filter_cons]
      cases hmx : memBool x V
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
      · simp only [↓reduceIte, List.length_cons]
        cases hmod : (xs.filter (fun v => memBool v V)).length % 2 with
        | zero =>
            have h1 : ((xs.filter (fun v => memBool v V)).length + 1) % 2 = 1 := by omega
            rw [h1]; cases xorList b V <;> decide
        | succ r =>
            have h0 : ((xs.filter (fun v => memBool v V)).length + 1) % 2 = 0 := by omega
            have hr1 : r + 1 = 1 := by omega
            rw [h0, hr1]; cases xorList b V <;> decide

/-- Exact decomposition of assignments in `assignOn E` violating `r` vertices of `(G, E, b')`
as a sum over `S ∈ kSubsets (List.finRange G.numV) r` of `subSolCount G (finRange) E (flipChargeSet b' S)`. -/
theorem subViolCount_eq_sum_kSubsets (G : TseitinGraph) (E : List (Fin G.numE))
    (b' : Fin G.numV → Bool) (r : Nat) :
    ((assignOn E).filter (fun a =>
      decide (((List.finRange G.numV).filter (fun v => subParityAt G E v a != b' v)).length = r))).length =
    ((kSubsets (List.finRange G.numV) r).map
      (fun S => subSolCount G (List.finRange G.numV) E (flipChargeSet b' S))).sum := by
  let violSet (a : Assignment G.numE) : List (Fin G.numV) :=
    (List.finRange G.numV).filter (fun v => subParityAt G E v a != b' v)
  let L := (assignOn E).filter (fun a => decide ((violSet a).length = r))
  have hpart : L.length =
      ((kSubsets (List.finRange G.numV) r).map
        (fun S => (L.filter (fun a => decide (violSet a = S))).length)).sum := by
    rw [tseitin_double_count_filter (kSubsets (List.finRange G.numV) r) L (fun S a => decide (violSet a = S))]
    have h1 : ∀ a ∈ L, ((kSubsets (List.finRange G.numV) r).filter (fun S => decide (violSet a = S))).length = 1 := by
      intro a ha
      have hmem := filter_mem_kSubsets (List.finRange G.numV) _ r (of_decide_eq_true (List.mem_filter.mp ha).2)
      have hnd := kSubsets_nodup (List.finRange G.numV) r (List.nodup_finRange G.numV)
      have hp : ((kSubsets (List.finRange G.numV) r).filter (fun S => decide (violSet a = S))).Perm [violSet a] := by
        rw [List.perm_ext_iff_of_nodup (hnd.filter _) (List.nodup_singleton _)]
        intro S; simp only [List.mem_filter, decide_eq_true_eq, List.mem_singleton]
        exact ⟨fun h => h.2.symm, fun h => ⟨h ▸ hmem, h.symm⟩⟩
      exact hp.length_eq
    rw [List.map_congr_left h1, tseitin_map_const_sum, Nat.mul_one]
  rw [hpart]
  congr 1; apply List.map_congr_left; intro S hS
  obtain ⟨hSlen, hSnd, _⟩ := mem_kSubsets_props (List.finRange G.numV) r (List.nodup_finRange G.numV) S hS
  have hS_canon : S = (List.finRange G.numV).filter (fun v => memBool v S) :=
    (kSubsets_canon_eq (List.finRange G.numV) r S (List.nodup_finRange G.numV) hS).symm
  dsimp only [L, subSolCount]
  rw [List.filter_filter]
  congr 1; apply List.filter_congr; intro a _
  have hiff : ((decide (violSet a = S) && decide ((violSet a).length = r)) = true) ↔
      ((List.finRange G.numV).all (fun v => subParityAt G E v a == flipChargeSet b' S v) = true) := by
    rw [Bool.and_eq_true_iff, decide_eq_true_eq, decide_eq_true_eq, List.all_eq_true]
    constructor
    · rintro ⟨hEq, _⟩ v _
      have hm : (subParityAt G E v a != b' v) = memBool v S := by
        cases hne : (subParityAt G E v a != b' v)
        · symm; refine memBool_eq_false.mpr (fun hvS => ?_)
          rw [← hEq] at hvS
          have := (List.mem_filter.mp hvS).2; rw [hne] at this; cases this
        · symm; refine memBool_eq_true.mpr ?_
          rw [← hEq]; exact List.mem_filter.mpr ⟨List.mem_finRange v, hne⟩
      dsimp only [flipChargeSet]; rw [← hm]
      cases subParityAt G E v a <;> cases b' v <;> decide
    · intro hall_v
      have hveq : violSet a = S := by
        rw [hS_canon]; dsimp only [violSet]
        apply List.filter_congr; intro v hv
        have hpar := hall_v v hv; dsimp only [flipChargeSet] at hpar
        cases h1 : subParityAt G E v a <;> cases h2 : b' v <;> cases h3 : memBool v S <;>
          simp [h1, h2, h3] at hpar ⊢
      exact ⟨hveq, by rw [hveq]; exact hSlen⟩
  exact Bool.eq_iff_iff.mpr hiff

/-- The set `X_r` of assignments in `allAssignments G.numE` falsifying exactly `r` clauses
of `tseitinCNF G charge`. -/
def tseitinXi (G : TseitinGraph) (charge : Fin G.numV → Bool) (r : Nat) :
    List (Assignment G.numE) :=
  (allAssignments G.numE).filter (fun a => decide (violCount (tseitinCNF G charge) a = r))

/-- **Proposition 4.11 (`tseitin_Xi_card`, Filmus–Mahajan–Sood–Vinyals §4.3):**
For any connected graph `G` (`1 ≤ G.numV`) with odd total charge (`totalCharge G charge = true`)
and any odd `r` (`r % 2 = 1`), `G.numV - 1 ≤ G.numE` and
`(tseitinXi G charge r).length = chooseNat G.numV r * 2 ^ (G.numE + 1 - G.numV)`. -/
theorem tseitin_Xi_card (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hconn : IsConnected G) (hV : 1 ≤ G.numV) (hodd : totalCharge G charge = true)
    (r : Nat) (hr : r % 2 = 1) :
    G.numV - 1 ≤ G.numE ∧
    (tseitinXi G charge r).length = chooseNat G.numV r * 2 ^ (G.numE + 1 - G.numV) := by
  have hconn_sub : ∀ u ∈ List.finRange G.numV, ∀ v ∈ List.finRange G.numV,
      SubWalk G (List.finRange G.numE) u v := fun u _ v _ =>
    walk_iff_subWalk_finRange.mp (hconn u v)
  have hVne : List.finRange G.numV ≠ [] := by
    intro h; have hlen := congrArg List.length h; simp at hlen; omega
  have hcl : ∀ e ∈ List.finRange G.numE,
      (G.endpoints e).1 ∈ List.finRange G.numV ∧ (G.endpoints e).2 ∈ List.finRange G.numV :=
    fun _ _ => ⟨List.mem_finRange _, List.mem_finRange _⟩
  have hEdgeLen : G.numV - 1 ≤ G.numE := by
    have h1 := (subSolCount_connected G G.numE (List.finRange G.numV) (List.finRange G.numE)
      charge (List.length_finRange) (List.nodup_finRange _) (List.nodup_finRange _)
      hVne hcl hconn_sub).1
    simpa only [List.length_finRange] using h1
  refine ⟨hEdgeLen, ?_⟩
  have hpar_eq : ∀ v a, subParityAt G (List.finRange G.numE) v a = parityAt G v a :=
    fun _ _ => rfl
  have hbij : (tseitinXi G charge r).length =
      ((assignOn (List.finRange G.numE)).filter (fun a =>
        decide (((List.finRange G.numV).filter
          (fun v => subParityAt G (List.finRange G.numE) v a != charge v)).length = r))).length := by
    dsimp only [tseitinXi]
    apply count_bij _ _ ((allAssignments_nodup G.numE).filter _)
      ((assignOn_nodup (List.finRange G.numE) (List.nodup_finRange G.numE)).filter _)
      (fun a => a) (fun a => a)
    · intro a ha
      obtain ⟨_, hviol⟩ := List.mem_filter.mp ha
      refine List.mem_filter.mpr ⟨(mem_assignOn_iff _ a).mpr (fun e hne =>
        False.elim (hne (List.mem_finRange e))), ?_⟩
      rw [violCount_tseitinCNF] at hviol
      have hcongr : (List.finRange G.numV).filter (fun v => subParityAt G (List.finRange G.numE) v a != charge v) =
          (List.finRange G.numV).filter (fun v => parityAt G v a != charge v) :=
        List.filter_congr (fun v _ => by rw [hpar_eq v a])
      rw [hcongr]; exact hviol
    · intro a ha
      obtain ⟨_, hviol⟩ := List.mem_filter.mp ha
      refine List.mem_filter.mpr ⟨allAssignments_mem G.numE a, ?_⟩
      rw [violCount_tseitinCNF]
      have hcongr : (List.finRange G.numV).filter (fun v => subParityAt G (List.finRange G.numE) v a != charge v) =
          (List.finRange G.numV).filter (fun v => parityAt G v a != charge v) :=
        List.filter_congr (fun v _ => by rw [hpar_eq v a])
      rw [← hcongr]; exact hviol
    · intro _ _; rfl
    · intro _ _; rfl
  rw [hbij, subViolCount_eq_sum_kSubsets G (List.finRange G.numE) charge r]
  have hmap : (kSubsets (List.finRange G.numV) r).map
      (fun S => subSolCount G (List.finRange G.numV) (List.finRange G.numE) (flipChargeSet charge S)) =
      (kSubsets (List.finRange G.numV) r).map (fun _ => 2 ^ (G.numE + 1 - G.numV)) := by
    apply List.map_congr_left; intro S hS
    obtain ⟨hSlen, hSnd, _⟩ := mem_kSubsets_props (List.finRange G.numV) r (List.nodup_finRange _) S hS
    have hcnt := (subSolCount_connected G G.numE (List.finRange G.numV) (List.finRange G.numE)
      (flipChargeSet charge S) (List.length_finRange) (List.nodup_finRange _)
      (List.nodup_finRange _) hVne hcl hconn_sub).2
    have hxor := xorList_flipChargeSet charge (List.finRange G.numV) (List.nodup_finRange _) S hSnd
    have hflt : S.filter (fun v => memBool v (List.finRange G.numV)) = S :=
      List.filter_eq_self.mpr (fun v _ => memBool_eq_true.mpr (List.mem_finRange v))
    rw [hflt, hSlen, decide_eq_true hr] at hxor
    have htot : xorList charge (List.finRange G.numV) = true := hodd
    rw [htot] at hxor
    rw [hcnt, hxor]; simp
  rw [hmap, tseitin_map_const_sum, kSubsets_length, List.length_finRange]


/-! ## Section 2: Exponential `SubCubeSums` Lower Bound on Tseitin Expanders (Theorem 4.9) -/

/-- Every clause of `parityClausesAux vs target` (for duplicate-free `vs`) has variables in `vs`
and is non-tautologous. -/
private theorem parityClausesAux_nontaut {m : Nat} (vs : List (Fin m)) (hnd : vs.Nodup)
    (target : Bool) :
    ∀ c ∈ parityClausesAux vs target,
      (∀ l ∈ c, l.var ∈ vs) ∧ IsTautClause c = false := by
  induction vs generalizing target with
  | nil =>
      intro c hc
      cases target with
      | false => cases hc
      | true =>
          dsimp only [parityClausesAux] at hc
          simp only [↓reduceIte, List.mem_singleton] at hc
          subst hc
          exact ⟨(fun _ h => by cases h), rfl⟩
  | cons v vs ih =>
      rw [List.nodup_cons] at hnd
      intro c hc
      simp only [parityClausesAux, List.mem_append, List.mem_map] at hc
      have hstep : ∀ (s : Bool) (c₀ : Clause m),
          (∀ l ∈ c₀, l.var ∈ vs) → IsTautClause c₀ = false →
          (∀ l ∈ (Lit.mk v s :: c₀), l.var ∈ (v :: vs)) ∧
            IsTautClause (Lit.mk v s :: c₀) = false := by
        intro s c₀ hvars hnt
        refine ⟨fun l hl => ?_, ?_⟩
        · rcases List.mem_cons.mp hl with rfl | hl'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem v (hvars l hl')
        · cases ht : IsTautClause (Lit.mk v s :: c₀)
          · rfl
          · exfalso
            obtain ⟨l, hl, hneg⟩ := (isTautClause_eq_true_iff _).mp ht
            rcases List.mem_cons.mp hl with rfl | hl'
            · rcases List.mem_cons.mp hneg with heq | hneg'
              · have : (!s) = s := congrArg Lit.sign heq
                cases s <;> cases this
              · exact hnd.1 (hvars (negLit (Lit.mk v s)) hneg')
            · rcases List.mem_cons.mp hneg with heq | hneg'
              · have hv : l.var = v := by
                  have := congrArg Lit.var heq
                  simpa [negLit] using this
                exact hnd.1 (hv ▸ hvars l hl')
              · have htc₀ : IsTautClause c₀ = true :=
                  (isTautClause_eq_true_iff c₀).mpr ⟨l, hl', hneg'⟩
                rw [hnt] at htc₀; cases htc₀
      rcases hc with ⟨c₀, hc₀, rfl⟩ | ⟨c₀, hc₀, rfl⟩
      · obtain ⟨hv, hnt⟩ := ih hnd.2 (!target) c₀ hc₀
        exact hstep false c₀ hv hnt
      · obtain ⟨hv, hnt⟩ := ih hnd.2 target c₀ hc₀
        exact hstep true c₀ hv hnt

/-- Every clause of `tseitinCNF G charge` is non-tautologous. -/
theorem tseitinCNF_nontaut (G : TseitinGraph) (charge : Fin G.numV → Bool) :
    ∀ c ∈ tseitinCNF G charge, IsTautClause c = false := by
  intro c hc
  obtain ⟨v, _, hcv⟩ := List.mem_flatMap.mp hc
  exact (parityClausesAux_nontaut (incEdges G v) ((List.nodup_finRange G.numE).filter _)
    (charge v) c hcv).2

/-- Edges whose variables appear in clause `C` (canonical `finRange`-ordered list). -/
def clauseFixedEdges (G : TseitinGraph) (C : Clause G.numE) : List (Fin G.numE) :=
  (List.finRange G.numE).filter (fun e => C.any (fun l => decide (l.var = e)))

/-- Edges whose variables do NOT appear in clause `C` (remaining edges of `G_C`). -/
def clauseFreeEdges (G : TseitinGraph) (C : Clause G.numE) : List (Fin G.numE) :=
  (List.finRange G.numE).filter (fun e => !C.any (fun l => decide (l.var = e)))

/-- The unique edge assignment forced on `clauseFixedEdges G C` when clause `C` is falsified
(defaulting to `false` outside `C`). -/
def clauseFixedAssign {m : Nat} (C : Clause m) (e : Fin m) : Bool :=
  match C.find? (fun l => decide (l.var = e)) with
  | some l => !l.sign
  | none => false

/-- Shifted vertex charges on the reduced graph `G_C` obtained by substituting
`clauseFixedAssign C` on `clauseFixedEdges G C`. -/
def clauseShiftCharge (G : TseitinGraph) (charge : Fin G.numV → Bool) (C : Clause G.numE) :
    Fin G.numV → Bool :=
  fun v => xor (charge v) (subParityAt G (clauseFixedEdges G C) v (clauseFixedAssign C))

/-- Number `N_r(C)` of assignments in `X_r = tseitinXi G charge r` that falsify clause `C`. -/
def clauseNi (G : TseitinGraph) (charge : Fin G.numV → Bool) (C : Clause G.numE) (r : Nat) : Nat :=
  ((tseitinXi G charge r).filter (fun a => !C.eval a)).length

/-- Relative-density lightness predicate (Filmus–Mahajan–Sood–Vinyals §4.3):
clause `C` is *light* iff `N_3(C) > 0` and `9 * N_5(C) ≤ n^2 * N_3(C)`. -/
def isLightClause (G : TseitinGraph) (charge : Fin G.numV → Bool) (C : Clause G.numE) : Bool :=
  decide (0 < clauseNi G charge C 3 ∧
    9 * clauseNi G charge C 5 ≤ G.numV * G.numV * clauseNi G charge C 3)

private theorem clauseFixed_free_perm (G : TseitinGraph) (C : Clause G.numE) :
    (List.finRange G.numE).Perm (clauseFreeEdges G C ++ clauseFixedEdges G C) :=
  (list_filter_split_perm (List.finRange G.numE) (fun e => C.any (fun l => decide (l.var = e)))).trans
    List.perm_append_comm

private theorem clauseFixed_free_len (G : TseitinGraph) (C : Clause G.numE) :
    (clauseFreeEdges G C).length + (clauseFixedEdges G C).length = G.numE := by
  have h := (clauseFixed_free_perm G C).length_eq
  rw [List.length_finRange, List.length_append] at h
  exact h.symm

private theorem clauseEval_false_iff_fixed (G : TseitinGraph) (C : Clause G.numE)
    (hnt : IsTautClause C = false) (a : Assignment G.numE) :
    C.eval a = false ↔ ∀ e ∈ clauseFixedEdges G C, a e = clauseFixedAssign C e := by
  have hfind_some : ∀ e, C.any (fun l => decide (l.var = e)) = true →
      ∃ l₀ ∈ C, C.find? (fun l => decide (l.var = e)) = some l₀ ∧ l₀.var = e := by
    intro e hany
    cases hf : C.find? (fun l => decide (l.var = e)) with
    | none =>
        exfalso
        obtain ⟨l, hlC, hle⟩ := List.any_eq_true.mp hany
        have hnone := List.find?_eq_none.mp hf l hlC
        rw [hle] at hnone; exact hnone rfl
    | some l₀ =>
        have hpred : decide (l₀.var = e) = true :=
          List.find?_some (p := fun l : Lit G.numE => decide (l.var = e)) hf
        exact ⟨l₀, List.mem_of_find?_eq_some hf, rfl, of_decide_eq_true hpred⟩
  have hsame_sign : ∀ l₁ ∈ C, ∀ l₂ ∈ C, l₁.var = l₂.var → l₁.sign = l₂.sign := by
    intro l₁ h1 l₂ h2 hveq
    cases hs1 : l₁.sign <;> cases hs2 : l₂.sign
    · rfl
    · exfalso
      have hneg : negLit l₁ = l₂ := by
        cases l₁; cases l₂; simp [negLit] at hveq hs1 hs2 ⊢; exact ⟨hveq, by simp [hs1, hs2]⟩
      have ht : IsTautClause C = true := (isTautClause_eq_true_iff C).mpr ⟨l₁, h1, hneg ▸ h2⟩
      rw [hnt] at ht; cases ht
    · exfalso
      have hneg : negLit l₁ = l₂ := by
        cases l₁; cases l₂; simp [negLit] at hveq hs1 hs2 ⊢; exact ⟨hveq, by simp [hs1, hs2]⟩
      have ht : IsTautClause C = true := (isTautClause_eq_true_iff C).mpr ⟨l₁, h1, hneg ▸ h2⟩
      rw [hnt] at ht; cases ht
    · rfl
  constructor
  · intro heval e he
    have hany := (List.mem_filter.mp he).2
    obtain ⟨l₀, hl₀C, hf, hvar⟩ := hfind_some e hany
    dsimp only [clauseFixedAssign]; rw [hf]
    have hlf : l₀.eval a = false := by
      cases hle : l₀.eval a
      · rfl
      · exfalso
        have ht : C.eval a = true := (Clause.eval_eq_true_iff C a).mpr ⟨l₀, hl₀C, hle⟩
        rw [heval] at ht; cases ht
    dsimp only [Lit.eval] at hlf
    rw [hvar] at hlf
    cases hae : a e <;> cases hs : l₀.sign <;> simp [hae, hs] at hlf ⊢
  · intro hfix
    cases hev : C.eval a
    · rfl
    · exfalso
      obtain ⟨l, hlC, hle⟩ := (Clause.eval_eq_true_iff C a).mp hev
      have hany : C.any (fun l' => decide (l'.var = l.var)) = true :=
        List.any_eq_true.mpr ⟨l, hlC, decide_eq_true rfl⟩
      have hmem : l.var ∈ clauseFixedEdges G C :=
        List.mem_filter.mpr ⟨List.mem_finRange l.var, hany⟩
      have hval := hfix l.var hmem
      obtain ⟨l₀, hl₀C, hf, hvar⟩ := hfind_some l.var hany
      dsimp only [clauseFixedAssign] at hval; rw [hf] at hval; dsimp only at hval
      have hsg : l.sign = l₀.sign := hsame_sign l hlC l₀ hl₀C hvar.symm
      dsimp only [Lit.eval] at hle
      rw [hval, hsg] at hle
      cases hs : l₀.sign <;> simp [hs] at hle

private theorem subParityAt_perm_split (G : TseitinGraph) (C : Clause G.numE)
    (v : Fin G.numV) (a : Assignment G.numE) :
    parityAt G v a =
      xor (subParityAt G (clauseFreeEdges G C) v a)
          (subParityAt G (clauseFixedEdges G C) v a) := by
  have hp := (clauseFixed_free_perm G C).filter
    (fun e => decide ((G.endpoints e).1 = v || (G.endpoints e).2 = v))
  rw [List.filter_append] at hp
  dsimp only [parityAt, incEdges, subParityAt, subIncEdges]
  rw [xorList_perm a hp, xorList_append]

/-- Expressing `clauseNi G charge C r` via `subSolCount` on the edge-deleted graph `G_C`
with shifted charges `clauseShiftCharge G charge C`. -/
theorem clauseNi_eq_sum_kSubsets (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (C : Clause G.numE) (hnt : IsTautClause C = false) (r : Nat) :
    clauseNi G charge C r =
      ((kSubsets (List.finRange G.numV) r).map
        (fun S => subSolCount G (List.finRange G.numV) (clauseFreeEdges G C)
          (flipChargeSet (clauseShiftCharge G charge C) S))).sum := by
  let freeE := clauseFreeEdges G C
  let fixE := clauseFixedEdges G C
  let b' := clauseShiftCharge G charge C
  have hfree_not_fix : ∀ e, e ∈ freeE ↔ e ∉ fixE := fun e => by
    dsimp only [freeE, fixE, clauseFreeEdges, clauseFixedEdges]
    rw [List.mem_filter, List.mem_filter]
    cases C.any (fun l => decide (l.var = e)) <;> simp
  have hsub_eq : ∀ (E₀ : List (Fin G.numE)) (a₁ a₂ : Assignment G.numE),
      (∀ e ∈ E₀, a₁ e = a₂ e) → ∀ v, subParityAt G E₀ v a₁ = subParityAt G E₀ v a₂ := by
    intro E₀ a₁ a₂ hfr v
    dsimp only [subParityAt, subIncEdges]
    have hgen : ∀ (es : List (Fin G.numE)), (∀ e ∈ es, a₁ e = a₂ e) →
        xorList a₁ es = xorList a₂ es := by
      intro es hes; induction es with
      | nil => rfl
      | cons e rest ih =>
          dsimp only [xorList]
          rw [hes e List.mem_cons_self, ih (fun x hx => hes x (List.mem_cons_of_mem e hx))]
    exact hgen _ (fun e he => hfr e (List.mem_filter.mp he).1)
  have hflt_eq : ∀ (a₁ a₂ : Assignment G.numE),
      (∀ e ∈ freeE, a₁ e = a₂ e) → (∀ e ∈ fixE, a₁ e = clauseFixedAssign C e) →
      (List.finRange G.numV).filter (fun v => parityAt G v a₁ != charge v) =
      (List.finRange G.numV).filter (fun v => subParityAt G freeE v a₂ != b' v) := by
    intro a₁ a₂ hfr hfx; apply List.filter_congr; intro v _
    rw [subParityAt_perm_split G C v a₁, hsub_eq freeE a₁ a₂ hfr v,
      hsub_eq fixE a₁ (clauseFixedAssign C) hfx v]
    dsimp only [b', clauseShiftCharge]
    cases subParityAt G freeE v a₂ <;>
      cases subParityAt G fixE v (clauseFixedAssign C) <;> cases charge v <;> decide
  have hbij : clauseNi G charge C r =
      ((assignOn freeE).filter (fun a =>
        decide (((List.finRange G.numV).filter
          (fun v => subParityAt G freeE v a != b' v)).length = r))).length := by
    dsimp only [clauseNi, tseitinXi]
    let f : Assignment G.numE → Assignment G.numE := fun a e => if memBool e freeE then a e else false
    let g : Assignment G.numE → Assignment G.numE := fun a e => if memBool e freeE then a e else clauseFixedAssign C e
    apply count_bij _ _ (((allAssignments_nodup G.numE).filter _).filter _)
      ((assignOn_nodup freeE ((List.nodup_finRange G.numE).filter _)).filter _) f g
    · intro a ha
      obtain ⟨haXi, hneval⟩ := List.mem_filter.mp ha
      obtain ⟨_, hviol⟩ := List.mem_filter.mp haXi
      have hfix := (clauseEval_false_iff_fixed G C hnt a).mp (by cases hc : C.eval a <;> simp [hc] at hneval ⊢)
      refine List.mem_filter.mpr ⟨(mem_assignOn_iff freeE (f a)).mpr (fun e hne => by
        dsimp only [f]; rw [memBool_eq_false.mpr hne]; rfl), ?_⟩
      rw [violCount_tseitinCNF, hflt_eq a (f a) (fun e he => by
        dsimp only [f]; rw [memBool_eq_true.mpr he]; rfl) hfix] at hviol
      exact hviol
    · intro a ha
      obtain ⟨_, hviol⟩ := List.mem_filter.mp ha
      have hfix : ∀ e ∈ fixE, g a e = clauseFixedAssign C e := fun e he => by
        dsimp only [g]; rw [memBool_eq_false.mpr (fun h => (hfree_not_fix e).mp h he)]; rfl
      have hcf := (clauseEval_false_iff_fixed G C hnt (g a)).mpr hfix
      refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨allAssignments_mem G.numE (g a), ?_⟩,
        by rw [hcf]; rfl⟩
      rw [violCount_tseitinCNF, hflt_eq (g a) a (fun e he => by
        dsimp only [g]; rw [memBool_eq_true.mpr he]; rfl) hfix]
      exact hviol
    · intro a ha
      have hfix := (clauseEval_false_iff_fixed G C hnt a).mp
        (by have hn := (List.mem_filter.mp ha).2; cases hc : C.eval a <;> simp [hc] at hn ⊢)
      funext e; dsimp only [f, g]
      cases hm : memBool e freeE
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact (hfix e (by by_contra h; exact memBool_eq_false.mp hm ((hfree_not_fix e).mpr h))).symm
      · simp only [↓reduceIte]
    · intro a ha
      have haOn := (mem_assignOn_iff freeE a).mp (List.mem_filter.mp ha).1
      funext e; dsimp only [f, g]
      cases hm : memBool e freeE
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact (haOn e (memBool_eq_false.mp hm)).symm
      · simp only [↓reduceIte]
  rw [hbij, subViolCount_eq_sum_kSubsets G freeE b' r]

/-- **Double Counting across `SubCubeSums` Subcubes:**
For any `π : SubCubeSumsProof (tseitinCNF G charge)` and `1 ≤ r`,
`∑_{C ∈ π.subcubes} N_r(C) = (r - 1) * |X_r|`. -/
theorem subCubeSums_double_count_Ni (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (π : SubCubeSumsProof (tseitinCNF G charge)) (r : Nat) (hr : 1 ≤ r) :
    (π.subcubes.map (fun C => clauseNi G charge C r)).sum =
      (r - 1) * (tseitinXi G charge r).length := by
  have hvc : ∀ (cs : CNF G.numE) (a : Assignment G.numE),
      (cs.filter (fun C => !C.eval a)).length = violCount cs a := by
    intro cs a; induction cs with
    | nil => rfl
    | cons C rest ih =>
        rw [List.filter_cons, violCount_cons]; dsimp only [violClause]
        cases C.eval a <;> (simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, List.length_cons]; omega)
  dsimp only [clauseNi]
  rw [tseitin_double_count_filter π.subcubes (tseitinXi G charge r) (fun C a => !C.eval a)]
  have hmap : (tseitinXi G charge r).map (fun a => (π.subcubes.filter (fun C => !C.eval a)).length) =
      (tseitinXi G charge r).map (fun _ => r - 1) := by
    apply List.map_congr_left; intro a ha
    rw [hvc]; have hv := of_decide_eq_true (List.mem_filter.mp ha).2
    have hpeq := π.viol_eq a; omega
  rw [hmap, tseitin_map_const_sum, Nat.mul_comm]

/-- Every subcube `C ∈ π.subcubes` has `N_1(C) = 0`. -/
theorem subCubeSums_N1_eq_zero (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (π : SubCubeSumsProof (tseitinCNF G charge)) :
    ∀ C ∈ π.subcubes, clauseNi G charge C 1 = 0 := by
  have hsum := subCubeSums_double_count_Ni G charge π 1 (Nat.le_refl 1)
  simp only [Nat.sub_self, Nat.zero_mul] at hsum
  have hmem : ∀ {α : Type} (l : List α) (f : α → Nat), (l.map f).sum = 0 → ∀ x ∈ l, f x = 0 := by
    intro α l f h0 x hx; induction l with
    | nil => cases hx
    | cons y ys ih =>
        simp only [List.map_cons, List.sum_cons] at h0
        rcases List.mem_cons.mp hx with rfl | hxs
        · omega
        · exact ih (by omega) hxs
  exact hmem π.subcubes _ hsum

/-- **Lemma 4.12 (`many_light_clauses`, Filmus–Mahajan–Sood–Vinyals §4.3):**
Light clauses in any `SubCubeSumsProof (tseitinCNF G charge)` cover at least `1/5` of `|X_3|`
(i.e. `|X_3| ≤ 5 * ∑_{C light} N_3(C)`). -/
theorem many_light_clauses (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hconn : IsConnected G) (hV : 1 ≤ G.numV) (hodd : totalCharge G charge = true)
    (π : SubCubeSumsProof (tseitinCNF G charge)) :
    (tseitinXi G charge 3).length ≤
      5 * ((π.subcubes.filter (isLightClause G charge)).map
        (fun C => clauseNi G charge C 3)).sum := by
  have hX3 := (tseitin_Xi_card G charge hconn hV hodd 3 rfl).2
  have hX5 := (tseitin_Xi_card G charge hconn hV hodd 5 rfl).2
  have hS3 := subCubeSums_double_count_Ni G charge π 3 (by omega)
  have hS5 := subCubeSums_double_count_Ni G charge π 5 (by omega)
  let L := π.subcubes.filter (isLightClause G charge)
  let H := π.subcubes.filter (fun C => !isLightClause G charge C)
  have hsplit_sum : ∀ (l : List (Clause G.numE)) (p : Clause G.numE → Bool)
      (f : Clause G.numE → Nat),
      ((l.filter p).map f).sum + ((l.filter (fun x => !p x)).map f).sum = (l.map f).sum := by
    intro l p f; induction l with
    | nil => rfl
    | cons x xs ih =>
        rw [List.filter_cons, List.filter_cons, List.map_cons, List.sum_cons]
        cases p x <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          List.map_cons, List.sum_cons] <;> omega
  have h3_split := hsplit_sum π.subcubes (isLightClause G charge) (fun C => clauseNi G charge C 3)
  have h5_split := hsplit_sum π.subcubes (isLightClause G charge) (fun C => clauseNi G charge C 5)
  have hheavy : G.numV * G.numV * (H.map (fun C => clauseNi G charge C 3)).sum ≤
      9 * (H.map (fun C => clauseNi G charge C 5)).sum := by
    rw [tseitin_mul_sum_eq, tseitin_mul_sum_eq]
    refine tseitin_sum_map_le H _ _ (fun C hC => ?_)
    have hnot : isLightClause G charge C = false := by
      have hm := (List.mem_filter.mp hC).2
      cases hl : isLightClause G charge C <;> simp [hl] at hm ⊢
    have hnot' := of_decide_eq_false hnot
    by_cases hpos : 0 < clauseNi G charge C 3
    · have : ¬ (9 * clauseNi G charge C 5 ≤ G.numV * G.numV * clauseNi G charge C 3) :=
        fun h => hnot' ⟨hpos, h⟩
      omega
    · have hz : clauseNi G charge C 3 = 0 := by omega
      rw [hz, Nat.mul_zero]; exact Nat.zero_le _
  have h20 : 20 * (tseitinXi G charge 5).length ≤
      G.numV * G.numV * (tseitinXi G charge 3).length := by
    rw [hX3, hX5]
    calc 20 * (chooseNat G.numV 5 * 2 ^ (G.numE + 1 - G.numV))
        = (20 * chooseNat G.numV 5) * 2 ^ (G.numE + 1 - G.numV) := by ac_rfl
      _ ≤ (G.numV * G.numV * chooseNat G.numV 3) * 2 ^ (G.numE + 1 - G.numV) :=
          Nat.mul_le_mul_right _ (twenty_mul_chooseNat_five_le G.numV)
      _ = G.numV * G.numV * (chooseNat G.numV 3 * 2 ^ (G.numE + 1 - G.numV)) := by ac_rfl
  have hH5 : (H.map (fun C => clauseNi G charge C 5)).sum ≤
      4 * (tseitinXi G charge 5).length := by
    have h5s : (L.map (fun C => clauseNi G charge C 5)).sum +
        (H.map (fun C => clauseNi G charge C 5)).sum = 4 * (tseitinXi G charge 5).length := by
      rw [h5_split, hS5]
    omega
  have hH_mul : G.numV * G.numV * (5 * (H.map (fun C => clauseNi G charge C 3)).sum) ≤
      G.numV * G.numV * (9 * (tseitinXi G charge 3).length) := by
    calc G.numV * G.numV * (5 * (H.map (fun C => clauseNi G charge C 3)).sum)
        = 5 * (G.numV * G.numV * (H.map (fun C => clauseNi G charge C 3)).sum) := by ac_rfl
      _ ≤ 5 * (9 * (H.map (fun C => clauseNi G charge C 5)).sum) := Nat.mul_le_mul_left 5 hheavy
      _ ≤ 5 * (9 * (4 * (tseitinXi G charge 5).length)) :=
          Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left 9 hH5)
      _ = 9 * (20 * (tseitinXi G charge 5).length) := by omega
      _ ≤ 9 * (G.numV * G.numV * (tseitinXi G charge 3).length) := Nat.mul_le_mul_left 9 h20
      _ = G.numV * G.numV * (9 * (tseitinXi G charge 3).length) := by ac_rfl
  have hH_le : 5 * (H.map (fun C => clauseNi G charge C 3)).sum ≤
      9 * (tseitinXi G charge 3).length := Nat.le_of_mul_le_mul_left hH_mul (Nat.mul_pos hV hV)
  have h3s : (L.map (fun C => clauseNi G charge C 3)).sum +
      (H.map (fun C => clauseNi G charge C 3)).sum = 2 * (tseitinXi G charge 3).length := by
    rw [h3_split, hS3]
  change (tseitinXi G charge 3).length ≤ 5 * (L.map (fun C => clauseNi G charge C 3)).sum
  omega

private theorem list_sum_filter_const {α : Type} (l : List α) (p : α → Bool) (c : Nat) :
    (l.map (fun x => if p x then c else 0)).sum = (l.filter p).length * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      rw [List.map_cons, List.sum_cons, List.filter_cons, ih]
      cases p x
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      · simp only [↓reduceIte, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

private theorem list_sum_comp_inter {α : Type} [DecidableEq α]
    (Cs : List (List α)) (S : List α) (hdisj : ∀ V₁ ∈ Cs, ∀ V₂ ∈ Cs, V₁ ≠ V₂ → ∀ x, x ∈ V₁ → x ∉ V₂)
    (hCnd : Cs.Nodup) (hcov : ∀ x ∈ S, x ∈ Cs.flatten) :
    (Cs.map (fun V => (S.filter (fun x => memBool x V)).length)).sum = S.length := by
  induction S with
  | nil =>
      have hz : (Cs.map (fun _ => (0 : Nat))).sum = 0 := by
        induction Cs with | nil => rfl | cons _ _ _ => simp
      exact hz
  | cons x xs ih =>
      have hstep : ∀ (Ms : List (List α)), Ms.Nodup →
          (∀ V₁ ∈ Ms, ∀ V₂ ∈ Ms, V₁ ≠ V₂ → ∀ y, y ∈ V₁ → y ∉ V₂) →
          (Ms.map (fun V => ((x :: xs).filter (fun y => memBool y V)).length)).sum =
          (if x ∈ Ms.flatten then 1 else 0) +
            (Ms.map (fun V => (xs.filter (fun y => memBool y V)).length)).sum := by
        intro Ms hMnd hMd; induction Ms with
        | nil => simp
        | cons V rest ihr =>
            rw [List.nodup_cons] at hMnd
            simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.mem_append]
            rw [ihr hMnd.2 (fun A hA B hB =>
              hMd A (List.mem_cons_of_mem V hA) B (List.mem_cons_of_mem V hB)), List.filter_cons]
            cases hm : memBool x V
            · have hnx : x ∉ V := memBool_eq_false.mp hm
              simp only [Bool.false_eq_true, ↓reduceIte, hnx, false_or]; omega
            · have hxV : x ∈ V := memBool_eq_true.mp hm
              have hnr : x ∉ rest.flatten := fun hrf => by
                obtain ⟨W, hW, hxW⟩ := List.mem_flatten.mp hrf
                exact hMd V List.mem_cons_self W (List.mem_cons_of_mem V hW)
                  (fun heq => hMnd.1 (heq ▸ hW)) x hxV hxW
              simp only [↓reduceIte, List.length_cons, hxV, true_or, hnr]; omega
      rw [hstep Cs hCnd hdisj, List.length_cons,
        ih (fun y hy => hcov y (List.mem_cons_of_mem x hy))]
      simp only [hcov x List.mem_cons_self, ↓reduceIte]; omega

private theorem list_sum_mod2_eq_count_odd {α : Type} (l : List α) (f : α → Nat) :
    (l.map f).sum % 2 = (l.filter (fun x => decide (f x % 2 = 1))).length % 2 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      rw [List.map_cons, List.sum_cons, List.filter_cons]
      by_cases hodd : f x % 2 = 1
      · simp only [decide_eq_true hodd, ↓reduceIte, List.length_cons]; omega
      · simp only [decide_eq_false hodd, Bool.false_eq_true, ↓reduceIte]; omega

private theorem kSubsets_filter_canon {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (q : α → Bool) (k : Nat) (P : List α) (hP : P ∈ kSubsets (l.filter q) k) :
    l.filter (fun v => memBool v P) = P := by
  have h1 := kSubsets_canon_eq (l.filter q) k P (hnd.filter q) hP
  rw [List.filter_filter] at h1
  have hsub := (mem_kSubsets_props (l.filter q) k (hnd.filter q) P hP).2.2
  have hcongr : l.filter (fun v => memBool v P && q v) = l.filter (fun v => memBool v P) := by
    apply List.filter_congr; intro x _
    cases hm : memBool x P
    · rfl
    · have hqx : q x = true := (List.mem_filter.mp (hsub x (memBool_eq_true.mp hm))).2
      rw [hqx]; rfl
  rw [← hcongr]; exact h1

private theorem list_perm_three_front {α : Type} [DecidableEq α] (l : List α) (a b c : α)
    (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ rest : List α, l.Perm (a :: b :: c :: rest) := by
  have h1 := perm_cons_removeFirst ha
  have hb' : b ∈ removeFirst a l := by
    have hm := h1.subset hb; rcases List.mem_cons.mp hm with rfl | h
    · exact False.elim (hab rfl)
    · exact h
  have h2 := perm_cons_removeFirst hb'
  have hc' : c ∈ removeFirst b (removeFirst a l) := by
    have hm := h1.subset hc; rcases List.mem_cons.mp hm with rfl | h
    · exact False.elim (hac rfl)
    · have hm2 := h2.subset h; rcases List.mem_cons.mp hm2 with rfl | h'
      · exact False.elim (hbc rfl)
      · exact h'
  have h3 := perm_cons_removeFirst hc'
  exact ⟨removeFirst c (removeFirst b (removeFirst a l)),
    h1.trans ((List.Perm.cons a h2).trans (List.Perm.cons a (List.Perm.cons b h3)))⟩

private theorem sum_choose2_of_three_pos_sum_five (a b c : Nat) (rest : List Nat)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hsum : a + b + c + rest.sum = 5) :
    chooseNat a 2 + chooseNat b 2 + chooseNat c 2 + (rest.map (fun k => chooseNat k 2)).sum ≤ 3 := by
  have hsuper : ∀ xs : List Nat, (xs.map (fun k => chooseNat k 2)).sum ≤ chooseNat xs.sum 2 := by
    intro xs; induction xs with
    | nil => exact Nat.le_refl 0
    | cons x rem ih =>
        rw [List.map_cons, List.sum_cons, List.sum_cons]
        have hadd : chooseNat x 2 + chooseNat rem.sum 2 ≤ chooseNat (x + rem.sum) 2 := by
          have h1 := two_mul_chooseNat_two x
          have h2 := two_mul_chooseNat_two rem.sum
          have h3 := two_mul_chooseNat_two (x + rem.sum)
          have hle : x * (x - 1) + rem.sum * (rem.sum - 1) ≤ (x + rem.sum) * (x + rem.sum - 1) := by
            rw [Nat.add_mul]
            exact Nat.add_le_add (Nat.mul_le_mul_left x (by omega))
              (Nat.mul_le_mul_left rem.sum (by omega))
          omega
        omega
  have hr := hsuper rest
  have hrz : rest.sum = 0 ∨ rest.sum = 1 ∨ rest.sum = 2 := by omega
  rcases hrz with hr0 | hr1 | hr2
  · rw [hr0] at hr
    have hc5 : (a = 3 ∧ b = 1 ∧ c = 1) ∨ (a = 1 ∧ b = 3 ∧ c = 1) ∨ (a = 1 ∧ b = 1 ∧ c = 3) ∨
        (a = 2 ∧ b = 2 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 2) := by omega
    rcases hc5 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> (simp [chooseNat] at hr ⊢; omega)
  · rw [hr1] at hr
    have hc4 : (a = 2 ∧ b = 1 ∧ c = 1) ∨ (a = 1 ∧ b = 2 ∧ c = 1) ∨ (a = 1 ∧ b = 1 ∧ c = 2) := by omega
    rcases hc4 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> (simp [chooseNat] at hr ⊢; omega)
  · rw [hr2] at hr
    have h111 : a = 1 ∧ b = 1 ∧ c = 1 := by omega
    rcases h111 with ⟨rfl, rfl, rfl⟩; simp [chooseNat] at hr ⊢; omega

/-- **Lemma 4.13 (`n3_n5_component_estimates`, Filmus–Mahajan–Sood–Vinyals §4.3):**
If a non-tautologous clause `C` has `N_1(C) = 0` and `0 < N_3(C)`, then the edge-deleted graph
`G_C` has **exactly 3** odd-charged components `V₁, V₂, V₃`, and:
1. `N_3(C) ≤ chooseNat G.numV 3 * 2 ^ ((clauseFreeEdges G C).length + Cs.length - G.numV)`,
2. `N_3(C) * (Cs.map (fun V => (V.length - 1) * (V.length - 2))).sum ≤ 6 * N_5(C)`. -/
theorem n3_n5_component_estimates (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (C : Clause G.numE) (hnt : IsTautClause C = false)
    (hN1 : clauseNi G charge C 1 = 0) (hN3 : 0 < clauseNi G charge C 3) :
    let E := clauseFreeEdges G C
    let b' := clauseShiftCharge G charge C
    let Cs := subAllComps G E
    let oddCs := Cs.filter (fun V => xorList b' V)
    ∃ V₁ V₂ V₃ : List (Fin G.numV),
      oddCs = [V₁, V₂, V₃] ∧
      clauseNi G charge C 3 ≤ chooseNat G.numV 3 * 2 ^ (E.length + Cs.length - G.numV) ∧
      clauseNi G charge C 3 * (Cs.map (fun V => (V.length - 1) * (V.length - 2))).sum ≤
        6 * clauseNi G charge C 5 := by
  intro E b' Cs oddCs
  have hEnd : E.Nodup := (List.nodup_finRange G.numE).filter _
  obtain ⟨hCnd, hCprops, hCdisj, _, hCperm⟩ := subAllComps_props G E
  let eDim := E.length + Cs.length - G.numV
  let isVal (S : List (Fin G.numV)) : Bool := Cs.all (fun V => !xorList (flipChargeSet b' S) V)
  let validK (r : Nat) : List (List (Fin G.numV)) :=
    (kSubsets (List.finRange G.numV) r).filter isVal
  have hNi_eq : ∀ r, clauseNi G charge C r = (validK r).length * 2 ^ eDim := by
    intro r
    rw [clauseNi_eq_sum_kSubsets G charge C hnt r]
    have hmap : (kSubsets (List.finRange G.numV) r).map
        (fun S => subSolCount G (List.finRange G.numV) E (flipChargeSet b' S)) =
        (kSubsets (List.finRange G.numV) r).map (fun S => if isVal S then 2 ^ eDim else 0) := by
      apply List.map_congr_left; intro S _
      exact (subSolCount_decomp G E hEnd (flipChargeSet b' S)).2
    rw [hmap, list_sum_filter_const]
  have hpow_pos : 0 < 2 ^ eDim := Nat.pow_pos Nat.two_pos
  have hval1_zero : (validK 1).length = 0 := by
    have h := hNi_eq 1; rw [hN1] at h; rcases Nat.mul_eq_zero.mp h.symm with h0 | hp <;> omega
  have hval3_pos : 0 < (validK 3).length := by
    have h := hNi_eq 3; rw [h] at hN3
    by_contra h0; have hz : (validK 3).length = 0 := by omega
    rw [hz, Nat.zero_mul] at hN3; omega
  have hisVal_iff : ∀ S : List (Fin G.numV), S.Nodup →
      (isVal S = true ↔ ∀ V ∈ Cs,
        decide ((S.filter (fun v => memBool v V)).length % 2 = 1) = xorList b' V) := by
    intro S hSnd; dsimp only [isVal]; rw [List.all_eq_true]
    exact ⟨fun hall V hV => by
      have h1 := hall V hV; rw [xorList_flipChargeSet b' V (hCprops V hV).1 S hSnd] at h1
      cases hd : decide ((S.filter (fun v => memBool v V)).length % 2 = 1) <;>
        cases hx : xorList b' V <;> simp [hd, hx] at h1 ⊢,
      fun hall V hV => by
        rw [xorList_flipChargeSet b' V (hCprops V hV).1 S hSnd, hall V hV]
        cases xorList b' V <;> decide⟩
  cases hv3 : validK 3 with
  | nil => rw [hv3] at hval3_pos; simp at hval3_pos
  | cons S₀ _ =>
      obtain ⟨hS₀k, hS₀val⟩ := List.mem_filter.mp (show S₀ ∈ validK 3 by rw [hv3]; exact List.mem_cons_self)
      obtain ⟨hS₀len, hS₀nd, _⟩ := mem_kSubsets_props _ 3 (List.nodup_finRange G.numV) S₀ hS₀k
      have hS₀par := (hisVal_iff S₀ hS₀nd).mp hS₀val
      have hsum_S₀ : (Cs.map (fun V => (S₀.filter (fun v => memBool v V)).length)).sum = 3 := by
        rw [list_sum_comp_inter Cs S₀ hCdisj hCnd
          (fun v _ => hCperm.symm.subset (List.mem_finRange v)), hS₀len]
      have hodd_le_3 : oddCs.length ≤ 3 := by
        have hgen : ∀ (Ms : List (List (Fin G.numV))),
            (∀ V ∈ Ms, xorList b' V = true → 1 ≤ (S₀.filter (fun v => memBool v V)).length) →
            (Ms.filter (fun V => xorList b' V)).length ≤
              (Ms.map (fun V => (S₀.filter (fun v => memBool v V)).length)).sum := by
          intro Ms hall; induction Ms with
          | nil => simp
          | cons V rest ih =>
              rw [List.filter_cons, List.map_cons, List.sum_cons]
              have ihr := ih (fun W hW => hall W (List.mem_cons_of_mem V hW))
              cases hb : xorList b' V
              · simp only [Bool.false_eq_true, ↓reduceIte]; omega
              · simp only [↓reduceIte, List.length_cons]; have := hall V List.mem_cons_self hb; omega
        have := hgen Cs (fun V hV hb => by
          have hp := hS₀par V hV; rw [hb] at hp; have := of_decide_eq_true hp; omega)
        dsimp only [oddCs]; omega
      have hodd_mod2 : oddCs.length % 2 = 1 := by
        have hm := list_sum_mod2_eq_count_odd Cs (fun V => (S₀.filter (fun v => memBool v V)).length)
        rw [hsum_S₀, List.filter_congr (fun V hV => hS₀par V hV)] at hm; exact hm.symm
      have hodd_ne_1 : oddCs.length ≠ 1 := by
        intro h1
        match hodd_eq : oddCs with
        | [] => simp at h1
        | _ :: _ :: _ => simp at h1
        | [V₁] =>
            obtain ⟨hV₁Cs, hV₁b⟩ := List.mem_filter.mp
              (show V₁ ∈ Cs.filter (fun V => xorList b' V) by change V₁ ∈ oddCs; rw [hodd_eq]; simp)
            cases hV₁_eq : V₁ with
            | nil => exact (hCprops V₁ hV₁Cs).2.1 hV₁_eq
            | cons v₁ _ =>
                have hv₁V₁ : v₁ ∈ V₁ := by rw [hV₁_eq]; exact List.mem_cons_self
                have hflt1 : (List.finRange G.numV).filter (fun v => decide (v = v₁)) = [v₁] := by
                  have hperm : ((List.finRange G.numV).filter (fun v => decide (v = v₁))).Perm [v₁] := by
                    rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (List.nodup_singleton _)]
                    intro v; simp
                  have hlen := hperm.length_eq
                  match hf : (List.finRange G.numV).filter (fun v => decide (v = v₁)) with
                  | [x] =>
                      have hx : x ∈ [v₁] := hperm.subset (by rw [hf]; exact List.mem_cons_self)
                      rw [List.mem_singleton.mp hx]
                  | [] | _ :: _ :: _ => rw [hf] at hlen; simp at hlen
                have hmem1 : [v₁] ∈ kSubsets (List.finRange G.numV) 1 := by
                  rw [← hflt1]; exact filter_mem_kSubsets _ _ 1 (by rw [hflt1]; rfl)
                have hval1 : isVal [v₁] = true :=
                  (hisVal_iff [v₁] (List.nodup_singleton v₁)).mpr (fun W hW => by
                    by_cases hWV : W = V₁
                    · subst hWV; rw [List.filter_cons, memBool_eq_true.mpr hv₁V₁, List.filter_nil]
                      simp only [↓reduceIte, List.length_singleton, hV₁b]; rfl
                    · have hWb : xorList b' W = false := by
                        cases hw : xorList b' W
                        · rfl
                        · exfalso; have hWodd : W ∈ oddCs := List.mem_filter.mpr ⟨hW, hw⟩
                          rw [hodd_eq, List.mem_singleton] at hWodd; exact hWV hWodd
                      rw [List.filter_cons,
                        memBool_eq_false.mpr (hCdisj V₁ hV₁Cs W hW (Ne.symm hWV) v₁ hv₁V₁),
                        List.filter_nil]
                      simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil, hWb]; rfl)
                have hpos : 0 < (validK 1).length :=
                  List.length_pos_of_mem (List.mem_filter.mpr ⟨hmem1, hval1⟩)
                omega
      have hodd_len : oddCs.length = 3 := by omega
      match hodd_eq : oddCs with
      | [V₁, V₂, V₃] =>
          refine ⟨V₁, V₂, V₃, rfl, ?_, ?_⟩
          · rw [hNi_eq 3]; apply Nat.mul_le_mul_right
            have hfl := List.length_filter_le isVal (kSubsets (List.finRange G.numV) 3)
            rwa [kSubsets_length, List.length_finRange] at hfl
          · have hodd_nd : [V₁, V₂, V₃].Nodup := by rw [← hodd_eq]; exact hCnd.filter _
            have hVin : ∀ V ∈ [V₁, V₂, V₃], V ∈ Cs ∧ xorList b' V = true := fun V hV =>
              List.mem_filter.mp (show V ∈ Cs.filter (fun W => xorList b' W) by
                change V ∈ oddCs; rw [hodd_eq]; exact hV)
            have hV₁_in := hVin V₁ (by simp); have hV₂_in := hVin V₂ (by simp)
            have hV₃_in := hVin V₃ (by simp)
            rw [List.nodup_cons, List.nodup_cons] at hodd_nd
            obtain ⟨restCs, hCs_perm3⟩ := list_perm_three_front Cs V₁ V₂ V₃ hV₁_in.1 hV₂_in.1 hV₃_in.1
              (fun h => hodd_nd.1 (by simp [h])) (fun h => hodd_nd.1 (by simp [h]))
              (fun h => hodd_nd.2.1 (by simp [h]))
            rw [hNi_eq 3, hNi_eq 5]
            suffices hcore :
                (validK 3).length * (Cs.map (fun V => (V.length - 1) * (V.length - 2))).sum ≤
                  6 * (validK 5).length by
              calc ((validK 3).length * 2 ^ eDim) *
                    (Cs.map (fun V => (V.length - 1) * (V.length - 2))).sum
                  = ((validK 3).length * (Cs.map (fun V => (V.length - 1) * (V.length - 2))).sum) *
                      2 ^ eDim := by ac_rfl
                _ ≤ (6 * (validK 5).length) * 2 ^ eDim := Nat.mul_le_mul_right _ hcore
                _ = 6 * ((validK 5).length * 2 ^ eDim) := by ac_rfl
            have hS3_le1 : ∀ S ∈ validK 3, ∀ V ∈ Cs,
                (S.filter (fun v => memBool v V)).length ≤ 1 := by
              intro S hS V hV
              obtain ⟨hSk, hSval⟩ := List.mem_filter.mp hS
              obtain ⟨hSlen, hSnd, _⟩ := mem_kSubsets_props _ 3 (List.nodup_finRange G.numV) S hSk
              have hpar := (hisVal_iff S hSnd).mp hSval
              have hp1 := of_decide_eq_true ((hpar V₁ hV₁_in.1).trans hV₁_in.2)
              have hp2 := of_decide_eq_true ((hpar V₂ hV₂_in.1).trans hV₂_in.2)
              have hp3 := of_decide_eq_true ((hpar V₃ hV₃_in.1).trans hV₃_in.2)
              have hsum := list_sum_comp_inter Cs S hCdisj hCnd
                (fun v _ => hCperm.symm.subset (List.mem_finRange v))
              rw [hSlen, (hCs_perm3.map (fun W => (S.filter (fun v => memBool v W)).length)).sum_eq]
                at hsum
              simp only [List.map_cons, List.sum_cons] at hsum
              have hm := hCs_perm3.subset hV; simp only [List.mem_cons] at hm
              rcases hm with rfl | rfl | rfl | hr
              · omega
              · omega
              · omega
              · have hle := (perm_cons_removeFirst hr).map (fun W => (S.filter (fun v => memBool v W)).length)
                rw [hle.sum_eq, List.map_cons, List.sum_cons] at hsum; omega
            let canon (xs : List (Fin G.numV)) : List (Fin G.numV) :=
              (List.finRange G.numV).filter (fun v => memBool v xs)
            let remV (S V : List (Fin G.numV)) : List (Fin G.numV) :=
              (List.finRange G.numV).filter (fun v => memBool v V && !memBool v S)
            let Pairs : List (List (Fin G.numV) × List (Fin G.numV)) :=
              (validK 3).flatMap (fun S =>
                (Cs.flatMap (fun V => kSubsets (remV S V) 2)).map (fun P => (S, P)))
            have hremV_len : ∀ S ∈ validK 3, ∀ V ∈ Cs, V.length - 1 ≤ (remV S V).length := by
              intro S hS V hV
              have hSnd := (mem_kSubsets_props _ 3 (List.nodup_finRange _) S
                (List.mem_filter.mp hS).1).2.1
              have hperm_in : ((List.finRange G.numV).filter
                  (fun v => memBool v V && memBool v S)).Perm (S.filter (fun v => memBool v V)) := by
                rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (hSnd.filter _)]
                intro v; simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
                  memBool_eq_true]; exact ⟨fun ⟨a, b⟩ => ⟨b, a⟩, fun ⟨b, a⟩ => ⟨a, b⟩⟩
              have hperm_V : ((List.finRange G.numV).filter (fun v => memBool v V)).Perm V := by
                rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (hCprops V hV).1]
                intro v; simp only [List.mem_filter, List.mem_finRange, true_and, memBool_eq_true]
              have hp := (list_filter_split_perm ((List.finRange G.numV).filter
                (fun v => memBool v V)) (fun v => memBool v S)).length_eq
              rw [List.length_append, List.filter_filter, List.filter_filter,
                List.filter_congr (q := fun v => memBool v V && memBool v S) (fun _ _ => Bool.and_comm _ _),
                List.filter_congr (q := fun v => memBool v V && !memBool v S) (fun _ _ => Bool.and_comm _ _),
                hperm_in.length_eq, hperm_V.length_eq] at hp
              dsimp only [remV]; have := hS3_le1 S hS V hV; omega
            have hPairs_lb : (validK 3).length *
                (Cs.map (fun V => (V.length - 1) * (V.length - 2))).sum ≤ 2 * Pairs.length := by
              dsimp only [Pairs]
              rw [tseitin_length_flatMap_eq_sum, ← tseitin_map_const_sum (validK 3), tseitin_mul_sum_eq]
              refine tseitin_sum_map_le (validK 3) _ _ (fun S hS => ?_)
              rw [List.length_map, tseitin_length_flatMap_eq_sum, tseitin_mul_sum_eq]
              refine tseitin_sum_map_le Cs _ _ (fun V hV => ?_)
              rw [kSubsets_length, two_mul_chooseNat_two]
              have hr := hremV_len S hS V hV; exact Nat.mul_le_mul hr (by omega)
            let psi (sp : List (Fin G.numV) × List (Fin G.numV)) := (canon (sp.1 ++ sp.2), sp.2)
            let Img : List (List (Fin G.numV) × List (Fin G.numV)) :=
              (validK 5).flatMap (fun T =>
                (Cs.flatMap (fun V => kSubsets (T.filter (fun v => memBool v V)) 2)).map (fun P => (T, P)))
            have hPairs_nd : Pairs.Nodup := by
              refine tseitin_nodup_flatMap (validK 3) _
                ((kSubsets_nodup _ 3 (List.nodup_finRange _)).filter _)
                (fun S _ => (tseitin_nodup_flatMap Cs _ hCnd
                  (fun V _ => kSubsets_nodup _ 2 ((List.nodup_finRange _).filter _))
                  (fun A hA B hB hne P hPA hPB => ?_)).map (fun _ _ h => by cases h; rfl))
                (fun _ _ _ _ hne _ h1 h2 => by
                  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; obtain ⟨_, _, heq⟩ := List.mem_map.mp h2
                  cases heq; exact hne rfl)
              obtain ⟨hPlen, _, hPsubA⟩ := mem_kSubsets_props _ 2 ((List.nodup_finRange _).filter _) P hPA
              obtain ⟨_, _, hPsubB⟩ := mem_kSubsets_props _ 2 ((List.nodup_finRange _).filter _) P hPB
              cases P with
              | nil => simp at hPlen
              | cons x _ =>
                  have hxA := (Bool.and_eq_true_iff.mp (List.mem_filter.mp (hPsubA x List.mem_cons_self)).2).1
                  have hxB := (Bool.and_eq_true_iff.mp (List.mem_filter.mp (hPsubB x List.mem_cons_self)).2).1
                  exact hCdisj A hA B hB hne x (memBool_eq_true.mp hxA) (memBool_eq_true.mp hxB)
            have hpsi_inj : ∀ p₁ ∈ Pairs, ∀ p₂ ∈ Pairs, psi p₁ = psi p₂ → p₁ = p₂ := by
              intro ⟨S₁, P₁⟩ h1 ⟨S₂, P₂⟩ h2 heq; dsimp only [psi] at heq
              have hPeq : P₁ = P₂ := congrArg Prod.snd heq
              have hTeq : canon (S₁ ++ P₁) = canon (S₂ ++ P₂) := congrArg Prod.fst heq
              subst hPeq
              have hdisj_SP : ∀ S P, (S, P) ∈ Pairs →
                  S ∈ kSubsets (List.finRange G.numV) 3 ∧ ∀ v ∈ P, v ∉ S := fun S P hSP => by
                obtain ⟨S', hS', hM⟩ := List.mem_flatMap.mp hSP
                obtain ⟨P', hP', heq'⟩ := List.mem_map.mp hM; cases heq'
                obtain ⟨V, _, hPV⟩ := List.mem_flatMap.mp hP'
                refine ⟨(List.mem_filter.mp hS').1, fun v hv => ?_⟩
                have hns := (Bool.and_eq_true_iff.mp (List.mem_filter.mp
                  ((mem_kSubsets_props _ 2 ((List.nodup_finRange _).filter _) P hPV).2.2 v hv)).2).2
                exact memBool_eq_false.mp (by cases h : memBool v S <;> simp [h] at hns ⊢)
              obtain ⟨hS₁k, hd1⟩ := hdisj_SP S₁ P₁ h1; obtain ⟨hS₂k, hd2⟩ := hdisj_SP S₂ P₁ h2
              have hS₁eq : S₁ = S₂ := by
                rw [← kSubsets_canon_eq (List.finRange G.numV) 3 S₁ (List.nodup_finRange _) hS₁k,
                    ← kSubsets_canon_eq (List.finRange G.numV) 3 S₂ (List.nodup_finRange _) hS₂k]
                apply List.filter_congr; intro v _
                have hTc : v ∈ canon (S₁ ++ P₁) ↔ v ∈ canon (S₂ ++ P₁) := by rw [hTeq]
                dsimp only [canon] at hTc
                simp only [List.mem_filter, List.mem_finRange, true_and, memBool_eq_true,
                  List.mem_append] at hTc
                exact Bool.eq_iff_iff.mpr (by
                  rw [memBool_eq_true, memBool_eq_true]
                  exact ⟨fun hv1 => (hTc.mp (Or.inl hv1)).resolve_right (fun hp => hd1 v hp hv1),
                         fun hv2 => (hTc.mpr (Or.inl hv2)).resolve_right (fun hp => hd2 v hp hv2)⟩)
              rw [hS₁eq]
            have hpsi_sub : ∀ tp ∈ Pairs.map psi, tp ∈ Img := by
              intro tp htp
              obtain ⟨⟨S, P⟩, hSP, rfl⟩ := List.mem_map.mp htp
              obtain ⟨S', hS', hM⟩ := List.mem_flatMap.mp hSP
              obtain ⟨P', hP', heq'⟩ := List.mem_map.mp hM; cases heq'
              obtain ⟨V, hV, hPV⟩ := List.mem_flatMap.mp hP'
              obtain ⟨hSk, hSval⟩ := List.mem_filter.mp hS'
              obtain ⟨hSlen, hSnd, _⟩ := mem_kSubsets_props _ 3 (List.nodup_finRange _) S hSk
              obtain ⟨hPlen, hPnd, hPsub⟩ := mem_kSubsets_props _ 2 ((List.nodup_finRange _).filter _) P hPV
              have hP_V : ∀ v ∈ P, v ∈ V ∧ v ∉ S := fun v hv => by
                have hm := Bool.and_eq_true_iff.mp (List.mem_filter.mp (hPsub v hv)).2
                exact ⟨memBool_eq_true.mp hm.1,
                  memBool_eq_false.mp (by cases h : memBool v S <;> simp [h] at hm ⊢)⟩
              have hSP_nd : (S ++ P).Nodup :=
                List.nodup_append.mpr ⟨hSnd, hPnd, fun a ha b hb heq => (hP_V b hb).2 (heq ▸ ha)⟩
              have hT_perm : (canon (S ++ P)).Perm (S ++ P) := by
                rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) hSP_nd]
                intro v; simp only [List.mem_filter, List.mem_finRange, true_and, memBool_eq_true]
              have hT_mem : canon (S ++ P) ∈ validK 5 := List.mem_filter.mpr
                ⟨filter_mem_kSubsets (List.finRange G.numV) _ 5
                  (by rw [hT_perm.length_eq, List.length_append, hSlen, hPlen]),
                 (hisVal_iff _ ((List.nodup_finRange _).filter _)).mpr (fun W hW => by
                  rw [(hT_perm.filter (fun v => memBool v W)).length_eq, List.filter_append, List.length_append]
                  have hP_mod : (P.filter (fun v => memBool v W)).length % 2 = 0 := by
                    by_cases hWV : W = V
                    · subst hWV; rw [List.filter_eq_self.mpr (fun v hv => memBool_eq_true.mpr (hP_V v hv).1), hPlen]
                    · rw [List.filter_eq_nil_iff.mpr (fun v hv => by
                        rw [memBool_eq_false.mpr (hCdisj V hV W hW (Ne.symm hWV) v (hP_V v hv).1)]
                        exact Bool.false_ne_true)]; rfl
                  have hmod : ((S.filter (fun v => memBool v W)).length +
                      (P.filter (fun v => memBool v W)).length) % 2 =
                      (S.filter (fun v => memBool v W)).length % 2 := by omega
                  rw [hmod]; exact (hisVal_iff S hSnd).mp hSval W hW)⟩
              have hP_in_TV : P ∈ kSubsets ((canon (S ++ P)).filter (fun v => memBool v V)) 2 := by
                have hfltP : ((canon (S ++ P)).filter (fun v => memBool v V)).filter
                    (fun v => memBool v P) = P := by
                  dsimp only [canon]; rw [List.filter_filter, List.filter_filter]
                  rw [List.filter_congr (q := fun v => memBool v P) (fun v _ => by
                    cases hm : memBool v P
                    · rfl
                    · have hvP := memBool_eq_true.mp hm
                      simp [memBool_eq_true.mpr (hP_V v hvP).1,
                        memBool_eq_true.mpr (List.mem_append.mpr (Or.inr hvP))]),
                    kSubsets_filter_canon (List.finRange G.numV) (List.nodup_finRange _) _ 2 P hPV]
                have hmem := filter_mem_kSubsets ((canon (S ++ P)).filter (fun v => memBool v V))
                  (fun v => memBool v P) 2 (by rw [hfltP, hPlen])
                rwa [hfltP] at hmem
              exact List.mem_flatMap.mpr ⟨canon (S ++ P), hT_mem,
                List.mem_map.mpr ⟨P, List.mem_flatMap.mpr ⟨V, hV, hP_in_TV⟩, rfl⟩⟩
            have hImg_ub : Img.length ≤ 3 * (validK 5).length := by
              dsimp only [Img]; rw [tseitin_length_flatMap_eq_sum]
              have h1 := tseitin_sum_le_mul_const (validK 5)
                (fun T => ((Cs.flatMap (fun V => kSubsets (T.filter (fun v => memBool v V)) 2)).map
                  (fun P => (T, P))).length) 3 (fun T hT => by
                  rw [List.length_map, tseitin_length_flatMap_eq_sum]
                  obtain ⟨hTk, hTval⟩ := List.mem_filter.mp hT
                  obtain ⟨hTlen, hTnd, _⟩ := mem_kSubsets_props _ 5 (List.nodup_finRange _) T hTk
                  have hpar := (hisVal_iff T hTnd).mp hTval
                  have hp1 : 1 ≤ (T.filter (fun v => memBool v V₁)).length := by
                    have := of_decide_eq_true ((hpar V₁ hV₁_in.1).trans hV₁_in.2); omega
                  have hp2 : 1 ≤ (T.filter (fun v => memBool v V₂)).length := by
                    have := of_decide_eq_true ((hpar V₂ hV₂_in.1).trans hV₂_in.2); omega
                  have hp3 : 1 ≤ (T.filter (fun v => memBool v V₃)).length := by
                    have := of_decide_eq_true ((hpar V₃ hV₃_in.1).trans hV₃_in.2); omega
                  have hsum := list_sum_comp_inter Cs T hCdisj hCnd
                    (fun v _ => hCperm.symm.subset (List.mem_finRange v))
                  rw [hTlen, (hCs_perm3.map (fun W => (T.filter (fun v => memBool v W)).length)).sum_eq] at hsum
                  simp only [List.map_cons, List.sum_cons] at hsum
                  rw [List.map_congr_left (g := fun V => chooseNat (T.filter (fun v => memBool v V)).length 2)
                      (fun V _ => kSubsets_length _ 2),
                    (hCs_perm3.map (fun V => chooseNat (T.filter (fun v => memBool v V)).length 2)).sum_eq]
                  simp only [List.map_cons, List.sum_cons]
                  have hmap_comp : restCs.map (fun V => chooseNat (T.filter (fun v => memBool v V)).length 2) =
                      (restCs.map (fun V => (T.filter (fun v => memBool v V)).length)).map
                        (fun k => chooseNat k 2) := by
                    rw [List.map_map]; rfl
                  rw [hmap_comp]
                  have hres := sum_choose2_of_three_pos_sum_five _ _ _ _ hp1 hp2 hp3
                    (by simpa [Nat.add_assoc] using hsum)
                  omega)
              omega
            have hPairs_ub : Pairs.length ≤ 3 * (validK 5).length := by
              have h1 := nodup_length_le_of_subset (Pairs.map psi) Img
                (tseitin_nodup_map_inj Pairs psi hPairs_nd hpsi_inj) hpsi_sub
              rw [List.length_map] at h1; exact Nat.le_trans h1 hImg_ub
            omega
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hodd_len

/-- **Lemma 4.14 (`light_clause_wide`, Filmus–Mahajan–Sood–Vinyals §4.3):**
For any `(cNum / cDen)`-edge-expander `G` with `80 ≤ G.numV`, every non-tautologous light clause
`C` with `N_1(C) = 0` must touch at least `cNum * G.numV / (10 * cDen)` edges:
`cNum * G.numV ≤ 10 * cDen * (clauseFixedEdges G C).length`. -/
theorem light_clause_wide (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hV : 80 ≤ G.numV) (cNum cDen : Nat)
    (hexp : ∀ S : List (Fin G.numV), S.Nodup → 2 * S.length ≤ G.numV →
      cNum * S.length ≤ cDen * (cutEdges G S).length)
    (C : Clause G.numE) (hnt : IsTautClause C = false)
    (hN1 : clauseNi G charge C 1 = 0) (hlight : isLightClause G charge C = true) :
    cNum * G.numV ≤ 10 * cDen * (clauseFixedEdges G C).length := by
  have ⟨hN3_pos, hN5_le⟩ := of_decide_eq_true hlight
  let E := clauseFreeEdges G C
  let fixE := clauseFixedEdges G C
  let Cs := subAllComps G E
  obtain ⟨hCnd, hCprops, hCdisj, _, hCperm⟩ := subAllComps_props G E
  obtain ⟨_, _, _, _, _, hN5_ge⟩ :=
    n3_n5_component_estimates G charge C hnt hN1 hN3_pos
  have hsum_le : 3 * (Cs.map (fun V => (V.length - 1) * (V.length - 2))).sum ≤
      2 * (G.numV * G.numV) := by
    have hmul : clauseNi G charge C 3 *
        (3 * (Cs.map (fun V => (V.length - 1) * (V.length - 2))).sum) ≤
        clauseNi G charge C 3 * (2 * (G.numV * G.numV)) := by
      calc clauseNi G charge C 3 *
            (3 * (Cs.map (fun V => (V.length - 1) * (V.length - 2))).sum)
          = 3 * (clauseNi G charge C 3 *
              (Cs.map (fun V => (V.length - 1) * (V.length - 2))).sum) := by ac_rfl
        _ ≤ 3 * (6 * clauseNi G charge C 5) := Nat.mul_le_mul_left 3 hN5_ge
        _ = 2 * (9 * clauseNi G charge C 5) := by omega
        _ ≤ 2 * (G.numV * G.numV * clauseNi G charge C 3) := Nat.mul_le_mul_left 2 hN5_le
        _ = clauseNi G charge C 3 * (2 * (G.numV * G.numV)) := by ac_rfl
    exact Nat.le_of_mul_le_mul_left hmul hN3_pos
  have hcomp_small : ∀ V ∈ Cs, 6 * V.length ≤ 5 * G.numV := by
    intro V hVmem
    have hV_le_sum : (V.length - 1) * (V.length - 2) ≤
        (Cs.map (fun W => (W.length - 1) * (W.length - 2))).sum := by
      rw [((perm_cons_removeFirst hVmem).map (fun W => (W.length - 1) * (W.length - 2))).sum_eq,
        List.map_cons, List.sum_cons]; omega
    by_contra hbig
    let t := G.numV - 80; have hn_eq : G.numV = t + 80 := by omega
    have h108 : 108 * ((V.length - 1) * (V.length - 2)) =
        3 * ((6 * V.length - 6) * (6 * V.length - 12)) := by
      have hc : (108 : Nat) = 3 * (6 * 6) := rfl
      calc 108 * ((V.length - 1) * (V.length - 2))
          = 3 * ((6 * (V.length - 1)) * (6 * (V.length - 2))) := by rw [hc]; ac_rfl
        _ = 3 * ((6 * V.length - 6) * (6 * V.length - 12)) := by
            rw [show 6 * (V.length - 1) = 6 * V.length - 6 by omega,
              show 6 * (V.length - 2) = 6 * V.length - 12 by omega]
    have hlb : 3 * ((5 * t + 395) * (5 * t + 389)) ≤
        3 * ((6 * V.length - 6) * (6 * V.length - 12)) :=
      Nat.mul_le_mul_left 3 (Nat.mul_le_mul (by omega) (by omega))
    have hsq1 : (t + 80) * (t + 80) = t * t + 160 * t + 6400 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    have hsq2 : (5 * t + 395) * (5 * t + 389) = 25 * (t * t) + 3920 * t + 153655 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add,
        show 5 * t * (5 * t) = 25 * (t * t) by rw [show (25 : Nat) = 5 * 5 from rfl]; ac_rfl,
        show 5 * t * 389 = 1945 * t by rw [show (1945 : Nat) = 5 * 389 from rfl]; ac_rfl,
        show 395 * (5 * t) = 1975 * t by rw [show (1975 : Nat) = 395 * 5 from rfl]; ac_rfl]; omega
    have hstrict : 72 * ((t + 80) * (t + 80)) < 3 * ((5 * t + 395) * (5 * t + 389)) := by
      rw [hsq1, hsq2]; omega
    have hub : 108 * ((V.length - 1) * (V.length - 2)) ≤ 72 * ((t + 80) * (t + 80)) := by
      rw [← hn_eq]; omega
    omega
  have hcomp_exp : ∀ V ∈ Cs, cNum * V.length ≤ 5 * cDen * (cutEdges G V).length := by
    intro V hVmem; have hVnd := (hCprops V hVmem).1
    by_cases hhalf : 2 * V.length ≤ G.numV
    · exact Nat.le_trans (hexp V hVnd hhalf) (by
        calc cDen * (cutEdges G V).length = 1 * (cDen * (cutEdges G V).length) := by omega
          _ ≤ 5 * (cDen * (cutEdges G V).length) := Nat.mul_le_mul_right _ (by omega)
          _ = 5 * cDen * (cutEdges G V).length := by ac_rfl)
    · let Vc := (List.finRange G.numV).filter (fun v => !memBool v V)
      have hV_sub_len : V.length + Vc.length = G.numV := by
        have hperm_in : ((List.finRange G.numV).filter (fun v => memBool v V)).Perm V := by
          rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange G.numV).filter _) hVnd]
          intro v; simp only [List.mem_filter, List.mem_finRange, true_and, memBool_eq_true]
        have hp := (list_filter_split_perm (List.finRange G.numV) (fun v => memBool v V)).length_eq
        rw [List.length_finRange, List.length_append, hperm_in.length_eq] at hp; exact hp.symm
      have hcut_eq : cutEdges G Vc = cutEdges G V := by
        dsimp only [cutEdges]; apply List.filter_congr; intro e _
        have hm : ∀ x : Fin G.numV, memBool x Vc = !memBool x V := fun x => by
          cases h1 : memBool x V
          · exact memBool_eq_true.mpr (List.mem_filter.mpr ⟨List.mem_finRange _, by simp [h1]⟩)
          · exact memBool_eq_false.mpr (fun hm => by
              have := (List.mem_filter.mp hm).2; rw [h1] at this; cases this)
        rw [hm _, hm _]
        cases memBool (G.endpoints e).1 V <;> cases memBool (G.endpoints e).2 V <;> decide
      have h1 := hexp Vc ((List.nodup_finRange G.numV).filter _) (by omega)
      rw [hcut_eq] at h1
      have hV_le_5Vc : V.length ≤ 5 * Vc.length := by have := hcomp_small V hVmem; omega
      calc cNum * V.length ≤ cNum * (5 * Vc.length) := Nat.mul_le_mul_left cNum hV_le_5Vc
        _ = 5 * (cNum * Vc.length) := by ac_rfl
        _ ≤ 5 * (cDen * (cutEdges G V).length) := Nat.mul_le_mul_left 5 h1
        _ = 5 * cDen * (cutEdges G V).length := by ac_rfl
  have hsum_len : (Cs.map List.length).sum = G.numV := by
    rw [tseitin_sum_len_eq_flatten, hCperm.length_eq, List.length_finRange]
  have hcut_eq_fix : ∀ V ∈ Cs, (cutEdges G V).length =
      (fixE.filter (fun e => xor (memBool (G.endpoints e).1 V) (memBool (G.endpoints e).2 V))).length := by
    intro V hVmem
    have hp := ((clauseFixed_free_perm G C).filter
      (fun e => xor (memBool (G.endpoints e).1 V) (memBool (G.endpoints e).2 V)))
    rw [List.filter_append] at hp; have hlen := hp.length_eq; rw [List.length_append] at hlen
    have hsub0 := (hCprops V hVmem).2.2.2
    dsimp only [cutEdges, subCutEdges] at hsub0 ⊢; change _ = _ at hlen; rw [hsub0] at hlen
    simpa using hlen
  have hsum_cuts : (Cs.map (fun V => (cutEdges G V).length)).sum ≤ 2 * fixE.length := by
    rw [List.map_congr_left hcut_eq_fix,
      tseitin_double_count_filter Cs fixE
        (fun V e => xor (memBool (G.endpoints e).1 V) (memBool (G.endpoints e).2 V))]
    have hdeg2 : ∀ e ∈ fixE, (Cs.filter (fun V =>
        xor (memBool (G.endpoints e).1 V) (memBool (G.endpoints e).2 V))).length ≤ 2 := fun e _ => by
      let u := (G.endpoints e).1; let w := (G.endpoints e).2
      have hle : ∀ (Ms : List (List (Fin G.numV))),
          (Ms.filter (fun V => xor (memBool u V) (memBool w V))).length ≤
          (Ms.filter (fun V => memBool u V)).length + (Ms.filter (fun V => memBool w V)).length := by
        intro Ms; induction Ms with
        | nil => simp
        | cons V r ih =>
            rw [List.filter_cons, List.filter_cons, List.filter_cons]
            cases memBool u V <;> cases memBool w V <;>
              (simp only [Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.not_false,
                Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega)
      have hatmost1 : ∀ x : Fin G.numV, (Cs.filter (fun V => memBool x V)).length ≤ 1 := fun x => by
        match hf : Cs.filter (fun V => memBool x V) with
        | [] | [_] => simp
        | A :: B :: _ =>
            exfalso; have hndF : (Cs.filter (fun V => memBool x V)).Nodup := hCnd.filter _
            rw [hf, List.nodup_cons] at hndF
            have hA := List.mem_filter.mp (by rw [hf]; exact List.mem_cons_self)
            have hB := List.mem_filter.mp (by rw [hf]; exact List.mem_cons_of_mem A List.mem_cons_self)
            exact hCdisj A hA.1 B hB.1 (fun h => hndF.1 (by simp [h])) x
              (memBool_eq_true.mp hA.2) (memBool_eq_true.mp hB.2)
      exact Nat.le_trans (hle Cs) (Nat.add_le_add (hatmost1 u) (hatmost1 w))
    simpa [Nat.mul_comm] using tseitin_sum_le_mul_const fixE _ 2 hdeg2
  have hsum_exp : cNum * (Cs.map List.length).sum ≤
      5 * cDen * (Cs.map (fun V => (cutEdges G V).length)).sum := by
    rw [tseitin_mul_sum_eq, tseitin_mul_sum_eq]; exact tseitin_sum_map_le Cs _ _ hcomp_exp
  rw [hsum_len] at hsum_exp
  calc cNum * G.numV ≤ 5 * cDen * (Cs.map (fun V => (cutEdges G V).length)).sum := hsum_exp
    _ ≤ 5 * cDen * (2 * fixE.length) := Nat.mul_le_mul_left _ hsum_cuts
    _ = 10 * cDen * fixE.length := by ac_rfl

/-- **Lemma 4.15 (`light_clause_n3_upper_bound`, Filmus–Mahajan–Sood–Vinyals §4.3):**
For any non-tautologous clause `C` with `N_1(C) = 0`, `0 < N_3(C)`, and
`G.numV ≤ (clauseFixedEdges G C).length` on a connected odd-charged graph `G`,
`N_3(C) * 2 ^ ((clauseFixedEdges G C).length - G.numV) ≤ (tseitinXi G charge 3).length`. -/
theorem light_clause_n3_upper_bound (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hconn : IsConnected G) (hV : 1 ≤ G.numV) (hodd : totalCharge G charge = true)
    (C : Clause G.numE) (hnt : IsTautClause C = false)
    (hN1 : clauseNi G charge C 1 = 0) (hN3 : 0 < clauseNi G charge C 3)
    (hwide : G.numV ≤ (clauseFixedEdges G C).length) :
    clauseNi G charge C 3 * 2 ^ ((clauseFixedEdges G C).length - G.numV) ≤
      (tseitinXi G charge 3).length := by
  let E := clauseFreeEdges G C
  let Cs := subAllComps G E
  obtain ⟨_, hCprops, _, _, hCperm⟩ := subAllComps_props G E
  obtain ⟨_, _, _, _, hN3_le, _⟩ := n3_n5_component_estimates G charge C hnt hN1 hN3
  have hX3 := (tseitin_Xi_card G charge hconn hV hodd 3 rfl).2
  have hsum_Cs : (Cs.map List.length).sum = G.numV := by
    rw [tseitin_sum_len_eq_flatten, hCperm.length_eq, List.length_finRange]
  have hk_le_n : Cs.length ≤ G.numV := by
    have h1 : Cs.length = (Cs.map (fun _ => (1 : Nat))).sum := by
      rw [tseitin_map_const_sum, Nat.mul_one]
    have h2 : (Cs.map (fun _ => (1 : Nat))).sum ≤ (Cs.map List.length).sum :=
      tseitin_sum_map_le Cs _ _ (fun V hV => by
        cases h : V with
        | nil => exact False.elim ((hCprops V hV).2.1 h)
        | cons _ _ => simp)
    exact Nat.le_trans (h1 ▸ h2) (Nat.le_of_eq hsum_Cs)
  have hEF : E.length + (clauseFixedEdges G C).length = G.numE := clauseFixed_free_len G C
  have hge := (subSolCount_decomp G E ((List.nodup_finRange G.numE).filter _) charge).1
  have hexp_le : (E.length + Cs.length - G.numV) + ((clauseFixedEdges G C).length - G.numV) ≤
      G.numE + 1 - G.numV := by omega
  rw [hX3]
  calc clauseNi G charge C 3 * 2 ^ ((clauseFixedEdges G C).length - G.numV)
      ≤ (chooseNat G.numV 3 * 2 ^ (E.length + Cs.length - G.numV)) *
          2 ^ ((clauseFixedEdges G C).length - G.numV) := Nat.mul_le_mul_right _ hN3_le
    _ = chooseNat G.numV 3 * (2 ^ (E.length + Cs.length - G.numV) *
          2 ^ ((clauseFixedEdges G C).length - G.numV)) := by ac_rfl
    _ = chooseNat G.numV 3 *
          2 ^ ((E.length + Cs.length - G.numV) + ((clauseFixedEdges G C).length - G.numV)) := by
          rw [← Nat.pow_add]
    _ ≤ chooseNat G.numV 3 * 2 ^ (G.numE + 1 - G.numV) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.two_pos hexp_le)

/-- **Theorem 4.9 (`tseitin_subCubeSums_exp_lb`, Filmus–Mahajan–Sood–Vinyals §4.3):**
For any connected odd-charged `(cNum / cDen)`-edge-expander `G` with `80 ≤ G.numV` and `0 < cDen`,
every combinatorial `SubCubeSumsProof (tseitinCNF G charge)` satisfies
`2 ^ ((cNum * G.numV) / (10 * cDen) - G.numV) ≤ 5 * π.combSize`. -/
theorem tseitin_subCubeSums_exp_lb (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hconn : IsConnected G) (hV : 80 ≤ G.numV) (hodd : totalCharge G charge = true)
    (cNum cDen : Nat) (hcDen : 0 < cDen)
    (hexp : ∀ S : List (Fin G.numV), S.Nodup → 2 * S.length ≤ G.numV →
      cNum * S.length ≤ cDen * (cutEdges G S).length)
    (π : SubCubeSumsProof (tseitinCNF G charge)) :
    2 ^ ((cNum * G.numV) / (10 * cDen) - G.numV) ≤ 5 * π.combSize := by
  have hV1 : 1 ≤ G.numV := by omega
  have hX3_eq := (tseitin_Xi_card G charge hconn hV1 hodd 3 rfl).2
  have hc3_pos : 0 < chooseNat G.numV 3 := by
    have h6 := six_mul_chooseNat_three G.numV
    have hprod_pos : 0 < G.numV * (G.numV - 1) * (G.numV - 2) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    omega
  have hX3_pos : 0 < (tseitinXi G charge 3).length := by
    rw [hX3_eq]; exact Nat.mul_pos hc3_pos (Nat.pow_pos Nat.two_pos)
  have hcomb_pos : 1 ≤ π.combSize := by
    have hS3 := subCubeSums_double_count_Ni G charge π 3 (by omega)
    cases hs : π.subcubes with
    | nil => rw [hs] at hS3; simp only [List.map_nil, List.sum_nil] at hS3; omega
    | cons _ _ => dsimp only [SubCubeSumsProof.combSize]; rw [hs]; simp
  by_cases hexp_pos : (cNum * G.numV) / (10 * cDen) ≤ G.numV
  · have h0 : (cNum * G.numV) / (10 * cDen) - G.numV = 0 := by omega
    rw [h0]; simp; omega
  · let E_exp := (cNum * G.numV) / (10 * cDen) - G.numV
    let L := π.subcubes.filter (isLightClause G charge)
    have hmany := many_light_clauses G charge hconn hV1 hodd π
    have hN1 := subCubeSums_N1_eq_zero G charge π
    have hlight_ub : ∀ C ∈ L, clauseNi G charge C 3 * 2 ^ E_exp ≤
        (tseitinXi G charge 3).length := by
      intro C hC
      obtain ⟨hCmem, hClight⟩ := List.mem_filter.mp hC
      have hnt := π.nontaut C hCmem
      have hC1 := hN1 C hCmem
      have hC3_pos := (of_decide_eq_true hClight).1
      have hwide_mul := light_clause_wide G charge hV cNum cDen hexp C hnt hC1 hClight
      have h10d_pos : 0 < 10 * cDen := by omega
      have hdiv : (cNum * G.numV) / (10 * cDen) ≤ (clauseFixedEdges G C).length := by
        have hle := Nat.div_le_div_right (c := 10 * cDen) hwide_mul
        rw [Nat.mul_div_right _ h10d_pos] at hle
        exact hle
      have hge_n : G.numV ≤ (clauseFixedEdges G C).length := by omega
      have hE_le : E_exp ≤ (clauseFixedEdges G C).length - G.numV := by omega
      exact Nat.le_trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.two_pos hE_le))
        (light_clause_n3_upper_bound G charge hconn hV1 hodd C hnt hC1 hC3_pos hge_n)
    have hsum_ub : (L.map (fun C => clauseNi G charge C 3)).sum * 2 ^ E_exp ≤
        L.length * (tseitinXi G charge 3).length := by
      rw [tseitin_sum_mul_eq]; exact tseitin_sum_le_mul_const L _ _ hlight_ub
    have hL_le : L.length ≤ π.combSize := List.length_filter_le (isLightClause G charge) π.subcubes
    have hmul : (tseitinXi G charge 3).length * 2 ^ E_exp ≤
        (tseitinXi G charge 3).length * (5 * π.combSize) := by
      calc (tseitinXi G charge 3).length * 2 ^ E_exp
          ≤ (5 * (L.map (fun C => clauseNi G charge C 3)).sum) * 2 ^ E_exp :=
              Nat.mul_le_mul_right _ hmany
        _ = 5 * ((L.map (fun C => clauseNi G charge C 3)).sum * 2 ^ E_exp) := by ac_rfl
        _ ≤ 5 * (L.length * (tseitinXi G charge 3).length) := Nat.mul_le_mul_left 5 hsum_ub
        _ ≤ 5 * (π.combSize * (tseitinXi G charge 3).length) :=
              Nat.mul_le_mul_left 5 (Nat.mul_le_mul_right _ hL_le)
        _ = (tseitinXi G charge 3).length * (5 * π.combSize) := by ac_rfl
    exact Nat.le_of_mul_le_mul_left hmul hX3_pos

/-- **Explicit `c = 11` Expander Corollary (`tseitin_subCubeSums_exp_lb_c11`):**
On any connected odd-charged `11`-edge-expander `G` (`80 ≤ G.numV`), every combinatorial
`SubCubeSumsProof (tseitinCNF G charge)` satisfies `2 ^ (G.numV / 10) ≤ 5 * π.combSize`. -/
theorem tseitin_subCubeSums_exp_lb_c11 (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hconn : IsConnected G) (hV : 80 ≤ G.numV) (hodd : totalCharge G charge = true)
    (hexp : ∀ S : List (Fin G.numV), S.Nodup → 2 * S.length ≤ G.numV →
      11 * S.length ≤ (cutEdges G S).length)
    (π : SubCubeSumsProof (tseitinCNF G charge)) :
    2 ^ (G.numV / 10) ≤ 5 * π.combSize := by
  have h := tseitin_subCubeSums_exp_lb G charge hconn hV hodd 11 1 (by omega)
    (fun S hnd hle => by simpa using hexp S hnd hle) π
  have heq : (11 * G.numV) / (10 * 1) - G.numV = G.numV / 10 := by omega
  rwa [heq] at h

/-- **Algebraic `SubCubeSums` Tseitin Expander Exponential Lower Bound:**
Via `AlgSubCubeSumsProof.toComb` and `algSubCubeSums_size_chain`, every algebraic `SubCubeSums`
refutation satisfies `2 ^ ((cNum * G.numV) / (10 * cDen) - G.numV) ≤ 5 * π.algSize`. -/
theorem tseitin_algSubCubeSums_exp_lb (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hconn : IsConnected G) (hV : 80 ≤ G.numV) (hodd : totalCharge G charge = true)
    (cNum cDen : Nat) (hcDen : 0 < cDen)
    (hexp : ∀ S : List (Fin G.numV), S.Nodup → 2 * S.length ≤ G.numV →
      cNum * S.length ≤ cDen * (cutEdges G S).length)
    (π : AlgSubCubeSumsProof (tseitinCNF G charge)) :
    2 ^ ((cNum * G.numV) / (10 * cDen) - G.numV) ≤ 5 * π.algSize := by
  have h1 := tseitin_subCubeSums_exp_lb G charge hconn hV hodd cNum cDen hcDen hexp π.toComb
  have ⟨h2, h3⟩ := algSubCubeSums_size_chain π
  have hle : π.toComb.combSize ≤ π.algSize := by omega
  exact Nat.le_trans h1 (Nat.mul_le_mul_left 5 hle)

/-- **`MaxResW` Tseitin Expander Exponential Lower Bound:**
Combining Theorem 4.9 with Proposition 2.1 (`maxResW_to_subCubeSums`), every `MaxResWRefutation`
of `tseitinCNF G charge` has exponential size. -/
theorem tseitin_maxResW_exp_lb (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hconn : IsConnected G) (hV : 80 ≤ G.numV) (hodd : totalCharge G charge = true)
    (cNum cDen : Nat) (hcDen : 0 < cDen)
    (hexp : ∀ S : List (Fin G.numV), S.Nodup → 2 * S.length ≤ G.numV →
      cNum * S.length ≤ cDen * (cutEdges G S).length)
    (π : MaxResWRefutation (tseitinCNF G charge)) :
    2 ^ ((cNum * G.numV) / (10 * cDen) - G.numV) ≤
      5 * ((tseitinCNF G charge).length + max (G.numE - 2) 1 * π.size) := by
  have hnt := tseitinCNF_nontaut G charge
  have h1 := tseitin_subCubeSums_exp_lb G charge hconn hV hodd cNum cDen hcDen hexp
    (maxResW_to_subCubeSums hnt π)
  have h2 := maxResW_to_subCubeSums_combSize_le hnt π
  exact Nat.le_trans h1 (Nat.mul_le_mul_left 5 (by omega))

/-- **`MaxRes` Tseitin Expander Exponential Lower Bound:**
Every weakening-free `MaxResRefutation` of `tseitinCNF G charge` satisfies the same exponential
size lower bound. -/
theorem tseitin_maxRes_exp_lb (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hconn : IsConnected G) (hV : 80 ≤ G.numV) (hodd : totalCharge G charge = true)
    (cNum cDen : Nat) (hcDen : 0 < cDen)
    (hexp : ∀ S : List (Fin G.numV), S.Nodup → 2 * S.length ≤ G.numV →
      cNum * S.length ≤ cDen * (cutEdges G S).length)
    (π : MaxResRefutation (tseitinCNF G charge)) :
    2 ^ ((cNum * G.numV) / (10 * cDen) - G.numV) ≤
      5 * ((tseitinCNF G charge).length + max (G.numE - 2) 1 * π.size) := by
  have hnt := tseitinCNF_nontaut G charge
  have h1 := tseitin_subCubeSums_exp_lb G charge hconn hV hodd cNum cDen hcDen hexp
    (maxRes_to_subCubeSums hnt π)
  have h2 := maxRes_to_subCubeSums_combSize_le hnt π
  exact Nat.le_trans h1 (Nat.mul_le_mul_left 5 (by omega))


/-! ## Section 3: XOR-Lifting Theorem from `SubCubeSums` Width to Size (Theorem 4.15) -/

/-- First XOR-gadget copy `y_{v, 0}` of variable `v : Fin n` inside `Fin (2 * n)`. -/
def xorVar0 {n : Nat} (v : Fin n) : Fin (2 * n) :=
  ⟨2 * v.val, by omega⟩

/-- Second XOR-gadget copy `y_{v, 1}` of variable `v : Fin n` inside `Fin (2 * n)`. -/
def xorVar1 {n : Nat} (v : Fin n) : Fin (2 * n) :=
  ⟨2 * v.val + 1, by omega⟩

/-- Collapse a `2 * n`-variable assignment along the `⊕_2` gadget:
`xorCollapse a v = xor (a (xorVar0 v)) (a (xorVar1 v))`. -/
def xorCollapse {n : Nat} (a : Assignment (2 * n)) : Assignment n :=
  fun v => xor (a (xorVar0 v)) (a (xorVar1 v))

/-- Exact 2-clause XOR expansion of a single literal `l : Lit n` (`l ◦ ⊕_2`). -/
def litComposeXOR {n : Nat} (l : Lit n) : CNF (2 * n) :=
  [[Lit.mk (xorVar0 l.var) true, Lit.mk (xorVar1 l.var) l.sign],
   [Lit.mk (xorVar0 l.var) false, Lit.mk (xorVar1 l.var) (!l.sign)]]

/-- Exact CNF expansion of a clause `c : Clause n` composed with the `⊕_2` gadget (`c ◦ ⊕_2`). -/
def clauseComposeXOR {n : Nat} : Clause n → CNF (2 * n)
  | [] => [[]]
  | l :: rest =>
      (litComposeXOR l).flatMap (fun c₁ => (clauseComposeXOR rest).map (fun c₂ => c₁ ++ c₂))

/-- Exact CNF XOR-composition `F ◦ ⊕_2` for `F : CNF n` (Filmus–Mahajan–Sood–Vinyals §4.4). -/
def composeXOR {n : Nat} (F : CNF n) : CNF (2 * n) :=
  F.flatMap clauseComposeXOR

/-- **Lemma 4.16 (`violCount_clauseComposeXOR`, Filmus–Mahajan–Sood–Vinyals §4.4):**
The violation count of `clauseComposeXOR c` under `a` equals `violClause c (xorCollapse a)`. -/
theorem violCount_clauseComposeXOR {n : Nat} (c : Clause n) (a : Assignment (2 * n)) :
    violCount (clauseComposeXOR c) a = violClause c (xorCollapse a) := by
  have hmul : ∀ (c₁ c₂ : Clause (2 * n)),
      violClause (c₁ ++ c₂) a = violClause c₁ a * violClause c₂ a := fun c₁ c₂ => by
    dsimp only [violClause]; rw [clause_eval_append]
    cases c₁.eval a <;> cases c₂.eval a <;> rfl
  have hmap_app : ∀ (c₁ : Clause (2 * n)) (F₂ : CNF (2 * n)),
      violCount (F₂.map (fun c₂ => c₁ ++ c₂)) a = violClause c₁ a * violCount F₂ a := by
    intro c₁ F₂; induction F₂ with
    | nil => simp
    | cons c₂ rest ih =>
        simp only [List.map_cons, violCount_cons, hmul, ih, Nat.mul_add]
  have hfm : ∀ (F₁ F₂ : CNF (2 * n)),
      violCount (F₁.flatMap (fun c₁ => F₂.map (fun c₂ => c₁ ++ c₂))) a =
      violCount F₁ a * violCount F₂ a := by
    intro F₁ F₂; induction F₁ with
    | nil => simp
    | cons c₁ rest ih =>
        rw [List.flatMap_cons, violCount_append, hmap_app, ih, violCount_cons, Nat.add_mul]
  have hlit : ∀ l : Lit n,
      violCount (litComposeXOR l) a = if l.eval (xorCollapse a) then 0 else 1 := fun l => by
    dsimp only [litComposeXOR, violCount, violClause, Clause.eval, List.any_cons, List.any_nil,
      Lit.eval, xorCollapse]
    by_cases h0 : a (xorVar0 l.var) = true <;> by_cases h1 : a (xorVar1 l.var) = true <;>
      by_cases hs : l.sign = true <;> simp [h0, h1, hs]
  induction c with
  | nil => rfl
  | cons l rest ih =>
      dsimp only [clauseComposeXOR]
      rw [hfm, hlit, ih]
      dsimp only [violClause, Clause.eval, List.any_cons]
      by_cases hl : l.eval (xorCollapse a) = true <;>
        by_cases hr : rest.any (fun x => x.eval (xorCollapse a)) = true <;> simp [hl, hr]

/-- **Corollary 4.17 (`violCount_composeXOR`, Filmus–Mahajan–Sood–Vinyals §4.4):**
For every CNF `F : CNF n` and every `a : Assignment (2 * n)`,
`violCount (composeXOR F) a = violCount F (xorCollapse a)`. -/
theorem violCount_composeXOR {n : Nat} (F : CNF n) (a : Assignment (2 * n)) :
    violCount (composeXOR F) a = violCount F (xorCollapse a) := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
      dsimp only [composeXOR] at ih ⊢
      rw [List.flatMap_cons, violCount_append, violCount_clauseComposeXOR, violCount_cons, ih]

/-- An XOR-lifting restriction `ρ : Fin n → Bool × Bool`: for each original variable `v`,
`(ρ v).1 = false` fixes `xorVar0 v` to `(ρ v).2` (leaving `xorVar1 v` free), and
`(ρ v).1 = true` fixes `xorVar1 v` to `(ρ v).2` (leaving `xorVar0 v` free). -/
abbrev XORRestriction (n : Nat) := Fin n → Bool × Bool

/-- Lift an original assignment `a : Assignment n` through restriction `ρ` so that
`xorCollapse (liftAssign ρ a) = a`. -/
def liftAssign {n : Nat} (ρ : XORRestriction n) (a : Assignment n) : Assignment (2 * n) :=
  fun i =>
    let v : Fin n := ⟨i.val / 2, by omega⟩
    if decide (i.val % 2 = 1) == (ρ v).1 then (ρ v).2 else xor (a v) (ρ v).2

/-- Lifting through any `XORRestriction` is a right inverse to `xorCollapse`. -/
theorem xorCollapse_liftAssign {n : Nat} (ρ : XORRestriction n) (a : Assignment n) :
    xorCollapse (liftAssign ρ a) = a := by
  funext v
  dsimp only [xorCollapse, liftAssign, xorVar0, xorVar1]
  have h0d : (2 * v.val) / 2 = v.val := by omega
  have h1d : (2 * v.val + 1) / 2 = v.val := by omega
  have h0m : (2 * v.val) % 2 = 0 := by omega
  have h1m : (2 * v.val + 1) % 2 = 1 := by omega
  have hv0 : (⟨(2 * v.val) / 2, by omega⟩ : Fin n) = v := Fin.ext h0d
  have hv1 : (⟨(2 * v.val + 1) / 2, by omega⟩ : Fin n) = v := Fin.ext h1d
  simp only [h0m, h1m, hv0, hv1]
  cases (ρ v).1 <;> cases (ρ v).2 <;> cases a v <;> decide

/-- Restrict a single lifted literal `l : Lit (2 * n)` under `ρ`: returns `Sum.inl true`
(literal satisfied), `Sum.inl false` (literal falsified), or `Sum.inr l'` (surviving literal). -/
def restrictLitXOR {n : Nat} (ρ : XORRestriction n) (l : Lit (2 * n)) : Sum Bool (Lit n) :=
  let v : Fin n := ⟨l.var.val / 2, by omega⟩
  if decide (l.var.val % 2 = 1) == (ρ v).1 then
    Sum.inl ((ρ v).2 == l.sign)
  else
    Sum.inr (Lit.mk v (xor l.sign (ρ v).2))

/-- Restrict a lifted clause `c : Clause (2 * n)` under `ρ`: returns `none` if `c` is killed
(satisfied by `ρ`), or `some c'` for the residual clause `c' : Clause n`. -/
def restrictClauseXOR {n : Nat} (ρ : XORRestriction n) : Clause (2 * n) → Option (Clause n)
  | [] => some []
  | l :: r =>
      match restrictLitXOR ρ l with
      | Sum.inl true => none
      | Sum.inl false => restrictClauseXOR ρ r
      | Sum.inr l' => (restrictClauseXOR ρ r).map (l' :: ·)

/-- Set of original variables `v : Fin n` touched by at least one literal of `c : Clause (2 * n)`. -/
def clauseOrigVars {n : Nat} (c : Clause (2 * n)) : List (Fin n) :=
  (List.finRange n).filter (fun v => c.any (fun l => decide (l.var.val / 2 = v.val)))

private theorem restrictClauseXOR_props {n : Nat} (ρ : XORRestriction n) (c : Clause (2 * n)) :
    (∀ a, match restrictClauseXOR ρ c with
      | none => violClause c (liftAssign ρ a) = 0
      | some c' => violClause c (liftAssign ρ a) = violClause c' a) ∧
    (∀ c', restrictClauseXOR ρ c = some c' →
      (∀ l' ∈ c', ∃ l ∈ c, restrictLitXOR ρ l = Sum.inr l') ∧
      (IsTautClause c = false → IsTautClause c' = false ∧ clauseWidth c' ≤ (clauseOrigVars c).length)) := by
  have hlit_ev : ∀ (l : Lit (2 * n)) (a : Assignment n),
      match restrictLitXOR ρ l with
      | Sum.inl b => l.eval (liftAssign ρ a) = b
      | Sum.inr l' => l.eval (liftAssign ρ a) = l'.eval a := fun l a => by
    dsimp only [restrictLitXOR, Lit.eval, liftAssign]
    cases decide (l.var.val % 2 = 1) == (ρ ⟨l.var.val / 2, by omega⟩).1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases a ⟨l.var.val / 2, by omega⟩ <;> cases (ρ ⟨l.var.val / 2, by omega⟩).2 <;>
        cases l.sign <;> decide
    · simp only [↓reduceIte]
  have hmain : ∀ (d : Clause (2 * n)),
      (∀ a, match restrictClauseXOR ρ d with
        | none => d.eval (liftAssign ρ a) = true
        | some d' => d.eval (liftAssign ρ a) = d'.eval a) ∧
      (∀ d', restrictClauseXOR ρ d = some d' → ∀ l' ∈ d', ∃ l ∈ d, restrictLitXOR ρ l = Sum.inr l') := by
    intro d; induction d with
    | nil =>
        exact ⟨fun _ => rfl, fun d' h l' hl' => by cases h; cases hl'⟩
    | cons l r ih =>
        constructor
        · intro a
          have hl := hlit_ev l a; have hr := ih.1 a
          have hce : Clause.eval (l :: r) (liftAssign ρ a) =
              (l.eval (liftAssign ρ a) || Clause.eval r (liftAssign ρ a)) := rfl
          dsimp only [restrictClauseXOR]
          cases hrl : restrictLitXOR ρ l with
          | inl b =>
              rw [hrl] at hl; cases b
              · cases hrr : restrictClauseXOR ρ r with
                | none => rw [hrr] at hr; rw [hce, hl, hr]; rfl
                | some r' => rw [hrr] at hr; rw [hce, hl, hr]; rfl
              · rw [hce, hl]; rfl
          | inr l' =>
              rw [hrl] at hl
              cases hrr : restrictClauseXOR ρ r with
              | none => rw [hrr] at hr; rw [hce, hl, hr]; simp
              | some r' =>
                  rw [hrr] at hr; simp only [Option.map_some]
                  have hce' : Clause.eval (l' :: r') a = (l'.eval a || Clause.eval r' a) := rfl
                  rw [hce, hce', hl, hr]
        · intro d' h l' hl'
          dsimp only [restrictClauseXOR] at h
          cases hrl : restrictLitXOR ρ l with
          | inl b =>
              rw [hrl] at h; cases b
              · obtain ⟨l₀, hl₀, hrl₀⟩ := ih.2 d' h l' hl'
                exact ⟨l₀, List.mem_cons_of_mem l hl₀, hrl₀⟩
              · cases h
          | inr l₁ =>
              rw [hrl] at h
              cases hrr : restrictClauseXOR ρ r with
              | none => rw [hrr] at h; cases h
              | some r' =>
                  rw [hrr] at h; cases h
                  rcases List.mem_cons.mp hl' with rfl | hl'r
                  · exact ⟨l, List.mem_cons_self, hrl⟩
                  · obtain ⟨l₀, hl₀, hrl₀⟩ := ih.2 r' hrr l' hl'r
                    exact ⟨l₀, List.mem_cons_of_mem l hl₀, hrl₀⟩
  obtain ⟨hev, hsrc⟩ := hmain c
  refine ⟨fun a => ?_, fun c' hrc => ⟨hsrc c' hrc, fun hnt => ?_⟩⟩
  · have h1 := hev a
    cases hrc : restrictClauseXOR ρ c with
    | none => rw [hrc] at h1; simp [violClause, h1]
    | some c' => rw [hrc] at h1; simp [violClause, h1]
  · have hnt' : IsTautClause c' = false := by
      cases ht : IsTautClause c'
      · rfl
      · exfalso
        obtain ⟨l', hl', hneg'⟩ := (isTautClause_eq_true_iff c').mp ht
        obtain ⟨l₁, hl₁, hrl₁⟩ := hsrc c' hrc l' hl'
        obtain ⟨l₂, hl₂, hrl₂⟩ := hsrc c' hrc (negLit l') hneg'
        dsimp only [restrictLitXOR] at hrl₁ hrl₂
        split_ifs at hrl₁ with h1
        split_ifs at hrl₂ with h2
        have heq1 := Sum.inr.inj hrl₁; have heq2 := Sum.inr.inj hrl₂
        have hl1lt := l₁.var.isLt; have hl2lt := l₂.var.isLt
        have hneg_eq : negLit (Lit.mk (n := n) ⟨l₁.var.val / 2, by omega⟩
            (xor l₁.sign (ρ ⟨l₁.var.val / 2, by omega⟩).2)) =
            Lit.mk (n := n) ⟨l₂.var.val / 2, by omega⟩
              (xor l₂.sign (ρ ⟨l₂.var.val / 2, by omega⟩).2) := by rw [heq1, heq2]
        have hv_fin : (⟨l₁.var.val / 2, by omega⟩ : Fin n) = ⟨l₂.var.val / 2, by omega⟩ := by
          simpa [negLit] using congrArg Lit.var hneg_eq
        have hv_div : l₁.var.val / 2 = l₂.var.val / 2 := congrArg Fin.val hv_fin
        have hmod : l₁.var.val % 2 = l₂.var.val % 2 := by
          rw [hv_fin] at h1
          cases hm1 : decide (l₁.var.val % 2 = 1) <;> cases hm2 : decide (l₂.var.val % 2 = 1) <;>
            cases hb : (ρ ⟨l₂.var.val / 2, by omega⟩).1 <;> simp [hm1, hm2, hb] at h1 h2
          · have := of_decide_eq_false hm1; have := of_decide_eq_false hm2; omega
          · have := of_decide_eq_true hm1; have := of_decide_eq_true hm2; omega
        have hvar_eq : l₁.var = l₂.var := Fin.ext (by omega)
        have hsign_eq := congrArg Lit.sign hneg_eq; dsimp only [negLit] at hsign_eq
        rw [hv_fin] at hsign_eq
        have hneg_sign : l₂.sign = !l₁.sign := by
          cases s1 : l₁.sign <;> cases s2 : l₂.sign <;>
            cases b : (ρ ⟨l₂.var.val / 2, by omega⟩).2 <;> simp [s1, s2, b] at hsign_eq ⊢
        have hneg12 : negLit l₁ = l₂ := by
          rcases l₁ with ⟨v1, s1⟩; rcases l₂ with ⟨v2, s2⟩
          dsimp only at hvar_eq hneg_sign; subst hvar_eq; subst hneg_sign; rfl
        have htc : IsTautClause c = true := (isTautClause_eq_true_iff c).mpr ⟨l₁, hl₁, hneg12 ▸ hl₂⟩
        rw [hnt] at htc; cases htc
    refine ⟨hnt', ?_⟩
    dsimp only [clauseWidth]
    have hnd_vars : ((dedupLits c').map Lit.var).Nodup :=
      tseitin_nodup_map_inj (dedupLits c') Lit.var (nodup_dedupLits c') (fun a ha b hb hveq => by
        cases a with | mk va sa => cases b with | mk vb sb =>
          dsimp only at hveq; subst hveq
          cases sa <;> cases sb
          · rfl
          · exfalso; have ht := (isTautClause_eq_true_iff c').mpr
              ⟨⟨va, false⟩, mem_dedupLits.mp ha, mem_dedupLits.mp hb⟩; rw [hnt'] at ht; cases ht
          · exfalso; have ht := (isTautClause_eq_true_iff c').mpr
              ⟨⟨va, true⟩, mem_dedupLits.mp ha, mem_dedupLits.mp hb⟩; rw [hnt'] at ht; cases ht
          · rfl)
    have hsub : ∀ v ∈ (dedupLits c').map Lit.var, v ∈ clauseOrigVars c := fun v hv => by
      obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hv
      obtain ⟨l, hl, hrl⟩ := hsrc c' hrc l' (mem_dedupLits.mp hl')
      dsimp only [restrictLitXOR] at hrl; split_ifs at hrl; cases hrl
      exact List.mem_filter.mpr ⟨List.mem_finRange _, List.any_eq_true.mpr ⟨l, hl, decide_eq_true rfl⟩⟩
    have hle := nodup_length_le_of_subset _ _ hnd_vars hsub; rwa [List.length_map] at hle

/-- Applying an `XORRestriction ρ` to a `SubCubeSumsProof (composeXOR F)` produces a valid
`SubCubeSumsProof F`. -/
def restrictSubCubeSumsProof {n : Nat} {F : CNF n} (ρ : XORRestriction n)
    (π : SubCubeSumsProof (composeXOR F)) : SubCubeSumsProof F where
  subcubes := π.subcubes.filterMap (restrictClauseXOR ρ)
  nontaut := fun c' hc' => by
    obtain ⟨c, hc, hrc⟩ := List.mem_filterMap.mp hc'
    exact ((restrictClauseXOR_props ρ c).2 c' hrc).2 (π.nontaut c hc) |>.1
  viol_eq := fun a => by
    have h1 := π.viol_eq (liftAssign ρ a)
    rw [violCount_composeXOR, xorCollapse_liftAssign] at h1
    have hfm : ∀ cs : CNF (2 * n),
        violCount cs (liftAssign ρ a) = violCount (cs.filterMap (restrictClauseXOR ρ)) a := by
      intro cs; induction cs with
      | nil => rfl
      | cons c rest ih =>
          rw [List.filterMap_cons, violCount_cons, ih]
          have hc := (restrictClauseXOR_props ρ c).1 a
          cases hrc : restrictClauseXOR ρ c with
          | none => rw [hrc] at hc; rw [hc, Nat.zero_add]
          | some c' => rw [hrc] at hc; rw [violCount_cons, hc]
    rw [hfm] at h1; exact h1

/-- Update coordinate `v` of an `XORRestriction`. -/
def setXORR {n : Nat} (v : Fin n) (p : Bool × Bool) (ρ : XORRestriction n) : XORRestriction n :=
  fun w => if w = v then p else ρ w

/-- Enumerate all `4 ^ vs.length` extensions of `ρ₀` across coordinates `vs : List (Fin n)`. -/
def restrictOnFrom {n : Nat} (ρ₀ : XORRestriction n) : List (Fin n) → List (XORRestriction n)
  | [] => [ρ₀]
  | v :: vs =>
      restrictOnFrom (setXORR v (false, false) ρ₀) vs ++
      restrictOnFrom (setXORR v (false, true) ρ₀) vs ++
      restrictOnFrom (setXORR v (true, false) ρ₀) vs ++
      restrictOnFrom (setXORR v (true, true) ρ₀) vs

/-- **Lemma 4.18 (`xor_restriction_survival_bound`, Filmus–Mahajan–Sood–Vinyals §4.4):**
Any clause `c : Clause (2 * n)` touching at least `d` original variables survives at most a
`(3/4) ^ d` fraction of all `4 ^ n` XOR-lifting restrictions:
`4 ^ d * #{ρ | (restrictClauseXOR ρ c).isSome} ≤ 3 ^ d * 4 ^ n`. -/
theorem xor_restriction_survival_bound {n : Nat} (c : Clause (2 * n)) (d : Nat)
    (hd : d ≤ (clauseOrigVars c).length) :
    4 ^ d * ((restrictOnFrom (fun _ => (false, false)) (List.finRange n)).filter
      (fun ρ => (restrictClauseXOR ρ c).isSome)).length ≤ 3 ^ d * 4 ^ n := by
  have hpres : ∀ (vs : List (Fin n)) (ρ₀ : XORRestriction n) (v : Fin n),
      v ∉ vs → ∀ ρ ∈ restrictOnFrom ρ₀ vs, ρ v = ρ₀ v := by
    intro vs; induction vs with
    | nil => intro ρ₀ v _ ρ hρ; rw [restrictOnFrom, List.mem_singleton] at hρ; rw [hρ]
    | cons u us ih =>
        intro ρ₀ v hnv ρ hρ
        have hne : v ≠ u := fun h => hnv (h ▸ List.mem_cons_self)
        have hnus : v ∉ us := fun h => hnv (List.mem_cons_of_mem u h)
        dsimp only [restrictOnFrom] at hρ
        simp only [List.mem_append] at hρ
        rcases hρ with ((h | h) | h) | h <;>
          (rw [ih _ v hnus ρ h]; dsimp only [setXORR]; simp only [hne, ↓reduceIte])
  have hkill_lit : ∀ (l : Lit (2 * n)) (ρ : XORRestriction n),
      ρ ⟨l.var.val / 2, by omega⟩ = (decide (l.var.val % 2 = 1), l.sign) →
      l ∈ c → restrictClauseXOR ρ c = none := by
    intro l ρ hρ hl
    have hgen : ∀ cs : Clause (2 * n), l ∈ cs → restrictClauseXOR ρ cs = none := by
      intro cs hmem; induction cs with
      | nil => cases hmem
      | cons l₀ rest ih =>
          dsimp only [restrictClauseXOR]
          rcases List.mem_cons.mp hmem with rfl | hmr
          · have hrl : restrictLitXOR ρ l = Sum.inl true := by
              dsimp only [restrictLitXOR]; rw [hρ]; simp
            rw [hrl]
          · cases hrl : restrictLitXOR ρ l₀ with
            | inl b => cases b <;> [exact ih hmr; rfl]
            | inr l' => rw [ih hmr]; rfl
    exact hgen c hl
  have hind : ∀ (vs : List (Fin n)), vs.Nodup → ∀ (ρ₀ : XORRestriction n),
      let h := (vs.filter (fun v => c.any (fun l => decide (l.var.val / 2 = v.val)))).length
      4 ^ h * ((restrictOnFrom ρ₀ vs).filter (fun ρ => (restrictClauseXOR ρ c).isSome)).length ≤
        3 ^ h * 4 ^ vs.length := by
    intro vs; induction vs with
    | nil =>
        intro _ ρ₀; simp only [List.filter_nil, List.length_nil, Nat.pow_zero, Nat.one_mul,
          restrictOnFrom, List.filter_cons]
        cases (restrictClauseXOR ρ₀ c).isSome <;> simp
    | cons v us ih =>
        intro hnd ρ₀; rw [List.nodup_cons] at hnd
        let surv (ρ : XORRestriction n) : Bool := (restrictClauseXOR ρ c).isSome
        let h := (us.filter (fun x => c.any (fun l => decide (l.var.val / 2 = x.val)))).length
        have hFF : 4 ^ h * ((restrictOnFrom (setXORR v (false, false) ρ₀) us).filter surv).length ≤
            3 ^ h * 4 ^ us.length := ih hnd.2 _
        have hFT : 4 ^ h * ((restrictOnFrom (setXORR v (false, true) ρ₀) us).filter surv).length ≤
            3 ^ h * 4 ^ us.length := ih hnd.2 _
        have hTF : 4 ^ h * ((restrictOnFrom (setXORR v (true, false) ρ₀) us).filter surv).length ≤
            3 ^ h * 4 ^ us.length := ih hnd.2 _
        have hTT : 4 ^ h * ((restrictOnFrom (setXORR v (true, true) ρ₀) us).filter surv).length ≤
            3 ^ h * 4 ^ us.length := ih hnd.2 _
        have hcnt : ((restrictOnFrom ρ₀ (v :: us)).filter surv).length =
            ((restrictOnFrom (setXORR v (false, false) ρ₀) us).filter surv).length +
            ((restrictOnFrom (setXORR v (false, true) ρ₀) us).filter surv).length +
            ((restrictOnFrom (setXORR v (true, false) ρ₀) us).filter surv).length +
            ((restrictOnFrom (setXORR v (true, true) ρ₀) us).filter surv).length := by
          dsimp only [restrictOnFrom]; simp only [List.filter_append, List.length_append]
        have hzero : ∀ q : Bool × Bool, (∃ l ∈ c, l.var.val / 2 = v.val ∧
            (decide (l.var.val % 2 = 1), l.sign) = q) →
            ((restrictOnFrom (setXORR v q ρ₀) us).filter surv).length = 0 := by
          rintro q ⟨l, hl, hdiv, hq⟩
          rw [List.filter_eq_nil_iff.mpr (fun ρ hρ => by
            have hρv : ρ v = q := by rw [hpres us (setXORR v q ρ₀) v hnd.1 ρ hρ]; simp [setXORR]
            have hvf : (⟨l.var.val / 2, by omega⟩ : Fin n) = v := Fin.ext hdiv
            dsimp only [surv]; rw [hkill_lit l ρ (by rw [hvf, hρv, ← hq]) hl]
            exact Bool.false_ne_true)]
          rfl
        dsimp only
        rw [List.filter_cons, List.length_cons]
        change 4 ^ _ * ((restrictOnFrom ρ₀ (v :: us)).filter surv).length ≤ _
        rw [hcnt]
        cases hpv : c.any (fun l => decide (l.var.val / 2 = v.val))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          change 4 ^ h * _ ≤ 3 ^ h * 4 ^ (us.length + 1)
          have h4 : 3 ^ h * 4 ^ (us.length + 1) = 4 * (3 ^ h * 4 ^ us.length) := by
            rw [Nat.pow_succ 4]; ac_rfl
          simp only [Nat.mul_add]; rw [h4]; omega
        · simp only [↓reduceIte, List.length_cons]
          obtain ⟨l₀, hl₀, hdiv₀⟩ := List.any_eq_true.mp hpv
          have hdiv := of_decide_eq_true hdiv₀
          have h3sum :
              4 ^ h * (((restrictOnFrom (setXORR v (false, false) ρ₀) us).filter surv).length +
                ((restrictOnFrom (setXORR v (false, true) ρ₀) us).filter surv).length +
                ((restrictOnFrom (setXORR v (true, false) ρ₀) us).filter surv).length +
                ((restrictOnFrom (setXORR v (true, true) ρ₀) us).filter surv).length) ≤
              3 * (3 ^ h * 4 ^ us.length) := by
            have hz := hzero (decide (l₀.var.val % 2 = 1), l₀.sign) ⟨l₀, hl₀, hdiv, rfl⟩
            cases hm : decide (l₀.var.val % 2 = 1) <;> cases hs : l₀.sign <;>
              (rw [hm, hs] at hz; rw [hz]; simp only [Nat.mul_add, Nat.mul_zero]; omega)
          calc 4 ^ (h + 1) * _ = 4 * (4 ^ h * _) := by rw [Nat.pow_succ]; ac_rfl
            _ ≤ 4 * (3 * (3 ^ h * 4 ^ us.length)) := Nat.mul_le_mul_left 4 h3sum
            _ = 3 ^ (h + 1) * 4 ^ (us.length + 1) := by rw [Nat.pow_succ 3, Nat.pow_succ 4]; ac_rfl
  have hfull := hind (List.finRange n) (List.nodup_finRange n) (fun _ => (false, false))
  rw [List.length_finRange] at hfull; let h := (clauseOrigVars c).length
  have hmul : 4 ^ (h - d) * (4 ^ d * ((restrictOnFrom (fun _ => (false, false))
      (List.finRange n)).filter (fun ρ => (restrictClauseXOR ρ c).isSome)).length) ≤
      4 ^ (h - d) * (3 ^ d * 4 ^ n) := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hd]
    calc 4 ^ h * _ ≤ 3 ^ h * 4 ^ n := hfull
      _ = (3 ^ (h - d) * 3 ^ d) * 4 ^ n := by rw [← Nat.pow_add, Nat.sub_add_cancel hd]
      _ ≤ (4 ^ (h - d) * 3 ^ d) * 4 ^ n :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
      _ = 4 ^ (h - d) * (3 ^ d * 4 ^ n) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by omega))

/-- **Theorem 4.15 (`subCubeSums_xor_lifting_lb`, Filmus–Mahajan–Sood–Vinyals §4.4):**
If every `SubCubeSumsProof F` has width at least `d` (`1 ≤ d`), then every combinatorial
`SubCubeSumsProof (composeXOR F)` satisfies `4 ^ d ≤ π.combSize * 3 ^ d`. -/
theorem subCubeSums_xor_lifting_lb {n : Nat} {F : CNF n} {d : Nat} (hd : 1 ≤ d)
    (hwidth : ∀ π₀ : SubCubeSumsProof F, d ≤ π₀.width)
    (π : SubCubeSumsProof (composeXOR F)) :
    4 ^ d ≤ π.combSize * 3 ^ d := by
  by_contra hlt
  have hlt' : π.combSize * 3 ^ d < 4 ^ d := by omega
  let R := restrictOnFrom (fun _ => (false, false)) (List.finRange n)
  let big := π.subcubes.filter (fun c => decide (d ≤ (clauseOrigVars c).length))
  have hR_len : R.length = 4 ^ n := by
    have hgen : ∀ (vs : List (Fin n)) (ρ₀ : XORRestriction n),
        (restrictOnFrom ρ₀ vs).length = 4 ^ vs.length := by
      intro vs; induction vs with
      | nil => intro _; rfl
      | cons v us ih =>
          intro ρ₀; dsimp only [restrictOnFrom]
          simp only [List.length_append, ih, List.length_cons, Nat.pow_succ]; omega
    simpa only [List.length_finRange] using hgen (List.finRange n) (fun _ => (false, false))
  have hunion : (R.filter (fun ρ => big.any (fun c => (restrictClauseXOR ρ c).isSome))).length ≤
      (big.map (fun c => (R.filter (fun ρ => (restrictClauseXOR ρ c).isSome)).length)).sum := by
    rw [tseitin_double_count_filter big R (fun c ρ => (restrictClauseXOR ρ c).isSome)]
    have hgen : ∀ (Rs : List (XORRestriction n)),
        (Rs.filter (fun ρ => big.any (fun c => (restrictClauseXOR ρ c).isSome))).length ≤
        (Rs.map (fun ρ => (big.filter (fun c => (restrictClauseXOR ρ c).isSome)).length)).sum := by
      intro Rs; induction Rs with
      | nil => simp
      | cons ρ rest ih =>
          rw [List.filter_cons, List.map_cons, List.sum_cons]
          cases hany : big.any (fun c => (restrictClauseXOR ρ c).isSome)
          · simp only [Bool.false_eq_true, ↓reduceIte]; omega
          · simp only [↓reduceIte, List.length_cons]
            obtain ⟨c, hc, hcs⟩ := List.any_eq_true.mp hany
            have hpos : 1 ≤ (big.filter (fun c => (restrictClauseXOR ρ c).isSome)).length :=
              List.length_pos_of_mem (List.mem_filter.mpr ⟨hc, hcs⟩)
            omega
    exact hgen R
  have hsum_bound : 4 ^ d * (big.map (fun c =>
      (R.filter (fun ρ => (restrictClauseXOR ρ c).isSome)).length)).sum ≤
      big.length * (3 ^ d * 4 ^ n) := by
    rw [tseitin_mul_sum_eq]
    exact tseitin_sum_le_mul_const big _ _ (fun c hc =>
      xor_restriction_survival_bound c d (of_decide_eq_true (List.mem_filter.mp hc).2))
  have hbig_le : big.length ≤ π.combSize := List.length_filter_le _ π.subcubes
  have hstrict : 4 ^ d * (R.filter (fun ρ => big.any (fun c => (restrictClauseXOR ρ c).isSome))).length <
      4 ^ d * R.length := by
    have h4n_pos : 0 < 4 ^ n := Nat.pow_pos (by omega)
    calc 4 ^ d * (R.filter (fun ρ => big.any (fun c => (restrictClauseXOR ρ c).isSome))).length
        ≤ 4 ^ d * (big.map (fun c => (R.filter (fun ρ => (restrictClauseXOR ρ c).isSome)).length)).sum :=
            Nat.mul_le_mul_left _ hunion
      _ ≤ big.length * (3 ^ d * 4 ^ n) := hsum_bound
      _ ≤ π.combSize * (3 ^ d * 4 ^ n) := Nat.mul_le_mul_right _ hbig_le
      _ = (π.combSize * 3 ^ d) * 4 ^ n := by ac_rfl
      _ < 4 ^ d * 4 ^ n := Nat.mul_lt_mul_of_pos_right hlt' h4n_pos
      _ = 4 ^ d * R.length := by rw [hR_len]
  have hflt_lt : (R.filter (fun ρ => big.any (fun c => (restrictClauseXOR ρ c).isSome))).length < R.length :=
    Nat.lt_of_mul_lt_mul_left hstrict
  have hex_good : ∃ ρ ∈ R, big.any (fun c => (restrictClauseXOR ρ c).isSome) = false := by
    have hgen : ∀ (Rs : List (XORRestriction n)) (p : XORRestriction n → Bool),
        (Rs.filter p).length < Rs.length → ∃ ρ ∈ Rs, p ρ = false := by
      intro Rs p; induction Rs with
      | nil => intro h; simp at h
      | cons ρ rest ih =>
          intro h; rw [List.filter_cons, List.length_cons] at h
          cases hp : p ρ
          · exact ⟨ρ, List.mem_cons_self, hp⟩
          · simp only [hp, ↓reduceIte, List.length_cons] at h
            obtain ⟨ρ', hρ', hp'⟩ := ih (by omega)
            exact ⟨ρ', List.mem_cons_of_mem ρ hρ', hp'⟩
    exact hgen R _ hflt_lt
  obtain ⟨ρ₀, _, hkill_big⟩ := hex_good
  let π₀ := restrictSubCubeSumsProof ρ₀ π
  have hwd : π₀.width ≤ d - 1 := by
    apply cnfWidth_le_of_all; intro c' hc'
    obtain ⟨c, hc, hrc⟩ := List.mem_filterMap.mp hc'
    have hle := ((restrictClauseXOR_props ρ₀ c).2 c' hrc).2 (π.nontaut c hc) |>.2
    have hsmall : (clauseOrigVars c).length < d := by
      by_contra hge
      have hc_big : c ∈ big := List.mem_filter.mpr ⟨hc, decide_eq_true (by omega)⟩
      have hany : big.any (fun c => (restrictClauseXOR ρ₀ c).isSome) = true :=
        List.any_eq_true.mpr ⟨c, hc_big, by rw [hrc]; rfl⟩
      rw [hkill_big] at hany; cases hany
    omega
  have hlb := hwidth π₀
  omega

/-- **Algebraic `SubCubeSums` XOR-Lifting Lower Bound (`algSubCubeSums_xor_lifting_lb`):**
Every algebraic `SubCubeSums` proof of `composeXOR F` satisfies `4 ^ d ≤ π.algSize * 3 ^ d`. -/
theorem algSubCubeSums_xor_lifting_lb {n : Nat} {F : CNF n} {d : Nat} (hd : 1 ≤ d)
    (hwidth : ∀ π₀ : SubCubeSumsProof F, d ≤ π₀.width)
    (π : AlgSubCubeSumsProof (composeXOR F)) :
    4 ^ d ≤ π.algSize * 3 ^ d := by
  have h1 := subCubeSums_xor_lifting_lb hd hwidth π.toComb
  have ⟨h2, h3⟩ := algSubCubeSums_size_chain π
  exact Nat.le_trans h1 (Nat.mul_le_mul_right _ (by omega))


/-! ## Section 4: Master Peano-Free Atlas & Isolated Peano-Conditional Grand Capstone -/

/-- **Unified Peano-Free Master Atlas (`fmsv20_maxRes_subCubeSums_peano_free_atlas`):**
Unites all four Filmus–Mahajan–Sood–Vinyals (*SAT 2020* / *ACM ToCL 2023*) modules (`MaxRes`,
`MaxResW`, `SubCubeSums`, `Tseitin` & XOR-lifting lower bounds) with `BSWWidthSizeAndExpanderRes`,
`BoundaryExpanderKCNFCore`, `DAGResolutionWidthSize`, `TreeCPCommunicationCore`,
`SheraliAdamsCore`, and `UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence`
without assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem fmsv20_maxRes_subCubeSums_peano_free_atlas :
    (type_of% @maxResRefutation_sound) ∧ (type_of% @maxResRefutation_to_dagRes) ∧
    (type_of% @pyramid_pebHintOR_maxRes_linear) ∧ (type_of% @maxResW_simulates_treeRes) ∧
    (type_of% @maxResW_complete) ∧ (type_of% @treeRes_vs_maxRes_exp_separation) ∧
    (type_of% @dt1_necessity_counterexample) ∧ (type_of% @maxResW_to_subCubeSums_combSize_le) ∧
    (type_of% @subCubeSums_posDeg_to_algSize) ∧ (type_of% @subCubeSums_negDeg_to_algSize) ∧
    (type_of% @subCubeSums_implicational_completeness) ∧
    (∀ {n : Nat} {F : CNF n}, SubCubeSumsProof F → Nonempty (SAProof F)) ∧
    (type_of% @scf_subCubeSums_linear) ∧ (type_of% @php_algSubCubeSums) ∧
    (type_of% @dagRes_cannot_p_simulate_subCubeSums) ∧
    (type_of% @dagRes_vs_subCubeSums_php_exp_separation) ∧
    (type_of% @tseitin_Xi_card) ∧ (type_of% @tseitin_subCubeSums_exp_lb) ∧
    (type_of% @tseitin_subCubeSums_exp_lb_c11) ∧ (type_of% @tseitin_algSubCubeSums_exp_lb) ∧
    (type_of% @tseitin_maxResW_exp_lb) ∧ (type_of% @tseitin_maxRes_exp_lb) ∧
    (type_of% @subCubeSums_xor_lifting_lb) ∧ (type_of% @algSubCubeSums_xor_lifting_lb) ∧
    (type_of% @bsw_general_width_size_tradeoff) ∧ (type_of% @expanderKCNF_families_exp_dagRes_lb) ∧
    (type_of% @PNP.BoundaryExpanderKCNFCore.universalExpanderKCNF_unsat) ∧
    (type_of% @tseitin_dag_resolution_exp_lower_bound) ∧ (type_of% @dagRes_php_exp_lower_bound) ∧
    (type_of% @PNP.UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence) :=
  ⟨@maxResRefutation_sound, @maxResRefutation_to_dagRes,
   @pyramid_pebHintOR_maxRes_linear, @maxResW_simulates_treeRes,
   @maxResW_complete, @treeRes_vs_maxRes_exp_separation,
   @dt1_necessity_counterexample, @maxResW_to_subCubeSums_combSize_le,
   @subCubeSums_posDeg_to_algSize, @subCubeSums_negDeg_to_algSize,
   @subCubeSums_implicational_completeness, fun π => ⟨subCubeSums_to_saProof π⟩,
   @scf_subCubeSums_linear, @php_algSubCubeSums,
   @dagRes_cannot_p_simulate_subCubeSums, @dagRes_vs_subCubeSums_php_exp_separation,
   @tseitin_Xi_card, @tseitin_subCubeSums_exp_lb,
   @tseitin_subCubeSums_exp_lb_c11, @tseitin_algSubCubeSums_exp_lb,
   @tseitin_maxResW_exp_lb, @tseitin_maxRes_exp_lb,
   @subCubeSums_xor_lifting_lb, @algSubCubeSums_xor_lifting_lb,
   @bsw_general_width_size_tradeoff, @expanderKCNF_families_exp_dagRes_lb,
   @PNP.BoundaryExpanderKCNFCore.universalExpanderKCNF_unsat,
   @tseitin_dag_resolution_exp_lower_bound, @dagRes_php_exp_lower_bound,
   @PNP.UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence⟩

/-- **Strictly Isolated Peano-Conditional Grand Capstone (`fmsv20_maxRes_subCubeSums_grand_capstone`):**
The **sole** declaration across all four modules assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`: pairs
`fmsv20_maxRes_subCubeSums_peano_free_atlas`,
`PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`, and
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`, keeping unrelativized `P`
versus `NP` and bounded-arithmetic / `PA` circuit-lower-bound provability completely neutral. -/
theorem fmsv20_maxRes_subCubeSums_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @fmsv20_maxRes_subCubeSums_peano_free_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨fmsv20_maxRes_subCubeSums_peano_free_atlas,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.TseitinSubCubeSumsLowerBound
