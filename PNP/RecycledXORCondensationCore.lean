/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Tactic
import PNP.BoundaryExpanderPeelingAndClosureCore
import PNP.ResolutionBlackboardSpaceCore

/-!
# Recycled XORification, Homogeneous Reconstruction, & Hardness Condensation

Formalizes the hardness condensation machinery via XORification with variable recycling from
Berkholz & Nordström (*ICALP '16*, `doi:10.4230/LIPIcs.ICALP.2016.57`; *SIAM J. Comput. '20*,
`doi:10.1137/16M1109072`, `arXiv:1612.07162`), Sections 2 and 4:

1. **Recycled XORification (`Definition 2.2`, `Observation 2.3`):**
   - `xorifyCNF F G` substituting `u ↦ ⊕_{v ∈ G u} v` with trivial tautological clauses pruned.
   - Semantic equivalence `xorifyCNF_eval`, width bound `xorifyCNF_width_le`, singleton
     matching specialization `xorifyCNF_of_matching`, and `obs_width_xorified` (`F` refutable in
     width `w` implies `xorifyCNF F G` refutable in width `2 * d * w`).
2. **Tautology-Free Homogeneous Resolution (`Observation 2.2`):**
   - `HomResProof` (homogeneous configurational Resolution with weakening) plus space/width-bounded
     compilers `resConfig_to_homRes` (`maxWidth ≤ w + 1`, `clauseSpace ≤ s + 2`) and
     `homRes_to_resConfig`.
3. **Space-Preserving Reconstruction (`Lemma 4.6`, `Claims 4.7–4.8`):**
   - Induced boundary peeling simulation reconstructing any width-`w ≤ r / 2`, space-`s`
     homogeneous refutation of `xorifyCNF F G` into a homogeneous (and general) refutation of `F`
     with clause space at most `2 ^ w * s + w + 3`.
4. **Hardness Condensation Lemma (`Lemma 4.1`):**
   - Lifts any `k`-CNF base formula family with clause-space lower bound `s_F` over
     `N = ⌊n^{δ_41 ℓ}⌋` variables to an `O(k)`-CNF over `n` variables refutable in width `ℓ` while
     requiring clause space `(s_F - (w + 1) - 3) / 2 ^ (w + 1) - 2` in width `w` when
     `w + 1 ≤ ℓ * log₂ n`.

## References
- C. Berkholz & J. Nordström (2016/2020), *Supercritical Space-Width Trade-offs for Resolution*,
  *ICALP '16* (`doi:10.4230/LIPIcs.ICALP.2016.57`), *SIAM J. Comput.* 49(1) (`arXiv:1612.07162`).
-/

set_option autoImplicit false

namespace PNP.RecycledXORCondensationCore

open Finset
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BlackboardProofSpaceCore
open PNP.ResolutionBlackboardSpaceCore
open PNP.SparseExpanderClosureAndFilterCore
open PNP.BoundaryExpanderPeelingAndClosureCore

/-! ## Section 1: Clause Tautologies, Recycled XORification (`Def 2.2`), & Width Upper Bound (`Obs 2.3`) -/

/-- Decidable check for whether clause `c` contains a complementary literal pair `v` and `¬v`. -/
def isTautology {n : Nat} (c : Clause n) : Bool :=
  c.any fun l => decide (⟨l.var, !l.sign⟩ ∈ c)

/-- Characterization of `isTautology c = true`. -/
theorem isTautology_eq_true {n : Nat} (c : Clause n) :
    isTautology c = true ↔ ∃ l ∈ c, ⟨l.var, !l.sign⟩ ∈ c := by
  simp only [isTautology, List.any_eq_true, decide_eq_true_eq]

/-- Characterization of `isTautology c = false`. -/
theorem isTautology_eq_false {n : Nat} (c : Clause n) :
    isTautology c = false ↔ ∀ v : Fin n, ¬ (⟨v, true⟩ ∈ c ∧ ⟨v, false⟩ ∈ c) := by
  rw [← Bool.not_eq_true, isTautology_eq_true]
  constructor
  · intro h v ⟨ht, hf⟩; exact h ⟨⟨v, true⟩, ht, hf⟩
  · rintro h ⟨⟨v, s⟩, h1, h2⟩
    cases s with
    | true => exact h v ⟨h1, h2⟩
    | false => exact h v ⟨h2, h1⟩

/-- Every tautological clause evaluates to `true` under every assignment. -/
theorem eval_eq_true_of_isTautology {n : Nat} {c : Clause n} (ht : isTautology c = true)
    (α : Assignment n) : c.eval α = true := by
  obtain ⟨l, hl1, hl2⟩ := (isTautology_eq_true c).mp ht; apply (Clause.eval_eq_true_iff c α).mpr
  cases hsign : l.sign <;> cases hval : α l.var
  · exact ⟨l, hl1, by simp only [Lit.eval, hsign, hval]; rfl⟩
  · exact ⟨⟨l.var, !l.sign⟩, hl2, by simp only [Lit.eval, hsign, hval]; rfl⟩
  · exact ⟨⟨l.var, !l.sign⟩, hl2, by simp only [Lit.eval, hsign, hval]; rfl⟩
  · exact ⟨l, hl1, by simp only [Lit.eval, hsign, hval]; rfl⟩

/-- Set of propositional variables appearing in clause `c`. -/
def clauseVarSet {n : Nat} (c : Clause n) : Finset (Fin n) :=
  (c.map Lit.var).toFinset

/-- Membership characterization for `clauseVarSet c`. -/
theorem mem_clauseVarSet_iff {n : Nat} {c : Clause n} {v : Fin n} :
    v ∈ clauseVarSet c ↔ ∃ l ∈ c, l.var = v := by
  simp only [clauseVarSet, List.mem_toFinset, List.mem_map]

/-- `clauseVarSet c` depends only on `clauseSet c`. -/
theorem clauseVarSet_eq_image {n : Nat} (c : Clause n) :
    clauseVarSet c = (clauseSet c).image Lit.var := by
  ext v
  simp [mem_clauseVarSet_iff, clauseSet]

/-- Variable count is at most `clauseWidth`. -/
theorem card_clauseVarSet_le_width {n : Nat} (c : Clause n) :
    (clauseVarSet c).card ≤ clauseWidth c := by
  rw [clauseVarSet_eq_image, ← card_clauseSet_eq_clauseWidth]; exact Finset.card_image_le

/-- For non-tautological clauses, `clauseWidth` equals `(clauseVarSet c).card`. -/
theorem card_clauseVarSet_eq_width_of_not_taut {n : Nat} {c : Clause n}
    (hnt : isTautology c = false) :
    (clauseVarSet c).card = clauseWidth c := by
  rw [clauseVarSet_eq_image, ← card_clauseSet_eq_clauseWidth]
  refine Finset.card_image_of_injOn ?_
  intro l₁ hl₁ l₂ hl₂ heq; rw [Finset.mem_coe, clauseSet, List.mem_toFinset] at hl₁ hl₂
  rcases l₁ with ⟨v₁, s₁⟩
  rcases l₂ with ⟨v₂, s₂⟩
  dsimp only at heq; subst heq; have hno := (isTautology_eq_false c).mp hnt v₁
  cases s₁ <;> cases s₂ <;> first | rfl | exact False.elim (hno ⟨hl₁, hl₂⟩) | exact False.elim (hno ⟨hl₂, hl₁⟩)

/-- Modify `base` minimally on `clauseVarSet c` to falsify every literal of non-tautological `c`. -/
def falsifyClauseWith {n : Nat} (c : Clause n) (base : Assignment n) : Assignment n :=
  fun v =>
    if decide (⟨v, true⟩ ∈ c) then false
    else if decide (⟨v, false⟩ ∈ c) then true
    else base v

/-- Outside `clauseVarSet c`, `falsifyClauseWith c base` agrees with `base`. -/
theorem falsifyClauseWith_eq_of_not_mem {n : Nat} {c : Clause n} (base : Assignment n) {v : Fin n}
    (hv : v ∉ clauseVarSet c) :
    falsifyClauseWith c base v = base v := by
  have h1 : ⟨v, true⟩ ∉ c := fun h => hv (mem_clauseVarSet_iff.mpr ⟨_, h, rfl⟩)
  have h2 : ⟨v, false⟩ ∉ c := fun h => hv (mem_clauseVarSet_iff.mpr ⟨_, h, rfl⟩)
  simp [falsifyClauseWith, h1, h2]

/-- Every non-tautological clause `c` evaluates to `false` under `falsifyClauseWith c base`. -/
theorem eval_falsifyClauseWith {n : Nat} {c : Clause n} (hnt : isTautology c = false)
    (base : Assignment n) :
    c.eval (falsifyClauseWith c base) = false := by
  rw [← Bool.not_eq_true, Clause.eval_eq_true_iff]; rintro ⟨⟨v, s⟩, hl, hev⟩
  have hno := (isTautology_eq_false c).mp hnt v
  cases s with
  | true => simp [falsifyClauseWith, hl, Lit.eval] at hev
  | false =>
      have hnt_t : ⟨v, true⟩ ∉ c := fun ht => hno ⟨ht, hl⟩
      simp [falsifyClauseWith, hl, hnt_t, Lit.eval] at hev

/-- Ordered duplicate-free list of right neighbors `G u` in `Fin n`. -/
def nbrList {N n : Nat} (G : BipartiteGraph N n) (u : Fin N) : List (Fin n) :=
  (List.finRange n).filter fun v => decide (v ∈ G u)

/-- Membership in `nbrList G u` iff `v ∈ G u`. -/
theorem mem_nbrList {N n : Nat} (G : BipartiteGraph N n) (u : Fin N) (v : Fin n) :
    v ∈ nbrList G u ↔ v ∈ G u := by
  simp [nbrList]

/-- `nbrList G u` has no duplicates. -/
theorem nodup_nbrList {N n : Nat} (G : BipartiteGraph N n) (u : Fin N) :
    (nbrList G u).Nodup :=
  (List.nodup_finRange n).filter _

/-- Parity evaluation of left variable `u : Fin N` under right assignment `α : Assignment n`. -/
def xorVarEval {N n : Nat} (G : BipartiteGraph N n) (α : Assignment n) (u : Fin N) : Bool :=
  (nbrList G u).foldl (fun b v => xor b (α v)) false

private theorem foldl_xor_init {α : Type} (f : α → Bool) (xs : List α) (b : Bool) :
    xs.foldl (fun acc x => xor acc (f x)) b = xor b (xs.foldl (fun acc x => xor acc (f x)) false) := by
  induction xs generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
      simp only [List.foldl_cons]; rw [ih (xor b (f x)), ih (xor false (f x))]
      cases b <;> cases f x <;> cases xs.foldl (fun acc y => xor acc (f y)) false <;> rfl

private theorem foldl_xor_update_mem {n : Nat} (vs : List (Fin n)) (hnd : vs.Nodup)
    (α : Assignment n) (v : Fin n) (b : Bool) :
    vs.foldl (fun acc w => xor acc (Function.update α v (!(α v)) w)) b =
      if v ∈ vs then !(vs.foldl (fun acc w => xor acc (α w)) b)
      else vs.foldl (fun acc w => xor acc (α w)) b := by
  induction vs generalizing b with
  | nil => simp
  | cons w ws ih =>
      obtain ⟨hw, hws⟩ := List.nodup_cons.mp hnd; simp only [List.foldl_cons]
      rw [ih hws (xor b (Function.update α v (!(α v)) w))]
      by_cases hvw : v = w
      · subst hvw; have hvnin : v ∉ ws := hw; have hmem : v ∈ v :: ws := List.mem_cons_self
        simp only [hvnin, ↓reduceIte, hmem, Function.update_self]
        rw [foldl_xor_init α ws (xor b (!(α v))), foldl_xor_init α ws (xor b (α v))]
        cases b <;> cases α v <;> cases ws.foldl (fun acc x => xor acc (α x)) false <;> rfl
      · have hne : w ≠ v := Ne.symm hvw; simp only [Function.update_of_ne hne, List.mem_cons, hvw, false_or]

/-- Flipping assignment `α` at a right vertex `v` flips `xorVarEval G α u` iff `v ∈ G u`. -/
theorem xorVarEval_flip {N n : Nat} (G : BipartiteGraph N n) (α : Assignment n) (v : Fin n)
    (u : Fin N) :
    xorVarEval G (Function.update α v (!(α v))) u =
      if v ∈ G u then !(xorVarEval G α u) else xorVarEval G α u := by
  classical
  unfold xorVarEval; rw [foldl_xor_update_mem (nbrList G u) (nodup_nbrList G u) α v false]; simp only [mem_nbrList]

/-- Congruence for `xorVarEval`: changing `α` outside `G u` does not change `xorVarEval G α u`. -/
theorem xorVarEval_congr {N n : Nat} (G : BipartiteGraph N n) {α₁ α₂ : Assignment n} {u : Fin N}
    (h : ∀ v ∈ G u, α₁ v = α₂ v) :
    xorVarEval G α₁ u = xorVarEval G α₂ u := by
  unfold xorVarEval
  have gen : ∀ (vs : List (Fin n)) (b : Bool), (∀ v ∈ vs, α₁ v = α₂ v) →
      vs.foldl (fun acc v => xor acc (α₁ v)) b = vs.foldl (fun acc v => xor acc (α₂ v)) b := by
    intro vs b hvs
    induction vs generalizing b with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.foldl_cons]; rw [hvs x List.mem_cons_self]
        exact ih (xor b (α₂ x)) fun y hy => hvs y (List.mem_cons_of_mem _ hy)
  exact gen (nbrList G u) false fun v hv => h v ((mem_nbrList G u v).mp hv)

/-- Canonical CNF encoding of `⊕_{v ∈ vars} α v = target`. -/
def parityCNF {n : Nat} : List (Fin n) → Bool → CNF n
  | [], true => [[]]
  | [], false => []
  | v :: vs, target =>
      (parityCNF vs target).map (fun c => ⟨v, true⟩ :: c) ++
      (parityCNF vs (!target)).map (fun c => ⟨v, false⟩ :: c)

private theorem all_cons_lit_eval {n : Nat} (l : Lit n) (cs : CNF n) (α : Assignment n) :
    cs.all (fun c => Clause.eval (l :: c) α) = (l.eval α || CNF.eval cs α) := by
  induction cs with
  | nil => cases l.eval α <;> rfl
  | cons c cs ih =>
      simp only [List.all_cons, Clause.eval_cons, CNF.eval] at ih ⊢; rw [ih]
      cases l.eval α <;> cases Clause.eval c α <;> cases cs.all (fun d => Clause.eval d α) <;> rfl

/-- Semantic characterization of `parityCNF vars target`. -/
theorem parityCNF_eval_iff {n : Nat} (vars : List (Fin n)) (target : Bool) (α : Assignment n) :
    (parityCNF vars target).eval α = true ↔
      (vars.foldl (fun b v => xor b (α v)) false == target) = true := by
  induction vars generalizing target with
  | nil =>
      cases target <;> simp [parityCNF, CNF.eval, Clause.eval]
  | cons v vs ih =>
      simp only [parityCNF, List.foldl_cons, CNF.eval, List.all_append, Bool.and_eq_true,
        List.all_map]
      rw [foldl_xor_init α vs (xor false (α v))]
      have h1 :
          (parityCNF vs target).all ((fun c => Clause.eval c α) ∘ fun c => ⟨v, true⟩ :: c) =
            (α v || CNF.eval (parityCNF vs target) α) := by
        simpa [Function.comp_def, Lit.eval] using
          all_cons_lit_eval ⟨v, true⟩ (parityCNF vs target) α
      have h2 :
          (parityCNF vs (!target)).all ((fun c => Clause.eval c α) ∘ fun c => ⟨v, false⟩ :: c) =
            ((!α v) || CNF.eval (parityCNF vs (!target)) α) := by
        simpa [Function.comp_def, Lit.eval] using
          all_cons_lit_eval ⟨v, false⟩ (parityCNF vs (!target)) α
      rw [h1, h2]; have ihT := ih target; have ihF := ih (!target); simp only [CNF.eval] at ihT ihF
      cases hαv : α v <;> cases target <;>
        cases hx : vs.foldl (fun b w => xor b (α w)) false <;> simp_all

/-- Every literal variable in a clause of `parityCNF vars target` comes from `vars`, and when
`vars` is duplicate-free every generated clause is non-tautological. -/
theorem parityCNF_vars_and_not_taut {n : Nat} (vars : List (Fin n)) (hnd : vars.Nodup)
    (target : Bool) {c : Clause n} (hc : c ∈ parityCNF vars target) :
    (∀ l ∈ c, l.var ∈ vars) ∧ isTautology c = false := by
  induction vars generalizing target c with
  | nil =>
      cases target with
      | false => simp [parityCNF] at hc
      | true =>
          simp only [parityCNF, List.mem_singleton] at hc; subst hc
          exact ⟨fun _ h => False.elim (by cases h), rfl⟩
  | cons v vs ih =>
      obtain ⟨hv_nin, hvs_nd⟩ := List.nodup_cons.mp hnd; simp only [parityCNF, List.mem_append, List.mem_map] at hc
      rcases hc with ⟨c₀, hc₀, rfl⟩ | ⟨c₀, hc₀, rfl⟩
      · obtain ⟨ihv, ihnt⟩ := ih hvs_nd target hc₀
        refine ⟨fun l hl => ?_, ?_⟩
        · rcases List.mem_cons.mp hl with rfl | hl0
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ihv l hl0)
        · rw [isTautology_eq_false]; intro w ⟨ht, hf⟩
          rcases List.mem_cons.mp ht with hwt | ht0 <;> rcases List.mem_cons.mp hf with hwf | hf0
          · cases hwf
          · cases hwt
            exact hv_nin (ihv ⟨v, false⟩ hf0)
          · cases hwf
          · exact (isTautology_eq_false c₀).mp ihnt w ⟨ht0, hf0⟩
      · obtain ⟨ihv, ihnt⟩ := ih hvs_nd (!target) hc₀
        refine ⟨fun l hl => ?_, ?_⟩
        · rcases List.mem_cons.mp hl with rfl | hl0
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ihv l hl0)
        · rw [isTautology_eq_false]; intro w ⟨ht, hf⟩
          rcases List.mem_cons.mp ht with hwt | ht0 <;> rcases List.mem_cons.mp hf with hwf | hf0
          · cases hwt
          · cases hwt
          · cases hwf
            exact hv_nin (ihv ⟨v, true⟩ ht0)
          · exact (isTautology_eq_false c₀).mp ihnt w ⟨ht0, hf0⟩

/-- Disjunction of two CNF formulas expanded by distributivity with tautological clauses pruned. -/
def combineCNFs {n : Nat} (f g : CNF n) : CNF n :=
  (f.flatMap fun c₁ => g.map fun c₂ => dedupLits (c₁ ++ c₂)).filter fun c => !isTautology c

/-- Semantic disjunction law for `combineCNFs`. -/
theorem combineCNFs_eval {n : Nat} (f g : CNF n) (α : Assignment n) :
    (combineCNFs f g).eval α = (f.eval α || g.eval α) := by
  by_cases hfg : (f.eval α || g.eval α) = true
  · rw [hfg, CNF.eval_eq_true_iff]; intro c hc
    simp only [combineCNFs, List.mem_filter, List.mem_flatMap, List.mem_map] at hc
    obtain ⟨⟨c₁, hc₁, c₂, hc₂, rfl⟩, _⟩ := hc; rw [Clause.eval_eq_true_iff]
    rcases Bool.or_eq_true_iff.mp hfg with hf | hg
    · obtain ⟨l, hl, hev⟩ := (Clause.eval_eq_true_iff c₁ α).mp ((CNF.eval_eq_true_iff f α).mp hf c₁ hc₁)
      exact ⟨l, mem_dedupLits.mpr (List.mem_append_left _ hl), hev⟩
    · obtain ⟨l, hl, hev⟩ := (Clause.eval_eq_true_iff c₂ α).mp ((CNF.eval_eq_true_iff g α).mp hg c₂ hc₂)
      exact ⟨l, mem_dedupLits.mpr (List.mem_append_right _ hl), hev⟩
  · have hfF : f.eval α = false := by cases hf : f.eval α <;> simp_all
    have hgF : g.eval α = false := by cases hg : g.eval α <;> simp_all
    rw [hfF, hgF]
    have exFalse : ∀ h : CNF n, h.eval α = false → ∃ c ∈ h, c.eval α = false := fun h hh => by
      by_contra hno; push Not at hno
      have ht : h.eval α = true := (CNF.eval_eq_true_iff h α).mpr fun c hc => by
        cases hce : c.eval α <;> simp_all
      rw [hh] at ht; cases ht
    obtain ⟨c₁, hc₁, hc₁F⟩ := exFalse f hfF; obtain ⟨c₂, hc₂, hc₂F⟩ := exFalse g hgF
    let c : Clause n := dedupLits (c₁ ++ c₂)
    have hc_eval : Clause.eval c α = false := by
      rw [← Bool.not_eq_true, Clause.eval_eq_true_iff]; rintro ⟨l, hl, hev⟩
      rcases List.mem_append.mp (mem_dedupLits.mp (by simpa [c] using hl)) with hl1 | hl2
      · have := (Clause.eval_eq_true_iff c₁ α).mpr ⟨l, hl1, hev⟩; simp_all
      · have := (Clause.eval_eq_true_iff c₂ α).mpr ⟨l, hl2, hev⟩; simp_all
    have hc_nt : isTautology c = false := by
      cases hbt : isTautology c with
      | false => rfl
      | true => have := eval_eq_true_of_isTautology hbt α; simp_all
    have hc_mem : c ∈ combineCNFs f g := by
      simp only [combineCNFs, List.mem_filter, List.mem_flatMap, List.mem_map, Bool.not_eq_true']
      exact ⟨⟨c₁, hc₁, c₂, hc₂, rfl⟩, hc_nt⟩
    cases he : (combineCNFs f g).eval α with
    | false => rfl
    | true => have := (CNF.eval_eq_true_iff (combineCNFs f g) α).mp he c hc_mem; simp_all

/-- Every clause in `combineCNFs f g` is non-tautological and draws variables from `f` or `g`. -/
theorem combineCNFs_not_taut_and_vars {n : Nat} {f g : CNF n} {V₁ V₂ : Finset (Fin n)}
    (hf : ∀ c ∈ f, ∀ l ∈ c, l.var ∈ V₁) (hg : ∀ c ∈ g, ∀ l ∈ c, l.var ∈ V₂)
    {c : Clause n} (hc : c ∈ combineCNFs f g) :
    isTautology c = false ∧ ∀ l ∈ c, l.var ∈ V₁ ∪ V₂ := by
  simp only [combineCNFs, List.mem_filter, List.mem_flatMap, List.mem_map, Bool.not_eq_true'] at hc
  rcases hc with ⟨⟨c₁, hc₁, c₂, hc₂, rfl⟩, hnt⟩
  refine ⟨hnt, fun l hl => ?_⟩
  rcases List.mem_append.mp (mem_dedupLits.mp hl) with hl1 | hl2
  · exact Finset.mem_union_left _ (hf c₁ hc₁ l hl1)
  · exact Finset.mem_union_right _ (hg c₂ hc₂ l hl2)

/-- XORification of a single literal `l : Lit N` across `G : BipartiteGraph N n`. -/
def xorifyLit {N n : Nat} (G : BipartiteGraph N n) (l : Lit N) : CNF n :=
  parityCNF (nbrList G l.var) l.sign

/-- **Definition 2.2 (`xorifyClause`):** Recycled XORification of a clause `C : Clause N` with
trivial tautological clauses pruned away. -/
def xorifyClause {N n : Nat} (G : BipartiteGraph N n) : Clause N → CNF n
  | [] => [[]]
  | l :: ls => combineCNFs (xorifyLit G l) (xorifyClause G ls)

/-- **Definition 2.2 (`xorifyCNF`):** Recycled XORification `F[G]` of `F : CNF N`. -/
def xorifyCNF {N n : Nat} (F : CNF N) (G : BipartiteGraph N n) : CNF n :=
  F.flatMap (xorifyClause G)

/-- Semantic evaluation of `xorifyLit G l` equals evaluating `l` under `xorVarEval G α`. -/
theorem xorifyLit_eval {N n : Nat} (G : BipartiteGraph N n) (l : Lit N) (α : Assignment n) :
    (xorifyLit G l).eval α = l.eval (xorVarEval G α) := by
  cases h : (xorifyLit G l).eval α with
  | true =>
      have hiff := (parityCNF_eval_iff (nbrList G l.var) l.sign α).mp h
      symm
      exact hiff
  | false =>
      have hne : (xorifyLit G l).eval α ≠ true := by simp [h]
      have hiff : ¬ ((nbrList G l.var).foldl (fun b v => xor b (α v)) false == l.sign) = true :=
        mt (parityCNF_eval_iff (nbrList G l.var) l.sign α).mpr hne
      symm
      cases hev : l.eval (xorVarEval G α) with
      | false => rfl
      | true => exact False.elim (hiff hev)

/-- Semantic evaluation of `xorifyClause G C` equals `C.eval (xorVarEval G α)`. -/
theorem xorifyClause_eval {N n : Nat} (G : BipartiteGraph N n) (C : Clause N) (α : Assignment n) :
    (xorifyClause G C).eval α = C.eval (xorVarEval G α) := by
  induction C with
  | nil => simp [xorifyClause, CNF.eval, Clause.eval]
  | cons l ls ih => simp only [xorifyClause, combineCNFs_eval, xorifyLit_eval, ih, Clause.eval_cons]

/-- **Semantic Substitution Invariance:** Evaluating `xorifyCNF F G` at `α` equals evaluating `F`
at `xorVarEval G α`. -/
theorem xorifyCNF_eval {N n : Nat} (F : CNF N) (G : BipartiteGraph N n) (α : Assignment n) :
    (xorifyCNF F G).eval α = F.eval (xorVarEval G α) := by
  induction F with
  | nil => simp [xorifyCNF, CNF.eval]
  | cons C Cs ih =>
      simp only [xorifyCNF, List.flatMap_cons, CNF.eval, List.all_append, List.all_cons] at ih ⊢
      have h1 : (xorifyClause G C).all (fun c => c.eval α) = Clause.eval C (xorVarEval G α) := by
        simpa [CNF.eval] using xorifyClause_eval G C α
      have h2 : (List.flatMap (xorifyClause G) Cs).all (fun c => c.eval α) =
          CNF.eval Cs (xorVarEval G α) := by
        simpa [xorifyCNF, CNF.eval] using ih
      rw [h1, h2]; rfl

/-- Unsatisfiability of `F` implies unsatisfiability of `xorifyCNF F G`. -/
theorem xorifyCNF_unsat {N n : Nat} {F : CNF N} (G : BipartiteGraph N n)
    (hunsat : F.Unsatisfiable) : (xorifyCNF F G).Unsatisfiable := by
  intro α; rw [xorifyCNF_eval, hunsat]

/-- Every clause in `xorifyClause G C` is non-tautological and uses only variables in
`G.nhbd (clauseVarSet C)`. -/
theorem xorifyClause_not_taut_and_vars {N n : Nat} (G : BipartiteGraph N n) (C : Clause N)
    {c : Clause n} (hc : c ∈ xorifyClause G C) :
    isTautology c = false ∧ ∀ l ∈ c, l.var ∈ G.nhbd (clauseVarSet C) := by
  induction C generalizing c with
  | nil =>
      simp only [xorifyClause, List.mem_singleton] at hc; subst hc
      exact ⟨by simp [isTautology], fun _ h => nomatch h⟩
  | cons l ls ih =>
      simp only [xorifyClause] at hc
      have hlit : ∀ d ∈ xorifyLit G l, ∀ lt ∈ d, lt.var ∈ G l.var := by
        intro d hd lt hlt
        exact (mem_nbrList G l.var lt.var).mp
          ((parityCNF_vars_and_not_taut _ (nodup_nbrList G l.var) l.sign hd).1 lt hlt)
      have hres := combineCNFs_not_taut_and_vars hlit (fun d hd => (ih hd).2) hc
      refine ⟨hres.1, fun lt hlt => ?_⟩
      rcases Finset.mem_union.mp (hres.2 lt hlt) with hm | hm
      · exact mem_nhbd_iff.mpr ⟨l.var, mem_clauseVarSet_iff.mpr ⟨l, List.mem_cons_self, rfl⟩, hm⟩
      · rcases mem_nhbd_iff.mp hm with ⟨u, hu, hvu⟩
        rcases mem_clauseVarSet_iff.mp hu with ⟨l', hl', rfl⟩
        exact mem_nhbd_iff.mpr ⟨l'.var,
          mem_clauseVarSet_iff.mpr ⟨l', List.mem_cons_of_mem _ hl', rfl⟩, hvu⟩

/-- Every clause in `xorifyCNF F G` is non-tautological. -/
theorem xorifyCNF_not_taut {N n : Nat} {F : CNF N} {G : BipartiteGraph N n} {c : Clause n}
    (hc : c ∈ xorifyCNF F G) : isTautology c = false := by
  obtain ⟨C, _, hcC⟩ := List.mem_flatMap.mp hc; exact (xorifyClause_not_taut_and_vars G C hcC).1

/-- Width of every clause in `xorifyClause G C` is at most `d * clauseWidth C` when left
degrees of `G` are at most `d`. -/
theorem xorifyClause_width_le {N n d : Nat} {G : BipartiteGraph N n}
    (hdeg : ∀ u : Fin N, (G u).card ≤ d) (C : Clause N) {c : Clause n}
    (hc : c ∈ xorifyClause G C) : clauseWidth c ≤ d * clauseWidth C := by
  obtain ⟨hnt, hvars⟩ := xorifyClause_not_taut_and_vars G C hc; rw [← card_clauseVarSet_eq_width_of_not_taut hnt]
  have hsub : clauseVarSet c ⊆ G.nhbd (clauseVarSet C) := fun v hv => by
    obtain ⟨l, hl, rfl⟩ := mem_clauseVarSet_iff.mp hv; exact hvars l hl
  calc (clauseVarSet c).card ≤ (G.nhbd (clauseVarSet C)).card := Finset.card_le_card hsub
    _ ≤ d * (clauseVarSet C).card := nhbd_card_le_mul hdeg _
    _ ≤ d * clauseWidth C := Nat.mul_le_mul_left d (card_clauseVarSet_le_width C)

/-- CNF width bound: `cnfWidth (xorifyCNF F G) ≤ d * cnfWidth F` for left degrees `≤ d`. -/
theorem xorifyCNF_width_le {N n d : Nat} (F : CNF N) {G : BipartiteGraph N n}
    (hdeg : ∀ u : Fin N, (G u).card ≤ d) :
    cnfWidth (xorifyCNF F G) ≤ d * cnfWidth F := by
  apply cnfWidth_le_of_all
  intro c hc; obtain ⟨C, hCF, hcC⟩ := List.mem_flatMap.mp hc
  exact (xorifyClause_width_le hdeg C hcC).trans
    (Nat.mul_le_mul_left d (clauseWidth_le_cnfWidth hCF))

private theorem mem_clause_of_falsifyClauseWith_false {n : Nat} {c : Clause n}
    (hnt : isTautology c = false) {base : Assignment n} {l : Lit n}
    (hlv : l.var ∈ clauseVarSet c) (heval : l.eval (falsifyClauseWith c base) = false) :
    l ∈ c := by
  rcases l with ⟨v, s⟩
  obtain ⟨⟨v', s'⟩, hl', hv'⟩ := mem_clauseVarSet_iff.mp hlv; dsimp only at hv'; rw [hv'] at hl'
  have hno := (isTautology_eq_false c).mp hnt v
  cases s with
  | true =>
      cases s' with
      | true => exact hl'
      | false =>
          have hnt_t : ⟨v, true⟩ ∉ c := fun ht => hno ⟨ht, hl'⟩
          simp [Lit.eval, falsifyClauseWith, hnt_t, hl'] at heval
  | false =>
      cases s' with
      | true => simp [Lit.eval, falsifyClauseWith, hl'] at heval
      | false => exact hl'

private theorem clauseSet_sub_vars_and_not_taut {n : Nat} {d c : Clause n} {V : Finset (Fin n)}
    (hsub : clauseSet d ⊆ clauseSet c) (hnt : isTautology c = false)
    (hvars : clauseVarSet c ⊆ V) :
    isTautology d = false ∧ clauseVarSet d ⊆ V := by
  have hmem : ∀ l ∈ d, l ∈ c := fun l hl =>
    List.mem_toFinset.mp (hsub (List.mem_toFinset.mpr hl))
  refine ⟨(isTautology_eq_false d).mpr fun v ⟨ht, hf⟩ =>
    (isTautology_eq_false c).mp hnt v ⟨hmem _ ht, hmem _ hf⟩, fun v hv => ?_⟩
  obtain ⟨l, hl, rfl⟩ := mem_clauseVarSet_iff.mp hv; exact hvars (mem_clauseVarSet_iff.mpr ⟨l, hmem l hl, rfl⟩)

private theorem cfgMaxWidth_le_of_all {n : Nat} (cs : List (Clause n)) (B : Nat)
    (hcs : ∀ c ∈ cs, clauseWidth c ≤ B) : cfgMaxWidth cs ≤ B := by
  dsimp only [cfgMaxWidth]
  have hfold : ∀ (xs : List (Clause n)) (init : Nat), init ≤ B →
      (∀ c ∈ xs, clauseWidth c ≤ B) →
      xs.foldl (fun m d => max m (clauseWidth d)) init ≤ B := by
    intro xs
    induction xs with
    | nil => intro init hi _; exact hi
    | cons d ds ihxs =>
        intro init hi hxs
        exact ihxs (max init (clauseWidth d)) (Nat.max_le.mpr ⟨hi, hxs d List.mem_cons_self⟩)
          fun x hx => hxs x (List.mem_cons_of_mem _ hx)
  exact hfold cs 0 (Nat.zero_le B) hcs

private theorem semantic_entails_resConfig {n : Nat} (cnf : CNF n) (V : Finset (Fin n))
    (maxW : Nat) (hV_card : V.card ≤ maxW) (cfg H : List (Clause n))
    (hcfg : ∀ c ∈ cfg, isTautology c = false ∧ clauseWidth c ≤ maxW)
    (hH : ∀ h ∈ H, h ∈ cfg ∧ clauseVarSet h ⊆ V)
    (D : Clause n) (hD_nt : isTautology D = false) (hD_vars : clauseVarSet D ⊆ V)
    (hent : ∀ α : Assignment n, (∀ h ∈ H, h.eval α = true) → D.eval α = true) :
    ∃ ss : List (ResConfigStep n), resConfigValid cnf cfg ss = true ∧
      (∀ m ∈ resConfigTrace cfg ss, cfgMaxWidth m ≤ maxW) ∧
      (∀ c ∈ cfg, c ∈ resConfigRun cfg ss) ∧
      (∀ c ∈ resConfigRun cfg ss, isTautology c = false ∧ clauseWidth c ≤ maxW) ∧
      ∃ D' ∈ resConfigRun cfg ss, clauseSet D' ⊆ clauseSet D := by
  suffices hgen : ∀ k : Nat, ∀ cfg0 : List (Clause n), ∀ D0 : Clause n,
      (V \ clauseVarSet D0).card = k →
      (∀ c ∈ cfg0, isTautology c = false ∧ clauseWidth c ≤ maxW) →
      (∀ h ∈ H, h ∈ cfg0 ∧ clauseVarSet h ⊆ V) → isTautology D0 = false → clauseVarSet D0 ⊆ V →
      (∀ α : Assignment n, (∀ h ∈ H, h.eval α = true) → D0.eval α = true) →
      ∃ ss : List (ResConfigStep n), resConfigValid cnf cfg0 ss = true ∧
        (∀ m ∈ resConfigTrace cfg0 ss, cfgMaxWidth m ≤ maxW) ∧
        (∀ c ∈ cfg0, c ∈ resConfigRun cfg0 ss) ∧
        (∀ c ∈ resConfigRun cfg0 ss, isTautology c = false ∧ clauseWidth c ≤ maxW) ∧
        ∃ D' ∈ resConfigRun cfg0 ss, clauseSet D' ⊆ clauseSet D0 from
    hgen (V \ clauseVarSet D).card cfg D rfl hcfg hH hD_nt hD_vars hent
  intro k
  induction k with
  | zero =>
      intro cfg0 D0 hk hcfg0 hH0 hD0_nt _ hent0
      have hVsub : V ⊆ clauseVarSet D0 := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hk)
      let α : Assignment n := falsifyClauseWith D0 (fun _ => false)
      have hD0F : D0.eval α = false := eval_falsifyClauseWith hD0_nt (fun _ => false)
      have hex : ∃ h ∈ H, h.eval α = false := by
        by_contra hall; push Not at hall
        have htrue := hent0 α fun h hh => by cases he : h.eval α <;> simp_all
        rw [hD0F] at htrue; cases htrue
      obtain ⟨h, hhH, hhF⟩ := hex; obtain ⟨hhCfg, hhV⟩ := hH0 h hhH
      have hhSub : clauseSet h ⊆ clauseSet D0 := fun l hl => by
        have hlh := List.mem_toFinset.mp hl; have hlv := hVsub (hhV (mem_clauseVarSet_iff.mpr ⟨l, hlh, rfl⟩))
        have hlF : l.eval α = false := by
          cases hev : l.eval α
          · rfl
          · have := (Clause.eval_eq_true_iff h α).mpr ⟨l, hlh, hev⟩; rw [hhF] at this; cases this
        exact List.mem_toFinset.mpr (mem_clause_of_falsifyClauseWith_false hD0_nt hlv hlF)
      exact ⟨[], rfl, (fun m hm => by
        simp only [resConfigTrace, List.mem_singleton] at hm; rw [hm]
        exact cfgMaxWidth_le_of_all cfg0 maxW fun c hc => (hcfg0 c hc).2),
        fun _ h => h, hcfg0, h, hhCfg, hhSub⟩
  | succ k ih =>
      intro cfg0 D0 hk hcfg0 hH0 hD0_nt hD0_vars hent0
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (V \ clauseVarSet D0).card)
      rcases Finset.mem_sdiff.mp hv with ⟨hvV, hv_not_D0⟩
      let D_pos : Clause n := ⟨v, true⟩ :: D0; let D_neg : Clause n := ⟨v, false⟩ :: D0
      have hnot_s : ∀ s : Bool, isTautology (⟨v, s⟩ :: D0) = false := fun s => by
        rw [isTautology_eq_false]; intro w ⟨ht, hf⟩
        rcases List.mem_cons.mp ht with h1 | h2 <;> rcases List.mem_cons.mp hf with h3 | h4
        · cases s with | false => cases h1 | true => cases h3
        · have hwu : w = v := congrArg Lit.var h1; subst hwu
          cases s with | false => cases h1 | true => exact hv_not_D0 (mem_clauseVarSet_iff.mpr ⟨_, h4, rfl⟩)
        · have hwu : w = v := congrArg Lit.var h3; subst hwu
          cases s with | false => exact hv_not_D0 (mem_clauseVarSet_iff.mpr ⟨_, h2, rfl⟩) | true => cases h3
        · exact (isTautology_eq_false D0).mp hD0_nt w ⟨h2, h4⟩
      have hsdiff_erase : V \ insert v (clauseVarSet D0) = (V \ clauseVarSet D0).erase v := by
        ext w; simp [Finset.mem_sdiff, Finset.mem_erase, and_left_comm]
      have hvars_s : ∀ s : Bool, clauseVarSet (⟨v, s⟩ :: D0) = insert v (clauseVarSet D0) :=
        fun s => by ext w; simp [mem_clauseVarSet_iff, eq_comm]
      have hk_s : ∀ s : Bool, (V \ clauseVarSet (⟨v, s⟩ :: D0)).card = k := fun s => by
        rw [hvars_s s, hsdiff_erase, Finset.card_erase_of_mem hv, hk]; simp
      obtain ⟨ss₁, hval₁, hmw₁, hkeep₁, hcfg₁, dL, hdL_mem, hdL_sub⟩ := ih cfg0 D_pos (hk_s true)
        hcfg0 hH0 (hnot_s true) (by rw [hvars_s true]; exact Finset.insert_subset_iff.mpr ⟨hvV, hD0_vars⟩)
        fun α hα => by rw [Clause.eval_cons, hent0 α hα, Bool.or_true]
      let cfg₁ := resConfigRun cfg0 ss₁
      obtain ⟨ss₂, hval₂, hmw₂, hkeep₂, hcfg₂, dR, hdR_mem, hdR_sub⟩ := ih cfg₁ D_neg (hk_s false)
        hcfg₁ (fun h hh => ⟨hkeep₁ h (hH0 h hh).1, (hH0 h hh).2⟩) (hnot_s false)
        (by rw [hvars_s false]; exact Finset.insert_subset_iff.mpr ⟨hvV, hD0_vars⟩)
        fun α hα => by rw [Clause.eval_cons, hent0 α hα, Bool.or_true]
      let cfg₂ := resConfigRun cfg₁ ss₂; have hdL_in_2 : dL ∈ cfg₂ := hkeep₂ dL hdL_mem
      have hval₁₂ : resConfigValid cnf cfg0 (ss₁ ++ ss₂) = true := by rw [resConfigValid_append, hval₁, hval₂]; rfl
      have hmw₁₂ : ∀ m ∈ resConfigTrace cfg0 (ss₁ ++ ss₂), cfgMaxWidth m ≤ maxW := fun m hm => by
        rcases mem_resConfigTrace_append cfg0 ss₁ ss₂ hm with hL | hR
        · exact hmw₁ m hL
        · exact hmw₂ m hR
      have hkeep₁₂ : ∀ c ∈ cfg0, c ∈ cfg₂ := fun c hc => hkeep₂ c (hkeep₁ c hc)
      have hrun12 : resConfigRun cfg0 (ss₁ ++ ss₂) = cfg₂ := resConfigRun_append cfg0 ss₁ ss₂
      by_cases hvp : ⟨v, true⟩ ∈ dL
      · by_cases hvn : ⟨v, false⟩ ∈ dR
        · obtain ⟨iL, hiL, rfl_dL⟩ := List.mem_iff_getElem.mp hdL_in_2
          obtain ⟨iR, hiR, rfl_dR⟩ := List.mem_iff_getElem.mp hdR_mem; let st : ResConfigStep n := .resolve v iL iR
          have hst_val : st.isValid cnf cfg₂ = true := by
            dsimp only [st, ResConfigStep.isValid]; rw [List.getElem?_eq_getElem hiL, List.getElem?_eq_getElem hiR]
            simp [rfl_dL, rfl_dR, hvp, hvn]
          let dOut := exactResolvent (cfg₂.getD iL []) (cfg₂.getD iR []) v
          have hdOut_eq : dOut = exactResolvent dL dR v := by
            dsimp only [dOut]; rw [bbGetD_eq_getElem cfg₂ hiL [], bbGetD_eq_getElem cfg₂ hiR [], rfl_dL, rfl_dR]
          have hdOut_sub : clauseSet dOut ⊆ clauseSet D0 := by
            rw [hdOut_eq, clauseSet_exactResolvent]
            refine Finset.union_subset (fun l hl => ?_) (fun l hl => ?_)
            · rcases Finset.mem_sdiff.mp hl with ⟨hlL, hne⟩
              rcases (by simpa [D_pos, clauseSet] using hdL_sub hlL) with rfl | hl0
              · exact False.elim (hne (Finset.mem_singleton.mpr rfl))
              · exact List.mem_toFinset.mpr hl0
            · rcases Finset.mem_sdiff.mp hl with ⟨hlR, hne⟩
              rcases (by simpa [D_neg, clauseSet] using hdR_sub hlR) with rfl | hl0
              · exact False.elim (hne (Finset.mem_singleton.mpr rfl))
              · exact List.mem_toFinset.mpr hl0
          have hdOut_inv := clauseSet_sub_vars_and_not_taut hdOut_sub hD0_nt hD0_vars
          have hdOut_w : clauseWidth dOut ≤ maxW := by
            rw [← card_clauseVarSet_eq_width_of_not_taut hdOut_inv.1]
            exact (Finset.card_le_card hdOut_inv.2).trans hV_card
          refine ⟨ss₁ ++ ss₂ ++ [st],
            (by rw [resConfigValid_append, hval₁₂, hrun12, Bool.true_and]; simp [resConfigValid, hst_val]),
            fun m hm => ?_,
            (fun c hc => by rw [resConfigRun_append, resConfigRun_append]; exact List.mem_append_left _ (hkeep₁₂ c hc)),
            fun c hc => ?_, dOut,
            (by rw [resConfigRun_append, resConfigRun_append]; exact List.mem_append_right _ List.mem_cons_self),
            hdOut_sub⟩
          · rcases mem_resConfigTrace_append cfg0 (ss₁ ++ ss₂) [st] hm with hm₁₂ | hm₃
            · exact hmw₁₂ m hm₁₂
            · simp only [hrun12, resConfigTrace, ResConfigStep.next, List.mem_cons,
                List.not_mem_nil, or_false] at hm₃
              rcases hm₃ with rfl | rfl
              · rw [← hrun12]; exact hmw₁₂ _ (resConfigRun_mem_trace cfg0 (ss₁ ++ ss₂))
              · refine cfgMaxWidth_le_of_all (cfg₂ ++ [dOut]) maxW fun c hc => ?_
                rcases List.mem_append.mp hc with hc2 | hcOut
                · exact (hcfg₂ c hc2).2
                · rw [List.mem_singleton.mp hcOut]; exact hdOut_w
          · rw [resConfigRun_append, resConfigRun_append] at hc
            rcases List.mem_append.mp (show c ∈ cfg₂ ++ [dOut] from hc) with hc2 | hcOut
            · exact hcfg₂ c hc2
            · rw [List.mem_singleton.mp hcOut]; exact ⟨hdOut_inv.1, hdOut_w⟩
        · exact ⟨ss₁ ++ ss₂, hval₁₂, hmw₁₂, hrun12 ▸ hkeep₁₂, hrun12 ▸ hcfg₂, dR, hrun12 ▸ hdR_mem,
            fun l hl => by
              rcases (by simpa [D_neg, clauseSet] using hdR_sub hl) with rfl | hl0
              · exact False.elim (hvn (List.mem_toFinset.mp hl))
              · exact List.mem_toFinset.mpr hl0⟩
      · exact ⟨ss₁ ++ ss₂, hval₁₂, hmw₁₂, hrun12 ▸ hkeep₁₂, hrun12 ▸ hcfg₂, dL, hrun12 ▸ hdL_in_2,
          fun l hl => by
            rcases (by simpa [D_pos, clauseSet] using hdL_sub hl) with rfl | hl0
            · exact False.elim (hvp (List.mem_toFinset.mp hl))
            · exact List.mem_toFinset.mpr hl0⟩

private theorem download_all_resConfig {n : Nat} (cnf : CNF n) (cfg cs : List (Clause n)) (hcs : ∀ c ∈ cs, c ∈ cnf) :
    ∃ ss : List (ResConfigStep n), resConfigValid cnf cfg ss = true ∧
      resConfigRun cfg ss = cfg ++ cs ∧
      (∀ m ∈ resConfigTrace cfg ss, ∃ xs, m = cfg ++ xs ∧ ∀ c ∈ xs, c ∈ cs) := by
  induction cs generalizing cfg with
  | nil => exact ⟨[], rfl, by simp [resConfigRun], fun m hm => by
      rw [resConfigTrace, List.mem_singleton] at hm; exact ⟨[], by simpa using hm, fun _ h => by cases h⟩⟩
  | cons c cs ih =>
      have hc := hcs c List.mem_cons_self
      obtain ⟨ss', hval', hrun', htr'⟩ := ih (cfg ++ [c]) (fun x hx => hcs x (List.mem_cons_of_mem _ hx))
      refine ⟨.download c :: ss', by simp [resConfigValid, ResConfigStep.isValid, ResConfigStep.next, hc, hval'],
        by simp [resConfigRun, ResConfigStep.next, hrun', List.append_assoc], fun m hm => ?_⟩
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact ⟨[], by simp, fun _ h => by cases h⟩
      · obtain ⟨xs, hmeq, hxs⟩ := htr' m hm'
        exact ⟨c :: xs, by simp [hmeq, List.append_assoc], fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hxs x hx')⟩

private theorem collect_cov_list {n : Nat} (V_pair : Finset (Fin n)) (curG xs : List (Clause n))
    (hxs : ∀ x ∈ xs, ∃ x' ∈ curG, clauseSet x' ⊆ clauseSet x ∧ clauseVarSet x ⊆ V_pair) :
    ∃ H : List (Clause n), (∀ h ∈ H, h ∈ curG ∧ clauseVarSet h ⊆ V_pair) ∧
      (∀ α : Assignment n, (∀ h ∈ H, h.eval α = true) → xs.all (fun x => x.eval α) = true) := by
  induction xs with
  | nil => exact ⟨[], (fun _ h => False.elim (by cases h)), fun _ _ => rfl⟩
  | cons x xs ih =>
      obtain ⟨x', hx'mem, hx'sub, hx_subV⟩ := hxs x List.mem_cons_self
      obtain ⟨H', hH', hev'⟩ := ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)
      refine ⟨x' :: H', fun h hh => ?_, fun α hα => ?_⟩
      · rcases List.mem_cons.mp hh with rfl | hh'
        · exact ⟨hx'mem, fun v hv => by
            obtain ⟨l, hl, rfl⟩ := mem_clauseVarSet_iff.mp hv
            exact hx_subV (mem_clauseVarSet_iff.mpr ⟨l, List.mem_toFinset.mp (hx'sub (List.mem_toFinset.mpr hl)), rfl⟩)⟩
        · exact hH' h hh'
      · simp only [List.all_cons, Bool.and_eq_true]
        obtain ⟨l, hl, hevl⟩ := (Clause.eval_eq_true_iff x' α).mp (hα x' List.mem_cons_self)
        exact ⟨(Clause.eval_eq_true_iff x α).mpr ⟨l, List.mem_toFinset.mp (hx'sub (List.mem_toFinset.mpr hl)), hevl⟩,
          hev' α fun h hh => hα h (List.mem_cons_of_mem _ hh)⟩

/-- **Observation 2.3 (`obs:width-xorified`):** If `F` has a `ResConfigProof` of width `≤ w`
and `G` has left degrees bounded by `d`, then `xorifyCNF F G` has a `ResConfigProof` of width
at most `2 * d * w`. -/
theorem obs_width_xorified {N n d w : Nat} {F : CNF N} {G : BipartiteGraph N n}
    (hdeg : ∀ u : Fin N, (G u).card ≤ d) (π : ResConfigProof F) (hw : π.maxWidth ≤ w) :
    ∃ π' : ResConfigProof (xorifyCNF F G), π'.maxWidth ≤ 2 * d * w := by
  have hcfg_step : ∀ (ss : List (ResConfigStep N)) (cfgF : List (Clause N)) (cfgG : List (Clause n)),
      resConfigValid F cfgF ss = true → (∀ m ∈ resConfigTrace cfgF ss, cfgMaxWidth m ≤ w) →
      (∀ D ∈ cfgG, isTautology D = false ∧ clauseWidth D ≤ 2 * d * w) →
      (∀ C ∈ cfgF, ∀ D ∈ xorifyClause G C, ∃ D' ∈ cfgG, clauseSet D' ⊆ clauseSet D) →
      ∃ ssG : List (ResConfigStep n), resConfigValid (xorifyCNF F G) cfgG ssG = true ∧
        (∀ m ∈ resConfigTrace cfgG ssG, cfgMaxWidth m ≤ 2 * d * w) ∧
        (∀ D ∈ resConfigRun cfgG ssG, isTautology D = false ∧ clauseWidth D ≤ 2 * d * w) ∧
        ∀ C ∈ resConfigRun cfgF ss, ∀ D ∈ xorifyClause G C,
          ∃ D' ∈ resConfigRun cfgG ssG, clauseSet D' ⊆ clauseSet D := by
    intro ss
    induction ss with
    | nil =>
        intro cfgF cfgG _ _ hG hcov
        exact ⟨[], rfl, (fun m hm => by
          simp only [resConfigTrace, List.mem_singleton] at hm; rw [hm]
          exact cfgMaxWidth_le_of_all cfgG (2 * d * w) fun D hD => (hG D hD).2), hG, hcov⟩
    | cons s ss ih =>
        intro cfgF cfgG hv hmw hG hcov; simp only [resConfigValid, Bool.and_eq_true] at hv
        have hmw_cur : cfgMaxWidth cfgF ≤ w := hmw cfgF List.mem_cons_self
        have hmw_tail : ∀ m ∈ resConfigTrace (s.next cfgF) ss, cfgMaxWidth m ≤ w :=
          fun m hm => hmw m (List.mem_cons_of_mem _ hm)
        cases s with
        | erase keep =>
            have hkeep : ∀ i ∈ keep, i < cfgF.length := by
              simp only [ResConfigStep.isValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
              exact hv.1.2
            exact ih (ResConfigStep.erase keep |>.next cfgF) cfgG hv.2 hmw_tail hG
              fun C hC => hcov C (mem_map_getD_of_lt hkeep hC)
        | download C =>
            have hCF := of_decide_eq_true hv.1
            have hCw : clauseWidth C ≤ w :=
              (clauseWidth_le_cfgMaxWidth (List.mem_append_right _ List.mem_cons_self)).trans
                (hmw _ (by simp only [resConfigTrace, ResConfigStep.next]
                           exact List.mem_cons_of_mem _ (by cases ss <;> exact List.mem_cons_self)))
            obtain ⟨ss1, hv1, hrun1, htr1⟩ := download_all_resConfig (xorifyCNF F G) cfgG (xorifyClause G C)
              fun D hD => List.mem_flatMap.mpr ⟨C, hCF, hD⟩
            have hDw_xs : ∀ D ∈ xorifyClause G C, isTautology D = false ∧ clauseWidth D ≤ 2 * d * w := fun D hD =>
              ⟨(xorifyClause_not_taut_and_vars G C hD).1, by
                calc clauseWidth D ≤ d * clauseWidth C := xorifyClause_width_le hdeg C hD
                  _ ≤ d * w := Nat.mul_le_mul_left d hCw
                  _ ≤ 2 * d * w := by nlinarith⟩
            have hG1 : ∀ D ∈ resConfigRun cfgG ss1, isTautology D = false ∧ clauseWidth D ≤ 2 * d * w := fun D hD => by
              rw [hrun1] at hD; rcases List.mem_append.mp hD with h1 | h2
              · exact hG D h1
              · exact hDw_xs D h2
            have hmw1 : ∀ m ∈ resConfigTrace cfgG ss1, cfgMaxWidth m ≤ 2 * d * w := fun m hm => by
              obtain ⟨xs, rfl, hxs⟩ := htr1 m hm
              exact cfgMaxWidth_le_of_all (cfgG ++ xs) (2 * d * w) fun D hD => by
                rcases List.mem_append.mp hD with h1 | h2
                · exact (hG D h1).2
                · exact (hDw_xs D (hxs D h2)).2
            have hcov1 : ∀ C' ∈ cfgF ++ [C], ∀ D ∈ xorifyClause G C',
                ∃ D' ∈ resConfigRun cfgG ss1, clauseSet D' ⊆ clauseSet D := by
              intro C' hC' D hD; rw [hrun1]; rcases List.mem_append.mp hC' with h1 | h2
              · obtain ⟨D', hD', hsub⟩ := hcov C' h1 D hD; exact ⟨D', List.mem_append_left _ hD', hsub⟩
              · rw [List.mem_singleton.mp h2] at hD; exact ⟨D, List.mem_append_right _ hD, Subset.rfl⟩
            obtain ⟨ss2, hv2, hmw2, hinv2, hcov2⟩ := ih (cfgF ++ [C]) (resConfigRun cfgG ss1) hv.2 hmw_tail hG1 hcov1
            exact ⟨ss1 ++ ss2, by rw [resConfigValid_append, hv1, hv2]; rfl,
              (fun m hm => by
                rcases mem_resConfigTrace_append cfgG ss1 ss2 hm with h1 | h2
                · exact hmw1 m h1
                · exact hmw2 m h2),
              by rw [resConfigRun_append]; exact hinv2, by rw [resConfigRun_append]; exact hcov2⟩
        | resolve v iL iR =>
            have hvalStep := hv.1; dsimp only [ResConfigStep.isValid] at hvalStep
            rcases hL : cfgF[iL]? with _ | cL
            · rw [hL] at hvalStep; cases hvalStep
            · rcases hR : cfgF[iR]? with _ | cR
              · rw [hL, hR] at hvalStep; cases hvalStep
              · have hcL_mem : cfgF.getD iL [] ∈ cfgF := by
                  have hiL : iL < cfgF.length := by
                    by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hL; cases hL
                  rw [bbGetD_eq_getElem cfgF hiL []]; exact List.getElem_mem hiL
                have hcR_mem : cfgF.getD iR [] ∈ cfgF := by
                  have hiR : iR < cfgF.length := by
                    by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hR; cases hR
                  rw [bbGetD_eq_getElem cfgF hiR []]; exact List.getElem_mem hiR
                let cL' := cfgF.getD iL []; let cR' := cfgF.getD iR []; let cOut := exactResolvent cL' cR' v
                let V_pair := G.nhbd (clauseVarSet cL' ∪ clauseVarSet cR')
                have hV_card : V_pair.card ≤ 2 * d * w := by
                  calc V_pair.card ≤ d * (clauseVarSet cL' ∪ clauseVarSet cR').card := nhbd_card_le_mul hdeg _
                    _ ≤ d * ((clauseVarSet cL').card + (clauseVarSet cR').card) :=
                        Nat.mul_le_mul_left d (Finset.card_union_le _ _)
                    _ ≤ d * (clauseWidth cL' + clauseWidth cR') :=
                        Nat.mul_le_mul_left d
                          (Nat.add_le_add (card_clauseVarSet_le_width cL') (card_clauseVarSet_le_width cR'))
                    _ ≤ d * (w + w) := Nat.mul_le_mul_left d
                        (Nat.add_le_add ((clauseWidth_le_cfgMaxWidth hcL_mem).trans hmw_cur)
                        ((clauseWidth_le_cfgMaxWidth hcR_mem).trans hmw_cur))
                    _ = 2 * d * w := by ring
                have hderive_list : ∀ (targets curG : List (Clause n)),
                    (∀ D ∈ curG, isTautology D = false ∧ clauseWidth D ≤ 2 * d * w) →
                    (∀ C ∈ cfgF, ∀ D ∈ xorifyClause G C, ∃ D' ∈ curG, clauseSet D' ⊆ clauseSet D) →
                    (∀ D ∈ targets, isTautology D = false ∧ clauseVarSet D ⊆ V_pair ∧
                      ∀ α : Assignment n, (xorifyClause G cL').eval α = true →
                        (xorifyClause G cR').eval α = true → D.eval α = true) →
                    ∃ ssMid : List (ResConfigStep n), resConfigValid (xorifyCNF F G) curG ssMid = true ∧
                      (∀ m ∈ resConfigTrace curG ssMid, cfgMaxWidth m ≤ 2 * d * w) ∧
                      (∀ D ∈ resConfigRun curG ssMid, isTautology D = false ∧ clauseWidth D ≤ 2 * d * w) ∧
                      (∀ c ∈ curG, c ∈ resConfigRun curG ssMid) ∧
                      ∀ D ∈ targets, ∃ D' ∈ resConfigRun curG ssMid, clauseSet D' ⊆ clauseSet D := by
                  intro targets; induction targets with
                  | nil =>
                      intro curG hcur _ _
                      exact ⟨[], rfl, (fun m hm => by
                        simp only [resConfigTrace, List.mem_singleton] at hm; rw [hm]
                        exact cfgMaxWidth_le_of_all curG (2 * d * w) fun D hD => (hcur D hD).2),
                        hcur, fun _ h => h, (fun _ h => False.elim (by cases h))⟩
                  | cons T Ts iht =>
                      intro curG hcur hcovcur htarg; have hTspec := htarg T List.mem_cons_self
                      obtain ⟨HL, hHL_prop, hHL_ev⟩ := collect_cov_list V_pair curG (xorifyClause G cL') fun x hx => by
                        obtain ⟨x', hx'mem, hx'sub⟩ := hcovcur cL' hcL_mem x hx
                        exact ⟨x', hx'mem, hx'sub, fun v hv => by
                          obtain ⟨l, hl, rfl⟩ := mem_clauseVarSet_iff.mp hv
                          rcases mem_nhbd_iff.mp ((xorifyClause_not_taut_and_vars G cL' hx).2 l hl) with ⟨u, hu, hvu⟩
                          exact mem_nhbd_iff.mpr ⟨u, Finset.mem_union_left _ hu, hvu⟩⟩
                      obtain ⟨HR, hHR_prop, hHR_ev⟩ := collect_cov_list V_pair curG (xorifyClause G cR') fun x hx => by
                        obtain ⟨x', hx'mem, hx'sub⟩ := hcovcur cR' hcR_mem x hx
                        exact ⟨x', hx'mem, hx'sub, fun v hv => by
                          obtain ⟨l, hl, rfl⟩ := mem_clauseVarSet_iff.mp hv
                          rcases mem_nhbd_iff.mp ((xorifyClause_not_taut_and_vars G cR' hx).2 l hl) with ⟨u, hu, hvu⟩
                          exact mem_nhbd_iff.mpr ⟨u, Finset.mem_union_right _ hu, hvu⟩⟩
                      obtain ⟨ssT, hvT, hmwT, hkeepT, hrunInvT, D', hD'mem, hD'sub⟩ :=
                        semantic_entails_resConfig (xorifyCNF F G) V_pair (2 * d * w) hV_card curG (HL ++ HR) hcur
                          (fun h hh => by
                            rcases List.mem_append.mp hh with h1 | h2
                            · exact hHL_prop h h1
                            · exact hHR_prop h h2)
                          T hTspec.1 hTspec.2.1 (fun α hα => hTspec.2.2 α
                            (hHL_ev α fun h hh => hα h (List.mem_append_left _ hh))
                            (hHR_ev α fun h hh => hα h (List.mem_append_right _ hh)))
                      obtain ⟨ssRest, hvRest, hmwRest, hrunInvRest, hkeepRest, hcovRest⟩ :=
                        iht (resConfigRun curG ssT) hrunInvT (fun C hC D hD => by
                          obtain ⟨D0, hD0, hsub0⟩ := hcovcur C hC D hD; exact ⟨D0, hkeepT D0 hD0, hsub0⟩)
                          fun D hD => htarg D (List.mem_cons_of_mem _ hD)
                      refine ⟨ssT ++ ssRest, (by rw [resConfigValid_append, hvT, hvRest]; rfl),
                        (fun m hm => by
                          rcases mem_resConfigTrace_append curG ssT ssRest hm with h1 | h2
                          · exact hmwT m h1
                          · exact hmwRest m h2),
                        (by rw [resConfigRun_append]; exact hrunInvRest),
                        (fun c hc => by rw [resConfigRun_append]; exact hkeepRest c (hkeepT c hc)),
                        fun D hD => ?_⟩
                      rw [resConfigRun_append]
                      rcases List.mem_cons.mp hD with rfl | hDTs
                      · exact ⟨D', hkeepRest D' hD'mem, hD'sub⟩
                      · exact hcovRest D hDTs
                obtain ⟨ssMid, hvMid, hmwMid, hinvMid, hkeepMid, hcovMid⟩ :=
                  hderive_list (xorifyClause G cOut) cfgG hG hcov fun D hD => by
                    have hntv := xorifyClause_not_taut_and_vars G cOut hD
                    refine ⟨hntv.1, fun w hw => ?_, fun α hLα hRα => ?_⟩
                    · obtain ⟨l, hl, rfl⟩ := mem_clauseVarSet_iff.mp hw
                      rcases mem_nhbd_iff.mp (hntv.2 l hl) with ⟨u, hu, hvu⟩
                      obtain ⟨l', hl', rfl⟩ := mem_clauseVarSet_iff.mp hu
                      rcases (mem_exactResolvent cL' cR' v l').mp hl' with ⟨hlL, _⟩ | ⟨hlR, _⟩
                      · exact mem_nhbd_iff.mpr
                          ⟨_, Finset.mem_union_left _ (mem_clauseVarSet_iff.mpr ⟨l', hlL, rfl⟩), hvu⟩
                      · exact mem_nhbd_iff.mpr
                          ⟨_, Finset.mem_union_right _ (mem_clauseVarSet_iff.mpr ⟨l', hlR, rfl⟩), hvu⟩
                    · have hL' : cL'.eval (xorVarEval G α) = true := by rwa [← xorifyClause_eval]
                      have hR' : cR'.eval (xorVarEval G α) = true := by rwa [← xorifyClause_eval]
                      have hcev : cOut.eval (xorVarEval G α) = true := exactResolvent_eval_true hL' hR'
                      rw [← xorifyClause_eval] at hcev; exact (CNF.eval_eq_true_iff _ α).mp hcev D hD
                obtain ⟨ss2, hv2, hmw2, hinv2, hcov2⟩ :=
                  ih ((ResConfigStep.resolve v iL iR).next cfgF) (resConfigRun cfgG ssMid)
                    hv.2 hmw_tail hinvMid fun C' hC' D hD => by
                      have hC'' : C' ∈ cfgF ∨ C' = cOut := by
                        simpa [ResConfigStep.next, hL, hR, cOut, cL', cR'] using hC'
                      rcases hC'' with h1 | rfl
                      · obtain ⟨D', hD', hsub⟩ := hcov C' h1 D hD; exact ⟨D', hkeepMid D' hD', hsub⟩
                      · exact hcovMid D hD
                exact ⟨ssMid ++ ss2, by rw [resConfigValid_append, hvMid, hv2]; rfl,
                  (fun m hm => by
                    rcases mem_resConfigTrace_append cfgG ssMid ss2 hm with h1 | h2
                    · exact hmwMid m h1
                    · exact hmw2 m h2),
                  by rw [resConfigRun_append]; exact hinv2, by rw [resConfigRun_append]; exact hcov2⟩
  obtain ⟨ssG, hvG, hmwG, _, hcovG⟩ := hcfg_step π.steps [] [] π.valid
    (fun m hm => (cfgMaxWidth_le_resConfig_maxWidth π hm).trans hw) (fun _ h => by cases h) (fun _ h => by cases h)
  have hnilG : [] ∈ resConfigRun [] ssG := by
    obtain ⟨D', hD'mem, hD'sub⟩ := hcovG [] π.derives_nil [] (by simp [xorifyClause])
    have : D' = [] := by
      by_contra hne; rcases List.exists_mem_of_ne_nil _ hne with ⟨l, hl⟩
      have := hD'sub (List.mem_toFinset.mpr hl); simp [clauseSet] at this
    rwa [← this]
  exact ⟨⟨ssG, hvG, hnilG⟩, resConfigTraceMaxWidth_le [] ssG (2 * d * w) hmwG⟩

/-! ### Singleton Matching Specialization & Subclause Simulation Utilities -/

private def clauseEqSet {n : Nat} (c₁ c₂ : Clause n) : Bool :=
  c₁.all (fun l => decide (l ∈ c₂)) && c₂.all (fun l => decide (l ∈ c₁))

private theorem clauseEqSet_true_iff {n : Nat} (c₁ c₂ : Clause n) :
    clauseEqSet c₁ c₂ = true ↔ clauseSet c₁ = clauseSet c₂ := by
  simp only [clauseEqSet, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Finset.ext_iff, clauseSet, List.mem_toFinset]
  exact ⟨fun ⟨h1, h2⟩ l => ⟨fun hl => h1 l hl, fun hl => h2 l hl⟩,
    fun h => ⟨fun l hl => (h l).mp hl, fun l hl => (h l).mpr hl⟩⟩

private def findClauseBySet {n : Nat} (target : Clause n) : List (Clause n) → Nat → Option Nat
  | [], _ => none
  | c :: cs, k => if clauseEqSet c target then some k else findClauseBySet target cs (k + 1)

private theorem findClauseBySet_some {n : Nat} (target : Clause n) (xs : List (Clause n))
    (k j : Nat) (h : findClauseBySet target xs k = some j) :
    k ≤ j ∧ j - k < xs.length ∧ clauseSet (xs.getD (j - k) []) = clauseSet target := by
  induction xs generalizing k with
  | nil => simp [findClauseBySet] at h
  | cons c cs ih =>
      dsimp only [findClauseBySet] at h
      split at h
      · rename_i heq; injection h with hkj; subst hkj
        exact ⟨le_refl _, by simp, by simp; exact (clauseEqSet_true_iff c target).mp (by simpa using heq)⟩
      · obtain ⟨hkj, hlt, hset⟩ := ih (k + 1) h
        have hsub : j - k = (j - (k + 1)) + 1 := by omega
        exact ⟨by omega, by simp; omega, by rw [hsub]; simpa using hset⟩

private theorem findClauseBySet_none {n : Nat} (target : Clause n) (xs : List (Clause n))
    (k : Nat) (h : findClauseBySet target xs k = none) :
    ∀ c ∈ xs, clauseSet c ≠ clauseSet target := by
  induction xs generalizing k with
  | nil => intro _ hc; cases hc
  | cons c cs ih =>
      dsimp only [findClauseBySet] at h; split at h
      · cases h
      · rename_i hne; intro d hd
        rcases List.mem_cons.mp hd with rfl | hcs
        · exact fun heq => hne ((clauseEqSet_true_iff d target).mpr heq)
        · exact ih (k + 1) h d hcs

private def dedupNatsAux (seen : List Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x ∈ seen then dedupNatsAux seen xs else x :: dedupNatsAux (x :: seen) xs

private def dedupNats (xs : List Nat) : List Nat := dedupNatsAux [] xs

private theorem dedupNatsAux_spec (seen xs : List Nat) (hseen : seen.Nodup) :
    (dedupNatsAux seen xs).Nodup ∧ (∀ y ∈ dedupNatsAux seen xs, y ∈ xs ∧ y ∉ seen) ∧
    (∀ y ∈ xs, y ∈ seen ∨ y ∈ dedupNatsAux seen xs) := by
  induction xs generalizing seen with
  | nil => refine ⟨?_, ?_, ?_⟩ <;> simp [dedupNatsAux]
  | cons x xs ih =>
      dsimp only [dedupNatsAux]
      split_ifs with hmem
      · obtain ⟨hnd, hm1, hm2⟩ := ih seen hseen
        exact ⟨hnd, fun y hy => ⟨List.mem_cons_of_mem _ (hm1 y hy).1, (hm1 y hy).2⟩, fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hxs; exact Or.inl hmem; exact hm2 y hxs⟩
      · obtain ⟨hnd, hm1, hm2⟩ := ih (x :: seen) (List.nodup_cons.mpr ⟨hmem, hseen⟩)
        refine ⟨List.nodup_cons.mpr ⟨fun h => (hm1 x h).2 List.mem_cons_self, hnd⟩,
          fun y hy => ?_, fun y hy => ?_⟩
        · rcases List.mem_cons.mp hy with rfl | hrest
          · exact ⟨List.mem_cons_self, hmem⟩
          · exact ⟨List.mem_cons_of_mem _ (hm1 y hrest).1, fun hs => (hm1 y hrest).2 (List.mem_cons_of_mem _ hs)⟩
        · rcases List.mem_cons.mp hy with rfl | hxs
          · exact Or.inr List.mem_cons_self
          · rcases hm2 y hxs with hs | hd
            · rcases List.mem_cons.mp hs with rfl | hs'
              · exact Or.inr List.mem_cons_self
              · exact Or.inl hs'
            · exact Or.inr (List.mem_cons_of_mem _ hd)

private theorem dedupNats_nodup (xs : List Nat) : (dedupNats xs).Nodup :=
  (dedupNatsAux_spec [] xs List.nodup_nil).1

private theorem mem_dedupNats_iff (xs : List Nat) (y : Nat) : y ∈ dedupNats xs ↔ y ∈ xs := by
  have h := dedupNatsAux_spec [] xs List.nodup_nil
  constructor
  · intro hy; exact (h.2.1 y hy).1
  · intro hy
    rcases h.2.2 y hy with hm | hm
    · cases hm
    · exact hm

/-- Singleton injective matching bipartite graph `u ↦ {u}` when `N ≤ n`. -/
def matchingBipartiteGraph {N n : Nat} (hN : N ≤ n) : BipartiteGraph N n :=
  fun u => {Fin.castLE hN u}

/-- Every left vertex in `matchingBipartiteGraph hN` has degree `1`. -/
theorem matchingBipartiteGraph_deg_le {N n : Nat} (hN : N ≤ n) (u : Fin N) :
    ((matchingBipartiteGraph hN) u).card ≤ 1 := by
  simp [matchingBipartiteGraph]

private theorem nodup_eq_singleton_of_mem_iff {α : Type} {l : List α} {a : α}
    (hnd : l.Nodup) (hmem : ∀ x, x ∈ l ↔ x = a) : l = [a] := by
  cases l with
  | nil => exact False.elim (by have := (hmem a).mpr rfl; cases this)
  | cons x xs =>
      have hx : x = a := (hmem x).mp List.mem_cons_self; subst hx
      cases xs with
      | nil => rfl
      | cons y _ =>
          have hy : y = x := (hmem y).mp (List.mem_cons_of_mem _ List.mem_cons_self); subst hy
          exact False.elim ((List.nodup_cons.mp hnd).1 List.mem_cons_self)

private theorem xorifyClause_matching_clauseSet {N n : Nat} (hN : N ≤ n) (C : Clause N)
    {c : Clause n} (hc : c ∈ xorifyClause (matchingBipartiteGraph hN) C) :
    clauseSet c = (clauseSet C).image (fun l : Lit N => ⟨Fin.castLE hN l.var, l.sign⟩) := by
  have hnbr : ∀ u : Fin N, nbrList (matchingBipartiteGraph hN) u = [Fin.castLE hN u] := fun u =>
    nodup_eq_singleton_of_mem_iff (nodup_nbrList _ u) fun v => by simp [mem_nbrList, matchingBipartiteGraph]
  have hlit : ∀ l : Lit N, xorifyLit (matchingBipartiteGraph hN) l = [[⟨Fin.castLE hN l.var, l.sign⟩]] :=
    fun l => by dsimp only [xorifyLit]; rw [hnbr l.var]; cases l.sign <;> rfl
  induction C generalizing c with
  | nil => simp only [xorifyClause, List.mem_singleton] at hc; subst hc; simp [clauseSet]
  | cons l ls ih =>
      simp only [xorifyClause, hlit, combineCNFs, List.mem_filter, List.mem_flatMap, List.mem_map,
        List.mem_singleton] at hc
      rcases hc with ⟨⟨c₁, rfl, c₂, hc₂, rfl⟩, _⟩; have ih2 := ih hc₂
      ext x
      simp only [clauseSet, List.mem_toFinset, mem_dedupLits, List.mem_append, List.mem_singleton,
        Finset.mem_image]
      constructor
      · rintro (rfl | hx2)
        · exact ⟨l, List.mem_cons_self, rfl⟩
        · have hx2' : x ∈ clauseSet c₂ := List.mem_toFinset.mpr hx2
          rw [ih2, Finset.mem_image] at hx2'; rcases hx2' with ⟨l', hl', rfl⟩
          exact ⟨l', List.mem_cons_of_mem _ (List.mem_toFinset.mp hl'), rfl⟩
      · rintro ⟨l', hmem, rfl⟩; rcases List.mem_cons.mp hmem with rfl | hl'
        · exact Or.inl rfl
        · right
          have hx2' : (⟨Fin.castLE hN l'.var, l'.sign⟩ : Lit n) ∈
              (clauseSet ls).image (fun l : Lit N => (⟨Fin.castLE hN l.var, l.sign⟩ : Lit n)) :=
            Finset.mem_image.mpr ⟨l', List.mem_toFinset.mpr hl', rfl⟩
          rw [← ih2] at hx2'; exact List.mem_toFinset.mp hx2'

private def hasOutsideFalse (N : Nat) {n : Nat} (c : Clause n) : Bool :=
  c.any fun l => decide (N ≤ l.var.val && l.sign = false)

private def unmapLitOpt (N : Nat) {n : Nat} (l : Lit n) : Option (Lit N) :=
  if h : l.var.val < N then some ⟨⟨l.var.val, h⟩, l.sign⟩ else none

private def unmapClause (N : Nat) {n : Nat} (c : Clause n) : Clause N :=
  c.filterMap (unmapLitOpt N)

private theorem mem_unmapClause_iff {N n : Nat} {c : Clause n} {l : Lit N} :
    l ∈ unmapClause N c ↔ ∃ h : l.var.val < n, (⟨⟨l.var.val, h⟩, l.sign⟩ : Lit n) ∈ c := by
  simp only [unmapClause, List.mem_filterMap, unmapLitOpt]
  constructor
  · rintro ⟨⟨⟨v, hvn⟩, s⟩, hmem, heq⟩
    split_ifs at heq with hvN
    injection heq with heq1
    have hv : v = l.var.val := congrArg (fun x : Lit N => x.var.val) heq1
    have hs : s = l.sign := congrArg Lit.sign heq1; subst hv hs; exact ⟨hvn, hmem⟩
  · rintro ⟨h, hmem⟩
    refine ⟨(⟨⟨l.var.val, h⟩, l.sign⟩ : Lit n), hmem, ?_⟩
    simp [l.var.isLt]

private theorem mem_unmapClause_iff_of_le {N n : Nat} (hN : N ≤ n) {c : Clause n} {l : Lit N} :
    l ∈ unmapClause N c ↔ (⟨Fin.castLE hN l.var, l.sign⟩ : Lit n) ∈ c := by
  rw [mem_unmapClause_iff]
  constructor
  · rintro ⟨h, hm⟩; exact hm
  · intro hm; exact ⟨Nat.lt_of_lt_of_le l.var.isLt hN, hm⟩

private theorem hasOutsideFalse_eq_true_iff (N : Nat) {n : Nat} (c : Clause n) :
    hasOutsideFalse N c = true ↔ ∃ l ∈ c, N ≤ l.var.val ∧ l.sign = false := by
  simp [hasOutsideFalse, List.any_eq_true]

private theorem hasOutsideFalse_congr (N : Nat) {n : Nat} {c₁ c₂ : Clause n} (h : clauseSet c₁ = clauseSet c₂) :
    hasOutsideFalse N c₁ = hasOutsideFalse N c₂ := by
  have hmem : ∀ l, l ∈ c₁ ↔ l ∈ c₂ := fun l => by
    have := Finset.ext_iff.mp h l
    simpa [clauseSet, List.mem_toFinset] using this
  cases h1 : hasOutsideFalse N c₁ <;> cases h2 : hasOutsideFalse N c₂
  · rfl
  · obtain ⟨l, hl, hlP⟩ := (hasOutsideFalse_eq_true_iff N c₂).mp h2
    have h1t : hasOutsideFalse N c₁ = true :=
      (hasOutsideFalse_eq_true_iff N c₁).mpr ⟨l, (hmem l).mpr hl, hlP⟩
    rw [h1] at h1t; cases h1t
  · obtain ⟨l, hl, hlP⟩ := (hasOutsideFalse_eq_true_iff N c₁).mp h1
    have h2t : hasOutsideFalse N c₂ = true :=
      (hasOutsideFalse_eq_true_iff N c₂).mpr ⟨l, (hmem l).mp hl, hlP⟩
    rw [h2] at h2t; cases h2t
  · rfl

private theorem unmapClause_congr (N : Nat) {n : Nat} {c₁ c₂ : Clause n} (h : clauseSet c₁ = clauseSet c₂) :
    clauseSet (unmapClause N c₁) = clauseSet (unmapClause N c₂) := by
  ext l
  simp only [clauseSet, List.mem_toFinset, mem_unmapClause_iff]
  have hmem : ∀ lt, lt ∈ c₁ ↔ lt ∈ c₂ := fun lt => by
    have := Finset.ext_iff.mp h lt
    simpa [clauseSet, List.mem_toFinset] using this
  constructor
  · rintro ⟨hv, hm⟩; exact ⟨hv, (hmem _).mp hm⟩
  · rintro ⟨hv, hm⟩; exact ⟨hv, (hmem _).mpr hm⟩

private def findNatIdx (j : Nat) : List Nat → Nat → Option Nat
  | [], _ => none
  | x :: xs, k => if x == j then some k else findNatIdx j xs (k + 1)

private theorem findNatIdx_spec (j : Nat) (xs : List Nat) (k : Nat) (hj : j ∈ xs) :
    ∃ r, findNatIdx j xs k = some r ∧ k ≤ r ∧ r - k < xs.length ∧ xs.getD (r - k) 0 = j := by
  induction xs generalizing k with
  | nil => cases hj
  | cons x xs ih =>
      dsimp only [findNatIdx]
      by_cases hxj : x = j
      · subst hxj
        refine ⟨k, ?_, le_refl k, by simp, by simp⟩
        simp
      · have hjxs : j ∈ xs := by
          rcases List.mem_cons.mp hj with rfl | h
          · exact False.elim (hxj rfl)
          · exact h
        obtain ⟨r, hfind, hkr, hrlen, hrget⟩ := ih (k + 1) hjxs; have hbeq : (x == j) = false := beq_false_of_ne hxj
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        have hsub : r - k = (r - (k + 1)) + 1 := by omega
        refine ⟨r, hfind, by omega, by simp; omega, ?_⟩
        rw [hsub]
        simpa using hrget

private structure ClauseSimInv {n m : Nat} (drop : Clause n → Bool)
    (proj : Clause n → Clause m) (P : Clause m → Prop)
    (cfgG : List (Clause n)) (cfgF : List (Clause m)) (idxMap : List Nat) : Prop where
  lenEq : idxMap.length = cfgG.length
  allF : ∀ d ∈ cfgF, P d
  mapSpec : ∀ i (_ : i < cfgG.length),
    drop (cfgG.getD i []) = false →
    idxMap.getD i 0 < cfgF.length ∧
    clauseSet (cfgF.getD (idxMap.getD i 0) []) ⊆ clauseSet (proj (cfgG.getD i []))
  repExists : ∃ rep : Finset (Lit n) → Finset (Lit m),
    (∀ i (_ : i < cfgG.length),
      drop (cfgG.getD i []) = false →
      rep (clauseSet (cfgG.getD i [])) = clauseSet (cfgF.getD (idxMap.getD i 0) [])) ∧
    ∀ s ∈ (cfgF.map clauseSet).toFinset,
      ∃ i < cfgG.length,
        drop (cfgG.getD i []) = false ∧
        clauseSet (cfgF.getD (idxMap.getD i 0) []) = s

private theorem clauseSimInv_clauseSpace_le {n m : Nat} {drop : Clause n → Bool}
    {proj : Clause n → Clause m} {P : Clause m → Prop} {cfgG : List (Clause n)}
    {cfgF : List (Clause m)} {idxMap : List Nat}
    (hinv : ClauseSimInv drop proj P cfgG cfgF idxMap) :
    cfgResClauseSpace cfgF ≤ cfgResClauseSpace cfgG := by
  obtain ⟨rep, hrep_map, hrep_surj⟩ := hinv.repExists
  have hsub : (cfgF.map clauseSet).toFinset ⊆ (cfgG.map clauseSet).toFinset.image rep := by
    intro s hs; obtain ⟨i, hi, hind, rfl⟩ := hrep_surj s hs
    refine Finset.mem_image.mpr ⟨clauseSet (cfgG.getD i []), ?_, hrep_map i hi hind⟩
    rw [List.mem_toFinset, List.mem_map, bbGetD_eq_getElem cfgG hi []]; exact ⟨cfgG[i], List.getElem_mem hi, rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

private theorem clauseSimInv_snoc_drop {n m : Nat} {drop : Clause n → Bool}
    {proj : Clause n → Clause m} {P : Clause m → Prop} {cfgG : List (Clause n)}
    {cfgF : List (Clause m)} {idxMap : List Nat}
    (hinv : ClauseSimInv drop proj P cfgG cfgF idxMap)
    {c : Clause n} (hdrop : drop c = true) :
    ClauseSimInv drop proj P (cfgG ++ [c]) cfgF (idxMap ++ [0]) := by
  refine ⟨by simp [hinv.lenEq], hinv.allF, fun i hi hnd => ?_, ?_⟩
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa using hi)) with hilt | rfl
    · rw [bbGetD_append_left cfgG [c] hilt] at hnd ⊢
      rw [bbGetD_append_left idxMap [0] (hinv.lenEq ▸ hilt)]; exact hinv.mapSpec i hilt hnd
    · rw [bbGetD_append_self cfgG c [] []] at hnd; rw [hnd] at hdrop; cases hdrop
  · obtain ⟨rep, hrep_map, hrep_surj⟩ := hinv.repExists
    refine ⟨rep, fun i hi hnd => ?_, fun s hs => ?_⟩
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa using hi)) with hilt | rfl
      · rw [bbGetD_append_left cfgG [c] hilt] at hnd ⊢
        rw [bbGetD_append_left idxMap [0] (hinv.lenEq ▸ hilt)]; exact hrep_map i hilt hnd
      · rw [bbGetD_append_self cfgG c [] []] at hnd; rw [hnd] at hdrop; cases hdrop
    · obtain ⟨i, hi, hind, heq⟩ := hrep_surj s hs
      exact ⟨i, Nat.lt_trans hi (by simp), by rwa [bbGetD_append_left cfgG [c] hi],
        by rwa [bbGetD_append_left idxMap [0] (hinv.lenEq ▸ hi)]⟩

private theorem clauseSimInv_snoc_dup {n m : Nat} {drop : Clause n → Bool}
    {proj : Clause n → Clause m} {P : Clause m → Prop} {cfgG : List (Clause n)}
    {cfgF : List (Clause m)} {idxMap : List Nat}
    (hdrop_congr : ∀ {c₁ c₂ : Clause n}, clauseSet c₁ = clauseSet c₂ → drop c₁ = drop c₂)
    (hproj_congr : ∀ {c₁ c₂ : Clause n},
      clauseSet c₁ = clauseSet c₂ → clauseSet (proj c₁) = clauseSet (proj c₂))
    (hinv : ClauseSimInv drop proj P cfgG cfgF idxMap)
    {c : Clause n} {j : Nat} (hj : j < cfgG.length)
    (heqSet : clauseSet (cfgG.getD j []) = clauseSet c) (hnd : drop c = false) :
    ClauseSimInv drop proj P (cfgG ++ [c]) cfgF (idxMap ++ [idxMap.getD j 0]) := by
  have hjnd : drop (cfgG.getD j []) = false := (hdrop_congr heqSet).trans hnd; have hjSpec := hinv.mapSpec j hj hjnd
  have hidx_self : (idxMap ++ [idxMap.getD j 0]).getD cfgG.length 0 = idxMap.getD j 0 := by
    conv_lhs => arg 2; rw [← hinv.lenEq]
    exact bbGetD_append_self _ _ _ _
  refine ⟨by simp [hinv.lenEq], hinv.allF, fun i hi hind => ?_, ?_⟩
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa using hi)) with hilt | rfl
    · rw [bbGetD_append_left cfgG [c] hilt] at hind ⊢
      rw [bbGetD_append_left idxMap [idxMap.getD j 0] (hinv.lenEq ▸ hilt)]; exact hinv.mapSpec i hilt hind
    · rw [hidx_self, bbGetD_append_self cfgG c [] []]
      rwa [hproj_congr heqSet] at hjSpec
  · obtain ⟨rep, hrep_map, hrep_surj⟩ := hinv.repExists
    refine ⟨rep, fun i hi hind => ?_, fun s hs => ?_⟩
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa using hi)) with hilt | rfl
      · rw [bbGetD_append_left cfgG [c] hilt] at hind ⊢
        rw [bbGetD_append_left idxMap [idxMap.getD j 0] (hinv.lenEq ▸ hilt)]; exact hrep_map i hilt hind
      · rw [hidx_self, bbGetD_append_self cfgG c [] [], ← heqSet]; exact hrep_map j hj hjnd
    · obtain ⟨i, hi, hind, heq⟩ := hrep_surj s hs
      exact ⟨i, Nat.lt_trans hi (by simp), by rwa [bbGetD_append_left cfgG [c] hi],
        by rwa [bbGetD_append_left idxMap [idxMap.getD j 0] (hinv.lenEq ▸ hi)]⟩

private theorem clauseSimInv_snoc_reuse {n m : Nat} {drop : Clause n → Bool}
    {proj : Clause n → Clause m} {P : Clause m → Prop} {cfgG : List (Clause n)}
    {cfgF : List (Clause m)} {idxMap : List Nat}
    (hinv : ClauseSimInv drop proj P cfgG cfgF idxMap)
    {c : Clause n} {j : Nat} (hj : j < cfgG.length)
    (hcnot : ∀ c₀ ∈ cfgG, clauseSet c₀ ≠ clauseSet c)
    (hsub : clauseSet (cfgF.getD (idxMap.getD j 0) []) ⊆ clauseSet (proj c))
    (hjnd : drop (cfgG.getD j []) = false) :
    ClauseSimInv drop proj P (cfgG ++ [c]) cfgF (idxMap ++ [idxMap.getD j 0]) := by
  classical
  have hidx_self : (idxMap ++ [idxMap.getD j 0]).getD cfgG.length 0 = idxMap.getD j 0 := by
    conv_lhs => arg 2; rw [← hinv.lenEq]
    exact bbGetD_append_self _ _ _ _
  refine ⟨by simp [hinv.lenEq], hinv.allF, fun i hi hind => ?_, ?_⟩
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa using hi)) with hilt | rfl
    · rw [bbGetD_append_left cfgG [c] hilt] at hind ⊢
      rw [bbGetD_append_left idxMap [idxMap.getD j 0] (hinv.lenEq ▸ hilt)]; exact hinv.mapSpec i hilt hind
    · rw [hidx_self, bbGetD_append_self cfgG c [] []]; exact ⟨(hinv.mapSpec j hj hjnd).1, hsub⟩
  · obtain ⟨rep, hrep_map, hrep_surj⟩ := hinv.repExists
    refine ⟨fun x => if x = clauseSet c then clauseSet (cfgF.getD (idxMap.getD j 0) []) else rep x,
      fun i hi hind => ?_, fun s hs => ?_⟩
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa using hi)) with hilt | rfl
      · rw [bbGetD_append_left cfgG [c] hilt] at hind ⊢
        rw [bbGetD_append_left idxMap [idxMap.getD j 0] (hinv.lenEq ▸ hilt)]
        have hmem : cfgG.getD i [] ∈ cfgG :=
          (bbGetD_eq_getElem cfgG hilt []) ▸ List.getElem_mem hilt
        simp only [hcnot _ hmem, ↓reduceIte]; exact hrep_map i hilt hind
      · rw [hidx_self, bbGetD_append_self cfgG c [] []]; simp only [↓reduceIte]
    · obtain ⟨i, hi, hind, heq⟩ := hrep_surj s hs
      exact ⟨i, Nat.lt_trans hi (by simp), by rwa [bbGetD_append_left cfgG [c] hi],
        by rwa [bbGetD_append_left idxMap [idxMap.getD j 0] (hinv.lenEq ▸ hi)]⟩

private theorem clauseSimInv_snoc_fresh {n m : Nat} {drop : Clause n → Bool}
    {proj : Clause n → Clause m} {P : Clause m → Prop} {cfgG : List (Clause n)}
    {cfgF : List (Clause m)} {idxMap : List Nat}
    (hinv : ClauseSimInv drop proj P cfgG cfgF idxMap)
    {c : Clause n} {d : Clause m} (hcnot : ∀ c₀ ∈ cfgG, clauseSet c₀ ≠ clauseSet c)
    (hc_nd : drop c = false) (hPd : P d) (hsub : clauseSet d ⊆ clauseSet (proj c)) :
    ClauseSimInv drop proj P (cfgG ++ [c]) (cfgF ++ [d]) (idxMap ++ [cfgF.length]) := by
  classical
  have hallF' : ∀ x ∈ cfgF ++ [d], P x := fun x hx => by
    rcases List.mem_append.mp hx with h1 | h2
    · exact hinv.allF x h1
    · rw [List.mem_singleton] at h2; subst h2; exact hPd
  have hidx_self : (idxMap ++ [cfgF.length]).getD cfgG.length 0 = cfgF.length := by
    conv_lhs => arg 2; rw [← hinv.lenEq]
    exact bbGetD_append_self _ _ _ _
  refine ⟨by simp [hinv.lenEq], hallF', fun i hi hind => ?_, ?_⟩
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa using hi)) with hilt | rfl
    · rw [bbGetD_append_left cfgG [c] hilt] at hind ⊢
      rw [bbGetD_append_left idxMap [cfgF.length] (hinv.lenEq ▸ hilt)]; have hsp := hinv.mapSpec i hilt hind
      rw [bbGetD_append_left cfgF [d] hsp.1]; exact ⟨Nat.lt_trans hsp.1 (by simp), hsp.2⟩
    · rw [hidx_self, bbGetD_append_self cfgG c [] [], bbGetD_append_self cfgF d [] []]
      exact ⟨by simp, hsub⟩
  · obtain ⟨rep, hrep_map, hrep_surj⟩ := hinv.repExists
    refine ⟨fun x => if x = clauseSet c then clauseSet d else rep x, fun i hi hind => ?_,
      fun s hs => ?_⟩
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa using hi)) with hilt | rfl
      · rw [bbGetD_append_left cfgG [c] hilt] at hind ⊢
        rw [bbGetD_append_left idxMap [cfgF.length] (hinv.lenEq ▸ hilt)]
        have hmem : cfgG.getD i [] ∈ cfgG :=
          (bbGetD_eq_getElem cfgG hilt []) ▸ List.getElem_mem hilt
        have hsp := hinv.mapSpec i hilt hind
        rw [bbGetD_append_left cfgF [d] hsp.1]; simp only [hcnot _ hmem, ↓reduceIte]; exact hrep_map i hilt hind
      · rw [hidx_self, bbGetD_append_self cfgG c [] [], bbGetD_append_self cfgF d [] []]; simp only [↓reduceIte]
    · simp only [List.map_append, List.map_singleton, List.toFinset_append, List.toFinset_cons,
        List.toFinset_nil, insert_empty_eq, Finset.mem_union, Finset.mem_singleton] at hs
      rcases hs with hsOld | hsNew
      · obtain ⟨i, hi, hind, heq⟩ := hrep_surj s hsOld; have hsp := hinv.mapSpec i hi hind
        exact ⟨i, Nat.lt_trans hi (by simp), by rwa [bbGetD_append_left cfgG [c] hi], by
          rw [bbGetD_append_left idxMap [cfgF.length] (hinv.lenEq ▸ hi),
            bbGetD_append_left cfgF [d] hsp.1]; exact heq⟩
      · subst hsNew
        exact ⟨cfgG.length, by simp, by rwa [bbGetD_append_self cfgG c [] []],
          by rw [hidx_self, bbGetD_append_self cfgF d [] []]⟩

private theorem getElem?_some_lt_getD {α : Type} (xs : List α) {i : Nat} {x : α} (d : α)
    (h : xs[i]? = some x) : i < xs.length ∧ xs.getD i d = x := by
  have hi : i < xs.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h; cases h
  exact ⟨hi, by rw [bbGetD_eq_getElem xs hi d]; exact Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans h)⟩

private theorem toList_toFinset {α : Type} [DecidableEq α] (s : Finset α) : s.toList.toFinset = s := by
  ext x; simp

private theorem clauseSimInv_erase_next {n m : Nat} {drop : Clause n → Bool}
    {proj : Clause n → Clause m} {P : Clause m → Prop} {cfgG : List (Clause n)}
    {cfgF : List (Clause m)} {idxMap : List Nat}
    (hinv : ClauseSimInv drop proj P cfgG cfgF idxMap)
    {keep : List Nat} (hkeep : ∀ i ∈ keep, i < cfgG.length) :
    let active := keep.filter fun i => !drop (cfgG.getD i [])
    let keepF := dedupNats (active.map fun i => idxMap.getD i 0)
    let cfgG' := keep.map fun i => cfgG.getD i []
    let cfgF' := keepF.map fun j => cfgF.getD j []
    let idxMap' := keep.map fun i =>
      if drop (cfgG.getD i []) then 0 else (findNatIdx (idxMap.getD i 0) keepF 0).getD 0
    keepF.Nodup ∧ (∀ j ∈ keepF, j < cfgF.length) ∧ ClauseSimInv drop proj P cfgG' cfgF' idxMap' := by
  intro active keepF cfgG' cfgF' idxMap'
  have hkeepF_lt : ∀ j ∈ keepF, j < cfgF.length := by
    intro j hj; rw [mem_dedupNats_iff] at hj; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
    rcases List.mem_filter.mp hi with ⟨hik, hind⟩
    exact (hinv.mapSpec i (hkeep i hik) (by simpa using hind)).1
  have hkept_at : ∀ q : Nat, ∀ hq : q < keep.length,
      drop (cfgG.getD (keep[q]'hq) []) = false →
      cfgG'.getD q [] = cfgG.getD (keep[q]'hq) [] ∧
      idxMap'.getD q 0 < cfgF'.length ∧
      cfgF'.getD (idxMap'.getD q 0) [] = cfgF.getD (idxMap.getD (keep[q]'hq) 0) [] := by
    intro q hq hnd; let i := keep[q]'hq
    have hia : i ∈ active := List.mem_filter.mpr
      ⟨List.getElem_mem hq, by dsimp only [i]; rw [hnd]; rfl⟩
    have hj_mem : idxMap.getD i 0 ∈ keepF :=
      (mem_dedupNats_iff _ _).mpr (List.mem_map.mpr ⟨i, hia, rfl⟩)
    obtain ⟨r, hfind, _, hrlen, hrget⟩ := findNatIdx_spec (idxMap.getD i 0) keepF 0 hj_mem
    simp only [Nat.sub_zero] at hrlen hrget
    have hq_G : q < cfgG'.length := by simp [cfgG', hq]
    have hcfgG'_q : cfgG'.getD q [] = cfgG.getD i [] := by rw [bbGetD_eq_getElem cfgG' hq_G []]; simp [cfgG', i]
    have hidx_q : idxMap'.getD q 0 = r := by
      rw [bbGetD_eq_getElem idxMap' (by simp [idxMap', hq]) 0]
      simp only [idxMap', List.getElem_map]
      change (if drop (cfgG.getD i []) = true then 0 else (findNatIdx (idxMap.getD i 0) keepF 0).getD 0) = r
      simp only [show drop (cfgG.getD i []) = false from hnd, Bool.false_eq_true, ↓reduceIte, hfind,
        Option.getD_some]
    have hq_F : r < cfgF'.length := by simp [cfgF', hrlen]
    have hcfgF'_r : cfgF'.getD r [] = cfgF.getD (idxMap.getD i 0) [] := by
      rw [bbGetD_eq_getElem cfgF' hq_F []]; simp only [cfgF', List.getElem_map]
      rw [← bbGetD_eq_getElem keepF hrlen 0, hrget]
    exact ⟨hcfgG'_q, hidx_q ▸ hq_F, hidx_q ▸ hcfgF'_r⟩
  have hallF' : ∀ d ∈ cfgF', P d := by
    intro d hd
    rcases List.mem_map.mp hd with ⟨j, hj, rfl⟩
    have hjlt := hkeepF_lt j hj; rw [bbGetD_eq_getElem cfgF hjlt []]; exact hinv.allF _ (List.getElem_mem hjlt)
  refine ⟨dedupNats_nodup _, hkeepF_lt, by simp [idxMap', cfgG'], hallF', fun q hq hnd => ?_, ?_⟩
  · have hq_keep : q < keep.length := by simpa [cfgG'] using hq
    have hGq : cfgG'.getD q [] = cfgG.getD (keep[q]'hq_keep) [] := by rw [bbGetD_eq_getElem cfgG' hq []]; simp [cfgG']
    rw [hGq] at hnd; obtain ⟨_, hidx_lt, hFq⟩ := hkept_at q hq_keep hnd; rw [hGq, hFq]
    exact ⟨hidx_lt, (hinv.mapSpec _ (hkeep _ (List.getElem_mem hq_keep)) hnd).2⟩
  · obtain ⟨rep, hrep_map, _⟩ := hinv.repExists
    refine ⟨rep, fun q hq hnd => ?_, fun s hs => ?_⟩
    · have hq_keep : q < keep.length := by simpa [cfgG'] using hq
      have hGq : cfgG'.getD q [] = cfgG.getD (keep[q]'hq_keep) [] := by rw [bbGetD_eq_getElem cfgG' hq []]; simp [cfgG']
      rw [hGq] at hnd; obtain ⟨_, _, hFq⟩ := hkept_at q hq_keep hnd; rw [hGq, hFq]
      exact hrep_map _ (hkeep _ (List.getElem_mem hq_keep)) hnd
    · rw [List.mem_toFinset, List.mem_map] at hs
      obtain ⟨d, hd, rfl⟩ := hs; obtain ⟨j, hj_mem, rfl⟩ := List.mem_map.mp hd; rw [mem_dedupNats_iff] at hj_mem
      obtain ⟨i, hi_act, rfl⟩ := List.mem_map.mp hj_mem
      rcases List.mem_filter.mp hi_act with ⟨hi_keep, hnd_i⟩
      simp only [Bool.not_eq_true'] at hnd_i; obtain ⟨q, hq_keep, hq_eq⟩ := List.mem_iff_getElem.mp hi_keep
      have hnd_kq : drop (cfgG.getD (keep[q]'hq_keep) []) = false := hq_eq.symm ▸ hnd_i
      obtain ⟨hGq, _, hFq⟩ := hkept_at q hq_keep hnd_kq
      exact ⟨q, by simp [cfgG', hq_keep], by rwa [hGq], by rw [hFq, hq_eq]⟩

private theorem mem_le_foldl_max_nat {α : Type} (f : α → Nat) {xs : List α} {x : α}
    (hx : x ∈ xs) (init : Nat) : f x ≤ xs.foldl (fun acc y => max acc (f y)) init := by
  induction xs generalizing init with
  | nil => cases hx
  | cons y ys ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · have hmono : ∀ (l : List α) (a b : Nat), a ≤ b →
            a ≤ l.foldl (fun acc z => max acc (f z)) b := fun l => by
          induction l with
          | nil => exact fun _ _ h => h
          | cons w ws ihw => exact fun a b h => ihw a (max b (f w)) (le_trans h (le_max_left _ _))
        exact hmono ys (f x) (max init (f x)) (le_max_right _ _)
      · exact ih hmem (max init (f y))

private theorem resConfigTraceClauseSpace_head_le {n : Nat} (cfg : List (Clause n))
    (s : ResConfigStep n) (ss : List (ResConfigStep n)) :
    cfgResClauseSpace cfg ≤ resConfigTraceClauseSpace cfg (s :: ss) :=
  mem_le_foldl_max_nat cfgResClauseSpace List.mem_cons_self 0

private theorem resConfigTraceClauseSpace_tail_le {n : Nat} (cfg : List (Clause n))
    (s : ResConfigStep n) (ss : List (ResConfigStep n)) :
    resConfigTraceClauseSpace (s.next cfg) ss ≤ resConfigTraceClauseSpace cfg (s :: ss) :=
  resConfigTraceClauseSpace_le _ _ _ fun _ hm =>
    mem_le_foldl_max_nat cfgResClauseSpace (List.mem_cons_of_mem _ hm) 0

private theorem hasOutsideFalse_exactResolvent_left {N n : Nat} {cL cR : Clause n} {v : Fin n}
    (hdrop : hasOutsideFalse N (exactResolvent cL cR v) = false) :
    hasOutsideFalse N cL = false := by
  rw [← Bool.not_eq_true, hasOutsideFalse_eq_true_iff]; rintro ⟨⟨w, s⟩, hmem, hwN, hs⟩; subst hs
  have hin : (⟨w, false⟩ : Lit n) ∈ exactResolvent cL cR v :=
    (mem_exactResolvent cL cR v _).mpr (Or.inl ⟨hmem, fun h => by cases h⟩)
  have hdt := (hasOutsideFalse_eq_true_iff N (exactResolvent cL cR v)).mpr ⟨⟨w, false⟩, hin, hwN, rfl⟩
  rw [hdrop] at hdt; cases hdt

private theorem castLE_lit_eq {N n : Nat} (hN : N ≤ n) {v : Fin n} (hvN : v.val < N)
    {l : Lit N} {s : Bool} (heq : (⟨Fin.castLE hN l.var, l.sign⟩ : Lit n) = ⟨v, s⟩) :
    l = ⟨⟨v.val, hvN⟩, s⟩ := by
  rcases l with ⟨lv, ls⟩
  have hlv : lv = ⟨v.val, hvN⟩ := Fin.ext (congrArg (fun x : Lit n => x.var.val) heq)
  have hls : ls = s := congrArg Lit.sign heq; subst hlv hls; rfl

/-- **Matching Space Preservation (`Case 2` of `Lemma 4.1`):** When `N ≤ n`, the singleton
matching graph `matchingBipartiteGraph hN` embeds `F` into `xorifyCNF F G` with left degrees `≤ 1`
and transfers any `ResConfigProof (xorifyCNF F G)` into a `ResConfigProof F` without increasing
`clauseSpace`. -/
theorem xorifyCNF_of_matching_space {N n : Nat} (hN : N ≤ n) (F : CNF N)
    (π : ResConfigProof (xorifyCNF F (matchingBipartiteGraph hN))) :
    ∃ π' : ResConfigProof F, π'.clauseSpace ≤ π.clauseSpace := by
  let G := matchingBipartiteGraph hN
  suffices hgen : ∀ (ss : List (ResConfigStep n)) (cfgG : List (Clause n)) (cfgF : List (Clause N))
      (idxMap : List Nat),
      ClauseSimInv (hasOutsideFalse N) (unmapClause N) (fun _ => True) cfgG cfgF idxMap →
      resConfigValid (xorifyCNF F G) cfgG ss = true →
      ∃ ssF : List (ResSpaceStep N), resSpaceValid F cfgF ssF = true ∧
        resTraceClauseSpace cfgF ssF ≤ resConfigTraceClauseSpace cfgG ss ∧
        ([] ∈ resConfigRun cfgG ss → [] ∈ resSpaceRun cfgF ssF) by
    obtain ⟨ssF, hvF, hspF, hnilF⟩ := hgen π.steps [] [] []
      ⟨rfl, (fun _ h => by cases h), fun _ h => False.elim (Nat.not_lt_zero _ h),
        ⟨fun _ => ∅, fun _ h => False.elim (Nat.not_lt_zero _ h), (fun _ h => by simp at h)⟩⟩ π.valid
    let sim := resSpace_to_resConfig_bundle ⟨ssF, hvF, hnilF π.derives_nil⟩; exact ⟨sim.1, le_trans sim.2.2.1 hspF⟩
  intro ss; induction ss with
  | nil =>
      intro cfgG cfgF idxMap hinv _
      refine ⟨[], rfl, (by simpa [resTraceClauseSpace, resConfigTraceClauseSpace, resSpaceTrace,
        resConfigTrace] using clauseSimInv_clauseSpace_le hinv), fun hnil => ?_⟩
      obtain ⟨i, hi, rfl_nil⟩ := List.mem_iff_getElem.mp (by simpa [resConfigRun] using hnil)
      have hsp := hinv.mapSpec i hi (by rw [bbGetD_eq_getElem cfgG hi [], rfl_nil]; rfl)
      have hsub := hsp.2; rw [bbGetD_eq_getElem cfgG hi [], rfl_nil] at hsub
      have hdnil : cfgF.getD (idxMap.getD i 0) [] = [] := by
        by_contra hne; rcases List.exists_mem_of_ne_nil _ hne with ⟨l, hl⟩
        have := hsub (List.mem_toFinset.mpr hl); simp [unmapClause, clauseSet] at this
      dsimp only [resSpaceRun]; rw [← hdnil, bbGetD_eq_getElem cfgF hsp.1 []]; exact List.getElem_mem hsp.1
  | cons s ss ih =>
      intro cfgG cfgF idxMap hinv hv; simp only [resConfigValid, Bool.and_eq_true] at hv
      have hhead_le := (clauseSimInv_clauseSpace_le hinv).trans (resConfigTraceClauseSpace_head_le cfgG s ss)
      have htail_le := resConfigTraceClauseSpace_tail_le cfgG s ss
      cases s with
      | erase keep =>
          have hkeep_val : keep.Nodup ∧ ∀ i ∈ keep, i < cfgG.length := by
            simp only [ResConfigStep.isValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv; exact hv.1
          obtain ⟨hndF, hltF, hinv'⟩ := clauseSimInv_erase_next hinv hkeep_val.2
          let stF : ResSpaceStep N := .erase (dedupNats ((keep.filter fun i =>
            !hasOutsideFalse N (cfgG.getD i [])).map fun i => idxMap.getD i 0))
          have hstF : stF.isValid F cfgF = true := by
            simp only [stF, ResSpaceStep.isValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
            exact ⟨hndF, hltF⟩
          obtain ⟨ssF, hvF, hspF, hnilF⟩ := ih ((ResConfigStep.erase keep).next cfgG) (stF.next cfgF) _ hinv' hv.2
          refine ⟨stF :: ssF, by simpa [resSpaceValid, hstF] using hvF, resTraceClauseSpace_le _ _ _ (fun m hm => ?_),
            by simpa [resConfigRun, resSpaceRun] using hnilF⟩
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact hhead_le
          · exact (mem_le_foldl_max_nat cfgResClauseSpace hm' 0).trans (hspF.trans htail_le)
      | download c =>
          obtain ⟨C, hCF, hcC⟩ := List.mem_flatMap.mp (of_decide_eq_true hv.1)
          have hcSet := xorifyClause_matching_clauseSet hN C hcC
          have hc_nd : hasOutsideFalse N c = false := by
            rw [← Bool.not_eq_true, hasOutsideFalse_eq_true_iff]; rintro ⟨l, hl, hlN, _⟩
            have hl' : l ∈ clauseSet c := List.mem_toFinset.mpr hl
            rw [hcSet, Finset.mem_image] at hl'; obtain ⟨l₀, _, rfl⟩ := hl'
            exact absurd hlN (Nat.not_le.mpr l₀.var.isLt)
          have hC_sub : clauseSet C ⊆ clauseSet (unmapClause N c) := fun l hl => by
            rw [clauseSet, List.mem_toFinset, mem_unmapClause_iff_of_le hN]
            have hm : (⟨Fin.castLE hN l.var, l.sign⟩ : Lit n) ∈ clauseSet c := by
              rw [hcSet]; exact Finset.mem_image.mpr ⟨l, hl, rfl⟩
            exact List.mem_toFinset.mp hm
          cases hfind : findClauseBySet c cfgG 0 with
          | some j =>
              obtain ⟨_, hjlt, hjset⟩ := findClauseBySet_some c cfgG 0 j hfind; simp only [Nat.sub_zero] at hjlt hjset
              obtain ⟨ssF, hvF, hspF, hnilF⟩ := ih (cfgG ++ [c]) cfgF (idxMap ++ [idxMap.getD j 0])
                (clauseSimInv_snoc_dup (hasOutsideFalse_congr N) (unmapClause_congr N) hinv hjlt hjset hc_nd) hv.2
              exact ⟨ssF, hvF, hspF.trans htail_le, hnilF⟩
          | none =>
              let stF : ResSpaceStep N := .axiomClause C
              obtain ⟨ssF, hvF, hspF, hnilF⟩ := ih (cfgG ++ [c]) (cfgF ++ [C]) (idxMap ++ [cfgF.length])
                (clauseSimInv_snoc_fresh hinv (findClauseBySet_none c cfgG 0 hfind) hc_nd trivial hC_sub) hv.2
              refine ⟨stF :: ssF, by simpa [resSpaceValid, stF, ResSpaceStep.next, ResSpaceStep.isValid, hCF] using hvF,
                resTraceClauseSpace_le _ _ _ (fun m hm => ?_),
                by simpa [resConfigRun, resSpaceRun, stF, ResSpaceStep.next, ResConfigStep.next] using hnilF⟩
              rcases List.mem_cons.mp hm with rfl | hm'
              · exact hhead_le
              · exact (mem_le_foldl_max_nat cfgResClauseSpace hm' 0).trans (hspF.trans htail_le)
      | resolve v iL iR =>
          have hvalStep := hv.1; dsimp only [ResConfigStep.isValid] at hvalStep
          rcases hL : cfgG[iL]? with _ | cL
          · rw [hL] at hvalStep; cases hvalStep
          · rcases hR : cfgG[iR]? with _ | cR
            · rw [hL, hR] at hvalStep; cases hvalStep
            · obtain ⟨hiL, hcL_eq⟩ := getElem?_some_lt_getD cfgG [] hL
              obtain ⟨hiR, hcR_eq⟩ := getElem?_some_lt_getD cfgG [] hR; let cOut := exactResolvent cL cR v
              have hnextEq : (ResConfigStep.resolve v iL iR).next cfgG = cfgG ++ [cOut] := by
                simp [ResConfigStep.next, hL, hR, cOut]
              have hv_tail := hnextEq ▸ hv.2
              cases hdrop : hasOutsideFalse N cOut with
              | true =>
                  obtain ⟨ssF, hvF, hspF, hnilF⟩ := ih (cfgG ++ [cOut]) cfgF (idxMap ++ [0])
                    (clauseSimInv_snoc_drop hinv hdrop) hv_tail
                  exact ⟨ssF, hvF, hspF.trans (by simpa [hnextEq] using htail_le),
                    by simpa [resConfigRun, hnextEq] using hnilF⟩
              | false =>
                  cases hfind : findClauseBySet cOut cfgG 0 with
                  | some j =>
                      obtain ⟨_, hjlt, hjset⟩ := findClauseBySet_some cOut cfgG 0 j hfind
                      simp only [Nat.sub_zero] at hjlt hjset
                      obtain ⟨ssF, hvF, hspF, hnilF⟩ := ih (cfgG ++ [cOut]) cfgF (idxMap ++ [idxMap.getD j 0])
                        (clauseSimInv_snoc_dup (hasOutsideFalse_congr N) (unmapClause_congr N)
                          hinv hjlt hjset hdrop) hv_tail
                      exact ⟨ssF, hvF, hspF.trans (by simpa [hnextEq] using htail_le),
                        by simpa [resConfigRun, hnextEq] using hnilF⟩
                  | none =>
                      have hcnot := findClauseBySet_none cOut cfgG 0 hfind
                      have hcL_nd := hasOutsideFalse_exactResolvent_left hdrop
                      have hspL := hinv.mapSpec iL hiL (hcL_eq ▸ hcL_nd)
                      by_cases hvN : v.val < N
                      · have hcR_nd : hasOutsideFalse N cR = false := by
                          rw [← Bool.not_eq_true, hasOutsideFalse_eq_true_iff]; rintro ⟨⟨w, s⟩, hmem, hwN, hs⟩; subst hs
                          have hdt := (hasOutsideFalse_eq_true_iff N cOut).mpr ⟨⟨w, false⟩,
                            (mem_exactResolvent cL cR v _).mpr (Or.inr ⟨hmem, fun h => by
                              have h3 : w.val = v.val := congrArg (fun x : Lit n => x.var.val) h
                              have h4 : N ≤ w.val := hwN; omega⟩), hwN, rfl⟩
                          rw [hdrop] at hdt; cases hdt
                        have hspR := hinv.mapSpec iR hiR (hcR_eq ▸ hcR_nd)
                        let dL := cfgF.getD (idxMap.getD iL 0) []; let dR := cfgF.getD (idxMap.getD iR 0) []
                        let u : Fin N := ⟨v.val, hvN⟩
                        have hdL_sub : clauseSet dL ⊆ clauseSet (unmapClause N cL) := hcL_eq ▸ hspL.2
                        have hdR_sub : clauseSet dR ⊆ clauseSet (unmapClause N cR) := hcR_eq ▸ hspR.2
                        have hunmap_sub : ∀ d : Clause N,
                            (clauseSet d ⊆ clauseSet (unmapClause N cL) ∧ ⟨u, true⟩ ∉ d) ∨
                            (clauseSet d ⊆ clauseSet (unmapClause N cR) ∧ ⟨u, false⟩ ∉ d) →
                            clauseSet d ⊆ clauseSet (unmapClause N cOut) := fun d hd l hl => by
                          rw [clauseSet, List.mem_toFinset, mem_unmapClause_iff_of_le hN]
                          rcases hd with ⟨hdL, huL⟩ | ⟨hdR, huR⟩
                          · have hlL := hdL hl; rw [clauseSet, List.mem_toFinset, mem_unmapClause_iff_of_le hN] at hlL
                            exact (mem_exactResolvent cL cR v _).mpr (Or.inl ⟨hlL, fun heq =>
                              huL (castLE_lit_eq hN hvN heq ▸ List.mem_toFinset.mp hl)⟩)
                          · have hlR := hdR hl; rw [clauseSet, List.mem_toFinset, mem_unmapClause_iff_of_le hN] at hlR
                            exact (mem_exactResolvent cL cR v _).mpr (Or.inr ⟨hlR, fun heq =>
                              huR (castLE_lit_eq hN hvN heq ▸ List.mem_toFinset.mp hl)⟩)
                        by_cases huL : ⟨u, true⟩ ∉ dL
                        · obtain ⟨ssF, hvF, hspF, hnilF⟩ := ih (cfgG ++ [cOut]) cfgF (idxMap ++ [idxMap.getD iL 0])
                            (clauseSimInv_snoc_reuse hinv hiL hcnot (hunmap_sub dL (Or.inl ⟨hdL_sub, huL⟩))
                              (hcL_eq ▸ hcL_nd)) hv_tail
                          exact ⟨ssF, hvF, hspF.trans (by simpa [hnextEq] using htail_le),
                            by simpa [resConfigRun, hnextEq] using hnilF⟩
                        · by_cases huR : ⟨u, false⟩ ∉ dR
                          · obtain ⟨ssF, hvF, hspF, hnilF⟩ := ih (cfgG ++ [cOut]) cfgF (idxMap ++ [idxMap.getD iR 0])
                              (clauseSimInv_snoc_reuse hinv hiR hcnot (hunmap_sub dR (Or.inr ⟨hdR_sub, huR⟩))
                                (hcR_eq ▸ hcR_nd)) hv_tail
                            exact ⟨ssF, hvF, hspF.trans (by simpa [hnextEq] using htail_le),
                              by simpa [resConfigRun, hnextEq] using hnilF⟩
                          · push Not at huL huR; let dOut := exactResolvent dL dR u
                            let stF : ResSpaceStep N := .resolve u (idxMap.getD iL 0) (idxMap.getD iR 0) dOut
                            have hstF : stF.isValid F cfgF = true := by
                              dsimp only [stF, ResSpaceStep.isValid]
                              rw [List.getElem?_eq_getElem hspL.1, List.getElem?_eq_getElem hspR.1,
                                show cfgF[idxMap.getD iL 0]'hspL.1 = dL from (bbGetD_eq_getElem cfgF hspL.1 []).symm,
                                show cfgF[idxMap.getD iR 0]'hspR.1 = dR from (bbGetD_eq_getElem cfgF hspR.1 []).symm]
                              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
                              exact ⟨⟨⟨huL, huR⟩, fun lt hlt => by_cases (fun h : lt = ⟨u, true⟩ => Or.inl h)
                                (fun h => Or.inr ((mem_exactResolvent dL dR u lt).mpr (Or.inl ⟨hlt, h⟩)))⟩,
                                fun lt hlt => by_cases (fun h : lt = ⟨u, false⟩ => Or.inl h)
                                  (fun h => Or.inr ((mem_exactResolvent dL dR u lt).mpr (Or.inr ⟨hlt, h⟩)))⟩
                            have hdOut_sub : clauseSet dOut ⊆ clauseSet (unmapClause N cOut) := by
                              dsimp only [dOut]; rw [clauseSet_exactResolvent]
                              refine Finset.union_subset (fun lt hlt => ?_) (fun lt hlt => ?_)
                              · rcases Finset.mem_sdiff.mp hlt with ⟨hltL, hne⟩; have h1 := hdL_sub hltL
                                rw [clauseSet, List.mem_toFinset, mem_unmapClause_iff_of_le hN] at h1 ⊢
                                exact (mem_exactResolvent cL cR v _).mpr (Or.inl ⟨h1, fun heq =>
                                  hne (Finset.mem_singleton.mpr (castLE_lit_eq hN hvN heq))⟩)
                              · rcases Finset.mem_sdiff.mp hlt with ⟨hltR, hne⟩; have h1 := hdR_sub hltR
                                rw [clauseSet, List.mem_toFinset, mem_unmapClause_iff_of_le hN] at h1 ⊢
                                exact (mem_exactResolvent cL cR v _).mpr (Or.inr ⟨h1, fun heq =>
                                  hne (Finset.mem_singleton.mpr (castLE_lit_eq hN hvN heq))⟩)
                            obtain ⟨ssF, hvF, hspF, hnilF⟩ :=
                              ih (cfgG ++ [cOut]) (cfgF ++ [dOut]) (idxMap ++ [cfgF.length])
                              (clauseSimInv_snoc_fresh hinv hcnot hdrop trivial hdOut_sub) hv_tail
                            have hvF' : resSpaceValid F cfgF (stF :: ssF) = true := by
                              dsimp only [resSpaceValid]; rw [hstF, Bool.true_and]
                              simpa only [stF, ResSpaceStep.next] using hvF
                            refine ⟨stF :: ssF, hvF',
                              resTraceClauseSpace_le _ _ _ (fun m hm => ?_),
                              by simpa [resConfigRun, resSpaceRun, stF, ResSpaceStep.next, hnextEq] using hnilF⟩
                            rcases List.mem_cons.mp hm with rfl | hm'
                            · exact hhead_le
                            · exact (mem_le_foldl_max_nat cfgResClauseSpace hm' 0).trans
                                (hspF.trans (by simpa [hnextEq] using htail_le))
                      · have hunmap_L : clauseSet (cfgF.getD (idxMap.getD iL 0) []) ⊆
                            clauseSet (unmapClause N cOut) := fun lt hlt => by
                          have h1 := hspL.2 hlt
                          rw [clauseSet, List.mem_toFinset, mem_unmapClause_iff_of_le hN] at h1 ⊢; rw [hcL_eq] at h1
                          exact (mem_exactResolvent cL cR v _).mpr (Or.inl ⟨h1, fun heq => by
                            have h2 : (Fin.castLE hN lt.var).val < N := lt.var.isLt
                            have h3 : (Fin.castLE hN lt.var).val = v.val :=
                              congrArg (fun x : Lit n => x.var.val) heq
                            omega⟩)
                        obtain ⟨ssF, hvF, hspF, hnilF⟩ := ih (cfgG ++ [cOut]) cfgF (idxMap ++ [idxMap.getD iL 0])
                          (clauseSimInv_snoc_reuse hinv hiL hcnot hunmap_L (hcL_eq ▸ hcL_nd)) hv_tail
                        exact ⟨ssF, hvF, hspF.trans (by simpa [hnextEq] using htail_le),
                          by simpa [resConfigRun, hnextEq] using hnilF⟩

/-! ## Section 2: Homogeneous Resolution and Normalization (`Observation 2.2`) -/

/-- A step in configurational homogeneous resolution over `Fin n`: all stored and derived
clauses are required to be non-tautological (`isTautology c = false`), and `homResolve`
resolves strictly on two symmetric clauses `C ∨ v` and `C ∨ ¬v` where `v ∉ variables(C)`. -/
inductive HomResStep (n : Nat) where
  | axiomClause (c : Clause n)
  | weaken (idx : Nat) (c : Clause n)
  | homResolve (v : Fin n) (iL iR : Nat) (c : Clause n)
  | erase (keep : List Nat)
  deriving DecidableEq, Repr

/-- Apply a single `HomResStep` to a clause configuration `cfg`. -/
def HomResStep.next {n : Nat} (cfg : List (Clause n)) : HomResStep n → List (Clause n)
  | .axiomClause c => cfg ++ [c]
  | .weaken _ c => cfg ++ [c]
  | .homResolve _ _ _ c => cfg ++ [c]
  | .erase keep => keep.map fun i => cfg.getD i []

/-- Computable validity check for a single `HomResStep`. -/
def HomResStep.isValid {n : Nat} (cnf : CNF n) (cfg : List (Clause n)) : HomResStep n → Bool
  | .axiomClause c => decide (c ∈ cnf ∧ isTautology c = false)
  | .weaken idx c =>
      match cfg[idx]? with
      | none => false
      | some d => decide (isTautology c = false ∧ clauseSet d ⊆ clauseSet c)
  | .homResolve v iL iR c =>
      match cfg[iL]?, cfg[iR]? with
      | some cL, some cR =>
          decide
            (isTautology c = false ∧
             v ∉ clauseVarSet c ∧
             clauseSet cL = insert ⟨v, true⟩ (clauseSet c) ∧
             clauseSet cR = insert ⟨v, false⟩ (clauseSet c))
      | _, _ => false
  | .erase keep => decide keep.Nodup && keep.all fun i => decide (i < cfg.length)

/-- Final configuration reached after executing a sequence of `HomResStep`s from `cfg`. -/
def homResRun {n : Nat} (cfg : List (Clause n)) : List (HomResStep n) → List (Clause n)
  | [] => cfg
  | s :: ss => homResRun (s.next cfg) ss

/-- Trace of all configurations produced from `cfg` by a sequence of `HomResStep`s. -/
def homResTrace {n : Nat} (cfg : List (Clause n)) : List (HomResStep n) → List (List (Clause n))
  | [] => [cfg]
  | s :: ss => cfg :: homResTrace (s.next cfg) ss

/-- Sequential validity checker for a sequence of `HomResStep`s. -/
def homResValid {n : Nat} (cnf : CNF n) (cfg : List (Clause n)) : List (HomResStep n) → Bool
  | [] => true
  | s :: ss => s.isValid cnf cfg && homResValid cnf (s.next cfg) ss

/-- Maximum clause space along `homResTrace cfg ss`. -/
def homResTraceClauseSpace {n : Nat} (cfg : List (Clause n)) (ss : List (HomResStep n)) : Nat :=
  (homResTrace cfg ss).foldl (fun acc m => max acc (cfgResClauseSpace m)) 0

/-- Maximum clause width along `homResTrace cfg ss`. -/
def homResTraceMaxWidth {n : Nat} (cfg : List (Clause n)) (ss : List (HomResStep n)) : Nat :=
  (homResTrace cfg ss).foldl (fun acc m => max acc (cfgMaxWidth m)) 0

/-- A configurational homogeneous resolution refutation of `cnf` starting from `[]`. -/
structure HomResProof {n : Nat} (cnf : CNF n) where
  steps : List (HomResStep n)
  valid : homResValid cnf [] steps = true
  derives_nil : [] ∈ homResRun [] steps

/-- Clause space of a `HomResProof`. -/
def HomResProof.clauseSpace {n : Nat} {cnf : CNF n} (π : HomResProof cnf) : Nat :=
  homResTraceClauseSpace [] π.steps

/-- Maximum width of a `HomResProof`. -/
def HomResProof.maxWidth {n : Nat} {cnf : CNF n} (π : HomResProof cnf) : Nat :=
  homResTraceMaxWidth [] π.steps

private theorem homResValid_append {n : Nat} (cnf : CNF n) (cfg : List (Clause n)) (s₁ s₂ : List (HomResStep n)) :
    homResValid cnf cfg (s₁ ++ s₂) =
      (homResValid cnf cfg s₁ && homResValid cnf (homResRun cfg s₁) s₂) := by
  induction s₁ generalizing cfg with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, homResValid, homResRun, ih, Bool.and_assoc]

private theorem homResRun_append {n : Nat} (cfg : List (Clause n)) (s₁ s₂ : List (HomResStep n)) :
    homResRun cfg (s₁ ++ s₂) = homResRun (homResRun cfg s₁) s₂ := by
  induction s₁ generalizing cfg with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, homResRun, ih]

private theorem mem_homResTrace_append {n : Nat} (cfg : List (Clause n))
    (s₁ s₂ : List (HomResStep n)) {m : List (Clause n)}
    (hm : m ∈ homResTrace cfg (s₁ ++ s₂)) :
    m ∈ homResTrace cfg s₁ ∨ m ∈ homResTrace (homResRun cfg s₁) s₂ := by
  induction s₁ generalizing cfg with
  | nil => exact Or.inr hm
  | cons s ss ih =>
      simp only [List.cons_append, homResTrace] at hm
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact Or.inl List.mem_cons_self
      · rcases ih (s.next cfg) hrest with h1 | h2
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr h2

private theorem foldl_max_nat_le {α : Type} (f : α → Nat) (xs : List α) (init B : Nat)
    (hi : init ≤ B) (h : ∀ m ∈ xs, f m ≤ B) : xs.foldl (fun acc m => max acc (f m)) init ≤ B := by
  induction xs generalizing init with
  | nil => exact hi
  | cons m ms ih =>
      exact ih (max init (f m)) (Nat.max_le.mpr ⟨hi, h m List.mem_cons_self⟩)
        fun x hx => h x (List.mem_cons_of_mem _ hx)

private theorem homResTraceClauseSpace_le {n : Nat} (cfg : List (Clause n)) (ss : List (HomResStep n)) (B : Nat)
    (h : ∀ m ∈ homResTrace cfg ss, cfgResClauseSpace m ≤ B) : homResTraceClauseSpace cfg ss ≤ B :=
  foldl_max_nat_le cfgResClauseSpace _ 0 B (Nat.zero_le B) h

private theorem homResTraceMaxWidth_le {n : Nat} (cfg : List (Clause n)) (ss : List (HomResStep n)) (B : Nat)
    (h : ∀ m ∈ homResTrace cfg ss, cfgMaxWidth m ≤ B) : homResTraceMaxWidth cfg ss ≤ B :=
  foldl_max_nat_le cfgMaxWidth _ 0 B (Nat.zero_le B) h

private def homStepToResSpace {n : Nat} : HomResStep n → ResSpaceStep n
  | .axiomClause c => .axiomClause c
  | .weaken idx c => .weaken idx c
  | .homResolve v iL iR c => .resolve v iL iR c
  | .erase keep => .erase keep

private theorem homStepToResSpace_next {n : Nat} (cfg : List (Clause n)) (s : HomResStep n) :
    (homStepToResSpace s).next cfg = s.next cfg := by
  cases s <;> rfl

private theorem homStepToResSpace_isValid {n : Nat} (cnf : CNF n) (cfg : List (Clause n))
    (s : HomResStep n) (hs : s.isValid cnf cfg = true) :
    (homStepToResSpace s).isValid cnf cfg = true := by
  cases s with
  | axiomClause c => exact decide_eq_true (of_decide_eq_true hs).1
  | weaken idx c =>
      dsimp only [HomResStep.isValid] at hs; dsimp only [homStepToResSpace, ResSpaceStep.isValid]
      cases hget : cfg[idx]? with
      | none => simp [hget] at hs
      | some d =>
          simp only [hget] at hs ⊢; obtain ⟨_, hsub⟩ := of_decide_eq_true hs; rw [List.all_eq_true]
          exact fun lt hlt => decide_eq_true (List.mem_toFinset.mp (hsub (List.mem_toFinset.mpr hlt)))
  | homResolve v iL iR c =>
      dsimp only [HomResStep.isValid] at hs; dsimp only [homStepToResSpace, ResSpaceStep.isValid]
      cases hL : cfg[iL]? with
      | none => simp [hL] at hs
      | some cL =>
          cases hR : cfg[iR]? with
          | none => simp [hL, hR] at hs
          | some cR =>
              simp only [hL, hR] at hs ⊢; obtain ⟨_, _, hLset, hRset⟩ := of_decide_eq_true hs
              have hLmem : ∀ lt, lt ∈ cL ↔ lt = ⟨v, true⟩ ∨ lt ∈ c := fun lt => by
                simpa [clauseSet, List.mem_toFinset, Finset.mem_insert] using Finset.ext_iff.mp hLset lt
              have hRmem : ∀ lt, lt ∈ cR ↔ lt = ⟨v, false⟩ ∨ lt ∈ c := fun lt => by
                simpa [clauseSet, List.mem_toFinset, Finset.mem_insert] using Finset.ext_iff.mp hRset lt
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
              exact ⟨⟨⟨(hLmem _).mpr (Or.inl rfl), (hRmem _).mpr (Or.inl rfl)⟩,
                fun lt hlt => (hLmem lt).mp hlt⟩, fun lt hlt => (hRmem lt).mp hlt⟩
  | erase keep => exact hs

/-- Translate any homogeneous resolution refutation back into a standard configurational
`ResConfigProof` without increasing `clauseSpace`. -/
theorem homRes_to_resConfig {n : Nat} {cnf : CNF n} (π : HomResProof cnf) :
    ∃ π' : ResConfigProof cnf, π'.clauseSpace ≤ π.clauseSpace := by
  have hspec : ∀ (ss : List (HomResStep n)) (cfg : List (Clause n)), homResValid cnf cfg ss = true →
      resSpaceValid cnf cfg (ss.map homStepToResSpace) = true ∧
      resSpaceRun cfg (ss.map homStepToResSpace) = homResRun cfg ss ∧
      resSpaceTrace cfg (ss.map homStepToResSpace) = homResTrace cfg ss := by
    intro ss; induction ss with
    | nil => intro cfg _; exact ⟨rfl, rfl, rfl⟩
    | cons s ss ih =>
        intro cfg hv; simp only [homResValid, Bool.and_eq_true] at hv
        have hs := homStepToResSpace_isValid cnf cfg s hv.1; have hnx := homStepToResSpace_next cfg s
        obtain ⟨hv', hr', ht'⟩ := ih (s.next cfg) hv.2
        exact ⟨by simp [resSpaceValid, hs, hnx, hv'], by simp [resSpaceRun, homResRun, hnx, hr'],
          by simp [resSpaceTrace, homResTrace, hnx, ht']⟩
  obtain ⟨hv, hr, ht⟩ := hspec π.steps [] π.valid
  let r : ResSpaceProof cnf := ⟨π.steps.map homStepToResSpace, hv, by rw [hr]; exact π.derives_nil⟩
  let sim := resSpace_to_resConfig_bundle r
  have hsp : resClauseSpace r = π.clauseSpace := by
    dsimp only [resClauseSpace, HomResProof.clauseSpace, resTraceClauseSpace, homResTraceClauseSpace, r]; rw [ht]
  exact ⟨sim.1, hsp ▸ sim.2.2.1⟩

private theorem isTautology_eq_true_iff {n : Nat} (c : Clause n) :
    isTautology c = true ↔ ∃ v : Fin n, ⟨v, true⟩ ∈ c ∧ ⟨v, false⟩ ∈ c := by
  rw [← Bool.not_eq_false, isTautology_eq_false]; push Not; rfl

private theorem isTautology_false_of_subset {n : Nat} {d c : Clause n}
    (hsub : clauseSet d ⊆ clauseSet c) (hnt : isTautology c = false) : isTautology d = false := by
  rw [isTautology_eq_false] at hnt ⊢; intro v ⟨ht, hf⟩
  exact hnt v ⟨List.mem_toFinset.mp (hsub (List.mem_toFinset.mpr ht)),
    List.mem_toFinset.mp (hsub (List.mem_toFinset.mpr hf))⟩

private theorem not_both_taut_of_exactResolvent_not_taut {n : Nat} {cL cR : Clause n} {v : Fin n}
    (hnt : isTautology (exactResolvent cL cR v) = false) (hTL : isTautology cL = true) :
    isTautology cR = false := by
  rw [isTautology_eq_false] at hnt; rw [← Bool.not_eq_true]; intro hTR
  obtain ⟨uL, huLt, huLf⟩ := (isTautology_eq_true_iff cL).mp hTL
  obtain ⟨uR, huRt, huRf⟩ := (isTautology_eq_true_iff cR).mp hTR
  by_cases hLv : uL = v
  · subst hLv; by_cases hRv : uR = uL
    · rw [hRv] at huRt
      exact hnt uL ⟨(mem_exactResolvent cL cR uL _).mpr (Or.inr ⟨huRt, by intro h; cases h⟩),
        (mem_exactResolvent cL cR uL _).mpr (Or.inl ⟨huLf, by intro h; cases h⟩)⟩
    · exact hnt uR
        ⟨(mem_exactResolvent cL cR uL _).mpr (Or.inr ⟨huRt, fun h => hRv (congrArg Lit.var h)⟩),
         (mem_exactResolvent cL cR uL _).mpr (Or.inr ⟨huRf, fun h => hRv (congrArg Lit.var h)⟩)⟩
  · exact hnt uL
      ⟨(mem_exactResolvent cL cR v _).mpr (Or.inl ⟨huLt, fun h => hLv (congrArg Lit.var h)⟩),
       (mem_exactResolvent cL cR v _).mpr (Or.inl ⟨huLf, fun h => hLv (congrArg Lit.var h)⟩)⟩

private theorem exactResolvent_taut_left_sub {n : Nat} {cL cR : Clause n} {v : Fin n}
    (hnt : isTautology (exactResolvent cL cR v) = false) (hTL : isTautology cL = true) :
    clauseSet cR ⊆ clauseSet (exactResolvent cL cR v) := by
  obtain ⟨u, huT, huF⟩ := (isTautology_eq_true_iff cL).mp hTL
  have huv : u = v := by
    by_contra hne
    exact (isTautology_eq_false _).mp hnt u
      ⟨(mem_exactResolvent cL cR v _).mpr (Or.inl ⟨huT, fun h => hne (congrArg Lit.var h)⟩),
       (mem_exactResolvent cL cR v _).mpr (Or.inl ⟨huF, fun h => hne (congrArg Lit.var h)⟩)⟩
  subst huv; intro l hl; rw [clauseSet, List.mem_toFinset] at hl ⊢
  by_cases hlv : l = ⟨u, false⟩
  · subst hlv; exact (mem_exactResolvent cL cR u _).mpr (Or.inl ⟨huF, by intro h; cases h⟩)
  · exact (mem_exactResolvent cL cR u _).mpr (Or.inr ⟨hl, hlv⟩)

private theorem exactResolvent_taut_right_sub {n : Nat} {cL cR : Clause n} {v : Fin n}
    (hnt : isTautology (exactResolvent cL cR v) = false) (hTR : isTautology cR = true) :
    clauseSet cL ⊆ clauseSet (exactResolvent cL cR v) := by
  obtain ⟨u, huT, huF⟩ := (isTautology_eq_true_iff cR).mp hTR
  have huv : u = v := by
    by_contra hne
    exact (isTautology_eq_false _).mp hnt u
      ⟨(mem_exactResolvent cL cR v _).mpr (Or.inr ⟨huT, fun h => hne (congrArg Lit.var h)⟩),
       (mem_exactResolvent cL cR v _).mpr (Or.inr ⟨huF, fun h => hne (congrArg Lit.var h)⟩)⟩
  subst huv; intro l hl; rw [clauseSet, List.mem_toFinset] at hl ⊢
  by_cases hlv : l = ⟨u, true⟩
  · subst hlv; exact (mem_exactResolvent cL cR u _).mpr (Or.inr ⟨huT, by intro h; cases h⟩)
  · exact (mem_exactResolvent cL cR u _).mpr (Or.inl ⟨hl, hlv⟩)

private theorem var_not_mem_exactResolvent {n : Nat} {cL cR : Clause n} {v : Fin n}
    (hntL : isTautology cL = false) (hntR : isTautology cR = false)
    (hvL : ⟨v, true⟩ ∈ cL) (hvR : ⟨v, false⟩ ∈ cR) : v ∉ clauseVarSet (exactResolvent cL cR v) := by
  intro hv; obtain ⟨⟨w, s⟩, hmem, hwv⟩ := mem_clauseVarSet_iff.mp hv; dsimp only at hwv; subst hwv
  rcases (mem_exactResolvent cL cR w _).mp hmem with ⟨h1, hne1⟩ | ⟨h2, hne2⟩
  · cases s; exact (isTautology_eq_false cL).mp hntL w ⟨hvL, h1⟩; exact hne1 rfl
  · cases s; exact hne2 rfl; exact (isTautology_eq_false cR).mp hntR w ⟨h2, hvR⟩

private theorem cfgResClauseSpace_snoc_le {n : Nat} (cfg : List (Clause n)) (c : Clause n) :
    cfgResClauseSpace (cfg ++ [c]) ≤ cfgResClauseSpace cfg + 1 := by
  dsimp only [cfgResClauseSpace]
  rw [List.map_append, List.map_singleton, List.toFinset_append, List.toFinset_cons,
    List.toFinset_nil, insert_empty_eq, Finset.union_comm, ← Finset.insert_eq]
  exact Finset.card_insert_le _ _

private theorem cfgMaxWidth_snoc_le {n : Nat} (cfg : List (Clause n)) (c : Clause n)
    {B : Nat} (hcfg : cfgMaxWidth cfg ≤ B) (hc : clauseWidth c ≤ B) : cfgMaxWidth (cfg ++ [c]) ≤ B :=
  cfgMaxWidth_le_of_all _ B fun d hd => by
    rcases List.mem_append.mp hd with hd1 | hd2
    · exact (clauseWidth_le_cfgMaxWidth hd1).trans hcfg
    · rw [List.mem_singleton] at hd2; subst hd2; exact hc

private theorem clauseWidth_cons_le {n : Nat} (l : Lit n) (c : Clause n) :
    clauseWidth (l :: c) ≤ clauseWidth c + 1 := by
  rw [← card_clauseSet_eq_clauseWidth, ← card_clauseSet_eq_clauseWidth]; dsimp only [clauseSet]; rw [List.toFinset_cons]
  exact Finset.card_insert_le _ _

private theorem map_range_append_prefix_eq {n : Nat} (xs : List (Clause n)) (a b c : Clause n) :
    (List.range xs.length ++ [xs.length + 2]).map
        (fun k => (((xs ++ [a]) ++ [b]) ++ [c]).getD k []) = xs ++ [c] := by
  refine List.ext_getElem (by simp) fun k hk1 _ => ?_
  simp only [List.length_map, List.length_append, List.length_range, List.length_singleton] at hk1
  by_cases hklt : k < xs.length
  · simp [hklt, List.getD_eq_getElem?_getD, List.getElem?_append]
  · obtain rfl : k = xs.length := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_append]

private theorem range_snoc_nodup (L : Nat) : (List.range L ++ [L + 2]).Nodup :=
  List.nodup_append.mpr ⟨List.nodup_range, List.nodup_singleton _, fun x hx y hy heq => by
    simp only [List.mem_range] at hx; simp only [List.mem_singleton] at hy; omega⟩

private theorem clauseSet_dedupLits {n : Nat} (c : Clause n) : clauseSet (dedupLits c) = clauseSet c := by
  ext l; simp [clauseSet, mem_dedupLits]

private theorem isTautology_congr {n : Nat} {c₁ c₂ : Clause n}
    (h : clauseSet c₁ = clauseSet c₂) : isTautology c₁ = isTautology c₂ := by
  have hmem : ∀ l, l ∈ c₁ ↔ l ∈ c₂ := fun l => by
    simpa [clauseSet, List.mem_toFinset] using Finset.ext_iff.mp h l
  cases h1 : isTautology c₁ <;> cases h2 : isTautology c₂
  · rfl
  · obtain ⟨v, ht, hf⟩ := (isTautology_eq_true_iff c₂).mp h2
    have h1t := (isTautology_eq_true_iff c₁).mpr ⟨v, (hmem _).mpr ht, (hmem _).mpr hf⟩; rw [h1] at h1t; cases h1t
  · obtain ⟨v, ht, hf⟩ := (isTautology_eq_true_iff c₁).mp h1
    have h2t := (isTautology_eq_true_iff c₂).mpr ⟨v, (hmem _).mp ht, (hmem _).mp hf⟩; rw [h2] at h2t; cases h2t
  · rfl

private theorem resConfigTraceMaxWidth_tail_le {n : Nat} (cfg : List (Clause n))
    (s : ResConfigStep n) (ss : List (ResConfigStep n)) :
    resConfigTraceMaxWidth (s.next cfg) ss ≤ resConfigTraceMaxWidth cfg (s :: ss) := by
  apply resConfigTraceMaxWidth_le
  intro m hm; exact mem_le_foldl_max_nat cfgMaxWidth (List.mem_cons_of_mem _ hm) 0

private theorem cons_not_taut {n : Nat} {l : Lit n} {c : Clause n}
    (hv : l.var ∉ clauseVarSet c) (hnt : isTautology c = false) :
    isTautology (l :: c) = false := by
  rw [isTautology_eq_false]; intro w ⟨ht, hf⟩
  rcases l with ⟨u, s⟩
  rcases List.mem_cons.mp ht with h1 | h2 <;> rcases List.mem_cons.mp hf with h3 | h4
  · cases s with
    | true => cases h3
    | false => cases h1
  · have hwu : w = u := congrArg Lit.var h1; subst hwu
    cases s with
    | true => exact hv (mem_clauseVarSet_iff.mpr ⟨_, h4, rfl⟩)
    | false => cases h1
  · have hwu : w = u := congrArg Lit.var h3; subst hwu
    cases s with
    | true => cases h3
    | false => exact hv (mem_clauseVarSet_iff.mpr ⟨_, h2, rfl⟩)
  · exact (isTautology_eq_false c).mp hnt w ⟨h2, h4⟩

private theorem erase_drop_mid_spec {n : Nat} (cnf : CNF n) (cfg targets : List (Clause n)) (mid : Clause n) :
    let keep := List.range cfg.length ++ (List.range targets.length).map (· + (cfg.length + 1))
    (HomResStep.erase keep).isValid cnf ((cfg ++ [mid]) ++ targets) = true ∧
    (HomResStep.erase keep).next ((cfg ++ [mid]) ++ targets) = cfg ++ targets := by
  intro keep
  refine ⟨?_, ?_⟩
  · simp only [HomResStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨List.nodup_append.mpr ⟨List.nodup_range,
      List.Nodup.map (fun _ _ h => by omega) List.nodup_range, fun x hx y hy heq => by
        simp only [List.mem_range, List.mem_map] at hx hy; rcases hy with ⟨z, _, rfl⟩; omega⟩,
      fun j hj => by
        simp only [keep, List.mem_append, List.mem_range, List.mem_map, List.length_append,
          List.length_singleton] at hj ⊢
        rcases hj with hj1 | ⟨z, hz, rfl⟩ <;> omega⟩
  · refine List.ext_getElem (by simp [HomResStep.next, keep]) fun j hj1 hj2 => ?_
    simp only [List.length_append] at hj2
    by_cases hjlt : j < cfg.length
    · simp [HomResStep.next, keep, hjlt, List.getD_eq_getElem?_getD, List.getElem?_append]
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hjlt)
      have h1 : ¬ (t + (cfg.length + 1) < cfg.length) := by omega
      have h2 : t + (cfg.length + 1) - cfg.length = t + 1 := by omega
      simp [HomResStep.next, keep, h1, h2, List.getD_eq_getElem?_getD, List.getElem?_append,
        List.getElem?_eq_getElem (show t < targets.length by omega)]

private theorem homResolve_gadget_spec {n : Nat} (cnf : CNF n) (cfg : List (Clause n))
    (cL cR out : Clause n) (v : Fin n) (hnt : isTautology out = false)
    (hv : v ∉ clauseVarSet out) (hL : clauseSet cL = insert ⟨v, true⟩ (clauseSet out))
    (hR : clauseSet cR = insert ⟨v, false⟩ (clauseSet out)) :
    let L := cfg.length
    let suf : List (HomResStep n) :=
      [.homResolve v L (L + 1) out, .erase (List.range L ++ [L + 2])]
    homResValid cnf ((cfg ++ [cL]) ++ [cR]) suf = true ∧
    homResRun ((cfg ++ [cL]) ++ [cR]) suf = cfg ++ [out] ∧
    homResTrace ((cfg ++ [cL]) ++ [cR]) suf =
      [((cfg ++ [cL]) ++ [cR]), ((cfg ++ [cL]) ++ [cR]) ++ [out], cfg ++ [out]] := by
  intro L suf; let cfg12 := (cfg ++ [cL]) ++ [cR]
  have hLget : cfg12[L]? = some cL := by
    dsimp only [cfg12]
    rw [List.getElem?_append_left (by simp [L]), List.getElem?_append_right (le_refl L)]; simp [L]
  have hRget : cfg12[L + 1]? = some cR := by dsimp only [cfg12]; rw [List.getElem?_append_right (by simp [L])]; simp [L]
  have hval1 : (HomResStep.homResolve v L (L + 1) out).isValid cnf cfg12 = true := by
    dsimp only [HomResStep.isValid]; rw [hLget, hRget]; exact decide_eq_true ⟨hnt, hv, hL, hR⟩
  have hval2 : (HomResStep.erase (List.range L ++ [L + 2])).isValid cnf (cfg12 ++ [out]) = true := by
    simp only [HomResStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨range_snoc_nodup L, fun k hk => ?_⟩
    simp only [List.mem_append, List.mem_range, List.mem_singleton] at hk
    simp only [cfg12, List.length_append, List.length_singleton]; omega
  have hnx2 : (HomResStep.erase (List.range L ++ [L + 2])).next (cfg12 ++ [out]) = cfg ++ [out] :=
    map_range_append_prefix_eq cfg cL cR out
  refine ⟨?_, ?_, ?_⟩
  · simp only [suf, homResValid, HomResStep.next, cfg12, hval1, hval2, Bool.and_self]
  all_goals rw [show (cfg ++ [cL]) ++ [cR] = cfg12 from rfl]
  all_goals simp only [suf, homResRun, homResTrace]
  all_goals rw [show HomResStep.next cfg12 (.homResolve v L (L + 1) out) = cfg12 ++ [out] from rfl, hnx2]

/-- **Observation 2.2 (Normalization to Homogeneous Resolution):** Any configurational
`ResConfigProof cnf` over a tautology-free formula `cnf` can be normalized into a homogeneous
`HomResProof cnf` with `maxWidth ≤ π.maxWidth + 1` and `clauseSpace ≤ π.clauseSpace + 3`. -/
theorem resConfig_to_homRes {n : Nat} {cnf : CNF n}
    (hcnf_nt : ∀ c ∈ cnf, isTautology c = false) (π : ResConfigProof cnf) :
    ∃ π' : HomResProof cnf,
      π'.maxWidth ≤ π.maxWidth + 1 ∧ π'.clauseSpace ≤ π.clauseSpace + 3 := by
  let W := π.maxWidth
  suffices hgen :
      ∀ (ss : List (ResConfigStep n)) (cfgG cfgH : List (Clause n)) (idxMap : List Nat),
        ClauseSimInv isTautology id (fun d => isTautology d = false ∧ clauseWidth d ≤ W) cfgG cfgH idxMap →
        resConfigValid cnf cfgG ss = true →
        resConfigTraceMaxWidth cfgG ss ≤ W →
        ∃ ssH : List (HomResStep n),
          homResValid cnf cfgH ssH = true ∧
          homResTraceClauseSpace cfgH ssH ≤ resConfigTraceClauseSpace cfgG ss + 3 ∧
          homResTraceMaxWidth cfgH ssH ≤ W + 1 ∧
          ([] ∈ resConfigRun cfgG ss → [] ∈ homResRun cfgH ssH) by
    obtain ⟨ssH, hvH, hspH, hwH, hnilH⟩ :=
      hgen π.steps [] [] []
        ⟨rfl, (fun _ h => by cases h), fun _ h => False.elim (Nat.not_lt_zero _ h),
          ⟨fun _ => ∅, fun _ h => False.elim (Nat.not_lt_zero _ h), (fun _ h => by simp at h)⟩⟩
        π.valid (le_refl W)
    exact ⟨⟨ssH, hvH, hnilH π.derives_nil⟩, hwH, hspH⟩
  intro ss
  induction ss with
  | nil =>
      intro cfgG cfgH idxMap hinv _ _
      refine ⟨[], rfl, ?_, ?_, fun hnil => ?_⟩
      · have hsp := clauseSimInv_clauseSpace_le hinv
        simp only [homResTraceClauseSpace, homResTrace, resConfigTraceClauseSpace, resConfigTrace,
          List.foldl_cons, List.foldl_nil, Nat.zero_max]; omega
      · have hmw := cfgMaxWidth_le_of_all cfgH W fun d hd => (hinv.allF d hd).2
        simp only [homResTraceMaxWidth, homResTrace, List.foldl_cons, List.foldl_nil, Nat.zero_max]; omega
      · obtain ⟨i, hi, rfl_nil⟩ := List.mem_iff_getElem.mp (by simpa [resConfigRun] using hnil)
        have hdrop : isTautology (cfgG.getD i []) = false := by rw [bbGetD_eq_getElem cfgG hi [], rfl_nil]; rfl
        have hsp := hinv.mapSpec i hi hdrop; have hsub := hsp.2; rw [bbGetD_eq_getElem cfgG hi [], rfl_nil] at hsub
        have hdnil : cfgH.getD (idxMap.getD i 0) [] = [] := by
          by_contra hne
          rcases List.exists_mem_of_ne_nil _ hne with ⟨l, hl⟩
          have := hsub (List.mem_toFinset.mpr hl); simp [clauseSet] at this
        dsimp only [homResRun]; rw [← hdnil, bbGetD_eq_getElem cfgH hsp.1 []]; exact List.getElem_mem hsp.1
  | cons s ss ih =>
      intro cfgG cfgH idxMap hinv hv hw; simp only [resConfigValid, Bool.and_eq_true] at hv
      have hhead_sp : cfgResClauseSpace cfgH ≤ resConfigTraceClauseSpace cfgG (s :: ss) :=
        (clauseSimInv_clauseSpace_le hinv).trans (resConfigTraceClauseSpace_head_le cfgG s ss)
      have htail_sp := resConfigTraceClauseSpace_tail_le cfgG s ss
      have hhead_w : cfgMaxWidth cfgH ≤ W := cfgMaxWidth_le_of_all cfgH W fun d hd => (hinv.allF d hd).2
      have htail_w : resConfigTraceMaxWidth (s.next cfgG) ss ≤ W :=
        (resConfigTraceMaxWidth_tail_le cfgG s ss).trans hw
      have hhead_next_w : cfgMaxWidth (s.next cfgG) ≤ W :=
        (mem_le_foldl_max_nat cfgMaxWidth
          (List.mem_cons_of_mem _ (by cases ss <;> exact List.mem_cons_self)) 0).trans hw
      cases s with
      | erase keep =>
          have hkeep_val : keep.Nodup ∧ ∀ i ∈ keep, i < cfgG.length := by
            simp only [ResConfigStep.isValid, Bool.and_eq_true, List.all_eq_true,
              decide_eq_true_eq] at hv
            exact hv.1
          obtain ⟨hndH, hltH, hinv'⟩ := clauseSimInv_erase_next hinv hkeep_val.2
          let keepH := dedupNats ((keep.filter fun i =>
            !isTautology (cfgG.getD i [])).map fun i => idxMap.getD i 0)
          let stH : HomResStep n := .erase keepH
          have hstH : stH.isValid cnf cfgH = true := by
            simp only [stH, HomResStep.isValid, Bool.and_eq_true, List.all_eq_true,
              decide_eq_true_eq]
            exact ⟨hndH, hltH⟩
          obtain ⟨ssH, hvH, hspH, hwH, hnilH⟩ :=
            ih ((ResConfigStep.erase keep).next cfgG) (stH.next cfgH) _ hinv' hv.2 htail_w
          refine ⟨stH :: ssH, by simpa [homResValid, hstH] using hvH,
            homResTraceClauseSpace_le _ _ _ (fun m hm => by
              rcases List.mem_cons.mp hm with rfl | hm'
              · omega
              · exact (mem_le_foldl_max_nat cfgResClauseSpace hm' 0).trans
                  (hspH.trans (Nat.add_le_add_right htail_sp 3))),
            homResTraceMaxWidth_le _ _ _ (fun m hm => by
              rcases List.mem_cons.mp hm with rfl | hm'
              · exact hhead_w.trans (Nat.le_succ W)
              · exact (mem_le_foldl_max_nat cfgMaxWidth hm' 0).trans hwH),
            by simpa [resConfigRun, homResRun] using hnilH⟩
      | download c =>
          have hcin : c ∈ cnf := of_decide_eq_true hv.1; have hc_nt : isTautology c = false := hcnf_nt c hcin
          have hc_w : clauseWidth c ≤ W :=
            (clauseWidth_le_cfgMaxWidth (by simp : c ∈ cfgG ++ [c])).trans hhead_next_w
          cases hfind : findClauseBySet c cfgG 0 with
          | some j =>
              obtain ⟨_, hjlt, hjset⟩ := findClauseBySet_some c cfgG 0 j hfind; simp only [Nat.sub_zero] at hjlt hjset
              obtain ⟨ssH, hvH, hspH, hwH, hnilH⟩ := ih (cfgG ++ [c]) cfgH
                (idxMap ++ [idxMap.getD j 0])
                (clauseSimInv_snoc_dup isTautology_congr (fun h => h) hinv hjlt hjset hc_nt)
                hv.2 htail_w
              exact ⟨ssH, hvH, hspH.trans (Nat.add_le_add_right htail_sp 3), hwH, hnilH⟩
          | none =>
              let stH : HomResStep n := .axiomClause c
              obtain ⟨ssH, hvH, hspH, hwH, hnilH⟩ := ih (cfgG ++ [c]) (cfgH ++ [c])
                (idxMap ++ [cfgH.length])
                (clauseSimInv_snoc_fresh hinv (findClauseBySet_none c cfgG 0 hfind) hc_nt ⟨hc_nt, hc_w⟩ Subset.rfl)
                hv.2 htail_w
              refine ⟨stH :: ssH,
                by simpa [homResValid, stH, HomResStep.next, HomResStep.isValid, hcin, hc_nt] using hvH,
                homResTraceClauseSpace_le _ _ _ (fun m hm => by
                  rcases List.mem_cons.mp hm with rfl | hm'
                  · omega
                  · exact (mem_le_foldl_max_nat cfgResClauseSpace hm' 0).trans
                      (hspH.trans (Nat.add_le_add_right htail_sp 3))),
                homResTraceMaxWidth_le _ _ _ (fun m hm => by
                  rcases List.mem_cons.mp hm with rfl | hm'
                  · exact hhead_w.trans (Nat.le_succ W)
                  · exact (mem_le_foldl_max_nat cfgMaxWidth hm' 0).trans hwH),
                by simpa [resConfigRun, homResRun, stH, HomResStep.next, ResConfigStep.next] using hnilH⟩
      | resolve v iL iR =>
          have hvalStep := hv.1; dsimp only [ResConfigStep.isValid] at hvalStep
          rcases hL : cfgG[iL]? with _ | cL
          · rw [hL] at hvalStep; cases hvalStep
          · rcases hR : cfgG[iR]? with _ | cR
            · rw [hL, hR] at hvalStep; cases hvalStep
            · obtain ⟨hiL, hcL_eq⟩ := getElem?_some_lt_getD cfgG [] hL
              obtain ⟨hiR, hcR_eq⟩ := getElem?_some_lt_getD cfgG [] hR; let cOut := exactResolvent cL cR v
              have hnextEq : (ResConfigStep.resolve v iL iR).next cfgG = cfgG ++ [cOut] := by
                simp [ResConfigStep.next, hL, hR, cOut]
              have hv_tail : resConfigValid cnf (cfgG ++ [cOut]) ss = true := hnextEq ▸ hv.2
              have hw_tail : resConfigTraceMaxWidth (cfgG ++ [cOut]) ss ≤ W := hnextEq ▸ htail_w
              have htail_sp' : resConfigTraceClauseSpace (cfgG ++ [cOut]) ss ≤
                  resConfigTraceClauseSpace cfgG (ResConfigStep.resolve v iL iR :: ss) := hnextEq ▸ htail_sp
              have hcOut_w : clauseWidth cOut ≤ W :=
                (clauseWidth_le_cfgMaxWidth (by simp : cOut ∈ cfgG ++ [cOut])).trans (hnextEq ▸ hhead_next_w)
              let reuseStep : ∀ {j : Nat}, j < cfgG.length → isTautology (cfgG.getD j []) = false →
                  (∀ c₀ ∈ cfgG, clauseSet c₀ ≠ clauseSet cOut) →
                  clauseSet (cfgH.getD (idxMap.getD j 0) []) ⊆ clauseSet cOut →
                  ∃ ssH : List (HomResStep n), homResValid cnf cfgH ssH = true ∧
                    homResTraceClauseSpace cfgH ssH ≤
                      resConfigTraceClauseSpace cfgG (ResConfigStep.resolve v iL iR :: ss) + 3 ∧
                    homResTraceMaxWidth cfgH ssH ≤ W + 1 ∧
                    ([] ∈ resConfigRun cfgG (ResConfigStep.resolve v iL iR :: ss) → [] ∈ homResRun cfgH ssH) :=
                fun {j} hj hjnd hcnot hsub => by
                  obtain ⟨ssH, hvH, hspH, hwH, hnilH⟩ :=
                    ih (cfgG ++ [cOut]) cfgH (idxMap ++ [idxMap.getD j 0])
                      (clauseSimInv_snoc_reuse hinv hj hcnot hsub hjnd) hv_tail hw_tail
                  exact ⟨ssH, hvH, hspH.trans (Nat.add_le_add_right htail_sp' 3), hwH,
                    by simpa [resConfigRun, hnextEq] using hnilH⟩
              cases hdrop : isTautology cOut with
              | true =>
                  obtain ⟨ssH, hvH, hspH, hwH, hnilH⟩ :=
                    ih (cfgG ++ [cOut]) cfgH (idxMap ++ [0]) (clauseSimInv_snoc_drop hinv hdrop) hv_tail hw_tail
                  exact ⟨ssH, hvH, hspH.trans (Nat.add_le_add_right htail_sp' 3), hwH,
                    by simpa [resConfigRun, hnextEq] using hnilH⟩
              | false =>
                  cases hfind : findClauseBySet cOut cfgG 0 with
                  | some j =>
                      obtain ⟨_, hjlt, hjset⟩ := findClauseBySet_some cOut cfgG 0 j hfind
                      simp only [Nat.sub_zero] at hjlt hjset
                      obtain ⟨ssH, hvH, hspH, hwH, hnilH⟩ := ih (cfgG ++ [cOut]) cfgH
                        (idxMap ++ [idxMap.getD j 0])
                        (clauseSimInv_snoc_dup isTautology_congr (fun h => h) hinv hjlt hjset hdrop)
                        hv_tail hw_tail
                      exact ⟨ssH, hvH, hspH.trans (Nat.add_le_add_right htail_sp' 3), hwH,
                        by simpa [resConfigRun, hnextEq] using hnilH⟩
                  | none =>
                      have hcnot := findClauseBySet_none cOut cfgG 0 hfind
                      cases hTL : isTautology cL with
                      | true =>
                          have hntR := not_both_taut_of_exactResolvent_not_taut hdrop hTL
                          have hspR := hinv.mapSpec iR hiR (hcR_eq ▸ hntR)
                          exact reuseStep hiR (hcR_eq ▸ hntR) hcnot fun l hl =>
                            exactResolvent_taut_left_sub hdrop hTL (hcR_eq ▸ hspR.2 hl)
                      | false =>
                          cases hTR : isTautology cR with
                          | true =>
                              have hspL := hinv.mapSpec iL hiL (hcL_eq ▸ hTL)
                              exact reuseStep hiL (hcL_eq ▸ hTL) hcnot fun l hl =>
                                exactResolvent_taut_right_sub hdrop hTR (hcL_eq ▸ hspL.2 hl)
                          | false =>
                              have hspL := hinv.mapSpec iL hiL (hcL_eq ▸ hTL)
                              have hspR := hinv.mapSpec iR hiR (hcR_eq ▸ hTR)
                              let jL := idxMap.getD iL 0; let jR := idxMap.getD iR 0
                              let dL := cfgH.getD jL []; let dR := cfgH.getD jR []
                              have hdL_sub : clauseSet dL ⊆ clauseSet cL := hcL_eq ▸ hspL.2
                              have hdR_sub : clauseSet dR ⊆ clauseSet cR := hcR_eq ▸ hspR.2
                              by_cases hvL : ⟨v, true⟩ ∉ dL
                              · exact reuseStep hiL (hcL_eq ▸ hTL) hcnot fun l hl => by
                                  have hl' := hdL_sub hl; rw [clauseSet, List.mem_toFinset] at hl' ⊢
                                  exact (mem_exactResolvent cL cR v l).mpr
                                    (Or.inl ⟨hl', fun heq => hvL (heq ▸ List.mem_toFinset.mp hl)⟩)
                              · by_cases hvR : ⟨v, false⟩ ∉ dR
                                · exact reuseStep hiR (hcR_eq ▸ hTR) hcnot fun l hl => by
                                    have hl' := hdR_sub hl; rw [clauseSet, List.mem_toFinset] at hl' ⊢
                                    exact (mem_exactResolvent cL cR v l).mpr
                                      (Or.inr ⟨hl', fun heq => hvR (heq ▸ List.mem_toFinset.mp hl)⟩)
                                · push Not at hvL hvR; let dOut := dedupLits (exactResolvent dL dR v)
                                  have hdOut_sub : clauseSet dOut ⊆ clauseSet cOut := by
                                    dsimp only [dOut, cOut]
                                    rw [clauseSet_dedupLits, clauseSet_exactResolvent, clauseSet_exactResolvent]
                                    exact Finset.union_subset_union
                                      (Finset.sdiff_subset_sdiff hdL_sub Subset.rfl)
                                      (Finset.sdiff_subset_sdiff hdR_sub Subset.rfl)
                                  have hdOut_nt : isTautology dOut = false :=
                                    isTautology_false_of_subset hdOut_sub hdrop
                                  have hdOut_w : clauseWidth dOut ≤ W := by
                                    rw [← card_clauseSet_eq_clauseWidth]
                                    exact (Finset.card_le_card hdOut_sub).trans
                                      (by rw [card_clauseSet_eq_clauseWidth]; exact hcOut_w)
                                  have hdL_nt : isTautology dL = false := by
                                    dsimp only [dL, jL]; rw [bbGetD_eq_getElem cfgH hspL.1 []]
                                    exact (hinv.allF _ (List.getElem_mem hspL.1)).1
                                  have hdR_nt : isTautology dR = false := by
                                    dsimp only [dR, jR]; rw [bbGetD_eq_getElem cfgH hspR.1 []]
                                    exact (hinv.allF _ (List.getElem_mem hspR.1)).1
                                  have hv_not : v ∉ clauseVarSet dOut := by
                                    dsimp only [dOut]
                                    rw [clauseVarSet_eq_image, clauseSet_dedupLits, ← clauseVarSet_eq_image]
                                    exact var_not_mem_exactResolvent hdL_nt hdR_nt hvL hvR
                                  let c1 : Clause n := ⟨v, true⟩ :: dOut; let c2 : Clause n := ⟨v, false⟩ :: dOut
                                  have hc1_nt := cons_not_taut (l := ⟨v, true⟩) hv_not hdOut_nt
                                  have hc2_nt := cons_not_taut (l := ⟨v, false⟩) hv_not hdOut_nt
                                  have hc1_w : clauseWidth c1 ≤ W + 1 :=
                                    (clauseWidth_cons_le _ dOut).trans (Nat.add_le_add_right hdOut_w 1)
                                  have hc2_w : clauseWidth c2 ≤ W + 1 :=
                                    (clauseWidth_cons_le _ dOut).trans (Nat.add_le_add_right hdOut_w 1)
                                  have hdL_c1 : clauseSet dL ⊆ clauseSet c1 := fun l hl => by
                                    rw [clauseSet, List.mem_toFinset] at hl ⊢
                                    by_cases hpe : l = ⟨v, true⟩
                                    · subst hpe; exact List.mem_cons_self
                                    · exact List.mem_cons_of_mem _ (mem_dedupLits.mpr
                                        ((mem_exactResolvent dL dR v l).mpr (Or.inl ⟨hl, hpe⟩)))
                                  have hdR_c2 : clauseSet dR ⊆ clauseSet c2 := fun l hl => by
                                    rw [clauseSet, List.mem_toFinset] at hl ⊢
                                    by_cases hpe : l = ⟨v, false⟩
                                    · subst hpe; exact List.mem_cons_self
                                    · exact List.mem_cons_of_mem _ (mem_dedupLits.mpr
                                        ((mem_exactResolvent dL dR v l).mpr (Or.inr ⟨hl, hpe⟩)))
                                  obtain ⟨hg_val, hg_run, hg_tr⟩ := homResolve_gadget_spec cnf cfgH c1 c2 dOut v
                                    hdOut_nt hv_not (by simp [c1, clauseSet]) (by simp [c2, clauseSet])
                                  let w1 : HomResStep n := .weaken jL c1; let w2 : HomResStep n := .weaken jR c2
                                  let suf : List (HomResStep n) :=
                                    [.homResolve v cfgH.length (cfgH.length + 1) dOut,
                                     .erase (List.range cfgH.length ++ [cfgH.length + 2])]
                                  let pref := [w1, w2] ++ suf
                                  have hw1_val : w1.isValid cnf cfgH = true := by
                                    dsimp only [w1, HomResStep.isValid]; rw [List.getElem?_eq_getElem hspL.1,
                                      show cfgH[jL]'hspL.1 = dL from (bbGetD_eq_getElem cfgH hspL.1 []).symm]
                                    exact decide_eq_true ⟨hc1_nt, hdL_c1⟩
                                  have hw2_val : w2.isValid cnf (cfgH ++ [c1]) = true := by
                                    dsimp only [w2, HomResStep.isValid]; rw [List.getElem?_append_left hspR.1,
                                      List.getElem?_eq_getElem hspR.1,
                                      show cfgH[jR]'hspR.1 = dR from (bbGetD_eq_getElem cfgH hspR.1 []).symm]
                                    exact decide_eq_true ⟨hc2_nt, hdR_c2⟩
                                  have hp_val : homResValid cnf cfgH pref = true := by
                                    rw [homResValid_append]; simp only [homResValid, homResRun, HomResStep.next, w1, w2,
                                      hw1_val, hw2_val, Bool.true_and]; exact hg_val
                                  have hp_run : homResRun cfgH pref = cfgH ++ [dOut] := by
                                    rw [homResRun_append]; exact hg_run
                                  obtain ⟨ssH, hvH, hspH, hwH, hnilH⟩ := ih (cfgG ++ [cOut]) (cfgH ++ [dOut])
                                    (idxMap ++ [cfgH.length])
                                    (clauseSimInv_snoc_fresh hinv hcnot hdrop ⟨hdOut_nt, hdOut_w⟩ hdOut_sub)
                                    hv_tail hw_tail
                                  have hsp1 := cfgResClauseSpace_snoc_le cfgH c1
                                  have hsp2 := cfgResClauseSpace_snoc_le (cfgH ++ [c1]) c2
                                  have hsp3 := cfgResClauseSpace_snoc_le ((cfgH ++ [c1]) ++ [c2]) dOut
                                  have hsp4 := cfgResClauseSpace_snoc_le cfgH dOut
                                  have hw1' := cfgMaxWidth_snoc_le cfgH c1 (hhead_w.trans (Nat.le_succ W)) hc1_w
                                  have hw2' := cfgMaxWidth_snoc_le (cfgH ++ [c1]) c2 hw1' hc2_w
                                  have hw3' := cfgMaxWidth_snoc_le ((cfgH ++ [c1]) ++ [c2]) dOut hw2'
                                    (hdOut_w.trans (Nat.le_succ W))
                                  have hw4' := cfgMaxWidth_snoc_le cfgH dOut (hhead_w.trans (Nat.le_succ W))
                                    (hdOut_w.trans (Nat.le_succ W))
                                  have hp_mem : ∀ m ∈ homResTrace cfgH pref, m = cfgH ∨ m = cfgH ++ [c1] ∨
                                      m = (cfgH ++ [c1]) ++ [c2] ∨ m = ((cfgH ++ [c1]) ++ [c2]) ++ [dOut] ∨
                                      m = cfgH ++ [dOut] := fun m hm => by
                                    rcases mem_homResTrace_append cfgH [w1, w2] suf hm with ha | hb
                                    · simp only [homResTrace, HomResStep.next, w1, w2, List.mem_cons,
                                        List.not_mem_nil, or_false] at ha
                                      rcases ha with h | h | h <;> simp only [h, true_or, or_true]
                                    · rw [show homResRun cfgH [w1, w2] = (cfgH ++ [c1]) ++ [c2] from rfl, hg_tr] at hb
                                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
                                      rcases hb with h | h | h <;> simp only [h, true_or, or_true]
                                  refine ⟨pref ++ ssH,
                                    (by rw [homResValid_append, hp_val, Bool.true_and, hp_run]; exact hvH),
                                    homResTraceClauseSpace_le _ _ _ (fun m hm => ?_),
                                    homResTraceMaxWidth_le _ _ _ (fun m hm => ?_),
                                    fun hnil => by
                                      rw [homResRun_append, hp_run]
                                      exact hnilH (by simpa [resConfigRun, hnextEq] using hnil)⟩
                                  · rcases mem_homResTrace_append cfgH pref ssH hm with h1 | h2
                                    · rcases hp_mem m h1 with rfl | rfl | rfl | rfl | rfl <;> omega
                                    · rw [hp_run] at h2
                                      exact (mem_le_foldl_max_nat cfgResClauseSpace h2 0).trans
                                        (hspH.trans (Nat.add_le_add_right htail_sp' 3))
                                  · rcases mem_homResTrace_append cfgH pref ssH hm with h1 | h2
                                    · rcases hp_mem m h1 with rfl | rfl | rfl | rfl | rfl
                                      exacts [hhead_w.trans (Nat.le_succ W), hw1', hw2', hw3', hw4']
                                    · rw [hp_run] at h2; exact (mem_le_foldl_max_nat cfgMaxWidth h2 0).trans hwH

/-! ## Section 3: Space-Preserving Reconstruction (`Claims 4.7–4.8` & `Lemma 4.6`) -/

private noncomputable def closureOf {N n r : Nat} {G : BipartiteGraph N n}
    (hr : 1 ≤ r) (hexp : IsNatBoundaryExpander G r 2) (V₀ : Finset (Fin n)) : Finset (Fin n) :=
  if h : V₀.card ≤ r / 2 then Classical.choose (lemma_4_4_closure hr hexp h) else V₀

private theorem closureOf_spec {N n r : Nat} {G : BipartiteGraph N n}
    (hr : 1 ≤ r) (hexp : IsNatBoundaryExpander G r 2) {V₀ : Finset (Fin n)}
    (hV₀ : V₀.card ≤ r / 2) :
    let V' := closureOf hr hexp V₀
    V₀ ⊆ V' ∧ (ker G V').card ≤ V₀.card ∧ IsInducedBoundaryExpander G V' (r / 2) 1 := by
  dsimp only [closureOf]
  split_ifs
  exact Classical.choose_spec (lemma_4_4_closure hr hexp hV₀)

/-- Simultaneous falsifiability of `D[G]` and `C` under some assignment `α : Assignment n`. -/
def SimFalsifiable {N n : Nat} (G : BipartiteGraph N n) (D : Clause N) (C : Clause n) : Prop :=
  ∃ α : Assignment n, D.eval (xorVarEval G α) = false ∧ C.eval α = false

private noncomputable def simFalsifiableBool {N n : Nat} (G : BipartiteGraph N n)
    (D : Clause N) (C : Clause n) : Bool := by
  classical
  exact decide (SimFalsifiable G D C)

private theorem simFalsifiableBool_eq_true {N n : Nat} (G : BipartiteGraph N n) (D : Clause N) (C : Clause n) :
    simFalsifiableBool G D C = true ↔ SimFalsifiable G D C := by
  classical
  simp [simFalsifiableBool]

private theorem clause_eval_false_of_subset {n : Nat} {c₀ c : Clause n}
    (hsub : clauseSet c₀ ⊆ clauseSet c) {α : Assignment n}
    (h : c.eval α = false) : c₀.eval α = false := by
  by_contra hT
  have hTt : c₀.eval α = true := by cases hv : c₀.eval α <;> simp_all
  obtain ⟨l, hl, hlev⟩ := (Clause.eval_eq_true_iff c₀ α).mp hTt
  have hc := (Clause.eval_eq_true_iff c α).mpr
    ⟨l, List.mem_toFinset.mp (hsub (List.mem_toFinset.mpr hl)), hlev⟩
  rw [hc] at h; cases h

private theorem clause_eval_update_of_not_mem {n : Nat} {c : Clause n} {y : Fin n}
    (hy : y ∉ clauseVarSet c) (α : Assignment n) (b : Bool) :
    c.eval (Function.update α y b) = c.eval α := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      have hy_l : l.var ≠ y := fun heq =>
        hy (mem_clauseVarSet_iff.mpr ⟨l, List.mem_cons_self, heq⟩)
      have hy_ls : y ∉ clauseVarSet ls := fun hmem => by
        obtain ⟨l', hl', heq⟩ := mem_clauseVarSet_iff.mp hmem
        exact hy (mem_clauseVarSet_iff.mpr ⟨l', List.mem_cons_of_mem _ hl', heq⟩)
      simp only [Clause.eval_cons, Lit.eval, Function.update_of_ne hy_l, ih hy_ls]

private theorem simFalsifiable_split_var {N n : Nat} {G : BipartiteGraph N n}
    {D : Clause N} {C : Clause n} (v : Fin n) :
    SimFalsifiable G D C ↔
      SimFalsifiable G D (⟨v, true⟩ :: C) ∨ SimFalsifiable G D (⟨v, false⟩ :: C) := by
  constructor
  · rintro ⟨α, hD, hC⟩; cases hv : α v
    · exact Or.inl ⟨α, hD, by simp [Clause.eval_cons, Lit.eval, hv, hC]⟩
    · exact Or.inr ⟨α, hD, by simp [Clause.eval_cons, Lit.eval, hv, hC]⟩
  · rintro (⟨α, hD, hC⟩ | ⟨α, hD, hC⟩) <;>
      exact ⟨α, hD, by simp only [Clause.eval_cons, Bool.or_eq_false_iff] at hC; exact hC.2⟩

private def allFullClauses {N : Nat} : List (Fin N) → List (Clause N)
  | [] => [[]]
  | u :: us => (allFullClauses us).map (⟨u, true⟩ :: ·) ++ (allFullClauses us).map (⟨u, false⟩ :: ·)

private theorem allFullClauses_length {N : Nat} (us : List (Fin N)) : (allFullClauses us).length = 2 ^ us.length := by
  induction us with
  | nil => rfl
  | cons u us ih =>
      simp only [allFullClauses, List.length_append, List.length_map, List.length_cons,
        ih, pow_succ]
      omega

private theorem allFullClauses_spec {N : Nat} {us : List (Fin N)} (hnd : us.Nodup)
    {D : Clause N} (hD : D ∈ allFullClauses us) :
    isTautology D = false ∧ clauseVarSet D = us.toFinset := by
  induction us generalizing D with
  | nil => simp only [allFullClauses, List.mem_singleton] at hD; subst hD; simp [isTautology, clauseVarSet]
  | cons u us ih =>
      obtain ⟨hu_not, hnd'⟩ := List.nodup_cons.mp hnd; simp only [allFullClauses, List.mem_append, List.mem_map] at hD
      rcases hD with ⟨D', hD', rfl⟩ | ⟨D', hD', rfl⟩ <;>
        obtain ⟨hnt', hvars'⟩ := ih hnd' hD' <;>
        have huD' : u ∉ clauseVarSet D' := by rw [hvars']; simpa using hu_not
      · refine ⟨cons_not_taut huD' hnt', ?_⟩; ext w; simp [mem_clauseVarSet_iff, ← hvars', eq_comm]
      · refine ⟨cons_not_taut huD' hnt', ?_⟩; ext w; simp [mem_clauseVarSet_iff, ← hvars', eq_comm]

private theorem exists_allFullClauses {N : Nat} {us : List (Fin N)} (hnd : us.Nodup)
    {D₀ : Clause N} (hnt : isTautology D₀ = false) (hvars : clauseVarSet D₀ = us.toFinset) :
    ∃ D ∈ allFullClauses us, clauseSet D = clauseSet D₀ := by
  induction us generalizing D₀ with
  | nil =>
      have hnil : D₀ = [] := by
        cases D₀ with
        | nil => rfl
        | cons l ls =>
            have : l.var ∈ clauseVarSet (l :: ls) :=
              mem_clauseVarSet_iff.mpr ⟨l, List.mem_cons_self, rfl⟩
            rw [hvars] at this; simp at this
      subst hnil; exact ⟨[], by simp [allFullClauses], rfl⟩
  | cons u us ih =>
      obtain ⟨hu_not, hnd'⟩ := List.nodup_cons.mp hnd
      let D₀' := D₀.filter fun l => decide (l.var ≠ u)
      have hnt' : isTautology D₀' = false := isTautology_false_of_subset
        (fun l hl => by rw [clauseSet, List.mem_toFinset] at hl ⊢; exact (List.mem_filter.mp hl).1) hnt
      have hvars' : clauseVarSet D₀' = us.toFinset := by
        ext w
        simp only [D₀', mem_clauseVarSet_iff, List.mem_filter, decide_eq_true_eq, List.mem_toFinset]
        constructor
        · rintro ⟨l, ⟨hl, hne⟩, rfl⟩
          have hw : l.var ∈ (u :: us).toFinset := by rw [← hvars]; exact mem_clauseVarSet_iff.mpr ⟨l, hl, rfl⟩
          simp only [List.mem_toFinset, List.mem_cons] at hw
          rcases hw with rfl | hmem
          · exact False.elim (hne rfl)
          · exact hmem
        · intro hw
          have hin : w ∈ clauseVarSet D₀ := by rw [hvars]; simp [hw]
          obtain ⟨l, hl, rfl⟩ := mem_clauseVarSet_iff.mp hin
          exact ⟨l, ⟨hl, fun heq => hu_not (heq ▸ hw)⟩, rfl⟩
      obtain ⟨D', hD'mem, hD'set⟩ := ih hnd' hnt' hvars'
      obtain ⟨⟨w, s⟩, hl0, hwu⟩ := mem_clauseVarSet_iff.mp (by rw [hvars]; simp : u ∈ clauseVarSet D₀)
      dsimp only at hwu; subst hwu
      have hother_not : ⟨w, !s⟩ ∉ D₀ := by
        intro hbad
        cases s
        · exact (isTautology_eq_false D₀).mp hnt w ⟨hbad, hl0⟩
        · exact (isTautology_eq_false D₀).mp hnt w ⟨hl0, hbad⟩
      have hmem_s :
          (if s then ⟨w, true⟩ :: D' else ⟨w, false⟩ :: D') ∈ allFullClauses (w :: us) := by
        cases s <;> simp [allFullClauses, hD'mem]
      refine ⟨_, hmem_s, ?_⟩
      have hDset_lit : clauseSet (if s then ⟨w, true⟩ :: D' else ⟨w, false⟩ :: D') =
          insert ⟨w, s⟩ (clauseSet D') := by cases s <;> simp [clauseSet, List.toFinset_cons]
      rw [hDset_lit, hD'set]
      ext l
      simp only [clauseSet, Finset.mem_insert, List.mem_toFinset, D₀']
      constructor
      · rintro (rfl | hl)
        · exact hl0
        · exact (List.mem_filter.mp hl).1
      · intro hl
        by_cases hlv : l.var = w
        · left
          rcases l with ⟨lv, ls⟩; dsimp only at hlv; subst hlv
          by_cases hls : ls = s
          · subst hls; rfl
          · exfalso; apply hother_not; cases ls <;> cases s <;> simp_all
        · right; exact List.mem_filter.mpr ⟨hl, decide_eq_true hlv⟩

private noncomputable def invClauses {N n r : Nat} {G : BipartiteGraph N n}
    (hr : 1 ≤ r) (hexp : IsNatBoundaryExpander G r 2) (C : Clause n) : List (Clause N) :=
  (allFullClauses (ker G (closureOf hr hexp (clauseVarSet C))).toList).filter
    fun D => simFalsifiableBool G D C

private theorem mem_invClauses_iff {N n r : Nat} {G : BipartiteGraph N n}
    (hr : 1 ≤ r) (hexp : IsNatBoundaryExpander G r 2) (C : Clause n) (D : Clause N) :
    D ∈ invClauses hr hexp C ↔
      D ∈ allFullClauses (ker G (closureOf hr hexp (clauseVarSet C))).toList ∧
      SimFalsifiable G D C := by
  simp only [invClauses, List.mem_filter, simFalsifiableBool_eq_true]

private theorem invClauses_length_le {N n r : Nat} {G : BipartiteGraph N n}
    (hr : 1 ≤ r) (hexp : IsNatBoundaryExpander G r 2) {C : Clause n}
    (hCw : clauseWidth C ≤ r / 2) :
    (invClauses hr hexp C).length ≤ 2 ^ clauseWidth C := by
  have hker := (closureOf_spec hr hexp ((card_clauseVarSet_le_width C).trans hCw)).2.1
  calc (invClauses hr hexp C).length
      ≤ (allFullClauses (ker G (closureOf hr hexp (clauseVarSet C))).toList).length :=
        List.length_filter_le _ _
    _ = 2 ^ (ker G (closureOf hr hexp (clauseVarSet C))).toList.length := allFullClauses_length _
    _ = 2 ^ (ker G (closureOf hr hexp (clauseVarSet C))).card := by rw [Finset.length_toList]
    _ ≤ 2 ^ clauseWidth C := Nat.pow_le_pow_right (by omega) (hker.trans (card_clauseVarSet_le_width C))

private theorem parityCNF_vars_subset {n : Nat} {vars : List (Fin n)} {target : Bool}
    {c : Clause n} (hc : c ∈ parityCNF vars target) :
    vars.toFinset ⊆ clauseVarSet c := by
  induction vars generalizing target c with
  | nil => cases target with | false => simp [parityCNF] at hc | true => simp
  | cons v vs ih =>
      simp only [parityCNF, List.mem_append, List.mem_map] at hc
      rcases hc with ⟨c₀, hc₀, rfl⟩ | ⟨c₀, hc₀, rfl⟩ <;> intro w hw <;>
        simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hw <;>
        rcases hw with rfl | hmem
      · exact mem_clauseVarSet_iff.mpr ⟨_, List.mem_cons_self, rfl⟩
      · obtain ⟨l, hl, rfl⟩ := mem_clauseVarSet_iff.mp (ih hc₀ (List.mem_toFinset.mpr hmem))
        exact mem_clauseVarSet_iff.mpr ⟨l, List.mem_cons_of_mem _ hl, rfl⟩
      · exact mem_clauseVarSet_iff.mpr ⟨_, List.mem_cons_self, rfl⟩
      · obtain ⟨l, hl, rfl⟩ := mem_clauseVarSet_iff.mp (ih hc₀ (List.mem_toFinset.mpr hmem))
        exact mem_clauseVarSet_iff.mpr ⟨l, List.mem_cons_of_mem _ hl, rfl⟩

private theorem xorifyClause_vars_cover {N n : Nat} {G : BipartiteGraph N n}
    (A : Clause N) {c : Clause n} (hc : c ∈ xorifyClause G A) :
    ∀ l ∈ A, G l.var ⊆ clauseVarSet c := by
  induction A generalizing c with
  | nil => intro _ hl; cases hl
  | cons l ls ih =>
      simp only [xorifyClause, combineCNFs, List.mem_filter, List.mem_flatMap, List.mem_map] at hc
      rcases hc with ⟨⟨c₁, hc₁, c₂, hc₂, rfl⟩, _⟩
      intro l' hl' v hv
      rcases List.mem_cons.mp hl' with rfl | hl_mem
      · obtain ⟨lt, hlt, rfl⟩ := mem_clauseVarSet_iff.mp
          (parityCNF_vars_subset hc₁ (List.mem_toFinset.mpr ((mem_nbrList G l'.var v).mpr hv)))
        exact mem_clauseVarSet_iff.mpr ⟨lt, mem_dedupLits.mpr (List.mem_append_left c₂ hlt), rfl⟩
      · obtain ⟨lt, hlt, rfl⟩ := mem_clauseVarSet_iff.mp (ih hc₂ l' hl_mem hv)
        exact mem_clauseVarSet_iff.mpr ⟨lt, mem_dedupLits.mpr (List.mem_append_right c₁ hlt), rfl⟩

private theorem invClauses_axiom_sub {N n r : Nat} {G : BipartiteGraph N n}
    (hr : 1 ≤ r) (hexp : IsNatBoundaryExpander G r 2) {A : Clause N}
    {c : Clause n} (hc : c ∈ xorifyClause G A) (hcw : clauseWidth c ≤ r / 2)
    {D : Clause N} (hD : D ∈ invClauses hr hexp c) :
    clauseSet A ⊆ clauseSet D := by
  obtain ⟨hDmem, α, hDα, hcα⟩ := (mem_invClauses_iff hr hexp c D).mp hD
  obtain ⟨_, hDvars⟩ := allFullClauses_spec (Finset.nodup_toList _) hDmem; rw [toList_toFinset] at hDvars
  have hVsub := (closureOf_spec hr hexp ((card_clauseVarSet_le_width c).trans hcw)).1; intro ⟨u, s⟩ hlA
  rw [clauseSet, List.mem_toFinset] at hlA ⊢
  have huD : u ∈ clauseVarSet D :=
    hDvars ▸ mem_ker_iff.mpr ((xorifyClause_vars_cover A hc ⟨u, s⟩ hlA).trans hVsub)
  by_contra hnot
  have hother : ⟨u, !s⟩ ∈ D := by
    obtain ⟨⟨w, s'⟩, hlD, hwu⟩ := mem_clauseVarSet_iff.mp huD; dsimp only at hwu; subst hwu
    by_cases hss : s' = s
    · subst hss; exact False.elim (hnot hlD)
    · have : s' = !s := by cases s <;> cases s' <;> simp_all
      exact this ▸ hlD
  have hev_neg : (⟨u, !s⟩ : Lit N).eval (xorVarEval G α) = false := by
    cases h : (⟨u, !s⟩ : Lit N).eval (xorVarEval G α); · rfl
    rw [(Clause.eval_eq_true_iff D _).mpr ⟨_, hother, h⟩] at hDα; cases hDα
  have hev_pos : (⟨u, s⟩ : Lit N).eval (xorVarEval G α) = true := by
    cases s <;> cases hval : xorVarEval G α u <;> simp_all [Lit.eval]
  have hCtrue : (xorifyClause G A).eval α = true := by
    rw [xorifyClause_eval]; exact (Clause.eval_eq_true_iff A _).mpr ⟨⟨u, s⟩, hlA, hev_pos⟩
  have hctrue := (CNF.eval_eq_true_iff (xorifyClause G A) α).mp hCtrue c hc; rw [hctrue] at hcα; cases hcα

private inductive HomTree {N : Nat} (base : List (Clause N)) : Clause N → Nat → Type
  | leaf {c b : Clause N} (hb : b ∈ base) (hsub : clauseSet b ⊆ clauseSet c)
      (hnt : isTautology c = false) : HomTree base c 0
  | weaken {c d : Clause N} {k : Nat} (hsub : clauseSet c ⊆ clauseSet d)
      (hnt : isTautology d = false) (t : HomTree base c k) : HomTree base d (k + 1)
  | resolve {c cL cR : Clause N} {v : Fin N} {kL kR : Nat}
      (hnt : isTautology c = false) (hv : v ∉ clauseVarSet c)
      (hL : clauseSet cL = insert ⟨v, true⟩ (clauseSet c))
      (hR : clauseSet cR = insert ⟨v, false⟩ (clauseSet c))
      (tL : HomTree base cL kL) (tR : HomTree base cR kR) : HomTree base c (max kL kR + 1)

private def HomTree.maxWidth {N : Nat} {base : List (Clause N)} : ∀ {c : Clause N} {k : Nat}, HomTree base c k → Nat
  | c, _, .leaf _ _ _ => clauseWidth c
  | d, _, .weaken _ _ t => max (clauseWidth d) t.maxWidth
  | c, _, .resolve _ _ _ _ tL tR => max (clauseWidth c) (max tL.maxWidth tR.maxWidth)

private theorem HomTree.root_width_le {N : Nat} {base : List (Clause N)}
    {c : Clause N} {k : Nat} (t : HomTree base c k) : clauseWidth c ≤ t.maxWidth := by
  cases t with
  | leaf => exact le_rfl
  | weaken => exact le_max_left _ _
  | resolve => exact le_max_left _ _

private theorem homTree_compile {N : Nat} (F : CNF N) {base : List (Clause N)}
    {c : Clause N} {k : Nat} (t : HomTree base c k) (cfg : List (Clause N))
    (hBase : ∀ b ∈ base, ∃ i < cfg.length, clauseSet (cfg.getD i []) = clauseSet b) :
    ∃ ss : List (HomResStep N),
      homResValid F cfg ss = true ∧
      homResRun cfg ss = cfg ++ [c] ∧
      (∀ m ∈ homResTrace cfg ss,
        cfgResClauseSpace m ≤ cfgResClauseSpace cfg + k + 2 ∧
        cfgMaxWidth m ≤ max (cfgMaxWidth cfg) t.maxWidth) := by
  induction t generalizing cfg with
  | @leaf c b hb hsub hnt =>
      obtain ⟨idx, hidx, hset⟩ := hBase b hb; let st : HomResStep N := .weaken idx c
      refine ⟨[st], ?_, rfl, fun m hm => ?_⟩
      · simp only [homResValid, Bool.and_true, st, HomResStep.isValid]
        rw [List.getElem?_eq_getElem hidx]; rw [bbGetD_eq_getElem cfg hidx []] at hset
        exact decide_eq_true ⟨hnt, fun l hl => hsub ((Finset.ext_iff.mp hset l).mp hl)⟩
      · simp only [homResTrace, st, HomResStep.next, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact ⟨by omega, le_max_left _ _⟩
        · exact ⟨(cfgResClauseSpace_snoc_le cfg c).trans (by omega),
            cfgMaxWidth_snoc_le cfg c (le_max_left _ _) (le_max_right _ _)⟩
  | @weaken c d k' hsub hnt t' ih =>
      obtain ⟨ss1, hv1, hr1, hm1⟩ := ih cfg hBase; let L := cfg.length; let w1 : HomResStep N := .weaken L d
      let keep := List.range L ++ (List.range 1).map (· + (L + 1))
      let er1 : HomResStep N := .erase keep; obtain ⟨her_val, her_next⟩ := erase_drop_mid_spec F cfg [d] c
      have hw1_val : w1.isValid F (cfg ++ [c]) = true := by
        dsimp only [w1, HomResStep.isValid]; rw [List.getElem?_append_right (le_refl L)]; simp [L, hnt, hsub]
      have hsuf_val : homResValid F (cfg ++ [c]) [w1, er1] = true := by
        simp only [homResValid, HomResStep.next, w1, er1, Bool.and_true, hw1_val]; exact her_val
      have hsuf_run : homResRun (cfg ++ [c]) [w1, er1] = cfg ++ [d] := by
        dsimp only [homResRun, HomResStep.next, w1, er1]; exact her_next
      refine ⟨ss1 ++ [w1, er1], by rw [homResValid_append, hv1, Bool.true_and, hr1]; exact hsuf_val,
        by rw [homResRun_append, hr1]; exact hsuf_run, fun m hm => ?_⟩
      rcases mem_homResTrace_append cfg ss1 [w1, er1] hm with h1 | h2
      · obtain ⟨hsp, hmw⟩ := hm1 m h1
        exact ⟨by omega, hmw.trans (max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _)))⟩
      · rw [hr1] at h2; dsimp only [homResTrace, HomResStep.next, w1, er1] at h2
        rw [show List.map (fun i => (cfg ++ [c] ++ [d]).getD i []) keep = cfg ++ [d] from her_next] at h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        have hcw : clauseWidth c ≤ max (cfgMaxWidth cfg) (max (clauseWidth d) t'.maxWidth) :=
          t'.root_width_le.trans ((le_max_right _ _).trans (le_max_right _ _))
        have hdw : clauseWidth d ≤ max (cfgMaxWidth cfg) (max (clauseWidth d) t'.maxWidth) :=
          (le_max_left _ _).trans (le_max_right _ _)
        have hcfgw : cfgMaxWidth cfg ≤ max (cfgMaxWidth cfg) (max (clauseWidth d) t'.maxWidth) :=
          le_max_left _ _
        have hcs1 := cfgResClauseSpace_snoc_le cfg c; have hcs2 := cfgResClauseSpace_snoc_le (cfg ++ [c]) d
        have hcs3 := cfgResClauseSpace_snoc_le cfg d
        rcases h2 with rfl | rfl | rfl
        · exact ⟨by omega, cfgMaxWidth_snoc_le cfg c hcfgw hcw⟩
        · exact ⟨by omega, cfgMaxWidth_snoc_le (cfg ++ [c]) d (cfgMaxWidth_snoc_le cfg c hcfgw hcw) hdw⟩
        · exact ⟨by omega, cfgMaxWidth_snoc_le cfg d hcfgw hdw⟩
  | @resolve c cL cR v kL kR hnt hv hL hR tL tR ihL ihR =>
      obtain ⟨ssL, hvL, hrL, hmL⟩ := ihL cfg hBase
      have hBaseL : ∀ b ∈ base, ∃ i < (cfg ++ [cL]).length,
          clauseSet ((cfg ++ [cL]).getD i []) = clauseSet b := fun b hb => by
        obtain ⟨i, hi, hset⟩ := hBase b hb
        exact ⟨i, Nat.lt_trans hi (by simp), by rwa [bbGetD_append_left cfg [cL] hi]⟩
      obtain ⟨ssR, hvR, hrR, hmR⟩ := ihR (cfg ++ [cL]) hBaseL
      obtain ⟨hsuf_val, hsuf_run, hsuf_tr⟩ := homResolve_gadget_spec F cfg cL cR c v hnt hv hL hR
      let suf : List (HomResStep N) :=
        [.homResolve v cfg.length (cfg.length + 1) c, .erase (List.range cfg.length ++ [cfg.length + 2])]
      refine ⟨ssL ++ ssR ++ suf,
        by simp only [homResValid_append, homResRun_append, hvL, hrL, hvR, hrR, Bool.true_and]; exact hsuf_val,
        by rw [homResRun_append, homResRun_append, hrL, hrR]; exact hsuf_run,
        fun m hm => ?_⟩
      have hW_cfg : cfgMaxWidth cfg ≤ max (cfgMaxWidth cfg) (max (clauseWidth c) (max tL.maxWidth tR.maxWidth)) :=
        le_max_left _ _
      have hW_c : clauseWidth c ≤ max (cfgMaxWidth cfg) (max (clauseWidth c) (max tL.maxWidth tR.maxWidth)) :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hW_L : tL.maxWidth ≤ max (cfgMaxWidth cfg) (max (clauseWidth c) (max tL.maxWidth tR.maxWidth)) :=
        (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have hW_R : tR.maxWidth ≤ max (cfgMaxWidth cfg) (max (clauseWidth c) (max tL.maxWidth tR.maxWidth)) :=
        (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have hcs_L := cfgResClauseSpace_snoc_le cfg cL
      have hmw_L := cfgMaxWidth_snoc_le cfg cL hW_cfg (tL.root_width_le.trans hW_L)
      rcases mem_homResTrace_append cfg (ssL ++ ssR) suf hm with h12 | h3
      · rcases mem_homResTrace_append cfg ssL ssR h12 with h1 | h2
        · obtain ⟨hsp, hmw⟩ := hmL m h1; exact ⟨by omega, hmw.trans (max_le hW_cfg hW_L)⟩
        · rw [hrL] at h2; obtain ⟨hsp, hmw⟩ := hmR m h2; exact ⟨by omega, hmw.trans (max_le hmw_L hW_R)⟩
      · rw [homResRun_append, hrL, hrR, hsuf_tr] at h3; simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
        have hmw_R := cfgMaxWidth_snoc_le (cfg ++ [cL]) cR hmw_L (tR.root_width_le.trans hW_R)
        have hcs_R := cfgResClauseSpace_snoc_le (cfg ++ [cL]) cR
        have hcs_c := cfgResClauseSpace_snoc_le ((cfg ++ [cL]) ++ [cR]) c; have hcs_e := cfgResClauseSpace_snoc_le cfg c
        rcases h3 with rfl | rfl | rfl
        · exact ⟨by omega, hmw_R⟩
        · exact ⟨by omega, cfgMaxWidth_snoc_le ((cfg ++ [cL]) ++ [cR]) c hmw_R hW_c⟩
        · exact ⟨by omega, cfgMaxWidth_snoc_le cfg c hW_cfg hW_c⟩

private theorem peel_inverse_tree {N n r : Nat} {G : BipartiteGraph N n}
    (hr : 1 ≤ r) (hexp : IsNatBoundaryExpander G r 2)
    {C : Clause n} (hCw : clauseWidth C ≤ r / 2)
    {V_B : Finset (Fin n)} (hVB : V_B.card ≤ r / 2)
    (base : List (Clause N))
    (hbase_cov : ∀ D₀ : Clause N, isTautology D₀ = false →
      clauseVarSet D₀ = ker G (closureOf hr hexp V_B) →
      SimFalsifiable G D₀ C → ∃ b ∈ base, clauseSet b = clauseSet D₀)
    {D : Clause N} (hD : D ∈ invClauses hr hexp C) :
    ∃ k ≤ V_B.card + 1, ∃ t : HomTree base D k,
      t.maxWidth ≤ max (clauseWidth C) V_B.card := by
  let V_C := closureOf hr hexp (clauseVarSet C)
  have hVC := closureOf_spec hr hexp ((card_clauseVarSet_le_width C).trans hCw)
  have hVB_spec := closureOf_spec hr hexp hVB
  let K_C := ker G V_C; let K_B := ker G (closureOf hr hexp V_B); let U' := K_B \ K_C
  have hU'_card : U'.card ≤ r / 2 := (Finset.card_le_card Finset.sdiff_subset).trans (hVB_spec.2.1.trans hVB)
  obtain ⟨xs, ys, hxs_nd, _, _, hxs_mem, hys_notV, hys_edge, hys_prior⟩ :=
    peeling_lemma_induced hVC.2.2 disjoint_sdiff_self_left hU'_card
  let K_pref : Nat → Finset (Fin N) := fun pos => (K_C ∩ K_B) ∪ (xs.take pos).toFinset
  have hK_sub : ∀ pos, K_pref pos ⊆ K_B := fun pos u hu => by
    rcases Finset.mem_union.mp hu with h1 | h2
    · exact (Finset.mem_inter.mp h1).2
    · exact (Finset.mem_sdiff.mp ((hxs_mem u).mp (List.mem_of_mem_take (List.mem_toFinset.mp h2)))).1
  have hK_end : K_pref xs.length = K_B := by
    ext u; simp only [K_pref, List.take_length, Finset.mem_union, Finset.mem_inter,
      List.mem_toFinset, hxs_mem, Finset.mem_sdiff]; tauto
  suffices hstep : ∀ (step pos : Nat), pos + step = xs.length → ∀ (D_cur : Clause N),
      isTautology D_cur = false → clauseVarSet D_cur = K_pref pos → SimFalsifiable G D_cur C →
      ∃ k ≤ step, ∃ t : HomTree base D_cur k, t.maxWidth ≤ V_B.card by
    obtain ⟨hDmem, hDsim⟩ := (mem_invClauses_iff hr hexp C D).mp hD
    obtain ⟨hDnt, hDvars⟩ := allFullClauses_spec (Finset.nodup_toList _) hDmem; rw [toList_toFinset] at hDvars
    let D₀ := D.filter fun l => decide (l.var ∈ K_C ∩ K_B)
    have hD₀_sub : clauseSet D₀ ⊆ clauseSet D := fun l hl => by
      rw [clauseSet, List.mem_toFinset] at hl ⊢; exact (List.mem_filter.mp hl).1
    have hD₀_nt := isTautology_false_of_subset hD₀_sub hDnt
    have hD₀_vars : clauseVarSet D₀ = K_pref 0 := by
      ext u; simp only [K_pref, List.take_zero, List.toFinset_nil, Finset.union_empty, D₀,
        mem_clauseVarSet_iff, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨l, ⟨_, hlu⟩, rfl⟩; exact hlu
      · intro hu
        obtain ⟨l, hl, rfl⟩ := mem_clauseVarSet_iff.mp (hDvars ▸ (Finset.mem_inter.mp hu).1 : u ∈ clauseVarSet D)
        exact ⟨l, ⟨hl, hu⟩, rfl⟩
    obtain ⟨α, hDa, hCa⟩ := hDsim
    obtain ⟨k, _, t0, hw0⟩ := hstep xs.length 0 (Nat.zero_add _) D₀ hD₀_nt hD₀_vars
      ⟨α, clause_eval_false_of_subset hD₀_sub hDa, hCa⟩
    have hxs_le : xs.length ≤ V_B.card := by
      calc xs.length = U'.card := by
            rw [← List.toFinset_card_of_nodup hxs_nd]; congr 1; ext x; exact List.mem_toFinset.trans (hxs_mem x)
        _ ≤ K_B.card := Finset.card_le_card Finset.sdiff_subset
        _ ≤ V_B.card := hVB_spec.2.1
    have hDw : clauseWidth D ≤ clauseWidth C := by
      rw [← card_clauseVarSet_eq_width_of_not_taut hDnt, hDvars]; exact hVC.2.1.trans (card_clauseVarSet_le_width C)
    exact ⟨k + 1, by omega, HomTree.weaken hD₀_sub hDnt t0,
      max_le (hDw.trans (le_max_left _ _)) (hw0.trans (le_max_right _ _))⟩
  intro step
  induction step with
  | zero =>
      intro pos hpos D_cur hnt hvars hsim
      have hpe : pos = xs.length := by omega
      subst hpe; rw [hK_end] at hvars; obtain ⟨b, hb, hset⟩ := hbase_cov D_cur hnt hvars hsim
      refine ⟨0, le_refl 0, HomTree.leaf hb (le_of_eq hset) hnt, ?_⟩
      change clauseWidth D_cur ≤ V_B.card; rw [← card_clauseVarSet_eq_width_of_not_taut hnt, hvars]; exact hVB_spec.2.1
  | succ step ih =>
      intro pos hpos D_cur hnt hvars hsim
      have hpos_lt : pos < xs.length := by omega
      have hpos_y : pos < ys.length := by omega
      let u := xs[pos]; let y := ys[pos]
      have hu_not_K : u ∉ K_pref pos := fun hu => by
        rcases Finset.mem_union.mp hu with h1 | h2
        · exact (Finset.mem_sdiff.mp ((hxs_mem u).mp (List.getElem_mem hpos_lt))).2 (Finset.mem_inter.mp h1).1
        · obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp h2)
          simp only [List.length_take] at hj; have hj_lt : j < pos := lt_of_lt_of_le hj (Nat.min_le_left _ _)
          have hget : xs[j]'(lt_trans hj_lt hpos_lt) = u := by simpa [List.getElem_take] using hj_eq
          have := hxs_nd.getElem_inj.mp hget; omega
      have hu_not_D : u ∉ clauseVarSet D_cur := hvars ▸ hu_not_K
      have hK_step : K_pref (pos + 1) = insert u (K_pref pos) := by
        ext w; simp only [K_pref, List.take_add_one, List.getElem?_eq_getElem hpos_lt, Option.toList_some,
          List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_union,
          Finset.mem_insert, Finset.mem_singleton, u]; tauto
      have hy_C : y ∉ clauseVarSet C := fun hy => hys_notV y (List.getElem_mem hpos_y) (hVC.1 hy)
      have hy_K : ∀ w ∈ K_pref pos, y ∉ G w := fun w hw => by
        rcases Finset.mem_union.mp hw with h1 | h2
        · exact fun hbad => hys_notV y (List.getElem_mem hpos_y) (mem_ker_iff.mp (Finset.mem_inter.mp h1).1 hbad)
        · obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp h2)
          simp only [List.length_take] at hj; have hj_lt : j < pos := lt_of_lt_of_le hj (Nat.min_le_left _ _)
          have hget : xs[j]'(lt_trans hj_lt hpos_lt) = w := by simpa [List.getElem_take] using hj_eq
          rw [← hget]; exact hys_prior pos j hj_lt hpos_y (lt_trans hj_lt hpos_lt)
      obtain ⟨α, hDa, hCa⟩ := hsim; let α' : Assignment n := Function.update α y (!α y)
      have hCa' : C.eval α' = false := (clause_eval_update_of_not_mem hy_C α (!α y)).trans hCa
      have hDa' : D_cur.eval (xorVarEval G α') = false := by
        simp only [Clause.eval, List.any_eq_false] at hDa ⊢; intro l hl
        have hny := hy_K l.var (hvars ▸ mem_clauseVarSet_iff.mpr ⟨l, hl, rfl⟩)
        have hxor : xorVarEval G α' l.var = _ := (xorVarEval_flip G α y l.var).trans (ite_eq_right hny)
        simpa [Lit.eval, hxor] using hDa l hl
      have hflip_u : xorVarEval G α' u = !xorVarEval G α u :=
        (xorVarEval_flip G α y u).trans (ite_eq_left (hys_edge pos hpos_lt hpos_y))
      let cL : Clause N := ⟨u, true⟩ :: D_cur; let cR : Clause N := ⟨u, false⟩ :: D_cur
      have hsimL : SimFalsifiable G cL C := by
        cases hxu : xorVarEval G α u
        · exact ⟨α, by simp [cL, Clause.eval_cons, Lit.eval, hxu, hDa], hCa⟩
        · exact ⟨α', by simp [cL, Clause.eval_cons, Lit.eval, hflip_u, hxu, hDa'], hCa'⟩
      have hsimR : SimFalsifiable G cR C := by
        cases hxu : xorVarEval G α u
        · exact ⟨α', by simp [cR, Clause.eval_cons, Lit.eval, hflip_u, hxu, hDa'], hCa'⟩
        · exact ⟨α, by simp [cR, Clause.eval_cons, Lit.eval, hxu, hDa], hCa⟩
      have hvLR : ∀ b, clauseVarSet (⟨u, b⟩ :: D_cur) = K_pref (pos + 1) := fun b => by
        rw [hK_step, ← hvars]; ext w; simp [mem_clauseVarSet_iff, eq_comm]
      obtain ⟨kL, hkL, tL, hwL⟩ := ih (pos + 1) (by omega) cL (cons_not_taut hu_not_D hnt) (hvLR true) hsimL
      obtain ⟨kR, hkR, tR, hwR⟩ := ih (pos + 1) (by omega) cR (cons_not_taut hu_not_D hnt) (hvLR false) hsimR
      have hDw : clauseWidth D_cur ≤ V_B.card := by
        rw [← card_clauseVarSet_eq_width_of_not_taut hnt, hvars]
        exact (Finset.card_le_card (hK_sub pos)).trans hVB_spec.2.1
      exact ⟨max kL kR + 1, by omega, HomTree.resolve hnt hu_not_D List.toFinset_cons List.toFinset_cons tL tR,
        max_le hDw (max_le hwL hwR)⟩

private theorem derive_homTrees_list {N : Nat} (F : CNF N) {base : List (Clause N)}
    {W D : Nat} (targets cfgF : List (Clause N))
    (hBase : ∀ b ∈ base, ∃ i < cfgF.length, clauseSet (cfgF.getD i []) = clauseSet b)
    (hT : ∀ d ∈ targets, ∃ k ≤ D, ∃ t : HomTree base d k, t.maxWidth ≤ W) :
    ∃ ss : List (HomResStep N),
      homResValid F cfgF ss = true ∧ homResRun cfgF ss = cfgF ++ targets ∧
      (∀ m ∈ homResTrace cfgF ss,
        cfgResClauseSpace m ≤ cfgResClauseSpace (cfgF ++ targets) + D + 2 ∧
        cfgMaxWidth m ≤ max (cfgMaxWidth cfgF) W) := by
  induction targets generalizing cfgF with
  | nil =>
      refine ⟨[], rfl, by simp [homResRun], fun m hm => ?_⟩
      rw [homResTrace, List.mem_singleton] at hm; subst hm; exact ⟨by simp; omega, le_max_left _ _⟩
  | cons d ds ih =>
      obtain ⟨k, hk, t, hw⟩ := hT d List.mem_cons_self; obtain ⟨ss1, hv1, hr1, hm1⟩ := homTree_compile F t cfgF hBase
      have hBase1 : ∀ b ∈ base, ∃ i < (cfgF ++ [d]).length,
          clauseSet ((cfgF ++ [d]).getD i []) = clauseSet b := fun b hb => by
        obtain ⟨i, hi, hset⟩ := hBase b hb
        exact ⟨i, Nat.lt_trans hi (by simp), by rwa [bbGetD_append_left cfgF [d] hi]⟩
      obtain ⟨ss2, hv2, hr2, hm2⟩ := ih (cfgF ++ [d]) hBase1 fun x hx => hT x (List.mem_cons_of_mem _ hx)
      have hassoc : (cfgF ++ [d]) ++ ds = cfgF ++ d :: ds := by simp
      have hsub_sp : cfgResClauseSpace cfgF ≤ cfgResClauseSpace (cfgF ++ d :: ds) :=
        cfgResClauseSpace_le_of_subset fun x hx => List.mem_append_left _ hx
      refine ⟨ss1 ++ ss2, by rw [homResValid_append, hv1, Bool.true_and, hr1]; exact hv2,
        by rw [homResRun_append, hr1, hr2, hassoc], fun m hm => ?_⟩
      rcases mem_homResTrace_append cfgF ss1 ss2 hm with h1 | h2
      · obtain ⟨hsp, hmw⟩ := hm1 m h1
        exact ⟨by omega, hmw.trans (max_le (le_max_left _ _) (hw.trans (le_max_right _ _)))⟩
      · rw [hr1] at h2; obtain ⟨hsp, hmw⟩ := hm2 m h2; rw [hassoc] at hsp
        have hmw1 := cfgMaxWidth_snoc_le cfgF d (le_max_left _ _) (t.root_width_le.trans (hw.trans (le_max_right _ _)))
        exact ⟨hsp, hmw.trans (max_le hmw1 (le_max_right _ _))⟩

/-- **Lemma 4.6 (`lem:HardnessCondensingLemma`):** Given an `(r, 2)`-boundary expander `G` with
`1 ≤ r`, any homogeneous refutation `π` of `xorifyCNF F G` with width `w ≤ r / 2` translates
into a homogeneous refutation `π'` of `F` with `π'.maxWidth ≤ π.maxWidth` and
`π'.clauseSpace ≤ 2 ^ π.maxWidth * π.clauseSpace + π.maxWidth + 3`. -/
theorem lemma_4_6_reconstruction {N n r : Nat} (F : CNF N) {G : BipartiteGraph N n}
    (hr : 1 ≤ r) (hexp : IsNatBoundaryExpander G r 2)
    (π : HomResProof (xorifyCNF F G)) (hw : π.maxWidth ≤ r / 2) :
    ∃ π' : HomResProof F,
      π'.maxWidth ≤ π.maxWidth ∧
      π'.clauseSpace ≤ 2 ^ π.maxWidth * π.clauseSpace + π.maxWidth + 3 := by
  classical
  let W := π.maxWidth
  have inv_bound : ∀ (cs : List (Clause n)) (cfgF : List (Clause N)),
      (∀ c ∈ cs, clauseWidth c ≤ W) →
      (∀ s ∈ (cfgF.map clauseSet).toFinset, ∃ c ∈ cs, ∃ d ∈ invClauses hr hexp c, clauseSet d = s) →
      cfgResClauseSpace cfgF ≤ 2 ^ W * cfgResClauseSpace cs := fun cs cfgF hcsW hsurj => by
    let invUnion : Finset (Finset (Lit N)) :=
      (cs.map clauseSet).toFinset.biUnion fun s =>
        match cs.find? (fun c => decide (clauseSet c = s)) with
        | none => ∅
        | some c => ((invClauses hr hexp c).map clauseSet).toFinset
    have hsub : (cfgF.map clauseSet).toFinset ⊆ invUnion := fun s hs => by
      obtain ⟨c, hc, d, hd, rfl⟩ := hsurj s hs; rw [Finset.mem_biUnion]
      refine ⟨clauseSet c, List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩), ?_⟩
      rcases hfind : cs.find? (fun x => decide (clauseSet x = clauseSet c)) with _ | c'
      · exact False.elim (by have := List.find?_eq_none.mp hfind c hc; simp at this)
      · have hfc : clauseSet c' = clauseSet c := by simpa using List.find?_some hfind
        have hd_in : d ∈ invClauses hr hexp c' := by
          have : clauseVarSet c' = clauseVarSet c := by rw [clauseVarSet_eq_image, clauseVarSet_eq_image, hfc]
          rw [mem_invClauses_iff] at hd ⊢; obtain ⟨α, hDa, hca⟩ := hd.2
          exact ⟨this ▸ hd.1, α, hDa, clause_eval_false_of_subset (le_of_eq hfc) hca⟩
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨d, hd_in, rfl⟩)
    refine (Finset.card_le_card hsub).trans
      ((Finset.card_biUnion_le_card_mul _ _ (2 ^ W) fun s _ => ?_).trans (Nat.mul_comm _ _).le)
    cases hfind : cs.find? (fun c => decide (clauseSet c = s)) with
    | none => simp
    | some c =>
        have hcm := List.mem_of_find?_eq_some hfind
        exact (List.toFinset_card_le _).trans ((List.length_map _).trans_le ((invClauses_length_le hr hexp
          ((hcsW c hcm).trans hw)).trans (Nat.pow_le_pow_right (by omega) (hcsW c hcm))))
  let Inv : List (Clause n) → List (Clause N) → Prop := fun cfgG cfgF =>
    (∀ c ∈ cfgG, isTautology c = false ∧ clauseWidth c ≤ W) ∧
    (∀ d ∈ cfgF, isTautology d = false ∧ clauseWidth d ≤ W) ∧
    (∀ s ∈ (cfgF.map clauseSet).toFinset, ∃ c ∈ cfgG, ∃ d ∈ invClauses hr hexp c, clauseSet d = s) ∧
    (∀ c ∈ cfgG, ∀ d ∈ invClauses hr hexp c, ∃ i < cfgF.length, clauseSet (cfgF.getD i []) = clauseSet d)
  suffices hgen : ∀ (ss : List (HomResStep n)) (cfgG : List (Clause n)) (cfgF : List (Clause N)),
      Inv cfgG cfgF → homResValid (xorifyCNF F G) cfgG ss = true → homResTraceMaxWidth cfgG ss ≤ W →
      ∃ ssF : List (HomResStep N), homResValid F cfgF ssF = true ∧
        homResTraceClauseSpace cfgF ssF ≤ 2 ^ W * homResTraceClauseSpace cfgG ss + W + 3 ∧
        homResTraceMaxWidth cfgF ssF ≤ W ∧ ([] ∈ homResRun cfgG ss → [] ∈ homResRun cfgF ssF) by
    obtain ⟨ssF, hvF, hspF, hwF, hnilF⟩ := hgen π.steps [] []
      ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by simp at h), (fun _ h => by cases h)⟩
      π.valid (le_refl W)
    exact ⟨⟨ssF, hvF, hnilF π.derives_nil⟩, hwF, hspF⟩
  intro ss
  induction ss with
  | nil =>
      intro cfgG cfgF ⟨hGW, hFW, hFsurj, hFcov⟩ _ _
      have hsp := inv_bound cfgG cfgF (fun c hc => (hGW c hc).2) hFsurj
      refine ⟨[], rfl, (by simp only [homResTraceClauseSpace, homResTrace, List.foldl_cons,
        List.foldl_nil, Nat.zero_max]; omega), (by simp only [homResTraceMaxWidth, homResTrace,
        List.foldl_cons, List.foldl_nil, Nat.zero_max]; exact cfgMaxWidth_le_of_all cfgF W fun d hd =>
        (hFW d hd).2), fun hnil => ?_⟩
      have hker0 : ker G (closureOf hr hexp (clauseVarSet ([] : Clause n))) = ∅ := by
        have hc := (closureOf_spec hr hexp (by simp [clauseVarSet] : (clauseVarSet ([] : Clause n)).card ≤ r / 2)).2.1
        simp only [clauseVarSet, List.map_nil, List.toFinset_nil, Finset.card_empty] at hc
        exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
      obtain ⟨i, hi, hset⟩ := hFcov [] hnil [] ((mem_invClauses_iff hr hexp [] []).mpr
        ⟨by rw [hker0]; simp [allFullClauses], ⟨fun _ => false, rfl, rfl⟩⟩)
      have hdnil : cfgF.getD i [] = [] := by
        by_contra hne; rcases List.exists_mem_of_ne_nil _ hne with ⟨l, hl⟩
        have : l ∈ clauseSet (cfgF.getD i []) := List.mem_toFinset.mpr hl; rw [hset] at this; simp [clauseSet] at this
      dsimp only [homResRun]; rw [← hdnil, bbGetD_eq_getElem cfgF hi []]; exact List.getElem_mem hi
  | cons s ss ih =>
      intro cfgG cfgF ⟨hGW, hFW, hFsurj, hFcov⟩ hv hmw; simp only [homResValid, Bool.and_eq_true] at hv
      have hhead_sp : cfgResClauseSpace cfgF ≤ 2 ^ W * homResTraceClauseSpace cfgG (s :: ss) :=
        (inv_bound cfgG cfgF (fun c hc => (hGW c hc).2) hFsurj).trans
          (Nat.mul_le_mul_left _ (mem_le_foldl_max_nat cfgResClauseSpace List.mem_cons_self 0))
      have htail_sp := homResTraceClauseSpace_le (s.next cfgG) ss (homResTraceClauseSpace cfgG (s :: ss))
        fun m hm => mem_le_foldl_max_nat cfgResClauseSpace (List.mem_cons_of_mem _ hm) 0
      have hhead_w : cfgMaxWidth cfgF ≤ W := cfgMaxWidth_le_of_all cfgF W fun d hd => (hFW d hd).2
      have htail_w : homResTraceMaxWidth (s.next cfgG) ss ≤ W :=
        (homResTraceMaxWidth_le (s.next cfgG) ss _ fun m hm =>
          mem_le_foldl_max_nat cfgMaxWidth (List.mem_cons_of_mem _ hm) 0).trans hmw
      have hnext_w : cfgMaxWidth (s.next cfgG) ≤ W := (mem_le_foldl_max_nat cfgMaxWidth
        (List.mem_cons_of_mem _ (by cases ss <;> exact List.mem_cons_self)) 0).trans hmw
      have hnext_sp : cfgResClauseSpace (s.next cfgG) ≤ homResTraceClauseSpace cfgG (s :: ss) :=
        mem_le_foldl_max_nat cfgResClauseSpace (List.mem_cons_of_mem _ (by cases ss <;> exact List.mem_cons_self)) 0
      have inv_width_ok : ∀ c : Clause n, clauseWidth c ≤ W →
          ∀ d ∈ invClauses hr hexp c, isTautology d = false ∧ clauseWidth d ≤ W := fun c hcw d hd => by
        obtain ⟨hdm, _⟩ := (mem_invClauses_iff hr hexp c d).mp hd
        obtain ⟨hd_nt, hd_vars⟩ := allFullClauses_spec (Finset.nodup_toList _) hdm; rw [toList_toFinset] at hd_vars
        have hker := (closureOf_spec hr hexp ((card_clauseVarSet_le_width c).trans (hcw.trans hw))).2.1
        refine ⟨hd_nt, ?_⟩
        rw [← card_clauseVarSet_eq_width_of_not_taut hd_nt, hd_vars]
        exact hker.trans ((card_clauseVarSet_le_width c).trans hcw)
      have snoc_step : ∀ (c : Clause n) (hnext : s.next cfgG = cfgG ++ [c])
          (hc_nt : isTautology c = false) (hc_w : clauseWidth c ≤ W) (pref : List (HomResStep N))
          (hp_val : homResValid F cfgF pref = true)
          (hp_run : homResRun cfgF pref = cfgF ++ invClauses hr hexp c)
          (hp_tr : ∀ m ∈ homResTrace cfgF pref,
            cfgResClauseSpace m ≤ cfgResClauseSpace (cfgF ++ invClauses hr hexp c) + W + 3 ∧ cfgMaxWidth m ≤ W),
          ∃ ssF : List (HomResStep N), homResValid F cfgF ssF = true ∧
            homResTraceClauseSpace cfgF ssF ≤ 2 ^ W * homResTraceClauseSpace cfgG (s :: ss) + W + 3 ∧
            homResTraceMaxWidth cfgF ssF ≤ W ∧ ([] ∈ homResRun cfgG (s :: ss) → [] ∈ homResRun cfgF ssF) := by
        intro c hnext hc_nt hc_w pref hp_val hp_run hp_tr; rw [hnext] at hv htail_w hnext_sp htail_sp
        let cfgG' := cfgG ++ [c]; let cfgF' := cfgF ++ invClauses hr hexp c
        have hGW' : ∀ x ∈ cfgG', isTautology x = false ∧ clauseWidth x ≤ W := fun x hx => by
          rcases List.mem_append.mp hx with h1 | h2
          · exact hGW x h1
          · rw [List.mem_singleton] at h2; subst h2; exact ⟨hc_nt, hc_w⟩
        have hFW' : ∀ d ∈ cfgF', isTautology d = false ∧ clauseWidth d ≤ W := fun d hd => by
          rcases List.mem_append.mp hd with h1 | h2
          · exact hFW d h1
          · exact inv_width_ok c hc_w d h2
        have hFsurj' : ∀ u ∈ (cfgF'.map clauseSet).toFinset,
            ∃ x ∈ cfgG', ∃ d ∈ invClauses hr hexp x, clauseSet d = u := fun u hu => by
          simp only [cfgF', List.map_append, List.toFinset_append, Finset.mem_union,
            List.mem_toFinset, List.mem_map] at hu
          rcases hu with hu1 | ⟨d, hd, rfl⟩
          · obtain ⟨x, hx, d, hd, heq⟩ := hFsurj u (List.mem_toFinset.mpr (List.mem_map.mpr hu1))
            exact ⟨x, List.mem_append_left _ hx, d, hd, heq⟩
          · exact ⟨c, by simp [cfgG'], d, hd, rfl⟩
        have hFcov' : ∀ x ∈ cfgG', ∀ d ∈ invClauses hr hexp x,
            ∃ i < cfgF'.length, clauseSet (cfgF'.getD i []) = clauseSet d := fun x hx d hd => by
          rcases List.mem_append.mp hx with h1 | h2
          · obtain ⟨i, hi, hset⟩ := hFcov x h1 d hd
            exact ⟨i, Nat.lt_of_lt_of_le hi (by simp [cfgF']), by rwa [bbGetD_append_left cfgF _ hi]⟩
          · rw [List.mem_singleton] at h2; subst h2; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hd
            refine ⟨cfgF.length + k, by simp [cfgF', hk], ?_⟩
            rw [bbGetD_eq_getElem cfgF' (by simp [cfgF', hk]) [], List.getElem_append_right (by omega)]; simp
        have hsp_gt := inv_bound cfgG' cfgF' (fun x hx => (hGW' x hx).2) hFsurj'
        obtain ⟨ssF, hvF, hspF, hwF, hnilF⟩ :=
          ih cfgG' cfgF' ⟨hGW', hFW', hFsurj', hFcov'⟩ hv.2 htail_w
        refine ⟨pref ++ ssF, by rw [homResValid_append, hp_val, Bool.true_and, hp_run]; exact hvF,
          homResTraceClauseSpace_le _ _ _ (fun m hm => by
            rcases mem_homResTrace_append cfgF pref ssF hm with h1 | h2
            · exact (hp_tr m h1).1.trans (Nat.add_le_add_right
                (Nat.add_le_add_right (hsp_gt.trans (Nat.mul_le_mul_left _ hnext_sp)) _) _)
            · rw [hp_run] at h2; exact (mem_le_foldl_max_nat cfgResClauseSpace h2 0).trans (hspF.trans
                (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ htail_sp) _) _))),
          homResTraceMaxWidth_le _ _ _ (fun m hm => by
            rcases mem_homResTrace_append cfgF pref ssF hm with h1 | h2
            · exact (hp_tr m h1).2
            · rw [hp_run] at h2; exact (mem_le_foldl_max_nat cfgMaxWidth h2 0).trans hwF),
          fun hnil => by rw [homResRun_append, hp_run]; exact hnilF (by simpa [homResRun, hnext] using hnil)⟩
      have deriveFromBase : ∀ (c cRef : Clause n) (hcw : clauseWidth c ≤ W)
          (hcRw : clauseWidth cRef ≤ W) (base : List (Clause N))
          (hBase : ∀ x ∈ base, ∃ i < cfgF.length, clauseSet (cfgF.getD i []) = clauseSet x)
          (hcov : ∀ D₀ : Clause N, isTautology D₀ = false →
            clauseVarSet D₀ = ker G (closureOf hr hexp (clauseVarSet cRef)) →
            SimFalsifiable G D₀ c → ∃ d ∈ base, clauseSet d = clauseSet D₀),
          ∃ pref : List (HomResStep N), homResValid F cfgF pref = true ∧
            homResRun cfgF pref = cfgF ++ invClauses hr hexp c ∧
            ∀ m ∈ homResTrace cfgF pref,
              cfgResClauseSpace m ≤ cfgResClauseSpace (cfgF ++ invClauses hr hexp c) + W + 3 ∧
              cfgMaxWidth m ≤ W := by
        intro c cRef hcw hcRw base hBase hcov
        have hT : ∀ d ∈ invClauses hr hexp c, ∃ k ≤ W + 1, ∃ t : HomTree base d k, t.maxWidth ≤ W := fun d hd => by
          obtain ⟨k, hk, t, htw⟩ := peel_inverse_tree hr hexp (hcw.trans hw)
            ((card_clauseVarSet_le_width cRef).trans (hcRw.trans hw)) base hcov hd
          exact ⟨k, hk.trans (Nat.add_le_add_right ((card_clauseVarSet_le_width cRef).trans hcRw) 1),
            t, htw.trans (max_le hcw ((card_clauseVarSet_le_width cRef).trans hcRw))⟩
        obtain ⟨pref, hp_val, hp_run, hp_tr⟩ := derive_homTrees_list F (invClauses hr hexp c) cfgF hBase hT
        exact ⟨pref, hp_val, hp_run, fun m hm =>
          ⟨(hp_tr m hm).1.trans (by omega), (hp_tr m hm).2.trans (max_le hhead_w le_rfl)⟩⟩
      cases s with
      | erase keep =>
          let cfgG' := (HomResStep.erase keep).next cfgG; have hval_er := hv.1
          simp only [HomResStep.isValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hval_er
          have hGW' : ∀ c ∈ cfgG', isTautology c = false ∧ clauseWidth c ≤ W := fun c hc => by
            simp only [cfgG', HomResStep.next, List.mem_map] at hc; rcases hc with ⟨i, hi, rfl⟩
            have hilt := hval_er.2 i hi; rw [bbGetD_eq_getElem cfgG hilt []]; exact hGW _ (List.getElem_mem hilt)
          let keepF := (List.range cfgF.length).filter fun j =>
            decide (∃ c ∈ cfgG', ∃ d ∈ invClauses hr hexp c, clauseSet d = clauseSet (cfgF.getD j []))
          let stF : HomResStep N := .erase keepF; let cfgF' := stF.next cfgF
          have hstF : stF.isValid F cfgF = true := by
            simp only [stF, HomResStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
            exact ⟨List.Nodup.filter _ List.nodup_range, fun j hj => List.mem_range.mp (List.mem_filter.mp hj).1⟩
          have hFW' : ∀ d ∈ cfgF', isTautology d = false ∧ clauseWidth d ≤ W := fun d hd => by
            simp only [cfgF', stF, HomResStep.next, List.mem_map] at hd; rcases hd with ⟨j, hj, rfl⟩
            have hjlt := List.mem_range.mp (List.mem_filter.mp hj).1
            rw [bbGetD_eq_getElem cfgF hjlt []]; exact hFW _ (List.getElem_mem hjlt)
          have hFsurj' : ∀ s ∈ (cfgF'.map clauseSet).toFinset,
              ∃ c ∈ cfgG', ∃ d ∈ invClauses hr hexp c, clauseSet d = s := fun s hs => by
            rw [List.mem_toFinset, List.mem_map] at hs; rcases hs with ⟨d', hd', rfl⟩
            simp only [cfgF', stF, HomResStep.next, List.mem_map] at hd'; rcases hd' with ⟨j, hj, rfl⟩
            exact of_decide_eq_true (List.mem_filter.mp hj).2
          have hFcov' : ∀ c ∈ cfgG', ∀ d ∈ invClauses hr hexp c,
              ∃ j < cfgF'.length, clauseSet (cfgF'.getD j []) = clauseSet d := fun c hc d hd => by
            have hcG : c ∈ cfgG := by
              simp only [cfgG', HomResStep.next, List.mem_map] at hc; rcases hc with ⟨i, hi, rfl⟩
              have hilt := hval_er.2 i hi; rw [bbGetD_eq_getElem cfgG hilt []]; exact List.getElem_mem hilt
            obtain ⟨j, hj, hset⟩ := hFcov c hcG d hd
            obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp (show j ∈ keepF from List.mem_filter.mpr
              ⟨List.mem_range.mpr hj, decide_eq_true ⟨c, hc, d, hd, hset.symm⟩⟩)
            refine ⟨k, by simp [cfgF', stF, HomResStep.next, hk], ?_⟩
            rw [bbGetD_eq_getElem cfgF' (by simp [cfgF', stF, HomResStep.next, hk]) []]
            simp only [cfgF', stF, HomResStep.next, List.getElem_map, hkeq, hset]
          obtain ⟨ssF, hvF, hspF, hwF, hnilF⟩ := ih cfgG' cfgF' ⟨hGW', hFW', hFsurj', hFcov'⟩ hv.2 htail_w
          refine ⟨stF :: ssF, by simpa [homResValid, hstF, cfgF'] using hvF,
            homResTraceClauseSpace_le _ _ _ (fun m hm => by
              rcases List.mem_cons.mp hm with rfl | hm'
              · omega
              · exact (mem_le_foldl_max_nat cfgResClauseSpace hm' 0).trans (hspF.trans
                  (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ htail_sp) _) _))),
            homResTraceMaxWidth_le _ _ _ (fun m hm => by
              rcases List.mem_cons.mp hm with rfl | hm'
              · exact hhead_w
              · exact (mem_le_foldl_max_nat cfgMaxWidth hm' 0).trans hwF),
            by simpa [homResRun, cfgG', cfgF'] using hnilF⟩
      | axiomClause c =>
          have hc_val := of_decide_eq_true hv.1; obtain ⟨A₀, hAF, hcA⟩ := List.mem_flatMap.mp hc_val.1
          have hcw : clauseWidth c ≤ W := (clauseWidth_le_cfgMaxWidth (by simp : c ∈ cfgG ++ [c])).trans hnext_w
          let targets := invClauses hr hexp c
          cases htgt : targets with
          | nil =>
              exact snoc_step c rfl hc_val.2 hcw [] rfl (by simp [homResRun, targets, htgt]) fun m hm => by
                rw [homResTrace, List.mem_singleton] at hm; subst hm; refine ⟨Nat.le_add_right_of_le
                  (Nat.le_add_right_of_le (cfgResClauseSpace_le_of_subset fun _ => List.mem_append_left _)), hhead_w⟩
          | cons d₀ ds =>
              have hd₀_in : d₀ ∈ invClauses hr hexp c := by show d₀ ∈ targets; rw [htgt]; exact List.mem_cons_self
              have hsub0 := invClauses_axiom_sub hr hexp hcA (hcw.trans hw) hd₀_in
              have hA_nt : isTautology A₀ = false := by
                obtain ⟨_, α, _, hcα⟩ := (mem_invClauses_iff hr hexp c d₀).mp hd₀_in
                rw [← Bool.not_eq_true]; intro hTA; rw [(CNF.eval_eq_true_iff _ α).mp
                  (by rw [xorifyClause_eval]; exact eval_eq_true_of_isTautology hTA _) c hcA] at hcα; cases hcα
              have hA_w : clauseWidth A₀ ≤ W := by
                rw [← card_clauseSet_eq_clauseWidth]; refine (Finset.card_le_card hsub0).trans ?_
                rw [card_clauseSet_eq_clauseWidth]; exact (inv_width_ok c hcw d₀ hd₀_in).2
              let stAx : HomResStep N := .axiomClause A₀
              have hstAx : stAx.isValid F cfgF = true := decide_eq_true ⟨hAF, hA_nt⟩
              have hBase : ∀ b ∈ [A₀], ∃ i < (cfgF ++ [A₀]).length,
                  clauseSet ((cfgF ++ [A₀]).getD i []) = clauseSet b := fun b hb => by
                rw [List.mem_singleton.mp hb]
                exact ⟨cfgF.length, by simp, congrArg _ (bbGetD_append_self cfgF A₀ [] [])⟩
              have hT : ∀ d ∈ targets, ∃ k ≤ 0, ∃ t : HomTree [A₀] d k, t.maxWidth ≤ W := fun d hd =>
                ⟨0, le_refl 0, HomTree.leaf List.mem_cons_self (invClauses_axiom_sub hr hexp hcA (hcw.trans hw) hd)
                  (inv_width_ok c hcw d hd).1, (inv_width_ok c hcw d hd).2⟩
              obtain ⟨ssL, hvL, hrL, hmL⟩ := derive_homTrees_list F targets (cfgF ++ [A₀]) hBase hT
              let stEr : HomResStep N :=
                .erase (List.range cfgF.length ++ (List.range targets.length).map (· + (cfgF.length + 1)))
              obtain ⟨hstEr, hrunEr⟩ := erase_drop_mid_spec F cfgF targets A₀; let pref := [stAx] ++ ssL ++ [stEr]
              have hp_val : homResValid F cfgF pref = true := by
                rw [homResValid_append, homResValid_append, homResRun_append]
                dsimp only [pref, homResValid, homResRun, HomResStep.next, stAx]
                rw [hstAx, Bool.true_and, Bool.and_true, hvL, Bool.true_and, hrL]; exact hstEr
              have hp_run : homResRun cfgF pref = cfgF ++ targets := by
                rw [homResRun_append, homResRun_append]
                dsimp only [pref, homResRun, HomResStep.next, stAx]; rw [hrL]; exact hrunEr
              have hcs_ax : cfgResClauseSpace ((cfgF ++ [A₀]) ++ targets) ≤
                  cfgResClauseSpace (cfgF ++ invClauses hr hexp c) + 1 := by
                dsimp only [cfgResClauseSpace]
                have hseteq : (((cfgF ++ [A₀]) ++ targets).map clauseSet).toFinset =
                    insert (clauseSet A₀) ((cfgF ++ targets).map clauseSet).toFinset := by
                  ext s; simp only [List.map_append, List.map_cons, List.map_nil, List.toFinset_append,
                    List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_union,
                    Finset.mem_singleton, Finset.mem_insert]; tauto
                rw [hseteq]; exact Finset.card_insert_le _ _
              have hmw_ax := cfgMaxWidth_snoc_le cfgF A₀ hhead_w hA_w
              refine snoc_step c rfl hc_val.2 hcw pref hp_val hp_run fun m hm => ?_
              rcases mem_homResTrace_append cfgF ([stAx] ++ ssL) [stEr] hm with h12 | h3
              · rcases mem_homResTrace_append cfgF [stAx] ssL h12 with h1 | h2
                · simp only [homResTrace, stAx, HomResStep.next, List.mem_cons, List.not_mem_nil, or_false] at h1
                  have hsub_t := cfgResClauseSpace_le_of_subset (cfg₁ := cfgF)
                    fun x hx => List.mem_append_left (invClauses hr hexp c) hx
                  rcases h1 with rfl | rfl
                  · exact ⟨by omega, hhead_w⟩
                  · exact ⟨(cfgResClauseSpace_snoc_le cfgF A₀).trans (by omega), hmw_ax⟩
                · dsimp only [homResRun, HomResStep.next, stAx] at h2
                  obtain ⟨hsp, hmw⟩ := hmL m h2; exact ⟨by omega, hmw.trans (max_le hmw_ax le_rfl)⟩
              · rw [homResRun_append, show homResRun cfgF [stAx] = cfgF ++ [A₀] from rfl, hrL] at h3
                dsimp only [homResTrace] at h3
                rw [show stEr.next ((cfgF ++ [A₀]) ++ targets) = cfgF ++ invClauses hr hexp c from hrunEr] at h3
                simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
                rcases h3 with rfl | rfl
                · exact ⟨by omega, cfgMaxWidth_le_of_all _ W fun x hx => by
                    rcases List.mem_append.mp hx with hx1 | hx2
                    · exact (clauseWidth_le_cfgMaxWidth hx1).trans hmw_ax
                    · exact (inv_width_ok c hcw x hx2).2⟩
                · exact ⟨by omega, cfgMaxWidth_le_of_all _ W fun x hx => by
                    rcases List.mem_append.mp hx with hx1 | hx2
                    · exact (hFW x hx1).2
                    · exact (inv_width_ok c hcw x hx2).2⟩
      | weaken idx c =>
          have hval := hv.1; dsimp only [HomResStep.isValid] at hval
          cases hget : cfgG[idx]? with
          | none => simp [hget] at hval
          | some b =>
              simp only [hget] at hval; obtain ⟨hc_nt, hsub⟩ := of_decide_eq_true hval
              have hb_mem := List.mem_of_getElem? hget
              have hcw : clauseWidth c ≤ W := (clauseWidth_le_cfgMaxWidth (by simp : c ∈ cfgG ++ [c])).trans hnext_w
              obtain ⟨pref, hp_val, hp_run, hp_tr⟩ := deriveFromBase c b hcw (hGW b hb_mem).2
                (invClauses hr hexp b) (fun x hx => hFcov b hb_mem x hx) fun D₀ hntD hvarsD ⟨α, hDa, hca⟩ => by
                  obtain ⟨d, hdm, hdset⟩ := exists_allFullClauses (Finset.nodup_toList _) hntD
                    (hvarsD.trans (toList_toFinset _).symm)
                  exact ⟨d, (mem_invClauses_iff hr hexp b d).mpr ⟨hdm, α,
                    clause_eval_false_of_subset (le_of_eq hdset) hDa, clause_eval_false_of_subset hsub hca⟩, hdset⟩
              exact snoc_step c rfl hc_nt hcw pref hp_val hp_run hp_tr
      | homResolve v iL iR c =>
          have hval := hv.1; dsimp only [HomResStep.isValid] at hval
          cases hL : cfgG[iL]? with
          | none => simp [hL] at hval
          | some cL =>
              cases hR : cfgG[iR]? with
              | none => simp [hL, hR] at hval
              | some cR =>
                  simp only [hL, hR] at hval; obtain ⟨hc_nt, _, hLset, hRset⟩ := of_decide_eq_true hval
                  have hcL_mem := List.mem_of_getElem? hL; have hcR_mem := List.mem_of_getElem? hR
                  have hcw : clauseWidth c ≤ W := (clauseWidth_le_cfgMaxWidth (by simp : c ∈ cfgG ++ [c])).trans hnext_w
                  have hVeq : clauseVarSet cR = clauseVarSet cL := by
                    rw [clauseVarSet_eq_image, clauseVarSet_eq_image, hLset, hRset]; ext w; simp [Finset.mem_image]
                  obtain ⟨pref, hp_val, hp_run, hp_tr⟩ := deriveFromBase c cL hcw (hGW cL hcL_mem).2
                    (invClauses hr hexp cL ++ invClauses hr hexp cR)
                    (fun x hx => by
                      rcases List.mem_append.mp hx with h1 | h2
                      · exact hFcov cL hcL_mem x h1
                      · exact hFcov cR hcR_mem x h2)
                    fun D₀ hntD hvarsD hsim => by
                      obtain ⟨d, hdm, hdset⟩ := exists_allFullClauses (Finset.nodup_toList _) hntD
                        (hvarsD.trans (toList_toFinset _).symm)
                      have hsim_d : SimFalsifiable G d c := by
                        obtain ⟨α, hDa, hca⟩ := hsim; exact ⟨α, clause_eval_false_of_subset (le_of_eq hdset) hDa, hca⟩
                      have hLsub : clauseSet cL ⊆ clauseSet (⟨v, true⟩ :: c) :=
                        (hLset.trans List.toFinset_cons.symm).le
                      have hRsub : clauseSet cR ⊆ clauseSet (⟨v, false⟩ :: c) :=
                        (hRset.trans List.toFinset_cons.symm).le
                      rcases (simFalsifiable_split_var v).mp hsim_d with ⟨α, hDa, hca⟩ | ⟨α, hDa, hca⟩
                      · exact ⟨d, List.mem_append_left _ ((mem_invClauses_iff hr hexp cL d).mpr
                          ⟨hdm, α, hDa, clause_eval_false_of_subset hLsub hca⟩), hdset⟩
                      · exact ⟨d, List.mem_append_right _ ((mem_invClauses_iff hr hexp cR d).mpr
                          ⟨hVeq ▸ hdm, α, hDa, clause_eval_false_of_subset hRsub hca⟩), hdset⟩
                  exact snoc_step c rfl hc_nt hcw pref hp_val hp_run hp_tr

/-! ## Section 4: Hardness Condensation Lemma (`Lemma 4.1`) -/

private def mapLit {N n : Nat} (hN : N ≤ n) (l : Lit N) : Lit n :=
  ⟨Fin.castLE hN l.var, l.sign⟩

private def mapClause {N n : Nat} (hN : N ≤ n) (C : Clause N) : Clause n :=
  C.map (mapLit hN)

private theorem clauseSet_mapClause {N n : Nat} (hN : N ≤ n) (C : Clause N) :
    clauseSet (mapClause hN C) = (clauseSet C).image (mapLit hN) := by
  ext lt; simp [mapClause, clauseSet]

private theorem clauseWidth_mapClause_le {N n : Nat} (hN : N ≤ n) (C : Clause N) :
    clauseWidth (mapClause hN C) ≤ clauseWidth C := by
  rw [← card_clauseSet_eq_clauseWidth, ← card_clauseSet_eq_clauseWidth, clauseSet_mapClause]; exact Finset.card_image_le

private theorem isTautology_mapClause {N n : Nat} (hN : N ≤ n) (C : Clause N) :
    isTautology (mapClause hN C) = isTautology C := by
  cases h1 : isTautology (mapClause hN C) <;> cases h2 : isTautology C
  · rfl
  · obtain ⟨v, ht, hf⟩ := (isTautology_eq_true_iff C).mp h2
    have hm := (isTautology_eq_true_iff (mapClause hN C)).mpr
      ⟨Fin.castLE hN v, List.mem_map.mpr ⟨_, ht, rfl⟩, List.mem_map.mpr ⟨_, hf, rfl⟩⟩
    rw [h1] at hm; cases hm
  · obtain ⟨v, ht, hf⟩ := (isTautology_eq_true_iff (mapClause hN C)).mp h1
    obtain ⟨⟨w1, t1⟩, hl₁, hlt⟩ := List.mem_map.mp ht; obtain ⟨⟨w2, t2⟩, hl₂, hlf⟩ := List.mem_map.mp hf
    have hv12 : w1 = w2 := Fin.ext ((congrArg (fun x : Lit n => x.var.val) hlt).trans
      (congrArg (fun x : Lit n => x.var.val) hlf).symm)
    have hs1 : t1 = true := congrArg Lit.sign hlt; have hs2 : t2 = false := congrArg Lit.sign hlf
    subst hv12 hs1 hs2; have hcm := (isTautology_eq_true_iff C).mpr ⟨w1, hl₁, hl₂⟩; rw [h2] at hcm; cases hcm
  · rfl

private theorem isTautology_mapClause_congr {N n : Nat} (hN : N ≤ n) {c₁ c₂ : Clause N}
    (h : clauseSet c₁ = clauseSet c₂) :
    clauseSet (mapClause hN c₁) = clauseSet (mapClause hN c₂) := by
  rw [clauseSet_mapClause, clauseSet_mapClause, h]

private theorem mapClause_subset {N n : Nat} (hN : N ≤ n) {c₁ c₂ : Clause N} (h : clauseSet c₁ ⊆ clauseSet c₂) :
    clauseSet (mapClause hN c₁) ⊆ clauseSet (mapClause hN c₂) := by
  rw [clauseSet_mapClause, clauseSet_mapClause]; exact Finset.image_subset_image h

private theorem xorifyClause_matching_nonempty {N n : Nat} (hN : N ≤ n) {C : Clause N} (hnt : isTautology C = false) :
    ∃ c : Clause n, c ∈ xorifyClause (matchingBipartiteGraph hN) C := by
  let α₀ := falsifyClauseWith C (fun _ => false)
  let α : Assignment n := fun v => if hv : v.val < N then α₀ ⟨v.val, hv⟩ else false
  have hxor : ∀ u : Fin N, xorVarEval (matchingBipartiteGraph hN) α u = α₀ u := fun u => by
    have hnbr : nbrList (matchingBipartiteGraph hN) u = [Fin.castLE hN u] :=
      nodup_eq_singleton_of_mem_iff (nodup_nbrList _ u) fun v => by
        simp [mem_nbrList, matchingBipartiteGraph]
    simp [xorVarEval, hnbr, α]
  have hC : C.eval (xorVarEval (matchingBipartiteGraph hN) α) = false := by
    have heq : ∀ D : Clause N, D.eval (xorVarEval (matchingBipartiteGraph hN) α) = D.eval α₀ := fun D => by
      induction D with
      | nil => rfl
      | cons l ls ih => simp [Clause.eval_cons, Lit.eval, hxor, ih]
    rw [heq]; exact eval_falsifyClauseWith hnt _
  have hcF : (xorifyClause (matchingBipartiteGraph hN) C).eval α = false := by rw [xorifyClause_eval, hC]
  by_contra hnone
  have hcT : (xorifyClause (matchingBipartiteGraph hN) C).eval α = true :=
    (CNF.eval_eq_true_iff _ α).mpr fun c hc => False.elim (hnone ⟨c, hc⟩)
  rw [hcF] at hcT; cases hcT

/-- **Matching Width Lift (`Case 2` of `Lemma 4.1`):** Any width-`w` refutation of `F : CNF N`
lifts cleanly along the singleton matching `matchingBipartiteGraph hN` to a width-`≤ w`
refutation of `xorifyCNF F (matchingBipartiteGraph hN)`. -/
theorem matching_width_lift {N n : Nat} (hN : N ≤ n) (F : CNF N)
    (π₀ : ResConfigProof F) :
    ∃ π : ResConfigProof (xorifyCNF F (matchingBipartiteGraph hN)),
      π.maxWidth ≤ π₀.maxWidth := by
  let G := matchingBipartiteGraph hN; let W := π₀.maxWidth
  suffices hgen : ∀ (ss : List (ResConfigStep N)) (cfgF : List (Clause N)) (cfgG : List (Clause n))
      (idxMap : List Nat),
      ClauseSimInv isTautology (mapClause hN) (fun d => isTautology d = false ∧ clauseWidth d ≤ W)
        cfgF cfgG idxMap →
      resConfigValid F cfgF ss = true → resConfigTraceMaxWidth cfgF ss ≤ W →
      ∃ ssG : List (ResConfigStep n), resConfigValid (xorifyCNF F G) cfgG ssG = true ∧
        resConfigTraceMaxWidth cfgG ssG ≤ W ∧ ([] ∈ resConfigRun cfgF ss → [] ∈ resConfigRun cfgG ssG) by
    obtain ⟨ssG, hvG, hwG, hnilG⟩ := hgen π₀.steps [] [] []
      ⟨rfl, (fun _ h => by cases h), fun _ h => False.elim (Nat.not_lt_zero _ h),
        ⟨fun _ => ∅, fun _ h => False.elim (Nat.not_lt_zero _ h), (fun _ h => by simp at h)⟩⟩
      π₀.valid (le_refl W)
    exact ⟨⟨ssG, hvG, hnilG π₀.derives_nil⟩, hwG⟩
  intro ss
  induction ss with
  | nil =>
      intro cfgF cfgG idxMap hinv _ _
      refine ⟨[], rfl, ?_, fun hnil => ?_⟩
      · have hmw := cfgMaxWidth_le_of_all cfgG W fun d hd => (hinv.allF d hd).2
        simp only [resConfigTraceMaxWidth, resConfigTrace, List.foldl_cons, List.foldl_nil, Nat.zero_max]; exact hmw
      · obtain ⟨i, hi, rfl_nil⟩ := List.mem_iff_getElem.mp (by simpa [resConfigRun] using hnil)
        have hdrop : isTautology (cfgF.getD i []) = false := by rw [bbGetD_eq_getElem cfgF hi [], rfl_nil]; rfl
        have hsp := hinv.mapSpec i hi hdrop; have hsub := hsp.2; rw [bbGetD_eq_getElem cfgF hi [], rfl_nil] at hsub
        have hdnil : cfgG.getD (idxMap.getD i 0) [] = [] := by
          by_contra hne; rcases List.exists_mem_of_ne_nil _ hne with ⟨l, hl⟩
          have := hsub (List.mem_toFinset.mpr hl); simp [mapClause, clauseSet] at this
        dsimp only [resConfigRun]; rw [← hdnil, bbGetD_eq_getElem cfgG hsp.1 []]; exact List.getElem_mem hsp.1
  | cons s ss ih =>
      intro cfgF cfgG idxMap hinv hv hw; simp only [resConfigValid, Bool.and_eq_true] at hv
      have hhead_w : cfgMaxWidth cfgG ≤ W := cfgMaxWidth_le_of_all cfgG W fun d hd => (hinv.allF d hd).2
      have htail_w : resConfigTraceMaxWidth (s.next cfgF) ss ≤ W := (resConfigTraceMaxWidth_tail_le cfgF s ss).trans hw
      have hhead_next_w : cfgMaxWidth (s.next cfgF) ≤ W :=
        (mem_le_foldl_max_nat cfgMaxWidth
          (List.mem_cons_of_mem _ (by cases ss <;> exact List.mem_cons_self)) 0).trans hw
      cases s with
      | erase keep =>
          have hkeep_val : keep.Nodup ∧ ∀ i ∈ keep, i < cfgF.length := by
            simp only [ResConfigStep.isValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv; exact hv.1
          obtain ⟨hndG, hltG, hinv'⟩ := clauseSimInv_erase_next hinv hkeep_val.2
          let keepG := dedupNats ((keep.filter fun i => !isTautology (cfgF.getD i [])).map fun i => idxMap.getD i 0)
          let stG : ResConfigStep n := .erase keepG
          have hstG : stG.isValid (xorifyCNF F G) cfgG = true := by
            simp only [stG, ResConfigStep.isValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
            exact ⟨hndG, hltG⟩
          obtain ⟨ssG, hvG, hwG, hnilG⟩ :=
            ih ((ResConfigStep.erase keep).next cfgF) (stG.next cfgG) _ hinv' hv.2 htail_w
          refine ⟨stG :: ssG, by simpa [resConfigValid, hstG] using hvG,
            resConfigTraceMaxWidth_le _ _ _ (fun m hm => by
              rcases List.mem_cons.mp hm with rfl | hm'
              · exact hhead_w
              · exact (mem_le_foldl_max_nat cfgMaxWidth hm' 0).trans hwG),
            by simpa [resConfigRun] using hnilG⟩
      | download C =>
          have hCF := of_decide_eq_true hv.1
          have hCw : clauseWidth C ≤ W := (clauseWidth_le_cfgMaxWidth (by simp : C ∈ cfgF ++ [C])).trans hhead_next_w
          cases hdrop : isTautology C with
          | true => exact ih (cfgF ++ [C]) cfgG (idxMap ++ [0]) (clauseSimInv_snoc_drop hinv hdrop) hv.2 htail_w
          | false =>
              obtain ⟨c, hcC⟩ := xorifyClause_matching_nonempty hN hdrop
              have hcSet : clauseSet c = clauseSet (mapClause hN C) := by
                rw [xorifyClause_matching_clauseSet hN C hcC, clauseSet_mapClause]; rfl
              have hcnt : isTautology c = false := (xorifyClause_not_taut_and_vars G C hcC).1
              have hcw : clauseWidth c ≤ W := by
                rw [← card_clauseSet_eq_clauseWidth, hcSet, card_clauseSet_eq_clauseWidth]
                exact (clauseWidth_mapClause_le hN C).trans hCw
              cases hfind : findClauseBySet C cfgF 0 with
              | some j =>
                  obtain ⟨_, hjlt, hjset⟩ := findClauseBySet_some C cfgF 0 j hfind
                  simp only [Nat.sub_zero] at hjlt hjset
                  exact ih (cfgF ++ [C]) cfgG (idxMap ++ [idxMap.getD j 0])
                    (clauseSimInv_snoc_dup isTautology_congr (isTautology_mapClause_congr hN) hinv hjlt hjset hdrop)
                    hv.2 htail_w
              | none =>
                  let stG : ResConfigStep n := .download c
                  have hcF' : c ∈ xorifyCNF F G := List.mem_flatMap.mpr ⟨C, hCF, hcC⟩
                  obtain ⟨ssG, hvG, hwG, hnilG⟩ := ih (cfgF ++ [C]) (cfgG ++ [c]) (idxMap ++ [cfgG.length])
                    (clauseSimInv_snoc_fresh hinv (findClauseBySet_none C cfgF 0 hfind)
                      hdrop ⟨hcnt, hcw⟩ (le_of_eq hcSet))
                    hv.2 htail_w
                  refine ⟨stG :: ssG,
                    by simpa [resConfigValid, stG, ResConfigStep.next, ResConfigStep.isValid, hcF'] using hvG,
                    resConfigTraceMaxWidth_le _ _ _ (fun m hm => by
                      rcases List.mem_cons.mp hm with rfl | hm'
                      · exact hhead_w
                      · exact (mem_le_foldl_max_nat cfgMaxWidth hm' 0).trans hwG),
                    by simpa [resConfigRun, stG, ResConfigStep.next] using hnilG⟩
      | resolve v iL iR =>
          have hvalStep := hv.1; dsimp only [ResConfigStep.isValid] at hvalStep
          rcases hL : cfgF[iL]? with _ | cL
          · rw [hL] at hvalStep; cases hvalStep
          · rcases hR : cfgF[iR]? with _ | cR
            · rw [hL, hR] at hvalStep; cases hvalStep
            · obtain ⟨hiL, hcL_eq⟩ := getElem?_some_lt_getD cfgF [] hL
              obtain ⟨hiR, hcR_eq⟩ := getElem?_some_lt_getD cfgF [] hR; let cOut := exactResolvent cL cR v
              have hnextEq : (ResConfigStep.resolve v iL iR).next cfgF = cfgF ++ [cOut] := by
                simp [ResConfigStep.next, hL, hR, cOut]
              have hv_tail := hnextEq ▸ hv.2; have hw_tail := hnextEq ▸ htail_w
              have hcOut_w : clauseWidth cOut ≤ W :=
                (clauseWidth_le_cfgMaxWidth (by simp : cOut ∈ cfgF ++ [cOut])).trans (hnextEq ▸ hhead_next_w)
              let reuseStep : ∀ {j : Nat}, j < cfgF.length → isTautology (cfgF.getD j []) = false →
                  (∀ c₀ ∈ cfgF, clauseSet c₀ ≠ clauseSet cOut) →
                  clauseSet (cfgG.getD (idxMap.getD j 0) []) ⊆ clauseSet (mapClause hN cOut) →
                  ∃ ssG : List (ResConfigStep n), resConfigValid (xorifyCNF F G) cfgG ssG = true ∧
                    resConfigTraceMaxWidth cfgG ssG ≤ W ∧
                    ([] ∈ resConfigRun cfgF (ResConfigStep.resolve v iL iR :: ss) → [] ∈ resConfigRun cfgG ssG) :=
                fun {j} hj hjnd hcnot hsub => by
                  obtain ⟨ssG, hvG, hwG, hnilG⟩ := ih (cfgF ++ [cOut]) cfgG (idxMap ++ [idxMap.getD j 0])
                    (clauseSimInv_snoc_reuse hinv hj hcnot hsub hjnd) hv_tail hw_tail
                  exact ⟨ssG, hvG, hwG, by simpa [resConfigRun, hnextEq] using hnilG⟩
              cases hdrop : isTautology cOut with
              | true =>
                  obtain ⟨ssG, hvG, hwG, hnilG⟩ := ih (cfgF ++ [cOut]) cfgG (idxMap ++ [0])
                    (clauseSimInv_snoc_drop hinv hdrop) hv_tail hw_tail
                  exact ⟨ssG, hvG, hwG, by simpa [resConfigRun, hnextEq] using hnilG⟩
              | false =>
                  cases hfind : findClauseBySet cOut cfgF 0 with
                  | some j =>
                      obtain ⟨_, hjlt, hjset⟩ := findClauseBySet_some cOut cfgF 0 j hfind
                      simp only [Nat.sub_zero] at hjlt hjset
                      obtain ⟨ssG, hvG, hwG, hnilG⟩ := ih (cfgF ++ [cOut]) cfgG (idxMap ++ [idxMap.getD j 0])
                        (clauseSimInv_snoc_dup isTautology_congr (isTautology_mapClause_congr hN) hinv hjlt hjset hdrop)
                        hv_tail hw_tail
                      exact ⟨ssG, hvG, hwG, by simpa [resConfigRun, hnextEq] using hnilG⟩
                  | none =>
                      have hcnot := findClauseBySet_none cOut cfgF 0 hfind
                      cases hTL : isTautology cL with
                      | true =>
                          have hntR := not_both_taut_of_exactResolvent_not_taut hdrop hTL
                          have hspR := hinv.mapSpec iR hiR (hcR_eq ▸ hntR)
                          have hsub := Finset.Subset.trans (hcR_eq ▸ hspR.2)
                            (mapClause_subset hN (exactResolvent_taut_left_sub hdrop hTL))
                          exact reuseStep hiR (hcR_eq ▸ hntR) hcnot hsub
                      | false =>
                          cases hTR : isTautology cR with
                          | true =>
                              have hspL := hinv.mapSpec iL hiL (hcL_eq ▸ hTL)
                              have hsub := Finset.Subset.trans (hcL_eq ▸ hspL.2)
                                (mapClause_subset hN (exactResolvent_taut_right_sub hdrop hTR))
                              exact reuseStep hiL (hcL_eq ▸ hTL) hcnot hsub
                          | false =>
                              have hspL := hinv.mapSpec iL hiL (hcL_eq ▸ hTL)
                              have hspR := hinv.mapSpec iR hiR (hcR_eq ▸ hTR)
                              let jL := idxMap.getD iL 0; let jR := idxMap.getD iR 0
                              let dL := cfgG.getD jL []; let dR := cfgG.getD jR []; let w : Fin n := Fin.castLE hN v
                              have hdL_sub : clauseSet dL ⊆ clauseSet (mapClause hN cL) := hcL_eq ▸ hspL.2
                              have hdR_sub : clauseSet dR ⊆ clauseSet (mapClause hN cR) := hcR_eq ▸ hspR.2
                              have hmap_sub : ∀ lt : Lit n,
                                  (lt ∈ clauseSet (mapClause hN cL) ∧ lt ≠ ⟨w, true⟩) ∨
                                  (lt ∈ clauseSet (mapClause hN cR) ∧ lt ≠ ⟨w, false⟩) →
                                  lt ∈ clauseSet (mapClause hN cOut) := fun lt h => by
                                rcases h with ⟨hlL, hne⟩ | ⟨hlR, hne⟩
                                · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hlL)
                                  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨l,
                                    (mem_exactResolvent cL cR v l).mpr
                                      (Or.inl ⟨hl, fun heq => hne (by subst heq; rfl)⟩), rfl⟩)
                                · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hlR)
                                  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨l,
                                    (mem_exactResolvent cL cR v l).mpr
                                      (Or.inr ⟨hl, fun heq => hne (by subst heq; rfl)⟩), rfl⟩)
                              by_cases hwL : ⟨w, true⟩ ∉ dL
                              · exact reuseStep hiL (hcL_eq ▸ hTL) hcnot fun lt hlt =>
                                  hmap_sub lt (Or.inl ⟨hdL_sub hlt, fun heq => hwL (heq ▸ List.mem_toFinset.mp hlt)⟩)
                              · by_cases hwR : ⟨w, false⟩ ∉ dR
                                · exact reuseStep hiR (hcR_eq ▸ hTR) hcnot fun lt hlt =>
                                    hmap_sub lt (Or.inr ⟨hdR_sub hlt, fun heq => hwR (heq ▸ List.mem_toFinset.mp hlt)⟩)
                                · push Not at hwL hwR
                                  let dOut := exactResolvent dL dR w; let stG : ResConfigStep n := .resolve w jL jR
                                  have hstG : stG.isValid (xorifyCNF F G) cfgG = true := by
                                    dsimp only [stG, ResConfigStep.isValid]
                                    rw [List.getElem?_eq_getElem hspL.1, List.getElem?_eq_getElem hspR.1]
                                    rw [show cfgG[jL]'hspL.1 = dL from (bbGetD_eq_getElem cfgG hspL.1 []).symm,
                                        show cfgG[jR]'hspR.1 = dR from (bbGetD_eq_getElem cfgG hspR.1 []).symm]
                                    exact decide_eq_true hwL |> fun h1 =>
                                      decide_eq_true hwR |> fun h2 => by simp [h1, h2]
                                  have hdOut_sub : clauseSet dOut ⊆ clauseSet (mapClause hN cOut) := by
                                    dsimp only [dOut]; rw [clauseSet_exactResolvent]
                                    refine Finset.union_subset (fun lt hlt => ?_) (fun lt hlt => ?_)
                                    · rcases Finset.mem_sdiff.mp hlt with ⟨h1, h2⟩
                                      exact hmap_sub lt (Or.inl ⟨hdL_sub h1, fun h => h2 (Finset.mem_singleton.mpr h)⟩)
                                    · rcases Finset.mem_sdiff.mp hlt with ⟨h1, h2⟩
                                      exact hmap_sub lt (Or.inr ⟨hdR_sub h1, fun h => h2 (Finset.mem_singleton.mpr h)⟩)
                                  have hdOut_nt : isTautology dOut = false :=
                                    isTautology_false_of_subset hdOut_sub ((isTautology_mapClause hN cOut).trans hdrop)
                                  have hdOut_w : clauseWidth dOut ≤ W := by
                                    rw [← card_clauseSet_eq_clauseWidth]
                                    exact (Finset.card_le_card hdOut_sub).trans
                                      (by rw [card_clauseSet_eq_clauseWidth]
                                          exact (clauseWidth_mapClause_le hN cOut).trans hcOut_w)
                                  obtain ⟨ssG, hvG, hwG, hnilG⟩ :=
                                    ih (cfgF ++ [cOut]) (cfgG ++ [dOut]) (idxMap ++ [cfgG.length])
                                    (clauseSimInv_snoc_fresh hinv hcnot hdrop ⟨hdOut_nt, hdOut_w⟩ hdOut_sub)
                                    hv_tail hw_tail
                                  have hnextG : stG.next cfgG = cfgG ++ [dOut] := rfl
                                  refine ⟨stG :: ssG, by simpa [resConfigValid, hstG, hnextG] using hvG,
                                    resConfigTraceMaxWidth_le _ _ _ (fun m hm => by
                                      rcases List.mem_cons.mp hm with rfl | hm'
                                      · exact hhead_w
                                      · exact (mem_le_foldl_max_nat cfgMaxWidth hm' 0).trans hwG),
                                    by simpa [resConfigRun, hnextEq, hnextG] using hnilG⟩

private theorem nat_mul_succ_le_pow2 (A k : Nat) (hA : 2 ≤ A) : A * (A + 10 + k + 1) ≤ 2 ^ (A + 10 + k) := by
  induction k with
  | zero =>
      induction A with
      | zero => omega
      | succ a ih =>
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hA) with hge | rfl
          · have iha := ih hge
            have : (a + 1) * (a + 1 + 10 + 0 + 1) ≤ 2 * (a * (a + 10 + 0 + 1)) := by nlinarith
            have hpow : 2 ^ (a + 1 + 10 + 0) = 2 * 2 ^ (a + 10 + 0) := by ring
            omega
          · norm_num
  | succ k ih =>
      have hmul : A * (A + 10 + (k + 1) + 1) ≤ 2 * (A * (A + 10 + k + 1)) := by nlinarith
      have hpow : 2 ^ (A + 10 + (k + 1)) = 2 * 2 ^ (A + 10 + k) := by ring
      omega

private theorem four_log2_succ_le_rpow {n : Nat} {ε : ℝ} (hε : 0 < ε)
    (hn : 2 ^ ((Nat.ceil (1 / ε) + 1) * (8 * (Nat.ceil (1 / ε) + 1) + 10)) ≤ n) :
    (4 * (Nat.log 2 n + 1) : ℝ) ≤ (n : ℝ) ^ ε := by
  let q := Nat.ceil (1 / ε) + 1; have hq1 : 1 ≤ q := Nat.succ_le_succ (Nat.zero_le _)
  have hq_real : (1 : ℝ) / (q : ℝ) ≤ ε := by
    have hq_ge : 1 / ε ≤ (q : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    exact (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact (div_le_iff₀ hε).mp hq_ge)
  have hn_pos : 1 ≤ n := le_trans (Nat.one_le_pow _ _ (by omega)) hn
  have hlog : q * (8 * q + 10) ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by omega) hn
  have ht_ge : 8 * q + 10 ≤ Nat.log 2 n / q :=
    (Nat.le_div_iff_mul_le hq1).mpr (by rw [mul_comm]; exact hlog)
  let t := Nat.log 2 n / q
  have hpow_nat : 4 * (Nat.log 2 n + 1) ≤ 2 ^ t := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ht_ge
    have hbase := nat_mul_succ_le_pow2 (8 * q) k (by omega)
    rw [← hk] at hbase; have hdm : q * t + Nat.log 2 n % q = Nat.log 2 n := Nat.div_add_mod (Nat.log 2 n) q
    have hmod : Nat.log 2 n % q < q := Nat.mod_lt _ hq1
    have h4 : 4 * (Nat.log 2 n + 1) ≤ 8 * q * (t + 1) := by nlinarith
    exact h4.trans hbase
  have hpow_q : (4 * (Nat.log 2 n + 1) : ℝ) ^ (q : ℝ) ≤ (n : ℝ) := by
    calc (4 * (Nat.log 2 n + 1) : ℝ) ^ (q : ℝ)
        ≤ ((2 ^ t : Nat) : ℝ) ^ (q : ℝ) :=
            Real.rpow_le_rpow (by positivity) (by exact_mod_cast hpow_nat) (by positivity)
      _ = ((2 ^ (t * q) : Nat) : ℝ) := by
            have h1 : (((2 ^ t : Nat) : ℝ) ^ (q : ℝ)) = (((2 ^ t) ^ q : Nat) : ℝ) := by
              rw [Real.rpow_natCast]; push_cast; rfl
            rw [h1, ← pow_mul]
      _ ≤ ((2 ^ Nat.log 2 n : Nat) : ℝ) :=
            by exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.div_mul_le_self _ _)
      _ ≤ (n : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have h1q : (4 * (Nat.log 2 n + 1) : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) := by
    calc (4 * (Nat.log 2 n + 1) : ℝ)
        = ((4 * (Nat.log 2 n + 1) : ℝ) ^ (q : ℝ)) ^ ((1 : ℝ) / (q : ℝ)) := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (by positivity), Real.rpow_one]
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hpow_q (by positivity)
  exact h1q.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn_pos) hq_real)

/-- **Hardness Condensation Lemma (`Lemma 4.1`):** For any width `k ≥ 1` and `ε > 0`, there exist
`n₀ ≥ 1` and `δ > 0` such that for all `n ≥ n₀` and `k ≤ ℓ ≤ n^{1/2 - ε}`, any `k`-CNF base
formula `F` over `N = ⌊n^{δ ℓ}⌋` variables refutable in width `k` and requiring clause space `s_F`
condenses via recycled XORification `xorifyCNF F G` into an `O(ℓ)`-CNF (`cnfWidth ≤ ℓ`) over `n`
variables that is refutable in width `ℓ` yet forces clause space
`s_F ≤ 2^{w+1}(s + 3) + w + 4` for every refutation of width `w ≤ ℓ log₂ n`. -/
theorem lemma_4_1_hardness_condensation (k : Nat) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : Nat, 1 ≤ n₀ ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ (ℓ n s_F : Nat), n₀ ≤ n → k ≤ ℓ → (ℓ : ℝ) ≤ (n : ℝ) ^ ((1 / 2 : ℝ) - ε) →
      let N := Nat.floor ((n : ℝ) ^ (δ * (ℓ : ℝ)))
      ∀ (F : CNF N), F.Unsatisfiable → cnfWidth F ≤ k →
        (∃ π₀ : ResConfigProof F, π₀.maxWidth ≤ k) →
        (∀ πF : ResConfigProof F, s_F ≤ πF.clauseSpace) →
        ∃ G : BipartiteGraph N n,
          (∀ u : Fin N, (G u).card ≤ ℓ) ∧
          (xorifyCNF F G).Unsatisfiable ∧
          cnfWidth (xorifyCNF F G) ≤ ℓ ∧
          (∃ πw : ResConfigProof (xorifyCNF F G), πw.maxWidth ≤ ℓ) ∧
          ∀ π : ResConfigProof (xorifyCNF F G), π.maxWidth ≤ ℓ * Nat.log 2 n →
            s_F ≤ 2 ^ (π.maxWidth + 1) * (π.clauseSpace + 3) + π.maxWidth + 4 := by
  let ε' := min ε (1 / 4 : ℝ)
  have hε'pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'le_ε : ε' ≤ ε := min_le_left _ _; have hε'le_q : ε' ≤ 1 / 4 := min_le_right _ _
  let d₀ := Nat.floor (4 / ε') + 1
  have hd₀_gt : 4 / ε' < (d₀ : ℝ) := by simpa [d₀] using Nat.lt_floor_add_one (4 / ε')
  have hd₀_le : (d₀ : ℝ) ≤ 4 / ε' + 1 := by
    have : (Nat.floor (4 / ε') : ℝ) ≤ 4 / ε' := Nat.floor_le (by positivity)
    dsimp only [d₀]; push_cast; linarith
  have hd₀_ge17 : 17 ≤ d₀ := by
    have h4ε : (16 : ℝ) ≤ 4 / ε' := (le_div_iff₀ hε'pos).mpr (by linarith)
    exact Nat.lt_of_lt_of_le (by exact_mod_cast (by linarith : (16 : ℝ) < (d₀ : ℝ))) (le_refl d₀)
  let δ_exp := ε' / 20
  have hδexp_pos : 0 < δ_exp := by positivity
  have hgap : δ_exp + 1 / (d₀ : ℝ) < ε' / 2 := by
    have h1 : 1 / (d₀ : ℝ) < ε' / 4 := (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
      (by have := (div_lt_iff₀ hε'pos).mp hd₀_gt; linarith)
    linarith [show δ_exp = ε' / 20 from rfl]
  obtain ⟨n₁, hn₁, hexp_exists⟩ := lemma_4_5_exists_boundary_expander hε'pos hδexp_pos (by omega) hgap
  let q := Nat.ceil (1 / ε') + 1; let n₀ := max n₁ (max 2 (2 ^ (q * (8 * q + 10)))); let δ := δ_exp / (4 * (k : ℝ))
  refine ⟨n₀, (le_max_left n₁ _).trans' hn₁, δ, by positivity, ?_⟩
  intro ℓ n s_F hn hkℓ hℓ_bound N F hFunsat hFwidth ⟨π₀, hπ₀⟩ hsF
  have hn1 : 1 ≤ n := (le_max_left n₁ _).trans' hn₁ |>.trans hn; have hn_n₁ : n₁ ≤ n := (le_max_left _ _).trans hn
  have hn_q : 2 ^ (q * (8 * q + 10)) ≤ n := (le_max_right 2 _).trans ((le_max_right _ _).trans hn)
  have hℓ_bound' : (ℓ : ℝ) ≤ (n : ℝ) ^ ((1 / 2 : ℝ) - ε') :=
    hℓ_bound.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith))
  let d := ℓ / (2 * k)
  by_cases hd : d₀ ≤ d
  · have h2dk : 2 * d * k ≤ ℓ := by rw [Nat.mul_right_comm]; exact Nat.mul_div_le ℓ (2 * k)
    have hd_pos : 1 ≤ d := by omega
    have hd_bound : (d : ℝ) ≤ (n : ℝ) ^ ((1 / 2 : ℝ) - ε') :=
      (by exact_mod_cast (by calc d ≤ 2 * k * d := Nat.le_mul_of_pos_left d (by omega)
        _ ≤ ℓ := Nat.mul_div_le ℓ (2 * k)) : (d : ℝ) ≤ (ℓ : ℝ)).trans hℓ_bound'
    let r := 2 * (ℓ * Nat.log 2 n + 1)
    have hr_pos : 1 ≤ r := by omega
    have hr_half : r / 2 = ℓ * Nat.log 2 n + 1 := by omega
    have hr_bound : (r : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      have hℓ1 : 1 ≤ ℓ := hk.trans hkℓ
      have hr_nat : r ≤ ℓ * (4 * (Nat.log 2 n + 1)) := by
        calc r = 2 * ℓ * Nat.log 2 n + 2 := by dsimp only [r]; ring
          _ ≤ 4 * ℓ * Nat.log 2 n + 4 * ℓ := by nlinarith [hℓ1]
          _ = ℓ * (4 * (Nat.log 2 n + 1)) := by ring
      have hlog_rpow := four_log2_succ_le_rpow hε'pos hn_q
      calc (r : ℝ) ≤ (ℓ : ℝ) * (4 * (Nat.log 2 n + 1) : ℝ) := by exact_mod_cast hr_nat
        _ ≤ (n : ℝ) ^ ((1 / 2 : ℝ) - ε') * (n : ℝ) ^ ε' :=
            mul_le_mul hℓ_bound' hlog_rpow (by positivity) (by positivity)
        _ = (n : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add (by positivity)]; ring_nf
    obtain ⟨G₀, hG₀⟩ := hexp_exists n d r hn_n₁ hd hd_bound hr_bound
    have hℓ_lt_4kd : ℓ ≤ 4 * k * d := by
      have hdm : 2 * k * d + ℓ % (2 * k) = ℓ := Nat.div_add_mod ℓ (2 * k)
      have hml : ℓ % (2 * k) < 2 * k := Nat.mod_lt ℓ (by omega)
      nlinarith
    have hN_le : N ≤ Nat.floor ((n : ℝ) ^ (δ_exp * (d : ℝ))) := by
      apply Nat.floor_mono
      apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1)
      have h1 : δ * (ℓ : ℝ) ≤ δ * ((4 : ℝ) * (k : ℝ) * (d : ℝ)) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hℓ_lt_4kd) (by positivity)
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      calc δ * (ℓ : ℝ) ≤ δ * ((4 : ℝ) * (k : ℝ) * (d : ℝ)) := h1
        _ = δ_exp * (d : ℝ) := by dsimp only [δ]; field_simp [hk_ne]
    let G := takeLeft G₀ hN_le; have hG_exp := takeLeft_boundedBoundaryExpander hN_le hG₀
    have hG_nat := isBoundaryExpander_coe_nat_iff.mp hG_exp.2
    have hG_degℓ : ∀ u : Fin N, (G u).card ≤ ℓ := fun u =>
      (hG_exp.1 u).trans (Nat.le_trans (Nat.le_mul_of_pos_left d (by omega)) (Nat.mul_div_le ℓ (2 * k)))
    obtain ⟨πw, hπw⟩ := obs_width_xorified hG_exp.1 π₀ hπ₀
    refine ⟨G, hG_degℓ, xorifyCNF_unsat G hFunsat,
      (xorifyCNF_width_le F hG_exp.1).trans ((Nat.mul_le_mul_left d hFwidth).trans (by nlinarith)),
      ⟨πw, hπw.trans h2dk⟩, fun π hπ => ?_⟩
    obtain ⟨π_h, hπhw, hπhs⟩ := resConfig_to_homRes (fun _ hc => xorifyCNF_not_taut hc) π
    obtain ⟨πF_h, _, hπFs⟩ := lemma_4_6_reconstruction F hr_pos hG_nat π_h (hπhw.trans (by omega))
    obtain ⟨πF, hπF⟩ := homRes_to_resConfig πF_h; have hs := (hsF πF).trans hπF
    have hp1 : 2 ^ π_h.maxWidth ≤ 2 ^ (π.maxWidth + 1) := Nat.pow_le_pow_right (by omega) hπhw
    have hm1 : 2 ^ π_h.maxWidth * π_h.clauseSpace ≤ 2 ^ (π.maxWidth + 1) * (π.clauseSpace + 3) :=
      Nat.mul_le_mul hp1 hπhs
    omega
  · have hd_lt : d < d₀ := Nat.lt_of_not_le hd
    have hℓ_lt : ℓ < 2 * k * d₀ := by
      have hdm : 2 * k * d + ℓ % (2 * k) = ℓ := Nat.div_add_mod ℓ (2 * k)
      have hml : ℓ % (2 * k) < 2 * k := Nat.mod_lt ℓ (by omega)
      nlinarith
    have hδℓ_lt_one : δ * (ℓ : ℝ) < 1 := by
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      calc δ * (ℓ : ℝ) < δ * ((2 : ℝ) * (k : ℝ) * (d₀ : ℝ)) :=
            mul_lt_mul_of_pos_left (by exact_mod_cast hℓ_lt) (by positivity)
        _ = ε' * (d₀ : ℝ) / 40 := by dsimp only [δ, δ_exp]; field_simp [hk_ne]; ring
        _ ≤ ε' * (4 / ε' + 1) / 40 := by gcongr
        _ = (4 + ε') / 40 := by field_simp
        _ < 1 := by linarith
    have hN_le : N ≤ n := Nat.floor_le_of_le (by
      calc (n : ℝ) ^ (δ * (ℓ : ℝ)) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (le_of_lt hδℓ_lt_one)
        _ = (n : ℝ) := Real.rpow_one _)
    let G := matchingBipartiteGraph hN_le; obtain ⟨πw, hπw⟩ := matching_width_lift hN_le F π₀
    refine ⟨G, fun u => (matchingBipartiteGraph_deg_le hN_le u).trans (hk.trans hkℓ),
      xorifyCNF_unsat G hFunsat,
      (xorifyCNF_width_le F (matchingBipartiteGraph_deg_le hN_le)).trans (by simpa using hFwidth.trans hkℓ),
      ⟨πw, hπw.trans (hπ₀.trans hkℓ)⟩, fun π _ => ?_⟩
    obtain ⟨πF, hπF⟩ := xorifyCNF_of_matching_space hN_le F π; have hs := (hsF πF).trans hπF
    have h2 : 1 ≤ 2 ^ (π.maxWidth + 1) := Nat.one_le_pow _ _ (by omega)
    nlinarith
