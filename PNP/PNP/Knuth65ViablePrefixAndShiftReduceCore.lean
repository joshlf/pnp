/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Knuth65LRGrammarAndHandleCore
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Ring

/-!
# Knuth (1965): Viable-Prefix Regularity, Canonical LR(k) Tables, and Linear-Time Shift-Reduce Parsing

This module establishes the central automata-theoretic and parsing theorems of Donald E. Knuth,
*On the translation of languages from left to right* (Information and Control 8(6):607–639,
1965, `doi:10.1016/s0019-9958(65)90426-2`), building on `PNP.Knuth65LRGrammarAndHandleCore`.

## Main results

1. **Knuth's Viable-Prefix Regularity Theorem (`knuth65_viable_prefixes_regular`).**
   For *every* context-free grammar `G` (even ambiguous, non-`LR`, or containing unproductive
   nonterminals), `mem_lr0Automaton_eval_iff_itemValid` proves that the canonical `LR(0)`
   item-set DFA `lr0Automaton G` computes the exact set of valid `LR(0)` items for every prefix
   `γ`. Consequently, `lr0Automaton_accepts_iff_viablePrefix` proves that the set of viable
   prefixes of `G` is a regular language recognized constructively by `lr0Automaton G`.
2. **Exact Characterization of `LR(k)` Grammars via Canonical Item-Set Tables
   (`isLRk_iff_lrkConflictFree`).**
   For every grammar `G` over a finite terminal alphabet `T` and every lookahead width `k : ℕ`,
   `mem_lrkAutomaton_eval_iff_itemKValid` characterizes `lrkAutomaton G k` exactly, and
   `isLRk_iff_lrkConflictFree` proves `IsLRk G k ↔ LRkConflictFree G k`, where
   `LRkConflictFree G k` is a decidable conflict-freeness test over the finitely many reachable
   states of `lrkAutomaton G k`.
3. **Canonical `LR(k)` Shift-Reduce Parser (`ShiftReduceParser`, `runLRkParser`) and
   Linear-Time Soundness & Completeness (`knuth65_lr_parser_correct_and_linear`).**
   Using a concrete parse-tree pumping bound (`unambiguous_deriv_length_linear`), every
   unambiguous grammar admits a grammar-dependent linear bound `steps.length ≤ C · (|w| + 1)`
   on rightmost derivation lengths. Consequently, for every `LR(k)` grammar `G`, the canonical
   shift-reduce parser `runLRkParser G k w` terminates in `O(|w|)` deterministic steps on all
   inputs (accepted or rejected), accepts `w` iff `w ∈ language G`, and reconstructs the exact
   reverse-rightmost production sequence of `w`.
-/

namespace PNP.Knuth65ViablePrefixAndShiftReduceCore

open PNP.Knuth65LRGrammarAndHandleCore

/-! ## Section 1: Knuth's Viable-Prefix Regularity Theorem -/

section ViablePrefixRegularity

variable {N T : Type} [DecidableEq N]

private theorem closure0Step_infl (G : LRGrammar N T) (seed I : Finset (LR0Item G)) :
    I ⊆ closure0Step G seed I := by
  intro it hit
  simp only [closure0Step, Finset.mem_union]
  exact Or.inl (Or.inr hit)

private theorem closure0Step_mono (G : LRGrammar N T) (seed : Finset (LR0Item G)) :
    Monotone (closure0Step G seed) := by
  intro I₁ I₂ hsub x hx
  simp only [closure0Step, Finset.mem_union, Finset.mem_biUnion] at hx ⊢
  rcases hx with (hseed | hI) | ⟨it, hit, hgen⟩
  · exact Or.inl (Or.inl hseed)
  · exact Or.inl (Or.inr (hsub hI))
  · exact Or.inr ⟨it, hsub hit, hgen⟩

/-- Every seed item belongs to `closure0 G seed`. -/
theorem subset_closure0 (G : LRGrammar N T) (seed : Finset (LR0Item G)) :
    seed ⊆ closure0 G seed := by
  intro it hit
  rw [closure0, ← lfpFinset_fixed (closure0Step G seed) (closure0Step_infl G seed)]
  simp only [closure0Step, Finset.mem_union]
  exact Or.inl (Or.inl hit)

/-- `closure0 G seed` is closed under productivity-aware `LR(0)` expansion. -/
theorem closure0_closed (G : LRGrammar N T) (seed : Finset (LR0Item G))
    {it : LR0Item G} (hit : it ∈ closure0 G seed) {B : N} {β₂ : List (Sym N T)}
    (hrest : it.rest = Sym.nt B :: β₂) (hprod : CanDeriveTerminal G β₂)
    {i : Fin G.prods.length} (hlhs : (G.prods[i]).lhs = B) :
    LR0Item.initial G i ∈ closure0 G seed := by
  rw [closure0, ← lfpFinset_fixed (closure0Step G seed) (closure0Step_infl G seed)]
  simp only [closure0Step, Finset.mem_union, Finset.mem_biUnion]
  right
  refine ⟨it, hit, ?_⟩
  rw [hrest]
  dsimp only
  rw [(canDeriveTerminalBool_iff G β₂).mpr hprod]
  simp only [↓reduceIte, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨i, hlhs, rfl⟩

/-- Leastness of `closure0 G seed`: any set containing `seed` and closed under productive
nonterminal expansion contains `closure0 G seed`. -/
theorem closure0_least (G : LRGrammar N T) (seed target : Finset (LR0Item G))
    (hseed : seed ⊆ target)
    (hclosed : ∀ it ∈ target, ∀ B β₂, it.rest = Sym.nt B :: β₂ →
      CanDeriveTerminal G β₂ → ∀ i : Fin G.prods.length, (G.prods[i]).lhs = B →
        LR0Item.initial G i ∈ target) :
    closure0 G seed ⊆ target := by
  apply lfpFinset_least (closure0Step G seed) (closure0Step_mono G seed)
  intro x hx
  simp only [closure0Step, Finset.mem_union, Finset.mem_biUnion] at hx
  rcases hx with (hs | ht) | ⟨it, hit, hgen⟩
  · exact hseed hs
  · exact ht
  · cases hrest : it.rest with
    | nil => rw [hrest] at hgen; exact False.elim (Finset.notMem_empty x hgen)
    | cons sym β₂ =>
        rw [hrest] at hgen
        cases sym with
        | tm a => exact False.elim (Finset.notMem_empty x hgen)
        | nt B =>
            dsimp only at hgen
            by_cases hb : canDeriveTerminalBool G β₂ = true
            · rw [hb] at hgen
              simp only [↓reduceIte, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
                true_and] at hgen
              rcases hgen with ⟨i, hi, rfl⟩
              exact hclosed it hit B β₂ hrest ((canDeriveTerminalBool_iff G β₂).mp hb) i hi
            · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hgen
              exact False.elim (Finset.notMem_empty x hgen)

variable [DecidableEq T]

/-- Evaluating `lr0Automaton G` on `γ ++ [X]` applies `goto0 G` to the state reached on `γ`. -/
theorem lr0Automaton_eval_append_singleton (G : LRGrammar N T)
    (γ : List (Sym N T)) (X : Sym N T) :
    (lr0Automaton G).eval (γ ++ [X]) = goto0 G ((lr0Automaton G).eval γ) X := by
  simp [DFA.eval, DFA.evalFrom, List.foldl_append, lr0Automaton]

omit [DecidableEq N] [DecidableEq T] in
/-- `ItemValid` is preserved by `LR(0)` productive closure steps. -/
theorem itemValid_closure_step (G : LRGrammar N T) {γ : List (Sym N T)} {it : LR0Item G}
    (hval : ItemValid G γ it) {B : N} {β₂ : List (Sym N T)}
    (hrest : it.rest = Sym.nt B :: β₂) (hprod : CanDeriveTerminal G β₂)
    {i : Fin G.prods.length} (hlhs : (G.prods[i]).lhs = B) :
    ItemValid G γ (LR0Item.initial G i) := by
  rcases hval with ⟨α, w, hderiv, rfl⟩
  rcases hprod with ⟨w₂, hw₂⟩
  have hrhs : it.rule.rhs = it.seen ++ [Sym.nt B] ++ β₂ := by
    have h1 := it.seen_append_rest
    rw [hrest] at h1
    simpa [List.append_assoc] using h1.symm
  have hstep : RightmostStep G (α ++ [Sym.nt it.rule.lhs] ++ ofTerminals w)
      (α ++ it.seen ++ [Sym.nt B] ++ (β₂ ++ ofTerminals w)) := by
    refine ⟨α, it.rule, w, it.rule_mem, rfl, ?_⟩
    rw [hrhs]
    simp [List.append_assoc]
  have hd1 : RightmostDeriv G [Sym.nt G.start]
      ((α ++ it.seen ++ [Sym.nt B]) ++ (β₂ ++ ofTerminals w)) :=
    RightmostDeriv.snoc hderiv (by simpa [List.append_assoc] using hstep)
  have hd2 : RightmostDeriv G ((α ++ it.seen ++ [Sym.nt B]) ++ (β₂ ++ ofTerminals w))
      ((α ++ it.seen ++ [Sym.nt B]) ++ ofTerminals (w₂ ++ w)) := by
    rw [ofTerminals_append]
    exact (hw₂.append_ofTerminals_right w).append_left (α ++ it.seen ++ [Sym.nt B])
  refine ⟨α ++ it.seen, w₂ ++ w, ?_, ?_⟩
  · have hcomb := hd1.trans hd2
    have hlhs' : (LR0Item.initial G i).rule.lhs = B := hlhs
    rw [hlhs']
    simpa [List.append_assoc] using hcomb
  · simp [LR0Item.initial, LR0Item.seen]

/-- **Soundness of `lr0Automaton`:** Every item in `(lr0Automaton G).eval γ` is semantically
valid for `γ`. -/
theorem mem_lr0Automaton_eval_sound (G : LRGrammar N T) :
    ∀ (γ : List (Sym N T)) (it : LR0Item G),
      it ∈ (lr0Automaton G).eval γ → ItemValid G γ it := by
  classical
  intro γ
  refine List.reverseRecOn γ ?_ ?_
  · intro it hit
    let valid0 : Finset (LR0Item G) := Finset.univ.filter (fun x => ItemValid G [] x)
    have hsub : lr0StartState G ⊆ valid0 := by
      apply closure0_least G _ valid0
      · intro x hx
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rcases hx with ⟨i, hi, rfl⟩
        simp only [valid0, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨[], [], ?_, by simp [LR0Item.initial, LR0Item.seen]⟩
        have hlhs' : (LR0Item.initial G i).rule.lhs = G.start := hi
        rw [hlhs']
        simpa using RightmostDeriv.refl [Sym.nt G.start]
      · intro x hx B β₂ hrest hprod i hlhs
        simp only [valid0, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact itemValid_closure_step G hx hrest hprod hlhs
    have hv := hsub hit
    simp only [valid0, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact hv
  · intro γ X ih it hit
    rw [lr0Automaton_eval_append_singleton] at hit
    let validX : Finset (LR0Item G) := Finset.univ.filter (fun x => ItemValid G (γ ++ [X]) x)
    have hsub : goto0 G ((lr0Automaton G).eval γ) X ⊆ validX := by
      apply closure0_least G _ validX
      · intro x hx
        simp only [Finset.mem_biUnion] at hx
        rcases hx with ⟨prev, hprev, hgen⟩
        split_ifs at hgen with hlt hget
        · simp only [Finset.mem_singleton] at hgen
          subst hgen
          rcases ih prev hprev with ⟨α, w, hd, hγ⟩
          simp only [validX, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨α, w, hd, ?_⟩
          have hrest : prev.rest = X :: prev.rule.rhs.drop (prev.dot.val + 1) := by
            rw [LR0Item.rest, List.drop_eq_getElem_cons hlt, hget]
          rcases prev.advance_seen hrest with ⟨hlt', hseen, _⟩
          have heq_adv : prev.advance hlt = prev.advance hlt' := rfl
          rw [heq_adv, hseen, hγ, List.append_assoc]
        · exact False.elim (Finset.notMem_empty x hgen)
        · exact False.elim (Finset.notMem_empty x hgen)
      · intro x hx B β₂ hrest hprod i hlhs
        simp only [validX, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact itemValid_closure_step G hx hrest hprod hlhs
    have hv := hsub hit
    simp only [validX, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact hv

/-- Shifting an item in `(lr0Automaton G).eval γ` by `m` consecutive symbols along its RHS
keeps the advanced item in the automaton state. -/
theorem advance_chain_mem_lr0Automaton (G : LRGrammar N T)
    (i : Fin G.prods.length) :
    ∀ (m d : ℕ) (γ : List (Sym N T)) (hdm : d + m ≤ (G.prods[i]).rhs.length),
      (⟨i, ⟨d, by omega⟩⟩ : LR0Item G) ∈ (lr0Automaton G).eval γ →
      (⟨i, ⟨d + m, by omega⟩⟩ : LR0Item G) ∈
        (lr0Automaton G).eval (γ ++ ((G.prods[i]).rhs.drop d).take m)
  | 0, d, γ, _, hit => by simpa using hit
  | m + 1, d, γ, hdm, hit => by
      have hlt : d < (G.prods[i]).rhs.length := by omega
      let X : Sym N T := (G.prods[i]).rhs[d]
      have h1 : (⟨i, ⟨d + 1, by omega⟩⟩ : LR0Item G) ∈ (lr0Automaton G).eval (γ ++ [X]) := by
        rw [lr0Automaton_eval_append_singleton]
        apply subset_closure0
        simp only [Finset.mem_biUnion]
        refine ⟨⟨i, ⟨d, by omega⟩⟩, hit, ?_⟩
        simp only [LR0Item.rule, hlt, ↓reduceDIte, X, ↓reduceIte, Finset.mem_singleton]
        rfl
      have ih := advance_chain_mem_lr0Automaton G i m (d + 1) (γ ++ [X]) (by omega) h1
      have hlist : ((G.prods[i]).rhs.drop d).take (m + 1) =
          X :: ((G.prods[i]).rhs.drop (d + 1)).take m := by
        rw [List.drop_eq_getElem_cons hlt, List.take_succ_cons]
      have hitem : (⟨i, ⟨d + 1 + m, by omega⟩⟩ : LR0Item G) =
          (⟨i, ⟨d + (m + 1), by omega⟩⟩ : LR0Item G) := by
        congr 1; apply Fin.ext; dsimp; omega
      rw [hlist]
      simpa [List.append_assoc, hitem] using ih

private theorem lr0Automaton_eval_closed (G : LRGrammar N T) (α : List (Sym N T))
    {it : LR0Item G} (hit : it ∈ (lr0Automaton G).eval α) {B : N} {β₂ : List (Sym N T)}
    (hrest : it.rest = Sym.nt B :: β₂) (hprod : CanDeriveTerminal G β₂)
    {i : Fin G.prods.length} (hlhs : (G.prods[i]).lhs = B) :
    LR0Item.initial G i ∈ (lr0Automaton G).eval α := by
  cases α using List.reverseRecOn with
  | nil => exact closure0_closed G _ hit hrest hprod hlhs
  | append_singleton α' X =>
      rw [lr0Automaton_eval_append_singleton] at hit ⊢
      exact closure0_closed G _ hit hrest hprod hlhs

/-- Generalized completeness lemma for initial `LR(0)` items: whenever
`S ⇒*_rm α A η` with `CanDeriveTerminal G η`, every initial item `[A → • β]` belongs to
`(lr0Automaton G).eval α`. -/
theorem initial_mem_lr0Automaton_of_deriv (G : LRGrammar N T) :
    ∀ {u : List (Sym N T)}, RightmostDeriv G [Sym.nt G.start] u →
      ∀ (α η : List (Sym N T)) (A : N),
        u = α ++ [Sym.nt A] ++ η →
        CanDeriveTerminal G η →
        ∀ i : Fin G.prods.length, (G.prods[i]).lhs = A →
          LR0Item.initial G i ∈ (lr0Automaton G).eval α := by
  intro u hu
  induction hu with
  | refl =>
      intro α η A hEq _ i hlhs
      have hlen := congrArg List.length hEq
      simp only [List.length_append, List.length_singleton] at hlen
      have hα : α = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hη : η = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hα; subst hη
      simp only [List.nil_append, List.append_nil, List.cons.injEq, Sym.nt.injEq,
        and_true] at hEq
      change LR0Item.initial G i ∈ lr0StartState G
      apply subset_closure0
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨i, hlhs.trans hEq.symm, rfl⟩
  | @snoc v z hv hstep ih =>
      intro α η A hEq hprod i hlhs
      rcases hstep with ⟨α', p, w', hp, rfl, rfl⟩
      by_cases hle : α'.length ≤ α.length
      · -- `Sym.nt A` cannot lie in `ofTerminals w'`, so it lies inside `p.rhs`.
        have hlt_rhs : α.length < (α' ++ p.rhs).length := by
          by_contra hge
          have hge' : (α' ++ p.rhs).length ≤ α.length := Nat.le_of_not_lt hge
          have hdrop := congrArg (List.drop (α' ++ p.rhs).length) hEq
          rw [List.drop_left] at hdrop
          have hmem : Sym.nt A ∈ ofTerminals (N := N) w' := by
            rw [hdrop, List.append_assoc, List.drop_append_of_le_length hge']
            simp
          exact not_nt_mem_ofTerminals A w' hmem
        have hα'_pre : α' <+: α := by
          have htake := congrArg (List.take α'.length) hEq
          rw [List.append_assoc, List.take_left, List.append_assoc,
              List.take_append_of_le_length hle] at htake
          exact ⟨α.drop α'.length, by
            have hd := List.take_append_drop α'.length α
            rwa [← htake] at hd⟩
        rcases hα'_pre with ⟨δ₁, hα⟩
        have hδ₁_lt : δ₁.length < p.rhs.length := by
          rw [← hα, List.length_append] at hlt_rhs
          rw [List.length_append] at hlt_rhs
          omega
        have hrem : p.rhs ++ ofTerminals w' = δ₁ ++ [Sym.nt A] ++ η := by
          have h1 : α' ++ (p.rhs ++ ofTerminals w') = α' ++ (δ₁ ++ [Sym.nt A] ++ η) := by
            simpa [← hα, List.append_assoc] using hEq
          exact List.append_cancel_left h1
        have hδ₁_pre : δ₁ ++ [Sym.nt A] <+: p.rhs := by
          have hlen1 : (δ₁ ++ [Sym.nt A]).length ≤ p.rhs.length := by simp; omega
          have htake := congrArg (List.take (δ₁ ++ [Sym.nt A]).length) hrem
          rw [List.take_append_of_le_length hlen1, List.take_left] at htake
          exact ⟨p.rhs.drop (δ₁ ++ [Sym.nt A]).length, by
            have hd := List.take_append_drop (δ₁ ++ [Sym.nt A]).length p.rhs
            rwa [htake] at hd⟩
        rcases hδ₁_pre with ⟨δ₂, hp_rhs⟩
        have hη_eq : η = δ₂ ++ ofTerminals w' := by
          have h1 : (δ₁ ++ [Sym.nt A]) ++ (δ₂ ++ ofTerminals w') =
              (δ₁ ++ [Sym.nt A]) ++ η := by
            simpa [← hp_rhs, List.append_assoc] using hrem
          exact (List.append_cancel_left h1).symm
        have hprod_δ₂ : CanDeriveTerminal G δ₂ := by
          rw [canDeriveTerminal_iff_forall_mem] at hprod ⊢
          intro x hx
          exact hprod x (hη_eq ▸ List.mem_append_left _ hx)
        rcases List.getElem_of_mem hp with ⟨j, hjlt, hj⟩
        let jf : Fin G.prods.length := ⟨j, hjlt⟩
        have hjf : G.prods[jf] = p := hj
        have hinit : LR0Item.initial G jf ∈ (lr0Automaton G).eval α' :=
          ih α' (ofTerminals w') p.lhs rfl ⟨w', RightmostDeriv.refl _⟩ jf (by rw [hjf])
        have hdm : 0 + δ₁.length ≤ (G.prods[jf]).rhs.length := by
          rw [hjf, ← hp_rhs]; simp
        have hshift := advance_chain_mem_lr0Automaton G jf δ₁.length 0 α' hdm hinit
        have htake_rhs : ((G.prods[jf]).rhs.drop 0).take δ₁.length = δ₁ := by
          rw [hjf, ← hp_rhs]; simp [List.append_assoc]
        rw [htake_rhs, hα] at hshift
        have hrest_item : (⟨jf, ⟨0 + δ₁.length, by omega⟩⟩ : LR0Item G).rest =
            Sym.nt A :: δ₂ := by
          simp only [LR0Item.rest, LR0Item.rule, hjf, ← hp_rhs, Nat.zero_add, List.append_assoc]
          simp
        exact lr0Automaton_eval_closed G α hshift hrest_item hprod_δ₂ hlhs
      · -- `α.length < α'.length`, so `α ++ [Sym.nt A]` is a prefix of `α'`.
        have hlt : α.length < α'.length := Nat.lt_of_not_ge hle
        have hpre : α ++ [Sym.nt A] <+: α' := by
          have hlen1 : (α ++ [Sym.nt A]).length ≤ α'.length := by simp; omega
          have htake := congrArg (List.take (α ++ [Sym.nt A]).length) hEq
          rw [List.append_assoc, List.take_append_of_le_length hlen1,
              List.take_left] at htake
          exact ⟨α'.drop (α ++ [Sym.nt A]).length, by
            have hd := List.take_append_drop (α ++ [Sym.nt A]).length α'
            rwa [htake] at hd⟩
        rcases hpre with ⟨ρ, hα'⟩
        have hη_eq : η = ρ ++ p.rhs ++ ofTerminals w' := by
          have h1 : (α ++ [Sym.nt A]) ++ (ρ ++ p.rhs ++ ofTerminals w') =
              (α ++ [Sym.nt A]) ++ η := by
            simpa [← hα', List.append_assoc] using hEq
          exact (List.append_cancel_left h1).symm
        have hprod_all : CanDeriveTerminal G (ρ ++ [Sym.nt p.lhs] ++ ofTerminals w') := by
          rw [canDeriveTerminal_iff_forall_mem] at hprod ⊢
          intro x hx
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with (hρ | rfl) | hwt
          · exact hprod x (hη_eq ▸ List.mem_append_left _ (List.mem_append_left _ hρ))
          · have hrhs : CanDeriveTerminal G p.rhs := by
              rw [canDeriveTerminal_iff_forall_mem]
              intro y hy
              exact hprod y (hη_eq ▸ List.mem_append_left _ (List.mem_append_right _ hy))
            rcases hrhs with ⟨wp, hwp⟩
            exact ⟨wp, RightmostDeriv.head ⟨[], p, [], hp, rfl, by simp⟩ hwp⟩
          · exact hprod x (hη_eq ▸ List.mem_append_right _ hwt)
        exact ih α (ρ ++ [Sym.nt p.lhs] ++ ofTerminals w') A
          (by rw [← hα']; simp [List.append_assoc]) hprod_all i hlhs

/-- **Completeness of `lr0Automaton`:** Every valid `LR(0)` item for `γ` belongs to
`(lr0Automaton G).eval γ`. -/
theorem mem_lr0Automaton_eval_complete (G : LRGrammar N T)
    {γ : List (Sym N T)} {it : LR0Item G} (hval : ItemValid G γ it) :
    it ∈ (lr0Automaton G).eval γ := by
  rcases hval with ⟨α, w, hderiv, rfl⟩
  have hinit : LR0Item.initial G it.ruleIdx ∈ (lr0Automaton G).eval α :=
    initial_mem_lr0Automaton_of_deriv G hderiv α (ofTerminals w) it.rule.lhs rfl
      ⟨w, RightmostDeriv.refl _⟩ it.ruleIdx rfl
  have hshift := advance_chain_mem_lr0Automaton G it.ruleIdx it.dot.val 0 α
    (by have := it.dot.isLt; omega) hinit
  have hitem : (⟨it.ruleIdx, ⟨0 + it.dot.val, by have := it.dot.isLt; omega⟩⟩ : LR0Item G) = it := by
    cases it with | mk idx d =>
    congr 1; exact Fin.ext (Nat.zero_add d.val)
  simpa [LR0Item.seen, LR0Item.rule, hitem] using hshift

/-- **Exact Item-Set Equivalence for `lr0Automaton`:**
`it ∈ (lr0Automaton G).eval γ ↔ ItemValid G γ it`. -/
theorem mem_lr0Automaton_eval_iff_itemValid (G : LRGrammar N T)
    (γ : List (Sym N T)) (it : LR0Item G) :
    it ∈ (lr0Automaton G).eval γ ↔ ItemValid G γ it :=
  ⟨mem_lr0Automaton_eval_sound G γ it, mem_lr0Automaton_eval_complete G⟩

omit [DecidableEq N] [DecidableEq T] in
private theorem exists_itemValid_of_strict_prefix (G : LRGrammar N T) :
    ∀ {u : List (Sym N T)}, RightmostDeriv G [Sym.nt G.start] u →
      ∀ (α : List (Sym N T)) (A : N) (w : List T) (γ : List (Sym N T)),
        u = α ++ [Sym.nt A] ++ ofTerminals w →
        γ <+: α → γ.length < α.length →
        ∃ it : LR0Item G, ItemValid G γ it := by
  intro u hu
  induction hu with
  | refl =>
      intro α A w γ hEq _ hlt
      have hlen := congrArg List.length hEq
      simp only [List.length_append, List.length_singleton, ofTerminals_length] at hlen
      omega
  | @snoc v z hv hstep ih =>
      intro α A w γ hEq hpre hlt
      rcases hstep with ⟨α', p, w', hp, rfl, rfl⟩
      by_cases hγα' : γ.length < α'.length
      · have hpre' : γ <+: α' := by
          rcases hpre with ⟨ρ, rfl⟩
          have htake := congrArg (List.take γ.length) hEq
          rw [List.append_assoc, List.take_append_of_le_length (by omega),
              List.append_assoc, List.append_assoc, List.take_left] at htake
          exact ⟨α'.drop γ.length, by
            have hd := List.take_append_drop γ.length α'
            rwa [htake] at hd⟩
        exact ih α' p.lhs w' γ rfl hpre' hγα'
      · have hα'γ : α'.length ≤ γ.length := Nat.le_of_not_lt hγα'
        have hlt_rhs : α.length < (α' ++ p.rhs).length := by
          by_contra hge
          have hge' : (α' ++ p.rhs).length ≤ α.length := Nat.le_of_not_lt hge
          have hdrop := congrArg (List.drop (α' ++ p.rhs).length) hEq
          rw [List.drop_left] at hdrop
          have hmem : Sym.nt A ∈ ofTerminals (N := N) w' := by
            rw [hdrop, List.append_assoc, List.drop_append_of_le_length hge']
            simp
          exact not_nt_mem_ofTerminals A w' hmem
        rcases hpre with ⟨ρ, rfl⟩
        have hα'_pre : α' <+: γ := by
          have htake := congrArg (List.take α'.length) hEq
          rw [List.append_assoc, List.take_left, List.append_assoc, List.append_assoc,
              List.take_append_of_le_length hα'γ] at htake
          exact ⟨γ.drop α'.length, by
            have hd := List.take_append_drop α'.length γ
            rwa [← htake] at hd⟩
        rcases hα'_pre with ⟨δ₁, hγ⟩
        have hδ₁_le : δ₁.length ≤ p.rhs.length := by
          rw [← hγ, List.length_append, List.length_append] at hlt_rhs
          rw [List.length_append] at hlt_rhs
          omega
        have hδ₁_eq : p.rhs.take δ₁.length = δ₁ := by
          have hrem : p.rhs ++ ofTerminals w' = δ₁ ++ ρ ++ [Sym.nt A] ++ ofTerminals w := by
            have h1 : α' ++ (p.rhs ++ ofTerminals w') =
                α' ++ (δ₁ ++ ρ ++ [Sym.nt A] ++ ofTerminals w) := by
              simpa [← hγ, List.append_assoc] using hEq
            exact List.append_cancel_left h1
          have htake := congrArg (List.take δ₁.length) hrem
          rw [List.take_append_of_le_length hδ₁_le, List.append_assoc, List.append_assoc,
              List.take_left] at htake
          exact htake
        rcases List.getElem_of_mem hp with ⟨j, hjlt, hj⟩
        let jf : Fin G.prods.length := ⟨j, hjlt⟩
        have hjf : G.prods[jf] = p := hj
        refine ⟨⟨jf, ⟨δ₁.length, by rw [hjf]; omega⟩⟩, α', w', ?_, ?_⟩
        · simpa [LR0Item.rule, hjf] using hv
        · simp [LR0Item.seen, LR0Item.rule, hjf, hδ₁_eq, hγ]

omit [DecidableEq N] [DecidableEq T] in
/-- A symbol string `γ` is a viable prefix of `G` if and only if some `LR(0)` item is valid
for `γ`. -/
theorem isViablePrefix_iff_exists_itemValid (G : LRGrammar N T) (γ : List (Sym N T)) :
    IsViablePrefix G γ ↔ ∃ it : LR0Item G, ItemValid G γ it := by
  constructor
  · rintro ⟨α, p, w, ⟨hp, hderiv⟩, hpre⟩
    by_cases hle : α.length ≤ γ.length
    · rcases hpre with ⟨ρ, hEq⟩
      have hα_pre : α <+: γ := by
        have htake := congrArg (List.take α.length) hEq
        rw [List.take_append_of_le_length hle, List.take_left] at htake
        exact ⟨γ.drop α.length, by
          have hd := List.take_append_drop α.length γ
          rwa [htake] at hd⟩
      rcases hα_pre with ⟨β₁, hγ⟩
      have hβ₁_pre : β₁ <+: p.rhs := by
        have h1 : α ++ (β₁ ++ ρ) = α ++ p.rhs := by simpa [← hγ, List.append_assoc] using hEq
        exact ⟨ρ, List.append_cancel_left h1⟩
      rcases hβ₁_pre with ⟨β₂, hp_rhs⟩
      rcases List.getElem_of_mem hp with ⟨j, hjlt, hj⟩
      let jf : Fin G.prods.length := ⟨j, hjlt⟩
      have hjf : G.prods[jf] = p := hj
      refine ⟨⟨jf, ⟨β₁.length, by rw [hjf, ← hp_rhs, List.length_append]; omega⟩⟩,
        α, w, ?_, ?_⟩
      · simpa [LR0Item.rule, hjf] using hderiv
      · simp [LR0Item.seen, LR0Item.rule, hjf, ← hp_rhs, hγ]
    · have hlt : γ.length < α.length := Nat.lt_of_not_ge hle
      have hpre_α : γ <+: α := by
        rcases hpre with ⟨ρ, hEq⟩
        have htake := congrArg (List.take γ.length) hEq
        rw [List.take_left, List.take_append_of_le_length (Nat.le_of_lt hlt)] at htake
        exact ⟨α.drop γ.length, by
          have hd := List.take_append_drop γ.length α
          rwa [← htake] at hd⟩
      exact exists_itemValid_of_strict_prefix G hderiv α p.lhs w γ rfl hpre_α hlt
  · rintro ⟨it, α, w, hderiv, rfl⟩
    exact ⟨α, it.rule, w, ⟨it.rule_mem, hderiv⟩,
      ⟨it.rest, by rw [List.append_assoc, it.seen_append_rest]⟩⟩

/-- The canonical `LR(0)` automaton `lr0Automaton G` accepts exactly the viable prefixes of `G`. -/
theorem lr0Automaton_accepts_iff_viablePrefix (G : LRGrammar N T) (γ : List (Sym N T)) :
    γ ∈ (lr0Automaton G).accepts ↔ IsViablePrefix G γ := by
  change ((lr0Automaton G).eval γ).Nonempty ↔ IsViablePrefix G γ
  rw [isViablePrefix_iff_exists_itemValid]
  constructor
  · rintro ⟨it, hit⟩
    exact ⟨it, (mem_lr0Automaton_eval_iff_itemValid G γ it).mp hit⟩
  · rintro ⟨it, hval⟩
    exact ⟨it, (mem_lr0Automaton_eval_iff_itemValid G γ it).mpr hval⟩

/-- **Knuth's Viable-Prefix Regularity Theorem (1965):** For every context-free grammar `G`
(with no `LR` or productivity assumptions), the set of viable prefixes of `G` is a regular
language constructively recognized by the finite-state DFA `lr0Automaton G`. -/
theorem knuth65_viable_prefixes_regular (G : LRGrammar N T) :
    ∃ (Q : Type) (_ : Fintype Q) (M : DFA (Sym N T) Q),
      M.accepts = { γ | IsViablePrefix G γ } := by
  refine ⟨Finset (LR0Item G), inferInstance, lr0Automaton G, ?_⟩
  ext γ
  exact lr0Automaton_accepts_iff_viablePrefix G γ

end ViablePrefixRegularity

/-! ## Section 2: Exact Reachability and Conflict-Freeness of Canonical `LR(k)` Item-Set DFAs -/

section LRkAutomatonCharacterization

variable {N T : Type} [DecidableEq N] [Fintype T] [DecidableEq T]

private theorem closureKStep_infl (G : LRGrammar N T) (k : ℕ)
    (seed I : Finset (LRkItem G k)) :
    I ⊆ closureKStep G k seed I := by
  intro it hit
  simp only [closureKStep, Finset.mem_union]
  exact Or.inl (Or.inr hit)

private theorem closureKStep_mono (G : LRGrammar N T) (k : ℕ)
    (seed : Finset (LRkItem G k)) :
    Monotone (closureKStep G k seed) := by
  intro I₁ I₂ hsub x hx
  simp only [closureKStep, Finset.mem_union, Finset.mem_biUnion] at hx ⊢
  rcases hx with (hseed | hI) | ⟨it, hit, hgen⟩
  · exact Or.inl (Or.inl hseed)
  · exact Or.inl (Or.inr (hsub hI))
  · exact Or.inr ⟨it, hsub hit, hgen⟩

/-- Every seed item belongs to `closureK G k seed`. -/
theorem subset_closureK (G : LRGrammar N T) (k : ℕ) (seed : Finset (LRkItem G k)) :
    seed ⊆ closureK G k seed := by
  intro it hit
  rw [closureK, ← lfpFinset_fixed (closureKStep G k seed) (closureKStep_infl G k seed)]
  simp only [closureKStep, Finset.mem_union]
  exact Or.inl (Or.inl hit)

/-- `closureK G k seed` is closed under exact `FIRST_k` lookahead propagation. -/
theorem closureK_closed (G : LRGrammar N T) (k : ℕ) (seed : Finset (LRkItem G k))
    {it : LRkItem G k} (hit : it ∈ closureK G k seed) {B : Option N}
    {β₂ : List (Sym (Option N) T)} (hrest : it.core.rest = Sym.nt B :: β₂)
    {v : Lookahead k T} (hv : v ∈ firstKSet (augment G) k β₂)
    {i : Fin (augment G).prods.length} (hlhs : ((augment G).prods[i]).lhs = B) :
    (⟨LR0Item.initial (augment G) i, concatK k v it.lookahead⟩ : LRkItem G k) ∈
      closureK G k seed := by
  rw [closureK, ← lfpFinset_fixed (closureKStep G k seed) (closureKStep_infl G k seed)]
  simp only [closureKStep, Finset.mem_union, Finset.mem_biUnion]
  right
  refine ⟨it, hit, ?_⟩
  rw [hrest]
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  exact ⟨i, hlhs, concatK k v it.lookahead, ⟨v, hv, rfl⟩, rfl⟩

/-- Leastness of `closureK G k seed`. -/
theorem closureK_least (G : LRGrammar N T) (k : ℕ) (seed target : Finset (LRkItem G k))
    (hseed : seed ⊆ target)
    (hclosed : ∀ it ∈ target, ∀ B β₂, it.core.rest = Sym.nt B :: β₂ →
      ∀ v ∈ firstKSet (augment G) k β₂, ∀ i : Fin (augment G).prods.length,
        ((augment G).prods[i]).lhs = B →
          (⟨LR0Item.initial (augment G) i, concatK k v it.lookahead⟩ : LRkItem G k) ∈ target) :
    closureK G k seed ⊆ target := by
  apply lfpFinset_least (closureKStep G k seed) (closureKStep_mono G k seed)
  intro x hx
  simp only [closureKStep, Finset.mem_union, Finset.mem_biUnion] at hx
  rcases hx with (hs | ht) | ⟨it, hit, hgen⟩
  · exact hseed hs
  · exact ht
  · cases hrest : it.core.rest with
    | nil => rw [hrest] at hgen; exact False.elim (Finset.notMem_empty x hgen)
    | cons sym β₂ =>
        rw [hrest] at hgen
        cases sym with
        | tm a => exact False.elim (Finset.notMem_empty x hgen)
        | nt B =>
            simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_image] at hgen
            rcases hgen with ⟨i, hi, _, ⟨v, hv, rfl⟩, rfl⟩
            exact hclosed it hit B β₂ hrest v hv i hi

/-- Evaluating `lrkAutomaton G k` on `γ ++ [X]` applies `gotoK G k` to the state reached on `γ`. -/
theorem lrkAutomaton_eval_append_singleton (G : LRGrammar N T) (k : ℕ)
    (γ : List (Sym (Option N) T)) (X : Sym (Option N) T) :
    (lrkAutomaton G k).eval (γ ++ [X]) = gotoK G k ((lrkAutomaton G k).eval γ) X := by
  simp [DFA.eval, DFA.evalFrom, List.foldl_append, lrkAutomaton]

/-- `ItemKValid` is preserved by `LR(k)` closure steps. -/
theorem itemKValid_closure_step (G : LRGrammar N T) (k : ℕ)
    {γ : List (Sym (Option N) T)} {it : LRkItem G k} (hval : ItemKValid G k γ it)
    {B : Option N} {β₂ : List (Sym (Option N) T)} (hrest : it.core.rest = Sym.nt B :: β₂)
    {v : Lookahead k T} (hv : v ∈ firstKSet (augment G) k β₂)
    {i : Fin (augment G).prods.length} (hlhs : ((augment G).prods[i]).lhs = B) :
    ItemKValid G k γ ⟨LR0Item.initial (augment G) i, concatK k v it.lookahead⟩ := by
  rcases hval with ⟨α, w, hderiv, rfl, hla⟩
  rcases (mem_firstKSet_iff (augment G) k β₂ v).mp hv with ⟨w₂, hw₂, rfl⟩
  have hrhs : it.core.rule.rhs = it.core.seen ++ [Sym.nt B] ++ β₂ := by
    have h1 := it.core.seen_append_rest
    rw [hrest] at h1
    simpa [List.append_assoc] using h1.symm
  have hstep : RightmostStep (augment G) (α ++ [Sym.nt it.core.rule.lhs] ++ ofTerminals w)
      (α ++ it.core.seen ++ [Sym.nt B] ++ (β₂ ++ ofTerminals w)) := by
    refine ⟨α, it.core.rule, w, it.core.rule_mem, rfl, ?_⟩
    rw [hrhs]
    simp [List.append_assoc]
  have hd1 : RightmostDeriv (augment G) [Sym.nt none]
      ((α ++ it.core.seen ++ [Sym.nt B]) ++ (β₂ ++ ofTerminals w)) :=
    RightmostDeriv.snoc hderiv (by simpa [List.append_assoc] using hstep)
  have hd2 : RightmostDeriv (augment G)
      ((α ++ it.core.seen ++ [Sym.nt B]) ++ (β₂ ++ ofTerminals w))
      ((α ++ it.core.seen ++ [Sym.nt B]) ++ ofTerminals (w₂ ++ w)) := by
    rw [ofTerminals_append]
    exact (hw₂.append_ofTerminals_right w).append_left (α ++ it.core.seen ++ [Sym.nt B])
  refine ⟨α ++ it.core.seen, w₂ ++ w, ?_, ?_, ?_⟩
  · have hcomb := hd1.trans hd2
    have hlhs' : (LR0Item.initial (augment G) i).rule.lhs = B := hlhs
    rw [hlhs']
    simpa [List.append_assoc] using hcomb
  · simp [LR0Item.initial, LR0Item.seen]
  · rw [← hla, concatK_toLookahead]

/-- **Soundness of `lrkAutomaton`:** Every item in `(lrkAutomaton G k).eval γ` is semantically
valid for `γ`. -/
theorem mem_lrkAutomaton_eval_sound (G : LRGrammar N T) (k : ℕ) :
    ∀ (γ : List (Sym (Option N) T)) (it : LRkItem G k),
      it ∈ (lrkAutomaton G k).eval γ → ItemKValid G k γ it := by
  classical
  intro γ
  refine List.reverseRecOn γ ?_ ?_
  · intro it hit
    let valid0 : Finset (LRkItem G k) := Finset.univ.filter (fun x => ItemKValid G k [] x)
    have hsub : lrkStartState G k ⊆ valid0 := by
      apply closureK_least G k _ valid0
      · intro x hx
        simp only [Finset.mem_singleton] at hx
        subst hx
        simp only [valid0, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨[], [], ?_, ?_, ?_⟩
        · simpa [lrkStartItem, LR0Item.initial, LR0Item.rule, augment] using
            RightmostDeriv.refl [Sym.nt (none : Option N)]
        · simp [lrkStartItem, LR0Item.initial, LR0Item.seen]
        · exact Subtype.ext (by simp [lrkStartItem, toLookahead, emptyLookahead, firstK])
      · intro x hx B β₂ hrest v hv i hlhs
        simp only [valid0, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact itemKValid_closure_step G k hx hrest hv hlhs
    have hv := hsub hit
    simp only [valid0, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact hv
  · intro γ X ih it hit
    rw [lrkAutomaton_eval_append_singleton] at hit
    let validX : Finset (LRkItem G k) := Finset.univ.filter (fun x => ItemKValid G k (γ ++ [X]) x)
    have hsub : gotoK G k ((lrkAutomaton G k).eval γ) X ⊆ validX := by
      apply closureK_least G k _ validX
      · intro x hx
        simp only [Finset.mem_biUnion] at hx
        rcases hx with ⟨prev, hprev, hgen⟩
        split_ifs at hgen with hlt hget
        · simp only [Finset.mem_singleton] at hgen
          subst hgen
          rcases ih prev hprev with ⟨α, w, hd, hγ, hla⟩
          simp only [validX, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨α, w, hd, ?_, hla⟩
          have hrest : prev.core.rest = X :: prev.core.rule.rhs.drop (prev.core.dot.val + 1) := by
            rw [LR0Item.rest, List.drop_eq_getElem_cons hlt, hget]
          rcases prev.core.advance_seen hrest with ⟨hlt', hseen, _⟩
          have heq_adv : prev.core.advance hlt = prev.core.advance hlt' := rfl
          rw [heq_adv, hseen, hγ, List.append_assoc]
        · exact False.elim (Finset.notMem_empty x hgen)
        · exact False.elim (Finset.notMem_empty x hgen)
      · intro x hx B β₂ hrest v hv i hlhs
        simp only [validX, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact itemKValid_closure_step G k hx hrest hv hlhs
    have hv := hsub hit
    simp only [validX, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact hv

/-- Shifting an `LR(k)` item by `m` consecutive symbols along its RHS keeps it in the
`lrkAutomaton` state with the same lookahead. -/
theorem advance_chain_mem_lrkAutomaton (G : LRGrammar N T) (k : ℕ)
    (i : Fin (augment G).prods.length) (la : Lookahead k T) :
    ∀ (m d : ℕ) (γ : List (Sym (Option N) T)) (hdm : d + m ≤ ((augment G).prods[i]).rhs.length),
      (⟨⟨i, ⟨d, by omega⟩⟩, la⟩ : LRkItem G k) ∈ (lrkAutomaton G k).eval γ →
      (⟨⟨i, ⟨d + m, by omega⟩⟩, la⟩ : LRkItem G k) ∈
        (lrkAutomaton G k).eval (γ ++ (((augment G).prods[i]).rhs.drop d).take m)
  | 0, d, γ, _, hit => by simpa using hit
  | m + 1, d, γ, hdm, hit => by
      have hlt : d < ((augment G).prods[i]).rhs.length := by omega
      let X : Sym (Option N) T := ((augment G).prods[i]).rhs[d]
      have h1 : (⟨⟨i, ⟨d + 1, by omega⟩⟩, la⟩ : LRkItem G k) ∈
          (lrkAutomaton G k).eval (γ ++ [X]) := by
        rw [lrkAutomaton_eval_append_singleton]
        apply subset_closureK
        simp only [Finset.mem_biUnion]
        refine ⟨⟨⟨i, ⟨d, by omega⟩⟩, la⟩, hit, ?_⟩
        simp only [LR0Item.rule, hlt, ↓reduceDIte, X, ↓reduceIte, Finset.mem_singleton]
        rfl
      have ih := advance_chain_mem_lrkAutomaton G k i la m (d + 1) (γ ++ [X]) (by omega) h1
      have hlist : (((augment G).prods[i]).rhs.drop d).take (m + 1) =
          X :: (((augment G).prods[i]).rhs.drop (d + 1)).take m := by
        rw [List.drop_eq_getElem_cons hlt, List.take_succ_cons]
      have hitem : (⟨⟨i, ⟨d + 1 + m, by omega⟩⟩, la⟩ : LRkItem G k) =
          (⟨⟨i, ⟨d + (m + 1), by omega⟩⟩, la⟩ : LRkItem G k) := by
        congr 1; congr 1; apply Fin.ext; dsimp; omega
      rw [hlist]
      simpa [List.append_assoc, hitem] using ih

private theorem lrkAutomaton_eval_closed (G : LRGrammar N T) (k : ℕ)
    (α : List (Sym (Option N) T)) {it : LRkItem G k} (hit : it ∈ (lrkAutomaton G k).eval α)
    {B : Option N} {β₂ : List (Sym (Option N) T)} (hrest : it.core.rest = Sym.nt B :: β₂)
    {v : Lookahead k T} (hv : v ∈ firstKSet (augment G) k β₂)
    {i : Fin (augment G).prods.length} (hlhs : ((augment G).prods[i]).lhs = B) :
    (⟨LR0Item.initial (augment G) i, concatK k v it.lookahead⟩ : LRkItem G k) ∈
      (lrkAutomaton G k).eval α := by
  cases α using List.reverseRecOn with
  | nil => exact closureK_closed G k _ hit hrest hv hlhs
  | append_singleton α' X =>
      rw [lrkAutomaton_eval_append_singleton] at hit ⊢
      exact closureK_closed G k _ hit hrest hv hlhs

/-- Generalized completeness lemma for initial `LR(k)` items: whenever
`S' ⇒*_rm α A η` and `η ⇒*_rm ofTerminals wη`, every initial item `[A → • β, toLookahead k wη]`
belongs to `(lrkAutomaton G k).eval α`. -/
theorem initial_mem_lrkAutomaton_of_deriv (G : LRGrammar N T) (k : ℕ) :
    ∀ {u : List (Sym (Option N) T)}, RightmostDeriv (augment G) [Sym.nt none] u →
      ∀ (α η : List (Sym (Option N) T)) (A : Option N) (wη : List T),
        u = α ++ [Sym.nt A] ++ η →
        RightmostDeriv (augment G) η (ofTerminals wη) →
        ∀ i : Fin (augment G).prods.length, ((augment G).prods[i]).lhs = A →
          (⟨LR0Item.initial (augment G) i, toLookahead k wη⟩ : LRkItem G k) ∈
            (lrkAutomaton G k).eval α := by
  intro u hu
  induction hu with
  | refl =>
      intro α η A wη hEq hwη i hlhs
      have hlen := congrArg List.length hEq
      simp only [List.length_append, List.length_singleton] at hlen
      have hα : α = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hη : η = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hα; subst hη
      simp only [List.nil_append, List.append_nil, List.cons.injEq, Sym.nt.injEq,
        and_true] at hEq
      have hw0 : wη = [] := by
        have hnil := rightmostDeriv_ofTerminals_eq (w := []) hwη
        exact ofTerminals_injective hnil
      subst hw0
      -- The only production of `augment G` with `lhs = none` is index 0!
      have hi0 : i = ⟨0, by simp [augment]⟩ := by
        cases i with | mk idx hlt =>
        cases idx with
        | zero => rfl
        | succ m =>
            exfalso
            have hlhs' : ((augment G).prods[m + 1]'hlt).lhs = A := hlhs
            simp only [augment, List.getElem_cons_succ, List.getElem_map, liftProd] at hlhs'
            rw [← hlhs'] at hEq
            cases hEq
      subst hi0
      change (⟨LR0Item.initial (augment G) ⟨0, _⟩, toLookahead k []⟩ : LRkItem G k) ∈
        lrkStartState G k
      have hla : toLookahead (T := T) k [] = emptyLookahead k :=
        Subtype.ext (by simp [toLookahead, emptyLookahead, firstK])
      rw [hla]
      exact subset_closureK G k _ (Finset.mem_singleton_self _)
  | @snoc v z hv hstep ih =>
      intro α η A wη hEq hwη i hlhs
      rcases hstep with ⟨α', p, w', hp, rfl, rfl⟩
      by_cases hle : α'.length ≤ α.length
      · have hlt_rhs : α.length < (α' ++ p.rhs).length := by
          by_contra hge
          have hge' : (α' ++ p.rhs).length ≤ α.length := Nat.le_of_not_lt hge
          have hdrop := congrArg (List.drop (α' ++ p.rhs).length) hEq
          rw [List.drop_left] at hdrop
          have hmem : Sym.nt A ∈ ofTerminals (N := Option N) w' := by
            rw [hdrop, List.append_assoc, List.drop_append_of_le_length hge']
            simp
          exact not_nt_mem_ofTerminals A w' hmem
        have hα'_pre : α' <+: α := by
          have htake := congrArg (List.take α'.length) hEq
          rw [List.append_assoc, List.take_left, List.append_assoc,
              List.take_append_of_le_length hle] at htake
          exact ⟨α.drop α'.length, by
            have hd := List.take_append_drop α'.length α
            rwa [← htake] at hd⟩
        rcases hα'_pre with ⟨δ₁, hα⟩
        have hδ₁_lt : δ₁.length < p.rhs.length := by
          rw [← hα, List.length_append] at hlt_rhs
          rw [List.length_append] at hlt_rhs
          omega
        have hrem : p.rhs ++ ofTerminals w' = δ₁ ++ [Sym.nt A] ++ η := by
          have h1 : α' ++ (p.rhs ++ ofTerminals w') = α' ++ (δ₁ ++ [Sym.nt A] ++ η) := by
            simpa [← hα, List.append_assoc] using hEq
          exact List.append_cancel_left h1
        have hδ₁_pre : δ₁ ++ [Sym.nt A] <+: p.rhs := by
          have hlen1 : (δ₁ ++ [Sym.nt A]).length ≤ p.rhs.length := by simp; omega
          have htake := congrArg (List.take (δ₁ ++ [Sym.nt A]).length) hrem
          rw [List.take_append_of_le_length hlen1, List.take_left] at htake
          exact ⟨p.rhs.drop (δ₁ ++ [Sym.nt A]).length, by
            have hd := List.take_append_drop (δ₁ ++ [Sym.nt A]).length p.rhs
            rwa [htake] at hd⟩
        rcases hδ₁_pre with ⟨δ₂, hp_rhs⟩
        have hη_eq : η = δ₂ ++ ofTerminals w' := by
          have h1 : (δ₁ ++ [Sym.nt A]) ++ (δ₂ ++ ofTerminals w') =
              (δ₁ ++ [Sym.nt A]) ++ η := by
            simpa [← hp_rhs, List.append_assoc] using hrem
          exact (List.append_cancel_left h1).symm
        rw [hη_eq] at hwη
        rcases rightmostDeriv_append_to_ofTerminals hwη with ⟨wδ, ww', hwη_eq, hwδ, hww'⟩
        have hww'_eq : ww' = w' := ofTerminals_injective (rightmostDeriv_ofTerminals_eq hww')
        rw [hww'_eq] at hwη_eq
        rcases List.getElem_of_mem hp with ⟨j, hjlt, hj⟩
        let jf : Fin (augment G).prods.length := ⟨j, hjlt⟩
        have hjf : (augment G).prods[jf] = p := hj
        have hinit : (⟨LR0Item.initial (augment G) jf, toLookahead k w'⟩ : LRkItem G k) ∈
            (lrkAutomaton G k).eval α' :=
          ih α' (ofTerminals w') p.lhs w' rfl (RightmostDeriv.refl _) jf (by rw [hjf])
        have hdm : 0 + δ₁.length ≤ ((augment G).prods[jf]).rhs.length := by
          rw [hjf, ← hp_rhs]; simp
        have hshift := advance_chain_mem_lrkAutomaton G k jf (toLookahead k w')
          δ₁.length 0 α' hdm hinit
        have htake_rhs : (((augment G).prods[jf]).rhs.drop 0).take δ₁.length = δ₁ := by
          rw [hjf, ← hp_rhs]; simp [List.append_assoc]
        rw [htake_rhs, hα] at hshift
        have hrest_item :
            (⟨⟨jf, ⟨0 + δ₁.length, by omega⟩⟩,
              toLookahead k w'⟩ : LRkItem G k).core.rest = Sym.nt A :: δ₂ := by
          simp only [LR0Item.rest, LR0Item.rule, hjf, ← hp_rhs, Nat.zero_add, List.append_assoc]
          simp
        have hv_mem : toLookahead k wδ ∈ firstKSet (augment G) k δ₂ :=
          (mem_firstKSet_iff (augment G) k δ₂ _).mpr ⟨wδ, hwδ, rfl⟩
        have hcl := lrkAutomaton_eval_closed G k α hshift hrest_item hv_mem hlhs
        have hla_eq : concatK k (toLookahead k wδ) (toLookahead k w') = toLookahead k wη := by
          rw [hwη_eq, concatK_toLookahead]
        simpa [hla_eq] using hcl
      · have hlt : α.length < α'.length := Nat.lt_of_not_ge hle
        have hpre : α ++ [Sym.nt A] <+: α' := by
          have hlen1 : (α ++ [Sym.nt A]).length ≤ α'.length := by simp; omega
          have htake := congrArg (List.take (α ++ [Sym.nt A]).length) hEq
          rw [List.append_assoc, List.take_append_of_le_length hlen1,
              List.take_left] at htake
          exact ⟨α'.drop (α ++ [Sym.nt A]).length, by
            have hd := List.take_append_drop (α ++ [Sym.nt A]).length α'
            rwa [htake] at hd⟩
        rcases hpre with ⟨ρ, hα'⟩
        have hη_eq : η = ρ ++ p.rhs ++ ofTerminals w' := by
          have h1 : (α ++ [Sym.nt A]) ++ (ρ ++ p.rhs ++ ofTerminals w') =
              (α ++ [Sym.nt A]) ++ η := by
            simpa [← hα', List.append_assoc] using hEq
          exact (List.append_cancel_left h1).symm
        have hstep_η : RightmostStep (augment G) (ρ ++ [Sym.nt p.lhs] ++ ofTerminals w') η :=
          ⟨ρ, p, w', hp, rfl, hη_eq⟩
        exact ih α (ρ ++ [Sym.nt p.lhs] ++ ofTerminals w') A wη
          (by rw [← hα']; simp [List.append_assoc]) (RightmostDeriv.head hstep_η hwη) i hlhs

/-- **Completeness of `lrkAutomaton`:** Every valid `LR(k)` item for `γ` belongs to
`(lrkAutomaton G k).eval γ`. -/
theorem mem_lrkAutomaton_eval_complete (G : LRGrammar N T) (k : ℕ)
    {γ : List (Sym (Option N) T)} {it : LRkItem G k} (hval : ItemKValid G k γ it) :
    it ∈ (lrkAutomaton G k).eval γ := by
  rcases hval with ⟨α, w, hderiv, rfl, hla⟩
  have hinit := initial_mem_lrkAutomaton_of_deriv G k hderiv α (ofTerminals w)
    it.core.rule.lhs w rfl (RightmostDeriv.refl _) it.core.ruleIdx rfl
  rw [hla] at hinit
  have hshift := advance_chain_mem_lrkAutomaton G k it.core.ruleIdx it.lookahead
    it.core.dot.val 0 α (by have := it.core.dot.isLt; omega) hinit
  have hitem : (⟨⟨it.core.ruleIdx, ⟨0 + it.core.dot.val, by have := it.core.dot.isLt; omega⟩⟩,
      it.lookahead⟩ : LRkItem G k) = it := by
    cases it with | mk core la =>
    cases core with | mk idx d =>
    congr 1; congr 1; exact Fin.ext (Nat.zero_add d.val)
  simpa [LR0Item.seen, LR0Item.rule, hitem] using hshift

/-- **Exact Item-Set Equivalence for `lrkAutomaton`:**
`it ∈ (lrkAutomaton G k).eval γ ↔ ItemKValid G k γ it`. -/
theorem mem_lrkAutomaton_eval_iff_itemKValid (G : LRGrammar N T) (k : ℕ)
    (γ : List (Sym (Option N) T)) (it : LRkItem G k) :
    it ∈ (lrkAutomaton G k).eval γ ↔ ItemKValid G k γ it :=
  ⟨mem_lrkAutomaton_eval_sound G k γ it, mem_lrkAutomaton_eval_complete G k⟩

/-! ### Decidable Reachability and Conflict-Freeness (`IsLRk G k ↔ LRkConflictFree G k`) -/

/-- All grammar symbols occurring on the right-hand side of any production in `augment G`. -/
def activeSyms (G : LRGrammar N T) : Finset (Sym (Option N) T) :=
  ((augment G).prods.flatMap ProdRule.rhs).toFinset

/-- Stepping `gotoK` on any symbol not in `activeSyms G` yields the empty item set. -/
theorem gotoK_eq_empty_of_not_mem_activeSyms (G : LRGrammar N T) (k : ℕ)
    (I : Finset (LRkItem G k)) {X : Sym (Option N) T} (hX : X ∉ activeSyms G) :
    gotoK G k I X = ∅ := by
  have hker : (I.biUnion fun it =>
      if h : it.core.dot.val < it.core.rule.rhs.length then
        if it.core.rule.rhs[it.core.dot.val] = X then
          ({⟨it.core.advance h, it.lookahead⟩} : Finset (LRkItem G k))
        else ∅
      else ∅) = ∅ := by
    ext y
    simp only [Finset.mem_biUnion, Finset.notMem_empty, iff_false, not_exists, not_and]
    intro it _
    split_ifs with hlt hget
    · exfalso
      apply hX
      simp only [activeSyms, List.mem_toFinset, List.mem_flatMap]
      exact ⟨it.core.rule, it.core.rule_mem, hget ▸ List.getElem_mem hlt⟩
    · exact Finset.notMem_empty y
    · exact Finset.notMem_empty y
  rw [gotoK, hker]
  exact Finset.subset_empty.mp (closureK_least G k ∅ ∅ (Finset.Subset.refl _)
    (fun _ h => False.elim (Finset.notMem_empty _ h)))

/-- One step of the monotone reachable-state closure for `lrkAutomaton G k`. -/
def lrkReachStep (G : LRGrammar N T) (k : ℕ)
    (S : Finset (Finset (LRkItem G k))) : Finset (Finset (LRkItem G k)) :=
  insert (lrkStartState G k) S ∪ S.biUnion fun q =>
    ((activeSyms G).image (gotoK G k q)).filter Finset.Nonempty

private theorem lrkReachStep_infl (G : LRGrammar N T) (k : ℕ)
    (S : Finset (Finset (LRkItem G k))) :
    S ⊆ lrkReachStep G k S := by
  intro q hq
  simp only [lrkReachStep, Finset.mem_union, Finset.mem_insert]
  exact Or.inl (Or.inr hq)

private theorem lrkReachStep_mono (G : LRGrammar N T) (k : ℕ) :
    Monotone (lrkReachStep G k) := by
  intro S₁ S₂ hsub q hq
  simp only [lrkReachStep, Finset.mem_union, Finset.mem_insert, Finset.mem_biUnion,
    Finset.mem_filter, Finset.mem_image] at hq ⊢
  rcases hq with (rfl | h1) | ⟨p, hp, ⟨X, hX, rfl⟩, hne⟩
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr (hsub h1))
  · exact Or.inr ⟨p, hsub hp, ⟨X, hX, rfl⟩, hne⟩

/-- The exact finite set of nonempty reachable states of `lrkAutomaton G k`. -/
def lrkReachableStates (G : LRGrammar N T) (k : ℕ) : Finset (Finset (LRkItem G k)) :=
  lfpFinset (lrkReachStep G k)

/-- Exact characterization of `lrkReachableStates G k`: a state belongs to it iff it is
nonempty and reachable by some prefix `γ`. -/
theorem mem_lrkReachableStates_iff (G : LRGrammar N T) (k : ℕ)
    (q : Finset (LRkItem G k)) :
    q ∈ lrkReachableStates G k ↔ q.Nonempty ∧ ∃ γ, (lrkAutomaton G k).eval γ = q := by
  constructor
  · intro hq
    classical
    let target : Finset (Finset (LRkItem G k)) :=
      Finset.univ.filter fun r => r.Nonempty ∧ ∃ γ, (lrkAutomaton G k).eval γ = r
    have hsub : lrkReachableStates G k ⊆ target := by
      apply lfpFinset_least (lrkReachStep G k) (lrkReachStep_mono G k)
      intro r hr
      simp only [lrkReachStep, Finset.mem_union, Finset.mem_insert, Finset.mem_biUnion,
        Finset.mem_filter, Finset.mem_image] at hr
      rcases hr with (rfl | h1) | ⟨p, hp, ⟨X, _, rfl⟩, hne⟩
      · simp only [target, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨lrkStartItem G k, subset_closureK G k _ (Finset.mem_singleton_self _)⟩,
          [], rfl⟩
      · exact h1
      · simp only [target, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rcases hp with ⟨_, γ, hγ⟩
        exact ⟨hne, γ ++ [X], by rw [lrkAutomaton_eval_append_singleton, hγ]⟩
    have ht := hsub hq
    simp only [target, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    exact ht
  · rintro ⟨hne, γ, rfl⟩
    induction γ using List.reverseRecOn with
    | nil =>
        rw [lrkReachableStates, ← lfpFinset_fixed (lrkReachStep G k) (lrkReachStep_infl G k)]
        simp [lrkReachStep, DFA.eval, lrkAutomaton]
    | append_singleton γ X ih =>
        rw [lrkAutomaton_eval_append_singleton] at hne ⊢
        have hX : X ∈ activeSyms G := by
          by_contra hnot
          rw [gotoK_eq_empty_of_not_mem_activeSyms G k _ hnot] at hne
          exact Finset.not_nonempty_empty hne
        have hne_prev : ((lrkAutomaton G k).eval γ).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          rw [hemp] at hne
          have h0 : gotoK G k ∅ X = ∅ := by
            rw [gotoK]
            have : (∅ : Finset (LRkItem G k)).biUnion (fun it =>
                if h : it.core.dot.val < it.core.rule.rhs.length then
                  if it.core.rule.rhs[it.core.dot.val] = X then
                    ({⟨it.core.advance h, it.lookahead⟩} : Finset (LRkItem G k))
                  else ∅
                else ∅) = ∅ := by simp
            rw [this]
            exact Finset.subset_empty.mp (closureK_least G k ∅ ∅ (Finset.Subset.refl _)
              (fun _ h => False.elim (Finset.notMem_empty _ h)))
          rw [h0] at hne
          exact Finset.not_nonempty_empty hne
        have hprev := ih hne_prev
        rw [lrkReachableStates, ← lfpFinset_fixed (lrkReachStep G k) (lrkReachStep_infl G k)]
        simp only [lrkReachStep, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_image]
        exact Or.inr ⟨(lrkAutomaton G k).eval γ, hprev, ⟨X, hX, rfl⟩, hne⟩

/-- Helper predicate testing whether an optional next symbol is a terminal. -/
def isNextSymTerminal {N T : Type} : Option (Sym N T) → Bool
  | some (.tm _) => true
  | _ => false

/-- Propositional conflict-freeness on a single `LR(k)` item set `q`:
1. No Reduce-Reduce conflict: two complete items with the same lookahead have the same rule.
2. No Shift-Reduce conflict: no complete item shares its lookahead with `u ⊕_k it₂.lookahead`
   for any terminal-shifting item `it₂ ∈ q` and `u ∈ firstKSet (augment G) k it₂.core.rest`. -/
def LRkStateConflictFree (G : LRGrammar N T) (k : ℕ) (q : Finset (LRkItem G k)) : Prop :=
  (∀ it₁ ∈ q, ∀ it₂ ∈ q,
    it₁.core.isComplete = true → it₂.core.isComplete = true →
    it₁.lookahead = it₂.lookahead → it₁.core.rule = it₂.core.rule) ∧
  (∀ it₁ ∈ q, ∀ it₂ ∈ q,
    it₁.core.isComplete = true →
    isNextSymTerminal it₂.core.nextSym = true →
    ∀ u ∈ firstKSet (augment G) k it₂.core.rest,
      concatK k u it₂.lookahead ≠ it₁.lookahead)

/-- Decidable conflict-freeness predicate on a single `LR(k)` item set `q`. -/
def lrkStateConflictFreeBool (G : LRGrammar N T) (k : ℕ)
    (q : Finset (LRkItem G k)) : Bool :=
  let noRR : Bool :=
    (q.filter fun it₁ => it₁.core.isComplete).card ==
      ((q.filter fun it₁ => it₁.core.isComplete).filter fun it₁ =>
        decide (∀ it₂ ∈ q,
          it₂.core.isComplete = true → it₁.lookahead = it₂.lookahead →
            it₁.core.rule = it₂.core.rule)).card
  let noSR : Bool :=
    (q.filter fun it₁ => it₁.core.isComplete).card ==
      ((q.filter fun it₁ => it₁.core.isComplete).filter fun it₁ =>
        decide (∀ it₂ ∈ q,
          isNextSymTerminal it₂.core.nextSym = true →
          ∀ u ∈ firstKSet (augment G) k it₂.core.rest,
            concatK k u it₂.lookahead ≠ it₁.lookahead)).card
  noRR && noSR

private theorem lrkStateConflictFreeBool_iff (G : LRGrammar N T) (k : ℕ)
    (q : Finset (LRkItem G k)) :
    lrkStateConflictFreeBool G k q = true ↔ LRkStateConflictFree G k q := by
  unfold lrkStateConflictFreeBool LRkStateConflictFree
  simp only [Bool.and_eq_true, beq_iff_eq]
  have hcard_eq : ∀ (s : Finset (LRkItem G k)) (p : LRkItem G k → Prop) [DecidablePred p],
      s.card = (s.filter p).card ↔ ∀ x ∈ s, p x := by
    intro s p _
    constructor
    · intro h x hx
      have hsub : s.filter p ⊆ s := Finset.filter_subset p s
      have heq : s.filter p = s := Finset.eq_of_subset_of_card_le hsub (le_of_eq h)
      have hx' : x ∈ s.filter p := heq.symm ▸ hx
      exact (Finset.mem_filter.mp hx').2
    · intro h
      have heq : s.filter p = s := Finset.filter_true_of_mem h
      rw [heq]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' := (hcard_eq (q.filter fun it₁ : LRkItem G k => it₁.core.isComplete = true)
      (fun it₁ : LRkItem G k => decide (∀ it₂ ∈ q, it₂.core.isComplete = true →
        it₁.lookahead = it₂.lookahead → it₁.core.rule = it₂.core.rule) = true)).mp h1
    have h2' := (hcard_eq (q.filter fun it₁ : LRkItem G k => it₁.core.isComplete = true)
      (fun it₁ : LRkItem G k => decide (∀ it₂ ∈ q, isNextSymTerminal it₂.core.nextSym = true →
        ∀ u ∈ firstKSet (augment G) k it₂.core.rest,
          concatK k u it₂.lookahead ≠ it₁.lookahead) = true)).mp h2
    refine ⟨fun it₁ hit₁ it₂ hit₂ hc₁ hc₂ hla => ?_, fun it₁ hit₁ it₂ hit₂ hc₁ htm u hu => ?_⟩
    · have hp := of_decide_eq_true (h1' it₁ (Finset.mem_filter.mpr ⟨hit₁, hc₁⟩))
      exact hp it₂ hit₂ hc₂ hla
    · have hp := of_decide_eq_true (h2' it₁ (Finset.mem_filter.mpr ⟨hit₁, hc₁⟩))
      exact hp it₂ hit₂ htm u hu
  · rintro ⟨h1, h2⟩
    constructor
    · exact (hcard_eq (q.filter fun it₁ : LRkItem G k => it₁.core.isComplete = true)
        (fun it₁ : LRkItem G k => decide (∀ it₂ ∈ q, it₂.core.isComplete = true →
          it₁.lookahead = it₂.lookahead → it₁.core.rule = it₂.core.rule) = true)).mpr
        (fun it₁ hit₁ => by
          rcases Finset.mem_filter.mp hit₁ with ⟨hm, hc₁⟩
          exact decide_eq_true (fun it₂ hit₂ hc₂ hla => h1 it₁ hm it₂ hit₂ hc₁ hc₂ hla))
    · exact (hcard_eq (q.filter fun it₁ : LRkItem G k => it₁.core.isComplete = true)
        (fun it₁ : LRkItem G k => decide (∀ it₂ ∈ q, isNextSymTerminal it₂.core.nextSym = true →
          ∀ u ∈ firstKSet (augment G) k it₂.core.rest,
            concatK k u it₂.lookahead ≠ it₁.lookahead) = true)).mpr
        (fun it₁ hit₁ => by
          rcases Finset.mem_filter.mp hit₁ with ⟨hm, hc₁⟩
          exact decide_eq_true (fun it₂ hit₂ htm u hu => h2 it₁ hm it₂ hit₂ hc₁ htm u hu))

/-- Computable decision procedure for Knuth's `LR(k)` property: checks that every reachable
state of `lrkAutomaton G k` is conflict-free. -/
def decideIsLRk (G : LRGrammar N T) (k : ℕ) : Bool :=
  decide (∀ q ∈ lrkReachableStates G k, lrkStateConflictFreeBool G k q = true)

/-- Propositional statement of canonical `LR(k)` table conflict-freeness. -/
def LRkConflictFree (G : LRGrammar N T) (k : ℕ) : Prop :=
  decideIsLRk G k = true

/-- Helper lemma: if `S' ⇒*_rm α A η` with `η ⇒*_rm ofTerminals wη` and `γ ++ [Sym.tm a] <+: α`,
then there is a valid shiftable `LR(k)` item `[C → δ₁ • a δ₂, la]` at `γ` whose remaining tail
`a δ₂` followed by `la` produces the exact terminal suffix after `γ`. -/
private theorem exists_shift_item_of_prefix_deriv (G : LRGrammar N T) (k : ℕ) :
    ∀ {u : List (Sym (Option N) T)}, RightmostDeriv (augment G) [Sym.nt none] u →
      ∀ (α η : List (Sym (Option N) T)) (A : Option N) (wη y : List T)
        (γ : List (Sym (Option N) T)) (a : T),
        u = α ++ [Sym.nt A] ++ η →
        RightmostDeriv (augment G) η (ofTerminals wη) →
        γ ++ [Sym.tm a] <+: α →
        RightmostDeriv (augment G) ([Sym.nt A] ++ η) (ofTerminals y) →
        ∀ (y_full : List T),
          α ++ ofTerminals y = γ ++ ofTerminals y_full →
          ∃ it₂ : LRkItem G k, ItemKValid G k γ it₂ ∧
            it₂.core.nextSym = some (Sym.tm a) ∧
            ∃ v ∈ firstKSet (augment G) k it₂.core.rest,
              concatK k v it₂.lookahead = toLookahead k y_full := by
  intro u hu
  induction hu with
  | refl =>
      intro α η A wη y γ a hEq _ hpre _ _ _
      have hlen := congrArg List.length hEq
      simp only [List.length_append, List.length_singleton] at hlen
      rcases hpre with ⟨ρ, hα⟩
      have hlen2 := congrArg List.length hα
      simp only [List.length_append, List.length_singleton] at hlen2
      omega
  | @snoc v z hv hstep ih =>
      intro α η A wη y γ a hEq hwη hpre hAy y_full hyfull
      rcases hstep with ⟨α', p, w', hp, rfl, rfl⟩
      have hα_lt_rhs : α.length < (α' ++ p.rhs).length := by
        by_contra hge
        have hge' : (α' ++ p.rhs).length ≤ α.length := Nat.le_of_not_lt hge
        have hdrop := congrArg (List.drop (α' ++ p.rhs).length) hEq
        rw [List.drop_left] at hdrop
        have hmem : Sym.nt A ∈ ofTerminals (N := Option N) w' := by
          rw [hdrop, List.append_assoc, List.drop_append_of_le_length hge']
          simp
        exact not_nt_mem_ofTerminals A w' hmem
      by_cases hγα' : γ.length < α'.length
      · -- `γ ++ [Sym.tm a]` lies strictly inside `α'`.
        have hpre' : γ ++ [Sym.tm a] <+: α' := by
          rcases hpre with ⟨ρ, rfl⟩
          have hlen1 : (γ ++ [Sym.tm a]).length ≤ α'.length := by simp; omega
          have htake := congrArg (List.take (γ ++ [Sym.tm a]).length) hEq
          rw [List.append_assoc, List.take_append_of_le_length hlen1,
              List.append_assoc, List.append_assoc, List.take_left] at htake
          exact ⟨α'.drop (γ ++ [Sym.tm a]).length, by
            have hd := List.take_append_drop (γ ++ [Sym.tm a]).length α'
            rwa [htake] at hd⟩
        by_cases hα'α : α'.length ≤ α.length
        · -- `Sym.nt A` lies inside `p.rhs`.
          have hα'_pre : α' <+: α := by
            have htake := congrArg (List.take α'.length) hEq
            rw [List.append_assoc, List.take_left, List.append_assoc,
                List.take_append_of_le_length hα'α] at htake
            exact ⟨α.drop α'.length, by
              have hd := List.take_append_drop α'.length α
              rwa [← htake] at hd⟩
          rcases hα'_pre with ⟨δ₁, hα⟩
          have hrem : p.rhs ++ ofTerminals w' = δ₁ ++ [Sym.nt A] ++ η := by
            have h1 : α' ++ (p.rhs ++ ofTerminals w') = α' ++ (δ₁ ++ [Sym.nt A] ++ η) := by
              simpa [← hα, List.append_assoc] using hEq
            exact List.append_cancel_left h1
          -- `δ₁` lies inside `ofTerminals y_full` because `γ <+: α'`, so `δ₁` is purely terminal!
          have hγ_le_α' : γ.length ≤ α'.length := Nat.le_of_lt hγα'
          have hγ_pre_α' : γ <+: α' := by
            rcases hpre' with ⟨ρ', hρ'⟩
            exact ⟨Sym.tm a :: ρ', by simpa [List.append_assoc] using hρ'⟩
          rcases hγ_pre_α' with ⟨τ, hτ⟩
          have hδ₁_tm : ∃ wδ₁ : List T, δ₁ = ofTerminals wδ₁ := by
            have h1 : γ ++ (τ ++ δ₁ ++ ofTerminals y) = γ ++ ofTerminals y_full := by
              simpa [← hα, ← hτ, List.append_assoc] using hyfull
            have h2 := List.append_cancel_left h1
            rcases split_ofTerminals h2 with ⟨w1, _, h1eq, _, _⟩
            rcases split_ofTerminals h1eq with ⟨_, wδ₁, _, hδ₁eq, _⟩
            exact ⟨wδ₁, hδ₁eq⟩
          rcases hδ₁_tm with ⟨wδ₁, hδ₁eq⟩
          have hp_deriv : RightmostDeriv (augment G) ([Sym.nt p.lhs] ++ ofTerminals w')
              (ofTerminals (wδ₁ ++ y)) := by
            have hstep_p : RightmostStep (augment G) ([Sym.nt p.lhs] ++ ofTerminals w')
                (p.rhs ++ ofTerminals w') := ⟨[], p, w', hp, rfl, rfl⟩
            have htail : RightmostDeriv (augment G) (p.rhs ++ ofTerminals w')
                (ofTerminals (wδ₁ ++ y)) := by
              rw [hrem, hδ₁eq, List.append_assoc, ofTerminals_append]
              exact hAy.append_left (ofTerminals wδ₁)
            exact RightmostDeriv.head hstep_p htail
          have hyfull' : α' ++ ofTerminals (wδ₁ ++ y) = γ ++ ofTerminals y_full := by
            simpa [← hα, hδ₁eq, ofTerminals_append, List.append_assoc] using hyfull
          exact ih α' (ofTerminals w') p.lhs w' (wδ₁ ++ y) γ a rfl (RightmostDeriv.refl _)
            hpre' hp_deriv y_full hyfull'
        · -- `α.length < α'.length`, so `α ++ [Sym.nt A]` is a prefix of `α'`.
          have hlt_α : α.length < α'.length := Nat.lt_of_not_ge hα'α
          have hpre_α : α ++ [Sym.nt A] <+: α' := by
            have hlen1 : (α ++ [Sym.nt A]).length ≤ α'.length := by simp; omega
            have htake := congrArg (List.take (α ++ [Sym.nt A]).length) hEq
            rw [List.append_assoc, List.take_append_of_le_length hlen1,
                List.take_left] at htake
            exact ⟨α'.drop (α ++ [Sym.nt A]).length, by
              have hd := List.take_append_drop (α ++ [Sym.nt A]).length α'
              rwa [htake] at hd⟩
          rcases hpre_α with ⟨ρ, hα'⟩
          have hη_eq : η = ρ ++ p.rhs ++ ofTerminals w' := by
            have h1 : (α ++ [Sym.nt A]) ++ (ρ ++ p.rhs ++ ofTerminals w') =
                (α ++ [Sym.nt A]) ++ η := by
              simpa [← hα', List.append_assoc] using hEq
            exact (List.append_cancel_left h1).symm
          have hstep_η : RightmostStep (augment G) (ρ ++ [Sym.nt p.lhs] ++ ofTerminals w') η :=
            ⟨ρ, p, w', hp, rfl, hη_eq⟩
          have hAy' : RightmostDeriv (augment G)
              ([Sym.nt A] ++ (ρ ++ [Sym.nt p.lhs] ++ ofTerminals w')) (ofTerminals y) :=
            RightmostDeriv.head (hstep_η.append_left [Sym.nt A]) hAy
          exact ih α (ρ ++ [Sym.nt p.lhs] ++ ofTerminals w') A wη y γ a
            (by rw [← hα']; simp [List.append_assoc]) (RightmostDeriv.head hstep_η hwη)
            hpre hAy' y_full hyfull
      · -- `α'.length ≤ γ.length < γ.length + 1 ≤ α.length < (α' ++ p.rhs).length`!
        -- So `Sym.tm a` at position `γ.length` is produced directly inside `p.rhs`!
        have hα'γ : α'.length ≤ γ.length := Nat.le_of_not_lt hγα'
        rcases hpre with ⟨ρ, hα⟩
        have hα'_pre : α' <+: γ := by
          have htake := congrArg (List.take α'.length) hEq
          have hEq' : α' ++ (p.rhs ++ ofTerminals w') =
              γ ++ ([Sym.tm a] ++ ρ ++ [Sym.nt A] ++ η) := by
            simpa [← hα, List.append_assoc] using hEq
          have htake' := congrArg (List.take α'.length) hEq'
          rw [List.take_left, List.take_append_of_le_length hα'γ] at htake'
          exact ⟨γ.drop α'.length, by
            have hd := List.take_append_drop α'.length γ
            rwa [← htake'] at hd⟩
        rcases hα'_pre with ⟨δ₁, hγ⟩
        have hδ₁_lt : δ₁.length < p.rhs.length := by
          have hlen_α : γ.length + 1 ≤ α.length := by rw [← hα]; simp
          rw [← hγ, List.length_append] at hlen_α
          rw [List.length_append] at hα_lt_rhs
          omega
        have hrem : p.rhs ++ ofTerminals w' = δ₁ ++ [Sym.tm a] ++ ρ ++ [Sym.nt A] ++ η := by
          have h1 : α' ++ (p.rhs ++ ofTerminals w') =
              α' ++ (δ₁ ++ [Sym.tm a] ++ ρ ++ [Sym.nt A] ++ η) := by
            simpa [← hα, ← hγ, List.append_assoc] using hEq
          exact List.append_cancel_left h1
        have hδ₁a_pre : δ₁ ++ [Sym.tm a] <+: p.rhs := by
          have hlen1 : (δ₁ ++ [Sym.tm a]).length ≤ p.rhs.length := by simp; omega
          have hrem' : p.rhs ++ ofTerminals w' =
              (δ₁ ++ [Sym.tm a]) ++ (ρ ++ [Sym.nt A] ++ η) := by
            simpa [List.append_assoc] using hrem
          have htake := congrArg (List.take (δ₁ ++ [Sym.tm a]).length) hrem'
          rw [List.take_append_of_le_length hlen1, List.take_left] at htake
          exact ⟨p.rhs.drop (δ₁ ++ [Sym.tm a]).length, by
            have hd := List.take_append_drop (δ₁ ++ [Sym.tm a]).length p.rhs
            rwa [htake] at hd⟩
        rcases hδ₁a_pre with ⟨δ₂, hp_rhs⟩
        have hrem2 : δ₂ ++ ofTerminals w' = ρ ++ [Sym.nt A] ++ η := by
          have h1 : (δ₁ ++ [Sym.tm a]) ++ (δ₂ ++ ofTerminals w') =
              (δ₁ ++ [Sym.tm a]) ++ (ρ ++ [Sym.nt A] ++ η) := by
            simpa [← hp_rhs, List.append_assoc] using hrem
          exact List.append_cancel_left h1
        have hy_split : [Sym.tm a] ++ ρ ++ ofTerminals y = ofTerminals y_full := by
          have h1 : γ ++ ([Sym.tm a] ++ ρ ++ ofTerminals y) = γ ++ ofTerminals y_full := by
            simpa [← hα, List.append_assoc] using hyfull
          exact List.append_cancel_left h1
        rcases split_ofTerminals hy_split with ⟨waρ, wy2, hwaρ, hwy2, hyf_eq⟩
        have hwy2_eq : wy2 = y := ofTerminals_injective hwy2.symm
        rw [hwy2_eq] at hyf_eq
        rcases split_ofTerminals hwaρ with ⟨wa, wρ, hwa, hρ_tm, hwaρ_eq⟩
        have hwa_eq : wa = [a] := ofTerminals_injective (by simpa using hwa.symm)
        rw [hwa_eq] at hwaρ_eq
        have hδ₂w'_deriv : RightmostDeriv (augment G) (δ₂ ++ ofTerminals w')
            (ofTerminals (wρ ++ y)) := by
          rw [hrem2, hρ_tm, List.append_assoc, ofTerminals_append]
          exact hAy.append_left (ofTerminals wρ)
        rcases rightmostDeriv_append_to_ofTerminals hδ₂w'_deriv with ⟨wδ₂, ww', hwy, hwδ₂, hww'⟩
        have hww'_eq : ww' = w' := ofTerminals_injective (rightmostDeriv_ofTerminals_eq hww')
        rw [hww'_eq] at hwy
        rcases List.getElem_of_mem hp with ⟨j, hjlt, hj⟩
        let jf : Fin (augment G).prods.length := ⟨j, hjlt⟩
        have hjf : (augment G).prods[jf] = p := hj
        let it₂ : LRkItem G k :=
          ⟨⟨jf, ⟨δ₁.length, by rw [hjf, ← hp_rhs, List.length_append]; simp; omega⟩⟩,
            toLookahead k w'⟩
        refine ⟨it₂, ?_, ?_, ?_⟩
        · refine ⟨α', w', ?_, ?_, rfl⟩
          · simpa [it₂, LR0Item.rule, hjf] using hv
          · simp [it₂, LR0Item.seen, LR0Item.rule, hjf, ← hp_rhs, List.append_assoc, hγ]
        · have hrest : it₂.core.rest = Sym.tm a :: δ₂ := by
            simp [it₂, LR0Item.rest, LR0Item.rule, hjf, ← hp_rhs, List.append_assoc]
          simp [LR0Item.nextSym, hrest]
        · have hrest : it₂.core.rest = Sym.tm a :: δ₂ := by
            simp [it₂, LR0Item.rest, LR0Item.rule, hjf, ← hp_rhs, List.append_assoc]
          refine ⟨toLookahead k (a :: wδ₂), ?_, ?_⟩
          · rw [hrest, mem_firstKSet_iff]
            exact ⟨a :: wδ₂, hwδ₂.append_left [Sym.tm a], rfl⟩
          · rw [concatK_toLookahead]
            congr 1
            have h1 : y_full = a :: (wρ ++ y) := by
              rw [hyf_eq, hwaρ_eq]
              simp
            rw [h1, hwy]
            rfl

/-- **Knuth's Theorem 1 (`IsLRk G k ↔ LRkConflictFree G k`):** A context-free grammar `G` is
`LR(k)` if and only if every reachable state of its canonical `LR(k)` item-set automaton
`lrkAutomaton G k` is free of shift-reduce and reduce-reduce conflicts. -/
theorem isLRk_iff_lrkConflictFree (G : LRGrammar N T) (k : ℕ) :
    IsLRk G k ↔ LRkConflictFree G k := by
  constructor
  · intro hLR
    unfold LRkConflictFree decideIsLRk
    rw [decide_eq_true_eq]
    intro q hq
    rcases (mem_lrkReachableStates_iff G k q).mp hq with ⟨_, γ, rfl⟩
    rw [lrkStateConflictFreeBool_iff]
    constructor
    · -- No Reduce-Reduce conflict.
      intro it₁ hit₁ it₂ hit₂ hc₁ hc₂ hla
      rcases (mem_lrkAutomaton_eval_iff_itemKValid G k γ it₁).mp hit₁ with
        ⟨α₁, w₁, hd₁, hγ₁, hla₁⟩
      rcases (mem_lrkAutomaton_eval_iff_itemKValid G k γ it₂).mp hit₂ with
        ⟨α₂, w₂, hd₂, hγ₂, hla₂⟩
      have hseen₁ : it₁.core.seen = it₁.core.rule.rhs := by
        have := it₁.core.seen_append_rest
        rw [it₁.core.isComplete_iff_rest_nil.mp hc₁, List.append_nil] at this
        exact this
      have hseen₂ : it₂.core.seen = it₂.core.rule.rhs := by
        have := it₂.core.seen_append_rest
        rw [it₂.core.isComplete_iff_rest_nil.mp hc₂, List.append_nil] at this
        exact this
      have hEq : α₁ ++ it₁.core.rule.rhs ++ ofTerminals w₂ =
          α₂ ++ it₂.core.rule.rhs ++ ofTerminals w₂ := by
        rw [← hseen₁, ← hγ₁, hγ₂, hseen₂]
      have hfk : firstK k w₁ = firstK k w₂ := by
        have hto : toLookahead k w₁ = toLookahead k w₂ := hla₁.trans (hla.trans hla₂.symm)
        exact congrArg Subtype.val hto
      exact (hLR α₁ α₂ it₁.core.rule it₂.core.rule w₁ w₂ w₂
        ⟨it₁.core.rule_mem, hd₁⟩ ⟨it₂.core.rule_mem, hd₂⟩ hEq hfk).2
    · -- No Shift-Reduce conflict.
      intro it₁ hit₁ it₂ hit₂ hc₁ hnext_tm u hu hconc
      rcases (mem_lrkAutomaton_eval_iff_itemKValid G k γ it₁).mp hit₁ with
        ⟨α₁, w₁, hd₁, hγ₁, hla₁⟩
      rcases (mem_lrkAutomaton_eval_iff_itemKValid G k γ it₂).mp hit₂ with
        ⟨α₂, w₂, hd₂, hγ₂, hla₂⟩
      have hseen₁ : it₁.core.seen = it₁.core.rule.rhs := by
        have := it₁.core.seen_append_rest
        rw [it₁.core.isComplete_iff_rest_nil.mp hc₁, List.append_nil] at this
        exact this
      rcases (mem_firstKSet_iff (augment G) k it₂.core.rest u).mp hu with ⟨wu, hwu, rfl⟩
      -- Decompose `it₂.core.rest = Sym.tm a :: δ₂`.
      have hrest_ex : ∃ (a : T) (δ₂ : List (Sym (Option N) T)), it₂.core.rest = Sym.tm a :: δ₂ := by
        cases hr : it₂.core.rest with
        | nil => simp [LR0Item.nextSym, isNextSymTerminal, hr] at hnext_tm
        | cons sym δ₂ =>
            cases sym with
            | nt B => simp [LR0Item.nextSym, isNextSymTerminal, hr] at hnext_tm
            | tm a => exact ⟨a, δ₂, rfl⟩
      rcases hrest_ex with ⟨a, δ₂, hrest⟩
      rw [hrest] at hwu
      -- Derive `α₂ ++ it₂.core.seen ++ [Sym.tm a] ++ δ₂ ++ ofTerminals w₂ ⇒*_rm γ ++ ofTerminals (wu ++ w₂)`.
      have hstep2 : RightmostStep (augment G)
          (α₂ ++ [Sym.nt it₂.core.rule.lhs] ++ ofTerminals w₂)
          (α₂ ++ it₂.core.rule.rhs ++ ofTerminals w₂) :=
        ⟨α₂, it₂.core.rule, w₂, it₂.core.rule_mem, rfl, rfl⟩
      have hrhs2 : it₂.core.rule.rhs = it₂.core.seen ++ (Sym.tm a :: δ₂) := by
        rw [← it₂.core.seen_append_rest, hrest]
      have hd_start : RightmostDeriv (augment G) [Sym.nt none]
          (γ ++ (Sym.tm a :: δ₂) ++ ofTerminals w₂) := by
        have := RightmostDeriv.snoc hd₂ hstep2
        simpa [hrhs2, hγ₂, List.append_assoc] using this
      have hd_end : RightmostDeriv (augment G)
          (γ ++ (Sym.tm a :: δ₂) ++ ofTerminals w₂)
          (γ ++ ofTerminals (wu ++ w₂)) := by
        have := (hwu.append_ofTerminals_right w₂).append_left γ
        simpa [ofTerminals_append, List.append_assoc] using this
      have hfk : firstK k w₁ = firstK k (wu ++ w₂) := by
        have hto : toLookahead k w₁ = toLookahead k (wu ++ w₂) := by
          rw [hla₁, ← hconc, ← hla₂, concatK_toLookahead]
        exact congrArg Subtype.val hto
      rcases hwu.exists_validTrace with ⟨steps_u, htr_u⟩
      cases steps_u using List.reverseRecOn with
      | nil =>
          have hwu_nil : Sym.tm a :: δ₂ = ofTerminals wu := by
            have hnil_inv : ∀ {st u' v'}, ValidRMTrace (augment G) st u' v' → st = [] → u' = v' := by
              intro st u' v' h
              cases h with
              | nil => intro _; rfl
              | snoc _ _ _ => intro heq; exact False.elim (List.append_ne_nil_of_right_ne_nil _ (by simp) heq)
            exact hnil_inv htr_u rfl
          have hEq : α₁ ++ it₁.core.rule.rhs ++ ofTerminals (wu ++ w₂) =
              α₂ ++ it₂.core.rule.rhs ++ ofTerminals w₂ := by
            rw [← hseen₁, ← hγ₁, hγ₂, hrhs2, ofTerminals_append, ← hwu_nil]
            simp [List.append_assoc]
          have ⟨hα_eq, hp_eq⟩ := hLR α₁ α₂ it₁.core.rule it₂.core.rule
            w₁ w₂ (wu ++ w₂) ⟨it₁.core.rule_mem, hd₁⟩
            ⟨it₂.core.rule_mem, hd₂⟩ hEq hfk
          have hlen1 : (α₁ ++ it₁.core.rule.rhs).length = γ.length := by
            rw [← hseen₁, ← hγ₁]
          have hlen2 : (α₂ ++ it₂.core.rule.rhs).length = γ.length + 1 + δ₂.length := by
            rw [hrhs2, ← List.append_assoc, ← hγ₂]; simp; omega
          rw [hα_eq, hp_eq] at hlen1
          omega
      | append_singleton init_steps last_s =>
          have htr_inv : ∃ _ : last_s.rule ∈ (augment G).prods,
              RightmostDeriv (augment G) (Sym.tm a :: δ₂)
                (last_s.pre ++ [Sym.nt last_s.rule.lhs] ++ ofTerminals last_s.suf) ∧
              last_s.pre ++ last_s.rule.rhs ++ ofTerminals last_s.suf =
                ofTerminals wu := by
            have hsnoc_inv : ∀ {st u' v'}, ValidRMTrace (augment G) st u' v' →
                st = init_steps ++ [last_s] →
                ∃ _ : last_s.rule ∈ (augment G).prods,
                  RightmostDeriv (augment G) u'
                    (last_s.pre ++ [Sym.nt last_s.rule.lhs] ++ ofTerminals last_s.suf) ∧
                  last_s.pre ++ last_s.rule.rhs ++ ofTerminals last_s.suf = v' := by
              intro st u' v' h
              cases h with
              | nil =>
                  intro heq
                  exact False.elim (List.append_ne_nil_of_right_ne_nil _ (by simp) heq.symm)
              | snoc s hs hprev =>
                  intro heq
                  have hlast := congrArg List.getLast? heq
                  simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
                    List.getLast?_singleton, Option.some.injEq] at hlast
                  subst hlast
                  exact ⟨hs, hprev.toDeriv, rfl⟩
            exact hsnoc_inv htr_u rfl
          rcases htr_inv with ⟨hs_mem, hd_pre_u, hlast_u⟩
          have hpre_ne : last_s.pre ≠ [] := by
            intro hnil
            rw [hnil, List.nil_append] at hd_pre_u
            have hhead : ∀ {v'}, RightmostDeriv (augment G) (Sym.tm a :: δ₂) v' →
                ∃ t, v' = Sym.tm a :: t := by
              intro v' hv'
              induction hv' with
              | refl => exact ⟨δ₂, rfl⟩
              | snoc _ hst ihv =>
                  rcases ihv with ⟨t, rfl⟩
                  rcases hst with ⟨β, r, wr, _, hst1, rfl⟩
                  cases β with
                  | nil =>
                      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hst1
                      cases hst1.1
                  | cons b bs =>
                      simp only [List.cons_append, List.cons.injEq] at hst1
                      exact ⟨bs ++ r.rhs ++ ofTerminals wr, by simp [hst1.1]⟩
            rcases hhead hd_pre_u with ⟨t, ht⟩
            cases ht
          have hd_handle3 : RightmostDeriv (augment G) [Sym.nt none]
              ((γ ++ last_s.pre) ++ [Sym.nt last_s.rule.lhs] ++
                ofTerminals (last_s.suf ++ w₂)) := by
            have hstep_lift := (hd_pre_u.append_ofTerminals_right w₂).append_left γ
            have hcomb := hd_start.trans (by simpa [List.append_assoc] using hstep_lift)
            simpa [ofTerminals_append, List.append_assoc] using hcomb
          have hEq : α₁ ++ it₁.core.rule.rhs ++ ofTerminals (wu ++ w₂) =
              (γ ++ last_s.pre) ++ last_s.rule.rhs ++
                ofTerminals (last_s.suf ++ w₂) := by
            rw [← hseen₁, ← hγ₁, ofTerminals_append, ← hlast_u]
            simp [ofTerminals_append, List.append_assoc]
          have ⟨hα_eq, _⟩ := hLR α₁ (γ ++ last_s.pre) it₁.core.rule last_s.rule
            w₁ (last_s.suf ++ w₂) (wu ++ w₂)
            ⟨it₁.core.rule_mem, hd₁⟩ ⟨hs_mem, hd_handle3⟩ hEq hfk
          have hlen1 : α₁.length ≤ γ.length := by
            rw [hγ₁, List.length_append]; omega
          have hlen3 : γ.length < (γ ++ last_s.pre).length := by
            rw [List.length_append]
            have hpos : 0 < last_s.pre.length :=
              List.length_pos_of_ne_nil hpre_ne
            omega
          rw [hα_eq] at hlen1
          omega
  · -- Converse: `LRkConflictFree G k → IsLRk G k`.
    intro hCF α₁ α₂ p₁ p₂ w₁ w₂ y ⟨hp₁, hd₁⟩ ⟨hp₂, hd₂⟩ hEq hfk
    unfold LRkConflictFree decideIsLRk at hCF
    rw [decide_eq_true_eq] at hCF
    set γ₁ := α₁ ++ p₁.rhs
    set γ₂ := α₂ ++ p₂.rhs
    rcases List.getElem_of_mem hp₁ with ⟨i₁, hi₁, hpi₁⟩
    rcases List.getElem_of_mem hp₂ with ⟨i₂, hi₂, hpi₂⟩
    let i₁f : Fin (augment G).prods.length := ⟨i₁, hi₁⟩
    let i₂f : Fin (augment G).prods.length := ⟨i₂, hi₂⟩
    have hpi₁f : (augment G).prods[i₁f] = p₁ := hpi₁
    have hpi₂f : (augment G).prods[i₂f] = p₂ := hpi₂
    let it₁ : LRkItem G k :=
      ⟨⟨i₁f, ⟨p₁.rhs.length, by rw [hpi₁f]; omega⟩⟩, toLookahead k w₁⟩
    let it₂ : LRkItem G k :=
      ⟨⟨i₂f, ⟨p₂.rhs.length, by rw [hpi₂f]; omega⟩⟩, toLookahead k w₂⟩
    have hit₁_rule : it₁.core.rule = p₁ := hpi₁
    have hit₂_rule : it₂.core.rule = p₂ := hpi₂
    have hit₁_mem : it₁ ∈ (lrkAutomaton G k).eval γ₁ := by
      rw [mem_lrkAutomaton_eval_iff_itemKValid]
      refine ⟨α₁, w₁, ?_, ?_, rfl⟩
      · rw [hit₁_rule]; exact hd₁
      · simp [it₁, LR0Item.seen, LR0Item.rule, hpi₁f, γ₁]
    have hit₂_mem : it₂ ∈ (lrkAutomaton G k).eval γ₂ := by
      rw [mem_lrkAutomaton_eval_iff_itemKValid]
      refine ⟨α₂, w₂, ?_, ?_, rfl⟩
      · rw [hit₂_rule]; exact hd₂
      · simp [it₂, LR0Item.seen, LR0Item.rule, hpi₂f, γ₂]
    have hq₁_reach : (lrkAutomaton G k).eval γ₁ ∈ lrkReachableStates G k :=
      (mem_lrkReachableStates_iff G k _).mpr ⟨⟨it₁, hit₁_mem⟩, γ₁, rfl⟩
    have hq₂_reach : (lrkAutomaton G k).eval γ₂ ∈ lrkReachableStates G k :=
      (mem_lrkReachableStates_iff G k _).mpr ⟨⟨it₂, hit₂_mem⟩, γ₂, rfl⟩
    have hcf₁ := (lrkStateConflictFreeBool_iff G k _).mp (hCF _ hq₁_reach)
    have hcf₂ := (lrkStateConflictFreeBool_iff G k _).mp (hCF _ hq₂_reach)
    -- Compare `γ₁.length` vs `γ₂.length`.
    rcases lt_trichotomy γ₁.length γ₂.length with hlt | heq_len | hgt
    · -- Case 1: `γ₁.length < γ₂.length` → Shift-Reduce conflict in `eval γ₁`!
      exfalso
      have hpre12 : γ₁ <+: γ₂ := by
        have htake := congrArg (List.take γ₁.length) hEq
        rw [List.take_left, List.take_append_of_le_length (Nat.le_of_lt hlt)] at htake
        exact ⟨γ₂.drop γ₁.length, by
          have hd := List.take_append_drop γ₁.length γ₂
          rwa [← htake] at hd⟩
      rcases hpre12 with ⟨u_mid, hγ₂_eq⟩
      have hu_ne : u_mid ≠ [] := by
        intro h0
        have hlen := congrArg List.length hγ₂_eq
        rw [h0, List.append_nil] at hlen
        omega
      have hu_tm : u_mid ++ ofTerminals w₂ = ofTerminals y := by
        have h1 : γ₁ ++ ofTerminals y = γ₁ ++ (u_mid ++ ofTerminals w₂) := by
          simpa [← hγ₂_eq, List.append_assoc] using hEq
        exact (List.append_cancel_left h1).symm
      rcases split_ofTerminals hu_tm with ⟨wu, ww2, hwu_eq, hww2_eq, hy_eq⟩
      have hww2 : ww2 = w₂ := ofTerminals_injective hww2_eq.symm
      rw [hww2] at hy_eq
      cases wu with
      | nil => exact hu_ne (by simpa using hwu_eq)
      | cons a wu_rest =>
          have hshift_exists : ∃ itS : LRkItem G k, ItemKValid G k γ₁ itS ∧
              itS.core.nextSym = some (Sym.tm a) ∧
              ∃ v ∈ firstKSet (augment G) k itS.core.rest,
                concatK k v itS.lookahead = toLookahead k y := by
            by_cases hα₂γ₁ : α₂.length ≤ γ₁.length
            · -- `γ₁` ends inside `p₂.rhs`!
              have hα₂_pre : α₂ <+: γ₁ := by
                have htake := congrArg (List.take α₂.length) hγ₂_eq
                rw [List.take_append_of_le_length hα₂γ₁, List.take_left] at htake
                exact ⟨γ₁.drop α₂.length, by
                  have hd := List.take_append_drop α₂.length γ₁
                  rwa [htake] at hd⟩
              rcases hα₂_pre with ⟨δ₁, hγ₁_eq⟩
              have hp₂_split : p₂.rhs = δ₁ ++ [Sym.tm a] ++ ofTerminals wu_rest := by
                have h1 : α₂ ++ (δ₁ ++ (Sym.tm a :: ofTerminals wu_rest)) = α₂ ++ p₂.rhs := by
                  simpa [γ₂, ← hγ₁_eq, hwu_eq, List.append_assoc] using hγ₂_eq
                simpa [List.append_assoc] using (List.append_cancel_left h1).symm
              let itS : LRkItem G k :=
                ⟨⟨i₂f, ⟨δ₁.length, by rw [hpi₂f, hp₂_split, List.length_append]; simp; omega⟩⟩,
                  toLookahead k w₂⟩
              have hitS_rule : itS.core.rule = p₂ := hpi₂
              refine ⟨itS, ?_, ?_, ?_⟩
              · refine ⟨α₂, w₂, ?_, ?_, rfl⟩
                · rw [hitS_rule]; exact hd₂
                · simp [itS, LR0Item.seen, LR0Item.rule, hpi₂f, hp₂_split, List.append_assoc, hγ₁_eq]
              · have hrest : itS.core.rest = Sym.tm a :: ofTerminals wu_rest := by
                  simp [itS, LR0Item.rest, LR0Item.rule, hpi₂f, hp₂_split, List.append_assoc]
                simp [LR0Item.nextSym, hrest]
              · have hrest : itS.core.rest = Sym.tm a :: ofTerminals wu_rest := by
                  simp [itS, LR0Item.rest, LR0Item.rule, hpi₂f, hp₂_split, List.append_assoc]
                refine ⟨toLookahead k (a :: wu_rest), ?_, ?_⟩
                · rw [hrest, mem_firstKSet_iff]
                  exact ⟨a :: wu_rest, RightmostDeriv.refl _, rfl⟩
                · rw [concatK_toLookahead, hy_eq]
            · -- `γ₁.length < α₂.length`: use `exists_shift_item_of_prefix_deriv`!
              have hlt_α₂ : γ₁.length < α₂.length := Nat.lt_of_not_ge hα₂γ₁
              have hpre_α₂ : γ₁ ++ [Sym.tm a] <+: α₂ := by
                have hlen1 : (γ₁ ++ [Sym.tm a]).length ≤ α₂.length := by simp; omega
                have hγ₂' : (γ₁ ++ [Sym.tm a]) ++ ofTerminals wu_rest = α₂ ++ p₂.rhs := by
                  simpa [hwu_eq, ofTerminals_cons, List.append_assoc] using hγ₂_eq
                have htake := congrArg (List.take (γ₁ ++ [Sym.tm a]).length) hγ₂'
                rw [List.take_left, List.take_append_of_le_length hlen1] at htake
                exact ⟨α₂.drop (γ₁ ++ [Sym.tm a]).length, by
                  have hd := List.take_append_drop (γ₁ ++ [Sym.tm a]).length α₂
                  rwa [← htake] at hd⟩
              have hα₂_end : ∃ wp₂ : List T, p₂.rhs = ofTerminals wp₂ := by
                have htake_a : γ₁ <+: α₂ := by
                  rcases hpre_α₂ with ⟨ρ, hρ⟩
                  exact ⟨Sym.tm a :: ρ, by simpa [List.append_assoc] using hρ⟩
                rcases htake_a with ⟨ρ', hρ'⟩
                have h1 : γ₁ ++ (ρ' ++ p₂.rhs ++ ofTerminals w₂) = γ₁ ++ ofTerminals y := by
                  rw [← List.append_assoc, ← List.append_assoc, hρ']
                  exact hEq.symm
                have h2 := List.append_cancel_left h1
                rcases split_ofTerminals h2 with ⟨w1, _, h1eq, _, _⟩
                rcases split_ofTerminals h1eq with ⟨_, wp₂, _, hp2eq, _⟩
                exact ⟨wp₂, hp2eq⟩
              rcases hα₂_end with ⟨wp₂, hp2eq⟩
              have hA₂_deriv : RightmostDeriv (augment G) ([Sym.nt p₂.lhs] ++ ofTerminals w₂)
                  (ofTerminals (wp₂ ++ w₂)) := by
                have hst : RightmostStep (augment G) ([Sym.nt p₂.lhs] ++ ofTerminals w₂)
                    (p₂.rhs ++ ofTerminals w₂) := ⟨[], p₂, w₂, hp₂, rfl, rfl⟩
                rw [hp2eq, ← ofTerminals_append] at hst
                exact RightmostDeriv.single hst
              have hyfull : α₂ ++ ofTerminals (wp₂ ++ w₂) = γ₁ ++ ofTerminals y := by
                rw [ofTerminals_append, ← hp2eq, ← List.append_assoc]
                exact hEq.symm
              exact exists_shift_item_of_prefix_deriv G k hd₂ α₂ (ofTerminals w₂) p₂.lhs
                w₂ (wp₂ ++ w₂) γ₁ a rfl (RightmostDeriv.refl _) hpre_α₂ hA₂_deriv y hyfull
          rcases hshift_exists with ⟨itS, hvalS, hnextS, v, hv, hconcS⟩
          have hitS_mem : itS ∈ (lrkAutomaton G k).eval γ₁ :=
            (mem_lrkAutomaton_eval_iff_itemKValid G k γ₁ itS).mpr hvalS
          have hc₁ : it₁.core.isComplete = true := by
            simp [it₁, LR0Item.isComplete, LR0Item.rule, hpi₁f]
          have hEq_la : concatK k v itS.lookahead = it₁.lookahead := by
            rw [hconcS]
            exact Subtype.ext hfk.symm
          exact hcf₁.2 it₁ hit₁_mem itS hitS_mem hc₁ (by simp [hnextS, isNextSymTerminal])
            v hv hEq_la
    · -- Case 2: `γ₁.length = γ₂.length` → `γ₁ = γ₂`, `y = w₂`, apply no-RR-conflict!
      have hγ_eq : γ₁ = γ₂ := by
        have htake := congrArg (List.take γ₁.length) hEq
        rw [List.take_left, heq_len, List.take_left] at htake
        exact htake
      have hy_eq : y = w₂ := by
        rw [hγ_eq] at hEq
        exact ofTerminals_injective (List.append_cancel_left hEq)
      have hc₁ : it₁.core.isComplete = true := by
        simp [it₁, LR0Item.isComplete, LR0Item.rule, hpi₁f]
      have hc₂ : it₂.core.isComplete = true := by
        simp [it₂, LR0Item.isComplete, LR0Item.rule, hpi₂f]
      have hla_eq : it₁.lookahead = it₂.lookahead :=
        Subtype.ext (by simpa [it₁, it₂, toLookahead, hy_eq] using hfk)
      rw [← hγ_eq] at hit₂_mem
      have hrule_eq : it₁.core.rule = it₂.core.rule :=
        hcf₁.1 it₁ hit₁_mem it₂ hit₂_mem hc₁ hc₂ hla_eq
      have hp_eq : p₁ = p₂ := by simpa [it₁, it₂, LR0Item.rule, hpi₁f, hpi₂f] using hrule_eq
      subst hp_eq
      have hα_eq : α₁ = α₂ := List.append_cancel_right hγ_eq
      exact ⟨hα_eq, rfl⟩
    · -- Case 3: `γ₂.length < γ₁.length` → Shift-Reduce conflict in `eval γ₂`!
      exfalso
      have hpre21 : γ₂ <+: γ₁ := by
        have htake := congrArg (List.take γ₂.length) hEq
        rw [List.take_append_of_le_length (Nat.le_of_lt hgt), List.take_left] at htake
        exact ⟨γ₁.drop γ₂.length, by
          have hd := List.take_append_drop γ₂.length γ₁
          rwa [htake] at hd⟩
      rcases hpre21 with ⟨u_mid, hγ₁_eq⟩
      have hu_ne : u_mid ≠ [] := by
        intro h0
        have hlen := congrArg List.length hγ₁_eq
        rw [h0, List.append_nil] at hlen
        omega
      have hu_tm : u_mid ++ ofTerminals y = ofTerminals w₂ := by
        have h1 : γ₂ ++ (u_mid ++ ofTerminals y) = γ₂ ++ ofTerminals w₂ := by
          simpa [← hγ₁_eq, List.append_assoc] using hEq
        exact List.append_cancel_left h1
      rcases split_ofTerminals hu_tm with ⟨wu, wy2, hwu_eq, hwy2_eq, hw₂_eq⟩
      have hwy2 : wy2 = y := ofTerminals_injective hwy2_eq.symm
      rw [hwy2] at hw₂_eq
      cases wu with
      | nil => exact hu_ne (by simpa using hwu_eq)
      | cons a wu_rest =>
          have hshift_exists : ∃ itS : LRkItem G k, ItemKValid G k γ₂ itS ∧
              itS.core.nextSym = some (Sym.tm a) ∧
              ∃ v ∈ firstKSet (augment G) k itS.core.rest,
                concatK k v itS.lookahead = toLookahead k w₂ := by
            by_cases hα₁γ₂ : α₁.length ≤ γ₂.length
            · have hα₁_pre : α₁ <+: γ₂ := by
                have htake := congrArg (List.take α₁.length) hγ₁_eq
                rw [List.take_append_of_le_length hα₁γ₂, List.take_left] at htake
                exact ⟨γ₂.drop α₁.length, by
                  have hd := List.take_append_drop α₁.length γ₂
                  rwa [htake] at hd⟩
              rcases hα₁_pre with ⟨δ₁, hγ₂_eq⟩
              have hp₁_split : p₁.rhs = δ₁ ++ [Sym.tm a] ++ ofTerminals wu_rest := by
                have h1 : α₁ ++ (δ₁ ++ (Sym.tm a :: ofTerminals wu_rest)) = α₁ ++ p₁.rhs := by
                  simpa [γ₁, ← hγ₂_eq, hwu_eq, List.append_assoc] using hγ₁_eq
                simpa [List.append_assoc] using (List.append_cancel_left h1).symm
              let itS : LRkItem G k :=
                ⟨⟨i₁f, ⟨δ₁.length, by rw [hpi₁f, hp₁_split, List.length_append]; simp; omega⟩⟩,
                  toLookahead k w₁⟩
              have hitS_rule : itS.core.rule = p₁ := hpi₁
              refine ⟨itS, ?_, ?_, ?_⟩
              · refine ⟨α₁, w₁, ?_, ?_, rfl⟩
                · rw [hitS_rule]; exact hd₁
                · simp [itS, LR0Item.seen, LR0Item.rule, hpi₁f, hp₁_split, List.append_assoc, hγ₂_eq]
              · have hrest : itS.core.rest = Sym.tm a :: ofTerminals wu_rest := by
                  simp [itS, LR0Item.rest, LR0Item.rule, hpi₁f, hp₁_split, List.append_assoc]
                simp [LR0Item.nextSym, hrest]
              · have hrest : itS.core.rest = Sym.tm a :: ofTerminals wu_rest := by
                  simp [itS, LR0Item.rest, LR0Item.rule, hpi₁f, hp₁_split, List.append_assoc]
                refine ⟨toLookahead k (a :: wu_rest), ?_, ?_⟩
                · rw [hrest, mem_firstKSet_iff]
                  exact ⟨a :: wu_rest, RightmostDeriv.refl _, rfl⟩
                · have hto_w₁y : toLookahead k w₁ = toLookahead k y := Subtype.ext hfk
                  rw [show itS.lookahead = toLookahead k y from hto_w₁y,
                    concatK_toLookahead, hw₂_eq]
            · have hlt_α₁ : γ₂.length < α₁.length := Nat.lt_of_not_ge hα₁γ₂
              have hpre_α₁ : γ₂ ++ [Sym.tm a] <+: α₁ := by
                have hlen1 : (γ₂ ++ [Sym.tm a]).length ≤ α₁.length := by simp; omega
                have hγ₁' : (γ₂ ++ [Sym.tm a]) ++ ofTerminals wu_rest = α₁ ++ p₁.rhs := by
                  simpa [hwu_eq, ofTerminals_cons, List.append_assoc] using hγ₁_eq
                have htake := congrArg (List.take (γ₂ ++ [Sym.tm a]).length) hγ₁'
                rw [List.take_left, List.take_append_of_le_length hlen1] at htake
                exact ⟨α₁.drop (γ₂ ++ [Sym.tm a]).length, by
                  have hd := List.take_append_drop (γ₂ ++ [Sym.tm a]).length α₁
                  rwa [← htake] at hd⟩
              have hα₁_end : ∃ wp₁ : List T, p₁.rhs = ofTerminals wp₁ := by
                have htake_a : γ₂ <+: α₁ := by
                  rcases hpre_α₁ with ⟨ρ, hρ⟩
                  exact ⟨Sym.tm a :: ρ, by simpa [List.append_assoc] using hρ⟩
                rcases htake_a with ⟨ρ', hρ'⟩
                have h1 : γ₂ ++ (ρ' ++ p₁.rhs ++ ofTerminals y) = γ₂ ++ ofTerminals w₂ := by
                  rw [← List.append_assoc, ← List.append_assoc, hρ']
                  exact hEq
                have h2 := List.append_cancel_left h1
                rcases split_ofTerminals h2 with ⟨w1, _, h1eq, _, _⟩
                rcases split_ofTerminals h1eq with ⟨_, wp₁, _, hp1eq, _⟩
                exact ⟨wp₁, hp1eq⟩
              rcases hα₁_end with ⟨wp₁, hp1eq⟩
              have hA₁_deriv : RightmostDeriv (augment G) ([Sym.nt p₁.lhs] ++ ofTerminals w₁)
                  (ofTerminals (wp₁ ++ w₁)) := by
                have hst : RightmostStep (augment G) ([Sym.nt p₁.lhs] ++ ofTerminals w₁)
                    (p₁.rhs ++ ofTerminals w₁) := ⟨[], p₁, w₁, hp₁, rfl, rfl⟩
                rw [hp1eq, ← ofTerminals_append] at hst
                exact RightmostDeriv.single hst
              have hpre_α₁_copy : γ₂ <+: α₁ := by
                rcases hpre_α₁ with ⟨ρ, hρ⟩
                exact ⟨Sym.tm a :: ρ, by simpa [List.append_assoc] using hρ⟩
              rcases hpre_α₁_copy with ⟨ρ', hρ'⟩
              have hρ'_tm : ∃ wρ' : List T, ρ' = ofTerminals wρ' := by
                have h1 : γ₂ ++ (ρ' ++ p₁.rhs ++ ofTerminals y) = γ₂ ++ ofTerminals w₂ := by
                  rw [← List.append_assoc, ← List.append_assoc, hρ']
                  exact hEq
                have h2 := List.append_cancel_left h1
                rcases split_ofTerminals h2 with ⟨w1, _, h1eq, _, _⟩
                rcases split_ofTerminals h1eq with ⟨wρ', _, hρeq, _, _⟩
                exact ⟨wρ', hρeq⟩
              rcases hρ'_tm with ⟨wρ', hρeq⟩
              have hw₂_from_y : w₂ = wρ' ++ wp₁ ++ y := by
                have h1 : γ₂ ++ ofTerminals (wρ' ++ wp₁ ++ y) = γ₂ ++ ofTerminals w₂ := by
                  rw [ofTerminals_append, ofTerminals_append, ← hρeq, ← hp1eq,
                    ← List.append_assoc, ← List.append_assoc, hρ']
                  exact hEq
                exact (ofTerminals_injective (List.append_cancel_left h1)).symm
              have hyfull : α₁ ++ ofTerminals (wp₁ ++ w₁) = γ₂ ++ ofTerminals (wρ' ++ wp₁ ++ w₁) := by
                rw [← hρ', hρeq]
                simp [ofTerminals_append, List.append_assoc]
              rcases exists_shift_item_of_prefix_deriv G k hd₁ α₁ (ofTerminals w₁) p₁.lhs
                w₁ (wp₁ ++ w₁) γ₂ a rfl (RightmostDeriv.refl _) hpre_α₁ hA₁_deriv
                (wρ' ++ wp₁ ++ w₁) hyfull with ⟨itS, hvalS, hnextS, v, hv, hconcS⟩
              refine ⟨itS, hvalS, hnextS, v, hv, ?_⟩
              rw [hconcS, hw₂_from_y]
              have hto_w₁y : toLookahead k w₁ = toLookahead k y := Subtype.ext hfk
              rw [← concatK_toLookahead k (wρ' ++ wp₁) w₁, hto_w₁y, concatK_toLookahead]
          rcases hshift_exists with ⟨itS, hvalS, hnextS, v, hv, hconcS⟩
          have hitS_mem : itS ∈ (lrkAutomaton G k).eval γ₂ :=
            (mem_lrkAutomaton_eval_iff_itemKValid G k γ₂ itS).mpr hvalS
          have hc₂ : it₂.core.isComplete = true := by
            simp [it₂, LR0Item.isComplete, LR0Item.rule, hpi₂f]
          exact hcf₂.2 it₂ hit₂_mem itS hitS_mem hc₂ (by simp [hnextS, isNextSymTerminal])
            v hv hconcS

/-- Decidable `LR(0)` test specialization (`decideIsLRk G 0`). -/
abbrev decideIsLR0 (G : LRGrammar N T) : Bool := decideIsLRk G 0

/-- Decidable `LR(1)` test specialization (`decideIsLRk G 1`). -/
abbrev decideIsLR1 (G : LRGrammar N T) : Bool := decideIsLRk G 1

/-- Correctness of `decideIsLR0`: `decideIsLR0 G = true ↔ IsLR0 G`. -/
theorem decideIsLR0_iff (G : LRGrammar N T) : decideIsLR0 G = true ↔ IsLR0 G :=
  (isLRk_iff_lrkConflictFree G 0).symm

/-- Correctness of `decideIsLR1`: `decideIsLR1 G = true ↔ IsLR1 G`. -/
theorem decideIsLR1_iff (G : LRGrammar N T) : decideIsLR1 G = true ↔ IsLR1 G :=
  (isLRk_iff_lrkConflictFree G 1).symm

end LRkAutomatonCharacterization

/-! ## Section 3: Unambiguous Parse-Tree Linear Size Bound -/

section LinearDerivationBound

variable {N T : Type}

mutual
/-- Concrete derivation trees for `G` (mutually inductive with forests over symbol lists). -/
inductive ParseTree (G : LRGrammar N T) : Sym N T → Type where
  | leaf (a : T) : ParseTree G (Sym.tm a)
  | node (p : ProdRule N T) (hp : p ∈ G.prods) (children : ParseForest G p.rhs) :
      ParseTree G (Sym.nt p.lhs)

/-- A forest of parse trees matching a list of grammar symbols. -/
inductive ParseForest (G : LRGrammar N T) : List (Sym N T) → Type where
  | nil : ParseForest G []
  | cons {x : Sym N T} {xs : List (Sym N T)} (hd : ParseTree G x) (tl : ParseForest G xs) :
      ParseForest G (x :: xs)
end

mutual
/-- Terminal yield of a parse tree. -/
def ParseTree.yield {G : LRGrammar N T} : ∀ {x : Sym N T}, ParseTree G x → List T
  | _, .leaf a => [a]
  | _, .node _ _ ch => ParseForest.yield ch

/-- Terminal yield of a parse forest. -/
def ParseForest.yield {G : LRGrammar N T} : ∀ {xs : List (Sym N T)}, ParseForest G xs → List T
  | _, .nil => []
  | _, .cons hd tl => ParseTree.yield hd ++ ParseForest.yield tl
end

mutual
/-- Number of internal production nodes in a parse tree (equals rightmost derivation length). -/
def ParseTree.nodeCount {G : LRGrammar N T} : ∀ {x : Sym N T}, ParseTree G x → ℕ
  | _, .leaf _ => 0
  | _, .node _ _ ch => 1 + ParseForest.nodeCount ch

/-- Total number of internal production nodes in a parse forest. -/
def ParseForest.nodeCount {G : LRGrammar N T} : ∀ {xs : List (Sym N T)}, ParseForest G xs → ℕ
  | _, .nil => 0
  | _, .cons hd tl => ParseTree.nodeCount hd + ParseForest.nodeCount tl
end

/-- Append two parse forests. -/
def ParseForest.append {G : LRGrammar N T} :
    ∀ {xs ys : List (Sym N T)}, ParseForest G xs → ParseForest G ys → ParseForest G (xs ++ ys)
  | [], _, .nil, f₂ => f₂
  | _ :: _, _, .cons hd tl, f₂ => .cons hd (tl.append f₂)

/-- Yield distributes over `ParseForest.append`. -/
theorem ParseForest.yield_append {G : LRGrammar N T} :
    ∀ {xs ys : List (Sym N T)} (f₁ : ParseForest G xs) (f₂ : ParseForest G ys),
      (f₁.append f₂).yield = f₁.yield ++ f₂.yield
  | [], _, .nil, _ => rfl
  | _ :: _, _, .cons hd tl, f₂ => by
      simp [ParseForest.append, ParseForest.yield, ParseForest.yield_append tl f₂,
        List.append_assoc]

/-- Node count distributes over `ParseForest.append`. -/
theorem ParseForest.nodeCount_append {G : LRGrammar N T} :
    ∀ {xs ys : List (Sym N T)} (f₁ : ParseForest G xs) (f₂ : ParseForest G ys),
      (f₁.append f₂).nodeCount = f₁.nodeCount + f₂.nodeCount
  | [], _, .nil, _ => by simp [ParseForest.append, ParseForest.nodeCount]
  | _ :: _, _, .cons hd tl, f₂ => by
      simp [ParseForest.append, ParseForest.nodeCount, ParseForest.nodeCount_append tl f₂]
      omega

/-- Build a parse forest for a purely terminal string `ofTerminals w` with zero internal nodes. -/
def ParseForest.ofTerminalsForest (G : LRGrammar N T) :
    (w : List T) → ParseForest G (ofTerminals w)
  | [] => .nil
  | a :: w => .cons (.leaf a) (ParseForest.ofTerminalsForest G w)

/-- Yield of `ofTerminalsForest G w` equals `w`. -/
theorem ParseForest.yield_ofTerminalsForest (G : LRGrammar N T) :
    ∀ w : List T, (ParseForest.ofTerminalsForest G w).yield = w
  | [] => rfl
  | a :: w => by
      change ParseTree.yield (.leaf a) ++ (ParseForest.ofTerminalsForest G w).yield = a :: w
      rw [ParseTree.yield, ParseForest.yield_ofTerminalsForest G w]
      rfl

/-- Node count of `ofTerminalsForest G w` equals `0`. -/
theorem ParseForest.nodeCount_ofTerminalsForest (G : LRGrammar N T) :
    ∀ w : List T, (ParseForest.ofTerminalsForest G w).nodeCount = 0
  | [] => rfl
  | a :: w => by
      change ParseTree.nodeCount (.leaf a) + (ParseForest.ofTerminalsForest G w).nodeCount = 0
      rw [ParseTree.nodeCount, ParseForest.nodeCount_ofTerminalsForest G w]

private theorem validRMTrace_append {G : LRGrammar N T}
    {u v z : List (Sym N T)} {s₁ s₂ : List (RMStep N T)}
    (h₁ : ValidRMTrace G s₁ u v) (h₂ : ValidRMTrace G s₂ v z) :
    ValidRMTrace G (s₁ ++ s₂) u z := by
  revert h₁
  induction h₂ with
  | nil => intro h₁; simpa using h₁
  | snoc s hs _ ih =>
      intro h₁
      rw [← List.append_assoc]
      exact ValidRMTrace.snoc s hs (ih h₁)

mutual
/-- Every parse tree induces a valid rightmost derivation trace of length `t.nodeCount`. -/
theorem ParseTree.exists_validTrace {G : LRGrammar N T} :
    ∀ {x : Sym N T} (t : ParseTree G x),
      ∃ steps : List (RMStep N T),
        ValidRMTrace G steps [x] (ofTerminals t.yield) ∧ steps.length = t.nodeCount
  | _, .leaf a => ⟨[], ValidRMTrace.nil [Sym.tm a], rfl⟩
  | _, .node p hp ch => by
      rcases ParseForest.exists_validTrace ch with ⟨steps, htr, hlen⟩
      have hnil : ValidRMTrace G [] [Sym.nt p.lhs] ([] ++ [Sym.nt p.lhs] ++ ofTerminals []) := by
        simpa using ValidRMTrace.nil (G := G) [Sym.nt p.lhs]
      have hroot0 : ValidRMTrace G ([] ++ [⟨[], p, []⟩]) [Sym.nt p.lhs]
          ([] ++ p.rhs ++ ofTerminals []) :=
        ValidRMTrace.snoc ⟨[], p, []⟩ hp hnil
      have hroot : ValidRMTrace G [⟨[], p, []⟩] [Sym.nt p.lhs] p.rhs := by
        simpa using hroot0
      refine ⟨[⟨[], p, []⟩] ++ steps, validRMTrace_append hroot htr, ?_⟩
      simp [ParseTree.nodeCount, hlen]; omega

/-- Every parse forest induces a valid rightmost derivation trace of length `f.nodeCount`. -/
theorem ParseForest.exists_validTrace {G : LRGrammar N T} :
    ∀ {xs : List (Sym N T)} (f : ParseForest G xs),
      ∃ steps : List (RMStep N T),
        ValidRMTrace G steps xs (ofTerminals f.yield) ∧ steps.length = f.nodeCount
  | _, .nil => ⟨[], ValidRMTrace.nil [], rfl⟩
  | x :: _, .cons hd tl => by
      rcases ParseTree.exists_validTrace hd with ⟨s₁, h₁, hl₁⟩
      rcases ParseForest.exists_validTrace tl with ⟨s₂, h₂, hl₂⟩
      have hliftL : ∀ {u v : List (Sym N T)} (pre : List (Sym N T)) {s : List (RMStep N T)},
          ValidRMTrace G s u v →
          ValidRMTrace G (s.map fun r => ⟨pre ++ r.pre, r.rule, r.suf⟩) (pre ++ u) (pre ++ v) := by
        intro u v pre s h
        induction h with
        | nil => exact ValidRMTrace.nil _
        | snoc r hr _ ih =>
            simp only [List.map_append, List.map_cons, List.map_nil]
            have h1 : pre ++ (r.pre ++ [Sym.nt r.rule.lhs] ++ ofTerminals r.suf) =
                (pre ++ r.pre) ++ [Sym.nt r.rule.lhs] ++ ofTerminals r.suf := by
              simp [List.append_assoc]
            have h2 : pre ++ (r.pre ++ r.rule.rhs ++ ofTerminals r.suf) =
                (pre ++ r.pre) ++ r.rule.rhs ++ ofTerminals r.suf := by
              simp [List.append_assoc]
            rw [h2]
            exact ValidRMTrace.snoc ⟨pre ++ r.pre, r.rule, r.suf⟩ hr (h1 ▸ ih)
      have hliftR : ∀ {u v : List (Sym N T)} (suf : List T) {s : List (RMStep N T)},
          ValidRMTrace G s u v →
          ValidRMTrace G (s.map fun r => ⟨r.pre, r.rule, r.suf ++ suf⟩)
            (u ++ ofTerminals suf) (v ++ ofTerminals suf) := by
        intro u v suf s h
        induction h with
        | nil => exact ValidRMTrace.nil _
        | snoc r hr _ ih =>
            simp only [List.map_append, List.map_cons, List.map_nil]
            have h1 : (r.pre ++ [Sym.nt r.rule.lhs] ++ ofTerminals r.suf) ++ ofTerminals suf =
                r.pre ++ [Sym.nt r.rule.lhs] ++ ofTerminals (r.suf ++ suf) := by
              simp [ofTerminals_append, List.append_assoc]
            have h2 : (r.pre ++ r.rule.rhs ++ ofTerminals r.suf) ++ ofTerminals suf =
                r.pre ++ r.rule.rhs ++ ofTerminals (r.suf ++ suf) := by
              simp [ofTerminals_append, List.append_assoc]
            rw [h2]
            exact ValidRMTrace.snoc ⟨r.pre, r.rule, r.suf ++ suf⟩ hr (h1 ▸ ih)
      have hstep1 := hliftL [x] h₂
      have hstep2 := hliftR tl.yield h₁
      refine ⟨(s₂.map fun r => ⟨[x] ++ r.pre, r.rule, r.suf⟩) ++
              (s₁.map fun r => ⟨r.pre, r.rule, r.suf ++ tl.yield⟩), ?_, ?_⟩
      · simpa [ParseForest.yield, ofTerminals_append] using validRMTrace_append hstep1 hstep2
      · simp [ParseForest.nodeCount, hl₁, hl₂]; omega
end

/-- Split a parse forest along a list concatenation `xs ++ ys`. -/
def ParseForest.split {G : LRGrammar N T} :
    ∀ (xs ys : List (Sym N T)), ParseForest G (xs ++ ys) →
      ParseForest G xs × ParseForest G ys
  | [], _, f => (.nil, f)
  | _ :: xs, ys, .cons hd tl =>
      let (f₁, f₂) := ParseForest.split xs ys tl
      (.cons hd f₁, f₂)

/-- `ParseForest.split` preserves total yield. -/
theorem ParseForest.yield_split {G : LRGrammar N T} :
    ∀ (xs ys : List (Sym N T)) (f : ParseForest G (xs ++ ys)),
      (ParseForest.split xs ys f).1.yield ++ (ParseForest.split xs ys f).2.yield = f.yield
  | [], _, _ => rfl
  | _ :: xs, ys, .cons hd tl => by
      simp [ParseForest.split, ParseForest.yield, ParseForest.yield_split xs ys tl,
        List.append_assoc]

/-- `ParseForest.split` preserves total node count. -/
theorem ParseForest.nodeCount_split {G : LRGrammar N T} :
    ∀ (xs ys : List (Sym N T)) (f : ParseForest G (xs ++ ys)),
      (ParseForest.split xs ys f).1.nodeCount + (ParseForest.split xs ys f).2.nodeCount =
        f.nodeCount
  | [], _, _ => by simp [ParseForest.split, ParseForest.nodeCount]
  | _ :: xs, ys, .cons hd tl => by
      simp [ParseForest.split, ParseForest.nodeCount]
      have := ParseForest.nodeCount_split xs ys tl
      omega

/-- Every `RightmostDeriv G s (ofTerminals w)` is witnessed by a concrete `ParseForest G s`
with `yield = w`. -/
theorem exists_parseForest_of_deriv (G : LRGrammar N T) {s : List (Sym N T)} {w : List T}
    (h : RightmostDeriv G s (ofTerminals w)) :
    ∃ f : ParseForest G s, f.yield = w := by
  rcases rightmostDeriv_iff_exists_derivN.mp h with ⟨n, hn⟩
  clear h
  induction n generalizing s w with
  | zero =>
      generalize hv : ofTerminals (N := N) w = v at hn
      cases hn with
      | zero =>
          subst hv
          exact ⟨ParseForest.ofTerminalsForest G w, ParseForest.yield_ofTerminalsForest G w⟩
  | succ k ih =>
      cases hn with
      | succ hstep hrest =>
          rcases ih hrest with ⟨f, hf⟩
          rcases hstep with ⟨α, p, wt, hp, rfl, rfl⟩
          let h1 := ParseForest.split (α ++ p.rhs) (ofTerminals wt) f
          let h2 := ParseForest.split α p.rhs h1.1
          let f_new : ParseForest G (α ++ [Sym.nt p.lhs] ++ ofTerminals wt) :=
            (h2.1.append (.cons (.node p hp h2.2) .nil)).append h1.2
          refine ⟨f_new, ?_⟩
          have hy1 := ParseForest.yield_split (α ++ p.rhs) (ofTerminals wt) f
          have hy2 := ParseForest.yield_split α p.rhs h1.1
          simp only [f_new, ParseForest.yield_append, ParseForest.yield, ParseTree.yield,
            List.append_nil, List.append_assoc]
          have hy12 : h2.1.yield ++ (h2.2.yield ++ h1.2.yield) = f.yield := by
            rw [← List.append_assoc, hy2, hy1]
          exact hy12.trans hf

/-- Every `w ∈ language G` admits a `ParseTree G (Sym.nt G.start)` of minimal node count
yielding `w`. -/
theorem exists_minimal_parseTree (G : LRGrammar N T) {w : List T} (hw : w ∈ language G) :
    ∃ t : ParseTree G (Sym.nt G.start), t.yield = w ∧
      ∀ t' : ParseTree G (Sym.nt G.start), t'.yield = w → t.nodeCount ≤ t'.nodeCount := by
  classical
  have hex : ∃ n, ∃ t : ParseTree G (Sym.nt G.start), t.yield = w ∧ t.nodeCount = n := by
    rcases exists_parseForest_of_deriv G hw with ⟨f, hf⟩
    cases f with
    | cons hd tl =>
        cases tl with
        | nil =>
            exact ⟨hd.nodeCount, hd, by simpa [ParseForest.yield] using hf, rfl⟩
  let m := Nat.find hex
  rcases Nat.find_spec hex with ⟨t, hty, htc⟩
  refine ⟨t, hty, fun t' ht' => ?_⟩
  rw [htc]
  exact Nat.find_min' hex ⟨t', ht', rfl⟩

/-- Number of distinct nonterminals appearing as a rule LHS in `G.prods`. -/
def lhsNonterminals [DecidableEq N] (G : LRGrammar N T) : Finset N :=
  (G.prods.map ProdRule.lhs).toFinset

/-- Maximum right-hand side length across all productions of `G` (at least `1`). -/
def maxRhsLen (G : LRGrammar N T) : ℕ :=
  G.prods.foldl (fun acc p => max acc p.rhs.length) 1

private theorem maxRhsLen_ge_one (G : LRGrammar N T) : 1 ≤ maxRhsLen G := by
  unfold maxRhsLen
  suffices ∀ (ps : List (ProdRule N T)) (a : ℕ), 1 ≤ a →
      1 ≤ ps.foldl (fun acc p => max acc p.rhs.length) a from this G.prods 1 (le_refl 1)
  intro ps
  induction ps with
  | nil => intro a ha; exact ha
  | cons p ps ih => intro a ha; exact ih (max a p.rhs.length) (le_trans ha (le_max_left _ _))

private theorem rhs_length_le_maxRhsLen (G : LRGrammar N T) {p : ProdRule N T}
    (hp : p ∈ G.prods) : p.rhs.length ≤ maxRhsLen G := by
  unfold maxRhsLen
  suffices ∀ (ps : List (ProdRule N T)) (a : ℕ), p ∈ ps →
      p.rhs.length ≤ ps.foldl (fun acc q => max acc q.rhs.length) a from this G.prods 1 hp
  have hge : ∀ (ps : List (ProdRule N T)) (a : ℕ),
      a ≤ ps.foldl (fun acc q => max acc q.rhs.length) a := by
    intro ps
    induction ps with
    | nil => intro a; exact le_refl a
    | cons q qs ih => intro a; exact le_trans (le_max_left a q.rhs.length) (ih _)
  intro ps
  induction ps with
  | nil => intro _ hm; cases hm
  | cons q qs ih =>
      intro a hm
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hmem
      · exact le_trans (le_max_right a p.rhs.length) (hge qs _)
      · exact ih _ hmem

/-- Every internal node's LHS belongs to `lhsNonterminals G`. -/
theorem lhs_mem_lhsNonterminals [DecidableEq N] {G : LRGrammar N T} {p : ProdRule N T}
    (hp : p ∈ G.prods) :
    p.lhs ∈ lhsNonterminals G := by
  simp only [lhsNonterminals, List.mem_toFinset, List.mem_map]
  exact ⟨p, hp, rfl⟩

/-- A parse tree `t : ParseTree G x` is minimal if no parse tree for the same root symbol `x`
and terminal yield `t.yield` has strictly fewer internal nodes. -/
def MinimalTree {G : LRGrammar N T} {x : Sym N T} (t : ParseTree G x) : Prop :=
  ∀ t' : ParseTree G x, t'.yield = t.yield → t.nodeCount ≤ t'.nodeCount

/-- A parse forest `f` is minimal if no parse forest over the same symbol list with the same
yield has strictly fewer internal nodes. -/
def MinimalForest {G : LRGrammar N T} {xs : List (Sym N T)} (f : ParseForest G xs) : Prop :=
  ∀ f' : ParseForest G xs, f'.yield = f.yield → f.nodeCount ≤ f'.nodeCount

private theorem minimalForest_of_minimal_node {G : LRGrammar N T}
    {p : ProdRule N T} {hp : p ∈ G.prods} {ch : ParseForest G p.rhs}
    (hmin : MinimalTree (ParseTree.node p hp ch)) :
    MinimalForest ch := by
  intro ch' hchy
  have hle := hmin (.node p hp ch') hchy
  simp only [ParseTree.nodeCount] at hle
  omega

private theorem minimal_cons_parts {G : LRGrammar N T}
    {x : Sym N T} {xs : List (Sym N T)} {hd : ParseTree G x} {tl : ParseForest G xs}
    (hmin : MinimalForest (ParseForest.cons hd tl)) :
    MinimalTree hd ∧ MinimalForest tl := by
  refine ⟨fun hd' hdy => ?_, fun tl' htly => ?_⟩
  · have hle := hmin (.cons hd' tl) (by simp [ParseForest.yield, hdy])
    simp only [ParseForest.nodeCount] at hle
    omega
  · have hle := hmin (.cons hd tl') (by simp [ParseForest.yield, htly])
    simp only [ParseForest.nodeCount] at hle
    omega

private theorem minimal_empty_forest_aux (G : LRGrammar N T) (B : ℕ)
    (hchild : ∀ {y : Sym N T} (c : ParseTree G y), MinimalTree c → c.yield = [] →
      c.nodeCount ≤ B) :
    ∀ {xs : List (Sym N T)} (f : ParseForest G xs),
      MinimalForest f → f.yield = [] → f.nodeCount ≤ xs.length * B
  | _, .nil, _, _ => by simp [ParseForest.nodeCount]
  | _ :: ys, .cons hd tl, hf, hfy => by
      have ⟨hmin_hd, hmin_tl⟩ := minimal_cons_parts hf
      have hsp : hd.yield = [] ∧ tl.yield = [] := by
        simpa [ParseForest.yield, List.append_eq_nil_iff] using hfy
      have hhd_b := hchild hd hmin_hd hsp.1
      have htl_b := minimal_empty_forest_aux G B hchild tl hmin_tl hsp.2
      simp only [ParseForest.nodeCount, List.length_cons]
      calc hd.nodeCount + tl.nodeCount
          ≤ B + ys.length * B := Nat.add_le_add hhd_b htl_b
        _ = (ys.length + 1) * B := by ring

private theorem minimal_empty_forest_forb (G : LRGrammar N T) (B cap : ℕ)
    (hchild : ∀ {y : Sym N T} (c : ParseTree G y), MinimalTree c → c.yield = [] →
      c.nodeCount ≤ cap → c.nodeCount ≤ B) :
    ∀ {xs : List (Sym N T)} (f : ParseForest G xs),
      MinimalForest f → f.yield = [] → f.nodeCount ≤ cap → f.nodeCount ≤ xs.length * B
  | _, .nil, _, _, _ => by simp [ParseForest.nodeCount]
  | _ :: ys, .cons hd tl, hf, hfy, hfle => by
      have ⟨hmin_hd, hmin_tl⟩ := minimal_cons_parts hf
      have hsp : hd.yield = [] ∧ tl.yield = [] := by
        simpa [ParseForest.yield, List.append_eq_nil_iff] using hfy
      have hhd_b := hchild hd hmin_hd hsp.1 (by simp only [ParseForest.nodeCount] at hfle; omega)
      have htl_b := minimal_empty_forest_forb G B cap hchild tl hmin_tl hsp.2
        (by simp only [ParseForest.nodeCount] at hfle; omega)
      simp only [ParseForest.nodeCount, List.length_cons]
      calc hd.nodeCount + tl.nodeCount
          ≤ B + ys.length * B := Nat.add_le_add hhd_b htl_b
        _ = (ys.length + 1) * B := by ring

/-- Bound on internal nodes of any minimal empty-yield parse tree with forbidden ancestor set
`forb ⊆ lhsNonterminals G`. -/
private theorem minimal_empty_yield_bound [DecidableEq N] (G : LRGrammar N T) :
    ∀ (rem : ℕ) {x : Sym N T} (t : ParseTree G x) (forb : Finset N),
      MinimalTree t →
      t.yield = [] →
      forb ⊆ lhsNonterminals G →
      (∀ A ∈ forb, ∀ s : ParseTree G (Sym.nt A), s.yield = [] → t.nodeCount < s.nodeCount) →
      (lhsNonterminals G).card - forb.card ≤ rem →
      t.nodeCount ≤ (maxRhsLen G + 1) ^ rem := by
  intro rem
  induction rem with
  | zero =>
      intro x t forb hmin hy hsub hforb hrem
      cases t with
      | leaf a => simp [ParseTree.yield] at hy
      | node p hp ch =>
          exfalso
          have hmem : p.lhs ∈ lhsNonterminals G := lhs_mem_lhsNonterminals hp
          have hnot : p.lhs ∉ forb := fun hm =>
            lt_irrefl _ (hforb p.lhs hm (.node p hp ch) hy)
          have hcard : (insert p.lhs forb).card ≤ (lhsNonterminals G).card :=
            Finset.card_le_card (Finset.insert_subset hmem hsub)
          rw [Finset.card_insert_of_notMem hnot] at hcard
          omega
  | succ r ih =>
      intro x t forb hmin hy hsub hforb hrem
      cases t with
      | leaf a => simp [ParseTree.yield] at hy
      | node p hp ch =>
          have hmem : p.lhs ∈ lhsNonterminals G := lhs_mem_lhsNonterminals hp
          have hnot : p.lhs ∉ forb := fun hm =>
            lt_irrefl _ (hforb p.lhs hm (.node p hp ch) hy)
          let forb' := insert p.lhs forb
          have hsub' : forb' ⊆ lhsNonterminals G := Finset.insert_subset hmem hsub
          have hcard' : forb'.card = forb.card + 1 := Finset.card_insert_of_notMem hnot
          have hrem' : (lhsNonterminals G).card - forb'.card ≤ r := by omega
          have hmin_ch : MinimalForest ch := minimalForest_of_minimal_node hmin
          have hch := minimal_empty_forest_forb G ((maxRhsLen G + 1) ^ r) ch.nodeCount
            (fun c hc hcy hcle => by
              refine ih c forb' hc hcy hsub' (fun A hA s hs => ?_) hrem'
              have hclt : c.nodeCount < (ParseTree.node p hp ch).nodeCount := by
                simp only [ParseTree.nodeCount]; omega
              simp only [forb', Finset.mem_insert] at hA
              rcases hA with rfl | hAf
              · exact lt_of_lt_of_le hclt (hmin s (by simpa [hy] using hs))
              · exact lt_trans hclt (hforb A hAf s hs))
            ch hmin_ch hy (le_refl _)
          have hlen : p.rhs.length ≤ maxRhsLen G := rhs_length_le_maxRhsLen G hp
          have hpow_pos : 1 ≤ (maxRhsLen G + 1) ^ r := Nat.one_le_pow r _ (by omega)
          simp only [ParseTree.nodeCount]
          calc 1 + ch.nodeCount
              ≤ 1 + p.rhs.length * (maxRhsLen G + 1) ^ r := Nat.add_le_add_left hch 1
            _ ≤ (maxRhsLen G + 1) ^ r + maxRhsLen G * (maxRhsLen G + 1) ^ r :=
                Nat.add_le_add hpow_pos (Nat.mul_le_mul_right _ hlen)
            _ = (maxRhsLen G + 1) ^ (r + 1) := by rw [pow_succ']; ring

/-- Constant bounding the node count of any minimal empty-yield subtree of `G`. -/
def emptySubtreeBound [DecidableEq N] (G : LRGrammar N T) : ℕ :=
  (maxRhsLen G + 1) ^ (lhsNonterminals G).card

/-- Linear-time parse-tree constant `C(G)` for `G`: every minimal parse tree for `w` has at
most `linearParseConst G * (w.length + 1)` internal nodes. -/
def linearParseConst [DecidableEq N] (G : LRGrammar N T) : ℕ :=
  2 * ((lhsNonterminals G).card + 1) * (maxRhsLen G * emptySubtreeBound G + 1)

/-- Number of trees in a parse forest with nonempty terminal yield. -/
def ParseForest.countNonempty {G : LRGrammar N T} :
    ∀ {xs : List (Sym N T)}, ParseForest G xs → ℕ
  | _, .nil => 0
  | _, .cons hd tl => (if hd.yield = [] then 0 else 1) + tl.countNonempty

private theorem ParseForest.countNonempty_le_yield_length {G : LRGrammar N T} :
    ∀ {xs : List (Sym N T)} (f : ParseForest G xs),
      f.countNonempty ≤ f.yield.length
  | _, .nil => le_refl 0
  | _, .cons hd tl => by
      have ih := ParseForest.countNonempty_le_yield_length tl
      simp only [ParseForest.countNonempty, ParseForest.yield, List.length_append]
      split_ifs with h0
      · omega
      · have h1 : 1 ≤ hd.yield.length := List.length_pos_of_ne_nil h0
        omega

private theorem ParseForest.yield_eq_nil_of_countNonempty_zero {G : LRGrammar N T} :
    ∀ {xs : List (Sym N T)} (f : ParseForest G xs),
      f.countNonempty = 0 → f.yield = []
  | _, .nil, _ => rfl
  | _, .cons hd tl, h => by
      simp only [ParseForest.countNonempty] at h
      split_ifs at h with h0
      · simp [ParseForest.yield, h0, ParseForest.yield_eq_nil_of_countNonempty_zero tl (by omega)]
      · omega

private theorem single_nonempty_forest_aux [DecidableEq N] (G : LRGrammar N T) (targetY : List T)
    (cap extra bound : ℕ)
    (hsingle_child : ∀ {y : Sym N T} (c : ParseTree G y), MinimalTree c →
      c.yield = targetY → c.nodeCount ≤ cap → c.nodeCount + extra ≤ bound) :
    ∀ {xs : List (Sym N T)} (f : ParseForest G xs),
      MinimalForest f → f.countNonempty = 1 → f.yield = targetY → f.nodeCount ≤ cap →
      f.nodeCount + extra ≤ xs.length * emptySubtreeBound G + bound
  | _, .nil, _, hfc, _, _ => by simp [ParseForest.countNonempty] at hfc
  | _ :: ys, .cons hd tl, hf, hfc, hfy, hfle => by
      have ⟨hmin_hd, hmin_tl⟩ := minimal_cons_parts hf
      simp only [ParseForest.countNonempty] at hfc
      by_cases hhd0 : hd.yield = []
      · simp only [hhd0, ↓reduceIte, Nat.zero_add] at hfc
        have hhd_b : hd.nodeCount ≤ emptySubtreeBound G :=
          minimal_empty_yield_bound G (lhsNonterminals G).card hd ∅ hmin_hd
            hhd0 (Finset.empty_subset _)
            (fun _ hm => False.elim (Finset.notMem_empty _ hm)) (by simp)
        have htl_y : tl.yield = targetY := by
          simpa [ParseForest.yield, hhd0] using hfy
        have htl_b := single_nonempty_forest_aux G targetY cap extra bound hsingle_child
          tl hmin_tl hfc htl_y (by simp only [ParseForest.nodeCount] at hfle; omega)
        simp only [ParseForest.nodeCount, List.length_cons]
        have hmul : (ys.length + 1) * emptySubtreeBound G =
            emptySubtreeBound G + ys.length * emptySubtreeBound G := by ring
        omega
      · simp only [hhd0, ↓reduceIte] at hfc
        have htl0 : tl.countNonempty = 0 := by omega
        have htl_nil : tl.yield = [] :=
          ParseForest.yield_eq_nil_of_countNonempty_zero tl htl0
        have hhd_y : hd.yield = targetY := by
          simpa [ParseForest.yield, htl_nil] using hfy
        have htl_b := minimal_empty_forest_aux G (emptySubtreeBound G)
          (fun c hc hcy => minimal_empty_yield_bound G (lhsNonterminals G).card c ∅ hc hcy
            (Finset.empty_subset _) (fun _ hm => False.elim (Finset.notMem_empty _ hm)) (by simp))
          tl hmin_tl htl_nil
        have hhd_bd := hsingle_child hd hmin_hd hhd_y
          (by simp only [ParseForest.nodeCount] at hfle; omega)
        simp only [ParseForest.nodeCount, List.length_cons]
        have hmul : ys.length * emptySubtreeBound G ≤ (ys.length + 1) * emptySubtreeBound G :=
          Nat.mul_le_mul_right _ (Nat.le_succ _)
        omega

private theorem multi_nonempty_forest_aux [DecidableEq N] (G : LRGrammar N T) (L E : ℕ)
    (hsmall : ∀ {y : Sym N T} (c : ParseTree G y), MinimalTree c →
      1 ≤ c.yield.length → c.yield.length ≤ L → c.nodeCount ≤ (2 * c.yield.length - 1) * E) :
    ∀ {xs : List (Sym N T)} (f : ParseForest G xs),
      MinimalForest f → f.yield.length ≤ L + 1 → (f.yield.length ≤ L ∨ 2 ≤ f.countNonempty) →
      f.nodeCount ≤ xs.length * emptySubtreeBound G + (2 * f.yield.length - f.countNonempty) * E
  | _, .nil, _, _, _ => by simp [ParseForest.nodeCount]
  | _ :: ys, .cons hd tl, hf, hfylen, hcond => by
      have ⟨hmin_hd, hmin_tl⟩ := minimal_cons_parts hf
      have htl_cnt_le := ParseForest.countNonempty_le_yield_length tl
      by_cases hhd0 : hd.yield = []
      · have hhd_b : hd.nodeCount ≤ emptySubtreeBound G :=
          minimal_empty_yield_bound G (lhsNonterminals G).card hd ∅ hmin_hd
            hhd0 (Finset.empty_subset _)
            (fun _ hm => False.elim (Finset.notMem_empty _ hm)) (by simp)
        have htl_y : (ParseForest.cons hd tl).yield = tl.yield := by
          simp [ParseForest.yield, hhd0]
        have htl_c : (ParseForest.cons hd tl).countNonempty = tl.countNonempty := by
          simp [ParseForest.countNonempty, hhd0]
        rw [htl_y] at hfylen hcond ⊢
        rw [htl_c] at hcond ⊢
        have htl_b := multi_nonempty_forest_aux G L E hsmall tl hmin_tl hfylen hcond
        simp only [ParseForest.nodeCount, List.length_cons]
        have hmul : (ys.length + 1) * emptySubtreeBound G =
            emptySubtreeBound G + ys.length * emptySubtreeBound G := by ring
        omega
      · have hhd1 : 1 ≤ hd.yield.length := List.length_pos_of_ne_nil hhd0
        have hhd_leL : hd.yield.length ≤ L := by
          simp only [ParseForest.yield, List.length_append] at hfylen hcond
          simp only [ParseForest.countNonempty, hhd0, ↓reduceIte] at hcond
          rcases hcond with hL | hk2
          · omega
          · have htl1 : 1 ≤ tl.yield.length := by omega
            omega
        have hhd_bd := hsmall hd hmin_hd hhd1 hhd_leL
        have htl_leL : tl.yield.length ≤ L := by
          simp only [ParseForest.yield, List.length_append] at hfylen
          omega
        have htl_b := multi_nonempty_forest_aux G L E hsmall tl hmin_tl (by omega) (Or.inl htl_leL)
        simp only [ParseForest.nodeCount, ParseForest.yield, List.length_append,
          ParseForest.countNonempty, hhd0, ↓reduceIte, List.length_cons]
        have hsplit_e :
            (2 * (hd.yield.length + tl.yield.length) - (1 + tl.countNonempty)) * E =
              (2 * hd.yield.length - 1) * E +
                (2 * tl.yield.length - tl.countNonempty) * E := by
          have h1 : 2 * (hd.yield.length + tl.yield.length) - (1 + tl.countNonempty) =
              (2 * hd.yield.length - 1) + (2 * tl.yield.length - tl.countNonempty) := by omega
          rw [h1, Nat.add_mul]
        have hmul : ys.length * emptySubtreeBound G ≤ (ys.length + 1) * emptySubtreeBound G :=
          Nat.mul_le_mul_right _ (Nat.le_succ _)
        omega

private theorem minimal_nonempty_yield_bound [DecidableEq N] (G : LRGrammar N T) :
    ∀ (L : ℕ) (rem : ℕ) {x : Sym N T} (t : ParseTree G x) (forb : Finset N),
      MinimalTree t →
      1 ≤ t.yield.length →
      t.yield.length ≤ L →
      forb ⊆ lhsNonterminals G →
      (∀ A ∈ forb, ∀ s : ParseTree G (Sym.nt A),
        s.yield = t.yield → t.nodeCount < s.nodeCount) →
      (lhsNonterminals G).card - forb.card ≤ rem →
      let D := maxRhsLen G * emptySubtreeBound G + 1
      let E := ((lhsNonterminals G).card + 1) * D
      t.nodeCount + forb.card * D ≤ (2 * t.yield.length - 1) * E := by
  intro L
  induction L with
  | zero => intro _ _ t _ _ h1 h0; omega
  | succ L ihL =>
      intro rem
      induction rem with
      | zero =>
          intro x t forb hmin h1 hle hsub hforb hrem
          dsimp only
          set D := maxRhsLen G * emptySubtreeBound G + 1
          set E := ((lhsNonterminals G).card + 1) * D
          cases t with
          | leaf a =>
              have hcard : forb.card ≤ (lhsNonterminals G).card := Finset.card_le_card hsub
              simp only [ParseTree.nodeCount, ParseTree.yield, List.length_singleton, Nat.zero_add]
              have h1e : 2 * 1 - 1 = 1 := rfl
              rw [h1e, one_mul]
              exact Nat.mul_le_mul_right D (by omega)
          | node p hp ch =>
              exfalso
              have hmem : p.lhs ∈ lhsNonterminals G := lhs_mem_lhsNonterminals hp
              have hnot : p.lhs ∉ forb := fun hm =>
                lt_irrefl _ (hforb p.lhs hm (.node p hp ch) rfl)
              have hcard : (insert p.lhs forb).card ≤ (lhsNonterminals G).card :=
                Finset.card_le_card (Finset.insert_subset hmem hsub)
              rw [Finset.card_insert_of_notMem hnot] at hcard
              omega
      | succ r ihr =>
          intro x t forb hmin h1 hle hsub hforb hrem
          dsimp only
          set D := maxRhsLen G * emptySubtreeBound G + 1
          set E := ((lhsNonterminals G).card + 1) * D
          cases t with
          | leaf a =>
              have hcard : forb.card ≤ (lhsNonterminals G).card := Finset.card_le_card hsub
              simp only [ParseTree.nodeCount, ParseTree.yield, List.length_singleton, Nat.zero_add]
              have h1e : 2 * 1 - 1 = 1 := rfl
              rw [h1e, one_mul]
              exact Nat.mul_le_mul_right D (by omega)
          | node p hp ch =>
              have hmem : p.lhs ∈ lhsNonterminals G := lhs_mem_lhsNonterminals hp
              have hnot : p.lhs ∉ forb := fun hm =>
                lt_irrefl _ (hforb p.lhs hm (.node p hp ch) rfl)
              let forb' := insert p.lhs forb
              have hsub' : forb' ⊆ lhsNonterminals G := Finset.insert_subset hmem hsub
              have hcard' : forb'.card = forb.card + 1 := Finset.card_insert_of_notMem hnot
              have hrem' : (lhsNonterminals G).card - forb'.card ≤ r := by omega
              have hmin_ch : MinimalForest ch := minimalForest_of_minimal_node hmin
              have hlen_p : p.rhs.length ≤ maxRhsLen G := rhs_length_le_maxRhsLen G hp
              have hcnt_pos : 1 ≤ ch.countNonempty := by
                by_contra h0
                have hz : ch.countNonempty = 0 := by omega
                have hny := ParseForest.yield_eq_nil_of_countNonempty_zero ch hz
                simp [ParseTree.yield, hny] at h1
              by_cases hcnt1 : ch.countNonempty = 1
              · have hbd := single_nonempty_forest_aux G ch.yield ch.nodeCount
                  ((forb.card + 1) * D) ((2 * ch.yield.length - 1) * E)
                  (fun c hc hcy hcle => by
                    have hres := ihr c forb' hc (by rw [hcy]; exact h1)
                      (by rw [hcy]; exact hle) hsub' (fun A hA s hs => by
                        have hclt : c.nodeCount < (ParseTree.node p hp ch).nodeCount := by
                          simp only [ParseTree.nodeCount]; omega
                        simp only [forb', Finset.mem_insert] at hA
                        rcases hA with rfl | hAf
                        · exact lt_of_lt_of_le hclt (hmin s (hs.trans hcy))
                        · exact lt_trans hclt (hforb A hAf s (hs.trans hcy))) hrem'
                    simpa [hcard', hcy] using hres)
                  ch hmin_ch hcnt1 rfl (le_refl _)
                have hD_ge : 1 + p.rhs.length * emptySubtreeBound G ≤ D := by
                  have := Nat.mul_le_mul_right (emptySubtreeBound G) hlen_p
                  dsimp only [D]; omega
                simp only [ParseTree.nodeCount, ParseTree.yield]
                have hmul : (forb.card + 1) * D = forb.card * D + D := by ring
                omega
              · have hcnt2 : 2 ≤ ch.countNonempty := by omega
                have hbd := multi_nonempty_forest_aux G L E
                  (fun c hc hc1 hcle => by
                    have hres := ihL (lhsNonterminals G).card c ∅ hc hc1 hcle
                      (Finset.empty_subset _)
                      (fun _ hm => False.elim (Finset.notMem_empty _ hm)) (by simp)
                    simpa only [Finset.card_empty, Nat.zero_mul, Nat.add_zero] using hres)
                  ch hmin_ch hle (Or.inr hcnt2)
                have hcard_le : forb.card ≤ (lhsNonterminals G).card := Finset.card_le_card hsub
                have hD_ge : 1 + p.rhs.length * emptySubtreeBound G ≤ D := by
                  have := Nat.mul_le_mul_right (emptySubtreeBound G) hlen_p
                  dsimp only [D]; omega
                have hE_ge : (1 + p.rhs.length * emptySubtreeBound G) + forb.card * D ≤ E := by
                  have h1d : (forb.card + 1) * D ≤ ((lhsNonterminals G).card + 1) * D :=
                    Nat.mul_le_mul_right D (by omega)
                  have hmul : (forb.card + 1) * D = D + forb.card * D := by ring
                  dsimp only [E]; omega
                have hsub_le : (2 * ch.yield.length - ch.countNonempty) * E ≤
                    (2 * ch.yield.length - 2) * E :=
                  Nat.mul_le_mul_right E (by omega)
                have hE_add : E + (2 * ch.yield.length - 2) * E =
                    (2 * ch.yield.length - 1) * E := by
                  have h1' : 1 ≤ ch.yield.length := h1
                  have h2 : 1 + (2 * ch.yield.length - 2) = 2 * ch.yield.length - 1 := by omega
                  calc E + (2 * ch.yield.length - 2) * E
                      = (1 + (2 * ch.yield.length - 2)) * E := by ring
                    _ = (2 * ch.yield.length - 1) * E := by rw [h2]
                simp only [ParseTree.nodeCount, ParseTree.yield]
                omega

/-- **Linear Minimal-Derivation Bound:** For every context-free grammar `G` and every
`w ∈ language G`, there exists a valid rightmost derivation trace of length at most
`linearParseConst G * (w.length + 1)`. -/
theorem exists_linear_validTrace [DecidableEq N] (G : LRGrammar N T) {w : List T}
    (hw : w ∈ language G) :
    ∃ steps : List (RMStep N T),
      ValidRMTrace G steps [Sym.nt G.start] (ofTerminals w) ∧
      steps.length ≤ linearParseConst G * (w.length + 1) := by
  rcases exists_minimal_parseTree G hw with ⟨t, hty, hmin⟩
  have hmin' : MinimalTree t := fun t' ht' => hmin t' (ht'.trans hty)
  rcases ParseTree.exists_validTrace t with ⟨steps, htr, hlen⟩
  rw [hty] at htr
  refine ⟨steps, htr, ?_⟩
  rw [hlen]
  by_cases hw0 : w = []
  · subst hw0
    have hbd := minimal_empty_yield_bound G (lhsNonterminals G).card t ∅ hmin' hty
      (Finset.empty_subset _) (fun _ hm => False.elim (Finset.notMem_empty _ hm)) (by simp)
    have hge1 : 1 ≤ maxRhsLen G := maxRhsLen_ge_one G
    have hmul : emptySubtreeBound G ≤ maxRhsLen G * emptySubtreeBound G :=
      Nat.le_mul_of_pos_left _ (by omega)
    unfold linearParseConst emptySubtreeBound at *
    have h1 : 1 ≤ (lhsNonterminals G).card + 1 := by omega
    have h2 : (maxRhsLen G + 1) ^ (lhsNonterminals G).card ≤
        2 * ((lhsNonterminals G).card + 1) *
          (maxRhsLen G * (maxRhsLen G + 1) ^ (lhsNonterminals G).card + 1) := by
      have : maxRhsLen G * (maxRhsLen G + 1) ^ (lhsNonterminals G).card + 1 ≤
          2 * ((lhsNonterminals G).card + 1) *
            (maxRhsLen G * (maxRhsLen G + 1) ^ (lhsNonterminals G).card + 1) :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
    simpa using le_trans hbd h2
  · have h1 : 1 ≤ t.yield.length := by rw [hty]; exact List.length_pos_of_ne_nil hw0
    have hbd := minimal_nonempty_yield_bound G t.yield.length (lhsNonterminals G).card t ∅ hmin'
      h1 (le_refl _) (Finset.empty_subset _)
      (fun _ hm => False.elim (Finset.notMem_empty _ hm)) (by simp)
    simp only [Finset.card_empty, Nat.zero_mul, Nat.add_zero] at hbd
    rw [hty] at hbd
    unfold linearParseConst
    have hle_mul : (2 * w.length - 1) *
        (((lhsNonterminals G).card + 1) * (maxRhsLen G * emptySubtreeBound G + 1)) ≤
        2 * ((lhsNonterminals G).card + 1) * (maxRhsLen G * emptySubtreeBound G + 1) *
          (w.length + 1) := by
      have h2 : 2 * w.length - 1 ≤ 2 * (w.length + 1) := by omega
      calc (2 * w.length - 1) *
            (((lhsNonterminals G).card + 1) * (maxRhsLen G * emptySubtreeBound G + 1))
          ≤ (2 * (w.length + 1)) *
            (((lhsNonterminals G).card + 1) * (maxRhsLen G * emptySubtreeBound G + 1)) :=
            Nat.mul_le_mul_right _ h2
        _ = 2 * ((lhsNonterminals G).card + 1) * (maxRhsLen G * emptySubtreeBound G + 1) *
              (w.length + 1) := by ring
    exact le_trans hbd hle_mul

/-- **Unambiguous / `LR(k)` Linear Derivation Bound:** In every `LR(k)` grammar `G`, the unique
rightmost derivation trace of any `w ∈ language G` has length at most
`linearParseConst G * (w.length + 1)`. -/
theorem lrk_deriv_length_linear [DecidableEq N] (G : LRGrammar N T) {k : ℕ} (hLR : IsLRk G k)
    {w : List T} {steps : List (RMStep N T)}
    (htr : ValidRMTrace G steps [Sym.nt G.start] (ofTerminals w)) :
    steps.length ≤ linearParseConst G * (w.length + 1) := by
  rcases exists_linear_validTrace G htr.toDeriv with ⟨steps', htr', hlen'⟩
  have heq := lrk_unambiguous hLR htr htr'
  rwa [heq]

end LinearDerivationBound

/-! ## Section 4: Canonical `LR(k)` Shift-Reduce Parser — Soundness, Completeness, & Linear Time -/

section ShiftReduceParser

variable {N T : Type} [DecidableEq N] [Fintype T] [DecidableEq T]

/-- Deterministic shift-reduce parser action table entry for grammar `G`. -/
inductive LRAction (G : LRGrammar N T) where
  | shift
  | reduce (ruleIdx : Fin G.prods.length)
  | accept
  | error
  deriving DecidableEq, Repr

/-- The distinguished accept item `[S' → S •, $]` of `lrkAutomaton G k`. -/
def lrkAcceptItem (G : LRGrammar N T) (k : ℕ) : LRkItem G k :=
  ⟨⟨⟨0, by simp [augment]⟩, ⟨1, by simp [augment]⟩⟩, emptyLookahead k⟩

/-- Complete `LR(k)` item for original production `G.prods[i]` with lookahead `la`. -/
def lrkCompleteItem (G : LRGrammar N T) (k : ℕ) (i : Fin G.prods.length) (la : Lookahead k T) :
    LRkItem G k :=
  ⟨⟨⟨i.val + 1, by simp [augment]⟩,
    ⟨(G.prods[i]).rhs.length, by
      simp [augment, liftProd, liftSyms]⟩⟩, la⟩

/-- Canonical `LR(k)` `ACTION` table lookup driven by state `q`, lookahead `toLookahead k input`,
and next terminal `input.head?`. -/
def lrkAction (G : LRGrammar N T) (k : ℕ) (q : Finset (LRkItem G k)) (input : List T) :
    LRAction G :=
  let la := toLookahead k input
  if lrkAcceptItem G k ∈ q ∧ input = [] then
    .accept
  else
    match (List.finRange G.prods.length).find? (fun i => decide (lrkCompleteItem G k i la ∈ q)) with
    | some i => .reduce i
    | none =>
        match input with
        | a :: _ => if (gotoK G k q (Sym.tm a)).Nonempty then .shift else .error
        | [] => .error

/-- Configuration of the canonical `LR(k)` shift-reduce parser:
`stack` stores `(symbol, state)` pairs top-first, `input` is the unread terminal suffix, and
`trace` accumulates reduced production indices in reverse rightmost order. -/
structure SRConfig (G : LRGrammar N T) (k : ℕ) where
  -- Parser stack (top element at head of list).
  stack : List (Sym (Option N) T × Finset (LRkItem G k))
  -- Remaining unread terminal input.
  input : List T
  -- Sequence of reduced production indices (most recent reduction at head).
  trace : List (Fin G.prods.length)

/-- Top automaton state of a shift-reduce configuration (or `lrkStartState G k` if empty). -/
def SRConfig.topState {G : LRGrammar N T} {k : ℕ} (cfg : SRConfig G k) :
    Finset (LRkItem G k) :=
  match cfg.stack with
  | [] => lrkStartState G k
  | (_, q) :: _ => q

/-- Symbols on the parser stack in left-to-right viable-prefix order. -/
def SRConfig.syms {G : LRGrammar N T} {k : ℕ} (cfg : SRConfig G k) :
    List (Sym (Option N) T) :=
  (cfg.stack.map Prod.fst).reverse

/-- Initial shift-reduce configuration on terminal input `w`. -/
def srInit (G : LRGrammar N T) (k : ℕ) (w : List T) : SRConfig G k :=
  ⟨[], w, []⟩

/-- Outcome of a single deterministic shift-reduce parser step. -/
inductive SRStepOut (G : LRGrammar N T) (k : ℕ) where
  | accepted (trace : List (Fin G.prods.length))
  | rejected
  | cont (next : SRConfig G k)

/-- Execute one deterministic shift-reduce step from configuration `cfg`. -/
def srStep (G : LRGrammar N T) (k : ℕ) (cfg : SRConfig G k) : SRStepOut G k :=
  let q := cfg.topState
  match lrkAction G k q cfg.input with
  | .accept => .accepted cfg.trace
  | .error => .rejected
  | .shift =>
      match cfg.input with
      | a :: rest =>
          let q' := gotoK G k q (Sym.tm a)
          .cont ⟨(Sym.tm a, q') :: cfg.stack, rest, cfg.trace⟩
      | [] => .rejected
  | .reduce idx =>
      let p := G.prods[idx]
      let popped := cfg.stack.drop p.rhs.length
      let qPrev := match popped with
        | [] => lrkStartState G k
        | (_, q0) :: _ => q0
      let lhsSym := Sym.nt (some p.lhs)
      let qNext := gotoK G k qPrev lhsSym
      .cont ⟨(lhsSym, qNext) :: popped, cfg.input, idx :: cfg.trace⟩

/-- Run the deterministic shift-reduce parser for at most `fuel` steps, returning
`some trace` upon acceptance and `none` upon rejection or fuel exhaustion. -/
def runLRkParserFuel (G : LRGrammar N T) (k : ℕ) :
    ℕ → SRConfig G k → Option (List (Fin G.prods.length))
  | 0, _ => none
  | fuel + 1, cfg =>
      match srStep G k cfg with
      | .accepted tr => some tr
      | .rejected => none
      | .cont next => runLRkParserFuel G k fuel next

/-- Linear-time step budget `(linearParseConst G + 1) * (w.length + 1) + 1`. -/
def lrParserBudget (G : LRGrammar N T) (w : List T) : ℕ :=
  (linearParseConst G + 1) * (w.length + 1) + 1

/-- Canonical linear-time `LR(k)` shift-reduce parser on input `w`. -/
def runLRkParser (G : LRGrammar N T) (k : ℕ) (w : List T) : Option (List (Fin G.prods.length)) :=
  runLRkParserFuel G k (lrParserBudget G w) (srInit G k w)

/-- Canonical `LR(0)` shift-reduce parser specialization. -/
abbrev runLR0Parser (G : LRGrammar N T) (w : List T) := runLRkParser G 0 w

/-- Canonical `LR(1)` shift-reduce parser specialization. -/
abbrev runLR1Parser (G : LRGrammar N T) (w : List T) := runLRkParser G 1 w

/-- Structural stack invariant: every stack entry `(X, q)` caches the exact `lrkAutomaton`
state reached by reading all symbols below and including `X`. -/
def StackValid (G : LRGrammar N T) (k : ℕ) :
    List (Sym (Option N) T × Finset (LRkItem G k)) → Prop
  | [] => True
  | (X, q) :: rest =>
      StackValid G k rest ∧
      q = (lrkAutomaton G k).eval ((rest.map Prod.fst).reverse ++ [X])

private theorem stackValid_topState {G : LRGrammar N T} {k : ℕ} {cfg : SRConfig G k}
    (hinv : StackValid G k cfg.stack) :
    cfg.topState = (lrkAutomaton G k).eval cfg.syms := by
  cases hst : cfg.stack with
  | nil => simp [SRConfig.topState, SRConfig.syms, hst, DFA.eval, lrkAutomaton]
  | cons hd tl =>
      rcases hd with ⟨X, q⟩
      rw [hst] at hinv
      simp [SRConfig.topState, SRConfig.syms, hst, hinv.2]

private theorem stackValid_drop {G : LRGrammar N T} {k : ℕ} :
    ∀ (n : ℕ) (stk : List (Sym (Option N) T × Finset (LRkItem G k))),
      StackValid G k stk → StackValid G k (stk.drop n)
  | 0, _, h => h
  | _ + 1, [], _ => trivial
  | n + 1, _ :: tl, h => stackValid_drop n tl h.1

private theorem stackValid_match_top {G : LRGrammar N T} {k : ℕ}
    (stk : List (Sym (Option N) T × Finset (LRkItem G k))) :
    StackValid G k stk →
    (match stk with | [] => lrkStartState G k | (_, q0) :: _ => q0) =
      (lrkAutomaton G k).eval (stk.map Prod.fst).reverse := by
  intro hinv
  cases stk with
  | nil => simp [DFA.eval, lrkAutomaton]
  | cons hd tl =>
      rcases hd with ⟨Y, q0⟩
      simpa using hinv.2

private theorem stackValid_push {G : LRGrammar N T} {k : ℕ}
    {stk : List (Sym (Option N) T × Finset (LRkItem G k))} (hinv : StackValid G k stk)
    (X : Sym (Option N) T) {q : Finset (LRkItem G k)}
    (hq : q = (lrkAutomaton G k).eval (stk.map Prod.fst).reverse) :
    StackValid G k ((X, gotoK G k q X) :: stk) :=
  ⟨hinv, by rw [hq, ← lrkAutomaton_eval_append_singleton]⟩

/-- Soundness invariant: if `StackValid` holds and `runLRkParserFuel fuel cfg = some tr`,
then `cfg.syms ++ ofTerminals cfg.input` is derived from `[Sym.nt (some G.start)]` via a valid
rightmost trace whose rule sequence matches the reductions performed. -/
theorem runLRkParserFuel_sound (G : LRGrammar N T) (k : ℕ) :
    ∀ (fuel : ℕ) (cfg : SRConfig G k) (tr : List (Fin G.prods.length)),
      StackValid G k cfg.stack →
      runLRkParserFuel G k fuel cfg = some tr →
      ∃ (steps : List (RMStep (Option N) T)) (preTr : List (Fin G.prods.length)),
        tr = preTr ++ cfg.trace ∧
        ValidRMTrace (augment G) steps [Sym.nt (some G.start)]
          (cfg.syms ++ ofTerminals cfg.input) ∧
        steps.map RMStep.rule = preTr.map (fun i => liftProd (G.prods[i])) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; simp [runLRkParserFuel] at h
  | succ f ih =>
      intro cfg tr hinv hrun
      simp only [runLRkParserFuel] at hrun
      cases hst : srStep G k cfg with
      | rejected => rw [hst] at hrun; cases hrun
      | accepted tr0 =>
          rw [hst] at hrun
          have htr_eq : tr0 = tr := Option.some.inj hrun
          subst htr_eq
          dsimp only [srStep] at hst
          cases hact : lrkAction G k cfg.topState cfg.input with
          | error => rw [hact] at hst; cases hst
          | reduce idx => rw [hact] at hst; cases hst
          | shift =>
              rw [hact] at hst
              cases hinp : cfg.input with
              | nil => rw [hinp] at hst; cases hst
              | cons _ _ => rw [hinp] at hst; cases hst
          | accept =>
              rw [hact] at hst
              have htr0 : cfg.trace = tr0 := SRStepOut.accepted.inj hst
              subst htr0
              unfold lrkAction at hact
              by_cases hcond : lrkAcceptItem G k ∈ cfg.topState ∧ cfg.input = []
              · rcases hcond with ⟨hacc, hinp⟩
                rw [stackValid_topState hinv, mem_lrkAutomaton_eval_iff_itemKValid] at hacc
                rcases hacc with ⟨α, w, hderiv, hsyms, _⟩
                have hlhs_acc : (lrkAcceptItem G k).core.rule.lhs = none := rfl
                rw [hlhs_acc] at hderiv
                have hα0 : α = [] := by
                  by_contra hne
                  have hne_s : α ++ [Sym.nt (none : Option N)] ++ ofTerminals w ≠ [Sym.nt none] := by
                    intro h0
                    have hlen := congrArg List.length h0
                    simp only [List.length_append, List.length_singleton, ofTerminals_length] at hlen
                    exact hne (List.eq_nil_of_length_eq_zero (by omega))
                  have hnot := augment_not_none_mem_of_ne G hderiv hne_s
                  exact hnot (by simp)
                subst hα0
                have hsyms_eq : cfg.syms = [Sym.nt (some G.start)] := by
                  simpa [lrkAcceptItem, LR0Item.seen, LR0Item.rule, augment] using hsyms
                refine ⟨[], [], rfl, ?_, rfl⟩
                rw [hsyms_eq, hinp, ofTerminals_nil, List.append_nil]
                exact ValidRMTrace.nil _
              · simp only [hcond, ↓reduceIte] at hact
                cases hfind : (List.finRange G.prods.length).find?
                  (fun i => decide (lrkCompleteItem G k i (toLookahead k cfg.input) ∈ cfg.topState)) with
                | some i => rw [hfind] at hact; cases hact
                | none =>
                    rw [hfind] at hact
                    cases hinp : cfg.input with
                    | nil => rw [hinp] at hact; cases hact
                    | cons a rest =>
                        rw [hinp] at hact
                        dsimp only at hact
                        split_ifs at hact
      | cont next =>
          rw [hst] at hrun
          dsimp only [srStep] at hst
          cases hact : lrkAction G k cfg.topState cfg.input with
          | accept => rw [hact] at hst; cases hst
          | error => rw [hact] at hst; cases hst
          | shift =>
              rw [hact] at hst
              cases hinp : cfg.input with
              | nil => rw [hinp] at hst; cases hst
              | cons a rest =>
                  rw [hinp] at hst
                  have hnext : next =
                      ⟨(Sym.tm a, gotoK G k cfg.topState (Sym.tm a)) :: cfg.stack, rest, cfg.trace⟩ :=
                    (SRStepOut.cont.inj hst).symm
                  rw [hnext] at hrun
                  have hinv' : StackValid G k
                      ((Sym.tm a, gotoK G k cfg.topState (Sym.tm a)) :: cfg.stack) :=
                    stackValid_push hinv (Sym.tm a) (stackValid_topState hinv)
                  rcases ih _ tr hinv' hrun with ⟨steps, preTr, htr_eq, hvalid, hmap⟩
                  refine ⟨steps, preTr, htr_eq, ?_, hmap⟩
                  simpa [SRConfig.syms, hinp, List.append_assoc] using hvalid
          | reduce idx =>
              rw [hact] at hst
              let popped := cfg.stack.drop (G.prods[idx]).rhs.length
              let qPrev := match popped with | [] => lrkStartState G k | (_, q0) :: _ => q0
              let lhsSym : Sym (Option N) T := Sym.nt (some (G.prods[idx]).lhs)
              let nextCfg : SRConfig G k :=
                ⟨(lhsSym, gotoK G k qPrev lhsSym) :: popped, cfg.input, idx :: cfg.trace⟩
              have hnext : next = nextCfg := (SRStepOut.cont.inj hst).symm
              rw [hnext] at hrun
              have hcomp_mem : lrkCompleteItem G k idx (toLookahead k cfg.input) ∈ cfg.topState := by
                unfold lrkAction at hact
                by_cases hcond : lrkAcceptItem G k ∈ cfg.topState ∧ cfg.input = []
                · simp only [hcond.1, hcond.2, and_self, ↓reduceIte] at hact; cases hact
                · simp only [hcond, ↓reduceIte] at hact
                  cases hfind : (List.finRange G.prods.length).find?
                    (fun i => decide (lrkCompleteItem G k i (toLookahead k cfg.input) ∈ cfg.topState)) with
                  | none =>
                      rw [hfind] at hact
                      cases hinp : cfg.input with
                      | nil => rw [hinp] at hact; cases hact
                      | cons a rest =>
                          rw [hinp] at hact
                          dsimp only at hact
                          split_ifs at hact
                  | some j =>
                      rw [hfind] at hact
                      have hji : j = idx := LRAction.reduce.inj hact
                      subst hji
                      have hpred := List.find?_some hfind
                      exact of_decide_eq_true hpred
              rw [stackValid_topState hinv, mem_lrkAutomaton_eval_iff_itemKValid] at hcomp_mem
              rcases hcomp_mem with ⟨α, _, _, hsyms_eq, _⟩
              have hrule_idx : (lrkCompleteItem G k idx (toLookahead k cfg.input)).core.rule =
                  liftProd (G.prods[idx]) := by
                change ((augment G).prods[idx.val + 1]'(by simp [augment])) = liftProd (G.prods[idx])
                simp [augment]
              have hseen_eq : (lrkCompleteItem G k idx (toLookahead k cfg.input)).core.seen =
                  (liftProd (G.prods[idx])).rhs := by
                unfold LR0Item.seen
                rw [hrule_idx]
                have hdot : (lrkCompleteItem G k idx (toLookahead k cfg.input)).core.dot.val =
                    (liftProd (G.prods[idx])).rhs.length := by
                  simp [lrkCompleteItem, liftProd, liftSyms]
                rw [hdot, List.take_length]
              rw [hseen_eq] at hsyms_eq
              have hpop_syms : (popped.map Prod.fst).reverse = α := by
                have hlen_rhs : ((liftProd (G.prods[idx])).rhs).reverse.length =
                    (G.prods[idx]).rhs.length := by
                  simp [liftProd, liftSyms]
                have hrev : cfg.stack.map Prod.fst =
                    ((liftProd (G.prods[idx])).rhs).reverse ++ α.reverse := by
                  have h1 := congrArg List.reverse hsyms_eq
                  simpa [SRConfig.syms, List.reverse_append] using h1
                have hdrop_eq : popped.map Prod.fst = α.reverse := by
                  change (cfg.stack.drop (G.prods[idx]).rhs.length).map Prod.fst = α.reverse
                  rw [List.map_drop, hrev, List.drop_append_of_le_length (Nat.le_of_eq hlen_rhs.symm)]
                  rw [List.drop_eq_nil_iff.mpr (Nat.le_of_eq hlen_rhs), List.nil_append]
                rw [hdrop_eq, List.reverse_reverse]
              have hinv_drop : StackValid G k popped := stackValid_drop _ _ hinv
              have hinv' : StackValid G k nextCfg.stack :=
                stackValid_push hinv_drop lhsSym (stackValid_match_top popped hinv_drop)
              rcases ih nextCfg tr hinv' hrun with ⟨steps, preTr, htr_eq, hvalid, hmap⟩
              have hnext_syms : nextCfg.syms = α ++ [lhsSym] := by
                simp [nextCfg, SRConfig.syms, hpop_syms]
              rw [hnext_syms] at hvalid
              refine ⟨steps ++ [⟨α, liftProd (G.prods[idx]), cfg.input⟩],
                preTr ++ [idx], by simpa [nextCfg, List.append_assoc] using htr_eq, ?_, ?_⟩
              · rw [hsyms_eq]
                exact ValidRMTrace.snoc ⟨α, liftProd (G.prods[idx]), cfg.input⟩
                  (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.getElem_mem idx.isLt)))
                  hvalid
              · simp [List.map_append, hmap]

/-- **Soundness of `runLRkParserFuel`:** Whenever the canonical `LR(k)` shift-reduce parser
accepts `w` with trace `tr`, `w ∈ language G` and `tr` gives the exact rule sequence of a valid
rightmost derivation of `w` in `G`. -/
theorem runLRkParser_sound (G : LRGrammar N T) (k : ℕ) {fuel : ℕ} {w : List T}
    {tr : List (Fin G.prods.length)}
    (hacc : runLRkParserFuel G k fuel (srInit G k w) = some tr) :
    w ∈ language G ∧
    ∃ steps : List (RMStep N T),
      ValidRMTrace G steps [Sym.nt G.start] (ofTerminals w) ∧
      steps.map RMStep.rule = tr.map (fun i => G.prods[i]) := by
  rcases runLRkParserFuel_sound G k fuel (srInit G k w) tr trivial hacc with
    ⟨steps_aug, preTr, htr_eq, hvalid, hmap⟩
  simp only [srInit, SRConfig.syms, List.map_nil, List.reverse_nil, List.nil_append,
    List.append_nil] at htr_eq hvalid
  subst htr_eq
  -- Unlift `ValidRMTrace (augment G) steps_aug [Sym.nt (some G.start)] (ofTerminals w)` to `G`.
  have hunlift : ∀ {steps : List (RMStep (Option N) T)} {u : List (Sym N T)}
      {v : List (Sym (Option N) T)},
      ValidRMTrace (augment G) steps (liftSyms u) v →
      ∃ (steps₀ : List (RMStep N T)) (v₀ : List (Sym N T)),
        v = liftSyms v₀ ∧
        ValidRMTrace G steps₀ u v₀ ∧
        steps = steps₀.map liftRMStep := by
    intro steps u v htr
    generalize hs0 : liftSyms u = u' at htr
    induction htr generalizing u with
    | nil _ => exact ⟨[], u, hs0.symm, ValidRMTrace.nil u, rfl⟩
    | @snoc st _ s hs hprev ih =>
        rcases ih hs0 with ⟨st₀, v₀, hv₀, htr₀, hmap₀⟩
        have hstep_aug : RightmostStep (augment G) (liftSyms v₀)
            (s.pre ++ s.rule.rhs ++ ofTerminals s.suf) :=
          ⟨s.pre, s.rule, s.suf, hs, hv₀.symm, rfl⟩
        rcases unlift_rightmostStep hstep_aug with ⟨z₀, hz₀, hstep₀⟩
        -- Match `s` with the unique lifted step!
        have hnotnone : Sym.nt (none : Option N) ∉ liftSyms v₀ := not_none_mem_liftSyms v₀
        have hp_ne : s.rule.lhs ≠ none := by
          intro h0; apply hnotnone; rw [← hv₀, h0]; simp
        simp only [augment, List.mem_cons, List.mem_map] at hs
        rcases hs with h0 | ⟨p₀, hp₀, hp_eq⟩
        · exact False.elim (hp_ne (by rw [h0]))
        · have hpre_nn : Sym.nt (none : Option N) ∉ s.pre := by
            intro hm; exact hnotnone (hv₀ ▸ List.mem_append_left _ (List.mem_append_left _ hm))
          rcases exists_liftSyms_of_not_none hpre_nn with ⟨pre₀, hpre_eq⟩
          have hv0_eq : v₀ = pre₀ ++ [Sym.nt p₀.lhs] ++ ofTerminals s.suf := by
            apply liftSyms_injective
            rw [← hv₀, hpre_eq, ← hp_eq]
            simp [liftSyms, liftProd, liftSym, List.map_append,
              ← liftSyms_ofTerminals (N := N) s.suf]
          refine ⟨st₀ ++ [⟨pre₀, p₀, s.suf⟩], pre₀ ++ p₀.rhs ++ ofTerminals s.suf, ?_, ?_, ?_⟩
          · rw [hpre_eq, ← hp_eq]
            simp [liftSyms, liftProd, List.map_append, ← liftSyms_ofTerminals (N := N) s.suf]
          · exact ValidRMTrace.snoc ⟨pre₀, p₀, s.suf⟩ hp₀ (by rwa [← hv0_eq])
          · simp only [List.map_append, List.map_cons, List.map_nil, hmap₀]
            congr 1
            congr 1
            cases s
            simp only [liftRMStep, RMStep.mk.injEq] at hpre_eq hp_eq ⊢
            exact ⟨hpre_eq, hp_eq.symm, trivial⟩
  have hstart_lift : [Sym.nt (some G.start)] = liftSyms (T := T) [Sym.nt G.start] := rfl
  rw [hstart_lift] at hvalid
  rcases hunlift hvalid with ⟨steps₀, v₀, hv₀, htr₀, hmap₀⟩
  have hv₀_eq : v₀ = ofTerminals w := by
    apply liftSyms_injective
    rw [← hv₀, liftSyms_ofTerminals]
  subst hv₀_eq
  refine ⟨htr₀.toDeriv, steps₀, htr₀, ?_⟩
  have h1 : (steps₀.map RMStep.rule).map liftProd =
      (tr.map fun i => G.prods[i]).map liftProd := by
    rw [List.map_map, List.map_map]
    have hcomp : liftProd ∘ RMStep.rule = RMStep.rule ∘ liftRMStep (N := N) (T := T) := by
      funext x; rfl
    rw [hcomp, ← List.map_map, ← hmap₀, hmap]
    rfl
  exact List.map_injective_iff.mpr liftProd_injective h1

/-- Helper: shifting terminals along a prefix of a handle in a conflict-free `LR(k)` grammar. -/
private theorem sr_shift_loop (G : LRGrammar N T) (k : ℕ) (hCF : LRkConflictFree G k)
    {α : List (Sym (Option N) T)} {p : ProdRule (Option N) T} {w_rem : List T}
    (hh : IsHandle (augment G) α p w_rem) :
    ∀ (m : ℕ) (cfg : SRConfig G k) (sh : List T),
      StackValid G k cfg.stack →
      cfg.syms ++ ofTerminals sh = α ++ p.rhs →
      cfg.input = sh ++ w_rem →
      sh.length = m →
      ∃ cfg' : SRConfig G k,
        StackValid G k cfg'.stack ∧
        cfg'.syms = α ++ p.rhs ∧
        cfg'.input = w_rem ∧
        cfg'.trace = cfg.trace ∧
        ∀ fuel, runLRkParserFuel G k (m + fuel) cfg = runLRkParserFuel G k fuel cfg' := by
  intro m
  induction m with
  | zero =>
      intro cfg sh hinv hsyms hinp hlen
      have hnil : sh = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil
      simp only [ofTerminals_nil, List.append_nil, List.nil_append] at hsyms hinp
      exact ⟨cfg, hinv, hsyms, hinp, rfl, fun fuel => by simp⟩
  | succ m' ih =>
      intro cfg sh hinv hsyms hinp hlen
      cases sh with
      | nil => simp at hlen
      | cons a sh' =>
          have hlen' : sh'.length = m' := by simp at hlen; exact hlen
          have hact_shift : lrkAction G k cfg.topState cfg.input = .shift := by
            unfold lrkAction
            have hinp_ne : cfg.input ≠ [] := by rw [hinp]; simp
            have hnot_cond : ¬ (lrkAcceptItem G k ∈ cfg.topState ∧ cfg.input = []) :=
              fun h => hinp_ne h.2
            simp only [hnot_cond, ↓reduceIte]
            have hno_red : ∀ i : Fin G.prods.length,
                lrkCompleteItem G k i (toLookahead k cfg.input) ∉ cfg.topState := by
              intro i hmem
              rw [stackValid_topState hinv, mem_lrkAutomaton_eval_iff_itemKValid] at hmem
              rcases hmem with ⟨α₁, w₁, hd₁, hγ₁, hla₁⟩
              have hseen₁ : (lrkCompleteItem G k i (toLookahead k cfg.input)).core.seen =
                  (liftProd (G.prods[i])).rhs := by
                simp [lrkCompleteItem, LR0Item.seen, LR0Item.rule, augment, liftProd, liftSyms]
              have hrule₁ : (lrkCompleteItem G k i (toLookahead k cfg.input)).core.rule =
                  liftProd (G.prods[i]) := by
                simp [lrkCompleteItem, LR0Item.rule, augment]
              rw [hseen₁] at hγ₁
              have hLR : IsLRk G k := (isLRk_iff_lrkConflictFree G k).mpr hCF
              have hEq : α₁ ++ (liftProd (G.prods[i])).rhs ++ ofTerminals (a :: sh' ++ w_rem) =
                  α ++ p.rhs ++ ofTerminals w_rem := by
                rw [← hγ₁, ← hsyms]
                simp [ofTerminals_append, List.append_assoc]
              have hfk : firstK k w₁ = firstK k (a :: sh' ++ w_rem) := by
                have hto : toLookahead k w₁ = toLookahead k (a :: sh' ++ w_rem) := by
                  simpa [lrkCompleteItem, hinp] using hla₁
                exact congrArg Subtype.val hto
              have hd₁' : RightmostDeriv (augment G) [Sym.nt none]
                  (α₁ ++ [Sym.nt (liftProd (G.prods[i])).lhs] ++ ofTerminals w₁) := by
                simpa [hrule₁] using hd₁
              have ⟨hα_eq, hp_eq⟩ := hLR α₁ α (liftProd (G.prods[i])) p w₁ w_rem
                (a :: sh' ++ w_rem)
                ⟨List.mem_cons_of_mem _ (List.mem_map_of_mem (List.getElem_mem i.isLt)), hd₁'⟩
                hh hEq hfk
              have hlen1 : (α₁ ++ (liftProd (G.prods[i])).rhs).length = cfg.syms.length := by
                rw [← hγ₁]
              have hlen2 : (α ++ p.rhs).length = cfg.syms.length + 1 + sh'.length := by
                rw [← hsyms]; simp; omega
              rw [hα_eq, hp_eq] at hlen1
              omega
            have hfind_none : (List.finRange G.prods.length).find?
                (fun i => decide (lrkCompleteItem G k i (toLookahead k cfg.input) ∈ cfg.topState)) =
                none := by
              rw [List.find?_eq_none]
              intro i _ hdec
              exact hno_red i (of_decide_eq_true hdec)
            rw [hfind_none, hinp]
            simp only [List.cons_append]
            have hne_goto : (gotoK G k cfg.topState (Sym.tm a)).Nonempty := by
              rw [stackValid_topState hinv, ← lrkAutomaton_eval_append_singleton]
              have hpre_vp : IsViablePrefix (augment G) (cfg.syms ++ [Sym.tm a]) :=
                ⟨α, p, w_rem, hh, ⟨ofTerminals sh', by simpa [List.append_assoc] using hsyms⟩⟩
              rcases (isViablePrefix_iff_exists_itemValid (augment G) _).mp hpre_vp with
                ⟨it0, α₀, w₀, hd₀, hγ₀⟩
              refine ⟨⟨it0, toLookahead k w₀⟩, ?_⟩
              rw [mem_lrkAutomaton_eval_iff_itemKValid]
              exact ⟨α₀, w₀, hd₀, hγ₀, rfl⟩
            simp only [hne_goto, ↓reduceIte]
          let cfg1 : SRConfig G k :=
            ⟨(Sym.tm a, gotoK G k cfg.topState (Sym.tm a)) :: cfg.stack, sh' ++ w_rem, cfg.trace⟩
          have hstep1 : srStep G k cfg = .cont cfg1 := by
            dsimp only [srStep]
            rw [hact_shift, hinp]
            rfl
          have hinv1 : StackValid G k cfg1.stack :=
            stackValid_push hinv (Sym.tm a) (stackValid_topState hinv)
          have hsyms1 : cfg1.syms ++ ofTerminals sh' = α ++ p.rhs := by
            simpa [cfg1, SRConfig.syms, List.append_assoc] using hsyms
          rcases ih cfg1 sh' hinv1 hsyms1 rfl hlen' with ⟨cfg', hinv', hsyms', hinp', htr', hrun'⟩
          refine ⟨cfg', hinv', hsyms', hinp', htr', fun fuel => ?_⟩
          have hadd : m' + 1 + fuel = (m' + fuel) + 1 := by omega
          rw [hadd]
          simp only [runLRkParserFuel, hstep1]
          exact hrun' fuel

/-- **Completeness of `runLRkParserFuel`:** For any `LR(k)` grammar `G` and any valid rightmost
derivation trace `steps` of `w`, `runLRkParserFuel` accepts in **exact** step count
`w.length + steps.length + 1` and outputs the exact rightmost production sequence. -/
theorem runLRkParser_complete (G : LRGrammar N T) (k : ℕ) (hLR : IsLRk G k)
    {w : List T} {steps : List (RMStep N T)}
    (htr : ValidRMTrace G steps [Sym.nt G.start] (ofTerminals w)) :
    ∃ tr : List (Fin G.prods.length),
      runLRkParserFuel G k (w.length + steps.length + 1) (srInit G k w) = some tr ∧
      tr.map (fun i => G.prods[i]) = steps.map RMStep.rule := by
  have hCF : LRkConflictFree G k := (isLRk_iff_lrkConflictFree G k).mp hLR
  suffices ∀ {u : List (Sym N T)} {st : List (RMStep N T)},
      ValidRMTrace G st [Sym.nt G.start] u →
      ∀ (cfg : SRConfig G k),
        StackValid G k cfg.stack →
        cfg.syms ++ ofTerminals cfg.input = liftSyms u →
        (cfg.syms = [] ∨ ∃ A : Option N, cfg.syms.getLast? = some (Sym.nt A)) →
        ∃ tr : List (Fin G.prods.length),
          runLRkParserFuel G k (cfg.input.length + st.length + 1) cfg = some (tr ++ cfg.trace) ∧
          tr.map (fun i => G.prods[i]) = st.map RMStep.rule by
    rcases this htr (srInit G k w) trivial (by simp [srInit, SRConfig.syms])
      (Or.inl rfl) with ⟨tr, hrun, hmap⟩
    exact ⟨tr, by simpa [srInit] using hrun, hmap⟩
  intro u st hst
  generalize hs0 : [Sym.nt G.start] = startSym at hst
  induction hst with
  | nil u' =>
      subst hs0
      intro cfg hinv hsyms _
      have hlen := congrArg List.length hsyms
      simp only [List.length_append, ofTerminals_length, liftSyms, List.length_map,
        List.length_singleton] at hlen
      have hinp0 : cfg.input = [] := by
        by_contra hne
        have hpos : 1 ≤ cfg.input.length := List.length_pos_of_ne_nil hne
        have hsy0 : cfg.syms = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [hsy0, List.nil_append] at hsyms
        exact not_nt_mem_ofTerminals (some G.start) cfg.input
          (by rw [hsyms]; simp [liftSyms, liftSym])
      have hsyms0 : cfg.syms = [Sym.nt (some G.start)] := by
        simpa [hinp0, liftSyms, liftSym] using hsyms
      have hacc_mem : lrkAcceptItem G k ∈ cfg.topState := by
        rw [stackValid_topState hinv, mem_lrkAutomaton_eval_iff_itemKValid]
        refine ⟨[], [], RightmostDeriv.refl _, ?_, ?_⟩
        · simpa [lrkAcceptItem, LR0Item.seen, LR0Item.rule, augment] using hsyms0
        · exact Subtype.ext (by simp [lrkAcceptItem, toLookahead, emptyLookahead, firstK])
      have hact : lrkAction G k cfg.topState cfg.input = .accept := by
        unfold lrkAction
        simp only [hacc_mem, hinp0, and_self, ↓reduceIte]
      refine ⟨[], ?_, rfl⟩
      simp only [hinp0, List.length_nil, Nat.zero_add, runLRkParserFuel, List.nil_append]
      dsimp only [srStep]
      rw [hact]
  | @snoc st' _ s hs hprev ih =>
      subst hs0
      intro cfg hinv hsyms hnt
      have hlift_rhs : liftSyms (s.pre ++ s.rule.rhs ++ ofTerminals s.suf) =
          (liftSyms s.pre ++ (liftProd s.rule).rhs) ++ ofTerminals s.suf := by
        simp [liftSyms, liftProd, List.map_append, ← liftSyms_ofTerminals (N := N) s.suf]
      rw [hlift_rhs] at hsyms
      set γ_tgt := liftSyms s.pre ++ (liftProd s.rule).rhs
      have hle_γ : cfg.syms.length ≤ γ_tgt.length := by
        rcases hnt with h0 | ⟨A, hlast⟩
        · simp [h0]
        · by_contra hgt
          have hlt : γ_tgt.length < cfg.syms.length := Nat.lt_of_not_ge hgt
          have hmem_last : Sym.nt A ∈ cfg.syms.drop γ_tgt.length := by
            have hgl : (cfg.syms.drop γ_tgt.length).getLast? = some (Sym.nt A) := by
              have hnot_le : ¬ cfg.syms.length ≤ γ_tgt.length := by omega
              rw [List.getLast?_drop]
              simp only [hnot_le, ↓reduceIte, hlast]
            exact List.mem_of_getLast? hgl
          have hdrop := congrArg (List.drop γ_tgt.length) hsyms
          rw [List.drop_left, List.drop_append_of_le_length (Nat.le_of_lt hlt)] at hdrop
          have hmem_suf : Sym.nt A ∈ ofTerminals (N := Option N) s.suf := by
            rw [← hdrop]
            exact List.mem_append_left _ hmem_last
          exact not_nt_mem_ofTerminals A s.suf hmem_suf
      have hpre_γ : cfg.syms <+: γ_tgt := by
        have htake := congrArg (List.take cfg.syms.length) hsyms
        rw [List.take_left, List.take_append_of_le_length hle_γ] at htake
        exact ⟨γ_tgt.drop cfg.syms.length, by
          have hd := List.take_append_drop cfg.syms.length γ_tgt
          rwa [← htake] at hd⟩
      rcases hpre_γ with ⟨mid, hγ_eq⟩
      have hmid_tm : mid ++ ofTerminals s.suf = ofTerminals cfg.input := by
        have h1 : cfg.syms ++ ofTerminals cfg.input = cfg.syms ++ (mid ++ ofTerminals s.suf) := by
          simpa [← hγ_eq, List.append_assoc] using hsyms
        exact (List.append_cancel_left h1).symm
      rcases split_ofTerminals hmid_tm with ⟨sh, wsuf, hmid_eq, hwsuf, hinp_eq⟩
      have hwsuf_eq : wsuf = s.suf := ofTerminals_injective hwsuf.symm
      subst hwsuf_eq
      have hprev_aug : RightmostDeriv (augment G) [Sym.nt none]
          (liftSyms s.pre ++ [Sym.nt (liftProd s.rule).lhs] ++ ofTerminals s.suf) := by
        have h1 := hprev.lift_augment.toDeriv
        simpa [liftSyms, liftProd, liftSym, List.map_append,
          ← liftSyms_ofTerminals (N := N) s.suf] using h1
      have hh_aug : IsHandle (augment G) (liftSyms s.pre) (liftProd s.rule) s.suf :=
        ⟨List.mem_cons_of_mem _ (List.mem_map_of_mem hs), hprev_aug⟩
      rcases sr_shift_loop G k hCF hh_aug sh.length cfg sh hinv
        (by rw [← hmid_eq, hγ_eq]) hinp_eq rfl with
        ⟨cfg', hinv', hsyms', hinp', htr', hrun_shift⟩
      rcases List.getElem_of_mem hs with ⟨i0, hi0, hpi0⟩
      let i0f : Fin G.prods.length := ⟨i0, hi0⟩
      have hpi0f : G.prods[i0f] = s.rule := hpi0
      have hcomp_i0 : lrkCompleteItem G k i0f (toLookahead k cfg'.input) ∈ cfg'.topState := by
        rw [stackValid_topState hinv', mem_lrkAutomaton_eval_iff_itemKValid]
        have hrule_i0 : (lrkCompleteItem G k i0f (toLookahead k cfg'.input)).core.rule =
            liftProd s.rule := by
          change ((augment G).prods[i0f.val + 1]'(by simp [augment])) = liftProd s.rule
          simp only [augment, List.getElem_cons_succ, List.getElem_map]
          exact congrArg liftProd hpi0f
        refine ⟨liftSyms s.pre, s.suf, ?_, ?_, by rw [hinp']; rfl⟩
        · rw [hrule_i0]; exact hprev_aug
        · have hseen_i0 : (lrkCompleteItem G k i0f (toLookahead k cfg'.input)).core.seen =
              (liftProd s.rule).rhs := by
            unfold LR0Item.seen
            rw [hrule_i0]
            have hdot : (lrkCompleteItem G k i0f (toLookahead k cfg'.input)).core.dot.val =
                (liftProd s.rule).rhs.length := by
              change (G.prods[i0f]).rhs.length = (liftProd s.rule).rhs.length
              rw [hpi0f]; simp [liftProd, liftSyms]
            rw [hdot, List.take_length]
          rw [hseen_i0]
          exact hsyms'
      have hnot_acc : ¬ (lrkAcceptItem G k ∈ cfg'.topState ∧ cfg'.input = []) := by
        rintro ⟨hacc_m, hinp0⟩
        have hq_reach : cfg'.topState ∈ lrkReachableStates G k := by
          rw [stackValid_topState hinv']
          exact (mem_lrkReachableStates_iff G k _).mpr
            ⟨⟨lrkAcceptItem G k, by rwa [← stackValid_topState hinv']⟩, cfg'.syms, rfl⟩
        unfold LRkConflictFree decideIsLRk at hCF
        rw [decide_eq_true_eq] at hCF
        have hcf := (lrkStateConflictFreeBool_iff G k _).mp (hCF _ hq_reach)
        have hc_acc : (lrkAcceptItem G k).core.isComplete = true := by
          simp [lrkAcceptItem, LR0Item.isComplete, LR0Item.rule, augment]
        have hc_i0 : (lrkCompleteItem G k i0f (toLookahead k cfg'.input)).core.isComplete =
            true := by
          simp [lrkCompleteItem, LR0Item.isComplete, LR0Item.rule, augment, liftProd, liftSyms]
        have hla_eq : (lrkAcceptItem G k).lookahead =
            (lrkCompleteItem G k i0f (toLookahead k cfg'.input)).lookahead := by
          rw [hinp0]
          exact Subtype.ext (by simp [lrkAcceptItem, lrkCompleteItem, toLookahead,
            emptyLookahead, firstK])
        have hrule_eq := hcf.1 _ hacc_m _ hcomp_i0 hc_acc hc_i0 hla_eq
        simp [lrkAcceptItem, lrkCompleteItem, LR0Item.rule, augment, liftProd] at hrule_eq
      have hfind_some : ∃ j : Fin G.prods.length,
          (List.finRange G.prods.length).find?
            (fun i => decide (lrkCompleteItem G k i (toLookahead k cfg'.input) ∈ cfg'.topState)) =
          some j := by
        cases hf : (List.finRange G.prods.length).find?
            (fun i => decide (lrkCompleteItem G k i (toLookahead k cfg'.input) ∈ cfg'.topState)) with
        | some j => exact ⟨j, rfl⟩
        | none =>
            exfalso
            rw [List.find?_eq_none] at hf
            exact hf i0f (List.mem_finRange _) (decide_eq_true hcomp_i0)
      rcases hfind_some with ⟨j, hfind_j⟩
      have hcomp_j : lrkCompleteItem G k j (toLookahead k cfg'.input) ∈ cfg'.topState := by
        have hpred := List.find?_some hfind_j
        exact of_decide_eq_true hpred
      have hj_rule : G.prods[j] = s.rule := by
        have hq_reach : cfg'.topState ∈ lrkReachableStates G k := by
          rw [stackValid_topState hinv']
          exact (mem_lrkReachableStates_iff G k _).mpr
            ⟨⟨_, by rwa [← stackValid_topState hinv']⟩, cfg'.syms, rfl⟩
        unfold LRkConflictFree decideIsLRk at hCF
        rw [decide_eq_true_eq] at hCF
        have hcf := (lrkStateConflictFreeBool_iff G k _).mp (hCF _ hq_reach)
        have hc_j : (lrkCompleteItem G k j (toLookahead k cfg'.input)).core.isComplete = true := by
          simp [lrkCompleteItem, LR0Item.isComplete, LR0Item.rule, augment, liftProd, liftSyms]
        have hc_i0 : (lrkCompleteItem G k i0f (toLookahead k cfg'.input)).core.isComplete =
            true := by
          simp [lrkCompleteItem, LR0Item.isComplete, LR0Item.rule, augment, liftProd, liftSyms]
        have hrule_eq := hcf.1 _ hcomp_j _ hcomp_i0 hc_j hc_i0 rfl
        have hlp : liftProd (G.prods[j]) = liftProd (G.prods[i0f]) := by
          simpa [lrkCompleteItem, LR0Item.rule, augment] using hrule_eq
        exact (liftProd_injective hlp).trans hpi0f
      have hact_red : lrkAction G k cfg'.topState cfg'.input = .reduce j := by
        unfold lrkAction
        simp only [hnot_acc, ↓reduceIte, hfind_j]
      -- Construct the post-reduction configuration `cfg2`!
      let popped := cfg'.stack.drop (G.prods[j]).rhs.length
      let qPrev := match popped with | [] => lrkStartState G k | (_, q0) :: _ => q0
      let lhsSym : Sym (Option N) T := Sym.nt (some (G.prods[j]).lhs)
      let cfg2 : SRConfig G k := ⟨(lhsSym, gotoK G k qPrev lhsSym) :: popped, cfg'.input, j :: cfg'.trace⟩
      have hstep_red : srStep G k cfg' = .cont cfg2 := by
        dsimp only [srStep]
        rw [hact_red]
      have hinv2 : StackValid G k cfg2.stack :=
        stackValid_push (stackValid_drop _ _ hinv') lhsSym
          (stackValid_match_top popped (stackValid_drop _ _ hinv'))
      have hpop_syms : (popped.map Prod.fst).reverse = liftSyms s.pre := by
        have hlen_rhs : ((liftProd s.rule).rhs).reverse.length = (G.prods[j]).rhs.length := by
          rw [hj_rule]; simp [liftProd, liftSyms]
        have hrev : cfg'.stack.map Prod.fst =
            ((liftProd s.rule).rhs).reverse ++ (liftSyms s.pre).reverse := by
          have h1 := congrArg List.reverse hsyms'
          simpa [SRConfig.syms, List.reverse_append] using h1
        have hdrop_eq : popped.map Prod.fst = (liftSyms s.pre).reverse := by
          change (cfg'.stack.drop (G.prods[j]).rhs.length).map Prod.fst = (liftSyms s.pre).reverse
          rw [List.map_drop, hrev, List.drop_append_of_le_length (Nat.le_of_eq hlen_rhs.symm)]
          rw [List.drop_eq_nil_iff.mpr (Nat.le_of_eq hlen_rhs), List.nil_append]
        rw [hdrop_eq, List.reverse_reverse]
      have hsyms2 : cfg2.syms ++ ofTerminals cfg2.input =
          liftSyms (s.pre ++ [Sym.nt s.rule.lhs] ++ ofTerminals s.suf) := by
        simp only [cfg2, SRConfig.syms, List.map_cons, List.reverse_cons, hpop_syms, lhsSym,
          hj_rule, hinp']
        simp [liftSyms, liftSym, List.map_append, ← liftSyms_ofTerminals (N := N) s.suf]
      have hnt2 : cfg2.syms = [] ∨ ∃ A : Option N, cfg2.syms.getLast? = some (Sym.nt A) := by
        right
        refine ⟨some (G.prods[j]).lhs, ?_⟩
        simp [cfg2, SRConfig.syms, lhsSym]
      rcases ih rfl cfg2 hinv2 hsyms2 hnt2 with ⟨tr2, hrun2, hmap2⟩
      refine ⟨tr2 ++ [j], ?_, ?_⟩
      · have hfuel_eq : cfg.input.length + (st' ++ [s]).length + 1 =
            sh.length + ((cfg2.input.length + st'.length + 1) + 1) := by
          simp only [hinp_eq, cfg2, hinp', List.length_append, List.length_singleton]
          omega
        rw [hfuel_eq, hrun_shift, runLRkParserFuel, hstep_red]
        simpa [cfg2, htr', List.append_assoc] using hrun2
      · rw [List.map_append, List.map_singleton, List.map_append, List.map_singleton, hmap2, hj_rule]

/-- **Knuth's Shift-Reduce Parser Correctness and Linear-Time Termination
(`knuth65_lr_parser_correct_and_linear`):** For every `LR(k)` grammar `G` (in particular every
`LR(0)` or `LR(1)` grammar), the canonical shift-reduce parser `runLRkParser G k w`:
1. Always terminates within `lrParserBudget G w = (linearParseConst G + 1) * (w.length + 1) + 1`
   deterministic shift-reduce steps (linear in `|w|`) on every input `w` (accepted or rejected).
2. Accepts `w` if and only if `w ∈ language G`.
3. Whenever `runLRkParser G k w = some tr`, `tr` gives the exact rule sequence of the unique
   rightmost derivation of `w` in `G`. -/
theorem knuth65_lr_parser_correct_and_linear (G : LRGrammar N T) (k : ℕ) (hLR : IsLRk G k) :
    (∀ w : List T, (runLRkParser G k w).isSome ↔ w ∈ language G) ∧
    (∀ w tr, runLRkParser G k w = some tr →
      ∃ steps : List (RMStep N T),
        ValidRMTrace G steps [Sym.nt G.start] (ofTerminals w) ∧
        steps.map RMStep.rule = tr.map (fun i => G.prods[i])) := by
  constructor
  · intro w
    constructor
    · intro hsome
      rcases Option.isSome_iff_exists.mp hsome with ⟨tr, htr⟩
      exact (runLRkParser_sound G k htr).1
    · intro hw
      rcases exists_linear_validTrace G hw with ⟨steps, htr, hlen⟩
      rcases runLRkParser_complete G k hLR htr with ⟨tr, hrun, _⟩
      -- Monotonicity of `runLRkParserFuel` once accepted!
      have hmono : ∀ (f₁ f₂ : ℕ) (cfg : SRConfig G k) (res : List (Fin G.prods.length)),
          f₁ ≤ f₂ → runLRkParserFuel G k f₁ cfg = some res →
          runLRkParserFuel G k f₂ cfg = some res := by
        intro f₁
        induction f₁ with
        | zero => intro _ _ _ _ h; simp [runLRkParserFuel] at h
        | succ a ih =>
            intro f₂ cfg res hle hrun'
            cases f₂ with
            | zero => omega
            | succ b =>
                simp only [runLRkParserFuel] at hrun' ⊢
                cases hst : srStep G k cfg with
                | accepted t => rw [hst] at hrun'; exact hrun'
                | rejected => rw [hst] at hrun'; cases hrun'
                | cont nxt => rw [hst] at hrun'; exact ih b nxt res (by omega) hrun'
      have hle_budget : w.length + steps.length + 1 ≤ lrParserBudget G w := by
        unfold lrParserBudget
        have hmul : (linearParseConst G + 1) * (w.length + 1) =
            linearParseConst G * (w.length + 1) + (w.length + 1) := by ring
        omega
      have hacc := hmono _ _ _ _ hle_budget hrun
      simp [runLRkParser, hacc]
  · intro w tr hacc
    exact (runLRkParser_sound G k hacc).2

end ShiftReduceParser

end PNP.Knuth65ViablePrefixAndShiftReduceCore




