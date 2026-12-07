/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GV92SOSSignatureRuleCore

/-!
# Groote–Vaandrager `tyft`/`tyxt` Format, Well-Foundedness, `tyxt`-Elimination, and Congruence Closure

This module formalizes the core syntactic format and model-construction lemmas of
Jan Friso Groote and Frits Vaandrager, *"Structured operational semantics and bisimulation as a
congruence"*, *Information and Computation* **100**(2):202–260 (October 1992),
`doi:10.1016/0890-5401(92)90013-6` (preliminary version ICALP 1989).

## Context and Prior Art

Groote and Vaandrager (1992) generalized the De Simone (1985) and GSOS (Bloom, Istrail, and Meyer
1988, 1995) formats to the `tyft`/`tyxt` format, permitting arbitrary lookahead and term structure
on premise sources while restricting premise targets to distinct fresh variables and conclusion
sources to flat operator applications `f(x₁, …, x_k)` (`tyft`) or a single variable `x` (`tyxt`).
They proved that every well-founded `tyft`/`tyxt` specification reduces to a semantically
equivalent pure well-founded `tyft` specification (`tyxt`-elimination) and induces strong
bisimilarity as a congruence. Subsequent work by Fokkink (1994/1996) showed that well-foundedness
can be removed for pure positive `tyft`/`tyxt` via reduction to tree rules, while Groote (1993)
extended the format with negative premises (`ntyft`/`ntyxt`) where stratification and
well-foundedness are essential. See also Aceto, Fokkink, and Verhoef (2001) and prior Coq,
Isabelle/HOL, and Lean SOS meta-theory formalizations.

## Contents

1. **The `tyft` and `tyxt` rule formats (`IsTyftRule`, `IsTyxtRule`, `IsTyftTyxtTSS`).**
   Formalization of distinct-variable conclusion sources, variable premise targets, pairwise
   distinctness of premise target variables, and disjointness from conclusion source variables,
   plus an executable Boolean validator `isTyftRuleB` for concrete specifications.
2. **Variable-dependency graph and well-foundedness (`RuleDep`, `WellFoundedRule`).**
   The dependency relation `u ≺ v` linking each variable `u` occurring in a premise source to that
   premise's target variable `v`, ranking-function and decidable-ranking criteria for
   well-foundedness, and refutation lemmas for self-loops and 2-cycles.
3. **Groote–Vaandrager `tyxt`-elimination (`elimTyxt`, `elimTyxt_isTyft`, `elimTyxt_wellFounded`,
   `elimTyxt_equiv`).**
   Instantiates every `tyxt` rule over all operators `f : S.Op` using the canonical fresh variable
   space `V ⊕ Nat`, avoiding any cardinality assumption on `V` while preserving both
   well-foundedness and the exact derived transition relation on closed terms `CTerm S`.
4. **Congruence-closure relation (`BisimCong`).**
   The least relation containing `Bisim T` and closed under all signature operators `f : S.Op`,
   proved reflexive, symmetric, and preserved by open-term substitution (`BisimCong.eval_congr`).
-/

namespace PNP.GV92TyftStratifiedModelCore

open PNP.GV92SOSSignatureRuleCore

/-! ## Section 1: The `tyft` and `tyxt` Rule Formats -/

/-- A conclusion formula `c` is in `tyft` form iff its source term has the flat shape
`f(x₁, …, x_k)` for some operator `f : S.Op` and pairwise distinct variables `x₁, …, x_k`. -/
def IsTyftConclusion {S : Sig} {Act V : Type} (c : TransFormula S Act V) : Prop :=
  ∃ (f : S.Op) (xs : Fin (S.arity f) → V),
    (∀ i j, xs i = xs j → i = j) ∧ c.src = .app f (fun i => .var (xs i))

/-- A conclusion formula `c` is in `tyxt` form iff its source term is a single variable `x`. -/
def IsTyxtConclusion {S : Sig} {Act V : Type} (c : TransFormula S Act V) : Prop :=
  ∃ x : V, c.src = .var x

/-- A positive inference rule `r` is in Groote–Vaandrager `tyft` format iff:
1. its conclusion source has the flat distinct-variable form `f(x₁, …, x_k)`;
2. every premise has a single variable `y_i` as its target;
3. distinct premises have distinct target variables `y_i ≠ y_j`; and
4. no premise target variable occurs in the conclusion source term. -/
structure IsTyftRule {S : Sig} {Act V : Type} (r : Rule S Act V) : Prop where
  -- Conclusion source has flat distinct-variable form `f(x₁, …, x_k)`.
  conclusion_tyft : IsTyftConclusion r.conclusion
  -- Every premise target is a variable `y_i`.
  premises_var_dst : ∀ f ∈ r.premises, ∃ y : V, f.dst = .var y
  -- Distinct premise positions have distinct target variables.
  premises_dst_nodup : ∀ (i j : Fin r.premises.length) (y : V),
    r.premises[i].dst = .var y → r.premises[j].dst = .var y → i = j
  -- Premise target variables are disjoint from conclusion source variables.
  premises_dst_disjoint_src : ∀ f ∈ r.premises, ∀ y : V,
    f.dst = .var y → ¬ r.conclusion.src.HasVar y

/-- A positive inference rule `r` is in Groote–Vaandrager `tyxt` format iff its conclusion source
is a single variable `x` and its premises satisfy the same distinct fresh variable-target
conditions as `IsTyftRule`. -/
structure IsTyxtRule {S : Sig} {Act V : Type} (r : Rule S Act V) : Prop where
  -- Conclusion source is a single variable `x`.
  conclusion_tyxt : IsTyxtConclusion r.conclusion
  -- Every premise target is a variable `y_i`.
  premises_var_dst : ∀ f ∈ r.premises, ∃ y : V, f.dst = .var y
  -- Distinct premise positions have distinct target variables.
  premises_dst_nodup : ∀ (i j : Fin r.premises.length) (y : V),
    r.premises[i].dst = .var y → r.premises[j].dst = .var y → i = j
  -- Premise target variables are disjoint from the conclusion source variable.
  premises_dst_disjoint_src : ∀ f ∈ r.premises, ∀ y : V,
    f.dst = .var y → ¬ r.conclusion.src.HasVar y

/-- A rule is in `tyft`/`tyxt` format iff it is either a `tyft` rule or a `tyxt` rule. -/
def IsTyftTyxtRule {S : Sig} {Act V : Type} (r : Rule S Act V) : Prop :=
  IsTyftRule r ∨ IsTyxtRule r

/-- A TSS is a pure `tyft` TSS iff every rule in `T` satisfies `IsTyftRule`. -/
def IsTyftTSS {S : Sig} {Act V : Type} (T : TSS S Act V) : Prop :=
  ∀ r, T.rules r → IsTyftRule r

/-- A TSS is a `tyft`/`tyxt` TSS iff every rule in `T` satisfies `IsTyftTyxtRule`. -/
def IsTyftTyxtTSS {S : Sig} {Act V : Type} (T : TSS S Act V) : Prop :=
  ∀ r, T.rules r → IsTyftTyxtRule r

/-- Every pure `tyft` TSS is in particular a `tyft`/`tyxt` TSS. -/
theorem IsTyftTSS.toTyftTyxt {S : Sig} {Act V : Type} {T : TSS S Act V}
    (h : IsTyftTSS T) : IsTyftTyxtTSS T :=
  fun r hr => Or.inl (h r hr)

/-! ## Section 2: Variable Dependency Graph and Well-Foundedness -/

/-- The variable dependency relation of an inference rule `r`: `RuleDep r u v` holds iff some
premise `t —a→ y` of `r` has `u` occurring in `t` and target variable `y = v` (read: `v` depends
on `u`, i.e., `u ≺ v`). -/
def RuleDep {S : Sig} {Act V : Type} (r : Rule S Act V) (u v : V) : Prop :=
  ∃ f ∈ r.premises, f.src.HasVar u ∧ f.dst = .var v

/-- A rule `r` is well-founded iff its variable dependency relation `RuleDep r` is well-founded
(has no infinite descending dependency chains, and in particular no cycles). -/
def WellFoundedRule {S : Sig} {Act V : Type} (r : Rule S Act V) : Prop :=
  WellFounded (RuleDep r)

/-- A TSS `T` is well-founded iff every rule of `T` is well-founded. -/
def WellFoundedTSS {S : Sig} {Act V : Type} (T : TSS S Act V) : Prop :=
  ∀ r, T.rules r → WellFoundedRule r

/-- Combined predicate for a well-founded pure `tyft` TSS. -/
def IsWellFoundedTyftTSS {S : Sig} {Act V : Type} (T : TSS S Act V) : Prop :=
  IsTyftTSS T ∧ WellFoundedTSS T

/-- Combined predicate for a well-founded `tyft`/`tyxt` TSS. -/
def IsWellFoundedTyftTyxtTSS {S : Sig} {Act V : Type} (T : TSS S Act V) : Prop :=
  IsTyftTyxtTSS T ∧ WellFoundedTSS T

/-- Any premise-free rule (axiom) is trivially well-founded. -/
theorem wellFoundedRule_nil {S : Sig} {Act V : Type} (r : Rule S Act V)
    (hnil : r.premises = []) : WellFoundedRule r := by
  refine ⟨fun v => Acc.intro v (fun u huv => ?_)⟩
  rcases huv with ⟨f, hf, _⟩
  rw [hnil] at hf
  cases hf

/-- Ranking-function criterion: if `rank : V → Nat` strictly increases along every dependency edge
`RuleDep r u v`, then `r` is well-founded. -/
theorem wellFoundedRule_of_rank {S : Sig} {Act V : Type} (r : Rule S Act V)
    (rank : V → Nat) (hrank : ∀ u v, RuleDep r u v → rank u < rank v) :
    WellFoundedRule r :=
  Subrelation.wf (fun {u v} h => hrank u v h) (InvImage.wf rank Nat.lt_wfRel.wf)

/-- A self-loop `RuleDep r u u` refutes `WellFoundedRule r`. -/
theorem not_wellFoundedRule_of_self_loop {S : Sig} {Act V : Type} {r : Rule S Act V}
    {u : V} (hloop : RuleDep r u u) : ¬ WellFoundedRule r := by
  intro hwf
  have hacc := hwf.apply u
  induction hacc with
  | intro x _ ih =>
    exact ih x hloop hloop

/-- A 2-cycle `RuleDep r u v` and `RuleDep r v u` refutes `WellFoundedRule r`. -/
theorem not_wellFoundedRule_of_two_cycle {S : Sig} {Act V : Type} {r : Rule S Act V}
    {u v : V} (huv : RuleDep r u v) (hvu : RuleDep r v u) : ¬ WellFoundedRule r := by
  intro hwf
  have haux : ∀ x, Acc (RuleDep r) x → (x = u → False) ∧ (x = v → False) := by
    intro x hacc
    induction hacc with
    | intro y _ ih =>
      exact ⟨fun hy => (ih v (hy ▸ hvu)).2 rfl, fun hy => (ih u (hy ▸ huv)).1 rfl⟩
  exact (haux u (hwf.apply u)).1 rfl

/-! ## Section 3: Computable Boolean Validators for Concrete `tyft` Specifications -/

/-- Computable duplicate-free check on a list over a decidable type. -/
def listNodupB {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => !(x ∈ xs) && listNodupB xs

/-- If `listNodupB xs = true`, then indexing `xs` at `Fin xs.length` is injective. -/
theorem listNodupB_getElem_inj {α : Type} [DecidableEq α] :
    ∀ (xs : List α), listNodupB xs = true →
      ∀ (i j : Fin xs.length), xs[i] = xs[j] → i = j
  | [], _, i, _, _ => Fin.elim0 i
  | x :: xs, hnd, i, j, hij => by
    simp only [listNodupB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hnd
    rcases hnd with ⟨hxnot, hxs⟩
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ] at hij
        exact False.elim (hxnot (hij ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj)))
    | succ i' =>
      cases j with
      | zero =>
        simp only [Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ] at hij
        exact False.elim (hxnot (hij.symm ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi)))
      | succ j' =>
        simp only [Fin.getElem_fin, List.getElem_cons_succ] at hij
        have heq := listNodupB_getElem_inj xs hxs
          ⟨i', Nat.lt_of_succ_lt_succ hi⟩ ⟨j', Nat.lt_of_succ_lt_succ hj⟩ hij
        cases heq
        rfl

/-- Extract the variable name if a term is `.var v`, otherwise `none`. -/
def termAsVar {S : Sig} {V : Type} : Term S V → Option V
  | .var v => some v
  | .app _ _ => none

/-- Computable validator checking that a conclusion formula `c` is in `tyft` form. -/
def isTyftConclusionB {S : Sig} {Act V : Type} [DecidableEq V]
    (c : TransFormula S Act V) : Bool :=
  match c.src with
  | .var _ => false
  | .app f args =>
    (List.finRange (S.arity f)).all (fun i => (termAsVar (args i)).isSome) &&
      listNodupB ((List.finRange (S.arity f)).filterMap (fun i => termAsVar (args i)))

/-- Computable validator checking that a rule `r` satisfies all `IsTyftRule` conditions. -/
def isTyftRuleB {S : Sig} {Act V : Type} [DecidableEq V] (r : Rule S Act V) : Bool :=
  isTyftConclusionB r.conclusion &&
    r.premises.all (fun f => (termAsVar f.dst).isSome) &&
    listNodupB (r.premises.filterMap (fun f => termAsVar f.dst)) &&
    r.premises.all (fun f =>
      match termAsVar f.dst with
      | none => false
      | some y => !(y ∈ r.conclusion.src.vars))

/-- Computable validator checking that `rank : V → Nat` strictly increases along every premise
dependency of `r`. -/
def isRankedWellFoundedB {S : Sig} {Act V : Type} [DecidableEq V]
    (rank : V → Nat) (r : Rule S Act V) : Bool :=
  r.premises.all (fun f =>
    match termAsVar f.dst with
    | none => true
    | some v => f.src.vars.all (fun u => decide (rank u < rank v)))

/-- Helper lemma: if every element `a` of `xs` satisfies `(g a).isSome`, then `filterMap g xs`
has the same length as `xs`. -/
private theorem filterMap_all_some_length {α β : Type} (g : α → Option β) :
    ∀ (xs : List α), (∀ a ∈ xs, (g a).isSome) → (xs.filterMap g).length = xs.length
  | [], _ => rfl
  | a :: xs, hs => by
    have ha : (g a).isSome := hs a (List.mem_cons_self ..)
    cases hga : g a with
    | none => rw [hga] at ha; cases ha
    | some b =>
      have ih := filterMap_all_some_length g xs (fun x hx => hs x (List.mem_cons_of_mem _ hx))
      rw [List.filterMap_cons_some hga, List.length_cons, List.length_cons, ih]

/-- Helper lemma: if every element `a` of `xs` satisfies `(g a).isSome`, then `filterMap g xs`
preserves element indexing. -/
private theorem filterMap_all_some_getElem {α β : Type} (g : α → Option β) :
    ∀ (xs : List α) (hs : ∀ a ∈ xs, (g a).isSome) (i : Fin xs.length),
      g xs[i.val] = some ((xs.filterMap g)[i.val]'(by
        rw [filterMap_all_some_length g xs hs]; exact i.isLt))
  | [], _, i => Fin.elim0 i
  | a :: xs, hs, ⟨idx, hidx⟩ => by
    have ha : (g a).isSome := hs a (List.mem_cons_self ..)
    cases hga : g a with
    | none => rw [hga] at ha; cases ha
    | some b =>
      cases idx with
      | zero =>
        simp only [List.getElem_cons_zero, List.filterMap_cons_some hga]
        exact hga
      | succ idx' =>
        simp only [List.getElem_cons_succ, List.filterMap_cons_some hga]
        exact filterMap_all_some_getElem g xs
          (fun x hx => hs x (List.mem_cons_of_mem _ hx)) ⟨idx', Nat.lt_of_succ_lt_succ hidx⟩

/-- Soundness of the computable `tyft` conclusion checker `isTyftConclusionB`. -/
theorem isTyftConclusion_of_bool {S : Sig} {Act V : Type} [DecidableEq V]
    {c : TransFormula S Act V} (hb : isTyftConclusionB c = true) :
    IsTyftConclusion c := by
  unfold isTyftConclusionB at hb
  cases hsrc : c.src with
  | var _ => rw [hsrc] at hb; cases hb
  | app f args =>
    rw [hsrc] at hb
    simp only [Bool.and_eq_true, List.all_eq_true] at hb
    rcases hb with ⟨hall, hnd⟩
    have hs : ∀ i ∈ List.finRange (S.arity f), (termAsVar (args i)).isSome := hall
    have hfm_len := filterMap_all_some_length (fun i => termAsVar (args i))
      (List.finRange (S.arity f)) hs
    have hlen : ((List.finRange (S.arity f)).filterMap (fun i => termAsVar (args i))).length =
        S.arity f := by
      rw [hfm_len, List.length_finRange]
    let xs : Fin (S.arity f) → V := fun i =>
      ((List.finRange (S.arity f)).filterMap (fun j => termAsVar (args j)))[i.val]'(by omega)
    refine ⟨f, xs, ?_, ?_⟩
    · intro i j hij
      have hinj := listNodupB_getElem_inj _ hnd
        ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij
      exact Fin.ext (Fin.mk.inj hinj)
    · rw [hsrc]
      apply congrArg (Term.app f)
      funext i
      have hget := filterMap_all_some_getElem (fun j => termAsVar (args j))
        (List.finRange (S.arity f)) hs ⟨i.val, by rw [List.length_finRange]; exact i.isLt⟩
      simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta] at hget
      cases harg : args i with
      | var v =>
        rw [harg] at hget
        simp only [termAsVar, Option.some.injEq] at hget
        exact congrArg Term.var hget
      | app _ _ =>
        rw [harg] at hget
        simp only [termAsVar] at hget
        cases hget

/-- Soundness of the computable `tyft` rule validator `isTyftRuleB`. -/
theorem isTyftRule_of_bool {S : Sig} {Act V : Type} [DecidableEq V]
    {r : Rule S Act V} (hb : isTyftRuleB r = true) : IsTyftRule r := by
  unfold isTyftRuleB at hb
  simp only [Bool.and_eq_true, List.all_eq_true] at hb
  rcases hb with ⟨⟨⟨hconc, hvar⟩, hnd⟩, hdisj⟩
  refine ⟨isTyftConclusion_of_bool hconc, ?_, ?_, ?_⟩
  · intro f hf
    have hsome := hvar f hf
    cases hdst : f.dst with
    | var y => exact ⟨y, rfl⟩
    | app _ _ => simp [hdst, termAsVar] at hsome
  · intro i j y hi hj
    have hfm_len := filterMap_all_some_length (fun f : TransFormula S Act V => termAsVar f.dst)
      r.premises hvar
    have hi' := filterMap_all_some_getElem (fun f : TransFormula S Act V => termAsVar f.dst)
      r.premises hvar i
    have hj' := filterMap_all_some_getElem (fun f : TransFormula S Act V => termAsVar f.dst)
      r.premises hvar j
    simp only [Fin.getElem_fin] at hi hj
    rw [hi] at hi'
    rw [hj] at hj'
    simp only [termAsVar, Option.some.injEq] at hi' hj'
    have heq : (r.premises.filterMap (fun f => termAsVar f.dst))[i.val]'(by omega) =
        (r.premises.filterMap (fun f => termAsVar f.dst))[j.val]'(by omega) :=
      hi'.symm.trans hj'
    have hinj := listNodupB_getElem_inj _ hnd ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ heq
    exact Fin.ext (Fin.mk.inj hinj)
  · intro f hf y hdst hhas
    have hd := hdisj f hf
    rw [hdst] at hd
    simp only [termAsVar, Bool.not_eq_true', decide_eq_false_iff_not] at hd
    exact hd ((Term.mem_vars_iff _ _).mpr hhas)

/-- Soundness of the computable ranked well-foundedness validator `isRankedWellFoundedB`. -/
theorem wellFoundedRule_of_rankedBool {S : Sig} {Act V : Type} [DecidableEq V]
    (rank : V → Nat) {r : Rule S Act V} (hb : isRankedWellFoundedB rank r = true) :
    WellFoundedRule r := by
  apply wellFoundedRule_of_rank r rank
  intro u v ⟨f, hf, hu, hdst⟩
  unfold isRankedWellFoundedB at hb
  simp only [List.all_eq_true] at hb
  have hfb := hb f hf
  rw [hdst] at hfb
  simp only [termAsVar, List.all_eq_true, decide_eq_true_eq] at hfb
  exact hfb u ((Term.mem_vars_iff _ _).mpr hu)

/-! ## Section 4: Groote–Vaandrager `tyxt`-Elimination Lemma -/

/-- Lift a transition formula from variable type `V` to `V ⊕ Nat` along `Sum.inl`. -/
def liftFormulaInl {S : Sig} {Act V : Type} (f : TransFormula S Act V) :
    TransFormula S Act (V ⊕ Nat) where
  src := f.src.rename Sum.inl
  act := f.act
  dst := f.dst.rename Sum.inl

/-- Lift a rule from variable type `V` to `V ⊕ Nat` along `Sum.inl`. -/
def liftRuleInl {S : Sig} {Act V : Type} (r : Rule S Act V) : Rule S Act (V ⊕ Nat) where
  premises := r.premises.map liftFormulaInl
  conclusion := liftFormulaInl r.conclusion

/-- Variable substitution instantiating a `tyxt` source variable `x : V` with the flat operator
pattern `f(inr 0, …, inr (arity f - 1))` while lifting every other variable `v ≠ x` to `inl v`. -/
noncomputable def instTyxtSub {S : Sig} {V : Type} (x : V) (f : S.Op) :
    V → Term S (V ⊕ Nat) :=
  fun v =>
    letI := Classical.propDecidable (v = x)
    if v = x then .app f (fun j => .var (.inr j.val)) else .var (.inl v)

/-- Apply `instTyxtSub x f` to a transition formula. -/
noncomputable def instTyxtFormula {S : Sig} {Act V : Type}
    (x : V) (f : S.Op) (tf : TransFormula S Act V) : TransFormula S Act (V ⊕ Nat) where
  src := tf.src.subst (instTyxtSub x f)
  act := tf.act
  dst := tf.dst.subst (instTyxtSub x f)

/-- Instantiate a `tyxt` rule `r` (with conclusion source `.var x`) at operator `f : S.Op`,
yielding a pure `tyft` rule over the extended variable space `V ⊕ Nat`. -/
noncomputable def instTyxtRule {S : Sig} {Act V : Type}
    (r : Rule S Act V) (x : V) (f : S.Op) : Rule S Act (V ⊕ Nat) where
  premises := r.premises.map (instTyxtFormula x f)
  conclusion := instTyxtFormula x f r.conclusion

/-- The `tyxt`-eliminated pure `tyft` TSS `elimTyxt T` over `V ⊕ Nat`: retains every `tyft` rule
of `T` lifted via `Sum.inl`, and replaces every `tyxt` rule `r` (conclusion source `.var x`) with
its instantiations `instTyxtRule r x f` across all operators `f : S.Op`. -/
noncomputable def elimTyxt {S : Sig} {Act V : Type} (T : TSS S Act V) :
    TSS S Act (V ⊕ Nat) where
  rules r' :=
    (∃ r, T.rules r ∧ IsTyftRule r ∧ r' = liftRuleInl r) ∨
    (∃ r x f, T.rules r ∧ IsTyxtRule r ∧ r.conclusion.src = .var x ∧ r' = instTyxtRule r x f)

/-- Helper: `liftRuleInl` preserves `IsTyftRule`. -/
theorem isTyftRule_liftRuleInl {S : Sig} {Act V : Type} {r : Rule S Act V}
    (h : IsTyftRule r) : IsTyftRule (liftRuleInl r) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases h.conclusion_tyft with ⟨f, xs, hinj, hsrc⟩
    refine ⟨f, fun i => Sum.inl (xs i), fun i j hij => hinj i j (Sum.inl.inj hij), ?_⟩
    simp only [liftRuleInl, liftFormulaInl, hsrc, Term.rename, Term.subst_app, Term.subst_var]
  · intro tf htf
    simp only [liftRuleInl, List.mem_map] at htf
    rcases htf with ⟨g, hg, rfl⟩
    rcases h.premises_var_dst g hg with ⟨y, hy⟩
    exact ⟨.inl y, by simp [liftFormulaInl, hy, Term.rename]⟩
  · rintro ⟨iv, hiv⟩ ⟨jv, hjv⟩ y hi hj
    have hi_len : iv < r.premises.length := by simp [liftRuleInl] at hiv; exact hiv
    have hj_len : jv < r.premises.length := by simp [liftRuleInl] at hjv; exact hjv
    have hi' : (liftFormulaInl r.premises[iv]).dst = .var y := by
      simpa [liftRuleInl] using hi
    have hj' : (liftFormulaInl r.premises[jv]).dst = .var y := by
      simpa [liftRuleInl] using hj
    rcases h.premises_var_dst r.premises[iv] (List.getElem_mem hi_len) with ⟨yi, hyi⟩
    rcases h.premises_var_dst r.premises[jv] (List.getElem_mem hj_len) with ⟨yj, hyj⟩
    simp only [liftFormulaInl, hyi, hyj, Term.rename, Term.subst_var, Term.var.injEq] at hi' hj'
    have hy : yi = yj := Sum.inl.inj (hi'.trans hj'.symm)
    subst hy
    have heq := h.premises_dst_nodup ⟨iv, hi_len⟩ ⟨jv, hj_len⟩ yi hyi hyj
    exact Fin.ext (Fin.mk.inj heq)
  · intro tf htf y hdst hhas
    simp only [liftRuleInl, List.mem_map] at htf
    rcases htf with ⟨g, hg, rfl⟩
    rcases h.premises_var_dst g hg with ⟨yg, hyg⟩
    simp only [liftFormulaInl, hyg, Term.rename, Term.subst_var, Term.var.injEq] at hdst
    subst hdst
    simp only [liftRuleInl, liftFormulaInl, Term.hasVar_rename] at hhas
    rcases hhas with ⟨v, hv, hveq⟩
    have hv' : v = yg := Sum.inl.inj hveq
    subst hv'
    exact h.premises_dst_disjoint_src g hg v hyg hv

/-- Helper: `instTyxtRule r x f` is a pure `tyft` rule whenever `r` is a `tyxt` rule with
conclusion source `.var x`. -/
theorem isTyftRule_instTyxtRule {S : Sig} {Act V : Type} {r : Rule S Act V}
    {x : V} (h : IsTyxtRule r) (hx : r.conclusion.src = .var x) (f : S.Op) :
    IsTyftRule (instTyxtRule r x f) := by
  have hne : ∀ g ∈ r.premises, ∀ y, g.dst = .var y → y ≠ x := by
    intro g hg y hy hxy
    subst hxy
    exact h.premises_dst_disjoint_src g hg y hy (by simp [hx, Term.HasVar])
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨f, fun j => .inr j.val, fun i j hij => Fin.ext (Sum.inr.inj hij), ?_⟩
    simp only [instTyxtRule, instTyxtFormula, hx, Term.subst_var, instTyxtSub, ite_true]
  · intro tf htf
    simp only [instTyxtRule, List.mem_map] at htf
    rcases htf with ⟨g, hg, rfl⟩
    rcases h.premises_var_dst g hg with ⟨y, hy⟩
    have hyx : y ≠ x := hne g hg y hy
    exact ⟨.inl y, by simp [instTyxtFormula, hy, instTyxtSub, hyx]⟩
  · rintro ⟨iv, hiv⟩ ⟨jv, hjv⟩ y hi hj
    have hi_len : iv < r.premises.length := by simp [instTyxtRule] at hiv; exact hiv
    have hj_len : jv < r.premises.length := by simp [instTyxtRule] at hjv; exact hjv
    have hi' : (instTyxtFormula x f r.premises[iv]).dst = .var y := by
      simpa [instTyxtRule] using hi
    have hj' : (instTyxtFormula x f r.premises[jv]).dst = .var y := by
      simpa [instTyxtRule] using hj
    rcases h.premises_var_dst r.premises[iv] (List.getElem_mem hi_len) with ⟨yi, hyi⟩
    rcases h.premises_var_dst r.premises[jv] (List.getElem_mem hj_len) with ⟨yj, hyj⟩
    have hyix : yi ≠ x := hne _ (List.getElem_mem hi_len) yi hyi
    have hyjx : yj ≠ x := hne _ (List.getElem_mem hj_len) yj hyj
    simp only [instTyxtFormula, hyi, hyj, Term.subst_var, instTyxtSub, hyix, hyjx, ite_false,
      Term.var.injEq] at hi' hj'
    have hy : yi = yj := Sum.inl.inj (hi'.trans hj'.symm)
    subst hy
    have heq := h.premises_dst_nodup ⟨iv, hi_len⟩ ⟨jv, hj_len⟩ yi hyi hyj
    exact Fin.ext (Fin.mk.inj heq)
  · intro tf htf y hdst hhas
    simp only [instTyxtRule, List.mem_map] at htf
    rcases htf with ⟨g, hg, rfl⟩
    rcases h.premises_var_dst g hg with ⟨yg, hyg⟩
    have hyg_ne : yg ≠ x := hne g hg yg hyg
    simp only [instTyxtFormula, hyg, Term.subst_var, instTyxtSub, hyg_ne, ite_false,
      Term.var.injEq] at hdst
    subst hdst
    simp only [instTyxtRule, instTyxtFormula, hx, Term.subst_var, instTyxtSub, ite_true,
      Term.HasVar] at hhas
    rcases hhas with ⟨j, hj⟩
    cases hj

/-- **Groote–Vaandrager `tyxt`-Elimination (Format):** `elimTyxt T` is a pure `tyft` TSS. -/
theorem elimTyxt_isTyft {S : Sig} {Act V : Type} (T : TSS S Act V) :
    IsTyftTSS (elimTyxt T) := by
  rintro r' (⟨r, _, htyft, rfl⟩ | ⟨r, x, f, _, htyxt, hx, rfl⟩)
  · exact isTyftRule_liftRuleInl htyft
  · exact isTyftRule_instTyxtRule htyxt hx f

/-- Helper: `liftRuleInl` preserves well-foundedness of the variable dependency graph. -/
theorem wellFoundedRule_liftRuleInl {S : Sig} {Act V : Type} {r : Rule S Act V}
    (h : IsTyftRule r) (hwf : WellFoundedRule r) : WellFoundedRule (liftRuleInl r) := by
  refine ⟨fun w => ?_⟩
  cases w with
  | inr n =>
    refine Acc.intro (Sum.inr n) (fun u huv => ?_)
    rcases huv with ⟨tf, htf, _, hdst⟩
    simp only [liftRuleInl, List.mem_map] at htf
    rcases htf with ⟨g, hg, rfl⟩
    rcases h.premises_var_dst g hg with ⟨yg, hyg⟩
    simp only [liftFormulaInl, hyg, Term.rename, Term.subst_var, Term.var.injEq] at hdst
    cases hdst
  | inl v =>
    have hacc := hwf.apply v
    induction hacc with
    | intro x _ ih =>
      refine Acc.intro (Sum.inl x) (fun u huv => ?_)
      rcases huv with ⟨tf, htf, hu, hdst⟩
      simp only [liftRuleInl, List.mem_map] at htf
      rcases htf with ⟨g, hg, rfl⟩
      rcases h.premises_var_dst g hg with ⟨yg, hyg⟩
      simp only [liftFormulaInl, hyg, Term.rename, Term.subst_var, Term.var.injEq] at hdst
      have hxy : yg = x := Sum.inl.inj hdst
      subst hxy
      simp only [liftFormulaInl, Term.hasVar_rename] at hu
      rcases hu with ⟨u₀, hu₀, rfl⟩
      exact ih u₀ ⟨g, hg, hu₀, hyg⟩

/-- Helper: `instTyxtRule r x f` preserves well-foundedness via the projection
`Sum.inl v ↦ v`, `Sum.inr _ ↦ x`. -/
theorem wellFoundedRule_instTyxtRule {S : Sig} {Act V : Type} {r : Rule S Act V}
    {x : V} (h : IsTyxtRule r) (hx : r.conclusion.src = .var x)
    (hwf : WellFoundedRule r) (f : S.Op) :
    WellFoundedRule (instTyxtRule r x f) := by
  let proj : V ⊕ Nat → V := Sum.elim id (fun _ => x)
  have hsub : ∀ u v, RuleDep (instTyxtRule r x f) u v → RuleDep r (proj u) (proj v) := by
    intro u v ⟨tf, htf, hu, hdst⟩
    simp only [instTyxtRule, List.mem_map] at htf
    rcases htf with ⟨g, hg, rfl⟩
    rcases h.premises_var_dst g hg with ⟨yg, hyg⟩
    have hyg_ne : yg ≠ x := fun heq =>
      h.premises_dst_disjoint_src g hg yg hyg (by simp [hx, heq, Term.HasVar])
    simp only [instTyxtFormula, hyg, Term.subst_var, instTyxtSub, hyg_ne, ite_false,
      Term.var.injEq] at hdst
    subst hdst
    simp only [instTyxtFormula, Term.hasVar_subst] at hu
    rcases hu with ⟨w, hw, hwu⟩
    have hproj : proj u = w := by
      unfold instTyxtSub at hwu
      by_cases hwx : w = x
      · subst hwx
        simp only [ite_true, Term.HasVar] at hwu
        rcases hwu with ⟨j, rfl⟩
        rfl
      · simp only [hwx, ite_false, Term.HasVar] at hwu
        cases hwu
        rfl
    exact ⟨g, hg, hproj ▸ hw, hyg⟩
  exact Subrelation.wf (fun {u v} h => hsub u v h) (InvImage.wf proj hwf)

/-- **Groote–Vaandrager `tyxt`-Elimination (Well-Foundedness):** If `T` is well-founded, then
`elimTyxt T` is also well-founded. -/
theorem elimTyxt_wellFounded {S : Sig} {Act V : Type} {T : TSS S Act V}
    (hwf : WellFoundedTSS T) : WellFoundedTSS (elimTyxt T) := by
  rintro r' (⟨r, hr, htyft, rfl⟩ | ⟨r, x, f, hr, htyxt, hx, rfl⟩)
  · exact wellFoundedRule_liftRuleInl htyft (hwf r hr)
  · exact wellFoundedRule_instTyxtRule htyxt hx (hwf r hr) f

/-- Evaluation identity for `liftRuleInl`: evaluating a renamed term under `σ : V ⊕ Nat → CTerm S`
equals evaluating the original term under `σ ∘ Sum.inl`. -/
private theorem eval_rename_inl {S : Sig} {V : Type}
    (σ : V ⊕ Nat → CTerm S) (t : Term S V) :
    (t.rename Sum.inl).eval σ = t.eval (fun v => σ (.inl v)) := by
  rw [Term.rename, Term.eval_subst]
  rfl

/-- Evaluation identity for `instTyxtSub`: evaluating `t.subst (instTyxtSub x f)` under
`σ : V ⊕ Nat → CTerm S` equals evaluating `t` under the substitution mapping `x` to
`f(σ (inr 0), …, σ (inr (arity f - 1)))` and `v ≠ x` to `σ (inl v)`. -/
private theorem eval_instTyxtSub {S : Sig} {V : Type}
    (x : V) (f : S.Op) (σ : V ⊕ Nat → CTerm S) (t : Term S V) :
    (t.subst (instTyxtSub x f)).eval σ =
      t.eval (fun v =>
        letI := Classical.propDecidable (v = x)
        if v = x then .app f (fun j => σ (.inr j.val)) else σ (.inl v)) := by
  rw [Term.eval_subst]
  apply Term.subst_congr
  intro v _
  unfold instTyxtSub
  letI := Classical.propDecidable (v = x)
  by_cases hvx : v = x
  · simp [hvx]
  · simp [hvx]

/-- **Groote–Vaandrager `tyxt`-Elimination (Semantic Equivalence):** Every `tyft`/`tyxt` TSS `T`
derives the exact same transitions on closed terms `CTerm S` as its pure `tyft` elimination
`elimTyxt T`. -/
theorem elimTyxt_equiv {S : Sig} {Act V : Type} {T : TSS S Act V}
    (hty : IsTyftTyxtTSS T) : TSSEquiv T (elimTyxt T) := by
  intro p a q
  constructor
  · intro hstep
    induction hstep with
    | rule r hr σ _ ih =>
      rcases hty r hr with htyft | htyxt
      · let σ' : V ⊕ Nat → CTerm S := Sum.elim σ (fun _ => r.conclusion.src.eval σ)
        have hrule : (elimTyxt T).rules (liftRuleInl r) := Or.inl ⟨r, hr, htyft, rfl⟩
        have hstep' := TSSStep.rule (liftRuleInl r) hrule σ' (by
          intro tf htf
          simp only [liftRuleInl, List.mem_map] at htf
          rcases htf with ⟨g, hg, rfl⟩
          simp only [liftFormulaInl, eval_rename_inl, σ', Sum.elim_inl]
          exact ih g hg)
        simpa only [liftRuleInl, liftFormulaInl, eval_rename_inl, σ', Sum.elim_inl] using hstep'
      · rcases htyxt.conclusion_tyxt with ⟨x, hx⟩
        cases hσx : σ x with
        | var e => exact Empty.elim e
        | app f args =>
          let σ' : V ⊕ Nat → CTerm S := fun w =>
            match w with
            | .inl v => σ v
            | .inr n => if hn : n < S.arity f then args ⟨n, hn⟩ else .app f args
          have hsub_eq : ∀ t : Term S V, (t.subst (instTyxtSub x f)).eval σ' = t.eval σ := by
            intro t
            rw [eval_instTyxtSub]
            apply Term.subst_congr
            intro v _
            letI := Classical.propDecidable (v = x)
            by_cases hvx : v = x
            · subst hvx
              simp only [ite_true, hσx]
              apply congrArg (Term.app f)
              funext j
              simp [σ', j.isLt]
            · simp [hvx, σ']
          have hrule : (elimTyxt T).rules (instTyxtRule r x f) :=
            Or.inr ⟨r, x, f, hr, htyxt, hx, rfl⟩
          have hstep' := TSSStep.rule (instTyxtRule r x f) hrule σ' (by
            intro tf htf
            simp only [instTyxtRule, List.mem_map] at htf
            rcases htf with ⟨g, hg, rfl⟩
            simp only [instTyxtFormula, hsub_eq]
            exact ih g hg)
          simpa only [instTyxtRule, instTyxtFormula, hsub_eq] using hstep'
  · intro hstep
    induction hstep with
    | rule r' hr' σ _ ih =>
      rcases hr' with ⟨r, hr, _, rfl⟩ | ⟨r, x, f, hr, _, _, rfl⟩
      · let τ : V → CTerm S := fun v => σ (.inl v)
        have hstep' := TSSStep.rule r hr τ (by
          intro g hg
          have hmem : liftFormulaInl g ∈ (liftRuleInl r).premises :=
            List.mem_map_of_mem hg
          simpa only [liftFormulaInl, eval_rename_inl] using ih _ hmem)
        simpa only [liftRuleInl, liftFormulaInl, eval_rename_inl] using hstep'
      · let τ : V → CTerm S := fun v =>
          letI := Classical.propDecidable (v = x)
          if v = x then .app f (fun j => σ (.inr j.val)) else σ (.inl v)
        have hstep' := TSSStep.rule r hr τ (by
          intro g hg
          have hmem : instTyxtFormula x f g ∈ (instTyxtRule r x f).premises :=
            List.mem_map_of_mem hg
          simpa only [instTyxtFormula, eval_instTyxtSub] using ih _ hmem)
        simpa only [instTyxtRule, instTyxtFormula, eval_instTyxtSub] using hstep'

/-- Combined `tyxt`-elimination theorem: every well-founded `tyft`/`tyxt` TSS `T` admits a
semantically equivalent well-founded pure `tyft` TSS `elimTyxt T`. -/
theorem tyxt_elimination {S : Sig} {Act V : Type} {T : TSS S Act V}
    (h : IsWellFoundedTyftTyxtTSS T) :
    IsWellFoundedTyftTSS (elimTyxt T) ∧ TSSEquiv T (elimTyxt T) :=
  ⟨⟨elimTyxt_isTyft T, elimTyxt_wellFounded h.2⟩, elimTyxt_equiv h.1⟩

/-! ## Section 5: Congruence-Closure Relation (`BisimCong`) -/

/-- The one-layer-per-operator congruence closure of strong bisimilarity `Bisim T`: the least
relation on closed terms `CTerm S` containing `Bisim T` and closed under all signature operators
`f : S.Op`. Notice that transitivity is deliberately omitted from this inductive closure so that
proof-tree induction directly establishes the transfer property without increasing derivation
heights. -/
inductive BisimCong {S : Sig} {Act V : Type} (T : TSS S Act V) :
    CTerm S → CTerm S → Prop where
  -- Inclusion of strong bisimilarity.
  | bisim {p q : CTerm S} : Bisim T p q → BisimCong T p q
  -- Closure under every signature operator `f : S.Op`.
  | app {f : S.Op} {ps qs : Fin (S.arity f) → CTerm S} :
      (∀ i, BisimCong T (ps i) (qs i)) → BisimCong T (.app f ps) (.app f qs)

/-- `BisimCong T` is reflexive. -/
theorem BisimCong.refl {S : Sig} {Act V : Type} (T : TSS S Act V) (p : CTerm S) :
    BisimCong T p p :=
  .bisim (Bisim.refl p)

/-- `BisimCong T` is symmetric. -/
theorem BisimCong.symm {S : Sig} {Act V : Type} {T : TSS S Act V} {p q : CTerm S}
    (h : BisimCong T p q) : BisimCong T q p := by
  induction h with
  | bisim hb => exact .bisim hb.symm
  | app _ ih => exact .app ih

/-- **Open-Term Substitution Congruence for `BisimCong`:** For every open term `t : Term S W`
and closed substitutions `σ₁, σ₂ : W → CTerm S`, pointwise `BisimCong T (σ₁ w) (σ₂ w)` on all
variables occurring in `t` implies `BisimCong T (t.eval σ₁) (t.eval σ₂)`. -/
theorem BisimCong.eval_congr {S : Sig} {Act V W : Type} {T : TSS S Act V}
    (t : Term S W) {σ₁ σ₂ : W → CTerm S}
    (hσ : ∀ w, t.HasVar w → BisimCong T (σ₁ w) (σ₂ w)) :
    BisimCong T (t.eval σ₁) (t.eval σ₂) := by
  induction t using Term.ind with
  | hvar w => exact hσ w rfl
  | happ f args ih =>
    exact .app (fun i => ih i (fun w hw => hσ w ⟨i, hw⟩))

/-- Reduction of `IsCongruence T` to proving that `BisimCong T` is a strong bisimulation. -/
theorem isCongruence_of_bisimCong_bisim {S : Sig} {Act V : Type} {T : TSS S Act V}
    (hbis : IsBisimulation T (BisimCong T)) : IsCongruence T := by
  intro f ps qs hargs
  exact bisim_of_isBisimulation hbis (.app (fun i => .bisim (hargs i)))

end PNP.GV92TyftStratifiedModelCore
