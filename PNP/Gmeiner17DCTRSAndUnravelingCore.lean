/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Huet80AbstractRewritingCore

/-!
# Gmeiner (2017): Deterministic CTRSs, Sequential Unraveling `U_seq`, Back-Translation, and Lemmas 6 & 9

This module lays the zero-Mathlib (`ml = 0`) term-rewriting foundation for Karl Gmeiner,
*"Confluence of Conditional Term Rewrite Systems via Transformations"*, *WPTE 2016 / EPTCS*
Vol. 235 (2017), pp. 32–45 (`doi:10.4204/EPTCS.235.3`, `arXiv:1701.00638v1`), building directly
over `PNP.Huet80AbstractRewritingCore`.

## Main Components

1. **First-Order Terms, Positions, Subterms, Replacement, and Substitutions (Section 1):**
   - Polymorphic first-order terms `Term F`, position orders (`Pos.Prefix`, `Pos.StrictPrefix`,
     `Pos.Parallel`), subterm extraction `Term.subterm?`, replacement `Term.replace`, substitution
     `Term.subst`, and symbol translation `Term.mapSym`.
2. **Oriented Conditional Rules, DCTRSs, Stratified Rewriting, and Right-Stability (Section 2):**
   - Conditional rules `CRule Sym`, exact unoptimized variable accumulation `CRule.varList`
     (`X_i = Var(l, t_0, ..., t_{i-1})`), determinism (`IsDCTRS`), underlying unconditional
     rewriting (`UStepU`), right-stability (`IsRightStable`), stratified conditional relation
     `CStepDepth R d` (`→_{R,d}`), and oriented conditional relation `CStep R` (`→_R`).
3. **Sequential Unraveling `U_seq(R)` and Back-Translation `tb` (Section 3):**
   - Extended signature `USym Sym`, original-term embedding `embed`, four-family inductive rule
     characterization `InUseq R` (Definition 1), one-step reduction `UStepAt` / `UStep`, and
     back-translation `tb` (Definition 3) with `tb_embed`, `tb_intro_eq`, and `tb_switch_eq`.
4. **Completeness and Back-Translation Monotony (Section 4):**
   - **Lemma 6 (`lemma6_completeness`, `lemma6_completeness_star`):** `s →_R t → s →⁺_{U_seq(R)} t`.
   - Exact one-step descendant relation (`OneStepDesc`) and **Lemma 9 (`lemma9_tb_monotony`)** via
     general context monotony (`tb_replace_redStar`).
-/

namespace PNP.Gmeiner17

open PNP.Huet80AbstractRewritingCore

/-! ## Section 0: Decidable, List, and Deduplication Helpers -/

/-- Rewrites a conditional expression to its true branch under a true guard. -/
theorem ite_of_true {α : Type} {p : Prop} [Decidable p] {a b : α} (h : p) : (if p then a else b) = a := by simp [h]
/-- Rewrites a conditional expression to its false branch under a false guard. -/
theorem ite_of_false {α : Type} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) : (if p then a else b) = b := by simp [h]
/-- If `xs[i]? = some a`, then `i < xs.length`. -/
theorem lt_of_getElem?_eq_some {α : Type} {xs : List α} {i : Nat} {a : α} (h : xs[i]? = some a) : i < xs.length :=
  Nat.lt_of_not_ge fun hge => by rw [List.getElem?_eq_none hge] at h; cases h
/-- If `xs[i]? = some a`, then `(xs.set i b)[i]? = some b`. -/
theorem getElem?_set_self_of_some {α : Type} {xs : List α} {i : Nat} {a b : α} (h : xs[i]? = some a) :
    (xs.set i b)[i]? = some b := by
  rw [List.getElem?_eq_getElem (by simp [lt_of_getElem?_eq_some h]), List.getElem_set_self]

/-- Setting index `i` to its existing value `a` leaves `xs` unchanged. -/
theorem list_set_self_of_some {α : Type} {xs : List α} {i : Nat} {a : α}
    (h : xs[i]? = some a) : xs.set i a = xs := by
  have heq : xs[i]'(lt_of_getElem?_eq_some h) = a :=
    Option.some.inj ((List.getElem?_eq_getElem (lt_of_getElem?_eq_some h)).symm.trans h)
  exact List.ext_getElem (by simp) fun j _ _ => by
    by_cases hji : j = i
    · subst hji; simp [heq]
    · rw [List.getElem_set_ne (Ne.symm hji)]

/-- Setting the same index twice retains only the second value. -/
theorem list_set_set_same {α : Type} (xs : List α) (i : Nat) (a b : α) :
    (xs.set i a).set i b = xs.set i b :=
  List.ext_getElem (by simp) fun j _ _ => by
    by_cases hji : j = i
    · subst hji; simp
    · simp [List.getElem_set_ne (Ne.symm hji)]

/-- Setting two distinct indices commutes. -/
theorem list_set_comm {α : Type} (xs : List α) {i j : Nat} (hij : i ≠ j) (a b : α) :
    (xs.set i a).set j b = (xs.set j b).set i a :=
  List.ext_getElem (by simp) fun k _ _ => by
    by_cases hki : k = i
    · subst hki; rw [List.getElem_set_ne (Ne.symm hij), List.getElem_set_self, List.getElem_set_self]
    · by_cases hkj : k = j
      · subst hkj; rw [List.getElem_set_self, List.getElem_set_ne hij, List.getElem_set_self]
      · simp [List.getElem_set_ne (Ne.symm hki), List.getElem_set_ne (Ne.symm hkj)]

/-- Mapping a function that fixes every member of `xs` yields `xs`. -/
theorem list_map_eq_self {α : Type} {f : α → α} :
    ∀ {xs : List α}, (∀ a ∈ xs, f a = a) → xs.map f = xs
  | [], _ => rfl
  | a :: _, h => by
    simp only [List.map_cons, h a (List.mem_cons_self ..),
      list_map_eq_self (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- Order-preserving deduplication of a list of variable identifiers. -/
def dedup : List Nat → List Nat
  | [] => []
  | x :: xs => if x ∈ xs then dedup xs else x :: dedup xs

/-- Membership in `dedup xs` coincides with membership in `xs`. -/
theorem mem_dedup {x : Nat} : ∀ {xs : List Nat}, x ∈ dedup xs ↔ x ∈ xs
  | [] => Iff.rfl
  | y :: ys => by
    unfold dedup; by_cases hy : y ∈ ys
    · rw [ite_of_true hy, mem_dedup]
      exact ⟨List.mem_cons_of_mem y, fun h => (List.mem_cons.mp h).elim (fun e => e ▸ hy) id⟩
    · rw [ite_of_false hy]; simp [mem_dedup]

/-- Duplicate-free list predicate. -/
inductive NoDup {α : Type} : List α → Prop where
  | nil : NoDup []
  | cons {x : α} {xs : List α} : x ∉ xs → NoDup xs → NoDup (x :: xs)

/-- `dedup xs` always has no duplicate elements. -/
theorem noDup_dedup : ∀ (xs : List Nat), NoDup (dedup xs)
  | [] => NoDup.nil
  | y :: ys => by
    unfold dedup; by_cases hy : y ∈ ys
    · rw [ite_of_true hy]; exact noDup_dedup ys
    · rw [ite_of_false hy]; exact NoDup.cons (fun hm => hy (mem_dedup.mp hm)) (noDup_dedup ys)

/-! ## Section 1: First-Order Terms, Positions, Subterms, Replacement, and Substitutions -/

/-- First-order terms over a function-symbol signature `F` and countable variables `Nat`. -/
inductive Term (F : Type) : Type where
  | var : Nat → Term F
  | app : F → List (Term F) → Term F
  deriving Repr

/-- Structural induction principle for `Term F` lifting predicates across argument lists. -/
theorem Term.ind {F : Type} {P : Term F → Prop}
    (hvar : ∀ x, P (.var x))
    (happ : ∀ f args, (∀ a ∈ args, P a) → P (.app f args)) : ∀ t, P t := by
  intro t; cases t with
  | var x => exact hvar x
  | app f args => exact happ f args (fun a ha => by exact Term.ind hvar happ a)
termination_by t => sizeOf t
decreasing_by
  have h1 : sizeOf a < sizeOf args := List.sizeOf_lt_of_mem ha
  simp_wf; omega

/-- Returns `true` iff a term is a variable. -/
def Term.isVar {F : Type} : Term F → Bool | .var _ => true | .app _ _ => false

mutual
  /-- Collects all variable occurrences in a term (preserving multiplicity for linearity checks). -/
  def Term.vars {F : Type} : Term F → List Nat
    | .var x => [x]
    | .app _ args => Term.varsList args
  /-- Collects all variable occurrences across a list of terms. -/
  def Term.varsList {F : Type} : List (Term F) → List Nat
    | [] => []
    | t :: ts => t.vars ++ Term.varsList ts
end

/-- `Term.varsList` equals `flatMap Term.vars`. -/
theorem Term.varsList_eq_flatMap {F : Type} : ∀ (ts : List (Term F)), Term.varsList ts = ts.flatMap Term.vars
  | [] => rfl | _ :: ts => by simp [Term.varsList, Term.varsList_eq_flatMap ts]
/-- Variable membership in an application term reduces to membership in some argument. -/
theorem Term.mem_vars_app {F : Type} {f : F} {args : List (Term F)} {x : Nat} :
    x ∈ (Term.app f args).vars ↔ ∃ a ∈ args, x ∈ a.vars := by simp [Term.vars, Term.varsList_eq_flatMap]
/-- A term is linear iff no variable occurs more than once in `t.vars`. -/
def Term.isLinear {F : Type} (t : Term F) : Prop := NoDup t.vars
/-- A term is ground iff it contains no variables. -/
def Term.isGround {F : Type} (t : Term F) : Prop := t.vars = []

mutual
  /-- Applies a substitution `σ : Nat → Term F` homomorphically to a term. -/
  def Term.subst {F : Type} (σ : Nat → Term F) : Term F → Term F
    | .var x => σ x
    | .app f args => .app f (Term.substList σ args)
  /-- Applies a substitution `σ` pointwise to a list of terms. -/
  def Term.substList {F : Type} (σ : Nat → Term F) : List (Term F) → List (Term F)
    | [] => []
    | t :: ts => t.subst σ :: Term.substList σ ts
end

/-- `Term.substList σ` coincides with `List.map (Term.subst σ)`. -/
theorem Term.substList_eq_map {F : Type} (σ : Nat → Term F) :
    ∀ (ts : List (Term F)), Term.substList σ ts = ts.map (Term.subst σ)
  | [] => rfl | _ :: ts => by simp [Term.substList, Term.substList_eq_map σ ts]

/-- Substitution on an application term maps across its arguments. -/
theorem Term.subst_app {F : Type} (σ : Nat → Term F) (f : F) (args : List (Term F)) :
    (Term.app f args).subst σ = Term.app f (args.map (Term.subst σ)) := by
  simp [Term.subst, Term.substList_eq_map]

/-- Substitutions agreeing on all variables of `t` produce identical instances of `t`. -/
theorem Term.subst_eq_of_agree {F : Type} {σ₁ σ₂ : Nat → Term F} {t : Term F} :
    (∀ x ∈ t.vars, σ₁ x = σ₂ x) → t.subst σ₁ = t.subst σ₂ :=
  Term.ind (P := fun t => (∀ x ∈ t.vars, σ₁ x = σ₂ x) → t.subst σ₁ = t.subst σ₂)
    (fun x h => h x (List.mem_cons_self ..))
    (fun f _ ih h => by
      rw [Term.subst_app, Term.subst_app]
      exact congrArg (Term.app f) (List.map_congr_left fun a ha =>
        ih a ha fun x hx => h x (Term.mem_vars_app.mpr ⟨a, ha, hx⟩))) t

mutual
  /-- Translates function symbols along `g : F → G` while preserving variables. -/
  def Term.mapSym {F G : Type} (g : F → G) : Term F → Term G
    | .var x => .var x
    | .app f args => .app (g f) (Term.mapSymList g args)
  /-- Translates function symbols across a list of terms. -/
  def Term.mapSymList {F G : Type} (g : F → G) : List (Term F) → List (Term G)
    | [] => []
    | t :: ts => t.mapSym g :: Term.mapSymList g ts
end

/-- `Term.mapSymList g` coincides with `List.map (Term.mapSym g)`. -/
theorem Term.mapSymList_eq_map {F G : Type} (g : F → G) :
    ∀ (ts : List (Term F)), Term.mapSymList g ts = ts.map (Term.mapSym g)
  | [] => rfl | _ :: ts => by simp [Term.mapSymList, Term.mapSymList_eq_map g ts]

/-- Symbol mapping on an application term maps across its arguments. -/
theorem Term.mapSym_app {F G : Type} (g : F → G) (f : F) (args : List (Term F)) :
    (Term.app f args).mapSym g = Term.app (g f) (args.map (Term.mapSym g)) := by
  simp [Term.mapSym, Term.mapSymList_eq_map]

/-- Symbol mapping commutes with substitution. -/
theorem Term.mapSym_subst {F G : Type} (g : F → G) (σ : Nat → Term F) :
    ∀ (t : Term F), (t.subst σ).mapSym g = (t.mapSym g).subst (fun x => (σ x).mapSym g) :=
  Term.ind (P := fun t => (t.subst σ).mapSym g = (t.mapSym g).subst (fun x => (σ x).mapSym g))
    (fun _ => rfl) fun f _ ih => by
      rw [Term.subst_app, Term.mapSym_app, Term.mapSym_app, Term.subst_app, List.map_map, List.map_map]
      exact congrArg (Term.app (g f)) (List.map_congr_left ih)

/-- Symbol mapping preserves variable occurrences. -/
theorem Term.vars_mapSym {F G : Type} (g : F → G) : ∀ (t : Term F), (t.mapSym g).vars = t.vars :=
  Term.ind (P := fun t => (t.mapSym g).vars = t.vars) (fun _ => rfl) fun _ args ih => by
    rw [Term.mapSym_app]; simp only [Term.vars, Term.varsList_eq_flatMap, List.flatMap_map]
    have hc : ∀ (xs : List (Term F)), (∀ a ∈ xs, (a.mapSym g).vars = a.vars) →
        xs.flatMap (fun x => (x.mapSym g).vars) = xs.flatMap Term.vars := fun xs => by
      induction xs with
      | nil => intro _; rfl
      | cons a _ iha =>
        intro h; simp only [List.flatMap_cons]
        rw [h a (List.mem_cons_self ..), iha (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    exact hc args ih

/-! ### Positions, Prefix/Parallel Orders, Subterms, and Replacement -/

/-- A position in a term is a path of `0`-indexed argument indices from the root. -/
abbrev Pos : Type := List Nat

/-- `Pos.Prefix p q` (`p ≤ q`) means `p` is a prefix of `q`. -/
def Pos.Prefix (p q : Pos) : Prop := ∃ r, q = p ++ r

/-- `Pos.StrictPrefix p q` (`p < q`) means `p` is a proper prefix of `q`. -/
def Pos.StrictPrefix (p q : Pos) : Prop := ∃ i r, q = p ++ (i :: r)

/-- `Pos.Parallel p q` (`p ∥ q`) means neither `p` nor `q` is a prefix of the other. -/
def Pos.Parallel (p q : Pos) : Prop := ¬ Pos.Prefix p q ∧ ¬ Pos.Prefix q p

/-- Prefix order on positions is reflexive. -/
theorem Pos.prefix_refl (p : Pos) : Pos.Prefix p p := ⟨[], (List.append_nil p).symm⟩
/-- Prefix order on positions is transitive. -/
theorem Pos.prefix_trans {p q r : Pos} (h1 : Pos.Prefix p q) (h2 : Pos.Prefix q r) : Pos.Prefix p r := by
  rcases h1 with ⟨s1, rfl⟩; rcases h2 with ⟨s2, rfl⟩; exact ⟨s1 ++ s2, List.append_assoc p s1 s2⟩
/-- Prefix order on positions is antisymmetric. -/
theorem Pos.prefix_antisymm {p q : Pos} (h1 : Pos.Prefix p q) (h2 : Pos.Prefix q p) : p = q := by
  rcases h1 with ⟨s1, rfl⟩; rcases h2 with ⟨_, hs2⟩
  have hlen := congrArg List.length hs2; simp only [List.length_append] at hlen
  simp [List.eq_nil_of_length_eq_zero (show s1.length = 0 by omega)]
/-- Strict prefix implies prefix. -/
theorem Pos.strictPrefix_implies_prefix {p q : Pos} (h : Pos.StrictPrefix p q) : Pos.Prefix p q :=
  let ⟨i, r, heq⟩ := h; ⟨i :: r, heq⟩
/-- Prefix decomposes into equality or strict prefix. -/
theorem Pos.prefix_iff_eq_or_strict {p q : Pos} : Pos.Prefix p q ↔ p = q ∨ Pos.StrictPrefix p q :=
  ⟨fun ⟨r, hr⟩ => by cases r with | nil => exact Or.inl (by simp [hr]) | cons i r' => exact Or.inr ⟨i, r', hr⟩,
   fun h => h.elim (fun e => e ▸ Pos.prefix_refl _) Pos.strictPrefix_implies_prefix⟩
/-- `StrictPrefix` cannot hold simultaneously with reverse `Prefix`. -/
theorem Pos.not_prefix_of_strictPrefix {p q : Pos} (h : Pos.StrictPrefix p q) : ¬ Pos.Prefix q p :=
  fun ⟨_, hs⟩ => by
    rcases h with ⟨_, _, rfl⟩
    have hlen := congrArg List.length hs; simp only [List.length_append, List.length_cons] at hlen; omega
/-- Parallelism on positions is symmetric. -/
theorem Pos.parallel_symm {p q : Pos} (h : Pos.Parallel p q) : Pos.Parallel q p := ⟨h.2, h.1⟩

/-- Any two prefixes of a common position are comparable. -/
theorem Pos.comparable_of_common_ext {p₁ p₂ r : Pos}
    (h1 : Pos.Prefix p₁ r) (h2 : Pos.Prefix p₂ r) : Pos.Prefix p₁ p₂ ∨ Pos.Prefix p₂ p₁ := by
  rcases h1 with ⟨s1, rfl⟩; rcases h2 with ⟨s2, hs2⟩
  induction p₁ generalizing p₂ with
  | nil => exact Or.inl ⟨p₂, rfl⟩
  | cons a ps ih =>
    cases p₂ with
    | nil => exact Or.inr ⟨a :: ps, rfl⟩
    | cons b qs =>
      simp only [List.cons_append, List.cons.injEq] at hs2; rcases hs2 with ⟨rfl, ht⟩
      exact (ih ht).elim (fun ⟨t, h⟩ => Or.inl ⟨t, by simp [h]⟩) (fun ⟨t, h⟩ => Or.inr ⟨t, by simp [h]⟩)

/-- If `p ∥ q` and `p ≤ p'`, then `p' ∥ q`. -/
theorem Pos.parallel_of_prefix_left {p p' q : Pos}
    (hpar : Pos.Parallel p q) (hpre : Pos.Prefix p p') : Pos.Parallel p' q :=
  ⟨fun h => hpar.1 (Pos.prefix_trans hpre h), fun h => (Pos.comparable_of_common_ext hpre h).elim hpar.1 hpar.2⟩

/-- Any two positions `p, q` satisfy `p ≤ q`, `q < p`, or `p ∥ q`. -/
theorem Pos.trichotomy (p q : Pos) : Pos.Prefix p q ∨ Pos.StrictPrefix q p ∨ Pos.Parallel p q := by
  induction p generalizing q with
  | nil => exact Or.inl ⟨q, rfl⟩
  | cons a ps ih =>
    cases q with
    | nil => exact Or.inr (Or.inl ⟨a, ps, rfl⟩)
    | cons b qs =>
      by_cases hab : a = b
      · subst hab; rcases ih qs with ⟨r, rfl⟩ | ⟨i, r, h⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨r, rfl⟩
        · exact Or.inr (Or.inl ⟨i, r, by simp [h]⟩)
        · exact Or.inr (Or.inr
            ⟨fun ⟨r, hr⟩ => by simp only [List.cons_append, List.cons.injEq] at hr; exact h1 ⟨r, hr.2⟩,
             fun ⟨r, hr⟩ => by simp only [List.cons_append, List.cons.injEq] at hr; exact h2 ⟨r, hr.2⟩⟩)
      · exact Or.inr (Or.inr
          ⟨fun ⟨r, hr⟩ => by simp only [List.cons_append, List.cons.injEq] at hr; exact hab hr.1.symm,
           fun ⟨r, hr⟩ => by simp only [List.cons_append, List.cons.injEq] at hr; exact hab hr.1⟩)

/-- Returns `some s` when `p` is a valid position in `t` with subterm `s`, else `none`. -/
def Term.subterm? {F : Type} : Term F → Pos → Option (Term F)
  | t, [] => some t
  | .var _, _ :: _ => none
  | .app _ args, i :: p => match args[i]? with | some a => a.subterm? p | none => none

/-- Replaces the subterm of `t` at position `p` with `w`, leaving `t` unchanged if `p ∉ Pos(t)`. -/
def Term.replace {F : Type} : Term F → Pos → Term F → Term F
  | _, [], w => w
  | .var x, _ :: _, _ => .var x
  | .app f args, i :: p, w => match args[i]? with | some a => .app f (args.set i (a.replace p w)) | none => .app f args

/-- Subterm lookup along a concatenated position `p ++ q`. -/
theorem Term.subterm?_append {F : Type} :
    ∀ (t : Term F) (p q : Pos), t.subterm? (p ++ q) = (t.subterm? p).bind (·.subterm? q)
  | _, [], _ => rfl | .var _, _ :: _, _ => rfl
  | .app _ args, i :: p, q => by
    simp only [List.cons_append, Term.subterm?]
    cases args[i]? with | none => rfl | some a => exact Term.subterm?_append a p q

/-- Replacing a subterm at `p` by itself leaves `t` unchanged. -/
theorem Term.replace_self {F : Type} : ∀ {t s : Term F} {p : Pos}, t.subterm? p = some s → t.replace p s = t
  | _, _, [], h => by cases h; rfl | .var _, _, _ :: _, h => by simp [Term.subterm?] at h
  | .app _ args, _, i :: p, h => by
    simp only [Term.subterm?] at h; cases hi : args[i]? with
    | none => rw [hi] at h; cases h
    | some _ => rw [hi] at h; simp only [Term.replace, hi, Term.replace_self h, list_set_self_of_some hi]

/-- Reading back position `p` after replacing at `p` returns `w`. -/
theorem Term.subterm?_replace_same {F : Type} :
    ∀ {t s : Term F} {p : Pos} (w : Term F), t.subterm? p = some s → (t.replace p w).subterm? p = some w
  | _, _, [], _, _ => rfl | .var _, _, _ :: _, _, h => by simp [Term.subterm?] at h
  | .app _ args, _, i :: p, w, h => by
    simp only [Term.subterm?] at h; cases hi : args[i]? with
    | none => rw [hi] at h; cases h
    | some a =>
      rw [hi] at h; simp only [Term.replace, hi, Term.subterm?, getElem?_set_self_of_some hi]
      exact Term.subterm?_replace_same w h

/-- Replacing at `p` does not alter the subterm at any parallel position `q`. -/
theorem Term.subterm?_replace_parallel {F : Type} :
    ∀ (t w : Term F) {p q : Pos}, Pos.Parallel p q → (t.replace p w).subterm? q = t.subterm? q
  | _, _, [], _, hpar => False.elim (hpar.1 ⟨_, rfl⟩) | _, _, _, [], hpar => False.elim (hpar.2 ⟨_, rfl⟩)
  | .var _, _, _ :: _, _ :: _, _ => rfl
  | .app _ args, w, i :: p, j :: q, hpar => by
    simp only [Term.replace]; cases hi : args[i]? with
    | none => rfl
    | some a =>
      simp only [Term.subterm?]; by_cases hij : i = j
      · subst hij; rw [getElem?_set_self_of_some hi, hi]
        exact Term.subterm?_replace_parallel a w
          ⟨fun ⟨r, hr⟩ => hpar.1 ⟨r, by simp [hr]⟩, fun ⟨r, hr⟩ => hpar.2 ⟨r, by simp [hr]⟩⟩
      · rw [List.getElem?_set_ne hij]

/-- Replacing twice at the same valid position keeps only the second replacement. -/
theorem Term.replace_replace_same {F : Type} :
    ∀ {t s : Term F} {p : Pos} (w₁ w₂ : Term F), t.subterm? p = some s → (t.replace p w₁).replace p w₂ = t.replace p w₂
  | _, _, [], _, _, _ => rfl | .var _, _, _ :: _, _, _, h => by simp [Term.subterm?] at h
  | .app _ args, _, i :: p, w₁, w₂, h => by
    simp only [Term.subterm?] at h; cases hi : args[i]? with
    | none => rw [hi] at h; cases h
    | some _ =>
      rw [hi] at h
      simp only [Term.replace, hi, getElem?_set_self_of_some hi, Term.replace_replace_same w₁ w₂ h, list_set_set_same]

/-- Replacing at `p` and then at `p ++ r` equals replacing at `p` with `w₁.replace r w₂`. -/
theorem Term.replace_replace_below {F : Type} :
    ∀ {t s : Term F} {p r : Pos} (w₁ w₂ : Term F),
      t.subterm? p = some s → (t.replace p w₁).replace (p ++ r) w₂ = t.replace p (w₁.replace r w₂)
  | _, _, [], _, _, _, _ => rfl | .var _, _, _ :: _, _, _, _, h => by simp [Term.subterm?] at h
  | .app _ args, _, i :: p, r, w₁, w₂, h => by
    simp only [Term.subterm?] at h; cases hi : args[i]? with
    | none => rw [hi] at h; cases h
    | some _ =>
      rw [hi] at h
      simp only [List.cons_append, Term.replace, hi, getElem?_set_self_of_some hi,
        Term.replace_replace_below w₁ w₂ h, list_set_set_same]

/-- Replacements at parallel positions commute. -/
theorem Term.replace_comm_parallel {F : Type} :
    ∀ (t w₁ w₂ : Term F) {p q : Pos}, Pos.Parallel p q →
      (t.replace p w₁).replace q w₂ = (t.replace q w₂).replace p w₁
  | _, _, _, [], _, hpar => False.elim (hpar.1 ⟨_, rfl⟩) | _, _, _, _, [], hpar => False.elim (hpar.2 ⟨_, rfl⟩)
  | .var _, _, _, _ :: _, _ :: _, _ => rfl
  | .app _ args, w₁, w₂, i :: p, j :: q, hpar => by
    by_cases hij : i = j
    · subst hij
      have hpar' : Pos.Parallel p q :=
        ⟨fun ⟨r, hr⟩ => hpar.1 ⟨r, by simp [hr]⟩, fun ⟨r, hr⟩ => hpar.2 ⟨r, by simp [hr]⟩⟩
      simp only [Term.replace]; cases hi : args[i]? with
      | none => simp [Term.replace, hi]
      | some a =>
        simp only [Term.replace, getElem?_set_self_of_some hi, Term.replace_comm_parallel a w₁ w₂ hpar',
          list_set_set_same]
    · simp only [Term.replace]; cases hi : args[i]? with
      | none => cases hj : args[j]? with
        | none => simp [Term.replace, hi, hj]
        | some _ => simp [Term.replace, List.getElem?_set_ne (Ne.symm hij), hi, hj]
      | some _ => cases hj : args[j]? with
        | none => simp [Term.replace, List.getElem?_set_ne hij, hi, hj]
        | some _ =>
          simp only [Term.replace, List.getElem?_set_ne hij, List.getElem?_set_ne (Ne.symm hij),
            hi, hj, list_set_comm args hij]

/-- Reading an ancestor `p` after replacing at `p ++ r` yields the replaced ancestor subterm. -/
theorem Term.subterm?_replace_above {F : Type} :
    ∀ (t w : Term F) (p r : Pos), (t.replace (p ++ r) w).subterm? p = (t.subterm? p).map (fun u => u.replace r w)
  | _, _, [], _ => rfl | .var _, _, _ :: _, _ => rfl
  | .app _ args, w, i :: p, r => by
    simp only [List.cons_append, Term.replace, Term.subterm?]; cases hi : args[i]? with
    | none => simp [Term.subterm?, hi]
    | some a => simp only [Term.subterm?, getElem?_set_self_of_some hi]; exact Term.subterm?_replace_above a w p r

/-- Replacing strictly below a position `p` preserves the root symbol of `t|_p`. -/
theorem Term.subterm?_replace_strictBelow_root {F : Type} {t w : Term F} {p : Pos} {i : Nat}
    {r : Pos} {f : F} {args : List (Term F)} (ht : t.subterm? p = some (.app f args)) :
    ∃ args', (t.replace (p ++ (i :: r)) w).subterm? p = some (.app f args') ∧ args'.length = args.length := by
  rw [Term.subterm?_replace_above, ht]; simp only [Option.map_some, Term.replace]
  cases hi : args[i]? with
  | none => exact ⟨args, rfl, rfl⟩ | some a => exact ⟨args.set i (a.replace r w), rfl, by simp⟩

/-- Subterm lookup commutes with symbol translation `Term.mapSym`. -/
theorem Term.subterm?_mapSym {F G : Type} (g : F → G) :
    ∀ (t : Term F) (p : Pos), (t.mapSym g).subterm? p = (t.subterm? p).map (Term.mapSym g)
  | _, [] => rfl | .var _, _ :: _ => rfl
  | .app _ args, i :: p => by
    rw [Term.mapSym_app]; simp only [Term.subterm?, List.getElem?_map]
    cases args[i]? with | none => rfl | some a => exact Term.subterm?_mapSym g a p

/-- Replacement commutes with symbol translation `Term.mapSym`. -/
theorem Term.replace_mapSym {F G : Type} (g : F → G) :
    ∀ (t w : Term F) (p : Pos), (t.replace p w).mapSym g = (t.mapSym g).replace p (w.mapSym g)
  | _, _, [] => rfl | .var _, _, _ :: _ => rfl
  | .app _ args, w, i :: p => by
    simp only [Term.replace]; rw [Term.mapSym_app]; simp only [Term.replace, List.getElem?_map]
    cases hi : args[i]? with
    | none => simp [Term.mapSym_app]
    | some a =>
      simp only [Option.map_some]; rw [Term.mapSym_app]; congr 1
      rw [List.map_set, Term.replace_mapSym g a w p]

/-- Every position in `t` lifts to the substituted term `t.subst σ`. -/
theorem Term.subterm?_subst {F : Type} (σ : Nat → Term F) :
    ∀ {t s : Term F} {p : Pos}, t.subterm? p = some s → (t.subst σ).subterm? p = some (s.subst σ)
  | _, _, [], h => by cases h; rfl | .var _, _, _ :: _, h => by simp [Term.subterm?] at h
  | .app _ args, _, i :: p, h => by
    simp only [Term.subterm?] at h; cases hi : args[i]? with
    | none => rw [hi] at h; cases h
    | some _ =>
      rw [hi] at h; rw [Term.subst_app]; simp only [Term.subterm?, List.getElem?_map, hi, Option.map_some]
      exact Term.subterm?_subst σ h

/-- Any position `p` in `t.subst σ` lies at a non-variable position of `t` or inside `σ x`. -/
theorem Term.subterm?_subst_decompose {F : Type} (σ : Nat → Term F) :
    ∀ (t : Term F) {p : Pos} {u : Term F}, (t.subst σ).subterm? p = some u →
      (∃ s, t.subterm? p = some s ∧ s.isVar = false ∧ u = s.subst σ) ∨
      (∃ p₁ p₂ x, p = p₁ ++ p₂ ∧ t.subterm? p₁ = some (.var x) ∧ (σ x).subterm? p₂ = some u)
  | .var x, p, u, h => Or.inr ⟨[], p, x, rfl, rfl, h⟩
  | .app f args, [], _, h => by cases h; exact Or.inl ⟨.app f args, rfl, rfl, rfl⟩
  | .app _ args, i :: p, _, h => by
    rw [Term.subst_app] at h; simp only [Term.subterm?, List.getElem?_map] at h
    cases hi : args[i]? with
    | none => rw [hi] at h; cases h
    | some a =>
      rw [hi] at h; simp only [Option.map_some] at h
      rcases Term.subterm?_subst_decompose σ a h with ⟨s, hs, hnv, rfl⟩ | ⟨p₁, p₂, x, rfl, hp₁, hp₂⟩
      · exact Or.inl ⟨s, by simp [Term.subterm?, hi, hs], hnv, rfl⟩
      · exact Or.inr ⟨i :: p₁, p₂, x, rfl, by simp [Term.subterm?, hi, hp₁], hp₂⟩

/-- Every variable in `t.vars` occurs at some explicit position `p` of `t`. -/
theorem Term.exists_pos_of_mem_vars {F : Type} {t : Term F} {x : Nat} :
    x ∈ t.vars → ∃ p, t.subterm? p = some (.var x) :=
  Term.ind (P := fun t => ∀ {x}, x ∈ t.vars → ∃ p, t.subterm? p = some (.var x))
    (fun _ _ hx => by simp [Term.vars] at hx; subst hx; exact ⟨[], rfl⟩)
    (fun _ args ih _ hx => by
      rcases Term.mem_vars_app.mp hx with ⟨a, ha, hxa⟩
      rcases List.getElem_of_mem ha with ⟨i, hlt, rfl⟩
      rcases ih args[i] ha hxa with ⟨p, hp⟩
      exact ⟨i :: p, by simp [Term.subterm?, List.getElem?_eq_getElem hlt, hp]⟩) t

/-- Every variable occurring at a position of `t` belongs to `t.vars`. -/
theorem Term.mem_vars_of_subterm?_var {F : Type} :
    ∀ {t : Term F} {p : Pos} {x : Nat}, t.subterm? p = some (.var x) → x ∈ t.vars
  | .var _, [], _, h => by cases h; exact List.mem_cons_self ..
  | .var _, _ :: _, _, h => by simp [Term.subterm?] at h | .app _ _, [], _, h => by cases h
  | .app _ args, i :: p, _, h => by
    simp only [Term.subterm?] at h; cases hi : args[i]? with
    | none => rw [hi] at h; cases h
    | some a => rw [hi] at h; exact Term.mem_vars_app.mpr ⟨a, List.mem_of_getElem? hi, Term.mem_vars_of_subterm?_var h⟩

/-! ## Section 2: Conditional Rules, DCTRSs, Stratified Rewriting, and Right-Stability -/

/-- An oriented conditional rewrite rule `l → r ⇐ s_0 →* t_0, ..., s_{k-1} →* t_{k-1}`. -/
structure CRule (Sym : Type) : Type where
  -- Left-hand side `l` of the rule.
  lhs : Term Sym
  -- Right-hand side `r` of the rule.
  rhs : Term Sym
  -- Ordered list of oriented conditions `s_i →* t_i`.
  conds : List (Term Sym × Term Sym)
  deriving Repr

/-- A conditional term rewrite system (CTRS) is a finite list of oriented conditional rules. -/
abbrev CTRS (Sym : Type) : Type := List (CRule Sym)

/-- Exact unoptimized variable binding list `X_i = Var(l, t_0, ..., t_{i-1})` (Definition 1). -/
def CRule.varList {Sym : Type} (α : CRule Sym) : Nat → List Nat
  | 0 => dedup α.lhs.vars
  | i + 1 => match α.conds[i]? with | none => α.varList i | some (_, ti) => dedup (α.varList i ++ ti.vars)

/-- `CRule.varList α i` has no duplicate variables for every index `i`. -/
theorem CRule.noDup_varList {Sym : Type} (α : CRule Sym) : ∀ i, NoDup (α.varList i)
  | 0 => noDup_dedup _
  | i + 1 => by
    simp only [CRule.varList]
    cases α.conds[i]? with | none => exact CRule.noDup_varList α i | some _ => exact noDup_dedup _
/-- Monotonicity of `CRule.varList`: `X_i ⊆ X_{i+1}`. -/
theorem CRule.varList_subset_succ {Sym : Type} (α : CRule Sym) (i : Nat) {x : Nat}
    (hx : x ∈ α.varList i) : x ∈ α.varList (i + 1) := by
  simp only [CRule.varList]
  cases α.conds[i]? with | none => exact hx | some _ => exact mem_dedup.mpr (List.mem_append_left _ hx)
/-- Monotonicity of `CRule.varList` across arbitrary indices `i ≤ j`. -/
theorem CRule.varList_mono {Sym : Type} (α : CRule Sym) {i j : Nat} (hij : i ≤ j) {x : Nat}
    (hx : x ∈ α.varList i) : x ∈ α.varList j := by
  induction hij with | refl => exact hx | step _ ih => exact CRule.varList_subset_succ α _ ih
/-- Every left-hand-side variable belongs to `X_i` for every `i` (unoptimized `U_seq`). -/
theorem CRule.lhs_vars_subset_varList {Sym : Type} (α : CRule Sym) (i : Nat) {x : Nat}
    (hx : x ∈ α.lhs.vars) : x ∈ α.varList i := CRule.varList_mono α (Nat.zero_le i) (mem_dedup.mpr hx)
/-- Every variable of `t_i` belongs to `X_{i+1}`. -/
theorem CRule.cond_rhs_vars_subset_varList_succ {Sym : Type} (α : CRule Sym) {i : Nat}
    {si ti : Term Sym} (hC : α.conds[i]? = some (si, ti)) {x : Nat} (hx : x ∈ ti.vars) :
    x ∈ α.varList (i + 1) := by simp only [CRule.varList, hC, mem_dedup]; exact List.mem_append_right _ hx
/-- Membership characterization for `CRule.varList α (i + 1)`. -/
theorem CRule.mem_varList_succ_iff {Sym : Type} (α : CRule Sym) {i : Nat}
    {si ti : Term Sym} (hC : α.conds[i]? = some (si, ti)) {x : Nat} :
    x ∈ α.varList (i + 1) ↔ x ∈ α.varList i ∨ x ∈ ti.vars := by
  simp only [CRule.varList, hC, mem_dedup, List.mem_append]

/-- Deterministic conditional rule (oriented type-3 rule with `l ∉ V` and `Var(s_i) ⊆ X_i`). -/
def CRule.isDeterministic {Sym : Type} (α : CRule Sym) : Prop :=
  α.lhs.isVar = false ∧ (∀ i si ti, α.conds[i]? = some (si, ti) → ∀ x ∈ si.vars, x ∈ α.varList i) ∧
  (∀ x ∈ α.rhs.vars, x ∈ α.varList α.conds.length)

/-- A CTRS is deterministic (`IsDCTRS`) iff every rule is deterministic. -/
def IsDCTRS {Sym : Type} (R : CTRS Sym) : Prop := ∀ α ∈ R, α.isDeterministic
/-- Underlying unconditional TRS `R_u = { l → r | l → r ⇐ c ∈ R }` (Section 2). -/
def UStepU {Sym : Type} (R : CTRS Sym) : ARS (Term Sym) :=
  fun u v => ∃ α ∈ R, ∃ p σ, u.subterm? p = some (α.lhs.subst σ) ∧ v = u.replace p (α.rhs.subst σ)
/-- A function symbol `f` is defined in `R` if it is the root of some rule's left-hand side. -/
def IsDefinedSym {Sym : Type} (R : CTRS Sym) (f : Sym) : Prop := ∃ α ∈ R, ∃ args, α.lhs = .app f args
/-- A term is a constructor term with respect to `R` if it contains no defined symbol of `R`. -/
def IsConstructorTerm {Sym : Type} (R : CTRS Sym) : Term Sym → Prop :=
  fun t => ∀ p f args, t.subterm? p = some (.app f args) → ¬ IsDefinedSym R f
/-- Right-stability of a conditional rule `α` in `R` (Section 2). -/
def CRule.isRightStable {Sym : Type} (R : CTRS Sym) (α : CRule Sym) : Prop :=
  ∀ i si ti, α.conds[i]? = some (si, ti) →
    ((ti.isLinear ∧ IsConstructorTerm R ti) ∨ (ti.isGround ∧ IsNormalForm (UStepU R) ti)) ∧
    (∀ x ∈ ti.vars, x ∉ α.varList i)
/-- A CTRS `R` is right-stable iff every rule in `R` is right-stable. -/
def IsRightStable {Sym : Type} (R : CTRS Sym) : Prop := ∀ α ∈ R, α.isRightStable R
/-- Stratified conditional rewrite relation `→_{R,d}` of depth `≤ d` (Section 2). -/
def CStepDepth {Sym : Type} (R : CTRS Sym) : Nat → ARS (Term Sym)
  | 0, _, _ => False
  | d + 1, u, v =>
    ∃ α ∈ R, ∃ p σ, u.subterm? p = some (α.lhs.subst σ) ∧ v = u.replace p (α.rhs.subst σ) ∧
      ∀ c ∈ α.conds, RedStar (CStepDepth R d) (c.1.subst σ) (c.2.subst σ)
/-- Oriented CTRS rewrite relation `→_R := ⋃_d →_{R,d}` (Section 2). -/
def CStep {Sym : Type} (R : CTRS Sym) : ARS (Term Sym) := fun u v => ∃ d, CStepDepth R d u v

/-- Monotonicity of stratified conditional rewriting in depth `d`. -/
theorem cStepDepth_mono {Sym : Type} {R : CTRS Sym} :
    ∀ {d₁ d₂ : Nat}, d₁ ≤ d₂ → ∀ {u v : Term Sym}, CStepDepth R d₁ u v → CStepDepth R d₂ u v
  | 0, _, _, _, _, h => False.elim h | _ + 1, 0, hle, _, _, _ => absurd hle (by omega)
  | _ + 1, _ + 1, hle, _, _, ⟨α, hα, p, σ, hp, hv, hconds⟩ =>
    ⟨α, hα, p, σ, hp, hv, fun c hc =>
      RedStar.mono (fun _ _ hs => cStepDepth_mono (Nat.le_of_succ_le_succ hle) hs) (hconds c hc)⟩

/-- Every `RedStar (CStep R)` derivation takes place at some uniform finite depth `d`. -/
theorem redStar_cStep_exists_depth {Sym : Type} {R : CTRS Sym} {u v : Term Sym}
    (h : RedStar (CStep R) u v) : ∃ d, RedStar (CStepDepth R d) u v := by
  induction h with
  | refl => exact ⟨0, RedStar.refl _⟩
  | tail _ hstep ih =>
    rcases ih with ⟨d₁, hd₁⟩; rcases hstep with ⟨d₂, hd₂⟩
    exact ⟨max d₁ d₂, RedStar.tail
      (RedStar.mono (fun _ _ hs => cStepDepth_mono (Nat.le_max_left d₁ d₂) hs) hd₁)
      (cStepDepth_mono (Nat.le_max_right d₁ d₂) hd₂)⟩

/-- Any finite list of `RedStar (CStep R)` derivations shares a uniform finite depth bound `d`. -/
theorem exists_depth_for_conds {Sym : Type} {R : CTRS Sym} (σ : Nat → Term Sym) :
    ∀ (cs : List (Term Sym × Term Sym)),
      (∀ c ∈ cs, RedStar (CStep R) (c.1.subst σ) (c.2.subst σ)) →
      ∃ d, ∀ c ∈ cs, RedStar (CStepDepth R d) (c.1.subst σ) (c.2.subst σ)
  | [], _ => ⟨0, fun _ hm => absurd hm List.not_mem_nil⟩
  | c :: cs, h => by
    rcases redStar_cStep_exists_depth (h c (List.mem_cons_self ..)) with ⟨d₁, hd₁⟩
    rcases exists_depth_for_conds σ cs (fun c' hc' => h c' (List.mem_cons_of_mem _ hc')) with ⟨d₂, hd₂⟩
    exact ⟨max d₁ d₂, fun c' hc' => (List.mem_cons.mp hc').elim
      (fun e => e ▸ RedStar.mono (fun _ _ hs => cStepDepth_mono (Nat.le_max_left d₁ d₂) hs) hd₁)
      (fun hm => RedStar.mono (fun _ _ hs => cStepDepth_mono (Nat.le_max_right d₁ d₂) hs) (hd₂ c' hm))⟩

/-- Introduction rule for `CStep R` when every condition holds under `RedStar (CStep R)`. -/
theorem cStep_of_conds {Sym : Type} {R : CTRS Sym} {α : CRule Sym} (hα : α ∈ R)
    {u : Term Sym} {p : Pos} {σ : Nat → Term Sym} (hp : u.subterm? p = some (α.lhs.subst σ))
    (hconds : ∀ c ∈ α.conds, RedStar (CStep R) (c.1.subst σ) (c.2.subst σ)) :
    CStep R u (u.replace p (α.rhs.subst σ)) :=
  let ⟨d, hd⟩ := exists_depth_for_conds σ α.conds hconds; ⟨d + 1, α, hα, p, σ, hp, rfl, hd⟩

/-- Context closure of `CStepDepth R d` under subterm replacement. -/
theorem cStepDepth_replace_ctx {Sym : Type} {R : CTRS Sym} {d : Nat}
    {u s t : Term Sym} {p : Pos} (hp : u.subterm? p = some s) (hstep : CStepDepth R d s t) :
    CStepDepth R d u (u.replace p t) := by
  cases d with
  | zero => exact False.elim hstep
  | succ _ =>
    rcases hstep with ⟨α, hα, q, σ, hq, rfl, hconds⟩
    refine ⟨α, hα, p ++ q, σ, by rw [Term.subterm?_append, hp]; exact hq, ?_, hconds⟩
    have := Term.replace_replace_below (t := u) (p := p) (r := q) s (α.rhs.subst σ) hp
    rw [Term.replace_self hp] at this; exact this.symm

/-- Context closure of `CStep R` under subterm replacement. -/
theorem cStep_replace_ctx {Sym : Type} {R : CTRS Sym} {u s t : Term Sym} {p : Pos}
    (hp : u.subterm? p = some s) (hstep : CStep R s t) : CStep R u (u.replace p t) :=
  let ⟨d, hd⟩ := hstep; ⟨d, cStepDepth_replace_ctx hp hd⟩

/-- Context closure of `RedStar (CStep R)` under subterm replacement. -/
theorem redStar_cStep_replace_ctx {Sym : Type} {R : CTRS Sym} {u s t : Term Sym} {p : Pos}
    (hp : u.subterm? p = some s) (hred : RedStar (CStep R) s t) : RedStar (CStep R) u (u.replace p t) := by
  induction hred with
  | refl => rw [Term.replace_self hp]; exact RedStar.refl u
  | @tail y z _ hyz ih =>
    have hstep := cStep_replace_ctx (Term.subterm?_replace_same y hp) hyz
    rw [Term.replace_replace_same y z hp] at hstep; exact RedStar.tail ih hstep

/-- Context closure of `RedStar (CStep R)` across an argument list of `Term.app f`. -/
theorem redStar_cStep_app_args {Sym : Type} {R : CTRS Sym} (f : Sym) :
    ∀ {xs ys : List (Term Sym)}, xs.length = ys.length →
      (∀ i (h1 : i < xs.length) (h2 : i < ys.length), RedStar (CStep R) xs[i] ys[i]) →
      RedStar (CStep R) (.app f xs) (.app f ys) := by
  intro xs ys hlen hpw
  suffices ∀ (pre xs' ys' : List (Term Sym)), xs'.length = ys'.length →
      (∀ i (h1 : i < xs'.length) (h2 : i < ys'.length), RedStar (CStep R) xs'[i] ys'[i]) →
      RedStar (CStep R) (.app f (pre ++ xs')) (.app f (pre ++ ys')) from this [] xs ys hlen hpw
  intro pre xs'; induction xs' generalizing pre with
  | nil => intro ys' hlen' _; cases ys' with | nil => exact RedStar.refl _ | cons _ _ => simp at hlen'
  | cons a as ih =>
    intro ys' hlen' hpw'; cases ys' with
    | nil => simp at hlen'
    | cons b bs =>
      have hpos : (Term.app f (pre ++ a :: as)).subterm? [pre.length] = some a := by simp [Term.subterm?]
      have h1 : RedStar (CStep R) (.app f (pre ++ a :: as)) ((Term.app f (pre ++ a :: as)).replace [pre.length] b) :=
        redStar_cStep_replace_ctx hpos (hpw' 0 (by simp) (by simp))
      have hrep : (Term.app f (pre ++ a :: as)).replace [pre.length] b = .app f ((pre ++ [b]) ++ as) := by
        simp only [Term.replace, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
        congr 1; exact List.ext_getElem (by simp) fun j _ _ => by
          by_cases hjp : j < pre.length
          · rw [List.getElem_set_ne (by omega), List.getElem_append_left hjp,
                List.getElem_append_left (by simp; omega), List.getElem_append_left hjp]
          · by_cases hje : j = pre.length
            · subst hje; rw [List.getElem_set_self, List.getElem_append_left (by simp),
                List.getElem_append_right (Nat.le_refl _)]; simp
            · rw [List.getElem_set_ne (by omega), List.getElem_append_right (by omega),
                  List.getElem_append_right (by simp; omega)]
              simp [show j - pre.length = (j - (pre.length + 1)) + 1 by omega]
      rw [hrep] at h1
      have h2 := ih (pre ++ [b]) bs (by simp at hlen'; exact hlen')
        (fun i _ _ => hpw' (i + 1) (by simp; omega) (by simp; omega))
      exact RedStar.trans h1 (by simpa [List.append_assoc] using h2)

/-- Substitutions related pointwise by `RedStar (CStep R)` on `t.vars` lift through `t.subst`. -/
theorem redStar_cStep_subst {Sym : Type} {R : CTRS Sym} {σ₁ σ₂ : Nat → Term Sym} {t : Term Sym} :
    (∀ x ∈ t.vars, RedStar (CStep R) (σ₁ x) (σ₂ x)) → RedStar (CStep R) (t.subst σ₁) (t.subst σ₂) :=
  Term.ind (P := fun t => (∀ x ∈ t.vars, RedStar (CStep R) (σ₁ x) (σ₂ x)) →
      RedStar (CStep R) (t.subst σ₁) (t.subst σ₂))
    (fun x h => h x (List.mem_cons_self ..))
    (fun f args ih h => by
      rw [Term.subst_app, Term.subst_app]; apply redStar_cStep_app_args f (by simp)
      intro i h1 _; simp only [List.getElem_map]
      have hlt : i < args.length := by simp at h1; exact h1
      have hmem : args[i] ∈ args := List.getElem_mem hlt
      exact ih args[i] hmem fun x hx => h x (Term.mem_vars_app.mpr ⟨args[i], hmem, hx⟩)) t

/-! ## Section 3: Sequential Unraveling `U_seq(R)` (Definition 1) and Back-Translation `tb` (Def. 3) -/

/-- Extended signature `U_seq(F)` adjoining fresh `U`-symbols `U_{cIdx+1}^{α_{rIdx}}` to `Sym`. -/
inductive USym (Sym : Type) : Type where
  | orig : Sym → USym Sym
  | usym : Nat → Nat → USym Sym
  deriving DecidableEq, Repr

/-- Embeds an original term `Term Sym` into the extended signature `Term (USym Sym)`. -/
def embed {Sym : Type} (t : Term Sym) : Term (USym Sym) := t.mapSym USym.orig

/-- Predicate asserting that a mixed term is rooted by a `U`-symbol (`U`-term). -/
def Term.isUTerm {Sym : Type} : Term (USym Sym) → Prop | .app (.usym _ _) _ => True | _ => False

/-- Decidability of `Term.isUTerm`. -/
instance {Sym : Type} (t : Term (USym Sym)) : Decidable t.isUTerm := by
  cases t with
  | var _ => exact isFalse id
  | app f _ => cases f with | orig _ => exact isFalse id | usym _ _ => exact isTrue trivial

/-- Predicate asserting that a term in `Term (USym Sym)` contains no `U`-symbols. -/
def Term.isOrig {Sym : Type} (t : Term (USym Sym)) : Prop := ∀ p u, t.subterm? p = some u → ¬ u.isUTerm

/-- Every embedded term `embed t` is original. -/
theorem isOrig_embed {Sym : Type} (t : Term Sym) : (embed t).isOrig := by
  intro p u hpu; rw [embed, Term.subterm?_mapSym] at hpu
  cases h : t.subterm? p with
  | none => rw [h] at hpu; cases hpu
  | some s =>
    rw [h] at hpu; cases hpu
    cases s with | var _ => exact id | app _ _ => simp [Term.mapSym_app, Term.isUTerm]

/-- Every original term is the `embed` image of some term in `Term Sym`. -/
theorem exists_embed_of_isOrig {Sym : Type} {t : Term (USym Sym)} :
    t.isOrig → ∃ u : Term Sym, t = embed u :=
  Term.ind (P := fun t => t.isOrig → ∃ u, t = embed u) (fun x _ => ⟨.var x, rfl⟩)
    (fun f args ih horig => by
      cases f with
      | usym _ _ => exact False.elim (horig [] _ rfl trivial)
      | orig g =>
        have hlist : ∀ (xs : List (Term (USym Sym))),
            (∀ a ∈ xs, ∃ b, a = embed b) → ∃ bs : List (Term Sym), xs = bs.map embed := fun xs => by
          induction xs with
          | nil => intro _; exact ⟨[], rfl⟩
          | cons a _ ihas =>
            intro h; rcases h a (List.mem_cons_self ..) with ⟨b, rfl⟩
            rcases ihas (fun x hx => h x (List.mem_cons_of_mem _ hx)) with ⟨bs, rfl⟩; exact ⟨b :: bs, rfl⟩
        rcases hlist args (fun a ha => by
          rcases List.getElem_of_mem ha with ⟨i, hlt, rfl⟩
          exact ih args[i] ha fun p u hp =>
            horig (i :: p) u (by simp [Term.subterm?, List.getElem?_eq_getElem hlt, hp]))
          with ⟨bs, rfl⟩
        exact ⟨.app g bs, by simp [embed, Term.mapSym_app]⟩) t

/-- Four-family inductive definition of the unoptimized sequential unraveling `U_seq(R)` (Def. 1). -/
inductive InUseq {Sym : Type} (R : CTRS Sym) : Term (USym Sym) → Term (USym Sym) → Prop where
  | orig {rIdx : Nat} {α : CRule Sym} (hR : R[rIdx]? = some α) (hEmpty : α.conds = []) :
      InUseq R (embed α.lhs) (embed α.rhs)
  | intro {rIdx : Nat} {α : CRule Sym} {s₀ t₀ : Term Sym}
      (hR : R[rIdx]? = some α) (hC : α.conds[0]? = some (s₀, t₀)) :
      InUseq R (embed α.lhs) (.app (.usym rIdx 0) (embed s₀ :: (α.varList 0).map Term.var))
  | switch {rIdx i : Nat} {α : CRule Sym} {si ti sNext tNext : Term Sym}
      (hR : R[rIdx]? = some α) (hCi : α.conds[i]? = some (si, ti))
      (hCn : α.conds[i + 1]? = some (sNext, tNext)) :
      InUseq R (.app (.usym rIdx i) (embed ti :: (α.varList i).map Term.var))
        (.app (.usym rIdx (i + 1)) (embed sNext :: (α.varList (i + 1)).map Term.var))
  | elim {rIdx i : Nat} {α : CRule Sym} {si ti : Term Sym}
      (hR : R[rIdx]? = some α) (hCi : α.conds[i]? = some (si, ti)) (hLast : i + 1 = α.conds.length) :
      InUseq R (.app (.usym rIdx i) (embed ti :: (α.varList i).map Term.var)) (embed α.rhs)

/-- In a DCTRS, no rule in `U_seq(R)` has a variable left-hand side. -/
theorem inUseq_lhs_not_var {Sym : Type} {R : CTRS Sym} (hDCTRS : IsDCTRS R)
    {l r : Term (USym Sym)} (hRule : InUseq R l r) : l.isVar = false := by
  cases hRule with
  | @orig _ α hR _ =>
    have hα := (hDCTRS α (List.mem_of_getElem? hR)).1
    cases hl : α.lhs with | var _ => simp [hl, Term.isVar] at hα | app _ _ => simp [embed, Term.mapSym_app, Term.isVar]
  | @intro _ α _ _ hR _ =>
    have hα := (hDCTRS α (List.mem_of_getElem? hR)).1
    cases hl : α.lhs with | var _ => simp [hl, Term.isVar] at hα | app _ _ => simp [embed, Term.mapSym_app, Term.isVar]
  | switch _ _ _ => rfl | elim _ _ _ => rfl

/-- Variables of `xs.map Term.var` are exactly `xs`. -/
theorem Term.varsList_map_var {F : Type} : ∀ (xs : List Nat), Term.varsList (xs.map (Term.var (F := F))) = xs
  | [] => rfl | _ :: xs => by simp [Term.varsList, Term.vars, Term.varsList_map_var xs]

/-- In a DCTRS, every rule `l → r ∈ U_seq(R)` satisfies `Var(r) ⊆ Var(l)`. -/
theorem inUseq_vars_subset {Sym : Type} {R : CTRS Sym} (hDCTRS : IsDCTRS R)
    {l r : Term (USym Sym)} (hRule : InUseq R l r) : ∀ x ∈ r.vars, x ∈ l.vars := by
  cases hRule with
  | @orig _ α hR hEmpty =>
    intro x hx; rw [embed, Term.vars_mapSym] at hx ⊢
    have h1 := (hDCTRS α (List.mem_of_getElem? hR)).2.2 x hx; rw [hEmpty] at h1; exact mem_dedup.mp h1
  | @intro _ α s₀ t₀ hR hC =>
    intro x hx; rw [embed, Term.vars_mapSym]
    simp only [Term.vars, Term.varsList, embed, Term.vars_mapSym, Term.varsList_map_var, List.mem_append] at hx
    exact hx.elim (fun h => mem_dedup.mp ((hDCTRS α (List.mem_of_getElem? hR)).2.1 0 s₀ t₀ hC x h)) mem_dedup.mp
  | @switch _ i α _ _ sNext tNext hR hCi hCn =>
    intro x hx
    simp only [Term.vars, Term.varsList, embed, Term.vars_mapSym, Term.varsList_map_var,
      List.mem_append] at hx ⊢
    exact ((CRule.mem_varList_succ_iff α hCi).mp
      (hx.elim (fun h => (hDCTRS α (List.mem_of_getElem? hR)).2.1 (i + 1) sNext tNext hCn x h) id)).symm
  | @elim _ i α _ _ hR hCi hLast =>
    intro x hx; rw [embed, Term.vars_mapSym] at hx
    have hxEnd : x ∈ α.varList (i + 1) := by rw [hLast]; exact (hDCTRS α (List.mem_of_getElem? hR)).2.2 x hx
    simp only [Term.vars, Term.varsList, embed, Term.vars_mapSym, Term.varsList_map_var, List.mem_append]
    exact ((CRule.mem_varList_succ_iff α hCi).mp hxEnd).symm

/-- No right-hand side of any rule in `U_seq(R)` contains a `U`-term at any non-root position. -/
theorem inUseq_rhs_no_strict_uTerm {Sym : Type} {R : CTRS Sym} {l r : Term (USym Sym)}
    (hRule : InUseq R l r) {k : Nat} {q : Pos} {u : Term (USym Sym)} (hsub : r.subterm? (k :: q) = some u) :
    ¬ u.isUTerm := by
  have hvarArg : ∀ {s : USym Sym} {w : Term (USym Sym)} {xs : List Nat} {k' : Nat},
      (Term.app s (w :: xs.map Term.var)).subterm? ((k' + 1) :: q) = some u → ¬ u.isUTerm := by
    intro _ _ xs k' h; simp only [Term.subterm?, List.getElem?_cons_succ, List.getElem?_map] at h
    cases hget : xs[k']? with
    | none => rw [hget] at h; cases h
    | some _ => rw [hget] at h; cases q with | nil => cases h; exact id | cons _ _ => simp [Term.subterm?] at h
  cases hRule with
  | orig _ _ => exact isOrig_embed _ (k :: q) u hsub
  | elim _ _ _ => exact isOrig_embed _ (k :: q) u hsub
  | intro _ _ => cases k with | zero => exact isOrig_embed _ q u hsub | succ _ => exact hvarArg hsub
  | switch _ _ _ => cases k with | zero => exact isOrig_embed _ q u hsub | succ _ => exact hvarArg hsub

/-- Position-indexed one-step rewrite relation `u →_{p, U_seq(R)} v`. -/
def UStepAt {Sym : Type} (R : CTRS Sym) (p : Pos) (u v : Term (USym Sym)) : Prop :=
  ∃ l r σ, InUseq R l r ∧ u.subterm? p = some (l.subst σ) ∧ v = u.replace p (r.subst σ)

/-- Full one-step rewrite relation `→_{U_seq(R)}` on `Term (USym Sym)`. -/
def UStep {Sym : Type} (R : CTRS Sym) : ARS (Term (USym Sym)) := fun u v => ∃ p, UStepAt R p u v

/-- Context closure of `UStep R` under subterm replacement. -/
theorem uStep_replace_ctx {Sym : Type} {R : CTRS Sym} {u s t : Term (USym Sym)} {p : Pos}
    (hp : u.subterm? p = some s) (hstep : UStep R s t) : UStep R u (u.replace p t) := by
  rcases hstep with ⟨q, l, r, σ, hRule, hq, rfl⟩
  refine ⟨p ++ q, l, r, σ, hRule, by rw [Term.subterm?_append, hp]; exact hq, ?_⟩
  have := Term.replace_replace_below (t := u) (p := p) (r := q) s (r.subst σ) hp
  rw [Term.replace_self hp] at this; exact this.symm

/-- Context closure of `RedStar (UStep R)` under subterm replacement. -/
theorem redStar_uStep_replace_ctx {Sym : Type} {R : CTRS Sym} {u s t : Term (USym Sym)} {p : Pos}
    (hp : u.subterm? p = some s) (hred : RedStar (UStep R) s t) : RedStar (UStep R) u (u.replace p t) := by
  induction hred with
  | refl => rw [Term.replace_self hp]; exact RedStar.refl u
  | @tail y z _ hyz ih =>
    have hstep := uStep_replace_ctx (Term.subterm?_replace_same y hp) hyz
    rw [Term.replace_replace_same y z hp] at hstep; exact RedStar.tail ih hstep

/-! ### Back-Translation `tb` (Definition 3) -/

/-- Looks up variable `x` in parallel variable/value lists `xs, vs`, defaulting to `Term.var x`. -/
def lookupBinding {Sym : Type} : List Nat → List (Term Sym) → Nat → Term Sym
  | [], _, x => .var x | _, [], x => .var x
  | y :: ys, v :: vs, x => if x = y then v else lookupBinding ys vs x

/-- On a duplicate-free variable list `xs`, `lookupBinding xs (xs.map τ) x = τ x` for `x ∈ xs`. -/
theorem lookupBinding_map {Sym : Type} (τ : Nat → Term Sym) :
    ∀ {xs : List Nat}, NoDup xs → ∀ {x : Nat}, x ∈ xs → lookupBinding xs (xs.map τ) x = τ x
  | [], _, _, hm => absurd hm List.not_mem_nil
  | y :: ys, NoDup.cons _ hnd, x, hm => by
    simp only [List.map_cons, lookupBinding]; by_cases hxy : x = y
    · subst hxy; exact ite_of_true rfl
    · rw [ite_of_false hxy]; exact lookupBinding_map τ hnd ((List.mem_cons.mp hm).resolve_left hxy)

/-- Pointwise `RedStar (CStep R)` on value lists lifts through `lookupBinding`. -/
theorem redStar_cStep_lookupBinding {Sym : Type} {R : CTRS Sym} :
    ∀ (xs : List Nat) (vs ws : List (Term Sym)), vs.length = ws.length →
      (∀ i (h1 : i < vs.length) (h2 : i < ws.length), RedStar (CStep R) vs[i] ws[i]) →
      ∀ x, RedStar (CStep R) (lookupBinding xs vs x) (lookupBinding xs ws x)
  | [], _, _, _, _, _ => RedStar.refl _ | _ :: _, [], [], _, _, _ => RedStar.refl _
  | _ :: _, [], _ :: _, hlen, _, _ => by simp at hlen | _ :: _, _ :: _, [], hlen, _, _ => by simp at hlen
  | y :: ys, _ :: vs, _ :: ws, hlen, hpw, x => by
    simp only [lookupBinding]; by_cases hxy : x = y
    · rw [ite_of_true hxy, ite_of_true hxy]; exact hpw 0 (by simp) (by simp)
    · rw [ite_of_false hxy, ite_of_false hxy]
      exact redStar_cStep_lookupBinding ys vs ws (by simp at hlen; exact hlen)
        (fun i _ _ => hpw (i + 1) (by simp; omega) (by simp; omega)) x

mutual
  /-- Back-translation `tb : Term (USym Sym) → Term Sym` (Definition 3). -/
  def tb {Sym : Type} (R : CTRS Sym) : Term (USym Sym) → Term Sym
    | .var x => .var x
    | .app (.orig f) args => .app f (tbList R args)
    | .app (.usym _ _) [] => .var 0
    | .app (.usym rIdx cIdx) (_ :: vs) =>
      match R[rIdx]? with
      | some α => α.lhs.subst (lookupBinding (α.varList cIdx) (tbList R vs))
      | none => .var 0
  /-- Pointwise back-translation over a list of mixed terms. -/
  def tbList {Sym : Type} (R : CTRS Sym) : List (Term (USym Sym)) → List (Term Sym)
    | [] => [] | t :: ts => tb R t :: tbList R ts
end

/-- `tbList R` coincides with `List.map (tb R)`. -/
theorem tbList_eq_map {Sym : Type} (R : CTRS Sym) : ∀ (ts : List (Term (USym Sym))), tbList R ts = ts.map (tb R)
  | [] => rfl | _ :: ts => by simp [tbList, tbList_eq_map R ts]
/-- Back-translation on an original-symbol application maps across its arguments. -/
theorem tb_app_orig {Sym : Type} (R : CTRS Sym) (f : Sym) (args : List (Term (USym Sym))) :
    tb R (.app (.orig f) args) = .app f (args.map (tb R)) := by rw [tb.eq_2, tbList_eq_map]
/-- Back-translation on a `U`-term with arguments `w :: vs`. -/
theorem tb_app_usym {Sym : Type} {R : CTRS Sym} {rIdx cIdx : Nat} {α : CRule Sym}
    (hR : R[rIdx]? = some α) (w : Term (USym Sym)) (vs : List (Term (USym Sym))) :
    tb R (.app (.usym rIdx cIdx) (w :: vs)) = α.lhs.subst (lookupBinding (α.varList cIdx) (vs.map (tb R))) := by
  rw [tb.eq_4, hR, tbList_eq_map]
/-- Back-translation extended pointwise to substitutions (`x ↦ tb R (σ x)`). -/
def tbSubst {Sym : Type} (R : CTRS Sym) (σ : Nat → Term (USym Sym)) : Nat → Term Sym := fun x => tb R (σ x)
/-- Back-translation is a left inverse of `embed`: `tb R (embed u) = u`. -/
theorem tb_embed {Sym : Type} (R : CTRS Sym) : ∀ (u : Term Sym), tb R (embed u) = u :=
  Term.ind (P := fun u => tb R (embed u) = u) (fun _ => rfl) fun f _ ih => by
    rw [embed, Term.mapSym_app, tb_app_orig, List.map_map]; exact congrArg (Term.app f) (list_map_eq_self ih)
/-- `embed` is injective on original terms. -/
theorem embed_inj {Sym : Type} {t u : Term Sym} (h : embed t = embed u) : t = u := by
  rw [← tb_embed ([] : CTRS Sym) t, ← tb_embed ([] : CTRS Sym) u, h]

/-- Back-translation commutes with substitution into embedded original terms. -/
theorem tb_subst_embed {Sym : Type} (R : CTRS Sym) (σ : Nat → Term (USym Sym)) :
    ∀ (u : Term Sym), tb R ((embed u).subst σ) = u.subst (tbSubst R σ) :=
  Term.ind (P := fun u => tb R ((embed u).subst σ) = u.subst (tbSubst R σ)) (fun _ => rfl) fun f _ ih => by
    rw [embed, Term.mapSym_app, Term.subst_app, tb_app_orig, Term.subst_app, List.map_map, List.map_map]
    exact congrArg (Term.app f) (List.map_congr_left ih)

/-- On any `U`-term instantiated by `σ`, `tb` recovers `α.lhs.subst (tbSubst R σ)`. -/
theorem tb_usym_subst {Sym : Type} {R : CTRS Sym} {rIdx cIdx : Nat} {α : CRule Sym}
    (hR : R[rIdx]? = some α) (w : Term (USym Sym)) (σ : Nat → Term (USym Sym)) :
    tb R (.app (.usym rIdx cIdx) (w :: (α.varList cIdx).map σ)) = α.lhs.subst (tbSubst R σ) := by
  rw [tb_app_usym hR, List.map_map]
  exact Term.subst_eq_of_agree fun x hx =>
    lookupBinding_map (tbSubst R σ) (CRule.noDup_varList α cIdx) (CRule.lhs_vars_subset_varList α cIdx hx)

/-- Every introduction step preserves `tb` identically. -/
theorem tb_intro_eq {Sym : Type} {R : CTRS Sym} {rIdx : Nat} {α : CRule Sym} {s₀ t₀ : Term Sym}
    (hR : R[rIdx]? = some α) (_hC : α.conds[0]? = some (s₀, t₀)) (σ : Nat → Term (USym Sym)) :
    tb R ((embed α.lhs).subst σ) =
      tb R ((Term.app (.usym rIdx 0) (embed s₀ :: (α.varList 0).map Term.var)).subst σ) := by
  rw [tb_subst_embed, Term.subst_app]; simp only [List.map_cons, List.map_map]
  rw [show (α.varList 0).map (Term.subst σ ∘ Term.var) = (α.varList 0).map σ from
    List.map_congr_left fun _ _ => rfl, tb_usym_subst hR]

/-- Every switch step preserves `tb` identically. -/
theorem tb_switch_eq {Sym : Type} {R : CTRS Sym} {rIdx i : Nat} {α : CRule Sym} {ti sNext : Term Sym}
    (hR : R[rIdx]? = some α) (σ : Nat → Term (USym Sym)) :
    tb R ((Term.app (.usym rIdx i) (embed ti :: (α.varList i).map Term.var)).subst σ) =
      tb R ((Term.app (.usym rIdx (i + 1)) (embed sNext :: (α.varList (i + 1)).map Term.var)).subst σ) := by
  rw [Term.subst_app, Term.subst_app]; simp only [List.map_cons, List.map_map]
  rw [show (α.varList i).map (Term.subst σ ∘ Term.var) = (α.varList i).map σ from List.map_congr_left fun _ _ => rfl,
      show (α.varList (i + 1)).map (Term.subst σ ∘ Term.var) = (α.varList (i + 1)).map σ from
        List.map_congr_left fun _ _ => rfl, tb_usym_subst hR, tb_usym_subst hR]

/-! ## Section 4: Completeness (`Lemma 6`) and Back-Translation Monotony (`Lemma 9`) -/

/-- Helper rewriting a `U`-pattern under an embedded substitution `fun x => embed (σ x)`. -/
theorem subst_usym_pattern {Sym : Type} (rIdx i : Nat) (t : Term Sym) (xs : List Nat) (σ : Nat → Term Sym) :
    (Term.app (USym.usym rIdx i) (embed t :: xs.map Term.var)).subst (fun x => embed (σ x)) =
      Term.app (USym.usym rIdx i) (embed (t.subst σ) :: xs.map (fun x => embed (σ x))) := by
  rw [Term.subst_app]; simp only [List.map_cons, List.map_map]
  rw [show (embed t).subst (fun x => embed (σ x)) = embed (t.subst σ) from (Term.mapSym_subst USym.orig σ t).symm,
      show xs.map (Term.subst (fun x => embed (σ x)) ∘ Term.var) = xs.map (fun x => embed (σ x)) from
        List.map_congr_left fun _ _ => rfl]

/-- Helper for **Lemma 6**: walks the switch/elimination chain from condition index `i` to `r σ`. -/
theorem lemma6_chain {Sym : Type} {R : CTRS Sym} {rIdx : Nat} {α : CRule Sym} (hR : R[rIdx]? = some α)
    (σ : Nat → Term Sym) (hconds : ∀ c ∈ α.conds, RedStar (UStep R) (embed (c.1.subst σ)) (embed (c.2.subst σ))) :
    ∀ (i : Nat) {si ti : Term Sym}, α.conds[i]? = some (si, ti) →
      RedPlus (UStep R) (.app (.usym rIdx i) (embed (si.subst σ) :: (α.varList i).map (fun x => embed (σ x))))
        (embed (α.rhs.subst σ)) := by
  suffices ∀ (rem j : Nat) {sj tj : Term Sym}, rem = α.conds.length - j → α.conds[j]? = some (sj, tj) →
      RedPlus (UStep R) (.app (.usym rIdx j) (embed (sj.subst σ) :: (α.varList j).map (fun x => embed (σ x))))
        (embed (α.rhs.subst σ)) from fun i _ _ hCi => this (α.conds.length - i) i rfl hCi
  intro rem; induction rem with
  | zero => intro j _ _ hrem hCj; have := lt_of_getElem?_eq_some hCj; omega
  | succ rem' ih =>
    intro j sj tj hrem hCj
    let τ : Nat → Term (USym Sym) := fun x => embed (σ x)
    have harg : RedStar (UStep R) (.app (.usym rIdx j) (embed (sj.subst σ) :: (α.varList j).map τ))
        (.app (.usym rIdx j) (embed (tj.subst σ) :: (α.varList j).map τ)) :=
      redStar_uStep_replace_ctx (p := [0]) rfl (hconds _ (List.mem_of_getElem? hCj))
    cases hNext : α.conds[j + 1]? with
    | none =>
      have hlt := lt_of_getElem?_eq_some hCj
      have hge : α.conds.length ≤ j + 1 :=
        Nat.le_of_not_lt fun hlt' => by rw [List.getElem?_eq_getElem hlt'] at hNext; cases hNext
      exact RedPlus.of_redStar_trans_redPlus harg (RedPlus.single ⟨[], _, _, τ, InUseq.elim hR hCj (by omega),
        congrArg some (subst_usym_pattern rIdx j tj (α.varList j) σ).symm, Term.mapSym_subst USym.orig σ α.rhs⟩)
    | some nextPair =>
      rcases nextPair with ⟨sNext, _⟩
      have hsw : UStep R (.app (.usym rIdx j) (embed (tj.subst σ) :: (α.varList j).map τ))
          (.app (.usym rIdx (j + 1)) (embed (sNext.subst σ) :: (α.varList (j + 1)).map τ)) :=
        ⟨[], _, _, τ, InUseq.switch hR hCj hNext, congrArg some (subst_usym_pattern rIdx j tj (α.varList j) σ).symm,
         (subst_usym_pattern rIdx (j + 1) sNext (α.varList (j + 1)) σ).symm⟩
      exact RedPlus.of_redStar_trans_redPlus harg (RedPlus.head hsw (ih (j + 1) (by omega) hNext))

/-- **Lemma 6 (Completeness of `U_seq`, stratified form):**
Every depth-`d` conditional step `s →_{R,d} t` lifts to `embed s →⁺_{U_seq(R)} embed t`. -/
theorem lemma6_completeness_depth {Sym : Type} {R : CTRS Sym} :
    ∀ (d : Nat) {s t : Term Sym}, CStepDepth R d s t → RedPlus (UStep R) (embed s) (embed t)
  | 0, _, _, h => False.elim h
  | d + 1, s, _, ⟨α, hα, p, σ, hp, rfl, hconds⟩ => by
    rcases List.getElem_of_mem hα with ⟨rIdx, hlt, rfl⟩
    have hR : R[rIdx]? = some R[rIdx] := List.getElem?_eq_getElem hlt
    let τ : Nat → Term (USym Sym) := fun x => embed (σ x)
    have hroot : RedPlus (UStep R) (embed (R[rIdx].lhs.subst σ)) (embed (R[rIdx].rhs.subst σ)) := by
      cases hC : R[rIdx].conds with
      | nil =>
        exact RedPlus.single ⟨[], _, _, τ, InUseq.orig hR hC,
          by simp only [Term.subterm?, embed, Term.mapSym_subst]; rfl, Term.mapSym_subst USym.orig σ R[rIdx].rhs⟩
      | cons c₀ _ =>
        rcases c₀ with ⟨s₀, t₀⟩
        have hC0 : R[rIdx].conds[0]? = some (s₀, t₀) := by simp [hC]
        have hintro : UStep R (embed (R[rIdx].lhs.subst σ))
            (.app (.usym rIdx 0) (embed (s₀.subst σ) :: (R[rIdx].varList 0).map τ)) :=
          ⟨[], _, _, τ, InUseq.intro hR hC0, by simp only [Term.subterm?, embed, Term.mapSym_subst]; rfl,
           (subst_usym_pattern rIdx 0 s₀ (R[rIdx].varList 0) σ).symm⟩
        have hlift : ∀ {a b : Term Sym}, RedStar (CStepDepth R d) a b →
            RedStar (UStep R) (embed a) (embed b) := fun hr => by
          induction hr with
          | refl => exact RedStar.refl _
          | tail _ hstep ih => exact RedStar.trans ih (lemma6_completeness_depth d hstep).toRedStar
        exact RedPlus.head hintro (lemma6_chain hR σ (fun c hc => hlift (hconds c hc)) 0 hC0)
    have hctx : ∀ {a b : Term (USym Sym)}, (embed s).subterm? p = some a → RedPlus (UStep R) a b →
        RedPlus (UStep R) (embed s) ((embed s).replace p b) := fun hpa hplus => by
      induction hplus with
      | single hstep => exact RedPlus.single (uStep_replace_ctx hpa hstep)
      | @tail y z _ hstep ih =>
        have hs := uStep_replace_ctx (Term.subterm?_replace_same y hpa) hstep
        rw [Term.replace_replace_same y z hpa] at hs; exact RedPlus.tail ih hs
    rw [show embed (s.replace p (R[rIdx].rhs.subst σ)) =
      (embed s).replace p (embed (R[rIdx].rhs.subst σ)) from Term.replace_mapSym USym.orig s _ p]
    exact hctx (by rw [embed, Term.subterm?_mapSym, hp]; rfl) hroot

/-- **Lemma 6 (Completeness of `U_seq`, Gmeiner 2017 p. 37):**
Every conditional step `s →_R t` lifts to a non-empty reduction `embed s →⁺_{U_seq(R)} embed t`. -/
theorem lemma6_completeness {Sym : Type} {R : CTRS Sym} {s t : Term Sym}
    (h : CStep R s t) : RedPlus (UStep R) (embed s) (embed t) := let ⟨d, hd⟩ := h; lemma6_completeness_depth d hd

/-- Multi-step completeness corollary of **Lemma 6**. -/
theorem lemma6_completeness_star {Sym : Type} {R : CTRS Sym} {s t : Term Sym}
    (h : RedStar (CStep R) s t) : RedStar (UStep R) (embed s) (embed t) := by
  induction h with
  | refl => exact RedStar.refl _
  | tail _ hstep ih => exact RedStar.trans ih (lemma6_completeness hstep).toRedStar

/-- Conversion completeness corollary of **Lemma 6**. -/
theorem lemma6_completeness_conv {Sym : Type} {R : CTRS Sym} {s t : Term Sym}
    (h : Conv (CStep R) s t) : Conv (UStep R) (embed s) (embed t) := by
  induction h with
  | refl => exact Conv.refl _
  | tail _ hstep ih =>
    rcases hstep with hfwd | hbwd
    · exact Conv.trans ih (Conv.of_redStar (lemma6_completeness hfwd).toRedStar)
    · exact Conv.trans ih (Conv.of_redStar_symm (lemma6_completeness hbwd).toRedStar)

/-- General context monotony of `tb`: replacing a subterm `u|_p` by `w` with
`tb R (u|_p) →*_R tb R w` induces `tb R u →*_R tb R (u[w]_p)`. -/
theorem tb_replace_redStar {Sym : Type} {R : CTRS Sym} :
    ∀ {u s : Term (USym Sym)} {p : Pos} (w : Term (USym Sym)),
      u.subterm? p = some s → RedStar (CStep R) (tb R s) (tb R w) →
      RedStar (CStep R) (tb R u) (tb R (u.replace p w))
  | _, _, [], _, h, hred => by cases h; exact hred
  | .var _, _, _ :: _, _, h, _ => by simp [Term.subterm?] at h
  | .app (.orig f) args, _, i :: p, w, h, hred => by
    simp only [Term.subterm?] at h; cases hi : args[i]? with
    | none => rw [hi] at h; cases h
    | some a =>
      rw [hi] at h; have hsub := tb_replace_redStar w h hred
      simp only [Term.replace, hi, tb_app_orig]; apply redStar_cStep_app_args f (by simp)
      intro j h1 _; simp only [List.getElem_map]; by_cases hji : j = i
      · subst hji
        have heq : args[j]'(by simp at h1; exact h1) = a :=
          Option.some.inj ((List.getElem?_eq_getElem (by simp at h1; exact h1)).symm.trans hi)
        rw [List.getElem_set_self, heq]; exact hsub
      · rw [List.getElem_set_ne (Ne.symm hji)]; exact RedStar.refl _
  | .app (.usym rIdx cIdx) args, _, i :: p, w, h, hred => by
    simp only [Term.subterm?] at h; cases hi : args[i]? with
    | none => rw [hi] at h; cases h
    | some a =>
      rw [hi] at h; have hsub := tb_replace_redStar w h hred
      simp only [Term.replace, hi]; cases args with
      | nil => simp at hi
      | cons _ vs =>
        cases hR : R[rIdx]? with
        | none =>
          cases i with
          | zero => simp only [List.set_cons_zero]; rw [tb.eq_4, tb.eq_4, hR]; exact RedStar.refl _
          | succ _ => simp only [List.set_cons_succ]; rw [tb.eq_4, tb.eq_4, hR]; exact RedStar.refl _
        | some α =>
          cases i with
          | zero => simp only [List.set_cons_zero, tb_app_usym hR]; exact RedStar.refl _
          | succ k =>
            simp only [List.getElem?_cons_succ] at hi; simp only [List.set_cons_succ, tb_app_usym hR]
            apply redStar_cStep_subst; intro x _
            apply redStar_cStep_lookupBinding (α.varList cIdx) (vs.map (tb R))
              ((vs.set k (a.replace p w)).map (tb R)) (by simp)
            intro j h1 _; simp only [List.getElem_map]; by_cases hjk : j = k
            · subst hjk
              have heq : vs[j]'(by simp at h1; exact h1) = a :=
                Option.some.inj ((List.getElem?_eq_getElem (by simp at h1; exact h1)).symm.trans hi)
              rw [List.getElem_set_self, heq]; exact hsub
            · rw [List.getElem_set_ne (Ne.symm hjk)]; exact RedStar.refl _

/-- Exact one-step descendant relation `q' ∈ q \ A` for step `A` at `p` using `l → r` (p. 34). -/
def OneStepDesc {F : Type} (p : Pos) (l r : Term F) (q q' : Pos) : Prop :=
  ((Pos.Prefix q p ∨ Pos.Parallel p q) ∧ q' = q) ∨
  (∃ p₀ q₀ q'' x, l.subterm? p₀ = some (.var x) ∧ r.subterm? q₀ = some (.var x) ∧
    q = p ++ p₀ ++ q'' ∧ q' = p ++ q₀ ++ q'')

/-- **Lemma 9 (Monotony of `tb`, Gmeiner 2017 p. 38):**
If `u →_{p, l → r, U_seq(R)} v` and `tb(u|_p) →*_R tb(v|_p)`, then `tb(u|_q) →*_R tb(v|_{q'})`
for every position `q ∈ Pos(u)` and every one-step descendant `q' ∈ q \ A`. -/
theorem lemma9_tb_monotony {Sym : Type} {R : CTRS Sym}
    {p : Pos} {l r : Term (USym Sym)} {σ : Nat → Term (USym Sym)} {u v : Term (USym Sym)}
    (hu : u.subterm? p = some (l.subst σ)) (hv : v = u.replace p (r.subst σ))
    (hstep : RedStar (CStep R) (tb R (l.subst σ)) (tb R (r.subst σ)))
    (q q' : Pos) (hdesc : OneStepDesc p l r q q')
    {uq vq' : Term (USym Sym)} (huq : u.subterm? q = some uq) (hvq' : v.subterm? q' = some vq') :
    RedStar (CStep R) (tb R uq) (tb R vq') := by
  subst hv
  rcases hdesc with ⟨hpre | hpar, hqq'⟩ | ⟨p₀, q₀, q'', x, hp₀, hq₀, hqeq, hq'eq⟩
  · subst hqq'; rcases hpre with ⟨s, rfl⟩
    have hvsub := Term.subterm?_replace_above u (r.subst σ) q' s
    rw [hvq', huq] at hvsub; simp only [Option.map_some, Option.some.injEq] at hvsub; subst hvsub
    rw [Term.subterm?_append, huq] at hu; exact tb_replace_redStar (r.subst σ) hu hstep
  · subst hqq'; rw [Term.subterm?_replace_parallel u (r.subst σ) hpar, huq] at hvq'
    cases hvq'; exact RedStar.refl _
  · subst hqeq; subst hq'eq
    have hu1 : u.subterm? (p ++ p₀ ++ q'') = (σ x).subterm? q'' := by
      rw [List.append_assoc, Term.subterm?_append, hu]; simp only [Option.bind_some]
      rw [Term.subterm?_append, Term.subterm?_subst σ hp₀]; rfl
    have hv1 : (u.replace p (r.subst σ)).subterm? (p ++ q₀ ++ q'') = (σ x).subterm? q'' := by
      rw [List.append_assoc, Term.subterm?_append, Term.subterm?_replace_same (r.subst σ) hu]
      simp only [Option.bind_some]; rw [Term.subterm?_append, Term.subterm?_subst σ hq₀]; rfl
    rw [huq] at hu1; rw [hvq'] at hv1; rw [← hu1] at hv1; cases hv1; exact RedStar.refl _

/-- Root specialization of **Lemma 9**: `tb(u|_p) →*_R tb(v|_p)` implies `tb(u) →*_R tb(v)`. -/
theorem lemma9_tb_root {Sym : Type} {R : CTRS Sym}
    {p : Pos} {l r : Term (USym Sym)} {σ : Nat → Term (USym Sym)} {u v : Term (USym Sym)}
    (hu : u.subterm? p = some (l.subst σ)) (hv : v = u.replace p (r.subst σ))
    (hstep : RedStar (CStep R) (tb R (l.subst σ)) (tb R (r.subst σ))) :
    RedStar (CStep R) (tb R u) (tb R v) :=
  lemma9_tb_monotony hu hv hstep [] [] (Or.inl ⟨Or.inl ⟨p, rfl⟩, rfl⟩) rfl rfl

end PNP.Gmeiner17
