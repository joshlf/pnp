/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.GhilardiGK22EUFSyntaxAndDagCore

/-!
# Ghilardi-Gianola-Kapur (2022) Tableaux Algorithm for EUF Uniform Interpolants

This module formalizes Algorithm 1 (the DAG-primitive tableaux procedure), its repaired
quadratic per-branch termination measure, unary zero-split tractability, constructive model-extension
completeness proof, and lifting to arbitrary quantifier-free EUF formulas from:
- Silvio Ghilardi, Alessandro Gianola, and Deepak Kapur,
  *"Uniform Interpolants in EUF: Algorithms using DAG-representations"*,
  *Logical Methods in Computer Science* **18**(2:2), pp. 2:1-2:24 (2022),
  `doi:10.46298/lmcs-18(2:2)2022`, `arXiv:2002.09784v3`.

## Contents

1. **Finite-List Helpers, Unordered Pairs, DNF, and Cube Flattening (Section 1, Paper Sec. 2.2-2.3):**
   - `dedup`, `nodup_length_le_of_subset`, `nodup_length_lt_of_ssubset`, `allUnorderedPairs`
     (`length = n * (n - 1) / 2`), `countP` monotonicity, `findSplit?`, `findPairSplit?`,
     `toDNF`, and `flattenCube` (`evalQF_iff_toDNF`, `flattenCube_equiv`).
2. **DAG-Primitive Tableaux States, Compatibility, and Rules (Section 2, Paper Sec. 3.1):**
   - `TabVar`, `TabState`, `TabWF`, `evalTabState`, `compatible`, `diffSet`, Rules `(1.0a)`,
     `(1.0b)`, `(1.i)`, `(1.ii)`, `(2)`, `(3)`, `(4.0)`, `(4.1)` with priority of `(1)-(3)`
     over `(4)`, invariant preservation, and exact semantic equivalence.
3. **Repaired `O(n^2)` Termination and Unary Zero-Split Tractability (Section 3, Prop. 3.1, Rem. 3.3-3.4):**
   - `tabMeasure V_0 s = 1 + c_1(s) + c_2(V_0, s)` with `c_1 = |Psi| + #func_atoms(Psi)` and
     `c_2 = binom(N_0, 2) - |unordered_diseq(Phi)|`.
   - `prop3_1_tabStep_measure_lt`, `rem3_3_branch_step_bound` (`<= 1 + 2*|Psi_0| + binom(N_0, 2)`),
     and `rem3_4_unary_no_split` / `rem3_4_unary_linear_bound` (`<= 1 + 2*|Psi_0|` steps, 0 splits).
4. **Terminal States, Theorem 5.1, Computable Tableaux UI, and Lemma 5.1 (=>) (Section 4, Paper Sec. 5):**
   - `rem3_2_terminal_char`, constructive model extension via `FlatGRS` and `nfStruct_emb_of_diag`
     (`terminal_model_extension`), computable `runTableaux`, `tableauxFlatUI`, `tableauxUI`,
     `theorem5_1_any_tree`, `theorem5_1_tableauxUI`, and the compactness-free converse of
     Lemma 5.1 for EUF (`lemma5_1_cover_by_extensions_iff_euf`).
-/

set_option autoImplicit false

namespace PNP.GhilardiGK22TableauxAlgorithmCore

open PNP.Huet80AbstractRewritingCore
open PNP.GhilardiGK22EUFSyntaxAndDagCore

/-! ## Section 1: Finite-List Helpers, Unordered Pairs, DNF, and Cube Flattening -/

/-- Deduplicate a list preserving membership. -/
def dedup {alpha : Type} [DecidableEq alpha] : List alpha -> List alpha
  | [] => []
  | x :: xs =>
    let rest := dedup xs
    if decide (Membership.mem rest x) then rest else x :: rest

/-- Membership in `dedup l` coincides with membership in `l`. -/
theorem mem_dedup {alpha : Type} [DecidableEq alpha] (l : List alpha) :
    forall x, Membership.mem (dedup l) x <-> Membership.mem l x := by
  induction l with
  | nil => intro _; exact Iff.rfl
  | cons a rest ih =>
    intro x; unfold dedup
    by_cases h : Membership.mem (dedup rest) a
    . simp only [h, decide_true, ite_true, ih, List.mem_cons]
      exact Iff.intro Or.inr (fun hx => match hx with
        | Or.inl heq => by rw [heq]; exact (ih a).mp h
        | Or.inr hr => hr)
    . simp only [h, decide_false, Bool.false_eq_true, ite_false, List.mem_cons, ih]

/-- `dedup l` has no duplicate elements. -/
theorem nodup_dedup {alpha : Type} [DecidableEq alpha] (l : List alpha) : (dedup l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    unfold dedup
    by_cases h : Membership.mem (dedup rest) a
    . simp only [h, decide_true, ite_true]; exact ih
    . simp only [h, decide_false, Bool.false_eq_true, ite_false]
      exact List.nodup_cons.mpr (And.intro h ih)

/-- Length of `List.erase` when the target element is present. -/
theorem length_erase_of_mem {alpha : Type} [DecidableEq alpha] {l : List alpha} {a : alpha}
    (h : Membership.mem l a) : (l.erase a).length + 1 = l.length := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    unfold List.erase; cases hxa : (x == a) with
    | true => simp
    | false =>
      have hne : Not (x = a) := fun heq => by rw [heq] at hxa; simp at hxa
      have hlen := ih (match List.mem_cons.mp h with
        | Or.inl heq => False.elim (hne heq.symm) | Or.inr hr => hr)
      simp; omega

/-- Membership in `List.erase` for any element distinct from the erased one. -/
theorem mem_erase_of_ne {alpha : Type} [DecidableEq alpha] {l : List alpha} {a b : alpha}
    (hne : Not (b = a)) (h : Membership.mem l b) : Membership.mem (l.erase a) b := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    unfold List.erase; cases hxa : (x == a) with
    | true =>
      exact match List.mem_cons.mp h with
        | Or.inl hbx => False.elim (hne (hbx.trans (eq_of_beq hxa)))
        | Or.inr hxs => hxs
    | false =>
      exact List.mem_cons.mpr (match List.mem_cons.mp h with
        | Or.inl hbx => Or.inl hbx | Or.inr hxs => Or.inr (ih hxs))

/-- Any duplicate-free subset of a list has length at most the ambient list's length. -/
theorem nodup_length_le_of_subset {alpha : Type} [DecidableEq alpha] :
    (l1 l2 : List alpha) -> l1.Nodup ->
    (forall x, Membership.mem l1 x -> Membership.mem l2 x) -> l1.length <= l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: rest, l2, hnd, hsub => by
    have hc := List.nodup_cons.mp hnd
    have hrec := nodup_length_le_of_subset rest (l2.erase a) hc.2 (fun x hx =>
      mem_erase_of_ne (fun hxa => hc.1 (by rw [<- hxa]; exact hx))
        (hsub x (List.mem_cons_of_mem _ hx)))
    have her := length_erase_of_mem (hsub a (List.mem_cons_self ..))
    simp only [List.length_cons]; omega

/-- Any duplicate-free strict subset of a list has strictly smaller length. -/
theorem nodup_length_lt_of_ssubset {alpha : Type} [DecidableEq alpha]
    (l1 l2 : List alpha) (hnd1 : l1.Nodup)
    (hsub : forall x, Membership.mem l1 x -> Membership.mem l2 x)
    (hstrict : Exists fun y => Membership.mem l2 y /\ Not (Membership.mem l1 y)) :
    l1.length < l2.length := by
  cases hstrict with | intro y hy =>
    have hle := nodup_length_le_of_subset (y :: l1) l2 (List.nodup_cons.mpr (And.intro hy.2 hnd1))
      (fun x hx => match List.mem_cons.mp hx with
        | Or.inl heq => by rw [heq]; exact hy.1 | Or.inr hr => hsub x hr)
    simp only [List.length_cons] at hle; omega

/-- All unordered distinct pairs `(x, y)` drawn from a list `l`. -/
def allUnorderedPairs {alpha : Type} : List alpha -> List (Prod alpha alpha)
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ allUnorderedPairs xs

/-- Exact closed form `2 * (allUnorderedPairs l).length = l.length * (l.length - 1)`. -/
theorem allUnorderedPairs_length_double {alpha : Type} (l : List alpha) :
    2 * (allUnorderedPairs l).length = l.length * (l.length - 1) := by
  induction l with
  | nil => rfl
  | cons _ xs ih =>
    simp only [allUnorderedPairs, List.length_append, List.length_map, List.length_cons,
      Nat.add_sub_cancel]
    cases xs with
    | nil => simp [allUnorderedPairs]
    | cons _ ys =>
      simp only [List.length_cons, Nat.add_sub_cancel] at ih |-
      have hmul : (ys.length + 1 + 1) * (ys.length + 1) =
          2 * (ys.length + 1) + (ys.length + 1) * ys.length := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]; omega
      omega

/-- Exact binomial count `(allUnorderedPairs l).length = l.length * (l.length - 1) / 2`. -/
theorem allUnorderedPairs_length {alpha : Type} (l : List alpha) :
    (allUnorderedPairs l).length = l.length * (l.length - 1) / 2 := by
  have h := allUnorderedPairs_length_double l; omega

/-- Every pair of distinct elements of `l` appears in `allUnorderedPairs l` in some orientation. -/
theorem mem_allUnorderedPairs_of_ne {alpha : Type} :
    (l : List alpha) -> {a b : alpha} ->
    Membership.mem l a -> Membership.mem l b -> Not (a = b) ->
    Membership.mem (allUnorderedPairs l) (a, b) \/ Membership.mem (allUnorderedPairs l) (b, a)
  | [], _, _, ha, _, _ => by cases ha
  | x :: xs, a, b, ha, hb, hne => by
    unfold allUnorderedPairs
    cases List.mem_cons.mp ha with
    | inl hax => cases List.mem_cons.mp hb with
      | inl hbx => exact False.elim (hne (hax.trans hbx.symm))
      | inr hbxs => rw [hax]; exact Or.inl (List.mem_append_left _ (List.mem_map_of_mem hbxs))
    | inr haxs => cases List.mem_cons.mp hb with
      | inl hbx => rw [hbx]; exact Or.inr (List.mem_append_left _ (List.mem_map_of_mem haxs))
      | inr hbxs =>
        exact Or.imp (List.mem_append_right _) (List.mem_append_right _)
          (mem_allUnorderedPairs_of_ne xs haxs hbxs hne)

/-- Pointwise monotonicity of `List.countP`. -/
theorem countP_le_of_imp {alpha : Type} (l : List alpha) (p q : alpha -> Bool)
    (h : forall x, Membership.mem l x -> p x = true -> q x = true) :
    l.countP p <= l.countP q := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    simp only [List.countP_cons]
    have hr := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases hp : p a with
    | false => cases hq : q a <;> simp <;> omega
    | true => simp [h a (List.mem_cons_self ..) hp]; omega

/-- Strict monotonicity of `List.countP` when one element flips from `true` to `false`. -/
theorem countP_lt_of_imp_strict {alpha : Type} (l : List alpha) (p q : alpha -> Bool)
    (h : forall x, Membership.mem l x -> p x = true -> q x = true)
    (hwit : Exists fun x => Membership.mem l x /\ p x = false /\ q x = true) :
    l.countP p < l.countP q := by
  induction l with
  | nil => cases hwit with | intro _ hx => cases hx.1
  | cons a rest ih =>
    simp only [List.countP_cons]
    have hle := countP_le_of_imp rest p q (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases hwit with | intro x hx =>
      cases List.mem_cons.mp hx.1 with
      | inl hxa => rw [<- hxa]; simp [hx.2.1, hx.2.2]; omega
      | inr hxr =>
        have hlt := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
          (Exists.intro x (And.intro hxr hx.2))
        cases hp : p a with
        | false => cases hq : q a <;> simp <;> omega
        | true => simp [h a (List.mem_cons_self ..) hp]; omega

/-- Split a list at the first element satisfying `p`. -/
def findSplit? {alpha : Type} (p : alpha -> Bool) :
    List alpha -> Option (Prod (List alpha) (Prod alpha (List alpha)))
  | [] => none
  | x :: xs =>
    if p x then some ([], x, xs)
    else match findSplit? p xs with
      | none => none
      | some (pre, y, post) => some (x :: pre, y, post)

/-- Soundness and completeness of `findSplit?`. -/
theorem findSplit?_spec {alpha : Type} (p : alpha -> Bool) (l : List alpha) :
    (forall pre x post, findSplit? p l = some (pre, x, post) ->
      l = pre ++ x :: post /\ p x = true) /\
    (findSplit? p l = none -> forall x, Membership.mem l x -> p x = false) := by
  induction l with
  | nil => exact And.intro (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)
  | cons a rest ih =>
    unfold findSplit?; cases hp : p a with
    | true =>
      simp only [ite_true]
      exact And.intro (fun _ _ _ h => by cases h; exact And.intro rfl hp) (fun h => by cases h)
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      cases hr : findSplit? p rest with
      | none =>
        refine And.intro (fun _ _ _ h => by cases h) (fun _ x hx => match List.mem_cons.mp hx with
          | Or.inl heq => by rw [heq]; exact hp | Or.inr hrm => ih.2 hr x hrm)
      | some res =>
        cases res with | mk pre' r => cases r with | mk y post' =>
          refine And.intro (fun _ _ _ h => ?_) (fun h => by cases h)
          cases h; have h1 := ih.1 pre' y post' hr; exact And.intro (by simp [h1.1]) h1.2

/-- Split a list at the first ordered pair `(x, y)` (with `x` before `y`) satisfying `p x y`. -/
def findPairSplit? {alpha : Type} (p : alpha -> alpha -> Bool) :
    List alpha -> Option (Prod (List alpha) (Prod alpha (Prod (List alpha) (Prod alpha (List alpha)))))
  | [] => none
  | x :: xs =>
    match findSplit? (p x) xs with
    | some (mid, y, post) => some ([], x, mid, y, post)
    | none => match findPairSplit? p xs with
      | none => none
      | some (pre, a, mid, b, post) => some (x :: pre, a, mid, b, post)

/-- Soundness and completeness of `findPairSplit?`. -/
theorem findPairSplit?_spec {alpha : Type} (p : alpha -> alpha -> Bool) (l : List alpha) :
    (forall p1 x p2 y p3, findPairSplit? p l = some (p1, x, p2, y, p3) ->
      l = p1 ++ x :: p2 ++ y :: p3 /\ p x y = true) /\
    (findPairSplit? p l = none ->
      forall p1 x p2 y p3, l = p1 ++ x :: p2 ++ y :: p3 -> p x y = false) := by
  induction l with
  | nil =>
    exact And.intro (fun _ _ _ _ _ h => by cases h) (fun _ p1 _ _ _ _ h => by cases p1 <;> simp at h)
  | cons a rest ih =>
    unfold findPairSplit?; cases h1 : findSplit? (p a) rest with
    | some res =>
      cases res with | mk mid rs => cases rs with | mk y post =>
        refine And.intro (fun _ _ _ _ _ h => ?_) (fun h => by cases h)
        cases h; have hs := (findSplit?_spec (p a) rest).1 mid y post h1
        exact And.intro (by simp [hs.1]) hs.2
    | none =>
      have hno1 := (findSplit?_spec (p a) rest).2 h1
      cases h2 : findPairSplit? p rest with
      | none =>
        refine And.intro (fun _ _ _ _ _ h => by cases h) (fun _ p1 x p2 y p3 heq => ?_)
        cases p1 with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
          rw [<- heq.1]; exact hno1 y (by rw [heq.2]; simp)
        | cons _ p1' =>
          simp only [List.cons_append, List.cons.injEq] at heq
          exact ih.2 h2 p1' x p2 y p3 heq.2
      | some res =>
        cases res with | mk pre r1 => cases r1 with | mk x' r2 => cases r2 with
          | mk mid r3 => cases r3 with | mk y' post =>
            refine And.intro (fun _ _ _ _ _ h => ?_) (fun h => by cases h)
            cases h; have hs := ih.1 pre x' mid y' post h2
            exact And.intro (by simp [hs.1]) hs.2

/-- A general quantifier-free equality/disequality literal. -/
structure QFLit (sig : Sig) (V : Type) where
  -- Polarity flag (`true` = `lhs = rhs`, `false` = `lhs != rhs`).
  isPos : Bool
  -- Left-hand term.
  lhs : Term sig V
  -- Right-hand term.
  rhs : Term sig V

/-- Semantic evaluation of a `QFLit`. -/
def evalQFLit {sig : Sig} {V : Type} (M : Struct sig) (env : V -> M.Carrier)
    (l : QFLit sig V) : Prop :=
  if l.isPos then evalTerm M env l.lhs = evalTerm M env l.rhs
  else Not (evalTerm M env l.lhs = evalTerm M env l.rhs)

/-- Disjunctive Normal Form conversion of a `QFForm` with polarity flag. -/
def toDNFAux {sig : Sig} {V : Type} : Bool -> QFForm sig V -> List (List (QFLit sig V))
  | true, .top => [[]]
  | false, .top => []
  | true, .bot => []
  | false, .bot => [[]]
  | b, .eq t u => [[QFLit.mk b t u]]
  | b, .neg phi => toDNFAux (!b) phi
  | true, .and phi psi =>
    (toDNFAux true phi).flatMap (fun c1 => (toDNFAux true psi).map (fun c2 => c1 ++ c2))
  | false, .and phi psi => toDNFAux false phi ++ toDNFAux false psi
  | true, .or phi psi => toDNFAux true phi ++ toDNFAux true psi
  | false, .or phi psi =>
    (toDNFAux false phi).flatMap (fun c1 => (toDNFAux false psi).map (fun c2 => c1 ++ c2))
  | true, .imp phi psi => toDNFAux false phi ++ toDNFAux true psi
  | false, .imp phi psi =>
    (toDNFAux true phi).flatMap (fun c1 => (toDNFAux false psi).map (fun c2 => c1 ++ c2))

/-- Disjunctive Normal Form of a quantifier-free formula `phi`. -/
def toDNF {sig : Sig} {V : Type} (phi : QFForm sig V) : List (List (QFLit sig V)) :=
  toDNFAux true phi

/-- Helper: cube-product semantics for `toDNFAux` conjunctions. -/
theorem eval_dnf_prod {sig : Sig} {V : Type} (M : Struct sig) (env : V -> M.Carrier)
    (l1 l2 : List (List (QFLit sig V))) :
    ((Exists fun c1 => Membership.mem l1 c1 /\ forall l, Membership.mem c1 l -> evalQFLit M env l) /\
     (Exists fun c2 => Membership.mem l2 c2 /\ forall l, Membership.mem c2 l -> evalQFLit M env l)) <->
    (Exists fun c => Membership.mem (l1.flatMap (fun c1 => l2.map (fun c2 => c1 ++ c2))) c /\
      forall l, Membership.mem c l -> evalQFLit M env l) := by
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  . intro h; cases h.1 with | intro c1 hc1 => cases h.2 with | intro c2 hc2 =>
      exact Exists.intro (c1 ++ c2) (And.intro
        (Exists.intro c1 (And.intro hc1.1 (Exists.intro c2 (And.intro hc2.1 rfl))))
        (fun l hl => match List.mem_append.mp hl with
          | Or.inl h1 => hc1.2 l h1 | Or.inr h2 => hc2.2 l h2))
  . intro h; cases h with | intro c hc => cases hc.1 with | intro c1 hc1 =>
      cases hc1.2 with | intro c2 hc2 =>
        rw [<- hc2.2] at hc
        exact And.intro
          (Exists.intro c1 (And.intro hc1.1 (fun l hl => hc.2 l (List.mem_append_left _ hl))))
          (Exists.intro c2 (And.intro hc2.1 (fun l hl => hc.2 l (List.mem_append_right _ hl))))

/-- Helper: cube-union semantics for `toDNFAux` disjunctions. -/
theorem eval_dnf_union {sig : Sig} {V : Type} (M : Struct sig) (env : V -> M.Carrier)
    (l1 l2 : List (List (QFLit sig V))) :
    ((Exists fun c => Membership.mem l1 c /\ forall l, Membership.mem c l -> evalQFLit M env l) \/
     (Exists fun c => Membership.mem l2 c /\ forall l, Membership.mem c l -> evalQFLit M env l)) <->
    (Exists fun c => Membership.mem (l1 ++ l2) c /\
      forall l, Membership.mem c l -> evalQFLit M env l) := by
  simp only [List.mem_append]
  constructor
  . intro h; cases h with
    | inl h1 => cases h1 with | intro c hc => exact Exists.intro c (And.intro (Or.inl hc.1) hc.2)
    | inr h2 => cases h2 with | intro c hc => exact Exists.intro c (And.intro (Or.inr hc.1) hc.2)
  . intro h; cases h with | intro c hc => cases hc.1 with
    | inl h1 => exact Or.inl (Exists.intro c (And.intro h1 hc.2))
    | inr h2 => exact Or.inr (Exists.intro c (And.intro h2 hc.2))

/-- Correctness of `toDNFAux`. -/
theorem evalQF_iff_toDNFAux {sig : Sig} {V : Type} (M : Struct sig) (env : V -> M.Carrier)
    (phi : QFForm sig V) :
    forall b : Bool,
      (if b then evalQF M env phi else Not (evalQF M env phi)) <->
      (Exists fun cube => Membership.mem (toDNFAux b phi) cube /\
        forall l, Membership.mem cube l -> evalQFLit M env l) := by
  induction phi with
  | top => intro b; cases b <;> simp [toDNFAux, evalQF]
  | bot => intro b; cases b <;> simp [toDNFAux, evalQF]
  | eq t u => intro b; cases b <;> simp [toDNFAux, evalQF, evalQFLit]
  | neg p ih =>
    intro b; cases b with
    | true => simpa [toDNFAux, evalQF] using ih false
    | false =>
      simp only [toDNFAux, Bool.not_false, evalQF, Bool.false_eq_true, ite_false]
      rw [Classical.not_not]; simpa using ih true
  | and p q ih1 ih2 =>
    intro b; cases b with
    | true =>
      have h1 := ih1 true; have h2 := ih2 true; simp only [ite_true] at h1 h2
      exact (and_congr h1 h2).trans (eval_dnf_prod M env (toDNFAux true p) (toDNFAux true q))
    | false =>
      have h1 := ih1 false; have h2 := ih2 false; simp only [Bool.false_eq_true, ite_false] at h1 h2
      have hna : Not (evalQF M env p /\ evalQF M env q) <->
          (Not (evalQF M env p) \/ Not (evalQF M env q)) := Classical.not_and_iff_not_or_not
      exact (hna.trans (or_congr h1 h2)).trans
        (eval_dnf_union M env (toDNFAux false p) (toDNFAux false q))
  | or p q ih1 ih2 =>
    intro b; cases b with
    | true =>
      have h1 := ih1 true; have h2 := ih2 true; simp only [ite_true] at h1 h2
      exact (or_congr h1 h2).trans (eval_dnf_union M env (toDNFAux true p) (toDNFAux true q))
    | false =>
      have h1 := ih1 false; have h2 := ih2 false; simp only [Bool.false_eq_true, ite_false] at h1 h2
      exact (not_or.trans (and_congr h1 h2)).trans
        (eval_dnf_prod M env (toDNFAux false p) (toDNFAux false q))
  | imp p q ih1 ih2 =>
    intro b; cases b with
    | true =>
      have h1 := ih1 false; have h2 := ih2 true
      simp only [Bool.false_eq_true, ite_false, ite_true] at h1 h2
      have himp : (evalQF M env p -> evalQF M env q) <->
          (Not (evalQF M env p) \/ evalQF M env q) :=
        Iff.intro (fun hpq => match Classical.em (evalQF M env p) with
          | Or.inl hp => Or.inr (hpq hp) | Or.inr hnp => Or.inl hnp)
          (fun hor hp => match hor with | Or.inl hnp => False.elim (hnp hp) | Or.inr hq => hq)
      exact (himp.trans (or_congr h1 h2)).trans
        (eval_dnf_union M env (toDNFAux false p) (toDNFAux true q))
    | false =>
      have h1 := ih1 true; have h2 := ih2 false
      simp only [ite_true, Bool.false_eq_true, ite_false] at h1 h2
      have hni : Not (evalQF M env p -> evalQF M env q) <->
          (evalQF M env p /\ Not (evalQF M env q)) :=
        Iff.intro (fun h => And.intro
          (Classical.byContradiction (fun hnp => h (fun hp => False.elim (hnp hp))))
          (fun hq => h (fun _ => hq)))
          (fun h hpq => h.2 (hpq h.1))
      exact (hni.trans (and_congr h1 h2)).trans
        (eval_dnf_prod M env (toDNFAux true p) (toDNFAux false q))

/-- Correctness of `toDNF`. -/
theorem evalQF_iff_toDNF {sig : Sig} {V : Type} (M : Struct sig) (env : V -> M.Carrier)
    (phi : QFForm sig V) :
    evalQF M env phi <->
    (Exists fun cube => Membership.mem (toDNF phi) cube /\
      forall l, Membership.mem cube l -> evalQFLit M env l) :=
  evalQF_iff_toDNFAux M env phi true

/-- Upper bound strictly above all `Sum.inl` (`e`-variable) indices in a variable list. -/
def freshEAbove {Z : Type} (vs : List (Sum Nat Z)) : Nat :=
  vs.foldl (fun acc v => match v with | .inl k => Nat.max acc (k + 1) | .inr _ => acc) 0

/-- Every `Sum.inl k` in `vs` is strictly smaller than `freshEAbove vs`. -/
theorem lt_freshEAbove {Z : Type} (vs : List (Sum Nat Z)) :
    forall k, Membership.mem vs (Sum.inl k) -> k < freshEAbove vs := by
  have hfold : forall (l : List (Sum Nat Z)) (acc : Nat),
      acc <= l.foldl (fun a v => match v with | .inl k => Nat.max a (k + 1) | .inr _ => a) acc /\
      (forall k, Membership.mem l (Sum.inl k) ->
        k < l.foldl (fun a v => match v with | .inl k => Nat.max a (k + 1) | .inr _ => a) acc) := by
    intro l; induction l with
    | nil => intro acc; exact And.intro (Nat.le_refl acc) (fun _ h => by cases h)
    | cons x rest ih =>
      intro acc; cases x with
      | inr _ => simpa [List.foldl] using ih acc
      | inl m =>
        have hs := ih (Nat.max acc (m + 1))
        refine And.intro (Nat.le_trans (Nat.le_max_left _ _) hs.1) (fun k hk =>
          match List.mem_cons.mp hk with
          | Or.inl hkm => by
            cases hkm; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self m)
              (Nat.le_trans (Nat.le_max_right acc (m + 1)) hs.1)
          | Or.inr hkr => hs.2 k hkr)
  exact (hfold vs 0).2

/-- Sequentially flatten a `Fin n`-indexed tuple of terms using fresh `e`-indices. -/
def flattenFinArgs {sig : Sig} {Z : Type} :
    {n : Nat} ->
    (Fin n -> Nat -> Prod (Sum Nat Z) (Prod (List (FlatLit sig (Sum Nat Z))) Nat)) ->
    Nat -> Prod (Fin n -> Sum Nat Z) (Prod (List (FlatLit sig (Sum Nat Z))) Nat)
  | 0, _, nextE => (Fin.elim0, [], nextE)
  | n + 1, f, nextE =>
    let r0 := f (Fin.mk 0 (Nat.zero_lt_succ n)) nextE
    let rRest := flattenFinArgs (fun i => f i.succ) r0.2.2
    (fun i => Fin.cases r0.1 rRest.1 i, r0.2.1 ++ rRest.2.1, rRest.2.2)

/-- Flatten a general term `t : Term sig (Sum Nat Z)` by naming every `.app` subterm with a fresh
existential variable `Sum.inl k` (`k >= nextE`). -/
def flattenTerm {sig : Sig} {Z : Type} :
    Term sig (Sum Nat Z) -> Nat -> Prod (Sum Nat Z) (Prod (List (FlatLit sig (Sum Nat Z))) Nat)
  | .var v, nextE => (v, [], nextE)
  | .app f args, nextE =>
    let res := flattenFinArgs (fun i => flattenTerm (args i)) nextE
    (.inl res.2.2, res.2.1 ++ [.appEq (FlatApp.mk f res.1) (.inl res.2.2)], res.2.2 + 1)

/-- Lifting `evalFlatLit` when two `e`-assignments agree below `B`. -/
theorem liftFlatLit_agree_lt {sig : Sig} {Z : Type} (M : Struct sig) (rhoZ : Z -> M.Carrier)
    (e1 e2 : Nat -> M.Carrier) (l : FlatLit sig (Sum Nat Z)) (B : Nat)
    (hag : forall k, k < B -> e2 k = e1 k)
    (hlb : forall k, Membership.mem l.varList (Sum.inl k) -> k < B)
    (h1 : evalFlatLit M (Sum.elim e1 rhoZ) l) :
    evalFlatLit M (Sum.elim e2 rhoZ) l :=
  (evalFlatLit_congr_on_vars M (Sum.elim e2 rhoZ) (Sum.elim e1 rhoZ) l (fun v hv => by
    cases v with | inr _ => rfl | inl k => exact hag k (hlb k hv))).mpr h1

/-- Specification predicate for `flattenTerm t nextE`. -/
def FlattenTermSpec {sig : Sig} {Z : Type} (t : Term sig (Sum Nat Z)) (nextE : Nat) : Prop :=
  let r := flattenTerm t nextE
  nextE <= r.2.2 /\
  ((forall k, Membership.mem t.varList (Sum.inl k) -> k < nextE) ->
    (match r.1 with | .inl k => k < r.2.2 | .inr _ => True) /\
    (forall l, Membership.mem r.2.1 l ->
      forall k, Membership.mem l.varList (Sum.inl k) -> k < r.2.2) /\
    (forall (M : Struct sig) (rhoE : Nat -> M.Carrier) (rhoZ : Z -> M.Carrier),
      (evalFlatList M (Sum.elim rhoE rhoZ) r.2.1 ->
        Sum.elim rhoE rhoZ r.1 = evalTerm M (Sum.elim rhoE rhoZ) t) /\
      (Exists fun rhoE' : Nat -> M.Carrier =>
        (forall k, k < nextE -> rhoE' k = rhoE k) /\
        evalFlatList M (Sum.elim rhoE' rhoZ) r.2.1 /\
        Sum.elim rhoE' rhoZ r.1 = evalTerm M (Sum.elim rhoE rhoZ) t)))

/-- Specification helper for `flattenFinArgs`. -/
theorem flattenFinArgs_spec {sig : Sig} {Z : Type} :
    {n : Nat} -> (as : Fin n -> Term sig (Sum Nat Z)) ->
    (forall i ne, FlattenTermSpec (as i) ne) ->
    forall ne : Nat,
      let r := flattenFinArgs (fun i => flattenTerm (as i)) ne
      ne <= r.2.2 /\
      ((forall i k, Membership.mem (as i).varList (Sum.inl k) -> k < ne) ->
        (forall i, match r.1 i with | .inl k => k < r.2.2 | .inr _ => True) /\
        (forall l, Membership.mem r.2.1 l ->
          forall k, Membership.mem l.varList (Sum.inl k) -> k < r.2.2) /\
        (forall (M : Struct sig) (rhoE : Nat -> M.Carrier) (rhoZ : Z -> M.Carrier),
          (evalFlatList M (Sum.elim rhoE rhoZ) r.2.1 ->
            forall i, Sum.elim rhoE rhoZ (r.1 i) = evalTerm M (Sum.elim rhoE rhoZ) (as i)) /\
          (Exists fun rhoE' : Nat -> M.Carrier =>
            (forall k, k < ne -> rhoE' k = rhoE k) /\
            evalFlatList M (Sum.elim rhoE' rhoZ) r.2.1 /\
            forall i, Sum.elim rhoE' rhoZ (r.1 i) = evalTerm M (Sum.elim rhoE rhoZ) (as i))))
  | 0, _, _, ne =>
    And.intro (Nat.le_refl _) (fun _ =>
      And.intro (fun i => Fin.elim0 i) (And.intro (fun _ h => by cases h)
        (fun _ rhoE _ => And.intro (fun _ i => Fin.elim0 i)
          (Exists.intro rhoE (And.intro (fun _ _ => rfl)
            (And.intro (fun _ h => by cases h) (fun i => Fin.elim0 i)))))))
  | m + 1, as, hs, ne => by
    let r0 := flattenTerm (as (Fin.mk 0 (Nat.zero_lt_succ m))) ne
    have h0_le : ne <= r0.2.2 := (hs (Fin.mk 0 (Nat.zero_lt_succ m)) ne).1
    have hrest := flattenFinArgs_spec (fun i => as i.succ) (fun i => hs i.succ) r0.2.2
    refine And.intro (Nat.le_trans h0_le hrest.1) (fun hb => ?_)
    have h0 := (hs (Fin.mk 0 (Nat.zero_lt_succ m)) ne).2 (hb (Fin.mk 0 (Nat.zero_lt_succ m)))
    have hrest' := hrest.2 (fun i k hk => Nat.lt_of_lt_of_le (hb i.succ k hk) h0_le)
    refine And.intro (fun i => ?_) (And.intro (fun l hl k hk => ?_) (fun M rhoE rhoZ => And.intro ?_ ?_))
    . cases i using Fin.cases with
      | zero =>
        dsimp only [flattenFinArgs]; cases hv : r0.1 with
        | inr _ => trivial
        | inl k => have hk := h0.1; rw [hv] at hk; exact Nat.lt_of_lt_of_le hk hrest.1
      | succ j => exact hrest'.1 j
    . exact match List.mem_append.mp hl with
        | Or.inl hl0 => Nat.lt_of_lt_of_le (h0.2.1 l hl0 k hk) hrest.1
        | Or.inr hlr => hrest'.2.1 l hlr k hk
    . intro hsat i; cases i using Fin.cases with
      | zero => exact (h0.2.2 M rhoE rhoZ).1 (fun l hl => hsat l (List.mem_append_left _ hl))
      | succ j => exact (hrest'.2.2 M rhoE rhoZ).1 (fun l hl => hsat l (List.mem_append_right _ hl)) j
    . cases (h0.2.2 M rhoE rhoZ).2 with | intro rhoE1 h1 =>
        cases (hrest'.2.2 M rhoE1 rhoZ).2 with | intro rhoE2 h2 =>
          refine Exists.intro rhoE2 (And.intro
            (fun k hk => (h2.1 k (Nat.lt_of_lt_of_le hk h0_le)).trans (h1.1 k hk))
            (And.intro (fun l hl => match List.mem_append.mp hl with
              | Or.inl hl0 => liftFlatLit_agree_lt M rhoZ rhoE1 rhoE2 l r0.2.2 h2.1
                  (h0.2.1 l hl0) (h1.2.1 l hl0)
              | Or.inr hlr => h2.2.1 l hlr) (fun i => ?_)))
          cases i using Fin.cases with
          | zero =>
            have hv0 : Sum.elim rhoE2 rhoZ r0.1 = Sum.elim rhoE1 rhoZ r0.1 := by
              cases hv : r0.1 with
              | inr _ => rfl | inl k => have hk := h0.1; rw [hv] at hk; exact h2.1 k hk
            exact hv0.trans h1.2.2
          | succ j =>
            exact (h2.2.2 j).trans (evalTerm_congr_on_vars M _ _ (as j.succ) (fun v hv => by
              cases v with | inr _ => rfl | inl k => exact h1.1 k (hb j.succ k hv)))

/-- Monotonicity, freshness, and semantic preservation of `flattenTerm`. -/
theorem flattenTerm_spec {sig : Sig} {Z : Type} :
    (t : Term sig (Sum Nat Z)) -> forall nextE : Nat, FlattenTermSpec t nextE
  | .var v, nextE => by
    unfold FlattenTermSpec flattenTerm
    refine And.intro (Nat.le_refl _)
      (fun hb => And.intro (by cases v with | inr _ => trivial | inl k => exact hb k (by simp [Term.varList]))
        (And.intro (fun _ h => by cases h) (fun _ rhoE _ => And.intro (fun _ => rfl)
          (Exists.intro rhoE (And.intro (fun _ _ => rfl) (And.intro (fun _ h => by cases h) rfl))))))
  | .app f args, nextE => by
    have hf := flattenFinArgs_spec args (fun i => flattenTerm_spec (args i)) nextE
    unfold FlattenTermSpec flattenTerm
    let res := flattenFinArgs (fun i => flattenTerm (args i)) nextE
    refine And.intro (Nat.le_trans hf.1 (Nat.le_succ _)) (fun hb => ?_)
    have hf' := hf.2 (fun i k hk => hb k ((mem_varList_app f args (.inl k)).mpr (Exists.intro i hk)))
    refine And.intro (Nat.lt_succ_self res.2.2) (And.intro (fun l hl k hk => ?_) (fun M rhoE rhoZ => And.intro ?_ ?_))
    . cases List.mem_append.mp hl with
      | inl hres => exact Nat.lt_of_lt_of_le (hf'.2.1 l hres k hk) (Nat.le_succ _)
      | inr happ =>
        simp only [List.mem_singleton] at happ; rw [happ] at hk
        simp only [FlatLit.varList, List.mem_cons, mem_finToList] at hk
        cases hk with
        | inl heq => cases heq; exact Nat.lt_succ_self _
        | inr hi => cases hi with | intro i hvi =>
            have hi' := hf'.1 i; rw [hvi] at hi'; exact Nat.lt_of_lt_of_le hi' (Nat.le_succ _)
    . intro hsat
      have hargs := (hf'.2.2 M rhoE rhoZ).1 (fun l hl => hsat l (List.mem_append_left _ hl))
      have htop : evalFlatApp M (Sum.elim rhoE rhoZ) (FlatApp.mk f res.1) = rhoE res.2.2 :=
        hsat (.appEq (FlatApp.mk f res.1) (.inl res.2.2)) (List.mem_append_right _ (List.mem_cons_self ..))
      simp only [Sum.elim_inl, evalTerm]; rw [<- htop]; unfold evalFlatApp; congr; funext i; exact hargs i
    . cases (hf'.2.2 M rhoE rhoZ).2 with | intro rhoE1 h1 =>
        let topVal := M.interp f (fun i => evalTerm M (Sum.elim rhoE rhoZ) (args i))
        let rhoE2 : Nat -> M.Carrier := fun k => if k = res.2.2 then topVal else rhoE1 k
        refine Exists.intro rhoE2 (And.intro (fun k hk => by
          have hne : Not (k = res.2.2) := Nat.ne_of_lt (Nat.lt_of_lt_of_le hk hf.1)
          simp only [rhoE2, hne, ite_false]; exact h1.1 k hk)
          (And.intro (fun l hl => ?_) (by change rhoE2 res.2.2 = topVal; simp only [rhoE2, ite_true])))
        cases List.mem_append.mp hl with
        | inl hres =>
          exact liftFlatLit_agree_lt M rhoZ rhoE1 rhoE2 l res.2.2
            (fun k hk => by simp [rhoE2, Nat.ne_of_lt hk]) (hf'.2.1 l hres) (h1.2.1 l hres)
        | inr happ =>
          simp only [List.mem_singleton] at happ; rw [happ]
          change M.interp f (fun i => Sum.elim rhoE2 rhoZ (res.1 i)) =
            (if res.2.2 = res.2.2 then topVal else rhoE1 res.2.2)
          simp only [ite_true, topVal]
          apply congrArg (M.interp f); funext i
          have hi_eq : Sum.elim rhoE2 rhoZ (res.1 i) = Sum.elim rhoE1 rhoZ (res.1 i) := by
            cases hv : res.1 i with
            | inr _ => rfl
            | inl k =>
              have hk : k < res.2.2 := by have h := hf'.1 i; rw [hv] at h; exact h
              simp only [Sum.elim_inl, rhoE2, Nat.ne_of_lt hk, ite_false]
          exact hi_eq.trans (h1.2.2 i)

/-- Flatten a cube of `QFLit`s into an existentially equivalent list of flat literals. -/
def flattenCubeAux {sig : Sig} {Z : Type} :
    List (QFLit sig (Sum Nat Z)) -> Nat -> Prod (List (FlatLit sig (Sum Nat Z))) Nat
  | [], nextE => ([], nextE)
  | lit :: rest, nextE =>
    let rt := flattenTerm lit.lhs nextE
    let ru := flattenTerm lit.rhs rt.2.2
    let rr := flattenCubeAux rest ru.2.2
    let mid : FlatLit sig (Sum Nat Z) :=
      if lit.isPos then FlatLit.varEq rt.1 ru.1 else FlatLit.varNeq rt.1 ru.1
    (rt.2.1 ++ ru.2.1 ++ [mid] ++ rr.1, rr.2)

/-- List of all variables occurring in a cube of `QFLit`s. -/
def cubeVarList {sig : Sig} {V : Type} (cube : List (QFLit sig V)) : List V :=
  cube.flatMap (fun l => l.lhs.varList ++ l.rhs.varList)

/-- Flatten a cube using `freshEAbove (cubeVarList cube)` as the initial fresh counter. -/
def flattenCube {sig : Sig} {Z : Type} (cube : List (QFLit sig (Sum Nat Z))) :
    List (FlatLit sig (Sum Nat Z)) :=
  (flattenCubeAux cube (freshEAbove (cubeVarList cube))).1

/-- Semantic specification for `flattenCubeAux`. -/
theorem flattenCubeAux_spec {sig : Sig} {Z : Type} (cube : List (QFLit sig (Sum Nat Z))) :
    forall nextE : Nat,
      (forall k, Membership.mem (cubeVarList cube) (Sum.inl k) -> k < nextE) ->
      nextE <= (flattenCubeAux cube nextE).2 /\
      (forall l, Membership.mem (flattenCubeAux cube nextE).1 l ->
        forall k, Membership.mem l.varList (Sum.inl k) -> k < (flattenCubeAux cube nextE).2) /\
      (forall (M : Struct sig) (rhoZ : Z -> M.Carrier),
        (forall rhoE : Nat -> M.Carrier,
          evalFlatList M (Sum.elim rhoE rhoZ) (flattenCubeAux cube nextE).1 ->
          forall l, Membership.mem cube l -> evalQFLit M (Sum.elim rhoE rhoZ) l) /\
        (forall rhoE : Nat -> M.Carrier,
          (forall l, Membership.mem cube l -> evalQFLit M (Sum.elim rhoE rhoZ) l) ->
          Exists fun rhoE' : Nat -> M.Carrier =>
            (forall k, k < nextE -> rhoE' k = rhoE k) /\
            evalFlatList M (Sum.elim rhoE' rhoZ) (flattenCubeAux cube nextE).1)) := by
  induction cube with
  | nil =>
    intro _ _
    exact And.intro (Nat.le_refl _) (And.intro (fun _ h => by cases h) (fun _ _ =>
      And.intro (fun _ _ _ h => by cases h)
        (fun rhoE _ => Exists.intro rhoE (And.intro (fun _ _ => rfl) (fun _ h => by cases h)))))
  | cons lit rest ih =>
    intro nextE hbound
    have ht_all := flattenTerm_spec lit.lhs nextE
    have ht := ht_all.2 (fun k hk => hbound k (by simp [cubeVarList, hk]))
    let rt := flattenTerm lit.lhs nextE
    have hu_all := flattenTerm_spec lit.rhs rt.2.2
    have hu := hu_all.2 (fun k hk => Nat.lt_of_lt_of_le (hbound k (by simp [cubeVarList, hk])) ht_all.1)
    let ru := flattenTerm lit.rhs rt.2.2
    have hr := ih ru.2.2 (fun k hk =>
      Nat.lt_of_lt_of_le (hbound k (by simp only [cubeVarList, List.flatMap_cons, List.mem_append]; exact Or.inr hk))
        (Nat.le_trans ht_all.1 hu_all.1))
    let rr := flattenCubeAux rest ru.2.2
    let mid : FlatLit sig (Sum Nat Z) :=
      if lit.isPos then FlatLit.varEq rt.1 ru.1 else FlatLit.varNeq rt.1 ru.1
    refine And.intro (Nat.le_trans ht_all.1 (Nat.le_trans hu_all.1 hr.1)) (And.intro ?_ (fun M rhoZ => And.intro ?_ ?_))
    . intro l hl k hk
      simp only [flattenCubeAux, List.mem_append, List.mem_singleton] at hl
      cases hl with
      | inr h4 => exact hr.2.1 l h4 k hk
      | inl h123 => cases h123 with
        | inl h12 => cases h12 with
          | inl h1 => exact Nat.lt_of_lt_of_le (ht.2.1 l h1 k hk) (Nat.le_trans hu_all.1 hr.1)
          | inr h2 => exact Nat.lt_of_lt_of_le (hu.2.1 l h2 k hk) hr.1
        | inr h3 =>
          rw [h3] at hk
          have hmid : Sum.inl k = rt.1 \/ Sum.inl k = ru.1 := by
            cases hp : lit.isPos <;>
              simp only [hp, ite_true, Bool.false_eq_true, ite_false, FlatLit.varList,
                List.mem_cons, List.not_mem_nil, or_false] at hk <;> exact hk
          cases hmid with
          | inl h1 => have hk1 := ht.1; rw [<- h1] at hk1; exact Nat.lt_of_lt_of_le hk1 (Nat.le_trans hu_all.1 hr.1)
          | inr h2 => have hk2 := hu.1; rw [<- h2] at hk2; exact Nat.lt_of_lt_of_le hk2 hr.1
    . intro rhoE hsat l hl
      cases List.mem_cons.mp hl with
      | inr hrm =>
        exact (hr.2.2 M rhoZ).1 rhoE (fun x hx => hsat x (List.mem_append_right _ hx)) l hrm
      | inl heq =>
        rw [heq]
        have heqt := (ht.2.2 M rhoE rhoZ).1 (fun x hx =>
          hsat x (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))))
        have hequ := (hu.2.2 M rhoE rhoZ).1 (fun x hx =>
          hsat x (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))))
        have hm := hsat mid (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)))
        unfold evalQFLit; unfold mid at hm
        cases hp : lit.isPos <;> simp only [hp, ite_true, Bool.false_eq_true, ite_false, evalFlatLit] at hm |- <;>
          (rw [<- heqt, <- hequ]; exact hm)
    . intro rhoE hsat
      have hlit_sat := hsat lit (List.mem_cons_self ..)
      cases (ht.2.2 M rhoE rhoZ).2 with | intro rhoE1 h1 =>
        cases (hu.2.2 M rhoE1 rhoZ).2 with | intro rhoE2 h2 =>
          have hrest2 : forall l, Membership.mem rest l -> evalQFLit M (Sum.elim rhoE2 rhoZ) l := by
            intro l hl; have hOrig := hsat l (List.mem_cons_of_mem _ hl)
            have hc : forall s : Term sig (Sum Nat Z),
                (forall k, Membership.mem s.varList (Sum.inl k) -> k < nextE) ->
                evalTerm M (Sum.elim rhoE2 rhoZ) s = evalTerm M (Sum.elim rhoE rhoZ) s :=
              fun s hs => evalTerm_congr_on_vars M _ _ s (fun v hv => by cases v with
                | inr _ => rfl
                | inl k => exact (h2.1 k (Nat.lt_of_lt_of_le (hs k hv) ht_all.1)).trans (h1.1 k (hs k hv)))
            have hbl : forall k, Membership.mem l.lhs.varList (Sum.inl k) -> k < nextE := fun k hk =>
              hbound k (by
                simp only [cubeVarList, List.flatMap_cons, List.mem_append, List.mem_flatMap]
                exact Or.inr (Exists.intro l (And.intro hl (Or.inl hk))))
            have hbr : forall k, Membership.mem l.rhs.varList (Sum.inl k) -> k < nextE := fun k hk =>
              hbound k (by
                simp only [cubeVarList, List.flatMap_cons, List.mem_append, List.mem_flatMap]
                exact Or.inr (Exists.intro l (And.intro hl (Or.inr hk))))
            unfold evalQFLit at hOrig |-; rw [hc l.lhs hbl, hc l.rhs hbr]; exact hOrig
          cases (hr.2.2 M rhoZ).2 rhoE2 hrest2 with | intro rhoE3 h3 =>
            refine Exists.intro rhoE3 (And.intro (fun k hk =>
              (h3.1 k (Nat.lt_of_lt_of_le hk (Nat.le_trans ht_all.1 hu_all.1))).trans
                ((h2.1 k (Nat.lt_of_lt_of_le hk ht_all.1)).trans (h1.1 k hk))) (fun l hl => ?_))
            simp only [flattenCubeAux, List.mem_append, List.mem_singleton] at hl
            cases hl with
            | inr hl4 => exact h3.2 l hl4
            | inl h123 => cases h123 with
              | inl h12 => cases h12 with
                | inl hl1 =>
                  exact liftFlatLit_agree_lt M rhoZ rhoE1 rhoE3 l rt.2.2
                    (fun k hk => (h3.1 k (Nat.lt_of_lt_of_le hk hu_all.1)).trans (h2.1 k hk))
                    (ht.2.1 l hl1) (h1.2.1 l hl1)
                | inr hl2 =>
                  exact liftFlatLit_agree_lt M rhoZ rhoE2 rhoE3 l ru.2.2 h3.1 (hu.2.1 l hl2) (h2.2.1 l hl2)
              | inr hl3 =>
                rw [hl3]
                have hrt_eq : Sum.elim rhoE3 rhoZ rt.1 = Sum.elim rhoE1 rhoZ rt.1 := by
                  cases hv : rt.1 with
                  | inr _ => rfl
                  | inl k =>
                    have hk := ht.1; rw [hv] at hk
                    exact (h3.1 k (Nat.lt_of_lt_of_le hk hu_all.1)).trans (h2.1 k hk)
                have hrt3 : Sum.elim rhoE3 rhoZ rt.1 = evalTerm M (Sum.elim rhoE rhoZ) lit.lhs :=
                  hrt_eq.trans h1.2.2
                have hru_eq : Sum.elim rhoE3 rhoZ ru.1 = Sum.elim rhoE2 rhoZ ru.1 := by
                  cases hv : ru.1 with
                  | inr _ => rfl
                  | inl k => have hk := hu.1; rw [hv] at hk; exact h3.1 k hk
                have hru3 : Sum.elim rhoE3 rhoZ ru.1 = evalTerm M (Sum.elim rhoE rhoZ) lit.rhs :=
                  hru_eq.trans (h2.2.2.trans (evalTerm_congr_on_vars M _ _ lit.rhs (fun v hv => by
                    cases v with | inr _ => rfl | inl k => exact h1.1 k (hbound k (by simp [cubeVarList, hv])))))
                change evalFlatLit M (Sum.elim rhoE3 rhoZ) mid
                unfold mid; unfold evalQFLit at hlit_sat
                cases hp : lit.isPos <;> simp only [hp, ite_true, Bool.false_eq_true, ite_false] at hlit_sat |- <;>
                  (simp only [evalFlatLit]; rw [hrt3, hru3]; exact hlit_sat)

/-- **Flattening Equivalence (Paper Sec. 2.3):**
Every existential cube of general equality/disequality literals is semantically equivalent
to the existential conjunction of its flattened literals `flattenCube cube`. -/
theorem flattenCube_equiv {sig : Sig} {Z : Type} (cube : List (QFLit sig (Sum Nat Z)))
    (M : Struct sig) (rhoZ : Z -> M.Carrier) :
    (Exists fun rhoE : Nat -> M.Carrier =>
      forall l, Membership.mem cube l -> evalQFLit M (Sum.elim rhoE rhoZ) l) <->
    (Exists fun rhoE' : Nat -> M.Carrier =>
      evalFlatList M (Sum.elim rhoE' rhoZ) (flattenCube cube)) := by
  have hs := (flattenCubeAux_spec cube (freshEAbove (cubeVarList cube))
    (lt_freshEAbove (cubeVarList cube))).2.2 M rhoZ
  exact Iff.intro
    (fun h => match h with | Exists.intro r hr => match hs.2 r hr with | Exists.intro r' h' => Exists.intro r' h'.2)
    (fun h => match h with | Exists.intro r' hf => Exists.intro r' (hs.1 r' hf))

/-! ## Section 2: DAG-Primitive Tableaux States, Compatibility, and Rules -/

/-- Variable partition for the Tableaux Algorithm (Paper Sec. 3): quantified `e_i`, defined `y_j`,
and parameter `z`. -/
inductive TabVar (Z : Type) : Type where
  -- Quantified variable `e_i` to be eliminated.
  | e (i : Nat)
  -- Explicitly defined DAG variable `y_j`.
  | y (j : Nat)
  -- Parameter variable `z`.
  | z (v : Z)
  deriving DecidableEq

/-- Embed an `e`-free variable (`Sum Nat Z`) into `TabVar Z`. -/
def yzToTab {Z : Type} : Sum Nat Z -> TabVar Z
  | .inl j => .y j
  | .inr v => .z v

/-- Project an `e`-free `TabVar Z` to `Option (Sum Nat Z)` (`none` on `.e _`). -/
def tabToYZ {Z : Type} : TabVar Z -> Option (Sum Nat Z)
  | .e _ => none
  | .y j => some (.inl j)
  | .z v => some (.inr v)

/-- Total fallback projection from `TabVar Z` to `Sum Nat Z` (exact on `e`-free variables). -/
def tabToYZDef {Z : Type} : TabVar Z -> Sum Nat Z
  | .e _ => .inl 0
  | .y j => .inl j
  | .z v => .inr v

/-- Boolean test checking whether a `TabVar` is `e`-free (`y` or `z`). -/
def isEFreeVar {Z : Type} : TabVar Z -> Bool
  | .e _ => false
  | .y _ => true
  | .z _ => true

/-- `yzToTab` is a right inverse to `tabToYZDef` on `e`-free variables. -/
theorem yzToTab_tabToYZDef {Z : Type} {v : TabVar Z} (h : isEFreeVar v = true) :
    yzToTab (tabToYZDef v) = v := by
  cases v with | e _ => cases h | y _ => rfl | z _ => rfl

/-- `tabToYZ` is a left inverse to `yzToTab`. -/
theorem tabToYZ_yzToTab {Z : Type} (v : Sum Nat Z) : tabToYZ (yzToTab v) = some v := by
  cases v <;> rfl

/-- If `tabToYZ v = some w`, then `v = yzToTab w`. -/
theorem eq_yzToTab_of_tabToYZ {Z : Type} {v : TabVar Z} {w : Sum Nat Z}
    (h : tabToYZ v = some w) : v = yzToTab w := by
  cases v with | e _ => cases h | y _ => cases h; rfl | z _ => cases h; rfl

/-- Combine separate assignments for `e`, `y`, and `z` into a `TabVar Z` assignment. -/
def tabEnv {Z C : Type} (rhoE rhoY : Nat -> C) (rhoZ : Z -> C) : TabVar Z -> C
  | .e i => rhoE i
  | .y j => rhoY j
  | .z v => rhoZ v

/-- `tabEnv` agrees with `Sum.elim rhoY rhoZ` on `yzToTab`. -/
theorem tabEnv_yzToTab {Z C : Type} (rhoE rhoY : Nat -> C) (rhoZ : Z -> C) (v : Sum Nat Z) :
    tabEnv rhoE rhoY rhoZ (yzToTab v) = Sum.elim rhoY rhoZ v := by
  cases v <;> rfl

/-- Boolean test checking whether every argument of a `FlatApp` is `e`-free. -/
def isEFreeApp {sig : Sig} {Z : Type} (t : FlatApp sig (TabVar Z)) : Bool :=
  (List.finRange (sig.arity t.sym)).all (fun i => isEFreeVar (t.args i))

/-- Project an `e`-free `FlatApp` to `Option (FlatApp sig (Sum Nat Z))`. -/
def flatAppToYZ {sig : Sig} {Z : Type} (t : FlatApp sig (TabVar Z)) :
    Option (FlatApp sig (Sum Nat Z)) :=
  if isEFreeApp t then some (t.mapVar tabToYZDef) else none

/-- When `isEFreeApp t = true`, mapping via `tabToYZDef` then `yzToTab` recovers `t`. -/
theorem flatApp_mapVar_yzToTab_of_eFree {sig : Sig} {Z : Type} {t : FlatApp sig (TabVar Z)}
    (h : isEFreeApp t = true) : (t.mapVar tabToYZDef).mapVar yzToTab = t := by
  cases t with | mk f args =>
    simp only [FlatApp.mapVar]; congr; funext i
    exact yzToTab_tabToYZDef (List.all_eq_true.mp h i (List.mem_finRange i))

/-- When `isEFreeApp t = false`, some argument of `t` is an `e`-variable. -/
theorem exists_e_of_isEFreeApp_false {sig : Sig} {Z : Type} {t : FlatApp sig (TabVar Z)}
    (h : isEFreeApp t = false) :
    Exists fun i : Fin (sig.arity t.sym) => Exists fun k : Nat => t.args i = .e k := by
  apply Classical.byContradiction; intro hno
  have hall : isEFreeApp t = true := List.all_eq_true.mpr (fun i _ => by
    cases ha : t.args i with
    | e k => exact False.elim (hno (Exists.intro i (Exists.intro k ha)))
    | y _ => rfl | z _ => rfl)
  rw [h] at hall; cases hall

/-- Project an `e`-free `FlatLit` to `Option (FlatLit sig (Sum Nat Z))`. -/
def flatLitToYZ {sig : Sig} {Z : Type} : FlatLit sig (TabVar Z) -> Option (FlatLit sig (Sum Nat Z))
  | .appEq t rhs => match flatAppToYZ t, tabToYZ rhs with
    | some t', some r' => some (.appEq t' r') | _, _ => none
  | .varEq a b => match tabToYZ a, tabToYZ b with
    | some a', some b' => some (.varEq a' b') | _, _ => none
  | .varNeq a b => match tabToYZ a, tabToYZ b with
    | some a', some b' => some (.varNeq a' b') | _, _ => none

/-- If `flatLitToYZ l = some l'`, then `l = l'.mapVar yzToTab`. -/
theorem eq_mapVar_of_flatLitToYZ {sig : Sig} {Z : Type}
    {l : FlatLit sig (TabVar Z)} {l' : FlatLit sig (Sum Nat Z)}
    (h : flatLitToYZ l = some l') : l = l'.mapVar yzToTab := by
  cases l with
  | appEq t rhs =>
    simp only [flatLitToYZ, flatAppToYZ] at h
    cases ht : isEFreeApp t with
    | false => rw [ht] at h; simp at h
    | true =>
      simp only [ht, ite_true] at h
      cases hr : tabToYZ rhs with
      | none => rw [hr] at h; cases h
      | some r' =>
        rw [hr] at h; cases h
        simp only [FlatLit.mapVar, flatApp_mapVar_yzToTab_of_eFree ht, eq_yzToTab_of_tabToYZ hr]
  | varEq a b =>
    simp only [flatLitToYZ] at h
    cases ha : tabToYZ a with | none => rw [ha] at h; cases h | some a' =>
      rw [ha] at h; cases hb : tabToYZ b with | none => rw [hb] at h; cases h | some b' =>
        rw [hb] at h; cases h
        simp [FlatLit.mapVar, eq_yzToTab_of_tabToYZ ha, eq_yzToTab_of_tabToYZ hb]
  | varNeq a b =>
    simp only [flatLitToYZ] at h
    cases ha : tabToYZ a with | none => rw [ha] at h; cases h | some a' =>
      rw [ha] at h; cases hb : tabToYZ b with | none => rw [hb] at h; cases h | some b' =>
        rw [hb] at h; cases h
        simp [FlatLit.mapVar, eq_yzToTab_of_tabToYZ ha, eq_yzToTab_of_tabToYZ hb]

/-- Rename quantified variable `e_src` to `target` in a `TabVar Z`. -/
def renameEVar {Z : Type} (src : Nat) (target : TabVar Z) : TabVar Z -> TabVar Z
  | .e k => if k = src then target else .e k
  | .y j => .y j
  | .z v => .z v

/-- Rename `e_src` to `target` across a list of `FlatLit sig (TabVar Z)`. -/
def renameEInPsi {sig : Sig} {Z : Type} (src : Nat) (target : TabVar Z)
    (psi : List (FlatLit sig (TabVar Z))) : List (FlatLit sig (TabVar Z)) :=
  psi.map (FlatLit.mapVar (renameEVar src target))

/-- Count of functional atoms `.appEq` in a flat literal list. -/
def funcAtomCount {sig : Sig} {V : Type} : List (FlatLit sig V) -> Nat
  | [] => 0
  | .appEq _ _ :: rest => 1 + funcAtomCount rest
  | .varEq _ _ :: rest => funcAtomCount rest
  | .varNeq _ _ :: rest => funcAtomCount rest

/-- `funcAtomCount` distributes over list append. -/
theorem funcAtomCount_append {sig : Sig} {V : Type} (l1 l2 : List (FlatLit sig V)) :
    funcAtomCount (l1 ++ l2) = funcAtomCount l1 + funcAtomCount l2 := by
  induction l1 with | nil => simp [funcAtomCount] | cons a _ ih => cases a <;> simp [funcAtomCount, ih] <;> omega

/-- Variable renaming preserves `funcAtomCount`. -/
theorem funcAtomCount_mapVar {sig : Sig} {V W : Type} (g : V -> W) (ls : List (FlatLit sig V)) :
    funcAtomCount (ls.map (FlatLit.mapVar g)) = funcAtomCount ls := by
  induction ls with | nil => rfl | cons l _ ih => cases l <;> simp [FlatLit.mapVar, funcAtomCount, ih]

/-- `funcAtomCount ls <= ls.length`. -/
theorem funcAtomCount_le_length {sig : Sig} {V : Type} (ls : List (FlatLit sig V)) :
    funcAtomCount ls <= ls.length := by
  induction ls with | nil => exact Nat.le_refl 0 | cons l _ ih => cases l <;> simp [funcAtomCount] <;> omega

/-- Compatibility of two flat applications `t, u` (Paper Def. 3.1). -/
def compatible {sig : Sig} {Z : Type} [DecidableEq Z] (t u : FlatApp sig (TabVar Z)) : Bool :=
  match decEq t.sym u.sym with
  | isFalse _ => false
  | isTrue hsym =>
    let bArgs : Fin (sig.arity t.sym) -> TabVar Z :=
      fun i => u.args (Fin.cast (congrArg sig.arity hsym) i)
    (List.finRange (sig.arity t.sym)).all (fun i =>
      decide (t.args i = bArgs i) || (isEFreeVar (t.args i) && isEFreeVar (bArgs i)))

/-- Decidable characterization of `compatible`. -/
theorem compatible_eq_true_iff {sig : Sig} {Z : Type} [DecidableEq Z]
    (t u : FlatApp sig (TabVar Z)) :
    compatible t u = true <->
    Exists fun hsym : t.sym = u.sym =>
      forall i : Fin (sig.arity t.sym),
        t.args i = u.args (Fin.cast (congrArg sig.arity hsym) i) \/
        (isEFreeVar (t.args i) = true /\
          isEFreeVar (u.args (Fin.cast (congrArg sig.arity hsym) i)) = true) := by
  unfold compatible; cases h : decEq t.sym u.sym with
  | isFalse hne =>
    exact Iff.intro (fun hf => by cases hf) (fun hex => match hex with | Exists.intro hs _ => False.elim (hne hs))
  | isTrue hsym =>
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
      decide_eq_true_eq, Bool.and_eq_true]
    exact Iff.intro (fun hall => Exists.intro hsym hall) (fun hex => match hex with | Exists.intro _ hall => hall)

/-- Difference set of two compatible flat applications `t, u` (Paper Def. 3.1). -/
def diffSet {sig : Sig} {Z : Type} [DecidableEq Z]
    (t u : FlatApp sig (TabVar Z)) : List (Prod (Sum Nat Z) (Sum Nat Z)) :=
  match decEq t.sym u.sym with
  | isFalse _ => []
  | isTrue hsym =>
    (List.finRange (sig.arity t.sym)).filterMap (fun i =>
      let a := t.args i
      let b := u.args (Fin.cast (congrArg sig.arity hsym) i)
      if a = b then none
      else match tabToYZ a, tabToYZ b with | some a', some b' => some (a', b') | _, _ => none)

/-- Characterization of membership in `diffSet t u`. -/
theorem mem_diffSet_iff {sig : Sig} {Z : Type} [DecidableEq Z]
    (t u : FlatApp sig (TabVar Z)) (a' b' : Sum Nat Z) :
    Membership.mem (diffSet t u) (a', b') <->
    Exists fun hsym : t.sym = u.sym =>
      Exists fun i : Fin (sig.arity t.sym) =>
        Not (a' = b') /\ t.args i = yzToTab a' /\
        u.args (Fin.cast (congrArg sig.arity hsym) i) = yzToTab b' := by
  unfold diffSet; cases h : decEq t.sym u.sym with
  | isFalse hne =>
    exact Iff.intro (fun hm => by cases hm) (fun hex => match hex with | Exists.intro hs _ => False.elim (hne hs))
  | isTrue hsym =>
    rw [List.mem_filterMap]; constructor
    . intro hex; cases hex with | intro i hi =>
        refine Exists.intro hsym (Exists.intro i ?_); have hr := hi.2
        by_cases heq : t.args i = u.args (Fin.cast (congrArg sig.arity hsym) i)
        . simp [heq] at hr
        . simp only [heq, ite_false] at hr
          cases ha : tabToYZ (t.args i) with | none => rw [ha] at hr; cases hr | some x =>
            rw [ha] at hr
            cases hb : tabToYZ (u.args (Fin.cast (congrArg sig.arity hsym) i)) with
            | none => rw [hb] at hr; cases hr
            | some y =>
              rw [hb] at hr; cases hr
              have hta := eq_yzToTab_of_tabToYZ ha; have hub := eq_yzToTab_of_tabToYZ hb
              exact And.intro (fun hab => heq (by rw [hta, hub, hab])) (And.intro hta hub)
    . intro hex; cases hex with | intro hs hi => cases hi with | intro i hi =>
        refine Exists.intro i (And.intro (List.mem_finRange i) ?_)
        have hcast : Fin.cast (congrArg sig.arity hsym) i = Fin.cast (congrArg sig.arity hs) i := rfl
        have hne : Not (t.args i = u.args (Fin.cast (congrArg sig.arity hsym) i)) := by
          rw [hcast, hi.2.1, hi.2.2]; intro heq; have h1 := congrArg tabToYZ heq
          rw [tabToYZ_yzToTab, tabToYZ_yzToTab] at h1; cases h1; exact hi.1 rfl
        dsimp only; simp only [hne, ite_false]
        rw [hcast, hi.2.1, hi.2.2, tabToYZ_yzToTab, tabToYZ_yzToTab]

/-- For compatible distinct flat applications `t != u`, `diffSet t u` is nonempty. -/
theorem diffSet_nonempty_of_compatible_ne {sig : Sig} {Z : Type} [DecidableEq Z]
    {t u : FlatApp sig (TabVar Z)} (hcomp : compatible t u = true) (hne : Not (t = u)) :
    Exists fun p => Membership.mem (diffSet t u) p := by
  cases (compatible_eq_true_iff t u).mp hcomp with | intro hsym hall =>
    have hex : Exists fun i : Fin (sig.arity t.sym) =>
        Not (t.args i = u.args (Fin.cast (congrArg sig.arity hsym) i)) := by
      apply Classical.byContradiction; intro hno; apply hne
      cases t with | mk ft _ => cases u with | mk fu _ =>
        simp only at hsym hno; subst hsym; congr; funext i
        exact Classical.byContradiction (fun hni => hno (Exists.intro i hni))
    cases hex with | intro i hni => cases hall i with
      | inl heq => exact False.elim (hni heq)
      | inr hfree =>
        have hta := (yzToTab_tabToYZDef hfree.1).symm
        have hub := (yzToTab_tabToYZDef hfree.2).symm
        exact Exists.intro (tabToYZDef (t.args i), tabToYZDef (u.args (Fin.cast (congrArg sig.arity hsym) i)))
          ((mem_diffSet_iff t u _ _).mpr (Exists.intro hsym (Exists.intro i
            (And.intro (fun heq => hni (by rw [hta, hub, heq])) (And.intro hta hub)))))

/-- Symmetric check whether a disequality between `a` and `b` occurs in `phi`. -/
def hasDiseq {sig : Sig} {Z : Type} [DecidableEq Z]
    (phi : List (FlatLit sig (Sum Nat Z))) (a b : Sum Nat Z) : Bool :=
  phi.any (fun l => match l with
    | .varNeq u v => (decide (u = a) && decide (v = b)) || (decide (u = b) && decide (v = a))
    | _ => false)

/-- Characterization of `hasDiseq`. -/
theorem hasDiseq_eq_true_iff {sig : Sig} {Z : Type} [DecidableEq Z]
    (phi : List (FlatLit sig (Sum Nat Z))) (a b : Sum Nat Z) :
    hasDiseq phi a b = true <->
    (Membership.mem phi (.varNeq a b) \/ Membership.mem phi (.varNeq b a)) := by
  unfold hasDiseq; rw [List.any_eq_true]; constructor
  . intro h; cases h with | intro l hl => cases l with
      | appEq _ _ => cases hl.2 | varEq _ _ => cases hl.2
      | varNeq u v =>
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hl
        cases hl.2 with
        | inl h1 => rw [<- h1.1, <- h1.2]; exact Or.inl hl.1
        | inr h2 => rw [<- h2.1, <- h2.2]; exact Or.inr hl.1
  . intro h; cases h with
    | inl h1 => exact Exists.intro (.varNeq a b) (And.intro h1 (by simp))
    | inr h2 => exact Exists.intro (.varNeq b a) (And.intro h2 (by simp))

/-- State of a DAG-primitive tableaux branch `delta(y, z) /\ Phi(y, z) /\ Psi(e, y, z)`. -/
structure TabState (sig : Sig) (Z : Type) where
  -- Well-formed explicit DAG `delta(y, z)`.
  dag : List (DagEntry sig Z)
  -- `e`-free flat constraint `Phi(y, z)`.
  phi : List (FlatLit sig (Sum Nat Z))
  -- Active flat constraint `Psi(e, y, z)`.
  psi : List (FlatLit sig (TabVar Z))
  -- Branch-closed flag set by Rule `(1.0b)`.
  closed : Bool
  -- Next fresh `y`-variable index (`y_0 .. y_{nextY-1}` are defined in `dag`).
  nextY : Nat

/-- Semantic truth of a `TabState` under `(M, rhoZ)`. -/
def evalTabState {sig : Sig} {Z : Type} (M : Struct sig) (rhoZ : Z -> M.Carrier)
    (s : TabState sig Z) : Prop :=
  s.closed = false /\
  Exists fun rhoY : Nat -> M.Carrier =>
    evalDag M rhoY rhoZ s.dag /\ evalFlatList M (Sum.elim rhoY rhoZ) s.phi /\
    Exists fun rhoE : Nat -> M.Carrier => evalFlatList M (tabEnv rhoE rhoY rhoZ) s.psi

/-- Output formula semantics of a `TabState` after deleting `Psi`. -/
def evalTabOutput {sig : Sig} {Z : Type} (M : Struct sig) (rhoZ : Z -> M.Carrier)
    (s : TabState sig Z) : Prop :=
  s.closed = false /\
  Exists fun rhoY : Nat -> M.Carrier =>
    evalDag M rhoY rhoZ s.dag /\ evalFlatList M (Sum.elim rhoY rhoZ) s.phi

/-- Deduplicated list of all `e`-variable indices occurring in `psi`. -/
def psiEVars {sig : Sig} {Z : Type} (psi : List (FlatLit sig (TabVar Z))) : List Nat :=
  dedup (psi.flatMap (fun l => l.varList.filterMap (fun v => match v with
    | .e k => some k | _ => none)))

/-- Membership in `psiEVars psi` characterizes occurrences of `.e k` in `psi`. -/
theorem mem_psiEVars_iff {sig : Sig} {Z : Type} (psi : List (FlatLit sig (TabVar Z))) (k : Nat) :
    Membership.mem (psiEVars psi) k <->
    Exists fun l => Membership.mem psi l /\ Membership.mem l.varList (.e k) := by
  unfold psiEVars; rw [mem_dedup, List.mem_flatMap]; constructor
  . intro h; cases h with | intro l hl =>
      rw [List.mem_filterMap] at hl; cases hl.2 with | intro v hv =>
        cases v with
        | e _ => cases hv.2; exact Exists.intro l (And.intro hl.1 hv.1)
        | y _ => cases hv.2
        | z _ => cases hv.2
  . intro h; cases h with | intro l hl =>
      exact Exists.intro l (And.intro hl.1 (List.mem_filterMap.mpr (Exists.intro (.e k) (And.intro hl.2 rfl))))

/-- Fixed parameter/defined-variable pool `V_0 = {y_0..y_{nE-1}} cup zPool` of size `nE + |zPool|`. -/
def fixedEFreePool {Z : Type} (zPool : List Z) (nE : Nat) : List (Sum Nat Z) :=
  (List.range nE).map Sum.inl ++ zPool.map Sum.inr

/-- Exact length of `fixedEFreePool zPool nE`. -/
theorem fixedEFreePool_length {Z : Type} (zPool : List Z) (nE : Nat) :
    (fixedEFreePool zPool nE).length = nE + zPool.length := by
  simp [fixedEFreePool]

/-- Unified pool validity predicate for `e`-free variables (`Sum Nat Z`). -/
def ValidYZVar {Z : Type} (zPool : List Z) (boundY : Nat) : Sum Nat Z -> Prop
  | .inl k => k < boundY
  | .inr z => Membership.mem zPool z

/-- Unified pool validity predicate for `TabVar Z`. -/
def ValidTabVar {Z : Type} (zPool : List Z) (boundY : Nat) : TabVar Z -> Prop
  | .e _ => True
  | .y k => k < boundY
  | .z z => Membership.mem zPool z

/-- Membership in `fixedEFreePool zPool nE` coincides with `ValidYZVar zPool nE`. -/
theorem mem_fixedEFreePool_iff {Z : Type} (zPool : List Z) (nE : Nat) (v : Sum Nat Z) :
    Membership.mem (fixedEFreePool zPool nE) v <-> ValidYZVar zPool nE v := by
  unfold fixedEFreePool ValidYZVar; rw [List.mem_append, List.mem_map, List.mem_map]
  cases v with
  | inl k =>
    exact Iff.intro (fun h => match h with
      | Or.inl (Exists.intro _ hm) => by cases hm.2; exact List.mem_range.mp hm.1
      | Or.inr (Exists.intro _ hm) => by cases hm.2)
      (fun hk => Or.inl (Exists.intro k (And.intro (List.mem_range.mpr hk) rfl)))
  | inr z =>
    exact Iff.intro (fun h => match h with
      | Or.inl (Exists.intro _ hm) => by cases hm.2
      | Or.inr (Exists.intro _ hz) => by cases hz.2; exact hz.1)
      (fun hz => Or.inr (Exists.intro z (And.intro hz rfl)))

/-- Well-formedness invariant of a `TabState` relative to fixed `zPool` and `e`-budget `nE`. -/
structure TabWF {sig : Sig} {Z : Type} (zPool : List Z) (nE : Nat) (s : TabState sig Z) : Prop where
  -- Explicit DAG `delta` is acyclic with distinct LHS variables.
  dagWF : DagWF s.dag
  -- Defined variables of `delta` are precisely `{0, ..., s.nextY - 1}`.
  dag_dom : forall k, Membership.mem (dagDefinedYs s.dag) k <-> k < s.nextY
  -- Every variable in `phi` satisfies `ValidYZVar zPool s.nextY`.
  phi_vars : forall l, Membership.mem s.phi l ->
    forall v, Membership.mem l.varList v -> ValidYZVar zPool s.nextY v
  -- Every variable in `psi` satisfies `ValidTabVar zPool s.nextY`.
  psi_vars : forall l, Membership.mem s.psi l ->
    forall v, Membership.mem l.varList v -> ValidTabVar zPool s.nextY v
  -- Defined `y`-variables plus active `e`-variables never exceeds `nE`.
  e_budget : s.nextY + (psiEVars s.psi).length <= nE

/-- Every well-formed `TabState` satisfies `FlatListYDefined s.dag s.phi`. -/
theorem tabWF_flatListYDefined {sig : Sig} {Z : Type} {zPool : List Z} {nE : Nat}
    {s : TabState sig Z} (hwf : TabWF zPool nE s) : FlatListYDefined s.dag s.phi :=
  fun l hl k hk => (hwf.dag_dom k).mpr (hwf.phi_vars l hl (.inl k) hk)

/-- Appending a single fresh entry to a `DagWFAux` list preserves `DagWFAux`. -/
theorem dagWFAux_append_singleton {sig : Sig} {Z : Type}
    (defined : List Nat) (delta : List (DagEntry sig Z)) (e : DagEntry sig Z)
    (hwf : DagWFAux defined delta)
    (hfresh : Not (Membership.mem defined e.yIdx) /\ Not (Membership.mem (dagDefinedYs delta) e.yIdx))
    (hrhs : forall k, Membership.mem e.rhs.varList (.inl k) ->
      Membership.mem defined k \/ Membership.mem (dagDefinedYs delta) k) :
    DagWFAux defined (delta ++ [e]) := by
  induction delta generalizing defined with
  | nil =>
    exact And.intro hfresh.1 (And.intro (fun k hk => match hrhs k hk with
      | Or.inl hd => hd | Or.inr hn => by cases hn) trivial)
  | cons d rest ih =>
    refine And.intro hwf.1 (And.intro hwf.2.1 (ih (d.yIdx :: defined) hwf.2.2 ?_ ?_))
    . exact And.intro (fun hm => match List.mem_cons.mp hm with
        | Or.inl heq => hfresh.2 (by simp [dagDefinedYs, heq]) | Or.inr hd => hfresh.1 hd)
        (fun hm => hfresh.2 (List.mem_cons_of_mem _ hm))
    . intro k hk; exact match hrhs k hk with
        | Or.inl hd => Or.inl (List.mem_cons_of_mem _ hd)
        | Or.inr hdef => match List.mem_cons.mp hdef with
          | Or.inl heq => by rw [heq]; exact Or.inl (List.mem_cons_self ..)
          | Or.inr hr => Or.inr hr

/-- `varList` after `FlatLit.mapVar`. -/
theorem mem_varList_flatLit_mapVar {sig : Sig} {V W : Type} (g : V -> W)
    (l : FlatLit sig V) (w : W) :
    Membership.mem (l.mapVar g).varList w <->
      Exists fun v => Membership.mem l.varList v /\ g v = w := by
  cases l with
  | appEq t rhs =>
    simp only [FlatLit.mapVar, FlatApp.mapVar, FlatLit.varList, List.mem_cons, mem_finToList]
    exact Iff.intro
      (fun h => match h with
        | Or.inl hr => Exists.intro rhs (And.intro (Or.inl rfl) hr.symm)
        | Or.inr (Exists.intro i hi) => Exists.intro (t.args i) (And.intro (Or.inr (Exists.intro i rfl)) hi))
      (fun h => match h with
        | Exists.intro _ (And.intro (Or.inl hr) hg) => by rw [hr] at hg; exact Or.inl hg.symm
        | Exists.intro _ (And.intro (Or.inr (Exists.intro i hi)) hg) => by
          rw [<- hi] at hg; exact Or.inr (Exists.intro i hg))
  | varEq a b =>
    simp only [FlatLit.mapVar, FlatLit.varList, List.mem_cons, List.not_mem_nil, or_false]
    exact Iff.intro
      (fun h => match h with
        | Or.inl h1 => Exists.intro a (And.intro (Or.inl rfl) h1.symm)
        | Or.inr h2 => Exists.intro b (And.intro (Or.inr rfl) h2.symm))
      (fun h => match h with
        | Exists.intro _ (And.intro (Or.inl h1) hg) => by rw [h1] at hg; exact Or.inl hg.symm
        | Exists.intro _ (And.intro (Or.inr h2) hg) => by rw [h2] at hg; exact Or.inr hg.symm)
  | varNeq a b =>
    simp only [FlatLit.mapVar, FlatLit.varList, List.mem_cons, List.not_mem_nil, or_false]
    exact Iff.intro
      (fun h => match h with
        | Or.inl h1 => Exists.intro a (And.intro (Or.inl rfl) h1.symm)
        | Or.inr h2 => Exists.intro b (And.intro (Or.inr rfl) h2.symm))
      (fun h => match h with
        | Exists.intro _ (And.intro (Or.inl h1) hg) => by rw [h1] at hg; exact Or.inl hg.symm
        | Exists.intro _ (And.intro (Or.inr h2) hg) => by rw [h2] at hg; exact Or.inr hg.symm)

/-- Initial `TabState` from a flat literal list `lits`. -/
def initTabState {sig : Sig} {Z : Type} (lits : List (FlatLit sig (Sum Nat Z))) : TabState sig Z where
  dag := []
  phi := []
  psi := lits.map (FlatLit.mapVar (fun v => match v with | .inl k => .e k | .inr z => .z z))
  closed := false
  nextY := 0

/-- Initial parameter pool `zPool` extracted from `lits`. -/
def initZPool {sig : Sig} {Z : Type} [DecidableEq Z] (lits : List (FlatLit sig (Sum Nat Z))) : List Z :=
  dedup (lits.flatMap (fun l => l.varList.filterMap (fun v => match v with
    | .inl _ => none | .inr z => some z)))

/-- Initial `e`-variable budget `nE` for `initTabState lits`. -/
def initNE {sig : Sig} {Z : Type} (lits : List (FlatLit sig (Sum Nat Z))) : Nat :=
  (psiEVars (initTabState lits).psi).length

/-- `initTabState lits` satisfies `TabWF (initZPool lits) (initNE lits)`. -/
theorem initTabState_wf {sig : Sig} {Z : Type} [DecidableEq Z]
    (lits : List (FlatLit sig (Sum Nat Z))) :
    TabWF (initZPool lits) (initNE lits) (initTabState lits) where
  dagWF := trivial
  dag_dom := fun _ => by simp [initTabState, dagDefinedYs]
  phi_vars := fun _ h => by cases h
  psi_vars := fun l hl v hv => by
    simp only [initTabState, List.mem_map] at hl
    cases hl with | intro orig ho =>
      rw [<- ho.2] at hv
      cases (mem_varList_flatLit_mapVar _ orig v).mp hv with | intro u hu =>
        cases u with
        | inl _ => rw [<- hu.2]; trivial
        | inr z =>
          rw [<- hu.2]; simp only [ValidTabVar, initZPool, mem_dedup, List.mem_flatMap]
          exact Exists.intro orig (And.intro ho.1 (List.mem_filterMap.mpr (Exists.intro (.inr z) (And.intro hu.1 rfl))))
  e_budget := by simp [initTabState, initNE]

/-- Semantics of `initTabState lits` equals existential satisfaction of `lits`. -/
theorem evalTabState_init {sig : Sig} {Z : Type} (lits : List (FlatLit sig (Sum Nat Z)))
    (M : Struct sig) (rhoZ : Z -> M.Carrier) :
    evalTabState M rhoZ (initTabState lits) <->
    Exists fun rhoE : Nat -> M.Carrier => evalFlatList M (Sum.elim rhoE rhoZ) lits := by
  unfold evalTabState initTabState
  have hfn : forall (rhoE rhoY : Nat -> M.Carrier),
      (fun v : Sum Nat Z => tabEnv rhoE rhoY rhoZ (match v with | .inl k => .e k | .inr z => .z z)) =
        Sum.elim rhoE rhoZ := fun _ _ => funext (fun v => by cases v <;> rfl)
  constructor
  . intro h; cases h.2 with | intro rhoY hY => cases hY.2.2 with | intro rhoE hE =>
      refine Exists.intro rhoE (fun l hl => ?_)
      have h1 := hE _ (List.mem_map_of_mem hl); rwa [evalFlatLit_mapVar, hfn] at h1
  . intro h; cases h with | intro rhoE hE =>
      let rhoY : Nat -> M.Carrier := fun _ => Classical.choice M.nonempty
      refine And.intro rfl (Exists.intro rhoY (And.intro (fun _ h => by cases h)
        (And.intro (fun _ h => by cases h) (Exists.intro rhoE (fun l hl => ?_)))))
      rw [List.mem_map] at hl; cases hl with | intro orig ho =>
        rw [<- ho.2, evalFlatLit_mapVar, hfn]; exact hE orig ho.1

/-- Extract a Rule `(2)` explicit DAG definition `(eIdx, rhs)` from a literal `l`, if applicable. -/
def matchRule2 {sig : Sig} {Z : Type} :
    FlatLit sig (TabVar Z) -> Option (Prod Nat (FlatTerm sig (Sum Nat Z)))
  | .varEq (.e i) b => match tabToYZ b with | some b' => some (i, .var b') | none => none
  | .varEq a (.e i) => match tabToYZ a with | some a' => some (i, .var a') | none => none
  | .appEq t (.e i) => match flatAppToYZ t with | some t' => some (i, .app t') | none => none
  | _ => none

/-- Specification of `matchRule2`. -/
theorem matchRule2_spec {sig : Sig} {Z : Type} {l : FlatLit sig (TabVar Z)}
    {i : Nat} {rhs : FlatTerm sig (Sum Nat Z)} (h : matchRule2 l = some (i, rhs)) :
    Membership.mem l.varList (.e i) /\
    (forall v, Membership.mem rhs.varList v -> Membership.mem l.varList (yzToTab v)) /\
    (forall (M : Struct sig) (rhoE rhoY : Nat -> M.Carrier) (rhoZ : Z -> M.Carrier),
      evalFlatLit M (tabEnv rhoE rhoY rhoZ) l <-> rhoE i = evalFlatTerm M (Sum.elim rhoY rhoZ) rhs) := by
  cases l with
  | varNeq _ _ => cases h
  | varEq a b => cases a with
    | e ia =>
      simp only [matchRule2] at h; cases hb : tabToYZ b with | none => rw [hb] at h; cases h | some b' =>
        rw [hb] at h; cases h; have hbeq := eq_yzToTab_of_tabToYZ hb
        refine And.intro (by simp [FlatLit.varList]) (And.intro (fun v hv => ?_) (fun M rE rY rZ => ?_))
        . simp only [FlatTerm.varList, List.mem_singleton] at hv; rw [hv, <- hbeq]; simp [FlatLit.varList]
        . rw [hbeq]; simp only [evalFlatLit, evalFlatTerm, tabEnv_yzToTab]; exact Iff.rfl
    | y ja => cases b with
      | e ib =>
        simp only [matchRule2, tabToYZ] at h; cases h
        refine And.intro (by simp [FlatLit.varList]) (And.intro (fun v hv => ?_) (fun M rE rY rZ => ?_))
        . simp only [FlatTerm.varList, List.mem_singleton] at hv; rw [hv]; simp [FlatLit.varList, yzToTab]
        . simp only [evalFlatLit, evalFlatTerm, tabEnv, Sum.elim_inl]; exact eq_comm
      | y _ => cases h | z _ => cases h
    | z za => cases b with
      | e ib =>
        simp only [matchRule2, tabToYZ] at h; cases h
        refine And.intro (by simp [FlatLit.varList]) (And.intro (fun v hv => ?_) (fun M rE rY rZ => ?_))
        . simp only [FlatTerm.varList, List.mem_singleton] at hv; rw [hv]; simp [FlatLit.varList, yzToTab]
        . simp only [evalFlatLit, evalFlatTerm, tabEnv, Sum.elim_inr]; exact eq_comm
      | y _ => cases h | z _ => cases h
  | appEq t r => cases r with
    | y _ => cases h | z _ => cases h
    | e ir =>
      cases t with | mk f args =>
        simp only [matchRule2, flatAppToYZ] at h
        cases ht : isEFreeApp (FlatApp.mk f args) with | false => rw [ht] at h; simp at h | true =>
          simp only [ht, ite_true] at h; cases h
          have harg_inv : forall idx : Fin (sig.arity f), yzToTab (tabToYZDef (args idx)) = args idx :=
            fun idx => yzToTab_tabToYZDef (List.all_eq_true.mp ht idx (List.mem_finRange idx))
          refine And.intro (by simp [FlatLit.varList]) (And.intro (fun v hv => ?_) (fun M rE rY rZ => ?_))
          . simp only [FlatTerm.varList, FlatApp.mapVar, mem_finToList] at hv
            cases hv with | intro idx hidx =>
              simp only [FlatLit.varList, List.mem_cons, mem_finToList]
              exact Or.inr (Exists.intro idx (by rw [<- hidx, harg_inv idx]))
          . change (M.interp f (fun idx => tabEnv rE rY rZ (args idx)) = rE i) <->
                (rE i = M.interp f (fun idx => Sum.elim rY rZ (tabToYZDef (args idx))))
            have hfn : (fun idx => tabEnv rE rY rZ (args idx)) =
                (fun idx => Sum.elim rY rZ (tabToYZDef (args idx))) :=
              funext (fun idx => by
                have h1 := tabEnv_yzToTab rE rY rZ (tabToYZDef (args idx))
                rwa [harg_inv idx] at h1)
            rw [hfn]; exact eq_comm

/-- High-priority single-branch rules `(1.0)`, `(1.i)`, `(1.ii)`, `(2)`, `(3)` of Algorithm 1
(Paper Sec. 3.1). -/
inductive TabHighStep {sig : Sig} {Z : Type} : TabState sig Z -> TabState sig Z -> Prop where
  -- Rule `(1.0b)`: contradiction `a != a` in `Psi` or `Phi` closes the branch.
  | rule1_0b (s : TabState sig Z) : s.closed = false ->
      ((Exists fun a => Membership.mem s.psi (.varNeq a a)) \/
       (Exists fun a => Membership.mem s.phi (.varNeq a a))) ->
      TabHighStep s { s with phi := [], psi := [], closed := true }
  -- Rule `(1.0a)`: remove reflexive equality `a = a` from `Psi`.
  | rule1_0a (s : TabState sig Z) (pre post : List (FlatLit sig (TabVar Z))) (a : TabVar Z) :
      s.closed = false -> s.psi = pre ++ .varEq a a :: post ->
      TabHighStep s { s with psi := pre ++ post }
  -- Rule `(1.i)`: given `t = a` and `t = b` in `Psi`, replace `t = a` by `a = b`.
  | rule1_i (s : TabState sig Z) (p1 p2 p3 : List (FlatLit sig (TabVar Z)))
      (t : FlatApp sig (TabVar Z)) (a b : TabVar Z) :
      s.closed = false -> s.psi = p1 ++ .appEq t a :: p2 ++ .appEq t b :: p3 ->
      TabHighStep s { s with psi := .varEq a b :: (p1 ++ p2 ++ .appEq t b :: p3) }
  -- Rule `(1.ii)`: given `e_i = e_j` (`i > j`), remove and substitute `e_i -> e_j`.
  | rule1_ii (s : TabState sig Z) (pre post : List (FlatLit sig (TabVar Z)))
      (l : FlatLit sig (TabVar Z)) (i j : Nat) :
      s.closed = false -> j < i -> s.psi = pre ++ l :: post ->
      (l = .varEq (.e i) (.e j) \/ l = .varEq (.e j) (.e i)) ->
      TabHighStep s { s with psi := renameEInPsi i (.e j) (pre ++ post) }
  -- Rule `(2)`: given `e_i = t(y, z)`, rename `e_i -> y_{nextY}` and append `y_{nextY} = t(y, z)`.
  | rule2 (s : TabState sig Z) (pre post : List (FlatLit sig (TabVar Z)))
      (l : FlatLit sig (TabVar Z)) (i : Nat) (rhs : FlatTerm sig (Sum Nat Z)) :
      s.closed = false -> s.psi = pre ++ l :: post -> matchRule2 l = some (i, rhs) ->
      TabHighStep s {
        dag := s.dag ++ [DagEntry.mk s.nextY rhs], phi := s.phi
        psi := renameEInPsi i (.y s.nextY) (pre ++ post), closed := false, nextY := s.nextY + 1
      }
  -- Rule `(3)`: move an `e`-free literal `l` from `Psi` to `Phi`.
  | rule3 (s : TabState sig Z) (pre post : List (FlatLit sig (TabVar Z)))
      (l : FlatLit sig (TabVar Z)) (l' : FlatLit sig (Sum Nat Z)) :
      s.closed = false -> s.psi = pre ++ l :: post -> flatLitToYZ l = some l' ->
      TabHighStep s { s with phi := l' :: s.phi, psi := pre ++ post }

/-- Predicate stating that some high-priority rule `(1)-(3)` is applicable to `s`. -/
def HasHighStep {sig : Sig} {Z : Type} (s : TabState sig Z) : Prop :=
  Exists fun s' => TabHighStep s s'

/-- Construct the `(4.0)` and `(4.1)` child states for Splitting Rule `(4)`. -/
def split4Children {sig : Sig} {Z : Type} [DecidableEq Z] (s : TabState sig Z)
    (psi40Rest : List (FlatLit sig (TabVar Z))) (a b : TabVar Z)
    (ds : List (Prod (Sum Nat Z) (Sum Nat Z))) : List (TabState sig Z) :=
  { s with phi := ds.map (fun p => .varEq p.1 p.2) ++ s.phi, psi := .varEq a b :: psi40Rest } ::
  ds.map (fun p => { s with phi := .varNeq p.1 p.2 :: s.phi })

/-- Priority-respecting tableaux transition `TabBranchStep s children` (Paper Sec. 3.1). -/
inductive TabBranchStep {sig : Sig} {Z : Type} [DecidableEq Z] :
    TabState sig Z -> List (TabState sig Z) -> Prop where
  -- Deterministic high-priority step `(1)-(3)`.
  | high {s s' : TabState sig Z} : TabHighStep s s' -> TabBranchStep s [s']
  -- Lower-priority Splitting Rule `(4)` firing only when no high-priority rule applies.
  | split4 (s : TabState sig Z) (p1 p2 p3 : List (FlatLit sig (TabVar Z)))
      (t u : FlatApp sig (TabVar Z)) (a b : TabVar Z) :
      s.closed = false -> Not (HasHighStep s) ->
      s.psi = p1 ++ .appEq t a :: p2 ++ .appEq u b :: p3 ->
      compatible t u = true -> Not (diffSet t u = []) ->
      (forall p, Membership.mem (diffSet t u) p -> hasDiseq s.phi p.1 p.2 = false) ->
      TabBranchStep s (split4Children s (p1 ++ .appEq t a :: p2 ++ p3) a b (diffSet t u))

/-- A state `s` is terminal iff no priority-respecting tableaux rule applies to it. -/
def IsTerminal {sig : Sig} {Z : Type} [DecidableEq Z] (s : TabState sig Z) : Prop :=
  Not (Exists fun cs => TabBranchStep s cs)

/-- Helper: preserving `e_budget` when `psiEVars psi' <= psiEVars psi`. -/
theorem e_budget_of_subset {sig : Sig} {Z : Type} {nE nextY : Nat}
    {psi psi' : List (FlatLit sig (TabVar Z))}
    (hb : nextY + (psiEVars psi).length <= nE)
    (hsub : forall k, Membership.mem (psiEVars psi') k -> Membership.mem (psiEVars psi) k) :
    nextY + (psiEVars psi').length <= nE := by
  have hle : (psiEVars psi').length <= (psiEVars psi).length :=
    nodup_length_le_of_subset _ _ (nodup_dedup _) hsub
  omega

/-- Helper: variables occurring in `renameEInPsi src tgt ls`. -/
theorem renameEInPsi_vars {sig : Sig} {Z : Type} (src : Nat) (tgt : TabVar Z)
    (ls : List (FlatLit sig (TabVar Z))) (l : FlatLit sig (TabVar Z))
    (hl : Membership.mem (renameEInPsi src tgt ls) l) (w : TabVar Z) (hw : Membership.mem l.varList w) :
    Exists fun orig => Membership.mem ls orig /\
      Exists fun v => Membership.mem orig.varList v /\ renameEVar src tgt v = w := by
  rw [renameEInPsi, List.mem_map] at hl
  cases hl with | intro orig ho =>
    rw [<- ho.2] at hw
    cases (mem_varList_flatLit_mapVar _ orig w).mp hw with | intro v hv =>
      exact Exists.intro orig (And.intro ho.1 (Exists.intro v hv))

/-- Helper: `ValidTabVar` of `yzToTab v` coincides with `ValidYZVar` of `v`. -/
theorem validTabVar_yzToTab {Z : Type} (zPool : List Z) (b : Nat) (v : Sum Nat Z) :
    ValidTabVar zPool b (yzToTab v) <-> ValidYZVar zPool b v := by
  cases v <;> exact Iff.rfl

/-- Helper: `ValidYZVar` and `ValidTabVar` are monotone in `boundY`. -/
theorem validVar_mono {Z : Type} (zPool : List Z) {b1 b2 : Nat} (hle : b1 <= b2) :
    (forall v, ValidYZVar zPool b1 v -> ValidYZVar zPool b2 v) /\
    (forall v, ValidTabVar zPool b1 v -> ValidTabVar zPool b2 v) :=
  And.intro (fun v hv => match v with | .inl _ => Nat.lt_of_lt_of_le hv hle | .inr _ => hv)
    (fun v hv => match v with | .e _ => trivial | .y _ => Nat.lt_of_lt_of_le hv hle | .z _ => hv)

/-- Every high-priority rule `(1)-(3)` preserves `TabWF`. -/
theorem tabHighStep_preserves_wf {sig : Sig} {Z : Type} {zPool : List Z} {nE : Nat}
    {s s' : TabState sig Z} (hwf : TabWF zPool nE s) (hstep : TabHighStep s s') :
    TabWF zPool nE s' := by
  cases hstep with
  | rule1_0b _ _ =>
    exact {
      dagWF := hwf.dagWF, dag_dom := hwf.dag_dom
      phi_vars := fun _ h => (by cases h)
      psi_vars := fun _ h => (by cases h)
      e_budget := by have h0 := hwf.e_budget; simp [psiEVars, dedup]; omega
    }
  | rule1_0a pre post _ _ hpsi =>
    have hrem : forall l, Membership.mem (pre ++ post) l -> Membership.mem s.psi l := fun l hl => by
      rw [hpsi]; simp at hl |-; exact hl.imp id Or.inr
    exact {
      dagWF := hwf.dagWF, dag_dom := hwf.dag_dom, phi_vars := hwf.phi_vars
      psi_vars := fun l hl => hwf.psi_vars l (hrem l hl)
      e_budget := e_budget_of_subset hwf.e_budget (fun k hk => match (mem_psiEVars_iff _ k).mp hk with
        | Exists.intro l hl => (mem_psiEVars_iff _ k).mpr (Exists.intro l (And.intro (hrem l hl.1) hl.2)))
    }
  | rule1_i p1 p2 p3 t a b _ hpsi =>
    have hm1 : Membership.mem s.psi (.appEq t a) := by rw [hpsi]; simp
    have hm2 : Membership.mem s.psi (.appEq t b) := by rw [hpsi]; simp
    have hvar : forall l, Membership.mem (.varEq a b :: (p1 ++ p2 ++ .appEq t b :: p3)) l ->
        forall v, Membership.mem l.varList v ->
          Exists fun orig => Membership.mem s.psi orig /\ Membership.mem orig.varList v := by
      intro l hl v hv; cases List.mem_cons.mp hl with
      | inr hr =>
        refine Exists.intro l (And.intro ?_ hv)
        rw [hpsi]; simp only [List.mem_append, List.mem_cons, or_assoc] at hr |-
        cases hr with
        | inl h1 => exact Or.inl h1
        | inr h23 => exact Or.inr (Or.inr h23)
      | inl heq =>
        rw [heq] at hv; simp only [FlatLit.varList, List.mem_cons, List.not_mem_nil, or_false] at hv
        exact match hv with
          | Or.inl ha => Exists.intro (.appEq t a) (And.intro hm1 (by simp [FlatLit.varList, ha]))
          | Or.inr hb => Exists.intro (.appEq t b) (And.intro hm2 (by simp [FlatLit.varList, hb]))
    exact {
      dagWF := hwf.dagWF, dag_dom := hwf.dag_dom, phi_vars := hwf.phi_vars
      psi_vars := fun l hl v hv => match hvar l hl v hv with | Exists.intro o ho => hwf.psi_vars o ho.1 v ho.2
      e_budget := e_budget_of_subset hwf.e_budget (fun k hk => match (mem_psiEVars_iff _ k).mp hk with
        | Exists.intro l hl => (mem_psiEVars_iff _ k).mpr (hvar l hl.1 (.e k) hl.2))
    }
  | rule1_ii pre post lit i j _ _ hpsi hlit =>
    have hrem : forall l, Membership.mem (pre ++ post) l -> Membership.mem s.psi l := fun l hl => by
      rw [hpsi]; simp at hl |-; exact hl.imp id Or.inr
    have hj_in : Membership.mem (psiEVars s.psi) j := (mem_psiEVars_iff _ j).mpr
      (Exists.intro lit (And.intro (by rw [hpsi]; simp)
        (match hlit with
          | Or.inl h1 => by rw [h1]; simp [FlatLit.varList]
          | Or.inr h2 => by rw [h2]; simp [FlatLit.varList])))
    exact {
      dagWF := hwf.dagWF, dag_dom := hwf.dag_dom, phi_vars := hwf.phi_vars
      psi_vars := fun l hl w hw => match renameEInPsi_vars i (.e j) (pre ++ post) l hl w hw with
        | Exists.intro orig (And.intro ho (Exists.intro v (And.intro hvv hrv))) => by
          rw [<- hrv]; cases v with
          | e m => unfold renameEVar; by_cases hm : m = i <;> simp [hm, ValidTabVar]
          | y _ => exact hwf.psi_vars orig (hrem orig ho) _ hvv
          | z _ => exact hwf.psi_vars orig (hrem orig ho) _ hvv
      e_budget := e_budget_of_subset hwf.e_budget (fun k hk => match (mem_psiEVars_iff _ k).mp hk with
        | Exists.intro l hl => match renameEInPsi_vars i (.e j) (pre ++ post) l hl.1 (.e k) hl.2 with
          | Exists.intro orig (And.intro ho (Exists.intro v (And.intro hvv hrv))) => by
            cases v with
            | y _ => cases hrv | z _ => cases hrv
            | e m =>
              unfold renameEVar at hrv
              exact if hm : m = i then by simp only [hm, ite_true] at hrv; cases hrv; exact hj_in
                else by
                  simp only [hm, ite_false] at hrv; cases hrv
                  exact (mem_psiEVars_iff _ k).mpr (Exists.intro orig (And.intro (hrem orig ho) hvv)))
    }
  | rule2 pre post lit i rhs _ hpsi hmatch =>
    have hrem : forall l, Membership.mem (pre ++ post) l -> Membership.mem s.psi l := fun l hl => by
      rw [hpsi]; simp at hl |-; exact hl.imp id Or.inr
    have hml : Membership.mem s.psi lit := by rw [hpsi]; simp
    have hm := matchRule2_spec hmatch
    have hsub : forall k, Membership.mem (psiEVars (renameEInPsi i (.y s.nextY) (pre ++ post))) k ->
        Membership.mem (psiEVars s.psi) k /\ Not (k = i) := fun k hk =>
      match (mem_psiEVars_iff _ k).mp hk with
      | Exists.intro l hl => match renameEInPsi_vars i (.y s.nextY) (pre ++ post) l hl.1 (.e k) hl.2 with
        | Exists.intro orig (And.intro ho (Exists.intro v (And.intro hvv hrv))) => by
          cases v with | y _ => cases hrv | z _ => cases hrv | e m =>
            unfold renameEVar at hrv; by_cases hm : m = i
            . simp only [hm, ite_true] at hrv; cases hrv
            . simp only [hm, ite_false] at hrv; cases hrv
              exact And.intro ((mem_psiEVars_iff _ k).mpr (Exists.intro orig (And.intro (hrem orig ho) hvv))) hm
    have hlt_e : (psiEVars (renameEInPsi i (.y s.nextY) (pre ++ post))).length < (psiEVars s.psi).length :=
      nodup_length_lt_of_ssubset _ _ (nodup_dedup _) (fun k hk => (hsub k hk).1)
        (Exists.intro i (And.intro ((mem_psiEVars_iff _ i).mpr (Exists.intro lit (And.intro hml hm.1)))
          (fun hi => (hsub i hi).2 rfl)))
    have h0 := hwf.e_budget
    exact {
      dagWF := dagWFAux_append_singleton [] s.dag (DagEntry.mk s.nextY rhs) hwf.dagWF
        (And.intro (fun h => by cases h) (fun h => Nat.lt_irrefl _ ((hwf.dag_dom _).mp h)))
        (fun k hk => Or.inr ((hwf.dag_dom k).mpr (hwf.psi_vars lit hml (.y k) (hm.2.1 (.inl k) hk))))
      dag_dom := fun k => by
        dsimp only
        simp only [dagDefinedYs, List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton]
        rw [show Membership.mem (List.map DagEntry.yIdx s.dag) k <-> k < s.nextY from hwf.dag_dom k]
        exact Iff.intro (fun h => by cases h with | inl h1 => omega | inr h2 => omega)
          (fun h => by by_cases heq : k = s.nextY; exact Or.inr heq; exact Or.inl (by omega))
      phi_vars := fun l hl v hv => (validVar_mono zPool (Nat.le_succ _)).1 v (hwf.phi_vars l hl v hv)
      psi_vars := fun l hl w hw => match renameEInPsi_vars i (.y s.nextY) (pre ++ post) l hl w hw with
        | Exists.intro orig (And.intro ho (Exists.intro v (And.intro hvv hrv))) => by
          rw [<- hrv]; cases v with
          | e m =>
            unfold renameEVar; by_cases hmi : m = i
            . simp only [hmi, ite_true, ValidTabVar]; exact Nat.lt_succ_self _
            . simp [hmi, ValidTabVar]
          | y _ => exact (validVar_mono zPool (Nat.le_succ _)).2 _ (hwf.psi_vars orig (hrem orig ho) _ hvv)
          | z _ => exact hwf.psi_vars orig (hrem orig ho) _ hvv
      e_budget := by dsimp only; omega
    }
  | rule3 pre post lit l' _ hpsi hlyz =>
    have hrem : forall l, Membership.mem (pre ++ post) l -> Membership.mem s.psi l := fun l hl => by
      rw [hpsi]; simp at hl |-; exact hl.imp id Or.inr
    have hml : Membership.mem s.psi lit := by rw [hpsi]; simp
    have hmap := eq_mapVar_of_flatLitToYZ hlyz
    exact {
      dagWF := hwf.dagWF, dag_dom := hwf.dag_dom
      phi_vars := fun l hl v hv => match List.mem_cons.mp hl with
        | Or.inr hr => hwf.phi_vars l hr v hv
        | Or.inl heq => by
          rw [heq] at hv
          exact (validTabVar_yzToTab zPool s.nextY v).mp (hwf.psi_vars lit hml (yzToTab v)
            (by rw [hmap]; exact (mem_varList_flatLit_mapVar yzToTab l' _).mpr (Exists.intro v (And.intro hv rfl))))
      psi_vars := fun l hl => hwf.psi_vars l (hrem l hl)
      e_budget := e_budget_of_subset hwf.e_budget (fun k hk => match (mem_psiEVars_iff _ k).mp hk with
        | Exists.intro l hl => (mem_psiEVars_iff _ k).mpr (Exists.intro l (And.intro (hrem l hl.1) hl.2)))
    }

/-- Every `TabBranchStep` preserves `TabWF` on every generated child state. -/
theorem tabBranchStep_preserves_wf {sig : Sig} {Z : Type} [DecidableEq Z]
    {zPool : List Z} {nE : Nat} {s : TabState sig Z} {cs : List (TabState sig Z)}
    (hwf : TabWF zPool nE s) (hstep : TabBranchStep s cs) :
    forall c, Membership.mem cs c -> TabWF zPool nE c := by
  cases hstep with
  | high hh => intro c hc; simp only [List.mem_singleton] at hc; rw [hc]; exact tabHighStep_preserves_wf hwf hh
  | split4 p1 p2 p3 t u a b _ _ hpsi _ _ _ =>
    have hm1 : Membership.mem s.psi (.appEq t a) := by rw [hpsi]; simp
    have hm2 : Membership.mem s.psi (.appEq u b) := by rw [hpsi]; simp
    have hds_v : forall p, Membership.mem (diffSet t u) p ->
        ValidYZVar zPool s.nextY p.1 /\ ValidYZVar zPool s.nextY p.2 := fun p hp =>
      match (mem_diffSet_iff t u p.1 p.2).mp hp with
      | Exists.intro hsym (Exists.intro i hi) => And.intro
          ((validTabVar_yzToTab zPool s.nextY p.1).mp (hwf.psi_vars _ hm1 (yzToTab p.1)
            (by simp only [FlatLit.varList, List.mem_cons, mem_finToList]
                exact Or.inr (Exists.intro i hi.2.1))))
          ((validTabVar_yzToTab zPool s.nextY p.2).mp (hwf.psi_vars _ hm2 (yzToTab p.2)
            (by simp only [FlatLit.varList, List.mem_cons, mem_finToList]
                exact Or.inr (Exists.intro (Fin.cast (congrArg sig.arity hsym) i) hi.2.2))))
    intro c hc; unfold split4Children at hc; cases List.mem_cons.mp hc with
    | inl h40 =>
      rw [h40]
      have hvar : forall l, Membership.mem (.varEq a b :: (p1 ++ .appEq t a :: p2 ++ p3)) l ->
          forall v, Membership.mem l.varList v ->
            Exists fun orig => Membership.mem s.psi orig /\ Membership.mem orig.varList v := by
        intro l hl v hv; cases List.mem_cons.mp hl with
        | inr hr =>
          refine Exists.intro l (And.intro ?_ hv)
          rw [hpsi]; simp only [List.mem_append, List.mem_cons, or_assoc] at hr |-
          cases hr with
          | inl h1 => exact Or.inl h1
          | inr h23 => cases h23 with
            | inl hta => exact Or.inr (Or.inl hta)
            | inr h23' => cases h23' with
              | inl h2 => exact Or.inr (Or.inr (Or.inl h2))
              | inr h3 => exact Or.inr (Or.inr (Or.inr (Or.inr h3)))
        | inl heq =>
          rw [heq] at hv; simp only [FlatLit.varList, List.mem_cons, List.not_mem_nil, or_false] at hv
          exact match hv with
            | Or.inl ha => Exists.intro (.appEq t a) (And.intro hm1 (by simp [FlatLit.varList, ha]))
            | Or.inr hb => Exists.intro (.appEq u b) (And.intro hm2 (by simp [FlatLit.varList, hb]))
      exact {
        dagWF := hwf.dagWF, dag_dom := hwf.dag_dom
        phi_vars := fun l hl v hv => match List.mem_append.mp hl with
          | Or.inr hphi => hwf.phi_vars l hphi v hv
          | Or.inl hm => by
            rw [List.mem_map] at hm; cases hm with | intro p hp =>
              rw [<- hp.2] at hv; simp only [FlatLit.varList, List.mem_cons, List.not_mem_nil, or_false] at hv
              exact match hv with
                | Or.inl h1 => by rw [h1]; exact (hds_v p hp.1).1
                | Or.inr h2 => by rw [h2]; exact (hds_v p hp.1).2
        psi_vars := fun l hl v hv => match hvar l hl v hv with | Exists.intro o ho => hwf.psi_vars o ho.1 v ho.2
        e_budget := e_budget_of_subset hwf.e_budget (fun k hk => match (mem_psiEVars_iff _ k).mp hk with
          | Exists.intro l hl => (mem_psiEVars_iff _ k).mpr (hvar l hl.1 (.e k) hl.2))
      }
    | inr h41 =>
      rw [List.mem_map] at h41; cases h41 with | intro p hp =>
        rw [<- hp.2]
        exact {
          dagWF := hwf.dagWF, dag_dom := hwf.dag_dom
          phi_vars := fun l hl v hv => match List.mem_cons.mp hl with
            | Or.inr hr => hwf.phi_vars l hr v hv
            | Or.inl heq => by
              rw [heq] at hv; simp only [FlatLit.varList, List.mem_cons, List.not_mem_nil, or_false] at hv
              exact match hv with
                | Or.inl h1 => by rw [h1]; exact (hds_v p hp.1).1
                | Or.inr h2 => by rw [h2]; exact (hds_v p hp.1).2
          psi_vars := hwf.psi_vars, e_budget := hwf.e_budget
        }

/-- Helper: semantic evaluation of `renameEInPsi`. -/
theorem evalFlatList_renameEInPsi {sig : Sig} {Z : Type} (M : Struct sig)
    (rhoE rhoY : Nat -> M.Carrier) (rhoZ : Z -> M.Carrier)
    (src : Nat) (tgt : TabVar Z) (ls : List (FlatLit sig (TabVar Z))) :
    evalFlatList M (tabEnv rhoE rhoY rhoZ) (renameEInPsi src tgt ls) <->
    evalFlatList M (tabEnv (fun k => if k = src then tabEnv rhoE rhoY rhoZ tgt else rhoE k) rhoY rhoZ) ls := by
  have hfn : (fun v => tabEnv rhoE rhoY rhoZ (renameEVar src tgt v)) =
      tabEnv (fun k => if k = src then tabEnv rhoE rhoY rhoZ tgt else rhoE k) rhoY rhoZ :=
    funext (fun v => by
      cases v with
      | y _ => rfl | z _ => rfl
      | e m => unfold renameEVar tabEnv; by_cases hm : m = src <;> simp [hm])
  unfold evalFlatList renameEInPsi; constructor
  . intro h l hl; have h1 := h _ (List.mem_map_of_mem hl); rwa [evalFlatLit_mapVar, hfn] at h1
  . intro h l hl; rw [List.mem_map] at hl; cases hl with | intro o ho =>
      rw [<- ho.2, evalFlatLit_mapVar, hfn]; exact h o ho.1

/-- Helper: every `y`-variable occurring in an entry of a well-formed DAG is in `dagDefinedYs`. -/
theorem dagWF_rhs_mem_defined {sig : Sig} {Z : Type} (defd : List Nat) (ds : List (DagEntry sig Z))
    (hw : DagWFAux defd ds) (d : DagEntry sig Z) (hmem : Membership.mem ds d) (k : Nat)
    (hvk : Membership.mem d.rhs.varList (.inl k)) :
    Membership.mem defd k \/ Membership.mem (dagDefinedYs ds) k := by
  induction ds generalizing defd with
  | nil => cases hmem
  | cons a _ ih => cases List.mem_cons.mp hmem with
    | inl heq => rw [<- heq] at hw; exact Or.inl (hw.2.1 k hvk)
    | inr hrm => exact match ih (a.yIdx :: defd) hw.2.2 hrm with
        | Or.inl h1 => match List.mem_cons.mp h1 with
          | Or.inl heq => by rw [heq]; exact Or.inr (List.mem_cons_self ..) | Or.inr h2 => Or.inl h2
        | Or.inr h2 => Or.inr (List.mem_cons_of_mem _ h2)

/-- Every high-priority rule `(1)-(3)` preserves exact `evalTabState` semantics. -/
theorem tabHighStep_equiv {sig : Sig} {Z : Type} {zPool : List Z} {nE : Nat}
    {s s' : TabState sig Z} (hwf : TabWF zPool nE s) (hstep : TabHighStep s s')
    (M : Struct sig) (rhoZ : Z -> M.Carrier) :
    evalTabState M rhoZ s <-> evalTabState M rhoZ s' := by
  cases hstep with
  | rule1_0b _ hbot =>
    unfold evalTabState; simp only [Bool.true_eq_false, false_and, iff_false]
    intro h; cases h.2 with | intro _ hY => cases hY.2.2 with | intro _ hE =>
      cases hbot with
      | inl hpsi => cases hpsi with | intro a ha => exact hE (.varNeq a a) ha rfl
      | inr hphi => cases hphi with | intro a ha => exact hY.2.1 (.varNeq a a) ha rfl
  | rule1_0a pre post _ _ hpsi =>
    unfold evalTabState
    refine and_congr Iff.rfl (exists_congr (fun rhoY => and_congr Iff.rfl
      (and_congr Iff.rfl (exists_congr (fun rhoE => ?_)))))
    rw [hpsi]; unfold evalFlatList; constructor
    . intro h l hl; apply h l; simp at hl |-; exact hl.imp id Or.inr
    . intro h l hl; simp at hl; cases hl with
      | inl h1 => exact h l (List.mem_append_left _ h1)
      | inr h23 => cases h23 with | inl heq => rw [heq]; rfl | inr h3 => exact h l (List.mem_append_right _ h3)
  | rule1_i p1 p2 p3 t a b _ hpsi =>
    unfold evalTabState
    refine and_congr Iff.rfl (exists_congr (fun rhoY => and_congr Iff.rfl
      (and_congr Iff.rfl (exists_congr (fun rhoE => ?_)))))
    rw [hpsi]; unfold evalFlatList; constructor
    . intro h l hl; cases List.mem_cons.mp hl with
      | inl heq =>
        rw [heq]
        have ha : evalFlatApp M (tabEnv rhoE rhoY rhoZ) t = tabEnv rhoE rhoY rhoZ a :=
          h (.appEq t a) (by simp)
        have hb : evalFlatApp M (tabEnv rhoE rhoY rhoZ) t = tabEnv rhoE rhoY rhoZ b :=
          h (.appEq t b) (by simp)
        exact ha.symm.trans hb
      | inr hr =>
        apply h l; simp only [List.mem_append, List.mem_cons, or_assoc] at hr |-
        cases hr with | inl h1 => exact Or.inl h1 | inr h23 => exact Or.inr (Or.inr h23)
    . intro h l hl; simp only [List.mem_append, List.mem_cons, or_assoc] at hl
      cases hl with
      | inl h1 => exact h l (by simp [h1])
      | inr h234 => cases h234 with
        | inr h34 => exact h l (by simp only [List.mem_append, List.mem_cons, or_assoc]; exact Or.inr (Or.inr h34))
        | inl hta =>
          rw [hta]
          have hab : tabEnv rhoE rhoY rhoZ a = tabEnv rhoE rhoY rhoZ b := h (.varEq a b) (List.mem_cons_self ..)
          have hb : evalFlatApp M (tabEnv rhoE rhoY rhoZ) t = tabEnv rhoE rhoY rhoZ b :=
            h (.appEq t b) (by simp)
          exact hb.trans hab.symm
  | rule1_ii pre post lit i j _ hji hpsi hlit =>
    unfold evalTabState
    refine and_congr Iff.rfl (exists_congr (fun rhoY => and_congr Iff.rfl (and_congr Iff.rfl ?_)))
    constructor
    . intro h; cases h with | intro rhoE hE =>
        have hij : rhoE i = rhoE j := by
          have h1 := hE lit (by rw [hpsi]; simp)
          exact match hlit with | Or.inl h1' => by rwa [h1'] at h1 | Or.inr h2' => by rw [h2'] at h1; exact h1.symm
        refine Exists.intro rhoE ((evalFlatList_renameEInPsi M rhoE rhoY rhoZ i (.e j) (pre ++ post)).mpr ?_)
        have hfn : (fun k => if k = i then tabEnv rhoE rhoY rhoZ (.e j) else rhoE k) = rhoE :=
          funext (fun k => if hk : k = i then by simp [hk, tabEnv, hij] else by simp [hk])
        rw [hfn]; intro l hl; apply hE l; rw [hpsi]; simp at hl |-; exact hl.imp id Or.inr
    . intro h; cases h with | intro rhoE hE =>
        have hE' := (evalFlatList_renameEInPsi M rhoE rhoY rhoZ i (.e j) (pre ++ post)).mp hE
        refine Exists.intro (fun k => if k = i then rhoE j else rhoE k) (fun l hl => ?_)
        rw [hpsi] at hl; simp at hl; cases hl with
        | inl h1 => exact hE' l (List.mem_append_left _ h1)
        | inr h23 => cases h23 with
          | inr h3 => exact hE' l (List.mem_append_right _ h3)
          | inl heq =>
            rw [heq]; have hne := Nat.ne_of_lt hji
            cases hlit with
            | inl h1 => rw [h1]; simp [evalFlatLit, tabEnv, hne]
            | inr h2 => rw [h2]; simp [evalFlatLit, tabEnv, hne]
  | rule2 pre post lit i rhs hcl hpsi hmatch =>
    have hm := matchRule2_spec hmatch; have hml : Membership.mem s.psi lit := by rw [hpsi]; simp
    unfold evalTabState; simp only [hcl, true_and]; constructor
    . intro h; cases h with | intro rhoY hY => cases hY.2.2 with | intro rhoE hE =>
        have hei : rhoE i = evalFlatTerm M (Sum.elim rhoY rhoZ) rhs := (hm.2.2 M rhoE rhoY rhoZ).mp (hE lit hml)
        let rhoY' : Nat -> M.Carrier := fun k => if k = s.nextY then rhoE i else rhoY k
        have hag : forall k, k < s.nextY -> rhoY' k = rhoY k := fun k hk => by simp [rhoY', Nat.ne_of_lt hk]
        refine Exists.intro rhoY' (And.intro ?_ (And.intro ?_ (Exists.intro rhoE ?_)))
        . intro d hd; cases List.mem_append.mp hd with
          | inl hdag =>
            rw [hag d.yIdx ((hwf.dag_dom d.yIdx).mp (List.mem_map_of_mem hdag)), hY.1 d hdag,
                evalFlatTerm_eq_evalTerm, evalFlatTerm_eq_evalTerm]
            apply evalTerm_congr_on_vars; intro v hv; cases v with
            | inr _ => rfl
            | inl k =>
              cases dagWF_rhs_mem_defined [] s.dag hwf.dagWF d hdag k
                  ((mem_varList_flatTerm_toTerm d.rhs (.inl k)).mp hv) with
              | inl h0 => cases h0 | inr hk => exact (hag k ((hwf.dag_dom k).mp hk)).symm
          | inr hnew =>
            simp only [List.mem_singleton] at hnew; rw [hnew]
            change rhoY' s.nextY = evalFlatTerm M (Sum.elim rhoY' rhoZ) rhs
            have hr0 : rhoY' s.nextY = rhoE i := by simp only [rhoY', ite_true]
            rw [hr0, hei, evalFlatTerm_eq_evalTerm, evalFlatTerm_eq_evalTerm]
            apply evalTerm_congr_on_vars; intro v hv; cases v with
            | inr _ => rfl
            | inl k =>
              exact (hag k (hwf.psi_vars lit hml (.y k)
                (hm.2.1 (.inl k) ((mem_varList_flatTerm_toTerm rhs (.inl k)).mp hv)))).symm
        . intro l hl
          exact (evalFlatLit_congr_on_vars M (Sum.elim rhoY' rhoZ) (Sum.elim rhoY rhoZ) l
            (fun v hv => by cases v with | inr _ => rfl | inl k => exact hag k (hwf.phi_vars l hl (.inl k) hv))).mpr
            (hY.2.1 l hl)
        . rw [evalFlatList_renameEInPsi]; intro l hl
          have hl_in : Membership.mem s.psi l := by rw [hpsi]; simp at hl |-; exact hl.imp id Or.inr
          refine (evalFlatLit_congr_on_vars M _ (tabEnv rhoE rhoY rhoZ) l (fun v hv => ?_)).mpr (hE l hl_in)
          cases v with
          | z _ => rfl | y k => exact hag k (hwf.psi_vars l hl_in (.y k) hv)
          | e m => unfold tabEnv; by_cases hmi : m = i <;> simp [hmi, rhoY']
    . intro h; cases h with | intro rhoY hY => cases hY.2.2 with | intro rhoE hE =>
        have hE' := (evalFlatList_renameEInPsi M rhoE rhoY rhoZ i (.y s.nextY) (pre ++ post)).mp hE
        have hnew : rhoY s.nextY = evalFlatTerm M (Sum.elim rhoY rhoZ) rhs :=
          hY.1 (DagEntry.mk s.nextY rhs) (List.mem_append_right _ (List.mem_cons_self ..))
        refine Exists.intro rhoY (And.intro (fun d hd => hY.1 d (List.mem_append_left _ hd))
          (And.intro hY.2.1 (Exists.intro (fun k => if k = i then rhoY s.nextY else rhoE k) (fun l hl => ?_))))
        rw [hpsi] at hl; simp at hl; cases hl with
        | inl h1 => exact hE' l (List.mem_append_left _ h1)
        | inr h23 => cases h23 with
          | inr h3 => exact hE' l (List.mem_append_right _ h3)
          | inl heq => rw [heq]; exact (hm.2.2 M _ rhoY rhoZ).mpr (by simp [hnew])
  | rule3 pre post lit l' _ hpsi hlyz =>
    have hmap := eq_mapVar_of_flatLitToYZ hlyz
    have hfn : forall rhoE rhoY : Nat -> M.Carrier,
        (fun v => tabEnv rhoE rhoY rhoZ (yzToTab v)) = Sum.elim rhoY rhoZ :=
      fun rE rY => funext (tabEnv_yzToTab rE rY rhoZ)
    unfold evalTabState; refine and_congr Iff.rfl (exists_congr (fun rhoY => and_congr Iff.rfl ?_))
    constructor
    . intro h; cases h.2 with | intro rhoE hE =>
        refine And.intro (fun l hl => match List.mem_cons.mp hl with
          | Or.inr hr => h.1 l hr
          | Or.inl heq => by
            rw [heq]; have h1 := hE lit (by rw [hpsi]; simp); rwa [hmap, evalFlatLit_mapVar, hfn] at h1)
          (Exists.intro rhoE (fun l hl => hE l (by rw [hpsi]; simp at hl |-; exact hl.imp id Or.inr)))
    . intro h; cases h.2 with | intro rhoE hE =>
        refine And.intro (fun l hl => h.1 l (List.mem_cons_of_mem _ hl)) (Exists.intro rhoE (fun l hl => ?_))
        rw [hpsi] at hl; simp at hl; cases hl with
        | inl h1 => exact hE l (List.mem_append_left _ h1)
        | inr h23 => cases h23 with
          | inr h3 => exact hE l (List.mem_append_right _ h3)
          | inl heq => rw [heq, hmap, evalFlatLit_mapVar, hfn]; exact h.1 l' (List.mem_cons_self ..)

/-- Every `TabBranchStep s cs` preserves exact disjunction semantics. -/
theorem tabBranchStep_equiv {sig : Sig} {Z : Type} [DecidableEq Z] {zPool : List Z} {nE : Nat}
    {s : TabState sig Z} {cs : List (TabState sig Z)}
    (hwf : TabWF zPool nE s) (hstep : TabBranchStep s cs)
    (M : Struct sig) (rhoZ : Z -> M.Carrier) :
    evalTabState M rhoZ s <-> Exists fun c => Membership.mem cs c /\ evalTabState M rhoZ c := by
  cases hstep with
  | high hh => simp only [List.mem_singleton, exists_eq_left]; exact tabHighStep_equiv hwf hh M rhoZ
  | split4 p1 p2 p3 t u a b hcl _ hpsi hcomp _ _ =>
    cases (compatible_eq_true_iff t u).mp hcomp with | intro hsym hall =>
      have harg_eq : forall (rhoE rhoY : Nat -> M.Carrier),
          (forall p, Membership.mem (diffSet t u) p -> Sum.elim rhoY rhoZ p.1 = Sum.elim rhoY rhoZ p.2) ->
          evalFlatApp M (tabEnv rhoE rhoY rhoZ) t = evalFlatApp M (tabEnv rhoE rhoY rhoZ) u := by
        intro rhoE rhoY hds
        cases t with | mk ft atargs => cases u with | mk fu auargs =>
          simp only at hsym hall hds; subst hsym; simp only [Fin.cast_refl, id_eq] at hall
          unfold evalFlatApp; apply congrArg (M.interp ft); funext i
          cases hall i with
          | inl heq => exact congrArg (tabEnv rhoE rhoY rhoZ) heq
          | inr hfree =>
            by_cases heqi : atargs i = auargs i
            . exact congrArg (tabEnv rhoE rhoY rhoZ) heqi
            . have hta := (yzToTab_tabToYZDef hfree.1).symm
              have hub := (yzToTab_tabToYZDef hfree.2).symm
              have hmem := (mem_diffSet_iff (FlatApp.mk ft atargs) (FlatApp.mk ft auargs) _ _).mpr
                (Exists.intro rfl (Exists.intro i
                  (And.intro (fun h => heqi (by rw [hta, hub, h])) (And.intro hta hub))))
              have heq_yz := hds _ hmem
              change tabEnv rhoE rhoY rhoZ (atargs i) = tabEnv rhoE rhoY rhoZ (auargs i)
              rw [hta, hub, tabEnv_yzToTab, tabEnv_yzToTab]; exact heq_yz
      unfold split4Children; constructor
      . intro hs; cases hs.2 with | intro rhoY hY => cases hY.2.2 with | intro rhoE hE =>
          by_cases hall_eq : forall p, Membership.mem (diffSet t u) p ->
              Sum.elim rhoY rhoZ p.1 = Sum.elim rhoY rhoZ p.2
          . refine Exists.intro _ (And.intro (List.mem_cons_self ..)
              (And.intro hcl (Exists.intro rhoY (And.intro hY.1 (And.intro ?_ (Exists.intro rhoE ?_))))))
            . intro l hl; cases List.mem_append.mp hl with
              | inr hphi => exact hY.2.1 l hphi
              | inl hm => rw [List.mem_map] at hm; cases hm with | intro p hp => rw [<- hp.2]; exact hall_eq p hp.1
            . intro l hl; cases List.mem_cons.mp hl with
              | inl heq =>
                rw [heq]
                have ha : evalFlatApp M (tabEnv rhoE rhoY rhoZ) t = tabEnv rhoE rhoY rhoZ a :=
                  hE (.appEq t a) (by rw [hpsi]; simp)
                have hb : evalFlatApp M (tabEnv rhoE rhoY rhoZ) u = tabEnv rhoE rhoY rhoZ b :=
                  hE (.appEq u b) (by rw [hpsi]; simp)
                exact ha.symm.trans ((harg_eq rhoE rhoY hall_eq).trans hb)
              | inr hr =>
                apply hE l; rw [hpsi]; simp only [List.mem_append, List.mem_cons, or_assoc] at hr |-
                cases hr with
                | inl h1 => exact Or.inl h1
                | inr h23 => cases h23 with
                  | inl hta => exact Or.inr (Or.inl hta)
                  | inr h23' => cases h23' with
                    | inl h2 => exact Or.inr (Or.inr (Or.inl h2))
                    | inr h3 => exact Or.inr (Or.inr (Or.inr (Or.inr h3)))
          . have hne_p : Exists fun p => Membership.mem (diffSet t u) p /\
                Not (Sum.elim rhoY rhoZ p.1 = Sum.elim rhoY rhoZ p.2) :=
              Classical.byContradiction (fun hno => hall_eq (fun p hp =>
                Classical.byContradiction (fun h => hno (Exists.intro p (And.intro hp h)))))
            cases hne_p with | intro p hp =>
              refine Exists.intro { s with phi := .varNeq p.1 p.2 :: s.phi }
                (And.intro (List.mem_cons_of_mem _ (List.mem_map_of_mem hp.1))
                  (And.intro hcl (Exists.intro rhoY (And.intro hY.1 (And.intro (fun l hl =>
                    match List.mem_cons.mp hl with
                    | Or.inl heq => by rw [heq]; exact hp.2 | Or.inr hr => hY.2.1 l hr)
                    (Exists.intro rhoE hE))))))
      . intro hc; cases hc with | intro c hcs => cases List.mem_cons.mp hcs.1 with
        | inl h40 =>
          rw [h40] at hcs; cases hcs.2.2 with | intro rhoY hY => cases hY.2.2 with | intro rhoE hE =>
            have hds_eq : forall p, Membership.mem (diffSet t u) p ->
                Sum.elim rhoY rhoZ p.1 = Sum.elim rhoY rhoZ p.2 :=
              fun p hp => hY.2.1 (.varEq p.1 p.2) (List.mem_append_left _ (List.mem_map_of_mem hp))
            refine And.intro hcl (Exists.intro rhoY (And.intro hY.1
              (And.intro (fun l hl => hY.2.1 l (List.mem_append_right _ hl)) (Exists.intro rhoE (fun l hl => ?_)))))
            rw [hpsi] at hl; simp only [List.mem_append, List.mem_cons, or_assoc] at hl
            cases hl with
            | inl h1 => exact hE l (by simp only [List.mem_append, List.mem_cons, or_assoc]; exact Or.inr (Or.inl h1))
            | inr h234 => cases h234 with
              | inl hta =>
                exact hE l (by simp only [List.mem_append, List.mem_cons, or_assoc]; exact Or.inr (Or.inr (Or.inl hta)))
              | inr h34 => cases h34 with
                | inl h2 =>
                  exact hE l (by
                    simp only [List.mem_append, List.mem_cons, or_assoc]; exact Or.inr (Or.inr (Or.inr (Or.inl h2))))
                | inr h4 => cases h4 with
                  | inr h3 =>
                    exact hE l (by
                      simp only [List.mem_append, List.mem_cons, or_assoc]; exact Or.inr (Or.inr (Or.inr (Or.inr h3))))
                  | inl hub =>
                    rw [hub]
                    have hab : tabEnv rhoE rhoY rhoZ a = tabEnv rhoE rhoY rhoZ b :=
                      hE (.varEq a b) (List.mem_cons_self ..)
                    have ha : evalFlatApp M (tabEnv rhoE rhoY rhoZ) t = tabEnv rhoE rhoY rhoZ a :=
                      hE (.appEq t a) (by simp)
                    exact (harg_eq rhoE rhoY hds_eq).symm.trans (ha.trans hab)
        | inr h41 =>
          rw [List.mem_map] at h41; cases h41 with | intro p hp =>
            rw [<- hp.2] at hcs; cases hcs.2.2 with | intro rhoY hY =>
              exact And.intro hcl (Exists.intro rhoY (And.intro hY.1
                (And.intro (fun l hl => hY.2.1 l (List.mem_cons_of_mem _ hl)) hY.2.2)))

/-! ## Section 3: Repaired `O(n^2)` Termination (Prop. 3.1, Rem. 3.3) & Unary Tractability (Rem. 3.4) -/

/-- Repaired first counter `c_1(s) = |Psi| + #func_atoms(Psi)`. -/
def tabC1 {sig : Sig} {Z : Type} (s : TabState sig Z) : Nat :=
  s.psi.length + funcAtomCount s.psi

/-- Repaired second counter `c_2(V_0, s)`: count of missing unordered disequalities in `Phi`
over the fixed `e`-free pool `V_0`. -/
def tabC2 {sig : Sig} {Z : Type} [DecidableEq Z] (V0 : List (Sum Nat Z)) (s : TabState sig Z) : Nat :=
  (allUnorderedPairs V0).countP (fun p => !hasDiseq s.phi p.1 p.2)

/-- Repaired combined termination measure `tabMeasure V_0 s`. -/
def tabMeasure {sig : Sig} {Z : Type} [DecidableEq Z] (V0 : List (Sum Nat Z))
    (s : TabState sig Z) : Nat :=
  if s.closed then 0 else 1 + tabC1 s + tabC2 V0 s

/-- Growing `Phi` never increases `tabC2`. -/
theorem tabC2_le_of_subset {sig : Sig} {Z : Type} [DecidableEq Z] (V0 : List (Sum Nat Z))
    (s1 s2 : TabState sig Z) (hsub : forall l, Membership.mem s1.phi l -> Membership.mem s2.phi l) :
    tabC2 V0 s2 <= tabC2 V0 s1 := by
  apply countP_le_of_imp; intro p _ hp2
  cases hd1 : hasDiseq s1.phi p.1 p.2 with
  | false => rfl
  | true =>
    have hd2 : hasDiseq s2.phi p.1 p.2 = true :=
      (hasDiseq_eq_true_iff _ _ _).mpr (((hasDiseq_eq_true_iff _ _ _).mp hd1).imp (hsub _) (hsub _))
    rw [hd2] at hp2; cases hp2

/-- Every high-priority rule `(1)-(3)` strictly decreases `if s.closed then 0 else 1 + tabC1 s`
and never increases `tabC2`. -/
theorem tabHighStep_c1_lt {sig : Sig} {Z : Type} [DecidableEq Z] (V0 : List (Sum Nat Z))
    {s s' : TabState sig Z} (hstep : TabHighStep s s') :
    (if s'.closed then 0 else 1 + tabC1 s') < (if s.closed then 0 else 1 + tabC1 s) /\
    (s'.closed = false -> tabC2 V0 s' <= tabC2 V0 s) := by
  cases hstep with
  | rule1_0b hcl _ => simp [hcl]; omega
  | rule1_0a _ _ _ hcl hpsi =>
    simp only [hcl, Bool.false_eq_true, ite_false, tabC1, hpsi, List.length_append, List.length_cons,
      funcAtomCount_append, funcAtomCount]; exact And.intro (by omega) (fun _ => Nat.le_refl _)
  | rule1_i _ _ _ _ _ _ hcl hpsi =>
    simp only [hcl, Bool.false_eq_true, ite_false, tabC1, hpsi, List.length_append, List.length_cons,
      funcAtomCount_append, funcAtomCount]; exact And.intro (by omega) (fun _ => Nat.le_refl _)
  | rule1_ii _ _ lit _ _ hcl _ hpsi _ =>
    simp only [hcl, Bool.false_eq_true, ite_false, tabC1, hpsi, renameEInPsi, List.length_map,
      funcAtomCount_mapVar, List.length_append, List.length_cons, funcAtomCount_append]
    exact And.intro (by cases lit <;> simp [funcAtomCount] <;> omega) (fun _ => Nat.le_refl _)
  | rule2 _ _ lit _ _ hcl hpsi _ =>
    simp only [hcl, Bool.false_eq_true, ite_false, tabC1, hpsi, renameEInPsi, List.length_map,
      funcAtomCount_mapVar, List.length_append, List.length_cons, funcAtomCount_append]
    exact And.intro (by cases lit <;> simp [funcAtomCount] <;> omega) (fun _ => Nat.le_refl _)
  | rule3 _ _ lit _ hcl hpsi _ =>
    simp only [hcl, Bool.false_eq_true, ite_false, tabC1, hpsi, List.length_append, List.length_cons,
      funcAtomCount_append]
    refine And.intro (by cases lit <;> simp [funcAtomCount] <;> omega)
      (fun _ => tabC2_le_of_subset V0 s _ (fun _ hl => List.mem_cons_of_mem _ hl))

/-- **Proposition 3.1 (Repaired Termination Measure Strict Decrease):**
Every priority-respecting tableaux transition `TabBranchStep s cs` strictly decreases
`tabMeasure (fixedEFreePool zPool nE)` on every child branch. -/
theorem prop3_1_tabStep_measure_lt {sig : Sig} {Z : Type} [DecidableEq Z]
    {zPool : List Z} {nE : Nat} {s : TabState sig Z} {cs : List (TabState sig Z)}
    (hwf : TabWF zPool nE s) (hstep : TabBranchStep s cs) :
    forall c, Membership.mem cs c ->
      tabMeasure (fixedEFreePool zPool nE) c < tabMeasure (fixedEFreePool zPool nE) s := by
  let V0 := fixedEFreePool zPool nE
  cases hstep with
  | @high s' hh =>
    intro c hc; simp only [List.mem_singleton] at hc; rw [hc]
    have h1 := tabHighStep_c1_lt V0 hh; change tabMeasure V0 s' < tabMeasure V0 s; unfold tabMeasure
    cases hc' : s'.closed with
    | true => cases hs' : s.closed with
      | true => rw [hc', hs'] at h1; exact False.elim (Nat.lt_irrefl 0 h1.1)
      | false => simp; omega
    | false => cases hs' : s.closed with
      | true => rw [hc', hs'] at h1; simp at h1
      | false =>
        simp only [Bool.false_eq_true, ite_false]; have hc2 := h1.2 hc'
        rw [hc', hs'] at h1; simp only [Bool.false_eq_true, ite_false] at h1; omega
  | split4 p1 p2 p3 t u a b hcl _ hpsi _ _ hno =>
    have hm1 : Membership.mem s.psi (.appEq t a) := by rw [hpsi]; simp
    have hm2 : Membership.mem s.psi (.appEq u b) := by rw [hpsi]; simp
    intro c hc; unfold split4Children at hc; cases List.mem_cons.mp hc with
    | inl h40 =>
      rw [h40]
      let s40 : TabState sig Z :=
        { s with phi := (diffSet t u).map (fun p => .varEq p.1 p.2) ++ s.phi,
                 psi := .varEq a b :: (p1 ++ .appEq t a :: p2 ++ p3) }
      have hc2 : tabC2 V0 s40 <= tabC2 V0 s :=
        tabC2_le_of_subset V0 s s40 (fun _ hl => List.mem_append_right _ hl)
      have hc1_lt : tabC1 s40 < tabC1 s := by
        simp only [s40, tabC1, hpsi, List.length_cons, List.length_append,
          funcAtomCount, funcAtomCount_append]; omega
      change tabMeasure V0 s40 < tabMeasure V0 s; unfold tabMeasure
      simp only [show s40.closed = false from hcl, hcl, Bool.false_eq_true, ite_false]; omega
    | inr h41 =>
      rw [List.mem_map] at h41; cases h41 with | intro p hp =>
        rw [<- hp.2]
        have hinfo : Not (p.1 = p.2) /\ Membership.mem V0 p.1 /\ Membership.mem V0 p.2 := by
          cases (mem_diffSet_iff t u p.1 p.2).mp hp.1 with | intro hsym hi => cases hi with | intro i hi =>
            have hb : s.nextY <= nE := by have := hwf.e_budget; omega
            have hv1 := (validTabVar_yzToTab zPool s.nextY p.1).mp (hwf.psi_vars _ hm1 (yzToTab p.1)
              (by simp only [FlatLit.varList, List.mem_cons, mem_finToList]; exact Or.inr (Exists.intro i hi.2.1)))
            have hv2 := (validTabVar_yzToTab zPool s.nextY p.2).mp (hwf.psi_vars _ hm2 (yzToTab p.2)
              (by simp only [FlatLit.varList, List.mem_cons, mem_finToList]
                  exact Or.inr (Exists.intro (Fin.cast (congrArg sig.arity hsym) i) hi.2.2)))
            exact And.intro hi.1 (And.intro ((mem_fixedEFreePool_iff zPool nE p.1).mpr
              ((validVar_mono zPool hb).1 p.1 hv1)) ((mem_fixedEFreePool_iff zPool nE p.2).mpr
              ((validVar_mono zPool hb).1 p.2 hv2)))
        have hno_p := hno p hp.1
        have hno_sym : hasDiseq s.phi p.2 p.1 = false := by
          cases hd : hasDiseq s.phi p.2 p.1 with
          | false => rfl
          | true =>
            have h2 := (hasDiseq_eq_true_iff s.phi p.1 p.2).mpr ((hasDiseq_eq_true_iff s.phi p.2 p.1).mp hd).symm
            rw [h2] at hno_p; cases hno_p
        let s41 : TabState sig Z := { s with phi := .varNeq p.1 p.2 :: s.phi }
        have hc1_eq : tabC1 s41 = tabC1 s := rfl
        have hc2_lt : tabC2 V0 s41 < tabC2 V0 s := by
          apply countP_lt_of_imp_strict
          . intro q _ hq2; cases hq1 : hasDiseq s.phi q.1 q.2 with
            | false => rfl
            | true =>
              have hq2' : hasDiseq (.varNeq p.1 p.2 :: s.phi) q.1 q.2 = true :=
                (hasDiseq_eq_true_iff _ _ _).mpr (((hasDiseq_eq_true_iff _ _ _).mp hq1).imp
                  (List.mem_cons_of_mem _) (List.mem_cons_of_mem _))
              rw [hq2'] at hq2; cases hq2
          . cases mem_allUnorderedPairs_of_ne V0 hinfo.2.1 hinfo.2.2 hinfo.1 with
            | inl hpair =>
              exact Exists.intro (p.1, p.2) (And.intro hpair (And.intro
                (by simp [s41, (hasDiseq_eq_true_iff _ p.1 p.2).mpr (Or.inl (List.mem_cons_self ..))])
                (by simp [hno_p])))
            | inr hpair =>
              exact Exists.intro (p.2, p.1) (And.intro hpair (And.intro
                (by simp [s41, (hasDiseq_eq_true_iff _ p.2 p.1).mpr (Or.inr (List.mem_cons_self ..))])
                (by simp [hno_sym])))
        change tabMeasure V0 s41 < tabMeasure V0 s; unfold tabMeasure
        simp only [show s41.closed = false from hcl, hcl, Bool.false_eq_true, ite_false]; omega

/-- A single branch derivation of length `k` under `TabBranchStep`. -/
inductive TabBranchPath {sig : Sig} {Z : Type} [DecidableEq Z] :
    Nat -> TabState sig Z -> TabState sig Z -> Prop where
  -- Zero-step path.
  | nil (s : TabState sig Z) : TabBranchPath 0 s s
  -- One branch step choosing child `c` in `cs` followed by `k` steps.
  | cons {k : Nat} {s c sEnd : TabState sig Z} {cs : List (TabState sig Z)} :
      TabBranchStep s cs -> Membership.mem cs c -> TabBranchPath k c sEnd ->
      TabBranchPath (k + 1) s sEnd

/-- **Remark 3.3 (Exact Quadratic Per-Branch Step Bound):**
Every branch derivation starting from `s0` satisfying `TabWF zPool nE s0` has length at most
`1 + 2 * |Psi_0| + N_0 * (N_0 - 1) / 2`, where `N_0 = nE + |zPool|`. -/
theorem rem3_3_branch_step_bound {sig : Sig} {Z : Type} [DecidableEq Z]
    {zPool : List Z} {nE : Nat} {k : Nat} {s0 sEnd : TabState sig Z}
    (hwf : TabWF zPool nE s0) (hpath : TabBranchPath k s0 sEnd) :
    k <= 1 + 2 * s0.psi.length + (nE + zPool.length) * (nE + zPool.length - 1) / 2 := by
  have hgen : forall {m : Nat} {s t : TabState sig Z}, TabWF zPool nE s -> TabBranchPath m s t ->
      m + tabMeasure (fixedEFreePool zPool nE) t <= tabMeasure (fixedEFreePool zPool nE) s := by
    intro m s t hw hp; induction hp with
    | nil _ => omega
    | cons hst hmem _ ih =>
      have hlt := prop3_1_tabStep_measure_lt hw hst _ hmem
      have hrec := ih (tabBranchStep_preserves_wf hw hst _ hmem); omega
  have h1 := hgen hwf hpath; have hfc := funcAtomCount_le_length s0.psi
  have hc2 : tabC2 (fixedEFreePool zPool nE) s0 <= (nE + zPool.length) * (nE + zPool.length - 1) / 2 := by
    have hle := List.countP_le_length (l := allUnorderedPairs (fixedEFreePool zPool nE))
      (p := fun p => !hasDiseq s0.phi p.1 p.2)
    rwa [allUnorderedPairs_length, fixedEFreePool_length] at hle
  unfold tabMeasure tabC1 at h1
  cases hs0 : s0.closed with
  | true => rw [hs0] at h1; simp at h1; omega
  | false => rw [hs0] at h1; simp only [Bool.false_eq_true, ite_false] at h1; omega

/-- A functional signature is unary (plus constants) iff every function symbol has arity `<= 1`. -/
def IsUnarySig (sig : Sig) : Prop :=
  forall f : sig.Sym, sig.arity f <= 1

/-- In an open state with `Not (HasHighStep s)`, every `.appEq fa rhs` in `Psi` has an `e`-argument. -/
theorem no_highStep_app_has_e {sig : Sig} {Z : Type} {s : TabState sig Z}
    (hcl : s.closed = false) (hnoHigh : Not (HasHighStep s))
    (pre post : List (FlatLit sig (TabVar Z))) (fa : FlatApp sig (TabVar Z)) (rhs : TabVar Z)
    (hpsi : s.psi = pre ++ .appEq fa rhs :: post) :
    Exists fun i : Fin (sig.arity fa.sym) => Exists fun k : Nat => fa.args i = .e k := by
  cases hef : isEFreeApp fa with
  | false => exact exists_e_of_isEFreeApp_false hef
  | true =>
    exfalso; cases hr : rhs with
    | e k =>
      rw [hr] at hpsi
      exact hnoHigh (Exists.intro _ (TabHighStep.rule2 s pre post _ k (.app (fa.mapVar tabToYZDef)) hcl hpsi
        (by simp [matchRule2, flatAppToYZ, hef])))
    | y j =>
      rw [hr] at hpsi
      exact hnoHigh (Exists.intro _ (TabHighStep.rule3 s pre post _ (.appEq (fa.mapVar tabToYZDef) (.inl j))
        hcl hpsi (by simp [flatLitToYZ, flatAppToYZ, hef, tabToYZ])))
    | z zv =>
      rw [hr] at hpsi
      exact hnoHigh (Exists.intro _ (TabHighStep.rule3 s pre post _ (.appEq (fa.mapVar tabToYZDef) (.inr zv))
        hcl hpsi (by simp [flatLitToYZ, flatAppToYZ, hef, tabToYZ])))

/-- **Remark 3.4 (Unary Zero-Split Tractability):**
Over any unary signature `IsUnarySig sig`, Splitting Rule `(4)` never fires: every
`TabBranchStep` is a singleton high-priority step `(1)-(3)`. -/
theorem rem3_4_unary_no_split {sig : Sig} {Z : Type} [DecidableEq Z]
    (hunary : IsUnarySig sig) {s : TabState sig Z} {cs : List (TabState sig Z)}
    (hstep : TabBranchStep s cs) :
    Exists fun s' => cs = [s'] /\ TabHighStep s s' := by
  cases hstep with
  | high hh => exact Exists.intro _ (And.intro rfl hh)
  | split4 p1 p2 p3 t u a b hcl hnoHigh hpsi hcomp _ _ =>
    exfalso
    cases no_highStep_app_has_e hcl hnoHigh p1 (p2 ++ .appEq u b :: p3) t a
        (by simpa [List.append_assoc] using hpsi) with
    | intro i1 hi1 => cases hi1 with | intro k1 hk1 =>
      cases (compatible_eq_true_iff t u).mp hcomp with | intro hsym hall =>
        have htu : t = u := by
          cases t with | mk ft _ => cases u with | mk fu _ =>
            simp only at hsym hall hk1 i1; subst hsym; congr; funext i
            have har : sig.arity ft <= 1 := hunary ft
            have hieq : i = i1 := Fin.ext (by omega)
            rw [hieq]; cases hall i1 with | inl heq => exact heq | inr hfree => rw [hk1] at hfree; cases hfree.1
        rw [htu] at hpsi
        exact hnoHigh (Exists.intro _ (TabHighStep.rule1_i s p1 p2 p3 u a b hcl hpsi))

/-- Linear step bound `<= 1 + 2 * |Psi_0|` for every branch over a unary signature (Remark 3.4). -/
theorem rem3_4_unary_linear_bound {sig : Sig} {Z : Type} [DecidableEq Z]
    (hunary : IsUnarySig sig) {k : Nat} {s0 sEnd : TabState sig Z}
    (hpath : TabBranchPath k s0 sEnd) :
    k <= 1 + 2 * s0.psi.length := by
  have hgen : forall {m : Nat} {s t : TabState sig Z}, TabBranchPath m s t ->
      m + (if t.closed then 0 else 1 + tabC1 t) <= (if s.closed then 0 else 1 + tabC1 s) := by
    intro m s t hp; induction hp with
    | nil _ => omega
    | cons hst hmem _ ih =>
      cases rem3_4_unary_no_split hunary hst with | intro s' hs' =>
        rw [hs'.1, List.mem_singleton] at hmem; rw [hmem] at ih
        have hlt := (tabHighStep_c1_lt (V0 := []) hs'.2).1; omega
  have h1 := hgen hpath; have hfc := funcAtomCount_le_length s0.psi; unfold tabC1 at h1
  cases hs0 : s0.closed with
  | true => rw [hs0] at h1; simp at h1; omega
  | false => rw [hs0] at h1; simp only [Bool.false_eq_true, ite_false] at h1; omega

/-! ## Section 4: Remark 3.2, Theorem 5.1, Computable Tableaux UI, and Lemma 5.1 (=>) -/

/-- Split a list at any member `x`. -/
theorem exists_split_of_mem {alpha : Type} {l : List alpha} {x : alpha}
    (h : Membership.mem l x) : Exists fun pre => Exists fun post => l = pre ++ x :: post := by
  induction l with
  | nil => cases h
  | cons a rest ih => cases List.mem_cons.mp h with
    | inl heq => rw [heq]; exact Exists.intro [] (Exists.intro rest rfl)
    | inr hr => cases ih hr with | intro pre hp => cases hp with | intro post hpost =>
        exact Exists.intro (a :: pre) (Exists.intro post (by simp [hpost]))

/-- Any two distinct members of a list appear in one of the two ordered splits. -/
theorem exists_pair_split_of_ne {alpha : Type} {l : List alpha} {x y : alpha}
    (hx : Membership.mem l x) (hy : Membership.mem l y) (hne : Not (x = y)) :
    (Exists fun p1 => Exists fun p2 => Exists fun p3 => l = p1 ++ x :: p2 ++ y :: p3) \/
    (Exists fun p1 => Exists fun p2 => Exists fun p3 => l = p1 ++ y :: p2 ++ x :: p3) := by
  induction l with
  | nil => cases hx
  | cons a rest ih => cases List.mem_cons.mp hx with
    | inl hxa => cases List.mem_cons.mp hy with
      | inl hya => exact False.elim (hne (hxa.trans hya.symm))
      | inr hyr => cases exists_split_of_mem hyr with | intro p2 hp2 => cases hp2 with | intro p3 hr =>
          rw [hxa, hr]; exact Or.inl (Exists.intro [] (Exists.intro p2 (Exists.intro p3 rfl)))
    | inr hxr => cases List.mem_cons.mp hy with
      | inl hya => cases exists_split_of_mem hxr with | intro p2 hp2 => cases hp2 with | intro p3 hr =>
          rw [hya, hr]; exact Or.inr (Exists.intro [] (Exists.intro p2 (Exists.intro p3 rfl)))
      | inr hyr => exact match ih hxr hyr with
        | Or.inl (Exists.intro p1 (Exists.intro p2 (Exists.intro p3 heq))) =>
          Or.inl (Exists.intro (a :: p1) (Exists.intro p2 (Exists.intro p3 (by simp [heq]))))
        | Or.inr (Exists.intro p1 (Exists.intro p2 (Exists.intro p3 heq))) =>
          Or.inr (Exists.intro (a :: p1) (Exists.intro p2 (Exists.intro p3 (by simp [heq]))))

/-- **Remark 3.2 (Terminal State Characterization):**
In any open terminal state `s`: (1) `Psi` contains no `.varEq`; (2) every `.varNeq a b` in `Psi`
has `a != b` and at least one `e`-variable; (3) every `.appEq t a` in `Psi` has at least one
`e`-variable argument; (4) any two occurrences `.appEq t a` and `.appEq u b` in `Psi` satisfy
`t != u`, and if compatible, some pair in `diffSet t u` already has `hasDiseq s.phi = true`. -/
theorem rem3_2_terminal_char {sig : Sig} {Z : Type} [DecidableEq Z]
    {s : TabState sig Z} (hcl : s.closed = false) (hterm : IsTerminal s) :
    (forall a b, Not (Membership.mem s.psi (.varEq a b))) /\
    (forall a b, Membership.mem s.psi (.varNeq a b) ->
      Not (a = b) /\ (isEFreeVar a = false \/ isEFreeVar b = false)) /\
    (forall t a, Membership.mem s.psi (.appEq t a) ->
      Exists fun i : Fin (sig.arity t.sym) => Exists fun k : Nat => t.args i = .e k) /\
    (forall (p1 p2 p3 : List (FlatLit sig (TabVar Z)))
      (t u : FlatApp sig (TabVar Z)) (a b : TabVar Z),
      s.psi = p1 ++ .appEq t a :: p2 ++ .appEq u b :: p3 ->
      Not (t = u) /\
      (compatible t u = true ->
        Exists fun p => Membership.mem (diffSet t u) p /\ hasDiseq s.phi p.1 p.2 = true)) := by
  have hnoHigh : Not (HasHighStep s) := fun h =>
    match h with | Exists.intro s' hs' => hterm (Exists.intro [s'] (TabBranchStep.high hs'))
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . intro a b hmem
    cases exists_split_of_mem hmem with | intro pre hp => cases hp with | intro post hpsi =>
      by_cases hab : a = b
      . rw [hab] at hpsi; exact hnoHigh (Exists.intro _ (TabHighStep.rule1_0a s pre post b hcl hpsi))
      . cases ha : a with
        | e i => cases hb : b with
          | e j =>
            have hne : Not (i = j) := fun h => hab (by rw [ha, hb, h])
            rw [ha, hb] at hpsi; cases Nat.lt_or_gt_of_ne hne with
            | inl hij =>
              exact hnoHigh (Exists.intro _ (TabHighStep.rule1_ii s pre post _ j i hcl hij hpsi (Or.inr rfl)))
            | inr hji =>
              exact hnoHigh (Exists.intro _ (TabHighStep.rule1_ii s pre post _ i j hcl hji hpsi (Or.inl rfl)))
          | y j =>
            rw [ha, hb] at hpsi
            exact hnoHigh (Exists.intro _ (TabHighStep.rule2 s pre post _ i (.var (.inl j)) hcl hpsi rfl))
          | z zv =>
            rw [ha, hb] at hpsi
            exact hnoHigh (Exists.intro _ (TabHighStep.rule2 s pre post _ i (.var (.inr zv)) hcl hpsi rfl))
        | y j => cases hb : b with
          | e i =>
            rw [ha, hb] at hpsi
            exact hnoHigh (Exists.intro _ (TabHighStep.rule2 s pre post _ i (.var (.inl j)) hcl hpsi rfl))
          | y j' =>
            rw [ha, hb] at hpsi
            exact hnoHigh (Exists.intro _ (TabHighStep.rule3 s pre post _ (.varEq (.inl j) (.inl j')) hcl hpsi rfl))
          | z zv =>
            rw [ha, hb] at hpsi
            exact hnoHigh (Exists.intro _ (TabHighStep.rule3 s pre post _ (.varEq (.inl j) (.inr zv)) hcl hpsi rfl))
        | z zv => cases hb : b with
          | e i =>
            rw [ha, hb] at hpsi
            exact hnoHigh (Exists.intro _ (TabHighStep.rule2 s pre post _ i (.var (.inr zv)) hcl hpsi rfl))
          | y j =>
            rw [ha, hb] at hpsi
            exact hnoHigh (Exists.intro _ (TabHighStep.rule3 s pre post _ (.varEq (.inr zv) (.inl j)) hcl hpsi rfl))
          | z zv' =>
            rw [ha, hb] at hpsi
            exact hnoHigh (Exists.intro _ (TabHighStep.rule3 s pre post _ (.varEq (.inr zv) (.inr zv')) hcl hpsi rfl))
  . intro a b hmem
    refine And.intro (fun hab => by
      rw [hab] at hmem
      exact hnoHigh (Exists.intro _ (TabHighStep.rule1_0b s hcl (Or.inl (Exists.intro b hmem))))) ?_
    cases ha : a with
    | e _ => exact Or.inl rfl
    | y j => cases hb : b with
      | e _ => exact Or.inr rfl
      | y j' =>
        rw [ha, hb] at hmem
        exact match exists_split_of_mem hmem with
          | Exists.intro pre (Exists.intro post hpsi) =>
            False.elim (hnoHigh (Exists.intro _
              (TabHighStep.rule3 s pre post _ (.varNeq (.inl j) (.inl j')) hcl hpsi rfl)))
      | z zv =>
        rw [ha, hb] at hmem
        exact match exists_split_of_mem hmem with
          | Exists.intro pre (Exists.intro post hpsi) =>
            False.elim (hnoHigh (Exists.intro _
              (TabHighStep.rule3 s pre post _ (.varNeq (.inl j) (.inr zv)) hcl hpsi rfl)))
    | z zv => cases hb : b with
      | e _ => exact Or.inr rfl
      | y j =>
        rw [ha, hb] at hmem
        exact match exists_split_of_mem hmem with
          | Exists.intro pre (Exists.intro post hpsi) =>
            False.elim (hnoHigh (Exists.intro _
              (TabHighStep.rule3 s pre post _ (.varNeq (.inr zv) (.inl j)) hcl hpsi rfl)))
      | z zv' =>
        rw [ha, hb] at hmem
        exact match exists_split_of_mem hmem with
          | Exists.intro pre (Exists.intro post hpsi) =>
            False.elim (hnoHigh (Exists.intro _
              (TabHighStep.rule3 s pre post _ (.varNeq (.inr zv) (.inr zv')) hcl hpsi rfl)))
  . intro t a hmem
    exact match exists_split_of_mem hmem with
      | Exists.intro pre (Exists.intro post hpsi) => no_highStep_app_has_e hcl hnoHigh pre post t a hpsi
  . intro p1 p2 p3 t u a b hpsi
    have htu : Not (t = u) := fun heq => by
      rw [heq] at hpsi; exact hnoHigh (Exists.intro _ (TabHighStep.rule1_i s p1 p2 p3 u a b hcl hpsi))
    refine And.intro htu (fun hcomp => Classical.byContradiction (fun hno => ?_))
    have hall_false : forall p, Membership.mem (diffSet t u) p -> hasDiseq s.phi p.1 p.2 = false := fun p hp => by
      cases hd : hasDiseq s.phi p.1 p.2 with
      | false => rfl
      | true => exact False.elim (hno (Exists.intro p (And.intro hp hd)))
    have hds_ne : Not (diffSet t u = []) := fun hem =>
      match diffSet_nonempty_of_compatible_ne hcomp htu with | Exists.intro _ hp => by rw [hem] at hp; cases hp
    exact hterm (Exists.intro _ (TabBranchStep.split4 s p1 p2 p3 t u a b hcl hnoHigh hpsi hcomp hds_ne hall_false))

/-- **Constructive Model Extension for a Terminal State (Core of Paper Theorem 5.1):**
Constructs `(N, mu)` directly via `FlatGRS` and `nfStruct_emb_of_diag` from Module 1. -/
theorem terminal_model_extension {sig : Sig} {Z : Type} [DecidableEq Z]
    {s : TabState sig Z} (hterm : IsTerminal s)
    (M : Struct sig) (rhoZ : Z -> M.Carrier) (hout : evalTabOutput M rhoZ s) :
    Exists fun N : Struct sig => Exists fun mu : Emb M N =>
      evalTabState N (fun z => mu.fn (rhoZ z)) s := by
  have hcl := hout.1
  cases hout.2 with | intro rhoY hY =>
    have hdagM := hY.1; have hphiM := hY.2; have hrem := rem3_2_terminal_char hcl hterm
    let normV : TabVar Z -> Sum M.Carrier Nat := fun v =>
      match v with | .e k => .inr k | .y j => .inl (rhoY j) | .z z => .inl (rhoZ z)
    let appRuleFn : (f : sig.Sym) -> (Fin (sig.arity f) -> Sum M.Carrier Nat) ->
        Option (Sum M.Carrier Nat) := fun f args =>
      letI := Classical.propDecidable
      if hm : Exists fun ms : Fin (sig.arity f) -> M.Carrier => args = fun i => .inl (ms i) then
        some (.inl (M.interp f (Classical.choose hm)))
      else if hp : Exists fun p : Prod (FlatApp sig (TabVar Z)) (TabVar Z) =>
          Membership.mem s.psi (.appEq p.1 p.2) /\
          Exists fun hsym : p.1.sym = f =>
            (fun i : Fin (sig.arity f) =>
              normV (p.1.args (Fin.cast (congrArg sig.arity hsym.symm) i))) = args then
        some (normV (Classical.choose hp).2)
      else none
    let G : FlatGRS sig (Sum M.Carrier Nat) := {
      constRank := fun _ => 0, constStep := fun _ => none
      constStep_dec := fun _ _ h => (by cases h), appStep := appRuleFn
    }
    have hdiagM : forall (f : sig.Sym) (ms : Fin (sig.arity f) -> M.Carrier),
        G.appStep f (fun i => .inl (ms i)) = some (.inl (M.interp f ms)) := by
      intro f ms; dsimp only [G, appRuleFn]
      have hex : Exists fun ms' : Fin (sig.arity f) -> M.Carrier =>
          (fun i => (Sum.inl (ms i) : Sum M.Carrier Nat)) = (fun i => Sum.inl (ms' i)) :=
        Exists.intro ms rfl
      simp only [hex, dite_true]
      rw [show Classical.choose hex = ms from
        funext (fun i => (Sum.inl.inj (congrFun (Classical.choose_spec hex) i)).symm)]
    let hC : Nonempty (Sum M.Carrier Nat) := M.nonempty.elim (fun m => Nonempty.intro (.inl m))
    let N := nfStruct G hC
    let mu : Emb M N := nfStruct_emb_of_diag M G (fun _ => rfl) hdiagM
    let rhoY' := fun j => mu.fn (rhoY j)
    let rhoE' := fun k => nfEnv G hC (.inr k)
    have htab_eq : forall v : TabVar Z,
        tabEnv rhoE' rhoY' (fun z => mu.fn (rhoZ z)) v = nfEnv G hC (normV v) :=
      fun v => by cases v <;> rfl
    have hfnYZ : (fun v : Sum Nat Z => mu.fn (Sum.elim rhoY rhoZ v)) =
        Sum.elim rhoY' (fun z => mu.fn (rhoZ z)) :=
      funext (fun v => by cases v <;> rfl)
    refine Exists.intro N (Exists.intro mu (And.intro hcl (Exists.intro rhoY'
      (And.intro ?_ (And.intro ?_ (Exists.intro rhoE' ?_))))))
    . intro d hd
      change mu.fn (rhoY d.yIdx) = evalFlatTerm N (Sum.elim rhoY' (fun z => mu.fn (rhoZ z))) d.rhs
      rw [hdagM d hd, evalFlatTerm_eq_evalTerm, evalFlatTerm_eq_evalTerm, emb_evalTerm mu, hfnYZ]
    . intro l hl
      have hlN := (emb_evalQF mu (Sum.elim rhoY rhoZ) l.toQF).mp ((evalFlatLit_eq_evalQF M _ l).mp (hphiM l hl))
      rw [hfnYZ] at hlN; exact (evalFlatLit_eq_evalQF N _ l).mpr hlN
    . intro l hl; cases l with
      | varEq a b => exact False.elim (hrem.1 a b hl)
      | varNeq a b =>
        have hnc := hrem.2.1 a b hl; simp only [evalFlatLit, htab_eq]; intro heq
        have hval := congrArg Subtype.val heq; simp only [nfEnv, nfConst_of_none G rfl] at hval
        have hnv : normV a = normV b := Term.var.inj hval
        cases ha : a with
        | e _ => cases hb : b with
          | e _ => rw [ha, hb] at hnv; exact hnc.1 (by rw [ha, hb, Sum.inr.inj hnv])
          | y _ => rw [ha, hb] at hnv; cases hnv | z _ => rw [ha, hb] at hnv; cases hnv
        | y _ => cases hb : b with
          | e _ => rw [ha, hb] at hnv; cases hnv
          | y _ => rw [ha, hb] at hnc; cases hnc.2 with | inl h => cases h | inr h => cases h
          | z _ => rw [ha, hb] at hnc; cases hnc.2 with | inl h => cases h | inr h => cases h
        | z _ => cases hb : b with
          | e _ => rw [ha, hb] at hnv; cases hnv
          | y _ => rw [ha, hb] at hnc; cases hnc.2 with | inl h => cases h | inr h => cases h
          | z _ => rw [ha, hb] at hnc; cases hnc.2 with | inl h => cases h | inr h => cases h
      | appEq t rhs =>
        have hnot_M : Not (Exists fun ms : Fin (sig.arity t.sym) -> M.Carrier =>
            (fun i => normV (t.args i)) = fun i => .inl (ms i)) := fun hm =>
          match hm, hrem.2.2.1 t rhs hl with
          | Exists.intro _ hms, Exists.intro i (Exists.intro _ hk) => by
            have hi' := congrFun hms i; rw [hk] at hi'; cases hi'
        have hex_p : Exists fun p : Prod (FlatApp sig (TabVar Z)) (TabVar Z) =>
            Membership.mem s.psi (.appEq p.1 p.2) /\
            Exists fun hsym : p.1.sym = t.sym =>
              (fun i : Fin (sig.arity t.sym) =>
                normV (p.1.args (Fin.cast (congrArg sig.arity hsym.symm) i))) = fun i => normV (t.args i) :=
          Exists.intro (t, rhs) (And.intro hl (Exists.intro rfl rfl))
        have hstep_val : G.appStep t.sym (fun i => normV (t.args i)) = some (normV rhs) := by
          dsimp only [G, appRuleFn]; simp only [hnot_M, dite_false, hex_p, dite_true]
          have hspec := Classical.choose_spec hex_p; let p := Classical.choose hex_p
          cases hspec.2 with | intro hsym hnorm_eq =>
            have hcontra : forall (u1 u2 : FlatApp sig (TabVar Z)) (r1 r2 : TabVar Z) (hs : u1.sym = u2.sym),
                (forall i, normV (u1.args i) = normV (u2.args (Fin.cast (congrArg sig.arity hs) i))) ->
                (Exists fun p1 => Exists fun p2 => Exists fun p3 =>
                  s.psi = p1 ++ .appEq u1 r1 :: p2 ++ .appEq u2 r2 :: p3) -> False := by
              intro u1 u2 r1 r2 hs hneq hsp
              cases hsp with | intro p1 hp1 => cases hp1 with | intro p2 hp2 => cases hp2 with | intro p3 hpsi =>
                have hpair := hrem.2.2.2 p1 p2 p3 u1 u2 r1 r2 hpsi
                have hcomp : compatible u1 u2 = true := (compatible_eq_true_iff u1 u2).mpr (Exists.intro hs (fun i => by
                  have hi := hneq i
                  cases h1a : u1.args i with
                  | e _ => rw [h1a] at hi; cases h2a : u2.args (Fin.cast (congrArg sig.arity hs) i) with
                    | e _ => rw [h2a] at hi; exact Or.inl (by rw [Sum.inr.inj hi])
                    | y _ => rw [h2a] at hi; cases hi | z _ => rw [h2a] at hi; cases hi
                  | y _ => cases h2a : u2.args (Fin.cast (congrArg sig.arity hs) i) with
                    | e _ => rw [h1a, h2a] at hi; cases hi
                    | y _ => exact Or.inr (And.intro rfl rfl) | z _ => exact Or.inr (And.intro rfl rfl)
                  | z _ => cases h2a : u2.args (Fin.cast (congrArg sig.arity hs) i) with
                    | e _ => rw [h1a, h2a] at hi; cases hi
                    | y _ => exact Or.inr (And.intro rfl rfl) | z _ => exact Or.inr (And.intro rfl rfl)))
                cases hpair.2 hcomp with | intro q hq =>
                  cases (mem_diffSet_iff u1 u2 q.1 q.2).mp hq.1 with | intro _ hq2 => cases hq2 with | intro j hj =>
                    have heq_j := hneq j; rw [hj.2.1, hj.2.2] at heq_j
                    have hnyz : forall w : Sum Nat Z, normV (yzToTab w) = .inl (Sum.elim rhoY rhoZ w) :=
                      fun w => by cases w <;> rfl
                    rw [hnyz q.1, hnyz q.2] at heq_j; have hqeq := Sum.inl.inj heq_j
                    cases (hasDiseq_eq_true_iff s.phi q.1 q.2).mp hq.2 with
                    | inl h1 => exact hphiM (.varNeq q.1 q.2) h1 hqeq
                    | inr h2 => exact hphiM (.varNeq q.2 q.1) h2 hqeq.symm
            have hlit_eq : FlatLit.appEq p.1 p.2 = FlatLit.appEq t rhs := Classical.byContradiction (fun hne =>
              match exists_pair_split_of_ne hspec.1 hl hne with
              | Or.inl h1 => hcontra p.1 t p.2 rhs hsym (fun i => by
                  simpa using congrFun hnorm_eq (Fin.cast (congrArg sig.arity hsym) i)) h1
              | Or.inr h2 => hcontra t p.1 rhs p.2 hsym.symm (fun i => (congrFun hnorm_eq i).symm) h2)
            have hp2 : p.2 = rhs := (FlatLit.appEq.inj hlit_eq).2
            exact congrArg (fun v => some (normV v)) hp2
        simp only [evalFlatLit, evalFlatApp, htab_eq]; apply Subtype.ext
        change nfTerm G (.app t.sym (fun i => (nfEnv G hC (normV (t.args i))).val)) =
          (nfEnv G hC (normV rhs)).val
        have hnf_args : (fun i => (nfEnv G hC (normV (t.args i))).val) = fun i => .var (normV (t.args i)) :=
          funext (fun i => by simp [nfEnv, nfConst_of_none G rfl])
        rw [hnf_args]; simp only [nfEnv, nfConst_of_none G rfl]
        have hnf1 : HasNormalForm (FlatRed G) (.app t.sym (fun i => .var (normV (t.args i)))) (.var (normV rhs)) :=
          And.intro (RedStar.single (FlatRed.appRule (fun _ => rfl) hstep_val))
            (by simpa [nfConst_of_none G rfl] using nfConst_isNF G (normV rhs))
        exact (un_implies_unr (confluent_implies_un (flatRed_confluent G)) _ _ _
          hnf1 (nfTerm_hasNormalForm G _)).symm

/-- Complete tableaux derivation tree rooted at `s` terminating in a list of terminal leaves. -/
inductive TabTree {sig : Sig} {Z : Type} [DecidableEq Z] :
    TabState sig Z -> List (TabState sig Z) -> Prop where
  -- Terminal leaf state.
  | leaf (s : TabState sig Z) : IsTerminal s -> TabTree s [s]
  -- Branching node with `TabBranchStep s cs` and subtrees yielding flattened leaf lists.
  | node {s : TabState sig Z} {cs : List (TabState sig Z)} {childLeaves : List (List (TabState sig Z))} :
      TabBranchStep s cs -> childLeaves.length = cs.length ->
      (forall (i : Nat) (h1 : i < cs.length) (h2 : i < childLeaves.length),
        TabTree (cs[i]'h1) (childLeaves[i]'h2)) ->
      TabTree s childLeaves.flatten

/-- Every leaf in a `TabTree` is terminal and well-formed, and the root is equivalent to the
disjunction of its leaves. -/
theorem tabTree_spec {sig : Sig} {Z : Type} [DecidableEq Z] {zPool : List Z} {nE : Nat}
    {s : TabState sig Z} {leaves : List (TabState sig Z)}
    (hwf : TabWF zPool nE s) (htree : TabTree s leaves) :
    (forall l, Membership.mem leaves l -> IsTerminal l /\ TabWF zPool nE l) /\
    (forall (M : Struct sig) (rhoZ : Z -> M.Carrier),
      evalTabState M rhoZ s <-> Exists fun l => Membership.mem leaves l /\ evalTabState M rhoZ l) := by
  induction htree with
  | leaf s hterm =>
    exact And.intro (fun l hl => by simp only [List.mem_singleton] at hl; rw [hl]; exact And.intro hterm hwf)
      (fun _ _ => by simp)
  | @node s cs childLeaves hstep hlen _ ih =>
    refine And.intro ?_ (fun M rhoZ => ?_)
    . intro l hl; rw [List.mem_flatten] at hl
      cases hl with | intro ls hls =>
        cases List.getElem_of_mem hls.1 with | intro i hi => cases hi with | intro hlt2 hget2 =>
          have hlt1 : i < cs.length := by omega
          exact (ih i hlt1 hlt2 (tabBranchStep_preserves_wf hwf hstep (cs[i]'hlt1) (List.getElem_mem hlt1))).1 l
            (by rw [hget2]; exact hls.2)
    . rw [tabBranchStep_equiv hwf hstep M rhoZ]; constructor
      . intro h; cases h with | intro c hc =>
          cases List.getElem_of_mem hc.1 with | intro i hi => cases hi with | intro hlt1 hget1 =>
          have hlt2 : i < childLeaves.length := by omega
          have hwc := tabBranchStep_preserves_wf hwf hstep (cs[i]'hlt1) (List.getElem_mem hlt1)
          cases ((ih i hlt1 hlt2 hwc).2 M rhoZ).mp (by rw [hget1]; exact hc.2) with | intro l hl =>
            exact Exists.intro l (And.intro (List.mem_flatten.mpr
              (Exists.intro (childLeaves[i]'hlt2) (And.intro (List.getElem_mem hlt2) hl.1))) hl.2)
      . intro h; cases h with | intro l hl =>
          rw [List.mem_flatten] at hl; cases hl.1 with | intro ls hls =>
            cases List.getElem_of_mem hls.1 with | intro i hi => cases hi with | intro hlt2 hget2 =>
              have hlt1 : i < cs.length := by omega
              have hwc := tabBranchStep_preserves_wf hwf hstep (cs[i]'hlt1) (List.getElem_mem hlt1)
              exact Exists.intro (cs[i]'hlt1) (And.intro (List.getElem_mem hlt1)
                (((ih i hlt1 hlt2 hwc).2 M rhoZ).mpr (Exists.intro l (And.intro (by rw [hget2]; exact hls.2) hl.2))))

/-- **Theorem 5.1 (Soundness & Completeness of Any Valid Tableaux Derivation Tree):**
For any complete `TabTree (initTabState lits) leaves`, any `QFForm sig Z` equivalent to the
disjunction of leaf outputs satisfies `HasCoverByExtensions` and is an EUF uniform interpolant. -/
theorem theorem5_1_any_tree {sig : Sig} {Z : Type} [DecidableEq Z]
    (lits : List (FlatLit sig (Sum Nat Z))) (leaves : List (TabState sig Z))
    (htree : TabTree (initTabState lits) leaves) (psi : QFForm sig Z)
    (hpsi : forall (M : Struct sig) (rhoZ : Z -> M.Carrier),
      evalQF M rhoZ psi <-> Exists fun l => Membership.mem leaves l /\ evalTabOutput M rhoZ l) :
    HasCoverByExtensions (flatListToQF lits) psi /\ IsEUFUniformInterpolant (flatListToQF lits) psi := by
  have hspec := tabTree_spec (initTabState_wf lits) htree
  have hcbe : HasCoverByExtensions (flatListToQF lits) psi := And.intro
    (fun M rhoE rhoZ hphi => by
      have hinit := (evalTabState_init lits M rhoZ).mpr (Exists.intro rhoE ((evalFlatList_eq_evalQF M _ lits).mpr hphi))
      cases (hspec.2 M rhoZ).mp hinit with | intro l hl =>
        exact (hpsi M rhoZ).mpr (Exists.intro l (And.intro hl.1 (And.intro hl.2.1
          (match hl.2.2 with | Exists.intro rhoY hY => Exists.intro rhoY (And.intro hY.1 hY.2.1))))))
    (fun M rhoZ hM => by
      cases (hpsi M rhoZ).mp hM with | intro l hl =>
        cases terminal_model_extension (hspec.1 l hl.1).1 M rhoZ hl.2 with | intro N hN =>
          cases hN with | intro mu hmu =>
          have hinitN := (hspec.2 N (fun z => mu.fn (rhoZ z))).mpr (Exists.intro l (And.intro hl.1 hmu))
          cases (evalTabState_init lits N (fun z => mu.fn (rhoZ z))).mp hinitN with | intro rhoE hfN =>
            exact Exists.intro N (Exists.intro mu (Exists.intro rhoE ((evalFlatList_eq_evalQF N _ lits).mp hfN))))
  exact And.intro hcbe (lemma5_1_cover_by_extensions_suff hcbe)

/-- Computable high-priority step finder for Rules `(1)-(3)`. -/
def findHighStep? {sig : Sig} {Z : Type} [DecidableEq Z] (s : TabState sig Z) : Option (TabState sig Z) :=
  if s.closed then none
  else if s.psi.any (fun l => match l with | .varNeq a b => decide (a = b) | _ => false) ||
          s.phi.any (fun l => match l with | .varNeq a b => decide (a = b) | _ => false) then
    some { s with phi := [], psi := [], closed := true }
  else match findSplit? (fun l => match l with | .varEq a b => decide (a = b) | _ => false) s.psi with
  | some (pre, _, post) => some { s with psi := pre ++ post }
  | none =>
    match findPairSplit? (fun l1 l2 => match l1, l2 with
        | .appEq t _, .appEq u _ => decide (t = u) | _, _ => false) s.psi with
    | some (p1, .appEq _ a, p2, .appEq t b, p3) =>
      some { s with psi := .varEq a b :: (p1 ++ p2 ++ .appEq t b :: p3) }
    | some _ => none
    | none =>
      match findSplit? (fun l => match l with | .varEq (.e i) (.e j) => decide (i != j) | _ => false) s.psi with
      | some (pre, .varEq (.e i) (.e j), post) =>
        if j < i then some { s with psi := renameEInPsi i (.e j) (pre ++ post) }
        else some { s with psi := renameEInPsi j (.e i) (pre ++ post) }
      | some _ => none
      | none =>
        match findSplit? (fun l => (matchRule2 l).isSome) s.psi with
        | some (pre, l, post) => match matchRule2 l with
          | some (i, rhs) => some {
              dag := s.dag ++ [DagEntry.mk s.nextY rhs], phi := s.phi
              psi := renameEInPsi i (.y s.nextY) (pre ++ post), closed := false, nextY := s.nextY + 1
            }
          | none => none
        | none =>
          match findSplit? (fun l => (flatLitToYZ l).isSome) s.psi with
          | some (pre, l, post) => match flatLitToYZ l with
            | some l' => some { s with phi := l' :: s.phi, psi := pre ++ post }
            | none => none
          | none => none

/-- Soundness and completeness of `findHighStep?`. -/
theorem findHighStep?_spec {sig : Sig} {Z : Type} [DecidableEq Z] (s : TabState sig Z) :
    (forall s', findHighStep? s = some s' -> TabHighStep s s') /\
    (findHighStep? s = none -> Not (HasHighStep s)) := by
  unfold findHighStep?; cases hcl : s.closed with
  | true =>
    simp only [ite_true]
    exact And.intro (fun _ h => by cases h) (fun _ h => match h with | Exists.intro _ hs => by cases hs <;> simp_all)
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    let p10b := s.psi.any (fun l => match l with | .varNeq a b => decide (a = b) | _ => false) ||
      s.phi.any (fun l => match l with | .varNeq a b => decide (a = b) | _ => false)
    cases h10b : p10b with
    | true =>
      simp only [p10b] at h10b; simp only [h10b, ite_true]
      refine And.intro (fun s' hs' => ?_) (fun h => by cases h)
      cases hs'; apply TabHighStep.rule1_0b s hcl
      cases Bool.or_eq_true_iff.mp h10b with
      | inl hpsi => cases List.any_eq_true.mp hpsi with | intro l hl => cases l with
          | appEq _ _ => cases hl.2 | varEq _ _ => cases hl.2
          | varNeq _ b => rw [of_decide_eq_true hl.2] at hl; exact Or.inl (Exists.intro b hl.1)
      | inr hphi => cases List.any_eq_true.mp hphi with | intro l hl => cases l with
          | appEq _ _ => cases hl.2 | varEq _ _ => cases hl.2
          | varNeq _ b => rw [of_decide_eq_true hl.2] at hl; exact Or.inr (Exists.intro b hl.1)
    | false =>
      simp only [p10b] at h10b; simp only [h10b, Bool.false_eq_true, ite_false]
      have hno10b : Not ((Exists fun a => Membership.mem s.psi (.varNeq a a)) \/
          (Exists fun a => Membership.mem s.phi (.varNeq a a))) := fun h =>
        match Bool.or_eq_false_iff.mp h10b, h with
        | And.intro h1 _, Or.inl (Exists.intro a ha) => by
          have ht : s.psi.any (fun l => match l with | .varNeq x y => decide (x = y) | _ => false) = true :=
            List.any_eq_true.mpr (Exists.intro (.varNeq a a) (And.intro ha (by simp only [decide_true])))
          rw [h1] at ht; cases ht
        | And.intro _ h2, Or.inr (Exists.intro a ha) => by
          have ht : s.phi.any (fun l => match l with | .varNeq x y => decide (x = y) | _ => false) = true :=
            List.any_eq_true.mpr (Exists.intro (.varNeq a a) (And.intro ha (by simp only [decide_true])))
          rw [h2] at ht; cases ht
      cases h10a : findSplit? (fun l => match l with | .varEq a b => decide (a = b) | _ => false) s.psi with
      | some res =>
        cases res with | mk pre r => cases r with | mk lit post =>
          have hs := (findSplit?_spec _ s.psi).1 pre lit post h10a
          cases lit with
          | appEq _ _ => cases hs.2 | varNeq _ _ => cases hs.2
          | varEq _ b =>
            rw [of_decide_eq_true hs.2] at hs
            refine And.intro (fun s' hs' => ?_) (fun h => by cases h)
            cases hs'; simpa [hcl] using TabHighStep.rule1_0a s pre post b hcl hs.1
      | none =>
        have hno10a := (findSplit?_spec _ s.psi).2 h10a
        cases h1i : findPairSplit? (fun l1 l2 => match l1, l2 with
            | .appEq t _, .appEq u _ => decide (t = u) | _, _ => false) s.psi with
        | some res =>
          cases res with | mk p1 r1 => cases r1 with | mk l1 r2 =>
            cases r2 with | mk p2 r3 => cases r3 with | mk l2 p3 =>
              have hs := (findPairSplit?_spec _ s.psi).1 p1 l1 p2 l2 p3 h1i
              cases l1 with | varEq _ _ => cases hs.2 | varNeq _ _ => cases hs.2 | appEq _ a =>
                cases l2 with | varEq _ _ => cases hs.2 | varNeq _ _ => cases hs.2 | appEq u b =>
                  rw [of_decide_eq_true hs.2] at hs
                  refine And.intro (fun s' hs' => ?_) (fun h => by cases h)
                  cases hs'; simpa [hcl] using TabHighStep.rule1_i s p1 p2 p3 u a b hcl hs.1
        | none =>
          have hno1i := (findPairSplit?_spec _ s.psi).2 h1i
          cases h1ii : findSplit? (fun l => match l with
              | .varEq (.e i) (.e j) => decide (i != j) | _ => false) s.psi with
          | some res =>
            cases res with | mk pre r => cases r with | mk lit post =>
              have hs := (findSplit?_spec _ s.psi).1 pre lit post h1ii
              cases lit with | appEq _ _ => cases hs.2 | varNeq _ _ => cases hs.2 | varEq a b =>
                cases a with | y _ => cases hs.2 | z _ => cases hs.2 | e i =>
                  cases b with | y _ => cases hs.2 | z _ => cases hs.2 | e j =>
                    have hne : Not (i = j) := bne_iff_ne.mp (of_decide_eq_true hs.2)
                    by_cases hji : j < i
                    . simp only [hji, ite_true]
                      refine And.intro (fun s' hs' => ?_) (fun h => by cases h)
                      cases hs'; simpa [hcl] using TabHighStep.rule1_ii s pre post _ i j hcl hji hs.1 (Or.inl rfl)
                    . have hij : i < j := by omega
                      simp only [hji, ite_false]
                      refine And.intro (fun s' hs' => ?_) (fun h => by cases h)
                      cases hs'; simpa [hcl] using TabHighStep.rule1_ii s pre post _ j i hcl hij hs.1 (Or.inr rfl)
          | none =>
            have hno1ii := (findSplit?_spec _ s.psi).2 h1ii
            cases hr2 : findSplit? (fun l => (matchRule2 l).isSome) s.psi with
            | some res =>
              cases res with | mk pre r => cases r with | mk lit post =>
                have hs := (findSplit?_spec _ s.psi).1 pre lit post hr2
                cases hm : matchRule2 lit with | none => rw [hm] at hs; cases hs.2 | some pr =>
                  cases pr with | mk i rhs =>
                    dsimp only; rw [hm]
                    refine And.intro (fun s' hs' => ?_) (fun h => by cases h)
                    cases hs'; exact TabHighStep.rule2 s pre post lit i rhs hcl hs.1 hm
            | none =>
              have hnor2 := (findSplit?_spec _ s.psi).2 hr2
              cases hr3 : findSplit? (fun l => (flatLitToYZ l).isSome) s.psi with
              | some res =>
                cases res with | mk pre r => cases r with | mk lit post =>
                  have hs := (findSplit?_spec _ s.psi).1 pre lit post hr3
                  cases hm : flatLitToYZ lit with | none => rw [hm] at hs; cases hs.2 | some l' =>
                    dsimp only; rw [hm]
                    refine And.intro (fun s' hs' => ?_) (fun h => by cases h)
                    cases hs'; simpa [hcl] using TabHighStep.rule3 s pre post lit l' hcl hs.1 hm
              | none =>
                have hnor3 := (findSplit?_spec _ s.psi).2 hr3
                refine And.intro (fun _ h => by cases h) (fun _ h => ?_)
                cases h with | intro _ hs' => cases hs' with
                  | rule1_0b _ hbot => exact hno10b hbot
                  | rule1_0a _ _ a _ hpsi => have hf := hno10a (.varEq a a) (by rw [hpsi]; simp); simp at hf
                  | rule1_i p1 p2 p3 t a b _ hpsi =>
                    have hf := hno1i p1 (.appEq t a) p2 (.appEq t b) p3 hpsi; simp at hf
                  | rule1_ii _ _ lit _ _ _ hji hpsi hlit =>
                    have hf := hno1ii lit (by rw [hpsi]; simp)
                    cases hlit with
                    | inl h1 => rw [h1] at hf; simp [Nat.ne_of_gt hji] at hf
                    | inr h2 => rw [h2] at hf; simp [Nat.ne_of_lt hji] at hf
                  | rule2 _ _ lit _ _ _ hpsi hm => have hf := hnor2 lit (by rw [hpsi]; simp); rw [hm] at hf; cases hf
                  | rule3 _ _ lit _ _ hpsi hm => have hf := hnor3 lit (by rw [hpsi]; simp); rw [hm] at hf; cases hf

/-- Computable priority-respecting step finder for Algorithm 1. -/
def findTabStep? {sig : Sig} {Z : Type} [DecidableEq Z] (s : TabState sig Z) :
    Option (List (TabState sig Z)) :=
  match findHighStep? s with
  | some s' => some [s']
  | none =>
    if s.closed then none
    else match findPairSplit? (fun l1 l2 => match l1, l2 with
        | .appEq t _, .appEq u _ =>
          let ds := diffSet t u
          compatible t u && !ds.isEmpty && ds.all (fun p => !hasDiseq s.phi p.1 p.2)
        | _, _ => false) s.psi with
    | some (p1, .appEq t a, p2, .appEq u b, p3) =>
      some (split4Children s (p1 ++ .appEq t a :: p2 ++ p3) a b (diffSet t u))
    | _ => none

/-- Soundness and completeness of `findTabStep?`. -/
theorem findTabStep?_spec {sig : Sig} {Z : Type} [DecidableEq Z] (s : TabState sig Z) :
    (forall cs, findTabStep? s = some cs -> TabBranchStep s cs) /\
    (findTabStep? s = none -> IsTerminal s) := by
  unfold findTabStep?; cases hh : findHighStep? s with
  | some s' =>
    refine And.intro (fun _ hcs => ?_) (fun h => by cases h)
    cases hcs; exact TabBranchStep.high ((findHighStep?_spec s).1 s' hh)
  | none =>
    have hnoHigh := (findHighStep?_spec s).2 hh
    cases hcl : s.closed with
    | true =>
      simp only [ite_true]
      refine And.intro (fun _ h => by cases h) (fun _ h => ?_)
      cases h with | intro _ hst => cases hst with
        | high hh' => exact hnoHigh (Exists.intro _ hh')
        | split4 _ _ _ _ _ _ _ hcl' => rw [hcl] at hcl'; cases hcl'
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      cases hp : findPairSplit? (fun l1 l2 => match l1, l2 with
          | .appEq t _, .appEq u _ =>
            let ds := diffSet t u
            compatible t u && !ds.isEmpty && ds.all (fun p => !hasDiseq s.phi p.1 p.2)
          | _, _ => false) s.psi with
      | none =>
        have hnop := (findPairSplit?_spec _ s.psi).2 hp
        refine And.intro (fun _ h => by cases h) (fun _ h => ?_)
        cases h with | intro _ hst => cases hst with
          | high hh' => exact hnoHigh (Exists.intro _ hh')
          | split4 p1 p2 p3 t u a b _ _ hpsi hcomp hds_ne hno =>
            have hf := hnop p1 (.appEq t a) p2 (.appEq u b) p3 hpsi
            dsimp only at hf
            have hne_b : (!(diffSet t u).isEmpty) = true := by
              cases hd : diffSet t u with | nil => exact False.elim (hds_ne hd) | cons _ _ => rfl
            have hall_b : (diffSet t u).all (fun p => !hasDiseq s.phi p.1 p.2) = true :=
              List.all_eq_true.mpr (fun p hp => by simp [hno p hp])
            rw [hcomp, hne_b, hall_b] at hf; cases hf
      | some res =>
        cases res with | mk p1 r1 => cases r1 with | mk l1 r2 => cases r2 with | mk p2 r3 => cases r3 with | mk l2 p3 =>
          have hs := (findPairSplit?_spec _ s.psi).1 p1 l1 p2 l2 p3 hp
          cases l1 with | varEq _ _ => cases hs.2 | varNeq _ _ => cases hs.2 | appEq t a =>
            cases l2 with | varEq _ _ => cases hs.2 | varNeq _ _ => cases hs.2 | appEq u b =>
              have hcond := hs.2; simp only [Bool.and_eq_true] at hcond
              have hds_ne : Not (diffSet t u = []) := fun hem => by rw [hem] at hcond; simp at hcond
              have hno : forall p, Membership.mem (diffSet t u) p -> hasDiseq s.phi p.1 p.2 = false :=
                fun p hp => (Bool.not_eq_true _).mp (by simpa using List.all_eq_true.mp hcond.2 p hp)
              refine And.intro (fun _ hcs => ?_) (fun h => by cases h)
              cases hcs; exact TabBranchStep.split4 s p1 p2 p3 t u a b hcl hnoHigh hs.1 hcond.1.1 hds_ne hno

/-- Helper: `List.flatMap` equals `(List.map f l).flatten`. -/
theorem list_flatMap_eq_flatten_map {alpha beta : Type} (f : alpha -> List beta) (l : List alpha) :
    l.flatMap f = (l.map f).flatten := by
  induction l with | nil => rfl | cons _ _ ih => simp [ih]

/-- Computable fuel-bounded tableaux runner (exact at fuel `tabMeasure` via Prop. 3.1). -/
def runTableauxFuel {sig : Sig} {Z : Type} [DecidableEq Z] :
    Nat -> TabState sig Z -> List (TabState sig Z)
  | 0, s => [s]
  | fuel + 1, s => match findTabStep? s with
    | none => [s]
    | some cs => cs.flatMap (runTableauxFuel fuel)

/-- With fuel `>= tabMeasure`, `runTableauxFuel` builds a complete `TabTree`. -/
theorem runTableauxFuel_tree {sig : Sig} {Z : Type} [DecidableEq Z] {zPool : List Z} {nE : Nat} :
    (fuel : Nat) -> (s : TabState sig Z) -> TabWF zPool nE s ->
    tabMeasure (fixedEFreePool zPool nE) s <= fuel ->
    TabTree s (runTableauxFuel fuel s)
  | 0, s, _, hle => by
    have hclosed : s.closed = true := by
      unfold tabMeasure at hle; cases hc : s.closed with | true => rfl | false => rw [hc] at hle; simp at hle
    exact TabTree.leaf s ((findTabStep?_spec s).2 (by unfold findTabStep? findHighStep?; simp [hclosed]))
  | fuel + 1, s, hwf, hle => by
    unfold runTableauxFuel; cases hstep : findTabStep? s with
    | none => exact TabTree.leaf s ((findTabStep?_spec s).2 hstep)
    | some cs =>
      dsimp only; have hbr := (findTabStep?_spec s).1 cs hstep
      rw [list_flatMap_eq_flatten_map]
      refine TabTree.node hbr (List.length_map ..) (fun i h1 _ => ?_)
      rw [List.getElem_map]
      have hwc := tabBranchStep_preserves_wf hwf hbr (cs[i]'h1) (List.getElem_mem h1)
      have hlt := prop3_1_tabStep_measure_lt hwf hbr (cs[i]'h1) (List.getElem_mem h1)
      exact runTableauxFuel_tree fuel (cs[i]'h1) hwc (by omega)

/-- Computable Algorithm 1 runner producing all terminal leaf states for a flat constraint `lits`. -/
def runTableaux {sig : Sig} {Z : Type} [DecidableEq Z]
    (lits : List (FlatLit sig (Sum Nat Z))) : List (TabState sig Z) :=
  let s0 := initTabState lits
  runTableauxFuel (tabMeasure (fixedEFreePool (initZPool lits) (initNE lits)) s0) s0

/-- `runTableaux lits` always produces a complete `TabTree`. -/
theorem runTableaux_tree {sig : Sig} {Z : Type} [DecidableEq Z]
    (lits : List (FlatLit sig (Sum Nat Z))) :
    TabTree (initTabState lits) (runTableaux lits) :=
  runTableauxFuel_tree _ (initTabState lits) (initTabState_wf lits) (Nat.le_refl _)

/-- Unravel a single `TabState` output `delta /\ Phi` using `defaultZ : Z` (`bot` when closed). -/
def tabStateOutputQF {sig : Sig} {Z : Type} (defaultZ : Z) (s : TabState sig Z) : QFForm sig Z :=
  if s.closed then .bot else unravelFlatList defaultZ s.dag s.phi

/-- Semantic equivalence of `tabStateOutputQF` and `evalTabOutput` for well-formed states. -/
theorem evalQF_tabStateOutputQF {sig : Sig} {Z : Type} {zPool : List Z} {nE : Nat}
    (defaultZ : Z) (s : TabState sig Z) (hwf : TabWF zPool nE s)
    (M : Struct sig) (rhoZ : Z -> M.Carrier) :
    evalQF M rhoZ (tabStateOutputQF defaultZ s) <-> evalTabOutput M rhoZ s := by
  unfold tabStateOutputQF evalTabOutput; cases hcl : s.closed with
  | true => simp [evalQF]
  | false =>
    simp only [Bool.false_eq_true, ite_false, true_and]
    exact (dag_unravel_equiv defaultZ s.dag s.phi hwf.dagWF (tabWF_flatListYDefined hwf) M rhoZ).symm

/-- Computable EUF uniform interpolant of a flat constraint `lits` via Algorithm 1. -/
def tableauxFlatUI {sig : Sig} {Z : Type} [DecidableEq Z] (defaultZ : Z)
    (lits : List (FlatLit sig (Sum Nat Z))) : QFForm sig Z :=
  QFForm.disj ((runTableaux lits).map (tabStateOutputQF defaultZ))

/-- **Theorem 5.1 (Algorithm 1 Correctness & Completeness on Flat Constraints):**
`tableauxFlatUI defaultZ lits` satisfies `HasCoverByExtensions` and is an EUF uniform interpolant. -/
theorem theorem5_1_tableauxFlatUI {sig : Sig} {Z : Type} [DecidableEq Z] (defaultZ : Z)
    (lits : List (FlatLit sig (Sum Nat Z))) :
    HasCoverByExtensions (flatListToQF lits) (tableauxFlatUI defaultZ lits) /\
    IsEUFUniformInterpolant (flatListToQF lits) (tableauxFlatUI defaultZ lits) := by
  have hspec := tabTree_spec (initTabState_wf lits) (runTableaux_tree lits)
  refine theorem5_1_any_tree lits (runTableaux lits) (runTableaux_tree lits)
    (tableauxFlatUI defaultZ lits) (fun M rhoZ => ?_)
  unfold tableauxFlatUI; rw [evalQF_disj]; constructor
  . intro h; cases h with | intro _ hf =>
      rw [List.mem_map] at hf; cases hf.1 with | intro l hl =>
        rw [<- hl.2] at hf
        exact Exists.intro l (And.intro hl.1 ((evalQF_tabStateOutputQF defaultZ l (hspec.1 l hl.1).2 M rhoZ).mp hf.2))
  . intro h; cases h with | intro l hl =>
      exact Exists.intro (tabStateOutputQF defaultZ l) (And.intro (List.mem_map_of_mem hl.1)
        ((evalQF_tabStateOutputQF defaultZ l (hspec.1 l hl.1).2 M rhoZ).mpr hl.2))

/-- Computable EUF uniform interpolant for an arbitrary quantifier-free formula
`phi : QFForm sig (Sum Nat Z)` via DNF conversion, flattening, and Algorithm 1. -/
def tableauxUI {sig : Sig} {Z : Type} [DecidableEq Z] (defaultZ : Z)
    (phi : QFForm sig (Sum Nat Z)) : QFForm sig Z :=
  QFForm.disj ((toDNF phi).map (fun cube => tableauxFlatUI defaultZ (flattenCube cube)))

/-- **Theorem 5.1 (General Quantifier-Free EUF Uniform Interpolant Existence & Correctness):**
For every `phi : QFForm sig (Sum Nat Z)`, `tableauxUI defaultZ phi` satisfies
`HasCoverByExtensions` and is an EUF uniform interpolant of `Exists e. phi(e, z)`. -/
theorem theorem5_1_tableauxUI {sig : Sig} {Z : Type} [DecidableEq Z] (defaultZ : Z)
    (phi : QFForm sig (Sum Nat Z)) :
    HasCoverByExtensions phi (tableauxUI defaultZ phi) /\
    IsEUFUniformInterpolant phi (tableauxUI defaultZ phi) := by
  have hcbe : HasCoverByExtensions phi (tableauxUI defaultZ phi) := And.intro
    (fun M rhoE rhoZ hphi => by
      cases (evalQF_iff_toDNF M (Sum.elim rhoE rhoZ) phi).mp hphi with | intro cube hc =>
        cases (flattenCube_equiv cube M rhoZ).mp (Exists.intro rhoE hc.2) with | intro rhoE' hflat =>
          have hsub := (theorem5_1_tableauxFlatUI defaultZ (flattenCube cube)).1.1 M rhoE' rhoZ
            ((evalFlatList_eq_evalQF M _ _).mp hflat)
          unfold tableauxUI; rw [evalQF_disj]
          exact Exists.intro _ (And.intro (List.mem_map_of_mem hc.1) hsub))
    (fun M rhoZ hpsi => by
      unfold tableauxUI at hpsi; rw [evalQF_disj] at hpsi
      cases hpsi with | intro _ hd =>
        rw [List.mem_map] at hd; cases hd.1 with | intro cube hcube =>
          rw [<- hcube.2] at hd
          cases (theorem5_1_tableauxFlatUI defaultZ (flattenCube cube)).1.2 M rhoZ hd.2 with
          | intro N hN => cases hN with | intro mu hmu => cases hmu with | intro rhoE' hflatN =>
            cases (flattenCube_equiv cube N (fun z => mu.fn (rhoZ z))).mpr
                (Exists.intro rhoE' ((evalFlatList_eq_evalQF N _ _).mpr hflatN)) with | intro rhoE hcubeN =>
              exact Exists.intro N (Exists.intro mu (Exists.intro rhoE
                ((evalQF_iff_toDNF N _ phi).mpr (Exists.intro cube (And.intro hcube.1 hcubeN))))))
  exact And.intro hcbe (lemma5_1_cover_by_extensions_suff hcbe)

/-- Index of an element `x` in a list `l` (`0` if absent). -/
def listIdxOf {alpha : Type} [DecidableEq alpha] (x : alpha) : List alpha -> Nat
  | [] => 0
  | a :: rest => if x = a then 0 else (listIdxOf x rest) + 1

/-- For `x` occurring in `l`, `l[listIdxOf x l]? = some x`. -/
theorem getElem?_listIdxOf {alpha : Type} [DecidableEq alpha] (x : alpha) (l : List alpha)
    (h : Membership.mem l x) : l[listIdxOf x l]? = some x := by
  induction l with
  | nil => cases h
  | cons a rest ih =>
    unfold listIdxOf; by_cases hxa : x = a
    . simp [hxa]
    . simp only [hxa, ite_false]
      exact ih (match List.mem_cons.mp h with | Or.inl heq => False.elim (hxa heq) | Or.inr hr => hr)

/-- **Lemma 5.1 (Full Bidirectional Characterization for EUF, Zero Compactness):**
For any `phi : QFForm sig (Sum E Z)` over arbitrary `E, Z` (including empty `Z`),
`psi : QFForm sig Z` is an EUF uniform interpolant of `Exists e. phi(e, z)` iff
`HasCoverByExtensions phi psi`. -/
theorem lemma5_1_cover_by_extensions_iff_euf {sig : Sig} {E Z : Type}
    (phi : QFForm sig (Sum E Z)) (psi : QFForm sig Z) :
    IsEUFUniformInterpolant phi psi <-> HasCoverByExtensions phi psi := by
  constructor
  . intro hui
    letI : DecidableEq E := fun a b => Classical.propDecidable (a = b)
    letI : DecidableEq Z := fun a b => Classical.propDecidable (a = b)
    let eList : List E :=
      dedup (phi.varList.filterMap (fun v => match v with | .inl e => some e | .inr _ => none))
    let reidx : Sum E Z -> Sum Nat (Option Z) := fun v =>
      match v with | .inl e => .inl (listIdxOf e eList) | .inr z => .inr (some z)
    let phiOpt : QFForm sig (Sum Nat (Option Z)) := phi.mapVar reidx
    let psiOpt : QFForm sig (Option Z) := psi.mapVar some
    have hex_equiv : forall (M : Struct sig) (rhoOpt : Option Z -> M.Carrier),
        (Exists fun rhoE : E -> M.Carrier =>
          evalQF M (Sum.elim rhoE (fun z => rhoOpt (some z))) phi) <->
        (Exists fun rhoN : Nat -> M.Carrier => evalQF M (Sum.elim rhoN rhoOpt) phiOpt) := by
      intro M rhoOpt; constructor
      . intro h; cases h with | intro rhoE hE =>
          let d0 := Classical.choice M.nonempty
          let rhoN : Nat -> M.Carrier := fun k => match eList[k]? with | some e => rhoE e | none => d0
          refine Exists.intro rhoN (by unfold phiOpt; rw [evalQF_mapVar]; exact
            (evalQF_congr_on_vars M _ _ phi (fun v hv => by cases v with
              | inr _ => rfl
              | inl e =>
                have he : Membership.mem eList e :=
                  (mem_dedup _ e).mpr (List.mem_filterMap.mpr (Exists.intro (.inl e) (And.intro hv rfl)))
                simp only [reidx, Sum.elim_inl, rhoN, getElem?_listIdxOf e eList he])).mpr hE)
      . intro h; cases h with | intro rhoN hN =>
          exact Exists.intro (fun e => rhoN (listIdxOf e eList)) (by
            unfold phiOpt at hN; rw [evalQF_mapVar] at hN
            exact (evalQF_congr_on_vars M _ _ phi (fun v _ => by cases v <;> rfl)).mpr hN)
    have huiOpt : IsEUFUniformInterpolant phiOpt psiOpt := And.intro
      (fun M rhoN rhoOpt hphiOpt => match (hex_equiv M rhoOpt).mpr (Exists.intro rhoN hphiOpt) with
        | Exists.intro rhoE hE => by unfold psiOpt; rw [evalQF_mapVar]; exact hui.1 M rhoE _ hE)
      (fun Y theta hres M rhoOpt rhoY hpsiOpt => by
        let toY : Sum (Option Z) Y -> Sum Z (Option Y) := fun v =>
          match v with | .inl (some z) => .inl z | .inl none => .inr none | .inr y => .inr (some y)
        have hres' : IsEUFResidue phi (theta.mapVar toY) := fun M' rhoE rhoZ' rhoY' hphi => by
          let rhoOpt' : Option Z -> M'.Carrier := fun o => match o with | some z => rhoZ' z | none => rhoY' none
          cases (hex_equiv M' rhoOpt').mp (Exists.intro rhoE hphi) with | intro rhoN hN =>
            rw [evalQF_mapVar]
            exact (evalQF_congr_on_vars M' _ _ theta (fun v _ => by
              cases v with | inr _ => rfl | inl o => cases o <;> rfl)).mpr
              (hres M' rhoN rhoOpt' (fun y => rhoY' (some y)) hN)
        unfold psiOpt at hpsiOpt; rw [evalQF_mapVar] at hpsiOpt
        have ht := hui.2 (Option Y) (theta.mapVar toY) hres' M (fun z => rhoOpt (some z))
          (fun o => match o with | none => rhoOpt none | some y => rhoY y) hpsiOpt
        rw [evalQF_mapVar] at ht
        exact (evalQF_congr_on_vars M _ _ theta (fun v _ => by
          cases v with | inr _ => rfl | inl o => cases o <;> rfl)).mp ht)
    have htab := theorem5_1_tableauxUI (none : Option Z) phiOpt
    have heq := ui_unique huiOpt htab.2
    refine And.intro hui.1 (fun M rhoZ hpsi => ?_)
    let rhoOpt : Option Z -> M.Carrier := fun o => match o with | some z => rhoZ z | none => Classical.choice M.nonempty
    cases htab.1.2 M rhoOpt ((heq M rhoOpt).mp (by unfold psiOpt; rw [evalQF_mapVar]; exact hpsi)) with
    | intro N hN => cases hN with | intro mu hmu => cases hmu with | intro rhoN hphiOptN =>
      cases (hex_equiv N (fun o => mu.fn (rhoOpt o))).mpr (Exists.intro rhoN hphiOptN) with
      | intro rhoE hphiN => exact Exists.intro N (Exists.intro mu (Exists.intro rhoE hphiN))
  . exact lemma5_1_cover_by_extensions_suff

end PNP.GhilardiGK22TableauxAlgorithmCore
