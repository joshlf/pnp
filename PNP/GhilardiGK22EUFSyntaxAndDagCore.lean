/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Huet80AbstractRewritingCore

/-!
# Ghilardi-Gianola-Kapur (2022) EUF Syntax, DAG Unravelling, and Canonical NF Term Algebra

This module builds the zero-Mathlib first-order EUF, DAG-representation, and canonical ground
rewriting foundations for:
- Silvio Ghilardi, Alessandro Gianola, and Deepak Kapur,
  *"Uniform Interpolants in EUF: Algorithms using DAG-representations"*,
  *Logical Methods in Computer Science* **18**(2:2), pp. 2:1-2:24 (2022),
  `doi:10.46298/lmcs-18(2:2)2022`, `arXiv:2002.09784v3`.

## Contents

1. **Functional Signatures, Terms, and Quantifier-Free Formulas (Section 1, Paper Sec. 2):**
   - `Sig`, finite-tuple helpers (`finSum`, `finDecForall`, `finDecExists`, `finUpdate`,
     `finToList`), `Term`, `QFForm`, substitutions, variable support lists, and `DecidableEq`.
2. **EUF Structures, Embeddings, and Robinson Diagram Lemma (Section 2, Paper Sec. 2 & 5):**
   - `Struct`, `evalTerm`, `evalQF`, `Emb`, `emb_evalTerm`, `emb_evalQF`, flat structure diagram
     `DiagSatisfies`, and `robinson_diagram_lemma`.
3. **Residues, Uniform Interpolants, Lemma 5.1 (<=), and Remark 2.1 (Section 3, Paper Sec. 2.1-2.2, 5):**
   - `IsEUFResidue`, `IsEUFUniformInterpolant`, uniqueness (`ui_unique`), ordinary Craig
     interpolation (`ui_implies_craig_interpolant`), disjunction commutation (`ui_disj`,
     `ui_disjList`), Cover-by-Extensions sufficiency (`lemma5_1_cover_by_extensions_suff`), and
     function-symbol elimination equivalence (`remark2_1_function_symbol_elimination`).
4. **Flat Literals, DAG Definitions, and Unravelling (Section 4, Paper Sec. 2.3):**
   - `FlatApp`, `FlatTerm`, `FlatLit`, `DagEntry`, `DagWF`, `dagSubst`, `unravelFlatList`,
     unique DAG evaluation (`dag_unique_eval`), and `dag_unravel_equiv`.
5. **Canonical Flat Ground Rewrite Systems and Lemma 5.2 (Section 5, Paper Sec. 5):**
   - `FlatGRS`, `FlatRed`, termination (`flatRed_noetherian`), local confluence (`flatRed_wcr`),
     confluence via `PNP.Huet80AbstractRewritingCore.huet80_newman_lemma`, computable normalizer
     `nfTerm`, NF term algebra `nfStruct`, `lemma5_2_nf_term_algebra`, and diagram-extension
     embedding `nfStruct_emb_of_diag`.
-/

set_option autoImplicit false

namespace PNP.GhilardiGK22EUFSyntaxAndDagCore

open PNP.Huet80AbstractRewritingCore

/-! ## Section 1: Functional Signatures, Finite-Tuple Helpers, Terms, and QF Formulas -/

/-- A first-order functional signature consisting of function symbols with finite arities
(constants are 0-ary function symbols) and decidable symbol equality. -/
structure Sig where
  -- Carrier type of function symbols.
  Sym : Type
  -- Arity of each function symbol.
  arity : Sym -> Nat
  -- Decidable equality on function symbols.
  decEq : DecidableEq Sym

/-- Decidable equality instance on `sig.Sym` extracted from `sig.decEq`. -/
instance instDecidableEqSigSym (sig : Sig) : DecidableEq sig.Sym := sig.decEq

/-- Sum of a `Nat`-valued function over `Fin n`. -/
def finSum : {n : Nat} -> (Fin n -> Nat) -> Nat
  | 0, _ => 0
  | n + 1, g => g (Fin.mk 0 (Nat.zero_lt_succ n)) + finSum (fun i => g i.succ)

/-- Pointwise `<=` monotonicity of `finSum`. -/
theorem finSum_le_of_pointwise : {n : Nat} -> {f g : Fin n -> Nat} ->
    (forall i, f i <= g i) -> finSum f <= finSum g
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, f, g, h => by
    unfold finSum
    exact Nat.add_le_add (h (Fin.mk 0 (Nat.zero_lt_succ n)))
      (finSum_le_of_pointwise (fun i => h i.succ))

/-- Strict monotonicity of `finSum` when pointwise `<=` holds and at least one coordinate is `<`. -/
theorem finSum_lt_of_pointwise : {n : Nat} -> {f g : Fin n -> Nat} ->
    (forall i, f i <= g i) -> (Exists fun k => f k < g k) -> finSum f < finSum g
  | 0, _, _, _, Exists.intro k _ => Fin.elim0 k
  | n + 1, f, g, hle, Exists.intro k hlt => by
    unfold finSum
    cases k using Fin.cases with
    | zero =>
      exact Nat.add_lt_add_of_lt_of_le hlt (finSum_le_of_pointwise (fun i => hle i.succ))
    | succ j =>
      exact Nat.add_lt_add_of_le_of_lt (hle (Fin.mk 0 (Nat.zero_lt_succ n)))
        (finSum_lt_of_pointwise (fun i => hle i.succ) (Exists.intro j hlt))

/-- Pointwise update of a `Fin n`-indexed tuple at index `k`. -/
def finUpdate {alpha : Type} {n : Nat} (g : Fin n -> alpha) (k : Fin n) (v : alpha) :
    Fin n -> alpha :=
  fun i => if i = k then v else g i

/-- Reading a `finUpdate` at the updated index returns the new value. -/
theorem finUpdate_same {alpha : Type} {n : Nat} (g : Fin n -> alpha) (k : Fin n) (v : alpha) :
    finUpdate g k v k = v := by
  unfold finUpdate; simp

/-- Reading a `finUpdate` at a different index returns the original value. -/
theorem finUpdate_ne {alpha : Type} {n : Nat} (g : Fin n -> alpha) {k i : Fin n} (v : alpha)
    (hne : Not (i = k)) : finUpdate g k v i = g i := by
  unfold finUpdate; simp [hne]

/-- Updating at index `k` with `g k` leaves `g` unchanged. -/
theorem finUpdate_eq_self {alpha : Type} {n : Nat} (g : Fin n -> alpha) (k : Fin n) :
    finUpdate g k (g k) = g := by
  funext i; unfold finUpdate
  by_cases h : i = k
  . rw [h]; simp
  . simp [h]

/-- Sequential updates at the same index overwrite the first update. -/
theorem finUpdate_same_overwrite {alpha : Type} {n : Nat} (g : Fin n -> alpha) (k : Fin n)
    (v w : alpha) : finUpdate (finUpdate g k v) k w = finUpdate g k w := by
  funext i; unfold finUpdate
  by_cases h : i = k <;> simp [h]

/-- Updates at distinct indices commute. -/
theorem finUpdate_comm {alpha : Type} {n : Nat} (g : Fin n -> alpha) {j k : Fin n}
    (hne : Not (j = k)) (v w : alpha) :
    finUpdate (finUpdate g j v) k w = finUpdate (finUpdate g k w) j v := by
  funext i; unfold finUpdate
  by_cases hik : i = k
  . have hkj : Not (k = j) := fun h => hne h.symm
    simp [hik, hkj]
  . by_cases hij : i = j
    . simp [hij, hne]
    . simp [hik, hij]

/-- Constructive decidability of bounded universal quantification over `Fin n`. -/
def finDecForall : {n : Nat} -> (P : Fin n -> Prop) ->
    ((i : Fin n) -> Decidable (P i)) -> Decidable (forall i, P i)
  | 0, _, _ => isTrue (fun i => Fin.elim0 i)
  | n + 1, P, dec =>
    match dec (Fin.mk 0 (Nat.zero_lt_succ n)) with
    | isFalse h0 => isFalse (fun hall => h0 (hall (Fin.mk 0 (Nat.zero_lt_succ n))))
    | isTrue h0 =>
      match finDecForall (fun i : Fin n => P i.succ) (fun i => dec i.succ) with
      | isFalse hrest => isFalse (fun hall => hrest (fun i => hall i.succ))
      | isTrue hrest => isTrue (fun i => Fin.cases h0 (fun j => hrest j) i)

/-- Constructive decidability of bounded existential quantification over `Fin n`. -/
def finDecExists : {n : Nat} -> (P : Fin n -> Prop) ->
    ((i : Fin n) -> Decidable (P i)) -> Decidable (Exists P)
  | 0, _, _ => isFalse (fun h => by cases h with | intro i _ => exact Fin.elim0 i)
  | n + 1, P, dec =>
    match dec (Fin.mk 0 (Nat.zero_lt_succ n)) with
    | isTrue h0 => isTrue (Exists.intro (Fin.mk 0 (Nat.zero_lt_succ n)) h0)
    | isFalse h0 =>
      match finDecExists (fun i : Fin n => P i.succ) (fun i => dec i.succ) with
      | isTrue hrest =>
        isTrue (by cases hrest with | intro j hj => exact Exists.intro j.succ hj)
      | isFalse hrest =>
        isFalse (fun h => by
          cases h with
          | intro i hi =>
            exact Fin.cases (fun h => h0 h) (fun j h => hrest (Exists.intro j h)) i hi)

/-- Convert a `Fin n`-indexed tuple to a `List` of length `n`. -/
def finToList {alpha : Type} {n : Nat} (g : Fin n -> alpha) : List alpha :=
  (List.finRange n).map g

/-- Membership in `finToList g` characterizes the image of `g`. -/
theorem mem_finToList {alpha : Type} {n : Nat} (g : Fin n -> alpha) (x : alpha) :
    Membership.mem (finToList g) x <-> Exists fun i : Fin n => g i = x := by
  unfold finToList
  rw [List.mem_map]
  constructor
  . intro h; cases h with | intro i hi => exact Exists.intro i hi.2
  . intro h; cases h with | intro i hi => exact Exists.intro i (And.intro (List.mem_finRange i) hi)

/-- First-order terms over functional signature `sig` and variable/constant type `V`. -/
inductive Term (sig : Sig) (V : Type) : Type where
  -- A variable (or constant from `V`).
  | var (v : V)
  -- Application of an `n`-ary function symbol `f` to `n` subterms.
  | app (f : sig.Sym) (args : Fin (sig.arity f) -> Term sig V)

/-- Constructive decidable equality on `Term sig V`. -/
def termDecEq {sig : Sig} {V : Type} [DecidableEq V] : (t u : Term sig V) -> Decidable (t = u)
  | .var v, .var w =>
    match decEq v w with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (fun heq => h (Term.var.inj heq))
  | .var _, .app _ _ => isFalse (fun h => by cases h)
  | .app _ _, .var _ => isFalse (fun h => by cases h)
  | .app f args, .app g args' =>
    match decEq f g with
    | isFalse hfg => isFalse (fun heq => hfg (by cases heq; rfl))
    | isTrue hfg => by
      subst hfg
      refine match finDecForall (fun i => args i = args' i)
        (fun i => termDecEq (args i) (args' i)) with
      | isTrue hall => isTrue (by congr; funext i; exact hall i)
      | isFalse hall => isFalse (fun heq => hall (fun i => by cases heq; rfl))

/-- `DecidableEq` instance for `Term sig V`. -/
instance instDecidableEqTerm {sig : Sig} {V : Type} [DecidableEq V] :
    DecidableEq (Term sig V) := termDecEq

/-- Number of function-symbol application nodes in a term. -/
def Term.appCount {sig : Sig} {V : Type} : Term sig V -> Nat
  | .var _ => 0
  | .app _ args => 1 + finSum (fun i => Term.appCount (args i))

/-- Sum of `w v` over all variable occurrences `v` in a term. -/
def Term.weightSum {sig : Sig} {V : Type} (w : V -> Nat) : Term sig V -> Nat
  | .var v => w v
  | .app _ args => finSum (fun i => Term.weightSum w (args i))

/-- Variable renaming on terms. -/
def Term.mapVar {sig : Sig} {V W : Type} (g : V -> W) : Term sig V -> Term sig W
  | .var v => .var (g v)
  | .app f args => .app f (fun i => Term.mapVar g (args i))

/-- Simultaneous substitution on terms. -/
def Term.subst {sig : Sig} {V W : Type} (sigma : V -> Term sig W) : Term sig V -> Term sig W
  | .var v => sigma v
  | .app f args => .app f (fun i => Term.subst sigma (args i))

/-- Identity substitution leaves every term unchanged. -/
theorem Term.subst_id {sig : Sig} {V : Type} : (t : Term sig V) -> Term.subst Term.var t = t
  | .var _ => rfl
  | .app f args => by
    unfold Term.subst; congr; funext i; exact Term.subst_id (args i)

/-- Composition of two term substitutions. -/
theorem Term.subst_comp {sig : Sig} {U V W : Type}
    (tau : V -> Term sig W) (sigma : U -> Term sig V) : (t : Term sig U) ->
    Term.subst tau (Term.subst sigma t) = Term.subst (fun u => Term.subst tau (sigma u)) t
  | .var _ => rfl
  | .app f args => by
    simp only [Term.subst]; congr; funext i; exact Term.subst_comp tau sigma (args i)

/-- `Term.mapVar g` equals `Term.subst (Term.var o g)`. -/
theorem Term.mapVar_eq_subst {sig : Sig} {V W : Type} (g : V -> W) : (t : Term sig V) ->
    Term.mapVar g t = Term.subst (fun v => .var (g v)) t
  | .var _ => rfl
  | .app f args => by
    simp only [Term.mapVar, Term.subst]; congr; funext i; exact Term.mapVar_eq_subst g (args i)

/-- List of all variable occurrences in a term. -/
def Term.varList {sig : Sig} {V : Type} : Term sig V -> List V
  | .var v => [v]
  | .app _ args => (finToList (fun i => Term.varList (args i))).flatten

/-- Membership of a variable in `Term.varList (.app f args)`. -/
theorem mem_varList_app {sig : Sig} {V : Type} (f : sig.Sym)
    (args : Fin (sig.arity f) -> Term sig V) (v : V) :
    Membership.mem (Term.varList (.app f args)) v <->
      Exists fun i => Membership.mem (Term.varList (args i)) v := by
  have hdef : Term.varList (.app f args) = (finToList (fun i => Term.varList (args i))).flatten := rfl
  rw [hdef, List.mem_flatten]
  constructor
  . intro h
    cases h with
    | intro l hl =>
      cases (mem_finToList _ l).mp hl.1 with
      | intro i hi =>
        have h2 : Membership.mem l v := hl.2
        rw [<- hi] at h2
        exact Exists.intro i h2
  . intro h
    cases h with
    | intro i hi =>
      exact Exists.intro (Term.varList (args i))
        (And.intro ((mem_finToList _ _).mpr (Exists.intro i rfl)) hi)

/-- Quantifier-free first-order formulas with equality over signature `sig` and variables `V`. -/
inductive QFForm (sig : Sig) (V : Type) : Type where
  -- Logical truth.
  | top
  -- Logical falsity.
  | bot
  -- Atomic equality `t = u`.
  | eq (t u : Term sig V)
  -- Logical negation.
  | neg (phi : QFForm sig V)
  -- Logical conjunction.
  | and (phi psi : QFForm sig V)
  -- Logical disjunction.
  | or (phi psi : QFForm sig V)
  -- Logical implication.
  | imp (phi psi : QFForm sig V)

/-- Finite conjunction of a list of quantifier-free formulas. -/
def QFForm.conj {sig : Sig} {V : Type} : List (QFForm sig V) -> QFForm sig V
  | [] => .top
  | phi :: rest => .and phi (QFForm.conj rest)

/-- Finite disjunction of a list of quantifier-free formulas. -/
def QFForm.disj {sig : Sig} {V : Type} : List (QFForm sig V) -> QFForm sig V
  | [] => .bot
  | phi :: rest => .or phi (QFForm.disj rest)

/-- Variable renaming on quantifier-free formulas. -/
def QFForm.mapVar {sig : Sig} {V W : Type} (g : V -> W) : QFForm sig V -> QFForm sig W
  | .top => .top
  | .bot => .bot
  | .eq t u => .eq (t.mapVar g) (u.mapVar g)
  | .neg phi => .neg (phi.mapVar g)
  | .and phi psi => .and (phi.mapVar g) (psi.mapVar g)
  | .or phi psi => .or (phi.mapVar g) (psi.mapVar g)
  | .imp phi psi => .imp (phi.mapVar g) (psi.mapVar g)

/-- Term substitution on quantifier-free formulas. -/
def QFForm.subst {sig : Sig} {V W : Type} (sigma : V -> Term sig W) :
    QFForm sig V -> QFForm sig W
  | .top => .top
  | .bot => .bot
  | .eq t u => .eq (t.subst sigma) (u.subst sigma)
  | .neg phi => .neg (phi.subst sigma)
  | .and phi psi => .and (phi.subst sigma) (psi.subst sigma)
  | .or phi psi => .or (phi.subst sigma) (psi.subst sigma)
  | .imp phi psi => .imp (phi.subst sigma) (psi.subst sigma)

/-- List of all variable occurrences in a quantifier-free formula. -/
def QFForm.varList {sig : Sig} {V : Type} : QFForm sig V -> List V
  | .top => []
  | .bot => []
  | .eq t u => t.varList ++ u.varList
  | .neg phi => phi.varList
  | .and phi psi => phi.varList ++ psi.varList
  | .or phi psi => phi.varList ++ psi.varList
  | .imp phi psi => phi.varList ++ psi.varList

/-! ## Section 2: EUF Structures, Embeddings, and Robinson Diagram Lemma -/

/-- A first-order `sig`-structure with nonempty support set `Carrier` and total interpretations
for every function symbol. -/
structure Struct (sig : Sig) where
  -- Underlying nonempty support set `|M|`.
  Carrier : Type
  -- Standard first-order nonemptiness witness.
  nonempty : Nonempty Carrier
  -- Interpretation of each `n`-ary function symbol on `Carrier`.
  interp : (f : sig.Sym) -> (Fin (sig.arity f) -> Carrier) -> Carrier

/-- Evaluation of a term in a `sig`-structure under variable assignment `env`. -/
def evalTerm {sig : Sig} {V : Type} (M : Struct sig) (env : V -> M.Carrier) :
    Term sig V -> M.Carrier
  | .var v => env v
  | .app f args => M.interp f (fun i => evalTerm M env (args i))

/-- Evaluation of a substituted term equals evaluation under the composed assignment. -/
theorem evalTerm_subst {sig : Sig} {V W : Type} (M : Struct sig) (env : W -> M.Carrier)
    (sigma : V -> Term sig W) : (t : Term sig V) ->
    evalTerm M env (t.subst sigma) = evalTerm M (fun v => evalTerm M env (sigma v)) t
  | .var _ => rfl
  | .app f args => by
    unfold Term.subst evalTerm; congr; funext i; exact evalTerm_subst M env sigma (args i)

/-- Evaluation of a renamed term equals evaluation under the precomposed assignment. -/
theorem evalTerm_mapVar {sig : Sig} {V W : Type} (M : Struct sig) (env : W -> M.Carrier)
    (g : V -> W) (t : Term sig V) :
    evalTerm M env (t.mapVar g) = evalTerm M (fun v => env (g v)) t := by
  rw [Term.mapVar_eq_subst, evalTerm_subst]; rfl

/-- Evaluation of a term depends only on assignment values on `t.varList`. -/
theorem evalTerm_congr_on_vars {sig : Sig} {V : Type} (M : Struct sig)
    (env1 env2 : V -> M.Carrier) : (t : Term sig V) ->
    (forall v, Membership.mem t.varList v -> env1 v = env2 v) ->
    evalTerm M env1 t = evalTerm M env2 t
  | .var v, h => h v (by simp [Term.varList])
  | .app f args, h => by
    unfold evalTerm; congr; funext i
    exact evalTerm_congr_on_vars M env1 env2 (args i)
      (fun v hv => h v ((mem_varList_app f args v).mpr (Exists.intro i hv)))

/-- Truth of a quantifier-free formula in a `sig`-structure under assignment `env`. -/
def evalQF {sig : Sig} {V : Type} (M : Struct sig) (env : V -> M.Carrier) :
    QFForm sig V -> Prop
  | .top => True
  | .bot => False
  | .eq t u => evalTerm M env t = evalTerm M env u
  | .neg phi => Not (evalQF M env phi)
  | .and phi psi => evalQF M env phi /\ evalQF M env psi
  | .or phi psi => evalQF M env phi \/ evalQF M env psi
  | .imp phi psi => evalQF M env phi -> evalQF M env psi

/-- Evaluation of a substituted formula equals evaluation under the composed assignment. -/
theorem evalQF_subst {sig : Sig} {V W : Type} (M : Struct sig) (env : W -> M.Carrier)
    (sigma : V -> Term sig W) (phi : QFForm sig V) :
    evalQF M env (phi.subst sigma) <-> evalQF M (fun v => evalTerm M env (sigma v)) phi := by
  induction phi with
  | top => exact Iff.rfl
  | bot => exact Iff.rfl
  | eq t u => simp only [QFForm.subst, evalQF, evalTerm_subst]
  | neg _ ih => simp only [QFForm.subst, evalQF]; exact not_congr ih
  | and _ _ ih1 ih2 => simp only [QFForm.subst, evalQF]; exact and_congr ih1 ih2
  | or _ _ ih1 ih2 => simp only [QFForm.subst, evalQF]; exact or_congr ih1 ih2
  | imp _ _ ih1 ih2 => simp only [QFForm.subst, evalQF]; exact imp_congr ih1 ih2

/-- Evaluation of a renamed formula equals evaluation under the precomposed assignment. -/
theorem evalQF_mapVar {sig : Sig} {V W : Type} (M : Struct sig) (env : W -> M.Carrier)
    (g : V -> W) (phi : QFForm sig V) :
    evalQF M env (phi.mapVar g) <-> evalQF M (fun v => env (g v)) phi := by
  induction phi with
  | top => exact Iff.rfl
  | bot => exact Iff.rfl
  | eq t u => simp only [QFForm.mapVar, evalQF, evalTerm_mapVar]
  | neg _ ih => simp only [QFForm.mapVar, evalQF]; exact not_congr ih
  | and _ _ ih1 ih2 => simp only [QFForm.mapVar, evalQF]; exact and_congr ih1 ih2
  | or _ _ ih1 ih2 => simp only [QFForm.mapVar, evalQF]; exact or_congr ih1 ih2
  | imp _ _ ih1 ih2 => simp only [QFForm.mapVar, evalQF]; exact imp_congr ih1 ih2

/-- Evaluation of a quantifier-free formula depends only on assignment values on `phi.varList`. -/
theorem evalQF_congr_on_vars {sig : Sig} {V : Type} (M : Struct sig)
    (env1 env2 : V -> M.Carrier) (phi : QFForm sig V)
    (h : forall v, Membership.mem phi.varList v -> env1 v = env2 v) :
    evalQF M env1 phi <-> evalQF M env2 phi := by
  induction phi with
  | top => exact Iff.rfl
  | bot => exact Iff.rfl
  | eq t u =>
    simp only [evalQF]
    rw [evalTerm_congr_on_vars M env1 env2 t (fun v hv => h v (List.mem_append_left _ hv)),
        evalTerm_congr_on_vars M env1 env2 u (fun v hv => h v (List.mem_append_right _ hv))]
  | neg _ ih => exact not_congr (ih h)
  | and _ _ ih1 ih2 =>
    exact and_congr (ih1 (fun v hv => h v (List.mem_append_left _ hv)))
      (ih2 (fun v hv => h v (List.mem_append_right _ hv)))
  | or _ _ ih1 ih2 =>
    exact or_congr (ih1 (fun v hv => h v (List.mem_append_left _ hv)))
      (ih2 (fun v hv => h v (List.mem_append_right _ hv)))
  | imp _ _ ih1 ih2 =>
    exact imp_congr (ih1 (fun v hv => h v (List.mem_append_left _ hv)))
      (ih2 (fun v hv => h v (List.mem_append_right _ hv)))

/-- Semantics of finite conjunction `QFForm.conj`. -/
theorem evalQF_conj {sig : Sig} {V : Type} (M : Struct sig) (env : V -> M.Carrier)
    (phis : List (QFForm sig V)) :
    evalQF M env (QFForm.conj phis) <->
      (forall phi, Membership.mem phis phi -> evalQF M env phi) := by
  induction phis with
  | nil => simp [QFForm.conj, evalQF]
  | cons a rest ih =>
    simp only [QFForm.conj, evalQF, ih, List.mem_cons]
    constructor
    . intro h phi hphi
      cases hphi with
      | inl heq => rw [heq]; exact h.1
      | inr hmem => exact h.2 phi hmem
    . intro hall
      exact And.intro (hall a (Or.inl rfl)) (fun phi hmem => hall phi (Or.inr hmem))

/-- Semantics of finite disjunction `QFForm.disj`. -/
theorem evalQF_disj {sig : Sig} {V : Type} (M : Struct sig) (env : V -> M.Carrier)
    (phis : List (QFForm sig V)) :
    evalQF M env (QFForm.disj phis) <->
      (Exists fun phi => Membership.mem phis phi /\ evalQF M env phi) := by
  induction phis with
  | nil => simp [QFForm.disj, evalQF]
  | cons a rest ih =>
    simp only [QFForm.disj, evalQF, ih, List.mem_cons]
    constructor
    . intro h
      cases h with
      | inl ha => exact Exists.intro a (And.intro (Or.inl rfl) ha)
      | inr hrest =>
        cases hrest with
        | intro phi hp => exact Exists.intro phi (And.intro (Or.inr hp.1) hp.2)
    . intro h
      cases h with
      | intro phi hp =>
        cases hp.1 with
        | inl heq => rw [heq] at hp; exact Or.inl hp.2
        | inr hmem => exact Or.inr (Exists.intro phi (And.intro hmem hp.2))

/-- Semantic EUF validity of a quantifier-free formula across all structures and assignments. -/
def EUFValid {sig : Sig} {V : Type} (phi : QFForm sig V) : Prop :=
  forall (M : Struct sig) (env : V -> M.Carrier), evalQF M env phi

/-- Semantic EUF entailment between quantifier-free formulas. -/
def EUFEntails {sig : Sig} {V : Type} (phi psi : QFForm sig V) : Prop :=
  forall (M : Struct sig) (env : V -> M.Carrier), evalQF M env phi -> evalQF M env psi

/-- Semantic EUF equivalence between quantifier-free formulas. -/
def EUFEquiv {sig : Sig} {V : Type} (phi psi : QFForm sig V) : Prop :=
  forall (M : Struct sig) (env : V -> M.Carrier), evalQF M env phi <-> evalQF M env psi

/-- A `sig`-embedding between two `sig`-structures `M` and `N`: an injective homomorphism
preserving all function interpretations (hence all quantifier-free literals). -/
structure Emb {sig : Sig} (M N : Struct sig) where
  -- Underlying map on carriers.
  fn : M.Carrier -> N.Carrier
  -- Injectivity (preserves all disequalities `a != b`).
  inj : forall x y, fn x = fn y -> x = y
  -- Homomorphism property (preserves all function interpretations `f(a_1..a_n) = b`).
  map_interp : forall f args, fn (M.interp f args) = N.interp f (fun i => fn (args i))

/-- Identity embedding on any `sig`-structure. -/
def Emb.refl {sig : Sig} (M : Struct sig) : Emb M M where
  fn := id
  inj := fun _ _ h => h
  map_interp := fun _ _ => rfl

/-- Composition of two `sig`-embeddings. -/
def Emb.trans {sig : Sig} {M N P : Struct sig} (e1 : Emb M N) (e2 : Emb N P) : Emb M P where
  fn := fun x => e2.fn (e1.fn x)
  inj := fun _ _ h => e1.inj _ _ (e2.inj _ _ h)
  map_interp := fun f args => by rw [e1.map_interp, e2.map_interp]

/-- Embeddings commute with term evaluation. -/
theorem emb_evalTerm {sig : Sig} {V : Type} {M N : Struct sig} (mu : Emb M N)
    (env : V -> M.Carrier) : (t : Term sig V) ->
    mu.fn (evalTerm M env t) = evalTerm N (fun v => mu.fn (env v)) t
  | .var _ => rfl
  | .app f args => by
    unfold evalTerm; rw [mu.map_interp]; congr; funext i; exact emb_evalTerm mu env (args i)

/-- Embeddings preserve and reflect truth of every quantifier-free formula. -/
theorem emb_evalQF {sig : Sig} {V : Type} {M N : Struct sig} (mu : Emb M N)
    (env : V -> M.Carrier) (phi : QFForm sig V) :
    evalQF M env phi <-> evalQF N (fun v => mu.fn (env v)) phi := by
  induction phi with
  | top => exact Iff.rfl
  | bot => exact Iff.rfl
  | eq t u =>
    simp only [evalQF, <- emb_evalTerm mu env t, <- emb_evalTerm mu env u]
    exact Iff.intro (fun h => congrArg mu.fn h) (mu.inj _ _)
  | neg _ ih => exact not_congr ih
  | and _ _ ih1 ih2 => exact and_congr ih1 ih2
  | or _ _ ih1 ih2 => exact or_congr ih1 ih2
  | imp _ _ ih1 ih2 => exact imp_congr ih1 ih2

/-- Satisfaction of the flat Robinson Diagram `Delta_Sigma(M)` by an expansion `(N, mu)`:
all true flat positive equalities `f(a_1..a_n) = M.interp f a` and negative disequalities
`a != b` of `M` hold in `N` under `mu`. -/
def DiagSatisfies {sig : Sig} (M N : Struct sig) (mu : M.Carrier -> N.Carrier) : Prop :=
  (forall f args, N.interp f (fun i => mu (args i)) = mu (M.interp f args)) /\
  (forall a b, Not (a = b) -> Not (mu a = mu b))

/-- **Robinson Diagram Lemma (Paper Sec. 2 & Sec. 5):**
An expansion `(N, mu)` satisfies the flat diagram `Delta_Sigma(M)` if and only if `mu` is a
`sig`-embedding of `M` into `N`. -/
theorem robinson_diagram_lemma {sig : Sig} (M N : Struct sig) (mu : M.Carrier -> N.Carrier) :
    DiagSatisfies M N mu <-> Exists fun e : Emb M N => e.fn = mu := by
  constructor
  . intro h
    refine Exists.intro {
      fn := mu
      inj := fun x y hxy => Classical.byContradiction (fun hne => h.2 x y hne hxy)
      map_interp := fun f args => (h.1 f args).symm
    } rfl
  . intro h
    cases h with
    | intro e he =>
      subst he
      exact And.intro (fun f args => (e.map_interp f args).symm)
        (fun a b hne hEq => hne (e.inj a b hEq))

/-! ## Section 3: Residues, Uniform Interpolants, Lemma 5.1 (<=), and Remark 2.1 -/

/-- A quantifier-free formula `theta(z, y)` is a residue of `Exists e. phi(e, z)` in EUF
iff `EUF |= phi(e, z) -> theta(z, y)`. -/
def IsEUFResidue {sig : Sig} {E Z Y : Type}
    (phi : QFForm sig (Sum E Z)) (theta : QFForm sig (Sum Z Y)) : Prop :=
  forall (M : Struct sig) (rhoE : E -> M.Carrier) (rhoZ : Z -> M.Carrier) (rhoY : Y -> M.Carrier),
    evalQF M (Sum.elim rhoE rhoZ) phi -> evalQF M (Sum.elim rhoZ rhoY) theta

/-- A quantifier-free formula `psi(z)` is an EUF uniform interpolant (cover) of
`Exists e. phi(e, z)` iff `psi` is implied by `Exists e. phi(e, z)` and implies every residue
`theta(z, y)` over any extra variable type `Y`. -/
def IsEUFUniformInterpolant {sig : Sig} {E Z : Type}
    (phi : QFForm sig (Sum E Z)) (psi : QFForm sig Z) : Prop :=
  (forall (M : Struct sig) (rhoE : E -> M.Carrier) (rhoZ : Z -> M.Carrier),
    evalQF M (Sum.elim rhoE rhoZ) phi -> evalQF M rhoZ psi) /\
  (forall (Y : Type) (theta : QFForm sig (Sum Z Y)),
    IsEUFResidue phi theta ->
    forall (M : Struct sig) (rhoZ : Z -> M.Carrier) (rhoY : Y -> M.Carrier),
      evalQF M rhoZ psi -> evalQF M (Sum.elim rhoZ rhoY) theta)

/-- Uniqueness of EUF uniform interpolants up to EUF equivalence (Paper Sec. 2.1). -/
theorem ui_unique {sig : Sig} {E Z : Type} {phi : QFForm sig (Sum E Z)} {psi1 psi2 : QFForm sig Z}
    (h1 : IsEUFUniformInterpolant phi psi1) (h2 : IsEUFUniformInterpolant phi psi2) :
    EUFEquiv psi1 psi2 := by
  intro M rhoZ
  let injZ : Z -> Sum Z Empty := fun z => Sum.inl z
  have hres2 : IsEUFResidue phi (psi2.mapVar injZ) := by
    intro M' rhoE rhoZ' _ hphi; rw [evalQF_mapVar]; exact h2.1 M' rhoE rhoZ' hphi
  have hres1 : IsEUFResidue phi (psi1.mapVar injZ) := by
    intro M' rhoE rhoZ' _ hphi; rw [evalQF_mapVar]; exact h1.1 M' rhoE rhoZ' hphi
  constructor
  . intro h
    have h' := h1.2 Empty (psi2.mapVar injZ) hres2 M rhoZ Empty.elim h
    rwa [evalQF_mapVar] at h'
  . intro h
    have h' := h2.2 Empty (psi1.mapVar injZ) hres1 M rhoZ Empty.elim h
    rwa [evalQF_mapVar] at h'

/-- Any formula EUF-equivalent to a uniform interpolant is also a uniform interpolant. -/
theorem ui_of_equiv {sig : Sig} {E Z : Type} {phi : QFForm sig (Sum E Z)} {psi1 psi2 : QFForm sig Z}
    (h1 : IsEUFUniformInterpolant phi psi1) (heq : EUFEquiv psi1 psi2) :
    IsEUFUniformInterpolant phi psi2 := by
  refine And.intro (fun M rhoE rhoZ hphi => (heq M rhoZ).mp (h1.1 M rhoE rhoZ hphi)) ?_
  intro Y theta hres M rhoZ rhoY hpsi2
  exact h1.2 Y theta hres M rhoZ rhoY ((heq M rhoZ).mpr hpsi2)

/-- Uniform interpolants are preserved under semantic equivalence of the existential body. -/
theorem ui_of_exists_equiv {sig : Sig} {E1 E2 Z : Type}
    {phi1 : QFForm sig (Sum E1 Z)} {phi2 : QFForm sig (Sum E2 Z)} {psi : QFForm sig Z}
    (heq : forall (M : Struct sig) (rhoZ : Z -> M.Carrier),
      (Exists fun rhoE1 => evalQF M (Sum.elim rhoE1 rhoZ) phi1) <->
      (Exists fun rhoE2 => evalQF M (Sum.elim rhoE2 rhoZ) phi2))
    (h1 : IsEUFUniformInterpolant phi1 psi) :
    IsEUFUniformInterpolant phi2 psi := by
  refine And.intro ?_ ?_
  . intro M rhoE2 rhoZ hphi2
    cases (heq M rhoZ).mpr (Exists.intro rhoE2 hphi2) with
    | intro rhoE1 hphi1 => exact h1.1 M rhoE1 rhoZ hphi1
  . intro Y theta hres2 M rhoZ rhoY hpsi
    have hres1 : IsEUFResidue phi1 theta := by
      intro M' rhoE1 rhoZ' rhoY' hphi1
      cases (heq M' rhoZ').mp (Exists.intro rhoE1 hphi1) with
      | intro rhoE2 hphi2 => exact hres2 M' rhoE2 rhoZ' rhoY' hphi2
    exact h1.2 Y theta hres1 M rhoZ rhoY hpsi

/-- Every uniform interpolant `psi(z)` serves as an ordinary Craig interpolant for every
entailment `EUF |= phi(e, z) -> phi'(z, y)` independently of `phi'` (Paper Sec. 2.1). -/
theorem ui_implies_craig_interpolant {sig : Sig} {E Z Y : Type}
    {phi : QFForm sig (Sum E Z)} {psi : QFForm sig Z}
    (hui : IsEUFUniformInterpolant phi psi) (phi' : QFForm sig (Sum Z Y))
    (hent : IsEUFResidue phi phi') :
    (forall M rhoE rhoZ, evalQF M (Sum.elim rhoE rhoZ) phi -> evalQF M rhoZ psi) /\
    (forall M rhoZ rhoY, evalQF M rhoZ psi -> evalQF M (Sum.elim rhoZ rhoY) phi') :=
  And.intro hui.1 (hui.2 Y phi' hent)

/-- Uniform interpolants commute with binary disjunction (Paper Sec. 2.2). -/
theorem ui_disj {sig : Sig} {E Z : Type}
    {phi1 phi2 : QFForm sig (Sum E Z)} {psi1 psi2 : QFForm sig Z}
    (h1 : IsEUFUniformInterpolant phi1 psi1) (h2 : IsEUFUniformInterpolant phi2 psi2) :
    IsEUFUniformInterpolant (.or phi1 phi2) (.or psi1 psi2) := by
  refine And.intro ?_ ?_
  . intro M rhoE rhoZ hor
    cases hor with
    | inl hp1 => exact Or.inl (h1.1 M rhoE rhoZ hp1)
    | inr hp2 => exact Or.inr (h2.1 M rhoE rhoZ hp2)
  . intro Y theta hres M rhoZ rhoY hor
    have hres1 : IsEUFResidue phi1 theta := fun M' rE rZ rY hp1 => hres M' rE rZ rY (Or.inl hp1)
    have hres2 : IsEUFResidue phi2 theta := fun M' rE rZ rY hp2 => hres M' rE rZ rY (Or.inr hp2)
    cases hor with
    | inl hp1 => exact h1.2 Y theta hres1 M rhoZ rhoY hp1
    | inr hp2 => exact h2.2 Y theta hres2 M rhoZ rhoY hp2

/-- Uniform interpolants commute with finite disjunctions (Paper Sec. 2.2). -/
theorem ui_disjList {sig : Sig} {E Z : Type} :
    forall (pairs : List (Prod (QFForm sig (Sum E Z)) (QFForm sig Z))),
      (forall p, Membership.mem pairs p -> IsEUFUniformInterpolant p.1 p.2) ->
      IsEUFUniformInterpolant (QFForm.disj (pairs.map Prod.fst))
        (QFForm.disj (pairs.map Prod.snd))
  | [], _ => And.intro (fun _ _ _ h => h) (fun _ _ _ _ _ _ h => False.elim h)
  | p :: rest, hall => by
    simp only [List.map_cons, QFForm.disj]
    exact ui_disj (hall p (List.mem_cons_self ..))
      (ui_disjList rest (fun q hq => hall q (List.mem_cons_of_mem _ hq)))

/-- Cover-by-Extensions property (conditions (i) and (ii) of Paper Lemma 5.1) for `psi(z)` with
respect to `Exists e. phi(e, z)` in EUF. -/
def HasCoverByExtensions {sig : Sig} {E Z : Type}
    (phi : QFForm sig (Sum E Z)) (psi : QFForm sig Z) : Prop :=
  (forall (M : Struct sig) (rhoE : E -> M.Carrier) (rhoZ : Z -> M.Carrier),
    evalQF M (Sum.elim rhoE rhoZ) phi -> evalQF M rhoZ psi) /\
  (forall (M : Struct sig) (rhoZ : Z -> M.Carrier),
    evalQF M rhoZ psi ->
    Exists fun N : Struct sig =>
      Exists fun mu : Emb M N =>
        Exists fun rhoE : E -> N.Carrier =>
          evalQF N (Sum.elim rhoE (fun z => mu.fn (rhoZ z))) phi)

/-- **Lemma 5.1 (Sufficiency Direction, `<=`, Paper Lemma 5.1):**
If `psi(z)` satisfies Cover-by-Extensions conditions (i) and (ii) for `Exists e. phi(e, z)`,
then `psi(z)` is an EUF uniform interpolant of `Exists e. phi(e, z)`.
(The converse `=>` for EUF is proved constructively without compactness in Module 2 from
Theorem 5.1 and uniqueness of uniform interpolants.) -/
theorem lemma5_1_cover_by_extensions_suff {sig : Sig} {E Z : Type}
    {phi : QFForm sig (Sum E Z)} {psi : QFForm sig Z}
    (hcbe : HasCoverByExtensions phi psi) :
    IsEUFUniformInterpolant phi psi := by
  refine And.intro hcbe.1 ?_
  intro Y theta hres M rhoZ rhoY hpsi
  cases hcbe.2 M rhoZ hpsi with
  | intro N hN =>
    cases hN with
    | intro mu hmu =>
      cases hmu with
      | intro rhoE hphiN =>
        have hthetaN := hres N rhoE (fun z => mu.fn (rhoZ z)) (fun y => mu.fn (rhoY y)) hphiN
        have hfun : (fun v : Sum Z Y => mu.fn (Sum.elim rhoZ rhoY v)) =
            Sum.elim (fun z => mu.fn (rhoZ z)) (fun y => mu.fn (rhoY y)) := by
          funext v; cases v <;> rfl
        rw [<- hfun] at hthetaN
        exact (emb_evalQF mu (Sum.elim rhoZ rhoY) theta).mpr hthetaN

/-- **Remark 2.1 (Function-Symbol Elimination Reduced to Variable Elimination):**
For any `k`-ary extra function symbol abstracted at `m` argument tuples `t : Fin m -> Fin k -> Term sig Z`
by fresh variables `e : Fin m` and an `f`-free formula `psi(e, z)`, existential quantification over
`f` and `e` satisfying `f(t_i) = e_i /\ psi(e, z)` is semantically equivalent to existential
quantification over `e` alone satisfying the congruence constraints `(t_i = t_j -> e_i = e_j) /\ psi(e, z)`. -/
theorem remark2_1_function_symbol_elimination {sig : Sig} {Z : Type} {m k : Nat}
    (t : Fin m -> Fin k -> Term sig Z) (psi : QFForm sig (Sum (Fin m) Z))
    (M : Struct sig) (rhoZ : Z -> M.Carrier) :
    (Exists fun fInterp : (Fin k -> M.Carrier) -> M.Carrier =>
      Exists fun rhoE : Fin m -> M.Carrier =>
        (forall i : Fin m, fInterp (fun r => evalTerm M rhoZ (t i r)) = rhoE i) /\
        evalQF M (Sum.elim rhoE rhoZ) psi) <->
    (Exists fun rhoE : Fin m -> M.Carrier =>
      (forall i j : Fin m,
        (forall r : Fin k, evalTerm M rhoZ (t i r) = evalTerm M rhoZ (t j r)) ->
        rhoE i = rhoE j) /\
      evalQF M (Sum.elim rhoE rhoZ) psi) := by
  constructor
  . intro h
    cases h with
    | intro fInterp hf =>
      cases hf with
      | intro rhoE hr =>
        refine Exists.intro rhoE (And.intro ?_ hr.2)
        intro i j heq
        have harg : (fun r => evalTerm M rhoZ (t i r)) = (fun r => evalTerm M rhoZ (t j r)) := by
          funext r; exact heq r
        rw [<- hr.1 i, <- hr.1 j, harg]
  . intro h
    cases h with
    | intro rhoE hr =>
      letI := Classical.propDecidable
      have d0 : M.Carrier := Classical.choice M.nonempty
      let fInterp : (Fin k -> M.Carrier) -> M.Carrier := fun x =>
        if h : Exists fun i : Fin m => (fun r => evalTerm M rhoZ (t i r)) = x then
          rhoE (Classical.choose h)
        else
          d0
      refine Exists.intro fInterp (Exists.intro rhoE (And.intro ?_ hr.2))
      intro i
      have hex : Exists fun j : Fin m =>
          (fun r => evalTerm M rhoZ (t j r)) = (fun r => evalTerm M rhoZ (t i r)) :=
        Exists.intro i rfl
      dsimp only [fInterp]
      by_cases hcond : Exists fun j : Fin m =>
          (fun r => evalTerm M rhoZ (t j r)) = (fun r => evalTerm M rhoZ (t i r))
      . simp only [hcond, dite_true]
        have hspec := Classical.choose_spec hcond
        exact hr.1 (Classical.choose hcond) i (fun r => congrFun hspec r)
      . exact False.elim (hcond hex)

/-! ## Section 4: Flat Literals, DAG Definitions, Unravelling, DNF, and Flattening -/

/-- A flat function application `f(a_1, ..., a_n)` whose arguments are variables/atoms from `V`. -/
structure FlatApp (sig : Sig) (V : Type) where
  -- Function symbol `f`.
  sym : sig.Sym
  -- Argument variables `a_1, ..., a_n`.
  args : Fin (sig.arity sym) -> V

/-- Constructive decidable equality on `FlatApp sig V`. -/
def flatAppDecEq {sig : Sig} {V : Type} [DecidableEq V] :
    (t u : FlatApp sig V) -> Decidable (t = u)
  | FlatApp.mk f a, FlatApp.mk g b =>
    match decEq f g with
    | isFalse hfg => isFalse (fun h => hfg (by cases h; rfl))
    | isTrue hfg => by
      subst hfg
      refine match finDecForall (fun i => a i = b i) (fun i => decEq (a i) (b i)) with
      | isTrue hall => isTrue (by congr; funext i; exact hall i)
      | isFalse hall => isFalse (fun h => hall (fun i => by cases h; rfl))

/-- `DecidableEq` instance for `FlatApp sig V`. -/
instance instDecidableEqFlatApp {sig : Sig} {V : Type} [DecidableEq V] :
    DecidableEq (FlatApp sig V) := flatAppDecEq

/-- Rename variables inside a `FlatApp`. -/
def FlatApp.mapVar {sig : Sig} {V W : Type} (g : V -> W) (t : FlatApp sig V) : FlatApp sig W :=
  FlatApp.mk t.sym (fun i => g (t.args i))

/-- Convert a `FlatApp` to a general `Term`. -/
def FlatApp.toTerm {sig : Sig} {V : Type} (t : FlatApp sig V) : Term sig V :=
  .app t.sym (fun i => .var (t.args i))

/-- Evaluate a `FlatApp` in structure `M` under assignment `env`. -/
def evalFlatApp {sig : Sig} {V : Type} (M : Struct sig) (env : V -> M.Carrier)
    (t : FlatApp sig V) : M.Carrier :=
  M.interp t.sym (fun i => env (t.args i))

/-- `evalFlatApp` agrees with `evalTerm` on `FlatApp.toTerm`. -/
theorem evalFlatApp_eq_evalTerm {sig : Sig} {V : Type} (M : Struct sig) (env : V -> M.Carrier)
    (t : FlatApp sig V) : evalFlatApp M env t = evalTerm M env t.toTerm := rfl

/-- A flat term: either a single variable `a` or a flat application `f(a_1, ..., a_n)`. -/
inductive FlatTerm (sig : Sig) (V : Type) : Type where
  -- Single variable or constant.
  | var (v : V)
  -- Flat function application.
  | app (t : FlatApp sig V)
  deriving DecidableEq

/-- Rename variables inside a `FlatTerm`. -/
def FlatTerm.mapVar {sig : Sig} {V W : Type} (g : V -> W) : FlatTerm sig V -> FlatTerm sig W
  | .var v => .var (g v)
  | .app t => .app (t.mapVar g)

/-- Convert a `FlatTerm` to a general `Term`. -/
def FlatTerm.toTerm {sig : Sig} {V : Type} : FlatTerm sig V -> Term sig V
  | .var v => .var v
  | .app t => t.toTerm

/-- Evaluate a `FlatTerm` in structure `M` under assignment `env`. -/
def evalFlatTerm {sig : Sig} {V : Type} (M : Struct sig) (env : V -> M.Carrier) :
    FlatTerm sig V -> M.Carrier
  | .var v => env v
  | .app t => evalFlatApp M env t

/-- `evalFlatTerm` agrees with `evalTerm` on `FlatTerm.toTerm`. -/
theorem evalFlatTerm_eq_evalTerm {sig : Sig} {V : Type} (M : Struct sig) (env : V -> M.Carrier)
    (t : FlatTerm sig V) : evalFlatTerm M env t = evalTerm M env t.toTerm := by
  cases t <;> rfl

/-- Variables occurring in a `FlatTerm`. -/
def FlatTerm.varList {sig : Sig} {V : Type} : FlatTerm sig V -> List V
  | .var v => [v]
  | .app t => finToList t.args

/-- Membership in `FlatTerm.toTerm.varList` coincides with membership in `FlatTerm.varList`. -/
theorem mem_varList_flatTerm_toTerm {sig : Sig} {V : Type} (t : FlatTerm sig V) (v : V) :
    Membership.mem t.toTerm.varList v <-> Membership.mem t.varList v := by
  cases t with
  | var w => exact Iff.rfl
  | app a =>
    simp only [FlatTerm.toTerm, FlatApp.toTerm, mem_varList_app, FlatTerm.varList, mem_finToList]
    simp only [Term.varList, List.mem_singleton]
    constructor
    . intro h; cases h with | intro i hi => exact Exists.intro i hi.symm
    . intro h; cases h with | intro i hi => exact Exists.intro i hi.symm

/-- A flat literal (Paper Eq. (2.1)): `f(a_1..a_n) = b`, `a = b`, or `a != b`. -/
inductive FlatLit (sig : Sig) (V : Type) : Type where
  -- Functional equality `f(a_1, ..., a_n) = rhs`.
  | appEq (t : FlatApp sig V) (rhs : V)
  -- Variable equality `a = b`.
  | varEq (a b : V)
  -- Variable disequality `a != b`.
  | varNeq (a b : V)
  deriving DecidableEq

/-- Rename variables inside a `FlatLit`. -/
def FlatLit.mapVar {sig : Sig} {V W : Type} (g : V -> W) : FlatLit sig V -> FlatLit sig W
  | .appEq t rhs => .appEq (t.mapVar g) (g rhs)
  | .varEq a b => .varEq (g a) (g b)
  | .varNeq a b => .varNeq (g a) (g b)

/-- Convert a `FlatLit` to a quantifier-free formula. -/
def FlatLit.toQF {sig : Sig} {V : Type} : FlatLit sig V -> QFForm sig V
  | .appEq t rhs => .eq t.toTerm (.var rhs)
  | .varEq a b => .eq (.var a) (.var b)
  | .varNeq a b => .neg (.eq (.var a) (.var b))

/-- Evaluate a `FlatLit` in structure `M` under assignment `env`. -/
def evalFlatLit {sig : Sig} {V : Type} (M : Struct sig) (env : V -> M.Carrier) :
    FlatLit sig V -> Prop
  | .appEq t rhs => evalFlatApp M env t = env rhs
  | .varEq a b => env a = env b
  | .varNeq a b => Not (env a = env b)

/-- `evalFlatLit` agrees with `evalQF` on `FlatLit.toQF`. -/
theorem evalFlatLit_eq_evalQF {sig : Sig} {V : Type} (M : Struct sig) (env : V -> M.Carrier)
    (l : FlatLit sig V) : evalFlatLit M env l <-> evalQF M env l.toQF := by
  cases l <;> exact Iff.rfl

/-- Evaluation of a renamed `FlatLit`. -/
theorem evalFlatLit_mapVar {sig : Sig} {V W : Type} (M : Struct sig) (env : W -> M.Carrier)
    (g : V -> W) (l : FlatLit sig V) :
    evalFlatLit M env (l.mapVar g) <-> evalFlatLit M (fun v => env (g v)) l := by
  cases l <;> exact Iff.rfl

/-- Variables occurring in a `FlatLit`. -/
def FlatLit.varList {sig : Sig} {V : Type} : FlatLit sig V -> List V
  | .appEq t rhs => rhs :: finToList t.args
  | .varEq a b => [a, b]
  | .varNeq a b => [a, b]

/-- Membership in `FlatLit.toQF.varList` coincides with membership in `FlatLit.varList`. -/
theorem mem_varList_flatLit_toQF {sig : Sig} {V : Type} (l : FlatLit sig V) (v : V) :
    Membership.mem l.toQF.varList v <-> Membership.mem l.varList v := by
  cases l with
  | appEq t rhs =>
    simp only [FlatLit.toQF, QFForm.varList, List.mem_append, FlatApp.toTerm, mem_varList_app,
      FlatLit.varList, List.mem_cons, mem_finToList]
    simp only [Term.varList, List.mem_singleton]
    constructor
    . intro h
      cases h with
      | inl hi =>
        cases hi with | intro i hvi => exact Or.inr (Exists.intro i hvi.symm)
      | inr hr => exact Or.inl hr
    . intro h
      cases h with
      | inl hr => exact Or.inr hr
      | inr hi =>
        cases hi with | intro i hvi => exact Or.inl (Exists.intro i hvi.symm)
  | varEq a b =>
    simp [FlatLit.toQF, QFForm.varList, Term.varList, FlatLit.varList]
  | varNeq a b =>
    simp [FlatLit.toQF, QFForm.varList, Term.varList, FlatLit.varList]

/-- Evaluation of a `FlatLit` depends only on assignment values on `l.varList`. -/
theorem evalFlatLit_congr_on_vars {sig : Sig} {V : Type} (M : Struct sig)
    (env1 env2 : V -> M.Carrier) (l : FlatLit sig V)
    (h : forall v, Membership.mem l.varList v -> env1 v = env2 v) :
    evalFlatLit M env1 l <-> evalFlatLit M env2 l := by
  rw [evalFlatLit_eq_evalQF, evalFlatLit_eq_evalQF]
  exact evalQF_congr_on_vars M env1 env2 l.toQF
    (fun v hv => h v ((mem_varList_flatLit_toQF l v).mp hv))

/-- Satisfaction of a list (conjunction) of flat literals. -/
def evalFlatList {sig : Sig} {V : Type} (M : Struct sig) (env : V -> M.Carrier)
    (ls : List (FlatLit sig V)) : Prop :=
  forall l, Membership.mem ls l -> evalFlatLit M env l

/-- Convert a list of flat literals to a `QFForm` conjunction. -/
def flatListToQF {sig : Sig} {V : Type} (ls : List (FlatLit sig V)) : QFForm sig V :=
  QFForm.conj (ls.map FlatLit.toQF)

/-- `evalFlatList` agrees with `evalQF` on `flatListToQF`. -/
theorem evalFlatList_eq_evalQF {sig : Sig} {V : Type} (M : Struct sig) (env : V -> M.Carrier)
    (ls : List (FlatLit sig V)) :
    evalFlatList M env ls <-> evalQF M env (flatListToQF ls) := by
  unfold evalFlatList flatListToQF
  rw [evalQF_conj]
  constructor
  . intro h phi hphi
    rw [List.mem_map] at hphi
    cases hphi with
    | intro l hl => rw [<- hl.2]; exact (evalFlatLit_eq_evalQF M env l).mp (h l hl.1)
  . intro h l hl
    exact (evalFlatLit_eq_evalQF M env l).mpr (h l.toQF (List.mem_map_of_mem hl))

/-- A single explicit DAG definition `y_{yIdx} = rhs(y_earlier, z)` (Paper Sec. 2.3). -/
structure DagEntry (sig : Sig) (Z : Type) where
  -- Defined variable index `j` for `y_j`.
  yIdx : Nat
  -- Flat right-hand side over defined variables (`Sum.inl`) and parameters (`Sum.inr`).
  rhs : FlatTerm sig (Sum Nat Z)

/-- Auxiliary acyclicity check: every `y_k` in `t` belongs to `defined`. -/
def FlatTerm.onlyDefinedY {sig : Sig} {Z : Type} (defined : List Nat)
    (t : FlatTerm sig (Sum Nat Z)) : Prop :=
  forall k, Membership.mem t.varList (Sum.inl k) -> Membership.mem defined k

/-- Acyclicity and distinct-LHS well-formedness of a DAG definition list `delta`
(ordered oldest-first: each `y_i` depends only on strictly earlier `y`-variables and `z`). -/
def DagWFAux {sig : Sig} {Z : Type} : List Nat -> List (DagEntry sig Z) -> Prop
  | _, [] => True
  | defined, e :: rest =>
    Not (Membership.mem defined e.yIdx) /\ e.rhs.onlyDefinedY defined /\
    DagWFAux (e.yIdx :: defined) rest

/-- Well-formedness of a DAG `delta(y, z)`: starts with no previously defined `y`-variables. -/
def DagWF {sig : Sig} {Z : Type} (delta : List (DagEntry sig Z)) : Prop :=
  DagWFAux [] delta

/-- List of all `y`-indices defined by a DAG `delta`. -/
def dagDefinedYs {sig : Sig} {Z : Type} (delta : List (DagEntry sig Z)) : List Nat :=
  delta.map DagEntry.yIdx

/-- Semantic satisfaction of a DAG `delta(y, z)` under assignments `rhoY` and `rhoZ`. -/
def evalDag {sig : Sig} {Z : Type} (M : Struct sig)
    (rhoY : Nat -> M.Carrier) (rhoZ : Z -> M.Carrier) (delta : List (DagEntry sig Z)) : Prop :=
  forall e, Membership.mem delta e -> rhoY e.yIdx = evalFlatTerm M (Sum.elim rhoY rhoZ) e.rhs

/-- Recursively build the DAG unravelling substitution `sigma_delta` (Paper Sec. 2.3). -/
def dagSubstAux {sig : Sig} {Z : Type} :
    List (DagEntry sig Z) -> ((Sum Nat Z) -> Term sig (Sum Nat Z)) ->
    ((Sum Nat Z) -> Term sig (Sum Nat Z))
  | [], acc => acc
  | e :: rest, acc =>
    let val := e.rhs.toTerm.subst acc
    dagSubstAux rest (fun v => match v with
      | .inl k => if k = e.yIdx then val else acc (.inl k)
      | .inr z => acc (.inr z))

/-- The unravelling substitution `sigma_delta` associated to a DAG `delta`. -/
def dagSubst {sig : Sig} {Z : Type} (delta : List (DagEntry sig Z)) :
    (Sum Nat Z) -> Term sig (Sum Nat Z) :=
  dagSubstAux delta Term.var

/-- Helper: `dagSubstAux` preserves values on `k` not appearing in `dagDefinedYs delta`. -/
theorem dagSubstAux_not_mem {sig : Sig} {Z : Type} (delta : List (DagEntry sig Z))
    (acc : (Sum Nat Z) -> Term sig (Sum Nat Z)) (k : Nat)
    (hnot : Not (Membership.mem (dagDefinedYs delta) k)) :
    dagSubstAux delta acc (.inl k) = acc (.inl k) := by
  induction delta generalizing acc with
  | nil => rfl
  | cons e rest ih =>
    unfold dagSubstAux
    have hne : Not (k = e.yIdx) := fun h => hnot (by simp [dagDefinedYs, h])
    have hrest : Not (Membership.mem (dagDefinedYs rest) k) :=
      fun h => hnot (List.mem_cons_of_mem _ h)
    rw [ih _ hrest]; simp [hne]

/-- Helper: substituting `y`-free terms into a term yields a `y`-free term. -/
theorem term_subst_y_free {sig : Sig} {Z : Type}
    (acc : (Sum Nat Z) -> Term sig (Sum Nat Z)) : (t : Term sig (Sum Nat Z)) ->
    (forall v, Membership.mem t.varList v ->
      forall u, Membership.mem (acc v).varList u -> Exists fun z' => u = .inr z') ->
    forall u, Membership.mem (t.subst acc).varList u -> Exists fun z' => u = .inr z'
  | .var v, hv, u, hu => hv v (by simp [Term.varList]) u hu
  | .app f args, hv, u, hu => by
    unfold Term.subst at hu
    cases (mem_varList_app f _ u).mp hu with
    | intro i hi =>
      exact term_subst_y_free acc (args i)
        (fun v hvi => hv v ((mem_varList_app f args v).mpr (Exists.intro i hvi))) u hi

/-- Helper: `dagSubstAux` produces `y`-free terms on every variable in `defined` and all `z`. -/
theorem dagSubstAux_y_free {sig : Sig} {Z : Type} (defined : List Nat)
    (delta : List (DagEntry sig Z)) (acc : (Sum Nat Z) -> Term sig (Sum Nat Z))
    (hwf : DagWFAux defined delta)
    (hacc_z : forall z u, Membership.mem (acc (.inr z)).varList u -> Exists fun z' => u = .inr z')
    (hacc_d : forall k, Membership.mem defined k ->
      forall u, Membership.mem (acc (.inl k)).varList u -> Exists fun z' => u = .inr z') :
    (forall z u, Membership.mem (dagSubstAux delta acc (.inr z)).varList u ->
      Exists fun z' => u = .inr z') /\
    (forall k, (Membership.mem defined k \/ Membership.mem (dagDefinedYs delta) k) ->
      forall u, Membership.mem (dagSubstAux delta acc (.inl k)).varList u ->
        Exists fun z' => u = .inr z') := by
  induction delta generalizing defined acc with
  | nil =>
    refine And.intro hacc_z ?_
    intro k hk u hu
    cases hk with
    | inl hd => exact hacc_d k hd u hu
    | inr hnil => cases hnil
  | cons e rest ih =>
    have hfresh := hwf.1
    have honly := hwf.2.1
    have hwf_rest := hwf.2.2
    have hval_free : forall u, Membership.mem (e.rhs.toTerm.subst acc).varList u ->
        Exists fun z' => u = .inr z' := by
      apply term_subst_y_free acc e.rhs.toTerm
      intro v hv
      cases v with
      | inr z => exact hacc_z z
      | inl k => exact hacc_d k (honly k ((mem_varList_flatTerm_toTerm e.rhs (.inl k)).mp hv))
    let acc' : (Sum Nat Z) -> Term sig (Sum Nat Z) := fun v =>
      match v with
      | .inl k => if k = e.yIdx then e.rhs.toTerm.subst acc else acc (.inl k)
      | .inr z => acc (.inr z)
    have hacc'_d : forall k, Membership.mem (e.yIdx :: defined) k ->
        forall u, Membership.mem (acc' (.inl k)).varList u -> Exists fun z' => u = .inr z' := by
      intro k hk u hu
      simp only [acc'] at hu
      by_cases hke : k = e.yIdx
      . simp [hke] at hu; exact hval_free u hu
      . simp [hke] at hu
        cases List.mem_cons.mp hk with
        | inl heq => exact False.elim (hke heq)
        | inr hkd => exact hacc_d k hkd u hu
    have hih := ih (e.yIdx :: defined) acc' hwf_rest hacc_z hacc'_d
    refine And.intro hih.1 ?_
    intro k hk u hu
    apply hih.2 k _ u hu
    cases hk with
    | inl hkd => exact Or.inl (List.mem_cons_of_mem _ hkd)
    | inr hkdef =>
      cases List.mem_cons.mp hkdef with
      | inl heq => rw [heq]; exact Or.inl (List.mem_cons_self ..)
      | inr hkrest => exact Or.inr hkrest

/-- Auxiliary evaluation theorem for `dagSubstAux` under a DAG-satisfying assignment `rhoY`. -/
theorem eval_dagSubstAux_of_evalDag {sig : Sig} {Z : Type} (M : Struct sig)
    (rhoY : Nat -> M.Carrier) (rhoZ : Z -> M.Carrier)
    (defined : List Nat) (delta : List (DagEntry sig Z))
    (acc : (Sum Nat Z) -> Term sig (Sum Nat Z))
    (hwf : DagWFAux defined delta) (hdag : evalDag M rhoY rhoZ delta)
    (hacc_z : forall z, evalTerm M (Sum.elim rhoY rhoZ) (acc (.inr z)) = rhoZ z)
    (hacc_d : forall k, Membership.mem defined k ->
      evalTerm M (Sum.elim rhoY rhoZ) (acc (.inl k)) = rhoY k) :
    (forall z, evalTerm M (Sum.elim rhoY rhoZ) (dagSubstAux delta acc (.inr z)) = rhoZ z) /\
    (forall k, (Membership.mem defined k \/ Membership.mem (dagDefinedYs delta) k) ->
      evalTerm M (Sum.elim rhoY rhoZ) (dagSubstAux delta acc (.inl k)) = rhoY k) := by
  induction delta generalizing defined acc with
  | nil =>
    refine And.intro hacc_z ?_
    intro k hk
    cases hk with
    | inl hkd => exact hacc_d k hkd
    | inr hnil => cases hnil
  | cons e rest ih =>
    have honly := hwf.2.1
    have hwf_rest := hwf.2.2
    have he_sat := hdag e (List.mem_cons_self ..)
    have hrest_sat : evalDag M rhoY rhoZ rest := fun e' he' => hdag e' (List.mem_cons_of_mem _ he')
    have hval_eval : evalTerm M (Sum.elim rhoY rhoZ) (e.rhs.toTerm.subst acc) = rhoY e.yIdx := by
      rw [evalTerm_subst, he_sat, evalFlatTerm_eq_evalTerm]
      apply evalTerm_congr_on_vars
      intro v hv
      cases v with
      | inr z => exact hacc_z z
      | inl k => exact hacc_d k (honly k ((mem_varList_flatTerm_toTerm e.rhs (.inl k)).mp hv))
    let acc' : (Sum Nat Z) -> Term sig (Sum Nat Z) := fun v =>
      match v with
      | .inl k => if k = e.yIdx then e.rhs.toTerm.subst acc else acc (.inl k)
      | .inr z => acc (.inr z)
    have hacc'_d : forall k, Membership.mem (e.yIdx :: defined) k ->
        evalTerm M (Sum.elim rhoY rhoZ) (acc' (.inl k)) = rhoY k := by
      intro k hk
      simp only [acc']
      by_cases hke : k = e.yIdx
      . rw [hke]; simp [hval_eval]
      . simp [hke]
        cases List.mem_cons.mp hk with
        | inl heq => exact False.elim (hke heq)
        | inr hkd => exact hacc_d k hkd
    have hih := ih (e.yIdx :: defined) acc' hwf_rest hrest_sat hacc_z hacc'_d
    refine And.intro hih.1 ?_
    intro k hk
    apply hih.2 k
    cases hk with
    | inl hkd => exact Or.inl (List.mem_cons_of_mem _ hkd)
    | inr hkdef =>
      cases List.mem_cons.mp hkdef with
      | inl heq => rw [heq]; exact Or.inl (List.mem_cons_self ..)
      | inr hkrest => exact Or.inr hkrest

/-- Canonical evaluation of a well-formed DAG `delta(y, z)` in `M` under `rhoZ` (Paper Footnote 7). -/
noncomputable def evalDagWitness {sig : Sig} {Z : Type} (M : Struct sig) (rhoZ : Z -> M.Carrier)
    (delta : List (DagEntry sig Z)) : Nat -> M.Carrier :=
  fun k => evalTerm M (Sum.elim (fun _ => Classical.choice M.nonempty) rhoZ) (dagSubst delta (.inl k))

/-- Helper: no variable in `d` is redefined in `r` when `DagWFAux d r`. -/
theorem dagWFAux_no_redef {sig : Sig} {Z : Type} (d : List Nat) (r : List (DagEntry sig Z))
    (hr : DagWFAux d r) :
    forall k, Membership.mem d k -> Not (Membership.mem (dagDefinedYs r) k) := by
  induction r generalizing d with
  | nil => intro _ _ h; cases h
  | cons e' r' ihr =>
    intro k hkd hkmem
    cases List.mem_cons.mp hkmem with
    | inl heq => rw [heq] at hkd; exact hr.1 hkd
    | inr hkr' => exact ihr (e'.yIdx :: d) hr.2.2 k (List.mem_cons_of_mem _ hkd) hkr'

/-- Auxiliary lemma: `evalDagWitness` satisfies every entry in `delta`. -/
theorem evalDagWitness_aux {sig : Sig} {Z : Type} (M : Struct sig) (rhoZ : Z -> M.Carrier)
    (defined : List Nat) (delta : List (DagEntry sig Z))
    (acc : (Sum Nat Z) -> Term sig (Sum Nat Z))
    (hwf : DagWFAux defined delta)
    (hacc_z : forall z, acc (.inr z) = .var (.inr z))
    (hacc_d : forall k, Membership.mem defined k ->
      forall u, Membership.mem (acc (.inl k)).varList u -> Exists fun z' => u = .inr z') :
    let rhoY := fun k => evalTerm M (Sum.elim (fun _ => Classical.choice M.nonempty) rhoZ)
      (dagSubstAux delta acc (.inl k))
    evalDag M rhoY rhoZ delta := by
  induction delta generalizing defined acc with
  | nil => dsimp only; intro e he; cases he
  | cons e rest ih =>
    have hfresh := hwf.1
    have honly := hwf.2.1
    have hwf_rest := hwf.2.2
    let d0 := Classical.choice M.nonempty
    let val := e.rhs.toTerm.subst acc
    let acc' : (Sum Nat Z) -> Term sig (Sum Nat Z) := fun v =>
      match v with
      | .inl k => if k = e.yIdx then val else acc (.inl k)
      | .inr z => acc (.inr z)
    have hacc_z_free : forall z u, Membership.mem (acc (.inr z)).varList u ->
        Exists fun z' => u = .inr z' := by
      intro z u hu; rw [hacc_z z] at hu; simp [Term.varList] at hu; exact Exists.intro z hu
    have hval_free : forall u, Membership.mem val.varList u -> Exists fun z' => u = .inr z' := by
      have hsub := (dagSubstAux_y_free defined [e] acc (And.intro hfresh (And.intro honly trivial))
        hacc_z_free hacc_d).2 e.yIdx (Or.inr (by simp [dagDefinedYs]))
      simpa [dagSubstAux, val] using hsub
    have hacc'_d : forall k, Membership.mem (e.yIdx :: defined) k ->
        forall u, Membership.mem (acc' (.inl k)).varList u -> Exists fun z' => u = .inr z' := by
      intro k hk u hu
      simp only [acc'] at hu
      by_cases hke : k = e.yIdx
      . simp [hke] at hu; exact hval_free u hu
      . simp [hke] at hu
        cases List.mem_cons.mp hk with
        | inl heq => exact False.elim (hke heq)
        | inr hkd => exact hacc_d k hkd u hu
    have hrest_sat := ih (e.yIdx :: defined) acc' hwf_rest hacc_z hacc'_d
    dsimp only
    intro e' he'
    cases List.mem_cons.mp he' with
    | inl heq =>
      rw [heq]
      change evalTerm M (Sum.elim (fun _ => d0) rhoZ) (dagSubstAux rest acc' (.inl e.yIdx)) =
        evalFlatTerm M (Sum.elim (fun k => evalTerm M (Sum.elim (fun _ => d0) rhoZ)
          (dagSubstAux rest acc' (.inl k))) rhoZ) e.rhs
      have hnot_e := dagWFAux_no_redef (e.yIdx :: defined) rest hwf_rest e.yIdx (List.mem_cons_self ..)
      rw [dagSubstAux_not_mem rest acc' e.yIdx hnot_e]
      have hacc_e : acc' (.inl e.yIdx) = val := by simp [acc']
      rw [hacc_e]
      simp only [val, evalTerm_subst, evalFlatTerm_eq_evalTerm]
      apply evalTerm_congr_on_vars
      intro v hv
      cases v with
      | inr z => simp [hacc_z z, evalTerm]
      | inl k =>
        have hkd := honly k ((mem_varList_flatTerm_toTerm e.rhs (.inl k)).mp hv)
        have hkne : Not (k = e.yIdx) := fun h => by rw [h] at hkd; exact hfresh hkd
        have hnot_k := dagWFAux_no_redef (e.yIdx :: defined) rest hwf_rest k
          (List.mem_cons_of_mem _ hkd)
        simp only [Sum.elim_inl]
        rw [dagSubstAux_not_mem rest acc' k hnot_k]
        simp [acc', hkne]
    | inr hmem_rest => exact hrest_sat e' hmem_rest

/-- Every well-formed DAG `delta(y, z)` admits a unique witness assignment on `dagDefinedYs delta`
for any structure `M` and parameter assignment `rhoZ` (Paper Footnote 7). -/
theorem dag_unique_eval {sig : Sig} {Z : Type} (M : Struct sig) (rhoZ : Z -> M.Carrier)
    (delta : List (DagEntry sig Z)) (hwf : DagWF delta) :
    evalDag M (evalDagWitness M rhoZ delta) rhoZ delta /\
    (forall rhoY, evalDag M rhoY rhoZ delta ->
      forall k, Membership.mem (dagDefinedYs delta) k ->
        rhoY k = evalDagWitness M rhoZ delta k) := by
  refine And.intro ?_ ?_
  . exact evalDagWitness_aux M rhoZ [] delta Term.var hwf (fun _ => rfl) (fun _ h => by cases h)
  . intro rhoY hdag k hk
    have hev := (eval_dagSubstAux_of_evalDag M rhoY rhoZ [] delta Term.var hwf hdag
      (fun _ => rfl) (fun _ h => by cases h)).2 k (Or.inr hk)
    have hfree := (dagSubstAux_y_free [] delta Term.var hwf
      (fun z u hu => by simp [Term.varList] at hu; exact Exists.intro z hu)
      (fun _ h => by cases h)).2 k (Or.inr hk)
    unfold evalDagWitness dagSubst at *
    rw [<- hev]
    apply evalTerm_congr_on_vars
    intro u hu
    cases hfree u hu with
    | intro z' hz => rw [hz]; rfl

/-- Unravelling of a flat constraint `Phi(y, z)` along a DAG `delta(y, z)` into a quantifier-free
formula over parameters `Z` (Paper Eq. (2.2)). -/
def unravelFlatList {sig : Sig} {Z : Type} (defaultZ : Z)
    (delta : List (DagEntry sig Z)) (phi : List (FlatLit sig (Sum Nat Z))) : QFForm sig Z :=
  ((flatListToQF phi).subst (dagSubst delta)).mapVar
    (fun v => match v with | .inl _ => defaultZ | .inr z => z)

/-- Predicate stating that every `y`-variable occurring in `phi` is defined in `delta`. -/
def FlatListYDefined {sig : Sig} {Z : Type} (delta : List (DagEntry sig Z))
    (phi : List (FlatLit sig (Sum Nat Z))) : Prop :=
  forall l, Membership.mem phi l ->
    forall k, Membership.mem l.varList (Sum.inl k) -> Membership.mem (dagDefinedYs delta) k

/-- **DAG Unravelling Equivalence (Paper Sec. 2.3, Eq. (2.2)):**
For any well-formed DAG `delta(y, z)` and flat constraint `Phi(y, z)` whose `y`-variables are
defined in `delta`, `Exists y. (delta(y, z) /\ Phi(y, z))` is semantically equivalent to
`unravelFlatList defaultZ delta Phi`. -/
theorem dag_unravel_equiv {sig : Sig} {Z : Type} (defaultZ : Z)
    (delta : List (DagEntry sig Z)) (phi : List (FlatLit sig (Sum Nat Z)))
    (hwf : DagWF delta) (hdef : FlatListYDefined delta phi)
    (M : Struct sig) (rhoZ : Z -> M.Carrier) :
    (Exists fun rhoY : Nat -> M.Carrier =>
      evalDag M rhoY rhoZ delta /\ evalFlatList M (Sum.elim rhoY rhoZ) phi) <->
    evalQF M rhoZ (unravelFlatList defaultZ delta phi) := by
  have hfree := dagSubstAux_y_free [] delta Term.var hwf
    (fun z u hu => by simp [Term.varList] at hu; exact Exists.intro z hu) (fun _ h => by cases h)
  have hphi_vars : forall k, Membership.mem (flatListToQF phi).varList (Sum.inl k) ->
      Membership.mem (dagDefinedYs delta) k := by
    intro k hk
    have hconj : forall (fs : List (QFForm sig (Sum Nat Z))),
        Membership.mem (QFForm.conj fs).varList (Sum.inl k) ->
        Exists fun f => Membership.mem fs f /\ Membership.mem f.varList (Sum.inl k) := by
      intro fs; induction fs with
      | nil => intro h; cases h
      | cons a rest ih =>
        intro h; simp only [QFForm.conj, QFForm.varList, List.mem_append] at h
        cases h with
        | inl ha => exact Exists.intro a (And.intro (List.mem_cons_self ..) ha)
        | inr hr =>
          cases ih hr with
          | intro f hf => exact Exists.intro f (And.intro (List.mem_cons_of_mem _ hf.1) hf.2)
    cases hconj _ hk with
    | intro f hf =>
      rw [List.mem_map] at hf
      cases hf.1 with
      | intro l hl =>
        rw [<- hl.2] at hf
        exact hdef l hl.1 k ((mem_varList_flatLit_toQF l (.inl k)).mp hf.2)
  have hqf_strip : forall (rhoY : Nat -> M.Carrier),
      evalQF M rhoZ (unravelFlatList defaultZ delta phi) <->
      evalQF M (Sum.elim rhoY rhoZ) ((flatListToQF phi).subst (dagSubst delta)) := by
    intro rhoY
    unfold unravelFlatList
    rw [evalQF_mapVar]
    apply evalQF_congr_on_vars
    intro u hu
    have hsubst_var : forall (f : QFForm sig (Sum Nat Z)),
        (forall k, Membership.mem f.varList (Sum.inl k) -> Membership.mem (dagDefinedYs delta) k) ->
        Membership.mem (f.subst (dagSubst delta)).varList u ->
        Exists fun z' => u = .inr z' := by
      intro f; induction f with
      | top => intro _ h; cases h
      | bot => intro _ h; cases h
      | eq t1 t2 =>
        intro hf hmem
        simp only [QFForm.subst, QFForm.varList, List.mem_append] at hmem
        cases hmem with
        | inl h1 =>
          exact term_subst_y_free (dagSubst delta) t1 (fun v hv => by
            cases v with
            | inr z => exact hfree.1 z
            | inl k => exact hfree.2 k (Or.inr (hf k (List.mem_append_left _ hv)))) u h1
        | inr h2 =>
          exact term_subst_y_free (dagSubst delta) t2 (fun v hv => by
            cases v with
            | inr z => exact hfree.1 z
            | inl k => exact hfree.2 k (Or.inr (hf k (List.mem_append_right _ hv)))) u h2
      | neg _ ih => intro hf hmem; exact ih hf hmem
      | and _ _ ih1 ih2 =>
        intro hf hmem; simp only [QFForm.subst, QFForm.varList, List.mem_append] at hmem
        cases hmem with
        | inl h1 => exact ih1 (fun k hk => hf k (List.mem_append_left _ hk)) h1
        | inr h2 => exact ih2 (fun k hk => hf k (List.mem_append_right _ hk)) h2
      | or _ _ ih1 ih2 =>
        intro hf hmem; simp only [QFForm.subst, QFForm.varList, List.mem_append] at hmem
        cases hmem with
        | inl h1 => exact ih1 (fun k hk => hf k (List.mem_append_left _ hk)) h1
        | inr h2 => exact ih2 (fun k hk => hf k (List.mem_append_right _ hk)) h2
      | imp _ _ ih1 ih2 =>
        intro hf hmem; simp only [QFForm.subst, QFForm.varList, List.mem_append] at hmem
        cases hmem with
        | inl h1 => exact ih1 (fun k hk => hf k (List.mem_append_left _ hk)) h1
        | inr h2 => exact ih2 (fun k hk => hf k (List.mem_append_right _ hk)) h2
    cases hsubst_var (flatListToQF phi) hphi_vars hu with
    | intro z' hz => rw [hz]; rfl
  have hsubst_eval : forall (rhoY : Nat -> M.Carrier),
      evalDag M rhoY rhoZ delta ->
      (evalQF M (Sum.elim rhoY rhoZ) ((flatListToQF phi).subst (dagSubst delta)) <->
       evalFlatList M (Sum.elim rhoY rhoZ) phi) := by
    intro rhoY hdag
    rw [evalQF_subst, evalFlatList_eq_evalQF]
    have hev := eval_dagSubstAux_of_evalDag M rhoY rhoZ [] delta Term.var hwf hdag
      (fun _ => rfl) (fun _ h => by cases h)
    apply evalQF_congr_on_vars
    intro v hv
    cases v with
    | inr z => exact hev.1 z
    | inl k => exact hev.2 k (Or.inr (hphi_vars k hv))
  constructor
  . intro h
    cases h with
    | intro rhoY hY => exact (hqf_strip rhoY).mpr ((hsubst_eval rhoY hY.1).mpr hY.2)
  . intro hunr
    let rhoY := evalDagWitness M rhoZ delta
    have hdag := (dag_unique_eval M rhoZ delta hwf).1
    exact Exists.intro rhoY (And.intro hdag ((hsubst_eval rhoY hdag).mp ((hqf_strip rhoY).mp hunr)))

/-! ## Section 5: Canonical Flat Ground Rewrite Systems and Lemma 5.2 -/

/-- A deterministic flat ground rewrite system over signature `sig` and constant alphabet `C`,
consisting of rank-decreasing constant rules `c -> c'` and flat application rules
`f(c_1, ..., c_n) -> b` firing on constant-normal arguments. -/
structure FlatGRS (sig : Sig) (C : Type) where
  -- Well-founded natural-number rank on constants.
  constRank : C -> Nat
  -- Partial constant reduction `c -> c'`.
  constStep : C -> Option C
  -- Every constant rule strictly decreases `constRank`.
  constStep_dec : forall c c', constStep c = some c' -> constRank c' < constRank c
  -- Partial flat functional reduction `f(c_1, ..., c_n) -> b`.
  appStep : (f : sig.Sym) -> (Fin (sig.arity f) -> C) -> Option C

/-- One-step ground term reduction `FlatRed G` induced by a `FlatGRS sig C`. -/
inductive FlatRed {sig : Sig} {C : Type} (G : FlatGRS sig C) : ARS (Term sig C) where
  -- Constant rewrite rule `c -> c'`.
  | constRule {c c' : C} : G.constStep c = some c' -> FlatRed G (.var c) (.var c')
  -- Flat functional rule `f(c_1, ..., c_n) -> b` when every `c_i` is constant-irreducible.
  | appRule {f : sig.Sym} {args : Fin (sig.arity f) -> C} {b : C} :
      (forall i, G.constStep (args i) = none) ->
      G.appStep f args = some b ->
      FlatRed G (.app f (fun i => .var (args i))) (.var b)
  -- Congruence step reducing a single argument subterm.
  | cong {f : sig.Sym} {args : Fin (sig.arity f) -> Term sig C} (k : Fin (sig.arity f))
      {u : Term sig C} :
      FlatRed G (args k) u ->
      FlatRed G (.app f args) (.app f (finUpdate args k u))

/-- Inversion of `Prod.Lex` on `Nat x Nat`. -/
theorem prodLex_nat_inv {a1 b1 a2 b2 : Nat}
    (h : Prod.Lex (fun a b => a < b) (fun a b => a < b) (a1, b1) (a2, b2)) :
    a1 < a2 \/ (a1 = a2 /\ b1 < b2) := by
  generalize hp1 : (a1, b1) = p1 at h
  generalize hp2 : (a2, b2) = p2 at h
  cases h with
  | left _ _ hlt =>
    cases hp1; cases hp2; exact Or.inl hlt
  | right _ hlt =>
    cases hp1; cases hp2; exact Or.inr (And.intro rfl hlt)

/-- Well-foundedness of lexicographic `<` on `Prod Nat Nat`. -/
theorem prodLex_nat_wf :
    WellFounded (Prod.Lex (fun (a b : Nat) => a < b) (fun (a b : Nat) => a < b)) := by
  constructor
  intro p
  cases p with
  | mk a b =>
    refine WellFounded.induction Nat.lt_wfRel.wf a
      (C := fun x => forall y : Nat, Acc (Prod.Lex (fun (a b : Nat) => a < b)
        (fun (a b : Nat) => a < b)) (x, y)) ?_ b
    intro x ihx y
    refine WellFounded.induction Nat.lt_wfRel.wf y
      (C := fun z => Acc (Prod.Lex (fun (a b : Nat) => a < b)
        (fun (a b : Nat) => a < b)) (x, z)) ?_
    intro z ihz
    constructor
    intro q hq
    cases q with
    | mk x' z' =>
      cases prodLex_nat_inv hq with
      | inl hlt => exact ihx x' hlt z'
      | inr heq => rw [heq.1]; exact ihz z' heq.2

/-- Inversion lemma for `FlatRed G (.app f args) y`. -/
theorem flatRed_app_inv {sig : Sig} {C : Type} {G : FlatGRS sig C}
    {f : sig.Sym} {args : Fin (sig.arity f) -> Term sig C} {y : Term sig C}
    (h : FlatRed G (.app f args) y) :
    (Exists fun cs : Fin (sig.arity f) -> C =>
      Exists fun b : C =>
        args = (fun i => .var (cs i)) /\
        (forall i, G.constStep (cs i) = none) /\
        G.appStep f cs = some b /\ y = .var b) \/
    (Exists fun k : Fin (sig.arity f) =>
      Exists fun u : Term sig C =>
        FlatRed G (args k) u /\ y = .app f (finUpdate args k u)) := by
  generalize ht : Term.app f args = t at h
  cases h with
  | constRule _ => cases ht
  | @appRule g cs b hnf happ =>
    cases ht
    exact Or.inl (Exists.intro cs (Exists.intro b (And.intro rfl (And.intro hnf (And.intro happ rfl)))))
  | @cong g args' k u hstep =>
    cases ht
    exact Or.inr (Exists.intro k (Exists.intro u (And.intro hstep rfl)))

/-- Every `FlatRed G` step strictly decreases the lexicographic measure
`(Term.appCount t, Term.weightSum G.constRank t)`. -/
theorem flatRed_measure_lt {sig : Sig} {C : Type} (G : FlatGRS sig C) {t u : Term sig C}
    (h : FlatRed G t u) :
    Prod.Lex (fun a b => a < b) (fun a b => a < b)
      (u.appCount, u.weightSum G.constRank) (t.appCount, t.weightSum G.constRank) := by
  induction h with
  | constRule hc => exact Prod.Lex.right _ (G.constStep_dec _ _ hc)
  | appRule _ _ =>
    apply Prod.Lex.left
    simp only [Term.appCount]; omega
  | @cong f args k u _ ih =>
    cases prodLex_nat_inv ih with
    | inl hlt =>
      apply Prod.Lex.left
      simp only [Term.appCount]
      apply Nat.add_lt_add_left
      apply finSum_lt_of_pointwise
      . intro i; unfold finUpdate
        by_cases hik : i = k
        . rw [hik]; simp [Nat.le_of_lt hlt]
        . simp [hik]
      . exact Exists.intro k (by simp [finUpdate_same, hlt])
    | inr heq_lt =>
      have heq := heq_lt.1
      have hlt := heq_lt.2
      have hcnt : Term.appCount (.app f (finUpdate args k u)) = Term.appCount (.app f args) := by
        simp only [Term.appCount]; congr 1
        have hfn : (fun i => Term.appCount (finUpdate args k u i)) =
            (fun i => Term.appCount (args i)) := by
          funext i; unfold finUpdate
          by_cases hik : i = k
          . rw [hik]; simp [heq]
          . simp [hik]
        rw [hfn]
      rw [hcnt]
      apply Prod.Lex.right
      simp only [Term.weightSum]
      apply finSum_lt_of_pointwise
      . intro i; unfold finUpdate
        by_cases hik : i = k
        . rw [hik]; simp [Nat.le_of_lt hlt]
        . simp [hik]
      . exact Exists.intro k (by simp [finUpdate_same, hlt])

/-- `FlatRed G` is Noetherian (strongly normalizing / terminating). -/
theorem flatRed_noetherian {sig : Sig} {C : Type} (G : FlatGRS sig C) :
    Noetherian (FlatRed G) := by
  let meas : Term sig C -> Prod Nat Nat := fun t => (t.appCount, t.weightSum G.constRank)
  have hwf : WellFounded (InvImage (Prod.Lex (fun a b => a < b) (fun a b => a < b)) meas) :=
    InvImage.wf meas prodLex_nat_wf
  exact Subrelation.wf (fun h => flatRed_measure_lt G h) hwf

/-- Helper: lift `RedStar (FlatRed G)` into argument position `k` of `.app f args`. -/
theorem flatRed_cong_redStar {sig : Sig} {C : Type} (G : FlatGRS sig C)
    (f : sig.Sym) (args : Fin (sig.arity f) -> Term sig C) (k : Fin (sig.arity f))
    {u : Term sig C} (h : RedStar (FlatRed G) (args k) u) :
    RedStar (FlatRed G) (.app f args) (.app f (finUpdate args k u)) := by
  have hgen : forall {a b : Term sig C}, RedStar (FlatRed G) a b ->
      RedStar (FlatRed G) (.app f (finUpdate args k a)) (.app f (finUpdate args k b)) := by
    intro a b hab
    induction hab with
    | refl => exact RedStar.refl _
    | tail hprev hstep ih =>
      rename_i y z
      refine RedStar.tail ih ?_
      have hstep' : FlatRed G (finUpdate args k y k) z := by
        simpa [finUpdate_same] using hstep
      have hcong := FlatRed.cong (args := finUpdate args k y) k hstep'
      rwa [finUpdate_same_overwrite] at hcong
  simpa [finUpdate_eq_self] using hgen h

/-- `FlatRed G` is locally confluent (`WCR`). -/
theorem flatRed_wcr {sig : Sig} {C : Type} (G : FlatGRS sig C) : WCR (FlatRed G) := by
  intro x y z hxy hxz
  induction hxy generalizing z with
  | @constRule c c1 hc1 =>
    cases hxz with
    | constRule hc2 => rw [hc1] at hc2; cases hc2; exact Joinable.refl (Term.var c1)
  | @appRule f args b1 hnf1 happ1 =>
    cases flatRed_app_inv hxz with
    | inl h1 =>
      cases h1 with
      | intro cs hcs =>
        cases hcs with
        | intro b2 hb2 =>
          have hceq : args = cs := funext (fun i => Term.var.inj (congrFun hb2.1 i))
          rw [<- hceq, happ1] at hb2
          cases hb2.2.2.1
          rw [hb2.2.2.2]
          exact Joinable.refl (Term.var b1)
    | inr h2 =>
      cases h2 with
      | intro k hk =>
        cases hk with
        | intro u hu =>
          cases hu.1 with
          | constRule hc => rw [hnf1 k] at hc; cases hc
  | @cong f args k u hstep ih =>
    cases flatRed_app_inv hxz with
    | inl h1 =>
      cases h1 with
      | intro cs hcs =>
        cases hcs with
        | intro b2 hb2 =>
          have hargk : args k = Term.var (cs k) := congrFun hb2.1 k
          rw [hargk] at hstep
          cases hstep with
          | constRule hc => rw [hb2.2.1 k] at hc; cases hc
    | inr h2 =>
      cases h2 with
      | intro j hj =>
        cases hj with
        | intro v hv =>
          rw [hv.2]
          by_cases hjk : k = j
          . subst hjk
            cases ih v hv.1 with
            | intro w hw =>
              refine Exists.intro (.app f (finUpdate args k w)) (And.intro ?_ ?_)
              . simpa [finUpdate_same_overwrite] using
                  flatRed_cong_redStar G f (finUpdate args k u) k (by simpa [finUpdate_same] using hw.1)
              . simpa [finUpdate_same_overwrite] using
                  flatRed_cong_redStar G f (finUpdate args k v) k (by simpa [finUpdate_same] using hw.2)
          . refine Exists.intro (.app f (finUpdate (finUpdate args k u) j v)) (And.intro ?_ ?_)
            . have hv' : FlatRed G (finUpdate args k u j) v := by
                have hne : Not (j = k) := fun h => hjk h.symm
                simpa [finUpdate, hne] using hv.1
              exact RedStar.single (FlatRed.cong j hv')
            . rw [finUpdate_comm args hjk u v]
              have hu' : FlatRed G (finUpdate args j v k) u := by simpa [finUpdate, hjk] using hstep
              exact RedStar.single (FlatRed.cong k hu')

/-- **Confluence of `FlatRed G` via Huet (1980) Newman's Lemma (`PNP.Huet80AbstractRewritingCore`).** -/
theorem flatRed_confluent {sig : Sig} {C : Type} (G : FlatGRS sig C) :
    Confluent (FlatRed G) :=
  huet80_newman_lemma (flatRed_noetherian G) (flatRed_wcr G)

/-- Every `FlatGRS` induces a convergent (terminating + confluent) ARS. -/
theorem flatRed_convergent {sig : Sig} {C : Type} (G : FlatGRS sig C) :
    Convergent (FlatRed G) :=
  And.intro (flatRed_noetherian G) (flatRed_confluent G)

/-- Computable normalization of a constant `c` under `G.constStep`, terminating by `G.constRank`. -/
def nfConst {sig : Sig} {C : Type} (G : FlatGRS sig C) (c : C) : C :=
  match h : G.constStep c with
  | none => c
  | some c' =>
    have : G.constRank c' < G.constRank c := G.constStep_dec c c' h
    nfConst G c'
termination_by G.constRank c

/-- `nfConst G c` is constant-irreducible (`G.constStep (nfConst G c) = none`). -/
theorem nfConst_step_none {sig : Sig} {C : Type} (G : FlatGRS sig C) (c : C) :
    G.constStep (nfConst G c) = none := by
  unfold nfConst
  split
  . rename_i h; exact h
  . rename_i c' h
    have : G.constRank c' < G.constRank c := G.constStep_dec c c' h
    exact nfConst_step_none G c'
termination_by G.constRank c

/-- `Term.var c` reduces via `FlatRed G` to `Term.var (nfConst G c)`. -/
theorem nfConst_redStar {sig : Sig} {C : Type} (G : FlatGRS sig C) (c : C) :
    RedStar (FlatRed G) (.var c) (.var (nfConst G c)) := by
  unfold nfConst
  split
  . exact RedStar.refl _
  . rename_i c' h
    have : G.constRank c' < G.constRank c := G.constStep_dec c c' h
    exact RedStar.head (FlatRed.constRule h) (nfConst_redStar G c')
termination_by G.constRank c

/-- If `G.constStep c = none`, then `nfConst G c = c`. -/
theorem nfConst_of_none {sig : Sig} {C : Type} (G : FlatGRS sig C) {c : C}
    (h : G.constStep c = none) : nfConst G c = c := by
  unfold nfConst
  split
  . rfl
  . rename_i c' hc'; rw [h] at hc'; cases hc'

/-- `Term.var (nfConst G c)` is a `FlatRed G`-normal form. -/
theorem nfConst_isNF {sig : Sig} {C : Type} (G : FlatGRS sig C) (c : C) :
    IsNormalForm (FlatRed G) (.var (nfConst G c)) := by
  intro y hy
  cases hy with
  | constRule hc => rw [nfConst_step_none G c] at hc; cases hc

/-- Extract a tuple of constants if every element of `args : Fin n -> Term sig C` is `.var`. -/
def extractVarArgs {sig : Sig} {C : Type} :
    {n : Nat} -> (Fin n -> Term sig C) -> Option (Fin n -> C)
  | 0, _ => some Fin.elim0
  | n + 1, args =>
    match args (Fin.mk 0 (Nat.zero_lt_succ n)) with
    | .app _ _ => none
    | .var c0 =>
      match extractVarArgs (fun i => args i.succ) with
      | none => none
      | some rest => some (fun i => Fin.cases c0 rest i)

/-- Soundness of `extractVarArgs`: `extractVarArgs args = some cs` iff `args = Term.var o cs`. -/
theorem extractVarArgs_eq_some_iff {sig : Sig} {C : Type} :
    {n : Nat} -> (args : Fin n -> Term sig C) -> (cs : Fin n -> C) ->
    (extractVarArgs args = some cs <-> args = fun i => .var (cs i))
  | 0, _, _ => by
    constructor
    . intro _; funext i; exact Fin.elim0 i
    . intro _; simp only [extractVarArgs]; congr; funext i; exact Fin.elim0 i
  | n + 1, args, cs => by
    unfold extractVarArgs
    cases h0 : args (Fin.mk 0 (Nat.zero_lt_succ n)) with
    | app _ _ =>
      constructor
      . intro h; cases h
      . intro heq
        have h0' := congrFun heq (Fin.mk 0 (Nat.zero_lt_succ n))
        rw [h0] at h0'; cases h0'
    | var c0 =>
      cases hr : extractVarArgs (fun i => args i.succ) with
      | none =>
        constructor
        . intro h; cases h
        . intro heq
          have hsub : (fun i : Fin n => args i.succ) = fun i => .var (cs i.succ) := by
            funext i; exact congrFun heq i.succ
          have hsome := (extractVarArgs_eq_some_iff (fun i => args i.succ) (fun i => cs i.succ)).mpr hsub
          rw [hr] at hsome; cases hsome
      | some rest =>
        have hrest := (extractVarArgs_eq_some_iff (fun i => args i.succ) rest).mp hr
        constructor
        . intro h; cases h; funext i
          cases i using Fin.cases with
          | zero => exact h0
          | succ j => exact congrFun hrest j
        . intro heq
          have hc0 : c0 = cs (Fin.mk 0 (Nat.zero_lt_succ n)) := by
            have h0' := congrFun heq (Fin.mk 0 (Nat.zero_lt_succ n))
            rw [h0] at h0'; exact Term.var.inj h0'
          have hrest' : rest = fun i => cs i.succ := by
            funext j
            have hj := congrFun heq j.succ
            rw [congrFun hrest j] at hj; exact Term.var.inj hj
          apply congrArg some; funext i
          cases i using Fin.cases with
          | zero => exact hc0
          | succ j => exact congrFun hrest' j

/-- Completeness of `extractVarArgs`: `none` implies `args` is not all `.var`. -/
theorem extractVarArgs_eq_none_not_all_var {sig : Sig} {C : Type} {n : Nat}
    (args : Fin n -> Term sig C) (hnone : extractVarArgs args = none) :
    Not (Exists fun cs : Fin n -> C => args = fun i => .var (cs i)) := by
  intro h
  cases h with
  | intro cs hcs =>
    have hsome := (extractVarArgs_eq_some_iff args cs).mpr hcs
    rw [hnone] at hsome; cases hsome

/-- Helper to lift pointwise `RedStar (FlatRed G)` across all `Fin n` arguments of `.app f`. -/
theorem flatRed_app_args_redStar {sig : Sig} {C : Type} (G : FlatGRS sig C)
    (f : sig.Sym) :
    forall (k : Nat), k <= sig.arity f ->
      forall (a b : Fin (sig.arity f) -> Term sig C),
      (forall i : Fin (sig.arity f), i.val < k -> RedStar (FlatRed G) (a i) (b i)) ->
      (forall i : Fin (sig.arity f), k <= i.val -> a i = b i) ->
      RedStar (FlatRed G) (.app f a) (.app f b)
  | 0, _, a, b, _, heq => by
    have hab : a = b := funext (fun i => heq i (Nat.zero_le _))
    rw [hab]; exact RedStar.refl _
  | k + 1, hk, a, b, hlt, heq => by
    let idx : Fin (sig.arity f) := Fin.mk k hk
    let mid : Fin (sig.arity f) -> Term sig C := finUpdate a idx (b idx)
    have h1 := flatRed_cong_redStar G f a idx (hlt idx (Nat.lt_succ_self k))
    have h2 : RedStar (FlatRed G) (.app f mid) (.app f b) := by
      apply flatRed_app_args_redStar G f k (Nat.le_of_lt hk) mid b
      . intro i hi
        have hne : Not (i = idx) := fun h => Nat.ne_of_lt hi (by rw [h])
        simpa [mid, finUpdate, hne] using hlt i (Nat.lt_succ_of_lt hi)
      . intro i hi
        by_cases hik : i.val = k
        . have hieq : i = idx := Fin.ext hik
          rw [hieq]; simp [mid, finUpdate_same]
        . have hne : Not (i = idx) := fun h => hik (congrArg Fin.val h)
          have hgt : k + 1 <= i.val := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hi (Ne.symm hik))
          simpa [mid, finUpdate, hne] using heq i hgt
    exact RedStar.trans h1 h2

/-- Bottom-up computable normal-form function `nfTerm G` for any `FlatGRS sig C`. -/
def nfTerm {sig : Sig} {C : Type} (G : FlatGRS sig C) : Term sig C -> Term sig C
  | .var c => .var (nfConst G c)
  | .app f args =>
    let normArgs := fun i => nfTerm G (args i)
    match extractVarArgs normArgs with
    | none => .app f normArgs
    | some cs =>
      match G.appStep f cs with
      | none => .app f normArgs
      | some b => .var (nfConst G b)

/-- `nfTerm G t` is a valid `FlatRed G`-normal form of `t`. -/
theorem nfTerm_hasNormalForm {sig : Sig} {C : Type} (G : FlatGRS sig C) :
    (t : Term sig C) -> HasNormalForm (FlatRed G) t (nfTerm G t)
  | .var c => And.intro (nfConst_redStar G c) (nfConst_isNF G c)
  | .app f args => by
    have ih := fun i => nfTerm_hasNormalForm G (args i)
    have hargs_red : RedStar (FlatRed G) (.app f args) (.app f (fun i => nfTerm G (args i))) :=
      flatRed_app_args_redStar G f (sig.arity f) (Nat.le_refl _) args (fun i => nfTerm G (args i))
        (fun i _ => (ih i).1) (fun i hi => False.elim (Nat.not_le_of_gt i.isLt hi))
    have hargs_nf : forall i, IsNormalForm (FlatRed G) (nfTerm G (args i)) := fun i => (ih i).2
    have hdef : nfTerm G (.app f args) =
        match extractVarArgs (fun i => nfTerm G (args i)) with
        | none => .app f (fun i => nfTerm G (args i))
        | some cs =>
          match G.appStep f cs with
          | none => .app f (fun i => nfTerm G (args i))
          | some b => .var (nfConst G b) := rfl
    rw [hdef]
    cases hext : extractVarArgs (fun i => nfTerm G (args i)) with
    | none =>
      dsimp only
      refine And.intro hargs_red ?_
      intro y hy
      cases flatRed_app_inv hy with
      | inl h1 =>
        cases h1 with
        | intro cs hcs =>
          cases hcs with
          | intro _ hb => exact extractVarArgs_eq_none_not_all_var _ hext (Exists.intro cs hb.1)
      | inr h2 =>
        cases h2 with
        | intro k hk =>
          cases hk with
          | intro u hu => exact hargs_nf k u hu.1
    | some cs =>
      dsimp only
      have hcs : (fun i => nfTerm G (args i)) = fun i => .var (cs i) :=
        (extractVarArgs_eq_some_iff _ cs).mp hext
      have hcs_none : forall i, G.constStep (cs i) = none := by
        intro i
        cases hstep : G.constStep (cs i) with
        | none => rfl
        | some c' =>
          have hnf := hargs_nf i
          rw [congrFun hcs i] at hnf
          exact False.elim (hnf (.var c') (FlatRed.constRule hstep))
      cases happ : G.appStep f cs with
      | none =>
        dsimp only
        refine And.intro hargs_red ?_
        intro y hy
        cases flatRed_app_inv hy with
        | inl h1 =>
          cases h1 with
          | intro cs' hcs' =>
            cases hcs' with
            | intro b' hb' =>
              have hceq : cs' = cs := by
                funext i
                have hi := (congrFun hcs i).symm.trans (congrFun hb'.1 i)
                exact (Term.var.inj hi).symm
              rw [hceq, happ] at hb'
              cases hb'.2.2.1
        | inr h2 =>
          cases h2 with
          | intro k hk =>
            cases hk with
            | intro u hu => exact hargs_nf k u hu.1
      | some b =>
        refine And.intro ?_ (nfConst_isNF G b)
        rw [hcs] at hargs_red
        exact RedStar.trans hargs_red
          (RedStar.head (FlatRed.appRule hcs_none happ) (nfConst_redStar G b))

/-- `nfTerm G t` is irreducible under `FlatRed G`. -/
theorem nfTerm_isNF {sig : Sig} {C : Type} (G : FlatGRS sig C) (t : Term sig C) :
    IsNormalForm (FlatRed G) (nfTerm G t) := (nfTerm_hasNormalForm G t).2

/-- `t` reduces to `nfTerm G t`. -/
theorem nfTerm_redStar {sig : Sig} {C : Type} (G : FlatGRS sig C) (t : Term sig C) :
    RedStar (FlatRed G) t (nfTerm G t) := (nfTerm_hasNormalForm G t).1

/-- Two ground terms are convertible under `FlatRed G` iff they have identical normal forms. -/
theorem nfTerm_eq_iff_conv {sig : Sig} {C : Type} (G : FlatGRS sig C) (t u : Term sig C) :
    nfTerm G t = nfTerm G u <-> Conv (FlatRed G) t u :=
  (convergent_conv_iff_same_normalForm (flatRed_convergent G)
    (nfTerm_hasNormalForm G t) (nfTerm_hasNormalForm G u)).symm

/-- Normalizing an already normal-form term returns it unchanged. -/
theorem nfTerm_of_isNF {sig : Sig} {C : Type} (G : FlatGRS sig C) {t : Term sig C}
    (hnf : IsNormalForm (FlatRed G) t) : nfTerm G t = t :=
  (hnf.redStar_eq (nfTerm_redStar G t)).symm

/-- The normal-form term algebra `nfStruct G` constructed from a `FlatGRS sig C` (Paper Lemma 5.2). -/
def nfStruct {sig : Sig} {C : Type} (G : FlatGRS sig C) (hC : Nonempty C) : Struct sig where
  Carrier := { t : Term sig C // IsNormalForm (FlatRed G) t }
  nonempty := hC.elim (fun c => Nonempty.intro (Subtype.mk (.var (nfConst G c)) (nfConst_isNF G c)))
  interp := fun f args =>
    Subtype.mk (nfTerm G (.app f (fun i => (args i).val))) (nfTerm_isNF G _)

/-- Canonical constant assignment into `nfStruct G` mapping `c` to `nfTerm G (.var c)`. -/
def nfEnv {sig : Sig} {C : Type} (G : FlatGRS sig C) (hC : Nonempty C) (c : C) :
    (nfStruct G hC).Carrier :=
  Subtype.mk (.var (nfConst G c)) (nfConst_isNF G c)

/-- Every ground term `t` evaluates in `nfStruct G` under `nfEnv G` to its exact normal form. -/
theorem evalTerm_nfStruct {sig : Sig} {C : Type} (G : FlatGRS sig C) (hC : Nonempty C) :
    (t : Term sig C) ->
    evalTerm (nfStruct G hC) (nfEnv G hC) t = Subtype.mk (nfTerm G t) (nfTerm_isNF G t)
  | .var _ => rfl
  | .app f args => by
    apply Subtype.ext
    change nfTerm G (.app f (fun i => (evalTerm (nfStruct G hC) (nfEnv G hC) (args i)).val)) =
      nfTerm G (.app f args)
    have hval : (fun i => (evalTerm (nfStruct G hC) (nfEnv G hC) (args i)).val) =
        fun i => nfTerm G (args i) := by
      funext i; exact congrArg Subtype.val (evalTerm_nfStruct G hC (args i))
    rw [hval]
    have hred : RedStar (FlatRed G) (.app f args) (.app f (fun i => nfTerm G (args i))) :=
      flatRed_app_args_redStar G f (sig.arity f) (Nat.le_refl _) args (fun i => nfTerm G (args i))
        (fun i _ => nfTerm_redStar G (args i))
        (fun i hi => False.elim (Nat.not_le_of_gt i.isLt hi))
    exact (nfTerm_eq_iff_conv G _ _).mpr
      (Conv.trans (Conv.of_redStar_symm hred) (Conv.refl _))

/-- **Lemma 5.2 (Canonical Ground Rewrite NF Term Algebra, Paper Lemma 5.2):**
For any flat ground rewrite system `G` over nonempty `C`, the normal-form term algebra `nfStruct G`
satisfies `t = u` iff `nfTerm G t = nfTerm G u` iff `Conv (FlatRed G) t u`, and satisfies a list
of negative literals `S` iff their normal forms are distinct. -/
theorem lemma5_2_nf_term_algebra {sig : Sig} {C : Type} (G : FlatGRS sig C) (hC : Nonempty C) :
    (forall t u : Term sig C,
      evalTerm (nfStruct G hC) (nfEnv G hC) t = evalTerm (nfStruct G hC) (nfEnv G hC) u <->
      nfTerm G t = nfTerm G u) /\
    (forall t u : Term sig C,
      evalTerm (nfStruct G hC) (nfEnv G hC) t = evalTerm (nfStruct G hC) (nfEnv G hC) u <->
      Conv (FlatRed G) t u) /\
    (forall S : List (Prod (Term sig C) (Term sig C)),
      (forall p, Membership.mem S p ->
        Not (evalTerm (nfStruct G hC) (nfEnv G hC) p.1 =
          evalTerm (nfStruct G hC) (nfEnv G hC) p.2)) <->
      (forall p, Membership.mem S p -> Not (nfTerm G p.1 = nfTerm G p.2))) := by
  have heq : forall t u : Term sig C,
      evalTerm (nfStruct G hC) (nfEnv G hC) t = evalTerm (nfStruct G hC) (nfEnv G hC) u <->
      nfTerm G t = nfTerm G u := by
    intro t u
    rw [evalTerm_nfStruct G hC t, evalTerm_nfStruct G hC u]
    exact Iff.intro (fun h => congrArg Subtype.val h) (fun h => Subtype.ext h)
  refine And.intro heq (And.intro (fun t u => (heq t u).trans (nfTerm_eq_iff_conv G t u)) ?_)
  intro S
  constructor
  . intro h p hp hnf; exact h p hp ((heq p.1 p.2).mpr hnf)
  . intro h p hp heval; exact h p hp ((heq p.1 p.2).mp heval)

/-- **Diagram-Extending Embedding Construction:**
If `G : FlatGRS sig (Sum M.Carrier U)` leaves all elements of `M` constant-irreducible and
includes the positive diagram rules `f(inl m_1, ..., inl m_n) -> inl (M.interp f m)`, then
`m -> nfEnv G (inl m)` is a `sig`-embedding `Emb M (nfStruct G)`. -/
def nfStruct_emb_of_diag {sig : Sig} {U : Type} (M : Struct sig)
    (G : FlatGRS sig (Sum M.Carrier U))
    (hconstM : forall m : M.Carrier, G.constStep (.inl m) = none)
    (hdiagM : forall (f : sig.Sym) (args : Fin (sig.arity f) -> M.Carrier),
      G.appStep f (fun i => .inl (args i)) = some (.inl (M.interp f args))) :
    Emb M (nfStruct G (M.nonempty.elim (fun m => Nonempty.intro (.inl m)))) where
  fn := fun m => nfEnv G (M.nonempty.elim (fun m0 => Nonempty.intro (.inl m0))) (.inl m)
  inj := fun x y hxy => by
    have hv := congrArg Subtype.val hxy
    simp only [nfEnv, nfConst_of_none G (hconstM x), nfConst_of_none G (hconstM y)] at hv
    exact Sum.inl.inj (Term.var.inj hv)
  map_interp := fun f args => by
    apply Subtype.ext
    have hstep : FlatRed G (.app f (fun i => .var (.inl (args i))))
        (.var (.inl (M.interp f args))) :=
      FlatRed.appRule (fun i => hconstM (args i)) (hdiagM f args)
    have hnf_lhs :
        (fun i => (nfEnv G (M.nonempty.elim (fun m0 => Nonempty.intro (.inl m0)))
          (.inl (args i))).val) =
        fun i => .var (.inl (args i)) := by
      funext i; simp [nfEnv, nfConst_of_none G (hconstM (args i))]
    change Term.var (nfConst G (.inl (M.interp f args))) =
      nfTerm G (.app f (fun i => (nfEnv G
        (M.nonempty.elim (fun m0 => Nonempty.intro (.inl m0))) (.inl (args i))).val))
    rw [hnf_lhs, nfConst_of_none G (hconstM (M.interp f args))]
    have hnf_rhs : HasNormalForm (FlatRed G) (.app f (fun i => .var (.inl (args i))))
        (.var (.inl (M.interp f args))) :=
      And.intro (RedStar.single hstep) (by
        simpa [nfConst_of_none G (hconstM (M.interp f args))] using
          nfConst_isNF G (.inl (M.interp f args)))
    exact un_implies_unr (confluent_implies_un (flatRed_confluent G)) _ _ _
      hnf_rhs (nfTerm_hasNormalForm G _)

end PNP.GhilardiGK22EUFSyntaxAndDagCore
