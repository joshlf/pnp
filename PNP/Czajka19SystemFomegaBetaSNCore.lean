/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Huet80AbstractRewritingCore

/-!
# Czajka & Kop (2019) Module 1: System F_omega Type Constructors, Confluence, Beta-SN, and Preterms

This module formalizes the System F_omega preliminaries of Lukasz Czajka and Cynthia Kop,
*"Polymorphic Higher-Order Termination"* (*FSCD 2019*, LIPIcs Vol. 131, Art. 12, pp. 12:1-12:18,
`doi:10.4230/LIPIcs.FSCD.2019.12`; extended version `arXiv:1904.09859`, Section 2, Definitions
2.1-2.3), built strictly over `PNP.Huet80AbstractRewritingCore` with zero Mathlib imports.

## Contents

1. **Kinds, Type Constructor Signatures, and Type Constructors (Definition 2.1):**
   - Inductive kinds `Kind` (`*` and `k1 => k2`), parameterized type constructor signatures
     `TySig` carrying a distinguished base type `baseSym : *`, de Bruijn type constructors
     `TyCon S`, free-variable bounds `TyBound` / `hasFreeTyVar`, type size `tySize`, and
     canonical kind inhabitants `chi S k`.
2. **De Bruijn Type Renaming and Parallel Substitution:**
   - Total renaming `tyRename`, shift `tyShift`, parallel substitution `tySubst`, and single
     substitution `tySubst1`, together with full functoriality, commutation, extensionality,
     and closedness invariance laws.
3. **Kinding System and Decidable Kind Inference:**
   - Syntax-directed kinding judgment `HasKind S Delta t k`, uniqueness of kinds, computable
     kind inference `inferKind?` with soundness and completeness, and preservation of kinding
     under arbitrary renaming and parallel substitution.
4. **Type Beta-Reduction, Takahashi Parallel Reduction, and Confluence:**
   - Compatible one-step beta-reduction `TyBeta S`, parallel reduction `TyPar S`, complete
     development `tyDev`, Takahashi's triangle lemma `tyPar_tyDev`, unconditional Diamond
     property `tyPar_diamond`, full confluence `tyBeta_confluent` via
     `Huet80.diamond_of_sandwich`, Church-Rosser property `tyBeta_cr`, subject reduction, and
     structural injectivity and disjointness of `TyConv S`.
5. **Inline STLC Strong Normalization of Type Constructors (`tyBeta_sn`):**
   - Constructive Kripke-style Tait-Girard reducibility candidates `TyRed S k` proving strong
     normalization `TySN` (`Acc`) for every well-kinded type constructor without external
     assumptions or Mathlib.
6. **Unique Beta-Normal Forms (`nfBeta`), Type Atoms, and General System F_omega Preterms:**
   - Computable one-step redex finder `tyStepFinder`, `Huet80.Convergent` instance on
     well-kinded type constructors, unique beta-normal form `nfBeta`, `IsTypeAtom`, closed
     normal-form classification, normal-form and head-reduction properties of `chi S k`, and
     general de Bruijn System F_omega preterms `Preterm S F` with renaming, substitution, and
     typing judgment `HasType S F Delta Gamma t tau` (Definition 2.3).
-/

set_option autoImplicit false

namespace PNP.Czajka19SystemFomegaBetaSNCore

open PNP.Huet80AbstractRewritingCore

/-! ## Section 1: Kinds, Type Constructor Signatures, and Type Constructors -/

/-- Kinds of System F_omega (Definition 2.1): base kind `*` (`star`) and arrow kinds
`k1 => k2` (`arrow k1 k2`). -/
inductive Kind : Type where
  -- Base kind `*` classifying proper types.
  | star : Kind
  -- Higher-order kind `k1 => k2` classifying type constructors.
  | arrow (k1 k2 : Kind) : Kind
  deriving DecidableEq, Repr

/-- A signature of type constructor symbols paired with their kinds and a distinguished base
type symbol `chi_*` of kind `*` (Definition 2.1). -/
structure TySig : Type 1 where
  -- Carrier type of type constructor symbols.
  Sym : Type
  -- Kind assigned to each type constructor symbol.
  kindOf : Sym -> Kind
  -- Distinguished base type constant `chi_*` of kind `*`.
  baseSym : Sym
  -- Proof that `baseSym` has base kind `*`.
  baseSym_kind : kindOf baseSym = Kind.star

/-- De Bruijn type constructors of System F_omega over a type constructor signature `S`
(Definition 2.1). -/
inductive TyCon (S : TySig) : Type where
  -- Type constructor variable referenced by de Bruijn index `i`.
  | tvar (i : Nat) : TyCon S
  -- Type constructor symbol `c` from signature `S`.
  | tconst (c : S.Sym) : TyCon S
  -- Function type `a -> b`.
  | tarr (a b : TyCon S) : TyCon S
  -- Universal quantification `forall (alpha : k). body`, binding de Bruijn index `0`.
  | tforall (k : Kind) (body : TyCon S) : TyCon S
  -- Type constructor application `f a`.
  | tapp (f a : TyCon S) : TyCon S
  -- Type-level abstraction `lam (alpha : k). body`, binding de Bruijn index `0`.
  | tlam (k : Kind) (body : TyCon S) : TyCon S

/-- Decidable syntactic equality for `TyCon S` whenever `S.Sym` has decidable equality. -/
def tyConDecEq {S : TySig} [DecidableEq S.Sym] : (a b : TyCon S) -> Decidable (a = b)
  | .tvar i, .tvar j =>
      match decEq i j with
      | isTrue h => isTrue (by cases h; rfl)
      | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
  | .tconst c1, .tconst c2 =>
      match decEq c1 c2 with
      | isTrue h => isTrue (by cases h; rfl)
      | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
  | .tarr a1 b1, .tarr a2 b2 =>
      match tyConDecEq a1 a2, tyConDecEq b1 b2 with
      | isTrue ha, isTrue hb => isTrue (by cases ha; cases hb; rfl)
      | isFalse ha, _ => isFalse (by intro heq; cases heq; exact ha rfl)
      | _, isFalse hb => isFalse (by intro heq; cases heq; exact hb rfl)
  | .tforall k1 b1, .tforall k2 b2 =>
      match decEq k1 k2, tyConDecEq b1 b2 with
      | isTrue hk, isTrue hb => isTrue (by cases hk; cases hb; rfl)
      | isFalse hk, _ => isFalse (by intro heq; cases heq; exact hk rfl)
      | _, isFalse hb => isFalse (by intro heq; cases heq; exact hb rfl)
  | .tapp f1 a1, .tapp f2 a2 =>
      match tyConDecEq f1 f2, tyConDecEq a1 a2 with
      | isTrue hf, isTrue ha => isTrue (by cases hf; cases ha; rfl)
      | isFalse hf, _ => isFalse (by intro heq; cases heq; exact hf rfl)
      | _, isFalse ha => isFalse (by intro heq; cases heq; exact ha rfl)
  | .tlam k1 b1, .tlam k2 b2 =>
      match decEq k1 k2, tyConDecEq b1 b2 with
      | isTrue hk, isTrue hb => isTrue (by cases hk; cases hb; rfl)
      | isFalse hk, _ => isFalse (by intro heq; cases heq; exact hk rfl)
      | _, isFalse hb => isFalse (by intro heq; cases heq; exact hb rfl)
  | .tvar _, .tconst _ => isFalse (by intro h; cases h)
  | .tvar _, .tarr _ _ => isFalse (by intro h; cases h)
  | .tvar _, .tforall _ _ => isFalse (by intro h; cases h)
  | .tvar _, .tapp _ _ => isFalse (by intro h; cases h)
  | .tvar _, .tlam _ _ => isFalse (by intro h; cases h)
  | .tconst _, .tvar _ => isFalse (by intro h; cases h)
  | .tconst _, .tarr _ _ => isFalse (by intro h; cases h)
  | .tconst _, .tforall _ _ => isFalse (by intro h; cases h)
  | .tconst _, .tapp _ _ => isFalse (by intro h; cases h)
  | .tconst _, .tlam _ _ => isFalse (by intro h; cases h)
  | .tarr _ _, .tvar _ => isFalse (by intro h; cases h)
  | .tarr _ _, .tconst _ => isFalse (by intro h; cases h)
  | .tarr _ _, .tforall _ _ => isFalse (by intro h; cases h)
  | .tarr _ _, .tapp _ _ => isFalse (by intro h; cases h)
  | .tarr _ _, .tlam _ _ => isFalse (by intro h; cases h)
  | .tforall _ _, .tvar _ => isFalse (by intro h; cases h)
  | .tforall _ _, .tconst _ => isFalse (by intro h; cases h)
  | .tforall _ _, .tarr _ _ => isFalse (by intro h; cases h)
  | .tforall _ _, .tapp _ _ => isFalse (by intro h; cases h)
  | .tforall _ _, .tlam _ _ => isFalse (by intro h; cases h)
  | .tapp _ _, .tvar _ => isFalse (by intro h; cases h)
  | .tapp _ _, .tconst _ => isFalse (by intro h; cases h)
  | .tapp _ _, .tarr _ _ => isFalse (by intro h; cases h)
  | .tapp _ _, .tforall _ _ => isFalse (by intro h; cases h)
  | .tapp _ _, .tlam _ _ => isFalse (by intro h; cases h)
  | .tlam _ _, .tvar _ => isFalse (by intro h; cases h)
  | .tlam _ _, .tconst _ => isFalse (by intro h; cases h)
  | .tlam _ _, .tarr _ _ => isFalse (by intro h; cases h)
  | .tlam _ _, .tforall _ _ => isFalse (by intro h; cases h)
  | .tlam _ _, .tapp _ _ => isFalse (by intro h; cases h)

instance instDecidableEqTyCon {S : TySig} [DecidableEq S.Sym] : DecidableEq (TyCon S) :=
  tyConDecEq

/-- Canonical closed inhabitant `chi_k` of kind `k` (Definition 2.1): `chi_* = baseSym` and
`chi_{k1 => k2} = lam (_ : k1). chi_{k2}`. -/
def chi (S : TySig) : Kind -> TyCon S
  | .star => .tconst S.baseSym
  | .arrow k1 k2 => .tlam k1 (chi S k2)

/-- Boolean membership test for free type constructor variable `i` in `t` (`FTV(t)`). -/
def hasFreeTyVar {S : TySig} : Nat -> TyCon S -> Bool
  | i, .tvar j => decide (i = j)
  | _, .tconst _ => false
  | i, .tarr a b => hasFreeTyVar i a || hasFreeTyVar i b
  | i, .tforall _ body => hasFreeTyVar (i + 1) body
  | i, .tapp f a => hasFreeTyVar i f || hasFreeTyVar i a
  | i, .tlam _ body => hasFreeTyVar (i + 1) body

/-- Predicate asserting that every free type constructor variable of `t` is strictly below `n`. -/
def TyBound {S : TySig} (n : Nat) (t : TyCon S) : Prop :=
  forall i, n <= i -> hasFreeTyVar i t = false

/-- A type constructor is closed (`FTV(t) = empty`) when no de Bruijn variable occurs free. -/
def IsClosedTy {S : TySig} (t : TyCon S) : Prop :=
  forall i, hasFreeTyVar i t = false

/-- Type size counting arrow and universal-quantifier constructors (used in Lemma 4.12). -/
def tySize {S : TySig} : TyCon S -> Nat
  | .tvar _ => 0
  | .tconst _ => 0
  | .tarr a b => tySize a + tySize b + 1
  | .tforall _ body => tySize body + 1
  | .tapp f a => tySize f + tySize a
  | .tlam _ body => tySize body

/-- `TyBound 0 t` is equivalent to `IsClosedTy t`. -/
theorem tyBound_zero_iff_isClosedTy {S : TySig} {t : TyCon S} :
    TyBound 0 t <-> IsClosedTy t := by
  constructor
  . intro h i
    exact h i (Nat.zero_le i)
  . intro h i _
    exact h i

/-- Monotonicity of `TyBound` in the variable bound `n`. -/
theorem tyBound_mono {S : TySig} {m n : Nat} {t : TyCon S}
    (hmn : m <= n) (hb : TyBound m t) : TyBound n t :=
  fun i hi => hb i (Nat.le_trans hmn hi)

/-- `chi S k` has no free type constructor variables. -/
theorem hasFreeTyVar_chi {S : TySig} :
    forall (k : Kind) (i : Nat), hasFreeTyVar i (chi S k) = false
  | .star, _ => rfl
  | .arrow _ k2, i => hasFreeTyVar_chi k2 (i + 1)

/-- `chi S k` is closed for every kind `k`. -/
theorem isClosedTy_chi {S : TySig} (k : Kind) : IsClosedTy (chi S k) :=
  hasFreeTyVar_chi k

/-! ## Section 2: De Bruijn Renaming and Parallel Substitution for Type Constructors -/

/-- Lift a de Bruijn variable renaming under one binder. -/
def upRen (rho : Nat -> Nat) : Nat -> Nat
  | 0 => 0
  | i + 1 => rho i + 1

/-- Lifting the identity renaming yields the identity renaming. -/
theorem upRen_id : upRen id = id := by
  funext i
  cases i with
  | zero => rfl
  | succ j => rfl

/-- Lifting commutes with renaming composition. -/
theorem upRen_comp (rho1 rho2 : Nat -> Nat) :
    upRen (fun i => rho1 (rho2 i)) = fun i => upRen rho1 (upRen rho2 i) := by
  funext i
  cases i with
  | zero => rfl
  | succ j => rfl

/-- Apply a de Bruijn renaming `rho` to a type constructor. -/
def tyRename {S : TySig} (rho : Nat -> Nat) : TyCon S -> TyCon S
  | .tvar i => .tvar (rho i)
  | .tconst c => .tconst c
  | .tarr a b => .tarr (tyRename rho a) (tyRename rho b)
  | .tforall k body => .tforall k (tyRename (upRen rho) body)
  | .tapp f a => .tapp (tyRename rho f) (tyRename rho a)
  | .tlam k body => .tlam k (tyRename (upRen rho) body)

/-- Shift all free de Bruijn type constructor variables upward by `1`. -/
def tyShift {S : TySig} (t : TyCon S) : TyCon S :=
  tyRename (fun i => i + 1) t

/-- Lift a parallel type constructor substitution under one type binder. -/
def upTySubst {S : TySig} (sigma : Nat -> TyCon S) : Nat -> TyCon S
  | 0 => .tvar 0
  | i + 1 => tyShift (sigma i)

/-- Prepend a single type constructor `u` at index `0` in front of substitution `sigma`. -/
def consTy {S : TySig} (u : TyCon S) (sigma : Nat -> TyCon S) : Nat -> TyCon S
  | 0 => u
  | i + 1 => sigma i

/-- Apply a parallel type constructor substitution `sigma` to a type constructor. -/
def tySubst {S : TySig} (sigma : Nat -> TyCon S) : TyCon S -> TyCon S
  | .tvar i => sigma i
  | .tconst c => .tconst c
  | .tarr a b => .tarr (tySubst sigma a) (tySubst sigma b)
  | .tforall k body => .tforall k (tySubst (upTySubst sigma) body)
  | .tapp f a => .tapp (tySubst sigma f) (tySubst sigma a)
  | .tlam k body => .tlam k (tySubst (upTySubst sigma) body)

/-- Substitute `u` for de Bruijn index `0` in `body`, lowering all higher indices by `1`. -/
def tySubst1 {S : TySig} (body u : TyCon S) : TyCon S :=
  tySubst (consTy u TyCon.tvar) body

/-- Renaming by `id` leaves every type constructor unchanged. -/
theorem tyRename_id {S : TySig} : forall (t : TyCon S), tyRename id t = t
  | .tvar _ => rfl
  | .tconst _ => rfl
  | .tarr a b => by
      simp only [tyRename, tyRename_id a, tyRename_id b]
  | .tforall _ body => by
      simp only [tyRename, upRen_id, tyRename_id body]
  | .tapp f a => by
      simp only [tyRename, tyRename_id f, tyRename_id a]
  | .tlam _ body => by
      simp only [tyRename, upRen_id, tyRename_id body]

/-- Composition of two type renamings equals renaming by their composition. -/
theorem tyRename_comp {S : TySig} (rho1 rho2 : Nat -> Nat) :
    forall (t : TyCon S), tyRename rho1 (tyRename rho2 t) = tyRename (fun i => rho1 (rho2 i)) t
  | .tvar _ => rfl
  | .tconst _ => rfl
  | .tarr a b => by
      simp only [tyRename, tyRename_comp rho1 rho2 a, tyRename_comp rho1 rho2 b]
  | .tforall _ body => by
      simp only [tyRename, tyRename_comp (upRen rho1) (upRen rho2) body, upRen_comp]
  | .tapp f a => by
      simp only [tyRename, tyRename_comp rho1 rho2 f, tyRename_comp rho1 rho2 a]
  | .tlam _ body => by
      simp only [tyRename, tyRename_comp (upRen rho1) (upRen rho2) body, upRen_comp]

/-- Lifting the identity substitution `TyCon.tvar` yields `TyCon.tvar`. -/
theorem upTySubst_var {S : TySig} : upTySubst (S := S) TyCon.tvar = TyCon.tvar := by
  funext i
  cases i with
  | zero => rfl
  | succ j => rfl

/-- Parallel substitution by `TyCon.tvar` leaves every type constructor unchanged. -/
theorem tySubst_var {S : TySig} : forall (t : TyCon S), tySubst TyCon.tvar t = t
  | .tvar _ => rfl
  | .tconst _ => rfl
  | .tarr a b => by
      simp only [tySubst, tySubst_var a, tySubst_var b]
  | .tforall _ body => by
      simp only [tySubst, upTySubst_var, tySubst_var body]
  | .tapp f a => by
      simp only [tySubst, tySubst_var f, tySubst_var a]
  | .tlam _ body => by
      simp only [tySubst, upTySubst_var, tySubst_var body]

/-- Type renaming coincides with parallel substitution by renamed variables. -/
theorem tyRename_eq_tySubst {S : TySig} (rho : Nat -> Nat) :
    forall (t : TyCon S), tyRename rho t = tySubst (fun i => .tvar (rho i)) t
  | .tvar _ => rfl
  | .tconst _ => rfl
  | .tarr a b => by
      simp only [tyRename, tySubst, tyRename_eq_tySubst rho a, tyRename_eq_tySubst rho b]
  | .tforall _ body => by
      have hup : upTySubst (S := S) (fun i => .tvar (rho i)) =
          fun i => .tvar (upRen rho i) := by
        funext i
        cases i with
        | zero => rfl
        | succ j => rfl
      simp only [tyRename, tySubst, hup, tyRename_eq_tySubst (upRen rho) body]
  | .tapp f a => by
      simp only [tyRename, tySubst, tyRename_eq_tySubst rho f, tyRename_eq_tySubst rho a]
  | .tlam _ body => by
      have hup : upTySubst (S := S) (fun i => .tvar (rho i)) =
          fun i => .tvar (upRen rho i) := by
        funext i
        cases i with
        | zero => rfl
        | succ j => rfl
      simp only [tyRename, tySubst, hup, tyRename_eq_tySubst (upRen rho) body]

/-- Applying a substitution after a renaming fuses into a single substitution. -/
theorem tySubst_tyRename {S : TySig} (sigma : Nat -> TyCon S) (rho : Nat -> Nat) :
    forall (t : TyCon S), tySubst sigma (tyRename rho t) = tySubst (fun i => sigma (rho i)) t
  | .tvar _ => rfl
  | .tconst _ => rfl
  | .tarr a b => by
      simp only [tyRename, tySubst, tySubst_tyRename sigma rho a, tySubst_tyRename sigma rho b]
  | .tforall _ body => by
      have hup : (fun i => upTySubst sigma (upRen rho i)) =
          upTySubst (fun i => sigma (rho i)) := by
        funext i
        cases i with
        | zero => rfl
        | succ j => rfl
      simp only [tyRename, tySubst, tySubst_tyRename (upTySubst sigma) (upRen rho) body, hup]
  | .tapp f a => by
      simp only [tyRename, tySubst, tySubst_tyRename sigma rho f, tySubst_tyRename sigma rho a]
  | .tlam _ body => by
      have hup : (fun i => upTySubst sigma (upRen rho i)) =
          upTySubst (fun i => sigma (rho i)) := by
        funext i
        cases i with
        | zero => rfl
        | succ j => rfl
      simp only [tyRename, tySubst, tySubst_tyRename (upTySubst sigma) (upRen rho) body, hup]

/-- Applying a renaming after a substitution pushes the renaming into the substitution map. -/
theorem tyRename_tySubst {S : TySig} (rho : Nat -> Nat) (sigma : Nat -> TyCon S) :
    forall (t : TyCon S),
      tyRename rho (tySubst sigma t) = tySubst (fun i => tyRename rho (sigma i)) t
  | .tvar _ => rfl
  | .tconst _ => rfl
  | .tarr a b => by
      simp only [tyRename, tySubst, tyRename_tySubst rho sigma a, tyRename_tySubst rho sigma b]
  | .tforall _ body => by
      have hup : (fun i => tyRename (upRen rho) (upTySubst sigma i)) =
          upTySubst (fun i => tyRename rho (sigma i)) := by
        funext i
        cases i with
        | zero => rfl
        | succ j =>
            simp only [upTySubst, tyShift, tyRename_comp]
            rfl
      simp only [tyRename, tySubst, tyRename_tySubst (upRen rho) (upTySubst sigma) body, hup]
  | .tapp f a => by
      simp only [tyRename, tySubst, tyRename_tySubst rho sigma f, tyRename_tySubst rho sigma a]
  | .tlam _ body => by
      have hup : (fun i => tyRename (upRen rho) (upTySubst sigma i)) =
          upTySubst (fun i => tyRename rho (sigma i)) := by
        funext i
        cases i with
        | zero => rfl
        | succ j =>
            simp only [upTySubst, tyShift, tyRename_comp]
            rfl
      simp only [tyRename, tySubst, tyRename_tySubst (upRen rho) (upTySubst sigma) body, hup]

/-- Composition of two parallel type constructor substitutions. -/
theorem tySubst_comp {S : TySig} (sigma1 sigma2 : Nat -> TyCon S) :
    forall (t : TyCon S),
      tySubst sigma1 (tySubst sigma2 t) = tySubst (fun i => tySubst sigma1 (sigma2 i)) t
  | .tvar _ => rfl
  | .tconst _ => rfl
  | .tarr a b => by
      simp only [tySubst, tySubst_comp sigma1 sigma2 a, tySubst_comp sigma1 sigma2 b]
  | .tforall _ body => by
      have hup : (fun i => tySubst (upTySubst sigma1) (upTySubst sigma2 i)) =
          upTySubst (fun i => tySubst sigma1 (sigma2 i)) := by
        funext i
        cases i with
        | zero => rfl
        | succ j =>
            simp only [upTySubst, tyShift, tySubst_tyRename, tyRename_tySubst]
      simp only [tySubst, tySubst_comp (upTySubst sigma1) (upTySubst sigma2) body, hup]
  | .tapp f a => by
      simp only [tySubst, tySubst_comp sigma1 sigma2 f, tySubst_comp sigma1 sigma2 a]
  | .tlam _ body => by
      have hup : (fun i => tySubst (upTySubst sigma1) (upTySubst sigma2 i)) =
          upTySubst (fun i => tySubst sigma1 (sigma2 i)) := by
        funext i
        cases i with
        | zero => rfl
        | succ j =>
            simp only [upTySubst, tyShift, tySubst_tyRename, tyRename_tySubst]
      simp only [tySubst, tySubst_comp (upTySubst sigma1) (upTySubst sigma2) body, hup]

/-- Substituting at index `0` into a shifted type constructor cancels the shift. -/
theorem tySubst1_tyShift {S : TySig} (t u : TyCon S) : tySubst1 (tyShift t) u = t := by
  unfold tySubst1 tyShift
  rw [tySubst_tyRename]
  exact tySubst_var t

/-- Commutation of parallel substitution with single-variable beta substitution. -/
theorem tySubst_tySubst1 {S : TySig} (sigma : Nat -> TyCon S) (body u : TyCon S) :
    tySubst sigma (tySubst1 body u) = tySubst1 (tySubst (upTySubst sigma) body) (tySubst sigma u) := by
  unfold tySubst1
  rw [tySubst_comp, tySubst_comp]
  have hfun : (fun i => tySubst sigma (consTy u TyCon.tvar i)) =
      (fun i => tySubst (consTy (tySubst sigma u) TyCon.tvar) (upTySubst sigma i)) := by
    funext i
    cases i with
    | zero => rfl
    | succ j =>
        simp only [consTy, upTySubst, tySubst]
        exact (tySubst1_tyShift (sigma j) (tySubst sigma u)).symm
  rw [hfun]

/-- Commutation of renaming with single-variable beta substitution. -/
theorem tyRename_tySubst1 {S : TySig} (rho : Nat -> Nat) (body u : TyCon S) :
    tyRename rho (tySubst1 body u) = tySubst1 (tyRename (upRen rho) body) (tyRename rho u) := by
  rw [tyRename_eq_tySubst, tyRename_eq_tySubst, tyRename_eq_tySubst]
  have hup : (fun i => TyCon.tvar (S := S) (upRen rho i)) =
      upTySubst (fun i => TyCon.tvar (rho i)) := by
    funext i
    cases i with
    | zero => rfl
    | succ j => rfl
  rw [hup]
  exact tySubst_tySubst1 (fun i => .tvar (rho i)) body u

/-- Substitution extensionality: two substitutions agreeing on all free variables of `t` yield
identical results. -/
theorem tySubst_agree {S : TySig} :
    forall (t : TyCon S) (sigma1 sigma2 : Nat -> TyCon S),
      (forall i, hasFreeTyVar i t = true -> sigma1 i = sigma2 i) ->
      tySubst sigma1 t = tySubst sigma2 t
  | .tvar j, sigma1, sigma2, hag => hag j (by simp [hasFreeTyVar])
  | .tconst _, _, _, _ => rfl
  | .tarr a b, sigma1, sigma2, hag => by
      simp only [tySubst]
      congr 1
      . exact tySubst_agree a sigma1 sigma2 (fun i hi => hag i (by simp [hasFreeTyVar, hi]))
      . exact tySubst_agree b sigma1 sigma2 (fun i hi => hag i (by simp [hasFreeTyVar, hi]))
  | .tforall _ body, sigma1, sigma2, hag => by
      simp only [tySubst]
      congr 1
      apply tySubst_agree body (upTySubst sigma1) (upTySubst sigma2)
      intro i hi
      cases i with
      | zero => rfl
      | succ j =>
          simp only [upTySubst]
          exact congrArg tyShift (hag j hi)
  | .tapp f a, sigma1, sigma2, hag => by
      simp only [tySubst]
      congr 1
      . exact tySubst_agree f sigma1 sigma2 (fun i hi => hag i (by simp [hasFreeTyVar, hi]))
      . exact tySubst_agree a sigma1 sigma2 (fun i hi => hag i (by simp [hasFreeTyVar, hi]))
  | .tlam _ body, sigma1, sigma2, hag => by
      simp only [tySubst]
      congr 1
      apply tySubst_agree body (upTySubst sigma1) (upTySubst sigma2)
      intro i hi
      cases i with
      | zero => rfl
      | succ j =>
          simp only [upTySubst]
          exact congrArg tyShift (hag j hi)

/-- Any parallel substitution leaves a closed type constructor unchanged. -/
theorem tySubst_closed {S : TySig} {t : TyCon S} (hc : IsClosedTy t)
    (sigma : Nat -> TyCon S) : tySubst sigma t = t := by
  have h1 : tySubst sigma t = tySubst TyCon.tvar t := by
    apply tySubst_agree t sigma TyCon.tvar
    intro i hi
    rw [hc i] at hi
    cases hi
  exact h1.trans (tySubst_var t)

/-- Any renaming leaves a closed type constructor unchanged. -/
theorem tyRename_closed {S : TySig} {t : TyCon S} (hc : IsClosedTy t)
    (rho : Nat -> Nat) : tyRename rho t = t := by
  rw [tyRename_eq_tySubst]
  exact tySubst_closed hc (fun i => .tvar (rho i))

/-- Free-variable test after renaming: if `i` occurs free in `tyRename rho t`, then some `j`
with `rho j = i` occurs free in `t`. -/
theorem hasFreeTyVar_tyRename_imp {S : TySig} :
    forall (t : TyCon S) (rho : Nat -> Nat) (i : Nat),
      hasFreeTyVar i (tyRename rho t) = true ->
      exists j, hasFreeTyVar j t = true /\ rho j = i
  | .tvar j, rho, i, h => by
      simp only [tyRename, hasFreeTyVar, decide_eq_true_eq] at h
      exact Exists.intro j (And.intro (by simp [hasFreeTyVar]) h.symm)
  | .tconst _, _, _, h => by cases h
  | .tarr a b, rho, i, h => by
      simp only [tyRename, hasFreeTyVar, Bool.or_eq_true] at h
      cases h with
      | inl ha =>
          cases hasFreeTyVar_tyRename_imp a rho i ha with
          | intro j hj =>
              exact Exists.intro j (And.intro (by simp [hasFreeTyVar, hj.1]) hj.2)
      | inr hb =>
          cases hasFreeTyVar_tyRename_imp b rho i hb with
          | intro j hj =>
              exact Exists.intro j (And.intro (by simp [hasFreeTyVar, hj.1]) hj.2)
  | .tforall _ body, rho, i, h => by
      cases hasFreeTyVar_tyRename_imp body (upRen rho) (i + 1) h with
      | intro j hj =>
          cases j with
          | zero => cases hj.2
          | succ j' =>
              exact Exists.intro j' (And.intro hj.1 (Nat.succ.inj hj.2))
  | .tapp f a, rho, i, h => by
      simp only [tyRename, hasFreeTyVar, Bool.or_eq_true] at h
      cases h with
      | inl hf =>
          cases hasFreeTyVar_tyRename_imp f rho i hf with
          | intro j hj =>
              exact Exists.intro j (And.intro (by simp [hasFreeTyVar, hj.1]) hj.2)
      | inr ha =>
          cases hasFreeTyVar_tyRename_imp a rho i ha with
          | intro j hj =>
              exact Exists.intro j (And.intro (by simp [hasFreeTyVar, hj.1]) hj.2)
  | .tlam _ body, rho, i, h => by
      cases hasFreeTyVar_tyRename_imp body (upRen rho) (i + 1) h with
      | intro j hj =>
          cases j with
          | zero => cases hj.2
          | succ j' =>
              exact Exists.intro j' (And.intro hj.1 (Nat.succ.inj hj.2))

/-- Free-variable test after parallel substitution: any free variable `i` of `tySubst sigma t`
comes from `sigma j` for some free variable `j` of `t`. -/
theorem hasFreeTyVar_tySubst_imp {S : TySig} :
    forall (t : TyCon S) (sigma : Nat -> TyCon S) (i : Nat),
      hasFreeTyVar i (tySubst sigma t) = true ->
      exists j, hasFreeTyVar j t = true /\ hasFreeTyVar i (sigma j) = true
  | .tvar j, _, _, h => Exists.intro j (And.intro (by simp [hasFreeTyVar]) h)
  | .tconst _, _, _, h => by cases h
  | .tarr a b, sigma, i, h => by
      simp only [tySubst, hasFreeTyVar, Bool.or_eq_true] at h
      cases h with
      | inl ha =>
          cases hasFreeTyVar_tySubst_imp a sigma i ha with
          | intro j hj =>
              exact Exists.intro j (And.intro (by simp [hasFreeTyVar, hj.1]) hj.2)
      | inr hb =>
          cases hasFreeTyVar_tySubst_imp b sigma i hb with
          | intro j hj =>
              exact Exists.intro j (And.intro (by simp [hasFreeTyVar, hj.1]) hj.2)
  | .tforall _ body, sigma, i, h => by
      cases hasFreeTyVar_tySubst_imp body (upTySubst sigma) (i + 1) h with
      | intro j hj =>
          cases j with
          | zero =>
              have hsi := hj.2
              simp only [upTySubst, hasFreeTyVar, decide_eq_true_eq] at hsi
              cases hsi
          | succ j' =>
              have hsi := hj.2
              simp only [upTySubst, tyShift] at hsi
              cases hasFreeTyVar_tyRename_imp (sigma j') (fun x => x + 1) (i + 1) hsi with
              | intro m hm =>
                  cases Nat.succ.inj hm.2
                  exact Exists.intro j' (And.intro hj.1 hm.1)
  | .tapp f a, sigma, i, h => by
      simp only [tySubst, hasFreeTyVar, Bool.or_eq_true] at h
      cases h with
      | inl hf =>
          cases hasFreeTyVar_tySubst_imp f sigma i hf with
          | intro j hj =>
              exact Exists.intro j (And.intro (by simp [hasFreeTyVar, hj.1]) hj.2)
      | inr ha =>
          cases hasFreeTyVar_tySubst_imp a sigma i ha with
          | intro j hj =>
              exact Exists.intro j (And.intro (by simp [hasFreeTyVar, hj.1]) hj.2)
  | .tlam _ body, sigma, i, h => by
      cases hasFreeTyVar_tySubst_imp body (upTySubst sigma) (i + 1) h with
      | intro j hj =>
          cases j with
          | zero =>
              have hsi := hj.2
              simp only [upTySubst, hasFreeTyVar, decide_eq_true_eq] at hsi
              cases hsi
          | succ j' =>
              have hsi := hj.2
              simp only [upTySubst, tyShift] at hsi
              cases hasFreeTyVar_tyRename_imp (sigma j') (fun x => x + 1) (i + 1) hsi with
              | intro m hm =>
                  cases Nat.succ.inj hm.2
                  exact Exists.intro j' (And.intro hj.1 hm.1)

/-- Single substitution `tySubst1 body u` preserves free-variable bounds. -/
theorem tyBound_tySubst1 {S : TySig} {n : Nat} {body u : TyCon S}
    (hb : TyBound (n + 1) body) (hu : TyBound n u) : TyBound n (tySubst1 body u) := by
  intro i hi
  cases h : hasFreeTyVar i (tySubst1 body u) with
  | false => rfl
  | true =>
      cases hasFreeTyVar_tySubst_imp body (consTy u TyCon.tvar) i h with
      | intro j hj =>
          cases j with
          | zero =>
              have hsi := hj.2
              simp only [consTy] at hsi
              rw [hu i hi] at hsi
              cases hsi
          | succ j' =>
              have hsi := hj.2
              simp only [consTy, hasFreeTyVar, decide_eq_true_eq] at hsi
              subst hsi
              have hle : n + 1 <= i + 1 := Nat.succ_le_succ hi
              have hjj := hj.1
              rw [hb (i + 1) hle] at hjj
              cases hjj

/-! ## Section 3: Kinding System and Decidable Kind Inference -/

/-- Total list lookup helper for de Bruijn contexts with definitional `0` and `i + 1` reduction. -/
def ctxGet {alpha : Type} : List alpha -> Nat -> Option alpha
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: xs, i + 1 => ctxGet xs i

/-- If `ctxGet xs i = some a`, then `i < xs.length`. -/
theorem ctxGet_lt_length {alpha : Type} :
    forall (xs : List alpha) (i : Nat) (a : alpha), ctxGet xs i = some a -> i < xs.length
  | [], _, _, h => by cases h
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: xs, i + 1, a, h => Nat.succ_lt_succ (ctxGet_lt_length xs i a h)

/-- Mapping a function over a list commutes with `ctxGet`. -/
theorem ctxGet_map {alpha beta : Type} (f : alpha -> beta) :
    forall (xs : List alpha) (i : Nat), ctxGet (xs.map f) i = (ctxGet xs i).map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => ctxGet_map f xs i

/-- Syntax-directed kinding judgment `Delta |- t : k` for System F_omega type constructors
(Definition 2.1). -/
inductive HasKind (S : TySig) : List Kind -> TyCon S -> Kind -> Prop where
  -- Variable lookup in the kind context.
  | tvar {Delta : List Kind} {i : Nat} {k : Kind} :
      ctxGet Delta i = some k -> HasKind S Delta (.tvar i) k
  -- Type constructor constant from signature `S`.
  | tconst {Delta : List Kind} (c : S.Sym) :
      HasKind S Delta (.tconst c) (S.kindOf c)
  -- Arrow type `a -> b` of kind `*`.
  | tarr {Delta : List Kind} {a b : TyCon S} :
      HasKind S Delta a .star -> HasKind S Delta b .star ->
      HasKind S Delta (.tarr a b) .star
  -- Universal type `forall (alpha : k). body` of kind `*`.
  | tforall {Delta : List Kind} {k : Kind} {body : TyCon S} :
      HasKind S (k :: Delta) body .star -> HasKind S Delta (.tforall k body) .star
  -- Type constructor application `f a` of kind `k2`.
  | tapp {Delta : List Kind} {f a : TyCon S} {k1 k2 : Kind} :
      HasKind S Delta f (.arrow k1 k2) -> HasKind S Delta a k1 ->
      HasKind S Delta (.tapp f a) k2
  -- Type-level abstraction `lam (alpha : k1). body` of kind `k1 => k2`.
  | tlam {Delta : List Kind} {k1 k2 : Kind} {body : TyCon S} :
      HasKind S (k1 :: Delta) body k2 -> HasKind S Delta (.tlam k1 body) (.arrow k1 k2)

/-- Every type constructor has at most one kind in a given kind context. -/
theorem hasKind_unique {S : TySig} {Delta : List Kind} {t : TyCon S} {k1 k2 : Kind}
    (h1 : HasKind S Delta t k1) (h2 : HasKind S Delta t k2) : k1 = k2 := by
  induction h1 generalizing k2 with
  | tvar hg1 =>
      cases h2 with
      | tvar hg2 =>
          rw [hg1] at hg2
          exact Option.some.inj hg2
  | tconst c =>
      cases h2
      rfl
  | tarr _ _ =>
      cases h2
      rfl
  | tforall _ =>
      cases h2
      rfl
  | tapp hf _ ihf _ =>
      cases h2 with
      | tapp hf2 _ =>
          have heq := ihf hf2
          cases heq
          rfl
  | tlam _ ih =>
      cases h2 with
      | tlam hb2 =>
          exact congrArg (Kind.arrow _) (ih hb2)

/-- Computable kind inference for `TyCon S`. -/
def inferKind? (S : TySig) (Delta : List Kind) : TyCon S -> Option Kind
  | .tvar i => ctxGet Delta i
  | .tconst c => some (S.kindOf c)
  | .tarr a b =>
      match inferKind? S Delta a, inferKind? S Delta b with
      | some .star, some .star => some .star
      | _, _ => none
  | .tforall k body =>
      match inferKind? S (k :: Delta) body with
      | some .star => some .star
      | _ => none
  | .tapp f a =>
      match inferKind? S Delta f, inferKind? S Delta a with
      | some (.arrow k1 k2), some k1' =>
          match decEq k1 k1' with
          | isTrue _ => some k2
          | isFalse _ => none
      | _, _ => none
  | .tlam k1 body =>
      match inferKind? S (k1 :: Delta) body with
      | some k2 => some (.arrow k1 k2)
      | none => none

/-- Soundness and completeness of `inferKind?` with respect to `HasKind`. -/
theorem inferKind?_eq_some_iff_hasKind {S : TySig} :
    forall (Delta : List Kind) (t : TyCon S) (k : Kind),
      inferKind? S Delta t = some k <-> HasKind S Delta t k := by
  intro Delta t
  induction t generalizing Delta with
  | tvar i =>
      intro k
      constructor
      . intro h; exact HasKind.tvar h
      . intro h; cases h with | tvar hg => exact hg
  | tconst c =>
      intro k
      constructor
      . intro h
        cases Option.some.inj h
        exact HasKind.tconst c
      . intro h
        cases h
        rfl
  | tarr a b iha ihb =>
      intro k
      constructor
      . intro h
        simp only [inferKind?] at h
        cases ha : inferKind? S Delta a with
        | none => rw [ha] at h; cases h
        | some ka =>
            cases ka with
            | arrow _ _ => rw [ha] at h; cases h
            | star =>
                cases hb : inferKind? S Delta b with
                | none => rw [ha, hb] at h; cases h
                | some kb =>
                    cases kb with
                    | arrow _ _ => rw [ha, hb] at h; cases h
                    | star =>
                        rw [ha, hb] at h
                        cases Option.some.inj h
                        exact HasKind.tarr ((iha Delta .star).mp ha) ((ihb Delta .star).mp hb)
      . intro h
        cases h with
        | tarr ha hb =>
            simp only [inferKind?, (iha Delta .star).mpr ha, (ihb Delta .star).mpr hb]
  | tforall k1 body ih =>
      intro k
      constructor
      . intro h
        simp only [inferKind?] at h
        cases hb : inferKind? S (k1 :: Delta) body with
        | none => rw [hb] at h; cases h
        | some kb =>
            cases kb with
            | arrow _ _ => rw [hb] at h; cases h
            | star =>
                rw [hb] at h
                cases Option.some.inj h
                exact HasKind.tforall ((ih (k1 :: Delta) .star).mp hb)
      . intro h
        cases h with
        | tforall hb =>
            simp only [inferKind?, (ih (k1 :: Delta) .star).mpr hb]
  | tapp f a ihf iha =>
      intro k
      constructor
      . intro h
        simp only [inferKind?] at h
        cases hf : inferKind? S Delta f with
        | none => rw [hf] at h; cases h
        | some kf =>
            cases kf with
            | star => rw [hf] at h; cases h
            | arrow k1 k2 =>
                cases ha : inferKind? S Delta a with
                | none => rw [hf, ha] at h; cases h
                | some k1' =>
                    rw [hf, ha] at h
                    dsimp only at h
                    cases hdec : decEq k1 k1' with
                    | isFalse _ => simp only [hdec] at h; cases h
                    | isTrue heq =>
                        simp only [hdec] at h
                        cases heq
                        cases Option.some.inj h
                        exact HasKind.tapp ((ihf Delta (.arrow k1 k)).mp hf)
                          ((iha Delta k1).mp ha)
      . intro h
        cases h with
        | tapp hf ha =>
            rename_i k1
            simp only [inferKind?, (ihf Delta (.arrow k1 k)).mpr hf, (iha Delta k1).mpr ha]
            cases hdec : decEq k1 k1 with
            | isTrue _ => rfl
            | isFalse hne => exact False.elim (hne rfl)
  | tlam k1 body ih =>
      intro k
      constructor
      . intro h
        simp only [inferKind?] at h
        cases hb : inferKind? S (k1 :: Delta) body with
        | none => rw [hb] at h; cases h
        | some k2 =>
            rw [hb] at h
            cases Option.some.inj h
            exact HasKind.tlam ((ih (k1 :: Delta) k2).mp hb)
      . intro h
        cases h with
        | tlam hb =>
            rename_i k2
            simp only [inferKind?, (ih (k1 :: Delta) k2).mpr hb]

/-- Every well-kinded type constructor in context `Delta` has all free variables `< Delta.length`. -/
theorem hasKind_tyBound {S : TySig} {Delta : List Kind} {t : TyCon S} {k : Kind}
    (hk : HasKind S Delta t k) : TyBound Delta.length t := by
  induction hk with
  | tvar hg =>
      rename_i Delta' i k'
      intro j hj
      have hlt : i < Delta'.length := ctxGet_lt_length Delta' i k' hg
      have hne : Ne j i := Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt hj)
      simp only [hasFreeTyVar, decide_eq_false_iff_not]
      exact hne
  | tconst _ =>
      intro _ _; rfl
  | tarr _ _ iha ihb =>
      intro j hj
      simp only [hasFreeTyVar, iha j hj, ihb j hj, Bool.false_or]
  | tforall _ ih =>
      intro j hj
      exact ih (j + 1) (Nat.succ_le_succ hj)
  | tapp _ _ ihf iha =>
      intro j hj
      simp only [hasFreeTyVar, ihf j hj, iha j hj, Bool.false_or]
  | tlam _ ih =>
      intro j hj
      exact ih (j + 1) (Nat.succ_le_succ hj)

/-- Every type constructor well-kinded in the empty context is closed. -/
theorem hasKind_nil_isClosedTy {S : TySig} {t : TyCon S} {k : Kind}
    (hk : HasKind S [] t k) : IsClosedTy t :=
  tyBound_zero_iff_isClosedTy.mp (hasKind_tyBound hk)

/-- Kinding is preserved under any context-respecting variable renaming. -/
theorem hasKind_tyRename {S : TySig} {Delta Delta' : List Kind} {rho : Nat -> Nat}
    {t : TyCon S} {k : Kind}
    (hk : HasKind S Delta t k)
    (hrho : forall i k', ctxGet Delta i = some k' -> ctxGet Delta' (rho i) = some k') :
    HasKind S Delta' (tyRename rho t) k := by
  induction hk generalizing Delta' rho with
  | tvar hg => exact HasKind.tvar (hrho _ _ hg)
  | tconst c => exact HasKind.tconst c
  | tarr _ _ iha ihb => exact HasKind.tarr (iha hrho) (ihb hrho)
  | tforall _ ih =>
      rename_i k1 _
      apply HasKind.tforall
      apply ih
      intro i k' hg
      cases i with
      | zero => exact hg
      | succ j => exact hrho j k' hg
  | tapp _ _ ihf iha => exact HasKind.tapp (ihf hrho) (iha hrho)
  | tlam _ ih =>
      rename_i k1 _ _
      apply HasKind.tlam
      apply ih
      intro i k' hg
      cases i with
      | zero => exact hg
      | succ j => exact hrho j k' hg

/-- Weakening of kinding by prepending one binder kind to the context. -/
theorem hasKind_tyShift {S : TySig} {Delta : List Kind} {t : TyCon S} {k k0 : Kind}
    (hk : HasKind S Delta t k) : HasKind S (k0 :: Delta) (tyShift t) k :=
  hasKind_tyRename hk (fun _ _ hg => hg)

/-- Weakening of a closed type constructor from `[]` into any kind context `Delta`. -/
theorem hasKind_of_nil {S : TySig} {Delta : List Kind} {t : TyCon S} {k : Kind}
    (hk : HasKind S [] t k) : HasKind S Delta t k := by
  have hren : HasKind S Delta (tyRename id t) k :=
    hasKind_tyRename hk (fun _ _ hg => by cases hg)
  rw [tyRename_id] at hren
  exact hren

/-- Kinding is preserved under parallel type constructor substitution. -/
theorem hasKind_tySubst {S : TySig} {Delta Delta' : List Kind} {sigma : Nat -> TyCon S}
    {t : TyCon S} {k : Kind}
    (hk : HasKind S Delta t k)
    (hsub : forall i k', ctxGet Delta i = some k' -> HasKind S Delta' (sigma i) k') :
    HasKind S Delta' (tySubst sigma t) k := by
  induction hk generalizing Delta' sigma with
  | tvar hg => exact hsub _ _ hg
  | tconst c => exact HasKind.tconst c
  | tarr _ _ iha ihb => exact HasKind.tarr (iha hsub) (ihb hsub)
  | tforall _ ih =>
      rename_i k1 _
      apply HasKind.tforall
      apply ih
      intro i k' hg
      cases i with
      | zero => exact HasKind.tvar hg
      | succ j => exact hasKind_tyShift (hsub j k' hg)
  | tapp _ _ ihf iha => exact HasKind.tapp (ihf hsub) (iha hsub)
  | tlam _ ih =>
      rename_i k1 _ _
      apply HasKind.tlam
      apply ih
      intro i k' hg
      cases i with
      | zero => exact HasKind.tvar hg
      | succ j => exact hasKind_tyShift (hsub j k' hg)

/-- Single-variable beta substitution preserves kinding. -/
theorem hasKind_tySubst1 {S : TySig} {Delta : List Kind} {body u : TyCon S} {k1 k2 : Kind}
    (hb : HasKind S (k1 :: Delta) body k2) (hu : HasKind S Delta u k1) :
    HasKind S Delta (tySubst1 body u) k2 := by
  apply hasKind_tySubst hb
  intro i k' hg
  cases i with
  | zero =>
      cases Option.some.inj hg
      exact hu
  | succ j => exact HasKind.tvar hg

/-- The canonical inhabitant `chi S k` has kind `k` in every kind context `Delta`. -/
theorem hasKind_chi {S : TySig} :
    forall (k : Kind) (Delta : List Kind), HasKind S Delta (chi S k) k
  | .star, Delta => by
      have h : HasKind S Delta (.tconst S.baseSym) (S.kindOf S.baseSym) := HasKind.tconst S.baseSym
      rw [S.baseSym_kind] at h
      exact h
  | .arrow k1 k2, Delta => HasKind.tlam (hasKind_chi k2 (k1 :: Delta))

/-! ## Section 4: Type Beta-Reduction, Takahashi Parallel Reduction, and Confluence -/

/-- One-step compatible beta-reduction on type constructors (Section 2). -/
inductive TyBeta (S : TySig) : ARS (TyCon S) where
  -- Top-level beta-redex `(lam k. body) a -> body[0 := a]`.
  | beta (k : Kind) (body a : TyCon S) : TyBeta S (.tapp (.tlam k body) a) (tySubst1 body a)
  -- Congruence in the domain of an arrow type.
  | tarrL {a a' b : TyCon S} : TyBeta S a a' -> TyBeta S (.tarr a b) (.tarr a' b)
  -- Congruence in the codomain of an arrow type.
  | tarrR {a b b' : TyCon S} : TyBeta S b b' -> TyBeta S (.tarr a b) (.tarr a b')
  -- Congruence under a universal quantifier.
  | tforall {k : Kind} {b b' : TyCon S} :
      TyBeta S b b' -> TyBeta S (.tforall k b) (.tforall k b')
  -- Congruence in the function position of type application.
  | tappL {f f' a : TyCon S} : TyBeta S f f' -> TyBeta S (.tapp f a) (.tapp f' a)
  -- Congruence in the argument position of type application.
  | tappR {f a a' : TyCon S} : TyBeta S a a' -> TyBeta S (.tapp f a) (.tapp f a')
  -- Congruence under a type-level lambda abstraction.
  | tlam {k : Kind} {b b' : TyCon S} : TyBeta S b b' -> TyBeta S (.tlam k b) (.tlam k b')

/-- Reflexive-transitive closure of `TyBeta S`. -/
abbrev TyBetaStar (S : TySig) : ARS (TyCon S) := RedStar (TyBeta S)

/-- Beta-conversion (`=_beta`) on type constructors. -/
abbrev TyConv (S : TySig) : ARS (TyCon S) := Conv (TyBeta S)

/-- `TyBeta` is preserved by any de Bruijn renaming. -/
theorem tyBeta_tyRename {S : TySig} (rho : Nat -> Nat) {t t' : TyCon S}
    (h : TyBeta S t t') : TyBeta S (tyRename rho t) (tyRename rho t') := by
  induction h generalizing rho with
  | beta k body a =>
      rw [tyRename_tySubst1]
      exact TyBeta.beta k (tyRename (upRen rho) body) (tyRename rho a)
  | tarrL _ ih => exact TyBeta.tarrL (ih rho)
  | tarrR _ ih => exact TyBeta.tarrR (ih rho)
  | tforall _ ih => exact TyBeta.tforall (ih (upRen rho))
  | tappL _ ih => exact TyBeta.tappL (ih rho)
  | tappR _ ih => exact TyBeta.tappR (ih rho)
  | tlam _ ih => exact TyBeta.tlam (ih (upRen rho))

/-- `TyBeta` is reflected by any de Bruijn renaming (no new beta-redexes are created). -/
theorem tyBeta_of_tyRename {S : TySig} :
    forall (t : TyCon S) (rho : Nat -> Nat) (v : TyCon S),
      TyBeta S (tyRename rho t) v ->
      exists t', TyBeta S t t' /\ v = tyRename rho t'
  | .tvar _, _, _, h => by cases h
  | .tconst _, _, _, h => by cases h
  | .tarr a b, rho, v, h => by
      cases h with
      | tarrL ha =>
          cases tyBeta_of_tyRename a rho _ ha with
          | intro a' ha' =>
              exact Exists.intro (.tarr a' b) (And.intro (TyBeta.tarrL ha'.1) (by rw [ha'.2]; rfl))
      | tarrR hb =>
          cases tyBeta_of_tyRename b rho _ hb with
          | intro b' hb' =>
              exact Exists.intro (.tarr a b') (And.intro (TyBeta.tarrR hb'.1) (by rw [hb'.2]; rfl))
  | .tforall k body, rho, v, h => by
      cases h with
      | tforall hb =>
          cases tyBeta_of_tyRename body (upRen rho) _ hb with
          | intro b' hb' =>
              exact Exists.intro (.tforall k b')
                (And.intro (TyBeta.tforall hb'.1) (by rw [hb'.2]; rfl))
  | .tapp f a, rho, v, h => by
      cases f with
      | tlam k0 body =>
          cases h with
          | beta _ _ _ =>
              exact Exists.intro (tySubst1 body a)
                (And.intro (TyBeta.beta k0 body a) (tyRename_tySubst1 rho body a).symm)
          | tappL hf =>
              cases tyBeta_of_tyRename (.tlam k0 body) rho _ hf with
              | intro f' hf' =>
                  exact Exists.intro (.tapp f' a)
                    (And.intro (TyBeta.tappL hf'.1) (by rw [hf'.2]; rfl))
          | tappR ha =>
              cases tyBeta_of_tyRename a rho _ ha with
              | intro a' ha' =>
                  exact Exists.intro (.tapp (.tlam k0 body) a')
                    (And.intro (TyBeta.tappR ha'.1) (by rw [ha'.2]; rfl))
      | tvar i =>
          cases h with
          | tappL hf => cases hf
          | tappR ha =>
              cases tyBeta_of_tyRename a rho _ ha with
              | intro a' ha' =>
                  exact Exists.intro (.tapp (.tvar i) a')
                    (And.intro (TyBeta.tappR ha'.1) (by rw [ha'.2]; rfl))
      | tconst c =>
          cases h with
          | tappL hf => cases hf
          | tappR ha =>
              cases tyBeta_of_tyRename a rho _ ha with
              | intro a' ha' =>
                  exact Exists.intro (.tapp (.tconst c) a')
                    (And.intro (TyBeta.tappR ha'.1) (by rw [ha'.2]; rfl))
      | tarr x y =>
          cases h with
          | tappL hf =>
              cases tyBeta_of_tyRename (.tarr x y) rho _ hf with
              | intro f' hf' =>
                  exact Exists.intro (.tapp f' a)
                    (And.intro (TyBeta.tappL hf'.1) (by rw [hf'.2]; rfl))
          | tappR ha =>
              cases tyBeta_of_tyRename a rho _ ha with
              | intro a' ha' =>
                  exact Exists.intro (.tapp (.tarr x y) a')
                    (And.intro (TyBeta.tappR ha'.1) (by rw [ha'.2]; rfl))
      | tforall k0 body =>
          cases h with
          | tappL hf =>
              cases tyBeta_of_tyRename (.tforall k0 body) rho _ hf with
              | intro f' hf' =>
                  exact Exists.intro (.tapp f' a)
                    (And.intro (TyBeta.tappL hf'.1) (by rw [hf'.2]; rfl))
          | tappR ha =>
              cases tyBeta_of_tyRename a rho _ ha with
              | intro a' ha' =>
                  exact Exists.intro (.tapp (.tforall k0 body) a')
                    (And.intro (TyBeta.tappR ha'.1) (by rw [ha'.2]; rfl))
      | tapp f1 f2 =>
          cases h with
          | tappL hf =>
              cases tyBeta_of_tyRename (.tapp f1 f2) rho _ hf with
              | intro f' hf' =>
                  exact Exists.intro (.tapp f' a)
                    (And.intro (TyBeta.tappL hf'.1) (by rw [hf'.2]; rfl))
          | tappR ha =>
              cases tyBeta_of_tyRename a rho _ ha with
              | intro a' ha' =>
                  exact Exists.intro (.tapp (.tapp f1 f2) a')
                    (And.intro (TyBeta.tappR ha'.1) (by rw [ha'.2]; rfl))
  | .tlam k body, rho, v, h => by
      cases h with
      | tlam hb =>
          cases tyBeta_of_tyRename body (upRen rho) _ hb with
          | intro b' hb' =>
              exact Exists.intro (.tlam k b') (And.intro (TyBeta.tlam hb'.1) (by rw [hb'.2]; rfl))

/-- `TyBeta` is preserved by parallel type constructor substitution. -/
theorem tyBeta_tySubst {S : TySig} (sigma : Nat -> TyCon S) {t t' : TyCon S}
    (h : TyBeta S t t') : TyBeta S (tySubst sigma t) (tySubst sigma t') := by
  induction h generalizing sigma with
  | beta k body a =>
      rw [tySubst_tySubst1]
      exact TyBeta.beta k (tySubst (upTySubst sigma) body) (tySubst sigma a)
  | tarrL _ ih => exact TyBeta.tarrL (ih sigma)
  | tarrR _ ih => exact TyBeta.tarrR (ih sigma)
  | tforall _ ih => exact TyBeta.tforall (ih (upTySubst sigma))
  | tappL _ ih => exact TyBeta.tappL (ih sigma)
  | tappR _ ih => exact TyBeta.tappR (ih sigma)
  | tlam _ ih => exact TyBeta.tlam (ih (upTySubst sigma))

/-- `TyBeta` preserves kinding (subject reduction for type constructors). -/
theorem tyBeta_subject_reduction {S : TySig} {Delta : List Kind} {t t' : TyCon S} {k : Kind}
    (hk : HasKind S Delta t k) (hstep : TyBeta S t t') : HasKind S Delta t' k := by
  induction hstep generalizing Delta k with
  | beta k0 body a =>
      cases hk with
      | tapp hf ha =>
          cases hf with
          | tlam hb => exact hasKind_tySubst1 hb ha
  | tarrL _ ih =>
      cases hk with
      | tarr ha hb => exact HasKind.tarr (ih ha) hb
  | tarrR _ ih =>
      cases hk with
      | tarr ha hb => exact HasKind.tarr ha (ih hb)
  | tforall _ ih =>
      cases hk with
      | tforall hb => exact HasKind.tforall (ih hb)
  | tappL _ ih =>
      cases hk with
      | tapp hf ha => exact HasKind.tapp (ih hf) ha
  | tappR _ ih =>
      cases hk with
      | tapp hf ha => exact HasKind.tapp hf (ih ha)
  | tlam _ ih =>
      cases hk with
      | tlam hb => exact HasKind.tlam (ih hb)

/-- `TyBetaStar` preserves kinding. -/
theorem tyBetaStar_subject_reduction {S : TySig} {Delta : List Kind} {t t' : TyCon S} {k : Kind}
    (hk : HasKind S Delta t k) (hred : TyBetaStar S t t') : HasKind S Delta t' k := by
  induction hred with
  | refl => exact hk
  | tail _ hstep ih => exact tyBeta_subject_reduction ih hstep

/-- `TyBeta` preserves free-variable bounds. -/
theorem tyBeta_preserves_tyBound {S : TySig} {n : Nat} {t t' : TyCon S}
    (hstep : TyBeta S t t') (hb : TyBound n t) : TyBound n t' := by
  induction hstep generalizing n with
  | beta k body a =>
      have hbody : TyBound (n + 1) body := fun i hi => by
        cases i with
        | zero => cases hi
        | succ j =>
            have h0 := hb j (Nat.le_of_succ_le_succ hi)
            simp only [hasFreeTyVar, Bool.or_eq_false_iff] at h0
            exact h0.1
      have ha : TyBound n a := fun i hi => by
        have h0 := hb i hi
        simp only [hasFreeTyVar, Bool.or_eq_false_iff] at h0
        exact h0.2
      exact tyBound_tySubst1 hbody ha
  | tarrL _ ih =>
      intro i hi
      have h0 := hb i hi
      simp only [hasFreeTyVar, Bool.or_eq_false_iff] at h0
      have ha' := ih (fun j hj => (Bool.or_eq_false_iff.mp (hb j hj)).1) i hi
      simp only [hasFreeTyVar, ha', h0.2, Bool.false_or]
  | tarrR _ ih =>
      intro i hi
      have h0 := hb i hi
      simp only [hasFreeTyVar, Bool.or_eq_false_iff] at h0
      have hb' := ih (fun j hj => (Bool.or_eq_false_iff.mp (hb j hj)).2) i hi
      simp only [hasFreeTyVar, h0.1, hb', Bool.false_or]
  | tforall _ ih =>
      intro i hi
      have hb' : TyBound (n + 1) _ := fun j hj => by
        cases j with
        | zero => cases hj
        | succ j' => exact hb j' (Nat.le_of_succ_le_succ hj)
      exact ih hb' (i + 1) (Nat.succ_le_succ hi)
  | tappL _ ih =>
      intro i hi
      have h0 := hb i hi
      simp only [hasFreeTyVar, Bool.or_eq_false_iff] at h0
      have hf' := ih (fun j hj => (Bool.or_eq_false_iff.mp (hb j hj)).1) i hi
      simp only [hasFreeTyVar, hf', h0.2, Bool.false_or]
  | tappR _ ih =>
      intro i hi
      have h0 := hb i hi
      simp only [hasFreeTyVar, Bool.or_eq_false_iff] at h0
      have ha' := ih (fun j hj => (Bool.or_eq_false_iff.mp (hb j hj)).2) i hi
      simp only [hasFreeTyVar, h0.1, ha', Bool.false_or]
  | tlam _ ih =>
      intro i hi
      have hb' : TyBound (n + 1) _ := fun j hj => by
        cases j with
        | zero => cases hj
        | succ j' => exact hb j' (Nat.le_of_succ_le_succ hj)
      exact ih hb' (i + 1) (Nat.succ_le_succ hi)

/-- `TyBetaStar` preserves congruence in `tarr`. -/
theorem tyBetaStar_tarr {S : TySig} {a a' b b' : TyCon S}
    (ha : TyBetaStar S a a') (hb : TyBetaStar S b b') :
    TyBetaStar S (.tarr a b) (.tarr a' b') := by
  have h1 : TyBetaStar S (.tarr a b) (.tarr a' b) := by
    induction ha with
    | refl => exact RedStar.refl _
    | tail _ hstep ih => exact RedStar.tail ih (TyBeta.tarrL hstep)
  have h2 : TyBetaStar S (.tarr a' b) (.tarr a' b') := by
    induction hb with
    | refl => exact RedStar.refl _
    | tail _ hstep ih => exact RedStar.tail ih (TyBeta.tarrR hstep)
  exact RedStar.trans h1 h2

/-- `TyBetaStar` preserves congruence under `tforall`. -/
theorem tyBetaStar_tforall {S : TySig} {k : Kind} {b b' : TyCon S}
    (hb : TyBetaStar S b b') : TyBetaStar S (.tforall k b) (.tforall k b') := by
  induction hb with
  | refl => exact RedStar.refl _
  | tail _ hstep ih => exact RedStar.tail ih (TyBeta.tforall hstep)

/-- `TyBetaStar` preserves congruence in `tapp`. -/
theorem tyBetaStar_tapp {S : TySig} {f f' a a' : TyCon S}
    (hf : TyBetaStar S f f') (ha : TyBetaStar S a a') :
    TyBetaStar S (.tapp f a) (.tapp f' a') := by
  have h1 : TyBetaStar S (.tapp f a) (.tapp f' a) := by
    induction hf with
    | refl => exact RedStar.refl _
    | tail _ hstep ih => exact RedStar.tail ih (TyBeta.tappL hstep)
  have h2 : TyBetaStar S (.tapp f' a) (.tapp f' a') := by
    induction ha with
    | refl => exact RedStar.refl _
    | tail _ hstep ih => exact RedStar.tail ih (TyBeta.tappR hstep)
  exact RedStar.trans h1 h2

/-- `TyBetaStar` preserves congruence under `tlam`. -/
theorem tyBetaStar_tlam {S : TySig} {k : Kind} {b b' : TyCon S}
    (hb : TyBetaStar S b b') : TyBetaStar S (.tlam k b) (.tlam k b') := by
  induction hb with
  | refl => exact RedStar.refl _
  | tail _ hstep ih => exact RedStar.tail ih (TyBeta.tlam hstep)

/-- `TyBetaStar` is preserved under variable renaming. -/
theorem tyBetaStar_tyRename {S : TySig} (rho : Nat -> Nat) {t t' : TyCon S}
    (h : TyBetaStar S t t') : TyBetaStar S (tyRename rho t) (tyRename rho t') := by
  induction h with
  | refl => exact RedStar.refl _
  | tail _ hstep ih => exact RedStar.tail ih (tyBeta_tyRename rho hstep)

/-- `TyBetaStar` is preserved under parallel substitution on the target term. -/
theorem tyBetaStar_tySubst {S : TySig} (sigma : Nat -> TyCon S) {t t' : TyCon S}
    (h : TyBetaStar S t t') : TyBetaStar S (tySubst sigma t) (tySubst sigma t') := by
  induction h with
  | refl => exact RedStar.refl _
  | tail _ hstep ih => exact RedStar.tail ih (tyBeta_tySubst sigma hstep)

/-- `TyBetaStar` is preserved under pointwise reduction of the substitution map. -/
theorem tyBetaStar_tySubst_map {S : TySig} :
    forall (t : TyCon S) (sigma1 sigma2 : Nat -> TyCon S),
      (forall i, TyBetaStar S (sigma1 i) (sigma2 i)) ->
      TyBetaStar S (tySubst sigma1 t) (tySubst sigma2 t)
  | .tvar i, _, _, h => h i
  | .tconst _, _, _, _ => RedStar.refl _
  | .tarr a b, s1, s2, h =>
      tyBetaStar_tarr (tyBetaStar_tySubst_map a s1 s2 h) (tyBetaStar_tySubst_map b s1 s2 h)
  | .tforall _ body, s1, s2, h => by
      apply tyBetaStar_tforall
      apply tyBetaStar_tySubst_map body (upTySubst s1) (upTySubst s2)
      intro i
      cases i with
      | zero => exact RedStar.refl _
      | succ j => exact tyBetaStar_tyRename (fun x => x + 1) (h j)
  | .tapp f a, s1, s2, h =>
      tyBetaStar_tapp (tyBetaStar_tySubst_map f s1 s2 h) (tyBetaStar_tySubst_map a s1 s2 h)
  | .tlam _ body, s1, s2, h => by
      apply tyBetaStar_tlam
      apply tyBetaStar_tySubst_map body (upTySubst s1) (upTySubst s2)
      intro i
      cases i with
      | zero => exact RedStar.refl _
      | succ j => exact tyBetaStar_tyRename (fun x => x + 1) (h j)

/-- Simultaneous (Tait-Martin-Lof / Takahashi) parallel beta-reduction on type constructors. -/
inductive TyPar (S : TySig) : ARS (TyCon S) where
  -- Reflexive variable step.
  | tvar (i : Nat) : TyPar S (.tvar i) (.tvar i)
  -- Reflexive constant step.
  | tconst (c : S.Sym) : TyPar S (.tconst c) (.tconst c)
  -- Parallel reduction in both sides of an arrow type.
  | tarr {a a' b b' : TyCon S} :
      TyPar S a a' -> TyPar S b b' -> TyPar S (.tarr a b) (.tarr a' b')
  -- Parallel reduction under a universal quantifier.
  | tforall {k : Kind} {b b' : TyCon S} :
      TyPar S b b' -> TyPar S (.tforall k b) (.tforall k b')
  -- Parallel reduction in both parts of a type application.
  | tapp {f f' a a' : TyCon S} :
      TyPar S f f' -> TyPar S a a' -> TyPar S (.tapp f a) (.tapp f' a')
  -- Parallel reduction under a type abstraction.
  | tlam {k : Kind} {b b' : TyCon S} :
      TyPar S b b' -> TyPar S (.tlam k b) (.tlam k b')
  -- Simultaneous beta contraction `(lam k. b) a => b'[0 := a']`.
  | beta {k : Kind} {b b' a a' : TyCon S} :
      TyPar S b b' -> TyPar S a a' -> TyPar S (.tapp (.tlam k b) a) (tySubst1 b' a')

/-- `TyPar S` is reflexive on all type constructors. -/
theorem tyPar_refl {S : TySig} : forall (t : TyCon S), TyPar S t t
  | .tvar i => TyPar.tvar i
  | .tconst c => TyPar.tconst c
  | .tarr a b => TyPar.tarr (tyPar_refl a) (tyPar_refl b)
  | .tforall _ body => TyPar.tforall (tyPar_refl body)
  | .tapp f a => TyPar.tapp (tyPar_refl f) (tyPar_refl a)
  | .tlam _ body => TyPar.tlam (tyPar_refl body)

/-- Every single `TyBeta S` step embeds into `TyPar S`. -/
theorem tyPar_of_tyBeta {S : TySig} {t t' : TyCon S} (h : TyBeta S t t') : TyPar S t t' := by
  induction h with
  | beta _ body a => exact TyPar.beta (tyPar_refl body) (tyPar_refl a)
  | tarrL _ ih => exact TyPar.tarr ih (tyPar_refl _)
  | tarrR _ ih => exact TyPar.tarr (tyPar_refl _) ih
  | tforall _ ih => exact TyPar.tforall ih
  | tappL _ ih => exact TyPar.tapp ih (tyPar_refl _)
  | tappR _ ih => exact TyPar.tapp (tyPar_refl _) ih
  | tlam _ ih => exact TyPar.tlam ih

/-- Every `TyPar S` step embeds into multi-step `TyBetaStar S`. -/
theorem tyPar_to_tyBetaStar {S : TySig} {t t' : TyCon S} (h : TyPar S t t') :
    TyBetaStar S t t' := by
  induction h with
  | tvar _ => exact RedStar.refl _
  | tconst _ => exact RedStar.refl _
  | tarr _ _ iha ihb => exact tyBetaStar_tarr iha ihb
  | tforall _ ih => exact tyBetaStar_tforall ih
  | tapp _ _ ihf iha => exact tyBetaStar_tapp ihf iha
  | tlam _ ih => exact tyBetaStar_tlam ih
  | @beta k b b' a a' _ _ ihb iha =>
      have h1 : TyBetaStar S (.tapp (.tlam k b) a) (.tapp (.tlam k b') a') :=
        tyBetaStar_tapp (tyBetaStar_tlam ihb) iha
      exact RedStar.tail h1 (TyBeta.beta k b' a')

/-- `TyPar S` is preserved under arbitrary variable renaming. -/
theorem tyPar_tyRename {S : TySig} (rho : Nat -> Nat) {t t' : TyCon S}
    (h : TyPar S t t') : TyPar S (tyRename rho t) (tyRename rho t') := by
  induction h generalizing rho with
  | tvar i => exact TyPar.tvar (rho i)
  | tconst c => exact TyPar.tconst c
  | tarr _ _ iha ihb => exact TyPar.tarr (iha rho) (ihb rho)
  | tforall _ ih => exact TyPar.tforall (ih (upRen rho))
  | tapp _ _ ihf iha => exact TyPar.tapp (ihf rho) (iha rho)
  | tlam _ ih => exact TyPar.tlam (ih (upRen rho))
  | beta _ _ ihb iha =>
      rw [tyRename_tySubst1]
      exact TyPar.beta (ihb (upRen rho)) (iha rho)

/-- `TyPar S` is preserved under simultaneous parallel substitution. -/
theorem tyPar_tySubst {S : TySig} {t t' : TyCon S} {sigma sigma' : Nat -> TyCon S}
    (ht : TyPar S t t') (hs : forall i, TyPar S (sigma i) (sigma' i)) :
    TyPar S (tySubst sigma t) (tySubst sigma' t') := by
  induction ht generalizing sigma sigma' with
  | tvar i => exact hs i
  | tconst c => exact TyPar.tconst c
  | tarr _ _ iha ihb => exact TyPar.tarr (iha hs) (ihb hs)
  | tforall _ ih =>
      apply TyPar.tforall
      apply ih
      intro i
      cases i with
      | zero => exact TyPar.tvar 0
      | succ j => exact tyPar_tyRename (fun x => x + 1) (hs j)
  | tapp _ _ ihf iha => exact TyPar.tapp (ihf hs) (iha hs)
  | tlam _ ih =>
      apply TyPar.tlam
      apply ih
      intro i
      cases i with
      | zero => exact TyPar.tvar 0
      | succ j => exact tyPar_tyRename (fun x => x + 1) (hs j)
  | beta _ _ ihb iha =>
      rw [tySubst_tySubst1]
      apply TyPar.beta
      . apply ihb
        intro i
        cases i with
        | zero => exact TyPar.tvar 0
        | succ j => exact tyPar_tyRename (fun x => x + 1) (hs j)
      . exact iha hs

/-- `TyPar S` is preserved under single-variable substitution. -/
theorem tyPar_tySubst1 {S : TySig} {b b' a a' : TyCon S}
    (hb : TyPar S b b') (ha : TyPar S a a') :
    TyPar S (tySubst1 b a) (tySubst1 b' a') := by
  apply tyPar_tySubst hb
  intro i
  cases i with
  | zero => exact ha
  | succ j => exact TyPar.tvar j

/-- Takahashi's complete development `tyDev`: contracts all currently visible beta-redexes
simultaneously. -/
def tyDev {S : TySig} : TyCon S -> TyCon S
  | .tvar i => .tvar i
  | .tconst c => .tconst c
  | .tarr a b => .tarr (tyDev a) (tyDev b)
  | .tforall k body => .tforall k (tyDev body)
  | .tapp (.tlam _ body) a => tySubst1 (tyDev body) (tyDev a)
  | .tapp f a => .tapp (tyDev f) (tyDev a)
  | .tlam k body => .tlam k (tyDev body)

/-- **Takahashi's Triangle Lemma:** Every parallel reduct `t'` of `t` parallel-reduces to the
complete development `tyDev t`. -/
theorem tyPar_tyDev {S : TySig} {t t' : TyCon S} (h : TyPar S t t') :
    TyPar S t' (tyDev t) := by
  induction h with
  | tvar i => exact TyPar.tvar i
  | tconst c => exact TyPar.tconst c
  | tarr _ _ iha ihb => exact TyPar.tarr iha ihb
  | tforall _ ih => exact TyPar.tforall ih
  | tlam _ ih => exact TyPar.tlam ih
  | beta _ _ ihb iha => exact tyPar_tySubst1 ihb iha
  | tapp hf _ ihf iha =>
      cases hf with
      | tlam hbody =>
          cases ihf with
          | tlam ihb => exact TyPar.beta ihb iha
      | tvar _ => exact TyPar.tapp ihf iha
      | tconst _ => exact TyPar.tapp ihf iha
      | tarr _ _ => exact TyPar.tapp ihf iha
      | tforall _ => exact TyPar.tapp ihf iha
      | tapp _ _ => exact TyPar.tapp ihf iha
      | beta _ _ => exact TyPar.tapp ihf iha

/-- Unconditional Diamond property of parallel reduction `TyPar S`. -/
theorem tyPar_diamond {S : TySig} : Diamond (TyPar S) :=
  fun x _ _ hxy hxz => Exists.intro (tyDev x) (And.intro (tyPar_tyDev hxy) (tyPar_tyDev hxz))

/-- **Confluence of Type Constructor Beta-Reduction:** `TyBeta S` is unconditionally confluent
on all de Bruijn type constructors (via `Huet80.diamond_of_sandwich`). -/
theorem tyBeta_confluent {S : TySig} : Confluent (TyBeta S) :=
  diamond_of_sandwich (fun _ _ => tyPar_of_tyBeta) (fun _ _ => tyPar_to_tyBetaStar) tyPar_diamond

/-- **Church-Rosser Property of Type Beta-Conversion:** Convertible type constructors are
joinable under `TyBetaStar S`. -/
theorem tyBeta_cr {S : TySig} : CR (TyBeta S) :=
  cr_iff_confluent.mpr tyBeta_confluent

/-- A type constant `tconst c` is in `TyBeta`-normal form. -/
theorem tyBetaStar_tconst_inv {S : TySig} {c : S.Sym} {u : TyCon S}
    (h : TyBetaStar S (.tconst c) u) : u = .tconst c := by
  cases h.cases_head with
  | inl heq => exact heq.symm
  | inr hex =>
      cases hex with
      | intro _ hw => cases hw.1

/-- Multi-step beta-reduction preserves the outer `tarr` constructor. -/
theorem tyBetaStar_tarr_inv {S : TySig} {a b u : TyCon S}
    (h : TyBetaStar S (.tarr a b) u) :
    exists a' b', u = .tarr a' b' /\ TyBetaStar S a a' /\ TyBetaStar S b b' := by
  induction h with
  | refl =>
      exact Exists.intro a (Exists.intro b (And.intro rfl (And.intro (RedStar.refl a) (RedStar.refl b))))
  | tail _ hstep ih =>
      cases ih with
      | intro a1 ih1 =>
          cases ih1 with
          | intro b1 ih2 =>
              cases ih2.1
              cases hstep with
              | tarrL hs =>
                  exact Exists.intro _ (Exists.intro b1
                    (And.intro rfl (And.intro (RedStar.tail ih2.2.1 hs) ih2.2.2)))
              | tarrR hs =>
                  exact Exists.intro a1 (Exists.intro _
                    (And.intro rfl (And.intro ih2.2.1 (RedStar.tail ih2.2.2 hs))))

/-- Multi-step beta-reduction preserves the outer `tforall` constructor and binder kind. -/
theorem tyBetaStar_tforall_inv {S : TySig} {k : Kind} {b u : TyCon S}
    (h : TyBetaStar S (.tforall k b) u) :
    exists b', u = .tforall k b' /\ TyBetaStar S b b' := by
  induction h with
  | refl => exact Exists.intro b (And.intro rfl (RedStar.refl b))
  | tail _ hstep ih =>
      cases ih with
      | intro b1 ih1 =>
          cases ih1.1
          cases hstep with
          | tforall hs => exact Exists.intro _ (And.intro rfl (RedStar.tail ih1.2 hs))

/-- Multi-step beta-reduction preserves the outer `tlam` constructor and binder kind. -/
theorem tyBetaStar_tlam_inv {S : TySig} {k : Kind} {b u : TyCon S}
    (h : TyBetaStar S (.tlam k b) u) :
    exists b', u = .tlam k b' /\ TyBetaStar S b b' := by
  induction h with
  | refl => exact Exists.intro b (And.intro rfl (RedStar.refl b))
  | tail _ hstep ih =>
      cases ih with
      | intro b1 ih1 =>
          cases ih1.1
          cases hstep with
          | tlam hs => exact Exists.intro _ (And.intro rfl (RedStar.tail ih1.2 hs))

/-- Distinct type constants are never beta-convertible. -/
theorem tyConv_tconst_inj {S : TySig} {c1 c2 : S.Sym}
    (h : TyConv S (.tconst c1) (.tconst c2)) : c1 = c2 := by
  cases tyBeta_cr _ _ h with
  | intro w hw =>
      have e1 := tyBetaStar_tconst_inv hw.1
      have e2 := tyBetaStar_tconst_inv hw.2
      rw [e1] at e2
      cases e2
      rfl

/-- A type constant is never beta-convertible to an arrow type. -/
theorem tyConv_tconst_tarr_false {S : TySig} {c : S.Sym} {a b : TyCon S}
    (h : TyConv S (.tconst c) (.tarr a b)) : False := by
  cases tyBeta_cr _ _ h with
  | intro w hw =>
      have e1 := tyBetaStar_tconst_inv hw.1
      cases tyBetaStar_tarr_inv hw.2 with
      | intro a' ha' =>
          cases ha' with
          | intro b' hb' =>
              have e2 := hb'.1
              rw [e1] at e2
              cases e2

/-- A type constant is never beta-convertible to a universal type. -/
theorem tyConv_tconst_tforall_false {S : TySig} {c : S.Sym} {k : Kind} {b : TyCon S}
    (h : TyConv S (.tconst c) (.tforall k b)) : False := by
  cases tyBeta_cr _ _ h with
  | intro w hw =>
      have e1 := tyBetaStar_tconst_inv hw.1
      cases tyBetaStar_tforall_inv hw.2 with
      | intro b' hb' =>
          have e2 := hb'.1
          rw [e1] at e2
          cases e2

/-- An arrow type is never beta-convertible to a universal type. -/
theorem tyConv_tarr_tforall_false {S : TySig} {a b : TyCon S} {k : Kind} {c : TyCon S}
    (h : TyConv S (.tarr a b) (.tforall k c)) : False := by
  cases tyBeta_cr _ _ h with
  | intro w hw =>
      cases tyBetaStar_tarr_inv hw.1 with
      | intro a' ha' =>
          cases ha' with
          | intro b' hb' =>
              cases tyBetaStar_tforall_inv hw.2 with
              | intro c' hc' =>
                  have e1 := hb'.1
                  have e2 := hc'.1
                  rw [e1] at e2
                  cases e2

/-- Injectivity of `tarr` modulo beta-conversion. -/
theorem tyConv_tarr_inj {S : TySig} {a1 b1 a2 b2 : TyCon S}
    (h : TyConv S (.tarr a1 b1) (.tarr a2 b2)) : TyConv S a1 a2 /\ TyConv S b1 b2 := by
  cases tyBeta_cr _ _ h with
  | intro w hw =>
      cases tyBetaStar_tarr_inv hw.1 with
      | intro a1' ha1 =>
          cases ha1 with
          | intro b1' hb1 =>
              cases tyBetaStar_tarr_inv hw.2 with
              | intro a2' ha2 =>
                  cases ha2 with
                  | intro b2' hb2 =>
                      have e1 := hb1.1
                      have e2 := hb2.1
                      rw [e1] at e2
                      cases e2
                      exact And.intro
                        (Conv.trans (Conv.of_redStar hb1.2.1) (Conv.of_redStar_symm hb2.2.1))
                        (Conv.trans (Conv.of_redStar hb1.2.2) (Conv.of_redStar_symm hb2.2.2))

/-- Injectivity of `tforall` (both binder kind and body) modulo beta-conversion. -/
theorem tyConv_tforall_inj {S : TySig} {k1 k2 : Kind} {b1 b2 : TyCon S}
    (h : TyConv S (.tforall k1 b1) (.tforall k2 b2)) : k1 = k2 /\ TyConv S b1 b2 := by
  cases tyBeta_cr _ _ h with
  | intro w hw =>
      cases tyBetaStar_tforall_inv hw.1 with
      | intro b1' hb1 =>
          cases tyBetaStar_tforall_inv hw.2 with
          | intro b2' hb2 =>
              have e1 := hb1.1
              have e2 := hb2.1
              rw [e1] at e2
              cases e2
              exact And.intro rfl
                (Conv.trans (Conv.of_redStar hb1.2) (Conv.of_redStar_symm hb2.2))

/-- Congruence of `TyConv S` in `tarr`. -/
theorem tyConv_tarr {S : TySig} {a1 a2 b1 b2 : TyCon S}
    (ha : TyConv S a1 a2) (hb : TyConv S b1 b2) :
    TyConv S (.tarr a1 b1) (.tarr a2 b2) := by
  have h1 : TyConv S (.tarr a1 b1) (.tarr a2 b1) := by
    induction ha with
    | refl => exact Conv.refl _
    | tail _ hstep ih =>
        cases hstep with
        | inl hf => exact Conv.trans ih (Conv.of_red (TyBeta.tarrL hf))
        | inr hb' => exact Conv.trans ih (Conv.of_red_symm (TyBeta.tarrL hb'))
  have h2 : TyConv S (.tarr a2 b1) (.tarr a2 b2) := by
    induction hb with
    | refl => exact Conv.refl _
    | tail _ hstep ih =>
        cases hstep with
        | inl hf => exact Conv.trans ih (Conv.of_red (TyBeta.tarrR hf))
        | inr hb' => exact Conv.trans ih (Conv.of_red_symm (TyBeta.tarrR hb'))
  exact Conv.trans h1 h2

/-- Congruence of `TyConv S` under `tforall`. -/
theorem tyConv_tforall {S : TySig} {k : Kind} {b1 b2 : TyCon S}
    (hb : TyConv S b1 b2) : TyConv S (.tforall k b1) (.tforall k b2) := by
  induction hb with
  | refl => exact Conv.refl _
  | tail _ hstep ih =>
      cases hstep with
      | inl hf => exact Conv.trans ih (Conv.of_red (TyBeta.tforall hf))
      | inr hb' => exact Conv.trans ih (Conv.of_red_symm (TyBeta.tforall hb'))

/-- Congruence of `TyConv S` in `tapp`. -/
theorem tyConv_tapp {S : TySig} {f1 f2 a1 a2 : TyCon S}
    (hf : TyConv S f1 f2) (ha : TyConv S a1 a2) :
    TyConv S (.tapp f1 a1) (.tapp f2 a2) := by
  have h1 : TyConv S (.tapp f1 a1) (.tapp f2 a1) := by
    induction hf with
    | refl => exact Conv.refl _
    | tail _ hstep ih =>
        cases hstep with
        | inl hfwd => exact Conv.trans ih (Conv.of_red (TyBeta.tappL hfwd))
        | inr hbwd => exact Conv.trans ih (Conv.of_red_symm (TyBeta.tappL hbwd))
  have h2 : TyConv S (.tapp f2 a1) (.tapp f2 a2) := by
    induction ha with
    | refl => exact Conv.refl _
    | tail _ hstep ih =>
        cases hstep with
        | inl hfwd => exact Conv.trans ih (Conv.of_red (TyBeta.tappR hfwd))
        | inr hbwd => exact Conv.trans ih (Conv.of_red_symm (TyBeta.tappR hbwd))
  exact Conv.trans h1 h2

/-- Congruence of `TyConv S` under `tlam`. -/
theorem tyConv_tlam {S : TySig} {k : Kind} {b1 b2 : TyCon S}
    (hb : TyConv S b1 b2) : TyConv S (.tlam k b1) (.tlam k b2) := by
  induction hb with
  | refl => exact Conv.refl _
  | tail _ hstep ih =>
      cases hstep with
      | inl hf => exact Conv.trans ih (Conv.of_red (TyBeta.tlam hf))
      | inr hb' => exact Conv.trans ih (Conv.of_red_symm (TyBeta.tlam hb'))

/-- `TyConv S` is preserved under variable renaming. -/
theorem tyConv_tyRename {S : TySig} (rho : Nat -> Nat) {t1 t2 : TyCon S}
    (h : TyConv S t1 t2) : TyConv S (tyRename rho t1) (tyRename rho t2) := by
  induction h with
  | refl => exact Conv.refl _
  | tail _ hstep ih =>
      cases hstep with
      | inl hf => exact Conv.trans ih (Conv.of_red (tyBeta_tyRename rho hf))
      | inr hb => exact Conv.trans ih (Conv.of_red_symm (tyBeta_tyRename rho hb))

/-- `TyConv S` is preserved under parallel substitution on the target term. -/
theorem tyConv_tySubst {S : TySig} (sigma : Nat -> TyCon S) {t1 t2 : TyCon S}
    (h : TyConv S t1 t2) : TyConv S (tySubst sigma t1) (tySubst sigma t2) := by
  induction h with
  | refl => exact Conv.refl _
  | tail _ hstep ih =>
      cases hstep with
      | inl hf => exact Conv.trans ih (Conv.of_red (tyBeta_tySubst sigma hf))
      | inr hb => exact Conv.trans ih (Conv.of_red_symm (tyBeta_tySubst sigma hb))

/-- `TyConv S` is preserved under pointwise beta-conversion of the substitution map. -/
theorem tyConv_tySubst_map {S : TySig} :
    forall (t : TyCon S) (s1 s2 : Nat -> TyCon S),
      (forall i, TyConv S (s1 i) (s2 i)) ->
      TyConv S (tySubst s1 t) (tySubst s2 t)
  | .tvar i, _, _, h => h i
  | .tconst _, _, _, _ => Conv.refl _
  | .tarr a b, s1, s2, h =>
      tyConv_tarr (tyConv_tySubst_map a s1 s2 h) (tyConv_tySubst_map b s1 s2 h)
  | .tforall _ body, s1, s2, h => by
      apply tyConv_tforall
      apply tyConv_tySubst_map body (upTySubst s1) (upTySubst s2)
      intro i
      cases i with
      | zero => exact Conv.refl _
      | succ j => exact tyConv_tyRename (fun x => x + 1) (h j)
  | .tapp f a, s1, s2, h =>
      tyConv_tapp (tyConv_tySubst_map f s1 s2 h) (tyConv_tySubst_map a s1 s2 h)
  | .tlam _ body, s1, s2, h => by
      apply tyConv_tlam
      apply tyConv_tySubst_map body (upTySubst s1) (upTySubst s2)
      intro i
      cases i with
      | zero => exact Conv.refl _
      | succ j => exact tyConv_tyRename (fun x => x + 1) (h j)

/-- Simultaneous `TyConv S` congruence for single-variable substitution `tySubst1`. -/
theorem tyConv_tySubst1 {S : TySig} {b1 b2 a1 a2 : TyCon S}
    (hb : TyConv S b1 b2) (ha : TyConv S a1 a2) :
    TyConv S (tySubst1 b1 a1) (tySubst1 b2 a2) := by
  have h1 : TyConv S (tySubst1 b1 a1) (tySubst1 b2 a1) :=
    tyConv_tySubst (consTy a1 TyCon.tvar) hb
  have h2 : TyConv S (tySubst1 b2 a1) (tySubst1 b2 a2) := by
    apply tyConv_tySubst_map b2 (consTy a1 TyCon.tvar) (consTy a2 TyCon.tvar)
    intro i
    cases i with
    | zero => exact ha
    | succ j => exact Conv.refl _
  exact Conv.trans h1 h2

/-! ## Section 5: Inline STLC Strong Normalization of Type Constructors (`tyBeta_sn`) -/

/-- Strong normalization (`Acc`) of a type constructor with respect to `TyBeta S`. -/
abbrev TySN {S : TySig} (t : TyCon S) : Prop :=
  Acc (fun b a => TyBeta S a b) t

/-- Neutral type constructors: every constructor except top-level `tlam`. -/
def TyNeutral {S : TySig} : TyCon S -> Prop
  | .tlam _ _ => False
  | _ => True

/-- `TyNeutral` is preserved by any variable renaming. -/
theorem tyNeutral_tyRename {S : TySig} (rho : Nat -> Nat) {t : TyCon S}
    (hn : TyNeutral t) : TyNeutral (tyRename rho t) := by
  cases t with
  | tlam _ _ => exact hn
  | tvar _ => trivial
  | tconst _ => trivial
  | tarr _ _ => trivial
  | tforall _ _ => trivial
  | tapp _ _ => trivial

/-- `TySN` is closed under one-step reduction. -/
theorem tySN_step {S : TySig} {t t' : TyCon S} (hsn : TySN t) (hstep : TyBeta S t t') :
    TySN t' :=
  Acc.inv hsn hstep

/-- `TySN` is closed under arbitrary variable renaming (using reflection `tyBeta_of_tyRename`). -/
theorem tySN_tyRename {S : TySig} (rho : Nat -> Nat) {t : TyCon S} (hsn : TySN t) :
    TySN (tyRename rho t) := by
  induction hsn with
  | intro a _ ih =>
      apply Acc.intro
      intro v hv
      cases tyBeta_of_tyRename a rho v hv with
      | intro a' ha' =>
          rw [ha'.2]
          exact ih a' ha'.1

/-- If `tapp f a` is strongly normalizing, then `f` is strongly normalizing. -/
theorem tySN_of_tapp_left {S : TySig} {f a : TyCon S} (hsn : TySN (.tapp f a)) : TySN f := by
  have hgen : forall (t : TyCon S), TySN t ->
      forall (f0 a0 : TyCon S), t = .tapp f0 a0 -> TySN f0 := by
    intro t ht
    induction ht with
    | intro x _ ih =>
        intro f0 a0 heq
        subst heq
        apply Acc.intro
        intro f' hf'
        exact ih (.tapp f' a0) (TyBeta.tappL hf') f' a0 rfl
  exact hgen (.tapp f a) hsn f a rfl

/-- If `tySubst1 body u` is strongly normalizing, then `body` is strongly normalizing. -/
theorem tySN_of_tySubst1_left {S : TySig} {body u : TyCon S}
    (hsn : TySN (tySubst1 body u)) : TySN body := by
  have hgen : forall (t : TyCon S), TySN t ->
      forall (b0 u0 : TyCon S), t = tySubst1 b0 u0 -> TySN b0 := by
    intro t ht
    induction ht with
    | intro x _ ih =>
        intro b0 u0 heq
        subst heq
        apply Acc.intro
        intro b' hb'
        exact ih (tySubst1 b' u0) (tyBeta_tySubst (consTy u0 TyCon.tvar) hb') b' u0 rfl
  exact hgen (tySubst1 body u) hsn body u rfl

/-- `tarr a b` is strongly normalizing whenever both `a` and `b` are strongly normalizing. -/
theorem tySN_tarr {S : TySig} {a b : TyCon S} (ha : TySN a) (hb : TySN b) :
    TySN (.tarr a b) := by
  induction ha generalizing b with
  | intro x _ ihx =>
      induction hb with
      | intro y hacc ihy =>
          apply Acc.intro
          intro z hz
          cases hz with
          | tarrL hx' => exact ihx _ hx' (Acc.intro y hacc)
          | tarrR hy' => exact ihy _ hy'

/-- `tforall k body` is strongly normalizing whenever `body` is strongly normalizing. -/
theorem tySN_tforall {S : TySig} (k : Kind) {body : TyCon S} (hb : TySN body) :
    TySN (.tforall k body) := by
  induction hb with
  | intro x _ ih =>
      apply Acc.intro
      intro z hz
      cases hz with
      | tforall hx' => exact ih _ hx'

/-- Kripke-style Tait-Girard reducibility predicate for type constructors indexed by `Kind`. -/
def TyRed (S : TySig) : Kind -> TyCon S -> Prop
  | .star, t => TySN t
  | .arrow k1 k2, t =>
      forall (rho : Nat -> Nat) (u : TyCon S),
        TyRed S k1 u -> TyRed S k2 (.tapp (tyRename rho t) u)

/-- Kripke reducibility `TyRed S k` is closed under arbitrary variable renaming. -/
theorem tyRed_tyRename {S : TySig} :
    forall (k : Kind) (rho : Nat -> Nat) {t : TyCon S},
      TyRed S k t -> TyRed S k (tyRename rho t)
  | .star, rho, _, ht => tySN_tyRename rho ht
  | .arrow k1 k2, rho, t, ht => by
      intro rho' u hu
      rw [tyRename_comp]
      exact ht (fun i => rho' (rho i)) u hu

/-- Simultaneous Tait-Girard candidate properties CR1 (SN), CR2 (step closure), and CR3
(neutral expansion) for `TyRed S k`. -/
theorem tyRed_cr {S : TySig} :
    forall (k : Kind),
      (forall t, TyRed S k t -> TySN t) /\
      (forall t t', TyRed S k t -> TyBeta S t t' -> TyRed S k t') /\
      (forall t, TyNeutral t -> (forall t', TyBeta S t t' -> TyRed S k t') -> TyRed S k t)
  | .star =>
      And.intro (fun _ h => h) (And.intro (fun _ _ h hs => tySN_step h hs) (fun _ _ h => Acc.intro _ h))
  | .arrow k1 k2 => by
      have hcr1 := tyRed_cr (S := S) k1
      have hcr2 := tyRed_cr (S := S) k2
      have cr1_1 := hcr1.1
      have cr2_1 := hcr1.2.1
      have cr3_1 := hcr1.2.2
      have cr1_2 := hcr2.1
      have cr2_2 := hcr2.2.1
      have cr3_2 := hcr2.2.2
      refine And.intro ?_ (And.intro ?_ ?_)
      . intro t ht
        have hvar : TyRed S k1 (.tvar 0) :=
          cr3_1 (.tvar 0) trivial (fun _ hstep => by cases hstep)
        have happ : TyRed S k2 (.tapp (tyRename id t) (.tvar 0)) := ht id (.tvar 0) hvar
        rw [tyRename_id] at happ
        exact tySN_of_tapp_left (cr1_2 _ happ)
      . intro t t' ht hstep rho u hu
        exact cr2_2 _ _ (ht rho u hu) (TyBeta.tappL (tyBeta_tyRename rho hstep))
      . intro t hneut hstep rho u hu
        have hsnu : TySN u := cr1_1 u hu
        induction hsnu with
        | intro u0 _ ihu =>
            apply cr3_2 (.tapp (tyRename rho t) u0) trivial
            intro w hw
            have hnren : TyNeutral (tyRename rho t) := tyNeutral_tyRename rho hneut
            generalize hren : tyRename rho t = tr at hw hnren
            cases hw with
            | beta k0 b0 a0 =>
                exact False.elim hnren
            | tappL hf =>
                rw [<- hren] at hf
                cases tyBeta_of_tyRename t rho _ hf with
                | intro t' ht' =>
                    rw [ht'.2]
                    exact hstep t' ht'.1 rho u0 hu
            | tappR ha =>
                rw [<- hren]
                exact ihu _ ha (cr2_1 u0 _ hu ha)

/-- Reducibility CR1: every reducible type constructor is strongly normalizing. -/
theorem tyRed_sn {S : TySig} {k : Kind} {t : TyCon S} (h : TyRed S k t) : TySN t :=
  (tyRed_cr k).1 t h

/-- Reducibility CR2: reducibility is closed under one-step `TyBeta`. -/
theorem tyRed_step {S : TySig} {k : Kind} {t t' : TyCon S}
    (h : TyRed S k t) (hs : TyBeta S t t') : TyRed S k t' :=
  (tyRed_cr k).2.1 t t' h hs

/-- Reducibility CR3: neutral expansion into `TyRed S k`. -/
theorem tyRed_neutral {S : TySig} {k : Kind} {t : TyCon S}
    (hn : TyNeutral t) (h : forall t', TyBeta S t t' -> TyRed S k t') : TyRed S k t :=
  (tyRed_cr k).2.2 t hn h

/-- Every type variable is reducible at every kind. -/
theorem tyRed_tvar {S : TySig} (k : Kind) (i : Nat) : TyRed S k (.tvar i) :=
  tyRed_neutral trivial (fun _ hstep => by cases hstep)

/-- Every type constructor constant is reducible at every kind. -/
theorem tyRed_tconst {S : TySig} (k : Kind) (c : S.Sym) : TyRed S k (.tconst c) :=
  tyRed_neutral trivial (fun _ hstep => by cases hstep)

/-- Abstraction closure lemma for `TyRed S (.arrow k1 k2)`. -/
theorem tyRed_tlam {S : TySig} {k1 k2 : Kind} {body : TyCon S}
    (hbody : forall (rho : Nat -> Nat) (u : TyCon S),
      TyRed S k1 u -> TyRed S k2 (tySubst1 (tyRename (upRen rho) body) u)) :
    TyRed S (.arrow k1 k2) (.tlam k1 body) := by
  intro rho u hu
  have hsn_b0 : TySN (tyRename (upRen rho) body) := by
    have h0 := hbody rho (.tvar 0) (tyRed_tvar k1 0)
    exact tySN_of_tySubst1_left (tyRed_sn h0)
  have hsn_u : TySN u := tyRed_sn hu
  have hmain :
      forall (b : TyCon S), TySN b ->
      (forall v, TyRed S k1 v -> TyRed S k2 (tySubst1 b v)) ->
      forall (w : TyCon S), TySN w -> TyRed S k1 w ->
      TyRed S k2 (.tapp (.tlam k1 b) w) := by
    intro b hsnb
    induction hsnb with
    | intro b0 _ ihb =>
        intro hb_sub w hsnw
        induction hsnw with
        | intro w0 haccw ihw =>
            intro hw_red
            apply tyRed_neutral (t := .tapp (.tlam k1 b0) w0) trivial
            intro z hz
            cases hz with
            | beta _ _ _ =>
                exact hb_sub w0 hw_red
            | tappL hfl =>
                cases hfl with
                | tlam hb' =>
                    rename_i b1
                    refine ihb b1 hb' ?_ w0 (Acc.intro w0 haccw) hw_red
                    intro v hv
                    exact tyRed_step (hb_sub v hv) (tyBeta_tySubst (consTy v TyCon.tvar) hb')
            | tappR hw' =>
                exact ihw _ hw' (tyRed_step hw_red hw')
  exact hmain (tyRename (upRen rho) body) hsn_b0 (fun v hv => hbody rho v hv) u hsn_u hu

/-- Fundamental Lemma of Kripke Tait-Girard reducibility for type constructors. -/
theorem tyRed_fundamental {S : TySig} {Delta : List Kind} {t : TyCon S} {k : Kind}
    (hk : HasKind S Delta t k) :
    forall (sigma : Nat -> TyCon S),
      (forall i k', ctxGet Delta i = some k' -> TyRed S k' (sigma i)) ->
      TyRed S k (tySubst sigma t) := by
  induction hk with
  | tvar hg =>
      intro sigma hs
      exact hs _ _ hg
  | tconst c =>
      intro _ _
      exact tyRed_tconst (S.kindOf c) c
  | tarr _ _ iha ihb =>
      intro sigma hs
      exact tySN_tarr (iha sigma hs) (ihb sigma hs)
  | @tforall _ k1 _ _ ih =>
      intro sigma hs
      apply tySN_tforall k1
      apply ih (upTySubst sigma)
      intro i k' hg
      cases i with
      | zero =>
          cases Option.some.inj hg
          exact tyRed_tvar k1 0
      | succ j =>
          exact tyRed_tyRename k' (fun x => x + 1) (hs j k' hg)
  | tapp _ _ ihf iha =>
      intro sigma hs
      have hf := ihf sigma hs id (tySubst sigma _) (iha sigma hs)
      rw [tyRename_id] at hf
      exact hf
  | @tlam _ k1 k2 body _ ih =>
      intro sigma hs
      apply tyRed_tlam
      intro rho u hu
      have hsub_eq :
          tySubst1 (tyRename (upRen rho) (tySubst (upTySubst sigma) body)) u =
          tySubst (consTy u (fun i => tyRename rho (sigma i))) body := by
        unfold tySubst1
        rw [tyRename_tySubst, tySubst_comp]
        have hfun :
            (fun i => tySubst (consTy u TyCon.tvar) (tyRename (upRen rho) (upTySubst sigma i))) =
            consTy u (fun i => tyRename rho (sigma i)) := by
          funext i
          cases i with
          | zero => rfl
          | succ j =>
              simp only [upTySubst, tyShift, tyRename_comp, consTy]
              rw [tySubst_tyRename]
              have hvar :
                  (fun x => consTy u (TyCon.tvar (S := S)) (upRen rho (x + 1))) =
                  (fun x => TyCon.tvar (rho x)) := by
                funext x
                rfl
              rw [hvar, <- tyRename_eq_tySubst]
        rw [hfun]
      rw [hsub_eq]
      apply ih
      intro i k' hg
      cases i with
      | zero =>
          cases Option.some.inj hg
          exact hu
      | succ j =>
          exact tyRed_tyRename k' rho (hs j k' hg)

/-- **Strong Normalization of Type Constructors (STLC Beta-SN):** Every well-kinded System
F_omega type constructor is strongly normalizing under `TyBeta S`. -/
theorem tyBeta_sn {S : TySig} {Delta : List Kind} {t : TyCon S} {k : Kind}
    (hk : HasKind S Delta t k) : TySN t := by
  have hred : TyRed S k (tySubst TyCon.tvar t) :=
    tyRed_fundamental hk TyCon.tvar (fun i k' _ => tyRed_tvar k' i)
  rw [tySubst_var] at hred
  exact tyRed_sn hred

/-! ## Section 6: Unique Normal Forms (`nfBeta`), Type Atoms, and `chi_kappa` Properties -/

/-- Helper splitting `tapp` redex detection without unfolding recursive `tyBetaStep f`. -/
def tyBetaStepApp {S : TySig} (f a : TyCon S)
    (stepF stepA : Option (TyCon S)) : Option (TyCon S) :=
  match f with
  | .tlam _ body => some (tySubst1 body a)
  | _ =>
      match stepF with
      | some f' => some (.tapp f' a)
      | none =>
          match stepA with
          | some a' => some (.tapp f a')
          | none => none

/-- Computable leftmost-outermost one-step beta redex finder on type constructors. -/
def tyBetaStep {S : TySig} : TyCon S -> Option (TyCon S)
  | .tvar _ => none
  | .tconst _ => none
  | .tarr a b =>
      match tyBetaStep a with
      | some a' => some (.tarr a' b)
      | none =>
          match tyBetaStep b with
          | some b' => some (.tarr a b')
          | none => none
  | .tforall k body =>
      match tyBetaStep body with
      | some b' => some (.tforall k b')
      | none => none
  | .tapp f a => tyBetaStepApp f a (tyBetaStep f) (tyBetaStep a)
  | .tlam k body =>
      match tyBetaStep body with
      | some b' => some (.tlam k b')
      | none => none

/-- Soundness of `tyBetaStep`: every returned step is a valid `TyBeta S` reduction. -/
theorem tyBetaStep_sound {S : TySig} :
    forall (t u : TyCon S), tyBetaStep t = some u -> TyBeta S t u
  | .tvar _, _, h => by cases h
  | .tconst _, _, h => by cases h
  | .tarr a b, u, h => by
      simp only [tyBetaStep] at h
      cases ha : tyBetaStep a with
      | some a' =>
          rw [ha] at h
          cases Option.some.inj h
          exact TyBeta.tarrL (tyBetaStep_sound a a' ha)
      | none =>
          rw [ha] at h
          cases hb : tyBetaStep b with
          | some b' =>
              rw [hb] at h
              cases Option.some.inj h
              exact TyBeta.tarrR (tyBetaStep_sound b b' hb)
          | none => rw [hb] at h; cases h
  | .tforall k body, u, h => by
      simp only [tyBetaStep] at h
      cases hb : tyBetaStep body with
      | some b' =>
          rw [hb] at h
          cases Option.some.inj h
          exact TyBeta.tforall (tyBetaStep_sound body b' hb)
      | none => rw [hb] at h; cases h
  | .tapp f a, u, h => by
      simp only [tyBetaStep, tyBetaStepApp] at h
      cases f with
      | tlam k body =>
          cases Option.some.inj h
          exact TyBeta.beta k body a
      | tvar _ | tconst _ | tarr _ _ | tforall _ _ | tapp _ _ =>
          cases hf : tyBetaStep _ with
          | some f' =>
              rw [hf] at h
              cases Option.some.inj h
              exact TyBeta.tappL (tyBetaStep_sound _ f' hf)
          | none =>
              rw [hf] at h
              cases ha : tyBetaStep a with
              | some a' =>
                  rw [ha] at h
                  cases Option.some.inj h
                  exact TyBeta.tappR (tyBetaStep_sound a a' ha)
              | none => rw [ha] at h; cases h
  | .tlam k body, u, h => by
      simp only [tyBetaStep] at h
      cases hb : tyBetaStep body with
      | some b' =>
          rw [hb] at h
          cases Option.some.inj h
          exact TyBeta.tlam (tyBetaStep_sound body b' hb)
      | none => rw [hb] at h; cases h

/-- Completeness of `tyBetaStep`: returning `none` certifies a `TyBeta S` normal form. -/
theorem tyBetaStep_complete {S : TySig} :
    forall (t : TyCon S), tyBetaStep t = none -> IsNormalForm (TyBeta S) t
  | .tvar _, _, _, hstep => by cases hstep
  | .tconst _, _, _, hstep => by cases hstep
  | .tarr a b, h, _, hstep => by
      simp only [tyBetaStep] at h
      cases ha : tyBetaStep a with
      | some _ => rw [ha] at h; cases h
      | none =>
          rw [ha] at h
          cases hb : tyBetaStep b with
          | some _ => rw [hb] at h; cases h
          | none =>
              cases hstep with
              | tarrL hs => exact tyBetaStep_complete a ha _ hs
              | tarrR hs => exact tyBetaStep_complete b hb _ hs
  | .tforall _ body, h, _, hstep => by
      simp only [tyBetaStep] at h
      cases hb : tyBetaStep body with
      | some _ => rw [hb] at h; cases h
      | none =>
          cases hstep with
          | tforall hs => exact tyBetaStep_complete body hb _ hs
  | .tapp f a, h, _, hstep => by
      simp only [tyBetaStep, tyBetaStepApp] at h
      cases f with
      | tlam _ _ => cases h
      | tvar _ | tconst _ | tarr _ _ | tforall _ _ | tapp _ _ =>
          cases hf : tyBetaStep _ with
          | some _ => rw [hf] at h; cases h
          | none =>
              rw [hf] at h
              cases ha : tyBetaStep a with
              | some _ => rw [ha] at h; cases h
              | none =>
                  cases hstep with
                  | tappL hs => exact tyBetaStep_complete _ hf _ hs
                  | tappR hs => exact tyBetaStep_complete a ha _ hs
  | .tlam _ body, h, _, hstep => by
      simp only [tyBetaStep] at h
      cases hb : tyBetaStep body with
      | some _ => rw [hb] at h; cases h
      | none =>
          cases hstep with
          | tlam hs => exact tyBetaStep_complete body hb _ hs

/-- Computable `Huet80.StepFinder` instance for `TyBeta S`. -/
def tyStepFinder (S : TySig) : StepFinder (TyBeta S) where
  step := tyBetaStep
  step_sound := tyBetaStep_sound
  step_complete := tyBetaStep_complete

/-- Subtype of well-kinded type constructors over `S` (in some kind context `Delta` and kind `k`). -/
structure WellKindedTy (S : TySig) : Type where
  -- Underlying type constructor syntax.
  val : TyCon S
  -- Witness that `val` is well-kinded in some context and kind.
  wellKinded : exists Delta k, HasKind S Delta val k

/-- Restriction of `TyBeta S` to `WellKindedTy S`. -/
def WKTiBeta (S : TySig) : ARS (WellKindedTy S) :=
  fun x y => TyBeta S x.val y.val

/-- Multi-step `TyBetaStar S` lifts onto `WellKindedTy S`. -/
theorem wkTyBeta_redStar_of_val {S : TySig} {x : WellKindedTy S} {u : TyCon S}
    (h : TyBetaStar S x.val u) :
    exists y : WellKindedTy S, y.val = u /\ RedStar (WKTiBeta S) x y := by
  induction h with
  | refl => exact Exists.intro x (And.intro rfl (RedStar.refl x))
  | tail hprev hstep ih =>
      cases ih with
      | intro y hy =>
          cases y.wellKinded with
          | intro Delta hD =>
              cases hD with
              | intro k hk =>
                  rw [hy.1] at hk
                  let z : WellKindedTy S :=
                    WellKindedTy.mk _ (Exists.intro Delta (Exists.intro k
                      (tyBeta_subject_reduction hk hstep)))
                  have hstep' : WKTiBeta S y z := by
                    show TyBeta S y.val _
                    rw [hy.1]
                    exact hstep
                  exact Exists.intro z (And.intro rfl (RedStar.tail hy.2 hstep'))

/-- Multi-step `RedStar (WKTiBeta S)` projects down to `TyBetaStar S`. -/
theorem wkTyBeta_redStar_to_val {S : TySig} {x y : WellKindedTy S}
    (h : RedStar (WKTiBeta S) x y) : TyBetaStar S x.val y.val := by
  induction h with
  | refl => exact RedStar.refl _
  | tail _ hstep ih => exact RedStar.tail ih hstep

/-- `WKTiBeta S` is Noetherian (terminating) by inline STLC beta-SN (`tyBeta_sn`). -/
theorem wkTyBeta_noetherian (S : TySig) : Noetherian (WKTiBeta S) := by
  apply WellFounded.intro
  intro x
  cases x.wellKinded with
  | intro Delta hD =>
      cases hD with
      | intro k hk =>
          have hsn : TySN x.val := tyBeta_sn hk
          have hgen : forall (t : TyCon S), TySN t -> forall w : WellKindedTy S, w.val = t ->
              Acc (fun b a => WKTiBeta S a b) w := by
            intro t ht
            induction ht with
            | intro a _ ih =>
                intro w hw
                apply Acc.intro
                intro z hz
                have hstep : TyBeta S a z.val := by rw [<- hw]; exact hz
                exact ih z.val hstep z rfl
          exact hgen x.val hsn x rfl

/-- `WKTiBeta S` is confluent (projected from unconditional `tyBeta_confluent`). -/
theorem wkTyBeta_confluent (S : TySig) : Confluent (WKTiBeta S) := by
  intro x y z hxy hxz
  cases tyBeta_confluent x.val y.val z.val
    (wkTyBeta_redStar_to_val hxy) (wkTyBeta_redStar_to_val hxz) with
  | intro w hw =>
      cases wkTyBeta_redStar_of_val (x := y) hw.1 with
      | intro wy hwy =>
          cases wkTyBeta_redStar_of_val (x := z) hw.2 with
          | intro wz hwz =>
              have heq : wy = wz := by
                cases wy
                cases wz
                have h1 := hwy.1
                have h2 := hwz.1
                simp only at h1 h2
                subst h1
                subst h2
                rfl
              subst heq
              exact Exists.intro wy (And.intro hwy.2 hwz.2)

/-- **Convergence of Well-Kinded Type Beta-Reduction:** `WKTiBeta S` is `Huet80.Convergent`
(both Noetherian and confluent). -/
theorem wkTyBeta_convergent (S : TySig) : Convergent (WKTiBeta S) :=
  And.intro (wkTyBeta_noetherian S) (wkTyBeta_confluent S)

/-- Computable one-step beta reducer lifted to `WellKindedTy S`. -/
def wkTyStep (S : TySig) (x : WellKindedTy S) : Option (WellKindedTy S) :=
  match h : tyBetaStep x.val with
  | none => none
  | some u =>
      some (WellKindedTy.mk u (by
        cases x.wellKinded with
        | intro Delta hD =>
            cases hD with
            | intro k hk =>
                exact Exists.intro Delta (Exists.intro k
                  (tyBeta_subject_reduction hk (tyBetaStep_sound x.val u h)))))

/-- Computable `StepFinder` lifted to `WellKindedTy S`. -/
def wkTyStepFinder (S : TySig) : StepFinder (WKTiBeta S) where
  step := wkTyStep S
  step_sound x y h := by
    unfold wkTyStep at h
    split at h
    . cases h
    . rename_i u hs
      cases Option.some.inj h
      exact tyBetaStep_sound x.val u hs
  step_complete x h y hstep := by
    unfold wkTyStep at h
    split at h
    . rename_i hs
      exact tyBetaStep_complete x.val hs y.val hstep
    . cases h

/-- Unique computable beta-normal form `nf_beta(t)` of any well-kinded type constructor `t`
(Section 2, computed via `Huet80.normalize`). -/
def nfBeta {S : TySig} {Delta : List Kind} {k : Kind} (t : TyCon S)
    (hk : HasKind S Delta t k) : TyCon S :=
  (normalize (wkTyBeta_noetherian S) (wkTyStepFinder S)
    (WellKindedTy.mk t (Exists.intro Delta (Exists.intro k hk)))).val

/-- `t` beta-reduces in zero or more steps to `nfBeta t hk`. -/
theorem nfBeta_redStar {S : TySig} {Delta : List Kind} {k : Kind} (t : TyCon S)
    (hk : HasKind S Delta t k) : TyBetaStar S t (nfBeta t hk) :=
  wkTyBeta_redStar_to_val
    (normalize_hasNormalForm (wkTyBeta_noetherian S) (wkTyStepFinder S)
      (WellKindedTy.mk t (Exists.intro Delta (Exists.intro k hk)))).1

/-- `nfBeta t hk` is a `TyBeta S` normal form. -/
theorem nfBeta_isNormalForm {S : TySig} {Delta : List Kind} {k : Kind} (t : TyCon S)
    (hk : HasKind S Delta t k) : IsNormalForm (TyBeta S) (nfBeta t hk) := by
  intro u hu
  have hnf := (normalize_hasNormalForm (wkTyBeta_noetherian S) (wkTyStepFinder S)
    (WellKindedTy.mk t (Exists.intro Delta (Exists.intro k hk)))).2
  have hk_nf : HasKind S Delta (nfBeta t hk) k :=
    tyBetaStar_subject_reduction hk (nfBeta_redStar t hk)
  exact hnf (WellKindedTy.mk u (Exists.intro Delta (Exists.intro k
    (tyBeta_subject_reduction hk_nf hu)))) hu

/-- `nfBeta t hk` preserves the kind of `t`. -/
theorem nfBeta_hasKind {S : TySig} {Delta : List Kind} {k : Kind} (t : TyCon S)
    (hk : HasKind S Delta t k) : HasKind S Delta (nfBeta t hk) k :=
  tyBetaStar_subject_reduction hk (nfBeta_redStar t hk)

/-- `nfBeta t hk` is the unique beta-normal form of `t`. -/
theorem nfBeta_unique {S : TySig} {Delta : List Kind} {k : Kind} {t u : TyCon S}
    (hk : HasKind S Delta t k) (hu : HasNormalForm (TyBeta S) t u) :
    u = nfBeta t hk :=
  un_implies_unr (confluent_implies_un tyBeta_confluent) t u (nfBeta t hk) hu
    (And.intro (nfBeta_redStar t hk) (nfBeta_isNormalForm t hk))

/-- Beta-conversion on well-kinded type constructors coincides with equality of `nfBeta`. -/
theorem tyConv_iff_nfBeta_eq {S : TySig} {Delta1 Delta2 : List Kind} {k1 k2 : Kind}
    {t1 t2 : TyCon S} (h1 : HasKind S Delta1 t1 k1) (h2 : HasKind S Delta2 t2 k2) :
    TyConv S t1 t2 <-> nfBeta t1 h1 = nfBeta t2 h2 := by
  constructor
  . intro hconv
    have hnf1 : HasNormalForm (TyBeta S) t1 (nfBeta t1 h1) :=
      And.intro (nfBeta_redStar t1 h1) (nfBeta_isNormalForm t1 h1)
    have hnf2 : HasNormalForm (TyBeta S) t2 (nfBeta t2 h2) :=
      And.intro (nfBeta_redStar t2 h2) (nfBeta_isNormalForm t2 h2)
    have hconv_nf : TyConv S (nfBeta t1 h1) (nfBeta t2 h2) :=
      Conv.trans (Conv.of_redStar_symm hnf1.1) (Conv.trans hconv (Conv.of_redStar hnf2.1))
    exact confluent_implies_un tyBeta_confluent _ _ hnf1.2 hnf2.2 hconv_nf
  . intro heq
    have h1r : TyConv S t1 (nfBeta t1 h1) := Conv.of_redStar (nfBeta_redStar t1 h1)
    have h2r : TyConv S (nfBeta t2 h2) t2 := Conv.of_redStar_symm (nfBeta_redStar t2 h2)
    rw [heq] at h1r
    exact Conv.trans h1r h2r

/-- A type atom (Section 2) is a beta-normal type constructor that is neither an arrow type
nor a universal quantification. -/
def IsTypeAtom {S : TySig} (t : TyCon S) : Prop :=
  IsNormalForm (TyBeta S) t /\
  (forall a b, Ne t (.tarr a b)) /\
  (forall k b, Ne t (.tforall k b))

/-- Every canonical inhabitant `chi S k` is in beta-normal form. -/
theorem chi_isNormalForm {S : TySig} :
    forall (k : Kind), IsNormalForm (TyBeta S) (chi S k)
  | .star, _, hstep => by cases hstep
  | .arrow _ k2, _, hstep => by
      cases hstep with
      | tlam hs => exact chi_isNormalForm k2 _ hs

/-- Applying `chi S (.arrow k1 k2)` to any type constructor `u` beta-reduces in one step to
`chi S k2`. -/
theorem tyBeta_chi_app {S : TySig} (k1 k2 : Kind) (u : TyCon S) :
    TyBeta S (.tapp (chi S (.arrow k1 k2)) u) (chi S k2) := by
  have hsub : tySubst1 (chi S k2) u = chi S k2 :=
    tySubst_closed (isClosedTy_chi k2) (consTy u TyCon.tvar)
  rw [<- hsub]
  exact TyBeta.beta k1 (chi S k2) u

/-- A closed beta-normal type constructor of kind `k` cannot be an application rooted at a
variable or lambda; if all signature constants have kind `*`, then any closed beta-normal
constructor of kind `*` is a constant, an arrow, or a universal type (generalized Lemma 4.11). -/
theorem closed_nf_star_cases {S : TySig}
    (hflat : forall c : S.Sym, S.kindOf c = .star)
    {t : TyCon S} (hk : HasKind S [] t .star) (hnf : IsNormalForm (TyBeta S) t) :
    (exists c, t = .tconst c) \/
    (exists a b, t = .tarr a b) \/
    (exists k b, t = .tforall k b) := by
  cases t with
  | tvar i =>
      cases hk with
      | tvar hg => cases hg
  | tconst c => exact Or.inl (Exists.intro c rfl)
  | tarr a b => exact Or.inr (Or.inl (Exists.intro a (Exists.intro b rfl)))
  | tforall k b => exact Or.inr (Or.inr (Exists.intro k (Exists.intro b rfl)))
  | tlam _ _ => cases hk
  | tapp f a =>
      have hno_arrow : forall (u : TyCon S) (k1 k2 : Kind),
          HasKind S [] u (.arrow k1 k2) -> IsNormalForm (TyBeta S) u ->
          exists body, u = .tlam k1 body := by
        intro u
        induction u with
        | tvar i =>
            intro k1 k2 hku _
            cases hku with | tvar hg => cases hg
        | tconst c =>
            intro k1 k2 hku _
            have heq := hasKind_unique hku (HasKind.tconst c)
            rw [hflat c] at heq
            cases heq
        | tarr _ _ =>
            intro _ _ hku _
            cases hku
        | tforall _ _ =>
            intro _ _ hku _
            cases hku
        | tlam k0 body =>
            intro k1 k2 hku _
            cases hku
            exact Exists.intro body rfl
        | tapp f0 a0 ihf _ =>
            intro k1 k2 hku hnfu
            cases hku with
            | tapp hf0 ha0 =>
                rename_i k0
                have hnff : IsNormalForm (TyBeta S) f0 :=
                  fun w hw => hnfu (.tapp w a0) (TyBeta.tappL hw)
                cases ihf k0 (.arrow k1 k2) hf0 hnff with
                | intro b0 hb0 =>
                    subst hb0
                    exact False.elim (hnfu (tySubst1 b0 a0) (TyBeta.beta k0 b0 a0))
      cases hk with
      | tapp hf ha =>
          rename_i k1
          have hnff : IsNormalForm (TyBeta S) f :=
            fun w hw => hnf (.tapp w a) (TyBeta.tappL hw)
          cases hno_arrow f k1 .star hf hnff with
          | intro body hbody =>
              subst hbody
              exact False.elim (hnf (tySubst1 body a) (TyBeta.beta k1 body a))

/-! ## Section 7: General System F_omega Preterms, Substitutions, and Typing (Definition 2.3) -/

/-- A function symbol signature over type constructor signature `S`, where every function symbol
carries a closed type of kind `*` (Definition 2.3). -/
structure TermSig (S : TySig) : Type 1 where
  -- Carrier type of function symbols.
  Sym : Type
  -- Closed type of kind `*` assigned to each function symbol.
  typeOf : Sym -> TyCon S
  -- Proof that each symbol type is well-kinded in the empty kind context.
  typeOf_kind : forall f : Sym, HasKind S [] (typeOf f) .star

/-- De Bruijn System F_omega preterms over signatures `S` and `F` (Definition 2.3). -/
inductive Preterm (S : TySig) (F : TermSig S) : Type where
  -- Term variable referenced by de Bruijn index `i`.
  | var (i : Nat) : Preterm S F
  -- Function symbol constant from signature `F`.
  | const (f : F.Sym) : Preterm S F
  -- Term abstraction `lam (x : ty). body`, binding term index `0`.
  | lam (ty : TyCon S) (body : Preterm S F) : Preterm S F
  -- Type abstraction `Lambda (alpha : k). body`, binding type index `0`.
  | tlam (k : Kind) (body : Preterm S F) : Preterm S F
  -- Term application `t1 t2`.
  | app (t1 t2 : Preterm S F) : Preterm S F
  -- Type application `t * ty`.
  | tapp (t : Preterm S F) (ty : TyCon S) : Preterm S F

/-- Term-variable renaming on `Preterm S F`. -/
def tmRename {S : TySig} {F : TermSig S} (rho : Nat -> Nat) : Preterm S F -> Preterm S F
  | .var i => .var (rho i)
  | .const f => .const f
  | .lam ty body => .lam ty (tmRename (upRen rho) body)
  | .tlam k body => .tlam k (tmRename rho body)
  | .app t1 t2 => .app (tmRename rho t1) (tmRename rho t2)
  | .tapp t ty => .tapp (tmRename rho t) ty

/-- Shift all free term variables in a preterm upward by `1`. -/
def tmShift {S : TySig} {F : TermSig S} (t : Preterm S F) : Preterm S F :=
  tmRename (fun i => i + 1) t

/-- Type-variable renaming on `Preterm S F`. -/
def tmTyRename {S : TySig} {F : TermSig S} (rho : Nat -> Nat) : Preterm S F -> Preterm S F
  | .var i => .var i
  | .const f => .const f
  | .lam ty body => .lam (tyRename rho ty) (tmTyRename rho body)
  | .tlam k body => .tlam k (tmTyRename (upRen rho) body)
  | .app t1 t2 => .app (tmTyRename rho t1) (tmTyRename rho t2)
  | .tapp t ty => .tapp (tmTyRename rho t) (tyRename rho ty)

/-- Shift all free type variables in a preterm upward by `1`. -/
def tmTyShift {S : TySig} {F : TermSig S} (t : Preterm S F) : Preterm S F :=
  tmTyRename (fun i => i + 1) t

/-- Lift a parallel term substitution under one term binder. -/
def upTmSubst {S : TySig} {F : TermSig S} (gamma : Nat -> Preterm S F) : Nat -> Preterm S F
  | 0 => .var 0
  | i + 1 => tmShift (gamma i)

/-- Prepend a single preterm `u` at index `0` in front of term substitution `gamma`. -/
def consTm {S : TySig} {F : TermSig S} (u : Preterm S F) (gamma : Nat -> Preterm S F) :
    Nat -> Preterm S F
  | 0 => u
  | i + 1 => gamma i

/-- Parallel term substitution on `Preterm S F` (shifting free type variables under `tlam`). -/
def tmSubst {S : TySig} {F : TermSig S} (gamma : Nat -> Preterm S F) :
    Preterm S F -> Preterm S F
  | .var i => gamma i
  | .const f => .const f
  | .lam ty body => .lam ty (tmSubst (upTmSubst gamma) body)
  | .tlam k body => .tlam k (tmSubst (fun i => tmTyShift (gamma i)) body)
  | .app t1 t2 => .app (tmSubst gamma t1) (tmSubst gamma t2)
  | .tapp t ty => .tapp (tmSubst gamma t) ty

/-- Single-variable term substitution `body[0 := u]`. -/
def tmSubst1 {S : TySig} {F : TermSig S} (body u : Preterm S F) : Preterm S F :=
  tmSubst (consTm u Preterm.var) body

/-- Parallel type substitution on `Preterm S F`. -/
def tmTySubst {S : TySig} {F : TermSig S} (sigma : Nat -> TyCon S) :
    Preterm S F -> Preterm S F
  | .var i => .var i
  | .const f => .const f
  | .lam ty body => .lam (tySubst sigma ty) (tmTySubst sigma body)
  | .tlam k body => .tlam k (tmTySubst (upTySubst sigma) body)
  | .app t1 t2 => .app (tmTySubst sigma t1) (tmTySubst sigma t2)
  | .tapp t ty => .tapp (tmTySubst sigma t) (tySubst sigma ty)

/-- Single-variable type substitution `body[0 := u]` inside a preterm. -/
def tmTySubst1 {S : TySig} {F : TermSig S} (body : Preterm S F) (u : TyCon S) : Preterm S F :=
  tmTySubst (consTy u TyCon.tvar) body

/-- Term renaming by `id` leaves every preterm unchanged. -/
theorem tmRename_id {S : TySig} {F : TermSig S} :
    forall (t : Preterm S F), tmRename id t = t
  | .var _ => rfl
  | .const _ => rfl
  | .lam _ body => by simp only [tmRename, upRen_id, tmRename_id body]
  | .tlam _ body => by simp only [tmRename, tmRename_id body]
  | .app t1 t2 => by simp only [tmRename, tmRename_id t1, tmRename_id t2]
  | .tapp t _ => by simp only [tmRename, tmRename_id t]

/-- Composition of two term renamings. -/
theorem tmRename_comp {S : TySig} {F : TermSig S} (rho1 rho2 : Nat -> Nat) :
    forall (t : Preterm S F),
      tmRename rho1 (tmRename rho2 t) = tmRename (fun i => rho1 (rho2 i)) t
  | .var _ => rfl
  | .const _ => rfl
  | .lam _ body => by
      simp only [tmRename, tmRename_comp (upRen rho1) (upRen rho2) body, upRen_comp]
  | .tlam _ body => by simp only [tmRename, tmRename_comp rho1 rho2 body]
  | .app t1 t2 => by
      simp only [tmRename, tmRename_comp rho1 rho2 t1, tmRename_comp rho1 rho2 t2]
  | .tapp t _ => by simp only [tmRename, tmRename_comp rho1 rho2 t]

/-- Type renaming by `id` leaves every preterm unchanged. -/
theorem tmTyRename_id {S : TySig} {F : TermSig S} :
    forall (t : Preterm S F), tmTyRename id t = t
  | .var _ => rfl
  | .const _ => rfl
  | .lam _ body => by simp only [tmTyRename, tyRename_id, tmTyRename_id body]
  | .tlam _ body => by simp only [tmTyRename, upRen_id, tmTyRename_id body]
  | .app t1 t2 => by simp only [tmTyRename, tmTyRename_id t1, tmTyRename_id t2]
  | .tapp t _ => by simp only [tmTyRename, tmTyRename_id t, tyRename_id]

/-- Composition of two type renamings on preterms. -/
theorem tmTyRename_comp {S : TySig} {F : TermSig S} (rho1 rho2 : Nat -> Nat) :
    forall (t : Preterm S F),
      tmTyRename rho1 (tmTyRename rho2 t) = tmTyRename (fun i => rho1 (rho2 i)) t
  | .var _ => rfl
  | .const _ => rfl
  | .lam _ body => by
      simp only [tmTyRename, tyRename_comp, tmTyRename_comp rho1 rho2 body]
  | .tlam _ body => by
      simp only [tmTyRename, tmTyRename_comp (upRen rho1) (upRen rho2) body, upRen_comp]
  | .app t1 t2 => by
      simp only [tmTyRename, tmTyRename_comp rho1 rho2 t1, tmTyRename_comp rho1 rho2 t2]
  | .tapp t _ => by
      simp only [tmTyRename, tmTyRename_comp rho1 rho2 t, tyRename_comp]

/-- Term renaming and type renaming commute on every preterm. -/
theorem tmTyRename_tmRename {S : TySig} {F : TermSig S} (rhoTy rhoTm : Nat -> Nat) :
    forall (t : Preterm S F),
      tmTyRename rhoTy (tmRename rhoTm t) = tmRename rhoTm (tmTyRename rhoTy t)
  | .var _ => rfl
  | .const _ => rfl
  | .lam _ body => by
      simp only [tmRename, tmTyRename, tmTyRename_tmRename rhoTy (upRen rhoTm) body]
  | .tlam _ body => by
      simp only [tmRename, tmTyRename, tmTyRename_tmRename (upRen rhoTy) rhoTm body]
  | .app t1 t2 => by
      simp only [tmRename, tmTyRename,
        tmTyRename_tmRename rhoTy rhoTm t1, tmTyRename_tmRename rhoTy rhoTm t2]
  | .tapp t _ => by
      simp only [tmRename, tmTyRename, tmTyRename_tmRename rhoTy rhoTm t]

/-- Type substitution and term renaming commute on every preterm. -/
theorem tmTySubst_tmRename {S : TySig} {F : TermSig S} (sigma : Nat -> TyCon S)
    (rhoTm : Nat -> Nat) :
    forall (t : Preterm S F),
      tmTySubst sigma (tmRename rhoTm t) = tmRename rhoTm (tmTySubst sigma t)
  | .var _ => rfl
  | .const _ => rfl
  | .lam _ body => by
      simp only [tmRename, tmTySubst, tmTySubst_tmRename sigma (upRen rhoTm) body]
  | .tlam _ body => by
      simp only [tmRename, tmTySubst, tmTySubst_tmRename (upTySubst sigma) rhoTm body]
  | .app t1 t2 => by
      simp only [tmRename, tmTySubst,
        tmTySubst_tmRename sigma rhoTm t1, tmTySubst_tmRename sigma rhoTm t2]
  | .tapp t _ => by
      simp only [tmRename, tmTySubst, tmTySubst_tmRename sigma rhoTm t]

/-- Parallel type substitution by `TyCon.tvar` leaves every preterm unchanged. -/
theorem tmTySubst_var {S : TySig} {F : TermSig S} :
    forall (t : Preterm S F), tmTySubst TyCon.tvar t = t
  | .var _ => rfl
  | .const _ => rfl
  | .lam _ body => by simp only [tmTySubst, tySubst_var, tmTySubst_var body]
  | .tlam _ body => by simp only [tmTySubst, upTySubst_var, tmTySubst_var body]
  | .app t1 t2 => by simp only [tmTySubst, tmTySubst_var t1, tmTySubst_var t2]
  | .tapp t _ => by simp only [tmTySubst, tmTySubst_var t, tySubst_var]

/-- Type renaming on preterms coincides with parallel type substitution by renamed variables. -/
theorem tmTyRename_eq_tmTySubst {S : TySig} {F : TermSig S} (rho : Nat -> Nat) :
    forall (t : Preterm S F), tmTyRename rho t = tmTySubst (fun i => .tvar (rho i)) t
  | .var _ => rfl
  | .const _ => rfl
  | .lam _ body => by
      simp only [tmTyRename, tmTySubst, tyRename_eq_tySubst, tmTyRename_eq_tmTySubst rho body]
  | .tlam _ body => by
      have hup : upTySubst (S := S) (fun i => .tvar (rho i)) =
          fun i => .tvar (upRen rho i) := by
        funext i
        cases i with
        | zero => rfl
        | succ j => rfl
      simp only [tmTyRename, tmTySubst, hup, tmTyRename_eq_tmTySubst (upRen rho) body]
  | .app t1 t2 => by
      simp only [tmTyRename, tmTySubst,
        tmTyRename_eq_tmTySubst rho t1, tmTyRename_eq_tmTySubst rho t2]
  | .tapp t _ => by
      simp only [tmTyRename, tmTySubst, tmTyRename_eq_tmTySubst rho t, tyRename_eq_tySubst]

/-- Applying type substitution after type renaming on preterms fuses into one substitution. -/
theorem tmTySubst_tmTyRename {S : TySig} {F : TermSig S} (sigma : Nat -> TyCon S)
    (rho : Nat -> Nat) :
    forall (t : Preterm S F),
      tmTySubst sigma (tmTyRename rho t) = tmTySubst (fun i => sigma (rho i)) t
  | .var _ => rfl
  | .const _ => rfl
  | .lam _ body => by
      simp only [tmTyRename, tmTySubst, tySubst_tyRename, tmTySubst_tmTyRename sigma rho body]
  | .tlam _ body => by
      have hup : (fun i => upTySubst sigma (upRen rho i)) =
          upTySubst (fun i => sigma (rho i)) := by
        funext i
        cases i with
        | zero => rfl
        | succ j => rfl
      simp only [tmTyRename, tmTySubst,
        tmTySubst_tmTyRename (upTySubst sigma) (upRen rho) body, hup]
  | .app t1 t2 => by
      simp only [tmTyRename, tmTySubst,
        tmTySubst_tmTyRename sigma rho t1, tmTySubst_tmTyRename sigma rho t2]
  | .tapp t _ => by
      simp only [tmTyRename, tmTySubst, tmTySubst_tmTyRename sigma rho t, tySubst_tyRename]

/-- Applying type renaming after type substitution on preterms pushes renaming inside. -/
theorem tmTyRename_tmTySubst {S : TySig} {F : TermSig S} (rho : Nat -> Nat)
    (sigma : Nat -> TyCon S) :
    forall (t : Preterm S F),
      tmTyRename rho (tmTySubst sigma t) = tmTySubst (fun i => tyRename rho (sigma i)) t
  | .var _ => rfl
  | .const _ => rfl
  | .lam _ body => by
      simp only [tmTyRename, tmTySubst, tyRename_tySubst, tmTyRename_tmTySubst rho sigma body]
  | .tlam _ body => by
      have hup : (fun i => tyRename (upRen rho) (upTySubst sigma i)) =
          upTySubst (fun i => tyRename rho (sigma i)) := by
        funext i
        cases i with
        | zero => rfl
        | succ j =>
            simp only [upTySubst, tyShift, tyRename_comp]
            rfl
      simp only [tmTyRename, tmTySubst,
        tmTyRename_tmTySubst (upRen rho) (upTySubst sigma) body, hup]
  | .app t1 t2 => by
      simp only [tmTyRename, tmTySubst,
        tmTyRename_tmTySubst rho sigma t1, tmTyRename_tmTySubst rho sigma t2]
  | .tapp t _ => by
      simp only [tmTyRename, tmTySubst, tmTyRename_tmTySubst rho sigma t, tyRename_tySubst]

/-- Composition of two parallel type substitutions on preterms. -/
theorem tmTySubst_comp {S : TySig} {F : TermSig S} (sigma1 sigma2 : Nat -> TyCon S) :
    forall (t : Preterm S F),
      tmTySubst sigma1 (tmTySubst sigma2 t) =
      tmTySubst (fun i => tySubst sigma1 (sigma2 i)) t
  | .var _ => rfl
  | .const _ => rfl
  | .lam _ body => by
      simp only [tmTySubst, tySubst_comp, tmTySubst_comp sigma1 sigma2 body]
  | .tlam _ body => by
      have hup : (fun i => tySubst (upTySubst sigma1) (upTySubst sigma2 i)) =
          upTySubst (fun i => tySubst sigma1 (sigma2 i)) := by
        funext i
        cases i with
        | zero => rfl
        | succ j =>
            simp only [upTySubst, tyShift, tySubst_tyRename, tyRename_tySubst]
      simp only [tmTySubst, tmTySubst_comp (upTySubst sigma1) (upTySubst sigma2) body, hup]
  | .app t1 t2 => by
      simp only [tmTySubst, tmTySubst_comp sigma1 sigma2 t1, tmTySubst_comp sigma1 sigma2 t2]
  | .tapp t _ => by
      simp only [tmTySubst, tmTySubst_comp sigma1 sigma2 t, tySubst_comp]

/-- Substituting a type at index `0` into a type-shifted preterm cancels the shift. -/
theorem tmTySubst1_tmTyShift {S : TySig} {F : TermSig S} (t : Preterm S F) (u : TyCon S) :
    tmTySubst1 (tmTyShift t) u = t := by
  unfold tmTySubst1 tmTyShift
  rw [tmTySubst_tmTyRename]
  exact tmTySubst_var t

/-- Commutation of parallel type substitution with single type substitution on preterms. -/
theorem tmTySubst_tmTySubst1 {S : TySig} {F : TermSig S} (sigma : Nat -> TyCon S)
    (body : Preterm S F) (u : TyCon S) :
    tmTySubst sigma (tmTySubst1 body u) =
    tmTySubst1 (tmTySubst (upTySubst sigma) body) (tySubst sigma u) := by
  unfold tmTySubst1
  rw [tmTySubst_comp, tmTySubst_comp]
  have hfun : (fun i => tySubst sigma (consTy u TyCon.tvar i)) =
      (fun i => tySubst (consTy (tySubst sigma u) TyCon.tvar) (upTySubst sigma i)) := by
    funext i
    cases i with
    | zero => rfl
    | succ j =>
        simp only [consTy, upTySubst, tySubst]
        exact (tySubst1_tyShift (sigma j) (tySubst sigma u)).symm
  rw [hfun]

/-- Lifting the identity term substitution `Preterm.var` yields `Preterm.var`. -/
theorem upTmSubst_var {S : TySig} {F : TermSig S} :
    upTmSubst (S := S) (F := F) Preterm.var = Preterm.var := by
  funext i
  cases i with
  | zero => rfl
  | succ j => rfl

/-- Parallel term substitution by `Preterm.var` leaves every preterm unchanged. -/
theorem tmSubst_var {S : TySig} {F : TermSig S} :
    forall (t : Preterm S F), tmSubst Preterm.var t = t
  | .var _ => rfl
  | .const _ => rfl
  | .lam _ body => by simp only [tmSubst, upTmSubst_var, tmSubst_var body]
  | .tlam _ body => by
      have hty : (fun i => tmTyShift (Preterm.var (S := S) (F := F) i)) = Preterm.var := by
        funext i; rfl
      simp only [tmSubst, hty, tmSubst_var body]
  | .app t1 t2 => by simp only [tmSubst, tmSubst_var t1, tmSubst_var t2]
  | .tapp t _ => by simp only [tmSubst, tmSubst_var t]

/-- Applying term substitution after term renaming fuses into one term substitution. -/
theorem tmSubst_tmRename {S : TySig} {F : TermSig S} (gamma : Nat -> Preterm S F)
    (rho : Nat -> Nat) :
    forall (t : Preterm S F),
      tmSubst gamma (tmRename rho t) = tmSubst (fun i => gamma (rho i)) t
  | .var _ => rfl
  | .const _ => rfl
  | .lam _ body => by
      have hup : (fun i => upTmSubst gamma (upRen rho i)) =
          upTmSubst (fun i => gamma (rho i)) := by
        funext i
        cases i with
        | zero => rfl
        | succ j => rfl
      simp only [tmRename, tmSubst, tmSubst_tmRename (upTmSubst gamma) (upRen rho) body, hup]
  | .tlam _ body => by
      simp only [tmRename, tmSubst,
        tmSubst_tmRename (fun i => tmTyShift (gamma i)) rho body]
  | .app t1 t2 => by
      simp only [tmRename, tmSubst,
        tmSubst_tmRename gamma rho t1, tmSubst_tmRename gamma rho t2]
  | .tapp t _ => by
      simp only [tmRename, tmSubst, tmSubst_tmRename gamma rho t]

/-- Applying term renaming after term substitution pushes renaming into the substitution map. -/
theorem tmRename_tmSubst {S : TySig} {F : TermSig S} (rho : Nat -> Nat)
    (gamma : Nat -> Preterm S F) :
    forall (t : Preterm S F),
      tmRename rho (tmSubst gamma t) = tmSubst (fun i => tmRename rho (gamma i)) t
  | .var _ => rfl
  | .const _ => rfl
  | .lam _ body => by
      have hup : (fun i => tmRename (upRen rho) (upTmSubst gamma i)) =
          upTmSubst (fun i => tmRename rho (gamma i)) := by
        funext i
        cases i with
        | zero => rfl
        | succ j =>
            simp only [upTmSubst, tmShift, tmRename_comp]
            rfl
      simp only [tmRename, tmSubst, tmRename_tmSubst (upRen rho) (upTmSubst gamma) body, hup]
  | .tlam _ body => by
      have hty : (fun i => tmRename rho (tmTyShift (gamma i))) =
          (fun i => tmTyShift (tmRename rho (gamma i))) := by
        funext i
        exact (tmTyRename_tmRename (fun x => x + 1) rho (gamma i)).symm
      simp only [tmRename, tmSubst,
        tmRename_tmSubst rho (fun i => tmTyShift (gamma i)) body, hty]
  | .app t1 t2 => by
      simp only [tmRename, tmSubst,
        tmRename_tmSubst rho gamma t1, tmRename_tmSubst rho gamma t2]
  | .tapp t _ => by
      simp only [tmRename, tmSubst, tmRename_tmSubst rho gamma t]

/-- Applying type renaming after term substitution pushes type renaming into both parts. -/
theorem tmTyRename_tmSubst {S : TySig} {F : TermSig S} (rho : Nat -> Nat)
    (gamma : Nat -> Preterm S F) :
    forall (t : Preterm S F),
      tmTyRename rho (tmSubst gamma t) =
      tmSubst (fun i => tmTyRename rho (gamma i)) (tmTyRename rho t)
  | .var _ => rfl
  | .const _ => rfl
  | .lam _ body => by
      have hup : (fun i => tmTyRename rho (upTmSubst gamma i)) =
          upTmSubst (fun i => tmTyRename rho (gamma i)) := by
        funext i
        cases i with
        | zero => rfl
        | succ j =>
            simp only [upTmSubst, tmShift, tmTyRename_tmRename]
      simp only [tmTyRename, tmSubst, tmTyRename_tmSubst rho (upTmSubst gamma) body, hup]
  | .tlam _ body => by
      have hty : (fun i => tmTyRename (upRen rho) (tmTyShift (gamma i))) =
          (fun i => tmTyShift (tmTyRename rho (gamma i))) := by
        funext i
        simp only [tmTyShift, tmTyRename_comp]
        rfl
      simp only [tmTyRename, tmSubst,
        tmTyRename_tmSubst (upRen rho) (fun i => tmTyShift (gamma i)) body, hty]
  | .app t1 t2 => by
      simp only [tmTyRename, tmSubst,
        tmTyRename_tmSubst rho gamma t1, tmTyRename_tmSubst rho gamma t2]
  | .tapp t _ => by
      simp only [tmTyRename, tmSubst, tmTyRename_tmSubst rho gamma t]

/-- Applying type substitution after term substitution commutes across both parts. -/
theorem tmTySubst_tmSubst {S : TySig} {F : TermSig S} (sigma : Nat -> TyCon S)
    (gamma : Nat -> Preterm S F) :
    forall (t : Preterm S F),
      tmTySubst sigma (tmSubst gamma t) =
      tmSubst (fun i => tmTySubst sigma (gamma i)) (tmTySubst sigma t)
  | .var _ => rfl
  | .const _ => rfl
  | .lam _ body => by
      have hup : (fun i => tmTySubst sigma (upTmSubst gamma i)) =
          upTmSubst (fun i => tmTySubst sigma (gamma i)) := by
        funext i
        cases i with
        | zero => rfl
        | succ j =>
            simp only [upTmSubst, tmShift, tmTySubst_tmRename]
      simp only [tmTySubst, tmSubst, tmTySubst_tmSubst sigma (upTmSubst gamma) body, hup]
  | .tlam _ body => by
      have hty : (fun i => tmTySubst (upTySubst sigma) (tmTyShift (gamma i))) =
          (fun i => tmTyShift (tmTySubst sigma (gamma i))) := by
        funext i
        simp only [tmTyShift, tmTySubst_tmTyRename, tmTyRename_tmTySubst]
        rfl
      simp only [tmTySubst, tmSubst,
        tmTySubst_tmSubst (upTySubst sigma) (fun i => tmTyShift (gamma i)) body, hty]
  | .app t1 t2 => by
      simp only [tmTySubst, tmSubst,
        tmTySubst_tmSubst sigma gamma t1, tmTySubst_tmSubst sigma gamma t2]
  | .tapp t _ => by
      simp only [tmTySubst, tmSubst, tmTySubst_tmSubst sigma gamma t]

/-- Composition of two parallel term substitutions on preterms. -/
theorem tmSubst_comp {S : TySig} {F : TermSig S} (gamma1 gamma2 : Nat -> Preterm S F) :
    forall (t : Preterm S F),
      tmSubst gamma1 (tmSubst gamma2 t) =
      tmSubst (fun i => tmSubst gamma1 (gamma2 i)) t
  | .var _ => rfl
  | .const _ => rfl
  | .lam _ body => by
      have hup : (fun i => tmSubst (upTmSubst gamma1) (upTmSubst gamma2 i)) =
          upTmSubst (fun i => tmSubst gamma1 (gamma2 i)) := by
        funext i
        cases i with
        | zero => rfl
        | succ j =>
            simp only [upTmSubst, tmShift, tmSubst_tmRename, tmRename_tmSubst]
      simp only [tmSubst, tmSubst_comp (upTmSubst gamma1) (upTmSubst gamma2) body, hup]
  | .tlam _ body => by
      have hty : (fun i => tmSubst (fun x => tmTyShift (gamma1 x)) (tmTyShift (gamma2 i))) =
          (fun i => tmTyShift (tmSubst gamma1 (gamma2 i))) := by
        funext i
        exact (tmTyRename_tmSubst (fun x => x + 1) gamma1 (gamma2 i)).symm
      simp only [tmSubst,
        tmSubst_comp (fun x => tmTyShift (gamma1 x)) (fun x => tmTyShift (gamma2 x)) body, hty]
  | .app t1 t2 => by
      simp only [tmSubst, tmSubst_comp gamma1 gamma2 t1, tmSubst_comp gamma1 gamma2 t2]
  | .tapp t _ => by
      simp only [tmSubst, tmSubst_comp gamma1 gamma2 t]

/-- Substituting a term at index `0` into a term-shifted preterm cancels the shift. -/
theorem tmSubst1_tmShift {S : TySig} {F : TermSig S} (t u : Preterm S F) :
    tmSubst1 (tmShift t) u = t := by
  unfold tmSubst1 tmShift
  rw [tmSubst_tmRename]
  exact tmSubst_var t

/-- Commutation of parallel term substitution with single-variable term beta substitution. -/
theorem tmSubst_tmSubst1 {S : TySig} {F : TermSig S} (gamma : Nat -> Preterm S F)
    (body u : Preterm S F) :
    tmSubst gamma (tmSubst1 body u) =
    tmSubst1 (tmSubst (upTmSubst gamma) body) (tmSubst gamma u) := by
  unfold tmSubst1
  rw [tmSubst_comp, tmSubst_comp]
  have hfun : (fun i => tmSubst gamma (consTm u Preterm.var i)) =
      (fun i => tmSubst (consTm (tmSubst gamma u) Preterm.var) (upTmSubst gamma i)) := by
    funext i
    cases i with
    | zero => rfl
    | succ j =>
        simp only [consTm, upTmSubst, tmSubst]
        exact (tmSubst1_tmShift (gamma j) (tmSubst gamma u)).symm
  rw [hfun]

/-- Commutation of parallel term substitution with single-variable type beta substitution. -/
theorem tmSubst_tmTySubst1 {S : TySig} {F : TermSig S} (gamma : Nat -> Preterm S F)
    (body : Preterm S F) (u : TyCon S) :
    tmSubst gamma (tmTySubst1 body u) =
    tmTySubst1 (tmSubst (fun i => tmTyShift (gamma i)) body) u := by
  unfold tmTySubst1
  rw [tmTySubst_tmSubst]
  have hfun : (fun i => tmTySubst (consTy u TyCon.tvar) (tmTyShift (gamma i))) = gamma := by
    funext i
    exact tmTySubst1_tmTyShift (gamma i) u
  rw [hfun]

/-- Commutation of parallel type substitution with single-variable term beta substitution. -/
theorem tmTySubst_tmSubst1 {S : TySig} {F : TermSig S} (sigma : Nat -> TyCon S)
    (body u : Preterm S F) :
    tmTySubst sigma (tmSubst1 body u) =
    tmSubst1 (tmTySubst sigma body) (tmTySubst sigma u) := by
  unfold tmSubst1
  rw [tmTySubst_tmSubst]
  have hfun : (fun i => tmTySubst sigma (consTm u Preterm.var i)) =
      consTm (tmTySubst sigma u) Preterm.var := by
    funext i
    cases i with
    | zero => rfl
    | succ j => rfl
  rw [hfun]

/-- Well-formedness of a term variable context `Gamma` under kind context `Delta`: every type
in `Gamma` has base kind `*`. -/
def CtxWF (S : TySig) (Delta : List Kind) (Gamma : List (TyCon S)) : Prop :=
  forall i ty, ctxGet Gamma i = some ty -> HasKind S Delta ty .star

/-- The empty term context is well-formed in any kind context `Delta`. -/
theorem ctxWF_nil {S : TySig} (Delta : List Kind) : CtxWF S Delta [] :=
  fun _ _ h => by cases h

/-- Extending a well-formed term context with a proper type preserves well-formedness. -/
theorem ctxWF_cons {S : TySig} {Delta : List Kind} {Gamma : List (TyCon S)} {ty : TyCon S}
    (hGamma : CtxWF S Delta Gamma) (hty : HasKind S Delta ty .star) :
    CtxWF S Delta (ty :: Gamma) := by
  intro i t hg
  cases i with
  | zero =>
      cases Option.some.inj hg
      exact hty
  | succ j => exact hGamma j t hg

/-- Shifting all types in a well-formed term context preserves well-formedness under one new
kind binder. -/
theorem ctxWF_tyShift {S : TySig} {Delta : List Kind} {Gamma : List (TyCon S)} {k : Kind}
    (hGamma : CtxWF S Delta Gamma) :
    CtxWF S (k :: Delta) (Gamma.map tyShift) := by
  intro i t hg
  rw [ctxGet_map] at hg
  cases h0 : ctxGet Gamma i with
  | none => rw [h0] at hg; cases hg
  | some ty0 =>
      rw [h0] at hg
      cases Option.some.inj hg
      exact hasKind_tyShift (hGamma i ty0 h0)

/-- Typing judgment `Delta; Gamma |- t : tau` for System F_omega preterms (Definition 2.3). -/
inductive HasType (S : TySig) (F : TermSig S) :
    List Kind -> List (TyCon S) -> Preterm S F -> TyCon S -> Prop where
  -- Term variable lookup in `Gamma` with well-kinded type.
  | var {Delta : List Kind} {Gamma : List (TyCon S)} {i : Nat} {tau : TyCon S} :
      ctxGet Gamma i = some tau -> HasKind S Delta tau .star ->
      HasType S F Delta Gamma (.var i) tau
  -- Function symbol constant with closed signature type.
  | const {Delta : List Kind} {Gamma : List (TyCon S)} (f : F.Sym) :
      HasType S F Delta Gamma (.const f) (F.typeOf f)
  -- Term abstraction `lam (x : ty). body : ty -> ret`.
  | lam {Delta : List Kind} {Gamma : List (TyCon S)} {ty ret : TyCon S} {body : Preterm S F} :
      HasKind S Delta ty .star ->
      HasType S F Delta (ty :: Gamma) body ret ->
      HasType S F Delta Gamma (.lam ty body) (.tarr ty ret)
  -- Type abstraction `Lambda (alpha : k). body : forall (alpha : k). ret`.
  | tlam {Delta : List Kind} {Gamma : List (TyCon S)} {k : Kind} {ret : TyCon S}
      {body : Preterm S F} :
      HasType S F (k :: Delta) (Gamma.map tyShift) body ret ->
      HasType S F Delta Gamma (.tlam k body) (.tforall k ret)
  -- Term application `t1 t2 : sigma`.
  | app {Delta : List Kind} {Gamma : List (TyCon S)} {t1 t2 : Preterm S F}
      {tau sigma : TyCon S} :
      HasType S F Delta Gamma t1 (.tarr tau sigma) ->
      HasType S F Delta Gamma t2 tau ->
      HasType S F Delta Gamma (.app t1 t2) sigma
  -- Type application `t * ty : body[0 := ty]`.
  | tapp {Delta : List Kind} {Gamma : List (TyCon S)} {t : Preterm S F}
      {k : Kind} {body ty : TyCon S} :
      HasType S F Delta Gamma t (.tforall k body) ->
      HasKind S Delta ty k ->
      HasType S F Delta Gamma (.tapp t ty) (tySubst1 body ty)
  -- Type conversion along beta-convertible well-kinded types.
  | conv {Delta : List Kind} {Gamma : List (TyCon S)} {t : Preterm S F} {tau tau' : TyCon S} :
      HasType S F Delta Gamma t tau' ->
      TyConv S tau' tau ->
      HasKind S Delta tau .star ->
      HasType S F Delta Gamma t tau

/-- Every type derived by `HasType` has base kind `*` in `Delta`. -/
theorem hasType_type_kind {S : TySig} {F : TermSig S} {Delta : List Kind}
    {Gamma : List (TyCon S)} {t : Preterm S F} {tau : TyCon S}
    (ht : HasType S F Delta Gamma t tau) : HasKind S Delta tau .star := by
  induction ht with
  | var _ hk => exact hk
  | const f => exact hasKind_of_nil (F.typeOf_kind f)
  | lam hty _ ih => exact HasKind.tarr hty ih
  | tlam _ ih => exact HasKind.tforall ih
  | app _ _ ih1 _ =>
      cases ih1 with
      | tarr _ hsig => exact hsig
  | tapp _ hty ih =>
      cases ih with
      | tforall hbody => exact hasKind_tySubst1 hbody hty
  | conv _ _ hk => exact hk

end PNP.Czajka19SystemFomegaBetaSNCore
