/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Huet80AbstractRewritingCore
import PNP.Czajka19SystemFomegaBetaSNCore
import PNP.Czajka19ExtendedIRewritingCore
import PNP.Czajka19GirardCandidatesSNTheorem
import PNP.PolymorphicHOTermSNCzajka19Atlas
import PNP.Czajka19ComparisonCandidatesCore
import PNP.Czajka19PolymorphicFunctionSymbolsTheorem

/-!
# Polymorphic Higher-Order Termination - IPC2 Termination and Refutations (Czajka & Kop 2019)

Zero-Mathlib formalization of Section 7 and Appendix B of Lukasz Czajka and Cynthia Kop,
*"Polymorphic Higher-Order Termination"* (*FSCD 2019*, LIPIcs Vol. 131, Art. 12, pp. 12:1-12:18,
`doi:10.4230/LIPIcs.FSCD.2019.12`; extended version `arXiv:1904.09859`):

1. **Section 1 (`IPC2` Signature and Rules):** Type constructors `bot, or, and, ex`, all 11 function
   symbols, `IPC2CoreMem` / `ipc2CoreRules` (21 non-`let`-permutation rules), and `IPC2LetPermMem`
   (7 `let`-permutation rules including `let(let)`).
2. **Section 2 (Church Encodings, Repaired Safe `ipc2J`, Lemma B.1):** Church product/existential
   encodings, `ipc2TM`, Lemma B.1, `binOp`/`lift` distribution, repaired safe `ipc2J`
   (`flatten_a(y)` in `J(@)` and `lift_{Sigma a}(flatten_{a b}(x))` in `J(ext)`), and `IStepStar`
   beta-unfoldings.
3. **Section 3 (Strict Orientation and Termination):** Ground-observation spine evaluators proving
   `ipc2_21_rules_strict` and flagship `ipc2_21_rules_noetherian` via Theorem 6.1.
4. **Section 4 (Refutations of All 7 `let`-Permutation Rules):** Concrete witness `pack0 = [nat, 0]`
   refuting `PFSGe` (hence `PFSGt`) for all 7 `IPC2LetPermMem` rules (`3 < 4`; `case(let)`: `5 < 7`).
-/

set_option autoImplicit false

namespace PNP.Czajka19IPC2TerminationAndRefutations

open PNP.Huet80AbstractRewritingCore
open PNP.Czajka19SystemFomegaBetaSNCore
open PNP.Czajka19ExtendedIRewritingCore
open PNP.Czajka19GirardCandidatesSNTheorem
open PNP.PolymorphicHOTermSNCzajka19Atlas
open PNP.Czajka19ComparisonCandidatesCore
open PNP.Czajka19PolymorphicFunctionSymbolsTheorem

/-! ## Section 1: IPC2 Signature, Typing Helpers, and Rewrite Systems (Section 7 / Appendix B) -/

/-- Type constructor symbols of `IPC2`: falsity `bot`, disjunction `or`, conjunction `and`, and
second-order existential quantification `ex`. -/
inductive IPC2TySym : Type where
  -- Falsity type constant `bot : *`.
  | bot : IPC2TySym
  -- Disjunction type constructor `or : * => * => *`.
  | or : IPC2TySym
  -- Conjunction type constructor `and : * => * => *`.
  | and : IPC2TySym
  -- Second-order existential type constructor `ex : (* => *) => *`.
  | ex : IPC2TySym

/-- Type constructor signature of `IPC2` (Section 7 / Appendix B). -/
def ipc2TySig : TySig where
  Sym := IPC2TySym
  kindOf
    | .bot => .star
    | .or => .arrow .star (.arrow .star .star)
    | .and => .arrow .star (.arrow .star .star)
    | .ex => .arrow (.arrow .star .star) .star
  baseSym := .bot
  baseSym_kind := rfl

/-- Shorthand for the falsity type `bot` in `ipc2TySig`. -/
def ipc2Bot : TyCon ipc2TySig := .tconst .bot

/-- Shorthand for the disjunction type `or a b` in `ipc2TySig`. -/
def ipc2Or (a b : TyCon ipc2TySig) : TyCon ipc2TySig := .tapp (.tapp (.tconst .or) a) b

/-- Shorthand for the conjunction type `and a b` in `ipc2TySig`. -/
def ipc2And (a b : TyCon ipc2TySig) : TyCon ipc2TySig := .tapp (.tapp (.tconst .and) a) b

/-- Shorthand for the existential type `ex phi` in `ipc2TySig`. -/
def ipc2Ex (phi : TyCon ipc2TySig) : TyCon ipc2TySig := .tapp (.tconst .ex) phi

/-- Kinding rule for `ipc2Bot`. -/
theorem hasKind_ipc2Bot {D : List Kind} : HasKind ipc2TySig D ipc2Bot .star :=
  HasKind.tconst (S := ipc2TySig) .bot

/-- Kinding rule for `ipc2Or`. -/
theorem hasKind_ipc2Or {D : List Kind} {a b : TyCon ipc2TySig}
    (ha : HasKind ipc2TySig D a .star) (hb : HasKind ipc2TySig D b .star) :
    HasKind ipc2TySig D (ipc2Or a b) .star :=
  HasKind.tapp (HasKind.tapp (HasKind.tconst (S := ipc2TySig) .or) ha) hb

/-- Kinding rule for `ipc2And`. -/
theorem hasKind_ipc2And {D : List Kind} {a b : TyCon ipc2TySig}
    (ha : HasKind ipc2TySig D a .star) (hb : HasKind ipc2TySig D b .star) :
    HasKind ipc2TySig D (ipc2And a b) .star :=
  HasKind.tapp (HasKind.tapp (HasKind.tconst (S := ipc2TySig) .and) ha) hb

/-- Kinding rule for `ipc2Ex`. -/
theorem hasKind_ipc2Ex {D : List Kind} {phi : TyCon ipc2TySig}
    (hp : HasKind ipc2TySig D phi (.arrow .star .star)) :
    HasKind ipc2TySig D (ipc2Ex phi) .star :=
  HasKind.tapp (HasKind.tconst (S := ipc2TySig) .ex) hp

/-- All 11 function symbols of `IPC2` (Section 7 / Appendix B). -/
inductive IPC2Sym : Type where
  -- Implication elimination `@ : forall a b. (a -> b) -> a -> b`.
  | appSym : IPC2Sym
  -- Universal elimination `tapp : forall (a : * => *) b. (forall g. a g) -> a b`.
  | tappSym : IPC2Sym
  -- Ex falso quodlibet `eps : forall a. bot -> a`.
  | epsSym : IPC2Sym
  -- Conjunction introduction `pair : forall a b. a -> b -> and a b`.
  | pairSym : IPC2Sym
  -- First conjunction projection `pr1 : forall a b. and a b -> a`.
  | pr1Sym : IPC2Sym
  -- Second conjunction projection `pr2 : forall a b. and a b -> b`.
  | pr2Sym : IPC2Sym
  -- Left disjunction injection `in1 : forall a b. a -> or a b`.
  | in1Sym : IPC2Sym
  -- Right disjunction injection `in2 : forall a b. b -> or a b`.
  | in2Sym : IPC2Sym
  -- Disjunction elimination `case : forall a b g. or a b -> (a -> g) -> (b -> g) -> g`.
  | caseSym : IPC2Sym
  -- Existential introduction `ext : forall (a : * => *) b. a b -> ex a`.
  | extSym : IPC2Sym
  -- Existential elimination `let : forall (a : * => *) b. ex a -> (forall g. a g -> b) -> b`.
  | letSym : IPC2Sym

/-- Complete Polymorphic Functional System signature of `IPC2` (Section 7 / Appendix B). -/
def ipc2PFSSig : PFSSig ipc2TySig where
  Sym := IPC2Sym
  tyArgKinds
    | .epsSym => [.star]
    | .tappSym | .extSym | .letSym => [.arrow .star .star, .star]
    | .caseSym => [.star, .star, .star]
    | .appSym | .pairSym | .pr1Sym | .pr2Sym | .in1Sym | .in2Sym => [.star, .star]
  tmArgTypes
    | .appSym => [.tarr (.tvar 1) (.tvar 0), .tvar 1]
    | .tappSym => [.tforall .star (.tapp (.tvar 2) (.tvar 0))]
    | .epsSym => [ipc2Bot]
    | .pairSym => [.tvar 1, .tvar 0]
    | .pr1Sym | .pr2Sym => [ipc2And (.tvar 1) (.tvar 0)]
    | .in1Sym => [.tvar 1]
    | .in2Sym => [.tvar 0]
    | .caseSym => [ipc2Or (.tvar 2) (.tvar 1), .tarr (.tvar 2) (.tvar 0), .tarr (.tvar 1) (.tvar 0)]
    | .extSym => [.tapp (.tvar 1) (.tvar 0)]
    | .letSym => [ipc2Ex (.tvar 1), .tforall .star (.tarr (.tapp (.tvar 2) (.tvar 0)) (.tvar 1))]
  retType
    | .appSym | .epsSym | .pr2Sym | .caseSym | .letSym => .tvar 0
    | .tappSym => .tapp (.tvar 1) (.tvar 0)
    | .pairSym => ipc2And (.tvar 1) (.tvar 0)
    | .pr1Sym => .tvar 1
    | .in1Sym | .in2Sym => ipc2Or (.tvar 1) (.tvar 0)
    | .extSym => ipc2Ex (.tvar 1)
  retType_atom f := by
    cases f with
    | appSym | epsSym | pr1Sym | pr2Sym | caseSym | letSym =>
        exact And.intro (fun _ h => by cases h) (And.intro (fun _ _ h => by cases h) (fun _ _ h => by cases h))
    | tappSym | extSym =>
        refine And.intro (fun _ h => ?_) (And.intro (fun _ _ h => by cases h) (fun _ _ h => by cases h))
        cases h with | tappL h1 => cases h1 | tappR h2 => cases h2
    | pairSym | in1Sym | in2Sym =>
        refine And.intro (fun _ h => ?_) (And.intro (fun _ _ h => by cases h) (fun _ _ h => by cases h))
        cases h with | tappL h1 => (cases h1 with | tappL h2 => cases h2 | tappR h3 => cases h3) | tappR h4 => cases h4
  tmArgTypes_kind f ty hm := by
    cases f with
    | appSym => cases hm with
        | head => exact HasKind.tarr (HasKind.tvar rfl) (HasKind.tvar rfl)
        | tail _ hm => cases hm with | head => exact HasKind.tvar rfl | tail _ hm => cases hm
    | tappSym => cases hm with
        | head => exact HasKind.tforall (HasKind.tapp (HasKind.tvar rfl) (HasKind.tvar rfl))
        | tail _ hm => cases hm
    | epsSym => cases hm with | head => exact hasKind_ipc2Bot | tail _ hm => cases hm
    | pairSym => cases hm with
        | head => exact HasKind.tvar rfl
        | tail _ hm => cases hm with | head => exact HasKind.tvar rfl | tail _ hm => cases hm
    | pr1Sym | pr2Sym => cases hm with
        | head => exact hasKind_ipc2And (HasKind.tvar rfl) (HasKind.tvar rfl) | tail _ hm => cases hm
    | in1Sym | in2Sym => cases hm with | head => exact HasKind.tvar rfl | tail _ hm => cases hm
    | caseSym => cases hm with
        | head => exact hasKind_ipc2Or (HasKind.tvar rfl) (HasKind.tvar rfl)
        | tail _ hm => cases hm with
          | head => exact HasKind.tarr (HasKind.tvar rfl) (HasKind.tvar rfl)
          | tail _ hm => cases hm with
            | head => exact HasKind.tarr (HasKind.tvar rfl) (HasKind.tvar rfl) | tail _ hm => cases hm
    | extSym => cases hm with
        | head => exact HasKind.tapp (HasKind.tvar rfl) (HasKind.tvar rfl) | tail _ hm => cases hm
    | letSym => cases hm with
        | head => exact hasKind_ipc2Ex (HasKind.tvar rfl)
        | tail _ hm => cases hm with
          | head => exact HasKind.tforall (HasKind.tarr (HasKind.tapp (HasKind.tvar rfl) (HasKind.tvar rfl))
              (HasKind.tvar rfl))
          | tail _ hm => cases hm
  retType_kind f := by
    cases f with
    | appSym | epsSym | pr1Sym | pr2Sym | caseSym | letSym => exact HasKind.tvar rfl
    | tappSym => exact HasKind.tapp (HasKind.tvar rfl) (HasKind.tvar rfl)
    | pairSym => exact hasKind_ipc2And (HasKind.tvar rfl) (HasKind.tvar rfl)
    | in1Sym | in2Sym => exact hasKind_ipc2Or (HasKind.tvar rfl) (HasKind.tvar rfl)
    | extSym => exact hasKind_ipc2Ex (HasKind.tvar rfl)

/-- Quotient term type for `IPC2`. -/
abbrev IPC2Term : Type := FTerm ipc2TySig ipc2PFSSig.toTermSig

/-- Type-level builder for the existential elimination continuation `forall g. phi g -> rho`. -/
def ipc2LetContTy (phi rho : TyCon ipc2TySig) : TyCon ipc2TySig :=
  .tforall .star (.tarr (.tapp (tyShift phi) (.tvar 0)) (tyShift rho))

/-- Type-level builder for the universal type `forall g. phi g`. -/
def ipc2ForallAppTy (phi : TyCon ipc2TySig) : TyCon ipc2TySig :=
  .tforall .star (.tapp (tyShift phi) (.tvar 0))

/-- Helper: `tyShift` commutes with `tySubst` via `upTySubst`. -/
theorem tySubst_up_tyShift {S : TySig} (omega : Nat -> TyCon S) (t : TyCon S) :
    tySubst (upTySubst omega) (tyShift t) = tyShift (tySubst omega t) := by
  unfold tyShift; rw [tySubst_tyRename, tyRename_tySubst]; rfl

/-- Helper: `tySubst` distributes over `ipc2LetContTy`. -/
theorem tySubst_ipc2LetContTy (omega : Nat -> TyCon ipc2TySig) (phi rho : TyCon ipc2TySig) :
    tySubst omega (ipc2LetContTy phi rho) = ipc2LetContTy (tySubst omega phi) (tySubst omega rho) := by
  simp only [ipc2LetContTy, tySubst, tySubst_up_tyShift, upTySubst]

/-- Helper: `tySubst` distributes over `ipc2ForallAppTy`. -/
theorem tySubst_ipc2ForallAppTy (omega : Nat -> TyCon ipc2TySig) (phi : TyCon ipc2TySig) :
    tySubst omega (ipc2ForallAppTy phi) = ipc2ForallAppTy (tySubst omega phi) := by
  simp only [ipc2ForallAppTy, tySubst, tySubst_up_tyShift, upTySubst]

/-- Quotient constructor `@_{a, b}(f, x)`. -/
def ipc2App (a b : TyCon ipc2TySig) (f x : IPC2Term) : IPC2Term :=
  mkFApps (mkFTApps (FTerm.const .appSym) [a, b]) [f, x]

/-- Quotient constructor `tapp_{phi, b}(x)`. -/
def ipc2TApp (phi b : TyCon ipc2TySig) (x : IPC2Term) : IPC2Term :=
  mkFApps (mkFTApps (FTerm.const .tappSym) [phi, b]) [x]

/-- Quotient constructor `eps_a(s)`. -/
def ipc2Eps (a : TyCon ipc2TySig) (s : IPC2Term) : IPC2Term :=
  mkFApps (mkFTApps (FTerm.const .epsSym) [a]) [s]

/-- Quotient constructor `pair_{a, b}(s, t)`. -/
def ipc2Pair (a b : TyCon ipc2TySig) (s t : IPC2Term) : IPC2Term :=
  mkFApps (mkFTApps (FTerm.const .pairSym) [a, b]) [s, t]

/-- Quotient constructor `pr1_{a, b}(s)`. -/
def ipc2Pr1 (a b : TyCon ipc2TySig) (s : IPC2Term) : IPC2Term :=
  mkFApps (mkFTApps (FTerm.const .pr1Sym) [a, b]) [s]

/-- Quotient constructor `pr2_{a, b}(s)`. -/
def ipc2Pr2 (a b : TyCon ipc2TySig) (s : IPC2Term) : IPC2Term :=
  mkFApps (mkFTApps (FTerm.const .pr2Sym) [a, b]) [s]

/-- Quotient constructor `in1_{a, b}(s)`. -/
def ipc2In1 (a b : TyCon ipc2TySig) (s : IPC2Term) : IPC2Term :=
  mkFApps (mkFTApps (FTerm.const .in1Sym) [a, b]) [s]

/-- Quotient constructor `in2_{a, b}(s)`. -/
def ipc2In2 (a b : TyCon ipc2TySig) (s : IPC2Term) : IPC2Term :=
  mkFApps (mkFTApps (FTerm.const .in2Sym) [a, b]) [s]

/-- Quotient constructor `case_{a, b, g}(u, f, h)`. -/
def ipc2Case (a b g : TyCon ipc2TySig) (u f h : IPC2Term) : IPC2Term :=
  mkFApps (mkFTApps (FTerm.const .caseSym) [a, b, g]) [u, f, h]

/-- Quotient constructor `ext_{phi, b}(s)`. -/
def ipc2Ext (phi b : TyCon ipc2TySig) (s : IPC2Term) : IPC2Term :=
  mkFApps (mkFTApps (FTerm.const .extSym) [phi, b]) [s]

/-- Quotient constructor `let_{phi, b}(s, k)`. -/
def ipc2Let (phi b : TyCon ipc2TySig) (s k : IPC2Term) : IPC2Term :=
  mkFApps (mkFTApps (FTerm.const .letSym) [phi, b]) [s, k]

/-- Quotient typing shorthand for `IPC2` terms. -/
abbrev IPC2HasType (D : List Kind) (G : List (TyCon ipc2TySig)) (t : IPC2Term) (ty : TyCon ipc2TySig) : Prop :=
  FTerm.HasType ipc2TySig ipc2PFSSig.toTermSig D G t ty

/-- Typing rule for `ipc2App`. -/
theorem hasType_ipc2App {D G} {a b : TyCon ipc2TySig} {f x : IPC2Term}
    (ha : HasKind ipc2TySig D a .star) (hb : HasKind ipc2TySig D b .star)
    (hf : IPC2HasType D G f (.tarr a b)) (hx : IPC2HasType D G x a) : IPC2HasType D G (ipc2App a b f x) b := by
  have .intro pf hpf := hf; have .intro px hpx := hx; rw [ipc2App, hpf.1, hpx.1]
  exact fterm_hasType_pfsApp_full ipc2PFSSig .appSym (tys := [a, b]) (args := [pf, px])
    (.cons ha (.cons hb .nil)) (.cons hpf.2 (.cons hpx.2 .nil))

/-- Typing rule for `ipc2TApp`. -/
theorem hasType_ipc2TApp {D G} {phi b : TyCon ipc2TySig} {x : IPC2Term}
    (hp : HasKind ipc2TySig D phi (.arrow .star .star)) (hb : HasKind ipc2TySig D b .star)
    (hx : IPC2HasType D G x (ipc2ForallAppTy phi)) : IPC2HasType D G (ipc2TApp phi b x) (.tapp phi b) := by
  have .intro px hpx := hx; rw [ipc2TApp, hpx.1]
  exact fterm_hasType_pfsApp_full ipc2PFSSig .tappSym (tys := [phi, b]) (args := [px])
    (.cons hp (.cons hb .nil)) (.cons hpx.2 .nil)

/-- Typing rule for `ipc2Eps`. -/
theorem hasType_ipc2Eps {D G} {a : TyCon ipc2TySig} {s : IPC2Term}
    (ha : HasKind ipc2TySig D a .star) (hs : IPC2HasType D G s ipc2Bot) : IPC2HasType D G (ipc2Eps a s) a := by
  have .intro ps hps := hs; rw [ipc2Eps, hps.1]
  exact fterm_hasType_pfsApp_full ipc2PFSSig .epsSym (tys := [a]) (args := [ps]) (.cons ha .nil) (.cons hps.2 .nil)

/-- Typing rule for `ipc2Pair`. -/
theorem hasType_ipc2Pair {D G} {a b : TyCon ipc2TySig} {s t : IPC2Term}
    (ha : HasKind ipc2TySig D a .star) (hb : HasKind ipc2TySig D b .star)
    (hs : IPC2HasType D G s a) (ht : IPC2HasType D G t b) : IPC2HasType D G (ipc2Pair a b s t) (ipc2And a b) := by
  have .intro ps hps := hs; have .intro pt hpt := ht; rw [ipc2Pair, hps.1, hpt.1]
  exact fterm_hasType_pfsApp_full ipc2PFSSig .pairSym (tys := [a, b]) (args := [ps, pt])
    (.cons ha (.cons hb .nil)) (.cons hps.2 (.cons hpt.2 .nil))

/-- Typing rule for `ipc2Pr1`. -/
theorem hasType_ipc2Pr1 {D G} {a b : TyCon ipc2TySig} {s : IPC2Term}
    (ha : HasKind ipc2TySig D a .star) (hb : HasKind ipc2TySig D b .star)
    (hs : IPC2HasType D G s (ipc2And a b)) : IPC2HasType D G (ipc2Pr1 a b s) a := by
  have .intro ps hps := hs; rw [ipc2Pr1, hps.1]
  exact fterm_hasType_pfsApp_full ipc2PFSSig .pr1Sym (tys := [a, b]) (args := [ps])
    (.cons ha (.cons hb .nil)) (.cons hps.2 .nil)

/-- Typing rule for `ipc2Pr2`. -/
theorem hasType_ipc2Pr2 {D G} {a b : TyCon ipc2TySig} {s : IPC2Term}
    (ha : HasKind ipc2TySig D a .star) (hb : HasKind ipc2TySig D b .star)
    (hs : IPC2HasType D G s (ipc2And a b)) : IPC2HasType D G (ipc2Pr2 a b s) b := by
  have .intro ps hps := hs; rw [ipc2Pr2, hps.1]
  exact fterm_hasType_pfsApp_full ipc2PFSSig .pr2Sym (tys := [a, b]) (args := [ps])
    (.cons ha (.cons hb .nil)) (.cons hps.2 .nil)

/-- Typing rule for `ipc2In1`. -/
theorem hasType_ipc2In1 {D G} {a b : TyCon ipc2TySig} {s : IPC2Term}
    (ha : HasKind ipc2TySig D a .star) (hb : HasKind ipc2TySig D b .star)
    (hs : IPC2HasType D G s a) : IPC2HasType D G (ipc2In1 a b s) (ipc2Or a b) := by
  have .intro ps hps := hs; rw [ipc2In1, hps.1]
  exact fterm_hasType_pfsApp_full ipc2PFSSig .in1Sym (tys := [a, b]) (args := [ps])
    (.cons ha (.cons hb .nil)) (.cons hps.2 .nil)

/-- Typing rule for `ipc2In2`. -/
theorem hasType_ipc2In2 {D G} {a b : TyCon ipc2TySig} {s : IPC2Term}
    (ha : HasKind ipc2TySig D a .star) (hb : HasKind ipc2TySig D b .star)
    (hs : IPC2HasType D G s b) : IPC2HasType D G (ipc2In2 a b s) (ipc2Or a b) := by
  have .intro ps hps := hs; rw [ipc2In2, hps.1]
  exact fterm_hasType_pfsApp_full ipc2PFSSig .in2Sym (tys := [a, b]) (args := [ps])
    (.cons ha (.cons hb .nil)) (.cons hps.2 .nil)

/-- Typing rule for `ipc2Case`. -/
theorem hasType_ipc2Case {D G} {a b g : TyCon ipc2TySig} {u f h : IPC2Term}
    (ha : HasKind ipc2TySig D a .star) (hb : HasKind ipc2TySig D b .star) (hg : HasKind ipc2TySig D g .star)
    (hu : IPC2HasType D G u (ipc2Or a b)) (hf : IPC2HasType D G f (.tarr a g))
    (hh : IPC2HasType D G h (.tarr b g)) : IPC2HasType D G (ipc2Case a b g u f h) g := by
  have .intro pu hpu := hu; have .intro pf hpf := hf; have .intro ph hph := hh; rw [ipc2Case, hpu.1, hpf.1, hph.1]
  exact fterm_hasType_pfsApp_full ipc2PFSSig .caseSym (tys := [a, b, g]) (args := [pu, pf, ph])
    (.cons ha (.cons hb (.cons hg .nil))) (.cons hpu.2 (.cons hpf.2 (.cons hph.2 .nil)))

/-- Typing rule for `ipc2Ext`. -/
theorem hasType_ipc2Ext {D G} {phi b : TyCon ipc2TySig} {s : IPC2Term}
    (hp : HasKind ipc2TySig D phi (.arrow .star .star)) (hb : HasKind ipc2TySig D b .star)
    (hs : IPC2HasType D G s (.tapp phi b)) : IPC2HasType D G (ipc2Ext phi b s) (ipc2Ex phi) := by
  have .intro ps hps := hs; rw [ipc2Ext, hps.1]
  exact fterm_hasType_pfsApp_full ipc2PFSSig .extSym (tys := [phi, b]) (args := [ps])
    (.cons hp (.cons hb .nil)) (.cons hps.2 .nil)

/-- Typing rule for `ipc2Let`. -/
theorem hasType_ipc2Let {D G} {phi b : TyCon ipc2TySig} {s k : IPC2Term}
    (hp : HasKind ipc2TySig D phi (.arrow .star .star)) (hb : HasKind ipc2TySig D b .star)
    (hs : IPC2HasType D G s (ipc2Ex phi)) (hk : IPC2HasType D G k (ipc2LetContTy phi b)) :
    IPC2HasType D G (ipc2Let phi b s k) b := by
  have .intro ps hps := hs; have .intro pk hpk := hk; rw [ipc2Let, hps.1, hpk.1]
  exact fterm_hasType_pfsApp_full ipc2PFSSig .letSym (tys := [phi, b]) (args := [ps, pk])
    (.cons hp (.cons hb .nil)) (.cons hps.2 (.cons hpk.2 .nil))

/-- Single-step term variable shift on quotient terms `FTerm`. -/
def ftermTmShift {S : TySig} {F : TermSig S} (t : FTerm S F) : FTerm S F :=
  ftermTmShiftN 1 t

/-- Single-step type variable shift on quotient terms `FTerm`. -/
def ftermTmTyShift {S : TySig} {F : TermSig S} (t : FTerm S F) : FTerm S F :=
  FTerm.tySubst (fun i => .tvar (i + 1)) t

/-- Weakening a quotient typing judgment by one term binder via `ftermTmShift`. -/
theorem hasType_ftermTmShift {S : TySig} {F : TermSig S} {D : List Kind} {G : List (TyCon S)}
    {ty tau : TyCon S} {t : FTerm S F} (ht : FTerm.HasType S F D G t tau) :
    FTerm.HasType S F D (ty :: G) (ftermTmShift t) tau := by
  cases ht with | intro pt hpt =>
    rw [hpt.1]; exact Exists.intro (tmShift pt) (And.intro rfl (hasType_tmShift hpt.2))

/-- Weakening a quotient typing judgment by one type binder via `ftermTmTyShift`. -/
theorem hasType_ftermTmTyShift {S : TySig} {F : TermSig S} {D : List Kind} {G : List (TyCon S)}
    {k : Kind} {tau : TyCon S} {t : FTerm S F} (ht : FTerm.HasType S F D G t tau) :
    FTerm.HasType S F (k :: D) (G.map tyShift) (ftermTmTyShift t) (tyShift tau) := by
  cases ht with | intro pt hpt =>
    rw [hpt.1]
    refine Exists.intro (tmTyShift pt) (And.intro ?_ (hasType_tmTyShift hpt.2))
    show FTerm.mk (tmTySubst (fun i => .tvar (i + 1)) pt) = FTerm.mk (tmTyShift pt)
    have h := tmTySubst_tmTyRename (S := S) (F := F) TyCon.tvar (fun i => i + 1) pt
    rw [tmTySubst_var] at h; rw [<- h]; rfl

/-- `PFSReplacement.liftTm` commutes with `ftermTmShift`. -/
theorem pfsRepl_apply_liftTm_ftermTmShift {S : TySig} {P : PFSSig S} {D D' : List Kind}
    {G G' : List (TyCon S)} (d : PFSReplacement P D D' G G') {ty : TyCon S}
    (hty : HasKind S D ty .star) (t : FTerm S P.toTermSig) :
    (d.liftTm hty).apply (ftermTmShift t) = ftermTmShift (d.apply t) := by
  induction t using Quotient.ind with | _ pt =>
    show FTerm.mk (tmSubst (upTmSubst d.gamma) (tmTySubst d.omega (tmShift pt))) =
      FTerm.mk (tmShift (tmSubst d.gamma (tmTySubst d.omega pt)))
    unfold tmShift; rw [tmTySubst_tmRename, tmSubst_tmRename, tmRename_tmSubst]; rfl

/-- `PFSReplacement.liftTy` commutes with `ftermTmTyShift`. -/
theorem pfsRepl_apply_liftTy_ftermTmTyShift {S : TySig} {P : PFSSig S} {D D' : List Kind}
    {G G' : List (TyCon S)} (d : PFSReplacement P D D' G G') (k : Kind) (t : FTerm S P.toTermSig) :
    (d.liftTy k).apply (ftermTmTyShift t) = ftermTmTyShift (d.apply t) := by
  induction t using Quotient.ind with | _ pt =>
    show FTerm.mk (tmSubst (fun i => tmTyShift (d.gamma i))
        (tmTySubst (upTySubst d.omega) (tmTySubst (fun i => .tvar (i + 1)) pt))) =
      FTerm.mk (tmTySubst (fun i => .tvar (i + 1)) (tmSubst d.gamma (tmTySubst d.omega pt)))
    rw [tmTySubst_tmSubst, tmTySubst_comp, tmTySubst_comp]
    have h1 : (fun i => tmTySubst (fun j => .tvar (j + 1)) (d.gamma i)) =
        (fun i => tmTyShift (d.gamma i)) := by
      funext i
      have h := tmTySubst_tmTyRename (S := S) (F := P.toTermSig) TyCon.tvar (fun j => j + 1) (d.gamma i)
      rw [tmTySubst_var] at h; exact h.symm
    have h2 : (fun i => tySubst (upTySubst d.omega) (.tvar (i + 1))) =
        (fun i => tySubst (fun j => .tvar (j + 1)) (d.omega i)) := by
      funext i; simp only [tySubst, upTySubst, tyShift]
      have h := tySubst_tyRename (S := S) TyCon.tvar (fun j => j + 1) (d.omega i)
      rw [tySubst_var] at h; exact h
    rw [h1, h2]

/-- `PFSReplacement.apply` commutes with nested `tmSubst1 (tmTySubst1 t tau) s` (for `let(ext)`). -/
theorem pfsRepl_apply_tmSubst1_tmTySubst1 {S : TySig} {P : PFSSig S} {D D' : List Kind}
    {G G' : List (TyCon S)} (d : PFSReplacement P D D' G G') {ty : TyCon S}
    (hty : HasKind S (.star :: D) ty .star) (t s : FTerm S P.toTermSig) (tau : TyCon S) :
    d.apply (FTerm.tmSubst1 (FTerm.tmTySubst1 t tau) s) =
    FTerm.tmSubst1 (FTerm.tmTySubst1 (((d.liftTy .star).liftTm hty).apply t) (tySubst d.omega tau))
      (d.apply s) := by
  induction t using Quotient.ind with | _ pt => induction s using Quotient.ind with | _ ps =>
    show FTerm.mk (tmSubst d.gamma (tmTySubst d.omega (tmSubst1 (tmTySubst1 pt tau) ps))) =
      FTerm.mk (tmSubst1 (tmTySubst1
        (tmSubst (upTmSubst (fun i => tmTyShift (d.gamma i))) (tmTySubst (upTySubst d.omega) pt))
        (tySubst d.omega tau)) (tmSubst d.gamma (tmTySubst d.omega ps)))
    unfold tmSubst1 tmTySubst1
    rw [tmTySubst_tmSubst, tmTySubst_comp, tmSubst_comp, tmTySubst_tmSubst, tmTySubst_comp, tmSubst_comp]
    have ho : (fun i => tySubst d.omega (consTy tau TyCon.tvar i)) =
        (fun i => tySubst (consTy (tySubst d.omega tau) TyCon.tvar) (upTySubst d.omega i)) := by
      funext i; cases i with
      | zero => rfl
      | succ j => exact (tySubst1_tyShift (d.omega j) (tySubst d.omega tau)).symm
    have hg : (fun i => tmSubst d.gamma (tmTySubst d.omega (consTm ps Preterm.var i))) =
        (fun i => tmSubst (consTm (tmSubst d.gamma (tmTySubst d.omega ps)) Preterm.var)
          (tmTySubst (consTy (tySubst d.omega tau) TyCon.tvar)
            (upTmSubst (fun j => tmTyShift (d.gamma j)) i))) := by
      funext i; cases i with
      | zero => rfl
      | succ j =>
          simp only [consTm, upTmSubst, tmTySubst, tmSubst, tmShift]
          rw [tmTySubst_tmRename, tmSubst_tmRename,
            show (fun i => consTm (tmSubst d.gamma (tmTySubst d.omega ps)) Preterm.var (i + 1)) = Preterm.var by
              funext _; rfl, tmSubst_var]
          exact (tmTySubst1_tmTyShift (d.gamma j) (tySubst d.omega tau)).symm
    rw [ho, hg]

/-- `FTerm.tmSubst1` cancels `ftermTmShift`. -/
theorem fterm_tmSubst1_ftermTmShift {S : TySig} {F : TermSig S} (t u : FTerm S F) :
    FTerm.tmSubst1 (ftermTmShift t) u = t := by
  induction t using Quotient.ind with | _ pt => induction u using Quotient.ind with | _ pu =>
    exact congrArg FTerm.mk (tmSubst1_tmShift pt pu)

/-- `interpTerm` commutes with `ftermTmShift`. -/
theorem interpTerm_ftermTmShift {S : TySig} {P : PFSSig S} (TM : TyConMap S) (J : SymMap P TM)
    (t : FTerm S P.toTermSig) :
    interpTerm TM J (ftermTmShift t) = ftermTmShift (interpTerm TM J t) := by
  induction t using Quotient.ind with | _ pt =>
    exact congrArg FTerm.mk (interpPreterm_tmRename TM J (fun i => i + 1) pt)

/-- **All 21 Non-`let`-Permutation `IPC2` Rewrite Rules (Section 7 / Appendix B):**
7 core beta-reductions, 7 contradiction-simplification `eps` rules, and 7 `case`-permutation rules. -/
inductive IPC2CoreMem : List Kind -> List (TyCon ipc2TySig) -> TyCon ipc2TySig ->
    IPC2Term -> IPC2Term -> Prop where
  -- Beta 1: `@_{sig, tau}(lam x:sig. s, t) -> s[x := t]`.
  | appBeta {D G sig tau s t} : HasKind ipc2TySig D sig .star -> HasKind ipc2TySig D tau .star ->
      IPC2HasType D (sig :: G) s tau -> IPC2HasType D G t sig ->
      IPC2CoreMem D G tau (ipc2App sig tau (FTerm.lam sig s) t) (FTerm.tmSubst1 s t)
  -- Beta 2: `tapp_{lam a. sig, tau}(Lambda a. s) -> s[a := tau]`.
  | tappBeta {D G sig tau s} : HasKind ipc2TySig (.star :: D) sig .star -> HasKind ipc2TySig D tau .star ->
      IPC2HasType (.star :: D) (G.map tyShift) s sig ->
      IPC2CoreMem D G (tySubst1 sig tau) (ipc2TApp (.tlam .star sig) tau (FTerm.tlam .star s)) (FTerm.tmTySubst1 s tau)
  -- Beta 3: `pr1_{sig, tau}(pair_{sig, tau}(s, t)) -> s`.
  | pr1Pair {D G sig tau s t} : HasKind ipc2TySig D sig .star -> HasKind ipc2TySig D tau .star ->
      IPC2HasType D G s sig -> IPC2HasType D G t tau -> IPC2CoreMem D G sig (ipc2Pr1 sig tau (ipc2Pair sig tau s t)) s
  -- Beta 4: `pr2_{sig, tau}(pair_{sig, tau}(s, t)) -> t`.
  | pr2Pair {D G sig tau s t} : HasKind ipc2TySig D sig .star -> HasKind ipc2TySig D tau .star ->
      IPC2HasType D G s sig -> IPC2HasType D G t tau -> IPC2CoreMem D G tau (ipc2Pr2 sig tau (ipc2Pair sig tau s t)) t
  -- Beta 5: `case_{sig, tau, rho}(in1_{sig, tau}(u), lam x. s, lam y. t) -> s[x := u]`.
  | caseIn1 {D G sig tau rho u s t} : HasKind ipc2TySig D sig .star -> HasKind ipc2TySig D tau .star ->
      HasKind ipc2TySig D rho .star -> IPC2HasType D G u sig -> IPC2HasType D (sig :: G) s rho ->
      IPC2HasType D (tau :: G) t rho ->
      IPC2CoreMem D G rho (ipc2Case sig tau rho (ipc2In1 sig tau u) (FTerm.lam sig s) (FTerm.lam tau t))
        (FTerm.tmSubst1 s u)
  -- Beta 6: `case_{sig, tau, rho}(in2_{sig, tau}(u), lam x. s, lam y. t) -> t[y := u]`.
  | caseIn2 {D G sig tau rho u s t} : HasKind ipc2TySig D sig .star -> HasKind ipc2TySig D tau .star ->
      HasKind ipc2TySig D rho .star -> IPC2HasType D G u tau -> IPC2HasType D (sig :: G) s rho ->
      IPC2HasType D (tau :: G) t rho ->
      IPC2CoreMem D G rho (ipc2Case sig tau rho (ipc2In2 sig tau u) (FTerm.lam sig s) (FTerm.lam tau t))
        (FTerm.tmSubst1 t u)
  -- Beta 7: `let_{phi, rho}(ext_{phi, tau}(s), Lambda a. lam x:phi a. t) -> t[a := tau][x := s]`.
  | letExt {D G phi tau rho s t} : HasKind ipc2TySig D phi (.arrow .star .star) -> HasKind ipc2TySig D tau .star ->
      HasKind ipc2TySig D rho .star -> IPC2HasType D G s (.tapp phi tau) ->
      IPC2HasType (.star :: D) (.tapp (tyShift phi) (.tvar 0) :: G.map tyShift) t (tyShift rho) ->
      IPC2CoreMem D G rho
        (ipc2Let phi rho (ipc2Ext phi tau s) (FTerm.tlam .star (FTerm.lam (.tapp (tyShift phi) (.tvar 0)) t)))
        (FTerm.tmSubst1 (FTerm.tmTySubst1 t tau) s)
  -- Eps 1: `eps_tau(eps_bot(s)) -> eps_tau(s)`.
  | epsEps {D G tau s} : HasKind ipc2TySig D tau .star -> IPC2HasType D G s ipc2Bot ->
      IPC2CoreMem D G tau (ipc2Eps tau (ipc2Eps ipc2Bot s)) (ipc2Eps tau s)
  -- Eps 2: `pr1_{sig, tau}(eps_{and sig tau}(s)) -> eps_sig(s)`.
  | pr1Eps {D G sig tau s} : HasKind ipc2TySig D sig .star -> HasKind ipc2TySig D tau .star ->
      IPC2HasType D G s ipc2Bot -> IPC2CoreMem D G sig (ipc2Pr1 sig tau (ipc2Eps (ipc2And sig tau) s)) (ipc2Eps sig s)
  -- Eps 3: `pr2_{sig, tau}(eps_{and sig tau}(s)) -> eps_tau(s)`.
  | pr2Eps {D G sig tau s} : HasKind ipc2TySig D sig .star -> HasKind ipc2TySig D tau .star ->
      IPC2HasType D G s ipc2Bot -> IPC2CoreMem D G tau (ipc2Pr2 sig tau (ipc2Eps (ipc2And sig tau) s)) (ipc2Eps tau s)
  -- Eps 4: `@_{sig, tau}(eps_{sig -> tau}(s), t) -> eps_tau(s)`.
  | appEps {D G sig tau s t} : HasKind ipc2TySig D sig .star -> HasKind ipc2TySig D tau .star ->
      IPC2HasType D G s ipc2Bot -> IPC2HasType D G t sig ->
      IPC2CoreMem D G tau (ipc2App sig tau (ipc2Eps (.tarr sig tau) s) t) (ipc2Eps tau s)
  -- Eps 5: `tapp_{phi, tau}(eps_{forall a. phi a}(s)) -> eps_{phi tau}(s)`.
  | tappEps {D G phi tau s} : HasKind ipc2TySig D phi (.arrow .star .star) -> HasKind ipc2TySig D tau .star ->
      IPC2HasType D G s ipc2Bot ->
      IPC2CoreMem D G (.tapp phi tau) (ipc2TApp phi tau (ipc2Eps (ipc2ForallAppTy phi) s)) (ipc2Eps (.tapp phi tau) s)
  -- Eps 6: `case_{sig, tau, rho}(eps_{or sig tau}(u), lam x. s, lam y. t) -> eps_rho(u)`.
  | caseEps {D G sig tau rho u s t} : HasKind ipc2TySig D sig .star -> HasKind ipc2TySig D tau .star ->
      HasKind ipc2TySig D rho .star -> IPC2HasType D G u ipc2Bot -> IPC2HasType D (sig :: G) s rho ->
      IPC2HasType D (tau :: G) t rho ->
      IPC2CoreMem D G rho (ipc2Case sig tau rho (ipc2Eps (ipc2Or sig tau) u) (FTerm.lam sig s) (FTerm.lam tau t))
        (ipc2Eps rho u)
  -- Eps 7: `let_{phi, rho}(eps_{ex phi}(s), Lambda a. lam x:phi a. t) -> eps_rho(s)`.
  | letEps {D G phi rho s t} : HasKind ipc2TySig D phi (.arrow .star .star) -> HasKind ipc2TySig D rho .star ->
      IPC2HasType D G s ipc2Bot ->
      IPC2HasType (.star :: D) (.tapp (tyShift phi) (.tvar 0) :: G.map tyShift) t (tyShift rho) ->
      IPC2CoreMem D G rho
        (ipc2Let phi rho (ipc2Eps (ipc2Ex phi) s) (FTerm.tlam .star (FTerm.lam (.tapp (tyShift phi) (.tvar 0)) t)))
        (ipc2Eps rho s)
  -- Case 1: `eps_rho(case_{sig, tau, bot}(u, lam x. s, lam y. t)) -> case(u, lam x. eps(s), lam y. eps(t))`.
  | epsCase {D G sig tau rho u s t} : HasKind ipc2TySig D sig .star -> HasKind ipc2TySig D tau .star ->
      HasKind ipc2TySig D rho .star -> IPC2HasType D G u (ipc2Or sig tau) -> IPC2HasType D (sig :: G) s ipc2Bot ->
      IPC2HasType D (tau :: G) t ipc2Bot ->
      IPC2CoreMem D G rho (ipc2Eps rho (ipc2Case sig tau ipc2Bot u (FTerm.lam sig s) (FTerm.lam tau t)))
        (ipc2Case sig tau rho u (FTerm.lam sig (ipc2Eps rho s)) (FTerm.lam tau (ipc2Eps rho t)))
  -- Case 2: `@_{rho, pi}(case_{sig, tau, rho->pi}(u, lam x. s, lam y. t), v) -> case(...)`.
  | appCase {D G sig tau rho pi u s t v} : HasKind ipc2TySig D sig .star -> HasKind ipc2TySig D tau .star ->
      HasKind ipc2TySig D rho .star -> HasKind ipc2TySig D pi .star -> IPC2HasType D G u (ipc2Or sig tau) ->
      IPC2HasType D (sig :: G) s (.tarr rho pi) -> IPC2HasType D (tau :: G) t (.tarr rho pi) ->
      IPC2HasType D G v rho ->
      IPC2CoreMem D G pi (ipc2App rho pi (ipc2Case sig tau (.tarr rho pi) u (FTerm.lam sig s) (FTerm.lam tau t)) v)
        (ipc2Case sig tau pi u (FTerm.lam sig (ipc2App rho pi s (ftermTmShift v)))
          (FTerm.lam tau (ipc2App rho pi t (ftermTmShift v))))
  -- Case 3: `tapp_{phi, pi}(case_{sig, tau, forall a. phi a}(u, lam x. s, lam y. t)) -> case(...)`.
  | tappCase {D G sig tau phi pi u s t} : HasKind ipc2TySig D sig .star -> HasKind ipc2TySig D tau .star ->
      HasKind ipc2TySig D phi (.arrow .star .star) -> HasKind ipc2TySig D pi .star ->
      IPC2HasType D G u (ipc2Or sig tau) -> IPC2HasType D (sig :: G) s (ipc2ForallAppTy phi) ->
      IPC2HasType D (tau :: G) t (ipc2ForallAppTy phi) ->
      IPC2CoreMem D G (.tapp phi pi)
        (ipc2TApp phi pi (ipc2Case sig tau (ipc2ForallAppTy phi) u (FTerm.lam sig s) (FTerm.lam tau t)))
        (ipc2Case sig tau (.tapp phi pi) u (FTerm.lam sig (ipc2TApp phi pi s)) (FTerm.lam tau (ipc2TApp phi pi t)))
  -- Case 4: `pr1_{rho, pi}(case_{sig, tau, and rho pi}(u, lam x. s, lam y. t)) -> case(...)`.
  | pr1Case {D G sig tau rho pi u s t} : HasKind ipc2TySig D sig .star -> HasKind ipc2TySig D tau .star ->
      HasKind ipc2TySig D rho .star -> HasKind ipc2TySig D pi .star -> IPC2HasType D G u (ipc2Or sig tau) ->
      IPC2HasType D (sig :: G) s (ipc2And rho pi) -> IPC2HasType D (tau :: G) t (ipc2And rho pi) ->
      IPC2CoreMem D G rho (ipc2Pr1 rho pi (ipc2Case sig tau (ipc2And rho pi) u (FTerm.lam sig s) (FTerm.lam tau t)))
        (ipc2Case sig tau rho u (FTerm.lam sig (ipc2Pr1 rho pi s)) (FTerm.lam tau (ipc2Pr1 rho pi t)))
  -- Case 5: `pr2_{rho, pi}(case_{sig, tau, and rho pi}(u, lam x. s, lam y. t)) -> case(...)`.
  | pr2Case {D G sig tau rho pi u s t} : HasKind ipc2TySig D sig .star -> HasKind ipc2TySig D tau .star ->
      HasKind ipc2TySig D rho .star -> HasKind ipc2TySig D pi .star -> IPC2HasType D G u (ipc2Or sig tau) ->
      IPC2HasType D (sig :: G) s (ipc2And rho pi) -> IPC2HasType D (tau :: G) t (ipc2And rho pi) ->
      IPC2CoreMem D G pi (ipc2Pr2 rho pi (ipc2Case sig tau (ipc2And rho pi) u (FTerm.lam sig s) (FTerm.lam tau t)))
        (ipc2Case sig tau pi u (FTerm.lam sig (ipc2Pr2 rho pi s)) (FTerm.lam tau (ipc2Pr2 rho pi t)))
  -- Case 6: `case_{rho, pi, xi}(case_{sig, tau, or rho pi}(u, lam x. s, lam y. t), lam z. v, lam a. w) -> ...`.
  | caseCase {D G sig tau rho pi xi u s t v w} : HasKind ipc2TySig D sig .star -> HasKind ipc2TySig D tau .star ->
      HasKind ipc2TySig D rho .star -> HasKind ipc2TySig D pi .star -> HasKind ipc2TySig D xi .star ->
      IPC2HasType D G u (ipc2Or sig tau) -> IPC2HasType D (sig :: G) s (ipc2Or rho pi) ->
      IPC2HasType D (tau :: G) t (ipc2Or rho pi) -> IPC2HasType D (rho :: G) v xi -> IPC2HasType D (pi :: G) w xi ->
      IPC2CoreMem D G xi
        (ipc2Case rho pi xi (ipc2Case sig tau (ipc2Or rho pi) u (FTerm.lam sig s) (FTerm.lam tau t))
          (FTerm.lam rho v) (FTerm.lam pi w))
        (ipc2Case sig tau xi u
          (FTerm.lam sig (ipc2Case rho pi xi s (ftermTmShift (FTerm.lam rho v)) (ftermTmShift (FTerm.lam pi w))))
          (FTerm.lam tau (ipc2Case rho pi xi t (ftermTmShift (FTerm.lam rho v)) (ftermTmShift (FTerm.lam pi w)))))
  -- Case 7: `let_{phi, rho}(case_{sig, tau, ex phi}(u, lam x. s, lam y. t), v) -> ...`.
  | letCase {D G sig tau phi rho u s t v} : HasKind ipc2TySig D sig .star -> HasKind ipc2TySig D tau .star ->
      HasKind ipc2TySig D phi (.arrow .star .star) -> HasKind ipc2TySig D rho .star ->
      IPC2HasType D G u (ipc2Or sig tau) -> IPC2HasType D (sig :: G) s (ipc2Ex phi) ->
      IPC2HasType D (tau :: G) t (ipc2Ex phi) -> IPC2HasType D G v (ipc2LetContTy phi rho) ->
      IPC2CoreMem D G rho
        (ipc2Let phi rho (ipc2Case sig tau (ipc2Ex phi) u (FTerm.lam sig s) (FTerm.lam tau t)) v)
        (ipc2Case sig tau rho u (FTerm.lam sig (ipc2Let phi rho s (ftermTmShift v)))
          (FTerm.lam tau (ipc2Let phi rho t (ftermTmShift v))))

/-- Helper: `FTerm.lam` typing on general `(S, F)`. -/
theorem fterm_hasType_lam_gen {S : TySig} {F : TermSig S} {D : List Kind} {G : List (TyCon S)}
    {a b : TyCon S} {body : FTerm S F} (ha : HasKind S D a .star)
    (hb : FTerm.HasType S F D (a :: G) body b) :
    FTerm.HasType S F D G (FTerm.lam a body) (.tarr a b) := by
  cases hb with | intro pb hpb =>
    rw [hpb.1]; exact Exists.intro (.lam a pb) (And.intro rfl (HasType.lam ha hpb.2))

/-- Helper: `FTerm.tlam` typing on general `(S, F)`. -/
theorem fterm_hasType_tlam_gen {S : TySig} {F : TermSig S} {D : List Kind} {G : List (TyCon S)}
    {k : Kind} {ret : TyCon S} {body : FTerm S F}
    (hb : FTerm.HasType S F (k :: D) (G.map tyShift) body ret) :
    FTerm.HasType S F D G (FTerm.tlam k body) (.tforall k ret) := by
  cases hb with | intro pb hpb =>
    rw [hpb.1]; exact Exists.intro (.tlam k pb) (And.intro rfl (HasType.tlam hpb.2))

/-- Helper: `FTerm.tmSubst1` typing on general `(S, F)` (no `CtxWF` required). -/
theorem fterm_hasType_tmSubst1_gen {S : TySig} {F : TermSig S} {D : List Kind} {G : List (TyCon S)}
    {a b : TyCon S} {s t : FTerm S F} (hs : FTerm.HasType S F D (a :: G) s b)
    (ht : FTerm.HasType S F D G t a) :
    FTerm.HasType S F D G (FTerm.tmSubst1 s t) b := by
  cases hs with | intro ps hps => cases ht with | intro pt hpt =>
    rw [hps.1, hpt.1]; exact Exists.intro (tmSubst1 ps pt) (And.intro rfl (hasType_tmSubst1_exact hps.2 hpt.2))

/-- Helper: `FTerm.tmTySubst1` typing on general `(S, F)`. -/
theorem fterm_hasType_tmTySubst1_gen {S : TySig} {F : TermSig S} {D : List Kind} {G : List (TyCon S)}
    {k : Kind} {body tau : TyCon S} {s : FTerm S F}
    (hs : FTerm.HasType S F (k :: D) (G.map tyShift) s body) (htau : HasKind S D tau k) :
    FTerm.HasType S F D G (FTerm.tmTySubst1 s tau) (tySubst1 body tau) := by
  cases hs with | intro ps hps =>
    rw [hps.1]
    exact Exists.intro (tmTySubst1 ps tau) (And.intro rfl (lemma2_6_tmTySubst1 hps.2 htau))

/-- Helper: lifting an existential-continuation body under a `PFSReplacement`. -/
theorem pfsRepl_apply_letBody {D D' : List Kind} {G G' : List (TyCon ipc2TySig)}
    (d : PFSReplacement ipc2PFSSig D D' G G') {phi rho : TyCon ipc2TySig} {t : IPC2Term}
    (hkp : HasKind ipc2TySig D phi (.arrow .star .star))
    (ht : IPC2HasType (.star :: D) (.tapp (tyShift phi) (.tvar 0) :: G.map tyShift) t (tyShift rho)) :
    let hty0 : HasKind ipc2TySig (.star :: D) (.tapp (tyShift phi) (.tvar 0)) .star :=
      HasKind.tapp (hasKind_tyShift hkp) (HasKind.tvar rfl)
    IPC2HasType (.star :: D') (.tapp (tyShift (tySubst d.omega phi)) (.tvar 0) :: G'.map tyShift)
      (((d.liftTy .star).liftTm hty0).apply t) (tyShift (tySubst d.omega rho)) /\
    d.apply (FTerm.tlam .star (FTerm.lam (.tapp (tyShift phi) (.tvar 0)) t)) =
      FTerm.tlam .star (FTerm.lam (.tapp (tyShift (tySubst d.omega phi)) (.tvar 0))
        (((d.liftTy .star).liftTm hty0).apply t)) := by
  intro hty0
  have hta := ((d.liftTy .star).liftTm hty0).apply_hasType ht
  change IPC2HasType (.star :: D') (tySubst (upTySubst d.omega) (.tapp (tyShift phi) (.tvar 0)) :: G'.map tyShift)
    (((d.liftTy .star).liftTm hty0).apply t) (tySubst (upTySubst d.omega) (tyShift rho)) at hta
  simp only [tySubst, upTySubst, tySubst_up_tyShift] at hta
  refine And.intro hta ?_
  rw [d.apply_tlam, (d.liftTy .star).apply_lam hty0]
  have hty_eq : tySubst (d.liftTy .star).omega (.tapp (tyShift phi) (.tvar 0)) =
      .tapp (tyShift (tySubst d.omega phi)) (.tvar 0) := by
    simp only [PFSReplacement.liftTy, tySubst, upTySubst, tySubst_up_tyShift]
  exact congrArg (FTerm.tlam .star) (congrArg (fun x => FTerm.lam x _) hty_eq)

/-- Packaged 21-rule non-`let`-permutation `IPC2` PFS rewrite rule set (Section 7 / Appendix B). -/
def ipc2CoreRules : PFSRewriteRules ipc2PFSSig where
  mem := IPC2CoreMem
  lhs_typed {D G tau l r} h := by
    let hl {a b s} (ha : HasKind ipc2TySig D a .star) (hs : IPC2HasType D (a :: G) s b) := fterm_hasType_lam_gen ha hs
    cases h with
    | appBeta hks hkt hs ht => exact hasType_ipc2App hks hkt (hl hks hs) ht
    | @tappBeta sig tau _ hks hkt hs =>
        have hlam : HasKind ipc2TySig D (.tlam .star sig) (.arrow .star .star) := HasKind.tlam hks
        exact fterm_hasType_conv_gen (hasType_ipc2TApp hlam hkt (fterm_hasType_tlam_gen
          (fterm_hasType_conv_gen hs (tyConv_tapp_tlam_var0 .star sig)
            (HasKind.tapp (hasKind_tyShift hlam) (HasKind.tvar rfl)))))
          (RedStar.single (Or.inl (TyBeta.beta .star sig tau))) (hasKind_tySubst1 hks hkt)
    | pr1Pair hks hkt hs ht => exact hasType_ipc2Pr1 hks hkt (hasType_ipc2Pair hks hkt hs ht)
    | pr2Pair hks hkt hs ht => exact hasType_ipc2Pr2 hks hkt (hasType_ipc2Pair hks hkt hs ht)
    | caseIn1 hks hkt hkr hu hs ht =>
        exact hasType_ipc2Case hks hkt hkr (hasType_ipc2In1 hks hkt hu) (hl hks hs) (hl hkt ht)
    | caseIn2 hks hkt hkr hu hs ht =>
        exact hasType_ipc2Case hks hkt hkr (hasType_ipc2In2 hks hkt hu) (hl hks hs) (hl hkt ht)
    | letExt hkp hkt hkr hs ht =>
        exact hasType_ipc2Let hkp hkr (hasType_ipc2Ext hkp hkt hs)
          (fterm_hasType_tlam_gen (fterm_hasType_lam_gen (HasKind.tapp (hasKind_tyShift hkp) (HasKind.tvar rfl)) ht))
    | epsEps hkt hs => exact hasType_ipc2Eps hkt (hasType_ipc2Eps hasKind_ipc2Bot hs)
    | pr1Eps hks hkt hs => exact hasType_ipc2Pr1 hks hkt (hasType_ipc2Eps (hasKind_ipc2And hks hkt) hs)
    | pr2Eps hks hkt hs => exact hasType_ipc2Pr2 hks hkt (hasType_ipc2Eps (hasKind_ipc2And hks hkt) hs)
    | appEps hks hkt hs ht => exact hasType_ipc2App hks hkt (hasType_ipc2Eps (HasKind.tarr hks hkt) hs) ht
    | tappEps hkp hkt hs =>
        exact hasType_ipc2TApp hkp hkt
          (hasType_ipc2Eps (HasKind.tforall (HasKind.tapp (hasKind_tyShift hkp) (HasKind.tvar rfl))) hs)
    | caseEps hks hkt hkr hu hs ht =>
        exact hasType_ipc2Case hks hkt hkr (hasType_ipc2Eps (hasKind_ipc2Or hks hkt) hu) (hl hks hs) (hl hkt ht)
    | letEps hkp hkr hs ht =>
        exact hasType_ipc2Let hkp hkr (hasType_ipc2Eps (hasKind_ipc2Ex hkp) hs)
          (fterm_hasType_tlam_gen (fterm_hasType_lam_gen (HasKind.tapp (hasKind_tyShift hkp) (HasKind.tvar rfl)) ht))
    | epsCase hks hkt hkr hu hs ht =>
        exact hasType_ipc2Eps hkr (hasType_ipc2Case hks hkt hasKind_ipc2Bot hu (hl hks hs) (hl hkt ht))
    | appCase hks hkt hkr hkp hu hs ht hv =>
        exact hasType_ipc2App hkr hkp (hasType_ipc2Case hks hkt (HasKind.tarr hkr hkp) hu (hl hks hs) (hl hkt ht)) hv
    | tappCase hks hkt hkp hkpi hu hs ht =>
        exact hasType_ipc2TApp hkp hkpi (hasType_ipc2Case hks hkt
          (HasKind.tforall (HasKind.tapp (hasKind_tyShift hkp) (HasKind.tvar rfl))) hu (hl hks hs) (hl hkt ht))
    | pr1Case hks hkt hkr hkp hu hs ht =>
        exact hasType_ipc2Pr1 hkr hkp (hasType_ipc2Case hks hkt (hasKind_ipc2And hkr hkp) hu (hl hks hs) (hl hkt ht))
    | pr2Case hks hkt hkr hkp hu hs ht =>
        exact hasType_ipc2Pr2 hkr hkp (hasType_ipc2Case hks hkt (hasKind_ipc2And hkr hkp) hu (hl hks hs) (hl hkt ht))
    | caseCase hks hkt hkr hkp hkx hu hs ht hv hw =>
        exact hasType_ipc2Case hkr hkp hkx (hasType_ipc2Case hks hkt (hasKind_ipc2Or hkr hkp) hu (hl hks hs)
          (hl hkt ht)) (hl hkr hv) (hl hkp hw)
    | letCase hks hkt hkp hkr hu hs ht hv =>
        exact hasType_ipc2Let hkp hkr (hasType_ipc2Case hks hkt (hasKind_ipc2Ex hkp) hu (hl hks hs) (hl hkt ht)) hv
  rhs_typed {D G tau l r} h := by
    let hl {a b s} (ha : HasKind ipc2TySig D a .star) (hs : IPC2HasType D (a :: G) s b) := fterm_hasType_lam_gen ha hs
    cases h with
    | appBeta _ _ hs ht => exact fterm_hasType_tmSubst1_gen hs ht
    | tappBeta _ hkt hs => exact fterm_hasType_tmTySubst1_gen hs hkt
    | pr1Pair _ _ hs _ => exact hs
    | pr2Pair _ _ _ ht => exact ht
    | caseIn1 _ _ _ hu hs _ => exact fterm_hasType_tmSubst1_gen hs hu
    | caseIn2 _ _ _ hu _ ht => exact fterm_hasType_tmSubst1_gen ht hu
    | @letExt _ tau _ _ _ _ hkt _ hs ht =>
        have .intro pt hpt := ht; have .intro ps hps := hs; rw [hpt.1, hps.1]
        have h1 := lemma2_6_tmTySubst hpt.2 (sigma := consTy tau TyCon.tvar) (fun i k hg => by
          cases i with | zero => cases Option.some.inj hg; exact hkt | succ j => exact HasKind.tvar hg)
        have hsh : forall x : TyCon ipc2TySig, tySubst (consTy tau TyCon.tvar) (tyShift x) = x :=
          fun x => tySubst1_tyShift x tau
        have hmap : List.map (tySubst (consTy tau TyCon.tvar)) (List.map tyShift G) = G := by
          rw [List.map_map, show Function.comp (tySubst (consTy tau TyCon.tvar)) tyShift = id by
            funext x; exact hsh x, List.map_id]
        simp only [List.map_cons, tySubst, consTy, hsh, hmap] at h1
        exact Exists.intro (tmSubst1 (tmTySubst1 pt tau) ps) (And.intro rfl (hasType_tmSubst1_exact h1 hps.2))
    | epsEps hkt hs => exact hasType_ipc2Eps hkt hs
    | pr1Eps hks _ hs => exact hasType_ipc2Eps hks hs
    | pr2Eps _ hkt hs => exact hasType_ipc2Eps hkt hs
    | appEps _ hkt hs _ => exact hasType_ipc2Eps hkt hs
    | tappEps hkp hkt hs => exact hasType_ipc2Eps (HasKind.tapp hkp hkt) hs
    | caseEps _ _ hkr hu _ _ => exact hasType_ipc2Eps hkr hu
    | letEps _ hkr hs _ => exact hasType_ipc2Eps hkr hs
    | epsCase hks hkt hkr hu hs ht =>
        exact hasType_ipc2Case hks hkt hkr hu (hl hks (hasType_ipc2Eps hkr hs)) (hl hkt (hasType_ipc2Eps hkr ht))
    | appCase hks hkt hkr hkp hu hs ht hv =>
        exact hasType_ipc2Case hks hkt hkp hu (hl hks (hasType_ipc2App hkr hkp hs (hasType_ftermTmShift hv)))
          (hl hkt (hasType_ipc2App hkr hkp ht (hasType_ftermTmShift hv)))
    | tappCase hks hkt hkp hkpi hu hs ht =>
        exact hasType_ipc2Case hks hkt (HasKind.tapp hkp hkpi) hu (hl hks (hasType_ipc2TApp hkp hkpi hs))
          (hl hkt (hasType_ipc2TApp hkp hkpi ht))
    | pr1Case hks hkt hkr hkp hu hs ht =>
        exact hasType_ipc2Case hks hkt hkr hu (hl hks (hasType_ipc2Pr1 hkr hkp hs))
          (hl hkt (hasType_ipc2Pr1 hkr hkp ht))
    | pr2Case hks hkt hkr hkp hu hs ht =>
        exact hasType_ipc2Case hks hkt hkp hu (hl hks (hasType_ipc2Pr2 hkr hkp hs))
          (hl hkt (hasType_ipc2Pr2 hkr hkp ht))
    | caseCase hks hkt hkr hkp hkx hu hs ht hv hw =>
        let hsh {a b u0} (h0 : IPC2HasType D G u0 b) : IPC2HasType D (a :: G) (ftermTmShift u0) b :=
          hasType_ftermTmShift h0
        exact hasType_ipc2Case hks hkt hkx hu
          (hl hks (hasType_ipc2Case hkr hkp hkx hs (hsh (hl hkr hv)) (hsh (hl hkp hw))))
          (hl hkt (hasType_ipc2Case hkr hkp hkx ht (hsh (hl hkr hv)) (hsh (hl hkp hw))))
    | letCase hks hkt hkp hkr hu hs ht hv =>
        exact hasType_ipc2Case hks hkt hkr hu (hl hks (hasType_ipc2Let hkp hkr hs (hasType_ftermTmShift hv)))
          (hl hkt (hasType_ipc2Let hkp hkr ht (hasType_ftermTmShift hv)))
  closed_repl {D D' G G' tau l r} h d := by
    let hk {t k} (h0 : HasKind ipc2TySig D t k) := hasKind_tySubst h0 d.omega_kind
    let ha {t s} (h0 : IPC2HasType D G s t) := d.apply_hasType h0
    let hl {a t s} (hka : HasKind ipc2TySig D a .star) (h0 : IPC2HasType D (a :: G) s t) :=
      (d.liftTm hka).apply_hasType h0
    have hk_up : forall i k, ctxGet (.star :: D) i = some k ->
        HasKind ipc2TySig (.star :: D') (upTySubst d.omega i) k := fun i k hg => by
      cases i with | zero => exact HasKind.tvar hg | succ j => exact hasKind_tyShift (d.omega_kind j k hg)
    cases h with
    | appBeta hks hkt hs ht =>
        simp only [ipc2App, mkFApps, mkFTApps, d.apply_app, d.apply_tapp, d.apply_lam hks, d.apply_tmSubst1 hks]
        exact .appBeta (hk hks) (hk hkt) (hl hks hs) (ha ht)
    | tappBeta hks hkt hs =>
        simp only [ipc2TApp, mkFApps, mkFTApps, d.apply_app, d.apply_tapp, d.apply_tlam,
          d.apply_tmTySubst1 .star, tySubst, tySubst_tySubst1]
        exact .tappBeta (hasKind_tySubst hks hk_up) (hk hkt) ((d.liftTy .star).apply_hasType hs)
    | pr1Pair hks hkt hs ht =>
        simp only [ipc2Pr1, ipc2Pair, mkFApps, mkFTApps, d.apply_app, d.apply_tapp]
        exact .pr1Pair (hk hks) (hk hkt) (ha hs) (ha ht)
    | pr2Pair hks hkt hs ht =>
        simp only [ipc2Pr2, ipc2Pair, mkFApps, mkFTApps, d.apply_app, d.apply_tapp]
        exact .pr2Pair (hk hks) (hk hkt) (ha hs) (ha ht)
    | caseIn1 hks hkt hkr hu hs ht =>
        simp only [ipc2Case, ipc2In1, mkFApps, mkFTApps, d.apply_app, d.apply_tapp,
          d.apply_lam hks, d.apply_lam hkt, d.apply_tmSubst1 hks]
        exact .caseIn1 (hk hks) (hk hkt) (hk hkr) (ha hu) (hl hks hs) (hl hkt ht)
    | caseIn2 hks hkt hkr hu hs ht =>
        simp only [ipc2Case, ipc2In2, mkFApps, mkFTApps, d.apply_app, d.apply_tapp,
          d.apply_lam hks, d.apply_lam hkt, d.apply_tmSubst1 hkt]
        exact .caseIn2 (hk hks) (hk hkt) (hk hkr) (ha hu) (hl hks hs) (hl hkt ht)
    | @letExt phi _ _ _ _ hkp hkt hkr hs ht =>
        have hty0 : HasKind ipc2TySig (.star :: D) (.tapp (tyShift phi) (.tvar 0)) .star :=
          HasKind.tapp (hasKind_tyShift hkp) (HasKind.tvar rfl)
        have hlb := pfsRepl_apply_letBody d hkp ht
        simp only [ipc2Let, ipc2Ext, mkFApps, mkFTApps, d.apply_app, d.apply_tapp,
          pfsRepl_apply_tmSubst1_tmTySubst1 d hty0, hlb.2]
        exact .letExt (hk hkp) (hk hkt) (hk hkr) (ha hs) hlb.1
    | epsEps hkt hs =>
        simp only [ipc2Eps, ipc2Bot, mkFApps, mkFTApps, d.apply_app, d.apply_tapp, tySubst]
        exact .epsEps (hk hkt) (ha hs)
    | pr1Eps hks hkt hs =>
        simp only [ipc2Pr1, ipc2Eps, ipc2And, mkFApps, mkFTApps, d.apply_app, d.apply_tapp, tySubst]
        exact .pr1Eps (hk hks) (hk hkt) (ha hs)
    | pr2Eps hks hkt hs =>
        simp only [ipc2Pr2, ipc2Eps, ipc2And, mkFApps, mkFTApps, d.apply_app, d.apply_tapp, tySubst]
        exact .pr2Eps (hk hks) (hk hkt) (ha hs)
    | appEps hks hkt hs ht =>
        simp only [ipc2App, ipc2Eps, mkFApps, mkFTApps, d.apply_app, d.apply_tapp, tySubst]
        exact .appEps (hk hks) (hk hkt) (ha hs) (ha ht)
    | tappEps hkp hkt hs =>
        simp only [ipc2TApp, ipc2Eps, mkFApps, mkFTApps, d.apply_app, d.apply_tapp, tySubst, tySubst_ipc2ForallAppTy]
        exact .tappEps (hk hkp) (hk hkt) (ha hs)
    | caseEps hks hkt hkr hu hs ht =>
        simp only [ipc2Case, ipc2Eps, ipc2Or, mkFApps, mkFTApps, d.apply_app, d.apply_tapp,
          d.apply_lam hks, d.apply_lam hkt, tySubst]
        exact .caseEps (hk hks) (hk hkt) (hk hkr) (ha hu) (hl hks hs) (hl hkt ht)
    | letEps hkp hkr hs ht =>
        have hlb := pfsRepl_apply_letBody d hkp ht
        simp only [ipc2Let, ipc2Eps, ipc2Ex, mkFApps, mkFTApps, d.apply_app, d.apply_tapp, hlb.2]
        exact .letEps (hk hkp) (hk hkr) (ha hs) hlb.1
    | epsCase hks hkt hkr hu hs ht =>
        simp only [ipc2Eps, ipc2Case, ipc2Bot, mkFApps, mkFTApps, d.apply_app, d.apply_tapp, d.apply_lam hks,
          d.apply_lam hkt, (d.liftTm hks).apply_app, (d.liftTm hks).apply_tapp, (d.liftTm hkt).apply_app,
          (d.liftTm hkt).apply_tapp, tySubst]
        exact .epsCase (hk hks) (hk hkt) (hk hkr) (ha hu) (hl hks hs) (hl hkt ht)
    | appCase hks hkt hkr hkp hu hs ht hv =>
        simp only [ipc2App, ipc2Case, mkFApps, mkFTApps, d.apply_app, d.apply_tapp, d.apply_lam hks, d.apply_lam hkt,
          (d.liftTm hks).apply_app, (d.liftTm hks).apply_tapp, (d.liftTm hkt).apply_app, (d.liftTm hkt).apply_tapp,
          pfsRepl_apply_liftTm_ftermTmShift d hks, pfsRepl_apply_liftTm_ftermTmShift d hkt, tySubst]
        exact .appCase (hk hks) (hk hkt) (hk hkr) (hk hkp) (ha hu) (hl hks hs) (hl hkt ht) (ha hv)
    | tappCase hks hkt hkp hkpi hu hs ht =>
        simp only [ipc2TApp, ipc2Case, mkFApps, mkFTApps, d.apply_app, d.apply_tapp, d.apply_lam hks, d.apply_lam hkt,
          (d.liftTm hks).apply_app, (d.liftTm hks).apply_tapp, (d.liftTm hkt).apply_app, (d.liftTm hkt).apply_tapp,
          tySubst, tySubst_ipc2ForallAppTy]
        have hs' := hl hks hs; rw [tySubst_ipc2ForallAppTy] at hs'
        have ht' := hl hkt ht; rw [tySubst_ipc2ForallAppTy] at ht'
        exact .tappCase (hk hks) (hk hkt) (hk hkp) (hk hkpi) (ha hu) hs' ht'
    | pr1Case hks hkt hkr hkp hu hs ht =>
        simp only [ipc2Pr1, ipc2Case, ipc2And, mkFApps, mkFTApps, d.apply_app, d.apply_tapp, d.apply_lam hks,
          d.apply_lam hkt, (d.liftTm hks).apply_app, (d.liftTm hks).apply_tapp, (d.liftTm hkt).apply_app,
          (d.liftTm hkt).apply_tapp, tySubst]
        exact .pr1Case (hk hks) (hk hkt) (hk hkr) (hk hkp) (ha hu) (hl hks hs) (hl hkt ht)
    | pr2Case hks hkt hkr hkp hu hs ht =>
        simp only [ipc2Pr2, ipc2Case, ipc2And, mkFApps, mkFTApps, d.apply_app, d.apply_tapp, d.apply_lam hks,
          d.apply_lam hkt, (d.liftTm hks).apply_app, (d.liftTm hks).apply_tapp, (d.liftTm hkt).apply_app,
          (d.liftTm hkt).apply_tapp, tySubst]
        exact .pr2Case (hk hks) (hk hkt) (hk hkr) (hk hkp) (ha hu) (hl hks hs) (hl hkt ht)
    | caseCase hks hkt hkr hkp hkx hu hs ht hv hw =>
        simp only [ipc2Case, ipc2Or, mkFApps, mkFTApps, d.apply_app, d.apply_tapp, d.apply_lam hks, d.apply_lam hkt,
          d.apply_lam hkr, d.apply_lam hkp, (d.liftTm hks).apply_app, (d.liftTm hks).apply_tapp,
          (d.liftTm hkt).apply_app, (d.liftTm hkt).apply_tapp, pfsRepl_apply_liftTm_ftermTmShift d hks,
          pfsRepl_apply_liftTm_ftermTmShift d hkt, tySubst]
        exact .caseCase (hk hks) (hk hkt) (hk hkr) (hk hkp) (hk hkx) (ha hu) (hl hks hs) (hl hkt ht) (hl hkr hv)
          (hl hkp hw)
    | letCase hks hkt hkp hkr hu hs ht hv =>
        simp only [ipc2Let, ipc2Case, ipc2Ex, mkFApps, mkFTApps, d.apply_app, d.apply_tapp, d.apply_lam hks,
          d.apply_lam hkt, (d.liftTm hks).apply_app, (d.liftTm hks).apply_tapp, (d.liftTm hkt).apply_app,
          (d.liftTm hkt).apply_tapp, pfsRepl_apply_liftTm_ftermTmShift d hks,
          pfsRepl_apply_liftTm_ftermTmShift d hkt, tySubst]
        have hv' := ha hv; rw [tySubst_ipc2LetContTy] at hv'
        exact .letCase (hk hks) (hk hkt) (hk hkp) (hk hkr) (ha hu) (hl hks hs) (hl hkt ht) hv'

/-- The 21-rule non-`let`-permutation `IPC2` Polymorphic Functional System (Section 7). -/
def ipc2CorePFS : PFS where
  tySig := ipc2TySig
  symSig := ipc2PFSSig
  rules := ipc2CoreRules

/-- **All 7 `let`-Permutation `IPC2` Rewrite Rules (Appendix B):** The existential permutation
rules `f(let(s, Lambda a. lam x. t), ...) -> let(s, Lambda a. lam x. f(t, ...))`, including the
nested existential rule `let(let)` (rule `(*)`). -/
inductive IPC2LetPermMem : List Kind -> List (TyCon ipc2TySig) -> TyCon ipc2TySig ->
    IPC2Term -> IPC2Term -> Prop where
  -- LetPerm 1: `eps_tau(let_{phi, bot}(s, Lambda a. lam x. t)) -> let_{phi, tau}(s, Lambda a. lam x. eps_tau(t))`.
  | epsLet {D G phi tau s t} : HasKind ipc2TySig D phi (.arrow .star .star) -> HasKind ipc2TySig D tau .star ->
      IPC2HasType D G s (ipc2Ex phi) ->
      IPC2HasType (.star :: D) (.tapp (tyShift phi) (.tvar 0) :: G.map tyShift) t ipc2Bot ->
      IPC2LetPermMem D G tau
        (ipc2Eps tau (ipc2Let phi ipc2Bot s (FTerm.tlam .star (FTerm.lam (.tapp (tyShift phi) (.tvar 0)) t))))
        (ipc2Let phi tau s (FTerm.tlam .star (FTerm.lam (.tapp (tyShift phi) (.tvar 0)) (ipc2Eps (tyShift tau) t))))
  -- LetPerm 2: `@_{tau, rho}(let_{phi, tau->rho}(s, Lambda a. lam x. t), u) -> ...`.
  | appLet {D G phi tau rho s t u} : HasKind ipc2TySig D phi (.arrow .star .star) ->
      HasKind ipc2TySig D tau .star -> HasKind ipc2TySig D rho .star -> IPC2HasType D G s (ipc2Ex phi) ->
      IPC2HasType (.star :: D) (.tapp (tyShift phi) (.tvar 0) :: G.map tyShift) t (.tarr (tyShift tau) (tyShift rho)) ->
      IPC2HasType D G u tau ->
      IPC2LetPermMem D G rho
        (ipc2App tau rho (ipc2Let phi (.tarr tau rho) s
          (FTerm.tlam .star (FTerm.lam (.tapp (tyShift phi) (.tvar 0)) t))) u)
        (ipc2Let phi rho s (FTerm.tlam .star (FTerm.lam (.tapp (tyShift phi) (.tvar 0))
          (ipc2App (tyShift tau) (tyShift rho) t (ftermTmShift (ftermTmTyShift u))))))
  -- LetPerm 3: `tapp_{psi, rho}(let_{phi, forall b. psi b}(s, Lambda a. lam x. t)) -> ...`.
  | tappLet {D G phi psi rho s t} : HasKind ipc2TySig D phi (.arrow .star .star) ->
      HasKind ipc2TySig D psi (.arrow .star .star) -> HasKind ipc2TySig D rho .star -> IPC2HasType D G s (ipc2Ex phi) ->
      IPC2HasType (.star :: D) (.tapp (tyShift phi) (.tvar 0) :: G.map tyShift) t (ipc2ForallAppTy (tyShift psi)) ->
      IPC2LetPermMem D G (.tapp psi rho)
        (ipc2TApp psi rho (ipc2Let phi (ipc2ForallAppTy psi) s
          (FTerm.tlam .star (FTerm.lam (.tapp (tyShift phi) (.tvar 0)) t))))
        (ipc2Let phi (.tapp psi rho) s (FTerm.tlam .star (FTerm.lam (.tapp (tyShift phi) (.tvar 0))
          (ipc2TApp (tyShift psi) (tyShift rho) t))))
  -- LetPerm 4: `pr1_{tau, rho}(let_{phi, and tau rho}(s, Lambda a. lam x. t)) -> ...`.
  | pr1Let {D G phi tau rho s t} : HasKind ipc2TySig D phi (.arrow .star .star) -> HasKind ipc2TySig D tau .star ->
      HasKind ipc2TySig D rho .star -> IPC2HasType D G s (ipc2Ex phi) ->
      IPC2HasType (.star :: D) (.tapp (tyShift phi) (.tvar 0) :: G.map tyShift) t
        (ipc2And (tyShift tau) (tyShift rho)) ->
      IPC2LetPermMem D G tau
        (ipc2Pr1 tau rho (ipc2Let phi (ipc2And tau rho) s
          (FTerm.tlam .star (FTerm.lam (.tapp (tyShift phi) (.tvar 0)) t))))
        (ipc2Let phi tau s (FTerm.tlam .star (FTerm.lam (.tapp (tyShift phi) (.tvar 0))
          (ipc2Pr1 (tyShift tau) (tyShift rho) t))))
  -- LetPerm 5: `pr2_{tau, rho}(let_{phi, and tau rho}(s, Lambda a. lam x. t)) -> ...`.
  | pr2Let {D G phi tau rho s t} : HasKind ipc2TySig D phi (.arrow .star .star) -> HasKind ipc2TySig D tau .star ->
      HasKind ipc2TySig D rho .star -> IPC2HasType D G s (ipc2Ex phi) ->
      IPC2HasType (.star :: D) (.tapp (tyShift phi) (.tvar 0) :: G.map tyShift) t
        (ipc2And (tyShift tau) (tyShift rho)) ->
      IPC2LetPermMem D G rho
        (ipc2Pr2 tau rho (ipc2Let phi (ipc2And tau rho) s
          (FTerm.tlam .star (FTerm.lam (.tapp (tyShift phi) (.tvar 0)) t))))
        (ipc2Let phi rho s (FTerm.tlam .star (FTerm.lam (.tapp (tyShift phi) (.tvar 0))
          (ipc2Pr2 (tyShift tau) (tyShift rho) t))))
  -- LetPerm 6: `case_{tau, rho, pi}(let_{phi, or tau rho}(s, Lambda a. lam x. t), lam z. u, lam y. v) -> ...`.
  | caseLet {D G phi tau rho pi s t u v} : HasKind ipc2TySig D phi (.arrow .star .star) ->
      HasKind ipc2TySig D tau .star -> HasKind ipc2TySig D rho .star -> HasKind ipc2TySig D pi .star ->
      IPC2HasType D G s (ipc2Ex phi) ->
      IPC2HasType (.star :: D) (.tapp (tyShift phi) (.tvar 0) :: G.map tyShift) t
        (ipc2Or (tyShift tau) (tyShift rho)) ->
      IPC2HasType D (tau :: G) u pi -> IPC2HasType D (rho :: G) v pi ->
      IPC2LetPermMem D G pi
        (ipc2Case tau rho pi (ipc2Let phi (ipc2Or tau rho) s
          (FTerm.tlam .star (FTerm.lam (.tapp (tyShift phi) (.tvar 0)) t))) (FTerm.lam tau u) (FTerm.lam rho v))
        (ipc2Let phi pi s (FTerm.tlam .star (FTerm.lam (.tapp (tyShift phi) (.tvar 0))
          (ipc2Case (tyShift tau) (tyShift rho) (tyShift pi) t
            (ftermTmShift (ftermTmTyShift (FTerm.lam tau u)))
            (ftermTmShift (ftermTmTyShift (FTerm.lam rho v)))))))
  -- LetPerm 7 (Rule `(*)`): `let_{psi, rho}(let_{phi, ex psi}(s, Lambda a. lam x. t), u) -> ...`.
  | letLet {D G phi psi rho s t u} : HasKind ipc2TySig D phi (.arrow .star .star) ->
      HasKind ipc2TySig D psi (.arrow .star .star) -> HasKind ipc2TySig D rho .star -> IPC2HasType D G s (ipc2Ex phi) ->
      IPC2HasType (.star :: D) (.tapp (tyShift phi) (.tvar 0) :: G.map tyShift) t (ipc2Ex (tyShift psi)) ->
      IPC2HasType D G u (ipc2LetContTy psi rho) ->
      IPC2LetPermMem D G rho
        (ipc2Let psi rho (ipc2Let phi (ipc2Ex psi) s
          (FTerm.tlam .star (FTerm.lam (.tapp (tyShift phi) (.tvar 0)) t))) u)
        (ipc2Let phi rho s (FTerm.tlam .star (FTerm.lam (.tapp (tyShift phi) (.tvar 0))
          (ipc2Let (tyShift psi) (tyShift rho) t (ftermTmShift (ftermTmTyShift u))))))

/-! ## Section 2: Church Encodings, Repaired Safe Interpretation `ipc2J`, and Lemma B.1 -/

/-- Church product type `a x b = forall (p : *). (a -> b -> p) -> p` in `ITy`. -/
def iProd (a b : ITy) : ITy :=
  .tforall .star (.tarr (.tarr (tyShift a) (.tarr (tyShift b) (.tvar 0))) (.tvar 0))

/-- Closed type-level Church product constructor `lam a b. a x b` of kind `* => * => *`. -/
def ipc2ProdITy : ITy :=
  .tlam .star (.tlam .star (iProd (.tvar 1) (.tvar 0)))

/-- Closed kinding proof `[] |- ipc2ProdITy : * => * => *`. -/
theorem ipc2ProdITy_kind : HasKind interpSig [] ipc2ProdITy (.arrow .star (.arrow .star .star)) :=
  HasKind.tlam (HasKind.tlam (HasKind.tforall (HasKind.tarr
    (HasKind.tarr (HasKind.tvar rfl) (HasKind.tarr (HasKind.tvar rfl) (HasKind.tvar rfl)))
    (HasKind.tvar rfl))))

/-- Kinding proof for `iProd a b`. -/
theorem hasKind_iProd {D : List Kind} {a b : ITy}
    (ha : HasKind interpSig D a .star) (hb : HasKind interpSig D b .star) :
    HasKind interpSig D (iProd a b) .star :=
  HasKind.tforall (HasKind.tarr (HasKind.tarr (hasKind_tyShift ha) (HasKind.tarr (hasKind_tyShift hb)
    (HasKind.tvar rfl))) (HasKind.tvar rfl))

/-- Helper: `tySubst (consTy b TyCon.tvar) (tyShift a) = a`. -/
theorem tySubst_consTy_tyShift {S : TySig} (a b : TyCon S) :
    tySubst (consTy b TyCon.tvar) (tyShift a) = a := tySubst1_tyShift a b

/-- Helper: `tySubst (upTySubst (consTy b TyCon.tvar)) (tyShift (tyShift a)) = tyShift a`. -/
theorem tySubst_up_consTy_tyShift2 {S : TySig} (a b : TyCon S) :
    tySubst (upTySubst (consTy b TyCon.tvar)) (tyShift (tyShift a)) = tyShift a := by
  rw [tySubst_up_tyShift, tySubst_consTy_tyShift]

/-- Two-step type beta-conversion `.tapp (.tapp ipc2ProdITy a) b =_beta iProd a b`. -/
theorem tyConv_ipc2Prod (a b : ITy) : TyConv interpSig (.tapp (.tapp ipc2ProdITy a) b) (iProd a b) := by
  let body1 : ITy := .tforall .star (.tarr (.tarr (tyShift (tyShift a)) (.tarr (.tvar 1) (.tvar 0))) (.tvar 0))
  have h1 : TyBeta interpSig (.tapp ipc2ProdITy a) (.tlam .star body1) := by
    have hb := TyBeta.beta (S := interpSig) .star
      (.tlam .star (.tforall .star (.tarr (.tarr (.tvar 2) (.tarr (.tvar 1) (.tvar 0))) (.tvar 0)))) a
    simp only [tySubst1, tySubst, upTySubst, consTy] at hb; exact hb
  have h2 : TyBeta interpSig (.tapp (.tlam .star body1) b) (iProd a b) := by
    have hb := TyBeta.beta (S := interpSig) .star body1 b
    simp only [body1, tySubst1, tySubst, upTySubst, consTy, tySubst_up_consTy_tyShift2] at hb; exact hb
  exact RedStar.head (Or.inl (TyBeta.tappL h1)) (RedStar.single (Or.inl h2))

/-- Church existential type `Sigma phi = forall (p : *). (forall g. phi g -> p) -> p` in `ITy`. -/
def iSigma (phi : ITy) : ITy :=
  .tforall .star (.tarr (.tforall .star (.tarr (.tapp (tyShift (tyShift phi)) (.tvar 0)) (.tvar 1))) (.tvar 0))

/-- Closed type-level Church existential constructor `lam (a : * => *). Sigma a`. -/
def ipc2ExITy : ITy :=
  .tlam (.arrow .star .star) (iSigma (.tvar 0))

/-- Closed kinding proof `[] |- ipc2ExITy : (* => *) => *`. -/
theorem ipc2ExITy_kind : HasKind interpSig [] ipc2ExITy (.arrow (.arrow .star .star) .star) :=
  HasKind.tlam (HasKind.tforall (HasKind.tarr (HasKind.tforall
    (HasKind.tarr (HasKind.tapp (HasKind.tvar rfl) (HasKind.tvar rfl)) (HasKind.tvar rfl)))
    (HasKind.tvar rfl)))

/-- Kinding proof for `iSigma phi`. -/
theorem hasKind_iSigma {D : List Kind} {phi : ITy} (hp : HasKind interpSig D phi (.arrow .star .star)) :
    HasKind interpSig D (iSigma phi) .star :=
  HasKind.tforall (HasKind.tarr (HasKind.tforall (HasKind.tarr
    (HasKind.tapp (hasKind_tyShift (hasKind_tyShift hp)) (HasKind.tvar rfl)) (HasKind.tvar rfl)))
    (HasKind.tvar rfl))

/-- One-step type beta-conversion `.tapp ipc2ExITy phi =_beta iSigma phi`. -/
theorem tyConv_ipc2Ex (phi : ITy) : TyConv interpSig (.tapp ipc2ExITy phi) (iSigma phi) := by
  have hb := TyBeta.beta (S := interpSig) (.arrow .star .star)
    (.tforall .star (.tarr (.tforall .star (.tarr (.tapp (.tvar 2) (.tvar 0)) (.tvar 1))) (.tvar 0))) phi
  simp only [tySubst1, tySubst, upTySubst, consTy] at hb
  exact RedStar.single (Or.inl hb)

/-- Type constructor interpretation `TM` for `IPC2` (Section 7): `bot |-> nat`,
`and, or |-> lam a b. a x b`, `ex |-> lam a. Sigma a`. -/
def ipc2TM : TyConMap ipc2TySig where
  mapSym
    | .bot => ITy.nat
    | .or => ipc2ProdITy
    | .and => ipc2ProdITy
    | .ex => ipc2ExITy
  mapSym_kind
    | .bot => HasKind.tconst (S := interpSig) .nat
    | .or => ipc2ProdITy_kind
    | .and => ipc2ProdITy_kind
    | .ex => ipc2ExITy_kind

/-- Preterm Church pair `<s, t>_{a, b} = Lambda p. lam k : a -> b -> p. k s t`. -/
def mkPair (a b : ITy) (s t : IPreterm) : IPreterm :=
  .tlam .star (.lam (.tarr (tyShift a) (.tarr (tyShift b) (.tvar 0)))
    (.app (.app (.var 0) (tmShift (tmTyShift s))) (tmShift (tmTyShift t))))

/-- Preterm Church first projection `pi1_{a, b}(x) = x * a . (lam u:a. lam v:b. u)`. -/
def mkPi1 (a b : ITy) (x : IPreterm) : IPreterm :=
  .app (.tapp x a) (.lam a (.lam b (.var 1)))

/-- Preterm Church second projection `pi2_{a, b}(x) = x * b . (lam u:a. lam v:b. v)`. -/
def mkPi2 (a b : ITy) (x : IPreterm) : IPreterm :=
  .app (.tapp x b) (.lam a (.lam b (.var 0)))

/-- Preterm Church existential pack `[tau, s]_{Sigma phi} = Lambda p. lam k. k * tau . s`. -/
def mkPack (phi tau : ITy) (s : IPreterm) : IPreterm :=
  .tlam .star (.lam (.tforall .star (.tarr (.tapp (tyShift (tyShift phi)) (.tvar 0)) (.tvar 1)))
    (.app (.tapp (.var 0) (tyShift tau)) (tmShift (tmTyShift s))))

/-- Preterm eta-expanded continuation `Lambda g. lam z : phi g. y * g . z` used in `J(let)`. -/
def mkEtaFun (phi : ITy) (y : IPreterm) : IPreterm :=
  .tlam .star (.lam (.tapp (tyShift phi) (.tvar 0)) (.app (.tapp (tmShift (tmTyShift y)) (.tvar 0)) (.var 0)))

/-- Preterm Church existential unpack `let_rho x be [g, z] in y * g . z = x * rho . mkEtaFun phi y`. -/
def mkUnpack (phi rho : ITy) (x y : IPreterm) : IPreterm :=
  .app (.tapp x rho) (mkEtaFun phi y)

/-- Quotient Church pair `<s, t>_{a, b}`. -/
def iPair (a b : ITy) (s t : ITerm) : ITerm :=
  FTerm.tlam .star (FTerm.lam (.tarr (tyShift a) (.tarr (tyShift b) (.tvar 0)))
    (FTerm.app (FTerm.app (FTerm.var 0) (ftermTmShift (ftermTmTyShift s))) (ftermTmShift (ftermTmTyShift t))))

/-- Quotient Church first projection `pi1_{a, b}(x)`. -/
def iPi1 (a b : ITy) (x : ITerm) : ITerm :=
  FTerm.app (FTerm.tapp x a) (FTerm.lam a (FTerm.lam b (FTerm.var 1)))

/-- Quotient Church second projection `pi2_{a, b}(x)`. -/
def iPi2 (a b : ITy) (x : ITerm) : ITerm :=
  FTerm.app (FTerm.tapp x b) (FTerm.lam a (FTerm.lam b (FTerm.var 0)))

/-- Quotient Church existential pack `[tau, s]_{Sigma phi}`. -/
def iPack (phi tau : ITy) (s : ITerm) : ITerm :=
  FTerm.tlam .star (FTerm.lam (.tforall .star (.tarr (.tapp (tyShift (tyShift phi)) (.tvar 0)) (.tvar 1)))
    (FTerm.app (FTerm.tapp (FTerm.var 0) (tyShift tau)) (ftermTmShift (ftermTmTyShift s))))

/-- Quotient eta-expanded existential continuation `Lambda g. lam z : phi g. y * g . z`. -/
def iEtaFun (phi : ITy) (y : ITerm) : ITerm :=
  FTerm.tlam .star (FTerm.lam (.tapp (tyShift phi) (.tvar 0))
    (FTerm.app (FTerm.tapp (ftermTmShift (ftermTmTyShift y)) (.tvar 0)) (FTerm.var 0)))

/-- Quotient Church existential unpack `x * rho . (iEtaFun phi y)`. -/
def iUnpack (phi rho : ITy) (x y : ITerm) : ITerm :=
  FTerm.app (FTerm.tapp x rho) (iEtaFun phi y)

/-- Helper: `ftermTmShift` on `FTerm.mk p` equals `FTerm.mk (tmShift p)`. -/
theorem ftermTmShift_mk {S : TySig} {F : TermSig S} (p : Preterm S F) :
    ftermTmShift (FTerm.mk p) = FTerm.mk (tmShift p) := rfl

/-- Helper: `ftermTmTyShift` on `FTerm.mk p` equals `FTerm.mk (tmTyShift p)`. -/
theorem ftermTmTyShift_mk {S : TySig} {F : TermSig S} (p : Preterm S F) :
    ftermTmTyShift (FTerm.mk p) = FTerm.mk (tmTyShift p) := by
  have h := tmTySubst_tmTyRename (S := S) (F := F) TyCon.tvar (fun i => i + 1) p
  rw [tmTySubst_var] at h; exact congrArg FTerm.mk h.symm

/-- Helper: `tmTySubst (consTy a TyCon.tvar) (tmShift (tmTyShift p)) = tmShift p`. -/
theorem tmTySubst_consTy_tmShift_tmTyShift {S : TySig} {F : TermSig S} (p : Preterm S F) (a : TyCon S) :
    tmTySubst (consTy a TyCon.tvar) (tmShift (tmTyShift p)) = tmShift p := by
  unfold tmShift; rw [tmTySubst_tmRename]; exact congrArg (tmRename _) (tmTySubst1_tmTyShift p a)

/-- Helper: `tmSubst (consTm u Preterm.var) (tmShift p) = p`. -/
theorem tmSubst_consTm_tmShift {S : TySig} {F : TermSig S} (p u : Preterm S F) :
    tmSubst (consTm u Preterm.var) (tmShift p) = p := tmSubst1_tmShift p u

/-- Helper: definitional unfolding of `FTerm.tmSubst1` on `FTerm.mk`. -/
theorem fterm_tmSubst1_mk {S : TySig} {F : TermSig S} (p q : Preterm S F) :
    FTerm.tmSubst1 (FTerm.mk p) (FTerm.mk q) = FTerm.mk (tmSubst1 p q) := rfl

/-- Helper: definitional unfolding of `FTerm.tmTySubst1` on `FTerm.mk`. -/
theorem fterm_tmTySubst1_mk {S : TySig} {F : TermSig S} (p : Preterm S F) (ty : TyCon S) :
    FTerm.tmTySubst1 (FTerm.mk p) ty = FTerm.mk (tmTySubst1 p ty) := rfl

/-- **Lemma B.1(1, Pair Eliminator):** `<s, t>_{a, b} * r . k ~>* k . s . t`. -/
theorem lemmaB_1_pair_app (a b r : ITy) (s t k : ITerm) :
    IStepStar (FTerm.app (FTerm.tapp (iPair a b s t) r) k) (FTerm.app (FTerm.app k s) t) := by
  induction s using Quotient.ind with | _ ps =>
    induction t using Quotient.ind with | _ pt =>
      induction k using Quotient.ind with | _ pk =>
        change IStepStar (FTerm.app (FTerm.tapp (iPair a b (FTerm.mk ps) (FTerm.mk pt)) r) (FTerm.mk pk))
          (FTerm.app (FTerm.app (FTerm.mk pk) (FTerm.mk ps)) (FTerm.mk pt))
        simp only [iPair, ftermTmTyShift_mk, ftermTmShift_mk]
        have h1 := istepStar_appL (FTerm.mk pk)
          (RedStar.single (istep_betaTy .star (FTerm.mk (.lam (.tarr (tyShift a) (.tarr (tyShift b) (.tvar 0)))
            (.app (.app (.var 0) (tmShift (tmTyShift ps))) (tmShift (tmTyShift pt))))) r))
        rw [fterm_tmTySubst1_mk] at h1
        simp only [tmTySubst1, tmTySubst, tySubst, consTy, tySubst_consTy_tyShift,
          tmTySubst_consTy_tmShift_tmTyShift] at h1
        have h2 := RedStar.single (istep_betaTm (.tarr a (.tarr b r))
          (FTerm.mk (.app (.app (.var 0) (tmShift ps)) (tmShift pt))) (FTerm.mk pk))
        rw [fterm_tmSubst1_mk] at h2; simp only [tmSubst1, tmSubst, consTm, tmSubst_consTm_tmShift] at h2
        exact RedStar.trans h1 h2

/-- **Lemma B.1(1a) (Czajka & Kop 2019, Appendix B):** `pi1_{a, b}(<s, t>_{a, b}) ~>* s`. -/
theorem lemmaB_1_pi1_pair (a b : ITy) (s t : ITerm) : IStepStar (iPi1 a b (iPair a b s t)) s := by
  induction s using Quotient.ind with | _ ps => induction t using Quotient.ind with | _ pt =>
    have h1 := lemmaB_1_pair_app a b a (FTerm.mk ps) (FTerm.mk pt) (FTerm.lam a (FTerm.lam b (FTerm.var 1)))
    have h2 := istepStar_appL (FTerm.mk pt) (RedStar.single (istep_betaTm a (FTerm.mk (.lam b (.var 1))) (FTerm.mk ps)))
    rw [fterm_tmSubst1_mk] at h2; simp only [tmSubst1, tmSubst, upTmSubst, consTm] at h2
    have h3 := RedStar.single (istep_betaTm b (FTerm.mk (tmShift ps)) (FTerm.mk pt))
    rw [fterm_tmSubst1_mk] at h3; simp only [tmSubst1, tmSubst_consTm_tmShift] at h3
    exact RedStar.trans h1 (RedStar.trans h2 h3)

/-- **Lemma B.1(1b) (Czajka & Kop 2019, Appendix B):** `pi2_{a, b}(<s, t>_{a, b}) ~>* t`. -/
theorem lemmaB_1_pi2_pair (a b : ITy) (s t : ITerm) : IStepStar (iPi2 a b (iPair a b s t)) t := by
  induction s using Quotient.ind with | _ ps => induction t using Quotient.ind with | _ pt =>
    have h1 := lemmaB_1_pair_app a b b (FTerm.mk ps) (FTerm.mk pt) (FTerm.lam a (FTerm.lam b (FTerm.var 0)))
    have h2 := istepStar_appL (FTerm.mk pt) (RedStar.single (istep_betaTm a (FTerm.mk (.lam b (.var 0))) (FTerm.mk ps)))
    rw [fterm_tmSubst1_mk] at h2; simp only [tmSubst1, tmSubst, upTmSubst] at h2
    have h3 := RedStar.single (istep_betaTm b (FTerm.mk (.var 0)) (FTerm.mk pt))
    rw [fterm_tmSubst1_mk] at h3; simp only [tmSubst1, tmSubst, consTm] at h3
    exact RedStar.trans h1 (RedStar.trans h2 h3)

/-- **Lemma B.1(2, Raw Pack Unpacking):** `[tau, s]_{Sigma phi} * rho . k ~>* k * tau . s`. -/
theorem lemmaB_1_pack_app (phi tau rho : ITy) (s k : ITerm) :
    IStepStar (FTerm.app (FTerm.tapp (iPack phi tau s) rho) k) (FTerm.app (FTerm.tapp k tau) s) := by
  induction s using Quotient.ind with | _ ps => induction k using Quotient.ind with | _ pk =>
    change IStepStar (FTerm.app (FTerm.tapp (iPack phi tau (FTerm.mk ps)) rho) (FTerm.mk pk))
      (FTerm.app (FTerm.tapp (FTerm.mk pk) tau) (FTerm.mk ps))
    simp only [iPack, ftermTmTyShift_mk, ftermTmShift_mk]
    have h1 := istepStar_appL (FTerm.mk pk) (RedStar.single (istep_betaTy .star
      (FTerm.mk (.lam (.tforall .star (.tarr (.tapp (tyShift (tyShift phi)) (.tvar 0)) (.tvar 1)))
        (.app (.tapp (.var 0) (tyShift tau)) (tmShift (tmTyShift ps))))) rho))
    rw [fterm_tmTySubst1_mk] at h1
    simp only [tmTySubst1, tmTySubst, tySubst, upTySubst, consTy,
      tySubst_up_consTy_tyShift2, tySubst_consTy_tyShift, tmTySubst_consTy_tmShift_tmTyShift] at h1
    have h2 := RedStar.single (istep_betaTm (.tforall .star (.tarr (.tapp (tyShift phi) (.tvar 0)) (tyShift rho)))
      (FTerm.mk (.app (.tapp (.var 0) tau) (tmShift ps))) (FTerm.mk pk))
    rw [fterm_tmSubst1_mk] at h2
    simp only [tmSubst1, tmSubst, consTm, tmSubst_consTm_tmShift] at h2
    exact RedStar.trans h1 h2

/-- Beta-reduction law for `iEtaFun`: `(iEtaFun phi y) * tau . s ~>* y * tau . s`. -/
theorem istepStar_iEtaFun_app (phi tau : ITy) (y s : ITerm) :
    IStepStar (FTerm.app (FTerm.tapp (iEtaFun phi y) tau) s) (FTerm.app (FTerm.tapp y tau) s) := by
  induction y using Quotient.ind with | _ py => induction s using Quotient.ind with | _ ps =>
    change IStepStar (FTerm.app (FTerm.tapp (iEtaFun phi (FTerm.mk py)) tau) (FTerm.mk ps))
      (FTerm.app (FTerm.tapp (FTerm.mk py) tau) (FTerm.mk ps))
    simp only [iEtaFun, ftermTmTyShift_mk, ftermTmShift_mk]
    have h1 := istepStar_appL (FTerm.mk ps) (RedStar.single (istep_betaTy .star
      (FTerm.mk (.lam (.tapp (tyShift phi) (.tvar 0))
        (.app (.tapp (tmShift (tmTyShift py)) (.tvar 0)) (.var 0)))) tau))
    rw [fterm_tmTySubst1_mk] at h1
    simp only [tmTySubst1, tmTySubst, tySubst, consTy, tySubst_consTy_tyShift,
      tmTySubst_consTy_tmShift_tmTyShift] at h1
    have h2 := RedStar.single (istep_betaTm (.tapp phi tau)
      (FTerm.mk (.app (.tapp (tmShift py) tau) (.var 0))) (FTerm.mk ps))
    rw [fterm_tmSubst1_mk] at h2
    simp only [tmSubst1, tmSubst, consTm, tmSubst_consTm_tmShift] at h2
    exact RedStar.trans h1 h2

/-- **Lemma B.1(2, Full Unpacking, Czajka & Kop 2019, Appendix B):**
`iUnpack phi rho (iPack phi tau s) y ~>* y * tau . s`. -/
theorem lemmaB_1_unpack_pack (phi tau rho : ITy) (s y : ITerm) :
    IStepStar (iUnpack phi rho (iPack phi tau s) y) (FTerm.app (FTerm.tapp y tau) s) :=
  RedStar.trans (lemmaB_1_pack_app phi tau rho s (iEtaFun phi y)) (istepStar_iEtaFun_app phi tau y s)

/-- Distribution of `iPi1` over `ITerm.binOp` at `.tapp (.tapp ipc2ProdITy a) b`. -/
theorem istepStar_iPi1_binOp (op : BinOp) (a b : ITy) (x y : ITerm) :
    IStepStar (iPi1 a b (ITerm.binOp op (.tapp (.tapp ipc2ProdITy a) b) x y))
      (ITerm.binOp op a (iPi1 a b x) (iPi1 a b y)) := by
  unfold iPi1
  rw [iterm_binOp_tyConv op (tyConv_ipc2Prod a b)]
  have h1 := istepStar_binOp_tapp op .star (.tarr (.tarr (tyShift a) (.tarr (tyShift b) (.tvar 0))) (.tvar 0)) a x y
  simp only [tySubst1, tySubst, consTy, tySubst_consTy_tyShift] at h1
  exact RedStar.trans (istepStar_appL _ h1) (istepStar_binOp_app op (.tarr a (.tarr b a)) a _ _ _)

/-- Distribution of `iPi2` over `ITerm.binOp` at `.tapp (.tapp ipc2ProdITy a) b`. -/
theorem istepStar_iPi2_binOp (op : BinOp) (a b : ITy) (x y : ITerm) :
    IStepStar (iPi2 a b (ITerm.binOp op (.tapp (.tapp ipc2ProdITy a) b) x y))
      (ITerm.binOp op b (iPi2 a b x) (iPi2 a b y)) := by
  unfold iPi2
  rw [iterm_binOp_tyConv op (tyConv_ipc2Prod a b)]
  have h1 := istepStar_binOp_tapp op .star (.tarr (.tarr (tyShift a) (.tarr (tyShift b) (.tvar 0))) (.tvar 0)) b x y
  simp only [tySubst1, tySubst, consTy, tySubst_consTy_tyShift] at h1
  exact RedStar.trans (istepStar_appL _ h1) (istepStar_binOp_app op (.tarr a (.tarr b b)) b _ _ _)

/-- Distribution of `iPi1` over `ITerm.lift` at `.tapp (.tapp ipc2ProdITy a) b`. -/
theorem istepStar_iPi1_lift (a b : ITy) (n : ITerm) :
    IStepStar (iPi1 a b (ITerm.lift (.tapp (.tapp ipc2ProdITy a) b) n)) (ITerm.lift a n) := by
  unfold iPi1
  rw [iterm_lift_tyConv (tyConv_ipc2Prod a b)]
  have h1 := istepStar_lift_tapp .star (.tarr (.tarr (tyShift a) (.tarr (tyShift b) (.tvar 0))) (.tvar 0)) a n
  simp only [tySubst1, tySubst, consTy, tySubst_consTy_tyShift] at h1
  exact RedStar.trans (istepStar_appL _ h1) (istepStar_lift_app (.tarr a (.tarr b a)) a n _)

/-- Distribution of `iPi2` over `ITerm.lift` at `.tapp (.tapp ipc2ProdITy a) b`. -/
theorem istepStar_iPi2_lift (a b : ITy) (n : ITerm) :
    IStepStar (iPi2 a b (ITerm.lift (.tapp (.tapp ipc2ProdITy a) b) n)) (ITerm.lift b n) := by
  unfold iPi2
  rw [iterm_lift_tyConv (tyConv_ipc2Prod a b)]
  have h1 := istepStar_lift_tapp .star (.tarr (.tarr (tyShift a) (.tarr (tyShift b) (.tvar 0))) (.tvar 0)) b n
  simp only [tySubst1, tySubst, consTy, tySubst_consTy_tyShift] at h1
  exact RedStar.trans (istepStar_appL _ h1) (istepStar_lift_app (.tarr a (.tarr b b)) b n _)

/-- Distribution of `iUnpack` over `ITerm.binOp` at `.tapp ipc2ExITy phi`. -/
theorem istepStar_iUnpack_binOp (op : BinOp) (phi rho : ITy) (x1 x2 y : ITerm) :
    IStepStar (iUnpack phi rho (ITerm.binOp op (.tapp ipc2ExITy phi) x1 x2) y)
      (ITerm.binOp op rho (iUnpack phi rho x1 y) (iUnpack phi rho x2 y)) := by
  unfold iUnpack
  rw [iterm_binOp_tyConv op (tyConv_ipc2Ex phi)]
  have h1 := istepStar_binOp_tapp op .star
    (.tarr (.tforall .star (.tarr (.tapp (tyShift (tyShift phi)) (.tvar 0)) (.tvar 1))) (.tvar 0)) rho x1 x2
  simp only [tySubst1, tySubst, upTySubst, consTy, tySubst_up_consTy_tyShift2] at h1
  exact RedStar.trans (istepStar_appL _ h1)
    (istepStar_binOp_app op (.tforall .star (.tarr (.tapp (tyShift phi) (.tvar 0)) (tyShift rho))) rho _ _ _)

/-- Distribution of `iUnpack` over `ITerm.lift` at `.tapp ipc2ExITy phi`. -/
theorem istepStar_iUnpack_lift (phi rho : ITy) (n y : ITerm) :
    IStepStar (iUnpack phi rho (ITerm.lift (.tapp ipc2ExITy phi) n) y) (ITerm.lift rho n) := by
  unfold iUnpack
  rw [iterm_lift_tyConv (tyConv_ipc2Ex phi)]
  have h1 := istepStar_lift_tapp .star
    (.tarr (.tforall .star (.tarr (.tapp (tyShift (tyShift phi)) (.tvar 0)) (.tvar 1))) (.tvar 0)) rho n
  simp only [tySubst1, tySubst, upTySubst, consTy, tySubst_up_consTy_tyShift2] at h1
  exact RedStar.trans (istepStar_appL _ h1)
    (istepStar_lift_app (.tforall .star (.tarr (.tapp (tyShift phi) (.tvar 0)) (tyShift rho))) rho n _)

/-- Interpretation body for `eps`: `lift_a(2 * x + 1)`. -/
def ipc2J_epsBody : IPreterm :=
  mkLift (.tvar 0) (mkBinOp .plus ITy.nat (mkBinOp .mult ITy.nat (mkNat 2) (.var 0)) (mkNat 1))

/-- Repaired interpretation body for `@` (using `flatten_a(y)` for `y : a`):
`lift_b(2) * (x . y) + lift_b(flatten_a(y) + flatten_{a->b}(x) * flatten_a(y) + 1)`. -/
def ipc2J_appBody : IPreterm :=
  let a := TyCon.tvar (S := interpSig) 1
  let b := TyCon.tvar (S := interpSig) 0
  mkBinOp .plus b (mkBinOp .mult b (mkLift b (mkNat 2)) (.app (.var 1) (.var 0)))
    (mkLift b (mkBinOp .plus ITy.nat
      (mkBinOp .plus ITy.nat (mkFlatten a (.var 0))
        (mkBinOp .mult ITy.nat (mkFlatten (.tarr a b) (.var 1)) (mkFlatten a (.var 0)))) (mkNat 1)))

/-- Interpretation body for `tapp`: `lift_{a b}(2) * (x * b) + lift_{a b}(1)`. -/
def ipc2J_tappBody : IPreterm :=
  let ab := TyCon.tapp (.tvar 1) (.tvar 0)
  mkBinOp .plus ab (mkBinOp .mult ab (mkLift ab (mkNat 2)) (.tapp (.var 0) (.tvar 0))) (mkLift ab (mkNat 1))

/-- Repaired interpretation body for `ext` (using `lift_{Sigma a}(flatten_{a b}(x))`):
`[b, x]_{Sigma a} + lift_{Sigma a}(flatten_{a b}(x))`. -/
def ipc2J_extBody : IPreterm :=
  let exA := TyCon.tapp ipc2ExITy (.tvar 1)
  mkBinOp .plus exA (mkPack (.tvar 1) (.tvar 0) (.var 0))
    (mkLift exA (mkFlatten (.tapp (.tvar 1) (.tvar 0)) (.var 0)))

/-- Interpretation body for `pair`: `<x, y>_{a, b} + lift_{a x b}(flatten_a(x) + flatten_b(y))`. -/
def ipc2J_pairBody : IPreterm :=
  let prodAB := TyCon.tapp (.tapp ipc2ProdITy (.tvar 1)) (.tvar 0)
  mkBinOp .plus prodAB (mkPair (.tvar 1) (.tvar 0) (.var 1) (.var 0))
    (mkLift prodAB (mkBinOp .plus ITy.nat (mkFlatten (.tvar 1) (.var 1)) (mkFlatten (.tvar 0) (.var 0))))

/-- Interpretation body for `pr1`: `lift_a(2) * pi1_{a, b}(x) + lift_a(1)`. -/
def ipc2J_pr1Body : IPreterm :=
  mkBinOp .plus (.tvar 1) (mkBinOp .mult (.tvar 1) (mkLift (.tvar 1) (mkNat 2))
    (mkPi1 (.tvar 1) (.tvar 0) (.var 0))) (mkLift (.tvar 1) (mkNat 1))

/-- Interpretation body for `pr2`: `lift_b(2) * pi2_{a, b}(x) + lift_b(1)`. -/
def ipc2J_pr2Body : IPreterm :=
  mkBinOp .plus (.tvar 0) (mkBinOp .mult (.tvar 0) (mkLift (.tvar 0) (mkNat 2))
    (mkPi2 (.tvar 1) (.tvar 0) (.var 0))) (mkLift (.tvar 0) (mkNat 1))

/-- Interpretation body for `in1`: `<x, lift_b(1)>_{a, b} + lift_{a x b}(flatten_a(x))`. -/
def ipc2J_in1Body : IPreterm :=
  let prodAB := TyCon.tapp (.tapp ipc2ProdITy (.tvar 1)) (.tvar 0)
  mkBinOp .plus prodAB (mkPair (.tvar 1) (.tvar 0) (.var 0) (mkLift (.tvar 0) (mkNat 1)))
    (mkLift prodAB (mkFlatten (.tvar 1) (.var 0)))

/-- Interpretation body for `in2`: `<lift_a(1), x>_{a, b} + lift_{a x b}(flatten_b(x))`. -/
def ipc2J_in2Body : IPreterm :=
  let prodAB := TyCon.tapp (.tapp ipc2ProdITy (.tvar 1)) (.tvar 0)
  mkBinOp .plus prodAB (mkPair (.tvar 1) (.tvar 0) (mkLift (.tvar 1) (mkNat 1)) (.var 0))
    (mkLift prodAB (mkFlatten (.tvar 0) (.var 0)))

/-- Interpretation body for `let`:
`lift_b(1) + lift_b(2) * (let_b x be [g, z] in y g z) + lift_b(flatten(x) + 1) * (y * nat . lift(0))`. -/
def ipc2J_letBody : IPreterm :=
  let a := TyCon.tvar (S := interpSig) 1
  let b := TyCon.tvar (S := interpSig) 0
  let exA := TyCon.tapp ipc2ExITy a
  mkBinOp .plus b
    (mkBinOp .plus b (mkLift b (mkNat 1))
      (mkBinOp .mult b (mkLift b (mkNat 2)) (mkUnpack a b (.var 1) (.var 0))))
    (mkBinOp .mult b (mkLift b (mkBinOp .plus ITy.nat (mkFlatten exA (.var 1)) (mkNat 1)))
      (.app (.tapp (.var 0) ITy.nat) (mkLift (.tapp a ITy.nat) (mkNat 0))))

/-- Interpretation body for `case`:
`lift_g(2) + lift_g(3 * flatten(x)) + lift_g(flatten(x) + 1) * (y . pi1(x) + z . pi2(x))`. -/
def ipc2J_caseBody : IPreterm :=
  let a := TyCon.tvar (S := interpSig) 2
  let b := TyCon.tvar (S := interpSig) 1
  let g := TyCon.tvar (S := interpSig) 0
  let prodAB := TyCon.tapp (.tapp ipc2ProdITy a) b
  mkBinOp .plus g
    (mkBinOp .plus g (mkLift g (mkNat 2))
      (mkLift g (mkBinOp .mult ITy.nat (mkNat 3) (mkFlatten prodAB (.var 2)))))
    (mkBinOp .mult g (mkLift g (mkBinOp .plus ITy.nat (mkFlatten prodAB (.var 2)) (mkNat 1)))
      (mkBinOp .plus g (.app (.var 1) (mkPi1 a b (.var 2))) (.app (.var 0) (mkPi2 a b (.var 2)))))

/-- Helper: `lift_sigma(w + 1) >= lift_sigma(1)` for any well-typed `w : nat` (for Lemma 5.11(4)). -/
theorem ige_lift_plus1_ge_lift1 {D : List Kind} {G : List ITy} {sigma : ITy} {w : IPreterm}
    (hks : HasKind interpSig D sigma .star)
    (hw : HasType interpSig interpTermSig D G w ITy.nat) :
    IGe D G sigma (FTerm.mk (mkLift sigma (mkBinOp .plus ITy.nat w (mkNat 1))))
      (FTerm.mk (mkLift sigma (mkNat 1))) :=
  lemma4_22_lift_mono hks
    (lemma6_5_plus_ge (Exists.intro w (And.intro rfl hw)) (fterm_hasType_natLit 1)).2

/-- Helper: `mkPair a b s t` has type `.tapp (.tapp ipc2ProdITy a) b`. -/
theorem hasType_mkPair {D : List Kind} {G : List ITy} {a b : ITy} {s t : IPreterm}
    (ha : HasKind interpSig D a .star) (hb : HasKind interpSig D b .star)
    (hs : HasType interpSig interpTermSig D G s a)
    (ht : HasType interpSig interpTermSig D G t b) :
    HasType interpSig interpTermSig D G (mkPair a b s t) (.tapp (.tapp ipc2ProdITy a) b) := by
  have hk_arr : HasKind interpSig (.star :: D) (.tarr (tyShift a) (.tarr (tyShift b) (.tvar 0))) .star :=
    HasKind.tarr (hasKind_tyShift ha) (HasKind.tarr (hasKind_tyShift hb) (HasKind.tvar rfl))
  have hp : HasType interpSig interpTermSig D G (mkPair a b s t) (iProd a b) :=
    HasType.tlam (HasType.lam hk_arr (HasType.app (HasType.app (HasType.var rfl hk_arr)
      (hasType_tmShift (hasType_tmTyShift hs))) (hasType_tmShift (hasType_tmTyShift ht))))
  exact HasType.conv hp (Conv.symm (tyConv_ipc2Prod a b))
    (HasKind.tapp (HasKind.tapp (hasKind_of_nil ipc2ProdITy_kind) ha) hb)

/-- Helper: `mkPi1 a b x` has type `a`. -/
theorem hasType_mkPi1 {D : List Kind} {G : List ITy} {a b : ITy} {x : IPreterm}
    (ha : HasKind interpSig D a .star) (hb : HasKind interpSig D b .star)
    (hx : HasType interpSig interpTermSig D G x (.tapp (.tapp ipc2ProdITy a) b)) :
    HasType interpSig interpTermSig D G (mkPi1 a b x) a := by
  have hx' := HasType.conv hx (tyConv_ipc2Prod a b) (hasKind_iProd ha hb)
  have ht := HasType.tapp hx' ha
  simp only [tySubst1, tySubst, consTy, tySubst_consTy_tyShift] at ht
  exact HasType.app ht (HasType.lam ha (HasType.lam hb (HasType.var rfl ha)))

/-- Helper: `mkPi2 a b x` has type `b`. -/
theorem hasType_mkPi2 {D : List Kind} {G : List ITy} {a b : ITy} {x : IPreterm}
    (ha : HasKind interpSig D a .star) (hb : HasKind interpSig D b .star)
    (hx : HasType interpSig interpTermSig D G x (.tapp (.tapp ipc2ProdITy a) b)) :
    HasType interpSig interpTermSig D G (mkPi2 a b x) b := by
  have hx' := HasType.conv hx (tyConv_ipc2Prod a b) (hasKind_iProd ha hb)
  have ht := HasType.tapp hx' hb
  simp only [tySubst1, tySubst, consTy, tySubst_consTy_tyShift] at ht
  exact HasType.app ht (HasType.lam ha (HasType.lam hb (HasType.var rfl hb)))

/-- Helper: `mkPack phi tau s` has type `.tapp ipc2ExITy phi`. -/
theorem hasType_mkPack {D : List Kind} {G : List ITy} {phi tau : ITy} {s : IPreterm}
    (hp : HasKind interpSig D phi (.arrow .star .star)) (ht : HasKind interpSig D tau .star)
    (hs : HasType interpSig interpTermSig D G s (.tapp phi tau)) :
    HasType interpSig interpTermSig D G (mkPack phi tau s) (.tapp ipc2ExITy phi) := by
  have hk_k : HasKind interpSig (.star :: D)
      (.tforall .star (.tarr (.tapp (tyShift (tyShift phi)) (.tvar 0)) (.tvar 1))) .star :=
    HasKind.tforall (HasKind.tarr (HasKind.tapp (hasKind_tyShift (hasKind_tyShift hp)) (HasKind.tvar rfl))
      (HasKind.tvar rfl))
  have hv0 : HasType interpSig interpTermSig (.star :: D)
      (.tforall .star (.tarr (.tapp (tyShift (tyShift phi)) (.tvar 0)) (.tvar 1)) :: G.map tyShift)
      (.var 0) (.tforall .star (.tarr (.tapp (tyShift (tyShift phi)) (.tvar 0)) (.tvar 1))) :=
    HasType.var rfl hk_k
  have htapp := HasType.tapp hv0 (hasKind_tyShift ht)
  have hshP : tySubst (consTy (tyShift tau) TyCon.tvar) (tyShift (tyShift phi)) = tyShift phi :=
    tySubst_consTy_tyShift (tyShift phi) (tyShift tau)
  simp only [tySubst1, tySubst, consTy, hshP] at htapp
  have hbody : HasType interpSig interpTermSig D G (mkPack phi tau s) (iSigma phi) :=
    HasType.tlam (HasType.lam hk_k (HasType.app htapp (hasType_tmShift (hasType_tmTyShift hs))))
  exact HasType.conv hbody (Conv.symm (tyConv_ipc2Ex phi))
    (HasKind.tapp (hasKind_of_nil ipc2ExITy_kind) hp)

/-- Helper: substituting `.tvar 0` after shifting under a binder recovers `tyShift t`. -/
theorem tySubst_consTy_var0_upRen_tyShift {S : TySig} (t : TyCon S) :
    tySubst (consTy (.tvar 0) TyCon.tvar) (tyRename (upRen (fun i => i + 1)) (tyShift t)) = tyShift t := by
  unfold tyShift; rw [tyRename_comp, tySubst_tyRename]
  have h : (fun i => consTy (S := S) (.tvar 0) TyCon.tvar (upRen (fun j => j + 1) (i + 1))) =
      (fun i => .tvar (i + 1)) := by funext i; rfl
  rw [h]
  have h2 := tySubst_tyRename (S := S) TyCon.tvar (fun i => i + 1) t
  rw [tySubst_var] at h2; exact h2.symm

/-- Helper: `mkEtaFun phi y` has type `forall g. phi g -> rho`. -/
theorem hasType_mkEtaFun {D : List Kind} {G : List ITy} {phi rho : ITy} {y : IPreterm}
    (hp : HasKind interpSig D phi (.arrow .star .star))
    (hy : HasType interpSig interpTermSig D G y
      (.tforall .star (.tarr (.tapp (tyShift phi) (.tvar 0)) (tyShift rho)))) :
    HasType interpSig interpTermSig D G (mkEtaFun phi y)
      (.tforall .star (.tarr (.tapp (tyShift phi) (.tvar 0)) (tyShift rho))) := by
  have hk_a : HasKind interpSig (.star :: D) (.tapp (tyShift phi) (.tvar 0)) .star :=
    HasKind.tapp (hasKind_tyShift hp) (HasKind.tvar rfl)
  have hta := HasType.tapp (hasType_tmShift (hasType_tmTyShift hy) (sigma := .tapp (tyShift phi) (.tvar 0)))
    (HasKind.tvar (S := interpSig) (Delta := .star :: D) (i := 0) (k := .star) rfl)
  have hty_sub : tySubst1 (.tarr (.tapp (tyRename (upRen (fun i => i + 1)) (tyShift phi)) (.tvar 0))
      (tyRename (upRen (fun i => i + 1)) (tyShift rho))) (.tvar 0) =
      .tarr (.tapp (tyShift phi) (.tvar 0)) (tyShift rho) := by
    simp only [tySubst1, tySubst, consTy, tySubst_consTy_var0_upRen_tyShift]
  change HasType interpSig interpTermSig (.star :: D) (.tapp (tyShift phi) (.tvar 0) :: G.map tyShift)
    (.tapp (tmShift (tmTyShift y)) (.tvar 0))
    (tySubst1 (.tarr (.tapp (tyRename (upRen (fun i => i + 1)) (tyShift phi)) (.tvar 0))
      (tyRename (upRen (fun i => i + 1)) (tyShift rho))) (.tvar 0)) at hta
  rw [hty_sub] at hta; exact HasType.tlam (HasType.lam hk_a (HasType.app hta (HasType.var rfl hk_a)))

/-- Helper: `mkUnpack phi rho x y` has type `rho`. -/
theorem hasType_mkUnpack {D : List Kind} {G : List ITy} {phi rho : ITy} {x y : IPreterm}
    (hp : HasKind interpSig D phi (.arrow .star .star)) (hr : HasKind interpSig D rho .star)
    (hx : HasType interpSig interpTermSig D G x (.tapp ipc2ExITy phi))
    (hy : HasType interpSig interpTermSig D G y
      (.tforall .star (.tarr (.tapp (tyShift phi) (.tvar 0)) (tyShift rho)))) :
    HasType interpSig interpTermSig D G (mkUnpack phi rho x y) rho := by
  have ht := HasType.tapp (HasType.conv hx (tyConv_ipc2Ex phi) (hasKind_iSigma hp)) hr
  simp only [tySubst1, tySubst, upTySubst, consTy, tySubst_up_consTy_tyShift2] at ht
  exact HasType.app ht (hasType_mkEtaFun hp hy)

/-- Helper: `mkPi1` preserves safety of its scrutinee (Lemma 5.11(1)). -/
theorem isSafeAt_mkPi1 {D : List Kind} {G : List ITy} {j : Nat} {a b : ITy} {x : IPreterm}
    (hwf : CtxWF interpSig D G) (ha : HasKind interpSig D a .star) (hb : HasKind interpSig D b .star)
    (hx : IsSafeAt D G j x (.tapp (.tapp ipc2ProdITy a) b)) : IsSafeAt D G j (mkPi1 a b x) a := by
  have ht := lemma5_11_tapp (isSafeAt_conv (tyConv_ipc2Prod a b)
    (HasKind.tapp (HasKind.tapp (hasKind_of_nil ipc2ProdITy_kind) ha) hb) (hasKind_iProd ha hb) hx) ha
  simp only [tySubst1, tySubst, consTy, tySubst_consTy_tyShift] at ht
  exact lemma5_11_app hwf ht (HasType.lam ha (HasType.lam hb (HasType.var rfl ha)))

/-- Helper: `mkPi2` preserves safety of its scrutinee (Lemma 5.11(1)). -/
theorem isSafeAt_mkPi2 {D : List Kind} {G : List ITy} {j : Nat} {a b : ITy} {x : IPreterm}
    (hwf : CtxWF interpSig D G) (ha : HasKind interpSig D a .star) (hb : HasKind interpSig D b .star)
    (hx : IsSafeAt D G j x (.tapp (.tapp ipc2ProdITy a) b)) : IsSafeAt D G j (mkPi2 a b x) b := by
  have ht := lemma5_11_tapp (isSafeAt_conv (tyConv_ipc2Prod a b)
    (HasKind.tapp (HasKind.tapp (hasKind_of_nil ipc2ProdITy_kind) ha) hb) (hasKind_iProd ha hb) hx) hb
  simp only [tySubst1, tySubst, consTy, tySubst_consTy_tyShift] at ht
  exact lemma5_11_app hwf ht (HasType.lam ha (HasType.lam hb (HasType.var rfl hb)))

/-- Helper: `mkUnpack` preserves safety of its existential scrutinee (Lemma 5.11(1)). -/
theorem isSafeAt_mkUnpack {D : List Kind} {G : List ITy} {j : Nat} {phi rho : ITy} {x y : IPreterm}
    (hwf : CtxWF interpSig D G) (hp : HasKind interpSig D phi (.arrow .star .star))
    (hr : HasKind interpSig D rho .star) (hx : IsSafeAt D G j x (.tapp ipc2ExITy phi))
    (hy : HasType interpSig interpTermSig D G y
      (.tforall .star (.tarr (.tapp (tyShift phi) (.tvar 0)) (tyShift rho)))) :
    IsSafeAt D G j (mkUnpack phi rho x y) rho := by
  have ht := lemma5_11_tapp (isSafeAt_conv (tyConv_ipc2Ex phi)
    (HasKind.tapp (hasKind_of_nil ipc2ExITy_kind) hp) (hasKind_iSigma hp) hx) hr
  simp only [tySubst1, tySubst, upTySubst, consTy, tySubst_up_consTy_tyShift2] at ht
  exact lemma5_11_app hwf ht (hasType_mkEtaFun hp hy)

/-- Context well-formedness step helper for building `CtxWF` in one line. -/
theorem ctxWF_cons_star {D : List Kind} {G : List ITy} {a : ITy}
    (ha : HasKind interpSig D a .star) (hG : CtxWF interpSig D G) : CtxWF interpSig D (a :: G) :=
  fun i _ hg => by cases i with | zero => cases Option.some.inj hg; exact ha | succ j => exact hG j _ hg

/-- Helper: `natLit n >= lift nat 1` for every `n >= 1`. -/
theorem ige_natLit_ge_lift1 {D : List Kind} {G : List ITy} {n : Nat} (hn : 1 <= n) :
    IGe D G ITy.nat (FTerm.mk (mkNat n)) (FTerm.mk (mkLift ITy.nat (mkNat 1))) := by
  have hkn : HasKind interpSig D ITy.nat .star := HasKind.tconst (S := interpSig) .nat
  have heq := ieq_of_istepStar_typed (D := D) (G := G) (fterm_hasType_lift hkn (fterm_hasType_natLit n))
    (fterm_hasType_natLit n) (RedStar.single (istep_liftNat (ITerm.natLit n) (Conv.refl ITy.nat)))
  exact lemma4_13_ige_trans heq.2 (lemma6_5_lift_ge_of_le hkn hn)

/-- Joint typing and safety proofs for all 11 `IPC2` interpretation bodies (Section 7 / Lemma 5.11). -/
theorem ipc2J_bodies_typed_and_safe :
    forall f : IPC2Sym,
      HasType interpSig interpTermSig (ipc2PFSSig.tyArgKinds f).reverse
        (((ipc2PFSSig.tmArgTypes f).map (interpTyCon ipc2TM)).reverse)
        (match f with
        | .appSym => ipc2J_appBody | .tappSym => ipc2J_tappBody | .epsSym => ipc2J_epsBody
        | .pairSym => ipc2J_pairBody | .pr1Sym => ipc2J_pr1Body | .pr2Sym => ipc2J_pr2Body
        | .in1Sym => ipc2J_in1Body | .in2Sym => ipc2J_in2Body | .caseSym => ipc2J_caseBody
        | .extSym => ipc2J_extBody | .letSym => ipc2J_letBody)
        (interpTyCon ipc2TM (ipc2PFSSig.retType f)) /\
      forall j, j < (ipc2PFSSig.tmArgTypes f).length ->
        IsSafeAt (ipc2PFSSig.tyArgKinds f).reverse
          (((ipc2PFSSig.tmArgTypes f).map (interpTyCon ipc2TM)).reverse) j
          (match f with
          | .appSym => ipc2J_appBody | .tappSym => ipc2J_tappBody | .epsSym => ipc2J_epsBody
          | .pairSym => ipc2J_pairBody | .pr1Sym => ipc2J_pr1Body | .pr2Sym => ipc2J_pr2Body
          | .in1Sym => ipc2J_in1Body | .in2Sym => ipc2J_in2Body | .caseSym => ipc2J_caseBody
          | .extSym => ipc2J_extBody | .letSym => ipc2J_letBody)
          (interpTyCon ipc2TM (ipc2PFSSig.retType f)) := fun f => by
  have hkn : forall D, HasKind interpSig D ITy.nat .star := fun _ => HasKind.tconst (S := interpSig) .nat
  have h2ge1 : forall D G (t : ITy), HasKind interpSig D t .star ->
      IGe D G t (FTerm.mk (mkLift t (mkNat 2))) (FTerm.mk (mkLift t (mkNat 1))) :=
    fun _ _ _ hk => lemma6_5_lift_ge_of_le hk (by omega)
  have hwf0 : forall D, CtxWF interpSig D [] := fun _ _ _ h => by cases h
  let hnat {D G} (n : Nat) : HasType interpSig interpTermSig D G (mkNat n) ITy.nat :=
    HasType.const (S := interpSig) (F := interpTermSig) (.natLit n)
  let hlft {D G t} (hk : HasKind interpSig D t .star) (n : Nat) := hasType_mkLift (Gamma := G) hk (hnat n)
  let hkpr {D a b} (ha : HasKind interpSig D a .star) (hb : HasKind interpSig D b .star) :=
    HasKind.tapp (HasKind.tapp (hasKind_of_nil ipc2ProdITy_kind) ha) hb
  cases f with
  | epsSym =>
      have hka : HasKind interpSig [.star] (.tvar 0) .star := HasKind.tvar rfl
      have hwf := ctxWF_cons_star (hkn [.star]) (hwf0 _)
      have hv0 : HasType interpSig interpTermSig [.star] [ITy.nat] (.var 0) ITy.nat := HasType.var rfl (hkn _)
      refine And.intro (hasType_mkLift hka (hasType_mkBinOp (op := .plus) (hkn _)
          (hasType_mkBinOp (op := .mult) (hkn _) (hnat 2) hv0) (hnat 1))) (fun j hj => by
        cases j with
        | zero => exact lemma5_11_lift hka (lemma5_11_plus_left hwf
            (lemma5_11_mult_right hwf (hnat 2) (ige_natLit_ge_lift1 (by omega)) (lemma5_11_var rfl)) (hnat 1))
        | succ _ => dsimp only [ipc2PFSSig, List.length] at hj; omega)
  | appSym =>
      let Ga : List ITy := [.tvar 1, .tarr (.tvar 1) (.tvar 0)]
      have hka : HasKind interpSig [.star, .star] (.tvar 1) .star := HasKind.tvar rfl
      have hkb : HasKind interpSig [.star, .star] (.tvar 0) .star := HasKind.tvar rfl
      have hwf := ctxWF_cons_star hka (ctxWF_cons_star (HasKind.tarr hka hkb) (hwf0 _))
      have hv0 : HasType interpSig interpTermSig [.star, .star] Ga (.var 0) (.tvar 1) := HasType.var rfl hka
      have hv1 : HasType interpSig interpTermSig [.star, .star] Ga (.var 1) (.tarr (.tvar 1) (.tvar 0)) :=
        HasType.var rfl (HasKind.tarr hka hkb)
      have h2 := hlft (G := Ga) hkb 2; have hL := hasType_mkBinOp (op := .mult) hkb h2 (HasType.app hv1 hv0)
      have hfl0 := hasType_mkFlatten hka hv0; have hfl1 := hasType_mkFlatten (HasKind.tarr hka hkb) hv1
      have hR := hasType_mkLift hkb (hasType_mkBinOp (op := .plus) (hkn _) (hasType_mkBinOp (op := .plus) (hkn _)
        hfl0 (hasType_mkBinOp (op := .mult) (hkn _) hfl1 hfl0)) (hnat 1))
      refine And.intro (hasType_mkBinOp (op := .plus) hkb hL hR) (fun j hj => by
        cases j with
        | zero => exact lemma5_11_plus_right hwf hL (lemma5_11_lift hkb (lemma5_11_plus_left hwf
            (lemma5_11_plus_left hwf (lemma5_11_flatten (lemma5_11_var rfl))
              (hasType_mkBinOp (op := .mult) (hkn _) hfl1 hfl0)) (hnat 1)))
        | succ k => cases k with
          | zero =>
              exact lemma5_11_plus_left hwf
                (lemma5_11_mult_right hwf h2 (h2ge1 _ _ _ hkb) (lemma5_11_app hwf (lemma5_11_var rfl) hv0)) hR
          | succ _ => dsimp only [ipc2PFSSig, List.length] at hj; omega)
  | tappSym =>
      let Dt : List Kind := [.star, .arrow .star .star]
      let Gt : List ITy := [.tforall .star (.tapp (.tvar 2) (.tvar 0))]
      have hkab : HasKind interpSig Dt (.tapp (.tvar 1) (.tvar 0)) .star :=
        HasKind.tapp (HasKind.tvar rfl) (HasKind.tvar rfl)
      have hk0 : HasKind interpSig Dt (.tforall .star (.tapp (.tvar 2) (.tvar 0))) .star :=
        HasKind.tforall (HasKind.tapp (HasKind.tvar rfl) (HasKind.tvar rfl))
      have hwf := ctxWF_cons_star hk0 (hwf0 _)
      have hv0 : HasType interpSig interpTermSig Dt Gt (.var 0) _ := HasType.var rfl hk0
      have h2 := hlft (G := Gt) hkab 2; have h1 := hlft (G := Gt) hkab 1
      have hL := hasType_mkBinOp (op := .mult) hkab h2 (HasType.tapp hv0 (HasKind.tvar rfl))
      refine And.intro (hasType_mkBinOp (op := .plus) hkab hL h1) (fun j hj => by
        cases j with
        | zero => exact lemma5_11_plus_left hwf (lemma5_11_mult_right hwf h2 (h2ge1 _ _ _ hkab)
            (lemma5_11_tapp (lemma5_11_var (ty := .tforall .star (.tapp (.tvar 2) (.tvar 0))) rfl)
              (HasKind.tvar rfl))) h1
        | succ _ => dsimp only [ipc2PFSSig, List.length] at hj; omega)
  | extSym =>
      let De : List Kind := [.star, .arrow .star .star]; let Ge : List ITy := [.tapp (.tvar 1) (.tvar 0)]
      have hka : HasKind interpSig De (.tvar 1) (.arrow .star .star) := HasKind.tvar rfl
      have hkb : HasKind interpSig De (.tvar 0) .star := HasKind.tvar rfl
      have hkab := HasKind.tapp hka hkb; have hkex := HasKind.tapp (hasKind_of_nil ipc2ExITy_kind) hka
      have hwf := ctxWF_cons_star hkab (hwf0 _)
      have hv0 : HasType interpSig interpTermSig De Ge (.var 0) _ := HasType.var rfl hkab
      have hL := hasType_mkPack hka hkb hv0; have hR := hasType_mkLift hkex (hasType_mkFlatten hkab hv0)
      refine And.intro (hasType_mkBinOp (op := .plus) hkex hL hR) (fun j hj => by
        cases j with
        | zero => exact lemma5_11_plus_right hwf hL (lemma5_11_lift hkex (lemma5_11_flatten (lemma5_11_var rfl)))
        | succ _ => dsimp only [ipc2PFSSig, List.length] at hj; omega)
  | pairSym =>
      let Dp : List Kind := [.star, .star]; let Gp : List ITy := [.tvar 0, .tvar 1]
      have hka : HasKind interpSig Dp (.tvar 1) .star := HasKind.tvar rfl
      have hkb : HasKind interpSig Dp (.tvar 0) .star := HasKind.tvar rfl
      have hkp := hkpr hka hkb; have hwf := ctxWF_cons_star hkb (ctxWF_cons_star hka (hwf0 _))
      have hv0 : HasType interpSig interpTermSig Dp Gp (.var 0) (.tvar 0) := HasType.var rfl hkb
      have hv1 : HasType interpSig interpTermSig Dp Gp (.var 1) (.tvar 1) := HasType.var rfl hka
      have hL := hasType_mkPair hka hkb hv1 hv0
      have hR := hasType_mkLift hkp (hasType_mkBinOp (op := .plus) (hkn _)
        (hasType_mkFlatten hka hv1) (hasType_mkFlatten hkb hv0))
      refine And.intro (hasType_mkBinOp (op := .plus) hkp hL hR) (fun j hj => by
        cases j with
        | zero => exact lemma5_11_plus_right hwf hL (lemma5_11_lift hkp
            (lemma5_11_plus_right hwf (hasType_mkFlatten hka hv1) (lemma5_11_flatten (lemma5_11_var rfl))))
        | succ k => cases k with
          | zero => exact lemma5_11_plus_right hwf hL (lemma5_11_lift hkp
              (lemma5_11_plus_left hwf (lemma5_11_flatten (lemma5_11_var rfl)) (hasType_mkFlatten hkb hv0)))
          | succ _ => dsimp only [ipc2PFSSig, List.length] at hj; omega)
  | pr1Sym =>
      let Dp : List Kind := [.star, .star]; let Gp : List ITy := [.tapp (.tapp ipc2ProdITy (.tvar 1)) (.tvar 0)]
      have hka : HasKind interpSig Dp (.tvar 1) .star := HasKind.tvar rfl
      have hkb : HasKind interpSig Dp (.tvar 0) .star := HasKind.tvar rfl
      have hwf := ctxWF_cons_star (hkpr hka hkb) (hwf0 _)
      have hv0 : HasType interpSig interpTermSig Dp Gp (.var 0) _ := HasType.var rfl (hkpr hka hkb)
      refine And.intro (hasType_mkBinOp (op := .plus) hka
          (hasType_mkBinOp (op := .mult) hka (hlft hka 2) (hasType_mkPi1 hka hkb hv0)) (hlft hka 1)) (fun j hj => by
        cases j with
        | zero => exact lemma5_11_plus_left hwf (lemma5_11_mult_right hwf (hlft hka 2) (h2ge1 _ _ _ hka)
            (isSafeAt_mkPi1 hwf hka hkb (lemma5_11_var rfl))) (hlft hka 1)
        | succ _ => dsimp only [ipc2PFSSig, List.length] at hj; omega)
  | pr2Sym =>
      let Dp : List Kind := [.star, .star]; let Gp : List ITy := [.tapp (.tapp ipc2ProdITy (.tvar 1)) (.tvar 0)]
      have hka : HasKind interpSig Dp (.tvar 1) .star := HasKind.tvar rfl
      have hkb : HasKind interpSig Dp (.tvar 0) .star := HasKind.tvar rfl
      have hwf := ctxWF_cons_star (hkpr hka hkb) (hwf0 _)
      have hv0 : HasType interpSig interpTermSig Dp Gp (.var 0) _ := HasType.var rfl (hkpr hka hkb)
      refine And.intro (hasType_mkBinOp (op := .plus) hkb
          (hasType_mkBinOp (op := .mult) hkb (hlft hkb 2) (hasType_mkPi2 hka hkb hv0)) (hlft hkb 1)) (fun j hj => by
        cases j with
        | zero => exact lemma5_11_plus_left hwf (lemma5_11_mult_right hwf (hlft hkb 2) (h2ge1 _ _ _ hkb)
            (isSafeAt_mkPi2 hwf hka hkb (lemma5_11_var rfl))) (hlft hkb 1)
        | succ _ => dsimp only [ipc2PFSSig, List.length] at hj; omega)
  | in1Sym =>
      let Di : List Kind := [.star, .star]; let Gi : List ITy := [.tvar 1]
      have hka : HasKind interpSig Di (.tvar 1) .star := HasKind.tvar rfl
      have hkb : HasKind interpSig Di (.tvar 0) .star := HasKind.tvar rfl
      have hkp := hkpr hka hkb; have hwf := ctxWF_cons_star hka (hwf0 _)
      have hv0 : HasType interpSig interpTermSig Di Gi (.var 0) _ := HasType.var rfl hka
      have hL := hasType_mkPair hka hkb hv0 (hlft hkb 1)
      refine And.intro (hasType_mkBinOp (op := .plus) hkp hL (hasType_mkLift hkp (hasType_mkFlatten hka hv0)))
        (fun j hj => by
          cases j with
          | zero => exact lemma5_11_plus_right hwf hL (lemma5_11_lift hkp (lemma5_11_flatten (lemma5_11_var rfl)))
          | succ _ => dsimp only [ipc2PFSSig, List.length] at hj; omega)
  | in2Sym =>
      let Di : List Kind := [.star, .star]; let Gi : List ITy := [.tvar 0]
      have hka : HasKind interpSig Di (.tvar 1) .star := HasKind.tvar rfl
      have hkb : HasKind interpSig Di (.tvar 0) .star := HasKind.tvar rfl
      have hkp := hkpr hka hkb; have hwf := ctxWF_cons_star hkb (hwf0 _)
      have hv0 : HasType interpSig interpTermSig Di Gi (.var 0) _ := HasType.var rfl hkb
      have hL := hasType_mkPair hka hkb (hlft hka 1) hv0
      refine And.intro (hasType_mkBinOp (op := .plus) hkp hL (hasType_mkLift hkp (hasType_mkFlatten hkb hv0)))
        (fun j hj => by
          cases j with
          | zero => exact lemma5_11_plus_right hwf hL (lemma5_11_lift hkp (lemma5_11_flatten (lemma5_11_var rfl)))
          | succ _ => dsimp only [ipc2PFSSig, List.length] at hj; omega)
  | caseSym =>
      let Dc : List Kind := [.star, .star, .star]
      let prodAB : ITy := .tapp (.tapp ipc2ProdITy (.tvar 2)) (.tvar 1)
      let Gc : List ITy := [.tarr (.tvar 1) (.tvar 0), .tarr (.tvar 2) (.tvar 0), prodAB]
      have hka : HasKind interpSig Dc (.tvar 2) .star := HasKind.tvar rfl
      have hkb : HasKind interpSig Dc (.tvar 1) .star := HasKind.tvar rfl
      have hkg : HasKind interpSig Dc (.tvar 0) .star := HasKind.tvar rfl
      have hkp := hkpr hka hkb
      have hwf := ctxWF_cons_star (HasKind.tarr hkb hkg)
        (ctxWF_cons_star (HasKind.tarr hka hkg) (ctxWF_cons_star hkp (hwf0 _)))
      have hv0 : HasType interpSig interpTermSig Dc Gc (.var 0) _ := HasType.var rfl (HasKind.tarr hkb hkg)
      have hv1 : HasType interpSig interpTermSig Dc Gc (.var 1) _ := HasType.var rfl (HasKind.tarr hka hkg)
      have hv2 : HasType interpSig interpTermSig Dc Gc (.var 2) _ := HasType.var rfl hkp
      have hfl := hasType_mkFlatten hkp hv2
      have hL := hasType_mkBinOp (op := .plus) hkg (hlft (G := Gc) hkg 2)
        (hasType_mkLift hkg (hasType_mkBinOp (op := .mult) (hkn _) (hnat 3) hfl))
      have hfac := hasType_mkLift hkg (hasType_mkBinOp (op := .plus) (hkn _) hfl (hnat 1))
      have hbr1 := HasType.app hv1 (hasType_mkPi1 hka hkb hv2)
      have hbr2 := HasType.app hv0 (hasType_mkPi2 hka hkb hv2)
      have hR := hasType_mkBinOp (op := .mult) hkg hfac (hasType_mkBinOp (op := .plus) hkg hbr1 hbr2)
      refine And.intro (hasType_mkBinOp (op := .plus) hkg hL hR) (fun j hj => by
        cases j with
        | zero => exact lemma5_11_plus_right hwf hL (lemma5_11_mult_right hwf hfac (ige_lift_plus1_ge_lift1 hkg hfl)
            (lemma5_11_plus_right hwf hbr1 (lemma5_11_app hwf (lemma5_11_var rfl) (hasType_mkPi2 hka hkb hv2))))
        | succ k => cases k with
          | zero => exact lemma5_11_plus_right hwf hL (lemma5_11_mult_right hwf hfac (ige_lift_plus1_ge_lift1 hkg hfl)
              (lemma5_11_plus_left hwf (lemma5_11_app hwf (lemma5_11_var rfl) (hasType_mkPi1 hka hkb hv2)) hbr2))
          | succ m => cases m with
            | zero => exact lemma5_11_plus_left hwf (lemma5_11_plus_right hwf (hlft hkg 2)
                (lemma5_11_lift hkg (lemma5_11_mult_right hwf (hnat 3) (ige_natLit_ge_lift1 (by omega))
                  (lemma5_11_flatten (lemma5_11_var rfl))))) hR
            | succ _ => dsimp only [ipc2PFSSig, List.length] at hj; omega)
  | letSym =>
      let Dl : List Kind := [.star, .arrow .star .star]; let exA : ITy := .tapp ipc2ExITy (.tvar 1)
      let contTy : ITy := .tforall .star (.tarr (.tapp (.tvar 2) (.tvar 0)) (.tvar 1))
      let Gl : List ITy := [contTy, exA]
      have hka : HasKind interpSig Dl (.tvar 1) (.arrow .star .star) := HasKind.tvar rfl
      have hkb : HasKind interpSig Dl (.tvar 0) .star := HasKind.tvar rfl
      have hkex := HasKind.tapp (hasKind_of_nil ipc2ExITy_kind) hka
      have hkct : HasKind interpSig Dl contTy .star :=
        HasKind.tforall (HasKind.tarr (HasKind.tapp (HasKind.tvar rfl) (HasKind.tvar rfl)) (HasKind.tvar rfl))
      have hwf := ctxWF_cons_star hkct (ctxWF_cons_star hkex (hwf0 _))
      have hv0 : HasType interpSig interpTermSig Dl Gl (.var 0) contTy := HasType.var rfl hkct
      have hv1 : HasType interpSig interpTermSig Dl Gl (.var 1) exA := HasType.var rfl hkex
      have hL := hasType_mkBinOp (op := .plus) hkb (hlft (G := Gl) hkb 1)
        (hasType_mkBinOp (op := .mult) hkb (hlft (G := Gl) hkb 2) (hasType_mkUnpack hka hkb hv1 hv0))
      have hfl := hasType_mkFlatten hkex hv1
      have hfac := hasType_mkLift hkb (hasType_mkBinOp (op := .plus) (hkn _) hfl (hnat 1))
      have h0a := hlft (G := Gl) (HasKind.tapp hka (hkn _)) 0
      have hR := hasType_mkBinOp (op := .mult) hkb hfac (HasType.app (HasType.tapp hv0 (hkn _)) h0a)
      refine And.intro (hasType_mkBinOp (op := .plus) hkb hL hR) (fun j hj => by
        cases j with
        | zero => exact lemma5_11_plus_right hwf hL (lemma5_11_mult_right hwf hfac (ige_lift_plus1_ge_lift1 hkb hfl)
            (lemma5_11_app hwf (lemma5_11_tapp (lemma5_11_var (ty := contTy) rfl) (hkn _)) h0a))
        | succ k => cases k with
          | zero => exact lemma5_11_plus_left hwf (lemma5_11_plus_right hwf (hlft hkb 1)
              (lemma5_11_mult_right hwf (hlft hkb 2) (h2ge1 _ _ _ hkb)
                (isSafeAt_mkUnpack hwf hka hkb (lemma5_11_var rfl) hv0))) hR
          | succ _ => dsimp only [ipc2PFSSig, List.length] at hj; omega)

/-- **Repaired Safe `IPC2` Symbol Interpretation `ipc2J` (Czajka & Kop 2019, Section 7):**
Maps all 11 `IPC2` symbols to safe `ITerm` interpretations using `flatten_a(y)` in `J(@)` and
`lift_{Sigma g. a g}(flatten_{a b}(x))` in `J(ext)`. -/
def ipc2J : SymMap ipc2PFSSig ipc2TM where
  mapSym f := mkTLams (ipc2PFSSig.tyArgKinds f) (mkLams ((ipc2PFSSig.tmArgTypes f).map (interpTyCon ipc2TM))
    (match f with
    | .appSym => ipc2J_appBody | .tappSym => ipc2J_tappBody | .epsSym => ipc2J_epsBody
    | .pairSym => ipc2J_pairBody | .pr1Sym => ipc2J_pr1Body | .pr2Sym => ipc2J_pr2Body
    | .in1Sym => ipc2J_in1Body | .in2Sym => ipc2J_in2Body | .caseSym => ipc2J_caseBody
    | .extSym => ipc2J_extBody | .letSym => ipc2J_letBody))
  mapSym_typed f := by
    rw [show interpTyCon ipc2TM (ipc2PFSSig.toTermSig.typeOf f) =
        mkForalls (ipc2PFSSig.tyArgKinds f) (mkArrs ((ipc2PFSSig.tmArgTypes f).map (interpTyCon ipc2TM))
          (interpTyCon ipc2TM (ipc2PFSSig.retType f))) by
      simp only [PFSSig.toTermSig, interpTyCon_mkForalls, interpTyCon_mkArrs]]
    refine hasType_mkTLams_mkLams (fun a hm => by
      cases List.mem_map.mp hm with | intro ty hty =>
        rw [<- hty.2]; exact interpTyCon_hasKind ipc2TM (ipc2PFSSig.tmArgTypes_kind f ty hty.1))
      (ipc2J_bodies_typed_and_safe f).1

/-- **Safety Theorem for `ipc2J` (Section 7 / Lemma 5.11):** Every `IPC2` function symbol is
safely interpreted by `ipc2J`. -/
theorem ipc2J_safe : IsSafeSymMap ipc2PFSSig ipc2TM ipc2J := fun f =>
  Exists.intro _ (And.intro rfl (ipc2J_bodies_typed_and_safe f))

/-- Beta-unfolding of `ipc2J` on `eps_a(x)`. -/
theorem istepStar_ipc2J_eps (a : ITy) (x : ITerm) :
    IStepStar (mkFApps (mkFTApps (FTerm.mk (ipc2J.mapSym .epsSym)) [a]) [x])
      (ITerm.lift a (ITerm.binOp .plus ITy.nat (ITerm.binOp .mult ITy.nat (ITerm.natLit 2) x) (ITerm.natLit 1))) := by
  induction x using Quotient.ind with | _ px =>
    exact istepStar_mkTLams_mkLams_app [.star] [ITy.nat] ipc2J_epsBody [a] [px] rfl rfl

/-- Beta-unfolding of `ipc2J` on `@_{a, b}(f, y)`. -/
theorem istepStar_ipc2J_app (a b : ITy) (f y : ITerm) :
    IStepStar (mkFApps (mkFTApps (FTerm.mk (ipc2J.mapSym .appSym)) [a, b]) [f, y])
      (ITerm.binOp .plus b (ITerm.binOp .mult b (ITerm.lift b (ITerm.natLit 2)) (FTerm.app f y))
        (ITerm.lift b (ITerm.binOp .plus ITy.nat
          (ITerm.binOp .plus ITy.nat (ITerm.flatten a y)
            (ITerm.binOp .mult ITy.nat (ITerm.flatten (.tarr a b) f) (ITerm.flatten a y)))
          (ITerm.natLit 1)))) := by
  induction f using Quotient.ind with | _ pf => induction y using Quotient.ind with | _ py =>
    exact istepStar_mkTLams_mkLams_app [.star, .star] [.tarr (.tvar 1) (.tvar 0), .tvar 1]
      ipc2J_appBody [a, b] [pf, py] rfl rfl

/-- Beta-unfolding of `ipc2J` on `tapp_{phi, b}(x)`. -/
theorem istepStar_ipc2J_tapp (phi b : ITy) (x : ITerm) :
    IStepStar (mkFApps (mkFTApps (FTerm.mk (ipc2J.mapSym .tappSym)) [phi, b]) [x])
      (ITerm.binOp .plus (.tapp phi b)
        (ITerm.binOp .mult (.tapp phi b) (ITerm.lift (.tapp phi b) (ITerm.natLit 2)) (FTerm.tapp x b))
        (ITerm.lift (.tapp phi b) (ITerm.natLit 1))) := by
  induction x using Quotient.ind with | _ px =>
    exact istepStar_mkTLams_mkLams_app [.arrow .star .star, .star]
      [.tforall .star (.tapp (.tvar 2) (.tvar 0))] ipc2J_tappBody [phi, b] [px] rfl rfl

/-- Helper: `tySubst om ipc2ProdITy = ipc2ProdITy` for any `om`. -/
theorem tySubst_ipc2ProdITy (om : Nat -> ITy) : tySubst om ipc2ProdITy = ipc2ProdITy :=
  tySubst_closed (hasKind_nil_isClosedTy ipc2ProdITy_kind) om

/-- Helper: `tySubst om ipc2ExITy = ipc2ExITy` for any `om`. -/
theorem tySubst_ipc2ExITy (om : Nat -> ITy) : tySubst om ipc2ExITy = ipc2ExITy :=
  tySubst_closed (hasKind_nil_isClosedTy ipc2ExITy_kind) om

/-- Helper: `tmTySubst` commutes with `tmShift`. -/
theorem tmTySubst_tmShift {S : TySig} {F : TermSig S} (om : Nat -> TyCon S) (p : Preterm S F) :
    tmTySubst om (tmShift p) = tmShift (tmTySubst om p) := by
  unfold tmShift; rw [tmTySubst_tmRename]

/-- Helper: `tmTySubst (upTySubst om)` commutes with `tmTyShift`. -/
theorem tmTySubst_up_tmTyShift {S : TySig} {F : TermSig S} (om : Nat -> TyCon S) (p : Preterm S F) :
    tmTySubst (upTySubst om) (tmTyShift p) = tmTyShift (tmTySubst om p) := by
  unfold tmTyShift; rw [tmTySubst_tmTyRename, tmTyRename_tmTySubst]; rfl

/-- Helper: `tmSubst (upTmSubst g)` commutes with `tmShift`. -/
theorem tmSubst_up_tmShift {S : TySig} {F : TermSig S} (g : Nat -> Preterm S F) (p : Preterm S F) :
    tmSubst (upTmSubst g) (tmShift p) = tmShift (tmSubst g p) := by
  unfold tmShift; rw [tmSubst_tmRename, tmRename_tmSubst]; rfl

/-- Helper: `tmSubst (fun i => tmTyShift (g i)) (tmTyShift p) = tmTyShift (tmSubst g p)`. -/
theorem tmSubst_tmTyShift_map {S : TySig} {F : TermSig S} (g : Nat -> Preterm S F) (p : Preterm S F) :
    tmSubst (fun i => tmTyShift (g i)) (tmTyShift p) = tmTyShift (tmSubst g p) := by
  have h1 : forall q : Preterm S F, tmTyShift q = tmTySubst (fun i => .tvar (i + 1)) q := fun q => by
    have h := tmTySubst_tmTyRename (S := S) (F := F) TyCon.tvar (fun i => i + 1) q
    rw [tmTySubst_var] at h; exact h
  rw [h1 p, h1 (tmSubst g p), tmTySubst_tmSubst]
  congr 1; funext i; exact h1 (g i)

/-- Helper: shifting `ITerm.lift ty (natLit n)` shifts `ty`. -/
theorem ftermTmShift_tmTyShift_lift_natLit (ty : ITy) (n : Nat) :
    ftermTmShift (ftermTmTyShift (ITerm.lift ty (ITerm.natLit n))) = ITerm.lift (tyShift ty) (ITerm.natLit n) := by
  show FTerm.mk (tmShift (tmTySubst (fun i => .tvar (i + 1)) (mkLift ty (mkNat n)))) =
    FTerm.mk (mkLift (tyShift ty) (mkNat n))
  simp only [mkLift, mkNat, tmTySubst, tmShift, tmRename]
  have h := tySubst_tyRename (S := interpSig) TyCon.tvar (fun i => i + 1) ty
  rw [tySubst_var] at h; rw [<- h]; rfl

/-- Beta-unfolding of `ipc2J` on `ext_{phi, b}(x)`. -/
theorem istepStar_ipc2J_ext (phi b : ITy) (x : ITerm) :
    IStepStar (mkFApps (mkFTApps (FTerm.mk (ipc2J.mapSym .extSym)) [phi, b]) [x])
      (ITerm.binOp .plus (.tapp ipc2ExITy phi) (iPack phi b x)
        (ITerm.lift (.tapp ipc2ExITy phi) (ITerm.flatten (.tapp phi b) x))) := by
  induction x using Quotient.ind with | _ px =>
    change IStepStar _ (ITerm.binOp .plus _ (iPack phi b (FTerm.mk px)) (ITerm.lift _ (ITerm.flatten _ (FTerm.mk px))))
    have h0 := istepStar_mkTLams_mkLams_app [.arrow .star .star, .star] [.tapp (.tvar 1) (.tvar 0)]
      ipc2J_extBody [phi, b] [px] rfl rfl
    simp only [ipc2J_extBody, mkBinOp, mkLift, mkFlatten, mkPack, tmTySubst, tmSubst, tmTySubst_tmShift,
      tmTySubst_up_tmTyShift, tmSubst_up_tmShift, tmSubst_tmTyShift_map, tySubst_up_tyShift, tySubst_ipc2ExITy,
      consTms, consTm, consTys, consTy, upTySubst, tySubst] at h0
    simp only [iPack, ftermTmTyShift_mk, ftermTmShift_mk]; exact h0

/-- Beta-unfolding of `ipc2J` on `pair_{a, b}(x, y)`. -/
theorem istepStar_ipc2J_pair (a b : ITy) (x y : ITerm) :
    IStepStar (mkFApps (mkFTApps (FTerm.mk (ipc2J.mapSym .pairSym)) [a, b]) [x, y])
      (ITerm.binOp .plus (.tapp (.tapp ipc2ProdITy a) b) (iPair a b x y)
        (ITerm.lift (.tapp (.tapp ipc2ProdITy a) b)
          (ITerm.binOp .plus ITy.nat (ITerm.flatten a x) (ITerm.flatten b y)))) := by
  induction x using Quotient.ind with | _ px => induction y using Quotient.ind with | _ py =>
    change IStepStar _ (ITerm.binOp .plus _ (iPair a b (FTerm.mk px) (FTerm.mk py))
      (ITerm.lift _ (ITerm.binOp .plus ITy.nat (ITerm.flatten a (FTerm.mk px)) (ITerm.flatten b (FTerm.mk py)))))
    have h0 := istepStar_mkTLams_mkLams_app [.star, .star] [.tvar 1, .tvar 0] ipc2J_pairBody [a, b] [px, py] rfl rfl
    simp only [ipc2J_pairBody, mkBinOp, mkLift, mkFlatten, mkPair, ITy.nat, tmTySubst, tmSubst, tmTySubst_tmShift,
      tmTySubst_up_tmTyShift, tmSubst_up_tmShift, tmSubst_tmTyShift_map, tySubst_up_tyShift, tySubst_ipc2ProdITy,
      consTms, consTm, consTys, consTy, upTySubst, tySubst] at h0
    simp only [iPair, ftermTmTyShift_mk, ftermTmShift_mk]; exact h0

/-- Beta-unfolding of `ipc2J` on `pr1_{a, b}(x)`. -/
theorem istepStar_ipc2J_pr1 (a b : ITy) (x : ITerm) :
    IStepStar (mkFApps (mkFTApps (FTerm.mk (ipc2J.mapSym .pr1Sym)) [a, b]) [x])
      (ITerm.binOp .plus a (ITerm.binOp .mult a (ITerm.lift a (ITerm.natLit 2)) (iPi1 a b x))
        (ITerm.lift a (ITerm.natLit 1))) := by
  induction x using Quotient.ind with | _ px =>
    exact istepStar_mkTLams_mkLams_app [.star, .star] [.tapp (.tapp ipc2ProdITy (.tvar 1)) (.tvar 0)]
      ipc2J_pr1Body [a, b] [px] rfl rfl

/-- Beta-unfolding of `ipc2J` on `pr2_{a, b}(x)`. -/
theorem istepStar_ipc2J_pr2 (a b : ITy) (x : ITerm) :
    IStepStar (mkFApps (mkFTApps (FTerm.mk (ipc2J.mapSym .pr2Sym)) [a, b]) [x])
      (ITerm.binOp .plus b (ITerm.binOp .mult b (ITerm.lift b (ITerm.natLit 2)) (iPi2 a b x))
        (ITerm.lift b (ITerm.natLit 1))) := by
  induction x using Quotient.ind with | _ px =>
    exact istepStar_mkTLams_mkLams_app [.star, .star] [.tapp (.tapp ipc2ProdITy (.tvar 1)) (.tvar 0)]
      ipc2J_pr2Body [a, b] [px] rfl rfl

/-- Beta-unfolding of `ipc2J` on `in1_{a, b}(x)`. -/
theorem istepStar_ipc2J_in1 (a b : ITy) (x : ITerm) :
    IStepStar (mkFApps (mkFTApps (FTerm.mk (ipc2J.mapSym .in1Sym)) [a, b]) [x])
      (ITerm.binOp .plus (.tapp (.tapp ipc2ProdITy a) b) (iPair a b x (ITerm.lift b (ITerm.natLit 1)))
        (ITerm.lift (.tapp (.tapp ipc2ProdITy a) b) (ITerm.flatten a x))) := by
  induction x using Quotient.ind with | _ px =>
    change IStepStar _ (ITerm.binOp .plus _ (iPair a b (FTerm.mk px) _) (ITerm.lift _ (ITerm.flatten a (FTerm.mk px))))
    have h0 := istepStar_mkTLams_mkLams_app [.star, .star] [.tvar 1] ipc2J_in1Body [a, b] [px] rfl rfl
    simp only [ipc2J_in1Body, mkBinOp, mkLift, mkFlatten, mkNat, mkPair, tmTySubst, tmSubst, tmTySubst_tmShift,
      tmTySubst_up_tmTyShift, tmSubst_up_tmShift, tmSubst_tmTyShift_map, tySubst_up_tyShift, tySubst_ipc2ProdITy,
      consTms, consTm, consTys, consTy, upTySubst, tySubst] at h0
    simp only [iPair, ftermTmTyShift_mk, ftermTmShift_mk, ftermTmShift_tmTyShift_lift_natLit]; exact h0

/-- Beta-unfolding of `ipc2J` on `in2_{a, b}(x)`. -/
theorem istepStar_ipc2J_in2 (a b : ITy) (x : ITerm) :
    IStepStar (mkFApps (mkFTApps (FTerm.mk (ipc2J.mapSym .in2Sym)) [a, b]) [x])
      (ITerm.binOp .plus (.tapp (.tapp ipc2ProdITy a) b) (iPair a b (ITerm.lift a (ITerm.natLit 1)) x)
        (ITerm.lift (.tapp (.tapp ipc2ProdITy a) b) (ITerm.flatten b x))) := by
  induction x using Quotient.ind with | _ px =>
    change IStepStar _ (ITerm.binOp .plus _ (iPair a b _ (FTerm.mk px)) (ITerm.lift _ (ITerm.flatten b (FTerm.mk px))))
    have h0 := istepStar_mkTLams_mkLams_app [.star, .star] [.tvar 0] ipc2J_in2Body [a, b] [px] rfl rfl
    simp only [ipc2J_in2Body, mkBinOp, mkLift, mkFlatten, mkNat, mkPair, tmTySubst, tmSubst, tmTySubst_tmShift,
      tmTySubst_up_tmTyShift, tmSubst_up_tmShift, tmSubst_tmTyShift_map, tySubst_up_tyShift, tySubst_ipc2ProdITy,
      consTms, consTm, consTys, consTy, upTySubst, tySubst] at h0
    simp only [iPair, ftermTmTyShift_mk, ftermTmShift_mk, ftermTmShift_tmTyShift_lift_natLit]; exact h0

/-- Beta-unfolding of `ipc2J` on `let_{phi, b}(x, y)`. -/
theorem istepStar_ipc2J_let (phi b : ITy) (x y : ITerm) :
    IStepStar (mkFApps (mkFTApps (FTerm.mk (ipc2J.mapSym .letSym)) [phi, b]) [x, y])
      (ITerm.binOp .plus b (ITerm.binOp .plus b (ITerm.lift b (ITerm.natLit 1))
          (ITerm.binOp .mult b (ITerm.lift b (ITerm.natLit 2)) (iUnpack phi b x y)))
        (ITerm.binOp .mult b
          (ITerm.lift b (ITerm.binOp .plus ITy.nat (ITerm.flatten (.tapp ipc2ExITy phi) x) (ITerm.natLit 1)))
          (FTerm.app (FTerm.tapp y ITy.nat) (ITerm.lift (.tapp phi ITy.nat) (ITerm.natLit 0))))) := by
  induction x using Quotient.ind with | _ px => induction y using Quotient.ind with | _ py =>
    change IStepStar _ (ITerm.binOp .plus b (ITerm.binOp .plus b _ (ITerm.binOp .mult b _
      (iUnpack phi b (FTerm.mk px) (FTerm.mk py)))) (ITerm.binOp .mult b (ITerm.lift b (ITerm.binOp .plus ITy.nat
      (ITerm.flatten _ (FTerm.mk px)) _)) (FTerm.app (FTerm.tapp (FTerm.mk py) ITy.nat) _)))
    have h0 := istepStar_mkTLams_mkLams_app [.arrow .star .star, .star]
      [.tapp ipc2ExITy (.tvar 1), .tforall .star (.tarr (.tapp (.tvar 2) (.tvar 0)) (.tvar 1))]
      ipc2J_letBody [phi, b] [px, py] rfl rfl
    simp only [ipc2J_letBody, mkBinOp, mkLift, mkFlatten, mkNat, mkUnpack, mkEtaFun, ITy.nat, tmTySubst, tmSubst,
      tmTySubst_tmShift, tmTySubst_up_tmTyShift, tmSubst_up_tmShift, tmSubst_tmTyShift_map, tySubst_up_tyShift,
      tySubst_ipc2ExITy, consTms, consTm, consTys, consTy, upTySubst, tySubst] at h0
    simp only [iUnpack, iEtaFun, ftermTmTyShift_mk, ftermTmShift_mk]; exact h0

/-- Beta-unfolding of `ipc2J` on `case_{a, b, g}(x, y, z)`. -/
theorem istepStar_ipc2J_case (a b g : ITy) (x y z : ITerm) :
    IStepStar (mkFApps (mkFTApps (FTerm.mk (ipc2J.mapSym .caseSym)) [a, b, g]) [x, y, z])
      (ITerm.binOp .plus g (ITerm.binOp .plus g (ITerm.lift g (ITerm.natLit 2))
          (ITerm.lift g (ITerm.binOp .mult ITy.nat (ITerm.natLit 3) (ITerm.flatten (.tapp (.tapp ipc2ProdITy a) b) x))))
        (ITerm.binOp .mult g
          (ITerm.lift g (ITerm.binOp .plus ITy.nat (ITerm.flatten (.tapp (.tapp ipc2ProdITy a) b) x) (ITerm.natLit 1)))
          (ITerm.binOp .plus g (FTerm.app y (iPi1 a b x)) (FTerm.app z (iPi2 a b x))))) := by
  induction x using Quotient.ind with | _ px =>
    induction y using Quotient.ind with | _ py => induction z using Quotient.ind with | _ pz =>
      change IStepStar _ (ITerm.binOp .plus g (ITerm.binOp .plus g _ (ITerm.lift g (ITerm.binOp .mult ITy.nat _
        (ITerm.flatten _ (FTerm.mk px))))) (ITerm.binOp .mult g (ITerm.lift g (ITerm.binOp .plus ITy.nat
        (ITerm.flatten _ (FTerm.mk px)) _)) (ITerm.binOp .plus g (FTerm.app (FTerm.mk py) (iPi1 a b (FTerm.mk px)))
        (FTerm.app (FTerm.mk pz) (iPi2 a b (FTerm.mk px))))))
      have h0 := istepStar_mkTLams_mkLams_app [.star, .star, .star]
        [.tapp (.tapp ipc2ProdITy (.tvar 2)) (.tvar 1), .tarr (.tvar 2) (.tvar 0), .tarr (.tvar 1) (.tvar 0)]
        ipc2J_caseBody [a, b, g] [px, py, pz] rfl rfl
      simp only [ipc2J_caseBody, mkBinOp, mkLift, mkFlatten, mkNat, mkPi1, mkPi2, ITy.nat, tmTySubst, tmSubst,
        tySubst_ipc2ProdITy, consTms, consTm, consTys, consTy, upTmSubst, tySubst] at h0
      exact h0

/-! ## Section 3: Strict Orientation of All 21 Non-`let`-Permutation Rules and Termination -/

/-- Helper: right-hand application preserves `ClosedIGe` on closed terms (via Corollary 4.27). -/
theorem closedIGe_app_right {a b : ITy} {f x y : ITerm}
    (hf : IsClosedITerm f (.tarr a b)) (hxy : ClosedIGe a x y) :
    ClosedIGe b (FTerm.app f x) (FTerm.app f y) := by
  have hwf0 : CtxWF interpSig [] [] := fun _ _ h => by cases h
  have h0 : IClosure [] [] := defaultClosure [] [] hwf0
  have hopen : IGe [] [] a x y := And.intro hxy.1 (And.intro hxy.2.1 (fun C0 => by
    show ClosedIGe (tySubst C0.omega a) (C0.apply x) (C0.apply y)
    rw [tySubst_closed (hasKind_nil_isClosedTy (fterm_hasType_kind hxy.1)) _,
      iclosure_apply_of_closed C0 hxy.1, iclosure_apply_of_closed C0 hxy.2.1]; exact hxy))
  have hres := (corollary4_27_app_right hwf0 hf hopen).2.2 h0
  have hfb := fterm_hasType_app hf hxy.1
  rw [tySubst_closed (hasKind_nil_isClosedTy (fterm_hasType_kind hfb)) _,
    iclosure_apply_of_closed h0 hfb, iclosure_apply_of_closed h0 (fterm_hasType_app hf hxy.2.1)] at hres
  exact hres

/-- Helper: `ClosedIGe tau x y` implies `ny <= nx` on every `ClosedElim` spine. -/
theorem closedIGe_eval_le {tau : ITy} (hkt : HasKind interpSig [] tau .star) {x y : ITerm}
    (hxy : ClosedIGe tau x y) {args : List IArg} (he : ClosedElim (nfBeta tau hkt) args)
    {nx ny : Nat} (hx : HasNormalForm IStep (applyIArgs x args) (ITerm.natLit nx))
    (hy : HasNormalForm IStep (applyIArgs y args) (ITerm.natLit ny)) : ny <= nx := by
  have hcl := closedElim_isClosedIArgs he; have hconv := Conv.of_redStar (nfBeta_redStar tau hkt)
  have hnat1 := closedElim_apply_isClosed he (fterm_hasType_conv hxy.1 hconv (nfBeta_hasKind tau hkt))
  have hnat2 := closedElim_apply_isClosed he (fterm_hasType_conv hxy.2.1 hconv (nfBeta_hasKind tau hkt))
  cases (lemma4_10_closed_ground_obs_iff hxy.1 hxy.2.1).mp hxy args hcl hnat1 with | intro _ ha =>
    cases ha with | intro _ hb =>
      have ea := hasNormalForm_natLit_unique hnat1 hx hb.1
      have eb := hasNormalForm_natLit_unique hnat2 hy hb.2.1; omega

/-- Helper: closed typing for `iPi1 a b x`. -/
theorem isClosedITerm_iPi1 {a b : ITy} {x : ITerm} (ha : HasKind interpSig [] a .star)
    (hb : HasKind interpSig [] b .star) (hx : IsClosedITerm x (.tapp (.tapp ipc2ProdITy a) b)) :
    IsClosedITerm (iPi1 a b x) a := by
  cases hx with | intro px hpx =>
    rw [hpx.1]; exact Exists.intro (mkPi1 a b px) (And.intro rfl (hasType_mkPi1 ha hb hpx.2))

/-- Helper: closed typing for `iPi2 a b x`. -/
theorem isClosedITerm_iPi2 {a b : ITy} {x : ITerm} (ha : HasKind interpSig [] a .star)
    (hb : HasKind interpSig [] b .star) (hx : IsClosedITerm x (.tapp (.tapp ipc2ProdITy a) b)) :
    IsClosedITerm (iPi2 a b x) b := by
  cases hx with | intro px hpx =>
    rw [hpx.1]; exact Exists.intro (mkPi2 a b px) (And.intro rfl (hasType_mkPi2 ha hb hpx.2))

/-- Helper: closed typing for `iUnpack phi rho x y`. -/
theorem isClosedITerm_iUnpack {phi rho : ITy} {x y : ITerm}
    (hp : HasKind interpSig [] phi (.arrow .star .star)) (hr : HasKind interpSig [] rho .star)
    (hx : IsClosedITerm x (.tapp ipc2ExITy phi))
    (hy : IsClosedITerm y (.tforall .star (.tarr (.tapp (tyShift phi) (.tvar 0)) (tyShift rho)))) :
    IsClosedITerm (iUnpack phi rho x y) rho := by
  cases hx with | intro px hpx => cases hy with | intro py hpy =>
    rw [hpx.1, hpy.1]
    refine Exists.intro (mkUnpack phi rho px py) (And.intro ?_ (hasType_mkUnpack hp hr hpx.2 hpy.2))
    simp only [iUnpack, iEtaFun, mkUnpack, mkEtaFun, ftermTmTyShift_mk, ftermTmShift_mk]; rfl

/-- Helper: `iPi1` preserves `ClosedIGe` on closed product terms. -/
theorem closedIGe_iPi1 {a b : ITy} {x y : ITerm} (ha : HasKind interpSig [] a .star)
    (hb : HasKind interpSig [] b .star) (hxy : ClosedIGe (.tapp (.tapp ipc2ProdITy a) b) x y) :
    ClosedIGe a (iPi1 a b x) (iPi1 a b y) := by
  have ht := closedOrd_tapp_left ((closedOrd_tyConv (tyConv_ipc2Prod a b)
    (HasKind.tapp (HasKind.tapp ipc2ProdITy_kind ha) hb) (hasKind_iProd ha hb)).mp hxy) ha
  simp only [tySubst1, tySubst, consTy, tySubst_consTy_tyShift] at ht
  exact closedOrd_app_left ht (Exists.intro (.lam a (.lam b (.var 1)))
    (And.intro rfl (HasType.lam ha (HasType.lam hb (HasType.var rfl ha)))))

/-- Helper: `iPi2` preserves `ClosedIGe` on closed product terms. -/
theorem closedIGe_iPi2 {a b : ITy} {x y : ITerm} (ha : HasKind interpSig [] a .star)
    (hb : HasKind interpSig [] b .star) (hxy : ClosedIGe (.tapp (.tapp ipc2ProdITy a) b) x y) :
    ClosedIGe b (iPi2 a b x) (iPi2 a b y) := by
  have ht := closedOrd_tapp_left ((closedOrd_tyConv (tyConv_ipc2Prod a b)
    (HasKind.tapp (HasKind.tapp ipc2ProdITy_kind ha) hb) (hasKind_iProd ha hb)).mp hxy) hb
  simp only [tySubst1, tySubst, consTy, tySubst_consTy_tyShift] at ht
  exact closedOrd_app_left ht (Exists.intro (.lam a (.lam b (.var 0)))
    (And.intro rfl (HasType.lam ha (HasType.lam hb (HasType.var rfl hb)))))

/-- Helper: applying a closed `FTerm.lam` under `IClosure` to a closed argument steps to `C.consTerm`. -/
theorem istep_closure_lam_app {D : List Kind} {G : List ITy} (C : IClosure D G)
    {a : ITy} (body : ITerm) {q : ITerm} {pq : IPreterm} (hq : q = FTerm.mk pq)
    (hpq : HasType interpSig interpTermSig [] [] pq (tySubst C.omega a)) :
    IStep (FTerm.app (C.apply (FTerm.lam a body)) q) ((C.consTerm pq hpq).apply body) := by
  induction body using Quotient.ind with | _ pb =>
    rw [hq]; show IStep (FTerm.app (FTerm.lam (tySubst C.omega a)
      (FTerm.mk (tmSubst (upTmSubst C.gamma) (tmTySubst C.omega pb)))) (FTerm.mk pq))
      (FTerm.mk (tmSubst (consTm pq C.gamma) (tmTySubst C.omega pb)))
    rw [<- tmSubst1_upTmSubst C.gamma (tmTySubst C.omega pb) pq]; exact istep_betaTm _ _ _

/-- Helper: applying an interpreted `FTerm.lam` under `IClosure` to a closed argument steps to `C.consTerm`. -/
theorem istep_closure_interp_lam_app {D : List Kind} {G : List (TyCon ipc2TySig)}
    (C : IClosure D (G.map (interpTyCon ipc2TM))) {a : TyCon ipc2TySig} (body : IPC2Term)
    {q : ITerm} {pq : IPreterm} (hq : q = FTerm.mk pq)
    (hpq : HasType interpSig interpTermSig [] [] pq (tySubst C.omega (interpTyCon ipc2TM a))) :
    IStep (FTerm.app (C.apply (interpTerm ipc2TM ipc2J (FTerm.lam a body))) q)
      ((C.consTerm pq hpq).apply (interpTerm ipc2TM ipc2J body)) := by
  rw [interpTerm_lam]; exact istep_closure_lam_app C (interpTerm ipc2TM ipc2J body) hq hpq

/-- Canonical empty `ClosedElim` spine at `nfBeta ITy.nat`. -/
theorem closedElim_nfBeta_nat (hknat : HasKind interpSig [] ITy.nat .star) :
    ClosedElim (nfBeta ITy.nat hknat) [] := by
  rw [(nfBeta_unique hknat (And.intro (RedStar.refl ITy.nat) (fun _ h => by cases h))).symm]
  exact ClosedElim.nat

/-- Helper: `FTerm.app (C.apply (FTerm.lam a s)) (C.apply t)` steps to `C.apply (FTerm.tmSubst1 s t)`. -/
theorem istep_closure_lam_tmSubst1 {D : List Kind} {G : List ITy} (C : IClosure D G)
    (a : ITy) (s t : ITerm) :
    IStep (FTerm.app (C.apply (FTerm.lam a s)) (C.apply t)) (C.apply (FTerm.tmSubst1 s t)) := by
  induction s using Quotient.ind with | _ ps => induction t using Quotient.ind with | _ pt =>
    show IStep (FTerm.app (FTerm.lam (tySubst C.omega a)
      (FTerm.mk (tmSubst (upTmSubst C.gamma) (tmTySubst C.omega ps))))
      (FTerm.mk (tmSubst C.gamma (tmTySubst C.omega pt))))
      (FTerm.mk (tmSubst C.gamma (tmTySubst C.omega (tmSubst1 ps pt))))
    have hsub : tmSubst C.gamma (tmTySubst C.omega (tmSubst1 ps pt)) =
        tmSubst1 (tmSubst (upTmSubst C.gamma) (tmTySubst C.omega ps))
          (tmSubst C.gamma (tmTySubst C.omega pt)) := by
      unfold tmSubst1; rw [tmTySubst_tmSubst, tmSubst_comp, tmSubst_comp]
      congr 1; funext i; cases i with
      | zero => rfl
      | succ j => exact (tmSubst1_tmShift (C.gamma j) (tmSubst C.gamma (tmTySubst C.omega pt))).symm
    rw [hsub]; exact istep_betaTm _ _ _

/-- Helper: `(C.consTerm u hu).apply (ftermTmShift t) = C.apply t`. -/
theorem iclosure_consTerm_apply_shift {D : List Kind} {G : List ITy} (C : IClosure D G)
    {a : ITy} (u : IPreterm) (hu : HasType interpSig interpTermSig [] [] u (tySubst C.omega a))
    (t : ITerm) : (C.consTerm u hu).apply (ftermTmShift t) = C.apply t := by
  induction t using Quotient.ind with | _ pt =>
    show FTerm.mk (tmSubst (consTm u C.gamma) (tmTySubst C.omega (tmShift pt))) =
      FTerm.mk (tmSubst C.gamma (tmTySubst C.omega pt))
    unfold tmShift; rw [tmTySubst_tmRename, tmSubst_tmRename]; rfl

/-- Helper: `interpTerm` maps a constant symbol `FTerm.const f` to `FTerm.mk (ipc2J.mapSym f)`. -/
theorem interpTerm_ipc2_const (f : IPC2Sym) :
    interpTerm ipc2TM ipc2J (FTerm.const f) = FTerm.mk (ipc2J.mapSym f) := rfl

/-- Helper: `C.apply` fixes `FTerm.mk (ipc2J.mapSym f)`. -/
theorem iclosure_apply_ipc2J_sym {D : List Kind} {G : List ITy} (C : IClosure D G) (f : IPC2Sym) :
    C.apply (FTerm.mk (ipc2J.mapSym f)) = FTerm.mk (ipc2J.mapSym f) :=
  iclosure_apply_of_closed C (Exists.intro (ipc2J.mapSym f) (And.intro rfl (ipc2J.mapSym_typed f)))

/-- Helper: `C.apply (interpTerm ... (mkFApps (mkFTApps (FTerm.const f) tys) args))` unfolds cleanly. -/
theorem iclosure_apply_ipc2Sym {D : List Kind} {G : List ITy} (C : IClosure D G)
    (f : IPC2Sym) (tys : List (TyCon ipc2TySig)) (args : List IPC2Term) :
    C.apply (interpTerm ipc2TM ipc2J (mkFApps (mkFTApps (FTerm.const f) tys) args)) =
    mkFApps (mkFTApps (FTerm.mk (ipc2J.mapSym f)) (tys.map (fun t => tySubst C.omega (interpTyCon ipc2TM t))))
      (args.map (fun a => C.apply (interpTerm ipc2TM ipc2J a))) := by
  have hft : forall (h : IPC2Term) (ts : List (TyCon ipc2TySig)),
      C.apply (interpTerm ipc2TM ipc2J (mkFTApps h ts)) =
      mkFTApps (C.apply (interpTerm ipc2TM ipc2J h)) (ts.map (fun t => tySubst C.omega (interpTyCon ipc2TM t))) := by
    intro h ts; induction ts generalizing h with
    | nil => rfl
    | cons t ts ih => simp only [mkFTApps, List.map, ih, interpTerm_tapp, C.apply_tapp]
  have hfa : forall (h : IPC2Term) (as : List IPC2Term),
      C.apply (interpTerm ipc2TM ipc2J (mkFApps h as)) =
      mkFApps (C.apply (interpTerm ipc2TM ipc2J h)) (as.map (fun a => C.apply (interpTerm ipc2TM ipc2J a))) := by
    intro h as; induction as generalizing h with
    | nil => rfl
    | cons a as ih => simp only [mkFApps, List.map, ih, interpTerm_app, C.apply_app]
  rw [hfa, hft, interpTerm_ipc2_const, iclosure_apply_ipc2J_sym]

/-- Helper: `tySubst om (interpTyCon ipc2TM (ipc2Or a b))` unfolds cleanly. -/
theorem tySubst_interpTyCon_ipc2Or (om : Nat -> ITy) (a b : TyCon ipc2TySig) :
    tySubst om (interpTyCon ipc2TM (ipc2Or a b)) =
    .tapp (.tapp ipc2ProdITy (tySubst om (interpTyCon ipc2TM a)))
      (tySubst om (interpTyCon ipc2TM b)) := by
  simp only [ipc2Or, interpTyCon, ipc2TM, tySubst, tySubst_ipc2ProdITy]

/-- Helper: `tySubst om (interpTyCon ipc2TM (ipc2And a b))` unfolds cleanly. -/
theorem tySubst_interpTyCon_ipc2And (om : Nat -> ITy) (a b : TyCon ipc2TySig) :
    tySubst om (interpTyCon ipc2TM (ipc2And a b)) =
    .tapp (.tapp ipc2ProdITy (tySubst om (interpTyCon ipc2TM a)))
      (tySubst om (interpTyCon ipc2TM b)) := by
  simp only [ipc2And, interpTyCon, ipc2TM, tySubst, tySubst_ipc2ProdITy]

/-- Helper: `tySubst om (interpTyCon ipc2TM (ipc2Ex phi))` unfolds cleanly. -/
theorem tySubst_interpTyCon_ipc2Ex (om : Nat -> ITy) (phi : TyCon ipc2TySig) :
    tySubst om (interpTyCon ipc2TM (ipc2Ex phi)) =
    .tapp ipc2ExITy (tySubst om (interpTyCon ipc2TM phi)) := by
  simp only [ipc2Ex, interpTyCon, ipc2TM, tySubst, tySubst_ipc2ExITy]

/-- Compositional `ClosedElim` evaluator for `eps_a(x)` under `ipc2J`. -/
theorem eval_ipc2J_eps {a : ITy} (hka : HasKind interpSig [] a .star)
    {args : List IArg} (he : ClosedElim (nfBeta a hka) args) {x : ITerm} {vx : Nat}
    (hx : HasNormalForm IStep x (ITerm.natLit vx)) :
    HasNormalForm IStep (applyIArgs (mkFApps (mkFTApps (FTerm.mk (ipc2J.mapSym .epsSym)) [a]) [x]) args)
      (ITerm.natLit (2 * vx + 1)) :=
  hasNormalForm_natLit_of_redStar_right (istepStar_applyIArgs (istepStar_ipc2J_eps a x) args)
    (eval_lift_closedElim hka he (hasNormalForm_binOp_nat .plus
      (hasNormalForm_binOp_nat .mult (hasNormalForm_natLit_self 2) hx) (hasNormalForm_natLit_self 1)))

/-- Compositional `ClosedElim` evaluator for `@_{a, b}(f, y)` under `ipc2J`. -/
theorem eval_ipc2J_app {a b : ITy} (hkb : HasKind interpSig [] b .star)
    {args : List IArg} (he : ClosedElim (nfBeta b hkb) args) {f y : ITerm} {vfy ff fy : Nat}
    (hfy : HasNormalForm IStep (applyIArgs (FTerm.app f y) args) (ITerm.natLit vfy))
    (hff : HasNormalForm IStep (ITerm.flatten (.tarr a b) f) (ITerm.natLit ff))
    (hfyf : HasNormalForm IStep (ITerm.flatten a y) (ITerm.natLit fy)) :
    HasNormalForm IStep (applyIArgs (mkFApps (mkFTApps (FTerm.mk (ipc2J.mapSym .appSym)) [a, b]) [f, y]) args)
      (ITerm.natLit (2 * vfy + ((fy + ff * fy) + 1))) :=
  hasNormalForm_natLit_of_redStar_right (istepStar_applyIArgs (istepStar_ipc2J_app a b f y) args)
    (eval_binOp_closedElim .plus hkb he
      (eval_binOp_closedElim .mult hkb he (eval_lift_closedElim hkb he (hasNormalForm_natLit_self 2)) hfy)
      (eval_lift_closedElim hkb he (hasNormalForm_binOp_nat .plus
        (hasNormalForm_binOp_nat .plus hfyf (hasNormalForm_binOp_nat .mult hff hfyf)) (hasNormalForm_natLit_self 1))))

/-- Shared `ClosedElim` evaluator for `lift(2) * e + lift(1)` wrappers (`tapp`, `pr1`, `pr2`). -/
theorem eval_2x_plus1_closedElim {ty : ITy} (hk : HasKind interpSig [] ty .star)
    {args : List IArg} (he : ClosedElim (nfBeta ty hk) args) {s e : ITerm} {v : Nat}
    (hred : IStepStar s (ITerm.binOp .plus ty (ITerm.binOp .mult ty (ITerm.lift ty (ITerm.natLit 2)) e)
      (ITerm.lift ty (ITerm.natLit 1))))
    (hv : HasNormalForm IStep (applyIArgs e args) (ITerm.natLit v)) :
    HasNormalForm IStep (applyIArgs s args) (ITerm.natLit (2 * v + 1)) :=
  hasNormalForm_natLit_of_redStar_right (istepStar_applyIArgs hred args) (eval_binOp_closedElim .plus hk he
    (eval_binOp_closedElim .mult hk he (eval_lift_closedElim hk he (hasNormalForm_natLit_self 2)) hv)
    (eval_lift_closedElim hk he (hasNormalForm_natLit_self 1)))

/-- Compositional `ClosedElim` evaluator for `tapp_{phi, b}(x)` under `ipc2J`. -/
theorem eval_ipc2J_tapp {phi b : ITy} (hkab : HasKind interpSig [] (.tapp phi b) .star)
    {args : List IArg} (he : ClosedElim (nfBeta (.tapp phi b) hkab) args) {x : ITerm} {vxb : Nat}
    (hxb : HasNormalForm IStep (applyIArgs (FTerm.tapp x b) args) (ITerm.natLit vxb)) :
    HasNormalForm IStep (applyIArgs (mkFApps (mkFTApps (FTerm.mk (ipc2J.mapSym .tappSym)) [phi, b]) [x]) args)
      (ITerm.natLit (2 * vxb + 1)) :=
  eval_2x_plus1_closedElim hkab he (istepStar_ipc2J_tapp phi b x) hxb

/-- Compositional `ClosedElim` evaluator for `pr1_{a, b}(x)` under `ipc2J`. -/
theorem eval_ipc2J_pr1 {a b : ITy} (hka : HasKind interpSig [] a .star)
    {args : List IArg} (he : ClosedElim (nfBeta a hka) args) {x : ITerm} {vp : Nat}
    (hp : HasNormalForm IStep (applyIArgs (iPi1 a b x) args) (ITerm.natLit vp)) :
    HasNormalForm IStep (applyIArgs (mkFApps (mkFTApps (FTerm.mk (ipc2J.mapSym .pr1Sym)) [a, b]) [x]) args)
      (ITerm.natLit (2 * vp + 1)) :=
  eval_2x_plus1_closedElim hka he (istepStar_ipc2J_pr1 a b x) hp

/-- Compositional `ClosedElim` evaluator for `pr2_{a, b}(x)` under `ipc2J`. -/
theorem eval_ipc2J_pr2 {a b : ITy} (hkb : HasKind interpSig [] b .star)
    {args : List IArg} (he : ClosedElim (nfBeta b hkb) args) {x : ITerm} {vp : Nat}
    (hp : HasNormalForm IStep (applyIArgs (iPi2 a b x) args) (ITerm.natLit vp)) :
    HasNormalForm IStep (applyIArgs (mkFApps (mkFTApps (FTerm.mk (ipc2J.mapSym .pr2Sym)) [a, b]) [x]) args)
      (ITerm.natLit (2 * vp + 1)) :=
  eval_2x_plus1_closedElim hkb he (istepStar_ipc2J_pr2 a b x) hp

/-- Compositional `ClosedElim` evaluator for `case_{a, b, g}(u, y, z)` under `ipc2J`. -/
theorem eval_ipc2J_case {a b g : ITy} (hkg : HasKind interpSig [] g .star)
    {args : List IArg} (he : ClosedElim (nfBeta g hkg) args) {u y z : ITerm} {uf vy vz : Nat}
    (huf : HasNormalForm IStep (ITerm.flatten (.tapp (.tapp ipc2ProdITy a) b) u) (ITerm.natLit uf))
    (hvy : HasNormalForm IStep (applyIArgs (FTerm.app y (iPi1 a b u)) args) (ITerm.natLit vy))
    (hvz : HasNormalForm IStep (applyIArgs (FTerm.app z (iPi2 a b u)) args) (ITerm.natLit vz)) :
    HasNormalForm IStep (applyIArgs (mkFApps (mkFTApps (FTerm.mk (ipc2J.mapSym .caseSym)) [a, b, g]) [u, y, z]) args)
      (ITerm.natLit ((2 + 3 * uf) + (uf + 1) * (vy + vz))) :=
  hasNormalForm_natLit_of_redStar_right (istepStar_applyIArgs (istepStar_ipc2J_case a b g u y z) args)
    (eval_binOp_closedElim .plus hkg he
      (eval_binOp_closedElim .plus hkg he (eval_lift_closedElim hkg he (hasNormalForm_natLit_self 2))
        (eval_lift_closedElim hkg he (hasNormalForm_binOp_nat .mult (hasNormalForm_natLit_self 3) huf)))
      (eval_binOp_closedElim .mult hkg he
        (eval_lift_closedElim hkg he (hasNormalForm_binOp_nat .plus huf (hasNormalForm_natLit_self 1)))
        (eval_binOp_closedElim .plus hkg he hvy hvz)))

/-- Generic elimination-pushing evaluator for `E(case_{a, b, R}(u, y, z))`: handles `@(case)`,
`tapp(case)`, `pr1(case)`, `pr2(case)`, and `let(case)` uniformly in one lemma. -/
theorem eval_ipc2J_case_pushed {a b R T : ITy} (hkT : HasKind interpSig [] T .star)
    {args : List IArg} (he : ClosedElim (nfBeta T hkT) args) (E : ITerm -> ITerm)
    (hcong : forall x y, IStepStar x y -> IStepStar (E x) (E y))
    (hbin : forall op x y, IStepStar (E (ITerm.binOp op R x y)) (ITerm.binOp op T (E x) (E y)))
    (hlift : forall n, IStepStar (E (ITerm.lift R n)) (ITerm.lift T n))
    {u y z : ITerm} {uf vy vz : Nat}
    (huf : HasNormalForm IStep (ITerm.flatten (.tapp (.tapp ipc2ProdITy a) b) u) (ITerm.natLit uf))
    (hvy : HasNormalForm IStep (applyIArgs (E (FTerm.app y (iPi1 a b u))) args) (ITerm.natLit vy))
    (hvz : HasNormalForm IStep (applyIArgs (E (FTerm.app z (iPi2 a b u))) args) (ITerm.natLit vz)) :
    HasNormalForm IStep
      (applyIArgs (E (mkFApps (mkFTApps (FTerm.mk (ipc2J.mapSym .caseSym)) [a, b, R]) [u, y, z])) args)
      (ITerm.natLit ((2 + 3 * uf) + (uf + 1) * (vy + vz))) := by
  have hred : IStepStar (E (mkFApps (mkFTApps (FTerm.mk (ipc2J.mapSym .caseSym)) [a, b, R]) [u, y, z]))
      (ITerm.binOp .plus T
        (ITerm.binOp .plus T (ITerm.lift T (ITerm.natLit 2))
          (ITerm.lift T (ITerm.binOp .mult ITy.nat (ITerm.natLit 3)
            (ITerm.flatten (.tapp (.tapp ipc2ProdITy a) b) u))))
        (ITerm.binOp .mult T
          (ITerm.lift T (ITerm.binOp .plus ITy.nat
            (ITerm.flatten (.tapp (.tapp ipc2ProdITy a) b) u) (ITerm.natLit 1)))
          (ITerm.binOp .plus T (E (FTerm.app y (iPi1 a b u))) (E (FTerm.app z (iPi2 a b u)))))) :=
    RedStar.trans (hcong _ _ (istepStar_ipc2J_case a b R u y z))
      (RedStar.trans (hbin .plus _ _) (istepStar_binOp .plus T
        (RedStar.trans (hbin .plus _ _) (istepStar_binOp .plus T (hlift _) (hlift _)))
        (RedStar.trans (hbin .mult _ _) (istepStar_binOp .mult T (hlift _) (hbin .plus _ _)))))
  exact hasNormalForm_natLit_of_redStar_right (istepStar_applyIArgs hred args)
    (eval_binOp_closedElim .plus hkT he
      (eval_binOp_closedElim .plus hkT he (eval_lift_closedElim hkT he (hasNormalForm_natLit_self 2))
        (eval_lift_closedElim hkT he (hasNormalForm_binOp_nat .mult (hasNormalForm_natLit_self 3) huf)))
      (eval_binOp_closedElim .mult hkT he
        (eval_lift_closedElim hkT he (hasNormalForm_binOp_nat .plus huf (hasNormalForm_natLit_self 1)))
        (eval_binOp_closedElim .plus hkT he hvy hvz)))

/-- Compositional `ClosedElim` evaluator for `let_{phi, b}(x, y)` under `ipc2J`. -/
theorem eval_ipc2J_let {phi b : ITy} (hkb : HasKind interpSig [] b .star)
    {args : List IArg} (he : ClosedElim (nfBeta b hkb) args) {x y : ITerm} {xf vu vn : Nat}
    (hxf : HasNormalForm IStep (ITerm.flatten (.tapp ipc2ExITy phi) x) (ITerm.natLit xf))
    (hvu : HasNormalForm IStep (applyIArgs (iUnpack phi b x y) args) (ITerm.natLit vu))
    (hvn : HasNormalForm IStep (applyIArgs (FTerm.app (FTerm.tapp y ITy.nat)
      (ITerm.lift (.tapp phi ITy.nat) (ITerm.natLit 0))) args) (ITerm.natLit vn)) :
    HasNormalForm IStep (applyIArgs (mkFApps (mkFTApps (FTerm.mk (ipc2J.mapSym .letSym)) [phi, b]) [x, y]) args)
      (ITerm.natLit ((1 + 2 * vu) + (xf + 1) * vn)) :=
  hasNormalForm_natLit_of_redStar_right (istepStar_applyIArgs (istepStar_ipc2J_let phi b x y) args)
    (eval_binOp_closedElim .plus hkb he
      (eval_binOp_closedElim .plus hkb he (eval_lift_closedElim hkb he (hasNormalForm_natLit_self 1))
        (eval_binOp_closedElim .mult hkb he (eval_lift_closedElim hkb he (hasNormalForm_natLit_self 2)) hvu))
      (eval_binOp_closedElim .mult hkb he
        (eval_lift_closedElim hkb he (hasNormalForm_binOp_nat .plus hxf (hasNormalForm_natLit_self 1))) hvn))

/-- Shared arithmetic inequality for `eps(case)`, `tapp(case)`, `pr1(case)`, and `pr2(case)`. -/
theorem ineq_2x_plus1_case (uf a b : Nat) :
    (2 + 3 * uf) + (uf + 1) * ((2 * a + 1) + (2 * b + 1)) < 2 * ((2 + 3 * uf) + (uf + 1) * (a + b)) + 1 := by
  have h1 : (uf + 1) * ((2 * a + 1) + (2 * b + 1)) = 2 * ((uf + 1) * (a + b)) + 2 * (uf + 1) := by
    rw [show (2 * a + 1) + (2 * b + 1) = 2 * (a + b) + 2 by omega, Nat.mul_add,
      <- Nat.mul_assoc, Nat.mul_comm (uf + 1) 2, Nat.mul_assoc]
  omega

/-- Shared strict-orientation step for `eps(case)`, `tapp(case)`, `pr1(case)`, and `pr2(case)`:
any eliminator `E` whose `IPC2` wrapper evaluates to `2 * v(E(x)) + 1` strictly decreases when
pushed inside `case`. -/
theorem strict_2x_plus1_case {D : List Kind} {G : List (TyCon ipc2TySig)}
    (C : IClosure D (G.map (interpTyCon ipc2TM))) {sig tau0 R_src T_src : TyCon ipc2TySig}
    {R T TE : ITy} (hkT : HasKind interpSig [] T .star) (hkTE : HasKind interpSig [] TE .star)
    {args : List IArg} (he : ClosedElim (nfBeta T hkT) args)
    {argsE : List IArg} (heE : ClosedElim (nfBeta TE hkTE) argsE)
    (hks : HasKind ipc2TySig D sig .star) (hkt : HasKind ipc2TySig D tau0 .star)
    (hR_eq : tySubst C.omega (interpTyCon ipc2TM R_src) = R)
    (hT_eq : tySubst C.omega (interpTyCon ipc2TM T_src) = T)
    {u s t : IPC2Term} (hu : IPC2HasType D G u (ipc2Or sig tau0))
    (hs : IPC2HasType D (sig :: G) s R_src) (ht : IPC2HasType D (tau0 :: G) t R_src)
    (op : IPC2Term -> IPC2Term) (E : ITerm -> ITerm)
    (hcong : forall x y, IStepStar x y -> IStepStar (E x) (E y))
    (hbin : forall bop x y, IStepStar (E (ITerm.binOp bop R x y)) (ITerm.binOp bop TE (E x) (E y)))
    (hlift : forall n, IStepStar (E (ITerm.lift R n)) (ITerm.lift TE n))
    (hE_ty : forall x, IsClosedITerm x R -> IsClosedITerm (E x) TE)
    (hopL : forall v,
      HasNormalForm IStep (applyIArgs (E (mkFApps (mkFTApps (FTerm.mk (ipc2J.mapSym .caseSym))
        [tySubst C.omega (interpTyCon ipc2TM sig), tySubst C.omega (interpTyCon ipc2TM tau0), R])
        [C.apply (interpTerm ipc2TM ipc2J u), C.apply (interpTerm ipc2TM ipc2J (FTerm.lam sig s)),
         C.apply (interpTerm ipc2TM ipc2J (FTerm.lam tau0 t))])) argsE) (ITerm.natLit v) ->
      HasNormalForm IStep (applyIArgs (C.apply (interpTerm ipc2TM ipc2J
        (op (ipc2Case sig tau0 R_src u (FTerm.lam sig s) (FTerm.lam tau0 t))))) args) (ITerm.natLit (2 * v + 1)))
    (hopR : forall {a : TyCon ipc2TySig} (p : IPreterm)
        (hp : HasType interpSig interpTermSig [] [] p (tySubst C.omega (interpTyCon ipc2TM a)))
        (x : IPC2Term) (v : Nat),
      HasNormalForm IStep (applyIArgs (E ((C.consTerm p hp).apply (interpTerm ipc2TM ipc2J x))) argsE)
        (ITerm.natLit v) ->
      HasNormalForm IStep (applyIArgs ((C.consTerm p hp).apply (interpTerm ipc2TM ipc2J (op x))) args)
        (ITerm.natLit (2 * v + 1))) :
    exists n1 n2,
      HasNormalForm IStep (applyIArgs (C.apply (interpTerm ipc2TM ipc2J
        (op (ipc2Case sig tau0 R_src u (FTerm.lam sig s) (FTerm.lam tau0 t))))) args) (ITerm.natLit n1) /\
      HasNormalForm IStep (applyIArgs (C.apply (interpTerm ipc2TM ipc2J
        (ipc2Case sig tau0 T_src u (FTerm.lam sig (op s)) (FTerm.lam tau0 (op t))))) args) (ITerm.natLit n2) /\
      n2 < n1 := by
  let sig' := tySubst C.omega (interpTyCon ipc2TM sig); let tau' := tySubst C.omega (interpTyCon ipc2TM tau0)
  have hks' := hasKind_tySubst (interpTyCon_hasKind ipc2TM hks) C.omega_closed
  have hkt' := hasKind_tySubst (interpTyCon_hasKind ipc2TM hkt) C.omega_closed
  have hu_cl : IsClosedITerm (C.apply (interpTerm ipc2TM ipc2J u)) (.tapp (.tapp ipc2ProdITy sig') tau') := by
    simpa only [tySubst_interpTyCon_ipc2Or] using C.apply_isClosed (lemma5_5_interpTerm_hasType ipc2TM ipc2J hu)
  have .intro p1 hp1 := isClosedITerm_iPi1 hks' hkt' hu_cl
  have .intro p2 hp2 := isClosedITerm_iPi2 hks' hkt' hu_cl
  let C1 := C.consTerm p1 hp1.2; let C2 := C.consTerm p2 hp2.2
  have hs1_cl : IsClosedITerm (C1.apply (interpTerm ipc2TM ipc2J s)) R := by
    simpa only [C1, IClosure.consTerm, hR_eq] using C1.apply_isClosed (lemma5_5_interpTerm_hasType ipc2TM ipc2J hs)
  have ht2_cl : IsClosedITerm (C2.apply (interpTerm ipc2TM ipc2J t)) R := by
    simpa only [C2, IClosure.consTerm, hR_eq] using C2.apply_isClosed (lemma5_5_interpTerm_hasType ipc2TM ipc2J ht)
  have .intro uf huf := czajka19_closed_nat_evaluates_to_unique_numeral
    (isClosedITerm_flatten (HasKind.tapp (HasKind.tapp ipc2ProdITy_kind hks') hkt') hu_cl)
  have .intro a ha := closedElim_eval_numeral hkTE heE (hE_ty _ hs1_cl)
  have .intro b hb := closedElim_eval_numeral hkTE heE (hE_ty _ ht2_cl)
  have hst1 := RedStar.single (istep_closure_interp_lam_app C s hp1.1 hp1.2)
  have hst2 := RedStar.single (istep_closure_interp_lam_app C t hp2.1 hp2.2)
  have hEcase := eval_ipc2J_case_pushed hkTE heE E hcong hbin hlift huf.1
    (hasNormalForm_natLit_of_redStar_right (istepStar_applyIArgs (hcong _ _ hst1) argsE) ha)
    (hasNormalForm_natLit_of_redStar_right (istepStar_applyIArgs (hcong _ _ hst2) argsE) hb)
  have hL := hopL _ hEcase
  have hr1 := hasNormalForm_natLit_of_redStar_right (istepStar_applyIArgs (RedStar.single
    (istep_closure_interp_lam_app C (op s) hp1.1 hp1.2)) args) (hopR p1 hp1.2 s a ha)
  have hr2 := hasNormalForm_natLit_of_redStar_right (istepStar_applyIArgs (RedStar.single
    (istep_closure_interp_lam_app C (op t) hp2.1 hp2.2)) args) (hopR p2 hp2.2 t b hb)
  have hR : HasNormalForm IStep (applyIArgs (C.apply (interpTerm ipc2TM ipc2J
      (ipc2Case sig tau0 T_src u (FTerm.lam sig (op s)) (FTerm.lam tau0 (op t))))) args)
      (ITerm.natLit ((2 + 3 * uf) + (uf + 1) * ((2 * a + 1) + (2 * b + 1)))) := by
    rw [ipc2Case, iclosure_apply_ipc2Sym]; dsimp only [List.map]; rw [hT_eq]
    exact eval_ipc2J_case hkT he huf.1 hr1 hr2
  exact Exists.intro _ (Exists.intro _ (And.intro hL (And.intro hR (ineq_2x_plus1_case uf a b))))

/-- Helper: if `x ~>* u + lift_ty(flatten_ty u)`, then `ClosedIGe ty x u`. -/
theorem closedIGe_of_red_plus_lift {ty : ITy} (hk : HasKind interpSig [] ty .star) {x u : ITerm}
    (hx : IsClosedITerm x ty) (hu : IsClosedITerm u ty)
    (hred : IStepStar x (ITerm.binOp .plus ty u (ITerm.lift ty (ITerm.flatten ty u)))) :
    ClosedIGe ty x u := by
  have hplus_ty := isClosedITerm_binOp (op := .plus) hk hu (isClosedITerm_lift hk (isClosedITerm_flatten hk hu))
  have hge := (lemma6_5_plus_ge hu (isClosedITerm_lift hk (isClosedITerm_flatten hk hu))).1.2.2
    (defaultClosure [] [] (fun _ _ h => by cases h))
  rw [tySubst_closed (hasKind_nil_isClosedTy hk) _, iclosure_apply_of_closed _ hplus_ty,
    iclosure_apply_of_closed _ hu] at hge
  exact closedOrd_comp (R1 := fun n m => m <= n) (R2 := fun n m => m <= n) (R3 := fun n m => m <= n)
    (fun _ _ _ a b => Nat.le_trans b a) (istepStar_implies_closedIEq hx hred).1 hge

/-- Helper: `case(u, y, z) >= y . pi1(u)` and `case(u, y, z) >= z . pi2(u)` (used for `case(case)`). -/
theorem closedIGe_ipc2J_case_branches {a b g : ITy} (hka : HasKind interpSig [] a .star)
    (hkb : HasKind interpSig [] b .star) (hkg : HasKind interpSig [] g .star) {u y z : ITerm}
    (hu : IsClosedITerm u (.tapp (.tapp ipc2ProdITy a) b)) (hy : IsClosedITerm y (.tarr a g))
    (hz : IsClosedITerm z (.tarr b g)) :
    ClosedIGe g (mkFApps (mkFTApps (FTerm.mk (ipc2J.mapSym .caseSym)) [a, b, g]) [u, y, z])
      (FTerm.app y (iPi1 a b u)) /\
    ClosedIGe g (mkFApps (mkFTApps (FTerm.mk (ipc2J.mapSym .caseSym)) [a, b, g]) [u, y, z])
      (FTerm.app z (iPi2 a b u)) := by
  have hkpr := HasKind.tapp (HasKind.tapp ipc2ProdITy_kind hka) hkb
  have ht1 := fterm_hasType_tapp (Exists.intro _ (And.intro rfl (ipc2J.mapSym_typed .caseSym))) hka
  simp only [ipc2PFSSig, mkForalls, mkArrs, interpTyCon, ipc2TM, ipc2Or, tySubst1, tySubst,
    upTySubst, consTy, tySubst_ipc2ProdITy] at ht1
  have ht2 := fterm_hasType_tapp ht1 hkb
  simp only [tySubst1, tySubst, upTySubst, consTy, tySubst_up_tyShift, tySubst_ipc2ProdITy,
    tySubst_consTy_tyShift] at ht2
  have ht3 := fterm_hasType_tapp ht2 hkg
  simp only [tySubst1, tySubst, consTy, tySubst_ipc2ProdITy, tySubst_consTy_tyShift] at ht3
  have hc_ty := fterm_hasType_app (fterm_hasType_app (fterm_hasType_app ht3 hu) hy) hz
  have hy1 := fterm_hasType_app hy (isClosedITerm_iPi1 hka hkb hu)
  have hz2 := fterm_hasType_app hz (isClosedITerm_iPi2 hka hkb hu)
  have hle_mul : forall uf v w, v <= (uf + 1) * (v + w) := fun uf v w =>
    Nat.le_trans (Nat.le_of_eq (Nat.one_mul v).symm)
      (Nat.le_trans (Nat.mul_le_mul_right v (Nat.succ_le_succ (Nat.zero_le uf)))
        (Nat.mul_le_mul_left _ (Nat.le_add_right v w)))
  refine And.intro (closedOrd_of_closedElim hc_ty hy1 (fun args he => by
      have .intro uf huf := czajka19_closed_nat_evaluates_to_unique_numeral (isClosedITerm_flatten hkpr hu)
      have .intro vy hvy := closedElim_eval_numeral hkg he hy1
      have .intro vz hvz := closedElim_eval_numeral hkg he hz2
      have := hle_mul uf vy vz
      exact Exists.intro _ (Exists.intro vy (And.intro (eval_ipc2J_case hkg he huf.1 hvy hvz)
        (And.intro hvy (by omega))))))
    (closedOrd_of_closedElim hc_ty hz2 (fun args he => by
      have .intro uf huf := czajka19_closed_nat_evaluates_to_unique_numeral (isClosedITerm_flatten hkpr hu)
      have .intro vy hvy := closedElim_eval_numeral hkg he hy1
      have .intro vz hvz := closedElim_eval_numeral hkg he hz2
      have := hle_mul uf vz vy; rw [Nat.add_comm vz vy] at this
      exact Exists.intro _ (Exists.intro vz (And.intro (eval_ipc2J_case hkg he huf.1 hvy hvz)
        (And.intro hvz (by omega))))))

/-- **Strict Orientation of All 21 Non-`let`-Permutation `IPC2` Rules (Czajka & Kop 2019, Section 7 /
Appendix B):** Every rule `(l, r)` in `ipc2CoreRules` (7 core beta rules, 7 `eps` contradiction
rules, and 7 `case`-permutation rules including `case(case)` and `@(case)`) satisfies
`PFSGt ipc2TM ipc2J D G tau l r`. -/
theorem ipc2_21_rules_strict {D : List Kind} {G : List (TyCon ipc2TySig)} {tau : TyCon ipc2TySig}
    {l r : IPC2Term} (h : ipc2CoreRules.mem D G tau l r) :
    PFSGt ipc2TM ipc2J D G tau l r := by
  have hlhs_ty := lemma5_5_interpTerm_hasType ipc2TM ipc2J (ipc2CoreRules.lhs_typed h)
  have hrhs_ty := lemma5_5_interpTerm_hasType ipc2TM ipc2J (ipc2CoreRules.rhs_typed h)
  refine And.intro hlhs_ty (And.intro hrhs_ty (fun C => ?_))
  have hclL := C.apply_isClosed hlhs_ty; have hclR := C.apply_isClosed hrhs_ty
  refine closedOrd_of_closedElim hclL hclR (fun args he => ?_)
  have hknat : HasKind interpSig [] ITy.nat .star := HasKind.tconst (S := interpSig) .nat
  let hkC {t k} (h0 : HasKind ipc2TySig D t k) := hasKind_tySubst (interpTyCon_hasKind ipc2TM h0) C.omega_closed
  let hcl {t s} (h0 : IPC2HasType D G s t) := C.apply_isClosed (lemma5_5_interpTerm_hasType ipc2TM ipc2J h0)
  let hT (t : TyCon ipc2TySig) := tySubst C.omega (interpTyCon ipc2TM t)
  let hI (s : IPC2Term) := C.apply (interpTerm ipc2TM ipc2J s)
  let hnf {s t : ITerm} {n : Nat} (h1 : IStepStar s t) (h2 : HasNormalForm IStep t (ITerm.natLit n)) :=
    hasNormalForm_natLit_of_redStar_right h1 h2
  let hnum {t} (h0 : IsClosedITerm t ITy.nat) := czajka19_closed_nat_evaluates_to_unique_numeral h0
  let prTy (a b : ITy) : ITy := .tapp (.tapp ipc2ProdITy a) b
  let hkPr {a b} (ha : HasKind interpSig [] a .star) (hb : HasKind interpSig [] b .star) :=
    HasKind.tapp (HasKind.tapp ipc2ProdITy_kind ha) hb
  let h21 {x n} (h0 : HasNormalForm IStep x (ITerm.natLit n)) :=
    hasNormalForm_binOp_nat .plus (hasNormalForm_binOp_nat .mult (hasNormalForm_natLit_self 2) h0)
      (hasNormalForm_natLit_self 1)
  match h with
  | .appBeta (sig := sig) (tau := tau0) (s := s) (t := t) hks hkt hs ht =>
      have hks' := hkC hks; have hkt' := hkC hkt
      have .intro vr hvr := closedElim_eval_numeral hkt' he hclR
      have .intro ff hff := hnum (isClosedITerm_flatten (HasKind.tarr hks' hkt') (hcl (fterm_hasType_lam_gen hks hs)))
      have .intro fy hfy := hnum (isClosedITerm_flatten hks' (hcl ht))
      have hstep : IStep (FTerm.app (hI (FTerm.lam sig s)) (hI t)) (hI (FTerm.tmSubst1 s t)) := by
        dsimp only [hI]; rw [interpTerm_lam, lemma5_6_interpTerm_tmSubst1]; exact istep_closure_lam_tmSubst1 C _ _ _
      rw [ipc2App, iclosure_apply_ipc2Sym]; dsimp only [List.map]
      exact Exists.intro _ (Exists.intro vr (And.intro
        (eval_ipc2J_app hkt' he (hnf (istepStar_applyIArgs (RedStar.single hstep) args) hvr) hff.1 hfy.1)
        (And.intro hvr (by omega))))
  | .tappBeta (sig := sig) (tau := tau0) (s := s) hks hkt hs =>
      let res' := hT (tySubst1 sig tau0); have hk_res' := hkC (hasKind_tySubst1 hks hkt)
      have hconv : TyConv interpSig (.tapp (hT (.tlam .star sig)) (hT tau0)) res' := by
        dsimp only [res', hT]; rw [lemma5_3_interpTyCon_tySubst1, tySubst_tySubst1]
        exact RedStar.single (Or.inl (TyBeta.beta .star _ _))
      have .intro vr hvr := closedElim_eval_numeral hk_res' he hclR
      have hstep : IStep (FTerm.tapp (hI (FTerm.tlam .star s)) (hT tau0)) (hI (FTerm.tmTySubst1 s tau0)) := by
        dsimp only [hI, hT]; rw [interpTerm_tlam, lemma5_6_interpTerm_tmTySubst1]
        induction (interpTerm ipc2TM ipc2J s) using Quotient.ind with | _ ps =>
          show IStep (FTerm.tapp (FTerm.tlam .star (FTerm.mk (tmSubst (fun i => tmTyShift (C.gamma i))
            (tmTySubst (upTySubst C.omega) ps)))) (hT tau0))
            (FTerm.mk (tmSubst C.gamma (tmTySubst C.omega (tmTySubst1 ps (interpTyCon ipc2TM tau0)))))
          have hsub : tmSubst C.gamma (tmTySubst C.omega (tmTySubst1 ps (interpTyCon ipc2TM tau0))) =
              tmTySubst1 (tmSubst (fun i => tmTyShift (C.gamma i)) (tmTySubst (upTySubst C.omega) ps)) (hT tau0) := by
            unfold tmTySubst1; rw [tmTySubst_tmSubst, tmTySubst_comp, tmTySubst_comp]
            have hg : (fun i => tmTySubst (consTy (hT tau0) TyCon.tvar) (tmTyShift (C.gamma i))) = C.gamma := by
              funext i; exact tmTySubst1_tmTyShift (C.gamma i) (hT tau0)
            have ho : (fun i => tySubst C.omega (consTy (interpTyCon ipc2TM tau0) TyCon.tvar i)) =
                (fun i => tySubst (consTy (hT tau0) TyCon.tvar) (upTySubst C.omega i)) := by
              funext i; cases i with | zero => rfl | succ j => exact (tySubst1_tyShift (C.omega j) _).symm
            rw [hg, ho]
          rw [hsub]; exact istep_betaTy .star _ _
      rw [ipc2TApp, iclosure_apply_ipc2Sym]; dsimp only [List.map]
      have h1 := istepStar_ipc2J_tapp (hT (.tlam .star sig)) (hT tau0) (hI (FTerm.tlam .star s))
      rw [iterm_binOp_tyConv .plus hconv, iterm_binOp_tyConv .mult hconv,
        iterm_lift_tyConv hconv, iterm_lift_tyConv hconv] at h1
      have hredL := RedStar.trans h1 (istepStar_binOp .plus res'
        (istepStar_binOp .mult res' (RedStar.refl _) (RedStar.single hstep)) (RedStar.refl _))
      exact Exists.intro (2 * vr + 1) (Exists.intro vr (And.intro
        (eval_2x_plus1_closedElim hk_res' he hredL hvr) (And.intro hvr (by omega))))
  | .pr1Pair (sig := sig) (tau := tau0) (s := s) (t := t) hks hkt hs ht =>
      have hks' := hkC hks; have hkt' := hkC hkt
      have .intro vs hvs := closedElim_eval_numeral hks' he hclR
      have .intro fs hfs := hnum (isClosedITerm_flatten hks' hclR)
      have .intro ft hft := hnum (isClosedITerm_flatten hkt' (hcl ht))
      simp only [ipc2Pr1, ipc2Pair, iclosure_apply_ipc2Sym, List.map]
      have hp_red := RedStar.trans (istepStar_appL _ (istepStar_tappL _
          (istepStar_ipc2J_pair (hT sig) (hT tau0) (hI s) (hI t))))
        (RedStar.trans (istepStar_iPi1_binOp .plus (hT sig) (hT tau0) _ _)
          (istepStar_binOp .plus (hT sig) (lemmaB_1_pi1_pair (hT sig) (hT tau0) _ _)
            (istepStar_iPi1_lift (hT sig) (hT tau0) _)))
      have hpi_nf := hnf (istepStar_applyIArgs hp_red args) (eval_binOp_closedElim .plus hks' he hvs
        (eval_lift_closedElim hks' he (hasNormalForm_binOp_nat .plus hfs.1 hft.1)))
      exact Exists.intro _ (Exists.intro vs (And.intro (eval_ipc2J_pr1 hks' he hpi_nf)
        (And.intro hvs (by dsimp only [BinOp.evalNat]; omega))))
  | .pr2Pair (sig := sig) (tau := tau0) (s := s) (t := t) hks hkt hs ht =>
      have hks' := hkC hks; have hkt' := hkC hkt
      have .intro vt hvt := closedElim_eval_numeral hkt' he hclR
      have .intro fs hfs := hnum (isClosedITerm_flatten hks' (hcl hs))
      have .intro ft hft := hnum (isClosedITerm_flatten hkt' hclR)
      simp only [ipc2Pr2, ipc2Pair, iclosure_apply_ipc2Sym, List.map]
      have hp_red := RedStar.trans (istepStar_appL _ (istepStar_tappL _
          (istepStar_ipc2J_pair (hT sig) (hT tau0) (hI s) (hI t))))
        (RedStar.trans (istepStar_iPi2_binOp .plus (hT sig) (hT tau0) _ _)
          (istepStar_binOp .plus (hT tau0) (lemmaB_1_pi2_pair (hT sig) (hT tau0) _ _)
            (istepStar_iPi2_lift (hT sig) (hT tau0) _)))
      have hpi_nf := hnf (istepStar_applyIArgs hp_red args) (eval_binOp_closedElim .plus hkt' he hvt
        (eval_lift_closedElim hkt' he (hasNormalForm_binOp_nat .plus hfs.1 hft.1)))
      exact Exists.intro _ (Exists.intro vt (And.intro (eval_ipc2J_pr2 hkt' he hpi_nf)
        (And.intro hvt (by dsimp only [BinOp.evalNat]; omega))))
  | .caseIn1 (sig := sig) (tau := tau0) (rho := rho) (u := u) (s := s) (t := t) hks hkt hkr hu hs ht =>
      have hks' := hkC hks; have hkt' := hkC hkt; have hkr' := hkC hkr
      let evR {x} (hx : IsClosedITerm x (hT rho)) := closedElim_eval_numeral hkr' he hx
      have hin_ty : IsClosedITerm (hI (ipc2In1 sig tau0 u)) (prTy (hT sig) (hT tau0)) := by
        simpa only [prTy, tySubst_interpTyCon_ipc2Or] using hcl (hasType_ipc2In1 hks hkt hu)
      have hs_cl := hcl (fterm_hasType_lam_gen hks hs); have ht_cl := hcl (fterm_hasType_lam_gen hkt ht)
      have hpi1_ge := closedIGe_of_red_plus_lift hks' (isClosedITerm_iPi1 hks' hkt' hin_ty) (hcl hu) (by
        dsimp only [hI, hT]; rw [ipc2In1, iclosure_apply_ipc2Sym]; dsimp only [List.map]
        exact RedStar.trans (istepStar_appL _ (istepStar_tappL _ (istepStar_ipc2J_in1 _ _ _)))
          (RedStar.trans (istepStar_iPi1_binOp .plus _ _ _ _)
            (istepStar_binOp .plus _ (lemmaB_1_pi1_pair _ _ _ _) (istepStar_iPi1_lift _ _ _))))
      have .intro vr hvr := evR hclR; have .intro uf huf := hnum (isClosedITerm_flatten (hkPr hks' hkt') hin_ty)
      have .intro v1 hv1 := evR (fterm_hasType_app hs_cl (isClosedITerm_iPi1 hks' hkt' hin_ty))
      have .intro v2 hv2 := evR (fterm_hasType_app ht_cl (isClosedITerm_iPi2 hks' hkt' hin_ty))
      have hstep_u : IStep (FTerm.app (hI (FTerm.lam sig s)) (hI u)) (hI (FTerm.tmSubst1 s u)) := by
        dsimp only [hI]; rw [interpTerm_lam, lemma5_6_interpTerm_tmSubst1]; exact istep_closure_lam_tmSubst1 C _ _ _
      have hle := closedIGe_eval_le hkr' (closedIGe_app_right hs_cl hpi1_ge) he hv1
        (hnf (istepStar_applyIArgs (RedStar.single hstep_u) args) hvr)
      have hm : vr <= (uf + 1) * (v1 + v2) := Nat.le_trans hle (Nat.le_trans (Nat.le_of_eq (Nat.one_mul v1).symm)
        (Nat.le_trans (Nat.mul_le_mul_right v1 (Nat.succ_le_succ (Nat.zero_le uf)))
          (Nat.mul_le_mul_left _ (Nat.le_add_right v1 v2))))
      rw [ipc2Case, iclosure_apply_ipc2Sym]; dsimp only [List.map]
      exact Exists.intro _ (Exists.intro vr (And.intro (eval_ipc2J_case hkr' he huf.1 hv1 hv2)
        (And.intro hvr (by omega))))
  | .caseIn2 (sig := sig) (tau := tau0) (rho := rho) (u := u) (s := s) (t := t) hks hkt hkr hu hs ht =>
      have hks' := hkC hks; have hkt' := hkC hkt; have hkr' := hkC hkr
      let evR {x} (hx : IsClosedITerm x (hT rho)) := closedElim_eval_numeral hkr' he hx
      have hin_ty : IsClosedITerm (hI (ipc2In2 sig tau0 u)) (prTy (hT sig) (hT tau0)) := by
        simpa only [prTy, tySubst_interpTyCon_ipc2Or] using hcl (hasType_ipc2In2 hks hkt hu)
      have hs_cl := hcl (fterm_hasType_lam_gen hks hs); have ht_cl := hcl (fterm_hasType_lam_gen hkt ht)
      have hpi2_ge := closedIGe_of_red_plus_lift hkt' (isClosedITerm_iPi2 hks' hkt' hin_ty) (hcl hu) (by
        dsimp only [hI, hT]; rw [ipc2In2, iclosure_apply_ipc2Sym]; dsimp only [List.map]
        exact RedStar.trans (istepStar_appL _ (istepStar_tappL _ (istepStar_ipc2J_in2 _ _ _)))
          (RedStar.trans (istepStar_iPi2_binOp .plus _ _ _ _)
            (istepStar_binOp .plus _ (lemmaB_1_pi2_pair _ _ _ _) (istepStar_iPi2_lift _ _ _))))
      have .intro vr hvr := evR hclR; have .intro uf huf := hnum (isClosedITerm_flatten (hkPr hks' hkt') hin_ty)
      have .intro v1 hv1 := evR (fterm_hasType_app hs_cl (isClosedITerm_iPi1 hks' hkt' hin_ty))
      have .intro v2 hv2 := evR (fterm_hasType_app ht_cl (isClosedITerm_iPi2 hks' hkt' hin_ty))
      have hstep_u : IStep (FTerm.app (hI (FTerm.lam tau0 t)) (hI u)) (hI (FTerm.tmSubst1 t u)) := by
        dsimp only [hI]; rw [interpTerm_lam, lemma5_6_interpTerm_tmSubst1]; exact istep_closure_lam_tmSubst1 C _ _ _
      have hle := closedIGe_eval_le hkr' (closedIGe_app_right ht_cl hpi2_ge) he hv2
        (hnf (istepStar_applyIArgs (RedStar.single hstep_u) args) hvr)
      have hm : vr <= (uf + 1) * (v1 + v2) := Nat.le_trans hle (Nat.le_trans (Nat.le_of_eq (Nat.one_mul v2).symm)
        (Nat.le_trans (Nat.mul_le_mul_right v2 (Nat.succ_le_succ (Nat.zero_le uf)))
          (Nat.mul_le_mul_left _ (Nat.le_add_left v2 v1))))
      rw [ipc2Case, iclosure_apply_ipc2Sym]; dsimp only [List.map]
      exact Exists.intro _ (Exists.intro vr (And.intro (eval_ipc2J_case hkr' he huf.1 hv1 hv2)
        (And.intro hvr (by omega))))
  | .letExt (phi := phi) (tau := tau0) (rho := rho) (s := s) (t := t) hkp hkt hkr hs ht =>
      have hkp' := hkC hkp; have hkt' := hkC hkt; have hkr' := hkC hkr
      have hext_ty : IsClosedITerm (hI (ipc2Ext phi tau0 s)) (.tapp ipc2ExITy (hT phi)) := by
        simpa only [tySubst_interpTyCon_ipc2Ex] using hcl (hasType_ipc2Ext hkp hkt hs)
      let k' := hI (FTerm.tlam .star (FTerm.lam (.tapp (tyShift phi) (.tvar 0)) t))
      have hk_ty : IsClosedITerm k'
          (.tforall .star (.tarr (.tapp (tyShift (hT phi)) (.tvar 0)) (tyShift (hT rho)))) := by
        have hlt := fterm_hasType_lam_gen (HasKind.tapp (hasKind_tyShift hkp) (HasKind.tvar rfl)) ht
        simpa only [interpTyCon, interpTyCon_tyShift, tySubst, upTySubst, tySubst_up_tyShift] using
          hcl (fterm_hasType_tlam_gen hlt)
      have hknat_cl : IsClosedITerm (FTerm.app (FTerm.tapp k' ITy.nat)
          (ITerm.lift (.tapp (hT phi) ITy.nat) (ITerm.natLit 0))) (hT rho) := by
        have h1 := fterm_hasType_tapp hk_ty hknat; simp only [tySubst1, tySubst, consTy, tySubst_consTy_tyShift] at h1
        exact fterm_hasType_app h1 (isClosedITerm_lift (HasKind.tapp hkp' hknat) (isClosedITerm_natLit 0))
      have hks_red : IStepStar (FTerm.app (FTerm.tapp k' (hT tau0)) (hI s))
          (hI (FTerm.tmSubst1 (FTerm.tmTySubst1 t tau0) s)) := by
        dsimp only [k', hI, hT]
        rw [interpTerm_tlam, interpTerm_lam, lemma5_6_interpTerm_tmSubst1, lemma5_6_interpTerm_tmTySubst1]
        induction (interpTerm ipc2TM ipc2J t) using Quotient.ind with | _ pt =>
          induction (interpTerm ipc2TM ipc2J s) using Quotient.ind with | _ ps =>
            have h1 := istepStar_appL (FTerm.mk (tmSubst C.gamma (tmTySubst C.omega ps)))
              (RedStar.single (istep_betaTy .star (FTerm.mk (.lam
                (tySubst (upTySubst C.omega) (interpTyCon ipc2TM (.tapp (tyShift phi) (.tvar 0))))
                (tmSubst (upTmSubst (fun i => tmTyShift (C.gamma i))) (tmTySubst (upTySubst C.omega) pt)))) (hT tau0)))
            rw [fterm_tmTySubst1_mk] at h1
            have h2 := RedStar.single (istep_betaTm
              (tySubst1 (tySubst (upTySubst C.omega) (interpTyCon ipc2TM (.tapp (tyShift phi) (.tvar 0)))) (hT tau0))
              (FTerm.mk (tmTySubst1 (tmSubst (upTmSubst (fun i => tmTyShift (C.gamma i)))
                (tmTySubst (upTySubst C.omega) pt)) (hT tau0))) (FTerm.mk (tmSubst C.gamma (tmTySubst C.omega ps))))
            rw [fterm_tmSubst1_mk] at h2
            have hsub : tmSubst1 (tmTySubst1 (tmSubst (upTmSubst (fun i => tmTyShift (C.gamma i)))
                  (tmTySubst (upTySubst C.omega) pt)) (hT tau0)) (tmSubst C.gamma (tmTySubst C.omega ps)) =
                tmSubst C.gamma (tmTySubst C.omega (tmSubst1 (tmTySubst1 pt (interpTyCon ipc2TM tau0)) ps)) := by
              unfold tmSubst1 tmTySubst1
              rw [tmTySubst_tmSubst, tmTySubst_comp, tmSubst_comp, tmTySubst_tmSubst, tmTySubst_comp, tmSubst_comp]
              have ho : (fun i => tySubst (consTy (hT tau0) TyCon.tvar) (upTySubst C.omega i)) =
                  (fun i => tySubst C.omega (consTy (interpTyCon ipc2TM tau0) TyCon.tvar i)) := by
                funext i; cases i with | zero => rfl | succ j => exact tySubst1_tyShift (C.omega j) (hT tau0)
              have hg : (fun i => tmSubst (consTm (tmSubst C.gamma (tmTySubst C.omega ps)) Preterm.var)
                    (tmTySubst (consTy (hT tau0) TyCon.tvar) (upTmSubst (fun j => tmTyShift (C.gamma j)) i))) =
                  (fun i => tmSubst C.gamma (tmTySubst C.omega (consTm ps Preterm.var i))) := by
                funext i; cases i with
                | zero => rfl
                | succ j =>
                    simp only [upTmSubst, consTm, tmShift, tmTySubst_tmRename, tmSubst_tmRename]
                    rw [tmSubst_var]; exact tmTySubst1_tmTyShift (C.gamma j) (hT tau0)
              rw [ho, hg]
            rw [hsub] at h2; exact RedStar.trans h1 h2
      have hunp_red : IStepStar (iUnpack (hT phi) (hT rho) (hI (ipc2Ext phi tau0 s)) k')
          (ITerm.binOp .plus (hT rho) (hI (FTerm.tmSubst1 (FTerm.tmTySubst1 t tau0) s))
            (ITerm.lift (hT rho) (ITerm.flatten (.tapp (hT phi) (hT tau0)) (hI s)))) := by
        dsimp only [hI, hT]; rw [ipc2Ext, iclosure_apply_ipc2Sym]; dsimp only [List.map]
        exact RedStar.trans (istepStar_appL _ (istepStar_tappL _ (istepStar_ipc2J_ext _ _ _)))
          (RedStar.trans (istepStar_iUnpack_binOp .plus _ _ _ _ _) (istepStar_binOp .plus _
            (RedStar.trans (lemmaB_1_unpack_pack _ _ _ _ _) hks_red) (istepStar_iUnpack_lift _ _ _ _)))
      have .intro vr hvr := closedElim_eval_numeral hkr' he hclR
      have .intro fs hfs := hnum (isClosedITerm_flatten (HasKind.tapp hkp' hkt') (hcl hs))
      have .intro xf hxf := hnum (isClosedITerm_flatten (HasKind.tapp ipc2ExITy_kind hkp') hext_ty)
      have .intro vn hvn := closedElim_eval_numeral hkr' he hknat_cl
      have hvu := hnf (istepStar_applyIArgs hunp_red args)
        (eval_binOp_closedElim .plus hkr' he hvr (eval_lift_closedElim hkr' he hfs.1))
      rw [ipc2Let, iclosure_apply_ipc2Sym]; dsimp only [List.map]
      exact Exists.intro _ (Exists.intro vr (And.intro (eval_ipc2J_let hkr' he hxf.1 hvu hvn)
        (And.intro hvr (by dsimp only [BinOp.evalNat]; omega))))
  | .epsEps (tau := tau0) (s := s) hkt hs =>
      have hkt' := hkC hkt; have .intro vs hvs := hnum (hcl hs)
      simp only [ipc2Eps, iclosure_apply_ipc2Sym, List.map]
      exact Exists.intro _ (Exists.intro (2 * vs + 1) (And.intro
        (eval_ipc2J_eps hkt' he (eval_ipc2J_eps hknat (closedElim_nfBeta_nat hknat) hvs.1))
        (And.intro (eval_ipc2J_eps hkt' he hvs.1) (by omega))))
  | .pr1Eps (sig := sig) (tau := tau0) (s := s) hks hkt hs =>
      have hks' := hkC hks; have .intro vs hvs := hnum (hcl hs)
      simp only [ipc2Pr1, ipc2Eps, iclosure_apply_ipc2Sym, List.map]
      have hpi_red : IStepStar (iPi1 (hT sig) (hT tau0) (mkFApps (mkFTApps (FTerm.mk (ipc2J.mapSym .epsSym))
          [hT (ipc2And sig tau0)]) [hI s]))
          (ITerm.lift (hT sig) (ITerm.binOp .plus ITy.nat
            (ITerm.binOp .mult ITy.nat (ITerm.natLit 2) (hI s)) (ITerm.natLit 1))) := by
        dsimp only [hT]; rw [tySubst_interpTyCon_ipc2And]
        exact RedStar.trans (istepStar_appL _ (istepStar_tappL _ (istepStar_ipc2J_eps _ _))) (istepStar_iPi1_lift _ _ _)
      have hpi_nf := hnf (istepStar_applyIArgs hpi_red args) (eval_lift_closedElim hks' he (h21 hvs.1))
      exact Exists.intro _ (Exists.intro (2 * vs + 1) (And.intro (eval_ipc2J_pr1 hks' he hpi_nf)
        (And.intro (eval_ipc2J_eps hks' he hvs.1) (by dsimp only [BinOp.evalNat]; omega))))
  | .pr2Eps (sig := sig) (tau := tau0) (s := s) hks hkt hs =>
      have hkt' := hkC hkt; have .intro vs hvs := hnum (hcl hs)
      simp only [ipc2Pr2, ipc2Eps, iclosure_apply_ipc2Sym, List.map]
      have hpi_red : IStepStar (iPi2 (hT sig) (hT tau0) (mkFApps (mkFTApps (FTerm.mk (ipc2J.mapSym .epsSym))
          [hT (ipc2And sig tau0)]) [hI s]))
          (ITerm.lift (hT tau0) (ITerm.binOp .plus ITy.nat
            (ITerm.binOp .mult ITy.nat (ITerm.natLit 2) (hI s)) (ITerm.natLit 1))) := by
        dsimp only [hT]; rw [tySubst_interpTyCon_ipc2And]
        exact RedStar.trans (istepStar_appL _ (istepStar_tappL _ (istepStar_ipc2J_eps _ _))) (istepStar_iPi2_lift _ _ _)
      have hpi_nf := hnf (istepStar_applyIArgs hpi_red args) (eval_lift_closedElim hkt' he (h21 hvs.1))
      exact Exists.intro _ (Exists.intro (2 * vs + 1) (And.intro (eval_ipc2J_pr2 hkt' he hpi_nf)
        (And.intro (eval_ipc2J_eps hkt' he hvs.1) (by dsimp only [BinOp.evalNat]; omega))))
  | .appEps (sig := sig) (tau := tau0) (s := s) (t := t) hks hkt hs ht =>
      have hks' := hkC hks; have hkt' := hkC hkt; have .intro vs hvs := hnum (hcl hs)
      have .intro fe hfe := hnum (isClosedITerm_flatten (HasKind.tarr hks' hkt')
        (hcl (hasType_ipc2Eps (HasKind.tarr hks hkt) hs)))
      have .intro ft hft := hnum (isClosedITerm_flatten hks' (hcl ht))
      have happ_red : IStepStar (FTerm.app (hI (ipc2Eps (.tarr sig tau0) s)) (hI t))
          (ITerm.lift (hT tau0) (ITerm.binOp .plus ITy.nat
            (ITerm.binOp .mult ITy.nat (ITerm.natLit 2) (hI s)) (ITerm.natLit 1))) := by
        dsimp only [hI]; rw [ipc2Eps, iclosure_apply_ipc2Sym]; dsimp only [List.map]
        exact RedStar.trans (istepStar_appL _ (istepStar_ipc2J_eps _ _)) (istepStar_lift_app _ _ _ _)
      have happ_nf := hnf (istepStar_applyIArgs happ_red args) (eval_lift_closedElim hkt' he (h21 hvs.1))
      rw [ipc2App, iclosure_apply_ipc2Sym]; dsimp only [List.map]
      exact Exists.intro _ (Exists.intro (2 * vs + 1) (And.intro (eval_ipc2J_app hkt' he happ_nf hfe.1 hft.1)
        (And.intro (by rw [ipc2Eps, iclosure_apply_ipc2Sym]; dsimp only [List.map]; exact eval_ipc2J_eps hkt' he hvs.1)
          (by dsimp only [BinOp.evalNat]; omega))))
  | .tappEps (phi := phi) (tau := tau0) (s := s) hkp hkt hs =>
      have hkpt' := HasKind.tapp (hkC hkp) (hkC hkt); have .intro vs hvs := hnum (hcl hs)
      have hta_red : IStepStar (FTerm.tapp (hI (ipc2Eps (ipc2ForallAppTy phi) s)) (hT tau0))
          (ITerm.lift (.tapp (hT phi) (hT tau0)) (ITerm.binOp .plus ITy.nat
            (ITerm.binOp .mult ITy.nat (ITerm.natLit 2) (hI s)) (ITerm.natLit 1))) := by
        dsimp only [hI, hT]; rw [ipc2Eps, iclosure_apply_ipc2Sym]; dsimp only [List.map]
        simp only [ipc2ForallAppTy, interpTyCon, interpTyCon_tyShift, tySubst, upTySubst, tySubst_up_tyShift]
        have h1 := istepStar_lift_tapp .star (.tapp (tyShift (hT phi)) (.tvar 0)) (hT tau0)
          (ITerm.binOp .plus ITy.nat (ITerm.binOp .mult ITy.nat (ITerm.natLit 2) (hI s)) (ITerm.natLit 1))
        simp only [tySubst1, tySubst, consTy, tySubst_consTy_tyShift] at h1
        exact RedStar.trans (istepStar_tappL _ (istepStar_ipc2J_eps _ _)) h1
      have hta_nf := hnf (istepStar_applyIArgs hta_red args) (eval_lift_closedElim hkpt' he (h21 hvs.1))
      rw [ipc2TApp, iclosure_apply_ipc2Sym]; dsimp only [List.map]
      exact Exists.intro _ (Exists.intro (2 * vs + 1) (And.intro (eval_ipc2J_tapp hkpt' he hta_nf)
        (And.intro (by rw [ipc2Eps, iclosure_apply_ipc2Sym]; dsimp only [List.map]; exact eval_ipc2J_eps hkpt' he hvs.1)
          (by dsimp only [BinOp.evalNat]; omega))))
  | .caseEps (sig := sig) (tau := tau0) (rho := rho) (u := u) (s := s) (t := t) hks hkt hkr hu hs ht =>
      have hks' := hkC hks; have hkt' := hkC hkt; have hkr' := hkC hkr; have hkpr' := hkPr hks' hkt'
      have heps_ty : IsClosedITerm (hI (ipc2Eps (ipc2Or sig tau0) u)) (prTy (hT sig) (hT tau0)) := by
        simpa only [prTy, tySubst_interpTyCon_ipc2Or] using hcl (hasType_ipc2Eps (hasKind_ipc2Or hks hkt) hu)
      have .intro vu hvu := hnum (hcl hu); have .intro sp hsp := exists_flatten_closedElim hkpr'
      have .intro v1 hv1 := closedElim_eval_numeral hkr' he
        (fterm_hasType_app (hcl (fterm_hasType_lam_gen hks hs)) (isClosedITerm_iPi1 hks' hkt' heps_ty))
      have .intro v2 hv2 := closedElim_eval_numeral hkr' he
        (fterm_hasType_app (hcl (fterm_hasType_lam_gen hkt ht)) (isClosedITerm_iPi2 hks' hkt' heps_ty))
      have hfl_nf : HasNormalForm IStep (ITerm.flatten (prTy (hT sig) (hT tau0))
          (hI (ipc2Eps (ipc2Or sig tau0) u))) (ITerm.natLit (2 * vu + 1)) := by
        dsimp only [prTy, hI, hT]; simp only [ipc2Eps, iclosure_apply_ipc2Sym, List.map, tySubst_interpTyCon_ipc2Or]
        exact hnf (hsp.2 _) (eval_ipc2J_eps hkpr' hsp.1 hvu.1)
      rw [ipc2Case, iclosure_apply_ipc2Sym]; dsimp only [List.map]
      exact Exists.intro _ (Exists.intro (2 * vu + 1) (And.intro (eval_ipc2J_case hkr' he hfl_nf hv1 hv2)
        (And.intro (by rw [ipc2Eps, iclosure_apply_ipc2Sym]; dsimp only [List.map]; exact eval_ipc2J_eps hkr' he hvu.1)
          (by omega))))
  | .letEps (phi := phi) (rho := rho) (s := s) (t := t) hkp hkr hs ht =>
      have hkp' := hkC hkp; have hkr' := hkC hkr; have hkex' := HasKind.tapp ipc2ExITy_kind hkp'
      let k' := hI (FTerm.tlam .star (FTerm.lam (.tapp (tyShift phi) (.tvar 0)) t))
      have hk_ty : IsClosedITerm k'
          (.tforall .star (.tarr (.tapp (tyShift (hT phi)) (.tvar 0)) (tyShift (hT rho)))) := by
        have hlt := fterm_hasType_lam_gen (HasKind.tapp (hasKind_tyShift hkp) (HasKind.tvar rfl)) ht
        simpa only [interpTyCon, interpTyCon_tyShift, tySubst, upTySubst, tySubst_up_tyShift] using
          hcl (fterm_hasType_tlam_gen hlt)
      have hknat_cl : IsClosedITerm (FTerm.app (FTerm.tapp k' ITy.nat)
          (ITerm.lift (.tapp (hT phi) ITy.nat) (ITerm.natLit 0))) (hT rho) := by
        have h1 := fterm_hasType_tapp hk_ty hknat; simp only [tySubst1, tySubst, consTy, tySubst_consTy_tyShift] at h1
        exact fterm_hasType_app h1 (isClosedITerm_lift (HasKind.tapp hkp' hknat) (isClosedITerm_natLit 0))
      have .intro vs hvs := hnum (hcl hs); have .intro sp hsp := exists_flatten_closedElim hkex'
      have .intro vn hvn := closedElim_eval_numeral hkr' he hknat_cl
      have hfl_nf : HasNormalForm IStep (ITerm.flatten (.tapp ipc2ExITy (hT phi))
          (hI (ipc2Eps (ipc2Ex phi) s))) (ITerm.natLit (2 * vs + 1)) := by
        dsimp only [hI, hT]; simp only [ipc2Eps, iclosure_apply_ipc2Sym, List.map, tySubst_interpTyCon_ipc2Ex]
        exact hnf (hsp.2 _) (eval_ipc2J_eps hkex' hsp.1 hvs.1)
      have hunp_red : IStepStar (iUnpack (hT phi) (hT rho) (hI (ipc2Eps (ipc2Ex phi) s)) k')
          (ITerm.lift (hT rho) (ITerm.binOp .plus ITy.nat
            (ITerm.binOp .mult ITy.nat (ITerm.natLit 2) (hI s)) (ITerm.natLit 1))) := by
        dsimp only [hI, hT]; simp only [ipc2Eps, iclosure_apply_ipc2Sym, List.map, tySubst_interpTyCon_ipc2Ex]
        exact RedStar.trans (istepStar_appL _ (istepStar_tappL _ (istepStar_ipc2J_eps _ _)))
          (istepStar_iUnpack_lift _ _ _ _)
      have hvu := hnf (istepStar_applyIArgs hunp_red args) (eval_lift_closedElim hkr' he (h21 hvs.1))
      rw [ipc2Let, iclosure_apply_ipc2Sym]; dsimp only [List.map]
      exact Exists.intro _ (Exists.intro (2 * vs + 1) (And.intro (eval_ipc2J_let hkr' he hfl_nf hvu hvn)
        (And.intro (by rw [ipc2Eps, iclosure_apply_ipc2Sym]; dsimp only [List.map]; exact eval_ipc2J_eps hkr' he hvs.1)
          (by dsimp only [BinOp.evalNat]; omega))))
  | .epsCase (sig := sig) (tau := tau0) (rho := rho) (u := u) (s := s) (t := t) hks hkt hkr hu hs ht =>
      have hkr' := hkC hkr
      exact strict_2x_plus1_case C hkr' hknat he (closedElim_nfBeta_nat hknat) hks hkt rfl rfl hu hs ht
        (ipc2Eps rho) (fun q => q) (fun _ _ h => h) (fun _ _ _ => RedStar.refl _) (fun _ => RedStar.refl _)
        (fun _ h => h)
        (fun _ hv => by
          simp only [ipc2Eps, ipc2Case, iclosure_apply_ipc2Sym, List.map]; exact eval_ipc2J_eps hkr' he hv)
        (fun _ _ _ _ hv => by
          rw [ipc2Eps, iclosure_apply_ipc2Sym]; dsimp only [List.map]; exact eval_ipc2J_eps hkr' he hv)
  | .appCase (sig := sig) (tau := tau0) (rho := rho) (pi := pi) (u := u) (s := s) (t := t) (v := v)
      hks hkt hkr hkp hu hs ht hv =>
      have hks' := hkC hks; have hkt' := hkC hkt; have hkr' := hkC hkr; have hkp' := hkC hkp
      have hu_cl : IsClosedITerm (hI u) (prTy (hT sig) (hT tau0)) := by
        simpa only [prTy, tySubst_interpTyCon_ipc2Or] using hcl hu
      have .intro p1 hp1 := isClosedITerm_iPi1 hks' hkt' hu_cl
      have .intro p2 hp2 := isClosedITerm_iPi2 hks' hkt' hu_cl
      let C1 := C.consTerm p1 hp1.2; let C2 := C.consTerm p2 hp2.2
      have hs1_cl : IsClosedITerm (C1.apply (interpTerm ipc2TM ipc2J s)) (.tarr (hT rho) (hT pi)) :=
        C1.apply_isClosed (lemma5_5_interpTerm_hasType ipc2TM ipc2J hs)
      have ht2_cl : IsClosedITerm (C2.apply (interpTerm ipc2TM ipc2J t)) (.tarr (hT rho) (hT pi)) :=
        C2.apply_isClosed (lemma5_5_interpTerm_hasType ipc2TM ipc2J ht)
      have .intro uf huf := hnum (isClosedITerm_flatten (hkPr hks' hkt') hu_cl)
      have .intro fv hfv := hnum (isClosedITerm_flatten hkr' (hcl hv))
      have .intro sv hsv := closedElim_eval_numeral hkp' he (fterm_hasType_app hs1_cl (hcl hv))
      have .intro tv htv := closedElim_eval_numeral hkp' he (fterm_hasType_app ht2_cl (hcl hv))
      have .intro sp hsp := exists_flatten_closedElim (HasKind.tarr hkr' hkp')
      have .intro fs hfs := closedElim_eval_numeral (HasKind.tarr hkr' hkp') hsp.1 hs1_cl
      have .intro ft hft := closedElim_eval_numeral (HasKind.tarr hkr' hkp') hsp.1 ht2_cl
      have hst1 := RedStar.single (istep_closure_interp_lam_app C s hp1.1 hp1.2)
      have hst2 := RedStar.single (istep_closure_interp_lam_app C t hp2.1 hp2.2)
      simp only [ipc2App, ipc2Case, iclosure_apply_ipc2Sym, List.map]
      have hflA := hnf (hsp.2 _) (eval_ipc2J_case (HasKind.tarr hkr' hkp') hsp.1 huf.1
        (hnf (istepStar_applyIArgs hst1 sp) hfs) (hnf (istepStar_applyIArgs hst2 sp) hft))
      have hAv := eval_ipc2J_case_pushed (R := .tarr (hT rho) (hT pi)) hkp' he (fun q => FTerm.app q (hI v))
        (fun _ _ h => istepStar_appL _ h) (fun op x y => istepStar_binOp_app op (hT rho) (hT pi) x y _)
        (fun n => istepStar_lift_app (hT rho) (hT pi) n _) huf.1
        (hnf (istepStar_applyIArgs (istepStar_appL _ hst1) args) hsv)
        (hnf (istepStar_applyIArgs (istepStar_appL _ hst2) args) htv)
      have hL := eval_ipc2J_app hkp' he hAv hflA hfv.1
      have hr1 := hnf (istepStar_applyIArgs (RedStar.single
        (istep_closure_interp_lam_app C (ipc2App rho pi s (ftermTmShift v)) hp1.1 hp1.2)) args)
        (by rw [ipc2App, iclosure_apply_ipc2Sym]; dsimp only [List.map]
            rw [interpTerm_ftermTmShift, iclosure_consTerm_apply_shift]
            exact eval_ipc2J_app hkp' he hsv (hnf (hsp.2 _) hfs) hfv.1)
      have hr2 := hnf (istepStar_applyIArgs (RedStar.single
        (istep_closure_interp_lam_app C (ipc2App rho pi t (ftermTmShift v)) hp2.1 hp2.2)) args)
        (by rw [ipc2App, iclosure_apply_ipc2Sym]; dsimp only [List.map]
            rw [interpTerm_ftermTmShift, iclosure_consTerm_apply_shift]
            exact eval_ipc2J_app hkp' he htv (hnf (hsp.2 _) hft) hfv.1)
      have hR := eval_ipc2J_case hkp' he huf.1 hr1 hr2
      have hineq : (2 + 3 * uf) + (uf + 1) * ((2 * sv + ((fv + fs * fv) + 1)) + (2 * tv + ((fv + ft * fv) + 1))) <
          2 * ((2 + 3 * uf) + (uf + 1) * (sv + tv)) +
          ((fv + ((2 + 3 * uf) + (uf + 1) * (fs + ft)) * fv) + 1) := by
        have h1 : (uf + 1) * ((2 * sv + ((fv + fs * fv) + 1)) + (2 * tv + ((fv + ft * fv) + 1))) =
            2 * ((uf + 1) * (sv + tv)) + (uf + 1) * (fs + ft) * fv + 2 * (uf + 1) * fv + 2 * (uf + 1) := by
          rw [show (2 * sv + ((fv + fs * fv) + 1)) + (2 * tv + ((fv + ft * fv) + 1)) =
            2 * (sv + tv) + (fs + ft) * fv + 2 * fv + 2 by rw [Nat.add_mul]; omega]
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, <- Nat.mul_assoc (uf + 1) 2 (sv + tv),
            <- Nat.mul_assoc (uf + 1) 2 fv, Nat.mul_comm (uf + 1) 2,
            Nat.mul_assoc 2 (uf + 1) (sv + tv), <- Nat.mul_assoc (uf + 1) (fs + ft) fv]
        have h2 := Nat.add_mul (2 + 3 * uf) ((uf + 1) * (fs + ft)) fv
        have h3 : 2 * (uf + 1) * fv <= (2 + 3 * uf) * fv := Nat.mul_le_mul_right fv (by omega)
        omega
      exact Exists.intro _ (Exists.intro _ (And.intro hL (And.intro hR hineq)))
  | .tappCase (sig := sig) (tau := tau0) (phi := phi) (pi := pi) (u := u) (s := s) (t := t)
      hks hkt hkp hkpi hu hs ht =>
      have hkpp' := HasKind.tapp (hkC hkp) (hkC hkpi)
      have hfa_eq : tySubst C.omega (interpTyCon ipc2TM (ipc2ForallAppTy phi)) =
          .tforall .star (.tapp (tyShift (hT phi)) (.tvar 0)) := by
        simp only [ipc2ForallAppTy, interpTyCon, interpTyCon_tyShift, tySubst, upTySubst,
          tySubst_up_tyShift]; rfl
      exact strict_2x_plus1_case C hkpp' hkpp' he he hks hkt hfa_eq rfl hu hs ht (ipc2TApp phi pi)
        (fun q => FTerm.tapp q (hT pi)) (fun _ _ h => istepStar_tappL _ h)
        (fun op x y => by simpa only [tySubst1, tySubst, consTy, tySubst_consTy_tyShift] using
          istepStar_binOp_tapp op .star (.tapp (tyShift (hT phi)) (.tvar 0)) (hT pi) x y)
        (fun n => by simpa only [tySubst1, tySubst, consTy, tySubst_consTy_tyShift] using
          istepStar_lift_tapp .star (.tapp (tyShift (hT phi)) (.tvar 0)) (hT pi) n)
        (fun _ hx => by
          simpa only [tySubst1, tySubst, consTy, tySubst_consTy_tyShift] using fterm_hasType_tapp hx (hkC hkpi))
        (fun _ hv => by
          simp only [ipc2TApp, ipc2Case, iclosure_apply_ipc2Sym, List.map]; rw [hfa_eq]
          exact eval_ipc2J_tapp hkpp' he hv)
        (fun _ _ _ _ hv => by
          rw [ipc2TApp, iclosure_apply_ipc2Sym]; dsimp only [List.map]; exact eval_ipc2J_tapp hkpp' he hv)
  | .pr1Case (sig := sig) (tau := tau0) (rho := rho) (pi := pi) (u := u) (s := s) (t := t)
      hks hkt hkr hkp hu hs ht =>
      have hkr' := hkC hkr; have hpr_eq := tySubst_interpTyCon_ipc2And C.omega rho pi
      exact strict_2x_plus1_case C hkr' hkr' he he hks hkt hpr_eq rfl hu hs ht (ipc2Pr1 rho pi)
        (iPi1 (hT rho) (hT pi)) (fun _ _ h => istepStar_appL _ (istepStar_tappL _ h))
        (fun op x y => istepStar_iPi1_binOp op (hT rho) (hT pi) x y)
        (fun n => istepStar_iPi1_lift (hT rho) (hT pi) n) (fun _ hx => isClosedITerm_iPi1 hkr' (hkC hkp) hx)
        (fun _ hv => by
          simp only [ipc2Pr1, ipc2Case, iclosure_apply_ipc2Sym, List.map]; rw [hpr_eq]; exact eval_ipc2J_pr1 hkr' he hv)
        (fun _ _ _ _ hv => by
          rw [ipc2Pr1, iclosure_apply_ipc2Sym]; dsimp only [List.map]; exact eval_ipc2J_pr1 hkr' he hv)
  | .pr2Case (sig := sig) (tau := tau0) (rho := rho) (pi := pi) (u := u) (s := s) (t := t)
      hks hkt hkr hkp hu hs ht =>
      have hkp' := hkC hkp; have hpr_eq := tySubst_interpTyCon_ipc2And C.omega rho pi
      exact strict_2x_plus1_case C hkp' hkp' he he hks hkt hpr_eq rfl hu hs ht (ipc2Pr2 rho pi)
        (iPi2 (hT rho) (hT pi)) (fun _ _ h => istepStar_appL _ (istepStar_tappL _ h))
        (fun op x y => istepStar_iPi2_binOp op (hT rho) (hT pi) x y)
        (fun n => istepStar_iPi2_lift (hT rho) (hT pi) n) (fun _ hx => isClosedITerm_iPi2 (hkC hkr) hkp' hx)
        (fun _ hv => by
          simp only [ipc2Pr2, ipc2Case, iclosure_apply_ipc2Sym, List.map]; rw [hpr_eq]; exact eval_ipc2J_pr2 hkp' he hv)
        (fun _ _ _ _ hv => by
          rw [ipc2Pr2, iclosure_apply_ipc2Sym]; dsimp only [List.map]; exact eval_ipc2J_pr2 hkp' he hv)
  | .caseCase (sig := sig) (tau := tau0) (rho := rho) (pi := pi) (xi := xi)
      (u := u) (s := s) (t := t) (v := v) (w := w) hks hkt hkr hkp hkx hu hs ht hv hw =>
      have hks' := hkC hks; have hkt' := hkC hkt; have hkr' := hkC hkr; have hkp' := hkC hkp; have hkx' := hkC hkx
      have hkRP := hkPr hkr' hkp'
      have hu_cl : IsClosedITerm (hI u) (prTy (hT sig) (hT tau0)) := by
        simpa only [prTy, tySubst_interpTyCon_ipc2Or] using hcl hu
      have hls_cl : IsClosedITerm (hI (FTerm.lam sig s)) (.tarr (hT sig) (prTy (hT rho) (hT pi))) := by
        simpa only [prTy, interpTyCon, tySubst, tySubst_interpTyCon_ipc2Or] using hcl (fterm_hasType_lam_gen hks hs)
      have hlt_cl : IsClosedITerm (hI (FTerm.lam tau0 t)) (.tarr (hT tau0) (prTy (hT rho) (hT pi))) := by
        simpa only [prTy, interpTyCon, tySubst, tySubst_interpTyCon_ipc2Or] using hcl (fterm_hasType_lam_gen hkt ht)
      have hlv_cl := hcl (fterm_hasType_lam_gen hkr hv); have hlw_cl := hcl (fterm_hasType_lam_gen hkp hw)
      let A := mkFApps (mkFTApps (FTerm.mk (ipc2J.mapSym .caseSym)) [hT sig, hT tau0, prTy (hT rho) (hT pi)])
        [hI u, hI (FTerm.lam sig s), hI (FTerm.lam tau0 t)]
      have hA_br := closedIGe_ipc2J_case_branches hks' hkt' hkRP hu_cl hls_cl hlt_cl
      have .intro p1 hp1 := isClosedITerm_iPi1 hks' hkt' hu_cl
      have .intro p2 hp2 := isClosedITerm_iPi2 hks' hkt' hu_cl
      let C1 := C.consTerm p1 hp1.2; let C2 := C.consTerm p2 hp2.2
      have hs1_cl : IsClosedITerm (C1.apply (interpTerm ipc2TM ipc2J s)) (prTy (hT rho) (hT pi)) := by
        simpa only [C1, IClosure.consTerm, prTy, hT, tySubst_interpTyCon_ipc2Or] using
          C1.apply_isClosed (lemma5_5_interpTerm_hasType ipc2TM ipc2J hs)
      have ht2_cl : IsClosedITerm (C2.apply (interpTerm ipc2TM ipc2J t)) (prTy (hT rho) (hT pi)) := by
        simpa only [C2, IClosure.consTerm, prTy, hT, tySubst_interpTyCon_ipc2Or] using
          C2.apply_isClosed (lemma5_5_interpTerm_hasType ipc2TM ipc2J ht)
      have hst1 := RedStar.single (istep_closure_interp_lam_app C s hp1.1 hp1.2)
      have hst2 := RedStar.single (istep_closure_interp_lam_app C t hp2.1 hp2.2)
      have hge_s := closedOrd_comp (R1 := fun n m => m <= n) (R2 := fun n m => m <= n) (R3 := fun n m => m <= n)
        (fun _ _ _ x y => Nat.le_trans y x) hA_br.1 (istepStar_implies_closedIEq hA_br.1.2.1 hst1).1
      have hge_t := closedOrd_comp (R1 := fun n m => m <= n) (R2 := fun n m => m <= n) (R3 := fun n m => m <= n)
        (fun _ _ _ x y => Nat.le_trans y x) hA_br.2 (istepStar_implies_closedIEq hA_br.2.2.1 hst2).1
      have .intro uf huf := hnum (isClosedITerm_flatten (hkPr hks' hkt') hu_cl)
      have .intro sp hsp := exists_flatten_closedElim hkRP
      have .intro fs hfs := closedElim_eval_numeral hkRP hsp.1 hs1_cl
      have .intro ft hft := closedElim_eval_numeral hkRP hsp.1 ht2_cl
      let evX {x} (hx : IsClosedITerm x (hT xi)) := closedElim_eval_numeral hkx' he hx
      have .intro vA hvA := evX (fterm_hasType_app hlv_cl (isClosedITerm_iPi1 hkr' hkp' hA_br.1.1))
      have .intro wA hwA := evX (fterm_hasType_app hlw_cl (isClosedITerm_iPi2 hkr' hkp' hA_br.1.1))
      have .intro vsu hvsu := evX (fterm_hasType_app hlv_cl (isClosedITerm_iPi1 hkr' hkp' hs1_cl))
      have .intro wsu hwsu := evX (fterm_hasType_app hlw_cl (isClosedITerm_iPi2 hkr' hkp' hs1_cl))
      have .intro vtu hvtu := evX (fterm_hasType_app hlv_cl (isClosedITerm_iPi1 hkr' hkp' ht2_cl))
      have .intro wtu hwtu := evX (fterm_hasType_app hlw_cl (isClosedITerm_iPi2 hkr' hkp' ht2_cl))
      have hvsu_le := closedIGe_eval_le hkx' (closedIGe_app_right hlv_cl (closedIGe_iPi1 hkr' hkp' hge_s)) he hvA hvsu
      have hvtu_le := closedIGe_eval_le hkx' (closedIGe_app_right hlv_cl (closedIGe_iPi1 hkr' hkp' hge_t)) he hvA hvtu
      have hwsu_le := closedIGe_eval_le hkx' (closedIGe_app_right hlw_cl (closedIGe_iPi2 hkr' hkp' hge_s)) he hwA hwsu
      have hwtu_le := closedIGe_eval_le hkx' (closedIGe_app_right hlw_cl (closedIGe_iPi2 hkr' hkp' hge_t)) he hwA hwtu
      let fA := (2 + 3 * uf) + (uf + 1) * (fs + ft)
      have hflA := hnf (hsp.2 A) (eval_ipc2J_case hkRP hsp.1 huf.1
        (hnf (istepStar_applyIArgs hst1 sp) hfs) (hnf (istepStar_applyIArgs hst2 sp) hft))
      simp only [ipc2Case, iclosure_apply_ipc2Sym, List.map, tySubst_interpTyCon_ipc2Or]
      have hL := eval_ipc2J_case hkx' he hflA hvA hwA
      have hr1 := hnf (istepStar_applyIArgs (RedStar.single (istep_closure_interp_lam_app C
        (ipc2Case rho pi xi s (ftermTmShift (FTerm.lam rho v)) (ftermTmShift (FTerm.lam pi w))) hp1.1 hp1.2)) args)
        (by simp only [ipc2Case, iclosure_apply_ipc2Sym, List.map, interpTerm_ftermTmShift,
              iclosure_consTerm_apply_shift]
            exact eval_ipc2J_case hkx' he (hnf (hsp.2 _) hfs) hvsu hwsu)
      have hr2 := hnf (istepStar_applyIArgs (RedStar.single (istep_closure_interp_lam_app C
        (ipc2Case rho pi xi t (ftermTmShift (FTerm.lam rho v)) (ftermTmShift (FTerm.lam pi w))) hp2.1 hp2.2)) args)
        (by simp only [ipc2Case, iclosure_apply_ipc2Sym, List.map, interpTerm_ftermTmShift,
              iclosure_consTerm_apply_shift]
            exact eval_ipc2J_case hkx' he (hnf (hsp.2 _) hft) hvtu hwtu)
      have hR := eval_ipc2J_case hkx' he huf.1 hr1 hr2
      have hineq : (2 + 3 * uf) + (uf + 1) * (((2 + 3 * fs) + (fs + 1) * (vsu + wsu)) +
          ((2 + 3 * ft) + (ft + 1) * (vtu + wtu))) < (2 + 3 * fA) + (fA + 1) * (vA + wA) := by
        have hm1 := Nat.mul_le_mul_left (fs + 1) (show vsu + wsu <= vA + wA by omega)
        have hm2 := Nat.mul_le_mul_left (ft + 1) (show vtu + wtu <= vA + wA by omega)
        have hbr : ((2 + 3 * fs) + (fs + 1) * (vsu + wsu)) + ((2 + 3 * ft) + (ft + 1) * (vtu + wtu)) <=
            4 + 3 * (fs + ft) + (fs + ft + 2) * (vA + wA) := by
          have heq : (fs + 1) * (vA + wA) + (ft + 1) * (vA + wA) = (fs + ft + 2) * (vA + wA) := by
            rw [<- Nat.add_mul]; congr 1; omega
          omega
        have hR_le := Nat.add_le_add_left (Nat.mul_le_mul_left (uf + 1) hbr) (2 + 3 * uf)
        have hexpR : (uf + 1) * (4 + 3 * (fs + ft) + (fs + ft + 2) * (vA + wA)) =
            4 * (uf + 1) + 3 * ((uf + 1) * (fs + ft)) + (2 * (uf + 1) + (uf + 1) * (fs + ft)) * (vA + wA) := by
          rw [Nat.mul_add, Nat.mul_add, <- Nat.mul_assoc (uf + 1) 3, Nat.mul_comm (uf + 1) 3, Nat.mul_assoc 3,
            <- Nat.mul_assoc (uf + 1) (fs + ft + 2), show (uf + 1) * (fs + ft + 2) = 2 * (uf + 1) + (uf + 1) * (fs + ft)
              by rw [Nat.mul_add, Nat.mul_comm (uf + 1) 2]; omega, Nat.mul_comm (uf + 1) 4]
        have hmul_le := Nat.mul_le_mul_right (vA + wA)
          (show 2 * (uf + 1) + (uf + 1) * (fs + ft) <= fA + 1 by dsimp only [fA]; omega)
        dsimp only [fA] at hmul_le; dsimp only [fA]; omega
      exact Exists.intro _ (Exists.intro _ (And.intro hL (And.intro hR hineq)))
  | .letCase (sig := sig) (tau := tau0) (phi := phi) (rho := rho) (u := u) (s := s) (t := t) (v := v)
      hks hkt hkp hkr hu hs ht hv =>
      have hks' := hkC hks; have hkt' := hkC hkt; have hkp' := hkC hkp; have hkr' := hkC hkr
      have hkex' := HasKind.tapp ipc2ExITy_kind hkp'
      have hu_cl : IsClosedITerm (hI u) (prTy (hT sig) (hT tau0)) := by
        simpa only [prTy, tySubst_interpTyCon_ipc2Or] using hcl hu
      have hv_cl : IsClosedITerm (hI v)
          (.tforall .star (.tarr (.tapp (tyShift (hT phi)) (.tvar 0)) (tyShift (hT rho)))) := by
        simpa only [ipc2LetContTy, interpTyCon, interpTyCon_tyShift, tySubst, upTySubst,
          tySubst_up_tyShift] using hcl hv
      have hvnat_cl : IsClosedITerm (FTerm.app (FTerm.tapp (hI v) ITy.nat)
          (ITerm.lift (.tapp (hT phi) ITy.nat) (ITerm.natLit 0))) (hT rho) := by
        have h1 := fterm_hasType_tapp hv_cl hknat; simp only [tySubst1, tySubst, consTy, tySubst_consTy_tyShift] at h1
        exact fterm_hasType_app h1 (isClosedITerm_lift (HasKind.tapp hkp' hknat) (isClosedITerm_natLit 0))
      have .intro p1 hp1 := isClosedITerm_iPi1 hks' hkt' hu_cl
      have .intro p2 hp2 := isClosedITerm_iPi2 hks' hkt' hu_cl
      let C1 := C.consTerm p1 hp1.2; let C2 := C.consTerm p2 hp2.2
      have hs1_cl : IsClosedITerm (C1.apply (interpTerm ipc2TM ipc2J s)) (.tapp ipc2ExITy (hT phi)) := by
        simpa only [C1, IClosure.consTerm, hT, tySubst_interpTyCon_ipc2Ex] using
          C1.apply_isClosed (lemma5_5_interpTerm_hasType ipc2TM ipc2J hs)
      have ht2_cl : IsClosedITerm (C2.apply (interpTerm ipc2TM ipc2J t)) (.tapp ipc2ExITy (hT phi)) := by
        simpa only [C2, IClosure.consTerm, hT, tySubst_interpTyCon_ipc2Ex] using
          C2.apply_isClosed (lemma5_5_interpTerm_hasType ipc2TM ipc2J ht)
      have .intro uf huf := hnum (isClosedITerm_flatten (hkPr hks' hkt') hu_cl)
      have .intro vn hvn := closedElim_eval_numeral hkr' he hvnat_cl
      have .intro ls hls := closedElim_eval_numeral hkr' he (isClosedITerm_iUnpack hkp' hkr' hs1_cl hv_cl)
      have .intro lt hlt := closedElim_eval_numeral hkr' he (isClosedITerm_iUnpack hkp' hkr' ht2_cl hv_cl)
      have .intro sp hsp := exists_flatten_closedElim hkex'
      have .intro fs hfs := closedElim_eval_numeral hkex' hsp.1 hs1_cl
      have .intro ft hft := closedElim_eval_numeral hkex' hsp.1 ht2_cl
      have hst1 := RedStar.single (istep_closure_interp_lam_app C s hp1.1 hp1.2)
      have hst2 := RedStar.single (istep_closure_interp_lam_app C t hp2.1 hp2.2)
      simp only [ipc2Let, ipc2Case, iclosure_apply_ipc2Sym, List.map, tySubst_interpTyCon_ipc2Ex]
      have hflA := hnf (hsp.2 _) (eval_ipc2J_case hkex' hsp.1 huf.1
        (hnf (istepStar_applyIArgs hst1 sp) hfs) (hnf (istepStar_applyIArgs hst2 sp) hft))
      have hAu := eval_ipc2J_case_pushed (R := .tapp ipc2ExITy (hT phi)) hkr' he
        (fun q => iUnpack (hT phi) (hT rho) q (hI v)) (fun _ _ h => istepStar_appL _ (istepStar_tappL _ h))
        (fun op x y => istepStar_iUnpack_binOp op (hT phi) (hT rho) x y _)
        (fun n => istepStar_iUnpack_lift (hT phi) (hT rho) n _) huf.1
        (hnf (istepStar_applyIArgs (istepStar_appL _ (istepStar_tappL _ hst1)) args) hls)
        (hnf (istepStar_applyIArgs (istepStar_appL _ (istepStar_tappL _ hst2)) args) hlt)
      have hL := eval_ipc2J_let hkr' he hflA hAu hvn
      have hr1 := hnf (istepStar_applyIArgs (RedStar.single
        (istep_closure_interp_lam_app C (ipc2Let phi rho s (ftermTmShift v)) hp1.1 hp1.2)) args)
        (by simp only [ipc2Let, iclosure_apply_ipc2Sym, List.map, interpTerm_ftermTmShift,
              iclosure_consTerm_apply_shift]
            exact eval_ipc2J_let hkr' he (hnf (hsp.2 _) hfs) hls hvn)
      have hr2 := hnf (istepStar_applyIArgs (RedStar.single
        (istep_closure_interp_lam_app C (ipc2Let phi rho t (ftermTmShift v)) hp2.1 hp2.2)) args)
        (by simp only [ipc2Let, iclosure_apply_ipc2Sym, List.map, interpTerm_ftermTmShift,
              iclosure_consTerm_apply_shift]
            exact eval_ipc2J_let hkr' he (hnf (hsp.2 _) hft) hlt hvn)
      have hR := eval_ipc2J_case hkr' he huf.1 hr1 hr2
      have hineq : (2 + 3 * uf) + (uf + 1) * (((1 + 2 * ls) + (fs + 1) * vn) + ((1 + 2 * lt) + (ft + 1) * vn)) <
          (1 + 2 * ((2 + 3 * uf) + (uf + 1) * (ls + lt))) + (((2 + 3 * uf) + (uf + 1) * (fs + ft)) + 1) * vn := by
        have h1 : (uf + 1) * (((1 + 2 * ls) + (fs + 1) * vn) + ((1 + 2 * lt) + (ft + 1) * vn)) =
            2 * (uf + 1) + 2 * ((uf + 1) * (ls + lt)) + (2 * (uf + 1) + (uf + 1) * (fs + ft)) * vn := by
          rw [show ((1 + 2 * ls) + (fs + 1) * vn) + ((1 + 2 * lt) + (ft + 1) * vn) =
            2 + 2 * (ls + lt) + (2 + (fs + ft)) * vn by
            rw [Nat.add_mul 2 (fs + ft) vn, Nat.add_mul fs ft vn, Nat.add_mul fs 1 vn,
              Nat.add_mul ft 1 vn, Nat.one_mul]; omega]
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm (uf + 1) 2, <- Nat.mul_assoc (uf + 1) 2,
            Nat.mul_comm (uf + 1) 2, Nat.mul_assoc 2, <- Nat.mul_assoc (uf + 1) (2 + (fs + ft)),
            Nat.mul_add (uf + 1) 2 (fs + ft), Nat.mul_comm (uf + 1) 2]
        have h2 := Nat.mul_le_mul_right vn (show 2 * (uf + 1) + (uf + 1) * (fs + ft) <=
          ((2 + 3 * uf) + (uf + 1) * (fs + ft)) + 1 by omega)
        omega
      exact Exists.intro _ (Exists.intro _ (And.intro hL (And.intro hR hineq)))

/-- **Flagship Termination Theorem for `IPC2` (Czajka & Kop 2019, Section 7 / Theorem 6.1):**
The 21-rule non-`let`-permutation fragment of `IPC2` is strongly normalizing (`Noetherian`) in
every well-formed context `(Delta, Gamma)` and well-kinded type `tau : *`. -/
theorem ipc2_21_rules_noetherian {Delta : List Kind} {Gamma : List (TyCon ipc2TySig)}
    {tau : TyCon ipc2TySig} (hwf : CtxWF ipc2TySig Delta Gamma)
    (hkt : HasKind ipc2TySig Delta tau .star) :
    Noetherian (PFSStep ipc2CoreRules Delta Gamma tau) :=
  theorem6_1_pfs_terminating_of_strict ipc2TM ipc2J ipc2J_safe ipc2CoreRules
    (fun _ _ _ _ _ h => ipc2_21_rules_strict h) hwf hkt

/-! ## Section 4: Explicit Refutation of All 7 `let`-Permutation Rules Under `ipc2J` (Appendix B) -/

/-- Constant `IPC2` type constructor `constBot := lam a:*. bot` of kind `* => *`. -/
def constBot : TyCon ipc2TySig := .tlam .star ipc2Bot

/-- Closed kinding proof `[] |- constBot : * => *`. -/
theorem hasKind_constBot : HasKind ipc2TySig [] constBot (.arrow .star .star) := HasKind.tlam hasKind_ipc2Bot

/-- Interpretation type `[[constBot]] = lam a:*. nat` of kind `* => *`. -/
def constBotI : ITy := .tlam .star ITy.nat

/-- Interpretation existential type `[[ex constBot]] = Sigma (lam a:*. nat)`. -/
def exConstBotI : ITy := .tapp ipc2ExITy constBotI

/-- Closed witness preterm `pack0Pre := [nat, 0]_{Sigma (lam a:*. nat)}` for refuting all 7
`let`-permutation rules. -/
def pack0Pre : IPreterm := mkPack constBotI ITy.nat (mkNat 0)

/-- Quotient witness term `pack0 := [nat, 0]` of type `exConstBotI`. -/
def pack0 : ITerm := iPack constBotI ITy.nat (ITerm.natLit 0)

/-- Shorthand stating that a `let`-permutation rule `(l, r)` in `IPC2LetPermMem` fails both weak
(`PFSGe`) and strict (`PFSGt`) orientation under `ipc2J`. -/
def IsRefutedLetPerm (G : List (TyCon ipc2TySig)) (tau : TyCon ipc2TySig) (l r : IPC2Term) : Prop :=
  IPC2LetPermMem [] G tau l r /\ Not (PFSGe ipc2TM ipc2J [] G tau l r) /\ Not (PFSGt ipc2TM ipc2J [] G tau l r)

/-- Helper: `[] ; [] |- mkNat 0 : constBotI nat`. -/
theorem hasType_mkNat0_constBot : HasType interpSig interpTermSig [] [] (mkNat 0) (.tapp constBotI ITy.nat) :=
  HasType.conv (HasType.const (S := interpSig) (F := interpTermSig) (.natLit 0))
    (Conv.symm (RedStar.single (Or.inl (TyBeta.beta .star ITy.nat ITy.nat))))
    (HasKind.tapp (HasKind.tlam (HasKind.tconst (S := interpSig) .nat)) (HasKind.tconst (S := interpSig) .nat))

/-- Helper: `[] ; [] |- mkLift (constBotI nat) (mkNat 0) : constBotI nat`. -/
theorem hasType_lift0_constBot :
    HasType interpSig interpTermSig [] [] (mkLift (.tapp constBotI ITy.nat) (mkNat 0)) (.tapp constBotI ITy.nat) :=
  hasType_mkLift (HasKind.tapp (HasKind.tlam (HasKind.tconst (S := interpSig) .nat))
    (HasKind.tconst (S := interpSig) .nat)) (HasType.const (S := interpSig) (F := interpTermSig) (.natLit 0))

/-- Closed typing proof `[] ; [] |- pack0Pre : exConstBotI`. -/
theorem hasType_pack0Pre : HasType interpSig interpTermSig [] [] pack0Pre exConstBotI :=
  hasType_mkPack (HasKind.tlam (HasKind.tconst (S := interpSig) .nat))
    (HasKind.tconst (S := interpSig) .nat) hasType_mkNat0_constBot

/-- Flattening the witness `pack0 = [nat, 0]` evaluates to `0` (`flatten(pack0) ~>* 0`). -/
theorem flatten_pack0_zero : HasNormalForm IStep (ITerm.flatten exConstBotI pack0) (ITerm.natLit 0) := by
  let A : ITy := .tforall .star (.tarr (.tapp constBotI (.tvar 0)) ITy.nat)
  have h1 : IStep (ITerm.flatten exConstBotI pack0) (ITerm.flatten (.tarr A ITy.nat) (FTerm.tapp pack0 ITy.nat)) := by
    simpa only [A, exConstBotI, chi, interpSig, tySubst1, tySubst, upTySubst, consTy,
      constBotI, ITy.nat, tyShift, tyRename] using istep_flattenForall (k := .star) pack0 (tyConv_ipc2Ex constBotI)
  exact hasNormalForm_natLit_of_redStar_right
    (RedStar.trans (RedStar.single h1) (RedStar.trans
      (RedStar.single (istep_flattenArr (FTerm.tapp pack0 ITy.nat) (Conv.refl (TyCon.tarr A ITy.nat))))
      (RedStar.trans (RedStar.single (istep_flattenNat _ (Conv.refl ITy.nat)))
        (RedStar.trans (lemmaB_1_pack_app constBotI ITy.nat ITy.nat (ITerm.natLit 0) (ITerm.lift A (ITerm.natLit 0)))
          (RedStar.trans (istepStar_appL _ (istepStar_lift_tapp .star (.tarr (.tapp constBotI (.tvar 0)) ITy.nat)
              ITy.nat (ITerm.natLit 0)))
            (RedStar.trans (istepStar_lift_app (.tapp constBotI ITy.nat) ITy.nat (ITerm.natLit 0) (ITerm.natLit 0))
              (RedStar.single (istep_liftNat (ITerm.natLit 0) (Conv.refl ITy.nat)))))))))
    (hasNormalForm_natLit_self 0)

/-- Flattening `lift_ty(0)` evaluates to `0` at any closed type `ty : *`. -/
theorem flatten_lift0_zero {ty : ITy} (hk : HasKind interpSig [] ty .star) :
    HasNormalForm IStep (ITerm.flatten ty (ITerm.lift ty (ITerm.natLit 0))) (ITerm.natLit 0) := by
  cases exists_flatten_closedElim hk with | intro sp hsp =>
    exact hasNormalForm_natLit_of_redStar_right (hsp.2 _) (eval_lift_closedElim hk hsp.1 (hasNormalForm_natLit_self 0))

/-- Canonical empty `ClosedElim` spine at any closed type convertible to `ITy.nat`. -/
theorem closedElim_nfBeta_conv_nat {ty : ITy} (hk : HasKind interpSig [] ty .star)
    (hconv : TyConv interpSig ty ITy.nat) : ClosedElim (nfBeta ty hk) [] := by
  have hkn : HasKind interpSig [] ITy.nat .star := HasKind.tconst (S := interpSig) .nat
  have heq : nfBeta ty hk = ITy.nat := ((tyConv_iff_nfBeta_eq hk hkn).mp hconv).trans
    (nfBeta_unique hkn (And.intro (RedStar.refl ITy.nat) (fun _ h => by cases h))).symm
  rw [heq]; exact ClosedElim.nat

/-- Strict ordering `PFSGt` implies weak ordering `PFSGe` (so refuting `PFSGe` also refutes `PFSGt`). -/
theorem pfsGt_implies_pfsGe {D : List Kind} {G : List (TyCon ipc2TySig)} {tau : TyCon ipc2TySig}
    {l r : IPC2Term} (h : PFSGt ipc2TM ipc2J D G tau l r) : PFSGe ipc2TM ipc2J D G tau l r :=
  And.intro h.1 (And.intro h.2.1 (fun C =>
    closedOrd_of_closedElim (h.2.2 C).1 (h.2.2 C).2.1 (fun args he => by
      have hk := fterm_hasType_kind (h.2.2 C).1
      have hnat := closedElim_apply_isClosed he
        (fterm_hasType_conv (h.2.2 C).1 (Conv.of_redStar (nfBeta_redStar _ hk)) (nfBeta_hasKind _ hk))
      cases (lemma4_10_closed_ground_obs_iff (h.2.2 C).1 (h.2.2 C).2.1).mp (h.2.2 C) args
          (closedElim_isClosedIArgs he) hnat with | intro n1 h1 =>
        cases h1 with | intro n2 h2 =>
          exact Exists.intro n1 (Exists.intro n2 (And.intro h2.1 (And.intro h2.2.1 (Nat.le_of_lt h2.2.2)))))))

/-- Shared refutation closure `C` on `[ipc2Ex constBot, sig, aux]` mapping `0 |-> pack0`,
`1 |-> lift_{[[sig]]}(0)`, and `2 |-> lift_{[[aux]]}(0)` with identity type environment `TyCon.tvar`. -/
def mkRefuteClosure (sig aux : TyCon ipc2TySig) (hks : HasKind ipc2TySig [] sig .star)
    (hka : HasKind ipc2TySig [] aux .star) : IClosure [] (([ipc2Ex constBot, sig, aux]).map (interpTyCon ipc2TM)) where
  omega := TyCon.tvar
  omega_closed _ _ h := by cases h
  gamma
    | 0 => pack0Pre
    | 1 => mkLift (interpTyCon ipc2TM sig) (mkNat 0)
    | 2 => mkLift (interpTyCon ipc2TM aux) (mkNat 0)
    | _ => mkNat 0
  gamma_typed i ty hg := by
    rw [tySubst_var]
    cases i with
    | zero => cases Option.some.inj hg; exact hasType_pack0Pre
    | succ i => cases i with
      | zero =>
          cases Option.some.inj hg
          exact hasType_mkLift (interpTyCon_hasKind ipc2TM hks)
            (HasType.const (S := interpSig) (F := interpTermSig) (.natLit 0))
      | succ i => cases i with
        | zero =>
            cases Option.some.inj hg
            exact hasType_mkLift (interpTyCon_hasKind ipc2TM hka)
              (HasType.const (S := interpSig) (F := interpTermSig) (.natLit 0))
        | succ _ => cases hg

/-- Extended refutation closure inside `Lambda a. lam x:constBot a. ...` instantiating `a |-> nat`
and `x |-> q`. -/
def mkRefuteBodyClosure (sig aux : TyCon ipc2TySig) (hks : HasKind ipc2TySig [] sig .star)
    (hka : HasKind ipc2TySig [] aux .star) (q : IPreterm)
    (hq : HasType interpSig interpTermSig [] [] q (.tapp constBotI ITy.nat)) :
    IClosure [.star]
      ((.tapp (tyShift constBot) (.tvar 0) :: ([ipc2Ex constBot, sig, aux]).map tyShift).map (interpTyCon ipc2TM)) where
  omega := consTy ITy.nat TyCon.tvar
  omega_closed i k hg := by
    cases i with | zero => cases Option.some.inj hg; exact HasKind.tconst (S := interpSig) .nat | succ _ => cases hg
  gamma := consTm q (mkRefuteClosure sig aux hks hka).gamma
  gamma_typed i ty hg := by
    cases i with
    | zero => cases Option.some.inj hg; exact hq
    | succ j =>
        simp only [List.map_cons, ctxGet, List.map_map] at hg
        have hlift0 {a : TyCon ipc2TySig} (hk : HasKind ipc2TySig [] a .star) :
            HasType interpSig interpTermSig [] [] (mkLift (interpTyCon ipc2TM a) (mkNat 0))
              (tySubst (consTy ITy.nat TyCon.tvar) (interpTyCon ipc2TM (tyShift a))) := by
          rw [interpTyCon_tyShift, tySubst_consTy_tyShift]
          exact hasType_mkLift (interpTyCon_hasKind ipc2TM hk)
            (HasType.const (S := interpSig) (F := interpTermSig) (.natLit 0))
        cases j with
        | zero =>
            cases Option.some.inj hg
            change HasType interpSig interpTermSig [] [] pack0Pre
              (tySubst (consTy ITy.nat TyCon.tvar) (interpTyCon ipc2TM (tyShift (ipc2Ex constBot))))
            rw [interpTyCon_tyShift, tySubst_consTy_tyShift]; exact hasType_pack0Pre
        | succ j => cases j with
          | zero => cases Option.some.inj hg; exact hlift0 hks
          | succ j => cases j with
            | zero => cases Option.some.inj hg; exact hlift0 hka
            | succ _ => cases hg

/-- Applying `C.apply (interpTerm ... (Lambda a. lam x:constBot a. body))` to `nat` and `q`
reduces in two beta steps to `(mkRefuteBodyClosure ... q hq).apply (interpTerm ... body)`. -/
theorem istepStar_refute_tlam_lam (sig aux : TyCon ipc2TySig)
    (hks : HasKind ipc2TySig [] sig .star) (hka : HasKind ipc2TySig [] aux .star)
    (q : IPreterm) (hq : HasType interpSig interpTermSig [] [] q (.tapp constBotI ITy.nat)) (body : IPC2Term) :
    IStepStar (FTerm.app (FTerm.tapp ((mkRefuteClosure sig aux hks hka).apply (interpTerm ipc2TM ipc2J
        (FTerm.tlam .star (FTerm.lam (.tapp (tyShift constBot) (.tvar 0)) body)))) ITy.nat) (FTerm.mk q))
      ((mkRefuteBodyClosure sig aux hks hka q hq).apply (interpTerm ipc2TM ipc2J body)) := by
  let C := mkRefuteClosure sig aux hks hka; rw [interpTerm_tlam, interpTerm_lam]
  induction (interpTerm ipc2TM ipc2J body) using Quotient.ind with | _ pb =>
    have h1 := istepStar_appL (FTerm.mk q) (RedStar.single (istep_betaTy .star (FTerm.mk (.lam
      (tySubst (upTySubst C.omega) (interpTyCon ipc2TM (.tapp (tyShift constBot) (.tvar 0))))
      (tmSubst (upTmSubst (fun i => tmTyShift (C.gamma i))) (tmTySubst (upTySubst C.omega) pb)))) ITy.nat))
    rw [fterm_tmTySubst1_mk] at h1
    have h2 := RedStar.single (istep_betaTm
      (tySubst1 (tySubst (upTySubst C.omega) (interpTyCon ipc2TM (.tapp (tyShift constBot) (.tvar 0)))) ITy.nat)
      (FTerm.mk (tmTySubst1 (tmSubst (upTmSubst (fun i => tmTyShift (C.gamma i)))
        (tmTySubst (upTySubst C.omega) pb)) ITy.nat)) (FTerm.mk q))
    rw [fterm_tmSubst1_mk] at h2
    have hsub : tmSubst1 (tmTySubst1 (tmSubst (upTmSubst (fun i => tmTyShift (C.gamma i)))
          (tmTySubst (upTySubst C.omega) pb)) ITy.nat) q =
        tmSubst (consTm q C.gamma) (tmTySubst (consTy ITy.nat TyCon.tvar) pb) := by
      unfold tmSubst1 tmTySubst1; rw [tmTySubst_tmSubst, tmTySubst_comp, tmSubst_comp]
      have ho : (fun i => tySubst (consTy ITy.nat TyCon.tvar) (upTySubst C.omega i)) =
          consTy ITy.nat TyCon.tvar := by funext i; cases i <;> rfl
      have hg : (fun i => tmSubst (consTm q Preterm.var) (tmTySubst (consTy ITy.nat TyCon.tvar)
            (upTmSubst (fun j => tmTyShift (C.gamma j)) i))) = consTm q C.gamma := by
        funext i; cases i with
        | zero => rfl
        | succ j =>
            simp only [upTmSubst, consTm, tmShift, tmTySubst_tmRename, tmSubst_tmRename]
            rw [tmSubst_var]; exact tmTySubst1_tmTyShift (C.gamma j) ITy.nat
      rw [ho, hg]
    rw [hsub] at h2; exact RedStar.trans h1 h2

/-- Under `mkRefuteBodyClosure`, shifting a term from the outer context recovers `C.apply`. -/
theorem refuteBodyClosure_apply_shift (sig aux : TyCon ipc2TySig)
    (hks : HasKind ipc2TySig [] sig .star) (hka : HasKind ipc2TySig [] aux .star)
    (q : IPreterm) (hq : HasType interpSig interpTermSig [] [] q (.tapp constBotI ITy.nat)) (u : IPC2Term) :
    (mkRefuteBodyClosure sig aux hks hka q hq).apply (interpTerm ipc2TM ipc2J (ftermTmShift (ftermTmTyShift u))) =
    (mkRefuteClosure sig aux hks hka).apply (interpTerm ipc2TM ipc2J u) := by
  rw [interpTerm_ftermTmShift]
  have hty : interpTerm ipc2TM ipc2J (ftermTmTyShift u) = ftermTmTyShift (interpTerm ipc2TM ipc2J u) := by
    induction u using Quotient.ind with | _ pu =>
      show FTerm.mk (interpPreterm ipc2TM ipc2J (tmTySubst (fun i => .tvar (i + 1)) pu)) =
        FTerm.mk (tmTySubst (fun i => .tvar (i + 1)) (interpPreterm ipc2TM ipc2J pu))
      rw [lemma5_6_interpPreterm_tmTySubst]; rfl
  rw [hty]
  induction (interpTerm ipc2TM ipc2J u) using Quotient.ind with | _ pu =>
    show FTerm.mk (tmSubst (consTm q (mkRefuteClosure sig aux hks hka).gamma)
      (tmTySubst (consTy ITy.nat TyCon.tvar) (tmShift (tmTySubst (fun i => .tvar (i + 1)) pu)))) =
      FTerm.mk (tmSubst (mkRefuteClosure sig aux hks hka).gamma (tmTySubst TyCon.tvar pu))
    unfold tmShift; rw [tmTySubst_tmRename, tmTySubst_comp, tmSubst_tmRename]
    have ho : (fun i => tySubst (consTy ITy.nat TyCon.tvar) (.tvar (i + 1))) = TyCon.tvar := by funext i; rfl
    rw [ho]; rfl

/-- Refutation helper: if `C.apply J(l) ~>* nL` and `C.apply J(r) ~>* nR` with `nL < nR` at a type
convertible to `nat`, then `Not (PFSGe ...)` and `Not (PFSGt ...)`. -/
theorem not_pfsGe_of_refute_lt {G : List (TyCon ipc2TySig)} {tau : TyCon ipc2TySig}
    {l r : IPC2Term} (C : IClosure [] (G.map (interpTyCon ipc2TM)))
    (hkt : HasKind ipc2TySig [] tau .star) (hconv : TyConv interpSig (interpTyCon ipc2TM tau) ITy.nat)
    {nL nR : Nat}
    (hL : HasNormalForm IStep (C.apply (interpTerm ipc2TM ipc2J l)) (ITerm.natLit nL))
    (hR : HasNormalForm IStep (C.apply (interpTerm ipc2TM ipc2J r)) (ITerm.natLit nR))
    (hlt : nL < nR) (hC_om : C.omega = TyCon.tvar) :
    Not (PFSGe ipc2TM ipc2J [] G tau l r) /\ Not (PFSGt ipc2TM ipc2J [] G tau l r) := by
  have hnotGe : Not (PFSGe ipc2TM ipc2J [] G tau l r) := fun hge => by
    have hcl := hge.2.2 C; rw [hC_om, tySubst_var] at hcl
    have hkn : HasKind interpSig [] ITy.nat .star := HasKind.tconst (S := interpSig) .nat
    have hle := closedIGe_eval_le hkn ((closedOrd_tyConv hconv (interpTyCon_hasKind ipc2TM hkt) hkn).mp hcl)
      (closedElim_nfBeta_nat hkn) hL hR; omega
  exact And.intro hnotGe (fun hgt => hnotGe (pfsGt_implies_pfsGe hgt))

/-- Shared inner `let` term `let_{constBot, sig}(var 0, Lambda a. lam x. var 2)`. -/
def refuteInnerLet (sig : TyCon ipc2TySig) : IPC2Term :=
  ipc2Let constBot sig (FTerm.var 0)
    (FTerm.tlam .star (FTerm.lam (.tapp (tyShift constBot) (.tvar 0)) (FTerm.var 2)))

/-- Evaluating `refuteInnerLet sig` under `mkRefuteClosure` on ANY `ClosedElim` spine gives `1`. -/
theorem eval_refute_inner_let (sig aux : TyCon ipc2TySig)
    (hks : HasKind ipc2TySig [] sig .star) (hka : HasKind ipc2TySig [] aux .star)
    {sp : List IArg} (he : ClosedElim (nfBeta (interpTyCon ipc2TM sig) (interpTyCon_hasKind ipc2TM hks)) sp) :
    HasNormalForm IStep (applyIArgs ((mkRefuteClosure sig aux hks hka).apply
      (interpTerm ipc2TM ipc2J (refuteInnerLet sig))) sp) (ITerm.natLit 1) := by
  let C := mkRefuteClosure sig aux hks hka; let sigI := interpTyCon ipc2TM sig
  have hksI := interpTyCon_hasKind ipc2TM hks
  have hvu : HasNormalForm IStep (applyIArgs (iUnpack constBotI sigI pack0
      (C.apply (interpTerm ipc2TM ipc2J (FTerm.tlam .star (FTerm.lam (.tapp (tyShift constBot) (.tvar 0))
        (FTerm.var 2)))))) sp) (ITerm.natLit 0) :=
    hasNormalForm_natLit_of_redStar_right (istepStar_applyIArgs (RedStar.trans
      (lemmaB_1_unpack_pack constBotI ITy.nat sigI (ITerm.natLit 0) _)
      (istepStar_refute_tlam_lam sig aux hks hka (mkNat 0) hasType_mkNat0_constBot (FTerm.var 2))) sp)
      (eval_lift_closedElim hksI he (hasNormalForm_natLit_self 0))
  have hvn : HasNormalForm IStep (applyIArgs (FTerm.app (FTerm.tapp
      (C.apply (interpTerm ipc2TM ipc2J (FTerm.tlam .star (FTerm.lam (.tapp (tyShift constBot) (.tvar 0))
        (FTerm.var 2))))) ITy.nat) (ITerm.lift (.tapp constBotI ITy.nat) (ITerm.natLit 0))) sp) (ITerm.natLit 0) :=
    hasNormalForm_natLit_of_redStar_right (istepStar_applyIArgs
      (istepStar_refute_tlam_lam sig aux hks hka _ hasType_lift0_constBot (FTerm.var 2)) sp)
      (eval_lift_closedElim hksI he (hasNormalForm_natLit_self 0))
  show HasNormalForm IStep (applyIArgs (C.apply (interpTerm ipc2TM ipc2J (refuteInnerLet sig))) sp) (ITerm.natLit 1)
  rw [refuteInnerLet, ipc2Let, iclosure_apply_ipc2Sym]; dsimp only [List.map]
  have htyS : tySubst C.omega sigI = sigI := tySubst_var sigI
  have htyC : tySubst C.omega (interpTyCon ipc2TM constBot) = constBotI := rfl
  rw [htyS, htyC]; exact eval_ipc2J_let hksI he flatten_pack0_zero hvu hvn

/-- Evaluating an outer `let` with body `F` (at type `target` convertible to `nat`) under
`mkRefuteClosure`: if `F` evaluates to `v` under `mkRefuteBodyClosure` for every `q`, then the outer
`let` evaluates to `(1 + 2 * v) + (0 + 1) * v = 1 + 3 * v`. -/
theorem eval_refute_outer_let (sig aux target : TyCon ipc2TySig)
    (hks : HasKind ipc2TySig [] sig .star) (hka : HasKind ipc2TySig [] aux .star)
    (hkt : HasKind ipc2TySig [] target .star) (hconvT : TyConv interpSig (interpTyCon ipc2TM target) ITy.nat)
    (F : IPC2Term) {v : Nat}
    (hF : forall (q : IPreterm) (hq : HasType interpSig interpTermSig [] [] q (.tapp constBotI ITy.nat)),
      HasNormalForm IStep ((mkRefuteBodyClosure sig aux hks hka q hq).apply (interpTerm ipc2TM ipc2J F))
        (ITerm.natLit v)) :
    HasNormalForm IStep ((mkRefuteClosure sig aux hks hka).apply (interpTerm ipc2TM ipc2J
      (ipc2Let constBot target (FTerm.var 0)
        (FTerm.tlam .star (FTerm.lam (.tapp (tyShift constBot) (.tvar 0)) F)))))
      (ITerm.natLit ((1 + 2 * v) + (0 + 1) * v)) := by
  let C := mkRefuteClosure sig aux hks hka; let tgtI := interpTyCon ipc2TM target
  have hktI := interpTyCon_hasKind ipc2TM hkt
  have hvu : HasNormalForm IStep (iUnpack constBotI tgtI pack0
      (C.apply (interpTerm ipc2TM ipc2J (FTerm.tlam .star (FTerm.lam (.tapp (tyShift constBot) (.tvar 0)) F)))))
      (ITerm.natLit v) :=
    hasNormalForm_natLit_of_redStar_right (RedStar.trans
      (lemmaB_1_unpack_pack constBotI ITy.nat tgtI (ITerm.natLit 0) _)
      (istepStar_refute_tlam_lam sig aux hks hka (mkNat 0) hasType_mkNat0_constBot F)) (hF _ hasType_mkNat0_constBot)
  have hvn : HasNormalForm IStep (FTerm.app (FTerm.tapp
      (C.apply (interpTerm ipc2TM ipc2J (FTerm.tlam .star (FTerm.lam (.tapp (tyShift constBot) (.tvar 0)) F))))
      ITy.nat) (ITerm.lift (.tapp constBotI ITy.nat) (ITerm.natLit 0))) (ITerm.natLit v) :=
    hasNormalForm_natLit_of_redStar_right
      (istepStar_refute_tlam_lam sig aux hks hka _ hasType_lift0_constBot F) (hF _ hasType_lift0_constBot)
  show HasNormalForm IStep (C.apply (interpTerm ipc2TM ipc2J _)) _
  rw [ipc2Let, iclosure_apply_ipc2Sym]; dsimp only [List.map]
  have htyT : tySubst C.omega tgtI = tgtI := tySubst_var tgtI
  have htyC : tySubst C.omega (interpTyCon ipc2TM constBot) = constBotI := rfl
  rw [htyT, htyC]; exact eval_ipc2J_let hktI (closedElim_nfBeta_conv_nat hktI hconvT) flatten_pack0_zero hvu hvn

/-- Pushing an eliminator `E : [[sig]] -> T` (with `T =_beta nat`) onto `refuteInnerLet sig`
evaluates to `1` whenever `E` commutes with `binOp` and `lift`. -/
theorem eval_refute_inner_let_pushed (sig aux : TyCon ipc2TySig)
    (hks : HasKind ipc2TySig [] sig .star) (hka : HasKind ipc2TySig [] aux .star)
    {T : ITy} (hkT : HasKind interpSig [] T .star) (hconvT : TyConv interpSig T ITy.nat)
    (E : ITerm -> ITerm) (hcong : forall x y, IStepStar x y -> IStepStar (E x) (E y))
    (hbin : forall op x y, IStepStar (E (ITerm.binOp op (interpTyCon ipc2TM sig) x y)) (ITerm.binOp op T (E x) (E y)))
    (hlift : forall n, IStepStar (E (ITerm.lift (interpTyCon ipc2TM sig) n)) (ITerm.lift T n)) :
    HasNormalForm IStep (E ((mkRefuteClosure sig aux hks hka).apply
      (interpTerm ipc2TM ipc2J (refuteInnerLet sig)))) (ITerm.natLit 1) := by
  let C := mkRefuteClosure sig aux hks hka; let sigI := interpTyCon ipc2TM sig
  have heT := closedElim_nfBeta_conv_nat hkT hconvT
  have hE0 := hasNormalForm_natLit_of_redStar_right (hlift (ITerm.natLit 0))
    (eval_lift_closedElim hkT heT (hasNormalForm_natLit_self 0))
  let k' := C.apply (interpTerm ipc2TM ipc2J
    (FTerm.tlam .star (FTerm.lam (.tapp (tyShift constBot) (.tvar 0)) (FTerm.var 2))))
  have hvu := hasNormalForm_natLit_of_redStar_right (hcong _ _ (RedStar.trans
    (lemmaB_1_unpack_pack constBotI ITy.nat sigI (ITerm.natLit 0) k')
    (istepStar_refute_tlam_lam sig aux hks hka (mkNat 0) hasType_mkNat0_constBot (FTerm.var 2)))) hE0
  have hvn := hasNormalForm_natLit_of_redStar_right (hcong _ _
    (istepStar_refute_tlam_lam sig aux hks hka _ hasType_lift0_constBot (FTerm.var 2))) hE0
  show HasNormalForm IStep (E (C.apply (interpTerm ipc2TM ipc2J (refuteInnerLet sig)))) (ITerm.natLit 1)
  rw [refuteInnerLet, ipc2Let, iclosure_apply_ipc2Sym]; dsimp only [List.map]
  have htyS : tySubst C.omega sigI = sigI := tySubst_var sigI
  have htyC : tySubst C.omega (interpTyCon ipc2TM constBot) = constBotI := rfl
  rw [htyS, htyC]
  have hred := RedStar.trans (hcong _ _ (istepStar_ipc2J_let constBotI sigI pack0 k'))
    (RedStar.trans (hbin .plus _ _) (istepStar_binOp .plus T
      (RedStar.trans (hbin .plus _ _) (istepStar_binOp .plus T (hlift _)
        (RedStar.trans (hbin .mult _ _) (istepStar_binOp .mult T (hlift _) (RedStar.refl _)))))
      (RedStar.trans (hbin .mult _ _) (istepStar_binOp .mult T (hlift _) (RedStar.refl _)))))
  exact hasNormalForm_natLit_of_redStar_right hred (eval_binOp_closedElim .plus hkT heT
    (eval_binOp_closedElim .plus hkT heT (eval_lift_closedElim hkT heT (hasNormalForm_natLit_self 1))
      (eval_binOp_closedElim .mult hkT heT (eval_lift_closedElim hkT heT (hasNormalForm_natLit_self 2)) hvu))
    (eval_binOp_closedElim .mult hkT heT (eval_lift_closedElim hkT heT
      (hasNormalForm_binOp_nat .plus flatten_pack0_zero (hasNormalForm_natLit_self 1))) hvn))

/-- Shared `3 < 4` refutation driver for `eps(let)`, `tapp(let)`, `pr1(let)`, and `pr2(let)`. -/
theorem refute_let_3_lt_4 (sig target : TyCon ipc2TySig)
    (hks : HasKind ipc2TySig [] sig .star) (hkt : HasKind ipc2TySig [] target .star)
    (hconvT : TyConv interpSig (interpTyCon ipc2TM target) ITy.nat) (l F : IPC2Term)
    (hmem : IPC2LetPermMem [] [ipc2Ex constBot, sig, ipc2Bot] target l
      (ipc2Let constBot target (FTerm.var 0)
        (FTerm.tlam .star (FTerm.lam (.tapp (tyShift constBot) (.tvar 0)) F))))
    (hL : HasNormalForm IStep ((mkRefuteClosure sig ipc2Bot hks hasKind_ipc2Bot).apply
      (interpTerm ipc2TM ipc2J l)) (ITerm.natLit 3))
    (hF : forall q hq, HasNormalForm IStep
      ((mkRefuteBodyClosure sig ipc2Bot hks hasKind_ipc2Bot q hq).apply (interpTerm ipc2TM ipc2J F))
      (ITerm.natLit 1)) :
    exists G l' r', IsRefutedLetPerm G target l' r' :=
  Exists.intro [ipc2Ex constBot, sig, ipc2Bot] (Exists.intro l (Exists.intro _ (And.intro hmem
    (not_pfsGe_of_refute_lt (mkRefuteClosure sig ipc2Bot hks hasKind_ipc2Bot) hkt hconvT hL
      (eval_refute_outer_let sig ipc2Bot target hks hasKind_ipc2Bot hkt hconvT F (v := 1) hF) (by omega) rfl))))

/-- **Refutation 1 (`eps(let)`, Appendix B):** `IPC2LetPermMem.epsLet` fails `PFSGe`/`PFSGt` (`3 < 4`). -/
theorem ipc2_refute_eps_let : exists G l r, IsRefutedLetPerm G ipc2Bot l r := by
  have hkn : HasKind interpSig [] ITy.nat .star := HasKind.tconst (S := interpSig) .nat
  exact refute_let_3_lt_4 ipc2Bot ipc2Bot hasKind_ipc2Bot hasKind_ipc2Bot (Conv.refl ITy.nat)
    (ipc2Eps ipc2Bot (refuteInnerLet ipc2Bot)) (ipc2Eps (tyShift ipc2Bot) (FTerm.var 2))
    (.epsLet hasKind_constBot hasKind_ipc2Bot
      (Exists.intro (.var 0) (And.intro rfl (HasType.var rfl (hasKind_ipc2Ex hasKind_constBot))))
      (Exists.intro (.var 2) (And.intro rfl (HasType.var rfl hasKind_ipc2Bot))))
    (by rw [ipc2Eps, iclosure_apply_ipc2Sym]; dsimp only [List.map]
        exact eval_ipc2J_eps hkn (closedElim_nfBeta_nat hkn)
          (eval_refute_inner_let ipc2Bot ipc2Bot hasKind_ipc2Bot hasKind_ipc2Bot (closedElim_nfBeta_nat hkn)))
    (fun _ _ => by rw [ipc2Eps, iclosure_apply_ipc2Sym]; dsimp only [List.map]
                   exact eval_ipc2J_eps hkn (closedElim_nfBeta_nat hkn)
                     (eval_lift_closedElim hkn (closedElim_nfBeta_nat hkn) (hasNormalForm_natLit_self 0)))

/-- **Refutation 2 (`@(let)`, Appendix B):** `IPC2LetPermMem.appLet` fails `PFSGe`/`PFSGt` (`3 < 4`). -/
theorem ipc2_refute_app_let : exists G l r, IsRefutedLetPerm G ipc2Bot l r := by
  let sig := TyCon.tarr ipc2Bot ipc2Bot
  have hks : HasKind ipc2TySig [] sig .star := HasKind.tarr hasKind_ipc2Bot hasKind_ipc2Bot
  have hkn : HasKind interpSig [] ITy.nat .star := HasKind.tconst (S := interpSig) .nat
  have hksI : HasKind interpSig [] (.tarr ITy.nat ITy.nat) .star := HasKind.tarr hkn hkn
  exact refute_let_3_lt_4 sig ipc2Bot hks hasKind_ipc2Bot (Conv.refl ITy.nat)
    (ipc2App ipc2Bot ipc2Bot (refuteInnerLet sig) (FTerm.var 2))
    (ipc2App (tyShift ipc2Bot) (tyShift ipc2Bot) (FTerm.var 2) (ftermTmShift (ftermTmTyShift (FTerm.var 2))))
    (.appLet hasKind_constBot hasKind_ipc2Bot hasKind_ipc2Bot
      (Exists.intro (.var 0) (And.intro rfl (HasType.var rfl (hasKind_ipc2Ex hasKind_constBot))))
      (Exists.intro (.var 2) (And.intro rfl (HasType.var rfl (HasKind.tarr hasKind_ipc2Bot hasKind_ipc2Bot))))
      (Exists.intro (.var 2) (And.intro rfl (HasType.var rfl hasKind_ipc2Bot))))
    (by rw [ipc2App, iclosure_apply_ipc2Sym]; dsimp only [List.map]
        have hflL : HasNormalForm IStep (ITerm.flatten (.tarr ITy.nat ITy.nat)
            ((mkRefuteClosure sig ipc2Bot hks hasKind_ipc2Bot).apply
              (interpTerm ipc2TM ipc2J (refuteInnerLet sig)))) (ITerm.natLit 1) := by
          cases exists_flatten_closedElim hksI with | intro sp hsp =>
            exact hasNormalForm_natLit_of_redStar_right (hsp.2 _)
              (eval_refute_inner_let sig ipc2Bot hks hasKind_ipc2Bot hsp.1)
        exact eval_ipc2J_app hkn (closedElim_nfBeta_nat hkn)
          (eval_refute_inner_let_pushed sig ipc2Bot hks hasKind_ipc2Bot hkn (Conv.refl ITy.nat)
            (fun x => FTerm.app x (ITerm.lift ITy.nat (ITerm.natLit 0))) (fun _ _ h => istepStar_appL _ h)
            (fun op x y => istepStar_binOp_app op ITy.nat ITy.nat x y _)
            (fun n => istepStar_lift_app ITy.nat ITy.nat n _)) hflL (flatten_lift0_zero hkn))
    (fun q hq => by
      rw [ipc2App, iclosure_apply_ipc2Sym]; dsimp only [List.map]
      rw [refuteBodyClosure_apply_shift sig ipc2Bot hks hasKind_ipc2Bot q hq (FTerm.var 2)]
      exact eval_ipc2J_app hkn (closedElim_nfBeta_nat hkn)
        (hasNormalForm_natLit_of_redStar_right (istepStar_lift_app ITy.nat ITy.nat (ITerm.natLit 0) _)
          (eval_lift_closedElim hkn (closedElim_nfBeta_nat hkn) (hasNormalForm_natLit_self 0)))
        (flatten_lift0_zero hksI) (flatten_lift0_zero hkn))

/-- **Refutation 3 (`tapp(let)`, Appendix B):** `IPC2LetPermMem.tappLet` fails `PFSGe`/`PFSGt` (`3 < 4`). -/
theorem ipc2_refute_tapp_let : exists G l r, IsRefutedLetPerm G (.tapp constBot ipc2Bot) l r := by
  let sig := ipc2ForallAppTy constBot
  have hks : HasKind ipc2TySig [] sig .star :=
    HasKind.tforall (HasKind.tapp (hasKind_tyShift hasKind_constBot) (HasKind.tvar rfl))
  have hkT : HasKind ipc2TySig [] (.tapp constBot ipc2Bot) .star := HasKind.tapp hasKind_constBot hasKind_ipc2Bot
  have hkTI : HasKind interpSig [] (.tapp constBotI ITy.nat) .star := interpTyCon_hasKind ipc2TM hkT
  have hconvT : TyConv interpSig (.tapp constBotI ITy.nat) ITy.nat :=
    RedStar.single (Or.inl (TyBeta.beta .star ITy.nat ITy.nat))
  exact refute_let_3_lt_4 sig (.tapp constBot ipc2Bot) hks hkT hconvT
    (ipc2TApp constBot ipc2Bot (refuteInnerLet sig))
    (ipc2TApp (tyShift constBot) (tyShift ipc2Bot) (FTerm.var 2))
    (.tappLet hasKind_constBot hasKind_constBot hasKind_ipc2Bot
      (Exists.intro (.var 0) (And.intro rfl (HasType.var rfl (hasKind_ipc2Ex hasKind_constBot))))
      (Exists.intro (.var 2) (And.intro rfl (HasType.var rfl (hasKind_tyShift hks)))))
    (by rw [ipc2TApp, iclosure_apply_ipc2Sym]; dsimp only [List.map]
        exact eval_ipc2J_tapp hkTI (closedElim_nfBeta_conv_nat hkTI hconvT)
          (eval_refute_inner_let_pushed sig ipc2Bot hks hasKind_ipc2Bot hkTI hconvT
            (fun x => FTerm.tapp x ITy.nat) (fun _ _ h => istepStar_tappL _ h)
            (fun op x y => istepStar_binOp_tapp op .star (.tapp constBotI (.tvar 0)) ITy.nat x y)
            (fun n => istepStar_lift_tapp .star (.tapp constBotI (.tvar 0)) ITy.nat n)))
    (fun _ _ => by
      rw [ipc2TApp, iclosure_apply_ipc2Sym]; dsimp only [List.map]
      exact eval_ipc2J_tapp hkTI (closedElim_nfBeta_conv_nat hkTI hconvT)
        (hasNormalForm_natLit_of_redStar_right
          (istepStar_lift_tapp .star (.tapp constBotI (.tvar 0)) ITy.nat (ITerm.natLit 0))
          (eval_lift_closedElim hkTI (closedElim_nfBeta_conv_nat hkTI hconvT) (hasNormalForm_natLit_self 0))))

/-- **Refutation 4 (`pr1(let)`, Appendix B):** `IPC2LetPermMem.pr1Let` fails `PFSGe`/`PFSGt` (`3 < 4`). -/
theorem ipc2_refute_pr1_let : exists G l r, IsRefutedLetPerm G ipc2Bot l r := by
  let sig := ipc2And ipc2Bot ipc2Bot
  have hks : HasKind ipc2TySig [] sig .star := hasKind_ipc2And hasKind_ipc2Bot hasKind_ipc2Bot
  have hkn : HasKind interpSig [] ITy.nat .star := HasKind.tconst (S := interpSig) .nat
  exact refute_let_3_lt_4 sig ipc2Bot hks hasKind_ipc2Bot (Conv.refl ITy.nat)
    (ipc2Pr1 ipc2Bot ipc2Bot (refuteInnerLet sig)) (ipc2Pr1 (tyShift ipc2Bot) (tyShift ipc2Bot) (FTerm.var 2))
    (.pr1Let hasKind_constBot hasKind_ipc2Bot hasKind_ipc2Bot
      (Exists.intro (.var 0) (And.intro rfl (HasType.var rfl (hasKind_ipc2Ex hasKind_constBot))))
      (Exists.intro (.var 2) (And.intro rfl (HasType.var rfl (hasKind_ipc2And hasKind_ipc2Bot hasKind_ipc2Bot)))))
    (by rw [ipc2Pr1, iclosure_apply_ipc2Sym]; dsimp only [List.map]
        exact eval_ipc2J_pr1 hkn (closedElim_nfBeta_nat hkn)
          (eval_refute_inner_let_pushed sig ipc2Bot hks hasKind_ipc2Bot hkn (Conv.refl ITy.nat)
            (iPi1 ITy.nat ITy.nat) (fun _ _ h => istepStar_appL _ (istepStar_tappL _ h))
            (fun op x y => istepStar_iPi1_binOp op ITy.nat ITy.nat x y)
            (fun n => istepStar_iPi1_lift ITy.nat ITy.nat n)))
    (fun _ _ => by
      rw [ipc2Pr1, iclosure_apply_ipc2Sym]; dsimp only [List.map]
      exact eval_ipc2J_pr1 hkn (closedElim_nfBeta_nat hkn)
        (hasNormalForm_natLit_of_redStar_right (istepStar_iPi1_lift ITy.nat ITy.nat (ITerm.natLit 0))
          (eval_lift_closedElim hkn (closedElim_nfBeta_nat hkn) (hasNormalForm_natLit_self 0))))

/-- **Refutation 5 (`pr2(let)`, Appendix B):** `IPC2LetPermMem.pr2Let` fails `PFSGe`/`PFSGt` (`3 < 4`). -/
theorem ipc2_refute_pr2_let : exists G l r, IsRefutedLetPerm G ipc2Bot l r := by
  let sig := ipc2And ipc2Bot ipc2Bot
  have hks : HasKind ipc2TySig [] sig .star := hasKind_ipc2And hasKind_ipc2Bot hasKind_ipc2Bot
  have hkn : HasKind interpSig [] ITy.nat .star := HasKind.tconst (S := interpSig) .nat
  exact refute_let_3_lt_4 sig ipc2Bot hks hasKind_ipc2Bot (Conv.refl ITy.nat)
    (ipc2Pr2 ipc2Bot ipc2Bot (refuteInnerLet sig)) (ipc2Pr2 (tyShift ipc2Bot) (tyShift ipc2Bot) (FTerm.var 2))
    (.pr2Let hasKind_constBot hasKind_ipc2Bot hasKind_ipc2Bot
      (Exists.intro (.var 0) (And.intro rfl (HasType.var rfl (hasKind_ipc2Ex hasKind_constBot))))
      (Exists.intro (.var 2) (And.intro rfl (HasType.var rfl (hasKind_ipc2And hasKind_ipc2Bot hasKind_ipc2Bot)))))
    (by rw [ipc2Pr2, iclosure_apply_ipc2Sym]; dsimp only [List.map]
        exact eval_ipc2J_pr2 hkn (closedElim_nfBeta_nat hkn)
          (eval_refute_inner_let_pushed sig ipc2Bot hks hasKind_ipc2Bot hkn (Conv.refl ITy.nat)
            (iPi2 ITy.nat ITy.nat) (fun _ _ h => istepStar_appL _ (istepStar_tappL _ h))
            (fun op x y => istepStar_iPi2_binOp op ITy.nat ITy.nat x y)
            (fun n => istepStar_iPi2_lift ITy.nat ITy.nat n)))
    (fun _ _ => by
      rw [ipc2Pr2, iclosure_apply_ipc2Sym]; dsimp only [List.map]
      exact eval_ipc2J_pr2 hkn (closedElim_nfBeta_nat hkn)
        (hasNormalForm_natLit_of_redStar_right (istepStar_iPi2_lift ITy.nat ITy.nat (ITerm.natLit 0))
          (eval_lift_closedElim hkn (closedElim_nfBeta_nat hkn) (hasNormalForm_natLit_self 0))))

/-- **Refutation 6 (`case(let)`, Appendix B):** `IPC2LetPermMem.caseLet` fails `PFSGe`/`PFSGt` (`5 < 7`). -/
theorem ipc2_refute_case_let : exists G l r, IsRefutedLetPerm G ipc2Bot l r := by
  let sig := ipc2Or ipc2Bot ipc2Bot; let G := [ipc2Ex constBot, sig, ipc2Bot]
  have hks : HasKind ipc2TySig [] sig .star := hasKind_ipc2Or hasKind_ipc2Bot hasKind_ipc2Bot
  let br : IPC2Term := FTerm.lam ipc2Bot (FTerm.var 3)
  let F := ipc2Case (tyShift ipc2Bot) (tyShift ipc2Bot) (tyShift ipc2Bot) (FTerm.var 2)
    (ftermTmShift (ftermTmTyShift br)) (ftermTmShift (ftermTmTyShift br))
  let l := ipc2Case ipc2Bot ipc2Bot ipc2Bot (refuteInnerLet sig) br br
  let r := ipc2Let constBot ipc2Bot (FTerm.var 0) (FTerm.tlam .star (FTerm.lam (.tapp (tyShift constBot) (.tvar 0)) F))
  have hkn : HasKind interpSig [] ITy.nat .star := HasKind.tconst (S := interpSig) .nat
  have hksI : HasKind interpSig [] (.tapp (.tapp ipc2ProdITy ITy.nat) ITy.nat) .star :=
    HasKind.tapp (HasKind.tapp ipc2ProdITy_kind hkn) hkn
  let C := mkRefuteClosure sig ipc2Bot hks hasKind_ipc2Bot
  have hbr_eval : forall x : ITerm, HasNormalForm IStep (FTerm.app (C.apply (interpTerm ipc2TM ipc2J br)) x)
      (ITerm.natLit 0) := fun x => by
    induction x using Quotient.ind with | _ px =>
      have hst : IStep (FTerm.app (C.apply (interpTerm ipc2TM ipc2J br)) (FTerm.mk px))
          (ITerm.lift ITy.nat (ITerm.natLit 0)) := by
        have h0 := istep_betaTm ITy.nat (FTerm.mk (tmShift (mkLift ITy.nat (mkNat 0)))) (FTerm.mk px)
        rw [fterm_tmSubst1_mk, tmSubst1_tmShift] at h0; exact h0
      exact hasNormalForm_natLit_of_redStar_right (RedStar.single hst)
        (eval_lift_closedElim hkn (closedElim_nfBeta_nat hkn) (hasNormalForm_natLit_self 0))
  have hL : HasNormalForm IStep (C.apply (interpTerm ipc2TM ipc2J l)) (ITerm.natLit 5) := by
    dsimp only [l]; rw [ipc2Case, iclosure_apply_ipc2Sym]; dsimp only [List.map]
    have hflL : HasNormalForm IStep (ITerm.flatten (.tapp (.tapp ipc2ProdITy ITy.nat) ITy.nat)
        (C.apply (interpTerm ipc2TM ipc2J (refuteInnerLet sig)))) (ITerm.natLit 1) := by
      cases exists_flatten_closedElim hksI with | intro sp hsp =>
        exact hasNormalForm_natLit_of_redStar_right (hsp.2 _)
          (eval_refute_inner_let sig ipc2Bot hks hasKind_ipc2Bot hsp.1)
    exact eval_ipc2J_case hkn (closedElim_nfBeta_nat hkn) hflL (hbr_eval _) (hbr_eval _)
  have hR : HasNormalForm IStep (C.apply (interpTerm ipc2TM ipc2J r)) (ITerm.natLit 7) :=
    eval_refute_outer_let sig ipc2Bot ipc2Bot hks hasKind_ipc2Bot hasKind_ipc2Bot (Conv.refl ITy.nat) F (v := 2)
      (fun q hq => by
        dsimp only [F]; rw [ipc2Case, iclosure_apply_ipc2Sym]; dsimp only [List.map]
        rw [refuteBodyClosure_apply_shift sig ipc2Bot hks hasKind_ipc2Bot q hq br]
        exact eval_ipc2J_case hkn (closedElim_nfBeta_nat hkn) (flatten_lift0_zero hksI) (hbr_eval _) (hbr_eval _))
  exact Exists.intro G (Exists.intro l (Exists.intro r (And.intro
    (.caseLet hasKind_constBot hasKind_ipc2Bot hasKind_ipc2Bot hasKind_ipc2Bot
      (Exists.intro (.var 0) (And.intro rfl (HasType.var rfl (hasKind_ipc2Ex hasKind_constBot))))
      (Exists.intro (.var 2) (And.intro rfl (HasType.var rfl (hasKind_ipc2Or hasKind_ipc2Bot hasKind_ipc2Bot))))
      (Exists.intro (.var 3) (And.intro rfl (HasType.var rfl hasKind_ipc2Bot)))
      (Exists.intro (.var 3) (And.intro rfl (HasType.var rfl hasKind_ipc2Bot))))
    (not_pfsGe_of_refute_lt C hasKind_ipc2Bot (Conv.refl ITy.nat) hL hR (by omega) rfl))))

/-- **Refutation 7 (`let(let)` / Rule `(*)`, Appendix B):** `IPC2LetPermMem.letLet` fails
`PFSGe`/`PFSGt` under `ipc2J` (`3 < 4`). -/
theorem ipc2_refute_let_let_star : exists G l r, IsRefutedLetPerm G ipc2Bot l r := by
  let sig := ipc2Ex constBot; let aux := ipc2LetContTy constBot ipc2Bot
  let G := [ipc2Ex constBot, sig, aux]
  have hks : HasKind ipc2TySig [] sig .star := hasKind_ipc2Ex hasKind_constBot
  have hka : HasKind ipc2TySig [] aux .star :=
    HasKind.tforall (HasKind.tarr (HasKind.tapp (hasKind_tyShift hasKind_constBot) (HasKind.tvar rfl)) hasKind_ipc2Bot)
  let F := ipc2Let (tyShift constBot) (tyShift ipc2Bot) (FTerm.var 2) (ftermTmShift (ftermTmTyShift (FTerm.var 2)))
  let l := ipc2Let constBot ipc2Bot (refuteInnerLet sig) (FTerm.var 2)
  let r := ipc2Let constBot ipc2Bot (FTerm.var 0) (FTerm.tlam .star (FTerm.lam (.tapp (tyShift constBot) (.tvar 0)) F))
  have hkn : HasKind interpSig [] ITy.nat .star := HasKind.tconst (S := interpSig) .nat
  have hksI : HasKind interpSig [] exConstBotI .star := interpTyCon_hasKind ipc2TM hks
  let C := mkRefuteClosure sig aux hks hka
  have hvn0 : HasNormalForm IStep (FTerm.app (FTerm.tapp (ITerm.lift (interpTyCon ipc2TM aux) (ITerm.natLit 0))
      ITy.nat) (ITerm.lift (.tapp constBotI ITy.nat) (ITerm.natLit 0))) (ITerm.natLit 0) :=
    hasNormalForm_natLit_of_redStar_right (RedStar.trans (istepStar_appL _
      (istepStar_lift_tapp .star (.tarr (.tapp constBotI (.tvar 0)) ITy.nat) ITy.nat (ITerm.natLit 0)))
      (istepStar_lift_app (.tapp constBotI ITy.nat) ITy.nat (ITerm.natLit 0) _))
      (eval_lift_closedElim hkn (closedElim_nfBeta_nat hkn) (hasNormalForm_natLit_self 0))
  have hL : HasNormalForm IStep (C.apply (interpTerm ipc2TM ipc2J l)) (ITerm.natLit 3) := by
    dsimp only [l]; rw [ipc2Let, iclosure_apply_ipc2Sym]; dsimp only [List.map]
    have hflL : HasNormalForm IStep (ITerm.flatten exConstBotI
        (C.apply (interpTerm ipc2TM ipc2J (refuteInnerLet sig)))) (ITerm.natLit 1) := by
      cases exists_flatten_closedElim hksI with | intro sp hsp =>
        exact hasNormalForm_natLit_of_redStar_right (hsp.2 _) (eval_refute_inner_let sig aux hks hka hsp.1)
    exact eval_ipc2J_let hkn (closedElim_nfBeta_nat hkn) hflL
      (eval_refute_inner_let_pushed sig aux hks hka hkn (Conv.refl ITy.nat)
        (fun x => iUnpack constBotI ITy.nat x (ITerm.lift (interpTyCon ipc2TM aux) (ITerm.natLit 0)))
        (fun _ _ h => istepStar_appL _ (istepStar_tappL _ h))
        (fun op x y => istepStar_iUnpack_binOp op constBotI ITy.nat x y _)
        (fun n => istepStar_iUnpack_lift constBotI ITy.nat n _)) hvn0
  have hR : HasNormalForm IStep (C.apply (interpTerm ipc2TM ipc2J r)) (ITerm.natLit 4) :=
    eval_refute_outer_let sig aux ipc2Bot hks hka hasKind_ipc2Bot (Conv.refl ITy.nat) F (v := 1) (fun q hq => by
      dsimp only [F]; rw [ipc2Let, iclosure_apply_ipc2Sym]; dsimp only [List.map]
      rw [refuteBodyClosure_apply_shift sig aux hks hka q hq (FTerm.var 2)]
      exact eval_ipc2J_let hkn (closedElim_nfBeta_nat hkn) (flatten_lift0_zero hksI)
        (hasNormalForm_natLit_of_redStar_right
          (istepStar_iUnpack_lift constBotI ITy.nat (ITerm.natLit 0)
            (ITerm.lift (interpTyCon ipc2TM aux) (ITerm.natLit 0)))
          (eval_lift_closedElim hkn (closedElim_nfBeta_nat hkn) (hasNormalForm_natLit_self 0))) hvn0)
  exact Exists.intro G (Exists.intro l (Exists.intro r (And.intro
    (.letLet hasKind_constBot hasKind_constBot hasKind_ipc2Bot
      (Exists.intro (.var 0) (And.intro rfl (HasType.var rfl hks)))
      (Exists.intro (.var 2) (And.intro rfl (HasType.var rfl (hasKind_ipc2Ex (hasKind_tyShift hasKind_constBot)))))
      (Exists.intro (.var 2) (And.intro rfl (HasType.var rfl hka))))
    (not_pfsGe_of_refute_lt C hasKind_ipc2Bot (Conv.refl ITy.nat) hL hR (by omega) rfl))))

/-- **Complete Refutation Bundle for All 7 `let`-Permutation `IPC2` Rules (Czajka & Kop 2019,
Appendix B):** Packages explicit refutation witnesses (`IsRefutedLetPerm`) for all 7 rules
(`eps(let)`, `@(let)`, `tapp(let)`, `pr1(let)`, `pr2(let)`, `case(let)`, and `let(let)` / Rule `(*)`). -/
theorem ipc2_all_7_let_perm_rules_refuted :
    (exists G l r, IsRefutedLetPerm G ipc2Bot l r) /\
    (exists G l r, IsRefutedLetPerm G (.tapp constBot ipc2Bot) l r) /\
    ((exists G l r, IsRefutedLetPerm G ipc2Bot l r) /\ (exists G l r, IsRefutedLetPerm G ipc2Bot l r) /\
      (exists G l r, IsRefutedLetPerm G ipc2Bot l r) /\ (exists G l r, IsRefutedLetPerm G ipc2Bot l r) /\
      (exists G l r, IsRefutedLetPerm G ipc2Bot l r)) :=
  And.intro ipc2_refute_eps_let (And.intro ipc2_refute_tapp_let
    (And.intro ipc2_refute_app_let (And.intro ipc2_refute_pr1_let
      (And.intro ipc2_refute_pr2_let (And.intro ipc2_refute_case_let ipc2_refute_let_let_star)))))

end PNP.Czajka19IPC2TerminationAndRefutations
