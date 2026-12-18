/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AlerTubellaG17ContextCutElimCore

/-!
# Subatomic Proof Systems: Natural Interpretations, Tameness, and Preservability

This module formalizes Section 4 (`Definitions 4.1, 4.3, 4.7, 4.8, 4.10, 4.13` and
`Examples 4.2, 4.4-4.6, 4.9`) of Andrea Aler Tubella and Alessio Guglielmi, *"Subatomic Proof
Systems: Splittable Systems"*, *ACM Transactions on Computational Logic* 19(1), Article 4
(2018), `doi:10.1145/3173544` (`arXiv:1703.10258v2`), plus the reusable `SeqTame` combinators and
weak-aware join lemmas used by `PNP.AlerTubellaG17TameSplitCore` for `[ATG17-E4]` `Propositions
4.14-4.16`, directly over `PNP.AlerTubellaG17ContextCutElimCore` with zero external imports and
zero `Classical.choice`.

## Main Components

1. **Natural Syntax (`NaturalSyntax`, `Def. 4.1`) and Interpretations (`NaturalInterp`, `Def. 4.3`):**
   - Partitions connectives `R` into self-dual atoms and logical connectives, defines partial
     interpretation maps `I : SAForm -> Option GForm` and natural representations `R : GForm ->
     SAForm` satisfying `I (R G) = some G`, and instantiates `SAKS` (`Ex. 4.4`) and `SAMLLS`
     (`Ex. 4.5-4.6`).
2. **Interpretable and Tame Derivations (`SeqInterp`, `SeqTame`, `Def. 4.7-4.8`) and `Def. 4.10, 4.13`:**
   - Captures interpretability of all sequential formulas and atom-scope restriction to equality
     rules, constructs `Ex. 4.9` non-tame vs. tame witnesses, and certifies `PreservableSystem`
     conditions `(1)-(5)` for `SAKS` and `SAMLLS`.
3. **Tame Derivation Combinators and Weak-Aware Joins:**
   - Establishes `SeqTame` closure under casts, `+`-append/prepend, vertical and horizontal
     composition, non-atomic contexts, `dualUnitTameSeq`, `downStrongOrWeakJoinT`,
     `downRightMatchJoinT`, and `unit1StrongDownJoinT`.
-/

set_option autoImplicit false

namespace PNP.AlerTubellaG17

/-! ## Section 1: Natural Syntax, Interpretation Maps, and Concrete Examples (`Def. 4.1-4.6`) -/

/-- Ordinary propositional formula language `GForm U0 R0 Atom` with constants `U0`, binary
connectives `R0`, and positive/negative atomic literals `Atom` (Section 4). -/
inductive GForm (U0 R0 Atom : Type) where
  | const (u : U0)
  | posLit (a : Atom)
  | negLit (a : Atom)
  | bin (r : R0) (lhs rhs : GForm U0 R0 Atom)
  deriving DecidableEq, Repr, Inhabited

namespace GForm

/-- De Morgan negation involution on ordinary propositional formulae `GForm`. -/
def dual {U0 R0 Atom : Type} (negU0 : U0 -> U0) (negR0 : R0 -> R0) :
    GForm U0 R0 Atom -> GForm U0 R0 Atom
  | .const u => .const (negU0 u)
  | .posLit a => .negLit a
  | .negLit a => .posLit a
  | .bin r A B => .bin (negR0 r) (A.dual negU0 negR0) (B.dual negU0 negR0)

/-- `GForm.dual` is an involution whenever `negU0` and `negR0` are involutive. -/
theorem dual_dual {U0 R0 Atom : Type} {negU0 : U0 -> U0} {negR0 : R0 -> R0}
    (hU : forall u : U0, negU0 (negU0 u) = u)
    (hR : forall r : R0, negR0 (negR0 r) = r) :
    forall G : GForm U0 R0 Atom, (G.dual negU0 negR0).dual negU0 negR0 = G
  | .const u => congrArg GForm.const (hU u)
  | .posLit _ | .negLit _ => rfl
  | .bin r A B => by simp only [dual, hR r, dual_dual hU hR A, dual_dual hU hR B]

end GForm

/-- Natural subatomic syntax structure for an ordinary logic `GForm U0 R0 Atom` (Definition 4.1):
partitions `R` into self-dual atoms (`isAtom = true`) bijecting with `Atom`, and non-atom logical
connectives (`isAtom = false`) bijecting with `R0`, with an injective embedding of constants
`U0 -> U`. -/
structure NaturalSyntax (U R U0 R0 Atom : Type) where
  -- Polarity assignment on subatomic connectives.
  pol : SAPolarity R
  -- Partition predicate selecting atom connectives (`Ats`).
  isAtom : R -> Bool
  -- Atoms are self-dual (`negR a = a`).
  atom_selfDual : forall r : R, isAtom r = true -> pol.negR r = r
  -- Non-atom connectives are closed under connective negation.
  nonAtom_negR : forall r : R, isAtom (pol.negR r) = isAtom r
  -- Injective map from ordinary constants `U0` into subatomic constants `U`.
  constInject : U0 -> U
  -- Injectivity of `constInject`.
  constInject_inj : forall u v : U0, constInject u = constInject v -> u = v
  -- Connective bijection `R0 -> R` landing outside `Ats`.
  connInject : R0 -> R
  -- Partial inverse `R -> Option R0`.
  connProj : R -> Option R0
  -- Every image of `connInject` is non-atom.
  connInject_nonAtom : forall r : R0, isAtom (connInject r) = false
  -- Left inverse on `R0`.
  connProj_inject : forall r : R0, connProj (connInject r) = some r
  -- Right inverse on non-atom `R`.
  connInject_proj : forall (r : R) (r0 : R0), connProj r = some r0 -> connInject r0 = r
  -- Every non-atom `r` projects to some `r0`.
  connProj_of_nonAtom : forall r : R, isAtom r = false -> (connProj r).isSome = true
  -- Atom bijection `Atom -> R` landing inside `Ats`.
  atomInject : Atom -> R
  -- Partial inverse `R -> Option Atom`.
  atomProj : R -> Option Atom
  -- Every image of `atomInject` is an atom.
  atomInject_isAtom : forall a : Atom, isAtom (atomInject a) = true
  -- Left inverse on `Atom`.
  atomProj_inject : forall a : Atom, atomProj (atomInject a) = some a
  -- Right inverse on atom `R`.
  atomInject_proj : forall (r : R) (a : Atom), atomProj r = some a -> atomInject a = r
  -- Every atom `r` projects to some `a`.
  atomProj_of_isAtom : forall r : R, isAtom r = true -> (atomProj r).isSome = true

/-- Natural interpretation map `interp : SAForm U R -> Option (GForm U0 R0 Atom)` and its
right-inverse natural representation `naturalRepr` (Definition 4.3). -/
structure NaturalInterp {U R U0 R0 Atom : Type} (ns : NaturalSyntax U R U0 R0 Atom) where
  -- Partial interpretation function `I : For -> Option Gor`.
  interp : SAForm U R -> Option (GForm U0 R0 Atom)
  -- Negative assignment constant `u1` (`u1 a u2` denotes positive atom `a`).
  u1 : U
  -- Positive assignment constant `u2` (`u2 a u1` denotes negative atom `bar a`).
  u2 : U
  -- `I(const u) = u` for every ordinary constant `u`.
  interp_const : forall u : U0, interp (.const (ns.constInject u)) = some (.const u)
  -- `I` commutes with every non-atom connective `r0 : R0`.
  interp_nonAtom : forall (r : R0) (A B : SAForm U R) (gA gB : GForm U0 R0 Atom),
    interp A = some gA -> interp B = some gB ->
    interp (.bin (ns.connInject r) A B) = some (.bin r gA gB)
  -- `I(u1 a u2) = a` for every atom `a`.
  interp_atom_pos : forall a : Atom,
    interp (.bin (ns.atomInject a) (.const u1) (.const u2)) = some (.posLit a)
  -- `I(u2 a u1) = bar a` for every atom `a`.
  interp_atom_neg : forall a : Atom,
    interp (.bin (ns.atomInject a) (.const u2) (.const u1)) = some (.negLit a)

namespace NaturalInterp

/-- Domain of definition `For^i` of an interpretation map (`(interp A).isSome`). -/
def isInterp {U R U0 R0 Atom : Type} {ns : NaturalSyntax U R U0 R0 Atom}
    (ni : NaturalInterp ns) (A : SAForm U R) : Bool :=
  (ni.interp A).isSome

/-- Natural representation map `R : Gor -> For` associated to `ni` (Definition 4.3). -/
def naturalRepr {U R U0 R0 Atom : Type} {ns : NaturalSyntax U R U0 R0 Atom}
    (ni : NaturalInterp ns) : GForm U0 R0 Atom -> SAForm U R
  | .const u => .const (ns.constInject u)
  | .posLit a => .bin (ns.atomInject a) (.const ni.u1) (.const ni.u2)
  | .negLit a => .bin (ns.atomInject a) (.const ni.u2) (.const ni.u1)
  | .bin r A B => .bin (ns.connInject r) (ni.naturalRepr A) (ni.naturalRepr B)

/-- Fundamental naturality round-trip `I(R(G)) = G` (Definition 4.3), proving surjectivity of `I`. -/
theorem interp_naturalRepr {U R U0 R0 Atom : Type} {ns : NaturalSyntax U R U0 R0 Atom}
    (ni : NaturalInterp ns) :
    forall G : GForm U0 R0 Atom, ni.interp (ni.naturalRepr G) = some G
  | .const u => ni.interp_const u
  | .posLit a => ni.interp_atom_pos a
  | .negLit a => ni.interp_atom_neg a
  | .bin r A B =>
      ni.interp_nonAtom r (ni.naturalRepr A) (ni.naturalRepr B) A B
        (ni.interp_naturalRepr A) (ni.interp_naturalRepr B)

end NaturalInterp

/-- Ordinary classical connectives for `KS` / `SKS` (`Example 4.2, 4.4`). -/
inductive CLConn where
  | and
  | or
  deriving DecidableEq, Repr, Inhabited

/-- Ordinary classical propositional formulae. -/
abbrev CLForm := GForm Bool CLConn Nat

/-- Atom predicate on `SAKSConn`. -/
def saksIsAtom : SAKSConn -> Bool
  | .atom _ => true
  | _ => false

/-- Natural syntax certification for `SAKS` (Example 4.2). -/
def saksNaturalSyntax : NaturalSyntax Bool SAKSConn Bool CLConn Nat where
  pol := SAKSConn.polarity
  isAtom := saksIsAtom
  atom_selfDual := fun r hr => by cases r <;> simp_all [saksIsAtom, SAKSConn.polarity, SAKSConn.negR]
  nonAtom_negR := fun r => by cases r <;> rfl
  constInject := id
  constInject_inj := fun _ _ h => h
  connInject := fun | .and => .and | .or => .or
  connProj := fun | .and => some .and | .or => some .or | .atom _ => none
  connInject_nonAtom := fun r => by cases r <;> rfl
  connProj_inject := fun r => by cases r <;> rfl
  connInject_proj := fun r r0 h => by cases r <;> cases r0 <;> simp_all
  connProj_of_nonAtom := fun r h => by cases r <;> simp_all [saksIsAtom]
  atomInject := SAKSConn.atom
  atomProj := fun | .atom a => some a | _ => none
  atomInject_isAtom := fun _ => rfl
  atomProj_inject := fun _ => rfl
  atomInject_proj := fun r a h => by cases r <;> simp_all
  atomProj_of_isAtom := fun r h => by cases r <;> simp_all [saksIsAtom]

private def saksAndOpt : Option Bool -> Option Bool -> Option Bool
  | some a, some b => some (a && b)
  | _, _ => none

private def saksOrOpt : Option Bool -> Option Bool -> Option Bool
  | some a, some b => some (a || b)
  | _, _ => none

private def sameConstAtomOpt : Option Bool -> Option Bool -> Option Bool
  | some false, some false => some false
  | some true, some true => some true
  | _, _ => none

private theorem sameConstAtomOpt_dual (x y : Option Bool) :
    sameConstAtomOpt (x.map not) (y.map not) = (sameConstAtomOpt x y).map not := by
  rcases x with _ | a <;> rcases y with _ | b <;> (try cases a) <;> (try cases b) <;> rfl

/-- Exact constant evaluator for `SAKS` subformulae modulo `SAKSConn.eqSpec`: recognizes formulae
equal to `.const false` or `.const true` (`0 /\ x` stays undefined when `x` is atomic unless
constant on both sides, matching `SAKSConn.eqSpec` including `0 a 0 = 0` and `1 a 1 = 1`). -/
def saksConstEval : SAForm Bool SAKSConn -> Option Bool
  | .const b => some b
  | .bin .and A B => saksAndOpt (saksConstEval A) (saksConstEval B)
  | .bin .or A B => saksOrOpt (saksConstEval A) (saksConstEval B)
  | .bin (.atom _) A B => sameConstAtomOpt (saksConstEval A) (saksConstEval B)

/-- Computable natural interpretation for `SAKS` (Example 4.4): `A a B` is interpretable iff
both `A` and `B` are equal to Boolean constants (`saksConstEval = some _`) in `SAEq`. -/
def saksInterp : SAForm Bool SAKSConn -> Option CLForm
  | .const b => some (.const b)
  | .bin .and A B =>
      match saksInterp A, saksInterp B with
      | some gA, some gB => some (.bin .and gA gB)
      | _, _ => none
  | .bin .or A B =>
      match saksInterp A, saksInterp B with
      | some gA, some gB => some (.bin .or gA gB)
      | _, _ => none
  | .bin (.atom a) A B =>
      match saksConstEval A, saksConstEval B with
      | some false, some false => some (.const false)
      | some true, some true => some (.const true)
      | some false, some true => some (.posLit a)
      | some true, some false => some (.negLit a)
      | _, _ => none

/-- Certified `NaturalInterp` instance for `SAKS` (Example 4.4). -/
def saksNaturalInterp : NaturalInterp saksNaturalSyntax where
  interp := saksInterp
  u1 := false
  u2 := true
  interp_const := fun _ => rfl
  interp_nonAtom := fun r A B gA gB hA hB => by
    cases r <;> simp [saksNaturalSyntax, saksInterp, hA, hB]
  interp_atom_pos := fun _ => rfl
  interp_atom_neg := fun _ => rfl

/-- **`Example 4.4` Concrete Witnesses (`SAKS`):**
1. `((false /\ true) a true) \/ true` interprets to `(posLit a) \/ true`.
2. `((true b false) /\ true) a false` is uninterpretable (`saksInterp = none`). -/
theorem saks_ex4_4_witness :
    saksInterp (.bin .or (.bin (.atom 0) (.bin .and (.const false) (.const true)) (.const true))
        (.const true)) = some (.bin .or (.posLit 0) (.const true)) /\
    saksInterp (.bin (.atom 0) (.bin .and (.bin (.atom 1) (.const true) (.const false)) (.const true))
        (.const false)) = none :=
  And.intro rfl rfl

/-- Ordinary multiplicative linear logic connectives (`Example 4.2, 4.5`). -/
inductive MLLLogicConn where
  | tensor
  | par
  deriving DecidableEq, Repr, Inhabited

/-- Ordinary multiplicative linear logic formulae. -/
abbrev MLLForm := GForm Bool MLLLogicConn Nat

/-- Atom predicate on `MLLConn`. -/
def mllIsAtom : MLLConn -> Bool
  | .atom _ => true
  | _ => false

/-- Natural syntax certification for `SAMLLS` (Example 4.2). -/
def mllNaturalSyntax : NaturalSyntax Bool MLLConn Bool MLLLogicConn Nat where
  pol := MLLConn.polarity
  isAtom := mllIsAtom
  atom_selfDual := fun r hr => by cases r <;> simp_all [mllIsAtom, MLLConn.polarity, MLLConn.negR]
  nonAtom_negR := fun r => by cases r <;> rfl
  constInject := id
  constInject_inj := fun _ _ h => h
  connInject := fun | .tensor => .tensor | .par => .par
  connProj := fun | .tensor => some .tensor | .par => some .par | .atom _ => none
  connInject_nonAtom := fun r => by cases r <;> rfl
  connProj_inject := fun r => by cases r <;> rfl
  connInject_proj := fun r r0 h => by cases r <;> cases r0 <;> simp_all
  connProj_of_nonAtom := fun r h => by cases r <;> simp_all [mllIsAtom]
  atomInject := MLLConn.atom
  atomProj := fun | .atom a => some a | _ => none
  atomInject_isAtom := fun _ => rfl
  atomProj_inject := fun _ => rfl
  atomInject_proj := fun r a h => by cases r <;> simp_all
  atomProj_of_isAtom := fun r h => by cases r <;> simp_all [mllIsAtom]

private def mllParOpt : Option Bool -> Option Bool -> Option Bool
  | some false, some b => some b
  | some b, some false => some b
  | _, _ => none

private def mllTensorOpt : Option Bool -> Option Bool -> Option Bool
  | some true, some b => some b
  | some b, some true => some b
  | _, _ => none

/-- Exact constant evaluator for `SAMLLS` subformulae modulo `MLLConn.eqSpec`: recognizes strictly
formulae equal to `.const false` (`bot`) or `.const true` (`one`) (`Ex. 4.5-4.6`), including
atomic constant equations `bot a bot = bot` and `one a one = one`, while rejecting `one par one`. -/
def mllConstEval : SAForm Bool MLLConn -> Option Bool
  | .const b => some b
  | .bin .par A B => mllParOpt (mllConstEval A) (mllConstEval B)
  | .bin .tensor A B => mllTensorOpt (mllConstEval A) (mllConstEval B)
  | .bin (.atom _) A B => sameConstAtomOpt (mllConstEval A) (mllConstEval B)

/-- Computable natural interpretation for `SAMLLS` (`Example 4.5-4.6`). -/
def mllInterp : SAForm Bool MLLConn -> Option MLLForm
  | .const b => some (.const b)
  | .bin .tensor A B =>
      match mllInterp A, mllInterp B with
      | some gA, some gB => some (.bin .tensor gA gB)
      | _, _ => none
  | .bin .par A B =>
      match mllInterp A, mllInterp B with
      | some gA, some gB => some (.bin .par gA gB)
      | _, _ => none
  | .bin (.atom a) A B =>
      match mllConstEval A, mllConstEval B with
      | some false, some false => some (.const false)
      | some true, some true => some (.const true)
      | some false, some true => some (.posLit a)
      | some true, some false => some (.negLit a)
      | _, _ => none

/-- Certified `NaturalInterp` instance for `SAMLLS` (Example 4.5). -/
def mllNaturalInterp : NaturalInterp mllNaturalSyntax where
  interp := mllInterp
  u1 := false
  u2 := true
  interp_const := fun _ => rfl
  interp_nonAtom := fun r A B gA gB hA hB => by
    cases r <;> simp [mllNaturalSyntax, mllInterp, hA, hB]
  interp_atom_pos := fun a => by
    simp [mllNaturalSyntax, mllInterp, mllConstEval]
  interp_atom_neg := fun a => by
    simp [mllNaturalSyntax, mllInterp, mllConstEval]

/-- **`Example 4.6` Concrete Witness (`SAMLLS`):**
1. `((false par false) a true) tensor false` interprets to `(posLit a) tensor false`.
2. `(one par one) a bot` is uninterpretable (`mllInterp = none`), because `one par one` is
   neither equal to `bot` nor `one` in `MLLConn.eqSpec`. -/
theorem mll_ex4_6_witness :
    mllInterp (.bin .tensor (.bin (.atom 0) (.bin .par (.const false) (.const false)) (.const true))
        (.const false)) = some (.bin .tensor (.posLit 0) (.const false)) /\
    mllInterp (.bin (.atom 0) (.bin .par (.const true) (.const true)) (.const false)) = none :=
  And.intro rfl rfl

/-! ## Section 2: Tame Derivations, Natural Systems, and Preservability (`Def. 4.7-4.13`) -/

/-- Interpretability predicate for sequential derivations (`Definition 4.7`): every endpoint formula
appearing in the sequential form lies in the domain of `isInterp` (hence every intermediate `=+`
step does too under `Preservable(1)`). -/
inductive SeqInterp {U R : Type} [DecidableEq U] [DecidableEq R]
    (sys : SASystem U R) (zero : U) (isInterp : SAForm U R -> Bool) :
    {A B : SAForm U R} -> SeqDeriv sys zero A B -> Prop where
  | base {A B : SAForm U R} (heq : SAPlusDeriv sys.eqSpec sys.plus zero A B)
      (hA : isInterp A = true) (hB : isInterp B = true) :
      SeqInterp sys zero isInterp (.base heq)
  | snoc {A B C D : SAForm U R}
      {init : SeqDeriv sys zero A B} {ctx : SACtx U R} {rule : SARule U R}
      {hr : sys.allows rule = true} {hn : rule.isPlusRule sys.plus zero = false}
      {hp : B = ctx.fill (rule.prem sys.pol)} {hc : C = ctx.fill (rule.concl sys.pol)}
      {heq : SAPlusDeriv sys.eqSpec sys.plus zero C D}
      (hinit : SeqInterp sys zero isInterp init)
      (hC : isInterp C = true) (hD : isInterp D = true) :
      SeqInterp sys zero isInterp (.snoc init ctx rule hr hn hp hc heq)

/-- Tameness predicate for sequential derivations (`Definition 4.8`): the derivation is
interpretable and every non-`=+` rule applied strictly inside the scope of an atom is an equality
rule (`rule.isEq = true`). -/
inductive SeqTame {U R : Type} [DecidableEq U] [DecidableEq R]
    (sys : SASystem U R) (zero : U)
    (isInterp : SAForm U R -> Bool) (isAtom : R -> Bool) :
    {A B : SAForm U R} -> SeqDeriv sys zero A B -> Prop where
  | base {A B : SAForm U R} (heq : SAPlusDeriv sys.eqSpec sys.plus zero A B)
      (hA : isInterp A = true) (hB : isInterp B = true) :
      SeqTame sys zero isInterp isAtom (.base heq)
  | snoc {A B C D : SAForm U R}
      {init : SeqDeriv sys zero A B} {ctx : SACtx U R} {rule : SARule U R}
      {hr : sys.allows rule = true} {hn : rule.isPlusRule sys.plus zero = false}
      {hp : B = ctx.fill (rule.prem sys.pol)} {hc : C = ctx.fill (rule.concl sys.pol)}
      {heq : SAPlusDeriv sys.eqSpec sys.plus zero C D}
      (hinit : SeqTame sys zero isInterp isAtom init)
      (hC : isInterp C = true) (hD : isInterp D = true)
      (hscope : ctx.hasScopePred isAtom = true -> rule.isEq = true) :
      SeqTame sys zero isInterp isAtom (.snoc init ctx rule hr hn hp hc heq)

/-- Interpretability of an open-deduction derivation (`Definition 4.7`): its sequential form is
interpretable. -/
def SADerivInterp {U R : Type} [DecidableEq U] [DecidableEq R]
    (sys : SASystem U R) (zero : U) (isInterp : SAForm U R -> Bool)
    {A B : SAForm U R} (d : SADeriv sys A B) : Prop :=
  SeqInterp sys zero isInterp (d.toSeq (zero := zero))

/-- Tameness of an open-deduction derivation (`Definition 4.8`): its sequential form is tame. -/
def SADerivTame {U R : Type} [DecidableEq U] [DecidableEq R]
    (sys : SASystem U R) (zero : U)
    (isInterp : SAForm U R -> Bool) (isAtom : R -> Bool)
    {A B : SAForm U R} (d : SADeriv sys A B) : Prop :=
  SeqTame sys zero isInterp isAtom (d.toSeq (zero := zero))

/-- Every tame derivation is interpretable. -/
theorem seqTame_to_seqInterp {U R : Type} [DecidableEq U] [DecidableEq R]
    {sys : SASystem U R} {zero : U}
    {isInterp : SAForm U R -> Bool} {isAtom : R -> Bool} :
    {A B : SAForm U R} -> {s : SeqDeriv sys zero A B} ->
    SeqTame sys zero isInterp isAtom s -> SeqInterp sys zero isInterp s
  | _, _, _, .base heq hA hB => .base heq hA hB
  | _, _, _, .snoc hinit hC hD _ => .snoc (seqTame_to_seqInterp hinit) hC hD

/-- Start formula of a tame `SeqDeriv` is interpretable. -/
theorem seqTame_start_interp {U R : Type} [DecidableEq U] [DecidableEq R]
    {sys : SASystem U R} {zero : U}
    {isInterp : SAForm U R -> Bool} {isAtom : R -> Bool} :
    {A B : SAForm U R} -> {s : SeqDeriv sys zero A B} ->
    SeqTame sys zero isInterp isAtom s -> isInterp A = true
  | _, _, _, .base _ hA _ => hA
  | _, _, _, .snoc hinit _ _ _ => seqTame_start_interp hinit

/-- End formula of a tame `SeqDeriv` is interpretable. -/
theorem seqTame_end_interp {U R : Type} [DecidableEq U] [DecidableEq R]
    {sys : SASystem U R} {zero : U}
    {isInterp : SAForm U R -> Bool} {isAtom : R -> Bool} :
    {A B : SAForm U R} -> {s : SeqDeriv sys zero A B} ->
    SeqTame sys zero isInterp isAtom s -> isInterp B = true
  | _, _, _, .base _ _ hB => hB
  | _, _, _, .snoc _ _ hD _ => hD

/-- **`Example 4.9` Witnesses (`SAMLLS`):**
1. Applying `down .tensor .par` inside `(.atom 0)` is interpretable (`SeqInterp`) yet not tame
   (`SeqTame -> False`). (Note: using nested `.atom 0` inside `.atom 1` in the paper text makes
   endpoints uninterpretable under `Ex. 4.6`; non-atomic `down` inside `.atom 0` satisfies both.)
2. Applying `unitIntroL .par false` (`.one = .bot .par .one`) inside `(.atom 0)` is tame. -/
def ex4_9_nonTameDeriv :
    SeqDeriv MLLConn.splittable.toSASystem false
      (.bin (.atom 0)
        (.bin .tensor (.bin .par (.const true) (.const false)) (.bin .par (.const false) (.const false)))
        (.const false))
      (.bin (.atom 0)
        (.bin .par (.bin .tensor (.const true) (.const false)) (.bin .par (.const false) (.const false)))
        (.const false)) :=
  .snoc (.base (.refl _))
    (.binL (.atom 0) .hole (.const false))
    (.down .tensor .par (.const true) (.const false) (.const false) (.const false))
    (MLLConn.splittable.allows_down .tensor _ _ _ _)
    (by decide) rfl rfl (.refl _)

/-- Proof that `ex4_9_nonTameDeriv` is interpretable yet non-tame. -/
theorem ex4_9_nonTame_witness :
    SeqInterp MLLConn.splittable.toSASystem false (mllNaturalInterp.isInterp)
      ex4_9_nonTameDeriv /\
    (SeqTame MLLConn.splittable.toSASystem false (mllNaturalInterp.isInterp) mllIsAtom
      ex4_9_nonTameDeriv -> False) := by
  refine And.intro ?_ ?_
  . dsimp only [ex4_9_nonTameDeriv]
    exact .snoc (.base (.refl _) (by decide) (by decide)) (by decide) (by decide)
  . intro ht
    dsimp only [ex4_9_nonTameDeriv] at ht
    cases ht with
    | snoc _ _ _ hscope =>
        have hbad : SARule.isEq
            (.down MLLConn.tensor MLLConn.par (.const true) (.const false)
              (.const false) (.const false)) = true := hscope rfl
        cases hbad

/-- Concrete `Example 4.9` tame derivation applying an equality rule inside an atom scope. -/
def ex4_9_tameDeriv :
    SeqDeriv MLLConn.splittable.toSASystem false
      (.bin (.atom 0) (.const true) (.const false))
      (.bin (.atom 0) (.bin .par (.const false) (.const true)) (.const false)) :=
  .base (.binCong (.atom 0) (.symm (.unitL (plus := MLLConn.par) rfl (.const true)))
    (.refl (.const false)))

/-- Proof that `ex4_9_tameDeriv` is tame. -/
theorem ex4_9_tame_witness :
    SeqTame MLLConn.splittable.toSASystem false (mllNaturalInterp.isInterp) mllIsAtom
      ex4_9_tameDeriv := by
  dsimp only [ex4_9_tameDeriv]
  exact .base _ (by decide) (by decide)

/-- Natural correspondence between a subatomic system `sys` (with `NaturalInterp ni`) and an
ordinary propositional proof system `SyDeriv : GForm -> GForm -> Type` (Definition 4.10). -/
structure NaturalSystem {U R U0 R0 Atom : Type} [DecidableEq U] [DecidableEq R]
    (sys : SASystem U R) (zero : U)
    {ns : NaturalSyntax U R U0 R0 Atom} (ni : NaturalInterp ns)
    (SyDeriv : GForm U0 R0 Atom -> GForm U0 R0 Atom -> Type) : Type where
  -- Forward soundness: every tame `sys` derivation maps to an ordinary `SyDeriv` on `I`.
  toOrdinary : forall {A B : SAForm U R} {gA gB : GForm U0 R0 Atom}
      (d : SeqDeriv sys zero A B),
      SeqTame sys zero ni.isInterp ns.isAtom d ->
      ni.interp A = some gA -> ni.interp B = some gB ->
      SyDeriv gA gB
  -- Backward completeness: every ordinary `SyDeriv` lifts to a tame `sys` derivation on `R`.
  ofOrdinary : forall {gA gB : GForm U0 R0 Atom},
      SyDeriv gA gB ->
      PSigma (fun d : SeqDeriv sys zero (ni.naturalRepr gA) (ni.naturalRepr gB) =>
        SeqTame sys zero ni.isInterp ns.isAtom d)

/-- Preservable subatomic system (`Definition 4.13`, Conditions `(1)-(5)` plus naturality of
non-atom connectives and self-duality of atoms). -/
structure PreservableSystem {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) : Type where
  -- Atom connective predicate (`Ats`).
  isAtom : R -> Bool
  -- Interpretability predicate (`For^i`).
  isInterp : SAForm U R -> Bool
  -- Atoms are self-dual (`negR a = a`).
  atom_selfDual : forall a : R, isAtom a = true -> S.pol.negR a = a
  -- Non-atom connectives are closed under `negR`.
  nonAtom_negR : forall r : R, isAtom (S.pol.negR r) = isAtom r
  -- Truth unit `1` is interpretable.
  interp_unit1 : isInterp (.const S.unit1) = true
  -- Falsehood unit `0` is interpretable.
  interp_unit0 : isInterp (.const S.unit0) = true
  -- Non-atom connectives preserve interpretability (`Def. 4.3`).
  interp_nonAtom_bin : forall (r : R) (A B : SAForm U R),
    isAtom r = false -> isInterp A = true -> isInterp B = true -> isInterp (.bin r A B) = true
  -- Condition (1): interpretability is closed under `=+`.
  plus_preserves_interp : forall A B : SAForm U R,
    SAPlusDeriv S.eqSpec S.plus S.unit0 A B -> isInterp A = true -> isInterp B = true
  -- Condition (2): subformulae of interpretable compound formulae are interpretable.
  bin_interp_elim : forall (r : R) (A B : SAForm U R),
    isInterp (.bin r A B) = true -> isInterp A = true /\ isInterp B = true
  -- Condition (3): replacing atom arguments by `=+`-complements preserves interpretability.
  atom_comp_interp : forall (a : R) (A B A' B' : SAForm U R),
    isAtom a = true -> isInterp (.bin a A B) = true ->
    SAEq S.eqSpec S.negU S.pol.negR (.bin S.plus A A') (.const S.unit1) ->
    SAEq S.eqSpec S.negU S.pol.negR (.bin S.plus B B') (.const S.unit1) ->
    isInterp (.bin a A' B') = true
  -- Condition (4): interpretability is closed under De Morgan dual `SAForm.dual`.
  dual_preserves_interp : forall A : SAForm U R,
    isInterp A = true -> isInterp (A.dual S.negU S.pol.negR) = true
  -- Condition (5a): atoms are non-associative.
  atom_nonAssoc : forall a : R, isAtom a = true -> S.eqSpec.isAssoc a = false
  -- Condition (5b): atoms are non-commutative.
  atom_nonComm : forall a : R, isAtom a = true -> S.eqSpec.isComm a = false
  -- Condition (5c): atoms are non-unitary.
  atom_noUnit : forall a : R, isAtom a = true -> S.eqSpec.unitOf a = none

namespace PreservableSystem

/-- Every atom is distinct from `S.plus` (from Condition `(5a)` since `plus` is associative). -/
theorem atom_ne_plus {U R : Type} [DecidableEq U] [DecidableEq R] {S : SplittableSystem U R}
    (P : PreservableSystem S) {a : R} (ha : P.isAtom a = true) : Ne a S.plus := by
  intro heq
  subst heq
  have h1 := P.atom_nonAssoc S.plus ha
  rw [S.plus_assoc] at h1
  cases h1

/-- `S.plus` is not an atom. -/
theorem plus_not_atom {U R : Type} [DecidableEq U] [DecidableEq R] {S : SplittableSystem U R}
    (P : PreservableSystem S) : P.isAtom S.plus = false := by
  cases ha : P.isAtom S.plus
  . rfl
  . exact False.elim (P.atom_ne_plus ha rfl)

/-- `S.times` is not an atom. -/
theorem times_not_atom {U R : Type} [DecidableEq U] [DecidableEq R] {S : SplittableSystem U R}
    (P : PreservableSystem S) : P.isAtom S.times = false := by
  have h := P.nonAtom_negR S.times
  rw [S.times_dual, P.plus_not_atom] at h
  exact h.symm

/-- Both `isAtom (strongOf r)` and `isAtom (weakOf r)` equal `isAtom r`. -/
theorem isAtom_strongOf {U R : Type} [DecidableEq U] [DecidableEq R] {S : SplittableSystem U R}
    (P : PreservableSystem S) (r : R) : P.isAtom (S.pol.strongOf r) = P.isAtom r := by
  dsimp only [SAPolarity.strongOf]
  cases S.pol.isStrong r
  . exact P.nonAtom_negR r
  . rfl

/-- `isAtom (weakOf r)` equals `isAtom r`. -/
theorem isAtom_weakOf {U R : Type} [DecidableEq U] [DecidableEq R] {S : SplittableSystem U R}
    (P : PreservableSystem S) (r : R) : P.isAtom (S.pol.weakOf r) = P.isAtom r := by
  dsimp only [SAPolarity.weakOf]
  cases S.pol.isWeak r
  . exact P.nonAtom_negR r
  . rfl

/-- `isInterp` is invariant in both directions along `SAPlusDeriv`. -/
theorem plus_interp_iff {U R : Type} [DecidableEq U] [DecidableEq R] {S : SplittableSystem U R}
    (P : PreservableSystem S) {A B : SAForm U R}
    (d : SAPlusDeriv S.eqSpec S.plus S.unit0 A B) :
    P.isInterp A = true <-> P.isInterp B = true :=
  Iff.intro (P.plus_preserves_interp A B d) (P.plus_preserves_interp B A (.symm d))

private theorem saksAndOpt_assoc (x y z : Option Bool) :
    saksAndOpt (saksAndOpt x y) z = saksAndOpt x (saksAndOpt y z) := by
  rcases x with _ | a <;> rcases y with _ | b <;> rcases z with _ | c <;>
    (try cases a) <;> (try cases b) <;> (try cases c) <;> rfl

private theorem saksAndOpt_comm (x y : Option Bool) : saksAndOpt x y = saksAndOpt y x := by
  rcases x with _ | a <;> rcases y with _ | b <;> (try cases a) <;> (try cases b) <;> rfl

private theorem saksAndOpt_unitR (x : Option Bool) : saksAndOpt x (some true) = x := by
  rcases x with _ | a <;> (try cases a) <;> rfl

private theorem saksAndOpt_unitL (x : Option Bool) : saksAndOpt (some true) x = x := by
  rcases x with _ | a <;> (try cases a) <;> rfl

private theorem saksOrOpt_assoc (x y z : Option Bool) :
    saksOrOpt (saksOrOpt x y) z = saksOrOpt x (saksOrOpt y z) := by
  rcases x with _ | a <;> rcases y with _ | b <;> rcases z with _ | c <;>
    (try cases a) <;> (try cases b) <;> (try cases c) <;> rfl

private theorem saksOrOpt_comm (x y : Option Bool) : saksOrOpt x y = saksOrOpt y x := by
  rcases x with _ | a <;> rcases y with _ | b <;> (try cases a) <;> (try cases b) <;> rfl

private theorem saksOrOpt_unitR (x : Option Bool) : saksOrOpt x (some false) = x := by
  rcases x with _ | a <;> (try cases a) <;> rfl

private theorem saksOrOpt_unitL (x : Option Bool) : saksOrOpt (some false) x = x := by
  rcases x with _ | a <;> (try cases a) <;> rfl

private theorem saksAndOpt_dual (x y : Option Bool) :
    saksOrOpt (x.map not) (y.map not) = (saksAndOpt x y).map not := by
  rcases x with _ | a <;> rcases y with _ | b <;> (try cases a) <;> (try cases b) <;> rfl

private theorem saksOrOpt_dual (x y : Option Bool) :
    saksAndOpt (x.map not) (y.map not) = (saksOrOpt x y).map not := by
  rcases x with _ | a <;> rcases y with _ | b <;> (try cases a) <;> (try cases b) <;> rfl

/-- Every atom-free `SAKS` formula evaluates to a constant in `saksConstEval`. -/
theorem saks_constEval_of_atomFree :
    forall A : SAForm Bool SAKSConn,
    SACtx.hasFormPred saksIsAtom A = false -> (saksConstEval A).isSome = true
  | .const _, _ => rfl
  | .bin .and A B, h => by
      simp only [SACtx.hasFormPred, saksIsAtom, Bool.false_or, Bool.or_eq_false_iff] at h
      have hA := saks_constEval_of_atomFree A h.1
      have hB := saks_constEval_of_atomFree B h.2
      dsimp only [saksConstEval]
      cases hqA : saksConstEval A <;> cases hqB : saksConstEval B <;> simp_all [saksAndOpt]
  | .bin .or A B, h => by
      simp only [SACtx.hasFormPred, saksIsAtom, Bool.false_or, Bool.or_eq_false_iff] at h
      have hA := saks_constEval_of_atomFree A h.1
      have hB := saks_constEval_of_atomFree B h.2
      dsimp only [saksConstEval]
      cases hqA : saksConstEval A <;> cases hqB : saksConstEval B <;> simp_all [saksOrOpt]
  | .bin (.atom _) _ _, h => by simp [SACtx.hasFormPred, saksIsAtom] at h

/-- Constant-evaluating `SAKS` subformulae are interpretable (`saksNaturalInterp.isInterp = true`). -/
theorem saks_isInterp_of_constEval :
    forall (A : SAForm Bool SAKSConn) (b : Bool),
    saksConstEval A = some b -> saksNaturalInterp.isInterp A = true
  | .const _, _, _ => rfl
  | .bin .and A B, b, h => by
      dsimp only [saksConstEval] at h
      cases hA : saksConstEval A with
      | none => rw [hA] at h; cases h
      | some va =>
          cases hB : saksConstEval B with
          | none => rw [hA, hB] at h; cases h
          | some vb =>
              have iA := saks_isInterp_of_constEval A va hA
              have iB := saks_isInterp_of_constEval B vb hB
              dsimp only [NaturalInterp.isInterp, saksNaturalInterp, saksInterp] at iA iB |-
              cases qA : saksInterp A <;> cases qB : saksInterp B <;> simp_all
  | .bin .or A B, b, h => by
      dsimp only [saksConstEval] at h
      cases hA : saksConstEval A with
      | none => rw [hA] at h; cases h
      | some va =>
          cases hB : saksConstEval B with
          | none => rw [hA, hB] at h; cases h
          | some vb =>
              have iA := saks_isInterp_of_constEval A va hA
              have iB := saks_isInterp_of_constEval B vb hB
              dsimp only [NaturalInterp.isInterp, saksNaturalInterp, saksInterp] at iA iB |-
              cases qA : saksInterp A <;> cases qB : saksInterp B <;> simp_all
  | .bin (.atom _) A B, b, h => by
      dsimp only [saksConstEval] at h
      rcases hA : saksConstEval A with _ | va <;> rcases hB : saksConstEval B with _ | vb <;>
        (try cases va) <;> (try cases vb) <;>
        simp_all [sameConstAtomOpt, NaturalInterp.isInterp, saksNaturalInterp, saksInterp]

/-- Every atom-free `SAKS` formula is interpretable (`saksNaturalInterp.isInterp = true`). -/
theorem saks_isInterp_of_atomFree (A : SAForm Bool SAKSConn)
    (h : SACtx.hasFormPred saksIsAtom A = false) : saksNaturalInterp.isInterp A = true := by
  have hs := saks_constEval_of_atomFree A h
  cases hE : saksConstEval A with
  | none => rw [hE] at hs; cases hs
  | some b => exact saks_isInterp_of_constEval A b hE

private theorem saksConstEval_dual (X : SAForm Bool SAKSConn) :
    saksConstEval (X.dual not SAKSConn.negR) = (saksConstEval X).map not := by
  induction X with
  | const b => rfl
  | bin r X1 X2 ih1 ih2 =>
      cases r with
      | and =>
          dsimp only [SAForm.dual, SAKSConn.negR, saksConstEval]
          rw [ih1, ih2, saksAndOpt_dual]
      | or =>
          dsimp only [SAForm.dual, SAKSConn.negR, saksConstEval]
          rw [ih1, ih2, saksOrOpt_dual]
      | atom _ =>
          dsimp only [SAForm.dual, SAKSConn.negR, saksConstEval]
          rw [ih1, ih2, sameConstAtomOpt_dual]

/-- Every `SAEq` step in `SAKS` preserves `saksConstEval`. -/
theorem saks_constEval_eq_of_saeq {A B : SAForm Bool SAKSConn}
    (h : SAEq SAKSConn.eqSpec not SAKSConn.negR A B) :
    saksConstEval A = saksConstEval B := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | binCong r _ _ ih1 ih2 =>
      cases r <;> dsimp only [saksConstEval] <;> rw [ih1, ih2]
  | dualCong _ ih => rw [saksConstEval_dual, saksConstEval_dual, ih]
  | assoc r hr A B C =>
      cases r with
      | and => exact saksAndOpt_assoc _ _ _
      | or => exact saksOrOpt_assoc _ _ _
      | atom _ => cases hr
  | comm r hr A B =>
      cases r with
      | and => exact saksAndOpt_comm _ _
      | or => exact saksOrOpt_comm _ _
      | atom _ => cases hr
  | unitR r u hu A =>
      cases r with
      | and =>
          have : u = true := by cases u <;> simp_all [SAKSConn.eqSpec]
          subst this; exact saksAndOpt_unitR _
      | or =>
          have : u = false := by cases u <;> simp_all [SAKSConn.eqSpec]
          subst this; exact saksOrOpt_unitR _
      | atom _ => cases hu
  | unitL r u hu A =>
      cases r with
      | and =>
          have : u = true := by cases u <;> simp_all [SAKSConn.eqSpec]
          subst this; exact saksAndOpt_unitL _
      | or =>
          have : u = false := by cases u <;> simp_all [SAKSConn.eqSpec]
          subst this; exact saksOrOpt_unitL _
      | atom _ => cases hu
  | constAssign v r w u hc =>
      cases r with
      | and =>
          cases v <;> cases w <;> cases u <;>
            simp_all [SAKSConn.eqSpec, saksConstEval, saksAndOpt]
      | or =>
          cases v <;> cases w <;> cases u <;>
            simp_all [SAKSConn.eqSpec, saksConstEval, saksOrOpt]
      | atom _ =>
          cases v <;> cases w <;> cases u <;>
            simp_all [SAKSConn.eqSpec, saksConstEval, sameConstAtomOpt]
  | constId _ _ hc => cases hc

end PreservableSystem

private theorem saks_interp_or_iff (A B : SAForm Bool SAKSConn) :
    saksNaturalInterp.isInterp (.bin .or A B) = true <->
    saksNaturalInterp.isInterp A = true /\ saksNaturalInterp.isInterp B = true := by
  dsimp only [NaturalInterp.isInterp, saksNaturalInterp, saksInterp]
  cases saksInterp A <;> cases saksInterp B <;> simp

private theorem saks_interp_and_iff (A B : SAForm Bool SAKSConn) :
    saksNaturalInterp.isInterp (.bin .and A B) = true <->
    saksNaturalInterp.isInterp A = true /\ saksNaturalInterp.isInterp B = true := by
  dsimp only [NaturalInterp.isInterp, saksNaturalInterp, saksInterp]
  cases saksInterp A <;> cases saksInterp B <;> simp

private theorem saks_interp_atom_iff (a : Nat) (A B : SAForm Bool SAKSConn) :
    saksNaturalInterp.isInterp (.bin (.atom a) A B) = true <->
    (saksConstEval A).isSome = true /\ (saksConstEval B).isSome = true := by
  dsimp only [NaturalInterp.isInterp, saksNaturalInterp, saksInterp]
  rcases saksConstEval A with _ | va <;> rcases saksConstEval B with _ | vb <;>
    (try cases va) <;> (try cases vb) <;> simp

private theorem saks_plus_interp_iff :
    forall {A B : SAForm Bool SAKSConn},
    SAPlusDeriv SAKSConn.eqSpec .or false A B ->
    (saksNaturalInterp.isInterp A = true <-> saksNaturalInterp.isInterp B = true)
  | _, _, .refl _ => Iff.rfl
  | _, _, .symm d => (saks_plus_interp_iff d).symm
  | _, _, .trans d1 d2 => (saks_plus_interp_iff d1).trans (saks_plus_interp_iff d2)
  | _, _, .binCong r d1 d2 => by
      cases r with
      | and =>
          rw [saks_interp_and_iff, saks_interp_and_iff, saks_plus_interp_iff d1,
            saks_plus_interp_iff d2]
      | or =>
          rw [saks_interp_or_iff, saks_interp_or_iff, saks_plus_interp_iff d1,
            saks_plus_interp_iff d2]
      | atom a =>
          rw [saks_interp_atom_iff, saks_interp_atom_iff,
            PreservableSystem.saks_constEval_eq_of_saeq d1.toSAEq,
            PreservableSystem.saks_constEval_eq_of_saeq d2.toSAEq]
  | _, _, .assoc _ A B C => by
      simp only [saks_interp_or_iff, and_assoc]
  | _, _, .comm _ A B => by
      simp only [saks_interp_or_iff, and_comm]
  | _, _, .unitR _ A => by
      have ht : saksNaturalInterp.isInterp (.const false) = true := rfl
      simp only [saks_interp_or_iff, ht, and_true]
  | _, _, .unitL _ A => by
      have ht : saksNaturalInterp.isInterp (.const false) = true := rfl
      simp only [saks_interp_or_iff, ht, true_and]
  | _, _, .constAssign v w u _ => by
      have hp : saksNaturalInterp.isInterp (.bin .or (.const v) (.const w)) = true := rfl
      have hq : saksNaturalInterp.isInterp (.const u) = true := rfl
      exact Iff.intro (fun _ => hq) (fun _ => hp)

private theorem saks_plus_preserves_interp
    (A B : SAForm Bool SAKSConn) (d : SAPlusDeriv SAKSConn.eqSpec .or false A B)
    (h : saksNaturalInterp.isInterp A = true) : saksNaturalInterp.isInterp B = true :=
  (saks_plus_interp_iff d).mp h

private theorem saks_dual_preserves_interp :
    forall A : SAForm Bool SAKSConn,
    saksNaturalInterp.isInterp A = true ->
    saksNaturalInterp.isInterp (A.dual not SAKSConn.negR) = true
  | .const _, _ => rfl
  | .bin .and A B, h => by
      rw [saks_interp_and_iff] at h
      dsimp only [SAForm.dual, SAKSConn.negR]
      rw [saks_interp_or_iff]
      exact And.intro (saks_dual_preserves_interp A h.1) (saks_dual_preserves_interp B h.2)
  | .bin .or A B, h => by
      rw [saks_interp_or_iff] at h
      dsimp only [SAForm.dual, SAKSConn.negR]
      rw [saks_interp_and_iff]
      exact And.intro (saks_dual_preserves_interp A h.1) (saks_dual_preserves_interp B h.2)
  | .bin (.atom a) A B, h => by
      rw [saks_interp_atom_iff] at h
      dsimp only [SAForm.dual, SAKSConn.negR]
      rw [saks_interp_atom_iff, PreservableSystem.saksConstEval_dual,
        PreservableSystem.saksConstEval_dual]
      cases hA : saksConstEval A <;> cases hB : saksConstEval B <;> simp_all

/-- Inline `0-BB` certification that `SAKS` is a `PreservableSystem` (`Definition 4.13`). -/
def saksPreservable : PreservableSystem SAKSConn.splittable where
  isAtom := saksIsAtom
  isInterp := saksNaturalInterp.isInterp
  atom_selfDual := fun r hr => by
    cases r with
    | and | or => cases hr
    | atom a => rfl
  nonAtom_negR := fun r => by cases r <;> rfl
  interp_unit1 := rfl
  interp_unit0 := rfl
  interp_nonAtom_bin := fun r A B hr hA hB => by
    cases r with
    | and => exact (saks_interp_and_iff A B).mpr (And.intro hA hB)
    | or => exact (saks_interp_or_iff A B).mpr (And.intro hA hB)
    | atom _ => cases hr
  plus_preserves_interp := saks_plus_preserves_interp
  bin_interp_elim := fun r A B h => by
    cases r with
    | and => exact (saks_interp_and_iff A B).mp h
    | or => exact (saks_interp_or_iff A B).mp h
    | atom a =>
        have ha := (saks_interp_atom_iff a A B).mp h
        cases hA : saksConstEval A with
        | none => rw [hA] at ha; cases ha.1
        | some va =>
            cases hB : saksConstEval B with
            | none => rw [hB] at ha; cases ha.2
            | some vb =>
                exact And.intro (PreservableSystem.saks_isInterp_of_constEval A va hA)
                  (PreservableSystem.saks_isInterp_of_constEval B vb hB)
  atom_comp_interp := fun r A B A' B' hr _ hA hB => by
    cases r with
    | and | or => cases hr
    | atom a =>
        rw [saks_interp_atom_iff]
        have hEA := PreservableSystem.saks_constEval_eq_of_saeq hA
        have hEB := PreservableSystem.saks_constEval_eq_of_saeq hB
        dsimp only [SAKSConn.splittable, saksConstEval] at hEA hEB
        have hRight : forall {x y : Option Bool}, saksOrOpt x y = some true -> y.isSome = true := by
          intro x y hxy
          rcases x with _ | a <;> rcases y with _ | b <;>
            (try cases a) <;> (try cases b) <;> cases hxy <;> rfl
        exact And.intro (hRight hEA) (hRight hEB)
  dual_preserves_interp := saks_dual_preserves_interp
  atom_nonAssoc := fun a ha => by
    cases a with
    | and | or => cases ha
    | atom _ => rfl
  atom_nonComm := fun a ha => by
    cases a with
    | and | or => cases ha
    | atom _ => rfl
  atom_noUnit := fun a ha => by
    cases a with
    | and | or => cases ha
    | atom _ => rfl

private theorem mllParOpt_assoc (x y z : Option Bool) :
    mllParOpt (mllParOpt x y) z = mllParOpt x (mllParOpt y z) := by
  rcases x with _ | a <;> rcases y with _ | b <;> rcases z with _ | c <;>
    (try cases a) <;> (try cases b) <;> (try cases c) <;> rfl

private theorem mllParOpt_comm (x y : Option Bool) : mllParOpt x y = mllParOpt y x := by
  rcases x with _ | a <;> rcases y with _ | b <;> (try cases a) <;> (try cases b) <;> rfl

private theorem mllParOpt_unitR (x : Option Bool) : mllParOpt x (some false) = x := by
  rcases x with _ | a <;> (try cases a) <;> rfl

private theorem mllParOpt_unitL (x : Option Bool) : mllParOpt (some false) x = x := by
  rcases x with _ | a <;> (try cases a) <;> rfl

private theorem mllTensorOpt_assoc (x y z : Option Bool) :
    mllTensorOpt (mllTensorOpt x y) z = mllTensorOpt x (mllTensorOpt y z) := by
  rcases x with _ | a <;> rcases y with _ | b <;> rcases z with _ | c <;>
    (try cases a) <;> (try cases b) <;> (try cases c) <;> rfl

private theorem mllTensorOpt_comm (x y : Option Bool) : mllTensorOpt x y = mllTensorOpt y x := by
  rcases x with _ | a <;> rcases y with _ | b <;> (try cases a) <;> (try cases b) <;> rfl

private theorem mllTensorOpt_unitR (x : Option Bool) : mllTensorOpt x (some true) = x := by
  rcases x with _ | a <;> (try cases a) <;> rfl

private theorem mllTensorOpt_unitL (x : Option Bool) : mllTensorOpt (some true) x = x := by
  rcases x with _ | a <;> (try cases a) <;> rfl

private theorem mllParOpt_dual (x y : Option Bool) :
    mllTensorOpt (x.map not) (y.map not) = (mllParOpt x y).map not := by
  rcases x with _ | a <;> rcases y with _ | b <;> (try cases a) <;> (try cases b) <;> rfl

private theorem mllTensorOpt_dual (x y : Option Bool) :
    mllParOpt (x.map not) (y.map not) = (mllTensorOpt x y).map not := by
  rcases x with _ | a <;> rcases y with _ | b <;> (try cases a) <;> (try cases b) <;> rfl

private theorem mllConstEval_plus_eq :
    forall A B : SAForm Bool MLLConn,
    SAPlusDeriv MLLConn.eqSpec .par false A B -> mllConstEval A = mllConstEval B
  | _, _, .refl _ => rfl
  | _, _, .symm d => (mllConstEval_plus_eq _ _ d).symm
  | _, _, .trans d1 d2 => (mllConstEval_plus_eq _ _ d1).trans (mllConstEval_plus_eq _ _ d2)
  | _, _, .binCong r d1 d2 => by
      cases r <;> dsimp only [mllConstEval] <;>
        rw [mllConstEval_plus_eq _ _ d1, mllConstEval_plus_eq _ _ d2]
  | _, _, .assoc _ A B C => mllParOpt_assoc _ _ _
  | _, _, .comm _ A B => mllParOpt_comm _ _
  | _, _, .unitR _ A => mllParOpt_unitR _
  | _, _, .unitL _ A => mllParOpt_unitL _
  | _, _, .constAssign v w u h => by
      cases v <;> cases w <;> cases u <;> simp_all [MLLConn.eqSpec, mllConstEval, mllParOpt]

private theorem mllConstEval_dual (X : SAForm Bool MLLConn) :
    mllConstEval (X.dual not MLLConn.negR) = (mllConstEval X).map not := by
  induction X with
  | const b => rfl
  | bin r X1 X2 ih1 ih2 =>
      cases r with
      | par =>
          dsimp only [SAForm.dual, MLLConn.negR, mllConstEval]
          rw [ih1, ih2, mllParOpt_dual]
      | tensor =>
          dsimp only [SAForm.dual, MLLConn.negR, mllConstEval]
          rw [ih1, ih2, mllTensorOpt_dual]
      | atom _ =>
          dsimp only [SAForm.dual, MLLConn.negR, mllConstEval]
          rw [ih1, ih2, sameConstAtomOpt_dual]

private theorem mllConstEval_saeq :
    forall {A B : SAForm Bool MLLConn},
    SAEq MLLConn.eqSpec not MLLConn.negR A B -> mllConstEval A = mllConstEval B := by
  intro A B h
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | binCong r _ _ ih1 ih2 =>
      cases r <;> dsimp only [mllConstEval] <;> rw [ih1, ih2]
  | dualCong _ ih => rw [mllConstEval_dual, mllConstEval_dual, ih]
  | assoc r hr A B C =>
      cases r with
      | par => exact mllParOpt_assoc _ _ _
      | tensor => exact mllTensorOpt_assoc _ _ _
      | atom _ => cases hr
  | comm r hr A B =>
      cases r with
      | par => exact mllParOpt_comm _ _
      | tensor => exact mllTensorOpt_comm _ _
      | atom _ => cases hr
  | unitR r u hu A =>
      cases r with
      | par =>
          have : u = false := by cases u <;> simp_all [MLLConn.eqSpec]
          subst this; exact mllParOpt_unitR _
      | tensor =>
          have : u = true := by cases u <;> simp_all [MLLConn.eqSpec]
          subst this; exact mllTensorOpt_unitR _
      | atom _ => cases hu
  | unitL r u hu A =>
      cases r with
      | par =>
          have : u = false := by cases u <;> simp_all [MLLConn.eqSpec]
          subst this; exact mllParOpt_unitL _
      | tensor =>
          have : u = true := by cases u <;> simp_all [MLLConn.eqSpec]
          subst this; exact mllTensorOpt_unitL _
      | atom _ => cases hu
  | constAssign v r w u h =>
      cases r with
      | par =>
          cases v <;> cases w <;> cases u <;> simp_all [MLLConn.eqSpec, mllConstEval, mllParOpt]
      | tensor =>
          cases v <;> cases w <;> cases u <;> simp_all [MLLConn.eqSpec, mllConstEval, mllTensorOpt]
      | atom _ =>
          cases v <;> cases w <;> cases u <;>
            simp_all [MLLConn.eqSpec, mllConstEval, sameConstAtomOpt]
  | constId _ _ h => cases h

private theorem mll_isInterp_of_constEval :
    forall (A : SAForm Bool MLLConn) (b : Bool),
    mllConstEval A = some b -> mllNaturalInterp.isInterp A = true
  | .const _, _, _ => rfl
  | .bin .par A B, b, h => by
      dsimp only [mllConstEval] at h
      cases hA : mllConstEval A with
      | none => rw [hA] at h; cases h
      | some va =>
          cases hB : mllConstEval B with
          | none => rw [hA, hB] at h; cases va <;> cases h
          | some vb =>
              have iA := mll_isInterp_of_constEval A va hA
              have iB := mll_isInterp_of_constEval B vb hB
              dsimp only [NaturalInterp.isInterp, mllNaturalInterp, mllInterp] at iA iB |-
              cases qA : mllInterp A <;> cases qB : mllInterp B <;> simp_all
  | .bin .tensor A B, b, h => by
      dsimp only [mllConstEval] at h
      cases hA : mllConstEval A with
      | none => rw [hA] at h; cases h
      | some va =>
          cases hB : mllConstEval B with
          | none => rw [hA, hB] at h; cases va <;> cases h
          | some vb =>
              have iA := mll_isInterp_of_constEval A va hA
              have iB := mll_isInterp_of_constEval B vb hB
              dsimp only [NaturalInterp.isInterp, mllNaturalInterp, mllInterp] at iA iB |-
              cases qA : mllInterp A <;> cases qB : mllInterp B <;> simp_all
  | .bin (.atom _) A B, b, h => by
      dsimp only [mllConstEval] at h
      rcases hA : mllConstEval A with _ | va <;> rcases hB : mllConstEval B with _ | vb <;>
        (try cases va) <;> (try cases vb) <;>
        simp_all [sameConstAtomOpt, NaturalInterp.isInterp, mllNaturalInterp, mllInterp]

private theorem mll_interp_tensor_iff (A B : SAForm Bool MLLConn) :
    mllNaturalInterp.isInterp (.bin .tensor A B) = true <->
    mllNaturalInterp.isInterp A = true /\ mllNaturalInterp.isInterp B = true := by
  dsimp only [NaturalInterp.isInterp, mllNaturalInterp, mllInterp]
  cases mllInterp A <;> cases mllInterp B <;> simp

private theorem mll_interp_par_iff (A B : SAForm Bool MLLConn) :
    mllNaturalInterp.isInterp (.bin .par A B) = true <->
    mllNaturalInterp.isInterp A = true /\ mllNaturalInterp.isInterp B = true := by
  dsimp only [NaturalInterp.isInterp, mllNaturalInterp, mllInterp]
  cases mllInterp A <;> cases mllInterp B <;> simp

private theorem mll_interp_atom_iff (a : Nat) (A B : SAForm Bool MLLConn) :
    mllNaturalInterp.isInterp (.bin (.atom a) A B) = true <->
    (mllConstEval A).isSome = true /\ (mllConstEval B).isSome = true := by
  dsimp only [NaturalInterp.isInterp, mllNaturalInterp, mllInterp]
  cases mllConstEval A <;> cases mllConstEval B <;> simp
  case some.some va vb => cases va <;> cases vb <;> rfl

private theorem mll_plus_interp_iff :
    forall {A B : SAForm Bool MLLConn},
    SAPlusDeriv MLLConn.eqSpec .par false A B ->
    (mllNaturalInterp.isInterp A = true <-> mllNaturalInterp.isInterp B = true)
  | _, _, .refl _ => Iff.rfl
  | _, _, .symm d => (mll_plus_interp_iff d).symm
  | _, _, .trans d1 d2 => (mll_plus_interp_iff d1).trans (mll_plus_interp_iff d2)
  | _, _, .binCong r d1 d2 => by
      cases r with
      | tensor =>
          have h1 := mll_plus_interp_iff d1
          have h2 := mll_plus_interp_iff d2
          rw [mll_interp_tensor_iff, mll_interp_tensor_iff, h1, h2]
      | par =>
          have h1 := mll_plus_interp_iff d1
          have h2 := mll_plus_interp_iff d2
          rw [mll_interp_par_iff, mll_interp_par_iff, h1, h2]
      | atom a =>
          rw [mll_interp_atom_iff, mll_interp_atom_iff,
            mllConstEval_plus_eq _ _ d1, mllConstEval_plus_eq _ _ d2]
  | _, _, .assoc _ A B C => by
      simp only [mll_interp_par_iff, and_assoc]
  | _, _, .comm _ A B => by
      simp only [mll_interp_par_iff, and_comm]
  | _, _, .unitR _ A => by
      have ht : mllNaturalInterp.isInterp (.const false) = true := rfl
      simp only [mll_interp_par_iff, ht, and_true]
  | _, _, .unitL _ A => by
      have ht : mllNaturalInterp.isInterp (.const false) = true := rfl
      simp only [mll_interp_par_iff, ht, true_and]
  | _, _, .constAssign v w u h => by
      have hp : mllNaturalInterp.isInterp (.bin .par (.const v) (.const w)) = true := by
        cases v <;> cases w <;> rfl
      have hq : mllNaturalInterp.isInterp (.const u) = true := rfl
      exact Iff.intro (fun _ => hq) (fun _ => hp)

private theorem mll_dual_preserves_interp :
    forall A : SAForm Bool MLLConn,
    mllNaturalInterp.isInterp A = true ->
    mllNaturalInterp.isInterp (A.dual not MLLConn.negR) = true
  | .const _, _ => rfl
  | .bin .tensor A B, h => by
      rw [mll_interp_tensor_iff] at h
      dsimp only [SAForm.dual, MLLConn.negR]
      rw [mll_interp_par_iff]
      exact And.intro (mll_dual_preserves_interp A h.1) (mll_dual_preserves_interp B h.2)
  | .bin .par A B, h => by
      rw [mll_interp_par_iff] at h
      dsimp only [SAForm.dual, MLLConn.negR]
      rw [mll_interp_tensor_iff]
      exact And.intro (mll_dual_preserves_interp A h.1) (mll_dual_preserves_interp B h.2)
  | .bin (.atom a) A B, h => by
      rw [mll_interp_atom_iff] at h
      dsimp only [SAForm.dual, MLLConn.negR]
      rw [mll_interp_atom_iff, mllConstEval_dual, mllConstEval_dual]
      cases hA : mllConstEval A <;> cases hB : mllConstEval B <;> simp_all

/-- Inline `0-BB` certification that `SAMLLS` is a `PreservableSystem` (`Definition 4.13`). -/
def mllPreservable : PreservableSystem MLLConn.splittable where
  isAtom := mllIsAtom
  isInterp := mllNaturalInterp.isInterp
  atom_selfDual := fun r hr => by
    cases r with
    | tensor | par => cases hr
    | atom _ => rfl
  nonAtom_negR := fun r => by cases r <;> rfl
  interp_unit1 := rfl
  interp_unit0 := rfl
  interp_nonAtom_bin := fun r A B hr hA hB => by
    cases r with
    | tensor => exact (mll_interp_tensor_iff A B).mpr (And.intro hA hB)
    | par => exact (mll_interp_par_iff A B).mpr (And.intro hA hB)
    | atom _ => cases hr
  plus_preserves_interp := fun _ _ d h => (mll_plus_interp_iff d).mp h
  bin_interp_elim := fun r A B h => by
    cases r with
    | tensor => exact (mll_interp_tensor_iff A B).mp h
    | par => exact (mll_interp_par_iff A B).mp h
    | atom a =>
        have ha := (mll_interp_atom_iff a A B).mp h
        cases hA : mllConstEval A with
        | none => rw [hA] at ha; cases ha.1
        | some va =>
            cases hB : mllConstEval B with
            | none => rw [hB] at ha; cases ha.2
            | some vb =>
                exact And.intro (mll_isInterp_of_constEval A va hA)
                  (mll_isInterp_of_constEval B vb hB)
  atom_comp_interp := fun r A B A' B' hr _ hA hB => by
    cases r with
    | tensor | par => cases hr
    | atom a =>
        rw [mll_interp_atom_iff]
        have hEA := mllConstEval_saeq hA
        have hEB := mllConstEval_saeq hB
        dsimp only [MLLConn.splittable, mllConstEval] at hEA hEB
        have hRight : forall {x y : Option Bool}, mllParOpt x y = some true -> y.isSome = true := by
          intro x y hxy
          rcases x with _ | a <;> rcases y with _ | b <;>
            (try cases a) <;> (try cases b) <;> cases hxy <;> rfl
        exact And.intro (hRight hEA) (hRight hEB)
  dual_preserves_interp := mll_dual_preserves_interp
  atom_nonAssoc := fun a ha => by
    cases a with
    | tensor | par => cases ha
    | atom _ => rfl
  atom_nonComm := fun a ha => by
    cases a with
    | tensor | par => cases ha
    | atom _ => rfl
  atom_noUnit := fun a ha => by
    cases a with
    | tensor | par => cases ha
    | atom _ => rfl

/-! ## Section 3: Tame Derivation Combinators and Weak-Aware Joins -/

/-- Valid equality steps are allowed in `S.toSASystem`. -/
theorem allowsEqT {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) {step : SAEqStep U R} (h : step.isValid S.eqSpec = true) :
    S.toSASystem.allows (.eq step) = true := h

/-- Lift a valid `SAEqStep` directly into a `SeqDeriv` of `S.toSASystem`. -/
def allowsEqStepT {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (step : SAEqStep U R) (h : step.isValid S.eqSpec = true) :
    SeqDeriv S.toSASystem S.unit0 step.prem step.concl :=
  SeqDeriv.ofEqStep step (allowsEqT S h) (step.isPlusStep S.toSASystem.plus S.unit0) rfl

/-- Exact `+`-length `1` for non-`=+` equality steps built by `allowsEqStepT`. -/
theorem plusLen_allowsEqStepT_of_nonPlus {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (step : SAEqStep U R) (h : step.isValid S.eqSpec = true)
    (hp : step.isPlusStep S.toSASystem.plus S.unit0 = false) :
    (allowsEqStepT S step h).plusLen = 1 := by
  dsimp only [allowsEqStepT]
  rw [SeqDeriv.plusLen_ofEqStep, hp]
  rfl

/-- Bound `(allowsEqStepT S step h).plusLen <= 1`. -/
theorem plusLen_allowsEqStepT_le {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (step : SAEqStep U R) (h : step.isValid S.eqSpec = true) :
    (allowsEqStepT S step h).plusLen <= 1 := by
  dsimp only [allowsEqStepT]
  rw [SeqDeriv.plusLen_ofEqStep]
  cases step.isPlusStep S.toSASystem.plus S.unit0 <;> simp

/-- Splittable-typed wrapper for `SeqDeriv.appendPlus`. -/
def appendPlusT {U R : Type} [DecidableEq U] [DecidableEq R]
    {S : SplittableSystem U R} {A B C : SAForm U R}
    (s : SeqDeriv S.toSASystem S.unit0 A B)
    (h : SAPlusDeriv S.eqSpec S.plus S.unit0 B C) :
    SeqDeriv S.toSASystem S.unit0 A C :=
  s.appendPlus h

/-- `appendPlusT` preserves `plusLen`. -/
@[simp] theorem plusLen_appendPlusT {U R : Type} [DecidableEq U] [DecidableEq R]
    {S : SplittableSystem U R} {A B C : SAForm U R}
    (s : SeqDeriv S.toSASystem S.unit0 A B)
    (h : SAPlusDeriv S.eqSpec S.plus S.unit0 B C) :
    (appendPlusT s h).plusLen = s.plusLen :=
  SeqDeriv.plusLen_appendPlus s h

/-- `appendPlusT` preserves `isEqOnly`. -/
@[simp] theorem isEqOnly_appendPlusT {U R : Type} [DecidableEq U] [DecidableEq R]
    {S : SplittableSystem U R} {A B C : SAForm U R}
    (s : SeqDeriv S.toSASystem S.unit0 A B)
    (h : SAPlusDeriv S.eqSpec S.plus S.unit0 B C) :
    (appendPlusT s h).isEqOnly = s.isEqOnly :=
  SeqDeriv.isEqOnly_appendPlus s h

/-- Splittable-typed wrapper for `SeqDeriv.prependPlus`. -/
def prependPlusT {U R : Type} [DecidableEq U] [DecidableEq R]
    {S : SplittableSystem U R} {A B C : SAForm U R}
    (h : SAPlusDeriv S.eqSpec S.plus S.unit0 A B)
    (s : SeqDeriv S.toSASystem S.unit0 B C) :
    SeqDeriv S.toSASystem S.unit0 A C :=
  SeqDeriv.prependPlus h s

/-- `prependPlusT` preserves `plusLen`. -/
@[simp] theorem plusLen_prependPlusT {U R : Type} [DecidableEq U] [DecidableEq R]
    {S : SplittableSystem U R} {A B C : SAForm U R}
    (h : SAPlusDeriv S.eqSpec S.plus S.unit0 A B)
    (s : SeqDeriv S.toSASystem S.unit0 B C) :
    (prependPlusT h s).plusLen = s.plusLen := by
  dsimp only [prependPlusT]
  exact SeqDeriv.plusLen_prependPlus h s

/-- Pure-`+` contexts never contain an atom above the hole. -/
theorem ctx_hasScopePred_purePlus {U R : Type} [DecidableEq U] [DecidableEq R]
    {S : SplittableSystem U R} (P : PreservableSystem S) :
    (ctx : SACtx U R) -> ctx.isPurePlus S.plus = true -> ctx.hasScopePred P.isAtom = false
  | .hole, _ => rfl
  | .binL r K _, h => by
      simp only [SACtx.isPurePlus, Bool.and_eq_true, beq_iff_eq] at h
      rw [SACtx.hasScopePred, h.1, P.plus_not_atom, Bool.false_or]
      exact ctx_hasScopePred_purePlus P K h.2
  | .binR r _ K, h => by
      simp only [SACtx.isPurePlus, Bool.and_eq_true, beq_iff_eq] at h
      rw [SACtx.hasScopePred, h.1, P.plus_not_atom, Bool.false_or]
      exact ctx_hasScopePred_purePlus P K h.2

/-- Filling a non-atomic context with `A` preserves interpretability of `A` downward. -/
theorem ctx_fill_isInterp_of_nonAtom {U R : Type} [DecidableEq U] [DecidableEq R]
    {S : SplittableSystem U R} (P : PreservableSystem S) :
    (ctx : SACtx U R) -> {A : SAForm U R} ->
    ctx.hasScopePred P.isAtom = false -> P.isInterp (ctx.fill A) = true -> P.isInterp A = true
  | .hole, _, _, h => h
  | .binL r K R0, A, hctx, h => by
      simp only [SACtx.hasScopePred, Bool.or_eq_false_iff] at hctx
      exact ctx_fill_isInterp_of_nonAtom P K hctx.2 (P.bin_interp_elim r (K.fill A) R0 h).1
  | .binR r L0 K, A, hctx, h => by
      simp only [SACtx.hasScopePred, Bool.or_eq_false_iff] at hctx
      exact ctx_fill_isInterp_of_nonAtom P K hctx.2 (P.bin_interp_elim r L0 (K.fill A) h).2

/-- Replacing the hole in an interpretable non-atomic context by another interpretable formula
preserves interpretability. -/
theorem ctx_fill_replace_isInterp_of_nonAtom {U R : Type} [DecidableEq U] [DecidableEq R]
    {S : SplittableSystem U R} (P : PreservableSystem S) :
    (ctx : SACtx U R) -> {A B : SAForm U R} ->
    ctx.hasScopePred P.isAtom = false ->
    P.isInterp (ctx.fill A) = true -> P.isInterp B = true -> P.isInterp (ctx.fill B) = true
  | .hole, _, _, _, _, hB => hB
  | .binL r K R0, A, B, hctx, hA, hB => by
      simp only [SACtx.hasScopePred, Bool.or_eq_false_iff] at hctx
      have hel := P.bin_interp_elim r (K.fill A) R0 hA
      exact P.interp_nonAtom_bin r (K.fill B) R0 hctx.1
        (ctx_fill_replace_isInterp_of_nonAtom P K hctx.2 hel.1 hB) hel.2
  | .binR r L0 K, A, B, hctx, hA, hB => by
      simp only [SACtx.hasScopePred, Bool.or_eq_false_iff] at hctx
      have hel := P.bin_interp_elim r L0 (K.fill A) hA
      exact P.interp_nonAtom_bin r L0 (K.fill B) hctx.1 hel.1
        (ctx_fill_replace_isInterp_of_nonAtom P K hctx.2 hel.2 hB)

/-- Casting endpoints of a `SeqDeriv` preserves `SeqTame`. -/
theorem seqTame_cast {U R : Type} [DecidableEq U] [DecidableEq R]
    {sys : SASystem U R} {zero : U} {isInterp : SAForm U R -> Bool} {isAtom : R -> Bool}
    {A1 A2 B1 B2 : SAForm U R} (h1 : A1 = A2) (h2 : B1 = B2)
    {s : SeqDeriv sys zero A1 B1} (ht : SeqTame sys zero isInterp isAtom s) :
    SeqTame sys zero isInterp isAtom (s.cast h1 h2) := by
  subst h1; subst h2; exact ht

/-- Appending an `SAPlusDeriv` tail preserves `SeqTame` under Condition `(1)`. -/
theorem seqTame_appendPlus {U R : Type} [DecidableEq U] [DecidableEq R]
    {S : SplittableSystem U R} (P : PreservableSystem S) {A B C : SAForm U R}
    {s : SeqDeriv S.toSASystem S.unit0 A B} (ht : SeqTame S.toSASystem S.unit0 P.isInterp P.isAtom s)
    (d : SAPlusDeriv S.eqSpec S.plus S.unit0 B C) :
    SeqTame S.toSASystem S.unit0 P.isInterp P.isAtom (appendPlusT s d) := by
  dsimp only [appendPlusT]
  cases ht with
  | base heq hA hB => exact .base (.trans heq d) hA (P.plus_preserves_interp _ _ d hB)
  | snoc hinit hC hD hscope =>
      exact .snoc hinit hC (P.plus_preserves_interp _ _ d hD) hscope

/-- Prepending an `SAPlusDeriv` head preserves `SeqTame` under Condition `(1)`. -/
theorem seqTame_prependPlus {U R : Type} [DecidableEq U] [DecidableEq R]
    {S : SplittableSystem U R} (P : PreservableSystem S) {A B C : SAForm U R}
    (d : SAPlusDeriv S.eqSpec S.plus S.unit0 A B) :
    {s : SeqDeriv S.toSASystem S.unit0 B C} ->
    SeqTame S.toSASystem S.unit0 P.isInterp P.isAtom s ->
    SeqTame S.toSASystem S.unit0 P.isInterp P.isAtom (prependPlusT d s)
  | .base heq, .base _ hB hC => by
      dsimp only [prependPlusT, SeqDeriv.prependPlus]
      exact .base (.trans d heq) ((P.plus_interp_iff d).mpr hB) hC
  | .snoc init ctx r hr hn hp hc heq, .snoc hinit hC hD hscope => by
      dsimp only [prependPlusT, SeqDeriv.prependPlus]
      exact .snoc (seqTame_prependPlus P d hinit) hC hD hscope

/-- Sequential composition `SeqDeriv.append` preserves `SeqTame`. -/
theorem seqTame_append {U R : Type} [DecidableEq U] [DecidableEq R]
    {S : SplittableSystem U R} (P : PreservableSystem S) {A B C : SAForm U R}
    {s1 : SeqDeriv S.toSASystem S.unit0 A B}
    (ht1 : SeqTame S.toSASystem S.unit0 P.isInterp P.isAtom s1) :
    {s2 : SeqDeriv S.toSASystem S.unit0 B C} ->
    SeqTame S.toSASystem S.unit0 P.isInterp P.isAtom s2 ->
    SeqTame S.toSASystem S.unit0 P.isInterp P.isAtom (s1.append s2)
  | .base heq, .base _ _ _ => seqTame_appendPlus P ht1 heq
  | .snoc init ctx r hr hn hp hc heq, .snoc hinit hC hD hscope => by
      dsimp only [SeqDeriv.append]
      exact .snoc (seqTame_append P ht1 hinit) hC hD hscope

/-- Lifting a tame derivation into a non-atomic context preserves `SeqTame`. -/
theorem seqTame_inCtx_nonAtom {U R : Type} [DecidableEq U] [DecidableEq R]
    {S : SplittableSystem U R} (P : PreservableSystem S) (K : SACtx U R)
    (hK : K.hasScopePred P.isAtom = false) :
    {A B : SAForm U R} -> {s : SeqDeriv S.toSASystem S.unit0 A B} ->
    SeqTame S.toSASystem S.unit0 P.isInterp P.isAtom s ->
    P.isInterp (K.fill A) = true ->
    SeqTame S.toSASystem S.unit0 P.isInterp P.isAtom (s.inCtx K)
  | _, _, .base heq, .base _ _ hB, hKA => by
      unfold SeqDeriv.inCtx
      exact .base (heq.inCtx K) hKA (ctx_fill_replace_isInterp_of_nonAtom P K hK hKA hB)
  | _, D, .snoc (C := C) init ctx r hr hn hp hc heq, .snoc hinit hC hD hscope, hKA => by
      unfold SeqDeriv.inCtx
      have ih := seqTame_inCtx_nonAtom P K hK hinit hKA
      have hKB := seqTame_end_interp ih
      have hKC : P.isInterp (K.fill C) = true :=
        ctx_fill_replace_isInterp_of_nonAtom P K hK hKB hC
      have hKD : P.isInterp (K.fill D) = true :=
        ctx_fill_replace_isInterp_of_nonAtom P K hK hKB hD
      have hscope' : (K.comp ctx).hasScopePred P.isAtom = true -> r.isEq = true := by
        intro hsc
        rw [SACtx.hasScopePred_comp, hK, Bool.false_or] at hsc
        exact hscope hsc
      exact .snoc ih hKC hKD hscope'

/-- Horizontal composition across a non-atomic connective preserves `SeqTame`. -/
theorem seqTame_hcomp_nonAtom {U R : Type} [DecidableEq U] [DecidableEq R]
    {S : SplittableSystem U R} (P : PreservableSystem S) (c : R) (hc : P.isAtom c = false)
    {A1 B1 A2 B2 : SAForm U R}
    {s1 : SeqDeriv S.toSASystem S.unit0 A1 B1} {s2 : SeqDeriv S.toSASystem S.unit0 A2 B2}
    (ht1 : SeqTame S.toSASystem S.unit0 P.isInterp P.isAtom s1)
    (ht2 : SeqTame S.toSASystem S.unit0 P.isInterp P.isAtom s2) :
    SeqTame S.toSASystem S.unit0 P.isInterp P.isAtom (SeqDeriv.hcomp c s1 s2) := by
  have h12 : P.isInterp (.bin c A1 A2) = true :=
    P.interp_nonAtom_bin c A1 A2 hc (seqTame_start_interp ht1) (seqTame_start_interp ht2)
  have hb12 : P.isInterp (.bin c B1 A2) = true :=
    P.interp_nonAtom_bin c B1 A2 hc (seqTame_end_interp ht1) (seqTame_start_interp ht2)
  exact seqTame_append P
    (seqTame_inCtx_nonAtom P (.binL c .hole A2) (by simp [SACtx.hasScopePred, hc]) ht1 h12)
    (seqTame_inCtx_nonAtom P (.binR c B1 .hole) (by simp [SACtx.hasScopePred, hc]) ht2 hb12)

/-- A single rule at `.hole` with interpretable endpoints is tame. -/
theorem seqTame_singleRule {U R : Type} [DecidableEq U] [DecidableEq R]
    {S : SplittableSystem U R} (P : PreservableSystem S)
    (r : SARule U R) (hr : S.toSASystem.allows r = true)
    (hp : r.isPlusRule S.plus S.unit0 = false)
    (hPrem : P.isInterp (r.prem S.pol) = true)
    (hConcl : P.isInterp (r.concl S.pol) = true) :
    SeqTame S.toSASystem S.unit0 P.isInterp P.isAtom
      (SeqDeriv.singleRule (zero := S.unit0) r hr hp) :=
  .snoc (.base (.refl _) hPrem hPrem) hConcl hConcl (fun h => by cases h)

private theorem seqTame_ofEqStepAux {U R : Type} [DecidableEq U] [DecidableEq R]
    {S : SplittableSystem U R} (P : PreservableSystem S)
    (step : SAEqStep U R) (h : step.isValid S.eqSpec = true)
    (hPrem : P.isInterp step.prem = true) (hConcl : P.isInterp step.concl = true) :
    (b : Bool) -> (hb : step.isPlusStep S.toSASystem.plus S.unit0 = b) ->
    SeqTame S.toSASystem S.unit0 P.isInterp P.isAtom
      (SeqDeriv.ofEqStep step (allowsEqT S h) b hb)
  | true, hb => by
      dsimp only [SeqDeriv.ofEqStep]
      exact .base (step.toSAPlusDeriv (allowsEqT S h) hb) hPrem hConcl
  | false, hb => by
      dsimp only [SeqDeriv.ofEqStep]
      exact seqTame_singleRule P (.eq step) (allowsEqT S h) hb hPrem hConcl

/-- Certifies `SeqTame` for `allowsEqStepT` given interpretable endpoints. -/
theorem seqTame_allowsEqStepT {U R : Type} [DecidableEq U] [DecidableEq R]
    {S : SplittableSystem U R} (P : PreservableSystem S)
    (step : SAEqStep U R) (h : step.isValid S.eqSpec = true)
    (hPrem : P.isInterp step.prem = true) (hConcl : P.isInterp step.concl = true) :
    SeqTame S.toSASystem S.unit0 P.isInterp P.isAtom (allowsEqStepT S step h) :=
  seqTame_ofEqStepAux P step h hPrem hConcl (step.isPlusStep S.toSASystem.plus S.unit0) rfl

/-- Constructive tame sequential form of Lemma 3.4 (`dualUnitTameSeq`): from `1 -> u + C`,
builds `negU u -> C` without using private helpers. -/
def dualUnitTameSeq {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (u : U) (C : SAForm U R)
    (phi : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus (.const u) C)) :
    SeqDeriv S.toSASystem S.unit0 (.const (S.negU u)) C :=
  let zero := S.unit0
  let pU : SAForm U R := .bin S.plus (.const (S.negU u)) (.const zero)
  let s0 : SAPlusDeriv S.eqSpec S.plus zero (.const (S.negU u)) pU :=
    .symm (.unitR S.unit0_of_plus (.const (S.negU u)))
  let s1 := allowsEqStepT S (.unitIntroR S.times S.unit1 pU) (beq_iff_eq.mpr S.unit1_of_times)
  let s2 := phi.inCtx (.binR S.times pU .hole)
  let s3 := (SeqDeriv.singleRule
    (.down S.times S.plus (.const (S.negU u)) (.const zero) (.const u) C)
    (S.allows_down _ _ _ _ _) rfl).cast rfl
    (by dsimp only [SplittableSystem.toSASystem, SARule.concl]; rw [S.weakOf_times])
  let s4 := (allowsEqStepT S (.constAssignFwd (S.negU u) S.times u zero)
    (S.const_comp_times u)).inCtx (.binL S.plus .hole (.bin S.plus (.const zero) C))
  let s5 : SAPlusDeriv S.eqSpec S.plus zero
      (.bin S.plus (.const zero) (.bin S.plus (.const zero) C)) C :=
    .trans (.unitL S.unit0_of_plus (.bin S.plus (.const zero) C)) (.unitL S.unit0_of_plus C)
  appendPlusT (((prependPlusT s0 s1).append s2).append (s3.append s4)) s5

/-- `+`-length bound `(dualUnitTameSeq S u C phi).plusLen <= phi.plusLen + 3`. -/
theorem plusLen_dualUnitTameSeq_le {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (u : U) (C : SAForm U R)
    (phi : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus (.const u) C)) :
    (dualUnitTameSeq S u C phi).plusLen <= phi.plusLen + 3 := by
  dsimp only [dualUnitTameSeq]
  rw [plusLen_appendPlusT, SeqDeriv.plusLen_append, SeqDeriv.plusLen_append,
    plusLen_prependPlusT, SeqDeriv.plusLen_inCtx, SeqDeriv.plusLen_append,
    SeqDeriv.plusLen_cast, SeqDeriv.plusLen_singleRule, SeqDeriv.plusLen_inCtx]
  have hle1 := plusLen_allowsEqStepT_le S
    (.unitIntroR S.times S.unit1 (.bin S.plus (.const (S.negU u)) (.const S.unit0)))
    (beq_iff_eq.mpr S.unit1_of_times)
  have hle2 := plusLen_allowsEqStepT_le S
    (.constAssignFwd (S.negU u) S.times u S.unit0) (S.const_comp_times u)
  have h1 := Nat.add_le_add_right hle1 phi.plusLen
  have h2 := Nat.add_le_add h1 (Nat.add_le_add_left hle2 1)
  have heq : 1 + phi.plusLen + (1 + 1) = phi.plusLen + 3 := by
    rw [Nat.add_comm 1 phi.plusLen, Nat.add_assoc]
  rw [heq] at h2
  exact h2

/-- Lemma 3.4 (`dualUnitTameSeq`) preserves `SeqTame`. -/
theorem seqTame_dualUnitTameSeq {U R : Type} [DecidableEq U] [DecidableEq R]
    {S : SplittableSystem U R} (P : PreservableSystem S)
    (u : U) (C : SAForm U R)
    {phi : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus (.const u) C)}
    (ht : SeqTame S.toSASystem S.unit0 P.isInterp P.isAtom phi) :
    SeqTame S.toSASystem S.unit0 P.isInterp P.isAtom (dualUnitTameSeq S u C phi) := by
  have hend := P.bin_interp_elim S.plus (.const u) C (seqTame_end_interp ht)
  have hu : P.isInterp (.const u) = true := hend.1
  have hC : P.isInterp C = true := hend.2
  have hnu : P.isInterp (.const (S.negU u)) = true := P.dual_preserves_interp (.const u) hu
  have hpU : P.isInterp (.bin S.plus (.const (S.negU u)) (.const S.unit0)) = true :=
    P.interp_nonAtom_bin S.plus _ _ P.plus_not_atom hnu P.interp_unit0
  have hpU1 : P.isInterp (.bin S.times
      (.bin S.plus (.const (S.negU u)) (.const S.unit0)) (.const S.unit1)) = true :=
    P.interp_nonAtom_bin S.times _ _ P.times_not_atom hpU P.interp_unit1
  have hs1 := seqTame_allowsEqStepT P
    (.unitIntroR S.times S.unit1 (.bin S.plus (.const (S.negU u)) (.const S.unit0)))
    (beq_iff_eq.mpr S.unit1_of_times) hpU hpU1
  have hs2 := seqTame_inCtx_nonAtom P
    (.binR S.times (.bin S.plus (.const (S.negU u)) (.const S.unit0)) .hole)
    (by simp [SACtx.hasScopePred, P.times_not_atom]) ht hpU1
  have hnuu : P.isInterp (.bin S.times (.const (S.negU u)) (.const u)) = true :=
    P.interp_nonAtom_bin S.times _ _ P.times_not_atom hnu hu
  have h0C : P.isInterp (.bin S.plus (.const S.unit0) C) = true :=
    P.interp_nonAtom_bin S.plus _ _ P.plus_not_atom P.interp_unit0 hC
  have h0Cw : P.isInterp (.bin (S.pol.weakOf S.times) (.const S.unit0) C) = true := by
    rw [S.weakOf_times]; exact h0C
  have hs3 := seqTame_cast rfl
    (congrArg (fun r => SAForm.bin S.plus
      (.bin S.times (.const (S.negU u)) (.const u))
      (SAForm.bin r (.const S.unit0) C)) S.weakOf_times)
    (seqTame_singleRule P
      (.down S.times S.plus (.const (S.negU u)) (.const S.unit0) (.const u) C)
      (S.allows_down _ _ _ _ _) rfl (seqTame_end_interp hs2)
      (P.interp_nonAtom_bin S.plus _ _ P.plus_not_atom hnuu h0Cw))
  have hs4 := seqTame_inCtx_nonAtom P (.binL S.plus .hole (.bin S.plus (.const S.unit0) C))
    (by simp [SACtx.hasScopePred, P.plus_not_atom])
    (seqTame_allowsEqStepT P (.constAssignFwd (S.negU u) S.times u S.unit0)
      (S.const_comp_times u) hnuu P.interp_unit0)
    (P.interp_nonAtom_bin S.plus _ _ P.plus_not_atom hnuu h0C)
  dsimp only [dualUnitTameSeq]
  exact seqTame_appendPlus P
    (seqTame_append P (seqTame_append P (seqTame_prependPlus P _ hs1) hs2)
      (seqTame_append P hs3 hs4)) _

/-- Propagates atom-scope equality constraints across outer non-`+` context decompositions. -/
theorem seqTame_outer_scope {U R : Type} [DecidableEq U] [DecidableEq R]
    {S : SplittableSystem U R} (P : PreservableSystem S)
    {outer inner ctx : SACtx U R} {r0 : R} {side : SAForm U R} {r : SARule U R}
    (hpure : outer.isPurePlus S.plus = true)
    (hcomp : ctx = outer.comp (.binL r0 inner side) \/ ctx = outer.comp (.binR r0 side inner))
    (hscope : ctx.hasScopePred P.isAtom = true -> r.isEq = true) :
    (forall X : SAForm U R, (SACtx.binL S.plus inner X).hasScopePred P.isAtom = true ->
      r.isEq = true) /\
    (P.isAtom r0 = true -> r.isEq = true) := by
  have hctx : ctx.hasScopePred P.isAtom = (P.isAtom r0 || inner.hasScopePred P.isAtom) := by
    rcases hcomp with h | h <;>
    . rw [h, SACtx.hasScopePred_comp, ctx_hasScopePred_purePlus P outer hpure, Bool.false_or]
      rfl
  refine And.intro ?_ ?_
  . intro X hsc
    simp only [SACtx.hasScopePred, P.plus_not_atom, Bool.false_or] at hsc
    exact hscope (by rw [hctx, hsc, Bool.or_true])
  . intro ha0
    exact hscope (by rw [hctx, ha0, Bool.true_or])

/-- `[ATG17-E1]` Tame-indexed weak-aware down join for Cases `(7)` and `(9)`. -/
def downStrongOrWeakJoinT {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (gamma : R) (Q Q1' T Q2' : SAForm U R) :
    (b : Bool) -> S.pol.isStrong gamma = b ->
    SeqDeriv S.toSASystem S.unit0
      (.bin (S.pol.negR gamma) (.bin S.plus Q Q1') (.bin S.plus T Q2'))
      (.bin S.plus (.bin (S.pol.weakOf gamma) Q T) (.bin (S.pol.negR gamma) Q1' Q2'))
  | true, hgs =>
      let hw1 : S.pol.weakOf gamma = S.pol.negR gamma := (S.pol.strong_eval hgs).2
      let hwn : S.pol.weakOf (S.pol.negR gamma) = S.pol.negR gamma :=
        (S.pol.weak_eval (by rw [S.pol.isWeak_negR]; exact hgs)).1
      (SeqDeriv.singleRule (.down (S.pol.negR gamma) S.plus Q Q1' T Q2')
        (S.allows_down _ _ _ _ _) rfl).cast rfl
        (by dsimp only [SplittableSystem.toSASystem, SARule.concl]; rw [hw1, hwn])
  | false, hgs =>
      let hgw := S.pol.isWeak_of_not_isStrong hgs
      let hwn : S.pol.weakOf (S.pol.negR gamma) = gamma := by
        have hsng : S.pol.isStrong (S.pol.negR gamma) = true := by
          rw [S.pol.isStrong_negR]; exact hgw.1
        rw [(S.pol.strong_eval hsng).2, S.pol.negR_invol]
      let sPre : SAPlusDeriv S.eqSpec S.plus S.unit0
          (.bin (S.pol.negR gamma) (.bin S.plus Q Q1') (.bin S.plus T Q2'))
          (.bin (S.pol.negR gamma) (.bin S.plus Q1' Q) (.bin S.plus Q2' T)) :=
        .binCong (S.pol.negR gamma) (SAPlusDeriv.comm S.plus_comm Q Q1')
          (SAPlusDeriv.comm S.plus_comm T Q2')
      let sStep := (SeqDeriv.singleRule (.down (S.pol.negR gamma) S.plus Q1' Q Q2' T)
        (S.allows_down _ _ _ _ _) rfl).cast rfl
        (by dsimp only [SplittableSystem.toSASystem, SARule.concl]; rw [hwn])
      let sPost : SAPlusDeriv S.eqSpec S.plus S.unit0
          (.bin S.plus (.bin (S.pol.negR gamma) Q1' Q2') (.bin gamma Q T))
          (.bin S.plus (.bin (S.pol.weakOf gamma) Q T) (.bin (S.pol.negR gamma) Q1' Q2')) :=
        .trans (SAPlusDeriv.comm S.plus_comm _ _)
          (.binCong S.plus (by rw [hgw.2.2]; exact SAPlusDeriv.refl _) (.refl _))
      appendPlusT (prependPlusT sPre sStep) sPost

/-- `downStrongOrWeakJoinT` always has exact `+`-length `1`. -/
theorem plusLen_downStrongOrWeakJoinT {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (gamma : R) (Q Q1' T Q2' : SAForm U R) :
    (b : Bool) -> (hb : S.pol.isStrong gamma = b) ->
    (downStrongOrWeakJoinT S gamma Q Q1' T Q2' b hb).plusLen = 1
  | true, _ => by simp only [downStrongOrWeakJoinT, SeqDeriv.plusLen_cast, SeqDeriv.plusLen_singleRule]
  | false, _ => by
      simp only [downStrongOrWeakJoinT, plusLen_appendPlusT, plusLen_prependPlusT,
        SeqDeriv.plusLen_cast, SeqDeriv.plusLen_singleRule]

/-- `downStrongOrWeakJoinT` preserves `SeqTame`. -/
theorem seqTame_downStrongOrWeakJoinT {U R : Type} [DecidableEq U] [DecidableEq R]
    {S : SplittableSystem U R} (P : PreservableSystem S) (gamma : R) (Q Q1' T Q2' : SAForm U R)
    (hPrem : P.isInterp (.bin (S.pol.negR gamma) (.bin S.plus Q Q1') (.bin S.plus T Q2')) = true)
    (hQT : P.isInterp (.bin (S.pol.weakOf gamma) Q T) = true)
    (hQ12 : P.isInterp (.bin (S.pol.negR gamma) Q1' Q2') = true) :
    (b : Bool) -> (hb : S.pol.isStrong gamma = b) ->
    SeqTame S.toSASystem S.unit0 P.isInterp P.isAtom
      (downStrongOrWeakJoinT S gamma Q Q1' T Q2' b hb)
  | true, hgs => by
      dsimp only [downStrongOrWeakJoinT]
      have hw1 : S.pol.weakOf gamma = S.pol.negR gamma := (S.pol.strong_eval hgs).2
      have hwn : S.pol.weakOf (S.pol.negR gamma) = S.pol.negR gamma :=
        (S.pol.weak_eval (by rw [S.pol.isWeak_negR]; exact hgs)).1
      have hQT' : P.isInterp (.bin (S.pol.negR gamma) Q T) = true := by rw [<- hw1]; exact hQT
      have hQ12' : P.isInterp (.bin (S.pol.weakOf (S.pol.negR gamma)) Q1' Q2') = true := by
        rw [hwn]; exact hQ12
      exact seqTame_cast rfl _ (seqTame_singleRule P
        (.down (S.pol.negR gamma) S.plus Q Q1' T Q2') (S.allows_down _ _ _ _ _) rfl hPrem
        (P.interp_nonAtom_bin S.plus _ _ P.plus_not_atom hQT' hQ12'))
  | false, hgs => by
      dsimp only [downStrongOrWeakJoinT]
      have hgw := S.pol.isWeak_of_not_isStrong hgs
      have hwn : S.pol.weakOf (S.pol.negR gamma) = gamma := by
        have hsng : S.pol.isStrong (S.pol.negR gamma) = true := by
          rw [S.pol.isStrong_negR]; exact hgw.1
        rw [(S.pol.strong_eval hsng).2, S.pol.negR_invol]
      have hna : P.isAtom (S.pol.negR gamma) = false := by
        cases ha : P.isAtom gamma
        . rw [P.nonAtom_negR gamma]; exact ha
        . have hst : S.pol.isStrong gamma = true := by
            have : S.pol.isStrong (S.pol.negR gamma) = true := by
              rw [S.pol.isStrong_negR]; exact hgw.1
            rw [P.atom_selfDual gamma ha] at this; exact this
          rw [hst] at hgs; cases hgs
      have hSub := P.bin_interp_elim (S.pol.negR gamma) _ _ hPrem
      have hPremSw := P.interp_nonAtom_bin (S.pol.negR gamma) _ _ hna
        (P.plus_preserves_interp _ _ (SAPlusDeriv.comm S.plus_comm Q Q1') hSub.1)
        (P.plus_preserves_interp _ _ (SAPlusDeriv.comm S.plus_comm T Q2') hSub.2)
      have hQ12w : P.isInterp (.bin (S.pol.weakOf (S.pol.negR gamma)) Q T) = true := by
        rw [hwn, <- hgw.2.2]; exact hQT
      have hConcl := P.interp_nonAtom_bin S.plus _ _ P.plus_not_atom hQ12 hQ12w
      exact seqTame_appendPlus P (seqTame_prependPlus P _
        (seqTame_cast rfl _ (seqTame_singleRule P
          (.down (S.pol.negR gamma) S.plus Q1' Q Q2' T) (S.allows_down _ _ _ _ _) rfl
          hPremSw hConcl))) _

/-- `[ATG17-E1]` Tame-indexed weak-aware down join for Case `(8)`. -/
def downRightMatchJoinT {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) {gamma alpha : R} (hwa : S.pol.weakOf gamma = alpha)
    (P Q1' R0 Q2' : SAForm U R) :
    (b : Bool) -> S.pol.isStrong gamma = b ->
    SeqDeriv S.toSASystem S.unit0
      (.bin (S.pol.negR alpha) (.bin S.plus P Q1') (.bin S.plus R0 Q2'))
      (.bin S.plus (.bin gamma P R0) (.bin (S.pol.negR gamma) Q1' Q2'))
  | true, hgs =>
      let hna : S.pol.negR alpha = gamma := by
        rw [<- hwa, (S.pol.strong_eval hgs).2, S.pol.negR_invol]
      let hwng : S.pol.weakOf gamma = S.pol.negR gamma := (S.pol.strong_eval hgs).2
      (SeqDeriv.singleRule (.down gamma S.plus P Q1' R0 Q2')
        (S.allows_down _ _ _ _ _) rfl).cast
        (by dsimp only [SplittableSystem.toSASystem, SARule.prem]; rw [hna])
        (by dsimp only [SplittableSystem.toSASystem, SARule.concl]; rw [hwng])
  | false, hgs =>
      let hgw := S.pol.isWeak_of_not_isStrong hgs
      let hga : gamma = alpha := by rw [<- hwa, hgw.2.2]
      let hwna : S.pol.weakOf (S.pol.negR alpha) = alpha := by
        have hsna : S.pol.isStrong (S.pol.negR alpha) = true := by
          rw [S.pol.isStrong_negR, <- hga]; exact hgw.1
        rw [(S.pol.strong_eval hsna).2, S.pol.negR_invol]
      let sPre : SAPlusDeriv S.eqSpec S.plus S.unit0
          (.bin (S.pol.negR alpha) (.bin S.plus P Q1') (.bin S.plus R0 Q2'))
          (.bin (S.pol.negR alpha) (.bin S.plus Q1' P) (.bin S.plus Q2' R0)) :=
        .binCong (S.pol.negR alpha) (SAPlusDeriv.comm S.plus_comm P Q1')
          (SAPlusDeriv.comm S.plus_comm R0 Q2')
      let sStep := (SeqDeriv.singleRule (.down (S.pol.negR alpha) S.plus Q1' P Q2' R0)
        (S.allows_down _ _ _ _ _) rfl).cast rfl
        (by dsimp only [SplittableSystem.toSASystem, SARule.concl]; rw [hwna])
      let sPost : SAPlusDeriv S.eqSpec S.plus S.unit0
          (.bin S.plus (.bin (S.pol.negR alpha) Q1' Q2') (.bin alpha P R0))
          (.bin S.plus (.bin gamma P R0) (.bin (S.pol.negR gamma) Q1' Q2')) :=
        .trans (SAPlusDeriv.comm S.plus_comm _ _) (by rw [hga]; exact .refl _)
      appendPlusT (prependPlusT sPre sStep) sPost

/-- `downRightMatchJoinT` always has exact `+`-length `1`. -/
theorem plusLen_downRightMatchJoinT {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) {gamma alpha : R} (hwa : S.pol.weakOf gamma = alpha)
    (P Q1' R0 Q2' : SAForm U R) :
    (b : Bool) -> (hb : S.pol.isStrong gamma = b) ->
    (downRightMatchJoinT S hwa P Q1' R0 Q2' b hb).plusLen = 1
  | true, _ => by simp only [downRightMatchJoinT, SeqDeriv.plusLen_cast, SeqDeriv.plusLen_singleRule]
  | false, _ => by
      simp only [downRightMatchJoinT, plusLen_appendPlusT, plusLen_prependPlusT,
        SeqDeriv.plusLen_cast, SeqDeriv.plusLen_singleRule]

/-- `downRightMatchJoinT` preserves `SeqTame`. -/
theorem seqTame_downRightMatchJoinT {U R : Type} [DecidableEq U] [DecidableEq R]
    {S : SplittableSystem U R} (Ps : PreservableSystem S) {gamma alpha : R}
    (hwa : S.pol.weakOf gamma = alpha) (P Q1' R0 Q2' : SAForm U R)
    (hPrem : Ps.isInterp (.bin (S.pol.negR alpha) (.bin S.plus P Q1') (.bin S.plus R0 Q2')) = true)
    (hPR0 : Ps.isInterp (.bin gamma P R0) = true)
    (hQ12 : Ps.isInterp (.bin (S.pol.negR gamma) Q1' Q2') = true) :
    (b : Bool) -> (hb : S.pol.isStrong gamma = b) ->
    SeqTame S.toSASystem S.unit0 Ps.isInterp Ps.isAtom
      (downRightMatchJoinT S hwa P Q1' R0 Q2' b hb)
  | true, hgs => by
      dsimp only [downRightMatchJoinT]
      have hna : S.pol.negR alpha = gamma := by
        rw [<- hwa, (S.pol.strong_eval hgs).2, S.pol.negR_invol]
      have hwng : S.pol.weakOf gamma = S.pol.negR gamma := (S.pol.strong_eval hgs).2
      have hPrem' : Ps.isInterp (.bin gamma (.bin S.plus P Q1') (.bin S.plus R0 Q2')) = true := by
        rw [<- hna]; exact hPrem
      have hQ12' : Ps.isInterp (.bin (S.pol.weakOf gamma) Q1' Q2') = true := by
        rw [hwng]; exact hQ12
      exact seqTame_cast _ _ (seqTame_singleRule Ps (.down gamma S.plus P Q1' R0 Q2')
        (S.allows_down _ _ _ _ _) rfl hPrem'
        (Ps.interp_nonAtom_bin S.plus _ _ Ps.plus_not_atom hPR0 hQ12'))
  | false, hgs => by
      dsimp only [downRightMatchJoinT]
      have hgw := S.pol.isWeak_of_not_isStrong hgs
      have hga : gamma = alpha := by rw [<- hwa, hgw.2.2]
      have hwna : S.pol.weakOf (S.pol.negR alpha) = alpha := by
        have hsna : S.pol.isStrong (S.pol.negR alpha) = true := by
          rw [S.pol.isStrong_negR, <- hga]; exact hgw.1
        rw [(S.pol.strong_eval hsna).2, S.pol.negR_invol]
      have hna : Ps.isAtom (S.pol.negR alpha) = false := by
        cases ha : Ps.isAtom alpha
        . rw [Ps.nonAtom_negR alpha]; exact ha
        . have hg : Ps.isAtom gamma = true := by rw [hga]; exact ha
          have : S.pol.isStrong gamma = true := by
            rw [<- Ps.atom_selfDual gamma hg, S.pol.isStrong_negR]; exact hgw.1
          rw [this] at hgs; cases hgs
      have hSub := Ps.bin_interp_elim (S.pol.negR alpha) _ _ hPrem
      have hPremSw := Ps.interp_nonAtom_bin (S.pol.negR alpha) _ _ hna
        (Ps.plus_preserves_interp _ _ (SAPlusDeriv.comm S.plus_comm P Q1') hSub.1)
        (Ps.plus_preserves_interp _ _ (SAPlusDeriv.comm S.plus_comm R0 Q2') hSub.2)
      have hQ12a : Ps.isInterp (.bin (S.pol.negR alpha) Q1' Q2') = true := by
        rw [<- hga]; exact hQ12
      have hPR0w : Ps.isInterp (.bin (S.pol.weakOf (S.pol.negR alpha)) P R0) = true := by
        rw [hwna, <- hga]; exact hPR0
      have hConcl := Ps.interp_nonAtom_bin S.plus _ _ Ps.plus_not_atom hQ12a hPR0w
      exact seqTame_appendPlus Ps (seqTame_prependPlus Ps _
        (seqTame_cast rfl _ (seqTame_singleRule Ps
          (.down (S.pol.negR alpha) S.plus Q1' P Q2' R0) (S.allows_down _ _ _ _ _) rfl
          hPremSw hConcl))) _

private def unit1StrongIntroStepT {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) (r : R) :
    (b : Bool) -> S.eqSpec.constAssign S.unit1 (S.pol.strongOf r) S.unit1 S.unit1 = b ->
    SeqDeriv S.toSASystem S.unit0
      (.const S.unit1) (.bin (S.pol.strongOf r) (.const S.unit1) (.const S.unit1))
  | true, hca => allowsEqStepT S (.constAssignBwd S.unit1 (S.pol.strongOf r) S.unit1 S.unit1) hca
  | false, hca =>
      let hu : S.eqSpec.unitOf (S.pol.strongOf r) = some S.unit1 := by
        rcases S.unit1_strong_self r with h1 | h2
        . rw [h1] at hca; cases hca
        . exact h2
      allowsEqStepT S (.unitIntroR (S.pol.strongOf r) S.unit1 (.const S.unit1))
        (beq_iff_eq.mpr hu)

private theorem plusLen_unit1StrongIntroStepT {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) {r : R} (hne : Ne (S.pol.strongOf r) S.plus) :
    (b : Bool) -> (hca : S.eqSpec.constAssign S.unit1 (S.pol.strongOf r) S.unit1 S.unit1 = b) ->
    (unit1StrongIntroStepT S r b hca).plusLen = 1
  | true, hca => by
      dsimp only [unit1StrongIntroStepT]
      exact plusLen_allowsEqStepT_of_nonPlus S
        (.constAssignBwd S.unit1 (S.pol.strongOf r) S.unit1 S.unit1) hca (by
          dsimp only [SAEqStep.isPlusStep, SplittableSystem.toSASystem]
          cases hq : (S.pol.strongOf r == S.plus) with
          | false => rfl
          | true => exact False.elim (hne (beq_iff_eq.mp hq)))
  | false, _ => by
      dsimp only [unit1StrongIntroStepT]
      exact plusLen_allowsEqStepT_of_nonPlus S
        (.unitIntroR (S.pol.strongOf r) S.unit1 (.const S.unit1)) _ (by
          dsimp only [SAEqStep.isPlusStep, SplittableSystem.toSASystem]
          cases hq : (S.pol.strongOf r == S.plus) with
          | false => simp
          | true => exact False.elim (hne (beq_iff_eq.mp hq)))

private theorem seqTame_unit1StrongIntroStepT {U R : Type} [DecidableEq U] [DecidableEq R]
    {S : SplittableSystem U R} (P : PreservableSystem S) {r : R} (hr : P.isAtom r = false) :
    (b : Bool) -> (hca : S.eqSpec.constAssign S.unit1 (S.pol.strongOf r) S.unit1 S.unit1 = b) ->
    SeqTame S.toSASystem S.unit0 P.isInterp P.isAtom (unit1StrongIntroStepT S r b hca)
  | true, hca => by
      dsimp only [unit1StrongIntroStepT]
      exact seqTame_allowsEqStepT P
        (.constAssignBwd S.unit1 (S.pol.strongOf r) S.unit1 S.unit1) hca P.interp_unit1
        (P.interp_nonAtom_bin (S.pol.strongOf r) _ _
          (by rw [P.isAtom_strongOf]; exact hr) P.interp_unit1 P.interp_unit1)
  | false, _ => by
      dsimp only [unit1StrongIntroStepT]
      exact seqTame_allowsEqStepT P
        (.unitIntroR (S.pol.strongOf r) S.unit1 (.const S.unit1)) _ P.interp_unit1
        (P.interp_nonAtom_bin (S.pol.strongOf r) _ _
          (by rw [P.isAtom_strongOf]; exact hr) P.interp_unit1 P.interp_unit1)

/-- `[ATG17-E1]` Tame-indexed strong-unit down join for Cases `(10)` and `(11)`. -/
def unit1StrongDownJoinT {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) {alpha : R}
    (Y M2 Z K2 : SAForm U R)
    (phiY : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus Y M2))
    (phiZ : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus Z K2)) :
    (b : Bool) -> S.pol.isStrong alpha = b ->
    SeqDeriv S.toSASystem S.unit0 (.const S.unit1)
      (.bin S.plus (.bin alpha Y Z) (.bin (S.pol.negR alpha) M2 K2))
  | true, has =>
      let s1 := unit1StrongIntroStepT S alpha _ rfl
      let hsa : S.pol.strongOf alpha = alpha := (S.pol.strong_eval has).1
      let hwa : S.pol.weakOf alpha = S.pol.negR alpha := (S.pol.strong_eval has).2
      let s2 := SeqDeriv.hcomp alpha phiY phiZ
      let s3 := (SeqDeriv.singleRule (.down alpha S.plus Y M2 Z K2)
        (S.allows_down _ _ _ _ _) rfl).cast rfl
        (by dsimp only [SplittableSystem.toSASystem, SARule.concl]; rw [hwa])
      ((s1.cast rfl (by rw [hsa])).append s2).append s3
  | false, has =>
      let s1 := unit1StrongIntroStepT S alpha _ rfl
      let haw := S.pol.isWeak_of_not_isStrong has
      let hsa : S.pol.strongOf alpha = S.pol.negR alpha := haw.2.1
      let hwna : S.pol.weakOf (S.pol.negR alpha) = alpha := by
        have hsna : S.pol.isStrong (S.pol.negR alpha) = true := by
          rw [S.pol.isStrong_negR]; exact haw.1
        rw [(S.pol.strong_eval hsna).2, S.pol.negR_invol]
      let phiY' := appendPlusT phiY (SAPlusDeriv.comm S.plus_comm Y M2)
      let phiZ' := appendPlusT phiZ (SAPlusDeriv.comm S.plus_comm Z K2)
      let s2 := SeqDeriv.hcomp (S.pol.negR alpha) phiY' phiZ'
      let s3 := (SeqDeriv.singleRule (.down (S.pol.negR alpha) S.plus M2 Y K2 Z)
        (S.allows_down _ _ _ _ _) rfl).cast rfl
        (by dsimp only [SplittableSystem.toSASystem, SARule.concl]; rw [hwna])
      ((s1.cast rfl (by rw [hsa])).append s2).append
        (appendPlusT s3 (SAPlusDeriv.comm S.plus_comm _ _))

/-- Exact `+`-length `phiY.plusLen + phiZ.plusLen + 2` for `unit1StrongDownJoinT`. -/
theorem plusLen_unit1StrongDownJoinT {U R : Type} [DecidableEq U] [DecidableEq R]
    (S : SplittableSystem U R) {alpha : R} (hne : Ne alpha S.plus)
    (Y M2 Z K2 : SAForm U R)
    (phiY : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus Y M2))
    (phiZ : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus Z K2)) :
    (b : Bool) -> (hb : S.pol.isStrong alpha = b) ->
    (unit1StrongDownJoinT S Y M2 Z K2 phiY phiZ b hb).plusLen =
      phiY.plusLen + phiZ.plusLen + 2
  | true, _ => by
      have hsnp := strongOf_ne_plus_of_ne_plus S hne
      simp only [unit1StrongDownJoinT, SeqDeriv.plusLen_append, SeqDeriv.plusLen_cast,
        SeqDeriv.plusLen_hcomp, SeqDeriv.plusLen_singleRule, plusLen_unit1StrongIntroStepT S hsnp]
      rw [Nat.add_comm 1 (phiY.plusLen + phiZ.plusLen)]
  | false, _ => by
      have hsnp := strongOf_ne_plus_of_ne_plus S hne
      simp only [unit1StrongDownJoinT, SeqDeriv.plusLen_append, plusLen_appendPlusT,
        SeqDeriv.plusLen_cast, SeqDeriv.plusLen_hcomp, SeqDeriv.plusLen_singleRule,
        plusLen_unit1StrongIntroStepT S hsnp]
      rw [Nat.add_comm 1 (phiY.plusLen + phiZ.plusLen)]

/-- `unit1StrongDownJoinT` preserves `SeqTame` for non-atomic `alpha`. -/
theorem seqTame_unit1StrongDownJoinT {U R : Type} [DecidableEq U] [DecidableEq R]
    {S : SplittableSystem U R} (P : PreservableSystem S) {alpha : R} (ha : P.isAtom alpha = false)
    (Y M2 Z K2 : SAForm U R)
    {phiY : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus Y M2)}
    {phiZ : SeqDeriv S.toSASystem S.unit0 (.const S.unit1) (.bin S.plus Z K2)}
    (htY : SeqTame S.toSASystem S.unit0 P.isInterp P.isAtom phiY)
    (htZ : SeqTame S.toSASystem S.unit0 P.isInterp P.isAtom phiZ) :
    (b : Bool) -> (hb : S.pol.isStrong alpha = b) ->
    SeqTame S.toSASystem S.unit0 P.isInterp P.isAtom
      (unit1StrongDownJoinT S Y M2 Z K2 phiY phiZ b hb)
  | true, has => by
      dsimp only [unit1StrongDownJoinT]
      have hEY := P.bin_interp_elim S.plus Y M2 (seqTame_end_interp htY)
      have hEZ := P.bin_interp_elim S.plus Z K2 (seqTame_end_interp htZ)
      have hsa : S.pol.strongOf alpha = alpha := (S.pol.strong_eval has).1
      have hwa : S.pol.weakOf alpha = S.pol.negR alpha := (S.pol.strong_eval has).2
      have hna : P.isAtom (S.pol.negR alpha) = false := by rw [P.nonAtom_negR]; exact ha
      have hs1 := seqTame_cast rfl (congrArg (fun r => SAForm.bin r _ _) hsa)
        (seqTame_unit1StrongIntroStepT P ha _ rfl)
      have hs2 := seqTame_hcomp_nonAtom P alpha ha htY htZ
      have hwk : P.isInterp (.bin (S.pol.weakOf alpha) M2 K2) = true := by
        rw [hwa]; exact P.interp_nonAtom_bin (S.pol.negR alpha) _ _ hna hEY.2 hEZ.2
      have hs3 := seqTame_cast rfl
        (congrArg (fun r => SAForm.bin S.plus _ (SAForm.bin r M2 K2)) hwa)
        (seqTame_singleRule P (.down alpha S.plus Y M2 Z K2) (S.allows_down _ _ _ _ _) rfl
          (seqTame_end_interp hs2)
          (P.interp_nonAtom_bin S.plus _ _ P.plus_not_atom
            (P.interp_nonAtom_bin alpha _ _ ha hEY.1 hEZ.1) hwk))
      exact seqTame_append P (seqTame_append P hs1 hs2) hs3
  | false, has => by
      dsimp only [unit1StrongDownJoinT]
      have hEY := P.bin_interp_elim S.plus Y M2 (seqTame_end_interp htY)
      have hEZ := P.bin_interp_elim S.plus Z K2 (seqTame_end_interp htZ)
      have haw := S.pol.isWeak_of_not_isStrong has
      have hsa : S.pol.strongOf alpha = S.pol.negR alpha := haw.2.1
      have hwna : S.pol.weakOf (S.pol.negR alpha) = alpha := by
        have hsna : S.pol.isStrong (S.pol.negR alpha) = true := by
          rw [S.pol.isStrong_negR]; exact haw.1
        rw [(S.pol.strong_eval hsna).2, S.pol.negR_invol]
      have hna : P.isAtom (S.pol.negR alpha) = false := by rw [P.nonAtom_negR]; exact ha
      have hs1 := seqTame_cast rfl (congrArg (fun r => SAForm.bin r _ _) hsa)
        (seqTame_unit1StrongIntroStepT P ha _ rfl)
      have hs2 := seqTame_hcomp_nonAtom P (S.pol.negR alpha) hna
        (seqTame_appendPlus P htY (SAPlusDeriv.comm S.plus_comm Y M2))
        (seqTame_appendPlus P htZ (SAPlusDeriv.comm S.plus_comm Z K2))
      have hwk : P.isInterp (.bin (S.pol.weakOf (S.pol.negR alpha)) Y Z) = true := by
        rw [hwna]; exact P.interp_nonAtom_bin alpha _ _ ha hEY.1 hEZ.1
      have hs3 := seqTame_appendPlus P (seqTame_cast rfl
        (congrArg (fun r => SAForm.bin S.plus _ (SAForm.bin r Y Z)) hwna)
        (seqTame_singleRule P (.down (S.pol.negR alpha) S.plus M2 Y K2 Z)
          (S.allows_down _ _ _ _ _) rfl (seqTame_end_interp hs2)
          (P.interp_nonAtom_bin S.plus _ _ P.plus_not_atom
            (P.interp_nonAtom_bin (S.pol.negR alpha) _ _ hna hEY.2 hEZ.2) hwk)))
        (SAPlusDeriv.comm S.plus_comm (.bin (S.pol.negR alpha) M2 K2) (.bin alpha Y Z))
      exact seqTame_append P (seqTame_append P hs1 hs2) hs3

end PNP.AlerTubellaG17
