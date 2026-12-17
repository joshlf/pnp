/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FregeTreeAndDepthCore
import PNP.BussK14StoneAndResSystemsCore
import PNP.Chen14ClauseJudgementAndQResCore

/-!
# Ordered Prenex QBFs, Herbrand Expansion, `Exp+Res`, and Lemma 1 (Slivovsky 2024)

Formalizes the prenex QBF data model, complete Herbrand expansion `exp(Phi)`, annotated
`Exp+Res` resolution derivations with full universal-assignment tracking at axiom leaves,
and Lemma 1 (Appendix A equisatisfiability under prefix assignment restriction) from:
- Friedrich Slivovsky, *"Strategy Extraction by Interpolation"*, *SAT 2024*, LIPIcs Vol. 305,
  Article No. 28, pp. 28:1-28:20 (`doi:10.4230/LIPIcs.SAT.2024.28`, Sections 2 and Appendix A).

## Main Components

1. **Ordered Prenex CNF QBFs (`Section 1`):**
   - `Quant`, `QDecl`, `QBF`, `IsValidQBF`, left-to-right universal/existential variable lists
     `univVars` / `existVars`, dependency sets `depVars` (`D(v)`) and `depUnivVars` (`D(v) cap U`),
     and the prefix-conservation characterization `depUnivVars_eq_take`.
2. **Annotated Variables, Herbrand Expansion `exp(Phi)`, and Anchor Bridges (`Section 2`):**
   - `AnnVar`, bijective binary list encoding `encodeBoolList` / `decodeBoolList`, injective
     encoding `AnnVar.toNat` via `BussK14.pairNat2`, `expPhi`, `expSlice` (`phi_sigma`),
     `expDiff` (`exp(Phi) \ phi_sigma`), and exact bridges into `BussK14.Clause`,
     `FregeTreeAndDepth.BForm`, and `Chen14ClauseJudgementAndQResCore.Clause`.
3. **`Exp+Res` Derivations (`Section 3`):**
   - Both tree-shaped (`ExpResTree`) and DAG-line (`ExpResProof`) derivations storing the full
     universal assignment `sigma` at each axiom leaf (rather than defaulting missing universal
     variables to `false`), soundness, and projection into `BussK14.ResTree`.
4. **Equisatisfiability Under Prefix Restriction (`Section 4`):**
   - `QBF.restrict`, `splitPrefixAssign`, `tauAnnClauses`, and constructive Appendix A proof of
     **Lemma 1** (`lemma1_exp_restrict_equisatisfiable`).
-/

set_option autoImplicit false

namespace PNP.Slivovsky24

open PNP.FregeTreeAndDepth
open PNP.BussK14

/-! ## Section 1: Ordered Prenex Quantifier Prefixes and QBFs -/

/-- Quantifier polarity in a prenex QBF prefix: universal or existential. -/
inductive Quant where
  -- Universal quantifier.
  | univ
  -- Existential quantifier.
  | exist
  deriving DecidableEq, Repr

/-- Single quantifier declaration `(q, var)` in a prenex prefix. -/
structure QDecl where
  -- Quantifier kind (`univ` or `exist`).
  q : Quant
  -- Variable identifier.
  var : Nat
  deriving DecidableEq, Repr

/-- Propositional literal over a `Nat`-indexed variable, reusing `PNP.BussK14.Lit`. -/
abbrev QLit := PNP.BussK14.Lit

/-- Propositional clause as a list of literals, reusing `PNP.BussK14.Clause`. -/
abbrev QClause := PNP.BussK14.Clause

/-- CNF matrix represented as a list of clauses. -/
abbrev QCNF := List QClause

/-- Prenex CNF QBF `Phi = Q.matrix` with ordered quantifier prefix `pref`. -/
structure QBF where
  -- Ordered quantifier prefix from outermost (left) to innermost (right).
  pref : List QDecl
  -- Conjunctive normal form matrix.
  matrix : QCNF
  deriving DecidableEq, Repr

/-- All variable identifiers declared in `Phi.pref` in prefix order. -/
def QBF.prefVars (Phi : QBF) : List Nat :=
  Phi.pref.map QDecl.var

/-- Universal variables of `Phi` in left-to-right prefix order (`u_0, ..., u_{n-1}`). -/
def QBF.univVars (Phi : QBF) : List Nat :=
  (Phi.pref.filter (fun d => decide (d.q = .univ))).map QDecl.var

/-- Existential variables of `Phi` in left-to-right prefix order. -/
def QBF.existVars (Phi : QBF) : List Nat :=
  (Phi.pref.filter (fun d => decide (d.q = .exist))).map QDecl.var

/-- Number `n = |U_Phi|` of universal variables in `Phi`. -/
def QBF.univCount (Phi : QBF) : Nat :=
  Phi.univVars.length

/-- Whether `v` is declared universally in `Phi`. -/
def QBF.isUniv (Phi : QBF) (v : Nat) : Bool :=
  Phi.univVars.contains v

/-- Whether `v` is declared existentially in `Phi`. -/
def QBF.isExist (Phi : QBF) (v : Nat) : Bool :=
  Phi.existVars.contains v

/-- Well-formedness predicate for a prenex QBF: distinct prefix variables and matrix closedness. -/
def IsValidQBF (Phi : QBF) : Prop :=
  Phi.prefVars.Nodup /\
    (forall c : QClause, Membership.mem Phi.matrix c ->
      forall l : QLit, Membership.mem c l -> Membership.mem Phi.prefVars l.var)

/-- Decidable Boolean check for `IsValidQBF`. -/
def isValidQBFBool (Phi : QBF) : Bool :=
  let vs := Phi.prefVars
  let rec nodupBool : List Nat -> Bool
    | [] => true
    | x :: xs => !(xs.contains x) && nodupBool xs
  nodupBool vs &&
    Phi.matrix.all (fun c => c.all (fun l => vs.contains l.var))

private theorem nodupBool_eq_true_iff (xs : List Nat) :
    isValidQBFBool.nodupBool xs = true <-> xs.Nodup := by
  induction xs with
  | nil => simp [isValidQBFBool.nodupBool]
  | cons x xs ih =>
    simp only [isValidQBFBool.nodupBool, Bool.and_eq_true, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not, List.nodup_cons, ih]

/-- Soundness and completeness of `isValidQBFBool`. -/
theorem isValidQBFBool_eq_true_iff (Phi : QBF) :
    isValidQBFBool Phi = true <-> IsValidQBF Phi := by
  dsimp only [isValidQBFBool, IsValidQBF]
  simp only [Bool.and_eq_true, nodupBool_eq_true_iff, List.all_eq_true,
    List.contains_eq_mem, decide_eq_true_eq]

/-- Prefix declarations strictly preceding variable `v` in `Phi.pref`. -/
def QBF.prefBefore (Phi : QBF) (v : Nat) : List QDecl :=
  Phi.pref.takeWhile (fun d => d.var != v)

/-- Dependency set `D(v)` of variables preceding `v` in the quantifier prefix. -/
def QBF.depVars (Phi : QBF) (v : Nat) : List Nat :=
  (Phi.prefBefore v).map QDecl.var

/-- Universal dependency set `D(v) cap U` of universal variables preceding `v`. -/
def QBF.depUnivVars (Phi : QBF) (v : Nat) : List Nat :=
  ((Phi.prefBefore v).filter (fun d => decide (d.q = .univ))).map QDecl.var

/-- Number of universal variables strictly preceding `v` in `Phi.pref`. -/
def QBF.univBeforeCount (Phi : QBF) (v : Nat) : Nat :=
  (Phi.depUnivVars v).length

/-- Prefix declarations up to and including `v` (all `Phi.pref` if `v` is absent). -/
def QBF.prefUpTo (Phi : QBF) (v : Nat) : List QDecl :=
  let rec go : List QDecl -> List QDecl
    | [] => []
    | d :: ds => if d.var = v then [d] else d :: go ds
  go Phi.pref

private theorem takeWhile_ne_append_tail (xs : List QDecl) (v : Nat) :
    Exists fun rest : List QDecl =>
      xs = xs.takeWhile (fun d => d.var != v) ++ rest /\
      (forall d : QDecl, Membership.mem (xs.takeWhile (fun d => d.var != v)) d ->
        d.var = v -> False) /\
      (rest = [] \/ Exists fun d0 => Exists fun tl =>
        rest = d0 :: tl /\ d0.var = v) := by
  induction xs with
  | nil =>
    exact Exists.intro [] (And.intro rfl (And.intro (fun _ hm => by cases hm) (Or.inl rfl)))
  | cons x xs ih =>
    by_cases hxv : x.var = v
    . have hcond : (x.var != v) = false := by simp [hxv]
      rw [List.takeWhile_cons, hcond]
      refine Exists.intro (x :: xs) (And.intro rfl (And.intro (fun _ hm => by cases hm) ?_))
      exact Or.inr (Exists.intro x (Exists.intro xs (And.intro rfl hxv)))
    . have hcond : (x.var != v) = true := by simp [hxv]
      rw [List.takeWhile_cons, hcond]
      match ih with
      | Exists.intro rest (And.intro heq (And.intro hne hrest)) =>
        refine Exists.intro rest
          (And.intro (by simpa [List.cons_append] using heq) (And.intro ?_ hrest))
        intro d hm hd
        cases List.mem_cons.mp hm with
        | inl hdx => subst hdx; exact hxv hd
        | inr hdm => exact hne d hdm hd

private theorem filter_prefix_eq_take {a : Type _} (p : a -> Bool) (l1 l2 : List a) :
    l1.filter p = ((l1 ++ l2).filter p).take (l1.filter p).length := by
  rw [List.filter_append, List.take_left]

/-- `Phi.depUnivVars v` is always a prefix of `Phi.univVars`. -/
theorem depUnivVars_eq_take (Phi : QBF) (v : Nat) :
    Phi.depUnivVars v = Phi.univVars.take (Phi.univBeforeCount v) := by
  dsimp only [QBF.depUnivVars, QBF.univVars, QBF.univBeforeCount, QBF.prefBefore]
  match takeWhile_ne_append_tail Phi.pref v with
  | Exists.intro rest (And.intro heq _) =>
    have hf := filter_prefix_eq_take (fun d => decide (d.q = .univ))
      (Phi.pref.takeWhile (fun d => d.var != v)) rest
    rw [<- heq] at hf
    rw [List.length_map, <- List.map_take]
    exact congrArg (List.map QDecl.var) hf

/-- Consequently, `Phi.univBeforeCount v <= Phi.univCount` for every `v`. -/
theorem univBeforeCount_le (Phi : QBF) (v : Nat) :
    Phi.univBeforeCount v <= Phi.univCount := by
  dsimp only [QBF.univBeforeCount, QBF.univCount, QBF.depUnivVars, QBF.univVars, QBF.prefBefore]
  match takeWhile_ne_append_tail Phi.pref v with
  | Exists.intro rest (And.intro heq _) =>
    rw [List.length_map, List.length_map]
    have hle : ((Phi.pref.takeWhile (fun d => d.var != v)).filter
        (fun d => decide (d.q = .univ))).length <=
        (((Phi.pref.takeWhile (fun d => d.var != v)) ++ rest).filter
          (fun d => decide (d.q = .univ))).length := by
      rw [List.filter_append, List.length_append]
      exact Nat.le_add_right _ _
    rw [<- heq] at hle
    exact hle

/-- Membership in `Phi.univVars` characterizes universal declarations in `Phi.pref`. -/
theorem mem_univVars_iff (Phi : QBF) (v : Nat) :
    Membership.mem Phi.univVars v <->
      Exists fun d : QDecl => Membership.mem Phi.pref d /\ d.q = .univ /\ d.var = v := by
  simp only [QBF.univVars, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  . intro h
    match h with
    | Exists.intro d (And.intro (And.intro hmem hq) hv) =>
      exact Exists.intro d (And.intro hmem (And.intro hq hv))
  . intro h
    match h with
    | Exists.intro d (And.intro hmem (And.intro hq hv)) =>
      exact Exists.intro d (And.intro (And.intro hmem hq) hv)

/-- Membership in `Phi.existVars` characterizes existential declarations in `Phi.pref`. -/
theorem mem_existVars_iff (Phi : QBF) (v : Nat) :
    Membership.mem Phi.existVars v <->
      Exists fun d : QDecl => Membership.mem Phi.pref d /\ d.q = .exist /\ d.var = v := by
  simp only [QBF.existVars, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  . intro h
    match h with
    | Exists.intro d (And.intro (And.intro hmem hq) hv) =>
      exact Exists.intro d (And.intro hmem (And.intro hq hv))
  . intro h
    match h with
    | Exists.intro d (And.intro hmem (And.intro hq hv)) =>
      exact Exists.intro d (And.intro (And.intro hmem hq) hv)

/-- Membership in `Phi.prefVars` characterizes declarations in `Phi.pref`. -/
theorem mem_prefVars_iff (Phi : QBF) (v : Nat) :
    Membership.mem Phi.prefVars v <->
      Exists fun d : QDecl => Membership.mem Phi.pref d /\ d.var = v := by
  simp only [QBF.prefVars, List.mem_map]

/-- If `Phi.prefVars.Nodup`, universal and existential variable sets are disjoint. -/
theorem univ_exist_disjoint {Phi : QBF} (hn : Phi.prefVars.Nodup) {v : Nat}
    (hu : Membership.mem Phi.univVars v) (he : Membership.mem Phi.existVars v) : False := by
  rw [mem_univVars_iff] at hu
  rw [mem_existVars_iff] at he
  match hu, he with
  | Exists.intro d1 (And.intro hm1 (And.intro hq1 hv1)),
    Exists.intro d2 (And.intro hm2 (And.intro hq2 hv2)) =>
    have hneq : d1 = d2 -> False := by intro h; subst h; rw [hq1] at hq2; cases hq2
    have hsplit : forall (xs : List QDecl), (xs.map QDecl.var).Nodup ->
        forall a b : QDecl, Membership.mem xs a -> Membership.mem xs b ->
          a.var = b.var -> a = b := by
      intro xs; induction xs with
      | nil => intro _ _ _ ha; cases ha
      | cons x xs ih =>
        intro hnd a b ha hb heqv
        rw [List.map_cons, List.nodup_cons] at hnd
        cases List.mem_cons.mp ha with
        | inl hax =>
          subst hax
          cases List.mem_cons.mp hb with
          | inl hbx => exact hbx.symm
          | inr hbs =>
            have hmem : Membership.mem (xs.map QDecl.var) a.var :=
              List.mem_map.mpr (Exists.intro b (And.intro hbs heqv.symm))
            exact False.elim (hnd.1 hmem)
        | inr has =>
          cases List.mem_cons.mp hb with
          | inl hbx =>
            subst hbx
            have hmem : Membership.mem (xs.map QDecl.var) b.var :=
              List.mem_map.mpr (Exists.intro a (And.intro has heqv))
            exact False.elim (hnd.1 hmem)
          | inr hbs => exact ih hnd.2 a b has hbs heqv
    exact hneq (hsplit Phi.pref hn d1 d2 hm1 hm2 (hv1.trans hv2.symm))

/-- Every variable in `Phi.prefVars` is either universal or existential. -/
theorem mem_univ_or_exist_of_mem_pref {Phi : QBF} {v : Nat} (hv : Membership.mem Phi.prefVars v) :
    Membership.mem Phi.univVars v \/ Membership.mem Phi.existVars v := by
  rw [mem_prefVars_iff] at hv
  match hv with
  | Exists.intro d (And.intro hm hdv) =>
    cases hq : d.q
    . exact Or.inl ((mem_univVars_iff Phi v).mpr (Exists.intro d (And.intro hm (And.intro hq hdv))))
    . exact Or.inr ((mem_existVars_iff Phi v).mpr (Exists.intro d (And.intro hm (And.intro hq hdv))))

/-- `Phi.univVars` is duplicate-free whenever `Phi.prefVars` is duplicate-free. -/
theorem nodup_univVars {Phi : QBF} (hn : Phi.prefVars.Nodup) : Phi.univVars.Nodup := by
  have hsub : forall (xs : List QDecl) (p : QDecl -> Bool),
      (xs.map QDecl.var).Nodup -> ((xs.filter p).map QDecl.var).Nodup := by
    intro xs p; induction xs with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hnd
      rw [List.map_cons, List.nodup_cons] at hnd
      rw [List.filter_cons]
      cases hp : p x
      . simp only [Bool.false_eq_true, ite_false]; exact ih hnd.2
      . simp only [ite_true, List.map_cons, List.nodup_cons]
        refine And.intro ?_ (ih hnd.2)
        intro hm
        rw [List.mem_map] at hm
        match hm with
        | Exists.intro y (And.intro hyf hyx) =>
          have hyxs : Membership.mem xs y := (List.mem_filter.mp hyf).1
          exact hnd.1 (List.mem_map.mpr (Exists.intro y (And.intro hyxs hyx)))
  exact hsub Phi.pref _ hn

/-! ## Section 2: Annotated Variables, Herbrand Expansion `exp(Phi)`, and Anchor Bridges -/

/-- Bijective base-2 encoding of a `List Bool` into `Nat` (`[] -> 0`,
`false :: bs -> 2 * enc + 1`, `true :: bs -> 2 * enc + 2`). -/
def encodeBoolList : List Bool -> Nat
  | [] => 0
  | false :: bs => 2 * encodeBoolList bs + 1
  | true :: bs => 2 * encodeBoolList bs + 2

/-- Left-inverse decoding of `encodeBoolList` from `Nat`. -/
def decodeBoolList : Nat -> List Bool
  | 0 => []
  | n + 1 => (n % 2 == 1) :: decodeBoolList (n / 2)
termination_by n => n

/-- `decodeBoolList` recovers `bs` from `encodeBoolList bs`. -/
@[simp] theorem decodeBoolList_encodeBoolList (bs : List Bool) :
    decodeBoolList (encodeBoolList bs) = bs := by
  induction bs with
  | nil => simp [encodeBoolList, decodeBoolList]
  | cons b bs ih =>
    cases b <;> dsimp only [encodeBoolList]
    . have hmod : (2 * encodeBoolList bs) % 2 = 0 := by omega
      have hdiv : (2 * encodeBoolList bs) / 2 = encodeBoolList bs := by omega
      rw [decodeBoolList, hmod, hdiv]
      simpa using ih
    . have hmod : (2 * encodeBoolList bs + 1) % 2 = 1 := by omega
      have hdiv : (2 * encodeBoolList bs + 1) / 2 = encodeBoolList bs := by omega
      have hadd : 2 * encodeBoolList bs + 2 = (2 * encodeBoolList bs + 1) + 1 := by omega
      rw [hadd, decodeBoolList, hmod, hdiv]
      simpa using ih

/-- Injectivity of `encodeBoolList`. -/
theorem encodeBoolList_inj {bs1 bs2 : List Bool}
    (h : encodeBoolList bs1 = encodeBoolList bs2) : bs1 = bs2 := by
  have hd := congrArg decodeBoolList h
  simpa [decodeBoolList_encodeBoolList] using hd

private def findPairSum (z : Nat) : Nat -> Nat
  | 0 => 0
  | s + 1 => if s * (s + 1) <= z then s else findPairSum z s

private theorem findPairSum_spec (z i j : Nat)
    (hlb : (i + j) * (i + j + 1) <= z)
    (hub : z < (i + j + 1) * (i + j + 2)) :
    forall k : Nat, i + j + 1 <= k -> findPairSum z k = i + j := by
  intro k; induction k with
  | zero => intro hik; omega
  | succ k ih =>
    intro hik
    dsimp only [findPairSum]
    by_cases hle' : k = i + j
    . subst hle'; simp [hlb]
    . have hgt : i + j + 1 <= k := by omega
      have hk_ge : (i + j + 1) * (i + j + 2) <= k * (k + 1) :=
        Nat.mul_le_mul hgt (by omega)
      have hnot : Not (k * (k + 1) <= z) :=
        Nat.not_le_of_gt (Nat.lt_of_lt_of_le hub hk_ge)
      simp [hnot, ih hgt]

/-- Computable inverse to `PNP.BussK14.pairNat2`. -/
def unpairNat2 (z : Nat) : Prod Nat Nat :=
  let s := findPairSum z (z + 1)
  let j := (z - s * (s + 1)) / 2
  (s - j, j)

/-- `unpairNat2` inverts `PNP.BussK14.pairNat2`. -/
@[simp] theorem unpairNat2_pairNat2 (i j : Nat) :
    unpairNat2 (pairNat2 i j) = (i, j) := by
  let z := pairNat2 i j
  have hlb : (i + j) * (i + j + 1) <= z := Nat.le_add_right _ _
  have hub : z < (i + j + 1) * (i + j + 2) := by
    dsimp only [z, pairNat2]
    have h1 : (i + j + 1) * (i + j + 2) = (i + j) * (i + j + 1) + 2 * (i + j) + 2 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    omega
  have hs_le : i + j <= (i + j) * (i + j + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hle : i + j + 1 <= z + 1 := by omega
  have hs : findPairSum z (z + 1) = i + j := findPairSum_spec z i j hlb hub (z + 1) hle
  dsimp only [unpairNat2]
  change (let s := findPairSum z (z + 1); let j1 := (z - s * (s + 1)) / 2; (s - j1, j1)) = (i, j)
  rw [hs]
  dsimp only
  have hz_sub : z - (i + j) * (i + j + 1) = 2 * j := by
    dsimp only [z, pairNat2]; omega
  rw [hz_sub]
  have hj : (2 * j) / 2 = j := by omega
  rw [hj]
  have hi : i + j - j = i := by omega
  rw [hi]

/-- Annotated existential variable `e^mu` with base variable `var` and universal annotation `ann`. -/
structure AnnVar where
  -- Underlying existential variable identifier.
  var : Nat
  -- Truth values assigned to universal dependencies `D(var) cap U` in prefix order.
  ann : List Bool
  deriving DecidableEq, Repr

/-- Total injective encoding of `AnnVar` into `Nat` via `BussK14.pairNat2`. -/
def AnnVar.toNat (av : AnnVar) : Nat :=
  pairNat2 av.var (encodeBoolList av.ann)

/-- Computable decoder inverting `AnnVar.toNat`. -/
def decodeAnnVar (n : Nat) : AnnVar :=
  let p := unpairNat2 n
  { var := p.1, ann := decodeBoolList p.2 }

/-- `decodeAnnVar` is a left inverse to `AnnVar.toNat`. -/
@[simp] theorem decodeAnnVar_toNat (av : AnnVar) : decodeAnnVar av.toNat = av := by
  dsimp only [decodeAnnVar, AnnVar.toNat]
  rw [unpairNat2_pairNat2, decodeBoolList_encodeBoolList]

/-- Injectivity of `AnnVar.toNat`. -/
theorem AnnVar.toNat_inj {a b : AnnVar} (h : a.toNat = b.toNat) : a = b := by
  have hd := congrArg decodeAnnVar h
  simpa [decodeAnnVar_toNat] using hd

/-- Annotated propositional literal `e^mu` or `not e^mu`. -/
structure AnnLit where
  -- Annotated existential variable.
  av : AnnVar
  -- Literal polarity (`true` = positive, `false` = negated).
  pos : Bool
  deriving DecidableEq, Repr

/-- Negation of an annotated literal. -/
def AnnLit.neg (l : AnnLit) : AnnLit :=
  { av := l.av, pos := !l.pos }

/-- Double negation of an annotated literal is the identity. -/
@[simp] theorem AnnLit.neg_neg (l : AnnLit) : l.neg.neg = l := by
  cases l with | mk a p => cases p <;> rfl

/-- Embed an annotated literal as a `BussK14.Lit` via `AnnVar.toNat`. -/
def AnnLit.toBussLit (l : AnnLit) : QLit :=
  { var := l.av.toNat, pos := l.pos }

/-- Annotated clause as a list of `AnnLit`. -/
abbrev AnnClause := List AnnLit

/-- Annotated CNF formula as a list of `AnnClause`. -/
abbrev AnnCNF := List AnnClause

/-- Embed an annotated clause into `BussK14.Clause`. -/
def AnnClause.toBussClause (c : AnnClause) : QClause :=
  c.map AnnLit.toBussLit

/-- Embed an annotated CNF into `List BussK14.Clause`. -/
def AnnCNF.toBussCNF (phi : AnnCNF) : QCNF :=
  phi.map AnnClause.toBussClause

/-- Evaluation of an annotated literal under `eta : AnnVar -> Bool`. -/
def AnnLit.eval (eta : AnnVar -> Bool) (l : AnnLit) : Bool :=
  if l.pos then eta l.av else !(eta l.av)

/-- Evaluation of an annotated clause under `eta`. -/
def AnnClause.eval (eta : AnnVar -> Bool) (c : AnnClause) : Bool :=
  c.any (AnnLit.eval eta)

/-- Evaluation of an annotated CNF under `eta`. -/
def AnnCNF.eval (eta : AnnVar -> Bool) (phi : AnnCNF) : Bool :=
  phi.all (AnnClause.eval eta)

/-- Satisfiability of an annotated CNF formula. -/
def AnnCNF.Sat (phi : AnnCNF) : Prop :=
  Exists fun eta : AnnVar -> Bool => phi.eval eta = true

/-- Unsatisfiability of an annotated CNF formula. -/
def AnnCNF.Unsat (phi : AnnCNF) : Prop :=
  forall eta : AnnVar -> Bool, phi.eval eta = false

/-- Lift an `AnnVar -> Bool` assignment to `Nat -> Bool` via `decodeAnnVar`. -/
def liftAnn (eta : AnnVar -> Bool) (n : Nat) : Bool :=
  eta (decodeAnnVar n)

/-- `AnnLit.eval` agrees with `BussK14.Lit.eval` under `liftAnn`. -/
@[simp] theorem annLit_eval_toBussLit (eta : AnnVar -> Bool) (l : AnnLit) :
    l.toBussLit.eval (liftAnn eta) = l.eval eta := by
  dsimp only [Lit.eval, AnnLit.toBussLit, AnnLit.eval, liftAnn]
  rw [decodeAnnVar_toNat]

/-- `AnnClause.eval` agrees with `BussK14.Clause.eval` under `liftAnn`. -/
@[simp] theorem annClause_eval_toBussClause (eta : AnnVar -> Bool) (c : AnnClause) :
    c.toBussClause.eval (liftAnn eta) = c.eval eta := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    dsimp only [AnnClause.toBussClause, Clause.eval, AnnClause.eval]
    rw [List.map_cons, List.any_cons, List.any_cons, annLit_eval_toBussLit]
    have hrest : (ls.map AnnLit.toBussLit).any (Lit.eval (liftAnn eta)) = ls.any (AnnLit.eval eta) := ih
    rw [hrest]

/-- `AnnCNF.eval` agrees with `FregeTreeAndDepth.BForm.bEval` on `cnfToBForm`. -/
theorem annCNF_eval_eq_bForm (eta : AnnVar -> Bool) (phi : AnnCNF) :
    (cnfToBForm phi.toBussCNF).bEval (liftAnn eta) = phi.eval eta := by
  rw [bEval_cnfToBForm]
  induction phi with
  | nil => rfl
  | cons c cs ih =>
    dsimp only [AnnCNF.toBussCNF, AnnCNF.eval]
    rw [List.map_cons, List.all_cons, List.all_cons, annClause_eval_toBussClause]
    have hrest : (cs.map AnnClause.toBussClause).all (Clause.eval (liftAnn eta)) =
        cs.all (AnnClause.eval eta) := ih
    rw [hrest]

/-- Bridge from `AnnClause` to `Chen14ClauseJudgementAndQResCore.Clause` (when non-tautological). -/
def annClauseToChenClause (c : AnnClause) :
    PNP.Chen14ClauseJudgementAndQResCore.Clause :=
  c.foldl (fun acc l => acc.insert l.av.toNat l.pos)
    PNP.Chen14QCSPJudgementProofCore.SortedMap.empty

/-- `AnnCNF.Sat phi` is equivalent to `BussK14` satisfiability of `phi.toBussCNF`. -/
theorem annCNF_sat_iff_bussSat (phi : AnnCNF) :
    phi.Sat <-> Exists fun rho : Nat -> Bool =>
      phi.toBussCNF.all (fun c => c.eval rho) = true := by
  constructor
  . intro h
    match h with
    | Exists.intro eta heta =>
      refine Exists.intro (liftAnn eta) ?_
      rw [<- bEval_cnfToBForm, annCNF_eval_eq_bForm]
      exact heta
  . intro h
    match h with
    | Exists.intro rho hrho =>
      refine Exists.intro (fun av => rho av.toNat) ?_
      have hconv : forall c : AnnClause, c.eval (fun av => rho av.toNat) = c.toBussClause.eval rho := by
        intro c
        induction c with
        | nil => rfl
        | cons l ls ih =>
          dsimp only [AnnClause.eval, AnnClause.toBussClause, Clause.eval] at ih
          dsimp only [AnnClause.eval, AnnClause.toBussClause, Clause.eval]
          rw [List.map_cons, List.any_cons, List.any_cons]
          have h1 : AnnLit.eval (fun av => rho av.toNat) l = l.toBussLit.eval rho := rfl
          rw [h1, ih]
      have hlist : forall ps : AnnCNF,
          ps.toBussCNF.all (fun c => c.eval rho) = true -> ps.eval (fun av => rho av.toNat) = true := by
        intro ps; induction ps with
        | nil => intro _; rfl
        | cons c cs ih =>
          intro hps
          dsimp only [AnnCNF.eval]
          dsimp only [AnnCNF.toBussCNF] at hps
          rw [List.map_cons, List.all_cons, Bool.and_eq_true] at hps
          rw [List.all_cons, Bool.and_eq_true]
          exact And.intro (by rw [hconv c]; exact hps.1) (ih hps.2)
      exact hlist phi hrho

/-- Enumerate all `2^k` Boolean lists of exact length `k`. -/
def allBoolLists : Nat -> List (List Bool)
  | 0 => [[]]
  | k + 1 =>
    let rest := allBoolLists k
    (rest.map (fun bs => false :: bs)) ++ (rest.map (fun bs => true :: bs))

/-- Membership in `allBoolLists k` characterizes exact length `k`. -/
@[simp] theorem mem_allBoolLists (k : Nat) (bs : List Bool) :
    Membership.mem (allBoolLists k) bs <-> bs.length = k := by
  induction k generalizing bs with
  | zero =>
    dsimp only [allBoolLists]
    simp only [List.mem_singleton, List.length_eq_zero_iff]
  | succ k ih =>
    dsimp only [allBoolLists]
    simp only [List.mem_append, List.mem_map]
    constructor
    . intro h
      cases h with
      | inl hl =>
        match hl with
        | Exists.intro rs (And.intro hrs heq) =>
          subst heq; simp [(ih rs).mp hrs]
      | inr hr =>
        match hr with
        | Exists.intro rs (And.intro hrs heq) =>
          subst heq; simp [(ih rs).mp hrs]
    . intro hlen
      cases bs with
      | nil => simp at hlen
      | cons b rs =>
        have hrs : rs.length = k := by simp at hlen; exact hlen
        cases b
        . exact Or.inl (Exists.intro rs (And.intro ((ih rs).mpr hrs) rfl))
        . exact Or.inr (Exists.intro rs (And.intro ((ih rs).mpr hrs) rfl))

/-- Look up the assigned value of variable `v` in `sigma : List Bool` aligned with `vs : List Nat`. -/
def lookupVarList (vs : List Nat) (sigma : List Bool) (v : Nat) : Option Bool :=
  match vs, sigma with
  | [], _ => none
  | _, [] => none
  | u :: us, b :: bs => if u = v then some b else lookupVarList us bs v

/-- Universal value assigned to `v` by `sigma` under `Phi.univVars`. -/
def univValue (Phi : QBF) (sigma : List Bool) (v : Nat) : Option Bool :=
  lookupVarList Phi.univVars sigma v

/-- Whether universal assignment `sigma` satisfies at least one universal literal in clause `C`. -/
def clauseSatByUniv (Phi : QBF) (sigma : List Bool) (C : QClause) : Bool :=
  C.any (fun l =>
    match univValue Phi sigma l.var with
    | some b => b == l.pos
    | none => false)

/-- Annotated existential clause `C[sigma]` when `sigma` does not satisfy `C`. -/
def instClause (Phi : QBF) (sigma : List Bool) (C : QClause) : AnnClause :=
  (C.filter (fun l => Phi.isExist l.var)).map (fun l =>
    { av := { var := l.var, ann := sigma.take (Phi.univBeforeCount l.var) }, pos := l.pos })

/-- Whether `sigma` extends the partial universal prefix `pref`. -/
def compatPrefix (sigma pref : List Bool) : Bool :=
  sigma.take pref.length == pref

/-- Herbrand expansion clauses generated by universal assignment `sigma`. -/
def expAtAssign (Phi : QBF) (sigma : List Bool) : AnnCNF :=
  (Phi.matrix.filter (fun C => !(clauseSatByUniv Phi sigma C))).map (instClause Phi sigma)

/-- Complete Herbrand expansion `exp(Phi)` over all `2^|U|` universal assignments. -/
def expPhi (Phi : QBF) : AnnCNF :=
  (allBoolLists Phi.univCount).flatMap (expAtAssign Phi)

/-- Restricted slice `phi_pref` of `exp(Phi)` compatible with partial universal assignment `pref`. -/
def expSlice (Phi : QBF) (pref : List Bool) : AnnCNF :=
  ((allBoolLists Phi.univCount).filter (fun sigma => compatPrefix sigma pref)).flatMap
    (expAtAssign Phi)

/-- Complement `exp(Phi) \ phi_pref` of clauses incompatible with `pref`. -/
def expDiff (Phi : QBF) (pref : List Bool) : AnnCNF :=
  ((allBoolLists Phi.univCount).filter (fun sigma => !(compatPrefix sigma pref))).flatMap
    (expAtAssign Phi)

/-- Characterization of `AnnCNF.eval` on `expPhi Phi`. -/
theorem eval_expPhi_eq_true_iff (Phi : QBF) (eta : AnnVar -> Bool) :
    (expPhi Phi).eval eta = true <->
      forall sigma : List Bool, sigma.length = Phi.univCount ->
        forall C : QClause, Membership.mem Phi.matrix C ->
          clauseSatByUniv Phi sigma C = false ->
          (instClause Phi sigma C).eval eta = true := by
  simp only [AnnCNF.eval, expPhi, expAtAssign, List.all_eq_true, List.mem_flatMap,
    List.mem_map, List.mem_filter, mem_allBoolLists, Bool.not_eq_true']
  constructor
  . intro h sigma hlen C hC hsat
    exact h (instClause Phi sigma C)
      (Exists.intro sigma (And.intro hlen (Exists.intro C (And.intro (And.intro hC hsat) rfl))))
  . intro h c hc
    match hc with
    | Exists.intro sigma (And.intro hlen (Exists.intro C (And.intro (And.intro hC hsat) heq))) =>
      subst heq
      exact h sigma hlen C hC hsat

/-- Characterization of `AnnCNF.eval` on `expSlice Phi pref`. -/
theorem eval_expSlice_eq_true_iff (Phi : QBF) (pref : List Bool) (eta : AnnVar -> Bool) :
    (expSlice Phi pref).eval eta = true <->
      forall sigma : List Bool, sigma.length = Phi.univCount ->
        compatPrefix sigma pref = true ->
        forall C : QClause, Membership.mem Phi.matrix C ->
          clauseSatByUniv Phi sigma C = false ->
          (instClause Phi sigma C).eval eta = true := by
  simp only [AnnCNF.eval, expSlice, expAtAssign, List.all_eq_true, List.mem_flatMap,
    List.mem_map, List.mem_filter, mem_allBoolLists, Bool.not_eq_true']
  constructor
  . intro h sigma hlen hcomp C hC hsat
    exact h (instClause Phi sigma C)
      (Exists.intro sigma (And.intro (And.intro hlen hcomp)
        (Exists.intro C (And.intro (And.intro hC hsat) rfl))))
  . intro h c hc
    match hc with
    | Exists.intro sigma (And.intro (And.intro hlen hcomp)
        (Exists.intro C (And.intro (And.intro hC hsat) heq))) =>
      subst heq
      exact h sigma hlen hcomp C hC hsat

/-- Characterization of `AnnCNF.eval` on `expDiff Phi pref`. -/
theorem eval_expDiff_eq_true_iff (Phi : QBF) (pref : List Bool) (eta : AnnVar -> Bool) :
    (expDiff Phi pref).eval eta = true <->
      forall sigma : List Bool, sigma.length = Phi.univCount ->
        compatPrefix sigma pref = false ->
        forall C : QClause, Membership.mem Phi.matrix C ->
          clauseSatByUniv Phi sigma C = false ->
          (instClause Phi sigma C).eval eta = true := by
  simp only [AnnCNF.eval, expDiff, expAtAssign, List.all_eq_true, List.mem_flatMap,
    List.mem_map, List.mem_filter, mem_allBoolLists, Bool.not_eq_true']
  constructor
  . intro h sigma hlen hcomp C hC hsat
    exact h (instClause Phi sigma C)
      (Exists.intro sigma (And.intro (And.intro hlen hcomp)
        (Exists.intro C (And.intro (And.intro hC hsat) rfl))))
  . intro h c hc
    match hc with
    | Exists.intro sigma (And.intro (And.intro hlen hcomp)
        (Exists.intro C (And.intro (And.intro hC hsat) heq))) =>
      subst heq
      exact h sigma hlen hcomp C hC hsat

/-- `expPhi` is satisfied iff both `expSlice` and `expDiff` are satisfied. -/
theorem eval_expPhi_iff_slice_and_diff (Phi : QBF) (pref : List Bool) (eta : AnnVar -> Bool) :
    (expPhi Phi).eval eta = true <->
      ((expSlice Phi pref).eval eta = true /\ (expDiff Phi pref).eval eta = true) := by
  rw [eval_expPhi_eq_true_iff, eval_expSlice_eq_true_iff, eval_expDiff_eq_true_iff]
  constructor
  . intro h
    exact And.intro (fun s hs _ C hC hsat => h s hs C hC hsat)
      (fun s hs _ C hC hsat => h s hs C hC hsat)
  . intro h s hs C hC hsat
    cases hc : compatPrefix s pref
    . exact h.2 s hs hc C hC hsat
    . exact h.1 s hs hc C hC hsat

/-! ## Section 3: Annotated `Exp+Res` Derivations (`ExpResTree` and `ExpResProof`) -/

/-- Set-level equivalence of annotated clauses. -/
def AnnClause.eqv (A B : AnnClause) : Prop :=
  forall l : AnnLit, Membership.mem A l <-> Membership.mem B l

/-- Evaluation invariance of `AnnClause.eval` under `AnnClause.eqv`. -/
theorem AnnClause.eval_of_eqv {eta : AnnVar -> Bool} {A B : AnnClause}
    (h : AnnClause.eqv A B) : A.eval eta = B.eval eta := by
  apply Bool.eq_iff_iff.mpr
  simp only [AnnClause.eval, List.any_eq_true]
  constructor
  . intro hm
    match hm with
    | Exists.intro l (And.intro hl hlt) =>
      exact Exists.intro l (And.intro ((h l).mp hl) hlt)
  . intro hm
    match hm with
    | Exists.intro l (And.intro hl hlt) =>
      exact Exists.intro l (And.intro ((h l).mpr hl) hlt)

/-- Resolvent `(A \ {piv}) ++ (B \ {not piv})` on annotated pivot `piv`. -/
def annResolvent (piv : AnnVar) (A B : AnnClause) : AnnClause :=
  A.filter (fun l => l != { av := piv, pos := true }) ++
    B.filter (fun l => l != { av := piv, pos := false })

/-- Strict annotated resolution step between premises `A`, `B` and conclusion `C`. -/
def ValidAnnResStep (piv : AnnVar) (A B C : AnnClause) : Prop :=
  Membership.mem A { av := piv, pos := true } /\
    Membership.mem B { av := piv, pos := false } /\
    AnnClause.eqv C (annResolvent piv A B)

/-- Soundness of `ValidAnnResStep`. -/
theorem ValidAnnResStep.sound {piv : AnnVar} {A B C : AnnClause} {eta : AnnVar -> Bool}
    (hv : ValidAnnResStep piv A B C) (hA : A.eval eta = true) (hB : B.eval eta = true) :
    C.eval eta = true := by
  have heqv := hv.2.2
  rw [AnnClause.eval_of_eqv heqv]
  simp only [AnnClause.eval, annResolvent, List.any_eq_true, List.mem_append,
    List.mem_filter, bne_iff_ne, ne_eq]
  cases hp : eta piv
  . simp only [AnnClause.eval, List.any_eq_true] at hA
    match hA with
    | Exists.intro l (And.intro hl hlt) =>
      have hne : l = { av := piv, pos := true } -> False := by
        intro heq; subst heq; dsimp only [AnnLit.eval] at hlt; rw [hp] at hlt; cases hlt
      exact Exists.intro l (And.intro (Or.inl (And.intro hl hne)) hlt)
  . simp only [AnnClause.eval, List.any_eq_true] at hB
    match hB with
    | Exists.intro l (And.intro hl hlt) =>
      have hne : l = { av := piv, pos := false } -> False := by
        intro heq; subst heq; dsimp only [AnnLit.eval] at hlt; rw [hp] at hlt; cases hlt
      exact Exists.intro l (And.intro (Or.inr (And.intro hl hne)) hlt)

/-- Tree-shaped `Exp+Res` derivation recording the full universal assignment `sigma`
at every axiom leaf (`axiomLeaf base sigma c`) so missing universal variables are never
defaulted to `false`. -/
inductive ExpResTree where
  -- Expansion axiom leaf `C[sigma]` with explicit source clause `base` and full assignment `sigma`.
  | axiomLeaf (base : QClause) (sigma : List Bool) (c : AnnClause)
  -- Binary resolution node on annotated existential pivot `piv`.
  | resNode (piv : AnnVar) (c : AnnClause) (left right : ExpResTree)
  deriving DecidableEq, Repr

/-- Conclusion clause labeling the root of an `ExpResTree`. -/
def ExpResTree.root : ExpResTree -> AnnClause
  | .axiomLeaf _ _ c => c
  | .resNode _ c _ _ => c

/-- Total number of nodes (leaves + internal resolution steps) in an `ExpResTree`. -/
def ExpResTree.size : ExpResTree -> Nat
  | .axiomLeaf _ _ _ => 1
  | .resNode _ _ l r => 1 + l.size + r.size

/-- Structural validity of an `ExpResTree` with respect to QBF `Phi`. -/
def ExpResTree.Valid (Phi : QBF) : ExpResTree -> Prop
  | .axiomLeaf base sigma c =>
    Membership.mem Phi.matrix base /\
      sigma.length = Phi.univCount /\
      clauseSatByUniv Phi sigma base = false /\
      c = instClause Phi sigma base
  | .resNode piv c l r =>
    l.Valid Phi /\ r.Valid Phi /\ ValidAnnResStep piv l.root r.root c

/-- Refutation predicate for `ExpResTree`: valid derivation ending in the empty clause. -/
def ExpResTree.Refutes (Phi : QBF) (t : ExpResTree) : Prop :=
  t.Valid Phi /\ t.root = []

/-- Project an `ExpResTree` to a `PNP.BussK14.ResTree` via `AnnVar.toNat`. -/
def ExpResTree.toBussResTree : ExpResTree -> ResTree
  | .axiomLeaf _ _ c => ResTree.axiomLeaf c.toBussClause
  | .resNode piv c l r =>
    ResTree.node { var := piv.toNat, pos := true } c.toBussClause
      l.toBussResTree r.toBussResTree

/-- The root of `t.toBussResTree` matches `t.root.toBussClause`. -/
theorem ExpResTree.toBussResTree_root (t : ExpResTree) :
    t.toBussResTree.root = t.root.toBussClause := by
  cases t <;> rfl

/-- Every literal in an `instClause Phi sigma base` has an existential base variable
with annotation length matching `Phi.univBeforeCount`. -/
theorem mem_instClause_wellTyped {Phi : QBF} {sigma : List Bool} {base : QClause}
    (hsig : sigma.length = Phi.univCount) {l : AnnLit}
    (hl : Membership.mem (instClause Phi sigma base) l) :
    Phi.isExist l.av.var = true /\ l.av.ann.length = Phi.univBeforeCount l.av.var := by
  dsimp only [instClause] at hl
  rw [List.mem_map] at hl
  match hl with
  | Exists.intro l0 (And.intro hl0 heq) =>
    have hfilt := (List.mem_filter.mp hl0).2
    subst heq
    dsimp only
    refine And.intro hfilt ?_
    rw [List.length_take, hsig, Nat.min_eq_left (univBeforeCount_le Phi l0.var)]

/-- Well-typedness of every literal appearing in the root clause of a valid `ExpResTree`. -/
theorem ExpResTree.Valid.root_wellTyped {Phi : QBF} {t : ExpResTree}
    (hv : t.Valid Phi) :
    forall l : AnnLit, Membership.mem t.root l ->
      Phi.isExist l.av.var = true /\ l.av.ann.length = Phi.univBeforeCount l.av.var := by
  induction t with
  | axiomLeaf base sigma c =>
    intro l hl
    rw [ExpResTree.root, hv.2.2.2] at hl
    exact mem_instClause_wellTyped hv.2.1 hl
  | resNode piv c l r ihl ihr =>
    intro lit hlit
    match hv with
    | And.intro hvl (And.intro hvr (And.intro _ (And.intro _ heqv))) =>
      have hmem := (heqv lit).mp hlit
      simp only [annResolvent, List.mem_append, List.mem_filter] at hmem
      cases hmem with
      | inl hm => exact ihl hvl lit hm.1
      | inr hm => exact ihr hvr lit hm.1

/-- Soundness of `ExpResTree`: every valid derivation preserves satisfaction of `expPhi Phi`. -/
theorem ExpResTree.sound {Phi : QBF} {t : ExpResTree} (hv : t.Valid Phi)
    {eta : AnnVar -> Bool} (hexp : (expPhi Phi).eval eta = true) :
    t.root.eval eta = true := by
  induction t with
  | axiomLeaf base sigma c =>
    match hv with
    | And.intro hbase (And.intro hlen (And.intro hsat hc)) =>
      rw [ExpResTree.root, hc]
      exact (eval_expPhi_eq_true_iff Phi eta).mp hexp sigma hlen base hbase hsat
  | resNode piv c l r ihl ihr =>
    match hv with
    | And.intro hvl (And.intro hvr hstep) =>
      exact hstep.sound (ihl hvl) (ihr hvr)

/-- Any `ExpResTree` refutation witnesses unsatisfiability of `expPhi Phi`. -/
theorem expResTree_refutes_unsat {Phi : QBF} {t : ExpResTree} (href : t.Refutes Phi) :
    (expPhi Phi).Unsat := by
  intro eta
  cases he : (expPhi Phi).eval eta
  . rfl
  . have hroot := ExpResTree.sound href.1 he
    rw [href.2] at hroot
    cases hroot

/-- DAG-line `Exp+Res` step allowing shared subderivations across lines `0 .. m-1`. -/
inductive ExpResLine where
  -- Expansion axiom line `C[sigma]` storing base clause `base` and full universal assignment `sigma`.
  | ax (base : QClause) (sigma : List Bool) (c : AnnClause)
  -- Resolution line combining earlier lines `leftIdx` and `rightIdx` on annotated pivot `piv`.
  | res (piv : AnnVar) (c : AnnClause) (leftIdx rightIdx : Nat)
  deriving DecidableEq, Repr

/-- Conclusion clause of an `ExpResLine`. -/
def ExpResLine.clause : ExpResLine -> AnnClause
  | .ax _ _ c => c
  | .res _ c _ _ => c

/-- Sequence of `m` `Exp+Res` DAG lines forming a derivation. -/
abbrev ExpResProof := List ExpResLine

/-- Local validity of line `idx` in an `ExpResProof` for `Phi`. -/
def ExpResProof.ValidAt (Phi : QBF) (pi : ExpResProof) (idx : Nat) : ExpResLine -> Prop
  | .ax base sigma c =>
    Membership.mem Phi.matrix base /\
      sigma.length = Phi.univCount /\
      clauseSatByUniv Phi sigma base = false /\
      c = instClause Phi sigma base
  | .res piv c li ri =>
    li < idx /\ ri < idx /\
      Phi.isExist piv.var = true /\
      piv.ann.length = Phi.univBeforeCount piv.var /\
      Exists fun l1 : ExpResLine => Exists fun l2 : ExpResLine =>
        pi[li]? = some l1 /\ pi[ri]? = some l2 /\
          ValidAnnResStep piv l1.clause l2.clause c

/-- Global validity of an `ExpResProof` DAG. -/
def ExpResProof.Valid (Phi : QBF) (pi : ExpResProof) : Prop :=
  pi != [] /\
    forall idx : Nat, idx < pi.length ->
      forall line : ExpResLine, pi[idx]? = some line -> pi.ValidAt Phi idx line

/-- Refutation predicate for `ExpResProof`: valid non-empty DAG whose final line is empty. -/
def ExpResProof.Refutes (Phi : QBF) (pi : ExpResProof) : Prop :=
  pi.Valid Phi /\ Exists fun last : ExpResLine => pi.getLast? = some last /\ last.clause = []

/-- Soundness of `ExpResProof` by strong induction on line index `idx < pi.length`. -/
theorem ExpResProof.sound_at {Phi : QBF} {pi : ExpResProof} (hv : pi.Valid Phi)
    {eta : AnnVar -> Bool} (hexp : (expPhi Phi).eval eta = true) :
    forall idx : Nat, idx < pi.length ->
      forall line : ExpResLine, pi[idx]? = some line -> line.clause.eval eta = true := by
  have hstrong : forall idx : Nat, idx < pi.length ->
      forall line : ExpResLine, pi[idx]? = some line -> line.clause.eval eta = true := by
    intro idx
    refine nat_strong_ind
      (P := fun k => k < pi.length ->
        forall line : ExpResLine, pi[k]? = some line -> line.clause.eval eta = true)
      (fun k ih hlt line hget => ?_) idx
    have hval := hv.2 k hlt line hget
    cases line with
    | ax base sigma c =>
      match hval with
      | And.intro hbase (And.intro hlen (And.intro hsat hc)) =>
        rw [ExpResLine.clause, hc]
        exact (eval_expPhi_eq_true_iff Phi eta).mp hexp sigma hlen base hbase hsat
    | res piv c li ri =>
      match hval with
      | And.intro hli (And.intro hri (And.intro _ (And.intro _
          (Exists.intro l1 (Exists.intro l2 (And.intro hl1 (And.intro hl2 hstep))))))) =>
        have h1 := ih li hli (Nat.lt_trans hli hlt) l1 hl1
        have h2 := ih ri hri (Nat.lt_trans hri hlt) l2 hl2
        exact hstep.sound h1 h2
  exact hstrong

/-- Any `ExpResProof` refutation witnesses unsatisfiability of `expPhi Phi`. -/
theorem expResProof_refutes_unsat {Phi : QBF} {pi : ExpResProof} (href : pi.Refutes Phi) :
    (expPhi Phi).Unsat := by
  intro eta
  cases he : (expPhi Phi).eval eta
  . rfl
  . match href with
    | And.intro hv (Exists.intro last (And.intro hlast hcl)) =>
      have hlen : 0 < pi.length := by
        cases pi with
        | nil => simp [ExpResProof.Valid] at hv
        | cons _ _ => simp
      have hget : pi[pi.length - 1]? = some last := by
        rw [List.getLast?_eq_getElem?] at hlast
        exact hlast
      have hs := ExpResProof.sound_at hv he (pi.length - 1) (Nat.sub_lt hlen (by omega)) last hget
      rw [hcl] at hs
      cases hs

/-- Any `ExpResProof` refutation implies the `FregeTreeAndDepth.BForm` encoding of
`not exp(Phi)` is a propositional tautology. -/
theorem expResProof_refutes_bForm_neg_taut {Phi : QBF} {pi : ExpResProof}
    (href : pi.Refutes Phi) :
    (cnfToBForm (expPhi Phi).toBussCNF).neg.IsTautology := by
  apply cnf_unsat_implies_bForm_neg_taut
  intro rho
  have hunsat : (expPhi Phi).Unsat := expResProof_refutes_unsat href
  have hnot : Not (Exists fun r : Nat -> Bool => (expPhi Phi).toBussCNF.all (fun c => c.eval r) = true) := by
    intro hsat
    have ha := (annCNF_sat_iff_bussSat (expPhi Phi)).mpr hsat
    match ha with
    | Exists.intro eta heta =>
      have hf := hunsat eta
      dsimp only at heta
      rw [hf] at heta
      cases heta
  by_cases hall : forall g : QClause, Membership.mem (expPhi Phi).toBussCNF g -> g.eval rho = true
  . exfalso
    apply hnot
    exact Exists.intro rho (List.all_eq_true.mpr hall)
  . have hex : Exists fun g : QClause => Membership.mem (expPhi Phi).toBussCNF g /\ g.eval rho = false := by
      have rec_fn : forall gs : QCNF,
          Not (forall g : QClause, Membership.mem gs g -> g.eval rho = true) ->
          Exists fun g : QClause => Membership.mem gs g /\ g.eval rho = false := by
        intro gs; induction gs with
        | nil => intro hn; exfalso; apply hn; intro g hg; cases hg
        | cons a as ih =>
          intro hn
          cases ha : a.eval rho
          . exact Exists.intro a (And.intro List.mem_cons_self ha)
          . have hnas : Not (forall g : QClause, Membership.mem as g -> g.eval rho = true) := by
              intro hsub; apply hn; intro g hg
              cases List.mem_cons.mp hg with
              | inl heqg => subst heqg; exact ha
              | inr hga => exact hsub g hga
            match ih hnas with
            | Exists.intro g (And.intro hgm hgf) =>
              exact Exists.intro g (And.intro (List.mem_cons_of_mem a hgm) hgf)
      exact rec_fn _ hall
    exact hex

/-! ## Section 4: Prefix Restriction and Lemma 1 (Appendix A Equisatisfiability) -/

/-- Look up the Boolean value assigned to `v` by prefix assignment `alpha` aligned with `pref`. -/
def lookupPrefixVal (pref : List QDecl) (alpha : List Bool) (v : Nat) : Option Bool :=
  match pref, alpha with
  | [], _ => none
  | _, [] => none
  | d :: ds, b :: bs => if d.var = v then some b else lookupPrefixVal ds bs v

/-- Split prefix assignment `alpha` into universal bits `sigma` and existential pairs `tau`. -/
def splitPrefixAssign : List QDecl -> List Bool -> Prod (List Bool) (List (Prod Nat Bool))
  | [], _ => ([], [])
  | _, [] => ([], [])
  | d :: ds, b :: bs =>
    let r := splitPrefixAssign ds bs
    match d.q with
    | .univ => (b :: r.1, r.2)
    | .exist => (r.1, (d.var, b) :: r.2)

/-- Restrict clause `C` by partial prefix assignment `alpha`: returns `none` if `alpha`
satisfies any literal of `C`, otherwise drops literals assigned by `alpha`. -/
def restrictClauseByAlpha (pref : List QDecl) (alpha : List Bool) (C : QClause) : Option QClause :=
  if C.any (fun l =>
      match lookupPrefixVal pref alpha l.var with
      | some b => b == l.pos
      | none => false)
  then none
  else some (C.filter (fun l => (lookupPrefixVal pref alpha l.var).isNone))

/-- Simplified QBF `Phi[alpha]` obtained by omitting prefix variables assigned by `alpha`
and restricting every clause in `Phi.matrix`. -/
def QBF.restrict (Phi : QBF) (alpha : List Bool) : QBF :=
  { pref := Phi.pref.drop alpha.length
  , matrix := Phi.matrix.filterMap (restrictClauseByAlpha Phi.pref alpha) }

/-- Unit-clause conjunction `tau^[sigma]` encoding existential prefix assignments `tau`
annotated with universal assignment `sigma`. -/
def tauAnnClauses (Phi : QBF) (sigma : List Bool) (tau : List (Prod Nat Bool)) : AnnCNF :=
  tau.map (fun p => [{ av := { var := p.1, ann := sigma.take (Phi.univBeforeCount p.1) }, pos := p.2 }])

private theorem splitPrefixAssign_fst_length (pref : List QDecl) (alpha : List Bool)
    (hlen : alpha.length <= pref.length) :
    (splitPrefixAssign pref alpha).1.length =
      ((pref.take alpha.length).filter (fun d => decide (d.q = .univ))).length := by
  induction pref generalizing alpha with
  | nil =>
    cases alpha with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons d ds ih =>
    cases alpha with
    | nil => rfl
    | cons b bs =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hlen
      rw [List.length_cons, List.take_succ_cons, List.filter_cons]
      dsimp only [splitPrefixAssign]
      cases d with
      | mk dq dv =>
        cases dq
        . simp [List.length_cons, ih bs hlen]
        . simp [ih bs hlen]

private theorem univVars_restrict_append (Phi : QBF) (alpha : List Bool) :
    Phi.univVars =
      ((Phi.pref.take alpha.length).filter (fun d => decide (d.q = .univ))).map QDecl.var ++
      (Phi.restrict alpha).univVars := by
  dsimp only [QBF.univVars, QBF.restrict]
  have hsp : Phi.pref = Phi.pref.take alpha.length ++ Phi.pref.drop alpha.length :=
    (List.take_append_drop alpha.length Phi.pref).symm
  conv => lhs; rw [hsp, List.filter_append, List.map_append]

private theorem lookupVarList_append (us1 us2 : List Nat) (bs1 bs2 : List Bool)
    (hlen : us1.length = bs1.length) (v : Nat) :
    lookupVarList (us1 ++ us2) (bs1 ++ bs2) v =
      if us1.contains v then lookupVarList us1 bs1 v else lookupVarList us2 bs2 v := by
  induction us1 generalizing bs1 with
  | nil =>
    cases bs1 with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons u us ih =>
    cases bs1 with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.add_left_inj] at hlen
      dsimp only [List.cons_append, lookupVarList]
      by_cases huv : u = v
      . subst huv
        have hct : ((u :: us).contains u) = true := by
          rw [List.contains_eq_mem, decide_eq_true_eq]
          exact List.mem_cons_self
        rw [ite_true_of hct, ite_true_of rfl, ite_true_of rfl]
      . have hne : ((u :: us).contains v) = us.contains v := by
          apply Bool.eq_iff_iff.mpr
          simp only [List.contains_eq_mem, decide_eq_true_eq, List.mem_cons]
          constructor
          . intro h
            cases h with
            | inl hvu => exact absurd hvu.symm huv
            | inr hm => exact hm
          . intro hm; exact Or.inr hm
        rw [ite_false_of huv, ite_false_of huv, hne]
        exact ih bs hlen

private theorem lookupPrefixVal_some_spec (pref : List QDecl) (alpha : List Bool)
    (hn : (pref.map QDecl.var).Nodup) (hlen : alpha.length <= pref.length)
    (v : Nat) (b : Bool) (hlu : lookupPrefixVal pref alpha v = some b) :
    Exists fun d : QDecl =>
      Membership.mem (pref.take alpha.length) d /\ d.var = v /\
      (d.q = .univ ->
        lookupVarList (((pref.take alpha.length).filter (fun d => decide (d.q = .univ))).map QDecl.var)
          (splitPrefixAssign pref alpha).1 v = some b) /\
      (d.q = .exist ->
        Membership.mem (splitPrefixAssign pref alpha).2 (v, b)) := by
  induction pref generalizing alpha with
  | nil =>
    cases alpha <;> simp [lookupPrefixVal] at hlu
  | cons d ds ih =>
    cases alpha with
    | nil => simp [lookupPrefixVal] at hlu
    | cons a bs =>
      rw [List.map_cons, List.nodup_cons] at hn
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hlen
      dsimp only [lookupPrefixVal] at hlu
      by_cases hdv : d.var = v
      . rw [ite_true_of hdv] at hlu
        have hba : a = b := by injection hlu
        subst hdv; subst hba
        refine Exists.intro d (And.intro (by simp) (And.intro rfl (And.intro ?_ ?_)))
        . intro hq
          rw [List.length_cons, List.take_succ_cons, List.filter_cons]
          dsimp only [splitPrefixAssign]
          rw [hq]
          simp [lookupVarList]
        . intro hq
          dsimp only [splitPrefixAssign]
          rw [hq]
          exact List.mem_cons_self
      . rw [ite_false_of hdv] at hlu
        match ih bs hn.2 hlen hlu with
        | Exists.intro d' (And.intro hm (And.intro hdv' (And.intro hu he))) =>
          refine Exists.intro d' (And.intro (by simp [hm]) (And.intro hdv' (And.intro ?_ ?_)))
          . intro hq
            rw [List.length_cons, List.take_succ_cons, List.filter_cons]
            dsimp only [splitPrefixAssign]
            cases d with
            | mk dq dv =>
              cases dq
              . simp only [decide_true, ite_true, List.map_cons, lookupVarList]
                rw [ite_false_of hdv]
                exact hu hq
              . dsimp only [List.filter_cons]
                exact hu hq
          . intro hq
            dsimp only [splitPrefixAssign]
            cases hqd : d.q
            . exact he hq
            . exact List.mem_cons_of_mem _ (he hq)

private theorem mem_tau_implies_lookupPrefixVal (pref : List QDecl) (alpha : List Bool)
    (hn : (pref.map QDecl.var).Nodup) (v : Nat) (b : Bool)
    (hm : Membership.mem (splitPrefixAssign pref alpha).2 (v, b)) :
    lookupPrefixVal pref alpha v = some b /\
      Exists fun d : QDecl => Membership.mem (pref.take alpha.length) d /\ d.q = .exist /\ d.var = v := by
  induction pref generalizing alpha with
  | nil => cases alpha <;> simp [splitPrefixAssign] at hm
  | cons d ds ih =>
    cases alpha with
    | nil => simp [splitPrefixAssign] at hm
    | cons a bs =>
      rw [List.map_cons, List.nodup_cons] at hn
      dsimp only [splitPrefixAssign] at hm
      cases hqd : d.q
      . rw [hqd] at hm
        match ih bs hn.2 hm with
        | And.intro hlu (Exists.intro d' (And.intro hmd (And.intro hqd' hvd'))) =>
          have hne : d.var = v -> False := by
            intro heq; subst heq
            exact hn.1 (List.mem_map.mpr (Exists.intro d'
              (And.intro (List.mem_of_mem_take hmd) hvd')))
          refine And.intro ?_ (Exists.intro d' (And.intro (by simp [hmd]) (And.intro hqd' hvd')))
          dsimp only [lookupPrefixVal]
          rw [ite_false_of hne]
          exact hlu
      . rw [hqd] at hm
        cases List.mem_cons.mp hm with
        | inl heq =>
          injection heq with hv ha
          subst hv; subst ha
          refine And.intro ?_ (Exists.intro d (And.intro (by simp) (And.intro hqd rfl)))
          dsimp only [lookupPrefixVal]
          simp
        | inr htail =>
          match ih bs hn.2 htail with
          | And.intro hlu (Exists.intro d' (And.intro hmd (And.intro hqd' hvd'))) =>
            have hne : d.var = v -> False := by
              intro heq; subst heq
              exact hn.1 (List.mem_map.mpr (Exists.intro d'
                (And.intro (List.mem_of_mem_take hmd) hvd')))
            refine And.intro ?_ (Exists.intro d' (And.intro (by simp [hmd]) (And.intro hqd' hvd')))
            dsimp only [lookupPrefixVal]
            rw [ite_false_of hne]
            exact hlu

private theorem lookupPrefixVal_none_iff (pref : List QDecl) (alpha : List Bool)
    (hlen : alpha.length <= pref.length) (v : Nat) :
    lookupPrefixVal pref alpha v = none <->
      Not (Membership.mem ((pref.take alpha.length).map QDecl.var) v) := by
  induction pref generalizing alpha with
  | nil =>
    cases alpha with
    | nil => simp [lookupPrefixVal]
    | cons _ _ => simp at hlen
  | cons d ds ih =>
    cases alpha with
    | nil => simp [lookupPrefixVal]
    | cons a bs =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hlen
      rw [List.length_cons, List.take_succ_cons, List.map_cons]
      dsimp only [lookupPrefixVal]
      by_cases hdv : d.var = v
      . subst hdv; simp
      . rw [ite_false_of hdv]
        rw [ih bs hlen]
        have hdv' : Not (v = d.var) := fun h => hdv h.symm
        simp only [List.mem_cons, hdv', false_or]

private theorem takeWhile_append_of_mem (l1 l2 : List QDecl) (v : Nat)
    (hm : Membership.mem (l1.map QDecl.var) v) :
    (l1 ++ l2).takeWhile (fun d => d.var != v) = l1.takeWhile (fun d => d.var != v) := by
  induction l1 with
  | nil => simp at hm
  | cons x xs ih =>
    rw [List.map_cons, List.mem_cons] at hm
    dsimp only [List.cons_append]
    rw [List.takeWhile_cons, List.takeWhile_cons]
    by_cases hxv : x.var = v
    . have hc : (x.var != v) = false := by simp [hxv]
      rw [hc]; simp
    . have hc : (x.var != v) = true := bne_iff_ne.mpr hxv
      rw [hc]
      simp only [ite_true]
      cases hm with
      | inl h => exact absurd h.symm hxv
      | inr hx => exact congrArg (fun ys => x :: ys) (ih hx)

private theorem takeWhile_append_of_not_mem (l1 l2 : List QDecl) (v : Nat)
    (hnm : Not (Membership.mem (l1.map QDecl.var) v)) :
    (l1 ++ l2).takeWhile (fun d => d.var != v) = l1 ++ l2.takeWhile (fun d => d.var != v) := by
  induction l1 with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.mem_cons] at hnm
    have hxv : (x.var = v) -> False := fun h => hnm (Or.inl h.symm)
    have hxs : Not (Membership.mem (xs.map QDecl.var) v) := fun h => hnm (Or.inr h)
    have hc : (x.var != v) = true := bne_iff_ne.mpr hxv
    dsimp only [List.cons_append]
    rw [List.takeWhile_cons, hc]
    simp only [ite_true]
    exact congrArg (fun ys => x :: ys) (ih hxs)

private theorem sigma_length_add_restrict_univCount (Phi : QBF) (alpha : List Bool)
    (hlen : alpha.length <= Phi.pref.length) :
    (splitPrefixAssign Phi.pref alpha).1.length + (Phi.restrict alpha).univCount =
      Phi.univCount := by
  have h1 := splitPrefixAssign_fst_length Phi.pref alpha hlen
  have h2 := univVars_restrict_append Phi alpha
  dsimp only [QBF.univCount]
  rw [h2, List.length_append, List.length_map, h1]

private theorem univValue_append_of_prefix (Phi : QBF) (alpha : List Bool)
    (hlen : alpha.length <= Phi.pref.length) (rho : List Bool) (v : Nat) :
    univValue Phi ((splitPrefixAssign Phi.pref alpha).1 ++ rho) v =
      if ((Phi.pref.take alpha.length).filter (fun d => decide (d.q = .univ))).map QDecl.var |>.contains v
      then lookupVarList
        (((Phi.pref.take alpha.length).filter (fun d => decide (d.q = .univ))).map QDecl.var)
        (splitPrefixAssign Phi.pref alpha).1 v
      else univValue (Phi.restrict alpha) rho v := by
  dsimp only [univValue]
  have hu := univVars_restrict_append Phi alpha
  have hl := splitPrefixAssign_fst_length Phi.pref alpha hlen
  rw [hu]
  exact lookupVarList_append _ _ _ _ (by rw [List.length_map, hl]) v

private theorem univBeforeCount_prefix_le (Phi : QBF) (alpha : List Bool)
    (hlen : alpha.length <= Phi.pref.length) (v : Nat)
    (hm : Membership.mem ((Phi.pref.take alpha.length).map QDecl.var) v) :
    Phi.univBeforeCount v <= (splitPrefixAssign Phi.pref alpha).1.length := by
  dsimp only [QBF.univBeforeCount, QBF.depUnivVars, QBF.prefBefore]
  have hsp : Phi.pref = Phi.pref.take alpha.length ++ Phi.pref.drop alpha.length :=
    (List.take_append_drop alpha.length Phi.pref).symm
  have htw : Phi.pref.takeWhile (fun d => d.var != v) =
      (Phi.pref.take alpha.length).takeWhile (fun d => d.var != v) := by
    conv => lhs; rw [hsp]
    exact takeWhile_append_of_mem _ _ v hm
  rw [htw, List.length_map, splitPrefixAssign_fst_length Phi.pref alpha hlen]
  have hsub : forall (xs : List QDecl) (p q : QDecl -> Bool),
      ((xs.takeWhile p).filter q).length <= (xs.filter q).length := by
    intro xs p q; induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.takeWhile_cons]
      cases hp : p x
      . rw [ite_false_of (by simp), List.filter_nil, List.length_nil]
        exact Nat.zero_le _
      . rw [ite_true_of (by simp), List.filter_cons, List.filter_cons]
        cases hq : q x
        . rw [ite_false_of (by simp), ite_false_of (by simp)]; exact ih
        . rw [ite_true_of rfl, ite_true_of rfl, List.length_cons, List.length_cons]
          exact Nat.succ_le_succ ih
  exact hsub _ _ _

private theorem univBeforeCount_suffix_eq (Phi : QBF) (alpha : List Bool)
    (hlen : alpha.length <= Phi.pref.length) (v : Nat)
    (hnm : Not (Membership.mem ((Phi.pref.take alpha.length).map QDecl.var) v)) :
    Phi.univBeforeCount v =
      (splitPrefixAssign Phi.pref alpha).1.length + (Phi.restrict alpha).univBeforeCount v := by
  dsimp only [QBF.univBeforeCount, QBF.depUnivVars, QBF.prefBefore, QBF.restrict]
  have hsp : Phi.pref = Phi.pref.take alpha.length ++ Phi.pref.drop alpha.length :=
    (List.take_append_drop alpha.length Phi.pref).symm
  have htw : Phi.pref.takeWhile (fun d => d.var != v) =
      Phi.pref.take alpha.length ++ (Phi.pref.drop alpha.length).takeWhile (fun d => d.var != v) := by
    conv => lhs; rw [hsp]
    exact takeWhile_append_of_not_mem _ _ v hnm
  rw [htw, List.filter_append, List.map_append, List.length_append, List.length_map,
    List.length_map, splitPrefixAssign_fst_length Phi.pref alpha hlen]

private theorem isExist_restrict_of_not_mem (Phi : QBF) (alpha : List Bool) (v : Nat)
    (hnm : Not (Membership.mem ((Phi.pref.take alpha.length).map QDecl.var) v)) :
    (Phi.restrict alpha).isExist v = Phi.isExist v := by
  dsimp only [QBF.isExist, QBF.existVars, QBF.restrict]
  have hsp : Phi.pref = Phi.pref.take alpha.length ++ Phi.pref.drop alpha.length :=
    (List.take_append_drop alpha.length Phi.pref).symm
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_filter]
  constructor
  . intro h
    match h with
    | Exists.intro d (And.intro (And.intro hm hq) hv) =>
      exact Exists.intro d (And.intro (And.intro (List.mem_of_mem_drop hm) hq) hv)
  . intro h
    match h with
    | Exists.intro d (And.intro (And.intro hm hq) hv) =>
      have hm2 : Membership.mem (Phi.pref.take alpha.length ++ Phi.pref.drop alpha.length) d := by
        rw [<- hsp]; exact hm
      cases List.mem_append.mp hm2 with
      | inl hm1 =>
        exfalso
        exact hnm (List.mem_map.mpr (Exists.intro d (And.intro hm1 hv)))
      | inr hm2' =>
        exact Exists.intro d (And.intro (And.intro hm2' hq) hv)

private theorem isExist_of_mem_tau_var {Phi : QBF} (hn : Phi.prefVars.Nodup)
    {alpha : List Bool} {v : Nat} {b : Bool}
    (hm : Membership.mem (splitPrefixAssign Phi.pref alpha).2 (v, b)) :
    Phi.isExist v = true := by
  have hspec := mem_tau_implies_lookupPrefixVal Phi.pref alpha hn v b hm
  match hspec with
  | And.intro _ (Exists.intro d (And.intro hmd (And.intro hqd hvd))) =>
    dsimp only [QBF.isExist]
    rw [List.contains_eq_mem, decide_eq_true_eq, mem_existVars_iff]
    exact Exists.intro d (And.intro (List.mem_of_mem_take hmd) (And.intro hqd hvd))

private theorem not_isUniv_of_exist {Phi : QBF} (hn : Phi.prefVars.Nodup) {v : Nat}
    (he : Phi.isExist v = true) :
    Not (Membership.mem Phi.univVars v) := by
  dsimp only [QBF.isExist] at he
  rw [List.contains_eq_mem, decide_eq_true_eq] at he
  exact fun hu => univ_exist_disjoint hn hu he

private theorem lookupVarList_none_of_not_mem (us : List Nat) (bs : List Bool) (v : Nat)
    (hnm : Not (Membership.mem us v)) : lookupVarList us bs v = none := by
  induction us generalizing bs with
  | nil => cases bs <;> rfl
  | cons u us ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      rw [List.mem_cons] at hnm
      have huv : (u = v) -> False := fun h => hnm (Or.inl h.symm)
      dsimp only [lookupVarList]
      rw [ite_false_of huv]
      exact ih bs (fun hm => hnm (Or.inr hm))

private theorem compatPrefix_append_self (sigma rho : List Bool) :
    compatPrefix (sigma ++ rho) sigma = true := by
  dsimp only [compatPrefix]
  simp

private theorem clauseSatByUniv_of_prefix_append (Phi : QBF) (alpha : List Bool)
    (hn : Phi.prefVars.Nodup) (hlen : alpha.length <= Phi.pref.length)
    (rho : List Bool) (C C' : QClause)
    (hrest : restrictClauseByAlpha Phi.pref alpha C = some C') :
    clauseSatByUniv Phi ((splitPrefixAssign Phi.pref alpha).1 ++ rho) C =
      clauseSatByUniv (Phi.restrict alpha) rho C' := by
  dsimp only [restrictClauseByAlpha] at hrest
  split at hrest
  . cases hrest
  . rename_i hno
    injection hrest with hC'
    subst hC'
    apply Bool.eq_iff_iff.mpr
    dsimp only [clauseSatByUniv]
    simp only [List.any_eq_true, List.mem_filter]
    constructor
    . intro h
      match h with
      | Exists.intro l (And.intro hl hmatch) =>
        by_cases hnone : (lookupPrefixVal Phi.pref alpha l.var).isNone = true
        . have hnm1 : Not (Membership.mem ((Phi.pref.take alpha.length).map QDecl.var) l.var) := by
            cases hlu : lookupPrefixVal Phi.pref alpha l.var with
            | none => exact (lookupPrefixVal_none_iff Phi.pref alpha hlen l.var).mp hlu
            | some _ => rw [hlu] at hnone; cases hnone
          have hnm_u : Not (Membership.mem
              (((Phi.pref.take alpha.length).filter (fun d => decide (d.q = .univ))).map QDecl.var) l.var) := by
            intro hm
            rw [List.mem_map] at hm
            match hm with
            | Exists.intro d (And.intro hdf hdv) =>
              exact hnm1 (List.mem_map.mpr (Exists.intro d (And.intro (List.mem_filter.mp hdf).1 hdv)))
          have huv := univValue_append_of_prefix Phi alpha hlen rho l.var
          have hct : (((Phi.pref.take alpha.length).filter
              (fun d => decide (d.q = .univ))).map QDecl.var |>.contains l.var) = false := by
            cases hc : (((Phi.pref.take alpha.length).filter
                (fun d => decide (d.q = .univ))).map QDecl.var |>.contains l.var)
            . rfl
            . exfalso; rw [List.contains_eq_mem, decide_eq_true_eq] at hc; exact hnm_u hc
          rw [hct, ite_false_of (by simp)] at huv
          rw [huv] at hmatch
          exact Exists.intro l (And.intro (And.intro hl hnone) hmatch)
        . cases hlu : lookupPrefixVal Phi.pref alpha l.var with
          | none => rw [hlu] at hnone; cases hnone rfl
          | some b =>
            have hspec := lookupPrefixVal_some_spec Phi.pref alpha hn hlen l.var b hlu
            match hspec with
            | Exists.intro d (And.intro hmd (And.intro hdv (And.intro hu _))) =>
              cases hqd : d.q
              . have huv := univValue_append_of_prefix Phi alpha hlen rho l.var
                have hmemu : Membership.mem
                    (((Phi.pref.take alpha.length).filter (fun d => decide (d.q = .univ))).map QDecl.var)
                    l.var :=
                  List.mem_map.mpr (Exists.intro d
                    (And.intro (List.mem_filter.mpr (And.intro hmd (by simp [hqd]))) hdv))
                have hct : (((Phi.pref.take alpha.length).filter
                    (fun d => decide (d.q = .univ))).map QDecl.var |>.contains l.var) = true := by
                  rw [List.contains_eq_mem, decide_eq_true_eq]; exact hmemu
                rw [hct, ite_true_of rfl, hu hqd] at huv
                rw [huv] at hmatch
                exfalso
                apply hno
                rw [List.any_eq_true]
                exact Exists.intro l (And.intro hl (by rw [hlu]; exact hmatch))
              . have he : Phi.isExist l.var = true := by
                  dsimp only [QBF.isExist]
                  rw [List.contains_eq_mem, decide_eq_true_eq, mem_existVars_iff]
                  exact Exists.intro d (And.intro (List.mem_of_mem_take hmd) (And.intro hqd hdv))
                have hnu := not_isUniv_of_exist hn he
                have hunone : univValue Phi ((splitPrefixAssign Phi.pref alpha).1 ++ rho) l.var = none := by
                  dsimp only [univValue]
                  exact lookupVarList_none_of_not_mem _ _ _ hnu
                rw [hunone] at hmatch
                cases hmatch
    . intro h
      match h with
      | Exists.intro l (And.intro (And.intro hl hnone) hmatch) =>
        have hnm1 : Not (Membership.mem ((Phi.pref.take alpha.length).map QDecl.var) l.var) := by
          cases hlu : lookupPrefixVal Phi.pref alpha l.var with
          | none => exact (lookupPrefixVal_none_iff Phi.pref alpha hlen l.var).mp hlu
          | some _ => rw [hlu] at hnone; cases hnone
        have hnm_u : Not (Membership.mem
            (((Phi.pref.take alpha.length).filter (fun d => decide (d.q = .univ))).map QDecl.var) l.var) := by
          intro hm
          rw [List.mem_map] at hm
          match hm with
          | Exists.intro d (And.intro hdf hdv) =>
            exact hnm1 (List.mem_map.mpr (Exists.intro d (And.intro (List.mem_filter.mp hdf).1 hdv)))
        have huv := univValue_append_of_prefix Phi alpha hlen rho l.var
        have hct : (((Phi.pref.take alpha.length).filter
            (fun d => decide (d.q = .univ))).map QDecl.var |>.contains l.var) = false := by
          cases hc : (((Phi.pref.take alpha.length).filter
              (fun d => decide (d.q = .univ))).map QDecl.var |>.contains l.var)
          . rfl
          . exfalso; rw [List.contains_eq_mem, decide_eq_true_eq] at hc; exact hnm_u hc
        have huv := univValue_append_of_prefix Phi alpha hlen rho l.var
        have hct : (((Phi.pref.take alpha.length).filter
            (fun d => decide (d.q = .univ))).map QDecl.var |>.contains l.var) = false := by
          cases hc : (((Phi.pref.take alpha.length).filter
              (fun d => decide (d.q = .univ))).map QDecl.var |>.contains l.var)
          . rfl
          . exfalso; rw [List.contains_eq_mem, decide_eq_true_eq] at hc; exact hnm_u hc
        rw [hct, ite_false_of (by simp)] at huv
        exact Exists.intro l (And.intro hl (by rw [huv]; exact hmatch))

private theorem take_append_add_nat {a : Type _} (xs ys : List a) (k : Nat) :
    (xs ++ ys).take (xs.length + k) = xs ++ ys.take k := by
  rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _)]
  have hsub : xs.length + k - xs.length = k := by omega
  rw [hsub]

private theorem take_append_of_le_left {a : Type _} (xs ys : List a) (k : Nat)
    (hle : k <= xs.length) :
    (xs ++ ys).take k = xs.take k := by
  rw [List.take_append_of_le_length hle]

/-- **Lemma 1 (Appendix A):** For any valid prenex QBF `Phi` and prefix assignment
`alpha` assigning the first `alpha.length <= Phi.pref.length` variables, `exp(Phi[alpha])`
and `phi_sigma /\ tau^[sigma]` are equisatisfiable, where `sigma = alpha|_U` and
`tau = alpha|_E`. -/
theorem lemma1_exp_restrict_equisatisfiable (Phi : QBF) (alpha : List Bool)
    (hval : IsValidQBF Phi) (hlen : alpha.length <= Phi.pref.length) :
    (expPhi (Phi.restrict alpha)).Sat <->
      (expSlice Phi (splitPrefixAssign Phi.pref alpha).1 ++
        tauAnnClauses Phi (splitPrefixAssign Phi.pref alpha).1
          (splitPrefixAssign Phi.pref alpha).2).Sat := by
  let sigma := (splitPrefixAssign Phi.pref alpha).1
  let tau := (splitPrefixAssign Phi.pref alpha).2
  have hn : Phi.prefVars.Nodup := hval.1
  have hlen_sum : sigma.length + (Phi.restrict alpha).univCount = Phi.univCount :=
    sigma_length_add_restrict_univCount Phi alpha hlen
  constructor
  . intro hsat
    match hsat with
    | Exists.intro eta_r heta_r =>
      let eta : AnnVar -> Bool := fun av =>
        match lookupPrefixVal Phi.pref alpha av.var with
        | some b => b
        | none => eta_r { var := av.var, ann := av.ann.drop sigma.length }
      refine Exists.intro eta ?_
      dsimp only [AnnCNF.eval]
      rw [List.all_append, Bool.and_eq_true]
      refine And.intro ?_ ?_
      . change AnnCNF.eval eta (expSlice Phi sigma) = true
        rw [eval_expSlice_eq_true_iff]
        intro theta htheta hcomp C hC hsatC
        have htake : theta.take sigma.length = sigma := by
          dsimp only [compatPrefix] at hcomp
          exact beq_iff_eq.mp hcomp
        let rho := theta.drop sigma.length
        have htheta_eq : theta = sigma ++ rho := by
          have hs := List.take_append_drop sigma.length theta
          rw [htake] at hs
          exact hs.symm
        have hrho_len : rho.length = (Phi.restrict alpha).univCount := by
          have htlen := congrArg List.length htheta_eq
          rw [htheta, List.length_append] at htlen
          omega
        rw [htheta_eq] at hsatC
        rw [htheta_eq]
        cases hrest : restrictClauseByAlpha Phi.pref alpha C with
        | none =>
          dsimp only [restrictClauseByAlpha] at hrest
          split at hrest
          . rename_i hany
            rw [List.any_eq_true] at hany
            match hany with
            | Exists.intro l (And.intro hl hmatch) =>
              cases hlu : lookupPrefixVal Phi.pref alpha l.var with
              | none => rw [hlu] at hmatch; cases hmatch
              | some b =>
                rw [hlu] at hmatch
                have hbp : b = l.pos := beq_iff_eq.mp hmatch
                have hspec := lookupPrefixVal_some_spec Phi.pref alpha hn hlen l.var b hlu
                match hspec with
                | Exists.intro d (And.intro hmd (And.intro hdv (And.intro hu _))) =>
                  cases hqd : d.q
                  . have huv := univValue_append_of_prefix Phi alpha hlen rho l.var
                    have hmemu : Membership.mem
                        (((Phi.pref.take alpha.length).filter
                          (fun d => decide (d.q = .univ))).map QDecl.var) l.var :=
                      List.mem_map.mpr (Exists.intro d
                        (And.intro (List.mem_filter.mpr (And.intro hmd (by simp [hqd]))) hdv))
                    have hct : (((Phi.pref.take alpha.length).filter
                        (fun d => decide (d.q = .univ))).map QDecl.var |>.contains l.var) =
                        true := by
                      rw [List.contains_eq_mem, decide_eq_true_eq]; exact hmemu
                    rw [hct, ite_true_of rfl, hu hqd] at huv
                    have hsat_true : clauseSatByUniv Phi (sigma ++ rho) C = true := by
                      dsimp only [clauseSatByUniv]
                      rw [List.any_eq_true]
                      exact Exists.intro l (And.intro hl (by rw [huv]; exact hmatch))
                    rw [hsatC] at hsat_true
                    cases hsat_true
                  . have he : Phi.isExist l.var = true := by
                      dsimp only [QBF.isExist]
                      rw [List.contains_eq_mem, decide_eq_true_eq, mem_existVars_iff]
                      exact Exists.intro d (And.intro (List.mem_of_mem_take hmd) (And.intro hqd hdv))
                    dsimp only [AnnClause.eval, instClause]
                    rw [List.any_eq_true]
                    refine Exists.intro
                      { av := { var := l.var
                              , ann := (sigma ++ rho).take (Phi.univBeforeCount l.var) }
                      , pos := l.pos }
                      (And.intro ?_ ?_)
                    . rw [List.mem_map]
                      exact Exists.intro l (And.intro (List.mem_filter.mpr (And.intro hl he)) rfl)
                    . dsimp only [AnnLit.eval, eta]
                      rw [hlu, hbp]
                      cases l.pos <;> rfl
          . cases hrest
        | some C' =>
          have hC' : Membership.mem (Phi.restrict alpha).matrix C' := by
            dsimp only [QBF.restrict]
            exact List.mem_filterMap.mpr (Exists.intro C (And.intro hC hrest))
          have hsatC' : clauseSatByUniv (Phi.restrict alpha) rho C' = false := by
            rw [<- clauseSatByUniv_of_prefix_append Phi alpha hn hlen rho C C' hrest]
            exact hsatC
          have hr_eval := (eval_expPhi_eq_true_iff (Phi.restrict alpha) eta_r).mp heta_r
            rho hrho_len C' hC' hsatC'
          dsimp only [AnnClause.eval, instClause] at hr_eval
          dsimp only [AnnClause.eval, instClause]
          rw [List.any_eq_true] at hr_eval
          rw [List.any_eq_true]
          match hr_eval with
          | Exists.intro al (And.intro hal heval) =>
            rw [List.mem_map] at hal
            match hal with
            | Exists.intro l (And.intro hl heq) =>
              subst heq
              have hl_filt := List.mem_filter.mp hl
              have hlC' : Membership.mem C' l := hl_filt.1
              have hle' : (Phi.restrict alpha).isExist l.var = true := hl_filt.2
              have hnone : lookupPrefixVal Phi.pref alpha l.var = none := by
                dsimp only [restrictClauseByAlpha] at hrest
                split at hrest
                . cases hrest
                . injection hrest with hCeq
                  rw [<- hCeq] at hlC'
                  cases hlu : lookupPrefixVal Phi.pref alpha l.var with
                  | none => rfl
                  | some _ =>
                    have hf := (List.mem_filter.mp hlC').2
                    rw [hlu] at hf
                    cases hf
              have hnm : Not (Membership.mem ((Phi.pref.take alpha.length).map QDecl.var) l.var) :=
                (lookupPrefixVal_none_iff Phi.pref alpha hlen l.var).mp hnone
              have hlC : Membership.mem C l := by
                dsimp only [restrictClauseByAlpha] at hrest
                split at hrest
                . cases hrest
                . injection hrest with hCeq
                  rw [<- hCeq] at hlC'
                  exact (List.mem_filter.mp hlC').1
              have hle : Phi.isExist l.var = true := by
                rw [<- isExist_restrict_of_not_mem Phi alpha l.var hnm]
                exact hle'
              refine Exists.intro
                { av := { var := l.var
                        , ann := (sigma ++ rho).take (Phi.univBeforeCount l.var) }
                , pos := l.pos }
                (And.intro ?_ ?_)
              . rw [List.mem_map]
                exact Exists.intro l (And.intro (List.mem_filter.mpr (And.intro hlC hle)) rfl)
              . have hubc := univBeforeCount_suffix_eq Phi alpha hlen l.var hnm
                dsimp only [AnnLit.eval] at heval
                dsimp only [AnnLit.eval, eta]
                rw [hnone, hubc, take_append_add_nat]
                have hdrop :
                    (sigma ++ rho.take ((Phi.restrict alpha).univBeforeCount l.var)).drop sigma.length =
                      rho.take ((Phi.restrict alpha).univBeforeCount l.var) := by
                  simp
                rw [hdrop]
                exact heval
      . dsimp only [tauAnnClauses]
        rw [List.all_eq_true]
        intro c hc
        rw [List.mem_map] at hc
        match hc with
        | Exists.intro p (And.intro hp heq) =>
          subst heq
          have hspec := mem_tau_implies_lookupPrefixVal Phi.pref alpha hn p.1 p.2 hp
          dsimp only [AnnClause.eval, List.any_cons, AnnLit.eval, eta]
          rw [hspec.1]
          cases p.2 <;> rfl
  . intro hsat
    match hsat with
    | Exists.intro eta heta =>
      dsimp only [AnnCNF.eval] at heta
      rw [List.all_append, Bool.and_eq_true] at heta
      have heta_sl := heta.1
      have heta_tau := heta.2
      let eta_r : AnnVar -> Bool := fun av => eta { var := av.var, ann := sigma ++ av.ann }
      refine Exists.intro eta_r ?_
      rw [eval_expPhi_eq_true_iff]
      intro rho hrho C' hC' hsatC'
      dsimp only [QBF.restrict] at hC'
      rw [List.mem_filterMap] at hC'
      match hC' with
      | Exists.intro C (And.intro hC hrest) =>
        let theta := sigma ++ rho
        have htheta_len : theta.length = Phi.univCount := by
          dsimp only [theta]; rw [List.length_append, hrho]; exact hlen_sum
        have hcomp : compatPrefix theta sigma = true := compatPrefix_append_self sigma rho
        have hsatC : clauseSatByUniv Phi theta C = false := by
          dsimp only [theta]
          rw [clauseSatByUniv_of_prefix_append Phi alpha hn hlen rho C C' hrest]
          exact hsatC'
        have hsl_eval := (eval_expSlice_eq_true_iff Phi sigma eta).mp heta_sl
          theta htheta_len hcomp C hC hsatC
        dsimp only [AnnClause.eval, instClause] at hsl_eval
        dsimp only [AnnClause.eval, instClause]
        rw [List.any_eq_true] at hsl_eval
        rw [List.any_eq_true]
        match hsl_eval with
        | Exists.intro al (And.intro hal heval) =>
          rw [List.mem_map] at hal
          match hal with
          | Exists.intro l (And.intro hl heq) =>
            subst heq
            have hl_filt := List.mem_filter.mp hl
            have hlC : Membership.mem C l := hl_filt.1
            have hle : Phi.isExist l.var = true := hl_filt.2
            cases hlu : lookupPrefixVal Phi.pref alpha l.var with
            | some b =>
              have hspec := lookupPrefixVal_some_spec Phi.pref alpha hn hlen l.var b hlu
              match hspec with
              | Exists.intro d (And.intro hmd (And.intro hdv (And.intro _ he_tau))) =>
                have hqd : d.q = .exist := by
                  cases hq : d.q
                  . exfalso
                    have hu : Membership.mem Phi.univVars l.var :=
                      (mem_univVars_iff Phi l.var).mpr (Exists.intro d
                        (And.intro (List.mem_of_mem_take hmd) (And.intro hq hdv)))
                    exact not_isUniv_of_exist hn hle hu
                  . rfl
                have hmtau : Membership.mem tau (l.var, b) := he_tau hqd
                have hmem_c : Membership.mem (tauAnnClauses Phi sigma tau)
                    [{ av := { var := l.var
                             , ann := sigma.take (Phi.univBeforeCount l.var) }
                     , pos := b }] :=
                  List.mem_map.mpr (Exists.intro (l.var, b) (And.intro hmtau rfl))
                have hc_eval := (List.all_eq_true.mp heta_tau) _ hmem_c
                have hm1 : Membership.mem ((Phi.pref.take alpha.length).map QDecl.var) l.var :=
                  List.mem_map.mpr (Exists.intro d (And.intro hmd hdv))
                have hpref_le := univBeforeCount_prefix_le Phi alpha hlen l.var hm1
                have htake_eq : theta.take (Phi.univBeforeCount l.var) =
                    sigma.take (Phi.univBeforeCount l.var) :=
                  take_append_of_le_left sigma rho (Phi.univBeforeCount l.var) hpref_le
                dsimp only [AnnClause.eval, List.any_cons, List.any_nil, Bool.or_false,
                  AnnLit.eval] at hc_eval
                dsimp only [AnnLit.eval] at heval
                rw [htake_eq] at heval
                have hbp : b = l.pos := by
                  cases b <;> cases hp : l.pos <;> simp_all
                exfalso
                dsimp only [restrictClauseByAlpha] at hrest
                split at hrest
                . cases hrest
                . rename_i hno
                  apply hno
                  rw [List.any_eq_true]
                  exact Exists.intro l (And.intro hlC (by rw [hlu, hbp]; simp))
            | none =>
              have hnm : Not (Membership.mem ((Phi.pref.take alpha.length).map QDecl.var) l.var) :=
                (lookupPrefixVal_none_iff Phi.pref alpha hlen l.var).mp hlu
              have hlC' : Membership.mem C' l := by
                dsimp only [restrictClauseByAlpha] at hrest
                split at hrest
                . cases hrest
                . injection hrest with hCeq
                  rw [<- hCeq]
                  exact List.mem_filter.mpr (And.intro hlC (by simp [hlu]))
              have hle' : (Phi.restrict alpha).isExist l.var = true := by
                rw [isExist_restrict_of_not_mem Phi alpha l.var hnm]
                exact hle
              refine Exists.intro
                { av := { var := l.var
                        , ann := rho.take ((Phi.restrict alpha).univBeforeCount l.var) }
                , pos := l.pos }
                (And.intro ?_ ?_)
              . rw [List.mem_map]
                exact Exists.intro l (And.intro (List.mem_filter.mpr (And.intro hlC' hle')) rfl)
              . have hubc := univBeforeCount_suffix_eq Phi alpha hlen l.var hnm
                dsimp only [AnnLit.eval, eta_r] at heval
                dsimp only [AnnLit.eval, eta_r]
                dsimp only [theta] at heval
                rw [hubc, take_append_add_nat] at heval
                exact heval

end PNP.Slivovsky24
