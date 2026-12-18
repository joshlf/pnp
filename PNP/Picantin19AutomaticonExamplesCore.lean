/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Picantin19AutomaticonBridgeTheorem

/-!
# Certified Automaticon Examples and Counterexamples (Picantin 2019)

This module constructs pure-Init (`ml = 0`), zero-black-box certifications and
negative controls for the benchmark semigroup and monoid families in Section 5 of
Matthieu Picantin, *"Automatic Semigroups vs Automaton Semigroups"*
(*ICALP 2019*, LIPIcs Vol. 132, Art. 124, pp. 124:1-124:15,
`doi:10.4230/LIPIcs.ICALP.2019.124`; full version `arXiv:1609.09364v5`,
`doi:10.48550/arXiv.1609.09364`):

1. **Finite Monoids and `Z / 3 Z` (`Example 16`):**
   - Generic breadth-`(3, 2)` quadratic normalisation `n(a, b) = (1, a * b)` for any
     monoid `M`, yielding an explicit `MonoidIso` between `<M_{Q,N}>_+^1` and `M`,
     residual finiteness, and right-automaticity; specialized to `J = Z / 3 Z`.
2. **Bicyclic Monoid `B = <a, b | a b = 1>` (`Example 17`):**
   - Direct canonical `QuadNorm` (`1^r b^p a^q`) with `CondOne`, exact `CondDiamond`
     failure on `(a, a, b)` and `(b, a, b)`, sharp breadth `(3, 4)`, separating Mealy
     action `sigma_{ab}(a) = 1 != a = sigma_{11}(a)`, and a zero-black-box proof via
     `LhoteMS19.powSucc_idempExp_idem` that `B` is NOT residually finite (hence
     isomorphic to no automaton monoid over any finite Mealy automaton).
3. **Baumslag-Solitar Monoid `BS^+(1, 0) = <a, b | a b = a>` (`Example 18`):**
   - Certified `CondOne`, `CondDiamond`, sharp breadth `(3, 3)`, `MonoidIso`,
     residual finiteness, and right-automaticity.
4. **Malcev's Cancellative Non-Group-Embeddable Monoid `T` (`Example 21`):**
   - Adjoined-unit formulation on `|Q| = 9` generators with `CondOne`, `CondDiamond`,
     sharp breadth `(3, 3)`, defining relations, and `[a, d'] != [c, b']` separation.
5. **Rank-2 Plactic Monoid `P_2` (`Example 22`):**
   - Explicit refutation of the published raw rule `n(1 x) = x 1` (failing
     idempotence on `(b, a)`, failing `CondOne` on all 3 non-units, and failing
     `CondDiamond` on 9 triples), alongside the repaired rule `n(x 1) = 1 x` with
     `CondOne`, `CondDiamond`, sharp breadth `(3, 3)`, plactic relations, and
     non-cancellativity witnesses.
6. **Three-Strand Braid Monoid `B_3^+` (`Example 23`):**
   - Six Garside simple elements `{1, s1, s2, s12, s21, delta}` with `CondOne`,
     `CondDiamond`, sharp breadth `(3, 3)`, braid relation `s1 s2 s1 = s2 s1 s2`,
     and Thurston/Mealy transition checks.
7. **Maximal 3-Generator Breadth Semigroup `W` (`Example 24`):**
   - Exact `(11, 10)` stabilization on `Q^3` (tight on `[c, b, a]`), `CondDiamond`
     failure, and an explicit proof that zero length-4 words over `{a, b, c}` are
     `AdjNormal`, proving no `QuadNorm` extends `n2W`.
-/

set_option autoImplicit false

namespace PNP.Picantin19

/-! ## Section 1: Finite Exhaustive Checkers and Generic Extension Helpers -/

/-- Decidable universal pair checker over a finite list `elems`. -/
def checkAllPairsBool {Q : Type} (elems : List Q) (p : Q -> Q -> Bool) : Bool :=
  elems.all (fun a => elems.all (fun b => p a b))

/-- Extract universal pair validity from `checkAllPairsBool` under `FinType`. -/
theorem forall_pairs_of_checkAllPairsBool {Q : Type} [F : LhoteMS19.FinType Q]
    (p : Q -> Q -> Bool) (h : checkAllPairsBool F.elems p = true) :
    forall a b : Q, p a b = true := by
  intro a b
  dsimp only [checkAllPairsBool] at h
  have h1 := (List.all_eq_true.mp h) a (F.complete a)
  exact (List.all_eq_true.mp h1) b (F.complete b)

/-- Decidable universal triple checker over a finite list `elems`. -/
def checkAllTriplesBool {Q : Type} (elems : List Q) (p : Q -> Q -> Q -> Bool) : Bool :=
  elems.all (fun a => elems.all (fun b => elems.all (fun c => p a b c)))

/-- Extract universal triple validity from `checkAllTriplesBool` under `FinType`. -/
theorem forall_triples_of_checkAllTriplesBool {Q : Type} [F : LhoteMS19.FinType Q]
    (p : Q -> Q -> Q -> Bool) (h : checkAllTriplesBool F.elems p = true) :
    forall a b c : Q, p a b c = true := by
  intro a b c
  dsimp only [checkAllTriplesBool] at h
  have h1 := (List.all_eq_true.mp h) a (F.complete a)
  have h2 := (List.all_eq_true.mp h1) b (F.complete b)
  exact (List.all_eq_true.mp h2) c (F.complete c)

/-- Decidable adjacency-normality check on words `List Q`. -/
def adjNormalBool {Q : Type} [DecidableEq Q] (n2 : Q -> Q -> Prod Q Q) : List Q -> Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (n2 a b = (a, b)) && adjNormalBool n2 (b :: rest)

/-- `adjNormalBool n2 w = true` characterizes `AdjNormal n2 w`. -/
theorem adjNormalBool_eq_true {Q : Type} [DecidableEq Q] (n2 : Q -> Q -> Prod Q Q) :
    forall w : List Q, adjNormalBool n2 w = true <-> AdjNormal n2 w
  | [] => by simp [adjNormalBool, AdjNormal]
  | [_] => by simp [adjNormalBool, AdjNormal]
  | a :: b :: rest => by
      simp only [adjNormalBool, Bool.and_eq_true, decide_eq_true_eq, AdjNormal]
      have ih := adjNormalBool_eq_true n2 (b :: rest)
      constructor
      . intro h; exact And.intro h.1 (ih.mp h.2)
      . intro h; exact And.intro h.1 (ih.mpr h.2)

/-- Derive `CondDiamond n2` from pairwise idempotence and the 3-step equality `n212 = n121`. -/
theorem condDiamond_of_idem_n212 {Q : Type} (n2 : Q -> Q -> Prod Q Q)
    (hidem : forall a b : Q, n2 (n2 a b).1 (n2 a b).2 = n2 a b)
    (heq : forall a b c : Q, n212 n2 a b c = n121 n2 a b c) : CondDiamond n2 where
  idem := hidem
  eq_2121 a b c := by
    have hstep1 : forall t : Prod Q (Prod Q Q),
        step1 n2 (step1 n2 t.1 t.2.1 t.2.2).1 (step1 n2 t.1 t.2.1 t.2.2).2.1
          (step1 n2 t.1 t.2.1 t.2.2).2.2 = step1 n2 t.1 t.2.1 t.2.2 := by
      intro t
      change (let p := n2 (n2 t.1 t.2.1).1 (n2 t.1 t.2.1).2; (p.1, (p.2, t.2.2))) =
        (let p := n2 t.1 t.2.1; (p.1, (p.2, t.2.2)))
      rw [hidem t.1 t.2.1]
    have h121_idem : step1 n2 (n121 n2 a b c).1 (n121 n2 a b c).2.1 (n121 n2 a b c).2.2 =
        n121 n2 a b c := by
      dsimp only [n121]
      exact hstep1 _
    change n121 n2 a b c = step1 n2 (n212 n2 a b c).1 (n212 n2 a b c).2.1 (n212 n2 a b c).2.2
    rw [heq a b c, h121_idem]
  eq_1212 a b c := by
    have hstep2 : forall t : Prod Q (Prod Q Q),
        step2 n2 (step2 n2 t.1 t.2.1 t.2.2).1 (step2 n2 t.1 t.2.1 t.2.2).2.1
          (step2 n2 t.1 t.2.1 t.2.2).2.2 = step2 n2 t.1 t.2.1 t.2.2 := by
      intro t
      change (let p := n2 (n2 t.2.1 t.2.2).1 (n2 t.2.1 t.2.2).2; (t.1, (p.1, p.2))) =
        (let p := n2 t.2.1 t.2.2; (t.1, (p.1, p.2)))
      rw [hidem t.2.1 t.2.2]
    have h212_idem : step2 n2 (n212 n2 a b c).1 (n212 n2 a b c).2.1 (n212 n2 a b c).2.2 =
        n212 n2 a b c := by
      dsimp only [n212]
      exact hstep2 _
    change n121 n2 a b c = step2 n2 (n121 n2 a b c).1 (n121 n2 a b c).2.1 (n121 n2 a b c).2.2
    rw [<- heq a b c, h212_idem]

private theorem normRTL_triple_eq_n121 {Q : Type} (n2 : Q -> Q -> Prod Q Q) (a b c : Q) :
    normRTL n2 [a, b, c] = [(n121 n2 a b c).1, (n121 n2 a b c).2.1, (n121 n2 a b c).2.2] := rfl

private theorem applySeq_alt121_3 {Q : Type} (n2 : Q -> Q -> Prod Q Q) (a b c : Q) :
    applySeq n2 (alt121Pos 3) [a, b, c] =
      [(n121 n2 a b c).1, (n121 n2 a b c).2.1, (n121 n2 a b c).2.2] := rfl

private theorem applySeq_alt212_3 {Q : Type} (n2 : Q -> Q -> Prod Q Q) (a b c : Q) :
    applySeq n2 (alt212Pos 3) [a, b, c] =
      [(n212 n2 a b c).1, (n212 n2 a b c).2.1, (n212 n2 a b c).2.2] := rfl

private theorem applySeq_alt121_2 {Q : Type} (n2 : Q -> Q -> Prod Q Q) (a b c : Q) :
    let t := step2 n2 (step1 n2 a b c).1 (step1 n2 a b c).2.1 (step1 n2 a b c).2.2
    applySeq n2 (alt121Pos 2) [a, b, c] = [t.1, t.2.1, t.2.2] := rfl

/-- When `n212 = n121`, `QuadNorm.ofCondDiamond n2 hd` has breadth `(3, 3)`. -/
theorem hasBreadth_3_3_of_n212_eq_n121 {Q : Type} (n2 : Q -> Q -> Prod Q Q)
    (hd : CondDiamond n2)
    (heq : forall a b c : Q, n212 n2 a b c = n121 n2 a b c) :
    HasBreadth (QuadNorm.ofCondDiamond n2 hd) 3 3 := by
  intro a b c
  have hn : (QuadNorm.ofCondDiamond n2 hd).n [a, b, c] =
      [(n121 n2 a b c).1, (n121 n2 a b c).2.1, (n121 n2 a b c).2.2] :=
    normRTL_triple_eq_n121 n2 a b c
  have hn2 : n2Pair (QuadNorm.ofCondDiamond n2 hd).toNormalisation = n2 := rfl
  rw [hn2, hn]
  refine And.intro (Exists.intro 3 (And.intro (Nat.le_refl 3) ?_))
    (Exists.intro 3 (And.intro (Nat.le_refl 3) ?_))
  . rw [applySeq_alt212_3, heq a b c]
  . exact applySeq_alt121_3 n2 a b c

/-- When `n212 = n121` and `n_{12} = n_{121}`, `QuadNorm.ofCondDiamond n2 hd` has breadth `(3, 2)`. -/
theorem hasBreadth_3_2_of_n212_n12_eq_n121 {Q : Type} (n2 : Q -> Q -> Prod Q Q)
    (hd : CondDiamond n2)
    (heq212 : forall a b c : Q, n212 n2 a b c = n121 n2 a b c)
    (heq12 : forall a b c : Q,
      step2 n2 (step1 n2 a b c).1 (step1 n2 a b c).2.1 (step1 n2 a b c).2.2 = n121 n2 a b c) :
    HasBreadth (QuadNorm.ofCondDiamond n2 hd) 3 2 := by
  intro a b c
  have hn : (QuadNorm.ofCondDiamond n2 hd).n [a, b, c] =
      [(n121 n2 a b c).1, (n121 n2 a b c).2.1, (n121 n2 a b c).2.2] :=
    normRTL_triple_eq_n121 n2 a b c
  have hn2 : n2Pair (QuadNorm.ofCondDiamond n2 hd).toNormalisation = n2 := rfl
  rw [hn2, hn]
  refine And.intro (Exists.intro 3 (And.intro (Nat.le_refl 3) ?_))
    (Exists.intro 2 (And.intro (Nat.le_refl 2) ?_))
  . rw [applySeq_alt212_3, heq212 a b c]
  . rw [applySeq_alt121_2, heq12 a b c]

/-- If no word of length `w0.length` is `AdjNormal n2`, then no `QuadNorm Q` can extend `n2`. -/
theorem no_quadNorm_of_no_adjNormal_of_len {Q : Type} (n2 : Q -> Q -> Prod Q Q)
    (w0 : List Q) (hno : forall w : List Q, w.length = w0.length -> Not (AdjNormal n2 w)) :
    Not (Exists fun N : QuadNorm Q => n2Pair N.toNormalisation = n2) := by
  intro hex
  match hex with
  | Exists.intro N hn2 =>
    have hadj : AdjNormal n2 (N.n w0) := by
      rw [<- hn2]
      exact (N.normal_iff_factors (N.n w0)).mp (N.idem w0)
    exact hno (N.n w0) (N.len w0) hadj

/-- `MonoidIso` transfers `ResiduallyFiniteMonoid`. -/
theorem residuallyFiniteMonoid_of_iso {M1 M2 : Type}
    [Baudru21.MonoidStr M1] [Baudru21.MonoidStr M2]
    (iso : MonoidIso M1 M2) (hrf : ResiduallyFiniteMonoid M2) :
    ResiduallyFiniteMonoid M1 := by
  intro x y hne
  have hne2 : Not (iso.toFun x = iso.toFun y) := fun h =>
    hne ((iso.left_inv x).symm.trans ((congrArg iso.invFun h).trans (iso.left_inv y)))
  match hrf (iso.toFun x) (iso.toFun y) hne2 with
  | Exists.intro S (Exists.intro phi (And.intro hhom hsep)) =>
    refine Exists.intro S (Exists.intro (fun z => phi (iso.toFun z)) (And.intro ?_ hsep))
    intro a b
    dsimp only
    rw [iso.map_mul a b]
    exact hhom (iso.toFun a) (iso.toFun b)

/-! ## Section 2: Example 16 - Finite Monoids and Concrete `Z / 3 Z` -/

/-- Length-two quadratic rule `n2(a, b) = (1, a * b)` for any monoid `M`. -/
def n2Finite (M : Type) [Baudru21.MonoidStr M] (a b : M) : Prod M M :=
  (Baudru21.MonoidStr.one, Baudru21.MonoidStr.mul a b)

/-- `n2Finite M` satisfies `CondOne` with `Baudru21.MonoidStr.one`. -/
theorem condOne_finite (M : Type) [Baudru21.MonoidStr M] :
    CondOne (n2Finite M) Baudru21.MonoidStr.one := by
  intro q
  exact And.intro
    (Prod.ext rfl (Baudru21.MonoidStr.one_mul q))
    (Prod.ext rfl (Baudru21.MonoidStr.mul_one q))

/-- `n2Finite M` satisfies `CondDiamond` for every monoid `M`. -/
theorem condDiamond_finite (M : Type) [Baudru21.MonoidStr M] :
    CondDiamond (n2Finite M) := by
  apply condDiamond_of_idem_n212 (n2Finite M)
  . intro a b
    exact Prod.ext rfl (Baudru21.MonoidStr.one_mul (Baudru21.MonoidStr.mul a b))
  . intro a b c
    dsimp only [n212, n121, step2, step1, n2Finite]
    rw [Baudru21.MonoidStr.one_mul, Baudru21.MonoidStr.mul_one, Baudru21.MonoidStr.mul_assoc]

/-- Canonical `QuadNorm M` for any monoid `M` via `n2Finite M`. -/
def normFinite (M : Type) [Baudru21.MonoidStr M] : QuadNorm M :=
  QuadNorm.ofCondDiamond (n2Finite M) (condDiamond_finite M)

/-- `CondOneN` witness for `normFinite M`. -/
theorem condOneN_finite (M : Type) [Baudru21.MonoidStr M] :
    CondOneN (normFinite M).toNormalisation Baudru21.MonoidStr.one :=
  condOne_finite M

/-- `CondDiamond` witness for `n2Pair (normFinite M).toNormalisation`. -/
theorem condDiamondN_finite (M : Type) [Baudru21.MonoidStr M] :
    CondDiamond (n2Pair (normFinite M).toNormalisation) :=
  condDiamond_finite M

/-- Every monoid `M` admits breadth `(3, 2)` under `normFinite M` (`Example 16`, Figure 11). -/
theorem breadth_finite (M : Type) [Baudru21.MonoidStr M] :
    HasBreadth (normFinite M) 3 2 := by
  apply hasBreadth_3_2_of_n212_n12_eq_n121 (n2Finite M) (condDiamond_finite M)
  . intro a b c
    dsimp only [n212, n121, step2, step1, n2Finite]
    rw [Baudru21.MonoidStr.one_mul, Baudru21.MonoidStr.mul_one, Baudru21.MonoidStr.mul_assoc]
  . intro a b c
    dsimp only [n121, step2, step1, n2Finite]
    rw [Baudru21.MonoidStr.one_mul]

private theorem evalWord_rtlInsert_finite (M : Type) [Baudru21.MonoidStr M] :
    forall (u : List M) (q : M),
      Baudru21.evalWord id (rtlInsert (n2Finite M) u q) =
        Baudru21.MonoidStr.mul (Baudru21.evalWord id u) q
  | [], q => by
      simp only [rtlInsert, rtlSweep, Baudru21.evalWord, id,
        Baudru21.MonoidStr.mul_one, Baudru21.MonoidStr.one_mul]
  | a :: u, q => by
      have ih := evalWord_rtlInsert_finite M u q
      simp only [rtlInsert, rtlSweep, n2Finite, Baudru21.evalWord, id] at ih |-
      rw [Baudru21.MonoidStr.one_mul, Baudru21.MonoidStr.mul_assoc, ih,
        Baudru21.MonoidStr.mul_assoc]

private theorem evalWord_foldl_finite (M : Type) [Baudru21.MonoidStr M] :
    forall (w acc : List M),
      Baudru21.evalWord id (w.foldl (rtlInsert (n2Finite M)) acc) =
        Baudru21.MonoidStr.mul (Baudru21.evalWord id acc) (Baudru21.evalWord id w)
  | [], acc => by simp [Baudru21.evalWord, Baudru21.MonoidStr.mul_one]
  | q :: w, acc => by
      simp only [List.foldl_cons, Baudru21.evalWord, id]
      rw [evalWord_foldl_finite M w (rtlInsert (n2Finite M) acc q),
        evalWord_rtlInsert_finite M acc q, Baudru21.MonoidStr.mul_assoc]

private theorem evalWord_replicate_one (M : Type) [Baudru21.MonoidStr M] :
    forall (r : Nat) (w : List M),
      Baudru21.evalWord id (List.replicate r Baudru21.MonoidStr.one ++ w) = Baudru21.evalWord id w
  | 0, _ => rfl
  | r + 1, w => by
      rw [List.replicate_succ, List.cons_append]
      simp only [Baudru21.evalWord, id, Baudru21.MonoidStr.one_mul]
      exact evalWord_replicate_one M r w

private theorem eqN1_evalWord_singleton (M : Type) [Baudru21.MonoidStr M] :
    forall w : List M,
      EqN1 (normFinite M).toNormalisation Baudru21.MonoidStr.one [Baudru21.evalWord id w] w
  | [] => eqN1_one (normFinite M).toNormalisation Baudru21.MonoidStr.one
  | a :: w => by
      have ih := eqN1_evalWord_singleton M w
      have hstep : EqN1 (normFinite M).toNormalisation Baudru21.MonoidStr.one
          [Baudru21.MonoidStr.mul a (Baudru21.evalWord id w)] [a, Baudru21.evalWord id w] := by
        refine Exists.intro 1 (Exists.intro 0 ?_)
        change normRTL (n2Finite M) [Baudru21.MonoidStr.one,
            Baudru21.MonoidStr.mul a (Baudru21.evalWord id w)] =
          normRTL (n2Finite M) [a, Baudru21.evalWord id w]
        simp only [normRTL, List.foldl_cons, List.foldl_nil, rtlInsert, rtlSweep, n2Finite]
        rw [Baudru21.MonoidStr.one_mul]
      have hcat := eqN1_append_left (normFinite M) Baudru21.MonoidStr.one (condOneN_finite M) [a] ih
      exact eqN1_trans (normFinite M) Baudru21.MonoidStr.one (condOneN_finite M) hstep hcat

/-- Explicit `MonoidIso` identifying `QuotMonoid (normFinite M) 1` with `M`. -/
def quotMonoidFiniteIso (M : Type) [Baudru21.MonoidStr M] :
    MonoidIso (QuotMonoid (normFinite M) Baudru21.MonoidStr.one (condOneN_finite M)) M where
  toFun := Quotient.lift (Baudru21.evalWord id) (fun u v huv => by
    match huv with
    | Exists.intro a (Exists.intro b hab) =>
      have hev := congrArg (Baudru21.evalWord id) hab
      change Baudru21.evalWord id
          (normRTL (n2Finite M) (List.replicate a Baudru21.MonoidStr.one ++ u)) =
        Baudru21.evalWord id
          (normRTL (n2Finite M) (List.replicate b Baudru21.MonoidStr.one ++ v)) at hev
      dsimp only [normRTL] at hev
      rw [evalWord_foldl_finite, evalWord_foldl_finite] at hev
      simp only [Baudru21.evalWord] at hev
      rw [Baudru21.MonoidStr.one_mul, Baudru21.MonoidStr.one_mul, evalWord_replicate_one,
        evalWord_replicate_one] at hev
      exact hev)
  invFun m := Quotient.mk (eqN1Setoid (normFinite M) Baudru21.MonoidStr.one (condOneN_finite M)) [m]
  left_inv x := Quotient.inductionOn x (fun w =>
    Quotient.sound (eqN1_evalWord_singleton M w))
  right_inv m := by
    change Baudru21.evalWord id [m] = m
    simp [Baudru21.evalWord, id, Baudru21.MonoidStr.mul_one]
  map_one := rfl
  map_mul x y := by
    induction x using Quotient.ind with
    | _ u =>
      induction y using Quotient.ind with
      | _ v =>
        exact Baudru21.evalWord_append id u v

/-- Every finite monoid `M` is isomorphic to `<M_{M,N}>_+^1`. -/
def automatonMonoidFiniteIso (M : Type) [Baudru21.MonoidStr M] :
    MonoidIso (AutomatonMonoid (mealyOfNorm (normFinite M).toNormalisation)) M :=
  let iso1 := theorem12_monoidIso (normFinite M) Baudru21.MonoidStr.one
    (condOneN_finite M) (condDiamondN_finite M)
  let iso2 := quotMonoidFiniteIso M
  { toFun := fun x => iso2.toFun (iso1.toFun x)
    invFun := fun m => iso1.invFun (iso2.invFun m)
    left_inv := fun x => by
      change iso1.invFun (iso2.invFun (iso2.toFun (iso1.toFun x))) = x
      rw [iso2.left_inv, iso1.left_inv]
    right_inv := fun m => by
      change iso2.toFun (iso1.toFun (iso1.invFun (iso2.invFun m))) = m
      rw [iso1.right_inv, iso2.right_inv]
    map_one := by
      change iso2.toFun (iso1.toFun Baudru21.MonoidStr.one) = Baudru21.MonoidStr.one
      rw [iso1.map_one, iso2.map_one]
    map_mul := fun a b => by
      change iso2.toFun (iso1.toFun (Baudru21.MonoidStr.mul a b)) =
        Baudru21.MonoidStr.mul (iso2.toFun (iso1.toFun a)) (iso2.toFun (iso1.toFun b))
      rw [iso1.map_mul, iso2.map_mul] }

/-- Cyclic group `Z / 3 Z` as a concrete 3-element monoid (`Example 16`). -/
inductive Z3Gen : Type
  | one
  | genA
  | genB
  deriving DecidableEq

/-- `FinType` instance on `Z3Gen`. -/
instance instFinTypeZ3Gen : LhoteMS19.FinType Z3Gen where
  elems := [.one, .genA, .genB]
  nodup := by decide
  complete x := by cases x <;> decide

/-- `FinAlpha` instance on `Z3Gen`. -/
instance instFinAlphaZ3Gen : Baudru21.FinAlpha Z3Gen :=
  finAlphaOfFinType instFinTypeZ3Gen

/-- Group multiplication on `Z3Gen` (`Z / 3 Z`). -/
def z3Mul : Z3Gen -> Z3Gen -> Z3Gen
  | .one, y => y
  | x, .one => x
  | .genA, .genA => .genB
  | .genA, .genB => .one
  | .genB, .genA => .one
  | .genB, .genB => .genA

/-- `MonoidStr` instance on `Z3Gen`. -/
instance instMonoidZ3Gen : Baudru21.MonoidStr Z3Gen where
  one := .one
  mul := z3Mul
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl

/-- Canonical quadratic normalisation `normZ3` on `Z / 3 Z`. -/
def normZ3 : QuadNorm Z3Gen := normFinite Z3Gen

/-- `CondOneN` witness for `normZ3`. -/
theorem condOneN_z3 : CondOneN normZ3.toNormalisation .one :=
  condOne_finite Z3Gen

/-- `CondDiamond` witness for `n2Pair normZ3.toNormalisation`. -/
theorem condDiamondN_z3 : CondDiamond (n2Pair normZ3.toNormalisation) :=
  condDiamond_finite Z3Gen

/-- **Example 16 (`J = Z / 3 Z`):** `CondOne`, `CondDiamond`, sharp breadth `(3, 2)`,
    isomorphism `<M_{Z/3Z, N}>_+^1 ~= Z / 3 Z`, and residual finiteness. -/
theorem ex16_z3_spec :
    CondOneN normZ3.toNormalisation .one /\
      CondDiamond (n2Pair normZ3.toNormalisation) /\
      HasBreadth normZ3 3 2 /\
      Not (applySeq (n2Pair normZ3.toNormalisation) (alt212Pos 2) [.genA, .one, .one] =
        normZ3.n [.genA, .one, .one]) /\
      Not (applySeq (n2Pair normZ3.toNormalisation) (alt121Pos 1) [.one, .genA, .one] =
        normZ3.n [.one, .genA, .one]) /\
      Nonempty (MonoidIso (AutomatonMonoid (mealyOfNorm normZ3.toNormalisation)) Z3Gen) /\
      ResiduallyFiniteMonoid (QuotMonoid normZ3 .one condOneN_z3) := by
  refine And.intro condOneN_z3
    (And.intro condDiamondN_z3
      (And.intro (breadth_finite Z3Gen)
        (And.intro (fun h => by cases h)
          (And.intro (fun h => by cases h)
            (And.intro (Nonempty.intro (automatonMonoidFiniteIso Z3Gen))
              (corollary13_quotMonoid_residuallyFinite normZ3 .one
                condOneN_z3 condDiamondN_z3))))))

/-! ## Section 3: Example 17 - Bicyclic Monoid `B = <a, b | a b = 1>` -/

/-- Generators `{1, a, b}` for the bicyclic monoid `B = <a, b | a b = 1>`. -/
inductive BicGen : Type
  | one
  | genA
  | genB
  deriving DecidableEq

/-- `FinType` instance on `BicGen`. -/
instance instFinTypeBicGen : LhoteMS19.FinType BicGen where
  elems := [.one, .genA, .genB]
  nodup := by decide
  complete x := by cases x <;> decide

/-- `FinAlpha` instance on `BicGen`. -/
instance instFinAlphaBicGen : Baudru21.FinAlpha BicGen :=
  finAlphaOfFinType instFinTypeBicGen

/-- Length-two quadratic rule for the bicyclic monoid `B`: `n2(a, b) = (1, 1)` and `n2(x, 1) = (1, x)`. -/
def n2Bicyclic : BicGen -> BicGen -> Prod BicGen BicGen
  | .one, y => (.one, y)
  | x, .one => (.one, x)
  | .genA, .genB => (.one, .one)
  | x, y => (x, y)

/-- `n2Bicyclic` satisfies `CondOne` with `.one`. -/
theorem condOne_bicyclic : CondOne n2Bicyclic .one :=
  fun q => by cases q <;> exact And.intro rfl rfl

private def bicStepCount (st : Prod Nat (Prod Nat Nat)) : BicGen -> Prod Nat (Prod Nat Nat)
  | .one => (st.1 + 1, st.2)
  | .genB =>
      match st.2.2 with
      | 0 => (st.1, (st.2.1 + 1, 0))
      | q + 1 => (st.1 + 2, (st.2.1, q))
  | .genA => (st.1, (st.2.1, st.2.2 + 1))

private def bicCount (w : List BicGen) : Prod Nat (Prod Nat Nat) :=
  w.foldl bicStepCount (0, (0, 0))

private def bicFromTriple (t : Prod Nat (Prod Nat Nat)) : List BicGen :=
  List.replicate t.1 .one ++ List.replicate t.2.1 .genB ++ List.replicate t.2.2 .genA

private def bicNorm (w : List BicGen) : List BicGen :=
  bicFromTriple (bicCount w)

private theorem bicStepCount_sum (st : Prod Nat (Prod Nat Nat)) (x : BicGen) :
    (bicStepCount st x).1 + (bicStepCount st x).2.1 + (bicStepCount st x).2.2 =
      st.1 + st.2.1 + st.2.2 + 1 := by
  cases x with
  | one =>
      simp only [bicStepCount]
      rw [Nat.add_right_comm st.1 1 st.2.1, Nat.add_right_comm (st.1 + st.2.1) 1 st.2.2]
  | genA =>
      simp only [bicStepCount, Nat.add_assoc]
  | genB =>
      cases hq : st.2.2 with
      | zero =>
          simp only [bicStepCount, hq]
          simp only [Nat.add_zero, Nat.add_assoc]
      | succ q =>
          simp only [bicStepCount, hq]
          rw [Nat.add_right_comm st.1 2 st.2.1, Nat.add_assoc (st.1 + st.2.1) 2 q,
            Nat.add_comm 2 q, Nat.add_assoc st.1 st.2.1 (q + 2)]
          have hs : q + 2 = (q + 1) + 1 := rfl
          rw [hs, <- Nat.add_assoc st.2.1 (q + 1) 1, <- Nat.add_assoc st.1 (st.2.1 + (q + 1)) 1,
            Nat.add_assoc st.1 st.2.1 (q + 1)]

private theorem bicCount_sum_aux :
    forall (w : List BicGen) (st : Prod Nat (Prod Nat Nat)),
      (w.foldl bicStepCount st).1 + (w.foldl bicStepCount st).2.1 + (w.foldl bicStepCount st).2.2 =
        st.1 + st.2.1 + st.2.2 + w.length
  | [], st => by simp [Nat.add_zero]
  | x :: w, st => by
      simp only [List.foldl_cons, List.length_cons]
      rw [bicCount_sum_aux w (bicStepCount st x), bicStepCount_sum st x, Nat.add_assoc,
        Nat.add_comm 1 w.length]

private theorem bicNorm_length (w : List BicGen) : (bicNorm w).length = w.length := by
  dsimp only [bicNorm, bicFromTriple, bicCount]
  simp only [List.length_append, List.length_replicate]
  simpa using bicCount_sum_aux w (0, (0, 0))

private theorem bicStepCount_n2Bicyclic (st : Prod Nat (Prod Nat Nat)) (a b : BicGen) :
    bicStepCount (bicStepCount st a) b =
      bicStepCount (bicStepCount st (n2Bicyclic a b).1) (n2Bicyclic a b).2 := by
  cases st with
  | mk o pq =>
    cases pq with
    | mk p q =>
      cases a <;> cases b <;> cases q <;> simp only [bicStepCount, n2Bicyclic]

private theorem foldl_bicStepCount_applyPos0 :
    forall (i : Nat) (w : List BicGen) (st : Prod Nat (Prod Nat Nat)),
      (applyPos0 n2Bicyclic i w).foldl bicStepCount st = w.foldl bicStepCount st
  | 0, [], _ => rfl
  | 0, [_], _ => rfl
  | 0, a :: b :: rest, st => by
      simp only [applyPos0, List.foldl_cons]
      rw [<- bicStepCount_n2Bicyclic st a b]
  | _ + 1, [], _ => rfl
  | i + 1, x :: w, st => by
      simp only [applyPos0, List.foldl_cons]
      exact foldl_bicStepCount_applyPos0 i w (bicStepCount st x)

private theorem bicCount_applyPos0 (i : Nat) (w : List BicGen) :
    bicCount (applyPos0 n2Bicyclic i w) = bicCount w :=
  foldl_bicStepCount_applyPos0 i w (0, (0, 0))

private theorem bicCount_applySeq :
    forall (pos : List Nat) (w : List BicGen),
      bicCount (applySeq n2Bicyclic pos w) = bicCount w
  | [], _ => rfl
  | i :: pos, w => by
      simp only [applySeq, List.foldl_cons]
      have ih := bicCount_applySeq pos (applyPos n2Bicyclic i w)
      cases i with
      | zero => exact ih
      | succ k => exact ih.trans (bicCount_applyPos0 k w)

private theorem adjNormal_replicate_same (x : BicGen) (hx : n2Bicyclic x x = (x, x)) :
    forall n : Nat, AdjNormal n2Bicyclic (List.replicate n x)
  | 0 => trivial
  | 1 => trivial
  | n + 2 => by
      rw [List.replicate_succ, List.replicate_succ]
      exact And.intro hx (adjNormal_replicate_same x hx (n + 1))

private theorem adjNormal_append_two {Q : Type} (n2 : Q -> Q -> Prod Q Q) :
    forall (u v : List Q),
      AdjNormal n2 u -> AdjNormal n2 v ->
      (forall a b : Q, u.getLast? = some a -> v.head? = some b -> n2 a b = (a, b)) ->
      AdjNormal n2 (u ++ v)
  | [], _, _, hv, _ => hv
  | [x], [], hu, _, _ => by simpa using hu
  | [x], y :: v, _, hv, hlink => by
      exact And.intro (hlink x y rfl rfl) hv
  | x :: a :: u, v, hu, hv, hlink => by
      have ih := adjNormal_append_two n2 (a :: u) v hu.2 hv (fun a0 b0 ha hb => hlink a0 b0 ha hb)
      exact And.intro hu.1 ih

private theorem mem_of_getLast?_eq_some {alpha : Type} :
    forall (xs : List alpha) (a : alpha), xs.getLast? = some a -> Membership.mem xs a
  | [], _, h => by cases h
  | [x], a, h => by
      have hx : x = a := Option.some.inj h
      rw [hx]
      exact List.mem_cons_self
  | _ :: y :: ys, a, h => by
      have htail : (y :: ys).getLast? = some a := h
      exact List.mem_cons_of_mem _ (mem_of_getLast?_eq_some (y :: ys) a htail)

private theorem getLast?_replicate_mem {alpha : Type} (x a : alpha) (n : Nat)
    (h : (List.replicate n x).getLast? = some a) : a = x :=
  List.eq_of_mem_replicate (mem_of_getLast?_eq_some (List.replicate n x) a h)

private theorem head?_replicate_mem {alpha : Type} (x a : alpha) :
    forall n : Nat, (List.replicate n x).head? = some a -> a = x
  | 0, h => by cases h
  | _ + 1, h => (Option.some.inj h).symm

private theorem bicFromTriple_adjNormal (t : Prod Nat (Prod Nat Nat)) :
    AdjNormal n2Bicyclic (bicFromTriple t) := by
  dsimp only [bicFromTriple]
  have h1 : AdjNormal n2Bicyclic (List.replicate t.1 BicGen.one) :=
    adjNormal_replicate_same .one rfl t.1
  have hb : AdjNormal n2Bicyclic (List.replicate t.2.1 BicGen.genB) :=
    adjNormal_replicate_same .genB rfl t.2.1
  have ha : AdjNormal n2Bicyclic (List.replicate t.2.2 BicGen.genA) :=
    adjNormal_replicate_same .genA rfl t.2.2
  have hba : AdjNormal n2Bicyclic (List.replicate t.2.1 .genB ++ List.replicate t.2.2 .genA) := by
    apply adjNormal_append_two n2Bicyclic _ _ hb ha
    intro x y hx hy
    rw [getLast?_replicate_mem .genB x t.2.1 hx, head?_replicate_mem .genA y t.2.2 hy]
    rfl
  rw [List.append_assoc]
  apply adjNormal_append_two n2Bicyclic _ _ h1 hba
  intro x y hx hy
  rw [getLast?_replicate_mem .one x t.1 hx]
  cases y <;> rfl

private theorem foldl_bicStepCount_one :
    forall (o1 o2 p q : Nat),
      (List.replicate o2 BicGen.one).foldl bicStepCount (o1, (p, q)) = (o1 + o2, (p, q))
  | _, 0, _, _ => rfl
  | o1, o2 + 1, p, q => by
      rw [List.replicate_succ, List.foldl_cons]
      change (List.replicate o2 .one).foldl bicStepCount (o1 + 1, (p, q)) = (o1 + (o2 + 1), (p, q))
      rw [foldl_bicStepCount_one (o1 + 1) o2 p q, Nat.add_assoc, Nat.add_comm 1 o2]

private theorem foldl_bicStepCount_genB :
    forall (o p1 p2 : Nat),
      (List.replicate p2 BicGen.genB).foldl bicStepCount (o, (p1, 0)) = (o, (p1 + p2, 0))
  | _, _, 0 => rfl
  | o, p1, p2 + 1 => by
      rw [List.replicate_succ, List.foldl_cons]
      change (List.replicate p2 .genB).foldl bicStepCount (o, (p1 + 1, 0)) = (o, (p1 + (p2 + 1), 0))
      rw [foldl_bicStepCount_genB o (p1 + 1) p2, Nat.add_assoc, Nat.add_comm 1 p2]

private theorem foldl_bicStepCount_genA :
    forall (o p q1 q2 : Nat),
      (List.replicate q2 BicGen.genA).foldl bicStepCount (o, (p, q1)) = (o, (p, q1 + q2))
  | _, _, _, 0 => rfl
  | o, p, q1, q2 + 1 => by
      rw [List.replicate_succ, List.foldl_cons]
      change (List.replicate q2 .genA).foldl bicStepCount (o, (p, q1 + 1)) = (o, (p, q1 + (q2 + 1)))
      rw [foldl_bicStepCount_genA o p (q1 + 1) q2, Nat.add_assoc, Nat.add_comm 1 q2]

private theorem bicCount_bicFromTriple (t : Prod Nat (Prod Nat Nat)) :
    bicCount (bicFromTriple t) = t := by
  dsimp only [bicCount, bicFromTriple]
  rw [List.foldl_append, List.foldl_append, foldl_bicStepCount_one, foldl_bicStepCount_genB,
    foldl_bicStepCount_genA]
  simp only [Nat.zero_add]

private theorem bic_adjNormal_shape :
    forall w : List BicGen, AdjNormal n2Bicyclic w ->
      Exists fun o : Nat => Exists fun p : Nat => Exists fun q : Nat =>
        w = bicFromTriple (o, (p, q))
  | [] => fun _ => Exists.intro 0 (Exists.intro 0 (Exists.intro 0 rfl))
  | x :: w => fun hadj => by
      have hadj_w : AdjNormal n2Bicyclic w := by
        cases w with | nil => trivial | cons _ _ => exact hadj.2
      match bic_adjNormal_shape w hadj_w with
      | Exists.intro o (Exists.intro p (Exists.intro q hw)) =>
        cases x with
        | one =>
            refine Exists.intro (o + 1) (Exists.intro p (Exists.intro q ?_))
            rw [hw]
            rfl
        | genB =>
            cases o with
            | zero =>
                refine Exists.intro 0 (Exists.intro (p + 1) (Exists.intro q ?_))
                rw [hw]
                rfl
            | succ o' =>
                rw [hw] at hadj
                simp only [bicFromTriple, List.replicate_succ] at hadj
                cases hadj.1
        | genA =>
            cases o with
            | zero =>
                cases p with
                | zero =>
                    refine Exists.intro 0 (Exists.intro 0 (Exists.intro (q + 1) ?_))
                    rw [hw]
                    rfl
                | succ p' =>
                    rw [hw] at hadj
                    simp only [bicFromTriple, List.replicate_succ] at hadj
                    cases hadj.1
            | succ o' =>
                rw [hw] at hadj
                simp only [bicFromTriple, List.replicate_succ] at hadj
                cases hadj.1

private theorem bicNorm_of_adjNormal (w : List BicGen) (hw : AdjNormal n2Bicyclic w) :
    bicNorm w = w := by
  match bic_adjNormal_shape w hw with
  | Exists.intro o (Exists.intro p (Exists.intro q hwshape)) =>
    dsimp only [bicNorm]
    rw [hwshape, bicCount_bicFromTriple]

private theorem replicate_succ_snoc {alpha : Type} (x : alpha) :
    forall n : Nat, List.replicate (n + 1) x = List.replicate n x ++ [x]
  | 0 => rfl
  | n + 1 => by
      change x :: List.replicate (n + 1) x = (x :: List.replicate n x) ++ [x]
      rw [replicate_succ_snoc x n, List.cons_append]

private theorem applyPos0_append_left_mid {Q : Type} (n2 : Q -> Q -> Prod Q Q) :
    forall (k : Nat) (x y : List Q), k + 1 < x.length ->
      applyPos0 n2 k (x ++ y) = applyPos0 n2 k x ++ y
  | 0, [], _, hx => by cases hx
  | 0, [_], _, hx => by cases Nat.lt_of_succ_lt_succ hx
  | 0, _ :: _ :: _, _, _ => rfl
  | k + 1, [], _, hx => by cases hx
  | k + 1, a :: rest, y, hx => by
      simp only [applyPos0, List.cons_append]
      exact congrArg (fun t => a :: t) (applyPos0_append_left_mid n2 k rest y (Nat.lt_of_succ_lt_succ hx))

private theorem applySeq_append_left_mid {Q : Type} (n2 : Q -> Q -> Prod Q Q) :
    forall (pos : List Nat) (x y : List Q),
      (forall i : Nat, Membership.mem pos i -> 1 <= i /\ i < x.length) ->
      applySeq n2 pos (x ++ y) = applySeq n2 pos x ++ y
  | [], _, _, _ => rfl
  | i :: pos, x, y, hpos => by
      simp only [applySeq, List.foldl_cons]
      have hi := hpos i List.mem_cons_self
      have hstep : applyPos n2 i (x ++ y) = applyPos n2 i x ++ y := by
        cases i with
        | zero => exact False.elim (Nat.not_succ_le_zero 0 hi.1)
        | succ k => exact applyPos0_append_left_mid n2 k x y hi.2
      rw [hstep]
      apply applySeq_append_left_mid n2 pos (applyPos n2 i x) y
      intro j hj
      have hj0 := hpos j (List.mem_cons_of_mem i hj)
      rw [applyPos_length]
      exact hj0

private theorem applyPos_shift_mid {Q : Type} (n2 : Q -> Q -> Prod Q Q) :
    forall (u : List Q) (i : Nat) (w : List Q), 1 <= i ->
      applyPos n2 (u.length + i) (u ++ w) = u ++ applyPos n2 i w
  | [], _, _, _ => by rw [List.length_nil, Nat.zero_add, List.nil_append, List.nil_append]
  | _ :: _, 0, _, hi => False.elim (Nat.not_succ_le_zero 0 hi)
  | a :: u, k + 1, w, _ => by
      have hsum : (a :: u).length + (k + 1) = (u.length + k) + 2 := by
        rw [List.length_cons, Nat.add_right_comm u.length 1 (k + 1), <- Nat.add_assoc u.length k 1,
          Nat.add_assoc]
      have hsum' : u.length + (k + 1) = (u.length + k) + 1 := (Nat.add_assoc _ _ _).symm
      rw [hsum, List.cons_append]
      change a :: applyPos0 n2 (u.length + k) (u ++ w) = a :: (u ++ applyPos n2 (k + 1) w)
      have hrec := applyPos_shift_mid n2 u (k + 1) w (Nat.succ_le_succ (Nat.zero_le k))
      rw [hsum'] at hrec
      exact congrArg (fun t => a :: t) hrec

private theorem applySeq_shift_mid {Q : Type} (n2 : Q -> Q -> Prod Q Q) :
    forall (pos : List Nat) (u w : List Q),
      (forall i : Nat, Membership.mem pos i -> 1 <= i) ->
      applySeq n2 (pos.map (fun i => u.length + i)) (u ++ w) = u ++ applySeq n2 pos w
  | [], _, _, _ => rfl
  | i :: pos, u, w, hpos => by
      simp only [List.map_cons, applySeq, List.foldl_cons]
      have hi := hpos i List.mem_cons_self
      change applySeq n2 (pos.map (fun j => u.length + j)) (applyPos n2 (u.length + i) (u ++ w)) =
        u ++ applySeq n2 pos (applyPos n2 i w)
      rw [applyPos_shift_mid n2 u i w hi]
      exact applySeq_shift_mid n2 pos u (applyPos n2 i w)
        (fun j hj => hpos j (List.mem_cons_of_mem i hj))

private def bubbleLeftPos : Nat -> List Nat
  | 0 => []
  | n + 1 => (bubbleLeftPos n).map (fun i => i + 1) ++ [1]

private theorem bubbleLeftPos_bound :
    forall (n i : Nat), Membership.mem (bubbleLeftPos n) i -> 1 <= i /\ i < n + 1
  | 0, _, h => absurd h List.not_mem_nil
  | n + 1, i, h => by
      simp only [bubbleLeftPos, List.mem_append, List.mem_map, List.mem_singleton] at h
      cases h with
      | inl hm =>
          match hm with
          | Exists.intro j (And.intro hjmem hj) =>
            rw [<- hj]
            have hb := bubbleLeftPos_bound n j hjmem
            exact And.intro (Nat.le_add_left 1 j) (Nat.succ_lt_succ hb.2)
      | inr h1 =>
          rw [h1]
          exact And.intro (Nat.le_refl 1) (Nat.succ_lt_succ (Nat.zero_lt_succ n))

private theorem applySeq_bubbleLeftPos_one :
    forall u : List BicGen,
      applySeq n2Bicyclic (bubbleLeftPos u.length) (u ++ [.one]) = .one :: u
  | [] => rfl
  | y :: u => by
      simp only [List.length_cons, bubbleLeftPos, applySeq_append]
      have ih := applySeq_bubbleLeftPos_one u
      have hmap : (bubbleLeftPos u.length).map (fun i => [y].length + i) =
          (bubbleLeftPos u.length).map (fun i => i + 1) := by
        apply List.map_congr_left
        intro i _
        exact Nat.add_comm 1 i
      have hsh := applySeq_shift_mid n2Bicyclic (bubbleLeftPos u.length) [y] (u ++ [.one])
        (fun i hi => (bubbleLeftPos_bound u.length i hi).1)
      rw [hmap] at hsh
      change applySeq n2Bicyclic [1]
          (applySeq n2Bicyclic ((bubbleLeftPos u.length).map (fun i => i + 1)) ([y] ++ (u ++ [.one]))) = _
      rw [hsh, ih]
      change applyPos0 n2Bicyclic 0 (y :: .one :: u) = .one :: y :: u
      simp only [applyPos0, (condOne_bicyclic y).2]

private theorem bicNorm_step_reach (t : Prod Nat (Prod Nat Nat)) (x : BicGen) :
    Exists fun pos : List Nat =>
      (forall i : Nat, Membership.mem pos i -> 1 <= i /\ i < (bicFromTriple t ++ [x]).length) /\
        applySeq n2Bicyclic pos (bicFromTriple t ++ [x]) = bicFromTriple (bicStepCount t x) := by
  cases x with
  | one =>
      refine Exists.intro (bubbleLeftPos (bicFromTriple t).length) (And.intro ?_ ?_)
      . intro i hi
        rw [List.length_append, List.length_singleton]
        exact bubbleLeftPos_bound (bicFromTriple t).length i hi
      . exact applySeq_bubbleLeftPos_one (bicFromTriple t)
  | genA =>
      refine Exists.intro [] (And.intro (fun _ h => absurd h List.not_mem_nil) ?_)
      simp only [applySeq, List.foldl_nil, bicFromTriple, bicStepCount, replicate_succ_snoc,
        List.append_assoc]
  | genB =>
      cases hq : t.2.2 with
      | zero =>
          refine Exists.intro [] (And.intro (fun _ h => absurd h List.not_mem_nil) ?_)
          simp only [applySeq, List.foldl_nil, bicFromTriple, bicStepCount, hq, List.replicate_zero,
            List.append_nil, replicate_succ_snoc, List.append_assoc]
      | succ q =>
          let pref := bicFromTriple (t.1, (t.2.1, q))
          have hdecomp : bicFromTriple t ++ [.genB] = pref ++ [.genA, .genB] := by
            simp only [pref, bicFromTriple, hq, replicate_succ_snoc, List.append_assoc]
            rfl
          let pos := [pref.length + 1] ++
            bubbleLeftPos pref.length ++
            bubbleLeftPos (pref.length + 1)
          refine Exists.intro pos (And.intro ?_ ?_)
          . intro i hi
            rw [hdecomp, List.length_append]
            have hlen_ab : ([BicGen.genA, BicGen.genB] : List BicGen).length = 2 := rfl
            rw [hlen_ab]
            simp only [pos, List.mem_append, List.mem_singleton] at hi
            cases hi with
            | inl h12 =>
                cases h12 with
                | inl hm1 =>
                    rw [hm1]
                    exact And.intro (Nat.le_add_left 1 pref.length) (Nat.lt_succ_self (pref.length + 1))
                | inr hb1 =>
                    have hbd := bubbleLeftPos_bound pref.length i hb1
                    exact And.intro hbd.1 (Nat.lt_trans hbd.2 (Nat.lt_succ_self (pref.length + 1)))
            | inr hb2 =>
                exact bubbleLeftPos_bound (pref.length + 1) i hb2
          . rw [hdecomp]
            dsimp only [pos]
            rw [applySeq_append, applySeq_append]
            have h1 : applySeq n2Bicyclic [pref.length + 1] (pref ++ [.genA, .genB]) =
                pref ++ [.one, .one] := by
              have hlen1 : [pref.length + 1] = ([1] : List Nat).map (fun j => pref.length + j) := rfl
              rw [hlen1, applySeq_shift_mid n2Bicyclic [1] pref [.genA, .genB]
                (fun _ hj => by simp only [List.mem_singleton] at hj; rw [hj]; exact Nat.le_refl 1)]
              rfl
            have h2 : applySeq n2Bicyclic (bubbleLeftPos pref.length) (pref ++ [.one, .one]) =
                (.one :: pref) ++ [.one] := by
              have hleft := applySeq_append_left_mid n2Bicyclic (bubbleLeftPos pref.length)
                (pref ++ [.one]) [.one] (fun i hi => by
                  rw [List.length_append, List.length_singleton]
                  exact bubbleLeftPos_bound pref.length i hi)
              rw [applySeq_bubbleLeftPos_one pref] at hleft
              simpa [List.append_assoc] using hleft
            have h3 : applySeq n2Bicyclic (bubbleLeftPos (pref.length + 1)) ((.one :: pref) ++ [.one]) =
                .one :: .one :: pref := by
              have hlen_cons : (.one :: pref).length = pref.length + 1 := rfl
              rw [<- hlen_cons]
              exact applySeq_bubbleLeftPos_one (.one :: pref)
            rw [h1, h2, h3]
            simp only [pref, bicFromTriple, bicStepCount, hq, List.replicate_succ, List.cons_append]

private theorem bicNorm_reach_aux :
    forall (w : List BicGen) (t : Prod Nat (Prod Nat Nat)),
      Exists fun pos : List Nat =>
        (forall i : Nat, Membership.mem pos i -> 1 <= i /\ i < (bicFromTriple t ++ w).length) /\
          applySeq n2Bicyclic pos (bicFromTriple t ++ w) = bicFromTriple (w.foldl bicStepCount t)
  | [], t => Exists.intro [] (And.intro (fun _ h => absurd h List.not_mem_nil) (by simp [applySeq]))
  | x :: w, t => by
      match bicNorm_step_reach t x, bicNorm_reach_aux w (bicStepCount t x) with
      | Exists.intro p1 (And.intro hp1 hr1), Exists.intro p2 (And.intro hp2 hr2) =>
        refine Exists.intro (p1 ++ p2) (And.intro ?_ ?_)
        . intro i hi
          cases List.mem_append.mp hi with
          | inl hi1 =>
              have h1 := hp1 i hi1
              refine And.intro h1.1 ?_
              have hle : (bicFromTriple t ++ [x]).length <= (bicFromTriple t ++ (x :: w)).length := by
                simp only [List.length_append, List.length_cons]
                exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le w.length)) _
              exact Nat.lt_of_lt_of_le h1.2 hle
          | inr hi2 =>
              have h2 := hp2 i hi2
              have hlen_eq : (bicFromTriple (bicStepCount t x) ++ w).length =
                  (bicFromTriple t ++ (x :: w)).length := by
                have he1 := congrArg List.length hr1
                rw [applySeq_length_eq] at he1
                simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at he1 |-
                rw [<- he1, Nat.add_assoc, Nat.add_comm 1 w.length]
              rw [<- hlen_eq]
              exact h2
        . have hsplit : bicFromTriple t ++ (x :: w) = (bicFromTriple t ++ [x]) ++ w := by
            simp [List.append_assoc]
          rw [hsplit, applySeq_append, applySeq_append_left_mid n2Bicyclic p1 (bicFromTriple t ++ [x]) w hp1,
            hr1, hr2]
          rfl
where
  applySeq_length_eq : forall (p : List Nat) (l : List BicGen),
      (applySeq n2Bicyclic p l).length = l.length
    | [], _ => rfl
    | i :: p, l => by
        simp only [applySeq, List.foldl_cons]
        exact (applySeq_length_eq p (applyPos n2Bicyclic i l)).trans (applyPos_length n2Bicyclic i l)

private theorem bicNorm_reach_bounded (w : List BicGen) :
    Exists fun pos : List Nat =>
      (forall i : Nat, Membership.mem pos i -> 1 <= i /\ i < w.length) /\
        applySeq n2Bicyclic pos w = bicNorm w :=
  bicNorm_reach_aux w (0, (0, 0))

private theorem bicNorm_ctx (u w v : List BicGen) :
    bicNorm (u ++ bicNorm w ++ v) = bicNorm (u ++ w ++ v) := by
  match bicNorm_reach_bounded w with
  | Exists.intro pos (And.intro hpos hreach) =>
    have h1 : applySeq n2Bicyclic (pos.map (fun i => u.length + i)) (u ++ w ++ v) =
        u ++ bicNorm w ++ v := by
      have hleft := applySeq_append_left_mid n2Bicyclic pos w v hpos
      rw [hreach] at hleft
      have hsh := applySeq_shift_mid n2Bicyclic pos u (w ++ v) (fun i hi => (hpos i hi).1)
      rw [hleft] at hsh
      simpa [List.append_assoc] using hsh
    dsimp only [bicNorm]
    dsimp only [bicNorm] at h1
    rw [<- h1, bicCount_applySeq]

private def bicNorm0 : Normalisation BicGen where
  n := bicNorm
  len := bicNorm_length
  singleton q := by cases q <;> rfl
  ctx := bicNorm_ctx

private theorem n2Pair_bicNorm0 : n2Pair bicNorm0 = n2Bicyclic :=
  funext (fun a => funext (fun b => by cases a <;> cases b <;> rfl))

/-- Canonical `QuadNorm BicGen` for the bicyclic monoid `B = <a, b | a b = 1>`. -/
def normBicyclic : QuadNorm BicGen where
  toNormalisation := bicNorm0
  normal_iff_factors w := by
    rw [n2Pair_bicNorm0]
    constructor
    . intro h
      change bicNorm w = w at h
      rw [<- h]
      exact bicFromTriple_adjNormal (bicCount w)
    . intro hw
      exact bicNorm_of_adjNormal w hw
  reach_normal w := by
    rw [n2Pair_bicNorm0]
    match bicNorm_reach_bounded w with
    | Exists.intro pos (And.intro hpos hreach) =>
      exact Exists.intro pos (And.intro (fun i hi => (hpos i hi).1) hreach)

private theorem n2Pair_normBicyclic :
    n2Pair normBicyclic.toNormalisation = n2Bicyclic :=
  n2Pair_bicNorm0

/-- `CondOneN` witness for `normBicyclic`. -/
theorem condOneN_bicyclic : CondOneN normBicyclic.toNormalisation .one := by
  dsimp only [CondOneN]
  rw [n2Pair_normBicyclic]
  exact condOne_bicyclic

/-- Breadth `(3, 4)` holds for `normBicyclic` (`Example 17`, Figure 11 right). -/
theorem ex17_bicyclic_breadth : HasBreadth normBicyclic 3 4 := by
  intro a b c
  have hd : checkAllTriplesBool LhoteMS19.FinType.elems (fun x y z =>
      decide (applySeq n2Bicyclic (alt212Pos 3) [x, y, z] = bicNorm [x, y, z])) = true := by
    decide
  have hp : checkAllTriplesBool LhoteMS19.FinType.elems (fun x y z =>
      decide (applySeq n2Bicyclic (alt121Pos 4) [x, y, z] = bicNorm [x, y, z])) = true := by
    decide
  have hd' := of_decide_eq_true (forall_triples_of_checkAllTriplesBool _ hd a b c)
  have hp' := of_decide_eq_true (forall_triples_of_checkAllTriplesBool _ hp a b c)
  rw [n2Pair_normBicyclic]
  exact And.intro (Exists.intro 3 (And.intro (Nat.le_refl 3) hd'))
    (Exists.intro 4 (And.intro (Nat.le_refl 4) hp'))

private theorem powSucc_bicyclic_cancel {S : LhoteMS19.FinSemigroup} {e u v : S.carrier}
    (hev : S.mul e v = v) (huv : S.mul u v = e) :
    forall k : Nat, S.mul (LhoteMS19.powSucc S u k) (LhoteMS19.powSucc S v k) = e
  | 0 => huv
  | k + 1 => by
      have hrv : LhoteMS19.powSucc S v (k + 1) = S.mul v (LhoteMS19.powSucc S v k) :=
        (LhoteMS19.mul_powSucc S v k).symm
      rw [hrv]
      change S.mul (S.mul (LhoteMS19.powSucc S u k) u) (S.mul v (LhoteMS19.powSucc S v k)) = e
      rw [S.mul_assoc (LhoteMS19.powSucc S u k) u (S.mul v (LhoteMS19.powSucc S v k)),
        <- S.mul_assoc u v (LhoteMS19.powSucc S v k), huv]
      have hl_v : forall m : Nat, S.mul e (LhoteMS19.powSucc S v m) = LhoteMS19.powSucc S v m := by
        intro m
        induction m with
        | zero => exact hev
        | succ m' ihm =>
            change S.mul e (S.mul (LhoteMS19.powSucc S v m') v) = _
            rw [<- S.mul_assoc, ihm]
            rfl
      rw [hl_v k]
      exact powSucc_bicyclic_cancel hev huv k

private theorem powSucc_mul_right_id {S : LhoteMS19.FinSemigroup} {e u : S.carrier}
    (hue : S.mul u e = u) :
    forall k : Nat, S.mul (LhoteMS19.powSucc S u k) e = LhoteMS19.powSucc S u k
  | 0 => hue
  | k + 1 => by
      change S.mul (S.mul (LhoteMS19.powSucc S u k) u) e = S.mul (LhoteMS19.powSucc S u k) u
      rw [S.mul_assoc, hue]

/-- **Example 17 (Bicyclic Monoid `B`):** certifies `CondOne`, exact failure of
    `CondDiamond` on `(a, a, b)` and `(b, a, b)`, sharp breadth `(3, 4)`, separating
    Mealy action `sigma_{ab}(a) = 1 != a = sigma_{11}(a)`, and non-residual-finiteness
    via `LhoteMS19.powSucc_idempExp_idem`. -/
theorem ex17_bicyclic_spec :
    CondOneN normBicyclic.toNormalisation .one /\
      Not (CondDiamond n2Bicyclic) /\
      Not (n121 n2Bicyclic .genA .genA .genB = n2121 n2Bicyclic .genA .genA .genB) /\
      Not (n121 n2Bicyclic .genB .genA .genB = n2121 n2Bicyclic .genB .genA .genB) /\
      HasBreadth normBicyclic 3 4 /\
      Not (applySeq n2Bicyclic (alt212Pos 2) [.genA, .one, .one] = normBicyclic.n [.genA, .one, .one]) /\
      Not (applySeq n2Bicyclic (alt121Pos 3) [.genA, .genA, .genB] = normBicyclic.n [.genA, .genA, .genB]) /\
      EqN normBicyclic.toNormalisation [.genA, .genB] [.one, .one] /\
      sigmaWord (mealyOfNorm normBicyclic.toNormalisation) [.genA, .genB] [.genA] = [.one] /\
      sigmaWord (mealyOfNorm normBicyclic.toNormalisation) [.one, .one] [.genA] = [.genA] /\
      Not (forall u v : List BicGen, EqN normBicyclic.toNormalisation u v ->
        ActionEq (mealyOfNorm normBicyclic.toNormalisation) u v) /\
      Not (ResiduallyFiniteMonoid (QuotMonoid normBicyclic .one condOneN_bicyclic)) := by
  have hnot_rf : Not (ResiduallyFiniteMonoid (QuotMonoid normBicyclic .one condOneN_bicyclic)) := by
    intro hrf
    let S0 := QuotMonoid normBicyclic .one condOneN_bicyclic
    let a_elt : S0 := Quotient.mk (eqN1Setoid normBicyclic .one condOneN_bicyclic) [.genA]
    let b_elt : S0 := Quotient.mk (eqN1Setoid normBicyclic .one condOneN_bicyclic) [.genB]
    let ba_elt : S0 := Quotient.mk (eqN1Setoid normBicyclic .one condOneN_bicyclic) [.genB, .genA]
    let one_elt : S0 := Baudru21.MonoidStr.one
    have hne : Not (ba_elt = one_elt) := by
      intro heq
      have heqn1 : EqN1 normBicyclic.toNormalisation .one [.genB, .genA] [] := Quotient.exact heq
      have hnf := (eqN1_iff_nfWord_eq normBicyclic .one condOneN_bicyclic [.genB, .genA] []).mp heqn1
      cases hnf
    have hab_one : Baudru21.MonoidStr.mul a_elt b_elt = one_elt :=
      Quotient.sound (Exists.intro 0 (Exists.intro 2 rfl))
    have hba_mul : Baudru21.MonoidStr.mul b_elt a_elt = ba_elt := rfl
    match hrf ba_elt one_elt hne with
    | Exists.intro S (Exists.intro phi (And.intro hhom hsep)) =>
      let e := phi one_elt
      let u := phi a_elt
      let v := phi b_elt
      have heu : S.mul e u = u := by
        dsimp only [e, u]
        rw [<- hhom one_elt a_elt, Baudru21.MonoidStr.one_mul]
      have hue : S.mul u e = u := by
        dsimp only [e, u]
        rw [<- hhom a_elt one_elt, Baudru21.MonoidStr.mul_one]
      have hev : S.mul e v = v := by
        dsimp only [e, v]
        rw [<- hhom one_elt b_elt, Baudru21.MonoidStr.one_mul]
      have huv : S.mul u v = e := by
        dsimp only [e, u, v]
        rw [<- hhom a_elt b_elt, hab_one]
      have hge2 := LhoteMS19.idempExp_ge_two S
      cases hm : LhoteMS19.idempExp S with
      | zero => rw [hm] at hge2; cases hge2
      | succ m1 =>
          cases m1 with
          | zero => rw [hm] at hge2; cases Nat.lt_of_succ_lt_succ hge2
          | succ k =>
              have hidem := LhoteMS19.powSucc_idempExp_idem S u
              rw [hm] at hidem
              have hsub : (k + 2) - 1 = k + 1 := rfl
              rw [hsub] at hidem
              let w := LhoteMS19.powSucc S u (k + 1)
              let r := LhoteMS19.powSucc S v (k + 1)
              have hwr : S.mul w r = e := powSucc_bicyclic_cancel hev huv (k + 1)
              have hwe : S.mul w e = w := powSucc_mul_right_id hue (k + 1)
              have hw_eq_e : w = e := by
                calc w = S.mul w e := hwe.symm
                  _ = S.mul w (S.mul w r) := by rw [hwr]
                  _ = S.mul (S.mul w w) r := (S.mul_assoc w w r).symm
                  _ = S.mul w r := by rw [hidem]
                  _ = e := hwr
              let z := LhoteMS19.powSucc S u k
              have hzu : S.mul z u = e := hw_eq_e
              have hvu : S.mul v u = e := by
                calc S.mul v u = S.mul (S.mul e v) u := by rw [hev]
                  _ = S.mul (S.mul (S.mul z u) v) u := by rw [hzu]
                  _ = S.mul (S.mul z (S.mul u v)) u := by rw [S.mul_assoc z u v]
                  _ = S.mul (S.mul z e) u := by rw [huv]
                  _ = S.mul z (S.mul e u) := S.mul_assoc z e u
                  _ = S.mul z u := by rw [heu]
                  _ = e := hzu
              have hba_eq : phi ba_elt = phi one_elt := by
                rw [<- hba_mul, hhom b_elt a_elt]
                exact hvu
              exact hsep hba_eq
  refine And.intro condOneN_bicyclic
    (And.intro (fun hd => by cases hd.eq_2121 .genA .genA .genB)
      (And.intro (fun h => by cases h)
        (And.intro (fun h => by cases h)
          (And.intro ex17_bicyclic_breadth
            (And.intro (fun h => by cases h)
              (And.intro (fun h => by cases h)
                (And.intro rfl
                  (And.intro rfl
                    (And.intro rfl
                      (And.intro (fun hq => by
                        have hact := hq [.genA, .genB] [.one, .one] rfl [.genA]
                        cases hact)
                        hnot_rf))))))))))

/-- Corollary of `ex17_bicyclic_spec`: the bicyclic monoid `B` is NOT isomorphic to the
    automaton monoid of ANY finite-state Mealy automaton `A`. -/
theorem ex17_bicyclic_not_automatonMonoid :
    Not (Exists fun Q : Type => Exists fun Sigma : Type =>
      Exists fun _ : DecidableEq Sigma => Exists fun _ : LhoteMS19.FinType Sigma =>
      Exists fun A : MealyAuto Q Sigma =>
        Nonempty (MonoidIso (QuotMonoid normBicyclic .one condOneN_bicyclic) (AutomatonMonoid A))) := by
  intro hex
  match hex with
  | Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro _
      (Exists.intro A (Nonempty.intro iso))))) =>
    exact ex17_bicyclic_spec.2.2.2.2.2.2.2.2.2.2.2
      (residuallyFiniteMonoid_of_iso iso (automatonMonoid_residuallyFinite A))

/-! ## Section 4: Example 18 - Baumslag-Solitar `BS^+(1, 0) = <a, b | a b = a>` -/

/-- Generators `{1, a, b}` for `BS^+(1, 0) = <a, b | a b = a>`. -/
inductive BS10Gen : Type
  | one
  | genA
  | genB
  deriving DecidableEq

/-- `FinType` instance on `BS10Gen`. -/
instance instFinTypeBS10Gen : LhoteMS19.FinType BS10Gen where
  elems := [.one, .genA, .genB]
  nodup := by decide
  complete x := by cases x <;> decide

/-- `FinAlpha` instance on `BS10Gen`. -/
instance instFinAlphaBS10Gen : Baudru21.FinAlpha BS10Gen :=
  finAlphaOfFinType instFinTypeBS10Gen

/-- Length-two quadratic rule for `BS^+(1, 0)`: `n2(a, b) = (1, a)` and `n2(x, 1) = (1, x)`. -/
def n2BS10 : BS10Gen -> BS10Gen -> Prod BS10Gen BS10Gen
  | .one, y => (.one, y)
  | x, .one => (.one, x)
  | .genA, .genB => (.one, .genA)
  | x, y => (x, y)

/-- `n2BS10` satisfies `CondOne` with `.one`. -/
theorem condOne_bs10 : CondOne n2BS10 .one :=
  fun q => by cases q <;> exact And.intro rfl rfl

/-- `n2BS10` satisfies `CondDiamond`. -/
theorem condDiamond_bs10 : CondDiamond n2BS10 := by
  apply condDiamond_of_idem_n212 n2BS10
  . exact fun a b => of_decide_eq_true (forall_pairs_of_checkAllPairsBool
      (fun x y => decide (n2BS10 (n2BS10 x y).1 (n2BS10 x y).2 = n2BS10 x y)) (by decide) a b)
  . exact fun a b c => of_decide_eq_true (forall_triples_of_checkAllTriplesBool
      (fun x y z => decide (n212 n2BS10 x y z = n121 n2BS10 x y z)) (by decide) a b c)

/-- Canonical `QuadNorm BS10Gen` for `BS^+(1, 0)`. -/
def normBS10 : QuadNorm BS10Gen :=
  QuadNorm.ofCondDiamond n2BS10 condDiamond_bs10

/-- `CondOneN` witness for `normBS10`. -/
theorem condOneN_bs10 : CondOneN normBS10.toNormalisation .one :=
  condOne_bs10

/-- `CondDiamond` witness for `n2Pair normBS10.toNormalisation`. -/
theorem condDiamondN_bs10 : CondDiamond (n2Pair normBS10.toNormalisation) :=
  condDiamond_bs10

/-- **Example 18 (`BS^+(1, 0)`):** `CondOne`, `CondDiamond`, sharp breadth `(3, 3)`,
    relation `[a, b] = [a]`, `MonoidIso` with `<M_{Q,N}>_+^1`, and residual finiteness. -/
theorem ex18_bs10_spec :
    CondOneN normBS10.toNormalisation .one /\
      CondDiamond (n2Pair normBS10.toNormalisation) /\
      HasBreadth normBS10 3 3 /\
      Not (applySeq n2BS10 (alt212Pos 2) [.genA, .one, .one] = normBS10.n [.genA, .one, .one]) /\
      Not (applySeq n2BS10 (alt121Pos 2) [.genA, .genA, .one] = normBS10.n [.genA, .genA, .one]) /\
      Quotient.mk (eqN1Setoid normBS10 .one condOneN_bs10) [.genA, .genB] =
        Quotient.mk (eqN1Setoid normBS10 .one condOneN_bs10) [.genA] /\
      Not (Quotient.mk (eqN1Setoid normBS10 .one condOneN_bs10) [.genB, .genA] =
        Quotient.mk (eqN1Setoid normBS10 .one condOneN_bs10) [.genA]) /\
      Nonempty (MonoidIso (AutomatonMonoid (mealyOfNorm normBS10.toNormalisation))
        (QuotMonoid normBS10 .one condOneN_bs10)) /\
      ResiduallyFiniteMonoid (QuotMonoid normBS10 .one condOneN_bs10) := by
  refine And.intro condOneN_bs10
    (And.intro condDiamondN_bs10
      (And.intro (hasBreadth_3_3_of_n212_eq_n121 n2BS10 condDiamond_bs10
          (fun a b c => of_decide_eq_true (forall_triples_of_checkAllTriplesBool
            (fun x y z => decide (n212 n2BS10 x y z = n121 n2BS10 x y z)) (by decide) a b c)))
        (And.intro (fun h => by cases h)
          (And.intro (fun h => by cases h)
            (And.intro (Quotient.sound (Exists.intro 0 (Exists.intro 1 rfl)))
              (And.intro (fun h => by
                have hnf := (eqN1_iff_nfWord_eq normBS10 .one condOneN_bs10 [.genB, .genA] [.genA]).mp
                  (Quotient.exact h)
                cases hnf)
                (And.intro (Nonempty.intro (theorem12_monoidIso normBS10 .one
                    condOneN_bs10 condDiamondN_bs10))
                  (corollary13_quotMonoid_residuallyFinite normBS10 .one
                    condOneN_bs10 condDiamondN_bs10))))))))

/-! ## Section 5: Example 21 - Malcev's Cancellative Non-Group-Embeddable Monoid `T` -/

/-- Generators `{1, a, b, c, d, a', b', c', d'}` for Malcev's monoid `T`. -/
inductive MalcevGen : Type
  | one
  | a
  | b
  | c
  | d
  | a'
  | b'
  | c'
  | d'
  deriving DecidableEq

/-- `FinType` instance on `MalcevGen`. -/
instance instFinTypeMalcevGen : LhoteMS19.FinType MalcevGen where
  elems := [.one, .a, .b, .c, .d, .a', .b', .c', .d']
  nodup := by decide
  complete x := by cases x <;> decide

/-- `FinAlpha` instance on `MalcevGen`. -/
instance instFinAlphaMalcevGen : Baudru21.FinAlpha MalcevGen :=
  finAlphaOfFinType instFinTypeMalcevGen

/-- Length-two quadratic rule for Malcev's monoid `T` with adjoined unit `.one`. -/
def n2Malcev : MalcevGen -> MalcevGen -> Prod MalcevGen MalcevGen
  | .one, y => (.one, y)
  | x, .one => (.one, x)
  | .a, .b => (.c, .d)
  | .a', .b' => (.c', .d')
  | .a', .d => (.c', .b)
  | x, y => (x, y)

/-- `n2Malcev` satisfies `CondOne` with `.one`. -/
theorem condOne_malcev : CondOne n2Malcev .one :=
  fun q => by cases q <;> exact And.intro rfl rfl

/-- `n2Malcev` satisfies `CondDiamond`. -/
theorem condDiamond_malcev : CondDiamond n2Malcev := by
  apply condDiamond_of_idem_n212 n2Malcev
  . exact fun x y => of_decide_eq_true (forall_pairs_of_checkAllPairsBool
      (fun u v => decide (n2Malcev (n2Malcev u v).1 (n2Malcev u v).2 = n2Malcev u v))
      (by decide) x y)
  . exact fun x y z => of_decide_eq_true (forall_triples_of_checkAllTriplesBool
      (fun u v w => decide (n212 n2Malcev u v w = n121 n2Malcev u v w)) (by decide) x y z)

/-- Canonical `QuadNorm MalcevGen` for Malcev's monoid `T`. -/
def normMalcev : QuadNorm MalcevGen :=
  QuadNorm.ofCondDiamond n2Malcev condDiamond_malcev

/-- `CondOneN` witness for `normMalcev`. -/
theorem condOneN_malcev : CondOneN normMalcev.toNormalisation .one :=
  condOne_malcev

/-- `CondDiamond` witness for `n2Pair normMalcev.toNormalisation`. -/
theorem condDiamondN_malcev : CondDiamond (n2Pair normMalcev.toNormalisation) :=
  condDiamond_malcev

/-- **Example 21 (Malcev `T`):** `CondOne`, `CondDiamond`, sharp breadth `(3, 3)`,
    the three defining Malcev relations, non-deducibility of `a d' = c b'` in `T`,
    `MonoidIso` with `<M_{T,N}>_+^1`, and residual finiteness. -/
theorem ex21_malcev_spec :
    CondOneN normMalcev.toNormalisation .one /\
      CondDiamond (n2Pair normMalcev.toNormalisation) /\
      HasBreadth normMalcev 3 3 /\
      Not (applySeq n2Malcev (alt212Pos 2) [.a, .one, .one] = normMalcev.n [.a, .one, .one]) /\
      Not (applySeq n2Malcev (alt121Pos 2) [.a, .a, .one] = normMalcev.n [.a, .a, .one]) /\
      Quotient.mk (eqN1Setoid normMalcev .one condOneN_malcev) [.a, .b] =
        Quotient.mk (eqN1Setoid normMalcev .one condOneN_malcev) [.c, .d] /\
      Quotient.mk (eqN1Setoid normMalcev .one condOneN_malcev) [.a', .b'] =
        Quotient.mk (eqN1Setoid normMalcev .one condOneN_malcev) [.c', .d'] /\
      Quotient.mk (eqN1Setoid normMalcev .one condOneN_malcev) [.a', .d] =
        Quotient.mk (eqN1Setoid normMalcev .one condOneN_malcev) [.c', .b] /\
      Not (Quotient.mk (eqN1Setoid normMalcev .one condOneN_malcev) [.a, .d'] =
        Quotient.mk (eqN1Setoid normMalcev .one condOneN_malcev) [.c, .b']) /\
      Nonempty (MonoidIso (AutomatonMonoid (mealyOfNorm normMalcev.toNormalisation))
        (QuotMonoid normMalcev .one condOneN_malcev)) /\
      ResiduallyFiniteMonoid (QuotMonoid normMalcev .one condOneN_malcev) := by
  refine And.intro condOneN_malcev
    (And.intro condDiamondN_malcev
      (And.intro (hasBreadth_3_3_of_n212_eq_n121 n2Malcev condDiamond_malcev
          (fun x y z => of_decide_eq_true (forall_triples_of_checkAllTriplesBool
            (fun u v w => decide (n212 n2Malcev u v w = n121 n2Malcev u v w)) (by decide) x y z)))
        (And.intro (fun h => by cases h)
          (And.intro (fun h => by cases h)
            (And.intro (Quotient.sound (Exists.intro 0 (Exists.intro 0 rfl)))
              (And.intro (Quotient.sound (Exists.intro 0 (Exists.intro 0 rfl)))
                (And.intro (Quotient.sound (Exists.intro 0 (Exists.intro 0 rfl)))
                  (And.intro (fun h => by
                    have hnf := (eqN1_iff_nfWord_eq normMalcev .one condOneN_malcev
                      [.a, .d'] [.c, .b']).mp (Quotient.exact h)
                    cases hnf)
                    (And.intro (Nonempty.intro (theorem12_monoidIso normMalcev .one
                        condOneN_malcev condDiamondN_malcev))
                      (corollary13_quotMonoid_residuallyFinite normMalcev .one
                        condOneN_malcev condDiamondN_malcev))))))))))

/-! ## Section 6: Example 22 - Rank-2 Plactic Monoid `P_2` and Raw-Table Refutation -/

/-- Generators `{1, a, b, ba}` for the rank-2 plactic monoid `P_2`. -/
inductive P2Gen : Type
  | one
  | a
  | b
  | ba
  deriving DecidableEq

/-- `FinType` instance on `P2Gen`. -/
instance instFinTypeP2Gen : LhoteMS19.FinType P2Gen where
  elems := [.one, .a, .b, .ba]
  nodup := by decide
  complete x := by cases x <;> decide

/-- `FinAlpha` instance on `P2Gen`. -/
instance instFinAlphaP2Gen : Baudru21.FinAlpha P2Gen :=
  finAlphaOfFinType instFinTypeP2Gen

/-- Raw published length-two rule for `P_2` (`n(1 x) = x 1`), which violates idempotence. -/
def n2P2Raw : P2Gen -> P2Gen -> Prod P2Gen P2Gen
  | .b, .a => (.one, .ba)
  | .ba, .a => (.a, .ba)
  | .ba, .b => (.b, .ba)
  | .one, y => (y, .one)
  | x, y => (x, y)

/-- Repaired length-two quadratic rule for `P_2` (`n(x 1) = 1 x`). -/
def n2P2Fixed : P2Gen -> P2Gen -> Prod P2Gen P2Gen
  | .one, y => (.one, y)
  | x, .one => (.one, x)
  | .b, .a => (.one, .ba)
  | .ba, .a => (.a, .ba)
  | .ba, .b => (.b, .ba)
  | x, y => (x, y)

private def p2PairsList : List (Prod P2Gen P2Gen) :=
  LhoteMS19.FinType.elems.flatMap (fun u => LhoteMS19.FinType.elems.map (fun v => (u, v)))

private def p2TriplesList : List (Prod P2Gen (Prod P2Gen P2Gen)) :=
  LhoteMS19.FinType.elems.flatMap (fun u =>
    LhoteMS19.FinType.elems.flatMap (fun v =>
      LhoteMS19.FinType.elems.map (fun w => (u, (v, w)))))

/-- **Example 22 Negative Control:** the published raw rule `n2P2Raw` fails idempotence on
    `(.b, .a)` (`1` pair out of `16`), fails `CondOne` on all `3` non-units, fails
    `CondDiamond` on `9` triples out of `64`, and admits NO extending `QuadNorm P2Gen`. -/
theorem ex22_p2_raw_falsification :
    Not (n2P2Raw (n2P2Raw .b .a).1 (n2P2Raw .b .a).2 = n2P2Raw .b .a) /\
      (p2PairsList.filter (fun p => decide (Not (n2P2Raw (n2P2Raw p.1 p.2).1 (n2P2Raw p.1 p.2).2 =
        n2P2Raw p.1 p.2)))).length = 1 /\
      (LhoteMS19.FinType.elems.filter (fun q : P2Gen =>
        decide (Not (n2P2Raw .one q = (.one, q) /\ n2P2Raw q .one = (.one, q))))).length = 3 /\
      (p2TriplesList.filter (fun t =>
        decide (Not (n121 n2P2Raw t.1 t.2.1 t.2.2 = n2121 n2P2Raw t.1 t.2.1 t.2.2 /\
          n121 n2P2Raw t.1 t.2.1 t.2.2 = n1212 n2P2Raw t.1 t.2.1 t.2.2)))).length = 9 /\
      Not (CondOne n2P2Raw .one) /\
      Not (CondDiamond n2P2Raw) /\
      Not (Exists fun N : QuadNorm P2Gen => n2Pair N.toNormalisation = n2P2Raw) := by
  refine And.intro (fun h => by cases h)
    (And.intro (by decide)
      (And.intro (by decide)
        (And.intro (by decide)
          (And.intro (fun h1 => by cases (h1 .a).1)
            (And.intro (fun hd => by cases hd.idem .b .a)
              (fun hex => by
                match hex with
                | Exists.intro N hn2 =>
                  have hid := n2Pair_idem N.toNormalisation .b .a
                  rw [hn2] at hid
                  cases hid))))))

/-- `n2P2Fixed` satisfies `CondOne` with `.one`. -/
theorem condOne_p2Fixed : CondOne n2P2Fixed .one :=
  fun q => by cases q <;> exact And.intro rfl rfl

/-- `n2P2Fixed` satisfies `CondDiamond`. -/
theorem condDiamond_p2Fixed : CondDiamond n2P2Fixed := by
  apply condDiamond_of_idem_n212 n2P2Fixed
  . exact fun x y => of_decide_eq_true (forall_pairs_of_checkAllPairsBool
      (fun u v => decide (n2P2Fixed (n2P2Fixed u v).1 (n2P2Fixed u v).2 = n2P2Fixed u v))
      (by decide) x y)
  . exact fun x y z => of_decide_eq_true (forall_triples_of_checkAllTriplesBool
      (fun u v w => decide (n212 n2P2Fixed u v w = n121 n2P2Fixed u v w)) (by decide) x y z)

/-- Canonical `QuadNorm P2Gen` for the repaired rank-2 plactic monoid `P_2`. -/
def normP2Fixed : QuadNorm P2Gen :=
  QuadNorm.ofCondDiamond n2P2Fixed condDiamond_p2Fixed

/-- `CondOneN` witness for `normP2Fixed`. -/
theorem condOneN_p2Fixed : CondOneN normP2Fixed.toNormalisation .one :=
  condOne_p2Fixed

/-- `CondDiamond` witness for `n2Pair normP2Fixed.toNormalisation`. -/
theorem condDiamondN_p2Fixed : CondDiamond (n2Pair normP2Fixed.toNormalisation) :=
  condDiamond_p2Fixed

/-- **Example 22 Positive (`P_2` Repaired):** `CondOne`, `CondDiamond`, sharp breadth `(3, 3)`,
    defining plactic relations `a b a = b a a` and `b a b = b b a`, non-cancellativity
    `a b != b a`, `MonoidIso` with `<M_{P2,N}>_+^1`, and residual finiteness. -/
theorem ex22_p2_fixed_spec :
    CondOneN normP2Fixed.toNormalisation .one /\
      CondDiamond (n2Pair normP2Fixed.toNormalisation) /\
      HasBreadth normP2Fixed 3 3 /\
      Not (applySeq n2P2Fixed (alt212Pos 2) [.a, .one, .one] = normP2Fixed.n [.a, .one, .one]) /\
      Not (applySeq n2P2Fixed (alt121Pos 2) [.a, .a, .one] = normP2Fixed.n [.a, .a, .one]) /\
      Quotient.mk (eqN1Setoid normP2Fixed .one condOneN_p2Fixed) [.a, .b, .a] =
        Quotient.mk (eqN1Setoid normP2Fixed .one condOneN_p2Fixed) [.b, .a, .a] /\
      Quotient.mk (eqN1Setoid normP2Fixed .one condOneN_p2Fixed) [.b, .a, .b] =
        Quotient.mk (eqN1Setoid normP2Fixed .one condOneN_p2Fixed) [.b, .b, .a] /\
      Not (Quotient.mk (eqN1Setoid normP2Fixed .one condOneN_p2Fixed) [.a, .b] =
        Quotient.mk (eqN1Setoid normP2Fixed .one condOneN_p2Fixed) [.b, .a]) /\
      Nonempty (MonoidIso (AutomatonMonoid (mealyOfNorm normP2Fixed.toNormalisation))
        (QuotMonoid normP2Fixed .one condOneN_p2Fixed)) /\
      ResiduallyFiniteMonoid (QuotMonoid normP2Fixed .one condOneN_p2Fixed) := by
  refine And.intro condOneN_p2Fixed
    (And.intro condDiamondN_p2Fixed
      (And.intro (hasBreadth_3_3_of_n212_eq_n121 n2P2Fixed condDiamond_p2Fixed
          (fun x y z => of_decide_eq_true (forall_triples_of_checkAllTriplesBool
            (fun u v w => decide (n212 n2P2Fixed u v w = n121 n2P2Fixed u v w))
            (by decide) x y z)))
        (And.intro (fun h => by cases h)
          (And.intro (fun h => by cases h)
            (And.intro (Quotient.sound (Exists.intro 0 (Exists.intro 0 rfl)))
              (And.intro (Quotient.sound (Exists.intro 0 (Exists.intro 0 rfl)))
                (And.intro (fun h => by
                  have hnf := (eqN1_iff_nfWord_eq normP2Fixed .one condOneN_p2Fixed
                    [.a, .b] [.b, .a]).mp (Quotient.exact h)
                  cases hnf)
                  (And.intro (Nonempty.intro (theorem12_monoidIso normP2Fixed .one
                      condOneN_p2Fixed condDiamondN_p2Fixed))
                    (corollary13_quotMonoid_residuallyFinite normP2Fixed .one
                      condOneN_p2Fixed condDiamondN_p2Fixed)))))))))

/-! ## Section 7: Example 23 - 3-Strand Braid Monoid `B_3^+` (`|Q| = 6`) -/

/-- Six Garside simple elements `{1, s1, s2, s12, s21, delta}` of `B_3^+`. -/
inductive B3Gen : Type
  | one
  | s1
  | s2
  | s12
  | s21
  | delta
  deriving DecidableEq

/-- `FinType` instance on `B3Gen`. -/
instance instFinTypeB3Gen : LhoteMS19.FinType B3Gen where
  elems := [.one, .s1, .s2, .s12, .s21, .delta]
  nodup := by decide
  complete x := by cases x <;> decide

/-- `FinAlpha` instance on `B3Gen`. -/
instance instFinAlphaB3Gen : Baudru21.FinAlpha B3Gen :=
  finAlphaOfFinType instFinTypeB3Gen

/-- Right-greedy Garside length-two quadratic rule on the 6 simple elements of `B_3^+`. -/
def n2B3 : B3Gen -> B3Gen -> Prod B3Gen B3Gen
  | .one, y => (.one, y)
  | x, .one => (.one, x)
  | .s1, .s2 => (.one, .s12)
  | .s1, .s21 => (.one, .delta)
  | .s2, .s1 => (.one, .s21)
  | .s2, .s12 => (.one, .delta)
  | .s12, .s1 => (.one, .delta)
  | .s12, .s12 => (.s1, .delta)
  | .s21, .s2 => (.one, .delta)
  | .s21, .s21 => (.s2, .delta)
  | .delta, .s1 => (.s2, .delta)
  | .delta, .s2 => (.s1, .delta)
  | .delta, .s12 => (.s21, .delta)
  | .delta, .s21 => (.s12, .delta)
  | x, y => (x, y)

/-- `n2B3` satisfies `CondOne` with `.one`. -/
theorem condOne_b3 : CondOne n2B3 .one :=
  fun q => by cases q <;> exact And.intro rfl rfl

/-- `n2B3` satisfies `CondDiamond`. -/
theorem condDiamond_b3 : CondDiamond n2B3 := by
  apply condDiamond_of_idem_n212 n2B3
  . exact fun x y => of_decide_eq_true (forall_pairs_of_checkAllPairsBool
      (fun u v => decide (n2B3 (n2B3 u v).1 (n2B3 u v).2 = n2B3 u v)) (by decide) x y)
  . exact fun x y z => of_decide_eq_true (forall_triples_of_checkAllTriplesBool
      (fun u v w => decide (n212 n2B3 u v w = n121 n2B3 u v w)) (by decide) x y z)

/-- Canonical `QuadNorm B3Gen` for the 3-strand braid monoid `B_3^+`. -/
def normB3 : QuadNorm B3Gen :=
  QuadNorm.ofCondDiamond n2B3 condDiamond_b3

/-- `CondOneN` witness for `normB3`. -/
theorem condOneN_b3 : CondOneN normB3.toNormalisation .one :=
  condOne_b3

/-- `CondDiamond` witness for `n2Pair normB3.toNormalisation`. -/
theorem condDiamondN_b3 : CondDiamond (n2Pair normB3.toNormalisation) :=
  condDiamond_b3

/-- **Example 23 (`B_3^+`):** `CondOne`, `CondDiamond`, sharp breadth `(3, 3)`, the braid
    relation `s1 s2 s1 = s2 s1 s2 = delta`, non-commutativity `s1 s2 != s2 s1`, Thurston
    transducer edge spot-checks matching Figure 18 (`s12 --s1|1--> delta`,
    `s12 --s2|s12--> s2`, `delta --s1|s2--> delta`, `delta --s2|s1--> delta`), `MonoidIso`,
    and residual finiteness. -/
theorem ex23_b3_spec :
    CondOneN normB3.toNormalisation .one /\
      CondDiamond (n2Pair normB3.toNormalisation) /\
      HasBreadth normB3 3 3 /\
      Not (applySeq n2B3 (alt212Pos 2) [.s1, .one, .one] = normB3.n [.s1, .one, .one]) /\
      Not (applySeq n2B3 (alt121Pos 2) [.s1, .s1, .one] = normB3.n [.s1, .s1, .one]) /\
      Quotient.mk (eqN1Setoid normB3 .one condOneN_b3) [.s1, .s2, .s1] =
        Quotient.mk (eqN1Setoid normB3 .one condOneN_b3) [.s2, .s1, .s2] /\
      Quotient.mk (eqN1Setoid normB3 .one condOneN_b3) [.s1, .s2, .s1] =
        Quotient.mk (eqN1Setoid normB3 .one condOneN_b3) [.delta] /\
      Not (Quotient.mk (eqN1Setoid normB3 .one condOneN_b3) [.s1, .s2] =
        Quotient.mk (eqN1Setoid normB3 .one condOneN_b3) [.s2, .s1]) /\
      ((thurstonOfN2 n2B3).tau .s1 .s12 = .delta /\
        (thurstonOfN2 n2B3).sigma .s12 .s1 = .one /\
        (thurstonOfN2 n2B3).tau .s2 .s12 = .s2 /\
        (thurstonOfN2 n2B3).sigma .s12 .s2 = .s12 /\
        (thurstonOfN2 n2B3).tau .s1 .delta = .delta /\
        (thurstonOfN2 n2B3).sigma .delta .s1 = .s2 /\
        (thurstonOfN2 n2B3).tau .s2 .delta = .delta /\
        (thurstonOfN2 n2B3).sigma .delta .s2 = .s1) /\
      Nonempty (MonoidIso (AutomatonMonoid (mealyOfNorm normB3.toNormalisation))
        (QuotMonoid normB3 .one condOneN_b3)) /\
      ResiduallyFiniteMonoid (QuotMonoid normB3 .one condOneN_b3) := by
  refine And.intro condOneN_b3
    (And.intro condDiamondN_b3
      (And.intro (hasBreadth_3_3_of_n212_eq_n121 n2B3 condDiamond_b3
          (fun x y z => of_decide_eq_true (forall_triples_of_checkAllTriplesBool
            (fun u v w => decide (n212 n2B3 u v w = n121 n2B3 u v w)) (by decide) x y z)))
        (And.intro (fun h => by cases h)
          (And.intro (fun h => by cases h)
            (And.intro (Quotient.sound (Exists.intro 0 (Exists.intro 0 rfl)))
              (And.intro (Quotient.sound (Exists.intro 0 (Exists.intro 2 rfl)))
                (And.intro (fun h => by
                  have hnf := (eqN1_iff_nfWord_eq normB3 .one condOneN_b3 [.s1, .s2] [.s2, .s1]).mp
                    (Quotient.exact h)
                  cases hnf)
                  (And.intro (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl
                      (And.intro rfl (And.intro rfl (And.intro rfl rfl)))))))
                    (And.intro (Nonempty.intro (theorem12_monoidIso normB3 .one
                        condOneN_b3 condDiamondN_b3))
                      (corollary13_quotMonoid_residuallyFinite normB3 .one
                        condOneN_b3 condDiamondN_b3))))))))))

/-! ## Section 8: Example 24 - 3-Generator Semigroup `W` (Breadth `(11, 10)` and Non-Extendability) -/

/-- Three generators `{a, b, c}` for the semigroup `W` (`Example 24`). -/
inductive WGen : Type
  | a
  | b
  | c
  deriving DecidableEq

/-- `FinType` instance on `WGen`. -/
instance instFinTypeWGen : LhoteMS19.FinType WGen where
  elems := [.a, .b, .c]
  nodup := by decide
  complete x := by cases x <;> decide

/-- `FinAlpha` instance on `WGen`. -/
instance instFinAlphaWGen : Baudru21.FinAlpha WGen :=
  finAlphaOfFinType instFinTypeWGen

/-- Length-two rule `n2W` for `W`: `a a = c c = b c`, `b a = c b = a b`, `b b = c a = a c`. -/
def n2W : WGen -> WGen -> Prod WGen WGen
  | .a, .a => (.b, .c)
  | .b, .a => (.a, .b)
  | .c, .a => (.a, .c)
  | .b, .b => (.a, .c)
  | .c, .b => (.a, .b)
  | .c, .c => (.b, .c)
  | x, y => (x, y)

private def wTriplesList : List (Prod WGen (Prod WGen WGen)) :=
  LhoteMS19.FinType.elems.flatMap (fun u =>
    LhoteMS19.FinType.elems.flatMap (fun v =>
      LhoteMS19.FinType.elems.map (fun w => (u, (v, w)))))

/-- `n2W` is pairwise idempotent, and `[.a, .b, .c]` is the unique `AdjNormal` word of length `3`. -/
theorem ex24_w_idem_and_normal3 :
    (forall x y : WGen, n2W (n2W x y).1 (n2W x y).2 = n2W x y) /\
      AdjNormal n2W [.a, .b, .c] /\
      (forall w : List WGen, w.length = 3 -> AdjNormal n2W w -> w = [.a, .b, .c]) := by
  refine And.intro (fun x y => by cases x <;> cases y <;> rfl)
    (And.intro (And.intro rfl (And.intro rfl trivial)) ?_)
  intro w hlen hadj
  have hmem : Membership.mem (wordsOfLen LhoteMS19.FinType.elems 3) w :=
    mem_wordsOfLen_of_length LhoteMS19.FinType.complete 3 w hlen
  have hcheck : (wordsOfLen (LhoteMS19.FinType.elems : List WGen) 3).all (fun u =>
      !adjNormalBool n2W u || decide (u = [.a, .b, .c])) = true := by
    decide
  have hu := (List.all_eq_true.mp hcheck) w hmem
  cases hbool : adjNormalBool n2W w with
  | false =>
      have hf : adjNormalBool n2W w = true := (adjNormalBool_eq_true n2W w).mpr hadj
      rw [hbool] at hf
      cases hf
  | true =>
      rw [hbool] at hu
      simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at hu
      exact hu

/-- **Example 24 (`W` Breadth `(11, 10)` on `Q^3`):** every triple normalizes to
    `[.a, .b, .c]` within `<= 11` `alt212Pos` steps and `<= 10` `alt121Pos` steps,
    tightly on `[.c, .b, .a]` (neither `<= 10` `alt212Pos` nor `<= 9` `alt121Pos`
    reaches an `AdjNormal` word), while `CondDiamond` fails (`12` `eq_2121` failures
    and `18` `eq_1212` failures). -/
theorem ex24_w_breadth_11_10 :
    (forall x y z : WGen,
      applySeq n2W (alt212Pos 11) [x, y, z] = [.a, .b, .c] /\
        applySeq n2W (alt121Pos 10) [x, y, z] = [.a, .b, .c]) /\
      (forall l : Nat, l <= 10 -> Not (AdjNormal n2W (applySeq n2W (alt212Pos l) [.c, .b, .a]))) /\
      (forall l : Nat, l <= 9 -> Not (AdjNormal n2W (applySeq n2W (alt121Pos l) [.c, .b, .a]))) /\
      Not (CondDiamond n2W) /\
      (wTriplesList.filter (fun t =>
        decide (Not (n121 n2W t.1 t.2.1 t.2.2 = n2121 n2W t.1 t.2.1 t.2.2)))).length = 12 /\
      (wTriplesList.filter (fun t =>
        decide (Not (n121 n2W t.1 t.2.1 t.2.2 = n1212 n2W t.1 t.2.1 t.2.2)))).length = 18 := by
  have hall212 : checkAllTriplesBool LhoteMS19.FinType.elems (fun x y z =>
      decide (applySeq n2W (alt212Pos 11) [x, y, z] = [.a, .b, .c])) = true := by
    decide
  have hall121 : checkAllTriplesBool LhoteMS19.FinType.elems (fun x y z =>
      decide (applySeq n2W (alt121Pos 10) [x, y, z] = [.a, .b, .c])) = true := by
    decide
  have htight212 : (List.range 11).all (fun l =>
      !adjNormalBool n2W (applySeq n2W (alt212Pos l) [.c, .b, .a])) = true := by
    decide
  have htight121 : (List.range 10).all (fun l =>
      !adjNormalBool n2W (applySeq n2W (alt121Pos l) [.c, .b, .a])) = true := by
    decide
  refine And.intro (fun x y z => And.intro
      (of_decide_eq_true (forall_triples_of_checkAllTriplesBool _ hall212 x y z))
      (of_decide_eq_true (forall_triples_of_checkAllTriplesBool _ hall121 x y z)))
    (And.intro (fun l hl hadj => by
        have hlt : l < 11 := Nat.lt_succ_of_le hl
        have hb := (List.all_eq_true.mp htight212) l (List.mem_range.mpr hlt)
        have htrue := (adjNormalBool_eq_true n2W _).mpr hadj
        rw [htrue] at hb
        cases hb)
      (And.intro (fun l hl hadj => by
          have hlt : l < 10 := Nat.lt_succ_of_le hl
          have hb := (List.all_eq_true.mp htight121) l (List.mem_range.mpr hlt)
          have htrue := (adjNormalBool_eq_true n2W _).mpr hadj
          rw [htrue] at hb
          cases hb)
        (And.intro (fun hd => by cases hd.eq_2121 .a .b .a)
          (And.intro (by decide) (by decide)))))

/-- **Example 24 Non-Extendability:** ZERO length-4 words over `WGen` are `AdjNormal n2W`. -/
theorem ex24_w_no_adjNormal_len4 :
    forall w : List WGen, w.length = 4 -> Not (AdjNormal n2W w) := by
  intro w hlen hadj
  have hmem : Membership.mem (wordsOfLen LhoteMS19.FinType.elems 4) w :=
    mem_wordsOfLen_of_length LhoteMS19.FinType.complete 4 w hlen
  have hcheck : (wordsOfLen (LhoteMS19.FinType.elems : List WGen) 4).all
      (fun u => !adjNormalBool n2W u) = true := by
    decide
  have hnot := (List.all_eq_true.mp hcheck) w hmem
  have htrue := (adjNormalBool_eq_true n2W w).mpr hadj
  rw [htrue] at hnot
  cases hnot

/-- **Example 24 Refutation:** NO full quadratic normalisation `QuadNorm WGen` extends `n2W`. -/
theorem ex24_w_no_quadNorm :
    Not (Exists fun N : QuadNorm WGen => n2Pair N.toNormalisation = n2W) :=
  no_quadNorm_of_no_adjNormal_of_len n2W [.a, .a, .a, .a] ex24_w_no_adjNormal_len4

end PNP.Picantin19
