/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Picantin19MealyAndQuadNormCore

/-!
# Automaticon Bridge, Duality, and Right-Automaticity (Picantin 2019)

This module constructs the core bridge between automatic semigroups and automaton
semigroups for Matthieu Picantin, *"Automatic Semigroups vs Automaton Semigroups"*
(*ICALP 2019*, LIPIcs Vol. 132, Art. 124, pp. 124:1-124:15,
`doi:10.4230/LIPIcs.ICALP.2019.124`; full version `arXiv:1609.09364v5`,
`doi:10.48550/arXiv.1609.09364`):

1. **Semigroup / Monoid Quotients and Normal-Form Stripping:**
   - `SemigroupHom`, `SemigroupIso`, `QuotSemigroup` (`Q^+ / equiv_N`), and
     `QuotSemigroup1` (`Q^+ / equiv_{N,1}`).
   - Canonical unit-stripped normal form `nfWord` under unit Condition `(1)`.
2. **Automaticon `M_{Q,N}` and Dual Thurston Transducer `T_{Q,N}` (`Section 3-4`):**
   - `mealyOfN2` / `mealyOfNorm` and dual `thurstonOfN2` / `thurstonOfNorm`, with
     strict duality `d(T_{Q,N}) = M_{Q,N}` (`thurston_dual_eq_mealy`).
   - Exact cross-diagram congruence `EqN` (`eqN_cross_diagram`) and iterated
     left-to-right Thurston transducer evaluation (`normLTR_eq_normRTL`).
3. **Top-Approximation, Bottom-Approximation, Isomorphism, and Residual Finiteness:**
   - Top-approximation (`lemma10_eqN1_of_actionEq` and equal-length `EqN` lift),
     using the `k + l` unit-power bound.
   - Bidirectional bottom-approximation (`prop11_iff`) connecting `CondDiamond`
     with `<M_{Q,N}>^+` being a quotient of `Q^+ / equiv_N`, using the
     two-cycle closure (`two_cycle_normal_of_n121_eq_n2121`).
   - Main isomorphism (`theorem12_monoidIso`, `theorem12_semigroupIso`) and
     residual finiteness (`corollary13_quotMonoid_residuallyFinite`).
4. **Right-Automaticity via `Baudru21.FinDFA` (`Corollary 15`):**
   - The at-most-two leading units bound (`rtlInsert_drop2_allNonUnit`) and explicit
     pure Init-only `Baudru21.FinDFA` recognizers for normal forms, equality,
     unit, and right multiplication under Epstein-Thurston max-padding.
   - Explicit Myhill-Nerode refutation (`free1_rawPad_not_regular_fwd` and
     `free1_rawPad_not_regular_rev`) of raw product-length padding on `{a}^*`,
     contrasted with max-padding regularity (`free1_maxPad_regular`).
-/

set_option autoImplicit false

namespace PNP.Picantin19

/-! ## Section 1: Semigroup Quotients, Normal Forms, and Unit Stripping -/

/-- Semigroup homomorphism between `(M1, mul1)` and `(M2, mul2)`. -/
structure SemigroupHom (M1 M2 : Type) (mul1 : M1 -> M1 -> M1) (mul2 : M2 -> M2 -> M2) where
  toFun : M1 -> M2
  map_mul : forall a b : M1, toFun (mul1 a b) = mul2 (toFun a) (toFun b)

/-- Explicit semigroup isomorphism between `(M1, mul1)` and `(M2, mul2)`. -/
structure SemigroupIso (M1 M2 : Type) (mul1 : M1 -> M1 -> M1) (mul2 : M2 -> M2 -> M2) where
  toFun : M1 -> M2
  invFun : M2 -> M1
  left_inv : forall x : M1, invFun (toFun x) = x
  right_inv : forall y : M2, toFun (invFun y) = y
  map_mul : forall a b : M1, toFun (mul1 a b) = mul2 (toFun a) (toFun b)

private def quotLift2S {alpha beta : Type} {sa : Setoid alpha}
    (f : alpha -> alpha -> beta)
    (h : forall a1 b1 a2 b2 : alpha, sa.r a1 a2 -> sa.r b1 b2 -> f a1 b1 = f a2 b2) :
    Quotient sa -> Quotient sa -> beta :=
  Quotient.lift
    (fun a => Quotient.lift (fun b => f a b)
      (fun b1 b2 hb => h a b1 a b2 (sa.iseqv.refl a) hb))
    (fun a1 a2 ha => funext (fun q =>
      @Quotient.ind alpha sa
        (fun q0 => Quotient.lift (fun b0 => f a1 b0)
            (fun b1 b2 hb => h a1 b1 a1 b2 (sa.iseqv.refl a1) hb) q0 =
          Quotient.lift (fun b0 => f a2 b0)
            (fun b1 b2 hb => h a2 b1 a2 b2 (sa.iseqv.refl a2) hb) q0)
        (fun b => h a1 b a2 b ha (sa.iseqv.refl b))
        q))

/-- `EqN` is reflexive. -/
theorem eqN_refl {Q : Type} (N : Normalisation Q) (u : List Q) : EqN N u u := rfl

/-- `EqN` is symmetric. -/
theorem eqN_symm {Q : Type} (N : Normalisation Q) {u v : List Q} (h : EqN N u v) : EqN N v u :=
  h.symm

/-- `EqN` is transitive. -/
theorem eqN_trans {Q : Type} (N : Normalisation Q) {u v w : List Q}
    (h1 : EqN N u v) (h2 : EqN N v w) : EqN N u w :=
  h1.trans h2

/-- `EqN` is left-congruent with respect to word concatenation. -/
theorem eqN_append_left {Q : Type} (N : Normalisation Q) (x : List Q) {u v : List Q}
    (h : EqN N u v) : EqN N (x ++ u) (x ++ v) := by
  have hL : N.n (x ++ u) = N.n (x ++ N.n u) := by
    simpa [List.append_nil] using (N.ctx x u []).symm
  have hR : N.n (x ++ v) = N.n (x ++ N.n v) := by
    simpa [List.append_nil] using (N.ctx x v []).symm
  exact hL.trans ((congrArg (fun t => N.n (x ++ t)) h).trans hR.symm)

/-- `EqN` is right-congruent with respect to word concatenation. -/
theorem eqN_append_right {Q : Type} (N : Normalisation Q) {u v : List Q} (y : List Q)
    (h : EqN N u v) : EqN N (u ++ y) (v ++ y) := by
  have hL : N.n (u ++ y) = N.n (N.n u ++ y) := by
    simpa [List.nil_append] using (N.ctx [] u y).symm
  have hR : N.n (v ++ y) = N.n (N.n v ++ y) := by
    simpa [List.nil_append] using (N.ctx [] v y).symm
  exact hL.trans ((congrArg (fun t => N.n (t ++ y)) h).trans hR.symm)

/-- `EqN` is a two-sided congruence for word concatenation. -/
theorem eqN_append {Q : Type} (N : Normalisation Q) {u1 u2 v1 v2 : List Q}
    (hu : EqN N u1 u2) (hv : EqN N v1 v2) : EqN N (u1 ++ v1) (u2 ++ v2) :=
  eqN_trans N (eqN_append_right N v1 hu) (eqN_append_left N u2 hv)

/-- Setoid on `PosWord Q` modulo `EqN N`. -/
def posEqNSetoid {Q : Type} (N : Normalisation Q) : Setoid (PosWord Q) where
  r u v := EqN N u.1 v.1
  iseqv :=
    { refl := fun u => eqN_refl N u.1
      symm := fun h => eqN_symm N h
      trans := fun h1 h2 => eqN_trans N h1 h2 }

/-- Length-preserving semigroup quotient `Q^+ / equiv_N`. -/
abbrev QuotSemigroup {Q : Type} (N : Normalisation Q) : Type :=
  Quotient (posEqNSetoid N)

/-- Multiplication on `QuotSemigroup N`. -/
def quotSemigroupMul {Q : Type} (N : Normalisation Q) :
    QuotSemigroup N -> QuotSemigroup N -> QuotSemigroup N :=
  quotLift2S
    (fun u v => Quotient.mk (posEqNSetoid N)
      (Subtype.mk (u.1 ++ v.1) (fun h => u.2 (List.append_eq_nil_iff.mp h).1)))
    (fun _ _ _ _ hu hv => Quotient.sound (eqN_append N hu hv))

/-- Associativity of `quotSemigroupMul`. -/
theorem quotSemigroupMul_assoc {Q : Type} (N : Normalisation Q)
    (x y z : QuotSemigroup N) :
    quotSemigroupMul N (quotSemigroupMul N x y) z =
      quotSemigroupMul N x (quotSemigroupMul N y z) := by
  induction x using Quotient.ind with
  | _ u =>
    induction y using Quotient.ind with
    | _ v =>
      induction z using Quotient.ind with
      | _ w =>
        exact Quotient.sound (by
          change EqN N ((u.1 ++ v.1) ++ w.1) (u.1 ++ (v.1 ++ w.1))
          rw [List.append_assoc]
          exact eqN_refl N _)

/-- Setoid on `PosWord Q` modulo the unit-extended congruence `EqN1`. -/
def posEqN1Setoid {Q : Type} (N : QuadNorm Q) (u1 : Q)
    (h1 : CondOneN N.toNormalisation u1) : Setoid (PosWord Q) where
  r u v := EqN1 N.toNormalisation u1 u.1 v.1
  iseqv :=
    { refl := fun u => eqN1_refl N.toNormalisation u1 u.1
      symm := fun h => eqN1_symm N.toNormalisation u1 h
      trans := fun h1' h2' => eqN1_trans N u1 h1 h1' h2' }

/-- Semigroup presentation `Q^+ / equiv_{N,1}` identifying unit `u1` with identity. -/
abbrev QuotSemigroup1 {Q : Type} (N : QuadNorm Q) (u1 : Q)
    (h1 : CondOneN N.toNormalisation u1) : Type :=
  Quotient (posEqN1Setoid N u1 h1)

/-- Multiplication on `QuotSemigroup1 N u1 h1`. -/
def quotSemigroup1Mul {Q : Type} (N : QuadNorm Q) (u1 : Q)
    (h1 : CondOneN N.toNormalisation u1) :
    QuotSemigroup1 N u1 h1 -> QuotSemigroup1 N u1 h1 -> QuotSemigroup1 N u1 h1 :=
  quotLift2S
    (fun u v => Quotient.mk (posEqN1Setoid N u1 h1)
      (Subtype.mk (u.1 ++ v.1) (fun h => u.2 (List.append_eq_nil_iff.mp h).1)))
    (fun _ u2 v1 _ hu hv => Quotient.sound (eqN1_trans N u1 h1
      (eqN1_append_right N u1 u2.1 hu) (eqN1_append_left N u1 h1 v1.1 hv)))

/-- Associativity of `quotSemigroup1Mul`. -/
theorem quotSemigroup1Mul_assoc {Q : Type} (N : QuadNorm Q) (u1 : Q)
    (h1 : CondOneN N.toNormalisation u1) (x y z : QuotSemigroup1 N u1 h1) :
    quotSemigroup1Mul N u1 h1 (quotSemigroup1Mul N u1 h1 x y) z =
      quotSemigroup1Mul N u1 h1 x (quotSemigroup1Mul N u1 h1 y z) := by
  induction x using Quotient.ind with
  | _ u =>
    induction y using Quotient.ind with
    | _ v =>
      induction z using Quotient.ind with
      | _ w =>
        exact Quotient.sound (by
          change EqN1 N.toNormalisation u1 ((u.1 ++ v.1) ++ w.1) (u.1 ++ (v.1 ++ w.1))
          rw [List.append_assoc]
          exact eqN1_refl N.toNormalisation u1 _)

/-- Predicate asserting that no letter of `w` equals the unit `u1`. -/
def AllNonUnit {Q : Type} (u1 : Q) (w : List Q) : Prop :=
  forall x : Q, Membership.mem w x -> Not (x = u1)

/-- `AllNonUnit` is decidable when `Q` has `DecidableEq`. -/
instance instDecidableAllNonUnit {Q : Type} [DecidableEq Q] (u1 : Q) (w : List Q) :
    Decidable (AllNonUnit u1 w) :=
  decidable_of_iff (w.all (fun x => decide (Not (x = u1))) = true)
    (by simp only [List.all_eq_true, decide_eq_true_eq, AllNonUnit])

/-- Strip all leading copies of `u1` from a word `w`. -/
def stripLeadingUnits {Q : Type} [DecidableEq Q] (u1 : Q) : List Q -> List Q
  | [] => []
  | x :: xs => if x = u1 then stripLeadingUnits u1 xs else x :: xs

/-- Canonical unit-stripped normal form of `w` modulo `EqN1`. -/
def nfWord {Q : Type} [DecidableEq Q] (N : Normalisation Q) (u1 : Q) (w : List Q) : List Q :=
  stripLeadingUnits u1 (N.n w)

/-- Predicate characterizing normal-form representatives (`AdjNormal` and unit-free). -/
def IsNormalFormWord {Q : Type} (N : QuadNorm Q) (u1 : Q) (w : List Q) : Prop :=
  AdjNormal (n2Pair N.toNormalisation) w /\ AllNonUnit u1 w

/-- If `CondDiamond (n2Pair N)` holds, `N.n w` equals `normRTL (n2Pair N) w`. -/
theorem QuadNorm.n_eq_normRTL {Q : Type} (N : QuadNorm Q)
    (hd : CondDiamond (n2Pair N.toNormalisation)) (w : List Q) :
    N.n w = normRTL (n2Pair N.toNormalisation) w := by
  let n2 := n2Pair N.toNormalisation
  have hadj : AdjNormal n2 (normRTL n2 w) := normRTL_adjNormal n2 hd w
  have hnf : N.n (normRTL n2 w) = normRTL n2 w := (N.normal_iff_factors _).mpr hadj
  have hpos : N.n (normRTL n2 w) = N.n w := by
    have hr := N.reach_normal w
    have h1 := normRTL_applySeq_eq n2 hd
    match hr with
    | Exists.intro pos (And.intro _ hseq) =>
      have hseq_rtl := h1 pos w
      rw [hseq] at hseq_rtl
      have hadj_n : AdjNormal n2 (N.n w) := (N.normal_iff_factors (N.n w)).mp (N.idem w)
      have hfix : normRTL n2 (N.n w) = N.n w := normRTL_of_adjNormal n2 (N.n w) hadj_n
      rw [hfix] at hseq_rtl
      rw [hnf, hseq_rtl]
  exact hpos.symm.trans hnf

/-- In an `AdjNormal` word under `CondOne`, any occurrence of `u1` forces the prefix to be `u1`. -/
theorem adjNormal_unit_prefix {Q : Type} {n2 : Q -> Q -> Prod Q Q} {u1 : Q}
    (h1 : CondOne n2 u1) :
    forall {a b : Q} {w : List Q}, AdjNormal n2 (a :: b :: w) ->
      Membership.mem (b :: w) u1 -> a = u1 /\ b = u1
  | a, b, [], hadj, hmem => by
      have hb : b = u1 := (List.mem_singleton.mp hmem).symm
      rw [hb] at hadj
      have heq : (a, u1) = (u1, a) := (hadj.1).symm.trans (h1 a).2
      exact And.intro (congrArg Prod.fst heq) hb
  | a, b, c :: w, hadj, hmem => by
      cases List.mem_cons.mp hmem with
      | inl hbu =>
          have hb : b = u1 := hbu.symm
          rw [hb] at hadj
          have heq : (a, u1) = (u1, a) := (hadj.1).symm.trans (h1 a).2
          exact And.intro (congrArg Prod.fst heq) hb
      | inr hcw =>
          have ih := adjNormal_unit_prefix h1 hadj.2 hcw
          have hb : b = u1 := ih.1
          rw [hb] at hadj
          have heq : (a, u1) = (u1, a) := (hadj.1).symm.trans (h1 a).2
          exact And.intro (congrArg Prod.fst heq) hb

private theorem adjNormal_tail {Q : Type} {n2 : Q -> Q -> Prod Q Q} :
    forall {a : Q} {w : List Q}, AdjNormal n2 (a :: w) -> AdjNormal n2 w
  | _, [], _ => trivial
  | _, _ :: _, h => h.2

private theorem adjNormal_append_right {Q : Type} (n2 : Q -> Q -> Prod Q Q) :
    forall {u v : List Q}, AdjNormal n2 (u ++ v) -> AdjNormal n2 v
  | [], _, h => h
  | [_], [], _ => trivial
  | [_], _ :: _, h => h.2
  | _ :: b :: u, _, h => adjNormal_append_right n2 (u := b :: u) h.2

/-- Every `AdjNormal` word under `CondOne` splits into leading `u1`s followed by `AllNonUnit`. -/
theorem adjNormal_decompose_units {Q : Type} [DecidableEq Q] {n2 : Q -> Q -> Prod Q Q}
    {u1 : Q} (h1 : CondOne n2 u1) :
    forall w : List Q, AdjNormal n2 w ->
      (Exists fun r : Nat => w = List.replicate r u1 ++ stripLeadingUnits u1 w) /\
        AllNonUnit u1 (stripLeadingUnits u1 w) /\ AdjNormal n2 (stripLeadingUnits u1 w)
  | [], _ => And.intro (Exists.intro 0 rfl) (And.intro (fun _ h => absurd h List.not_mem_nil) trivial)
  | a :: w, hadj => by
      by_cases ha : a = u1
      . have hs : stripLeadingUnits u1 (a :: w) = stripLeadingUnits u1 w := ite_true_of ha _ _
        rw [hs]
        match adjNormal_decompose_units h1 w (adjNormal_tail hadj) with
        | And.intro (Exists.intro r hr) (And.intro hnon hadj_s) =>
          refine And.intro (Exists.intro (r + 1) ?_) (And.intro hnon hadj_s)
          rw [List.replicate_succ, List.cons_append, ha]
          exact congrArg (fun t => u1 :: t) hr
      . have hs : stripLeadingUnits u1 (a :: w) = a :: w := ite_false_of ha _ _
        rw [hs]
        refine And.intro (Exists.intro 0 rfl) (And.intro ?_ hadj)
        intro x hx hx1
        rw [hx1] at hx
        cases List.mem_cons.mp hx with
        | inl h0 => exact ha h0.symm
        | inr htail =>
            cases w with
            | nil => exact List.not_mem_nil htail
            | cons b w' => exact ha (adjNormal_unit_prefix h1 hadj htail).1

private theorem stripLeadingUnits_replicate_append {Q : Type} [DecidableEq Q] (u1 : Q) :
    forall (r : Nat) (w : List Q),
      stripLeadingUnits u1 (List.replicate r u1 ++ w) = stripLeadingUnits u1 w
  | 0, _ => by simp
  | r + 1, w => by
      rw [List.replicate_succ, List.cons_append]
      simp only [stripLeadingUnits]
      exact stripLeadingUnits_replicate_append u1 r w

private theorem stripLeadingUnits_of_allNonUnit {Q : Type} [DecidableEq Q] {u1 : Q} :
    forall {w : List Q}, AllNonUnit u1 w -> stripLeadingUnits u1 w = w
  | [], _ => rfl
  | a :: w, hnon => by
      have ha : Not (a = u1) := hnon a List.mem_cons_self
      simp only [stripLeadingUnits, ite_false_of ha]

private theorem replicate_add_eq' {alpha : Type} (a : alpha) :
    forall m n : Nat, List.replicate m a ++ List.replicate n a = List.replicate (m + n) a
  | 0, n => by simp
  | m + 1, n => by
      rw [List.replicate_succ, List.cons_append, replicate_add_eq' a m n, Nat.succ_add, List.replicate_succ]

/-- `nfWord` respects and characterizes `EqN1` for any `QuadNorm Q` under `CondOne`. -/
theorem eqN1_iff_nfWord_eq {Q : Type} [DecidableEq Q] (N : QuadNorm Q) (u1 : Q)
    (h1 : CondOneN N.toNormalisation u1) (u v : List Q) :
    EqN1 N.toNormalisation u1 u v <->
      nfWord N.toNormalisation u1 u = nfWord N.toNormalisation u1 v := by
  constructor
  . intro h
    match h with
    | Exists.intro a (Exists.intro b hab) =>
      rw [N.n_replicate_one_append u1 h1, N.n_replicate_one_append u1 h1] at hab
      have hs := congrArg (stripLeadingUnits u1) hab
      rw [stripLeadingUnits_replicate_append, stripLeadingUnits_replicate_append] at hs
      exact hs
  . intro hnf
    have hadj_u : AdjNormal (n2Pair N.toNormalisation) (N.n u) :=
      (N.normal_iff_factors (N.n u)).mp (N.idem u)
    have hadj_v : AdjNormal (n2Pair N.toNormalisation) (N.n v) :=
      (N.normal_iff_factors (N.n v)).mp (N.idem v)
    match (adjNormal_decompose_units h1 (N.n u) hadj_u).1,
        (adjNormal_decompose_units h1 (N.n v) hadj_v).1 with
    | Exists.intro ru hru, Exists.intro rv hrv =>
      refine Exists.intro rv (Exists.intro ru ?_)
      rw [N.n_replicate_one_append u1 h1, N.n_replicate_one_append u1 h1]
      rw [hru, hrv]
      dsimp only [nfWord] at hnf
      rw [hnf, <- List.append_assoc, <- List.append_assoc,
        replicate_add_eq', replicate_add_eq', Nat.add_comm rv ru]

/-- `nfWord N u1 w` is always a valid `IsNormalFormWord`. -/
theorem isNormalFormWord_nfWord {Q : Type} [DecidableEq Q] (N : QuadNorm Q) (u1 : Q)
    (h1 : CondOneN N.toNormalisation u1) (w : List Q) :
    IsNormalFormWord N u1 (nfWord N.toNormalisation u1 w) := by
  have hadj : AdjNormal (n2Pair N.toNormalisation) (N.n w) :=
    (N.normal_iff_factors (N.n w)).mp (N.idem w)
  have hd := (adjNormal_decompose_units h1 (N.n w) hadj).2
  exact And.intro hd.2 hd.1

/-- Every word `w` is `EqN1`-equivalent to `nfWord N u1 w`. -/
theorem eqN1_nfWord {Q : Type} [DecidableEq Q] (N : QuadNorm Q) (u1 : Q)
    (h1 : CondOneN N.toNormalisation u1) (w : List Q) :
    EqN1 N.toNormalisation u1 (nfWord N.toNormalisation u1 w) w := by
  have hadj : AdjNormal (n2Pair N.toNormalisation) (N.n w) :=
    (N.normal_iff_factors (N.n w)).mp (N.idem w)
  match (adjNormal_decompose_units h1 (N.n w) hadj).1 with
  | Exists.intro r hr =>
    refine Exists.intro r (Exists.intro 0 ?_)
    have hnf_n : N.n (nfWord N.toNormalisation u1 w) = nfWord N.toNormalisation u1 w :=
      (N.normal_iff_factors _).mpr (isNormalFormWord_nfWord N u1 h1 w).1
    rw [N.n_replicate_one_append u1 h1, hnf_n, List.replicate_zero, List.nil_append]
    exact hr.symm

/-- `nfWord` fixes every `IsNormalFormWord`. -/
theorem nfWord_of_isNormalFormWord {Q : Type} [DecidableEq Q] (N : QuadNorm Q) (u1 : Q)
    {w : List Q} (hw : IsNormalFormWord N u1 w) : nfWord N.toNormalisation u1 w = w := by
  dsimp only [nfWord]
  rw [(N.normal_iff_factors w).mpr hw.1]
  exact stripLeadingUnits_of_allNonUnit hw.2

/-! ## Section 2: Automaticon `M_{Q,N}`, Dual Thurston `T_{Q,N}`, and Cross-Diagrams -/

/-- The Mealy automaton `M_{Q,n}` associated with a length-two rule `n2` (`Definition 9`):
    for `n2 i x = (tau_i(x), sigma_x(i))`, state `x` reading `i` outputs `sigma_x(i)`
    and transitions to `tau_i(x)`. -/
def mealyOfN2 {Q : Type} (n2 : Q -> Q -> Prod Q Q) : MealyAuto Q Q where
  tau i x := (n2 i x).1
  sigma x i := (n2 i x).2

/-- The Mealy automaton `M_{Q,N}` associated with a normalisation `(Q, N)`. -/
def mealyOfNorm {Q : Type} (N : Normalisation Q) : MealyAuto Q Q :=
  mealyOfN2 (n2Pair N)

/-- The Thurston normal-form transducer `T_{Q,n}` (`Definition 14`), literally the dual
    of `M_{Q,n}` (`T_{Q,n} = d(M_{Q,n})`). -/
def thurstonOfN2 {Q : Type} (n2 : Q -> Q -> Prod Q Q) : MealyAuto Q Q :=
  (mealyOfN2 n2).dual

/-- The Thurston transducer `T_{Q,N} = d(M_{Q,N})` for a normalisation `(Q, N)`. -/
def thurstonOfNorm {Q : Type} (N : Normalisation Q) : MealyAuto Q Q :=
  (mealyOfNorm N).dual

/-- Strict Mealy duality between `M_{Q,N}` and Thurston's transducer `T_{Q,N}` (`Corollary 15`). -/
theorem thurston_dual_eq_mealy {Q : Type} (n2 : Q -> Q -> Prod Q Q) :
    (thurstonOfN2 n2).dual = mealyOfN2 n2 := rfl

/-- `tauWord` on a singleton state word `[x]` collapses to `[tauRun M x s]`. -/
theorem tauWord_singleton {Q Sigma : Type} (A : MealyAuto Q Sigma) :
    forall (s : List Sigma) (x : Q), tauWord A s [x] = [tauRun A x s]
  | [], _ => rfl
  | i :: s, x => tauWord_singleton A s (A.tau i x)

/-- `tauWord` splits over `x :: w` via `tauRun` and `sigmaLetter`. -/
theorem tauWord_cons_state {Q Sigma : Type} (A : MealyAuto Q Sigma) (s : List Sigma)
    (x : Q) (w : List Q) :
    tauWord A s (x :: w) = tauRun A x s :: tauWord A (sigmaLetter A x s) w := by
  have h := sigmaWord_cons_input A.dual s x w
  have h1 : sigmaWord A.dual s [x] = [tauRun A x s] := tauWord_singleton A s x
  have h2 : tauLetter A.dual x s = sigmaLetter A x s := rfl
  change tauWord A s (x :: w) = sigmaWord A.dual s [x] ++ sigmaWord A.dual (tauLetter A.dual x s) w at h
  rw [h1, h2] at h
  exact h

/-- Single-state cross-diagram congruence: `s^R ++ [x] equiv_N tau_s(x) :: (sigma_x(s))^R`. -/
theorem eqN_cross_diagram_letter {Q : Type} (N : Normalisation Q) (x : Q) :
    forall s : List Q,
      EqN N (s.reverse ++ [x])
        (tauRun (mealyOfNorm N) x s :: (sigmaLetter (mealyOfNorm N) x s).reverse)
  | [] => eqN_refl N [x]
  | i :: s => by
      let M := mealyOfNorm N
      have hpair : EqN N [i, x] [M.tau i x, M.sigma x i] := by
        change N.n [i, x] = N.n [(n2Pair N i x).1, (n2Pair N i x).2]
        rw [<- n_pair_eq N i x, N.idem]
      have hs1 : EqN N ((i :: s).reverse ++ [x]) (s.reverse ++ [M.tau i x, M.sigma x i]) := by
        rw [List.reverse_cons, List.append_assoc]
        exact eqN_append_left N s.reverse hpair
      have ih := eqN_cross_diagram_letter N (M.tau i x) s
      have hs2 : EqN N ((s.reverse ++ [M.tau i x]) ++ [M.sigma x i])
          ((tauRun M (M.tau i x) s :: (sigmaLetter M (M.tau i x) s).reverse) ++ [M.sigma x i]) :=
        eqN_append_right N [M.sigma x i] ih
      have hs1' : EqN N ((i :: s).reverse ++ [x]) ((s.reverse ++ [M.tau i x]) ++ [M.sigma x i]) := by
        simpa [List.append_assoc] using hs1
      have hfin : (tauRun M (M.tau i x) s :: (sigmaLetter M (M.tau i x) s).reverse) ++ [M.sigma x i] =
          tauRun M x (i :: s) :: (sigmaLetter M x (i :: s)).reverse := by
        simp only [tauRun, sigmaLetter, List.reverse_cons, List.cons_append]
      rw [hfin] at hs2
      exact eqN_trans N hs1' hs2

/-- Full cross-diagram congruence: `s^R ++ w equiv_N tau_s(w) ++ (sigma_w(s))^R`. -/
theorem eqN_cross_diagram {Q : Type} (N : Normalisation Q) :
    forall (w s : List Q),
      EqN N (s.reverse ++ w)
        (tauWord (mealyOfNorm N) s w ++ (sigmaWord (mealyOfNorm N) w s).reverse)
  | [], s => by
      simp only [List.append_nil, tauWord, sigmaWord, sigmaWord_nil_input]
      exact eqN_refl N s.reverse
  | x :: w, s => by
      let M := mealyOfNorm N
      have h1 : EqN N (s.reverse ++ (x :: w))
          ((tauRun M x s :: (sigmaLetter M x s).reverse) ++ w) := by
        have hx := eqN_append_right N w (eqN_cross_diagram_letter N x s)
        simpa [List.append_assoc] using hx
      have h2 := eqN_append_left N [tauRun M x s] (eqN_cross_diagram N w (sigmaLetter M x s))
      have h_rhs : [tauRun M x s] ++
          (tauWord M (sigmaLetter M x s) w ++ (sigmaWord M w (sigmaLetter M x s)).reverse) =
          tauWord M s (x :: w) ++ (sigmaWord M (x :: w) s).reverse := by
        rw [<- List.append_assoc]
        change (tauRun M x s :: tauWord M (sigmaLetter M x s) w) ++
            (sigmaWord M (x :: w) s).reverse =
          tauWord M s (x :: w) ++ (sigmaWord M (x :: w) s).reverse
        rw [tauWord_cons_state M s x w]
      rw [h_rhs] at h2
      exact eqN_trans N h1 (by simpa [List.cons_append] using h2)

/-- Single left-to-right sweep of `thurstonOfN2 n2` starting at state `q` on word `u`. -/
def ltrSweep {Q : Type} (n2 : Q -> Q -> Prod Q Q) : Q -> List Q -> Prod (List Q) Q
  | q, [] => ([], q)
  | q, a :: u =>
      let p := n2 q a
      let res := ltrSweep n2 p.2 u
      (p.1 :: res.1, res.2)

/-- `ltrSweep n2 q u` equals `(sigmaLetter (thurstonOfN2 n2) q u, tauRun (thurstonOfN2 n2) q u)`. -/
theorem ltrSweep_eq_thurston {Q : Type} (n2 : Q -> Q -> Prod Q Q) :
    forall (q : Q) (u : List Q),
      ltrSweep n2 q u = (sigmaLetter (thurstonOfN2 n2) q u, tauRun (thurstonOfN2 n2) q u)
  | _, [] => rfl
  | q, a :: u => by
      change ((n2 q a).1 :: (ltrSweep n2 (n2 q a).2 u).1, (ltrSweep n2 (n2 q a).2 u).2) =
        ((n2 q a).1 :: sigmaLetter (thurstonOfN2 n2) (n2 q a).2 u,
          tauRun (thurstonOfN2 n2) (n2 q a).2 u)
      rw [ltrSweep_eq_thurston n2 (n2 q a).2 u]

/-- Under `CondOne n2 u1`, running `thurstonOfN2 n2` from unit state `u1` on `q :: u`
    emits `u1` followed by `ltrSweep n2 q u`. -/
theorem thurston_from_unit {Q : Type} {n2 : Q -> Q -> Prod Q Q} {u1 : Q}
    (h1 : CondOne n2 u1) (q : Q) (u : List Q) :
    sigmaLetter (thurstonOfN2 n2) u1 (q :: u) = u1 :: (ltrSweep n2 q u).1 /\
      tauRun (thurstonOfN2 n2) u1 (q :: u) = (ltrSweep n2 q u).2 := by
  simp only [sigmaLetter, tauRun, thurstonOfN2, mealyOfN2, MealyAuto.dual, (h1 q).1]
  rw [ltrSweep_eq_thurston n2 q u]
  exact And.intro rfl rfl

private theorem ltrSweep_length {Q : Type} (n2 : Q -> Q -> Prod Q Q) :
    forall (q : Q) (u : List Q), (ltrSweep n2 q u).1.length = u.length
  | _, [] => rfl
  | q, a :: u => congrArg Nat.succ (ltrSweep_length n2 (n2 q a).2 u)

/-- Iterated Thurston transducer normalization (`normLTR`) via repeated `ltrSweep` passes. -/
def normLTR {Q : Type} (n2 : Q -> Q -> Prod Q Q) : List Q -> List Q
  | [] => []
  | q :: u =>
      let res := ltrSweep n2 q u
      have _hlen : res.1.length < (q :: u).length := by
        dsimp only [res]
        rw [ltrSweep_length]
        exact Nat.lt_succ_self u.length
      normLTR n2 res.1 ++ [res.2]
termination_by w => w.length

private theorem ltrSweep_append_singleton {Q : Type} (n2 : Q -> Q -> Prod Q Q) :
    forall (q : Q) (u : List Q) (z : Q),
      ltrSweep n2 q (u ++ [z]) =
        let r1 := ltrSweep n2 q u
        let p := n2 r1.2 z
        (r1.1 ++ [p.1], p.2)
  | _, [], _ => rfl
  | q, a :: u, z => by
      simp only [List.cons_append, ltrSweep]
      rw [ltrSweep_append_singleton n2 (n2 q a).2 u z]

private theorem applySeq_cons_shift {Q : Type} (n2 : Q -> Q -> Prod Q Q) :
    forall (pos : List Nat) (x : Q) (w : List Q),
      (forall i : Nat, Membership.mem pos i -> 1 <= i) ->
      applySeq n2 (pos.map (fun i => i + 1)) (x :: w) = x :: applySeq n2 pos w
  | [], _, _, _ => rfl
  | i :: pos, x, w, hpos => by
      simp only [List.map_cons, applySeq, List.foldl_cons]
      have hi1 : 1 <= i := hpos i List.mem_cons_self
      have hap : applyPos n2 (i + 1) (x :: w) = x :: applyPos n2 i w := by
        cases i with
        | zero => exact False.elim (Nat.not_succ_le_zero 0 hi1)
        | succ k => rfl
      change applySeq n2 (pos.map (fun j => j + 1)) (applyPos n2 (i + 1) (x :: w)) =
        x :: applySeq n2 pos (applyPos n2 i w)
      rw [hap]
      exact applySeq_cons_shift n2 pos x (applyPos n2 i w)
        (fun j hj => hpos j (List.mem_cons_of_mem i hj))

private theorem ltrSweep_applySeq_bounded {Q : Type} (n2 : Q -> Q -> Prod Q Q) :
    forall (q : Q) (u : List Q),
      Exists fun pos : List Nat =>
        (forall i : Nat, Membership.mem pos i -> 1 <= i) /\
          applySeq n2 pos (q :: u) = (ltrSweep n2 q u).1 ++ [(ltrSweep n2 q u).2]
  | _, [] => Exists.intro [] (And.intro (fun _ h => absurd h List.not_mem_nil) rfl)
  | q, a :: u => by
      match ltrSweep_applySeq_bounded n2 (n2 q a).2 u with
      | Exists.intro pos (And.intro hpos hreach) =>
        refine Exists.intro (1 :: pos.map (fun i => i + 1)) (And.intro ?_ ?_)
        . intro i hi
          cases List.mem_cons.mp hi with
          | inl h1 => rw [h1]; exact Nat.le_refl 1
          | inr hm =>
              simp only [List.mem_map] at hm
              match hm with
              | Exists.intro j (And.intro _ hj) =>
                rw [<- hj]; exact Nat.le_add_left 1 j
        . simp only [applySeq, List.foldl_cons]
          change applySeq n2 (pos.map (fun i => i + 1)) ((n2 q a).1 :: (n2 q a).2 :: u) = _
          rw [applySeq_cons_shift n2 pos (n2 q a).1 ((n2 q a).2 :: u) hpos, hreach]
          rfl

private theorem list_eq_nil_or_snoc {alpha : Type} :
    forall l : List alpha, l = [] \/ Exists fun l' => Exists fun a => l = l' ++ [a]
  | [] => Or.inl rfl
  | x :: xs =>
      match list_eq_nil_or_snoc xs with
      | Or.inl h => Or.inr (Exists.intro [] (Exists.intro x (by rw [h]; rfl)))
      | Or.inr (Exists.intro ys (Exists.intro a h)) =>
          Or.inr (Exists.intro (x :: ys) (Exists.intro a (by rw [h]; rfl)))

private theorem adjNormal_snoc_of_adjNormal_last {Q : Type} (n2 : Q -> Q -> Prod Q Q) :
    forall (u : List Q) (d r : Q),
      AdjNormal n2 (u ++ [d]) -> n2 d r = (d, r) -> AdjNormal n2 ((u ++ [d]) ++ [r])
  | [], _, _, _, hdr => And.intro hdr trivial
  | [_], _, _, h, hdr => And.intro h.1 (And.intro hdr trivial)
  | _ :: y :: u, d, r, h, hdr =>
      And.intro h.1 (adjNormal_snoc_of_adjNormal_last n2 (y :: u) d r h.2 hdr)

private theorem rtlInsert_snoc_step {Q : Type} (n2 : Q -> Q -> Prod Q Q) :
    forall (u : List Q) (x q : Q),
      rtlInsert n2 (u ++ [x]) q = rtlInsert n2 u (n2 x q).1 ++ [(n2 x q).2]
  | [], _, _ => rfl
  | b :: u, x, q => by
      have ih := rtlInsert_snoc_step n2 u x q
      simp only [rtlInsert, List.cons_append, rtlSweep] at ih |-
      have heq1 : (rtlSweep n2 (u ++ [x]) q).1 = (rtlSweep n2 u (n2 x q).1).1 :=
        congrArg List.head? ih |> fun h => Option.some.inj (by simpa using h)
      have heq2 : (rtlSweep n2 (u ++ [x]) q).2 = (rtlSweep n2 u (n2 x q).1).2 ++ [(n2 x q).2] :=
        congrArg List.tail ih |> fun h => by simpa using h
      rw [heq1, heq2]

private theorem ltrSweep_norm_adj_of_len {Q : Type} (n2 : Q -> Q -> Prod Q Q)
    (hd : CondDiamond n2) :
    forall (k : Nat) (q : Q) (u : List Q),
      u.length = k ->
      AdjNormal n2 (normRTL n2 (ltrSweep n2 q u).1 ++ [(ltrSweep n2 q u).2])
  | 0, _, [], _ => trivial
  | 0, _, _ :: _, h => by cases h
  | k + 1, q, u, hlen => by
      match list_eq_nil_or_snoc u with
      | Or.inl hnil => rw [hnil] at hlen; cases hlen
      | Or.inr (Exists.intro u' (Exists.intro z hu')) =>
        have hk : u'.length = k := by
          have := congrArg List.length hu'
          rw [List.length_append, List.length_singleton, hlen] at this
          exact (Nat.succ.inj this).symm
        subst hu'
        rw [ltrSweep_append_singleton]
        let r1 := ltrSweep n2 q u'
        let p := n2 r1.2 z
        change AdjNormal n2 (normRTL n2 (r1.1 ++ [p.1]) ++ [p.2])
        have hnorm_ins : normRTL n2 (r1.1 ++ [p.1]) = rtlInsert n2 (normRTL n2 r1.1) p.1 := by
          simp only [normRTL, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [hnorm_ins]
        have hadj_ins : AdjNormal n2 (rtlInsert n2 (normRTL n2 r1.1) p.1) :=
          rtlInsert_adjNormal n2 hd _ _ (normRTL_adjNormal n2 hd r1.1)
        have ih := ltrSweep_norm_adj_of_len n2 hd k q u' hk
        by_cases hu'_nil : normRTL n2 r1.1 = []
        . have hu'0 : u'.length = 0 := by
            rw [<- ltrSweep_length n2 q u', <- normRTL_length n2 r1.1, hu'_nil]; rfl
          have hu'_empty : u' = [] := List.eq_nil_of_length_eq_zero hu'0
          subst hu'_empty
          simp only [rtlInsert]
          exact And.intro (hd.idem q z) trivial
        . match list_eq_nil_or_snoc (normRTL n2 r1.1) with
          | Or.inl hn => exact False.elim (hu'_nil hn)
          | Or.inr (Exists.intro u0 (Exists.intro dk huk)) =>
            rw [huk] at ih
            have hdk_s : n2 dk r1.2 = (dk, r1.2) := by
              clear hadj_ins hnorm_ins
              have hsnoc : forall (xs : List Q) (x y : Q),
                  AdjNormal n2 (xs ++ [x, y]) -> n2 x y = (x, y) := by
                intro xs
                induction xs with
                | nil => intro x y h; exact h.1
                | cons _ xs0 ihx =>
                    intro x y h
                    cases xs0 with | nil => exact h.2.1 | cons _ _ => exact ihx x y h.2
              rw [List.append_assoc] at ih
              exact hsnoc u0 dk r1.2 ih
            rw [huk, rtlInsert_snoc_step n2 u0 dk p.1] at hadj_ins |-
            apply adjNormal_snoc_of_adjNormal_last n2 _ _ _ hadj_ins
            have h1212 := hd.eq_1212 dk r1.2 z
            have h121_eq : n121 n2 dk r1.2 z = ((n2 dk p.1).1, ((n2 dk p.1).2, p.2)) := by
              simp only [n121, step1, step2, hdk_s, p]
            dsimp only [n1212, step2] at h1212
            rw [h121_eq] at h1212
            exact Prod.ext (congrArg (fun t : Prod Q (Prod Q Q) => t.2.1) h1212.symm)
              (congrArg (fun t : Prod Q (Prod Q Q) => t.2.2) h1212.symm)

/-- Under `CondDiamond n2`, iterated `thurstonOfN2` evaluation `normLTR` equals `normRTL`. -/
theorem normLTR_eq_normRTL {Q : Type} (n2 : Q -> Q -> Prod Q Q) (hd : CondDiamond n2)
    (w : List Q) : normLTR n2 w = normRTL n2 w := by
  cases hw : w with
  | nil => rw [normLTR]; rfl
  | cons q u =>
      have _hlen : (ltrSweep n2 q u).1.length < w.length := by
        rw [hw, ltrSweep_length, List.length_cons]
        exact Nat.lt_succ_self u.length
      have ih := normLTR_eq_normRTL n2 hd (ltrSweep n2 q u).1
      rw [normLTR, ih]
      have hadj : AdjNormal n2 (normRTL n2 (ltrSweep n2 q u).1 ++ [(ltrSweep n2 q u).2]) :=
        ltrSweep_norm_adj_of_len n2 hd u.length q u rfl
      have hstep : normRTL n2 ((ltrSweep n2 q u).1 ++ [(ltrSweep n2 q u).2]) = normRTL n2 (q :: u) := by
        match ltrSweep_applySeq_bounded n2 q u with
        | Exists.intro pos (And.intro _ hseq) =>
          rw [<- hseq]; exact normRTL_applySeq_eq n2 hd pos (q :: u)
      have hleft : normRTL n2 (normRTL n2 (ltrSweep n2 q u).1 ++ [(ltrSweep n2 q u).2]) =
          normRTL n2 ((ltrSweep n2 q u).1 ++ [(ltrSweep n2 q u).2]) := by
        simp only [normRTL, List.foldl_append, List.foldl_cons, List.foldl_nil]
        change rtlInsert n2 (normRTL n2 (normRTL n2 (ltrSweep n2 q u).1)) _ =
          rtlInsert n2 (normRTL n2 (ltrSweep n2 q u).1) _
        rw [normRTL_of_adjNormal n2 _ (normRTL_adjNormal n2 hd _)]
      rw [<- normRTL_of_adjNormal n2 _ hadj, hleft, hstep]
termination_by w.length

/-- Iterated `thurstonOfNorm N` evaluation computes `N.n w` under `CondDiamond`. -/
theorem thurston_computes_norm {Q : Type} (N : QuadNorm Q)
    (hd : CondDiamond (n2Pair N.toNormalisation)) (w : List Q) :
    normLTR (n2Pair N.toNormalisation) w = N.n w :=
  (normLTR_eq_normRTL (n2Pair N.toNormalisation) hd w).trans (N.n_eq_normRTL hd w).symm

/-! ## Section 3: Lemma 10, Proposition 11, Theorem 12, and Residual Finiteness -/

/-- Under `CondOne`, unit state `u1` acts as the identity letter production in `M_{Q,N}`. -/
theorem sigmaLetter_mealy_one {Q : Type} (N : Normalisation Q) (u1 : Q) (h1 : CondOneN N u1) :
    forall s : List Q, sigmaLetter (mealyOfNorm N) u1 s = s
  | [] => rfl
  | i :: s => by
      simp only [sigmaLetter, mealyOfNorm, mealyOfN2, (h1 i).2]
      exact congrArg (fun t => i :: t) (sigmaLetter_mealy_one N u1 h1 s)

/-- Under `CondOne`, running `tau` from `u1` returns `u1`. -/
theorem tauRun_mealy_one {Q : Type} (N : Normalisation Q) (u1 : Q) (h1 : CondOneN N u1) :
    forall s : List Q, tauRun (mealyOfNorm N) u1 s = u1
  | [] => rfl
  | i :: s => by
      simp only [tauRun, mealyOfNorm, mealyOfN2, (h1 i).2]
      exact tauRun_mealy_one N u1 h1 s

/-- Under `CondOne`, `[u1]` acts as the identity on all input words in `M_{Q,N}`. -/
theorem actionEq_mealy_one_nil {Q : Type} (N : Normalisation Q) (u1 : Q) (h1 : CondOneN N u1) :
    ActionEq (mealyOfNorm N) [u1] [] :=
  fun s => sigmaLetter_mealy_one N u1 h1 s

/-- Under `CondOne`, `u1^r` acts as the identity on all input words in `M_{Q,N}`. -/
theorem sigmaWord_mealy_replicate_one {Q : Type} (N : Normalisation Q) (u1 : Q)
    (h1 : CondOneN N u1) :
    forall (r : Nat) (s : List Q), sigmaWord (mealyOfNorm N) (List.replicate r u1) s = s
  | 0, _ => rfl
  | r + 1, s => by
      rw [List.replicate_succ]
      change sigmaWord (mealyOfNorm N) (List.replicate r u1) (sigmaLetter (mealyOfNorm N) u1 s) = s
      rw [sigmaLetter_mealy_one N u1 h1 s]
      exact sigmaWord_mealy_replicate_one N u1 h1 r s

/-- Prepending `u1` to a state word fixes the first output of `tauWord`. -/
theorem tauWord_mealy_cons_one {Q : Type} (N : Normalisation Q) (u1 : Q) (h1 : CondOneN N u1) :
    forall (s w : List Q), tauWord (mealyOfNorm N) s (u1 :: w) = u1 :: tauWord (mealyOfNorm N) s w
  | [], _ => rfl
  | q :: s, w => by
      let M := mealyOfNorm N
      have hL : tauLetter M q (u1 :: w) = u1 :: tauLetter M q w := by
        simp only [tauLetter, sigmaLetter, MealyAuto.dual, M, mealyOfNorm, mealyOfN2, (h1 q).2]
      change tauWord M s (tauLetter M q (u1 :: w)) = u1 :: tauWord M s (tauLetter M q w)
      rw [hL]
      exact tauWord_mealy_cons_one N u1 h1 s (tauLetter M q w)

/-- Feeding a single `u1` into `tauWord` converts the leading state letter into `u1`. -/
theorem tauWord_mealy_one_head {Q : Type} (N : Normalisation Q) (u1 : Q) (h1 : CondOneN N u1)
    (x : Q) (w : List Q) :
    tauWord (mealyOfNorm N) [u1] (x :: w) = u1 :: sigmaLetter (mealyOfNorm N).dual x w := by
  simp only [tauWord, sigmaWord, sigmaLetter, MealyAuto.dual, mealyOfNorm, mealyOfN2, (h1 x).1]

/-- **Top-Approximation Unit Lemma:** feeding `u1^r` with `r >= |w|` yields `u1^{|w|}`. -/
theorem tauWord_mealy_replicate_one_le {Q : Type} (N : Normalisation Q) (u1 : Q)
    (h1 : CondOneN N u1) :
    forall (w : List Q) (r : Nat), w.length <= r ->
      tauWord (mealyOfNorm N) (List.replicate r u1) w = List.replicate w.length u1
  | [], _, _ => sigmaWord_nil_input _ _
  | x :: w, 0, hle => by cases hle
  | x :: w, r + 1, hle => by
      rw [List.replicate_succ]
      change tauWord (mealyOfNorm N) ([u1] ++ List.replicate r u1) (x :: w) = _
      rw [tauWord_append, tauWord_mealy_one_head N u1 h1, tauWord_mealy_cons_one N u1 h1]
      have hlen : (sigmaLetter (mealyOfNorm N).dual x w).length = w.length :=
        sigmaLetter_length _ x w
      have ih := tauWord_mealy_replicate_one_le N u1 h1 (sigmaLetter (mealyOfNorm N).dual x w) r
        (by rw [hlen]; exact Nat.lt_succ_iff.mp hle)
      rw [ih, hlen, List.length_cons, List.replicate_succ]

private theorem replicate_append {alpha : Type} (x : alpha) :
    forall (m n : Nat), List.replicate m x ++ List.replicate n x = List.replicate (m + n) x
  | 0, _ => by simp
  | m + 1, n => by
      rw [List.replicate_succ, List.cons_append, replicate_append x m n, Nat.succ_add, List.replicate_succ]

/-- **Lemma 10 (Top-Approximation, monoid form):** under `CondOne`, equal actions in
    `M_{Q,N}` on `u1^{|u| + |v|}` imply `EqN1 N u1 u v`. -/
theorem lemma10_eqN1_of_actionEq {Q : Type} (N : QuadNorm Q) (u1 : Q)
    (h1 : CondOneN N.toNormalisation u1) {u v : List Q}
    (hact : ActionEq (mealyOfNorm N.toNormalisation) u v) :
    EqN1 N.toNormalisation u1 u v := by
  let N0 := N.toNormalisation
  let r := u.length + v.length
  let s := List.replicate r u1
  have hzu : (sigmaWord (mealyOfNorm N0) u s).reverse = (sigmaWord (mealyOfNorm N0) v s).reverse := by
    rw [hact s]
  have hu_cd := eqN_cross_diagram N0 u s
  have hv_cd := eqN_cross_diagram N0 v s
  rw [List.reverse_replicate, tauWord_mealy_replicate_one_le N0 u1 h1 u r (Nat.le_add_right _ _)] at hu_cd
  rw [List.reverse_replicate, <- hzu, tauWord_mealy_replicate_one_le N0 u1 h1 v r (Nat.le_add_left _ _)] at hv_cd
  dsimp only [EqN] at hu_cd hv_cd
  rw [N.n_replicate_one_append u1 h1, N.n_replicate_one_append u1 h1] at hu_cd hv_cd
  have hswap : List.replicate v.length u1 ++
      (List.replicate u.length u1 ++ N0.n (sigmaWord (mealyOfNorm N0) u s).reverse) =
      List.replicate u.length u1 ++
        (List.replicate v.length u1 ++ N0.n (sigmaWord (mealyOfNorm N0) u s).reverse) := by
    rw [<- List.append_assoc, <- List.append_assoc, replicate_append, replicate_append, Nat.add_comm]
  have hcomb : List.replicate v.length u1 ++ (List.replicate r u1 ++ N0.n u) =
      List.replicate u.length u1 ++ (List.replicate r u1 ++ N0.n v) :=
    (congrArg (fun t => List.replicate v.length u1 ++ t) hu_cd).trans
      (hswap.trans (congrArg (fun t => List.replicate u.length u1 ++ t) hv_cd).symm)
  have hjoin : forall a b : Nat, forall w : List Q,
      List.replicate a u1 ++ (List.replicate b u1 ++ N0.n w) = N0.n (List.replicate (a + b) u1 ++ w) := by
    intro a b w
    rw [<- List.append_assoc, replicate_append, N.n_replicate_one_append u1 h1]
  rw [hjoin v.length r u, hjoin u.length r v] at hcomb
  exact Exists.intro (v.length + r) (Exists.intro (u.length + r) hcomb)

/-- **Lemma 10 (equal-length corollary):** `ActionEq` on equal-length words implies `EqN`. -/
theorem lemma10_eqN_of_actionEq_eq_len {Q : Type} (N : QuadNorm Q) (u1 : Q)
    (h1 : CondOneN N.toNormalisation u1) {u v : List Q}
    (hact : ActionEq (mealyOfNorm N.toNormalisation) u v) (hlen : u.length = v.length) :
    EqN N.toNormalisation u v :=
  eqN_of_eqN1_eq_len N u1 h1 (lemma10_eqN1_of_actionEq N u1 h1 hact) hlen

/-- Explicit witness explaining why `AutomatonSemigroup M_{Q,N}` identifies `[u1, u1]` and `[u1]`
    even though `EqN N [u1, u1] [u1]` fails by length preservation. -/
theorem actionEq_unit_pair_not_eqN {Q : Type} (N : Normalisation Q) (u1 : Q)
    (h1 : CondOneN N u1) :
    ActionEq (mealyOfNorm N) [u1, u1] [u1] /\ Not (EqN N [u1, u1] [u1]) := by
  refine And.intro ?_ ?_
  . intro s
    change sigmaWord (mealyOfNorm N) [u1] (sigmaLetter (mealyOfNorm N) u1 s) =
      sigmaLetter (mealyOfNorm N) u1 s
    rw [sigmaLetter_mealy_one N u1 h1 s, sigmaWord_singleton, sigmaLetter_mealy_one N u1 h1 s]
  . intro h
    have hl := EqN.length_eq h
    cases hl

/-- Bottom-approximation pair step: under `CondDiamond`, `n2 c d = (a, b)` implies
    `ActionEq (mealyOfNorm N) [a, b] [c, d]`. -/
theorem prop11_actionEq_pair_of_condDiamond {Q : Type} (N : Normalisation Q)
    (hd : CondDiamond (n2Pair N)) :
    forall (a b c d : Q), n2Pair N c d = (a, b) -> n2Pair N a b = (a, b) ->
      forall s : List Q, sigmaWord (mealyOfNorm N) [a, b] s = sigmaWord (mealyOfNorm N) [c, d] s
  | _, _, _, _, _, _, [] => rfl
  | a, b, c, d, hcd, hab, q :: s => by
      let n2 := n2Pair N
      let M := mealyOfNorm N
      have hsplit_ab := sigmaWord_cons_input M [a, b] q s
      have hsplit_cd := sigmaWord_cons_input M [c, d] q s
      let p0 := n2 q a
      let p0' := n2 p0.2 b
      let p1 := n2 q c
      let p1' := n2 p1.2 d
      have htau_ab : tauLetter M q [a, b] = [p0.1, p0'.1] := rfl
      have htau_cd : tauLetter M q [c, d] = [p1.1, p1'.1] := rfl
      have hsig_ab : sigmaWord M [a, b] [q] = [p0'.2] := rfl
      have hsig_cd : sigmaWord M [c, d] [q] = [p1'.2] := rfl
      have h121 : n121 n2 q c d = ((n2 p1.1 p1'.1).1, ((n2 p1.1 p1'.1).2, p1'.2)) := rfl
      have h2121 : n2121 n2 q c d = ((n2 p0.1 p0'.1).1, ((n2 p0.1 p0'.1).2, p0'.2)) := by
        simp only [n2121, n212, step2, step1, n2, hcd]
        rfl
      have heq_triple := (hd.eq_2121 q c d).symm
      rw [h2121, h121] at heq_triple
      have hq_eq : p0'.2 = p1'.2 := congrArg (fun t : Prod Q (Prod Q Q) => t.2.2) heq_triple
      have hp_eq : n2 p0.1 p0'.1 = n2 p1.1 p1'.1 :=
        Prod.ext (congrArg (@Prod.fst Q (Prod Q Q)) heq_triple)
          (congrArg (fun t : Prod Q (Prod Q Q) => t.2.1) heq_triple)
      let x := (n2 p0.1 p0'.1).1
      let y := (n2 p0.1 p0'.1).2
      have hxy : n2 x y = (x, y) := hd.idem p0.1 p0'.1
      have ih1 := prop11_actionEq_pair_of_condDiamond N hd x y p0.1 p0'.1 rfl hxy s
      have ih2 := prop11_actionEq_pair_of_condDiamond N hd x y p1.1 p1'.1 hp_eq.symm hxy s
      rw [hsplit_ab, hsplit_cd, hsig_ab, hsig_cd, htau_ab, htau_cd, hq_eq]
      exact congrArg (fun t => [p1'.2] ++ t) (ih1.symm.trans ih2)

/-- Under `CondDiamond`, `ActionEq` is invariant under single quadratic pair steps `applyPos0`. -/
theorem prop11_actionEq_applyPos0 {Q : Type} (N : Normalisation Q)
    (hd : CondDiamond (n2Pair N)) :
    forall (i : Nat) (w : List Q),
      ActionEq (mealyOfNorm N) (applyPos0 (n2Pair N) i w) w
  | 0, [] => fun _ => rfl
  | 0, [_] => fun _ => rfl
  | 0, a :: b :: rest => by
      intro s
      let n2 := n2Pair N
      let p := n2 a b
      have hpair := prop11_actionEq_pair_of_condDiamond N hd p.1 p.2 a b rfl (hd.idem a b) s
      change sigmaWord (mealyOfNorm N) ([p.1, p.2] ++ rest) s =
        sigmaWord (mealyOfNorm N) ([a, b] ++ rest) s
      rw [sigmaWord_append, sigmaWord_append, hpair]
  | _ + 1, [] => fun _ => rfl
  | i + 1, x :: w => by
      intro s
      have ih := prop11_actionEq_applyPos0 N hd i w (sigmaLetter (mealyOfNorm N) x s)
      change sigmaWord (mealyOfNorm N) ([x] ++ applyPos0 (n2Pair N) i w) s =
        sigmaWord (mealyOfNorm N) ([x] ++ w) s
      rw [sigmaWord_append, sigmaWord_append]
      exact ih

/-- Under `CondDiamond`, `ActionEq` is invariant under arbitrary `applySeq` rewriting. -/
theorem prop11_actionEq_applySeq {Q : Type} (N : Normalisation Q)
    (hd : CondDiamond (n2Pair N)) :
    forall (pos : List Nat) (w : List Q),
      ActionEq (mealyOfNorm N) (applySeq (n2Pair N) pos w) w
  | [], _ => fun _ => rfl
  | i :: pos, w => by
      intro s
      simp only [applySeq, List.foldl_cons]
      have h1 := prop11_actionEq_applySeq N hd pos (applyPos (n2Pair N) i w) s
      have h2 : ActionEq (mealyOfNorm N) (applyPos (n2Pair N) i w) w := by
        cases i with
        | zero => exact fun _ => rfl
        | succ k => exact prop11_actionEq_applyPos0 N hd k w
      exact h1.trans (h2 s)

/-- **Proposition 11 (`<=` direction):** Under `CondDiamond`, `EqN N u v -> ActionEq M_{Q,N} u v`. -/
theorem prop11_actionEq_of_eqN {Q : Type} (N : QuadNorm Q)
    (hd : CondDiamond (n2Pair N.toNormalisation)) {u v : List Q}
    (h : EqN N.toNormalisation u v) :
    ActionEq (mealyOfNorm N.toNormalisation) u v := by
  match N.reach_normal u, N.reach_normal v with
  | Exists.intro pu (And.intro _ hpu), Exists.intro pv (And.intro _ hpv) =>
    have hau := prop11_actionEq_applySeq N.toNormalisation hd pu u
    have hav := prop11_actionEq_applySeq N.toNormalisation hd pv v
    rw [hpu] at hau
    rw [hpv] at hav
    intro s
    exact (hau s).symm.trans ((congrArg (fun w => sigmaWord (mealyOfNorm N.toNormalisation) w s) h).trans (hav s))

/-- Surjective semigroup quotient homomorphism `Q^+ / equiv_N ->> <M_{Q,N}>^+` under `CondDiamond`. -/
def prop11_quotient_hom {Q : Type} (N : QuadNorm Q)
    (hd : CondDiamond (n2Pair N.toNormalisation)) :
    SemigroupHom (QuotSemigroup N.toNormalisation) (AutomatonSemigroup (mealyOfNorm N.toNormalisation))
      (quotSemigroupMul N.toNormalisation) (automatonSemigroupMul (mealyOfNorm N.toNormalisation)) where
  toFun := Quotient.lift (fun u => Quotient.mk (posActionSetoid (mealyOfNorm N.toNormalisation)) u)
    (fun _ _ h => Quotient.sound (prop11_actionEq_of_eqN N hd h))
  map_mul a b := by
    induction a using Quotient.ind with
    | _ u =>
      induction b using Quotient.ind with
      | _ v => rfl

/-- **Proposition 11 (`=>` direction):** If `CondOne` holds and `<M_{Q,N}>^+` is a quotient of
    `Q^+ / equiv_N`, then `CondDiamond` holds (via `two_cycle_normal_of_n121_eq_n2121`). -/
theorem prop11_condDiamond_of_quotient {Q : Type} (N : QuadNorm Q) (u1 : Q)
    (h1 : CondOneN N.toNormalisation u1)
    (hquot : forall u v : List Q, EqN N.toNormalisation u v ->
      ActionEq (mealyOfNorm N.toNormalisation) u v) :
    CondDiamond (n2Pair N.toNormalisation) /\ HasBreadth N 4 3 := by
  let n2 := n2Pair N.toNormalisation
  let M := mealyOfNorm N.toNormalisation
  have h121_eq_2121 : forall q c d : Q, n121 n2 q c d = n2121 n2 q c d := by
    intro q c d
    let a := (n2 c d).1
    let b := (n2 c d).2
    have hab : EqN N.toNormalisation [a, b] [c, d] := by
      change N.n [a, b] = N.n [c, d]
      rw [<- n_pair_eq N.toNormalisation c d, N.idem]
    have hact : ActionEq M [a, b] [c, d] := hquot [a, b] [c, d] hab
    let p0 := n2 q a
    let p0' := n2 p0.2 b
    let p1 := n2 q c
    let p1' := n2 p1.2 d
    have hsingle : sigmaWord M [a, b] [q] = sigmaWord M [c, d] [q] := hact [q]
    have hq_eq : p0'.2 = p1'.2 := (List.cons.inj hsingle).1
    have htail_act : ActionEq M [p0.1, p0'.1] [p1.1, p1'.1] := by
      intro v
      have hv := hact (q :: v)
      rw [sigmaWord_cons_input M [a, b] q v, sigmaWord_cons_input M [c, d] q v, hsingle] at hv
      exact List.append_cancel_left hv
    have hp_eqN : EqN N.toNormalisation [p0.1, p0'.1] [p1.1, p1'.1] :=
      lemma10_eqN_of_actionEq_eq_len N u1 h1 htail_act rfl
    change N.n [p0.1, p0'.1] = N.n [p1.1, p1'.1] at hp_eqN
    rw [n_pair_eq N.toNormalisation p0.1 p0'.1, n_pair_eq N.toNormalisation p1.1 p1'.1] at hp_eqN
    have hp_pair : n2 p0.1 p0'.1 = n2 p1.1 p1'.1 :=
      Prod.ext (List.cons.inj hp_eqN).1 (List.cons.inj (List.cons.inj hp_eqN).2).1
    have h2121_val : n2121 n2 q c d = ((n2 p0.1 p0'.1).1, ((n2 p0.1 p0'.1).2, p0'.2)) := by
      simp only [n2121, n212, step2, step1, n2]; rfl
    rw [show n121 n2 q c d = ((n2 p1.1 p1'.1).1, ((n2 p1.1 p1'.1).2, p1'.2)) from rfl,
      h2121_val, hp_pair, hq_eq]
  exact And.intro (two_cycle_normal_of_n121_eq_n2121 N h121_eq_2121).2.1
    (two_cycle_normal_of_n121_eq_n2121 N h121_eq_2121).2.2

/-- **Proposition 11 (full bidirectional characterization):** under `CondOne`, `M_{Q,N}` generates
    a quotient of `Q^+ / equiv_N` if and only if `CondDiamond` holds. -/
theorem prop11_iff {Q : Type} (N : QuadNorm Q) (u1 : Q) (h1 : CondOneN N.toNormalisation u1) :
    (forall u v : List Q, EqN N.toNormalisation u v ->
      ActionEq (mealyOfNorm N.toNormalisation) u v) <->
      CondDiamond (n2Pair N.toNormalisation) :=
  Iff.intro (fun hquot => (prop11_condDiamond_of_quotient N u1 h1 hquot).1)
    (fun hd _ _ h => prop11_actionEq_of_eqN N hd h)

/-- Under `CondOne` and `CondDiamond`, `ActionEq M_{Q,N} u v` holds iff `EqN1 N u1 u v`. -/
theorem actionEq_iff_eqN1 {Q : Type} (N : QuadNorm Q) (u1 : Q)
    (h1 : CondOneN N.toNormalisation u1) (hd : CondDiamond (n2Pair N.toNormalisation))
    (u v : List Q) :
    ActionEq (mealyOfNorm N.toNormalisation) u v <-> EqN1 N.toNormalisation u1 u v := by
  constructor
  . exact lemma10_eqN1_of_actionEq N u1 h1
  . intro h
    match h with
    | Exists.intro a (Exists.intro b hab) =>
      have hact_eqN := prop11_actionEq_of_eqN N hd hab
      intro s
      have ha : sigmaWord (mealyOfNorm N.toNormalisation) (List.replicate a u1 ++ u) s =
          sigmaWord (mealyOfNorm N.toNormalisation) u s := by
        rw [sigmaWord_append, sigmaWord_mealy_replicate_one N.toNormalisation u1 h1 a s]
      have hb : sigmaWord (mealyOfNorm N.toNormalisation) (List.replicate b u1 ++ v) s =
          sigmaWord (mealyOfNorm N.toNormalisation) v s := by
        rw [sigmaWord_append, sigmaWord_mealy_replicate_one N.toNormalisation u1 h1 b s]
      exact ha.symm.trans ((hact_eqN s).trans hb)

/-- **Theorem 12 (Monoid Isomorphism):** when `(Q, N)` satisfies `CondOne` and `CondDiamond`,
    the automaton monoid `<M_{Q,N}>_+^1` is isomorphic to `Q^* / equiv_{N,1}`. -/
def theorem12_monoidIso {Q : Type} (N : QuadNorm Q) (u1 : Q)
    (h1 : CondOneN N.toNormalisation u1) (hd : CondDiamond (n2Pair N.toNormalisation)) :
    MonoidIso (AutomatonMonoid (mealyOfNorm N.toNormalisation)) (QuotMonoid N u1 h1) where
  toFun := Quotient.lift (fun w => Quotient.mk (eqN1Setoid N u1 h1) w)
    (fun _ _ h => Quotient.sound ((actionEq_iff_eqN1 N u1 h1 hd _ _).mp h))
  invFun := Quotient.lift (fun w => Quotient.mk (actionSetoid (mealyOfNorm N.toNormalisation)) w)
    (fun _ _ h => Quotient.sound ((actionEq_iff_eqN1 N u1 h1 hd _ _).mpr h))
  left_inv x := Quotient.inductionOn x (fun _ => rfl)
  right_inv y := Quotient.inductionOn y (fun _ => rfl)
  map_one := rfl
  map_mul a b := by
    induction a using Quotient.ind with
    | _ u =>
      induction b using Quotient.ind with
      | _ v => rfl

/-- **Theorem 12 (Semigroup Isomorphism):** when `(Q, N)` satisfies `CondOne` and `CondDiamond`,
    the automaton semigroup `<M_{Q,N}>^+` is isomorphic to `Q^+ / equiv_{N,1}`. -/
def theorem12_semigroupIso {Q : Type} (N : QuadNorm Q) (u1 : Q)
    (h1 : CondOneN N.toNormalisation u1) (hd : CondDiamond (n2Pair N.toNormalisation)) :
    SemigroupIso (AutomatonSemigroup (mealyOfNorm N.toNormalisation)) (QuotSemigroup1 N u1 h1)
      (automatonSemigroupMul (mealyOfNorm N.toNormalisation)) (quotSemigroup1Mul N u1 h1) where
  toFun := Quotient.lift (fun w => Quotient.mk (posEqN1Setoid N u1 h1) w)
    (fun _ _ h => Quotient.sound ((actionEq_iff_eqN1 N u1 h1 hd _ _).mp h))
  invFun := Quotient.lift (fun w => Quotient.mk (posActionSetoid (mealyOfNorm N.toNormalisation)) w)
    (fun _ _ h => Quotient.sound ((actionEq_iff_eqN1 N u1 h1 hd _ _).mpr h))
  left_inv x := Quotient.inductionOn x (fun _ => rfl)
  right_inv y := Quotient.inductionOn y (fun _ => rfl)
  map_mul a b := by
    induction a using Quotient.ind with
    | _ u =>
      induction b using Quotient.ind with
      | _ v => rfl

/-- **Corollary 13 (Residual Finiteness, monoid form):** any finite-generator monoid with a
    quadratic normalisation satisfying `CondOne` and `CondDiamond` is residually finite. -/
theorem corollary13_quotMonoid_residuallyFinite {Q : Type} [DecidableEq Q] [LhoteMS19.FinType Q]
    (N : QuadNorm Q) (u1 : Q) (h1 : CondOneN N.toNormalisation u1)
    (hd : CondDiamond (n2Pair N.toNormalisation)) :
    ResiduallyFiniteMonoid (QuotMonoid N u1 h1) := by
  let iso := theorem12_monoidIso N u1 h1 hd
  intro x y hne
  have hne_auto : Not (iso.invFun x = iso.invFun y) := by
    intro heq
    exact hne ((iso.right_inv x).symm.trans ((congrArg iso.toFun heq).trans (iso.right_inv y)))
  match automatonMonoid_residuallyFinite (mealyOfNorm N.toNormalisation)
      (iso.invFun x) (iso.invFun y) hne_auto with
  | Exists.intro S (Exists.intro phi (And.intro hhom hsep)) =>
    refine Exists.intro S (Exists.intro (fun z => phi (iso.invFun z)) (And.intro ?_ hsep))
    intro a b
    have hmul_inv : iso.invFun (Baudru21.MonoidStr.mul a b) =
        Baudru21.MonoidStr.mul (iso.invFun a) (iso.invFun b) := by
      have h1' := iso.map_mul (iso.invFun a) (iso.invFun b)
      rw [iso.right_inv a, iso.right_inv b] at h1'
      exact ((iso.left_inv _).symm.trans (congrArg iso.invFun h1')).symm
    dsimp only
    rw [hmul_inv]
    exact hhom (iso.invFun a) (iso.invFun b)

/-- **Corollary 13 (Residual Finiteness, semigroup form):** `QuotSemigroup1 N u1 h1` is
    residually finite under `CondOne` and `CondDiamond`. -/
theorem corollary13_quotSemigroup1_residuallyFinite {Q : Type} [DecidableEq Q] [LhoteMS19.FinType Q]
    (N : QuadNorm Q) (u1 : Q) (h1 : CondOneN N.toNormalisation u1)
    (hd : CondDiamond (n2Pair N.toNormalisation)) :
    ResiduallyFiniteSemigroup (QuotSemigroup1 N u1 h1) (quotSemigroup1Mul N u1 h1) := by
  let iso := theorem12_semigroupIso N u1 h1 hd
  intro x y hne
  have hne_auto : Not (iso.invFun x = iso.invFun y) := by
    intro heq
    exact hne ((iso.right_inv x).symm.trans ((congrArg iso.toFun heq).trans (iso.right_inv y)))
  match automatonSemigroup_residuallyFinite (mealyOfNorm N.toNormalisation)
      (iso.invFun x) (iso.invFun y) hne_auto with
  | Exists.intro S (Exists.intro phi (And.intro hhom hsep)) =>
    refine Exists.intro S (Exists.intro (fun z => phi (iso.invFun z)) (And.intro ?_ hsep))
    intro a b
    have hmul_inv : iso.invFun (quotSemigroup1Mul N u1 h1 a b) =
        automatonSemigroupMul (mealyOfNorm N.toNormalisation) (iso.invFun a) (iso.invFun b) := by
      have h1' := iso.map_mul (iso.invFun a) (iso.invFun b)
      rw [iso.right_inv a, iso.right_inv b] at h1'
      exact ((iso.left_inv _).symm.trans (congrArg iso.invFun h1')).symm
    dsimp only
    rw [hmul_inv]
    exact hhom (iso.invFun a) (iso.invFun b)

/-! ## Section 4: Max-Padding Right-Automaticity (`Baudru21.FinDFA`) & Raw-Padding Refutation -/

/-- **At-Most-Two Leading Units Lemma:** inserting a single letter `q` via `rtlInsert` into a
    unit-free normal form `u` produces an `AdjNormal` word whose elements at indices `>= 2`
    contain zero unit elements `u1`. -/
theorem rtlInsert_drop2_allNonUnit {Q : Type} {n2 : Q -> Q -> Prod Q Q} {u1 : Q}
    (h1 : CondOne n2 u1) (hd : CondDiamond n2) (u : List Q) (q : Q)
    (hu_adj : AdjNormal n2 u) (hu_non : AllNonUnit u1 u) :
    AllNonUnit u1 ((rtlInsert n2 u q).drop 2) := by
  have hadj_ins : AdjNormal n2 (rtlInsert n2 u q) := rtlInsert_adjNormal n2 hd u q hu_adj
  cases u with
  | nil =>
      intro x hx
      exact absurd hx List.not_mem_nil
  | cons u0 u_tail =>
      cases u_tail with
      | nil =>
          intro x hx
          exact absurd hx List.not_mem_nil
      | cons u1_pos u' =>
          let r2 := rtlSweep n2 u' q
          let p1 := n2 u1_pos r2.1
          let p0 := n2 u0 p1.1
          have hrtl : rtlInsert n2 (u0 :: u1_pos :: u') q = p0.1 :: p0.2 :: p1.2 :: r2.2 := rfl
          rw [hrtl] at hadj_ins |-
          intro x hx hx1
          rw [hx1] at hx
          have hdrop : (p0.1 :: p0.2 :: p1.2 :: r2.2).drop 2 = p1.2 :: r2.2 := rfl
          rw [hdrop] at hx
          have hpref1 := adjNormal_unit_prefix h1 hadj_ins (List.mem_cons_of_mem p0.2 hx)
          have hpref2 := adjNormal_unit_prefix h1 hadj_ins.2 hx
          have hp02_u1 : p0.2 = u1 := hpref1.2
          have hp12_u1 : p1.2 = u1 := hpref2.2
          have hidem1 : n2 p1.1 p1.2 = (p1.1, p1.2) := hd.idem u1_pos r2.1
          rw [hp12_u1] at hidem1
          have hp11_u1 : p1.1 = u1 := by
            have heq := hidem1.symm.trans (h1 p1.1).2
            exact (Prod.mk.inj heq).1
          have hp0_eq : p0 = (u1, u0) := by
            change n2 u0 p1.1 = (u1, u0)
            rw [hp11_u1]
            exact (h1 u0).2
          have hu0_eq : u0 = u1 := (congrArg Prod.snd hp0_eq).symm.trans hp02_u1
          exact hu_non u0 List.mem_cons_self hu0_eq

/-- Left-pad a word `u` with `none` to length `n`. -/
def padLeft {alpha : Type} (u : List alpha) (n : Nat) : List (Option alpha) :=
  List.replicate (n - u.length) none ++ u.map some

/-- Epstein-Thurston max-padded two-tape encoding of `(u, v)`. -/
def maxPadPair {alpha : Type} (u v : List alpha) : List (Prod (Option alpha) (Option alpha)) :=
  let m := max u.length v.length
  (padLeft u m).zip (padLeft v m)

/-- Reversed (right-to-left) Epstein-Thurston max-padded two-tape encoding of `(u, v)`. -/
def maxPadRev {alpha : Type} (u v : List alpha) : List (Prod (Option alpha) (Option alpha)) :=
  (maxPadPair u v).reverse

private theorem padLeft_length {alpha : Type} (u : List alpha) {n : Nat} (hle : u.length <= n) :
    (padLeft u n).length = n := by
  simp only [padLeft, List.length_append, List.length_replicate, List.length_map]
  exact Nat.sub_add_cancel hle

private theorem zip_append_singleton {alpha beta : Type} :
    forall {xs : List alpha} {ys : List beta} (a : alpha) (b : beta), xs.length = ys.length ->
      (xs ++ [a]).zip (ys ++ [b]) = xs.zip ys ++ [(a, b)]
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | x :: xs, y :: ys, a, b, h =>
      congrArg (fun t => (x, y) :: t) (zip_append_singleton a b (Nat.succ.inj h))

private theorem zip_reverse_of_eq_len {alpha beta : Type} :
    forall {xs : List alpha} {ys : List beta}, xs.length = ys.length ->
      (xs.zip ys).reverse = xs.reverse.zip ys.reverse
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: xs, b :: ys, h => by
      have hlen : xs.length = ys.length := Nat.succ.inj h
      simp only [List.zip_cons_cons, List.reverse_cons]
      rw [zip_reverse_of_eq_len hlen,
        zip_append_singleton a b (by rw [List.length_reverse, List.length_reverse]; exact hlen)]

private def neBool {alpha : Type} [DecidableEq alpha] (a b : alpha) : Bool :=
  if a = b then false else true

private theorem ne_of_neBool {alpha : Type} [DecidableEq alpha] {a b : alpha}
    (h : neBool a b = true) : Not (a = b) := fun hab => by
  have h1 : neBool a b = false := by
    dsimp only [neBool]
    exact ite_true_of hab _ _
  rw [h1] at h
  cases h

private theorem neBool_of_ne {alpha : Type} [DecidableEq alpha] {a b : alpha}
    (h : Not (a = b)) : neBool a b = true := by
  dsimp only [neBool]
  exact ite_false_of h _ _

/-- `maxPadRev` on equal-length words equals `zip` of their mapped reverses. -/
theorem maxPadRev_eq_len {alpha : Type} {u v : List alpha} (hlen : u.length = v.length) :
    maxPadRev u v = (u.reverse.map some).zip (v.reverse.map some) := by
  dsimp only [maxPadRev, maxPadPair, padLeft]
  have hm : max u.length v.length = u.length := by rw [hlen, Nat.max_self]
  rw [hm, Nat.sub_self, hlen, Nat.sub_self]
  simp only [List.replicate_zero, List.nil_append]
  rw [zip_reverse_of_eq_len (by simp [hlen]), List.map_reverse, List.map_reverse]

/-- `maxPadRev` when `v.length = u.length + 1`. -/
theorem maxPadRev_succ_right {alpha : Type} (u : List alpha) (y : alpha) (v_tail : List alpha)
    (hlen : u.length = v_tail.length) :
    maxPadRev u (y :: v_tail) =
      (u.reverse.map some).zip (v_tail.reverse.map some) ++ [(none, some y)] := by
  dsimp only [maxPadRev, maxPadPair, padLeft]
  have hm : max u.length (y :: v_tail).length = u.length + 1 := by
    rw [List.length_cons, <- hlen]
    exact Nat.max_eq_right (Nat.le_succ u.length)
  have hsub1 : (u.length + 1) - u.length = 1 := Nat.add_sub_cancel_left u.length 1
  have hsub2 : (u.length + 1) - (y :: v_tail).length = 0 := by
    rw [List.length_cons, <- hlen, Nat.sub_self]
  rw [hm, hsub1, hsub2]
  simp only [List.replicate_one, List.replicate_zero, List.nil_append]
  have hlu : ([none] ++ u.map some).length = ((y :: v_tail).map some).length := by
    simp [hlen]
  rw [zip_reverse_of_eq_len hlu, List.reverse_append, List.reverse_singleton, List.map_cons,
    List.reverse_cons, List.map_reverse, List.map_reverse]
  exact zip_append_singleton none (some y) (by simp [hlen])

/-- `maxPadRev` when `u.length = v.length + 1`. -/
theorem maxPadRev_succ_left {alpha : Type} (x : alpha) (u_tail v : List alpha)
    (hlen : u_tail.length = v.length) :
    maxPadRev (x :: u_tail) v =
      (u_tail.reverse.map some).zip (v.reverse.map some) ++ [(some x, none)] := by
  dsimp only [maxPadRev, maxPadPair, padLeft]
  have hm : max (x :: u_tail).length v.length = v.length + 1 := by
    rw [List.length_cons, hlen]
    exact Nat.max_eq_left (Nat.le_succ v.length)
  have hsub1 : (v.length + 1) - (x :: u_tail).length = 0 := by
    rw [List.length_cons, hlen, Nat.sub_self]
  have hsub2 : (v.length + 1) - v.length = 1 := Nat.add_sub_cancel_left v.length 1
  rw [hm, hsub1, hsub2]
  simp only [List.replicate_one, List.replicate_zero, List.nil_append]
  have hlu : ((x :: u_tail).map some).length = ([none] ++ v.map some).length := by
    simp [hlen]
  rw [zip_reverse_of_eq_len hlu, List.map_cons, List.reverse_cons, List.reverse_append,
    List.reverse_singleton, List.map_reverse, List.map_reverse]
  exact zip_append_singleton (some x) none (by simp [hlen])

private def prevOkBool {Q : Type} [DecidableEq Q] (n2 : Q -> Q -> Prod Q Q)
    (x : Q) (prev : Option Q) : Bool :=
  match prev with
  | none => true
  | some p => decide (n2 x p = (x, p))

private theorem prevOkBool_eq_true {Q : Type} [DecidableEq Q] (n2 : Q -> Q -> Prod Q Q)
    (x : Q) : forall prev : Option Q,
      prevOkBool n2 x prev = true <->
        match prev with | none => True | some p => n2 x p = (x, p)
  | none => by simp [prevOkBool]
  | some p => by simp [prevOkBool]

private theorem band_true {a b : Bool} (ha : a = true) (hb : b = true) :
    (a && b) = true := by
  rw [ha, hb]
  rfl

private theorem band3_true {a b c : Bool} (ha : a = true) (hb : b = true) (hc : c = true) :
    (a && b && c) = true :=
  band_true (band_true ha hb) hc

private theorem band5_true {a b c d e : Bool}
    (ha : a = true) (hb : b = true) (hc : c = true) (hd : d = true) (he : e = true) :
    (a && b && c && d && e) = true :=
  band_true (band_true (band_true (band_true ha hb) hc) hd) he

/-- Explicit `Baudru21.FinDFA` over `Q` recognizing reversed normal-form words `u.reverse`. -/
def nfRevDFA {Q : Type} [DecidableEq Q] [F : LhoteMS19.FinType Q]
    (n2 : Q -> Q -> Prod Q Q) (u1 : Q) : Baudru21.FinDFA Q where
  Q := Option (Option Q)
  finQ :=
    let _ : Baudru21.FinAlpha Q := finAlphaOfFinType F
    inferInstance
  decQ := inferInstance
  start := some none
  step st a :=
    match st with
    | none => none
    | some prev =>
        if neBool a u1 && prevOkBool n2 a prev then
          some (some a)
        else
          none
  accept st := st.isSome

private theorem nfRevDFA_run_none {Q : Type} [DecidableEq Q] [F : LhoteMS19.FinType Q]
    (n2 : Q -> Q -> Prod Q Q) (u1 : Q) :
    forall w : List Q, (nfRevDFA n2 u1).run none w = none
  | [] => rfl
  | _ :: w => nfRevDFA_run_none n2 u1 w

private theorem nfRevDFA_run_step {Q : Type} [DecidableEq Q] [F : LhoteMS19.FinType Q]
    (n2 : Q -> Q -> Prod Q Q) (u1 : Q) (u : List Q) :
    forall (w : List Q),
      (AdjNormal n2 u /\ AllNonUnit u1 u /\
        ((nfRevDFA n2 u1).run (some u.head?) w).isSome = true) <->
        AdjNormal n2 (w.reverse ++ u) /\ AllNonUnit u1 (w.reverse ++ u)
  | [] => by simp [Baudru21.FinDFA.run]
  | a :: w => by
      constructor
      . intro h
        have hstep : (nfRevDFA n2 u1).step (some u.head?) a =
            if neBool a u1 && prevOkBool n2 a u.head? then some (some a) else none := rfl
        have hrun : (nfRevDFA n2 u1).run (some u.head?) (a :: w) =
            (nfRevDFA n2 u1).run ((nfRevDFA n2 u1).step (some u.head?) a) w := rfl
        rw [hrun, hstep] at h
        cases hc : neBool a u1 && prevOkBool n2 a u.head? with
        | false =>
            rw [hc, ite_false_of (by decide : Not (false = true)), nfRevDFA_run_none] at h
            cases h.2.2
        | true =>
            rw [hc, ite_true_of rfl] at h
            have hc1 : Not (a = u1) :=
              ne_of_neBool ((Bool.and_eq_true _ _).mp hc).1
            have hc2 : match u.head? with | none => True | some p => n2 a p = (a, p) :=
              (prevOkBool_eq_true n2 a u.head?).mp ((Bool.and_eq_true _ _).mp hc).2
            have hadj_a : AdjNormal n2 (a :: u) := by
              cases u with
              | nil => trivial
              | cons p u' => exact And.intro hc2 h.1
            have hnon_a : AllNonUnit u1 (a :: u) := by
              intro x hx
              cases List.mem_cons.mp hx with
              | inl hx0 => rw [hx0]; exact hc1
              | inr hx1 => exact h.2.1 x hx1
            have ih := (nfRevDFA_run_step n2 u1 (a :: u) w).mp (And.intro hadj_a (And.intro hnon_a h.2.2))
            simpa [List.reverse_cons, List.append_assoc] using ih
      . intro h
        have h' : AdjNormal n2 (w.reverse ++ (a :: u)) /\ AllNonUnit u1 (w.reverse ++ (a :: u)) := by
          simpa [List.reverse_cons, List.append_assoc] using h
        have hadj_au : AdjNormal n2 (a :: u) := adjNormal_append_right _ h'.1
        have hnon_au : AllNonUnit u1 (a :: u) := fun x hx =>
          h'.2 x (List.mem_append_right w.reverse hx)
        have ha_ne : Not (a = u1) := hnon_au a List.mem_cons_self
        have hprev : prevOkBool n2 a u.head? = true := by
          rw [prevOkBool_eq_true]
          cases u with
          | nil => trivial
          | cons p _ => exact hadj_au.1
        have hc : (neBool a u1 && prevOkBool n2 a u.head?) = true :=
          band_true (neBool_of_ne ha_ne) hprev
        have ih := (nfRevDFA_run_step n2 u1 (a :: u) w).mpr h'
        have hrun : (nfRevDFA n2 u1).run (some u.head?) (a :: w) =
            (nfRevDFA n2 u1).run (some (a :: u).head?) w := by
          change (nfRevDFA n2 u1).run ((nfRevDFA n2 u1).step (some u.head?) a) w = _
          have hst : (nfRevDFA n2 u1).step (some u.head?) a = some (some a) := by
            dsimp only [nfRevDFA]
            rw [hc, ite_true_of rfl]
          rw [hst]
          rfl
        rw [hrun]
        exact And.intro (adjNormal_tail hadj_au)
          (And.intro (fun x hx => hnon_au x (List.mem_cons_of_mem a hx)) ih.2.2)

/-- Reversed normal-form language `{ u.reverse | IsNormalFormWord N u1 u }` is `Baudru21.IsRegular`. -/
theorem nfRev_isRegular {Q : Type} [DecidableEq Q] [F : LhoteMS19.FinType Q]
    (N : QuadNorm Q) (u1 : Q) :
    let _ : Baudru21.FinAlpha Q := finAlphaOfFinType F
    Baudru21.IsRegular (fun w : List Q => IsNormalFormWord N u1 w.reverse) := by
  refine Exists.intro (nfRevDFA (n2Pair N.toNormalisation) u1) (fun w => ?_)
  have h := nfRevDFA_run_step (n2Pair N.toNormalisation) u1 [] w
  simp only [List.head?_nil, List.append_nil] at h
  constructor
  . intro hw
    exact (h.mpr hw).2.2
  . intro hacc
    exact h.mp (And.intro trivial (And.intro (fun _ h0 => absurd h0 List.not_mem_nil) hacc))

/-- Max-padded reversed equality relation `(u, u)` for normal forms `u`. -/
def EqMaxPadRev {Q : Type} (N : QuadNorm Q) (u1 : Q)
    (w : List (Prod (Option Q) (Option Q))) : Prop :=
  Exists fun u : List Q => IsNormalFormWord N u1 u /\ w = maxPadRev u u

/-- Explicit `Baudru21.FinDFA` over `Option Q x Option Q` recognizing `EqMaxPadRev`. -/
def eqMaxPadRevDFA {Q : Type} [DecidableEq Q] [F : LhoteMS19.FinType Q]
    (n2 : Q -> Q -> Prod Q Q) (u1 : Q) : Baudru21.FinDFA (Prod (Option Q) (Option Q)) where
  Q := Option (Option Q)
  finQ :=
    let _ : Baudru21.FinAlpha Q := finAlphaOfFinType F
    inferInstance
  decQ := inferInstance
  start := some none
  step st tok :=
    match st with
    | none => none
    | some prev =>
        match tok with
        | (some x, some y) =>
            if decide (x = y) && neBool x u1 && prevOkBool n2 x prev then
              some (some x)
            else
              none
        | _ => none
  accept st := st.isSome

private theorem eqMaxPadRevDFA_run_none {Q : Type} [DecidableEq Q] [F : LhoteMS19.FinType Q]
    (n2 : Q -> Q -> Prod Q Q) (u1 : Q) :
    forall w, (eqMaxPadRevDFA n2 u1).run none w = none
  | [] => rfl
  | _ :: w => eqMaxPadRevDFA_run_none n2 u1 w

private theorem eqMaxPadRevDFA_run_step {Q : Type} [DecidableEq Q] [F : LhoteMS19.FinType Q]
    (n2 : Q -> Q -> Prod Q Q) (u1 : Q) (u : List Q) :
    forall w : List (Prod (Option Q) (Option Q)),
      (AdjNormal n2 u /\ AllNonUnit u1 u /\
        ((eqMaxPadRevDFA n2 u1).run (some u.head?) w).isSome = true) <->
        Exists fun pre : List Q =>
          AdjNormal n2 (pre ++ u) /\ AllNonUnit u1 (pre ++ u) /\
            w = (pre.reverse.map some).zip (pre.reverse.map some)
  | [] => by
      constructor
      . intro h
        exact Exists.intro [] (And.intro h.1 (And.intro h.2.1 rfl))
      . intro hex
        match hex with
        | Exists.intro pre (And.intro hadj (And.intro hnon hw)) =>
          have hpre : pre = [] := List.eq_nil_of_length_eq_zero (by
            have hl := congrArg List.length hw
            simp only [List.length_nil, List.length_zip, List.length_map, List.length_reverse,
              Nat.min_self] at hl
            exact hl.symm)
          subst hpre
          exact And.intro hadj (And.intro hnon rfl)
  | tok :: w => by
      constructor
      . intro h
        cases tok with
        | mk ox oy =>
          cases ox with
          | none =>
              have hr : (eqMaxPadRevDFA n2 u1).run (some u.head?) ((none, oy) :: w) = none :=
                eqMaxPadRevDFA_run_none n2 u1 w
              rw [hr] at h
              cases h.2.2
          | some x =>
              cases oy with
              | none =>
                  have hr : (eqMaxPadRevDFA n2 u1).run (some u.head?) ((some x, none) :: w) = none :=
                    eqMaxPadRevDFA_run_none n2 u1 w
                  rw [hr] at h
                  cases h.2.2
              | some y =>
                  have hrun : (eqMaxPadRevDFA n2 u1).run (some u.head?) ((some x, some y) :: w) =
                      (eqMaxPadRevDFA n2 u1).run
                        ((eqMaxPadRevDFA n2 u1).step (some u.head?) (some x, some y)) w := rfl
                  have hstep : (eqMaxPadRevDFA n2 u1).step (some u.head?) (some x, some y) =
                      if decide (x = y) && neBool x u1 && prevOkBool n2 x u.head? then
                        some (some x)
                      else none := rfl
                  rw [hrun, hstep] at h
                  cases hc : decide (x = y) && neBool x u1 && prevOkBool n2 x u.head? with
                  | false =>
                      rw [hc, ite_false_of (by decide : Not (false = true)),
                        eqMaxPadRevDFA_run_none] at h
                      cases h.2.2
                  | true =>
                      rw [hc, ite_true_of rfl] at h
                      have hc12 := (Bool.and_eq_true _ _).mp hc
                      have hc1 := (Bool.and_eq_true _ _).mp hc12.1
                      have hxy : x = y := of_decide_eq_true hc1.1
                      have hx1 : Not (x = u1) := ne_of_neBool hc1.2
                      have hprev : match u.head? with | none => True | some p => n2 x p = (x, p) :=
                        (prevOkBool_eq_true n2 x u.head?).mp hc12.2
                      have hadj_x : AdjNormal n2 (x :: u) := by
                        cases u with | nil => trivial | cons _ _ => exact And.intro hprev h.1
                      have hnon_x : AllNonUnit u1 (x :: u) := by
                        intro z hz
                        cases List.mem_cons.mp hz with
                        | inl hz0 => rw [hz0]; exact hx1
                        | inr hz1 => exact h.2.1 z hz1
                      have ih := (eqMaxPadRevDFA_run_step n2 u1 (x :: u) w).mp
                        (And.intro hadj_x (And.intro hnon_x h.2.2))
                      match ih with
                      | Exists.intro pre (And.intro hadj_p (And.intro hnon_p hw_p)) =>
                        refine Exists.intro (pre ++ [x]) (And.intro ?_ (And.intro ?_ ?_))
                        . simpa [List.append_assoc] using hadj_p
                        . simpa [List.append_assoc] using hnon_p
                        . rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
                            List.map_cons, List.zip_cons_cons, hw_p, hxy]
      . intro hex
        match hex with
        | Exists.intro pre (And.intro hadj_p (And.intro hnon_p hw_p)) =>
          match List.eq_nil_or_concat pre with
          | Or.inl hnil => subst hnil; cases hw_p
          | Or.inr (Exists.intro pre0 (Exists.intro x hpre)) =>
            dsimp only at hpre
            rw [List.concat_eq_append] at hpre
            subst hpre
            rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
              List.map_cons, List.zip_cons_cons] at hw_p
            have hcons := List.cons.inj hw_p
            have htok : tok = (some x, some x) := hcons.1
            have hw' : w = (pre0.reverse.map some).zip (pre0.reverse.map some) := hcons.2
            subst htok
            have hadj_xu : AdjNormal n2 (x :: u) := by
              rw [List.append_assoc] at hadj_p
              exact adjNormal_append_right _ hadj_p
            have hnon_xu : AllNonUnit u1 (x :: u) := by
              rw [List.append_assoc] at hnon_p
              intro z hz
              exact hnon_p z (List.mem_append_right pre0 hz)
            have hx1 : Not (x = u1) := hnon_xu x List.mem_cons_self
            have hprev : prevOkBool n2 x u.head? = true := by
              rw [prevOkBool_eq_true]
              cases u with | nil => trivial | cons _ _ => exact hadj_xu.1
            have hc : (decide (x = x) && neBool x u1 && prevOkBool n2 x u.head?) = true :=
              band3_true (decide_eq_true rfl) (neBool_of_ne hx1) hprev
            have hrun : (eqMaxPadRevDFA n2 u1).run (some u.head?) ((some x, some x) :: w) =
                (eqMaxPadRevDFA n2 u1).run (some (x :: u).head?) w := by
              change (eqMaxPadRevDFA n2 u1).run
                  ((eqMaxPadRevDFA n2 u1).step (some u.head?) (some x, some x)) w = _
              have hst : (eqMaxPadRevDFA n2 u1).step (some u.head?) (some x, some x) =
                  some (some x) := by
                dsimp only [eqMaxPadRevDFA]
                rw [hc, ite_true_of rfl]
              rw [hst]
              rfl
            have ih := (eqMaxPadRevDFA_run_step n2 u1 (x :: u) w).mpr
              (Exists.intro pre0 (And.intro (by simpa [List.append_assoc] using hadj_p)
                (And.intro (by simpa [List.append_assoc] using hnon_p) hw')))
            rw [hrun]
            exact And.intro (adjNormal_tail hadj_xu)
              (And.intro (fun z hz => hnon_xu z (List.mem_cons_of_mem x hz)) ih.2.2)

/-- Max-padded equality `EqMaxPadRev N u1` is `Baudru21.IsRegular`. -/
theorem eqMaxPadRev_isRegular {Q : Type} [DecidableEq Q] [F : LhoteMS19.FinType Q]
    (N : QuadNorm Q) (u1 : Q) :
    let _ : Baudru21.FinAlpha (Prod (Option Q) (Option Q)) :=
      let _ : Baudru21.FinAlpha Q := finAlphaOfFinType F
      inferInstance
    Baudru21.IsRegular (EqMaxPadRev N u1) := by
  refine Exists.intro (eqMaxPadRevDFA (n2Pair N.toNormalisation) u1) (fun w => ?_)
  have h := eqMaxPadRevDFA_run_step (n2Pair N.toNormalisation) u1 [] w
  simp only [List.head?_nil, List.append_nil] at h
  constructor
  . intro hex
    match hex with
    | Exists.intro u (And.intro hu hw) =>
      rw [maxPadRev_eq_len rfl] at hw
      exact (h.mpr (Exists.intro u (And.intro hu.1 (And.intro hu.2 hw)))).2.2
  . intro hacc
    match h.mp (And.intro trivial (And.intro (fun _ h0 => absurd h0 List.not_mem_nil) hacc)) with
    | Exists.intro u (And.intro hadj (And.intro hnon hw)) =>
      refine Exists.intro u (And.intro (And.intro hadj hnon) ?_)
      rw [maxPadRev_eq_len rfl]
      exact hw

/-- Max-padded unit relation `{ maxPadRev [] [] } = { [] }` is `Baudru21.IsRegular`. -/
theorem unitMaxPadRev_isRegular {Q : Type} [F : LhoteMS19.FinType Q] :
    let _ : Baudru21.FinAlpha (Prod (Option Q) (Option Q)) :=
      let _ : Baudru21.FinAlpha Q := finAlphaOfFinType F
      inferInstance
    Baudru21.IsRegular (fun w : List (Prod (Option Q) (Option Q)) => w = maxPadRev ([] : List Q) []) := by
  let d : Baudru21.FinDFA (Prod (Option Q) (Option Q)) :=
    { Q := Bool
      finQ := inferInstance
      decQ := inferInstance
      start := true
      step _ _ := false
      accept b := b }
  refine Exists.intro d (fun w => ?_)
  cases w with
  | nil => constructor <;> intro _ <;> rfl
  | cons _ tail =>
      have hfalse : forall b : List (Prod (Option Q) (Option Q)), d.run false b = false := by
        intro b
        induction b with
        | nil => rfl
        | cons _ _ ih => exact ih
      constructor
      . intro h; cases h
      . intro hacc
        dsimp only [Baudru21.FinDFA.Accepts, Baudru21.FinDFA.run] at hacc
        change d.accept (d.run false tail) = true at hacc
        rw [hfalse tail] at hacc
        cases hacc

/-- Max-padded reversed right-multiplication language `L_q` for `q : Q`. -/
def RightMulMaxPadRev {Q : Type} (N : QuadNorm Q) (u1 q : Q)
    (w : List (Prod (Option Q) (Option Q))) : Prop :=
  Exists fun u : List Q => Exists fun v : List Q =>
    IsNormalFormWord N u1 u /\ IsNormalFormWord N u1 v /\
      EqN1 N.toNormalisation u1 (u ++ [q]) v /\ w = maxPadRev u v

/-- Explicit state encoding for `mulMaxPadRevDFA`:
    `none` = dead, `some none` = done, `some (some (c, (pu, pv)))` = active. -/
abbrev MulDFAState (Q : Type) : Type :=
  Option (Option (Prod Q (Prod (Option Q) (Option Q))))

/-- Explicit `Baudru21.FinDFA` recognizing `RightMulMaxPadRev N u1 q` in one RTL pass. -/
def mulMaxPadRevDFA {Q : Type} [DecidableEq Q] [F : LhoteMS19.FinType Q]
    (n2 : Q -> Q -> Prod Q Q) (u1 q : Q) : Baudru21.FinDFA (Prod (Option Q) (Option Q)) where
  Q := MulDFAState Q
  finQ :=
    let _ : Baudru21.FinAlpha Q := finAlphaOfFinType F
    inferInstance
  decQ := inferInstance
  start := some (some (q, (none, none)))
  step st tok :=
    match st with
    | none => none
    | some none => none
    | some (some (c, (pu, pv))) =>
        match tok with
        | (none, none) => none
        | (some x, some y) =>
            if neBool x u1 && neBool y u1 &&
                prevOkBool n2 x pu && prevOkBool n2 y pv && decide ((n2 x c).2 = y) then
              some (some ((n2 x c).1, (some x, some y)))
            else
              none
        | (none, some y) =>
            if decide (y = c) && neBool y u1 && prevOkBool n2 y pv then
              some none
            else
              none
        | (some x, none) =>
            if neBool x u1 && prevOkBool n2 x pu && decide (n2 x c = (u1, u1)) then
              some none
            else
              none
  accept st :=
    match st with
    | none => false
    | some none => true
    | some (some (c, _)) => decide (c = u1)

private theorem mulDFA_run_append {Q : Type} [DecidableEq Q] [F : LhoteMS19.FinType Q]
    (n2 : Q -> Q -> Prod Q Q) (u1 q : Q) (st : MulDFAState Q)
    (u v : List (Prod (Option Q) (Option Q))) :
    (mulMaxPadRevDFA n2 u1 q).run st (u ++ v) =
      (mulMaxPadRevDFA n2 u1 q).run ((mulMaxPadRevDFA n2 u1 q).run st u) v :=
  Baudru21.FinDFA.run_append (mulMaxPadRevDFA n2 u1 q) st u v

private theorem mulMaxPadRevDFA_run_none {Q : Type} [DecidableEq Q] [F : LhoteMS19.FinType Q]
    (n2 : Q -> Q -> Prod Q Q) (u1 q : Q) :
    forall w, (mulMaxPadRevDFA n2 u1 q).run none w = none
  | [] => rfl
  | _ :: w => mulMaxPadRevDFA_run_none n2 u1 q w

private theorem mulMaxPadRevDFA_run_done {Q : Type} [DecidableEq Q] [F : LhoteMS19.FinType Q]
    (n2 : Q -> Q -> Prod Q Q) (u1 q : Q) :
    forall a w, (mulMaxPadRevDFA n2 u1 q).run (some none) (a :: w) = none
  | _, w => mulMaxPadRevDFA_run_none n2 u1 q w

private theorem isNormalFormWord_cons {Q : Type} (N : QuadNorm Q) (u1 x : Q) (u : List Q)
    (hu : IsNormalFormWord N u1 u) (hx1 : Not (x = u1))
    (hprev : match u.head? with | none => True | some p => n2Pair N.toNormalisation x p = (x, p)) :
    IsNormalFormWord N u1 (x :: u) := by
  refine And.intro ?_ ?_
  . cases u with | nil => trivial | cons _ _ => exact And.intro hprev hu.1
  . intro z hz
    cases List.mem_cons.mp hz with
    | inl hz0 => rw [hz0]; exact hx1
    | inr hz1 => exact hu.2 z hz1

private theorem n_append_singleton_of_normal {Q : Type} (N : QuadNorm Q)
    (hd : CondDiamond (n2Pair N.toNormalisation)) {u : List Q}
    (hu : AdjNormal (n2Pair N.toNormalisation) u) (q : Q) :
    N.n (u ++ [q]) = rtlInsert (n2Pair N.toNormalisation) u q := by
  rw [N.n_eq_normRTL hd]
  have hnorm : normRTL (n2Pair N.toNormalisation) (u ++ [q]) =
      rtlInsert (n2Pair N.toNormalisation) (normRTL (n2Pair N.toNormalisation) u) q := by
    simp only [normRTL, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [hnorm, <- N.n_eq_normRTL hd, (N.normal_iff_factors u).mpr hu]

private theorem mulMaxPadRevDFA_sound_aux {Q : Type} [DecidableEq Q] [F : LhoteMS19.FinType Q]
    (N : QuadNorm Q) (u1 q : Q) (h1 : CondOneN N.toNormalisation u1)
    (hd : CondDiamond (n2Pair N.toNormalisation)) :
    forall (w : List (Prod (Option Q) (Option Q))) (u v : List Q) (c : Q),
      let n2 := n2Pair N.toNormalisation
      IsNormalFormWord N u1 u -> IsNormalFormWord N u1 v -> u.length = v.length ->
      rtlSweep n2 u q = (c, v) ->
      (mulMaxPadRevDFA n2 u1 q).accept
        ((mulMaxPadRevDFA n2 u1 q).run (some (some (c, (u.head?, v.head?)))) w) = true ->
      Exists fun u_fin : List Q => Exists fun v_fin : List Q =>
        IsNormalFormWord N u1 u_fin /\ IsNormalFormWord N u1 v_fin /\
          EqN1 N.toNormalisation u1 (u_fin ++ [q]) v_fin /\
          (u.reverse.map some).zip (v.reverse.map some) ++ w = maxPadRev u_fin v_fin
  | [], u, v, c, hu, hv, hlen, hsweep, hacc => by
      dsimp only [Baudru21.FinDFA.run, mulMaxPadRevDFA] at hacc
      have hc : c = u1 := of_decide_eq_true hacc
      refine Exists.intro u (Exists.intro v (And.intro hu (And.intro hv (And.intro ?_ ?_))))
      . have hrtl : rtlInsert (n2Pair N.toNormalisation) u q = u1 :: v := by
          dsimp only [rtlInsert]
          rw [hsweep, hc]
        have heq_n : N.n (u ++ [q]) = u1 :: v :=
          (n_append_singleton_of_normal N hd hu.1 q).trans hrtl
        refine Exists.intro 0 (Exists.intro 1 ?_)
        rw [List.replicate_zero, List.nil_append, List.replicate_one, List.singleton_append]
        rw [heq_n, N.n_cons_one u1 h1, (N.normal_iff_factors v).mpr hv.1]
      . rw [List.append_nil, maxPadRev_eq_len hlen]
  | (none, none) :: w, u, v, c, _, _, _, _, hacc => by
      have hr : (mulMaxPadRevDFA (n2Pair N.toNormalisation) u1 q).run
          (some (some (c, (u.head?, v.head?)))) ((none, none) :: w) = none :=
        mulMaxPadRevDFA_run_none _ u1 q w
      rw [hr] at hacc
      cases hacc
  | (none, some y) :: w, u, v, c, hu, hv, hlen, hsweep, hacc => by
      let n2 := n2Pair N.toNormalisation
      have hrun : (mulMaxPadRevDFA n2 u1 q).run (some (some (c, (u.head?, v.head?))))
          ((none, some y) :: w) =
          (mulMaxPadRevDFA n2 u1 q).run
            ((mulMaxPadRevDFA n2 u1 q).step (some (some (c, (u.head?, v.head?)))) (none, some y)) w := rfl
      have hstep : (mulMaxPadRevDFA n2 u1 q).step (some (some (c, (u.head?, v.head?)))) (none, some y) =
          if decide (y = c) && neBool y u1 && prevOkBool n2 y v.head? then some none else none := rfl
      rw [hrun, hstep] at hacc
      cases hcond : decide (y = c) && neBool y u1 && prevOkBool n2 y v.head? with
      | false =>
          rw [hcond, ite_false_of (by decide : Not (false = true)), mulMaxPadRevDFA_run_none] at hacc
          cases hacc
      | true =>
          rw [hcond, ite_true_of rfl] at hacc
          cases w with
          | nil =>
              have hc12 := (Bool.and_eq_true _ _).mp hcond
              have hc1 := (Bool.and_eq_true _ _).mp hc12.1
              have hyc : y = c := of_decide_eq_true hc1.1
              have hy1 : Not (y = u1) := ne_of_neBool hc1.2
              have hprev : match v.head? with | none => True | some p => n2 y p = (y, p) :=
                (prevOkBool_eq_true n2 y v.head?).mp hc12.2
              have hv_fin : IsNormalFormWord N u1 (y :: v) :=
                isNormalFormWord_cons N u1 y v hv hy1 hprev
              have hrtl : rtlInsert n2 u q = y :: v := by
                dsimp only [rtlInsert]
                rw [hsweep, hyc]
              have heq_n : N.n (u ++ [q]) = y :: v :=
                (n_append_singleton_of_normal N hd hu.1 q).trans hrtl
              refine Exists.intro u (Exists.intro (y :: v) (And.intro hu (And.intro hv_fin (And.intro ?_ ?_))))
              . refine Exists.intro 0 (Exists.intro 0 ?_)
                rw [List.replicate_zero, List.nil_append, List.nil_append, heq_n,
                  (N.normal_iff_factors (y :: v)).mpr hv_fin.1]
              . exact (maxPadRev_succ_right u y v hlen).symm
          | cons tok w' =>
              rw [mulMaxPadRevDFA_run_done] at hacc
              cases hacc
  | (some x, none) :: w, u, v, c, hu, hv, hlen, hsweep, hacc => by
      let n2 := n2Pair N.toNormalisation
      have hrun : (mulMaxPadRevDFA n2 u1 q).run (some (some (c, (u.head?, v.head?))))
          ((some x, none) :: w) =
          (mulMaxPadRevDFA n2 u1 q).run
            ((mulMaxPadRevDFA n2 u1 q).step (some (some (c, (u.head?, v.head?)))) (some x, none)) w := rfl
      have hstep : (mulMaxPadRevDFA n2 u1 q).step (some (some (c, (u.head?, v.head?)))) (some x, none) =
          if neBool x u1 && prevOkBool n2 x u.head? && decide (n2 x c = (u1, u1)) then
            some none
          else none := rfl
      rw [hrun, hstep] at hacc
      cases hcond : neBool x u1 && prevOkBool n2 x u.head? && decide (n2 x c = (u1, u1)) with
      | false =>
          rw [hcond, ite_false_of (by decide : Not (false = true)), mulMaxPadRevDFA_run_none] at hacc
          cases hacc
      | true =>
          rw [hcond, ite_true_of rfl] at hacc
          cases w with
          | nil =>
              have hc12 := (Bool.and_eq_true _ _).mp hcond
              have hc1 := (Bool.and_eq_true _ _).mp hc12.1
              have hx1 : Not (x = u1) := ne_of_neBool hc1.1
              have hprev : match u.head? with | none => True | some p => n2 x p = (x, p) :=
                (prevOkBool_eq_true n2 x u.head?).mp hc1.2
              have hn2_eq : n2 x c = (u1, u1) := of_decide_eq_true hc12.2
              have hu_fin : IsNormalFormWord N u1 (x :: u) :=
                isNormalFormWord_cons N u1 x u hu hx1 hprev
              have hrtl : rtlInsert n2 (x :: u) q = u1 :: u1 :: v := by
                dsimp only [rtlInsert, rtlSweep]
                rw [hsweep, hn2_eq]
              have heq_n : N.n ((x :: u) ++ [q]) = u1 :: u1 :: v :=
                (n_append_singleton_of_normal N hd hu_fin.1 q).trans hrtl
              refine Exists.intro (x :: u) (Exists.intro v (And.intro hu_fin (And.intro hv (And.intro ?_ ?_))))
              . refine Exists.intro 0 (Exists.intro 2 ?_)
                have h11 : List.replicate 2 u1 ++ v = u1 :: u1 :: v := rfl
                rw [List.replicate_zero, List.nil_append, h11, heq_n, N.n_cons_one u1 h1,
                  N.n_cons_one u1 h1, (N.normal_iff_factors v).mpr hv.1]
              . exact (maxPadRev_succ_left x u v hlen).symm
          | cons tok w' =>
              rw [mulMaxPadRevDFA_run_done] at hacc
              cases hacc
  | (some x, some y) :: w, u, v, c, hu, hv, hlen, hsweep, hacc => by
      let n2 := n2Pair N.toNormalisation
      have hrun : (mulMaxPadRevDFA n2 u1 q).run (some (some (c, (u.head?, v.head?))))
          ((some x, some y) :: w) =
          (mulMaxPadRevDFA n2 u1 q).run
            ((mulMaxPadRevDFA n2 u1 q).step (some (some (c, (u.head?, v.head?))))
              (some x, some y)) w := rfl
      have hstep : (mulMaxPadRevDFA n2 u1 q).step (some (some (c, (u.head?, v.head?))))
          (some x, some y) =
          if neBool x u1 && neBool y u1 &&
              prevOkBool n2 x u.head? && prevOkBool n2 y v.head? && decide ((n2 x c).2 = y) then
            some (some ((n2 x c).1, (some x, some y)))
          else none := rfl
      rw [hrun, hstep] at hacc
      cases hcond : neBool x u1 && neBool y u1 &&
          prevOkBool n2 x u.head? && prevOkBool n2 y v.head? && decide ((n2 x c).2 = y) with
      | false =>
          rw [hcond, ite_false_of (by decide : Not (false = true)), mulMaxPadRevDFA_run_none] at hacc
          cases hacc
      | true =>
          rw [hcond, ite_true_of rfl] at hacc
          have hb5 := (Bool.and_eq_true _ _).mp hcond
          have hb4 := (Bool.and_eq_true _ _).mp hb5.1
          have hb3 := (Bool.and_eq_true _ _).mp hb4.1
          have hb2 := (Bool.and_eq_true _ _).mp hb3.1
          have hx1 : Not (x = u1) := ne_of_neBool hb2.1
          have hy1 : Not (y = u1) := ne_of_neBool hb2.2
          have hpx : match u.head? with | none => True | some p => n2 x p = (x, p) :=
            (prevOkBool_eq_true n2 x u.head?).mp hb3.2
          have hpy : match v.head? with | none => True | some p => n2 y p = (y, p) :=
            (prevOkBool_eq_true n2 y v.head?).mp hb4.2
          have hny : (n2 x c).2 = y := of_decide_eq_true hb5.2
          have hu' : IsNormalFormWord N u1 (x :: u) :=
            isNormalFormWord_cons N u1 x u hu hx1 hpx
          have hv' : IsNormalFormWord N u1 (y :: v) :=
            isNormalFormWord_cons N u1 y v hv hy1 hpy
          have hsweep' : rtlSweep n2 (x :: u) q = ((n2 x c).1, y :: v) := by
            dsimp only [rtlSweep]
            rw [hsweep, hny]
          have hrec := mulMaxPadRevDFA_sound_aux N u1 q h1 hd w (x :: u) (y :: v) (n2 x c).1
            hu' hv' (congrArg Nat.succ hlen) hsweep' hacc
          match hrec with
          | Exists.intro u_fin (Exists.intro v_fin (And.intro huf (And.intro hvf (And.intro heq hw)))) =>
            refine Exists.intro u_fin (Exists.intro v_fin (And.intro huf (And.intro hvf (And.intro heq ?_))))
            have hzip : ((x :: u).reverse.map some).zip ((y :: v).reverse.map some) =
                (u.reverse.map some).zip (v.reverse.map some) ++ [(some x, some y)] := by
              rw [List.reverse_cons, List.reverse_cons, List.map_append, List.map_append,
                List.map_singleton, List.map_singleton]
              exact zip_append_singleton (some x) (some y) (by simp [hlen])
            rw [hzip, List.append_assoc] at hw
            exact hw

private theorem mulMaxPadRevDFA_complete_zip {Q : Type} [DecidableEq Q] [F : LhoteMS19.FinType Q]
    (n2 : Q -> Q -> Prod Q Q) (u1 q : Q) :
    forall (u v : List Q) (c : Q),
      u.length = v.length ->
      AdjNormal n2 u -> AllNonUnit u1 u ->
      AdjNormal n2 v -> AllNonUnit u1 v ->
      rtlSweep n2 u q = (c, v) ->
      (mulMaxPadRevDFA n2 u1 q).run (some (some (q, (none, none))))
        ((u.reverse.map some).zip (v.reverse.map some)) =
        some (some (c, (u.head?, v.head?)))
  | [], [], c, _, _, _, _, _, hsweep => by
      have hc : q = c := (Prod.mk.inj hsweep).1
      subst hc
      rfl
  | [], _ :: _, _, h, _, _, _, _, _ => by cases h
  | _ :: _, [], _, h, _, _, _, _, _ => by cases h
  | x :: u, y :: v, c, hlen, hadj_u, hnon_u, hadj_v, hnon_v, hsweep => by
      have hlen' : u.length = v.length := Nat.succ.inj hlen
      have hx1 : Not (x = u1) := hnon_u x List.mem_cons_self
      have hy1 : Not (y = u1) := hnon_v y List.mem_cons_self
      have hu_non : AllNonUnit u1 u := fun z hz => hnon_u z (List.mem_cons_of_mem x hz)
      have hv_non : AllNonUnit u1 v := fun z hz => hnon_v z (List.mem_cons_of_mem y hz)
      have hu_adj : AdjNormal n2 u := adjNormal_tail hadj_u
      have hv_adj : AdjNormal n2 v := adjNormal_tail hadj_v
      let r := rtlSweep n2 u q
      have hr2 : r.2 = v := by
        simp only [rtlSweep] at hsweep
        exact (List.cons.inj (Prod.mk.inj hsweep).2).2
      have hny : (n2 x r.1).2 = y := by
        simp only [rtlSweep] at hsweep
        exact (List.cons.inj (Prod.mk.inj hsweep).2).1
      have hc1 : (n2 x r.1).1 = c := by
        simp only [rtlSweep] at hsweep
        exact (Prod.mk.inj hsweep).1
      have hsweep' : rtlSweep n2 u q = (r.1, v) := Prod.ext rfl hr2
      have ih := mulMaxPadRevDFA_complete_zip n2 u1 q u v r.1 hlen' hu_adj hu_non hv_adj hv_non hsweep'
      have hzip : ((x :: u).reverse.map some).zip ((y :: v).reverse.map some) =
          (u.reverse.map some).zip (v.reverse.map some) ++ [(some x, some y)] := by
        rw [List.reverse_cons, List.reverse_cons, List.map_append, List.map_append,
          List.map_singleton, List.map_singleton]
        exact zip_append_singleton (some x) (some y) (by simp [hlen'])
      rw [hzip, mulDFA_run_append, ih]
      have hpx : prevOkBool n2 x u.head? = true := by
        rw [prevOkBool_eq_true]
        cases u with | nil => trivial | cons _ _ => exact hadj_u.1
      have hpy : prevOkBool n2 y v.head? = true := by
        rw [prevOkBool_eq_true]
        cases v with | nil => trivial | cons _ _ => exact hadj_v.1
      have hcond : (neBool x u1 && neBool y u1 &&
          prevOkBool n2 x u.head? && prevOkBool n2 y v.head? && decide ((n2 x r.1).2 = y)) = true :=
        band5_true (neBool_of_ne hx1) (neBool_of_ne hy1) hpx hpy (decide_eq_true hny)
      change (mulMaxPadRevDFA n2 u1 q).step (some (some (r.1, (u.head?, v.head?))))
          (some x, some y) = some (some (c, (some x, some y)))
      dsimp only [mulMaxPadRevDFA]
      rw [hcond, ite_true_of rfl, hc1]

private theorem rtlSweep_snd_len {Q : Type} (n2 : Q -> Q -> Prod Q Q) :
    forall (u : List Q) (q : Q), (rtlSweep n2 u q).2.length = u.length
  | [], _ => rfl
  | _ :: u, q => congrArg Nat.succ (rtlSweep_snd_len n2 u q)

/-- Max-padded right multiplication `RightMulMaxPadRev N u1 q` is `Baudru21.IsRegular`. -/
theorem rightMulMaxPadRev_isRegular {Q : Type} [DecidableEq Q] [F : LhoteMS19.FinType Q]
    (N : QuadNorm Q) (u1 : Q) (h1 : CondOneN N.toNormalisation u1)
    (hd : CondDiamond (n2Pair N.toNormalisation)) (q : Q) :
    let _ : Baudru21.FinAlpha (Prod (Option Q) (Option Q)) :=
      let _ : Baudru21.FinAlpha Q := finAlphaOfFinType F
      inferInstance
    Baudru21.IsRegular (RightMulMaxPadRev N u1 q) := by
  let n2 := n2Pair N.toNormalisation
  refine Exists.intro (mulMaxPadRevDFA n2 u1 q) (fun w => ?_)
  constructor
  . intro hex
    match hex with
    | Exists.intro u (Exists.intro v (And.intro hu (And.intro hv (And.intro heq hw)))) =>
      have hv_nf : v = nfWord N.toNormalisation u1 (u ++ [q]) := by
        rw [<- nfWord_of_isNormalFormWord N u1 hv]
        exact ((eqN1_iff_nfWord_eq N u1 h1 (u ++ [q]) v).mp heq).symm
      have hn_rtl : N.n (u ++ [q]) = rtlInsert n2 u q :=
        n_append_singleton_of_normal N hd hu.1 q
      have hdrop2 : AllNonUnit u1 ((rtlInsert n2 u q).drop 2) :=
        rtlInsert_drop2_allNonUnit h1 hd u q hu.1 hu.2
      have hadj_ins : AdjNormal n2 (rtlInsert n2 u q) := rtlInsert_adjNormal n2 hd u q hu.1
      let r := rtlSweep n2 u q
      have hr2_len : r.2.length = u.length := rtlSweep_snd_len n2 u q
      have hnf_strip : v = stripLeadingUnits u1 (r.1 :: r.2) := by
        rw [hv_nf]
        dsimp only [nfWord]
        rw [hn_rtl]
        rfl
      by_cases hc1 : r.1 = u1
      . cases hr2 : r.2 with
        | nil =>
            have hu_nil : u = [] := List.eq_nil_of_length_eq_zero (by rw [<- hr2_len, hr2]; rfl)
            subst hu_nil
            have hq1 : q = u1 := hc1
            have hv_nil : v = [] := by rw [hnf_strip, hc1, hr2]; exact ite_true_of (rfl : u1 = u1) _ _
            subst hv_nil; rw [hw, maxPadRev_eq_len rfl]
            exact decide_eq_true hq1
        | cons y1 r_tail =>
            have hadj_r : AdjNormal n2 (r.1 :: y1 :: r_tail) := by
              change AdjNormal n2 (r.1 :: r.2) at hadj_ins; rw [hr2] at hadj_ins; exact hadj_ins
            have hadj_tail : AdjNormal n2 r_tail := adjNormal_tail (adjNormal_tail hadj_r)
            have hnon_tail : AllNonUnit u1 r_tail := by
              have hdrop_eq : (rtlInsert n2 u q).drop 2 = r_tail := by
                change (r.1 :: r.2).drop 2 = r_tail; rw [hr2]; rfl
              rw [<- hdrop_eq]; exact hdrop2
            by_cases hy1 : y1 = u1
            . have hv_eq : v = r_tail := by
                rw [hnf_strip, hc1, hr2, hy1]
                exact (ite_true_of (rfl : u1 = u1) _ _).trans
                  ((ite_true_of (rfl : u1 = u1) _ _).trans (stripLeadingUnits_of_allNonUnit hnon_tail))
              rw [hw, hv_eq]
              cases u with
              | nil => rw [hr2] at hr2_len; cases hr2_len
              | cons x u_tail =>
                  have hlen_tail : u_tail.length = r_tail.length := by
                    rw [hr2, List.length_cons, List.length_cons] at hr2_len
                    exact (Nat.succ.inj hr2_len).symm
                  let r0 := rtlSweep n2 u_tail q
                  have hr0_2 : r0.2 = r_tail := by
                    have hs : rtlSweep n2 (x :: u_tail) q =
                        ((n2 x r0.1).1, (n2 x r0.1).2 :: r0.2) := rfl
                    change (rtlSweep n2 (x :: u_tail) q).2 = y1 :: r_tail at hr2
                    rw [hs] at hr2; exact (List.cons.inj hr2).2
                  have hn2_x : n2 x r0.1 = (u1, u1) := by
                    have hs : rtlSweep n2 (x :: u_tail) q =
                        ((n2 x r0.1).1, (n2 x r0.1).2 :: r0.2) := rfl
                    have h1' : (rtlSweep n2 (x :: u_tail) q).1 = u1 := hc1
                    have h2' : (rtlSweep n2 (x :: u_tail) q).2 = y1 :: r_tail := hr2
                    rw [hs] at h1' h2'
                    exact Prod.ext h1' ((List.cons.inj h2').1.trans hy1)
                  have hrun_zip := mulMaxPadRevDFA_complete_zip n2 u1 q u_tail r_tail r0.1
                    hlen_tail (adjNormal_tail hu.1) (fun z hz => hu.2 z (List.mem_cons_of_mem x hz))
                    hadj_tail hnon_tail (Prod.ext rfl hr0_2)
                  rw [maxPadRev_succ_left x u_tail r_tail hlen_tail]
                  change (mulMaxPadRevDFA n2 u1 q).accept ((mulMaxPadRevDFA n2 u1 q).run
                    (some (some (q, (none, none))))
                    ((u_tail.reverse.map some).zip (r_tail.reverse.map some) ++ [(some x, none)])) = true
                  rw [mulDFA_run_append, hrun_zip]
                  have hpx : prevOkBool n2 x u_tail.head? = true := by
                    rw [prevOkBool_eq_true]
                    cases u_tail with | nil => trivial | cons _ _ => exact hu.1.1
                  have hcond : (neBool x u1 && prevOkBool n2 x u_tail.head? &&
                      decide (n2 x r0.1 = (u1, u1))) = true :=
                    band3_true (neBool_of_ne (hu.2 x List.mem_cons_self)) hpx (decide_eq_true hn2_x)
                  have hstep : (mulMaxPadRevDFA n2 u1 q).step
                      (some (some (r0.1, (u_tail.head?, r_tail.head?)))) (some x, none) = some none := by
                    dsimp only [mulMaxPadRevDFA]; rw [hcond, ite_true_of rfl]
                  change (mulMaxPadRevDFA n2 u1 q).accept
                      ((mulMaxPadRevDFA n2 u1 q).step
                        (some (some (r0.1, (u_tail.head?, r_tail.head?)))) (some x, none)) = true
                  rw [hstep]; rfl
            . have hnon_r2 : AllNonUnit u1 (y1 :: r_tail) := fun z hz =>
                match List.mem_cons.mp hz with
                | Or.inl hz0 => by rw [hz0]; exact hy1
                | Or.inr hz1 => hnon_tail z hz1
              have hv_eq : v = y1 :: r_tail := by
                rw [hnf_strip, hc1, hr2]
                exact (ite_true_of (rfl : u1 = u1) _ _).trans (ite_false_of hy1 _ _)
              rw [hw, hv_eq]
              have hlen_u : u.length = (y1 :: r_tail).length := by rw [<- hr2_len, hr2]
              have hrun_zip := mulMaxPadRevDFA_complete_zip n2 u1 q u (y1 :: r_tail) u1
                hlen_u hu.1 hu.2 (adjNormal_tail hadj_r) hnon_r2 (Prod.ext hc1 hr2)
              rw [maxPadRev_eq_len hlen_u]
              change (mulMaxPadRevDFA n2 u1 q).accept ((mulMaxPadRevDFA n2 u1 q).run
                (some (some (q, (none, none))))
                ((u.reverse.map some).zip ((y1 :: r_tail).reverse.map some))) = true
              rw [hrun_zip]; exact decide_eq_true rfl
      . have hnon_r2 : AllNonUnit u1 r.2 := by
          cases hr2 : r.2 with
          | nil => intro _ h0; exact absurd h0 List.not_mem_nil
          | cons y1 r_tail =>
              have hadj_r : AdjNormal n2 (r.1 :: y1 :: r_tail) := by
                change AdjNormal n2 (r.1 :: r.2) at hadj_ins; rw [hr2] at hadj_ins; exact hadj_ins
              have hy1 : Not (y1 = u1) := fun hy1eq => by
                subst hy1eq; exact hc1 (adjNormal_unit_prefix h1 hadj_r List.mem_cons_self).1
              intro z hz
              cases List.mem_cons.mp hz with
              | inl hz0 => rw [hz0]; exact hy1
              | inr hz1 =>
                  have hdrop_eq : (rtlInsert n2 u q).drop 2 = r_tail := by
                    change (r.1 :: r.2).drop 2 = r_tail; rw [hr2]; rfl
                  rw [<- hdrop_eq] at hz1; exact hdrop2 z hz1
        have hv_eq : v = r.1 :: r.2 := by rw [hnf_strip]; exact ite_false_of hc1 _ _
        rw [hw, hv_eq]
        have hrun_zip := mulMaxPadRevDFA_complete_zip n2 u1 q u r.2 r.1
          hr2_len.symm hu.1 hu.2 (adjNormal_tail hadj_ins) hnon_r2 rfl
        rw [maxPadRev_succ_right u r.1 r.2 hr2_len.symm]
        change (mulMaxPadRevDFA n2 u1 q).accept ((mulMaxPadRevDFA n2 u1 q).run
          (some (some (q, (none, none))))
          ((u.reverse.map some).zip (r.2.reverse.map some) ++ [(none, some r.1)])) = true
        rw [mulDFA_run_append, hrun_zip]
        have hpy : prevOkBool n2 r.1 r.2.head? = true := by
          rw [prevOkBool_eq_true]
          cases hr2 : r.2 with
          | nil => trivial
          | cons _ _ =>
              change AdjNormal n2 (r.1 :: r.2) at hadj_ins; rw [hr2] at hadj_ins; exact hadj_ins.1
        have hcond : (decide (r.1 = r.1) && neBool r.1 u1 && prevOkBool n2 r.1 r.2.head?) = true :=
          band3_true (decide_eq_true rfl) (neBool_of_ne hc1) hpy
        have hstep : (mulMaxPadRevDFA n2 u1 q).step
            (some (some (r.1, (u.head?, r.2.head?)))) (none, some r.1) = some none := by
          dsimp only [mulMaxPadRevDFA]; rw [hcond, ite_true_of rfl]
        change (mulMaxPadRevDFA n2 u1 q).accept
            ((mulMaxPadRevDFA n2 u1 q).step
              (some (some (r.1, (u.head?, r.2.head?)))) (none, some r.1)) = true
        rw [hstep]; rfl
  . intro hacc
    have hsound := mulMaxPadRevDFA_sound_aux N u1 q h1 hd w [] [] q
      (And.intro trivial (fun _ h0 => absurd h0 List.not_mem_nil))
      (And.intro trivial (fun _ h0 => absurd h0 List.not_mem_nil))
      rfl rfl hacc
    match hsound with
    | Exists.intro u (Exists.intro v (And.intro hu (And.intro hv (And.intro heq hw)))) =>
      have hw' : w = maxPadRev u v := by simpa using hw
      exact Exists.intro u (Exists.intro v (And.intro hu (And.intro hv (And.intro heq hw'))))

/-- **Corollary 15 (Right-Automaticity + Transducer Duality):** under `CondOne` and `CondDiamond`,
    `QuotMonoid N u1 h1` admits a right-automatic structure via `Baudru21.FinDFA` under
    Epstein-Thurston max-padding, with normal forms computed by iterating the dual Thurston
    transducer `thurstonOfNorm N = d(mealyOfNorm N)`. -/
theorem cor15_rightAutomatic {Q : Type} [DecidableEq Q] [F : LhoteMS19.FinType Q]
    (N : QuadNorm Q) (u1 : Q) (h1 : CondOneN N.toNormalisation u1)
    (hd : CondDiamond (n2Pair N.toNormalisation)) :
    let _ : Baudru21.FinAlpha Q := finAlphaOfFinType F
    let _ : Baudru21.FinAlpha (Prod (Option Q) (Option Q)) :=
      let _ : Baudru21.FinAlpha Q := finAlphaOfFinType F
      inferInstance
    Baudru21.IsRegular (fun w : List Q => IsNormalFormWord N u1 w.reverse) /\
      Baudru21.IsRegular (EqMaxPadRev N u1) /\
      Baudru21.IsRegular (fun w : List (Prod (Option Q) (Option Q)) =>
        w = maxPadRev ([] : List Q) []) /\
      (forall q : Q, Baudru21.IsRegular (RightMulMaxPadRev N u1 q)) /\
      (forall w : List Q, normLTR (n2Pair N.toNormalisation) w = N.n w) :=
  And.intro (nfRev_isRegular N u1)
    (And.intro (eqMaxPadRev_isRegular N u1)
      (And.intro unitMaxPadRev_isRegular
        (And.intro (fun q => rightMulMaxPadRev_isRegular N u1 h1 hd q)
          (thurston_computes_norm N hd))))

/-! ### Negative Control: Refutation of Raw Published Padding on `{a}^*` -/

/-- Generators `{1, a}` for the rank-1 free monoid `{a}^*`. -/
inductive Free1Gen : Type
  | one
  | genA
  deriving DecidableEq

/-- `FinType` instance on `Free1Gen`. -/
instance instFinTypeFree1Gen : LhoteMS19.FinType Free1Gen where
  elems := [.one, .genA]
  nodup := by simp
  complete x := by cases x <;> simp

/-- `FinAlpha` instance on `Free1Gen`. -/
instance instFinAlphaFree1Gen : Baudru21.FinAlpha Free1Gen :=
  finAlphaOfFinType instFinTypeFree1Gen

/-- Length-two quadratic rule for the rank-1 free monoid `{a}^*`. -/
def n2Free1 : Free1Gen -> Free1Gen -> Prod Free1Gen Free1Gen
  | .one, y => (.one, y)
  | x, .one => (.one, x)
  | .genA, .genA => (.genA, .genA)

/-- `n2Free1` satisfies `CondOne`. -/
theorem condOne_free1 : CondOne n2Free1 .one := fun q => by cases q <;> exact And.intro rfl rfl

/-- `n2Free1` satisfies `CondDiamond`. -/
theorem condDiamond_free1 : CondDiamond n2Free1 where
  idem a b := by cases a <;> cases b <;> rfl
  eq_2121 a b c := by cases a <;> cases b <;> cases c <;> rfl
  eq_1212 a b c := by cases a <;> cases b <;> cases c <;> rfl

/-- `QuadNorm Free1Gen` for the rank-1 free monoid `{a}^*`. -/
def normFree1 : QuadNorm Free1Gen :=
  QuadNorm.ofCondDiamond n2Free1 condDiamond_free1

/-- Raw published right-multiplication language `L_a` on `{a}^*` (forward reading):
    `{(a^n #^{n+1}, a^{n+1} #^n) : n >= 0}`. -/
def RawPadMulLangFwd (w : List (Prod (Option Free1Gen) (Option Free1Gen))) : Prop :=
  Exists fun n : Nat =>
    w = List.replicate n (some Free1Gen.genA, some Free1Gen.genA) ++
      [(none, some Free1Gen.genA)] ++ List.replicate n (none, none)

/-- Raw published right-multiplication language `L_a` on `{a}^*` (reversed RTL reading):
    `{(#^n a^{n+1}, #^{n+1} a^n)^R : n >= 0}`. -/
def RawPadMulLangRev (w : List (Prod (Option Free1Gen) (Option Free1Gen))) : Prop :=
  Exists fun n : Nat =>
    w = List.replicate n (none, none) ++
      [(none, some Free1Gen.genA)] ++ List.replicate n (some Free1Gen.genA, some Free1Gen.genA)

private theorem count_eq_of_replicate_eq {alpha : Type} (x sep pad : alpha)
    (hne1 : Not (x = sep)) (hne2 : Not (x = pad)) :
    forall (a b m n : Nat),
      List.replicate a x ++ [sep] ++ List.replicate b pad =
        List.replicate m x ++ [sep] ++ List.replicate n pad ->
      a = m /\ b = n
  | 0, b, 0, n, h => by
      simp only [List.replicate_zero, List.nil_append, List.singleton_append] at h
      have htail := (List.cons.inj h).2
      have hl := congrArg List.length htail
      rw [List.length_replicate, List.length_replicate] at hl
      exact And.intro rfl hl
  | 0, _, m + 1, _, h => by
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at h
      exact False.elim (hne1 (List.cons.inj h).1.symm)
  | a + 1, _, 0, _, h => by
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at h
      exact False.elim (hne1 (List.cons.inj h).1)
  | a + 1, b, m + 1, n, h => by
      simp only [List.replicate_succ, List.cons_append] at h
      have ih := count_eq_of_replicate_eq x sep pad hne1 hne2 a b m n (List.cons.inj h).2
      exact And.intro (congrArg Nat.succ ih.1) ih.2

private theorem not_regular_of_rep_sep_pad {alpha : Type} [Baudru21.FinAlpha alpha]
    (L : List alpha -> Prop) (rep sep pad : alpha)
    (hne1 : Not (rep = sep)) (hne2 : Not (rep = pad))
    (hiff : forall n : Nat, L (List.replicate n rep ++ [sep] ++ List.replicate n pad))
    (honly : forall w : List alpha, L w ->
      Exists fun n : Nat => w = List.replicate n rep ++ [sep] ++ List.replicate n pad) :
    Not (Baudru21.IsRegular L) := by
  intro hreg
  match hreg with
  | Exists.intro d hd =>
    let F := finTypeOfFinAlpha d.finQ
    match LhoteMS19.fin_pigeonhole F (Nat.le_refl F.elems.length)
        (fun k => d.run d.start (List.replicate k rep)) with
    | Exists.intro i (Exists.intro j (And.intro hij (And.intro _ heq))) =>
      let suff := [sep] ++ List.replicate i pad
      have hacc_i : d.Accepts (List.replicate i rep ++ suff) :=
        (hd _).mp (by simpa [suff, List.append_assoc] using hiff i)
      have hL := Baudru21.FinDFA.run_append d d.start (List.replicate j rep) suff
      have hR := Baudru21.FinDFA.run_append d d.start (List.replicate i rep) suff
      have hrun : d.run d.start (List.replicate j rep ++ suff) =
          d.run d.start (List.replicate i rep ++ suff) := by
        rw [hL, hR, heq]
      have hacc_j : d.Accepts (List.replicate j rep ++ suff) := by
        dsimp only [Baudru21.FinDFA.Accepts]
        rw [hrun]
        exact hacc_i
      match honly _ ((hd _).mpr hacc_j) with
      | Exists.intro n hn =>
        have hc := count_eq_of_replicate_eq rep sep pad hne1 hne2 j i n n
          (by simpa [suff, List.append_assoc] using hn)
        have hji : j = i := hc.1.trans hc.2.symm
        rw [hji] at hij
        exact Nat.lt_irrefl i hij

/-- Myhill-Nerode refutation: Picantin's raw published padding formula makes `L_a` on `{a}^*`
    NON-regular (`Baudru21.IsRegular` fails, forward reading). -/
theorem free1_rawPad_not_regular_fwd : Not (Baudru21.IsRegular RawPadMulLangFwd) :=
  not_regular_of_rep_sep_pad RawPadMulLangFwd (some .genA, some .genA) (none, some .genA)
    (none, none)
    (fun h0 => by cases (congrArg Prod.fst h0))
    (fun h0 => by cases (congrArg Prod.fst h0))
    (fun n => Exists.intro n rfl) (fun _ hw => hw)

/-- Myhill-Nerode refutation: Picantin's raw published padding formula makes `L_a` on `{a}^*`
    NON-regular under reversed (RTL) reading as well. -/
theorem free1_rawPad_not_regular_rev : Not (Baudru21.IsRegular RawPadMulLangRev) :=
  not_regular_of_rep_sep_pad RawPadMulLangRev (none, none) (none, some .genA)
    (some .genA, some .genA)
    (fun h0 => by cases (congrArg Prod.snd h0))
    (fun h0 => by cases (congrArg Prod.fst h0))
    (fun n => Exists.intro n rfl) (fun _ hw => hw)

/-- Positive counterpart on `{a}^*`: Epstein-Thurston max-padding makes `L_a` regular. -/
theorem free1_maxPad_regular :
    Baudru21.IsRegular (RightMulMaxPadRev normFree1 .one .genA) :=
  rightMulMaxPadRev_isRegular normFree1 .one condOne_free1 condDiamond_free1 .genA

end PNP.Picantin19
