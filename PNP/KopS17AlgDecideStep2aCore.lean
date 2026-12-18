/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KopS17AlgDecideStep1Core

/-!
# Verified `FRuns` Bounds for Algorithm 5.2 Slots `30..34` (Kop & Simonsen 2017, Sec. 5.2)

Self-contained core-Lean, choice-free polynomial `FRuns` correctness and cost proofs for the
predicate-packing, type-directed currying, and static RHS plan evaluation slots (`prog[30..34]`)
of Algorithm 5.2.

## Contents

1. **Branch-Merging Combinators, Size Helpers, and `PlanWellBounded`:**
   - Uniform branch-merging rules (`FRuns.matchBoolX`, `FRuns.matchOptX`, `FRuns.matchBitX`),
     element/list size bounds, `applyList_le_M`, `PlanWellBounded`, `evalNFPlan_le_M`, and
     `evalNFPlanList_size_le`.
2. **Base-Sort Predicate Packing and Type-Directed Currying (`prog[30..32]`):**
   - Verified `FRuns` bounds `semOfPredConf_runs` and `packCurry_runs`.
3. **Static Plan Evaluation (`prog[33..34]`):**
   - Verified `FRuns` bounds `evalPlan_runs_aux` and `evalPlan_runs`.
-/

set_option autoImplicit false

namespace PNP.KopS17

open PNP.Huet80AbstractRewritingCore

/-! ## Section 1: Branch-Merging Combinators, Size Helpers, and `PlanWellBounded` -/

/-- Branch-merging `FRuns` combinator for `.matchPair` on an `encBool b` scrutinee. -/
theorem FRuns.matchBoolX {prog env cond nilE pairE vF vT} {b : Bool} {rC rF rT kC kF kT X : Nat}
    (hc : FRuns prog env cond (encBool b) (rC + kC * X))
    (hf : b = false -> FRuns prog env nilE vF (rF + kF * X))
    (ht : b = true -> FRuns prog (.nil :: .nil :: env) pairE vT (rT + kT * X))
    (hX : 1 <= X) :
    FRuns prog env (.matchPair cond nilE pairE) (if b then vT else vF)
      ((rC + (rF + rT)) + (kC + (kF + kT) + 78) * X) := by
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    exact (FRuns.matchNilX hc (hf rfl) hX).mono (Nat.add_le_add
      (Nat.add_le_add_left (Nat.le_add_right rF rT) rC)
      (Nat.mul_le_mul_right X (Nat.add_le_add
        (Nat.add_le_add_left (Nat.le_add_right kF kT) kC) (by decide : 1 <= 78))))
  | true =>
    simp only [ite_true]
    have hbool : (Val.pair .nil .nil).size <= 3 * X := const_le_mul_of_pos (c := 3) hX
    exact (FRuns.matchPairX hc (ht rfl) hbool).mono (Nat.add_le_add
      (Nat.add_le_add_left (Nat.le_add_left rT rF) rC)
      (Nat.mul_le_mul_right X (Nat.add_le_add
        (Nat.add_le_add_left (Nat.le_add_left kT kF) kC) (Nat.le_refl 78))))

/-- Non-dependent `Option` eliminator into `Val` for `FRuns.matchOptX`. -/
def optVal {alpha : Type} (vN : Val) (vS : alpha -> Val) : Option alpha -> Val
  | none => vN
  | some a => vS a

/-- Branch-merging `FRuns` combinator for `.matchPair` on an `encOpt enc opt` scrutinee. -/
theorem FRuns.matchOptX {alpha : Type} {enc : alpha -> Val} {prog env scrut nilE pairE}
    {opt : Option alpha} {vN : Val} {vS : alpha -> Val} {rC rN rS kC kN kS d X : Nat}
    (hc : FRuns prog env scrut (encOpt enc opt) (rC + kC * X))
    (hn : opt = none -> FRuns prog env nilE vN (rN + kN * X))
    (hs : forall a, opt = some a -> (enc a).size <= d * X /\
      FRuns prog (.nil :: enc a :: env) pairE (vS a) (rS + kS * X))
    (hX : 1 <= X) :
    FRuns prog env (.matchPair scrut nilE pairE) (optVal vN vS opt)
      ((rC + (rN + rS)) + (kC + (kN + kS) + 26 * (1 + d + 1)) * X) := by
  cases opt with
  | none =>
    have h1le : 1 <= 26 * (1 + d + 1) := by
      have h := Nat.mul_le_mul_left 26 (Nat.succ_le_succ (Nat.zero_le (1 + d)))
      rw [Nat.mul_one] at h; exact Nat.le_trans (by decide : 1 <= 26) h
    exact (FRuns.matchNilX hc (hn rfl) hX).mono (Nat.add_le_add
      (Nat.add_le_add_left (Nat.le_add_right rN rS) rC)
      (Nat.mul_le_mul_right X (Nat.add_le_add (Nat.add_le_add_left (Nat.le_add_right kN kS) kC) h1le)))
  | some a =>
    have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
    have hpair := pair_size_le_X hnil (hs a rfl).1 hX
    exact (FRuns.matchPairX hc (hs a rfl).2 hpair).mono (Nat.add_le_add
      (Nat.add_le_add_left (Nat.le_add_left rS rN) rC)
      (Nat.mul_le_mul_right X (Nat.add_le_add (Nat.add_le_add_left (Nat.le_add_left kS kN) kC) (Nat.le_refl _))))

/-- Branch-merging `FRuns` combinator for testing `bit = 1` on `encNat bit` (`bit < 2`). -/
theorem FRuns.matchBitX {prog env scrut trueE} {bit : Nat} {bT : Bool} {rC rT kC kT ke X : Nat}
    (hbit : bit < 2)
    (hc : FRuns prog env scrut (encNat bit) (rC + kC * X))
    (he : envSize (.nil :: .nil :: env) <= ke * X)
    (ht : bit = 1 -> FRuns prog (.nil :: .nil :: env) trueE (encBool bT) (rT + kT * X))
    (hX : 1 <= X) :
    FRuns prog env (.matchPair scrut fFalse (.matchPair (.var 1) trueE fFalse))
      (encBool (decide (bit = 1) && bT))
      ((rC + rT) + (kC + (20 * ke + kT + 1) + 79) * X) := by
  cases bit with
  | zero =>
    change FRuns prog env _ (encBool false) _
    refine (FRuns.matchNilX hc (FRuns.fFalseX hX) hX).mono ?_
    rw [Nat.add_zero]
    exact Nat.add_le_add (Nat.le_add_right rC rT)
      (Nat.mul_le_mul_right X (Nat.add_le_add
        (Nat.add_le_add_left (Nat.le_add_left 1 (20 * ke + kT)) kC) (by decide : 1 <= 79)))
  | succ d =>
    cases d with
    | zero =>
      change FRuns prog env _ (encBool bT) _
      have hpair : (Val.pair .nil .nil).size <= 3 * X := const_le_mul_of_pos (c := 3) hX
      refine (FRuns.matchPairX hc (FRuns.matchNilX (FRuns.varX 1 rfl he) (ht rfl) hX) hpair).mono ?_
      rw [Nat.zero_add]
      exact Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right X (Nat.add_le_add_left (by decide : 78 <= 79) _))
    | succ d' =>
      exact False.elim (Nat.not_lt_zero d' (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hbit)))

/-- Absorbs one step polynomial bound added on the right of an accumulator `R`. -/
theorem poly_step1_right {R r1 C1 c e P M : Nat} (hM : 1 <= M) (he : 1 <= e)
    (h1 : r1 <= C1 * P * M ^ e) :
    R + r1 + c * (P * M) <= R + (C1 + c) * P * M ^ e := by
  rw [Nat.add_assoc R r1]; exact Nat.add_le_add_left (poly_add1_lin hM he h1) R

/-- Absorbs two step polynomial bounds added on the right of an accumulator `R`. -/
theorem poly_step2_right {R r1 r2 C1 C2 c e P M : Nat} (hM : 1 <= M) (he : 1 <= e)
    (h1 : r1 <= C1 * P * M ^ e) (h2 : r2 <= C2 * P * M ^ e) :
    R + r1 + r2 + c * (P * M) <= R + (C1 + C2 + c) * P * M ^ e := by
  rw [Nat.add_assoc R r1 r2, Nat.add_assoc R (r1 + r2)]
  exact Nat.add_le_add_left (poly_add2_lin hM he h1 h2) R

/-- Absorbs four step polynomial bounds added on the right of an accumulator `R`. -/
theorem poly_step4_right {R r1 r2 r3 r4 C1 C2 C3 C4 c e P M : Nat} (hM : 1 <= M) (he : 1 <= e)
    (h1 : r1 <= C1 * P * M ^ e) (h2 : r2 <= C2 * P * M ^ e)
    (h3 : r3 <= C3 * P * M ^ e) (h4 : r4 <= C4 * P * M ^ e) :
    R + r1 + r2 + r3 + r4 + c * (P * M) <= R + (C1 + C2 + C3 + C4 + c) * P * M ^ e := by
  have heq : R + r1 + r2 + r3 + r4 + c * (P * M) = R + (r1 + r2 + r3 + r4 + c * (P * M)) := by
    simp only [Nat.add_assoc]
  rw [heq]; exact Nat.add_le_add_left (poly_add4_lin hM he h1 h2 h3 h4) R

/-- Absorbs one step polynomial bound added on the left of an accumulator `R`. -/
theorem poly_step1_left {r1 R C1 c e P M : Nat} (hM : 1 <= M) (he : 1 <= e)
    (h1 : r1 <= C1 * P * M ^ e) :
    r1 + R + c * (P * M) <= R + (C1 + c) * P * M ^ e := by
  rw [Nat.add_comm r1 R]; exact poly_step1_right hM he h1

/-- Absorbs four step polynomial bounds added on the left of an accumulator `R`. -/
theorem poly_step4_left {r1 r2 r3 r4 R C1 C2 C3 C4 c e P M : Nat} (hM : 1 <= M) (he : 1 <= e)
    (h1 : r1 <= C1 * P * M ^ e) (h2 : r2 <= C2 * P * M ^ e)
    (h3 : r3 <= C3 * P * M ^ e) (h4 : r4 <= C4 * P * M ^ e) :
    r1 + r2 + r3 + r4 + R + c * (P * M) <= R + (C1 + C2 + C3 + C4 + c) * P * M ^ e := by
  rw [Nat.add_comm (r1 + r2 + r3 + r4) R, Nat.add_assoc R (r1 + r2 + r3 + r4)]
  exact Nat.add_le_add_left (poly_add4_lin hM he h1 h2 h3 h4) R

/-- Combines eight polynomial bounds and linear overhead at exponent `e >= 1`. -/
theorem poly_add8_lin {r1 r2 r3 r4 r5 r6 r7 r8 C1 C2 C3 C4 C5 C6 C7 C8 c e P M : Nat}
    (hM : 1 <= M) (he : 1 <= e)
    (h1 : r1 <= C1 * P * M ^ e) (h2 : r2 <= C2 * P * M ^ e) (h3 : r3 <= C3 * P * M ^ e)
    (h4 : r4 <= C4 * P * M ^ e) (h5 : r5 <= C5 * P * M ^ e) (h6 : r6 <= C6 * P * M ^ e)
    (h7 : r7 <= C7 * P * M ^ e) (h8 : r8 <= C8 * P * M ^ e) :
    r1 + r2 + r3 + r4 + r5 + r6 + r7 + r8 + c * (P * M) <=
      (C1 + C2 + C3 + C4 + C5 + C6 + C7 + C8 + c) * P * M ^ e :=
  poly_add_le
    (poly_add_le (poly_add_le (poly_add_le (poly_add_le
      (poly_add_le (poly_add_le (poly_add_le h1 h2) h3) h4) h5) h6) h7) h8)
    (poly_lin hM he)

/-- Every natural number in a list encoded within size `M` is at most `M`. -/
theorem mem_le_of_encList_encNat_size_le :
    forall {xs : List Nat} {M : Nat},
      (encList encNat xs).size <= M -> forall a, Membership.mem xs a -> a <= M
  | [], _, _, _, hm => False.elim (List.not_mem_nil hm)
  | x :: xs, M, h, a, hm => by
    cases List.mem_cons.mp hm with
    | inl e =>
      subst e
      have hx : (encNat a).size <= 1 * M := by rw [Nat.one_mul]; exact Nat.le_trans (val_pair_left_le _ _) h
      have hl := le_of_encNat_size_le hx
      rw [Nat.one_mul] at hl; exact hl
    | inr hr =>
      exact mem_le_of_encList_encNat_size_le (Nat.le_trans (val_pair_right_le _ _) h) a hr

/-- Safe indexed lookup `xs.getD idx 0` stays at most `M` when all elements of `xs` are at most `M`. -/
theorem list_getD_le_M :
    forall {xs : List Nat} {M : Nat},
      (forall a, Membership.mem xs a -> a <= M) -> forall idx : Nat, xs.getD idx 0 <= M
  | [], _, _, _ => Nat.zero_le _
  | x :: _, _, hall, 0 => hall x (List.mem_cons_self ..)
  | x :: _, _, hall, n + 1 =>
    list_getD_le_M (fun a ha => hall a (List.mem_cons_of_mem x ha)) n

/-- Size bound on appending a singleton `Nat` bounded by `M` onto an encoded `List Nat`. -/
theorem encList_append_singleton_size_le {cs : List Nat} {x kCs M : Nat} (hM : 1 <= M)
    (hcs : (encList encNat cs).size <= kCs * M) (hx : x <= M) :
    (encList encNat (cs ++ [x])).size <= (kCs + 5) * M := by
  rw [<- valAppend_encList]
  have h1 := valAppend_size_le (encList encNat cs) (encList encNat [x])
  have hxSz : (encList encNat [x]).size <= 5 * M := by
    simp only [encList, Val.size]
    have hxn : (encNat x).size <= 3 * M := encNat_size_le_kM hM (by rw [Nat.one_mul]; exact hx)
    have h2 : 1 + 1 <= 2 * M := const_le_mul_of_pos hM
    rw [Nat.add_assoc]; exact lin_add_le hxn h2
  exact Nat.le_trans h1 (lin_add_le hcs hxSz)

/-- Size bound on appending two encoded pattern-match binding lists. -/
theorem encBindings_append_size_le (D : DeciderATRS) {bs1 bs2 : List (Prod (Var D.sig) (Term D.sig))}
    {k1 k2 M : Nat} (h1 : (encBindings D bs1).size <= k1 * M) (h2 : (encBindings D bs2).size <= k2 * M) :
    (encBindings D (bs1 ++ bs2)).size <= (k1 + k2) * M := by
  unfold encBindings; rw [<- valAppend_encList]
  exact Nat.le_trans (valAppend_size_le _ _) (lin_add_le h1 h2)


/-- Iterated application `applyList B ty fCode xs` stays at most `M` when `fCode <= M` and `STypeBounded B U ty`. -/
theorem applyList_le_M {sig : Sig} (B : List (Term sig)) {U M : Nat} (hUM : U <= M) :
    forall (ty : SType sig.SortId) (fCode : Nat) (xs : List Nat),
      STypeBounded B U ty -> fCode <= M -> applyList B ty fCode xs <= M
  | .base _, _, [], _, hf => hf
  | .base _, _, _ :: _, _, hf => hf
  | .arr _ _, _, [], _, hf => hf
  | .arr a b, fCode, x :: xs, htb, _ =>
    applyList_le_M B hUM b (semApp B a b fCode x) xs htb.2.2
      (Nat.le_trans (Nat.le_of_lt (semApp_lt B a b fCode x)) (Nat.le_trans htb.2.2.le hUM))

mutual
  /-- Recursive semantic-cardinality bound predicate on a static `NFPlan`. -/
  def PlanWellBounded {sig : Sig} (B : List (Term sig)) (U : Nat) : NFPlan sig -> Prop
    | .dataTerm iota _ => semCard B (.base iota) <= U
    | .varApp _ ty ps => STypeBounded B U ty /\ PlanListWellBounded B U ps
    | .defApp _ remTy ps => STypeBounded B U remTy /\ PlanListWellBounded B U ps

  /-- Elementwise `PlanWellBounded` predicate on a list of `NFPlan`s. -/
  def PlanListWellBounded {sig : Sig} (B : List (Term sig)) (U : Nat) : List (NFPlan sig) -> Prop
    | [] => True
    | p :: ps => PlanWellBounded B U p /\ PlanListWellBounded B U ps
end

/-- `1 <= p.size` for every `NFPlan`. -/
theorem NFPlan.size_pos {sig : Sig} : forall p : NFPlan sig, 1 <= p.size
  | .dataTerm _ _ => Nat.le_refl 1
  | .varApp _ _ _ => Nat.le_add_right 1 _
  | .defApp _ _ _ => Nat.le_add_right 1 _

/-- Under `PlanWellBounded B U p`, `evalNFPlan` lands at most `M`. -/
theorem evalNFPlan_le_M {sig : Sig} (B : List (Term sig))
    (conf : sig.Sym -> List Nat -> Term sig -> Bool) {U M : Nat} (hUM : U <= M)
    {args : List Nat} (hargs : forall a, Membership.mem args a -> a <= M)
    (bs : List (Prod (Var sig) (Term sig))) :
    forall p : NFPlan sig, PlanWellBounded B U p -> evalNFPlan B conf args bs p <= M
  | .dataTerm iota tmpl, hp =>
    Nat.le_trans (Nat.le_of_lt (semSingleton_lt B iota (tmpl.subst (substOfPairs bs)))) (Nat.le_trans hp hUM)
  | .varApp idx ty ps, hp =>
    applyList_le_M B hUM ty (args.getD idx 0) (evalNFPlanList B conf args bs ps) hp.1 (list_getD_le_M hargs idx)
  | .defApp f remTy ps, hp =>
    Nat.le_trans (Nat.le_of_lt (packCurryByTy_lt B conf f remTy (evalNFPlanList B conf args bs ps)))
      (Nat.le_trans hp.1.le hUM)

/-- Encoded size bound for `evalNFPlanList` under `PlanListWellBounded`. -/
theorem evalNFPlanList_size_le {sig : Sig} (B : List (Term sig))
    (conf : sig.Sym -> List Nat -> Term sig -> Bool) {U M : Nat} (hU : 1 <= U) (hUM : U <= M)
    {args : List Nat} (hargs : forall a, Membership.mem args a -> a <= M)
    (bs : List (Prod (Var sig) (Term sig))) :
    forall ps : List (NFPlan sig),
      PlanListWellBounded B U ps ->
      (encList encNat (evalNFPlanList B conf args bs ps)).size <= (4 * ps.length + 1) * M
  | [], _ => by
    simp only [evalNFPlanList, encList, Val.size, List.length_nil, Nat.mul_zero, Nat.zero_add, Nat.one_mul]
    exact Nat.le_trans hU hUM
  | p :: ps, hps => by
    have hM : 1 <= M := Nat.le_trans hU hUM
    have ih := evalNFPlanList_size_le B conf hU hUM hargs bs ps hps.2
    have hp := evalNFPlan_le_M B conf hUM hargs bs p hps.1
    simp only [evalNFPlanList, encList, Val.size, List.length_cons]
    have hpSz : (encNat (evalNFPlan B conf args bs p)).size <= 3 * M :=
      encNat_size_le_kM hM (by rw [Nat.one_mul]; exact hp)
    have htot := lin_add_le (lin_add_le hpSz ih) (by rw [Nat.one_mul]; exact hM)
    have heq : 3 + (4 * ps.length + 1) + 1 = 4 * (ps.length + 1) + 1 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm 3 (4 * ps.length + 1),
        Nat.add_assoc (4 * ps.length) 1 3, Nat.add_comm 1 3]
    rw [heq] at htot; exact htot


/-! ## Section 2: Base-Sort Predicate Packing and Currying (`prog[30..32]`) -/

/-- Correctness and quartic cost bound for `bodySemOfPredConf` (`prog[30]`). -/
theorem semOfPredConf_runs (D : DeciderATRS) {prog : List FExpr} (hprog : HasAlgProg D prog) (kCs : Nat) :
    Exists fun C => forall (f : D.sig.Sym) (cs : List Nat) (buck : List (Term D.sig))
      (conf : List (Prod D.sig.Sym (Prod (List Nat) (Term D.sig)))) (M : Nat),
      1 <= M ->
      (encNat (symId D f)).size <= M ->
      (encList encNat cs).size <= kCs * M ->
      (encList (encTerm D) buck).size <= M ->
      2 ^ buck.length <= M ->
      (encList (encStmtKey D) conf).size <= M ->
      FRuns prog [.pair (encNat (symId D f)) (.pair (encList encNat cs)
        (.pair (encList (encTerm D) buck) (encList (encStmtKey D) conf)))]
        bodySemOfPredConf
        (encNat (semOfPredList (fun u => memBool (f, (cs, u)) conf) buck))
        (C * retScale prog * M ^ 4) := by
  have h_nil : Exists fun C0 => forall (f : D.sig.Sym) (cs : List Nat)
      (conf : List (Prod D.sig.Sym (Prod (List Nat) (Term D.sig)))) (M : Nat),
      1 <= M -> (encNat (symId D f)).size <= M -> (encList encNat cs).size <= kCs * M ->
      (encList (encStmtKey D) conf).size <= M ->
      FRuns prog [.pair (encNat (symId D f)) (.pair (encList encNat cs)
        (.pair (encList (encTerm D) []) (encList (encStmtKey D) conf)))]
        bodySemOfPredConf (encNat 0) (C0 * retScale prog * M ^ 3) := by
    apply exists_intro_flip; intro f cs conf M hM hf hcs hconf
    let P := retScale prog; let X := P * M
    have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
    have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
    have hfX := le_one_X prog hf; have hcsX := lift_X prog hcs; have hconfX := le_one_X prog hconf
    have hp2 := pair_size_le_X hnil hconfX hX; have hp1 := pair_size_le_X hcsX hp2 hX
    have hp0 := pair_size_le_X hfX hp1 hX; have he0 := envSize_single_le hp0
    have he1 := envSize_cons_le hfX (envSize_cons_le hp1 he0)
    have he2 := envSize_cons_le hcsX (envSize_cons_le hp2 he1)
    have he3 := envSize_cons_le hnil (envSize_cons_le hconfX he2)
    refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 1 rfl he1)
      (FRuns.matchPairX (FRuns.varX 1 rfl he2) (FRuns.matchNilX (FRuns.varX 0 rfl he3)
        (FRuns.nilX hX) hX) hp2) hp1) hp0).mono ?_
    simp only [Nat.zero_add]; exact poly_lin hM (by decide : 1 <= 3)
  have h_cons : Exists fun C1 => forall (f : D.sig.Sym) (cs : List Nat) (u : Term D.sig) (us : List (Term D.sig))
      (conf : List (Prod D.sig.Sym (Prod (List Nat) (Term D.sig)))) (M R : Nat),
      1 <= M -> (encNat (symId D f)).size <= M -> (encList encNat cs).size <= kCs * M ->
      (encList (encTerm D) (u :: us)).size <= M -> 2 ^ (u :: us).length <= M ->
      (encList (encStmtKey D) conf).size <= M ->
      FRuns prog [.pair (encNat (symId D f)) (.pair (encList encNat cs)
        (.pair (encList (encTerm D) us) (encList (encStmtKey D) conf)))]
        bodySemOfPredConf (encNat (semOfPredList (fun w => memBool (f, (cs, w)) conf) us)) R ->
      FRuns prog [.pair (encNat (symId D f)) (.pair (encList encNat cs)
        (.pair (encList (encTerm D) (u :: us)) (encList (encStmtKey D) conf)))]
        bodySemOfPredConf (encNat (semOfPredList (fun w => memBool (f, (cs, w)) conf) (u :: us)))
        (R + C1 * retScale prog * M ^ 3) := by
    apply exists_intro_flip; intro f cs u us conf M R hM hf hcs hbk hpow hconf hrec
    let P := retScale prog; let X := P * M
    have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
    have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hM)
    have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
    have hfX := le_one_X prog hf; have hcsX := lift_X prog hcs; have hbkX := le_one_X prog hbk
    have huM : (encTerm D u).size <= M := Nat.le_trans (val_pair_left_le _ _) hbk
    have huX := le_one_X prog huM; have husX := val_pair_right_X hbkX; have hconfX := le_one_X prog hconf
    let r := semOfPredList (fun w => memBool (f, (cs, w)) conf) us
    have h2rLe : r + r <= 1 * M := by
      rw [Nat.one_mul, <- Nat.two_mul]
      have h1 : 2 * r < 2 * 2 ^ us.length := Nat.mul_lt_mul_of_pos_left (semOfPredList_lt _ us) Nat.zero_lt_two
      rw [show 2 * 2 ^ us.length = 2 ^ (u :: us).length from by rw [List.length_cons, Nat.pow_succ, Nat.mul_comm]] at h1
      exact Nat.le_trans (Nat.le_of_lt h1) hpow
    have hrLe : r <= 1 * M := Nat.le_trans (Nat.le_add_right r r) h2rLe
    have hrX : (encNat r).size <= 3 * X := lift_X prog (encNat_size_le_kM hM hrLe)
    have h2rX : (encNat (r + r)).size <= 3 * X := lift_X prog (encNat_size_le_kM hM h2rLe)
    have hp2 := pair_size_le_X hbkX hconfX hX; have hp1 := pair_size_le_X hcsX hp2 hX
    have hp0 := pair_size_le_X hfX hp1 hX; have he0 := envSize_single_le hp0
    have he1 := envSize_cons_le hfX (envSize_cons_le hp1 he0)
    have he2 := envSize_cons_le hcsX (envSize_cons_le hp2 he1)
    have he3 := envSize_cons_le hbkX (envSize_cons_le hconfX he2)
    have he4 := envSize_cons_le huX (envSize_cons_le husX he3)
    have he5 := envSize_cons_le hrX he4; have he6 := envSize_cons_le h2rX he5
    have he7 := envSize_cons_le hnil (envSize_cons_le hnil he6)
    have hc30 := FRuns.callX hprog.h30
      (FRuns.pairX (FRuns.pairX (FRuns.pairX (FRuns.varX 3 rfl he4) (FRuns.varX 1 rfl he4) hX)
        (FRuns.varX 4 rfl he4) hX) (FRuns.varX 6 rfl he4) hX)
      hrec (pair_size_le_X hfX (pair_size_le_X hcsX (pair_size_le_X husX hconfX hX) hX) hX) hR
    have hc9 := FRuns.callX hprog.hlib.h9 (FRuns.pairX (FRuns.varX 0 rfl he5) (FRuns.varX 0 rfl he5) hX)
      (natAdd_runs_M hprog.hlib hM hrLe hrLe) (pair_size_le_X hrX hrX hX) hR
    have hkeyM : (encStmtKey D (f, (cs, u))).size <= (1 + (kCs + 1 + 1) + 1) * M := by
      simp only [encStmtKey, Val.size]
      exact lin_add_le (lin_add_le (by rw [Nat.one_mul]; exact hf)
        (lin_add_le (lin_add_le hcs (by rw [Nat.one_mul]; exact huM)) (by rw [Nat.one_mul]; exact hM)))
        (by rw [Nat.one_mul]; exact hM)
    have hc3 := FRuns.callX hprog.hlib.h3
      (FRuns.pairX (FRuns.varX 5 rfl he6)
        (FRuns.pairX (FRuns.pairX (FRuns.varX 2 rfl he6) (FRuns.varX 6 rfl he6) hX) (FRuns.varX 8 rfl he6) hX) hX)
      (listMem_runs_M hprog.hlib (c2 := 1) hkeyM (by rw [Nat.one_mul]; exact hconf))
      (pair_size_le_X (pair_size_le_X hfX (pair_size_le_X hcsX huX hX) hX) hconfX hX) hR
    rw [show valMem (.pair (encNat (symId D f)) (.pair (encList encNat cs) (encTerm D u)))
        (encList (encStmtKey D) conf) = memBool (f, (cs, u)) conf from
      valMem_encList (encStmtKey_inj D) (f, (cs, u)) conf] at hc3
    have hbr := FRuns.matchBoolX hc3 (fun _ => FRuns.varX 0 rfl he6)
      (fun _ => FRuns.fSuccX (FRuns.varX 2 rfl he7) hX) hX
    have hresEq : (if memBool (f, (cs, u)) conf = true then .pair .nil (encNat (r + r)) else encNat (r + r)) =
        encNat (semOfPredList (fun w => memBool (f, (cs, w)) conf) (u :: us)) := by
      unfold semOfPredList; dsimp only [r]
      cases memBool (f, (cs, u)) conf with
      | false => simp only [Bool.false_eq_true, ite_false, Nat.zero_add, Nat.two_mul]
      | true => simp only [ite_true]; rw [Nat.two_mul, Nat.add_comm 1 (r + r)]; rfl
    rw [hresEq] at hbr
    refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 1 rfl he1)
      (FRuns.matchPairX (FRuns.varX 1 rfl he2) (FRuns.matchPairX (FRuns.varX 0 rfl he3)
        (FRuns.letEX hc30 (FRuns.letEX hc9 hbr h2rX) hrX) hbkX) hp2) hp1) hp0).mono ?_
    simp only [Nat.zero_add, Nat.add_zero, <- Nat.add_assoc]
    exact poly_step2_right hM (by decide : 1 <= 3) (poly_bump hM (by decide : 2 <= 3) (Nat.le_refl _)) (Nat.le_refl _)
  match h_nil, h_cons with
  | Exists.intro C0 f0, Exists.intro C1 f1 =>
    refine Exists.intro (C0 + C1) (fun f cs buck conf M hM hf hcs hbk hpow hconf => ?_)
    have hloop : forall bs : List (Term D.sig),
        (encList (encTerm D) bs).size <= M -> 2 ^ bs.length <= M ->
        FRuns prog [.pair (encNat (symId D f)) (.pair (encList encNat cs)
          (.pair (encList (encTerm D) bs) (encList (encStmtKey D) conf)))]
          bodySemOfPredConf (encNat (semOfPredList (fun w => memBool (f, (cs, w)) conf) bs))
          ((bs.length + 1) * ((C0 + C1) * retScale prog * M ^ 3)) := by
      intro bs
      induction bs with
      | nil =>
        intro _ _; rw [List.length_nil, Nat.zero_add, Nat.one_mul]
        exact (f0 f cs conf M hM hf hcs hconf).mono (poly_le_left (Nat.le_refl _))
      | cons u us ih =>
        intro hbs hbp
        have husSz : (encList (encTerm D) us).size <= M := Nat.le_trans (val_pair_right_le _ _) hbs
        have husPow : 2 ^ us.length <= M :=
          Nat.le_trans (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_succ _)) hbp
        refine (f1 f cs u us conf M _ hM hf hcs hbs hbp hconf (ih husSz husPow)).mono ?_
        rw [List.length_cons]
        exact poly_loop_cons (Nat.le_refl _) (Nat.le_refl _) (Nat.le_add_left C1 C0)
    have hlen : buck.length + 1 <= 1 * M := by
      rw [Nat.one_mul]; exact Nat.le_trans (encList_len_succ_le_size (encTerm D) buck) hbk
    have hcl := poly_loop_close (n := buck.length + 1) (K := 1) (e := 3) (C := C0 + C1)
      (P := retScale prog) (M := M) hlen (Nat.le_refl _)
    rw [Nat.one_mul] at hcl
    exact (hloop buck hbk hpow).mono hcl

/-- Correctness and polynomial cost bound for `bodyPackCurry` (`prog[31]`) and `bodyPackCurryLoop` (`prog[32]`). -/
theorem packCurry_runs (D : DeciderATRS) {prog : List FExpr} (hprog : HasAlgProg D prog) :
    forall (ty : SType D.sig.SortId) (kCs : Nat),
      Exists fun C => Exists fun e => forall (B : List (Term D.sig)) (U M : Nat)
        (f : D.sig.Sym) (cs : List Nat)
        (conf : List (Prod D.sig.Sym (Prod (List Nat) (Term D.sig)))),
        1 <= U -> U <= M ->
        (encBaseCards D B).size <= M ->
        (encBuckets D B).size <= M ->
        (forall s, (encList (encTerm D) (baseBucket B s)).size <= M) ->
        (encNat (symId D f)).size <= M ->
        (encList encNat cs).size <= kCs * M ->
        (encList (encStmtKey D) conf).size <= M ->
        STypeBounded B U ty ->
        FRuns prog [.pair (encNat (symId D f)) (.pair (encList encNat cs)
          (.pair (encSType D ty) (.pair (encList (encStmtKey D) conf)
            (.pair (encBaseCards D B) (encBuckets D B)))))]
          bodyPackCurry
          (encNat (packCurryByTy B (fun g a u => memBool (g, (a, u)) conf) f cs ty))
          (C * retScale prog * M ^ e)
  | .base iota, kCs => by
    match semOfPredConf_runs D hprog kCs with
    | Exists.intro C30 h30 =>
      apply exists2_intro_flip 4; intro B U M f cs conf hU hUM hBC hBK hBuckSz hf hcs hconf htb
      let P := retScale prog; let X := P * M
      have hM : 1 <= M := Nat.le_trans hU hUM; have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
      have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hM)
      have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
      have hnilM : Val.nil.size <= 1 * M := by rw [Nat.one_mul]; exact hM
      have hfX := le_one_X prog hf; have hcsX := lift_X prog hcs
      have hsIdM := val_size_le_self_M (encNat (sortId D iota)) hM; have hsIdX := lift_X prog hsIdM
      have htyX := pair_size_le_X hnil hsIdX hX; have hconfX := le_one_X prog hconf
      have hbcX := le_one_X prog hBC; have hbkX := le_one_X prog hBK
      have hbuckX := le_one_X prog (hBuckSz iota)
      have hp4 := pair_size_le_X hbcX hbkX hX; have hp3 := pair_size_le_X hconfX hp4 hX
      have hp2 := pair_size_le_X htyX hp3 hX; have hp1 := pair_size_le_X hcsX hp2 hX
      have hp0 := pair_size_le_X hfX hp1 hX; have he0 := envSize_single_le hp0
      have he1 := envSize_cons_le hfX (envSize_cons_le hp1 he0)
      have he2 := envSize_cons_le hcsX (envSize_cons_le hp2 he1)
      have he3 := envSize_cons_le htyX (envSize_cons_le hp3 he2)
      have he4 := envSize_cons_le hconfX (envSize_cons_le hp4 he3)
      have he5 := envSize_cons_le hbcX (envSize_cons_le hbkX he4)
      have he6 := envSize_cons_le hnil (envSize_cons_le hsIdX he5)
      have hc7 := FRuns.callX hprog.hlib.h7
        (FRuns.pairX (FRuns.pairX (FRuns.nilX hX) (FRuns.varX 3 rfl he6) hX) (FRuns.varX 1 rfl he6) hX)
        (listLookupDef_runs_M hprog.hlib (c2 := 1) (c3 := 1) hsIdM (by rw [Nat.one_mul]; exact hBK) hnilM)
        (pair_size_le_X hsIdX (pair_size_le_X hbkX hnil hX) hX) hR
      rw [valLookupDef_encBuckets] at hc7
      have hc30 := FRuns.callX hprog.h30
        (FRuns.pairX (FRuns.pairX (FRuns.pairX (FRuns.varX 4 rfl he6) hc7 hX) (FRuns.varX 8 rfl he6) hX)
          (FRuns.varX 10 rfl he6) hX)
        (h30 f cs (baseBucket B iota) conf M hM hf hcs (hBuckSz iota) (Nat.le_trans htb hUM) hconf)
        (pair_size_le_X hfX (pair_size_le_X hcsX (pair_size_le_X hbuckX hconfX hX) hX) hX) hR
      rw [semOfPredList_eq_semOfPred] at hc30
      refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 1 rfl he1)
        (FRuns.matchPairX (FRuns.varX 1 rfl he2) (FRuns.matchPairX (FRuns.varX 1 rfl he3)
          (FRuns.matchPairX (FRuns.varX 1 rfl he4) (FRuns.matchPairX (FRuns.varX 4 rfl he5)
            (FRuns.matchNilX (FRuns.varX 0 rfl he6) hc30 hX) htyX) hp4) hp3) hp2) hp1) hp0).mono ?_
      simp only [Nat.zero_add, Nat.add_zero, <- Nat.add_assoc]
      exact poly_add2_lin hM (by decide : 1 <= 4) (poly_bump hM (by decide : 3 <= 4) (Nat.le_refl _)) (Nat.le_refl _)
  | .arr a b, kCs => by
    match semCard_runs D hprog a, semCard_runs D hprog b, packCurry_runs D hprog b (kCs + 5) with
    | Exists.intro Ca ha, Exists.intro Cb hb, Exists.intro Csub (Exists.intro esub hsub) =>
      let eStep := Nat.max esub 3
      have h3e : 3 <= eStep := Nat.le_max_right esub 3
      have h2e : 2 <= eStep := Nat.le_trans (by decide : 2 <= 3) h3e
      have h1e : 1 <= eStep := Nat.le_trans (by decide : 1 <= 3) h3e
      have hse : esub <= eStep := Nat.le_max_left esub 3
      have h_loop_nil : Exists fun C0 => forall (B : List (Term D.sig)) (U M cur : Nat)
          (f : D.sig.Sym) (cs : List Nat)
          (conf : List (Prod D.sig.Sym (Prod (List Nat) (Term D.sig)))),
          1 <= U -> U <= M -> (encBaseCards D B).size <= M -> (encBuckets D B).size <= M ->
          (encNat (symId D f)).size <= M -> (encList encNat cs).size <= kCs * M ->
          (encList (encStmtKey D) conf).size <= M -> cur <= M -> STypeBounded B U (.arr a b) ->
          FRuns prog [.pair (.pair (encNat (symId D f)) (.pair (encList encNat cs) (encSType D b)))
            (.pair (.pair (encNat cur) (.pair (encNat 0) (encNat (semCard B b))))
              (.pair (encList (encStmtKey D) conf) (.pair (encBaseCards D B) (encBuckets D B))))]
            bodyPackCurryLoop (encNat 0) (C0 * retScale prog * M ^ eStep) := by
        apply exists_intro_flip; intro B U M cur f cs conf hU hUM hBC hBK hf hcs hconf hcur htb
        let P := retScale prog; let X := P * M
        have hM : 1 <= M := Nat.le_trans hU hUM; have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
        have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
        have hfX := le_one_X prog hf; have hcsX := lift_X prog hcs
        have hbV := val_size_le_self_X prog (encSType D b) hM
        have hcsb := pair_size_le_X hcsX hbV hX; have hhead := pair_size_le_X hfX hcsb hX
        have hcurX : (encNat cur).size <= 3 * X := lift_X prog (encNat_size_le_kM hM (by rw [Nat.one_mul]; exact hcur))
        have hbaseX : (encNat (semCard B b)).size <= 3 * X :=
          lift_X prog (encNat_size_le_kM hM (by rw [Nat.one_mul]; exact Nat.le_trans htb.2.2.le hUM))
        have hrb := pair_size_le_X hnil hbaseX hX; have hlp := pair_size_le_X hcurX hrb hX
        have henvP := pair_size_le_X (le_one_X prog hconf)
          (pair_size_le_X (le_one_X prog hBC) (le_one_X prog hBK) hX) hX
        have htail0 := pair_size_le_X hlp henvP hX; have hp0 := pair_size_le_X hhead htail0 hX
        have he0 := envSize_single_le hp0; have he1 := envSize_cons_le hhead (envSize_cons_le htail0 he0)
        have he2 := envSize_cons_le hfX (envSize_cons_le hcsb he1)
        have he3 := envSize_cons_le hcsX (envSize_cons_le hbV he2)
        have he4 := envSize_cons_le hlp (envSize_cons_le henvP he3)
        have he5 := envSize_cons_le hcurX (envSize_cons_le hrb he4)
        have he6 := envSize_cons_le hnil (envSize_cons_le hbaseX he5)
        refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 0 rfl he1)
          (FRuns.matchPairX (FRuns.varX 1 rfl he2) (FRuns.matchPairX (FRuns.varX 5 rfl he3)
            (FRuns.matchPairX (FRuns.varX 0 rfl he4) (FRuns.matchPairX (FRuns.varX 1 rfl he5)
              (FRuns.matchNilX (FRuns.varX 0 rfl he6) (FRuns.nilX hX) hX) hrb) hlp) htail0) hcsb) hhead) hp0).mono ?_
        simp only [Nat.zero_add]; exact poly_lin hM h1e
      have h_loop_step : Exists fun C1 => forall (B : List (Term D.sig)) (U M cur r R : Nat)
          (f : D.sig.Sym) (cs : List Nat)
          (conf : List (Prod D.sig.Sym (Prod (List Nat) (Term D.sig)))),
          1 <= U -> U <= M -> (encBaseCards D B).size <= M -> (encBuckets D B).size <= M ->
          (forall s, (encList (encTerm D) (baseBucket B s)).size <= M) ->
          (encNat (symId D f)).size <= M -> (encList encNat cs).size <= kCs * M ->
          (encList (encStmtKey D) conf).size <= M ->
          cur + (r + 1) <= semCard B a -> STypeBounded B U (.arr a b) ->
          FRuns prog [.pair (.pair (encNat (symId D f)) (.pair (encList encNat cs) (encSType D b)))
            (.pair (.pair (encNat (cur + 1)) (.pair (encNat r) (encNat (semCard B b))))
              (.pair (encList (encStmtKey D) conf) (.pair (encBaseCards D B) (encBuckets D B))))]
            bodyPackCurryLoop
            (encNat (packDigitsFrom (semCard B b)
              (fun x => packCurryByTy B (fun g a u => memBool (g, (a, u)) conf) f (cs ++ [x]) b) (cur + 1) r)) R ->
          FRuns prog [.pair (.pair (encNat (symId D f)) (.pair (encList encNat cs) (encSType D b)))
            (.pair (.pair (encNat cur) (.pair (encNat (r + 1)) (encNat (semCard B b))))
              (.pair (encList (encStmtKey D) conf) (.pair (encBaseCards D B) (encBuckets D B))))]
            bodyPackCurryLoop
            (encNat (packDigitsFrom (semCard B b)
              (fun x => packCurryByTy B (fun g a u => memBool (g, (a, u)) conf) f (cs ++ [x]) b) cur (r + 1)))
            (R + C1 * retScale prog * M ^ eStep) := by
        apply exists_intro_flip; intro B U M cur r R f cs conf hU hUM hBC hBK hBuckSz hf hcs hconf hcr htb hrec
        let P := retScale prog; let X := P * M
        have hM : 1 <= M := Nat.le_trans hU hUM; have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
        have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hM)
        have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
        have hcaM : semCard B a <= M := Nat.le_trans htb.2.1.le hUM
        have hcbM : semCard B b <= 1 * M := by rw [Nat.one_mul]; exact Nat.le_trans htb.2.2.le hUM
        have hcurM : cur <= M := Nat.le_trans (Nat.le_add_right cur (r + 1)) (Nat.le_trans hcr hcaM)
        have hcur1M : cur + 1 <= M :=
          Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le r)) cur) (Nat.le_trans hcr hcaM)
        have hr1M : r + 1 <= M := Nat.le_trans (Nat.le_add_left (r + 1) cur) (Nat.le_trans hcr hcaM)
        have hrM : r <= M := Nat.le_trans (Nat.le_succ r) hr1M
        have hfX := le_one_X prog hf; have hcsX := lift_X prog hcs
        have hbV := val_size_le_self_X prog (encSType D b) hM
        have hcsb := pair_size_le_X hcsX hbV hX; have hhead := pair_size_le_X hfX hcsb hX
        have hcurX : (encNat cur).size <= 3 * X := lift_X prog (encNat_size_le_kM hM (by rw [Nat.one_mul]; exact hcurM))
        have hcur1X : (encNat (cur + 1)).size <= 3 * X :=
          lift_X prog (encNat_size_le_kM hM (by rw [Nat.one_mul]; exact hcur1M))
        have hr1X : (encNat (r + 1)).size <= 3 * X :=
          lift_X prog (encNat_size_le_kM hM (by rw [Nat.one_mul]; exact hr1M))
        have hrX : (encNat r).size <= 3 * X := lift_X prog (encNat_size_le_kM hM (by rw [Nat.one_mul]; exact hrM))
        have hbaseX : (encNat (semCard B b)).size <= 3 * X := lift_X prog (encNat_size_le_kM hM hcbM)
        have hrb := pair_size_le_X hr1X hbaseX hX; have hlp := pair_size_le_X hcurX hrb hX
        have henvP := pair_size_le_X (le_one_X prog hconf)
          (pair_size_le_X (le_one_X prog hBC) (le_one_X prog hBK) hX) hX
        have htail0 := pair_size_le_X hlp henvP hX; have hp0 := pair_size_le_X hhead htail0 hX
        have he0 := envSize_single_le hp0; have he1 := envSize_cons_le hhead (envSize_cons_le htail0 he0)
        have he2 := envSize_cons_le hfX (envSize_cons_le hcsb he1)
        have he3 := envSize_cons_le hcsX (envSize_cons_le hbV he2)
        have he4 := envSize_cons_le hlp (envSize_cons_le henvP he3)
        have he5 := envSize_cons_le hcurX (envSize_cons_le hrb he4)
        have he6 := envSize_cons_le hr1X (envSize_cons_le hbaseX he5)
        have he7 := envSize_cons_le hnil (envSize_cons_le hrX he6)
        have hsingM : (encList encNat [cur]).size <= 5 * M := by
          simp only [encList, Val.size]; rw [Nat.add_assoc]
          exact lin_add_le (encNat_size_le_kM hM (by rw [Nat.one_mul]; exact hcurM)) (const_le_mul_of_pos hM)
        have hcsAppM := encList_append_singleton_size_le hM hcs hcurM
        have hcsAppX := lift_X prog hcsAppM
        have hc2 := FRuns.callX hprog.hlib.h2
          (FRuns.pairX (FRuns.pairX (FRuns.nilX hX) (FRuns.varX 4 rfl he7) hX) (FRuns.varX 8 rfl he7) hX)
          (listAppend_runs_M hprog.hlib hcs hsingM) (pair_size_le_X hcsX (lift_X prog hsingM) hX) hR
        rw [show valAppend (encList encNat cs) (.pair (encNat cur) .nil) = encList encNat (cs ++ [cur]) from
          valAppend_encList encNat cs [cur]] at hc2
        let vCur := packCurryByTy B (fun g a u => memBool (g, (a, u)) conf) f (cs ++ [cur]) b
        let dRec := packDigitsFrom (semCard B b)
          (fun x => packCurryByTy B (fun g a u => memBool (g, (a, u)) conf) f (cs ++ [x]) b) (cur + 1) r
        have hvCurM : vCur <= 1 * M := by
          rw [Nat.one_mul]
          exact Nat.le_trans (Nat.le_of_lt (packCurryByTy_lt B _ f b (cs ++ [cur]))) (Nat.le_trans htb.2.2.le hUM)
        have hdRecLt : dRec < semCard B b ^ r :=
          packDigitsFrom_lt (semCard B b) (semCard_pos B b) _
            (fun x => packCurryByTy_lt B _ f b (cs ++ [x])) r (cur + 1)
        have hprodM : semCard B b * dRec <= 1 * M := by
          rw [Nat.one_mul]
          have h1 : semCard B b * dRec <= semCard B b * semCard B b ^ r := Nat.mul_le_mul_left _ (Nat.le_of_lt hdRecLt)
          rw [show semCard B b * semCard B b ^ r = semCard B b ^ (r + 1) from by rw [Nat.pow_succ, Nat.mul_comm]] at h1
          exact Nat.le_trans h1 (Nat.le_trans
            (Nat.pow_le_pow_right (semCard_pos B b) (Nat.le_trans (Nat.le_add_left (r + 1) cur) hcr))
            (Nat.le_trans htb.1 hUM))
        have hdRecM : dRec <= 1 * M := by
          have ha := Nat.mul_le_mul_right dRec (semCard_pos B b); rw [Nat.one_mul] at ha; exact Nat.le_trans ha hprodM
        have hc31 := FRuns.callX hprog.h31
          (FRuns.pairX (FRuns.pairX (FRuns.pairX (FRuns.varX 7 rfl he7) (FRuns.varX 9 rfl he7) hX) hc2 hX)
            (FRuns.varX 10 rfl he7) hX)
          (hsub B U M f (cs ++ [cur]) conf hU hUM hBC hBK hBuckSz hf hcsAppM hconf htb.2.2)
          (pair_size_le_X hfX (pair_size_le_X hcsAppX (pair_size_le_X hbV henvP hX) hX) hX) hR
        have hc32 := FRuns.callX hprog.h32
          (FRuns.pairX (FRuns.pairX (FRuns.varX 7 rfl he7)
            (FRuns.pairX (FRuns.pairX (FRuns.varX 3 rfl he7) (FRuns.varX 1 rfl he7) hX)
              (FRuns.fSuccX (FRuns.varX 4 rfl he7) hX) hX) hX) (FRuns.varX 12 rfl he7) hX)
          hrec (pair_size_le_X hhead (pair_size_le_X (pair_size_le_X hcur1X (pair_size_le_X hrX hbaseX hX) hX)
            henvP hX) hX) hR
        have hc10 := FRuns.callX hprog.hlib.h10 (FRuns.pairX hc32 (FRuns.varX 3 rfl he7) hX)
          (natMul_runs_M hprog.hlib hM hprodM hcbM hdRecM)
          (pair_size_le_X hbaseX (lift_X prog (encNat_size_le_kM hM hdRecM)) hX) hR
        have hc9 := FRuns.callX hprog.hlib.h9 (FRuns.pairX hc10 hc31 hX)
          (natAdd_runs_M hprog.hlib hM hvCurM hprodM)
          (pair_size_le_X (lift_X prog (encNat_size_le_kM hM hvCurM))
            (lift_X prog (encNat_size_le_kM hM hprodM)) hX) hR
        refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 0 rfl he1)
          (FRuns.matchPairX (FRuns.varX 1 rfl he2) (FRuns.matchPairX (FRuns.varX 5 rfl he3)
            (FRuns.matchPairX (FRuns.varX 0 rfl he4) (FRuns.matchPairX (FRuns.varX 1 rfl he5)
              (FRuns.matchPairX (FRuns.varX 0 rfl he6) hc9 hr1X) hrb) hlp) htail0) hcsb) hhead) hp0).mono ?_
        simp only [Nat.zero_add, Nat.add_zero, <- Nat.add_assoc]
        exact poly_step4_right hM h1e (poly_bump hM h3e (Nat.le_refl _)) (poly_bump hM h2e (Nat.le_refl _))
          (poly_bump hM hse (Nat.le_refl _)) (poly_bump hM h2e (Nat.le_refl _))
      match h_loop_nil, h_loop_step with
      | Exists.intro C0 f0, Exists.intro C1 f1 =>
        let eTot := Nat.max 4 (eStep + 1)
        have h4t : 4 <= eTot := Nat.le_max_left 4 (eStep + 1)
        have hst : eStep + 1 <= eTot := Nat.le_max_right 4 (eStep + 1)
        have h1t : 1 <= eTot := Nat.le_trans (by decide : 1 <= 4) h4t
        apply exists2_intro_flip eTot; intro B U M f cs conf hU hUM hBC hBK hBuckSz hf hcs hconf htb
        let P := retScale prog; let X := P * M
        have hM : 1 <= M := Nat.le_trans hU hUM; have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
        have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hM)
        have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
        have htag : (Val.pair .nil .nil).size <= 3 * X := const_le_mul_of_pos hX
        have hloop : forall (rem cur : Nat), cur + rem <= semCard B a ->
            FRuns prog [.pair (.pair (encNat (symId D f)) (.pair (encList encNat cs) (encSType D b)))
              (.pair (.pair (encNat cur) (.pair (encNat rem) (encNat (semCard B b))))
                (.pair (encList (encStmtKey D) conf) (.pair (encBaseCards D B) (encBuckets D B))))]
              bodyPackCurryLoop
              (encNat (packDigitsFrom (semCard B b)
                (fun x => packCurryByTy B (fun g a u => memBool (g, (a, u)) conf) f (cs ++ [x]) b) cur rem))
              ((rem + 1) * ((C0 + C1) * P * M ^ eStep)) := by
          intro rem
          induction rem with
          | zero =>
            intro cur hcr; rw [Nat.zero_add, Nat.one_mul]
            have hcurM : cur <= M := Nat.le_trans (by rw [Nat.add_zero] at hcr; exact hcr) (Nat.le_trans htb.2.1.le hUM)
            exact (f0 B U M cur f cs conf hU hUM hBC hBK hf hcs hconf hcurM htb).mono (poly_le_left (Nat.le_refl _))
          | succ r ih =>
            intro cur hcr
            have hcr' : (cur + 1) + r <= semCard B a := by rw [Nat.add_assoc cur 1 r, Nat.add_comm 1 r]; exact hcr
            refine (f1 B U M cur r _ f cs conf hU hUM hBC hBK hBuckSz hf hcs hconf hcr htb (ih (cur + 1) hcr')).mono ?_
            exact poly_loop_cons (Nat.le_refl _) (Nat.le_refl _) (Nat.le_add_left C1 C0)
        have hcaM : semCard B a <= M := Nat.le_trans htb.2.1.le hUM
        have hcbM : semCard B b <= M := Nat.le_trans htb.2.2.le hUM
        have hlen : semCard B a + 1 <= 2 * M := by rw [Nat.two_mul]; exact Nat.add_le_add hcaM hM
        have hloopRun := (hloop (semCard B a) 0 (by rw [Nat.zero_add]; exact Nat.le_refl _)).mono
          (poly_loop_close hlen (Nat.le_refl _))
        have hfX := le_one_X prog hf; have hcsX := lift_X prog hcs
        have haV := val_size_le_self_X prog (encSType D a) hM; have hbV := val_size_le_self_X prog (encSType D b) hM
        have habV := pair_size_le_X haV hbV hX; have htyX := pair_size_le_X htag habV hX
        have hconfX := le_one_X prog hconf; have hbcX := le_one_X prog hBC; have hbkX := le_one_X prog hBK
        have hp4 := pair_size_le_X hbcX hbkX hX; have hp3 := pair_size_le_X hconfX hp4 hX
        have hp2 := pair_size_le_X htyX hp3 hX; have hp1 := pair_size_le_X hcsX hp2 hX
        have hp0 := pair_size_le_X hfX hp1 hX; have he0 := envSize_single_le hp0
        have he1 := envSize_cons_le hfX (envSize_cons_le hp1 he0)
        have he2 := envSize_cons_le hcsX (envSize_cons_le hp2 he1)
        have he3 := envSize_cons_le htyX (envSize_cons_le hp3 he2)
        have he4 := envSize_cons_le hconfX (envSize_cons_le hp4 he3)
        have he5 := envSize_cons_le hbcX (envSize_cons_le hbkX he4)
        have he6 := envSize_cons_le htag (envSize_cons_le habV he5)
        have he7 := envSize_cons_le hnil (envSize_cons_le hnil he6)
        have he8 := envSize_cons_le haV (envSize_cons_le hbV he7)
        have hcA := FRuns.callX hprog.h22 (FRuns.pairX (FRuns.varX 6 rfl he8) (FRuns.varX 0 rfl he8) hX)
          (ha B U M hU hUM hBC htb.2.1) (pair_size_le_X haV hbcX hX) hR
        have hcB := FRuns.callX hprog.h22 (FRuns.pairX (FRuns.varX 6 rfl he8) (FRuns.varX 1 rfl he8) hX)
          (hb B U M hU hUM hBC htb.2.2) (pair_size_le_X hbV hbcX hX) hR
        have harg32 := pair_size_le_X (pair_size_le_X hfX (pair_size_le_X hcsX hbV hX) hX)
          (pair_size_le_X (pair_size_le_X hnil (pair_size_le_X
            (lift_X prog (encNat_size_le_kM hM (by rw [Nat.one_mul]; exact hcaM)))
            (lift_X prog (encNat_size_le_kM hM (by rw [Nat.one_mul]; exact hcbM))) hX) hX) hp3 hX) hX
        have hc32 := FRuns.callX hprog.h32
          (FRuns.pairX (FRuns.pairX (FRuns.varX 11 rfl he8)
            (FRuns.pairX (FRuns.pairX hcB hcA hX) (FRuns.nilX hX) hX) hX)
            (FRuns.pairX (FRuns.pairX (FRuns.varX 1 rfl he8) (FRuns.varX 12 rfl he8) hX) (FRuns.varX 14 rfl he8) hX) hX)
          hloopRun harg32 hR
        refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 1 rfl he1)
          (FRuns.matchPairX (FRuns.varX 1 rfl he2) (FRuns.matchPairX (FRuns.varX 1 rfl he3)
            (FRuns.matchPairX (FRuns.varX 1 rfl he4) (FRuns.matchPairX (FRuns.varX 4 rfl he5)
              (FRuns.matchPairX (FRuns.varX 0 rfl he6) (FRuns.matchPairX (FRuns.varX 3 rfl he7)
                hc32 habV) htag) htyX) hp4) hp3) hp2) hp1) hp0).mono ?_
        simp only [Nat.zero_add, Nat.add_zero, <- Nat.add_assoc]
        exact poly_add3_lin hM h1t (poly_bump hM h4t (Nat.le_refl _)) (poly_bump hM h4t (Nat.le_refl _))
          (poly_bump hM hst (Nat.le_refl _))

/-! ## Section 3: Static Plan Evaluation (`prog[33..34]`) -/

/-- Combined strong induction for `bodyEvalPlan` (`prog[33]`) and `bodyEvalPlanList` (`prog[34]`). -/
theorem evalPlan_runs_aux (D : DeciderATRS) {prog : List FExpr} (hprog : HasAlgProg D prog) (kBs : Nat) :
    forall n : Nat,
      (forall p : NFPlan D.sig, p.size <= n ->
        Exists fun C => Exists fun e => forall (B : List (Term D.sig)) (U M : Nat)
          (args : List Nat) (bs : List (Prod (Var D.sig) (Term D.sig)))
          (conf : List (Prod D.sig.Sym (Prod (List Nat) (Term D.sig)))),
          1 <= U -> U <= M ->
          (encBaseCards D B).size <= M -> (encBuckets D B).size <= M ->
          (forall s, (encList (encTerm D) (baseBucket B s)).size <= M) ->
          (forall g, (encNat (symId D g)).size <= M) ->
          (encList encNat args).size <= M -> (encBindings D bs).size <= kBs * M ->
          (encList (encStmtKey D) conf).size <= M -> PlanWellBounded B U p ->
          FRuns prog [.pair (encNFPlan D p) (.pair (.pair (encList encNat args) (encBindings D bs))
            (.pair (encList (encStmtKey D) conf) (.pair (encBaseCards D B) (encBuckets D B))))]
            bodyEvalPlan
            (encNat (evalNFPlan B (fun g a u => memBool (g, (a, u)) conf) args bs p))
            (C * retScale prog * M ^ e)) /\
      (forall ps : List (NFPlan D.sig), NFPlan.listSize ps <= n ->
        Exists fun C => Exists fun e => forall (B : List (Term D.sig)) (U M : Nat)
          (args : List Nat) (bs : List (Prod (Var D.sig) (Term D.sig)))
          (conf : List (Prod D.sig.Sym (Prod (List Nat) (Term D.sig)))),
          1 <= U -> U <= M ->
          (encBaseCards D B).size <= M -> (encBuckets D B).size <= M ->
          (forall s, (encList (encTerm D) (baseBucket B s)).size <= M) ->
          (forall g, (encNat (symId D g)).size <= M) ->
          (encList encNat args).size <= M -> (encBindings D bs).size <= kBs * M ->
          (encList (encStmtKey D) conf).size <= M -> PlanListWellBounded B U ps ->
          FRuns prog [.pair (encNFPlanList D ps) (.pair (.pair (encList encNat args) (encBindings D bs))
            (.pair (encList (encStmtKey D) conf) (.pair (encBaseCards D B) (encBuckets D B))))]
            bodyEvalPlanList
            (encList encNat (evalNFPlanList B (fun g a u => memBool (g, (a, u)) conf) args bs ps))
            (C * retScale prog * M ^ e))
  | 0 => by
    refine And.intro (fun p hp => False.elim (Nat.not_succ_le_zero 0 (Nat.le_trans (NFPlan.size_pos p) hp)))
      (fun ps hps => ?_)
    cases ps with
    | cons p _ =>
      exact False.elim (Nat.not_succ_le_zero 0
        (Nat.le_trans (NFPlan.size_pos p) (Nat.le_trans (Nat.le_add_right _ _) hps)))
    | nil =>
      apply exists2_intro_flip 1; intro B U M args bs conf hU hUM hBC hBK _ _ hargs hbs hconf _
      let P := retScale prog; let X := P * M
      have hM : 1 <= M := Nat.le_trans hU hUM; have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
      have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
      have hctx := pair_size_le_X (pair_size_le_X (le_one_X prog hargs) (lift_X prog hbs) hX)
        (pair_size_le_X (le_one_X prog hconf) (pair_size_le_X (le_one_X prog hBC) (le_one_X prog hBK) hX) hX) hX
      have hp0 := pair_size_le_X hnil hctx hX
      have he0 := envSize_single_le hp0; have he1 := envSize_cons_le hnil (envSize_cons_le hctx he0)
      refine (FRuns.matchPairX (FRuns.varX 0 rfl he0)
        (FRuns.matchNilX (FRuns.varX 0 rfl he1) (FRuns.nilX hX) hX) hp0).mono ?_
      simp only [Nat.zero_add]; exact poly_lin hM (Nat.le_refl 1)
  | n + 1 => by
    have ih := evalPlan_runs_aux D hprog kBs n
    have hPlan : forall p : NFPlan D.sig, p.size <= n + 1 ->
        Exists fun C => Exists fun e => forall (B : List (Term D.sig)) (U M : Nat)
          (args : List Nat) (bs : List (Prod (Var D.sig) (Term D.sig)))
          (conf : List (Prod D.sig.Sym (Prod (List Nat) (Term D.sig)))),
          1 <= U -> U <= M -> (encBaseCards D B).size <= M -> (encBuckets D B).size <= M ->
          (forall s, (encList (encTerm D) (baseBucket B s)).size <= M) ->
          (forall g, (encNat (symId D g)).size <= M) ->
          (encList encNat args).size <= M -> (encBindings D bs).size <= kBs * M ->
          (encList (encStmtKey D) conf).size <= M -> PlanWellBounded B U p ->
          FRuns prog [.pair (encNFPlan D p) (.pair (.pair (encList encNat args) (encBindings D bs))
            (.pair (encList (encStmtKey D) conf) (.pair (encBaseCards D B) (encBuckets D B))))]
            bodyEvalPlan
            (encNat (evalNFPlan B (fun g a u => memBool (g, (a, u)) conf) args bs p))
            (C * retScale prog * M ^ e) := by
      intro p hp
      cases p with
      | dataTerm iota tmpl =>
        match substTerm_encSize_le D kBs tmpl, substTerm_runs D hprog kBs tmpl with
        | Exists.intro kRes hkRes, Exists.intro C28 h28 =>
          apply exists2_intro_flip 4; intro B U M args bs conf hU hUM hBC hBK hBuckSz _ hargs hbs hconf hpb
          let P := retScale prog; let X := P * M
          have hM : 1 <= M := Nat.le_trans hU hUM; have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
          have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hM)
          have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
          have hnilM : Val.nil.size <= 1 * M := by rw [Nat.one_mul]; exact hM
          have htwoX : (encNat 2).size <= 5 * X := by rw [encNat_size]; exact const_le_mul_of_pos hX
          have hsIdM := val_size_le_self_M (encNat (sortId D iota)) hM; have hsIdX := lift_X prog hsIdM
          have htmplX := val_size_le_self_X prog (encTerm D tmpl) hM
          have hpay := pair_size_le_X hsIdX htmplX hX; have hplanX := pair_size_le_X hnil hpay hX
          have hargsX := le_one_X prog hargs; have hbsX := lift_X prog hbs
          have habV := pair_size_le_X hargsX hbsX hX
          have hconfX := le_one_X prog hconf; have hbcX := le_one_X prog hBC; have hbkX := le_one_X prog hBK
          have hstat := pair_size_le_X hbcX hbkX hX; have henvP := pair_size_le_X hconfX hstat hX
          have hctx := pair_size_le_X habV henvP hX; have hp0 := pair_size_le_X hplanX hctx hX
          have he0 := envSize_single_le hp0; have he1 := envSize_cons_le hplanX (envSize_cons_le hctx he0)
          have he2 := envSize_cons_le habV (envSize_cons_le henvP he1)
          have he3 := envSize_cons_le hargsX (envSize_cons_le hbsX he2)
          have he4 := envSize_cons_le hnil (envSize_cons_le hpay he3)
          have he5 := envSize_cons_le hsIdX (envSize_cons_le htmplX he4)
          have he6 := envSize_cons_le hconfX (envSize_cons_le hstat he5)
          have he7 := envSize_cons_le hbcX (envSize_cons_le hbkX he6)
          have hsubM := hkRes bs M hM hbs; have hsubX := lift_X prog hsubM
          have hbuckX := le_one_X prog (hBuckSz iota)
          have hc28 := FRuns.callX hprog.h28 (FRuns.pairX (FRuns.varX 9 rfl he7) (FRuns.varX 5 rfl he7) hX)
            (h28 bs M hM hbs) (pair_size_le_X htmplX hbsX hX) hR
          have hc7 := FRuns.callX hprog.hlib.h7
            (FRuns.pairX (FRuns.pairX (FRuns.nilX hX) (FRuns.varX 1 rfl he7) hX) (FRuns.varX 4 rfl he7) hX)
            (listLookupDef_runs_M hprog.hlib (c2 := 1) (c3 := 1) hsIdM (by rw [Nat.one_mul]; exact hBK) hnilM)
            (pair_size_le_X hsIdX (pair_size_le_X hbkX hnil hX) hX) hR
          rw [valLookupDef_encBuckets] at hc7
          have hc5 := FRuns.callX hprog.hlib.h5 (FRuns.pairX hc7 hc28 hX)
            (listIdxOf_runs_M hprog.hlib (c2 := 1) hsubM (by rw [Nat.one_mul]; exact hBuckSz iota))
            (pair_size_le_X hsubX hbuckX hX) hR
          rw [valIdxOf_encList (encTerm_inj D)] at hc5
          have hopt := FRuns.matchOptX (d := 3) (vN := encNat 0) (vS := fun j => encNat (2 ^ j)) hc5
            (fun _ => FRuns.nilX hX)
            (fun j hsome => by
              have hjLt := (idxOf?_some_inv hsome).1
              have hjM : j <= 1 * M := by
                rw [Nat.one_mul]
                exact Nat.le_trans (Nat.le_of_lt hjLt)
                  (Nat.le_trans (Nat.le_of_succ_le (encList_len_succ_le_size (encTerm D) _)) (hBuckSz iota))
              have h2jM : 2 ^ j <= 1 * M := by
                rw [Nat.one_mul]
                exact Nat.le_trans (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_of_lt hjLt)) (Nat.le_trans hpb hUM)
              have hjX : (encNat j).size <= 3 * X := lift_X prog (encNat_size_le_kM hM hjM)
              have he8 := envSize_cons_le hnil (envSize_cons_le hjX he7)
              exact And.intro hjX (FRuns.callX hprog.hlib.h11
                (FRuns.pairX (FRuns.varX 1 rfl he8) (FRuns.valConstX htwoX) hX)
                (natPow_runs_M hprog.hlib (cb := 2) (ce := 1) (cp := 1) hM h2jM (const_le_mul_of_pos hM) hjM)
                (pair_size_le_X htwoX hjX hX) hR)) hX
          have hresEq : optVal (encNat 0) (fun j => encNat (2 ^ j))
              (idxOf? (tmpl.subst (substOfPairs bs)) (baseBucket B iota)) =
              encNat (semSingleton B iota (tmpl.subst (substOfPairs bs))) := by
            rw [semSingleton_eq_pow_idxOf]
            cases idxOf? (tmpl.subst (substOfPairs bs)) (baseBucket B iota) <;> rfl
          rw [hresEq] at hopt
          refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 1 rfl he1)
            (FRuns.matchPairX (FRuns.varX 0 rfl he2) (FRuns.matchPairX (FRuns.varX 4 rfl he3)
              (FRuns.matchNilX (FRuns.varX 0 rfl he4) (FRuns.matchPairX (FRuns.varX 1 rfl he4)
                (FRuns.matchPairX (FRuns.varX 7 rfl he5) (FRuns.matchPairX (FRuns.varX 1 rfl he6)
                  hopt hstat) henvP) hpay) hX) hplanX) habV) hctx) hp0).mono ?_
          simp only [Nat.zero_add, Nat.add_zero, <- Nat.add_assoc]
          exact poly_add4_lin hM (by decide : 1 <= 4)
            (poly_bump hM (by decide : 3 <= 4) (Nat.le_refl _))
            (poly_bump hM (by decide : 3 <= 4) (Nat.le_refl _))
            (poly_bump hM (by decide : 3 <= 4) (Nat.le_refl _)) (Nat.le_refl _)
      | varApp idx ty ps =>
        have hpsLe : NFPlan.listSize ps <= n := by
          rw [NFPlan.size, Nat.add_comm] at hp; exact Nat.le_of_succ_le_succ hp
        match ih.2 ps hpsLe, applyList_runs D hprog (4 * ps.length + 1) ty with
        | Exists.intro C34 (Exists.intro e34 h34), Exists.intro C29 h29 =>
          let eTot := Nat.max 4 e34
          have h4t : 4 <= eTot := Nat.le_max_left 4 e34
          have h34t : e34 <= eTot := Nat.le_max_right 4 e34
          have h1t : 1 <= eTot := Nat.le_trans (by decide : 1 <= 4) h4t
          apply exists2_intro_flip eTot; intro B U M args bs conf hU hUM hBC hBK hBuckSz hSymId hargs hbs hconf hpb
          let P := retScale prog; let X := P * M
          have hM : 1 <= M := Nat.le_trans hU hUM; have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
          have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hM)
          have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
          have hnilM : Val.nil.size <= 1 * M := by rw [Nat.one_mul]; exact hM
          have htag : (Val.pair .nil .nil).size <= 3 * X := const_le_mul_of_pos hX
          have hidxM := val_size_le_self_M (encNat idx) hM; have hidxX := lift_X prog hidxM
          have htyX := val_size_le_self_X prog (encSType D ty) hM
          have hpsX := val_size_le_self_X prog (encNFPlanList D ps) hM
          have htyps := pair_size_le_X htyX hpsX hX; have hpay := pair_size_le_X hidxX htyps hX
          have hplanX := pair_size_le_X htag hpay hX
          have hargsX := le_one_X prog hargs; have hbsX := lift_X prog hbs
          have habV := pair_size_le_X hargsX hbsX hX
          have hconfX := le_one_X prog hconf; have hbcX := le_one_X prog hBC; have hbkX := le_one_X prog hBK
          have hstat := pair_size_le_X hbcX hbkX hX; have henvP := pair_size_le_X hconfX hstat hX
          have hctx := pair_size_le_X habV henvP hX; have hp0 := pair_size_le_X hplanX hctx hX
          have he0 := envSize_single_le hp0; have he1 := envSize_cons_le hplanX (envSize_cons_le hctx he0)
          have he2 := envSize_cons_le habV (envSize_cons_le henvP he1)
          have he3 := envSize_cons_le hargsX (envSize_cons_le hbsX he2)
          have he4 := envSize_cons_le htag (envSize_cons_le hpay he3)
          have he5 := envSize_cons_le hnil (envSize_cons_le hnil he4)
          have he6 := envSize_cons_le hidxX (envSize_cons_le htyps he5)
          have he7 := envSize_cons_le htyX (envSize_cons_le hpsX he6)
          have he8 := envSize_cons_le hconfX (envSize_cons_le hstat he7)
          have he9 := envSize_cons_le hbcX (envSize_cons_le hbkX he8)
          have hargsAll := mem_le_of_encList_encNat_size_le hargs
          have hfM : args.getD idx 0 <= M := list_getD_le_M hargsAll idx
          have hfX : (encNat (args.getD idx 0)).size <= 3 * X :=
            lift_X prog (encNat_size_le_kM hM (by rw [Nat.one_mul]; exact hfM))
          have hxsM := evalNFPlanList_size_le B (fun g a u => memBool (g, (a, u)) conf) hU hUM hargsAll bs ps hpb.2
          have hc6 := FRuns.callX hprog.hlib.h6
            (FRuns.pairX (FRuns.pairX (FRuns.nilX hX) (FRuns.varX 6 rfl he9) hX) (FRuns.varX 12 rfl he9) hX)
            (listNthDef_runs_M hprog.hlib (c1 := 1) (c3 := 1) (by rw [Nat.one_mul]; exact hargs) hidxM hnilM)
            (pair_size_le_X hargsX (pair_size_le_X hidxX hnil hX) hX) hR
          rw [show valNthDef .nil (encList encNat args) idx = encNat (args.getD idx 0) from
            valNthDef_encList encNat 0 args idx] at hc6
          have hc34 := FRuns.callX hprog.h34 (FRuns.pairX (FRuns.varX 17 rfl he9) (FRuns.varX 5 rfl he9) hX)
            (h34 B U M args bs conf hU hUM hBC hBK hBuckSz hSymId hargs hbs hconf hpb.2)
            (pair_size_le_X hpsX hctx hX) hR
          have hc29 := FRuns.callX hprog.h29
            (FRuns.pairX (FRuns.pairX (FRuns.pairX (FRuns.varX 0 rfl he9) hc34 hX) hc6 hX) (FRuns.varX 4 rfl he9) hX)
            (h29 B U M (args.getD idx 0) (evalNFPlanList B (fun g a u => memBool (g, (a, u)) conf) args bs ps)
              hU hUM hBC hpb.1 hfM hxsM)
            (pair_size_le_X htyX (pair_size_le_X hfX (pair_size_le_X (lift_X prog hxsM) hbcX hX) hX) hX) hR
          refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 1 rfl he1)
            (FRuns.matchPairX (FRuns.varX 0 rfl he2) (FRuns.matchPairX (FRuns.varX 4 rfl he3)
              (FRuns.matchPairX (FRuns.varX 0 rfl he4) (FRuns.matchNilX (FRuns.varX 1 rfl he5)
                (FRuns.matchPairX (FRuns.varX 3 rfl he5) (FRuns.matchPairX (FRuns.varX 1 rfl he6)
                  (FRuns.matchPairX (FRuns.varX 11 rfl he7) (FRuns.matchPairX (FRuns.varX 1 rfl he8)
                    hc29 hstat) henvP) htyps) hpay) hX) htag) hplanX) habV) hctx) hp0).mono ?_
          simp only [Nat.zero_add, Nat.add_zero, <- Nat.add_assoc]
          exact poly_add3_lin hM h1t (poly_bump hM h34t (Nat.le_refl _))
            (poly_bump hM (Nat.le_trans (by decide : 2 <= 4) h4t) (Nat.le_refl _)) (poly_bump hM h4t (Nat.le_refl _))
      | defApp f remTy ps =>
        have hpsLe : NFPlan.listSize ps <= n := by
          rw [NFPlan.size, Nat.add_comm] at hp; exact Nat.le_of_succ_le_succ hp
        match ih.2 ps hpsLe, packCurry_runs D hprog remTy (4 * ps.length + 1) with
        | Exists.intro C34 (Exists.intro e34 h34), Exists.intro C31 (Exists.intro e31 h31) =>
          let eTot := Nat.max (Nat.max e34 e31) 1
          have h34t : e34 <= eTot := Nat.le_trans (Nat.le_max_left e34 e31) (Nat.le_max_left _ 1)
          have h31t : e31 <= eTot := Nat.le_trans (Nat.le_max_right e34 e31) (Nat.le_max_left _ 1)
          have h1t : 1 <= eTot := Nat.le_max_right _ 1
          apply exists2_intro_flip eTot; intro B U M args bs conf hU hUM hBC hBK hBuckSz hSymId hargs hbs hconf hpb
          let P := retScale prog; let X := P * M
          have hM : 1 <= M := Nat.le_trans hU hUM; have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
          have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hM)
          have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
          have htag2 : (Val.pair .nil .nil).size <= 3 * X := const_le_mul_of_pos hX
          have htag := pair_size_le_X hnil htag2 hX
          have hfX := le_one_X prog (hSymId f)
          have hrtyX := val_size_le_self_X prog (encSType D remTy) hM
          have hpsX := val_size_le_self_X prog (encNFPlanList D ps) hM
          have hrtyps := pair_size_le_X hrtyX hpsX hX; have hpay := pair_size_le_X hfX hrtyps hX
          have hplanX := pair_size_le_X htag hpay hX
          have hargsX := le_one_X prog hargs; have hbsX := lift_X prog hbs
          have habV := pair_size_le_X hargsX hbsX hX
          have henvP := pair_size_le_X (le_one_X prog hconf)
            (pair_size_le_X (le_one_X prog hBC) (le_one_X prog hBK) hX) hX
          have hctx := pair_size_le_X habV henvP hX; have hp0 := pair_size_le_X hplanX hctx hX
          have he0 := envSize_single_le hp0; have he1 := envSize_cons_le hplanX (envSize_cons_le hctx he0)
          have he2 := envSize_cons_le habV (envSize_cons_le henvP he1)
          have he3 := envSize_cons_le hargsX (envSize_cons_le hbsX he2)
          have he4 := envSize_cons_le htag (envSize_cons_le hpay he3)
          have he5 := envSize_cons_le hnil (envSize_cons_le htag2 he4)
          have he6 := envSize_cons_le hnil (envSize_cons_le hnil he5)
          have he7 := envSize_cons_le hfX (envSize_cons_le hrtyps he6)
          have he8 := envSize_cons_le hrtyX (envSize_cons_le hpsX he7)
          have hxsM := evalNFPlanList_size_le B (fun g a u => memBool (g, (a, u)) conf) hU hUM
            (mem_le_of_encList_encNat_size_le hargs) bs ps hpb.2
          have hc34 := FRuns.callX hprog.h34 (FRuns.pairX (FRuns.varX 15 rfl he8) (FRuns.varX 1 rfl he8) hX)
            (h34 B U M args bs conf hU hUM hBC hBK hBuckSz hSymId hargs hbs hconf hpb.2)
            (pair_size_le_X hpsX hctx hX) hR
          have hc31 := FRuns.callX hprog.h31
            (FRuns.pairX (FRuns.pairX (FRuns.pairX (FRuns.varX 13 rfl he8) (FRuns.varX 0 rfl he8) hX) hc34 hX)
              (FRuns.varX 2 rfl he8) hX)
            (h31 B U M f (evalNFPlanList B (fun g a u => memBool (g, (a, u)) conf) args bs ps) conf
              hU hUM hBC hBK hBuckSz (hSymId f) hxsM hconf hpb.1)
            (pair_size_le_X hfX (pair_size_le_X (lift_X prog hxsM) (pair_size_le_X hrtyX henvP hX) hX) hX) hR
          refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 1 rfl he1)
            (FRuns.matchPairX (FRuns.varX 0 rfl he2) (FRuns.matchPairX (FRuns.varX 4 rfl he3)
              (FRuns.matchPairX (FRuns.varX 0 rfl he4) (FRuns.matchPairX (FRuns.varX 1 rfl he5)
                (FRuns.matchPairX (FRuns.varX 5 rfl he6) (FRuns.matchPairX (FRuns.varX 1 rfl he7)
                  hc31 hrtyps) hpay) htag2) htag) hplanX) habV) hctx) hp0).mono ?_
          simp only [Nat.zero_add, Nat.add_zero, <- Nat.add_assoc]
          exact poly_add2_lin hM h1t (poly_bump hM h34t (Nat.le_refl _)) (poly_bump hM h31t (Nat.le_refl _))
    refine And.intro hPlan (fun ps => ?_)
    induction ps with
    | nil =>
      intro _
      apply exists2_intro_flip 1; intro B U M args bs conf hU hUM hBC hBK _ _ hargs hbs hconf _
      let P := retScale prog; let X := P * M
      have hM : 1 <= M := Nat.le_trans hU hUM; have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
      have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
      have hctx := pair_size_le_X (pair_size_le_X (le_one_X prog hargs) (lift_X prog hbs) hX)
        (pair_size_le_X (le_one_X prog hconf) (pair_size_le_X (le_one_X prog hBC) (le_one_X prog hBK) hX) hX) hX
      have hp0 := pair_size_le_X hnil hctx hX
      have he0 := envSize_single_le hp0; have he1 := envSize_cons_le hnil (envSize_cons_le hctx he0)
      refine (FRuns.matchPairX (FRuns.varX 0 rfl he0)
        (FRuns.matchNilX (FRuns.varX 0 rfl he1) (FRuns.nilX hX) hX) hp0).mono ?_
      simp only [Nat.zero_add]; exact poly_lin hM (Nat.le_refl 1)
    | cons p rest ihList =>
      intro hpsLe
      match hPlan p (Nat.le_trans (Nat.le_add_right _ _) hpsLe), ihList (Nat.le_trans (Nat.le_add_left _ _) hpsLe) with
      | Exists.intro Cp (Exists.intro ep fp), Exists.intro Cr (Exists.intro er fr) =>
        let eTot := Nat.max (Nat.max ep er) 1
        have hep : ep <= eTot := Nat.le_trans (Nat.le_max_left ep er) (Nat.le_max_left _ 1)
        have her : er <= eTot := Nat.le_trans (Nat.le_max_right ep er) (Nat.le_max_left _ 1)
        have h1t : 1 <= eTot := Nat.le_max_right _ 1
        apply exists2_intro_flip eTot; intro B U M args bs conf hU hUM hBC hBK hBuckSz hSymId hargs hbs hconf hpb
        let P := retScale prog; let X := P * M
        have hM : 1 <= M := Nat.le_trans hU hUM; have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
        have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hM)
        have hpV := val_size_le_self_X prog (encNFPlan D p) hM
        have hrestV := val_size_le_self_X prog (encNFPlanList D rest) hM
        have hlV := pair_size_le_X hpV hrestV hX
        have hctx := pair_size_le_X (pair_size_le_X (le_one_X prog hargs) (lift_X prog hbs) hX)
          (pair_size_le_X (le_one_X prog hconf) (pair_size_le_X (le_one_X prog hBC) (le_one_X prog hBK) hX) hX) hX
        have hp0 := pair_size_le_X hlV hctx hX
        have he0 := envSize_single_le hp0; have he1 := envSize_cons_le hlV (envSize_cons_le hctx he0)
        have he2 := envSize_cons_le hpV (envSize_cons_le hrestV he1)
        have hc33 := FRuns.callX hprog.h33 (FRuns.pairX (FRuns.varX 3 rfl he2) (FRuns.varX 0 rfl he2) hX)
          (fp B U M args bs conf hU hUM hBC hBK hBuckSz hSymId hargs hbs hconf hpb.1) (pair_size_le_X hpV hctx hX) hR
        have hc34 := FRuns.callX hprog.h34 (FRuns.pairX (FRuns.varX 3 rfl he2) (FRuns.varX 1 rfl he2) hX)
          (fr B U M args bs conf hU hUM hBC hBK hBuckSz hSymId hargs hbs hconf hpb.2) (pair_size_le_X hrestV hctx hX) hR
        refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 0 rfl he1)
          (FRuns.pairX hc34 hc33 hX) hlV) hp0).mono ?_
        simp only [Nat.zero_add, Nat.add_zero, <- Nat.add_assoc]
        exact poly_add2_lin hM h1t (poly_bump hM her (Nat.le_refl _)) (poly_bump hM hep (Nat.le_refl _))

/-- Correctness and polynomial cost bound for `bodyEvalPlan` (`prog[33]`). -/
theorem evalPlan_runs (D : DeciderATRS) {prog : List FExpr} (hprog : HasAlgProg D prog)
    (kBs : Nat) (p : NFPlan D.sig) :
    Exists fun C => Exists fun e => forall (B : List (Term D.sig)) (U M : Nat)
      (args : List Nat) (bs : List (Prod (Var D.sig) (Term D.sig)))
      (conf : List (Prod D.sig.Sym (Prod (List Nat) (Term D.sig)))),
      1 <= U -> U <= M ->
      (encBaseCards D B).size <= M -> (encBuckets D B).size <= M ->
      (forall s, (encList (encTerm D) (baseBucket B s)).size <= M) ->
      (forall g, (encNat (symId D g)).size <= M) ->
      (encList encNat args).size <= M -> (encBindings D bs).size <= kBs * M ->
      (encList (encStmtKey D) conf).size <= M -> PlanWellBounded B U p ->
      FRuns prog [.pair (encNFPlan D p) (.pair (.pair (encList encNat args) (encBindings D bs))
        (.pair (encList (encStmtKey D) conf) (.pair (encBaseCards D B) (encBuckets D B))))]
        bodyEvalPlan
        (encNat (evalNFPlan B (fun g a u => memBool (g, (a, u)) conf) args bs p))
        (C * retScale prog * M ^ e) :=
  (evalPlan_runs_aux D hprog kBs p.size).1 p (Nat.le_refl _)


end PNP.KopS17
