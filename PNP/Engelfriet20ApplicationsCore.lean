/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Engelfriet20PushdownBETCore

/-!
# Applications, Iterated Pushdowns, AFL Enrichment, and Witnesses (`Engelfriet20ApplicationsCore`)

Self-contained zero-Mathlib formalization of Examples 2.4 & 3.4, Corollary 7.6, Section 3.2
identity/reset enrichment and AFL closures, Section 7.2 automatic-representable storage types,
Section 8 relation closures and emptiness, and concrete non-vacuity witnesses for Joost Engelfriet
and Heiko Vogler, *"A Buechi-Elgot-Trakhtenbrot theorem for automata with MSO graph storage"*,
*DMTCS* Vol. 22:4 #3 (Aug 2020), `doi:10.23638/DMTCS-22-4-3` / `arXiv:1905.00559v4`.

## Contents
1. `Triv` storage (Examples 2.4 & 3.4): `trivStorage`, `trivMSOStorage`, `trivStorage_iso`,
   `triv_hasIdentity`, `triv_hasReset`, `ex2_4_triv_rec_iff_reg`.
2. Iterated pushdown hierarchy `P_n` (Corollary 7.6): `iterPushdown`, `iterPushdownMSO`,
   `iterPushdown_iso`, `cor7_6_iterated_pushdown_expressible`, `cor7_6_iterated_pushdown_bet`.
3. Partitioned identity & Section 3.2 enrichment (`obs3_2_disjointify`): `HasPartitionedIdentity`,
   `idResetStorage`, `idResetStorage_expressible`, `idResetStorage_full_afl_and_bet`.
4. Section 7.2 `IsAutomaticRepresentable` and Section 8 closures (`msoExpressibleRel_{inv,union,inter}`,
   `sec8_emptiness_iff_gl_emptiness`).
5. Concrete non-vacuity witnesses (`trivMSOStorage`, `P_1`, `P_2`, `boolFlipAuto`, `conv2`,
   `ValidBehGraph`, `SAutAccepts`, `BarPushdownDecomp`).
-/

set_option autoImplicit false

namespace PNP.Engelfriet20

universe u v u1 v1 u2 v2 u3 v3

/-- Universe-polymorphic composition of storage isomorphisms. -/
def storageIsoTrans {C1 : Type u1} {T1 : Type v1} {C2 : Type u2} {T2 : Type v2}
    {C3 : Type u3} {T3 : Type v3}
    {S1 : StorageType C1 T1} {S2 : StorageType C2 T2} {S3 : StorageType C3 T3}
    (i12 : StorageIso S1 S2) (i23 : StorageIso S2 S3) : StorageIso S1 S3 where
  eCfg := {
    toFun := fun c => i23.eCfg.toFun (i12.eCfg.toFun c)
    invFun := fun c => i12.eCfg.invFun (i23.eCfg.invFun c)
    left_inv := fun c => by rw [i23.eCfg.left_inv, i12.eCfg.left_inv]
    right_inv := fun c => by rw [i12.eCfg.right_inv, i23.eCfg.right_inv]
  }
  eTheta := {
    toFun := fun t => i23.eTheta.toFun (i12.eTheta.toFun t)
    invFun := fun t => i12.eTheta.invFun (i23.eTheta.invFun t)
    left_inv := fun t => by rw [i23.eTheta.left_inv, i12.eTheta.left_inv]
    right_inv := fun t => by rw [i12.eTheta.right_inv, i23.eTheta.right_inv]
  }
  map_init := by dsimp only; rw [i12.map_init, i23.map_init]
  map_m := fun t c1 c2 => (i12.map_m t c1 c2).trans
    (i23.map_m (i12.eTheta.toFun t) (i12.eCfg.toFun c1) (i12.eCfg.toFun c2))

/-! ## Section 1: Trivial Storage Type `Triv` (Examples 2.4 & 3.4) -/

/-- The trivial storage type `Triv = ({c}, c, {theta}, {(c, c)})` (Example 2.4). -/
def trivStorage : StorageType Unit Unit where c_in := (); m _ _ _ := True

/-- `trivStorage` has an identity instruction (`()`). -/
theorem triv_hasIdentity : HasIdentity trivStorage :=
  Exists.intro () (fun c1 c2 => by cases c1; cases c2; exact Iff.intro (fun _ => rfl) (fun _ => True.intro))

/-- `trivStorage` has a reset instruction (`()`). -/
theorem triv_hasReset : HasReset trivStorage :=
  Exists.intro () (And.intro (fun _ => True.intro) (fun _ c' _ => by cases c'; rfl))

/-- Singleton one-node graph over `({*}, empty)` for `TRIV` (Example 3.4). -/
def trivGIn : FinGraph Unit Empty where
  V := Unit
  finV := { elems := [()], nodup := by decide, complete := fun u => by cases u; decide, nonempty_witness := () }
  edge _ c _ := nomatch c
  loopless _ c := nomatch c
  label _ := ()

/-- Canonical two-node pair graph over `({*}, empty (+) {nu})` for `TRIV` (Example 3.4). -/
def trivPairGraph : FinGraph Unit (Sum Empty Unit) where
  V := Bool
  finV := { elems := [false, true], nodup := by decide, complete := fun b => by cases b <;> decide,
            nonempty_witness := false }
  edge u c v := match c with | Sum.inl e => nomatch e | Sum.inr () => u = false /\ v = true
  loopless u c h := match c with | Sum.inl e => nomatch e | Sum.inr () => by cases h.1; cases h.2
  label _ := ()
private theorem trivPairGraph_isPair : IsPairGraph trivPairGraph := by
  refine Exists.intro (fun b => b = false) (Exists.intro (fun b => b = true)
    (And.intro (Exists.intro false rfl) (And.intro (Exists.intro true rfl) (And.intro ?_ (fun _ _ => Iff.rfl)))))
  intro b; cases b
  . exact And.intro (Or.inl rfl) (fun h => Bool.noConfusion (h.1.symm.trans h.2))
  . exact And.intro (Or.inr rfl) (fun h => Bool.noConfusion (h.1.symm.trans h.2))
private theorem trivPairGraph_comp_iso (hp : IsPairGraph trivPairGraph) :
    Nonempty (GraphIso (pairComp1 hp) trivGIn) /\ Nonempty (GraphIso (pairComp2 hp) trivGIn) :=
  And.intro
    (Nonempty.intro {
      toFun := fun _ => ()
      invFun := fun _ => Subtype.mk false (Exists.intro true (And.intro rfl rfl))
      left_inv := fun u => by cases u with | mk b hb => cases hb with | intro _ hv => exact Subtype.ext hv.1.symm
      right_inv := fun u => by cases u; rfl
      map_edge := fun _ c _ => nomatch c
      map_label := fun _ => rfl })
    (Nonempty.intro {
      toFun := fun _ => ()
      invFun := fun _ => Subtype.mk true (Exists.intro false (And.intro rfl rfl))
      left_inv := fun u => by cases u with | mk b hb => cases hb with | intro _ hv => exact Subtype.ext hv.2.symm
      right_inv := fun u => by cases u; rfl
      map_edge := fun _ c _ => nomatch c
      map_label := fun _ => rfl })

/-- MSO graph storage type `TRIV` over `({*}, empty)` (Example 3.4). -/
noncomputable def trivMSOStorage : MSOStorageType Unit Empty where
  finSigma := inferInstance
  decSigma := inferInstance
  finGamma := inferInstance
  decGamma := inferInstance
  phi_c := isoFormula trivGIn
  phi_c_closed := isoFormula_closed trivGIn
  g_in := trivGIn
  g_in_valid := (evalClosed_isoFormula_iff trivGIn trivGIn).mpr (Nonempty.intro (GraphIso.refl trivGIn))
  Theta := Unit
  finTheta := inferInstance
  decTheta := inferInstance
  instFormula _ := isoFormula trivPairGraph
  inst_closed _ := isoFormula_closed trivPairGraph
  inst_valid _ h hev := by
    cases (evalClosed_isoFormula_iff trivPairGraph h).mp hev with | intro iso =>
    have hp : IsPairGraph h := by
      refine Exists.intro (fun u => iso.toFun u = false) (Exists.intro (fun v => iso.toFun v = true)
        (And.intro (Exists.intro (iso.invFun false) (iso.right_inv false))
          (And.intro (Exists.intro (iso.invFun true) (iso.right_inv true))
            (And.intro ?_ (fun u v => iso.map_edge u (Sum.inr ()) v)))))
      intro u; cases hbu : iso.toFun u
      . exact And.intro (Or.inl hbu) (fun hn => Bool.noConfusion (hbu.symm.trans hn.2))
      . exact And.intro (Or.inr hbu) (fun hn => Bool.noConfusion (hbu.symm.trans hn.1))
    have hiso1 : GraphIso (pairComp1 hp) trivGIn :=
      { toFun := fun _ => (),
        invFun := fun _ => Subtype.mk (iso.invFun false) (Exists.intro (iso.invFun true)
          ((iso.map_edge _ (Sum.inr ()) _).mpr (And.intro (iso.right_inv false) (iso.right_inv true)))),
        left_inv := fun u => by cases u with | mk x hx => cases hx with | intro y hy =>
          have hfx : iso.toFun x = false := ((iso.map_edge x (Sum.inr ()) y).mp hy).1
          apply Subtype.ext; change iso.invFun false = x; rw [<- hfx, iso.left_inv x]
        right_inv := fun u => by cases u; rfl
        map_edge := fun _ c _ => nomatch c
        map_label := fun _ => rfl }
    have hiso2 : GraphIso (pairComp2 hp) trivGIn :=
      { toFun := fun _ => (),
        invFun := fun _ => Subtype.mk (iso.invFun true) (Exists.intro (iso.invFun false)
          ((iso.map_edge _ (Sum.inr ()) _).mpr (And.intro (iso.right_inv false) (iso.right_inv true)))),
        left_inv := fun u => by cases u with | mk x hx => cases hx with | intro y hy =>
          have hfx : iso.toFun x = true := ((iso.map_edge y (Sum.inr ()) x).mp hy).2
          apply Subtype.ext; change iso.invFun true = x; rw [<- hfx, iso.left_inv x]
        right_inv := fun u => by cases u; rfl
        map_edge := fun _ c _ => nomatch c
        map_label := fun _ => rfl }
    exact Exists.intro hp (And.intro
      ((evalClosed_isoFormula_iff trivGIn (pairComp1 hp)).mpr (Nonempty.intro hiso1))
      ((evalClosed_isoFormula_iff trivGIn (pairComp2 hp)).mpr (Nonempty.intro hiso2)))
  inst_exclusive t1 t2 _ hne := by cases t1; cases t2; exact False.elim (bne_iff_ne.mp hne rfl)

/-- Storage isomorphism between `trivStorage` and `trivMSOStorage.toStorageType` (Example 3.4). -/
noncomputable def trivStorage_iso : StorageIso trivStorage trivMSOStorage.toStorageType where
  eCfg := {
    toFun := fun _ => Subtype.mk (Quotient.mk _ trivGIn) trivMSOStorage.g_in_valid
    invFun := fun _ => ()
    left_inv := fun u => by cases u; rfl
    right_inv := fun c => by
      cases c with | mk G hG =>
      apply Subtype.ext
      induction G using Quotient.ind with
      | _ g =>
          cases (evalClosed_isoFormula_iff trivGIn g).mp hG with | intro iso =>
          exact Quotient.sound (s := graphIsoSetoid Unit Empty) (Nonempty.intro iso.symm)
  }
  eTheta := { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  map_init := rfl
  map_m := fun t c1 c2 => by
    cases t; cases c1; cases c2
    have hc := trivPairGraph_comp_iso trivPairGraph_isPair
    exact Iff.intro
      (fun _ => Exists.intro trivPairGraph (And.intro
        ((evalClosed_isoFormula_iff trivPairGraph trivPairGraph).mpr (Nonempty.intro (GraphIso.refl _)))
        (Exists.intro trivPairGraph_isPair (And.intro
          (Quotient.sound (s := graphIsoSetoid Unit Empty) hc.1)
          (Quotient.sound (s := graphIsoSetoid Unit Empty) hc.2)))))
      (fun _ => True.intro)
private inductive TrivEpsReach {A Q : Type} (aut : SAutomaton Unit A Q) : Q -> Q -> Prop where
  | refl : forall q, TrivEpsReach aut q q
  | step : forall q1 q2 q3, aut.trans q1 none () q2 -> TrivEpsReach aut q2 q3 -> TrivEpsReach aut q1 q3
private theorem trivEpsReach_to_steps {A Q : Type} (aut : SAutomaton Unit A Q) {q1 q2 : Q}
    (h : TrivEpsReach aut q1 q2) :
    exists tr : List (Prod (Option A) Unit), muE (tr.map Prod.fst) = [] /\
      SAutSteps trivStorage aut q1 () tr q2 () := by
  induction h with
  | refl _ => exact Exists.intro [] (And.intro rfl (And.intro rfl rfl))
  | step _ b _ htr _ ih =>
      cases ih with | intro tr htr' =>
      exact Exists.intro ((none, ()) :: tr)
        (And.intro htr'.1 (Exists.intro b (Exists.intro () (And.intro htr (And.intro True.intro htr'.2)))))
private def trivElimEpsNFA {A Q : Type} (aut : SAutomaton Unit A Q) : FinNFA A Q where
  init q := aut.init q
  accept q := exists qF, TrivEpsReach aut q qF /\ aut.accept qF
  trans q a q' := exists q1, TrivEpsReach aut q q1 /\ aut.trans q1 (some a) () q'
private theorem triv_steps_to_nfaPath {A Q : Type} (aut : SAutomaton Unit A Q) :
    forall (tr : List (Prod (Option A) Unit)) (q qF : Q),
      SAutSteps trivStorage aut q () tr qF () ->
      exists qMid : Q, NFAPath (trivElimEpsNFA aut) q (muE (tr.map Prod.fst)) qMid /\
        TrivEpsReach aut qMid qF
  | [], _, qF, h => by rw [h.1]; exact Exists.intro qF (And.intro rfl (TrivEpsReach.refl qF))
  | (none, ()) :: rest, q, qF, h => by
      cases h with | intro q1 h1 => cases h1 with | intro c1 h2 =>
      cases c1
      cases triv_steps_to_nfaPath aut rest q1 qF h2.2.2 with | intro qMid hm =>
      have hmu : muE (((none, ()) :: rest).map Prod.fst) = muE (rest.map Prod.fst) := rfl
      rw [hmu]
      cases hw : muE (rest.map Prod.fst) with
      | nil =>
          rw [hw] at hm; have hq : q1 = qMid := hm.1; subst hq
          exact Exists.intro q (And.intro rfl (TrivEpsReach.step q q1 qF h2.1 hm.2))
      | cons _ _ =>
          rw [hw] at hm; cases hm.1 with | intro q2 hq2 => cases hq2.1 with | intro q3 hq3 =>
          exact Exists.intro qMid (And.intro (Exists.intro q2 (And.intro
            (Exists.intro q3 (And.intro (TrivEpsReach.step q q1 q3 h2.1 hq3.1) hq3.2)) hq2.2)) hm.2)
  | (some _, ()) :: rest, q, qF, h => by
      cases h with | intro q1 h1 => cases h1 with | intro c1 h2 =>
      cases c1
      cases triv_steps_to_nfaPath aut rest q1 qF h2.2.2 with | intro qMid hm =>
      exact Exists.intro qMid (And.intro
        (Exists.intro q1 (And.intro (Exists.intro q (And.intro (TrivEpsReach.refl q) h2.1)) hm.1)) hm.2)
private theorem triv_sAutSteps_append {A Q : Type} (aut : SAutomaton Unit A Q) :
    forall (t1 t2 : List (Prod (Option A) Unit)) (q0 q1 q2 : Q),
      SAutSteps trivStorage aut q0 () t1 q1 () -> SAutSteps trivStorage aut q1 () t2 q2 () ->
      SAutSteps trivStorage aut q0 () (t1 ++ t2) q2 ()
  | [], _, _, _, _, h1, h2 => by rw [h1.1]; exact h2
  | (_, _) :: rest, t2, _, q1, q2, h1, h2 => by
      cases h1 with | intro qm h1 => cases h1 with | intro cm hm =>
      cases cm
      exact Exists.intro qm (Exists.intro ()
        (And.intro hm.1 (And.intro hm.2.1 (triv_sAutSteps_append aut rest t2 qm q1 q2 hm.2.2 h2))))
private theorem triv_muE_append {A : Type} :
    forall (xs ys : List (Option A)), muE (xs ++ ys) = muE xs ++ muE ys
  | [], _ => rfl
  | none :: xs, ys => triv_muE_append xs ys
  | some a :: xs, ys => congrArg (List.cons a) (triv_muE_append xs ys)
private theorem triv_nfaPath_to_steps {A Q : Type} (aut : SAutomaton Unit A Q) :
    forall (w : List A) (q q' : Q), NFAPath (trivElimEpsNFA aut) q w q' ->
      exists tr : List (Prod (Option A) Unit), muE (tr.map Prod.fst) = w /\
        SAutSteps trivStorage aut q () tr q' ()
  | [], _, _, h => by rw [h]; exact Exists.intro [] (And.intro rfl (And.intro rfl rfl))
  | a :: w', q, q', h => by
      cases h with | intro q2 hq2 => cases hq2.1 with | intro q1 hq1 =>
      cases trivEpsReach_to_steps aut hq1.1 with | intro trEps hte =>
      cases triv_nfaPath_to_steps aut w' q2 q' hq2.2 with | intro trRest htr =>
      refine Exists.intro (trEps ++ ((some a, ()) :: trRest)) (And.intro ?_ ?_)
      . rw [List.map_append, triv_muE_append, hte.1, List.nil_append]; exact congrArg (List.cons a) htr.1
      . exact triv_sAutSteps_append aut trEps ((some a, ()) :: trRest) q q1 q' hte.2
          (Exists.intro q2 (Exists.intro () (And.intro hq1.2 (And.intro True.intro htr.2))))

/-- Example 2.4: `Triv`-recognizable languages are precisely the regular languages (`Triv-REC = REG`). -/
theorem ex2_4_triv_rec_iff_reg {A : Type} (L : List A -> Prop) :
    SRecognizable trivStorage L <-> RegLang A L := by
  constructor
  . intro hrec
    cases hrec with | intro Q hQ => cases hQ with | intro hfq hQ => cases hQ with | intro hdq hQ =>
    cases hQ with | intro aut hL =>
    refine Exists.intro Q (Exists.intro hfq (Exists.intro hdq (Exists.intro (trivElimEpsNFA aut) (fun w => ?_))))
    rw [hL w]; constructor
    . intro ha; cases ha with | intro q0 h0 => cases h0 with | intro qF h1 =>
      cases h1 with | intro cF h2 => cases h2 with | intro tr ht =>
      cases cF
      cases triv_steps_to_nfaPath aut tr q0 qF ht.2.2.2 with | intro qMid hm =>
      rw [ht.2.2.1] at hm
      exact Exists.intro q0 (Exists.intro qMid
        (And.intro ht.1 (And.intro (Exists.intro qF (And.intro hm.2 ht.2.1)) hm.1)))
    . intro ha; cases ha with | intro q0 h0 => cases h0 with | intro qMid h1 =>
      cases h1.2.1 with | intro qF hqf =>
      cases triv_nfaPath_to_steps aut w q0 qMid h1.2.2 with | intro tr1 ht1 =>
      cases trivEpsReach_to_steps aut hqf.1 with | intro tr2 ht2 =>
      exact Exists.intro q0 (Exists.intro qF (Exists.intro () (Exists.intro (tr1 ++ tr2)
        (And.intro h1.1 (And.intro hqf.2 (And.intro
          (by rw [List.map_append, triv_muE_append, ht1.1, ht2.1, List.append_nil])
          (triv_sAutSteps_append aut tr1 tr2 q0 qMid qF ht1.2 ht2.2)))))))
  . intro hreg
    cases hreg with | intro Q hQ => cases hQ with | intro hfq hQ => cases hQ with | intro hdq hQ =>
    cases hQ with | intro nfa hnfa =>
    let aut : SAutomaton Unit A Q := {
      init := nfa.init, accept := nfa.accept,
      trans := fun q al _ q' => match al with | none => False | some a => nfa.trans q a q' }
    refine Exists.intro Q (Exists.intro hfq (Exists.intro hdq (Exists.intro aut (fun w => ?_))))
    rw [hnfa w]; constructor
    . intro ha; cases ha with | intro q0 h0 => cases h0 with | intro qF h1 =>
      have hlift : forall (u : List A) (q1 q2 : Q), NFAPath nfa q1 u q2 ->
          SAutSteps trivStorage aut q1 () (u.map (fun a => (some a, ()))) q2 () := by
        intro u; induction u with
        | nil => intro _ _ hp; exact And.intro hp rfl
        | cons _ _ ih => intro _ _ hp; cases hp with | intro qm hm =>
            exact Exists.intro qm (Exists.intro () (And.intro hm.1 (And.intro True.intro (ih _ _ hm.2))))
      have hmu : forall u : List A, muE ((u.map (fun a => (some a, ()))).map Prod.fst) = u := by
        intro u; induction u with | nil => rfl | cons a _ ih => exact congrArg (List.cons a) ih
      exact Exists.intro q0 (Exists.intro qF (Exists.intro () (Exists.intro (w.map (fun a => (some a, ())))
        (And.intro h1.1 (And.intro h1.2.1 (And.intro (hmu w) (hlift w q0 qF h1.2.2)))))))
    . intro ha; cases ha with | intro q0 h0 => cases h0 with | intro qF h1 =>
      cases h1 with | intro cF h2 => cases h2 with | intro tr ht =>
      cases cF
      have hdrop : forall (t : List (Prod (Option A) Unit)) (q1 q2 : Q),
          SAutSteps trivStorage aut q1 () t q2 () -> NFAPath nfa q1 (muE (t.map Prod.fst)) q2 := by
        intro t; induction t with
        | nil => intro _ _ hs; exact hs.1
        | cons p _ ih =>
            intro _ _ hs; cases p with | mk al u =>
            cases u
            cases hs with | intro qm hm => cases hm with | intro cm hm =>
            cases cm
            cases al with
            | none => exact False.elim hm.1
            | some _ => exact Exists.intro qm (And.intro hm.1 (ih _ _ hm.2.2))
      exact Exists.intro q0 (Exists.intro qF (And.intro ht.1 (And.intro ht.2.1
        (by rw [<- ht.2.2.1]; exact hdrop tr q0 qF ht.2.2.2))))

/-! ## Section 2: Iterated Pushdown Hierarchy `P_n` (Corollary 7.6) -/

/-- Configuration type of the `n`-iterated pushdown storage type `P_n` (Section 7.3). -/
def iterPushdownCfg : Nat -> Type
  | 0 => Unit | n + 1 => List (Prod PushdownSym (iterPushdownCfg n))

/-- Instruction alphabet of the `n`-iterated pushdown storage type `P_n` (Section 7.3). -/
def iterPushdownInst : Nat -> Type
  | 0 => Unit | n + 1 => PushdownInst (iterPushdownInst n)

/-- `FinAlpha` instance for `iterPushdownInst n`. -/
instance instFinAlphaIterPushdownInst : (n : Nat) -> FinAlpha (iterPushdownInst n)
  | 0 => instFinAlphaUnit | n + 1 => @instFinAlphaPushdownInst (iterPushdownInst n) (instFinAlphaIterPushdownInst n)

/-- `DecidableEq` instance for `iterPushdownInst n`. -/
instance instDecEqIterPushdownInst : (n : Nat) -> DecidableEq (iterPushdownInst n)
  | 0 => fun a b => by cases a; cases b; exact isTrue rfl
  | n + 1 => @instDecEqPushdownInst (iterPushdownInst n) (instDecEqIterPushdownInst n)

/-- The `n`-iterated pushdown storage type `P_n` with `P_0 = Triv`, `P_{n+1} = P(P_n)` (Section 7.3). -/
def iterPushdown : (n : Nat) -> StorageType (iterPushdownCfg n) (iterPushdownInst n)
  | 0 => trivStorage | n + 1 => pushdownStorage (iterPushdown n)

/-- Edge-label alphabet of the MSO graph realization of `P_n`. -/
def iterPushdownGamma : Nat -> Type
  | 0 => Empty | n + 1 => GammaBar (iterPushdownGamma n)

/-- Canonical MSO graph storage type realizing `P_n` (`P_0 = TRIV`, `P_{n+1} = barP(P_n)`). -/
noncomputable def iterPushdownMSO : (n : Nat) -> MSOStorageType Unit (iterPushdownGamma n)
  | 0 => trivMSOStorage | n + 1 => barPushdownStorage (iterPushdownMSO n)

/-- Explicit storage isomorphism `StorageIso (iterPushdown n) (iterPushdownMSO n).toStorageType`. -/
noncomputable def iterPushdown_iso :
    (n : Nat) -> StorageIso (iterPushdown n) (iterPushdownMSO n).toStorageType
  | 0 => trivStorage_iso
  | n + 1 => StorageIso.trans (pushdownStorage_iso (iterPushdown_iso n))
      (barPushdownStorage_iso (iterPushdownMSO n))

/-- Corollary 7.6: for every `n : Nat`, the `n`-iterated pushdown storage type `P_n` is
MSO-expressible. -/
theorem cor7_6_iterated_pushdown_expressible (n : Nat) :
    IsMSOExpressibleStorage (iterPushdown n) :=
  Exists.intro Unit (Exists.intro (iterPushdownGamma n)
    (Exists.intro (iterPushdownMSO n) (Nonempty.intro (iterPushdown_iso n))))

/-- Corollary 7.6 BET consequence: for every `n : Nat` and alphabet `A`, a string language is
`P_n`-recognizable if and only if it is `MSOL(iterPushdownMSO n, A)`-definable. -/
theorem cor7_6_iterated_pushdown_bet (n : Nat) {A : Type} [FinAlpha A] [DecidableEq A]
    (L : List A -> Prop) :
    SRecognizable (iterPushdown n) L <-> MSODefinableString (iterPushdownMSO n) A L :=
  thm6_4_iso_storage_bet (iterPushdown n) (iterPushdownMSO n) (iterPushdown_iso n) L

/-! ## Section 3: Partitioned Identity, Section 3.2 Identity/Reset Enrichment, and AFL Closures -/

/-- A storage type `S` has a partitioned identity if a finite list of sub-identity instructions
jointly covers every configuration. -/
def HasPartitionedIdentity {Cfg : Type u} {Theta : Type v} (S : StorageType Cfg Theta) : Prop :=
  exists ids : List Theta,
    (forall t, Membership.mem ids t -> forall c1 c2, S.m t c1 c2 -> c1 = c2) /\
    (forall c : Cfg, exists t, Membership.mem ids t /\ S.m t c c)

/-- Every storage type with an identity instruction has a partitioned identity. -/
theorem hasPartitionedIdentity_of_hasIdentity {Cfg : Type u} {Theta : Type v}
    {S : StorageType Cfg Theta} (hid : HasIdentity S) : HasPartitionedIdentity S := by
  cases hid with | intro idT hspec =>
  exact Exists.intro [idT] (And.intro
    (fun _ ht c1 c2 hm => by cases List.mem_singleton.mp ht; exact (hspec c1 c2).mp hm)
    (fun c => Exists.intro idT (And.intro List.mem_cons_self ((hspec c c).mpr rfl))))

/-- `pushdownStorage S` unconditionally has a partitioned identity via `[top alpha, top beta, top gamma]`. -/
theorem pushdownStorage_hasPartitionedIdentity {Cfg : Type u} {Theta : Type v}
    (S : StorageType Cfg Theta) : HasPartitionedIdentity (pushdownStorage S) := by
  refine Exists.intro [PushdownInst.top PushdownSym.alpha,
      PushdownInst.top PushdownSym.beta, PushdownInst.top PushdownSym.gamma] (And.intro ?_ ?_)
  . intro t ht _ _ hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    cases ht with | inl h => subst h; exact hm.1 | inr h => cases h with
      | inl h => subst h; exact hm.1 | inr h => subst h; exact hm.1
  . intro s; cases hw : (pushdownTopCell S s).1 with
    | alpha =>
        exact Exists.intro (PushdownInst.top .alpha) (And.intro List.mem_cons_self (And.intro rfl hw))
    | beta =>
        exact Exists.intro (PushdownInst.top .beta)
          (And.intro (List.mem_cons_of_mem _ List.mem_cons_self) (And.intro rfl hw))
    | gamma =>
        exact Exists.intro (PushdownInst.top .gamma)
          (And.intro (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (And.intro rfl hw))

/-- Every iterated pushdown `P_n` (`n : Nat`) has a partitioned identity. -/
theorem iterPushdown_hasPartitionedIdentity : (n : Nat) -> HasPartitionedIdentity (iterPushdown n)
  | 0 => hasPartitionedIdentity_of_hasIdentity triv_hasIdentity
  | n + 1 => pushdownStorage_hasPartitionedIdentity (iterPushdown n)
private def addIdStorage {Cfg : Type u} {Theta : Type v} (S : StorageType Cfg Theta) :
    StorageType Cfg (Option Theta) where
  c_in := S.c_in
  m inst c1 c2 := match inst with | none => c1 = c2 | some t => S.m t c1 c2
private theorem srecognizable_iff_addIdStorage {Cfg : Type u} {Theta : Type v} {A : Type}
    (S : StorageType Cfg Theta) (hpid : HasPartitionedIdentity S) (L : List A -> Prop) :
    SRecognizable S L <-> SRecognizable (addIdStorage S) L := by
  cases hpid with | intro ids hids =>
  constructor
  . intro hrec
    cases hrec with | intro Q hQ => cases hQ with | intro hfq hQ => cases hQ with | intro hdq hQ =>
    cases hQ with | intro aut hL =>
    let aut' : SAutomaton (Option Theta) A Q := {
      init := aut.init, accept := aut.accept,
      trans := fun q al inst q' => match inst with | none => False | some t => aut.trans q al t q' }
    refine Exists.intro Q (Exists.intro hfq (Exists.intro hdq (Exists.intro aut' (fun w => ?_))))
    rw [hL w]; constructor
    . intro ha; cases ha with | intro q0 h0 => cases h0 with | intro qF h1 =>
      cases h1 with | intro cF h2 => cases h2 with | intro tr ht =>
      have hstep : forall (xs : List (Prod (Option A) Theta)) (q1 q2 : Q) (c1 c2 : Cfg),
          SAutSteps S aut q1 c1 xs q2 c2 ->
          SAutSteps (addIdStorage S) aut' q1 c1 (xs.map (fun p => (p.1, some p.2))) q2 c2 := by
        intro xs; induction xs with
        | nil => intro _ _ _ _ hs; exact hs
        | cons _ _ ih => intro _ _ _ _ hs; cases hs with | intro qm hm => cases hm with | intro cm hm =>
            exact Exists.intro qm (Exists.intro cm (And.intro hm.1 (And.intro hm.2.1 (ih _ _ _ _ hm.2.2))))
      have hfst : forall xs : List (Prod (Option A) Theta),
          (xs.map (fun p => (p.1, some p.2))).map Prod.fst = xs.map Prod.fst := by
        intro xs; induction xs with | nil => rfl | cons p _ ih => exact congrArg (List.cons p.1) ih
      exact Exists.intro q0 (Exists.intro qF (Exists.intro cF
        (Exists.intro (tr.map (fun p : Prod (Option A) Theta => (p.1, some p.2)))
          (And.intro ht.1 (And.intro ht.2.1 (And.intro (by rw [hfst]; exact ht.2.2.1)
            (hstep tr q0 qF S.c_in cF ht.2.2.2)))))))
    . intro ha; cases ha with | intro q0 h0 => cases h0 with | intro qF h1 =>
      cases h1 with | intro cF h2 => cases h2 with | intro tr ht =>
      have hback : forall (xs : List (Prod (Option A) (Option Theta))) (q1 q2 : Q) (c1 c2 : Cfg),
          SAutSteps (addIdStorage S) aut' q1 c1 xs q2 c2 ->
          exists ys : List (Prod (Option A) Theta),
            ys.map Prod.fst = xs.map Prod.fst /\ SAutSteps S aut q1 c1 ys q2 c2 := by
        intro xs; induction xs with
        | nil => intro _ _ _ _ hs; exact Exists.intro [] (And.intro rfl hs)
        | cons p _ ih => intro _ _ _ _ hs; cases p with | mk al inst =>
            cases hs with | intro qm hm => cases hm with | intro cm hm =>
            cases inst with
            | none => exact False.elim hm.1
            | some t => cases ih _ _ _ _ hm.2.2 with | intro ys hys =>
                exact Exists.intro ((al, t) :: ys) (And.intro (congrArg (List.cons al) hys.1)
                  (Exists.intro qm (Exists.intro cm (And.intro hm.1 (And.intro hm.2.1 hys.2)))))
      cases hback tr q0 qF S.c_in cF ht.2.2.2 with | intro ys hys =>
      exact Exists.intro q0 (Exists.intro qF (Exists.intro cF (Exists.intro ys
        (And.intro ht.1 (And.intro ht.2.1 (And.intro (by rw [hys.1]; exact ht.2.2.1) hys.2))))))
  . intro hrec
    cases hrec with | intro Q hQ => cases hQ with | intro hfq hQ => cases hQ with | intro hdq hQ =>
    cases hQ with | intro aut' hL =>
    let aut : SAutomaton Theta A Q := {
      init := aut'.init, accept := aut'.accept,
      trans := fun q al t q' => aut'.trans q al (some t) q' \/
        (Membership.mem ids t /\ aut'.trans q al none q') }
    refine Exists.intro Q (Exists.intro hfq (Exists.intro hdq (Exists.intro aut (fun w => ?_))))
    rw [hL w]; constructor
    . intro ha; cases ha with | intro q0 h0 => cases h0 with | intro qF h1 =>
      cases h1 with | intro cF h2 => cases h2 with | intro tr ht =>
      have hsim : forall (xs : List (Prod (Option A) (Option Theta))) (q1 q2 : Q) (c1 c2 : Cfg),
          SAutSteps (addIdStorage S) aut' q1 c1 xs q2 c2 ->
          exists ys : List (Prod (Option A) Theta),
            ys.map Prod.fst = xs.map Prod.fst /\ SAutSteps S aut q1 c1 ys q2 c2 := by
        intro xs; induction xs with
        | nil => intro _ _ _ _ hs; exact Exists.intro [] (And.intro rfl hs)
        | cons p _ ih => intro _ _ c1 _ hs; cases p with | mk al inst =>
            cases hs with | intro qm hm => cases hm with | intro cm hm =>
            cases ih _ _ _ _ hm.2.2 with | intro ys hys =>
            cases inst with
            | some t =>
                exact Exists.intro ((al, t) :: ys) (And.intro (congrArg (List.cons al) hys.1)
                  (Exists.intro qm (Exists.intro cm (And.intro (Or.inl hm.1) (And.intro hm.2.1 hys.2)))))
            | none =>
                have hceq : c1 = cm := hm.2.1; subst hceq
                cases hids.2 c1 with | intro t ht' =>
                exact Exists.intro ((al, t) :: ys) (And.intro (congrArg (List.cons al) hys.1)
                  (Exists.intro qm (Exists.intro c1 (And.intro (Or.inr (And.intro ht'.1 hm.1))
                    (And.intro ht'.2 hys.2)))))
      cases hsim tr q0 qF S.c_in cF ht.2.2.2 with | intro ys hys =>
      exact Exists.intro q0 (Exists.intro qF (Exists.intro cF (Exists.intro ys
        (And.intro ht.1 (And.intro ht.2.1 (And.intro (by rw [hys.1]; exact ht.2.2.1) hys.2))))))
    . intro ha; cases ha with | intro q0 h0 => cases h0 with | intro qF h1 =>
      cases h1 with | intro cF h2 => cases h2 with | intro tr ht =>
      have hback : forall (xs : List (Prod (Option A) Theta)) (q1 q2 : Q) (c1 c2 : Cfg),
          SAutSteps S aut q1 c1 xs q2 c2 ->
          exists ys : List (Prod (Option A) (Option Theta)),
            ys.map Prod.fst = xs.map Prod.fst /\ SAutSteps (addIdStorage S) aut' q1 c1 ys q2 c2 := by
        intro xs; induction xs with
        | nil => intro _ _ _ _ hs; exact Exists.intro [] (And.intro rfl hs)
        | cons p _ ih => intro _ _ c1 _ hs; cases p with | mk al t =>
            cases hs with | intro qm hm => cases hm with | intro cm hm =>
            cases ih _ _ _ _ hm.2.2 with | intro ys hys =>
            cases hm.1 with
            | inl hsome => exact Exists.intro ((al, some t) :: ys) (And.intro (congrArg (List.cons al) hys.1)
                (Exists.intro qm (Exists.intro cm (And.intro hsome (And.intro hm.2.1 hys.2)))))
            | inr hnone => exact Exists.intro ((al, none) :: ys) (And.intro (congrArg (List.cons al) hys.1)
                (Exists.intro qm (Exists.intro cm (And.intro hnone.2
                  (And.intro (hids.1 t hnone.1 c1 cm hm.2.1) hys.2)))))
      cases hback tr q0 qF S.c_in cF ht.2.2.2 with | intro ys hys =>
      exact Exists.intro q0 (Exists.intro qF (Exists.intro cF (Exists.intro ys
        (And.intro ht.1 (And.intro ht.2.1 (And.intro (by rw [hys.1]; exact ht.2.2.1) hys.2))))))

/-- Inverse homomorphism closure of `S`-recognizability under `HasPartitionedIdentity`. -/
theorem srecognizable_invHom_partId {Cfg : Type u} {Theta : Type v} {A B : Type}
    [FinAlpha B] [DecidableEq B] (S : StorageType Cfg Theta)
    (hpid : HasPartitionedIdentity S) (h : B -> List A) {L : List A -> Prop}
    (hL : SRecognizable S L) :
    SRecognizable S (fun w : List B => L (w.flatMap h)) :=
  (srecognizable_iff_addIdStorage S hpid _).mpr
    (srecognizable_invHom (addIdStorage S) (Exists.intro none (fun _ _ => Iff.rfl)) h
      ((srecognizable_iff_addIdStorage S hpid L).mp hL))

/-- Homomorphism image closure of `S`-recognizability under `HasPartitionedIdentity`. -/
theorem srecognizable_hom_partId {Cfg : Type u} {Theta : Type v} {A B : Type}
    [FinAlpha A] [DecidableEq A] (S : StorageType Cfg Theta)
    (hpid : HasPartitionedIdentity S) (h : A -> List B) {L : List A -> Prop}
    (hL : SRecognizable S L) :
    SRecognizable S (fun w : List B => exists u : List A, L u /\ u.flatMap h = w) :=
  (srecognizable_iff_addIdStorage S hpid _).mpr
    (srecognizable_hom (addIdStorage S) (Exists.intro none (fun _ _ => Iff.rfl)) h
      ((srecognizable_iff_addIdStorage S hpid L).mp hL))

/-- Raw `iterPushdown n` full trio closures (union, regular intersection, arbitrary homomorphisms,
and arbitrary inverse homomorphisms). -/
theorem iterPushdown_full_trio_closures (n : Nat) {A B : Type} [FinAlpha A] [DecidableEq A]
    [FinAlpha B] [DecidableEq B] :
    (forall L1 L2 : List A -> Prop,
      SRecognizable (iterPushdown n) L1 -> SRecognizable (iterPushdown n) L2 ->
      SRecognizable (iterPushdown n) (fun w => L1 w \/ L2 w)) /\
    (forall L R : List A -> Prop,
      SRecognizable (iterPushdown n) L -> RegLang A R ->
      SRecognizable (iterPushdown n) (fun w => L w /\ R w)) /\
    (forall (h : B -> List A) (L : List A -> Prop),
      SRecognizable (iterPushdown n) L ->
      SRecognizable (iterPushdown n) (fun w => L (w.flatMap h))) /\
    (forall (h : A -> List B) (L : List A -> Prop),
      SRecognizable (iterPushdown n) L ->
      SRecognizable (iterPushdown n) (fun w => exists u, L u /\ u.flatMap h = w)) :=
  And.intro (fun _ _ => srecognizable_union (iterPushdown n))
    (And.intro (fun _ _ => srecognizable_inter_reg (iterPushdown n))
      (And.intro (fun h _ => srecognizable_invHom_partId (iterPushdown n)
          (iterPushdown_hasPartitionedIdentity n) h)
        (fun h _ => srecognizable_hom_partId (iterPushdown n)
          (iterPushdown_hasPartitionedIdentity n) h)))

/-! ### Section 3.2 Identity and Reset Enrichment via Observation 3.2 -/

/-- Enrich an MSO graph storage type `M` with explicit identity (`Sum.inr false`) and reset
(`Sum.inr true`) instructions on the same configuration set `M.Cfg`. -/
def idResetStorage {Sigma Gamma : Type} (M : MSOStorageType Sigma Gamma) :
    StorageType M.Cfg (Sum M.Theta Bool) where
  c_in := M.toStorageType.c_in
  m inst c1 c2 := match inst with
    | Sum.inl t => M.toStorageType.m t c1 c2
    | Sum.inr false => c1 = c2
    | Sum.inr true => c2 = M.toStorageType.c_in

/-- `idResetStorage M` has an identity instruction (`Sum.inr false`). -/
theorem idResetStorage_hasIdentity {Sigma Gamma : Type} (M : MSOStorageType Sigma Gamma) :
    HasIdentity (idResetStorage M) :=
  Exists.intro (Sum.inr false) (fun _ _ => Iff.rfl)

/-- `idResetStorage M` has a reset instruction (`Sum.inr true`). -/
theorem idResetStorage_hasReset {Sigma Gamma : Type} (M : MSOStorageType Sigma Gamma) :
    HasReset (idResetStorage M) :=
  Exists.intro (Sum.inr true) (And.intro (fun _ => rfl) (fun _ _ h => h))
private theorem eval_inPairV1_local {Sigma Gamma : Type} {h : FinGraph Sigma (Sum Gamma Unit)}
    (rho : Valuation h) (x : FVar) : eval h rho (inPairV1 x) <-> pairV1 h (rho.fn x) := by
  simp only [inPairV1, eval, pairV1, Valuation.updN, ite_true, Nat.ne_of_lt (Nat.lt_succ_self x), ite_false]
private theorem eval_inPairV2_local {Sigma Gamma : Type} {h : FinGraph Sigma (Sum Gamma Unit)}
    (rho : Valuation h) (x : FVar) : eval h rho (inPairV2 x) <-> pairV2 h (rho.fn x) := by
  simp only [inPairV2, eval, pairV2, Valuation.updN, ite_true, Nat.ne_of_lt (Nat.lt_succ_self x), ite_false]
private def relToPred {Sigma Gamma' : Type} (P : FVar -> MSOFormula Sigma Gamma')
    (phi : MSOFormula Sigma Gamma') (Y : SVar) : MSOFormula Sigma Gamma' :=
  allSet Y (imp (allNode 0 (iff (.mem 0 Y) (P 0))) (relativize Y phi))
private theorem closed_relToPred {Sigma Gamma' : Type} {P : FVar -> MSOFormula Sigma Gamma'}
    {phi : MSOFormula Sigma Gamma'} {Y : SVar}
    (hPF : forall z, Membership.mem (FreeF (P 0)) z -> z = 0)
    (hPS : FreeS (P 0) = []) (hcl : Closed phi) : Closed (relToPred P phi Y) := by
  refine closed_allSet ?_ ?_
  . simp only [imp, allNode, iff, conj, FreeF, List.append_eq_nil_iff]
    refine And.intro ?_ (List.eq_nil_iff_forall_not_mem.mpr (fun z hz => by
      have hm := freeF_relativize Y phi z hz; rw [hcl.1] at hm; exact nomatch hm))
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro z hz
    simp only [List.mem_filter, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    have hz0 : z = 0 := by
      cases hz.1 with
      | inl h1 => cases h1 with | inl h => exact h | inr h => exact hPF z h
      | inr h2 => cases h2 with | inl h => exact hPF z h | inr h => exact h
    subst hz0; simp at hz
  . intro Z hZ
    simp only [imp, allNode, iff, conj, FreeS, List.mem_append] at hZ
    cases hZ with
    | inl h1 =>
        rw [hPS] at h1
        simp only [List.mem_singleton] at h1
        cases h1 with
        | inl h => cases h with | inl h0 => exact h0 | inr h0 => exact nomatch h0
        | inr h => cases h with | inl h0 => exact nomatch h0 | inr h0 => exact h0
    | inr h2 =>
        cases freeS_relativize Y phi Z h2 with
        | inl h => exact h | inr hm => rw [hcl.2] at hm; exact nomatch hm
private theorem evalClosed_relToPred_iff {Sigma Gamma' : Type} {g : FinGraph Sigma Gamma'}
    {P : FVar -> MSOFormula Sigma Gamma'} {Q : g.V -> Prop} (hne : exists v, Q v)
    (hPQ : forall rho : Valuation g, eval g rho (P 0) <-> Q (rho.fn 0))
    {phi : MSOFormula Sigma Gamma'} (hcl : Closed phi) {Y : SVar}
    (hY : Not (Membership.mem (AllS phi) Y)) :
    evalClosed (relToPred P phi Y) g <-> evalClosed phi (g.inducedSubgraph Q hne) := by
  unfold evalClosed relToPred
  simp only [eval_allSet, eval_imp, eval_allNode, eval_iff, eval, Valuation.updN, Valuation.updS, ite_true]
  constructor
  . intro hall
    have hspec := hall Q (fun u => by
      have hp := hPQ (((defaultValuation g).updS Y Q).updN 0 u)
      simp only [Valuation.updN, ite_true] at hp; exact hp.symm)
    exact (relativize_evalClosed_iff hne hcl hY ((defaultValuation g).updS Y Q)
      (fun _ => by simp only [Valuation.updS, ite_true])).mpr hspec
  . intro hsub S hSQ
    have hiff : forall v, ((defaultValuation g).updS Y S).fs Y v <-> Q v := fun v => by
      have hp := hPQ (((defaultValuation g).updS Y S).updN 0 v)
      simp only [Valuation.updN, ite_true] at hp
      simp only [Valuation.updS, ite_true]; exact (hSQ v).trans hp
    exact (relativize_evalClosed_iff hne hcl hY ((defaultValuation g).updS Y S) hiff).mp hsub
private theorem dropDeltaComp1_evalClosed_iff {Sigma Gamma Delta : Type}
    {h : FinGraph Sigma (Sum (Sum Gamma Delta) Unit)} (hp : IsPairGraph h)
    {phi : MSOFormula Sigma Gamma} (hcl : Closed phi) :
    evalClosed (mapEdge (fun c : Gamma => (Sum.inl (Sum.inl c) : Sum (Sum Gamma Delta) Unit)) phi)
      (h.inducedSubgraph (pairV1 h) (isPairGraph_components hp).1) <-> evalClosed phi (dropDeltaComp1 hp) :=
  ((mapEdge_eval_iff (g := dropDeltaComp1 hp)
    (g' := h.inducedSubgraph (pairV1 h) (isPairGraph_components hp).1)
    id id (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => Iff.rfl)
    phi (defaultValuation (dropDeltaComp1 hp))).trans (eval_closed_iff (closed_mapEdge _ hcl) _)).symm
private theorem dropDeltaComp2_evalClosed_iff {Sigma Gamma Delta : Type}
    {h : FinGraph Sigma (Sum (Sum Gamma Delta) Unit)} (hp : IsPairGraph h)
    {phi : MSOFormula Sigma Gamma} (hcl : Closed phi) :
    evalClosed (mapEdge (fun c : Gamma => (Sum.inl (Sum.inl c) : Sum (Sum Gamma Delta) Unit)) phi)
      (h.inducedSubgraph (pairV2 h) (isPairGraph_components hp).2.1) <-> evalClosed phi (dropDeltaComp2 hp) :=
  ((mapEdge_eval_iff (g := dropDeltaComp2 hp)
    (g' := h.inducedSubgraph (pairV2 h) (isPairGraph_components hp).2.1)
    id id (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => Iff.rfl)
    phi (defaultValuation (dropDeltaComp2 hp))).trans (eval_closed_iff (closed_mapEdge _ hcl) _)).symm
private def mkSumPairGraph {Sigma Gamma : Type} {k : Nat}
    (g1 g2 : FinGraph Sigma Gamma) (dRel : g1.V -> Fin k -> g2.V -> Prop) :
    FinGraph Sigma (Sum (Sum Gamma (Fin k)) Unit) where
  V := Sum g1.V g2.V
  finV := FinList.sum g1.finV g2.finV
  edge u c v := match c with
    | Sum.inl (Sum.inl g) => match u, v with
        | Sum.inl u1, Sum.inl v1 => g1.edge u1 g v1
        | Sum.inr u2, Sum.inr v2 => g2.edge u2 g v2
        | _, _ => False
    | Sum.inl (Sum.inr d) => match u, v with
        | Sum.inl u1, Sum.inr v2 => dRel u1 d v2
        | _, _ => False
    | Sum.inr () => match u, v with | Sum.inl _, Sum.inr _ => True | _, _ => False
  loopless u c := match c with
    | Sum.inl (Sum.inl g) => match u with | Sum.inl u1 => g1.loopless u1 g | Sum.inr u2 => g2.loopless u2 g
    | Sum.inl (Sum.inr _) => match u with | Sum.inl _ => False.elim | Sum.inr _ => False.elim
    | Sum.inr () => match u with | Sum.inl _ => False.elim | Sum.inr _ => False.elim
  label u := match u with | Sum.inl u1 => g1.label u1 | Sum.inr u2 => g2.label u2
private theorem mkSumPairGraph_isPair {Sigma Gamma : Type} {k : Nat}
    (g1 g2 : FinGraph Sigma Gamma) (dRel : g1.V -> Fin k -> g2.V -> Prop) :
    IsPairGraph (mkSumPairGraph g1 g2 dRel) := by
  refine Exists.intro (fun u => exists a, u = Sum.inl a) (Exists.intro (fun v => exists b, v = Sum.inr b)
    (And.intro (Exists.intro (Sum.inl g1.finV.nonempty_witness) (Exists.intro _ rfl))
      (And.intro (Exists.intro (Sum.inr g2.finV.nonempty_witness) (Exists.intro _ rfl)) (And.intro ?_ ?_))))
  . intro u; cases u with
    | inl a => exact And.intro (Or.inl (Exists.intro a rfl)) (fun hn => by cases hn.2 with | intro _ he => cases he)
    | inr b => exact And.intro (Or.inr (Exists.intro b rfl)) (fun hn => by cases hn.1 with | intro _ he => cases he)
  . intro u v; cases u <;> cases v
    . exact Iff.intro False.elim (fun hn => by cases hn.2 with | intro _ he => cases he)
    . exact Iff.intro (fun _ => And.intro (Exists.intro _ rfl) (Exists.intro _ rfl)) (fun _ => True.intro)
    . exact Iff.intro False.elim (fun hn => by cases hn.1 with | intro _ he => cases he)
    . exact Iff.intro False.elim (fun hn => by cases hn.1 with | intro _ he => cases he)
private noncomputable def mkSumPairGraph_iso1 {Sigma Gamma : Type} {k : Nat}
    (g1 g2 : FinGraph Sigma Gamma) (dRel : g1.V -> Fin k -> g2.V -> Prop) :
    GraphIso (dropDeltaComp1 (mkSumPairGraph_isPair g1 g2 dRel)) g1 where
  toFun u := match u with
    | Subtype.mk (Sum.inl a) _ => a
    | Subtype.mk (Sum.inr _) hu => False.elim (by cases hu with | intro v hv => cases v <;> exact hv)
  invFun a := Subtype.mk (Sum.inl a) (Exists.intro (Sum.inr g2.finV.nonempty_witness) True.intro)
  left_inv u := by cases u with | mk x hx => cases x with
    | inl _ => rfl | inr _ => exact False.elim (by cases hx with | intro v hv => cases v <;> exact hv)
  right_inv _ := rfl
  map_edge u c v := by cases u with | mk x hx => cases v with | mk y hy => cases x with
    | inr _ => exact False.elim (by cases hx with | intro w hw => cases w <;> exact hw)
    | inl _ => cases y with
      | inr _ => exact False.elim (by cases hy with | intro w hw => cases w <;> exact hw)
      | inl _ => exact Iff.rfl
  map_label u := by cases u with | mk x hx => cases x with
    | inl _ => rfl | inr _ => exact False.elim (by cases hx with | intro w hw => cases w <;> exact hw)
private noncomputable def mkSumPairGraph_iso2 {Sigma Gamma : Type} {k : Nat}
    (g1 g2 : FinGraph Sigma Gamma) (dRel : g1.V -> Fin k -> g2.V -> Prop) :
    GraphIso (dropDeltaComp2 (mkSumPairGraph_isPair g1 g2 dRel)) g2 where
  toFun u := match u with
    | Subtype.mk (Sum.inr b) _ => b
    | Subtype.mk (Sum.inl _) hu => False.elim (by cases hu with | intro v hv => cases v <;> exact hv)
  invFun b := Subtype.mk (Sum.inr b) (Exists.intro (Sum.inl g1.finV.nonempty_witness) True.intro)
  left_inv u := by cases u with | mk x hx => cases x with
    | inr _ => rfl | inl _ => exact False.elim (by cases hx with | intro v hv => cases v <;> exact hv)
  right_inv _ := rfl
  map_edge u c v := by cases u with | mk x hx => cases v with | mk y hy => cases x with
    | inl _ => exact False.elim (by cases hx with | intro w hw => cases w <;> exact hw)
    | inr _ => cases y with
      | inl _ => exact False.elim (by cases hy with | intro w hw => cases w <;> exact hw)
      | inr _ => exact Iff.rfl
  map_label u := by cases u with | mk x hx => cases x with
    | inr _ => rfl | inl _ => exact False.elim (by cases hx with | intro w hw => cases w <;> exact hw)
private theorem idReset_orig_expressible {Sigma Gamma : Type}
    (M : MSOStorageType Sigma Gamma) (t : M.Theta) :
    letI := M.finGamma
    MSOExpressibleRel (Sigma := Sigma) (Gamma := Gamma)
      (fun G1 G2 => exists h : FinGraph Sigma (Sum Gamma Unit), evalClosed (M.instFormula t) h /\
        exists hp : IsPairGraph h, Quotient.mk _ (pairComp1 hp) = G1 /\ Quotient.mk _ (pairComp2 hp) = G2) := by
  letI := M.finGamma
  let lift0 : Sum Gamma Unit -> Sum (Sum Gamma (Fin 0)) Unit
    | Sum.inl c => Sum.inl (Sum.inl c) | Sum.inr () => Sum.inr ()
  refine Exists.intro 0 (Exists.intro (mapEdge lift0 (M.instFormula t))
    (And.intro (closed_mapEdge lift0 (M.inst_closed t)) (And.intro ?_ ?_)))
  . intro h hev
    let h0 : FinGraph Sigma (Sum Gamma Unit) :=
      { V := h.V, finV := h.finV, edge := fun u c v => h.edge u (lift0 c) v,
        loopless := fun u c => h.loopless u (lift0 c), label := h.label }
    have hev0 : evalClosed (M.instFormula t) h0 :=
      (mapEdge_eval_iff (f := lift0) (g := h0) (g' := h) id id (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) (fun _ _ _ => Iff.rfl) (M.instFormula t) (defaultValuation h0)).mpr
        ((eval_closed_iff (closed_mapEdge lift0 (M.inst_closed t)) _).mpr hev)
    have hp0 : IsPairGraph h0 := (M.inst_valid t h0 hev0).1
    exact Exists.intro hp0 (And.intro (fun _ _ d => nomatch d)
      (Exists.intro h0 (And.intro hev0 (Exists.intro hp0 (And.intro rfl rfl)))))
  . intro G1 G2 hm; cases hm with | intro h0 hm1 => cases hm1 with | intro hev0 hm2 =>
    cases hm2 with | intro hp0 hqs =>
    let h : FinGraph Sigma (Sum (Sum Gamma (Fin 0)) Unit) := {
      V := h0.V, finV := h0.finV, label := h0.label,
      edge := fun u c v => match c with
        | Sum.inl (Sum.inl g) => h0.edge u (Sum.inl g) v | Sum.inl (Sum.inr d) => nomatch d
        | Sum.inr () => h0.edge u (Sum.inr ()) v
      loopless := fun u c => match c with
        | Sum.inl (Sum.inl g) => h0.loopless u (Sum.inl g) | Sum.inl (Sum.inr d) => nomatch d
        | Sum.inr () => h0.loopless u (Sum.inr ()) }
    have hev : evalClosed (mapEdge lift0 (M.instFormula t)) h :=
      (eval_closed_iff (closed_mapEdge lift0 (M.inst_closed t)) _).mp
        ((mapEdge_eval_iff (f := lift0) (g := h0) (g' := h) id id (fun _ => rfl) (fun _ => rfl)
          (fun _ => rfl) (fun _ c _ => by cases c <;> exact Iff.rfl)
          (M.instFormula t) (defaultValuation h0)).mp hev0)
    exact Exists.intro h (And.intro hev (Exists.intro hp0 hqs))
private theorem idReset_reset_expressible {Sigma Gamma : Type} (M : MSOStorageType Sigma Gamma) :
    letI := M.finGamma
    MSOExpressibleRel (Sigma := Sigma) (Gamma := Gamma)
      (fun G1 G2 => evalAbs M.phi_c M.phi_c_closed G1 /\ G2 = Quotient.mk _ M.g_in) := by
  letI := M.finGamma
  let gEdge : Gamma -> Sum (Sum Gamma (Fin 0)) Unit := fun c => Sum.inl (Sum.inl c)
  let phi1 := mapEdge gEdge M.phi_c; let phi2 := mapEdge gEdge (isoFormula M.g_in)
  let Y1 : SVar := maxAllS phi1 + 1; let Y2 : SVar := maxAllS phi2 + 1
  let psi := conj pairGraphFormula (conj (relToPred inPairV1 phi1 Y1) (relToPred inPairV2 phi2 Y2))
  have hY1 : Not (Membership.mem (AllS phi1) Y1) := fun hm => Nat.not_succ_le_self _ (le_maxAllS phi1 Y1 hm)
  have hY2 : Not (Membership.mem (AllS phi2) Y2) := fun hm => Nat.not_succ_le_self _ (le_maxAllS phi2 Y2 hm)
  refine Exists.intro 0 (Exists.intro psi (And.intro (closed_conj pairGraphFormula_closed (closed_conj
    (closed_relToPred (fun z hz => (freeF_inPairV1 0 z).mp hz) (freeS_inPairV1 0) (closed_mapEdge gEdge M.phi_c_closed))
    (closed_relToPred (fun z hz => (freeF_inPairV2 0 z).mp hz) (freeS_inPairV2 0)
      (closed_mapEdge gEdge (isoFormula_closed M.g_in))))) (And.intro ?_ ?_)))
  . intro h hev
    dsimp only [psi, evalClosed] at hev; rw [eval_conj, eval_conj] at hev
    have hp : IsPairGraph h := (evalClosed_pairGraphFormula_iff h).mp hev.1
    have h1 := (evalClosed_relToPred_iff (isPairGraph_components hp).1
      (fun rho => eval_inPairV1_local rho 0) (closed_mapEdge gEdge M.phi_c_closed) hY1).mp hev.2.1
    have h2 := (evalClosed_relToPred_iff (isPairGraph_components hp).2.1
      (fun rho => eval_inPairV2_local rho 0) (closed_mapEdge gEdge (isoFormula_closed M.g_in)) hY2).mp hev.2.2
    exact Exists.intro hp (And.intro (fun _ _ d => nomatch d) (And.intro
      ((dropDeltaComp1_evalClosed_iff hp M.phi_c_closed).mp h1)
      (Quotient.sound (s := graphIsoSetoid Sigma Gamma)
        ((evalClosed_isoFormula_iff M.g_in (dropDeltaComp2 hp)).mp
          ((dropDeltaComp2_evalClosed_iff hp (isoFormula_closed M.g_in)).mp h2)))))
  . intro G1 G2 hrel; cases hrel with | intro hG1 hG2 =>
    induction G1 using Quotient.ind with
    | _ g1 =>
        let h := mkSumPairGraph (k := 0) g1 M.g_in (fun _ d _ => nomatch d)
        let hp := mkSumPairGraph_isPair g1 M.g_in (fun _ (d : Fin 0) _ => nomatch d)
        let iso1 := mkSumPairGraph_iso1 g1 M.g_in (fun _ (d : Fin 0) _ => nomatch d)
        let iso2 := mkSumPairGraph_iso2 g1 M.g_in (fun _ (d : Fin 0) _ => nomatch d)
        refine Exists.intro h (And.intro ?_ (Exists.intro hp (And.intro
          (Quotient.sound (s := graphIsoSetoid Sigma Gamma) (Nonempty.intro iso1))
          (by rw [hG2]; exact Quotient.sound (s := graphIsoSetoid Sigma Gamma) (Nonempty.intro iso2)))))
        dsimp only [psi, evalClosed]; rw [eval_conj, eval_conj]
        exact And.intro ((evalClosed_pairGraphFormula_iff h).mpr hp) (And.intro
          ((evalClosed_relToPred_iff (isPairGraph_components hp).1 (fun rho => eval_inPairV1_local rho 0)
            (closed_mapEdge gEdge M.phi_c_closed) hY1).mpr
              ((dropDeltaComp1_evalClosed_iff hp M.phi_c_closed).mpr
                ((graphIso_evalClosed_iff iso1 M.phi_c_closed).mpr hG1)))
          ((evalClosed_relToPred_iff (isPairGraph_components hp).2.1 (fun rho => eval_inPairV2_local rho 0)
            (closed_mapEdge gEdge (isoFormula_closed M.g_in)) hY2).mpr
              ((dropDeltaComp2_evalClosed_iff hp (isoFormula_closed M.g_in)).mpr
                ((evalClosed_isoFormula_iff M.g_in (dropDeltaComp2 hp)).mpr (Nonempty.intro iso2)))))
private theorem freeF_bigAnd_subset {Sigma Gamma alpha : Type} {xs : List alpha}
    {f : alpha -> MSOFormula Sigma Gamma} {P : FVar -> Prop}
    (hf : forall a z, Membership.mem (FreeF (f a)) z -> P z) :
    forall z, Membership.mem (FreeF (bigAnd xs f)) z -> P z := by
  induction xs with
  | nil => intro z hz; simp [bigAnd, msoTrue, FreeF] at hz
  | cons a _ ih =>
      intro z hz; simp only [bigAnd, conj, FreeF, List.mem_append] at hz
      cases hz with | inl h1 => exact hf a z h1 | inr h2 => exact ih z h2
private theorem closed_allNode2 {Sigma Gamma : Type} {x y : FVar} {p : MSOFormula Sigma Gamma}
    (hf : forall z, Membership.mem (FreeF p) z -> z = x \/ z = y) (hs : FreeS p = []) :
    Closed (allNode x (allNode y p)) :=
  closed_allNode (fun z hz => by
    simp only [allNode, FreeF, List.mem_filter] at hz
    cases hf z hz.1 with | inl hx => exact hx | inr hy => subst hy; simp at hz) hs
private theorem closed_allNode3 {Sigma Gamma : Type} {x y w : FVar} {p : MSOFormula Sigma Gamma}
    (hf : forall z, Membership.mem (FreeF p) z -> z = x \/ z = y \/ z = w) (hs : FreeS p = []) :
    Closed (allNode x (allNode y (allNode w p))) :=
  closed_allNode2 (fun z hz => by
    simp only [allNode, FreeF, List.mem_filter] at hz
    cases hf z hz.1 with | inl h => exact Or.inl h | inr h => cases h with
      | inl h => exact Or.inr h | inr h => subst h; simp at hz) hs
private theorem closed_allNode4 {Sigma Gamma : Type} {x y w u : FVar} {p : MSOFormula Sigma Gamma}
    (hf : forall z, Membership.mem (FreeF p) z -> z = x \/ z = y \/ z = w \/ z = u) (hs : FreeS p = []) :
    Closed (allNode x (allNode y (allNode w (allNode u p)))) :=
  closed_allNode3 (fun z hz => by
    simp only [allNode, FreeF, List.mem_filter] at hz
    cases hf z hz.1 with | inl h => exact Or.inl h | inr h => cases h with
      | inl h => exact Or.inr (Or.inl h) | inr h => cases h with
        | inl h => exact Or.inr (Or.inr h) | inr h => subst h; simp at hz) hs
private theorem idReset_id_expressible {Sigma Gamma : Type} (M : MSOStorageType Sigma Gamma) :
    letI := M.finGamma
    MSOExpressibleRel (Sigma := Sigma) (Gamma := Gamma)
      (fun G1 G2 => evalAbs M.phi_c M.phi_c_closed G1 /\ G1 = G2) := by
  letI := M.finSigma; letI := M.finGamma
  let gEdge : Gamma -> Sum (Sum Gamma (Fin 1)) Unit := fun c => Sum.inl (Sum.inl c)
  let dEdge : Sum (Sum Gamma (Fin 1)) Unit := Sum.inl (Sum.inr (Fin.mk 0 Nat.zero_lt_one))
  let phi1 := mapEdge gEdge M.phi_c; let Y1 : SVar := maxAllS phi1 + 1
  let F := MSOFormula Sigma (Sum (Sum Gamma (Fin 1)) Unit)
  let dOnly : F := allNode 0 (allNode 2 (imp (.edge dEdge 0 2) (conj (inPairV1 0) (inPairV2 2))))
  let dTot : F := allNode 0 (imp (inPairV1 0) (.exNode 2 (conj (inPairV2 2) (.edge dEdge 0 2))))
  let dFn : F := allNode 0 (allNode 2 (allNode 4 (imp (conj (.edge dEdge 0 2) (.edge dEdge 0 4)) (eqNode 2 4))))
  let dSrj : F := allNode 2 (imp (inPairV2 2) (.exNode 0 (conj (inPairV1 0) (.edge dEdge 0 2))))
  let dInj : F := allNode 0 (allNode 2 (allNode 4 (imp (conj (.edge dEdge 0 4) (.edge dEdge 2 4)) (eqNode 0 2))))
  let dLab : F := allNode 0 (allNode 2 (imp (.edge dEdge 0 2)
    (bigAnd (FinAlpha.univ : List Sigma) (fun s => iff (.lab s 0) (.lab s 2)))))
  let dEP : F := allNode 0 (allNode 2 (allNode 4 (allNode 6 (imp (conj (.edge dEdge 0 4) (.edge dEdge 2 6))
    (bigAnd (FinAlpha.univ : List Gamma) (fun c => iff (.edge (gEdge c) 0 2) (.edge (gEdge c) 4 6)))))))
  let psi : F := conj pairGraphFormula (conj (relToPred inPairV1 phi1 Y1)
    (conj dOnly (conj dTot (conj dFn (conj dSrj (conj dInj (conj dLab dEP)))))))
  have hY1 : Not (Membership.mem (AllS phi1) Y1) := fun hm => Nat.not_succ_le_self _ (le_maxAllS phi1 Y1 hm)
  have hclPsi : Closed psi := by
    refine closed_conj pairGraphFormula_closed (closed_conj
      (closed_relToPred (fun z hz => (freeF_inPairV1 0 z).mp hz) (freeS_inPairV1 0)
        (closed_mapEdge gEdge M.phi_c_closed))
      (closed_conj ?_ (closed_conj ?_ (closed_conj ?_ (closed_conj ?_ (closed_conj ?_ (closed_conj ?_ ?_)))))))
    . refine closed_allNode2 (fun z hz => ?_) (by simp [imp, conj, FreeS, freeS_inPairV1, freeS_inPairV2])
      simp only [imp, conj, FreeF, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
      cases hz with | inl h => exact h | inr h => cases h with
        | inl h1 => exact Or.inl ((freeF_inPairV1 0 z).mp h1) | inr h2 => exact Or.inr ((freeF_inPairV2 2 z).mp h2)
    . refine closed_allNode (fun z hz => ?_) (by simp [imp, conj, FreeS, freeS_inPairV1, freeS_inPairV2])
      simp only [imp, conj, FreeF, List.mem_append, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hz
      cases hz with | inl h => exact (freeF_inPairV1 0 z).mp h | inr h => cases h.1 with
        | inl h2 => have hz2 := (freeF_inPairV2 2 z).mp h2; subst hz2; simp at h
        | inr h3 => cases h3 with | inl h0 => exact h0 | inr h2 => subst h2; simp at h
    . refine closed_allNode3 (fun z hz => ?_) (by simp [imp, conj, eqNode, allSet, FreeS])
      simp only [imp, conj, eqNode, allSet, FreeF, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
      cases hz with
      | inl h => cases h with
        | inl h1 => cases h1 with | inl h0 => exact Or.inl h0 | inr h2 => exact Or.inr (Or.inl h2)
        | inr h2 => cases h2 with | inl h0 => exact Or.inl h0 | inr h4 => exact Or.inr (Or.inr h4)
      | inr h => cases h with | inl h2 => exact Or.inr (Or.inl h2) | inr h4 => exact Or.inr (Or.inr h4)
    . refine closed_allNode (fun z hz => ?_) (by simp [imp, conj, FreeS, freeS_inPairV1, freeS_inPairV2])
      simp only [imp, conj, FreeF, List.mem_append, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hz
      cases hz with | inl h => exact (freeF_inPairV2 2 z).mp h | inr h => cases h.1 with
        | inl h0 => have hz0 := (freeF_inPairV1 0 z).mp h0; subst hz0; simp at h
        | inr h3 => cases h3 with | inl h0 => subst h0; simp at h | inr h2 => exact h2
    . refine closed_allNode3 (fun z hz => ?_) (by simp [imp, conj, eqNode, allSet, FreeS])
      simp only [imp, conj, eqNode, allSet, FreeF, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
      cases hz with
      | inl h => cases h with
        | inl h1 => cases h1 with | inl h0 => exact Or.inl h0 | inr h4 => exact Or.inr (Or.inr h4)
        | inr h2 => cases h2 with | inl h2 => exact Or.inr (Or.inl h2) | inr h4 => exact Or.inr (Or.inr h4)
      | inr h => cases h with | inl h0 => exact Or.inl h0 | inr h2 => exact Or.inr (Or.inl h2)
    . refine closed_allNode2 (fun z hz => ?_) (by simp only [imp, FreeS]; exact freeS_bigAnd_empty (fun _ => rfl))
      simp only [imp, FreeF, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
      cases hz with | inl h => exact h | inr h =>
        exact freeF_bigAnd_subset (fun _ z0 hz0 => by
          simp only [iff, conj, imp, FreeF, List.mem_append, List.mem_singleton] at hz0
          cases hz0 with | inl h1 => exact h1 | inr h2 => exact h2.symm) z h
    . refine closed_allNode4 (fun z hz => ?_) (by simp only [imp, conj, FreeS]; exact freeS_bigAnd_empty (fun _ => rfl))
      simp only [imp, conj, FreeF, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
      cases hz with
      | inl h => cases h with
        | inl h1 => cases h1 with | inl h0 => exact Or.inl h0 | inr h4 => exact Or.inr (Or.inr (Or.inl h4))
        | inr h2 => cases h2 with | inl h2 => exact Or.inr (Or.inl h2) | inr h6 => exact Or.inr (Or.inr (Or.inr h6))
      | inr h =>
        exact freeF_bigAnd_subset (P := fun z0 => z0 = 0 \/ z0 = 2 \/ z0 = 4 \/ z0 = 6) (fun _ z0 hz0 => by
          simp only [iff, conj, imp, FreeF, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz0
          cases hz0 with
          | inl h1 => cases h1 with
            | inl h02 => cases h02 with | inl h0 => exact Or.inl h0 | inr h2 => exact Or.inr (Or.inl h2)
            | inr h46 => cases h46 with
              | inl h4 => exact Or.inr (Or.inr (Or.inl h4)) | inr h6 => exact Or.inr (Or.inr (Or.inr h6))
          | inr h2 => cases h2 with
            | inl h46 => cases h46 with
              | inl h4 => exact Or.inr (Or.inr (Or.inl h4)) | inr h6 => exact Or.inr (Or.inr (Or.inr h6))
            | inr h02 => cases h02 with | inl h0 => exact Or.inl h0 | inr h2 => exact Or.inr (Or.inl h2)) z h
  refine Exists.intro 1 (Exists.intro psi (And.intro hclPsi (And.intro ?_ ?_)))
  . intro h hev
    dsimp only [psi, evalClosed] at hev
    rw [eval_conj, eval_conj, eval_conj, eval_conj, eval_conj, eval_conj, eval_conj, eval_conj] at hev
    have hp : IsPairGraph h := (evalClosed_pairGraphFormula_iff h).mp hev.1
    have hc1 : evalClosed M.phi_c (dropDeltaComp1 hp) :=
      (dropDeltaComp1_evalClosed_iff hp M.phi_c_closed).mp ((evalClosed_relToPred_iff (isPairGraph_components hp).1
        (fun rho => eval_inPairV1_local rho 0) (closed_mapEdge gEdge M.phi_c_closed) hY1).mp hev.2.1)
    have hpart := isPairGraph_components hp
    have honly : forall u v, h.edge u dEdge v -> pairV1 h u /\ pairV2 h v := fun u v hed => by
      have hh := hev.2.2.1; dsimp only [dOnly] at hh
      simp only [eval_allNode, eval_imp, eval_conj, eval_inPairV1_local, eval_inPairV2_local, eval,
        Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 2)), ite_false] at hh
      exact hh u v hed
    have htot : forall u : (dropDeltaComp1 hp).V, exists v : (dropDeltaComp2 hp).V, h.edge u.1 dEdge v.1 := fun u => by
      have hh := hev.2.2.2.1; dsimp only [dTot] at hh
      simp only [eval_allNode, eval_imp, eval, eval_conj, eval_inPairV1_local, eval_inPairV2_local,
        Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 2)), ite_false] at hh
      cases hh u.1 u.2 with | intro v hv => exact Exists.intro (Subtype.mk v hv.1) hv.2
    have hfunc : forall u v1 v2, h.edge u dEdge v1 -> h.edge u dEdge v2 -> v1 = v2 := fun u v1 v2 e1 e2 => by
      have hh := hev.2.2.2.2.1; dsimp only [dFn] at hh
      simp only [eval_allNode, eval_imp, eval_conj, eval_eqNode, eval, Valuation.updN, ite_true,
        (by decide : Not ((0 : FVar) = 2)), (by decide : Not ((0 : FVar) = 4)),
        (by decide : Not ((2 : FVar) = 4)), ite_false] at hh
      exact hh u v1 v2 (And.intro e1 e2)
    have hsurj : forall v : (dropDeltaComp2 hp).V, exists u : (dropDeltaComp1 hp).V, h.edge u.1 dEdge v.1 := fun v => by
      have hh := hev.2.2.2.2.2.1; dsimp only [dSrj] at hh
      simp only [eval_allNode, eval_imp, eval, eval_conj, eval_inPairV1_local, eval_inPairV2_local,
        Valuation.updN, ite_true, (by decide : Not ((2 : FVar) = 0)), ite_false] at hh
      cases hh v.1 v.2 with | intro u hu => exact Exists.intro (Subtype.mk u hu.1) hu.2
    have hinj : forall u1 u2 v, h.edge u1 dEdge v -> h.edge u2 dEdge v -> u1 = u2 := fun u1 u2 v e1 e2 => by
      have hh := hev.2.2.2.2.2.2.1; dsimp only [dInj] at hh
      simp only [eval_allNode, eval_imp, eval_conj, eval_eqNode, eval, Valuation.updN, ite_true,
        (by decide : Not ((0 : FVar) = 2)), (by decide : Not ((0 : FVar) = 4)),
        (by decide : Not ((2 : FVar) = 4)), ite_false] at hh
      exact hh u1 u2 v (And.intro e1 e2)
    have hlab : forall u v, h.edge u dEdge v -> h.label v = h.label u := fun u v hed => by
      have hh := hev.2.2.2.2.2.2.2.1; dsimp only [dLab] at hh
      simp only [eval_allNode, eval_imp, eval_bigAnd, eval_iff, eval, Valuation.updN, ite_true,
        (by decide : Not ((0 : FVar) = 2)), ite_false] at hh
      exact (hh u v hed (h.label u) (FinAlpha.mem_univ _)).mp rfl
    have hedge : forall u1 u2 v1 v2 c, h.edge u1 dEdge v1 -> h.edge u2 dEdge v2 ->
        (h.edge u1 (gEdge c) u2 <-> h.edge v1 (gEdge c) v2) := fun u1 u2 v1 v2 c e1 e2 => by
      have hh := hev.2.2.2.2.2.2.2.2; dsimp only [dEP] at hh
      simp only [eval_allNode, eval_imp, eval_conj, eval_bigAnd, eval_iff, eval, Valuation.updN, ite_true,
        (by decide : Not ((0 : FVar) = 2)), (by decide : Not ((0 : FVar) = 4)),
        (by decide : Not ((0 : FVar) = 6)), (by decide : Not ((2 : FVar) = 4)),
        (by decide : Not ((2 : FVar) = 6)), (by decide : Not ((4 : FVar) = 6)), ite_false] at hh
      exact hh u1 u2 v1 v2 (And.intro e1 e2) c (FinAlpha.mem_univ c)
    let hiso : GraphIso (dropDeltaComp1 hp) (dropDeltaComp2 hp) := {
      toFun := fun u => Classical.choose (htot u), invFun := fun v => Classical.choose (hsurj v),
      left_inv := fun u => Subtype.ext (hinj _ u.1 _ (Classical.choose_spec (hsurj _))
        (Classical.choose_spec (htot u))),
      right_inv := fun v => Subtype.ext (hfunc _ _ v.1 (Classical.choose_spec (htot _))
        (Classical.choose_spec (hsurj v))),
      map_edge := fun u c v => hedge u.1 v.1 _ _ c (Classical.choose_spec (htot u))
        (Classical.choose_spec (htot v)),
      map_label := fun u => hlab u.1 _ (Classical.choose_spec (htot u)) }
    refine Exists.intro hp (And.intro (fun u v d hed => ?_)
      (And.intro hc1 (Quotient.sound (s := graphIsoSetoid Sigma Gamma) (Nonempty.intro hiso))))
    have hd0 : d = Fin.mk 0 Nat.zero_lt_one := Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp d.isLt))
    subst hd0; have hbw := honly u v hed
    exact And.intro (fun hn => (hpart.2.2.1 v).2 (And.intro hn.2 hbw.2))
      (fun hn => (hpart.2.2.1 u).2 (And.intro hbw.1 hn.1))
  . intro G1 G2 hrel; cases hrel with | intro hG1 hEq =>
    subst hEq
    induction G1 using Quotient.ind with
    | _ g1 =>
        let h := mkSumPairGraph (k := 1) g1 g1 (fun u _ v => u = v)
        let hp := mkSumPairGraph_isPair g1 g1 (fun u (_ : Fin 1) v => u = v)
        let iso1 := mkSumPairGraph_iso1 g1 g1 (fun u (_ : Fin 1) v => u = v)
        let iso2 := mkSumPairGraph_iso2 g1 g1 (fun u (_ : Fin 1) v => u = v)
        have hv1 : forall a, pairV1 h (Sum.inl a) := fun _ => Exists.intro (Sum.inr g1.finV.nonempty_witness) True.intro
        have hv2 : forall b, pairV2 h (Sum.inr b) := fun _ => Exists.intro (Sum.inl g1.finV.nonempty_witness) True.intro
        refine Exists.intro h (And.intro ?_ (Exists.intro hp (And.intro
          (Quotient.sound (s := graphIsoSetoid Sigma Gamma) (Nonempty.intro iso1))
          (Quotient.sound (s := graphIsoSetoid Sigma Gamma) (Nonempty.intro iso2)))))
        dsimp only [psi, evalClosed]
        rw [eval_conj, eval_conj, eval_conj, eval_conj, eval_conj, eval_conj, eval_conj, eval_conj]
        refine And.intro ((evalClosed_pairGraphFormula_iff h).mpr hp)
          (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))))
        . exact (evalClosed_relToPred_iff (isPairGraph_components hp).1 (fun rho => eval_inPairV1_local rho 0)
            (closed_mapEdge gEdge M.phi_c_closed) hY1).mpr
              ((dropDeltaComp1_evalClosed_iff hp M.phi_c_closed).mpr
                ((graphIso_evalClosed_iff iso1 M.phi_c_closed).mpr hG1))
        . dsimp only [dOnly]; simp only [eval_allNode, eval_imp, eval_conj, eval_inPairV1_local,
            eval_inPairV2_local, eval, Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 2)), ite_false]
          intro u v hed; cases u <;> cases v <;> first | exact False.elim hed | exact And.intro (hv1 _) (hv2 _)
        . dsimp only [dTot]; simp only [eval_allNode, eval_imp, eval, eval_conj, eval_inPairV1_local,
            eval_inPairV2_local, Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 2)), ite_false]
          intro u hu; cases u with
          | inl a => exact Exists.intro (Sum.inr a) (And.intro (hv2 a) rfl)
          | inr _ => exact False.elim (by cases hu with | intro w hw => cases w <;> exact hw)
        . dsimp only [dFn]; simp only [eval_allNode, eval_imp, eval_conj, eval_eqNode, eval, Valuation.updN, ite_true,
            (by decide : Not ((0 : FVar) = 2)), (by decide : Not ((0 : FVar) = 4)),
            (by decide : Not ((2 : FVar) = 4)), ite_false]
          intro u v1 v2 h12; cases u <;> cases v1 <;> cases v2 <;>
            first | exact False.elim h12.1 | exact False.elim h12.2
                  | (have h1 : _ = _ := h12.1; have h2 : _ = _ := h12.2; rw [<- h1, <- h2])
        . dsimp only [dSrj]; simp only [eval_allNode, eval_imp, eval, eval_conj, eval_inPairV1_local,
            eval_inPairV2_local, Valuation.updN, ite_true, (by decide : Not ((2 : FVar) = 0)), ite_false]
          intro v hv; cases v with
          | inr b => exact Exists.intro (Sum.inl b) (And.intro (hv1 b) rfl)
          | inl _ => exact False.elim (by cases hv with | intro w hw => cases w <;> exact hw)
        . dsimp only [dInj]; simp only [eval_allNode, eval_imp, eval_conj, eval_eqNode, eval, Valuation.updN, ite_true,
            (by decide : Not ((0 : FVar) = 2)), (by decide : Not ((0 : FVar) = 4)),
            (by decide : Not ((2 : FVar) = 4)), ite_false]
          intro u1 u2 v h12; cases v <;> cases u1 <;> cases u2 <;>
            first | exact False.elim h12.1 | exact False.elim h12.2
                  | (have h1 : _ = _ := h12.1; have h2 : _ = _ := h12.2; rw [h1, h2])
        . dsimp only [dLab]; simp only [eval_allNode, eval_imp, eval_bigAnd, eval_iff, eval, Valuation.updN, ite_true,
            (by decide : Not ((0 : FVar) = 2)), ite_false]
          intro u v hed _ _; cases u <;> cases v <;>
            first | exact False.elim hed | (have hab : _ = _ := hed; subst hab; exact Iff.rfl)
        . dsimp only [dEP]; simp only [eval_allNode, eval_imp, eval_conj, eval_bigAnd, eval_iff, eval,
            Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 2)), (by decide : Not ((0 : FVar) = 4)),
            (by decide : Not ((0 : FVar) = 6)), (by decide : Not ((2 : FVar) = 4)),
            (by decide : Not ((2 : FVar) = 6)), (by decide : Not ((4 : FVar) = 6)), ite_false]
          intro u1 u2 v1 v2 h12 _ _; cases u1 <;> cases v1 <;> cases u2 <;> cases v2 <;>
            first | exact False.elim h12.1 | exact False.elim h12.2
                  | (have h1 : _ = _ := h12.1; have h2 : _ = _ := h12.2; subst h1; subst h2; exact Iff.rfl)

/-- Section 3.2 enrichment theorem (via Observation 3.2): enriching any MSO graph storage type
`M` with explicit identity and reset instructions preserves MSO-expressibility. -/
theorem idResetStorage_expressible {Sigma Gamma : Type} (M : MSOStorageType Sigma Gamma) :
    IsMSOExpressibleStorage (idResetStorage M) := by
  letI := M.finSigma; letI := M.decSigma; letI := M.finGamma; letI := M.decGamma
  letI := M.finTheta; letI := M.decTheta
  let m_rel : Sum M.Theta Bool -> AbstractGraph Sigma Gamma -> AbstractGraph Sigma Gamma -> Prop :=
    fun inst G1 G2 => match inst with
      | Sum.inl t => exists h : FinGraph Sigma (Sum Gamma Unit), evalClosed (M.instFormula t) h /\
          exists hp : IsPairGraph h, Quotient.mk _ (pairComp1 hp) = G1 /\ Quotient.mk _ (pairComp2 hp) = G2
      | Sum.inr false => evalAbs M.phi_c M.phi_c_closed G1 /\ G1 = G2
      | Sum.inr true => evalAbs M.phi_c M.phi_c_closed G1 /\ G2 = Quotient.mk _ M.g_in
  have hm_cfg : forall inst G1 G2, m_rel inst G1 G2 ->
      evalAbs M.phi_c M.phi_c_closed G1 /\ evalAbs M.phi_c M.phi_c_closed G2 := by
    intro inst G1 G2 hm; cases inst with
    | inl t =>
        cases hm with | intro h hm => cases hm with | intro hev hm => cases hm with | intro hp hqs =>
        cases M.inst_valid t h hev with | intro _ hv' =>
        rw [<- hqs.1, <- hqs.2]; exact hv'
    | inr b => cases b with
      | false => rw [<- hm.2]; exact And.intro hm.1 hm.1
      | true => rw [hm.2]; exact And.intro hm.1 M.g_in_valid
  have hm_exp : forall inst : Sum M.Theta Bool, MSOExpressibleRel (m_rel inst) := fun inst => by
    cases inst with
    | inl t => exact idReset_orig_expressible M t
    | inr b => cases b with
      | false => exact idReset_id_expressible M | true => exact idReset_reset_expressible M
  cases obs3_2_disjointify M.phi_c M.phi_c_closed M.g_in M.g_in_valid m_rel hm_cfg hm_exp with
  | intro Sigma' h1 => cases h1 with | intro Gamma' h2 => cases h2 with | intro M' h3 => cases h3 with | intro iso =>
  let Saux : StorageType M.Cfg (Sum M.Theta Bool) :=
    { c_in := Subtype.mk (Quotient.mk _ M.g_in) M.g_in_valid, m := fun inst c1 c2 => m_rel inst c1.1 c2.1 }
  let isoEq : StorageIso (idResetStorage M) Saux := {
    eCfg := { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    eTheta := { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    map_init := rfl
    map_m := fun inst c1 c2 => by
      cases inst with
      | inl _ => exact Iff.rfl
      | inr b =>
          cases b <;> exact Iff.intro (fun h => And.intro c1.2 (congrArg Subtype.val h))
            (fun h => Subtype.ext h.2) }
  exact Exists.intro Sigma' (Exists.intro Gamma' (Exists.intro M' (Nonempty.intro (StorageIso.trans isoEq iso))))

/-- Full AFL closures (union, regular intersection, homomorphism, inverse homomorphism,
concatenation, Kleene star) together with MSO BET for `idResetStorage M`. -/
theorem idResetStorage_full_afl_and_bet {Sigma Gamma : Type} (M : MSOStorageType Sigma Gamma) :
    (exists (Sigma' Gamma' : Type) (M' : MSOStorageType Sigma' Gamma'),
      Nonempty (StorageIso (idResetStorage M) M'.toStorageType) /\
      forall (A : Type) [FinAlpha A] [DecidableEq A] (L : List A -> Prop),
        SRecognizable (idResetStorage M) L <-> MSODefinableString M' A L) /\
    (forall (A : Type) (L1 L2 : List A -> Prop),
      SRecognizable (idResetStorage M) L1 -> SRecognizable (idResetStorage M) L2 ->
      SRecognizable (idResetStorage M) (fun w => L1 w \/ L2 w)) /\
    (forall (A : Type) (L R : List A -> Prop),
      SRecognizable (idResetStorage M) L -> RegLang A R ->
      SRecognizable (idResetStorage M) (fun w => L w /\ R w)) /\
    (forall (A B : Type) [FinAlpha B] [DecidableEq B] (h : B -> List A) (L : List A -> Prop),
      SRecognizable (idResetStorage M) L ->
      SRecognizable (idResetStorage M) (fun w => L (w.flatMap h))) /\
    (forall (A B : Type) [FinAlpha A] [DecidableEq A] (h : A -> List B) (L : List A -> Prop),
      SRecognizable (idResetStorage M) L ->
      SRecognizable (idResetStorage M) (fun w => exists u, L u /\ u.flatMap h = w)) /\
    (forall (A : Type) (L1 L2 : List A -> Prop),
      SRecognizable (idResetStorage M) L1 -> SRecognizable (idResetStorage M) L2 ->
      SRecognizable (idResetStorage M) (ConcatLang L1 L2)) /\
    (forall (A : Type) (L : List A -> Prop),
      SRecognizable (idResetStorage M) L -> SRecognizable (idResetStorage M) (KleeneStar L)) := by
  refine And.intro ?_ (And.intro (fun _ _ _ => srecognizable_union (idResetStorage M))
    (And.intro (fun _ _ _ => srecognizable_inter_reg (idResetStorage M))
      (And.intro (fun _ _ _ _ h _ => srecognizable_invHom (idResetStorage M) (idResetStorage_hasIdentity M) h)
        (And.intro (fun _ _ _ _ h _ => srecognizable_hom (idResetStorage M) (idResetStorage_hasIdentity M) h)
          (And.intro (fun _ _ _ => lem2_6_reset_concat (idResetStorage M) (idResetStorage_hasReset M))
            (fun _ _ => lem2_6_reset_star (idResetStorage M) (idResetStorage_hasReset M)))))))
  cases idResetStorage_expressible M with | intro Sigma' h1 =>
  cases h1 with | intro Gamma' h2 => cases h2 with | intro M' h3 => cases h3 with | intro iso =>
  exact Exists.intro Sigma' (Exists.intro Gamma' (Exists.intro M'
    (And.intro (Nonempty.intro iso) (fun _ _ _ L => thm6_4_iso_storage_bet (idResetStorage M) M' iso L))))

/-- Full AFL closures and MSO BET for the identity/reset-enriched `n`-iterated pushdown `P_n`. -/
theorem iterPushdown_enriched_full_afl_and_bet (n : Nat) :
    HasIdentity (idResetStorage (iterPushdownMSO n)) /\
    HasReset (idResetStorage (iterPushdownMSO n)) /\
    IsMSOExpressibleStorage (idResetStorage (iterPushdownMSO n)) /\
    (forall (A : Type) (L1 L2 : List A -> Prop),
      SRecognizable (idResetStorage (iterPushdownMSO n)) L1 ->
      SRecognizable (idResetStorage (iterPushdownMSO n)) L2 ->
      SRecognizable (idResetStorage (iterPushdownMSO n)) (ConcatLang L1 L2)) /\
    (forall (A : Type) (L : List A -> Prop),
      SRecognizable (idResetStorage (iterPushdownMSO n)) L ->
      SRecognizable (idResetStorage (iterPushdownMSO n)) (KleeneStar L)) :=
  And.intro (idResetStorage_hasIdentity (iterPushdownMSO n))
    (And.intro (idResetStorage_hasReset (iterPushdownMSO n))
      (And.intro (idResetStorage_expressible (iterPushdownMSO n))
        (And.intro (fun _ _ _ => lem2_6_reset_concat _ (idResetStorage_hasReset _))
          (fun _ _ => lem2_6_reset_star _ (idResetStorage_hasReset _)))))

/-! ## Section 4: Section 7.2 Automatic-Representable & Section 8 Closure/Emptiness Theorems -/

/-- A storage type is automatic-representable if it is isomorphic to an `AutomaticStorageType`
(Section 7.2). -/
def IsAutomaticRepresentable {Cfg : Type u} {Theta : Type v} (S : StorageType Cfg Theta) : Prop :=
  exists A : AutomaticStorageType, Nonempty (StorageIso S A.toStorageType)

/-- Section 7.2 corollary: every automatic-representable storage type is MSO-expressible. -/
theorem cor7_4_automatic_representable_expressible {Cfg : Type u} {Theta : Type v}
    (S : StorageType Cfg Theta) (hauto : IsAutomaticRepresentable S) : IsMSOExpressibleStorage S := by
  cases hauto with | intro A hA => cases hA with | intro iso1 =>
  cases thm7_4_automatic_expressible A with | intro Sigma h1 =>
  cases h1 with | intro Gamma h2 => cases h2 with | intro M h3 => cases h3 with | intro iso2 =>
  exact Exists.intro Sigma (Exists.intro Gamma (Exists.intro M (Nonempty.intro (storageIsoTrans iso1 iso2))))

/-- Reversing `nu`-edges inside an MSO pair-graph formula (Section 8). -/
def flipNuFormula {Sigma Delta : Type} :
    MSOFormula Sigma (Sum Delta Unit) -> MSOFormula Sigma (Sum Delta Unit)
  | .lab s x => .lab s x
  | .edge (Sum.inl c) x y => .edge (Sum.inl c) x y
  | .edge (Sum.inr ()) x y => .edge (Sum.inr ()) y x
  | .mem x X => .mem x X
  | .neg phi => .neg (flipNuFormula phi)
  | .disj phi psi => .disj (flipNuFormula phi) (flipNuFormula psi)
  | .exNode x phi => .exNode x (flipNuFormula phi)
  | .exSet X phi => .exSet X (flipNuFormula phi)
private def flipNuGraph {Sigma Delta : Type} (h : FinGraph Sigma (Sum Delta Unit)) :
    FinGraph Sigma (Sum Delta Unit) where
  V := h.V; finV := h.finV; label := h.label
  edge u c v := match c with | Sum.inl c0 => h.edge u (Sum.inl c0) v | Sum.inr () => h.edge v (Sum.inr ()) u
  loopless u c := match c with | Sum.inl c0 => h.loopless u (Sum.inl c0) | Sum.inr () => h.loopless u (Sum.inr ())
private theorem freeF_flipNuFormula {Sigma Delta : Type} :
    forall (phi : MSOFormula Sigma (Sum Delta Unit)) (z : FVar),
      Membership.mem (FreeF (flipNuFormula phi)) z <-> Membership.mem (FreeF phi) z
  | .lab _ _, _ | .edge (Sum.inl _) _ _, _ | .mem _ _, _ => Iff.rfl
  | .edge (Sum.inr ()) _ _, _ => by
      simp only [flipNuFormula, FreeF, List.mem_cons, List.not_mem_nil, or_false]; exact Iff.intro Or.symm Or.symm
  | .neg phi, z => freeF_flipNuFormula phi z
  | .disj phi psi, z => by
      simp only [flipNuFormula, FreeF, List.mem_append]
      exact or_congr (freeF_flipNuFormula phi z) (freeF_flipNuFormula psi z)
  | .exNode _ phi, z => by
      simp only [flipNuFormula, FreeF, List.mem_filter]; exact and_congr (freeF_flipNuFormula phi z) Iff.rfl
  | .exSet _ phi, z => freeF_flipNuFormula phi z
private theorem freeS_flipNuFormula {Sigma Delta : Type} :
    forall phi : MSOFormula Sigma (Sum Delta Unit), FreeS (flipNuFormula phi) = FreeS phi
  | .lab _ _ | .edge (Sum.inl _) _ _ | .edge (Sum.inr ()) _ _ | .mem _ _ => rfl
  | .neg phi | .exNode _ phi => freeS_flipNuFormula phi
  | .disj phi psi => by simp [flipNuFormula, FreeS, freeS_flipNuFormula phi, freeS_flipNuFormula psi]
  | .exSet _ phi => by simp [flipNuFormula, FreeS, freeS_flipNuFormula phi]
private theorem eval_flipNuFormula_iff {Sigma Delta : Type} {h : FinGraph Sigma (Sum Delta Unit)} :
    forall (phi : MSOFormula Sigma (Sum Delta Unit)) (rho : Valuation h),
      eval h rho (flipNuFormula phi) <-> eval (flipNuGraph h) { fn := rho.fn, fs := rho.fs } phi
  | .lab _ _, _ | .edge (Sum.inl _) _ _, _ | .edge (Sum.inr ()) _ _, _ | .mem _ _, _ => Iff.rfl
  | .neg phi, rho => not_congr (eval_flipNuFormula_iff phi rho)
  | .disj phi psi, rho => or_congr (eval_flipNuFormula_iff phi rho) (eval_flipNuFormula_iff psi rho)
  | .exNode x phi, rho => exists_congr (fun u => eval_flipNuFormula_iff phi (rho.updN x u))
  | .exSet X phi, rho => exists_congr (fun S => eval_flipNuFormula_iff phi (rho.updS X S))
private theorem isPairGraph_flipNu {Sigma Delta : Type} {h : FinGraph Sigma (Sum Delta Unit)}
    (hp : IsPairGraph h) : IsPairGraph (flipNuGraph h) := by
  cases hp with | intro V1 h1 => cases h1 with | intro V2 h2 =>
  exact Exists.intro V2 (Exists.intro V1 (And.intro h2.2.1 (And.intro h2.1 (And.intro
    (fun u => And.intro (h2.2.2.1 u).1.symm (fun hn => (h2.2.2.1 u).2 (And.intro hn.2 hn.1)))
    (fun u v => (h2.2.2.2 v u).trans (Iff.intro And.symm And.symm))))))

/-- Section 8: the class of MSO-expressible graph relations is closed under inverse. -/
theorem msoExpressibleRel_inv {Sigma Gamma : Type} [FinAlpha Gamma]
    {R : AbstractGraph Sigma Gamma -> AbstractGraph Sigma Gamma -> Prop}
    (hR : MSOExpressibleRel R) : MSOExpressibleRel (fun G1 G2 => R G2 G1) := by
  cases hR with | intro k hk => cases hk with | intro psi hpsi =>
  have hcl : Closed (flipNuFormula psi) := And.intro
    (List.eq_nil_iff_forall_not_mem.mpr (fun z hz => by
      have hm := (freeF_flipNuFormula psi z).mp hz; rw [hpsi.1.1] at hm; exact nomatch hm))
    ((freeS_flipNuFormula psi).trans hpsi.1.2)
  refine Exists.intro k (Exists.intro (flipNuFormula psi) (And.intro hcl (And.intro ?_ ?_)))
  . intro h hev
    have hevf : evalClosed psi (flipNuGraph h) := (eval_flipNuFormula_iff psi (defaultValuation h)).mp hev
    cases hpsi.2.1 (flipNuGraph h) hevf with | intro hpf hf =>
    have hp : IsPairGraph h := isPairGraph_flipNu hpf
    refine Exists.intro hp (And.intro (fun u v d hed => And.intro (hf.1 u v d hed).2 (hf.1 u v d hed).1) ?_)
    have h1 : Quotient.mk (graphIsoSetoid Sigma Gamma) (dropDeltaComp1 hp) =
        Quotient.mk (graphIsoSetoid Sigma Gamma) (dropDeltaComp2 hpf) := rfl
    have h2 : Quotient.mk (graphIsoSetoid Sigma Gamma) (dropDeltaComp2 hp) =
        Quotient.mk (graphIsoSetoid Sigma Gamma) (dropDeltaComp1 hpf) := rfl
    rw [h1, h2]; exact hf.2
  . intro G1 G2 hrel; cases hpsi.2.2 G2 G1 hrel with | intro hf hhf => cases hhf.2 with | intro hpf hqs =>
    have hp : IsPairGraph (flipNuGraph hf) := isPairGraph_flipNu hpf
    have hisoFF : GraphIso (flipNuGraph (flipNuGraph hf)) hf := {
      toFun := id
      invFun := id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_edge := fun _ c _ => by cases c <;> exact Iff.rfl
      map_label := fun _ => rfl }
    have hev : evalClosed (flipNuFormula psi) (flipNuGraph hf) :=
      (eval_flipNuFormula_iff psi (defaultValuation (flipNuGraph hf))).mpr
        ((graphIso_evalClosed_iff hisoFF hpsi.1).mpr hhf.1)
    exact Exists.intro (flipNuGraph hf) (And.intro hev (Exists.intro hp (And.intro hqs.2 hqs.1)))
private def noIntraDeltaFormula {Sigma Gamma : Type} (k : Nat) :
    MSOFormula Sigma (Sum (Sum Gamma (Fin k)) Unit) :=
  allNode 0 (allNode 2 (imp
    (.disj (conj (inPairV1 0) (inPairV1 2)) (conj (inPairV2 0) (inPairV2 2)))
    (bigAnd (FinAlpha.univ : List (Fin k)) (fun d => .neg (.edge (Sum.inl (Sum.inr d)) 0 2)))))
private theorem closed_noIntraDeltaFormula {Sigma Gamma : Type} (k : Nat) :
    Closed (noIntraDeltaFormula (Sigma := Sigma) (Gamma := Gamma) k) := by
  refine closed_allNode2 (fun z hz => ?_)
    (by simp only [imp, conj, FreeS, freeS_inPairV1, freeS_inPairV2, List.append_nil]
        exact freeS_bigAnd_empty (fun _ => rfl))
  simp only [imp, conj, FreeF, List.mem_append] at hz
  cases hz with
  | inl h => cases h with
    | inl h1 => cases h1 with
      | inl h0 => exact Or.inl ((freeF_inPairV1 0 z).mp h0) | inr h2 => exact Or.inr ((freeF_inPairV1 2 z).mp h2)
    | inr h2 => cases h2 with
      | inl h0 => exact Or.inl ((freeF_inPairV2 0 z).mp h0) | inr h2 => exact Or.inr ((freeF_inPairV2 2 z).mp h2)
  | inr hb => exact freeF_bigAnd_subset (fun _ z0 hz0 => by
      simp only [FreeF, List.mem_cons, List.not_mem_nil, or_false] at hz0; exact hz0) z hb
private theorem evalClosed_noIntraDelta_iff {Sigma Gamma : Type} {k : Nat}
    (h : FinGraph Sigma (Sum (Sum Gamma (Fin k)) Unit)) :
    evalClosed (noIntraDeltaFormula k) h <->
      forall u v (d : Fin k), h.edge u (Sum.inl (Sum.inr d)) v ->
        Not (pairV1 h u /\ pairV1 h v) /\ Not (pairV2 h u /\ pairV2 h v) := by
  unfold evalClosed noIntraDeltaFormula
  simp only [eval_allNode, eval_imp, eval, eval_conj, eval_bigAnd, eval_inPairV1_local,
    eval_inPairV2_local, Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 2)), ite_false]
  exact Iff.intro
    (fun hall u v d hed => And.intro (fun h1 => hall u v (Or.inl h1) d (FinAlpha.mem_univ d) hed)
      (fun h2 => hall u v (Or.inr h2) d (FinAlpha.mem_univ d) hed))
    (fun hno u v hor d _ hed => by
      cases hor with | inl h1 => exact (hno u v d hed).1 h1 | inr h2 => exact (hno u v d hed).2 h2)
private def liftDeltaLeft {Gamma : Type} (k1 k2 : Nat) :
    Sum (Sum Gamma (Fin k1)) Unit -> Sum (Sum Gamma (Fin (k1 + k2))) Unit
  | Sum.inl (Sum.inl c) => Sum.inl (Sum.inl c)
  | Sum.inl (Sum.inr d) => Sum.inl (Sum.inr (Fin.mk d.val (Nat.lt_of_lt_of_le d.isLt (Nat.le_add_right _ _))))
  | Sum.inr () => Sum.inr ()
private def liftDeltaRight {Gamma : Type} (k1 k2 : Nat) :
    Sum (Sum Gamma (Fin k2)) Unit -> Sum (Sum Gamma (Fin (k1 + k2))) Unit
  | Sum.inl (Sum.inl c) => Sum.inl (Sum.inl c)
  | Sum.inl (Sum.inr d) => Sum.inl (Sum.inr (Fin.mk (k1 + d.val) (Nat.add_lt_add_left d.isLt k1)))
  | Sum.inr () => Sum.inr ()
private def projDeltaGraph {Sigma Gamma : Type} {k k' : Nat}
    (f : Sum (Sum Gamma (Fin k)) Unit -> Sum (Sum Gamma (Fin k')) Unit)
    (h : FinGraph Sigma (Sum (Sum Gamma (Fin k')) Unit)) : FinGraph Sigma (Sum (Sum Gamma (Fin k)) Unit) where
  V := h.V; finV := h.finV; edge u c v := h.edge u (f c) v; loopless u c := h.loopless u (f c); label := h.label
private theorem evalClosed_mapEdge_projDelta {Sigma Gamma : Type} {k k' : Nat}
    (f : Sum (Sum Gamma (Fin k)) Unit -> Sum (Sum Gamma (Fin k')) Unit)
    {psi : MSOFormula Sigma (Sum (Sum Gamma (Fin k)) Unit)} (hcl : Closed psi)
    (h : FinGraph Sigma (Sum (Sum Gamma (Fin k')) Unit)) :
    evalClosed (mapEdge f psi) h <-> evalClosed psi (projDeltaGraph f h) :=
  ((mapEdge_eval_iff (f := f) (g := projDeltaGraph f h) (g' := h) id id
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => Iff.rfl)
    psi (defaultValuation (projDeltaGraph f h))).trans (eval_closed_iff (closed_mapEdge f hcl) _)).symm

/-- Section 8: the class of MSO-expressible graph relations is closed under union. -/
theorem msoExpressibleRel_union {Sigma Gamma : Type} [FinAlpha Gamma]
    {R1 R2 : AbstractGraph Sigma Gamma -> AbstractGraph Sigma Gamma -> Prop}
    (hR1 : MSOExpressibleRel R1) (hR2 : MSOExpressibleRel R2) :
    MSOExpressibleRel (fun G1 G2 => R1 G1 G2 \/ R2 G1 G2) := by
  cases hR1 with | intro k1 hk1 => cases hk1 with | intro psi1 hpsi1 =>
  cases hR2 with | intro k2 hk2 => cases hk2 with | intro psi2 hpsi2 =>
  let psi := conj (noIntraDeltaFormula (Sigma := Sigma) (Gamma := Gamma) (k1 + k2))
    (.disj (mapEdge (liftDeltaLeft k1 k2) psi1) (mapEdge (liftDeltaRight k1 k2) psi2))
  refine Exists.intro (k1 + k2) (Exists.intro psi (And.intro (closed_conj (closed_noIntraDeltaFormula (k1 + k2))
    (closed_disj (closed_mapEdge _ hpsi1.1) (closed_mapEdge _ hpsi2.1))) (And.intro ?_ ?_)))
  . intro h hev; dsimp only [psi, evalClosed] at hev; rw [eval_conj] at hev
    have hno := (evalClosed_noIntraDelta_iff h).mp hev.1
    cases hev.2 with
    | inl h1 =>
        have h1' := hpsi1.2.1 (projDeltaGraph (liftDeltaLeft k1 k2) h)
          ((evalClosed_mapEdge_projDelta (liftDeltaLeft k1 k2) hpsi1.1 h).mp h1)
        cases h1' with | intro hp1' hr1 =>
        exact Exists.intro hp1' (And.intro hno (Or.inl hr1.2))
    | inr h2 =>
        have h2' := hpsi2.2.1 (projDeltaGraph (liftDeltaRight k1 k2) h)
          ((evalClosed_mapEdge_projDelta (liftDeltaRight k1 k2) hpsi2.1 h).mp h2)
        cases h2' with | intro hp2' hr2 =>
        exact Exists.intro hp2' (And.intro hno (Or.inr hr2.2))
  . intro G1 G2 hrel; cases hrel with
    | inl hr1 =>
        cases hpsi1.2.2 G1 G2 hr1 with | intro h1 hh1 => cases hh1.2 with | intro hp1 hqs =>
        have hno1 := (hpsi1.2.1 h1 hh1.1).2.1
        let h : FinGraph Sigma (Sum (Sum Gamma (Fin (k1 + k2))) Unit) := {
          V := h1.V, finV := h1.finV, label := h1.label,
          edge := fun u c v => match c with
            | Sum.inl (Sum.inl g) => h1.edge u (Sum.inl (Sum.inl g)) v
            | Sum.inl (Sum.inr d) =>
                if hd : d.val < k1 then h1.edge u (Sum.inl (Sum.inr (Fin.mk d.val hd))) v else False
            | Sum.inr () => h1.edge u (Sum.inr ()) v
          loopless := fun u c he => match c with
            | Sum.inl (Sum.inl g) => h1.loopless u (Sum.inl (Sum.inl g)) he
            | Sum.inl (Sum.inr _) => by dsimp only at he; split at he; exact h1.loopless u _ he; exact False.elim he
            | Sum.inr () => h1.loopless u (Sum.inr ()) he }
        have hev1 : evalClosed (mapEdge (liftDeltaLeft k1 k2) psi1) h :=
          (eval_closed_iff (closed_mapEdge _ hpsi1.1) _).mp
            ((mapEdge_eval_iff (f := liftDeltaLeft k1 k2) (g := h1) (g' := h) id id (fun _ => rfl) (fun _ => rfl)
              (fun _ => rfl) (fun _ c _ => by cases c with
                | inl c0 => cases c0 with
                  | inl _ => exact Iff.rfl | inr d => dsimp only [liftDeltaLeft, h]; simp [d.isLt]
                | inr u0 => cases u0; exact Iff.rfl) psi1 (defaultValuation h1)).mp hh1.1)
        have hno : evalClosed (noIntraDeltaFormula (k1 + k2)) h := (evalClosed_noIntraDelta_iff h).mpr
          (fun u v d hed => by
            dsimp only [h] at hed; split at hed
            exact hno1 u v (Fin.mk d.val _) hed; exact False.elim hed)
        exact Exists.intro h (And.intro ((eval_conj _ _ _).mpr (And.intro hno (Or.inl hev1))) (Exists.intro hp1 hqs))
    | inr hr2 =>
        cases hpsi2.2.2 G1 G2 hr2 with | intro h2 hh2 => cases hh2.2 with | intro hp2 hqs =>
        have hno2 := (hpsi2.2.1 h2 hh2.1).2.1
        let h : FinGraph Sigma (Sum (Sum Gamma (Fin (k1 + k2))) Unit) := {
          V := h2.V, finV := h2.finV, label := h2.label,
          edge := fun u c v => match c with
            | Sum.inl (Sum.inl g) => h2.edge u (Sum.inl (Sum.inl g)) v
            | Sum.inl (Sum.inr d) => if hd : k1 <= d.val then
                h2.edge u (Sum.inl (Sum.inr (Fin.mk (d.val - k1) (by have := d.isLt; omega)))) v else False
            | Sum.inr () => h2.edge u (Sum.inr ()) v
          loopless := fun u c he => match c with
            | Sum.inl (Sum.inl g) => h2.loopless u (Sum.inl (Sum.inl g)) he
            | Sum.inl (Sum.inr _) => by dsimp only at he; split at he; exact h2.loopless u _ he; exact False.elim he
            | Sum.inr () => h2.loopless u (Sum.inr ()) he }
        have hev2 : evalClosed (mapEdge (liftDeltaRight k1 k2) psi2) h :=
          (eval_closed_iff (closed_mapEdge _ hpsi2.1) _).mp
            ((mapEdge_eval_iff (f := liftDeltaRight k1 k2) (g := h2) (g' := h) id id (fun _ => rfl) (fun _ => rfl)
              (fun _ => rfl) (fun _ c _ => by cases c with
                | inl c0 => cases c0 with
                  | inl _ => exact Iff.rfl
                  | inr d =>
                      dsimp only [liftDeltaRight, h]
                      have hle : k1 <= k1 + d.val := Nat.le_add_right k1 d.val
                      simp only [hle, dite_true, Nat.add_sub_cancel_left]; exact Iff.rfl
                | inr u0 => cases u0; exact Iff.rfl) psi2 (defaultValuation h2)).mp hh2.1)
        have hno : evalClosed (noIntraDeltaFormula (k1 + k2)) h := (evalClosed_noIntraDelta_iff h).mpr
          (fun u v d hed => by
            dsimp only [h] at hed; split at hed
            exact hno2 u v (Fin.mk (d.val - k1) _) hed; exact False.elim hed)
        exact Exists.intro h (And.intro ((eval_conj _ _ _).mpr (And.intro hno (Or.inr hev2))) (Exists.intro hp2 hqs))
private def samePairCompFormula {Sigma Delta : Type} (x y : FVar) : MSOFormula Sigma (Sum Delta Unit) :=
  let w := max x y + 1
  .disj (conj (.exNode w (.edge (Sum.inr ()) x w)) (.exNode w (.edge (Sum.inr ()) y w)))
        (conj (.exNode w (.edge (Sum.inr ()) w x)) (.exNode w (.edge (Sum.inr ()) w y)))
private theorem freeF_samePairCompFormula {Sigma Delta : Type} (x y z : FVar) :
    Membership.mem (FreeF (samePairCompFormula (Sigma := Sigma) (Delta := Delta) x y)) z -> z = x \/ z = y := by
  intro hz
  simp only [samePairCompFormula, conj, FreeF, List.mem_append, List.mem_filter, List.mem_cons,
    List.not_mem_nil, or_false] at hz
  cases hz with
  | inl h1 => cases h1 with
    | inl ha => cases ha.1 with | inl hx => exact Or.inl hx | inr hw => exact False.elim (bne_iff_ne.mp ha.2 hw)
    | inr hb => cases hb.1 with | inl hy => exact Or.inr hy | inr hw => exact False.elim (bne_iff_ne.mp hb.2 hw)
  | inr h2 => cases h2 with
    | inl ha => cases ha.1 with | inl hw => exact False.elim (bne_iff_ne.mp ha.2 hw) | inr hx => exact Or.inl hx
    | inr hb => cases hb.1 with | inl hw => exact False.elim (bne_iff_ne.mp hb.2 hw) | inr hy => exact Or.inr hy
private theorem eval_samePairCompFormula {Sigma Delta : Type} {h : FinGraph Sigma (Sum Delta Unit)}
    (rho : Valuation h) (x y : FVar) :
    eval h rho (samePairCompFormula x y) <->
      (pairV1 h (rho.fn x) /\ pairV1 h (rho.fn y)) \/ (pairV2 h (rho.fn x) /\ pairV2 h (rho.fn y)) := by
  have hxw : Not (x = max x y + 1) := Nat.ne_of_lt (Nat.lt_succ_of_le (Nat.le_max_left x y))
  have hyw : Not (y = max x y + 1) := Nat.ne_of_lt (Nat.lt_succ_of_le (Nat.le_max_right x y))
  simp only [samePairCompFormula, eval, eval_conj, pairV1, pairV2, Valuation.updN, ite_true, hxw, hyw, ite_false]
private noncomputable def splitGammaFormula {Sigma Gamma : Type} [FinAlpha Gamma] (k1 k2 : Nat) :
    MSOFormula Sigma (Sum (Sum Gamma (Fin k2)) Unit) ->
    MSOFormula Sigma (Sum (Sum Gamma (Fin (k1 + k2 + finAlphaLen Gamma))) Unit)
  | .lab s x => .lab s x
  | .edge (Sum.inl (Sum.inl c)) x y =>
      let idx : Fin (k1 + k2 + finAlphaLen Gamma) :=
        Fin.mk (k1 + k2 + (finAlphaToFin c).val) (Nat.add_lt_add_left (finAlphaToFin c).isLt (k1 + k2))
      .disj (conj (samePairCompFormula x y) (.edge (Sum.inl (Sum.inl c)) x y))
            (conj (.neg (samePairCompFormula x y)) (.edge (Sum.inl (Sum.inr idx)) x y))
  | .edge (Sum.inl (Sum.inr d)) x y =>
      let idx : Fin (k1 + k2 + finAlphaLen Gamma) :=
        Fin.mk (k1 + d.val) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left d.isLt k1) (Nat.le_add_right _ _))
      .edge (Sum.inl (Sum.inr idx)) x y
  | .edge (Sum.inr ()) x y => .edge (Sum.inr ()) x y
  | .mem x X => .mem x X
  | .neg phi => .neg (splitGammaFormula k1 k2 phi)
  | .disj phi psi => .disj (splitGammaFormula k1 k2 phi) (splitGammaFormula k1 k2 psi)
  | .exNode x phi => .exNode x (splitGammaFormula k1 k2 phi)
  | .exSet X phi => .exSet X (splitGammaFormula k1 k2 phi)
private theorem freeF_splitGammaFormula {Sigma Gamma : Type} [FinAlpha Gamma] (k1 k2 : Nat) :
    forall (phi : MSOFormula Sigma (Sum (Sum Gamma (Fin k2)) Unit)) (z : FVar),
      Membership.mem (FreeF (splitGammaFormula k1 k2 phi)) z -> Membership.mem (FreeF phi) z
  | .lab _ _, _, h | .edge (Sum.inl (Sum.inr _)) _ _, _, h | .edge (Sum.inr ()) _ _, _, h | .mem _ _, _, h => h
  | .edge (Sum.inl (Sum.inl _)) x y, z, h => by
      simp only [splitGammaFormula, conj, FreeF, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      simp only [FreeF, List.mem_cons, List.not_mem_nil, or_false]
      cases h with
      | inl h1 => cases h1 with | inl hs => exact freeF_samePairCompFormula x y z hs | inr he => exact he
      | inr h2 => cases h2 with | inl hs => exact freeF_samePairCompFormula x y z hs | inr he => exact he
  | .neg phi, z, h | .exSet _ phi, z, h => freeF_splitGammaFormula k1 k2 phi z h
  | .disj phi psi, z, h => by cases List.mem_append.mp h with
      | inl h1 => exact List.mem_append_left _ (freeF_splitGammaFormula k1 k2 phi z h1)
      | inr h2 => exact List.mem_append_right _ (freeF_splitGammaFormula k1 k2 psi z h2)
  | .exNode _ phi, z, h =>
      let hm := List.mem_filter.mp h
      List.mem_filter.mpr (And.intro (freeF_splitGammaFormula k1 k2 phi z hm.1) hm.2)
private theorem freeS_splitGammaFormula {Sigma Gamma : Type} [FinAlpha Gamma] (k1 k2 : Nat) :
    forall phi : MSOFormula Sigma (Sum (Sum Gamma (Fin k2)) Unit),
      FreeS (splitGammaFormula k1 k2 phi) = FreeS phi
  | .lab _ _ | .edge (Sum.inl (Sum.inl _)) _ _ | .edge (Sum.inl (Sum.inr _)) _ _
  | .edge (Sum.inr ()) _ _ | .mem _ _ => rfl
  | .neg phi | .exNode _ phi => freeS_splitGammaFormula k1 k2 phi
  | .disj phi psi => by
      simp [splitGammaFormula, FreeS, freeS_splitGammaFormula k1 k2 phi, freeS_splitGammaFormula k1 k2 psi]
  | .exSet _ phi => by simp [splitGammaFormula, FreeS, freeS_splitGammaFormula k1 k2 phi]
private noncomputable def projSplitRight {Sigma Gamma : Type} [FinAlpha Gamma] (k1 k2 : Nat)
    (h : FinGraph Sigma (Sum (Sum Gamma (Fin (k1 + k2 + finAlphaLen Gamma))) Unit)) :
    FinGraph Sigma (Sum (Sum Gamma (Fin k2)) Unit) where
  V := h.V; finV := h.finV; label := h.label
  edge u c v := match c with
    | Sum.inl (Sum.inl g) =>
        (((pairV1 h u /\ pairV1 h v) \/ (pairV2 h u /\ pairV2 h v)) /\ h.edge u (Sum.inl (Sum.inl g)) v) \/
        (Not ((pairV1 h u /\ pairV1 h v) \/ (pairV2 h u /\ pairV2 h v)) /\
          h.edge u (Sum.inl (Sum.inr (Fin.mk (k1 + k2 + (finAlphaToFin g).val)
            (Nat.add_lt_add_left (finAlphaToFin g).isLt (k1 + k2))))) v)
    | Sum.inl (Sum.inr d) => h.edge u (Sum.inl (Sum.inr (Fin.mk (k1 + d.val)
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left d.isLt k1) (Nat.le_add_right _ _))))) v
    | Sum.inr () => h.edge u (Sum.inr ()) v
  loopless u c he := match c with
    | Sum.inl (Sum.inl _) => by cases he with
        | inl h1 => exact h.loopless u _ h1.2 | inr h2 => exact h.loopless u _ h2.2
    | Sum.inl (Sum.inr _) => h.loopless u _ he
    | Sum.inr () => h.loopless u (Sum.inr ()) he
private theorem eval_splitGammaFormula_iff {Sigma Gamma : Type} [FinAlpha Gamma] (k1 k2 : Nat)
    {h : FinGraph Sigma (Sum (Sum Gamma (Fin (k1 + k2 + finAlphaLen Gamma))) Unit)} :
    forall (phi : MSOFormula Sigma (Sum (Sum Gamma (Fin k2)) Unit)) (rho : Valuation h),
      eval h rho (splitGammaFormula k1 k2 phi) <-> eval (projSplitRight k1 k2 h) { fn := rho.fn, fs := rho.fs } phi
  | .lab _ _, _ | .edge (Sum.inl (Sum.inr _)) _ _, _ | .edge (Sum.inr ()) _ _, _ | .mem _ _, _ => Iff.rfl
  | .edge (Sum.inl (Sum.inl _)) _ _, _ => by
      simp only [splitGammaFormula, eval, eval_conj, eval_samePairCompFormula, projSplitRight]
  | .neg phi, rho => not_congr (eval_splitGammaFormula_iff k1 k2 phi rho)
  | .disj phi psi, rho => or_congr (eval_splitGammaFormula_iff k1 k2 phi rho)
      (eval_splitGammaFormula_iff k1 k2 psi rho)
  | .exNode x phi, rho => exists_congr (fun u => eval_splitGammaFormula_iff k1 k2 phi (rho.updN x u))
  | .exSet X phi, rho => exists_congr (fun S => eval_splitGammaFormula_iff k1 k2 phi (rho.updS X S))

/-- Section 8: the class of MSO-expressible graph relations is closed under intersection. -/
theorem msoExpressibleRel_inter {Sigma Gamma : Type} [FinAlpha Gamma]
    {R1 R2 : AbstractGraph Sigma Gamma -> AbstractGraph Sigma Gamma -> Prop}
    (hR1 : MSOExpressibleRel R1) (hR2 : MSOExpressibleRel R2) :
    MSOExpressibleRel (fun G1 G2 => R1 G1 G2 /\ R2 G1 G2) := by
  cases hR1 with | intro k1 hk1 => cases hk1 with | intro psi1 hpsi1 =>
  cases hR2 with | intro k2 hk2 => cases hk2 with | intro psi2 hpsi2 =>
  let K := k1 + k2 + finAlphaLen Gamma
  let lift1 : Sum (Sum Gamma (Fin k1)) Unit -> Sum (Sum Gamma (Fin K)) Unit
    | Sum.inl (Sum.inl c) => Sum.inl (Sum.inl c)
    | Sum.inl (Sum.inr d) => Sum.inl (Sum.inr (Fin.mk d.val
        (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le d.isLt (Nat.le_add_right k1 k2)) (Nat.le_add_right _ _))))
    | Sum.inr () => Sum.inr ()
  let psi : MSOFormula Sigma (Sum (Sum Gamma (Fin K)) Unit) :=
    conj (noIntraDeltaFormula (Sigma := Sigma) (Gamma := Gamma) K)
      (conj (mapEdge lift1 psi1) (splitGammaFormula k1 k2 psi2))
  have hcl2 : Closed (splitGammaFormula k1 k2 psi2) := And.intro
    (List.eq_nil_iff_forall_not_mem.mpr (fun z hz => by
      have hm := freeF_splitGammaFormula k1 k2 psi2 z hz; rw [hpsi2.1.1] at hm; exact nomatch hm))
    ((freeS_splitGammaFormula k1 k2 psi2).trans hpsi2.1.2)
  refine Exists.intro K (Exists.intro psi (And.intro (closed_conj (closed_noIntraDeltaFormula K)
    (closed_conj (closed_mapEdge lift1 hpsi1.1) hcl2)) (And.intro ?_ ?_)))
  . intro h hev; dsimp only [psi, evalClosed] at hev; rw [eval_conj, eval_conj] at hev
    have hno := (evalClosed_noIntraDelta_iff h).mp hev.1
    cases hpsi1.2.1 (projDeltaGraph lift1 h) ((evalClosed_mapEdge_projDelta lift1 hpsi1.1 h).mp hev.2.1) with
    | intro hp1' hr1 =>
    cases hpsi2.2.1 (projSplitRight k1 k2 h)
      ((eval_splitGammaFormula_iff k1 k2 psi2 (defaultValuation h)).mp hev.2.2) with | intro hp2' hr2 =>
    have hp : IsPairGraph h := hp1'
    have h1eq : Quotient.mk (graphIsoSetoid Sigma Gamma) (dropDeltaComp1 hp) =
        Quotient.mk (graphIsoSetoid Sigma Gamma) (dropDeltaComp1 hp2') :=
      Quotient.sound (s := graphIsoSetoid Sigma Gamma) (Nonempty.intro {
        toFun := fun u => Subtype.mk u.1 u.2, invFun := fun v => Subtype.mk v.1 v.2,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_label := fun _ => rfl,
        map_edge := fun u _ v => Iff.intro (fun he => Or.inl (And.intro (Or.inl (And.intro u.2 v.2)) he))
          (fun h0 => by
            cases h0 with | inl ha => exact ha.2 | inr hb => exact False.elim (hb.1 (Or.inl (And.intro u.2 v.2)))) })
    have h2eq : Quotient.mk (graphIsoSetoid Sigma Gamma) (dropDeltaComp2 hp) =
        Quotient.mk (graphIsoSetoid Sigma Gamma) (dropDeltaComp2 hp2') :=
      Quotient.sound (s := graphIsoSetoid Sigma Gamma) (Nonempty.intro {
        toFun := fun u => Subtype.mk u.1 u.2, invFun := fun v => Subtype.mk v.1 v.2,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_label := fun _ => rfl,
        map_edge := fun u _ v => Iff.intro (fun he => Or.inl (And.intro (Or.inr (And.intro u.2 v.2)) he))
          (fun h0 => by
            cases h0 with | inl ha => exact ha.2 | inr hb => exact False.elim (hb.1 (Or.inr (And.intro u.2 v.2)))) })
    refine Exists.intro hp (And.intro hno (And.intro hr1.2 ?_)); rw [h1eq, h2eq]; exact hr2.2
  . intro G1 G2 hrel
    cases hpsi1.2.2 G1 G2 hrel.1 with | intro h1 hh1 => cases hh1.2 with | intro hp1 hqs1 =>
    cases hpsi2.2.2 G1 G2 hrel.2 with | intro h2 hh2 => cases hh2.2 with | intro hp2 hqs2 =>
    have hno1 := (hpsi1.2.1 h1 hh1.1).2.1; have hno2 := (hpsi2.2.1 h2 hh2.1).2.1
    cases Quotient.exact (s := graphIsoSetoid Sigma Gamma) (hqs1.1.trans hqs2.1.symm) with | intro iso1 =>
    cases Quotient.exact (s := graphIsoSetoid Sigma Gamma) (hqs1.2.trans hqs2.2.symm) with | intro iso2 =>
    have hp1c := isPairGraph_components hp1; have hp2c := isPairGraph_components hp2
    classical
    let eTo : h1.V -> h2.V := fun u => if hu : pairV1 h1 u then (iso1.toFun (Subtype.mk u hu)).1
      else (iso2.toFun (Subtype.mk u (Or.resolve_left (hp1c.2.2.1 u).1 hu))).1
    let eInv : h2.V -> h1.V := fun v => if hv : pairV1 h2 v then (iso1.invFun (Subtype.mk v hv)).1
      else (iso2.invFun (Subtype.mk v (Or.resolve_left (hp2c.2.2.1 v).1 hv))).1
    have heTo1 : forall u (hu : pairV1 h1 u), eTo u = (iso1.toFun (Subtype.mk u hu)).1 := fun u hu => by
      dsimp only [eTo]; simp [hu]
    have heTo2 : forall u (hu : pairV2 h1 u),
        eTo u = (iso2.toFun (Subtype.mk u hu)).1 := fun u hu => by
      have hnu : Not (pairV1 h1 u) := fun h1u => (hp1c.2.2.1 u).2 (And.intro h1u hu)
      dsimp only [eTo]; simp [hnu]
    have he_v1 : forall u, pairV1 h2 (eTo u) <-> pairV1 h1 u := fun u => by
      by_cases hu : pairV1 h1 u
      . rw [heTo1 u hu]; exact Iff.intro (fun _ => hu) (fun _ => (iso1.toFun _).2)
      . rw [heTo2 u (Or.resolve_left (hp1c.2.2.1 u).1 hu)]
        exact Iff.intro (fun hv1 => False.elim ((hp2c.2.2.1 _).2 (And.intro hv1 (iso2.toFun _).2)))
          (fun h0 => False.elim (hu h0))
    have he_v2 : forall u, pairV2 h2 (eTo u) <-> pairV2 h1 u := fun u => by
      by_cases hu : pairV1 h1 u
      . rw [heTo1 u hu]
        exact Iff.intro (fun hv2 => False.elim ((hp2c.2.2.1 _).2 (And.intro (iso1.toFun _).2 hv2)))
          (fun hu2 => False.elim ((hp1c.2.2.1 u).2 (And.intro hu hu2)))
      . rw [heTo2 u (Or.resolve_left (hp1c.2.2.1 u).1 hu)]
        exact Iff.intro (fun _ => Or.resolve_left (hp1c.2.2.1 u).1 hu) (fun _ => (iso2.toFun _).2)
    have he_left : forall u, eInv (eTo u) = u := fun u => by
      by_cases hu : pairV1 h1 u
      . simp only [eTo, eInv, hu, dite_true, (iso1.toFun (Subtype.mk u hu)).2]
        exact congrArg Subtype.val (iso1.left_inv _)
      . have hnv : Not (pairV1 h2 (iso2.toFun (Subtype.mk u (Or.resolve_left (hp1c.2.2.1 u).1 hu))).1) :=
          fun hv1 => (hp2c.2.2.1 _).2 (And.intro hv1 (iso2.toFun _).2)
        simp only [eTo, eInv, hu, hnv, dite_false]; exact congrArg Subtype.val (iso2.left_inv _)
    have he_right : forall v, eTo (eInv v) = v := fun v => by
      by_cases hv : pairV1 h2 v
      . simp only [eTo, eInv, hv, dite_true, (iso1.invFun (Subtype.mk v hv)).2]
        exact congrArg Subtype.val (iso1.right_inv _)
      . have hnu : Not (pairV1 h1 (iso2.invFun (Subtype.mk v (Or.resolve_left (hp2c.2.2.1 v).1 hv))).1) :=
          fun hu1 => (hp1c.2.2.1 _).2 (And.intro hu1 (iso2.invFun _).2)
        simp only [eTo, eInv, hv, hnu, dite_false]; exact congrArg Subtype.val (iso2.right_inv _)
    have he_lab : forall u, h2.label (eTo u) = h1.label u := fun u => by
      by_cases hu : pairV1 h1 u
      . simp only [eTo, hu, dite_true]; exact iso1.map_label _
      . simp only [eTo, hu, dite_false]; exact iso2.map_label _
    let h : FinGraph Sigma (Sum (Sum Gamma (Fin K)) Unit) := {
      V := h1.V, finV := h1.finV, label := h1.label,
      edge := fun u c v => match c with
        | Sum.inl (Sum.inl g) => h1.edge u (Sum.inl (Sum.inl g)) v
        | Sum.inl (Sum.inr d) =>
            if hd1 : d.val < k1 then h1.edge u (Sum.inl (Sum.inr (Fin.mk d.val hd1))) v
            else if hd2 : d.val < k1 + k2 then
              h2.edge (eTo u) (Sum.inl (Sum.inr (Fin.mk (d.val - k1) (by omega)))) (eTo v)
            else Not ((pairV1 h1 u /\ pairV1 h1 v) \/ (pairV2 h1 u /\ pairV2 h1 v)) /\
              h2.edge (eTo u) (Sum.inl (Sum.inl (finAlphaOfFin (Fin.mk (d.val - (k1 + k2))
                (by have := d.isLt; dsimp only [K] at this; omega))))) (eTo v)
        | Sum.inr () => h1.edge u (Sum.inr ()) v
      loopless := fun u c he => match c with
        | Sum.inl (Sum.inl g) => h1.loopless u (Sum.inl (Sum.inl g)) he
        | Sum.inl (Sum.inr _) => by
            dsimp only at he; split at he
            . exact h1.loopless u _ he
            . split at he
              . exact h2.loopless (eTo u) _ he
              . exact h2.loopless (eTo u) _ he.2
        | Sum.inr () => h1.loopless u (Sum.inr ()) he }
    have hno : evalClosed (noIntraDeltaFormula K) h := (evalClosed_noIntraDelta_iff h).mpr (fun u v d hed => by
      dsimp only [h] at hed; split at hed
      . exact hno1 u v (Fin.mk d.val _) hed
      . split at hed
        . have h2n := hno2 (eTo u) (eTo v) (Fin.mk (d.val - k1) _) hed
          exact And.intro (fun h1u => h2n.1 (And.intro ((he_v1 u).mpr h1u.1) ((he_v1 v).mpr h1u.2)))
            (fun h2u => h2n.2 (And.intro ((he_v2 u).mpr h2u.1) ((he_v2 v).mpr h2u.2)))
        . exact And.intro (fun h1u => hed.1 (Or.inl h1u)) (fun h2u => hed.1 (Or.inr h2u)))
    have hev1 : evalClosed (mapEdge lift1 psi1) h :=
      (eval_closed_iff (closed_mapEdge lift1 hpsi1.1) _).mp
        ((mapEdge_eval_iff (f := lift1) (g := h1) (g' := h) id id (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun _ c _ => by cases c with
            | inl c0 => cases c0 with | inl _ => exact Iff.rfl | inr d => dsimp only [lift1, h]; simp [d.isLt]
            | inr u0 => cases u0; exact Iff.rfl) psi1 (defaultValuation h1)).mp hh1.1)
    have hisoR : GraphIso (projSplitRight k1 k2 h) h2 := {
      toFun := eTo
      invFun := eInv
      left_inv := he_left
      right_inv := he_right
      map_label := he_lab
      map_edge := fun u c v => by
        cases c with
        | inr u0 =>
            cases u0
            dsimp only [projSplitRight, h]
            rw [hp1c.2.2.2 u v, hp2c.2.2.2 (eTo u) (eTo v), he_v1 u, he_v2 v]
        | inl c0 =>
            cases c0 with
            | inr d =>
                dsimp only [projSplitRight, h]
                have h1l : Not (k1 + d.val < k1) := by omega
                have h2l : k1 + d.val < k1 + k2 := Nat.add_lt_add_left d.isLt k1
                simp only [h1l, dite_false, h2l, dite_true, Nat.add_sub_cancel_left]
            | inl g =>
                dsimp only [projSplitRight, h]
                have h1l : Not (k1 + k2 + (finAlphaToFin g).val < k1) := by omega
                have h2l : Not (k1 + k2 + (finAlphaToFin g).val < k1 + k2) := by omega
                simp only [h1l, h2l, dite_false, Nat.add_sub_cancel_left, Fin.eta, finAlpha_left_inv]
                by_cases hs : (pairV1 h1 u /\ pairV1 h1 v) \/ (pairV2 h1 u /\ pairV2 h1 v)
                . have hsh : (pairV1 h u /\ pairV1 h v) \/ (pairV2 h u /\ pairV2 h v) := hs
                  have hsame_iff : h1.edge u (Sum.inl (Sum.inl g)) v <->
                      h2.edge (eTo u) (Sum.inl (Sum.inl g)) (eTo v) := by
                    cases hs with
                    | inl hv1 =>
                        rw [heTo1 u hv1.1, heTo1 v hv1.2]
                        exact iso1.map_edge (Subtype.mk u hv1.1) g (Subtype.mk v hv1.2)
                    | inr hv2 =>
                        rw [heTo2 u hv2.1, heTo2 v hv2.2]
                        exact iso2.map_edge (Subtype.mk u hv2.1) g (Subtype.mk v hv2.2)
                  exact Iff.intro
                    (fun h0 => by
                      cases h0 with | inr hb => exact False.elim (hb.1 hsh) | inl ha => exact hsame_iff.mp ha.2)
                    (fun he2 => Or.inl (And.intro hsh (hsame_iff.mpr he2)))
                . exact Iff.intro
                    (fun h0 => by cases h0 with | inl ha => exact False.elim (hs ha.1) | inr hb => exact hb.2.2)
                    (fun he2 => Or.inr (And.intro hs (And.intro hs he2))) }
    have hev2 : evalClosed (splitGammaFormula k1 k2 psi2) h :=
      (eval_splitGammaFormula_iff k1 k2 psi2 (defaultValuation h)).mpr
        ((graphIso_evalClosed_iff hisoR hpsi2.1).mpr hh2.1)
    exact Exists.intro h (And.intro
      ((eval_conj _ _ _).mpr (And.intro hno ((eval_conj _ _ _).mpr (And.intro hev1 hev2))))
      (Exists.intro hp1 hqs1))

/-- Section 8 emptiness equivalence (from Lemma 4.4): an `S`-automaton `A` accepts the empty
string language if and only if its graph language `GL(A)` is empty. -/
theorem sec8_emptiness_iff_gl_emptiness {Sigma Gamma A Q : Type} [FinAlpha A]
    (S : MSOStorageType Sigma Gamma) (aut : SAutomaton S.Theta A Q) :
    (forall w : List A, Not (aut.lang S.toStorageType w)) <->
      (forall g : FinGraph Sigma (Sum Gamma (Option A)), Not (GL S aut g)) :=
  Iff.intro
    (fun hL g hgl => by
      cases hgl with | intro d hd =>
      exact hL (muE d.tr) ((lem4_4_lang_eq S aut (muE d.tr)).mpr
        (Exists.intro g (And.intro (Exists.intro d rfl) (Exists.intro d hd)))))
    (fun hG w hw => by cases (lem4_4_lang_eq S aut w).mp hw with | intro g hg => exact hG g hg.2)

/-! ## Section 5: Concrete Inhabited Non-Vacuity Witnesses -/

/-- Concrete string-like graph witnessing a two-step `TRIV`-behavior over `Bool` (`[true, false]`). -/
def witnessTrivBehGraph : FinGraph Unit (Sum Empty (Option Bool)) where
  V := Fin 3; finV := finListFinSucc 2; label _ := ()
  edge u c v := match c with
    | Sum.inl e => nomatch e
    | Sum.inr a => (u.val = 0 /\ v.val = 1 /\ a = some true) \/ (u.val = 1 /\ v.val = 2 /\ a = some false)
  loopless _ c he := match c with | Sum.inl e => nomatch e | Sum.inr _ => by cases he <;> omega

/-- Explicit `StringLikeDecomp` for `witnessTrivBehGraph` over `trivMSOStorage` and `Bool`. -/
def witnessTrivBehDecomp : StringLikeDecomp trivMSOStorage Bool witnessTrivBehGraph where
  n := 2
  tr := [some true, some false]
  tr_len := rfl
  comp u := u
  comp_nonempty i := Exists.intro i rfl
  gamma_local _ c _ := nomatch c
  ae_bridge u a v := by
    dsimp only [witnessTrivBehGraph]; constructor
    . intro h; cases h with
      | inl h0 => exact Exists.intro (by omega) (by simp [h0.1, h0.2.2])
      | inr h1 => exact Exists.intro (by omega) (by simp [h1.1, h1.2.2])
    . intro h; cases h with | intro hv ha =>
      have hu : u.val < 2 := by have := v.isLt; omega
      cases hu0 : u.val with
      | zero =>
          simp only [hu0, List.getElem_cons_zero] at ha
          exact Or.inl (And.intro rfl (And.intro (by omega) ha))
      | succ k =>
          have hk0 : k = 0 := by omega
          subst hk0
          simp only [hu0, List.getElem_cons_succ, List.getElem_cons_zero] at ha
          exact Or.inr (And.intro rfl (And.intro (by omega) ha))
  init_iso := Nonempty.intro {
    toFun := fun _ => (), invFun := fun _ => Subtype.mk (Fin.mk 0 (by decide)) rfl,
    left_inv := fun u => by cases u with | mk _ hx => exact Subtype.ext hx.symm
    right_inv := fun u => by cases u; rfl
    map_label := fun _ => rfl,
    map_edge := fun u c v => by
      cases c with | inl e => exact nomatch e | inr _ =>
        dsimp only [FinGraph.inducedSubgraph, FinGraph.relabelEdge, witnessTrivBehGraph]
        exact Iff.intro
          (fun h => by have hu := congrArg Fin.val u.2; have hv := congrArg Fin.val v.2; cases h <;> omega)
          (fun h => by cases h with | intro e _ => exact nomatch e) }

/-- Non-vacuity witness: `witnessTrivBehGraph` belongs to `ValidBehGraph trivMSOStorage Bool`. -/
theorem witness_triv_validBehGraph : ValidBehGraph trivMSOStorage Bool witnessTrivBehGraph := by
  refine Exists.intro witnessTrivBehDecomp ((obs5_1_beh_iff trivMSOStorage _ _).mpr
    (Exists.intro [(), ()] (Exists.intro rfl (fun i => ?_))))
  refine (evalClosed_isoFormula_iff trivPairGraph _).mpr (Nonempty.intro ?_)
  have hi_lt : i.val < 2 := i.isLt
  refine {
    toFun := fun u => if (u.1 : Fin 3).val = i.val then false else true
    invFun := fun b => match b with
      | false => Subtype.mk (Fin.mk i.val (by omega)) (Or.inl rfl)
      | true => Subtype.mk (Fin.mk (i.val + 1) (by omega)) (Or.inr rfl)
    left_inv := fun u => by
      cases u with | mk x hx => cases hx with
      | inl h0 =>
          change x.val = i.val at h0
          simp only [h0]; exact Subtype.ext (Fin.ext h0.symm)
      | inr h1 =>
          change x.val = i.val + 1 at h1
          have hne : Not (x.val = i.val) := by omega
          simp only [hne]; exact Subtype.ext (Fin.ext h1.symm)
    right_inv := fun b => by
      cases b
      . exact ite_eq_left_iff.mpr (fun h => False.elim (h rfl))
      . exact ite_eq_right_iff.mpr (fun h => False.elim (Nat.ne_of_gt (Nat.lt_succ_self i.val) h))
    map_label := fun _ => rfl
    map_edge := fun u c v => by
      cases c with
      | inl e => exact nomatch e
      | inr u0 =>
          cases u0
          dsimp only [pairOfConsec, witnessTrivBehGraph, trivPairGraph]
          cases u with | mk x hx => cases v with | mk y hy => cases hx with
          | inl hx0 =>
              change x.val = i.val at hx0
              cases hy with
              | inl hy0 =>
                  change y.val = i.val at hy0
                  simp only [hx0, hy0, ite_true]
                  exact Iff.intro (fun h => by cases h with | intro _ h => cases h <;> omega)
                    (fun h => Bool.noConfusion h.2)
              | inr hy1 =>
                  change y.val = i.val + 1 at hy1
                  have hne : Not (y.val = i.val) := by omega
                  simp only [hx0, hne, ite_true, ite_false]
                  exact Iff.intro (fun _ => And.intro True.intro True.intro) (fun _ => by
                    cases hi0 : i.val with
                    | zero => exact Exists.intro (some true) (Or.inl (And.intro (by omega) (And.intro (by omega) rfl)))
                    | succ k =>
                        have hk0 : k = 0 := by omega
                        exact Exists.intro (some false) (Or.inr (And.intro (by omega) (And.intro (by omega) rfl))))
          | inr hx1 =>
              change x.val = i.val + 1 at hx1
              have hne : Not (x.val = i.val) := by omega
              simp only [hne, ite_false]
              exact Iff.intro (fun h => by
                cases h with | intro _ h =>
                cases hy with
                | inl hy0 => change y.val = i.val at hy0; cases h <;> omega
                | inr hy1 => change y.val = i.val + 1 at hy1; cases h <;> omega)
                (fun h => Bool.noConfusion h.1) }

/-- Concrete `Triv`-automaton accepting every word over `Bool`. -/
def witnessTrivAut : SAutomaton Unit Bool Unit where
  init _ := True; accept _ := True; trans _ _ _ _ := True

/-- Non-vacuity witness: `witnessTrivAut` accepts `[true, false]` on `trivStorage`. -/
theorem witness_triv_sAutAccepts : SAutAccepts trivStorage witnessTrivAut [true, false] :=
  Exists.intro () (Exists.intro () (Exists.intro () (Exists.intro [(some true, ()), (some false, ())]
    (And.intro True.intro (And.intro True.intro (And.intro rfl
      (Exists.intro () (Exists.intro () (And.intro True.intro (And.intro True.intro
        (Exists.intro () (Exists.intro () (And.intro True.intro (And.intro True.intro (And.intro rfl rfl)))))))))))))))

/-- Non-vacuity witness for `P_1 = iterPushdown 1`: concrete push/top/pop/top behavior chain. -/
theorem witness_p1_behaviour :
    Behaviour (iterPushdown 1)
      [PushdownInst.push PushdownSym.alpha (), PushdownInst.top PushdownSym.alpha,
       PushdownInst.pop, PushdownInst.top PushdownSym.gamma] :=
  Exists.intro [(PushdownSym.alpha, ())] (And.intro (Exists.intro () (And.intro True.intro rfl))
    (Exists.intro [(PushdownSym.alpha, ())] (And.intro (And.intro rfl rfl)
      (Exists.intro [] (And.intro (Exists.intro (PushdownSym.alpha, ()) rfl)
        (Exists.intro [] (And.intro (And.intro rfl rfl) True.intro)))))))

/-- Non-vacuity witness for `P_2 = iterPushdown 2`: nested push/top/pop/top behavior chain. -/
theorem witness_p2_behaviour :
    Behaviour (iterPushdown 2)
      [PushdownInst.push PushdownSym.alpha (PushdownInst.push PushdownSym.beta ()),
       PushdownInst.top PushdownSym.alpha, PushdownInst.pop, PushdownInst.top PushdownSym.gamma] :=
  Exists.intro [(PushdownSym.alpha, [(PushdownSym.beta, ())])]
    (And.intro (Exists.intro [(PushdownSym.beta, ())] (And.intro (Exists.intro () (And.intro True.intro rfl)) rfl))
      (Exists.intro [(PushdownSym.alpha, [(PushdownSym.beta, ())])] (And.intro (And.intro rfl rfl)
        (Exists.intro [] (And.intro (Exists.intro (PushdownSym.alpha, [(PushdownSym.beta, ())]) rfl)
          (Exists.intro [] (And.intro (And.intro rfl rfl) True.intro)))))))

/-- Non-vacuity witness for `BarPushdownDecomp` on `P_1` (`trivMSOStorage`) and `P_2`. -/
theorem witness_barPushdown_valid :
    Nonempty (BarPushdownDecomp trivMSOStorage (barPushdownGIn trivMSOStorage)) /\
    evalClosed (iterPushdownMSO 1).phi_c (iterPushdownMSO 1).g_in /\
    evalClosed (iterPushdownMSO 2).phi_c (iterPushdownMSO 2).g_in :=
  And.intro ((evalClosed_barPhiC_iff trivMSOStorage (barPushdownGIn trivMSOStorage)).mp
      (barPushdownGIn_valid trivMSOStorage))
    (And.intro (iterPushdownMSO 1).g_in_valid (iterPushdownMSO 2).g_in_valid)
private def boolAllDFA : FinDFA Bool Unit where
  init := (); step _ _ := (); accept _ := true
private def boolPairPredDFA (p : Prod (Option Bool) (Option Bool) -> Bool) :
    FinDFA (Prod (Option Bool) (Option Bool)) Bool where
  init := true; step st x := st && p x; accept st := st
private theorem dfaRun_boolPairPred_false (p : Prod (Option Bool) (Option Bool) -> Bool) :
    forall w, DFARun (boolPairPredDFA p) false w = false
  | [] => rfl
  | _ :: rest => dfaRun_boolPairPred_false p rest
private theorem dfaAccepts_boolPairPred_iff (p : Prod (Option Bool) (Option Bool) -> Bool) :
    forall w, DFAAccepts (boolPairPredDFA p) w <-> forall x, Membership.mem w x -> p x = true
  | [] => Iff.intro (fun _ _ hx => nomatch hx) (fun _ => rfl)
  | a :: rest => by
      change DFARun (boolPairPredDFA p) (true && p a) rest = true <-> _
      rw [Bool.true_and]
      cases hp : p a with
      | false =>
          rw [dfaRun_boolPairPred_false p rest]
          exact Iff.intro (fun h => False.elim (Bool.noConfusion h))
            (fun hall => by have ha := hall a List.mem_cons_self; rw [hp] at ha; exact False.elim (Bool.noConfusion ha))
      | true =>
          exact (dfaAccepts_boolPairPred_iff p rest).trans (Iff.intro
            (fun h x hx => by cases List.mem_cons.mp hx with | inl heq => subst heq; exact hp | inr hm => exact h x hm)
            (fun h x hx => h x (List.mem_cons_of_mem a hx)))
private def boolPairMatch (f : Bool -> Bool) : Prod (Option Bool) (Option Bool) -> Bool
  | (some a, some b) => b == f a
  | _ => false
private theorem conv2_map_iff (f : Bool -> Bool) :
    forall w : List (Prod (Option Bool) (Option Bool)),
      (forall x, Membership.mem w x -> boolPairMatch f x = true) <->
      exists u v : List Bool, v = u.map f /\ w = conv2 u v
  | [] => Iff.intro (fun _ => Exists.intro [] (Exists.intro [] (And.intro rfl (by simp [conv2]))))
      (fun _ _ hx => nomatch hx)
  | x :: rest => by
      constructor
      . intro hall; have hx := hall x List.mem_cons_self
        cases (conv2_map_iff f rest).mp (fun y hy => hall y (List.mem_cons_of_mem x hy)) with | intro u hu =>
        cases hu with | intro v hv => cases x with | mk o1 o2 => cases o1 with
        | none => cases hx
        | some a => cases o2 with
          | none => cases hx
          | some b =>
              have hb : b = f a := beq_iff_eq.mp hx; subst hb
              exact Exists.intro (a :: u) (Exists.intro (f a :: v)
                (And.intro (congrArg (List.cons (f a)) hv.1) (by rw [hv.2]; simp [conv2])))
      . intro hex; cases hex with | intro u hu => cases hu with | intro v hv =>
        cases u with
        | nil => rw [hv.1] at hv; simp [conv2] at hv
        | cons a u' =>
            rw [hv.1] at hv; simp only [List.map_cons, conv2, List.cons.injEq] at hv
            have hrest := (conv2_map_iff f rest).mpr
              (Exists.intro u' (Exists.intro (u'.map f) (And.intro rfl hv.2.2)))
            intro y hy; cases List.mem_cons.mp hy with
            | inl heq => subst heq; rw [hv.2.1]; simp [boolPairMatch]
            | inr hm => exact hrest y hm

/-- Concrete inhabited `AutomaticStorageType` over `Bool` with identity (`false`) and
bitwise-flip (`true`) instructions. -/
def boolFlipAuto : AutomaticStorageType where
  B := Bool
  finB := inferInstance
  decB := inferInstance
  L_C _ := True
  regC := regLang_of_dfa boolAllDFA (fun w => by
    have hrun : forall (xs : List Bool) (q : Unit), DFARun boolAllDFA q xs = () := by
      intro xs; induction xs with | nil => intro q; cases q; rfl | cons _ _ ih => intro _; exact ih ()
    exact Iff.intro (fun _ => by unfold DFAAccepts; rw [hrun w ()]; rfl) (fun _ => True.intro))
  w_in := [false, true]
  hw_in := True.intro
  Theta := Bool
  finTheta := inferInstance
  decTheta := inferInstance
  instRel t u v := match t with | false => v = u.map id | true => v = u.map not
  regInst t := by
    let f : Bool -> Bool := match t with | false => id | true => not
    refine regLang_of_dfa (boolPairPredDFA (boolPairMatch f)) (fun w => ?_)
    rw [dfaAccepts_boolPairPred_iff (boolPairMatch f) w]
    cases t with
    | false => exact (conv2_map_iff id w).symm
    | true => exact (conv2_map_iff not w).symm
  closedInst _ _ _ _ := And.intro True.intro True.intro

/-- Non-vacuity witness: `boolFlipAuto` is MSO-expressible by Theorem 7.4 and exhibits a concrete
bitwise-flip transition and `conv2` convolution. -/
theorem witness_boolFlipAuto_nonvacuous :
    IsMSOExpressibleStorage boolFlipAuto.toStorageType /\
    boolFlipAuto.toStorageType.m true
      (Subtype.mk [false, true] True.intro) (Subtype.mk [true, false] True.intro) /\
    conv2 [false, true] [true] = [(some false, some true), (some true, none)] :=
  And.intro (thm7_4_automatic_expressible boolFlipAuto) (And.intro rfl (by simp [conv2]))

end PNP.Engelfriet20
