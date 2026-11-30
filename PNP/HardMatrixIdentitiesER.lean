/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HardMatrixIdentitiesERCore

/-!
# Polynomial-Size Extended Resolution & Extended Frege Refutations of Rectangular Matrix Identities

Constructs explicit polynomial-size Tseitin Extended Resolution (`ERProof`) and Cook–Reckhow
Extended Frege (`EFProof`) refutations of the rectangular propositional matrix-inverse contradiction
`rectMatInvF2CNF n` (`A_{(n+1)×n} · B_{n×(n+1)} = I_{n+1}` over `𝔽₂`) via `s`-step adjacent
conditional pivot-bringing column/row swaps and Schur-complement Gaussian elimination
(`schurStepReduction`), building on `HardMatrixIdentitiesERCore` and connecting to Soltys–Cook
(*APAL* 2004), Hrubeš–Tzameret (*SICOMP* 2015), and Tzameret–Cook (*JACM* 2021).
-/

namespace PNP.HardMatrixIdentitiesER

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word RawLit
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing hiding Word liftClause liftFormula
open PNP.ExtendedAndSubstitutionFrege
open PNP.BussFregePHP
open PNP.OptimalProofSystems
open PNP.ExtendedResAndPR
open PNP.HardMatrixIdentitiesIPS
open PNP.HardMatrixIdentitiesF2IPS
open PNP.HardMatrixIdentitiesERCore

private def letBind {α β : Type} (a : α) (f : α → β) : β := f a

private theorem hasXorProd_mono_prod {n : Nat} {st₁ st₂ : RawER n} {z s a b : RawLit}
    (hp : st₁.IsPrefix st₂) (hx : HasXorProdGate st₁ z s a b) :
    (hx.mono hp).prod = hx.prod := rfl

private theorem stepEqWitness_mono_prod {n : Nat} {st₁ st₂ : RawER n}
    {eqLit s' s a b : RawLit} (hp : st₁.IsPrefix st₂)
    (hw : StepEqWitness st₁ eqLit s' s a b) :
    (hw.mono hp).gRhs.prod = hw.gRhs.prod := rfl

private def castStepEq {n : Nat} {st : RawER n}
    {e₁ e₂ s'₁ s'₂ s₁ s₂ a₁ a₂ b₁ b₂ : RawLit}
    (he : e₁ = e₂) (hs' : s'₁ = s'₂) (hs : s₁ = s₂) (ha : a₁ = a₂) (hb : b₁ = b₂)
    (w : StepEqWitness st e₁ s'₁ s₁ a₁ b₁) : StepEqWitness st e₂ s'₂ s₂ a₂ b₂ := by
  subst he; subst hs'; subst hs; subst ha; subst hb; exact w

private def castMux {n : Nat} {st : RawER n}
    {z₁ z₂ sw a b : RawLit} (hz : z₁ = z₂) (g : HasMuxGate st z₁ sw a b) :
    HasMuxGate st z₂ sw a b := by
  subst hz; exact g

private def castXorProd {n : Nat} {st : RawER n}
    {z s₁ s₂ a₁ a₂ b₁ b₂ : RawLit} (hs : s₁ = s₂) (ha : a₁ = a₂) (hb : b₁ = b₂)
    (g : HasXorProdGate st z s₁ a₁ b₁) : HasXorProdGate st z s₂ a₂ b₂ := by
  subst hs; subst ha; subst hb; exact g

private structure StageRaw (r s : Nat) (st : RawER (genMatInvVars (r + 1) (s + 1))) (t : Nat)
    (ht : t < s + 1) where
  wA : Fin (r + 1) → Fin (s + 1) → RawLit
  wB : Fin (s + 1) → Fin (r + 1) → RawLit
  wS : Fin (r + 1) → Fin (r + 1) → Fin (s + 2) → RawLit
  eqW : Fin (r + 1) → Fin (r + 1) → Fin (s + 1) → RawLit
  pCur : RawLit
  invU : RawLit
  hA : ∀ i q, WireLt st (wA i q)
  hB : ∀ q j, WireLt st (wB q j)
  hS : ∀ i j p, WireLt st (wS i j p)
  heqW : ∀ i j q, WireLt st (eqW i j q)
  hpCur : WireLt st pCur
  hinvU : WireLt st invU
  wS_zero : ∀ i j, wS i j ⟨0, Nat.zero_lt_succ (s + 1)⟩ =
    RawLit.ofBase (genVarS i j ⟨0, Nat.zero_lt_succ (s + 1)⟩)
  wS_last : ∀ i j, wS i j (Fin.last (s + 1)) =
    RawLit.ofBase (genVarS i j (Fin.last (s + 1)))
  stepW : ∀ i j q,
    StepEqWitness st (eqW i j q) (wS i j q.succ) (wS i j q.castSucc) (wA i q) (wB q j)
  gpCur : HasAndGate st pCur (wA (Fin.last r) ⟨t, ht⟩) (wB ⟨t, ht⟩ (Fin.last r))
  ginvU : HasAndGate st invU pCur.neg
    (wS (Fin.last r) (Fin.last r) (⟨t, ht⟩ : Fin (s + 1)).castSucc)

private def StageRaw.mono {r s t : Nat} {ht : t < s + 1}
    {st₁ st₂ : RawER (genMatInvVars (r + 1) (s + 1))}
    (hp : st₁.IsPrefix st₂) (W : StageRaw r s st₁ t ht) : StageRaw r s st₂ t ht :=
  { wA := W.wA
    wB := W.wB
    wS := W.wS
    eqW := W.eqW
    pCur := W.pCur
    invU := W.invU
    hA := fun i q => (W.hA i q).mono hp
    hB := fun q j => (W.hB q j).mono hp
    hS := fun i j p => (W.hS i j p).mono hp
    heqW := fun i j q => (W.heqW i j q).mono hp
    hpCur := W.hpCur.mono hp
    hinvU := W.hinvU.mono hp
    wS_zero := W.wS_zero
    wS_last := W.wS_last
    stepW := fun i j q => (W.stepW i j q).mono hp
    gpCur := W.gpCur.mono hp
    ginvU := W.ginvU.mono hp }

private theorem StageRaw.mono_refl {r s t : Nat} {ht : t < s + 1}
    {st : RawER (genMatInvVars (r + 1) (s + 1))} (W : StageRaw r s st t ht) :
    W.mono (.refl st) = W := by
  cases W; rfl

private theorem StageRaw.mono_mono {r s t : Nat} {ht : t < s + 1}
    {st₁ st₂ st₃ : RawER (genMatInvVars (r + 1) (s + 1))}
    (hp₁ : st₁.IsPrefix st₂) (hp₂ : st₂.IsPrefix st₃) (W : StageRaw r s st₁ t ht) :
    (W.mono hp₁).mono hp₂ = W.mono (hp₁.trans hp₂) := by
  cases W; rfl

private structure Stage0EqOut {n : Nat} (st : RawER n) (s' s a b : RawLit) where
  eqLit : RawLit
  wlt : WireLt st eqLit
  wit : StepEqWitness st eqLit s' s a b

private structure Stage0Alloc (r s : Nat) where
  stOut : RawER (genMatInvVars (r + 1) (s + 1))
  len_le : stOut.defs.length ≤ (r + 1) * ((r + 1) * ((s + 1) * 7)) + 2
  stage : StageRaw r s stOut 0 (Nat.zero_lt_succ s)
  hwA : ∀ i q, stage.wA i q = RawLit.ofBase (genVarA i q)
  hwB : ∀ q j, stage.wB q j = RawLit.ofBase (genVarB q j)
  hwS : ∀ i j p, stage.wS i j p = RawLit.ofBase (genVarS i j p)

private def allocStage0 (r s : Nat) : Stage0Alloc r s :=
  let st0 := RawER.empty (genMatInvVars (r + 1) (s + 1))
  let wA : Fin (r + 1) → Fin (s + 1) → RawLit := fun i q => RawLit.ofBase (genVarA i q)
  let wB : Fin (s + 1) → Fin (r + 1) → RawLit := fun q j => RawLit.ofBase (genVarB q j)
  let wS : Fin (r + 1) → Fin (r + 1) → Fin (s + 2) → RawLit :=
    fun i j p => RawLit.ofBase (genVarS i j p)
  letBind (foldRawFin3 7 (r + 1) (r + 1) (s + 1)
    (fun st i j q => Stage0EqOut st (wS i j q.succ) (wS i j q.castSucc) (wA i q) (wB q j))
    (fun hp x => ⟨x.eqLit, x.wlt.mono hp, x.wit.mono hp⟩)
    st0
    (fun i j q st _ =>
      letBind (st.emitStepEq (wS i j q.succ) (wS i j q.castSucc) (wA i q) (wB q j)
        (WireLt.ofBase st _) (WireLt.ofBase st _) (WireLt.ofBase st _) (WireLt.ofBase st _))
      fun se => ⟨se.stOut, se.pref, Nat.le_of_eq se.len, ⟨se.eqLit, se.wlt, se.wit⟩⟩)) fun fEq =>
  let r0 := Fin.last r
  let z0 : Fin (s + 1) := ⟨0, Nat.zero_lt_succ s⟩
  letBind (fEq.stOut.emitAnd (wA r0 z0) (wB z0 r0)
    (WireLt.ofBase _ _) (WireLt.ofBase _ _)) fun sp =>
  letBind (sp.1.1.emitAnd sp.1.2.neg (wS r0 r0 z0.castSucc)
    sp.2.2.2.2.2.neg (WireLt.ofBase _ _)) fun si =>
  have hpAll : fEq.stOut.IsPrefix si.1.1 := sp.2.1.trans si.2.1
  { stOut := si.1.1
    len_le := by
      have h1 := fEq.len_le
      have h2 := sp.2.2.1
      have h3 := si.2.2.1
      dsimp only [st0, RawER.empty, List.length_nil] at h1
      omega
    stage :=
      { wA := wA
        wB := wB
        wS := wS
        eqW := fun i j q => (fEq.vals i j q).eqLit
        pCur := sp.1.2
        invU := si.1.2
        hA := fun _ _ => WireLt.ofBase _ _
        hB := fun _ _ => WireLt.ofBase _ _
        hS := fun _ _ _ => WireLt.ofBase _ _
        heqW := fun i j q => (fEq.vals i j q).wlt.mono hpAll
        hpCur := sp.2.2.2.2.2.mono si.2.1
        hinvU := si.2.2.2.2.2
        wS_zero := fun _ _ => rfl
        wS_last := fun _ _ => rfl
        stepW := fun i j q => (fEq.vals i j q).wit.mono hpAll
        gpCur := sp.2.2.2.2.1.mono si.2.1
        ginvU := si.2.2.2.2.1 }
    hwA := fun _ _ => rfl
    hwB := fun _ _ => rfl
    hwS := fun _ _ _ => rfl }

private structure MuxPairOut {n : Nat} (st : RawER n) (sw x0 x1 : RawLit) where
  z0 : RawLit
  z1 : RawLit
  w0 : WireLt st z0
  w1 : WireLt st z1
  g0 : HasMuxGate st z0 sw x1 x0
  g1 : HasMuxGate st z1 sw x0 x1

private structure SwapCellOut {n : Nat} (st : RawER n) where
  s0 : RawLit
  s2 : RawLit
  a0' : RawLit
  b0' : RawLit
  a1' : RawLit
  b1' : RawLit
  oldP0 : RawLit
  oldP1 : RawLit
  mid : RawLit
  eq0 : RawLit
  eq1 : RawLit
  dOld : RawLit
  dNew : RawLit
  dDiff : RawLit
  newP0 : RawLit
  newP1 : RawLit
  wMid : WireLt st mid
  wEq0 : WireLt st eq0
  wEq1 : WireLt st eq1
  wDiff : WireLt st dDiff
  gMid : HasXorProdGate st mid s0 a0' b0'
  wit0 : StepEqWitness st eq0 mid s0 a0' b0'
  wit1 : StepEqWitness st eq1 s2 mid a1' b1'
  hnp0 : newP0 = gMid.prod
  hnp1 : newP1 = wit1.gRhs.prod
  gOld : HasXorGate st dOld oldP0 oldP1
  gNew : HasXorGate st dNew newP0 newP1
  gDiff : HasXorGate st dDiff dOld dNew

private def SwapCellOut.mono {n : Nat} {st₁ st₂ : RawER n}
    (hp : st₁.IsPrefix st₂)
    (x : SwapCellOut st₁) :
    SwapCellOut st₂ :=
  { s0 := x.s0
    s2 := x.s2
    a0' := x.a0'
    b0' := x.b0'
    a1' := x.a1'
    b1' := x.b1'
    oldP0 := x.oldP0
    oldP1 := x.oldP1
    mid := x.mid
    eq0 := x.eq0
    eq1 := x.eq1
    dOld := x.dOld
    dNew := x.dNew
    dDiff := x.dDiff
    newP0 := x.newP0
    newP1 := x.newP1
    wMid := x.wMid.mono hp
    wEq0 := x.wEq0.mono hp
    wEq1 := x.wEq1.mono hp
    wDiff := x.wDiff.mono hp
    gMid := x.gMid.mono hp
    wit0 := x.wit0.mono hp
    wit1 := x.wit1.mono hp
    hnp0 := x.hnp0
    hnp1 := x.hnp1
    gOld := x.gOld.mono hp
    gNew := x.gNew.mono hp
    gDiff := x.gDiff.mono hp }

private structure SwapWitness (r s : Nat) (st : RawER (genMatInvVars (r + 1) (s + 1)))
    (t : Nat) (ht : t < s) where
  prev : StageRaw r s st t (Nat.lt_succ_of_lt ht)
  next : StageRaw r s st (t + 1) (Nat.succ_lt_succ ht)
  pNext : RawLit
  hpNext : WireLt st pNext
  gpNext : HasAndGate st pNext
    (prev.wA (Fin.last r) ⟨t + 1, Nat.succ_lt_succ ht⟩)
    (prev.wB ⟨t + 1, Nat.succ_lt_succ ht⟩ (Fin.last r))
  gmA0 : ∀ i, HasMuxGate st (next.wA i ⟨t, Nat.lt_succ_of_lt ht⟩) pNext.neg
    (prev.wA i ⟨t + 1, Nat.succ_lt_succ ht⟩) (prev.wA i ⟨t, Nat.lt_succ_of_lt ht⟩)
  gmA1 : ∀ i, HasMuxGate st (next.wA i ⟨t + 1, Nat.succ_lt_succ ht⟩) pNext.neg
    (prev.wA i ⟨t, Nat.lt_succ_of_lt ht⟩) (prev.wA i ⟨t + 1, Nat.succ_lt_succ ht⟩)
  gmB0 : ∀ j, HasMuxGate st (next.wB ⟨t, Nat.lt_succ_of_lt ht⟩ j) pNext.neg
    (prev.wB ⟨t + 1, Nat.succ_lt_succ ht⟩ j) (prev.wB ⟨t, Nat.lt_succ_of_lt ht⟩ j)
  gmB1 : ∀ j, HasMuxGate st (next.wB ⟨t + 1, Nat.succ_lt_succ ht⟩ j) pNext.neg
    (prev.wB ⟨t, Nat.lt_succ_of_lt ht⟩ j) (prev.wB ⟨t + 1, Nat.succ_lt_succ ht⟩ j)
  cells : Fin (r + 1) → Fin (r + 1) → SwapCellOut st
  cs0 : ∀ i j, (cells i j).s0 = prev.wS i j (⟨t, Nat.lt_succ_of_lt ht⟩ : Fin (s + 1)).castSucc
  cs2 : ∀ i j, (cells i j).s2 = prev.wS i j (⟨t + 1, Nat.succ_lt_succ ht⟩ : Fin (s + 1)).succ
  ca0 : ∀ i j, (cells i j).a0' = next.wA i ⟨t, Nat.lt_succ_of_lt ht⟩
  cb0 : ∀ i j, (cells i j).b0' = next.wB ⟨t, Nat.lt_succ_of_lt ht⟩ j
  ca1 : ∀ i j, (cells i j).a1' = next.wA i ⟨t + 1, Nat.succ_lt_succ ht⟩
  cb1 : ∀ i j, (cells i j).b1' = next.wB ⟨t + 1, Nat.succ_lt_succ ht⟩ j
  cop0 : ∀ i j, (cells i j).oldP0 = (prev.stepW i j ⟨t, Nat.lt_succ_of_lt ht⟩).gRhs.prod
  cop1 : ∀ i j, (cells i j).oldP1 = (prev.stepW i j ⟨t + 1, Nat.succ_lt_succ ht⟩).gRhs.prod
  next_t1_cast : ∀ i j,
    next.wS i j (⟨t + 1, Nat.succ_lt_succ ht⟩ : Fin (s + 1)).castSucc = (cells i j).mid
  next_eq0 : ∀ i j, next.eqW i j ⟨t, Nat.lt_succ_of_lt ht⟩ = (cells i j).eq0
  next_eq1 : ∀ i j, next.eqW i j ⟨t + 1, Nat.succ_lt_succ ht⟩ = (cells i j).eq1
  next_eq_other : ∀ i j (q : Fin (s + 1)), q.val ≠ t → q.val ≠ t + 1 →
    next.eqW i j q = prev.eqW i j q

private def SwapWitness.mono {r s t : Nat} {ht : t < s}
    {st₁ st₂ : RawER (genMatInvVars (r + 1) (s + 1))}
    (hp : st₁.IsPrefix st₂) (sw : SwapWitness r s st₁ t ht) : SwapWitness r s st₂ t ht :=
  { prev := sw.prev.mono hp
    next := sw.next.mono hp
    pNext := sw.pNext
    hpNext := sw.hpNext.mono hp
    gpNext := sw.gpNext.mono hp
    gmA0 := fun i => (sw.gmA0 i).mono hp
    gmA1 := fun i => (sw.gmA1 i).mono hp
    gmB0 := fun j => (sw.gmB0 j).mono hp
    gmB1 := fun j => (sw.gmB1 j).mono hp
    cells := fun i j => (sw.cells i j).mono hp
    cs0 := sw.cs0
    cs2 := sw.cs2
    ca0 := sw.ca0
    cb0 := sw.cb0
    ca1 := sw.ca1
    cb1 := sw.cb1
    cop0 := fun i j => (sw.cop0 i j).trans (stepEqWitness_mono_prod hp _).symm
    cop1 := fun i j => (sw.cop1 i j).trans (stepEqWitness_mono_prod hp _).symm
    next_t1_cast := sw.next_t1_cast
    next_eq0 := sw.next_eq0
    next_eq1 := sw.next_eq1
    next_eq_other := sw.next_eq_other }

private def swapStepGates (r : Nat) : Nat :=
  1 + (r + 1) * 6 + (r + 1) * 6 + (r + 1) * ((r + 1) * 27) + 2

private structure SwapOneAlloc (r s : Nat) (st₀ : RawER (genMatInvVars (r + 1) (s + 1)))
    (t : Nat) (ht : t < s) (W : StageRaw r s st₀ t (Nat.lt_succ_of_lt ht)) where
  stOut : RawER (genMatInvVars (r + 1) (s + 1))
  pref : st₀.IsPrefix stOut
  len_le : stOut.defs.length ≤ st₀.defs.length + swapStepGates r
  wit : SwapWitness r s stOut t ht
  wit_prev : wit.prev = W.mono pref

private def emitMuxPair {n : Nat} (st : RawER n) (sw x0 x1 : RawLit)
    (hsw : WireLt st sw) (hx0 : WireLt st x0) (hx1 : WireLt st x1) :
    FoldRawStep st 6 (fun st' => MuxPairOut st' sw x0 x1) :=
  let m0 := st.emitMux sw x1 x0 hsw hx1 hx0
  let m1 := m0.stOut.emitMux sw x0 x1 (hsw.mono m0.pref) (hx0.mono m0.pref) (hx1.mono m0.pref)
  ⟨m1.stOut, m0.pref.trans m1.pref,
   by have := m0.len; have := m1.len; omega,
   ⟨m0.z, m1.z, m0.wlt.mono m1.pref, m1.wlt, m0.gate.mono m1.pref, m1.gate⟩⟩

private def emitSwapCell {n : Nat} (st : RawER n)
    (s0 s2 a0' b0' a1' b1' oldP0 oldP1 : RawLit)
    (hs0 : WireLt st s0) (hs2 : WireLt st s2)
    (ha0 : WireLt st a0') (hb0 : WireLt st b0')
    (ha1 : WireLt st a1') (hb1 : WireLt st b1')
    (ho0 : WireLt st oldP0) (ho1 : WireLt st oldP1) :
    FoldRawStep st 27 (fun st' =>
      { c : SwapCellOut st' //
        c.s0 = s0 ∧ c.s2 = s2 ∧ c.a0' = a0' ∧ c.b0' = b0' ∧
        c.a1' = a1' ∧ c.b1' = b1' ∧ c.oldP0 = oldP0 ∧ c.oldP1 = oldP1 }) :=
  letBind (st.emitXorProd s0 a0' b0' hs0 ha0 hb0) fun sMid =>
  have hp1 : st.IsPrefix sMid.stOut := sMid.pref
  letBind (sMid.stOut.emitStepEq sMid.z s0 a0' b0'
    sMid.wlt (hs0.mono hp1) (ha0.mono hp1) (hb0.mono hp1)) fun sEq0 =>
  have hp2 : st.IsPrefix sEq0.stOut := hp1.trans sEq0.pref
  letBind (sEq0.stOut.emitStepEq s2 sMid.z a1' b1'
    (hs2.mono hp2) (sMid.wlt.mono sEq0.pref) (ha1.mono hp2) (hb1.mono hp2)) fun sEq1 =>
  have hp3 : st.IsPrefix sEq1.stOut := hp2.trans sEq1.pref
  letBind (sEq1.stOut.emitXor oldP0 oldP1 (ho0.mono hp3) (ho1.mono hp3)) fun sDOld =>
  have hNew0 : WireLt sDOld.stOut sMid.gate.prod :=
    sMid.gate.gProd.bounds.2.2.1.mono (sEq0.pref.trans (sEq1.pref.trans sDOld.pref))
  have hNew1 : WireLt sDOld.stOut sEq1.wit.gRhs.prod :=
    sEq1.wit.gRhs.gProd.bounds.2.2.1.mono sDOld.pref
  letBind (sDOld.stOut.emitXor sMid.gate.prod sEq1.wit.gRhs.prod hNew0 hNew1) fun sDNew =>
  letBind (sDNew.stOut.emitXor sDOld.z sDNew.z (sDOld.wlt.mono sDNew.pref) sDNew.wlt) fun sDDiff =>
  have hpTail : sEq1.stOut.IsPrefix sDDiff.stOut := sDOld.pref.trans (sDNew.pref.trans sDDiff.pref)
  have hpFromMid : sMid.stOut.IsPrefix sDDiff.stOut := sEq0.pref.trans (sEq1.pref.trans hpTail)
  have hpFromEq0 : sEq0.stOut.IsPrefix sDDiff.stOut := sEq1.pref.trans hpTail
  ⟨sDDiff.stOut,
   sMid.pref.trans hpFromMid,
   by
     have := sMid.len; have := sEq0.len; have := sEq1.len
     have := sDOld.len; have := sDNew.len; have := sDDiff.len
     omega,
   ⟨{ s0 := s0
      s2 := s2
      a0' := a0'
      b0' := b0'
      a1' := a1'
      b1' := b1'
      oldP0 := oldP0
      oldP1 := oldP1
      mid := sMid.z
      eq0 := sEq0.eqLit
      eq1 := sEq1.eqLit
      dOld := sDOld.z
      dNew := sDNew.z
      dDiff := sDDiff.z
      newP0 := sMid.gate.prod
      newP1 := sEq1.wit.gRhs.prod
      wMid := sMid.wlt.mono hpFromMid
      wEq0 := sEq0.wlt.mono hpFromEq0
      wEq1 := sEq1.wlt.mono hpTail
      wDiff := sDDiff.wlt
      gMid := sMid.gate.mono hpFromMid
      wit0 := sEq0.wit.mono hpFromEq0
      wit1 := sEq1.wit.mono hpTail
      hnp0 := (hasXorProd_mono_prod hpFromMid sMid.gate).symm
      hnp1 := (stepEqWitness_mono_prod hpTail sEq1.wit).symm
      gOld := sDOld.gate.mono (sDNew.pref.trans sDDiff.pref)
      gNew := sDNew.gate.mono sDDiff.pref
      gDiff := sDDiff.gate },
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

private def mkSwapStepW {r s t : Nat} (ht : t < s)
    {st₀ stC stFinal : RawER (genMatInvVars (r + 1) (s + 1))}
    (W : StageRaw r s st₀ t (Nat.lt_succ_of_lt ht))
    (hpAll : st₀.IsPrefix stFinal) (hpTail : stC.IsPrefix stFinal)
    (wA' : Fin (r + 1) → Fin (s + 1) → RawLit)
    (wB' : Fin (s + 1) → Fin (r + 1) → RawLit)
    (hwA'_other : ∀ i (q : Fin (s + 1)),
      q ≠ ⟨t, Nat.lt_succ_of_lt ht⟩ → q ≠ ⟨t + 1, Nat.succ_lt_succ ht⟩ → wA' i q = W.wA i q)
    (hwB'_other : ∀ (q : Fin (s + 1)) j,
      q ≠ ⟨t, Nat.lt_succ_of_lt ht⟩ → q ≠ ⟨t + 1, Nat.succ_lt_succ ht⟩ → wB' q j = W.wB q j)
    (cellsC : Fin (r + 1) → Fin (r + 1) → SwapCellOut stC)
    (hcs0 : ∀ i j, (cellsC i j).s0 = W.wS i j (⟨t, Nat.lt_succ_of_lt ht⟩ : Fin (s + 1)).castSucc)
    (hcs2 : ∀ i j, (cellsC i j).s2 = W.wS i j (⟨t + 1, Nat.succ_lt_succ ht⟩ : Fin (s + 1)).succ)
    (hca0 : ∀ i j, (cellsC i j).a0' = wA' i ⟨t, Nat.lt_succ_of_lt ht⟩)
    (hcb0 : ∀ i j, (cellsC i j).b0' = wB' ⟨t, Nat.lt_succ_of_lt ht⟩ j)
    (hca1 : ∀ i j, (cellsC i j).a1' = wA' i ⟨t + 1, Nat.succ_lt_succ ht⟩)
    (hcb1 : ∀ i j, (cellsC i j).b1' = wB' ⟨t + 1, Nat.succ_lt_succ ht⟩ j)
    (wS' : Fin (r + 1) → Fin (r + 1) → Fin (s + 2) → RawLit)
    (eqW' : Fin (r + 1) → Fin (r + 1) → Fin (s + 1) → RawLit)
    (hwS'_eq : ∀ i j p, wS' i j p =
      if p = (⟨t, Nat.lt_succ_of_lt ht⟩ : Fin (s + 1)).succ then (cellsC i j).mid else W.wS i j p)
    (heqW'_eq : ∀ i j q, eqW' i j q =
      if q = ⟨t, Nat.lt_succ_of_lt ht⟩ then (cellsC i j).eq0
      else if q = ⟨t + 1, Nat.succ_lt_succ ht⟩ then (cellsC i j).eq1 else W.eqW i j q)
    (i j : Fin (r + 1)) (q : Fin (s + 1)) :
    StepEqWitness stFinal (eqW' i j q) (wS' i j q.succ) (wS' i j q.castSucc)
      (wA' i q) (wB' q j) :=
  if hq0 : q = ⟨t, Nat.lt_succ_of_lt ht⟩ then
    have hne0 : q.castSucc ≠ (⟨t, Nat.lt_succ_of_lt ht⟩ : Fin (s + 1)).succ := fun h => by
      have hv := congrArg Fin.val h
      have hqv : q.val = t := congrArg Fin.val hq0
      simp only [Fin.val_castSucc, Fin.val_succ] at hv; omega
    have hs_succ : (cellsC i j).mid = wS' i j q.succ := by
      rw [hwS'_eq, hq0]; simp only [↓reduceIte]
    have hs_cast : (cellsC i j).s0 = wS' i j q.castSucc := by
      rw [hwS'_eq, ite_eq_right_iff.mpr fun h => absurd h hne0, hcs0 i j, hq0]
    have ha_0 : (cellsC i j).a0' = wA' i q := by rw [hca0 i j, hq0]
    have hb_0 : (cellsC i j).b0' = wB' q j := by rw [hcb0 i j, hq0]
    have heq_0 : (cellsC i j).eq0 = eqW' i j q := by
      rw [heqW'_eq, hq0]; simp only [↓reduceIte]
    castStepEq heq_0 hs_succ hs_cast ha_0 hb_0 ((cellsC i j).wit0.mono hpTail)
  else if hq1 : q = ⟨t + 1, Nat.succ_lt_succ ht⟩ then
    have ht1_cast : q.castSucc = (⟨t, Nat.lt_succ_of_lt ht⟩ : Fin (s + 1)).succ := Fin.ext (by
      have hqv : q.val = t + 1 := congrArg Fin.val hq1
      change q.val = t + 1; exact hqv)
    have hne2 : q.succ ≠ (⟨t, Nat.lt_succ_of_lt ht⟩ : Fin (s + 1)).succ := fun h => by
      have hv : q.val + 1 = t + 1 := congrArg Fin.val h
      have hqv : q.val = t + 1 := congrArg Fin.val hq1
      omega
    have hs_succ : (cellsC i j).s2 = wS' i j q.succ := by
      rw [hwS'_eq, ite_eq_right_iff.mpr fun h => absurd h hne2, hcs2 i j, hq1]
    have hs_cast : (cellsC i j).mid = wS' i j q.castSucc := by
      rw [hwS'_eq, ht1_cast]; simp only [↓reduceIte]
    have ha_1 : (cellsC i j).a1' = wA' i q := by rw [hca1 i j, hq1]
    have hb_1 : (cellsC i j).b1' = wB' q j := by rw [hcb1 i j, hq1]
    have heq_1 : (cellsC i j).eq1 = eqW' i j q := by
      rw [heqW'_eq, ite_eq_right_iff.mpr fun h => absurd h hq0, hq1]; simp only [↓reduceIte]
    castStepEq heq_1 hs_succ hs_cast ha_1 hb_1 ((cellsC i j).wit1.mono hpTail)
  else
    have hne_s : q.succ ≠ (⟨t, Nat.lt_succ_of_lt ht⟩ : Fin (s + 1)).succ := fun h =>
      hq0 (Fin.ext (by
        have hv : q.val + 1 = t + 1 := congrArg Fin.val h
        change q.val = t; omega))
    have hne_c : q.castSucc ≠ (⟨t, Nat.lt_succ_of_lt ht⟩ : Fin (s + 1)).succ := fun h =>
      hq1 (Fin.ext (by
        have hv : q.val = t + 1 := congrArg Fin.val h
        change q.val = t + 1; exact hv))
    have hs_succ : W.wS i j q.succ = wS' i j q.succ := by
      rw [hwS'_eq, ite_eq_right_iff.mpr fun h => absurd h hne_s]
    have hs_cast : W.wS i j q.castSucc = wS' i j q.castSucc := by
      rw [hwS'_eq, ite_eq_right_iff.mpr fun h => absurd h hne_c]
    have ha : W.wA i q = wA' i q := (hwA'_other i q hq0 hq1).symm
    have hb : W.wB q j = wB' q j := (hwB'_other q j hq0 hq1).symm
    have heq : W.eqW i j q = eqW' i j q := by
      rw [heqW'_eq, ite_eq_right_iff.mpr fun h => absurd h hq0,
        ite_eq_right_iff.mpr fun h => absurd h hq1]
    castStepEq heq hs_succ hs_cast ha hb ((W.stepW i j q).mono hpAll)

private def mkSwapNextStage {r s t : Nat} (ht : t < s)
    {st₀ stB stC stP' stFinal : RawER (genMatInvVars (r + 1) (s + 1))}
    (W : StageRaw r s st₀ t (Nat.lt_succ_of_lt ht))
    (hpAll : st₀.IsPrefix stFinal) (hpB : stB.IsPrefix stFinal)
    (hpTail : stC.IsPrefix stFinal) (hpI' : stP'.IsPrefix stFinal)
    (wA' : Fin (r + 1) → Fin (s + 1) → RawLit)
    (wB' : Fin (s + 1) → Fin (r + 1) → RawLit)
    (hwA'_other : ∀ i (q : Fin (s + 1)),
      q ≠ ⟨t, Nat.lt_succ_of_lt ht⟩ → q ≠ ⟨t + 1, Nat.succ_lt_succ ht⟩ → wA' i q = W.wA i q)
    (hwB'_other : ∀ (q : Fin (s + 1)) j,
      q ≠ ⟨t, Nat.lt_succ_of_lt ht⟩ → q ≠ ⟨t + 1, Nat.succ_lt_succ ht⟩ → wB' q j = W.wB q j)
    (hwA'_fB : ∀ i q, WireLt stB (wA' i q))
    (hwB'_fB : ∀ q j, WireLt stB (wB' q j))
    (cellsC : Fin (r + 1) → Fin (r + 1) → SwapCellOut stC)
    (hcs0 : ∀ i j, (cellsC i j).s0 = W.wS i j (⟨t, Nat.lt_succ_of_lt ht⟩ : Fin (s + 1)).castSucc)
    (hcs2 : ∀ i j, (cellsC i j).s2 = W.wS i j (⟨t + 1, Nat.succ_lt_succ ht⟩ : Fin (s + 1)).succ)
    (hca0 : ∀ i j, (cellsC i j).a0' = wA' i ⟨t, Nat.lt_succ_of_lt ht⟩)
    (hcb0 : ∀ i j, (cellsC i j).b0' = wB' ⟨t, Nat.lt_succ_of_lt ht⟩ j)
    (hca1 : ∀ i j, (cellsC i j).a1' = wA' i ⟨t + 1, Nat.succ_lt_succ ht⟩)
    (hcb1 : ∀ i j, (cellsC i j).b1' = wB' ⟨t + 1, Nat.succ_lt_succ ht⟩ j)
    (wS' : Fin (r + 1) → Fin (r + 1) → Fin (s + 2) → RawLit)
    (eqW' : Fin (r + 1) → Fin (r + 1) → Fin (s + 1) → RawLit)
    (hwS'_eq : ∀ i j p, wS' i j p =
      if p = (⟨t, Nat.lt_succ_of_lt ht⟩ : Fin (s + 1)).succ then (cellsC i j).mid else W.wS i j p)
    (heqW'_eq : ∀ i j q, eqW' i j q =
      if q = ⟨t, Nat.lt_succ_of_lt ht⟩ then (cellsC i j).eq0
      else if q = ⟨t + 1, Nat.succ_lt_succ ht⟩ then (cellsC i j).eq1 else W.eqW i j q)
    (hwS'_fC : ∀ i j p, WireLt stC (wS' i j p))
    (pCur' invU' : RawLit)
    (gpCur'0 : HasAndGate stP' pCur' (wA' (Fin.last r) ⟨t + 1, Nat.succ_lt_succ ht⟩)
      (wB' ⟨t + 1, Nat.succ_lt_succ ht⟩ (Fin.last r)))
    (hpCur'0 : WireLt stP' pCur')
    (ginvU'0 : HasAndGate stFinal invU' pCur'.neg
      (wS' (Fin.last r) (Fin.last r) (⟨t + 1, Nat.succ_lt_succ ht⟩ : Fin (s + 1)).castSucc))
    (hinvU'0 : WireLt stFinal invU') :
    StageRaw r s stFinal (t + 1) (Nat.succ_lt_succ ht) :=
  { wA := wA'
    wB := wB'
    wS := wS'
    eqW := eqW'
    pCur := pCur'
    invU := invU'
    hA := fun i q => (hwA'_fB i q).mono hpB
    hB := fun q j => (hwB'_fB q j).mono hpB
    hS := fun i j p => (hwS'_fC i j p).mono hpTail
    heqW := fun i j q => by
      rw [heqW'_eq]
      split_ifs
      · exact (cellsC i j).wEq0.mono hpTail
      · exact (cellsC i j).wEq1.mono hpTail
      · exact (W.heqW i j q).mono hpAll
    hpCur := hpCur'0.mono hpI'
    hinvU := hinvU'0
    wS_zero := fun i j => by
      have hne : (⟨0, Nat.zero_lt_succ (s + 1)⟩ : Fin (s + 2)) ≠
          (⟨t, Nat.lt_succ_of_lt ht⟩ : Fin (s + 1)).succ := fun h => by
        have hv := congrArg Fin.val h; simp only [Fin.val_succ] at hv; omega
      rw [hwS'_eq, ite_eq_right_iff.mpr fun h => absurd h hne]; exact W.wS_zero i j
    wS_last := fun i j => by
      have hne : Fin.last (s + 1) ≠ (⟨t, Nat.lt_succ_of_lt ht⟩ : Fin (s + 1)).succ := fun h => by
        have hv := congrArg Fin.val h; simp only [Fin.last, Fin.val_succ] at hv; omega
      rw [hwS'_eq, ite_eq_right_iff.mpr fun h => absurd h hne]; exact W.wS_last i j
    stepW := mkSwapStepW ht W hpAll hpTail wA' wB' hwA'_other hwB'_other
      cellsC hcs0 hcs2 hca0 hcb0 hca1 hcb1 wS' eqW' hwS'_eq heqW'_eq
    gpCur := gpCur'0.mono hpI'
    ginvU := ginvU'0 }

private def mkSwapWitness {r s t : Nat} (ht : t < s)
    {st₀ stSp stA stB stC stFinal : RawER (genMatInvVars (r + 1) (s + 1))}
    (W : StageRaw r s st₀ t (Nat.lt_succ_of_lt ht))
    (nextStage : StageRaw r s stFinal (t + 1) (Nat.succ_lt_succ ht))
    (hpAll : st₀.IsPrefix stFinal) (hpSp : stSp.IsPrefix stFinal)
    (hpA : stA.IsPrefix stFinal) (hpB : stB.IsPrefix stFinal)
    (hpTail : stC.IsPrefix stFinal)
    (pNext : RawLit) (hpNext0 : WireLt stSp pNext)
    (gpNext0 : HasAndGate stSp pNext (W.wA (Fin.last r) ⟨t + 1, Nat.succ_lt_succ ht⟩)
      (W.wB ⟨t + 1, Nat.succ_lt_succ ht⟩ (Fin.last r)))
    (gA0 : ∀ i, HasMuxGate stA (nextStage.wA i ⟨t, Nat.lt_succ_of_lt ht⟩) pNext.neg
      (W.wA i ⟨t + 1, Nat.succ_lt_succ ht⟩) (W.wA i ⟨t, Nat.lt_succ_of_lt ht⟩))
    (gA1 : ∀ i, HasMuxGate stA (nextStage.wA i ⟨t + 1, Nat.succ_lt_succ ht⟩) pNext.neg
      (W.wA i ⟨t, Nat.lt_succ_of_lt ht⟩) (W.wA i ⟨t + 1, Nat.succ_lt_succ ht⟩))
    (gB0 : ∀ j, HasMuxGate stB (nextStage.wB ⟨t, Nat.lt_succ_of_lt ht⟩ j) pNext.neg
      (W.wB ⟨t + 1, Nat.succ_lt_succ ht⟩ j) (W.wB ⟨t, Nat.lt_succ_of_lt ht⟩ j))
    (gB1 : ∀ j, HasMuxGate stB (nextStage.wB ⟨t + 1, Nat.succ_lt_succ ht⟩ j) pNext.neg
      (W.wB ⟨t, Nat.lt_succ_of_lt ht⟩ j) (W.wB ⟨t + 1, Nat.succ_lt_succ ht⟩ j))
    (cellsC : Fin (r + 1) → Fin (r + 1) → SwapCellOut stC)
    (hcs0 : ∀ i j, (cellsC i j).s0 = W.wS i j (⟨t, Nat.lt_succ_of_lt ht⟩ : Fin (s + 1)).castSucc)
    (hcs2 : ∀ i j, (cellsC i j).s2 = W.wS i j (⟨t + 1, Nat.succ_lt_succ ht⟩ : Fin (s + 1)).succ)
    (hca0 : ∀ i j, (cellsC i j).a0' = nextStage.wA i ⟨t, Nat.lt_succ_of_lt ht⟩)
    (hcb0 : ∀ i j, (cellsC i j).b0' = nextStage.wB ⟨t, Nat.lt_succ_of_lt ht⟩ j)
    (hca1 : ∀ i j, (cellsC i j).a1' = nextStage.wA i ⟨t + 1, Nat.succ_lt_succ ht⟩)
    (hcb1 : ∀ i j, (cellsC i j).b1' = nextStage.wB ⟨t + 1, Nat.succ_lt_succ ht⟩ j)
    (hcop0 : ∀ i j, (cellsC i j).oldP0 = (W.stepW i j ⟨t, Nat.lt_succ_of_lt ht⟩).gRhs.prod)
    (hcop1 : ∀ i j, (cellsC i j).oldP1 = (W.stepW i j ⟨t + 1, Nat.succ_lt_succ ht⟩).gRhs.prod)
    (hmid : ∀ i j,
      nextStage.wS i j (⟨t + 1, Nat.succ_lt_succ ht⟩ : Fin (s + 1)).castSucc = (cellsC i j).mid)
    (heq0 : ∀ i j, nextStage.eqW i j ⟨t, Nat.lt_succ_of_lt ht⟩ = (cellsC i j).eq0)
    (heq1 : ∀ i j, nextStage.eqW i j ⟨t + 1, Nat.succ_lt_succ ht⟩ = (cellsC i j).eq1)
    (heqOther : ∀ i j (q : Fin (s + 1)), q.val ≠ t → q.val ≠ t + 1 →
      nextStage.eqW i j q = W.eqW i j q) :
    SwapWitness r s stFinal t ht :=
  { prev := W.mono hpAll
    next := nextStage
    pNext := pNext
    hpNext := hpNext0.mono hpSp
    gpNext := gpNext0.mono hpSp
    gmA0 := fun i => (gA0 i).mono hpA
    gmA1 := fun i => (gA1 i).mono hpA
    gmB0 := fun j => (gB0 j).mono hpB
    gmB1 := fun j => (gB1 j).mono hpB
    cells := fun i j => (cellsC i j).mono hpTail
    cs0 := hcs0
    cs2 := hcs2
    ca0 := hca0
    cb0 := hcb0
    ca1 := hca1
    cb1 := hcb1
    cop0 := fun i j => (hcop0 i j).trans (stepEqWitness_mono_prod hpAll (W.stepW i j _)).symm
    cop1 := fun i j => (hcop1 i j).trans (stepEqWitness_mono_prod hpAll (W.stepW i j _)).symm
    next_t1_cast := hmid
    next_eq0 := heq0
    next_eq1 := heq1
    next_eq_other := heqOther }

private def allocSwapOne (r s t : Nat) (ht : t < s)
    (st₀ : RawER (genMatInvVars (r + 1) (s + 1)))
    (W : StageRaw r s st₀ t (Nat.lt_succ_of_lt ht)) : SwapOneAlloc r s st₀ t ht W :=
  let r0 := Fin.last r
  let t0 : Fin (s + 1) := ⟨t, Nat.lt_succ_of_lt ht⟩
  let t1 : Fin (s + 1) := ⟨t + 1, Nat.succ_lt_succ ht⟩
  have ht10 : t1 ≠ t0 := fun h => by
    have hv := congrArg Fin.val h; dsimp only [t0, t1] at hv; omega
  have ht1_cast_eq : t1.castSucc = t0.succ := Fin.ext (by simp only [t0, t1, Fin.val_castSucc, Fin.val_succ])
  letBind (st₀.emitAnd (W.wA r0 t1) (W.wB t1 r0) (W.hA r0 t1) (W.hB t1 r0)) fun sp =>
  let pNext := sp.1.2
  let sw := pNext.neg
  have hsw_sp : WireLt sp.1.1 sw := sp.2.2.2.2.2.neg
  letBind (foldRawFin 6 (r + 1)
    (fun st i => MuxPairOut st sw (W.wA i t0) (W.wA i t1))
    (fun hp x => ⟨x.z0, x.z1, x.w0.mono hp, x.w1.mono hp, x.g0.mono hp, x.g1.mono hp⟩)
    sp.1.1
    (fun i st hp =>
      have hp0 : st₀.IsPrefix st := sp.2.1.trans hp
      emitMuxPair st sw (W.wA i t0) (W.wA i t1)
        (hsw_sp.mono hp) ((W.hA i t0).mono hp0) ((W.hA i t1).mono hp0))) fun fA =>
  letBind (foldRawFin 6 (r + 1)
    (fun st j => MuxPairOut st sw (W.wB t0 j) (W.wB t1 j))
    (fun hp x => ⟨x.z0, x.z1, x.w0.mono hp, x.w1.mono hp, x.g0.mono hp, x.g1.mono hp⟩)
    fA.stOut
    (fun j st hp =>
      have hpSp : sp.1.1.IsPrefix st := fA.pref.trans hp
      have hp0 : st₀.IsPrefix st := sp.2.1.trans hpSp
      emitMuxPair st sw (W.wB t0 j) (W.wB t1 j)
        (hsw_sp.mono hpSp) ((W.hB t0 j).mono hp0) ((W.hB t1 j).mono hp0))) fun fB =>
  let wA' : Fin (r + 1) → Fin (s + 1) → RawLit := fun i q =>
    if q = t0 then (fA.vals i).z0 else if q = t1 then (fA.vals i).z1 else W.wA i q
  let wB' : Fin (s + 1) → Fin (r + 1) → RawLit := fun q j =>
    if q = t0 then (fB.vals j).z0 else if q = t1 then (fB.vals j).z1 else W.wB q j
  have hwA'_fB : ∀ i q, WireLt fB.stOut (wA' i q) := fun i q => by
    dsimp only [wA']
    split_ifs
    · exact (fA.vals i).w0.mono fB.pref
    · exact (fA.vals i).w1.mono fB.pref
    · exact (W.hA i q).mono (sp.2.1.trans (fA.pref.trans fB.pref))
  have hwB'_fB : ∀ q j, WireLt fB.stOut (wB' q j) := fun q j => by
    dsimp only [wB']
    split_ifs
    · exact (fB.vals j).w0
    · exact (fB.vals j).w1
    · exact (W.hB q j).mono (sp.2.1.trans (fA.pref.trans fB.pref))
  have hp0_fB : st₀.IsPrefix fB.stOut := sp.2.1.trans (fA.pref.trans fB.pref)
  letBind (foldRawFin2 27 (r + 1) (r + 1)
    (fun st i j =>
      { c : SwapCellOut st //
        c.s0 = W.wS i j t0.castSucc ∧ c.s2 = W.wS i j t1.succ ∧
        c.a0' = wA' i t0 ∧ c.b0' = wB' t0 j ∧
        c.a1' = wA' i t1 ∧ c.b1' = wB' t1 j ∧
        c.oldP0 = (W.stepW i j t0).gRhs.prod ∧
        c.oldP1 = (W.stepW i j t1).gRhs.prod })
    (fun hp x => ⟨x.1.mono hp, x.2⟩)
    fB.stOut
    (fun i j st hp =>
      have hp0 : st₀.IsPrefix st := hp0_fB.trans hp
      emitSwapCell st
        (W.wS i j t0.castSucc) (W.wS i j t1.succ)
        (wA' i t0) (wB' t0 j) (wA' i t1) (wB' t1 j)
        (W.stepW i j t0).gRhs.prod (W.stepW i j t1).gRhs.prod
        ((W.hS i j t0.castSucc).mono hp0) ((W.hS i j t1.succ).mono hp0)
        ((hwA'_fB i t0).mono hp) ((hwB'_fB t0 j).mono hp)
        ((hwA'_fB i t1).mono hp) ((hwB'_fB t1 j).mono hp)
        ((W.stepW i j t0).gRhs.gProd.bounds.2.2.1.mono hp0)
        ((W.stepW i j t1).gRhs.gProd.bounds.2.2.1.mono hp0))) fun fC =>
  let wS' : Fin (r + 1) → Fin (r + 1) → Fin (s + 2) → RawLit := fun i j p =>
    if p = t0.succ then (fC.vals i j).1.mid else W.wS i j p
  let eqW' : Fin (r + 1) → Fin (r + 1) → Fin (s + 1) → RawLit := fun i j q =>
    if q = t0 then (fC.vals i j).1.eq0 else if q = t1 then (fC.vals i j).1.eq1 else W.eqW i j q
  have hwS'_fC : ∀ i j p, WireLt fC.stOut (wS' i j p) := fun i j p => by
    dsimp only [wS']
    split_ifs
    · exact (fC.vals i j).1.wMid
    · exact (W.hS i j p).mono (hp0_fB.trans fC.pref)
  letBind (fC.stOut.emitAnd (wA' r0 t1) (wB' t1 r0)
    ((hwA'_fB r0 t1).mono fC.pref) ((hwB'_fB t1 r0).mono fC.pref)) fun sp' =>
  letBind (sp'.1.1.emitAnd sp'.1.2.neg (wS' r0 r0 t1.castSucc)
    sp'.2.2.2.2.2.neg ((hwS'_fC r0 r0 t1.castSucc).mono sp'.2.1)) fun si' =>
  have hpTail : fC.stOut.IsPrefix si'.1.1 := sp'.2.1.trans si'.2.1
  have hpB : fB.stOut.IsPrefix si'.1.1 := fC.pref.trans hpTail
  have hpA : fA.stOut.IsPrefix si'.1.1 := fB.pref.trans hpB
  have hpSp : sp.1.1.IsPrefix si'.1.1 := fA.pref.trans hpA
  have hpAll : st₀.IsPrefix si'.1.1 := sp.2.1.trans hpSp
  let nextStage := mkSwapNextStage ht W hpAll hpB hpTail si'.2.1
    wA' wB'
    (fun i q h0 h1 => by
      dsimp only [wA', t0, t1]; simp only [h0, h1, ↓reduceIte])
    (fun q j h0 h1 => by
      dsimp only [wB', t0, t1]; simp only [h0, h1, ↓reduceIte])
    hwA'_fB hwB'_fB (fun i j => (fC.vals i j).1)
    (fun i j => (fC.vals i j).2.1) (fun i j => (fC.vals i j).2.2.1)
    (fun i j => (fC.vals i j).2.2.2.1) (fun i j => (fC.vals i j).2.2.2.2.1)
    (fun i j => (fC.vals i j).2.2.2.2.2.1) (fun i j => (fC.vals i j).2.2.2.2.2.2.1)
    wS' eqW' (fun _ _ _ => rfl) (fun _ _ _ => rfl) hwS'_fC
    sp'.1.2 si'.1.2 sp'.2.2.2.2.1 sp'.2.2.2.2.2 si'.2.2.2.2.1 si'.2.2.2.2.2
  have hwA'_t0 : ∀ i, (fA.vals i).z0 = wA' i t0 := fun i => by
    dsimp only [wA']; simp only [↓reduceIte]
  have hwA'_t1 : ∀ i, (fA.vals i).z1 = wA' i t1 := fun i => by
    dsimp only [wA']; simp only [ht10, ↓reduceIte]
  have hwB'_t0 : ∀ j, (fB.vals j).z0 = wB' t0 j := fun j => by
    dsimp only [wB']; simp only [↓reduceIte]
  have hwB'_t1 : ∀ j, (fB.vals j).z1 = wB' t1 j := fun j => by
    dsimp only [wB']; simp only [ht10, ↓reduceIte]
  let witOut := mkSwapWitness ht W nextStage hpAll hpSp hpA hpB hpTail pNext
    sp.2.2.2.2.2 sp.2.2.2.2.1
    (fun i => castMux (hwA'_t0 i) (fA.vals i).g0)
    (fun i => castMux (hwA'_t1 i) (fA.vals i).g1)
    (fun j => castMux (hwB'_t0 j) (fB.vals j).g0)
    (fun j => castMux (hwB'_t1 j) (fB.vals j).g1)
    (fun i j => (fC.vals i j).1)
    (fun i j => (fC.vals i j).2.1) (fun i j => (fC.vals i j).2.2.1)
    (fun i j => (fC.vals i j).2.2.2.1) (fun i j => (fC.vals i j).2.2.2.2.1)
    (fun i j => (fC.vals i j).2.2.2.2.2.1) (fun i j => (fC.vals i j).2.2.2.2.2.2.1)
    (fun i j => (fC.vals i j).2.2.2.2.2.2.2.1) (fun i j => (fC.vals i j).2.2.2.2.2.2.2.2)
    (fun i j => by change wS' i j t1.castSucc = _; dsimp only [wS']; simp only [ht1_cast_eq, ↓reduceIte])
    (fun i j => by change eqW' i j t0 = _; dsimp only [eqW']; simp only [↓reduceIte])
    (fun i j => by change eqW' i j t1 = _; dsimp only [eqW']; simp only [ht10, ↓reduceIte])
    (fun i j q h0 h1 => by
      have hq0 : q ≠ t0 := fun h => h0 (congrArg Fin.val h)
      have hq1 : q ≠ t1 := fun h => h1 (congrArg Fin.val h)
      change eqW' i j q = _; dsimp only [eqW']; simp only [hq0, hq1, ↓reduceIte])
  { stOut := si'.1.1
    pref := hpAll
    len_le := by
      have h1 := sp.2.2.1
      have h2 := fA.len_le
      have h3 := fB.len_le
      have h4 := fC.len_le
      have h5 := sp'.2.2.1
      have h6 := si'.2.2.1
      dsimp only [swapStepGates]
      omega
    wit := witOut
    wit_prev := rfl }

private inductive SwapTrace (r s : Nat) (st : RawER (genMatInvVars (r + 1) (s + 1)))
    (W₀ : StageRaw r s st 0 (Nat.zero_lt_succ s)) :
    (t : Nat) → (ht : t < s + 1) → StageRaw r s st t ht → Type where
  | zero : SwapTrace r s st W₀ 0 (Nat.zero_lt_succ s) W₀
  | step {t : Nat} (ht : t < s) (prev : StageRaw r s st t (Nat.lt_succ_of_lt ht))
      (tr : SwapTrace r s st W₀ t (Nat.lt_succ_of_lt ht) prev)
      (wit : SwapWitness r s st t ht) (hprev : wit.prev = prev) :
      SwapTrace r s st W₀ (t + 1) (Nat.succ_lt_succ ht) wit.next

private def SwapTrace.mono {r s : Nat}
    {st₁ st₂ : RawER (genMatInvVars (r + 1) (s + 1))}
    {W₀ : StageRaw r s st₁ 0 (Nat.zero_lt_succ s)}
    {t : Nat} {ht : t < s + 1} {Wt : StageRaw r s st₁ t ht}
    (hp : st₁.IsPrefix st₂) (tr : SwapTrace r s st₁ W₀ t ht Wt) :
    SwapTrace r s st₂ (W₀.mono hp) t ht (Wt.mono hp) :=
  match tr with
  | .zero => .zero
  | .step ht0 prev sub wit hprev =>
      .step ht0 (prev.mono hp) (sub.mono hp) (wit.mono hp) (congrArg (StageRaw.mono hp) hprev)

private def SwapTrace.castW0 {r s t : Nat} {ht : t < s + 1}
    {st : RawER (genMatInvVars (r + 1) (s + 1))}
    {W₀ W₀' : StageRaw r s st 0 (Nat.zero_lt_succ s)} {Wt : StageRaw r s st t ht}
    (h : W₀ = W₀') (tr : SwapTrace r s st W₀ t ht Wt) : SwapTrace r s st W₀' t ht Wt := by
  subst h; exact tr

private structure SwapChainAlloc (r s : Nat) (st₀ : RawER (genMatInvVars (r + 1) (s + 1)))
    (W₀ : StageRaw r s st₀ 0 (Nat.zero_lt_succ s)) (m : Nat) (hm : m ≤ s) where
  stOut : RawER (genMatInvVars (r + 1) (s + 1))
  pref : st₀.IsPrefix stOut
  len_le : stOut.defs.length ≤ st₀.defs.length + m * swapStepGates r
  cur : StageRaw r s stOut m (Nat.lt_succ_of_le hm)
  trace : SwapTrace r s stOut (W₀.mono pref) m (Nat.lt_succ_of_le hm) cur

private def mkSwapChainStep {r s m : Nat} (hm : m + 1 ≤ s)
    {st₀ : RawER (genMatInvVars (r + 1) (s + 1))}
    {W₀ : StageRaw r s st₀ 0 (Nat.zero_lt_succ s)}
    (prev : SwapChainAlloc r s st₀ W₀ m (Nat.le_of_succ_le hm))
    (one : SwapOneAlloc r s prev.stOut m hm prev.cur) :
    SwapChainAlloc r s st₀ W₀ (m + 1) hm :=
  { stOut := one.stOut
    pref := prev.pref.trans one.pref
    len_le := by
      have h1 := prev.len_le; have h2 := one.len_le
      rw [Nat.succ_mul]; omega
    cur := one.wit.next
    trace := SwapTrace.castW0 (StageRaw.mono_mono prev.pref one.pref W₀)
      (SwapTrace.step hm (prev.cur.mono one.pref)
        (prev.trace.mono one.pref) one.wit one.wit_prev) }

private def allocSwapChain (r s : Nat) (st₀ : RawER (genMatInvVars (r + 1) (s + 1)))
    (W₀ : StageRaw r s st₀ 0 (Nat.zero_lt_succ s)) :
    (m : Nat) → (hm : m ≤ s) → SwapChainAlloc r s st₀ W₀ m hm
  | 0, _ =>
      { stOut := st₀
        pref := .refl _
        len_le := by simp
        cur := W₀
        trace := SwapTrace.castW0 (StageRaw.mono_refl W₀).symm .zero }
  | m + 1, hm =>
      let prev := allocSwapChain r s st₀ W₀ m (Nat.le_of_succ_le hm)
      mkSwapChainStep hm prev (allocSwapOne r s m hm prev.stOut prev.cur)

private structure XorProdCellOut {n : Nat} (st : RawER n) (s0 a b : RawLit) where
  z : RawLit
  wlt : WireLt st z
  gate : HasXorProdGate st z s0 a b

private def schurPhase2Gates (r s : Nat) : Nat :=
  r * (s * 4) + r * (r * ((s + 1) * 4)) + r * (r * (s * 7)) + genMatInvVars r s

private structure SchurPhase2Alloc (r s : Nat)
    (st₀ : RawER (genMatInvVars (r + 1) (s + 1)))
    (Ws : StageRaw r s st₀ s (Nat.lt_succ_self s)) where
  stPre : RawER (genMatInvVars (r + 1) (s + 1))
  outA : Fin r → Fin s → RawLit
  outB : Fin s → Fin r → RawLit
  outS : Fin r → Fin r → Fin (s + 1) → RawLit
  outEq : Fin r → Fin r → Fin s → RawLit
  cp : GenMatInvCopiesOut stPre r s outA outB outS
  pref : st₀.IsPrefix cp.stOut
  len_le : cp.stOut.defs.length ≤ st₀.defs.length + schurPhase2Gates r s
  hOutS : ∀ i j p, WireLt cp.stOut (outS i j p)
  hOutEq : ∀ i j k, WireLt cp.stOut (outEq i j k)
  gOutA : ∀ i k, HasXorProdGate cp.stOut (outA i k)
    (Ws.wA i.castSucc k.castSucc) (Ws.wA i.castSucc (Fin.last s)) (Ws.wA (Fin.last r) k.castSucc)
  outB_eq : ∀ k j, outB k j = Ws.wB k.castSucc j.castSucc
  gOutS : ∀ i j p, HasXorProdGate cp.stOut (outS i j p)
    (Ws.wS i.castSucc j.castSucc p.castSucc)
    (Ws.wA i.castSucc (Fin.last s))
    (Ws.wS (Fin.last r) j.castSucc p.castSucc)
  stepOut : ∀ i j k, StepEqWitness cp.stOut (outEq i j k)
    (outS i j k.succ) (outS i j k.castSucc) (outA i k) (outB k j)

private def allocSchurPhase2 (r s : Nat)
    (st₀ : RawER (genMatInvVars (r + 1) (s + 1)))
    (Ws : StageRaw r s st₀ s (Nat.lt_succ_self s)) : SchurPhase2Alloc r s st₀ Ws :=
  let r0 := Fin.last r
  let s0 := Fin.last s
  letBind (foldRawFin2 4 r s
    (fun st i k => XorProdCellOut st
      (Ws.wA i.castSucc k.castSucc) (Ws.wA i.castSucc s0) (Ws.wA r0 k.castSucc))
    (fun hp x => ⟨x.z, x.wlt.mono hp, x.gate.mono hp⟩)
    st₀
    (fun i k st hp =>
      letBind (st.emitXorProd
        (Ws.wA i.castSucc k.castSucc) (Ws.wA i.castSucc s0) (Ws.wA r0 k.castSucc)
        ((Ws.hA _ _).mono hp) ((Ws.hA _ _).mono hp) ((Ws.hA _ _).mono hp)) fun sx =>
      ⟨sx.stOut, sx.pref, Nat.le_of_eq sx.len, ⟨sx.z, sx.wlt, sx.gate⟩⟩)) fun fA =>
  let outA : Fin r → Fin s → RawLit := fun i k => (fA.vals i k).z
  let outB : Fin s → Fin r → RawLit := fun k j => Ws.wB k.castSucc j.castSucc
  letBind (foldRawFin3 4 r r (s + 1)
    (fun st i j p => XorProdCellOut st
      (Ws.wS i.castSucc j.castSucc p.castSucc)
      (Ws.wA i.castSucc s0) (Ws.wS r0 j.castSucc p.castSucc))
    (fun hp x => ⟨x.z, x.wlt.mono hp, x.gate.mono hp⟩)
    fA.stOut
    (fun i j p st hp =>
      have hp0 : st₀.IsPrefix st := fA.pref.trans hp
      letBind (st.emitXorProd
        (Ws.wS i.castSucc j.castSucc p.castSucc)
        (Ws.wA i.castSucc s0) (Ws.wS r0 j.castSucc p.castSucc)
        ((Ws.hS _ _ _).mono hp0) ((Ws.hA _ _).mono hp0) ((Ws.hS _ _ _).mono hp0)) fun sx =>
      ⟨sx.stOut, sx.pref, Nat.le_of_eq sx.len, ⟨sx.z, sx.wlt, sx.gate⟩⟩)) fun fS =>
  let outS : Fin r → Fin r → Fin (s + 1) → RawLit := fun i j p => (fS.vals i j p).z
  have hpAS : st₀.IsPrefix fS.stOut := fA.pref.trans fS.pref
  letBind (foldRawFin3 7 r r s
    (fun st i j k => Stage0EqOut st (outS i j k.succ) (outS i j k.castSucc) (outA i k) (outB k j))
    (fun hp x => ⟨x.eqLit, x.wlt.mono hp, x.wit.mono hp⟩)
    fS.stOut
    (fun i j k st hp =>
      letBind (st.emitStepEq (outS i j k.succ) (outS i j k.castSucc) (outA i k) (outB k j)
        ((fS.vals i j k.succ).wlt.mono hp) ((fS.vals i j k.castSucc).wlt.mono hp)
        ((fA.vals i k).wlt.mono (fS.pref.trans hp))
        ((Ws.hB k.castSucc j.castSucc).mono (hpAS.trans hp))) fun se =>
      ⟨se.stOut, se.pref, Nat.le_of_eq se.len, ⟨se.eqLit, se.wlt, se.wit⟩⟩)) fun fE =>
  letBind (appendGenMatInvCopies fE.stOut outA outB outS
    (fun i k => (fA.vals i k).wlt.mono (fS.pref.trans fE.pref))
    (fun k j => (Ws.hB k.castSucc j.castSucc).mono (hpAS.trans fE.pref))
    (fun i j p => (fS.vals i j p).wlt.mono fE.pref)) fun cp =>
  have hpEC : fS.stOut.IsPrefix cp.stOut := fE.pref.trans cp.pref
  have hpSC : fA.stOut.IsPrefix cp.stOut := fS.pref.trans hpEC
  { stPre := fE.stOut
    outA := outA
    outB := outB
    outS := outS
    outEq := fun i j k => (fE.vals i j k).eqLit
    cp := cp
    pref := fA.pref.trans hpSC
    len_le := by
      have h1 := fA.len_le; have h2 := fS.len_le; have h3 := fE.len_le; have h4 := cp.len_eq
      dsimp only [schurPhase2Gates]
      omega
    hOutS := fun i j p => (fS.vals i j p).wlt.mono hpEC
    hOutEq := fun i j k => (fE.vals i j k).wlt.mono cp.pref
    gOutA := fun i k => (fA.vals i k).gate.mono hpSC
    outB_eq := fun _ _ => rfl
    gOutS := fun i j p => (fS.vals i j p).gate.mono hpEC
    stepOut := fun i j k => (fE.vals i j k).wit.mono cp.pref }

private structure StageDer {r s : Nat}
    {st : RawER (genMatInvVars (r + 1) (s + 1))}
    (b₀ : DAGResBuilder (erExtendedCNF (genMatInvF2CNF (r + 1) (s + 1)) st.toERExtDefs))
    (bound : Nat) {t : Nat} {ht : t < s + 1} (W : StageRaw r s st t ht) where
  out : DAGResBuilder (erExtendedCNF (genMatInvF2CNF (r + 1) (s + 1)) st.toERExtDefs)
  up : out.steps.length ≤ b₀.steps.length + bound
  mono : ∀ idx X, b₀.HasClause idx X → out.HasClause idx X
  hasStep : (i j : Fin (r + 1)) → (q : Fin (s + 1)) →
    { idx : Nat // out.HasClause idx [(W.eqW i j q).toLit (W.heqW i j q)] }
  hasInv : { idx : Nat // out.HasClause idx [(W.invU.neg).toLit W.hinvU] }

private def stage0StepConst : Nat := 29 + 2 * 2 ^ 16

private def stage0DerBound (r s : Nat) : Nat :=
  (r + 1) * ((r + 1) * 1) + (r + 1) * ((r + 1) * 1) +
  (r + 1) * ((r + 1) * ((s + 1) * stage0StepConst)) + (3 + 2 * 2 ^ 4)

private structure Stage0DerOut {r s : Nat}
    {st : RawER (genMatInvVars (r + 1) (s + 1))}
    (W₀ : StageRaw r s st 0 (Nat.zero_lt_succ s))
    (hwA : ∀ i q, W₀.wA i q = RawLit.ofBase (genVarA i q))
    (hwB : ∀ q j, W₀.wB q j = RawLit.ofBase (genVarB q j))
    (hwS : ∀ i j p, W₀.wS i j p = RawLit.ofBase (genVarS i j p)) where
  der : StageDer (DAGResBuilder.empty _) (stage0DerBound r s) W₀
  hasInit : (i j : Fin (r + 1)) →
    { idx : Nat // der.out.HasClause idx
      [((RawLit.ofBase (genVarS i j ⟨0, Nat.zero_lt_succ (s + 1)⟩)).neg).toLit
        (WireLt.ofBase st _)] }
  hasLast : (i j : Fin (r + 1)) →
    { idx : Nat // der.out.HasClause idx
      [(if i = j then RawLit.ofBase (genVarS i j (Fin.last (s + 1)))
        else (RawLit.ofBase (genVarS i j (Fin.last (s + 1)))).neg).toLit
        (by split_ifs <;> exact WireLt.ofBase st _)] }

private def rEval {N : Nat} (l : RawLit) (α : Assignment N) : Bool :=
  if h : l.var < N then (l.toLit h).eval α else false

@[simp] private theorem toLit_eval_rEval {N : Nat} (l : RawLit) (h : l.var < N)
    (α : Assignment N) : (l.toLit h).eval α = rEval l α := by
  simp only [rEval, h, ↓reduceDIte]

private theorem rEval_neg {N : Nat} (l : RawLit) (h : l.var < N) (α : Assignment N) :
    rEval l.neg α = !(rEval l α) := by
  have hn : l.neg.var < N := h
  rw [← toLit_eval_rEval l.neg hn α, ← toLit_eval_rEval l h α]
  exact toLit_eval_neg l hn h α

private theorem rEval_ofBase {n : Nat} {st : RawER n} (v : Fin n)
    (α : Assignment (n + st.defs.length)) :
    rEval (RawLit.ofBase v) α = α (Fin.castAdd st.defs.length v) := by
  rw [← toLit_eval_rEval _ (WireLt.ofBase st v) α]
  exact ofBase_toLit_eval v (WireLt.ofBase st v) α

private theorem unit_rEval {N : Nat} {l : RawLit} {h : l.var < N} {α : Assignment N}
    (H : (l.toLit h).eval α = true) : rEval l α = true := by
  rwa [toLit_eval_rEval] at H

private theorem unitNeg_rEval {N : Nat} {l : RawLit} {h : l.neg.var < N} {α : Assignment N}
    (H : (l.neg.toLit h).eval α = true) : rEval l α = false := by
  have h1 : rEval l.neg α = true := by rwa [toLit_eval_rEval] at H
  rw [rEval_neg l h α] at h1
  cases hr : rEval l α <;> simp_all

private theorem and_rEval {N : Nat} {z a b : RawLit} {hz : z.var < N} {ha : a.var < N}
    {hb : b.var < N} {α : Assignment N}
    (H : (z.toLit hz).eval α = ((a.toLit ha).eval α && (b.toLit hb).eval α)) :
    rEval z α = (rEval a α && rEval b α) := by
  rwa [toLit_eval_rEval, toLit_eval_rEval, toLit_eval_rEval] at H

private theorem andNegL_rEval {N : Nat} {z a b : RawLit} {hz : z.var < N}
    {ha : a.neg.var < N} {hb : b.var < N} {α : Assignment N}
    (H : (z.toLit hz).eval α = ((a.neg.toLit ha).eval α && (b.toLit hb).eval α)) :
    rEval z α = (!(rEval a α) && rEval b α) := by
  rw [toLit_eval_rEval, toLit_eval_rEval, toLit_eval_rEval, rEval_neg a ha α] at H
  exact H

private theorem xor_rEval {N : Nat} {z a b : RawLit} {hz : z.var < N} {ha : a.var < N}
    {hb : b.var < N} {α : Assignment N}
    (H : (z.toLit hz).eval α = ((a.toLit ha).eval α ^^ (b.toLit hb).eval α)) :
    rEval z α = (rEval a α ^^ rEval b α) := by
  rwa [toLit_eval_rEval, toLit_eval_rEval, toLit_eval_rEval] at H

private theorem mux_rEval {N : Nat} {z s a b : RawLit} {hz : z.var < N} {hs : s.var < N}
    {ha : a.var < N} {hb : b.var < N} {α : Assignment N}
    (H : (z.toLit hz).eval α =
      if (s.toLit hs).eval α = true then (a.toLit ha).eval α else (b.toLit hb).eval α) :
    rEval z α = if rEval s α = true then rEval a α else rEval b α := by
  rwa [toLit_eval_rEval, toLit_eval_rEval, toLit_eval_rEval, toLit_eval_rEval] at H

private theorem muxNeg_rEval {N : Nat} {z s a b : RawLit} {hz : z.var < N} {hs : s.neg.var < N}
    {ha : a.var < N} {hb : b.var < N} {α : Assignment N}
    (H : (z.toLit hz).eval α =
      if (s.neg.toLit hs).eval α = true then (a.toLit ha).eval α else (b.toLit hb).eval α) :
    rEval z α = if (!rEval s α) = true then rEval a α else rEval b α := by
  rw [toLit_eval_rEval, toLit_eval_rEval, toLit_eval_rEval, toLit_eval_rEval, rEval_neg s hs α] at H
  exact H

private theorem xorProd_rEval {N : Nat} {z s a b : RawLit} {hz : z.var < N} {hs : s.var < N}
    {ha : a.var < N} {hb : b.var < N} {α : Assignment N}
    (H : (z.toLit hz).eval α =
      ((s.toLit hs).eval α ^^ (a.toLit ha).eval α && (b.toLit hb).eval α)) :
    rEval z α = (rEval s α ^^ rEval a α && rEval b α) := by
  rwa [toLit_eval_rEval, toLit_eval_rEval, toLit_eval_rEval, toLit_eval_rEval] at H

private theorem stepEq_rEval {N : Nat} {e s' s a b : RawLit} {he : e.var < N} {hs' : s'.var < N}
    {hs : s.var < N} {ha : a.var < N} {hb : b.var < N} {α : Assignment N}
    (H : (e.toLit he).eval α =
      ((s'.toLit hs').eval α ==
        ((s.toLit hs).eval α ^^ (a.toLit ha).eval α && (b.toLit hb).eval α))) :
    rEval e α = (rEval s' α == (rEval s α ^^ rEval a α && rEval b α)) := by
  rwa [toLit_eval_rEval, toLit_eval_rEval, toLit_eval_rEval, toLit_eval_rEval, toLit_eval_rEval] at H

private theorem goal_rEval {N : Nat} {l : RawLit} {h : l.var < N} {α : Assignment N}
    (H : rEval l α = true) : Clause.eval [l.toLit h] α = true := by
  simp only [Clause.eval, List.any, Bool.or_false]
  rwa [toLit_eval_rEval]

private theorem goalNeg_rEval {N : Nat} {l : RawLit} {h : l.neg.var < N} {α : Assignment N}
    (H : rEval l α = false) : Clause.eval [l.neg.toLit h] α = true := by
  simp only [Clause.eval, List.any, Bool.or_false]
  rw [toLit_eval_rEval, rEval_neg l h α, H]; rfl

private theorem hasXor_wlt {n : Nat} {st : RawER n} {z l1 l2 : RawLit}
    (hx : HasXorGate st z l1 l2) : WireLt st z := by
  dsimp only [WireLt]; rw [hx.hz]; exact hx.g3.bounds.2.2.1

private def deriveStage0 {r s : Nat}
    {st : RawER (genMatInvVars (r + 1) (s + 1))}
    (W₀ : StageRaw r s st 0 (Nat.zero_lt_succ s))
    (hwA : ∀ i q, W₀.wA i q = RawLit.ofBase (genVarA i q))
    (hwB : ∀ q j, W₀.wB q j = RawLit.ofBase (genVarB q j))
    (hwS : ∀ i j p, W₀.wS i j p = RawLit.ofBase (genVarS i j p)) :
    Stage0DerOut W₀ hwA hwB hwS :=
  let b0 := DAGResBuilder.empty (erExtendedCNF (genMatInvF2CNF (r + 1) (s + 1)) st.toERExtDefs)
  let fInit := foldDagFin2 1 (r + 1) (r + 1)
    (fun i j => [((RawLit.ofBase (genVarS i j ⟨0, Nat.zero_lt_succ (s + 1)⟩)).neg).toLit
      (WireLt.ofBase st _)])
    b0 (fun i j b _ => dagPushAx b _ (genInit_mem_erExt st i j))
  let fLast := foldDagFin2 1 (r + 1) (r + 1)
    (fun i j => [(if i = j then RawLit.ofBase (genVarS i j (Fin.last (s + 1)))
      else (RawLit.ofBase (genVarS i j (Fin.last (s + 1)))).neg).toLit
      (by split_ifs <;> exact WireLt.ofBase st _)])
    fInit.out (fun i j b _ => dagPushAx b _ (genLast_mem_erExt st i j))
  let fStep := foldDagFin3 stage0StepConst (r + 1) (r + 1) (s + 1)
    (fun i j q => [(W₀.eqW i j q).toLit (W₀.heqW i j q)])
    fLast.out
    (fun i j q b _ => by
      let H0 := (LocalHyps.empty b).withAxXorStep
        (Fin.castAdd st.defs.length (genVarS i j q.succ))
        (Fin.castAdd st.defs.length (genVarS i j q.castSucc))
        (Fin.castAdd st.defs.length (genVarA i q))
        (Fin.castAdd st.defs.length (genVarB q j))
        (genStep_mem_erExt st i j q)
      let H1 := H0.withStepEq (W₀.stepW i j q)
      refine H1.derive [(W₀.eqW i j q).toLit (W₀.heqW i j q)] (unit_nonTaut _) ?_
      rintro α ⟨⟨_, hax⟩, hse⟩
      have hse' := stepEq_rEval hse
      apply goal_rEval
      rw [hwS i j q.succ, hwS i j q.castSucc, hwA i q, hwB q j,
        rEval_ofBase (st := st), rEval_ofBase (st := st),
        rEval_ofBase (st := st), rEval_ofBase (st := st), hax, beq_self_eq_true] at hse'
      exact hse')
  let r0 := Fin.last r
  let initR0 := fInit.idxs r0 r0
  have hInitR0 : fStep.out.HasClause initR0.1 _ := fStep.mono _ _ (fLast.mono _ _ initR0.2)
  let sInv : DAGResStepOut fStep.out (3 + 2 * 2 ^ 4) [(W₀.invU.neg).toLit W₀.hinvU] := by
    let H0 := (LocalHyps.empty fStep.out).withUnit initR0.1 _ hInitR0
    let H1 := H0.withAnd W₀.ginvU
    refine H1.derive [(W₀.invU.neg).toLit W₀.hinvU] (unit_nonTaut _) ?_
    rintro α ⟨⟨_, hinit⟩, hinv⟩
    have hinit' := unitNeg_rEval hinit
    have hinv' := andNegL_rEval hinv
    have hz_eq : W₀.wS r0 r0 (⟨0, Nat.zero_lt_succ s⟩ : Fin (s + 1)).castSucc =
        RawLit.ofBase (genVarS r0 r0 ⟨0, Nat.zero_lt_succ (s + 1)⟩) := W₀.wS_zero r0 r0
    apply goalNeg_rEval
    rw [hz_eq, hinit', Bool.and_false] at hinv'
    exact hinv'
  { der :=
      { out := sInv.out
        up := by
          have h1 := fInit.up; have h2 := fLast.up; have h3 := fStep.up; have h4 := sInv.up
          dsimp only [b0, DAGResBuilder.empty, List.length_nil, stage0DerBound] at h1 ⊢
          omega
        mono := fun idx X h => sInv.mono _ _ (fStep.mono _ _ (fLast.mono _ _ (fInit.mono _ _ h)))
        hasStep := fun i j q =>
          let p := fStep.idxs i j q
          ⟨p.1, sInv.mono _ _ p.2⟩
        hasInv := ⟨sInv.idx, sInv.hasC⟩ }
    hasInit := fun i j =>
      let p := fInit.idxs i j
      ⟨p.1, sInv.mono _ _ (fStep.mono _ _ (fLast.mono _ _ p.2))⟩
    hasLast := fun i j =>
      let p := fLast.idxs i j
      ⟨p.1, sInv.mono _ _ (fStep.mono _ _ p.2)⟩ }

private def swapEq0Bound : Nat := 33 + 2 * 2 ^ 19

private def swapEq1Bound : Nat := (75 + 2 * 2 ^ 51) + (90 + 2 * 2 ^ 53)

private def deriveSwapEq0 {n : Nat} {F : CNF n} {st : RawER n}
    (c : SwapCellOut st)
    (b : DAGResBuilder (erExtendedCNF F st.toERExtDefs)) :
    DAGResStepOut b swapEq0Bound [c.eq0.toLit c.wEq0] := by
  let H := ((LocalHyps.empty b).withXorProd c.gMid).withStepEq c.wit0
  refine H.derive [c.eq0.toLit c.wEq0] (unit_nonTaut _) ?_
  rintro α ⟨⟨_, hmid⟩, hse0⟩
  have hmid' := xorProd_rEval hmid
  have hse0' := stepEq_rEval hse0
  apply goal_rEval
  rw [hmid', beq_self_eq_true] at hse0'
  exact hse0'

private def deriveSwapEq1 {n : Nat} {F : CNF n} {st : RawER n}
    {s0 s1 s2 a0 b0 a1 b1 a0' b0' a1' b1' sw eqOld0 eqOld1 : RawLit}
    (heqOld0 : WireLt st eqOld0) (heqOld1 : WireLt st eqOld1)
    (wOld0 : StepEqWitness st eqOld0 s1 s0 a0 b0)
    (wOld1 : StepEqWitness st eqOld1 s2 s1 a1 b1)
    (gmA0 : HasMuxGate st a0' sw a1 a0)
    (gmA1 : HasMuxGate st a1' sw a0 a1)
    (gmB0 : HasMuxGate st b0' sw b1 b0)
    (gmB1 : HasMuxGate st b1' sw b0 b1)
    (c : SwapCellOut st)
    (hcs0 : c.s0 = s0) (hcs2 : c.s2 = s2)
    (hca0 : c.a0' = a0') (hcb0 : c.b0' = b0')
    (hca1 : c.a1' = a1') (hcb1 : c.b1' = b1')
    (hcop0 : c.oldP0 = wOld0.gRhs.prod) (hcop1 : c.oldP1 = wOld1.gRhs.prod)
    (b : DAGResBuilder (erExtendedCNF F st.toERExtDefs))
    (iOld0 : Nat) (hOld0 : b.HasClause iOld0 [eqOld0.toLit heqOld0])
    (iOld1 : Nat) (hOld1 : b.HasClause iOld1 [eqOld1.toLit heqOld1]) :
    DAGResStepOut b swapEq1Bound [c.eq1.toLit c.wEq1] := by
  let sDiff : DAGResStepOut b (75 + 2 * 2 ^ 51) [(c.dDiff.neg).toLit c.wDiff] := by
    let H := (((((((((((LocalHyps.empty b).withAnd wOld0.gRhs.gProd).withAnd
      wOld1.gRhs.gProd).withAnd c.gMid.gProd).withAnd c.wit1.gRhs.gProd).withMux
      gmA0).withMux gmA1).withMux gmB0).withMux gmB1).withXor c.gOld).withXor
      c.gNew).withXor c.gDiff
    refine H.derive [(c.dDiff.neg).toLit c.wDiff] (unit_nonTaut _) ?_
    rintro α ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hp0⟩, hp1⟩, hnp0⟩, hnp1⟩, hma0⟩, hma1⟩, hmb0⟩, hmb1⟩, hdo⟩, hdn⟩, hdd⟩
    have hp0' := and_rEval hp0
    have hp1' := and_rEval hp1
    have hnp0' := and_rEval hnp0
    have hnp1' := and_rEval hnp1
    have hma0' := mux_rEval hma0
    have hma1' := mux_rEval hma1
    have hmb0' := mux_rEval hmb0
    have hmb1' := mux_rEval hmb1
    have hdo' := xor_rEval hdo
    have hdn' := xor_rEval hdn
    have hdd' := xor_rEval hdd
    have hcop0_e : rEval c.oldP0 α = rEval wOld0.gRhs.prod α := congrArg (rEval · α) hcop0
    have hcop1_e : rEval c.oldP1 α = rEval wOld1.gRhs.prod α := congrArg (rEval · α) hcop1
    have hca0_e : rEval c.a0' α = rEval a0' α := congrArg (rEval · α) hca0
    have hcb0_e : rEval c.b0' α = rEval b0' α := congrArg (rEval · α) hcb0
    have hca1_e : rEval c.a1' α = rEval a1' α := congrArg (rEval · α) hca1
    have hcb1_e : rEval c.b1' α = rEval b1' α := congrArg (rEval · α) hcb1
    have hnp0_e : rEval c.newP0 α = rEval c.gMid.prod α := congrArg (rEval · α) c.hnp0
    have hnp1_e : rEval c.newP1 α = rEval c.wit1.gRhs.prod α := congrArg (rEval · α) c.hnp1
    apply goalNeg_rEval
    rw [hdd', hdo', hdn', hcop0_e, hcop1_e, hnp0_e, hnp1_e, hp0', hp1', hnp0', hnp1',
      hca0_e, hcb0_e, hca1_e, hcb1_e, hma0', hma1', hmb0', hmb1']
    cases (rEval sw α) <;> cases (rEval a0 α) <;> cases (rEval a1 α) <;>
      cases (rEval b0 α) <;> cases (rEval b1 α) <;> rfl
  exact dagStepSeq sDiff fun b1 hm1 iDiff hDiff => by
    have hO0 : b1.HasClause iOld0 [eqOld0.toLit heqOld0] := hm1 _ _ hOld0
    have hO1 : b1.HasClause iOld1 [eqOld1.toLit heqOld1] := hm1 _ _ hOld1
    let H := (((((((((((LocalHyps.empty b1).withUnit iOld0 _ hO0).withXor
      wOld0.gRhs.gXor).withXor wOld0.gDiff).withUnit iOld1 _ hO1).withXor
      wOld1.gRhs.gXor).withXor wOld1.gDiff).withUnit iDiff _ hDiff).withXor
      c.gOld).withXor c.gNew).withXor c.gDiff).withXor c.gMid.gXor
    let H2 := (H.withXor c.wit1.gRhs.gXor).withXor c.wit1.gDiff
    refine H2.derive [c.eq1.toLit c.wEq1] (unit_nonTaut _) ?_
    rintro α ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, u0⟩, xr0⟩, xd0⟩, u1⟩, xr1⟩, xd1⟩, uD⟩, xOld⟩, xNew⟩, xDiff⟩, xMid⟩, xR1⟩, xD1⟩
    have u0' := unit_rEval u0
    have xr0' := xor_rEval xr0
    have xd0' := xor_rEval xd0
    have u1' := unit_rEval u1
    have xr1' := xor_rEval xr1
    have xd1' := xor_rEval xd1
    have uD' := unitNeg_rEval uD
    have xOld' := xor_rEval xOld
    have xNew' := xor_rEval xNew
    have xDiff' := xor_rEval xDiff
    have xMid' := xor_rEval xMid
    have xR1' := xor_rEval xR1
    have xD1' := xor_rEval xD1
    have hcop0_e : rEval c.oldP0 α = rEval wOld0.gRhs.prod α := congrArg (rEval · α) hcop0
    have hcop1_e : rEval c.oldP1 α = rEval wOld1.gRhs.prod α := congrArg (rEval · α) hcop1
    have hcs0_e : rEval c.s0 α = rEval s0 α := congrArg (rEval · α) hcs0
    have hcs2_e : rEval c.s2 α = rEval s2 α := congrArg (rEval · α) hcs2
    have hnp0_e : rEval c.newP0 α = rEval c.gMid.prod α := congrArg (rEval · α) c.hnp0
    have hnp1_e : rEval c.newP1 α = rEval c.wit1.gRhs.prod α := congrArg (rEval · α) c.hnp1
    apply goal_rEval
    rw [hcop0_e, hcop1_e] at xOld'
    rw [hcs0_e] at xMid'
    rw [hcs2_e] at xD1'
    rw [wOld0.heq, rEval_neg _ (hasXor_wlt wOld0.gDiff) α] at u0'
    rw [wOld1.heq, rEval_neg _ (hasXor_wlt wOld1.gDiff) α] at u1'
    rw [hnp0_e, hnp1_e] at xNew'
    rw [xr0'] at xd0'; rw [xd0'] at u0'
    rw [xr1'] at xd1'; rw [xd1'] at u1'
    rw [xOld', xNew'] at xDiff'; rw [xDiff'] at uD'
    rw [c.wit1.heq, rEval_neg _ (hasXor_wlt c.wit1.gDiff) α, xD1', xR1', xMid']
    generalize rEval s0 α = v0 at u0' ⊢
    generalize rEval s1 α = v1 at u0' u1'
    generalize rEval s2 α = v2 at u1' ⊢
    generalize rEval wOld0.gRhs.prod α = vp0 at u0' uD'
    generalize rEval wOld1.gRhs.prod α = vp1 at u1' uD'
    generalize rEval c.gMid.prod α = vq0 at uD' ⊢
    generalize rEval c.wit1.gRhs.prod α = vq1 at uD' ⊢
    revert v0 v1 v2 vp0 vp1 vq0 vq1 u0' u1' uD'
    decide

private def swapInvBound : Nat := 63 + 2 * 2 ^ 47

private def deriveSwapInvStep {n : Nat} {F : CNF n} {st : RawER n}
    {s0 a0 b0 a1 b1 a0' b0' a1' b1' pCur invU pNext s1' pCur' invU' : RawLit}
    (hinvU : WireLt st invU) (hinvU' : WireLt st invU')
    (gpCur : HasAndGate st pCur a0 b0)
    (ginvU : HasAndGate st invU pCur.neg s0)
    (gpNext : HasAndGate st pNext a1 b1)
    (gmA0 : HasMuxGate st a0' pNext.neg a1 a0)
    (gmA1 : HasMuxGate st a1' pNext.neg a0 a1)
    (gmB0 : HasMuxGate st b0' pNext.neg b1 b0)
    (gmB1 : HasMuxGate st b1' pNext.neg b0 b1)
    (gMid : HasXorProdGate st s1' s0 a0' b0')
    (gpCur' : HasAndGate st pCur' a1' b1')
    (ginvU' : HasAndGate st invU' pCur'.neg s1')
    (b : DAGResBuilder (erExtendedCNF F st.toERExtDefs))
    (iInv : Nat) (hInv : b.HasClause iInv [(invU.neg).toLit hinvU]) :
    DAGResStepOut b swapInvBound [(invU'.neg).toLit hinvU'] := by
  let H := (((((((((((LocalHyps.empty b).withUnit iInv _ hInv).withAnd
    ginvU).withAnd gpCur).withAnd gpNext).withMux gmA0).withMux gmA1).withMux
    gmB0).withMux gmB1).withXorProd gMid).withAnd gpCur').withAnd ginvU'
  refine H.derive [(invU'.neg).toLit hinvU'] (unit_nonTaut _) ?_
  rintro α ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, uInv⟩, eInv⟩, ePC⟩, ePN⟩, emA0⟩, emA1⟩, emB0⟩, emB1⟩, eMid⟩, ePC'⟩, eInv'⟩
  have uInv' := unitNeg_rEval uInv
  have eInv0 := andNegL_rEval eInv
  have ePC0 := and_rEval ePC
  have ePN0 := and_rEval ePN
  have emA0' := muxNeg_rEval emA0
  have emA1' := muxNeg_rEval emA1
  have emB0' := muxNeg_rEval emB0
  have emB1' := muxNeg_rEval emB1
  have eMid' := xorProd_rEval eMid
  have ePC1 := and_rEval ePC'
  have eInv1 := andNegL_rEval eInv'
  apply goalNeg_rEval
  rw [eInv0, ePC0] at uInv'
  rw [ePN0] at emA0' emA1' emB0' emB1'
  rw [eInv1, ePC1, eMid', emA0', emA1', emB0', emB1']
  generalize rEval s0 α = vs at uInv' ⊢
  generalize rEval a0 α = va0 at uInv' ⊢
  generalize rEval b0 α = vb0 at uInv' ⊢
  generalize rEval a1 α = va1 at ⊢
  generalize rEval b1 α = vb1 at ⊢
  revert vs va0 vb0 va1 vb1 uInv'
  decide

private def swapStageStepBound (r : Nat) : Nat :=
  (r + 1) * ((r + 1) * swapEq0Bound) +
  (r + 1) * ((r + 1) * swapEq1Bound) +
  swapInvBound

private def deriveSwapOne {r s : Nat}
    {st : RawER (genMatInvVars (r + 1) (s + 1))}
    {b₀ : DAGResBuilder (erExtendedCNF (genMatInvF2CNF (r + 1) (s + 1)) st.toERExtDefs)}
    {B : Nat} {t : Nat} (ht : t < s)
    (wit : SwapWitness r s st t ht)
    (dPrev : StageDer b₀ B wit.prev) :
    StageDer b₀ (B + swapStageStepBound r) wit.next :=
  let t0 : Fin (s + 1) := ⟨t, Nat.lt_succ_of_lt ht⟩
  let t1 : Fin (s + 1) := ⟨t + 1, Nat.succ_lt_succ ht⟩
  let f0 := foldDagFin2 swapEq0Bound (r + 1) (r + 1)
    (fun i j => [((wit.cells i j).eq0).toLit (wit.cells i j).wEq0])
    dPrev.out
    (fun i j b _ => deriveSwapEq0 (wit.cells i j) b)
  let f1 := foldDagFin2 swapEq1Bound (r + 1) (r + 1)
    (fun i j => [((wit.cells i j).eq1).toLit (wit.cells i j).wEq1])
    f0.out
    (fun i j b hm =>
      let p0 := dPrev.hasStep i j t0
      let p1 := dPrev.hasStep i j t1
      have h0 : b.HasClause p0.1 _ := hm _ _ (f0.mono _ _ p0.2)
      have h1 : b.HasClause p1.1 _ := hm _ _ (f0.mono _ _ p1.2)
      have hmid_s : wit.prev.wS i j t1.castSucc = wit.prev.wS i j t0.succ :=
        congrArg (wit.prev.wS i j) (Fin.ext (by simp [t0, t1]))
      let w1 : StepEqWitness st (wit.prev.eqW i j t1)
          (wit.prev.wS i j t1.succ) (wit.prev.wS i j t0.succ)
          (wit.prev.wA i t1) (wit.prev.wB t1 j) :=
        hmid_s ▸ wit.prev.stepW i j t1
      have hprod_eq : w1.gRhs.prod = (wit.prev.stepW i j t1).gRhs.prod := by
        cases hmid_s; rfl
      deriveSwapEq1 (wit.prev.heqW i j t0) (wit.prev.heqW i j t1)
        (wit.prev.stepW i j t0) w1
        (wit.gmA0 i) (wit.gmA1 i) (wit.gmB0 j) (wit.gmB1 j)
        (wit.cells i j)
        (wit.cs0 i j) (wit.cs2 i j)
        (wit.ca0 i j) (wit.cb0 i j) (wit.ca1 i j) (wit.cb1 i j)
        (wit.cop0 i j) ((wit.cop1 i j).trans hprod_eq.symm)
        b p0.1 h0 p1.1 h1)
  let r0 := Fin.last r
  have hgMid_r0 : HasXorProdGate st (wit.cells r0 r0).mid
      (wit.prev.wS r0 r0 t0.castSucc) (wit.next.wA r0 t0) (wit.next.wB t0 r0) := by
    have h := (wit.cells r0 r0).gMid
    rwa [wit.cs0 r0 r0, wit.ca0 r0 r0, wit.cb0 r0 r0] at h
  let ginvU'_cast : HasAndGate st wit.next.invU wit.next.pCur.neg (wit.cells r0 r0).mid :=
    (wit.next_t1_cast r0 r0) ▸ wit.next.ginvU
  let sInv := deriveSwapInvStep wit.prev.hinvU wit.next.hinvU
    wit.prev.gpCur wit.prev.ginvU wit.gpNext
    (wit.gmA0 r0) (wit.gmA1 r0) (wit.gmB0 r0) (wit.gmB1 r0)
    hgMid_r0 wit.next.gpCur ginvU'_cast
    f1.out dPrev.hasInv.1 (f1.mono _ _ (f0.mono _ _ dPrev.hasInv.2))
  { out := sInv.out
    up := by
      have h0 := dPrev.up; have h1 := f0.up; have h2 := f1.up; have h3 := sInv.up
      dsimp only [swapStageStepBound]
      omega
    mono := fun idx X h => sInv.mono _ _ (f1.mono _ _ (f0.mono _ _ (dPrev.mono _ _ h)))
    hasStep := fun i j q =>
      if hq0 : q = t0 then
        let p := f0.idxs i j
        have heq : (wit.next.eqW i j q).toLit (wit.next.heqW i j q) =
            ((wit.cells i j).eq0).toLit (wit.cells i j).wEq0 :=
          toLit_congr (hq0 ▸ wit.next_eq0 i j) _ _
        ⟨p.1, by rw [heq]; exact sInv.mono _ _ (f1.mono _ _ p.2)⟩
      else if hq1 : q = t1 then
        let p := f1.idxs i j
        have heq : (wit.next.eqW i j q).toLit (wit.next.heqW i j q) =
            ((wit.cells i j).eq1).toLit (wit.cells i j).wEq1 :=
          toLit_congr (hq1 ▸ wit.next_eq1 i j) _ _
        ⟨p.1, by rw [heq]; exact sInv.mono _ _ p.2⟩
      else
        let p := dPrev.hasStep i j q
        have hv0 : q.val ≠ t := fun h => hq0 (Fin.ext h)
        have hv1 : q.val ≠ t + 1 := fun h => hq1 (Fin.ext h)
        have heq : (wit.next.eqW i j q).toLit (wit.next.heqW i j q) =
            (wit.prev.eqW i j q).toLit (wit.prev.heqW i j q) :=
          toLit_congr (wit.next_eq_other i j q hv0 hv1) _ _
        ⟨p.1, by rw [heq]; exact sInv.mono _ _ (f1.mono _ _ (f0.mono _ _ p.2))⟩
    hasInv := ⟨sInv.idx, sInv.hasC⟩ }

private def StageDer.castBound {r s t : Nat} {ht : t < s + 1}
    {st : RawER (genMatInvVars (r + 1) (s + 1))}
    {b₀ : DAGResBuilder (erExtendedCNF (genMatInvF2CNF (r + 1) (s + 1)) st.toERExtDefs)}
    {B₁ B₂ : Nat} {W : StageRaw r s st t ht} (h : B₁ = B₂) (d : StageDer b₀ B₁ W) :
    StageDer b₀ B₂ W :=
  { out := d.out, up := h ▸ d.up, mono := d.mono, hasStep := d.hasStep, hasInv := d.hasInv }

private def StageDer.castStage {r s t : Nat} {ht : t < s + 1}
    {st : RawER (genMatInvVars (r + 1) (s + 1))}
    {b₀ : DAGResBuilder (erExtendedCNF (genMatInvF2CNF (r + 1) (s + 1)) st.toERExtDefs)}
    {B : Nat} {W₁ W₂ : StageRaw r s st t ht} (h : W₁ = W₂) (d : StageDer b₀ B W₁) :
    StageDer b₀ B W₂ := by
  subst h; exact d

private def StageDer.start {r s t : Nat} {ht : t < s + 1}
    {st : RawER (genMatInvVars (r + 1) (s + 1))}
    {b₀ : DAGResBuilder (erExtendedCNF (genMatInvF2CNF (r + 1) (s + 1)) st.toERExtDefs)}
    {B : Nat} {W : StageRaw r s st t ht} (d : StageDer b₀ B W) :
    StageDer d.out 0 W :=
  { out := d.out
    up := Nat.le_refl _
    mono := fun _ _ h => h
    hasStep := d.hasStep
    hasInv := d.hasInv }

private def deriveSwapTrace {r s : Nat}
    {st : RawER (genMatInvVars (r + 1) (s + 1))}
    {b₀ : DAGResBuilder (erExtendedCNF (genMatInvF2CNF (r + 1) (s + 1)) st.toERExtDefs)}
    {B : Nat} {W₀ : StageRaw r s st 0 (Nat.zero_lt_succ s)}
    (d₀ : StageDer b₀ B W₀) :
    ∀ {t : Nat} {ht : t < s + 1} {Wt : StageRaw r s st t ht},
      SwapTrace r s st W₀ t ht Wt → StageDer b₀ (B + t * swapStageStepBound r) Wt
  | _, _, _, .zero => d₀.castBound (by rw [Nat.zero_mul, Nat.add_zero])
  | _, _, _, .step ht0 _ sub wit hprev =>
      let dSub := deriveSwapTrace d₀ sub
      (deriveSwapOne ht0 wit (dSub.castStage hprev.symm)).castBound
        (by rw [Nat.succ_mul, Nat.add_assoc])

private def pivotStepBound : Nat := 27 + 2 * 2 ^ 21

private def derivePivotStep {n : Nat} {F : CNF n} {st : RawER n}
    {s0 s1 a b pCur invU eqLit : RawLit}
    (ha : WireLt st a) (hinvU : WireLt st invU)
    (heq : WireLt st eqLit) (hs1 : WireLt st s1)
    (gpCur : HasAndGate st pCur a b)
    (ginvU : HasAndGate st invU pCur.neg s0)
    (wStep : StepEqWitness st eqLit s1 s0 a b)
    (b0 : DAGResBuilder (erExtendedCNF F st.toERExtDefs))
    (iInv : Nat) (hInv : b0.HasClause iInv [(invU.neg).toLit hinvU])
    (iEq : Nat) (hEq : b0.HasClause iEq [eqLit.toLit heq])
    (iLast : Nat) (hLast : b0.HasClause iLast [s1.toLit hs1]) :
    DAGResStepOut b0 pivotStepBound [a.toLit ha] := by
  let H := (((((LocalHyps.empty b0).withUnit iInv _ hInv).withAnd ginvU).withAnd
    gpCur).withUnit iEq _ hEq).withStepEq wStep
  let H2 := H.withUnit iLast _ hLast
  refine H2.derive [a.toLit ha] (unit_nonTaut _) ?_
  rintro α ⟨⟨⟨⟨⟨⟨_, uInv⟩, eInv⟩, ePC⟩, uEq⟩, eStep⟩, uLast⟩
  have uInv' := unitNeg_rEval uInv
  have eInv' := andNegL_rEval eInv
  have ePC' := and_rEval ePC
  have uEq' := unit_rEval uEq
  have eStep' := stepEq_rEval eStep
  have uLast' := unit_rEval uLast
  apply goal_rEval
  rw [eInv', ePC'] at uInv'
  rw [uEq', uLast'] at eStep'
  generalize rEval a α = va at uInv' eStep' ⊢
  generalize rEval b α = vb at uInv' eStep' ⊢
  generalize rEval s0 α = vs at uInv' eStep' ⊢
  cases va <;> cases vb <;> cases vs <;>
    first | rfl | (exfalso; revert uInv' eStep'; decide)

private def outInitBound : Nat := 12 + 2 * 2 ^ 9

private def deriveOutInitStep {n : Nat} {F : CNF n} {st : RawER n}
    {outS0 sij0 u srj0 : RawLit}
    (hOut : WireLt st outS0) (h1 : WireLt st sij0) (h2 : WireLt st srj0)
    (gOut : HasXorProdGate st outS0 sij0 u srj0)
    (b0 : DAGResBuilder (erExtendedCNF F st.toERExtDefs))
    (i1 : Nat) (hc1 : b0.HasClause i1 [(sij0.neg).toLit h1])
    (i2 : Nat) (hc2 : b0.HasClause i2 [(srj0.neg).toLit h2]) :
    DAGResStepOut b0 outInitBound [(outS0.neg).toLit hOut] := by
  let H := (((LocalHyps.empty b0).withUnit i1 _ hc1).withUnit i2 _ hc2).withXorProd gOut
  refine H.derive [(outS0.neg).toLit hOut] (unit_nonTaut _) ?_
  rintro α ⟨⟨⟨_, u1⟩, u2⟩, eOut⟩
  have u1' := unitNeg_rEval u1
  have u2' := unitNeg_rEval u2
  have eOut' := xorProd_rEval eOut
  apply goalNeg_rEval
  rw [eOut', u1', u2', Bool.and_false, Bool.false_xor]

private def outEqBound : Nat := 99 + 2 * 2 ^ 59

private def deriveOutEqStep {n : Nat} {F : CNF n} {st : RawER n}
    {eqIJ sij1 sij0 aik bkj eqRJ srj1 srj0 vk ui outS0 outS1 outA outEq : RawLit}
    (heqIJ : WireLt st eqIJ) (heqRJ : WireLt st eqRJ) (hOutEq : WireLt st outEq)
    (wIJ : StepEqWitness st eqIJ sij1 sij0 aik bkj)
    (wRJ : StepEqWitness st eqRJ srj1 srj0 vk bkj)
    (gS0 : HasXorProdGate st outS0 sij0 ui srj0)
    (gS1 : HasXorProdGate st outS1 sij1 ui srj1)
    (gA : HasXorProdGate st outA aik ui vk)
    (wOut : StepEqWitness st outEq outS1 outS0 outA bkj)
    (b0 : DAGResBuilder (erExtendedCNF F st.toERExtDefs))
    (iIJ : Nat) (hIJ : b0.HasClause iIJ [eqIJ.toLit heqIJ])
    (iRJ : Nat) (hRJ : b0.HasClause iRJ [eqRJ.toLit heqRJ]) :
    DAGResStepOut b0 outEqBound [outEq.toLit hOutEq] := by
  let H := ((((((((LocalHyps.empty b0).withUnit iIJ _ hIJ).withStepEq wIJ).withUnit
    iRJ _ hRJ).withStepEq wRJ).withXorProd gS0).withXorProd gS1).withXorProd
    gA).withStepEq wOut
  refine H.derive [outEq.toLit hOutEq] (unit_nonTaut _) ?_
  rintro α ⟨⟨⟨⟨⟨⟨⟨⟨_, uIJ⟩, eIJ⟩, uRJ⟩, eRJ⟩, eS0⟩, eS1⟩, eA⟩, eOut⟩
  have uIJ' := unit_rEval uIJ
  have eIJ' := stepEq_rEval eIJ
  have uRJ' := unit_rEval uRJ
  have eRJ' := stepEq_rEval eRJ
  have eS0' := xorProd_rEval eS0
  have eS1' := xorProd_rEval eS1
  have eA' := xorProd_rEval eA
  have eOut' := stepEq_rEval eOut
  apply goal_rEval
  rw [uIJ'] at eIJ'
  rw [uRJ'] at eRJ'
  rw [eOut', eS0', eS1', eA', beq_iff_eq.mp eIJ'.symm, beq_iff_eq.mp eRJ'.symm]
  cases (rEval sij0 α) <;> cases (rEval srj0 α) <;> cases (rEval ui α) <;>
    cases (rEval aik α) <;> cases (rEval vk α) <;> cases (rEval bkj α) <;> rfl

private def outLastBound : Nat := 54 + 2 * 2 ^ 36

private def deriveOutLastStep {n : Nat} {F : CNF n} {st : RawER n}
    (δ : Bool) {piv sij1 sij0 srj1 srj0 ui yj eqIJ eqRJ outS : RawLit}
    (hpiv : WireLt st piv) (hlIJ : WireLt st (if δ then sij1 else sij1.neg))
    (hsrj1 : WireLt st srj1) (heqIJ : WireLt st eqIJ) (heqRJ : WireLt st eqRJ)
    (hlOut : WireLt st (if δ then outS else outS.neg))
    (wIJ : StepEqWitness st eqIJ sij1 sij0 ui yj)
    (wRJ : StepEqWitness st eqRJ srj1 srj0 piv yj)
    (gS : HasXorProdGate st outS sij0 ui srj0)
    (b0 : DAGResBuilder (erExtendedCNF F st.toERExtDefs))
    (iPiv : Nat) (hPiv : b0.HasClause iPiv [piv.toLit hpiv])
    (iLIJ : Nat) (hLIJ : b0.HasClause iLIJ [(if δ then sij1 else sij1.neg).toLit hlIJ])
    (iLRJ : Nat) (hLRJ : b0.HasClause iLRJ [(srj1.neg).toLit hsrj1])
    (iEIJ : Nat) (hEIJ : b0.HasClause iEIJ [eqIJ.toLit heqIJ])
    (iERJ : Nat) (hERJ : b0.HasClause iERJ [eqRJ.toLit heqRJ]) :
    DAGResStepOut b0 outLastBound [(if δ then outS else outS.neg).toLit hlOut] := by
  let H := ((((((((LocalHyps.empty b0).withUnit iPiv _ hPiv).withUnit iLIJ _ hLIJ).withUnit
    iLRJ _ hLRJ).withUnit iEIJ _ hEIJ).withStepEq wIJ).withUnit iERJ _ hERJ).withStepEq
    wRJ).withXorProd gS
  refine H.derive [(if δ then outS else outS.neg).toLit hlOut] (unit_nonTaut _) ?_
  rintro α ⟨⟨⟨⟨⟨⟨⟨⟨_, uPiv⟩, uLIJ⟩, uLRJ⟩, uEIJ⟩, eIJ⟩, uERJ⟩, eRJ⟩, eS⟩
  have uPiv' := unit_rEval uPiv
  have uLRJ' := unitNeg_rEval uLRJ
  have uEIJ' := unit_rEval uEIJ
  have eIJ' := stepEq_rEval eIJ
  have uERJ' := unit_rEval uERJ
  have eRJ' := stepEq_rEval eRJ
  have eS' := xorProd_rEval eS
  rw [uEIJ'] at eIJ'
  rw [uERJ', uPiv', uLRJ'] at eRJ'
  cases δ
  · have uLIJ' : rEval sij1 α = false := unitNeg_rEval uLIJ
    rw [uLIJ'] at eIJ'
    apply goalNeg_rEval
    rw [eS']
    generalize rEval sij0 α = v0 at eIJ' ⊢
    generalize rEval srj0 α = vr at eRJ' ⊢
    generalize rEval ui α = vu at eIJ' ⊢
    generalize rEval yj α = vy at eIJ' eRJ'
    cases v0 <;> cases vr <;> cases vu <;> cases vy <;>
      first | rfl | (exfalso; revert eIJ' eRJ'; decide)
  · have uLIJ' : rEval sij1 α = true := unit_rEval uLIJ
    rw [uLIJ'] at eIJ'
    apply goal_rEval
    simp only [↓reduceIte]
    rw [eS']
    generalize rEval sij0 α = v0 at eIJ' ⊢
    generalize rEval srj0 α = vr at eRJ' ⊢
    generalize rEval ui α = vu at eIJ' ⊢
    generalize rEval yj α = vy at eIJ' eRJ'
    cases v0 <;> cases vr <;> cases vu <;> cases vy <;>
      first | rfl | (exfalso; revert eIJ' eRJ'; decide)

private theorem mul3_le_cube {a b c D : Nat} (ha : a ≤ D) (hb : b ≤ D) (hc : c ≤ D) :
    a * (b * c) ≤ D ^ 3 := by
  have hbc : b * c ≤ D * D := Nat.mul_le_mul hb hc
  calc a * (b * c)
      ≤ D * (D * D) := Nat.mul_le_mul ha hbc
    _ = D ^ 3 := by ring

private theorem mul2_le_cube {a b D : Nat} (ha : a ≤ D) (hb : b ≤ D) (h1 : 1 ≤ D) :
    a * b ≤ D ^ 3 := by
  have hab : a * b ≤ 1 * (D * D) := by simpa using Nat.mul_le_mul ha hb
  exact Nat.le_trans hab (mul3_le_cube h1 (Nat.le_refl D) (Nat.le_refl D))

/-- Explicit universal constant for `schurStepReduction` (`R.size ≤ schurStepConst * (r + s + 2)^3`). -/
def schurStepConst : Nat :=
  69 + (37 + stage0StepConst) + (swapEq0Bound + swapEq1Bound + swapInvBound) +
  pivotStepBound + outInitBound + outEqBound + outLastBound + 8 * (33 + 2 * 2 ^ 25)

private structure SchurAllAlloc (r s : Nat) where
  stMid : RawER (genMatInvVars (r + 1) (s + 1))
  WsMid : StageRaw r s stMid s (Nat.lt_succ_self s)
  P2 : SchurPhase2Alloc r s stMid WsMid
  W0F : StageRaw r s P2.cp.stOut 0 (Nat.zero_lt_succ s)
  hwA0 : ∀ i q, W0F.wA i q = RawLit.ofBase (genVarA i q)
  hwB0 : ∀ q j, W0F.wB q j = RawLit.ofBase (genVarB q j)
  hwS0 : ∀ i j p, W0F.wS i j p = RawLit.ofBase (genVarS i j p)
  trF : SwapTrace r s P2.cp.stOut W0F s (Nat.lt_succ_self s) (WsMid.mono P2.pref)
  ext_le : P2.cp.stOut.defs.length ≤ 69 * (r + s + 2) ^ 3

private def allocSchurAll (r s : Nat) : SchurAllAlloc r s :=
  letBind (allocStage0 r s) fun a0 =>
  letBind (allocSwapChain r s a0.stOut a0.stage s (Nat.le_refl s)) fun sc =>
  letBind (allocSchurPhase2 r s sc.stOut sc.cur) fun P2 =>
  have hp0F : a0.stOut.IsPrefix P2.cp.stOut := sc.pref.trans P2.pref
  let W0F := a0.stage.mono hp0F
  have hW0_eq : (a0.stage.mono sc.pref).mono P2.pref = W0F :=
    StageRaw.mono_mono sc.pref P2.pref a0.stage
  { stMid := sc.stOut
    WsMid := sc.cur
    P2 := P2
    W0F := W0F
    hwA0 := a0.hwA
    hwB0 := a0.hwB
    hwS0 := a0.hwS
    trF := SwapTrace.castW0 hW0_eq (sc.trace.mono P2.pref)
    ext_le := by
      let D := r + s + 2
      have hD1 : 1 ≤ D := by dsimp only [D]; omega
      have hD3_1 : 1 ≤ D ^ 3 := Nat.one_le_pow 3 D hD1
      have hr1 : r + 1 ≤ D := by dsimp only [D]; omega
      have hs1 : s + 1 ≤ D := by dsimp only [D]; omega
      have hrD : r ≤ D := by dsimp only [D]; omega
      have hsD : s ≤ D := by dsimp only [D]; omega
      have he1 := a0.len_le
      have he2 := sc.len_le
      have he3 := P2.len_le
      have hb0 : (r + 1) * ((r + 1) * ((s + 1) * 7)) ≤ 7 * D ^ 3 := by
        calc (r + 1) * ((r + 1) * ((s + 1) * 7))
            = 7 * ((r + 1) * ((r + 1) * (s + 1))) := by ring
          _ ≤ 7 * D ^ 3 := Nat.mul_le_mul_left 7 (mul3_le_cube hr1 hr1 hs1)
      have hb_swG : swapStepGates r ≤ 42 * (D * D) := by
        have hrr : (r + 1) * ((r + 1) * 27) ≤ 27 * (D * D) := by
          calc (r + 1) * ((r + 1) * 27) = 27 * ((r + 1) * (r + 1)) := by ring
            _ ≤ 27 * (D * D) := Nat.mul_le_mul_left 27 (Nat.mul_le_mul hr1 hr1)
        have hr6 : (r + 1) * 6 ≤ 6 * (D * D) := by
          calc (r + 1) * 6 = 6 * ((r + 1) * 1) := by ring
            _ ≤ 6 * (D * D) := Nat.mul_le_mul_left 6 (Nat.mul_le_mul hr1 hD1)
        have h1d : 1 ≤ D * D := Nat.mul_le_mul hD1 hD1
        dsimp only [swapStepGates]; omega
      have hb_sw : s * swapStepGates r ≤ 42 * D ^ 3 := by
        calc s * swapStepGates r
            ≤ D * (42 * (D * D)) := Nat.mul_le_mul hsD hb_swG
          _ = 42 * D ^ 3 := by ring
      have hb_p2 : schurPhase2Gates r s ≤ 18 * D ^ 3 := by
        have q1 : r * (s * 4) ≤ 4 * D ^ 3 := by
          calc r * (s * 4) = 4 * (r * s) := by ring
            _ ≤ 4 * D ^ 3 := Nat.mul_le_mul_left 4 (mul2_le_cube hrD hsD hD1)
        have q2 : r * (r * ((s + 1) * 4)) ≤ 4 * D ^ 3 := by
          calc r * (r * ((s + 1) * 4)) = 4 * (r * (r * (s + 1))) := by ring
            _ ≤ 4 * D ^ 3 := Nat.mul_le_mul_left 4 (mul3_le_cube hrD hrD hs1)
        have q3 : r * (r * (s * 7)) ≤ 7 * D ^ 3 := by
          calc r * (r * (s * 7)) = 7 * (r * (r * s)) := by ring
            _ ≤ 7 * D ^ 3 := Nat.mul_le_mul_left 7 (mul3_le_cube hrD hrD hsD)
        have q4 : genMatInvVars r s ≤ 3 * D ^ 3 := by
          have u1 := mul2_le_cube hrD hsD hD1
          have u2 := mul2_le_cube hsD hrD hD1
          have u3 : (r * r) * (s + 1) ≤ D ^ 3 := by
            rw [Nat.mul_assoc]; exact mul3_le_cube hrD hrD hs1
          dsimp only [genMatInvVars]; omega
        dsimp only [schurPhase2Gates]; omega
      change P2.cp.stOut.defs.length ≤ 69 * D ^ 3
      omega }

private theorem schurStep_size_bound (r s extLen d0Len dsLen pivLen i2Len s2Len l2Len rSteps : Nat)
    (hExt : extLen ≤ 69 * (r + s + 2) ^ 3)
    (u_d0 : d0Len ≤ stage0DerBound r s)
    (u_ds : dsLen ≤ d0Len + (0 + s * swapStageStepBound r))
    (u_piv : pivLen ≤ dsLen + pivotStepBound)
    (u_i2 : i2Len ≤ pivLen + r * (r * outInitBound))
    (u_s2 : s2Len ≤ i2Len + r * (r * (s * outEqBound)))
    (u_l2 : l2Len ≤ s2Len + r * (r * outLastBound))
    (hSteps : rSteps ≤ l2Len + ((r * r) * (8 * s + 2)) * (33 + 2 * 2 ^ 25)) :
    extLen + rSteps ≤ schurStepConst * (r + s + 2) ^ 3 := by
  let D := r + s + 2
  have hD1 : 1 ≤ D := by dsimp only [D]; omega
  have hD3_1 : 1 ≤ D ^ 3 := Nat.one_le_pow 3 D hD1
  have hr1 : r + 1 ≤ D := by dsimp only [D]; omega
  have hs1 : s + 1 ≤ D := by dsimp only [D]; omega
  have hrD : r ≤ D := by dsimp only [D]; omega
  have hsD : s ≤ D := by dsimp only [D]; omega
  have b_s0 : stage0DerBound r s ≤ (37 + stage0StepConst) * D ^ 3 := by
    have c1 : (r + 1) * ((r + 1) * 1) ≤ D ^ 3 := by
      simpa using mul2_le_cube hr1 hr1 hD1
    have c2 : (r + 1) * ((r + 1) * ((s + 1) * stage0StepConst)) ≤ stage0StepConst * D ^ 3 := by
      have h := mul3_le_cube hr1 hr1 hs1
      calc (r + 1) * ((r + 1) * ((s + 1) * stage0StepConst))
          = stage0StepConst * ((r + 1) * ((r + 1) * (s + 1))) := by ring
        _ ≤ stage0StepConst * D ^ 3 := Nat.mul_le_mul_left _ h
    have hdist : (37 + stage0StepConst) * D ^ 3 = 37 * D ^ 3 + stage0StepConst * D ^ 3 := by ring
    dsimp only [stage0DerBound]; omega
  have b_sw : s * swapStageStepBound r ≤
      (swapEq0Bound + swapEq1Bound + swapInvBound) * D ^ 3 := by
    have hrr : (r + 1) * (r + 1) ≤ D * D := Nat.mul_le_mul hr1 hr1
    have h1d : 1 ≤ D * D := Nat.mul_le_mul hD1 hD1
    have hst : swapStageStepBound r ≤
        (swapEq0Bound + swapEq1Bound + swapInvBound) * (D * D) := by
      dsimp only [swapStageStepBound]
      have a1 : (r + 1) * ((r + 1) * swapEq0Bound) ≤ swapEq0Bound * (D * D) := by
        calc (r + 1) * ((r + 1) * swapEq0Bound) = swapEq0Bound * ((r + 1) * (r + 1)) := by ring
          _ ≤ swapEq0Bound * (D * D) := Nat.mul_le_mul_left _ hrr
      have a2 : (r + 1) * ((r + 1) * swapEq1Bound) ≤ swapEq1Bound * (D * D) := by
        calc (r + 1) * ((r + 1) * swapEq1Bound) = swapEq1Bound * ((r + 1) * (r + 1)) := by ring
          _ ≤ swapEq1Bound * (D * D) := Nat.mul_le_mul_left _ hrr
      have a3 : swapInvBound ≤ swapInvBound * (D * D) :=
        by simpa using Nat.mul_le_mul_left swapInvBound h1d
      calc _ ≤ swapEq0Bound * (D * D) + swapEq1Bound * (D * D) + swapInvBound * (D * D) := by omega
        _ = (swapEq0Bound + swapEq1Bound + swapInvBound) * (D * D) := by ring
    calc s * swapStageStepBound r
        ≤ D * ((swapEq0Bound + swapEq1Bound + swapInvBound) * (D * D)) := Nat.mul_le_mul hsD hst
      _ = (swapEq0Bound + swapEq1Bound + swapInvBound) * D ^ 3 := by ring
  have b_piv : pivotStepBound ≤ pivotStepBound * D ^ 3 :=
    by simpa using Nat.mul_le_mul_left pivotStepBound hD3_1
  have b_i2 : r * (r * outInitBound) ≤ outInitBound * D ^ 3 := by
    have h := mul2_le_cube hrD hrD hD1
    calc r * (r * outInitBound) = outInitBound * (r * r) := by ring
      _ ≤ outInitBound * D ^ 3 := Nat.mul_le_mul_left _ h
  have b_s2 : r * (r * (s * outEqBound)) ≤ outEqBound * D ^ 3 := by
    have h := mul3_le_cube hrD hrD hsD
    calc r * (r * (s * outEqBound)) = outEqBound * (r * (r * s)) := by ring
      _ ≤ outEqBound * D ^ 3 := Nat.mul_le_mul_left _ h
  have b_l2 : r * (r * outLastBound) ≤ outLastBound * D ^ 3 := by
    have h := mul2_le_cube hrD hrD hD1
    calc r * (r * outLastBound) = outLastBound * (r * r) := by ring
      _ ≤ outLastBound * D ^ 3 := Nat.mul_le_mul_left _ h
  have b_fin : ((r * r) * (8 * s + 2)) * (33 + 2 * 2 ^ 25) ≤
      (8 * (33 + 2 * 2 ^ 25)) * D ^ 3 := by
    have h8 : 8 * s + 2 ≤ 8 * D := by dsimp only [D]; omega
    have hrr8 : (r * r) * (8 * s + 2) ≤ 8 * D ^ 3 := by
      calc (r * r) * (8 * s + 2)
          ≤ (r * r) * (8 * D) := Nat.mul_le_mul_left _ h8
        _ = 8 * (r * (r * D)) := by ring
        _ ≤ 8 * D ^ 3 := Nat.mul_le_mul_left 8 (mul3_le_cube hrD hrD (Nat.le_refl D))
    calc ((r * r) * (8 * s + 2)) * (33 + 2 * 2 ^ 25)
        ≤ (8 * D ^ 3) * (33 + 2 * 2 ^ 25) := Nat.mul_le_mul_right _ hrr8
      _ = (8 * (33 + 2 * 2 ^ 25)) * D ^ 3 := by ring
  have hStepBound : rSteps ≤
      ((37 + stage0StepConst) + (swapEq0Bound + swapEq1Bound + swapInvBound) +
       pivotStepBound + outInitBound + outEqBound + outLastBound + 8 * (33 + 2 * 2 ^ 25)) * D ^ 3 := by
    calc rSteps
        ≤ l2Len + ((r * r) * (8 * s + 2)) * (33 + 2 * 2 ^ 25) := hSteps
      _ ≤ ((37 + stage0StepConst) * D ^ 3 +
           (swapEq0Bound + swapEq1Bound + swapInvBound) * D ^ 3 +
           pivotStepBound * D ^ 3 + outInitBound * D ^ 3 +
           outEqBound * D ^ 3 + outLastBound * D ^ 3 +
           (8 * (33 + 2 * 2 ^ 25)) * D ^ 3) := by omega
      _ = ((37 + stage0StepConst) + (swapEq0Bound + swapEq1Bound + swapInvBound) +
           pivotStepBound + outInitBound + outEqBound + outLastBound +
           8 * (33 + 2 * 2 ^ 25)) * D ^ 3 := by ring
  dsimp only [schurStepConst]
  calc extLen + rSteps
      ≤ 69 * D ^ 3 +
        ((37 + stage0StepConst) + (swapEq0Bound + swapEq1Bound + swapInvBound) +
         pivotStepBound + outInitBound + outEqBound + outLastBound +
         8 * (33 + 2 * 2 ^ 25)) * D ^ 3 := Nat.add_le_add hExt hStepBound
    _ = (69 + (37 + stage0StepConst) + (swapEq0Bound + swapEq1Bound + swapInvBound) +
         pivotStepBound + outInitBound + outEqBound + outLastBound +
         8 * (33 + 2 * 2 ^ 25)) * D ^ 3 := by ring

private theorem hasClause_unit_congr {N : Nat} {F : CNF N} {b : DAGResBuilder F}
    {idx : Nat} {l₁ l₂ : RawLit} {h₁ : l₁.var < N} {h₂ : l₂.var < N}
    (heq : l₁ = l₂) (hc : b.HasClause idx [l₁.toLit h₁]) :
    b.HasClause idx [l₂.toLit h₂] := by
  subst heq; exact hc

/-- **One-Step Schur-Complement `ERReduction` (`schurStepReduction`):**
Reduces `genMatInvF2CNF (r + 1) (s + 1)` (`A_{(r+1)×(s+1)} · B_{(s+1)×(r+1)} = I_{r+1}` over `𝔽₂`)
constructively to `genMatInvF2CNF r s` in size `≤ schurStepConst * (r + s + 2) ^ 3`. -/
def schurStepReduction (r s : Nat) :
    { R : ERReduction (genMatInvF2CNF (r + 1) (s + 1)) (genMatInvF2CNF r s) //
      R.size ≤ schurStepConst * (r + s + 2) ^ 3 } :=
  letBind (allocSchurAll r s) fun A =>
  let P2 := A.P2
  let stF := P2.cp.stOut
  let WsF := A.WsMid.mono P2.pref
  letBind (deriveStage0 A.W0F A.hwA0 A.hwB0 A.hwS0) fun d0 =>
  letBind (deriveSwapTrace d0.der.start A.trF) fun ds =>
  let r0 := Fin.last r
  let s0 := Fin.last s
  have hs0_succ : s0.succ = Fin.last (s + 1) := Fin.ext (by simp [s0, Fin.last])
  let pLastR0 := d0.hasLast r0 r0
  have hLastR0_eq :
      (if r0 = r0 then RawLit.ofBase (genVarS r0 r0 (Fin.last (s + 1)))
       else (RawLit.ofBase (genVarS r0 r0 (Fin.last (s + 1)))).neg) =
      WsF.wS r0 r0 s0.succ := by
    simp only [↓reduceIte]
    rw [hs0_succ, WsF.wS_last r0 r0]
  have hLastR0 : ds.out.HasClause pLastR0.1 [(WsF.wS r0 r0 s0.succ).toLit (WsF.hS r0 r0 s0.succ)] :=
    hasClause_unit_congr hLastR0_eq (ds.mono _ _ pLastR0.2)
  letBind (derivePivotStep (WsF.hA r0 s0) WsF.hinvU (WsF.heqW r0 r0 s0) (WsF.hS r0 r0 s0.succ)
    WsF.gpCur WsF.ginvU (WsF.stepW r0 r0 s0)
    ds.out ds.hasInv.1 ds.hasInv.2
    (ds.hasStep r0 r0 s0).1 (ds.hasStep r0 r0 s0).2
    pLastR0.1 hLastR0) fun sPiv =>
  let zOut : Fin (s + 1) := ⟨0, Nat.zero_lt_succ s⟩
  letBind (foldDagFin2 outInitBound r r
    (fun i j => [((P2.outS i j zOut).neg).toLit (P2.hOutS i j zOut)])
    sPiv.out
    (fun i j b hm =>
      let p1 := d0.hasInit i.castSucc j.castSucc
      let p2 := d0.hasInit r0 j.castSucc
      have h1_raw : (RawLit.ofBase (genVarS i.castSucc j.castSucc ⟨0, Nat.zero_lt_succ (s + 1)⟩)).neg =
          (WsF.wS i.castSucc j.castSucc zOut.castSucc).neg :=
        congrArg RawLit.neg (WsF.wS_zero i.castSucc j.castSucc).symm
      have h2_raw : (RawLit.ofBase (genVarS r0 j.castSucc ⟨0, Nat.zero_lt_succ (s + 1)⟩)).neg =
          (WsF.wS r0 j.castSucc zOut.castSucc).neg :=
        congrArg RawLit.neg (WsF.wS_zero r0 j.castSucc).symm
      have hc1 : b.HasClause p1.1
          [((WsF.wS i.castSucc j.castSucc zOut.castSucc).neg).toLit (WsF.hS _ _ _)] :=
        hasClause_unit_congr h1_raw (hm _ _ (sPiv.mono _ _ (ds.mono _ _ p1.2)))
      have hc2 : b.HasClause p2.1
          [((WsF.wS r0 j.castSucc zOut.castSucc).neg).toLit (WsF.hS _ _ _)] :=
        hasClause_unit_congr h2_raw (hm _ _ (sPiv.mono _ _ (ds.mono _ _ p2.2)))
      deriveOutInitStep (P2.hOutS i j zOut) (WsF.hS _ _ _) (WsF.hS _ _ _)
        (P2.gOutS i j zOut) b p1.1 hc1 p2.1 hc2)) fun fInit2 =>
  letBind (foldDagFin3 outEqBound r r s
    (fun i j k => [(P2.outEq i j k).toLit (P2.hOutEq i j k)])
    fInit2.out
    (fun i j k b hm =>
      let k0 : Fin (s + 1) := k.castSucc
      let pIJ := ds.hasStep i.castSucc j.castSucc k0
      let pRJ := ds.hasStep r0 j.castSucc k0
      have hIJ : b.HasClause pIJ.1 _ := hm _ _ (fInit2.mono _ _ (sPiv.mono _ _ pIJ.2))
      have hRJ : b.HasClause pRJ.1 _ := hm _ _ (fInit2.mono _ _ (sPiv.mono _ _ pRJ.2))
      have hsucc_eq : (k.succ : Fin (s + 1)).castSucc = k0.succ :=
        Fin.ext (by simp [k0])
      have hgS1 : HasXorProdGate stF (P2.outS i j k.succ)
          (WsF.wS i.castSucc j.castSucc k0.succ)
          (WsF.wA i.castSucc s0) (WsF.wS r0 j.castSucc k0.succ) := by
        have hg := P2.gOutS i j k.succ
        rwa [hsucc_eq] at hg
      deriveOutEqStep (WsF.heqW _ _ k0) (WsF.heqW _ _ k0) (P2.hOutEq i j k)
        (WsF.stepW i.castSucc j.castSucc k0) (WsF.stepW r0 j.castSucc k0)
        (P2.gOutS i j k0) hgS1 (P2.gOutA i k)
        (castStepEq rfl rfl rfl rfl (P2.outB_eq k j) (P2.stepOut i j k))
        b pIJ.1 hIJ pRJ.1 hRJ)) fun fStep2 =>
  letBind (foldDagFin2 outLastBound r r
    (fun i j =>
      [(if i = j then P2.outS i j (Fin.last s) else (P2.outS i j (Fin.last s)).neg).toLit
        (by split_ifs <;> exact P2.hOutS i j _)])
    fStep2.out
    (fun i j b hm =>
      let δ := decide (i = j)
      have hPivB : b.HasClause sPiv.idx [(WsF.wA r0 s0).toLit (WsF.hA r0 s0)] :=
        hm _ _ (fStep2.mono _ _ (fInit2.mono _ _ sPiv.hasC))
      let pLIJ := d0.hasLast i.castSucc j.castSucc
      let pLRJ := d0.hasLast r0 j.castSucc
      let pEIJ := ds.hasStep i.castSucc j.castSucc s0
      let pERJ := ds.hasStep r0 j.castSucc s0
      have hEIJ : b.HasClause pEIJ.1 _ :=
        hm _ _ (fStep2.mono _ _ (fInit2.mono _ _ (sPiv.mono _ _ pEIJ.2)))
      have hERJ : b.HasClause pERJ.1 _ :=
        hm _ _ (fStep2.mono _ _ (fInit2.mono _ _ (sPiv.mono _ _ pERJ.2)))
      have hrj_ne : r0 ≠ j.castSucc := fun h => by
        have hv := congrArg Fin.val h
        simp only [r0, Fin.last, Fin.val_castSucc] at hv
        have := j.isLt; omega
      have hLRJ_raw :
          (if r0 = j.castSucc then RawLit.ofBase (genVarS r0 j.castSucc (Fin.last (s + 1)))
           else (RawLit.ofBase (genVarS r0 j.castSucc (Fin.last (s + 1)))).neg) =
          (WsF.wS r0 j.castSucc s0.succ).neg := by
        simp only [hrj_ne, ↓reduceIte]
        rw [hs0_succ, WsF.wS_last]
      have hLRJ : b.HasClause pLRJ.1
          [((WsF.wS r0 j.castSucc s0.succ).neg).toLit (WsF.hS _ _ _)] :=
        hasClause_unit_congr hLRJ_raw
          (hm _ _ (fStep2.mono _ _ (fInit2.mono _ _ (sPiv.mono _ _ (ds.mono _ _ pLRJ.2)))))
      have hLIJ_raw :
          (if i.castSucc = j.castSucc then
             RawLit.ofBase (genVarS i.castSucc j.castSucc (Fin.last (s + 1)))
           else (RawLit.ofBase (genVarS i.castSucc j.castSucc (Fin.last (s + 1)))).neg) =
          (if δ then WsF.wS i.castSucc j.castSucc s0.succ
           else (WsF.wS i.castSucc j.castSucc s0.succ).neg) := by
        dsimp only [δ]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte, decide_true]; rw [hs0_succ, WsF.wS_last]
        · have hcs : i.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_inj.mp h)
          simp only [hcs, hij, ↓reduceIte, decide_false, Bool.false_eq_true]
          rw [hs0_succ, WsF.wS_last]
      have hlIJ_wlt : WireLt stF (if δ then WsF.wS i.castSucc j.castSucc s0.succ
          else (WsF.wS i.castSucc j.castSucc s0.succ).neg) := by
        split_ifs <;> exact WsF.hS _ _ _
      have hLIJ : b.HasClause pLIJ.1
          [(if δ then WsF.wS i.castSucc j.castSucc s0.succ
            else (WsF.wS i.castSucc j.castSucc s0.succ).neg).toLit hlIJ_wlt] :=
        hasClause_unit_congr hLIJ_raw
          (hm _ _ (fStep2.mono _ _ (fInit2.mono _ _ (sPiv.mono _ _ (ds.mono _ _ pLIJ.2)))))
      have hlOut_wlt : WireLt stF
          (if δ then P2.outS i j (Fin.last s) else (P2.outS i j (Fin.last s)).neg) := by
        split_ifs <;> exact P2.hOutS i j _
      let stOut := deriveOutLastStep δ (WsF.hA r0 s0) hlIJ_wlt (WsF.hS _ _ _)
        (WsF.heqW _ _ s0) (WsF.heqW _ _ s0) hlOut_wlt
        (WsF.stepW i.castSucc j.castSucc s0) (WsF.stepW r0 j.castSucc s0)
        (P2.gOutS i j s0) b sPiv.idx hPivB pLIJ.1 hLIJ pLRJ.1 hLRJ pEIJ.1 hEIJ pERJ.1 hERJ
      have hGoal_raw :
          (if δ then P2.outS i j (Fin.last s) else (P2.outS i j (Fin.last s)).neg) =
          (if i = j then P2.outS i j (Fin.last s) else (P2.outS i j (Fin.last s)).neg) := by
        dsimp only [δ]; by_cases hij : i = j <;> simp [hij]
      dagStepCast stOut (Nat.le_refl _) (congrArg (· :: []) (toLit_congr hGoal_raw hlOut_wlt _))))
    fun fLast2 =>
  letBind (finishGenMatInvERReduction P2.cp P2.hOutS P2.hOutEq P2.stepOut
    fLast2.out
    (fun i j =>
      let p := fInit2.idxs i j
      ⟨p.1, fLast2.mono _ _ (fStep2.mono _ _ p.2)⟩)
    (fun i j k =>
      let p := fStep2.idxs i j k
      ⟨p.1, fLast2.mono _ _ p.2⟩)
    fLast2.idxs) fun fin =>
  ⟨fin.1, schurStep_size_bound r s fin.1.extCount d0.der.out.steps.length ds.out.steps.length
    sPiv.out.steps.length fInit2.out.steps.length fStep2.out.steps.length fLast2.out.steps.length
    fin.1.builder.steps.length (fin.2.1 ▸ A.ext_le)
    (by simpa only [DAGResBuilder.empty, List.length_nil, Nat.zero_add] using d0.der.up)
    ds.up sPiv.up fInit2.up fStep2.up fLast2.up fin.2.2⟩

/-- Explicit `O(n^4)` size constant for `erRefuteRectMatInv`. -/
def rectERConst : Nat := 2 * schurStepConst + 5

/-- Constructive `O(n^4)`-size Extended Resolution refutation of `rectMatInvF2CNF n`
(`A_{(n+1)×n} · B_{n×(n+1)} = I_{n+1}` over `𝔽₂`). -/
def erRefuteRectMatInv :
    (n : Nat) → { π : ERProof (rectMatInvF2CNF n) // π.size ≤ rectERConst * (n + 2) ^ 4 }
  | 0 =>
      let ⟨π0, h0⟩ := erRefuteGen10
      ⟨π0, by
        have h16 : 1 ≤ (0 + 2) ^ 4 := by decide
        have h5 : 5 ≤ rectERConst * (0 + 2) ^ 4 := by
          dsimp only [rectERConst]
          calc 5 ≤ 5 * (0 + 2) ^ 4 := by omega
            _ ≤ (2 * schurStepConst + 5) * (0 + 2) ^ 4 := Nat.mul_le_mul_right _ (by omega)
        exact Nat.le_trans h0 h5⟩
  | k + 1 =>
      let ⟨πk, hπk⟩ := erRefuteRectMatInv k
      let ⟨Rk, hRk⟩ := schurStepReduction (k + 1) k
      let ⟨πNext, hEq⟩ := Rk.pullback πk
      ⟨πNext, by
        let X := k + 2
        have h2X : (k + 1) + k + 2 ≤ 2 * X := by dsimp only [X]; omega
        have hCube : ((k + 1) + k + 2) ^ 3 ≤ 8 * X ^ 3 := by
          calc ((k + 1) + k + 2) ^ 3
              ≤ (2 * X) ^ 3 := Nat.pow_le_pow_left h2X 3
            _ = 8 * X ^ 3 := by ring
        have hRBound : Rk.size ≤ 4 * rectERConst * X ^ 3 := by
          dsimp only [rectERConst]
          calc Rk.size
              ≤ schurStepConst * ((k + 1) + k + 2) ^ 3 := hRk
            _ ≤ schurStepConst * (8 * X ^ 3) := Nat.mul_le_mul_left _ hCube
            _ = (8 * schurStepConst) * X ^ 3 := by ring
            _ ≤ (4 * (2 * schurStepConst + 5)) * X ^ 3 := Nat.mul_le_mul_right _ (by omega)
        have hBinom : X ^ 4 + 4 * X ^ 3 ≤ (X + 1) ^ 4 := by
          have hexp : (X + 1) ^ 4 = X ^ 4 + 4 * X ^ 3 + 6 * X ^ 2 + 4 * X + 1 := by ring
          omega
        have hX1 : X + 1 = (k + 1) + 2 := rfl
        rw [hEq, ← hX1]
        calc Rk.size + πk.size
            ≤ 4 * rectERConst * X ^ 3 + rectERConst * X ^ 4 := Nat.add_le_add hRBound hπk
          _ = rectERConst * (X ^ 4 + 4 * X ^ 3) := by ring
          _ ≤ rectERConst * (X + 1) ^ 4 := Nat.mul_le_mul_left _ hBinom⟩

/-- **Polynomial-Size `ER` Refutations of Rectangular Matrix Inverse (`er_refutes_rect_matrix_identity_poly`):**
`rectMatInvF2CNF n` (`A_{(n+1)×n} · B_{n×(n+1)} = I_{n+1}` over `𝔽₂`) admits explicit Extended
Resolution refutations of size `O(n^4)`. -/
theorem er_refutes_rect_matrix_identity_poly :
    ∃ C : Nat, ∀ n : Nat,
      ∃ π : ERProof (rectMatInvF2CNF n), π.size ≤ C * (n + 2) ^ 4 :=
  ⟨rectERConst, fun n => let ⟨π, hπ⟩ := erRefuteRectMatInv n; ⟨π, hπ⟩⟩

/-- **Polynomial-Size Extended Frege Refutations of Rectangular Matrix Inverse
(`extendedFrege_refutes_rect_matrix_identity_poly`):**
`rectMatInvF2CNF n` (`A_{(n+1)×n} · B_{n×(n+1)} = I_{n+1}` over `𝔽₂`) admits constructive Extended
Frege refutations with simultaneous polynomial step-size and symbol-size bounds. -/
theorem extendedFrege_refutes_rect_matrix_identity_poly :
    ∃ C k : Nat, ∀ n : Nat,
      ∃ π : EFProof (rectMatInvF2CNF n),
        π.size ≤ C * (n + 2) ^ k ∧
        π.symbolSize ≤ C * (n + 2) ^ k := by
  refine efProof_of_erProof_poly
    (fun n => genMatInvVars (n + 1) n) rectMatInvF2CNF id rectERConst 10 3 4
    (fun n c hc => (genMatInvF2CNF_len_width (n + 1) n).2 c hc)
    (fun n => ?_) (fun n => ?_)
    (fun n => let ⟨π, hπ⟩ := erRefuteRectMatInv n; ⟨π, hπ⟩)
  · rw [rectMatInvF2CNF, (genMatInvF2CNF_len_width (n + 1) n).1]
    have h1 : n + 1 ≤ n + 2 := by omega
    have h2 : 8 * n + 2 ≤ 10 * (n + 2) := by omega
    have h3 : 1 ≤ n + 2 := by omega
    calc ((n + 1) * (n + 1)) * (8 * n + 2)
        ≤ ((n + 2) * (n + 2)) * (10 * (n + 2)) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h1) h2
      _ = 10 * ((n + 2) ^ 3 * 1) := by ring
      _ ≤ 10 * ((n + 2) ^ 3 * (n + 2)) :=
          Nat.mul_le_mul_left 10 (Nat.mul_le_mul_left _ h3)
      _ = 10 * (n + 2) ^ 4 := by ring
  · dsimp only [genMatInvVars, id]
    have h1 : n + 1 ≤ n + 2 := by omega
    have h0 : n ≤ n + 2 := by omega
    have h3 : 1 ≤ n + 2 := by omega
    have p1 : (n + 1) * n ≤ (n + 2) ^ 4 := by
      calc (n + 1) * n ≤ (n + 2) * (n + 2) := Nat.mul_le_mul h1 h0
        _ = (n + 2) ^ 2 * 1 * 1 := by ring
        _ ≤ (n + 2) ^ 2 * (n + 2) * (n + 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) h3
        _ = (n + 2) ^ 4 := by ring
    have p2 : n * (n + 1) ≤ (n + 2) ^ 4 := by rw [Nat.mul_comm]; exact p1
    have p3 : ((n + 1) * (n + 1)) * (n + 1) ≤ (n + 2) ^ 4 := by
      calc ((n + 1) * (n + 1)) * (n + 1)
          ≤ ((n + 2) * (n + 2)) * (n + 2) := Nat.mul_le_mul (Nat.mul_le_mul h1 h1) h1
        _ = (n + 2) ^ 3 * 1 := by ring
        _ ≤ (n + 2) ^ 3 * (n + 2) := Nat.mul_le_mul_left _ h3
        _ = (n + 2) ^ 4 := by ring
    calc (n + 1) * n + n * (n + 1) + ((n + 1) * (n + 1)) * (n + 1)
        ≤ (n + 2) ^ 4 + (n + 2) ^ 4 + (n + 2) ^ 4 := by omega
      _ = 3 * (n + 2) ^ 4 := by ring

end PNP.HardMatrixIdentitiesER



