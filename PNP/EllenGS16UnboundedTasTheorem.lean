/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Ovens23SwapModelCore
import PNP.HelmiHPW11TimestampModelCore
import PNP.EllenGS16SyncHierarchyCore
import PNP.EllenGS16MaxRegAndIncTheorem
import PNP.EllenGS16BufferPackingBoundsTheorem
import PNP.EllenGS16SwapAndUnboundedTasTheorem

/-!
# Unbounded Test-and-Set Lower Bound and Unary Round Lifting (EGSZ 2016/2020, Section 9)

This module formalizes Section 9 of Faith Ellen, Rati Gelashvili, Nir Shavit, and Leqi Zhu,
*"A Complexity-Based Hierarchy for Multiprocessor Synchronization"* (`PODC 2016`,
`doi:10.1145/2933057.2933113`; *Distributed Computing* **33**:21–37, 2020,
`doi:10.1007/s00446-019-00361-3`; `arXiv:1607.06139v2`), complementing Section 8 in
`PNP.EllenGS16SwapAndUnboundedTasTheorem`:

1. **Test-and-Set and Read Impossibility (`Section 9`, `Lemma 9.1`, `Theorem 9.2`, `[EllenGS16-E8]`):**
   - `erratum_E8_unsplit_beta_diversion`: `n = 3` counterexample showing that an unsplit
     multi-step prefix `β` reading outside `L_k` can divert when `ψ` or `ψ'` runs earlier,
     breaking indistinguishability between `Cα_kξψψ'β` and `Cα_kξψβψ'` (and `Cα_kξψβ`).
   - `lemma91_split_step` & `lemma91_repaired`: repaired `Lemma 9.1` splitting `β = β_pre · τ_z`
     where `β_pre` performs only reads and `TAS`s on already-set locations `L_k` (preserving
     every object in `Cα_kξ`) and commuting only the single step `τ_z = TAS(r)` past `ψ`.
   - `theorem92_readTas_sp_infty`: for `n ≥ 3` and any finite `c`, no `DetAlgo n c (fun _ =>
     readTasObjSpec) Bool Bool` solves obstruction-free binary consensus (`SP({read, TAS}, n) = ∞`),
     together with `m`-valued corollary `theorem92_readTas_m_valued_sp_infty` (`m ≥ 2`).
2. **Unbounded-Address Prefix-Monotone Track Consensus (`Theorem 9.3`, Part 1):**
   - Unbounded-address deterministic model `InfDetAlgo` with `m`-track gap-`2` racing counters
     over both `readWrite1ObjSpec` and `readTasObjSpec` (`InfDetAlgo.SolvesOFConsensus`, proved
     in `trackInfReadWrite1Algo_solves` and `trackInfReadTasAlgo_solves`).
   - Finite `m * (K + 1)` prefix-monotone track consensus (`theorem93_unbounded_readWrite1_and_readTas`)
     and Section 9.3 unary designated-slot round lifting (`theorem94_unary_slot_lift`, excluding
     `[Bow11]`) live in `PNP.EllenGS16UnarySlotTheorem`.
-/

set_option autoImplicit false

namespace PNP.EllenGS16UnboundedTasTheorem

open PNP.Ovens23SwapModelCore
open PNP.HelmiHPW11TimestampModelCore
open PNP.EllenGS16SyncHierarchyCore
open PNP.EllenGS16MaxRegAndIncTheorem
open PNP.EllenGS16BufferPackingBoundsTheorem
open PNP.EllenGS16SwapAndUnboundedTasTheorem

/-! ## Section 9.1: Unbounded `{read, TAS}` Lower Bound (`Lemma 9.1`, `Theorem 9.2`, `[E8]`) -/

section ReadTasLowerBound

private inductive E8CounterState where
  | p0Init
  | p0Wait
  | p0Done (out : Bool)
  | p1Init
  | p1Done
  | zRead2
  | zBranched (sawTwo : Bool)
  | zDone
  deriving DecidableEq

/-- Explicit `3`-process, `3`-object `{read, TAS}` deterministic algorithm witnessing the
`[EllenGS16-E8]` unsplit multi-step `β` diversion in `Lemma 9.1`. -/
def e8CounterAlgo : DetAlgo 3 3 (fun _ => readTasObjSpec) Bool Bool where
  State := E8CounterState
  initState := fun p _ =>
    if p.val = 0 then .p0Init
    else if p.val = 1 then .p1Init
    else .zRead2
  decided := fun
    | .p0Done out => some out
    | .p1Done => some true
    | .zDone => some false
    | _ => none
  nextAct := fun _ s =>
    match s with
    | .p0Init => some ⟨0, .tas⟩
    | .p0Wait => some ⟨1, .read⟩
    | .p0Done _ => none
    | .p1Init => some ⟨2, .tas⟩
    | .p1Done => none
    | .zRead2 => some ⟨2, .read⟩
    | .zBranched false => some ⟨1, .tas⟩
    | .zBranched true => some ⟨0, .tas⟩
    | .zDone => none
  stepLocal := fun _ s => s
  stepObj := fun _ s _ resp =>
    match s with
    | .p0Init => .p0Wait
    | .p0Wait => .p0Done resp
    | .p0Done out => .p0Done out
    | .p1Init => .p1Done
    | .p1Done => .p1Done
    | .zRead2 => .zBranched resp
    | .zBranched _ => .zDone
    | .zDone => .zDone
  stepLocal_decided_mono := fun _ s _ hv => hv
  stepObj_decided_mono := fun _ s _ _ _ hv => by
    cases s with
    | p0Done _ | p1Done | zDone => simpa using hv
    | p0Init | p0Wait | p1Init | zRead2 | zBranched _ => cases hv

/-- **`[EllenGS16-E8]` Counterexample to Unsplit Multi-Step `β` Commutation (`Lemma 9.1`):**
In `e8CounterAlgo` from reachable configuration `C₀` (with `L_k = {0}` set to `true`), `β = [2, 2]`
is the shortest prefix of `z = 2`'s solo run performing a `TAS` outside `L_k` (first `read(2)`,
then `TAS(1)` with `r = 1 ∉ L_k`), and `ψ' = [1]` performs `TAS(2)` outside `L_k ∪ {1}`.
Because `β` is not split before `TAS(1)`, `C₀ · (ψ' ++ β)` diverts `z` into `TAS(0)` (`objVal 1 =
false`), distinguishing `C₀ · (ψ' ++ β)` from both `C₀ · (β ++ ψ')` and `C₀ · β` even to `p₀ = 0`. -/
theorem erratum_E8_unsplit_beta_diversion :
    let inp : Fin 3 → Bool := fun p => decide (p.val ≠ 2)
    let C0 := e8CounterAlgo.exec (e8CounterAlgo.initConfig inp) [0]
    let beta : List (Fin 3) := [2, 2]
    let psiPrime : List (Fin 3) := [1]
    e8CounterAlgo.Reachable C0 ∧
    C0.objVal 0 = true ∧ C0.objVal 1 = false ∧ C0.objVal 2 = false ∧
    e8CounterAlgo.nextAct 2 ((e8CounterAlgo.step C0 2).procState 2) = some ⟨1, .tas⟩ ∧
    e8CounterAlgo.nextAct 1 (C0.procState 1) = some ⟨2, .tas⟩ ∧
    (e8CounterAlgo.exec C0 (psiPrime ++ beta)).objVal 1 = false ∧
    (e8CounterAlgo.exec C0 (beta ++ psiPrime)).objVal 1 = true ∧
    (e8CounterAlgo.exec C0 beta).objVal 1 = true ∧
    e8CounterAlgo.decided ((e8CounterAlgo.exec C0 (psiPrime ++ beta ++ [0])).procState 0) =
      some false ∧
    e8CounterAlgo.decided ((e8CounterAlgo.exec C0 (beta ++ psiPrime ++ [0])).procState 0) =
      some true := by
  refine ⟨⟨_, [0], rfl⟩, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩

/-- In any `{read, TAS}` deterministic algorithm, any object already `true` stays `true` after
a single step. -/
lemma readTas_objVal_true_mono {n numObj : ℕ}
    (A : DetAlgo n numObj (fun _ => readTasObjSpec) Bool Bool)
    (C : DetConfig A) (p : Fin n) {r : Fin numObj} (hr : C.objVal r = true) :
    (A.step C p).objVal r = true := by
  unfold DetAlgo.step
  cases A.decided (C.procState p) with
  | some _ => exact hr
  | none =>
    cases A.nextAct p (C.procState p) with
    | none => exact hr
    | some act =>
      rcases act with ⟨o, op⟩
      dsimp only
      by_cases hor : r = o
      · subst hor
        simp only [↓reduceDIte, readTasObjSpec]
        cases op with
        | read => exact hr
        | tas => rfl
      · simp [hor, hr]

/-- In any `{read, TAS}` deterministic algorithm, any object already `true` stays `true` across
any schedule `α`. -/
lemma readTas_exec_objVal_true_mono {n numObj : ℕ}
    (A : DetAlgo n numObj (fun _ => readTasObjSpec) Bool Bool)
    (C : DetConfig A) (α : List (Fin n)) {r : Fin numObj} (hr : C.objVal r = true) :
    (A.exec C α).objVal r = true := by
  induction α generalizing C with
  | nil => exact hr
  | cons p α ih => exact ih (A.step C p) (readTas_objVal_true_mono A C p hr)

/-- Count of `{read, TAS}` shared objects currently holding `true`. -/
def readTasTrueCount {n numObj : ℕ}
    {A : DetAlgo n numObj (fun _ => readTasObjSpec) Bool Bool} (C : DetConfig A) : ℕ :=
  (Finset.univ.filter (fun r : Fin numObj => C.objVal r = true)).card

/-- If `C'` preserves every `true` object of `C` and makes some previously `false` object `r`
become `true`, then `readTasTrueCount C + 1 ≤ readTasTrueCount C'`. -/
lemma readTasTrueCount_add_one {n numObj : ℕ}
    {A : DetAlgo n numObj (fun _ => readTasObjSpec) Bool Bool}
    {C C' : DetConfig A} {r : Fin numObj}
    (hmono : ∀ o : Fin numObj, C.objVal o = true → C'.objVal o = true)
    (hfalse : C.objVal r = false) (htrue : C'.objVal r = true) :
    readTasTrueCount C + 1 ≤ readTasTrueCount C' := by
  classical
  let S := Finset.univ.filter (fun o : Fin numObj => C.objVal o = true)
  let S' := Finset.univ.filter (fun o : Fin numObj => C'.objVal o = true)
  have hr_not : r ∉ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hfalse]; exact Bool.false_ne_true
  have hr_mem : r ∈ S' := by
    simp only [S', Finset.mem_filter, Finset.mem_univ, true_and]
    exact htrue
  have hsub : insert r S ⊆ S' := by
    intro o ho
    rcases Finset.mem_insert.mp ho with rfl | hoS
    · exact hr_mem
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hoS
      simp only [S', Finset.mem_filter, Finset.mem_univ, true_and]
      exact hmono o hoS
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hr_not] at hle
  exact hle

/-- Two single `{read, TAS}` steps by distinct processes `p ≠ q` poised to perform `.tas` on
distinct objects `o₁ ≠ o₂` commute (`A.step (A.step C p) q = A.step (A.step C q) p`). -/
lemma readTas_step_commute_ne {n numObj : ℕ}
    (A : DetAlgo n numObj (fun _ => readTasObjSpec) Bool Bool)
    (C : DetConfig A) {p q : Fin n} (hpq : p ≠ q)
    {o₁ o₂ : Fin numObj} (ho : o₁ ≠ o₂)
    (hdp : A.decided (C.procState p) = none)
    (hdq : A.decided (C.procState q) = none)
    (hap : A.nextAct p (C.procState p) = some ⟨o₁, .tas⟩)
    (haq : A.nextAct q (C.procState q) = some ⟨o₂, .tas⟩) :
    A.step (A.step C p) q = A.step (A.step C q) p := by
  have step_tas : ∀ (E : DetConfig A) (u : Fin n) (o : Fin numObj),
      A.decided (E.procState u) = none →
      A.nextAct u (E.procState u) = some ⟨o, .tas⟩ →
      A.step E u =
        { objVal := Function.update E.objVal o true
          procState := Function.update E.procState u (A.stepObj u (E.procState u) o (E.objVal o)) } := by
    intro E u o hdu hau
    ext y
    · unfold DetAlgo.step; rw [hdu, hau]; dsimp only
      by_cases hy : y = o
      · subst hy; simp [readTasObjSpec]
      · simp [hy]
    · unfold DetAlgo.step; rw [hdu, hau]
  have hCp := step_tas C p o₁ hdp hap
  have hCq := step_tas C q o₂ hdq haq
  have hCpq := step_tas (A.step C p) q o₂
    (by rw [hCp]; dsimp only; rw [Function.update_of_ne hpq.symm]; exact hdq)
    (by rw [hCp]; dsimp only; rw [Function.update_of_ne hpq.symm]; exact haq)
  have hCqp := step_tas (A.step C q) p o₁
    (by rw [hCq]; dsimp only; rw [Function.update_of_ne hpq]; exact hdp)
    (by rw [hCq]; dsimp only; rw [Function.update_of_ne hpq]; exact hap)
  rw [hCpq, hCqp, hCp, hCq]
  ext x
  · dsimp only
    by_cases h1 : x = o₁ <;> by_cases h2 : x = o₂
    · exact False.elim (ho (h1.symm.trans h2))
    · subst h1; simp [ho]
    · subst h2; simp [ho.symm]
    · simp [h1, h2]
  · dsimp only
    rw [Function.update_of_ne hpq.symm, Function.update_of_ne hpq,
      Function.update_of_ne ho.symm, Function.update_of_ne ho]
    by_cases hyp : x = p <;> by_cases hyq : x = q
    · exact False.elim (hpq (hyp.symm.trans hyq))
    · subst hyp; simp [hpq]
    · subst hyq; simp [hpq.symm]
    · simp [hyp, hyq]

private lemma detAlgoToAbstract_exec_eq {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    (A : DetAlgo n numObj obj Bool Bool) (hA : A.SolvesOFBinaryConsensus)
    (C : DetConfig A) (α : List (Fin n)) :
    (detAlgoToAbstract A hA).exec C α = A.exec C α := by
  induction α generalizing C with
  | nil => rfl
  | cons p α ih => exact ih (A.step C p)

private lemma readTas_step_preserves_obj_of_not_tas_false {n numObj : ℕ}
    (A : DetAlgo n numObj (fun _ => readTasObjSpec) Bool Bool)
    (C : DetConfig A) (p : Fin n)
    (hno : ¬ ∃ o : Fin numObj,
      A.decided (C.procState p) = none ∧
      A.nextAct p (C.procState p) = some ⟨o, .tas⟩ ∧
      C.objVal o = false) :
    (A.step C p).objVal = C.objVal := by
  unfold DetAlgo.step
  cases hdec : A.decided (C.procState p) with
  | some _ => rfl
  | none =>
    cases hact : A.nextAct p (C.procState p) with
    | none => rfl
    | some act =>
      rcases act with ⟨o, op⟩
      dsimp only
      ext o'
      by_cases hoo : o' = o
      · subst hoo
        simp only [↓reduceDIte, readTasObjSpec]
        cases op with
        | read => rfl
        | tas =>
          cases hval : C.objVal o' with
          | true => rfl
          | false => exact False.elim (hno ⟨o', hdec, hact, hval⟩)
      · simp [hoo]

private lemma detAlgo_solo_decides_of_not_canDecide {n numObj : ℕ}
    (A : DetAlgo n numObj (fun _ => readTasObjSpec) Bool Bool)
    (hA : A.SolvesOFBinaryConsensus)
    {P : Finset (Fin n)} {C : DetConfig A} (hC : A.Reachable C)
    {p : Fin n} (hp : p ∈ P) {b : Bool}
    (hnot : ¬ SysCanDecide (detAlgoToAbstract A hA) P C (!b)) :
    ∃ t : ℕ, A.decided ((A.exec C (List.replicate t p)).procState p) = some b := by
  obtain ⟨t, ht⟩ := hA.obstructionFree C hC p
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ht
  cases hw_eq : (w == b) with
  | true =>
    have hwb : w = b := by simpa using hw_eq
    exact ⟨t, hwb ▸ hw⟩
  | false =>
    have hwnb : w = !b := by cases w <;> cases b <;> simp_all
    exfalso
    exact hnot ⟨List.replicate t p, fun q hq => by
      rw [(List.mem_replicate.mp hq).2]; exact hp, p, hp, by
      rw [detAlgoToAbstract_exec_eq]; exact hwnb ▸ hw⟩

private lemma exists_third_proc {n : ℕ} {P : Finset (Fin n)} (hP : 3 ≤ P.card)
    {p₀ p₁ : Fin n} (hp₀ : p₀ ∈ P) (hp₁ : p₁ ∈ P) (hne : p₀ ≠ p₁) :
    ∃ z ∈ P, z ≠ p₀ ∧ z ≠ p₁ := by
  have hc1 : ((P.erase p₀).erase p₁).card = P.card - 2 := by
    have hp₁_er : p₁ ∈ P.erase p₀ := Finset.mem_erase.mpr ⟨hne.symm, hp₁⟩
    rw [Finset.card_erase_of_mem hp₁_er, Finset.card_erase_of_mem hp₀]; omega
  have hpos : 0 < ((P.erase p₀).erase p₁).card := by omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
  have hz1 := Finset.mem_erase.mp hz
  have hz2 := Finset.mem_erase.mp hz1.2
  exact ⟨z, hz2.2, hz2.1, hz1.1⟩

/-- **Repaired `Lemma 9.1` Inductive Step (`[EllenGS16-E8]`):**
Given `3 ≤ P.card` and a reachable configuration `C` where `P` is bivalent for `A : DetAlgo n
numObj (fun _ => readTasObjSpec) Bool Bool`, there exists a `P`-only execution `ξ ++ β_pre ++
ψ ++ [z]` where:
- `D₁ = A.exec C ξ` gives solo-deciding pair `(p₀, p₁)` and `D' = A.exec D₁ β_pre` preserves EVERY
  shared object of `D₁` (`D'.objVal = D₁.objVal`),
- `ψ` only uses `{p₀, p₁}` (possibly `[]`),
- the single final step `[z]` executes `TAS(r)` on some `r` with `D₁.objVal r = false`, so the
  ending configuration `E = A.exec D₁ (β_pre ++ ψ ++ [z])` keeps `P` bivalent and strictly
  increases `readTasTrueCount` (`readTasTrueCount C + 1 ≤ readTasTrueCount E`). -/
theorem lemma91_split_step {n numObj : ℕ}
    (A : DetAlgo n numObj (fun _ => readTasObjSpec) Bool Bool)
    (hA : A.SolvesOFBinaryConsensus)
    {P : Finset (Fin n)} (hP : 3 ≤ P.card)
    {C : DetConfig A} (hC : A.Reachable C)
    (hbiv : SysBivalent (detAlgoToAbstract A hA) P C) :
    ∃ (ξ β_pre ψ : List (Fin n)) (z : Fin n) (r : Fin numObj),
      ScheduleOnly P ξ ∧ ScheduleOnly P β_pre ∧ ScheduleOnly P ψ ∧ z ∈ P ∧
      (A.exec (A.exec C ξ) β_pre).objVal = (A.exec C ξ).objVal ∧
      (A.exec C ξ).objVal r = false ∧
      (A.exec C (ξ ++ β_pre ++ ψ ++ [z])).objVal r = true ∧
      SysBivalent (detAlgoToAbstract A hA) P (A.exec C (ξ ++ β_pre ++ ψ ++ [z])) ∧
      readTasTrueCount C + 1 ≤ readTasTrueCount (A.exec C (ξ ++ β_pre ++ ψ ++ [z])) := by
  have hP2 : 2 ≤ P.card := by omega
  obtain ⟨ξ, hξ, p₀, hp₀, p₁, hp₁, hpne, ⟨t₀, ht₀⟩, ⟨t₁, ht₁⟩⟩ :=
    lemma66_detAlgo_solo_deciding_pair A hA hP2 hC hbiv
  let D₁ := A.exec C ξ
  have hD₁ : A.Reachable D₁ := det_reachable_exec hC ξ
  obtain ⟨z, hzP, hzp₀, hzp₁⟩ := exists_third_proc hP hp₀ hp₁ hpne
  obtain ⟨tz, htz⟩ := hA.obstructionFree D₁ hD₁ z
  obtain ⟨vz, hvz⟩ := Option.isSome_iff_exists.mp htz
  let GoodStep : ℕ → Prop := fun s =>
    ∃ r : Fin numObj,
      A.decided ((A.exec D₁ (List.replicate s z)).procState z) = none ∧
      A.nextAct z ((A.exec D₁ (List.replicate s z)).procState z) = some ⟨r, .tas⟩ ∧
      D₁.objVal r = false
  have hex_good : ∃ s < tz, GoodStep s := by
    by_contra hnone
    have hno_all : ∀ s < tz, ¬ GoodStep s := fun s hs hgs => hnone ⟨s, hs, hgs⟩
    have hobj_eq : ∀ s ≤ tz, (A.exec D₁ (List.replicate s z)).objVal = D₁.objVal := by
      intro s hs
      induction s with
      | zero => rfl
      | succ s ih =>
        have ih' := ih (Nat.le_of_lt hs)
        rw [List.replicate_add, DetAlgo.exec_append, List.replicate_one,
          DetAlgo.exec_cons, DetAlgo.exec_nil]
        rw [readTas_step_preserves_obj_of_not_tas_false A _ z]
        · exact ih'
        · rintro ⟨r, hd, ha, hval⟩
          exact hno_all s hs ⟨r, hd, ha, by rwa [← ih']⟩
    let D_z := A.exec D₁ (List.replicate tz z)
    have hDz_obj : D_z.objVal = D₁.objVal := hobj_eq tz le_rfl
    have hnot_p₀ : p₀ ∉ List.replicate tz z := fun h => hzp₀.symm (List.mem_replicate.mp h).2
    have hnot_p₁ : p₁ ∉ List.replicate tz z := fun h => hzp₁.symm (List.mem_replicate.mp h).2
    have hind_p₀ : (A.exec D_z (List.replicate t₀ p₀)).procState p₀ =
        (A.exec D₁ (List.replicate t₀ p₀)).procState p₀ :=
      (A.exec_indist_all_obj (P := fun q => q = p₀) D_z D₁ (List.replicate t₀ p₀)
        (fun q hq => by subst hq; exact A.exec_procState_of_not_mem D₁ _ hnot_p₀)
        hDz_obj (fun q hq => (List.mem_replicate.mp hq).2)).1 p₀ rfl
    have hind_p₁ : (A.exec D_z (List.replicate t₁ p₁)).procState p₁ =
        (A.exec D₁ (List.replicate t₁ p₁)).procState p₁ :=
      (A.exec_indist_all_obj (P := fun q => q = p₁) D_z D₁ (List.replicate t₁ p₁)
        (fun q hq => by subst hq; exact A.exec_procState_of_not_mem D₁ _ hnot_p₁)
        hDz_obj (fun q hq => (List.mem_replicate.mp hq).2)).1 p₁ rfl
    cases vz with
    | false =>
      have hz_still : A.decided ((A.exec D_z (List.replicate t₁ p₁)).procState z) = some false :=
        A.exec_decided_mono D_z _ hvz
      have hp1_dec : A.decided ((A.exec D_z (List.replicate t₁ p₁)).procState p₁) = some true := by
        rw [hind_p₁]; exact ht₁
      exact Bool.false_ne_true (hA.agreement _ (det_reachable_exec (det_reachable_exec hD₁ _) _)
        z p₁ false true hz_still hp1_dec)
    | true =>
      have hz_still : A.decided ((A.exec D_z (List.replicate t₀ p₀)).procState z) = some true :=
        A.exec_decided_mono D_z _ hvz
      have hp0_dec : A.decided ((A.exec D_z (List.replicate t₀ p₀)).procState p₀) = some false := by
        rw [hind_p₀]; exact ht₀
      exact Bool.false_ne_true.symm (hA.agreement _ (det_reachable_exec (det_reachable_exec hD₁ _) _)
        z p₀ true false hz_still hp0_dec)
  classical
  have hex_nat : ∃ s : ℕ, GoodStep s := ⟨hex_good.choose, hex_good.choose_spec.2⟩
  let s := Nat.find hex_nat
  have hs_spec : GoodStep s := Nat.find_spec hex_nat
  have hs_min : ∀ k < s, ¬ GoodStep k := fun k hk => Nat.find_min hex_nat hk
  rcases hs_spec with ⟨r, hdr, har, hr_false⟩
  let β_pre := List.replicate s z
  have hβ_pre_only : ScheduleOnly P β_pre := fun x hx => by
    rw [(List.mem_replicate.mp hx).2]; exact hzP
  let D' := A.exec D₁ β_pre
  have hD'_reach : A.Reachable D' := det_reachable_exec hD₁ β_pre
  have hD'_obj : D'.objVal = D₁.objVal := by
    have hpref : ∀ k ≤ s, (A.exec D₁ (List.replicate k z)).objVal = D₁.objVal := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        have ih' := ih (Nat.le_of_lt hk)
        rw [List.replicate_add, DetAlgo.exec_append, List.replicate_one,
          DetAlgo.exec_cons, DetAlgo.exec_nil]
        rw [readTas_step_preserves_obj_of_not_tas_false A _ z]
        · exact ih'
        · rintro ⟨o, hdo, hao, hvo⟩
          exact hs_min k hk ⟨o, hdo, hao, by rwa [← ih']⟩
    exact hpref s le_rfl
  have hD'_p0 : A.decided ((A.exec D' (List.replicate t₀ p₀)).procState p₀) = some false := by
    have hnot : p₀ ∉ β_pre := fun h => hzp₀.symm (List.mem_replicate.mp h).2
    have hind := (A.exec_indist_all_obj (P := fun x => x = p₀) D' D₁ (List.replicate t₀ p₀)
      (fun x hx => by subst hx; exact A.exec_procState_of_not_mem D₁ β_pre hnot)
      hD'_obj (fun x hx => (List.mem_replicate.mp hx).2)).1 p₀ rfl
    rw [hind]; exact ht₀
  have hD'_p1 : A.decided ((A.exec D' (List.replicate t₁ p₁)).procState p₁) = some true := by
    have hnot : p₁ ∉ β_pre := fun h => hzp₁.symm (List.mem_replicate.mp h).2
    have hind := (A.exec_indist_all_obj (P := fun x => x = p₁) D' D₁ (List.replicate t₁ p₁)
      (fun x hx => by subst hx; exact A.exec_procState_of_not_mem D₁ β_pre hnot)
      hD'_obj (fun x hx => (List.mem_replicate.mp hx).2)).1 p₁ rfl
    rw [hind]; exact ht₁
  have hr_step_true : ∀ E : DetConfig A, E.procState z = D'.procState z →
      (A.step E z).objVal r = true := by
    intro E hEz
    unfold DetAlgo.step
    rw [hEz, hdr, har]
    simp [readTasObjSpec]
  let E₀ := A.step D' z
  have hE₀_reach : A.Reachable E₀ := det_reachable_step hD'_reach z
  have hE₀_r : E₀.objVal r = true := hr_step_true D' rfl
  have hE₀_cnt : readTasTrueCount C + 1 ≤ readTasTrueCount E₀ := by
    refine readTasTrueCount_add_one (fun o ho => ?_) (by
      cases hCr : C.objVal r with
      | false => rfl
      | true =>
        exact absurd (readTas_exec_objVal_true_mono A C ξ hCr)
          (by rw [hr_false]; exact Bool.false_ne_true)) hE₀_r
    exact readTas_objVal_true_mono A D' z
      (by rw [hD'_obj]; exact readTas_exec_objVal_true_mono A C ξ ho)
  by_cases hbivE0 : SysBivalent (detAlgoToAbstract A hA) {p₀, p₁} E₀
  · have hbivP : SysBivalent (detAlgoToAbstract A hA) P E₀ := by
      refine sysBivalent_mono (detAlgoToAbstract A hA) ?_ hbivE0
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact hp₀
      · rw [Finset.mem_singleton.mp hx1]; exact hp₁
    have hE₀_eq : A.exec C (ξ ++ β_pre ++ [] ++ [z]) = E₀ := by
      simp [D₁, D', E₀, DetAlgo.exec_append]
    refine ⟨ξ, β_pre, [], z, r, hξ, hβ_pre_only, scheduleOnly_nil P, hzP, hD'_obj, hr_false, ?_, ?_, ?_⟩
    · rw [hE₀_eq]; exact hE₀_r
    · rw [hE₀_eq]; exact hbivP
    · rw [hE₀_eq]; exact hE₀_cnt
  · have hE₀_not_can : ∃ b : Bool,
        ¬ SysCanDecide (detAlgoToAbstract A hA) {p₀, p₁} E₀ (!b) := by
      by_cases h0 : SysCanDecide (detAlgoToAbstract A hA) {p₀, p₁} E₀ true
      · by_cases h1 : SysCanDecide (detAlgoToAbstract A hA) {p₀, p₁} E₀ false
        · exact False.elim (hbivE0 ⟨h1, h0⟩)
        · exact ⟨true, by simpa using h1⟩
      · exact ⟨false, by simpa using h0⟩
    rcases hE₀_not_can with ⟨b, hnot_nb⟩
    let q : Fin n := if b then p₀ else p₁
    let p_obs : Fin n := if b then p₁ else p₀
    let t_q : ℕ := if b then t₀ else t₁
    have hp_obs_mem : p_obs ∈ ({p₀, p₁} : Finset (Fin n)) := by
      cases b <;> simp [p_obs]
    have hqP : q ∈ P := by cases b <;> simp [q, hp₀, hp₁]
    have hp_obs_P : p_obs ∈ P := by cases b <;> simp [p_obs, hp₀, hp₁]
    have hq_ne_obs : q ≠ p_obs := by cases b <;> simp [q, p_obs, hpne, hpne.symm]
    have hq_ne_z : q ≠ z := by cases b <;> simp [q, hzp₀.symm, hzp₁.symm]
    have hobs_ne_z : p_obs ≠ z := by cases b <;> simp [p_obs, hzp₀.symm, hzp₁.symm]
    have hq_dec_nb : A.decided ((A.exec D' (List.replicate t_q q)).procState q) = some (!b) := by
      cases b <;> simp [q, t_q, hD'_p0, hD'_p1]
    let Qpred : ℕ → Prop := fun m =>
      ∃ t : ℕ, A.decided ((A.exec (A.step (A.exec D' (List.replicate m q)) z)
        (List.replicate t p_obs)).procState p_obs) = some b
    have hQ0 : Qpred 0 := by
      simpa [Qpred, E₀] using detAlgo_solo_decides_of_not_canDecide A hA hE₀_reach hp_obs_mem hnot_nb
    have hQtq : ¬ Qpred t_q := by
      rintro ⟨t, ht⟩
      let Eend := A.step (A.exec D' (List.replicate t_q q)) z
      let Efinal := A.exec Eend (List.replicate t p_obs)
      have hEend_reach : A.Reachable Eend := det_reachable_step (det_reachable_exec hD'_reach _) z
      have hq_end : A.decided (Eend.procState q) = some (!b) := by
        rw [A.step_procState_ne _ z hq_ne_z]; exact hq_dec_nb
      have hq_final : A.decided (Efinal.procState q) = some (!b) :=
        A.exec_decided_mono Eend _ hq_end
      have hagree := hA.agreement Efinal (det_reachable_exec hEend_reach _) q p_obs (!b) b hq_final ht
      cases b <;> cases hagree
    obtain ⟨m, hm_lt, hQm, hQm1⟩ := exists_last_pred_before Qpred t_q hQ0 hQtq
    let ψ := List.replicate m q
    have hψ_only : ScheduleOnly P ψ := fun x hx => by
      rw [(List.mem_replicate.mp hx).2]; exact hqP
    let F := A.exec D' ψ
    let F' := A.step F q
    let G := A.step F z
    let G' := A.step F' z
    have hF_reach : A.Reachable F := det_reachable_exec hD'_reach ψ
    have hG_reach : A.Reachable G := det_reachable_step hF_reach z
    have hG'_reach : A.Reachable G' := det_reachable_step (det_reachable_step hF_reach q) z
    have hF'_eq : F' = A.exec D' (List.replicate (m + 1) q) := by
      rw [List.replicate_add, DetAlgo.exec_append]; rfl
    have hG_solo_b : ∃ t : ℕ, A.decided ((A.exec G (List.replicate t p_obs)).procState p_obs) = some b :=
      hQm
    have hG'_solo_nb : ∃ t : ℕ,
        A.decided ((A.exec G' (List.replicate t p_obs)).procState p_obs) = some (!b) := by
      refine detAlgo_solo_decides_of_not_canDecide A hA hG'_reach (Finset.mem_singleton.mpr rfl) ?_
      rintro ⟨α, hα, u, hu, hdu⟩
      rw [Finset.mem_singleton] at hu; subst hu
      have hrep : α = List.replicate α.length p_obs := by
        apply List.ext_getElem (by simp)
        intro i hi _
        have hm' := hα α[i] (List.getElem_mem hi)
        rw [Finset.mem_singleton] at hm'; simpa using hm'
      rw [hrep, detAlgoToAbstract_exec_eq] at hdu
      dsimp only [detAlgoToAbstract] at hdu
      apply hQm1
      refine ⟨α.length, ?_⟩
      simpa [Qpred, G', F', F, ψ, ← hF'_eq] using hdu
    have hz_F : F.procState z = D'.procState z :=
      A.exec_procState_of_not_mem D' ψ (fun h => hq_ne_z (List.mem_replicate.mp h).2.symm)
    have hz_F' : F'.procState z = D'.procState z := by
      rw [A.step_procState_ne F q hq_ne_z.symm, hz_F]
    have hobs_G_eq_G' : G.procState p_obs = G'.procState p_obs := by
      dsimp only [G, G', F']
      rw [A.step_procState_ne _ z hobs_ne_z, A.step_procState_ne _ z hobs_ne_z,
        A.step_procState_ne F q hq_ne_obs.symm]
    have hno_same_obj : G'.objVal = G.objVal → False := by
      intro hobj
      obtain ⟨tb, htb⟩ := hG_solo_b
      obtain ⟨tnb, htnb⟩ := hG'_solo_nb
      have hind := (A.exec_indist_all_obj (P := fun x => x = p_obs) G' G (List.replicate tnb p_obs)
        (fun x hx => by subst hx; exact hobs_G_eq_G'.symm)
        hobj (fun x hx => (List.mem_replicate.mp hx).2)).1 p_obs rfl
      rw [hind] at htnb
      rcases le_total tb tnb with hle | hle
      · have hsplit : List.replicate tnb p_obs =
            List.replicate tb p_obs ++ List.replicate (tnb - tb) p_obs := by
          rw [← List.replicate_add, Nat.add_sub_cancel' hle]
        rw [hsplit, DetAlgo.exec_append] at htnb
        have hm := A.exec_decided_mono (A.exec G (List.replicate tb p_obs))
          (List.replicate (tnb - tb) p_obs) htb
        rw [hm] at htnb
        cases b <;> cases htnb
      · have hsplit : List.replicate tb p_obs =
            List.replicate tnb p_obs ++ List.replicate (tb - tnb) p_obs := by
          rw [← List.replicate_add, Nat.add_sub_cancel' hle]
        rw [hsplit, DetAlgo.exec_append] at htb
        have hm := A.exec_decided_mono (A.exec G (List.replicate tnb p_obs))
          (List.replicate (tb - tnb) p_obs) htnb
        rw [hm] at htb
        cases b <;> cases htb
    have hq_tas_ne : ∃ o : Fin numObj, o ≠ r ∧
        A.decided (F.procState q) = none ∧
        A.nextAct q (F.procState q) = some ⟨o, .tas⟩ := by
      by_contra hnone
      apply hno_same_obj
      ext x
      have hz_G : G.objVal = Function.update F.objVal r true := by
        ext y; dsimp only [G]; unfold DetAlgo.step; rw [hz_F, hdr, har]; dsimp only
        by_cases hyr : y = r
        · subst hyr; simp [readTasObjSpec]
        · simp [hyr]
      have hz_G' : G'.objVal = Function.update F'.objVal r true := by
        ext y; dsimp only [G']; unfold DetAlgo.step; rw [hz_F', hdr, har]; dsimp only
        by_cases hyr : y = r
        · subst hyr; simp [readTasObjSpec]
        · simp [hyr]
      rw [hz_G', hz_G]
      cases hdecq : A.decided (F.procState q) with
      | some _ =>
        have hFq : F'.objVal = F.objVal := by unfold F' DetAlgo.step; rw [hdecq]
        rw [hFq]
      | none =>
        cases hactq : A.nextAct q (F.procState q) with
        | none =>
          have hFq : F'.objVal = F.objVal := by unfold F' DetAlgo.step; rw [hdecq, hactq]
          rw [hFq]
        | some act =>
          rcases act with ⟨o, op⟩
          cases op with
          | read =>
            have hFq : F'.objVal = F.objVal := by
              ext y; unfold F' DetAlgo.step; rw [hdecq, hactq]; dsimp only
              by_cases hyo : y = o
              · subst hyo; simp [readTasObjSpec]
              · simp [hyo]
            rw [hFq]
          | tas =>
            have hor : o = r := by
              by_contra hne
              exact hnone ⟨o, hne, hdecq, hactq⟩
            subst hor
            have hFq : F'.objVal = Function.update F.objVal o true := by
              ext y; unfold F' DetAlgo.step; rw [hdecq, hactq]; dsimp only
              by_cases hyo : y = o
              · subst hyo; simp [readTasObjSpec]
              · simp [hyo]
            rw [hFq]
            by_cases hxo : x = o
            · subst hxo; simp
            · simp [hxo]
    rcases hq_tas_ne with ⟨o, hor, hdq, haq⟩
    have hcomm : G' = A.step G q :=
      readTas_step_commute_ne A F hq_ne_z hor hdq (by rw [hz_F]; exact hdr) haq
        (by rw [hz_F]; exact har)
    have hbivG : SysBivalent (detAlgoToAbstract A hA) P G := by
      obtain ⟨tb, htb⟩ := hG_solo_b
      obtain ⟨tnb, htnb⟩ := hG'_solo_nb
      rw [hcomm] at htnb
      have hcan_b : SysCanDecide (detAlgoToAbstract A hA) P G b :=
        ⟨List.replicate tb p_obs, fun x hx => by rw [(List.mem_replicate.mp hx).2]; exact hp_obs_P,
          p_obs, hp_obs_P, by rw [detAlgoToAbstract_exec_eq]; exact htb⟩
      have hcan_nb : SysCanDecide (detAlgoToAbstract A hA) P G (!b) :=
        ⟨q :: List.replicate tnb p_obs, fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx1
            · exact hqP
            · rw [(List.mem_replicate.mp hx1).2]; exact hp_obs_P,
          p_obs, hp_obs_P, by rw [detAlgoToAbstract_exec_eq, DetAlgo.exec_cons]; exact htnb⟩
      cases b
      · exact ⟨hcan_b, hcan_nb⟩
      · exact ⟨hcan_nb, hcan_b⟩
    have hG_r : G.objVal r = true := hr_step_true F hz_F
    have hG_mono : ∀ w : Fin numObj, C.objVal w = true → G.objVal w = true := by
      intro w hw
      exact readTas_objVal_true_mono A F z
        (readTas_exec_objVal_true_mono A D' ψ (by
          rw [hD'_obj]; exact readTas_exec_objVal_true_mono A C ξ hw))
    have hC_r : C.objVal r = false := by
      cases hCr : C.objVal r with
      | false => rfl
      | true =>
        exact absurd (readTas_exec_objVal_true_mono A C ξ hCr) (by rw [hr_false]; exact Bool.false_ne_true)
    have hG_cnt : readTasTrueCount C + 1 ≤ readTasTrueCount G :=
      readTasTrueCount_add_one hG_mono hC_r hG_r
    have hG_eq : A.exec C (ξ ++ β_pre ++ ψ ++ [z]) = G := by
      simp [D₁, D', F, G, DetAlgo.exec_append]
    refine ⟨ξ, β_pre, ψ, z, r, hξ, hβ_pre_only, hψ_only, hzP, hD'_obj, hr_false, ?_, ?_, ?_⟩
    · rw [hG_eq]; exact hG_r
    · rw [hG_eq]; exact hbivG
    · rw [hG_eq]; exact hG_cnt

/-- **Repaired `Lemma 9.1` (`[EllenGS16-E8]`):**
If `P : Finset (Fin n)` with `3 ≤ P.card` is bivalent from reachable `C` in a `{read, TAS}`
consensus algorithm `A`, then for every `k : ℕ`, there exists a `P`-only execution `α` from `C`
such that `P` remains bivalent from `A.exec C α` and at least `k` shared objects hold `true`
(`k ≤ readTasTrueCount (A.exec C α)`). -/
theorem lemma91_repaired {n numObj : ℕ}
    (A : DetAlgo n numObj (fun _ => readTasObjSpec) Bool Bool)
    (hA : A.SolvesOFBinaryConsensus)
    {P : Finset (Fin n)} (hP : 3 ≤ P.card)
    {C : DetConfig A} (hC : A.Reachable C)
    (hbiv : SysBivalent (detAlgoToAbstract A hA) P C) (k : ℕ) :
    ∃ α : List (Fin n), ScheduleOnly P α ∧
      SysBivalent (detAlgoToAbstract A hA) P (A.exec C α) ∧
      k ≤ readTasTrueCount (A.exec C α) := by
  induction k with
  | zero => exact ⟨[], scheduleOnly_nil P, hbiv, Nat.zero_le _⟩
  | succ k ih =>
    rcases ih with ⟨α, hα, hbivα, hcntα⟩
    have hCα : A.Reachable (A.exec C α) := det_reachable_exec hC α
    obtain ⟨ξ, β_pre, ψ, z, _, hξ, hβ, hψ, hz, _, _, _, hbiv', hcnt'⟩ :=
      lemma91_split_step A hA hP hCα hbivα
    refine ⟨α ++ (ξ ++ β_pre ++ ψ ++ [z]), ?_, ?_, ?_⟩
    · refine (scheduleOnly_append P α _).mpr ⟨hα, ?_⟩
      refine (scheduleOnly_append P (ξ ++ β_pre ++ ψ) [z]).mpr ⟨?_, fun x hx => ?_⟩
      · refine (scheduleOnly_append P (ξ ++ β_pre) ψ).mpr ⟨?_, hψ⟩
        exact (scheduleOnly_append P ξ β_pre).mpr ⟨hξ, hβ⟩
      · rw [List.mem_singleton.mp hx]; exact hz
    · rw [DetAlgo.exec_append]; exact hbiv'
    · rw [DetAlgo.exec_append]; omega

/-- **`Theorem 9.2` (`SP({read, TAS}, n) = ∞` for `n ≥ 3`):**
For `n ≥ 3` and every finite `numObj : ℕ`, no deterministic algorithm over `numObj` shared
`{read, test-and-set}` objects solves obstruction-free binary consensus. -/
theorem theorem92_readTas_sp_infty (n numObj : ℕ) (hn : 3 ≤ n) :
    ¬ ∃ A : DetAlgo n numObj (fun _ => readTasObjSpec) Bool Bool, A.SolvesOFBinaryConsensus := by
  rintro ⟨A, hA⟩
  obtain ⟨inp, hbiv⟩ := lemma64_detAlgo_init_bivalent A hA (by omega)
  have hP3 : 3 ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hn
  obtain ⟨α, _, _, hcnt⟩ :=
    lemma91_repaired A hA hP3 (A.reachable_init inp) hbiv (numObj + 1)
  have hle : readTasTrueCount (A.exec (A.initConfig inp) α) ≤ numObj := by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin numObj))
      (fun r => (A.exec (A.initConfig inp) α).objVal r = true)
    simpa [readTasTrueCount] using this
  omega

/-- **`Theorem 9.2` Corollary (`m`-Valued `{read, TAS}` Impossibility):**
For `n ≥ 3`, `m ≥ 2`, and every finite `numObj : ℕ`, no deterministic algorithm over `numObj`
shared `{read, test-and-set}` objects solves obstruction-free `Fin m`-valued consensus. -/
theorem theorem92_readTas_m_valued_sp_infty (n m numObj : ℕ) (hn : 3 ≤ n) (hm : 2 ≤ m) :
    ¬ ∃ A : DetAlgo n numObj (fun _ => readTasObjSpec) (Fin m) (Fin m), SolvesOFConsensus A := by
  rintro ⟨A, hA⟩
  let enc : Bool → Fin m := fun b => if b then ⟨1, by omega⟩ else ⟨0, by omega⟩
  let dec : Fin m → Bool := fun v => decide (v.val = 1)
  let B : DetAlgo n numObj (fun _ => readTasObjSpec) Bool Bool :=
    { State := A.State
      initState := fun p b => A.initState p (enc b)
      decided := fun s => (A.decided s).map dec
      nextAct := A.nextAct
      stepLocal := A.stepLocal
      stepObj := A.stepObj
      stepLocal_decided_mono := fun p s v hv =>
        let ⟨w, hw, he⟩ := Option.map_eq_some_iff.mp hv
        Option.map_eq_some_iff.mpr ⟨w, A.stepLocal_decided_mono p s w hw, he⟩
      stepObj_decided_mono := fun p s o r v hv =>
        let ⟨w, hw, he⟩ := Option.map_eq_some_iff.mp hv
        Option.map_eq_some_iff.mpr ⟨w, A.stepObj_decided_mono p s o r w hw, he⟩ }
  have hinit : ∀ inp : Fin n → Bool, B.initConfig inp =
      ⟨(A.initConfig (fun p => enc (inp p))).objVal,
       (A.initConfig (fun p => enc (inp p))).procState⟩ := fun _ => rfl
  have hstep : ∀ (C : DetConfig A) (p : Fin n),
      B.step ⟨C.objVal, C.procState⟩ p = ⟨(A.step C p).objVal, (A.step C p).procState⟩ := by
    intro C p; unfold DetAlgo.step; dsimp only [B]
    cases hdec : A.decided (C.procState p) with
    | some _ => rfl
    | none =>
      cases hact : A.nextAct p (C.procState p) with
      | none => rfl
      | some act => rcases act with ⟨o, op⟩; rfl
  have hexec : ∀ (C : DetConfig A) (α : List (Fin n)),
      B.exec ⟨C.objVal, C.procState⟩ α = ⟨(A.exec C α).objVal, (A.exec C α).procState⟩ := by
    intro C α; induction α generalizing C with
    | nil => rfl
    | cons p α ih => exact (congrArg (fun x => B.exec x α) (hstep C p)).trans (ih _)
  have hB : B.SolvesOFBinaryConsensus := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨inp, α, rfl⟩ p q u v hp hq
      rw [hinit, hexec] at hp hq
      obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.mp hp
      obtain ⟨v', hv', rfl⟩ := Option.map_eq_some_iff.mp hq
      exact congrArg dec (pairwiseAgreement_of_solvesOFConsensus hA ⟨fun r => enc (inp r), α, rfl⟩
        hu' hv')
    · intro inp α p v hv
      rw [hinit, hexec] at hv
      obtain ⟨v', hv', rfl⟩ := Option.map_eq_some_iff.mp hv
      obtain ⟨q, hq⟩ := hA.validity (fun r => enc (inp r)) α p v' hv'
      refine ⟨q, ?_⟩
      rw [← hq]; cases inp q <;> simp [enc, dec]
    · rintro _ ⟨inp, α, rfl⟩ p
      rw [hinit, hexec]
      obtain ⟨t, ht⟩ := hA.obstructionFree
        (A.exec (A.initConfig (fun r => enc (inp r))) α) ⟨fun r => enc (inp r), α, rfl⟩ p
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ht
      refine ⟨t, ?_⟩
      rw [hexec]
      change ((A.decided ((A.exec (A.exec (A.initConfig (fun r => enc (inp r))) α)
        (List.replicate t p)).procState p)).map dec).isSome = true
      rw [hw]; rfl
  exact theorem92_readTas_sp_infty n numObj hn ⟨B, hB⟩

end ReadTasLowerBound

/-! ## Section 9.2: Unbounded-Address & Finite Prefix-Monotone Track Consensus (`Theorem 9.3`) -/

section UnboundedTrackConsensus

/-- Deterministic shared-memory algorithm over an arbitrary (possibly infinite) object address
type `Addr`, mirroring `DetAlgo` without requiring finite `numObj`. -/
structure InfDetAlgo (n : ℕ) (Addr : Type) (obj : Addr → ObjSpec) (InVal OutVal : Type) where
  -- Local process state type.
  State : Type
  -- Initial local state of process `p` given its input.
  initState : Fin n → InVal → State
  -- Write-once decision readout derived from local state (`none` if undecided).
  decided : State → Option OutVal
  -- Next shared object address and operation poised by undecided process `p`.
  nextAct : Fin n → State → Option (Σ o : Addr, (obj o).Op)
  -- Local transition when `nextAct p s = none`.
  stepLocal : Fin n → State → State
  -- Local transition upon receiving response `resp` from object `o`.
  stepObj : (p : Fin n) → State → (o : Addr) → (obj o).Resp → State
  -- Write-once monotonicity for `stepLocal`.
  stepLocal_decided_mono : ∀ p s v, decided s = some v → decided (stepLocal p s) = some v
  -- Write-once monotonicity for `stepObj`.
  stepObj_decided_mono : ∀ p s o r v, decided s = some v → decided (stepObj p s o r) = some v

/-- Global configuration of an `InfDetAlgo`. -/
@[ext]
structure InfDetConfig {n : ℕ} {Addr : Type} {obj : Addr → ObjSpec} {InVal OutVal : Type}
    (A : InfDetAlgo n Addr obj InVal OutVal) where
  -- Current value of each shared object at address `o : Addr`.
  objVal : (o : Addr) → (obj o).Dom
  -- Current local state of each process `p : Fin n`.
  procState : Fin n → A.State

/-- Initial configuration of `A : InfDetAlgo` on input assignment `inp`. -/
def InfDetAlgo.initConfig {n : ℕ} {Addr : Type} {obj : Addr → ObjSpec} {InVal OutVal : Type}
    (A : InfDetAlgo n Addr obj InVal OutVal) (inp : Fin n → InVal) : InfDetConfig A where
  objVal := fun o => (obj o).init
  procState := fun p => A.initState p (inp p)

/-- Execute a single step by process `p` in `A : InfDetAlgo` (no-op if `p` already decided). -/
def InfDetAlgo.step {n : ℕ} {Addr : Type} [DecidableEq Addr] {obj : Addr → ObjSpec}
    {InVal OutVal : Type} (A : InfDetAlgo n Addr obj InVal OutVal)
    (C : InfDetConfig A) (p : Fin n) : InfDetConfig A :=
  match A.decided (C.procState p) with
  | some _ => C
  | none =>
    match A.nextAct p (C.procState p) with
    | none =>
      { objVal := C.objVal
        procState := Function.update C.procState p (A.stepLocal p (C.procState p)) }
    | some ⟨o, op⟩ =>
      let res := (obj o).spec (C.objVal o) op
      { objVal := fun o' => if h : o' = o then h ▸ res.1 else C.objVal o'
        procState := Function.update C.procState p (A.stepObj p (C.procState p) o res.2) }

/-- Execute a finite schedule `α : List (Fin n)` in `InfDetAlgo`. -/
def InfDetAlgo.exec {n : ℕ} {Addr : Type} [DecidableEq Addr] {obj : Addr → ObjSpec}
    {InVal OutVal : Type} (A : InfDetAlgo n Addr obj InVal OutVal)
    (C : InfDetConfig A) : List (Fin n) → InfDetConfig A
  | [] => C
  | p :: α => A.exec (A.step C p) α

/-- `InfDetAlgo.exec` on the empty schedule is the identity. -/
@[simp]
theorem InfDetAlgo.exec_nil {n : ℕ} {Addr : Type} [DecidableEq Addr] {obj : Addr → ObjSpec}
    {InVal OutVal : Type} (A : InfDetAlgo n Addr obj InVal OutVal) (C : InfDetConfig A) :
    A.exec C [] = C := rfl

/-- `InfDetAlgo.exec` on a cons schedule steps once and continues. -/
@[simp]
theorem InfDetAlgo.exec_cons {n : ℕ} {Addr : Type} [DecidableEq Addr] {obj : Addr → ObjSpec}
    {InVal OutVal : Type} (A : InfDetAlgo n Addr obj InVal OutVal) (C : InfDetConfig A)
    (p : Fin n) (α : List (Fin n)) :
    A.exec C (p :: α) = A.exec (A.step C p) α := rfl

/-- `InfDetAlgo.exec` composes over schedule concatenation. -/
theorem InfDetAlgo.exec_append {n : ℕ} {Addr : Type} [DecidableEq Addr] {obj : Addr → ObjSpec}
    {InVal OutVal : Type} (A : InfDetAlgo n Addr obj InVal OutVal) (C : InfDetConfig A)
    (α β : List (Fin n)) :
    A.exec C (α ++ β) = A.exec (A.exec C α) β := by
  induction α generalizing C with
  | nil => rfl
  | cons p α ih => exact ih (A.step C p)

/-- Reachability of a configuration in `InfDetAlgo`. -/
def InfDetAlgo.Reachable {n : ℕ} {Addr : Type} [DecidableEq Addr] {obj : Addr → ObjSpec}
    {InVal OutVal : Type} (A : InfDetAlgo n Addr obj InVal OutVal)
    (C : InfDetConfig A) : Prop :=
  ∃ (inp : Fin n → InVal) (α : List (Fin n)), A.exec (A.initConfig inp) α = C

/-- Stepping `p` leaves distinct `q ≠ p`'s local state unchanged in `InfDetAlgo`. -/
lemma InfDetAlgo.step_procState_ne {n : ℕ} {Addr : Type} [DecidableEq Addr] {obj : Addr → ObjSpec}
    {InVal OutVal : Type} (A : InfDetAlgo n Addr obj InVal OutVal) (C : InfDetConfig A)
    (p : Fin n) {q : Fin n} (hq : q ≠ p) :
    (A.step C p).procState q = C.procState q := by
  unfold InfDetAlgo.step
  cases A.decided (C.procState p) with
  | some _ => rfl
  | none =>
    cases A.nextAct p (C.procState p) with
    | none => simp [Function.update_of_ne hq]
    | some act => rcases act with ⟨o, op⟩; simp [Function.update_of_ne hq]

/-- Single-step decision monotonicity in `InfDetAlgo`. -/
lemma InfDetAlgo.step_decided_mono {n : ℕ} {Addr : Type} [DecidableEq Addr] {obj : Addr → ObjSpec}
    {InVal OutVal : Type} (A : InfDetAlgo n Addr obj InVal OutVal) (C : InfDetConfig A)
    (p : Fin n) {q : Fin n} {v : OutVal} (hdec : A.decided (C.procState q) = some v) :
    A.decided ((A.step C p).procState q) = some v := by
  by_cases hq : q = p
  · subst hq; unfold InfDetAlgo.step; rw [hdec]; exact hdec
  · rw [A.step_procState_ne C p hq]; exact hdec

/-- Pairwise agreement in `InfDetAlgo`. -/
def InfDetAlgo.Agreement {n : ℕ} {Addr : Type} [DecidableEq Addr] {obj : Addr → ObjSpec}
    {InVal OutVal : Type} (A : InfDetAlgo n Addr obj InVal OutVal) : Prop :=
  ∀ (C : InfDetConfig A), A.Reachable C → ∀ (p q : Fin n) (u v : OutVal),
    A.decided (C.procState p) = some u → A.decided (C.procState q) = some v → u = v

/-- Strong validity in `InfDetAlgo`: every decided value is some process's input. -/
def InfDetAlgo.Validity {n : ℕ} {Addr : Type} [DecidableEq Addr] {obj : Addr → ObjSpec}
    {Val : Type} (A : InfDetAlgo n Addr obj Val Val) : Prop :=
  ∀ (inp : Fin n → Val) (α : List (Fin n)) (p : Fin n) (v : Val),
    A.decided ((A.exec (A.initConfig inp) α).procState p) = some v → ∃ q : Fin n, inp q = v

/-- Obstruction-free solo termination in `InfDetAlgo`. -/
def InfDetAlgo.ObstructionFree {n : ℕ} {Addr : Type} [DecidableEq Addr] {obj : Addr → ObjSpec}
    {InVal OutVal : Type} (A : InfDetAlgo n Addr obj InVal OutVal) : Prop :=
  ∀ (C : InfDetConfig A), A.Reachable C → ∀ p : Fin n,
    ∃ t : ℕ, (A.decided ((A.exec C (List.replicate t p)).procState p)).isSome

/-- Full correctness of an obstruction-free `Val`-valued consensus `InfDetAlgo`. -/
structure InfDetAlgo.SolvesOFConsensus {n : ℕ} {Addr : Type} [DecidableEq Addr]
    {obj : Addr → ObjSpec} {Val : Type} (A : InfDetAlgo n Addr obj Val Val) : Prop where
  -- All deciding processes agree on the same value.
  agreement : A.Agreement
  -- Every decided value is some process's input.
  validity : A.Validity
  -- Every process decides solo from every reachable configuration.
  obstructionFree : A.ObstructionFree

/-- Simulate an `InfDetAlgo` over `readWrite1ObjSpec` over `readTasObjSpec` by executing `.tas`
for `.write1` and ignoring the old bit returned by `.tas`. -/
def readWrite1InfToTas {n : ℕ} {Addr : Type} {InVal OutVal : Type}
    (A : InfDetAlgo n Addr (fun _ => readWrite1ObjSpec) InVal OutVal) :
    InfDetAlgo n Addr (fun _ => readTasObjSpec) InVal OutVal where
  State := A.State
  initState := A.initState
  decided := A.decided
  nextAct := fun p s =>
    match A.nextAct p s with
    | none => none
    | some ⟨o, .read⟩ => some ⟨o, .read⟩
    | some ⟨o, .write1⟩ => some ⟨o, .tas⟩
  stepLocal := A.stepLocal
  stepObj := fun p s o resp =>
    match A.nextAct p s with
    | some ⟨_, .write1⟩ => A.stepObj p s o false
    | _ => A.stepObj p s o resp
  stepLocal_decided_mono := A.stepLocal_decided_mono
  stepObj_decided_mono := fun p s o resp v hv => by
    cases A.nextAct p s with
    | none => exact A.stepObj_decided_mono p s o resp v hv
    | some act =>
      rcases act with ⟨_, op⟩
      cases op <;> exact A.stepObj_decided_mono p s o _ v hv

/-- `readWrite1InfToTas` preserves obstruction-free consensus soundness. -/
theorem readWrite1InfToTas_solves {n : ℕ} {Addr : Type} [DecidableEq Addr] {Val : Type}
    (A : InfDetAlgo n Addr (fun _ => readWrite1ObjSpec) Val Val)
    (hA : A.SolvesOFConsensus) :
    (readWrite1InfToTas A).SolvesOFConsensus := by
  have hstep : ∀ (C : InfDetConfig A) (p : Fin n),
      (readWrite1InfToTas A).step ⟨C.objVal, C.procState⟩ p =
        ⟨(A.step C p).objVal, (A.step C p).procState⟩ := by
    intro C p; unfold InfDetAlgo.step; dsimp only [readWrite1InfToTas]
    cases hdec : A.decided (C.procState p) with
    | some _ => rfl
    | none =>
      cases hact : A.nextAct p (C.procState p) with
      | none => rfl
      | some act =>
        rcases act with ⟨o, op⟩
        cases op <;> (dsimp only; try rw [hact])
  have hexec : ∀ (C : InfDetConfig A) (α : List (Fin n)),
      (readWrite1InfToTas A).exec ⟨C.objVal, C.procState⟩ α =
        ⟨(A.exec C α).objVal, (A.exec C α).procState⟩ := by
    intro C α; induction α generalizing C with
    | nil => rfl
    | cons p α ih => exact (congrArg (fun x => (readWrite1InfToTas A).exec x α) (hstep C p)).trans (ih _)
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨inp, α, rfl⟩ p q u v hp hq
    have heq : (readWrite1InfToTas A).exec ((readWrite1InfToTas A).initConfig inp) α =
        ⟨(A.exec (A.initConfig inp) α).objVal, (A.exec (A.initConfig inp) α).procState⟩ :=
      hexec (A.initConfig inp) α
    rw [heq] at hp hq
    exact hA.agreement (A.exec (A.initConfig inp) α) ⟨inp, α, rfl⟩ p q u v hp hq
  · intro inp α p v hv
    have heq : (readWrite1InfToTas A).exec ((readWrite1InfToTas A).initConfig inp) α =
        ⟨(A.exec (A.initConfig inp) α).objVal, (A.exec (A.initConfig inp) α).procState⟩ :=
      hexec (A.initConfig inp) α
    rw [heq] at hv
    exact hA.validity inp α p v hv
  · rintro _ ⟨inp, α, rfl⟩ p
    have heq : (readWrite1InfToTas A).exec ((readWrite1InfToTas A).initConfig inp) α =
        ⟨(A.exec (A.initConfig inp) α).objVal, (A.exec (A.initConfig inp) α).procState⟩ :=
      hexec (A.initConfig inp) α
    rw [heq]
    obtain ⟨t, ht⟩ := hA.obstructionFree (A.exec (A.initConfig inp) α) ⟨inp, α, rfl⟩ p
    exact ⟨t, by rw [hexec]; exact ht⟩

/-- Simulate a finite `DetAlgo` over `readWrite1ObjSpec` over `readTasObjSpec`. -/
def readWrite1FinToTas {n numObj : ℕ} {InVal OutVal : Type}
    (A : DetAlgo n numObj (fun _ => readWrite1ObjSpec) InVal OutVal) :
    DetAlgo n numObj (fun _ => readTasObjSpec) InVal OutVal where
  State := A.State
  initState := A.initState
  decided := A.decided
  nextAct := fun p s =>
    match A.nextAct p s with
    | none => none
    | some ⟨o, .read⟩ => some ⟨o, .read⟩
    | some ⟨o, .write1⟩ => some ⟨o, .tas⟩
  stepLocal := A.stepLocal
  stepObj := fun p s o resp =>
    match A.nextAct p s with
    | some ⟨_, .write1⟩ => A.stepObj p s o false
    | _ => A.stepObj p s o resp
  stepLocal_decided_mono := A.stepLocal_decided_mono
  stepObj_decided_mono := fun p s o resp v hv => by
    cases A.nextAct p s with
    | none => exact A.stepObj_decided_mono p s o resp v hv
    | some act =>
      rcases act with ⟨_, op⟩
      cases op <;> exact A.stepObj_decided_mono p s o _ v hv

/-- Step-for-step simulation theorem for `readWrite1FinToTas`. -/
theorem readWrite1FinToTas_exec {n numObj : ℕ} {InVal OutVal : Type}
    (A : DetAlgo n numObj (fun _ => readWrite1ObjSpec) InVal OutVal)
    (C : DetConfig A) (α : List (Fin n)) :
    (readWrite1FinToTas A).exec ⟨C.objVal, C.procState⟩ α =
      ⟨(A.exec C α).objVal, (A.exec C α).procState⟩ := by
  have hstep : ∀ (E : DetConfig A) (p : Fin n),
      (readWrite1FinToTas A).step ⟨E.objVal, E.procState⟩ p =
        ⟨(A.step E p).objVal, (A.step E p).procState⟩ := by
    intro E p; unfold DetAlgo.step; dsimp only [readWrite1FinToTas]
    cases hdec : A.decided (E.procState p) with
    | some _ => rfl
    | none =>
      cases hact : A.nextAct p (E.procState p) with
      | none => rfl
      | some act =>
        rcases act with ⟨o, op⟩
        cases op <;> (dsimp only; try rw [hact])
  induction α generalizing C with
  | nil => rfl
  | cons p α ih => exact (congrArg (fun x => (readWrite1FinToTas A).exec x α) (hstep C p)).trans (ih _)

/-- Local execution phase for the unbounded `m`-track racing-counter algorithm (`Theorem 9.3`). -/
inductive TrackInfPhase (m : ℕ) where
  | collect1 (v : Fin m) (idx : ℕ) (c1 : Fin m → ℕ)
  | collect2 (v : Fin m) (c1 : Fin m → ℕ)
  | poisedWrite (idx : ℕ)
  | done (out : Fin m)

/-- Local state for a process running the unbounded `m`-track racing-counter algorithm. -/
structure TrackInfState (m : ℕ) where
  -- Current preferred track.
  pref : Fin m
  -- Monotone lower bound on indices already observed to hold `true` on each track.
  knownOne : Fin m → ℕ
  -- Current phase of the incremental double-collect or write loop.
  phase : TrackInfPhase m

/-- Unbounded `m`-track racing-counter consensus algorithm over `{read, write(1)}` (`Theorem 9.3`,
address space `Fin m × ℕ`, gap-`2` decision threshold). -/
def trackInfReadWrite1Algo (n m : ℕ) (hm : 1 ≤ m) :
    InfDetAlgo n (Fin m × ℕ) (fun _ => readWrite1ObjSpec) (Fin m) (Fin m) where
  State := TrackInfState m
  initState := fun _ inp =>
    { pref := inp, knownOne := fun _ => 0, phase := .collect1 ⟨0, hm⟩ 0 (fun _ => 0) }
  decided := fun s => match s.phase with | .done out => some out | _ => none
  nextAct := fun _ s =>
    match s.phase with
    | .collect1 v idx _ => some ⟨(v, idx), .read⟩
    | .collect2 v c1 => some ⟨(v, c1 v), .read⟩
    | .poisedWrite idx => some ⟨(s.pref, idx), .write1⟩
    | .done _ => none
  stepLocal := fun _ s => s
  stepObj := fun _ s _ resp =>
    match s.phase with
    | .done out => { s with phase := .done out }
    | .poisedWrite idx =>
      let k1' := Function.update s.knownOne s.pref (max (s.knownOne s.pref) (idx + 1))
      { pref := s.pref, knownOne := k1', phase := .collect1 ⟨0, hm⟩ (k1' ⟨0, hm⟩) (fun _ => 0) }
    | .collect1 v idx c1 =>
      if resp then
        let k1' := Function.update s.knownOne v (max (s.knownOne v) (idx + 1))
        { s with knownOne := k1', phase := .collect1 v (idx + 1) c1 }
      else
        let c1' := Function.update c1 v idx
        let k1' := Function.update s.knownOne v (max (s.knownOne v) idx)
        if h : v.val + 1 < m then
          let v' : Fin m := ⟨v.val + 1, h⟩
          { s with knownOne := k1', phase := .collect1 v' (k1' v') c1' }
        else
          { s with knownOne := k1', phase := .collect2 ⟨0, hm⟩ c1' }
    | .collect2 v c1 =>
      if resp then
        let k1' := Function.update s.knownOne v (max (s.knownOne v) (c1 v + 1))
        { s with knownOne := k1', phase := .collect1 ⟨0, hm⟩ (k1' ⟨0, hm⟩) (fun _ => 0) }
      else
        if h : v.val + 1 < m then
          { s with phase := .collect2 ⟨v.val + 1, h⟩ c1 }
        else
          if hasLeadTwo c1 s.pref then
            { s with phase := .done s.pref }
          else
            let newPref := if c1 s.pref = finMax c1 then s.pref else pickMaxIdx hm c1
            { pref := newPref, knownOne := s.knownOne, phase := .poisedWrite (c1 newPref) }
  stepLocal_decided_mono := fun _ s _ hv => hv
  stepObj_decided_mono := fun _ s _ _ _ hv => by
    cases hph : s.phase with
    | collect1 _ _ _ | collect2 _ _ | poisedWrite _ => simp [hph] at hv
    | done out => simp [hph] at hv ⊢; exact hv

/-- Unbounded `m`-track racing-counter consensus algorithm over `{read, TAS}` (`Theorem 9.3`). -/
def trackInfReadTasAlgo (n m : ℕ) (hm : 1 ≤ m) :
    InfDetAlgo n (Fin m × ℕ) (fun _ => readTasObjSpec) (Fin m) (Fin m) :=
  readWrite1InfToTas (trackInfReadWrite1Algo n m hm)

private def infCfg {n m : ℕ} (hm : 1 ≤ m) (inp : Fin n → Fin m) (α : List (Fin n)) (k : ℕ) :
    InfDetConfig (trackInfReadWrite1Algo n m hm) :=
  (trackInfReadWrite1Algo n m hm).exec ((trackInfReadWrite1Algo n m hm).initConfig inp) (α.take k)

private lemma infCfg_succ {n m : ℕ} (hm : 1 ≤ m) (inp : Fin n → Fin m) (α : List (Fin n))
    {k : ℕ} (hk : k < α.length) :
    infCfg hm inp α (k + 1) =
      (trackInfReadWrite1Algo n m hm).step (infCfg hm inp α k) (α[k]'hk) := by
  unfold infCfg
  rw [List.take_succ_eq_append_getElem hk, InfDetAlgo.exec_append, InfDetAlgo.exec_cons,
    InfDetAlgo.exec_nil]

private def IsExactInfCount {m : ℕ} (mem : Fin m × ℕ → Bool) (c : Fin m → ℕ) : Prop :=
  ∀ w : Fin m, (∀ i < c w, mem (w, i) = true) ∧ mem (w, c w) = false

private def TrackInfInv {n m : ℕ} (hm : 1 ≤ m) (inp : Fin n → Fin m) (α : List (Fin n))
    (k : ℕ) : Prop :=
  let C := infCfg hm inp α k
  (∀ w i j, j < i → C.objVal (w, i) = true → C.objVal (w, j) = true) ∧
  (∀ w i, k ≤ i → C.objVal (w, i) = false) ∧
  (∀ w i, C.objVal (w, i) = true → ∃ r : Fin n, w = inp r) ∧
  ∀ q : Fin n,
    let st := C.procState q
    (∃ r : Fin n, st.pref = inp r) ∧
    (∀ w i, i < st.knownOne w → C.objVal (w, i) = true) ∧
    match st.phase with
    | .collect1 v idx c1 =>
      st.knownOne v ≤ idx ∧
      (∀ i < idx, C.objVal (v, i) = true) ∧
      (∀ w : Fin m, w < v → ∀ i < c1 w, C.objVal (w, i) = true)
    | .collect2 v c1 =>
      (∀ w i, i < c1 w → C.objVal (w, i) = true) ∧
      ((∃ w : Fin m, v ≤ w ∧ C.objVal (w, c1 w) = true) ∨
        ∃ t₁ ≤ k, IsExactInfCount (infCfg hm inp α t₁).objVal c1)
    | .poisedWrite idx =>
      (∀ i < idx, C.objVal (st.pref, i) = true) ∧
      (∃ t₁ ≤ k, ∃ c1 : Fin m → ℕ,
        IsExactInfCount (infCfg hm inp α t₁).objVal c1 ∧
        idx = c1 st.pref ∧ ∀ w : Fin m, c1 w ≤ c1 st.pref)
    | .done out =>
      out = st.pref ∧
      ∃ t₁ ≤ k, ∃ c1 : Fin m → ℕ,
        IsExactInfCount (infCfg hm inp α t₁).objVal c1 ∧
        ∀ w : Fin m, w ≠ out → c1 w + 2 ≤ c1 out

private lemma infCfg_objVal_mono {n m : ℕ} (hm : 1 ≤ m) (inp : Fin n → Fin m) (α : List (Fin n)) :
    ∀ k₁ k₂, k₁ ≤ k₂ → k₂ ≤ α.length → ∀ addr : Fin m × ℕ,
      (infCfg hm inp α k₁).objVal addr = true → (infCfg hm inp α k₂).objVal addr = true := by
  have hstep : ∀ (C : InfDetConfig (trackInfReadWrite1Algo n m hm)) (p : Fin n) addr,
      C.objVal addr = true → ((trackInfReadWrite1Algo n m hm).step C p).objVal addr = true := by
    intro C p addr haddr
    unfold InfDetAlgo.step; dsimp only [trackInfReadWrite1Algo]
    cases hph : (C.procState p).phase with
    | done _ => exact haddr
    | collect1 v idx _ =>
      dsimp only
      by_cases h : addr = (v, idx)
      · subst h; simpa [readWrite1ObjSpec] using haddr
      · simp [h, haddr]
    | collect2 v c1 =>
      dsimp only
      by_cases h : addr = (v, c1 v)
      · subst h; simpa [readWrite1ObjSpec] using haddr
      · simp [h, haddr]
    | poisedWrite idx =>
      dsimp only
      by_cases h : addr = ((C.procState p).pref, idx)
      · subst h; simp [readWrite1ObjSpec]
      · simp [h, haddr]
  intro k₁ k₂ h12 hk2 addr haddr
  induction k₂ with
  | zero => rw [show k₁ = 0 by omega] at haddr; exact haddr
  | succ k₂ ih =>
    by_cases heq : k₁ = k₂ + 1
    · rw [← heq]; exact haddr
    · have hk2_lt : k₂ < α.length := hk2
      rw [infCfg_succ hm inp α hk2_lt]
      exact hstep _ _ _ (ih (by omega) (Nat.le_of_lt hk2_lt))

private lemma trackInfInv_all {n m : ℕ} (hm : 1 ≤ m) (inp : Fin n → Fin m) (α : List (Fin n)) :
    ∀ k ≤ α.length, TrackInfInv hm inp α k := by
  intro k hk
  induction k with
  | zero =>
    simp only [TrackInfInv, infCfg, List.take_zero, InfDetAlgo.exec_nil,
      InfDetAlgo.initConfig, trackInfReadWrite1Algo]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _ _ _ _ h; cases h
    · intro _ _ _; trivial
    · intro _ _ h; cases h
    · intro q
      exact ⟨⟨q, rfl⟩,
        fun _ _ hi => False.elim (Nat.not_lt_zero _ hi),
        le_rfl,
        fun _ hi => False.elim (Nat.not_lt_zero _ hi),
        fun _ _ _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | succ k ih =>
    have hk_lt : k < α.length := hk
    obtain ⟨hpm, hsupp, hval_mem, hproc⟩ := ih (Nat.le_of_lt hk_lt)
    let p := α[k]'hk_lt
    let C := infCfg hm inp α k
    let C' := infCfg hm inp α (k + 1)
    have hC' : C' = (trackInfReadWrite1Algo n m hm).step C p := infCfg_succ hm inp α hk_lt
    have hmono_step : ∀ addr, C.objVal addr = true → C'.objVal addr = true :=
      fun addr h => infCfg_objVal_mono hm inp α k (k + 1) (Nat.le_succ k) hk addr h
    have hp_all := hproc p
    rcases hp_all with ⟨hp_pref_val, hp_known, hp_ph⟩
    have hC'_obj_cases : C'.objVal = C.objVal ∨
        ∃ idx : ℕ, (C.procState p).phase = .poisedWrite idx ∧
          C'.objVal = Function.update C.objVal ((C.procState p).pref, idx) true ∧
          ∀ i < idx, C.objVal ((C.procState p).pref, i) = true := by
      rw [hC']; unfold InfDetAlgo.step; dsimp only [trackInfReadWrite1Algo]
      cases hph : (C.procState p).phase with
      | done _ => exact Or.inl rfl
      | collect1 v idx _ =>
        exact Or.inl (by
          ext addr; dsimp only; by_cases h : addr = (v, idx)
          · subst h; simp [readWrite1ObjSpec]
          · simp [h])
      | collect2 v c1 =>
        exact Or.inl (by
          ext addr; dsimp only; by_cases h : addr = (v, c1 v)
          · subst h; simp [readWrite1ObjSpec]
          · simp [h])
      | poisedWrite idx =>
        right; refine ⟨idx, rfl, ?_, ?_⟩
        · ext addr; by_cases h : addr = ((C.procState p).pref, idx)
          · subst h; simp [readWrite1ObjSpec]
          · simp [h]
        · rw [hph] at hp_ph; exact hp_ph.1
    have hpm' : ∀ w i j, j < i → C'.objVal (w, i) = true → C'.objVal (w, j) = true := by
      intro w i j hji hi
      rcases hC'_obj_cases with heq | ⟨idx, _, heq, hidx⟩
      · rw [heq] at hi ⊢; exact hpm w i j hji hi
      · rw [heq] at hi ⊢
        by_cases hwi : (w, i) = ((C.procState p).pref, idx)
        · have hwp : w = (C.procState p).pref := (Prod.mk.inj hwi).1
          have hip : i = idx := (Prod.mk.inj hwi).2
          subst hwp; subst hip
          rw [Function.update_of_ne (fun h => by have := (Prod.mk.inj h).2; omega)]
          exact hidx j hji
        · rw [Function.update_of_ne hwi] at hi
          by_cases hwj : (w, j) = ((C.procState p).pref, idx)
          · rw [hwj, Function.update_self]
          · rw [Function.update_of_ne hwj]; exact hpm w i j hji hi
    have hsupp' : ∀ w i, k + 1 ≤ i → C'.objVal (w, i) = false := by
      intro w i hik
      rcases hC'_obj_cases with heq | ⟨idx, _, heq, hidx⟩
      · rw [heq]; exact hsupp w i (by omega)
      · have hidx_le : idx ≤ k := by
          by_contra hlt
          have hkt := hidx k (by omega)
          rw [hsupp (C.procState p).pref k le_rfl] at hkt
          cases hkt
        rw [heq, Function.update_of_ne (fun h => by have := (Prod.mk.inj h).2; omega)]
        exact hsupp w i (by omega)
    have hval_mem' : ∀ w i, C'.objVal (w, i) = true → ∃ r : Fin n, w = inp r := by
      intro w i hwi
      rcases hC'_obj_cases with heq | ⟨idx, _, heq, _⟩
      · rw [heq] at hwi; exact hval_mem w i hwi
      · rw [heq] at hwi
        by_cases heq_wi : (w, i) = ((C.procState p).pref, idx)
        · rw [(Prod.mk.inj heq_wi).1]; exact hp_pref_val
        · rw [Function.update_of_ne heq_wi] at hwi; exact hval_mem w i hwi
    refine ⟨hpm', hsupp', hval_mem', fun q => ?_⟩
    by_cases hqp : q = p
    · rw [hqp]
      have hstep_p : C'.procState p =
          let st := C.procState p
          match st.phase with
          | .done _ => st
          | .poisedWrite idx =>
            let k1' := Function.update st.knownOne st.pref
              (max (st.knownOne st.pref) (idx + 1))
            ⟨st.pref, k1', .collect1 ⟨0, hm⟩ (k1' ⟨0, hm⟩) (fun _ => 0)⟩
          | .collect1 v idx c1 =>
            if C.objVal (v, idx) then
              let k1' := Function.update st.knownOne v (max (st.knownOne v) (idx + 1))
              ⟨st.pref, k1', .collect1 v (idx + 1) c1⟩
            else
              let c1' := Function.update c1 v idx
              let k1' := Function.update st.knownOne v (max (st.knownOne v) idx)
              if h : v.val + 1 < m then
                ⟨st.pref, k1', .collect1 ⟨v.val + 1, h⟩ (k1' ⟨v.val + 1, h⟩) c1'⟩
              else
                ⟨st.pref, k1', .collect2 ⟨0, hm⟩ c1'⟩
          | .collect2 v c1 =>
            if C.objVal (v, c1 v) then
              let k1' := Function.update st.knownOne v (max (st.knownOne v) (c1 v + 1))
              ⟨st.pref, k1', .collect1 ⟨0, hm⟩ (k1' ⟨0, hm⟩) (fun _ => 0)⟩
            else
              if h : v.val + 1 < m then
                ⟨st.pref, st.knownOne, .collect2 ⟨v.val + 1, h⟩ c1⟩
              else
                if hasLeadTwo c1 st.pref then
                  ⟨st.pref, st.knownOne, .done st.pref⟩
                else
                  let newPref := if c1 st.pref = finMax c1 then st.pref else pickMaxIdx hm c1
                  ⟨newPref, st.knownOne, .poisedWrite (c1 newPref)⟩ := by
        rw [hC']; unfold InfDetAlgo.step; dsimp only [trackInfReadWrite1Algo]
        cases hph : (C.procState p).phase <;>
          simp [readWrite1ObjSpec, Function.update_self]
      rw [hstep_p]
      dsimp only
      cases hph : (C.procState p).phase with
      | done out =>
        rw [hph] at hp_ph; rcases hp_ph with ⟨hout, t₁, ht₁, c1, hex, hlead⟩
        simp only [hph]
        exact ⟨hp_pref_val, fun w i hi => hmono_step _ (hp_known w i hi),
          hout, t₁, Nat.le_succ_of_le ht₁, c1, hex, hlead⟩
      | poisedWrite idx =>
        rw [hph] at hp_ph
        have hk1_inv : ∀ w i,
            i < Function.update (C.procState p).knownOne (C.procState p).pref
              (max ((C.procState p).knownOne (C.procState p).pref) (idx + 1)) w →
            C'.objVal (w, i) = true := by
          intro w i hi
          by_cases hw : w = (C.procState p).pref
          · subst hw; rw [Function.update_self] at hi
            rcases lt_max_iff.mp hi with hi1 | hi2
            · exact hmono_step _ (hp_known _ i hi1)
            · by_cases hi_idx : i = idx
              · subst hi_idx
                rcases hC'_obj_cases with heq | ⟨idx', hph', heq, _⟩
                · have hself : C.objVal ((C.procState p).pref, i) = true := by
                    have heq' := heq
                    rw [hC'] at heq'; unfold InfDetAlgo.step at heq'
                    dsimp only [trackInfReadWrite1Algo] at heq'; rw [hph] at heq'
                    have hpt := congrFun heq' ((C.procState p).pref, i)
                    simpa [readWrite1ObjSpec] using hpt.symm
                  rw [heq, hself]
                · rw [hph] at hph'; cases hph'
                  rw [heq, Function.update_self]
              · exact hmono_step _ (hp_ph.1 i (by omega))
          · rw [Function.update_of_ne hw] at hi
            exact hmono_step _ (hp_known w i hi)
        refine ⟨hp_pref_val, hk1_inv, le_rfl, fun i hi => hk1_inv ⟨0, hm⟩ i hi,
          fun w hw => False.elim (Nat.not_lt_zero _ hw)⟩
      | collect1 v idx c1 =>
        rw [hph] at hp_ph
        rcases hp_ph with ⟨hki, hidx, hwlt⟩
        have hC_eq : C'.objVal = C.objVal := by
          rcases hC'_obj_cases with heq | ⟨_, hbad, _⟩
          · exact heq
          · rw [hph] at hbad; cases hbad
        cases hresp : C.objVal (v, idx) with
        | true =>
          simp only [hresp, ↓reduceIte]
          have hk1_inv : ∀ w i,
              i < Function.update (C.procState p).knownOne v
                (max ((C.procState p).knownOne v) (idx + 1)) w →
              C'.objVal (w, i) = true := by
            intro w i hi; rw [hC_eq]
            by_cases hw : w = v
            · subst hw; rw [Function.update_self] at hi
              rcases lt_max_iff.mp hi with hi1 | hi2
              · exact hp_known _ i hi1
              · by_cases hi_idx : i = idx
                · subst hi_idx; exact hresp
                · exact hidx i (by omega)
            · rw [Function.update_of_ne hw] at hi; exact hp_known w i hi
          refine ⟨hp_pref_val, hk1_inv, ?_, ?_, ?_⟩
          · rw [Function.update_self]; exact max_le (Nat.le_succ_of_le hki) le_rfl
          · intro i hi; rw [hC_eq]
            by_cases hi_idx : i = idx
            · subst hi_idx; exact hresp
            · exact hidx i (by omega)
          · intro w hw i hi; rw [hC_eq]; exact hwlt w hw i hi
        | false =>
          simp only [hresp, Bool.false_eq_true, ↓reduceIte]
          have hk1_inv : ∀ w i,
              i < Function.update (C.procState p).knownOne v
                (max ((C.procState p).knownOne v) idx) w →
              C'.objVal (w, i) = true := by
            intro w i hi; rw [hC_eq]
            by_cases hw : w = v
            · subst hw; rw [Function.update_self] at hi
              rcases lt_max_iff.mp hi with hi1 | hi2
              · exact hp_known _ i hi1
              · exact hidx i hi2
            · rw [Function.update_of_ne hw] at hi; exact hp_known w i hi
          by_cases hv : v.val + 1 < m
          · simp only [hv, ↓reduceDIte]
            refine ⟨hp_pref_val, hk1_inv, le_rfl, fun i hi => hk1_inv ⟨v.val + 1, hv⟩ i hi, ?_⟩
            intro w hw i hi; rw [hC_eq]
            by_cases hwv : w = v
            · subst hwv; rw [Function.update_self] at hi; exact hidx i hi
            · rw [Function.update_of_ne hwv] at hi
              exact hwlt w (Fin.lt_def.mpr (by
                have hw1 : w.val ≤ v.val := Nat.lt_succ_iff.mp (Fin.lt_def.mp hw)
                have hw2 : w.val ≠ v.val := fun h => hwv (Fin.ext h)
                omega)) i hi
          · simp only [hv, ↓reduceDIte]
            refine ⟨hp_pref_val, hk1_inv, ?_, ?_⟩
            · intro w i hi; rw [hC_eq]
              by_cases hwv : w = v
              · subst hwv; rw [Function.update_self] at hi; exact hidx i hi
              · rw [Function.update_of_ne hwv] at hi
                have hw_lt : w < v := Fin.lt_def.mpr (by
                  have : w.val ≠ v.val := fun h => hwv (Fin.ext h)
                  omega)
                exact hwlt w hw_lt i hi
            · by_cases hex : ∃ w : Fin m, ⟨0, hm⟩ ≤ w ∧ C'.objVal (w, Function.update c1 v idx w) = true
              · exact Or.inl hex
              · refine Or.inr ⟨k, Nat.le_succ k, fun w => ⟨?_, ?_⟩⟩
                · intro i hi
                  by_cases hwv : w = v
                  · subst hwv; rw [Function.update_self] at hi; exact hidx i hi
                  · rw [Function.update_of_ne hwv] at hi
                    have hw_lt : w < v := Fin.lt_def.mpr (by
                      have : w.val ≠ v.val := fun h => hwv (Fin.ext h)
                      omega)
                    exact hwlt w hw_lt i hi
                · by_contra htr
                  have htr' : C.objVal (w, Function.update c1 v idx w) = true := by
                    cases hval : C.objVal (w, Function.update c1 v idx w)
                    · rw [hval] at htr; exact absurd rfl htr
                    · rfl
                  exact hex ⟨w, Fin.le_def.mpr (Nat.zero_le _), by rw [hC_eq]; exact htr'⟩
      | collect2 v c1 =>
        rw [hph] at hp_ph
        rcases hp_ph with ⟨hc1_true, hc1_disj⟩
        have hC_eq : C'.objVal = C.objVal := by
          rcases hC'_obj_cases with heq | ⟨_, hbad, _⟩
          · exact heq
          · rw [hph] at hbad; cases hbad
        cases hresp : C.objVal (v, c1 v) with
        | true =>
          simp only [hresp, ↓reduceIte]
          have hk1_inv : ∀ w i,
              i < Function.update (C.procState p).knownOne v
                (max ((C.procState p).knownOne v) (c1 v + 1)) w →
              C'.objVal (w, i) = true := by
            intro w i hi; rw [hC_eq]
            by_cases hw : w = v
            · subst hw; rw [Function.update_self] at hi
              rcases lt_max_iff.mp hi with hi1 | hi2
              · exact hp_known _ i hi1
              · by_cases hic : i = c1 w
                · subst hic; exact hresp
                · exact hc1_true w i (by omega)
            · rw [Function.update_of_ne hw] at hi; exact hp_known w i hi
          refine ⟨hp_pref_val, hk1_inv, le_rfl, fun i hi => hk1_inv ⟨0, hm⟩ i hi,
            fun w hw => False.elim (Nat.not_lt_zero _ hw)⟩
        | false =>
          simp only [hresp, Bool.false_eq_true, ↓reduceIte]
          by_cases hv : v.val + 1 < m
          · simp only [hv, ↓reduceDIte]
            refine ⟨hp_pref_val, fun w i hi => hmono_step _ (hp_known w i hi),
              fun w i hi => hmono_step _ (hc1_true w i hi), ?_⟩
            rcases hc1_disj with ⟨w, hwv, hwt⟩ | ⟨t₁, ht₁, hex⟩
            · left
              have hw_ne : w ≠ v := fun heq => by
                rw [heq, hresp] at hwt; cases hwt
              have hw_gt : (⟨v.val + 1, hv⟩ : Fin m) ≤ w := Fin.le_def.mpr (by
                have hw1 : v.val ≤ w.val := Fin.le_def.mp hwv
                have hw2 : w.val ≠ v.val := fun h => hw_ne (Fin.ext h)
                dsimp only
                omega)
              exact ⟨w, hw_gt, by rw [hC_eq]; exact hwt⟩
            · exact Or.inr ⟨t₁, Nat.le_succ_of_le ht₁, hex⟩
          · simp only [hv, ↓reduceDIte]
            by_cases hlead : hasLeadTwo c1 (C.procState p).pref = true
            · simp only [hlead, ↓reduceIte]
              have hsnap : ∃ t₁ ≤ k, IsExactInfCount (infCfg hm inp α t₁).objVal c1 := by
                rcases hc1_disj with ⟨w, hwv, hwt⟩ | hok
                · have hw_eq : w = v := Fin.ext (by
                    have hw1 : v.val ≤ w.val := Fin.le_def.mp hwv
                    omega)
                  rw [hw_eq, hresp] at hwt; cases hwt
                · exact hok
              rcases hsnap with ⟨t₁, ht₁, hex⟩
              exact ⟨hp_pref_val, fun w i hi => hmono_step _ (hp_known w i hi),
                trivial, t₁, Nat.le_succ_of_le ht₁, c1, hex, (hasLeadTwo_iff c1 _).mp hlead⟩
            · simp only [hlead]
              have hsnap : ∃ t₁ ≤ k, IsExactInfCount (infCfg hm inp α t₁).objVal c1 := by
                rcases hc1_disj with ⟨w, hwv, hwt⟩ | hok
                · have hw_eq : w = v := Fin.ext (by
                    have hw1 : v.val ≤ w.val := Fin.le_def.mp hwv
                    omega)
                  rw [hw_eq, hresp] at hwt; cases hwt
                · exact hok
              rcases hsnap with ⟨t₁, ht₁, hex⟩
              let newPref := if c1 (C.procState p).pref = finMax c1 then
                (C.procState p).pref else pickMaxIdx hm c1
              have hnew_val : ∃ r : Fin n, newPref = inp r := by
                dsimp only [newPref]
                split_ifs with hmax
                · exact hp_pref_val
                · have hpos : 0 < c1 (pickMaxIdx hm c1) := by
                    have hle := le_finMax c1 (C.procState p).pref
                    have heq_max := pickMaxIdx_eq hm c1
                    omega
                  exact hval_mem (pickMaxIdx hm c1) 0 (hc1_true _ 0 hpos)
              have hnew_max : ∀ w : Fin m, c1 w ≤ c1 newPref := by
                intro w
                have hle := le_finMax c1 w
                dsimp only [newPref]
                split_ifs with hmax
                · rwa [hmax]
                · rwa [pickMaxIdx_eq hm c1]
              exact ⟨hnew_val, fun w i hi => hmono_step _ (hp_known w i hi),
                fun i hi => hmono_step _ (hc1_true newPref i hi),
                t₁, Nat.le_succ_of_le ht₁, c1, hex, rfl, hnew_max⟩
    · have hst_eq : C'.procState q = C.procState q := by
        rw [hC']; exact (trackInfReadWrite1Algo n m hm).step_procState_ne C p hqp
      rw [hst_eq]
      rcases hproc q with ⟨hq_pref, hq_known, hq_ph⟩
      refine ⟨hq_pref, fun w i hi => hmono_step _ (hq_known w i hi), ?_⟩
      cases hphq : (C.procState q).phase with
      | collect1 v idx c1 =>
        rw [hphq] at hq_ph
        exact ⟨hq_ph.1, fun i hi => hmono_step _ (hq_ph.2.1 i hi),
          fun w hw i hi => hmono_step _ (hq_ph.2.2 w hw i hi)⟩
      | collect2 v c1 =>
        rw [hphq] at hq_ph
        refine ⟨fun w i hi => hmono_step _ (hq_ph.1 w i hi), ?_⟩
        rcases hq_ph.2 with ⟨w, hwv, hwt⟩ | ⟨t₁, ht₁, hex⟩
        · exact Or.inl ⟨w, hwv, hmono_step _ hwt⟩
        · exact Or.inr ⟨t₁, Nat.le_succ_of_le ht₁, hex⟩
      | poisedWrite idx =>
        rw [hphq] at hq_ph
        rcases hq_ph with ⟨hidx, t₁, ht₁, c1, hex, h1, h2⟩
        exact ⟨fun i hi => hmono_step _ (hidx i hi), t₁, Nat.le_succ_of_le ht₁, c1, hex, h1, h2⟩
      | done out =>
        rw [hphq] at hq_ph
        rcases hq_ph with ⟨hout, t₁, ht₁, c1, hex, hlead⟩
        exact ⟨hout, t₁, Nat.le_succ_of_le ht₁, c1, hex, hlead⟩

private lemma trackInf_lock {n m : ℕ} (hm : 1 ≤ m) (inp : Fin n → Fin m) (α : List (Fin n))
    {t₁ : ℕ} (ht₁ : t₁ ≤ α.length) {vStar : Fin m} {c1 : Fin m → ℕ}
    (hex : IsExactInfCount (infCfg hm inp α t₁).objVal c1)
    (hlead : ∀ w : Fin m, w ≠ vStar → c1 w + 2 ≤ c1 vStar) :
    ∀ k, t₁ ≤ k → k ≤ α.length →
      (∀ i < c1 vStar, (infCfg hm inp α k).objVal (vStar, i) = true) ∧
      (∀ w : Fin m, w ≠ vStar → (infCfg hm inp α k).objVal (w, c1 vStar - 1) = false) ∧
      (∀ (q : Fin n) (idx : ℕ),
        ((infCfg hm inp α k).procState q).phase = .poisedWrite idx →
        ((infCfg hm inp α k).procState q).pref ≠ vStar → idx ≤ c1 vStar - 2) := by
  have hk_ge2 : ∀ w : Fin m, w ≠ vStar → 2 ≤ c1 vStar := fun w hw => by have := hlead w hw; omega
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro htk hk
    by_cases heq_t : k = t₁
    · subst heq_t
      have hinv := trackInfInv_all hm inp α k hk
      refine ⟨(hex vStar).1, fun w hw => ?_, fun q idx hph hne => ?_⟩
      · have hle : c1 w ≤ c1 vStar - 1 := by have := hlead w hw; omega
        by_contra htr
        have htr' : (infCfg hm inp α k).objVal (w, c1 vStar - 1) = true := by
          cases hval : (infCfg hm inp α k).objVal (w, c1 vStar - 1)
          · rw [hval] at htr; exact absurd rfl htr
          · rfl
        cases Nat.eq_or_lt_of_le hle with
        | inl heq => rw [← heq, (hex w).2] at htr'; cases htr'
        | inr hlt =>
          have hpm := hinv.1 w (c1 vStar - 1) (c1 w) hlt htr'
          rw [(hex w).2] at hpm; cases hpm
      · have hq := (hinv.2.2.2 q).2.2
        rw [hph] at hq
        have h_ge2 := hk_ge2 _ hne
        have h_cw : c1 ((infCfg hm inp α k).procState q).pref ≤ c1 vStar - 2 := by
          have := hlead _ hne; omega
        by_contra hgt
        have hmem := hq.1 (c1 ((infCfg hm inp α k).procState q).pref) (by omega)
        rw [(hex _).2] at hmem; cases hmem
    · obtain ⟨k₀, rfl⟩ : ∃ k₀, k = k₀ + 1 := ⟨k - 1, by omega⟩
      have htk₀ : t₁ ≤ k₀ := by omega
      have hk₀_lt : k₀ < α.length := hk
      obtain ⟨ih1, ih2, ih3⟩ := ih k₀ (Nat.lt_succ_self k₀) htk₀ (Nat.le_of_lt hk₀_lt)
      have hinv_k₀ := trackInfInv_all hm inp α k₀ (Nat.le_of_lt hk₀_lt)
      let p := α[k₀]'hk₀_lt
      let C := infCfg hm inp α k₀
      let C' := infCfg hm inp α (k₀ + 1)
      have hC' : C' = (trackInfReadWrite1Algo n m hm).step C p := infCfg_succ hm inp α hk₀_lt
      refine ⟨fun i hi => infCfg_objVal_mono hm inp α k₀ (k₀ + 1) (Nat.le_succ k₀) hk _ (ih1 i hi),
        fun w hw => ?_, fun q idx hph hne => ?_⟩
      · change C'.objVal (w, c1 vStar - 1) = false
        rw [hC']; unfold InfDetAlgo.step; dsimp only [trackInfReadWrite1Algo]
        cases hph : (C.procState p).phase with
        | done _ => exact ih2 w hw
        | collect1 _ _ _ | collect2 _ _ =>
          simp [readWrite1ObjSpec]
          split_ifs with heq
          · rcases heq with ⟨h1, h2⟩; rw [← h2, ← h1]; exact ih2 w hw
          · exact ih2 w hw
        | poisedWrite idx =>
          dsimp only
          by_cases hwp : (C.procState p).pref = vStar
          · have hneq : (w, c1 vStar - 1) ≠ ((C.procState p).pref, idx) := fun h =>
              hw ((Prod.mk.inj h).1.trans hwp)
            simp only [hneq, ↓reduceDIte]; exact ih2 w hw
          · have hle := ih3 p idx hph hwp
            have h_ge2 := hk_ge2 w hw
            have hneq : (w, c1 vStar - 1) ≠ ((C.procState p).pref, idx) := fun h => by
              have hidx_eq : c1 vStar - 1 = idx := (Prod.mk.inj h).2
              omega
            simp only [hneq, ↓reduceDIte]; exact ih2 w hw
      · by_cases hqp : q = p
        · subst hqp
          change (C'.procState p).phase = .poisedWrite idx at hph
          rw [hC'] at hph; unfold InfDetAlgo.step at hph
          dsimp only [trackInfReadWrite1Algo] at hph
          cases hq0 : (C.procState p).phase with
          | done _ | poisedWrite _ =>
            simp [hq0, readWrite1ObjSpec, Function.update_self] at hph
          | collect1 v idx_c _ =>
            simp only [hq0, readWrite1ObjSpec, Function.update_self] at hph
            by_cases h1 : C.objVal (v, idx_c) = true
            · simp [h1] at hph
            · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hph
              by_cases h2 : v.val + 1 < m
              · simp [h2] at hph
              · simp [h2] at hph
          | collect2 v c1_q =>
            simp only [hq0, readWrite1ObjSpec, Function.update_self] at hph
            by_cases hresp : C.objVal (v, c1_q v) = true
            · simp [hresp] at hph
            · simp only [hresp, Bool.false_eq_true, ↓reduceIte] at hph
              by_cases hv : v.val + 1 < m
              · simp [hv] at hph
              · simp only [hv, ↓reduceDIte] at hph
                by_cases hlead_q : hasLeadTwo c1_q (C.procState p).pref = true
                · simp [hlead_q] at hph
                · simp only [hlead_q, Bool.false_eq_true, ↓reduceIte] at hph
                  have hq_inv0 := (hinv_k₀.2.2.2 p).2.2
                  rw [hq0] at hq_inv0
                  have hsnap_q : ∃ t_q ≤ k₀, IsExactInfCount (infCfg hm inp α t_q).objVal c1_q := by
                    rcases hq_inv0.2 with ⟨w, hwv, hwt⟩ | hok
                    · exfalso
                      have hw_eq : w = v := Fin.ext (by have := Fin.le_def.mp hwv; omega)
                      rw [hw_eq] at hwt; exact hresp hwt
                    · exact hok
                  rcases hsnap_q with ⟨t_q, ht_q, hex_q⟩
                  injection hph with hidx_eq
                  let newPref := if c1_q (C.procState p).pref = finMax c1_q then
                    (C.procState p).pref else pickMaxIdx hm c1_q
                  have hpref_new : (C'.procState p).pref = newPref := by
                    rw [hC']; unfold InfDetAlgo.step; dsimp only [trackInfReadWrite1Algo]
                    simp [hq0, hresp, hv, hlead_q, readWrite1ObjSpec, Function.update_self, newPref]
                  change (C'.procState p).pref ≠ vStar at hne
                  rw [hpref_new] at hne
                  have hmax_q : c1_q vStar ≤ idx := by
                    rw [← hidx_eq]
                    change c1_q vStar ≤ c1_q newPref
                    have hle := le_finMax c1_q vStar
                    dsimp only [newPref]; split_ifs with hmax
                    · rw [hmax]; exact hle
                    · rw [pickMaxIdx_eq hm c1_q]; exact hle
                  rcases le_or_gt t_q t₁ with hq_le | hq_gt
                  · have h_ge2 := hk_ge2 _ hne
                    have h_cw : c1 newPref ≤ c1 vStar - 2 := by
                      have := hlead newPref hne; omega
                    by_contra hgt
                    rw [← hidx_eq] at hgt
                    change ¬ c1_q newPref ≤ c1 vStar - 2 at hgt
                    have ht1_true : (infCfg hm inp α t₁).objVal (newPref, c1 newPref) = true :=
                      infCfg_objVal_mono hm inp α t_q t₁ hq_le ht₁ _
                        ((hex_q newPref).1 (c1 newPref) (by omega))
                    rw [(hex newPref).2] at ht1_true; cases ht1_true
                  · obtain ⟨ihq1, ihq2, _⟩ := ih t_q (by omega) (Nat.le_of_lt hq_gt) (by omega)
                    have hge_vStar : c1 vStar ≤ c1_q vStar := by
                      by_contra hlt
                      have htr := ihq1 (c1_q vStar) (by omega)
                      rw [(hex_q vStar).2] at htr; cases htr
                    have hle_new : idx ≤ c1 vStar - 1 := by
                      rw [← hidx_eq]
                      change c1_q newPref ≤ c1 vStar - 1
                      have h_ge2 := hk_ge2 _ hne
                      by_contra hgt
                      have hfl := ihq2 newPref hne
                      have htr := (hex_q newPref).1 (c1 vStar - 1) (by omega)
                      rw [hfl] at htr; cases htr
                    omega
        · have hst_eq : C'.procState q = C.procState q := by
            rw [hC']; exact (trackInfReadWrite1Algo n m hm).step_procState_ne C p hqp
          exact ih3 q idx (by rw [← hst_eq]; exact hph) (by rw [← hst_eq]; exact hne)

private lemma trackInf_agreement {n m : ℕ} (hm : 1 ≤ m) :
    (trackInfReadWrite1Algo n m hm).Agreement := by
  rintro _ ⟨inp, α, rfl⟩ p q u v hp hq
  have hinv := trackInfInv_all hm inp α α.length le_rfl
  have hp : (match ((infCfg hm inp α α.length).procState p).phase with
      | TrackInfPhase.done out => some out | _ => none) = some u := by
    simpa [trackInfReadWrite1Algo, infCfg, List.take_length] using hp
  have hq : (match ((infCfg hm inp α α.length).procState q).phase with
      | TrackInfPhase.done out => some out | _ => none) = some v := by
    simpa [trackInfReadWrite1Algo, infCfg, List.take_length] using hq
  cases hph_p : ((infCfg hm inp α α.length).procState p).phase with
  | collect1 _ _ _ | collect2 _ _ | poisedWrite _ => rw [hph_p] at hp; cases hp
  | done out_p =>
    rw [hph_p] at hp; injection hp with hp_eq; subst hp_eq
    cases hph_q : ((infCfg hm inp α α.length).procState q).phase with
    | collect1 _ _ _ | collect2 _ _ | poisedWrite _ => rw [hph_q] at hq; cases hq
    | done out_q =>
      rw [hph_q] at hq; injection hq with hq_eq; subst hq_eq
      have hp_inv := (hinv.2.2.2 p).2.2; rw [hph_p] at hp_inv
      have hq_inv := (hinv.2.2.2 q).2.2; rw [hph_q] at hq_inv
      rcases hp_inv with ⟨hout_p, t₁, ht₁, c1, hex1, hlead1⟩
      rcases hq_inv with ⟨hout_q, t₂, ht₂, c2, hex2, hlead2⟩
      by_contra hne
      rcases le_total t₁ t₂ with h12 | h21
      · obtain ⟨hl1, hl2, _⟩ := trackInf_lock hm inp α ht₁ hex1 hlead1 t₂ h12 ht₂
        have h_ge : c1 out_p ≤ c2 out_p := by
          by_contra hlt; have htr := hl1 (c2 out_p) (by omega); rw [(hex2 out_p).2] at htr; cases htr
        have h_le : c2 out_q ≤ c1 out_p - 1 := by
          have hge2 : 2 ≤ c1 out_p := by have := hlead1 out_q (Ne.symm hne); omega
          by_contra hgt; have hfl := hl2 out_q (Ne.symm hne)
          have htr := (hex2 out_q).1 (c1 out_p - 1) (by omega); rw [hfl] at htr; cases htr
        have := hlead2 out_p hne; omega
      · obtain ⟨hl1, hl2, _⟩ := trackInf_lock hm inp α ht₂ hex2 hlead2 t₁ h21 ht₁
        have h_ge : c2 out_q ≤ c1 out_q := by
          by_contra hlt; have htr := hl1 (c1 out_q) (by omega); rw [(hex1 out_q).2] at htr; cases htr
        have h_le : c1 out_p ≤ c2 out_q - 1 := by
          have hge2 : 2 ≤ c2 out_q := by have := hlead2 out_p hne; omega
          by_contra hgt; have hfl := hl2 out_p hne
          have htr := (hex1 out_p).1 (c2 out_q - 1) (by omega); rw [hfl] at htr; cases htr
        have := hlead1 out_q (Ne.symm hne); omega

private lemma trackInf_validity {n m : ℕ} (hm : 1 ≤ m) :
    (trackInfReadWrite1Algo n m hm).Validity := by
  intro inp α p v hv
  have hinv := trackInfInv_all hm inp α α.length le_rfl
  have hv : (match ((infCfg hm inp α α.length).procState p).phase with
      | TrackInfPhase.done out => some out | _ => none) = some v := by
    simpa [trackInfReadWrite1Algo, infCfg, List.take_length] using hv
  cases hph : ((infCfg hm inp α α.length).procState p).phase with
  | collect1 _ _ _ | collect2 _ _ | poisedWrite _ => rw [hph] at hv; cases hv
  | done out =>
    rw [hph] at hv; injection hv with heq; subst heq
    have hp_inv := (hinv.2.2.2 p).2.2; rw [hph] at hp_inv
    rw [hp_inv.1]
    obtain ⟨r, hr⟩ := (hinv.2.2.2 p).1
    exact ⟨r, hr.symm⟩

private def infTrackCount {m : ℕ} (mem : Fin m × ℕ → Bool) (B : ℕ) (w : Fin m) : ℕ :=
  match findFirstFin (fun i : Fin (B + 1) => !(mem (w, i.val))) with
  | some i => i.val
  | none => B

private lemma isExactInfCount_infTrackCount {m : ℕ} (mem : Fin m × ℕ → Bool) (B : ℕ)
    (_hpm : ∀ w i j, j < i → mem (w, i) = true → mem (w, j) = true)
    (hsupp : ∀ w i, B ≤ i → mem (w, i) = false) :
    IsExactInfCount mem (infTrackCount mem B) := by
  intro w
  unfold infTrackCount
  have hB : (!(mem (w, (⟨B, Nat.lt_succ_self B⟩ : Fin (B + 1)).val))) = true := by
    simp [hsupp w B le_rfl]
  obtain ⟨j, hj, _⟩ := findFirstFin_some_of_true (fun i : Fin (B + 1) => !(mem (w, i.val))) hB
  rw [hj]; dsimp only
  refine ⟨fun i hi => ?_, ?_⟩
  · have hm := findFirstFin_min (fun i : Fin (B + 1) => !(mem (w, i.val))) hj
      (j := ⟨i, by omega⟩) hi
    cases hval : mem (w, i)
    · rw [hval] at hm; simp at hm
    · rfl
  · have ht := findFirstFin_true (fun i : Fin (B + 1) => !(mem (w, i.val))) hj
    cases hval : mem (w, j.val)
    · rfl
    · rw [hval] at ht; simp at ht

private lemma trackInf_solo_collect1_any {n m : ℕ} (hm : 1 ≤ m)
    (C : InfDetConfig (trackInfReadWrite1Algo n m hm)) (p : Fin n)
    (cTrue : Fin m → ℕ) (hex : IsExactInfCount C.objVal cTrue)
    (hk_le : ∀ w : Fin m, (C.procState p).knownOne w ≤ cTrue w) :
    ∀ (rem_v : ℕ) (v : Fin m) (idx : ℕ) (c1 : Fin m → ℕ),
      m - v.val ≤ rem_v → idx ≤ cTrue v →
      (∀ w : Fin m, w < v → c1 w ≤ cTrue w) →
      (C.procState p).phase = .collect1 v idx c1 →
      ∃ (t : ℕ) (c1' : Fin m → ℕ),
        let C' := (trackInfReadWrite1Algo n m hm).exec C (List.replicate t p)
        C'.objVal = C.objVal ∧
        (C'.procState p).pref = (C.procState p).pref ∧
        (∀ w : Fin m, (C'.procState p).knownOne w ≤ cTrue w) ∧
        (∀ w : Fin m, c1' w ≤ cTrue w) ∧
        (∀ w : Fin m, v ≤ w → c1' w = cTrue w) ∧
        (∀ w : Fin m, w < v → c1' w = c1 w) ∧
        (C'.procState p).phase = .collect2 ⟨0, hm⟩ c1' := by
  intro rem_v
  induction rem_v generalizing C with
  | zero => intro v _ _ hmv _ _ _; have := v.isLt; omega
  | succ rem_v ih_v =>
    intro v idx c1 hmv hle_idx hprev hph
    have hinner : ∀ (rem_i : ℕ) (C0 : InfDetConfig (trackInfReadWrite1Algo n m hm)) (idx0 : ℕ),
        cTrue v - idx0 ≤ rem_i → idx0 ≤ cTrue v →
        C0.objVal = C.objVal → (C0.procState p).pref = (C.procState p).pref →
        (∀ w : Fin m, (C0.procState p).knownOne w ≤ cTrue w) →
        (C0.procState p).phase = .collect1 v idx0 c1 →
        ∃ (t : ℕ) (c1' : Fin m → ℕ),
          let C' := (trackInfReadWrite1Algo n m hm).exec C0 (List.replicate t p)
          C'.objVal = C.objVal ∧
          (C'.procState p).pref = (C.procState p).pref ∧
          (∀ w : Fin m, (C'.procState p).knownOne w ≤ cTrue w) ∧
          (∀ w : Fin m, c1' w ≤ cTrue w) ∧
          (∀ w : Fin m, v ≤ w → c1' w = cTrue w) ∧
          (∀ w : Fin m, w < v → c1' w = c1 w) ∧
          (C'.procState p).phase = .collect2 ⟨0, hm⟩ c1' := by
      have hadv : ∀ (C0 : InfDetConfig (trackInfReadWrite1Algo n m hm)),
          C0.objVal = C.objVal → (C0.procState p).pref = (C.procState p).pref →
          (∀ w : Fin m, (C0.procState p).knownOne w ≤ cTrue w) →
          (C0.procState p).phase = .collect1 v (cTrue v) c1 →
          ∃ (t : ℕ) (c1' : Fin m → ℕ),
            let C' := (trackInfReadWrite1Algo n m hm).exec C0 (List.replicate t p)
            C'.objVal = C.objVal ∧
            (C'.procState p).pref = (C.procState p).pref ∧
            (∀ w : Fin m, (C'.procState p).knownOne w ≤ cTrue w) ∧
            (∀ w : Fin m, c1' w ≤ cTrue w) ∧
            (∀ w : Fin m, v ≤ w → c1' w = cTrue w) ∧
            (∀ w : Fin m, w < v → c1' w = c1 w) ∧
            (C'.procState p).phase = .collect2 ⟨0, hm⟩ c1' := by
        intro C0 hobj0 hpref0 hk0 hph0
        let C1 := (trackInfReadWrite1Algo n m hm).step C0 p
        have hC1_obj : C1.objVal = C.objVal := by
          dsimp only [C1]; unfold InfDetAlgo.step; dsimp only [trackInfReadWrite1Algo]
          simp only [hph0, readWrite1ObjSpec]
          ext addr; by_cases h : addr = (v, cTrue v)
          · subst h; simp [hobj0]
          · simp [h, hobj0]
        have hresp : C0.objVal (v, cTrue v) = false := by rw [hobj0]; exact (hex v).2
        have hC1_st : C1.procState p =
            (let st := C0.procState p
             let c1' := Function.update c1 v (cTrue v)
             let k1' := Function.update st.knownOne v (max (st.knownOne v) (cTrue v))
             if h : v.val + 1 < m then
               ⟨st.pref, k1', .collect1 ⟨v.val + 1, h⟩ (k1' ⟨v.val + 1, h⟩) c1'⟩
             else
               ⟨st.pref, k1', .collect2 ⟨0, hm⟩ c1'⟩) := by
          dsimp only [C1]; unfold InfDetAlgo.step; dsimp only [trackInfReadWrite1Algo]
          simp [hph0, hresp, readWrite1ObjSpec, Function.update_self]
        have hk1_le : ∀ w : Fin m,
            Function.update (C0.procState p).knownOne v
              (max ((C0.procState p).knownOne v) (cTrue v)) w ≤ cTrue w := by
          intro w; by_cases hwv : w = v
          · subst hwv; rw [Function.update_self]; exact max_le (hk0 w) le_rfl
          · rw [Function.update_of_ne hwv]; exact hk0 w
        have hc1'_le : ∀ w : Fin m, w ≤ v → Function.update c1 v (cTrue v) w ≤ cTrue w := by
          intro w hw; by_cases hwv : w = v
          · subst hwv; rw [Function.update_self]
          · rw [Function.update_of_ne hwv]
            exact hprev w (Fin.lt_def.mpr (by
              have h1 := Fin.le_def.mp hw; have h2 : w.val ≠ v.val := fun h => hwv (Fin.ext h); omega))
        by_cases hv : v.val + 1 < m
        · let v' : Fin m := ⟨v.val + 1, hv⟩
          let k1' := Function.update (C0.procState p).knownOne v
            (max ((C0.procState p).knownOne v) (cTrue v))
          have hC1_ph : (C1.procState p).phase =
              .collect1 v' (k1' v') (Function.update c1 v (cTrue v)) := by
            rw [hC1_st]; simp only [hv, ↓reduceDIte]; rfl
          have hC1_pref : (C1.procState p).pref = (C.procState p).pref := by
            rw [hC1_st]; simp only [hv, ↓reduceDIte]; exact hpref0
          have hC1_k : ∀ w, (C1.procState p).knownOne w ≤ cTrue w := by
            intro w; rw [hC1_st]; simp only [hv, ↓reduceDIte]; exact hk1_le w
          have hprev' : ∀ w : Fin m, w < v' → Function.update c1 v (cTrue v) w ≤ cTrue w := by
            intro w hw; exact hc1'_le w (Fin.le_def.mpr (Nat.lt_succ_iff.mp (Fin.lt_def.mp hw)))
          obtain ⟨t, c1', ht1, ht2, ht3, ht4, ht5, ht_pres, ht6⟩ := ih_v C1
            (by rw [hC1_obj]; exact hex) hC1_k v' (k1' v') (Function.update c1 v (cTrue v))
            (by dsimp [v']; omega) (hk1_le v') hprev' hC1_ph
          refine ⟨t + 1, c1', ?_, ?_, ?_, ht4, ?_, ?_, ?_⟩
          · rw [Nat.add_comm t 1, List.replicate_add, InfDetAlgo.exec_append, List.replicate_one,
              InfDetAlgo.exec_cons, InfDetAlgo.exec_nil]; exact ht1.trans hC1_obj
          · rw [Nat.add_comm t 1, List.replicate_add, InfDetAlgo.exec_append, List.replicate_one,
              InfDetAlgo.exec_cons, InfDetAlgo.exec_nil]; exact ht2.trans hC1_pref
          · rw [Nat.add_comm t 1, List.replicate_add, InfDetAlgo.exec_append, List.replicate_one,
              InfDetAlgo.exec_cons, InfDetAlgo.exec_nil]; exact ht3
          · intro w hw; by_cases hwv : w = v
            · rw [hwv, ht_pres v (Fin.lt_def.mpr (by dsimp [v']; omega)), Function.update_self]
            · exact ht5 w (Fin.le_def.mpr (by
                have h1 := Fin.le_def.mp hw; have h2 : w.val ≠ v.val := fun h => hwv (Fin.ext h)
                dsimp [v']; omega))
          · intro w hw
            have hwv : w ≠ v := fun h => by rw [h] at hw; exact lt_irrefl v hw
            rw [ht_pres w (Fin.lt_def.mpr (by have := Fin.lt_def.mp hw; dsimp [v']; omega)),
              Function.update_of_ne hwv]
          · rw [Nat.add_comm t 1, List.replicate_add, InfDetAlgo.exec_append, List.replicate_one,
              InfDetAlgo.exec_cons, InfDetAlgo.exec_nil]; exact ht6
        · refine ⟨1, Function.update c1 v (cTrue v), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simpa [C1] using hC1_obj
          · rw [List.replicate_one, InfDetAlgo.exec_cons, InfDetAlgo.exec_nil]
            change (C1.procState p).pref = (C.procState p).pref
            rw [hC1_st]; simp only [hv, ↓reduceDIte]; exact hpref0
          · rw [List.replicate_one, InfDetAlgo.exec_cons, InfDetAlgo.exec_nil]
            intro w; change (C1.procState p).knownOne w ≤ cTrue w
            rw [hC1_st]; simp only [hv, ↓reduceDIte]; exact hk1_le w
          · intro w; exact hc1'_le w (Fin.le_def.mpr (by have := w.isLt; omega))
          · intro w hw
            have hw_eq : w = v := Fin.ext (by have := Fin.le_def.mp hw; omega)
            subst hw_eq; rw [Function.update_self]
          · intro w hw
            rw [Function.update_of_ne (fun h : w = v => by rw [h] at hw; exact lt_irrefl v hw)]
          · rw [List.replicate_one, InfDetAlgo.exec_cons, InfDetAlgo.exec_nil]
            change (C1.procState p).phase = .collect2 ⟨0, hm⟩ _
            rw [hC1_st]; simp only [hv, ↓reduceDIte]
      intro rem_i
      induction rem_i with
      | zero =>
        intro C0 idx0 hri hle0 hobj0 hpref0 hk0 hph0
        have hidx_eq : idx0 = cTrue v := by omega
        subst hidx_eq; exact hadv C0 hobj0 hpref0 hk0 hph0
      | succ rem_i ih_i =>
        intro C0 idx0 hri hle0 hobj0 hpref0 hk0 hph0
        by_cases hdone : idx0 = cTrue v
        · subst hdone; exact hadv C0 hobj0 hpref0 hk0 hph0
        · have hlt : idx0 < cTrue v := by omega
          have hresp : C0.objVal (v, idx0) = true := by rw [hobj0]; exact (hex v).1 idx0 hlt
          let C1 := (trackInfReadWrite1Algo n m hm).step C0 p
          have hC1_obj : C1.objVal = C.objVal := by
            dsimp only [C1]; unfold InfDetAlgo.step; dsimp only [trackInfReadWrite1Algo]
            simp only [hph0, readWrite1ObjSpec]
            ext addr; by_cases h : addr = (v, idx0)
            · subst h; simp [hobj0]
            · simp [h, hobj0]
          have hC1_st : C1.procState p =
              let st := C0.procState p
              let k1' := Function.update st.knownOne v (max (st.knownOne v) (idx0 + 1))
              ⟨st.pref, k1', .collect1 v (idx0 + 1) c1⟩ := by
            dsimp only [C1]; unfold InfDetAlgo.step; dsimp only [trackInfReadWrite1Algo]
            simp [hph0, hresp, readWrite1ObjSpec, Function.update_self]
          have hC1_k : ∀ w, (C1.procState p).knownOne w ≤ cTrue w := by
            intro w; rw [hC1_st]; dsimp only; by_cases hwv : w = v
            · subst hwv; rw [Function.update_self]; exact max_le (hk0 w) hlt
            · rw [Function.update_of_ne hwv]; exact hk0 w
          obtain ⟨t, c1', ht1, ht2, ht3, ht4, ht5, ht_pres, ht6⟩ := ih_i C1 (idx0 + 1)
            (by omega) hlt hC1_obj (by rw [hC1_st]; exact hpref0) hC1_k (by rw [hC1_st])
          refine ⟨t + 1, c1', ?_, ?_, ?_, ht4, ht5, ht_pres, ?_⟩
          · rw [Nat.add_comm t 1, List.replicate_add, InfDetAlgo.exec_append, List.replicate_one,
              InfDetAlgo.exec_cons, InfDetAlgo.exec_nil]; exact ht1
          · rw [Nat.add_comm t 1, List.replicate_add, InfDetAlgo.exec_append, List.replicate_one,
              InfDetAlgo.exec_cons, InfDetAlgo.exec_nil]; exact ht2
          · rw [Nat.add_comm t 1, List.replicate_add, InfDetAlgo.exec_append, List.replicate_one,
              InfDetAlgo.exec_cons, InfDetAlgo.exec_nil]; exact ht3
          · rw [Nat.add_comm t 1, List.replicate_add, InfDetAlgo.exec_append, List.replicate_one,
              InfDetAlgo.exec_cons, InfDetAlgo.exec_nil]; exact ht6
    exact hinner (cTrue v - idx) C idx le_rfl hle_idx rfl rfl hk_le hph

private lemma trackInf_solo_collect2_exact {n m : ℕ} (hm : 1 ≤ m)
    (C : InfDetConfig (trackInfReadWrite1Algo n m hm)) (p : Fin n)
    (cTrue : Fin m → ℕ) (hex : IsExactInfCount C.objVal cTrue) :
    ∀ (rem_v : ℕ) (v : Fin m), m - v.val ≤ rem_v →
      (C.procState p).phase = .collect2 v cTrue →
      ∃ t : ℕ,
        let C' := (trackInfReadWrite1Algo n m hm).exec C (List.replicate t p)
        C'.objVal = C.objVal ∧
        (∀ w : Fin m, (C'.procState p).knownOne w = (C.procState p).knownOne w) ∧
        (if hasLeadTwo cTrue (C.procState p).pref then
          (C'.procState p).phase = .done (C.procState p).pref
        else
          let newPref := if cTrue (C.procState p).pref = finMax cTrue then
            (C.procState p).pref else pickMaxIdx hm cTrue
          (C'.procState p).pref = newPref ∧
          (C'.procState p).phase = .poisedWrite (cTrue newPref)) := by
  intro rem_v
  induction rem_v generalizing C with
  | zero => intro v hmv _; have := v.isLt; omega
  | succ rem_v ih =>
    intro v hmv hph
    let C1 := (trackInfReadWrite1Algo n m hm).step C p
    have hC1_obj : C1.objVal = C.objVal := by
      dsimp only [C1]; unfold InfDetAlgo.step; dsimp only [trackInfReadWrite1Algo]
      simp only [hph, readWrite1ObjSpec]
      ext addr; by_cases h : addr = (v, cTrue v)
      · subst h; simp
      · simp [h]
    have hresp : C.objVal (v, cTrue v) = false := (hex v).2
    have hC1_st : C1.procState p =
        (let st := C.procState p
         if h : v.val + 1 < m then
           ⟨st.pref, st.knownOne, .collect2 ⟨v.val + 1, h⟩ cTrue⟩
         else
           if hasLeadTwo cTrue st.pref then
             ⟨st.pref, st.knownOne, .done st.pref⟩
           else
             let newPref := if cTrue st.pref = finMax cTrue then st.pref else pickMaxIdx hm cTrue
             ⟨newPref, st.knownOne, .poisedWrite (cTrue newPref)⟩) := by
      dsimp only [C1]; unfold InfDetAlgo.step; dsimp only [trackInfReadWrite1Algo]
      simp [hph, hresp, readWrite1ObjSpec, Function.update_self]
    by_cases hv : v.val + 1 < m
    · have hC1_ph : (C1.procState p).phase = .collect2 ⟨v.val + 1, hv⟩ cTrue := by
        rw [hC1_st]; simp only [hv, ↓reduceDIte]
      have hC1_pref : (C1.procState p).pref = (C.procState p).pref := by
        rw [hC1_st]; simp only [hv, ↓reduceDIte]
      have hC1_k : ∀ w, (C1.procState p).knownOne w = (C.procState p).knownOne w := by
        intro w; rw [hC1_st]; simp only [hv, ↓reduceDIte]
      obtain ⟨t, ht1, ht2, ht3⟩ := ih C1 (by rw [hC1_obj]; exact hex) ⟨v.val + 1, hv⟩
        (by dsimp; omega) hC1_ph
      rw [hC1_pref] at ht3
      refine ⟨t + 1, ?_, ?_, ?_⟩
      · rw [Nat.add_comm t 1, List.replicate_add, InfDetAlgo.exec_append, List.replicate_one,
          InfDetAlgo.exec_cons, InfDetAlgo.exec_nil]; exact ht1.trans hC1_obj
      · rw [Nat.add_comm t 1, List.replicate_add, InfDetAlgo.exec_append, List.replicate_one,
          InfDetAlgo.exec_cons, InfDetAlgo.exec_nil]
        intro w; exact (ht2 w).trans (hC1_k w)
      · rw [Nat.add_comm t 1, List.replicate_add, InfDetAlgo.exec_append, List.replicate_one,
          InfDetAlgo.exec_cons, InfDetAlgo.exec_nil]; exact ht3
    · refine ⟨1, ?_, ?_, ?_⟩
      · simpa [C1] using hC1_obj
      · rw [List.replicate_one, InfDetAlgo.exec_cons, InfDetAlgo.exec_nil]
        intro w; change (C1.procState p).knownOne w = (C.procState p).knownOne w
        rw [hC1_st]; simp only [hv, ↓reduceDIte]
        by_cases hlead : hasLeadTwo cTrue (C.procState p).pref = true
        · simp [hlead]
        · simp [hlead]
      · rw [List.replicate_one, InfDetAlgo.exec_cons, InfDetAlgo.exec_nil]
        dsimp only
        by_cases hlead : hasLeadTwo cTrue (C.procState p).pref = true
        · simp only [hlead, ↓reduceIte]
          change (C1.procState p).phase = .done (C.procState p).pref
          rw [hC1_st]; simp only [hv, ↓reduceDIte]; simp [hlead]
        · simp only [hlead]
          change (C1.procState p).pref = _ ∧ (C1.procState p).phase = _
          rw [hC1_st]; simp only [hv, ↓reduceDIte]; simp [hlead]

private lemma trackInf_step_poisedWrite {n m : ℕ} (hm : 1 ≤ m)
    (C : InfDetConfig (trackInfReadWrite1Algo n m hm)) (p : Fin n) (idx : ℕ)
    (hph : (C.procState p).phase = .poisedWrite idx) :
    let C' := (trackInfReadWrite1Algo n m hm).step C p
    C'.objVal = Function.update C.objVal ((C.procState p).pref, idx) true ∧
    C'.procState p =
      (let k1' := Function.update (C.procState p).knownOne (C.procState p).pref
        (max ((C.procState p).knownOne (C.procState p).pref) (idx + 1))
      ⟨(C.procState p).pref, k1', .collect1 ⟨0, hm⟩ (k1' ⟨0, hm⟩) (fun _ => 0)⟩) := by
  refine ⟨?_, ?_⟩
  · unfold InfDetAlgo.step; dsimp only [trackInfReadWrite1Algo]
    simp only [hph, readWrite1ObjSpec]
    ext addr; by_cases h : addr = ((C.procState p).pref, idx)
    · subst h; simp
    · simp [h]
  · unfold InfDetAlgo.step; dsimp only [trackInfReadWrite1Algo]
    simp [hph, readWrite1ObjSpec, Function.update_self]

private lemma trackInf_solo_from_collect1_zero {n m : ℕ} (hm : 1 ≤ m)
    (C : InfDetConfig (trackInfReadWrite1Algo n m hm)) (p : Fin n)
    (hpm : ∀ w i j, j < i → C.objVal (w, i) = true → C.objVal (w, j) = true)
    (cTrue : Fin m → ℕ) (hex : IsExactInfCount C.objVal cTrue)
    (hk_le : ∀ w : Fin m, (C.procState p).knownOne w ≤ cTrue w)
    (hph : (C.procState p).phase = .collect1 ⟨0, hm⟩ ((C.procState p).knownOne ⟨0, hm⟩) (fun _ => 0)) :
    ∃ t : ℕ, ((trackInfReadWrite1Algo n m hm).decided
      (((trackInfReadWrite1Algo n m hm).exec C (List.replicate t p)).procState p)).isSome := by
  have hround : ∀ (C0 : InfDetConfig (trackInfReadWrite1Algo n m hm)) (cT : Fin m → ℕ),
      (∀ w i j, j < i → C0.objVal (w, i) = true → C0.objVal (w, j) = true) →
      IsExactInfCount C0.objVal cT →
      (∀ w, (C0.procState p).knownOne w ≤ cT w) →
      (C0.procState p).phase = .collect1 ⟨0, hm⟩ ((C0.procState p).knownOne ⟨0, hm⟩) (fun _ => 0) →
      ∃ t : ℕ,
        let C1 := (trackInfReadWrite1Algo n m hm).exec C0 (List.replicate t p)
        (∃ out, (C1.procState p).phase = .done out) ∨
        (∃ newPref cT',
          (∀ w i j, j < i → C1.objVal (w, i) = true → C1.objVal (w, j) = true) ∧
          IsExactInfCount C1.objVal cT' ∧
          (C1.procState p).pref = newPref ∧
          (∀ w, (C1.procState p).knownOne w ≤ cT' w) ∧
          ((C1.procState p).phase = .collect1 ⟨0, hm⟩ ((C1.procState p).knownOne ⟨0, hm⟩) (fun _ => 0)) ∧
          (cT' = Function.update cT newPref (cT newPref + 1)) ∧
          (cT newPref = finMax cT) ∧
          (∀ w : Fin m, w ≠ newPref → cT' w + 1 ≤ cT' newPref) ∧
          ((∀ w : Fin m, w ≠ newPref → cT w + 1 ≤ cT newPref) →
            ∀ w : Fin m, w ≠ newPref → cT' w + 2 ≤ cT' newPref)) := by
    intro C0 cT hpm0 hex0 hk0 hph0
    obtain ⟨t₁, c1', ht1_obj, ht1_pref, ht1_k, _, ht1_all, _, ht1_ph⟩ :=
      trackInf_solo_collect1_any hm C0 p cT hex0 hk0 m ⟨0, hm⟩ ((C0.procState p).knownOne ⟨0, hm⟩)
        (fun _ => 0) (by omega) (hk0 _)
        (fun w hw => False.elim (Nat.not_lt_zero _ (Fin.lt_def.mp hw))) hph0
    have hc1'_eq : c1' = cT := funext fun w => ht1_all w (Fin.le_def.mpr (Nat.zero_le _))
    rw [hc1'_eq] at ht1_ph
    let C1 := (trackInfReadWrite1Algo n m hm).exec C0 (List.replicate t₁ p)
    obtain ⟨t₂, ht2_obj, ht2_k, ht2_res⟩ :=
      trackInf_solo_collect2_exact hm C1 p cT (by rw [ht1_obj]; exact hex0) m ⟨0, hm⟩
        (by omega) ht1_ph
    let C2 := (trackInfReadWrite1Algo n m hm).exec C1 (List.replicate t₂ p)
    dsimp only at ht2_res
    by_cases hlead : hasLeadTwo cT (C1.procState p).pref = true
    · simp only [hlead, ↓reduceIte] at ht2_res
      refine ⟨t₁ + t₂, Or.inl ⟨(C1.procState p).pref, ?_⟩⟩
      rw [List.replicate_add, InfDetAlgo.exec_append]; exact ht2_res
    · simp only [hlead] at ht2_res
      rcases ht2_res with ⟨ht2_pref, ht2_ph⟩
      let newPref := if cT (C1.procState p).pref = finMax cT then
        (C1.procState p).pref else pickMaxIdx hm cT
      have hmax_new : cT newPref = finMax cT := by
        dsimp only [newPref]; split_ifs with hm_eq
        · exact hm_eq
        · exact pickMaxIdx_eq hm cT
      let C3 := (trackInfReadWrite1Algo n m hm).step C2 p
      have hph2' : (C2.procState p).phase = .poisedWrite (cT newPref) := ht2_ph
      have hpref2' : (C2.procState p).pref = newPref := ht2_pref
      obtain ⟨hC3_obj0, hC3_st⟩ := trackInf_step_poisedWrite hm C2 p (cT newPref) hph2'
      rw [hpref2'] at hC3_obj0 hC3_st
      have hC3_obj : C3.objVal = Function.update C0.objVal (newPref, cT newPref) true := by
        rw [hC3_obj0]
        change Function.update (((trackInfReadWrite1Algo n m hm).exec C1 (List.replicate t₂ p)).objVal)
          (newPref, cT newPref) true = _
        rw [ht2_obj, ht1_obj]
      let cT' := Function.update cT newPref (cT newPref + 1)
      have hex3 : IsExactInfCount C3.objVal cT' := by
        intro w; rw [hC3_obj]; dsimp only [cT']; by_cases hw : w = newPref
        · rw [hw, Function.update_self]
          refine ⟨fun i hi => ?_, ?_⟩
          · by_cases hi_eq : i = cT newPref
            · rw [hi_eq, Function.update_self]
            · rw [Function.update_of_ne (fun h => hi_eq (Prod.mk.inj h).2)]
              exact (hex0 newPref).1 i (by omega)
          · rw [Function.update_of_ne (fun h => by have := (Prod.mk.inj h).2; omega)]
            by_contra htr
            have htr' : C0.objVal (newPref, cT newPref + 1) = true := by
              cases hv : C0.objVal (newPref, cT newPref + 1)
              · rw [hv] at htr; exact absurd rfl htr
              · rfl
            have hpm_w := hpm0 newPref (cT newPref + 1) (cT newPref) (Nat.lt_succ_self _) htr'
            rw [(hex0 newPref).2] at hpm_w; cases hpm_w
        · rw [Function.update_of_ne hw]
          refine ⟨fun i hi => ?_, ?_⟩
          · rw [Function.update_of_ne (fun h => hw (Prod.mk.inj h).1)]; exact (hex0 w).1 i hi
          · rw [Function.update_of_ne (fun h => hw (Prod.mk.inj h).1)]; exact (hex0 w).2
      have hpm3 : ∀ w i j, j < i → C3.objVal (w, i) = true → C3.objVal (w, j) = true := by
        intro w i j hji hi
        rw [hC3_obj] at hi ⊢
        by_cases hw : w = newPref
        · rw [hw] at hi ⊢
          by_cases hwi : i = cT newPref
          · rw [hwi] at hji
            rw [Function.update_of_ne (fun h => by have := (Prod.mk.inj h).2; omega)]
            exact (hex0 newPref).1 j hji
          · rw [Function.update_of_ne (fun h => hwi (Prod.mk.inj h).2)] at hi
            by_cases hwj : j = cT newPref
            · rw [hwj, Function.update_self]
            · rw [Function.update_of_ne (fun h => hwj (Prod.mk.inj h).2)]
              exact hpm0 newPref i j hji hi
        · rw [Function.update_of_ne (fun h => hw (Prod.mk.inj h).1)] at hi ⊢
          exact hpm0 w i j hji hi
      have hk3_le : ∀ w, (C3.procState p).knownOne w ≤ cT' w := by
        intro w; rw [hC3_st]; dsimp only [cT']; by_cases hw : w = newPref
        · rw [hw, Function.update_self, Function.update_self]
          exact max_le (le_trans (le_of_eq_of_le (ht2_k newPref) (ht1_k newPref)) (Nat.le_succ _)) le_rfl
        · rw [Function.update_of_ne hw, Function.update_of_ne hw]
          exact le_of_eq_of_le (ht2_k w) (ht1_k w)
      have hC3_exec : (trackInfReadWrite1Algo n m hm).exec C0 (List.replicate (t₁ + t₂ + 1) p) = C3 := by
        rw [List.replicate_add, List.replicate_add, InfDetAlgo.exec_append, InfDetAlgo.exec_append,
          List.replicate_one, InfDetAlgo.exec_cons, InfDetAlgo.exec_nil]
      refine ⟨t₁ + t₂ + 1, ?_⟩
      rw [hC3_exec]
      refine Or.inr ⟨newPref, cT', hpm3, hex3, by rw [hC3_st], hk3_le, by rw [hC3_st], rfl, hmax_new, ?_, ?_⟩
      · intro w hw; dsimp [cT']; rw [Function.update_self, Function.update_of_ne hw]
        have := le_finMax cT w; omega
      · intro hstrict w hw; dsimp [cT']; rw [Function.update_self, Function.update_of_ne hw]
        have := hstrict w hw; omega
  obtain ⟨t₁, hres1⟩ := hround C cTrue hpm hex hk_le hph
  rcases hres1 with ⟨out1, hd1⟩ | ⟨p1, cT1, hpm1, hex1, hpref1, hk1, hph1, _, _, hlead1, _⟩
  · exact ⟨t₁, by
      rw [show (trackInfReadWrite1Algo n m hm).decided =
        fun s => match s.phase with | TrackInfPhase.done o => some o | _ => none from rfl]
      dsimp only; rw [hd1]; rfl⟩
  · let C1 := (trackInfReadWrite1Algo n m hm).exec C (List.replicate t₁ p)
    obtain ⟨t₂, hres2⟩ := hround C1 cT1 hpm1 hex1 hk1 hph1
    rcases hres2 with ⟨out2, hd2⟩ | ⟨p2, cT2, hpm2, hex2, hpref2, hk2, hph2, _, hmax2, _, hlead2⟩
    · exact ⟨t₁ + t₂, by
        rw [List.replicate_add, InfDetAlgo.exec_append]
        rw [show (trackInfReadWrite1Algo n m hm).decided =
          fun s => match s.phase with | TrackInfPhase.done o => some o | _ => none from rfl]
        dsimp only; dsimp only [C1] at hd2; rw [hd2]; rfl⟩
    · let C2 := (trackInfReadWrite1Algo n m hm).exec C1 (List.replicate t₂ p)
      have hp2_eq : p2 = p1 := by
        by_contra hne
        have h1 := hlead1 p2 hne
        have hmax := le_finMax cT1 p1
        omega
      subst hp2_eq
      have hlead2_full : ∀ w : Fin m, w ≠ p2 → cT2 w + 2 ≤ cT2 p2 := hlead2 hlead1
      obtain ⟨t₃a, c1_3, ht3a_obj, ht3a_pref, _, _, ht3a_all, _, ht3a_ph⟩ :=
        trackInf_solo_collect1_any hm C2 p cT2 hex2 hk2 m ⟨0, hm⟩ ((C2.procState p).knownOne ⟨0, hm⟩)
          (fun _ => 0) (by omega) (hk2 _)
          (fun w hw => False.elim (Nat.not_lt_zero _ (Fin.lt_def.mp hw))) hph2
      have hc1_3_eq : c1_3 = cT2 := funext fun w => ht3a_all w (Fin.le_def.mpr (Nat.zero_le _))
      rw [hc1_3_eq] at ht3a_ph
      let C3 := (trackInfReadWrite1Algo n m hm).exec C2 (List.replicate t₃a p)
      obtain ⟨t₃b, _, _, ht3b_res⟩ :=
        trackInf_solo_collect2_exact hm C3 p cT2 (by rw [ht3a_obj]; exact hex2) m ⟨0, hm⟩
          (by omega) ht3a_ph
      have hpref_C3 : (C3.procState p).pref = p2 := ht3a_pref.trans hpref2
      have hlead_bool : hasLeadTwo cT2 (C3.procState p).pref = true :=
        (hasLeadTwo_iff cT2 (C3.procState p).pref).mpr (fun w hw => by
          rw [hpref_C3] at hw ⊢; exact hlead2_full w hw)
      dsimp only at ht3b_res
      simp only [hlead_bool, ↓reduceIte] at ht3b_res
      refine ⟨t₁ + t₂ + t₃a + t₃b, ?_⟩
      rw [List.replicate_add, List.replicate_add, List.replicate_add,
        InfDetAlgo.exec_append, InfDetAlgo.exec_append, InfDetAlgo.exec_append]
      rw [show (trackInfReadWrite1Algo n m hm).decided =
        fun s => match s.phase with | TrackInfPhase.done o => some o | _ => none from rfl]
      dsimp only [C3, C2, C1] at ht3b_res
      dsimp only
      rw [ht3b_res]; rfl

private lemma trackInf_obstructionFree {n m : ℕ} (hm : 1 ≤ m) :
    (trackInfReadWrite1Algo n m hm).ObstructionFree := by
  rintro _ ⟨inp, α, rfl⟩ p
  have hinv := trackInfInv_all hm inp α α.length le_rfl
  let C := infCfg hm inp α α.length
  have hC_take : C = (trackInfReadWrite1Algo n m hm).exec
      ((trackInfReadWrite1Algo n m hm).initConfig inp) α := by
    dsimp only [C, infCfg]; rw [List.take_length]
  let cTrue := infTrackCount C.objVal α.length
  have hex : IsExactInfCount C.objVal cTrue :=
    isExactInfCount_infTrackCount C.objVal α.length hinv.1 hinv.2.1
  have hk_le : ∀ w, (C.procState p).knownOne w ≤ cTrue w := by
    intro w; by_contra hgt
    have htr := (hinv.2.2.2 p).2.1 w (cTrue w) (by dsimp only [C] at hgt; omega)
    rw [(hex w).2] at htr; cases htr
  have h_from_zero : ∀ (C0 : InfDetConfig (trackInfReadWrite1Algo n m hm)) (β : List (Fin n)),
      C0 = (trackInfReadWrite1Algo n m hm).exec ((trackInfReadWrite1Algo n m hm).initConfig inp) β →
      (C0.procState p).phase = .collect1 ⟨0, hm⟩ ((C0.procState p).knownOne ⟨0, hm⟩) (fun _ => 0) →
      ∃ t : ℕ, ((trackInfReadWrite1Algo n m hm).decided
        (((trackInfReadWrite1Algo n m hm).exec C0 (List.replicate t p)).procState p)).isSome := by
    intro C0 β rfl hph0
    have hinf0 : infCfg hm inp β β.length =
        (trackInfReadWrite1Algo n m hm).exec ((trackInfReadWrite1Algo n m hm).initConfig inp) β := by
      dsimp only [infCfg]; rw [List.take_length]
    have hinv0 := trackInfInv_all hm inp β β.length le_rfl
    let cT0 := infTrackCount (infCfg hm inp β β.length).objVal β.length
    have hex0 : IsExactInfCount (infCfg hm inp β β.length).objVal cT0 :=
      isExactInfCount_infTrackCount _ β.length hinv0.1 hinv0.2.1
    have hk0 : ∀ w, ((infCfg hm inp β β.length).procState p).knownOne w ≤ cT0 w := by
      intro w; by_contra hgt
      have htr := (hinv0.2.2.2 p).2.1 w (cT0 w) (by omega)
      rw [(hex0 w).2] at htr; cases htr
    have hpm0 := hinv0.1
    rw [hinf0] at hpm0 hex0 hk0
    exact trackInf_solo_from_collect1_zero hm _ p hpm0 cT0 hex0 hk0 hph0
  cases hph : (C.procState p).phase with
  | done out =>
    exact ⟨0, by rw [List.replicate_zero, InfDetAlgo.exec_nil, ← hC_take]; change (match (C.procState p).phase with
      | .done o => some o | _ => none).isSome = true; rw [hph]; rfl⟩
  | poisedWrite idx =>
    let C1 := (trackInfReadWrite1Algo n m hm).step C p
    have hC1_eq : C1 = (trackInfReadWrite1Algo n m hm).exec
        ((trackInfReadWrite1Algo n m hm).initConfig inp) (α ++ [p]) := by
      rw [InfDetAlgo.exec_append, InfDetAlgo.exec_cons, InfDetAlgo.exec_nil, ← hC_take]
    have hC1_ph : (C1.procState p).phase =
        .collect1 ⟨0, hm⟩ ((C1.procState p).knownOne ⟨0, hm⟩) (fun _ => 0) := by
      dsimp only [C1]; unfold InfDetAlgo.step; dsimp only [trackInfReadWrite1Algo]
      simp [hph, readWrite1ObjSpec, Function.update_self]
    obtain ⟨t, ht⟩ := h_from_zero C1 (α ++ [p]) hC1_eq hC1_ph
    exact ⟨1 + t, by rw [List.replicate_add, InfDetAlgo.exec_append, List.replicate_one,
      InfDetAlgo.exec_cons, InfDetAlgo.exec_nil]; simpa [C1, ← hC_take] using ht⟩
  | collect2 v c1 =>
    have hc2_inv := (hinv.2.2.2 p).2.2; rw [hph] at hc2_inv
    have hloop : ∀ (rem : ℕ) (C0 : InfDetConfig (trackInfReadWrite1Algo n m hm)) (β : List (Fin n))
        (v0 : Fin m), m - v0.val ≤ rem →
        C0 = (trackInfReadWrite1Algo n m hm).exec ((trackInfReadWrite1Algo n m hm).initConfig inp) β →
        (C0.procState p).phase = .collect2 v0 c1 →
        ∃ t : ℕ, ((trackInfReadWrite1Algo n m hm).decided
          (((trackInfReadWrite1Algo n m hm).exec C0 (List.replicate t p)).procState p)).isSome := by
      intro rem
      induction rem with
      | zero => intro _ _ v0 hm0 _ _; have := v0.isLt; omega
      | succ rem ih =>
        intro C0 β v0 hm0 hC0_eq hph0
        let C1 := (trackInfReadWrite1Algo n m hm).step C0 p
        have hC1_eq : C1 = (trackInfReadWrite1Algo n m hm).exec
            ((trackInfReadWrite1Algo n m hm).initConfig inp) (β ++ [p]) := by
          rw [InfDetAlgo.exec_append, InfDetAlgo.exec_cons, InfDetAlgo.exec_nil, ← hC0_eq]
        cases hresp : C0.objVal (v0, c1 v0) with
        | true =>
          have hC1_ph : (C1.procState p).phase =
              .collect1 ⟨0, hm⟩ ((C1.procState p).knownOne ⟨0, hm⟩) (fun _ => 0) := by
            dsimp only [C1]; unfold InfDetAlgo.step; dsimp only [trackInfReadWrite1Algo]
            simp [hph0, hresp, readWrite1ObjSpec, Function.update_self]
          obtain ⟨t, ht⟩ := h_from_zero C1 (β ++ [p]) hC1_eq hC1_ph
          exact ⟨1 + t, by rw [List.replicate_add, InfDetAlgo.exec_append, List.replicate_one,
            InfDetAlgo.exec_cons, InfDetAlgo.exec_nil]; exact ht⟩
        | false =>
          by_cases hv : v0.val + 1 < m
          · have hC1_ph : (C1.procState p).phase = .collect2 ⟨v0.val + 1, hv⟩ c1 := by
              dsimp only [C1]; unfold InfDetAlgo.step; dsimp only [trackInfReadWrite1Algo]
              simp [hph0, hresp, readWrite1ObjSpec, hv, Function.update_self]
            obtain ⟨t, ht⟩ := ih C1 (β ++ [p]) ⟨v0.val + 1, hv⟩ (by dsimp; omega) hC1_eq hC1_ph
            exact ⟨1 + t, by rw [List.replicate_add, InfDetAlgo.exec_append, List.replicate_one,
              InfDetAlgo.exec_cons, InfDetAlgo.exec_nil]; exact ht⟩
          · by_cases hlead : hasLeadTwo c1 (C0.procState p).pref = true
            · refine ⟨1, ?_⟩
              rw [List.replicate_one, InfDetAlgo.exec_cons, InfDetAlgo.exec_nil]
              change (match (C1.procState p).phase with | .done o => some o | _ => none).isSome = true
              dsimp only [C1]; unfold InfDetAlgo.step; dsimp only [trackInfReadWrite1Algo]
              simp [hph0, hresp, readWrite1ObjSpec, hv, hlead, Function.update_self]
            · let C2 := (trackInfReadWrite1Algo n m hm).step C1 p
              have hC2_eq : C2 = (trackInfReadWrite1Algo n m hm).exec
                  ((trackInfReadWrite1Algo n m hm).initConfig inp) ((β ++ [p]) ++ [p]) := by
                rw [InfDetAlgo.exec_append, InfDetAlgo.exec_cons, InfDetAlgo.exec_nil, ← hC1_eq]
              have hC1_ph : ∃ idx, (C1.procState p).phase = .poisedWrite idx := by
                refine ⟨c1 (if c1 (C0.procState p).pref = finMax c1 then
                  (C0.procState p).pref else pickMaxIdx hm c1), ?_⟩
                dsimp only [C1]; unfold InfDetAlgo.step; dsimp only [trackInfReadWrite1Algo]
                simp [hph0, hresp, readWrite1ObjSpec, hv, hlead, Function.update_self]
              rcases hC1_ph with ⟨idx, hC1_pw⟩
              have hC2_ph : (C2.procState p).phase =
                  .collect1 ⟨0, hm⟩ ((C2.procState p).knownOne ⟨0, hm⟩) (fun _ => 0) := by
                dsimp only [C2]; unfold InfDetAlgo.step; dsimp only [trackInfReadWrite1Algo]
                simp [hC1_pw, readWrite1ObjSpec, Function.update_self]
              obtain ⟨t, ht⟩ := h_from_zero C2 ((β ++ [p]) ++ [p]) hC2_eq hC2_ph
              exact ⟨2 + t, by
                rw [List.replicate_add, show (2 : ℕ) = 1 + 1 from rfl, List.replicate_add,
                  InfDetAlgo.exec_append, InfDetAlgo.exec_append, List.replicate_one,
                  InfDetAlgo.exec_cons, InfDetAlgo.exec_nil, InfDetAlgo.exec_cons, InfDetAlgo.exec_nil]
                exact ht⟩
    rw [← hC_take]
    exact hloop m C α v (Nat.sub_le _ _) hC_take hph
  | collect1 v idx c1 =>
    have hc1_inv := (hinv.2.2.2 p).2.2; rw [hph] at hc1_inv
    have hidx_le : idx ≤ cTrue v := by
      by_contra hgt
      have htr := hc1_inv.2.1 (cTrue v) (by omega)
      rw [(hex v).2] at htr; cases htr
    have hprev_le : ∀ w : Fin m, w < v → c1 w ≤ cTrue w := by
      intro w hw; by_contra hgt
      have htr := hc1_inv.2.2 w hw (cTrue w) (by omega)
      rw [(hex w).2] at htr; cases htr
    obtain ⟨t₁, c1', _, _, _, _, _, _, ht1_ph⟩ :=
      trackInf_solo_collect1_any hm C p cTrue hex hk_le m v idx c1 (Nat.sub_le _ _) hidx_le hprev_le hph
    let C1 := (trackInfReadWrite1Algo n m hm).exec C (List.replicate t₁ p)
    have hC1_eq : C1 = (trackInfReadWrite1Algo n m hm).exec
        ((trackInfReadWrite1Algo n m hm).initConfig inp) (α ++ List.replicate t₁ p) := by
      rw [InfDetAlgo.exec_append, ← hC_take]
    have hloop : ∀ (rem : ℕ) (C0 : InfDetConfig (trackInfReadWrite1Algo n m hm)) (β : List (Fin n))
        (v0 : Fin m), m - v0.val ≤ rem →
        C0 = (trackInfReadWrite1Algo n m hm).exec ((trackInfReadWrite1Algo n m hm).initConfig inp) β →
        (C0.procState p).phase = .collect2 v0 c1' →
        ∃ t : ℕ, ((trackInfReadWrite1Algo n m hm).decided
          (((trackInfReadWrite1Algo n m hm).exec C0 (List.replicate t p)).procState p)).isSome := by
      intro rem
      induction rem with
      | zero => intro _ _ v0 hm0 _ _; have := v0.isLt; omega
      | succ rem ih =>
        intro C0 β v0 hm0 hC0_eq hph0
        let C01 := (trackInfReadWrite1Algo n m hm).step C0 p
        have hC01_eq : C01 = (trackInfReadWrite1Algo n m hm).exec
            ((trackInfReadWrite1Algo n m hm).initConfig inp) (β ++ [p]) := by
          rw [InfDetAlgo.exec_append, InfDetAlgo.exec_cons, InfDetAlgo.exec_nil, ← hC0_eq]
        cases hresp : C0.objVal (v0, c1' v0) with
        | true =>
          have hC01_ph : (C01.procState p).phase =
              .collect1 ⟨0, hm⟩ ((C01.procState p).knownOne ⟨0, hm⟩) (fun _ => 0) := by
            dsimp only [C01]; unfold InfDetAlgo.step; dsimp only [trackInfReadWrite1Algo]
            simp [hph0, hresp, readWrite1ObjSpec, Function.update_self]
          obtain ⟨t, ht⟩ := h_from_zero C01 (β ++ [p]) hC01_eq hC01_ph
          exact ⟨1 + t, by rw [List.replicate_add, InfDetAlgo.exec_append, List.replicate_one,
            InfDetAlgo.exec_cons, InfDetAlgo.exec_nil]; exact ht⟩
        | false =>
          by_cases hv : v0.val + 1 < m
          · have hC01_ph : (C01.procState p).phase = .collect2 ⟨v0.val + 1, hv⟩ c1' := by
              dsimp only [C01]; unfold InfDetAlgo.step; dsimp only [trackInfReadWrite1Algo]
              simp [hph0, hresp, readWrite1ObjSpec, hv, Function.update_self]
            obtain ⟨t, ht⟩ := ih C01 (β ++ [p]) ⟨v0.val + 1, hv⟩ (by dsimp; omega) hC01_eq hC01_ph
            exact ⟨1 + t, by rw [List.replicate_add, InfDetAlgo.exec_append, List.replicate_one,
              InfDetAlgo.exec_cons, InfDetAlgo.exec_nil]; exact ht⟩
          · by_cases hlead : hasLeadTwo c1' (C0.procState p).pref = true
            · refine ⟨1, ?_⟩
              rw [List.replicate_one, InfDetAlgo.exec_cons, InfDetAlgo.exec_nil]
              change (match (C01.procState p).phase with | .done o => some o | _ => none).isSome = true
              dsimp only [C01]; unfold InfDetAlgo.step; dsimp only [trackInfReadWrite1Algo]
              simp [hph0, hresp, readWrite1ObjSpec, hv, hlead, Function.update_self]
            · let C02 := (trackInfReadWrite1Algo n m hm).step C01 p
              have hC02_eq : C02 = (trackInfReadWrite1Algo n m hm).exec
                  ((trackInfReadWrite1Algo n m hm).initConfig inp) ((β ++ [p]) ++ [p]) := by
                rw [InfDetAlgo.exec_append, InfDetAlgo.exec_cons, InfDetAlgo.exec_nil, ← hC01_eq]
              have hC01_ph : ∃ idx, (C01.procState p).phase = .poisedWrite idx := by
                refine ⟨c1' (if c1' (C0.procState p).pref = finMax c1' then
                  (C0.procState p).pref else pickMaxIdx hm c1'), ?_⟩
                dsimp only [C01]; unfold InfDetAlgo.step; dsimp only [trackInfReadWrite1Algo]
                simp [hph0, hresp, readWrite1ObjSpec, hv, hlead, Function.update_self]
              rcases hC01_ph with ⟨idx', hC01_pw⟩
              have hC02_ph : (C02.procState p).phase =
                  .collect1 ⟨0, hm⟩ ((C02.procState p).knownOne ⟨0, hm⟩) (fun _ => 0) := by
                dsimp only [C02]; unfold InfDetAlgo.step; dsimp only [trackInfReadWrite1Algo]
                simp [hC01_pw, readWrite1ObjSpec, Function.update_self]
              obtain ⟨t, ht⟩ := h_from_zero C02 ((β ++ [p]) ++ [p]) hC02_eq hC02_ph
              refine ⟨2 + t, ?_⟩
              rw [show (2 : ℕ) + t = 1 + (1 + t) by omega, List.replicate_add, List.replicate_add,
                InfDetAlgo.exec_append, InfDetAlgo.exec_append, List.replicate_one,
                InfDetAlgo.exec_cons, InfDetAlgo.exec_nil, InfDetAlgo.exec_cons, InfDetAlgo.exec_nil]
              exact ht
    obtain ⟨t₂, ht2⟩ := hloop m C1 (α ++ List.replicate t₁ p) ⟨0, hm⟩ (Nat.sub_le _ _) hC1_eq ht1_ph
    refine ⟨t₁ + t₂, ?_⟩
    rw [List.replicate_add, InfDetAlgo.exec_append]
    simpa [C1, C, infCfg, List.take_length] using ht2

/-- `trackInfReadWrite1Algo` solves unbounded-address obstruction-free `Fin m`-valued consensus
for all `n ≥ 1, m ≥ 1`. -/
theorem trackInfReadWrite1Algo_solves (n m : ℕ) (hm : 1 ≤ m) :
    (trackInfReadWrite1Algo n m hm).SolvesOFConsensus :=
  ⟨trackInf_agreement hm, trackInf_validity hm, trackInf_obstructionFree hm⟩

/-- `trackInfReadTasAlgo` solves unbounded-address obstruction-free `Fin m`-valued consensus over
`{read, TAS}` for all `n ≥ 1, m ≥ 1`. -/
theorem trackInfReadTasAlgo_solves (n m : ℕ) (hm : 1 ≤ m) :
    (trackInfReadTasAlgo n m hm).SolvesOFConsensus :=
  readWrite1InfToTas_solves (trackInfReadWrite1Algo n m hm) (trackInfReadWrite1Algo_solves n m hm)

end UnboundedTrackConsensus

end PNP.EllenGS16UnboundedTasTheorem
