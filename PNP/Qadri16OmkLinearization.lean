/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Qadri16OmkImplCore

/-!
# Algorithm 3 Is a Bounded Wait-Free Linearizable `O_{m,k}` (Qadri 2016, Section 4.4)

Proves that Qadri's Algorithm 3 (`omkImplCore m k n V`) is a bounded wait-free linearizable
implementation of the Afek–Ellen–Gafni object `O_{m,k}` (`omkObjSpec m k V`):
- Ammar Qadri, *"m-Consensus Objects Are Pretty Powerful"*, OPODIS 2016, LIPIcs Vol. 70,
  Art. 27, Section 4.4 (`https://doi.org/10.4230/LIPIcs.OPODIS.2016.27`);
- Journal version in *Theoretical Computer Science* 826–827 (2020), pp. 2–11
  (`https://doi.org/10.1016/j.tcs.2018.02.004`).

## Contents

1. **Bounded wait-freedom (`Section 1`):** a generic stage-function criterion
   `boundedWaitFreeImpl_of_stage` and its instance `omkImplCore_boundedWaitFree`
   (every `suggest` call finishes within `3 * k * m + 4` of its own steps).
2. **Group reordering (`Section 2`):** `omkLead st g` is the filler of group `g` whose argument
   `cons[g]` decided (the paper's operation `S` at the end of Section 4.4), and `omkSlotSrc`
   moves it to the front of its group.
3. **Explicit linearization (`Section 3`):** `omkLinWitness` lists the fillers in reordered
   position order followed by the counter users in counter order; `omk_isLinearization`
   checks it against the Herlihy–Wing conditions, using one non-decreasing witness time per
   slot for real-time order.
4. **Main theorem and named facts (`Section 4`):** `omkImplCore_boundedWaitFreeLinImpl`, plus
   Lemma 14, Corollaries 15–16, and Observations 17–19 as statements about every execution.

Indices are `0`-based: the paper's `position[j]` is `position[j - 1]` here, and the paper's group
`g` is group `g - 1`.
-/

set_option autoImplicit false

namespace PNP.Qadri16OmkLinearization

open PNP.Ovens23SwapModelCore
open PNP.Qadri16AsyncObjectModelCore
open PNP.Qadri16TraceExtractionCore
open PNP.Qadri16OmkImplCore

/-! ## Section 1: Bounded Wait-Freedom -/

section StageBound

/-- **Stage criterion for bounded wait-freedom.** If every local state reachable inside an
invocation satisfies `P`, every non-returning step strictly increases a stage `σ`, and `σ < B`
on `P`, then every invocation finishes within `B` of its own steps. -/
theorem boundedWaitFreeImpl_of_stage {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec}
    {Target : ObjSpec} (I : ObjImpl n numBase baseObj Target) (validOp : Fin n → Target.Op → Prop)
    (P : I.State → Prop) (σ : I.State → ℕ) (B : ℕ)
    (hstart : ∀ p op, P (I.startOp p op))
    (hlocal : ∀ p s, P s → I.nextAct p s = none → I.result (I.stepLocal p s) = none →
      P (I.stepLocal p s) ∧ σ s < σ (I.stepLocal p s))
    (hobj : ∀ p s (o : Fin numBase) (bop : (baseObj o).Op) (resp : (baseObj o).Resp), P s →
      I.nextAct p s = some ⟨o, bop⟩ → I.result (I.stepObj p s o resp) = none →
      P (I.stepObj p s o resp) ∧ σ s < σ (I.stepObj p s o resp))
    (hbound : ∀ s, P s → σ s < B) :
    BoundedWaitFreeImpl I validOp := by
  refine ⟨B, fun sched hs p hact => ?_⟩
  have hmain : ∀ (sc : List (ImplAction n Target)) (st : ImplTraceState I),
      (∀ q inv, st.proc q = some inv → P inv.localSt ∧ st.activeSteps q ≤ σ inv.localSt) →
      ValidScheduleFrom I validOp st sc →
      ∀ q inv, (execTraceFrom I st sc).proc q = some inv →
        P inv.localSt ∧ (execTraceFrom I st sc).activeSteps q ≤ σ inv.localSt := by
    intro sc
    induction sc with
    | nil => intro st h _ q inv hq; exact h q inv hq
    | cons a rest ih =>
      intro st h hv q inv' hq
      apply ih (stepTrace I st a) _ hv.2 q inv' hq
      intro u invu hu
      cases a with
      | invoke q0 op0 =>
        have hp0n : st.proc q0 = none := hv.1.1
        rw [stepTrace_invoke_none I st q0 op0 hp0n] at hu ⊢
        by_cases huq : u = q0
        · subst huq
          simp only [Function.update_self, Option.some.injEq] at hu
          subst hu
          exact ⟨hstart u op0, by simp⟩
        · simp only [Function.update_of_ne huq] at hu ⊢
          exact h u invu hu
      | step q0 =>
        obtain ⟨inv0, hp0⟩ : ∃ inv0, st.proc q0 = some inv0 := Option.isSome_iff_exists.1 hv.1
        obtain ⟨hP0, hle0⟩ := h q0 inv0 hp0
        cases hact0 : I.nextAct q0 inv0.localSt with
        | none =>
          rw [stepTrace_step_none_act I st q0 inv0 hp0 hact0] at hu ⊢
          cases hret : I.result (I.stepLocal q0 inv0.localSt) with
          | some rv =>
            simp only [hret] at hu ⊢
            by_cases huq : u = q0
            · subst huq; simp only [Function.update_self, reduceCtorEq] at hu
            · simp only [Function.update_of_ne huq] at hu ⊢
              exact h u invu hu
          | none =>
            simp only [hret] at hu ⊢
            by_cases huq : u = q0
            · subst huq
              simp only [Function.update_self, Option.some.injEq] at hu ⊢
              subst hu
              obtain ⟨h1, h2⟩ := hlocal u _ hP0 hact0 hret
              exact ⟨h1, Nat.succ_le_of_lt (lt_of_le_of_lt hle0 h2)⟩
            · simp only [Function.update_of_ne huq] at hu ⊢
              exact h u invu hu
        | some act0 =>
          rcases act0 with ⟨o, bop⟩
          rw [stepTrace_step_some_act I st q0 inv0 hp0 o bop hact0] at hu ⊢
          cases hret : I.result (I.stepObj q0 inv0.localSt o ((baseObj o).spec (st.baseVal o) bop).2) with
          | some rv =>
            simp only [hret] at hu ⊢
            by_cases huq : u = q0
            · subst huq; simp only [Function.update_self, reduceCtorEq] at hu
            · simp only [Function.update_of_ne huq] at hu ⊢
              exact h u invu hu
          | none =>
            simp only [hret] at hu ⊢
            by_cases huq : u = q0
            · subst huq
              simp only [Function.update_self, Option.some.injEq] at hu ⊢
              subst hu
              obtain ⟨h1, h2⟩ := hobj u _ o bop _ hP0 hact0 hret
              exact ⟨h1, Nat.succ_le_of_lt (lt_of_le_of_lt hle0 h2)⟩
            · simp only [Function.update_of_ne huq] at hu ⊢
              exact h u invu hu
  cases hpr : (execTrace I sched).proc p with
  | none => rw [hpr] at hact; simp at hact
  | some inv =>
    obtain ⟨hP, hle⟩ := hmain sched (initTraceState I)
      (fun _ _ h => by simp [initTraceState] at h) hs p inv hpr
    exact lt_of_le_of_lt hle (hbound _ hP)

variable {m k n : ℕ} {V : Type}

/-- Stage of a local state of Algorithm 3: iteration `j` of the loop of line `s2` occupies stages
`3j .. 3j + 2`, and the remaining lines occupy stages `3km .. 3km + 3`. -/
def omkStage (m k n : ℕ) {V : Type} : OmkCoreState n V → ℕ
  | .scan j _ => 3 * j
  | .write j _ => 3 * j + 1
  | .comp j _ => 3 * j + 2
  | .prop _ _ => 3 * (k * m)
  | .fai _ => 3 * (k * m)
  | .qry _ => 3 * (k * m) + 1
  | .rd _ _ => 3 * (k * m) + 2
  | .sprop _ _ => 3 * (k * m) + 3
  | .done _ => 0

/-- Shape of the local states reachable inside a pending `suggest` call: loop states have
`j < k * m`, and no pending call is in state `done`. -/
def OmkStageOk (m k n : ℕ) {V : Type} : OmkCoreState n V → Prop
  | .scan j _ => j < k * m
  | .write j _ => j < k * m
  | .comp j _ => j < k * m
  | .done _ => False
  | _ => True

/-- Leaving iteration `j < k * m` of the loop reaches a well-shaped state of stage at least
`3j + 3`. -/
theorem omkNextIter_stage {j : ℕ} (v : V) (hj : j < k * m) :
    OmkStageOk m k n (omkNextIter m k n j v) ∧ 3 * j + 3 ≤ omkStage m k n (omkNextIter m k n j v) := by
  unfold omkNextIter
  split
  · rename_i h; exact ⟨h, by simp only [omkStage]; omega⟩
  · exact ⟨trivial, by simp only [omkStage]; omega⟩

/-- Every non-returning object step of Algorithm 3 keeps the shape and strictly increases the
stage. -/
theorem omk_stage_obj (p : Fin n) (s : OmkCoreState n V) (o : Fin (omkNumBase m k n))
    (bop : (omkBaseObj m k n V o).Op) (resp : (omkBaseObj m k n V o).Resp)
    (hs : OmkStageOk m k n s) (hna : (omkImplCore m k n V).nextAct p s = some ⟨o, bop⟩)
    (hres : (omkImplCore m k n V).result ((omkImplCore m k n V).stepObj p s o resp) = none) :
    OmkStageOk m k n ((omkImplCore m k n V).stepObj p s o resp) ∧
      omkStage m k n s < omkStage m k n ((omkImplCore m k n V).stepObj p s o resp) := by
  cases s with
  | scan j v =>
    simp only [OmkStageOk] at hs
    simp only [omkImplCore] at hres ⊢
    split
    · exact ⟨hs, by simp only [omkStage]; omega⟩
    · have h := omkNextIter_stage (n := n) v hs
      exact ⟨h.1, by simp only [omkStage] at h ⊢; omega⟩
  | write j v =>
    simp only [OmkStageOk] at hs
    simp only [omkImplCore]
    exact ⟨hs, by simp only [omkStage]; omega⟩
  | comp j v =>
    simp only [OmkStageOk] at hs
    simp only [omkImplCore] at hres ⊢
    split
    · exact ⟨trivial, by simp only [omkStage]; omega⟩
    · have h := omkNextIter_stage (n := n) v hs
      exact ⟨h.1, by simp only [omkStage] at h ⊢; omega⟩
  | prop j v => simp [omkImplCore] at hres
  | fai v =>
    simp only [omkImplCore] at hres ⊢
    split
    · exact ⟨trivial, by simp only [omkStage]; omega⟩
    · rename_i h; simp only [h, ↓reduceIte] at hres; cases hres
  | qry g =>
    simp only [omkImplCore] at hres ⊢
    cases hpos : omkReadPos resp with
    | compete b => simp [hpos] at hres
    | query w =>
      cases w with
      | none => simp [hpos] at hres
      | some i => exact ⟨trivial, by simp only [omkStage]; omega⟩
  | rd g i =>
    simp only [omkImplCore] at hres ⊢
    split
    · exact ⟨trivial, by simp only [omkStage]; omega⟩
    · rename_i h; simp only [h] at hres; cases hres
  | sprop g w => simp [omkImplCore] at hres
  | done r => exact hs.elim

/-- **Bounded wait-freedom of Algorithm 3:** every `suggest` call returns within
`3 * k * m + 4` of its own steps. -/
theorem omkImplCore_boundedWaitFree :
    BoundedWaitFreeImpl (omkImplCore m k n V) (fun _ _ => True) := by
  refine boundedWaitFreeImpl_of_stage _ _ (OmkStageOk m k n) (omkStage m k n) (3 * (k * m) + 4)
    ?_ ?_ ?_ ?_
  · intro p v
    simp only [omkImplCore]
    split
    · rename_i h; exact h
    · trivial
  · intro p s _ _ hres
    cases s <;> simp [omkImplCore] at hres
  · intro p s o bop resp hs hna hres
    exact omk_stage_obj p s o bop resp hs hna hres
  · intro s hs
    cases s <;> simp only [OmkStageOk, omkStage] at hs ⊢ <;> omega

end StageBound

/-! ## Section 2: Group Reordering -/

section GroupReorder

variable {m k n : ℕ} {V : Type}

/-- Every slot `s` lies in the block of its group `s / m`. -/
theorem omk_div_bounds {m : ℕ} (hm : 0 < m) (s : ℕ) : s / m * m ≤ s ∧ s < s / m * m + m := by
  have h1 := Nat.div_add_mod s m
  have h2 := Nat.mod_lt s hm
  rw [Nat.mul_comm] at h1
  constructor <;> omega

/-- A slot inside the block `[g * m, g * m + m)` belongs to group `g`. -/
theorem omk_div_eq {m : ℕ} (hm : 0 < m) {x g : ℕ} (h1 : g * m ≤ x) (h2 : x < g * m + m) :
    x / m = g := by
  apply Nat.le_antisymm
  · have : x / m < g + 1 := by
      rw [Nat.div_lt_iff_lt_mul hm, Nat.add_mul, Nat.one_mul]; exact h2
    omega
  · exact (Nat.le_div_iff_mul_le hm).2 h1

/-- Slots of a smaller group come first. -/
theorem omk_lt_of_div_lt {m : ℕ} (hm : 0 < m) {x y : ℕ} (h : x / m < y / m) : x < y := by
  have hx := omk_div_bounds hm x
  have hy := omk_div_bounds hm y
  have hle : (x / m + 1) * m ≤ y / m * m := Nat.mul_le_mul_right m h
  rw [Nat.add_mul, Nat.one_mul] at hle
  omega

/-- The `j`-th fill fills `position[j]` (Corollary 16). -/
theorem omk_fills_get_j {st : ImplTraceState (omkImplCore m k n V)} (hinv : OmkCoreInv st)
    {j : ℕ} (hj : j < (omkFills st).length) : ((omkFills st)[j]).j = j := by
  have h := congrArg (·[j]?) hinv.fills_idx
  simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_range hj,
    Option.map_some, Option.some.injEq] at h
  exact h

/-- A filler sits at the index of its position in the list of fills. -/
theorem omk_fills_get_eq {st : ImplTraceState (omkImplCore m k n V)} (hinv : OmkCoreInv st)
    {f : OmkFill n V} (hf : f ∈ omkFills st) (h : f.j < (omkFills st).length) :
    (omkFills st)[f.j] = f :=
  omk_fill_unique hinv (List.getElem_mem h) hf (omk_fills_get_j hinv h)

/-- Equal indices give equal list entries. -/
theorem omk_getElem_congr {α : Type} (l : List α) {a b : ℕ} (h : a = b) (ha : a < l.length) :
    l[a] = l[b]'(h ▸ ha) := by
  subst h; rfl

open Classical in
/-- Position of the **lead filler** of group `g`: when `cons[g]` has decided `d`, a filler of
group `g` with argument `d` that filled before any proposal reached `cons[g]` (it exists by
`dec_origin`); otherwise the first position `g * m` of the group. -/
noncomputable def omkLead (st : ImplTraceState (omkImplCore m k n V)) (g : ℕ) : ℕ :=
  if h : ∃ f ∈ omkFills st, f.j / m = g ∧ omkDecision st g = some f.v ∧
      ∀ x ∈ omkProps st g, f.t < x.t then (Classical.choose h).j
  else g * m

/-- When `cons[g]` has decided `d`, the lead filler of group `g` has argument `d` and filled
before every proposal to `cons[g]`. -/
theorem omkLead_spec {st : ImplTraceState (omkImplCore m k n V)} (hinv : OmkCoreInv st)
    {g : ℕ} {d : V} (hd : omkDecision st g = some d) :
    ∃ f ∈ omkFills st, f.j = omkLead st g ∧ f.j / m = g ∧ f.v = d ∧
      ∀ x ∈ omkProps st g, f.t < x.t := by
  obtain ⟨f, hf, hfg, hfv, hft⟩ := hinv.dec_origin g d hd
  have h : ∃ f ∈ omkFills st, f.j / m = g ∧ omkDecision st g = some f.v ∧
      ∀ x ∈ omkProps st g, f.t < x.t := ⟨f, hf, hfg, by rw [hd, hfv], hft⟩
  obtain ⟨hf', hg', hd', ht'⟩ := Classical.choose_spec h
  refine ⟨Classical.choose h, hf', ?_, hg', ?_, ht'⟩
  · unfold omkLead; simp only [h, ↓reduceDIte]
  · exact Option.some.inj (hd'.symm.trans hd)

/-- When `cons[g]` is undecided, the lead position is `g * m`. -/
theorem omkLead_none {st : ImplTraceState (omkImplCore m k n V)} {g : ℕ}
    (hd : omkDecision st g = none) : omkLead st g = g * m := by
  have h : ¬ ∃ f ∈ omkFills st, f.j / m = g ∧ omkDecision st g = some f.v ∧
      ∀ x ∈ omkProps st g, f.t < x.t := by
    rintro ⟨f, _, _, hd', _⟩; rw [hd] at hd'; cases hd'
  unfold omkLead; simp only [h, ↓reduceDIte]

/-- The lead position of group `g` belongs to group `g`. -/
theorem omkLead_div (hm : 0 < m) {st : ImplTraceState (omkImplCore m k n V)} (hinv : OmkCoreInv st)
    (g : ℕ) : omkLead st g / m = g := by
  cases hd : omkDecision st g with
  | none => rw [omkLead_none hd]; exact Nat.mul_div_cancel g hm
  | some d =>
    obtain ⟨f, _, hfj, hfg, _⟩ := omkLead_spec hinv hd
    rw [← hfj]; exact hfg

/-- The lead position of a group with at least one filled slot is filled. -/
theorem omkLead_lt {st : ImplTraceState (omkImplCore m k n V)} (hinv : OmkCoreInv st) {g : ℕ}
    (hg : g * m < (omkFills st).length) : omkLead st g < (omkFills st).length := by
  cases hd : omkDecision st g with
  | none => rw [omkLead_none hd]; exact hg
  | some d =>
    obtain ⟨f, hf, hfj, _⟩ := omkLead_spec hinv hd
    rw [← hfj]; exact omk_fill_j_lt hinv hf

/-- The lead position of group `g` lies in the block `[g * m, g * m + m)`. -/
theorem omkLead_bounds (hm : 0 < m) {st : ImplTraceState (omkImplCore m k n V)}
    (hinv : OmkCoreInv st) (g : ℕ) : g * m ≤ omkLead st g ∧ omkLead st g < g * m + m := by
  have h := omk_div_bounds hm (omkLead st g)
  rw [omkLead_div hm hinv g] at h
  exact h

/-- **Group reorder (end of Section 4.4).** Position filled by the operation linearized at slot `s`:
the first slot `g * m` of group `g` takes the lead filler, the slots up to the lead position take
the fillers one position earlier, and the later slots keep their own filler. -/
noncomputable def omkSlotSrc (st : ImplTraceState (omkImplCore m k n V)) (s : ℕ) : ℕ :=
  if s = s / m * m then omkLead st (s / m)
  else if s ≤ omkLead st (s / m) then s - 1 else s

/-- Case analysis of `omkSlotSrc` together with the block bounds of slot `s` and of its lead. -/
theorem omkSlotSrc_spec (hm : 0 < m) {st : ImplTraceState (omkImplCore m k n V)}
    (hinv : OmkCoreInv st) (s : ℕ) :
    s / m * m ≤ s ∧ s < s / m * m + m ∧ s / m * m ≤ omkLead st (s / m) ∧
      omkLead st (s / m) < s / m * m + m ∧
      ((s = s / m * m ∧ omkSlotSrc st s = omkLead st (s / m)) ∨
        (s / m * m < s ∧ s ≤ omkLead st (s / m) ∧ omkSlotSrc st s = s - 1) ∨
        (omkLead st (s / m) < s ∧ omkSlotSrc st s = s)) := by
  obtain ⟨h1, h2⟩ := omk_div_bounds hm s
  obtain ⟨h3, h4⟩ := omkLead_bounds hm hinv (s / m)
  refine ⟨h1, h2, h3, h4, ?_⟩
  unfold omkSlotSrc
  split_ifs with ha hb
  · exact Or.inl ⟨ha, rfl⟩
  · exact Or.inr (Or.inl ⟨by omega, hb, rfl⟩)
  · exact Or.inr (Or.inr ⟨by omega, rfl⟩)

/-- Reordering stays inside the group. -/
theorem omkSlotSrc_div (hm : 0 < m) {st : ImplTraceState (omkImplCore m k n V)}
    (hinv : OmkCoreInv st) (s : ℕ) : omkSlotSrc st s / m = s / m := by
  obtain ⟨h1, h2, h3, h4, hc⟩ := omkSlotSrc_spec hm hinv s
  apply omk_div_eq hm <;>
    rcases hc with ⟨_, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ <;> rw [he] <;> omega

/-- Reordering maps filled slots to filled positions. -/
theorem omkSlotSrc_lt (hm : 0 < m) {st : ImplTraceState (omkImplCore m k n V)}
    (hinv : OmkCoreInv st) {s : ℕ} (hs : s < (omkFills st).length) :
    omkSlotSrc st s < (omkFills st).length := by
  obtain ⟨h1, _, _, _, hc⟩ := omkSlotSrc_spec hm hinv s
  have hl := omkLead_lt hinv (g := s / m) (by omega)
  rcases hc with ⟨_, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ <;> rw [he] <;> omega

/-- Reordering is injective. -/
theorem omkSlotSrc_inj (hm : 0 < m) {st : ImplTraceState (omkImplCore m k n V)}
    (hinv : OmkCoreInv st) {s s' : ℕ} (h : omkSlotSrc st s = omkSlotSrc st s') : s = s' := by
  have hg : s / m = s' / m := by
    rw [← omkSlotSrc_div hm hinv s, ← omkSlotSrc_div hm hinv s', h]
  obtain ⟨a1, a2, a3, a4, hc⟩ := omkSlotSrc_spec hm hinv s
  obtain ⟨b1, b2, b3, b4, hc'⟩ := omkSlotSrc_spec hm hinv s'
  rw [hg] at a1 a2 a3 a4 hc
  rcases hc with ⟨_, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ <;>
    rcases hc' with ⟨_, he'⟩ | ⟨_, _, he'⟩ | ⟨_, he'⟩ <;> omega

/-- Reordering hits every filled position. -/
theorem omkSlotSrc_surj (hm : 0 < m) {st : ImplTraceState (omkImplCore m k n V)}
    (hinv : OmkCoreInv st) {j : ℕ} (hj : j < (omkFills st).length) :
    ∃ s < (omkFills st).length, omkSlotSrc st s = j := by
  have hd := omk_div_bounds hm j
  have hb := omkLead_bounds hm hinv (j / m)
  have hl := omkLead_lt hinv (g := j / m) (by omega)
  rcases Nat.lt_trichotomy j (omkLead st (j / m)) with hlt | heq | hgt
  · refine ⟨j + 1, by omega, ?_⟩
    have hg : (j + 1) / m = j / m := omk_div_eq hm (by omega) (by omega)
    obtain ⟨_, _, _, _, hc⟩ := omkSlotSrc_spec hm hinv (j + 1)
    rw [hg] at hc
    rcases hc with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega
  · refine ⟨j / m * m, by omega, ?_⟩
    have hg : j / m * m / m = j / m := Nat.mul_div_cancel _ hm
    obtain ⟨_, _, _, _, hc⟩ := omkSlotSrc_spec hm hinv (j / m * m)
    rw [hg] at hc
    rcases hc with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega
  · refine ⟨j, hj, ?_⟩
    obtain ⟨_, _, _, _, hc⟩ := omkSlotSrc_spec hm hinv j
    rcases hc with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega

/-- Witness position of slot `s`: the larger of `s` and the lead position of its group. Its
fill time is the real-time witness of the slot. -/
theorem omk_maxLead_mono (hm : 0 < m) {st : ImplTraceState (omkImplCore m k n V)}
    (hinv : OmkCoreInv st) {i j : ℕ} (hij : i ≤ j) :
    max i (omkLead st (i / m)) ≤ max j (omkLead st (j / m)) := by
  rcases Nat.lt_or_ge (i / m) (j / m) with hlt | hge
  · have hb := omkLead_bounds hm hinv (i / m)
    have hy := omk_div_bounds hm j
    have hle : (i / m + 1) * m ≤ j / m * m := Nat.mul_le_mul_right m hlt
    rw [Nat.add_mul, Nat.one_mul] at hle
    omega
  · have heq : i / m = j / m := Nat.le_antisymm (Nat.div_le_div_right hij) hge
    rw [heq]; omega

end GroupReorder

/-! ## Section 3: Explicit Linearization -/

section Linearization

variable {m k n : ℕ} {V : Type}

/-- Entries extracted from a `TraceInv` log are strictly increasing in time. -/
theorem omk_filterMap_time_lt {β : Type} {st : ImplTraceState (omkImplCore m k n V)}
    (htr : TraceInv (fun (_ : Fin n) (_ : V) => True) st) (E : StepLog (omkImplCore m k n V) → Option β)
    (T : β → ℕ) (hE : ∀ e b, E e = some b → T b = e.stepIdx) :
    (st.log.filterMap E).Pairwise (fun a b => T a < T b) := by
  rw [List.pairwise_filterMap]
  have hlog : st.log.Pairwise (fun a b => a.stepIdx < b.stepIdx) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [(htr.log_indices i hi).1, (htr.log_indices j hj).1]
    exact hij
  exact hlog.imp (fun h b hb b' hb' => by rw [hE _ _ hb, hE _ _ hb']; exact h)

/-- Fill times increase with the filled position (Corollary 16). -/
theorem omk_fills_t_lt {st : ImplTraceState (omkImplCore m k n V)} (hinv : OmkCoreInv st)
    {i j : ℕ} (hij : i < j) (hj : j < (omkFills st).length) :
    ((omkFills st)[i]).t < ((omkFills st)[j]).t :=
  List.pairwise_iff_getElem.1
    (omk_filterMap_time_lt hinv.trace omkFillOf OmkFill.t (fun _ _ h => omkFillOf_t h))
    i j (by have : (omkFills st).length = (st.log.filterMap omkFillOf).length := rfl; omega) hj hij

/-- Fill times are non-decreasing in the filled position. -/
theorem omk_fills_t_le {st : ImplTraceState (omkImplCore m k n V)} (hinv : OmkCoreInv st)
    {i j : ℕ} (hij : i ≤ j) (hj : j < (omkFills st).length) :
    ((omkFills st)[i]'(by omega)).t ≤ ((omkFills st)[j]).t := by
  rcases Nat.lt_or_ge i j with hlt | hge
  · exact Nat.le_of_lt (omk_fills_t_lt hinv hlt hj)
  · have : i = j := by omega
    subst this; exact Nat.le_refl _

/-- Counter step times increase along the list of counter steps (Observation 17). -/
theorem omk_fais_t_lt {st : ImplTraceState (omkImplCore m k n V)} (hinv : OmkCoreInv st)
    {i j : ℕ} (hij : i < j) (hj : j < (omkFais st).length) :
    ((omkFais st)[i]).t < ((omkFais st)[j]).t :=
  List.pairwise_iff_getElem.1
    (omk_filterMap_time_lt hinv.trace omkFaiOf OmkFai.t (fun _ _ h => omkFaiOf_t h))
    i j (by have : (omkFais st).length = (st.log.filterMap omkFaiOf).length := rfl; omega) hj hij

/-- A logged object step lies inside the interval of its invocation. -/
theorem omk_log_objStep_bound {st : ImplTraceState (omkImplCore m k n V)}
    (htr : TraceInv (fun (_ : Fin n) (_ : V) => True) st) {e : StepLog (omkImplCore m k n V)}
    (he : e ∈ st.log) {t opId : ℕ}
    (hshape : ∃ p o bop bresp s1 s2 ret, e = StepLog.objStep t opId p o bop bresp s1 s2 ret) :
    ∀ rec ∈ st.records, rec.opId = opId → rec.startTime < t ∧ t ≤ rec.endTime st.stepIdx := by
  obtain ⟨p, o, bop, bresp, s1, s2, ret, rfl⟩ := hshape
  obtain ⟨_, rec', hrec', h1, _, h3, h4, _⟩ := htr.log_records _ he
  intro rec hrec hid
  have := List.inj_on_of_nodup_map htr.records_nodup hrec hrec' (hid.trans h1.symm)
  subst this; exact ⟨h3, h4⟩

/-- A fill is extracted from an object step of the filler. -/
theorem omkFillOf_shape {e : StepLog (omkImplCore m k n V)} {f : OmkFill n V}
    (h : omkFillOf e = some f) :
    ∃ p o bop bresp s1 s2 ret, e = StepLog.objStep f.t f.opId p o bop bresp s1 s2 ret := by
  unfold omkFillOf at h; split at h
  · cases h; exact ⟨_, _, _, _, _, _, _, rfl⟩
  · cases h

/-- A counter step is extracted from an object step of the counter user. -/
theorem omkFaiOf_shape {e : StepLog (omkImplCore m k n V)} {a : OmkFai n V}
    (h : omkFaiOf e = some a) :
    ∃ p o bop bresp s1 s2 ret, e = StepLog.objStep a.t a.opId p o bop bresp s1 s2 ret := by
  unfold omkFaiOf at h; split at h
  · cases h; exact ⟨_, _, _, _, _, _, _, rfl⟩
  · cases h

/-- A fill lies inside the interval of the filler's invocation. -/
theorem omk_fill_bound {st : ImplTraceState (omkImplCore m k n V)} (hinv : OmkCoreInv st)
    {f : OmkFill n V} (hf : f ∈ omkFills st) :
    ∀ rec ∈ st.records, rec.opId = f.opId → rec.startTime < f.t ∧ f.t ≤ rec.endTime st.stepIdx := by
  obtain ⟨e, he, hfe⟩ := List.mem_filterMap.1 hf
  exact omk_log_objStep_bound hinv.trace he (omkFillOf_shape hfe)

/-- A counter step lies inside the interval of its invocation. -/
theorem omk_fai_bound {st : ImplTraceState (omkImplCore m k n V)} (hinv : OmkCoreInv st)
    {a : OmkFai n V} (ha : a ∈ omkFais st) :
    ∀ rec ∈ st.records, rec.opId = a.opId → rec.startTime < a.t ∧ a.t ≤ rec.endTime st.stepIdx := by
  obtain ⟨e, he, hae⟩ := List.mem_filterMap.1 ha
  exact omk_log_objStep_bound hinv.trace he (omkFaiOf_shape hae)

/-- No invocation is both a filler and a counter user. -/
theorem omk_fill_fai_ne {st : ImplTraceState (omkImplCore m k n V)} (hinv : OmkCoreInv st)
    {f : OmkFill n V} {a : OmkFai n V} (hf : f ∈ omkFills st) (ha : a ∈ omkFais st) :
    f.opId ≠ a.opId :=
  (List.nodup_append.1 hinv.ids_nodup).2.2 _ (List.mem_map_of_mem hf) _ (List.mem_map_of_mem ha)

/-- Fillers are determined by their invocation. -/
theorem omk_fill_eq_of_opId {st : ImplTraceState (omkImplCore m k n V)} (hinv : OmkCoreInv st)
    {f f' : OmkFill n V} (hf : f ∈ omkFills st) (hf' : f' ∈ omkFills st) (h : f.opId = f'.opId) :
    f = f' :=
  List.inj_on_of_nodup_map (List.nodup_append.1 hinv.ids_nodup).1 hf hf' h

/-- Counter users are determined by their invocation. -/
theorem omk_fai_eq_of_opId {st : ImplTraceState (omkImplCore m k n V)} (hinv : OmkCoreInv st)
    {a a' : OmkFai n V} (ha : a ∈ omkFais st) (ha' : a' ∈ omkFais st) (h : a.opId = a'.opId) :
    a = a' :=
  List.inj_on_of_nodup_map (List.nodup_append.1 hinv.ids_nodup).2.1 ha ha' h

/-- Value `a_g` recorded for group `g` in the linearization: the argument of its lead filler. -/
noncomputable def omkGroupFirst (st : ImplTraceState (omkImplCore m k n V)) (g : ℕ) : Option V :=
  ((omkFills st)[omkLead st g]?).map OmkFill.v

/-- `a_g` is the argument of the filler at the lead position. -/
theorem omkGroupFirst_eq {st : ImplTraceState (omkImplCore m k n V)} {g : ℕ}
    (h : omkLead st g < (omkFills st).length) :
    omkGroupFirst st g = some ((omkFills st)[omkLead st g]).v := by
  unfold omkGroupFirst; rw [List.getElem?_eq_getElem h]; rfl

/-- **Observation 18 in the linearization:** a decided `cons[g]` decided `a_g`. -/
theorem omkGroupFirst_of_dec {st : ImplTraceState (omkImplCore m k n V)} (hinv : OmkCoreInv st)
    {g : ℕ} {d : V} (hd : omkDecision st g = some d) : omkGroupFirst st g = some d := by
  obtain ⟨f, hf, hfj, _, hfv, _⟩ := omkLead_spec hinv hd
  have hlt := omk_fill_j_lt hinv hf
  have hlt' : omkLead st g < (omkFills st).length := hfj ▸ hlt
  rw [omkGroupFirst_eq hlt', ← omk_getElem_congr _ hfj hlt, omk_fills_get_eq hinv hf hlt, hfv]

/-- Group values of the sequential `O_{m,k}` state after `s` linearized operations. -/
noncomputable def omkGv (st : ImplTraceState (omkImplCore m k n V)) (s : ℕ) : Fin k → Option V :=
  fun g => if g.val * m < s then omkGroupFirst st g.val else none

/-- Linearized entry of a counter user: the suffix operation of group `k - 1 - x` when it received
`x < k`, and `⊥` otherwise. -/
noncomputable def omkFaiEntry (st : ImplTraceState (omkImplCore m k n V)) (a : OmkFai n V) :
    LinEntry (omkObjSpec m k V) :=
  ⟨a.opId, a.v, if a.x < k then omkGroupFirst st (k - 1 - a.x) else none⟩

/-- **Explicit linearization of an execution of Algorithm 3:** the fillers in reordered position
order (slot `s` holds the filler of `position[omkSlotSrc st s]` and returns `a_{s / m}`),
followed by the counter users in counter order. -/
noncomputable def omkLinWitness (hm : 0 < m) {st : ImplTraceState (omkImplCore m k n V)}
    (hinv : OmkCoreInv st) : List (LinEntry (omkObjSpec m k V)) :=
  List.ofFn (fun s : Fin (omkFills st).length =>
    let f := (omkFills st)[omkSlotSrc st s.val]'(omkSlotSrc_lt hm hinv s.isLt)
    (⟨f.opId, f.v, omkGroupFirst st (s.val / m)⟩ : LinEntry (omkObjSpec m k V))) ++
  (omkFais st).map (omkFaiEntry st)

/-- Length of the explicit linearization. -/
theorem omkLinWitness_length (hm : 0 < m) {st : ImplTraceState (omkImplCore m k n V)}
    (hinv : OmkCoreInv st) :
    (omkLinWitness hm hinv).length = (omkFills st).length + (omkFais st).length := by
  simp [omkLinWitness]

/-- Slots below the number of fills hold reordered fillers. -/
theorem omkLinWitness_fill (hm : 0 < m) {st : ImplTraceState (omkImplCore m k n V)}
    (hinv : OmkCoreInv st) {i : ℕ} (hi : i < (omkFills st).length) :
    (omkLinWitness hm hinv)[i]? =
      some ⟨((omkFills st)[omkSlotSrc st i]'(omkSlotSrc_lt hm hinv hi)).opId,
        ((omkFills st)[omkSlotSrc st i]'(omkSlotSrc_lt hm hinv hi)).v, omkGroupFirst st (i / m)⟩ := by
  unfold omkLinWitness
  rw [List.getElem?_append_left (by simpa using hi), List.getElem?_ofFn]
  simp only [hi, ↓reduceDIte]

/-- Later slots hold counter users in counter order. -/
theorem omkLinWitness_fai (hm : 0 < m) {st : ImplTraceState (omkImplCore m k n V)}
    (hinv : OmkCoreInv st) {i : ℕ} (hi : (omkFills st).length ≤ i) :
    (omkLinWitness hm hinv)[i]? = ((omkFais st)[i - (omkFills st).length]?).map (omkFaiEntry st) := by
  unfold omkLinWitness
  rw [List.getElem?_append_right (by simpa using hi), List.getElem?_map, List.length_ofFn]

/-- Reading an entry through `getElem?`. -/
theorem omk_getElem_of_getElem? {α : Type} {l : List α} {i : ℕ} {e : α} (h : l[i]? = some e)
    (hi : i < l.length) : l[i] = e := by
  rw [List.getElem?_eq_getElem hi] at h; exact Option.some.inj h

/-- A sequential history is valid when a state function `σ` steps along it. -/
theorem omk_validSeq_of_states {S : ObjSpec} (L : List (LinEntry S)) (σ : ℕ → S.Dom)
    (h : ∀ i (hi : i < L.length), S.spec (σ i) L[i].op = (σ (i + 1), L[i].resp)) :
    ValidSeqHistory S (σ 0) L := by
  induction L generalizing σ with
  | nil => trivial
  | cons e rest ih =>
    have h0 := h 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    refine ⟨by rw [h0], ?_⟩
    simp only [h0]
    refine ih (fun i => σ (i + 1)) (fun i hi => ?_)
    have h1 := h (i + 1) (by simp only [List.length_cons]; omega)
    simp only [List.getElem_cons_succ] at h1
    exact h1

/-- Once every group has started, the sequential group values are the `a_g`. -/
theorem omkGv_full (hm : 0 < m) {st : ImplTraceState (omkImplCore m k n V)} {i : ℕ}
    (hi : k * m ≤ i) (g : Fin k) : omkGv st i g = omkGroupFirst st g.val := by
  have hle : (g.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m g.isLt
  rw [Nat.add_mul, Nat.one_mul] at hle
  unfold omkGv; simp only [show g.val * m < i by omega, ↓reduceIte]

/-- Return condition of a completed filler: it returned the decision of its group's
`cons[f.j / m]`, at the step of its proposal. -/
theorem omk_fill_ret {st : ImplTraceState (omkImplCore m k n V)} (hinv : OmkCoreInv st)
    {f : OmkFill n V} (hf : f ∈ omkFills st) {rec : OpRecord n (omkObjSpec m k V)}
    (hrec : rec ∈ st.records) (hid : rec.opId = f.opId) {tEnd : ℕ} {r : Option V}
    (hret : rec.retInfo = some (tEnd, r)) :
    ∃ x ∈ omkProps st (f.j / m), x.t = tEnd ∧ ∃ d, omkDecision st (f.j / m) = some d ∧ r = some d := by
  rcases hinv.rec_ret rec hrec tEnd r hret with ⟨f', hf', h1, x, hx, _, h3, h4⟩ | ⟨a, ha, h1, _⟩ |
      ⟨a, ha, h1, _⟩
  · have : f' = f := omk_fill_eq_of_opId hinv hf' hf (h1.trans hid)
    subst this
    obtain ⟨d, hd, hxr⟩ := hinv.props_resp _ x hx
    exact ⟨x, hx, h3, d, hd, h4.trans hxr⟩
  · exact absurd (h1.trans hid).symm (omk_fill_fai_ne hinv hf ha)
  · exact absurd (h1.trans hid).symm (omk_fill_fai_ne hinv hf ha)

/-- Return condition of a completed counter user: `⊥` when it received `x ≥ k`, and otherwise
the decision of `cons[k - 1 - x]`. -/
theorem omk_fai_ret {st : ImplTraceState (omkImplCore m k n V)} (hinv : OmkCoreInv st)
    {a : OmkFai n V} (ha : a ∈ omkFais st) {rec : OpRecord n (omkObjSpec m k V)}
    (hrec : rec ∈ st.records) (hid : rec.opId = a.opId) {tEnd : ℕ} {r : Option V}
    (hret : rec.retInfo = some (tEnd, r)) :
    (k ≤ a.x ∧ r = none) ∨ (a.x < k ∧ ∃ d, omkDecision st (k - 1 - a.x) = some d ∧ r = some d) := by
  rcases hinv.rec_ret rec hrec tEnd r hret with ⟨f, hf, h1, _⟩ | ⟨a', ha', h1, hx, _, hr⟩ |
      ⟨a', ha', h1, hx, x, hxm, _, _, hr⟩
  · exact absurd (h1.trans hid) (omk_fill_fai_ne hinv hf ha)
  · have : a' = a := omk_fai_eq_of_opId hinv ha' ha (h1.trans hid)
    subst this
    exact Or.inl ⟨hx, hr⟩
  · have : a' = a := omk_fai_eq_of_opId hinv ha' ha (h1.trans hid)
    subst this
    obtain ⟨d, hd, hxr⟩ := hinv.props_resp _ x hxm
    exact Or.inr ⟨hx, d, hd, hr.trans hxr⟩

/-- Sequential step of a prefix slot `i`: the first slot of a group records the lead filler's
argument `a_g`, and every other slot returns `a_g`. -/
theorem omk_spec_fill (hm : 0 < m) (hk : 0 < k) {st : ImplTraceState (omkImplCore m k n V)}
    (hinv : OmkCoreInv st) {i : ℕ} (hi : i < (omkFills st).length) :
    (omkObjSpec m k V).spec ⟨i, omkGv st i⟩
        ((omkFills st)[omkSlotSrc st i]'(omkSlotSrc_lt hm hinv hi)).v =
      (⟨i + 1, omkGv st (i + 1)⟩, omkGroupFirst st (i / m)) := by
  have hc : i < k * m := lt_of_lt_of_le hi hinv.fills_le
  obtain ⟨h1, _, _, _, hcase⟩ := omkSlotSrc_spec hm hinv i
  have hl : omkLead st (i / m) < (omkFills st).length := omkLead_lt hinv (by omega)
  have hdm := Nat.div_add_mod i m
  rw [Nat.mul_comm] at hdm
  simp only [omkObjSpec, hm, hk, and_self, ↓reduceDIte, hc]
  by_cases hmod : i % m = 0
  · simp only [hmod, ↓reduceIte]
    have hsrc : omkSlotSrc st i = omkLead st (i / m) := by
      rcases hcase with ⟨_, he⟩ | ⟨_, _, _⟩ | ⟨_, _⟩
      · exact he
      · omega
      · omega
    rw [omk_getElem_congr _ hsrc (omkSlotSrc_lt hm hinv hi), ← omkGroupFirst_eq hl]
    simp only [Prod.mk.injEq, OmkState.mk.injEq, true_and, and_true]
    funext g
    simp only [Function.update_apply, omkGv]
    by_cases hg : g.val = i / m
    · have hge : g = ⟨i / m, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hc)⟩ := Fin.ext hg
      simp only [hge, ↓reduceIte]
      simp [show i / m * m < i + 1 by omega]
    · have hgne : ¬ g = ⟨i / m, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hc)⟩ :=
        fun h => hg (congrArg Fin.val h)
      have hne : g.val * m ≠ i := fun h => hg (by rw [← h, Nat.mul_div_cancel _ hm])
      simp only [hgne, ↓reduceIte]
      split_ifs <;> first | rfl | omega
  · simp only [hmod, ↓reduceIte]
    have hlt : i / m * m < i := lt_of_le_of_ne h1 (fun h => hmod (by rw [← h]; exact Nat.mul_mod_left _ _))
    simp only [Prod.mk.injEq, OmkState.mk.injEq, true_and]
    refine ⟨?_, ?_⟩
    · funext g
      have hne : g.val * m ≠ i := fun h => hmod (by rw [← h]; exact Nat.mul_mod_left _ _)
      unfold omkGv
      split_ifs <;> first | rfl | omega
    · simp only [omkGv, hlt, ↓reduceIte]

/-- Sequential step of a suffix slot `i ≥ k * m`: it returns `a_{k - 2 - (i - k m)}` while
`i < k m + k - 1`, and `⊥` afterwards. -/
theorem omk_spec_fai (hm : 0 < m) (hk : 0 < k) {st : ImplTraceState (omkImplCore m k n V)}
    (hinv : OmkCoreInv st) {i : ℕ} (hi : (omkFills st).length ≤ i)
    (hiA : i - (omkFills st).length < (omkFais st).length) :
    (omkObjSpec m k V).spec ⟨i, omkGv st i⟩ (omkFaiEntry st ((omkFais st)[i - (omkFills st).length])).op =
      (⟨i + 1, omkGv st (i + 1)⟩, (omkFaiEntry st ((omkFais st)[i - (omkFills st).length])).resp) := by
  have hF : (omkFills st).length = k * m :=
    hinv.fai_full (List.ne_nil_of_length_pos (by omega))
  have hx := hinv.fai_x (i - (omkFills st).length) _ (List.getElem?_eq_getElem hiA)
  have hc : ¬ i < k * m := by omega
  have hgv : omkGv st (i + 1) = omkGv st i :=
    funext fun g => by rw [omkGv_full hm (by omega), omkGv_full hm (by omega)]
  simp only [omkObjSpec, hm, hk, and_self, ↓reduceDIte, hc, omkFaiEntry, hgv]
  by_cases hs : i < k * m + (k - 1)
  · have hxk : ((omkFais st)[i - (omkFills st).length]).x < k := by rw [hx]; omega
    have hidx : k - 1 - ((omkFais st)[i - (omkFills st).length]).x = k - 2 - (i - k * m) := by
      rw [hx]; omega
    simp only [hs, ↓reduceDIte, hxk, ↓reduceIte, hidx]
    rw [omkGv_full hm (by omega)]
  · have hxk : ¬ ((omkFais st)[i - (omkFills st).length]).x < k := by rw [hx]; omega
    simp only [hs, ↓reduceDIte, hxk, ↓reduceIte]

/-- Real-time witness of slot `i`: the fill time of position `max i (omkLead st (i / m))` for a
prefix slot, and the counter step time for a suffix slot. -/
noncomputable def omkWitTime (st : ImplTraceState (omkImplCore m k n V)) (i : ℕ) : ℕ :=
  if i < (omkFills st).length then
    (((omkFills st)[max i (omkLead st (i / m))]?).map OmkFill.t).getD 0
  else (((omkFais st)[i - (omkFills st).length]?).map OmkFai.t).getD 0

/-- Witness time of a prefix slot. -/
theorem omkWitTime_fill {st : ImplTraceState (omkImplCore m k n V)} {i j : ℕ}
    (hi : i < (omkFills st).length) (hj : j < (omkFills st).length)
    (h : max i (omkLead st (i / m)) = j) : omkWitTime st i = ((omkFills st)[j]).t := by
  unfold omkWitTime
  simp only [hi, ↓reduceIte, h, List.getElem?_eq_getElem hj]
  rfl

/-- Witness time of a suffix slot. -/
theorem omkWitTime_fai {st : ImplTraceState (omkImplCore m k n V)} {i : ℕ}
    (hi : (omkFills st).length ≤ i) (hiA : i - (omkFills st).length < (omkFais st).length) :
    omkWitTime st i = ((omkFais st)[i - (omkFills st).length]).t := by
  unfold omkWitTime
  simp only [show ¬ i < (omkFills st).length by omega, ↓reduceIte, List.getElem?_eq_getElem hiA]
  rfl

/-- Real-time order from a non-decreasing witness time that lies inside every interval. -/
theorem omk_realTime_of_witness {n : ℕ} {T : ObjSpec} (totalLen : ℕ) (recs : List (OpRecord n T))
    (L : List (LinEntry T)) (a : ℕ → ℕ)
    (hmono : ∀ i j, i < j → j < L.length → a i ≤ a j)
    (hb : ∀ i (hi : i < L.length), ∀ rec ∈ recs, rec.opId = L[i].opId →
      rec.startTime ≤ a i ∧ a i ≤ rec.endTime totalLen) :
    ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j →
      ∀ recI ∈ recs, ∀ recJ ∈ recs,
        recI.opId = L[i].opId → recJ.opId = L[j].opId → recI.startTime ≤ recJ.endTime totalLen := by
  intro i j hi hj hij recI hI recJ hJ hidI hidJ
  have h1 := hb i hi recI hI hidI
  have h2 := hb j hj recJ hJ hidJ
  have h3 := hmono i j hij hj
  omega

/-- The witness time is non-decreasing along the explicit linearization. -/
theorem omkWitTime_mono (hm : 0 < m) {st : ImplTraceState (omkImplCore m k n V)}
    (hinv : OmkCoreInv st) {i j : ℕ} (hij : i < j)
    (hj : j < (omkFills st).length + (omkFais st).length) : omkWitTime st i ≤ omkWitTime st j := by
  have hmax : ∀ s, s < (omkFills st).length → max s (omkLead st (s / m)) < (omkFills st).length := by
    intro s hs
    have h := omk_div_bounds hm s
    have hl := omkLead_lt hinv (g := s / m) (by omega)
    omega
  rcases Nat.lt_or_ge j (omkFills st).length with hjF | hjF
  · have hiF : i < (omkFills st).length := by omega
    rw [omkWitTime_fill hiF (hmax i hiF) rfl, omkWitTime_fill hjF (hmax j hjF) rfl]
    exact omk_fills_t_le hinv (omk_maxLead_mono hm hinv (Nat.le_of_lt hij)) (hmax j hjF)
  · have hjA : j - (omkFills st).length < (omkFais st).length := by omega
    rw [omkWitTime_fai hjF hjA]
    rcases Nat.lt_or_ge i (omkFills st).length with hiF | hiF
    · rw [omkWitTime_fill hiF (hmax i hiF) rfl]
      exact Nat.le_of_lt (hinv.fai_after _ (List.getElem_mem _) _ (List.getElem_mem _))
    · rw [omkWitTime_fai hiF (by omega)]
      rcases Nat.lt_or_ge (i - (omkFills st).length) (j - (omkFills st).length) with hlt | hge
      · exact Nat.le_of_lt (omk_fais_t_lt hinv hlt hjA)
      · have : i - (omkFills st).length = j - (omkFills st).length := by omega
        simp only [this, Nat.le_refl]

/-- **Group-reorder interval lemma.** Every slot's operation is active at the slot's witness time:
for a filler moved one slot later inside its group, this holds because a completed earlier filler
returned only after its proposal, which followed the lead filler's fill (`dec_origin`). -/
theorem omkWitTime_bound (hm : 0 < m) {st : ImplTraceState (omkImplCore m k n V)}
    (hinv : OmkCoreInv st) {i : ℕ} (hi : i < (omkLinWitness hm hinv).length)
    (rec : OpRecord n (omkObjSpec m k V)) (hrec : rec ∈ st.records)
    (hid : rec.opId = ((omkLinWitness hm hinv)[i]).opId) :
    rec.startTime ≤ omkWitTime st i ∧ omkWitTime st i ≤ rec.endTime st.stepIdx := by
  have hlen := omkLinWitness_length hm hinv
  rcases Nat.lt_or_ge i (omkFills st).length with hiF | hiF
  · have hsrc := omkSlotSrc_lt hm hinv hiF
    rw [omk_getElem_of_getElem? (omkLinWitness_fill hm hinv hiF) hi] at hid
    have hfm := List.getElem_mem hsrc
    have hb := omk_fill_bound hinv hfm rec hrec hid
    obtain ⟨h1, h2, h3, h4, hcase⟩ := omkSlotSrc_spec hm hinv i
    have hl : omkLead st (i / m) < (omkFills st).length := omkLead_lt hinv (by omega)
    rcases hcase with ⟨h0, he⟩ | ⟨h0, h5, he⟩ | ⟨h0, he⟩
    · rw [omkWitTime_fill hiF hsrc (by omega), omk_getElem_congr _ he hsrc]
      rw [omk_getElem_congr _ he hsrc] at hb
      exact ⟨Nat.le_of_lt hb.1, hb.2⟩
    · rw [omkWitTime_fill hiF hl (by omega)]
      rw [omk_getElem_congr _ he hsrc] at hb hid hfm
      have hlt := omk_fills_t_lt hinv (show i - 1 < omkLead st (i / m) by omega) hl
      refine ⟨by omega, ?_⟩
      cases hret : rec.retInfo with
      | none =>
        simp only [OpRecord.endTime, hret]
        exact Nat.le_of_lt (omk_fill_t_lt hinv (List.getElem_mem hl))
      | some tr =>
        obtain ⟨tEnd, r⟩ := tr
        simp only [OpRecord.endTime, hret]
        obtain ⟨x, hx, hxt, d, hd, _⟩ := omk_fill_ret hinv hfm hrec hid hret
        have hg : ((omkFills st)[i - 1]'(by omega)).j / m = i / m := by
          rw [omk_fills_get_j hinv (by omega)]
          exact omk_div_eq hm (by omega) (by omega)
        rw [hg] at hx hd
        obtain ⟨f0, hf0, hf0j, _, _, hf0t⟩ := omkLead_spec hinv hd
        have hf0lt := omk_fill_j_lt hinv hf0
        rw [← omk_getElem_congr _ hf0j hf0lt, omk_fills_get_eq hinv hf0 hf0lt]
        exact Nat.le_of_lt (hxt ▸ hf0t x hx)
    · rw [omkWitTime_fill hiF hsrc (by omega), omk_getElem_congr _ he hsrc]
      rw [omk_getElem_congr _ he hsrc] at hb
      exact ⟨Nat.le_of_lt hb.1, hb.2⟩
  · have hiA : i - (omkFills st).length < (omkFais st).length := by omega
    have hget : (omkLinWitness hm hinv)[i]? =
        some (omkFaiEntry st ((omkFais st)[i - (omkFills st).length])) := by
      rw [omkLinWitness_fai hm hinv hiF, List.getElem?_eq_getElem hiA]; rfl
    rw [omk_getElem_of_getElem? hget hi] at hid
    have hb := omk_fai_bound hinv (List.getElem_mem hiA) rec hrec hid
    rw [omkWitTime_fai hiF hiA]
    exact ⟨Nat.le_of_lt hb.1, hb.2⟩

/-- **Linearizability of every reachable state of Algorithm 3** (Section 4.4): the explicit
group-reordered list `omkLinWitness` is a Herlihy–Wing linearization. -/
theorem omk_isLinearization (hm : 0 < m) (hk : 0 < k) {st : ImplTraceState (omkImplCore m k n V)}
    (hinv : OmkCoreInv st) :
    IsLinearization (omkObjSpec m k V) st.stepIdx st.records (omkLinWitness hm hinv) := by
  have hlen := omkLinWitness_length hm hinv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold omkLinWitness
    rw [List.map_append, List.map_ofFn, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.nodup_ofFn]
      intro s s' h
      simp only [Function.comp_apply] at h
      have he := omk_fill_eq_of_opId hinv (List.getElem_mem (omkSlotSrc_lt hm hinv s.isLt))
        (List.getElem_mem (omkSlotSrc_lt hm hinv s'.isLt)) h
      have hj := congrArg OmkFill.j he
      rw [omk_fills_get_j hinv (omkSlotSrc_lt hm hinv s.isLt),
        omk_fills_get_j hinv (omkSlotSrc_lt hm hinv s'.isLt)] at hj
      exact Fin.ext (omkSlotSrc_inj hm hinv hj)
    · rw [List.map_map]
      exact (List.nodup_append.1 hinv.ids_nodup).2.1
    · intro x hx y hy hxy
      rw [List.mem_ofFn] at hx
      obtain ⟨s, rfl⟩ := hx
      rw [List.map_map, List.mem_map] at hy
      obtain ⟨a, ha, rfl⟩ := hy
      exact omk_fill_fai_ne hinv (List.getElem_mem (omkSlotSrc_lt hm hinv s.isLt)) ha hxy
  · intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
    rcases Nat.lt_or_ge i (omkFills st).length with hiF | hiF
    · have hsrc := omkSlotSrc_lt hm hinv hiF
      rw [omk_getElem_of_getElem? (omkLinWitness_fill hm hinv hiF) hi]
      have hfm := List.getElem_mem hsrc
      obtain ⟨rec, hrec, hid, hop, _⟩ := hinv.fill_rec _ hfm
      refine ⟨rec, hrec, hid.symm, hop.symm, ?_⟩
      intro tEnd r hret
      obtain ⟨_, _, _, d, hd, hr⟩ := omk_fill_ret hinv hfm hrec hid hret
      rw [omk_fills_get_j hinv hsrc, omkSlotSrc_div hm hinv] at hd
      show omkGroupFirst st (i / m) = r
      rw [hr, omkGroupFirst_of_dec hinv hd]
    · have hiA : i - (omkFills st).length < (omkFais st).length := by omega
      have hget : (omkLinWitness hm hinv)[i]? =
          some (omkFaiEntry st ((omkFais st)[i - (omkFills st).length])) := by
        rw [omkLinWitness_fai hm hinv hiF, List.getElem?_eq_getElem hiA]; rfl
      rw [omk_getElem_of_getElem? hget hi]
      have ham := List.getElem_mem hiA
      obtain ⟨rec, hrec, hid, hop⟩ := hinv.fai_rec _ ham
      refine ⟨rec, hrec, hid.symm, hop.symm, ?_⟩
      intro tEnd r hret
      simp only [omkFaiEntry]
      rcases omk_fai_ret hinv ham hrec hid hret with ⟨hx, hr⟩ | ⟨hx, d, hd, hr⟩
      · simp only [show ¬ ((omkFais st)[i - (omkFills st).length]).x < k by omega, ↓reduceIte, hr]
        rfl
      · simp only [hx, ↓reduceIte, hr, omkGroupFirst_of_dec hinv hd]
        rfl
  · intro rec hrec hcomp
    obtain ⟨⟨tEnd, r⟩, hret⟩ := Option.isSome_iff_exists.1 hcomp
    rcases hinv.rec_ret rec hrec tEnd r hret with ⟨f, hf, h1, _⟩ | ⟨a, ha, h1, _⟩ |
        ⟨a, ha, h1, _⟩
    · have hfj := omk_fill_j_lt hinv hf
      obtain ⟨s, hs, hsrc⟩ := omkSlotSrc_surj hm hinv hfj
      have hsL : s < (omkLinWitness hm hinv).length := by rw [hlen]; omega
      refine List.mem_map.2 ⟨_, List.getElem_mem hsL, ?_⟩
      rw [omk_getElem_of_getElem? (omkLinWitness_fill hm hinv hs) hsL]
      show ((omkFills st)[omkSlotSrc st s]'(omkSlotSrc_lt hm hinv hs)).opId = rec.opId
      rw [omk_getElem_congr _ hsrc (omkSlotSrc_lt hm hinv hs), omk_fills_get_eq hinv hf hfj, h1]
    · refine List.mem_map.2 ⟨omkFaiEntry st a, ?_, h1⟩
      unfold omkLinWitness
      exact List.mem_append_right _ (List.mem_map_of_mem ha)
    · refine List.mem_map.2 ⟨omkFaiEntry st a, ?_, h1⟩
      unfold omkLinWitness
      exact List.mem_append_right _ (List.mem_map_of_mem ha)
  · exact omk_realTime_of_witness _ _ _ (omkWitTime st)
      (fun i j hij hj => omkWitTime_mono hm hinv hij (hlen ▸ hj))
      (fun i hi rec hrec hid => omkWitTime_bound hm hinv hi rec hrec hid)
  · have hinit : (omkObjSpec m k V).init = (⟨0, omkGv st 0⟩ : OmkState k V) := by
      show (⟨0, fun _ => none⟩ : OmkState k V) = ⟨0, omkGv st 0⟩
      congr 1
    rw [hinit]
    refine omk_validSeq_of_states (S := omkObjSpec m k V) _
      (fun i => (⟨i, omkGv st i⟩ : OmkState k V)) (fun i hi => ?_)
    rcases Nat.lt_or_ge i (omkFills st).length with hiF | hiF
    · rw [omk_getElem_of_getElem? (omkLinWitness_fill hm hinv hiF) hi]
      exact omk_spec_fill hm hk hinv hiF
    · have hiA : i - (omkFills st).length < (omkFais st).length := by omega
      have hget : (omkLinWitness hm hinv)[i]? =
          some (omkFaiEntry st ((omkFais st)[i - (omkFills st).length])) := by
        rw [omkLinWitness_fai hm hinv hiF, List.getElem?_eq_getElem hiA]; rfl
      rw [omk_getElem_of_getElem? hget hi]
      exact omk_spec_fai hm hk hinv hiF hiA

end Linearization

/-! ## Section 4: Main Theorem and Named Facts -/

section MainTheorem

variable {m k n : ℕ} {V : Type}

/-- Algorithm 3 is linearizable: every valid schedule has the explicit group-reordered
linearization `omkLinWitness`. -/
theorem omkImplCore_linearizable (hm : 0 < m) (hk : 0 < k) :
    LinearizableImpl (omkImplCore m k n V) (fun _ _ => True) := by
  intro sched hs
  have hinv := omkCoreInv_exec hm hk sched hs
  have hlen : sched.length = (execTrace (omkImplCore m k n V) sched).stepIdx := by
    rw [execTrace, execTraceFrom_stepIdx]; simp [initTraceState]
  rw [hlen]
  exact ⟨_, omk_isLinearization hm hk hinv⟩

/-- **Algorithm 3 is a bounded wait-free linearizable implementation of `O_{m,k}`** from
`(m + 1)`-consensus objects, registers, `Q_1` objects, and a `(k - 1)`-capped counter
(Qadri 2016, Section 4.4). -/
theorem omkImplCore_boundedWaitFreeLinImpl (hm : 0 < m) (hk : 0 < k) :
    BoundedWaitFreeLinImpl (omkImplCore m k n V) (fun _ _ => True) where
  linearizable := omkImplCore_linearizable hm hk
  boundedWaitFree := omkImplCore_boundedWaitFree

/-- **Lemma 14 (Qadri 2016):** a pending `suggest` call at iteration `j` of the loop of line `s2`
has seen `position[0 .. j - 1]` filled, and a call at line `s10` has seen every position filled. -/
theorem omk_lemma14 (hm : 0 < m) (hk : 0 < k) (sched : List (ImplAction n (omkObjSpec m k V)))
    (hs : ValidSched (omkImplCore m k n V) (fun _ _ => True) sched) (p : Fin n)
    (inv : ActiveInv (omkImplCore m k n V))
    (hp : (execTrace (omkImplCore m k n V) sched).proc p = some inv) :
    (∀ j v, (inv.localSt = .scan j v ∨ inv.localSt = .write j v ∨ inv.localSt = .comp j v) →
      j ≤ (omkFills (execTrace (omkImplCore m k n V) sched)).length) ∧
    (∀ v, inv.localSt = .fai v → (omkFills (execTrace (omkImplCore m k n V) sched)).length = k * m) := by
  have hok := (omkCoreInv_exec hm hk sched hs).active p inv hp
  unfold OmkActiveOk at hok
  refine ⟨fun j v h => ?_, fun v h => ?_⟩
  · rcases h with h | h | h <;> rw [h] at hok
    · exact hok.2.2.1
    · exact hok.2.2.1
    · exact hok.2.2.1
  · rw [h] at hok; exact hok.2.1

/-- **Corollary 15 (Qadri 2016):** counter steps happen only after every position is filled, and
after every fill. -/
theorem omk_cor15 (hm : 0 < m) (hk : 0 < k) (sched : List (ImplAction n (omkObjSpec m k V)))
    (hs : ValidSched (omkImplCore m k n V) (fun _ _ => True) sched) :
    let st := execTrace (omkImplCore m k n V) sched
    (omkFais st ≠ [] → (omkFills st).length = k * m) ∧
      ∀ f ∈ omkFills st, ∀ a ∈ omkFais st, f.t < a.t :=
  ⟨(omkCoreInv_exec hm hk sched hs).fai_full, (omkCoreInv_exec hm hk sched hs).fai_after⟩

/-- **Corollary 16 (Qadri 2016):** the `j`-th winning `compete` fills `position[j]`, and
positions are filled in increasing order. -/
theorem omk_cor16 (hm : 0 < m) (hk : 0 < k) (sched : List (ImplAction n (omkObjSpec m k V)))
    (hs : ValidSched (omkImplCore m k n V) (fun _ _ => True) sched) :
    let st := execTrace (omkImplCore m k n V) sched
    (omkFills st).map OmkFill.j = List.range (omkFills st).length ∧
      ∀ i j (hij : i < j) (hj : j < (omkFills st).length),
        ((omkFills st)[i]'(by omega)).t < ((omkFills st)[j]).t :=
  ⟨(omkCoreInv_exec hm hk sched hs).fills_idx,
    fun _ _ hij hj => omk_fills_t_lt (omkCoreInv_exec hm hk sched hs) hij hj⟩

/-- **Observation 17 (Qadri 2016):** the `i`-th counter step receives `min (i + 1) k`, so counter
users are ordered by the value they receive. -/
theorem omk_obs17 (hm : 0 < m) (hk : 0 < k) (sched : List (ImplAction n (omkObjSpec m k V)))
    (hs : ValidSched (omkImplCore m k n V) (fun _ _ => True) sched) :
    ∀ i (a : OmkFai n V), (omkFais (execTrace (omkImplCore m k n V) sched))[i]? = some a →
      a.x = min (i + 1) k :=
  (omkCoreInv_exec hm hk sched hs).fai_x

/-- **Observation 18 (Qadri 2016):** every proposal to `cons[g]` returns the decision of
`cons[g]`, so a `suggest` call of group `g` that returns a value returns that decision. -/
theorem omk_obs18 (hm : 0 < m) (hk : 0 < k) (sched : List (ImplAction n (omkObjSpec m k V)))
    (hs : ValidSched (omkImplCore m k n V) (fun _ _ => True) sched) :
    ∀ g, ∀ x ∈ omkProps (execTrace (omkImplCore m k n V) sched) g,
      ∃ d, omkDecision (execTrace (omkImplCore m k n V) sched) g = some d ∧ x.resp = some d :=
  (omkCoreInv_exec hm hk sched hs).props_resp

/-- **Observation 19 (Qadri 2016):** the suffix operation of group `g` proposes to `cons[g]` the
argument of the filler of `position[(g + 1) * m - 1]` (the paper's `position[gm]`). -/
theorem omk_obs19 (hm : 0 < m) (hk : 0 < k) (sched : List (ImplAction n (omkObjSpec m k V)))
    (hs : ValidSched (omkImplCore m k n V) (fun _ _ => True) sched) (p : Fin n)
    (inv : ActiveInv (omkImplCore m k n V))
    (hp : (execTrace (omkImplCore m k n V) sched).proc p = some inv) (g : ℕ) (w : V)
    (hw : inv.localSt = .sprop g w) :
    ∃ f ∈ omkFills (execTrace (omkImplCore m k n V) sched), f.j = (g + 1) * m - 1 ∧ f.v = w := by
  have hok := (omkCoreInv_exec hm hk sched hs).active p inv hp
  unfold OmkActiveOk at hok
  rw [hw] at hok
  exact hok.2.1

end MainTheorem

end PNP.Qadri16OmkLinearization
