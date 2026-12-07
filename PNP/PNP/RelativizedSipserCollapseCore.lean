/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 / MIT license; see LICENSE-APACHE and LICENSE-MIT.
-/
import PNP.RelativizedHastadSwitchingCore
import PNP.BussHierarchyWitnessingCore
import PNP.BussHierarchyBBAndMax

/-!
# Arbitrary-Depth Relativized Sipser Trees, Family Håstad Switching & `OPV1` Collapse

This module builds on `PNP.RelativizedHastadSwitchingCore`, `PNP.BussHierarchyWitnessingCore`,
and `PNP.BussHierarchyBBAndMax` to develop:

1. **Family Håstad Switching & Pure-`Nat`/`Int` Chunk Survival (`Section 1`):**
   - `flipInputsDT`, `bindFinDT`, `restrictProjDT`, `splitAnyBlockDNF`, `flipSplitDNF`,
     `switchOne`, `badHitBlocks`, and `badChunkZeros` with a self-contained pure-`Int`
     Chebyshev variance calculation (`sum_sq_zeroDev_eq`) yielding simultaneous Håstad switching
     and uniform surviving-block selection (`hastad_family_switch_and_survive`) for both `R⁺`
     (`isPos = true`) and `R⁻` (`isPos = false`).
2. **Parameterized `d`-Layer Relativized Sipser Formulas (`Section 2`):**
   - `dblTerm`, `iterDblTerm`, `packFin`, `relPackFin`, `decodeLeaf`, `sipserSubGate`,
     `sipserSigmaForm`, `sipserPiInner`, `bbPiSipserForm`, and `maxSipserForm`, together with
     exact syntactic classification (`IsRelSigmaKb`, `IsRelPiKb`) and semantic equivalences.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RelativizedSipserCollapseCore

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.RelativizedBoundedArithmetic hiding consEnv_succ
open PNP.BoundedArithmeticCollapseCore
open PNP.BoundedArithmeticCollapseWitnessing
open PNP.BoundedArithHierarchyCore
open PNP.RelativizedS22AndT22Calculi
open PNP.BussHierarchyArbitraryLevel
open PNP.BussHierarchyOracleAlgebra
open PNP.BussHierarchyWitnessing
open PNP.BussHierarchyBBAndMax
open PNP.RelativizedHastadSwitchingCore

/-! ## Section 1: Family Håstad Switching (`R⁺`/`R⁻`) & Chunk Survival -/

/-- Negate every input coordinate queried by a `BlockDT n α` by swapping left and right
subtrees at every `.node`. -/
def flipInputsDT {n : Nat} {α : Type} : BlockDT n α → BlockDT n α
  | .leaf a => .leaf a
  | .node i l r => .node i (flipInputsDT r) (flipInputsDT l)

/-- `flipInputsDT` preserves decision-tree height. -/
@[simp] theorem height_flipInputsDT {n : Nat} {α : Type} (dt : BlockDT n α) :
    (flipInputsDT dt).height = dt.height := by
  induction dt with
  | leaf _ => rfl
  | node i l r ihl ihr =>
      simp only [flipInputsDT, BlockDT.height, ihl, ihr, Nat.max_comm]

/-- Evaluating `flipInputsDT dt` at `y` equals evaluating `dt` at `fun b => !(y b)`. -/
@[simp] theorem eval_flipInputsDT {n : Nat} {α : Type} (y : Fin n → Bool)
    (dt : BlockDT n α) :
    (flipInputsDT dt).eval y = dt.eval (fun b => !(y b)) := by
  induction dt with
  | leaf _ => rfl
  | node i l r ihl ihr =>
      dsimp only [flipInputsDT, BlockDT.eval]
      rw [ihl, ihr]
      by_cases hy : y i = true <;> simp [hy]

/-- Bind a finite tuple of `BlockDT`s sequentially and pass the resulting value vector to `k`. -/
def bindFinDT {n : Nat} {α : Type} :
    (m : Nat) → (Fin m → BlockDT n Nat) → ((Fin m → Nat) → BlockDT n α) → BlockDT n α
  | 0, _, k => k Fin.elim0
  | m + 1, ts, k =>
      (ts 0).bind fun v0 =>
        bindFinDT m (fun j => ts j.succ) (fun rest => k (consEnv v0 rest))

/-- Height of `bindFinDT m ts k` is bounded by the sum of component heights plus the max
continuation height. -/
theorem height_bindFinDT_le {n : Nat} {α : Type} :
    ∀ (m : Nat) (ts : Fin m → BlockDT n Nat) (k : (Fin m → Nat) → BlockDT n α) (hk : Nat),
      (∀ vec, (k vec).height ≤ hk) →
      (bindFinDT m ts k).height ≤ ((List.finRange m).map fun j => (ts j).height).sum + hk
  | 0, _, k, hk, hhk => by
      simp only [bindFinDT, List.finRange_zero, List.map_nil, List.sum_nil, Nat.zero_add]
      exact hhk Fin.elim0
  | m + 1, ts, k, hk, hhk => by
      dsimp only [bindFinDT]
      have ih : ∀ v0 : Nat,
          (bindFinDT m (fun j => ts j.succ) (fun rest => k (consEnv v0 rest))).height ≤
            ((List.finRange m).map fun j => (ts j.succ).height).sum + hk :=
        fun v0 => height_bindFinDT_le m (fun j => ts j.succ)
          (fun rest => k (consEnv v0 rest)) hk (fun rest => hhk (consEnv v0 rest))
      have hbind := BlockDT.height_bind_le
        (fun v0 => bindFinDT m (fun j => ts j.succ) (fun rest => k (consEnv v0 rest)))
        (((List.finRange m).map fun j => (ts j.succ).height).sum + hk) ih (ts 0)
      have hsum : ((List.finRange (m + 1)).map fun j => (ts j).height).sum =
          (ts 0).height + ((List.finRange m).map fun j => (ts j.succ).height).sum := by
        rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
        rfl
      omega

/-- Evaluation of `bindFinDT m ts k` evaluates each `ts j` and passes the tuple to `k`. -/
theorem eval_bindFinDT {n : Nat} {α : Type} (y : Fin n → Bool) :
    ∀ (m : Nat) (ts : Fin m → BlockDT n Nat) (k : (Fin m → Nat) → BlockDT n α),
      (bindFinDT m ts k).eval y = (k (fun j => (ts j).eval y)).eval y
  | 0, _, k => by
      dsimp only [bindFinDT]
      exact congrArg (fun fn => (k fn).eval y) (funext fun j => Fin.elim0 j)
  | m + 1, ts, k => by
      dsimp only [bindFinDT]
      rw [BlockDT.eval_bind, eval_bindFinDT y m (fun j => ts j.succ)]
      exact congrArg (fun fn => (k fn).eval y)
        (funext fun j => by cases j using Fin.cases <;> rfl)

/-- Restrict a `BlockDT (D * B) α` through a Håstad projection `π : ProjOutcome D B Q P`,
evaluating dead/forced coordinates immediately and keeping only surviving block queries `y b`. -/
def restrictProjDT {D B Q P : Nat} {α : Type} (hB : 0 < B) (isPos : Bool)
    (π : ProjOutcome D B Q P) : BlockDT (D * B) α → BlockDT D α
  | .leaf a => .leaf a
  | .node idx l r =>
      let bj := splitBlockIdx hB idx
      let b := bj.1
      let j := bj.2
      if ((π b).2 j).1 ≠ 0 then
        if isPos then restrictProjDT hB isPos π l else restrictProjDT hB isPos π r
      else if ((π b).1).1 ≠ 0 then
        if isPos then restrictProjDT hB isPos π r else restrictProjDT hB isPos π l
      else
        .node b (restrictProjDT hB isPos π l) (restrictProjDT hB isPos π r)

/-- `restrictProjDT` never increases decision-tree height. -/
theorem height_restrictProjDT_le {D B Q P : Nat} {α : Type} (hB : 0 < B) (isPos : Bool)
    (π : ProjOutcome D B Q P) (dt : BlockDT (D * B) α) :
    (restrictProjDT hB isPos π dt).height ≤ dt.height := by
  induction dt with
  | leaf _ => simp [restrictProjDT, BlockDT.height]
  | node idx l r ihl ihr =>
      dsimp only [restrictProjDT, BlockDT.height]
      split_ifs
      · exact Nat.le_trans ihl (by omega)
      · exact Nat.le_trans ihr (by omega)
      · exact Nat.le_trans ihr (by omega)
      · exact Nat.le_trans ihl (by omega)
      · dsimp only [BlockDT.height]; omega

/-- Evaluating `restrictProjDT hB isPos π dt` at `y` equals evaluating `dt` at
`evalProjVar isPos π y`. -/
theorem eval_restrictProjDT {D B Q P : Nat} {α : Type} (hB : 0 < B) (isPos : Bool)
    (π : ProjOutcome D B Q P) (y : Fin D → Bool) (dt : BlockDT (D * B) α) :
    (restrictProjDT hB isPos π dt).eval y =
      dt.eval (fun idx => evalProjVar isPos π y (splitBlockIdx hB idx).1 (splitBlockIdx hB idx).2) := by
  induction dt with
  | leaf _ => rfl
  | node idx l r ihl ihr =>
      dsimp only [restrictProjDT, BlockDT.eval]
      by_cases hc : ((π (splitBlockIdx hB idx).1).2 (splitBlockIdx hB idx).2).1 ≠ 0 <;>
      by_cases hs : ((π (splitBlockIdx hB idx).1).1).1 ≠ 0 <;>
      cases isPos <;>
      simp [evalProjVar, BlockDT.eval, ihl, ihr, hc, hs]

/-- Disjunction of a list of `BlockDT (D * B) Bool` decision trees compiled into a `SplitDNF D B`
of width bounded by the maximum decision-tree height. -/
def splitAnyBlockDNF {D B : Nat} (hB : 0 < B) (dts : List (BlockDT (D * B) Bool)) :
    SplitDNF D B :=
  toSplitDNF hB (dts.flatMap BlockDT.toDNF)

/-- If every tree in `dts` has height `≤ w`, then `splitAnyBlockDNF hB dts` has split width
`≤ w`. -/
theorem isSplitWidthDNF_splitAnyBlockDNF {D B w : Nat} (hB : 0 < B)
    (dts : List (BlockDT (D * B) Bool)) (hw : ∀ dt ∈ dts, dt.height ≤ w) :
    IsSplitWidthDNF w (splitAnyBlockDNF hB dts) := by
  apply isSplitWidthDNF_toSplitDNF
  intro T hT
  rw [List.mem_flatMap] at hT
  rcases hT with ⟨dt, hdt, hTD⟩
  have h1 := BlockDT.toDNF_isWidthDNF dt T hTD
  exact ⟨Nat.le_trans h1.1 (hw dt hdt), h1.2⟩

/-- Evaluation of `splitAnyBlockDNF hB dts` matches `dts.any`. -/
theorem evalSplitDNF_splitAnyBlockDNF {D B : Nat} (hB : 0 < B)
    (dts : List (BlockDT (D * B) Bool)) (v : Fin D → Fin B → Bool) :
    evalSplitDNF v (splitAnyBlockDNF hB dts) =
      dts.any (fun dt => dt.eval (fun idx => v (splitBlockIdx hB idx).1 (splitBlockIdx hB idx).2)) := by
  dsimp only [splitAnyBlockDNF]
  rw [evalSplitDNF_toSplitDNF]
  apply Bool.eq_iff_iff.mpr
  simp only [evalBlockDNF, List.any_eq_true, List.mem_flatMap]
  constructor
  · rintro ⟨T, ⟨dt, hdt, hTD⟩, hTev⟩
    refine ⟨dt, hdt, ?_⟩
    rw [← BlockDT.eval_toDNF _ dt]
    exact List.any_eq_true.mpr ⟨T, hTD, hTev⟩
  · rintro ⟨dt, hdt, hdev⟩
    rw [← BlockDT.eval_toDNF _ dt] at hdev
    obtain ⟨T, hTD, hTev⟩ := List.any_eq_true.mp hdev
    exact ⟨T, ⟨dt, hdt, hTD⟩, hTev⟩

/-- Flip the Boolean polarity of every literal in a `SplitDNF D B` (dualizing `R⁻` to `R⁺`). -/
def flipSplitDNF {D B : Nat} (F : SplitDNF D B) : SplitDNF D B :=
  F.map (List.map fun l => (l.1, !l.2))

/-- `flipSplitDNF` preserves `IsSplitWidthDNF w`. -/
theorem isSplitWidthDNF_flipSplitDNF {D B w : Nat} {F : SplitDNF D B} (hF : IsSplitWidthDNF w F) :
    IsSplitWidthDNF w (flipSplitDNF F) := by
  intro T' hT'
  simp only [flipSplitDNF, List.mem_map] at hT'
  rcases hT' with ⟨T, hT, rfl⟩
  have hspec := hF T hT
  have hmap : ((T.map fun l => (l.1, !l.2)).map Prod.fst) = T.map Prod.fst := by
    rw [List.map_map]; rfl
  rw [List.length_map, hmap]
  exact hspec

/-- Evaluating `flipSplitDNF F` at `v` equals evaluating `F` at negated inputs `fun b j => !(v b j)`. -/
theorem evalSplitDNF_flipSplitDNF {D B : Nat} (v : Fin D → Fin B → Bool) (F : SplitDNF D B) :
    evalSplitDNF v (flipSplitDNF F) = evalSplitDNF (fun b j => !(v b j)) F := by
  apply Bool.eq_iff_iff.mpr
  simp only [evalSplitDNF, flipSplitDNF, List.any_eq_true, List.mem_map]
  constructor
  · rintro ⟨_, ⟨T, hT, rfl⟩, hTev⟩
    refine ⟨T, hT, ?_⟩
    simp only [evalSplitLit, evalSplitTerm, List.all_eq_true, List.mem_map] at hTev ⊢
    rintro ⟨c, pol⟩ hc
    have h0 := hTev (c, !pol) ⟨(c, pol), hc, rfl⟩
    cases hvc : v c.1 c.2 <;> cases pol <;> simp_all
  · rintro ⟨T, hT, hTev⟩
    refine ⟨_, ⟨T, hT, rfl⟩, ?_⟩
    simp only [evalSplitLit, evalSplitTerm, List.all_eq_true, List.mem_map] at hTev ⊢
    rintro _ ⟨⟨c, pol⟩, hc, rfl⟩
    have h0 := hTev (c, pol) hc
    cases hvc : v c.1 c.2 <;> cases pol <;> simp_all

/-- Construct the switched height-`≤ s` `BlockDT D Bool` for a `SplitDNF D B` under `R⁺` or `R⁻`. -/
def switchOne {D B Q P : Nat} (isPos : Bool) (s : Nat) (F : SplitDNF D B)
    (π : ProjOutcome D B Q P) : BlockDT D Bool :=
  if isPos then
    (buildCDT (cleanSplitDNF F) π s (fun _ => none)).getD (.leaf false)
  else
    flipInputsDT ((buildCDT (cleanSplitDNF (flipSplitDNF F)) π s (fun _ => none)).getD (.leaf false))

/-- When `buildCDT` succeeds on `cleanSplitDNF (if isPos then F else flipSplitDNF F)`,
`switchOne` has height `≤ s` and agrees with `evalSplitDNF (evalProjVar isPos π y) F`. -/
theorem switchOne_spec {D B w s : Nat} (isPos : Bool) (F : SplitDNF D B)
    (π : ProjOutcome D B (32 * w + 1) (16 * w + 1))
    (hsome : (buildCDT (cleanSplitDNF (if isPos then F else flipSplitDNF F))
      π s (fun _ => none)).isNone = false) :
    (switchOne isPos s F π).height ≤ s ∧
    ∀ y : Fin D → Bool,
      (switchOne isPos s F π).eval y = evalSplitDNF (evalProjVar isPos π y) F := by
  have helper : ∀ (F₀ : SplitDNF D B),
      (buildCDT (cleanSplitDNF F₀) π s (fun _ => none)).isNone = false →
      ∃ dt, buildCDT (cleanSplitDNF F₀) π s (fun _ => none) = some dt ∧
        dt.height ≤ s ∧
        ∀ y : Fin D → Bool, dt.eval y = evalSplitDNF (evalProjVar true π y) F₀ := by
    intro F₀ hnn
    cases hc : buildCDT (cleanSplitDNF F₀) π s (fun _ => none) with
    | none => rw [hc] at hnn; cases hnn
    | some dt =>
        refine ⟨dt, rfl, buildCDT_height _ π s (fun _ => none) dt hc, fun y => ?_⟩
        have hev := buildCDT_eval (cleanSplitDNF F₀) π y s (fun _ => none) dt
          (fun _ _ h => by cases h) hc
        rw [hev, cleanSplitDNF_eval]
  cases isPos with
  | true =>
      obtain ⟨dt, hdc, hht, hev⟩ := helper F hsome
      simp only [switchOne, ↓reduceIte, hdc, Option.getD_some]
      exact ⟨hht, hev⟩
  | false =>
      obtain ⟨dt, hdc, hht, hev⟩ := helper (flipSplitDNF F) hsome
      simp only [switchOne, Bool.false_eq_true, ↓reduceIte, hdc, Option.getD_some,
        height_flipInputsDT, eval_flipInputsDT]
      refine ⟨hht, fun y => ?_⟩
      rw [hev (fun b => !(y b)), evalSplitDNF_flipSplitDNF]
      congr 1; funext b j
      rw [evalProjVar_neg_eq]

private theorem nodup_fin_prod {α β : Type} [DecidableEq α] [DecidableEq β]
    (la : List α) (lb : List β) (ha : la.Nodup) (hb : lb.Nodup) :
    (la.flatMap fun a => lb.map (a, ·)).Nodup := by
  apply nodup_flatMap_of_disjoint ha
  · intro a _
    exact (List.nodup_map_iff (fun b₁ b₂ h => (Prod.mk.inj h).2)).mpr hb
  · intro a₁ _ a₂ _ hne p hp1 hp2
    rw [List.mem_map] at hp1 hp2
    rcases hp1 with ⟨b₁, _, rfl⟩
    rcases hp2 with ⟨b₂, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm

private theorem prod_length_eq {α β : Type} (la : List α) (lb : List β) :
    (la.flatMap fun a => lb.map (a, ·)).length = la.length * lb.length := by
  induction la with
  | nil => simp
  | cons a t ih =>
      rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
        Nat.succ_mul, Nat.add_comm (lb.length)]

private def eraseAt {n : Nat} {α : Type} (b : Fin (n + 1)) (f : Fin (n + 1) → α) :
    Fin n → α :=
  fun k => f (if hk : k.1 < b.1 then ⟨k.1, by omega⟩ else ⟨k.1 + 1, by omega⟩)

private theorem eq_of_eraseAt_eq {n : Nat} {α : Type} (b : Fin (n + 1)) {f₁ f₂ : Fin (n + 1) → α}
    (hb : f₁ b = f₂ b) (her : eraseAt b f₁ = eraseAt b f₂) : f₁ = f₂ := by
  funext i
  by_cases hi : i.1 < b.1
  · let k : Fin n := ⟨i.1, by omega⟩
    have hk := congrFun her k
    have hit : (if hk' : k.1 < b.1 then (⟨k.1, by omega⟩ : Fin (n + 1)) else ⟨k.1 + 1, by omega⟩) = i := by
      split_ifs with hk'
      · exact Fin.ext rfl
      · exact False.elim (hk' hi)
    simpa only [eraseAt, hit] using hk
  · by_cases heq : i.1 = b.1
    · have hib : i = b := Fin.ext heq
      subst hib; exact hb
    · let k : Fin n := ⟨i.1 - 1, by omega⟩
      have hk := congrFun her k
      have hit : (if hk' : k.1 < b.1 then (⟨k.1, by omega⟩ : Fin (n + 1)) else ⟨k.1 + 1, by omega⟩) = i := by
        split_ifs with hk'
        · exfalso; dsimp only [k] at hk'; omega
        · exact Fin.ext (by dsimp only [k]; omega)
      simpa only [eraseAt, hit] using hk

/-- Projections missing coordinate `0` across an entire block `b` (counted across all `b : Fin D`). -/
def badHitBlocks (D B Q P : Nat) : List (ProjOutcome D B Q P) :=
  (List.finRange D).flatMap fun b =>
    (allProjOutcomes D B Q P).filter fun π =>
      decide (∀ j : Fin B, ((π b).2 j).1 ≠ 0)

/-- Cardinality bound for `badHitBlocks`: if `(16 * w) * tHit ≤ B` and `4 * D ≤ 2 ^ tHit`, then
at most `1/4` of `allProjOutcomes D B (32 * w + 1) (16 * w + 1)` lie in `badHitBlocks`. -/
theorem badHitBlocks_length_le {D B w tHit : Nat} (hw : 1 ≤ w)
    (hD : 4 * D ≤ 2 ^ tHit) (hB : (16 * w) * tHit ≤ B) :
    let Q := 32 * w + 1
    let P := 16 * w + 1
    4 * (badHitBlocks D B Q P).length ≤ (allProjOutcomes D B Q P).length := by
  intro Q P
  cases D with
  | zero =>
      simp [badHitBlocks]
  | succ d =>
      let badSingle : List (SingleBlockProj B Q P) :=
        (allSingleBlockProjs B Q P).filter fun s => decide (∀ j : Fin B, (s.2 j).1 ≠ 0)
      let badFinP : List (Fin Q × (Fin B → Fin (P - 1))) :=
        (List.finRange Q).flatMap fun q =>
          (enumFun B (List.finRange (P - 1))).map (q, ·)
      have hbadFinP_len : badFinP.length = Q * (P - 1) ^ B := by
        rw [prod_length_eq, List.length_finRange, enumFun_length, List.length_finRange]
      have hbadFinP_nodup : badFinP.Nodup :=
        nodup_fin_prod (List.finRange Q) (enumFun B (List.finRange (P - 1)))
          (List.nodup_finRange Q) (enumFun_nodup (List.nodup_finRange (P - 1)) B)
      have hbadSingle_nodup : badSingle.Nodup := by
        apply List.Nodup.filter
        dsimp only [allSingleBlockProjs]
        apply nodup_flatMap_of_disjoint (List.nodup_finRange Q)
        · intro q _
          exact (List.nodup_map_iff (fun x₁ x₂ h => (Prod.mk.inj h).2)).mpr
            (enumFun_nodup (List.nodup_finRange P) B)
        · intro q₁ _ q₂ _ hne p hp1 hp2
          rw [List.mem_map] at hp1 hp2
          rcases hp1 with ⟨x₁, _, rfl⟩
          rcases hp2 with ⟨x₂, _, heq⟩
          exact hne (Prod.mk.inj heq).1.symm
      let injSingle : SingleBlockProj B Q P → Fin Q × (Fin B → Fin (P - 1)) :=
        fun s => (s.1, fun j => ⟨(s.2 j).1 - 1, by have := (s.2 j).2; omega⟩)
      have hsingle_le : badSingle.length ≤ Q * (P - 1) ^ B := by
        rw [← hbadFinP_len]
        refine nodup_length_le_of_inj hbadSingle_nodup hbadFinP_nodup injSingle ?_ ?_
        · intro s _
          dsimp only [badFinP, injSingle]
          rw [List.mem_flatMap]
          refine ⟨s.1, List.mem_finRange _, List.mem_map.mpr ⟨_, ?_, rfl⟩⟩
          exact (mem_enumFun _ B _).mpr (fun _ => List.mem_finRange _)
        · intro s₁ hs₁ s₂ hs₂ heq
          have h1 : ∀ j : Fin B, (s₁.2 j).1 ≠ 0 := by
            simpa [badSingle] using (List.mem_filter.mp hs₁).2
          have h2 : ∀ j : Fin B, (s₂.2 j).1 ≠ 0 := by
            simpa [badSingle] using (List.mem_filter.mp hs₂).2
          have hfst : s₁.1 = s₂.1 := (Prod.mk.inj heq).1
          have hsnd : (fun j => (⟨(s₁.2 j).1 - 1, by have := (s₁.2 j).2; omega⟩ : Fin (P - 1))) =
              (fun j => ⟨(s₂.2 j).1 - 1, by have := (s₂.2 j).2; omega⟩) := (Prod.mk.inj heq).2
          ext : 1
          · exact hfst
          · funext j
            have hv := congrArg Fin.val (congrFun hsnd j)
            dsimp only at hv
            have hp1 := h1 j; have hp2 := h2 j
            apply Fin.ext; omega
      have hperB : ∀ b : Fin (d + 1),
          ((allProjOutcomes (d + 1) B Q P).filter fun π =>
            decide (∀ j : Fin B, ((π b).2 j).1 ≠ 0)).length ≤
            Q * (P - 1) ^ B * (Q * P ^ B) ^ d := by
        intro b
        let subL := (allProjOutcomes (d + 1) B Q P).filter fun π =>
          decide (∀ j : Fin B, ((π b).2 j).1 ≠ 0)
        let tgtL : List (SingleBlockProj B Q P × ProjOutcome d B Q P) :=
          badSingle.flatMap fun s => (allProjOutcomes d B Q P).map (s, ·)
        have hsub_nodup : subL.Nodup := List.Nodup.filter _ (allProjOutcomes_nodup (d + 1) B Q P)
        have htgt_nodup : tgtL.Nodup :=
          nodup_fin_prod badSingle (allProjOutcomes d B Q P) hbadSingle_nodup
            (allProjOutcomes_nodup d B Q P)
        have htgt_len : tgtL.length = badSingle.length * (Q * P ^ B) ^ d := by
          rw [prod_length_eq, allProjOutcomes_length]
        have hle_tgt : subL.length ≤ tgtL.length := by
          apply nodup_length_le_of_inj hsub_nodup htgt_nodup (fun π => (π b, eraseAt b π))
          · intro π hπ
            have hpred := (List.mem_filter.mp hπ).2
            rw [decide_eq_true_iff] at hpred
            dsimp only [tgtL]
            rw [List.mem_flatMap]
            refine ⟨π b, ?_, List.mem_map.mpr ⟨eraseAt b π, mem_allProjOutcomes d B Q P _, rfl⟩⟩
            dsimp only [badSingle]
            rw [List.mem_filter]
            exact ⟨mem_allSingleBlockProjs B Q P _, decide_eq_true_iff.mpr hpred⟩
          · intro p₁ _ p₂ _ heq
            exact eq_of_eraseAt_eq b (Prod.mk.inj heq).1 (Prod.mk.inj heq).2
        change subL.length ≤ Q * (P - 1) ^ B * (Q * P ^ B) ^ d
        exact Nat.le_trans hle_tgt
          (Nat.le_trans (Nat.le_of_eq htgt_len) (Nat.mul_le_mul_right _ hsingle_le))
      have hpow : 2 ^ tHit * (P - 1) ^ B ≤ P ^ B := by
        have ha : 1 ≤ P - 1 := by dsimp only [P]; omega
        have hBa : (P - 1) * tHit ≤ B := by dsimp only [P]; simpa using hB
        have hres := pow2_mul_pow_le_succ_pow ha hBa
        have hPeq : P - 1 + 1 = P := by dsimp only [P]; omega
        rwa [hPeq] at hres
      have hperB_scaled : ∀ b : Fin (d + 1),
          2 ^ tHit * ((allProjOutcomes (d + 1) B Q P).filter fun π =>
            decide (∀ j : Fin B, ((π b).2 j).1 ≠ 0)).length ≤
            (allProjOutcomes (d + 1) B Q P).length := by
        intro b
        rw [allProjOutcomes_length, Nat.pow_succ']
        calc 2 ^ tHit * ((allProjOutcomes (d + 1) B Q P).filter _).length
            ≤ 2 ^ tHit * (Q * (P - 1) ^ B * (Q * P ^ B) ^ d) :=
              Nat.mul_le_mul_left _ (hperB b)
          _ = Q * (2 ^ tHit * (P - 1) ^ B) * (Q * P ^ B) ^ d := by ring
          _ ≤ Q * P ^ B * (Q * P ^ B) ^ d :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
      have hsum : 2 ^ tHit * (badHitBlocks (d + 1) B Q P).length ≤
          (d + 1) * (allProjOutcomes (d + 1) B Q P).length := by
        dsimp only [badHitBlocks]
        rw [flatMap_length_sum]
        have hmul : 2 ^ tHit * ((List.finRange (d + 1)).map fun b =>
            ((allProjOutcomes (d + 1) B Q P).filter fun π =>
              decide (∀ j : Fin B, ((π b).2 j).1 ≠ 0)).length).sum ≤
            (List.finRange (d + 1)).length * (allProjOutcomes (d + 1) B Q P).length := by
          clear hD
          induction (List.finRange (d + 1)) with
          | nil => simp
          | cons b t ih =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
              rw [Nat.mul_add, Nat.add_comm (t.length * (allProjOutcomes (d + 1) B Q P).length)]
              exact Nat.add_le_add (hperB_scaled b) ih
        rwa [List.length_finRange] at hmul
      have hfin : 2 ^ tHit * (4 * (badHitBlocks (d + 1) B Q P).length) ≤
          2 ^ tHit * (allProjOutcomes (d + 1) B Q P).length := by
        calc 2 ^ tHit * (4 * (badHitBlocks (d + 1) B Q P).length)
            = 4 * (2 ^ tHit * (badHitBlocks (d + 1) B Q P).length) := by ring
          _ ≤ 4 * ((d + 1) * (allProjOutcomes (d + 1) B Q P).length) :=
              Nat.mul_le_mul_left 4 hsum
          _ = (4 * (d + 1)) * (allProjOutcomes (d + 1) B Q P).length := by ring
          _ ≤ 2 ^ tHit * (allProjOutcomes (d + 1) B Q P).length :=
              Nat.mul_le_mul_right _ hD
      exact Nat.le_of_mul_le_mul_left hfin (Nat.two_pow_pos tHit)

/-- Number of blocks `b ∈ C` whose coordinate-`q` projection entry equals `0`. -/
def countZeroBlocks {D B Q P : Nat} (π : ProjOutcome D B Q P) (C : List (Fin D)) : Nat :=
  (C.filter fun b => decide (((π b).1).1 = 0)).length

private def shiftProjQ {D B Q P : Nat} (b : Fin D) (q : Fin Q)
    (π : ProjOutcome D B Q P) : ProjOutcome D B Q P :=
  fun d => if d = b then (⟨((π d).1.1 + q.1) % Q, Nat.mod_lt _ (Fin.pos q)⟩, (π d).2) else π d

private theorem shiftProjQ_bij {D B Q P : Nat} (b : Fin D) (q : Fin Q) :
    Function.Bijective (shiftProjQ (D := D) (B := B) (Q := Q) (P := P) b q) := by
  let inv : ProjOutcome D B Q P → ProjOutcome D B Q P := fun π d =>
    if d = b then
      (⟨((π d).1.1 + (Q - q.1 % Q)) % Q, Nat.mod_lt _ (Fin.pos q)⟩, (π d).2)
    else π d
  refine ⟨fun p₁ p₂ h => ?_, fun π => ⟨inv π, ?_⟩⟩
  · funext d
    by_cases hd : d = b
    · subst hd
      have hfd := congrFun h d
      simp only [shiftProjQ, ↓reduceIte] at hfd
      have h1 := congrArg Prod.fst hfd
      have h2 := congrArg Prod.snd hfd
      have hv := congrArg Fin.val h1
      dsimp only at hv
      have hQpos : 0 < Q := Fin.pos q
      have hm : ((p₁ d).1.1 + q.1 + (Q - q.1 % Q)) % Q =
          ((p₂ d).1.1 + q.1 + (Q - q.1 % Q)) % Q := by
        rw [Nat.add_mod ((p₁ d).1.1 + q.1), hv, ← Nat.add_mod]
      have h1lt := (p₁ d).1.2; have h2lt := (p₂ d).1.2
      have hqmod : (q.1 + (Q - q.1 % Q)) % Q = 0 := by
        rw [← Nat.mod_add_mod, Nat.add_sub_cancel' (Nat.le_of_lt (Nat.mod_lt q.1 hQpos)),
          Nat.mod_self]
      have hid1 : ((p₁ d).1.1 + q.1 + (Q - q.1 % Q)) % Q = (p₁ d).1.1 := by
        rw [Nat.add_assoc, Nat.add_mod, hqmod, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt h1lt]
      have hid2 : ((p₂ d).1.1 + q.1 + (Q - q.1 % Q)) % Q = (p₂ d).1.1 := by
        rw [Nat.add_assoc, Nat.add_mod, hqmod, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt h2lt]
      rw [hid1, hid2] at hm
      exact Prod.ext (Fin.ext hm) h2
    · have hfd := congrFun h d
      simp only [shiftProjQ, hd, ↓reduceIte] at hfd
      exact hfd
  · funext d
    by_cases hd : d = b
    · subst hd
      simp only [shiftProjQ, inv, ↓reduceIte]
      have hQpos : 0 < Q := Fin.pos q
      have hqmod : ((Q - q.1 % Q) + q.1) % Q = 0 := by
        rw [Nat.add_comm, ← Nat.mod_add_mod,
          Nat.add_sub_cancel' (Nat.le_of_lt (Nat.mod_lt q.1 hQpos)), Nat.mod_self]
      apply Prod.ext
      · apply Fin.ext
        dsimp only
        rw [Nat.add_mod (((π d).1.1 + (Q - q.1 % Q)) % Q), Nat.mod_mod, ← Nat.add_mod,
          Nat.add_assoc, Nat.add_mod (π d).1.1, hqmod, Nat.add_zero, Nat.mod_mod,
          Nat.mod_eq_of_lt (π d).1.2]
      · rfl
    · simp only [shiftProjQ, inv, hd, ↓reduceIte]

private theorem sum_map_perm_eq {α : Type} [DecidableEq α] (l₁ l₂ : List α) (f : α → Int)
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    (l₁.map f).sum = (l₂.map f).sum := by
  induction l₁ generalizing l₂ with
  | nil =>
      cases l₂ with
      | nil => rfl
      | cons b _ => exact False.elim (List.not_mem_nil ((hmem b).mpr List.mem_cons_self))
  | cons a t ih =>
      have ha2 : a ∈ l₂ := (hmem a).mp List.mem_cons_self
      have hnodup_t : t.Nodup := (List.nodup_cons.mp h1).2
      have hnt : a ∉ t := (List.nodup_cons.mp h1).1
      rw [List.map_cons, List.sum_cons]
      have hsplit : ∀ (u : List α), u.Nodup → a ∈ u →
          (u.map f).sum = f a + ((u.erase a).map f).sum ∧
          (u.erase a).Nodup ∧ (∀ x, x ∈ u.erase a ↔ x ∈ u ∧ x ≠ a) := by
        intro u
        induction u with
        | nil => intro _ hm; exact absurd hm List.not_mem_nil
        | cons x xs ihu =>
            intro hnu hm
            rcases List.nodup_cons.mp hnu with ⟨hnx, hxs⟩
            by_cases hxa : x = a
            · subst hxa
              simp only [List.erase_cons_head, hxs, true_and]
              refine ⟨rfl, fun y => ⟨fun hy => ⟨List.mem_cons_of_mem _ hy, fun hya => hnx (hya ▸ hy)⟩,
                fun ⟨hy, hne⟩ => (List.mem_cons.mp hy).resolve_left hne⟩⟩
            · have hmxs : a ∈ xs := (List.mem_cons.mp hm).resolve_left (Ne.symm hxa)
              obtain ⟨hsum, hnup, hiff⟩ := ihu hxs hmxs
              have her : (x :: xs).erase a = x :: xs.erase a :=
                List.erase_cons_tail (by simp [hxa])
              rw [her]
              simp only [List.map_cons, List.sum_cons, hsum]
              refine ⟨by omega, List.nodup_cons.mpr ⟨fun hx => hnx ((hiff x).mp hx).1, hnup⟩,
                fun y => ?_⟩
              constructor
              · intro hy
                rcases List.mem_cons.mp hy with rfl | hy'
                · exact ⟨List.mem_cons_self, hxa⟩
                · exact ⟨List.mem_cons_of_mem _ ((hiff y).mp hy').1, ((hiff y).mp hy').2⟩
              · rintro ⟨hy, hya⟩
                rcases List.mem_cons.mp hy with rfl | hy'
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ ((hiff y).mpr ⟨hy', hya⟩)
      obtain ⟨hsum2, hnodup_e, hmem_e⟩ := hsplit l₂ h2 ha2
      rw [hsum2]
      have ihval := ih (l₂.erase a) hnodup_t hnodup_e (fun x => by
        rw [hmem_e, ← hmem x]
        constructor
        · intro hx; exact ⟨List.mem_cons_of_mem _ hx, fun hxa => hnt (hxa ▸ hx)⟩
        · rintro ⟨hx, hne⟩; exact (List.mem_cons.mp hx).resolve_left hne)
      omega

private theorem sum_allProj_shiftQ {D B Q P : Nat} (b : Fin D) (q : Fin Q)
    (f : ProjOutcome D B Q P → Int) :
    ((allProjOutcomes D B Q P).map (fun π => f (shiftProjQ b q π))).sum =
      ((allProjOutcomes D B Q P).map f).sum := by
  let L := allProjOutcomes D B Q P
  let L' := L.map (shiftProjQ b q)
  have hbij := shiftProjQ_bij (D := D) (B := B) (Q := Q) (P := P) b q
  have hnodup' : L'.Nodup := (List.nodup_map_iff hbij.1).mpr (allProjOutcomes_nodup D B Q P)
  have hmem : ∀ π, π ∈ L' ↔ π ∈ L := fun π => by
    constructor
    · intro _; exact mem_allProjOutcomes D B Q P π
    · intro _; obtain ⟨π₀, hπ₀⟩ := hbij.2 π
      exact List.mem_map.mpr ⟨π₀, mem_allProjOutcomes D B Q P π₀, hπ₀⟩
  change (L.map (f ∘ shiftProjQ b q)).sum = (L.map f).sum
  rw [← List.map_map]
  exact sum_map_perm_eq L' L f hnodup' (allProjOutcomes_nodup D B Q P) hmem

private theorem sum_map_int_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Int) :
    (la.map fun a => (lb.map fun b => f a b).sum).sum =
      (lb.map fun b => (la.map fun a => f a b).sum).sum := by
  induction la with
  | nil =>
      simp only [List.map_nil, List.sum_nil]
      induction lb with
      | nil => rfl
      | cons _ _ ihb => simp only [List.map_cons, List.sum_cons]; rw [← ihb]; omega
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      clear ih
      induction lb with
      | nil => simp
      | cons b tb ihb =>
          simp only [List.map_cons, List.sum_cons] at ihb ⊢
          omega

private theorem sum_map_int_mul_const_left {α : Type} (c : Int) (l : List α) (f : α → Int) :
    (l.map fun a => c * f a).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

private theorem sum_map_int_const {α : Type} (l : List α) (c : Int) :
    (l.map fun _ => c).sum = (l.length : Int) * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.cast_add, Nat.cast_one]
      rw [Int.add_mul, Int.one_mul, Int.add_comm]

private theorem sum_map_int_add {α : Type} (l : List α) (f g : α → Int) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem addMod_finRange_props (Q k : Nat) (hQ : 0 < Q) :
    let L₁ : List Nat := (List.finRange Q).map (fun q => (k + q.1) % Q)
    L₁.Nodup ∧ (∀ x, x ∈ L₁ ↔ x ∈ List.range Q) := by
  intro L₁
  have hkm : (k + (Q - k % Q)) % Q = 0 := by
    by_cases hk0 : k % Q = 0
    · rw [Nat.add_mod, hk0, Nat.sub_zero, Nat.mod_self, Nat.zero_add]; exact Nat.zero_mod Q
    · have hlt1 : k % Q < Q := Nat.mod_lt k hQ
      have hlt : Q - k % Q < Q := by omega
      rw [Nat.add_mod, Nat.mod_eq_of_lt hlt, Nat.add_sub_cancel' (by omega), Nat.mod_self]
  have hcancel : ∀ x < Q, (k + (x + (Q - k % Q)) % Q) % Q = x := by
    intro x hx
    rw [Nat.add_mod_mod, Nat.add_left_comm k x (Q - k % Q), Nat.add_mod x (k + (Q - k % Q)),
      hkm, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hx]
  refine ⟨?_, ?_⟩
  · apply (List.nodup_map_iff _).mpr (List.nodup_finRange Q)
    intro q₁ q₂ heq
    have hd : ((k + q₁.1) % Q + (Q - k % Q)) % Q = ((k + q₂.1) % Q + (Q - k % Q)) % Q :=
      congrArg (fun z => (z + (Q - k % Q)) % Q) heq
    rw [Nat.mod_add_mod, Nat.mod_add_mod] at hd
    have hs1 : (k + q₁.1 + (Q - k % Q)) % Q = q₁.1 := by
      rw [Nat.add_right_comm k q₁.1, Nat.add_mod (k + (Q - k % Q)), hkm, Nat.zero_add,
        Nat.mod_mod, Nat.mod_eq_of_lt q₁.2]
    have hs2 : (k + q₂.1 + (Q - k % Q)) % Q = q₂.1 := by
      rw [Nat.add_right_comm k q₂.1, Nat.add_mod (k + (Q - k % Q)), hkm, Nat.zero_add,
        Nat.mod_mod, Nat.mod_eq_of_lt q₂.2]
    rw [hs1, hs2] at hd
    exact Fin.ext hd
  · intro x
    constructor
    · intro hx; rw [List.mem_map] at hx
      rcases hx with ⟨q, _, rfl⟩; exact List.mem_range.mpr (Nat.mod_lt _ hQ)
    · intro hx; rw [List.mem_range] at hx
      let q0 : Fin Q := ⟨(x + (Q - k % Q)) % Q, Nat.mod_lt _ hQ⟩
      exact List.mem_map.mpr ⟨q0, List.mem_finRange _, hcancel x hx⟩

private theorem zeroDev_finRange_sum (Q k : Nat) (hQ : 0 < Q) :
    ((List.finRange Q).map fun (q : Fin Q) =>
      if (k + q.1) % Q = 0 then (Q : Int) - 1 else (-1 : Int)).sum = 0 := by
  let L₁ : List Nat := (List.finRange Q).map (fun q => (k + q.1) % Q)
  obtain ⟨hnodup1, hmem⟩ := addMod_finRange_props Q k hQ
  let g : Nat → Int := fun r => if r = 0 then (Q : Int) - 1 else (-1 : Int)
  have hcomp : ((List.finRange Q).map fun q => g ((k + q.1) % Q)) = L₁.map g := by
    dsimp only [L₁]; rw [List.map_map]; rfl
  have hperm := sum_map_perm_eq L₁ (List.range Q) g hnodup1 List.nodup_range hmem
  change ((List.finRange Q).map fun q => g ((k + q.1) % Q)).sum = 0
  rw [hcomp, hperm]
  obtain ⟨Q', rfl⟩ : ∃ Q', Q = Q' + 1 := ⟨Q - 1, by omega⟩
  rw [List.range_succ_eq_map, List.map_cons, List.sum_cons]
  have hg0 : g 0 = ((Q' + 1 : Nat) : Int) - 1 := rfl
  rw [hg0, List.map_map]
  have hrest : ((List.range Q').map (g ∘ Nat.succ)).sum =
      ((List.range Q').map (fun _ => (-1 : Int))).sum := rfl
  rw [hrest, sum_map_int_const, List.length_range]; omega

private theorem zeroDevSq_finRange_sum (Q k : Nat) (hQ : 0 < Q) :
    ((List.finRange Q).map fun (q : Fin Q) =>
      let z := if (k + q.1) % Q = 0 then (Q : Int) - 1 else (-1 : Int)
      z * z).sum = (Q : Int) * ((Q : Int) - 1) := by
  let L₁ : List Nat := (List.finRange Q).map (fun q => (k + q.1) % Q)
  obtain ⟨hnodup1, hmem⟩ := addMod_finRange_props Q k hQ
  let g : Nat → Int := fun r =>
    let z := if r = 0 then (Q : Int) - 1 else (-1 : Int)
    z * z
  have hcomp : ((List.finRange Q).map fun q => g ((k + q.1) % Q)) = L₁.map g := by
    dsimp only [L₁]; rw [List.map_map]; rfl
  have hperm := sum_map_perm_eq L₁ (List.range Q) g hnodup1 List.nodup_range hmem
  change ((List.finRange Q).map fun q => g ((k + q.1) % Q)).sum = (Q : Int) * ((Q : Int) - 1)
  rw [hcomp, hperm]
  obtain ⟨Q', rfl⟩ : ∃ Q', Q = Q' + 1 := ⟨Q - 1, by omega⟩
  rw [List.range_succ_eq_map, List.map_cons, List.sum_cons]
  have hg0 : g 0 = ((Q' : Int) * (Q' : Int)) := by
    simp only [g, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    have hq : ((Q' : Int) + 1 - 1) = (Q' : Int) := by omega
    rw [hq]
  rw [hg0, List.map_map]
  have hrest : ((List.range Q').map (g ∘ Nat.succ)).sum =
      ((List.range Q').map (fun _ => (1 : Int))).sum := by
    congr 1
  rw [hrest, sum_map_int_const, List.length_range]
  have hcast : ((Q' + 1 : Nat) : Int) = (Q' : Int) + 1 := by omega
  rw [hcast]
  ring

private def zeroDev {D B Q P : Nat} (π : ProjOutcome D B Q P) (b : Fin D) : Int :=
  if ((π b).1).1 = 0 then (Q : Int) - 1 else -1

private theorem sum_zeroDev_chunk {D B Q P : Nat} (π : ProjOutcome D B Q P)
    (C : List (Fin D)) :
    (C.map (zeroDev π)).sum = (Q : Int) * (countZeroBlocks π C : Int) - (C.length : Int) := by
  induction C with
  | nil => simp [countZeroBlocks]
  | cons b t ih =>
      simp only [List.map_cons, List.sum_cons, countZeroBlocks, List.filter_cons,
        List.length_cons, zeroDev] at ih ⊢
      by_cases hb : ((π b).1).1 = 0
      · simp only [hb, ↓reduceIte, decide_true, List.length_cons, Nat.cast_add, Nat.cast_one,
          Int.mul_add, Int.mul_one]
        omega
      · simp only [hb, ↓reduceIte, decide_false, Bool.false_eq_true, Nat.cast_add, Nat.cast_one]
        omega

private theorem sum_sq_zeroDev_eq {D B Q P : Nat} (hQ : 0 < Q) (C : List (Fin D)) (hC : C.Nodup) :
    ((allProjOutcomes D B Q P).map fun π =>
      ((Q : Int) * (countZeroBlocks π C : Int) - (C.length : Int)) *
      ((Q : Int) * (countZeroBlocks π C : Int) - (C.length : Int))).sum =
      ((allProjOutcomes D B Q P).length : Int) * (C.length : Int) * ((Q : Int) - 1) := by
  let L := allProjOutcomes D B Q P
  have hexp : ∀ π : ProjOutcome D B Q P,
      ((Q : Int) * (countZeroBlocks π C : Int) - (C.length : Int)) *
      ((Q : Int) * (countZeroBlocks π C : Int) - (C.length : Int)) =
      (C.map fun b₁ => (C.map fun b₂ => zeroDev π b₁ * zeroDev π b₂).sum).sum := by
    intro π
    rw [← sum_zeroDev_chunk π C]
    clear hC
    induction C with
    | nil => simp
    | cons a t ih =>
        simp only [List.map_cons, List.sum_cons]
        have hL : (t.map fun b₂ => zeroDev π a * zeroDev π b₂).sum =
            zeroDev π a * (t.map (zeroDev π)).sum := sum_map_int_mul_const_left _ _ _
        have hR : (t.map fun b₁ => zeroDev π b₁ * zeroDev π a +
            (t.map fun b₂ => zeroDev π b₁ * zeroDev π b₂).sum).sum =
            (t.map fun b₁ => zeroDev π b₁ * zeroDev π a).sum +
            (t.map fun b₁ => (t.map fun b₂ => zeroDev π b₁ * zeroDev π b₂).sum).sum :=
          sum_map_int_add _ _ _
        have hRL : (t.map fun b₁ => zeroDev π b₁ * zeroDev π a).sum =
            (t.map (zeroDev π)).sum * zeroDev π a := by
          have h1 : (t.map fun b₁ => zeroDev π b₁ * zeroDev π a).sum =
              (t.map fun b₁ => zeroDev π a * zeroDev π b₁).sum := by
            congr 1; apply List.map_congr_left; intro _ _; ring
          rw [h1, sum_map_int_mul_const_left]; ring
        have hmul_exp : (zeroDev π a + (t.map (zeroDev π)).sum) *
            (zeroDev π a + (t.map (zeroDev π)).sum) =
            zeroDev π a * zeroDev π a + zeroDev π a * (t.map (zeroDev π)).sum +
            ((t.map (zeroDev π)).sum * zeroDev π a +
              (t.map (zeroDev π)).sum * (t.map (zeroDev π)).sum) := by ring
        rw [hmul_exp, hL, hR, hRL, ih]
  have h1 : (L.map fun π =>
      ((Q : Int) * (countZeroBlocks π C : Int) - (C.length : Int)) *
      ((Q : Int) * (countZeroBlocks π C : Int) - (C.length : Int))).sum =
      (C.map fun b₁ => (C.map fun b₂ => (L.map fun π => zeroDev π b₁ * zeroDev π b₂).sum).sum).sum := by
    have ha : (L.map fun π =>
        ((Q : Int) * (countZeroBlocks π C : Int) - (C.length : Int)) *
        ((Q : Int) * (countZeroBlocks π C : Int) - (C.length : Int))).sum =
        (L.map fun π => (C.map fun b₁ => (C.map fun b₂ => zeroDev π b₁ * zeroDev π b₂).sum).sum).sum := by
      congr 1; apply List.map_congr_left; intro π _; exact hexp π
    rw [ha, sum_map_int_swap]
    congr 1; apply List.map_congr_left; intro b₁ _
    exact sum_map_int_swap L C (fun π b₂ => zeroDev π b₁ * zeroDev π b₂)
  have hterm : ∀ b₁ b₂ : Fin D,
      (L.map fun π => zeroDev π b₁ * zeroDev π b₂).sum =
      if b₁ = b₂ then (L.length : Int) * ((Q : Int) - 1) else 0 := by
    intro b₁ b₂
    have hmulQ : (Q : Int) * (L.map fun π => zeroDev π b₁ * zeroDev π b₂).sum =
        (L.map fun π => ((List.finRange Q).map fun q =>
          zeroDev (shiftProjQ b₁ q π) b₁ * zeroDev (shiftProjQ b₁ q π) b₂).sum).sum := by
      have hconst : (Q : Int) * (L.map fun π => zeroDev π b₁ * zeroDev π b₂).sum =
          ((List.finRange Q).map fun q =>
            (L.map fun π => zeroDev (shiftProjQ b₁ q π) b₁ * zeroDev (shiftProjQ b₁ q π) b₂).sum).sum := by
        have hc : ((List.finRange Q).map fun q =>
            (L.map fun π => zeroDev (shiftProjQ b₁ q π) b₁ *
              zeroDev (shiftProjQ b₁ q π) b₂).sum).sum =
            ((List.finRange Q).map fun (_ : Fin Q) =>
              (L.map fun π => zeroDev π b₁ * zeroDev π b₂).sum).sum := by
          congr 1; apply List.map_congr_left; intro q _
          exact sum_allProj_shiftQ b₁ q (fun π => zeroDev π b₁ * zeroDev π b₂)
        rw [hc, sum_map_int_const, List.length_finRange]
      rw [hconst, sum_map_int_swap]
    by_cases heq : b₁ = b₂
    · subst heq
      simp only [↓reduceIte] at hmulQ ⊢
      have hin : ∀ π : ProjOutcome D B Q P,
          ((List.finRange Q).map fun q =>
            zeroDev (shiftProjQ b₁ q π) b₁ * zeroDev (shiftProjQ b₁ q π) b₁).sum =
          (Q : Int) * ((Q : Int) - 1) := by
        intro π
        simpa only [zeroDev, shiftProjQ, ↓reduceIte] using zeroDevSq_finRange_sum Q (π b₁).1.1 hQ
      have hsum : (L.map fun π => ((List.finRange Q).map fun q =>
          zeroDev (shiftProjQ b₁ q π) b₁ * zeroDev (shiftProjQ b₁ q π) b₁).sum).sum =
          (L.length : Int) * ((Q : Int) * ((Q : Int) - 1)) := by
        have hc : (L.map fun π => ((List.finRange Q).map fun q =>
            zeroDev (shiftProjQ b₁ q π) b₁ * zeroDev (shiftProjQ b₁ q π) b₁).sum) =
            L.map (fun _ => (Q : Int) * ((Q : Int) - 1)) :=
          List.map_congr_left (fun π _ => hin π)
        rw [hc, sum_map_int_const]
      rw [hsum] at hmulQ
      have hQ0 : (Q : Int) ≠ 0 := by omega
      have hmulQ' : (Q : Int) * (L.map fun π => zeroDev π b₁ * zeroDev π b₁).sum =
          (Q : Int) * ((L.length : Int) * ((Q : Int) - 1)) := by
        rw [hmulQ]; ring
      exact Int.eq_of_mul_eq_mul_left hQ0 hmulQ'
    · simp only [heq, ↓reduceIte] at hmulQ ⊢
      have hne2 : b₂ ≠ b₁ := Ne.symm heq
      have hin : ∀ π : ProjOutcome D B Q P,
          ((List.finRange Q).map fun q =>
            zeroDev (shiftProjQ b₁ q π) b₁ * zeroDev (shiftProjQ b₁ q π) b₂).sum = 0 := by
        intro π
        have hs2 : ∀ q : Fin Q, zeroDev (shiftProjQ b₁ q π) b₂ = zeroDev π b₂ := fun q => by
          simp only [zeroDev, shiftProjQ, hne2, ↓reduceIte]
        have hs1 : ((List.finRange Q).map fun q =>
            zeroDev (shiftProjQ b₁ q π) b₁ * zeroDev (shiftProjQ b₁ q π) b₂).sum =
            ((List.finRange Q).map fun q =>
              zeroDev (shiftProjQ b₁ q π) b₁).sum * zeroDev π b₂ := by
          have hc : ((List.finRange Q).map fun q =>
              zeroDev (shiftProjQ b₁ q π) b₁ * zeroDev (shiftProjQ b₁ q π) b₂).sum =
              ((List.finRange Q).map fun q =>
                zeroDev π b₂ * zeroDev (shiftProjQ b₁ q π) b₁).sum := by
            congr 1; apply List.map_congr_left; intro q _; rw [hs2 q, Int.mul_comm]
          rw [hc, sum_map_int_mul_const_left, Int.mul_comm]
        rw [hs1]
        have hz : ((List.finRange Q).map fun q => zeroDev (shiftProjQ b₁ q π) b₁).sum = 0 := by
          simpa only [zeroDev, shiftProjQ, ↓reduceIte] using zeroDev_finRange_sum Q (π b₁).1.1 hQ
        rw [hz, Int.zero_mul]
      have hsum : (L.map fun π => ((List.finRange Q).map fun q =>
          zeroDev (shiftProjQ b₁ q π) b₁ * zeroDev (shiftProjQ b₁ q π) b₂).sum).sum = 0 := by
        have hc : (L.map fun π => ((List.finRange Q).map fun q =>
            zeroDev (shiftProjQ b₁ q π) b₁ * zeroDev (shiftProjQ b₁ q π) b₂).sum) =
            L.map (fun _ => (0 : Int)) := List.map_congr_left (fun π _ => hin π)
        rw [hc, sum_map_int_const]; ring
      rw [hsum] at hmulQ
      rcases Int.mul_eq_zero.mp hmulQ with hQ0 | hans
      · omega
      · exact hans
  have houter : ∀ (C' : List (Fin D)), C'.Nodup → ∀ b₁ ∈ C',
      (C'.map fun b₂ => (L.map fun π => zeroDev π b₁ * zeroDev π b₂).sum).sum =
      (L.length : Int) * ((Q : Int) - 1) := by
    intro C' hC' b₁ hb₁
    have hc : ∀ (U : List (Fin D)),
        (U.map fun b₂ => (L.map fun π => zeroDev π b₁ * zeroDev π b₂).sum) =
        U.map (fun b₂ => if b₁ = b₂ then (L.length : Int) * ((Q : Int) - 1) else 0) :=
      fun U => List.map_congr_left (fun b₂ _ => hterm b₁ b₂)
    rw [hc C']
    clear hc
    induction C' with
    | nil => cases hb₁
    | cons a t ih =>
        rcases List.nodup_cons.mp hC' with ⟨hna, hnt⟩
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hb₁ with rfl | hb1t
        · simp only [↓reduceIte]
          have hzt : (t.map fun b₂ => if b₁ = b₂ then (L.length : Int) * ((Q : Int) - 1) else 0).sum = 0 := by
            have h0 : (t.map fun b₂ => if b₁ = b₂ then (L.length : Int) * ((Q : Int) - 1) else 0) =
                t.map (fun _ => (0 : Int)) :=
              List.map_congr_left (fun b₂ hb₂ => by
                have hne : b₁ ≠ b₂ := fun h => hna (h ▸ hb₂)
                simp [hne])
            rw [h0, sum_map_int_const]; ring
          omega
        · have hne : b₁ ≠ a := fun h => hna (h ▸ hb1t)
          have hne' : (if b₁ = a then (L.length : Int) * ((Q : Int) - 1) else 0) = 0 := by
            simp [hne]
          rw [hne', Int.zero_add]
          exact ih hnt hb1t
  rw [h1]
  have hc2 : (C.map fun b₁ => (C.map fun b₂ => (L.map fun π => zeroDev π b₁ * zeroDev π b₂).sum).sum) =
      C.map (fun _ => (L.length : Int) * ((Q : Int) - 1)) :=
    List.map_congr_left (fun b₁ hb₁ => houter C hC b₁ hb₁)
  rw [hc2, sum_map_int_const]
  ring

/-- Projections failing chunk survival (`2 * Q * countZeroBlocks π C ≤ C.length`) on at least
one chunk `C ∈ chunks`. -/
def badChunkZeros {D B Q P : Nat} (chunks : List (List (Fin D))) : List (ProjOutcome D B Q P) :=
  chunks.flatMap fun C =>
    (allProjOutcomes D B Q P).filter fun π =>
      decide (2 * Q * countZeroBlocks π C ≤ C.length)

/-- Pure-`Int` Chebyshev chunk survival bound: if every `C ∈ chunks` has `C.Nodup`, `Cmin ≤ C.length`,
`0 < Cmin`, `0 < Q`, and `16 * chunks.length * Q ≤ Cmin`, then at most `1/4` of all projections
fail in `badChunkZeros`. -/
theorem badChunkZeros_length_le {D B Q P Cmin : Nat} (hQ : 0 < Q) (hCmin : 0 < Cmin)
    (chunks : List (List (Fin D)))
    (hChunks : ∀ C ∈ chunks, C.Nodup ∧ Cmin ≤ C.length)
    (hCount : 16 * chunks.length * Q ≤ Cmin) :
    4 * (badChunkZeros (D := D) (B := B) (Q := Q) (P := P) chunks).length ≤
      (allProjOutcomes D B Q P).length := by
  let L := allProjOutcomes D B Q P
  have hsingle : ∀ C ∈ chunks,
      C.length * ((L.filter fun π => decide (2 * Q * countZeroBlocks π C ≤ C.length)).length) ≤
        4 * (Q - 1) * L.length := by
    intro C hC
    obtain ⟨hNodup, hlen_ge⟩ := hChunks C hC
    have hlen_pos : 0 < C.length := Nat.lt_of_lt_of_le hCmin hlen_ge
    let badC := L.filter fun π => decide (2 * Q * countZeroBlocks π C ≤ C.length)
    let g : ProjOutcome D B Q P → Int := fun π =>
      ((Q : Int) * (countZeroBlocks π C : Int) - (C.length : Int)) *
      ((Q : Int) * (countZeroBlocks π C : Int) - (C.length : Int))
    have hnonneg : ∀ π : ProjOutcome D B Q P, 0 ≤ g π := fun π => by
      dsimp only [g]
      by_cases hx : 0 ≤ (Q : Int) * (countZeroBlocks π C : Int) - (C.length : Int)
      · exact Int.mul_nonneg hx hx
      · have hneg : 0 ≤ -((Q : Int) * (countZeroBlocks π C : Int) - (C.length : Int)) := by omega
        rw [← Int.neg_mul_neg]
        exact Int.mul_nonneg hneg hneg
    have hsub_sum : (badC.map g).sum ≤ (L.map g).sum := by
      clear hNodup hlen_ge hlen_pos hChunks hCount
      dsimp only [badC]
      induction L with
      | nil => simp
      | cons π t ih =>
          by_cases hp : decide (2 * Q * countZeroBlocks π C ≤ C.length) = true
          · simp only [List.filter_cons, hp, ↓reduceIte, List.map_cons, List.sum_cons]
            exact Int.add_le_add_left ih _
          · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.map_cons,
              List.sum_cons]
            have h0 := hnonneg π
            omega
    have hlow : (badC.length : Int) * ((C.length : Int) * (C.length : Int)) ≤
        4 * (badC.map g).sum := by
      have each : ∀ π ∈ badC, (C.length : Int) * (C.length : Int) ≤ 4 * g π := by
        intro π hπ
        have hpred : 2 * Q * countZeroBlocks π C ≤ C.length :=
          decide_eq_true_iff.mp (List.mem_filter.mp hπ).2
        have hpred' : ((2 * Q * countZeroBlocks π C : Nat) : Int) ≤ (C.length : Int) :=
          Int.ofNat_le.mpr hpred
        have hc2 : ((2 * Q * countZeroBlocks π C : Nat) : Int) =
            2 * ((Q : Int) * (countZeroBlocks π C : Int)) := by
          rw [Nat.cast_mul, Nat.cast_mul]; exact Int.mul_assoc 2 (Q : Int) (countZeroBlocks π C : Int)
        rw [hc2] at hpred'
        have hlin : (C.length : Int) ≤
            2 * ((C.length : Int) - (Q : Int) * (countZeroBlocks π C : Int)) := by omega
        have hsq : 4 * g π =
            (2 * ((C.length : Int) - (Q : Int) * (countZeroBlocks π C : Int))) *
            (2 * ((C.length : Int) - (Q : Int) * (countZeroBlocks π C : Int))) := by
          dsimp only [g]; ring
        rw [hsq]
        exact Int.mul_le_mul hlin hlin (by omega) (by omega)
      have hgen : ∀ (bs : List (ProjOutcome D B Q P)),
          (∀ π ∈ bs, (C.length : Int) * (C.length : Int) ≤ 4 * g π) →
          (bs.length : Int) * ((C.length : Int) * (C.length : Int)) ≤ 4 * (bs.map g).sum := by
        intro bs hbs
        induction bs with
        | nil => simp
        | cons π t ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have e1 := hbs π List.mem_cons_self
            have iht := ih (fun x hx => hbs x (List.mem_cons_of_mem _ hx))
            have h1 : (((t.length + 1 : Nat) : Int)) * ((C.length : Int) * (C.length : Int)) =
                (C.length : Int) * (C.length : Int) +
                (t.length : Int) * ((C.length : Int) * (C.length : Int)) := by
              rw [Nat.cast_add, Nat.cast_one, Int.add_mul, Int.one_mul, Int.add_comm]
            rw [h1]
            omega
      exact hgen badC each
    have hvar := sum_sq_zeroDev_eq (D := D) (B := B) (Q := Q) (P := P) hQ C hNodup
    change (L.map g).sum = (L.length : Int) * (C.length : Int) * ((Q : Int) - 1) at hvar
    have hInt : (badC.length : Int) * ((C.length : Int) * (C.length : Int)) ≤
        (4 * ((Q : Int) - 1) * (L.length : Int)) * (C.length : Int) := by
      have h1 : 4 * (badC.map g).sum ≤ 4 * (L.map g).sum :=
        Int.mul_le_mul_of_nonneg_left hsub_sum (by omega)
      rw [hvar] at h1
      have hr : 4 * ((L.length : Int) * (C.length : Int) * ((Q : Int) - 1)) =
          (4 * ((Q : Int) - 1) * (L.length : Int)) * (C.length : Int) := by ring
      omega
    have hCancel : (badC.length : Int) * (C.length : Int) ≤
        4 * ((Q : Int) - 1) * (L.length : Int) := by
      have hpos : (0 : Int) < (C.length : Int) := by omega
      have hrew : (badC.length : Int) * ((C.length : Int) * (C.length : Int)) =
          ((badC.length : Int) * (C.length : Int)) * (C.length : Int) := by ring
      rw [hrew] at hInt
      exact Int.le_of_mul_le_mul_right hInt hpos
    have hQge : ((Q - 1 : Nat) : Int) = (Q : Int) - 1 := by omega
    rw [← Int.ofNat_le, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hQge]
    rw [Int.mul_comm (C.length : Int)]
    exact hCancel
  have hsum : Cmin * (badChunkZeros (D := D) (B := B) (Q := Q) (P := P) chunks).length ≤
      4 * chunks.length * (Q - 1) * L.length := by
    dsimp only [badChunkZeros]
    rw [flatMap_length_sum]
    clear hCount
    induction chunks with
    | nil => simp
    | cons C t ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hClen := (hChunks C List.mem_cons_self).2
        have hs := hsingle C List.mem_cons_self
        have hcm : Cmin * (L.filter fun π => decide (2 * Q * countZeroBlocks π C ≤ C.length)).length ≤
            4 * (Q - 1) * L.length :=
          Nat.le_trans (Nat.mul_le_mul_right _ hClen) hs
        have iht := ih (fun C' hC' => hChunks C' (List.mem_cons_of_mem _ hC'))
          (fun C' hC' => hsingle C' (List.mem_cons_of_mem _ hC'))
        have hmul1 : Cmin * ((L.filter fun π => decide (2 * Q * countZeroBlocks π C ≤ C.length)).length +
            (t.map fun C => (L.filter fun π => decide (2 * Q * countZeroBlocks π C ≤ C.length)).length).sum) =
            Cmin * (L.filter fun π => decide (2 * Q * countZeroBlocks π C ≤ C.length)).length +
            Cmin * (t.map fun C => (L.filter fun π => decide (2 * Q * countZeroBlocks π C ≤ C.length)).length).sum := by
          ring
        have hmul2 : 4 * (t.length + 1) * (Q - 1) * L.length =
            4 * (Q - 1) * L.length + 4 * t.length * (Q - 1) * L.length := by ring
        rw [hmul1, hmul2]
        exact Nat.add_le_add hcm iht
  have hFin : Cmin * (4 * (badChunkZeros (D := D) (B := B) (Q := Q) (P := P) chunks).length) ≤
      Cmin * L.length := by
    calc Cmin * (4 * (badChunkZeros (D := D) (B := B) (Q := Q) (P := P) chunks).length)
        = 4 * (Cmin * (badChunkZeros (D := D) (B := B) (Q := Q) (P := P) chunks).length) := by ring
      _ ≤ 4 * (4 * chunks.length * (Q - 1) * L.length) := Nat.mul_le_mul_left 4 hsum
      _ = (16 * chunks.length * (Q - 1)) * L.length := by ring
      _ ≤ (16 * chunks.length * Q) * L.length := by
          apply Nat.mul_le_mul_right
          apply Nat.mul_le_mul_left
          omega
      _ ≤ Cmin * L.length := Nat.mul_le_mul_right _ hCount
  exact Nat.le_of_mul_le_mul_left hFin hCmin

private theorem mul_sum_map_le {α : Type} (c M : Nat) (l : List α) (f : α → Nat)
    (hf : ∀ a ∈ l, c * f a ≤ M) : c * (l.map f).sum ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      rw [Nat.mul_add]
      exact Nat.le_trans
        (Nat.add_le_add (hf a List.mem_cons_self)
          (ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))))
        (by rw [Nat.add_comm])

/-- **Simultaneous Håstad Family Switching & Chunk Survival (`R⁺` / `R⁻`):**
For any width-`≤ w` family `Fs : List (SplitDNF D B)` and `Nodup` chunk family `chunks` of minimum
size `Cmin`, under the union-bound and chunk-survival hypotheses there exists a projection `π`
hitting `0` in every block, leaving `> C.length / (2 * Q)` surviving variables in every chunk,
and collapsing every `F ∈ Fs` to a height-`≤ s` `BlockDT D Bool`. -/
theorem hastad_family_switch_and_survive {D B w s tHit Cmin : Nat}
    (isPos : Bool) (hw : 1 ≤ w) (hs : 2 ≤ s) (hCmin : 0 < Cmin)
    (Fs : List (SplitDNF D B)) (hFs : ∀ F ∈ Fs, IsSplitWidthDNF w F)
    (hFsLen : Fs.length ≤ 2 ^ s)
    (hD : 4 * D ≤ 2 ^ tHit) (hB : (16 * w) * tHit ≤ B)
    (chunks : List (List (Fin D))) (hChunks : ∀ C ∈ chunks, C.Nodup ∧ Cmin ≤ C.length)
    (hCount : 16 * chunks.length * (32 * w + 1) ≤ Cmin) :
    let Q := 32 * w + 1
    let P := 16 * w + 1
    ∃ π : ProjOutcome D B Q P,
      (∀ b : Fin D, ∃ j : Fin B, ((π b).2 j).1 = 0) ∧
      (∀ C ∈ chunks, C.length < 2 * Q * countZeroBlocks π C) ∧
      (∀ F ∈ Fs, (switchOne isPos s F π).height ≤ s ∧
        ∀ y : Fin D → Bool,
          (switchOne isPos s F π).eval y = evalSplitDNF (evalProjVar isPos π y) F) := by
  intro Q P
  let L := allProjOutcomes D B Q P
  let badF := Fs.flatMap fun F =>
    L.filter fun π =>
      (buildCDT (cleanSplitDNF (if isPos then F else flipSplitDNF F)) π s (fun _ => none)).isNone
  let badH := badHitBlocks D B Q P
  let badC := badChunkZeros (D := D) (B := B) (Q := Q) (P := P) chunks
  have hbadF_each : ∀ F ∈ Fs,
      9 * 2 ^ s * (L.filter fun π =>
        (buildCDT (cleanSplitDNF (if isPos then F else flipSplitDNF F)) π s
          (fun _ => none)).isNone).length ≤ L.length := by
    intro F hF
    cases isPos with
    | true => exact badPos_length_le hw hs F (hFs F hF)
    | false => exact badPos_length_le hw hs (flipSplitDNF F) (isSplitWidthDNF_flipSplitDNF (hFs F hF))
  have hbadF : 9 * badF.length ≤ L.length := by
    have hsum : 9 * 2 ^ s * badF.length ≤ Fs.length * L.length := by
      dsimp only [badF]
      rw [flatMap_length_sum]
      exact mul_sum_map_le (9 * 2 ^ s) L.length Fs
        (fun F => (L.filter fun π =>
          (buildCDT (cleanSplitDNF (if isPos then F else flipSplitDNF F)) π s
            (fun _ => none)).isNone).length)
        hbadF_each
    have h9 : 2 ^ s * (9 * badF.length) ≤ 2 ^ s * L.length := by
      calc 2 ^ s * (9 * badF.length) = 9 * 2 ^ s * badF.length := by ring
        _ ≤ Fs.length * L.length := hsum
        _ ≤ 2 ^ s * L.length := Nat.mul_le_mul_right _ hFsLen
    exact Nat.le_of_mul_le_mul_left h9 (Nat.two_pow_pos s)
  have hbadH : 4 * badH.length ≤ L.length := badHitBlocks_length_le hw hD hB
  have hbadC : 4 * badC.length ≤ L.length :=
    badChunkZeros_length_le (Nat.succ_pos _) hCmin chunks hChunks hCount
  have hLpos : 0 < L.length := by
    dsimp only [L]; rw [allProjOutcomes_length]
    exact Nat.pow_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos _)))
  let allBad := badF ++ badH ++ badC
  have hall_le : allBad.length ≤ badF.length + badH.length + badC.length := by
    dsimp only [allBad]; simp only [List.length_append]; omega
  have hall_lt : allBad.length < L.length := by omega
  have hex : ∃ π ∈ L, π ∉ allBad := by
    by_contra hnone
    have hsub : ∀ π ∈ L, π ∈ allBad.dedup := fun π hπ => by
      by_contra hna
      exact hnone ⟨π, hπ, fun hm => hna (List.mem_dedup.mpr hm)⟩
    have hle := nodup_length_le_of_inj (allProjOutcomes_nodup D B Q P) (List.nodup_dedup allBad)
      id hsub (fun _ _ _ _ h => h)
    have hdl : allBad.dedup.length ≤ allBad.length := (List.dedup_sublist allBad).length_le
    change L.length ≤ allBad.dedup.length at hle
    omega
  rcases hex with ⟨π, _, hnot⟩
  have hnotF : π ∉ badF := fun h => hnot (List.mem_append_left _ (List.mem_append_left _ h))
  have hnotH : π ∉ badH := fun h => hnot (List.mem_append_left _ (List.mem_append_right _ h))
  have hnotC : π ∉ badC := fun h => hnot (List.mem_append_right _ h)
  refine ⟨π, ?_, ?_, ?_⟩
  · intro b
    by_contra hmiss
    have hm : ∀ j : Fin B, ((π b).2 j).1 ≠ 0 := fun j hj => hmiss ⟨j, hj⟩
    apply hnotH
    dsimp only [badH, badHitBlocks]
    rw [List.mem_flatMap]
    exact ⟨b, List.mem_finRange _, List.mem_filter.mpr
      ⟨mem_allProjOutcomes D B Q P π, decide_eq_true_iff.mpr hm⟩⟩
  · intro C hC
    by_contra hmiss
    have hle : 2 * Q * countZeroBlocks π C ≤ C.length := Nat.le_of_not_lt hmiss
    apply hnotC
    dsimp only [badC, badChunkZeros]
    rw [List.mem_flatMap]
    exact ⟨C, hC, List.mem_filter.mpr ⟨mem_allProjOutcomes D B Q P π, decide_eq_true_iff.mpr hle⟩⟩
  · intro F hF
    apply switchOne_spec
    by_contra hnone
    have hnone_true : (buildCDT (cleanSplitDNF (if isPos then F else flipSplitDNF F))
        π s (fun _ => none)).isNone = true := by
      cases h : (buildCDT (cleanSplitDNF (if isPos then F else flipSplitDNF F))
          π s (fun _ => none)).isNone with
      | true => rfl
      | false => exact False.elim (hnone h)
    apply hnotF
    dsimp only [badF]
    rw [List.mem_flatMap]
    exact ⟨F, hF, List.mem_filter.mpr ⟨mem_allProjOutcomes D B Q P π, hnone_true⟩⟩

/-! ## Section 2: Parameterized `d`-Layer Relativized Sipser Coordinates & Hierarchy Formulas -/

/-- Local helper: exact bit-length of `2 ^ b - 1`. -/
theorem bitLen_pow2_sub_one_loc : ∀ b : Nat, bitLen (2 ^ b - 1) = b
  | 0 => by simp [bitLen_zero]
  | b + 1 => by
      have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
      have h1 : 2 ^ (b + 1) - 1 = 2 * (2 ^ b - 1) + 1 := by
        rw [Nat.pow_succ']; omega
      rw [h1, bitLen_pos (by omega)]
      have hdiv : (2 * (2 ^ b - 1) + 1) / 2 = 2 ^ b - 1 := by omega
      rw [hdiv, bitLen_pow2_sub_one_loc b]

/-- Bit-length-doubling predecessor `relPredTerm (relSmashTerm t 2)`: maps `2^b - 1` (`1 ≤ b`)
to `2^(2*b) - 1`. -/
def dblTerm {ctx : Nat} (t : RelPV1Term ctx) : RelPV1Term ctx :=
  relPredTerm (relSmashTerm t (relS0Term relOneTerm))

/-- `k`-fold iteration of `dblTerm`, mapping `x = 2^m - 1` (`1 ≤ m`) to `2^(2^k * m) - 1`. -/
def iterDblTerm : Nat → {ctx : Nat} → RelPV1Term ctx → RelPV1Term ctx
  | 0, _, t => t
  | k + 1, _, t => dblTerm (iterDblTerm k t)

/-- Evaluation of `dblTerm` on `2^b - 1` (`1 ≤ b`). -/
theorem evalRelTerm_dblTerm (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) (t : RelPV1Term ctx)
    {b : Nat} (_hb : 1 ≤ b) (ht : evalRelTerm α ρ t = 2 ^ b - 1) :
    evalRelTerm α ρ (dblTerm t) = 2 ^ (2 * b) - 1 := by
  dsimp only [dblTerm]
  rw [evalRelTerm_pred, evalRelTerm_smash, evalRelTerm_s0, evalRelTerm_one, ht]
  dsimp only [smash]
  rw [bitLen_pow2_sub_one_loc b]
  have h2 : bitLen (2 * 1) = 2 := by
    have h1 : bitLen 2 = 2 := by
      rw [bitLen_pos (by omega), show (2 : Nat) / 2 = 1 by omega, bitLen_pos (by omega),
        show (1 : Nat) / 2 = 0 by omega, bitLen_zero]
    simpa using h1
  rw [h2, Nat.mul_comm b 2]

/-- Evaluation of `iterDblTerm k t` when `t` evaluates to `2^m - 1` (`1 ≤ m`). -/
theorem evalRelTerm_iterDblTerm (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (t : RelPV1Term ctx) {m : Nat} (hm : 1 ≤ m) (ht : evalRelTerm α ρ t = 2 ^ m - 1) :
    ∀ k : Nat, evalRelTerm α ρ (iterDblTerm k t) = 2 ^ (2 ^ k * m) - 1
  | 0 => by simpa [iterDblTerm] using ht
  | k + 1 => by
      dsimp only [iterDblTerm]
      have hpos : 1 ≤ 2 ^ k * m := Nat.mul_pos (Nat.two_pow_pos k) hm
      rw [evalRelTerm_dblTerm α ρ (iterDblTerm k t) hpos (evalRelTerm_iterDblTerm α ρ t hm ht k)]
      have hexp : 2 * (2 ^ k * m) = 2 ^ (k + 1) * m := by rw [Nat.pow_succ']; ring
      rw [hexp]

/-- Renaming commutes with `dblTerm`. -/
@[simp] theorem dblTerm_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (t : RelPV1Term c₁) :
    (dblTerm t).rename r = dblTerm (t.rename r) := by
  dsimp only [dblTerm, relPredTerm, relSmashTerm, relS0Term, relOneTerm, relZeroTerm,
    RelPV1Term.rename]
  congr 1; funext j
  have hj : j = 0 := Subsingleton.elim j 0; subst hj
  congr 1; funext q
  cases q using Fin.cases with
  | zero => rfl
  | succ s =>
      have hs : s = 0 := Subsingleton.elim s 0; subst hs
      have hne : (Fin.succ (0 : Fin 1)).1 ≠ 0 := by decide
      simp only [relVec2, vec2, hne, ↓reduceIte]
      have hsub1 : ∀ {k : Nat} (f₁ f₂ : Fin 1 → RelPV1Term k),
          f₁ 0 = f₂ 0 → f₁ = f₂ := fun f₁ f₂ h => funext fun a => by
        rw [Subsingleton.elim a 0]; exact h
      have hsub0 : ∀ {k : Nat} (f₁ f₂ : Fin 0 → RelPV1Term k), f₁ = f₂ := fun f₁ f₂ =>
        funext fun z => Fin.elim0 z
      apply congrArg (RelPV1Term.app RelPV1Func.s0)
      apply hsub1
      apply congrArg (RelPV1Term.app RelPV1Func.s1)
      apply hsub1
      apply congrArg (RelPV1Term.app (RelPV1Func.zero 0))
      exact hsub0 _ _

/-- Renaming commutes with `iterDblTerm`. -/
@[simp] theorem iterDblTerm_rename : ∀ (k : Nat) {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (t : RelPV1Term c₁), (iterDblTerm k t).rename r = iterDblTerm k (t.rename r)
  | 0, _, _, _, _ => rfl
  | k + 1, _, _, r, t => by
      simp only [iterDblTerm, dblTerm_rename, iterDblTerm_rename k r t]

/-- Equal-width `pairNat` packing of a vector `Fin n → Nat` (right-nested, `0` at `n = 0`). -/
def packFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => pairNat (f 0) (packFin n (fun j => f j.succ))

/-- Equal-width `pairNat` unpacking of `n` entries from `q : Nat`. -/
def unpackFin : (n : Nat) → Nat → Fin n → Nat
  | 0, _, _ => 0
  | n + 1, q, i => Fin.cases (fstNat q) (unpackFin n (sndNat q)) i

/-- `unpackFin` recovers `packFin` entrywise. -/
@[simp] theorem unpackFin_packFin : ∀ (n : Nat) (f : Fin n → Nat) (i : Fin n),
    unpackFin n (packFin n f) i = f i
  | 0, _, i => Fin.elim0 i
  | n + 1, f, i => by
      cases i using Fin.cases with
      | zero => simp [unpackFin, packFin, fstNat_pairNat]
      | succ j =>
          dsimp only [unpackFin, packFin]
          rw [Fin.cases_succ, sndNat_pairNat, unpackFin_packFin n]

/-- Syntactic `RelPV1Term` version of `packFin`. -/
def relPackFin {ctx : Nat} : (n : Nat) → (Fin n → RelPV1Term ctx) → RelPV1Term ctx
  | 0, _ => relZeroTerm
  | n + 1, args => relPairTerm (args 0) (relPackFin n (fun j => args j.succ))

/-- Evaluation of `relPackFin` matches `packFin`. -/
@[simp] theorem evalRelTerm_relPackFin (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ (n : Nat) (args : Fin n → RelPV1Term ctx),
      evalRelTerm α ρ (relPackFin n args) = packFin n (fun j => evalRelTerm α ρ (args j))
  | 0, _ => rfl
  | n + 1, args => by
      simp only [relPackFin, evalRelTerm_pair, packFin, evalRelTerm_relPackFin α ρ n]

/-- Parameterized leaf fanout vector for a `d`-layer Sipser oracle with `rowCount` rows,
column fanout `2 ^ (4 * m)`, and inner layer fanouts `W k = 2 ^ (2 ^ (k + 3) * m)`. -/
def sipserDimFan (d m rowCount : Nat) (j : Fin (d + 2)) : Nat :=
  match j.1 with
  | 0 => rowCount
  | 1 => 2 ^ (4 * m)
  | k + 2 => 2 ^ (2 ^ (k + 3) * m)

/-- Positivity of `sipserDimFan` whenever `1 ≤ rowCount`. -/
theorem sipserDimFan_pos {d m rowCount : Nat} (hR : 0 < rowCount) (j : Fin (d + 2)) :
    0 < sipserDimFan d m rowCount j := by
  dsimp only [sipserDimFan]
  cases j.1 with
  | zero => exact hR
  | succ j' =>
      cases j' with
      | zero => exact Nat.two_pow_pos _
      | succ _ => exact Nat.two_pow_pos _

/-- Computable decoder extracting canonical bounded Sipser coordinates `(Fin (sipserDimFan j))`
from an arbitrary oracle query `q : Nat`, returning `none` if `q` is not a canonical `packFin`
encoding within bounds. -/
def decodeSipserCoord (d m rowCount : Nat) (q : Nat) :
    Option (∀ j : Fin (d + 2), Fin (sipserDimFan d m rowCount j)) :=
  let raw := unpackFin (d + 2) q
  if _hpack : q = packFin (d + 2) raw then
    if hbd : ∀ j : Fin (d + 2), raw j < sipserDimFan d m rowCount j then
      some (fun j => ⟨raw j, hbd j⟩)
    else none
  else none

/-- `decodeSipserCoord` recovers canonical packed Sipser coordinates exactly. -/
@[simp] theorem decodeSipserCoord_packFin (d m rowCount : Nat)
    (v : ∀ j : Fin (d + 2), Fin (sipserDimFan d m rowCount j)) :
    decodeSipserCoord d m rowCount (packFin (d + 2) (fun j => (v j).1)) = some v := by
  dsimp only [decodeSipserCoord]
  have hraw : unpackFin (d + 2) (packFin (d + 2) (fun j => (v j).1)) = (fun j => (v j).1) :=
    funext (unpackFin_packFin (d + 2) _)
  have hp : packFin (d + 2) (fun j => (v j).1) =
      packFin (d + 2) (unpackFin (d + 2) (packFin (d + 2) (fun j => (v j).1))) := by
    rw [hraw]
  have hbd : ∀ j : Fin (d + 2),
      unpackFin (d + 2) (packFin (d + 2) (fun j => (v j).1)) j < sipserDimFan d m rowCount j := by
    intro j; rw [hraw]; exact (v j).2
  split_ifs
  congr 1; funext j; exact Fin.ext (by dsimp only; rw [hraw])

/-- Constructive oracle induced by a Boolean assignment `v` over canonical Sipser coordinates. -/
def sipserOracleOf (d m rowCount : Nat)
    (v : (∀ j : Fin (d + 2), Fin (sipserDimFan d m rowCount j)) → Bool) : Oracle :=
  fun q => match decodeSipserCoord d m rowCount q with
    | none => 0
    | some cs => if v cs then 1 else 0

/-- `sipserOracleOf` takes values in `{0, 1}` on every query. -/
theorem sipserOracleOf_le_one (d m rowCount : Nat)
    (v : (∀ j : Fin (d + 2), Fin (sipserDimFan d m rowCount j)) → Bool) (q : Nat) :
    sipserOracleOf d m rowCount v q ≤ 1 := by
  dsimp only [sipserOracleOf]
  cases hd : decodeSipserCoord d m rowCount q with
  | none => exact Nat.zero_le 1
  | some cs => simp only; cases v cs <;> decide

/-- Every `rem`-layer alternating Sipser quantifier gate starting with `∀` when `isAll = true`
(or `∃` when `isAll = false`), with `nextIdx` tracking the coordinate layer index
(`W_k = iterDblTerm (k + 3) tRoot`). -/
def sipserSubGate (nextIdx : Nat) : (rem : Nat) → (isAll : Bool) → {ctx : Nat} →
    RelPV1Term ctx → (Fin (nextIdx + 2) → RelPV1Term ctx) → RelBussForm ctx
  | 0, _, _, _, args =>
      .eq (relOracleTerm relOneTerm (relPackFin (nextIdx + 2) args)) relOneTerm
  | rem + 1, isAll, _, tRoot, args =>
      let bd := iterDblTerm (nextIdx + 3) tRoot
      let tRoot' := tRoot.rename Fin.succ
      let args' : Fin (nextIdx + 3) → RelPV1Term (_ + 1) :=
        Fin.snoc (fun j => (args j).rename Fin.succ) (RelPV1Term.var 0)
      let body := sipserSubGate (nextIdx + 1) rem (!isAll) tRoot' args'
      if isAll then .allB bd body else .exB bd body

/-- Syntactic classification of `sipserSubGate`: for `1 ≤ rem`, `isAll = true` gives
`IsRelPiKb rem = true` and `IsRelSigmaKb rem = false`, and `isAll = false` gives
`IsRelSigmaKb rem = true` and `IsRelPiKb rem = false`. -/
theorem sipserSubGate_class : ∀ (rem nextIdx : Nat) (isAll : Bool) {ctx : Nat}
    (tRoot : RelPV1Term ctx) (args : Fin (nextIdx + 2) → RelPV1Term ctx),
    (rem = 0 →
      IsRelSigmaKb 0 (sipserSubGate nextIdx rem isAll tRoot args) = true ∧
      IsRelPiKb 0 (sipserSubGate nextIdx rem isAll tRoot args) = true) ∧
    (1 ≤ rem → isAll = true →
      IsRelPiKb rem (sipserSubGate nextIdx rem isAll tRoot args) = true ∧
      IsRelSigmaKb rem (sipserSubGate nextIdx rem isAll tRoot args) = false) ∧
    (1 ≤ rem → isAll = false →
      IsRelSigmaKb rem (sipserSubGate nextIdx rem isAll tRoot args) = true ∧
      IsRelPiKb rem (sipserSubGate nextIdx rem isAll tRoot args) = false)
  | 0, nextIdx, isAll, ctx, tRoot, args => by
      refine ⟨fun _ => ⟨rfl, rfl⟩, fun h _ => by omega, fun h _ => by omega⟩
  | rem + 1, nextIdx, isAll, ctx, tRoot, args => by
      have ih_t := sipserSubGate_class rem (nextIdx + 1) (!isAll)
        (tRoot.rename Fin.succ)
        (Fin.snoc (fun j => (args j).rename Fin.succ) (RelPV1Term.var 0) :
          Fin (nextIdx + 3) → RelPV1Term (ctx + 1))
      refine ⟨fun h => False.elim (Nat.succ_ne_zero rem h), ?_, ?_⟩
      · intro _ his
        subst his
        simp only [sipserSubGate, ↓reduceIte]
        cases rem with
        | zero => exact ⟨rfl, rfl⟩
        | succ r =>
            have ihF := ih_t.2.2 (Nat.succ_pos r) rfl
            refine ⟨?_, ?_⟩
            · rw [isRelPiKb_allB_succ_eq]
              exact isRelPiKb_succ_of_isRelSigmaKb (r + 1) ihF.1
            · exact ihF.2
      · intro _ his
        subst his
        simp only [sipserSubGate, Bool.false_eq_true, ↓reduceIte]
        cases rem with
        | zero => exact ⟨rfl, rfl⟩
        | succ r =>
            have ihT := ih_t.2.1 (Nat.succ_pos r) rfl
            refine ⟨?_, ?_⟩
            · rw [isRelSigmaKb_exB_succ_eq]
              exact isRelSigmaKb_succ_of_isRelPiKb (r + 1) ihT.1
            · exact ihT.2

/-- Pure `Bool` evaluation of the `(d - nextIdx)`-layer Sipser tree on concrete oracle
`α` and prefix coordinates. -/
def evalSipserSubGate (α : Oracle) (nextIdx : Nat) : (rem : Nat) → (isAll : Bool) →
    Nat → (Fin (nextIdx + 2) → Nat) → Bool
  | 0, _, _, args => decide (Nat.min (α (packFin (nextIdx + 2) args)) 1 = 1)
  | rem + 1, isAll, rVal, args =>
      let bd := 2 ^ (2 ^ (nextIdx + 3) * bitLen rVal) - 1
      let step := fun z => evalSipserSubGate α (nextIdx + 1) rem (!isAll) rVal (Fin.snoc args z)
      if isAll then (List.range (bd + 1)).all step else (List.range (bd + 1)).any step

/-- `RelSat` of `sipserSubGate` matches `evalSipserSubGate` whenever `tRoot` evaluates to `2^m - 1`
(`1 ≤ m`). -/
theorem relSat_sipserSubGate_iff (α : Oracle) :
    ∀ (rem nextIdx : Nat) (isAll : Bool) {ctx : Nat} (ρ : Fin ctx → Nat)
      (tRoot : RelPV1Term ctx) (args : Fin (nextIdx + 2) → RelPV1Term ctx) {m : Nat},
      1 ≤ m → evalRelTerm α ρ tRoot = 2 ^ m - 1 →
      (RelSat α ρ (sipserSubGate nextIdx rem isAll tRoot args) ↔
        evalSipserSubGate α nextIdx rem isAll (2 ^ m - 1)
          (fun j => evalRelTerm α ρ (args j)) = true)
  | 0, nextIdx, isAll, ctx, ρ, tRoot, args, m, hm, ht => by
      simp only [sipserSubGate, RelSat, evalRelTerm_oracle, evalRelTerm_one,
        evalRelTerm_relPackFin, evalSipserSubGate, decide_eq_true_eq]
  | rem + 1, nextIdx, isAll, ctx, ρ, tRoot, args, m, hm, ht => by
      have hbd : evalRelTerm α ρ (iterDblTerm (nextIdx + 3) tRoot) =
          2 ^ (2 ^ (nextIdx + 3) * m) - 1 :=
        evalRelTerm_iterDblTerm α ρ tRoot hm ht (nextIdx + 3)
      have hbd2 : 2 ^ (2 ^ (nextIdx + 3) * bitLen (2 ^ m - 1)) - 1 =
          2 ^ (2 ^ (nextIdx + 3) * m) - 1 := by
        rw [bitLen_pow2_sub_one_loc m]
      let args' : Fin (nextIdx + 3) → RelPV1Term (ctx + 1) :=
        Fin.snoc (fun j => (args j).rename Fin.succ) (RelPV1Term.var 0)
      cases isAll with
      | true =>
          simp only [sipserSubGate, ↓reduceIte, RelSat, evalSipserSubGate, hbd2, hbd]
          rw [List.all_eq_true]
          constructor
          · intro h z hz
            rw [List.mem_range] at hz
            have hrz := h z (by omega)
            have ht' : evalRelTerm α (consEnv z ρ) (tRoot.rename Fin.succ) = 2 ^ m - 1 := by
              simpa [evalRelTerm_weaken] using ht
            have hih := (relSat_sipserSubGate_iff α rem (nextIdx + 1) false (consEnv z ρ)
              (tRoot.rename Fin.succ) args' hm ht').mp hrz
            have hev : (fun j => evalRelTerm α (consEnv z ρ) (args' j)) =
                Fin.snoc (fun j => evalRelTerm α ρ (args j)) z := by
              funext j; cases j using Fin.lastCases with
              | last => simp [args', evalRelTerm]
              | cast j' => simp [args', Fin.snoc_castSucc, evalRelTerm_weaken]
            simpa [hev] using hih
          · intro h z hz
            have h' := h z (List.mem_range.mpr (by omega))
            have ht' : evalRelTerm α (consEnv z ρ) (tRoot.rename Fin.succ) = 2 ^ m - 1 := by
              simpa [evalRelTerm_weaken] using ht
            have hev : (fun j => evalRelTerm α (consEnv z ρ) (args' j)) =
                Fin.snoc (fun j => evalRelTerm α ρ (args j)) z := by
              funext j; cases j using Fin.lastCases with
              | last => simp [args', evalRelTerm]
              | cast j' => simp [args', Fin.snoc_castSucc, evalRelTerm_weaken]
            rw [← hev] at h'
            exact (relSat_sipserSubGate_iff α rem (nextIdx + 1) false (consEnv z ρ)
              (tRoot.rename Fin.succ) args' hm ht').mpr h'
      | false =>
          simp only [sipserSubGate, Bool.false_eq_true, ↓reduceIte, RelSat, evalSipserSubGate, hbd2, hbd]
          rw [List.any_eq_true]
          constructor
          · rintro ⟨z, hz, hrz⟩
            refine ⟨z, List.mem_range.mpr (by omega), ?_⟩
            have ht' : evalRelTerm α (consEnv z ρ) (tRoot.rename Fin.succ) = 2 ^ m - 1 := by
              simpa [evalRelTerm_weaken] using ht
            have hih := (relSat_sipserSubGate_iff α rem (nextIdx + 1) true (consEnv z ρ)
              (tRoot.rename Fin.succ) args' hm ht').mp hrz
            have hev : (fun j => evalRelTerm α (consEnv z ρ) (args' j)) =
                Fin.snoc (fun j => evalRelTerm α ρ (args j)) z := by
              funext j; cases j using Fin.lastCases with
              | last => simp [args', evalRelTerm]
              | cast j' => simp [args', Fin.snoc_castSucc, evalRelTerm_weaken]
            simpa [hev] using hih
          · rintro ⟨z, hz, h'⟩
            rw [List.mem_range] at hz
            refine ⟨z, by omega, ?_⟩
            have ht' : evalRelTerm α (consEnv z ρ) (tRoot.rename Fin.succ) = 2 ^ m - 1 := by
              simpa [evalRelTerm_weaken] using ht
            have hev : (fun j => evalRelTerm α (consEnv z ρ) (args' j)) =
                Fin.snoc (fun j => evalRelTerm α ρ (args j)) z := by
              funext j; cases j using Fin.lastCases with
              | last => simp [args', evalRelTerm]
              | cast j' => simp [args', Fin.snoc_castSucc, evalRelTerm_weaken]
            rw [← hev] at h'
            exact (relSat_sipserSubGate_iff α rem (nextIdx + 1) true (consEnv z ρ)
              (tRoot.rename Fin.succ) args' hm ht').mpr h'

/-- Inner `i`-layer `Π^b_i(α)` Sipser predicate `sipserPiInner i` in context `3`
(`var 0 = col u`, `var 1 = row x`, `var 2 = root x_0`). -/
def sipserPiInner (i : Nat) : RelBussForm 3 :=
  sipserSubGate 0 i true (.var 2) (relVec2 (.var 1) (.var 0))

/-- For every `i ≥ 1`, `sipserPiInner i` lies in `Π^b_i(α)` and strictly outside `Σ^b_i(α)`. -/
theorem sipserPiInner_class {i : Nat} (hi : 1 ≤ i) :
    IsRelPiKb i (sipserPiInner i) = true ∧ IsRelSigmaKb i (sipserPiInner i) = false :=
  (sipserSubGate_class i 0 true (.var 2) (relVec2 (.var 1) (.var 0))).2.1 hi rfl

/-- Relativized `BBΠ^b_i` separation formula `bbPiSipserForm i` in context `1` (`var 0 = x_0`,
with `m := |x_0|` rows `[0 .. m]`, `2^(4m)` columns, and `i`-layer Sipser inner predicate
`sipserPiInner i`). -/
def bbPiSipserForm (i : Nat) : RelBussForm 1 :=
  .impl
    (.allSharp (.var 0) (.exB (iterDblTerm 2 (.var 1)) (sipserPiInner i)))
    (relBBCollectionForm (.var 0) (iterDblTerm 2 (.var 0)) (sipserPiInner i))

/-- Relativized `Σ^b_i(α)` Sipser row predicate `sipserSigmaForm i` (`1 ≤ i`) in context `2`
(`var 0 = row y`, `var 1 = root x_0`), quantifying `∃ u ≤ 2^(4m) - 1, sipserSubGate 0 (i - 1) ...`. -/
def sipserSigmaForm (i : Nat) : RelBussForm 2 :=
  .exB (iterDblTerm 2 (.var 1)) (sipserSubGate 0 (i - 1) true (.var 2) (relVec2 (.var 1) (.var 0)))

/-- For every `i ≥ 1`, `sipserSigmaForm i` lies in `Σ^b_i(α)`. -/
theorem isRelSigmaKb_sipserSigmaForm {i : Nat} (hi : 1 ≤ i) :
    IsRelSigmaKb i (sipserSigmaForm i) = true := by
  dsimp only [sipserSigmaForm]
  cases i with
  | zero => omega
  | succ k =>
      rw [isRelSigmaKb_exB_succ_eq]
      cases k with
      | zero => exact isRelSigmaKb_of_isRelSigma0b 1 rfl
      | succ k' =>
          have hpi := (sipserSubGate_class (k' + 1) 0 true (RelPV1Term.var 2 : RelPV1Term 3)
            (relVec2 (RelPV1Term.var 1) (RelPV1Term.var 0))).2.1 (Nat.succ_pos k') rfl |>.1
          exact isRelSigmaKb_succ_of_isRelPiKb (k' + 1) hpi

/-- Disjunction `maxSipserGuard i := (y = 0) ∨ sipserSigmaForm i(y)` in context `2`, lying in `Σ^b_i(α)`. -/
def maxSipserGuard (i : Nat) : RelBussForm 2 :=
  .disj (.eq (.var 0) relZeroTerm) (sipserSigmaForm i)

/-- For every `i ≥ 1`, `maxSipserGuard i` belongs to `Σ^b_i(α)`. -/
theorem isRelSigmaKb_maxSipserGuard {i : Nat} (hi : 1 ≤ i) :
    IsRelSigmaKb i (maxSipserGuard i) = true := by
  dsimp only [maxSipserGuard]
  rw [isRelSigmaKb_disj_eq, Bool.and_eq_true]
  exact ⟨isRelSigmaKb_of_isRelSigma0b i rfl, isRelSigmaKb_sipserSigmaForm hi⟩

/-- Relativized `Σ^b_i(α)-MAX` separation sentence `maxSipserForm i` (`1 ≤ i`) in context `1`
(`var 0 = x_0`, rows `[0 .. x_0]`): asserts the maximal `y ≤ x_0` satisfying `maxSipserGuard i`. -/
def maxSipserForm (i : Nat) : RelBussForm 1 :=
  relMaxWitnessForm_i (.var 0) (maxSipserGuard i)

/-! ## Section 3: Stage-Aware `BlockDT` Compiler for `RelOraclePV1Func_i` and Bounded Formulas -/

/-- Partial Boolean assignment log mapping queried variable indices `Fin D` to `Bool`. -/
abbrev EnvList (D : Nat) := List (Fin D × Bool)

/-- Oracle-branch consistency predicate: total assignment `y : Fin D → Bool` agrees with every
recorded binding in `env`. -/
def EnvMatch {D : Nat} (env : EnvList D) (y : Fin D → Bool) : Prop :=
  ∀ idx b, env.lookup idx = some b → y idx = b

/-- Default witness completion of a partial assignment log `env`, mapping unset indices to `false`. -/
def witnessEnv {D : Nat} (env : EnvList D) : Fin D → Bool :=
  fun b => (env.lookup b).getD false

/-- `witnessEnv env` unconditionally satisfies `EnvMatch env`. -/
theorem envMatch_witnessEnv {D : Nat} (env : EnvList D) : EnvMatch env (witnessEnv env) := by
  intro idx b hlook
  simp only [witnessEnv, hlook, Option.getD_some]

/-- Extending an unmatched `idx` in `env` preserves `EnvMatch` whenever `y idx = v`. -/
theorem envMatch_cons_of_none {D : Nat} {env : EnvList D} {idx : Fin D} {v : Bool}
    {y : Fin D → Bool} (hnone : env.lookup idx = none) (hy : y idx = v)
    (hm : EnvMatch env y) : EnvMatch ((idx, v) :: env) y := by
  intro j b hlook
  by_cases hj : j = idx
  · subst hj
    simp only [List.lookup, beq_self_eq_true] at hlook
    injection hlook with hbv
    rw [← hbv, hy]
  · simp only [List.lookup, beq_false_of_ne hj] at hlook
    exact hm j b hlook

/-- Extension of `env` preserves `EnvMatch` when looking backward. -/
theorem envMatch_of_cons_none {D : Nat} {env : EnvList D} {idx : Fin D} {v : Bool}
    {y : Fin D → Bool} (hnone : env.lookup idx = none)
    (hm : EnvMatch ((idx, v) :: env) y) : EnvMatch env y := by
  intro j b hlook
  by_cases hj : j = idx
  · subst hj; rw [hnone] at hlook; cases hlook
  · apply hm j b
    simp only [List.lookup, beq_false_of_ne hj]
    exact hlook

/-- Total `{0, 1}` oracle induced by a reference decoder `dec : Nat → Option (Sum Bool (Fin D))`
and surviving variable assignment `y : Fin D → Bool`. -/
def refOracle {D : Nat} (dec : Nat → Option (Sum Bool (Fin D))) (y : Fin D → Bool) : Oracle :=
  fun q => match dec q with
    | none => 0
    | some (.inl c) => if c then 1 else 0
    | some (.inr idx) => if y idx then 1 else 0

/-- Every `refOracle` takes values `≤ 1`. -/
theorem refOracle_le_one {D : Nat} (dec : Nat → Option (Sum Bool (Fin D))) (y : Fin D → Bool)
    (q : Nat) : refOracle dec y q ≤ 1 := by
  dsimp only [refOracle]
  cases h : dec q with
  | none => simp
  | some r => cases r with
    | inl c => cases c <;> simp
    | inr idx => cases hy : y idx <;> simp [hy]

/-- Splice a `BlockDT D A` into continuation `k : A → EnvList D → BlockDT D Nat` while pruning
variables already fixed in `env`. -/
def spliceDT {D : Nat} {A : Type} (dt : BlockDT D A)
    (k : A → EnvList D → BlockDT D Nat) (env : EnvList D) : BlockDT D Nat :=
  match dt with
  | .leaf a => k a env
  | .node idx l r =>
      match env.lookup idx with
      | some false => spliceDT l k env
      | some true => spliceDT r k env
      | none => .node idx
          (spliceDT l k ((idx, false) :: env))
          (spliceDT r k ((idx, true) :: env))

/-- Correctness of `spliceDT`: for every `y` matching `env`, `spliceDT` passes `dt.eval y` and
an extending `env'` matching `y` along which `dt` is constant to `k`. -/
theorem eval_spliceDT {D : Nat} {A : Type} (dt : BlockDT D A)
    (k : A → EnvList D → BlockDT D Nat) (env : EnvList D) (y : Fin D → Bool)
    (hm : EnvMatch env y) :
    ∃ env', EnvMatch env' y ∧ (∀ y', EnvMatch env' y' → EnvMatch env y') ∧
      (∀ y', EnvMatch env' y' → dt.eval y' = dt.eval y) ∧
      (spliceDT dt k env).eval y = (k (dt.eval y) env').eval y := by
  induction dt generalizing env with
  | leaf a =>
      exact ⟨env, hm, fun _ h => h, fun _ _ => rfl, rfl⟩
  | node idx l r ihl ihr =>
      dsimp only [spliceDT, BlockDT.eval]
      cases hlook : env.lookup idx with
      | some b =>
          have hyb : y idx = b := hm idx b hlook
          cases b with
          | false =>
              obtain ⟨env', hm', hext, hconst, hev⟩ := ihl env hm
              refine ⟨env', hm', hext, fun y' hy' => ?_, by simpa [hyb] using hev⟩
              have hy'0 : y' idx = false := hext y' hy' idx false hlook
              simpa [BlockDT.eval, hyb, hy'0] using hconst y' hy'
          | true =>
              obtain ⟨env', hm', hext, hconst, hev⟩ := ihr env hm
              refine ⟨env', hm', hext, fun y' hy' => ?_, by simpa [hyb] using hev⟩
              have hy'0 : y' idx = true := hext y' hy' idx true hlook
              simpa [BlockDT.eval, hyb, hy'0] using hconst y' hy'
      | none =>
          cases hyb : y idx with
          | false =>
              have hm0 : EnvMatch ((idx, false) :: env) y :=
                envMatch_cons_of_none hlook hyb hm
              obtain ⟨env', hm', hext, hconst, hev⟩ := ihl ((idx, false) :: env) hm0
              refine ⟨env', hm', fun y' hy' => envMatch_of_cons_none hlook (hext y' hy'),
                fun y' hy' => ?_, ?_⟩
              · have hy'0 : y' idx = false := hext y' hy' idx false
                  (by simp [List.lookup])
                simpa [BlockDT.eval, hyb, hy'0] using hconst y' hy'
              · simp only [BlockDT.eval, hyb, Bool.false_eq_true, ↓reduceIte]
                exact hev
          | true =>
              have hm1 : EnvMatch ((idx, true) :: env) y :=
                envMatch_cons_of_none hlook hyb hm
              obtain ⟨env', hm', hext, hconst, hev⟩ := ihr ((idx, true) :: env) hm1
              refine ⟨env', hm', fun y' hy' => envMatch_of_cons_none hlook (hext y' hy'),
                fun y' hy' => ?_, ?_⟩
              · have hy'0 : y' idx = true := hext y' hy' idx true
                  (by simp [List.lookup])
                simpa [BlockDT.eval, hyb, hy'0] using hconst y' hy'
              · simp only [BlockDT.eval, hyb, ↓reduceIte]
                exact hev

/-- Height bound for `spliceDT` conditioned on `k` receiving leaf values realized consistently
on extending environments. -/
theorem height_spliceDT_le {D : Nat} {A : Type} (dt : BlockDT D A)
    (k : A → EnvList D → BlockDT D Nat) (hk : Nat) (env : EnvList D)
    (hhk : ∀ a env', (∀ y', EnvMatch env' y' → EnvMatch env y') →
      (∀ y', EnvMatch env' y' → dt.eval y' = a) → (k a env').height ≤ hk) :
    (spliceDT dt k env).height ≤ dt.height + hk := by
  induction dt generalizing env with
  | leaf a =>
      exact Nat.le_trans (hhk a env (fun _ h => h) (fun _ _ => rfl)) (Nat.le_add_left _ _)
  | node idx l r ihl ihr =>
      dsimp only [spliceDT, BlockDT.height]
      cases hlook : env.lookup idx with
      | some b =>
          cases b with
          | false =>
              dsimp only
              have hl := ihl env fun a env' hext hconst => hhk a env' hext fun y' hy' => by
                have hy0 : y' idx = false := hext y' hy' idx false hlook
                simpa [BlockDT.eval, hy0] using hconst y' hy'
              omega
          | true =>
              dsimp only
              have hr := ihr env fun a env' hext hconst => hhk a env' hext fun y' hy' => by
                have hy0 : y' idx = true := hext y' hy' idx true hlook
                simpa [BlockDT.eval, hy0] using hconst y' hy'
              omega
      | none =>
          have hl := ihl ((idx, false) :: env) fun a env' hext hconst =>
            hhk a env' (fun y' hy' => envMatch_of_cons_none hlook (hext y' hy'))
              fun y' hy' => by
                have hy0 : y' idx = false := hext y' hy' idx false (by simp [List.lookup])
                simpa [BlockDT.eval, hy0] using hconst y' hy'
          have hr := ihr ((idx, true) :: env) fun a env' hext hconst =>
            hhk a env' (fun y' hy' => envMatch_of_cons_none hlook (hext y' hy'))
              fun y' hy' => by
                have hy0 : y' idx = true := hext y' hy' idx true (by simp [List.lookup])
                simpa [BlockDT.eval, hy0] using hconst y' hy'
          dsimp only [BlockDT.height]
          omega

/-- Oracle query gadget as a height-`≤ 1` `BlockDT D Nat`. -/
def oracleQueryDT {D : Nat} (dec : Nat → Option (Sum Bool (Fin D))) (q b : Nat) :
    BlockDT D Nat :=
  match dec q with
  | none => .leaf 0
  | some (.inl c) => .leaf (if c then Nat.min 1 b else 0)
  | some (.inr idx) => .node idx (.leaf 0) (.leaf (Nat.min 1 b))

/-- Height of `oracleQueryDT` is at most `1`. -/
theorem height_oracleQueryDT_le {D : Nat} (dec : Nat → Option (Sum Bool (Fin D)))
    (q b : Nat) : (oracleQueryDT dec q b).height ≤ 1 := by
  dsimp only [oracleQueryDT]
  cases dec q with
  | none => simp [BlockDT.height]
  | some r => cases r <;> simp [BlockDT.height]

/-- Evaluating `oracleQueryDT dec q b` at `y` returns `Nat.min (refOracle dec y q) b`. -/
@[simp] theorem eval_oracleQueryDT {D : Nat} (dec : Nat → Option (Sum Bool (Fin D)))
    (q b : Nat) (y : Fin D → Bool) :
    (oracleQueryDT dec q b).eval y = Nat.min (refOracle dec y q) b := by
  dsimp only [oracleQueryDT, refOracle]
  cases h : dec q with
  | none => simp [BlockDT.eval]
  | some r =>
      cases r with
      | inl c => cases c <;> simp [BlockDT.eval]
      | inr idx => cases hy : y idx <;> simp [BlockDT.eval, hy]

/-- Base polynomial query/decision-tree height envelope for `RelOraclePV1Func_i lvl k`
(multiplied by `S + 1` when `sigmaOracle` subtrees have height `≤ S`). -/
def opv1HeightPoly : ∀ {lvl k : Nat}, RelOraclePV1Func_i lvl k → PolyBound
  | _, _, .zero _ | _, _, .proj _ | _, _, .s0 | _, _, .s1 | _, _, .half
  | _, _, .smash | _, _, .cond | _, _, .eqB | _, _, .leB | _, _, .oracle => PolyBound.const 0
  | _, _, .comp g hs =>
      (sumPolyFin (fun j => opv1HeightPoly (hs j))).add
        ((opv1HeightPoly g).comp (maxPolyFin (fun j => relOPV1LenPoly (hs j))))
  | _, _, .lrn base step0 step1 bound =>
      let prevLen := PolyBound.id.max ((relOPV1LenPoly base).max (relOPV1LenPoly bound))
      let perBit := (((opv1HeightPoly step0).max (opv1HeightPoly step1)).comp prevLen).add
        (opv1HeightPoly bound)
      (opv1HeightPoly base).add (PolyBound.id.mul perBit)
  | _, _, .sigmaOracle bound _ =>
      (opv1HeightPoly bound).add (PolyBound.const 0)

/-- Level-indexed lookup table providing pre-collapsed height-`≤ S` `BlockDT`s for bounded
`sigmaOracle` disjunctions `∃ w ≤ bval, evalRelOPV1_i α pred (consEnv w xs) ≠ 0`. -/
inductive SigLookup (D : Nat) : Nat → Type
  | base : SigLookup D 0
  | step {lvl : Nat}
      (fn : ∀ {k : Nat}, RelOraclePV1Func_i lvl (k + 1) → (Fin k → Nat) → Nat → BlockDT D Bool) :
      SigLookup D (lvl + 1)

/-- Extract the collapsed `sigmaOracle` decision tree lookup function from `SigLookup`. -/
def SigLookup.get {D lvl : Nat} : SigLookup D (lvl + 1) →
    ∀ {k : Nat}, RelOraclePV1Func_i lvl (k + 1) → (Fin k → Nat) → Nat → BlockDT D Bool
  | .step fn => fn

/-- Structural correctness specification of a `SigLookup D lvl` on `f : RelOraclePV1Func_i lvl k`
for all inputs up to bit-length `L`. -/
def SigSpecOK {D : Nat} (dec : Nat → Option (Sum Bool (Fin D))) (S : Nat) :
    ∀ {lvl : Nat}, SigLookup D lvl → {k : Nat} → RelOraclePV1Func_i lvl k → Nat → Prop
  | _, _, _, .zero _, _ | _, _, _, .proj _, _ | _, _, _, .s0, _ | _, _, _, .s1, _
  | _, _, _, .half, _ | _, _, _, .smash, _ | _, _, _, .cond, _ | _, _, _, .eqB, _
  | _, _, _, .leB, _ | _, _, _, .oracle, _ => True
  | _, sig, _, .comp g hs, L =>
      SigSpecOK dec S sig g ((maxPolyFin (fun j => relOPV1LenPoly (hs j))).eval L) ∧
      ∀ j, SigSpecOK dec S sig (hs j) L
  | _, sig, _, .lrn base step0 step1 bound, L =>
      let prevLen := (PolyBound.id.max ((relOPV1LenPoly base).max (relOPV1LenPoly bound))).eval L
      SigSpecOK dec S sig base L ∧ SigSpecOK dec S sig bound L ∧
      SigSpecOK dec S sig step0 prevLen ∧ SigSpecOK dec S sig step1 prevLen
  | _ + 1, sig, _, .sigmaOracle bound pred, L =>
      SigSpecOK dec S sig bound L ∧
      ∀ xs bval, maxBitLen xs ≤ L → bval < 2 ^ ((relOPV1LenPoly bound).eval L) →
        (sig.get pred xs bval).height ≤ S ∧
        ∀ y : Fin D → Bool, (sig.get pred xs bval).eval y =
          decide (∃ w ≤ bval, evalRelOPV1_i (refOracle dec y) pred (consEnv w xs) ≠ 0)

/-- `SigSpecOK` is monotone decreasing in bit-length bound `L`. -/
theorem SigSpecOK.mono {D : Nat} {dec : Nat → Option (Sum Bool (Fin D))} {S : Nat} :
    ∀ {lvl : Nat} {sig : SigLookup D lvl} {k : Nat} {f : RelOraclePV1Func_i lvl k}
      {L₁ L₂ : Nat}, L₁ ≤ L₂ → SigSpecOK dec S sig f L₂ → SigSpecOK dec S sig f L₁
  | _, _, _, .zero _, _, _, _, _ | _, _, _, .proj _, _, _, _, _
  | _, _, _, .s0, _, _, _, _ | _, _, _, .s1, _, _, _, _
  | _, _, _, .half, _, _, _, _ | _, _, _, .smash, _, _, _, _
  | _, _, _, .cond, _, _, _, _ | _, _, _, .eqB, _, _, _, _
  | _, _, _, .leB, _, _, _, _ | _, _, _, .oracle, _, _, _, _ => by
      simp only [SigSpecOK]
  | _, sig, _, .comp g hs, L₁, L₂, hle, hsig => by
      dsimp only [SigSpecOK] at hsig ⊢
      exact ⟨SigSpecOK.mono ((maxPolyFin _).eval_mono hle) hsig.1,
        fun j => SigSpecOK.mono hle (hsig.2 j)⟩
  | _, sig, _, .lrn base step0 step1 bound, L₁, L₂, hle, hsig => by
      dsimp only [SigSpecOK] at hsig ⊢
      exact ⟨SigSpecOK.mono hle hsig.1, SigSpecOK.mono hle hsig.2.1,
        SigSpecOK.mono ((PolyBound.id.max _).eval_mono hle) hsig.2.2.1,
        SigSpecOK.mono ((PolyBound.id.max _).eval_mono hle) hsig.2.2.2⟩
  | _ + 1, sig, _, .sigmaOracle bound pred, L₁, L₂, hle, hsig => by
      dsimp only [SigSpecOK] at hsig ⊢
      exact ⟨SigSpecOK.mono hle hsig.1, fun xs bval hxs hbv =>
        hsig.2 xs bval (Nat.le_trans hxs hle)
          (Nat.lt_of_lt_of_le hbv
            (Nat.pow_le_pow_right (Nat.le_succ 1) ((relOPV1LenPoly bound).eval_mono hle)))⟩

private def seqOPV1CPS {D : Nat} :
    (m : Nat) →
    (Fin m → (Nat → EnvList D → BlockDT D Nat) → EnvList D → BlockDT D Nat) →
    ((Fin m → Nat) → EnvList D → BlockDT D Nat) → EnvList D → BlockDT D Nat
  | 0, _, k, env => k Fin.elim0 env
  | m + 1, runs, k, env =>
      runs 0 (fun v0 env1 =>
        seqOPV1CPS m (fun j => runs j.succ) (fun rest env2 => k (consEnv v0 rest) env2) env1) env

private def evalLRNOPV1CPS {D : Nat}
    (runBase : (Nat → EnvList D → BlockDT D Nat) → EnvList D → BlockDT D Nat)
    (runStep0 runStep1 : Nat → Nat → (Nat → EnvList D → BlockDT D Nat) → EnvList D → BlockDT D Nat)
    (runBound : Nat → (Nat → EnvList D → BlockDT D Nat) → EnvList D → BlockDT D Nat) :
    Nat → (Nat → EnvList D → BlockDT D Nat) → EnvList D → BlockDT D Nat
  | 0, k, env => runBase k env
  | m + 1, k, env =>
      let cur := m + 1
      evalLRNOPV1CPS runBase runStep0 runStep1 runBound (cur / 2)
        (fun prev env1 =>
          let stepRun := if cur % 2 = 0 then runStep0 cur prev else runStep1 cur prev
          stepRun (fun raw env2 =>
            runBound cur (fun bd env3 => k (Nat.min raw bd) env3) env2) env1)
        env
termination_by cur => cur
decreasing_by omega

/-- CPS compiler turning any `f : RelOraclePV1Func_i lvl k` and input `xs` into a `BlockDT D Nat`
over surviving oracle atoms `dec` and collapsed `sigmaOracle` trees `sig`. -/
def evalRelOPV1CPS {D : Nat} (dec : Nat → Option (Sum Bool (Fin D))) :
    ∀ {lvl : Nat}, SigLookup D lvl → {k : Nat} → RelOraclePV1Func_i lvl k →
      (Fin k → Nat) → (Nat → EnvList D → BlockDT D Nat) → EnvList D → BlockDT D Nat
  | _, _, _, .zero _, _, k, env => k 0 env
  | _, _, _, .proj i, xs, k, env => k (xs i) env
  | _, _, _, .s0, xs, k, env => k (2 * xs 0) env
  | _, _, _, .s1, xs, k, env => k (2 * xs 0 + 1) env
  | _, _, _, .half, xs, k, env => k (xs 0 / 2) env
  | _, _, _, .smash, xs, k, env => k (smash (xs 0) (xs 1)) env
  | _, _, _, .cond, xs, k, env => k (if xs 0 = 0 then xs 2 else xs 1) env
  | _, _, _, .eqB, xs, k, env => k (if xs 0 = xs 1 then 1 else 0) env
  | _, _, _, .leB, xs, k, env => k (if xs 0 ≤ xs 1 then 1 else 0) env
  | _, _, _, .oracle, xs, k, env => spliceDT (oracleQueryDT dec (xs 1) (xs 0)) k env
  | _, sig, _, .comp g hs, xs, k, env =>
      seqOPV1CPS _ (fun j => evalRelOPV1CPS dec sig (hs j) xs)
        (fun ys env' => evalRelOPV1CPS dec sig g ys k env') env
  | _, sig, _, .lrn base step0 step1 bound, xs, k, env =>
      let rest := tailEnv xs
      evalLRNOPV1CPS
        (evalRelOPV1CPS dec sig base rest)
        (fun c p => evalRelOPV1CPS dec sig step0 (consEnv c (consEnv p rest)))
        (fun c p => evalRelOPV1CPS dec sig step1 (consEnv c (consEnv p rest)))
        (fun c => evalRelOPV1CPS dec sig bound (consEnv c rest))
        (xs 0) k env
  | _ + 1, sig, _, .sigmaOracle bound pred, xs, k, env =>
      evalRelOPV1CPS dec sig bound xs
        (fun bval env1 => spliceDT (sig.get pred xs bval) (fun b env2 => k (if b then 1 else 0) env2) env1)
        env

private theorem seqRel_sum_le : ∀ {m : Nat} (xs : Fin m → Nat) (ps : Fin m → PolyBound) (M : Nat),
    (∀ j, xs j ≤ (ps j).eval M) → ((List.finRange m).map xs).sum ≤ (sumPolyFin ps).eval M
  | 0, _, _, _, _ => by simp [sumPolyFin]
  | m + 1, xs, ps, M, h => by
      rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
      simp only [sumPolyFin]
      have h0 := h 0
      have ih := seqRel_sum_le (fun j => xs j.succ) (fun j => ps j.succ) M (fun j => h j.succ)
      exact Nat.le_trans (Nat.add_le_add h0 ih) (PolyBound.le_eval_add _ _ M)

/-- Joint soundness and height theorem for `evalRelOPV1CPS`: along every consistent `env` branch
the output matches `evalRelOPV1_i (refOracle dec y) f xs`, and tree height grows by at most
`(S + 1) * (opv1HeightPoly f).eval L`. -/
theorem evalRelOPV1CPS_spec {D : Nat} (dec : Nat → Option (Sum Bool (Fin D))) (S : Nat) :
    ∀ {lvl : Nat} (sig : SigLookup D lvl) {k : Nat} (f : RelOraclePV1Func_i lvl k)
      (xs : Fin k → Nat) (L : Nat),
      maxBitLen xs ≤ L → SigSpecOK dec S sig f L →
      (∀ (k_ret : Nat → EnvList D → BlockDT D Nat) (env : EnvList D) (y : Fin D → Bool),
        EnvMatch env y →
        ∃ env', EnvMatch env' y ∧ (∀ y', EnvMatch env' y' → EnvMatch env y') ∧
          (∀ y', EnvMatch env' y' →
            evalRelOPV1_i (refOracle dec y') f xs = evalRelOPV1_i (refOracle dec y) f xs) ∧
          (evalRelOPV1CPS dec sig f xs k_ret env).eval y =
            (k_ret (evalRelOPV1_i (refOracle dec y) f xs) env').eval y) ∧
      (∀ (k_ret : Nat → EnvList D → BlockDT D Nat) (hk : Nat) (env : EnvList D),
        (∀ a env', (∀ y', EnvMatch env' y' → EnvMatch env y') →
          (∀ y', EnvMatch env' y' → a = evalRelOPV1_i (refOracle dec y') f xs) →
          (k_ret a env').height ≤ hk) →
        (evalRelOPV1CPS dec sig f xs k_ret env).height ≤ (S + 1) * (opv1HeightPoly f).eval L + hk)
  | _, _, _, .zero _, _, L, _, _ => ⟨fun _ env y hm => ⟨env, hm, fun _ h => h, fun _ _ => rfl, rfl⟩,
      fun k_ret hk env hhk => Nat.le_trans (hhk 0 env (fun _ h => h) (fun _ _ => rfl))
        (Nat.le_add_left _ _)⟩
  | _, _, _, .proj i, xs, L, _, _ => ⟨fun _ env y hm => ⟨env, hm, fun _ h => h, fun _ _ => rfl, rfl⟩,
      fun k_ret hk env hhk => Nat.le_trans (hhk (xs i) env (fun _ h => h) (fun _ _ => rfl))
        (Nat.le_add_left _ _)⟩
  | _, _, _, .s0, xs, L, _, _ => ⟨fun _ env y hm => ⟨env, hm, fun _ h => h, fun _ _ => rfl, rfl⟩,
      fun k_ret hk env hhk => Nat.le_trans (hhk (2 * xs 0) env (fun _ h => h) (fun _ _ => rfl))
        (Nat.le_add_left _ _)⟩
  | _, _, _, .s1, xs, L, _, _ => ⟨fun _ env y hm => ⟨env, hm, fun _ h => h, fun _ _ => rfl, rfl⟩,
      fun k_ret hk env hhk => Nat.le_trans (hhk (2 * xs 0 + 1) env (fun _ h => h) (fun _ _ => rfl))
        (Nat.le_add_left _ _)⟩
  | _, _, _, .half, xs, L, _, _ => ⟨fun _ env y hm => ⟨env, hm, fun _ h => h, fun _ _ => rfl, rfl⟩,
      fun k_ret hk env hhk => Nat.le_trans (hhk (xs 0 / 2) env (fun _ h => h) (fun _ _ => rfl))
        (Nat.le_add_left _ _)⟩
  | _, _, _, .smash, xs, L, _, _ => ⟨fun _ env y hm => ⟨env, hm, fun _ h => h, fun _ _ => rfl, rfl⟩,
      fun k_ret hk env hhk => Nat.le_trans (hhk (smash (xs 0) (xs 1)) env (fun _ h => h)
        (fun _ _ => rfl)) (Nat.le_add_left _ _)⟩
  | _, _, _, .cond, xs, L, _, _ => ⟨fun _ env y hm => ⟨env, hm, fun _ h => h, fun _ _ => rfl, rfl⟩,
      fun k_ret hk env hhk => Nat.le_trans (hhk _ env (fun _ h => h) (fun _ _ => rfl))
        (Nat.le_add_left _ _)⟩
  | _, _, _, .eqB, xs, L, _, _ => ⟨fun _ env y hm => ⟨env, hm, fun _ h => h, fun _ _ => rfl, rfl⟩,
      fun k_ret hk env hhk => Nat.le_trans (hhk _ env (fun _ h => h) (fun _ _ => rfl))
        (Nat.le_add_left _ _)⟩
  | _, _, _, .leB, xs, L, _, _ => ⟨fun _ env y hm => ⟨env, hm, fun _ h => h, fun _ _ => rfl, rfl⟩,
      fun k_ret hk env hhk => Nat.le_trans (hhk _ env (fun _ h => h) (fun _ _ => rfl))
        (Nat.le_add_left _ _)⟩
  | lvl, _, _, .oracle, xs, L, _, _ => by
      refine ⟨fun k_ret env y hm => ?_, fun k_ret hk env hhk => ?_⟩
      · obtain ⟨env', hm', hext, hconst, hev⟩ :=
          eval_spliceDT (oracleQueryDT dec (xs 1) (xs 0)) k_ret env y hm
        simp only [eval_oracleQueryDT] at hconst hev
        exact ⟨env', hm', hext, hconst, hev⟩
      · have hs := height_spliceDT_le (oracleQueryDT dec (xs 1) (xs 0)) k_ret hk env
          (fun a env' hext hconst => hhk a env' hext (fun y' hy' => by
            simpa [eval_oracleQueryDT, evalRelOPV1_i] using (hconst y' hy').symm))
        have hq : (oracleQueryDT dec (xs 1) (xs 0)).height ≤
            (S + 1) * (opv1HeightPoly (.oracle : RelOraclePV1Func_i lvl 2)).eval L := by
          simp only [opv1HeightPoly, PolyBound.eval_const, Nat.mul_one]
          exact Nat.le_trans (height_oracleQueryDT_le dec (xs 1) (xs 0)) (Nat.le_add_left _ _)
        change (spliceDT (oracleQueryDT dec (xs 1) (xs 0)) k_ret env).height ≤
          (S + 1) * (opv1HeightPoly (.oracle : RelOraclePV1Func_i lvl 2)).eval L + hk
        exact Nat.le_trans hs (Nat.add_le_add_right hq hk)
  | _, sig, _, .comp g hs, xs, L, hxs, hsig => by
      dsimp only [SigSpecOK] at hsig
      rcases hsig with ⟨hg, hhs⟩
      let L' := (maxPolyFin (fun j => relOPV1LenPoly (hs j))).eval L
      have ih_hs : ∀ j, _ := fun j => evalRelOPV1CPS_spec dec S sig (hs j) xs L hxs (hhs j)
      have seq_spec : ∀ (m : Nat) (fs : Fin m → RelOraclePV1Func_i _ _) (ps : Fin m → PolyBound),
          (∀ j, (∀ k_ret env y, EnvMatch env y →
              ∃ env', EnvMatch env' y ∧ (∀ y', EnvMatch env' y' → EnvMatch env y') ∧
                (∀ y', EnvMatch env' y' →
                  evalRelOPV1_i (refOracle dec y') (fs j) xs =
                    evalRelOPV1_i (refOracle dec y) (fs j) xs) ∧
                (evalRelOPV1CPS dec sig (fs j) xs k_ret env).eval y =
                  (k_ret (evalRelOPV1_i (refOracle dec y) (fs j) xs) env').eval y) ∧
            (∀ k_ret hk env,
              (∀ a env', (∀ y', EnvMatch env' y' → EnvMatch env y') →
                (∀ y', EnvMatch env' y' → a = evalRelOPV1_i (refOracle dec y') (fs j) xs) →
                (k_ret a env').height ≤ hk) →
              (evalRelOPV1CPS dec sig (fs j) xs k_ret env).height ≤ (S + 1) * (ps j).eval L + hk)) →
          (∀ k_ret env y, EnvMatch env y →
            ∃ env', EnvMatch env' y ∧ (∀ y', EnvMatch env' y' → EnvMatch env y') ∧
              (∀ y' j, EnvMatch env' y' →
                evalRelOPV1_i (refOracle dec y') (fs j) xs =
                  evalRelOPV1_i (refOracle dec y) (fs j) xs) ∧
              (seqOPV1CPS m (fun j => evalRelOPV1CPS dec sig (fs j) xs) k_ret env).eval y =
                (k_ret (fun j => evalRelOPV1_i (refOracle dec y) (fs j) xs) env').eval y) ∧
          (∀ k_ret hk env,
            (∀ ys env', (∀ y', EnvMatch env' y' → EnvMatch env y') →
              (∀ y' j, EnvMatch env' y' → ys j = evalRelOPV1_i (refOracle dec y') (fs j) xs) →
              (k_ret ys env').height ≤ hk) →
            (seqOPV1CPS m (fun j => evalRelOPV1CPS dec sig (fs j) xs) k_ret env).height ≤
              (S + 1) * (sumPolyFin ps).eval L + hk) := by
        intro m fs ps hfs
        induction m with
        | zero =>
            refine ⟨fun k_ret env y hm => ⟨env, hm, fun _ h => h, fun _ j => Fin.elim0 j, by
                dsimp only [seqOPV1CPS]
                exact congrArg (fun fn => (k_ret fn env).eval y) (funext fun j => Fin.elim0 j)⟩,
              fun k_ret hk env hhk => by
                dsimp only [seqOPV1CPS, sumPolyFin]
                exact Nat.le_trans (hhk Fin.elim0 env (fun _ h => h) (fun _ j => Fin.elim0 j))
                  (Nat.le_add_left _ _)⟩
        | succ m' ih =>
            obtain ⟨ih1, ih2⟩ := ih (fun j => fs j.succ) (fun j => ps j.succ) (fun j => hfs j.succ)
            refine ⟨fun k_ret env y hm => ?_, fun k_ret hk env hhk => ?_⟩
            · obtain ⟨env1, hm1, hext1, hconst1, hev1⟩ := (hfs 0).1 _ env y hm
              obtain ⟨env2, hm2, hext2, hconst2, hev2⟩ := ih1 _ env1 y hm1
              refine ⟨env2, hm2, fun y' hy' => hext1 y' (hext2 y' hy'), fun y' j hy' => ?_, ?_⟩
              · cases j using Fin.cases with
                | zero => exact hconst1 y' (hext2 y' hy')
                | succ j' => exact hconst2 y' j' hy'
              · dsimp only [seqOPV1CPS]
                rw [hev1, hev2]
                congr 1; apply congrArg (fun fn => k_ret fn env2)
                funext j; cases j using Fin.cases <;> rfl
            · dsimp only [seqOPV1CPS]
              have hrest : ∀ v0 env1,
                  (∀ y', EnvMatch env1 y' → EnvMatch env y') →
                  (∀ y', EnvMatch env1 y' → v0 = evalRelOPV1_i (refOracle dec y') (fs 0) xs) →
                  (seqOPV1CPS m' (fun j => evalRelOPV1CPS dec sig (fs j.succ) xs)
                    (fun rest env2 => k_ret (consEnv v0 rest) env2) env1).height ≤
                    (S + 1) * (sumPolyFin (fun j => ps j.succ)).eval L + hk := by
                intro v0 env1 hext1 hv0
                apply ih2 _ hk env1
                intro rest env2 hext2 hrest
                apply hhk (consEnv v0 rest) env2 (fun y' hy' => hext1 y' (hext2 y' hy'))
                intro y' j hy'
                cases j using Fin.cases with
                | zero => exact hv0 y' (hext2 y' hy')
                | succ j' => exact hrest y' j' hy'
              have h0 := (hfs 0).2 _ ((S + 1) * (sumPolyFin (fun j => ps j.succ)).eval L + hk) env hrest
              have hsum : (ps 0).eval L + (sumPolyFin (fun j => ps j.succ)).eval L ≤
                  (sumPolyFin ps).eval L :=
                PolyBound.le_eval_add (ps 0) (sumPolyFin (fun j => ps j.succ)) L
              have hmul : (S + 1) * (ps 0).eval L + (S + 1) * (sumPolyFin (fun j => ps j.succ)).eval L ≤
                  (S + 1) * (sumPolyFin ps).eval L := by
                rw [← Nat.mul_add]; exact Nat.mul_le_mul_left (S + 1) hsum
              exact Nat.le_trans h0 (Nat.le_trans (Nat.add_assoc _ _ _).symm.le
                (Nat.add_le_add_right hmul hk))
      obtain ⟨hseq1, hseq2⟩ := seq_spec _ hs (fun j => opv1HeightPoly (hs j)) ih_hs
      refine ⟨fun k_ret env y hm => ?_, fun k_ret hk env hhk => ?_⟩
      · obtain ⟨env1, hm1, hext1, hconst1, hev1⟩ := hseq1 _ env y hm
        let ys := fun j => evalRelOPV1_i (refOracle dec y) (hs j) xs
        have hys : maxBitLen ys ≤ L' := maxBitLen_le fun j =>
          Nat.le_trans (relOPV1_i_poly_bitLen (refOracle dec y) (hs j) xs)
            (Nat.le_trans ((relOPV1LenPoly (hs j)).eval_mono hxs)
              (le_eval_maxPolyFin (fun j => relOPV1LenPoly (hs j)) j L))
        obtain ⟨env2, hm2, hext2, hconst2, hev2⟩ :=
          (evalRelOPV1CPS_spec dec S sig g ys L' hys hg).1 k_ret env1 y hm1
        refine ⟨env2, hm2, fun y' hy' => hext1 y' (hext2 y' hy'), fun y' hy' => ?_, ?_⟩
        · have hyseq : (fun j => evalRelOPV1_i (refOracle dec y') (hs j) xs) = ys :=
            funext fun j => hconst1 y' j (hext2 y' hy')
          dsimp only [evalRelOPV1_i]
          rw [hyseq]
          exact hconst2 y' hy'
        · dsimp only [evalRelOPV1CPS]
          rw [hev1, hev2]
          rfl
      · dsimp only [evalRelOPV1CPS]
        have hcont : ∀ ys env1,
            (∀ y', EnvMatch env1 y' → EnvMatch env y') →
            (∀ y' j, EnvMatch env1 y' → ys j = evalRelOPV1_i (refOracle dec y') (hs j) xs) →
            (evalRelOPV1CPS dec sig g ys k_ret env1).height ≤
              (S + 1) * (opv1HeightPoly g).eval L' + hk := by
          intro ys env1 hext1 hys
          have hys_bd : maxBitLen ys ≤ L' := by
            let yw := witnessEnv env1
            have hmw := envMatch_witnessEnv env1
            apply maxBitLen_le; intro j
            rw [hys yw j hmw]
            exact Nat.le_trans (relOPV1_i_poly_bitLen (refOracle dec yw) (hs j) xs)
              (Nat.le_trans ((relOPV1LenPoly (hs j)).eval_mono hxs)
                (le_eval_maxPolyFin (fun j => relOPV1LenPoly (hs j)) j L))
          apply (evalRelOPV1CPS_spec dec S sig g ys L' hys_bd hg).2 k_ret hk env1
          intro ag env2 hext2 hag
          apply hhk ag env2 (fun y' hy' => hext1 y' (hext2 y' hy'))
          intro y' hy'
          have hyseq : ys = (fun j => evalRelOPV1_i (refOracle dec y') (hs j) xs) :=
            funext fun j => hys y' j (hext2 y' hy')
          dsimp only [evalRelOPV1_i]
          rw [← hyseq]
          exact hag y' hy'
        have h1 := hseq2 _ ((S + 1) * (opv1HeightPoly g).eval L' + hk) env hcont
        have hpoly := PolyBound.le_eval_add (sumPolyFin (fun j => opv1HeightPoly (hs j)))
          ((opv1HeightPoly g).comp (maxPolyFin (fun j => relOPV1LenPoly (hs j)))) L
        have hcomp := PolyBound.le_eval_comp (opv1HeightPoly g)
          (maxPolyFin (fun j => relOPV1LenPoly (hs j))) L
        have hmul : (S + 1) * (sumPolyFin (fun j => opv1HeightPoly (hs j))).eval L +
            (S + 1) * (opv1HeightPoly g).eval ((maxPolyFin (fun j => relOPV1LenPoly (hs j))).eval L) ≤
            (S + 1) * ((sumPolyFin (fun j => opv1HeightPoly (hs j))).add
              ((opv1HeightPoly g).comp (maxPolyFin (fun j => relOPV1LenPoly (hs j))))).eval L := by
          rw [← Nat.mul_add]
          exact Nat.mul_le_mul_left (S + 1) (Nat.le_trans (Nat.add_le_add_left hcomp _) hpoly)
        change (seqOPV1CPS _ (fun j => evalRelOPV1CPS dec sig (hs j) xs)
          (fun ys env' => evalRelOPV1CPS dec sig g ys k_ret env') env).height ≤
          (S + 1) * ((sumPolyFin (fun j => opv1HeightPoly (hs j))).add
            ((opv1HeightPoly g).comp (maxPolyFin (fun j => relOPV1LenPoly (hs j))))).eval L + hk
        dsimp only [L'] at h1
        exact Nat.le_trans h1 (Nat.le_trans (Nat.add_assoc _ _ _).symm.le (Nat.add_le_add_right hmul hk))
  | _, sig, _, .lrn base step0 step1 bound, xs, L, hxs, hsig => by
      dsimp only [SigSpecOK] at hsig
      rcases hsig with ⟨hb, hbd, hs0, hs1⟩
      let rest := tailEnv xs
      have hrest : maxBitLen rest ≤ L := Nat.le_trans (maxBitLen_tailEnv_le xs) hxs
      let prevLen := (PolyBound.id.max ((relOPV1LenPoly base).max (relOPV1LenPoly bound))).eval L
      let perBit := (((opv1HeightPoly step0).max (opv1HeightPoly step1)).comp
        (PolyBound.id.max ((relOPV1LenPoly base).max (relOPV1LenPoly bound)))).add
        (opv1HeightPoly bound)
      have hcur_spec : ∀ cur : Nat, cur ≤ xs 0 →
          (∀ k_ret env y, EnvMatch env y →
            ∃ env', EnvMatch env' y ∧ (∀ y', EnvMatch env' y' → EnvMatch env y') ∧
              (∀ y', EnvMatch env' y' →
                evalLRN (evalRelOPV1_i (refOracle dec y') base rest)
                  (fun c p => evalRelOPV1_i (refOracle dec y') step0 (consEnv c (consEnv p rest)))
                  (fun c p => evalRelOPV1_i (refOracle dec y') step1 (consEnv c (consEnv p rest)))
                  (fun c => evalRelOPV1_i (refOracle dec y') bound (consEnv c rest)) cur =
                evalLRN (evalRelOPV1_i (refOracle dec y) base rest)
                  (fun c p => evalRelOPV1_i (refOracle dec y) step0 (consEnv c (consEnv p rest)))
                  (fun c p => evalRelOPV1_i (refOracle dec y) step1 (consEnv c (consEnv p rest)))
                  (fun c => evalRelOPV1_i (refOracle dec y) bound (consEnv c rest)) cur) ∧
              (evalLRNOPV1CPS (evalRelOPV1CPS dec sig base rest)
                (fun c p => evalRelOPV1CPS dec sig step0 (consEnv c (consEnv p rest)))
                (fun c p => evalRelOPV1CPS dec sig step1 (consEnv c (consEnv p rest)))
                (fun c => evalRelOPV1CPS dec sig bound (consEnv c rest)) cur k_ret env).eval y =
                (k_ret (evalLRN (evalRelOPV1_i (refOracle dec y) base rest)
                  (fun c p => evalRelOPV1_i (refOracle dec y) step0 (consEnv c (consEnv p rest)))
                  (fun c p => evalRelOPV1_i (refOracle dec y) step1 (consEnv c (consEnv p rest)))
                  (fun c => evalRelOPV1_i (refOracle dec y) bound (consEnv c rest)) cur) env').eval y) ∧
          (∀ k_ret hk env,
            (∀ a env', (∀ y', EnvMatch env' y' → EnvMatch env y') →
              (∀ y', EnvMatch env' y' →
                a = evalLRN (evalRelOPV1_i (refOracle dec y') base rest)
                  (fun c p => evalRelOPV1_i (refOracle dec y') step0 (consEnv c (consEnv p rest)))
                  (fun c p => evalRelOPV1_i (refOracle dec y') step1 (consEnv c (consEnv p rest)))
                  (fun c => evalRelOPV1_i (refOracle dec y') bound (consEnv c rest)) cur) →
              (k_ret a env').height ≤ hk) →
            (evalLRNOPV1CPS (evalRelOPV1CPS dec sig base rest)
              (fun c p => evalRelOPV1CPS dec sig step0 (consEnv c (consEnv p rest)))
              (fun c p => evalRelOPV1CPS dec sig step1 (consEnv c (consEnv p rest)))
              (fun c => evalRelOPV1CPS dec sig bound (consEnv c rest)) cur k_ret env).height ≤
              (S + 1) * (opv1HeightPoly base).eval L + bitLen cur * ((S + 1) * perBit.eval L) + hk) := by
        intro cur
        induction cur using Nat.strongRecOn with
        | ind cur ih =>
            intro hcur
            cases cur with
            | zero =>
                have ib := evalRelOPV1CPS_spec dec S sig base rest L hrest hb
                refine ⟨fun k_ret env y hm => ?_, fun k_ret hk env hhk => ?_⟩
                · obtain ⟨env', hm', hext, hconst, hev⟩ := ib.1 k_ret env y hm
                  refine ⟨env', hm', hext, ?_, ?_⟩
                  · intro y' hy'; rw [evalLRN, evalLRN]; exact hconst y' hy'
                  · rw [evalLRNOPV1CPS, evalLRN]; exact hev
                · rw [evalLRNOPV1CPS, bitLen_zero, Nat.zero_mul, Nat.add_zero]
                  exact ib.2 k_ret hk env fun a env' hext ha =>
                    hhk a env' hext fun y' hy' => by rw [evalLRN]; exact ha y' hy'
            | succ m =>
                let c := m + 1
                have hc_le : c ≤ xs 0 := hcur
                have hdiv_le : c / 2 ≤ xs 0 := Nat.le_trans (Nat.div_le_self _ _) hc_le
                have hcL : maxBitLen (consEnv c rest) ≤ L := by
                  rw [maxBitLen_consEnv]
                  exact Nat.max_le.mpr
                    ⟨Nat.le_trans (bitLen_mono hc_le) (Nat.le_trans (bitLen_le_maxBitLen xs 0) hxs),
                      hrest⟩
                obtain ⟨ih1, ih2⟩ := ih (c / 2) (by omega) hdiv_le
                have ih_bd := evalRelOPV1CPS_spec dec S sig bound (consEnv c rest) L hcL hbd
                have hprev_len : ∀ (y : Fin D → Bool),
                    bitLen (evalLRN (evalRelOPV1_i (refOracle dec y) base rest)
                      (fun c' p => evalRelOPV1_i (refOracle dec y) step0 (consEnv c' (consEnv p rest)))
                      (fun c' p => evalRelOPV1_i (refOracle dec y) step1 (consEnv c' (consEnv p rest)))
                      (fun c' => evalRelOPV1_i (refOracle dec y) bound (consEnv c' rest))
                      (c / 2)) ≤
                      ((relOPV1LenPoly base).max (relOPV1LenPoly bound)).eval L := by
                  intro y
                  cases hcd : c / 2 with
                  | zero =>
                      rw [evalLRN]
                      exact Nat.le_trans (relOPV1_i_poly_bitLen (refOracle dec y) base rest)
                        (Nat.le_trans ((relOPV1LenPoly base).eval_mono hrest)
                          (PolyBound.le_eval_max_left _ _ L))
                  | succ k =>
                      rw [evalLRN]
                      have hkL : maxBitLen (consEnv (k + 1) rest) ≤ L := by
                        rw [maxBitLen_consEnv]
                        exact Nat.max_le.mpr
                          ⟨Nat.le_trans (bitLen_mono (by omega : k + 1 ≤ xs 0))
                            (Nat.le_trans (bitLen_le_maxBitLen xs 0) hxs), hrest⟩
                      exact Nat.le_trans (bitLen_min_le_right _ _)
                        (Nat.le_trans (relOPV1_i_poly_bitLen (refOracle dec y) bound _)
                          (Nat.le_trans ((relOPV1LenPoly bound).eval_mono hkL)
                            (PolyBound.le_eval_max_right _ _ L)))
                have harg_len : ∀ (y : Fin D → Bool) (prev : Nat),
                    prev = evalLRN (evalRelOPV1_i (refOracle dec y) base rest)
                      (fun c' p => evalRelOPV1_i (refOracle dec y) step0 (consEnv c' (consEnv p rest)))
                      (fun c' p => evalRelOPV1_i (refOracle dec y) step1 (consEnv c' (consEnv p rest)))
                      (fun c' => evalRelOPV1_i (refOracle dec y) bound (consEnv c' rest))
                      (c / 2) →
                    maxBitLen (consEnv c (consEnv prev rest)) ≤ prevLen := by
                  intro y prev hp
                  have hLle : L ≤ prevLen := Nat.le_trans (Nat.le_succ L) (by
                    simpa only [PolyBound.eval_id] using PolyBound.le_eval_max_left PolyBound.id
                      ((relOPV1LenPoly base).max (relOPV1LenPoly bound)) L)
                  rw [maxBitLen_consEnv, maxBitLen_consEnv]
                  exact Nat.max_le.mpr
                    ⟨Nat.le_trans (Nat.le_trans (bitLen_mono hc_le)
                        (Nat.le_trans (bitLen_le_maxBitLen xs 0) hxs)) hLle,
                      Nat.max_le.mpr
                        ⟨Nat.le_trans (hp ▸ hprev_len y)
                            (PolyBound.le_eval_max_right PolyBound.id _ L),
                          Nat.le_trans hrest hLle⟩⟩
                refine ⟨fun k_ret env y hm => ?_, fun k_ret hk env hhk => ?_⟩
                · obtain ⟨env1, hm1, hext1, hconst1, hev1⟩ := ih1 _ env y hm
                  let prev := evalLRN (evalRelOPV1_i (refOracle dec y) base rest)
                    (fun c' p => evalRelOPV1_i (refOracle dec y) step0 (consEnv c' (consEnv p rest)))
                    (fun c' p => evalRelOPV1_i (refOracle dec y) step1 (consEnv c' (consEnv p rest)))
                    (fun c' => evalRelOPV1_i (refOracle dec y) bound (consEnv c' rest)) (c / 2)
                  have hmaxP := harg_len y prev rfl
                  by_cases hmod : (m + 1) % 2 = 0
                  · obtain ⟨env2, hm2, hext2, hconst2, hev2⟩ :=
                      (evalRelOPV1CPS_spec dec S sig step0
                        (consEnv c (consEnv prev rest)) prevLen hmaxP hs0).1
                        (fun raw env2 => evalRelOPV1CPS dec sig bound (consEnv c rest)
                          (fun bd env3 => k_ret (Nat.min raw bd) env3) env2) env1 y hm1
                    obtain ⟨env3, hm3, hext3, hconst3, hev3⟩ := ih_bd.1
                      (fun bd env3 => k_ret (Nat.min (evalRelOPV1_i (refOracle dec y) step0
                        (consEnv c (consEnv prev rest))) bd) env3) env2 y hm2
                    refine ⟨env3, hm3, fun y' hy' => hext1 y' (hext2 y' (hext3 y' hy')),
                      fun y' hy' => ?_, ?_⟩
                    · have hc1 := hconst1 y' (hext2 y' (hext3 y' hy'))
                      have hc2 := hconst2 y' (hext3 y' hy')
                      have hc3 := hconst3 y' hy'
                      dsimp only [c] at hc1 hc2 hc3
                      change evalLRN _ _ _ _ (m + 1) = evalLRN _ _ _ _ (m + 1)
                      rw [evalLRN, evalLRN]
                      simp only [hmod, ↓reduceIte]
                      have hpr : evalLRN (evalRelOPV1_i (refOracle dec y') base rest)
                          (fun c' p => evalRelOPV1_i (refOracle dec y') step0 (consEnv c' (consEnv p rest)))
                          (fun c' p => evalRelOPV1_i (refOracle dec y') step1 (consEnv c' (consEnv p rest)))
                          (fun c' => evalRelOPV1_i (refOracle dec y') bound (consEnv c' rest))
                            ((m + 1) / 2) = prev := hc1
                      rw [hpr, hc2, hc3]
                    · rw [evalLRNOPV1CPS, hev1]
                      dsimp only [c] at hev2 hev3
                      simp only [hmod, ↓reduceIte]
                      rw [hev2, hev3, evalLRN]
                      simp only [hmod, ↓reduceIte]
                      rfl
                  · obtain ⟨env2, hm2, hext2, hconst2, hev2⟩ :=
                      (evalRelOPV1CPS_spec dec S sig step1
                        (consEnv c (consEnv prev rest)) prevLen hmaxP hs1).1
                        (fun raw env2 => evalRelOPV1CPS dec sig bound (consEnv c rest)
                          (fun bd env3 => k_ret (Nat.min raw bd) env3) env2) env1 y hm1
                    obtain ⟨env3, hm3, hext3, hconst3, hev3⟩ := ih_bd.1
                      (fun bd env3 => k_ret (Nat.min (evalRelOPV1_i (refOracle dec y) step1
                        (consEnv c (consEnv prev rest))) bd) env3) env2 y hm2
                    refine ⟨env3, hm3, fun y' hy' => hext1 y' (hext2 y' (hext3 y' hy')),
                      fun y' hy' => ?_, ?_⟩
                    · have hc1 := hconst1 y' (hext2 y' (hext3 y' hy'))
                      have hc2 := hconst2 y' (hext3 y' hy')
                      have hc3 := hconst3 y' hy'
                      dsimp only [c] at hc1 hc2 hc3
                      change evalLRN _ _ _ _ (m + 1) = evalLRN _ _ _ _ (m + 1)
                      rw [evalLRN, evalLRN]
                      simp only [hmod, ↓reduceIte]
                      have hpr : evalLRN (evalRelOPV1_i (refOracle dec y') base rest)
                          (fun c' p => evalRelOPV1_i (refOracle dec y') step0 (consEnv c' (consEnv p rest)))
                          (fun c' p => evalRelOPV1_i (refOracle dec y') step1 (consEnv c' (consEnv p rest)))
                          (fun c' => evalRelOPV1_i (refOracle dec y') bound (consEnv c' rest))
                            ((m + 1) / 2) = prev := hc1
                      rw [hpr, hc2, hc3]
                    · rw [evalLRNOPV1CPS, hev1]
                      dsimp only [c] at hev2 hev3
                      simp only [hmod, ↓reduceIte]
                      rw [hev2, hev3, evalLRN]
                      simp only [hmod, ↓reduceIte]
                      rfl
                · rw [evalLRNOPV1CPS]
                  have hcont : ∀ prev env1,
                      (∀ y', EnvMatch env1 y' → EnvMatch env y') →
                      (∀ y', EnvMatch env1 y' →
                        prev = evalLRN (evalRelOPV1_i (refOracle dec y') base rest)
                          (fun c' p => evalRelOPV1_i (refOracle dec y') step0
                            (consEnv c' (consEnv p rest)))
                          (fun c' p => evalRelOPV1_i (refOracle dec y') step1
                            (consEnv c' (consEnv p rest)))
                          (fun c' => evalRelOPV1_i (refOracle dec y') bound
                            (consEnv c' rest)) (c / 2)) →
                      ((if c % 2 = 0 then
                          evalRelOPV1CPS dec sig step0 (consEnv c (consEnv prev rest))
                        else
                          evalRelOPV1CPS dec sig step1 (consEnv c (consEnv prev rest)))
                        (fun raw env2 =>
                          evalRelOPV1CPS dec sig bound (consEnv c rest)
                            (fun bd env3 => k_ret (Nat.min raw bd) env3) env2) env1).height ≤
                        (S + 1) * perBit.eval L + hk := by
                    intro prev env1 hext1 hprev
                    let yw := witnessEnv env1
                    have hmaxP := harg_len yw prev (hprev yw (envMatch_witnessEnv env1))
                    have hbd_cont : ∀ raw env2,
                        (∀ y', EnvMatch env2 y' → EnvMatch env1 y') →
                        (∀ y', EnvMatch env2 y' →
                          raw = evalRelOPV1_i (refOracle dec y')
                            (if c % 2 = 0 then step0 else step1) (consEnv c (consEnv prev rest))) →
                        (evalRelOPV1CPS dec sig bound (consEnv c rest)
                          (fun bd env3 => k_ret (Nat.min raw bd) env3) env2).height ≤
                          (S + 1) * (opv1HeightPoly bound).eval L + hk := by
                      intro raw env2 hext2 hraw
                      apply ih_bd.2 _ hk env2
                      intro bd env3 hext3 hbd3
                      apply hhk (Nat.min raw bd) env3 (fun y' hy' => hext1 y' (hext2 y' (hext3 y' hy')))
                      intro y' hy'
                      have hp' := hprev y' (hext2 y' (hext3 y' hy'))
                      have hr' := hraw y' (hext3 y' hy')
                      have hb' := hbd3 y' hy'
                      change Nat.min raw bd = evalLRN _ _ _ _ (m + 1)
                      rw [evalLRN]
                      by_cases hmod : c % 2 = 0
                      · have hmod' : (m + 1) % 2 = 0 := hmod
                        simp only [hmod, ↓reduceIte] at hr'
                        simp only [hmod', ↓reduceIte]
                        rw [hr', hb', ← hp']
                      · have hmod' : (m + 1) % 2 ≠ 0 := hmod
                        simp only [hmod, ↓reduceIte] at hr'
                        simp only [hmod', ↓reduceIte]
                        rw [hr', hb', ← hp']
                    have hst_h : ((if c % 2 = 0 then
                          evalRelOPV1CPS dec sig step0 (consEnv c (consEnv prev rest))
                        else
                          evalRelOPV1CPS dec sig step1 (consEnv c (consEnv prev rest)))
                        (fun raw env2 =>
                          evalRelOPV1CPS dec sig bound (consEnv c rest)
                            (fun bd env3 => k_ret (Nat.min raw bd) env3) env2) env1).height ≤
                        (S + 1) * (((opv1HeightPoly step0).max (opv1HeightPoly step1)).comp
                          (PolyBound.id.max ((relOPV1LenPoly base).max (relOPV1LenPoly bound)))).eval L +
                          ((S + 1) * (opv1HeightPoly bound).eval L + hk) := by
                      have hcomp := PolyBound.le_eval_comp
                        ((opv1HeightPoly step0).max (opv1HeightPoly step1))
                        (PolyBound.id.max ((relOPV1LenPoly base).max (relOPV1LenPoly bound))) L
                      by_cases hmod : c % 2 = 0
                      · simp only [hmod, ↓reduceIte] at hbd_cont ⊢
                        have h0 := (evalRelOPV1CPS_spec dec S sig step0
                          (consEnv c (consEnv prev rest)) prevLen hmaxP hs0).2 _
                          ((S + 1) * (opv1HeightPoly bound).eval L + hk) env1 hbd_cont
                        have hmax := PolyBound.le_eval_max_left (opv1HeightPoly step0)
                          (opv1HeightPoly step1) prevLen
                        exact Nat.le_trans h0 (Nat.add_le_add_right
                          (Nat.mul_le_mul_left (S + 1) (Nat.le_trans hmax hcomp)) _)
                      · simp only [hmod, ↓reduceIte] at hbd_cont ⊢
                        have h1 := (evalRelOPV1CPS_spec dec S sig step1
                          (consEnv c (consEnv prev rest)) prevLen hmaxP hs1).2 _
                          ((S + 1) * (opv1HeightPoly bound).eval L + hk) env1 hbd_cont
                        have hmax := PolyBound.le_eval_max_right (opv1HeightPoly step0)
                          (opv1HeightPoly step1) prevLen
                        exact Nat.le_trans h1 (Nat.add_le_add_right
                          (Nat.mul_le_mul_left (S + 1) (Nat.le_trans hmax hcomp)) _)
                    have hadd := PolyBound.le_eval_add
                      (((opv1HeightPoly step0).max (opv1HeightPoly step1)).comp
                        (PolyBound.id.max ((relOPV1LenPoly base).max (relOPV1LenPoly bound))))
                      (opv1HeightPoly bound) L
                    have hmul : (S + 1) * (((opv1HeightPoly step0).max (opv1HeightPoly step1)).comp
                          (PolyBound.id.max ((relOPV1LenPoly base).max (relOPV1LenPoly bound)))).eval L +
                        (S + 1) * (opv1HeightPoly bound).eval L ≤ (S + 1) * perBit.eval L := by
                      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left (S + 1) hadd
                    exact Nat.le_trans hst_h (Nat.le_trans (Nat.add_assoc _ _ _).symm.le
                      (Nat.add_le_add_right hmul hk))
                  have hrec := ih2 _ ((S + 1) * perBit.eval L + hk) env hcont
                  have hbl : bitLen c = bitLen (c / 2) + 1 := bitLen_pos (by dsimp only [c]; omega)
                  have hmul' : bitLen c * ((S + 1) * perBit.eval L) =
                      bitLen (c / 2) * ((S + 1) * perBit.eval L) + (S + 1) * perBit.eval L := by
                    rw [hbl, Nat.add_mul, Nat.one_mul]
                  dsimp only [c] at hrec hmul'
                  rw [hmul', ← Nat.add_assoc, Nat.add_assoc _ ((S + 1) * perBit.eval L) hk]
                  exact hrec
      refine ⟨fun k_ret env y hm => ?_, fun k_ret hk env hhk => ?_⟩
      · obtain ⟨env', hm', hext, hconst, hev⟩ := (hcur_spec (xs 0) (Nat.le_refl _)).1 k_ret env y hm
        refine ⟨env', hm', hext, fun y' hy' => ?_, ?_⟩
        · simp only [evalRelOPV1_i]; exact hconst y' hy'
        · simp only [evalRelOPV1CPS, evalRelOPV1_i]; exact hev
      · have h0 := (hcur_spec (xs 0) (Nat.le_refl _)).2 k_ret hk env
          (fun a env' hext ha => hhk a env' hext fun y' hy' => by
            simp only [evalRelOPV1_i]; exact ha y' hy')
        have hbl : bitLen (xs 0) ≤ PolyBound.id.eval L :=
          Nat.le_trans (bitLen_le_maxBitLen xs 0) (Nat.le_trans hxs (by
            rw [PolyBound.eval_id]; exact Nat.le_succ _))
        have hadd := PolyBound.le_eval_add (opv1HeightPoly base) (PolyBound.id.mul perBit) L
        have hmul := PolyBound.eval_mul PolyBound.id perBit L
        have hmul2 : bitLen (xs 0) * ((S + 1) * perBit.eval L) ≤
            (S + 1) * (PolyBound.id.mul perBit).eval L := by
          rw [hmul, Nat.mul_left_comm]
          exact Nat.mul_le_mul_left (S + 1) (Nat.mul_le_mul_right (perBit.eval L) hbl)
        have hmulS : (S + 1) * (opv1HeightPoly base).eval L +
            (S + 1) * (PolyBound.id.mul perBit).eval L ≤
            (S + 1) * ((opv1HeightPoly base).add (PolyBound.id.mul perBit)).eval L := by
          rw [← Nat.mul_add]; exact Nat.mul_le_mul_left (S + 1) hadd
        change (evalLRNOPV1CPS (evalRelOPV1CPS dec sig base rest) _ _ _ (xs 0) k_ret env).height ≤
          (S + 1) * ((opv1HeightPoly base).add (PolyBound.id.mul perBit)).eval L + hk
        exact Nat.le_trans h0 (Nat.add_le_add_right
          (Nat.le_trans (Nat.add_le_add_left hmul2 _) hmulS) hk)
  | _ + 1, sig, _, .sigmaOracle bound pred, xs, L, hxs, hsig => by
      dsimp only [SigSpecOK] at hsig
      rcases hsig with ⟨hbd, hsig⟩
      have ib := evalRelOPV1CPS_spec dec S sig bound xs L hxs hbd
      have eval_sigmaOracle_eq_ite_decide : ∀ α : Oracle,
          evalRelOPV1_i α (.sigmaOracle bound pred) xs =
            if decide (∃ w ≤ evalRelOPV1_i α bound xs, evalRelOPV1_i α pred (consEnv w xs) ≠ 0) then 1 else 0 := by
        intro α
        by_cases h : ∃ w ≤ evalRelOPV1_i α bound xs, evalRelOPV1_i α pred (consEnv w xs) ≠ 0
        · simp only [decide_eq_true h, ↓reduceIte]
          exact (evalRelOPV1_i_sigmaOracle_iff α bound pred xs).mpr h
        · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
          have hle : evalRelOPV1_i α (.sigmaOracle bound pred) xs ≤ 1 := by
            dsimp only [evalRelOPV1_i]; split <;> omega
          have hne : evalRelOPV1_i α (.sigmaOracle bound pred) xs ≠ 1 :=
            fun h1 => h ((evalRelOPV1_i_sigmaOracle_iff α bound pred xs).mp h1)
          omega
      refine ⟨fun k_ret env y hm => ?_, fun k_ret hk env hhk => ?_⟩
      · obtain ⟨env1, hm1, hext1, hconst1, hev1⟩ := ib.1 _ env y hm
        let bval := evalRelOPV1_i (refOracle dec y) bound xs
        have hbl : bval < 2 ^ ((relOPV1LenPoly bound).eval L) :=
          bitLen_le_iff_lt_two_pow.mp (Nat.le_trans
            (relOPV1_i_poly_bitLen (refOracle dec y) bound xs)
            ((relOPV1LenPoly bound).eval_mono hxs))
        obtain ⟨_, hsig_ev⟩ := hsig xs bval hxs hbl
        obtain ⟨env2, hm2, hext2, hconst2, hev2⟩ :=
          eval_spliceDT (sig.get pred xs bval) (fun b env' => k_ret (if b then 1 else 0) env') env1 y hm1
        have hsig_eq : (if (sig.get pred xs bval).eval y then 1 else 0) =
            evalRelOPV1_i (refOracle dec y) (.sigmaOracle bound pred) xs := by
          rw [hsig_ev y, eval_sigmaOracle_eq_ite_decide (refOracle dec y)]
        refine ⟨env2, hm2, fun y' hy' => hext1 y' (hext2 y' hy'), fun y' hy' => ?_, ?_⟩
        · have hyb : evalRelOPV1_i (refOracle dec y') bound xs = bval := hconst1 y' (hext2 y' hy')
          have hysig := (hsig xs bval hxs hbl).2 y'
          have hsc := hconst2 y' hy'
          rw [hysig, hsig_ev y] at hsc
          rw [eval_sigmaOracle_eq_ite_decide (refOracle dec y'),
              eval_sigmaOracle_eq_ite_decide (refOracle dec y), hyb]
          change (if decide (∃ w ≤ bval, evalRelOPV1_i (refOracle dec y') pred (consEnv w xs) ≠ 0) then 1 else 0) =
            if decide (∃ w ≤ bval, evalRelOPV1_i (refOracle dec y) pred (consEnv w xs) ≠ 0) then 1 else 0
          rw [hsc]
        · dsimp only [evalRelOPV1CPS]
          rw [hev1, hev2, hsig_eq]
      · dsimp only [evalRelOPV1CPS]
        have hcont : ∀ bval env1,
            (∀ y', EnvMatch env1 y' → EnvMatch env y') →
            (∀ y', EnvMatch env1 y' → bval = evalRelOPV1_i (refOracle dec y') bound xs) →
            (spliceDT (sig.get pred xs bval) (fun b env2 => k_ret (if b then 1 else 0) env2) env1).height ≤
              (S + 1) + hk := by
          intro bval env1 hext1 hbval
          let yw := witnessEnv env1
          have hbw : bval = evalRelOPV1_i (refOracle dec yw) bound xs :=
            hbval yw (envMatch_witnessEnv env1)
          have hbl : bval < 2 ^ ((relOPV1LenPoly bound).eval L) := by
            rw [hbw]
            exact bitLen_le_iff_lt_two_pow.mp (Nat.le_trans
              (relOPV1_i_poly_bitLen (refOracle dec yw) bound xs)
              ((relOPV1LenPoly bound).eval_mono hxs))
          obtain ⟨hsig_h, hsig_ev⟩ := hsig xs bval hxs hbl
          have hsp := height_spliceDT_le (sig.get pred xs bval)
            (fun b env2 => k_ret (if b then 1 else 0) env2) hk env1
            (fun b env2 hext2 hev_b => hhk (if b then 1 else 0) env2
              (fun y' hy' => hext1 y' (hext2 y' hy'))
              (fun y' hy' => by
                have hyb := hbval y' (hext2 y' hy')
                have heb := hev_b y' hy'
                rw [hsig_ev y'] at heb
                rw [← heb, eval_sigmaOracle_eq_ite_decide (refOracle dec y'), ← hyb]))
          exact Nat.le_trans hsp (Nat.add_le_add_right (Nat.le_succ_of_le hsig_h) hk)
        have h1 := ib.2 _ ((S + 1) + hk) env hcont
        have hadd := PolyBound.le_eval_add (opv1HeightPoly bound) (PolyBound.const 0) L
        have hconst0 : (PolyBound.const 0).eval L = 1 := PolyBound.eval_const 0 L
        have hmul : (S + 1) * (opv1HeightPoly bound).eval L + (S + 1) ≤
            (S + 1) * ((opv1HeightPoly bound).add (PolyBound.const 0)).eval L := by
          calc (S + 1) * (opv1HeightPoly bound).eval L + (S + 1)
              = (S + 1) * ((opv1HeightPoly bound).eval L + (PolyBound.const 0).eval L) := by
                rw [hconst0, Nat.mul_add, Nat.mul_one]
            _ ≤ (S + 1) * ((opv1HeightPoly bound).add (PolyBound.const 0)).eval L :=
                Nat.mul_le_mul_left (S + 1) hadd
        change (evalRelOPV1CPS dec sig bound xs
          (fun bval env1 => spliceDT (sig.get pred xs bval) (fun b env2 => k_ret (if b then 1 else 0) env2) env1)
          env).height ≤ (S + 1) * ((opv1HeightPoly bound).add (PolyBound.const 0)).eval L + hk
        exact Nat.le_trans h1 (Nat.le_trans (Nat.add_assoc _ _ _).symm.le
          (Nat.add_le_add_right hmul hk))

/-- Compile a `RelOraclePV1Func_i lvl k` function `f` into a concrete `BlockDT D Nat`. -/
def compileOPV1DT {D lvl k : Nat} (dec : Nat → Option (Sum Bool (Fin D)))
    (sig : SigLookup D lvl) (f : RelOraclePV1Func_i lvl k) (xs : Fin k → Nat) : BlockDT D Nat :=
  evalRelOPV1CPS dec sig f xs (fun a _ => .leaf a) []

/-- Specification of `compileOPV1DT`: exact evaluation and height `≤ (S + 1) * (opv1HeightPoly f).eval L`
under `SigSpecOK dec S sig f L`. -/
theorem compileOPV1DT_spec {D lvl k : Nat} (dec : Nat → Option (Sum Bool (Fin D))) (S : Nat)
    (sig : SigLookup D lvl) (f : RelOraclePV1Func_i lvl k) (xs : Fin k → Nat) (L : Nat)
    (hxs : maxBitLen xs ≤ L) (hsig : SigSpecOK dec S sig f L) :
    (compileOPV1DT dec sig f xs).height ≤ (S + 1) * (opv1HeightPoly f).eval L ∧
    ∀ y : Fin D → Bool,
      (compileOPV1DT dec sig f xs).eval y = evalRelOPV1_i (refOracle dec y) f xs := by
  have hspec := evalRelOPV1CPS_spec dec S sig f xs L hxs hsig
  refine ⟨?_, fun y => ?_⟩
  · have h0 := hspec.2 (fun a _ => .leaf a) 0 [] (fun _ _ _ _ => by simp [BlockDT.height])
    simpa [compileOPV1DT] using h0
  · obtain ⟨_, _, _, _, hev⟩ := hspec.1 (fun a _ => .leaf a) [] y (fun _ _ h => by cases h)
    simpa [compileOPV1DT, BlockDT.eval] using hev

/-- Constructive enumeration of all vectors `xs : Fin k → Nat` satisfying `maxBitLen xs ≤ L`. -/
def allTuplesBitLen (k L : Nat) : List (Fin k → Nat) :=
  enumFun k (List.range (2 ^ L))

/-- Length of `allTuplesBitLen k L` equals `2 ^ (k * L)`. -/
theorem allTuplesBitLen_length (k L : Nat) :
    (allTuplesBitLen k L).length = 2 ^ (k * L) := by
  rw [allTuplesBitLen, enumFun_length, List.length_range, ← Nat.pow_mul, Nat.mul_comm L k]

/-- Membership characterization of `allTuplesBitLen k L` via `maxBitLen xs ≤ L`. -/
theorem mem_allTuplesBitLen {k L : Nat} (xs : Fin k → Nat) :
    xs ∈ allTuplesBitLen k L ↔ maxBitLen xs ≤ L := by
  rw [allTuplesBitLen, mem_enumFun]
  constructor
  · intro h
    apply maxBitLen_le; intro j
    exact bitLen_le_iff_lt_two_pow.mpr (List.mem_range.mp (h j))
  · intro h j
    apply List.mem_range.mpr
    exact bitLen_le_iff_lt_two_pow.mp (Nat.le_trans (bitLen_le_maxBitLen xs j) h)

/-- Single `.sigmaOracle bound pred` task descriptor at level `lvl` (`pred` at level `lvl`). -/
structure SigmaCallTask (lvl : Nat) where
  arity : Nat
  bound : RelOraclePV1Func_i (lvl + 1) arity
  pred : RelOraclePV1Func_i lvl (arity + 1)
  inMaxBLPoly : PolyBound

/-- Formula compilation task descriptor for `Σ^b_lvl(α) ∪ Π^b_lvl(α)` formulas. -/
structure FormTask (lvl : Nat) where
  ctx : Nat
  form : RelBussForm ctx
  inMaxBLPoly : PolyBound
  isLevel : IsRelSigmaKb lvl form = true ∨ IsRelPiKb lvl form = true

/-- Lower-level function compilation task descriptor parameterized by bit-length `PolyBound`. -/
structure OPV1Task (lvl : Nat) where
  arity : Nat
  fn : RelOraclePV1Func_i lvl arity
  inMaxBLPoly : PolyBound

private def concatFin {α : Type} : {m : Nat} → (Fin m → List α) → List α
  | 0, _ => []
  | _ + 1, f => f 0 ++ concatFin (fun j => f j.succ)

private theorem mem_concatFin {α : Type} {x : α} :
    ∀ {m : Nat} (f : Fin m → List α), (∃ j, x ∈ f j) → x ∈ concatFin f
  | 0, _, ⟨j, _⟩ => Fin.elim0 j
  | _ + 1, f, ⟨j, hj⟩ => by
      dsimp only [concatFin]
      cases j using Fin.cases with
      | zero => exact List.mem_append_left _ hj
      | succ j' => exact List.mem_append_right _ (mem_concatFin (fun i => f i.succ) ⟨j', hj⟩)

private def collectSigmaCallsAux :
    ∀ {lvl k : Nat}, RelOraclePV1Func_i lvl k → PolyBound → List (SigmaCallTask (lvl - 1))
  | _, _, .zero _, _ | _, _, .proj _, _ | _, _, .s0, _ | _, _, .s1, _ | _, _, .half, _
  | _, _, .smash, _ | _, _, .cond, _ | _, _, .eqB, _ | _, _, .leB, _ | _, _, .oracle, _ => []
  | _, _, .comp g hs, P =>
      let P' := (maxPolyFin (fun j => relOPV1LenPoly (hs j))).comp P
      collectSigmaCallsAux g P' ++ concatFin (fun j => collectSigmaCallsAux (hs j) P)
  | _, _, .lrn base step0 step1 bound, P =>
      let Pprev := (PolyBound.id.max ((relOPV1LenPoly base).max (relOPV1LenPoly bound))).comp P
      collectSigmaCallsAux base P ++ collectSigmaCallsAux bound P ++
        collectSigmaCallsAux step0 Pprev ++ collectSigmaCallsAux step1 Pprev
  | _, _, .sigmaOracle bound pred, P =>
      ⟨_, bound, pred, P⟩ :: collectSigmaCallsAux bound P

/-- Extract all `.sigmaOracle` calls invoked by `f : RelOraclePV1Func_i (lvl + 1) k` up to
bit-length polynomial `P`, recursively over `f`. -/
def collectSigmaCalls {lvl k : Nat} (f : RelOraclePV1Func_i (lvl + 1) k) (P : PolyBound) :
    List (SigmaCallTask lvl) :=
  collectSigmaCallsAux f P

/-- Convert a `SigmaCallTask lvl` into the corresponding `OPV1Task lvl` for its `pred`. -/
def sigmaCallToPredTask {lvl : Nat} (sc : SigmaCallTask lvl) : OPV1Task lvl :=
  ⟨sc.arity + 1, sc.pred, sc.inMaxBLPoly.max ((relOPV1LenPoly sc.bound).comp sc.inMaxBLPoly)⟩

/-- Convert a `FormTask (lvl + 1)` into the `OPV1Task lvl` for its witness verifier
`relWitnessCheckOPV1_i lvl`. -/
def formTaskToCheckTask {lvl : Nat} (ft : FormTask (lvl + 1)) : OPV1Task lvl :=
  let ψ := if IsRelSigmaKb (lvl + 1) ft.form then ft.form else relDualNegK ft.form
  ⟨ft.ctx + 1, relWitnessCheckOPV1_i lvl ψ,
    ft.inMaxBLPoly.max ((relWitBoundPoly2 ψ).comp ft.inMaxBLPoly)⟩

/-- Semantics of a `SigmaCallTask (lvl - 1)` being correctly collapsed into `sig : SigLookup D lvl`
at problem size `m`. -/
def SigmaCallSat {D : Nat} (dec : Nat → Option (Sum Bool (Fin D))) (S : Nat) :
    ∀ {lvl : Nat}, SigLookup D lvl → SigmaCallTask (lvl - 1) → Nat → Prop
  | 0, _, _, _ => True
  | _ + 1, sig, sc, m => ∀ xs bval,
      maxBitLen xs ≤ sc.inMaxBLPoly.eval m →
      bval < 2 ^ ((relOPV1LenPoly sc.bound).eval (sc.inMaxBLPoly.eval m)) →
      (sig.get sc.pred xs bval).height ≤ S ∧
      ∀ y : Fin D → Bool, (sig.get sc.pred xs bval).eval y =
        decide (∃ w ≤ bval, evalRelOPV1_i (refOracle dec y) sc.pred (consEnv w xs) ≠ 0)

private theorem sigSpecOK_of_collectSigmaCallsAux {D : Nat}
    (dec : Nat → Option (Sum Bool (Fin D))) (S : Nat) :
    ∀ {lvl : Nat} (sig : SigLookup D lvl) {k : Nat} (f : RelOraclePV1Func_i lvl k)
      (P : PolyBound) (m : Nat),
      (∀ sc ∈ collectSigmaCallsAux f P, SigmaCallSat dec S sig sc m) →
      SigSpecOK dec S sig f (P.eval m)
  | _, _, _, .zero _, _, _, _ | _, _, _, .proj _, _, _, _ | _, _, _, .s0, _, _, _
  | _, _, _, .s1, _, _, _ | _, _, _, .half, _, _, _ | _, _, _, .smash, _, _, _
  | _, _, _, .cond, _, _, _ | _, _, _, .eqB, _, _, _ | _, _, _, .leB, _, _, _
  | _, _, _, .oracle, _, _, _ => by simp only [SigSpecOK]
  | _, sig, _, .comp g hs, P, m, hcol => by
      dsimp only [collectSigmaCallsAux] at hcol
      dsimp only [SigSpecOK]
      refine ⟨?_, fun j => ?_⟩
      · have hg := sigSpecOK_of_collectSigmaCallsAux dec S sig g
          ((maxPolyFin (fun j => relOPV1LenPoly (hs j))).comp P) m
          (fun sc hsc => hcol sc (List.mem_append_left _ hsc))
        exact SigSpecOK.mono (PolyBound.le_eval_comp _ P m) hg
      · exact sigSpecOK_of_collectSigmaCallsAux dec S sig (hs j) P m
          (fun sc hsc => hcol sc (List.mem_append_right _
            (mem_concatFin (fun i => collectSigmaCallsAux (hs i) P) ⟨j, hsc⟩)))
  | _, sig, _, .lrn base step0 step1 bound, P, m, hcol => by
      dsimp only [collectSigmaCallsAux] at hcol
      dsimp only [SigSpecOK]
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact sigSpecOK_of_collectSigmaCallsAux dec S sig base P m
          (fun sc hsc => hcol sc (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ hsc))))
      · exact sigSpecOK_of_collectSigmaCallsAux dec S sig bound P m
          (fun sc hsc => hcol sc (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ hsc))))
      · exact SigSpecOK.mono (PolyBound.le_eval_comp _ P m)
          (sigSpecOK_of_collectSigmaCallsAux dec S sig step0 _ m
            (fun sc hsc => hcol sc (List.mem_append_left _
              (List.mem_append_right _ hsc))))
      · exact SigSpecOK.mono (PolyBound.le_eval_comp _ P m)
          (sigSpecOK_of_collectSigmaCallsAux dec S sig step1 _ m
            (fun sc hsc => hcol sc (List.mem_append_right _ hsc)))
  | _ + 1, sig, _, .sigmaOracle bound pred, P, m, hcol => by
      dsimp only [collectSigmaCallsAux, SigSpecOK] at hcol ⊢
      exact ⟨sigSpecOK_of_collectSigmaCallsAux dec S sig bound P m
          (fun sc hsc => hcol sc (List.mem_cons_of_mem _ hsc)),
        hcol _ List.mem_cons_self⟩

/-- Soundness of `collectSigmaCalls`: if `sig` satisfies every `sc ∈ collectSigmaCalls f P`, then
`SigSpecOK dec S sig f (P.eval m)` holds for all `m`. -/
theorem sigSpecOK_of_collectSigmaCalls {D lvl : Nat}
    (dec : Nat → Option (Sum Bool (Fin D))) (S : Nat) (sig : SigLookup D (lvl + 1))
    {k : Nat} (f : RelOraclePV1Func_i (lvl + 1) k) (P : PolyBound) (m : Nat)
    (hcol : ∀ sc ∈ collectSigmaCalls f P, ∀ xs bval,
      maxBitLen xs ≤ sc.inMaxBLPoly.eval m →
      bval < 2 ^ ((relOPV1LenPoly sc.bound).eval (sc.inMaxBLPoly.eval m)) →
      (sig.get sc.pred xs bval).height ≤ S ∧
      ∀ y : Fin D → Bool, (sig.get sc.pred xs bval).eval y =
        decide (∃ w ≤ bval, evalRelOPV1_i (refOracle dec y) sc.pred (consEnv w xs) ≠ 0)) :
    SigSpecOK dec S sig f (P.eval m) :=
  sigSpecOK_of_collectSigmaCallsAux dec S sig f P m fun sc hsc => hcol sc hsc

/-! ## Section 4: `d`-Layer Inductive Håstad Collapse for Sipser Formulas and `RelOraclePV1Func_i` -/

/-- Evaluate a `Sum Bool (Fin D)` atom under assignment `y : Fin D → Bool`. -/
def sumEval {D : Nat} (y : Fin D → Bool) : Sum Bool (Fin D) → Bool
  | .inl c => c
  | .inr idx => y idx

/-- Compose an oracle decoder `dec : Nat → Option (Sum Bool (Fin D))` with a variable-restriction
map `step : Fin D → Sum Bool (Fin D')`. -/
def composeDec {D D' : Nat} (dec : Nat → Option (Sum Bool (Fin D)))
    (step : Fin D → Sum Bool (Fin D')) : Nat → Option (Sum Bool (Fin D')) :=
  fun q => (dec q).map fun
    | .inl c => .inl c
    | .inr idx => step idx

/-- Composing `dec` with `step` agrees with evaluating `refOracle dec` on `sumEval y ∘ step`. -/
theorem refOracle_composeDec {D D' : Nat} (dec : Nat → Option (Sum Bool (Fin D)))
    (step : Fin D → Sum Bool (Fin D')) (y : Fin D' → Bool) :
    refOracle (composeDec dec step) y = refOracle dec (fun idx => sumEval y (step idx)) := by
  funext q
  dsimp only [refOracle, composeDec]
  cases dec q with
  | none => rfl
  | some r => cases r with
    | inl c => rfl
    | inr idx => cases hst : step idx <;> simp [Option.map, sumEval, hst]

/-- Restrict a `BlockDT D α` along a substitution `step : Fin D → Sum Bool (Fin D')`. -/
def restrictMapDT {D D' : Nat} {α : Type} (step : Fin D → Sum Bool (Fin D')) :
    BlockDT D α → BlockDT D' α
  | .leaf a => .leaf a
  | .node idx l r =>
      match step idx with
      | .inl false => restrictMapDT step l
      | .inl true => restrictMapDT step r
      | .inr idx' => .node idx' (restrictMapDT step l) (restrictMapDT step r)

/-- `restrictMapDT` never increases decision-tree height. -/
theorem height_restrictMapDT_le {D D' : Nat} {α : Type}
    (step : Fin D → Sum Bool (Fin D')) (dt : BlockDT D α) :
    (restrictMapDT step dt).height ≤ dt.height := by
  induction dt with
  | leaf _ => simp [restrictMapDT, BlockDT.height]
  | node idx l r ihl ihr =>
      dsimp only [restrictMapDT, BlockDT.height]
      cases step idx with
      | inl c =>
          cases c
          · exact Nat.le_trans ihl (by omega)
          · exact Nat.le_trans ihr (by omega)
      | inr idx' =>
          dsimp only [BlockDT.height]
          omega

/-- Evaluating `restrictMapDT step dt` at `y` equals evaluating `dt` at `fun idx => sumEval y (step idx)`. -/
@[simp] theorem eval_restrictMapDT {D D' : Nat} {α : Type}
    (step : Fin D → Sum Bool (Fin D')) (y : Fin D' → Bool) (dt : BlockDT D α) :
    (restrictMapDT step dt).eval y = dt.eval (fun idx => sumEval y (step idx)) := by
  induction dt with
  | leaf _ => rfl
  | node idx l r ihl ihr =>
      dsimp only [restrictMapDT]
      cases hs : step idx with
      | inl c =>
          have hev : sumEval y (step idx) = c := by rw [hs]; rfl
          cases c <;> simp [BlockDT.eval, hev, ihl, ihr]
      | inr idx' =>
          have hev : sumEval y (step idx) = y idx' := by rw [hs]; rfl
          dsimp only [BlockDT.eval]
          cases hy : y idx' <;> simp [hev, hy, ihl, ihr]

/-- Restriction step `Fin (D * B) → Sum Bool (Fin D)` corresponding to `evalProjVar isPos π`. -/
def projStep {D B Q P : Nat} (hB : 0 < B) (isPos : Bool) (π : ProjOutcome D B Q P)
    (idx : Fin (D * B)) : Sum Bool (Fin D) :=
  let bj := splitBlockIdx hB idx
  if ((π bj.1).2 bj.2).1 ≠ 0 then .inl (!isPos)
  else if ((π bj.1).1).1 ≠ 0 then .inl isPos
  else .inr bj.1

/-- `sumEval y (projStep hB isPos π idx)` matches `evalProjVar isPos π y`. -/
@[simp] theorem sumEval_projStep {D B Q P : Nat} (hB : 0 < B) (isPos : Bool)
    (π : ProjOutcome D B Q P) (y : Fin D → Bool) (idx : Fin (D * B)) :
    sumEval y (projStep hB isPos π idx) =
      evalProjVar isPos π y (splitBlockIdx hB idx).1 (splitBlockIdx hB idx).2 := by
  dsimp only [projStep, evalProjVar, sumEval]
  cases isPos <;>
  by_cases hc : ((π (splitBlockIdx hB idx).1).2 (splitBlockIdx hB idx).2).1 ≠ 0 <;>
  by_cases hs : ((π (splitBlockIdx hB idx).1).1).1 ≠ 0 <;>
  simp [hc, hs]

/-- Compose two `Sum Bool (Fin _)` restriction maps sequentially. -/
def composeStep {D₁ D₂ D₃ : Nat} (s₁ : Fin D₁ → Sum Bool (Fin D₂))
    (s₂ : Fin D₂ → Sum Bool (Fin D₃)) : Fin D₁ → Sum Bool (Fin D₃) :=
  fun i => match s₁ i with
    | .inl c => .inl c
    | .inr j => s₂ j

/-- Inner fanout `W k = 2 ^ (2 ^ (k + 3) * m)` of Sipser quantifier layer `k`. -/
def sipserInnerFan (m k : Nat) : Nat :=
  2 ^ (2 ^ (k + 3) * m)

/-- Positivity of `sipserInnerFan m k`. -/
theorem sipserInnerFan_pos (m k : Nat) : 0 < sipserInnerFan m k :=
  Nat.two_pow_pos _

/-- Prefix size `rowCount * 2^(4*m) * ∏_{t < k} W_t` for `k` outer Sipser layers (`k = 0` is
`rowCount * 2^(4*m)`). -/
def sipserPrefixSize (rowCount m : Nat) : Nat → Nat
  | 0 => rowCount * 2 ^ (4 * m)
  | k + 1 => sipserPrefixSize rowCount m k * sipserInnerFan m k

/-- Positivity of `sipserPrefixSize` whenever `0 < rowCount`. -/
theorem sipserPrefixSize_pos {rowCount m : Nat} (hR : 0 < rowCount) :
    ∀ k, 0 < sipserPrefixSize rowCount m k
  | 0 => Nat.mul_pos hR (Nat.two_pow_pos _)
  | k + 1 => Nat.mul_pos (sipserPrefixSize_pos hR k) (sipserInnerFan_pos m k)

/-- Geometric exponent identity for `sipserPrefixSize`:
`2^(3*m) * sipserPrefixSize rowCount m k ≤ 2 ^ (2 ^ (k + 3) * m)` whenever `rowCount ≤ 2 ^ m`. -/
theorem sipserPrefixSize_exp_le {rowCount m : Nat} (hR : rowCount ≤ 2 ^ m) :
    ∀ k : Nat, 2 ^ (3 * m) * sipserPrefixSize rowCount m k ≤ 2 ^ (2 ^ (k + 3) * m)
  | 0 => by
      dsimp only [sipserPrefixSize]
      calc 2 ^ (3 * m) * (rowCount * 2 ^ (4 * m))
          ≤ 2 ^ (3 * m) * (2 ^ m * 2 ^ (4 * m)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hR)
        _ = 2 ^ (3 * m + (m + 4 * m)) := by rw [← Nat.pow_add, ← Nat.pow_add]
        _ = 2 ^ (2 ^ (0 + 3) * m) := by
            congr 1; simp only [Nat.zero_add, show 2 ^ 3 = 8 from rfl]; omega
  | k + 1 => by
      dsimp only [sipserPrefixSize, sipserInnerFan]
      have ih := sipserPrefixSize_exp_le hR k
      calc 2 ^ (3 * m) * (sipserPrefixSize rowCount m k * 2 ^ (2 ^ (k + 3) * m))
          = (2 ^ (3 * m) * sipserPrefixSize rowCount m k) * 2 ^ (2 ^ (k + 3) * m) := by ring
        _ ≤ 2 ^ (2 ^ (k + 3) * m) * 2 ^ (2 ^ (k + 3) * m) :=
            Nat.mul_le_mul_right _ ih
        _ = 2 ^ (2 ^ (k + 3) * m + 2 ^ (k + 3) * m) := by rw [← Nat.pow_add]
        _ = 2 ^ (2 ^ (k + 1 + 3) * m) := by
            congr 1
            have hpow : 2 ^ (k + 1 + 3) = 2 ^ (k + 3) + 2 ^ (k + 3) := by
              rw [show k + 1 + 3 = (k + 3) + 1 by omega, Nat.pow_succ]; omega
            rw [hpow, Nat.add_mul]

/-- Outer block dimension `outerBox d m rowCount r` at Stage `r ≤ d`: equals
`sipserPrefixSize rowCount m (d - 1 - r)` for `r < d` and `rowCount` for `r = d`. -/
def outerBox (d m rowCount r : Nat) : Nat :=
  if r < d then sipserPrefixSize rowCount m (d - 1 - r) else rowCount

/-- Positivity of `outerBox` whenever `0 < rowCount`. -/
theorem outerBox_pos {d m rowCount r : Nat} (hR : 0 < rowCount) :
    0 < outerBox d m rowCount r := by
  dsimp only [outerBox]
  split_ifs
  · exact sipserPrefixSize_pos hR _
  · exact hR

/-- Parent chunk dimension `parentFan d m r` merged at Round `r < d`: `sipserInnerFan m (d - 2 - r)`
for `r + 1 < d` and `2 ^ (4 * m)` for `r + 1 = d`. -/
def parentFan (d m r : Nat) : Nat :=
  if r + 1 < d then sipserInnerFan m (d - 2 - r) else 2 ^ (4 * m)

/-- Positivity of `parentFan`. -/
theorem parentFan_pos (d m r : Nat) : 0 < parentFan d m r := by
  dsimp only [parentFan]
  split_ifs
  · exact sipserInnerFan_pos _ _
  · exact Nat.two_pow_pos _

/-- Exact factorization `outerBox d m rowCount r = outerBox d m rowCount (r + 1) * parentFan d m r`
for every `r < d`. -/
theorem outerBox_eq_mul_parentFan {d m rowCount r : Nat} (hr : r < d) :
    outerBox d m rowCount r = outerBox d m rowCount (r + 1) * parentFan d m r := by
  dsimp only [outerBox, parentFan]
  simp only [hr, ↓reduceIte]
  by_cases h1 : r + 1 < d
  · simp only [h1, ↓reduceIte, show d - 1 - r = (d - 1 - (r + 1)) + 1 by omega,
      sipserPrefixSize, show d - 2 - r = d - 1 - (r + 1) by omega]
  · simp only [h1, ↓reduceIte, show d - 1 - r = 0 by omega, sipserPrefixSize]

/-- `4 * outerBox d m rowCount r ≤ 2 ^ (2 ^ (d - 1 - r + 3) * m)` whenever `1 ≤ m`, `rowCount ≤ 2^m`,
and `r < d`. -/
theorem four_outerBox_le_exp {d m rowCount r : Nat} (hm : 1 ≤ m) (hR : rowCount ≤ 2 ^ m)
    (hr : r < d) :
    4 * outerBox d m rowCount r ≤ 2 ^ (2 ^ (d - 1 - r + 3) * m) := by
  dsimp only [outerBox]; simp only [hr, ↓reduceIte]
  have h4 : 4 ≤ 2 ^ (3 * m) :=
    Nat.le_trans (by decide : 4 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by omega) (by omega))
  exact Nat.le_trans (Nat.mul_le_mul_right _ h4) (sipserPrefixSize_exp_le hR (d - 1 - r))

/-- `16 * outerBox d m rowCount (r + 1) * Q ≤ parentFan d m r` whenever `16 * Q ≤ 2 ^ (3 * m)`
and `rowCount ≤ 2^m`. -/
theorem chunk_count_le_parentFan {d m rowCount r Q : Nat} (hR : rowCount ≤ 2 ^ m)
    (_hr : r < d) (hQ : 16 * Q ≤ 2 ^ (3 * m)) :
    16 * outerBox d m rowCount (r + 1) * Q ≤ parentFan d m r := by
  have hmul : 16 * outerBox d m rowCount (r + 1) * Q =
      (16 * Q) * outerBox d m rowCount (r + 1) := by ring
  rw [hmul]
  refine Nat.le_trans (Nat.mul_le_mul_right _ hQ) ?_
  dsimp only [outerBox, parentFan]
  by_cases h1 : r + 1 < d
  · simp only [h1, ↓reduceIte, show d - 2 - r = d - 1 - (r + 1) by omega]
    exact sipserPrefixSize_exp_le hR _
  · simp only [h1, ↓reduceIte]
    calc 2 ^ (3 * m) * rowCount ≤ 2 ^ (3 * m) * 2 ^ m := Nat.mul_le_mul_left _ hR
      _ = 2 ^ (4 * m) := by rw [← Nat.pow_add]; congr 1; omega

/-- Every `n ≥ 6` satisfies `n ≤ 2 ^ (n / 2)`. -/
theorem n_le_two_pow_half : ∀ n : Nat, 6 ≤ n → n ≤ 2 ^ (n / 2)
  | 0, h | 1, h | 2, h | 3, h | 4, h | 5, h => by omega
  | 6, _ => by decide
  | 7, _ => by decide
  | n + 2, h => by
      match n with
      | 0 | 1 | 2 | 3 => omega
      | 4 => decide
      | 5 => decide
      | m + 6 =>
          have ih := n_le_two_pow_half (m + 6) (by omega)
          have hdiv : (m + 6 + 2) / 2 = (m + 6) / 2 + 1 := by omega
          rw [hdiv, Nat.pow_succ]
          omega

/-- Integer division lower bound from `c * a ≤ b` with `0 < c`. -/
theorem le_div_of_mul_le {a b c : Nat} (hc : 0 < c) (h : c * a ≤ b) : a ≤ b / c :=
  (Nat.le_div_iff_mul_le hc).mpr (by rwa [Nat.mul_comm])

/-- Margin implication: `16 * w < 2^(m/2)` and `2 * qPrev < 2^(m/2)` imply
`16 * w * (2^(k+3) * m) ≤ sipserInnerFan m k / (2 * qPrev) + 1`. -/
theorem width_hit_le_prevFan {m w qPrev k : Nat} (hm : 2 ≤ m)
    (hw : 16 * w < 2 ^ (m / 2)) (hq : 2 * qPrev < 2 ^ (m / 2)) (hqPos : 0 < qPrev) :
    16 * w * (2 ^ (k + 3) * m) ≤ sipserInnerFan m k / (2 * qPrev) + 1 := by
  refine Nat.le_trans ?_ (Nat.le_succ _)
  apply le_div_of_mul_le (by omega)
  let X := 2 ^ (k + 3) * m
  have h8 : 8 ≤ 2 ^ (k + 3) :=
    Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by omega) (by omega))
  have hXge : 8 * m ≤ X := Nat.mul_le_mul_right m h8
  have hX6 : 6 ≤ X := by omega
  have hXn : X ≤ 2 ^ (X / 2) := n_le_two_pow_half X hX6
  have hm2 : 2 ^ (m / 2) * 2 ^ (m / 2) ≤ 2 ^ m := by
    rw [← Nat.pow_add]; apply Nat.pow_le_pow_right (by omega); omega
  calc 2 * qPrev * (16 * w * X)
      = (2 * qPrev * (16 * w)) * X := by ring
    _ ≤ (2 ^ (m / 2) * 2 ^ (m / 2)) * X :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_of_lt hq) (Nat.le_of_lt hw))
    _ ≤ 2 ^ m * 2 ^ (X / 2) := Nat.mul_le_mul hm2 hXn
    _ = 2 ^ (m + X / 2) := by rw [← Nat.pow_add]
    _ ≤ sipserInnerFan m k := by
        apply Nat.pow_le_pow_right (by omega)
        dsimp only [X] at hXge ⊢
        omega

/-- Outer quantifier evaluator running `rem` Sipser layers starting at `nextIdx` on a `List Nat`
coordinate prefix before calling `tailFn`. -/
def runSipserPrefix (nextIdx : Nat) : (rem : Nat) → (isAll : Bool) → (m : Nat) →
    List Nat → (List Nat → Bool) → Bool
  | 0, _, _, args, tailFn => tailFn args
  | rem + 1, isAll, m, args, tailFn =>
      let step := fun z : Fin (sipserInnerFan m nextIdx) =>
        runSipserPrefix (nextIdx + 1) rem (!isAll) m (args ++ [z.1]) tailFn
      if isAll then (List.finRange (sipserInnerFan m nextIdx)).all step
      else (List.finRange (sipserInnerFan m nextIdx)).any step

/-- Equivalence between `(List.finRange N).all f = true` and universal quantification on `Fin N`. -/
theorem bool_finRange_all_iff {N : Nat} (f : Fin N → Bool) :
    (List.finRange N).all f = true ↔ ∀ z : Fin N, f z = true := by
  rw [List.all_eq_true]
  exact ⟨fun h z => h z (List.mem_finRange z), fun h z _ => h z⟩

/-- Equivalence between `(List.finRange N).any f = true` and existential quantification on `Fin N`. -/
theorem bool_finRange_any_iff {N : Nat} (f : Fin N → Bool) :
    (List.finRange N).any f = true ↔ ∃ z : Fin N, f z = true := by
  rw [List.any_eq_true]
  exact ⟨fun ⟨z, _, hz⟩ => ⟨z, hz⟩, fun ⟨z, hz⟩ => ⟨z, List.mem_finRange z, hz⟩⟩

/-- Convert a `Fin n → Nat` vector into a length-`n` `List Nat`. -/
def finVecToList : (n : Nat) → (Fin n → Nat) → List Nat
  | 0, _ => []
  | n + 1, f => f 0 :: finVecToList n (fun j => f j.succ)

/-- `packFin n f` computed directly on `List Nat`. -/
def packList : List Nat → Nat
  | [] => 0
  | x :: xs => pairNat x (packList xs)

/-- `packList (finVecToList n f) = packFin n f` for every `n` and `f`. -/
@[simp] theorem packList_finVecToList : ∀ (n : Nat) (f : Fin n → Nat),
    packList (finVecToList n f) = packFin n f
  | 0, _ => rfl
  | n + 1, f => by
      simp only [finVecToList, packList, packFin, packList_finVecToList n]

/-- `finVecToList` commutes with `Fin.snoc` by appending `[z]`. -/
@[simp] theorem finVecToList_snoc : ∀ (n : Nat) (f : Fin n → Nat) (z : Nat),
    finVecToList (n + 1) (Fin.snoc f z) = finVecToList n f ++ [z]
  | 0, f, z => by
      simp only [finVecToList, List.nil_append, List.cons.injEq, and_true]
      exact @Fin.snoc_last 0 (fun _ => Nat) z f
  | n + 1, f, z => by
      have h0 : @Fin.snoc (n + 1) (fun _ => Nat) f z (Fin.castSucc (0 : Fin (n + 1))) = f 0 :=
        @Fin.snoc_castSucc (n + 1) (fun _ => Nat) z f 0
      have hs : (fun j : Fin (n + 1) => @Fin.snoc (n + 1) (fun _ => Nat) f z j.succ) =
          @Fin.snoc n (fun _ => Nat) (fun j : Fin n => f j.succ) z := by
        funext j
        cases j using Fin.lastCases with
        | last =>
            exact (@Fin.snoc_last (n + 1) (fun _ => Nat) z f).trans
              (@Fin.snoc_last n (fun _ => Nat) z (fun j : Fin n => f j.succ)).symm
        | cast j' =>
            exact (@Fin.snoc_castSucc (n + 1) (fun _ => Nat) z f j'.succ).trans
              (@Fin.snoc_castSucc n (fun _ => Nat) z (fun j : Fin n => f j.succ) j').symm
      calc finVecToList (n + 2) (Fin.snoc f z)
          = @Fin.snoc (n + 1) (fun _ => Nat) f z (Fin.castSucc (0 : Fin (n + 1))) ::
              finVecToList (n + 1) (fun j => @Fin.snoc (n + 1) (fun _ => Nat) f z j.succ) := rfl
        _ = f 0 :: finVecToList (n + 1) (@Fin.snoc n (fun _ => Nat) (fun j => f j.succ) z) := by
            rw [h0, hs]
        _ = f 0 :: (finVecToList n (fun j => f j.succ) ++ [z]) := by
            rw [finVecToList_snoc n]
        _ = finVecToList (n + 1) f ++ [z] := rfl

/-- Congruence lemma for `runSipserPrefix` under pointwise-equivalent tail functions on valid
length-`(args.length + rem)` extensions. -/
theorem runSipserPrefix_congr :
    ∀ (rem nextIdx : Nat) (isAll : Bool) (m : Nat) (args : List Nat)
      (f₁ f₂ : List Nat → Bool),
      (∀ L : List Nat, L.length = args.length + rem → f₁ L = f₂ L) →
      runSipserPrefix nextIdx rem isAll m args f₁ =
        runSipserPrefix nextIdx rem isAll m args f₂
  | 0, _, _, _, args, f₁, f₂, hf => hf args (Nat.add_zero _)
  | rem + 1, nextIdx, isAll, m, args, f₁, f₂, hf => by
      dsimp only [runSipserPrefix]
      have hstep : ∀ z : Fin (sipserInnerFan m nextIdx),
          runSipserPrefix (nextIdx + 1) rem (!isAll) m (args ++ [z.1]) f₁ =
            runSipserPrefix (nextIdx + 1) rem (!isAll) m (args ++ [z.1]) f₂ := by
        intro z
        apply runSipserPrefix_congr rem (nextIdx + 1) (!isAll) m (args ++ [z.1]) f₁ f₂
        intro L hL
        apply hf L
        rw [List.length_append, List.length_singleton] at hL
        omega
      cases isAll
      · simp only [Bool.false_eq_true, ↓reduceIte]
        congr 1; funext z; exact hstep z
      · simp only [↓reduceIte]
        congr 1; funext z; exact hstep z

/-- Correspondence between `evalSipserSubGate` and `runSipserPrefix` when `rVal = 2 ^ m - 1`
(`1 ≤ m`). -/
theorem evalSipserSubGate_eq_runSipserPrefix (α : Oracle) :
    ∀ (rem nextIdx : Nat) (isAll : Bool) (m : Nat) (_hm : 1 ≤ m) (args : Fin (nextIdx + 2) → Nat),
      evalSipserSubGate α nextIdx rem isAll (2 ^ m - 1) args =
        runSipserPrefix nextIdx rem isAll m (finVecToList (nextIdx + 2) args)
          (fun full => decide (Nat.min (α (packList full)) 1 = 1))
  | 0, nextIdx, _, _, _, args => by
      simp only [evalSipserSubGate, runSipserPrefix, packList_finVecToList]
  | rem + 1, nextIdx, isAll, m, _hm, args => by
      dsimp only [evalSipserSubGate, runSipserPrefix]
      have hbd : 2 ^ (2 ^ (nextIdx + 3) * bitLen (2 ^ m - 1)) - 1 + 1 =
          sipserInnerFan m nextIdx := by
        rw [bitLen_pow2_sub_one_loc m]
        have hpos : 0 < 2 ^ (2 ^ (nextIdx + 3) * m) := Nat.two_pow_pos _
        dsimp only [sipserInnerFan]
        omega
      rw [hbd]
      have hstep : ∀ z : Fin (sipserInnerFan m nextIdx),
          evalSipserSubGate α (nextIdx + 1) rem (!isAll) (2 ^ m - 1) (Fin.snoc args z.1) =
            runSipserPrefix (nextIdx + 1) rem (!isAll) m
              (finVecToList (nextIdx + 2) args ++ [z.1])
              (fun full => decide (Nat.min (α (packList full)) 1 = 1)) := by
        intro z
        have heq := evalSipserSubGate_eq_runSipserPrefix α rem (nextIdx + 1) (!isAll) m _hm
          (Fin.snoc args z.1)
        simpa only [finVecToList_snoc] using heq
      apply Bool.eq_iff_iff.mpr
      cases isAll
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [List.any_eq_true, bool_finRange_any_iff]
        constructor
        · rintro ⟨z, hz, hrz⟩
          rw [List.mem_range] at hz
          refine ⟨⟨z, hz⟩, ?_⟩
          rw [← hstep ⟨z, hz⟩]; exact hrz
        · rintro ⟨z, hz⟩
          refine ⟨z.1, List.mem_range.mpr z.2, ?_⟩
          rw [hstep z]; exact hz
      · simp only [↓reduceIte]
        rw [List.all_eq_true, bool_finRange_all_iff]
        constructor
        · intro h z
          rw [← hstep z]; exact h z.1 (List.mem_range.mpr z.2)
        · intro h z hz
          rw [List.mem_range] at hz
          rw [hstep ⟨z, hz⟩]; exact h ⟨z, hz⟩

private theorem fin_all_any_cast (b₁ b₂ : Bool) (hb : b₁ = b₂) {N₁ N₂ : Nat} (hN : N₁ = N₂)
    (f₁ : Fin N₁ → Bool) (f₂ : Fin N₂ → Bool)
    (hf : ∀ (i : Nat) (h1 : i < N₁) (h2 : i < N₂), f₁ ⟨i, h1⟩ = f₂ ⟨i, h2⟩) :
    (if b₁ then (List.finRange N₁).all f₁ else (List.finRange N₁).any f₁) =
      (if b₂ then (List.finRange N₂).all f₂ else (List.finRange N₂).any f₂) := by
  subst hb hN
  congr 1
  · congr 1; funext z; exact hf z.1 z.2 z.2
  · congr 1; funext z; exact hf z.1 z.2 z.2

/-- Peel the innermost quantifier layer (`nextIdx + rem`) out of `runSipserPrefix nextIdx (rem + 1)`. -/
theorem runSipserPrefix_snoc :
    ∀ (rem nextIdx : Nat) (isAll : Bool) (m : Nat) (args : List Nat) (tailFn : List Nat → Bool),
      runSipserPrefix nextIdx (rem + 1) isAll m args tailFn =
        runSipserPrefix nextIdx rem isAll m args fun args' =>
          let isAllLast := if rem % 2 = 0 then isAll else !isAll
          let step := fun z : Fin (sipserInnerFan m (nextIdx + rem)) =>
            tailFn (args' ++ [z.1])
          if isAllLast then (List.finRange (sipserInnerFan m (nextIdx + rem))).all step
          else (List.finRange (sipserInnerFan m (nextIdx + rem))).any step
  | 0, nextIdx, isAll, m, args, tailFn => by
      dsimp only [runSipserPrefix]
      simp only [Nat.zero_mod, ↓reduceIte, Nat.add_zero]
  | rem + 1, nextIdx, isAll, m, args, tailFn => by
      dsimp only [runSipserPrefix]
      have hbody : ∀ z : Fin (sipserInnerFan m nextIdx),
          runSipserPrefix (nextIdx + 1) (rem + 1) (!isAll) m (args ++ [z.1]) tailFn =
            runSipserPrefix (nextIdx + 1) rem (!isAll) m (args ++ [z.1]) fun args' =>
              let isAllLast := if (rem + 1) % 2 = 0 then isAll else !isAll
              let step := fun w : Fin (sipserInnerFan m (nextIdx + (rem + 1))) =>
                tailFn (args' ++ [w.1])
              if isAllLast then (List.finRange _).all step else (List.finRange _).any step := by
        intro z
        have ih := runSipserPrefix_snoc rem (nextIdx + 1) (!isAll) m (args ++ [z.1]) tailFn
        have hpar : (if rem % 2 = 0 then !isAll else !(!isAll)) =
            if (rem + 1) % 2 = 0 then isAll else !isAll := by
          by_cases hp : rem % 2 = 0
          · have hp1 : (rem + 1) % 2 ≠ 0 := by omega
            cases isAll <;> simp [hp, hp1]
          · have hp1 : (rem + 1) % 2 = 0 := by omega
            cases isAll <;> simp [hp, hp1]
        have hfan : sipserInnerFan m (nextIdx + 1 + rem) = sipserInnerFan m (nextIdx + (rem + 1)) := by
          congr 1; omega
        refine ih.trans (runSipserPrefix_congr rem (nextIdx + 1) (!isAll) m (args ++ [z.1]) _ _
          (fun args' _ => fin_all_any_cast _ _ hpar hfan _ _ (fun _ _ _ => rfl)))
      cases isAll
      · simp only [Bool.false_eq_true, ↓reduceIte]
        congr 1; funext z; exact hbody z
      · simp only [↓reduceIte]
        congr 1; funext z; exact hbody z

/-- Pack `(row, col, z_0, ..., z_{k-1})` from a `List Nat` into `Fin (sipserPrefixSize rowCount m k)`,
defaulting out-of-range coordinates safely to `0`. -/
def packSipserPrefixList (rowCount m : Nat) (hR : 0 < rowCount) :
    (k : Nat) → List Nat → Fin (sipserPrefixSize rowCount m k)
  | 0, L =>
      let r : Fin rowCount := ⟨L.getD 0 0 % rowCount, Nat.mod_lt _ hR⟩
      let c : Fin (2 ^ (4 * m)) := ⟨L.getD 1 0 % 2 ^ (4 * m), Nat.mod_lt _ (Nat.two_pow_pos _)⟩
      joinBlockIdx r c
  | k + 1, L =>
      let prev := packSipserPrefixList rowCount m hR k L
      let z : Fin (sipserInnerFan m k) :=
        ⟨L.getD (k + 2) 0 % sipserInnerFan m k, Nat.mod_lt _ (sipserInnerFan_pos m k)⟩
      joinBlockIdx prev z

/-- Extending `L` of length `k + 2` with `[z]` leaves `packSipserPrefixList` at `k` unchanged. -/
theorem packSipserPrefixList_append_k (rowCount m : Nat) (hR : 0 < rowCount) :
    ∀ (k : Nat) (L : List Nat) (z : Nat), k + 2 ≤ L.length →
      packSipserPrefixList rowCount m hR k (L ++ [z]) =
        packSipserPrefixList rowCount m hR k L
  | 0, L, z, hlen => by
      apply Fin.ext
      dsimp only [packSipserPrefixList, joinBlockIdx]
      simp only [List.getD, List.getElem?_append_left (by omega : 0 < L.length),
        List.getElem?_append_left (by omega : 1 < L.length)]
  | k + 1, L, z, hlen => by
      apply Fin.ext
      dsimp only [packSipserPrefixList, joinBlockIdx]
      have ih := congrArg Fin.val (packSipserPrefixList_append_k rowCount m hR k L z (by omega))
      rw [ih]
      simp only [List.getD, List.getElem?_append_left (by omega : k + 2 < L.length)]

/-- When `L` has length `k + 2` and `z < sipserInnerFan m k`,
`packSipserPrefixList (k + 1) (L ++ [z]) = joinBlockIdx (packSipserPrefixList k L) z`. -/
theorem packSipserPrefixList_append_succ (rowCount m : Nat) (hR : 0 < rowCount)
    (k : Nat) (L : List Nat) (hL : L.length = k + 2) (z : Fin (sipserInnerFan m k)) :
    packSipserPrefixList rowCount m hR (k + 1) (L ++ [z.1]) =
      joinBlockIdx (packSipserPrefixList rowCount m hR k L) z := by
  apply Fin.ext
  dsimp only [packSipserPrefixList, joinBlockIdx]
  have hp := congrArg Fin.val
    (packSipserPrefixList_append_k rowCount m hR k L z.1 (by omega))
  have hget : (L ++ [z.1]).getD (k + 2) 0 = z.1 := by
    simp only [List.getD, ← hL, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  rw [hp, hget, Nat.mod_eq_of_lt z.2]

/-- Unpack a `Fin (sipserPrefixSize rowCount m k)` index back into a length-`(k + 2)` coordinate list. -/
def unpackSipserPrefixList (rowCount m : Nat) (hR : 0 < rowCount) :
    (k : Nat) → Fin (sipserPrefixSize rowCount m k) → List Nat
  | 0, p =>
      let rc := splitBlockIdx (Nat.two_pow_pos (4 * m)) p
      [rc.1.1, rc.2.1]
  | k + 1, p =>
      let pz := splitBlockIdx (sipserInnerFan_pos m k) p
      unpackSipserPrefixList rowCount m hR k pz.1 ++ [pz.2.1]

/-- Length of `unpackSipserPrefixList` equals `k + 2`. -/
theorem unpackSipserPrefixList_length (rowCount m : Nat) (hR : 0 < rowCount) :
    ∀ (k : Nat) (p : Fin (sipserPrefixSize rowCount m k)),
      (unpackSipserPrefixList rowCount m hR k p).length = k + 2
  | 0, _ => rfl
  | k + 1, p => by
      dsimp only [unpackSipserPrefixList]
      rw [List.length_append, List.length_singleton, unpackSipserPrefixList_length rowCount m hR k]

/-- Round-trip: `packSipserPrefixList k (unpackSipserPrefixList k p) = p`. -/
@[simp] theorem pack_unpackSipserPrefixList (rowCount m : Nat) (hR : 0 < rowCount) :
    ∀ (k : Nat) (p : Fin (sipserPrefixSize rowCount m k)),
      packSipserPrefixList rowCount m hR k (unpackSipserPrefixList rowCount m hR k p) = p
  | 0, p => by
      apply Fin.ext
      dsimp only [unpackSipserPrefixList, packSipserPrefixList, joinBlockIdx]
      have h0 : ([ (splitBlockIdx (Nat.two_pow_pos (4 * m)) p).1.1,
          (splitBlockIdx (Nat.two_pow_pos (4 * m)) p).2.1 ] : List Nat).getD 0 0 =
          (splitBlockIdx (Nat.two_pow_pos (4 * m)) p).1.1 := rfl
      have h1 : ([ (splitBlockIdx (Nat.two_pow_pos (4 * m)) p).1.1,
          (splitBlockIdx (Nat.two_pow_pos (4 * m)) p).2.1 ] : List Nat).getD 1 0 =
          (splitBlockIdx (Nat.two_pow_pos (4 * m)) p).2.1 := rfl
      rw [h0, h1, Nat.mod_eq_of_lt (splitBlockIdx (Nat.two_pow_pos (4 * m)) p).1.2,
        Nat.mod_eq_of_lt (splitBlockIdx (Nat.two_pow_pos (4 * m)) p).2.2]
      exact congrArg (@Fin.val (rowCount * 2 ^ (4 * m)))
        (joinBlockIdx_splitBlockIdx (Nat.two_pow_pos (4 * m)) p)
  | k + 1, p => by
      apply Fin.ext
      let p' : Fin (sipserPrefixSize rowCount m k * sipserInnerFan m k) := p
      let pz := splitBlockIdx (sipserInnerFan_pos m k) p'
      change (packSipserPrefixList rowCount m hR (k + 1)
          (unpackSipserPrefixList rowCount m hR k pz.1 ++ [pz.2.1])).1 = p'.1
      have h1 := congrArg (@Fin.val (sipserPrefixSize rowCount m (k + 1)))
        (packSipserPrefixList_append_succ rowCount m hR k
          (unpackSipserPrefixList rowCount m hR k pz.1)
          (unpackSipserPrefixList_length rowCount m hR k pz.1) pz.2)
      have h2 := pack_unpackSipserPrefixList rowCount m hR k pz.1
      rw [h1, h2]
      exact congrArg (@Fin.val (sipserPrefixSize rowCount m k * sipserInnerFan m k))
        (joinBlockIdx_splitBlockIdx (sipserInnerFan_pos m k) p')

/-- Filtered `List.finRange N` retains `Nodup`. -/
theorem nodup_filter_finRange {N : Nat} (p : Fin N → Bool) :
    ((List.finRange N).filter p).Nodup :=
  List.Nodup.filter p (List.nodup_finRange N)

/-- Indexing the `K`-prefix of a `Nodup` list `L` (`K ≤ L.length`) defines an injective map `Fin K → Fin N`. -/
theorem survSelect_inj {N K : Nat} (L : List (Fin N)) (hNd : L.Nodup) (hK : K ≤ L.length) :
    Function.Injective (fun pos : Fin K => (L.take K).get ⟨pos.1, by
      rw [List.length_take]; omega⟩) := by
  intro i j hij
  have hNdT : (L.take K).Nodup := hNd.sublist (List.take_sublist K L)
  have heq := List.Nodup.get_inj_iff hNdT |>.mp hij
  exact Fin.ext (congrArg (@Fin.val (L.take K).length) heq)

/-- Finding an image `f pos` of an injective function `f : Fin K → Fin N` via `List.finRange K`
returns `some pos`. -/
theorem find?_finRange_some_of_inj {K N : Nat} (f : Fin K → Fin N)
    (hf : Function.Injective f) (pos : Fin K) :
    (List.finRange K).find? (fun p => decide (f p = f pos)) = some pos := by
  have hc : ∀ p ∈ List.finRange K, (decide (f p = f pos) = true) ↔ p = pos := by
    intro p _
    rw [decide_eq_true_eq]
    exact ⟨fun h => hf h, fun h => h ▸ rfl⟩
  cases h : (List.finRange K).find? (fun p => decide (f p = f pos)) with
  | none =>
      have hnone := List.find?_eq_none.mp h pos (List.mem_finRange pos)
      simp only [decide_eq_true_eq] at hnone
      exact False.elim (hnone trivial)
  | some q =>
      have hfnd : (fun p => decide (f p = f pos)) q = true :=
        List.find?_some (p := fun p => decide (f p = f pos)) h
      have hq := (hc q (List.mem_finRange q)).mp hfnd
      rw [hq]

/-- Searching `List.finRange K` for a value outside the range of `f : Fin K → Fin N` returns `none`. -/
theorem find?_finRange_none_of_not_mem {K N : Nat} (f : Fin K → Fin N) (z : Fin N)
    (hnone : ¬ ∃ pos : Fin K, f pos = z) :
    (List.finRange K).find? (fun p => decide (f p = z)) = none := by
  apply List.find?_eq_none.mpr
  intro p _ hp
  rw [decide_eq_true_eq] at hp
  exact hnone ⟨p, hp⟩

/-- Collect all `.sigmaOracle` tasks needed at level `l < d` from `topOPVs : List (OPV1Task d)`
and `forms : ∀ l', l' < d → List (FormTask (l' + 1))` by downward recursion on `d - l`. -/
def sigmaCallsAbove (d : Nat) (topOPVs : List (OPV1Task d))
    (forms : ∀ l' : Nat, l' < d → List (FormTask (l' + 1))) :
    (l : Nat) → l < d → List (SigmaCallTask l)
  | l, hl =>
      if hs : l + 1 < d then
        (sigmaCallsAbove d topOPVs forms (l + 1) hs).flatMap
          (fun sc => let t := sigmaCallToPredTask sc; collectSigmaCalls t.fn t.inMaxBLPoly) ++
        (forms (l + 1) hs).flatMap
          (fun ft => let t := formTaskToCheckTask ft; collectSigmaCalls t.fn t.inMaxBLPoly)
      else
        have hd : d = l + 1 := by omega
        (hd ▸ topOPVs).flatMap (fun (t : OPV1Task (l + 1)) => collectSigmaCalls t.fn t.inMaxBLPoly)
termination_by l _ => d - l
decreasing_by omega

/-- Polynomial list maximum helper over `PolyBound`. -/
def listMaxPoly : List PolyBound → PolyBound
  | [] => PolyBound.const 0
  | p :: ps => p.max (listMaxPoly ps)

/-- Every element in `ps` is bounded pointwise by `listMaxPoly ps`. -/
theorem le_eval_listMaxPoly {p : PolyBound} :
    ∀ {ps : List PolyBound}, p ∈ ps → ∀ m, p.eval m ≤ (listMaxPoly ps).eval m
  | [], hp, _ => by cases hp
  | q :: qs, hp, m => by
      dsimp only [listMaxPoly]
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact PolyBound.le_eval_max_left _ _ m
      · exact Nat.le_trans (le_eval_listMaxPoly hmem m) (PolyBound.le_eval_max_right _ _ m)

/-- Bit-length exponent bound for the DNF family generated at level `l < d`. -/
def stageExponentPoly (d : Nat) (topOPVs : List (OPV1Task d))
    (forms : ∀ l' : Nat, l' < d → List (FormTask (l' + 1)))
    (l : Nat) (hl : l < d) : PolyBound :=
  let scExps := (sigmaCallsAbove d topOPVs forms l hl).map fun sc =>
    ((PolyBound.const sc.arity).mul sc.inMaxBLPoly).add ((relOPV1LenPoly sc.bound).comp sc.inMaxBLPoly)
  let ftExps := (forms l hl).map fun ft =>
    (PolyBound.const ft.ctx).mul ft.inMaxBLPoly
  listMaxPoly (scExps ++ ftExps)

/-- Switching height bound `sPoly` at level `l < d`, guaranteeing `2 ≤ s_l` and `Fs_l.length ≤ 2^s_l`. -/
def stageSwitchPoly (d : Nat) (topOPVs : List (OPV1Task d))
    (forms : ∀ l' : Nat, l' < d → List (FormTask (l' + 1)))
    (l : Nat) (hl : l < d) : PolyBound :=
  let cnt := (sigmaCallsAbove d topOPVs forms l hl).length + (forms l hl).length
  (PolyBound.const cnt).add (stageExponentPoly d topOPVs forms l hl)

/-- Cumulative switching height bound `S_r` for trees entering Round `r` (`0` at `r = 0`). -/
def stagePrevDepthPoly (d : Nat) (topOPVs : List (OPV1Task d))
    (forms : ∀ l' : Nat, l' < d → List (FormTask (l' + 1))) : Nat → PolyBound
  | 0 => PolyBound.const 0
  | r + 1 =>
      if h : r < d then
        (stagePrevDepthPoly d topOPVs forms r).max (stageSwitchPoly d topOPVs forms r h)
      else
        stagePrevDepthPoly d topOPVs forms r

/-- Monotonicity of `stagePrevDepthPoly`: for any `l < r`, `stageSwitchPoly l ≤ stagePrevDepthPoly r`. -/
theorem stageSwitchPoly_le_stagePrevDepthPoly (d : Nat) (topOPVs : List (OPV1Task d))
    (forms : ∀ l' : Nat, l' < d → List (FormTask (l' + 1))) :
    ∀ (r l : Nat) (hl : l < d), l < r → ∀ m,
      (stageSwitchPoly d topOPVs forms l hl).eval m ≤
        (stagePrevDepthPoly d topOPVs forms r).eval m
  | 0, _, _, hlt, _ => by omega
  | r + 1, l, hl, hlt, m => by
      dsimp only [stagePrevDepthPoly]
      by_cases hr : r < d
      · simp only [hr, ↓reduceDIte]
        by_cases heq : l = r
        · subst heq; exact PolyBound.le_eval_max_right _ _ m
        · have hlt' : l < r := by omega
          exact Nat.le_trans (stageSwitchPoly_le_stagePrevDepthPoly d topOPVs forms r l hl hlt' m)
            (PolyBound.le_eval_max_left _ _ m)
      · simp only [hr, ↓reduceDIte]
        exact stageSwitchPoly_le_stagePrevDepthPoly d topOPVs forms r l hl (by omega) m

/-- Polynomial upper bound `stageWidthPoly` on the DNF width `w_r` at Round `r < d`. -/
def stageWidthPoly (d : Nat) (topOPVs : List (OPV1Task d))
    (forms : ∀ l' : Nat, l' < d → List (FormTask (l' + 1)))
    (r : Nat) (hr : r < d) : PolyBound :=
  let prev := (stagePrevDepthPoly d topOPVs forms r).add (PolyBound.const 0)
  let scHs := (sigmaCallsAbove d topOPVs forms r hr).map fun sc =>
    let t := sigmaCallToPredTask sc
    (opv1HeightPoly t.fn).comp t.inMaxBLPoly
  let ftHs := (forms r hr).map fun ft =>
    let t := formTaskToCheckTask ft
    (opv1HeightPoly t.fn).comp t.inMaxBLPoly
  prev.mul (listMaxPoly (scHs ++ ftHs))

/-- Polynomial upper bound `stageQPoly` on `Q_r = 32 * w_r + 1` at Round `r < d`. -/
def stageQPoly (d : Nat) (topOPVs : List (OPV1Task d))
    (forms : ∀ l' : Nat, l' < d → List (FormTask (l' + 1)))
    (r : Nat) (hr : r < d) : PolyBound :=
  ((PolyBound.const 31).mul (stageWidthPoly d topOPVs forms r hr)).add (PolyBound.const 0)

/-- Combined exponential-margin threshold polynomial over all rounds `0 .. r - 1` and `topOPVs`. -/
def masterMarginPolyAux (d : Nat) (topOPVs : List (OPV1Task d))
    (forms : ∀ l' : Nat, l' < d → List (FormTask (l' + 1))) : Nat → PolyBound
  | 0 => PolyBound.const 0
  | r + 1 =>
      let rest := masterMarginPolyAux d topOPVs forms r
      if h : r < d then
        rest.max ((PolyBound.const 15).mul (stageQPoly d topOPVs forms r h))
      else rest

/-- Monotonicity bound placing `16 * (stageQPoly r).eval m` inside `masterMarginPolyAux R` for `r < R`. -/
theorem stageQPoly_le_masterMarginPolyAux (d : Nat) (topOPVs : List (OPV1Task d))
    (forms : ∀ l' : Nat, l' < d → List (FormTask (l' + 1))) :
    ∀ (R r : Nat) (hr : r < d), r < R → ∀ m,
      16 * (stageQPoly d topOPVs forms r hr).eval m ≤
        (masterMarginPolyAux d topOPVs forms R).eval m
  | 0, _, _, hlt, _ => by omega
  | R + 1, r, hr, hlt, m => by
      dsimp only [masterMarginPolyAux]
      by_cases hR : R < d
      · simp only [hR, ↓reduceDIte]
        by_cases heq : r = R
        · subst heq
          refine Nat.le_trans ?_ (PolyBound.le_eval_max_right _ _ m)
          rw [PolyBound.eval_mul, PolyBound.eval_const]
        · exact Nat.le_trans
            (stageQPoly_le_masterMarginPolyAux d topOPVs forms R r hr (by omega) m)
            (PolyBound.le_eval_max_left _ _ m)
      · simp only [hR, ↓reduceDIte]
        exact stageQPoly_le_masterMarginPolyAux d topOPVs forms R r hr (by omega) m

/-- Top-level `OPV1Task d` tree height polynomial at Stage `d`. -/
def topOPVMaxHeightPoly (d : Nat) (topOPVs : List (OPV1Task d))
    (forms : ∀ l' : Nat, l' < d → List (FormTask (l' + 1))) : PolyBound :=
  let prev := (stagePrevDepthPoly d topOPVs forms d).add (PolyBound.const 0)
  prev.mul (listMaxPoly (topOPVs.map fun t => (opv1HeightPoly t.fn).comp t.inMaxBLPoly))

/-- Uniform length bound for `List.flatMap` when every fiber has length `≤ M`. -/
theorem flatMap_length_le_of_bound {α β : Type} (l : List α) (f : α → List β) (M : Nat)
    (hf : ∀ a ∈ l, (f a).length ≤ M) :
    (l.flatMap f).length ≤ l.length * M := by
  rw [flatMap_length_sum]
  simpa using mul_sum_map_le 1 M l (fun a => (f a).length) (fun a ha => by simpa using hf a ha)

/-- Elementary exponential upper bound `a ≤ 2 ^ a`. -/
theorem le_two_pow_self : ∀ a : Nat, a ≤ 2 ^ a
  | 0 => Nat.zero_le _
  | a + 1 => by
      have ih := le_two_pow_self a
      have hpos := Nat.two_pow_pos a
      rw [Nat.pow_succ]; omega

/-- Equivalence between nonzero evaluation of `relWitnessCheckOPV1_i lvl φ` and `relWitnessBoolK`
for `IsRelSigmaKb (lvl + 1) φ = true`. -/
theorem relWitnessBoolK_of_check {lvl ctx : Nat} (α : Oracle) (φ : RelBussForm ctx)
    (ρ : Fin ctx → Nat) (w : Nat) (hS : IsRelSigmaKb (lvl + 1) φ = true) :
    (evalRelOPV1_i α (relWitnessCheckOPV1_i lvl φ) (consEnv w ρ) ≠ 0) ↔
      relWitnessBoolK α ρ w φ = true := by
  rw [(relOracleCheckers_correct α lvl).2.2.2 φ ρ w hS]
  cases relWitnessBoolK α ρ w φ <;> simp

end PNP.RelativizedSipserCollapseCore
