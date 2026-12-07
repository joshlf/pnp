/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Basic
import PNP.Wagner79MullerChainCore
import PNP.Wagner79WadgeReductionCore

/-!
# Wagner (`1979`) Strict Infinite Hierarchy Theorem, Exact Decidability, and Concrete Witnesses

This module completes the core formalization of Klaus Wagner, *"On `ω`-regular sets"*
(*Information and Control* 43(2):123–177, 1979, `doi:10.1016/s0019-9958(79)90653-3`), proving
the strict infinite Mostowski–Wagner parity-index hierarchy, constructive finite-graph
decidability of the Wagner / Mostowski index (including the Landweber `DBW`/`G_δ` and `DCA`/`F_σ`
base levels), and kernel-verified concrete 2-state, 3-state, and 4-state witnesses.

## Main Contents

1. **Strict Infinite Mostowski–Wagner Hierarchy (`wagner79_strict_infinite_hierarchy`):**
   - Parity-index classes `WagnerClass α m s` (`C_m^0`, `C_m^1`) and deterministic Muller
     `ω`-regular languages `OmegaRegularClass α`.
   - Exact complement duality (`L ∈ C_m^0 ↔ Lᶜ ∈ C_m^1`), Wadge downward closure, binary
     diamond witnesses `diamondLang m hm` separating `C_m^0 ∪ C_m^1 ⊊ C_{m+1}^0 ∩ C_{m+1}^1`,
     strict incomparability `¬ (C_m^0 ⊆ C_m^1)` and `¬ (C_m^1 ⊆ C_m^0)` via `W_{m, 0}` and
     `W_{m, 1}`, and exhaustiveness `(⋃ m, C_{m+1}^0) = OmegaRegularClass α`.
2. **Exact Decidability of the Wagner / Mostowski Index (`decideWagnerIndex_iff`):**
   - Executable bounded reachability (`reachableFinset`, `reachableInPosFinset`), computable loop
     enumeration (`isLoopBool`, `loopFinset`), and finite-DAG dynamic programming over the loop
     inclusion lattice (`chainLenFromLoop`, `computeChainIdx`, `computeWagnerChainBound`).
   - Proof that `computeChainIdx A b = chainIdx A b` (`computeChainIdx_eq_chainIdx`) and
     `decideWagnerIndex A m s = true ↔ 1 ≤ m ∧ A.lang ∈ WagnerClass α m s`
     (`decideWagnerIndex_iff`).
   - Exact specializations recovering decidability of deterministic Büchi (`DBW`, `d⁺ ≤ 1`,
     Landweber `G_δ`) and deterministic co-Büchi (`DCA`, `d⁻ ≤ 1`, Landweber `F_σ`)
     recognizability (`decideDBWRecognizable_iff`, `decideDCARecognizable_iff`), together with
     explicit Cantor-space `G_δ` and `F_σ` topological inclusions.
3. **Kernel-Verified Concrete Witnesses (`rfl`):**
   - Concrete 2-state `DBW` and `DCA` witnesses, 3-state level-3 even/odd witnesses, a 4-state
     level-4 witness, and a 4-state diamond witness (`d⁺ = 2, d⁻ = 2`), all checked by kernel
     computation (`rfl`).
-/

namespace PNP.Wagner79CompleteHierarchyTheorem

open PNP.Wagner79MullerChainCore
open PNP.Wagner79WadgeReductionCore

/-! ## Section 1: The Strict Infinite Mostowski–Wagner Parity-Index Hierarchy -/

/-- The Wagner / Mostowski parity-index class `C_m^s` over alphabet `α`: all `ω`-languages
recognized by a finite deterministic max-parity automaton of index `(m, s)`. -/
def WagnerClass (α : Type) (m : ℕ) (s : Fin 2) : Set (OmegaLang α) :=
  { L | ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (P : WDPA α Q),
    P.HasIndex m s ∧ P.lang = L }

/-- The class `ω-REG` of deterministic Muller recognizable `ω`-languages over alphabet `α`. -/
def OmegaRegularClass (α : Type) : Set (OmegaLang α) :=
  { L | ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (A : WDMA α Q), A.lang = L }

/-- Complements a `WDPA` of index `(m, s)` to an equivalent dual `WDPA` for `P.langᶜ` of index
`(m, 1 - s)` by shifting priorities by `+1` (when `s = 0`) or `-1` (when `s = 1`). -/
def complWDPA {α Q : Type} (P : WDPA α Q) (s : Fin 2) : WDPA α Q where
  start := P.start
  step := P.step
  prio := fun q => if s = 0 then P.prio q + 1 else P.prio q - 1

/-- Complementing a `WDPA` flips its starting parity while preserving the priority count `m`. -/
theorem complWDPA_hasIndex {α Q : Type} (P : WDPA α Q) {m : ℕ} {s : Fin 2}
    (hidx : P.HasIndex m s) :
    (complWDPA P s).HasIndex m (if s = 0 then 1 else 0) := by
  intro q
  obtain ⟨h1, h2⟩ := hidx q
  rcases s with ⟨_ | _ | sv, hsv⟩
  · have hs0 : (⟨0, hsv⟩ : Fin 2) = 0 := rfl
    simp only [complWDPA, hs0, ↓reduceIte]
    dsimp only at h1 h2 ⊢
    omega
  · have hs1 : (⟨1, hsv⟩ : Fin 2) ≠ 0 := by simp
    simp only [complWDPA, hs1, ↓reduceIte]
    dsimp only at h1 h2 ⊢
    omega
  · omega

/-- Complementing a `WDPA` recognizes the exact complement language `P.langᶜ`. -/
theorem complWDPA_lang {α Q : Type} [Fintype Q] (P : WDPA α Q) {m : ℕ} {s : Fin 2}
    (hidx : P.HasIndex m s) :
    (complWDPA P s).lang = P.langᶜ := by
  have hrun : ∀ w, (complWDPA P s).run w = P.run w := by
    intro w
    funext t
    induction t with
    | zero => rfl
    | succ t ih =>
      change P.step ((complWDPA P s).run w t) (w t) = P.step (P.run w t) (w t)
      rw [ih]
  ext w
  simp only [WDPA.lang, WDPA.Accepts, Set.mem_compl_iff, Set.mem_ofPred_eq, hrun]
  obtain ⟨q₀, hq₀⟩ := infFinset_nonempty (P.run w)
  obtain ⟨qMax, hqMaxMem, hqMaxEq⟩ :=
    Finset.exists_mem_eq_sup (infFinset (P.run w)) ⟨q₀, hq₀⟩ P.prio
  by_cases hs : s = 0
  · have hprio : ∀ q, (complWDPA P s).prio q = P.prio q + 1 := fun q => by
      simp [complWDPA, hs]
    have hmax : (complWDPA P s).maxPrio (infFinset (P.run w)) = P.maxPrio (infFinset (P.run w)) + 1 := by
      apply Nat.le_antisymm
      · apply Finset.sup_le
        intro q hq
        rw [hprio q]
        exact Nat.add_le_add_right (Finset.le_sup (f := P.prio) hq) 1
      · rw [WDPA.maxPrio, hqMaxEq, ← hprio qMax]
        exact Finset.le_sup (f := (complWDPA P s).prio) hqMaxMem
    rw [hmax]
    omega
  · have hsPos : ∀ q, 1 ≤ P.prio q := by
      intro q
      have h1 := (hidx q).1
      rcases s with ⟨_ | _ | sv, hsv⟩
      · exact absurd rfl hs
      · exact h1
      · omega
    have hprio : ∀ q, (complWDPA P s).prio q = P.prio q - 1 := fun q => by
      simp [complWDPA, hs]
    have hmax : (complWDPA P s).maxPrio (infFinset (P.run w)) = P.maxPrio (infFinset (P.run w)) - 1 := by
      apply Nat.le_antisymm
      · apply Finset.sup_le
        intro q hq
        rw [hprio q]
        exact Nat.sub_le_sub_right (Finset.le_sup (f := P.prio) hq) 1
      · rw [WDPA.maxPrio, hqMaxEq, ← hprio qMax]
        exact Finset.le_sup (f := (complWDPA P s).prio) hqMaxMem
    have hPos : 1 ≤ P.maxPrio (infFinset (P.run w)) := by
      rw [WDPA.maxPrio, hqMaxEq]
      exact hsPos qMax
    rw [hmax]
    omega

/-- Exact complement duality between dual Wagner classes: `L ∈ C_m^0 ↔ Lᶜ ∈ C_m^1`. -/
theorem wagnerClass_compl_iff {α : Type} (m : ℕ) (L : OmegaLang α) :
    L ∈ WagnerClass α m 0 ↔ Lᶜ ∈ WagnerClass α m 1 := by
  constructor
  · rintro ⟨Q, instFin, instDec, P, hidx, rfl⟩
    let _ : Fintype Q := instFin
    let _ : DecidableEq Q := instDec
    refine ⟨Q, instFin, instDec, complWDPA P 0, ?_, complWDPA_lang P hidx⟩
    simpa using complWDPA_hasIndex P hidx
  · rintro ⟨Q, instFin, instDec, P, hidx, hlang⟩
    let _ : Fintype Q := instFin
    let _ : DecidableEq Q := instDec
    refine ⟨Q, instFin, instDec, complWDPA P 1, ?_, ?_⟩
    · simpa using complWDPA_hasIndex P hidx
    · rw [complWDPA_lang P hidx, hlang, compl_compl]

/-- Inclusion of each parity-index level into both dual classes at the next level:
`C_m^s ⊆ C_{m + 1}^t`. -/
theorem wagnerClass_subset_succ (α : Type) (m : ℕ) (s t : Fin 2) :
    WagnerClass α m s ⊆ WagnerClass α (m + 1) t := by
  rintro L ⟨Q, instFin, instDec, P, hidx, rfl⟩
  let _ : Fintype Q := instFin
  let _ : DecidableEq Q := instDec
  exact ⟨Q, instFin, instDec, liftIndexWDPA P s t, liftIndexWDPA_hasIndex P hidx t,
    liftIndexWDPA_lang P s t⟩

/-- Every `WagnerClass α m s` (`m ≥ 1`) is downward closed under continuous Wadge reductions
among deterministic Muller recognizable languages. -/
theorem wagnerClass_wadge_closed {α β Q : Type} [Fintype Q] [DecidableEq Q]
    (A : WDMA α Q) {L : OmegaLang β} {m : ℕ} (hm : 1 ≤ m) {s : Fin 2}
    (hL : L ∈ WagnerClass β m s) (hred : WadgeRed A.lang L) :
    A.lang ∈ WagnerClass α m s := by
  obtain ⟨Q', instFin, instDec, P, hidx, rfl⟩ := hL
  let _ : Fintype Q' := instFin
  let _ : DecidableEq Q' := instDec
  have hred' : WadgeRed A.lang P.toWDMA.lang := by rwa [P.toWDMA_lang]
  have hle := wadgeRed_mono_chainIdx A P.toWDMA hred' (decide (s = 1))
  have hlt := P.chainIdx_lt_of_hasIndex hidx
  exact (wagner_chain_iff_parity_index A m hm s).mpr (Nat.lt_of_le_of_lt hle hlt)

/-- Canonical hard language `W_{m, s}` belongs to `C_m^s`. -/
theorem canonLang_mem_wagnerClass (m : ℕ) (hm : 1 ≤ m) (s : Fin 2) :
    canonLang m hm s ∈ WagnerClass Bool m s :=
  ⟨Fin m, inferInstance, inferInstance, canonWDPA m hm s, canonWDPA_hasIndex m hm s, rfl⟩

/-- `W_{m, 0} ∉ C_m^1` for every `m ≥ 1`. -/
theorem canonLang_zero_not_mem_one (m : ℕ) (hm : 1 ≤ m) :
    canonLang m hm 0 ∉ WagnerClass Bool m 1 := by
  intro hmem
  obtain ⟨Q, instFin, instDec, P, hidx, hlang⟩ := hmem
  let _ : Fintype Q := instFin
  let _ : DecidableEq Q := instDec
  have hred := canonLang_wadgeComplete P hm 1 hidx
  rw [hlang] at hred
  exact canonLang_incomparable_left m hm hred

/-- `W_{m, 1} ∉ C_m^0` for every `m ≥ 1`. -/
theorem canonLang_one_not_mem_zero (m : ℕ) (hm : 1 ≤ m) :
    canonLang m hm 1 ∉ WagnerClass Bool m 0 := by
  intro hmem
  obtain ⟨Q, instFin, instDec, P, hidx, hlang⟩ := hmem
  let _ : Fintype Q := instFin
  let _ : DecidableEq Q := instDec
  have hred := canonLang_wadgeComplete P hm 0 hidx
  rw [hlang] at hred
  exact canonLang_incomparable_right m hm hred

/-- Binary marked-sum parity automaton `W_{m, 0} ⊕ W_{m, 1}` over `Bool`: reads the first bit to
select either `canonWDPA m hm 0` (`false`) or `canonWDPA m hm 1` (`true`). -/
def diamondWDPA (m : ℕ) (hm : 1 ≤ m) : WDPA Bool (Option (Bool × Fin m)) where
  start := none
  step := fun st a =>
    match st with
    | none => some (a, ⟨0, hm⟩)
    | some (b, q) => some (b, (canonWDPA m hm (if b then 1 else 0)).step q a)
  prio := fun st =>
    match st with
    | none => 0
    | some (false, q) => q.val
    | some (true, q) => q.val + 1

/-- The marked-sum diamond language `W_{m, 0} ⊕ W_{m, 1}` over `Bool`. -/
def diamondLang (m : ℕ) (hm : 1 ≤ m) : OmegaLang Bool :=
  (diamondWDPA m hm).lang

/-- `diamondWDPA m hm` stays inside the selected `b`-branch after reading the initial bit `b`. -/
theorem diamondWDPA_run_prepend (m : ℕ) (hm : 1 ≤ m) (b : Bool) (w : OmegaWord Bool) (t : ℕ) :
    (diamondWDPA m hm).run ([b] ++ω w) (t + 1) =
      some (b, (canonWDPA m hm (if b then 1 else 0)).run w t) := by
  induction t with
  | zero =>
    cases b <;> rfl
  | succ t ih =>
    change (diamondWDPA m hm).step ((diamondWDPA m hm).run ([b] ++ω w) (t + 1))
      (([b] ++ω w) (t + 1)) = _
    rw [ih]
    have hbit : ([b] ++ω w) (t + 1) = w t := by
      have := appendOmega_right [b] w t
      simpa [Nat.add_comm] using this
    rw [hbit]
    rfl

/-- `W_{m, 0}` and `W_{m, 1}` both Wadge-reduce to `diamondLang m hm` by prepending a selector bit. -/
theorem canonLang_wadgeRed_diamondLang (m : ℕ) (hm : 1 ≤ m) (b : Bool) :
    WadgeRed (canonLang m hm (if b then 1 else 0)) (diamondLang m hm) := by
  let f : OmegaWord Bool → OmegaWord Bool := fun w => [b] ++ω w
  have hf : ContinuousOmega f := by
    intro w n
    refine ⟨n, fun w' hw' j hj => ?_⟩
    cases j with
    | zero => rfl
    | succ j =>
      have h1 : f w' (j + 1) = w' j := by
        have := appendOmega_right [b] w' j; simpa [f, Nat.add_comm] using this
      have h2 : f w (j + 1) = w j := by
        have := appendOmega_right [b] w j; simpa [f, Nat.add_comm] using this
      rw [h1, h2]
      exact hw' j (Nat.lt_of_succ_lt hj)
  refine ⟨f, hf, ?_⟩
  intro w
  let P := canonWDPA m hm (if b then 1 else 0)
  have hShift : infFinset (fun t => (diamondWDPA m hm).run (f w) (t + 1)) =
      infFinset ((diamondWDPA m hm).run (f w)) := by
    simpa [Nat.add_comm] using infFinset_shift ((diamondWDPA m hm).run (f w)) 1
  have hInf : infFinset ((diamondWDPA m hm).run (f w)) =
      (infFinset (P.run w)).image (fun q => some (b, q)) := by
    rw [← hShift]
    have hfun : (fun t => (diamondWDPA m hm).run (f w) (t + 1)) =
        fun t => some (b, P.run w t) := funext (diamondWDPA_run_prepend m hm b w)
    rw [hfun]
    exact infFinset_comp (fun q => some (b, q)) (P.run w)
  have hPrioEq : ∀ q : Fin m, (diamondWDPA m hm).prio (some (b, q)) = P.prio q := by
    intro q
    cases b <;> simp [diamondWDPA, P, canonWDPA, Nat.add_comm]
  have hMaxEq : (diamondWDPA m hm).maxPrio (infFinset ((diamondWDPA m hm).run (f w))) =
      P.maxPrio (infFinset (P.run w)) := by
    rw [hInf]
    simp only [WDPA.maxPrio, Finset.sup_image]
    congr 1
    funext q
    exact hPrioEq q
  change P.maxPrio (infFinset (P.run w)) % 2 = 0 ↔
    (diamondWDPA m hm).maxPrio (infFinset ((diamondWDPA m hm).run (f w))) % 2 = 0
  rw [hMaxEq]

/-- `diamondLang m hm` lies inside `C_{m + 1}^0 ∩ C_{m + 1}^1` yet outside `C_m^0 ∪ C_m^1`. -/
theorem diamondLang_separates_union_from_inter (m : ℕ) (hm : 1 ≤ m) :
    diamondLang m hm ∈ WagnerClass Bool (m + 1) 0 ∩ WagnerClass Bool (m + 1) 1 ∧
    diamondLang m hm ∉ WagnerClass Bool m 0 ∪ WagnerClass Bool m 1 := by
  have hIdx0 : (diamondWDPA m hm).HasIndex (m + 1) 0 := by
    intro st
    rcases st with _ | ⟨_ | _, q⟩
    · simp only [diamondWDPA, Fin.isValue, Fin.val_zero, Nat.zero_add]
      exact ⟨Nat.zero_le _, by omega⟩
    · simp only [diamondWDPA, Fin.isValue, Fin.val_zero, Nat.zero_add]
      exact ⟨Nat.zero_le _, by have := q.isLt; omega⟩
    · simp only [diamondWDPA, Fin.isValue, Fin.val_zero, Nat.zero_add]
      exact ⟨Nat.zero_le _, by have := q.isLt; omega⟩
  -- For `C_{m + 1}^1`, shift the `false` branch by `+2` (priorities `[2, m + 2) ⊆ [1, m + 2)`).
  let D1 : WDPA Bool (Option (Bool × Fin m)) := {
    start := none
    step := (diamondWDPA m hm).step
    prio := fun st =>
      match st with
      | none => 1
      | some (false, q) => q.val + 2
      | some (true, q) => q.val + 1
  }
  have hIdx1 : D1.HasIndex (m + 1) 1 := by
    intro st
    rcases st with _ | ⟨_ | _, q⟩
    · simp only [D1, Fin.isValue, Fin.val_one]
      exact ⟨le_rfl, by omega⟩
    · simp only [D1, Fin.isValue, Fin.val_one]
      exact ⟨by omega, by have := q.isLt; omega⟩
    · simp only [D1, Fin.isValue, Fin.val_one]
      exact ⟨by omega, by have := q.isLt; omega⟩
  have hD1Lang : D1.lang = diamondLang m hm := by
    have hrun : ∀ w, D1.run w = (diamondWDPA m hm).run w := by
      intro w
      funext t
      induction t with
      | zero => rfl
      | succ t ih =>
        change (diamondWDPA m hm).step (D1.run w t) (w t) =
          (diamondWDPA m hm).step ((diamondWDPA m hm).run w t) (w t)
        rw [ih]
    ext w
    simp only [diamondLang, WDPA.lang, WDPA.Accepts, Set.mem_ofPred_eq, hrun]
    let b := w 0
    have hwEq : w = [b] ++ω dropOmega 1 w := by
      have h := takeOmega_append_dropOmega 1 w
      have htake : takeOmega 1 w = [b] := by
        apply List.ext_getElem <;> simp [b]
      rw [htake] at h
      exact h.symm
    have hInfSub : ∀ st ∈ infFinset ((diamondWDPA m hm).run w), ∃ q : Fin m, st = some (b, q) := by
      intro st hst
      obtain ⟨t, ht, hrt⟩ := (mem_infFinset.mp hst) 1
      cases t with
      | zero => omega
      | succ t =>
        rw [hwEq, diamondWDPA_run_prepend m hm b (dropOmega 1 w) t] at hrt
        exact ⟨_, hrt.symm⟩
    cases hb : b
    · have hMax : D1.maxPrio (infFinset ((diamondWDPA m hm).run w)) =
          (diamondWDPA m hm).maxPrio (infFinset ((diamondWDPA m hm).run w)) + 2 := by
        obtain ⟨x0, hx0⟩ := infFinset_nonempty ((diamondWDPA m hm).run w)
        obtain ⟨xMax, hxMaxMem, hxMaxEq⟩ :=
          Finset.exists_mem_eq_sup (infFinset ((diamondWDPA m hm).run w)) ⟨x0, hx0⟩
            (diamondWDPA m hm).prio
        apply Nat.le_antisymm
        · apply Finset.sup_le
          intro x hx
          obtain ⟨q, rfl⟩ := hInfSub x hx
          rw [hb]
          have hle := Finset.le_sup (f := (diamondWDPA m hm).prio) (by rwa [← hb] : some (false, q) ∈ _)
          exact Nat.add_le_add_right hle 2
        · rw [WDPA.maxPrio, hxMaxEq]
          obtain ⟨q, rfl⟩ := hInfSub xMax hxMaxMem
          rw [hb] at hxMaxMem ⊢
          exact Finset.le_sup (f := D1.prio) hxMaxMem
      rw [hMax]
      omega
    · have hMax : D1.maxPrio (infFinset ((diamondWDPA m hm).run w)) =
          (diamondWDPA m hm).maxPrio (infFinset ((diamondWDPA m hm).run w)) := by
        apply Finset.sup_congr rfl
        intro x hx
        obtain ⟨q, rfl⟩ := hInfSub x hx
        rw [hb]
        rfl
      rw [hMax]
  refine ⟨⟨⟨_, inferInstance, inferInstance, diamondWDPA m hm, hIdx0, rfl⟩,
      ⟨_, inferInstance, inferInstance, D1, hIdx1, hD1Lang⟩⟩, ?_⟩
  rintro (h0 | h1)
  · have hred := canonLang_wadgeRed_diamondLang m hm true
    have hmem : canonLang m hm 1 ∈ WagnerClass Bool m 0 := by
      have hred' : WadgeRed (canonWDPA m hm 1).toWDMA.lang (diamondLang m hm) := by
        change WadgeRed (canonWDPA m hm 1).lang (diamondLang m hm) at hred
        rwa [WDPA.toWDMA_lang]
      have := wagnerClass_wadge_closed (canonWDPA m hm 1).toWDMA hm h0 hred'
      rwa [WDPA.toWDMA_lang] at this
    exact canonLang_one_not_mem_zero m hm hmem
  · have hred := canonLang_wadgeRed_diamondLang m hm false
    have hmem : canonLang m hm 0 ∈ WagnerClass Bool m 1 := by
      have hred' : WadgeRed (canonWDPA m hm 0).toWDMA.lang (diamondLang m hm) := by
        change WadgeRed (canonWDPA m hm 0).lang (diamondLang m hm) at hred
        rwa [WDPA.toWDMA_lang]
      have := wagnerClass_wadge_closed (canonWDPA m hm 0).toWDMA hm h1 hred'
      rwa [WDPA.toWDMA_lang] at this
    exact canonLang_zero_not_mem_one m hm hmem

/-- Exhaustiveness: every deterministic Muller recognizable `ω`-language belongs to some finite
level `C_{m + 1}^0` (and `C_{m + 1}^1`) of the Mostowski–Wagner hierarchy. -/
theorem iUnion_wagnerClass_eq_omegaRegular (α : Type) :
    (⋃ m : ℕ, WagnerClass α (m + 1) 0) = OmegaRegularClass α := by
  ext L
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨m, Q, instFin, instDec, P, -, rfl⟩
    let _ : Fintype Q := instFin
    let _ : DecidableEq Q := instDec
    exact ⟨Q, instFin, instDec, P.toWDMA, P.toWDMA_lang⟩
  · rintro ⟨Q, instFin, instDec, A, rfl⟩
    let _ : Fintype Q := instFin
    let _ : DecidableEq Q := instDec
    have hlt : negChainIdx A < Fintype.card Q + 1 := by
      obtain ⟨c, hlen, hc⟩ := exists_altChain_eq_chainIdx A false
      have hle := hc.length_le_card
      change c.length = negChainIdx A at hlen
      omega
    have hmem := (wagner_chain_iff_parity_index A (Fintype.card Q + 1) (Nat.succ_pos _) 0).mpr hlt
    exact ⟨Fintype.card Q, hmem⟩

/-- **Flagship Theorem 1 (Strict Infinite Mostowski–Wagner Hierarchy of `ω`-Regular Languages):**
Over the binary alphabet `Bool`, the Wagner parity-index classes `C_m^0` and `C_m^1` (`m ≥ 1`)
form a strictly ascending, non-collapsing diamond hierarchy whose dual classes are strictly
incomparable at every level and whose union exhausts all `ω`-regular languages. -/
theorem wagner79_strict_infinite_hierarchy :
    (∀ m : ℕ, 1 ≤ m →
      WagnerClass Bool m 0 ⊂ WagnerClass Bool (m + 1) 0 ∩ WagnerClass Bool (m + 1) 1) ∧
    (∀ m : ℕ, 1 ≤ m →
      WagnerClass Bool m 1 ⊂ WagnerClass Bool (m + 1) 0 ∩ WagnerClass Bool (m + 1) 1) ∧
    (∀ m : ℕ, 1 ≤ m →
      WagnerClass Bool m 0 ∪ WagnerClass Bool m 1 ⊂
        WagnerClass Bool (m + 1) 0 ∩ WagnerClass Bool (m + 1) 1) ∧
    (∀ m : ℕ, 1 ≤ m →
      ¬ (WagnerClass Bool m 0 ⊆ WagnerClass Bool m 1) ∧
      ¬ (WagnerClass Bool m 1 ⊆ WagnerClass Bool m 0)) ∧
    (∀ m : ℕ, ∀ L : OmegaLang Bool, L ∈ WagnerClass Bool m 0 ↔ Lᶜ ∈ WagnerClass Bool m 1) ∧
    ((⋃ m : ℕ, WagnerClass Bool (m + 1) 0) = OmegaRegularClass Bool) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, iUnion_wagnerClass_eq_omegaRegular Bool⟩
  · intro m hm
    refine ⟨Set.subset_inter (wagnerClass_subset_succ Bool m 0 0)
        (wagnerClass_subset_succ Bool m 0 1), ?_⟩
    intro hsub
    have hmem : canonLang m hm 1 ∈ WagnerClass Bool (m + 1) 0 ∩ WagnerClass Bool (m + 1) 1 :=
      ⟨wagnerClass_subset_succ Bool m 1 0 (canonLang_mem_wagnerClass m hm 1),
       wagnerClass_subset_succ Bool m 1 1 (canonLang_mem_wagnerClass m hm 1)⟩
    exact canonLang_one_not_mem_zero m hm (hsub hmem)
  · intro m hm
    refine ⟨Set.subset_inter (wagnerClass_subset_succ Bool m 1 0)
        (wagnerClass_subset_succ Bool m 1 1), ?_⟩
    intro hsub
    have hmem : canonLang m hm 0 ∈ WagnerClass Bool (m + 1) 0 ∩ WagnerClass Bool (m + 1) 1 :=
      ⟨wagnerClass_subset_succ Bool m 0 0 (canonLang_mem_wagnerClass m hm 0),
       wagnerClass_subset_succ Bool m 0 1 (canonLang_mem_wagnerClass m hm 0)⟩
    exact canonLang_zero_not_mem_one m hm (hsub hmem)
  · intro m hm
    refine ⟨Set.union_subset
        (Set.subset_inter (wagnerClass_subset_succ Bool m 0 0) (wagnerClass_subset_succ Bool m 0 1))
        (Set.subset_inter (wagnerClass_subset_succ Bool m 1 0) (wagnerClass_subset_succ Bool m 1 1)),
      ?_⟩
    intro hsub
    obtain ⟨hIn, hNot⟩ := diamondLang_separates_union_from_inter m hm
    exact hNot (hsub hIn)
  · intro m hm
    exact ⟨fun h => canonLang_zero_not_mem_one m hm (h (canonLang_mem_wagnerClass m hm 0)),
           fun h => canonLang_one_not_mem_zero m hm (h (canonLang_mem_wagnerClass m hm 1))⟩
  · intro m L
    exact wagnerClass_compl_iff m L

/-! ## Section 2: Computable Finite-Graph DP and Exact Decidability of Wagner Index -/

/-- One-step image of a state set `S` under all alphabet transitions of `A`. -/
def stepImage {α Q : Type} [Fintype α] [DecidableEq Q] (A : WDMA α Q) (S : Finset Q) : Finset Q :=
  S.biUnion (fun x => Finset.univ.image (A.step x))

/-- One-step reflexive reachability expansion `S ∪ stepImage A S`. -/
def stepClosure {α Q : Type} [Fintype α] [DecidableEq Q] (A : WDMA α Q) (S : Finset Q) : Finset Q :=
  S ∪ stepImage A S

/-- Computes all states reachable from `q` in `A` via `|Q|` iterations of `stepClosure`. -/
def reachableFinset {α Q : Type} [Fintype α] [Fintype Q] [DecidableEq Q]
    (A : WDMA α Q) (q : Q) : Finset Q :=
  (stepClosure A)^[Fintype.card Q] {q}

/-- One-step image of `S` restricted to remain inside a subset `L`. -/
def stepImageIn {α Q : Type} [Fintype α] [DecidableEq Q]
    (A : WDMA α Q) (L S : Finset Q) : Finset Q :=
  S.biUnion (fun x => (Finset.univ.image (A.step x)).filter (· ∈ L))

/-- One-step reflexive closure inside `L`. -/
def stepClosureIn {α Q : Type} [Fintype α] [DecidableEq Q]
    (A : WDMA α Q) (L S : Finset Q) : Finset Q :=
  S ∪ stepImageIn A L S

/-- Computes all states reachable from `p` by a nonempty path staying inside `L`. -/
def reachableInPosFinset {α Q : Type} [Fintype α] [DecidableEq Q]
    (A : WDMA α Q) (L : Finset Q) (p : Q) : Finset Q :=
  (stepClosureIn A L)^[L.card] (stepImageIn A L {p})

/-- Shortest-path pigeonhole lemma: any path from `p` to `q` staying inside `U` can be shortened
to a path of length `≤ U.card` staying inside `U`. -/
theorem exists_short_path_in {α Q : Type} [DecidableEq Q] (A : WDMA α Q) (U : Finset Q)
    (p q : Q) (u : List α) (heval : A.evalFrom p u = q) (hsub : pathStates A.step p u ⊆ U) :
    ∃ v : List α, v.length ≤ U.card ∧ A.evalFrom p v = q ∧ pathStates A.step p v ⊆ U := by
  induction hn : u.length using Nat.strong_induction_on generalizing u with
  | h n ih =>
    subst hn
    by_cases hle : u.length ≤ U.card
    · exact ⟨u, hle, heval, hsub⟩
    · have hcardLt : Fintype.card { x : Q // x ∈ U } < Fintype.card (Fin (u.length + 1)) := by
        rw [Fintype.card_coe, Fintype.card_fin]
        omega
      let f : Fin (u.length + 1) → { x : Q // x ∈ U } := fun i =>
        ⟨A.evalFrom p (u.take i.val), hsub ((mem_pathStates_iff A.step p u _).mpr
          ⟨i.val, Nat.le_of_lt_succ i.isLt, rfl⟩)⟩
      obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcardLt
      have hvalEq : A.evalFrom p (u.take i.val) = A.evalFrom p (u.take j.val) :=
        congrArg Subtype.val hfeq
      have hneVal : i.val ≠ j.val := fun h => hij (Fin.ext h)
      wlog hlt : i.val < j.val generalizing i j
      · exact this j i hij.symm hfeq.symm hvalEq.symm hneVal.symm (by omega)
      let u' := u.take i.val ++ u.drop j.val
      have hu'Len : u'.length < u.length := by
        simp only [u', List.length_append, List.length_take, List.length_drop]
        have hi : i.val ≤ u.length := by omega
        have hj : j.val ≤ u.length := by omega
        omega
      have hu'Eval : A.evalFrom p u' = q := by
        simp only [u', WDMA.evalFrom_append, hvalEq]
        rw [← WDMA.evalFrom_append, List.take_append_drop, heval]
      have hu'Sub : pathStates A.step p u' ⊆ U := by
        intro x hx
        rw [pathStates_append, Finset.mem_union] at hx
        rcases hx with hx1 | hx2
        · apply hsub
          rw [mem_pathStates_iff] at hx1 ⊢
          obtain ⟨k, hk, rfl⟩ := hx1
          have hkLe : k ≤ i.val := by
            have := List.length_take_le i.val u; omega
          refine ⟨k, by omega, ?_⟩
          rw [List.take_take, Nat.min_eq_left hkLe]
        · change x ∈ pathStates A.step (A.evalFrom p (u.take i.val)) (u.drop j.val) at hx2
          rw [hvalEq] at hx2
          apply hsub
          rw [mem_pathStates_iff] at hx2 ⊢
          obtain ⟨k, hk, rfl⟩ := hx2
          have hkLe : j.val + k ≤ u.length := by
            simp only [List.length_drop] at hk; omega
          refine ⟨j.val + k, hkLe, ?_⟩
          have htake : u.take (j.val + k) = u.take j.val ++ (u.drop j.val).take k := by
            apply List.ext_getElem
            · simp only [List.length_take, List.length_append, List.length_drop]
              omega
            · intro idx h1 h2
              simp only [List.getElem_take]
              by_cases hltj : idx < (u.take j.val).length
              · rw [List.getElem_append_left hltj, List.getElem_take]
              · have hge : (u.take j.val).length ≤ idx := Nat.le_of_not_lt hltj
                have hlenJ : (u.take j.val).length = j.val := by
                  rw [List.length_take, Nat.min_eq_left (by omega)]
                rw [List.getElem_append_right hge, List.getElem_take, List.getElem_drop]
                congr 1
                omega
          change A.evalFrom p (u.take (j.val + k)) = _
          rw [htake, WDMA.evalFrom_append]
          rfl
      exact ih u'.length hu'Len u' hu'Eval hu'Sub rfl

/-- Exact characterization of `(stepClosureIn A U)^[k] S`: states reachable from some `s ∈ S`
by a path of length `≤ k` whose intermediate states (after `s`) lie in `U`. -/
theorem mem_iterate_stepClosureIn_iff {α Q : Type} [Fintype α] [DecidableEq Q]
    (A : WDMA α Q) (U S : Finset Q) (k : ℕ) (x : Q) :
    x ∈ (stepClosureIn A U)^[k] S ↔
      ∃ s ∈ S, ∃ u : List α, u.length ≤ k ∧ A.evalFrom s u = x ∧
        ∀ j, 1 ≤ j → j ≤ u.length → A.evalFrom s (u.take j) ∈ U := by
  induction k generalizing x with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.le_zero, List.length_eq_zero_iff]
    constructor
    · intro hx
      exact ⟨x, hx, [], rfl, rfl, fun j h1 h2 => by simp at h2; omega⟩
    · rintro ⟨s, hs, u, rfl, rfl, -⟩
      exact hs
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp only [stepClosureIn, Finset.mem_union, stepImageIn, Finset.mem_biUnion,
      Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (hx | ⟨y, hy, ⟨a, rfl⟩, hxU⟩)
      · obtain ⟨s, hs, u, hlen, heval, hstay⟩ := (ih x).mp hx
        exact ⟨s, hs, u, Nat.le_succ_of_le hlen, heval, hstay⟩
      · obtain ⟨s, hs, u, hlen, rfl, hstay⟩ := (ih y).mp hy
        refine ⟨s, hs, u ++ [a], by simp; omega, by rw [WDMA.evalFrom_append]; rfl, ?_⟩
        intro j h1 h2
        rw [List.length_append, List.length_singleton] at h2
        by_cases hj : j ≤ u.length
        · rw [List.take_append_of_le_length hj]
          exact hstay j h1 hj
        · have hjeq : j = u.length + 1 := by omega
          subst hjeq
          rw [show (u ++ [a]).take (u.length + 1) = u ++ [a] from
            List.take_of_length_le (by simp)]
          rw [WDMA.evalFrom_append]
          exact hxU
    · rintro ⟨s, hs, u, hlen, rfl, hstay⟩
      by_cases hu : u.length ≤ k
      · exact Or.inl ((ih _).mpr ⟨s, hs, u, hu, rfl, hstay⟩)
      · have hpos : 0 < u.length := by omega
        have hne : u ≠ [] := List.ne_nil_of_length_pos hpos
        let u' := u.dropLast
        let a := u.getLast hne
        have huEq : u = u' ++ [a] := (List.dropLast_append_getLast hne).symm
        have hu'Len : u'.length ≤ k := by
          simp only [u', List.length_dropLast]
          omega
        have hy : A.evalFrom s u' ∈ (stepClosureIn A U)^[k] S := by
          rw [ih]
          refine ⟨s, hs, u', hu'Len, rfl, ?_⟩
          intro j h1 h2
          have hjLe : j ≤ u.length := by rw [huEq, List.length_append]; omega
          have htake : u.take j = u'.take j := by
            conv_lhs => rw [huEq]
            exact List.take_append_of_le_length h2
          rw [← htake]
          exact hstay j h1 hjLe
        right
        refine ⟨A.evalFrom s u', hy, ⟨a, ?_⟩, ?_⟩
        · conv_rhs => rw [huEq, WDMA.evalFrom_append]
          rfl
        · have h := hstay u.length hpos le_rfl
          rwa [List.take_length] at h

/-- `reachableFinset A q` computes the exact set of states reachable from `q`. -/
theorem mem_reachableFinset_iff {α Q : Type} [Fintype α] [Fintype Q] [DecidableEq Q]
    (A : WDMA α Q) (q x : Q) :
    x ∈ reachableFinset A q ↔ Reachable A q x := by
  have hstepEq : stepClosure A = stepClosureIn A Finset.univ := by
    funext S
    ext y
    simp [stepClosure, stepClosureIn, stepImage, stepImageIn]
  simp only [reachableFinset, hstepEq]
  rw [mem_iterate_stepClosureIn_iff]
  constructor
  · rintro ⟨s, hs, u, -, heval, -⟩
    simp only [Finset.mem_singleton] at hs
    subst hs
    exact ⟨u, heval⟩
  · rintro ⟨u, heval⟩
    obtain ⟨v, hvLen, hvEval, -⟩ :=
      exists_short_path_in A Finset.univ q x u heval (Finset.subset_univ _)
    rw [Finset.card_univ] at hvLen
    exact ⟨q, Finset.mem_singleton_self q, v, hvLen, hvEval, fun _ _ _ => Finset.mem_univ _⟩

/-- For `p ∈ L`, `reachableInPosFinset A L p` computes the exact set of states reachable from `p`
via a nonempty path staying inside `L`. -/
theorem mem_reachableInPosFinset_iff {α Q : Type} [Fintype α] [DecidableEq Q]
    (A : WDMA α Q) (L : Finset Q) {p : Q} (hp : p ∈ L) (q : Q) :
    q ∈ reachableInPosFinset A L p ↔ ReachableInPos A L p q := by
  simp only [reachableInPosFinset]
  rw [mem_iterate_stepClosureIn_iff]
  constructor
  · rintro ⟨s, hs, u, -, heval, hstay⟩
    simp only [stepImageIn, Finset.mem_biUnion, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_image, Finset.mem_univ, true_and] at hs
    obtain ⟨_, rfl, ⟨a, rfl⟩, hsL⟩ := hs
    refine ⟨a :: u, List.cons_ne_nil a u, heval, ?_⟩
    intro x hx
    rw [mem_pathStates_iff] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    cases k with
    | zero => exact hp
    | succ k =>
      cases k with
      | zero => exact hsL
      | succ k =>
        simp only [List.length_cons] at hk
        exact hstay (k + 1) (Nat.succ_pos k) (by omega)
  · rintro ⟨u, huNe, heval, hsub⟩
    cases u with
    | nil => exact absurd rfl huNe
    | cons a u' =>
      have haL : A.step p a ∈ L := hsub ((mem_pathStates_iff A.step p (a :: u') _).mpr
        ⟨1, Nat.succ_le_succ (Nat.zero_le _), rfl⟩)
      have hu'Sub : pathStates A.step (A.step p a) u' ⊆ L := by
        intro x hx
        apply hsub
        simp only [pathStates, Finset.mem_insert]
        exact Or.inr hx
      obtain ⟨v, hvLen, hvEval, hvSub⟩ := exists_short_path_in A L (A.step p a) q u' heval hu'Sub
      refine ⟨A.step p a, ?_, v, hvLen, hvEval, ?_⟩
      · simp only [stepImageIn, Finset.mem_biUnion, Finset.mem_singleton, Finset.mem_filter,
          Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨p, rfl, ⟨a, rfl⟩, haL⟩
      · intro j _ hj
        exact hvSub ((mem_pathStates_iff A.step (A.step p a) v _).mpr ⟨j, hj, rfl⟩)

/-- Computable Boolean loop predicate deciding whether `L ⊆ Q` is a reachable strongly connected
loop of `A`. -/
def isLoopBool {α Q : Type} [Fintype α] [Fintype Q] [DecidableEq Q]
    (A : WDMA α Q) (L : Finset Q) : Bool :=
  decide (L.Nonempty ∧
    (∃ q ∈ L, q ∈ reachableFinset A A.start) ∧
    (∀ p ∈ L, ∀ q ∈ L, q ∈ reachableInPosFinset A L p))

/-- `isLoopBool A L = true` iff `IsLoop A L`. -/
theorem isLoopBool_eq_true_iff {α Q : Type} [Fintype α] [Fintype Q] [DecidableEq Q]
    (A : WDMA α Q) (L : Finset Q) :
    isLoopBool A L = true ↔ IsLoop A L := by
  simp only [isLoopBool, decide_eq_true_eq, IsLoop]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · constructor
    · rintro ⟨q, hq, hreach⟩
      exact ⟨q, hq, (mem_reachableFinset_iff A A.start q).mp hreach⟩
    · rintro ⟨q, hq, hreach⟩
      exact ⟨q, hq, (mem_reachableFinset_iff A A.start q).mpr hreach⟩
  · constructor
    · intro h p hp q hq
      exact (mem_reachableInPosFinset_iff A L hp q).mp (h p hp q hq)
    · intro h p hp q hq
      exact (mem_reachableInPosFinset_iff A L hp q).mpr (h p hp q hq)

/-- Computable finite lattice of all loops of a finite `WDMA`. -/
def loopFinset {α Q : Type} [Fintype α] [Fintype Q] [DecidableEq Q]
    (A : WDMA α Q) : Finset (Finset Q) :=
  Finset.univ.powerset.filter (fun L => isLoopBool A L = true)

/-- Exact membership characterization of `loopFinset A`. -/
theorem mem_loopFinset_iff {α Q : Type} [Fintype α] [Fintype Q] [DecidableEq Q]
    (A : WDMA α Q) (L : Finset Q) :
    L ∈ loopFinset A ↔ IsLoop A L := by
  simp only [loopFinset, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
    isLoopBool_eq_true_iff]

/-- Computable proper-subset test on finite state sets. -/
def ssubsetBool {Q : Type} [DecidableEq Q] (L₁ L₂ : Finset Q) : Bool :=
  decide (L₁ ⊆ L₂ ∧ L₁ ≠ L₂)

/-- `ssubsetBool L₁ L₂ = true` iff `L₁ ⊂ L₂`. -/
theorem ssubsetBool_eq_true_iff {Q : Type} [DecidableEq Q] (L₁ L₂ : Finset Q) :
    ssubsetBool L₁ L₂ = true ↔ L₁ ⊂ L₂ := by
  simp [ssubsetBool, Finset.ssubset_iff_subset_ne]

/-- Dynamic programming over the loop inclusion DAG computing the maximum alternating chain
length starting at `L`. -/
def chainLenFromLoop {α Q : Type} [DecidableEq Q] (A : WDMA α Q)
    (loops : Finset (Finset Q)) : ℕ → Finset Q → ℕ
  | 0, _ => 1
  | fuel + 1, L =>
    1 + ((loops.filter (fun L' => ssubsetBool L L' = true ∧ A.accept L' ≠ A.accept L)).sup
      (chainLenFromLoop A loops fuel))

/-- Computable alternating chain index `d⁺(A)` (`b = true`) or `d⁻(A)` (`b = false`). -/
def computeChainIdx {α Q : Type} [Fintype α] [Fintype Q] [DecidableEq Q]
    (A : WDMA α Q) (b : Bool) : ℕ :=
  let loops := loopFinset A
  (loops.filter (fun L => A.accept L = b)).sup (chainLenFromLoop A loops (Fintype.card Q))

/-- Computable positive chain index `d⁺(A)`. -/
def computePosChainIdx {α Q : Type} [Fintype α] [Fintype Q] [DecidableEq Q]
    (A : WDMA α Q) : ℕ :=
  computeChainIdx A true

/-- Computable negative chain index `d⁻(A)`. -/
def computeNegChainIdx {α Q : Type} [Fintype α] [Fintype Q] [DecidableEq Q]
    (A : WDMA α Q) : ℕ :=
  computeChainIdx A false

/-- Computable Wagner alternation index `max (d⁺(A)) (d⁻(A))`. -/
def computeWagnerChainBound {α Q : Type} [Fintype α] [Fintype Q] [DecidableEq Q]
    (A : WDMA α Q) : ℕ :=
  max (computePosChainIdx A) (computeNegChainIdx A)

/-- Executable decision procedure testing whether `A` admits an equivalent `WDPA` of parity
index `(m, s)`. -/
def decideWagnerIndex {α Q : Type} [Fintype α] [Fintype Q] [DecidableEq Q]
    (A : WDMA α Q) (m : ℕ) (s : Fin 2) : Bool :=
  decide (1 ≤ m ∧ computeChainIdx A (decide (s = 1)) < m)

/-- Upper bound: any alternating chain starting at `L` has length at most `chainLenFromLoop`
whenever `Fintype.card Q - L.card ≤ fuel`. -/
theorem altChain_length_le_chainLenFromLoop {α Q : Type} [Fintype α] [Fintype Q] [DecidableEq Q]
    (A : WDMA α Q) :
    ∀ (fuel : ℕ) (L : Finset Q) (cs : List (Finset Q)),
      Fintype.card Q - L.card ≤ fuel →
      IsAltChain A (A.accept L) (L :: cs) →
      (L :: cs).length ≤ chainLenFromLoop A (loopFinset A) fuel L := by
  intro fuel
  induction fuel with
  | zero =>
    intro L cs hfuel hc
    cases cs with
    | nil => exact le_rfl
    | cons L' cs' =>
      exfalso
      have hss : L ⊂ L' :=
        List.pairwise_iff_getElem.mp hc.2.1 0 1 (Nat.zero_lt_succ _) (by simp) (Nat.zero_lt_one)
      have hcardLt : L.card < L'.card := Finset.card_lt_card hss
      have hcardLe : L'.card ≤ Fintype.card Q := Finset.card_le_univ L'
      omega
  | succ fuel ih =>
    intro L cs hfuel hc
    cases cs with
    | nil =>
      simp only [List.length_singleton, chainLenFromLoop]
      exact Nat.le_add_right 1 _
    | cons L' cs' =>
      have hss : L ⊂ L' :=
        List.pairwise_iff_getElem.mp hc.2.1 0 1 (Nat.zero_lt_succ _) (by simp) (Nat.zero_lt_one)
      have hL'Loop : IsLoop A L' := hc.1 L' (by simp)
      have hacc1 := hc.2.2 1 (by simp)
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.one_mod, one_ne_zero,
        ↓reduceIte] at hacc1
      have haccNe : A.accept L' ≠ A.accept L := by
        rw [hacc1]
        cases A.accept L <;> decide
      have htail : IsAltChain A (A.accept L') (L' :: cs') := by
        have ht := hc.tail
        simp only [List.tail_cons] at ht
        rwa [← hacc1] at ht
      have hcardLt : L.card < L'.card := Finset.card_lt_card hss
      have hfuel' : Fintype.card Q - L'.card ≤ fuel := by omega
      have hih := ih L' cs' hfuel' htail
      have hmem : L' ∈ (loopFinset A).filter
          (fun M => ssubsetBool L M = true ∧ A.accept M ≠ A.accept L) := by
        simp only [Finset.mem_filter, mem_loopFinset_iff, ssubsetBool_eq_true_iff]
        exact ⟨hL'Loop, hss, haccNe⟩
      have hsup := Finset.le_sup (f := chainLenFromLoop A (loopFinset A) fuel) hmem
      simp only [List.length_cons, chainLenFromLoop] at hih ⊢
      omega

/-- Lower bound: `chainLenFromLoop` is realized by an actual alternating chain starting at `L`. -/
theorem exists_altChain_eq_chainLenFromLoop {α Q : Type} [Fintype α] [Fintype Q] [DecidableEq Q]
    (A : WDMA α Q) :
    ∀ (fuel : ℕ) (L : Finset Q), IsLoop A L →
      ∃ cs : List (Finset Q),
        (L :: cs).length = chainLenFromLoop A (loopFinset A) fuel L ∧
        IsAltChain A (A.accept L) (L :: cs) := by
  intro fuel
  induction fuel with
  | zero =>
    intro L hL
    refine ⟨[], rfl, by simp [hL], List.pairwise_singleton _ _, ?_⟩
    intro i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi
    subst hi
    rfl
  | succ fuel ih =>
    intro L hL
    let nextSet := (loopFinset A).filter
      (fun M => ssubsetBool L M = true ∧ A.accept M ≠ A.accept L)
    by_cases hne : nextSet.Nonempty
    · obtain ⟨L', hL'Mem, hL'Sup⟩ :=
        Finset.exists_mem_eq_sup nextSet hne (chainLenFromLoop A (loopFinset A) fuel)
      simp only [nextSet, Finset.mem_filter, mem_loopFinset_iff, ssubsetBool_eq_true_iff] at hL'Mem
      obtain ⟨hL'Loop, hss, haccNe⟩ := hL'Mem
      obtain ⟨cs', hcs'Len, hcs'Alt⟩ := ih L' hL'Loop
      refine ⟨L' :: cs', ?_, ?_, ?_, ?_⟩
      · simp only [chainLenFromLoop, List.length_cons]
        change cs'.length + 1 + 1 = 1 + nextSet.sup (chainLenFromLoop A (loopFinset A) fuel)
        rw [hL'Sup, ← hcs'Len]
        simp only [List.length_cons]
        omega
      · intro M hM
        rcases List.mem_cons.mp hM with rfl | hM'
        · exact hL
        · exact hcs'Alt.1 M hM'
      · rw [List.pairwise_cons]
        refine ⟨?_, hcs'Alt.2.1⟩
        intro M hM
        rcases List.mem_cons.mp hM with rfl | hM'
        · exact hss
        · have hL'M : L' ⊂ M := (List.pairwise_cons.mp hcs'Alt.2.1).1 M hM'
          exact lt_trans hss hL'M
      · intro i hi
        cases i with
        | zero => rfl
        | succ i =>
          simp only [List.getElem_cons_succ]
          have hi' : i < (L' :: cs').length := Nat.lt_of_succ_lt_succ hi
          rw [hcs'Alt.2.2 i hi']
          have hflip : A.accept L' = !A.accept L := by
            cases h1 : A.accept L <;> cases h2 : A.accept L' <;> simp [h1, h2] at haccNe ⊢
          rw [hflip]
          by_cases hev : i % 2 = 0
          · have hodd : (i + 1) % 2 ≠ 0 := by omega
            simp [hev, hodd]
          · have hev' : (i + 1) % 2 = 0 := by omega
            simp [hev, hev']
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨[], ?_, by simp [hL], List.pairwise_singleton _ _, ?_⟩
      · simp only [chainLenFromLoop, List.length_singleton]
        change 1 = 1 + nextSet.sup (chainLenFromLoop A (loopFinset A) fuel)
        rw [hne]
        simp
      · intro i hi
        simp only [List.length_singleton, Nat.lt_one_iff] at hi
        subst hi
        rfl

/-- Exact correctness of the finite-graph DP: `computeChainIdx A b = chainIdx A b`. -/
theorem computeChainIdx_eq_chainIdx {α Q : Type} [Fintype α] [Fintype Q] [DecidableEq Q]
    (A : WDMA α Q) (b : Bool) :
    computeChainIdx A b = chainIdx A b := by
  apply Nat.le_antisymm
  · simp only [computeChainIdx]
    apply Finset.sup_le
    intro L hL
    simp only [Finset.mem_filter, mem_loopFinset_iff] at hL
    obtain ⟨hLoop, hAcc⟩ := hL
    obtain ⟨cs, hlen, hc⟩ := exists_altChain_eq_chainLenFromLoop A (Fintype.card Q) L hLoop
    rw [hAcc] at hc
    rw [← hlen]
    exact length_le_chainIdx hc
  · obtain ⟨c, hlen, hc⟩ := exists_altChain_eq_chainIdx A b
    rw [← hlen]
    cases c with
    | nil => exact Nat.zero_le _
    | cons L cs =>
      have hLoop : IsLoop A L := hc.1 L List.mem_cons_self
      have hAcc : A.accept L = b := by simpa using hc.2.2 0 (Nat.zero_lt_succ _)
      have hhc : IsAltChain A (A.accept L) (L :: cs) := by rwa [hAcc]
      have hle := altChain_length_le_chainLenFromLoop A (Fintype.card Q) L cs (Nat.sub_le _ _) hhc
      have hmem : L ∈ (loopFinset A).filter (fun M => A.accept M = b) := by
        simp only [Finset.mem_filter, mem_loopFinset_iff]
        exact ⟨hLoop, hAcc⟩
      exact le_trans hle (Finset.le_sup (f := chainLenFromLoop A (loopFinset A) (Fintype.card Q)) hmem)

/-- Exact correctness of `computePosChainIdx`, `computeNegChainIdx`, and `computeWagnerChainBound`. -/
theorem computeWagnerChainBound_eq {α Q : Type} [Fintype α] [Fintype Q] [DecidableEq Q]
    (A : WDMA α Q) :
    computePosChainIdx A = posChainIdx A ∧
    computeNegChainIdx A = negChainIdx A ∧
    computeWagnerChainBound A = wagnerIndex A :=
  ⟨computeChainIdx_eq_chainIdx A true,
   computeChainIdx_eq_chainIdx A false,
   by simp only [computeWagnerChainBound, wagnerIndex, computePosChainIdx, computeNegChainIdx,
       computeChainIdx_eq_chainIdx]⟩

/-- **Flagship Theorem 2 (Exact Decidability of the Wagner / Mostowski Index):**
`decideWagnerIndex A m s = true` iff `m ≥ 1` and `A.lang ∈ WagnerClass α m s`. -/
theorem decideWagnerIndex_iff {α Q : Type} [Fintype α] [Fintype Q] [DecidableEq Q]
    (A : WDMA α Q) (m : ℕ) (s : Fin 2) :
    decideWagnerIndex A m s = true ↔ 1 ≤ m ∧ A.lang ∈ WagnerClass α m s := by
  simp only [decideWagnerIndex, decide_eq_true_eq, computeChainIdx_eq_chainIdx]
  constructor
  · rintro ⟨hm, hlt⟩
    exact ⟨hm, (wagner_chain_iff_parity_index A m hm s).mpr hlt⟩
  · rintro ⟨hm, hmem⟩
    exact ⟨hm, (wagner_chain_iff_parity_index A m hm s).mp hmem⟩

/-! ### Base-Level Specializations: `DBW` (`d⁺ ≤ 1`, Landweber `G_δ`) and `DCA` (`d⁻ ≤ 1`, `F_σ`) -/

/-- A concrete deterministic Büchi automaton (`DBW`) accepting `w` iff some state in `acceptStates`
is visited infinitely often. -/
structure DBW (α Q : Type) where
  -- Initial state.
  start : Q
  -- Transition function.
  step : Q → α → Q
  -- Set of accepting Büchi states.
  acceptStates : Finset Q

/-- Run of a `DBW` on an `ω`-word. -/
def DBW.run {α Q : Type} (D : DBW α Q) (w : OmegaWord α) : ℕ → Q
  | 0 => D.start
  | t + 1 => D.step (D.run w t) (w t)

/-- Language recognized by a `DBW`: at least one state of `acceptStates` is visited infinitely often. -/
def DBW.lang {α Q : Type} [Fintype Q] [DecidableEq Q] (D : DBW α Q) : OmegaLang α :=
  { w | (infFinset (D.run w) ∩ D.acceptStates).Nonempty }

/-- An `ω`-language is `DBW`-recognizable if some finite `DBW` recognizes it. -/
def IsDBWRecognizable {α : Type} (L : OmegaLang α) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (D : DBW α Q), D.lang = L

/-- A concrete deterministic co-Büchi automaton (`DCA`) accepting `w` iff every infinitely-often
visited state lies in `acceptStates`. -/
structure DCA (α Q : Type) where
  -- Initial state.
  start : Q
  -- Transition function.
  step : Q → α → Q
  -- Set of safe co-Büchi states.
  acceptStates : Finset Q

/-- Run of a `DCA` on an `ω`-word. -/
def DCA.run {α Q : Type} (D : DCA α Q) (w : OmegaWord α) : ℕ → Q
  | 0 => D.start
  | t + 1 => D.step (D.run w t) (w t)

/-- Language recognized by a `DCA`: eventually all visited states lie inside `acceptStates`. -/
def DCA.lang {α Q : Type} [Fintype Q] (D : DCA α Q) : OmegaLang α :=
  { w | infFinset (D.run w) ⊆ D.acceptStates }

/-- An `ω`-language is `DCA`-recognizable if some finite `DCA` recognizes it. -/
def IsDCARecognizable {α : Type} (L : OmegaLang α) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (D : DCA α Q), D.lang = L

/-- Exact equivalence `DBW`-recognizable ↔ `WagnerClass α 2 1` (priorities `{1, 2}`). -/
theorem isDBWRecognizable_iff_wagnerClass {α : Type} (L : OmegaLang α) :
    IsDBWRecognizable L ↔ L ∈ WagnerClass α 2 1 := by
  constructor
  · rintro ⟨Q, instFin, instDec, D, rfl⟩
    let _ : Fintype Q := instFin
    let _ : DecidableEq Q := instDec
    let P : WDPA α Q := {
      start := D.start
      step := D.step
      prio := fun q => if q ∈ D.acceptStates then 2 else 1
    }
    refine ⟨Q, instFin, instDec, P, ?_, ?_⟩
    · intro q; simp only [P]; split_ifs <;> omega
    · have hrun : ∀ w, P.run w = D.run w := by
        intro w; funext t; induction t with
        | zero => rfl
        | succ t ih => change D.step (P.run w t) (w t) = D.step (D.run w t) (w t); rw [ih]
      ext w
      simp only [WDPA.lang, WDPA.Accepts, DBW.lang, Set.mem_ofPred_eq, hrun]
      constructor
      · intro hev
        obtain ⟨q0, hq0⟩ := infFinset_nonempty (D.run w)
        obtain ⟨qMax, hqMaxMem, hqMaxEq⟩ :=
          Finset.exists_mem_eq_sup (infFinset (D.run w)) ⟨q0, hq0⟩ P.prio
        rw [WDPA.maxPrio, hqMaxEq] at hev
        simp only [P] at hev
        split_ifs at hev with hacc
        exact ⟨qMax, Finset.mem_inter.mpr ⟨hqMaxMem, hacc⟩⟩
      · rintro ⟨q, hq⟩
        obtain ⟨hqInf, hqAcc⟩ := Finset.mem_inter.mp hq
        have hge : 2 ≤ P.maxPrio (infFinset (D.run w)) := by
          have h : P.prio q ≤ P.maxPrio (infFinset (D.run w)) := Finset.le_sup (f := P.prio) hqInf
          simp only [P, hqAcc, ↓reduceIte] at h
          exact h
        have hle : P.maxPrio (infFinset (D.run w)) ≤ 2 := by
          apply Finset.sup_le; intro x _; simp only [P]; split_ifs <;> omega
        have heq : P.maxPrio (infFinset (D.run w)) = 2 := Nat.le_antisymm hle hge
        rw [heq]
  · rintro ⟨Q, instFin, instDec, P, hidx, rfl⟩
    let _ : Fintype Q := instFin
    let _ : DecidableEq Q := instDec
    let D : DBW α Q := {
      start := P.start
      step := P.step
      acceptStates := Finset.univ.filter (fun q => P.prio q = 2)
    }
    refine ⟨Q, instFin, instDec, D, ?_⟩
    have hrun : ∀ w, D.run w = P.run w := by
      intro w; funext t; induction t with
      | zero => rfl
      | succ t ih => change P.step (D.run w t) (w t) = P.step (P.run w t) (w t); rw [ih]
    ext w
    simp only [DBW.lang, WDPA.lang, WDPA.Accepts, Set.mem_ofPred_eq, hrun]
    have hvals : ∀ q : Q, P.prio q = 1 ∨ P.prio q = 2 := by
      intro q; have := hidx q; simp only [Fin.isValue, Fin.val_one] at this; omega
    constructor
    · rintro ⟨q, hq⟩
      obtain ⟨hqInf, hqAcc⟩ := Finset.mem_inter.mp hq
      have hq2 : P.prio q = 2 := by simpa [D] using hqAcc
      have hge : 2 ≤ P.maxPrio (infFinset (P.run w)) := by
        have h : P.prio q ≤ P.maxPrio (infFinset (P.run w)) := Finset.le_sup (f := P.prio) hqInf
        omega
      have hle : P.maxPrio (infFinset (P.run w)) ≤ 2 := by
        apply Finset.sup_le; intro x _; rcases hvals x with h | h <;> omega
      rw [Nat.le_antisymm hle hge]
    · intro hev
      obtain ⟨q0, hq0⟩ := infFinset_nonempty (P.run w)
      obtain ⟨qMax, hqMaxMem, hqMaxEq⟩ :=
        Finset.exists_mem_eq_sup (infFinset (P.run w)) ⟨q0, hq0⟩ P.prio
      rw [WDPA.maxPrio, hqMaxEq] at hev
      rcases hvals qMax with h1 | h2
      · omega
      · exact ⟨qMax, Finset.mem_inter.mpr ⟨hqMaxMem, by simp [D, h2]⟩⟩

/-- Exact equivalence `DCA`-recognizable ↔ `WagnerClass α 2 0` (priorities `{0, 1}`). -/
theorem isDCARecognizable_iff_wagnerClass {α : Type} (L : OmegaLang α) :
    IsDCARecognizable L ↔ L ∈ WagnerClass α 2 0 := by
  constructor
  · rintro ⟨Q, instFin, instDec, D, rfl⟩
    let _ : Fintype Q := instFin
    let _ : DecidableEq Q := instDec
    let P : WDPA α Q := {
      start := D.start
      step := D.step
      prio := fun q => if q ∈ D.acceptStates then 0 else 1
    }
    refine ⟨Q, instFin, instDec, P, ?_, ?_⟩
    · intro q; simp only [P]; split_ifs <;> omega
    · have hrun : ∀ w, P.run w = D.run w := by
        intro w; funext t; induction t with
        | zero => rfl
        | succ t ih => change D.step (P.run w t) (w t) = D.step (D.run w t) (w t); rw [ih]
      ext w
      simp only [WDPA.lang, WDPA.Accepts, DCA.lang, Set.mem_ofPred_eq, hrun]
      constructor
      · intro hev q hqInf
        by_contra hnot
        have hge : 1 ≤ P.maxPrio (infFinset (D.run w)) := by
          have h : P.prio q ≤ P.maxPrio (infFinset (D.run w)) := Finset.le_sup (f := P.prio) hqInf
          simp only [P, hnot, ↓reduceIte] at h
          exact h
        have hle : P.maxPrio (infFinset (D.run w)) ≤ 1 := by
          apply Finset.sup_le; intro x _; simp only [P]; split_ifs <;> omega
        have heq : P.maxPrio (infFinset (D.run w)) = 1 := Nat.le_antisymm hle hge
        omega
      · intro hsub
        have hzero : P.maxPrio (infFinset (D.run w)) = 0 := by
          apply Nat.eq_zero_of_le_zero
          apply Finset.sup_le
          intro x hx
          simp [P, hsub hx]
        rw [hzero]
  · rintro ⟨Q, instFin, instDec, P, hidx, rfl⟩
    let _ : Fintype Q := instFin
    let _ : DecidableEq Q := instDec
    let D : DCA α Q := {
      start := P.start
      step := P.step
      acceptStates := Finset.univ.filter (fun q => P.prio q = 0)
    }
    refine ⟨Q, instFin, instDec, D, ?_⟩
    have hrun : ∀ w, D.run w = P.run w := by
      intro w; funext t; induction t with
      | zero => rfl
      | succ t ih => change P.step (D.run w t) (w t) = P.step (P.run w t) (w t); rw [ih]
    ext w
    simp only [DCA.lang, WDPA.lang, WDPA.Accepts, Set.mem_ofPred_eq, hrun]
    have hvals : ∀ q : Q, P.prio q = 0 ∨ P.prio q = 1 := by
      intro q; have := hidx q; simp only [Fin.isValue, Fin.val_zero] at this; omega
    constructor
    · intro hsub
      have hzero : P.maxPrio (infFinset (P.run w)) = 0 := by
        apply Nat.eq_zero_of_le_zero
        apply Finset.sup_le
        intro x hx
        have := hsub hx
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at this
        omega
      rw [hzero]
    · intro hev q hqInf
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hvals q with h0 | h1
      · exact h0
      · exfalso
        have hge : 1 ≤ P.maxPrio (infFinset (P.run w)) := by
          have h : P.prio q ≤ P.maxPrio (infFinset (P.run w)) := Finset.le_sup (f := P.prio) hqInf
          omega
        have hle : P.maxPrio (infFinset (P.run w)) ≤ 1 := by
          apply Finset.sup_le; intro x _; rcases hvals x with h | h <;> omega
        have heq : P.maxPrio (infFinset (P.run w)) = 1 := Nat.le_antisymm hle hge
        omega

/-- Executable decision procedure for `DBW`-recognizability (`d⁺(A) ≤ 1`). -/
def decideDBWRecognizable {α Q : Type} [Fintype α] [Fintype Q] [DecidableEq Q]
    (A : WDMA α Q) : Bool :=
  decide (computePosChainIdx A ≤ 1)

/-- Executable decision procedure for `DCA`-recognizability (`d⁻(A) ≤ 1`). -/
def decideDCARecognizable {α Q : Type} [Fintype α] [Fintype Q] [DecidableEq Q]
    (A : WDMA α Q) : Bool :=
  decide (computeNegChainIdx A ≤ 1)

/-- Exact decidability of `DBW`-recognizability (`d⁺(A) ≤ 1`, Landweber `G_δ` level). -/
theorem decideDBWRecognizable_iff {α Q : Type} [Fintype α] [Fintype Q] [DecidableEq Q]
    (A : WDMA α Q) :
    decideDBWRecognizable A = true ↔ IsDBWRecognizable A.lang := by
  rw [isDBWRecognizable_iff_wagnerClass]
  simp only [decideDBWRecognizable, decide_eq_true_eq, computePosChainIdx,
    computeChainIdx_eq_chainIdx]
  have h := wagner_chain_iff_parity_index A 2 (by omega) 1
  have hdec : decide ((1 : Fin 2) = 1) = true := rfl
  rw [hdec] at h
  have hiff : A.lang ∈ WagnerClass α 2 1 ↔ chainIdx A true < 2 := h
  rw [hiff]
  omega

/-- Exact decidability of `DCA`-recognizability (`d⁻(A) ≤ 1`, Landweber `F_σ` level). -/
theorem decideDCARecognizable_iff {α Q : Type} [Fintype α] [Fintype Q] [DecidableEq Q]
    (A : WDMA α Q) :
    decideDCARecognizable A = true ↔ IsDCARecognizable A.lang := by
  rw [isDCARecognizable_iff_wagnerClass]
  simp only [decideDCARecognizable, decide_eq_true_eq, computeNegChainIdx,
    computeChainIdx_eq_chainIdx]
  have h := wagner_chain_iff_parity_index A 2 (by omega) 0
  have hdec : decide ((0 : Fin 2) = 1) = false := rfl
  rw [hdec] at h
  have hiff : A.lang ∈ WagnerClass α 2 0 ↔ chainIdx A false < 2 := h
  rw [hiff]
  omega

/-- Open sets in the Cantor topology on `α^ω`. -/
def IsOpenOmega {α : Type} (U : OmegaLang α) : Prop :=
  ∀ w ∈ U, ∃ m : ℕ, ∀ w' : OmegaWord α, (∀ i < m, w' i = w i) → w' ∈ U

/-- Closed sets in the Cantor topology on `α^ω` (complements of open sets). -/
def IsClosedOmega {α : Type} (F : OmegaLang α) : Prop :=
  IsOpenOmega Fᶜ

/-- Countable intersections of open sets (`G_δ` / `Π⁰₂`) in Cantor space. -/
def IsGDelta {α : Type} (L : OmegaLang α) : Prop :=
  ∃ U : ℕ → OmegaLang α, (∀ n, IsOpenOmega (U n)) ∧ L = ⋂ n : ℕ, U n

/-- Countable unions of closed sets (`F_σ` / `Σ⁰₂`) in Cantor space. -/
def IsFSigma {α : Type} (L : OmegaLang α) : Prop :=
  ∃ F : ℕ → OmegaLang α, (∀ n, IsClosedOmega (F n)) ∧ L = ⋃ n : ℕ, F n

/-- Every `DBW`-recognizable language lies in the Borel class `G_δ` (Landweber 1969). -/
theorem isGDelta_of_isDBWRecognizable {α : Type} {L : OmegaLang α} (h : IsDBWRecognizable L) :
    IsGDelta L := by
  obtain ⟨Q, instFin, instDec, D, rfl⟩ := h
  let _ : Fintype Q := instFin
  let _ : DecidableEq Q := instDec
  let U : ℕ → OmegaLang α := fun n => { w | ∃ k ≥ n, D.run w k ∈ D.acceptStates }
  have hRunCongr : ∀ (w w' : OmegaWord α) (k : ℕ),
      (∀ i < k, w' i = w i) → D.run w' k = D.run w k := by
    intro w w' k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hpre
      change D.step (D.run w' k) (w' k) = D.step (D.run w k) (w k)
      rw [ih (fun i hi => hpre i (Nat.lt_succ_of_lt hi)), hpre k (Nat.lt_succ_self k)]
  refine ⟨U, ?_, ?_⟩
  · intro n w ⟨k, hk, hacc⟩
    refine ⟨k, fun w' hw' => ⟨k, hk, ?_⟩⟩
    rwa [hRunCongr w w' k hw']
  · ext w
    simp only [DBW.lang, Set.mem_iInter, U, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨q, hq⟩ n
      obtain ⟨hqInf, hqAcc⟩ := Finset.mem_inter.mp hq
      obtain ⟨k, hk, hrk⟩ := (mem_infFinset.mp hqInf) n
      exact ⟨k, hk, by rwa [hrk]⟩
    · intro hall
      obtain ⟨N, hN⟩ := exists_tail_mem_infFinset (D.run w)
      obtain ⟨k, hk, hacc⟩ := hall N
      exact ⟨D.run w k, Finset.mem_inter.mpr ⟨hN k hk, hacc⟩⟩

/-- Every `DCA`-recognizable language lies in the Borel class `F_σ` (Landweber 1969). -/
theorem isFSigma_of_isDCARecognizable {α : Type} {L : OmegaLang α} (h : IsDCARecognizable L) :
    IsFSigma L := by
  have hcompl : IsDBWRecognizable Lᶜ := by
    rw [isDBWRecognizable_iff_wagnerClass, ← wagnerClass_compl_iff]
    exact (isDCARecognizable_iff_wagnerClass L).mp h
  obtain ⟨U, hUopen, hUeq⟩ := isGDelta_of_isDBWRecognizable hcompl
  refine ⟨fun n => (U n)ᶜ, fun n => by simpa [IsClosedOmega] using hUopen n, ?_⟩
  have h1 : L = (Lᶜ)ᶜ := (compl_compl L).symm
  rw [h1, hUeq, Set.compl_iInter]

/-! ## Section 3: Kernel-Verified Concrete 2-, 3-, and 4-State Witnesses (`rfl`) -/

/-- Concrete 2-state `DBW` witness (`W_{2, 1}`: infinitely many `true`s) with `d⁺ = 1, d⁻ = 2`. -/
def witness2DBW : WDMA Bool (Fin 2) := (canonWDPA 2 (by omega) 1).toWDMA

/-- Concrete 2-state `DCA` witness (`W_{2, 0}`: finitely many `true`s) with `d⁺ = 2, d⁻ = 1`. -/
def witness2DCA : WDMA Bool (Fin 2) := (canonWDPA 2 (by omega) 0).toWDMA

/-- Concrete 3-state level-3 even witness (`W_{3, 0}`) with `d⁺ = 3, d⁻ = 2`. -/
def witness3Even : WDMA Bool (Fin 3) := (canonWDPA 3 (by omega) 0).toWDMA

/-- Concrete 3-state level-3 odd witness (`W_{3, 1}`) with `d⁺ = 2, d⁻ = 3`. -/
def witness3Odd : WDMA Bool (Fin 3) := (canonWDPA 3 (by omega) 1).toWDMA

/-- Concrete 4-state level-4 even witness (`W_{4, 0}`) with `d⁺ = 4, d⁻ = 3`. -/
def witness4Even : WDMA Bool (Fin 4) := (canonWDPA 4 (by omega) 0).toWDMA

/-- Concrete 4-state diamond witness combining a `DCA` component `{0, 1}` (`{0}` acc, `{0, 1}` rej)
and a `DBW` component `{2, 3}` (`{2}` rej, `{2, 3}` acc), realizing `d⁺ = 2, d⁻ = 2`. -/
def witness4Diamond : WDMA Bool (Fin 4) where
  start := 0
  step := fun q a =>
    match q.val, a with
    | 0, false => 0
    | 0, true => 1
    | 1, false => 0
    | 1, true => 2
    | 2, false => 2
    | 2, true => 3
    | 3, false => 2
    | _, _ => 3
  accept := fun S => decide (S = {0} ∨ S = {2, 3})

/-- Kernel-verified exact chain indices and `DBW`/`DCA` decisions for the 2-state `DBW` witness. -/
theorem witness2DBW_exact :
    computePosChainIdx witness2DBW = 1 ∧
    computeNegChainIdx witness2DBW = 2 ∧
    decideDBWRecognizable witness2DBW = true ∧
    decideDCARecognizable witness2DBW = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Kernel-verified exact chain indices and `DBW`/`DCA` decisions for the 2-state `DCA` witness. -/
theorem witness2DCA_exact :
    computePosChainIdx witness2DCA = 2 ∧
    computeNegChainIdx witness2DCA = 1 ∧
    decideDCARecognizable witness2DCA = true ∧
    decideDBWRecognizable witness2DCA = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Kernel-verified exact chain indices for the 3-state level-3 even and odd witnesses. -/
theorem witness3_exact :
    computePosChainIdx witness3Even = 3 ∧
    computeNegChainIdx witness3Even = 2 ∧
    decideWagnerIndex witness3Even 3 0 = true ∧
    decideWagnerIndex witness3Even 3 1 = false ∧
    computePosChainIdx witness3Odd = 2 ∧
    computeNegChainIdx witness3Odd = 3 ∧
    decideWagnerIndex witness3Odd 3 1 = true ∧
    decideWagnerIndex witness3Odd 3 0 = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Kernel-verified exact chain indices for the 4-state level-4 witness and the 4-state diamond
witness (`d⁺ = 2, d⁻ = 2`, sitting in `C_3^0 ∩ C_3^1 \ (C_2^0 ∪ C_2^1)`). -/
theorem witness4_exact :
    computePosChainIdx witness4Even = 4 ∧
    computeNegChainIdx witness4Even = 3 ∧
    decideWagnerIndex witness4Even 4 0 = true ∧
    decideWagnerIndex witness4Even 4 1 = false ∧
    computePosChainIdx witness4Diamond = 2 ∧
    computeNegChainIdx witness4Diamond = 2 ∧
    decideDBWRecognizable witness4Diamond = false ∧
    decideDCARecognizable witness4Diamond = false ∧
    decideWagnerIndex witness4Diamond 3 0 = true ∧
    decideWagnerIndex witness4Diamond 3 1 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Semantic consequence for `witness4Diamond`: it lies strictly inside `C_3^0 ∩ C_3^1` and is
neither `DBW`-recognizable nor `DCA`-recognizable. -/
theorem witness4Diamond_semantics :
    witness4Diamond.lang ∈ WagnerClass Bool 3 0 ∩ WagnerClass Bool 3 1 ∧
    ¬ IsDBWRecognizable witness4Diamond.lang ∧
    ¬ IsDCARecognizable witness4Diamond.lang := by
  refine ⟨⟨((decideWagnerIndex_iff witness4Diamond 3 0).mp witness4_exact.2.2.2.2.2.2.2.2.1).2,
      ((decideWagnerIndex_iff witness4Diamond 3 1).mp witness4_exact.2.2.2.2.2.2.2.2.2).2⟩, ?_, ?_⟩
  · intro h
    have ht := (decideDBWRecognizable_iff witness4Diamond).mpr h
    rw [witness4_exact.2.2.2.2.2.2.1] at ht
    exact Bool.false_ne_true ht
  · intro h
    have ht := (decideDCARecognizable_iff witness4Diamond).mpr h
    rw [witness4_exact.2.2.2.2.2.2.2.1] at ht
    exact Bool.false_ne_true ht

end PNP.Wagner79CompleteHierarchyTheorem
