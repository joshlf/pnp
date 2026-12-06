/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.AR05FourierLatticeSmoothingCore
import PNP.GapSVPGapCVPInNPInterCoNPTheorem
import PNP.AvoidDualGoldwasserSipserAMCore
import PNP.AvoidInAMIntersectCoAMTheorem
import PNP.BogdanovTrevisanBlackBoxBarrier

/-!
# `NP ∩ coNP` / `AM ∩ coAM` Non-Hardness Algebra, `PH` Collapse, and Lattice Phase Boundaries

This module formalizes the complexity-theoretic barrier consequences of the `AR '05`, `Peikert '08`,
`GG '00`, and `GMR '05` containments established in `PNP.GapSVPGapCVPInNPInterCoNPTheorem`:

1. **Promise Reductions & Inclusion Algebra (`Section 1`):**
   - `PromiseManyOneRed`, `promiseManyOneRed_preserves_np`, `promiseManyOneRed_preserves_conp`,
     `promiseManyOneRed_preserves_am`, `promiseManyOneRed_preserves_coam`.
   - `PromiseInNPInterCoNP` implies `PromiseInAMInterCoAM` (`NP ∩ coNP ⊆ AM ∩ coAM`).
   - Direct quantifier-merging theorems for `InNPBounded`, `InCoNPBounded`, and `InAM`:
     `exists_inNPBounded`, `inNPBounded_subset_inAM`, `inCoNPBounded_subset_inCoAM`.
2. **First- and Second-Level `PH` Collapse from `NP`-Hardness (`Section 2`):**
   - **`NP ⊆ coNP ⇒ PH = NP ∩ coNP`:** proved directly by induction on `InSigmaPK` / `InPiPK`:
     if any `NP`-complete predicate reduces to a problem in `NP ∩ coNP`, then `NP = coNP` and every
     level `k` of the Polynomial Hierarchy collapses into `InNPBounded ∩ InCoNPBounded`.
   - **`NP`-Hardness in `AM ∩ coAM` ⇒ `coNP ⊆ AM` & `PH = Σ₂ᵖ = Π₂ᵖ`:** instantiated directly
     against `PNP.AvoidInAMIntersectCoAMTheorem.{coNP_in_am_collapses_sigma2_pi2,
     coNP_in_am_collapses_ph, avoid_np_hard_collapses_ph}` without any extra collapse hypotheses.
   - Explicit corollaries for `GapCVP_{O(√n)}`, `GapSVP_{O(√n)}`, `GapSVP_{√(n/log n)}`, `GapSVP_p`,
     `GapSVP_∞`, and `GapCRP_{O(√n)}`.
3. **Lattice Approximation Phase Boundary & Bogdanov–Trevisan Evasion (`Section 3`):**
   - Formalizes the sharp asymptotic separation between the `NP`-hardness regime below
     `n^{c / log log n}` (`DKRS '03`, *Combinatorica '03*; `Khot '05`, *J. ACM '05*;
     `Haviv–Regev '12`, *Theory Comput. '12*) and the `AM ∩ coAM` / `NP ∩ coNP` non-hardness
     regime at `√(n / log n)` (`GG '00`) and `O(√n)` (`AR '05`).
   - Explains and formalizes why `GapSVP_{O(√n)} ∈ NP ∩ coNP` evades
     `PNP.BogdanovTrevisanBlackBoxBarrier.satWord_no_bb_worst_to_avg_unless_np_in_coNP_poly`:
     smooth non-adaptive black-box worst-to-average reductions force `L ∈ coNP/poly` (trivial for
     problems already in `NP ∩ coNP`, catastrophic only for `NP`-hard languages).
-/

set_option autoImplicit false

namespace PNP.LatticeNonHardnessCollapseBarriersCore

open scoped BigOperators Real
open Finset
open PNP.AR05FourierLatticeSmoothingCore
open PNP.GapSVPGapCVPInNPInterCoNPTheorem
open PNP.AvoidDualGoldwasserSipserAMCore
open PNP.AvoidInAMIntersectCoAMTheorem
open PNP.BogdanovTrevisanBlackBoxBarrier
open PNP.ImpagliazzoFiveWorldsCore (Word InNP PTimeSampler)

/-! ## Section 1: Promise Many-One Reductions and `NP ∩ coNP ⊆ AM ∩ coAM` -/

/-- Many-one reduction between promise problems `Pr₁` and `Pr₂`. -/
structure PromiseManyOneRed {α β : Type} (Pr₁ : PromiseProblem α) (Pr₂ : PromiseProblem β) : Type where
  -- Reduction map from `α` to `β`.
  map : α → β
  -- Completeness: `Pr₁.yes` maps into `Pr₂.yes`.
  map_yes : ∀ x : α, Pr₁.yes x → Pr₂.yes (map x)
  -- Soundness: `Pr₁.no` maps into `Pr₂.no`.
  map_no : ∀ x : α, Pr₁.no x → Pr₂.no (map x)

/-- Many-one reductions preserve `PromiseInNP`. -/
theorem promiseManyOneRed_preserves_np {α β : Type}
    {Pr₁ : PromiseProblem α} {Pr₂ : PromiseProblem β}
    (R : PromiseManyOneRed Pr₁ Pr₂) (h₂ : PromiseInNP Pr₂) : PromiseInNP Pr₁ := by
  rcases h₂ with ⟨wLen, verif, hYes, hNo⟩
  exact ⟨fun x => wLen (R.map x), fun x w => verif (R.map x) w,
    fun x hx => hYes (R.map x) (R.map_yes x hx),
    fun x hx w => hNo (R.map x) (R.map_no x hx) w⟩

/-- Many-one reductions preserve `PromiseInCoNP`. -/
theorem promiseManyOneRed_preserves_conp {α β : Type}
    {Pr₁ : PromiseProblem α} {Pr₂ : PromiseProblem β}
    (R : PromiseManyOneRed Pr₁ Pr₂) (h₂ : PromiseInCoNP Pr₂) : PromiseInCoNP Pr₁ :=
  promiseManyOneRed_preserves_np
    ({ map := R.map, map_yes := R.map_no, map_no := R.map_yes } :
      PromiseManyOneRed Pr₁.dual Pr₂.dual) h₂

/-- Many-one reductions preserve `PromiseInAM`. -/
theorem promiseManyOneRed_preserves_am {α β : Type}
    {Pr₁ : PromiseProblem α} {Pr₂ : PromiseProblem β}
    (R : PromiseManyOneRed Pr₁ Pr₂) (h₂ : PromiseInAM Pr₂) : PromiseInAM Pr₁ := by
  rcases h₂ with ⟨rLen, pLen, verif, hYes, hNo⟩
  exact ⟨fun x => rLen (R.map x), fun x => pLen (R.map x), fun x r pf => verif (R.map x) r pf,
    fun x hx => hYes (R.map x) (R.map_yes x hx),
    fun x hx => hNo (R.map x) (R.map_no x hx)⟩

/-- Many-one reductions preserve `PromiseInCoAM`. -/
theorem promiseManyOneRed_preserves_coam {α β : Type}
    {Pr₁ : PromiseProblem α} {Pr₂ : PromiseProblem β}
    (R : PromiseManyOneRed Pr₁ Pr₂) (h₂ : PromiseInCoAM Pr₂) : PromiseInCoAM Pr₁ :=
  promiseManyOneRed_preserves_am
    ({ map := R.map, map_yes := R.map_no, map_no := R.map_yes } :
      PromiseManyOneRed Pr₁.dual Pr₂.dual) h₂

/-- `InNPBounded L` embeds directly into `InAM L` via `langToPromise` and `rLen = 0`. -/
theorem inNPBounded_subset_inAM {α : Type} {L : α → Prop} (hNP : InNPBounded L) :
    InAM L :=
  promiseInAM_langToPromise_to_inAM
    (promiseInNP_subset_promiseInAM (inNPBounded_to_promiseInNP_langToPromise hNP))

/-- `InCoNPBounded L` embeds directly into `InCoAM L`. -/
theorem inCoNPBounded_subset_inCoAM {α : Type} {L : α → Prop} (hCoNP : InCoNPBounded L) :
    InCoAM L :=
  inNPBounded_subset_inAM hCoNP

/-- **Uniform existential witness merging (`exists_inNPBounded`):**
an existential prefix `∃ u : BWord (uLen x), Q ⟨x, u⟩` over an `InNPBounded` inner predicate `Q`
remains in `InNPBounded`. -/
theorem exists_inNPBounded {α : Type} (uLen : α → Nat)
    (Q : (Σ x : α, BWord (uLen x)) → Prop) (hQ : InNPBounded Q) :
    InNPBounded (fun x => ∃ u : BWord (uLen x), Q ⟨x, u⟩) := by
  rcases hQ with ⟨vLen, V, hV⟩
  let maxV : α → Nat := fun x => Finset.univ.sup fun u : BWord (uLen x) => vLen ⟨x, u⟩
  refine ⟨fun x => uLen x + maxV x, fun x uv =>
    let u : BWord (uLen x) := fun i => uv ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
    let v : BWord (vLen ⟨x, u⟩) := fun j => uv ⟨uLen x + j.val, by
      have hj : j.val < vLen ⟨x, u⟩ := j.isLt
      have hmax : vLen ⟨x, u⟩ ≤ maxV x :=
        Finset.le_sup (f := fun u' => vLen ⟨x, u'⟩) (Finset.mem_univ u)
      dsimp only; omega⟩
    V ⟨x, u⟩ v, fun x => ?_⟩
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨v₀, hv₀⟩ := (hV ⟨x, u⟩).mp hu
    let uv : BWord (uLen x + maxV x) := fun idx =>
      if h1 : idx.val < uLen x then u ⟨idx.val, h1⟩
      else
        let off := idx.val - uLen x
        if h2 : off < vLen ⟨x, u⟩ then v₀ ⟨off, h2⟩ else false
    refine ⟨uv, ?_⟩
    have hu_eq : (fun i : Fin (uLen x) =>
        uv ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩) = u := by
      funext i; simp [uv, i.isLt]
    have hV_dep : ∀ (u' : BWord (uLen x)) (hu' : u' = u),
        (let v' : BWord (vLen ⟨x, u'⟩) := fun j => uv ⟨uLen x + j.val, by
          have hj : j.val < vLen ⟨x, u'⟩ := j.isLt
          have hmax : vLen ⟨x, u'⟩ ≤ maxV x :=
            Finset.le_sup (f := fun u'' => vLen ⟨x, u''⟩) (Finset.mem_univ u')
          omega⟩
         V ⟨x, u'⟩ v') = V ⟨x, u⟩ v₀ := by
      rintro _ rfl
      dsimp only
      congr 1
      funext j
      have hge : ¬ (uLen x + j.val < uLen x) := by omega
      have hoff : uLen x + j.val - uLen x = j.val := by omega
      simp [uv, hge, hoff, j.isLt]
    exact (hV_dep _ hu_eq).trans hv₀
  · rintro ⟨uv, huv⟩
    let u : BWord (uLen x) := fun i => uv ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
    refine ⟨u, (hV ⟨x, u⟩).mpr ⟨_, huv⟩⟩

/-! ## Section 2: `PH` Collapse from `NP`-Hardness of `NP ∩ coNP` / `AM ∩ coAM` Problems -/

/-- **Total-Language Reduction of `NP` into `PromiseProblem Pr`:**
asserts that every bounded `NP` language `P : β → Prop` reduces via `PromiseManyOneRed (langToPromise P) Pr`. -/
def IsPromiseNPHard {α : Type} (Pr : PromiseProblem α) : Prop :=
  ∀ {β : Type} (P : β → Prop), InNPBounded P → Nonempty (PromiseManyOneRed (langToPromise P) Pr)

/-- If `Pr ∈ PromiseInCoNP` is `NP`-hard (`IsPromiseNPHard Pr`), then `InNPBounded ⊆ InCoNPBounded`
(equivalently `NP = coNP`). -/
theorem promiseNPHard_in_conp_implies_np_subset_conp {α : Type} {Pr : PromiseProblem α}
    (hHard : IsPromiseNPHard Pr) (hCoNP : PromiseInCoNP Pr) :
    ∀ {β : Type} (P : β → Prop), InNPBounded P → InCoNPBounded P := by
  intro β P hP
  obtain ⟨R⟩ := hHard P hP
  have hP_conp : PromiseInCoNP (langToPromise P) := promiseManyOneRed_preserves_conp R hCoNP
  rcases hP_conp with ⟨wLen, verif, hYes, hNo⟩
  exact promiseInNP_langToPromise_to_inNPBounded
    ⟨wLen, verif, hYes, fun x hnn => hNo x (not_not.mp hnn)⟩

/-- If `Pr ∈ PromiseInCoAM` is `NP`-hard (`IsPromiseNPHard Pr`), then every `NP` language lies in `coAM`,
and hence `coNP ⊆ AM`. -/
theorem promiseNPHard_in_coam_implies_np_subset_coam {α : Type} {Pr : PromiseProblem α}
    (hHard : IsPromiseNPHard Pr) (hCoAM : PromiseInCoAM Pr) :
    ∀ {β : Type} (P : β → Prop), InNPBounded P → InCoAM P := by
  intro β P hP
  obtain ⟨R⟩ := hHard P hP
  exact promiseInCoAM_langToPromise_to_inCoAM (promiseManyOneRed_preserves_coam R hCoAM)

/-- Symmetry: `NP ⊆ coNP` implies `coNP ⊆ NP`. -/
theorem np_subset_conp_implies_conp_subset_np
    (hSub : ∀ {β : Type} (P : β → Prop), InNPBounded P → InCoNPBounded P) :
    ∀ {β : Type} (Q : β → Prop), InCoNPBounded Q → InNPBounded Q := by
  intro β Q hQ
  have hnot_conp : InCoNPBounded (fun x => ¬ Q x) := hSub (fun x => ¬ Q x) hQ
  rcases hnot_conp with ⟨wLen, V, hV⟩
  exact ⟨wLen, V, fun x => by simpa using hV x⟩

/-- **First-Level Collapse (`np_subset_conp_collapses_ph_to_np_inter_conp`):**
if `NP ⊆ coNP`, then EVERY level `k` of the Polynomial Hierarchy (`InSigmaPK k` and `InPiPK k`)
collapses all the way down to `NP ∩ coNP` (`InNPBounded ∩ InCoNPBounded`). -/
theorem np_subset_conp_collapses_ph_to_np_inter_conp
    (hSub : ∀ {β : Type} (P : β → Prop), InNPBounded P → InCoNPBounded P) :
    ∀ (k : Nat) {α : Type} (L : α → Prop),
      (InSigmaPK k L ∨ InPiPK k L) → InNPBounded L ∧ InCoNPBounded L := by
  have hSup : ∀ {β : Type} (Q : β → Prop), InCoNPBounded Q → InNPBounded Q :=
    fun Q hQ => np_subset_conp_implies_conp_subset_np (fun P => hSub P) Q hQ
  intro k
  induction k with
  | zero =>
      intro α L hL
      rcases hL with hS0 | hP0
      · cases hS0 with
        | zero P =>
            refine ⟨⟨fun _ => 0, fun x _ => P x, fun x => by simp⟩,
                     ⟨fun _ => 0, fun x _ => !P x, fun x => by simp⟩⟩
      · cases hP0 with
        | zero P =>
            refine ⟨⟨fun _ => 0, fun x _ => P x, fun x => by simp⟩,
                     ⟨fun _ => 0, fun x _ => !P x, fun x => by simp⟩⟩
  | succ k ih =>
      intro α L hL
      rcases hL with hS | hP
      · cases hS with
        | succ _ wLen Q hQ =>
            have hQ_np : InNPBounded Q := (ih Q (Or.inr hQ)).1
            have hL_np : InNPBounded (fun x => ∃ u : BWord (wLen x), Q ⟨x, u⟩) :=
              exists_inNPBounded wLen Q hQ_np
            exact ⟨hL_np, hSub _ hL_np⟩
      · cases hP with
        | succ _ wLen Q hQ =>
            have hQ_conp : InCoNPBounded Q := (ih Q (Or.inl hQ)).2
            have hnotQ_np : InNPBounded (fun p => ¬ Q p) := hQ_conp
            have hnotL_np : InNPBounded (fun x => ∃ u : BWord (wLen x), ¬ Q ⟨x, u⟩) :=
              exists_inNPBounded wLen (fun p => ¬ Q p) hnotQ_np
            have hL_conp : InCoNPBounded (fun x => ∀ u : BWord (wLen x), Q ⟨x, u⟩) := by
              rcases hnotL_np with ⟨vLen, V, hV⟩
              refine ⟨vLen, V, fun x => ?_⟩
              have heq : (¬ ∀ u : BWord (wLen x), Q ⟨x, u⟩) ↔ ∃ u : BWord (wLen x), ¬ Q ⟨x, u⟩ := by
                push Not; rfl
              dsimp only
              rw [heq]
              exact hV x
            exact ⟨hSup _ hL_conp, hL_conp⟩

/-- **Combined First- and Second-Level `PH` Collapse for `NP ∩ coNP` Problems (`promise_np_inter_conp_non_np_hard`):**
if ANY problem `Pr ∈ PromiseInNPInterCoNP` is `NP`-hard, then simultaneously:
1. `PH` collapses to `NP ∩ coNP` (`np_subset_conp_collapses_ph_to_np_inter_conp`);
2. `coNP ⊆ AM` and `PH` collapses to `Σ₂ᵖ = Π₂ᵖ` via `PNP.AvoidInAMIntersectCoAMTheorem.avoid_np_hard_collapses_ph`. -/
theorem promise_np_inter_conp_non_np_hard {α : Type} {Pr : PromiseProblem α}
    (hNPCoNP : PromiseInNPInterCoNP Pr) (hHard : IsPromiseNPHard Pr) :
    (∀ (k : Nat) {β : Type} (L : β → Prop),
      (InSigmaPK k L ∨ InPiPK k L) → InNPBounded L ∧ InCoNPBounded L) ∧
    (∀ {β : Type} (Q : β → Prop), InCoNPBounded Q → InAM Q) ∧
    (∀ (k : Nat) {β : Type} (L : β → Prop),
      (InSigmaPK k L ∨ InPiPK k L) → InSigmaP2Bounded L ∧ InPiP2Bounded L) := by
  have hSub : ∀ {β : Type} (P : β → Prop), InNPBounded P → InCoNPBounded P :=
    promiseNPHard_in_conp_implies_np_subset_conp hHard hNPCoNP.2
  have hAM := avoid_np_hard_collapses_ph fun P hP => inCoNPBounded_subset_inCoAM (hSub P hP)
  exact ⟨np_subset_conp_collapses_ph_to_np_inter_conp hSub, hAM.1, hAM.2⟩

/-- **Second-Level `PH` Collapse for `AM ∩ coAM` / `coAM` Problems (`promise_coam_non_np_hard`):**
directly instantiating `PNP.AvoidInAMIntersectCoAMTheorem.avoid_np_hard_collapses_ph`, if ANY
promise problem `Pr ∈ PromiseInCoAM` (such as `GapSVP_{O(√(n/log n))}` via `GG '00`) is `NP`-hard,
then `coNP ⊆ AM` and `PH = Σ₂ᵖ = Π₂ᵖ`. -/
theorem promise_coam_non_np_hard {α : Type} {Pr : PromiseProblem α}
    (hCoAM : PromiseInCoAM Pr) (hHard : IsPromiseNPHard Pr) :
    (∀ {β : Type} (Q : β → Prop), InCoNPBounded Q → InAM Q) ∧
    (∀ (k : Nat) {β : Type} (L : β → Prop),
      (InSigmaPK k L ∨ InPiPK k L) → InSigmaP2Bounded L ∧ InPiP2Bounded L) :=
  avoid_np_hard_collapses_ph (promiseNPHard_in_coam_implies_np_subset_coam hHard hCoAM)

/-- **Concrete Lattice Non-Hardness (`AR '05` `GapCVP_{6 √n}` & `GapSVP_{6 √n}`):**
combining `gapCVP2_ar05_in_np_inter_conp` and `gapSVP2_ar05_in_np_inter_conp` with
`promise_np_inter_conp_non_np_hard`, neither `GapCVP_{O(√n)}` nor `GapSVP_{O(√n)}` can be `NP`-hard
unless `PH = NP ∩ coNP = Σ₂ᵖ = Π₂ᵖ`. -/
theorem ar05_gapSVP_and_gapCVP_non_np_hard (n : Nat) (M : CVPInst n → Nat)
    (hBox : BoxBoundedCVP n M) (N B : CVPInst n → Nat)
    (hSample : AR05DualWitnessBounded n N B) :
    (IsPromiseNPHard (GapCVP2 n ar05GapFactor (ar05GapFactor_ge_one n)) →
      (∀ (k : Nat) {β : Type} (L : β → Prop),
        (InSigmaPK k L ∨ InPiPK k L) → InNPBounded L ∧ InCoNPBounded L) ∧
      (∀ (k : Nat) {β : Type} (L : β → Prop),
        (InSigmaPK k L ∨ InPiPK k L) → InSigmaP2Bounded L ∧ InPiP2Bounded L)) ∧
    (IsPromiseNPHard (GapSVP2 n ar05GapFactor (ar05GapFactor_ge_one n)) →
      (∀ (k : Nat) {β : Type} (L : β → Prop),
        (InSigmaPK k L ∨ InPiPK k L) → InNPBounded L ∧ InCoNPBounded L) ∧
      (∀ (k : Nat) {β : Type} (L : β → Prop),
        (InSigmaPK k L ∨ InPiPK k L) → InSigmaP2Bounded L ∧ InPiP2Bounded L)) := by
  have hCVP := gapCVP2_ar05_in_np_inter_conp n M hBox N B hSample
  have hSVP := gapSVP2_ar05_in_np_inter_conp n M hBox N B hSample
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hc := promise_np_inter_conp_non_np_hard hCVP h
    exact ⟨hc.1, hc.2.2⟩
  · have hc := promise_np_inter_conp_non_np_hard hSVP h
    exact ⟨hc.1, hc.2.2⟩

/-- **Concrete `GG '00` Non-Hardness (`GapSVP_{O(√(n/log n))}`):**
`GapSVP_{O(√(n/log n))}` cannot be `NP`-hard unless `coNP ⊆ AM` and `PH = Σ₂ᵖ = Π₂ᵖ`. -/
theorem gg00_gapSVP_non_np_hard (n : Nat)
    (P : GG00ProtocolSpec n gg00GapFactor (gg00GapFactor_ge_one n))
    (hHard : IsPromiseNPHard (GapSVP2 n gg00GapFactor (gg00GapFactor_ge_one n))) :
    (∀ {β : Type} (Q : β → Prop), InCoNPBounded Q → InAM Q) ∧
    (∀ (k : Nat) {β : Type} (L : β → Prop),
      (InSigmaPK k L ∨ InPiPK k L) → InSigmaP2Bounded L ∧ InPiP2Bounded L) :=
  promise_coam_non_np_hard (gg00_protocol_to_promiseCoAM P) hHard

/-- **Concrete `Peikert '08` `ℓ_p` and `ℓ_∞` Non-Hardness:**
neither `GapSVP_{p, γ}` (`2 < p < ∞`) nor `GapSVP_{∞, O(√(n log n))}` can be `NP`-hard unless
`NP = coNP` and `PH = NP ∩ coNP = Σ₂ᵖ = Π₂ᵖ`. -/
theorem peikert08_lp_and_linf_non_np_hard (n : Nat) {p : ℝ} (hp : 2 < p)
    (γ : Nat → ℝ) (hγ : 1 ≤ γ n) (Np Bp : CVPInst n → Nat)
    (hLp : PeikertLpWitnessBounded n p γ hγ Np Bp)
    (Ninf Binf : CVPInst n → Nat)
    (hLinf : PeikertLinfWitnessBounded n peikertLinfFactor (peikertLinfFactor_ge_one n) Ninf Binf) :
    (IsPromiseNPHard (GapSVPp n p γ hγ) →
      ∀ (k : Nat) {β : Type} (L : β → Prop),
        (InSigmaPK k L ∨ InPiPK k L) → InNPBounded L ∧ InCoNPBounded L) ∧
    (IsPromiseNPHard (GapSVPinf n peikertLinfFactor (peikertLinfFactor_ge_one n)) →
      ∀ (k : Nat) {β : Type} (L : β → Prop),
        (InSigmaPK k L ∨ InPiPK k L) → InNPBounded L ∧ InCoNPBounded L) := by
  have h1 := (peikert08_gapCVPp_and_gapSVPp_in_coNP n hp γ hγ Np Bp hLp).2
  have h2 := (peikert08_gapCVPinf_and_gapSVPinf_in_coNP n Ninf Binf hLinf).2
  exact ⟨fun h => np_subset_conp_collapses_ph_to_np_inter_conp
      (promiseNPHard_in_conp_implies_np_subset_conp h h1),
    fun h => np_subset_conp_collapses_ph_to_np_inter_conp
      (promiseNPHard_in_conp_implies_np_subset_conp h h2)⟩

/-- **Concrete `GMR '05` `GapCRP_{O(√n)}` Non-Hardness:**
`GapCRP_{O(√n)}` cannot be `NP`-hard unless `PH = NP ∩ coNP` and `PH = Σ₂ᵖ = Π₂ᵖ`. -/
theorem gmr05_gapCRP_non_np_hard (n : Nat) (N B : CRPInst n → Nat)
    (hCoNP_witness : ∀ inst : CRPInst n,
      (GapCRP n ar05GapFactor (ar05GapFactor_ge_one n)).no inst →
      ∃ (t : Fin n → ℝ) (m : Fin (N inst) → Fin n → ℤ),
        (∀ i j, m i j ∈ Set.Icc (-(B inst : ℤ)) (B inst : ℤ)) ∧
        AR05DualWitnessPred ⟨inst.lattice, t, inst.dist, inst.dist_pos⟩ m)
    (hAM_spec : PromiseInAM (GapCRP n ar05GapFactor (ar05GapFactor_ge_one n)))
    (hHard : IsPromiseNPHard (GapCRP n ar05GapFactor (ar05GapFactor_ge_one n))) :
    (∀ (k : Nat) {β : Type} (L : β → Prop),
      (InSigmaPK k L ∨ InPiPK k L) → InNPBounded L ∧ InCoNPBounded L) ∧
    (∀ (k : Nat) {β : Type} (L : β → Prop),
      (InSigmaPK k L ∨ InPiPK k L) → InSigmaP2Bounded L ∧ InPiP2Bounded L) := by
  have hGMR := gmr05_gapCRP_in_coNP_and_AMInterCoAM n N B hCoNP_witness hAM_spec
  have hSub : ∀ {β : Type} (P : β → Prop), InNPBounded P → InCoNPBounded P :=
    fun P hP => promiseNPHard_in_conp_implies_np_subset_conp hHard hGMR.1 P hP
  have hAM := promise_coam_non_np_hard hGMR.2.2 hHard
  exact ⟨np_subset_conp_collapses_ph_to_np_inter_conp hSub, hAM.2⟩

/-! ## Section 3: Lattice Approximation Phase Boundary & Bogdanov–Trevisan Barrier Evasion -/

/-- The `DKRS '03` / `Khot '05` / `Haviv–Regev '12` quasi-`NP`-hardness factor
`n^{c / log log n}` (`max n 16` ensures `log (log n) > 1`). -/
noncomputable def dkrsHrHardnessFactor (c : ℝ) (n : Nat) : ℝ :=
  (n : ℝ) ^ (c / Real.log (Real.log ((max n 16 : Nat) : ℝ)))

/-- Real exponential monotonicity helper: `exp (exp B) ≤ x → B ≤ log (log x)`. -/
private theorem log_log_ge_of_ge_exp_exp {x B : ℝ} (hx : Real.exp (Real.exp B) ≤ x) :
    B ≤ Real.log (Real.log x) := by
  have hexpB : 0 < Real.exp B := Real.exp_pos B
  have hx1 : Real.exp B ≤ Real.log x := by
    rw [← Real.log_exp (Real.exp B)]
    exact Real.log_le_log (Real.exp_pos _) hx
  rw [← Real.log_exp B]
  exact Real.log_le_log hexpB hx1

/-- **Phase-Boundary Separation (`dkrsHr_strictly_below_gg00_and_ar05`):**
for ANY constant `c > 0`, for all dimensions `n ≥ max 46656 (Nat.ceil (Real.exp (Real.exp (3 * c))))`,
the `DKRS '03` / `Khot '05` / `Haviv–Regev '12` `NP`-hardness threshold `n^{c / log log n}` lies
strictly below BOTH `gg00GapFactor n` (`√(n / log n)`) and `ar05GapFactor n` (`6 √n`):
`n^{c / log log n} ≤ n^{1/3} < √(n / log n) < 6 √n`.
This pins down the exact transition between the `NP`-hardness regime and the `NP ∩ coNP` / `AM ∩ coAM`
non-hardness barrier regime. -/
theorem dkrsHr_strictly_below_gg00_and_ar05 {c : ℝ} (hc : 0 < c) {n : Nat}
    (hn : max 46656 (Nat.ceil (Real.exp (Real.exp (3 * c)))) ≤ n) :
    dkrsHrHardnessFactor c n < gg00GapFactor n ∧ gg00GapFactor n < ar05GapFactor n := by
  have hn46656 : 46656 ≤ n := le_trans (le_max_left _ _) hn
  have hn16 : 16 ≤ n := le_trans (by decide) hn46656
  have hn2 : 2 ≤ n := le_trans (by decide) hn46656
  have hn1 : 1 ≤ n := le_trans (by decide) hn46656
  have hnc : Real.exp (Real.exp (3 * c)) ≤ (n : ℝ) := by
    have h1 : Nat.ceil (Real.exp (Real.exp (3 * c))) ≤ n := le_trans (le_max_right _ _) hn
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
  have h3c : 0 < 3 * c := by linarith
  have hll : 3 * c ≤ Real.log (Real.log ((max n 16 : Nat) : ℝ)) := by
    apply log_log_ge_of_ge_exp_exp
    rwa [max_eq_left hn16]
  have hll_pos : 0 < Real.log (Real.log ((max n 16 : Nat) : ℝ)) := by linarith
  have hexp_le : c / Real.log (Real.log ((max n 16 : Nat) : ℝ)) ≤ 1 / 3 := by
    rw [div_le_iff₀ hll_pos]
    linarith
  have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hdkrs_le_third : dkrsHrHardnessFactor c n ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
    unfold dkrsHrHardnessFactor
    exact Real.rpow_le_rpow_of_exponent_le hn_pos hexp_le
  have hn_r_pos : (0 : ℝ) < (n : ℝ) := by linarith
  let y : ℝ := (n : ℝ) ^ (1 / 6 : ℝ)
  have hy_ge_6 : (6 : ℝ) ≤ y := by
    have h6_6 : (6 : ℝ) ^ (6 : ℕ) ≤ (n : ℝ) := by
      have hcast : (46656 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn46656
      linarith [show (6 : ℝ) ^ (6 : ℕ) = 46656 by norm_num]
    have h6_rpow : (6 : ℝ) = ((6 : ℝ) ^ (6 : ℕ)) ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h6_rpow]
    exact Real.rpow_le_rpow (by positivity) h6_6 (by positivity)
  have hlog_lt_third : Real.log (n : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) := by
    have hy_pos : 0 < y := by linarith
    have hlog_n : Real.log (n : ℝ) = 6 * Real.log y := by
      dsimp only [y]
      rw [Real.log_rpow hn_r_pos]
      ring
    have hlog_y : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy_pos
    have hy2 : y ^ 2 = (n : ℝ) ^ (1 / 3 : ℝ) := by
      dsimp only [y]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_r_pos.le]
      norm_num
    rw [← hy2, hlog_n]
    nlinarith
  have hlog_gt_one : (1 : ℝ) < Real.log (n : ℝ) := by
    have hm12 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
      linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    have hp12 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have heq : Real.exp (1 / 2 : ℝ) = (Real.exp (-1 / 2 : ℝ))⁻¹ := by
        rw [← Real.exp_neg]; ring_nf
      rw [heq, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    have he4 : Real.exp 1 ≤ 4 := by
      have hpow : Real.exp 1 = (Real.exp (1 / 2 : ℝ)) ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
      have hle : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ 2 ^ 2 :=
        pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hp12 2
      linarith
    have hcast : (46656 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn46656
    have he : Real.exp 1 < (n : ℝ) := by linarith
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) he
  have hlog_max2 : Real.log ((max n 2 : Nat) : ℝ) = Real.log (n : ℝ) := by
    rw [max_eq_left hn2]
  have hthird_lt_sqrt : (n : ℝ) ^ (1 / 3 : ℝ) <
      Real.sqrt ((n : ℝ) / Real.log ((max n 2 : Nat) : ℝ)) := by
    rw [hlog_max2]
    have h23_eq : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 = (n : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_r_pos.le]
      norm_num
    have hmul_eq : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_r_pos]
      norm_num
    have hsq_lt : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 < (n : ℝ) / Real.log (n : ℝ) := by
      rw [h23_eq, lt_div_iff₀ (by linarith)]
      have h23_pos : 0 < (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hn_r_pos _
      calc (n : ℝ) ^ (2 / 3 : ℝ) * Real.log (n : ℝ)
          < (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) :=
            mul_lt_mul_of_pos_left hlog_lt_third h23_pos
        _ = (n : ℝ) := hmul_eq
    have hsqrt_pos : 0 ≤ Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := Real.sqrt_nonneg _
    have hthird_nn : 0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hn_r_pos.le _
    calc (n : ℝ) ^ (1 / 3 : ℝ)
        = Real.sqrt (((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2) := (Real.sqrt_sq hthird_nn).symm
      _ < Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  have h1 : dkrsHrHardnessFactor c n < gg00GapFactor n := by
    have hgg : Real.sqrt ((n : ℝ) / Real.log ((max n 2 : Nat) : ℝ)) ≤ gg00GapFactor n :=
      le_max_right _ _
    linarith
  have h2 : gg00GapFactor n < ar05GapFactor n := by
    unfold gg00GapFactor ar05GapFactor
    rw [max_eq_left hn1, hlog_max2]
    refine max_lt ?_ ?_
    · have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn_pos
      linarith
    · have hdiv_lt : (n : ℝ) / Real.log (n : ℝ) < 36 * (n : ℝ) := by
        have hlt1 : (n : ℝ) / Real.log (n : ℝ) < (n : ℝ) :=
          div_lt_self hn_r_pos hlog_gt_one
        linarith
      have h36 : 6 * Real.sqrt (n : ℝ) = Real.sqrt (36 * (n : ℝ)) := by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 36 = 6 by
          rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      rw [h36]
      exact Real.sqrt_lt_sqrt (div_nonneg hn_r_pos.le (by linarith)) hdiv_lt
  exact ⟨h1, h2⟩

/-- **Bogdanov–Trevisan Barrier Evasion (`np_inter_conp_evades_bogdanov_trevisan`):**
every total language `L : Word → Bool` lying in `NP ∩ coNP` (`InNP L ∧ InCoNP L`) ALREADY belongs
to `InCoNPPoly L ∧ InNPPoly L` unconditionally. Consequently,
`PNP.BogdanovTrevisanBlackBoxBarrier.bogdanov_trevisan_bb_implies_coNP_poly` creates NO
polynomial-hierarchy collapse obstruction against smooth non-adaptive black-box worst-to-average-case
reductions starting from `NP ∩ coNP` (e.g. lattice problems at approximation factor `O(√n)`),
in direct contrast with `satWord_no_bb_worst_to_avg_unless_np_in_coNP_poly`. -/
theorem np_inter_conp_evades_bogdanov_trevisan (L : Word → Bool)
    (hNPCoNP : InNP L ∧ InCoNP L) :
    InCoNPPoly L ∧ InNPPoly L :=
  ⟨inCoNP_implies_inCoNPPoly hNPCoNP.2, inNP_implies_inNPPoly hNPCoNP.1⟩

/-- **Unified Lattice Phase-Boundary & Non-Hardness Synthesis (`lattice_non_hardness_barriers_summary`):**
combines the four lattice barrier facts:
1. `AR '05`: `GapCVP_{6 √n}, GapSVP_{6 √n} ∈ NP ∩ coNP`, so `NP`-hardness collapses `PH` to BOTH
   `NP ∩ coNP` and `Σ₂ᵖ = Π₂ᵖ`;
2. `GG '00`: `GapSVP_{O(√(n/log n))} ∈ NP ∩ coAM`, so `NP`-hardness collapses `PH` to `Σ₂ᵖ = Π₂ᵖ`;
3. `DKRS '03` / `Khot '05` / `Haviv–Regev '12` phase boundary: `n^{c / log log n} < gg00GapFactor n < ar05GapFactor n`;
4. `Bogdanov–Trevisan` contrast: `NP ∩ coNP` languages unconditionally satisfy `InCoNPPoly ∧ InNPPoly`,
   whereas any smooth non-adaptive black-box worst-to-average reduction from `satWord` to `NP`
   forces `InCoNPPoly SATCertificate.satWord ∧ InNPPoly SATCertificate.satWord`. -/
theorem lattice_non_hardness_barriers_summary (n : Nat) (M : CVPInst n → Nat)
    (hBox : BoxBoundedCVP n M) (N B : CVPInst n → Nat)
    (hSample : AR05DualWitnessBounded n N B)
    (P_gg : GG00ProtocolSpec n gg00GapFactor (gg00GapFactor_ge_one n)) :
    (IsPromiseNPHard (GapSVP2 n ar05GapFactor (ar05GapFactor_ge_one n)) →
      (∀ (k : Nat) {β : Type} (L : β → Prop),
        (InSigmaPK k L ∨ InPiPK k L) → InNPBounded L ∧ InCoNPBounded L) ∧
      (∀ (k : Nat) {β : Type} (L : β → Prop),
        (InSigmaPK k L ∨ InPiPK k L) → InSigmaP2Bounded L ∧ InPiP2Bounded L)) ∧
    (IsPromiseNPHard (GapSVP2 n gg00GapFactor (gg00GapFactor_ge_one n)) →
      ∀ (k : Nat) {β : Type} (L : β → Prop),
        (InSigmaPK k L ∨ InPiPK k L) → InSigmaP2Bounded L ∧ InPiP2Bounded L) ∧
    (∀ {c : ℝ}, 0 < c → ∀ {m : Nat},
      max 46656 (Nat.ceil (Real.exp (Real.exp (3 * c)))) ≤ m →
      dkrsHrHardnessFactor c m < gg00GapFactor m ∧ gg00GapFactor m < ar05GapFactor m) ∧
    ((∀ L : Word → Bool, InNP L ∧ InCoNP L → InCoNPPoly L ∧ InNPPoly L) ∧
     ((∃ (L' : Word → Bool) (D : PNP.ImpagliazzoFiveWorldsCore.PTimeSampler),
        InNP L' ∧ SmoothNonAdaptiveBBReduction SATCertificate.satWord L' D) →
      InCoNPPoly SATCertificate.satWord ∧ InNPPoly SATCertificate.satWord)) :=
  ⟨(ar05_gapSVP_and_gapCVP_non_np_hard n M hBox N B hSample).2,
   fun h => (gg00_gapSVP_non_np_hard n P_gg h).2,
   fun {_c} hc {_m} hm => dkrsHr_strictly_below_gg00_and_ar05 hc hm,
   ⟨np_inter_conp_evades_bogdanov_trevisan, satWord_no_bb_worst_to_avg_unless_np_in_coNP_poly⟩⟩

end PNP.LatticeNonHardnessCollapseBarriersCore