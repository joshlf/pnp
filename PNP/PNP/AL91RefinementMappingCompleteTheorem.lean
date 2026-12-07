/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AL91StateMachineSpecCore
import PNP.AL91HistoryProphecyVarCore
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Image

/-!
# Abadi–Lamport Completeness & Necessity/Sharpness Counterexamples (1991)

This module proves the main completeness and sharpness theorems of Martín Abadi and Leslie
Lamport, *"The existence of refinement mappings"*, *Theoretical Computer Science*
**82**(2):253–284 (May 1991, `doi:10.1016/0304-3975(91)90224-p`; preliminary LICS 1988),
building on Abadi & Lamport (1988/1991), Lynch & Vaandrager (1995), Lamport (1994 TLA), and
prior theorem-prover formalizations (Merz Isabelle/TLA, Jung et al. Iris prophecy variables).

## Contents

1. **Flagship Theorem 2 — Abadi–Lamport Completeness (`al91_completeness_theorem`,
   `al91_completeness_exists`, `al91_completeness_external_liveness`):**
   - If `S₁` is machine-closed, `S₂` satisfies finite invisible nondeterminism (`HasFIN`),
     `S₂` is internally continuous (`InternallyContinuous`, automatically discharged when
     `S₂.L` depends only on the external trace), `S₂` is stuttering-closed, and
     `Implements S₁ S₂`, then extending `S₁` by `canonicalHistory S₁` and `canonicalProphecy`
     yields an observably equivalent specification `S₁^{H,P}` admitting an explicit refinement
     mapping `canonicalRefMap` into `S₂`.
2. **Flagship Theorem 3(a) — History Necessity (`clock_no_direct_refMap`,
   `clock_history_refMap`):**
   - Concrete 2-state alternator `clockImpl` implementing a 3-reachable-state clock `clockSpec`
     with identical external behaviors `BehE`, where NO direct refinement mapping exists, yet
     adding a 1-bit history variable yields an explicit `RefMap`.
3. **Flagship Theorem 3(b) — Prophecy Necessity (`choice_no_history_only_refMap`,
   `choice_prophecy_refMap`):**
   - Concrete late-choice vs. early-choice specifications (`lateChoiceSpec`, `earlyChoiceSpec`)
     with identical external behaviors `BehE`, where NO refinement mapping exists even after
     adding ANY arbitrary history variable `HV`, yet adding a 1-bit prophecy variable yields an
     explicit `RefMap`.
4. **Flagship Theorem 3(c) — `FIN` Sharpness (`natCounter_unbounded_no_infinite_run`,
   `fin_necessity_no_refMap`):**
   - (c1) Dropping the finite-branching requirement in `ProphecyVar` breaks Kőnig's lemma and
     trace preservation: a candidate unbounded prophecy predicate satisfies non-emptiness and
     backward step totality at every finite horizon yet admits no infinite run.
   - (c2) Dropping `HasFIN` on `S₂` breaks completeness itself: `lateStopSpec` implements
     `earlyBoundSpec` (machine-closed, internally continuous, stuttering-closed, non-`FIN`),
     yet NO refinement mapping exists even after adding ANY history variable `HV` AND ANY
     finite-branching prophecy variable `PV`.
   - Concrete `rfl`/`decide` executable witnesses for the counterexample transitions.
-/

namespace PNP.AL91RefinementMappingCompleteTheorem

open Set
open PNP.AL91StateMachineSpecCore
open PNP.AL91StateMachineSpecCore.Spec
open PNP.AL91HistoryProphecyVarCore

/-! ## Section 1: Flagship Theorem 2 — Abadi–Lamport Completeness -/

/-- State-level canonical refinement mapping extracting the last abstract internal state from
the non-empty canonical prophecy list `ps`. -/
def canonicalRefMap {E I₁ I₂ : Type}
    (s : E × ((I₁ × List (E × I₁)) × { l : List I₂ // l ≠ [] })) : I₂ :=
  s.2.2.1.getLast s.2.2.2

/-- Behavior-level prefix invariant for the canonical history + prophecy extension `S₁^{H,P}`:
letting `r n := (h n).length - 1`, `r` starts at `0`, advances by `0` or `1`, and at every
step `n` the recorded pairs `((h n)[r k].1, (ps n)[r k])` agree with `mapBeh canonicalRefMap σ k`
for all `k ≤ n`. -/
theorem canonicalHP_beh_prefix_inv {E I₁ I₂ : Type}
    (S₁ : Spec E I₁) (S₂ : Spec E I₂)
    (hMC : S₁.MachineClosed) (hFIN : S₂.HasFIN)
    (hLock : ImplementsLockstep S₁ S₂)
    {σ : ℕ → E × ((I₁ × List (E × I₁)) × { l : List I₂ // l ≠ [] })}
    (hσ : σ ∈ (AddProphecy (AddHistory S₁ (canonicalHistory S₁))
      (canonicalProphecy S₁ S₂ hMC hFIN hLock)).Beh) :
    let h := fun n => (σ n).2.1.2
    let ps := fun n => (σ n).2.2
    let r := fun n => (h n).length - 1
    r 0 = 0 ∧
    (∀ n, r (n + 1) = r n ∨ r (n + 1) = r n + 1) ∧
    (∀ n, 0 < (h n).length ∧ (ps n).1.length = (h n).length) ∧
    (∀ n k, k ≤ n →
      ∃ (hrk : r k < (h n).length) (hrp : r k < (ps n).1.length),
        (((h n)[r k]'hrk).1, (ps n).1[r k]'hrp) =
          ((σ k).1, canonicalRefMap (σ k))) := by
  intro h ps r
  have hlen_inv : ∀ n, 0 < (h n).length ∧ (ps n).1.length = (h n).length := by
    intro n
    have hreach := reachable_of_beh hσ n
    have hpi := addProphecy_reachable_inv (canonicalProphecy S₁ S₂ hMC hFIN hLock) hreach
    have hhi := canonicalHistory_reachable_inv S₁ hpi.1
    exact ⟨List.length_pos_of_ne_nil hhi.1.1, hpi.2.1⟩
  have h0_eq : h 0 = [((σ 0).1, (σ 0).2.1.1)] := hσ.1.1.1.2
  have hr0 : r 0 = 0 := by simp [r, h0_eq]
  have hstep_cases : ∀ n,
      (h (n + 1) = h n ∧ ps (n + 1) = ps n ∧ σ (n + 1) = σ n) ∨
      (h (n + 1) = h n ++ [((σ (n + 1)).1, (σ (n + 1)).2.1.1)] ∧
       ∃ i₂', (ps (n + 1)).1 = (ps n).1 ++ [i₂']) := by
    intro n
    rcases hσ.1.2 n with hnext | hstut
    · rcases hnext.1 with hHnext | hHstut
      · right
        have hh : h (n + 1) = h n ++ [((σ (n + 1)).1, (σ (n + 1)).2.1.1)] := hHnext.2
        exact ⟨hh, hnext.2.2.2.2 hh⟩
      · left
        have hh : h (n + 1) = h n := congrArg (fun x => x.2.2) hHstut
        have hps : ps (n + 1) = ps n := hnext.2.2.2.1 hh
        have he : (σ (n + 1)).1 = (σ n).1 := congrArg (fun x => x.1) hHstut
        have hi : (σ (n + 1)).2.1.1 = (σ n).2.1.1 := congrArg (fun x => x.2.1) hHstut
        have hsig : σ (n + 1) = σ n :=
          Prod.ext he (Prod.ext (Prod.ext hi hh) hps)
        exact ⟨hh, hps, hsig⟩
    · left
      exact ⟨congrArg (fun x => x.2.1.2) hstut, congrArg (fun x => x.2.2) hstut, hstut⟩
  have hr_step : ∀ n, r (n + 1) = r n ∨ r (n + 1) = r n + 1 := by
    intro n
    have hpos := (hlen_inv n).1
    rcases hstep_cases n with ⟨hh, _, _⟩ | ⟨hh, _⟩
    · left; simp [r, hh]
    · right; simp only [r, hh, List.length_append, List.length_singleton]; omega
  refine ⟨hr0, hr_step, hlen_inv, ?_⟩
  intro n
  induction n with
  | zero =>
      intro k hk
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0
      have hpos := (hlen_inv 0).1
      have hplen := (hlen_inv 0).2
      refine ⟨by omega, by omega, ?_⟩
      have h_at : ((h 0)[r 0]'(by omega)).1 = (σ 0).1 := by
        simp [h0_eq, hr0]
      have p_at : (ps 0).1[r 0]'(by omega) = canonicalRefMap (σ 0) := by
        unfold canonicalRefMap
        rw [List.getLast_eq_getElem (ps 0).2]
        congr 1
        simp [r, hplen]
      exact Prod.ext h_at p_at
  | succ n ih =>
      intro k hk
      have hpos_n := (hlen_inv n).1
      have hplen_n := (hlen_inv n).2
      have hpos_n1 := (hlen_inv (n + 1)).1
      have hplen_n1 := (hlen_inv (n + 1)).2
      rcases hstep_cases n with ⟨hh, hps, hsig⟩ | ⟨hh, i₂', hps⟩
      · by_cases hkn : k ≤ n
        · obtain ⟨hrk, hrp, heq⟩ := ih k hkn
          refine ⟨by rw [hh]; exact hrk, by rw [hps]; exact hrp, ?_⟩
          simpa [hh, hps] using heq
        · have hkeq : k = n + 1 := by omega
          subst hkeq
          obtain ⟨hrk, hrp, heq⟩ := ih n le_rfl
          have hr_eq : r (n + 1) = r n := by simp [r, hh]
          refine ⟨by rw [hh, hr_eq]; exact hrk, by rw [hps, hr_eq]; exact hrp, ?_⟩
          simpa [hh, hps, hr_eq, hsig] using heq
      · by_cases hkn : k ≤ n
        · obtain ⟨hrk, hrp, heq⟩ := ih k hkn
          have hrk' : r k < (h (n + 1)).length := by rw [hh]; simp; omega
          have hrp' : r k < (ps (n + 1)).1.length := by rw [hps]; simp; omega
          refine ⟨hrk', hrp', ?_⟩
          have he1 : (h (n + 1))[r k]'hrk' = (h n)[r k]'hrk := by
            simp only [hh]
            exact List.getElem_append_left hrk
          have he2 : (ps (n + 1)).1[r k]'hrp' = (ps n).1[r k]'hrp := by
            simp only [hps]
            exact List.getElem_append_left hrp
          simpa [he1, he2] using heq
        · have hkeq : k = n + 1 := by omega
          subst hkeq
          have hr_eq : r (n + 1) = (h n).length := by
            simp only [r, hh, List.length_append, List.length_singleton]; omega
          have hrk' : r (n + 1) < (h (n + 1)).length := by rw [hr_eq, hh]; simp
          have hrp' : r (n + 1) < (ps (n + 1)).1.length := by rw [hr_eq, hps]; simp [hplen_n]
          refine ⟨hrk', hrp', ?_⟩
          have he1 : ((h (n + 1))[r (n + 1)]'hrk').1 = (σ (n + 1)).1 := by
            simp only [hh, hr_eq]
            rw [List.getElem_append_right le_rfl]
            simp
          have he2 : (ps (n + 1)).1[r (n + 1)]'hrp' = canonicalRefMap (σ (n + 1)) := by
            unfold canonicalRefMap
            rw [List.getLast_eq_getElem (ps (n + 1)).2]
            congr 1
            simp [r, hplen_n1]
          exact Prod.ext he1 he2

/-- `canonicalRefMap` is an explicit refinement mapping from the canonical history + prophecy
extension `S₁^{H,P}` to `S₂`. -/
theorem canonicalRefMap_is_refMap {E I₁ I₂ : Type}
    (S₁ : Spec E I₁) (S₂ : Spec E I₂)
    (hMC : S₁.MachineClosed) (hFIN : S₂.HasFIN)
    (hIC : S₂.InternallyContinuous) (hStut : S₂.StutterClosedSpec)
    (hImpl : Implements S₁ S₂) :
    RefMap
      (AddProphecy (AddHistory S₁ (canonicalHistory S₁))
        (canonicalProphecy S₁ S₂ hMC hFIN
          (implementsLockstep_of_implements hImpl hStut.behE_closed)))
      S₂ canonicalRefMap := by
  let hLock := implementsLockstep_of_implements hImpl hStut.behE_closed
  let S₁H := AddHistory S₁ (canonicalHistory S₁)
  let PV := canonicalProphecy S₁ S₂ hMC hFIN hLock
  let S₁HP := AddProphecy S₁H PV
  refine ⟨?_, ?_, ?_⟩
  · -- Init preservation
    intro s ⟨⟨_, hh0⟩, ⟨hlen, τ₂, hτ₂, hmatch⟩⟩
    change s.2.1.2 = [(s.1, s.2.1.1)] at hh0
    dsimp only at hlen
    have hlen1 : s.2.2.1.length = 1 := by simp [hlen, hh0]
    have h0 := hmatch 0 (by simp [hh0])
    have hgl : canonicalRefMap s = s.2.2.1[0]'(by omega) := by
      unfold canonicalRefMap
      rw [List.getLast_eq_getElem s.2.2.2]
      congr 1
      omega
    have hτ0 : τ₂ 0 = (s.1, canonicalRefMap s) := by
      simpa [hh0, hgl] using h0
    rw [← hτ0]
    exact hτ₂.1.1
  · -- Reachable step preservation
    intro s s' hreach hstep
    rcases hstep with hnext | hstut
    · obtain ⟨hHstep, _, hval', hPstep⟩ := hnext
      rcases hHstep with hHnext | hHstut
      · have hh : s'.2.1.2 = s.2.1.2 ++ [(s'.1, s'.2.1.1)] := hHnext.2
        obtain ⟨i₂', hps'⟩ := hPstep.2 hh
        obtain ⟨hlen', τ₂, hτ₂, hmatch'⟩ := hval'
        dsimp only at hlen'
        have hpi := addProphecy_reachable_inv PV hreach
        obtain ⟨hvp, hgl_s⟩ := canonicalHistory_reachable_inv S₁ hpi.1
        have hpos_h : 0 < s.2.1.2.length := List.length_pos_of_ne_nil hvp.1
        have hlen_p : s.2.2.1.length = s.2.1.2.length := hpi.2.1
        have hlen'_eq : s'.2.2.1.length = s.2.1.2.length + 1 := by
          rw [hlen', hh]; simp
        have hk1 : s.2.1.2.length - 1 < s'.2.1.2.length := by rw [hh]; simp; omega
        have hk2 : s.2.1.2.length < s'.2.1.2.length := by rw [hh]; simp
        have hm1 := hmatch' (s.2.1.2.length - 1) hk1
        have hm2 := hmatch' s.2.1.2.length hk2
        have hlast_s : s.2.1.2[s.2.1.2.length - 1]'(Nat.sub_lt hpos_h Nat.one_pos) =
            (s.1, s.2.1.1) := by
          rw [← List.getLast_eq_getElem hvp.1]
          rw [List.getLast?_eq_some_getLast hvp.1] at hgl_s
          exact Option.some.inj hgl_s
        have he1 : (s'.2.1.2[s.2.1.2.length - 1]'hk1).1 = s.1 := by
          have hlt : s.2.1.2.length - 1 < s.2.1.2.length := Nat.sub_lt hpos_h Nat.one_pos
          simp only [hh]
          rw [List.getElem_append_left hlt, hlast_s]
        have hp1 : s'.2.2.1[s.2.1.2.length - 1]'(by omega) = canonicalRefMap s := by
          have hlt : s.2.1.2.length - 1 < s.2.2.1.length := by omega
          simp only [hps']
          rw [List.getElem_append_left hlt]
          unfold canonicalRefMap
          rw [List.getLast_eq_getElem s.2.2.2]
          congr 1
          omega
        have he2 : (s'.2.1.2[s.2.1.2.length]'hk2).1 = s'.1 := by
          simp only [hh]
          rw [List.getElem_append_right le_rfl]
          simp
        have hp2 : s'.2.2.1[s.2.1.2.length]'(by omega) = canonicalRefMap s' := by
          unfold canonicalRefMap
          rw [List.getLast_eq_getElem s'.2.2.2]
          congr 1
          rw [hlen', hh]; simp
        have hτ1 : τ₂ (s.2.1.2.length - 1) = (s.1, canonicalRefMap s) := by
          simpa [he1, hp1] using hm1
        have hτ2 : τ₂ (s.2.1.2.length - 1 + 1) = (s'.1, canonicalRefMap s') := by
          have hidx : s.2.1.2.length - 1 + 1 = s.2.1.2.length := by omega
          rw [hidx]
          simpa [he2, hp2] using hm2
        rw [← hτ1, ← hτ2]
        exact hτ₂.1.2 (s.2.1.2.length - 1)
      · have hh : s'.2.1.2 = s.2.1.2 := congrArg (fun x => x.2.2) hHstut
        have hps : s'.2.2 = s.2.2 := hPstep.1 hh
        have he : s'.1 = s.1 := congrArg (fun x => x.1) hHstut
        have hfm : canonicalRefMap s' = canonicalRefMap s :=
          congrArg (fun p : { l : List I₂ // l ≠ [] } => p.1.getLast p.2) hps
        rw [he, hfm]
        exact S₂.step_refl _
    · rw [hstut]
      exact S₂.step_refl _
  · -- Liveness preservation via `InternallyContinuous S₂` and `stutterTail`
    intro σ hσ
    have hbeh_S2 : mapBeh canonicalRefMap σ ∈ S₂.Beh := by
      apply hIC (mapBeh canonicalRefMap σ)
      · intro n
        obtain ⟨hr0, hr_step, hlen_inv, hmatch_n⟩ :=
          canonicalHP_beh_prefix_inv S₁ S₂ hMC hFIN hLock hσ
        have hpi := addProphecy_reachable_inv PV (reachable_of_beh hσ n)
        obtain ⟨_, τ₂, hτ₂, hτ₂_match⟩ := hpi.2
        let r : ℕ → ℕ := fun k => (σ k).2.1.2.length - 1
        let r' : ℕ → ℕ := stutterTail r n
        have hr'_map : StutterMap r' :=
          stutterMap_stutterTail hr0 (fun k _ => hr_step k)
        let τ₂' : ℕ → E × I₂ := fun k => τ₂ (r' k)
        have hext : StutterExt τ₂' τ₂ := ⟨r', hr'_map, fun _ => rfl⟩
        have hτ₂'_beh : τ₂' ∈ S₂.Beh := beh_of_stutterExt hStut.live_closed hτ₂ hext
        refine ⟨τ₂', hτ₂'_beh, fun k hk => ?_⟩
        obtain ⟨hrk, hrp, heq_k⟩ := hmatch_n n k hk
        have hr'_eq : r' k = r k := stutterTail_eq_of_le r hk
        change τ₂ (r' k) = ((σ k).1, canonicalRefMap (σ k))
        rw [hr'_eq, hτ₂_match (r k) hrk]
        exact heq_k
      · have hproj_mem : projE σ ∈ S₁HP.BehE := ⟨σ, hσ, rfl⟩
        rw [canonicalHistoryProphecy_behE_eq S₁ S₂ hMC hFIN hLock] at hproj_mem
        exact hLock hproj_mem
    exact hbeh_S2.2

/-- **Flagship Theorem 2 (Abadi–Lamport Completeness Theorem — Abadi & Lamport 1991, Theorem 1):**
If `S₁` is machine-closed, `S₂` has finite invisible nondeterminism (`HasFIN`), `S₂` is
internally continuous, `S₂` is stuttering-closed, and `Implements S₁ S₂`, then extending `S₁`
by the canonical history variable `canonicalHistory S₁` and canonical prophecy variable
`canonicalProphecy` produces an observably equivalent specification `S₁^{H,P}` (both lockstep
and stuttering-closed) admitting an explicit refinement mapping `canonicalRefMap` into `S₂`. -/
theorem al91_completeness_theorem {E I₁ I₂ : Type}
    (S₁ : Spec E I₁) (S₂ : Spec E I₂)
    (hMC : S₁.MachineClosed) (hFIN : S₂.HasFIN)
    (hIC : S₂.InternallyContinuous) (hStut : S₂.StutterClosedSpec)
    (hImpl : Implements S₁ S₂) :
    let hLock := implementsLockstep_of_implements hImpl hStut.behE_closed
    let S₁HP := AddProphecy (AddHistory S₁ (canonicalHistory S₁))
      (canonicalProphecy S₁ S₂ hMC hFIN hLock)
    S₁HP.BehE = S₁.BehE ∧
    S₁HP.StutterBehE = S₁.StutterBehE ∧
    RefMap S₁HP S₂ canonicalRefMap :=
  ⟨canonicalHistoryProphecy_behE_eq S₁ S₂ hMC hFIN _,
   canonicalHistoryProphecy_stutterBehE_eq S₁ S₂ hMC hFIN _,
   canonicalRefMap_is_refMap S₁ S₂ hMC hFIN hIC hStut hImpl⟩

/-- Existential formulation of Abadi–Lamport completeness: there exist a history variable `HV`,
a prophecy variable `PV`, and a refinement mapping `f` preserving exact external traces. -/
theorem al91_completeness_exists {E I₁ I₂ : Type}
    (S₁ : Spec E I₁) (S₂ : Spec E I₂)
    (hMC : S₁.MachineClosed) (hFIN : S₂.HasFIN)
    (hIC : S₂.InternallyContinuous) (hStut : S₂.StutterClosedSpec)
    (hImpl : Implements S₁ S₂) :
    ∃ (HV : HistoryVar S₁) (PV : ProphecyVar (AddHistory S₁ HV))
      (f : E × ((I₁ × HV.H) × PV.P) → I₂),
      (AddProphecy (AddHistory S₁ HV) PV).BehE = S₁.BehE ∧
      (AddProphecy (AddHistory S₁ HV) PV).StutterBehE = S₁.StutterBehE ∧
      RefMap (AddProphecy (AddHistory S₁ HV) PV) S₂ f := by
  let hLock := implementsLockstep_of_implements hImpl hStut.behE_closed
  exact ⟨canonicalHistory S₁, canonicalProphecy S₁ S₂ hMC hFIN hLock, canonicalRefMap,
    al91_completeness_theorem S₁ S₂ hMC hFIN hIC hStut hImpl⟩

/-- Completeness corollary when `S₂.L` is an externally visible liveness property (discharging
`InternallyContinuous S₂` automatically). -/
theorem al91_completeness_external_liveness {E I₁ I₂ : Type}
    (S₁ : Spec E I₁) (S₂ : Spec E I₂)
    (hMC : S₁.MachineClosed) (hFIN : S₂.HasFIN)
    (hExt : ∀ σ τ : ℕ → E × I₂, projE σ = projE τ → (σ ∈ S₂.L ↔ τ ∈ S₂.L))
    (hStut : S₂.StutterClosedSpec)
    (hImpl : Implements S₁ S₂) :
    ∃ (HV : HistoryVar S₁) (PV : ProphecyVar (AddHistory S₁ HV))
      (f : E × ((I₁ × HV.H) × PV.P) → I₂),
      (AddProphecy (AddHistory S₁ HV) PV).BehE = S₁.BehE ∧
      RefMap (AddProphecy (AddHistory S₁ HV) PV) S₂ f := by
  obtain ⟨HV, PV, f, hE, _, hR⟩ :=
    al91_completeness_exists S₁ S₂ hMC hFIN (internallyContinuous_of_externalLiveness hExt)
      hStut hImpl
  exact ⟨HV, PV, f, hE, hR⟩

/-! ## Section 2: Flagship Theorem 3(a) — History Necessity (3-State Clock Spec) -/

/-- Concrete 2-state alternator implementation `clockImpl`: starts at external `0` and
alternates `0 ↔ 1` with trivial internal state `Unit`. -/
def clockImpl : Spec (Fin 2) Unit where
  Init s := s = (0, ())
  Next s s' := (s.1 = 0 ∧ s'.1 = 1) ∨ (s.1 = 1 ∧ s'.1 = 0)
  L := Set.univ

/-- Abstract 3-reachable-state clock specification `clockSpec`: starts at `(0, 0)`, steps
`(0, 0) → (1, 0)`, then alternates `(1, 0) ↔ (0, 1)`, distinguishing the initial `0` from
all subsequent returns to `0`. -/
def clockSpec : Spec (Fin 2) (Fin 2) where
  Init s := s = (0, 0)
  Next s s' :=
    (s = (0, 0) ∧ s' = (1, 0)) ∨
    (s = (1, 0) ∧ s' = (0, 1)) ∨
    (s = (0, 1) ∧ s' = (1, 0))
  L := Set.univ

/-- `clockImpl` and `clockSpec` have identical externally visible behaviors (`BehE`). -/
theorem clock_behE_eq : clockImpl.BehE = clockSpec.BehE := by
  classical
  ext β
  constructor
  · rintro ⟨σ₁, hσ₁, rfl⟩
    let seenOne : ℕ → Bool :=
      Nat.rec (motive := fun _ => Bool) false fun n b => b || decide ((σ₁ (n + 1)).1 = 1)
    let σ₂ : ℕ → Fin 2 × Fin 2 := fun n =>
      ((σ₁ n).1, if (σ₁ n).1 = (0 : Fin 2) ∧ seenOne n = true then (1 : Fin 2) else 0)
    have hseen0 : seenOne 0 = false := rfl
    have h0 : (σ₁ 0).1 = 0 := congrArg Prod.fst hσ₁.1.1
    have hseen_one : ∀ n, (σ₁ n).1 = 1 → seenOne n = true := by
      intro n hn
      cases n with
      | zero => rw [h0] at hn; cases hn
      | succ n => simp [seenOne, hn]
    refine ⟨σ₂, ⟨⟨?_, fun n => ?_⟩, trivial⟩, rfl⟩
    · change ((σ₁ 0).1, if (σ₁ 0).1 = 0 ∧ seenOne 0 = true then 1 else 0) = (0, 0)
      simp [h0, hseen0]
    · rcases hσ₁.1.2 n with hnext | hstut
      · rcases hnext with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hseen_n1 : seenOne (n + 1) = true := hseen_one (n + 1) h2
          by_cases hs : seenOne n = true
          · left; right; right
            refine ⟨?_, ?_⟩ <;> simp [σ₂, h1, h2, hs]
          · have hsf : seenOne n = false := Bool.eq_false_iff.2 hs
            left; left
            refine ⟨?_, ?_⟩ <;> simp [σ₂, h1, h2, hsf]
        · have hseen_n : seenOne n = true := hseen_one n h1
          have hseen_n1 : seenOne (n + 1) = true := by simp [seenOne, hseen_n]
          left; right; left
          refine ⟨?_, ?_⟩ <;> simp [σ₂, h1, h2, hseen_n, hseen_n1]
      · have he : (σ₁ (n + 1)).1 = (σ₁ n).1 := congrArg Prod.fst hstut
        by_cases h1 : (σ₁ n).1 = 1
        · right; simp [σ₂, he, h1]
        · have h0n : (σ₁ n).1 = 0 := by
            have := (σ₁ n).1.2; omega
          have h0n1 : (σ₁ (n + 1)).1 = 0 := by rw [he, h0n]
          have hs_eq : seenOne (n + 1) = seenOne n := by
            simp [seenOne, h0n1]
          right; simp [σ₂, h0n, h0n1, hs_eq]
  · rintro ⟨σ₂, hσ₂, rfl⟩
    let σ₁ : ℕ → Fin 2 × Unit := fun n => ((σ₂ n).1, ())
    refine ⟨σ₁, ⟨⟨?_, fun n => ?_⟩, trivial⟩, rfl⟩
    · have h0 : (σ₂ 0).1 = 0 := congrArg Prod.fst hσ₂.1.1
      exact Prod.ext h0 rfl
    · rcases hσ₂.1.2 n with hnext | hstut
      · rcases hnext with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; left; exact ⟨congrArg Prod.fst h1, congrArg Prod.fst h2⟩
        · left; right; exact ⟨congrArg Prod.fst h1, congrArg Prod.fst h2⟩
        · left; left; exact ⟨congrArg Prod.fst h1, congrArg Prod.fst h2⟩
      · right; simp [σ₁, hstut]

/-- `clockImpl` implements `clockSpec` (both lockstep and stuttering-closed). -/
theorem clock_implements : ImplementsLockstep clockImpl clockSpec ∧ Implements clockImpl clockSpec :=
  ⟨by unfold ImplementsLockstep; rw [clock_behE_eq],
   implements_of_lockstep (by unfold ImplementsLockstep; rw [clock_behE_eq])⟩

/-- **History Necessity Impossibility (`clock_no_direct_refMap`):**
NO direct refinement mapping `f : Fin 2 × Unit → Fin 2` exists from `clockImpl` to `clockSpec`. -/
theorem clock_no_direct_refMap : ¬ ∃ f, RefMap clockImpl clockSpec f := by
  rintro ⟨f, hf⟩
  have hinit : clockSpec.Init (0, f (0, ())) := hf.init_preserves (0, ()) rfl
  have hf0 : f (0, ()) = 0 := congrArg Prod.snd hinit
  have hr0 : clockImpl.Reachable (0, ()) := reachable_of_init rfl
  have hstep01 : clockImpl.Step (0, ()) (1, ()) := Or.inl (Or.inl ⟨rfl, rfl⟩)
  have hr1 : clockImpl.Reachable (1, ()) := reachable_step hr0 hstep01
  have hs01 : clockSpec.Step (0, 0) (1, f (1, ())) := by
    simpa [hf0] using hf.step_preserves (0, ()) (1, ()) hr0 hstep01
  have hf1 : f (1, ()) = 0 := by
    rcases hs01 with (⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩) | hstut
    · exact congrArg Prod.snd h2
    · cases h1
    · cases h1
    · cases hstut
  have hstep10 : clockImpl.Step (1, ()) (0, ()) := Or.inl (Or.inr ⟨rfl, rfl⟩)
  have hs10 : clockSpec.Step (1, 0) (0, 0) := by
    simpa [hf0, hf1] using hf.step_preserves (1, ()) (0, ()) hr1 hstep10
  rcases hs10 with (⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩) | hstut
  · cases h1
  · have : (0 : Fin 2) = 1 := congrArg Prod.snd h2
    cases this
  · cases h1
  · cases hstut

/-- Explicit 1-bit history variable `clockHistoryVar` over `clockImpl` recording whether
state `1` has been visited (a single `Bool` bit). -/
abbrev clockHistoryVar : HistoryVar clockImpl where
  H := Bool
  initH _ h := h = false
  stepH s h s' h' := h' = (h || decide (s.1 = 1) || decide (s'.1 = 1))
  init_exists _ _ := ⟨false, rfl⟩
  step_exists s h s' _ := ⟨h || decide (s.1 = 1) || decide (s'.1 = 1), rfl⟩

/-- Explicit refinement mapping from `AddHistory clockImpl clockHistoryVar` to `clockSpec`. -/
def clockRefMap (s : Fin 2 × (Unit × Bool)) : Fin 2 :=
  if s.1 = 0 ∧ s.2.2 = true then 1 else 0

/-- Adding the 1-bit history variable `clockHistoryVar` yields an explicit refinement mapping
into `clockSpec` while preserving exact external trace equivalence. -/
theorem clock_history_refMap :
    (AddHistory clockImpl clockHistoryVar).BehE = clockImpl.BehE ∧
    RefMap (AddHistory clockImpl clockHistoryVar) clockSpec clockRefMap := by
  refine ⟨addHistory_behE_eq clockImpl clockHistoryVar, ?_⟩
  refine RefMap.ofGlobal ?_ ?_ (fun _ _ => trivial)
  · intro s ⟨h0, hh0⟩
    have he : s.1 = 0 := congrArg Prod.fst h0
    have hb : s.2.2 = false := hh0
    change (s.1, clockRefMap s) = (0, 0)
    simp [clockRefMap, he, hb]
  · intro s s' hstep
    rcases hstep with ⟨hbase, hhist⟩ | hstut
    · change s'.2.2 = (s.2.2 || decide (s.1 = 1) || decide (s'.1 = 1)) at hhist
      rcases hbase with (⟨h1, h2⟩ | ⟨h1, h2⟩) | hst
      · -- `0 → 1`
        change s.1 = 0 at h1
        change s'.1 = 1 at h2
        cases hb : s.2.2
        · left; left
          refine ⟨?_, ?_⟩ <;> simp [clockRefMap, h1, h2, hb, hhist]
        · left; right; right
          refine ⟨?_, ?_⟩ <;> simp [clockRefMap, h1, h2, hb, hhist]
      · -- `1 → 0`
        change s.1 = 1 at h1
        change s'.1 = 0 at h2
        left; right; left
        refine ⟨?_, ?_⟩ <;> simp [clockRefMap, h1, h2, hhist]
      · -- Base stuttering step `s'.1 = s.1`
        have he : s'.1 = s.1 := congrArg (fun x => x.1) hst
        by_cases h1 : s.1 = 1
        · right; simp [clockRefMap, he, h1]
        · have h0 : s.1 = 0 := by have := s.1.2; omega
          have h0' : s'.1 = 0 := by rw [he, h0]
          have hb_eq : s'.2.2 = s.2.2 := by simp [hhist, h0, h0']
          right; simp [clockRefMap, h0, h0', hb_eq]
    · rw [hstut]; exact clockSpec.step_refl _

/-! ## Section 3: Flagship Theorem 3(b) — Prophecy Necessity (Early vs. Late Choice) -/

/-- Concrete late-choice specification `lateChoiceSpec`: starts at `none` and nondeterministically
transitions to `some false` or `some true` later, with trivial internal state `Unit`. -/
def lateChoiceSpec : Spec (Option Bool) Unit where
  Init s := s = (none, ())
  Next s s' := s.1 = none ∧ (s'.1 = some false ∨ s'.1 = some true)
  L := Set.univ

/-- Abstract early-choice specification `earlyChoiceSpec`: commits to `b : Bool` at step `0`
(while `E = none`), and can subsequently only reveal `some b`. -/
def earlyChoiceSpec : Spec (Option Bool) Bool where
  Init s := s.1 = none
  Next s s' := s.1 = none ∧ s'.1 = some s.2 ∧ s'.2 = s.2
  L := Set.univ

/-- `lateChoiceSpec` and `earlyChoiceSpec` have identical externally visible behaviors (`BehE`). -/
theorem choice_behE_eq : lateChoiceSpec.BehE = earlyChoiceSpec.BehE := by
  classical
  ext β
  constructor
  · rintro ⟨σ₁, hσ₁, rfl⟩
    have hconst_after : ∀ n b, (σ₁ n).1 = some b → ∀ m, n ≤ m → (σ₁ m).1 = some b := by
      intro n b hnb m hnm
      induction m, hnm using Nat.le_induction with
      | base => exact hnb
      | succ k hnk ih =>
          rcases hσ₁.1.2 k with ⟨hnone, _⟩ | hstut
          · rw [ih] at hnone; cases hnone
          · rw [hstut]; exact ih
    let b : Bool := if h : ∃ n, (σ₁ n).1 = some true then true else false
    let σ₂ : ℕ → Option Bool × Bool := fun n => ((σ₁ n).1, b)
    refine ⟨σ₂, ⟨⟨congrArg Prod.fst hσ₁.1.1, fun n => ?_⟩, trivial⟩, rfl⟩
    rcases hσ₁.1.2 n with ⟨hnone, hchoice⟩ | hstut
    · left
      refine ⟨hnone, ?_, rfl⟩
      rcases hchoice with hf | ht
      · have hno_true : ¬ ∃ m, (σ₁ m).1 = some true := by
          rintro ⟨m, hm⟩
          by_cases hmn : n + 1 ≤ m
          · have := hconst_after (n + 1) false hf m hmn
            rw [hm] at this; cases this
          · have := hconst_after m true hm (n + 1) (by omega)
            rw [hf] at this; cases this
        simp [σ₂, b, hno_true, hf]
      · have hex : ∃ m, (σ₁ m).1 = some true := ⟨n + 1, ht⟩
        simp [σ₂, b, hex, ht]
    · right; simp [σ₂, hstut]
  · rintro ⟨σ₂, hσ₂, rfl⟩
    let σ₁ : ℕ → Option Bool × Unit := fun n => ((σ₂ n).1, ())
    refine ⟨σ₁, ⟨⟨Prod.ext hσ₂.1.1 rfl, fun n => ?_⟩, trivial⟩, rfl⟩
    rcases hσ₂.1.2 n with ⟨hnone, hsome, _⟩ | hstut
    · left
      refine ⟨hnone, ?_⟩
      cases hb : (σ₂ n).2
      · left; simpa [σ₁, hb] using hsome
      · right; simpa [σ₁, hb] using hsome
    · right; simp [σ₁, hstut]

/-- `lateChoiceSpec` implements `earlyChoiceSpec`. -/
theorem choice_implements :
    ImplementsLockstep lateChoiceSpec earlyChoiceSpec ∧
    Implements lateChoiceSpec earlyChoiceSpec :=
  ⟨by unfold ImplementsLockstep; rw [choice_behE_eq],
   implements_of_lockstep (by unfold ImplementsLockstep; rw [choice_behE_eq])⟩

/-- **Prophecy Necessity Impossibility (`choice_no_history_only_refMap`):**
Even after adding ANY arbitrary history variable `HV : HistoryVar lateChoiceSpec`, NO refinement
mapping exists from `AddHistory lateChoiceSpec HV` to `earlyChoiceSpec`! -/
theorem choice_no_history_only_refMap (HV : HistoryVar lateChoiceSpec) :
    ¬ ∃ f, RefMap (AddHistory lateChoiceSpec HV) earlyChoiceSpec f := by
  rintro ⟨f, hf⟩
  obtain ⟨h₀, hh₀⟩ := HV.init_exists (none, ()) rfl
  let s₀ : Option Bool × (Unit × HV.H) := (none, ((), h₀))
  have hs₀_init : (AddHistory lateChoiceSpec HV).Init s₀ := ⟨rfl, hh₀⟩
  have hs₀_reach : (AddHistory lateChoiceSpec HV).Reachable s₀ := reachable_of_init hs₀_init
  let b : Bool := f s₀
  let b' : Bool := !b
  have hbase_step : lateChoiceSpec.Step (none, ()) (some b', ()) := by
    left
    cases b <;> simp [b', lateChoiceSpec]
  obtain ⟨h₁, hh₁⟩ := HV.step_exists (none, ()) h₀ (some b', ()) hbase_step
  let s₁ : Option Bool × (Unit × HV.H) := (some b', ((), h₁))
  have hstep : (AddHistory lateChoiceSpec HV).Step s₀ s₁ := Or.inl ⟨hbase_step, hh₁⟩
  have hmap : earlyChoiceSpec.Step (none, b) (some b', f s₁) :=
    hf.step_preserves s₀ s₁ hs₀_reach hstep
  rcases hmap with ⟨_, hsome, _⟩ | hstut
  · have heq : b' = b := Option.some.inj hsome
    cases b <;> simp [b'] at heq
  · have : some b' = (none : Option Bool) := congrArg Prod.fst hstut
    cases this

/-- Direct corollary: no refinement mapping exists from `lateChoiceSpec` to `earlyChoiceSpec`. -/
theorem choice_no_direct_refMap : ¬ ∃ f, RefMap lateChoiceSpec earlyChoiceSpec f := by
  rintro ⟨f, hf⟩
  let trivHV : HistoryVar lateChoiceSpec :=
    { H := Unit, initH := fun _ _ => True, stepH := fun _ _ _ _ => True,
      init_exists := fun _ _ => ⟨(), trivial⟩, step_exists := fun _ _ _ _ => ⟨(), trivial⟩ }
  exact choice_no_history_only_refMap trivHV ⟨fun s => f (s.1, s.2.1),
    (addHistory_refMap_forget lateChoiceSpec trivHV).comp hf⟩

/-- Explicit 1-bit prophecy variable `choiceProphecyVar` over `lateChoiceSpec` predicting the
bit `p : Bool` that will eventually be revealed. -/
abbrev choiceProphecyVar : ProphecyVar lateChoiceSpec where
  P := Bool
  validP s p := match s.1 with | none => True | some b => p = b
  stepP _ p _ p' := p' = p
  nonempty s _ := by
    cases s.1 with
    | none => exact ⟨false, trivial⟩
    | some b => exact ⟨b, rfl⟩
  finite _ _ := Set.toFinite _
  backward s s' p' _ hstep hval' := by
    refine ⟨p', ?_, rfl⟩
    cases hs : s.1 with
    | none => trivial
    | some b =>
        rcases hstep with ⟨hnone, _⟩ | hstut
        · rw [hs] at hnone; cases hnone
        · rw [hstut] at hval'
          simpa [hs] using hval'

/-- Explicit refinement mapping from `AddProphecy lateChoiceSpec choiceProphecyVar` to
`earlyChoiceSpec`, simply reading the 1-bit prophecy variable. -/
def choiceRefMap (s : Option Bool × (Unit × Bool)) : Bool := s.2.2

/-- Adding the 1-bit prophecy variable `choiceProphecyVar` yields an explicit refinement mapping
into `earlyChoiceSpec` while preserving exact external trace equivalence. -/
theorem choice_prophecy_refMap :
    (AddProphecy lateChoiceSpec choiceProphecyVar).BehE = lateChoiceSpec.BehE ∧
    RefMap (AddProphecy lateChoiceSpec choiceProphecyVar) earlyChoiceSpec choiceRefMap := by
  refine ⟨addProphecy_behE_eq lateChoiceSpec choiceProphecyVar, ?_⟩
  refine RefMap.ofGlobal ?_ ?_ (fun _ _ => trivial)
  · intro s ⟨h0, _⟩
    exact congrArg Prod.fst h0
  · intro s s' hstep
    rcases hstep with ⟨hbase, _, hval', hpeq⟩ | hstut
    · change s'.2.2 = s.2.2 at hpeq
      rcases hbase with ⟨hnone, hchoice⟩ | hst
      · change s.1 = none at hnone
        left
        refine ⟨hnone, ?_, hpeq⟩
        rcases hchoice with hf | ht
        · change s'.1 = some false at hf
          have hpf : s'.2.2 = false := by simpa [hf] using hval'
          change s'.1 = some s.2.2
          rw [hf, ← hpf, hpeq]
        · change s'.1 = some true at ht
          have hpt : s'.2.2 = true := by simpa [ht] using hval'
          change s'.1 = some s.2.2
          rw [ht, ← hpt, hpeq]
      · right
        have he : s'.1 = s.1 := congrArg (fun x => x.1) hst
        exact Prod.ext he hpeq
    · rw [hstut]; exact earlyChoiceSpec.step_refl _

/-! ## Section 4: Flagship Theorem 3(c) — `FIN` Sharpness & Unbounded Prophecy Failure -/

/-- Simple unbounded counter machine `natCounterSpec` (`0 → 1 → 2 → ...`). -/
def natCounterSpec : Spec ℕ Unit where
  Init s := s = (0, ())
  Next s s' := s'.1 = s.1 + 1
  L := Set.univ

/-- The strictly increasing behavior `0, 1, 2, ...` is a valid behavior of `natCounterSpec`. -/
theorem natCounter_inc_beh : (fun n : ℕ => (n, ())) ∈ natCounterSpec.Beh :=
  ⟨⟨rfl, fun _ => Or.inl rfl⟩, trivial⟩

/-- **Unbounded Prophecy-Branching Failure (`natCounter_unbounded_branching_fails`):**
The candidate unbounded prophecy predicate `validP (n, ()) p := n ≤ p`, `stepP := p' = p`
satisfies reachability non-emptiness, backward step totality, and admits a valid finite
prophecy run of every length `N`, yet admits NO infinite prophecy run over `fun n => (n, ())` —
proving that Kőnig's finite-branching hypothesis (`ProphecyVar.finite`) is indispensable. -/
theorem natCounter_unbounded_branching_fails :
    let validP : ℕ × Unit → ℕ → Prop := fun s p => s.1 ≤ p
    let stepP : ℕ × Unit → ℕ → ℕ × Unit → ℕ → Prop := fun _ p _ p' => p' = p
    (∀ s, ∃ p, validP s p) ∧
    (∀ s s' p', natCounterSpec.Step s s' → validP s' p' → ∃ p, validP s p ∧ stepP s p s' p') ∧
    (∀ N : ℕ, ∃ q : Fin (N + 1) → ℕ,
      (∀ k : Fin (N + 1), validP (k.1, ()) (q k)) ∧
      (∀ k (hk : k + 1 ≤ N), stepP (k, ()) (q ⟨k, by omega⟩) (k + 1, ()) (q ⟨k + 1, by omega⟩))) ∧
    ¬ ∃ p : ℕ → ℕ, (∀ n, validP (n, ()) (p n)) ∧ (∀ n, stepP (n, ()) (p n) (n + 1, ()) (p (n + 1))) := by
  refine ⟨fun s => ⟨s.1, le_rfl⟩, ?_, ?_, ?_⟩
  · intro s s' p' hstep hp'
    refine ⟨p', ?_, rfl⟩
    rcases hstep with hinc | hstut
    · change s'.1 = s.1 + 1 at hinc
      omega
    · rw [hstut] at hp'; exact hp'
  · intro N
    refine ⟨fun _ => N, fun k => Nat.le_of_lt_succ k.2, fun _ _ => rfl⟩
  · rintro ⟨p, hval, hstep⟩
    have hconst : ∀ n, p n = p 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => exact (hstep n).trans ih
    have hle : p 0 + 1 ≤ p (p 0 + 1) := hval (p 0 + 1)
    rw [hconst (p 0 + 1)] at hle
    omega

/-- Late-stopping specification `lateStopSpec`: increments `0, 1, 2, ...` and eventually stutters
forever at some finite natural number `k` (machine-closed, trivial internal state `Unit`). -/
def lateStopSpec : Spec ℕ Unit where
  Init s := s = (0, ())
  Next s s' := s'.1 = s.1 + 1
  L := { σ | ∃ N, ∀ n, N ≤ n → (σ n).1 = (σ N).1 }

/-- Early-bound specification `earlyBoundSpec` (violating `FIN`): picks an arbitrary natural
number bound `k : ℕ` at step `0`, increments `n → n + 1` only while `n < k`, and requires
eventual external stabilization. -/
def earlyBoundSpec : Spec ℕ ℕ where
  Init s := s.1 = 0
  Next s s' := s.1 < s.2 ∧ s'.1 = s.1 + 1 ∧ s'.2 = s.2
  L := { σ | ∃ N, ∀ n, N ≤ n → (σ n).1 = (σ N).1 }

/-- `lateStopSpec` is machine-closed: any finite prefix extends by stuttering forever. -/
theorem lateStopSpec_machineClosed : lateStopSpec.MachineClosed := by
  intro u hu
  obtain ⟨hne, hinit, hsteps⟩ := hu
  have hpos : 0 < u.length := List.length_pos_of_ne_nil hne
  let last := u.getLast hne
  let σ : ℕ → ℕ × Unit := fun k => if hk : k < u.length then u[k] else last
  refine ⟨σ, ⟨⟨?_, fun k => ?_⟩, ?_⟩, fun k hk => ?_⟩
  · simpa [σ, hpos] using hinit
  · by_cases hk1 : k + 1 < u.length
    · have hk0 : k < u.length := Nat.lt_of_succ_lt hk1
      simpa [σ, hk0, hk1] using hsteps k hk1
    · by_cases hk0 : k < u.length
      · have hkeq : k = u.length - 1 := by omega
        have hlast : u[k]'hk0 = last := by
          simp only [last, List.getLast_eq_getElem hne]; congr 1
        simp only [σ, hk0, hk1, ↓reduceDIte, hlast]
        exact lateStopSpec.step_refl last
      · simp only [σ, hk0, hk1, ↓reduceDIte]
        exact lateStopSpec.step_refl last
  · refine ⟨u.length, fun n hn => ?_⟩
    have h1 : ¬ n < u.length := by omega
    simp [σ, h1]
  · simp [σ, hk]

/-- `earlyBoundSpec` is internally continuous (its liveness property depends only on `projE`). -/
theorem earlyBoundSpec_internallyContinuous : earlyBoundSpec.InternallyContinuous :=
  internallyContinuous_of_externalLiveness fun σ τ h => by
    simp only [earlyBoundSpec, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨N, hN⟩ <;> refine ⟨N, fun n hn => ?_⟩
    · have h1 : (σ n).1 = (τ n).1 := congrFun h n
      have h2 : (σ N).1 = (τ N).1 := congrFun h N
      rw [← h1, ← h2]
      exact hN n hn
    · have h1 : (σ n).1 = (τ n).1 := congrFun h n
      have h2 : (σ N).1 = (τ N).1 := congrFun h N
      rw [h1, h2]
      exact hN n hn

/-- `earlyBoundSpec` fails finite invisible nondeterminism (`¬ earlyBoundSpec.HasFIN`). -/
theorem earlyBoundSpec_not_hasFIN : ¬ earlyBoundSpec.HasFIN := by
  intro hFIN
  have hfin : (Set.univ : Set ℕ).Finite := by
    have := hFIN.init_finite 0
    simpa [earlyBoundSpec] using this
  exact Set.infinite_univ hfin

/-- `lateStopSpec` and `earlyBoundSpec` have identical externally visible behaviors (`BehE`). -/
theorem stop_behE_eq : lateStopSpec.BehE = earlyBoundSpec.BehE := by
  ext β
  constructor
  · rintro ⟨σ₁, hσ₁, rfl⟩
    obtain ⟨N, hN⟩ := hσ₁.2
    have hmono : Monotone (fun n => (σ₁ n).1) := by
      refine monotone_nat_of_le_succ fun n => ?_
      rcases hσ₁.1.2 n with hinc | hstut
      · change (σ₁ (n + 1)).1 = (σ₁ n).1 + 1 at hinc; omega
      · rw [hstut]
    have hle_N : ∀ n, (σ₁ n).1 ≤ (σ₁ N).1 := by
      intro n
      by_cases hn : n ≤ N
      · exact hmono hn
      · rw [hN n (by omega)]
    let k := (σ₁ N).1
    let σ₂ : ℕ → ℕ × ℕ := fun n => ((σ₁ n).1, k)
    refine ⟨σ₂, ⟨⟨congrArg Prod.fst hσ₁.1.1, fun n => ?_⟩, ⟨N, hN⟩⟩, rfl⟩
    rcases hσ₁.1.2 n with hinc | hstut
    · change (σ₁ (n + 1)).1 = (σ₁ n).1 + 1 at hinc
      have hlt : (σ₁ n).1 < k := by have := hle_N (n + 1); omega
      exact Or.inl ⟨hlt, hinc, rfl⟩
    · right; simp [σ₂, hstut]
  · rintro ⟨σ₂, hσ₂, rfl⟩
    let σ₁ : ℕ → ℕ × Unit := fun n => ((σ₂ n).1, ())
    refine ⟨σ₁, ⟨⟨Prod.ext hσ₂.1.1 rfl, fun n => ?_⟩, hσ₂.2⟩, rfl⟩
    rcases hσ₂.1.2 n with ⟨_, hinc, _⟩ | hstut
    · exact Or.inl hinc
    · right; simp [σ₁, hstut]

/-- Every finite set of natural numbers has a strict upper bound. -/
theorem finset_nat_exists_strict_upper (F : Finset ℕ) : ∃ M : ℕ, ∀ x ∈ F, x < M := by
  induction F using Finset.induction with
  | empty => exact ⟨0, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert a t _ ih =>
      obtain ⟨M, hM⟩ := ih
      refine ⟨max (a + 1) M, fun x hx => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hxt
      · omega
      · have := hM x hxt; omega

/-- **Full Abadi–Lamport `FIN`-Necessity Impossibility Theorem (`fin_necessity_no_refMap`):**
Although `lateStopSpec` is machine-closed, `earlyBoundSpec` is internally continuous, and
`lateStopSpec.BehE = earlyBoundSpec.BehE`, because `earlyBoundSpec` lacks `HasFIN`, NO
refinement mapping exists from `AddProphecy (AddHistory lateStopSpec HV) PV` to
`earlyBoundSpec` for ANY history variable `HV` and ANY finite-branching prophecy variable `PV`! -/
theorem fin_necessity_no_refMap
    (HV : HistoryVar lateStopSpec)
    (PV : ProphecyVar (AddHistory lateStopSpec HV)) :
    ¬ ∃ f, RefMap (AddProphecy (AddHistory lateStopSpec HV) PV) earlyBoundSpec f := by
  classical
  rintro ⟨f, hf⟩
  obtain ⟨h₀, hh₀⟩ := HV.init_exists (0, ()) rfl
  let s₀ : ℕ × (Unit × HV.H) := (0, ((), h₀))
  have hs₀_reach : (AddHistory lateStopSpec HV).Reachable s₀ :=
    reachable_of_init ⟨rfl, hh₀⟩
  have hfin_p : { p : PV.P | PV.validP s₀ p }.Finite := PV.finite s₀ hs₀_reach
  have hfin_img : ((fun p => f (0, (((), h₀), p))) '' { p : PV.P | PV.validP s₀ p }).Finite :=
    hfin_p.image _
  obtain ⟨M, hM⟩ := finset_nat_exists_strict_upper hfin_img.toFinset
  -- Build a concrete behavior of `lateStopSpec` reaching `M` and stuttering there forever.
  let σ₁ : ℕ → ℕ × Unit := fun n => (min n M, ())
  have hσ₁ : σ₁ ∈ lateStopSpec.Beh := by
    refine ⟨⟨rfl, fun n => ?_⟩, ⟨M, fun n hn => by simp [σ₁, Nat.min_eq_right hn]⟩⟩
    by_cases hlt : n < M
    · left; change min (n + 1) M = min n M + 1; omega
    · right
      change (min (n + 1) M, ()) = (min n M, ())
      congr 1; omega
  obtain ⟨σH, hσH, hfgH, hσH0⟩ := addHistory_lift_beh_from HV hσ₁ hh₀
  have hσH0_eq : σH 0 = s₀ := by
    have he : (σH 0).1 = 0 := congrArg Prod.fst (congrFun hfgH 0)
    exact Prod.ext he (Prod.ext rfl hσH0)
  obtain ⟨σHP, hσHP, hfgHP⟩ := addProphecy_lift_beh PV hσH
  let σ₂ := mapBeh f σHP
  have hσ₂ : σ₂ ∈ earlyBoundSpec.Beh := hf.map_beh hσHP
  -- Bound `(σ₂ 0).2 < M` using finiteness of `PV.validP s₀`.
  have hp0_val : PV.validP s₀ (σHP 0).2.2 := by
    have h0 := hσHP.1.1.2
    have hfg0 : ((σHP 0).1, (σHP 0).2.1) = s₀ := by
      have := congrFun hfgHP 0
      exact this.trans hσH0_eq
    simpa [hfg0] using h0
  have hσHP0_eq : σHP 0 = (0, (((), h₀), (σHP 0).2.2)) := by
    have hfg0 : ((σHP 0).1, (σHP 0).2.1) = s₀ := (congrFun hfgHP 0).trans hσH0_eq
    have h1 : (σHP 0).1 = 0 := congrArg Prod.fst hfg0
    have h2 : (σHP 0).2.1 = ((), h₀) := congrArg Prod.snd hfg0
    exact Prod.ext h1 (Prod.ext h2 rfl)
  have hk_lt : (σ₂ 0).2 < M := by
    apply hM
    rw [hfin_img.mem_toFinset]
    refine ⟨(σHP 0).2.2, hp0_val, ?_⟩
    change f (0, (((), h₀), (σHP 0).2.2)) = f (σHP 0)
    rw [← hσHP0_eq]
  -- Every behavior of `earlyBoundSpec` preserves its initial bound `k` and stays `≤ k`.
  have hinv_S2 : ∀ t, (σ₂ t).2 = (σ₂ 0).2 ∧ (σ₂ t).1 ≤ (σ₂ 0).2 := by
    intro t
    induction t with
    | zero =>
        have h0 : (σ₂ 0).1 = 0 := hσ₂.1.1
        exact ⟨rfl, by omega⟩
    | succ t ih =>
        rcases hσ₂.1.2 t with ⟨hlt, hinc, hkeq⟩ | hstut
        · exact ⟨hkeq.trans ih.1, by omega⟩
        · rw [hstut]; exact ih
  have hval_M : (σ₂ M).1 = M := by
    have h1 : (σ₂ M).1 = (σHP M).1 := rfl
    have h2 : (σHP M).1 = (σH M).1 := congrArg Prod.fst (congrFun hfgHP M)
    have h3 : (σH M).1 = (σ₁ M).1 := congrArg Prod.fst (congrFun hfgH M)
    rw [h1, h2, h3]
    simp [σ₁]
  have hle_k := (hinv_S2 M).2
  omega

/-! ## Section 5: Executable Decidable Witnesses & Flagship Theorem 3 Summary -/

/-- Decidable check verifying a single transition of `clockSpec`. -/
def clockSpecStepBool (s s' : Fin 2 × Fin 2) : Bool :=
  decide (s = (0, 0) ∧ s' = (1, 0)) ||
  decide (s = (1, 0) ∧ s' = (0, 1)) ||
  decide (s = (0, 1) ∧ s' = (1, 0)) ||
  decide (s' = s)

/-- Decidable check verifying a single transition of `earlyChoiceSpec`. -/
def earlyChoiceStepBool (s s' : Option Bool × Bool) : Bool :=
  decide (s.1 = none ∧ s'.1 = some s.2 ∧ s'.2 = s.2) ||
  decide (s' = s)

/-- Concrete `rfl`/`decide` witnesses certifying the clock and early-choice counterexamples:
1. `(1, 0) → (0, 0)` is forbidden in `clockSpec` (the exact contradiction killing direct `RefMap`),
2. `(1, 0) → (0, 1)` is valid in `clockSpec` (matched by `clockRefMap` after 1-bit history),
3. `(none, false) → (some true, true)` is forbidden in `earlyChoiceSpec` (killing history-only `RefMap`),
4. `(none, true) → (some true, true)` is valid in `earlyChoiceSpec` (matched by `choiceRefMap`). -/
theorem al91_counterexample_concrete_witnesses :
    clockSpecStepBool (0, 0) (1, 0) = true ∧
    clockSpecStepBool (1, 0) (0, 0) = false ∧
    clockSpecStepBool (1, 0) (0, 1) = true ∧
    clockRefMap (0, ((), false)) = 0 ∧
    clockRefMap (0, ((), true)) = 1 ∧
    earlyChoiceStepBool (none, false) (some true, true) = false ∧
    earlyChoiceStepBool (none, true) (some true, true) = true ∧
    choiceRefMap (some true, ((), true)) = true := by
  decide

/-- **Flagship Theorem 3 (Necessity of History, Necessity of Prophecy, and `FIN` Sharpness):**
Synthesizes all sharpness counterexamples showing that every ingredient of Abadi–Lamport
completeness is indispensable:
1. History necessity (`clockImpl` / `clockSpec`): `BehE` equal, NO direct `RefMap`, explicit
   1-bit history `RefMap`.
2. Prophecy necessity (`lateChoiceSpec` / `earlyChoiceSpec`): `BehE` equal, NO `RefMap` even
   after arbitrary history extension, explicit 1-bit prophecy `RefMap`.
3. `FIN` necessity (`lateStopSpec` / `earlyBoundSpec` + `natCounterSpec`): unbounded prophecy
   breaks Kőnig's lemma, and dropping `HasFIN` makes refinement mappings impossible even after
   arbitrary history + finite-branching prophecy extensions. -/
theorem al91_necessity_and_fin_sharpness_summary :
    (clockImpl.BehE = clockSpec.BehE ∧
     (¬ ∃ f, RefMap clockImpl clockSpec f) ∧
     RefMap (AddHistory clockImpl clockHistoryVar) clockSpec clockRefMap) ∧
    (lateChoiceSpec.BehE = earlyChoiceSpec.BehE ∧
     (∀ HV : HistoryVar lateChoiceSpec,
       ¬ ∃ f, RefMap (AddHistory lateChoiceSpec HV) earlyChoiceSpec f) ∧
     RefMap (AddProphecy lateChoiceSpec choiceProphecyVar) earlyChoiceSpec choiceRefMap) ∧
    (lateStopSpec.MachineClosed ∧
     earlyBoundSpec.InternallyContinuous ∧
     ¬ earlyBoundSpec.HasFIN ∧
     lateStopSpec.BehE = earlyBoundSpec.BehE ∧
     ∀ (HV : HistoryVar lateStopSpec) (PV : ProphecyVar (AddHistory lateStopSpec HV)),
       ¬ ∃ f, RefMap (AddProphecy (AddHistory lateStopSpec HV) PV) earlyBoundSpec f) :=
  ⟨⟨clock_behE_eq, clock_no_direct_refMap, clock_history_refMap.2⟩,
   ⟨choice_behE_eq, choice_no_history_only_refMap, choice_prophecy_refMap.2⟩,
   ⟨lateStopSpec_machineClosed, earlyBoundSpec_internallyContinuous,
    earlyBoundSpec_not_hasFIN, stop_behE_eq, fin_necessity_no_refMap⟩⟩

end PNP.AL91RefinementMappingCompleteTheorem
