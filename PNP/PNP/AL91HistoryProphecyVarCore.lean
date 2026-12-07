/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AL91StateMachineSpecCore
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Image

/-!
# History & Prophecy Variables, Kőnig's Lemma, and Canonical Auxiliary Constructions

This module formalizes auxiliary history and prophecy variables following Martín Abadi and
Leslie Lamport, *"The existence of refinement mappings"*, *Theoretical Computer Science*
**82**(2):253–284 (May 1991, `doi:10.1016/0304-3975(91)90224-p`; preliminary LICS 1988),
building on Abadi & Lamport (1988/1991), Lynch & Vaandrager (1995), Lamport (1994 TLA), and
prior theorem-prover developments (Merz's Isabelle/TLA and Jung et al.'s Iris prophecy
variables).

## Contents

1. **History Variable Extensions (`HistoryVar`, `AddHistory`):**
   - `HistoryVar S` adjoins auxiliary state updated relationally from prior states under
     initial existence (`init_exists`) and forward step totality (`step_exists`).
   - Exact trace equivalence (`addHistory_behE_eq` and `addHistory_stutterBehE_eq`):
     `BehE (AddHistory S HV) = BehE S`, plus preservation of machine closure
     (`addHistory_machineClosed`) and forgetful refinement (`addHistory_refMap_forget`).
2. **Layered Kőnig's Lemma (`konig_layered_path`):**
   - Self-contained proof of Kőnig's infinity lemma on finite-slice layered graphs via a
     finite-set downward-closure pigeonhole principle (`finite_exists_forall_ge`).
3. **Prophecy Variable Extensions (`ProphecyVar`, `AddProphecy`):**
   - `ProphecyVar S` adjoins auxiliary state predicting bounded future choices under
     reachability non-emptiness (`nonempty`), finite branching per reachable state (`finite`),
     and backward step totality (`backward`).
   - Exact trace equivalence (`addProphecy_behE_eq` and `addProphecy_stutterBehE_eq`):
     `BehE (AddProphecy S PV) = BehE S`, proved by backward finite-path induction combined
     with `konig_layered_path`, ensuring prophecy variables never restrict observable behavior.
4. **Canonical History & Canonical Prophecy Constructions:**
   - `canonicalHistory S`: records the entire finite valid execution prefix of `S`
     (`canonicalHistory_reachable_inv`).
   - `canonicalProphecy S₁ S₂ hMC hFIN hLock`: given machine-closed `S₁`, `FIN` specification
     `S₂`, and lockstep trace inclusion `BehE S₁ ⊆ BehE S₂`, predicts the finite non-empty
     prefix of compatible `S₂` internal states matching the recorded `S₁` history, preserving
     exact external trace equivalence (`canonicalHistoryProphecy_behE_eq`).
-/

namespace PNP.AL91HistoryProphecyVarCore

open Set
open PNP.AL91StateMachineSpecCore
open PNP.AL91StateMachineSpecCore.Spec

variable {E I A : Type}

/-! ## Section 1: Auxiliary State Projection and History Variable Extensions -/

/-- Project out an auxiliary variable component `A` from a behavior over `E × (I × A)`. -/
def forgetAux {E I A : Type*} (σ : ℕ → E × (I × A)) : ℕ → E × I :=
  fun n => ((σ n).1, (σ n).2.1)

/-- Forgetting an auxiliary component leaves the externally visible projection `projE` unchanged. -/
@[simp] theorem projE_forgetAux {E I A : Type*} (σ : ℕ → E × (I × A)) :
    projE (forgetAux σ) = projE σ := rfl

/-- A history variable specification over `S : Spec E I` (Abadi & Lamport 1991, Section 3.2):
auxiliary state `H` whose initial and next-state relations are total on `S.Init` and `S.Step`. -/
structure HistoryVar (S : Spec E I) where
  -- Auxiliary history value type.
  H : Type
  -- Relation selecting allowed initial history values from an initial base state.
  initH : (E × I) → H → Prop
  -- Relation updating the history value on each base step.
  stepH : (E × I) → H → (E × I) → H → Prop
  -- H1: Every initial base state admits at least one initial history value.
  init_exists : ∀ s, S.Init s → ∃ h, initH s h
  -- H2: Every base step admits at least one successor history value from any prior history.
  step_exists : ∀ s h s', S.Step s s' → ∃ h', stepH s h s' h'

/-- Extend a specification `S` by a history variable `HV`. -/
def AddHistory (S : Spec E I) (HV : HistoryVar S) : Spec E (I × HV.H) where
  Init s := S.Init (s.1, s.2.1) ∧ HV.initH (s.1, s.2.1) s.2.2
  Next s s' :=
    S.Step (s.1, s.2.1) (s'.1, s'.2.1) ∧
    HV.stepH (s.1, s.2.1) s.2.2 (s'.1, s'.2.1) s'.2.2
  L := { σ | forgetAux σ ∈ S.L }

/-- Every behavior of `AddHistory S HV` projects to a behavior of `S`. -/
theorem addHistory_forget_beh {S : Spec E I} (HV : HistoryVar S)
    {σ : ℕ → E × (I × HV.H)} (hσ : σ ∈ (AddHistory S HV).Beh) :
    forgetAux σ ∈ S.Beh := by
  refine ⟨⟨hσ.1.1.1, fun n => ?_⟩, hσ.2⟩
  rcases hσ.1.2 n with hnext | hstut
  · exact hnext.1
  · change S.Step ((σ n).1, (σ n).2.1) ((σ (n + 1)).1, (σ (n + 1)).2.1)
    rw [hstut]
    exact S.step_refl _

/-- Forgetting a history variable is always a refinement mapping from `AddHistory S HV` to `S`. -/
theorem addHistory_refMap_forget (S : Spec E I) (HV : HistoryVar S) :
    RefMap (AddHistory S HV) S (fun s => s.2.1) := by
  refine RefMap.ofGlobal (fun _ h => h.1) (fun s s' hstep => ?_) (fun _ hσ => hσ.2)
  rcases hstep with hnext | hstut
  · exact hnext.1
  · rw [hstut]; exact S.step_refl _

/-- Lifting a behavior `σ ∈ S.Beh` through `HV` starting from a chosen valid initial history
value `h₀`. -/
theorem addHistory_lift_beh_from {S : Spec E I} (HV : HistoryVar S)
    {σ : ℕ → E × I} (hσ : σ ∈ S.Beh) {h₀ : HV.H} (hh₀ : HV.initH (σ 0) h₀) :
    ∃ σ' ∈ (AddHistory S HV).Beh, forgetAux σ' = σ ∧ (σ' 0).2.2 = h₀ := by
  let hSeq : ℕ → HV.H :=
    Nat.rec h₀ fun n hn => Classical.choose (HV.step_exists (σ n) hn (σ (n + 1)) (hσ.1.2 n))
  let σ' : ℕ → E × (I × HV.H) := fun n => ((σ n).1, ((σ n).2, hSeq n))
  have hforget : forgetAux σ' = σ := by
    funext n; rfl
  refine ⟨σ', ⟨⟨⟨hσ.1.1, hh₀⟩, fun n => Or.inl ⟨hσ.1.2 n, ?_⟩⟩, ?_⟩, hforget, rfl⟩
  · exact Classical.choose_spec (HV.step_exists (σ n) (hSeq n) (σ (n + 1)) (hσ.1.2 n))
  · change forgetAux σ' ∈ S.L
    rw [hforget]
    exact hσ.2

/-- Every behavior of `S` lifts to a behavior of `AddHistory S HV` with identical projection. -/
theorem addHistory_lift_beh {S : Spec E I} (HV : HistoryVar S)
    {σ : ℕ → E × I} (hσ : σ ∈ S.Beh) :
    ∃ σ' ∈ (AddHistory S HV).Beh, forgetAux σ' = σ := by
  obtain ⟨h₀, hh₀⟩ := HV.init_exists (σ 0) hσ.1.1
  obtain ⟨σ', hσ', hfg, _⟩ := addHistory_lift_beh_from HV hσ hh₀
  exact ⟨σ', hσ', hfg⟩

/-- **Exact Trace Equivalence for History Variables (`BehE (AddHistory S HV) = BehE S`):**
Adding a history variable never changes the set of externally visible behaviors. -/
theorem addHistory_behE_eq (S : Spec E I) (HV : HistoryVar S) :
    (AddHistory S HV).BehE = S.BehE := by
  ext β
  constructor
  · rintro ⟨σ', hσ', rfl⟩
    exact ⟨forgetAux σ', addHistory_forget_beh HV hσ', rfl⟩
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨σ', hσ', hfg⟩ := addHistory_lift_beh HV hσ
    exact ⟨σ', hσ', by rw [← projE_forgetAux σ', hfg]⟩

/-- Stuttering-closed trace equivalence for history variables. -/
theorem addHistory_stutterBehE_eq (S : Spec E I) (HV : HistoryVar S) :
    (AddHistory S HV).StutterBehE = S.StutterBehE := by
  ext β
  constructor
  · rintro ⟨σ', hσ', hst⟩
    exact ⟨forgetAux σ', addHistory_forget_beh HV hσ', hst⟩
  · rintro ⟨σ, hσ, hst⟩
    obtain ⟨σ', hσ', hfg⟩ := addHistory_lift_beh HV hσ
    exact ⟨σ', hσ', by rwa [← projE_forgetAux σ', hfg]⟩

/-- Adding a history variable preserves machine closure. -/
theorem addHistory_machineClosed {S : Spec E I} (HV : HistoryVar S)
    (hMC : S.MachineClosed) : (AddHistory S HV).MachineClosed := by
  intro u hu
  have hvp_base : S.ValidPrefix (u.map fun s => (s.1, s.2.1)) :=
    (addHistory_refMap_forget S HV).map_validPrefix hu
  obtain ⟨σ, hσ, hext⟩ := hMC _ hvp_base
  obtain ⟨hne, hinit, hsteps⟩ := hu
  have hpos : 0 < u.length := List.length_pos_of_ne_nil hne
  let hSeq : ℕ → HV.H :=
    Nat.rec (u[0]'hpos).2.2 fun n hn =>
      if hlt : n + 1 < u.length then
        (u[n + 1]'hlt).2.2
      else
        Classical.choose (HV.step_exists (σ n) hn (σ (n + 1)) (hσ.1.2 n))
  let σ' : ℕ → E × (I × HV.H) := fun n => ((σ n).1, ((σ n).2, hSeq n))
  have hforget : forgetAux σ' = σ := by funext n; rfl
  have hmatch : ∀ k (hk : k < u.length), σ' k = u[k]'hk := by
    intro k hk
    have hbase : σ k = ((u[k]'hk).1, (u[k]'hk).2.1) := by
      have hk' : k < (u.map fun s => (s.1, s.2.1)).length := by simp [hk]
      simpa [List.getElem_map] using hext k hk'
    have haux : hSeq k = (u[k]'hk).2.2 := by
      cases k with
      | zero => rfl
      | succ k => simp [hSeq, hk]
    change ((σ k).1, ((σ k).2, hSeq k)) = u[k]'hk
    rw [hbase, haux]
  refine ⟨σ', ⟨⟨?_, fun n => ?_⟩, ?_⟩, hmatch⟩
  · rw [hmatch 0 hpos]
    exact hinit
  · by_cases hlt : n + 1 < u.length
    · have hlt0 : n < u.length := Nat.lt_of_succ_lt hlt
      rw [hmatch n hlt0, hmatch (n + 1) hlt]
      exact hsteps n hlt
    · left
      refine ⟨hσ.1.2 n, ?_⟩
      change HV.stepH (σ n) (hSeq n) (σ (n + 1))
        (if h : n + 1 < u.length then (u[n + 1]'h).2.2
         else Classical.choose (HV.step_exists (σ n) (hSeq n) (σ (n + 1)) (hσ.1.2 n)))
      simp only [hlt, ↓reduceDIte]
      exact Classical.choose_spec (HV.step_exists (σ n) (hSeq n) (σ (n + 1)) (hσ.1.2 n))
  · change forgetAux σ' ∈ S.L
    rw [hforget]
    exact hσ.2

/-! ## Section 2: Layered Kőnig's Lemma on Finite Slices -/

/-- Finite-set downward-closure pigeonhole principle: if a downward-closed family `Q : α → ℕ → Prop`
is witnessed inside a finite set `F` for every `N : ℕ`, then some single element `a ∈ F`
satisfies `Q a N` for all `N : ℕ`. -/
theorem finset_exists_forall_of_antitone {α : Type*} [DecidableEq α] (F : Finset α)
    {Q : α → ℕ → Prop} (hanti : ∀ a m n, m ≤ n → Q a n → Q a m)
    (hwit : ∀ N : ℕ, ∃ a ∈ F, Q a N) :
    ∃ a ∈ F, ∀ N : ℕ, Q a N := by
  induction F using Finset.induction with
  | empty =>
      obtain ⟨a, ha, _⟩ := hwit 0
      exact (Finset.notMem_empty a ha).elim
  | @insert a t hat ih =>
      by_cases ha : ∀ N : ℕ, Q a N
      · exact ⟨a, Finset.mem_insert_self a t, ha⟩
      · push Not at ha
        obtain ⟨N₀, hN₀⟩ := ha
        have hwit_t : ∀ N : ℕ, ∃ b ∈ t, Q b N := by
          intro N
          obtain ⟨b, hb, hQb⟩ := hwit (max N N₀)
          rcases Finset.mem_insert.1 hb with rfl | hbt
          · exact (hN₀ (hanti b N₀ (max N N₀) (le_max_right N N₀) hQb)).elim
          · exact ⟨b, hbt, hanti b N (max N N₀) (le_max_left N N₀) hQb⟩
        obtain ⟨b, hbt, hQb⟩ := ih hwit_t
        exact ⟨b, Finset.mem_insert_of_mem hbt, hQb⟩

/-- Set-level corollary of `finset_exists_forall_of_antitone` for any finite set `S : Set α`. -/
theorem finite_exists_forall_of_antitone {α : Type*} {S : Set α} (hS : S.Finite)
    {Q : α → ℕ → Prop} (hanti : ∀ a m n, m ≤ n → Q a n → Q a m)
    (hwit : ∀ N : ℕ, ∃ a ∈ S, Q a N) :
    ∃ a ∈ S, ∀ N : ℕ, Q a N := by
  classical
  have hwit' : ∀ N : ℕ, ∃ a ∈ hS.toFinset, Q a N := by
    intro N
    obtain ⟨a, ha, hQa⟩ := hwit N
    exact ⟨a, hS.mem_toFinset.2 ha, hQa⟩
  obtain ⟨a, ha, hQa⟩ := finset_exists_forall_of_antitone hS.toFinset hanti hwit'
  exact ⟨a, hS.mem_toFinset.1 ha, hQa⟩

/-- **Kőnig's Lemma for Layered Finite Graphs (`konig_layered_path`):**
Given a layered graph with finite slices `{ p | valid n p }` at every depth `n : ℕ` and edges
`edge n p q`, if there exists a valid finite path of every length `N`, then there exists an
infinite valid path `p : ℕ → P`. -/
theorem konig_layered_path {P : Type*}
    (valid : ℕ → P → Prop)
    (edge : ℕ → P → P → Prop)
    (hfin : ∀ n, { p : P | valid n p }.Finite)
    (hpaths : ∀ N : ℕ, ∃ q : Fin (N + 1) → P,
      (∀ k : Fin (N + 1), valid k (q k)) ∧
      (∀ k (hk : k + 1 ≤ N), edge k (q ⟨k, by omega⟩) (q ⟨k + 1, by omega⟩))) :
    ∃ p : ℕ → P, (∀ n, valid n (p n)) ∧ (∀ n, edge n (p n) (p (n + 1))) := by
  let ValidRun (N : ℕ) (q : Fin (N + 1) → P) : Prop :=
    (∀ k : Fin (N + 1), valid k (q k)) ∧
    (∀ k (hk : k + 1 ≤ N), edge k (q ⟨k, by omega⟩) (q ⟨k + 1, by omega⟩))
  have htrunc : ∀ {M N : ℕ} {q : Fin (N + 1) → P} (hMN : M ≤ N), ValidRun N q →
      ValidRun M (fun k : Fin (M + 1) => q ⟨k.1, by have := k.2; omega⟩) := by
    intro M N q hMN ⟨hv, he⟩
    exact ⟨fun k => hv ⟨k.1, by have := k.2; omega⟩, fun k hk => he k (by omega)⟩
  let Good (n : ℕ) (u : Fin (n + 1) → P) : Prop :=
    ValidRun n u ∧
    ∀ N : ℕ, (hN : n ≤ N) → ∃ q : Fin (N + 1) → P,
      ValidRun N q ∧ ∀ k (hk : k ≤ n), q ⟨k, by omega⟩ = u ⟨k, by omega⟩
  have hbase : ∃ u : Fin 1 → P, Good 0 u := by
    let Q : P → ℕ → Prop := fun p N =>
      ∃ q : Fin (N + 1) → P, ValidRun N q ∧ q ⟨0, Nat.zero_lt_succ N⟩ = p
    have hanti : ∀ p M N, M ≤ N → Q p N → Q p M := by
      intro p M N hMN ⟨q, hq, hq0⟩
      exact ⟨fun k => q ⟨k.1, by have := k.2; omega⟩, htrunc hMN hq, hq0⟩
    have hwit : ∀ N : ℕ, ∃ p ∈ { p : P | valid 0 p }, Q p N := by
      intro N
      obtain ⟨q, hq⟩ := hpaths N
      exact ⟨q ⟨0, Nat.zero_lt_succ N⟩, hq.1 ⟨0, Nat.zero_lt_succ N⟩, q, hq, rfl⟩
    obtain ⟨p₀, hp₀, hall⟩ := finite_exists_forall_of_antitone (hfin 0) hanti hwit
    refine ⟨fun _ => p₀, ⟨fun k => ?_, fun k hk => by omega⟩, fun N _ => ?_⟩
    · have hk0 : k.1 = 0 := by omega
      simpa [hk0] using hp₀
    · obtain ⟨q, hq, hq0⟩ := hall N
      refine ⟨q, hq, fun k hk => ?_⟩
      have hk0 : k = 0 := by omega
      subst hk0
      exact hq0
  have hstep : ∀ (n : ℕ) (u : Fin (n + 1) → P), Good n u →
      ∃ v : Fin (n + 2) → P, Good (n + 1) v ∧
        ∀ k (hk : k ≤ n), v ⟨k, by omega⟩ = u ⟨k, by omega⟩ := by
    intro n u ⟨hu_run, hu_ext⟩
    let Q : P → ℕ → Prop := fun p N =>
      N < n + 1 ∨
      ∃ (hN : n + 1 ≤ N) (q : Fin (N + 1) → P), ValidRun N q ∧
        (∀ k (hk : k ≤ n), q ⟨k, by omega⟩ = u ⟨k, by omega⟩) ∧
        q ⟨n + 1, by omega⟩ = p
    have hanti : ∀ p M N, M ≤ N → Q p N → Q p M := by
      intro p M N hMN hQN
      by_cases hM : M < n + 1
      · exact Or.inl hM
      · right
        rcases hQN with hlt | ⟨hN, q, hq, hqu, hqp⟩
        · omega
        · exact ⟨by omega, fun k => q ⟨k.1, by have := k.2; omega⟩, htrunc hMN hq, hqu, hqp⟩
    have hwit : ∀ N : ℕ, ∃ p ∈ { p : P | valid (n + 1) p }, Q p N := by
      intro N
      by_cases hN : N < n + 1
      · obtain ⟨q, hq, _⟩ := hu_ext (n + 1) (Nat.le_succ n)
        exact ⟨q ⟨n + 1, by omega⟩, hq.1 ⟨n + 1, by omega⟩, Or.inl hN⟩
      · obtain ⟨q, hq, hqu⟩ := hu_ext N (by omega)
        exact ⟨q ⟨n + 1, by omega⟩, hq.1 ⟨n + 1, by omega⟩, Or.inr ⟨by omega, q, hq, hqu, rfl⟩⟩
    obtain ⟨p', hp', hall⟩ := finite_exists_forall_of_antitone (hfin (n + 1)) hanti hwit
    let v : Fin (n + 2) → P := fun k =>
      if hk : k.1 ≤ n then u ⟨k.1, by omega⟩ else p'
    have hv_eq : ∀ k (hk : k ≤ n), v ⟨k, by omega⟩ = u ⟨k, by omega⟩ := by
      intro k hk; simp [v, hk]
    have hv_last : v ⟨n + 1, by omega⟩ = p' := by
      have : ¬ (n + 1 ≤ n) := by omega
      simp [v, this]
    have hv_ext : ∀ N : ℕ, (hN : n + 1 ≤ N) → ∃ q : Fin (N + 1) → P,
        ValidRun N q ∧ ∀ k (hk : k ≤ n + 1), q ⟨k, by omega⟩ = v ⟨k, by omega⟩ := by
      intro N hN
      rcases hall N with hlt | ⟨_, q, hq, hqu, hqp⟩
      · omega
      · refine ⟨q, hq, fun k hk => ?_⟩
        by_cases hkn : k ≤ n
        · rw [hv_eq k hkn]; exact hqu k hkn
        · have hkeq : k = n + 1 := by omega
          subst hkeq
          rw [hv_last]
          exact hqp
    obtain ⟨q₀, hq₀, hq₀v⟩ := hv_ext (n + 1) le_rfl
    have hv_run : ValidRun (n + 1) v := by
      have hq_eq : q₀ = v := by
        funext k
        exact hq₀v k.1 (Nat.lt_succ_iff.1 k.2)
      rwa [← hq_eq]
    exact ⟨v, ⟨hv_run, hv_ext⟩, hv_eq⟩
  let chain : (n : ℕ) → { u : Fin (n + 1) → P // Good n u } :=
    Nat.rec ⟨Classical.choose hbase, Classical.choose_spec hbase⟩
      fun n cur =>
        ⟨Classical.choose (hstep n cur.1 cur.2),
         (Classical.choose_spec (hstep n cur.1 cur.2)).1⟩
  have hcoh : ∀ n k (hk : k ≤ n),
      (chain (n + 1)).1 ⟨k, by omega⟩ = (chain n).1 ⟨k, by omega⟩ := by
    intro n k hk
    exact (Classical.choose_spec (hstep n (chain n).1 (chain n).2)).2 k hk
  let p : ℕ → P := fun n => (chain n).1 ⟨n, Nat.lt_succ_self n⟩
  refine ⟨p, fun n => (chain n).2.1.1 ⟨n, Nat.lt_succ_self n⟩, fun n => ?_⟩
  have hprev : (chain (n + 1)).1 ⟨n, by omega⟩ = p n := hcoh n n le_rfl
  have hedge := (chain (n + 1)).2.1.2 n le_rfl
  simpa [p, hprev] using hedge

/-! ## Section 3: Prophecy Variable Extensions & Exact Trace Equivalence -/

/-- A prophecy variable specification over `S : Spec E I` (Abadi & Lamport 1991, Section 3.3):
auxiliary state `P` with finite non-empty prophecy slices per reachable state and backward step
totality, guaranteeing that prophecy constraints never block any valid execution of `S`. -/
structure ProphecyVar (S : Spec E I) where
  -- Auxiliary prophecy value type.
  P : Type
  -- Valid prophecy values permitted at each base state.
  validP : (E × I) → P → Prop
  -- Relation coupling base transitions with prophecy transitions.
  stepP : (E × I) → P → (E × I) → P → Prop
  -- P1: Every reachable base state admits at least one valid prophecy value.
  nonempty : ∀ s, S.Reachable s → ∃ p, validP s p
  -- P2: Every reachable base state admits only finitely many valid prophecy values.
  finite : ∀ s, S.Reachable s → { p : P | validP s p }.Finite
  -- P3: Backward step totality over reachable base steps.
  backward : ∀ s s' p', S.Reachable s → S.Step s s' → validP s' p' →
    ∃ p, validP s p ∧ stepP s p s' p'

/-- Extend a specification `S` by a prophecy variable `PV`. -/
def AddProphecy (S : Spec E I) (PV : ProphecyVar S) : Spec E (I × PV.P) where
  Init s := S.Init (s.1, s.2.1) ∧ PV.validP (s.1, s.2.1) s.2.2
  Next s s' :=
    S.Step (s.1, s.2.1) (s'.1, s'.2.1) ∧
    PV.validP (s.1, s.2.1) s.2.2 ∧
    PV.validP (s'.1, s'.2.1) s'.2.2 ∧
    PV.stepP (s.1, s.2.1) s.2.2 (s'.1, s'.2.1) s'.2.2
  L := { σ | forgetAux σ ∈ S.L }

/-- Every behavior of `AddProphecy S PV` projects to a behavior of `S`. -/
theorem addProphecy_forget_beh {S : Spec E I} (PV : ProphecyVar S)
    {σ : ℕ → E × (I × PV.P)} (hσ : σ ∈ (AddProphecy S PV).Beh) :
    forgetAux σ ∈ S.Beh := by
  refine ⟨⟨hσ.1.1.1, fun n => ?_⟩, hσ.2⟩
  rcases hσ.1.2 n with hnext | hstut
  · exact hnext.1
  · change S.Step ((σ n).1, (σ n).2.1) ((σ (n + 1)).1, (σ (n + 1)).2.1)
    rw [hstut]
    exact S.step_refl _

/-- Forgetting a prophecy variable is always a refinement mapping from `AddProphecy S PV` to `S`. -/
theorem addProphecy_refMap_forget (S : Spec E I) (PV : ProphecyVar S) :
    RefMap (AddProphecy S PV) S (fun s => s.2.1) := by
  refine RefMap.ofGlobal (fun _ h => h.1) (fun s s' hstep => ?_) (fun _ hσ => hσ.2)
  rcases hstep with hnext | hstut
  · exact hnext.1
  · rw [hstut]; exact S.step_refl _

/-- Every reachable state of `AddProphecy S PV` projects to a reachable state of `S` and
satisfies `PV.validP`. -/
theorem addProphecy_reachable_inv {S : Spec E I} (PV : ProphecyVar S)
    {s : E × (I × PV.P)} (hs : (AddProphecy S PV).Reachable s) :
    S.Reachable (s.1, s.2.1) ∧ PV.validP (s.1, s.2.1) s.2.2 := by
  refine ⟨(addProphecy_refMap_forget S PV).map_reachable hs, ?_⟩
  obtain ⟨u, ⟨hne, hinit, hsteps⟩, hlast⟩ := hs
  have hpos : 0 < u.length := List.length_pos_of_ne_nil hne
  have hall : ∀ k (hk : k < u.length), PV.validP ((u[k]'hk).1, (u[k]'hk).2.1) (u[k]'hk).2.2 := by
    intro k
    induction k with
    | zero =>
        intro hk
        exact hinit.2
    | succ k ih =>
        intro hk
        rcases hsteps k hk with hnext | hstut
        · exact hnext.2.2.1
        · have hprev := ih (Nat.lt_of_succ_lt hk)
          rwa [hstut]
  have hgl : u[u.length - 1]'(Nat.sub_lt hpos Nat.one_pos) = s := by
    rw [List.getLast?_eq_some_getLast hne] at hlast
    rw [← List.getLast_eq_getElem hne]
    exact Option.some.inj hlast
  simpa [hgl] using hall (u.length - 1) (Nat.sub_lt hpos Nat.one_pos)

/-- Backward induction: over any behavior `σ ∈ S.Beh` and horizon `N`, there exists a valid
finite prophecy run of length `N + 1`. -/
theorem addProphecy_finite_run {S : Spec E I} (PV : ProphecyVar S)
    {σ : ℕ → E × I} (hσ : σ ∈ S.Beh) (N : ℕ) :
    ∃ q : Fin (N + 1) → PV.P,
      (∀ k : Fin (N + 1), PV.validP (σ k) (q k)) ∧
      (∀ k (hk : k + 1 ≤ N), PV.stepP (σ k) (q ⟨k, by omega⟩) (σ (k + 1)) (q ⟨k + 1, by omega⟩)) := by
  have hback : ∀ d : ℕ, d ≤ N →
      ∃ q : (k : ℕ) → N - d ≤ k → k ≤ N → PV.P,
        (∀ k (h1 : N - d ≤ k) (h2 : k ≤ N), PV.validP (σ k) (q k h1 h2)) ∧
        (∀ k (h1 : N - d ≤ k) (h2 : k + 1 ≤ N),
          PV.stepP (σ k) (q k h1 (by omega)) (σ (k + 1)) (q (k + 1) (by omega) h2)) := by
    intro d
    induction d with
    | zero =>
        intro _
        obtain ⟨pN, hpN⟩ := PV.nonempty (σ N) (reachable_of_beh hσ N)
        refine ⟨fun _ _ _ => pN, fun k h1 h2 => ?_, fun k h1 h2 => by omega⟩
        have hk : k = N := by omega
        subst hk
        exact hpN
    | succ d ih =>
        intro hd
        obtain ⟨q, hqv, hqe⟩ := ih (Nat.le_of_succ_le hd)
        set m := N - (d + 1)
        have hm1 : m + 1 = N - d := by omega
        have hm_lt : m < N := by omega
        have hq_succ : PV.validP (σ (m + 1)) (q (m + 1) (by omega) (by omega)) :=
          hqv (m + 1) (by omega) (by omega)
        obtain ⟨pm, hpm_val, hpm_step⟩ :=
          PV.backward (σ m) (σ (m + 1)) (q (m + 1) (by omega) (by omega))
            (reachable_of_beh hσ m) (hσ.1.2 m) hq_succ
        let q' : (k : ℕ) → m ≤ k → k ≤ N → PV.P := fun k _ hk2 =>
          if hge : N - d ≤ k then q k hge hk2 else pm
        refine ⟨q', fun k hk1 hk2 => ?_, fun k hk1 hk2 => ?_⟩
        · by_cases hge : N - d ≤ k
          · simp only [q', hge, ↓reduceDIte]
            exact hqv k hge hk2
          · have hkeq : k = m := by omega
            subst hkeq
            simp only [q', hge, ↓reduceDIte]
            exact hpm_val
        · by_cases hge : N - d ≤ k
          · have hge1 : N - d ≤ k + 1 := by omega
            simp only [q', hge, hge1, ↓reduceDIte]
            exact hqe k hge hk2
          · have hkeq : k = m := by omega
            subst hkeq
            have hge1 : N - d ≤ m + 1 := by omega
            simp only [q', hge, hge1, ↓reduceDIte]
            exact hpm_step
  obtain ⟨q, hqv, hqe⟩ := hback N le_rfl
  refine ⟨fun k => q k.1 (by omega) (Nat.lt_succ_iff.1 k.2),
    fun k => hqv k.1 (by omega) (Nat.lt_succ_iff.1 k.2),
    fun k hk => hqe k (by omega) hk⟩

/-- Every behavior of `S` lifts to a behavior of `AddProphecy S PV` via Kőnig's lemma. -/
theorem addProphecy_lift_beh {S : Spec E I} (PV : ProphecyVar S)
    {σ : ℕ → E × I} (hσ : σ ∈ S.Beh) :
    ∃ σ' ∈ (AddProphecy S PV).Beh, forgetAux σ' = σ := by
  obtain ⟨p, hp_val, hp_step⟩ := konig_layered_path
    (fun n q => PV.validP (σ n) q)
    (fun n q q' => PV.stepP (σ n) q (σ (n + 1)) q')
    (fun n => PV.finite (σ n) (reachable_of_beh hσ n))
    (fun N => addProphecy_finite_run PV hσ N)
  let σ' : ℕ → E × (I × PV.P) := fun n => ((σ n).1, ((σ n).2, p n))
  have hfg : forgetAux σ' = σ := by funext n; rfl
  refine ⟨σ', ⟨⟨⟨hσ.1.1, hp_val 0⟩, fun n => Or.inl ⟨hσ.1.2 n, hp_val n, hp_val (n + 1), hp_step n⟩⟩, ?_⟩, hfg⟩
  change forgetAux σ' ∈ S.L
  rw [hfg]
  exact hσ.2

/-- **Exact Trace Equivalence for Prophecy Variables (`BehE (AddProphecy S PV) = BehE S`):**
Adding a prophecy variable never restricts or expands externally visible behaviors. -/
theorem addProphecy_behE_eq (S : Spec E I) (PV : ProphecyVar S) :
    (AddProphecy S PV).BehE = S.BehE := by
  ext β
  constructor
  · rintro ⟨σ', hσ', rfl⟩
    exact ⟨forgetAux σ', addProphecy_forget_beh PV hσ', rfl⟩
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨σ', hσ', hfg⟩ := addProphecy_lift_beh PV hσ
    exact ⟨σ', hσ', by rw [← projE_forgetAux σ', hfg]⟩

/-- Stuttering-closed trace equivalence for prophecy variables. -/
theorem addProphecy_stutterBehE_eq (S : Spec E I) (PV : ProphecyVar S) :
    (AddProphecy S PV).StutterBehE = S.StutterBehE := by
  ext β
  constructor
  · rintro ⟨σ', hσ', hst⟩
    exact ⟨forgetAux σ', addProphecy_forget_beh PV hσ', hst⟩
  · rintro ⟨σ, hσ, hst⟩
    obtain ⟨σ', hσ', hfg⟩ := addProphecy_lift_beh PV hσ
    exact ⟨σ', hσ', by rwa [← projE_forgetAux σ', hfg]⟩

/-! ## Section 4: Canonical History & Canonical Prophecy Constructions -/

/-- Canonical history variable recording the entire finite execution prefix of `S`. -/
abbrev canonicalHistory (S : Spec E I) : HistoryVar S where
  H := List (E × I)
  initH s h := h = [s]
  stepH _ h s' h' := h' = h ++ [s']
  init_exists s _ := ⟨[s], rfl⟩
  step_exists _ h s' _ := ⟨h ++ [s'], rfl⟩

/-- Reachability invariant for `AddHistory S (canonicalHistory S)`: the recorded history list
`h` is always a valid finite prefix of `S` ending in the current base state `(e, i)`. -/
theorem canonicalHistory_reachable_inv (S : Spec E I)
    {s : E × (I × List (E × I))}
    (hs : (AddHistory S (canonicalHistory S)).Reachable s) :
    S.ValidPrefix s.2.2 ∧ s.2.2.getLast? = some (s.1, s.2.1) := by
  obtain ⟨u, ⟨hne, hinit, hsteps⟩, hlast⟩ := hs
  have hpos : 0 < u.length := List.length_pos_of_ne_nil hne
  have hall : ∀ k (hk : k < u.length),
      S.ValidPrefix (u[k]'hk).2.2 ∧ (u[k]'hk).2.2.getLast? = some ((u[k]'hk).1, (u[k]'hk).2.1) := by
    intro k
    induction k with
    | zero =>
        intro hk
        obtain ⟨hS0, hh0⟩ := hinit
        change (u[0]'hk).2.2 = [((u[0]'hk).1, (u[0]'hk).2.1)] at hh0
        rw [hh0]
        exact ⟨(validPrefix_singleton S _).2 hS0, rfl⟩
    | succ k ih =>
        intro hk
        obtain ⟨hvp, hgl⟩ := ih (Nat.lt_of_succ_lt hk)
        rcases hsteps k hk with hnext | hstut
        · obtain ⟨hSstep, hhstep⟩ := hnext
          change (u[k + 1]'hk).2.2 = (u[k]'(Nat.lt_of_succ_lt hk)).2.2 ++
            [((u[k + 1]'hk).1, (u[k + 1]'hk).2.1)] at hhstep
          rw [hhstep]
          exact ⟨validPrefix_append_singleton hvp hgl hSstep, by simp⟩
        · rw [hstut]; exact ⟨hvp, hgl⟩
  have hgl : u[u.length - 1]'(Nat.sub_lt hpos Nat.one_pos) = s := by
    rw [List.getLast?_eq_some_getLast hne] at hlast
    rw [← List.getLast_eq_getElem hne]
    exact Option.some.inj hlast
  simpa [hgl] using hall (u.length - 1) (Nat.sub_lt hpos Nat.one_pos)

/-- Predicate defining valid canonical prophecy values over `AddHistory S₁ (canonicalHistory S₁)`:
a non-empty list `ps : List I₂` matching the length of history `h` such that `(h.map Prod.fst, ps)`
is a prefix of some full behavior `τ₂ ∈ S₂.Beh`. -/
def CanonicalProphecyValid {I₁ I₂ : Type} (S₂ : Spec E I₂)
    (h : List (E × I₁)) (ps : { l : List I₂ // l ≠ [] }) : Prop :=
  ∃ hlen : ps.1.length = h.length,
    ∃ τ₂ ∈ S₂.Beh, ∀ k (hk : k < h.length),
      τ₂ k = ((h[k]'hk).1, ps.1[k]'(by omega))

/-- Canonical prophecy step relation: stuttering steps keep `ps` unchanged, while appending a
state to `h` appends one abstract internal state `i₂'` to `ps`. -/
def CanonicalProphecyStep {I₁ I₂ : Type}
    (s : E × (I₁ × List (E × I₁))) (ps : { l : List I₂ // l ≠ [] })
    (s' : E × (I₁ × List (E × I₁))) (ps' : { l : List I₂ // l ≠ [] }) : Prop :=
  (s'.2.2 = s.2.2 → ps' = ps) ∧
  (s'.2.2 = s.2.2 ++ [(s'.1, s'.2.1)] → ∃ i₂' : I₂, ps'.1 = ps.1 ++ [i₂'])

/-- Canonical prophecy variable over `AddHistory S₁ (canonicalHistory S₁)` for a machine-closed
`S₁` implementing a `FIN` specification `S₂` in lockstep (`BehE S₁ ⊆ BehE S₂`). -/
def canonicalProphecy {I₁ I₂ : Type} (S₁ : Spec E I₁) (S₂ : Spec E I₂)
    (hMC : S₁.MachineClosed) (hFIN : S₂.HasFIN)
    (hLock : ImplementsLockstep S₁ S₂) :
    ProphecyVar (AddHistory S₁ (canonicalHistory S₁)) where
  P := { l : List I₂ // l ≠ [] }
  validP s ps := CanonicalProphecyValid S₂ s.2.2 ps
  stepP s ps s' ps' := CanonicalProphecyStep s ps s' ps'
  nonempty s hs := by
    obtain ⟨hvp, _⟩ := canonicalHistory_reachable_inv S₁ hs
    obtain ⟨σ₁, hσ₁, hext⟩ := hMC s.2.2 hvp
    obtain ⟨τ₂, hτ₂, hproj⟩ := hLock ⟨σ₁, hσ₁, rfl⟩
    let l : List I₂ := List.ofFn fun k : Fin s.2.2.length => (τ₂ k).2
    have hne_h : s.2.2 ≠ [] := hvp.1
    have hl_len : l.length = s.2.2.length := List.length_ofFn
    have hl_ne : l ≠ [] := by
      intro h0
      have : s.2.2.length = 0 := by rw [← hl_len, h0]; rfl
      exact hne_h (List.eq_nil_of_length_eq_zero this)
    refine ⟨⟨l, hl_ne⟩, hl_len, τ₂, hτ₂, fun k hk => ?_⟩
    have he1 : (τ₂ k).1 = (s.2.2[k]'hk).1 := by
      have hp : (τ₂ k).1 = (σ₁ k).1 := congrFun hproj k
      rw [hp, hext k hk]
    have he2 : l[k]'(by omega) = (τ₂ k).2 := by simp [l]
    exact Prod.ext he1 he2.symm
  finite s hs := by
    obtain ⟨hvp, _⟩ := canonicalHistory_reachable_inv S₁ hs
    have hne_es : s.2.2.map Prod.fst ≠ [] := by simp [hvp.1]
    have hfin_execs : (S₂.ValidInternalExecs (s.2.2.map Prod.fst)).Finite :=
      hasFIN_validInternalExecs_finite hFIN (s.2.2.map Prod.fst) hne_es
    have hsub : Subtype.val '' { ps : { l : List I₂ // l ≠ [] } | CanonicalProphecyValid S₂ s.2.2 ps } ⊆
        S₂.ValidInternalExecs (s.2.2.map Prod.fst) := by
      rintro _ ⟨⟨l, hl_ne⟩, ⟨hlen, τ₂, hτ₂, hmatch⟩, rfl⟩
      refine ⟨by simpa using hlen, ?_⟩
      have hne_z : (s.2.2.map Prod.fst).zip l ≠ [] := by
        intro h0
        have hlen0 := congrArg List.length h0
        simp [hlen] at hlen0
        exact hvp.1 hlen0
      have hpos : 0 < s.2.2.length := List.length_pos_of_ne_nil hvp.1
      refine ⟨hne_z, ?_, fun k hk => ?_⟩
      · have h0 : ((s.2.2.map Prod.fst).zip l)[0]'(by simp [hlen]; exact hpos) = τ₂ 0 := by
          rw [List.getElem_zip, List.getElem_map]
          exact (hmatch 0 hpos).symm
        simpa [h0] using hτ₂.1.1
      · have hk' : k + 1 < s.2.2.length := by
          simp only [List.length_zip, List.length_map, hlen] at hk
          omega
        have h1 : ((s.2.2.map Prod.fst).zip l)[k]'(Nat.lt_of_succ_lt hk) = τ₂ k := by
          rw [List.getElem_zip, List.getElem_map]
          exact (hmatch k (Nat.lt_of_succ_lt hk')).symm
        have h2 : ((s.2.2.map Prod.fst).zip l)[k + 1]'hk = τ₂ (k + 1) := by
          rw [List.getElem_zip, List.getElem_map]
          exact (hmatch (k + 1) hk').symm
        simpa [h1, h2] using hτ₂.1.2 k
    exact (hfin_execs.subset hsub).of_finite_image (Subtype.val_injective.injOn)
  backward s s' ps' hs hstep hval' := by
    obtain ⟨hvp, _⟩ := canonicalHistory_reachable_inv S₁ hs
    rcases hstep with hnext | hstut
    · obtain ⟨_, hhstep⟩ := hnext
      change s'.2.2 = s.2.2 ++ [(s'.1, s'.2.1)] at hhstep
      obtain ⟨hlen', τ₂, hτ₂, hmatch'⟩ := hval'
      set l := ps'.1.dropLast
      set i₂' := ps'.1.getLast ps'.2
      have hsplit : l ++ [i₂'] = ps'.1 := List.dropLast_append_getLast ps'.2
      have hl_len : l.length = s.2.2.length := by
        have h1 : (l ++ [i₂']).length = (s.2.2 ++ [(s'.1, s'.2.1)]).length := by
          rw [hsplit, hlen', hhstep]
        simp at h1
        exact h1
      have hl_ne : l ≠ [] := by
        intro h0
        have : s.2.2.length = 0 := by rw [← hl_len, h0]; rfl
        exact hvp.1 (List.eq_nil_of_length_eq_zero this)
      refine ⟨⟨l, hl_ne⟩, ⟨hl_len, τ₂, hτ₂, fun k hk => ?_⟩, ?_, ?_⟩
      · have hk' : k < s'.2.2.length := by rw [hhstep]; simp; omega
        have hm := hmatch' k hk'
        have heq_h : s'.2.2[k]'hk' = s.2.2[k]'hk := by
          simp only [hhstep]
          exact List.getElem_append_left hk
        have heq_p : ps'.1[k]'(by omega) = l[k]'(by omega) := by
          simp only [← hsplit]
          exact List.getElem_append_left (by omega)
        simpa [heq_h, heq_p] using hm
      · intro heq
        have hlen_eq := congrArg List.length heq
        rw [hhstep] at hlen_eq
        simp at hlen_eq
      · intro _
        exact ⟨i₂', hsplit.symm⟩
    · subst hstut
      refine ⟨ps', hval', fun _ => rfl, fun heq => ?_⟩
      have hlen_eq := congrArg List.length heq
      simp at hlen_eq

/-- Exact trace equivalence of the canonical history + prophecy extension `S₁^{H,P}` with `S₁`. -/
theorem canonicalHistoryProphecy_behE_eq {I₁ I₂ : Type}
    (S₁ : Spec E I₁) (S₂ : Spec E I₂)
    (hMC : S₁.MachineClosed) (hFIN : S₂.HasFIN)
    (hLock : ImplementsLockstep S₁ S₂) :
    (AddProphecy (AddHistory S₁ (canonicalHistory S₁))
      (canonicalProphecy S₁ S₂ hMC hFIN hLock)).BehE = S₁.BehE := by
  rw [addProphecy_behE_eq, addHistory_behE_eq]

/-- Stuttering-closed trace equivalence of the canonical history + prophecy extension with `S₁`. -/
theorem canonicalHistoryProphecy_stutterBehE_eq {I₁ I₂ : Type}
    (S₁ : Spec E I₁) (S₂ : Spec E I₂)
    (hMC : S₁.MachineClosed) (hFIN : S₂.HasFIN)
    (hLock : ImplementsLockstep S₁ S₂) :
    (AddProphecy (AddHistory S₁ (canonicalHistory S₁))
      (canonicalProphecy S₁ S₂ hMC hFIN hLock)).StutterBehE = S₁.StutterBehE := by
  rw [addProphecy_stutterBehE_eq, addHistory_stutterBehE_eq]

end PNP.AL91HistoryProphecyVarCore
