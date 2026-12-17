/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import PNP.ImbsKR17ProgressSpaceCore
import PNP.ImbsKR17ConfusionGraphPrimitives

/-!
# Confusion-Graph Space Lower Bound (`Lemmas 6–10` and `Theorem 3`)

Formalization of the lower-bound half of:
- Damien Imbs, Petr Kuznetsov, and Thibault Rieutord,
  *Progress-Space Tradeoffs in Single-Writer Memory Implementations*,
  arXiv:1709.01879v2 (primary full-proof source) / *OPODIS 2017*, LIPIcs Vol. 95, pp. 9:1–9:16,
  `https://doi.org/10.4230/LIPIcs.OPODIS.2017.9`.

## Contents

1. **Confusion Predicates and Graph Characterization (`Lemmas 6–8`):**
   - `Confused`: indistinguishability of `P`, tight cardinality `|S| + |P| = n + 1`, two-register
     choice for `Π \ P`, and covering of all strict subsets of `S`.
   - `confused_cond4_iff_connected` (**Lemma 6**): equivalence between Condition 4 and
     connectedness across all nonempty partitions `(S₁, S₂)` of `S`.
   - `confused_shrink_proc` (**Lemma 7**): identifying a unique-cover register `r_c` and
     transferring its sole coverer `p_c` into `P`.
   - `confused_grow_reg` (**Lemma 8**): expanding `S` by one uncovered register while shrinking `P`
     by one process, stated for non-strict `P ⊆ Finset.univ` (`[ImbsKR17-E2]`).
2. **Solo and Hidden Execution Primitives:**
   - Fresh-value solo covering (`solo_until_cover_outside_fresh`) and `{p, p_c}` hidden stepping
     (`hidden_until_poised_outside`, `[ImbsKR17-P2-2]`).
3. **Base Case, Inductive Growth, and Lower Bounds (`Lemmas 9–10`, `Theorem 3`):**
   - `confused_base_pair` (**Lemma 9**): comparison-based two-process initial confusion on two
     registers (`2 ≤ n`, `[ImbsKR17-E3]`).
   - `confused_inductive_step` (**Lemma 10**): inductive growth of `|S|` incorporating all
     covering-swap and `z = r''` memory-commutation repairs (`[ImbsKR17-E4]`, `[ImbsKR17-E5]`).
   - `two_obstruction_free_space_lb` (**Theorem 3**): `n + 1 ≤ m` MWMR registers for any
     `2`-obstruction-free (and `2`-lock-free) comparison-based SWMR implementation (`2 ≤ n`),
     together with the `n ≤ m` lower bound for `1`-obstruction-freedom / `1`-lock-freedom and
     concrete `Figure 1` and `(1, 2)` verification witnesses.
-/

set_option autoImplicit false

namespace PNP.ImbsKR17ConfusionSpaceLBTheorem

open PNP.IRT22AnonElectionModelCore
open PNP.ChenWei16RegisterModelCore
open PNP.ImbsKR17ProgressSpaceCore
open PNP.ImbsKR17ConfusionGraphPrimitives

/-! ## Section 3: Base Pair, Inductive Growth, and Progress-Space Lower Bounds -/

-- Single-process `WritesOnlyIn A {r_cov}` schedule overwritten by a poised writer `q ≠ p_hid`
-- yields `(Finset.univ.erase p_hid)`-indistinguishability without exposing internal `isHiddenAux`.
private theorem writesOnlyIn_singleton_overwrite_indist {n m : ℕ} {Val S V : Type}
    (A : SWMRAlgo m Val S V) (C : MWMRCfg n m S V) (p_hid q : Fin n) (r_cov : Fin m)
    (hpq : p_hid ≠ q) (η : List (SchedStep n Val))
    (honly : ScheduleOnlyOn {p_hid} η) (hwo : WritesOnlyIn A {r_cov} C η)
    (hpw_q : PoisedWrite A q r_cov C) :
    ValidSchedFrom A C [⟨q, none⟩] ∧
    ValidSchedFrom A (runMWMR A C η) [⟨q, none⟩] ∧
    ConfigIndist (Finset.univ.erase p_hid)
      (runMWMR A C [⟨q, none⟩]) (runMWMR A C (η ++ [⟨q, none⟩])) := by
  obtain ⟨hni_q, w_q, cont_q, hst_q⟩ := hpw_q
  have hproc_q : (runMWMR A C η).proc q = C.proc q :=
    runMWMR_proc_not_mem A C fun act ha heq =>
      hpq ((Finset.mem_singleton.1 (honly act ha)).symm.trans heq)
  have hni_q' : A.isIdle ((runMWMR A C η).proc q) = false := by rw [hproc_q]; exact hni_q
  have hst_q' : A.step ((runMWMR A C η).proc q) = .memOp r_cov (.write w_q) cont_q := by
    rw [hproc_q]; exact hst_q
  refine ⟨⟨by simp [stepEnabled, hni_q], trivial⟩, ⟨by simp [stepEnabled, hni_q'], trivial⟩, ?_⟩
  rw [runMWMR_append]
  have hstep1 := stepMWMR_memOp_eq_applyRW A C q r_cov (.write w_q) cont_q hni_q hst_q
  have hstep2 := stepMWMR_memOp_eq_applyRW A (runMWMR A C η) q r_cov (.write w_q) cont_q hni_q' hst_q'
  refine ⟨funext fun r => ?_, fun s hs => ?_⟩
  · change (stepMWMR A C ⟨q, none⟩).mem r = (stepMWMR A (runMWMR A C η) ⟨q, none⟩).mem r
    rw [hstep1.1, hstep2.1]
    by_cases hr : r = r_cov
    · subst hr; simp [applyRW, Function.update_self]
    · simp only [Function.update_of_ne hr]
      exact (writesOnlyIn_mem_outside A {r_cov} C η hwo (fun h => hr (Finset.mem_singleton.1 h))).symm
  · change (stepMWMR A C ⟨q, none⟩).proc s = (stepMWMR A (runMWMR A C η) ⟨q, none⟩).proc s
    by_cases hsq : s = q
    · subst hsq; rw [hstep1.2, hstep2.2]; simp [applyRW]
    · rw [stepMWMR_proc_ne A C ⟨q, none⟩ hsq,
        stepMWMR_proc_ne A (runMWMR A C η) ⟨q, none⟩ hsq]
      symm
      exact runMWMR_proc_not_mem A C fun act ha heq =>
        (Finset.mem_erase.1 hs).1 (heq ▸ Finset.mem_singleton.1 (honly act ha))

-- Transfer `ConfigIndist (Finset.univ.erase p')` after `P`-only valid steps from `E₁` to `E₂`.
private theorem configIndist_transfer_Ponly {n m : ℕ} {Val S V : Type}
    (A : SWMRAlgo m Val S V) (P : Finset (Fin n)) (p' : Fin n)
    {E₁ E₂ : MWMRCfg n m S V} (hindE : ConfigIndist P E₁ E₂)
    {δ₁ δ₂ : List (SchedStep n Val)} (h1 : ScheduleOnlyOn P δ₁) (h2 : ScheduleOnlyOn P δ₂)
    (hv1 : ValidSchedFrom A E₁ δ₁) (hv2 : ValidSchedFrom A E₁ δ₂)
    (hind_out : ConfigIndist (Finset.univ.erase p') (runMWMR A E₁ δ₁) (runMWMR A E₁ δ₂)) :
    ValidSchedFrom A E₂ δ₁ ∧ ValidSchedFrom A E₂ δ₂ ∧
    ConfigIndist (Finset.univ.erase p') (runMWMR A E₂ δ₁) (runMWMR A E₂ δ₂) := by
  have hS1 := obs1_only_on_indist A (D := {E₁, E₂}) (fun _ hx _ hy => by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact ConfigIndist.refl _ _
    · exact hindE
    · exact hindE.symm
    · exact ConfigIndist.refl _ _) (Or.inl rfl) h1 hv1
  have hS2 := obs1_only_on_indist A (D := {E₁, E₂}) (fun _ hx _ hy => by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact ConfigIndist.refl _ _
    · exact hindE
    · exact hindE.symm
    · exact ConfigIndist.refl _ _) (Or.inl rfl) h2 hv2
  have hv1' : ValidSchedFrom A E₂ δ₁ := hS1.1 E₂ (Or.inr rfl)
  have hv2' : ValidSchedFrom A E₂ δ₂ := hS2.1 E₂ (Or.inr rfl)
  have hP1 : ConfigIndist P (runMWMR A E₁ δ₁) (runMWMR A E₂ δ₁) :=
    hS1.2 _ ⟨E₁, Or.inl rfl, rfl⟩ _ ⟨E₂, Or.inr rfl, rfl⟩
  have hP2 : ConfigIndist P (runMWMR A E₁ δ₂) (runMWMR A E₂ δ₂) :=
    hS2.2 _ ⟨E₁, Or.inl rfl, rfl⟩ _ ⟨E₂, Or.inr rfl, rfl⟩
  refine ⟨hv1', hv2', ⟨hP1.1.symm.trans (hind_out.1.trans hP2.1), fun s hs => ?_⟩⟩
  by_cases hsP : s ∈ P
  · exact (hP1.2 s hsP).symm.trans ((hind_out.2 s hs).trans (hP2.2 s hsP))
  · have hns1 : ∀ act ∈ δ₁, act.proc ≠ s := fun act ha heq => hsP (heq ▸ h1 act ha)
    have hns2 : ∀ act ∈ δ₂, act.proc ≠ s := fun act ha heq => hsP (heq ▸ h2 act ha)
    rw [runMWMR_proc_not_mem A E₂ hns1, runMWMR_proc_not_mem A E₂ hns2]

/-- **1-Obstruction-Free Register Lower Bound (`one_obstruction_free_space_lb`, `[4]` / `§5`):**
Any `n`-process `1`-obstruction-free SWMR implementation satisfying `HasReadingMapFor n`
requires at least `n` MWMR registers when `2 ≤ n` (no comparison-based assumption needed). -/
theorem one_obstruction_free_space_lb {n m : ℕ} {S V : Type} (A : SWMRAlgo m ℕ S V)
    (ids : Fin n → ℕ) (hinj : Function.Injective ids) (hsafe : HasReadingMapFor n A)
    (h1of : KObstructionFree 1 n m A) (hn2 : 2 ≤ n) : n ≤ m := by
  by_contra hlt
  have hm_lt : m < n := Nat.lt_of_not_ge hlt
  have hcov_step : ∀ k ≤ m, ∃ α : List (SchedStep n ℕ), ∃ Q : Finset (Fin n), ∃ R : Finset (Fin m),
      Q.card = k ∧ R.card = k ∧ ValidSchedFrom A (initMWMRCfg A ids) α ∧
      Cover A R Q (runMWMR A (initMWMRCfg A ids) α) := by
    intro k hk
    induction k with
    | zero => exact ⟨[], ∅, ∅, rfl, rfl, trivial, fun _ h => absurd h (Finset.notMem_empty _)⟩
    | succ k ih =>
        obtain ⟨α, Q, R, hQ, hR, hval, hcov⟩ := ih (Nat.le_of_succ_le hk)
        have hQ_lt : Q.card < (Finset.univ : Finset (Fin n)).card := by
          rw [Finset.card_univ, Fintype.card_fin, hQ]; omega
        obtain ⟨p, hp_univ, hpQ⟩ := Finset.exists_mem_notMem_of_card_lt_card hQ_lt
        have _ := hp_univ
        obtain ⟨β, honly_β, hval_β, _, r', hr', hpw'⟩ :=
          solo_until_first_cover_outside_for A ids hinj hsafe h1of hn2 p hval hpQ hcov
        refine ⟨α ++ β, insert p Q, insert r' R, Finset.card_insert_of_notMem hpQ ▸ congrArg (· + 1) hQ,
          Finset.card_insert_of_notMem hr' ▸ congrArg (· + 1) hR,
          (validSchedFrom_append A _ α β).2 ⟨hval, hval_β⟩, fun r hr => ?_⟩
        rcases Finset.mem_insert.1 hr with rfl | hrR
        · exact ⟨p, Finset.mem_insert_self _ _, hpw'⟩
        · obtain ⟨q, hqQ, hpw_q⟩ := hcov r hrR
          have hqp : q ≠ p := fun heq => hpQ (heq ▸ hqQ)
          have hproc_q : (runMWMR A (initMWMRCfg A ids) (α ++ β)).proc q =
              (runMWMR A (initMWMRCfg A ids) α).proc q := by
            rw [runMWMR_append]
            exact runMWMR_proc_not_mem A _ fun act ha heq =>
              hqp (heq ▸ Finset.mem_singleton.1 (honly_β act ha))
          exact ⟨q, Finset.mem_insert_of_mem hqQ, by simpa [PoisedWrite, hproc_q] using hpw_q⟩
  obtain ⟨α, Q, R, hQ, hR, hval, hcov⟩ := hcov_step m le_rfl
  have hR_univ : R = Finset.univ := Finset.eq_univ_of_card R (by simpa using hR)
  have hQ_lt : Q.card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin, hQ]; exact hm_lt
  obtain ⟨p, _, hpQ⟩ := Finset.exists_mem_notMem_of_card_lt_card hQ_lt
  obtain ⟨_, _, _, _, r', hr', _⟩ :=
    solo_until_first_cover_outside_for A ids hinj hsafe h1of hn2 p hval hpQ (hR_univ ▸ hcov)
  exact hr' (Finset.mem_univ r')

/-- **1-Lock-Free Register Lower Bound (`one_lock_free_space_lb`, `§5`):** Any `n`-process
`1`-lock-free SWMR implementation satisfying `HasReadingMapFor n` requires at least `n` MWMR
registers (`2 ≤ n`). -/
theorem one_lock_free_space_lb {n m : ℕ} {S V : Type} (A : SWMRAlgo m ℕ S V)
    (ids : Fin n → ℕ) (hinj : Function.Injective ids) (hsafe : HasReadingMapFor n A)
    (h1lf : KLockFree 1 n m A) (hn2 : 2 ≤ n) : n ≤ m :=
  one_obstruction_free_space_lb A ids hinj hsafe (kLockFree_to_kObstructionFree h1lf) hn2

private theorem stepEnabled_iff_actionKind_ne_noop {n m : ℕ} {Val S V : Type}
    (A : SWMRAlgo m Val S V) (C : MWMRCfg n m S V) (act : SchedStep n Val) :
    stepEnabled A C act = true ↔ actionKindOf A C act ≠ .noop := by
  unfold stepEnabled actionKindOf
  cases act.op? <;> cases A.isIdle (C.proc act.proc)
  · simp only [ne_eq]
    cases A.step (C.proc act.proc) with
    | memOp _ op _ => cases op <;> simp
    | localStep _ => simp
    | returnOp _ _ => simp
  · simp
  · simp
  · simp

private theorem poisedWrite_iff_actionKind {n m : ℕ} {Val S V : Type}
    (A : SWMRAlgo m Val S V) (p : Fin n) (r : Fin m) (C : MWMRCfg n m S V) :
    PoisedWrite A p r C ↔ actionKindOf A C ⟨p, none⟩ = .memWrite r := by
  unfold PoisedWrite actionKindOf
  cases hid : A.isIdle (C.proc p)
  · simp only [true_and]
    cases hst : A.step (C.proc p) with
    | memOp reg op cont =>
        cases op with
        | read => simp
        | write w =>
            simp only [ActionKind.memWrite.injEq]
            constructor
            · rintro ⟨w', cont', h⟩; cases h; rfl
            · rintro rfl; exact ⟨w, cont, rfl⟩
    | localStep _ => simp
    | returnOp _ _ => simp
  · simp

private theorem actionTrace_solo_transfer {n m : ℕ} {Val S V : Type}
    (A : SWMRAlgo m Val S V) (C₁ C₂ : MWMRCfg n m S V) (p₁ p₂ : Fin n)
    (ops : List (Option (SWMROp Val)))
    (hval₁ : ValidSchedFrom A C₁ (ops.map (fun o => ⟨p₁, o⟩)))
    (htr : actionTraceFrom A C₁ ((ops ++ [none]).map (fun o => ⟨p₁, o⟩)) =
      actionTraceFrom A C₂ ((ops ++ [none]).map (fun o => ⟨p₂, o⟩))) :
    ValidSchedFrom A C₂ (ops.map (fun o => ⟨p₂, o⟩)) ∧
    actionKindOf A (runMWMR A C₁ (ops.map (fun o => ⟨p₁, o⟩))) ⟨p₁, none⟩ =
      actionKindOf A (runMWMR A C₂ (ops.map (fun o => ⟨p₂, o⟩))) ⟨p₂, none⟩ := by
  induction ops generalizing C₁ C₂ with
  | nil =>
      simp only [List.nil_append, List.map_singleton, actionTraceFrom, List.cons.injEq] at htr
      exact ⟨trivial, htr.1⟩
  | cons o ops ih =>
      simp only [List.cons_append, List.map_cons, actionTraceFrom, List.cons.injEq] at htr
      obtain ⟨hen₁, hval₁'⟩ := hval₁
      have hne₁ : actionKindOf A C₁ ⟨p₁, o⟩ ≠ .noop :=
        (stepEnabled_iff_actionKind_ne_noop A C₁ ⟨p₁, o⟩).1 hen₁
      have hen₂ : stepEnabled A C₂ ⟨p₂, o⟩ = true :=
        (stepEnabled_iff_actionKind_ne_noop A C₂ ⟨p₂, o⟩).2 (htr.1 ▸ hne₁)
      obtain ⟨hval₂', hlast⟩ :=
        ih (stepMWMR A C₁ ⟨p₁, o⟩) (stepMWMR A C₂ ⟨p₂, o⟩) hval₁' htr.2
      exact ⟨⟨hen₂, hval₂'⟩, hlast⟩

/-- **Lemma 9 (`confused_base_pair`, `[ImbsKR17-E3]`):** For any `2 ≤ n` and comparison-based
`2`-obstruction-free (in particular `1`-obstruction-free) algorithm satisfying
`HasReadingMapFor n`, there exist a process `p₁`, two distinct registers `{r₁, r₂}`, and a pair
of reachable configurations forming `Confused A ids (Finset.univ.erase p₁) {r₁, r₂} D`. -/
theorem confused_base_pair {n m : ℕ} {S V : Type} (A : SWMRAlgo m ℕ S V)
    (ids : Fin n → ℕ) (hinj : Function.Injective ids) (cb : CompBased A)
    (hsafe : HasReadingMapFor n A) (h2of : KObstructionFree 2 n m A) (hn2 : 2 ≤ n) :
    ∃ (p₁ : Fin n) (r₁ r₂ : Fin m) (D : Set (MWMRCfg n m S V)),
      r₁ ≠ r₂ ∧ Confused A ids (Finset.univ.erase p₁) {r₁, r₂} D := by
  classical
  have h1of : KObstructionFree 1 n m A := kObstructionFree_mono (by decide : 1 ≤ 2) h2of
  let p₁ : Fin n := ⟨0, by omega⟩
  let p₂ : Fin n := ⟨1, by omega⟩
  have hp12 : p₁ ≠ p₂ := fun h => by
    have hv : (p₁ : Fin n).val = (p₂ : Fin n).val := congrArg Fin.val h
    simp [p₁, p₂] at hv
  let C_init := initMWMRCfg A ids
  have hp1_n0 : p₁ ∉ (∅ : Finset (Fin n)) := Finset.notMem_empty _
  have hcov0 : Cover A (∅ : Finset (Fin m)) ∅ C_init := fun _ h => absurd h (Finset.notMem_empty _)
  obtain ⟨β₁, honly_β₁, hval_β₁, hwo_β₁, r₁, _, hpw_p1_1⟩ :=
    solo_until_first_cover_outside_for A ids hinj hsafe h1of hn2 p₁ (α₀ := []) trivial hp1_n0 hcov0
  let ops : List (Option (SWMROp ℕ)) := β₁.map SchedStep.op?
  have hα₁_eq : ops.map (fun o => ⟨p₁, o⟩) = β₁ := by
    have hmap : ∀ (l : List (SchedStep n ℕ)), (∀ act ∈ l, act.proc = p₁) →
        (l.map SchedStep.op?).map (fun o => ⟨p₁, o⟩) = l := by
      intro l hl
      induction l with
      | nil => rfl
      | cons a l ih =>
          simp only [List.map_cons]
          congr 1
          · cases a; exact congrArg (fun p => SchedStep.mk p _) (hl ⟨_, _⟩ List.mem_cons_self).symm
          · exact ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    exact hmap β₁ fun act ha => Finset.mem_singleton.1 (honly_β₁ act ha)
  let α₂ : List (SchedStep n ℕ) := ops.map (fun o => ⟨p₂, o⟩)
  have honly_α₂ : ScheduleOnlyOn {p₂} α₂ := by
    intro act ha
    obtain ⟨o, _, rfl⟩ := List.mem_map.1 ha
    exact Finset.mem_singleton_self p₂
  have hsame := compBased_solo_same_trace cb ids p₁ p₂ (ops ++ [none])
  obtain ⟨hval_α₂_init, hkind_eq⟩ := actionTrace_solo_transfer A C_init C_init p₁ p₂ ops
    (by simpa [hα₁_eq, C_init, runMWMR] using hval_β₁) hsame
  have hpw_p2_init : PoisedWrite A p₂ r₁ (runMWMR A C_init α₂) := by
    rw [poisedWrite_iff_actionKind, ← hkind_eq, hα₁_eq]
    exact (poisedWrite_iff_actionKind A p₁ r₁ _).1 (by simpa [C_init] using hpw_p1_1)
  let C₁ := runMWMR A C_init β₁
  have hind_p2 : ConfigIndist {p₂} C_init C₁ := by
    refine ⟨funext fun r => ?_, fun q hq => ?_⟩
    · exact (writesOnlyIn_mem_outside A ∅ C_init β₁ hwo_β₁ (Finset.notMem_empty r)).symm
    · rw [Finset.mem_singleton.1 hq]
      symm
      exact runMWMR_proc_not_mem A C_init fun act ha heq =>
        hp12 ((Finset.mem_singleton.1 (honly_β₁ act ha)).symm.trans heq)
  have htr_α₂ := obs1_only_on_indist A (D := {C_init, C₁}) (fun _ hx _ hy => by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact ConfigIndist.refl _ _
    · exact hind_p2
    · exact hind_p2.symm
    · exact ConfigIndist.refl _ _) (Or.inl rfl) honly_α₂ hval_α₂_init
  have hval_α₂ : ValidSchedFrom A C₁ α₂ := htr_α₂.1 C₁ (Or.inr rfl)
  let C := runMWMR A C₁ α₂
  have hpw_p2_C : PoisedWrite A p₂ r₁ C := by
    have hp := (htr_α₂.2 _ ⟨C_init, Or.inl rfl, rfl⟩ _ ⟨C₁, Or.inr rfl, rfl⟩).2 p₂
      (Finset.mem_singleton_self p₂)
    simpa [PoisedWrite, C, hp] using hpw_p2_init
  have hpw_p1_C : PoisedWrite A p₁ r₁ C := by
    have hp : C.proc p₁ = C₁.proc p₁ :=
      runMWMR_proc_not_mem A C₁ fun act ha heq =>
        hp12.symm ((Finset.mem_singleton.1 (honly_α₂ act ha)).symm.trans heq)
    simpa [PoisedWrite, hp] using hpw_p1_1
  have hα_0 : ValidSchedFrom A C_init (β₁ ++ α₂) :=
    (validSchedFrom_append A C_init β₁ α₂).2 ⟨hval_β₁, hval_α₂⟩
  have hp1_np2 : p₁ ∉ ({p₂} : Finset (Fin n)) := fun h => hp12 (Finset.mem_singleton.1 h)
  have hcov_r1 : Cover A {r₁} ({p₂} : Finset (Fin n)) C := fun r hr => by
    rw [Finset.mem_singleton.1 hr]; exact ⟨p₂, Finset.mem_singleton_self p₂, hpw_p2_C⟩
  obtain ⟨γ₁, honly_γ₁, hval_γ₁, hwo_γ₁, r₂, hr₂_ne, hpw_p1_γ⟩ :=
    solo_until_first_cover_outside_for A ids hinj hsafe h1of hn2 p₁ hα_0 hp1_np2
      (by simpa [C, C₁, C_init, runMWMR_append] using hcov_r1)
  have hC_eq : runMWMR A (initMWMRCfg A ids) (β₁ ++ α₂) = C := by
    simp [C, C₁, C_init, runMWMR_append]
  have hval_γ₁' : ValidSchedFrom A C γ₁ := hC_eq ▸ hval_γ₁
  have hwo_γ₁' : WritesOnlyIn A {r₁} C γ₁ := hC_eq ▸ hwo_γ₁
  have hr12 : r₁ ≠ r₂ := fun h => hr₂_ne (h ▸ Finset.mem_singleton_self r₁)
  obtain ⟨hv_b, hv_a1, hind_ba⟩ :=
    writesOnlyIn_singleton_overwrite_indist A C p₁ p₂ r₁ hp12 γ₁ honly_γ₁ hwo_γ₁' hpw_p2_C
  let C_a := runMWMR A C (γ₁ ++ [⟨p₂, none⟩])
  let C_b := runMWMR A C [⟨p₂, none⟩]
  have hpw_p1_a : PoisedWrite A p₁ r₂ C_a := by
    have hproc : C_a.proc p₁ = (runMWMR A C γ₁).proc p₁ := by
      dsimp only [C_a]; rw [runMWMR_append]
      exact stepMWMR_proc_ne A _ ⟨p₂, none⟩ hp12
    simpa [PoisedWrite, hproc, C, C₁, C_init, runMWMR_append] using hpw_p1_γ
  have hpw_p1_b : PoisedWrite A p₁ r₁ C_b := by
    have hproc : C_b.proc p₁ = C.proc p₁ := stepMWMR_proc_ne A C ⟨p₂, none⟩ hp12
    simpa [PoisedWrite, hproc] using hpw_p1_C
  refine ⟨p₁, r₁, r₂, {C_a, C_b}, hr12, ?_⟩
  refine ⟨⟨C_a, Or.inl rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro X (rfl | rfl)
    · exact ⟨β₁ ++ α₂ ++ (γ₁ ++ [⟨p₂, none⟩]),
        (validSchedFrom_append A C_init _ _).2
          ⟨hα_0, hC_eq.symm ▸ (validSchedFrom_append A C γ₁ [⟨p₂, none⟩]).2 ⟨hval_γ₁', hv_a1⟩⟩,
        by simp [C_a, C, C₁, C_init, runMWMR_append]⟩
    · exact ⟨β₁ ++ α₂ ++ [⟨p₂, none⟩],
        (validSchedFrom_append A C_init _ _).2 ⟨hα_0, hC_eq.symm ▸ hv_b⟩,
        by simp [C_b, C, C₁, C_init, runMWMR_append]⟩
  · rintro X (rfl | rfl) Y (rfl | rfl)
    · exact ConfigIndist.refl _ _
    · exact hind_ba.symm
    · exact hind_ba
    · exact ConfigIndist.refl _ _
  · rw [Finset.card_pair hr12, Finset.card_erase_of_mem (Finset.mem_univ p₁),
      Finset.card_univ, Fintype.card_fin]
    omega
  · intro q hq
    have hqp1 : q = p₁ := by
      by_contra hne; exact hq (Finset.mem_erase.2 ⟨hne, Finset.mem_univ q⟩)
    subst hqp1
    refine ⟨r₁, Finset.mem_insert_self _ _, r₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
      hr12, ?_⟩
    rintro X (rfl | rfl)
    · exact Or.inr ⟨hpw_p1_a, C_b, Or.inr rfl, hind_ba.symm, hpw_p1_b⟩
    · exact Or.inl ⟨hpw_p1_b, C_a, Or.inl rfl, hind_ba, hpw_p1_a⟩
  · intro R hR
    have hne : R ≠ {r₁, r₂} := hR.ne
    have hsub : R ⊆ {r₁, r₂} := hR.subset
    by_cases hr1R : r₁ ∈ R
    · have hr2nR : r₂ ∉ R := fun hr2R => hne (Finset.Subset.antisymm hsub (fun x hx => by
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact hr1R
        · rw [Finset.mem_singleton.1 hx]; exact hr2R))
      refine ⟨C_b, Or.inr rfl, fun r hr => ?_⟩
      rcases Finset.mem_insert.1 (hsub hr) with rfl | h'
      · exact ⟨p₁, Finset.mem_sdiff.2 ⟨Finset.mem_univ p₁, Finset.notMem_erase p₁ _⟩, hpw_p1_b⟩
      · exact absurd (Finset.mem_singleton.1 h' ▸ hr) hr2nR
    · refine ⟨C_a, Or.inl rfl, fun r hr => ?_⟩
      rcases Finset.mem_insert.1 (hsub hr) with rfl | h'
      · exact absurd hr hr1R
      · rw [Finset.mem_singleton.1 h']
        exact ⟨p₁, Finset.mem_sdiff.2 ⟨Finset.mem_univ p₁, Finset.notMem_erase p₁ _⟩, hpw_p1_a⟩

-- Stepping `soloNext` preserves `mem` and writes nothing whenever `q` is not poised to write.
private theorem soloNext_writesOnly_of_not_poised {n m : ℕ} {S V : Type}
    (A : SWMRAlgo m ℕ S V) (C : MWMRCfg n m S V) (q : Fin n) (v : ℕ)
    (hnp : ∀ r, ¬ PoisedWrite A q r C) :
    WritesOnlyIn A ∅ C [soloNext A q v C] ∧ (stepMWMR A C (soloNext A q v C)).mem = C.mem := by
  dsimp only [soloNext]
  cases hid : A.isIdle (C.proc q)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold WritesOnlyIn stepMWMR; simp only [hid]
    cases hst : A.step (C.proc q) with
    | memOp reg op cont =>
        cases op with
        | read => exact ⟨⟨trivial, trivial⟩, by simp [baseAtomicStep, applyRW]⟩
        | write w => exact absurd ⟨hid, w, cont, hst⟩ (hnp reg)
    | localStep _ => exact ⟨⟨trivial, trivial⟩, by simp⟩
    | returnOp _ _ => exact ⟨⟨trivial, trivial⟩, by simp⟩
  · simp only [↓reduceIte]
    exact ⟨⟨trivial, trivial⟩, by simp [stepMWMR, hid]⟩

private theorem writesOnlyIn_singleton_from_poised {n m : ℕ} {S V : Type}
    (A : SWMRAlgo m ℕ S V) (C : MWMRCfg n m S V) (q : Fin n) (r₀ : Fin m)
    (hpw : PoisedWrite A q r₀ C) :
    WritesOnlyIn A {r₀} C [⟨q, none⟩] := by
  obtain ⟨hni, _, _, hst⟩ := hpw
  exact writesOnlyIn_singleton_none A {r₀} C q hni fun r w cont hr => by
    rw [hst] at hr; cases hr; exact Finset.mem_singleton_self r₀

private theorem soloNextList_add {n m : ℕ} {S V : Type} (A : SWMRAlgo m ℕ S V)
    (p : Fin n) (vf : ℕ) (C : MWMRCfg n m S V) (a b : ℕ) :
    soloNextList A p vf C (a + b) =
      soloNextList A p vf C a ++ soloNextList A p vf (runMWMR A C (soloNextList A p vf C a)) b := by
  induction b with
  | zero => simp [soloNextList]
  | succ b ih =>
      rw [← Nat.add_assoc, soloNextList, soloNextList, ih, ← List.append_assoc, runMWMR_append]

private theorem soloNextList_writesOnly_empty {n m : ℕ} {S V : Type} (A : SWMRAlgo m ℕ S V)
    (q : Fin n) (vf : ℕ) (C : MWMRCfg n m S V) (d : ℕ)
    (hnp : ∀ j < d, ∀ r, ¬ PoisedWrite A q r (runMWMR A C (soloNextList A q vf C j))) :
    WritesOnlyIn A ∅ C (soloNextList A q vf C d) := by
  induction d with
  | zero => exact trivial
  | succ d ih =>
      rw [show d + 1 = d + 1 from rfl, soloNextList, writesOnlyIn_append]
      exact ⟨ih fun j hj => hnp j (Nat.lt_succ_of_lt hj),
        (soloNext_writesOnly_of_not_poised A _ q vf (hnp d (Nat.lt_succ_self d))).1⟩

-- Run `q` solo from `C_target` avoiding `v_avoid` until `PoisedWrite A q x`, using `Z` where
-- `Finset.univ.erase q` covers `Finset.univ.erase x` and `ConfigIndist {q} Z C_target`.
private theorem solo_to_reg_fresh_of_indist {n m : ℕ} {S V : Type}
    (A : SWMRAlgo m ℕ S V) (ids : Fin n → ℕ) (hinj : Function.Injective ids)
    (hsafe : HasReadingMapFor n A) (h1of : KObstructionFree 1 n m A) (hn2 : 2 ≤ n)
    {α_Z : List (SchedStep n ℕ)} (hα_Z : ValidSchedFrom A (initMWMRCfg A ids) α_Z)
    {C_target : MWMRCfg n m S V} (q : Fin n) (x : Fin m) {Q : Finset (Fin n)} (hqQ : q ∉ Q)
    (hind : ConfigIndist {q} (runMWMR A (initMWMRCfg A ids) α_Z) C_target)
    (hcov : Cover A (Finset.univ.erase x) Q (runMWMR A (initMWMRCfg A ids) α_Z))
    (v_avoid : ℕ) :
    ∃ σ : List (SchedStep n ℕ), ScheduleOnlyOn {q} σ ∧ ValidSchedFrom A C_target σ ∧
      (∀ act ∈ σ, act.op? ≠ some (.write v_avoid)) ∧
      PoisedWrite A q x (runMWMR A C_target σ) := by
  let Z := runMWMR A (initMWMRCfg A ids) α_Z
  let vf := maxWriteVal α_Z + v_avoid + 1
  have hvf_α : ∀ act ∈ α_Z, act.op? ≠ some (.write vf) := fun act ha heq => by
    have := write_val_le_maxWriteVal α_Z ha heq; omega
  obtain ⟨k, _, _, r', hr', hpw_Z⟩ := solo_until_cover_outside_fresh A ids hinj hsafe h1of hn2 q
    hα_Z vf hvf_α hqQ hcov
  have hrx : r' = x := by
    by_contra hne; exact hr' (Finset.mem_erase.2 ⟨hne, Finset.mem_univ r'⟩)
  subst hrx
  let σ := soloNextList A q vf Z k
  have hprops := soloNextList_props A q vf Z k
  have htr := obs1_only_on_indist A (D := {Z, C_target}) (fun _ ha _ hb => by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact ConfigIndist.refl _ _
    · exact hind
    · exact hind.symm
    · exact ConfigIndist.refl _ _) (Or.inl rfl) hprops.2.1 hprops.2.2.1
  refine ⟨σ, hprops.2.1, htr.1 C_target (Or.inr rfl), fun act ha heq => ?_, ?_⟩
  · rcases hprops.2.2.2 act ha with h_none | h_write
    · rw [h_none] at heq; cases heq
    · have hwf : vf = v_avoid := by simpa [h_write] using heq
      dsimp only [vf] at hwf; omega
  · have hqeq := (htr.2 _ ⟨Z, Or.inl rfl, rfl⟩ _ ⟨C_target, Or.inr rfl, rfl⟩).2 q
      (Finset.mem_singleton_self q)
    simpa [PoisedWrite, hqeq, σ, Z, runMWMR_append] using hpw_Z

-- Merge two disjoint-from-`{q}` covers into `Cover A (Finset.univ.erase x) (Finset.univ.erase q)`.
private theorem cover_erase_of_two {n m : ℕ} {Val S V : Type} {A : SWMRAlgo m Val S V}
    {x : Fin m} {q : Fin n} {R₁ R₂ : Finset (Fin m)} {Q₁ Q₂ : Finset (Fin n)}
    {C : MWMRCfg n m S V} (h1 : Cover A R₁ Q₁ C) (h2 : Cover A R₂ Q₂ C)
    (hq1 : q ∉ Q₁) (hq2 : q ∉ Q₂) (hsub : Finset.univ.erase x ⊆ R₁ ∪ R₂) :
    Cover A (Finset.univ.erase x) (Finset.univ.erase q) C := fun r hr => by
  rcases Finset.mem_union.1 (hsub hr) with hr1 | hr2
  · obtain ⟨p, hp, hpw⟩ := h1 r hr1
    exact ⟨p, Finset.mem_erase.2 ⟨fun h => hq1 (h ▸ hp), Finset.mem_univ p⟩, hpw⟩
  · obtain ⟨p, hp, hpw⟩ := h2 r hr2
    exact ⟨p, Finset.mem_erase.2 ⟨fun h => hq2 (h ▸ hp), Finset.mem_univ p⟩, hpw⟩

-- Cover `(Finset.univ \ S_reg) ∪ {r_s}` by `P` from `C₀ ∈ D` via a `P`-only schedule `α`.
private theorem cover_outside_via_P {n : ℕ} {S V : Type} (A : SWMRAlgo n ℕ S V)
    (ids : Fin n → ℕ) (hinj : Function.Injective ids) (hsafe : HasReadingMapFor n A)
    (h1of : KObstructionFree 1 n n A) (hn2 : 2 ≤ n)
    {P : Finset (Fin n)} {S_reg : Finset (Fin n)} {D : Set (MWMRCfg n n S V)}
    (hconf : Confused A ids P S_reg D) (hS_ge2 : 2 ≤ S_reg.card) :
    ∃ C₀ ∈ D, ∃ α : List (SchedStep n ℕ), ∃ p ∈ P, ∃ r_p ∈ S_reg,
      ScheduleOnlyOn P α ∧ ValidSchedFrom A C₀ α ∧
      PoisedWrite A p r_p (runMWMR A C₀ α) ∧
      Cover A (Finset.univ \ S_reg) (P.erase p) (runMWMR A C₀ α) := by
  classical
  have hS_ne : S_reg.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨r_s, hr_s⟩ := hS_ne
  obtain ⟨_, hreach, _, hcard, _, hcond4⟩ := hconf
  obtain ⟨C₀, hC₀, hcov₀⟩ := hcond4 (S_reg.erase r_s) (Finset.erase_ssubset hr_s)
  obtain ⟨α₀, hα₀, hC₀_eq⟩ := hreach C₀ hC₀
  have hstep : ∀ k ≤ P.card, ∃ (Q : Finset (Fin n)) (R_all : Finset (Fin n))
      (α : List (SchedStep n ℕ)),
      Q ⊆ P ∧ Q.card = k ∧ S_reg.erase r_s ⊆ R_all ∧
      R_all.card = (S_reg.erase r_s).card + k ∧
      ScheduleOnlyOn P α ∧ ValidSchedFrom A C₀ α ∧
      Cover A R_all ((Finset.univ \ P) ∪ Q) (runMWMR A C₀ α) ∧
      Cover A (R_all \ S_reg.erase r_s) Q (runMWMR A C₀ α) := by
    intro k hk
    induction k with
    | zero =>
        exact ⟨∅, S_reg.erase r_s, [], Finset.empty_subset _, rfl, Finset.Subset.refl _, rfl,
          fun _ h => (by cases h), trivial, by simpa [runMWMR] using hcov₀,
          fun _ h => absurd h (by simp)⟩
    | succ k ih =>
        obtain ⟨Q, R_all, α, hQP, hQcard, hsubR, hRcard, honlyα, hvalα, hcovAll, hcovQ⟩ :=
          ih (Nat.le_of_succ_le hk)
        have hsdiff_pos : 0 < (P \ Q).card := by rw [Finset.card_sdiff_of_subset hQP]; omega
        obtain ⟨q, hq_mem⟩ := Finset.card_pos.1 hsdiff_pos
        obtain ⟨hqP, hqQ⟩ := Finset.mem_sdiff.1 hq_mem
        have hq_not_U : q ∉ (Finset.univ \ P) ∪ Q := fun h =>
          (Finset.mem_union.1 h).elim (fun h1 => (Finset.mem_sdiff.1 h1).2 hqP) hqQ
        have hα_full := (validSchedFrom_append A (initMWMRCfg A ids) α₀ α).2 ⟨hα₀, hC₀_eq ▸ hvalα⟩
        obtain ⟨β, honly_β, hval_β, _, r', hr', hpw'⟩ :=
          solo_until_first_cover_outside_for A ids hinj hsafe h1of hn2 q hα_full hq_not_U
            (by simpa [hC₀_eq, runMWMR_append] using hcovAll)
        have hproc_other : ∀ s, s ≠ q → (runMWMR A C₀ (α ++ β)).proc s = (runMWMR A C₀ α).proc s := by
          intro s hsq
          rw [runMWMR_append]
          exact runMWMR_proc_not_mem A _ fun act ha heq =>
            hsq (heq ▸ Finset.mem_singleton.1 (honly_β act ha))
        have hval_next : ValidSchedFrom A C₀ (α ++ β) :=
          (validSchedFrom_append A C₀ α β).2 ⟨hvalα, by simpa [hC₀_eq, runMWMR_append] using hval_β⟩
        have hpw'_C₀ : PoisedWrite A q r' (runMWMR A C₀ (α ++ β)) := by
          simpa [hC₀_eq, runMWMR_append] using hpw'
        refine ⟨insert q Q, insert r' R_all, α ++ β,
          Finset.insert_subset_iff.2 ⟨hqP, hQP⟩, Finset.card_insert_of_notMem hqQ ▸ congrArg (· + 1) hQcard,
          Finset.Subset.trans hsubR (Finset.subset_insert _ _),
          Finset.card_insert_of_notMem hr' ▸ congrArg (· + 1) hRcard,
          fun act ha => (List.mem_append.1 ha).elim (honlyα act)
            (fun h => (Finset.mem_singleton.1 (honly_β act h)) ▸ hqP),
          hval_next, fun r hr => ?_, fun r hr => ?_⟩
        · rcases Finset.mem_insert.1 hr with rfl | hrR
          · exact ⟨q, Finset.mem_union_right _ (Finset.mem_insert_self _ _), hpw'_C₀⟩
          · obtain ⟨s, hs, hpw_s⟩ := hcovAll r hrR
            have hsq : s ≠ q := fun heq => hq_not_U (heq ▸ hs)
            exact ⟨s, Finset.mem_union.2 ((Finset.mem_union.1 hs).elim Or.inl
              (fun h => Or.inr (Finset.mem_insert_of_mem h))),
              by simpa [PoisedWrite, hproc_other s hsq] using hpw_s⟩
        · simp only [Finset.mem_sdiff, Finset.mem_insert] at hr
          rcases hr with ⟨rfl | hrR, hrn⟩
          · exact ⟨q, Finset.mem_insert_self _ _, hpw'_C₀⟩
          · obtain ⟨s, hs, hpw_s⟩ := hcovQ r (Finset.mem_sdiff.2 ⟨hrR, hrn⟩)
            have hsq : s ≠ q := fun heq => hqQ (heq ▸ hs)
            exact ⟨s, Finset.mem_insert_of_mem hs, by simpa [PoisedWrite, hproc_other s hsq] using hpw_s⟩
  obtain ⟨Q, R_all, α, hQP, hQcard, _, hRcard, honlyα, hvalα, _, hcovQ⟩ := hstep P.card le_rfl
  have hQeq : Q = P := Finset.eq_of_subset_of_card_le hQP (by omega)
  have hR_univ : R_all = Finset.univ := Finset.eq_univ_of_card R_all (by
    rw [hRcard, Finset.card_erase_of_mem hr_s]
    have hpos : 1 ≤ S_reg.card := Finset.card_pos.2 ⟨r_s, hr_s⟩
    rw [Fintype.card_fin]; omega)
  rw [hQeq, hR_univ] at hcovQ
  obtain ⟨p, hpP, hpw_p⟩ := hcovQ r_s (Finset.mem_sdiff.2
    ⟨Finset.mem_univ r_s, Finset.notMem_erase r_s S_reg⟩)
  refine ⟨C₀, hC₀, α, p, hpP, r_s, hr_s, honlyα, hvalα, hpw_p, fun r hr => ?_⟩
  have hrm : r ∈ Finset.univ \ S_reg.erase r_s := by
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_erase, true_and] at hr ⊢
    exact fun h => hr h.2
  obtain ⟨q, hqP, hpw_q⟩ := hcovQ r hrm
  have hqp : q ≠ p := fun heq => by
    have := poisedWrite_unique_reg hpw_q (heq ▸ hpw_p)
    exact (Finset.mem_sdiff.1 hr).2 (this ▸ hr_s)
  exact ⟨q, Finset.mem_erase.2 ⟨hqp, hqP⟩, hpw_q⟩

private structure IndPhase2Res {n : ℕ} {S V : Type} (A : SWMRAlgo n ℕ S V)
    (ids : Fin n → ℕ) (P S_reg : Finset (Fin n)) where
  p : Fin n
  p' : Fin n
  p_c : Fin n
  hpP : p ∈ P
  hp'P : p' ∈ P
  hp_ne_p' : p ≠ p'
  hpc_nP : p_c ∉ P
  r : Fin n
  r' : Fin n
  r'' : Fin n
  hrS : r ∈ S_reg
  hr'nS : r' ∉ S_reg
  hr''_ne_r : r'' ≠ r
  E : MWMRCfg n n S V
  E_ref : MWMRCfg n n S V
  α_E : List (SchedStep n ℕ)
  hα_E_val : ValidSchedFrom A (initMWMRCfg A ids) α_E
  hE_eq : E = runMWMR A (initMWMRCfg A ids) α_E
  hind_E : ConfigIndist P E_ref E
  E_conf : Set (MWMRCfg n n S V)
  E_conf' : Set (MWMRCfg n n S V)
  hconf : Confused A ids P S_reg E_conf
  hconf' : Confused A ids P (insert r' (S_reg.erase r)) E_conf'
  hE_ref : E_ref ∈ E_conf
  hE_mem : E ∈ E_conf'
  hset_all : SetIndist (E_conf ∪ E_conf') P
  hpw_p' : PoisedWrite A p' r'' E
  hcov_out : Cover A ((Finset.univ \ S_reg).erase r') ((P.erase p).erase p') E
  η_tail : List (SchedStep n ℕ)
  hη_only : ScheduleOnlyOn {p'} η_tail
  hη_val : ValidSchedFrom A (stepMWMR A E ⟨p', none⟩) η_tail
  hη_wo : WritesOnlyIn A ∅ (stepMWMR A E ⟨p', none⟩) η_tail
  hpw_p'_end : PoisedWrite A p' r (runMWMR A E (⟨p', none⟩ :: η_tail))

private theorem confused_inductive_phase2 {n : ℕ} {S V : Type} (A : SWMRAlgo n ℕ S V)
    (ids : Fin n → ℕ) (hinj : Function.Injective ids) (hsafe : HasReadingMapFor n A)
    (h2of : KObstructionFree 2 n n A) (hn2 : 2 ≤ n)
    {P S_reg : Finset (Fin n)} {D : Set (MWMRCfg n n S V)}
    (hconf : Confused A ids P S_reg D) (hS_ge2 : 2 ≤ S_reg.card) (_hS_ss : S_reg ⊂ Finset.univ) :
    Nonempty (IndPhase2Res A ids P S_reg) := by
  classical
  have h1of : KObstructionFree 1 n n A := kObstructionFree_mono (by decide : 1 ≤ 2) h2of
  obtain ⟨C₀, hC₀, α, p, hpP, r_p, hrpS, honlyα, hvalα, hpw_p, hcovα⟩ :=
    cover_outside_via_P A ids hinj hsafe h1of hn2 hconf hS_ge2
  let D₁ := imageRun A D α
  have hconf₁ : Confused A ids P S_reg D₁ := Confused.of_onlyOn hconf hC₀ honlyα hvalα
  let C₁ := runMWMR A C₀ α
  have hC₁_D₁ : C₁ ∈ D₁ := ⟨C₀, hC₀, rfl⟩
  have hP_ss : P ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, fun heq => by
    have := hconf.2.2.2.1; rw [heq, Finset.card_univ, Fintype.card_fin] at this; omega⟩
  obtain ⟨p_c, hpc_mem, r, hrS, hshr⟩ := confused_shrink_proc hconf₁ hP_ss
  have hpc_nP : p_c ∉ P := (Finset.mem_sdiff.1 hpc_mem).2
  have hpc_ne_p : p ≠ p_c := fun h => hpc_nP (h ▸ hpP)
  obtain ⟨u₁, hu1S, u₂, hu2S, hu12, hD₁_pc⟩ := hconf₁.2.2.2.2.1 p_c hpc_nP
  have hrc_ex : ∃ r_c ∈ S_reg.erase r, ∃ C' ∈ D₁, ConfigIndist (Finset.univ.erase p_c) C₁ C' ∧
      PoisedWrite A p_c r_c C' := by
    rcases hD₁_pc C₁ hC₁_D₁ with ⟨h1, X', hX', hi, h2⟩ | ⟨h2, X', hX', hi, h1⟩
    · by_cases hu1r : u₁ = r
      · exact ⟨u₂, Finset.mem_erase.2 ⟨fun h => hu12 (hu1r.trans h.symm), hu2S⟩, X', hX', hi, h2⟩
      · exact ⟨u₁, Finset.mem_erase.2 ⟨hu1r, hu1S⟩, C₁, hC₁_D₁, ConfigIndist.refl _ _, h1⟩
    · by_cases hu2r : u₂ = r
      · exact ⟨u₁, Finset.mem_erase.2 ⟨fun h => hu12 (h.trans hu2r.symm), hu1S⟩, X', hX', hi, h1⟩
      · exact ⟨u₂, Finset.mem_erase.2 ⟨hu2r, hu2S⟩, C₁, hC₁_D₁, ConfigIndist.refl _ _, h2⟩
  obtain ⟨r_c, hrcS', C', hC'_D₁, hind_C1C', hpw_pc_C'⟩ := hrc_ex
  obtain ⟨D', hD'_sub, hC'_D', hconf'⟩ := hshr C' hC'_D₁
  obtain ⟨α_C', hα_C'_val, hC'_eq⟩ := hconf₁.2.1 C' hC'_D₁
  have hP_sub_epc : P ⊆ Finset.univ.erase p_c := fun q hq =>
    Finset.mem_erase.2 ⟨fun h => hpc_nP (h ▸ hq), Finset.mem_univ q⟩
  have hcov_C'_out : Cover A (Finset.univ \ S_reg) (P.erase p) C' :=
    hcovα.of_proc_eq fun q hq => hind_C1C'.2 q (hP_sub_epc (Finset.mem_erase.1 hq).2)
  have hp_cover_S : ∀ β₀, ScheduleOnlyOn {p, p_c} β₀ → ValidSchedFrom A C' β₀ →
      IsHiddenIn A (Finset.univ.erase p_c) C' β₀ → ∀ r₀ ∈ S_reg, ∀ va,
      ∃ σ, ScheduleOnlyOn {p} σ ∧ ValidSchedFrom A (runMWMR A C' β₀) σ ∧
        (∀ act ∈ σ, act.op? ≠ some (.write va)) ∧
        PoisedWrite A p r₀ (runMWMR A (runMWMR A C' β₀) σ) := by
    intro β₀ hβ₀_only hβ₀_val hβ₀_hid r₀ hr₀S va
    let β₀p := projSched (Finset.univ.erase p_c) β₀
    have hβ₀p_only : ScheduleOnlyOn {p} β₀p := fun act ha => by
      have ha' := List.mem_filter.1 ha
      rcases Finset.mem_insert.1 (hβ₀_only act ha'.1) with hp_a | hpc_a
      · exact hp_a ▸ Finset.mem_singleton_self p
      · exfalso
        have hmem := of_decide_eq_true ha'.2
        rw [Finset.mem_singleton.1 hpc_a] at hmem
        exact Finset.notMem_erase p_c Finset.univ hmem
    have hβ₀_obs := obs2_hidden_indist A (D := {C'}) (P := Finset.univ.erase p_c)
      (fun _ hx _ hy => by rcases hx with rfl; rcases hy with rfl; exact ConfigIndist.refl _ _)
      rfl hβ₀_val hβ₀_hid
    have hind_β₀ : ConfigIndist (Finset.univ.erase p_c) (runMWMR A C' β₀p) (runMWMR A C' β₀) :=
      hβ₀_obs.2 _ (Or.inl ⟨C', rfl, rfl⟩) _ (Or.inr rfl)
    obtain ⟨X₀, hX₀_D₁, hcov_X₀⟩ := hconf₁.2.2.2.2.2 (S_reg.erase r₀) (Finset.erase_ssubset hr₀S)
    obtain ⟨α_X₀, hα_X₀_val, hX₀_eq⟩ := hconf₁.2.1 X₀ hX₀_D₁
    have hP_only_β₀p : ScheduleOnlyOn P β₀p := fun act ha =>
      (Finset.mem_singleton.1 (hβ₀p_only act ha)) ▸ hpP
    have hβ₀p_X₀ := obs1_only_on_indist A hconf₁.2.2.1 hC'_D₁ hP_only_β₀p (hβ₀_obs.1 C' rfl)
    have hval_X₀_proj : ValidSchedFrom A (initMWMRCfg A ids) (α_X₀ ++ β₀p) :=
      (validSchedFrom_append A _ α_X₀ β₀p).2 ⟨hα_X₀_val, hX₀_eq ▸ hβ₀p_X₀.1 X₀ hX₀_D₁⟩
    let Z₀ := runMWMR A X₀ β₀p
    have hZ₀_eq : Z₀ = runMWMR A (initMWMRCfg A ids) (α_X₀ ++ β₀p) := by
      simp [Z₀, hX₀_eq, runMWMR_append]
    have hcov_Z₀_out : Cover A (Finset.univ \ S_reg) (P.erase p) Z₀ := by
      refine (Cover.of_proc_eq (C := C') (C' := X₀) hcov_C'_out fun q hq => ?_).of_proc_eq fun q hq => ?_
      · exact hconf₁.2.2.1 C' hC'_D₁ X₀ hX₀_D₁ |>.2 q (Finset.mem_erase.1 hq).2
      · symm; exact runMWMR_proc_not_mem A X₀ fun act ha heq =>
          (Finset.mem_erase.1 hq).1 (heq ▸ Finset.mem_singleton.1 (hβ₀p_only act ha))
    have hcov_Z₀_in : Cover A (S_reg.erase r₀) (Finset.univ \ P) Z₀ :=
      hcov_X₀.of_proc_eq fun q hq => (runMWMR_proc_not_mem A X₀ fun act ha heq => by
        rw [← heq] at hq
        exact (Finset.mem_sdiff.1 hq).2 (by rw [Finset.mem_singleton.1 (hβ₀p_only act ha)]; exact hpP)).symm
    have hcov_Z₀ : Cover A (Finset.univ.erase r₀) (Finset.univ.erase p) Z₀ :=
      cover_erase_of_two hcov_Z₀_in hcov_Z₀_out (fun h => (Finset.mem_sdiff.1 h).2 hpP)
        (Finset.notMem_erase p P) fun x hx => by
          by_cases hxS : x ∈ S_reg
          · exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hx).1, hxS⟩)
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hxS⟩)
    have hind_Z₀_C' : ConfigIndist {p} Z₀ (runMWMR A C' β₀) := by
      have hP1 : ConfigIndist P Z₀ (runMWMR A C' β₀p) :=
        hβ₀p_X₀.2 _ ⟨X₀, hX₀_D₁, rfl⟩ _ ⟨C', hC'_D₁, rfl⟩
      exact (hP1.mono (Finset.singleton_subset_iff.2 hpP)).trans
        (hind_β₀.mono (Finset.singleton_subset_iff.2 (hP_sub_epc hpP)))
    exact solo_to_reg_fresh_of_indist A ids hinj hsafe h1of hn2 hval_X₀_proj
      p r₀ (Q := Finset.univ.erase p) (Finset.notMem_erase p Finset.univ)
      (by simpa [hZ₀_eq] using hind_Z₀_C') (by simpa [hZ₀_eq] using hcov_Z₀) va
  obtain ⟨β, hβ_only, hβ_val, hβ_hid, r', hr'nS, hpw_pc_β⟩ :=
    hidden_until_poised_outside A ids hinj hsafe h2of hn2 hα_C'_val S_reg p p_c hpc_ne_p
      (by simpa [hC'_eq] using hp_cover_S)
  have hβ_val' : ValidSchedFrom A C' β := by simpa [hC'_eq] using hβ_val
  have hpw_pc_β' : PoisedWrite A p_c r' (runMWMR A C' β) := by
    simpa [hC'_eq, runMWMR_append] using hpw_pc_β
  let β_p := projSched (Finset.univ.erase p_c) β
  have hβp_only_p : ScheduleOnlyOn {p} β_p := fun act ha => by
    have ha' := List.mem_filter.1 ha
    rcases Finset.mem_insert.1 (hβ_only act ha'.1) with hp_a | hpc_a
    · exact hp_a ▸ Finset.mem_singleton_self p
    · exfalso
      have hm := of_decide_eq_true ha'.2
      rw [Finset.mem_singleton.1 hpc_a] at hm
      exact Finset.notMem_erase p_c Finset.univ hm
  have hβp_only_P : ScheduleOnlyOn P β_p := fun act ha =>
    (Finset.mem_singleton.1 (hβp_only_p act ha)) ▸ hpP
  have hβ_only_ins : ScheduleOnlyOn (insert p_c P) β := fun act ha =>
    (Finset.mem_insert.1 (hβ_only act ha)).elim
      (fun h => h ▸ Finset.mem_insert_of_mem hpP) (fun h => (Finset.mem_singleton.1 h) ▸ Finset.mem_insert_self _ _)
  have hβp_only_ins : ScheduleOnlyOn (insert p_c P) β_p := fun act ha =>
    Finset.mem_insert_of_mem (hβp_only_P act ha)
  have hβ_obs := obs2_hidden_indist A (D := {C'}) (P := Finset.univ.erase p_c)
    (fun _ hx _ hy => by rcases hx with rfl; rcases hy with rfl; exact ConfigIndist.refl _ _)
    rfl hβ_val' (hC'_eq ▸ hβ_hid)
  have hβp_val : ValidSchedFrom A C' β_p := hβ_obs.1 C' rfl
  let C_αβ := runMWMR A C' β
  let C_αβ_p := runMWMR A C' β_p
  have hind_βp_β : ConfigIndist (Finset.univ.erase p_c) C_αβ_p C_αβ :=
    hβ_obs.2 _ (Or.inl ⟨C', rfl, rfl⟩) _ (Or.inr rfl)
  have hpw_pc_βp : PoisedWrite A p_c r_c C_αβ_p := by
    have hpc_eq : C_αβ_p.proc p_c = C'.proc p_c :=
      runMWMR_proc_not_mem A C' fun act ha heq =>
        hpc_ne_p ((Finset.mem_singleton.1 (hβp_only_p act ha)).symm.trans heq)
    simpa [PoisedWrite, hpc_eq] using hpw_pc_C'
  have hconf_βp : Confused A ids P S_reg (imageRun A D₁ β_p) :=
    Confused.of_onlyOn hconf₁ hC'_D₁ hβp_only_P hβp_val
  have hconf_grow : Confused A ids P (insert r' (S_reg.erase r)) (imageRun A D' β_p ∪ imageRun A D' β) := by
    simpa [Finset.erase_insert hpc_nP] using
      confused_grow_reg hconf' hC'_D' (Finset.mem_insert_self p_c P) hrcS'
        (fun h => hr'nS (Finset.erase_subset _ _ h)) hβp_only_ins hβ_only_ins hβp_val hβ_val'
        hind_βp_β hpw_pc_βp hpw_pc_β'
  have hβ_out_cov : Cover A (Finset.univ \ S_reg) (P.erase p) C_αβ := by
    refine (Cover.of_proc_eq (C := C') (C' := C_αβ_p) hcov_C'_out fun q hq => ?_).of_proc_eq
      fun q hq => ?_
    · symm; exact runMWMR_proc_not_mem A C' fun act ha heq =>
        (Finset.mem_erase.1 hq).1 (heq.symm.trans (Finset.mem_singleton.1 (hβp_only_p act ha)))
    · exact (hind_βp_β.mono hP_sub_epc).2 q (Finset.mem_erase.1 hq).2
  obtain ⟨p', hp'P_er, hpw_p'_0⟩ := hβ_out_cov r' (Finset.mem_sdiff.2 ⟨Finset.mem_univ r', hr'nS⟩)
  have hp'P : p' ∈ P := (Finset.mem_erase.1 hp'P_er).2
  have hp_ne_p' : p ≠ p' := (Finset.mem_erase.1 hp'P_er).1.symm
  have hcov_out_0 : Cover A ((Finset.univ \ S_reg).erase r') ((P.erase p).erase p') C_αβ := by
    intro x hx
    obtain ⟨q, hq, hpw⟩ := hβ_out_cov x (Finset.mem_erase.1 hx).2
    have hqp' : q ≠ p' := fun heq => (Finset.mem_erase.1 hx).1 (poisedWrite_unique_reg hpw (heq ▸ hpw_p'_0))
    exact ⟨q, Finset.mem_erase.2 ⟨hqp', hq⟩, hpw⟩
  have hset_mid : SetIndist (imageRun A D₁ β_p ∪ (imageRun A D' β_p ∪ imageRun A D' β)) P := by
    have h1 := (obs1_only_on_indist A hconf₁.2.2.1 hC'_D₁ hβp_only_P hβp_val).2
    have h2 := (obs1_only_on_indist A hconf'.2.2.1 hC'_D' hβ_only_ins hβ_val').2
    have hCβ_img1 : C_αβ_p ∈ imageRun A D₁ β_p := ⟨C', hC'_D₁, rfl⟩
    have hCβ_img2 : C_αβ ∈ imageRun A D' β := ⟨C', hC'_D', rfl⟩
    have hind_midP : ConfigIndist P C_αβ_p C_αβ := hind_βp_β.mono hP_sub_epc
    have each_to_C : ∀ X ∈ imageRun A D₁ β_p ∪ (imageRun A D' β_p ∪ imageRun A D' β),
        ConfigIndist P X C_αβ := by
      rintro X (hX1 | (hX2 | hX3))
      · exact (h1 X hX1 C_αβ_p hCβ_img1).trans hind_midP
      · exact (h1 X (let ⟨Y, hY, hy⟩ := hX2; ⟨Y, hD'_sub hY, hy⟩) C_αβ_p hCβ_img1).trans hind_midP
      · exact (h2 X hX3 C_αβ hCβ_img2).mono (Finset.subset_insert p_c P)
    intro X hX Y hY; exact (each_to_C X hX).trans (each_to_C Y hY).symm
  -- Step A: `p` runs solo from `C_αβ` to cover `r_c ∈ S_reg.erase r`.
  obtain ⟨X_A, hXA_mem, hcov_XA⟩ := hconf_βp.2.2.2.2.2 (S_reg.erase r_c)
    (Finset.erase_ssubset (Finset.erase_subset _ _ hrcS'))
  obtain ⟨α_XA, hα_XA_val, hXA_eq⟩ := hconf_βp.2.1 X_A hXA_mem
  have hcov_XA_out : Cover A (Finset.univ \ S_reg) (P.erase p) X_A :=
    hβ_out_cov.of_proc_eq fun q hq =>
      ((hset_mid _ (Or.inl hXA_mem) _ (Or.inr (Or.inr ⟨C', hC'_D', rfl⟩))).2 q
        (Finset.mem_erase.1 hq).2).symm
  have hcov_XA_full : Cover A (Finset.univ.erase r_c) (Finset.univ.erase p) X_A :=
    cover_erase_of_two hcov_XA hcov_XA_out (fun h => (Finset.mem_sdiff.1 h).2 hpP)
      (Finset.notMem_erase p P) fun x hx => by
        by_cases hxS : x ∈ S_reg
        · exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hx).1, hxS⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hxS⟩)
  have hind_XA_Cαβ : ConfigIndist {p} X_A C_αβ :=
    (hset_mid X_A (Or.inl hXA_mem) C_αβ (Or.inr (Or.inr ⟨C', hC'_D', rfl⟩))).mono
      (Finset.singleton_subset_iff.2 hpP)
  obtain ⟨γ_p, hγp_only, hγp_val, _, hpw_p_rc⟩ :=
    solo_to_reg_fresh_of_indist A ids hinj hsafe h1of hn2 hα_XA_val
      p r_c (Q := Finset.univ.erase p) (Finset.notMem_erase p Finset.univ)
      (by simpa [hXA_eq] using hind_XA_Cαβ) (by simpa [hXA_eq] using hcov_XA_full) 0
  have hγp_only_P : ScheduleOnlyOn P γ_p := fun act ha =>
    (Finset.mem_singleton.1 (hγp_only act ha)) ▸ hpP
  let C₁' := runMWMR A C_αβ γ_p
  have hα_Cαβ : ValidSchedFrom A (initMWMRCfg A ids) (α_C' ++ β) :=
    (validSchedFrom_append A _ α_C' β).2 ⟨hα_C'_val, hC'_eq ▸ hβ_val'⟩
  have hC₁'_val : ValidSchedFrom A (initMWMRCfg A ids) (α_C' ++ β ++ γ_p) :=
    (validSchedFrom_append A _ (α_C' ++ β) γ_p).2
      ⟨hα_Cαβ, by simpa [C_αβ, hC'_eq, runMWMR_append] using hγp_val⟩
  have hC₁'_eq : C₁' = runMWMR A (initMWMRCfg A ids) (α_C' ++ β ++ γ_p) := by
    simp [C₁', C_αβ, hC'_eq, runMWMR_append]
  -- Step B: from `C₁'`, `p'` runs solo via `soloNextList` to cover `r`.
  have hconf_D'β : Confused A ids (insert p_c P) (S_reg.erase r) (imageRun A D' β) :=
    Confused.of_onlyOn hconf' hC'_D' hβ_only_ins hβ_val'
  obtain ⟨Z₀, hZ₀_mem, hcov_Z₀⟩ := hconf_D'β.2.2.2.2.2 ((S_reg.erase r).erase r_c)
    (Finset.erase_ssubset hrcS')
  have hγp_only_ins : ScheduleOnlyOn (insert p_c P) γ_p := fun act ha =>
    Finset.mem_insert_of_mem (hγp_only_P act ha)
  have htr_Z₀ := obs1_only_on_indist A hconf_D'β.2.2.1 ⟨C', hC'_D', rfl⟩ hγp_only_ins hγp_val
  let Z₁ := runMWMR A Z₀ γ_p
  obtain ⟨α_Z₀, hα_Z₀_val, hZ₀_eq⟩ := hconf_D'β.2.1 Z₀ hZ₀_mem
  have hZ₁_val : ValidSchedFrom A (initMWMRCfg A ids) (α_Z₀ ++ γ_p) :=
    (validSchedFrom_append A _ α_Z₀ γ_p).2 ⟨hα_Z₀_val, hZ₀_eq ▸ htr_Z₀.1 Z₀ hZ₀_mem⟩
  have hZ₁_eq : Z₁ = runMWMR A (initMWMRCfg A ids) (α_Z₀ ++ γ_p) := by
    simp [Z₁, hZ₀_eq, runMWMR_append]
  have hind_Z₁_C₁' : ConfigIndist (insert p_c P) Z₁ C₁' :=
    htr_Z₀.2 _ ⟨Z₀, hZ₀_mem, rfl⟩ _ ⟨C_αβ, ⟨C', hC'_D', rfl⟩, rfl⟩
  have hcov_Z₁ : Cover A (Finset.univ.erase r) (Finset.univ.erase p') Z₁ := by
    have h1 : Cover A ((S_reg.erase r).erase r_c) (Finset.univ \ insert p_c P) Z₁ :=
      hcov_Z₀.of_proc_eq fun q hq => (runMWMR_proc_not_mem A Z₀ fun act ha heq => by
        rw [← heq] at hq; exact (Finset.mem_sdiff.1 hq).2 (hγp_only_ins act ha)).symm
    have h2 : Cover A {r_c, r'} {p, p_c} Z₁ := fun x hx => by
      rcases Finset.mem_insert.1 hx with rfl | hx'
      · exact ⟨p, Finset.mem_insert_self _ _,
          by simpa [PoisedWrite, hind_Z₁_C₁'.2 p (Finset.mem_insert_of_mem hpP)] using hpw_p_rc⟩
      · rw [Finset.mem_singleton.1 hx']
        have hpc_Z1 : Z₁.proc p_c = C_αβ.proc p_c := by
          have := hind_Z₁_C₁'.2 p_c (Finset.mem_insert_self p_c P)
          have hnc : C₁'.proc p_c = C_αβ.proc p_c :=
            runMWMR_proc_not_mem A C_αβ fun act ha heq =>
              hpc_ne_p ((Finset.mem_singleton.1 (hγp_only act ha)).symm.trans heq)
          exact this.trans hnc
        exact ⟨p_c, Finset.mem_insert_of_mem (Finset.mem_singleton_self p_c),
          by simpa [PoisedWrite, hpc_Z1] using hpw_pc_β'⟩
    have h3 : Cover A ((Finset.univ \ S_reg).erase r') ((P.erase p).erase p') Z₁ :=
      hcov_out_0.of_proc_eq fun q hq => by
        have hq1 : Z₁.proc q = C₁'.proc q :=
          hind_Z₁_C₁'.2 q (Finset.mem_insert_of_mem (Finset.mem_erase.1 (Finset.mem_erase.1 hq).2).2)
        have hq2 : C₁'.proc q = C_αβ.proc q :=
          runMWMR_proc_not_mem A C_αβ fun act ha heq =>
            (Finset.mem_erase.1 (Finset.mem_erase.1 hq).2).1
              (heq.symm.trans (Finset.mem_singleton.1 (hγp_only act ha)))
        exact (hq1.trans hq2).symm
    have hp'_n1 : p' ∉ Finset.univ \ insert p_c P := fun h =>
      (Finset.mem_sdiff.1 h).2 (Finset.mem_insert_of_mem hp'P)
    have hp'_n2 : p' ∉ ({p, p_c} : Finset (Fin n)) := fun h => by
      rcases Finset.mem_insert.1 h with heq | heq
      · exact hp_ne_p' heq.symm
      · exact hpc_nP ((Finset.mem_singleton.1 heq) ▸ hp'P)
    exact cover_erase_of_two (R₁ := ((S_reg.erase r).erase r_c) ∪ {r_c, r'})
      (Q₁ := (Finset.univ \ insert p_c P) ∪ {p, p_c}) (fun x hx => by
        rcases Finset.mem_union.1 hx with h1x | h2x
        · obtain ⟨q, hq, hpw⟩ := h1 x h1x; exact ⟨q, Finset.mem_union_left _ hq, hpw⟩
        · obtain ⟨q, hq, hpw⟩ := h2 x h2x; exact ⟨q, Finset.mem_union_right _ hq, hpw⟩)
      h3 (fun h => (Finset.mem_union.1 h).elim hp'_n1 hp'_n2) (Finset.notMem_erase p' _) fun x hx => by
        by_cases hxr' : x = r'
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [hxr']))
        · by_cases hxrc : x = r_c
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [hxrc]))
          · by_cases hxS : x ∈ S_reg
            · exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_erase.2 ⟨hxrc, Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hx).1, hxS⟩⟩))
            · exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hxr', Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hxS⟩⟩)
  let vf := maxWriteVal (α_Z₀ ++ γ_p) + 1
  have hvf : ∀ act ∈ α_Z₀ ++ γ_p, act.op? ≠ some (.write vf) := fun act ha heq => by
    have := write_val_le_maxWriteVal _ ha heq; omega
  obtain ⟨k_r, hwo_kr, hno_r, r_hit, hr_hit_n, hpw_Z₁_r⟩ :=
    solo_until_cover_outside_fresh A ids hinj hsafe h1of hn2 p' hZ₁_val vf hvf
      (Finset.notMem_erase p' _) (hZ₁_eq ▸ hcov_Z₁)
  have hr_eq : r_hit = r := by
    by_contra hne; exact hr_hit_n (Finset.mem_erase.2 ⟨hne, Finset.mem_univ r_hit⟩)
  have hpw_Z₁_r' : PoisedWrite A p' r (runMWMR A Z₁ (soloNextList A p' vf Z₁ k_r)) := by
    rw [runMWMR_append, ← hZ₁_eq] at hpw_Z₁_r
    exact hr_eq ▸ hpw_Z₁_r
  let σ_p' := soloNextList A p' vf Z₁ k_r
  have hσ_props := soloNextList_props A p' vf Z₁ k_r
  have hσ_C₁' : ScheduleOnlyOn {p'} σ_p' ∧ ValidSchedFrom A C₁' σ_p' ∧
      PoisedWrite A p' r (runMWMR A C₁' σ_p') := by
    have hindp : ConfigIndist {p'} Z₁ C₁' :=
      hind_Z₁_C₁'.mono (Finset.singleton_subset_iff.2 (Finset.mem_insert_of_mem hp'P))
    have htr := obs1_only_on_indist A (D := {Z₁, C₁'}) (fun _ ha _ hb => by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact ConfigIndist.refl _ _
      · exact hindp
      · exact hindp.symm
      · exact ConfigIndist.refl _ _) (Or.inl rfl) hσ_props.2.1 hσ_props.2.2.1
    have hpeq := (htr.2 _ ⟨Z₁, Or.inl rfl, rfl⟩ _ ⟨C₁', Or.inr rfl, rfl⟩).2 p' (Finset.mem_singleton_self p')
    exact ⟨hσ_props.2.1, htr.1 C₁' (Or.inr rfl), by simpa [PoisedWrite, hpeq, σ_p'] using hpw_Z₁_r'⟩
  let goodLast : ℕ → Prop := fun j => ∃ w ≠ r, PoisedWrite A p' w (runMWMR A C₁' (σ_p'.take j))
  have h0_mem : 0 ∈ (Finset.range k_r).filter goodLast := by
    have hk_pos : 0 < k_r := by
      by_contra hk0
      have hkz : k_r = 0 := Nat.eq_zero_of_not_pos hk0
      have hpw0 : PoisedWrite A p' r' C₁' := by
        have hproc : C₁'.proc p' = C_αβ.proc p' := runMWMR_proc_not_mem A C_αβ fun act ha heq =>
          hp_ne_p' ((Finset.mem_singleton.1 (hγp_only act ha)).symm.trans heq)
        simpa [PoisedWrite, hproc] using hpw_p'_0
      have hpw_r0 : PoisedWrite A p' r C₁' := by simpa [σ_p', hkz, soloNextList, runMWMR] using hσ_C₁'.2.2
      exact hr'nS ((poisedWrite_unique_reg hpw0 hpw_r0) ▸ hrS)
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hk_pos, r', fun h => hr'nS (h ▸ hrS), by
      have hproc : C₁'.proc p' = C_αβ.proc p' := runMWMR_proc_not_mem A C_αβ fun act ha heq =>
        hp_ne_p' ((Finset.mem_singleton.1 (hγp_only act ha)).symm.trans heq)
      simpa [PoisedWrite, hproc, runMWMR] using hpw_p'_0⟩
  let F := (Finset.range k_r).filter goodLast
  let k_last := F.max' ⟨0, h0_mem⟩
  have hk_last_mem := Finset.max'_mem F ⟨0, h0_mem⟩
  have hk_last_lt : k_last < k_r := Finset.mem_range.1 (Finset.mem_filter.1 hk_last_mem).1
  obtain ⟨r'', hr''_ne_r, hpw_r''⟩ := (Finset.mem_filter.1 hk_last_mem).2
  have htake_last : σ_p'.take k_last = soloNextList A p' vf Z₁ k_last :=
    soloNextList_take A p' vf Z₁ (le_of_lt hk_last_lt)
  let γ := γ_p ++ σ_p'.take k_last
  have hγ_only_P : ScheduleOnlyOn P γ := fun act ha =>
    (List.mem_append.1 ha).elim (hγp_only_P act) fun h =>
      (Finset.mem_singleton.1 (hσ_C₁'.1 act (List.mem_of_mem_take h))) ▸ hp'P
  have hγ_val : ValidSchedFrom A C_αβ γ :=
    (validSchedFrom_append A C_αβ γ_p _).2
      ⟨hγp_val, ((validSchedFrom_append A C₁' (σ_p'.take k_last) (σ_p'.drop k_last)).1
        (by rw [List.take_append_drop]; exact hσ_C₁'.2.1)).1⟩
  have hγ_val_p : ValidSchedFrom A C_αβ_p γ :=
    (obs1_only_on_indist A (D := {C_αβ, C_αβ_p}) (fun _ ha _ hb => by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact ConfigIndist.refl _ _
      · exact (hind_βp_β.mono hP_sub_epc).symm
      · exact hind_βp_β.mono hP_sub_epc
      · exact ConfigIndist.refl _ _) (Or.inl rfl) hγ_only_P hγ_val).1 C_αβ_p (Or.inr rfl)
  let E := runMWMR A C_αβ γ
  let E_ref := runMWMR A C_αβ_p γ
  have hE_eq_run : E = runMWMR A C₁' (σ_p'.take k_last) := by simp [E, C₁', γ, runMWMR_append]
  have hpw_p'_E : PoisedWrite A p' r'' E := hE_eq_run ▸ hpw_r''
  let d_rem := k_r - k_last - 1
  have hkr_split : k_r = k_last + (1 + d_rem) := by omega
  have hind_p'_ZC : ConfigIndist {p'} Z₁ C₁' :=
    hind_Z₁_C₁'.mono (Finset.singleton_subset_iff.2 (Finset.mem_insert_of_mem hp'P))
  have hσ_C_eq : σ_p' = soloNextList A p' vf C₁' k_r := soloNextList_indist A p' vf hind_p'_ZC k_r
  have htake_C_eq : σ_p'.take k_last = soloNextList A p' vf C₁' k_last := by
    rw [hσ_C_eq, soloNextList_take A p' vf C₁' (le_of_lt hk_last_lt)]
  have hsolo1_E : soloNext A p' vf E = ⟨p', none⟩ := by
    simp [soloNext, hpw_p'_E.1]
  let η_tail := soloNextList A p' vf (stepMWMR A E ⟨p', none⟩) d_rem
  have hσ_split : σ_p' = σ_p'.take k_last ++ (⟨p', none⟩ :: η_tail) := by
    conv_lhs => rw [hσ_C_eq, hkr_split, soloNextList_add, ← htake_C_eq, ← hE_eq_run]
    have h1 := soloNextList_add A p' vf E 1 d_rem
    simp only [soloNextList, runMWMR, List.nil_append, hsolo1_E, List.singleton_append] at h1
    exact congrArg (σ_p'.take k_last ++ ·) h1
  have hη_props := soloNextList_props A p' vf (stepMWMR A E ⟨p', none⟩) d_rem
  have hη_wo : WritesOnlyIn A ∅ (stepMWMR A E ⟨p', none⟩) η_tail := by
    refine soloNextList_writesOnly_empty A p' vf (stepMWMR A E ⟨p', none⟩) d_rem fun j hj w hpw => ?_
    have hidx_lt : k_last + 1 + j < k_r := by omega
    have htake_j : σ_p'.take (k_last + 1 + j) =
        σ_p'.take k_last ++ (⟨p', none⟩ :: soloNextList A p' vf (stepMWMR A E ⟨p', none⟩) j) := by
      conv_lhs =>
        rw [hσ_C_eq, soloNextList_take _ _ _ _ (le_of_lt hidx_lt),
          show k_last + 1 + j = k_last + (1 + j) by omega, soloNextList_add, ← htake_C_eq, ← hE_eq_run]
      have h1 := soloNextList_add A p' vf E 1 j
      simp only [soloNextList, runMWMR, List.nil_append, hsolo1_E, List.singleton_append] at h1
      exact congrArg (σ_p'.take k_last ++ ·) h1
    have hpw_take : PoisedWrite A p' w (runMWMR A C₁' (σ_p'.take (k_last + 1 + j))) := by
      simpa [htake_j, hE_eq_run, runMWMR_append, runMWMR] using hpw
    by_cases hwr : w = r
    · have hpw_r_take : PoisedWrite A p' r (runMWMR A C₁' (σ_p'.take (k_last + 1 + j))) := hwr ▸ hpw_take
      have htake_Zj : σ_p'.take (k_last + 1 + j) = soloNextList A p' vf Z₁ (k_last + 1 + j) := by
        rw [soloNextList_take _ _ _ _ (le_of_lt hidx_lt)]
      have hpeq := (obs1_only_on_indist A (D := {Z₁, C₁'}) (fun _ ha _ hb => by
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact ConfigIndist.refl _ _
        · exact hind_p'_ZC
        · exact hind_p'_ZC.symm
        · exact ConfigIndist.refl _ _) (Or.inl rfl)
        (soloNextList_props A p' vf Z₁ (k_last + 1 + j)).2.1
        (soloNextList_props A p' vf Z₁ (k_last + 1 + j)).2.2.1).2
        _ ⟨Z₁, Or.inl rfl, rfl⟩ _ ⟨C₁', Or.inr rfl, rfl⟩ |>.2 p' (Finset.mem_singleton_self p')
      have hpeq' : (runMWMR A Z₁ (soloNextList A p' vf Z₁ (k_last + 1 + j))).proc p' =
          (runMWMR A C₁' (σ_p'.take (k_last + 1 + j))).proc p' := by
        calc (runMWMR A Z₁ (soloNextList A p' vf Z₁ (k_last + 1 + j))).proc p'
            = (runMWMR A C₁' (soloNextList A p' vf Z₁ (k_last + 1 + j))).proc p' := hpeq
          _ = (runMWMR A C₁' (σ_p'.take (k_last + 1 + j))).proc p' := by rw [← htake_Zj]
      have hpw_Z1_j : PoisedWrite A p' r (runMWMR A Z₁ (soloNextList A p' vf Z₁ (k_last + 1 + j))) := by
        simpa [PoisedWrite, hpeq'] using hpw_r_take
      have hpw_Z : PoisedWrite A p' r (runMWMR A (initMWMRCfg A ids)
          ((α_Z₀ ++ γ_p) ++
            soloNextList A p' vf (runMWMR A (initMWMRCfg A ids) (α_Z₀ ++ γ_p)) (k_last + 1 + j))) := by
        rw [runMWMR_append A (initMWMRCfg A ids) (α_Z₀ ++ γ_p), ← hZ₁_eq]
        exact hpw_Z1_j
      exact hno_r (k_last + 1 + j) hidx_lt r (Finset.notMem_erase r _) hpw_Z
    · have hmemF : k_last + 1 + j ∈ F :=
        Finset.mem_filter.2 ⟨Finset.mem_range.2 hidx_lt, w, hwr, hpw_take⟩
      have hle := Finset.le_max' F _ hmemF
      omega
  have hE_proc_other : ∀ q, q ∉ ({p, p'} : Finset (Fin n)) → E.proc q = C_αβ.proc q := by
    intro q hq
    refine runMWMR_proc_not_mem A C_αβ fun act ha heq => hq ?_
    rcases List.mem_append.1 ha with h1 | h2
    · rw [← heq, Finset.mem_singleton.1 (hγp_only act h1)]; exact Finset.mem_insert_self p {p'}
    · rw [← heq, Finset.mem_singleton.1 (hσ_C₁'.1 act (List.mem_of_mem_take h2))]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self p')
  have hcov_E_out : Cover A ((Finset.univ \ S_reg).erase r') ((P.erase p).erase p') E :=
    hcov_out_0.of_proc_eq fun q hq => by
      have h1 := Finset.mem_erase.1 hq
      have h2 := Finset.mem_erase.1 h1.2
      exact (hE_proc_other q fun h =>
        (Finset.mem_insert.1 h).elim h2.1 (fun h' => h1.1 (Finset.mem_singleton.1 h'))).symm
  have hγ_only_ins : ScheduleOnlyOn (insert p_c P) γ := fun act ha =>
    Finset.mem_insert_of_mem (hγ_only_P act ha)
  let E_conf := imageRun A (imageRun A D₁ β_p) γ
  let E_conf' := imageRun A (imageRun A D' β_p ∪ imageRun A D' β) γ
  have hE_conf : Confused A ids P S_reg E_conf :=
    Confused.of_onlyOn hconf_βp ⟨C', hC'_D₁, rfl⟩ hγ_only_P hγ_val_p
  have hE_conf' : Confused A ids P (insert r' (S_reg.erase r)) E_conf' :=
    Confused.of_onlyOn hconf_grow (Or.inr ⟨C', hC'_D', rfl⟩) hγ_only_P hγ_val
  have hE_obs := obs1_only_on_indist A hset_mid (Or.inr (Or.inr ⟨C', hC'_D', rfl⟩)) hγ_only_P hγ_val
  have hset_all : SetIndist (E_conf ∪ E_conf') P := fun X hX Y hY => by
    have lift_mem : ∀ Z ∈ E_conf ∪ E_conf',
        Z ∈ imageRun A (imageRun A D₁ β_p ∪ (imageRun A D' β_p ∪ imageRun A D' β)) γ := by
      rintro Z (⟨W, hW, rfl⟩ | ⟨W, hW, rfl⟩)
      · exact ⟨W, Or.inl hW, rfl⟩
      · exact ⟨W, Or.inr hW, rfl⟩
    exact hE_obs.2 X (lift_mem X hX) Y (lift_mem Y hY)
  have hE_ref_mem : E_ref ∈ E_conf := ⟨C_αβ_p, ⟨C', hC'_D₁, rfl⟩, rfl⟩
  have hE_mem : E ∈ E_conf' := ⟨C_αβ, Or.inr ⟨C', hC'_D', rfl⟩, rfl⟩
  have hα_E_val : ValidSchedFrom A (initMWMRCfg A ids) ((α_C' ++ β) ++ γ) :=
    (validSchedFrom_append A _ (α_C' ++ β) γ).2
      ⟨hα_Cαβ, by simpa [C_αβ, hC'_eq, runMWMR_append] using hγ_val⟩
  have hE_eq_full : E = runMWMR A (initMWMRCfg A ids) ((α_C' ++ β) ++ γ) := by
    simp [E, C_αβ, hC'_eq, runMWMR_append]
  have hpw_end : PoisedWrite A p' r (runMWMR A E (⟨p', none⟩ :: η_tail)) := by
    have hrun := congrArg (runMWMR A C₁') hσ_split
    rw [runMWMR_append, ← hE_eq_run] at hrun
    simpa [← hrun] using hσ_C₁'.2.2
  exact ⟨⟨p, p', p_c, hpP, hp'P, hp_ne_p', hpc_nP, r, r', r'', hrS, hr'nS, hr''_ne_r,
    E, E_ref, (α_C' ++ β) ++ γ, hα_E_val, hE_eq_full,
    hset_all E_ref (Or.inl hE_ref_mem) E (Or.inr hE_mem),
    E_conf, E_conf', hE_conf, hE_conf', hE_ref_mem, hE_mem, hset_all,
    hpw_p'_E, hcov_E_out, η_tail, hη_props.2.1, hη_props.2.2.1, hη_wo, hpw_end⟩⟩

private theorem writesOnlyIn_of_indist {n m : ℕ} {S V : Type} (A : SWMRAlgo m ℕ S V)
    {q : Fin n} {R₀ : Finset (Fin m)} {X Y : MWMRCfg n m S V} {η : List (SchedStep n ℕ)}
    (honly : ScheduleOnlyOn {q} η) (hind : ConfigIndist {q} X Y) (hwo : WritesOnlyIn A R₀ X η) :
    WritesOnlyIn A R₀ Y η := by
  induction η generalizing X Y with
  | nil => exact trivial
  | cons act η ih =>
      have hact_q : act.proc = q := Finset.mem_singleton.1 (honly act List.mem_cons_self)
      have hproc_eq : Y.proc act.proc = X.proc act.proc := (hind.2 act.proc (hact_q ▸ Finset.mem_singleton_self q)).symm
      have hind' : ConfigIndist {q} (stepMWMR A X act) (stepMWMR A Y act) :=
        (stepMWMR_indist A hind act (hact_q ▸ Finset.mem_singleton_self q)).1
      have honly' : ScheduleOnlyOn {q} η := fun a ha => honly a (List.mem_cons_of_mem _ ha)
      unfold WritesOnlyIn at hwo ⊢
      rw [hproc_eq]
      cases hop : act.op? with
      | some _ => simp only [hop] at hwo ⊢; exact ⟨trivial, ih honly' hind' hwo.2⟩
      | none =>
          simp only [hop] at hwo ⊢
          cases hid : A.isIdle (X.proc act.proc) with
          | true => simp only [hid] at hwo ⊢; exact ⟨trivial, ih honly' hind' hwo.2⟩
          | false =>
              simp only [hid] at hwo ⊢
              cases hst : A.step (X.proc act.proc) with
              | memOp reg op cont =>
                  simp only [hst] at hwo ⊢
                  cases op with
                  | read => exact ⟨trivial, ih honly' hind' hwo.2⟩
                  | write w => exact ⟨hwo.1, ih honly' hind' hwo.2⟩
              | localStep _ => simp only [hst] at hwo ⊢; exact ⟨trivial, ih honly' hind' hwo.2⟩
              | returnOp _ _ => simp only [hst] at hwo ⊢; exact ⟨trivial, ih honly' hind' hwo.2⟩

private theorem writesOnlyIn_mono {n m : ℕ} {Val S V : Type} {A : SWMRAlgo m Val S V}
    {R₁ R₂ : Finset (Fin m)} (hsub : R₁ ⊆ R₂) {C : MWMRCfg n m S V}
    {α : List (SchedStep n Val)} (hwo : WritesOnlyIn A R₁ C α) : WritesOnlyIn A R₂ C α := by
  induction α generalizing C with
  | nil => exact trivial
  | cons act α ih =>
      unfold WritesOnlyIn at hwo ⊢
      cases hop : act.op? with
      | some _ => simp only [hop] at hwo ⊢; exact ⟨trivial, ih hwo.2⟩
      | none =>
          simp only [hop] at hwo ⊢
          cases hid : A.isIdle (C.proc act.proc) with
          | true => simp only [hid] at hwo ⊢; exact ⟨trivial, ih hwo.2⟩
          | false =>
              simp only [hid] at hwo ⊢
              cases hst : A.step (C.proc act.proc) with
              | memOp reg op cont =>
                  simp only [hst] at hwo ⊢
                  cases op with
                  | read => exact ⟨trivial, ih hwo.2⟩
                  | write w => exact ⟨hsub hwo.1, ih hwo.2⟩
              | localStep _ => simp only [hst] at hwo ⊢; exact ⟨trivial, ih hwo.2⟩
              | returnOp _ _ => simp only [hst] at hwo ⊢; exact ⟨trivial, ih hwo.2⟩

private theorem poised_write_plus_empty_mem {n m : ℕ} {S V : Type} (A : SWMRAlgo m ℕ S V)
    (E₀ : MWMRCfg n m S V) (p' : Fin n) (r'' : Fin m) (η : List (SchedStep n ℕ))
    (honly : ScheduleOnlyOn {p'} η)
    (hwo : WritesOnlyIn A ∅ (stepMWMR A E₀ ⟨p', none⟩) η)
    (hpw : PoisedWrite A p' r'' E₀) :
    ValidSchedFrom A E₀ (⟨p', none⟩ :: η) →
    (∃ w' cont', A.step (E₀.proc p') = .memOp r'' (.write w') cont' ∧
      (runMWMR A E₀ (⟨p', none⟩ :: η)).mem = Function.update E₀.mem r'' w') ∧
    (∀ s, s ≠ p' → (runMWMR A E₀ (⟨p', none⟩ :: η)).proc s = E₀.proc s) := by
  intro _
  obtain ⟨hni, w', cont', hst⟩ := hpw
  have hst1 := stepMWMR_memOp_eq_applyRW A E₀ p' r'' (.write w') cont' hni hst
  refine ⟨⟨w', cont', hst, funext fun x => ?_⟩, fun s hs => ?_⟩
  · change (runMWMR A (stepMWMR A E₀ ⟨p', none⟩) η).mem x = Function.update E₀.mem r'' w' x
    rw [writesOnlyIn_mem_outside A ∅ (stepMWMR A E₀ ⟨p', none⟩) η hwo (Finset.notMem_empty x),
      hst1.1]
    simp [applyRW]
  · change (runMWMR A (stepMWMR A E₀ ⟨p', none⟩) η).proc s = E₀.proc s
    rw [runMWMR_proc_not_mem A _ fun act ha heq =>
      hs (heq.symm.trans (Finset.mem_singleton.1 (honly act ha)))]
    exact stepMWMR_proc_ne A E₀ ⟨p', none⟩ hs

private theorem confused_inductive_case1 {n : ℕ} {S V : Type} (A : SWMRAlgo n ℕ S V)
    (ids : Fin n → ℕ) {P S_reg : Finset (Fin n)} (res : IndPhase2Res A ids P S_reg)
    (hnmem : res.r'' ∉ insert res.r' S_reg) :
    ∃ (P' S' : Finset (Fin n)) (D' : Set (MWMRCfg n n S V)),
      S_reg ⊂ S' ∧ Confused A ids P' S' D' := by
  have hr''_nS : res.r'' ∉ S_reg := fun h => hnmem (Finset.mem_insert_of_mem h)
  have hr''_ne_r' : res.r'' ≠ res.r' := fun h => hnmem (h ▸ Finset.mem_insert_self _ _)
  have hr''_out : res.r'' ∈ (Finset.univ \ S_reg).erase res.r' :=
    Finset.mem_erase.2 ⟨hr''_ne_r', Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hr''_nS⟩⟩
  obtain ⟨q'', hq''_mem, hpw_q''⟩ := res.hcov_out res.r'' hr''_out
  have hq''_er := Finset.mem_erase.1 hq''_mem
  have hq''_ne_p' : q'' ≠ res.p' := hq''_er.1
  have hq''_P : q'' ∈ P := (Finset.mem_erase.1 hq''_er.2).2
  let η : List (SchedStep n ℕ) := ⟨res.p', none⟩ :: res.η_tail
  have hη_only : ScheduleOnlyOn {res.p'} η := fun act ha => by
    rcases List.mem_cons.1 ha with rfl | htail
    · exact Finset.mem_singleton_self res.p'
    · exact res.hη_only act htail
  have hη_wo : WritesOnlyIn A {res.r''} res.E η := by
    change WritesOnlyIn A {res.r''} res.E ([⟨res.p', none⟩] ++ res.η_tail)
    rw [writesOnlyIn_append]
    exact ⟨writesOnlyIn_singleton_from_poised A res.E res.p' res.r'' res.hpw_p',
      writesOnlyIn_mono (Finset.empty_subset _) res.hη_wo⟩
  obtain ⟨hv_q, hv_ηq, hind_E_12⟩ :=
    writesOnlyIn_singleton_overwrite_indist A res.E res.p' q'' res.r''
      (Ne.symm hq''_ne_p') η hη_only hη_wo hpw_q''
  let α₁ : List (SchedStep n ℕ) := η ++ [⟨q'', none⟩]
  let α₂ : List (SchedStep n ℕ) := [⟨q'', none⟩]
  have hα₁_P : ScheduleOnlyOn P α₁ := fun act ha =>
    (List.mem_append.1 ha).elim (fun h => (Finset.mem_singleton.1 (hη_only act h)) ▸ res.hp'P)
      (fun h => (List.mem_singleton.1 h) ▸ hq''_P)
  have hα₂_P : ScheduleOnlyOn P α₂ := fun act ha => (List.mem_singleton.1 ha) ▸ hq''_P
  have hη_val : ValidSchedFrom A res.E η := ⟨by simp [stepEnabled, res.hpw_p'.1], res.hη_val⟩
  have hα₁_val : ValidSchedFrom A res.E α₁ := (validSchedFrom_append A res.E η α₂).2 ⟨hη_val, hv_ηq⟩
  obtain ⟨hv1', hv2', hind'⟩ :=
    configIndist_transfer_Ponly A P res.p' res.hind_E.symm hα₁_P hα₂_P hα₁_val hv_q hind_E_12.symm
  have hpw_1 : PoisedWrite A res.p' res.r (runMWMR A res.E_ref α₁) := by
    have hproc_E : (runMWMR A res.E α₁).proc res.p' = (runMWMR A res.E η).proc res.p' := by
      dsimp only [α₁]; rw [runMWMR_append]
      exact runMWMR_proc_not_mem A _ fun act ha heq =>
        hq''_ne_p'.symm ((List.mem_singleton.1 ha) ▸ heq).symm
    have hobs := (obs1_only_on_indist A (D := {res.E, res.E_ref}) (fun _ ha _ hb => by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact ConfigIndist.refl _ _
      · exact res.hind_E.symm
      · exact res.hind_E
      · exact ConfigIndist.refl _ _) (Or.inl rfl) hα₁_P hα₁_val).2
      _ ⟨res.E, Or.inl rfl, rfl⟩ _ ⟨res.E_ref, Or.inr rfl, rfl⟩ |>.2 res.p' res.hp'P
    simpa [PoisedWrite, ← hobs, hproc_E] using res.hpw_p'_end
  have hpw_2 : PoisedWrite A res.p' res.r'' (runMWMR A res.E_ref α₂) := by
    have hproc : (runMWMR A res.E_ref α₂).proc res.p' = res.E_ref.proc res.p' :=
      runMWMR_proc_not_mem A _ fun act ha heq =>
        hq''_ne_p' ((congrArg SchedStep.proc (List.mem_singleton.1 ha)).symm.trans heq)
    have hp_eq := res.hind_E.2 res.p' res.hp'P
    simpa [PoisedWrite, hproc, hp_eq] using res.hpw_p'
  exact ⟨P.erase res.p', insert res.r'' S_reg,
    imageRun A res.E_conf α₁ ∪ imageRun A res.E_conf α₂,
    Finset.ssubset_insert hr''_nS,
    confused_grow_reg res.hconf res.hE_ref res.hp'P res.hrS hr''_nS
      hα₁_P hα₂_P hv1' hv2' hind' hpw_1 hpw_2⟩

private theorem confused_inductive_case2 {n : ℕ} {S V : Type} (A : SWMRAlgo n ℕ S V)
    (ids : Fin n → ℕ) (hinj : Function.Injective ids) (hsafe : HasReadingMapFor n A)
    (h2of : KObstructionFree 2 n n A) (hn2 : 2 ≤ n)
    {P S_reg : Finset (Fin n)} (res : IndPhase2Res A ids P S_reg)
    (hmem : res.r'' ∈ insert res.r' S_reg) :
    ∃ (P' S' : Finset (Fin n)) (D' : Set (MWMRCfg n n S V)),
      S_reg ⊂ S' ∧ Confused A ids P' S' D' := by
  classical
  have h1of : KObstructionFree 1 n n A := kObstructionFree_mono (by decide : 1 ≤ 2) h2of
  let S'_reg := insert res.r' (S_reg.erase res.r)
  have hr_nS' : res.r ∉ S'_reg := by
    simp only [S'_reg, Finset.mem_insert, Finset.mem_erase, ne_eq, not_true_eq_false, false_and, or_false]
    exact fun h => res.hr'nS (h ▸ res.hrS)
  have hr''_S' : res.r'' ∈ S'_reg := by
    rcases Finset.mem_insert.1 hmem with h1 | h2
    · exact h1 ▸ Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨res.hr''_ne_r, h2⟩)
  have hgrow_eq : insert res.r S'_reg = insert res.r' S_reg := by
    ext x
    simp only [S'_reg, Finset.mem_insert, Finset.mem_erase]
    by_cases hx : x = res.r
    · simp [hx, res.hrS]
    · tauto
  have hS_ss_grow : S_reg ⊂ insert res.r S'_reg := by
    rw [hgrow_eq]; exact Finset.ssubset_insert res.hr'nS
  obtain ⟨X₂, hX₂_mem, hcov_X₂⟩ := res.hconf'.2.2.2.2.2 (S'_reg.erase res.r'') (Finset.erase_ssubset hr''_S')
  obtain ⟨α_X2, hα_X2_val, hX2_eq⟩ := res.hconf'.2.1 X₂ hX₂_mem
  have hind_X2_E : ConfigIndist P X₂ res.E := res.hset_all X₂ (Or.inr hX₂_mem) res.E (Or.inr res.hE_mem)
  have hcov_X2_full : Cover A (Finset.univ.erase res.r) (Finset.univ.erase res.p) X₂ := by
    have h1 : Cover A {res.r''} {res.p'} X₂ := fun x hx => by
      rw [Finset.mem_singleton.1 hx]
      exact ⟨res.p', Finset.mem_singleton_self res.p',
        by simpa [PoisedWrite, hind_X2_E.2 res.p' res.hp'P] using res.hpw_p'⟩
    have h2 : Cover A ((Finset.univ \ S_reg).erase res.r') ((P.erase res.p).erase res.p') X₂ :=
      res.hcov_out.of_proc_eq fun q hq =>
        (hind_X2_E.2 q (Finset.mem_erase.1 (Finset.mem_erase.1 hq).2).2).symm
    have hp_n1 : res.p ∉ Finset.univ \ P := fun h => (Finset.mem_sdiff.1 h).2 res.hpP
    have hp_n2 : res.p ∉ ({res.p'} : Finset (Fin n)) := fun h => res.hp_ne_p' (Finset.mem_singleton.1 h)
    have hp_n3 : res.p ∉ (P.erase res.p).erase res.p' := fun h =>
      Finset.notMem_erase res.p P (Finset.erase_subset _ _ h)
    refine cover_erase_of_two (R₁ := S'_reg.erase res.r'' ∪ {res.r''})
      (Q₁ := (Finset.univ \ P) ∪ {res.p'}) (fun x hx => ?_) h2
      (fun h => (Finset.mem_union.1 h).elim hp_n1 hp_n2) hp_n3 fun x hx => ?_
    · rcases Finset.mem_union.1 hx with ha | hb
      · obtain ⟨q, hq, hp⟩ := hcov_X₂ x ha; exact ⟨q, Finset.mem_union_left _ hq, hp⟩
      · obtain ⟨q, hq, hp⟩ := h1 x hb; exact ⟨q, Finset.mem_union_right _ hq, hp⟩
    · by_cases hxr'' : x = res.r''
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hxr'' ▸ Finset.mem_singleton_self _))
      · by_cases hxS' : x ∈ S'_reg
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hxr'', hxS'⟩))
        · have hx_ne_r' : x ≠ res.r' := fun h => hxS' (h ▸ Finset.mem_insert_self _ _)
          have hx_nS : x ∉ S_reg := fun h => hxS' (Finset.mem_insert_of_mem
            (Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hx).1, h⟩))
          exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hx_ne_r', Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hx_nS⟩⟩)
  let vf_p := maxWriteVal α_X2 + 1
  have hvf_p : ∀ act ∈ α_X2, act.op? ≠ some (.write vf_p) := fun act ha heq => by
    have := write_val_le_maxWriteVal α_X2 ha heq; omega
  obtain ⟨k_p, _, _, r_hit_p, hr_hit_p_n, hpw_X2_p⟩ :=
    solo_until_cover_outside_fresh A ids hinj hsafe h1of hn2 res.p hα_X2_val vf_p hvf_p
      (Finset.notMem_erase res.p Finset.univ) (hX2_eq ▸ hcov_X2_full)
  have hr_eq_p : r_hit_p = res.r := by
    by_contra hne; exact hr_hit_p_n (Finset.mem_erase.2 ⟨hne, Finset.mem_univ r_hit_p⟩)
  have hpw_X2_r : PoisedWrite A res.p res.r
      (runMWMR A (initMWMRCfg A ids) (α_X2 ++ soloNextList A res.p vf_p X₂ k_p)) := by
    simpa [hr_eq_p, hX2_eq] using hpw_X2_p
  let σ_p := soloNextList A res.p vf_p res.E k_p
  have hσp_ind : σ_p = soloNextList A res.p vf_p X₂ k_p :=
    soloNextList_indist A res.p vf_p
      (hind_X2_E.symm.mono (Finset.singleton_subset_iff.2 res.hpP)) k_p
  have hσp_props := soloNextList_props A res.p vf_p res.E k_p
  have hσp_only_P : ScheduleOnlyOn P σ_p := fun act ha =>
    (Finset.mem_singleton.1 (hσp_props.2.1 act ha)) ▸ res.hpP
  have hpw_E_r : PoisedWrite A res.p res.r (runMWMR A res.E σ_p) := by
    have htr := (obs1_only_on_indist A (D := {X₂, res.E}) (fun _ ha _ hb => by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact ConfigIndist.refl _ _
      · exact hind_X2_E.mono (Finset.singleton_subset_iff.2 res.hpP)
      · exact (hind_X2_E.mono (Finset.singleton_subset_iff.2 res.hpP)).symm
      · exact ConfigIndist.refl _ _) (Or.inl rfl)
      (soloNextList_props A res.p vf_p X₂ k_p).2.1
      (soloNextList_props A res.p vf_p X₂ k_p).2.2.1).2
      _ ⟨X₂, Or.inl rfl, rfl⟩ _ ⟨res.E, Or.inr rfl, rfl⟩ |>.2 res.p (Finset.mem_singleton_self res.p)
    simpa [PoisedWrite, ← htr, hσp_ind, hX2_eq, runMWMR_append] using hpw_X2_r
  let good : ℕ → Prop := fun t => t ≤ k_p ∧ ∃ η : List (SchedStep n ℕ),
    ScheduleOnlyOn {res.p'} η ∧
    ValidSchedFrom A (stepMWMR A (runMWMR A res.E (σ_p.take t)) ⟨res.p', none⟩) η ∧
    WritesOnlyIn A ∅ (stepMWMR A (runMWMR A res.E (σ_p.take t)) ⟨res.p', none⟩) η ∧
    PoisedWrite A res.p' res.r
      (runMWMR A (stepMWMR A (runMWMR A res.E (σ_p.take t)) ⟨res.p', none⟩) η)
  have hgood0 : good 0 := ⟨Nat.zero_le _, res.η_tail, res.hη_only,
    by simpa [runMWMR] using res.hη_val, by simpa [runMWMR] using res.hη_wo,
    by simpa [runMWMR] using res.hpw_p'_end⟩
  by_cases hall : ∀ t ≤ k_p, good t
  · obtain ⟨_, η_k, hηk_only, hηk_val, hηk_wo, hηk_pw⟩ := hall k_p le_rfl
    let δ_mid := σ_p ++ (⟨res.p', none⟩ :: η_k)
    let E_mid := runMWMR A res.E δ_mid
    have hδmid_P : ScheduleOnlyOn P δ_mid := fun act ha => by
      rcases List.mem_append.1 ha with h1 | h2
      · exact hσp_only_P act h1
      · rcases List.mem_cons.1 h2 with rfl | htail
        · exact res.hp'P
        · exact (Finset.mem_singleton.1 (hηk_only act htail)) ▸ res.hp'P
    have hpw_Eσ_p' : PoisedWrite A res.p' res.r'' (runMWMR A res.E σ_p) := by
      have hp_eq : (runMWMR A res.E σ_p).proc res.p' = res.E.proc res.p' :=
        runMWMR_proc_not_mem A res.E fun act ha heq =>
          res.hp_ne_p' ((Finset.mem_singleton.1 (hσp_props.2.1 act ha)).symm.trans heq)
      simpa [PoisedWrite, hp_eq] using res.hpw_p'
    have htake_kp : σ_p.take k_p = σ_p := List.take_of_length_le (by rw [hσp_props.1])
    rw [htake_kp] at hηk_val hηk_wo hηk_pw
    have hδmid_val : ValidSchedFrom A res.E δ_mid :=
      (validSchedFrom_append A res.E σ_p _).2 ⟨hσp_props.2.2.1, ⟨by simp [stepEnabled, hpw_Eσ_p'.1], hηk_val⟩⟩
    have hEmid_val : ValidSchedFrom A (initMWMRCfg A ids) (res.α_E ++ δ_mid) :=
      (validSchedFrom_append A _ res.α_E δ_mid).2 ⟨res.hα_E_val, res.hE_eq ▸ hδmid_val⟩
    have hpw_Emid_p : PoisedWrite A res.p res.r E_mid := by
      have hproc : E_mid.proc res.p = (runMWMR A res.E σ_p).proc res.p := by
        dsimp only [E_mid, δ_mid]; rw [runMWMR_append]
        exact runMWMR_proc_not_mem A _ fun act ha heq => by
          rcases List.mem_cons.1 ha with rfl | htail
          · exact res.hp_ne_p' heq.symm
          · exact res.hp_ne_p' (heq.symm.trans (Finset.mem_singleton.1 (hηk_only act htail)))
      simpa [PoisedWrite, hproc] using hpw_E_r
    have hcov_r_p : Cover A {res.r} {res.p} E_mid := fun x hx => by
      rw [Finset.mem_singleton.1 hx]; exact ⟨res.p, Finset.mem_singleton_self res.p, hpw_Emid_p⟩
    obtain ⟨lam, hlam_only, hlam_val, hlam_wo, r''', hr'''_ne, hpw_lam⟩ :=
      solo_until_first_cover_outside_for A ids hinj hsafe h1of hn2 res.p' hEmid_val
        (fun h => res.hp_ne_p'.symm (Finset.mem_singleton.1 h))
        (by simpa [E_mid, res.hE_eq, runMWMR_append] using hcov_r_p)
    have hr3_ne_r : r''' ≠ res.r := fun h => hr'''_ne (h ▸ Finset.mem_singleton_self res.r)
    have hlam_val' : ValidSchedFrom A E_mid lam := by
      simpa [E_mid, res.hE_eq, runMWMR_append] using hlam_val
    have hlam_wo' : WritesOnlyIn A {res.r} E_mid lam := by
      simpa [E_mid, res.hE_eq, runMWMR_append] using hlam_wo
    have hpw_lam' : PoisedWrite A res.p' r''' (runMWMR A E_mid lam) := by
      simpa [E_mid, res.hE_eq, runMWMR_append] using hpw_lam
    obtain ⟨hv_p, hv_lam_p, hind_lam⟩ :=
      writesOnlyIn_singleton_overwrite_indist A E_mid res.p' res.p res.r
        res.hp_ne_p'.symm lam hlam_only hlam_wo' hpw_Emid_p
    let α_p := δ_mid ++ [⟨res.p, none⟩]
    let α_lp := δ_mid ++ (lam ++ [⟨res.p, none⟩])
    have hαp_P : ScheduleOnlyOn P α_p := fun act ha =>
      (List.mem_append.1 ha).elim (hδmid_P act) (fun h => (List.mem_singleton.1 h) ▸ res.hpP)
    have hαlp_P : ScheduleOnlyOn P α_lp := fun act ha =>
      (List.mem_append.1 ha).elim (hδmid_P act) fun h =>
        (List.mem_append.1 h).elim (fun h1 => (Finset.mem_singleton.1 (hlam_only act h1)) ▸ res.hp'P)
          (fun h2 => (List.mem_singleton.1 h2) ▸ res.hpP)
    have hαp_val : ValidSchedFrom A res.E α_p := (validSchedFrom_append A _ _ _).2 ⟨hδmid_val, hv_p⟩
    have hαlp_val : ValidSchedFrom A res.E α_lp :=
      (validSchedFrom_append A _ _ _).2 ⟨hδmid_val, (validSchedFrom_append A _ _ _).2 ⟨hlam_val', hv_lam_p⟩⟩
    have hind_α : ConfigIndist (Finset.univ.erase res.p') (runMWMR A res.E α_p) (runMWMR A res.E α_lp) := by
      simpa [α_p, α_lp, E_mid, runMWMR_append] using hind_lam
    have hpw_p'_p : PoisedWrite A res.p' res.r (runMWMR A res.E α_p) := by
      have hproc : (runMWMR A res.E α_p).proc res.p' = E_mid.proc res.p' := by
        dsimp only [α_p]; rw [runMWMR_append]
        exact stepMWMR_proc_ne A _ ⟨res.p, none⟩ res.hp_ne_p'.symm
      simpa [PoisedWrite, hproc, E_mid, δ_mid, runMWMR_append, runMWMR] using hηk_pw
    have hpw_p'_lp : PoisedWrite A res.p' r''' (runMWMR A res.E α_lp) := by
      have hproc : (runMWMR A res.E α_lp).proc res.p' = (runMWMR A E_mid lam).proc res.p' := by
        dsimp only [α_lp]; rw [runMWMR_append, runMWMR_append]
        exact stepMWMR_proc_ne A _ ⟨res.p, none⟩ res.hp_ne_p'.symm
      simpa [PoisedWrite, hproc] using hpw_lam'
    by_cases hr3S : r''' ∈ S_reg
    · have hr3S' : r''' ∈ S'_reg := Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hr3_ne_r, hr3S⟩)
      exact ⟨P.erase res.p', insert res.r S'_reg,
        imageRun A res.E_conf' α_lp ∪ imageRun A res.E_conf' α_p, hS_ss_grow,
        confused_grow_reg res.hconf' res.hE_mem res.hp'P hr3S' hr_nS'
          hαlp_P hαp_P hαlp_val hαp_val hind_α.symm hpw_p'_lp hpw_p'_p⟩
    · obtain ⟨hvp', hvlp', hind_ref⟩ :=
        configIndist_transfer_Ponly A P res.p' res.hind_E.symm hαp_P hαlp_P hαp_val hαlp_val hind_α
      have hpw_ref_p : PoisedWrite A res.p' res.r (runMWMR A res.E_ref α_p) := by
        have hobs := (obs1_only_on_indist A (D := {res.E, res.E_ref}) (fun _ ha _ hb => by
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact ConfigIndist.refl _ _
          · exact res.hind_E.symm
          · exact res.hind_E
          · exact ConfigIndist.refl _ _) (Or.inl rfl) hαp_P hαp_val).2
          _ ⟨res.E, Or.inl rfl, rfl⟩ _ ⟨res.E_ref, Or.inr rfl, rfl⟩ |>.2 res.p' res.hp'P
        simpa [PoisedWrite, ← hobs] using hpw_p'_p
      have hpw_ref_lp : PoisedWrite A res.p' r''' (runMWMR A res.E_ref α_lp) := by
        have hobs := (obs1_only_on_indist A (D := {res.E, res.E_ref}) (fun _ ha _ hb => by
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact ConfigIndist.refl _ _
          · exact res.hind_E.symm
          · exact res.hind_E
          · exact ConfigIndist.refl _ _) (Or.inl rfl) hαlp_P hαlp_val).2
          _ ⟨res.E, Or.inl rfl, rfl⟩ _ ⟨res.E_ref, Or.inr rfl, rfl⟩ |>.2 res.p' res.hp'P
        simpa [PoisedWrite, ← hobs] using hpw_p'_lp
      exact ⟨P.erase res.p', insert r''' S_reg,
        imageRun A res.E_conf α_p ∪ imageRun A res.E_conf α_lp, Finset.ssubset_insert hr3S,
        confused_grow_reg res.hconf res.hE_ref res.hp'P res.hrS hr3S
          hαp_P hαlp_P hvp' hvlp' hind_ref hpw_ref_p hpw_ref_lp⟩
  · push Not at hall
    let t_min := Nat.find hall
    have hmin_spec : t_min ≤ k_p ∧ ¬ good t_min := Nat.find_spec hall
    have hmin_pos : 0 < t_min := by
      by_contra h0
      exact hmin_spec.2 (Nat.eq_zero_of_not_pos h0 ▸ hgood0)
    let t₀ := t_min - 1
    have ht0_succ : t₀ + 1 = t_min := Nat.sub_add_cancel hmin_pos
    have ht0_lt : t₀ < k_p := by omega
    have hgood_t0 : good t₀ := by
      by_contra hnb
      exact Nat.find_min hall (by omega : t₀ < t_min) ⟨by omega, hnb⟩
    have hbad_t1 : ¬ good (t₀ + 1) := ht0_succ ▸ hmin_spec.2
    obtain ⟨_, η₀, hη0_only, hη0_val, hη0_wo, hη0_pw⟩ := hgood_t0
    let E₀ := runMWMR A res.E (σ_p.take t₀)
    let E₁ := runMWMR A res.E (σ_p.take (t₀ + 1))
    have htake_t01 : σ_p.take (t₀ + 1) = σ_p.take t₀ ++ [soloNext A res.p vf_p E₀] := by
      dsimp only [E₀, σ_p]
      rw [soloNextList_take _ _ _ _ (by omega), soloNextList_take _ _ _ _ (le_of_lt ht0_lt), soloNextList]
    have hE1_eq : E₁ = stepMWMR A E₀ (soloNext A res.p vf_p E₀) := by
      simp [E₁, E₀, htake_t01, runMWMR_append, runMWMR]
    have hσt0_val : ValidSchedFrom A res.E (σ_p.take t₀) :=
      ((validSchedFrom_append A res.E (σ_p.take t₀) (σ_p.drop t₀)).1
        (by rw [List.take_append_drop]; exact hσp_props.2.2.1)).1
    have hσt1_val : ValidSchedFrom A res.E (σ_p.take (t₀ + 1)) :=
      ((validSchedFrom_append A res.E (σ_p.take (t₀ + 1)) (σ_p.drop (t₀ + 1))).1
        (by rw [List.take_append_drop]; exact hσp_props.2.2.1)).1
    have hpw_E0_p' : PoisedWrite A res.p' res.r'' E₀ := by
      have hp : E₀.proc res.p' = res.E.proc res.p' :=
        runMWMR_proc_not_mem A res.E fun act ha heq =>
          res.hp_ne_p' ((Finset.mem_singleton.1 (hσp_props.2.1 act (List.mem_of_mem_take ha))).symm.trans heq)
      simpa [PoisedWrite, hp] using res.hpw_p'
    have hsolo_proc : (soloNext A res.p vf_p E₀).proc = res.p := by
      simp [soloNext]; split_ifs <;> rfl
    have hpw_E1_p' : PoisedWrite A res.p' res.r'' E₁ := by
      have hp : E₁.proc res.p' = E₀.proc res.p' := by
        rw [hE1_eq]; exact stepMWMR_proc_ne A E₀ _ (by rw [hsolo_proc]; exact res.hp_ne_p'.symm)
      simpa [PoisedWrite, hp] using hpw_E0_p'
    have hex_z : ∃ z : Fin n, PoisedWrite A res.p z E₀ := by
      by_contra hnpz
      push Not at hnpz
      have hmem01 : E₁.mem = E₀.mem := by
        rw [hE1_eq]; exact (soloNext_writesOnly_of_not_poised A E₀ res.p vf_p hnpz).2
      have hp01 : E₁.proc res.p' = E₀.proc res.p' := by
        rw [hE1_eq]; exact stepMWMR_proc_ne A E₀ _ (by rw [hsolo_proc]; exact res.hp_ne_p'.symm)
      have hind01 : ConfigIndist {res.p'} E₀ E₁ :=
        ⟨hmem01.symm, fun q hq => by rw [Finset.mem_singleton.1 hq]; exact hp01.symm⟩
      have hind_step : ConfigIndist {res.p'} (stepMWMR A E₀ ⟨res.p', none⟩)
          (stepMWMR A E₁ ⟨res.p', none⟩) :=
        (stepMWMR_indist A hind01 ⟨res.p', none⟩ (Finset.mem_singleton_self res.p')).1
      have htr := obs1_only_on_indist A (D := {stepMWMR A E₀ ⟨res.p', none⟩,
        stepMWMR A E₁ ⟨res.p', none⟩}) (fun _ ha _ hb => by
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact ConfigIndist.refl _ _
          · exact hind_step
          · exact hind_step.symm
          · exact ConfigIndist.refl _ _) (Or.inl rfl) hη0_only hη0_val
      have hwo1 : WritesOnlyIn A ∅ (stepMWMR A E₁ ⟨res.p', none⟩) η₀ :=
        writesOnlyIn_of_indist A hη0_only hind_step hη0_wo
      exact hbad_t1 ⟨by omega, η₀, hη0_only, htr.1 _ (Or.inr rfl), hwo1, by
        have hp_end := (htr.2 _ ⟨_, Or.inl rfl, rfl⟩ _ ⟨_, Or.inr rfl, rfl⟩).2 res.p'
          (Finset.mem_singleton_self res.p')
        simpa [PoisedWrite, ← hp_end, E₁, E₀] using hη0_pw⟩
    obtain ⟨z, hpw_z⟩ := hex_z
    have hsolo_z : soloNext A res.p vf_p E₀ = ⟨res.p, none⟩ := by simp [soloNext, hpw_z.1]
    have hE1_p : E₁ = stepMWMR A E₀ ⟨res.p, none⟩ := by rw [hE1_eq, hsolo_z]
    obtain ⟨hni_pz, w_p, cont_p, hst_pz⟩ := hpw_z
    have hst_p := stepMWMR_memOp_eq_applyRW A E₀ res.p z (.write w_p) cont_p hni_pz hst_pz
    have hE1_mem : E₁.mem = Function.update E₀.mem z w_p := by
      rw [hE1_p, hst_p.1]; simp [applyRW]
    have hE1_proc_p : E₁.proc res.p = cont_p .writeAck := by
      rw [hE1_p, hst_p.2]; simp [applyRW]
    have hE1_proc_other : ∀ s, s ≠ res.p → E₁.proc s = E₀.proc s := fun s hs => by
      rw [hE1_p]; exact stepMWMR_proc_ne A E₀ ⟨res.p, none⟩ hs
    have hη0_full_val : ValidSchedFrom A E₀ (⟨res.p', none⟩ :: η₀) :=
      ⟨by simp [stepEnabled, hpw_E0_p'.1], hη0_val⟩
    obtain ⟨⟨w', cont', hst_p', hmem_η0⟩, hproc_η0⟩ :=
      poised_write_plus_empty_mem A E₀ res.p' res.r'' η₀ hη0_only hη0_wo hpw_E0_p' hη0_full_val
    let δ_r := σ_p.take t₀ ++ (⟨res.p', none⟩ :: η₀) ++ [⟨res.p, none⟩]
    have hδr_P : ScheduleOnlyOn P δ_r := fun act ha => by
      rcases List.mem_append.1 ha with h1 | h2
      · rcases List.mem_append.1 h1 with h11 | h12
        · exact hσp_only_P act (List.mem_of_mem_take h11)
        · rcases List.mem_cons.1 h12 with rfl | htail
          · exact res.hp'P
          · exact (Finset.mem_singleton.1 (hη0_only act htail)) ▸ res.hp'P
      · rw [List.mem_singleton.1 h2]; exact res.hpP
    have hδr_mid_val : ValidSchedFrom A res.E (σ_p.take t₀ ++ (⟨res.p', none⟩ :: η₀)) :=
      (validSchedFrom_append A res.E _ _).2 ⟨hσt0_val, hη0_full_val⟩
    have hδr_mid_p : (runMWMR A res.E (σ_p.take t₀ ++ (⟨res.p', none⟩ :: η₀))).proc res.p = E₀.proc res.p := by
      rw [runMWMR_append]; exact hproc_η0 res.p res.hp_ne_p'
    have hδr_val : ValidSchedFrom A res.E δ_r :=
      (validSchedFrom_append A res.E _ _).2
        ⟨hδr_mid_val, ⟨by simp [stepEnabled, hδr_mid_p, hni_pz], trivial⟩⟩
    have hδr_step_p := stepMWMR_memOp_eq_applyRW A
      (runMWMR A res.E (σ_p.take t₀ ++ (⟨res.p', none⟩ :: η₀)))
      res.p z (.write w_p) cont_p (by rw [hδr_mid_p]; exact hni_pz) (by rw [hδr_mid_p]; exact hst_pz)
    have hδr_mem : (runMWMR A res.E δ_r).mem =
        Function.update (Function.update E₀.mem res.r'' w') z w_p := by
      dsimp only [δ_r]; rw [runMWMR_append]; simp only [runMWMR]; rw [hδr_step_p.1, runMWMR_append]
      change Function.update (runMWMR A E₀ (⟨res.p', none⟩ :: η₀)).mem z
        (applyRW _ (.write w_p)).1 = _
      rw [hmem_η0]; simp [applyRW]
    have hδr_proc_p : (runMWMR A res.E δ_r).proc res.p = cont_p .writeAck := by
      dsimp only [δ_r]; rw [runMWMR_append]; simp only [runMWMR]; rw [hδr_step_p.2]; simp [applyRW]
    have hδr_proc_other : ∀ s, s ≠ res.p → s ≠ res.p' → (runMWMR A res.E δ_r).proc s = E₀.proc s :=
      fun s hsp hsp' => by
        dsimp only [δ_r]; rw [runMWMR_append]; simp only [runMWMR]
        rw [stepMWMR_proc_ne A _ ⟨res.p, none⟩ hsp, runMWMR_append]
        exact hproc_η0 s hsp'
    have hpw_δr_r : PoisedWrite A res.p' res.r (runMWMR A res.E δ_r) := by
      have hp : (runMWMR A res.E δ_r).proc res.p' =
          (runMWMR A (stepMWMR A E₀ ⟨res.p', none⟩) η₀).proc res.p' := by
        dsimp only [δ_r]; rw [runMWMR_append]; simp only [runMWMR]
        rw [stepMWMR_proc_ne A _ ⟨res.p, none⟩ res.hp_ne_p'.symm, runMWMR_append, runMWMR]
      simpa [PoisedWrite, hp, E₀] using hη0_pw
    by_cases hzr : z = res.r''
    · have hσt1_P : ScheduleOnlyOn P (σ_p.take (t₀ + 1)) := fun act ha =>
        hσp_only_P act (List.mem_of_mem_take ha)
      have hind_1r : ConfigIndist (Finset.univ.erase res.p')
          (runMWMR A res.E (σ_p.take (t₀ + 1))) (runMWMR A res.E δ_r) := by
        refine ⟨?_, fun s hs => ?_⟩
        · change E₁.mem = (runMWMR A res.E δ_r).mem
          rw [hE1_mem, hδr_mem, hzr, Function.update_idem]
        · change E₁.proc s = (runMWMR A res.E δ_r).proc s
          by_cases hsp : s = res.p
          · subst hsp; rw [hE1_proc_p, hδr_proc_p]
          · rw [hE1_proc_other s hsp, hδr_proc_other s hsp (Finset.mem_erase.1 hs).1]
      exact ⟨P.erase res.p', insert res.r S'_reg,
        imageRun A res.E_conf' (σ_p.take (t₀ + 1)) ∪ imageRun A res.E_conf' δ_r,
        hS_ss_grow,
        confused_grow_reg res.hconf' res.hE_mem res.hp'P hr''_S' hr_nS'
          hσt1_P hδr_P hσt1_val hδr_val hind_1r hpw_E1_p' hpw_δr_r⟩
    · let E₁' := stepMWMR A E₁ ⟨res.p', none⟩
      have hα_E1' : ValidSchedFrom A (initMWMRCfg A ids)
          (res.α_E ++ (σ_p.take (t₀ + 1) ++ [⟨res.p', none⟩])) := by
        refine (validSchedFrom_append A _ res.α_E _).2 ⟨res.hα_E_val, ?_⟩
        rw [← res.hE_eq]
        refine (validSchedFrom_append A res.E _ _).2 ⟨hσt1_val, ?_⟩
        exact ⟨by simp [stepEnabled, show A.isIdle ((runMWMR A res.E (σ_p.take (t₀ + 1))).proc res.p') = false
          from hpw_E1_p'.1], trivial⟩
      have hE1'_eq : E₁' = runMWMR A (initMWMRCfg A ids)
          (res.α_E ++ (σ_p.take (t₀ + 1) ++ [⟨res.p', none⟩])) := by
        simp [E₁', E₁, res.hE_eq, runMWMR_append, runMWMR]
      have hcov0_1' : Cover A (∅ : Finset (Fin n)) (∅ : Finset (Fin n)) E₁' :=
        fun _ h => absurd h (Finset.notMem_empty _)
      obtain ⟨η₁, hη1_only, hη1_val, hη1_wo, r''', _, hpw_r3⟩ :=
        solo_until_first_cover_outside_for A ids hinj hsafe h1of hn2 res.p' hα_E1'
          (Finset.notMem_empty res.p') (hE1'_eq ▸ hcov0_1')
      have hη1_val' : ValidSchedFrom A E₁' η₁ := hE1'_eq ▸ hη1_val
      have hη1_wo' : WritesOnlyIn A ∅ E₁' η₁ := hE1'_eq ▸ hη1_wo
      have hpw_r3' : PoisedWrite A res.p' r''' (runMWMR A E₁' η₁) := by
        rw [runMWMR_append, runMWMR_append, ← res.hE_eq, runMWMR_append] at hpw_r3
        simpa [E₁', E₁, runMWMR] using hpw_r3
      have hr3_ne_r : r''' ≠ res.r := fun h => hbad_t1
        ⟨by omega, η₁, hη1_only, hη1_val', hη1_wo', h ▸ hpw_r3'⟩
      let δ_r3 := σ_p.take (t₀ + 1) ++ (⟨res.p', none⟩ :: η₁)
      have hδr3_P : ScheduleOnlyOn P δ_r3 := fun act ha =>
        (List.mem_append.1 ha).elim (fun h => hσp_only_P act (List.mem_of_mem_take h))
          fun h => (List.mem_cons.1 h).elim (fun h' => h' ▸ res.hp'P)
            (fun h' => (Finset.mem_singleton.1 (hη1_only act h')) ▸ res.hp'P)
      have hη1_full_val : ValidSchedFrom A E₁ (⟨res.p', none⟩ :: η₁) :=
        ⟨by simp [stepEnabled, hpw_E1_p'.1], hη1_val'⟩
      have hδr3_val : ValidSchedFrom A res.E δ_r3 :=
        (validSchedFrom_append A res.E _ _).2 ⟨hσt1_val, hη1_full_val⟩
      obtain ⟨⟨w₁', cont₁', hst_p1', hmem_η1⟩, hproc_η1⟩ :=
        poised_write_plus_empty_mem A E₁ res.p' res.r'' η₁ hη1_only hη1_wo' hpw_E1_p' hη1_full_val
      have hw1_eq : w₁' = w' := by
        have hp_eq := hE1_proc_other res.p' res.hp_ne_p'.symm
        rw [hp_eq, hst_p'] at hst_p1'
        cases hst_p1'; rfl
      have hδr3_mem : (runMWMR A res.E δ_r3).mem =
          Function.update (Function.update E₀.mem z w_p) res.r'' w' := by
        dsimp only [δ_r3]; rw [runMWMR_append]; change (runMWMR A E₁ (⟨res.p', none⟩ :: η₁)).mem = _
        rw [hmem_η1, hE1_mem, hw1_eq]
      have hδr3_proc_p : (runMWMR A res.E δ_r3).proc res.p = cont_p .writeAck := by
        dsimp only [δ_r3]; rw [runMWMR_append]; change (runMWMR A E₁ (⟨res.p', none⟩ :: η₁)).proc res.p = _
        rw [hproc_η1 res.p res.hp_ne_p', hE1_proc_p]
      have hδr3_proc_other : ∀ s, s ≠ res.p → s ≠ res.p' → (runMWMR A res.E δ_r3).proc s = E₀.proc s :=
        fun s hsp hsp' => by
          dsimp only [δ_r3]; rw [runMWMR_append]; change (runMWMR A E₁ (⟨res.p', none⟩ :: η₁)).proc s = _
          rw [hproc_η1 s hsp', hE1_proc_other s hsp]
      have hpw_δr3 : PoisedWrite A res.p' r''' (runMWMR A res.E δ_r3) := by
        simpa [δ_r3, E₁', E₁, runMWMR_append, runMWMR] using hpw_r3'
      have hind_rr3 : ConfigIndist (Finset.univ.erase res.p')
          (runMWMR A res.E δ_r) (runMWMR A res.E δ_r3) := by
        refine ⟨?_, fun s hs => ?_⟩
        · rw [hδr_mem, hδr3_mem, Function.update_comm hzr]
        · by_cases hsp : s = res.p
          · subst hsp; rw [hδr_proc_p, hδr3_proc_p]
          · rw [hδr_proc_other s hsp (Finset.mem_erase.1 hs).1,
              hδr3_proc_other s hsp (Finset.mem_erase.1 hs).1]
      by_cases hr3S : r''' ∈ S_reg
      · have hr3S' : r''' ∈ S'_reg := Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hr3_ne_r, hr3S⟩)
        exact ⟨P.erase res.p', insert res.r S'_reg,
          imageRun A res.E_conf' δ_r3 ∪ imageRun A res.E_conf' δ_r, hS_ss_grow,
          confused_grow_reg res.hconf' res.hE_mem res.hp'P hr3S' hr_nS'
            hδr3_P hδr_P hδr3_val hδr_val hind_rr3.symm hpw_δr3 hpw_δr_r⟩
      · obtain ⟨hv_r, hv_r3, hind_ref⟩ :=
          configIndist_transfer_Ponly A P res.p' res.hind_E.symm hδr_P hδr3_P hδr_val hδr3_val hind_rr3
        have hpw_ref_r : PoisedWrite A res.p' res.r (runMWMR A res.E_ref δ_r) := by
          have hobs := (obs1_only_on_indist A (D := {res.E, res.E_ref}) (fun _ ha _ hb => by
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact ConfigIndist.refl _ _
            · exact res.hind_E.symm
            · exact res.hind_E
            · exact ConfigIndist.refl _ _) (Or.inl rfl) hδr_P hδr_val).2
            _ ⟨res.E, Or.inl rfl, rfl⟩ _ ⟨res.E_ref, Or.inr rfl, rfl⟩ |>.2 res.p' res.hp'P
          simpa [PoisedWrite, ← hobs] using hpw_δr_r
        have hpw_ref_r3 : PoisedWrite A res.p' r''' (runMWMR A res.E_ref δ_r3) := by
          have hobs := (obs1_only_on_indist A (D := {res.E, res.E_ref}) (fun _ ha _ hb => by
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact ConfigIndist.refl _ _
            · exact res.hind_E.symm
            · exact res.hind_E
            · exact ConfigIndist.refl _ _) (Or.inl rfl) hδr3_P hδr3_val).2
            _ ⟨res.E, Or.inl rfl, rfl⟩ _ ⟨res.E_ref, Or.inr rfl, rfl⟩ |>.2 res.p' res.hp'P
          simpa [PoisedWrite, ← hobs] using hpw_δr3
        exact ⟨P.erase res.p', insert r''' S_reg,
          imageRun A res.E_conf δ_r ∪ imageRun A res.E_conf δ_r3, Finset.ssubset_insert hr3S,
          confused_grow_reg res.hconf res.hE_ref res.hp'P res.hrS hr3S
            hδr_P hδr3_P hv_r hv_r3 hind_ref hpw_ref_r hpw_ref_r3⟩

/-- **Lemma 10 (`confused_inductive_step`, `[ImbsKR17-E4]`):** From any `Confused A ids P S_reg D`
on `n` MWMR registers with `2 ≤ |S_reg| < n` (in `2`-obstruction-free `HasReadingMapFor n`
executions with `2 ≤ n`), there exist `P'`, `S' ⊃ S_reg`, and reachable `D'` satisfying
`Confused A ids P' S' D'`. -/
theorem confused_inductive_step {n : ℕ} {S V : Type} (A : SWMRAlgo n ℕ S V)
    (ids : Fin n → ℕ) (hinj : Function.Injective ids) (hsafe : HasReadingMapFor n A)
    (h2of : KObstructionFree 2 n n A) (hn2 : 2 ≤ n)
    {P S_reg : Finset (Fin n)} {D : Set (MWMRCfg n n S V)}
    (hconf : Confused A ids P S_reg D) (hS_ge2 : 2 ≤ S_reg.card) (hS_ss : S_reg ⊂ Finset.univ) :
    ∃ (P' S' : Finset (Fin n)) (D' : Set (MWMRCfg n n S V)),
      S_reg ⊂ S' ∧ Confused A ids P' S' D' := by
  obtain ⟨res⟩ := confused_inductive_phase2 A ids hinj hsafe h2of hn2 hconf hS_ge2 hS_ss
  by_cases hmem : res.r'' ∈ insert res.r' S_reg
  · exact confused_inductive_case2 A ids hinj hsafe h2of hn2 res hmem
  · exact confused_inductive_case1 A ids res hmem

-- Contradict `Confused A ids P S_reg D` on `n` registers (`2 ≤ S_reg.card`) via induction to `Finset.univ`.
private theorem impossibility_two_of_n_regs_aux {n : ℕ} {S V : Type} (A : SWMRAlgo n ℕ S V)
    (ids : Fin n → ℕ) (hinj : Function.Injective ids) (hsafe : HasReadingMapFor n A)
    (h2of : KObstructionFree 2 n n A) (hn2 : 2 ≤ n) :
    ∀ k (P S_reg : Finset (Fin n)) (D : Set (MWMRCfg n n S V)),
      n - S_reg.card = k → 2 ≤ S_reg.card → Confused A ids P S_reg D → False := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro P S_reg D hk hge2 hconf
      by_cases huniv : S_reg = Finset.univ
      · subst huniv
        have hP_card : P.card = 1 := by
          have hc := hconf.2.2.2.1
          rw [Finset.card_univ, Fintype.card_fin] at hc
          omega
        obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 hP_card
        have hex_pc : ∃ p_c : Fin n, p_c ≠ p := by
          have hcard_lt : ({p} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
            rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin]; omega
          obtain ⟨p_c, _, hpc⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
          exact ⟨p_c, fun h => hpc (h ▸ Finset.mem_singleton_self p)⟩
        obtain ⟨p_c, hpc_ne⟩ := hex_pc
        obtain ⟨C₀, hC₀⟩ := hconf.1
        obtain ⟨α₀, hα₀, hC₀_eq⟩ := hconf.2.1 C₀ hC₀
        have h1of : KObstructionFree 1 n n A := kObstructionFree_mono (by decide : 1 ≤ 2) h2of
        have hp_cover : ∀ β₀, ScheduleOnlyOn {p, p_c} β₀ → ValidSchedFrom A C₀ β₀ →
            IsHiddenIn A (Finset.univ.erase p_c) C₀ β₀ → ∀ r₀ ∈ (Finset.univ : Finset (Fin n)),
            ∀ va, ∃ σ, ScheduleOnlyOn {p} σ ∧ ValidSchedFrom A (runMWMR A C₀ β₀) σ ∧
              (∀ act ∈ σ, act.op? ≠ some (.write va)) ∧
              PoisedWrite A p r₀ (runMWMR A (runMWMR A C₀ β₀) σ) := by
          intro β₀ hβ₀_only hβ₀_val hβ₀_hid r₀ _ va
          let β₀p := projSched (Finset.univ.erase p_c) β₀
          have hβ₀p_only : ScheduleOnlyOn {p} β₀p := fun act ha => by
            have ha' := List.mem_filter.1 ha
            rcases Finset.mem_insert.1 (hβ₀_only act ha'.1) with h1 | h2
            · exact h1 ▸ Finset.mem_singleton_self p
            · exfalso; have hm := of_decide_eq_true ha'.2
              rw [Finset.mem_singleton.1 h2] at hm
              exact Finset.notMem_erase p_c Finset.univ hm
          have hobs := obs2_hidden_indist A (D := {C₀}) (P := Finset.univ.erase p_c)
            (fun _ hx _ hy => by rcases hx with rfl; rcases hy with rfl; exact ConfigIndist.refl _ _)
            rfl hβ₀_val hβ₀_hid
          obtain ⟨X₀, hX₀, hcov_X₀⟩ := hconf.2.2.2.2.2 (Finset.univ.erase r₀)
            (Finset.erase_ssubset (Finset.mem_univ r₀))
          obtain ⟨α_X₀, hα_X₀, hX₀_eq⟩ := hconf.2.1 X₀ hX₀
          have htr := obs1_only_on_indist A hconf.2.2.1 hC₀ hβ₀p_only (hobs.1 C₀ rfl)
          have hval_X₀p : ValidSchedFrom A (initMWMRCfg A ids) (α_X₀ ++ β₀p) :=
            (validSchedFrom_append A _ α_X₀ β₀p).2 ⟨hα_X₀, hX₀_eq ▸ htr.1 X₀ hX₀⟩
          let Z₀ := runMWMR A X₀ β₀p
          have hZ₀_eq : Z₀ = runMWMR A (initMWMRCfg A ids) (α_X₀ ++ β₀p) := by
            simp [Z₀, hX₀_eq, runMWMR_append]
          have hcov_Z₀ : Cover A (Finset.univ.erase r₀) (Finset.univ \ {p}) Z₀ :=
            hcov_X₀.of_proc_eq fun q hq => (runMWMR_proc_not_mem A X₀ fun act ha heq => by
              rw [← heq] at hq
              exact (Finset.mem_sdiff.1 hq).2 (by rw [Finset.mem_singleton.1 (hβ₀p_only act ha)]; simp)).symm
          have hind_Z₀ : ConfigIndist {p} Z₀ (runMWMR A C₀ β₀) := by
            have h1 := htr.2 _ ⟨X₀, hX₀, rfl⟩ _ ⟨C₀, hC₀, rfl⟩
            have h2 := (hobs.2 _ (Or.inl ⟨C₀, rfl, rfl⟩) _ (Or.inr rfl)).mono
              (Finset.singleton_subset_iff.2 (Finset.mem_erase.2 ⟨hpc_ne.symm, Finset.mem_univ p⟩))
            exact h1.trans h2
          exact solo_to_reg_fresh_of_indist A ids hinj hsafe h1of hn2 hval_X₀p
            p r₀ (Q := Finset.univ \ {p}) (fun h => (Finset.mem_sdiff.1 h).2 (Finset.mem_singleton_self p))
            (by simpa [hZ₀_eq] using hind_Z₀) (by simpa [hZ₀_eq] using hcov_Z₀) va
        obtain ⟨β, _, _, _, r', hr'_n, _⟩ :=
          hidden_until_poised_outside A ids hinj hsafe h2of hn2 hα₀ Finset.univ p p_c hpc_ne.symm
            (by simpa [hC₀_eq] using hp_cover)
        exact hr'_n (Finset.mem_univ r')
      · have hS_ss : S_reg ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, huniv⟩
        obtain ⟨P', S', D', hsub, hconf'⟩ :=
          confused_inductive_step A ids hinj hsafe h2of hn2 hconf hge2 hS_ss
        have hlt_card : S_reg.card < S'.card := Finset.card_lt_card hsub
        have hS'_le : S'.card ≤ n := by simpa using Finset.card_le_univ S'
        exact ih (n - S'.card) (by omega) P' S' D' rfl (by omega) hconf'

/-- Any `n`-process comparison-based `2`-obstruction-free SWMR implementation satisfying
`HasReadingMapFor n` requires strictly more than `n` registers (`¬ m ≤ n` when `m = n` and `2 ≤ n`). -/
theorem impossibility_two_of_n_regs {n : ℕ} {S V : Type} (A : SWMRAlgo n ℕ S V)
    (ids : Fin n → ℕ) (hinj : Function.Injective ids) (cb : CompBased A)
    (hsafe : HasReadingMapFor n A) (h2of : KObstructionFree 2 n n A) (hn2 : 2 ≤ n) : False := by
  obtain ⟨p₁, r₁, r₂, D, hne, hconf⟩ := confused_base_pair A ids hinj cb hsafe h2of hn2
  exact impossibility_two_of_n_regs_aux A ids hinj hsafe h2of hn2
    (n - ({r₁, r₂} : Finset (Fin n)).card) _ {r₁, r₂} D rfl (by rw [Finset.card_pair hne]) hconf

/-- Pad an `m`-register SWMR algorithm to `n ≥ m` registers (`1 ≤ m`) without changing behavior. -/
def padRegs {m n : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V) (hm : 1 ≤ m) (hmn : m ≤ n) :
    SWMRAlgo n Val S V where
  initVal r := if h : r.1 < m then A.initVal ⟨r.1, h⟩ else A.initVal ⟨0, hm⟩
  initState := A.initState
  opKind := A.opKind
  invoke := A.invoke
  step s := match A.step s with
    | .memOp r op cont => .memOp (Fin.castLE hmn r) op cont
    | .localStep next => .localStep next
    | .returnOp resp next => .returnOp resp next
  init_idle := A.init_idle
  invoke_kind := A.invoke_kind
  memOp_kind := fun s reg op cont out hsome h => by
    cases hst : A.step s <;> rw [hst] at h <;> cases h
    exact A.memOp_kind s _ op cont out hsome hst
  localStep_kind := fun s next hsome h => by
    cases hst : A.step s <;> rw [hst] at h <;> cases h
    exact A.localStep_kind s next hsome hst
  return_kind := fun s resp s' hsome h => by
    cases hst : A.step s <;> rw [hst] at h <;> cases h
    exact A.return_kind s resp s' hsome hst

/-- Comparison-based symmetry lifts across `padRegs`. -/
def padRegs_compBased {m n : ℕ} {Val S V : Type} {A : SWMRAlgo m Val S V}
    (cb : CompBased A) (hm : 1 ≤ m) (hmn : m ≤ n) : CompBased (padRegs A hm hmn) where
  relabelS := cb.relabelS
  relabelV := cb.relabelV
  initVal_inv := fun f hf r => by
    dsimp only [padRegs]; split_ifs
    · exact cb.initVal_inv f hf _
    · exact cb.initVal_inv f hf _
  initState_equiv := cb.initState_equiv
  opKind_equiv := cb.opKind_equiv
  invoke_equiv := cb.invoke_equiv
  step_equiv := fun f hf s => by
    have hse := cb.step_equiv f hf s
    dsimp only [padRegs]
    cases hst : A.step s with
    | memOp reg op cont =>
        rw [hst] at hse
        cases op with
        | read => rcases hse with ⟨cont', hc', hcont⟩; exact ⟨cont', by simp [hc'], hcont⟩
        | write w => rcases hse with ⟨cont', hc', hcont⟩; exact ⟨cont', by simp [hc'], hcont⟩
    | localStep next => rw [hst] at hse; simp [hse]
    | returnOp resp nextIdle => rw [hst] at hse; simp [hse]

private def projPadCfg {m n n' : ℕ} {S V : Type} (hmn : m ≤ n) (C : MWMRCfg n' n S V) :
    MWMRCfg n' m S V where
  mem r := C.mem (Fin.castLE hmn r)
  proc := C.proc

private theorem padRegs_step_couple {m n n' : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (hm : 1 ≤ m) (hmn : m ≤ n) (C : MWMRCfg n' n S V) (act : SchedStep n' Val) :
    projPadCfg hmn (stepMWMR (padRegs A hm hmn) C act) = stepMWMR A (projPadCfg hmn C) act ∧
    stepEnabled (padRegs A hm hmn) C act = stepEnabled A (projPadCfg hmn C) act := by
  unfold stepMWMR stepEnabled projPadCfg
  have hid_eq : (padRegs A hm hmn).isIdle (C.proc act.proc) = A.isIdle (C.proc act.proc) := rfl
  rw [hid_eq]
  dsimp only [padRegs]
  cases act.op? <;> cases hi : A.isIdle (C.proc act.proc)
  · dsimp only
    cases hst : A.step (C.proc act.proc) with
    | memOp reg op cont =>
        dsimp only [baseAtomicStep, applyRW]
        refine ⟨MWMRCfg.ext (funext fun r => ?_) rfl, rfl⟩
        by_cases hr : r = reg
        · subst hr; simp [Function.update_self]
        · have hne : Fin.castLE hmn r ≠ Fin.castLE hmn reg := fun h => hr (Fin.castLE_injective hmn h)
          simp [Function.update_of_ne hr, Function.update_of_ne hne]
    | localStep _ => exact ⟨rfl, rfl⟩
    | returnOp _ _ => exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

private theorem padRegs_run_couple {m n n' : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (hm : 1 ≤ m) (hmn : m ≤ n) (C : MWMRCfg n' n S V) (α : List (SchedStep n' Val)) :
    projPadCfg hmn (runMWMR (padRegs A hm hmn) C α) = runMWMR A (projPadCfg hmn C) α ∧
    (ValidSchedFrom (padRegs A hm hmn) C α ↔ ValidSchedFrom A (projPadCfg hmn C) α) := by
  induction α generalizing C with
  | nil => exact ⟨rfl, Iff.rfl⟩
  | cons act α ih =>
      obtain ⟨hstep, hen⟩ := padRegs_step_couple A hm hmn C act
      obtain ⟨hrun, hval⟩ := ih (stepMWMR (padRegs A hm hmn) C act)
      rw [hstep] at hrun hval
      exact ⟨hrun, by simp only [ValidSchedFrom, hen, hval]⟩

private theorem padRegs_init_proj {m n n' : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (hm : 1 ≤ m) (hmn : m ≤ n) (ids : Fin n' → ℕ) :
    projPadCfg hmn (initMWMRCfg (padRegs A hm hmn) ids) = initMWMRCfg A ids := by
  ext r
  · simp [projPadCfg, initMWMRCfg, padRegs]
  · rfl

private theorem padRegs_extractOps {m n n' : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (hm : 1 ≤ m) (hmn : m ≤ n) (ids : Fin n' → ℕ) (α : List (SchedStep n' Val)) :
    extractOps (padRegs A hm hmn) ids α = extractOps A ids α := by
  let projTr : TraceState n' n Val S V → TraceState n' m Val S V :=
    fun st => ⟨projPadCfg hmn st.cfg, st.stepIdx, st.inflight, st.completed⟩
  suffices h : ∀ (st : TraceState n' n Val S V) (l : List (SchedStep n' Val)),
      projTr (runTrace (padRegs A hm hmn) st l) = runTrace A (projTr st) l by
    have h0 := h (initTraceState (padRegs A hm hmn) ids) α
    have hp0 : projTr (initTraceState (padRegs A hm hmn) ids) = initTraceState A ids :=
      congrArg (fun C => (⟨C, 0, fun _ => none, []⟩ : TraceState n' m Val S V))
        (padRegs_init_proj A hm hmn ids)
    rw [hp0] at h0
    have hc : (runTrace (padRegs A hm hmn) (initTraceState (padRegs A hm hmn) ids) α).completed =
        (runTrace A (initTraceState A ids) α).completed := congrArg TraceState.completed h0
    have hi : (runTrace (padRegs A hm hmn) (initTraceState (padRegs A hm hmn) ids) α).inflight =
        (runTrace A (initTraceState A ids) α).inflight := congrArg TraceState.inflight h0
    unfold extractOps; dsimp only; rw [hc, hi]
  intro st l
  induction l generalizing st with
  | nil => rfl
  | cons act l ih =>
      have hst1 : projTr (stepTrace (padRegs A hm hmn) st act) = stepTrace A (projTr st) act := by
        have hcfg :
            { mem := fun r => (stepMWMR (padRegs A hm hmn) st.cfg act).mem (Fin.castLE hmn r),
              proc := (stepMWMR (padRegs A hm hmn) st.cfg act).proc } =
            stepMWMR A { mem := fun r => st.cfg.mem (Fin.castLE hmn r), proc := st.cfg.proc } act :=
          (padRegs_step_couple A hm hmn st.cfg act).1
        unfold stepTrace; dsimp only [projTr, projPadCfg]
        have hid : (padRegs A hm hmn).isIdle (st.cfg.proc act.proc) = A.isIdle (st.cfg.proc act.proc) := rfl
        rw [hid]
        cases hop : act.op? <;> cases hi : A.isIdle (st.cfg.proc act.proc)
        · cases hst : A.step (st.cfg.proc act.proc) with
          | memOp reg op cont =>
              have hst_pad : (padRegs A hm hmn).step (st.cfg.proc act.proc) =
                  .memOp (Fin.castLE hmn reg) op cont := by simp [padRegs, hst]
              dsimp only; rw [hst_pad]; dsimp only; rw [hcfg]
          | localStep next =>
              have hst_pad : (padRegs A hm hmn).step (st.cfg.proc act.proc) =
                  .localStep next := by simp [padRegs, hst]
              dsimp only; rw [hst_pad]; dsimp only; rw [hcfg]
          | returnOp resp next =>
              have hst_pad : (padRegs A hm hmn).step (st.cfg.proc act.proc) =
                  .returnOp resp next := by simp [padRegs, hst]
              dsimp only; rw [hst_pad]; dsimp only; rw [hcfg]
        · dsimp only; rw [hcfg]
        · dsimp only; rw [hcfg]
        · dsimp only; rw [hcfg]
      rw [runTrace, runTrace, ih, hst1]

private theorem padRegs_hasReadingMapFor {m n n' : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (hm : 1 ≤ m) (hmn : m ≤ n) (hsafe : HasReadingMapFor n' A) :
    HasReadingMapFor n' (padRegs A hm hmn) := by
  intro ids α hinj hval
  have hval' : ValidSchedFrom A (initMWMRCfg A ids) α := by
    rw [← padRegs_init_proj A hm hmn ids]
    exact (padRegs_run_couple A hm hmn _ α).2.1 hval
  simpa [padRegs_extractOps] using hsafe ids α hinj hval'

private theorem padRegs_kObstructionFree {k m n n' : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (hm : 1 ≤ m) (hmn : m ≤ n) (hkof : KObstructionFree k n' m A) :
    KObstructionFree k n' n (padRegs A hm hmn) := by
  intro ids hinj sched hval_inf corr hcorr hcard p hp t0
  have hval_A : ValidInfSched A ids sched := fun t => by
    have hrun := (padRegs_run_couple A hm hmn (initMWMRCfg (padRegs A hm hmn) ids)
      (infPrefix sched t)).1
    have hen := (padRegs_step_couple A hm hmn
      (runMWMR (padRegs A hm hmn) (initMWMRCfg (padRegs A hm hmn) ids) (infPrefix sched t))
      (sched t)).2
    have hv := hval_inf t
    rw [execInf_eq_runMWMR] at hv ⊢
    rw [← padRegs_init_proj A hm hmn ids, ← hrun]
    exact hen.symm.trans hv
  obtain ⟨t, ht0, hproc, hop, hidle, resp, nextIdle, hret⟩ :=
    hkof ids hinj sched hval_A corr hcorr hcard p hp t0
  have hpeq : (execInf (padRegs A hm hmn) ids sched t).proc p = (execInf A ids sched t).proc p := by
    rw [execInf_eq_runMWMR, execInf_eq_runMWMR, ← padRegs_init_proj A hm hmn ids]
    exact congrArg (fun C => C.proc p)
      (padRegs_run_couple A hm hmn (initMWMRCfg (padRegs A hm hmn) ids) (infPrefix sched t)).1
  refine ⟨t, ht0, hproc, hop, ?_, resp, nextIdle, ?_⟩
  · change A.isIdle ((execInf (padRegs A hm hmn) ids sched t).proc p) = false
    rw [hpeq]; exact hidle
  · have hstep : A.step ((execInf (padRegs A hm hmn) ids sched t).proc p) = .returnOp resp nextIdle := by
      rw [hpeq]; exact hret
    change (match A.step ((execInf (padRegs A hm hmn) ids sched t).proc p) with
      | SWMRAction.memOp r op cont => SWMRAction.memOp (Fin.castLE hmn r) op cont
      | SWMRAction.localStep next => SWMRAction.localStep next
      | SWMRAction.returnOp resp next => SWMRAction.returnOp resp next) = SWMRAction.returnOp resp nextIdle
    rw [hstep]

/-- **Theorem 3 (`two_obstruction_free_space_lb`, `ImbsKR17` Theorem 3):** Any `n`-process
comparison-based `2`-obstruction-free SWMR memory implementation satisfying `HasReadingMapFor n`
requires at least `n + 1` MWMR registers whenever `2 ≤ n`. -/
theorem two_obstruction_free_space_lb {n m : ℕ} {S V : Type} (A : SWMRAlgo m ℕ S V)
    (ids : Fin n → ℕ) (hinj : Function.Injective ids) (cb : CompBased A)
    (hsafe : HasReadingMapFor n A) (h2of : KObstructionFree 2 n m A) (hn2 : 2 ≤ n) :
    n + 1 ≤ m := by
  by_contra hlt
  have hmn : m ≤ n := by omega
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h1of : KObstructionFree 1 n 0 A := kObstructionFree_mono (by decide : 1 ≤ 2) h2of
    have hcov0 : Cover A (∅ : Finset (Fin 0)) ∅ (initMWMRCfg A ids) :=
      fun _ h => absurd h (Finset.notMem_empty _)
    obtain ⟨_, _, _, _, r', _, _⟩ :=
      solo_until_first_cover_outside_for A ids hinj hsafe h1of hn2 ⟨0, by omega⟩ (α₀ := [])
        trivial (Finset.notMem_empty _) hcov0
    exact Fin.elim0 r'
  · exact impossibility_two_of_n_regs (padRegs A hm hmn) ids hinj (padRegs_compBased cb hm hmn)
      (padRegs_hasReadingMapFor A hm hmn hsafe) (padRegs_kObstructionFree A hm hmn h2of) hn2

/-- Global-`HasReadingMap` specialization of **Theorem 3**. -/
theorem two_obstruction_free_space_lb_global {n m : ℕ} {S V : Type} (A : SWMRAlgo m ℕ S V)
    (ids : Fin n → ℕ) (hinj : Function.Injective ids) (cb : CompBased A)
    (hsafe : HasReadingMap A) (h2of : KObstructionFree 2 n m A) (hn2 : 2 ≤ n) :
    n + 1 ≤ m :=
  two_obstruction_free_space_lb A ids hinj cb (hsafe n) h2of hn2

/-- **2-Lock-Free Space Lower Bound (`two_lock_free_space_lb`):** Any `n`-process
comparison-based `2`-lock-free SWMR implementation satisfying `HasReadingMapFor n` requires at
least `n + 1` MWMR registers (`2 ≤ n`). -/
theorem two_lock_free_space_lb {n m : ℕ} {S V : Type} (A : SWMRAlgo m ℕ S V)
    (ids : Fin n → ℕ) (hinj : Function.Injective ids) (cb : CompBased A)
    (hsafe : HasReadingMapFor n A) (h2lf : KLockFree 2 n m A) (hn2 : 2 ≤ n) :
    n + 1 ≤ m :=
  two_obstruction_free_space_lb A ids hinj cb hsafe (kLockFree_to_kObstructionFree h2lf) hn2

/-- **Nondeterministic Solo-Refinement Lower Bound (`nondet_two_obstruction_free_space_lb`,
`[ImbsKR17-E5]`):** Every deterministic solo refinement `N.toDet choose hmem` of a
nondeterministic MWMR algorithm satisfying comparison-based symmetry, `HasReadingMapFor n`, and
`2`-obstruction-freedom requires at least `n + 1` MWMR registers (`2 ≤ n`). -/
theorem nondet_two_obstruction_free_space_lb {n m : ℕ} {S V : Type} (N : NondetSWMRAlgo m ℕ S V)
    (choose : S → SWMRAction m ℕ S V) (hmem : ∀ s, choose s ∈ N.stepSet s)
    (ids : Fin n → ℕ) (hinj : Function.Injective ids)
    (cb : CompBased (N.toDet choose hmem)) (hsafe : HasReadingMapFor n (N.toDet choose hmem))
    (h2of : KObstructionFree 2 n m (N.toDet choose hmem)) (hn2 : 2 ≤ n) :
    n + 1 ≤ m :=
  two_obstruction_free_space_lb (N.toDet choose hmem) ids hinj cb hsafe h2of hn2

/-! ## Section 4: Concrete `Figure 1` Confusion Witness and Finite Verification -/

/-- Local states of the `8`-process `8`-register `Figure 1` covering automaton. -/
inductive Fig1State
  | idle
  | cov (r : Fin 8)
  | col
  deriving DecidableEq, Repr

/-- Concrete `8`-register covering algorithm realizing the exact `Figure 1` confusion graph. -/
def fig1Algo : SWMRAlgo 8 ℕ Fig1State ℕ where
  initVal _ := 0
  initState _ := .idle
  opKind
    | .idle => none
    | .cov _ => some true
    | .col => some false
  invoke _
    | .write v => .cov ⟨v % 8, Nat.mod_lt _ (by decide)⟩
    | .collect => .col
  step
    | .idle => .localStep .idle
    | .cov r => .memOp r (.write 0) (fun _ => .cov r)
    | .col => .returnOp (.collectRes []) .idle
  init_idle _ := rfl
  invoke_kind s op _ := by cases op <;> rfl
  memOp_kind s reg op cont out hsome h := by
    cases s <;> cases h; rfl
  localStep_kind s next hsome h := by
    cases s <;> cases h; simp at hsome
  return_kind s resp s' hsome h := by
    cases s <;> cases h; exact ⟨rfl, fun hc => by simp at hc, fun _ => ⟨[], rfl⟩⟩

private def fig1Sched (b₀ b₁ b₂ b₃ : Bool) : List (SchedStep 8 ℕ) :=
  [⟨0, some (.write (if b₀ then 0 else 1))⟩,
   ⟨1, some (.write (if b₁ then 1 else 2))⟩,
   ⟨2, some (.write (if b₂ then 1 else 3))⟩,
   ⟨3, some (.write (if b₃ then 3 else 4))⟩]

private def fig1Cfg (b₀ b₁ b₂ b₃ : Bool) : MWMRCfg 8 8 Fig1State ℕ :=
  runMWMR fig1Algo (initMWMRCfg fig1Algo (fun i : Fin 8 => i.1)) (fig1Sched b₀ b₁ b₂ b₃)

private def fig1D : Set (MWMRCfg 8 8 Fig1State ℕ) :=
  { C | ∃ b₀ b₁ b₂ b₃ : Bool, C = fig1Cfg b₀ b₁ b₂ b₃ }

private theorem fig1_all_valid :
    ∀ b₀ b₁ b₂ b₃ : Bool,
      ValidSchedFrom fig1Algo (initMWMRCfg fig1Algo (fun i : Fin 8 => i.1)) (fig1Sched b₀ b₁ b₂ b₃) := by
  intro b₀ b₁ b₂ b₃
  cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;>
    simp [fig1Sched, ValidSchedFrom, stepEnabled, fig1Algo, SWMRAlgo.isIdle, stepMWMR, initMWMRCfg]

private theorem fig1_indist_P :
    ∀ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : Bool,
      ConfigIndist ({4, 5, 6, 7} : Finset (Fin 8)) (fig1Cfg a₀ a₁ a₂ a₃) (fig1Cfg b₀ b₁ b₂ b₃) := by
  intro a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃
  refine ⟨funext fun r => ?_, fun q hq => ?_⟩
  · revert a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ r; decide
  · revert a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ q hq; decide

private theorem fig1_cond3_pair :
    ∀ (p : Fin 8), p ∉ ({4, 5, 6, 7} : Finset (Fin 8)) →
      ∃ r₁ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)), ∃ r₂ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)),
        r₁ ≠ r₂ ∧ ∀ b₀ b₁ b₂ b₃ : Bool,
          (PoisedWrite fig1Algo p r₁ (fig1Cfg b₀ b₁ b₂ b₃) ∧
            ∃ c₀ c₁ c₂ c₃ : Bool,
              ConfigIndist (Finset.univ.erase p) (fig1Cfg b₀ b₁ b₂ b₃) (fig1Cfg c₀ c₁ c₂ c₃) ∧
              PoisedWrite fig1Algo p r₂ (fig1Cfg c₀ c₁ c₂ c₃)) ∨
          (PoisedWrite fig1Algo p r₂ (fig1Cfg b₀ b₁ b₂ b₃) ∧
            ∃ c₀ c₁ c₂ c₃ : Bool,
              ConfigIndist (Finset.univ.erase p) (fig1Cfg b₀ b₁ b₂ b₃) (fig1Cfg c₀ c₁ c₂ c₃) ∧
              PoisedWrite fig1Algo p r₁ (fig1Cfg c₀ c₁ c₂ c₃)) := by
  intro p hp
  fin_cases p
  · refine ⟨0, by decide, 1, by decide, by decide, fun b₀ b₁ b₂ b₃ => ?_⟩
    cases b₀
    · refine Or.inr ⟨⟨rfl, 0, _, rfl⟩, true, b₁, b₂, b₃,
        ⟨funext fun r => by revert b₁ b₂ b₃ r; decide, fun q hq => by revert b₁ b₂ b₃ q hq; decide⟩,
        ⟨rfl, 0, _, rfl⟩⟩
    · refine Or.inl ⟨⟨rfl, 0, _, rfl⟩, false, b₁, b₂, b₃,
        ⟨funext fun r => by revert b₁ b₂ b₃ r; decide, fun q hq => by revert b₁ b₂ b₃ q hq; decide⟩,
        ⟨rfl, 0, _, rfl⟩⟩
  · refine ⟨1, by decide, 2, by decide, by decide, fun b₀ b₁ b₂ b₃ => ?_⟩
    cases b₁
    · refine Or.inr ⟨⟨rfl, 0, _, rfl⟩, b₀, true, b₂, b₃,
        ⟨funext fun r => by revert b₀ b₂ b₃ r; decide, fun q hq => by revert b₀ b₂ b₃ q hq; decide⟩,
        ⟨rfl, 0, _, rfl⟩⟩
    · refine Or.inl ⟨⟨rfl, 0, _, rfl⟩, b₀, false, b₂, b₃,
        ⟨funext fun r => by revert b₀ b₂ b₃ r; decide, fun q hq => by revert b₀ b₂ b₃ q hq; decide⟩,
        ⟨rfl, 0, _, rfl⟩⟩
  · refine ⟨1, by decide, 3, by decide, by decide, fun b₀ b₁ b₂ b₃ => ?_⟩
    cases b₂
    · refine Or.inr ⟨⟨rfl, 0, _, rfl⟩, b₀, b₁, true, b₃,
        ⟨funext fun r => by revert b₀ b₁ b₃ r; decide, fun q hq => by revert b₀ b₁ b₃ q hq; decide⟩,
        ⟨rfl, 0, _, rfl⟩⟩
    · refine Or.inl ⟨⟨rfl, 0, _, rfl⟩, b₀, b₁, false, b₃,
        ⟨funext fun r => by revert b₀ b₁ b₃ r; decide, fun q hq => by revert b₀ b₁ b₃ q hq; decide⟩,
        ⟨rfl, 0, _, rfl⟩⟩
  · refine ⟨3, by decide, 4, by decide, by decide, fun b₀ b₁ b₂ b₃ => ?_⟩
    cases b₃
    · refine Or.inr ⟨⟨rfl, 0, _, rfl⟩, b₀, b₁, b₂, true,
        ⟨funext fun r => by revert b₀ b₁ b₂ r; decide, fun q hq => by revert b₀ b₁ b₂ q hq; decide⟩,
        ⟨rfl, 0, _, rfl⟩⟩
    · refine Or.inl ⟨⟨rfl, 0, _, rfl⟩, b₀, b₁, b₂, false,
        ⟨funext fun r => by revert b₀ b₁ b₂ r; decide, fun q hq => by revert b₀ b₁ b₂ q hq; decide⟩,
        ⟨rfl, 0, _, rfl⟩⟩
  · exact absurd (by decide : (4 : Fin 8) ∈ ({4, 5, 6, 7} : Finset (Fin 8))) hp
  · exact absurd (by decide : (5 : Fin 8) ∈ ({4, 5, 6, 7} : Finset (Fin 8))) hp
  · exact absurd (by decide : (6 : Fin 8) ∈ ({4, 5, 6, 7} : Finset (Fin 8))) hp
  · exact absurd (by decide : (7 : Fin 8) ∈ ({4, 5, 6, 7} : Finset (Fin 8))) hp

private def fig1Poised (q r : Fin 8) (C : MWMRCfg 8 8 Fig1State ℕ) : Bool :=
  C.proc q == .cov r

private theorem fig1Poised_spec {q r : Fin 8} {C : MWMRCfg 8 8 Fig1State ℕ}
    (h : fig1Poised q r C = true) : PoisedWrite fig1Algo q r C := by
  cases hq : C.proc q with
  | idle => simp [fig1Poised, hq] at h
  | cov r' =>
      simp only [fig1Poised, hq, beq_iff_eq, Fig1State.cov.injEq] at h
      unfold PoisedWrite; rw [hq, h]; exact ⟨rfl, 0, _, rfl⟩
  | col => simp [fig1Poised, hq] at h

/-- Concrete `Figure 1` confusion witness (`8` processes, `8` registers): processes `{4, 5, 6, 7}`
are confused on `{0, 1, 2, 3, 4}` in `fig1D`, verified by finite decidable case analysis. -/
theorem figure1_confused_witness :
    Confused fig1Algo (fun i : Fin 8 => i.1)
      ({4, 5, 6, 7} : Finset (Fin 8)) ({0, 1, 2, 3, 4} : Finset (Fin 8)) fig1D := by
  refine ⟨⟨fig1Cfg true true true true, true, true, true, true, rfl⟩, ?_, ?_, by decide, ?_, ?_⟩
  · rintro _ ⟨b₀, b₁, b₂, b₃, rfl⟩
    exact ⟨fig1Sched b₀ b₁ b₂ b₃, fig1_all_valid b₀ b₁ b₂ b₃, rfl⟩
  · rintro _ ⟨a₀, a₁, a₂, a₃, rfl⟩ _ ⟨b₀, b₁, b₂, b₃, rfl⟩
    exact fig1_indist_P a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃
  · intro p hp
    obtain ⟨r₁, hr₁, r₂, hr₂, hne, hD⟩ := fig1_cond3_pair p hp
    refine ⟨r₁, hr₁, r₂, hr₂, hne, ?_⟩
    rintro _ ⟨b₀, b₁, b₂, b₃, rfl⟩
    rcases hD b₀ b₁ b₂ b₃ with ⟨h1, c₀, c₁, c₂, c₃, hi, h2⟩ | ⟨h2, c₀, c₁, c₂, c₃, hi, h1⟩
    · exact Or.inl ⟨h1, fig1Cfg c₀ c₁ c₂ c₃, ⟨c₀, c₁, c₂, c₃, rfl⟩, hi, h2⟩
    · exact Or.inr ⟨h2, fig1Cfg c₀ c₁ c₂ c₃, ⟨c₀, c₁, c₂, c₃, rfl⟩, hi, h1⟩
  · intro R hR
    have hsub : R ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 8)) := hR.subset
    have hex_miss : ∃ x ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)), x ∉ R := by
      by_contra hnone; push Not at hnone
      exact hR.ne (Finset.Subset.antisymm hsub hnone)
    obtain ⟨x, hxS, hxR⟩ := hex_miss
    have hpick : ∃ b₀ b₁ b₂ b₃ : Bool, ∀ r ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)).erase x,
        ∃ q ∈ (Finset.univ \ ({4, 5, 6, 7} : Finset (Fin 8))),
          fig1Poised q r (fig1Cfg b₀ b₁ b₂ b₃) = true := by
      fin_cases x
      · exact ⟨false, false, false, false, by decide⟩
      · exact ⟨true, false, false, false, by decide⟩
      · exact ⟨true, true, false, false, by decide⟩
      · exact ⟨true, false, true, false, by decide⟩
      · exact ⟨true, false, true, true, by decide⟩
      · exact absurd hxS (by decide)
      · exact absurd hxS (by decide)
      · exact absurd hxS (by decide)
    obtain ⟨b₀, b₁, b₂, b₃, hcov⟩ := hpick
    refine ⟨fig1Cfg b₀ b₁ b₂ b₃, ⟨b₀, b₁, b₂, b₃, rfl⟩, fun r hr => ?_⟩
    obtain ⟨q, hq, hp⟩ := hcov r (Finset.mem_erase.2 ⟨fun h => hxR (h ▸ hr), hsub hr⟩)
    exact ⟨q, hq, fig1Poised_spec hp⟩

/-- Concrete `(n = 2)` space-separation arithmetic check (`k = 1` uses `2` registers whereas
`k = 2`-obstruction-freedom requires at least `3` registers). -/
theorem finite_two_proc_space_gap_witness :
    (2 : ℕ) ≤ 2 ∧ (2 : ℕ) + 1 ≤ 3 ∧ ¬ (2 : ℕ) + 1 ≤ 2 := by
  decide

export PNP.ImbsKR17ConfusionGraphPrimitives (Confused Confused.of_onlyOn
  confused_cond3_iff_cover confused_cond4_iff_connected confused_shrink_proc confused_grow_reg
  soloNext soloNextList soloNextList_props soloNextList_take soloNextList_indist
  writesOnlyIn_singleton_none solo_until_cover_outside_fresh hidden_until_poised_outside)

end PNP.ImbsKR17ConfusionSpaceLBTheorem
