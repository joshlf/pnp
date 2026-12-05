/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FLP85InitialBivalentCore

/-!
# FLP 1985 Impossibility Theorem, Step Preservation, and Sharpness Contrasts

This module completes the formalization of Fischer, Lynch, and Paterson (1985,
`doi:10.1145/3149.214121`), proving **FLP Lemma 3** (bivalent step preservation),
**Flagship Theorem 1** (impossibility of deterministic `1`-crash-resilient asynchronous consensus
for `N ≥ 2` processes via a fair-queue round-robin zero-faulty non-deciding run), and
**Flagship Theorem 2** (tightness/sharpness contrasts for `f = 0` faults, `N = 1` single process,
`f = 1` synchronous 2-round FloodSet consensus, and concrete `N = 2` kernel-checked witnesses).

## Main Theorems

- `flp85_bivalent_step_preservation` (**FLP Lemma 3**): From any reachable bivalent configuration
  `C` and any applicable event `e`, there exists a finite `e`-free applicable schedule `σ` such
  that `stepConfig P (applySched P C σ) e` remains bivalent.
- `exists_zeroFaulty_nondeciding_run`: From any reachable bivalent configuration, fair-queue
  round-robin scheduling of FLP Lemma 3 constructs an infinite zero-faulty, multiplicity-fair
  admissible run that never decides.
- `flp85_impossibility_theorem` (**Flagship Theorem 1 — FLP 1985 Impossibility**): For every
  `N ≥ 2` and every deterministic asynchronous consensus protocol `P : ConsensusProtocol N State Msg`,
  `¬ (PartiallyCorrect P ∧ TotalCorrect P)`.
- `flp85_impossibility_theorem_valid`: Validity-hypothesis corollary:
  `¬ (Agreement P ∧ Valid P ∧ TotalCorrect P)`.
- `flp85_zero_fault_solvable` (**`f = 0` Sharpness**): Explicit deterministic coordinator protocol
  `zeroFaultCoordProtocol N` solving asynchronous consensus with Agreement, Validity,
  Nontriviality, and all-process `0`-fault termination for all `N ≥ 1`.
- `flp85_single_process_trivial` (**`N = 1` Triviality**): Single-process consensus terminates in
  one step with zero faults.
- `flp85_sync_floodset_solvable` (**Synchronous `f = 1` Contrast**): Explicit 2-round synchronous
  FloodSet consensus tolerating `1` asymmetric partial-send crash fault for all `N ≥ 2`.
- `flp85_concrete_n2_witnesses` (**Kernel-Checked `N = 2` Witnesses**): Concrete bivalent initial
  configuration and commuting non-null disjoint message-delivery steps verified directly.
-/

namespace PNP.FLP85ImpossibilityTheorem

open PNP.FLP85AsyncConsensusCore
open PNP.FLP85InitialBivalentCore

/-! ## Section 1: FLP Lemma 3 — Bivalent Step Preservation -/

/-- Split a list at the first occurrence of an element `a ∈ l`: `l = l₁ ++ a :: l₂` with `a ∉ l₁`. -/
theorem split_first_mem {α : Type} [DecidableEq α] (a : α) :
    ∀ (l : List α), a ∈ l → ∃ l₁ l₂ : List α, l = l₁ ++ a :: l₂ ∧ a ∉ l₁ := by
  intro l
  induction l with
  | nil =>
    intro h
    exact False.elim (List.not_mem_nil h)
  | cons x tl ih =>
    intro hmem
    by_cases hxa : x = a
    · subst hxa
      exact ⟨[], tl, rfl, List.not_mem_nil⟩
    · have htl : a ∈ tl := by
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact False.elim (hxa rfl)
        · exact hmem'
      rcases ih htl with ⟨l₁, l₂, heq, hnot⟩
      refine ⟨x :: l₁, l₂, by simp [heq], ?_⟩
      intro hcons
      rcases List.mem_cons.mp hcons with hEq | hin
      · exact hxa hEq.symm
      · exact hnot hin

/-- **FLP Lemma 3 (Bivalent Step Preservation, Fischer–Lynch–Paterson 1985):**
Given `2 ≤ N`, `Agreement P`, `TotalCorrect P`, a reachable bivalent configuration `C`, and any
event `e` applicable to `C`, there exists a finite `e`-free schedule `σ` applicable to `C` such
that `e` remains applicable to `applySched P C σ` and `stepConfig P (applySched P C σ) e` is still
bivalent. -/
theorem flp85_bivalent_step_preservation {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    {P : ConsensusProtocol N State Msg} (hN : 2 ≤ N)
    (hagree : Agreement P) (htot : TotalCorrect P)
    {C : Config N State Msg} (hC : Reachable P C) (hbiv : IsBivalent P C)
    {e : Event N Msg} (happe : Applicable C e) :
    ∃ σ : Schedule N Msg,
      ApplicableSched P C σ ∧ e ∉ σ ∧
      Applicable (applySched P C σ) e ∧
      IsBivalent P (stepConfig P (applySched P C σ) e) := by
  classical
  by_contra hno
  push Not at hno
  -- Every `D ∈ 𝒟` (reached by an `e`-free schedule followed by `e`) is univalent.
  have hD_univalent : ∀ (σ : Schedule N Msg),
      ApplicableSched P C σ → e ∉ σ →
      ∃ b : Bool, IsValValent P (stepConfig P (applySched P C σ) e) b := by
    intro σ hσ hfree
    have happe' : Applicable (applySched P C σ) e := applicable_of_event_free P C σ hfree happe
    have hnbiv : ¬ IsBivalent P (stepConfig P (applySched P C σ) e) := hno σ hσ hfree happe'
    have hreachD : Reachable P (stepConfig P (applySched P C σ) e) :=
      reachable_trans P hC
        (reachableFrom_trans P ⟨σ, hσ, rfl⟩ (reachableFrom_step P happe'))
    exact exists_isValValent_of_not_bivalent (reachable_exists_reachableVal hN htot hreachD) hnbiv
  -- Claim 1: `𝒟` contains both a `0`-valent and a `1`-valent configuration.
  have hD_both : ∀ b : Bool,
      ∃ σ : Schedule N Msg,
        ApplicableSched P C σ ∧ e ∉ σ ∧
        IsValValent P (stepConfig P (applySched P C σ) e) b := by
    intro b
    have hrval : ReachableVal P C b := by
      cases b
      · exact hbiv.1
      · exact hbiv.2
    rcases hrval with ⟨E, ⟨τ, hτ_app, rfl⟩, hEdec⟩
    by_cases hmem : e ∈ τ
    · rcases split_first_mem e τ hmem with ⟨τ₁, τ₂, rfl, hfree₁⟩
      rw [applicableSched_append, applicableSched_cons] at hτ_app
      rcases hτ_app with ⟨hτ₁_app, happe₁, hτ₂_app⟩
      set D := stepConfig P (applySched P C τ₁) e
      have hD_reaches : ReachableVal P D b := by
        refine ⟨applySched P D τ₂, ⟨τ₂, hτ₂_app, rfl⟩, ?_⟩
        rw [applySched_append, applySched_cons] at hEdec
        exact hEdec
      rcases hD_univalent τ₁ hτ₁_app hfree₁ with ⟨b', hb'⟩
      have heq : b' = b := by
        cases b <;> cases b'
        · rfl
        · exact False.elim (hb'.2 hD_reaches)
        · exact False.elim (hb'.2 hD_reaches)
        · rfl
      subst heq
      exact ⟨τ₁, hτ₁_app, hfree₁, hb'⟩
    · have happe_E : Applicable (applySched P C τ) e := applicable_of_event_free P C τ hmem happe
      have hreach_De : Reachable P (stepConfig P (applySched P C τ) e) :=
        reachable_trans P hC
          (reachableFrom_trans P ⟨τ, hτ_app, rfl⟩ (reachableFrom_step P happe_E))
      have hdec_De : HasDecision (stepConfig P (applySched P C τ) e) b :=
        hasDecision_stepConfig_mono P e hEdec
      exact ⟨τ, hτ_app, hmem, isValValent_of_hasDecision hagree hreach_De hdec_De⟩
  -- Claim 2 (Neighbors): Walk along an `e`-free schedule from `C` to find adjacent `C₀, C₁ = e'(C₀)`
  -- whose `e`-successors `D₀, D₁` have opposite valencies (`b₀` vs `!b₀`).
  rcases hD_univalent [] trivial List.not_mem_nil with ⟨b₀, hb₀_root⟩
  rcases hD_both (!b₀) with ⟨σ_t, hσt_app, hσt_free, hb₀_target⟩
  let valBit : Fin (σ_t.length + 1) → Bool := fun k =>
    if IsValValent P (stepConfig P (applySched P C (σ_t.take k.val)) e) (!b₀)
    then true else false
  have hvalBit_spec : ∀ k : Fin (σ_t.length + 1),
      IsValValent P (stepConfig P (applySched P C (σ_t.take k.val)) e)
        (if valBit k = true then !b₀ else b₀) := by
    intro k
    have htake_app : ApplicableSched P C (σ_t.take k.val) :=
      applicableSched_take P C σ_t k.val hσt_app
    have htake_free : e ∉ σ_t.take k.val := fun hm => hσt_free (List.mem_of_mem_take hm)
    dsimp only [valBit]
    by_cases h1 : IsValValent P (stepConfig P (applySched P C (σ_t.take k.val)) e) (!b₀)
    · simp [h1]
    · simp only [h1, ↓reduceIte, Bool.false_eq_true]
      rcases hD_univalent (σ_t.take k.val) htake_app htake_free with ⟨b, hb⟩
      by_cases hbb : b = !b₀
      · subst hbb
        exact False.elim (h1 hb)
      · have hbeq : b = b₀ := by
          cases b <;> cases b₀ <;> simp_all
        subst hbeq
        exact hb
  have hstart : valBit ⟨0, Nat.zero_lt_succ _⟩ = false := by
    dsimp only [valBit]
    have hnot : ¬ IsValValent P (stepConfig P C e) (!b₀) := by
      intro hneg
      have heq := isValValent_unique hb₀_root hneg
      cases b₀ <;> cases heq
    simp [hnot]
  have hend : valBit ⟨σ_t.length, Nat.lt_succ_self _⟩ = true := by
    dsimp only [valBit]
    simp [List.take_length, hb₀_target]
  rcases exists_adjacent_switch valBit hstart hend with ⟨k, hk0, hk1⟩
  let σ₀ := σ_t.take k.val
  let e' := σ_t[k.val]
  let C₀ := applySched P C σ₀
  let C₁ := stepConfig P C₀ e'
  let D₀ := stepConfig P C₀ e
  let D₁ := stepConfig P C₁ e
  have hσ₀_app : ApplicableSched P C σ₀ := applicableSched_take P C σ_t k.val hσt_app
  have hσ₀_free : e ∉ σ₀ := fun hm => hσt_free (List.mem_of_mem_take hm)
  have hC₀_reach : Reachable P C₀ := reachable_trans P hC ⟨σ₀, hσ₀_app, rfl⟩
  have htake_succ : σ_t.take (k.val + 1) = σ₀ ++ [e'] := List.take_succ_eq_append_getElem k.isLt
  have hC₁_eq : applySched P C (σ_t.take (k.val + 1)) = C₁ := by
    rw [htake_succ, applySched_append]
    rfl
  have hD₀_val : IsValValent P D₀ b₀ := by
    have h := hvalBit_spec ⟨k.val, by omega⟩
    rw [hk0] at h
    exact h
  have hD₁_val : IsValValent P D₁ (!b₀) := by
    have h := hvalBit_spec ⟨k.val + 1, by omega⟩
    rw [hk1] at h
    simpa [hC₁_eq] using h
  have happe_C₀ : Applicable C₀ e := applicable_of_event_free P C σ₀ hσ₀_free happe
  have happe'_C₀ : Applicable C₀ e' := by
    have h1 := applicableSched_take P C σ_t (k.val + 1) hσt_app
    rw [htake_succ, applicableSched_append] at h1
    exact h1.2.1
  have hne_ee' : e' ≠ e := by
    intro hEq
    apply hσt_free
    rw [← hEq]
    exact List.getElem_mem k.isLt
  have happe_C₁ : Applicable C₁ e := applicable_stepConfig_of_ne P C₀ hne_ee' happe_C₀
  -- Claim 3: Case split on whether `e'` and `e` execute on distinct or identical processes.
  by_cases hproc : e'.proc = e.proc
  · -- Same process `p = e.proc = e'.proc`: run a `p`-free deciding schedule `τ` from `C₀`,
    -- then commute both `[e]` and `[e', e]` past `τ` using FLP Lemma 1.
    rcases exists_procFree_deciding_sched hN htot hC₀_reach e.proc with
      ⟨τ, b_A, hτ_app, hτ_free, hA_dec⟩
    -- Commute `e` with `τ`: `D₀` reaches `stepConfig P A e`, which has decision `b_A`.
    rcases commute_event_sched P C₀ τ hτ_free happe_C₀ hτ_app with ⟨hD₀_τ, _, hcomm₀⟩
    have hD₀_reaches : ReachableVal P D₀ b_A := by
      refine ⟨applySched P D₀ τ, ⟨τ, hD₀_τ, rfl⟩, ?_⟩
      rw [hcomm₀]
      exact hasDecision_stepConfig_mono P e hA_dec
    -- Commute `[e', e]` with `τ`: `D₁` reaches `applySched P A [e', e]`, which has decision `b_A`.
    have hdisj : DisjointProcs [e', e] τ := by
      intro x hx y hy
      rcases List.mem_cons.mp hx with rfl | hx'
      · rw [hproc]
        exact Ne.symm (hτ_free y hy)
      · rcases List.mem_cons.mp hx' with rfl | hnil
        · exact Ne.symm (hτ_free y hy)
        · exact False.elim (List.not_mem_nil hnil)
    have hpair_app : ApplicableSched P C₀ [e', e] := ⟨happe'_C₀, happe_C₁, trivial⟩
    rcases flp85_lemma1_commutativity P C₀ [e', e] τ hdisj hpair_app hτ_app with ⟨h12, _, hcomm₁⟩
    rw [applicableSched_append] at h12
    have hD₁_τ : ApplicableSched P D₁ τ := h12.2
    have hD₁_reaches : ReachableVal P D₁ b_A := by
      refine ⟨applySched P D₁ τ, ⟨τ, hD₁_τ, rfl⟩, ?_⟩
      change HasDecision (applySched P (applySched P C₀ [e', e]) τ) b_A
      rw [← applySched_append, hcomm₁, applySched_append]
      exact hasDecision_applySched_mono P [e', e] hA_dec
    -- Now `D₀` (`b₀`-valent) and `D₁` (`(!b₀)`-valent) both reach `b_A`: contradiction!
    cases b_A <;> cases b₀
    · exact hD₁_val.2 hD₁_reaches
    · exact hD₀_val.2 hD₀_reaches
    · exact hD₀_val.2 hD₀_reaches
    · exact hD₁_val.2 hD₁_reaches
  · -- Distinct processes `e'.proc ≠ e.proc`: `e` and `e'` commute by FLP Lemma 1, so `D₁ = e'(D₀)`
    -- is reachable from `D₀`, contradicting opposite valencies.
    rcases commute_event_event P C₀ hproc happe'_C₀ happe_C₀ with ⟨_, happe'_D₀, hcomm⟩
    have hD₀_to_D₁ : ReachableFrom P D₀ D₁ := by
      refine ⟨[e'], ⟨happe'_D₀, trivial⟩, ?_⟩
      simpa [D₀, D₁, C₁] using hcomm.symm
    have hD₀_reaches_neg : ReachableVal P D₀ (!b₀) :=
      reachableVal_of_reachableFrom hD₀_to_D₁ hD₁_val.1
    exact hD₀_val.2 hD₀_reaches_neg

/-! ## Section 2: Fair-Queue Round-Robin Infinite Bivalent Run & FLP Impossibility Theorem -/

/-- Advance a FIFO message queue across a finite schedule `σ` starting from configuration `C`. -/
def updateQueueSched {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) :
    Config N State Msg → List (Fin N × Msg) → Schedule N Msg → List (Fin N × Msg)
  | _, q, [] => q
  | C, q, e :: σ =>
    let out := (P.step e.proc (C.state e.proc) (C.decided e.proc) e.msg).2.2
    updateQueueSched P (stepConfig P C e) (updateQueue q e out) σ

/-- `updateQueueSched` distributes over schedule concatenation. -/
theorem updateQueueSched_append {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (C : Config N State Msg)
    (q : List (Fin N × Msg)) (σ₁ σ₂ : Schedule N Msg) :
    updateQueueSched P C q (σ₁ ++ σ₂) =
      updateQueueSched P (applySched P C σ₁) (updateQueueSched P C q σ₁) σ₂ := by
  induction σ₁ generalizing C q with
  | nil => rfl
  | cons e σ₁ ih => exact ih (stepConfig P C e) _

/-- `updateQueueSched` maintains exact multiset equality with `(applySched P C σ).buf`. -/
theorem ofList_updateQueueSched {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (C : Config N State Msg)
    (q : List (Fin N × Msg)) (hq : Multiset.ofList q = C.buf) (σ : Schedule N Msg) :
    Multiset.ofList (updateQueueSched P C q σ) = (applySched P C σ).buf := by
  induction σ generalizing C q with
  | nil => exact hq
  | cons e σ ih =>
    apply ih (stepConfig P C e)
    simp only [stepConfig]
    rw [ofList_updateQueue, hq]

/-- A stage state in the fair-queue round-robin FLP adversary: a reachable bivalent configuration
paired with an explicit FIFO list representing its message buffer. -/
private structure BivStage {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) where
  -- Reachable bivalent configuration at the start of the stage.
  cfg : Config N State Msg
  -- Explicit FIFO message queue matching `cfg.buf`.
  queue : List (Fin N × Msg)
  -- Proof that `cfg` is reachable.
  hreach : Reachable P cfg
  -- Proof that `cfg` is bivalent.
  hbiv : IsBivalent P cfg
  -- Multiset correspondence between `queue` and `cfg.buf`.
  hqueue : Multiset.ofList queue = cfg.buf

/-- Target fairness event for stage `k`: even stages poll round-robin process `(k / 2) % N`,
while odd stages deliver the head of the FIFO message queue (or poll process `0` if empty). -/
private def stageTargetEvent {N : ℕ} {Msg : Type} (hN : 2 ≤ N)
    (k : ℕ) (q : List (Fin N × Msg)) : Event N Msg :=
  if k % 2 = 0 then
    ⟨⟨(k / 2) % N, Nat.mod_lt _ (by omega)⟩, none⟩
  else
    match q with
    | [] => ⟨⟨0, by omega⟩, none⟩
    | hd :: _ => ⟨hd.1, some hd.2⟩

/-- `stageTargetEvent` is always applicable to a configuration whose buffer matches `q`. -/
private theorem stageTargetEvent_applicable {N : ℕ} {State Msg : Type}
    (hN : 2 ≤ N) (k : ℕ) (C : Config N State Msg)
    (q : List (Fin N × Msg)) (hq : Multiset.ofList q = C.buf) :
    Applicable C (stageTargetEvent hN k q) := by
  unfold stageTargetEvent
  split_ifs with heven
  · exact trivial
  · cases q with
    | nil => exact trivial
    | cons hd tl =>
      simp only [Applicable]
      rw [← hq, Multiset.mem_coe]
      exact List.mem_cons_self ..

-- Choose the finite `e`-free prefix schedule `σ` from FLP Lemma 3 for stage `k`.
private noncomputable def stagePrefix {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    {P : ConsensusProtocol N State Msg} (hN : 2 ≤ N)
    (hagree : Agreement P) (htot : TotalCorrect P)
    (k : ℕ) (s : BivStage P) : Schedule N Msg :=
  Classical.choose
    (flp85_bivalent_step_preservation hN hagree htot s.hreach s.hbiv
      (stageTargetEvent_applicable hN k s.cfg s.queue s.hqueue))

-- Specification of `stagePrefix`: applicable, target-event-free, and preserves bivalence after
-- applying the target event.
private theorem stagePrefix_spec {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    {P : ConsensusProtocol N State Msg} (hN : 2 ≤ N)
    (hagree : Agreement P) (htot : TotalCorrect P)
    (k : ℕ) (s : BivStage P) :
    let e := stageTargetEvent hN k s.queue
    let σ := stagePrefix hN hagree htot k s
    ApplicableSched P s.cfg σ ∧ e ∉ σ ∧
      Applicable (applySched P s.cfg σ) e ∧
      IsBivalent P (stepConfig P (applySched P s.cfg σ) e) :=
  Classical.choose_spec
    (flp85_bivalent_step_preservation hN hagree htot s.hreach s.hbiv
      (stageTargetEvent_applicable hN k s.cfg s.queue s.hqueue))

-- Advance the `BivStage` by executing `stagePrefix ++ [stageTargetEvent]`.
private noncomputable def nextBivStage {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    {P : ConsensusProtocol N State Msg} (hN : 2 ≤ N)
    (hagree : Agreement P) (htot : TotalCorrect P)
    (k : ℕ) (s : BivStage P) : BivStage P :=
  let e := stageTargetEvent hN k s.queue
  let σ := stagePrefix hN hagree htot k s
  let hspec := stagePrefix_spec hN hagree htot k s
  let block := σ ++ [e]
  { cfg := applySched P s.cfg block
    queue := updateQueueSched P s.cfg s.queue block
    hreach := by
      have hblock_app : ApplicableSched P s.cfg block := by
        rw [applicableSched_append]
        exact ⟨hspec.1, hspec.2.2.1, trivial⟩
      exact reachable_trans P s.hreach ⟨block, hblock_app, rfl⟩
    hbiv := by
      simpa [block, applySched_append] using hspec.2.2.2
    hqueue := ofList_updateQueueSched P s.cfg s.queue s.hqueue block }

-- Infinite sequence of bivalent stages generated from an initial reachable bivalent stage `s₀`.
private noncomputable def bivStages {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    {P : ConsensusProtocol N State Msg} (hN : 2 ≤ N)
    (hagree : Agreement P) (htot : TotalCorrect P)
    (s₀ : BivStage P) : ℕ → BivStage P
  | 0 => s₀
  | k + 1 => nextBivStage hN hagree htot k (bivStages hN hagree htot s₀ k)

/-- Cumulative start time of stage `k` given a sequence of non-empty schedule blocks. -/
def blockStart {N : ℕ} {Msg : Type} (blocks : ℕ → Schedule N Msg) : ℕ → ℕ
  | 0 => 0
  | k + 1 => blockStart blocks k + (blocks k).length

/-- When every block has positive length, `blockStart` is strictly increasing. -/
theorem blockStart_lt_succ {N : ℕ} {Msg : Type}
    (blocks : ℕ → Schedule N Msg) (hpos : ∀ k, 0 < (blocks k).length) (k : ℕ) :
    blockStart blocks k < blockStart blocks (k + 1) := by
  have := hpos k
  simp only [blockStart]
  omega

/-- Monotonicity of `blockStart`. -/
theorem blockStart_mono {N : ℕ} {Msg : Type}
    (blocks : ℕ → Schedule N Msg) :
    ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → blockStart blocks k₁ ≤ blockStart blocks k₂ := by
  intro k₁ k₂ hle
  induction hle with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    simp only [blockStart]
    omega

/-- When every block has positive length, `k ≤ blockStart blocks k`. -/
theorem le_blockStart {N : ℕ} {Msg : Type}
    (blocks : ℕ → Schedule N Msg) (hpos : ∀ k, 0 < (blocks k).length) (k : ℕ) :
    k ≤ blockStart blocks k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hlt := blockStart_lt_succ blocks hpos k
    omega

/-- Map global time `t : ℕ` to its unique `(stage, offset)` coordinates `(k, j)`. -/
def locateBlock {N : ℕ} {Msg : Type} (blocks : ℕ → Schedule N Msg) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | t + 1 =>
    let kj := locateBlock blocks t
    if kj.2 + 1 < (blocks kj.1).length then (kj.1, kj.2 + 1) else (kj.1 + 1, 0)

/-- Correctness invariant of `locateBlock`: the offset is strictly within the block and
`blockStart k + j = t`. -/
theorem locateBlock_spec {N : ℕ} {Msg : Type}
    (blocks : ℕ → Schedule N Msg) (hpos : ∀ k, 0 < (blocks k).length) (t : ℕ) :
    (locateBlock blocks t).2 < (blocks (locateBlock blocks t).1).length ∧
      blockStart blocks (locateBlock blocks t).1 + (locateBlock blocks t).2 = t := by
  induction t with
  | zero =>
    exact ⟨hpos 0, rfl⟩
  | succ t ih =>
    rcases ih with ⟨hlt, hsum⟩
    unfold locateBlock
    dsimp only
    split_ifs with hnext
    · dsimp only
      exact ⟨hnext, by omega⟩
    · dsimp only
      have heq : (locateBlock blocks t).2 + 1 = (blocks (locateBlock blocks t).1).length := by
        omega
      refine ⟨hpos _, ?_⟩
      simp only [blockStart]
      omega

/-- Uniqueness of `(k, j)` coordinates for `blockStart`: `locateBlock (blockStart k + j) = (k, j)`
whenever `j < (blocks k).length`. -/
theorem locateBlock_eq_of_coords {N : ℕ} {Msg : Type}
    (blocks : ℕ → Schedule N Msg) (hpos : ∀ k, 0 < (blocks k).length)
    {k j : ℕ} (hj : j < (blocks k).length) :
    locateBlock blocks (blockStart blocks k + j) = (k, j) := by
  rcases locateBlock_spec blocks hpos (blockStart blocks k + j) with ⟨hlt', hsum'⟩
  set k' := (locateBlock blocks (blockStart blocks k + j)).1
  set j' := (locateBlock blocks (blockStart blocks k + j)).2
  have hk_eq : k' = k := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : blockStart blocks (k' + 1) ≤ blockStart blocks k :=
        blockStart_mono blocks (Nat.succ_le_of_lt hlt)
      simp only [blockStart] at h1
      omega
    · have h1 : blockStart blocks (k + 1) ≤ blockStart blocks k' :=
        blockStart_mono blocks (Nat.succ_le_of_lt hgt)
      simp only [blockStart] at h1
      omega
  have hj_eq : j' = j := by
    rw [hk_eq] at hsum'
    omega
  exact Prod.ext hk_eq hj_eq

/-- Flatten an infinite sequence of non-empty schedule blocks into a single infinite run `ℕ → Event`. -/
def flattenBlocks {N : ℕ} {Msg : Type}
    (blocks : ℕ → Schedule N Msg) (hpos : ∀ k, 0 < (blocks k).length) (t : ℕ) : Event N Msg :=
  (blocks (locateBlock blocks t).1)[(locateBlock blocks t).2]'(locateBlock_spec blocks hpos t).1

/-- Indexing `flattenBlocks` at `blockStart k + j` retrieves `(blocks k)[j]`. -/
theorem flattenBlocks_at {N : ℕ} {Msg : Type}
    (blocks : ℕ → Schedule N Msg) (hpos : ∀ k, 0 < (blocks k).length)
    {k j : ℕ} (hj : j < (blocks k).length) :
    flattenBlocks blocks hpos (blockStart blocks k + j) = (blocks k)[j] := by
  unfold flattenBlocks
  have hloc := locateBlock_eq_of_coords blocks hpos hj
  grind

/-- Queue trajectory along an arbitrary infinite run `ρ` starting from `(C₀, q₀)`. -/
def runQueue {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (C₀ : Config N State Msg)
    (q₀ : List (Fin N × Msg)) (ρ : ℕ → Event N Msg) : ℕ → List (Fin N × Msg)
  | 0 => q₀
  | t + 1 =>
    let C := runConfig P C₀ ρ t
    let e := ρ t
    let out := (P.step e.proc (C.state e.proc) (C.decided e.proc) e.msg).2.2
    updateQueue (runQueue P C₀ q₀ ρ t) e out

/-- `runQueue` maintains exact multiset equality with `(runConfig P C₀ ρ t).buf`. -/
theorem ofList_runQueue {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (C₀ : Config N State Msg)
    (q₀ : List (Fin N × Msg)) (hq₀ : Multiset.ofList q₀ = C₀.buf)
    (ρ : ℕ → Event N Msg) (t : ℕ) :
    Multiset.ofList (runQueue P C₀ q₀ ρ t) = (runConfig P C₀ ρ t).buf := by
  induction t with
  | zero => exact hq₀
  | succ t ih =>
    simp only [runQueue, runConfig, stepConfig]
    rw [ofList_updateQueue, ih]

/-- `prefAfter` starting from `runQueue P C₀ q₀ ρ t` remains a prefix of `runQueue P C₀ q₀ ρ (t + d)`
for every offset `d`. -/
theorem prefAfter_isPrefix_runQueue {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (C₀ : Config N State Msg)
    (q₀ : List (Fin N × Msg)) (ρ : ℕ → Event N Msg) (t d : ℕ) :
    prefAfter ρ t (runQueue P C₀ q₀ ρ t) d <+: runQueue P C₀ q₀ ρ (t + d) := by
  induction d with
  | zero =>
    simp [prefAfter]
  | succ d ih =>
    rw [← Nat.add_assoc, prefAfter, runQueue]
    exact isPrefix_erasePref_updateQueue ih (ρ (t + d)) _

-- Helper: `Multiset.count` on `Multiset.ofList l` matches `List.count` for any `LawfulBEq`.
private theorem count_ofList_eq {α : Type} [DecidableEq α] [BEq α] [LawfulBEq α]
    (x : α) (l : List α) :
    (Multiset.ofList l).count x = l.count x := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    by_cases hax : a = x
    · subst hax
      change (a ::ₘ Multiset.ofList tl).count a = (a :: tl).count a
      rw [Multiset.count_cons_self, List.count_cons_self, ih]
    · have hne : (a == x) = false := beq_false_of_ne hax
      change (a ::ₘ Multiset.ofList tl).count x = (a :: tl).count x
      rw [Multiset.count_cons_of_ne (Ne.symm hax), List.count_cons, hne, ih]
      simp

/-- **Infinite Zero-Faulty Multiplicity-Fair Non-Deciding Run:**
Under `2 ≤ N`, `Agreement P`, and `TotalCorrect P`, from any reachable bivalent configuration `C₀`
there exists an infinite zero-faulty, multiplicity-fair admissible run starting from `C₀` that
never reaches a deciding configuration. -/
theorem exists_zeroFaulty_nondeciding_run {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    {P : ConsensusProtocol N State Msg} (hN : 2 ≤ N)
    (hagree : Agreement P) (htot : TotalCorrect P)
    {C₀ : Config N State Msg} (hC₀ : Reachable P C₀) (hbiv₀ : IsBivalent P C₀) :
    ∃ ρ : ℕ → Event N Msg,
      ZeroFaultyAdmissibleRun P C₀ ρ ∧ ¬ DecidingRun P C₀ ρ := by
  obtain ⟨q₀, hq₀⟩ := Quotient.exists_rep C₀.buf
  have hq₀' : Multiset.ofList q₀ = C₀.buf := hq₀
  let s₀ : BivStage P := ⟨C₀, q₀, hC₀, hbiv₀, hq₀'⟩
  let stages : ℕ → BivStage P := bivStages hN hagree htot s₀
  let blocks : ℕ → Schedule N Msg := fun k =>
    stagePrefix hN hagree htot k (stages k) ++ [stageTargetEvent hN k (stages k).queue]
  have hpos : ∀ k : ℕ, 0 < (blocks k).length := by
    intro k
    simp [blocks]
  let ρ : ℕ → Event N Msg := flattenBlocks blocks hpos
  have hρ_at : ∀ {k j : ℕ} (hj : j < (blocks k).length),
      ρ (blockStart blocks k + j) = (blocks k)[j]'hj :=
    fun hj => flattenBlocks_at blocks hpos hj
  -- Step 1: Align `runConfig` and `runQueue` with `stages` at every `(k, j)` coordinate.
  have hstage_align : ∀ k : ℕ,
      runConfig P C₀ ρ (blockStart blocks k) = (stages k).cfg ∧
      runQueue P C₀ q₀ ρ (blockStart blocks k) = (stages k).queue := by
    intro k
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      have hinner : ∀ j ≤ (blocks k).length,
          runConfig P C₀ ρ (blockStart blocks k + j) =
            applySched P (stages k).cfg ((blocks k).take j) ∧
          runQueue P C₀ q₀ ρ (blockStart blocks k + j) =
            updateQueueSched P (stages k).cfg (stages k).queue ((blocks k).take j) := by
        intro j hj
        induction j with
        | zero =>
          simpa [applySched, updateQueueSched] using ih
        | succ j ihj =>
          have hlt : j < (blocks k).length := Nat.lt_of_succ_le hj
          rcases ihj (Nat.le_of_lt hlt) with ⟨hcfg_j, hq_j⟩
          have hev_j : ρ (blockStart blocks k + j) = (blocks k)[j] :=
            flattenBlocks_at blocks hpos hlt
          have htake : (blocks k).take (j + 1) = (blocks k).take j ++ [(blocks k)[j]] :=
            List.take_succ_eq_append_getElem hlt
          constructor
          · rw [← Nat.add_assoc, runConfig, hcfg_j, hev_j, htake, applySched_append]
            rfl
          · rw [← Nat.add_assoc, runQueue, hcfg_j, hq_j, hev_j, htake, updateQueueSched_append]
            rfl
      rcases hinner (blocks k).length (Nat.le_refl _) with ⟨hcfg_end, hq_end⟩
      rw [List.take_length] at hcfg_end hq_end
      exact ⟨hcfg_end, hq_end⟩
  have hcoord_cfg : ∀ (k j : ℕ), j ≤ (blocks k).length →
      runConfig P C₀ ρ (blockStart blocks k + j) =
        applySched P (stages k).cfg ((blocks k).take j) := by
    intro k j hj
    induction j with
    | zero => simpa using (hstage_align k).1
    | succ j ihj =>
      have hlt : j < (blocks k).length := Nat.lt_of_succ_le hj
      have hev_j : ρ (blockStart blocks k + j) = (blocks k)[j] :=
        flattenBlocks_at blocks hpos hlt
      have htake : (blocks k).take (j + 1) = (blocks k).take j ++ [(blocks k)[j]] :=
        List.take_succ_eq_append_getElem hlt
      rw [← Nat.add_assoc, runConfig, ihj (Nat.le_of_lt hlt), hev_j, htake, applySched_append]
      rfl
  -- Step 2: `ValidRun P C₀ ρ`.
  have hvalid : ValidRun P C₀ ρ := by
    intro t
    rcases locateBlock_spec blocks hpos t with ⟨hlt, hsum⟩
    set k := (locateBlock blocks t).1
    set j := (locateBlock blocks t).2
    rw [← hsum, hcoord_cfg k j (Nat.le_of_lt hlt), hρ_at hlt]
    have hspec := stagePrefix_spec hN hagree htot k (stages k)
    have hblock_app : ApplicableSched P (stages k).cfg (blocks k) := by
      dsimp only [blocks]
      rw [applicableSched_append]
      exact ⟨hspec.1, hspec.2.2.1, trivial⟩
    have hsplit : blocks k = (blocks k).take j ++ (blocks k)[j] :: (blocks k).drop (j + 1) := by
      have h1 := (List.take_append_drop j (blocks k)).symm
      rw [List.drop_eq_getElem_cons hlt] at h1
      exact h1
    rw [hsplit, applicableSched_append] at hblock_app
    exact hblock_app.2.1
  -- Step 3: `ZeroFaulty ρ` (even stages cycle through all processes `0 .. N - 1`).
  have hzero : ZeroFaulty ρ := by
    intro p t
    let r := t * N + p.val
    let k := 2 * r
    let prefLen := (stagePrefix hN hagree htot k (stages k)).length
    have hj_lt : prefLen < (blocks k).length := by
      simp [blocks, prefLen]
    refine ⟨blockStart blocks k + prefLen, ?_, ?_⟩
    · have hk_le : k ≤ blockStart blocks k := le_blockStart blocks hpos k
      have htn : t ≤ t * N := Nat.le_mul_of_pos_right t (by omega)
      omega
    · rw [hρ_at hj_lt]
      have hget : (blocks k)[prefLen] = stageTargetEvent hN k (stages k).queue := by
        simp [blocks, prefLen]
      rw [hget]
      unfold stageTargetEvent
      have heven : k % 2 = 0 := by omega
      rw [ite_eq_left_of_eq_true _ _ (eq_true heven)]
      apply Fin.ext
      have hdiv : k / 2 = r := by omega
      simp only [hdiv]
      dsimp only [r]
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.isLt]
  -- Step 4: `MultiplicityMsgFair P C₀ ρ` (odd stages pop the head of the FIFO queue).
  have hfair : MultiplicityMsgFair P C₀ ρ := by
    intro t p m _
    set pref₀ := runQueue P C₀ q₀ ρ t
    -- Helper: at any odd stage `k` with `t ≤ blockStart blocks k`, if `pref` is non-empty at
    -- `blockStart blocks k`, its length strictly decreases by `blockStart blocks (k + 1)`.
    have hodd_shrink : ∀ k : ℕ, t ≤ blockStart blocks k → k % 2 = 1 →
        0 < (prefAfter ρ t pref₀ (blockStart blocks k - t)).length →
        (prefAfter ρ t pref₀ (blockStart blocks (k + 1) - t)).length <
          (prefAfter ρ t pref₀ (blockStart blocks k - t)).length := by
      intro k htk hodd hlen_pos
      let d₀ := blockStart blocks k - t
      have htd₀ : t + d₀ = blockStart blocks k := by omega
      have hpref_k : prefAfter ρ t pref₀ d₀ <+: (stages k).queue := by
        have h1 := prefAfter_isPrefix_runQueue P C₀ q₀ ρ t d₀
        rw [htd₀, (hstage_align k).2] at h1
        exact h1
      cases hcur : prefAfter ρ t pref₀ d₀ with
      | nil =>
        rw [hcur] at hlen_pos
        exact False.elim (Nat.lt_irrefl 0 hlen_pos)
      | cons hd tl =>
        rw [hcur] at hpref_k
        rcases hpref_k with ⟨suf, hsuf⟩
        have htarg : stageTargetEvent hN k (stages k).queue = ⟨hd.1, some hd.2⟩ := by
          unfold stageTargetEvent
          have hne0 : k % 2 ≠ 0 := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hne0), ← hsuf]
          rfl
        have hfree_k : ⟨hd.1, some hd.2⟩ ∉ stagePrefix hN hagree htot k (stages k) := by
          rw [← htarg]
          exact (stagePrefix_spec hN hagree htot k (stages k)).2.1
        -- Throughout `stagePrefix`, no event equals `⟨hd.1, some hd.2⟩`, so `hd` stays at the head
        -- of `prefAfter` while its total length never increases.
        let σ_k := stagePrefix hN hagree htot k (stages k)
        have hhead_stays : ∀ j ≤ σ_k.length,
            ∃ tl' : List (Fin N × Msg),
              prefAfter ρ t pref₀ (d₀ + j) = hd :: tl' ∧ tl'.length ≤ tl.length := by
          intro j hj
          induction j with
          | zero =>
            exact ⟨tl, by simpa using hcur, Nat.le_refl _⟩
          | succ j ihj =>
            rcases ihj (Nat.le_of_lt (Nat.lt_of_succ_le hj)) with ⟨tl', hcur', hlen'⟩
            have hj_lt : j < (blocks k).length := by
              have : σ_k.length < (blocks k).length := by simp [blocks, σ_k]
              omega
            have hev_j : ρ (t + (d₀ + j)) = σ_k[j]'(Nat.lt_of_succ_le hj) := by
              have hidx : t + (d₀ + j) = blockStart blocks k + j := by omega
              rw [hidx, hρ_at hj_lt]
              have hltσ : j < σ_k.length := Nat.lt_of_succ_le hj
              simp [blocks, σ_k, List.getElem_append_left hltσ]
            have hne_hd : σ_k[j]'(Nat.lt_of_succ_le hj) ≠ ⟨hd.1, some hd.2⟩ := by
              intro hEq
              apply hfree_k
              rw [← hEq]
              exact List.getElem_mem (Nat.lt_of_succ_le hj)
            rw [← Nat.add_assoc, prefAfter, hcur', hev_j, erasePref_cons_of_ne hd tl' hne_hd]
            exact ⟨erasePref tl' _, rfl, Nat.le_trans (length_erasePref_le tl' _) hlen'⟩
        rcases hhead_stays σ_k.length (Nat.le_refl _) with ⟨tl', hbefore_e, hlen_tl'⟩
        -- The final event of `blocks k` is `⟨hd.1, some hd.2⟩`, popping `hd`!
        have hj_last : σ_k.length < (blocks k).length := by simp [blocks, σ_k]
        have hev_last : ρ (t + (d₀ + σ_k.length)) = ⟨hd.1, some hd.2⟩ := by
          have hidx : t + (d₀ + σ_k.length) = blockStart blocks k + σ_k.length := by omega
          rw [hidx, hρ_at hj_last]
          have hget : (blocks k)[σ_k.length]'hj_last = stageTargetEvent hN k (stages k).queue := by
            simp [blocks, σ_k]
          rw [hget, htarg]
        have hd_end : blockStart blocks (k + 1) - t = d₀ + σ_k.length + 1 := by
          have hblen : (blocks k).length = σ_k.length + 1 := by simp [blocks, σ_k]
          rw [blockStart, hblen]
          dsimp only [d₀]
          omega
        rw [hd_end, prefAfter, hbefore_e, hev_last]
        have hlt_pop := length_erasePref_lt_of_head hd tl'
        simp only [List.length_cons] at hlt_pop ⊢
        omega
    -- By induction on `m_len`, any prefix of length `≤ m_len` at stage `k` empties by `k + 2 * m_len`.
    have hempty_by : ∀ (m_len k : ℕ), t ≤ blockStart blocks k →
        (prefAfter ρ t pref₀ (blockStart blocks k - t)).length ≤ m_len →
        (prefAfter ρ t pref₀ (blockStart blocks (k + 2 * m_len) - t)).length = 0 := by
      intro m_len
      induction m_len with
      | zero =>
        intro k _ hk
        simpa using Nat.eq_zero_of_le_zero hk
      | succ m_len ih =>
        intro k htk hk
        have htk1 : t ≤ blockStart blocks (k + 1) :=
          Nat.le_trans htk (blockStart_mono blocks (by omega))
        have htk2 : t ≤ blockStart blocks (k + 2) :=
          Nat.le_trans htk (blockStart_mono blocks (by omega))
        have hle2 : (prefAfter ρ t pref₀ (blockStart blocks (k + 2) - t)).length ≤ m_len := by
          by_cases h0 : (prefAfter ρ t pref₀ (blockStart blocks k - t)).length = 0
          · have hmono := length_prefAfter_mono ρ t pref₀
              (k₁ := blockStart blocks k - t) (k₂ := blockStart blocks (k + 2) - t)
              (Nat.sub_le_sub_right (blockStart_mono blocks (by omega)) t)
            omega
          · have hpos0 : 0 < (prefAfter ρ t pref₀ (blockStart blocks k - t)).length :=
              Nat.pos_of_ne_zero h0
            by_cases hodd : k % 2 = 1
            · have h1 := hodd_shrink k htk hodd hpos0
              have h2 := length_prefAfter_mono ρ t pref₀
                (k₁ := blockStart blocks (k + 1) - t) (k₂ := blockStart blocks (k + 2) - t)
                (Nat.sub_le_sub_right (blockStart_mono blocks (by omega)) t)
              omega
            · have hodd1 : (k + 1) % 2 = 1 := by omega
              by_cases h10 : (prefAfter ρ t pref₀ (blockStart blocks (k + 1) - t)).length = 0
              · have h2 := length_prefAfter_mono ρ t pref₀
                  (k₁ := blockStart blocks (k + 1) - t) (k₂ := blockStart blocks (k + 2) - t)
                  (Nat.sub_le_sub_right (blockStart_mono blocks (by omega)) t)
                omega
              · have hpos1 : 0 < (prefAfter ρ t pref₀ (blockStart blocks (k + 1) - t)).length :=
                  Nat.pos_of_ne_zero h10
                have h1 := length_prefAfter_mono ρ t pref₀
                  (k₁ := blockStart blocks k - t) (k₂ := blockStart blocks (k + 1) - t)
                  (Nat.sub_le_sub_right (blockStart_mono blocks (by omega)) t)
                have h2 := hodd_shrink (k + 1) htk1 hodd1 hpos1
                have hk2 : k + 1 + 1 = k + 2 := by omega
                rw [hk2] at h2
                omega
        have hstep := ih (k + 2) htk2 hle2
        have hidx : k + 2 + 2 * m_len = k + 2 * (m_len + 1) := by omega
        rw [hidx] at hstep
        exact hstep
    let k₀ := t
    have htk₀ : t ≤ blockStart blocks k₀ := le_blockStart blocks hpos t
    have hle_k₀ : (prefAfter ρ t pref₀ (blockStart blocks k₀ - t)).length ≤ pref₀.length :=
      length_prefAfter_mono ρ t pref₀ (Nat.zero_le _)
    let T := blockStart blocks (k₀ + 2 * pref₀.length)
    have htT : t ≤ T := Nat.le_trans htk₀ (blockStart_mono blocks (by omega))
    have hempty_len : (prefAfter ρ t pref₀ (T - t)).length = 0 :=
      hempty_by pref₀.length k₀ htk₀ hle_k₀
    have hempty : prefAfter ρ t pref₀ (T - t) = [] := List.eq_nil_of_length_eq_zero hempty_len
    have hcnt := count_prefAfter_le ρ t pref₀ p m (T - t)
    rw [hempty, List.count_nil, Nat.zero_add] at hcnt
    have hbuf_cnt : (runConfig P C₀ ρ t).buf.count (p, m) = pref₀.count (p, m) := by
      rw [← ofList_runQueue P C₀ q₀ hq₀' ρ t]
      exact count_ofList_eq (p, m) pref₀
    exact ⟨T, htT, hbuf_cnt ▸ hcnt⟩
  -- Step 5: `ρ` never reaches a deciding configuration (every `runConfig P C₀ ρ t` reaches the
  -- bivalent end-of-stage configuration `(stages (k + 1)).cfg`).
  have hnondec : ¬ DecidingRun P C₀ ρ := by
    rintro ⟨t, b, hdec⟩
    rcases locateBlock_spec blocks hpos t with ⟨hlt, hsum⟩
    set k := (locateBlock blocks t).1
    set j := (locateBlock blocks t).2
    have hreach_next : ReachableFrom P (runConfig P C₀ ρ t) (stages (k + 1)).cfg := by
      have hspec := stagePrefix_spec hN hagree htot k (stages k)
      have hblock_app : ApplicableSched P (stages k).cfg (blocks k) := by
        dsimp only [blocks]
        rw [applicableSched_append]
        exact ⟨hspec.1, hspec.2.2.1, trivial⟩
      have hsplit : blocks k = (blocks k).take j ++ (blocks k).drop j :=
        (List.take_append_drop j (blocks k)).symm
      rw [hsplit, applicableSched_append] at hblock_app
      refine ⟨(blocks k).drop j, ?_, ?_⟩
      · rw [← hsum, hcoord_cfg k j (Nat.le_of_lt hlt)]
        exact hblock_app.2
      · rw [← hsum, hcoord_cfg k j (Nat.le_of_lt hlt), ← applySched_append,
          List.take_append_drop]
        rfl
    have hdec_next : HasDecision (stages (k + 1)).cfg b :=
      hasDecision_reachableFrom_mono P hreach_next hdec
    exact not_hasDecision_of_bivalent hagree (stages (k + 1)).hreach (stages (k + 1)).hbiv b hdec_next
  exact ⟨ρ, ⟨hvalid, hzero, hfair⟩, hnondec⟩

/-- **Flagship Theorem 1 (FLP 1985 Impossibility Theorem, Fischer–Lynch–Paterson 1985):**
No deterministic asynchronous message-passing consensus protocol on `N ≥ 2` processes can
simultaneously satisfy Partial Correctness (`Agreement P ∧ Nontrivial P`) and `1`-crash-resilient
termination (`TotalCorrect P`). -/
theorem flp85_impossibility_theorem {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (hN : 2 ≤ N) (P : ConsensusProtocol N State Msg) :
    ¬ (PartiallyCorrect P ∧ TotalCorrect P) := by
  rintro ⟨hpc, htot⟩
  rcases flp85_exists_bivalent_initial hN hpc htot with ⟨inp, hbiv⟩
  rcases exists_zeroFaulty_nondeciding_run hN hpc.1 htot (reachable_init P inp) hbiv with
    ⟨ρ, hzf, hnondec⟩
  have hadm : AdmissibleRun P (initConfig P inp) ρ :=
    zeroFaultyAdmissibleRun_implies_admissible (by omega) hzf
  exact hnondec (htot inp ρ hadm)

/-- **FLP 1985 Impossibility Theorem (Validity Form):**
No deterministic asynchronous message-passing consensus protocol on `N ≥ 2` processes can
simultaneously satisfy `Agreement P`, `Valid P`, and `TotalCorrect P`. -/
theorem flp85_impossibility_theorem_valid {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (hN : 2 ≤ N) (P : ConsensusProtocol N State Msg) :
    ¬ (Agreement P ∧ Valid P ∧ TotalCorrect P) := by
  rintro ⟨hagree, hval, htot⟩
  exact flp85_impossibility_theorem hN P
    ⟨⟨hagree, valid_and_totalCorrect_implies_nontrivial hN hval htot⟩, htot⟩

/-! ## Section 3: Flagship Theorem 2 — Sharpness Contrasts & Kernel-Checked Witnesses -/

/-- Explicit deterministic `0`-fault asynchronous coordinator consensus protocol for any `N ≥ 1`:
process `0` decides its own input on its first step and broadcasts it to all `N` processes;
every other process decides the first bit it receives. -/
def zeroFaultCoordProtocol (N : ℕ) : ConsensusProtocol N Bool Bool where
  init := fun _ b => b
  step := fun p st dec m? =>
    if p.val = 0 then
      match dec with
      | none => (st, some st, (List.finRange N).map (fun q => (q, st)))
      | some b => (st, some b, [])
    else
      match m? with
      | none => (st, none, [])
      | some b => (st, some b, [])

/-- Invariant for `zeroFaultCoordProtocol`: along every reachable configuration from `inp`,
process `0` preserves its initial input bit, every in-flight message carries `inp ⟨0, hN⟩`, and
every recorded decision equals `inp ⟨0, hN⟩`. -/
theorem zeroFaultCoordProtocol_inv {N : ℕ} (hN : 1 ≤ N) (inp : Fin N → Bool)
    {C : Config N Bool Bool} (hreach : ReachableFrom (zeroFaultCoordProtocol N)
      (initConfig (zeroFaultCoordProtocol N) inp) C) :
    C.state ⟨0, hN⟩ = inp ⟨0, hN⟩ ∧
    (∀ x ∈ C.buf, x.2 = inp ⟨0, hN⟩) ∧
    (∀ p b, C.decided p = some b → b = inp ⟨0, hN⟩) := by
  rcases hreach with ⟨σ, hσ, rfl⟩
  suffices h : ∀ (C₀ : Config N Bool Bool),
      (C₀.state ⟨0, hN⟩ = inp ⟨0, hN⟩ ∧
       (∀ x ∈ C₀.buf, x.2 = inp ⟨0, hN⟩) ∧
       (∀ p b, C₀.decided p = some b → b = inp ⟨0, hN⟩)) →
      ApplicableSched (zeroFaultCoordProtocol N) C₀ σ →
      (applySched (zeroFaultCoordProtocol N) C₀ σ).state ⟨0, hN⟩ = inp ⟨0, hN⟩ ∧
      (∀ x ∈ (applySched (zeroFaultCoordProtocol N) C₀ σ).buf, x.2 = inp ⟨0, hN⟩) ∧
      (∀ p b, (applySched (zeroFaultCoordProtocol N) C₀ σ).decided p = some b → b = inp ⟨0, hN⟩) by
    apply h (initConfig (zeroFaultCoordProtocol N) inp) _ hσ
    refine ⟨rfl, fun x hx => False.elim (Multiset.notMem_zero x hx), fun p b hb => ?_⟩
    simp [initConfig] at hb
  clear hσ
  induction σ with
  | nil =>
    intro C₀ hinv _
    exact hinv
  | cons e σ ih =>
    intro C₀ hinv ⟨happe, htail⟩
    apply ih (stepConfig (zeroFaultCoordProtocol N) C₀ e) _ htail
    rcases hinv with ⟨hst0, hbuf0, hdec0⟩
    refine ⟨?_, ?_, ?_⟩
    · -- State of process `0` is unchanged.
      by_cases h0 : e.proc = ⟨0, hN⟩
      · cases hdec : C₀.decided ⟨0, hN⟩ <;>
          simp [stepConfig, zeroFaultCoordProtocol, h0, hdec, hst0]
      · rw [stepConfig_state_ne _ C₀ e (Ne.symm h0)]
        exact hst0
    · -- Every message in the new buffer carries `inp ⟨0, hN⟩`.
      intro x hx
      simp only [stepConfig, Multiset.mem_add] at hx
      rcases hx with hx_old | hx_new
      · have hx_in : x ∈ C₀.buf := by
          cases he : e with
          | mk p m? =>
            cases m? with
            | none => simpa [consumeMsg, he] using hx_old
            | some m =>
              rw [he] at hx_old
              exact Multiset.mem_of_mem_erase hx_old
        exact hbuf0 x hx_in
      · rw [Multiset.mem_coe] at hx_new
        by_cases h0 : e.proc.val = 0
        · have he0 : e.proc = ⟨0, hN⟩ := Fin.ext h0
          cases hdec : C₀.decided e.proc with
          | none =>
            simp only [zeroFaultCoordProtocol, h0, ↓reduceIte, hdec, List.mem_map] at hx_new
            rcases hx_new with ⟨q, _, rfl⟩
            rw [he0]
            exact hst0
          | some b =>
            simp only [zeroFaultCoordProtocol, h0, ↓reduceIte, hdec] at hx_new
            exact False.elim (List.not_mem_nil hx_new)
        · cases hm : e.msg <;>
            simp [zeroFaultCoordProtocol, h0, hm] at hx_new
    · -- Every recorded decision equals `inp ⟨0, hN⟩`.
      intro p b hp
      by_cases hpe : p = e.proc
      · subst hpe
        cases hprev : C₀.decided e.proc with
        | some b0 =>
          have hstill := stepConfig_decided_mono (zeroFaultCoordProtocol N) C₀ e hprev
          rw [hstill] at hp
          have hbb : b0 = b := Option.some.inj hp
          rw [← hbb]
          exact hdec0 e.proc b0 hprev
        | none =>
          simp only [stepConfig, Function.update_self, hprev, writeOnce_none] at hp
          by_cases h0 : e.proc.val = 0
          · have he0 : e.proc = ⟨0, hN⟩ := Fin.ext h0
            simp only [zeroFaultCoordProtocol, h0, ↓reduceIte] at hp
            have hbb : C₀.state e.proc = b := Option.some.inj hp
            rw [← hbb, he0]
            exact hst0
          · cases hm : e.msg with
            | none =>
              simp [zeroFaultCoordProtocol, h0, hm] at hp
            | some m =>
              simp only [zeroFaultCoordProtocol, h0, ↓reduceIte, hm] at hp
              have hbb : m = b := Option.some.inj hp
              rw [← hbb]
              have hmem : (e.proc, m) ∈ C₀.buf := by
                simpa [Applicable, hm] using happe
              exact hbuf0 (e.proc, m) hmem
      · rw [stepConfig_decided_ne _ C₀ e hpe] at hp
        exact hdec0 p b hp

/-- **Flagship Theorem 2a (`f = 0` Sharpness):**
For every `N ≥ 1`, `zeroFaultCoordProtocol N` achieves `Agreement`, `Valid`, `Nontrivial`, and
`ZeroFaultTotalCorrect` — in fact, in every zero-faulty admissible run, **every** process decides
`inp ⟨0, hN⟩`. This proves that the `f = 1` fault hypothesis in FLP 1985 is exact. -/
theorem flp85_zero_fault_solvable {N : ℕ} (hN : 1 ≤ N) :
    Agreement (zeroFaultCoordProtocol N) ∧
    Valid (zeroFaultCoordProtocol N) ∧
    Nontrivial (zeroFaultCoordProtocol N) ∧
    ZeroFaultTotalCorrect (zeroFaultCoordProtocol N) ∧
    (∀ (inp : Fin N → Bool) (ρ : ℕ → Event N Bool),
      ZeroFaultyAdmissibleRun (zeroFaultCoordProtocol N)
        (initConfig (zeroFaultCoordProtocol N) inp) ρ →
      ∀ q : Fin N, ∃ t : ℕ,
        (runConfig (zeroFaultCoordProtocol N)
          (initConfig (zeroFaultCoordProtocol N) inp) ρ t).decided q =
          some (inp ⟨0, hN⟩)) := by
  set P := zeroFaultCoordProtocol N
  have hagree : Agreement P := by
    intro C ⟨inp, hreach⟩ b₁ b₂ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩
    have hinv := zeroFaultCoordProtocol_inv hN inp hreach
    rw [hinv.2.2 p₁ b₁ hp₁, hinv.2.2 p₂ b₂ hp₂]
  have hvalid : Valid P := by
    intro b C hreach b' ⟨p, hp⟩
    have hinv := zeroFaultCoordProtocol_inv hN (fun _ => b) hreach
    exact hinv.2.2 p b' hp
  have hnontriv : Nontrivial P := by
    intro b
    let e₀ : Event N Bool := ⟨⟨0, hN⟩, none⟩
    refine ⟨stepConfig P (initConfig P (fun _ => b)) e₀,
      ⟨fun _ => b, reachableFrom_step P trivial⟩, ⟨⟨0, hN⟩, ?_⟩⟩
    simp [P, zeroFaultCoordProtocol, stepConfig, initConfig, e₀]
  have hall_dec : ∀ (inp : Fin N → Bool) (ρ : ℕ → Event N Bool),
      ZeroFaultyAdmissibleRun P (initConfig P inp) ρ →
      ∀ q : Fin N, ∃ t : ℕ,
        (runConfig P (initConfig P inp) ρ t).decided q = some (inp ⟨0, hN⟩) := by
    intro inp ρ ⟨hval, hzf, hmf⟩
    -- Let `t₀` be the first time process `0` takes a step (exists by `ZeroFaulty` + well-ordering).
    have hex0 : ∃ t : ℕ, (ρ t).proc = ⟨0, hN⟩ := by
      rcases hzf ⟨0, hN⟩ 0 with ⟨t, _, ht⟩
      exact ⟨t, ht⟩
    let t₀ := Nat.find hex0
    have ht₀_proc : (ρ t₀).proc = ⟨0, hN⟩ := Nat.find_spec hex0
    have hbefore0 : ∀ u < t₀, (ρ u).proc ≠ ⟨0, hN⟩ := fun u hu => Nat.find_min hex0 hu
    -- Before `t₀`, process `0` has not stepped, so `decided 0 = none` and `state 0 = inp 0`.
    have hdec0_none : (runConfig P (initConfig P inp) ρ t₀).decided ⟨0, hN⟩ = none := by
      rw [runConfig_eq_applySched]
      have hfree : ProcFree ⟨0, hN⟩ (runSched ρ t₀) := by
        intro e he
        rw [runSched, List.mem_ofFn] at he
        rcases he with ⟨i, rfl⟩
        exact hbefore0 i.val i.isLt
      rw [applySched_decided_of_procFree P _ _ hfree]
      rfl
    have hst0_eq : (runConfig P (initConfig P inp) ρ t₀).state ⟨0, hN⟩ = inp ⟨0, hN⟩ :=
      (zeroFaultCoordProtocol_inv hN inp (validRun_reachableFrom P hval t₀)).1
    -- At `t₀ + 1`, process `0` decides `inp 0` and emits `(q, inp 0)` for every `q : Fin N`.
    have hdec0_done :
        (runConfig P (initConfig P inp) ρ (t₀ + 1)).decided ⟨0, hN⟩ = some (inp ⟨0, hN⟩) := by
      rw [runConfig]
      simp only [stepConfig, ht₀_proc, Function.update_self, hdec0_none, writeOnce_none]
      rw [hst0_eq]
      simp [P, zeroFaultCoordProtocol]
    have hmsg_sent : ∀ q : Fin N,
        (q, inp ⟨0, hN⟩) ∈ (runConfig P (initConfig P inp) ρ (t₀ + 1)).buf := by
      intro q
      rw [runConfig]
      simp only [stepConfig, ht₀_proc, Multiset.mem_add]
      right
      rw [Multiset.mem_coe, hdec0_none, hst0_eq]
      simp only [P, zeroFaultCoordProtocol, ↓reduceIte, List.mem_map]
      exact ⟨q, List.mem_finRange q, rfl⟩
    intro q
    by_cases hq0 : q = ⟨0, hN⟩
    · subst hq0
      exact ⟨t₀ + 1, hdec0_done⟩
    · have hfair := multiplicityMsgFair_implies_msgFair hmf
      rcases hfair (t₀ + 1) q (inp ⟨0, hN⟩) (hzf q) (hmsg_sent q) with ⟨t₁, _, ht₁⟩
      refine ⟨t₁ + 1, ?_⟩
      cases hprev : (runConfig P (initConfig P inp) ρ t₁).decided q with
      | some b =>
        have hb : b = inp ⟨0, hN⟩ :=
          (zeroFaultCoordProtocol_inv hN inp (validRun_reachableFrom P hval t₁)).2.2 q b hprev
        rw [hb] at hprev
        rw [runConfig]
        exact stepConfig_decided_mono P _ (ρ t₁) hprev
      | none =>
        have hq0_val : q.val ≠ 0 := fun hv => hq0 (Fin.ext hv)
        rw [runConfig]
        simp only [stepConfig, ht₁, Function.update_self, hprev, writeOnce_none]
        simp [P, zeroFaultCoordProtocol, hq0_val]
  have hzftot : ZeroFaultTotalCorrect P := by
    intro inp ρ hzf
    rcases hall_dec inp ρ hzf ⟨0, hN⟩ with ⟨t, ht⟩
    exact ⟨t, inp ⟨0, hN⟩, ⟨0, hN⟩, ht⟩
  exact ⟨hagree, hvalid, hnontriv, hzftot, hall_dec⟩

/-- **Flagship Theorem 2b (`N = 1` Single-Process Triviality):**
With `N = 1` process and `0` faults, consensus terminates on the very first step of process `0`
with Agreement, Validity, and Nontriviality. -/
theorem flp85_single_process_trivial :
    Agreement (zeroFaultCoordProtocol 1) ∧
    Valid (zeroFaultCoordProtocol 1) ∧
    Nontrivial (zeroFaultCoordProtocol 1) ∧
    ZeroFaultTotalCorrect (zeroFaultCoordProtocol 1) ∧
    (∀ inp : Fin 1 → Bool,
      (stepConfig (zeroFaultCoordProtocol 1)
        (initConfig (zeroFaultCoordProtocol 1) inp) ⟨⟨0, by omega⟩, none⟩).decided ⟨0, by omega⟩ =
        some (inp ⟨0, by omega⟩)) := by
  rcases flp85_zero_fault_solvable (N := 1) (Nat.le_refl 1) with ⟨h1, h2, h3, h4, _⟩
  refine ⟨h1, h2, h3, h4, fun inp => ?_⟩
  simp [zeroFaultCoordProtocol, stepConfig, initConfig]

/-! ### Synchronous 2-Round FloodSet Contrast (`f = 1` Asymmetric Crash Fault) -/

/-- A 2-round synchronous crash pattern with at most `1` faulty process `faulty : Fin N`:
the faulty process may crash in round 1 (sending only to an arbitrary subset `r1Recv` and sending
to no one in round 2), or survive round 1 (sending to everyone in round 1) and possibly crash in
round 2 (sending only to an arbitrary subset `r2Recv`). -/
structure SyncOneFaultPattern (N : ℕ) where
  -- The unique potentially crash-faulty process.
  faulty : Fin N
  -- Whether `faulty` crashes during round 1 (`true`) or survives round 1 (`false`).
  crashInRound1 : Bool
  -- Subset of recipients receiving `faulty`'s message in round 1 (if it crashes in round 1).
  r1Recv : Fin N → Bool
  -- Subset of recipients receiving `faulty`'s message in round 2 (if it survives round 1).
  r2Recv : Fin N → Bool

/-- Whether process `q` receives process `p`'s round-1 broadcast under crash pattern `pat`. -/
def syncDeliversR1 {N : ℕ} (pat : SyncOneFaultPattern N) (p q : Fin N) : Bool :=
  if p = pat.faulty then
    if pat.crashInRound1 then pat.r1Recv q else true
  else
    true

/-- Whether process `q` receives process `p`'s round-2 broadcast under crash pattern `pat`. -/
def syncDeliversR2 {N : ℕ} (pat : SyncOneFaultPattern N) (p q : Fin N) : Bool :=
  if p = pat.faulty then
    if pat.crashInRound1 then false else pat.r2Recv q
  else
    true

/-- Round-1 FloodSet state of process `q`: `true` iff `q` sees input `true` from itself or any
delivered round-1 sender. -/
def floodSetR1 {N : ℕ} (pat : SyncOneFaultPattern N) (inp : Fin N → Bool) (q : Fin N) : Bool :=
  (List.finRange N).any (fun p => (syncDeliversR1 pat p q || decide (p = q)) && inp p)

/-- Round-2 FloodSet decision of process `q`: `true` iff `q` sees `true` in its own round-1 state
or in any delivered round-2 sender's round-1 state. -/
def floodSetDecide {N : ℕ} (pat : SyncOneFaultPattern N) (inp : Fin N → Bool) (q : Fin N) : Bool :=
  (List.finRange N).any
    (fun p => (syncDeliversR2 pat p q || decide (p = q)) && floodSetR1 pat inp p)

/-- **Flagship Theorem 2c (`f = 1` Synchronous 2-Round FloodSet Solvability):**
With synchronous rounds, 2-round FloodSet solves consensus for ALL `N ≥ 2` even against `1`
asymmetric partial-send crash fault: all non-faulty processes agree (`Agreement`), unanimous input
`b` forces decision `b` (`Validity`), and termination completes in exactly `2` rounds. This proves
that **asynchrony** (not merely `f = 1` crash faults) is essential to FLP 1985. -/
theorem flp85_sync_floodset_solvable {N : ℕ} (_hN : 2 ≤ N)
    (pat : SyncOneFaultPattern N) :
    -- (1) Agreement among all non-faulty processes:
    (∀ (inp : Fin N → Bool) (q₁ q₂ : Fin N),
      q₁ ≠ pat.faulty → q₂ ≠ pat.faulty →
      floodSetDecide pat inp q₁ = floodSetDecide pat inp q₂) ∧
    -- (2) Validity on unanimous inputs:
    (∀ (b : Bool) (q : Fin N),
      q ≠ pat.faulty → floodSetDecide pat (fun _ => b) q = b) := by
  -- Helper: if `pat.crashInRound1 = false`, then every process already saw every input in round 1.
  have hno_r1_crash : pat.crashInRound1 = false →
      ∀ (inp : Fin N → Bool) (q : Fin N),
        floodSetR1 pat inp q = (List.finRange N).any inp := by
    intro hcr inp q
    unfold floodSetR1
    congr 1
    funext p
    have hd : syncDeliversR1 pat p q = true := by
      unfold syncDeliversR1
      by_cases hp : p = pat.faulty <;> simp [hp, hcr]
    simp [hd]
  constructor
  · intro inp q₁ q₂ hq₁ hq₂
    cases hcr : pat.crashInRound1 with
    | false =>
      -- No round-1 crash: all processes have the exact same round-1 bit `any inp`, and since
      -- `q₁, q₂` each receive from themselves (and all non-faulty processes), both decide `any inp`.
      have heval : ∀ q : Fin N, floodSetDecide pat inp q = (List.finRange N).any inp := by
        intro q
        unfold floodSetDecide
        cases hany : (List.finRange N).any inp with
        | false =>
          apply Bool.eq_false_iff.mpr
          intro htrue
          rw [List.any_eq_true] at htrue
          rcases htrue with ⟨p, _, hp⟩
          rw [Bool.and_eq_true, hno_r1_crash hcr inp p, hany] at hp
          exact Bool.false_ne_true hp.2
        | true =>
          rw [List.any_eq_true]
          refine ⟨q, List.mem_finRange q, ?_⟩
          rw [Bool.and_eq_true, hno_r1_crash hcr inp q, hany]
          simp
      rw [heval q₁, heval q₂]
    | true =>
      -- Round-1 crash: `pat.faulty` sends to NOBODY in round 2 (`syncDeliversR2 = false`), while
      -- every non-faulty process `p ≠ pat.faulty` sends to EVERY process in round 2.
      have heval : ∀ q : Fin N, q ≠ pat.faulty →
          floodSetDecide pat inp q =
            (List.finRange N).any (fun p => decide (p ≠ pat.faulty) && floodSetR1 pat inp p) := by
        intro q hq
        unfold floodSetDecide
        congr 1
        funext p
        by_cases hp : p = pat.faulty
        · subst hp
          have hneq : pat.faulty ≠ q := Ne.symm hq
          simp [syncDeliversR2, hcr, hneq]
        · simp [syncDeliversR2, hp]
      rw [heval q₁ hq₁, heval q₂ hq₂]
  · intro b q hq
    cases b with
    | false =>
      unfold floodSetDecide floodSetR1
      apply Bool.eq_false_iff.mpr
      intro htrue
      rw [List.any_eq_true] at htrue
      rcases htrue with ⟨p, _, hp⟩
      rw [Bool.and_eq_true, List.any_eq_true] at hp
      rcases hp.2 with ⟨r, _, hr⟩
      simp at hr
    | true =>
      unfold floodSetDecide
      rw [List.any_eq_true]
      refine ⟨q, List.mem_finRange q, ?_⟩
      rw [Bool.and_eq_true]
      refine ⟨by simp, ?_⟩
      unfold floodSetR1
      rw [List.any_eq_true]
      exact ⟨q, List.mem_finRange q, by simp⟩

/-! ### Concrete `N = 2` Kernel-Checked Witnesses -/

/-- Explicit concrete `N = 2` echo-and-decide protocol used for kernel-checked witnesses of
bivalent initial configurations and commuting non-null disjoint message deliveries. -/
def twoProcEchoProtocol : ConsensusProtocol 2 Bool Bool where
  init := fun _ b => b
  step := fun p st _dec m? =>
    let peer : Fin 2 := ⟨1 - p.val, by omega⟩
    match m? with
    | none => (st, some st, [(peer, st)])
    | some b => (b, some b, [])

/-- Concrete `N = 2` mixed input assignment: process `0` has `false`, process `1` has `true`. -/
def mixedInput2 : Fin 2 → Bool := fun i => decide (i.val = 1)

/-- **Flagship Theorem 2d (Kernel-Checked `N = 2` Bivalence & Commutativity Witnesses):**
Directly witnesses on `twoProcEchoProtocol` (`N = 2`):
1. `initConfig twoProcEchoProtocol mixedInput2` is concretely **bivalent** (applying `[⟨0, none⟩]`
   decides `false` and applying `[⟨1, none⟩]` decides `true`).
2. After both processes broadcast (`[⟨0, none⟩, ⟨1, none⟩]`), the non-null disjoint receive events
   `e₀ = ⟨0, some true⟩` and `e₁ = ⟨1, some false⟩` are both applicable and commute identically. -/
theorem flp85_concrete_n2_witnesses :
    let P := twoProcEchoProtocol
    let C_init := initConfig P mixedInput2
    let e0_null : Event 2 Bool := ⟨⟨0, by omega⟩, none⟩
    let e1_null : Event 2 Bool := ⟨⟨1, by omega⟩, none⟩
    let C_mid := applySched P C_init [e0_null, e1_null]
    let e0_recv : Event 2 Bool := ⟨⟨0, by omega⟩, some true⟩
    let e1_recv : Event 2 Bool := ⟨⟨1, by omega⟩, some false⟩
    IsBivalent P C_init ∧
    Applicable C_mid e0_recv ∧
    Applicable C_mid e1_recv ∧
    stepConfig P (stepConfig P C_mid e0_recv) e1_recv =
      stepConfig P (stepConfig P C_mid e1_recv) e0_recv := by
  dsimp only
  let P := twoProcEchoProtocol
  let C_init := initConfig P mixedInput2
  let e0_null : Event 2 Bool := ⟨⟨0, by omega⟩, none⟩
  let e1_null : Event 2 Bool := ⟨⟨1, by omega⟩, none⟩
  let C_mid := applySched P C_init [e0_null, e1_null]
  let e0_recv : Event 2 Bool := ⟨⟨0, by omega⟩, some true⟩
  let e1_recv : Event 2 Bool := ⟨⟨1, by omega⟩, some false⟩
  have hbiv : IsBivalent P C_init := by
    constructor
    · refine ⟨stepConfig P C_init e0_null, reachableFrom_step P trivial, ⟨⟨0, by omega⟩, ?_⟩⟩
      rfl
    · refine ⟨stepConfig P C_init e1_null, reachableFrom_step P trivial, ⟨⟨1, by omega⟩, ?_⟩⟩
      rfl
  have happ0 : Applicable C_mid e0_recv := by
    change ((⟨0, by omega⟩ : Fin 2), true) ∈ C_mid.buf
    simp [C_mid, C_init, P, twoProcEchoProtocol, stepConfig, initConfig, mixedInput2,
      e0_null, e1_null, consumeMsg]
  have happ1 : Applicable C_mid e1_recv := by
    change ((⟨1, by omega⟩ : Fin 2), false) ∈ C_mid.buf
    simp [C_mid, C_init, P, twoProcEchoProtocol, stepConfig, initConfig, mixedInput2,
      e0_null, e1_null, consumeMsg]
  have hne : e0_recv.proc ≠ e1_recv.proc := by decide
  have hcomm := (commute_event_event P C_mid hne happ0 happ1).2.2
  exact ⟨hbiv, happ0, happ1, hcomm⟩

end PNP.FLP85ImpossibilityTheorem
