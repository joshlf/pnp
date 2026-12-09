/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ClockedCF91BF99AndKV87SpaceRepair
import PNP.ClockedFL93LogSpaceArithCore

/-!
# Clocked Cai–Furst (1991) Direction 1: `InClockedUniformBottleneck W ⊆ InClockedPSPACE`

This module proves Direction 1 of the repaired Cai–Furst (1991) characterization: every language
decided by a clocked constant-width uniform bottleneck machine (`ClockedUniformBottleneckMachine W`)
belongs to genuine deterministic polynomial space (`InClockedPSPACE`).

Primary archival reference:
- Jin-Yi Cai and Merrick Furst, *"PSPACE Survives Constant-Width Bottlenecks"*, *Internat. J.
  Found. Comput. Sci.* **2**(1):67-76 (1991), `doi:10.1142/s0129054191000054`.

## Main Results

- `offlineTMToTapeATM` and `offlineTMToTapeATM_simulates`: compiles any left-free
  `SHL65OfflineSpaceTMCore.OfflineSpaceTM Bool Q Γ` into a deterministic `CKS.TapeATM (Q × Bool) Γ`
  preserving halting, exact acceptance, and work-tape space usage.
- `scanRawHeader` and `bottleneckSimBody`: pure-arithmetic base-3 register simulator over
  `ClockedFL93LogSpaceArithCore.WProg` executing all `2 ^ M.expBound n` passes of a physical
  `BinaryMachine.Program` pass-transition transducer inside polynomial space.
- `clocked_cf91_bottleneck_subset_pspace`: `InClockedUniformBottleneck W L → InClockedPSPACE L`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.ClockedCF91BottleneckToPSpaceCore

open scoped BigOperators
open PNP.HeytingRefutationLattice (Word pairWord unpairWord fstWord sndWord pairWord_length
  fstWord_pairWord sndWord_pairWord)
open PNP.HeytingFPBinaryBridge (BMPolyTimeFn BMTransducerWitness evalTransducer)
open PNP.CKSAlternatingTMCore
open PNP.ClockedFL93InteractiveAndATISPRepair
open PNP.ClockedFL93LogSpaceArithCore
open PNP.ClockedCF91BF99AndKV87SpaceRepair

/-! ### Subsection 3.3: Direction 1 (`InClockedUniformBottleneck W L → InClockedPSPACE L`) -/

/-- Map `SHL65OfflineSpaceTMCore.Dir` to `CKSAlternatingTMCore.Dir`. -/
private def dirSHLToCKS : PNP.SHL65OfflineSpaceTMCore.Dir → PNP.CKSAlternatingTMCore.Dir
  | .left => .left
  | .stay => .stay
  | .right => .right

/-- Compile any `SHL65.OfflineSpaceTM Bool Q Γ` that never moves the input head left into a
deterministic `CKS.TapeATM (Q × Bool) Γ`, where the Boolean flag tracks whether the input head is
still on the left endmarker (`inPos = 0`). -/
def offlineTMToTapeATM {Q Γ : Type} [DecidableEq Q]
    (M : PNP.SHL65OfflineSpaceTMCore.OfflineSpaceTM Bool Q Γ) :
    PNP.CKSAlternatingTMCore.TapeATM (Q × Bool) Γ where
  mode st :=
    if st.1 = M.accept then .acc
    else if st.1 = M.reject then .rej
    else .exist
  start := (M.start, true)
  blank := M.blank
  delta st inOpt wSym :=
    if M.isHalting st.1 then []
    else
      let inSym : PNP.SHL65OfflineSpaceTMCore.InputSym Bool :=
        if st.2 then .leftEnd
        else match inOpt with | some b => .sym b | none => .rightEnd
      let res := M.step st.1 inSym wSym
      if st.2 then
        match res.2.1 with
        | .right => [((res.1, false), res.2.2.1, .stay, dirSHLToCKS res.2.2.2)]
        | _ => [((res.1, true), res.2.2.1, .stay, dirSHLToCKS res.2.2.2)]
      else
        [((res.1, false), res.2.2.1, dirSHLToCKS res.2.1, dirSHLToCKS res.2.2.2)]

private theorem offlineTMToTapeATM_isDet {Q Γ : Type} [DecidableEq Q]
    (M : PNP.SHL65OfflineSpaceTMCore.OfflineSpaceTM Bool Q Γ) :
    (offlineTMToTapeATM M).IsDet := by
  refine ⟨fun st => ?_, fun st a g => ?_⟩
  · dsimp only [offlineTMToTapeATM]; split_ifs <;> simp
  · dsimp only [offlineTMToTapeATM]
    split_ifs
    · simp
    · cases (M.step st.1 _ g).2.1 <;> simp
    · simp

/-- Predicate asserting that no instruction in `prog` ever moves the input head left. -/
def SRNoLeft {R : ℕ} (prog : List (SRInstr R)) : Prop :=
  ∀ ins ∈ prog, ∀ nxt, ins ≠ .moveIn .left nxt

private theorem srToOfflineTM_step_noLeft {R : ℕ} {prog : List (SRInstr R)}
    (hNL : SRNoLeft prog) (st : SRTMState R prog.length)
    (inSym : PNP.SHL65OfflineSpaceTMCore.InputSym Bool) (wSym : TrackSym R) :
    ((srToOfflineTM prog).step st inSym wSym).2.1 ≠ .left := by
  cases st with
  | start | accept | reject => simp [srToOfflineTM]
  | work ph =>
    cases ph with
    | retZero _ => dsimp only [srToOfflineTM]; split_ifs <;> simp
    | zeroSweep r _ => dsimp only [srToOfflineTM]; cases wSym.2 r <;> simp
    | incCarry r _ =>
      dsimp only [srToOfflineTM]
      cases h : wSym.2 r with
      | none => simp
      | some b => cases b <;> simp
    | decFind r _ =>
      dsimp only [srToOfflineTM]
      cases h : wSym.2 r with
      | none => simp
      | some b => cases b <;> simp
    | decPeek _ _ => simp [srToOfflineTM]
    | decWrite _ _ _ => dsimp only [srToOfflineTM]; split_ifs <;> simp
    | decFill _ _ => dsimp only [srToOfflineTM]; split_ifs <;> simp
  | disp q =>
    dsimp only [srToOfflineTM]
    split_ifs with hq
    · have hmem : prog[q.val]'hq ∈ prog := List.getElem_mem hq
      cases hins : prog[q.val]'hq with
      | accept | reject | branchIn _ _ _ _ | setZero _ _ | inc _ _ => simp
      | decBranch _ _ _ => dsimp only; split_ifs <;> simp
      | moveIn d nxt =>
        cases d with
        | left => exact absurd hins (hNL _ hmem nxt)
        | stay | right => simp
    · simp

private theorem writeAt_getD_eq {Γ : Type} (blank : Γ) (l : List Γ) (i : ℕ) (a : Γ) (k : ℕ) :
    (PNP.CKSAlternatingTMCore.writeAt blank l i a).getD k blank =
      Function.update (fun j => l.getD j blank) i a k := by
  unfold PNP.CKSAlternatingTMCore.writeAt
  simp only [List.getD_eq_getElem?_getD]
  by_cases hki : k = i
  · subst hki
    have hlt : k < (l ++ List.replicate (k + 1 - l.length) blank).length := by
      simp [List.length_append, List.length_replicate]; omega
    simp [List.getElem?_set_self hlt]
  · rw [List.getElem?_set_ne (Ne.symm hki)]
    simp only [Function.update, hki, ↓reduceDIte]
    by_cases hkl : k < l.length
    · rw [List.getElem?_append_left hkl]
    · rw [List.getElem?_append_right (by omega)]
      simp only [List.getElem?_replicate, List.getElem?_eq_none (Nat.le_of_not_lt hkl)]
      split_ifs <;> rfl

private theorem offlineTMToTapeATM_simulates {Q Γ : Type} [DecidableEq Q]
    (M : PNP.SHL65OfflineSpaceTMCore.OfflineSpaceTM Bool Q Γ)
    (hNL : ∀ q a g, (M.step q a g).2.1 ≠ .left)
    (x : Word) {S T : ℕ} (hS : 1 ≤ S) {acc : Bool}
    (hHalt : (PNP.SHL65OfflineSpaceTMCore.runCfg M x T).state = if acc then M.accept else M.reject)
    (hSpace : PNP.SHL65OfflineSpaceTMCore.UsesAtMostSpace M x S) :
    (∃ t', ((offlineTMToTapeATM M).toATM x).HaltsIn t' (offlineTMToTapeATM M).init) ∧
    ((offlineTMToTapeATM M).toATM x).SpaceBound PNP.CKSAlternatingTMCore.TCfg.size S
      (offlineTMToTapeATM M).init ∧
    (((offlineTMToTapeATM M).toATM x).Accepts (offlineTMToTapeATM M).init ↔ acc = true) := by
  let A := (offlineTMToTapeATM M).toATM x
  let Match (c : PNP.SHL65OfflineSpaceTMCore.Cfg M)
      (tc : PNP.CKSAlternatingTMCore.TCfg (Q × Bool) Γ) : Prop :=
    tc.state.1 = c.state ∧
    (if tc.state.2 then c.inPos = 0 ∧ tc.ihead = 0
     else c.inPos = tc.ihead + 1 ∧ tc.ihead ≤ x.length) ∧
    tc.whead = c.workPos ∧
    (∀ k, tc.tape.getD k M.blank = c.tape k) ∧
    tc.size ≤ S
  have hrec : ∀ (rem t : ℕ) (tc : PNP.CKSAlternatingTMCore.TCfg (Q × Bool) Γ),
      t + rem = T → Match (PNP.SHL65OfflineSpaceTMCore.runCfg M x t) tc →
      (∃ t', A.HaltsIn t' tc) ∧ A.SpaceBound PNP.CKSAlternatingTMCore.TCfg.size S tc ∧
      (A.Accepts tc ↔ acc = true) := by
    intro rem; induction rem with
    | zero =>
      intro t tc ht hM
      have htT : t = T := by omega
      subst htT
      obtain ⟨hst, _, _, _, hsz⟩ := hM
      cases acc with
      | true =>
        simp only [↓reduceIte] at hHalt
        have hta : tc.state.1 = M.accept := hst.trans hHalt
        have hm : A.mode tc = .acc := by
          simp [A, PNP.CKSAlternatingTMCore.TapeATM.toATM, offlineTMToTapeATM, hta]
        refine ⟨⟨0, Or.inl hm⟩, fun n d hr => ?_, ?_⟩
        · cases hr with
          | refl => exact hsz
          | step hna _ _ => rw [hm] at hna; rcases hna with h | h <;> cases h
        · exact ⟨fun _ => rfl, fun _ => .acc hm⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hHalt
        have htr : tc.state.1 = M.reject := hst.trans hHalt
        have hm : A.mode tc = .rej := by
          simp [A, PNP.CKSAlternatingTMCore.TapeATM.toATM, offlineTMToTapeATM, htr,
            M.accept_ne_reject.symm]
        refine ⟨⟨0, Or.inr hm⟩, fun n d hr => ?_, ?_⟩
        · cases hr with
          | refl => exact hsz
          | step hna _ _ => rw [hm] at hna; rcases hna with h | h <;> cases h
        · simp only [Bool.false_eq_true, iff_false]
          intro hacc; cases hacc with
          | acc h | exist h _ _ | univ h _ => rw [hm] at h; cases h
    | succ rem ih =>
      intro t tc ht hM
      set c := PNP.SHL65OfflineSpaceTMCore.runCfg M x t
      by_cases hh : M.isHalting c.state
      · have hEq : PNP.SHL65OfflineSpaceTMCore.runCfg M x (t + 1) = c :=
          PNP.SHL65OfflineSpaceTMCore.stepCfg_of_isHalting M x hh
        exact ih (t + 1) tc (by omega) (hEq.symm ▸ hM)
      · obtain ⟨hst, hip, hwh, htape, hsz⟩ := hM
        have hneA : c.state ≠ M.accept := fun h => hh (Or.inl h)
        have hneR : c.state ≠ M.reject := fun h => hh (Or.inr h)
        have hm : A.mode tc = .exist := by
          simp [A, PNP.CKSAlternatingTMCore.TapeATM.toATM, offlineTMToTapeATM, hst, hneA, hneR]
        have hinSym : PNP.SHL65OfflineSpaceTMCore.inputSymAt x c.inPos =
            (if tc.state.2 then .leftEnd
             else match x[tc.ihead]? with | some b => .sym b | none => .rightEnd) := by
          cases hb : tc.state.2 with
          | true =>
            simp only [hb, ↓reduceIte] at hip ⊢
            simp [PNP.SHL65OfflineSpaceTMCore.inputSymAt, hip.1]
          | false =>
            simp only [hb, Bool.false_eq_true, ↓reduceIte] at hip ⊢
            unfold PNP.SHL65OfflineSpaceTMCore.inputSymAt
            have hne0 : c.inPos ≠ 0 := by omega
            have hsub : c.inPos - 1 = tc.ihead := by omega
            simp only [hne0, ↓reduceIte, hsub]
            by_cases hlt : tc.ihead < x.length
            · simp [hlt, List.getElem?_eq_getElem hlt]
            · simp [hlt, List.getElem?_eq_none (Nat.le_of_not_lt hlt)]
        set inSym := if tc.state.2 then PNP.SHL65OfflineSpaceTMCore.InputSym.leftEnd
          else match x[tc.ihead]? with | some b => .sym b | none => .rightEnd
        set wSym := tc.tape.getD tc.whead M.blank
        have hwSym : wSym = c.tape c.workPos := by rw [← hwh]; exact htape tc.whead
        set res := M.step c.state inSym wSym
        have hc1 : PNP.SHL65OfflineSpaceTMCore.runCfg M x (t + 1) =
            { state := res.1
              inPos := PNP.SHL65OfflineSpaceTMCore.moveInput x.length c.inPos res.2.1
              workPos := PNP.SHL65OfflineSpaceTMCore.moveWork c.workPos res.2.2.2
              tape := Function.update c.tape c.workPos res.2.2.1 } := by
          simp [PNP.SHL65OfflineSpaceTMCore.runCfg_succ, PNP.SHL65OfflineSpaceTMCore.stepCfg,
            c, hh, hinSym, hwSym, res]
        let tr : (Q × Bool) × Γ × PNP.CKSAlternatingTMCore.Dir × PNP.CKSAlternatingTMCore.Dir :=
          if tc.state.2 then
            match res.2.1 with
            | .right => ((res.1, false), res.2.2.1, .stay, dirSHLToCKS res.2.2.2)
            | _ => ((res.1, true), res.2.2.1, .stay, dirSHLToCKS res.2.2.2)
          else
            ((res.1, false), res.2.2.1, dirSHLToCKS res.2.1, dirSHLToCKS res.2.2.2)
        let tc' := (offlineTMToTapeATM M).applyTr x.length tc tr
        have hnext : A.next tc = [tc'] := by
          have hnh' : ¬ M.isHalting tc.state.1 := hst ▸ hh
          have hdel : (offlineTMToTapeATM M).delta tc.state x[tc.ihead]? wSym = [tr] := by
            dsimp only [offlineTMToTapeATM]
            simp only [hnh', ↓reduceIte]
            cases hb : tc.state.2 <;>
              simp [hb, tr, res, inSym, hst]
            · cases (M.step c.state .leftEnd wSym).2.1 <;> rfl
          simp only [A, PNP.CKSAlternatingTMCore.TapeATM.toATM]
          change ((offlineTMToTapeATM M).delta tc.state x[tc.ihead]? wSym).map _ = [tc']
          rw [hdel]; rfl
        have hNL_di : res.2.1 ≠ .left := hNL c.state inSym wSym
        have hwh' : tc'.whead = (PNP.SHL65OfflineSpaceTMCore.runCfg M x (t + 1)).workPos := by
          rw [hc1]
          have htr_w : tr.2.2.2 = dirSHLToCKS res.2.2.2 := by
            dsimp only [tr]; split_ifs
            · cases res.2.1 <;> rfl
            · rfl
          simp only [tc', PNP.CKSAlternatingTMCore.TapeATM.applyTr, htr_w, hwh]
          cases res.2.2.2 <;> rfl
        have hsz' : tc'.size ≤ S := by
          have hwp1 : (PNP.SHL65OfflineSpaceTMCore.runCfg M x (t + 1)).workPos < S := hSpace (t + 1)
          have hl : tc.tape.length ≤ S := le_trans (le_max_left _ _) hsz
          have hw1 : tc.whead + 1 ≤ S := le_trans (le_max_right _ _) hsz
          dsimp only [tc', PNP.CKSAlternatingTMCore.TapeATM.applyTr,
            PNP.CKSAlternatingTMCore.TCfg.size]
          rw [PNP.CKSAlternatingTMCore.writeAt_length]
          have hwh_eq : tc'.whead = (PNP.SHL65OfflineSpaceTMCore.runCfg M x (t + 1)).workPos := hwh'
          dsimp only [tc', PNP.CKSAlternatingTMCore.TapeATM.applyTr] at hwh_eq
          omega
        have hMatch' : Match (PNP.SHL65OfflineSpaceTMCore.runCfg M x (t + 1)) tc' := by
          refine ⟨?_, ?_, hwh', ?_, hsz'⟩
          · rw [hc1]; dsimp only [tc', PNP.CKSAlternatingTMCore.TapeATM.applyTr, tr]
            split_ifs
            · cases res.2.1 <;> rfl
            · rfl
          · rw [hc1]
            cases hb : tc.state.2 with
            | true =>
              simp only [hb, ↓reduceIte] at hip
              cases hdi : res.2.1 with
              | left => exact absurd hdi hNL_di
              | stay =>
                simp [tc', tr, hb, hdi, PNP.CKSAlternatingTMCore.TapeATM.applyTr,
                  PNP.CKSAlternatingTMCore.Dir.move, PNP.SHL65OfflineSpaceTMCore.moveInput, hip]
              | right =>
                simp [tc', tr, hb, hdi, PNP.CKSAlternatingTMCore.TapeATM.applyTr,
                  PNP.CKSAlternatingTMCore.Dir.move, PNP.SHL65OfflineSpaceTMCore.moveInput, hip]
            | false =>
              simp only [hb, Bool.false_eq_true, ↓reduceIte] at hip
              cases hdi : res.2.1 with
              | left => exact absurd hdi hNL_di
              | stay =>
                simp only [tc', tr, hb, Bool.false_eq_true, ↓reduceIte, hdi,
                  PNP.CKSAlternatingTMCore.TapeATM.applyTr, dirSHLToCKS,
                  PNP.CKSAlternatingTMCore.Dir.move, PNP.SHL65OfflineSpaceTMCore.moveInput]
                omega
              | right =>
                simp only [tc', tr, hb, Bool.false_eq_true, ↓reduceIte, hdi,
                  PNP.CKSAlternatingTMCore.TapeATM.applyTr, dirSHLToCKS,
                  PNP.CKSAlternatingTMCore.Dir.move, PNP.SHL65OfflineSpaceTMCore.moveInput]
                omega
          · intro k; rw [hc1]
            have htr_g : tr.2.1 = res.2.2.1 := by
              dsimp only [tr]; split_ifs
              · cases res.2.1 <;> rfl
              · rfl
            simp only [tc', PNP.CKSAlternatingTMCore.TapeATM.applyTr, htr_g,
              offlineTMToTapeATM, writeAt_getD_eq, hwh]
            by_cases hk : k = c.workPos
            · subst hk; simp
            · simp only [Function.update, hk, ↓reduceIte]
              simpa [List.getD_eq_getElem?_getD] using htape k
        obtain ⟨⟨t', hH'⟩, hSB', hAcc'⟩ := ih (t + 1) tc' (by omega) hMatch'
        refine ⟨⟨t' + 1, Or.inr (Or.inr fun d hd => by rw [hnext, List.mem_singleton] at hd; subst hd; exact hH')⟩,
          fun n d hreach => ?_, ?_⟩
        · cases hreach with
          | refl => exact hsz
          | step _ hd hrest' =>
            rw [hnext, List.mem_singleton] at hd; subst hd
            exact hSB' _ _ hrest'
        · constructor
          · intro hacc; cases hacc with
            | acc h => rw [hm] at h; cases h
            | univ h _ => rw [hm] at h; cases h
            | exist _ hd hacc' =>
              rw [hnext, List.mem_singleton] at hd; subst hd
              exact hAcc'.mp hacc'
          · intro hacc
            exact .exist hm (by rw [hnext]; simp) (hAcc'.mpr hacc)
  exact hrec T 0 (offlineTMToTapeATM M).init (Nat.zero_add T)
    ⟨rfl, by simp [offlineTMToTapeATM, PNP.CKSAlternatingTMCore.TapeATM.init,
      PNP.SHL65OfflineSpaceTMCore.initCfg], rfl, fun _ => rfl,
      by simpa [PNP.CKSAlternatingTMCore.TapeATM.init_size] using hS⟩

/-- Existential-step-bound `WRuns` wrapper (`WRunsAny`): tracks exact register output, input head
position, and peak register cap `K` without propagating step-count algebra (ideal for `PSPACE`). -/
def WRunsAny {R : ℕ} (p : WProg R) (w : List Bool) (ip : ℕ) (regs : Fin R → ℕ)
    (ok' : Bool) (ip' : ℕ) (P : (Fin R → ℕ) → Prop) (K : ℕ) : Prop :=
  ∃ S : ℕ, WRuns p w ip regs ok' ip' P S K

private theorem WRunsAny.of_runs {R : ℕ} {p : WProg R} {w : List Bool} {ip ip' S K : ℕ}
    {regs : Fin R → ℕ} {ok' : Bool} {P : (Fin R → ℕ) → Prop}
    (h : WRuns p w ip regs ok' ip' P S K) : WRunsAny p w ip regs ok' ip' P K := ⟨S, h⟩

private theorem WRunsAny.mono {R : ℕ} {p : WProg R} {w : List Bool} {ip ip' K K' : ℕ}
    {regs : Fin R → ℕ} {ok' : Bool} {P Q : (Fin R → ℕ) → Prop}
    (h : WRunsAny p w ip regs ok' ip' P K) (hPQ : ∀ r, P r → Q r) (hK : K ≤ K') :
    WRunsAny p w ip regs ok' ip' Q K' :=
  let ⟨S, hS⟩ := h; ⟨S, hS.mono hPQ le_rfl hK⟩

private theorem WRunsAny.seq_true {R : ℕ} {p q : WProg R} {w : List Bool} {ip ip₁ ip₂ K : ℕ}
    {regs : Fin R → ℕ} {ok₂ : Bool} {P₁ P₂ : (Fin R → ℕ) → Prop}
    (hp : WRunsAny p w ip regs true ip₁ P₁ K)
    (hq : ∀ r₁, P₁ r₁ → maxRegVal r₁ ≤ K → WRunsAny q w ip₁ r₁ ok₂ ip₂ P₂ K) :
    WRunsAny (p ;; q) w ip regs ok₂ ip₂ P₂ K := by
  obtain ⟨S₁, h1⟩ := hp
  have hq' := hq (p.eval w ip regs).regs (h1.regs_prop rfl)
    (le_trans ((WProg.eval_peak_bounds w p ip regs).2 h1.ok_eq) h1.peak_le)
  obtain ⟨S₂, h2⟩ := hq'
  refine ⟨S₁ + S₂, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [WProg.eval]; simp [h1.ok_eq, h1.inPos_eq rfl, h2.ok_eq]
  · intro hok; dsimp only [WProg.eval]; simp only [h1.ok_eq, ↓reduceIte, h1.inPos_eq rfl]
    exact h2.inPos_eq hok
  · intro hok; dsimp only [WProg.eval]; simp only [h1.ok_eq, ↓reduceIte, h1.inPos_eq rfl]
    exact h2.regs_prop hok
  · dsimp only [WProg.eval]; simp only [h1.ok_eq, ↓reduceIte, h1.inPos_eq rfl]
    exact Nat.add_le_add h1.steps_le h2.steps_le
  · dsimp only [WProg.eval]; simp only [h1.ok_eq, ↓reduceIte, h1.inPos_eq rfl]
    exact max_le h1.peak_le h2.peak_le

/-- Pure arithmetic `WProg` has no `.moveIn` or `.ifIn` instructions at all. -/
def WProgPureArith {R : ℕ} : WProg R → Prop
  | .skip | .fail | .setZero _ | .inc _ => True
  | .moveIn _ => False
  | .ifIn _ _ _ _ => False
  | .seq p q => WProgPureArith p ∧ WProgPureArith q
  | .ifDec _ p q => WProgPureArith p ∧ WProgPureArith q
  | .loopDec _ p => WProgPureArith p

private theorem wProgPureArith_compile_noLeft {R : ℕ} :
    ∀ (p : WProg R) (base : ℕ), WProgPureArith p → SRNoLeft (p.compile base)
  | .skip, _, _ => fun _ h => by simp [WProg.compile] at h
  | .fail, _, _ => fun _ h nxt => by simp [WProg.compile] at h; subst h; simp
  | .setZero _, _, _ => fun _ h nxt => by simp [WProg.compile] at h; subst h; simp
  | .inc _, _, _ => fun _ h nxt => by simp [WProg.compile] at h; subst h; simp
  | .moveIn _, _, h => False.elim h
  | .ifIn _ _ _ _, _, h => False.elim h
  | .seq p q, base, ⟨hp, hq⟩ => by
    intro ins hmem nxt
    simp only [WProg.compile, List.mem_append] at hmem
    rcases hmem with h1 | h2
    · exact wProgPureArith_compile_noLeft p base hp ins h1 nxt
    · exact wProgPureArith_compile_noLeft q _ hq ins h2 nxt
  | .ifDec r pZ pP, base, ⟨hZ, hP⟩ => by
    intro ins hmem nxt
    simp only [WProg.compile, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ((rfl | h1) | rfl) | h2
    · simp
    · exact wProgPureArith_compile_noLeft pZ _ hZ ins h1 nxt
    · simp
    · exact wProgPureArith_compile_noLeft pP _ hP ins h2 nxt
  | .loopDec r body, base, hb => by
    intro ins hmem nxt
    simp only [WProg.compile, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (rfl | h1) | rfl
    · simp
    · exact wProgPureArith_compile_noLeft body _ hb ins h1 nxt
    · simp

/-- Big-endian natural-number encoding of a binary word `x : Word` (`< 2 ^ x.length`). -/
def wordToNatBE : Word → ℕ
  | [] => 0
  | b :: xs => (if b then 1 else 0) * 2 ^ xs.length + wordToNatBE xs

private theorem wordToNatBE_lt (x : Word) : wordToNatBE x < 2 ^ x.length := by
  induction x with
  | nil => simp [wordToNatBE]
  | cons b xs ih =>
    simp only [wordToNatBE, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

private theorem wordToNatBE_append_singleton (xs : Word) (b : Bool) :
    wordToNatBE (xs ++ [b]) = 2 * wordToNatBE xs + (if b then 1 else 0) := by
  induction xs with
  | nil => cases b <;> simp [wordToNatBE]
  | cons a xs ih =>
    simp only [List.cons_append, wordToNatBE, List.length_append, List.length_singleton,
      ih, pow_succ]
    cases a <;> cases b <;> ring

/-- 11-instruction left-free `SRInstr` header (`pc = 0 .. 10`, entering body at `pc = 11`) that
advances off the left endmarker (`inPos = 0 → 1`) and scans raw input `x` to `inPos = x.length + 1`,
loading `rN = x.length` and `rX = wordToNatBE x` using scratch register `rTmp` (left at `0`). -/
def scanRawHeader {R : ℕ} (rN rX rTmp : Fin R) (rejPC : ℕ) : List (SRInstr R) :=
  [ .moveIn .right 1,
    .branchIn rejPC 2 2 11,
    .decBranch rX 5 3,
    .inc rTmp 4,
    .inc rTmp 2,
    .decBranch rTmp 7 6,
    .inc rX 5,
    .branchIn rejPC 9 8 rejPC,
    .inc rX 9,
    .inc rN 10,
    .moveIn .right 1 ]

private theorem scanRawHeader_noLeft {R : ℕ} (rN rX rTmp : Fin R) (rejPC : ℕ) :
    SRNoLeft (scanRawHeader rN rX rTmp rejPC) := by
  intro ins hmem nxt
  simp only [scanRawHeader, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Base-3 encoding of a `BinaryMachine.Symbol` (`none ↦ 0`, `some false ↦ 1`, `some true ↦ 2`). -/
def bmSymCode : PNP.BinaryMachine.Symbol → ℕ
  | none => 0
  | some false => 1
  | some true => 2

/-- Base-3 encoding of a half-tape `List BinaryMachine.Symbol` (LSB = head-adjacent cell). -/
def bmTapeCode : List PNP.BinaryMachine.Symbol → ℕ
  | [] => 0
  | s :: ss => bmSymCode s + 3 * bmTapeCode ss

private theorem bmTapeCode_lt (ss : List PNP.BinaryMachine.Symbol) :
    bmTapeCode ss < 3 ^ ss.length := by
  induction ss with
  | nil => simp [bmTapeCode]
  | cons s ss ih =>
    simp only [bmTapeCode, List.length_cons, pow_succ]
    have hs : bmSymCode s < 3 := by cases s with | none => decide | some b => cases b <;> decide
    omega

private theorem bmTapeCode_head_mod (ss : List PNP.BinaryMachine.Symbol) :
    bmTapeCode ss % 3 = bmSymCode (ss.head?.getD none) := by
  cases ss with
  | nil => rfl
  | cons s ss =>
    simp only [bmTapeCode, List.head?_cons, Option.getD_some, Nat.add_mul_mod_self_left]
    cases s with | none => simp [bmSymCode] | some b => cases b <;> simp [bmSymCode]

private theorem bmTapeCode_tail_div (ss : List PNP.BinaryMachine.Symbol) :
    bmTapeCode ss / 3 = bmTapeCode ss.tail := by
  cases ss with
  | nil => rfl
  | cons s ss =>
    simp only [bmTapeCode, List.tail_cons, Nat.add_mul_div_left _ _ (by decide : 0 < 3)]
    cases s with | none => simp [bmSymCode] | some b => cases b <;> simp [bmSymCode]

/-- Register indices (`U = 17`) for the pure-arithmetic `WProg` simulating a
`ClockedUniformBottleneckMachine W` in polynomial space. -/
private abbrev bmU : ℕ := 17
private abbrev bRN : Fin bmU := 0
private abbrev bRX : Fin bmU := 1
private abbrev bRE : Fin bmU := 2
private abbrev bRLim : Fin bmU := 3
private abbrev bRT : Fin bmU := 4
private abbrev bRQ : Fin bmU := 5
private abbrev bRLeft : Fin bmU := 6
private abbrev bRHead : Fin bmU := 7
private abbrev bRRight : Fin bmU := 8
private abbrev bRState : Fin bmU := 9
private abbrev bRSteps : Fin bmU := 10
private abbrev bRI : Fin bmU := 11
private abbrev bRTmp : Fin bmU := 12
private abbrev bRBit : Fin bmU := 13
private abbrev bRThree : Fin bmU := 14
private abbrev bRTwo : Fin bmU := 15
private abbrev bRAux : Fin bmU := 16

private theorem bmSymCode_lt3 (s : PNP.BinaryMachine.Symbol) : bmSymCode s < 3 := by
  cases s with | none => decide | some b => cases b <;> decide

private def codeToBMSym : ℕ → PNP.BinaryMachine.Symbol
  | 0 => none
  | 1 => some false
  | _ => some true

private theorem codeToBMSym_bmSymCode (s : PNP.BinaryMachine.Symbol) :
    codeToBMSym (bmSymCode s) = s := by
  cases s with | none => rfl | some b => cases b <;> rfl

private theorem uL_inj {U : ℕ} : Function.Injective (@uL U) := fun _ _ h =>
  Fin.ext (by simpa [uL] using congrArg Fin.val h)

@[simp] private theorem uL_eq_uL_iff {U : ℕ} (a b : Fin U) :
    (uL a : Fin (U + 12)) = uL b ↔ a = b :=
  ⟨fun h => uL_inj h, fun h => h ▸ rfl⟩

private theorem sL_ne_sL {U : ℕ} {i j : Fin 12} (h : i ≠ j) : (sL i : Fin (U + 12)) ≠ sL j :=
  fun heq => h (Fin.ext (by have := congrArg Fin.val heq; simp [sL] at this; omega))

@[simp] private theorem uL_ne_sL {U : ℕ} (u : Fin U) (i : Fin 12) : (uL u : Fin (U + 12)) ≠ sL i :=
  fun heq => by have := congrArg Fin.val heq; simp [uL, sL] at this; omega

@[simp] private theorem sL_ne_uL {U : ℕ} (i : Fin 12) (u : Fin U) : (sL i : Fin (U + 12)) ≠ uL u :=
  (uL_ne_sL u i).symm

private theorem wAddToRaw_wf' {R : ℕ} {d s t : Fin R} (hds : d ≠ s) (_hdt : d ≠ t) (hst : s ≠ t) :
    (wAddToRaw d s t).WF = true := by
  simp [wAddToRaw, WProg.WF, WProg.writes, hds, hds.symm, hst, hst.symm]

private theorem wAddToRaw_writes_ne' {R : ℕ} {r d s t : Fin R}
    (hrd : r ≠ d) (hrs : r ≠ s) (hrt : r ≠ t) : (wAddToRaw d s t).writes r = false := by
  simp [wAddToRaw, WProg.writes, hrd, hrd.symm, hrs, hrs.symm, hrt, hrt.symm]

private theorem wCopyRaw_wf' {R : ℕ} {d s t : Fin R} (hds : d ≠ s) (hdt : d ≠ t) (hst : s ≠ t) :
    (wCopyRaw d s t).WF = true := by
  simp [wCopyRaw, WProg.WF, wAddToRaw_wf' hds hdt hst]

private theorem wCopyRaw_writes_ne' {R : ℕ} {r d s t : Fin R}
    (hrd : r ≠ d) (hrs : r ≠ s) (hrt : r ≠ t) : (wCopyRaw d s t).writes r = false := by
  simp [wCopyRaw, WProg.writes, hrd, hrd.symm, wAddToRaw_writes_ne' hrd hrs hrt]

private theorem UserUpd_self {U : ℕ} {regs r' : Fin (U + 12) → ℕ} {dst : Fin U} {v : ℕ}
    (h : UserUpd regs dst v r') : r' (uL dst) = v := by simpa using h dst

private theorem UserUpd_ne {U : ℕ} {regs r' : Fin (U + 12) → ℕ} {dst u : Fin U} {v : ℕ}
    (h : UserUpd regs dst v r') (hne : u ≠ dst) : r' (uL u) = regs (uL u) := by
  simpa [hne] using h u

/-- Pure-arithmetic simultaneous quotient and remainder by `2`: `qReg := src / 2`, `rReg := src % 2`
(`qReg ≠ rReg`, aliasing-safe for `src`, `NoHighScratch 2`, `WProgPureArith`). -/
private def wDivMod2U (qReg rReg srcReg : Fin bmU) : WProg (bmU + 12) :=
  wCopyRaw (sL 0) (uL srcReg) (sL 1) ;; .setZero (uL qReg) ;; .setZero (uL rReg) ;;
  .loopDec (sL 0) (.ifDec (uL rReg) (.inc (uL rReg)) (.inc (uL qReg)))

/-- Pure-arithmetic simultaneous quotient and remainder by `3`: `qReg := src / 3`, `rReg := src % 3`
(`qReg ≠ rReg`, aliasing-safe for `src`, `NoHighScratch 2`, `WProgPureArith`). -/
private def wDivMod3U (qReg rReg srcReg : Fin bmU) : WProg (bmU + 12) :=
  wCopyRaw (sL 0) (uL srcReg) (sL 1) ;; .setZero (uL qReg) ;; .setZero (uL rReg) ;;
  .loopDec (sL 0)
    (.ifDec (uL rReg) (.inc (uL rReg))
      (.ifDec (uL rReg) (.inc (uL rReg) ;; .inc (uL rReg)) (.inc (uL qReg))))

/-- Pure-arithmetic multiplication `dst := a * b` (aliasing-safe, `NoHighScratch 3`). -/
private def wMulLocalU (dst a b : Fin bmU) : WProg (bmU + 12) :=
  wCopyRaw (sL 0) (uL a) (sL 1) ;; wCopyRaw (sL 2) (uL b) (sL 1) ;;
  .setZero (uL dst) ;; .loopDec (sL 0) (wAddToRaw (uL dst) (sL 2) (sL 1))

/-- Pure-arithmetic multi-way switch helper (`NoHighScratch k` for `8 ≤ k`). -/
private def wSwitchLocalDec (f : ℕ → WProg (bmU + 12)) (dflt : WProg (bmU + 12)) :
    ℕ → ℕ → WProg (bmU + 12)
  | _, 0 => dflt
  | idx, m + 1 => .ifDec (sL 7) (f idx) (wSwitchLocalDec f dflt (idx + 1) m)

/-- Pure-arithmetic bounded switch on `a ∈ {0, ..., n - 1}` (`NoHighScratch k` for `8 ≤ k`). -/
private def wSwitchLocalU (a : Fin bmU) (n : ℕ) (f : ℕ → WProg (bmU + 12))
    (dflt : WProg (bmU + 12)) : WProg (bmU + 12) :=
  wCopyRaw (sL 7) (uL a) (sL 1) ;; wSwitchLocalDec f dflt 0 n

/-- Push a base-3 digit held in `symReg` onto `tapeReg`: `tapeReg := symReg + 3 * tapeReg`
(clobbers `bRAux`, `NoHighScratch 2`, `WProgPureArith`). -/
private def wPushSym3U (tapeReg symReg : Fin bmU) : WProg (bmU + 12) :=
  wCopyU bRAux tapeReg ;; wAddU tapeReg tapeReg bRAux ;; wAddU tapeReg tapeReg bRAux ;;
  wAddU tapeReg tapeReg symReg

/-- Push a constant base-3 digit `c ∈ {1, 2}` onto `tapeReg` (clobbers `bRAux`, `NoHighScratch 2`). -/
private def wPushConst3U (tapeReg : Fin bmU) (c : ℕ) : WProg (bmU + 12) :=
  wCopyU bRAux tapeReg ;; wAddU tapeReg tapeReg bRAux ;; wAddU tapeReg tapeReg bRAux ;;
  wConstU bRAux c ;; wAddU tapeReg tapeReg bRAux

/-- Evaluate `dst := coeff * (baseReg + offset) ^ deg` (clobbers `bRAux`, `NoHighScratch 3`). -/
private def wPolyPowU (dst baseReg : Fin bmU) (coeff offset : ℕ) : ℕ → WProg (bmU + 12)
  | 0 => wConstU dst coeff
  | d + 1 =>
    wPolyPowU dst baseReg coeff offset d ;;
    wConstU bRAux offset ;; wAddU bRAux bRAux baseReg ;; wMulLocalU dst dst bRAux

/-- Single physical transition of `prog : BinaryMachine.Program` on base-3 tape registers
`(bRState, bRLeft, bRHead, bRRight)` (`NoHighScratch 2`, exact no-op when halted). -/
private def wBMActionU (prog : PNP.BinaryMachine.Program) (q a : ℕ) : WProg (bmU + 12) :=
  match PNP.BinaryMachine.lookup prog q (codeToBMSym a) with
  | none => .skip
  | some ins =>
    if ins.1 < prog.length then
      if ins.2 = 1 then
        wPushSym3U bRRight bRHead ;; wDivMod3U bRLeft bRHead bRLeft ;; wConstU bRState ins.1
      else if ins.2 = 2 then
        wPushSym3U bRLeft bRHead ;; wDivMod3U bRRight bRHead bRRight ;; wConstU bRState ins.1
      else if ins.2 = 3 then
        wConstU bRHead 0 ;; wConstU bRState ins.1
      else if ins.2 = 4 then
        wConstU bRHead 1 ;; wConstU bRState ins.1
      else if ins.2 = 5 then
        wConstU bRHead 2 ;; wConstU bRState ins.1
      else .skip
    else .skip

/-- Full single-step transition of `prog : BinaryMachine.Program` (`NoHighScratch 8`). -/
private def wBMStepU (prog : PNP.BinaryMachine.Program) : WProg (bmU + 12) :=
  wSwitchLocalU bRState prog.length
    (fun q => wSwitchLocalU bRHead 3 (fun a => wBMActionU prog q a) .skip) .skip

/-- Build `BinaryMachine.initial (M.passPacket x t q)` in `(bRState, bRLeft, bRHead, bRRight)`
from `(bRN = |x|, bRX = wordToNatBE x, bRE = E, bRT = t, bRQ = q)` (`NoHighScratch 10`). -/
private def wInitPacketTapeU : WProg (bmU + 12) :=
  wConstU bRRight 0 ;;
  wForLoopU bRI bRQ 0 (wPushConst3U bRRight 2) ;;
  (wCopyU bRTmp bRT ;;
   wForLoopU bRI bRE 0
     (wDivMod2U bRTmp bRBit bRTmp ;; .inc (uL bRBit) ;; wPushSym3U bRRight bRBit)) ;;
  wPushConst3U bRRight 1 ;;
  wForLoopU bRI bRE 0 (wPushConst3U bRRight 2) ;;
  (wCopyU bRTmp bRX ;;
   wForLoopU bRI bRN 0
     (wDivMod2U bRTmp bRBit bRTmp ;; .inc (uL bRBit) ;; wPushSym3U bRRight bRBit)) ;;
  wPushConst3U bRRight 1 ;;
  wForLoopU bRI bRN 0 (wPushConst3U bRRight 2) ;;
  wDivMod3U bRRight bRHead bRRight ;;
  wConstU bRLeft 0 ;;
  wConstU bRState 0

/-- Full pure-arithmetic `WProg` simulating `M : ClockedUniformBottleneckMachine W` from
`bRN = |x|, bRX = wordToNatBE x`. -/
private def bottleneckSimBody {W : ℕ} (M : ClockedUniformBottleneckMachine W) :
    WProg (bmU + 12) :=
  wPolyPowU bRE bRN M.expC 2 M.expD ;;
  wConstU bRLim 1 ;;
  wForLoopU bRI bRE 0 (wCopyU bRAux bRLim ;; wAddU bRLim bRLim bRAux) ;;
  wConstU bRQ M.init.val ;;
  wForLoopU bRT bRLim 2
    (wInitPacketTapeU ;;
     wCopyU bRTmp bRN ;; wAddU bRTmp bRTmp bRN ;;
     wAddU bRTmp bRTmp bRE ;; wAddU bRTmp bRTmp bRE ;;
     wAddU bRTmp bRTmp bRQ ;; .inc (uL bRTmp) ;; .inc (uL bRTmp) ;;
     wPolyPowU bRSteps bRTmp M.passCoeff 1 M.passDeg ;;
     wForLoopU bRI bRSteps 1 (wBMStepU M.passProg) ;;
     wConstU bRQ 0 ;; wConstU bRTmp W ;;
     wForLoopU bRI bRTmp 1
       (.ifDec (uL bRHead) .skip
         (.inc (uL bRHead) ;; .inc (uL bRQ) ;; wDivMod3U bRRight bRHead bRRight))) ;;
  wSwitchLocalU bRQ W
    (fun q => if h : q < W then (if M.accept ⟨q, h⟩ then .skip else .fail) else .fail) .fail

/-! #### `WProgPureArith`, `WF`, `NoHighScratch`, and `WRunsAny` Combinator Proofs -/

private theorem wSetConst_pure {R : ℕ} (dst : Fin R) : ∀ c, WProgPureArith (wSetConst dst c)
  | 0 => trivial
  | c + 1 => ⟨wSetConst_pure dst c, trivial⟩

private theorem wAddToRaw_pure {R : ℕ} (d s t : Fin R) : WProgPureArith (wAddToRaw d s t) := by
  simp [wAddToRaw, WProgPureArith]

private theorem wCopyRaw_pure {R : ℕ} (d s t : Fin R) : WProgPureArith (wCopyRaw d s t) := by
  simp [wCopyRaw, WProgPureArith, wAddToRaw_pure]

private theorem wConstU_pure {U : ℕ} (d : Fin U) (c : ℕ) : WProgPureArith (wConstU d c) :=
  wSetConst_pure _ c

private theorem wCopyU_pure {U : ℕ} (d a : Fin U) : WProgPureArith (wCopyU d a) := by
  simp [wCopyU, WProgPureArith, wCopyRaw_pure]

private theorem wAddU_pure {U : ℕ} (d a b : Fin U) : WProgPureArith (wAddU d a b) := by
  simp [wAddU, WProgPureArith, wCopyRaw_pure, wAddToRaw_pure]

private theorem wForLoopU_pure {U : ℕ} (i b : Fin U) (s : Fin 3) {body : WProg (U + 12)}
    (hb : WProgPureArith body) : WProgPureArith (wForLoopU i b s body) := by
  simp [wForLoopU, WProgPureArith, wCopyRaw_pure, hb]

private theorem wDivMod2U_pure (q r s : Fin bmU) : WProgPureArith (wDivMod2U q r s) := by
  simp [wDivMod2U, WProgPureArith, wCopyRaw_pure]

private theorem wDivMod3U_pure (q r s : Fin bmU) : WProgPureArith (wDivMod3U q r s) := by
  simp [wDivMod3U, WProgPureArith, wCopyRaw_pure]

private theorem wMulLocalU_pure (d a b : Fin bmU) : WProgPureArith (wMulLocalU d a b) := by
  simp [wMulLocalU, WProgPureArith, wCopyRaw_pure, wAddToRaw_pure]

private theorem wSwitchLocalU_pure (a : Fin bmU) (n : ℕ) {f : ℕ → WProg (bmU + 12)}
    {dflt : WProg (bmU + 12)} (hf : ∀ i < n, WProgPureArith (f i)) (hd : WProgPureArith dflt) :
    WProgPureArith (wSwitchLocalU a n f dflt) := by
  have hdec : ∀ idx m, (∀ i, idx ≤ i → i < idx + m → WProgPureArith (f i)) →
      WProgPureArith (wSwitchLocalDec f dflt idx m) := by
    intro idx m; induction m generalizing idx with
    | zero => intro _; exact hd
    | succ m ih =>
      intro h; exact ⟨h idx le_rfl (by omega), ih (idx + 1) (fun i h1 h2 => h i (by omega) (by omega))⟩
  exact ⟨wCopyRaw_pure _ _ _, hdec 0 n (fun i _ hi => hf i (by simpa using hi))⟩

private theorem wPushSym3U_pure (t s : Fin bmU) : WProgPureArith (wPushSym3U t s) := by
  simp [wPushSym3U, WProgPureArith, wCopyU_pure, wAddU_pure]

private theorem wPushConst3U_pure (t : Fin bmU) (c : ℕ) : WProgPureArith (wPushConst3U t c) := by
  simp [wPushConst3U, WProgPureArith, wCopyU_pure, wAddU_pure, wConstU_pure]

private theorem wPolyPowU_pure (dst b : Fin bmU) (c o : ℕ) :
    ∀ d, WProgPureArith (wPolyPowU dst b c o d)
  | 0 => wConstU_pure _ _
  | d + 1 => by
    simp [wPolyPowU, WProgPureArith, wPolyPowU_pure dst b c o d, wConstU_pure, wAddU_pure,
      wMulLocalU_pure]

private theorem wBMActionU_pure (prog : PNP.BinaryMachine.Program) (q a : ℕ) :
    WProgPureArith (wBMActionU prog q a) := by
  unfold wBMActionU
  cases PNP.BinaryMachine.lookup prog q (codeToBMSym a) with
  | none => trivial
  | some ins =>
    dsimp only
    split_ifs <;> simp [WProgPureArith, wPushSym3U_pure, wDivMod3U_pure, wConstU_pure]

private theorem wBMStepU_pure (prog : PNP.BinaryMachine.Program) :
    WProgPureArith (wBMStepU prog) :=
  wSwitchLocalU_pure _ _ (fun q _ => wSwitchLocalU_pure _ _ (fun a _ => wBMActionU_pure prog q a) trivial) trivial

private theorem wInitPacketTapeU_pure : WProgPureArith wInitPacketTapeU := by
  have hb2 : WProgPureArith
      (wDivMod2U bRTmp bRBit bRTmp ;; .inc (uL bRBit) ;; wPushSym3U bRRight bRBit) :=
    ⟨wDivMod2U_pure _ _ _, ⟨trivial, wPushSym3U_pure _ _⟩⟩
  simp [wInitPacketTapeU, WProgPureArith, wConstU_pure, wCopyU_pure, wPushConst3U_pure,
    wDivMod3U_pure, wForLoopU_pure _ _ _ (wPushConst3U_pure _ _), wForLoopU_pure _ _ _ hb2]

private theorem bottleneckSimBody_pure {W : ℕ} (M : ClockedUniformBottleneckMachine W) :
    WProgPureArith (bottleneckSimBody M) := by
  have h1 : WProgPureArith (wForLoopU bRI bRE 0 (wCopyU bRAux bRLim ;; wAddU bRLim bRLim bRAux)) :=
    wForLoopU_pure _ _ _ ⟨wCopyU_pure _ _, wAddU_pure _ _ _⟩
  have h2 : WProgPureArith (wForLoopU bRI bRSteps 1 (wBMStepU M.passProg)) :=
    wForLoopU_pure _ _ _ (wBMStepU_pure _)
  have h3 : WProgPureArith (wForLoopU bRI bRTmp 1 (.ifDec (uL bRHead) .skip
      (.inc (uL bRHead) ;; .inc (uL bRQ) ;; wDivMod3U bRRight bRHead bRRight))) :=
    wForLoopU_pure _ _ _ ⟨trivial, ⟨trivial, ⟨trivial, wDivMod3U_pure _ _ _⟩⟩⟩
  have h4 : WProgPureArith (wForLoopU bRT bRLim 2 (wInitPacketTapeU ;;
      wCopyU bRTmp bRN ;; wAddU bRTmp bRTmp bRN ;; wAddU bRTmp bRTmp bRE ;;
      wAddU bRTmp bRTmp bRE ;; wAddU bRTmp bRTmp bRQ ;; .inc (uL bRTmp) ;; .inc (uL bRTmp) ;;
      wPolyPowU bRSteps bRTmp M.passCoeff 1 M.passDeg ;;
      wForLoopU bRI bRSteps 1 (wBMStepU M.passProg) ;;
      wConstU bRQ 0 ;; wConstU bRTmp W ;; wForLoopU bRI bRTmp 1 (.ifDec (uL bRHead) .skip
        (.inc (uL bRHead) ;; .inc (uL bRQ) ;; wDivMod3U bRRight bRHead bRRight)))) :=
    wForLoopU_pure _ _ _ (by
      simp [WProgPureArith, wInitPacketTapeU_pure, wCopyU_pure, wAddU_pure, wPolyPowU_pure,
        h2, wConstU_pure, h3])
  have h5 : WProgPureArith (wSwitchLocalU bRQ W
      (fun q => if h : q < W then (if M.accept ⟨q, h⟩ then .skip else .fail) else .fail) .fail) :=
    wSwitchLocalU_pure bRQ W (f := fun q => if h : q < W then
      (if M.accept ⟨q, h⟩ then .skip else .fail) else .fail) (dflt := .fail)
      (fun q _ => by split_ifs <;> trivial) trivial
  simp [bottleneckSimBody, WProgPureArith, wPolyPowU_pure, wConstU_pure, h1, h4, h5]

private theorem wDivMod2U_wf (q r s : Fin bmU) : (wDivMod2U q r s).WF = true := by
  simp [wDivMod2U, WProg.WF, WProg.writes, wCopyRaw_wf' (sL_ne_uL 0 s) (sL_ne_sL (by decide))
    (uL_ne_sL s 1), uL_ne_sL, sL_ne_uL]

private theorem wDivMod2U_nhs (q r s : Fin bmU) : NoHighScratch 2 (wDivMod2U q r s) := by
  intro i hi
  have h0 : sL i ≠ (sL 0 : Fin (bmU + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h1 : sL i ≠ (sL 1 : Fin (bmU + 12)) := sL_ne_sL (by intro h; subst h; omega)
  simp [wDivMod2U, WProg.writes, wCopyRaw_writes_ne' h0 (sL_ne_uL i s) h1, sL_ne_uL, h0.symm]

private theorem wDivMod3U_wf (q r s : Fin bmU) : (wDivMod3U q r s).WF = true := by
  simp [wDivMod3U, WProg.WF, WProg.writes, wCopyRaw_wf' (sL_ne_uL 0 s) (sL_ne_sL (by decide))
    (uL_ne_sL s 1), uL_ne_sL, sL_ne_uL]

private theorem wDivMod3U_nhs (q r s : Fin bmU) : NoHighScratch 2 (wDivMod3U q r s) := by
  intro i hi
  have h0 : sL i ≠ (sL 0 : Fin (bmU + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h1 : sL i ≠ (sL 1 : Fin (bmU + 12)) := sL_ne_sL (by intro h; subst h; omega)
  simp [wDivMod3U, WProg.writes, wCopyRaw_writes_ne' h0 (sL_ne_uL i s) h1, sL_ne_uL, h0.symm]

private theorem wMulLocalU_wf (d a b : Fin bmU) : (wMulLocalU d a b).WF = true := by
  have h01 : (sL 0 : Fin (bmU + 12)) ≠ sL 1 := sL_ne_sL (by decide)
  have h21 : (sL 2 : Fin (bmU + 12)) ≠ sL 1 := sL_ne_sL (by decide)
  have h02 : (sL 0 : Fin (bmU + 12)) ≠ sL 2 := sL_ne_sL (by decide)
  simp [wMulLocalU, WProg.WF, WProg.writes, wCopyRaw_wf' (sL_ne_uL 0 a) h01 (uL_ne_sL a 1),
    wCopyRaw_wf' (sL_ne_uL 2 b) h21 (uL_ne_sL b 1),
    wAddToRaw_wf' (uL_ne_sL d 2) (uL_ne_sL d 1) h21,
    wAddToRaw_writes_ne' (sL_ne_uL 0 d) h02 h01]

private theorem wMulLocalU_nhs (d a b : Fin bmU) : NoHighScratch 3 (wMulLocalU d a b) := by
  intro i hi
  have h0 : sL i ≠ (sL 0 : Fin (bmU + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h1 : sL i ≠ (sL 1 : Fin (bmU + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h2 : sL i ≠ (sL 2 : Fin (bmU + 12)) := sL_ne_sL (by intro h; subst h; omega)
  simp [wMulLocalU, WProg.writes, wCopyRaw_writes_ne' h0 (sL_ne_uL i a) h1,
    wCopyRaw_writes_ne' h2 (sL_ne_uL i b) h1, wAddToRaw_writes_ne' (sL_ne_uL i d) h2 h1,
    sL_ne_uL, h0.symm]

private theorem wSwitchLocalU_wf (a : Fin bmU) (n : ℕ) {f : ℕ → WProg (bmU + 12)}
    {dflt : WProg (bmU + 12)} (hf : ∀ i < n, (f i).WF = true) (hd : dflt.WF = true) :
    (wSwitchLocalU a n f dflt).WF = true := by
  have hdec : ∀ idx m, (∀ i, idx ≤ i → i < idx + m → (f i).WF = true) →
      (wSwitchLocalDec f dflt idx m).WF = true := by
    intro idx m; induction m generalizing idx with
    | zero => intro _; exact hd
    | succ m ih =>
      intro h; simp [wSwitchLocalDec, WProg.WF, h idx le_rfl (by omega),
        ih (idx + 1) (fun i h1 h2 => h i (by omega) (by omega))]
  simp [wSwitchLocalU, WProg.WF,
    wCopyRaw_wf' (sL_ne_uL 7 a) (sL_ne_sL (by decide)) (uL_ne_sL a 1),
    hdec 0 n (fun i _ hi => hf i (by simpa using hi))]

private theorem wSwitchLocalU_nhs {k : ℕ} (hk : 8 ≤ k) (a : Fin bmU) (n : ℕ)
    {f : ℕ → WProg (bmU + 12)} {dflt : WProg (bmU + 12)}
    (hf : ∀ i < n, NoHighScratch k (f i)) (hd : NoHighScratch k dflt) :
    NoHighScratch k (wSwitchLocalU a n f dflt) := by
  have hdec : ∀ idx m, (∀ i, idx ≤ i → i < idx + m → NoHighScratch k (f i)) →
      NoHighScratch k (wSwitchLocalDec f dflt idx m) := by
    intro idx m; induction m generalizing idx with
    | zero => intro _; exact hd
    | succ m ih =>
      intro h i hi
      have h7 : sL i ≠ (sL 7 : Fin (bmU + 12)) := sL_ne_sL (by intro h'; subst h'; omega)
      simp [wSwitchLocalDec, WProg.writes, h7.symm, h idx le_rfl (by omega) i hi,
        ih (idx + 1) (fun j h1 h2 => h j (by omega) (by omega)) i hi]
  intro i hi
  have h1 : sL i ≠ (sL 1 : Fin (bmU + 12)) := sL_ne_sL (by intro h'; subst h'; omega)
  have h7 : sL i ≠ (sL 7 : Fin (bmU + 12)) := sL_ne_sL (by intro h'; subst h'; omega)
  simp [wSwitchLocalU, WProg.writes, wCopyRaw_writes_ne' h7 (sL_ne_uL i a) h1,
    hdec 0 n (fun j _ hj => hf j (by simpa using hj)) i hi]

private theorem wPushSym3U_wf (t s : Fin bmU) : (wPushSym3U t s).WF = true := by
  simp [wPushSym3U, WProg.WF, wCopyU_wf, wAddU_wf]

private theorem wPushSym3U_nhs (t s : Fin bmU) : NoHighScratch 2 (wPushSym3U t s) :=
  (wCopyU_nhs _ _).seq ((wAddU_nhs _ _ _).seq ((wAddU_nhs _ _ _).seq (wAddU_nhs _ _ _)))

private theorem wPushConst3U_wf (t : Fin bmU) (c : ℕ) : (wPushConst3U t c).WF = true := by
  simp [wPushConst3U, WProg.WF, wCopyU_wf, wAddU_wf, wConstU_wf]

private theorem wPushConst3U_nhs (t : Fin bmU) (c : ℕ) : NoHighScratch 2 (wPushConst3U t c) :=
  (wCopyU_nhs _ _).seq ((wAddU_nhs _ _ _).seq ((wAddU_nhs _ _ _).seq
    (((wConstU_nhs _ _).mono (by omega)).seq (wAddU_nhs _ _ _))))

private theorem wPolyPowU_wf (dst b : Fin bmU) (c o : ℕ) : ∀ d, (wPolyPowU dst b c o d).WF = true
  | 0 => wConstU_wf _ _
  | d + 1 => by simp [wPolyPowU, WProg.WF, wPolyPowU_wf dst b c o d, wConstU_wf, wAddU_wf, wMulLocalU_wf]

private theorem wPolyPowU_nhs (dst b : Fin bmU) (c o : ℕ) :
    ∀ d, NoHighScratch 3 (wPolyPowU dst b c o d)
  | 0 => (wConstU_nhs _ _).mono (by omega)
  | d + 1 =>
    (wPolyPowU_nhs dst b c o d).seq (((wConstU_nhs _ _).mono (by omega)).seq
      (((wAddU_nhs _ _ _).mono (by omega)).seq (wMulLocalU_nhs _ _ _)))

private theorem wBMActionU_wf (prog : PNP.BinaryMachine.Program) (q a : ℕ) :
    (wBMActionU prog q a).WF = true := by
  unfold wBMActionU
  cases PNP.BinaryMachine.lookup prog q (codeToBMSym a) with
  | none => rfl
  | some ins => dsimp only; split_ifs <;> simp [WProg.WF, wPushSym3U_wf, wDivMod3U_wf, wConstU_wf]

private theorem wBMActionU_nhs (prog : PNP.BinaryMachine.Program) (q a : ℕ) :
    NoHighScratch 8 (wBMActionU prog q a) := by
  unfold wBMActionU
  cases PNP.BinaryMachine.lookup prog q (codeToBMSym a) with
  | none => intro _ _; rfl
  | some ins =>
    dsimp only; split_ifs
    · exact ((wPushSym3U_nhs _ _).mono (by omega)).seq
        (((wDivMod3U_nhs _ _ _).mono (by omega)).seq ((wConstU_nhs _ _).mono (by omega)))
    · exact ((wPushSym3U_nhs _ _).mono (by omega)).seq
        (((wDivMod3U_nhs _ _ _).mono (by omega)).seq ((wConstU_nhs _ _).mono (by omega)))
    · exact ((wConstU_nhs _ _).mono (by omega)).seq ((wConstU_nhs _ _).mono (by omega))
    · exact ((wConstU_nhs _ _).mono (by omega)).seq ((wConstU_nhs _ _).mono (by omega))
    · exact ((wConstU_nhs _ _).mono (by omega)).seq ((wConstU_nhs _ _).mono (by omega))
    · intro _ _; rfl
    · intro _ _; rfl

private theorem wBMStepU_wf (prog : PNP.BinaryMachine.Program) : (wBMStepU prog).WF = true :=
  wSwitchLocalU_wf _ _ (fun q _ => wSwitchLocalU_wf _ _ (fun a _ => wBMActionU_wf prog q a) rfl) rfl

private theorem wBMStepU_nhs (prog : PNP.BinaryMachine.Program) : NoHighScratch 8 (wBMStepU prog) :=
  wSwitchLocalU_nhs le_rfl _ _
    (fun q _ => wSwitchLocalU_nhs le_rfl _ _ (fun a _ => wBMActionU_nhs prog q a) (fun _ _ => rfl))
    (fun _ _ => rfl)

private theorem wInitPacketTapeU_wf : wInitPacketTapeU.WF = true := by
  have hInc : NoHighScratch 9 (.inc (uL bRBit)) := fun _ _ => by simp [WProg.writes, sL_ne_uL]
  have hb2 : NoHighScratch 9
      (wDivMod2U bRTmp bRBit bRTmp ;; .inc (uL bRBit) ;; wPushSym3U bRRight bRBit) :=
    ((wDivMod2U_nhs _ _ _).mono (by omega)).seq (hInc.seq ((wPushSym3U_nhs _ _).mono (by omega)))
  simp [wInitPacketTapeU, WProg.WF, wConstU_wf, wCopyU_wf, wPushConst3U_wf, wDivMod3U_wf,
    wForLoopU_wf _ _ 0 (wPushConst3U_wf _ _) ((wPushConst3U_nhs _ _).mono (by omega)),
    wForLoopU_wf _ _ 0 (by simp [WProg.WF, wDivMod2U_wf, wPushSym3U_wf]) hb2]

private theorem wInitPacketTapeU_nhs : NoHighScratch 10 wInitPacketTapeU := by
  have hInc : NoHighScratch 9 (.inc (uL bRBit)) := fun _ _ => by simp [WProg.writes, sL_ne_uL]
  have hb2 : NoHighScratch 9
      (wDivMod2U bRTmp bRBit bRTmp ;; .inc (uL bRBit) ;; wPushSym3U bRRight bRBit) :=
    ((wDivMod2U_nhs _ _ _).mono (by omega)).seq (hInc.seq ((wPushSym3U_nhs _ _).mono (by omega)))
  have h1 : NoHighScratch 10 (wForLoopU bRI bRQ 0 (wPushConst3U bRRight 2)) :=
    wForLoopU_nhs _ _ 0 ((wPushConst3U_nhs _ _).mono (by omega))
  have h2 : NoHighScratch 10 (wForLoopU bRI bRE 0
      (wDivMod2U bRTmp bRBit bRTmp ;; .inc (uL bRBit) ;; wPushSym3U bRRight bRBit)) :=
    wForLoopU_nhs _ _ 0 hb2
  have h3 : NoHighScratch 10 (wForLoopU bRI bRE 0 (wPushConst3U bRRight 2)) :=
    wForLoopU_nhs _ _ 0 ((wPushConst3U_nhs _ _).mono (by omega))
  have h4 : NoHighScratch 10 (wForLoopU bRI bRN 0
      (wDivMod2U bRTmp bRBit bRTmp ;; .inc (uL bRBit) ;; wPushSym3U bRRight bRBit)) :=
    wForLoopU_nhs _ _ 0 hb2
  have h5 : NoHighScratch 10 (wForLoopU bRI bRN 0 (wPushConst3U bRRight 2)) :=
    wForLoopU_nhs _ _ 0 ((wPushConst3U_nhs _ _).mono (by omega))
  exact ((wConstU_nhs _ _).mono (by omega)).seq (h1.seq ((((wCopyU_nhs _ _).mono (by omega)).seq h2).seq
    (((wPushConst3U_nhs _ _).mono (by omega)).seq (h3.seq ((((wCopyU_nhs _ _).mono (by omega)).seq h4).seq
    (((wPushConst3U_nhs _ _).mono (by omega)).seq (h5.seq
    (((wDivMod3U_nhs _ _ _).mono (by omega)).seq (((wConstU_nhs _ _).mono (by omega)).seq
    ((wConstU_nhs _ _).mono (by omega)))))))))))

private theorem bottleneckSimBody_wf {W : ℕ} (M : ClockedUniformBottleneckMachine W) :
    (bottleneckSimBody M).WF = true := by
  have hExp : (wForLoopU bRI bRE 0 (wCopyU bRAux bRLim ;; wAddU bRLim bRLim bRAux)).WF = true :=
    wForLoopU_wf _ _ 0 (by simp [WProg.WF, wCopyU_wf, wAddU_wf])
      (((wCopyU_nhs _ _).mono (by omega)).seq ((wAddU_nhs _ _ _).mono (by omega)))
  have hStepW : (wForLoopU bRI bRSteps 1 (wBMStepU M.passProg)).WF = true :=
    wForLoopU_wf _ _ 1 (wBMStepU_wf _) ((wBMStepU_nhs _).mono (by omega))
  have hStepN : NoHighScratch 11 (wForLoopU bRI bRSteps 1 (wBMStepU M.passProg)) :=
    wForLoopU_nhs _ _ 1 ((wBMStepU_nhs _).mono (by omega))
  let readB : WProg (bmU + 12) :=
    .ifDec (uL bRHead) .skip (.inc (uL bRHead) ;; .inc (uL bRQ) ;; wDivMod3U bRRight bRHead bRRight)
  have hReadW : (wForLoopU bRI bRTmp 1 readB).WF = true :=
    wForLoopU_wf _ _ 1 (by simp [readB, WProg.WF, wDivMod3U_wf])
      (fun i hi => by simp [readB, WProg.writes, sL_ne_uL, wDivMod3U_nhs _ _ _ i (by omega)])
  have hReadN : NoHighScratch 11 (wForLoopU bRI bRTmp 1 readB) :=
    wForLoopU_nhs _ _ 1
      (fun i hi => by simp [readB, WProg.writes, sL_ne_uL, wDivMod3U_nhs _ _ _ i (by omega)])
  have hIncN : ∀ r : Fin bmU, NoHighScratch 11 (.inc (uL r)) := fun _ _ _ => by
    simp [WProg.writes, sL_ne_uL]
  have hOuterW : (wForLoopU bRT bRLim 2 (wInitPacketTapeU ;;
      wCopyU bRTmp bRN ;; wAddU bRTmp bRTmp bRN ;; wAddU bRTmp bRTmp bRE ;;
      wAddU bRTmp bRTmp bRE ;; wAddU bRTmp bRTmp bRQ ;; .inc (uL bRTmp) ;; .inc (uL bRTmp) ;;
      wPolyPowU bRSteps bRTmp M.passCoeff 1 M.passDeg ;;
      wForLoopU bRI bRSteps 1 (wBMStepU M.passProg) ;;
      wConstU bRQ 0 ;; wConstU bRTmp W ;; wForLoopU bRI bRTmp 1 readB)).WF = true :=
    wForLoopU_wf _ _ 2
      (by simp [WProg.WF, wInitPacketTapeU_wf, wCopyU_wf, wAddU_wf, wPolyPowU_wf, hStepW,
        wConstU_wf, hReadW])
      ((wInitPacketTapeU_nhs.mono (by omega)).seq (((wCopyU_nhs _ _).mono (by omega)).seq
        (((wAddU_nhs _ _ _).mono (by omega)).seq (((wAddU_nhs _ _ _).mono (by omega)).seq
        (((wAddU_nhs _ _ _).mono (by omega)).seq (((wAddU_nhs _ _ _).mono (by omega)).seq
        ((hIncN _).seq ((hIncN _).seq (((wPolyPowU_nhs _ _ _ _ _).mono (by omega)).seq
        (hStepN.seq (((wConstU_nhs _ _).mono (by omega)).seq
        (((wConstU_nhs _ _).mono (by omega)).seq hReadN))))))))))))
  have hSw := wSwitchLocalU_wf bRQ W
    (f := fun q => if h : q < W then (if M.accept ⟨q, h⟩ then .skip else .fail) else .fail)
    (dflt := .fail) (fun q _ => by split_ifs <;> rfl) rfl
  dsimp only [readB] at hOuterW
  simp [bottleneckSimBody, WProg.WF, wPolyPowU_wf, wConstU_wf, hExp, hOuterW, hSw]

private theorem WRunsAny.loopDec_true {R : ℕ} {rCnt : Fin R} {body : WProg R}
    (hnw : body.writes rCnt = false) {w : List Bool} {ip K : ℕ}
    (Inv : ℕ → (Fin R → ℕ) → Prop) {regs : Fin R → ℕ}
    (hK0 : maxRegVal regs ≤ K) (hinit : Inv 0 regs)
    (hstep : ∀ i (cur : Fin R → ℕ), i < regs rCnt → maxRegVal cur ≤ K → Inv i cur →
      WRunsAny body w ip (Function.update cur rCnt (regs rCnt - 1 - i)) true ip (Inv (i + 1)) K) :
    WRunsAny (.loopDec rCnt body) w ip regs true ip (fun r' => Inv (regs rCnt) r' ∧ r' rCnt = 0) K := by
  have haux : ∀ (rem st pk : ℕ) (cur : Fin R → ℕ),
      rem ≤ regs rCnt → cur rCnt = rem → maxRegVal cur ≤ K → pk ≤ K → Inv (regs rCnt - rem) cur →
      let res := wLoopAux (body.eval w) rCnt rem ip cur st pk
      res.ok = true ∧ res.inPos = ip ∧ Inv (regs rCnt) res.regs ∧ res.regs rCnt = 0 ∧ res.peak ≤ K := by
    intro rem; induction rem with
    | zero =>
      intro st pk cur _ hrc hcurK hpk hinv
      simp only [Nat.sub_zero] at hinv
      exact ⟨rfl, rfl, hinv, hrc, max_le hpk hcurK⟩
    | succ rem ih =>
      intro st pk cur hle hrc hcurK hpk hinv
      set i := regs rCnt - (rem + 1)
      have hilt : i < regs rCnt := by omega
      have hupd_eq : Function.update cur rCnt (cur rCnt - 1) =
          Function.update cur rCnt (regs rCnt - 1 - i) := by congr 1; omega
      obtain ⟨Sb, hb⟩ := hstep i cur hilt hcurK hinv
      rw [← hupd_eq] at hb
      have hrb_ok := hb.ok_eq; have hrb_ip := hb.inPos_eq rfl
      have hrb_inv := hb.regs_prop rfl; have hrb_pk := hb.peak_le
      have hrb_rc : (body.eval w ip (Function.update cur rCnt (cur rCnt - 1))).regs rCnt = rem := by
        rw [WProg.eval_preserves_unwritten w rCnt body ip _ hnw]; simp [hrc]
      have hrb_K : maxRegVal (body.eval w ip (Function.update cur rCnt (cur rCnt - 1))).regs ≤ K :=
        le_trans ((WProg.eval_peak_bounds w body ip _).2 hrb_ok) hrb_pk
      have hpk1 : max pk (max (maxRegVal cur) (maxRegVal (Function.update cur rCnt (cur rCnt - 1)))) ≤ K :=
        max_le hpk (max_le hcurK (maxRegVal_update_le_of_le hcurK rCnt
          (le_trans (Nat.sub_le _ _) (le_trans (regs_le_maxRegVal cur rCnt) hcurK))))
      have hsub : regs rCnt - rem = i + 1 := by omega
      have hres := ih (st + (body.eval w ip (Function.update cur rCnt (cur rCnt - 1))).steps + 2)
        (max (max pk (max (maxRegVal cur) (maxRegVal (Function.update cur rCnt (cur rCnt - 1)))))
          (body.eval w ip (Function.update cur rCnt (cur rCnt - 1))).peak)
        (body.eval w ip (Function.update cur rCnt (cur rCnt - 1))).regs
        (by omega) hrb_rc hrb_K (max_le hpk1 hrb_pk) (hsub ▸ hrb_inv)
      dsimp only [wLoopAux]; simp only [hrb_ok, ↓reduceIte, hrb_ip]; exact hres
  have h0 := haux (regs rCnt) 0 (maxRegVal regs) regs le_rfl rfl hK0 hK0 (by simpa using hinit)
  exact ⟨((WProg.loopDec rCnt body).eval w ip regs).steps, h0.1, fun _ => h0.2.1,
    fun _ => ⟨h0.2.2.1, h0.2.2.2.1⟩, le_rfl, h0.2.2.2.2⟩

private theorem WRunsAny.forLoopU_true (iReg boundReg : Fin bmU) (slot : Fin 3)
    (body : WProg (bmU + 12)) (hnhs : NoHighScratch (9 + slot.val) body)
    {w : List Bool} {ip K : ℕ} {regs : Fin (bmU + 12) → ℕ}
    (UInv : ℕ → (Fin bmU → ℕ) → Prop) (hK0 : maxRegVal regs ≤ K)
    (hinit : UInv 0 (Function.update (regs ∘ uL) iReg 0))
    (hstep : ∀ i (cur : Fin (bmU + 12) → ℕ),
      i < regs (uL boundReg) → cur (uL iReg) = i → maxRegVal cur ≤ K → UInv i (cur ∘ uL) →
      WRunsAny body w ip cur true ip
        (fun nxt => UInv (i + 1) (Function.update (nxt ∘ uL) iReg (i + 1)) ∧ nxt (uL iReg) = i) K) :
    let B := regs (uL boundReg)
    WRunsAny (wForLoopU iReg boundReg slot body) w ip regs true ip
      (fun r' => UInv B (r' ∘ uL) ∧ r' (uL iReg) = B) K := by
  intro B
  let idx : Fin 12 := ⟨9 + slot.val, by omega⟩
  let cnt : Fin (bmU + 12) := sL idx
  have hB_K : B ≤ K := le_trans (regs_le_maxRegVal regs (uL boundReg)) hK0
  unfold wForLoopU
  refine WRunsAny.seq_true (WRunsAny.of_runs (wCopyRaw_runs_le (sL_ne_uL idx boundReg)
    (sL_ne_sL (by intro h; have := congrArg Fin.val h; dsimp [idx] at this; omega))
    (uL_ne_sL boundReg 1) w ip regs hK0)) fun r1 hr1 h1K => ?_
  refine WRunsAny.seq_true (WRunsAny.of_runs (wSetZero_runs_le (uL iReg) w ip r1 h1K))
    fun r2 hr2 h2K => ?_
  have hr2_cnt : r2 cnt = B := by
    rw [hr2, hr1]; simp [cnt, B,
      sL_ne_sL (by intro h; have := congrArg Fin.val h; dsimp [idx] at this; omega : idx ≠ 1)]
  have hr2_u : r2 ∘ uL = Function.update (regs ∘ uL) iReg 0 := by
    funext u; rw [hr2, hr1]; by_cases hu : u = iReg
    · subst hu; simp
    · simp [Function.update, uL_inj.ne hu, hu, cnt, uL_ne_sL]
  have hnw_cnt : (body ;; .inc (uL iReg)).writes cnt = false := by
    simp [WProg.writes, cnt, hnhs idx le_rfl, (uL_ne_sL iReg idx).symm]
  let LInv (i : ℕ) (cur : Fin (bmU + 12) → ℕ) : Prop := UInv i (cur ∘ uL) ∧ cur (uL iReg) = i
  have hL := WRunsAny.loopDec_true hnw_cnt LInv h2K ⟨hr2_u ▸ hinit, by rw [hr2]; simp⟩
    (fun i cur hilt hcurK ⟨huinv, hcuri⟩ => by
      rw [hr2_cnt] at hilt ⊢
      set c0 := Function.update cur cnt (B - 1 - i)
      have hc0K : maxRegVal c0 ≤ K := maxRegVal_update_le_of_le hcurK cnt (by omega)
      have hc0_u : c0 ∘ uL = cur ∘ uL := by funext u; simp [c0, cnt, uL_ne_sL]
      have hc0_i : c0 (uL iReg) = i := by simp [c0, cnt, uL_ne_sL, hcuri]
      refine WRunsAny.seq_true (hstep i c0 hilt hc0_i hc0K (hc0_u ▸ huinv)) fun nxt ⟨hu_nxt, hi_nxt⟩ hnxtK => ?_
      refine (WRunsAny.of_runs (wInc_runs_le (uL iReg) w ip nxt hnxtK (by rw [hi_nxt]; omega))).mono
        (fun nxt' hnxt' => ?_) le_rfl
      rw [hnxt']
      have hcomp' : Function.update nxt (uL iReg) (nxt (uL iReg) + 1) ∘ uL =
          Function.update (nxt ∘ uL) iReg (i + 1) := by
        funext u; by_cases hu : u = iReg
        · subst hu; simp [hi_nxt]
        · simp [Function.update, uL_inj.ne hu, hu]
      exact ⟨hcomp' ▸ hu_nxt, by simp [hi_nxt]⟩)
  exact hL.mono (fun r' h => by rw [hr2_cnt] at h; exact h.1) le_rfl

private theorem wDivMod2U_runs (q r s : Fin bmU) (hqr : q ≠ r)
    (w : List Bool) (ip K : ℕ) (regs : Fin (bmU + 12) → ℕ) (hK : maxRegVal regs ≤ K) (_h1K : 1 ≤ K) :
    let v := regs (uL s)
    WRunsAny (wDivMod2U q r s) w ip regs true ip
      (fun r' => r' (uL q) = v / 2 ∧ r' (uL r) = v % 2 ∧
        ∀ u : Fin bmU, u ≠ q → u ≠ r → r' (uL u) = regs (uL u)) K := by
  intro v; unfold wDivMod2U
  refine WRunsAny.seq_true (WRunsAny.of_runs (wCopyRaw_runs_le (sL_ne_uL 0 s)
    (sL_ne_sL (by decide)) (uL_ne_sL s 1) w ip regs hK)) fun r1 hr1 h1K' => ?_
  refine WRunsAny.seq_true (WRunsAny.of_runs (wSetZero_runs_le (uL q) w ip r1 h1K'))
    fun r2 hr2 h2K => ?_
  refine WRunsAny.seq_true (WRunsAny.of_runs (wSetZero_runs_le (uL r) w ip r2 h2K))
    fun r3 hr3 h3K => ?_
  have hr3_0 : r3 (sL 0) = v := by
    rw [hr3, hr2, hr1]; simp [v, sL_ne_uL, sL_ne_sL (by decide : (0 : Fin 12) ≠ 1)]
  let Inv (i : ℕ) (cur : Fin (bmU + 12) → ℕ) : Prop :=
    2 * cur (uL q) + cur (uL r) = i ∧ cur (uL r) < 2 ∧
    ∀ u : Fin bmU, u ≠ q → u ≠ r → cur (uL u) = regs (uL u)
  have hnw : (WProg.ifDec (uL r) (.inc (uL r)) (.inc (uL q))).writes (sL 0) = false := by
    simp [WProg.writes, sL_ne_uL]
  have hinit : Inv 0 r3 := by
    refine ⟨by rw [hr3, hr2]; simp [uL_inj.ne hqr], by rw [hr3]; simp, fun u hq hr' => ?_⟩
    rw [hr3, hr2, hr1]; simp [uL_inj.ne hq, uL_inj.ne hr', uL_ne_sL]
  have hL := WRunsAny.loopDec_true hnw Inv h3K hinit fun i cur hilt hcurK ⟨hsum, hlt2, hpres⟩ => by
    rw [hr3_0] at hilt
    set c0 := Function.update cur (sL 0) (r3 (sL 0) - 1 - i)
    have hc0K : maxRegVal c0 ≤ K := maxRegVal_update_le_of_le hcurK (sL 0)
      (by rw [hr3_0]; have := le_trans (regs_le_maxRegVal regs (uL s)) hK; omega)
    have hc0q : c0 (uL q) = cur (uL q) := by simp [c0, uL_ne_sL]
    have hc0r : c0 (uL r) = cur (uL r) := by simp [c0, uL_ne_sL]
    have hc0u : ∀ u, u ≠ q → u ≠ r → c0 (uL u) = regs (uL u) := fun u hq hr' => by
      simp [c0, uL_ne_sL, hpres u hq hr']
    have hvK : v ≤ K := le_trans (regs_le_maxRegVal regs (uL s)) hK
    refine WRunsAny.of_runs (wIfDec_runs_le (uL r) (.inc (uL r)) (.inc (uL q)) w ip c0
      (S_Z := 1) (S_P := 1) hc0K (fun hr0 => ?_) (fun hrnz => ?_))
    · exact (wInc_runs_le (uL r) w ip c0 hc0K (by omega)).mono (fun nxt hnxt => by
        rw [hnxt]; refine ⟨?_, ?_, fun u hq hr' => ?_⟩
        · simp [uL_inj.ne hqr, hc0q, hr0]; omega
        · simp [hr0]
        · simp [uL_inj.ne hr', hc0u u hq hr']) le_rfl le_rfl
    · have hr1_val : c0 (uL r) = 1 := by omega
      set c1 := Function.update c0 (uL r) (c0 (uL r) - 1)
      have hc1K : maxRegVal c1 ≤ K := maxRegVal_update_le_of_le hc0K (uL r) (by omega)
      exact (wInc_runs_le (uL q) w ip c1 hc1K (by simp [c1, uL_inj.ne hqr, hc0q]; omega)).mono
        (fun nxt hnxt => by
          rw [hnxt]; refine ⟨?_, ?_, fun u hq hr' => ?_⟩
          · simp [c1, uL_inj.ne hqr, (uL_inj.ne hqr).symm, hc0q, hr1_val]; omega
          · simp [c1, (uL_inj.ne hqr).symm, hr1_val]
          · simp [c1, uL_inj.ne hq, uL_inj.ne hr', hc0u u hq hr']) le_rfl le_rfl
  exact hL.mono (fun r' ⟨⟨hsum, hlt2, hpres⟩, _⟩ => by
    rw [hr3_0] at hsum; exact ⟨by omega, by omega, hpres⟩) le_rfl

private theorem wDivMod3U_runs (q r s : Fin bmU) (hqr : q ≠ r)
    (w : List Bool) (ip K : ℕ) (regs : Fin (bmU + 12) → ℕ) (hK : maxRegVal regs ≤ K) (h2K : 2 ≤ K) :
    let v := regs (uL s)
    WRunsAny (wDivMod3U q r s) w ip regs true ip
      (fun r' => r' (uL q) = v / 3 ∧ r' (uL r) = v % 3 ∧
        ∀ u : Fin bmU, u ≠ q → u ≠ r → r' (uL u) = regs (uL u)) K := by
  intro v; unfold wDivMod3U
  refine WRunsAny.seq_true (WRunsAny.of_runs (wCopyRaw_runs_le (sL_ne_uL 0 s)
    (sL_ne_sL (by decide)) (uL_ne_sL s 1) w ip regs hK)) fun r1 hr1 h1K' => ?_
  refine WRunsAny.seq_true (WRunsAny.of_runs (wSetZero_runs_le (uL q) w ip r1 h1K'))
    fun r2 hr2 h2K' => ?_
  refine WRunsAny.seq_true (WRunsAny.of_runs (wSetZero_runs_le (uL r) w ip r2 h2K'))
    fun r3 hr3 h3K => ?_
  have hr3_0 : r3 (sL 0) = v := by
    rw [hr3, hr2, hr1]; simp [v, sL_ne_uL, sL_ne_sL (by decide : (0 : Fin 12) ≠ 1)]
  let Inv (i : ℕ) (cur : Fin (bmU + 12) → ℕ) : Prop :=
    3 * cur (uL q) + cur (uL r) = i ∧ cur (uL r) < 3 ∧
    ∀ u : Fin bmU, u ≠ q → u ≠ r → cur (uL u) = regs (uL u)
  let body : WProg (bmU + 12) :=
    .ifDec (uL r) (.inc (uL r))
      (.ifDec (uL r) (.inc (uL r) ;; .inc (uL r)) (.inc (uL q)))
  have hnw : body.writes (sL 0) = false := by simp [body, WProg.writes, sL_ne_uL]
  have hinit : Inv 0 r3 := by
    refine ⟨by rw [hr3, hr2]; simp [uL_inj.ne hqr], by rw [hr3]; simp, fun u hq hr' => ?_⟩
    rw [hr3, hr2, hr1]; simp [uL_inj.ne hq, uL_inj.ne hr', uL_ne_sL]
  have hL := WRunsAny.loopDec_true hnw Inv h3K hinit fun i cur hilt hcurK ⟨hsum, hlt3, hpres⟩ => by
    rw [hr3_0] at hilt
    set c0 := Function.update cur (sL 0) (r3 (sL 0) - 1 - i)
    have hc0K : maxRegVal c0 ≤ K := maxRegVal_update_le_of_le hcurK (sL 0)
      (by rw [hr3_0]; have := le_trans (regs_le_maxRegVal regs (uL s)) hK; omega)
    have hc0q : c0 (uL q) = cur (uL q) := by simp [c0, uL_ne_sL]
    have hc0r : c0 (uL r) = cur (uL r) := by simp [c0, uL_ne_sL]
    have hc0u : ∀ u, u ≠ q → u ≠ r → c0 (uL u) = regs (uL u) := fun u hq hr' => by
      simp [c0, uL_ne_sL, hpres u hq hr']
    have hvK : v ≤ K := le_trans (regs_le_maxRegVal regs (uL s)) hK
    refine WRunsAny.of_runs (wIfDec_runs_le (uL r) _ _ w ip c0 (S_Z := 1) (S_P := 4) hc0K
      (fun hr0 => ?_) (fun hrnz => ?_))
    · exact (wInc_runs_le (uL r) w ip c0 hc0K (by omega)).mono (fun nxt hnxt => by
        rw [hnxt]; refine ⟨?_, ?_, fun u hq hr' => ?_⟩
        · simp [uL_inj.ne hqr, hc0q, hr0]; omega
        · simp [hr0]
        · simp [uL_inj.ne hr', hc0u u hq hr']) le_rfl le_rfl
    · set c1 := Function.update c0 (uL r) (c0 (uL r) - 1)
      have hc1K : maxRegVal c1 ≤ K := maxRegVal_update_le_of_le hc0K (uL r) (by omega)
      refine (wIfDec_runs_le (uL r) (.inc (uL r) ;; .inc (uL r)) (.inc (uL q)) w ip c1
        (S_Z := 2) (S_P := 1) hc1K (fun hr1z => ?_) (fun hr1nz => ?_)).mono (fun _ h => h) (by omega) le_rfl
      · have hrv : c0 (uL r) = 1 := by simp [c1] at hr1z; omega
        have s1 := wInc_runs_le (uL r) w ip c1 hc1K (by omega)
        refine WRuns.seq_sub s1 (by omega) fun c2 hc2 h2K => ?_
        exact (wInc_runs_le (uL r) w ip c2 h2K (by rw [hc2]; simp [hr1z]; omega)).mono
          (fun nxt hnxt => by
            rw [hnxt, hc2]; refine ⟨?_, ?_, fun u hq hr' => ?_⟩
            · simp [c1, uL_inj.ne hqr, hc0q, hr1z, hrv]; omega
            · simp [hr1z]
            · simp [c1, uL_inj.ne hr', hc0u u hq hr']) (by omega) le_rfl
      · have hrv : c0 (uL r) = 2 := by simp [c1] at hr1nz; omega
        set c2 := Function.update c1 (uL r) (c1 (uL r) - 1)
        have hc2K : maxRegVal c2 ≤ K := maxRegVal_update_le_of_le hc1K (uL r) (by simp [c1]; omega)
        exact (wInc_runs_le (uL q) w ip c2 hc2K
          (by simp [c2, c1, uL_inj.ne hqr, hc0q]; omega)).mono (fun nxt hnxt => by
          rw [hnxt]; refine ⟨?_, ?_, fun u hq hr' => ?_⟩
          · simp [c2, c1, uL_inj.ne hqr, (uL_inj.ne hqr).symm, hc0q, hrv]; omega
          · simp [c2, c1, (uL_inj.ne hqr).symm, hrv]
          · simp [c2, c1, uL_inj.ne hq, uL_inj.ne hr', hc0u u hq hr']) le_rfl le_rfl
  exact hL.mono (fun r' ⟨⟨hsum, hlt3, hpres⟩, _⟩ => by
    rw [hr3_0] at hsum; exact ⟨by omega, by omega, hpres⟩) le_rfl

private theorem wMulLocalU_runs (dst a b : Fin bmU) (w : List Bool) (ip K : ℕ)
    (regs : Fin (bmU + 12) → ℕ) (hK : maxRegVal regs ≤ K)
    (hprod : regs (uL a) * regs (uL b) ≤ K) :
    WRunsAny (wMulLocalU dst a b) w ip regs true ip
      (UserUpd regs dst (regs (uL a) * regs (uL b))) K := by
  set va := regs (uL a); set vb := regs (uL b)
  unfold wMulLocalU
  refine WRunsAny.seq_true (WRunsAny.of_runs (wCopyRaw_runs_le (sL_ne_uL 0 a)
    (sL_ne_sL (by decide)) (uL_ne_sL a 1) w ip regs hK)) fun r1 hr1 h1K => ?_
  refine WRunsAny.seq_true (WRunsAny.of_runs (wCopyRaw_runs_le (sL_ne_uL 2 b)
    (sL_ne_sL (by decide)) (uL_ne_sL b 1) w ip r1 h1K)) fun r2 hr2 h2K => ?_
  refine WRunsAny.seq_true (WRunsAny.of_runs (wSetZero_runs_le (uL dst) w ip r2 h2K))
    fun r3 hr3 h3K => ?_
  have hr3_0 : r3 (sL 0) = va := by
    rw [hr3, hr2, hr1]; simp [va, sL_ne_uL, sL_ne_sL (by decide : (0 : Fin 12) ≠ 1),
      sL_ne_sL (by decide : (0 : Fin 12) ≠ 2)]
  have hr3_2 : r3 (sL 2) = vb := by
    rw [hr3, hr2, hr1]; simp [vb, sL_ne_uL, sL_ne_sL (by decide : (2 : Fin 12) ≠ 1)]
  let Inv (i : ℕ) (cur : Fin (bmU + 12) → ℕ) : Prop :=
    cur (sL 2) = vb ∧ UserUpd regs dst (i * vb) cur
  have hnw : (wAddToRaw (uL dst) (sL 2) (sL 1)).writes (sL 0) = false :=
    wAddToRaw_writes_ne' (sL_ne_uL 0 dst) (sL_ne_sL (by decide)) (sL_ne_sL (by decide))
  have hinit : Inv 0 r3 := ⟨hr3_2, fun u => by
    rw [hr3, hr2, hr1]; by_cases hu : u = dst
    · subst hu; simp
    · simp [Function.update, uL_inj.ne hu, hu, uL_ne_sL]⟩
  have hL := WRunsAny.loopDec_true hnw Inv h3K hinit fun i cur hilt hcurK ⟨hc2, hcu⟩ => by
    rw [hr3_0] at hilt
    set c0 := Function.update cur (sL 0) (r3 (sL 0) - 1 - i)
    have hc0K : maxRegVal c0 ≤ K := maxRegVal_update_le_of_le hcurK (sL 0)
      (by rw [hr3_0]; have := le_trans (regs_le_maxRegVal regs (uL a)) hK; omega)
    have hc0_dst : c0 (uL dst) = i * vb := by simp [c0, uL_ne_sL, UserUpd_self hcu]
    have hc0_2 : c0 (sL 2) = vb := by simp [c0, hc2, sL_ne_sL (by decide : (2 : Fin 12) ≠ 0)]
    have hsum_le : c0 (uL dst) + c0 (sL 2) ≤ K := by
      rw [hc0_dst, hc0_2]
      calc i * vb + vb = (i + 1) * vb := by ring
        _ ≤ va * vb := Nat.mul_le_mul_right vb hilt
        _ ≤ K := hprod
    refine (WRunsAny.of_runs (wAddToRaw_runs (uL_ne_sL dst 2) (uL_ne_sL dst 1)
      (sL_ne_sL (by decide)) w ip c0)).mono (fun nxt hnxt => ?_) (max_le hc0K hsum_le)
    rw [hnxt]
    refine ⟨by simp [hc0_2, sL_ne_uL, sL_ne_sL (by decide : (2 : Fin 12) ≠ 1)], fun u => ?_⟩
    by_cases hu : u = dst
    · subst hu; simp [hc0_dst, hc0_2]; ring
    · simp [Function.update, uL_inj.ne hu, hu, c0, uL_ne_sL, UserUpd_ne hcu hu]
  exact hL.mono (fun r' ⟨⟨_, hru⟩, _⟩ => by rw [hr3_0] at hru; exact hru) le_rfl

private theorem wSwitchLocalU_runs (a : Fin bmU) (n : ℕ) (f : ℕ → WProg (bmU + 12))
    (dflt : WProg (bmU + 12)) (w : List Bool) (ip K : ℕ) (regs : Fin (bmU + 12) → ℕ)
    {ok' : Bool} {ip' : ℕ} {P : (Fin (bmU + 12) → ℕ) → Prop}
    (hK : maxRegVal regs ≤ K)
    (hbr : ∀ r1, UserPreserved regs r1 → maxRegVal r1 ≤ K →
      WRunsAny (if regs (uL a) < n then f (regs (uL a)) else dflt) w ip r1 ok' ip' P K) :
    WRunsAny (wSwitchLocalU a n f dflt) w ip regs ok' ip' P K := by
  refine WRunsAny.seq_true (WRunsAny.of_runs (wCopyRaw_runs_le (sL_ne_uL 7 a)
    (sL_ne_sL (by decide)) (uL_ne_sL a 1) w ip regs hK)) fun r1 hr1 h1K => ?_
  have hdec : ∀ (m idx : ℕ) (r : Fin (bmU + 12) → ℕ),
      idx + m = n → r (sL 7) + idx = regs (uL a) → UserPreserved regs r → maxRegVal r ≤ K →
      WRunsAny (wSwitchLocalDec f dflt idx m) w ip r ok' ip' P K := by
    intro m; induction m with
    | zero =>
      intro idx r hsum heq hru hrK
      have hge : ¬ (regs (uL a) < n) := by omega
      have hb := hbr r hru hrK; simp only [hge, ↓reduceIte] at hb; exact hb
    | succ m ih =>
      intro idx r hsum heq hru hrK
      dsimp only [wSwitchLocalDec]
      by_cases hz : r (sL 7) = 0
      · have hval : regs (uL a) = idx := by omega
        have hlt : regs (uL a) < n := by omega
        have hb := hbr r hru hrK
        simp only [hlt, ↓reduceIte] at hb
        rw [hval] at hb
        obtain ⟨S, hS⟩ := hb
        refine ⟨S + 2, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [WProg.eval]; simp [hz, hS.ok_eq]
        · intro hok; dsimp only [WProg.eval]; simp [hz]; exact hS.inPos_eq hok
        · intro hok; dsimp only [WProg.eval]; simp [hz]; exact hS.regs_prop hok
        · dsimp only [WProg.eval]; simp [hz]; exact hS.steps_le
        · dsimp only [WProg.eval]; simp only [hz, ↓reduceIte]; exact max_le hrK hS.peak_le
      · set r' := Function.update r (sL 7) (r (sL 7) - 1)
        have hr'K : maxRegVal r' ≤ K := maxRegVal_update_le_of_le hrK (sL 7)
          (le_trans (Nat.sub_le _ _) (le_trans (regs_le_maxRegVal r (sL 7)) hrK))
        obtain ⟨S, hS⟩ := ih (idx + 1) r' (by omega) (by simp [r']; omega)
          (fun u => by simp [r', uL_ne_sL, hru u]) hr'K
        refine ⟨S + 2, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [WProg.eval]; simp [hz, r', hS.ok_eq]
        · intro hok; dsimp only [WProg.eval]; simp [hz, r']; exact hS.inPos_eq hok
        · intro hok; dsimp only [WProg.eval]; simp [hz, r']; exact hS.regs_prop hok
        · dsimp only [WProg.eval]; simp [hz, r']; exact hS.steps_le
        · dsimp only [WProg.eval]; simp only [hz, ↓reduceIte]; exact max_le hrK hS.peak_le
  exact hdec n 0 r1 (Nat.zero_add n)
    (by rw [hr1]; simp [sL_ne_sL (by decide : (7 : Fin 12) ≠ 1)])
    (fun u => by rw [hr1]; simp [uL_ne_sL]) h1K

private theorem wPushSym3U_runs (tapeReg symReg : Fin bmU) (hneT : tapeReg ≠ bRAux)
    (hneS : symReg ≠ bRAux) (hneTS : tapeReg ≠ symReg)
    (w : List Bool) (ip K : ℕ) (regs : Fin (bmU + 12) → ℕ) (hK : maxRegVal regs ≤ K)
    (hfit : 3 * regs (uL tapeReg) + regs (uL symReg) ≤ K) :
    WRunsAny (wPushSym3U tapeReg symReg) w ip regs true ip
      (fun r' => r' (uL tapeReg) = regs (uL symReg) + 3 * regs (uL tapeReg) ∧
        ∀ u : Fin bmU, u ≠ tapeReg → u ≠ bRAux → r' (uL u) = regs (uL u)) K := by
  set vt := regs (uL tapeReg); set vs := regs (uL symReg)
  unfold wPushSym3U
  refine WRunsAny.seq_true ((WRunsAny.of_runs (wCopyU_runs bRAux tapeReg w ip regs)).mono
    (fun _ h => h) hK) fun r1 hr1 h1K => ?_
  have hr1t : r1 (uL tapeReg) = vt := UserUpd_ne hr1 hneT
  have hr1a : r1 (uL bRAux) = vt := UserUpd_self hr1
  refine WRunsAny.seq_true ((WRunsAny.of_runs (wAddU_runs tapeReg tapeReg bRAux w ip r1)).mono
    (fun _ h => h) (max_le h1K (by rw [hr1t, hr1a]; omega))) fun r2 hr2 h2K => ?_
  have hr2t : r2 (uL tapeReg) = vt + vt := by rw [UserUpd_self hr2, hr1t, hr1a]
  have hr2a : r2 (uL bRAux) = vt := (UserUpd_ne hr2 hneT.symm).trans hr1a
  refine WRunsAny.seq_true ((WRunsAny.of_runs (wAddU_runs tapeReg tapeReg bRAux w ip r2)).mono
    (fun _ h => h) (max_le h2K (by rw [hr2t, hr2a]; omega))) fun r3 hr3 h3K => ?_
  have hr3t : r3 (uL tapeReg) = vt + vt + vt := by rw [UserUpd_self hr3, hr2t, hr2a]
  have hr3s : r3 (uL symReg) = vs :=
    (UserUpd_ne hr3 hneTS.symm).trans ((UserUpd_ne hr2 hneTS.symm).trans (UserUpd_ne hr1 hneS))
  refine (WRunsAny.of_runs (wAddU_runs tapeReg tapeReg symReg w ip r3)).mono
    (fun r4 hr4 => ?_) (max_le h3K (by rw [hr3t, hr3s]; omega))
  refine ⟨by rw [UserUpd_self hr4, hr3t, hr3s]; omega, fun u huT huA => ?_⟩
  exact (UserUpd_ne hr4 huT).trans ((UserUpd_ne hr3 huT).trans
    ((UserUpd_ne hr2 huT).trans (UserUpd_ne hr1 huA)))

private theorem wPushConst3U_runs (tapeReg : Fin bmU) (c : ℕ) (hneT : tapeReg ≠ bRAux)
    (w : List Bool) (ip K : ℕ) (regs : Fin (bmU + 12) → ℕ) (hK : maxRegVal regs ≤ K)
    (hfit : 3 * regs (uL tapeReg) + c ≤ K) :
    WRunsAny (wPushConst3U tapeReg c) w ip regs true ip
      (fun r' => r' (uL tapeReg) = c + 3 * regs (uL tapeReg) ∧
        ∀ u : Fin bmU, u ≠ tapeReg → u ≠ bRAux → r' (uL u) = regs (uL u)) K := by
  set vt := regs (uL tapeReg)
  unfold wPushConst3U
  refine WRunsAny.seq_true ((WRunsAny.of_runs (wCopyU_runs bRAux tapeReg w ip regs)).mono
    (fun _ h => h) hK) fun r1 hr1 h1K => ?_
  have hr1t : r1 (uL tapeReg) = vt := UserUpd_ne hr1 hneT
  have hr1a : r1 (uL bRAux) = vt := UserUpd_self hr1
  refine WRunsAny.seq_true ((WRunsAny.of_runs (wAddU_runs tapeReg tapeReg bRAux w ip r1)).mono
    (fun _ h => h) (max_le h1K (by rw [hr1t, hr1a]; omega))) fun r2 hr2 h2K => ?_
  have hr2t : r2 (uL tapeReg) = vt + vt := by rw [UserUpd_self hr2, hr1t, hr1a]
  have hr2a : r2 (uL bRAux) = vt := (UserUpd_ne hr2 hneT.symm).trans hr1a
  refine WRunsAny.seq_true ((WRunsAny.of_runs (wAddU_runs tapeReg tapeReg bRAux w ip r2)).mono
    (fun _ h => h) (max_le h2K (by rw [hr2t, hr2a]; omega))) fun r3 hr3 h3K => ?_
  have hr3t : r3 (uL tapeReg) = vt + vt + vt := by rw [UserUpd_self hr3, hr2t, hr2a]
  refine WRunsAny.seq_true ((WRunsAny.of_runs (wConstU_runs bRAux c w ip r3)).mono
    (fun _ h => h) (max_le h3K (by omega))) fun r4 hr4 h4K => ?_
  have hr4t : r4 (uL tapeReg) = vt + vt + vt := (UserUpd_ne hr4 hneT).trans hr3t
  have hr4a : r4 (uL bRAux) = c := UserUpd_self hr4
  refine (WRunsAny.of_runs (wAddU_runs tapeReg tapeReg bRAux w ip r4)).mono
    (fun r5 hr5 => ?_) (max_le h4K (by rw [hr4t, hr4a]; omega))
  refine ⟨by rw [UserUpd_self hr5, hr4t, hr4a]; omega, fun u huT huA => ?_⟩
  exact (UserUpd_ne hr5 huT).trans ((UserUpd_ne hr4 huA).trans
    ((UserUpd_ne hr3 huT).trans ((UserUpd_ne hr2 huT).trans (UserUpd_ne hr1 huA))))

private theorem wPolyPowU_runs (dst baseReg : Fin bmU) (coeff offset : ℕ)
    (hneD : dst ≠ bRAux) (hneB : baseReg ≠ bRAux) (hneDB : dst ≠ baseReg)
    (d : ℕ) (w : List Bool) (ip K : ℕ) (regs : Fin (bmU + 12) → ℕ)
    (hK : maxRegVal regs ≤ K)
    (hfit : ∀ j ≤ d, coeff * (regs (uL baseReg) + offset) ^ j ≤ K)
    (hbo : regs (uL baseReg) + offset ≤ K) :
    WRunsAny (wPolyPowU dst baseReg coeff offset d) w ip regs true ip
      (fun r' => r' (uL dst) = coeff * (regs (uL baseReg) + offset) ^ d ∧
        ∀ u : Fin bmU, u ≠ dst → u ≠ bRAux → r' (uL u) = regs (uL u)) K := by
  induction d with
  | zero =>
    exact (WRunsAny.of_runs (wConstU_runs dst coeff w ip regs)).mono
      (fun r' hr' => ⟨by rw [pow_zero, mul_one]; exact UserUpd_self hr', fun u huD _ => UserUpd_ne hr' huD⟩)
      (max_le hK (by simpa using hfit 0 le_rfl))
  | succ d ih =>
    set vb := regs (uL baseReg)
    dsimp only [wPolyPowU]
    refine WRunsAny.seq_true
      (ih (fun j hj => hfit j (Nat.le_succ_of_le hj))) fun r1 ⟨hr1d, hr1u⟩ h1K => ?_
    have hr1b : r1 (uL baseReg) = vb := hr1u baseReg hneDB.symm hneB
    refine WRunsAny.seq_true ((WRunsAny.of_runs (wConstU_runs bRAux offset w ip r1)).mono
      (fun _ h => h) (max_le h1K (by omega))) fun r2 hr2 h2K => ?_
    have hr2a : r2 (uL bRAux) = offset := UserUpd_self hr2
    have hr2b : r2 (uL baseReg) = vb := (UserUpd_ne hr2 hneB).trans hr1b
    have hr2d : r2 (uL dst) = coeff * (vb + offset) ^ d := (UserUpd_ne hr2 hneD).trans hr1d
    refine WRunsAny.seq_true ((WRunsAny.of_runs (wAddU_runs bRAux bRAux baseReg w ip r2)).mono
      (fun _ h => h) (max_le h2K (by rw [hr2a, hr2b]; omega))) fun r3 hr3 h3K => ?_
    have hr3a : r3 (uL bRAux) = offset + vb := by rw [UserUpd_self hr3, hr2a, hr2b]
    have hr3d : r3 (uL dst) = coeff * (vb + offset) ^ d := (UserUpd_ne hr3 hneD).trans hr2d
    have hprod : r3 (uL dst) * r3 (uL bRAux) ≤ K := by
      rw [hr3d, hr3a, Nat.add_comm offset vb, Nat.mul_assoc, ← pow_succ]
      exact hfit (d + 1) le_rfl
    refine (wMulLocalU_runs dst dst bRAux w ip K r3 h3K hprod).mono (fun r4 hr4 => ?_) le_rfl
    refine ⟨by rw [UserUpd_self hr4, hr3d, hr3a, Nat.add_comm offset vb, Nat.mul_assoc, ← pow_succ],
      fun u huD huA => (UserUpd_ne hr4 huD).trans ((UserUpd_ne hr3 huA).trans
        ((UserUpd_ne hr2 huA).trans (hr1u u huD huA)))⟩

private theorem encBitsBE_wordToNatBE (x : Word) : encBitsBE x.length (wordToNatBE x) = x := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
    simp only [List.length_cons, encBitsBE, wordToNatBE]
    have hlt := wordToNatBE_lt xs
    have hpos : 0 < 2 ^ xs.length := Nat.two_pow_pos xs.length
    have hdiv : ((if b then 1 else 0) * 2 ^ xs.length + wordToNatBE xs) / 2 ^ xs.length =
        if b then 1 else 0 := by
      rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, Nat.add_zero]
    have hmod : ((if b then 1 else 0) * 2 ^ xs.length + wordToNatBE xs) % 2 ^ xs.length =
        wordToNatBE xs := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [hdiv, hmod, ih]
    cases b <;> rfl

private theorem encBitsBE_mod_two_pow (b v : ℕ) : encBitsBE b (v % 2 ^ b) = encBitsBE b v := by
  induction b generalizing v with
  | zero => rfl
  | succ b ih =>
    simp only [encBitsBE]
    have hmod : (v % 2 ^ (b + 1)) % 2 ^ b = v % 2 ^ b := by
      rw [pow_succ', Nat.mod_mul_left_mod]
    have hdiv : (v % 2 ^ (b + 1)) / 2 ^ b % 2 = (v / 2 ^ b) % 2 := by
      have h1 : v = 2 ^ (b + 1) * (v / 2 ^ (b + 1)) + v % 2 ^ (b + 1) :=
        (Nat.div_add_mod v (2 ^ (b + 1))).symm
      have h2 : v / 2 ^ b = 2 * (v / 2 ^ (b + 1)) + (v % 2 ^ (b + 1)) / 2 ^ b := by
        conv_lhs => rw [h1, pow_succ, Nat.mul_assoc]
        rw [Nat.mul_add_div (Nat.two_pow_pos b), ← pow_succ]
      rw [h2, Nat.mul_add_mod]
    rw [hdiv, hmod, ih]

private theorem wPushConst3Loop_runs (lenReg : Fin bmU) (c : ℕ) (hc : c = 2)
    (_hneL : lenReg ≠ bRI) (_hneLR : lenReg ≠ bRRight) (_hneLA : lenReg ≠ bRAux)
    (w : List Bool) (ip K : ℕ) (regs : Fin (bmU + 12) → ℕ)
    (rest : List PNP.BinaryMachine.Symbol)
    (hK : maxRegVal regs ≤ K) (hright : regs (uL bRRight) = bmTapeCode rest)
    (hfit : 3 ^ (regs (uL lenReg) + rest.length) ≤ K) :
    let m := regs (uL lenReg)
    WRunsAny (wForLoopU bRI lenReg 0 (wPushConst3U bRRight c)) w ip regs true ip
      (fun r' => r' (uL bRRight) = bmTapeCode (List.replicate m (some true) ++ rest) ∧
        ∀ u : Fin bmU, u ≠ bRRight → u ≠ bRI → u ≠ bRAux → r' (uL u) = regs (uL u)) K := by
  intro m; subst hc
  let UInv (i : ℕ) (u : Fin bmU → ℕ) : Prop :=
    u bRRight = bmTapeCode (List.replicate i (some true) ++ rest) ∧
    ∀ j : Fin bmU, j ≠ bRRight → j ≠ bRI → j ≠ bRAux → u j = regs (uL j)
  have hL := WRunsAny.forLoopU_true bRI lenReg 0 (wPushConst3U bRRight 2)
    ((wPushConst3U_nhs _ _).mono (by omega)) UInv hK
    ⟨by simp [Function.update, (by decide : bRRight ≠ bRI), hright],
     fun j _ hji _ => by simp [Function.update, hji]⟩
    (fun i cur hilt hiEq hcurK ⟨hcr, hcp⟩ => by
      have hfit1 : 3 * cur (uL bRRight) + 2 ≤ K := by
        rw [show cur (uL bRRight) = bmTapeCode (List.replicate i (some true) ++ rest) from hcr]
        have hlt := bmTapeCode_lt (List.replicate i (some true) ++ rest)
        have hlen : (List.replicate i (some true) ++ rest).length = i + rest.length := by simp
        rw [hlen] at hlt
        have hpow : 3 ^ (i + 1 + rest.length) ≤ K :=
          le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hfit
        rw [show i + 1 + rest.length = (i + rest.length) + 1 by omega, pow_succ'] at hpow
        omega
      refine (wPushConst3U_runs bRRight 2 (by decide) w ip K cur hcurK hfit1).mono
        (fun nxt ⟨hnr, hnp⟩ => ?_) le_rfl
      refine ⟨⟨?_, fun j hjR hjI hjA => ?_⟩, (hnp bRI (by decide) (by decide)).trans hiEq⟩
      · simp only [Function.update, (by decide : bRRight ≠ bRI), ↓reduceDIte, Function.comp_apply,
          hnr, show cur (uL bRRight) = bmTapeCode (List.replicate i (some true) ++ rest) from hcr,
          List.replicate_succ, List.cons_append, bmTapeCode, bmSymCode]
      · simp only [Function.update, hjI, ↓reduceDIte, Function.comp_apply]
        rw [hnp j hjR hjA]; exact hcp j hjR hjI hjA)
  exact hL.mono (fun r' ⟨⟨h1, h2⟩, _⟩ => ⟨h1, h2⟩) le_rfl

private theorem wPushBitsLoop_runs (srcReg lenReg : Fin bmU)
    (hneLT : lenReg ≠ bRTmp) (_hneLI : lenReg ≠ bRI)
    (w : List Bool) (ip K : ℕ) (regs : Fin (bmU + 12) → ℕ)
    (rest : List PNP.BinaryMachine.Symbol)
    (hK : maxRegVal regs ≤ K) (hright : regs (uL bRRight) = bmTapeCode rest)
    (hfit : 3 ^ (regs (uL lenReg) + rest.length) ≤ K) (hK2 : 2 ≤ K) :
    let b := regs (uL lenReg); let v := regs (uL srcReg)
    WRunsAny (wCopyU bRTmp srcReg ;;
      wForLoopU bRI lenReg 0
        (wDivMod2U bRTmp bRBit bRTmp ;; .inc (uL bRBit) ;; wPushSym3U bRRight bRBit))
      w ip regs true ip
      (fun r' => r' (uL bRRight) = bmTapeCode ((encBitsBE b v).map some ++ rest) ∧
        ∀ u : Fin bmU, u ≠ bRRight → u ≠ bRTmp → u ≠ bRBit → u ≠ bRI → u ≠ bRAux →
          r' (uL u) = regs (uL u)) K := by
  intro b v
  refine WRunsAny.seq_true ((WRunsAny.of_runs (wCopyU_runs bRTmp srcReg w ip regs)).mono
    (fun _ h => h) hK) fun r1 hr1 h1K => ?_
  have hr1_len : r1 (uL lenReg) = b := UserUpd_ne hr1 hneLT
  have hr1_tmp : r1 (uL bRTmp) = v := UserUpd_self hr1
  have hr1_r : r1 (uL bRRight) = bmTapeCode rest :=
    (UserUpd_ne hr1 (by decide)).trans hright
  let body : WProg (bmU + 12) :=
    wDivMod2U bRTmp bRBit bRTmp ;; .inc (uL bRBit) ;; wPushSym3U bRRight bRBit
  have hInc9 : NoHighScratch 9 (.inc (uL bRBit)) := fun _ _ => by simp [WProg.writes]
  have hb_nhs : NoHighScratch 9 body :=
    ((wDivMod2U_nhs _ _ _).mono (by omega)).seq (hInc9.seq ((wPushSym3U_nhs _ _).mono (by omega)))
  let UInv (i : ℕ) (u : Fin bmU → ℕ) : Prop :=
    u bRTmp = v / 2 ^ i ∧
    u bRRight = bmTapeCode ((encBitsBE i v).map some ++ rest) ∧
    ∀ j : Fin bmU, j ≠ bRRight → j ≠ bRTmp → j ≠ bRBit → j ≠ bRI → j ≠ bRAux → u j = regs (uL j)
  have hL := WRunsAny.forLoopU_true bRI lenReg 0 body hb_nhs UInv h1K
    ⟨by simp [Function.update, (by decide : bRTmp ≠ bRI), hr1_tmp],
     by simp [Function.update, (by decide : bRRight ≠ bRI), encBitsBE, hr1_r],
     fun j hjR hjT hjB hjI hjA => by
       simp only [Function.update, hjI, ↓reduceDIte, Function.comp_apply]
       exact UserUpd_ne hr1 hjT⟩
    (fun i cur hilt hiEq hcurK ⟨hct, hcr, hcp⟩ => by
      rw [hr1_len] at hilt
      dsimp only [Function.comp_apply] at hct hcr
      refine WRunsAny.seq_true
        (wDivMod2U_runs bRTmp bRBit bRTmp (by decide) w ip K cur hcurK (by omega))
        fun c1 ⟨hc1t, hc1b, hc1p⟩ h1K' => ?_
      have hc1_bit : c1 (uL bRBit) = (v / 2 ^ i) % 2 := by rw [hc1b, hct]
      have hc1_tmp : c1 (uL bRTmp) = v / 2 ^ (i + 1) := by
        rw [hc1t, hct, Nat.div_div_eq_div_mul, pow_succ]
      have hc1_r : c1 (uL bRRight) = bmTapeCode ((encBitsBE i v).map some ++ rest) :=
        (hc1p bRRight (by decide) (by decide)).trans hcr
      refine WRunsAny.seq_true
        (WRunsAny.of_runs (wInc_runs_le (uL bRBit) w ip c1 h1K'
          (by rw [hc1_bit]; have := Nat.mod_lt (v / 2 ^ i) (by decide : 0 < 2); omega)))
        fun c2 hc2 h2K => ?_
      have hc2_bit : c2 (uL bRBit) = (v / 2 ^ i) % 2 + 1 := by rw [hc2]; simp [hc1_bit]
      have hc2_r : c2 (uL bRRight) = bmTapeCode ((encBitsBE i v).map some ++ rest) := by
        rw [hc2]; simp [uL_inj.ne (by decide : bRRight ≠ bRBit), hc1_r]
      have hfit1 : 3 * c2 (uL bRRight) + c2 (uL bRBit) ≤ K := by
        rw [hc2_r, hc2_bit]
        have hlt := bmTapeCode_lt ((encBitsBE i v).map some ++ rest)
        have hlen : ((encBitsBE i v).map some ++ rest).length = i + rest.length := by simp
        rw [hlen] at hlt
        have hpow : 3 ^ (i + 1 + rest.length) ≤ K :=
          le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hfit
        rw [show i + 1 + rest.length = (i + rest.length) + 1 by omega, pow_succ'] at hpow
        have := Nat.mod_lt (v / 2 ^ i) (by decide : 0 < 2); omega
      refine (wPushSym3U_runs bRRight bRBit (by decide) (by decide) (by decide) w ip K c2 h2K hfit1).mono
        (fun nxt ⟨hnr, hnp⟩ => ?_) le_rfl
      have hsym : c2 (uL bRBit) = bmSymCode (some (decide ((v / 2 ^ i) % 2 = 1))) := by
        rw [hc2_bit]
        have := Nat.mod_lt (v / 2 ^ i) (by decide : 0 < 2)
        rcases (by omega : (v / 2 ^ i) % 2 = 0 ∨ (v / 2 ^ i) % 2 = 1) with h | h <;>
          simp [h, bmSymCode]
      refine ⟨⟨?_, ?_, fun j hjR hjT hjB hjI hjA => ?_⟩, ?_⟩
      · simp only [Function.update, (by decide : bRTmp ≠ bRI), ↓reduceDIte, Function.comp_apply]
        rw [hnp bRTmp (by decide) (by decide), hc2]
        simp [uL_inj.ne (by decide : bRTmp ≠ bRBit), hc1_tmp]
      · simp only [Function.update, (by decide : bRRight ≠ bRI), ↓reduceDIte, Function.comp_apply,
          hnr, hsym, hc2_r, encBitsBE, encBitsBE_mod_two_pow, List.map_cons, List.cons_append,
          bmTapeCode]
      · simp only [Function.update, hjI, ↓reduceDIte, Function.comp_apply]
        rw [hnp j hjR hjA, hc2]
        simp only [Function.update, uL_eq_uL_iff, hjB, ↓reduceDIte]
        exact (hc1p j hjT hjB).trans (hcp j hjR hjT hjB hjI hjA)
      · rw [hnp bRI (by decide) (by decide), hc2]
        simp only [Function.update, uL_eq_uL_iff, (by decide : bRI ≠ bRBit), ↓reduceDIte]
        exact (hc1p bRI (by decide) (by decide)).trans hiEq)
  exact hL.mono (fun r' ⟨⟨_, h2, h3⟩, _⟩ => by rw [hr1_len] at h2; exact ⟨h2, h3⟩) le_rfl

private theorem wInitPacketTapeU_runs {W : ℕ} (M : ClockedUniformBottleneckMachine W)
    (x : Word) (t : ℕ) (q : Fin W) (w : List Bool) (ip K : ℕ) (regs : Fin (bmU + 12) → ℕ)
    (hK : maxRegVal regs ≤ K)
    (hRN : regs (uL bRN) = x.length) (hRX : regs (uL bRX) = wordToNatBE x)
    (hRE : regs (uL bRE) = M.expBound x.length) (hRT : regs (uL bRT) = t)
    (hRQ : regs (uL bRQ) = q.val)
    (hfit : 3 ^ (M.passPacket x t q).length ≤ K) (hK2 : 2 ≤ K) :
    let initCfg := PNP.BinaryMachine.initial (M.passPacket x t q)
    WRunsAny wInitPacketTapeU w ip regs true ip
      (fun r' =>
        r' (uL bRState) = initCfg.1 ∧
        r' (uL bRLeft) = bmTapeCode initCfg.2.1 ∧
        r' (uL bRHead) = bmSymCode initCfg.2.2.1 ∧
        r' (uL bRRight) = bmTapeCode initCfg.2.2.2 ∧
        ∀ u : Fin bmU, u = bRN ∨ u = bRX ∨ u = bRE ∨ u = bRLim ∨ u = bRT ∨ u = bRQ →
          r' (uL u) = regs (uL u)) K := by
  intro initCfg
  set E := M.expBound x.length
  set pkt := M.passPacket x t q
  have hpkt_eq : pkt = List.replicate x.length true ++ [false] ++ x ++
      (List.replicate E true ++ [false] ++ encBitsBE E t ++ encFinUnary q) := by
    simp [pkt, E, ClockedUniformBottleneckMachine.passPacket, pairWord, SATCertificate.unary,
      List.append_assoc]
  have hpkt_len : pkt.length = 2 * x.length + 2 * E + q.val + 2 := by
    rw [hpkt_eq]; simp [encFinUnary]; omega
  unfold wInitPacketTapeU
  refine WRunsAny.seq_true ((WRunsAny.of_runs (wConstU_runs bRRight 0 w ip regs)).mono
    (fun _ h => h) (max_le hK (Nat.zero_le _))) fun r1 hr1 h1K => ?_
  have h1p : ∀ u, u ≠ bRRight → r1 (uL u) = regs (uL u) := fun u hu => UserUpd_ne hr1 hu
  -- 1. push q copies of `some true` -> encFinUnary q
  refine WRunsAny.seq_true (wPushConst3Loop_runs bRQ 2 rfl (by decide) (by decide) (by decide)
    w ip K r1 [] h1K (UserUpd_self hr1)
    (by rw [h1p bRQ (by decide), hRQ]; exact le_trans (Nat.pow_le_pow_right (by decide) (by simp; omega)) hfit))
    fun r2 ⟨hr2r, hr2p⟩ h2K => ?_
  have h2_eq : r2 (uL bRRight) = bmTapeCode ((encFinUnary q).map some) := by
    rw [hr2r, h1p bRQ (by decide), hRQ]; simp [encFinUnary]
  have h2p : ∀ u, u = bRN ∨ u = bRX ∨ u = bRE ∨ u = bRLim ∨ u = bRT ∨ u = bRQ → r2 (uL u) = regs (uL u) := by
    intro u hu; rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (hr2p _ (by decide) (by decide) (by decide)).trans (h1p _ (by decide))
  -- 2. push encBitsBE E t
  refine WRunsAny.seq_true (wPushBitsLoop_runs bRT bRE (by decide) (by decide)
    w ip K r2 ((encFinUnary q).map some) h2K h2_eq
    (by rw [h2p bRE (by simp)]; exact le_trans (Nat.pow_le_pow_right (by decide)
      (by simp [encFinUnary]; omega)) hfit) hK2) fun r3 ⟨hr3r, hr3p⟩ h3K => ?_
  have h3_eq : r3 (uL bRRight) = bmTapeCode ((encBitsBE E t ++ encFinUnary q).map some) := by
    rw [hr3r, h2p bRE (by simp), h2p bRT (by simp), hRE, hRT, List.map_append]
  have h3p : ∀ u, u = bRN ∨ u = bRX ∨ u = bRE ∨ u = bRLim ∨ u = bRT ∨ u = bRQ → r3 (uL u) = regs (uL u) := by
    intro u hu; rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (hr3p _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans (h2p _ (by simp))
  -- 3. push `some false`
  refine WRunsAny.seq_true (wPushConst3U_runs bRRight 1 (by decide) w ip K r3 h3K (by
    rw [h3_eq]
    have hlt := bmTapeCode_lt ((encBitsBE E t ++ encFinUnary q).map some)
    have hlen : ((encBitsBE E t ++ encFinUnary q).map some).length = E + q.val := by
      simp [encFinUnary]
    rw [hlen] at hlt
    have hpow : 3 ^ (E + q.val + 1) ≤ K := le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hfit
    rw [pow_succ'] at hpow; omega)) fun r4 ⟨hr4r, hr4p⟩ h4K => ?_
  have h4_eq : r4 (uL bRRight) = bmTapeCode (([false] ++ encBitsBE E t ++ encFinUnary q).map some) := by
    rw [hr4r, h3_eq]; simp [bmTapeCode, bmSymCode]
  have h4p : ∀ u, u = bRN ∨ u = bRX ∨ u = bRE ∨ u = bRLim ∨ u = bRT ∨ u = bRQ → r4 (uL u) = regs (uL u) := by
    intro u hu; rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (hr4p _ (by decide) (by decide)).trans (h3p _ (by simp))
  -- 4. push E copies of `some true`
  refine WRunsAny.seq_true (wPushConst3Loop_runs bRE 2 rfl (by decide) (by decide) (by decide)
    w ip K r4 (([false] ++ encBitsBE E t ++ encFinUnary q).map some) h4K h4_eq
    (by rw [h4p bRE (by simp), hRE]; exact le_trans (Nat.pow_le_pow_right (by decide)
      (by simp [encFinUnary]; omega)) hfit)) fun r5 ⟨hr5r, hr5p⟩ h5K => ?_
  have h5_eq : r5 (uL bRRight) = bmTapeCode ((List.replicate E true ++ [false] ++ encBitsBE E t ++
      encFinUnary q).map some) := by
    rw [hr5r, h4p bRE (by simp), hRE]; simp [List.append_assoc]
  have h5p : ∀ u, u = bRN ∨ u = bRX ∨ u = bRE ∨ u = bRLim ∨ u = bRT ∨ u = bRQ → r5 (uL u) = regs (uL u) := by
    intro u hu; rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (hr5p _ (by decide) (by decide) (by decide)).trans (h4p _ (by simp))
  -- 5. push x = encBitsBE x.length (wordToNatBE x)
  refine WRunsAny.seq_true (wPushBitsLoop_runs bRX bRN (by decide) (by decide)
    w ip K r5 ((List.replicate E true ++ [false] ++ encBitsBE E t ++ encFinUnary q).map some)
    h5K h5_eq (by rw [h5p bRN (by simp), hRN]; exact le_trans (Nat.pow_le_pow_right (by decide)
      (by simp [encFinUnary]; omega)) hfit) hK2) fun r6 ⟨hr6r, hr6p⟩ h6K => ?_
  have h6_eq : r6 (uL bRRight) = bmTapeCode ((x ++ (List.replicate E true ++ [false] ++
      encBitsBE E t ++ encFinUnary q)).map some) := by
    rw [hr6r, h5p bRN (by simp), h5p bRX (by simp), hRN, hRX, encBitsBE_wordToNatBE, ← List.map_append]
  have h6p : ∀ u, u = bRN ∨ u = bRX ∨ u = bRE ∨ u = bRLim ∨ u = bRT ∨ u = bRQ → r6 (uL u) = regs (uL u) := by
    intro u hu; rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (hr6p _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans (h5p _ (by simp))
  -- 6. push `some false`
  refine WRunsAny.seq_true (wPushConst3U_runs bRRight 1 (by decide) w ip K r6 h6K (by
    rw [h6_eq]
    have hlt := bmTapeCode_lt ((x ++ (List.replicate E true ++ [false] ++ encBitsBE E t ++ encFinUnary q)).map some)
    have hlen : ((x ++ (List.replicate E true ++ [false] ++ encBitsBE E t ++ encFinUnary q)).map some).length =
        x.length + 2 * E + q.val + 1 := by simp [encFinUnary]; omega
    rw [hlen] at hlt
    have hpow : 3 ^ (x.length + 2 * E + q.val + 2) ≤ K :=
      le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hfit
    rw [show x.length + 2 * E + q.val + 2 = (x.length + 2 * E + q.val + 1) + 1 by omega,
      pow_succ'] at hpow; omega)) fun r7 ⟨hr7r, hr7p⟩ h7K => ?_
  have h7_eq : r7 (uL bRRight) = bmTapeCode (([false] ++ x ++ (List.replicate E true ++ [false] ++
      encBitsBE E t ++ encFinUnary q)).map some) := by
    rw [hr7r, h6_eq]; simp [bmTapeCode, bmSymCode]
  have h7p : ∀ u, u = bRN ∨ u = bRX ∨ u = bRE ∨ u = bRLim ∨ u = bRT ∨ u = bRQ → r7 (uL u) = regs (uL u) := by
    intro u hu; rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (hr7p _ (by decide) (by decide)).trans (h6p _ (by simp))
  -- 7. push x.length copies of `some true` -> complete pkt
  refine WRunsAny.seq_true (wPushConst3Loop_runs bRN 2 rfl (by decide) (by decide) (by decide)
    w ip K r7 (([false] ++ x ++ (List.replicate E true ++ [false] ++ encBitsBE E t ++
      encFinUnary q)).map some) h7K h7_eq
    (by rw [h7p bRN (by simp), hRN]; exact le_trans (Nat.pow_le_pow_right (by decide)
      (by simp [encFinUnary]; omega)) hfit)) fun r8 ⟨hr8r, hr8p⟩ h8K => ?_
  have h8_eq : r8 (uL bRRight) = bmTapeCode (pkt.map some) := by
    rw [hr8r, h7p bRN (by simp), hRN, hpkt_eq]; simp [List.append_assoc]
  have h8p : ∀ u, u = bRN ∨ u = bRX ∨ u = bRE ∨ u = bRLim ∨ u = bRT ∨ u = bRQ → r8 (uL u) = regs (uL u) := by
    intro u hu; rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (hr8p _ (by decide) (by decide) (by decide)).trans (h7p _ (by simp))
  -- 8. split head/tail, zero left and state
  refine WRunsAny.seq_true (wDivMod3U_runs bRRight bRHead bRRight (by decide) w ip K r8 h8K hK2)
    fun r9 ⟨hr9r, hr9h, hr9p⟩ h9K => ?_
  refine WRunsAny.seq_true ((WRunsAny.of_runs (wConstU_runs bRLeft 0 w ip r9)).mono
    (fun _ h => h) (max_le h9K (Nat.zero_le _))) fun r10 hr10 h10K => ?_
  refine (WRunsAny.of_runs (wConstU_runs bRState 0 w ip r10)).mono (fun r11 hr11 => ?_)
    (max_le h10K (Nat.zero_le _))
  refine ⟨UserUpd_self hr11, (UserUpd_ne hr11 (by decide)).trans (UserUpd_self hr10), ?_, ?_, ?_⟩
  · rw [UserUpd_ne hr11 (by decide), UserUpd_ne hr10 (by decide), hr9h, h8_eq, bmTapeCode_head_mod]
    rfl
  · rw [UserUpd_ne hr11 (by decide), UserUpd_ne hr10 (by decide), hr9r, h8_eq, bmTapeCode_tail_div]
    rfl
  · intro u hu; rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (UserUpd_ne hr11 (by decide)).trans ((UserUpd_ne hr10 (by decide)).trans
        ((hr9p _ (by decide) (by decide)).trans (h8p _ (by simp))))

private theorem wBMStepU_runs (prog : PNP.BinaryMachine.Program) (cfg : PNP.BinaryMachine.Config)
    (w : List Bool) (ip K : ℕ) (regs : Fin (bmU + 12) → ℕ) (hK : maxRegVal regs ≤ K)
    (hSt : regs (uL bRState) = cfg.1) (hL : regs (uL bRLeft) = bmTapeCode cfg.2.1)
    (hH : regs (uL bRHead) = bmSymCode cfg.2.2.1) (hR : regs (uL bRRight) = bmTapeCode cfg.2.2.2)
    (hfitL : 3 * bmTapeCode cfg.2.1 + 2 ≤ K) (hfitR : 3 * bmTapeCode cfg.2.2.2 + 2 ≤ K)
    (hfitP : prog.length ≤ K) (hK2 : 2 ≤ K) :
    let nextCfg := (PNP.BinaryMachine.step prog cfg).getD cfg
    WRunsAny (wBMStepU prog) w ip regs true ip
      (fun r' =>
        r' (uL bRState) = nextCfg.1 ∧
        r' (uL bRLeft) = bmTapeCode nextCfg.2.1 ∧
        r' (uL bRHead) = bmSymCode nextCfg.2.2.1 ∧
        r' (uL bRRight) = bmTapeCode nextCfg.2.2.2 ∧
        ∀ u : Fin bmU, u ≠ bRState → u ≠ bRLeft → u ≠ bRHead → u ≠ bRRight → u ≠ bRAux →
          r' (uL u) = regs (uL u)) K := by
  intro nextCfg; unfold wBMStepU
  refine wSwitchLocalU_runs bRState prog.length _ .skip w ip K regs hK fun r1 hr1 h1K => ?_
  have h1p : ∀ u, r1 (uL u) = regs (uL u) := hr1
  by_cases hq : cfg.1 < prog.length
  · rw [hSt, ite_eq_left_iff.mpr fun h => absurd hq h]
    refine wSwitchLocalU_runs bRHead 3 _ .skip w ip K r1 h1K fun r2 hr2 h2K => ?_
    have h2p : ∀ u, r2 (uL u) = regs (uL u) := fun u => (hr2 u).trans (hr1 u)
    have ha3 : bmSymCode cfg.2.2.1 < 3 := bmSymCode_lt3 _
    rw [h1p bRHead, hH, ite_eq_left_iff.mpr fun h => absurd ha3 h]
    unfold wBMActionU
    rw [codeToBMSym_bmSymCode]
    cases hlu : PNP.BinaryMachine.lookup prog cfg.1 cfg.2.2.1 with
    | none =>
      have hnc : nextCfg = cfg := by simp [nextCfg, PNP.BinaryMachine.step, hlu]
      rw [hnc]
      exact ⟨0, rfl, fun _ => rfl, fun _ => ⟨(h2p bRState).trans hSt, (h2p bRLeft).trans hL,
        (h2p bRHead).trans hH, (h2p bRRight).trans hR, fun u _ _ _ _ _ => h2p u⟩, le_rfl, h2K⟩
    | some ins =>
      dsimp only
      by_cases hi1 : ins.1 < prog.length
      · simp only [hi1, ↓reduceIte]
        by_cases ho1 : ins.2 = 1
        · simp only [ho1, ↓reduceIte]
          have hnc : nextCfg = (ins.1, PNP.BinaryMachine.left cfg.2) := by
            simp [nextCfg, PNP.BinaryMachine.step, hlu, hi1, ho1, PNP.BinaryMachine.action]
          rw [hnc]
          refine WRunsAny.seq_true (wPushSym3U_runs bRRight bRHead (by decide) (by decide) (by decide)
            w ip K r2 h2K (by rw [h2p bRRight, hR, h2p bRHead, hH]; have := bmSymCode_lt3 cfg.2.2.1; omega))
            fun r3 ⟨hr3r, hr3p⟩ h3K => ?_
          refine WRunsAny.seq_true (wDivMod3U_runs bRLeft bRHead bRLeft (by decide) w ip K r3 h3K hK2)
            fun r4 ⟨hr4l, hr4h, hr4p⟩ h4K => ?_
          refine (WRunsAny.of_runs (wConstU_runs bRState ins.1 w ip r4)).mono (fun r5 hr5 => ?_)
            (max_le h4K (by omega))
          have hr3l : r3 (uL bRLeft) = bmTapeCode cfg.2.1 :=
            (hr3p bRLeft (by decide) (by decide)).trans ((h2p bRLeft).trans hL)
          refine ⟨UserUpd_self hr5,
            (UserUpd_ne hr5 (by decide)).trans (hr4l.trans (by rw [hr3l, bmTapeCode_tail_div]; rfl)),
            (UserUpd_ne hr5 (by decide)).trans (hr4h.trans (by rw [hr3l, bmTapeCode_head_mod]; rfl)),
            (UserUpd_ne hr5 (by decide)).trans ((hr4p bRRight (by decide) (by decide)).trans
              (hr3r.trans (by rw [h2p bRHead, hH, h2p bRRight, hR]; rfl))),
            fun u hS hL' hH' hR' hA =>
              (UserUpd_ne hr5 hS).trans ((hr4p u hL' hH').trans ((hr3p u hR' hA).trans (h2p u)))⟩
        · simp only [ho1, ↓reduceIte]
          by_cases ho2 : ins.2 = 2
          · simp only [ho2, ↓reduceIte]
            have hnc : nextCfg = (ins.1, PNP.BinaryMachine.right cfg.2) := by
              simp [nextCfg, PNP.BinaryMachine.step, hlu, hi1, ho1, ho2, PNP.BinaryMachine.action]
            rw [hnc]
            refine WRunsAny.seq_true (wPushSym3U_runs bRLeft bRHead (by decide) (by decide) (by decide)
              w ip K r2 h2K (by rw [h2p bRLeft, hL, h2p bRHead, hH]; have := bmSymCode_lt3 cfg.2.2.1; omega))
              fun r3 ⟨hr3l, hr3p⟩ h3K => ?_
            refine WRunsAny.seq_true (wDivMod3U_runs bRRight bRHead bRRight (by decide) w ip K r3 h3K hK2)
              fun r4 ⟨hr4r, hr4h, hr4p⟩ h4K => ?_
            refine (WRunsAny.of_runs (wConstU_runs bRState ins.1 w ip r4)).mono (fun r5 hr5 => ?_)
              (max_le h4K (by omega))
            have hr3r : r3 (uL bRRight) = bmTapeCode cfg.2.2.2 :=
              (hr3p bRRight (by decide) (by decide)).trans ((h2p bRRight).trans hR)
            refine ⟨UserUpd_self hr5,
              (UserUpd_ne hr5 (by decide)).trans ((hr4p bRLeft (by decide) (by decide)).trans
                (hr3l.trans (by rw [h2p bRHead, hH, h2p bRLeft, hL]; rfl))),
              (UserUpd_ne hr5 (by decide)).trans (hr4h.trans (by rw [hr3r, bmTapeCode_head_mod]; rfl)),
              (UserUpd_ne hr5 (by decide)).trans (hr4r.trans (by rw [hr3r, bmTapeCode_tail_div]; rfl)),
              fun u hS hL' hH' hR' hA =>
                (UserUpd_ne hr5 hS).trans ((hr4p u hR' hH').trans ((hr3p u hL' hA).trans (h2p u)))⟩
          · simp only [ho2, ↓reduceIte]
            by_cases ho3 : ins.2 = 3
            · simp only [ho3, ↓reduceIte]
              have hnc : nextCfg = (ins.1, PNP.BinaryMachine.write none cfg.2) := by
                simp [nextCfg, PNP.BinaryMachine.step, hlu, hi1, ho1, ho2, ho3, PNP.BinaryMachine.action]
              rw [hnc]
              refine WRunsAny.seq_true ((WRunsAny.of_runs (wConstU_runs bRHead 0 w ip r2)).mono
                (fun _ h => h) (max_le h2K (Nat.zero_le _))) fun r3 hr3 h3K => ?_
              refine (WRunsAny.of_runs (wConstU_runs bRState ins.1 w ip r3)).mono (fun r4 hr4 => ?_)
                (max_le h3K (by omega))
              refine ⟨UserUpd_self hr4,
                (UserUpd_ne hr4 (by decide)).trans ((UserUpd_ne hr3 (by decide)).trans ((h2p bRLeft).trans hL)),
                (UserUpd_ne hr4 (by decide)).trans (UserUpd_self hr3),
                (UserUpd_ne hr4 (by decide)).trans ((UserUpd_ne hr3 (by decide)).trans ((h2p bRRight).trans hR)),
                fun u hS _ hH' _ _ => (UserUpd_ne hr4 hS).trans ((UserUpd_ne hr3 hH').trans (h2p u))⟩
            · simp only [ho3, ↓reduceIte]
              by_cases ho4 : ins.2 = 4
              · simp only [ho4, ↓reduceIte]
                have hnc : nextCfg = (ins.1, PNP.BinaryMachine.write (some false) cfg.2) := by
                  simp [nextCfg, PNP.BinaryMachine.step, hlu, hi1, ho1, ho2, ho3, ho4,
                    PNP.BinaryMachine.action]
                rw [hnc]
                refine WRunsAny.seq_true ((WRunsAny.of_runs (wConstU_runs bRHead 1 w ip r2)).mono
                  (fun _ h => h) (max_le h2K (by omega))) fun r3 hr3 h3K => ?_
                refine (WRunsAny.of_runs (wConstU_runs bRState ins.1 w ip r3)).mono (fun r4 hr4 => ?_)
                  (max_le h3K (by omega))
                refine ⟨UserUpd_self hr4,
                  (UserUpd_ne hr4 (by decide)).trans ((UserUpd_ne hr3 (by decide)).trans ((h2p bRLeft).trans hL)),
                  (UserUpd_ne hr4 (by decide)).trans (UserUpd_self hr3),
                  (UserUpd_ne hr4 (by decide)).trans ((UserUpd_ne hr3 (by decide)).trans ((h2p bRRight).trans hR)),
                  fun u hS _ hH' _ _ => (UserUpd_ne hr4 hS).trans ((UserUpd_ne hr3 hH').trans (h2p u))⟩
              · simp only [ho4, ↓reduceIte]
                by_cases ho5 : ins.2 = 5
                · simp only [ho5, ↓reduceIte]
                  have hnc : nextCfg = (ins.1, PNP.BinaryMachine.write (some true) cfg.2) := by
                    simp [nextCfg, PNP.BinaryMachine.step, hlu, hi1, ho1, ho2, ho3, ho4, ho5,
                      PNP.BinaryMachine.action]
                  rw [hnc]
                  refine WRunsAny.seq_true ((WRunsAny.of_runs (wConstU_runs bRHead 2 w ip r2)).mono
                    (fun _ h => h) (max_le h2K (by omega))) fun r3 hr3 h3K => ?_
                  refine (WRunsAny.of_runs (wConstU_runs bRState ins.1 w ip r3)).mono (fun r4 hr4 => ?_)
                    (max_le h3K (by omega))
                  refine ⟨UserUpd_self hr4,
                    (UserUpd_ne hr4 (by decide)).trans ((UserUpd_ne hr3 (by decide)).trans ((h2p bRLeft).trans hL)),
                    (UserUpd_ne hr4 (by decide)).trans (UserUpd_self hr3),
                    (UserUpd_ne hr4 (by decide)).trans ((UserUpd_ne hr3 (by decide)).trans ((h2p bRRight).trans hR)),
                    fun u hS _ hH' _ _ => (UserUpd_ne hr4 hS).trans ((UserUpd_ne hr3 hH').trans (h2p u))⟩
                · simp only [ho5, ↓reduceIte]
                  have hnc : nextCfg = cfg := by
                    simp [nextCfg, PNP.BinaryMachine.step, hlu, hi1, ho1, ho2, ho3, ho4, ho5,
                      PNP.BinaryMachine.action]
                  rw [hnc]
                  exact ⟨0, rfl, fun _ => rfl, fun _ => ⟨(h2p bRState).trans hSt, (h2p bRLeft).trans hL,
                    (h2p bRHead).trans hH, (h2p bRRight).trans hR, fun u _ _ _ _ _ => h2p u⟩, le_rfl, h2K⟩
      · simp only [hi1, ↓reduceIte]
        have hnc : nextCfg = cfg := by simp [nextCfg, PNP.BinaryMachine.step, hlu, hi1]
        rw [hnc]
        exact ⟨0, rfl, fun _ => rfl, fun _ => ⟨(h2p bRState).trans hSt, (h2p bRLeft).trans hL,
          (h2p bRHead).trans hH, (h2p bRRight).trans hR, fun u _ _ _ _ _ => h2p u⟩, le_rfl, h2K⟩
  · rw [hSt, ite_eq_right_iff.mpr fun h => absurd h hq]
    have hlu : PNP.BinaryMachine.lookup prog cfg.1 cfg.2.2.1 = none := by
      unfold PNP.BinaryMachine.lookup
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hq)]; rfl
    have hnc : nextCfg = cfg := by simp [nextCfg, PNP.BinaryMachine.step, hlu]
    rw [hnc]
    exact ⟨0, rfl, fun _ => rfl, fun _ => ⟨(h1p bRState).trans hSt, (h1p bRLeft).trans hL,
      (h1p bRHead).trans hH, (h1p bRRight).trans hR, fun u _ _ _ _ _ => h1p u⟩, le_rfl, h1K⟩

private theorem boundedRun_tape_lengths (prog : PNP.BinaryMachine.Program) (pkt : Word) :
    ∀ k : ℕ,
      let c := (PNP.BinaryMachine.boundedRun prog k (PNP.BinaryMachine.initial pkt)).1
      c.2.1.length ≤ k ∧ c.2.2.2.length ≤ pkt.length + k
  | 0 => by simp [PNP.BinaryMachine.boundedRun, PNP.BinaryMachine.initial]
  | k + 1 => by
    obtain ⟨hl, hr⟩ := boundedRun_tape_lengths prog pkt k
    simp only [PNP.BinaryMachine.boundedRun_succ, PNP.BinaryMachine.tick]
    set c := (PNP.BinaryMachine.boundedRun prog k (PNP.BinaryMachine.initial pkt)).1
    cases hs : PNP.BinaryMachine.step prog c with
    | none => exact ⟨le_trans hl (Nat.le_succ _), le_trans hr (Nat.le_succ _)⟩
    | some d =>
      dsimp only
      unfold PNP.BinaryMachine.step at hs
      cases hlu : PNP.BinaryMachine.lookup prog c.1 c.2.2.1 with
      | none => simp [hlu] at hs
      | some ins =>
        simp only [hlu, Option.bind_some] at hs
        by_cases hi1 : ins.1 < prog.length
        · simp only [hi1, ↓reduceIte, PNP.BinaryMachine.action] at hs
          split_ifs at hs
          · simp only [Option.map_some, Option.some.injEq] at hs; subst hs; simp [PNP.BinaryMachine.left]; omega
          · simp only [Option.map_some, Option.some.injEq] at hs; subst hs; simp [PNP.BinaryMachine.right]; omega
          · simp only [Option.map_some, Option.some.injEq] at hs; subst hs; simp [PNP.BinaryMachine.write]; omega
          · simp only [Option.map_some, Option.some.injEq] at hs; subst hs; simp [PNP.BinaryMachine.write]; omega
          · simp only [Option.map_some, Option.some.injEq] at hs; subst hs; simp [PNP.BinaryMachine.write]; omega
          · simp at hs
        · simp [hi1] at hs

private theorem bottleneckReadOutput_runs {W : ℕ} (_M : ClockedUniformBottleneckMachine W)
    (x : Word) (E t : ℕ) (qNext : Fin W) (syms0 : List PNP.BinaryMachine.Symbol)
    (hpref0 : PNP.HeytingFPBinaryBridge.readTapePrefix syms0 = List.replicate qNext.val true)
    (ip K : ℕ) (c3 : Fin (bmU + 12) → ℕ) (h3K' : maxRegVal c3 ≤ K)
    (h3N : c3 (uL bRN) = x.length) (h3X : c3 (uL bRX) = wordToNatBE x)
    (h3E : c3 (uL bRE) = E) (h3Lim : c3 (uL bRLim) = 2 ^ E) (h3T : c3 (uL bRT) = t)
    (h3H : c3 (uL bRHead) = bmSymCode (syms0.head?.getD none))
    (h3R : c3 (uL bRRight) = bmTapeCode syms0.tail)
    (hWK : W ≤ K) (hK2 : 2 ≤ K) :
    let readBody : WProg (bmU + 12) :=
      .ifDec (uL bRHead) .skip (.inc (uL bRHead) ;; .inc (uL bRQ) ;; wDivMod3U bRRight bRHead bRRight)
    WRunsAny (wConstU bRQ 0 ;; wConstU bRTmp W ;; wForLoopU bRI bRTmp 1 readBody) x ip c3 true ip
      (fun c6 =>
        c6 (uL bRN) = x.length ∧ c6 (uL bRX) = wordToNatBE x ∧ c6 (uL bRE) = E ∧
        c6 (uL bRLim) = 2 ^ E ∧ c6 (uL bRT) = t ∧ c6 (uL bRQ) = qNext.val) K := by
  intro readBody
  refine WRunsAny.seq_true ((WRunsAny.of_runs (wConstU_runs bRQ 0 x ip c3)).mono
    (fun _ h => h) (max_le h3K' (Nat.zero_le _))) fun c4 hc4 h4K' => ?_
  refine WRunsAny.seq_true ((WRunsAny.of_runs (wConstU_runs bRTmp W x ip c4)).mono
    (fun _ h => h) (max_le h4K' hWK)) fun c5 hc5 h5K' => ?_
  let RInv (i : ℕ) (u : Fin bmU → ℕ) : Prop :=
    u bRN = x.length ∧ u bRX = wordToNatBE x ∧ u bRE = E ∧ u bRLim = 2 ^ E ∧ u bRT = t ∧
    (if i ≤ qNext.val then
      u bRQ = i ∧ u bRHead = bmSymCode ((syms0.drop i).head?.getD none) ∧
      u bRRight = bmTapeCode (syms0.drop i).tail
     else u bRQ = qNext.val ∧ u bRHead = 0)
  have hdrop_pref : ∀ i ≤ qNext.val,
      PNP.HeytingFPBinaryBridge.readTapePrefix (syms0.drop i) =
        List.replicate (qNext.val - i) true := by
    intro i; induction i with
    | zero => intro _; simpa using hpref0
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      cases hd : syms0.drop i with
      | nil => rw [hd] at hprev; simp [PNP.HeytingFPBinaryBridge.readTapePrefix] at hprev; omega
      | cons s ss =>
        rw [hd] at hprev
        cases s with
        | none => simp [PNP.HeytingFPBinaryBridge.readTapePrefix] at hprev; omega
        | some b =>
          have hdrop1 : syms0.drop (i + 1) = ss := by rw [← List.drop_drop, hd]; rfl
          rw [hdrop1]
          have h1 : b :: PNP.HeytingFPBinaryBridge.readTapePrefix ss =
              true :: List.replicate (qNext.val - (i + 1)) true := by
            simpa [PNP.HeytingFPBinaryBridge.readTapePrefix, show qNext.val - i =
              (qNext.val - (i + 1)) + 1 by omega, List.replicate_succ] using hprev
          exact (List.cons.inj h1).2
  have h5T : c5 (uL bRTmp) = W := UserUpd_self hc5
  have hReadRun := WRunsAny.forLoopU_true (w := x) (ip := ip) bRI bRTmp 1 readBody
    (fun i hi => by simp [readBody, WProg.writes, sL_ne_uL, wDivMod3U_nhs _ _ _ i (by omega)])
    RInv h5K'
    ⟨by simp [Function.update, (by decide : bRN ≠ bRI),
          UserUpd_ne hc5 (by decide : bRN ≠ bRTmp), UserUpd_ne hc4 (by decide : bRN ≠ bRQ), h3N],
     by simp [Function.update, (by decide : bRX ≠ bRI),
          UserUpd_ne hc5 (by decide : bRX ≠ bRTmp), UserUpd_ne hc4 (by decide : bRX ≠ bRQ), h3X],
     by simp [Function.update, (by decide : bRE ≠ bRI),
          UserUpd_ne hc5 (by decide : bRE ≠ bRTmp), UserUpd_ne hc4 (by decide : bRE ≠ bRQ), h3E],
     by simp [Function.update, (by decide : bRLim ≠ bRI),
          UserUpd_ne hc5 (by decide : bRLim ≠ bRTmp), UserUpd_ne hc4 (by decide : bRLim ≠ bRQ), h3Lim],
     by simp [Function.update, (by decide : bRT ≠ bRI),
          UserUpd_ne hc5 (by decide : bRT ≠ bRTmp), UserUpd_ne hc4 (by decide : bRT ≠ bRQ), h3T],
     by simp [Function.update, (by decide : bRQ ≠ bRI), (by decide : bRHead ≠ bRI),
          (by decide : bRRight ≠ bRI), UserUpd_ne hc5 (by decide : bRQ ≠ bRTmp),
          UserUpd_ne hc5 (by decide : bRHead ≠ bRTmp), UserUpd_ne hc5 (by decide : bRRight ≠ bRTmp),
          UserUpd_self hc4, UserUpd_ne hc4 (by decide : bRHead ≠ bRQ),
          UserUpd_ne hc4 (by decide : bRRight ≠ bRQ), h3H, h3R]⟩
    (fun i dCur hiLt hiEq hdK ⟨dN, dX, dE, dLim, dT, dState⟩ => by
      dsimp only [Function.comp_apply] at dN dX dE dLim dT dState
      rw [h5T] at hiLt
      by_cases hltQ : i < qNext.val
      · have hleQ : i ≤ qNext.val := by omega
        simp only [hleQ, ↓reduceIte] at dState
        obtain ⟨dQ, dH, dR⟩ := dState
        have hpref_i := hdrop_pref i hleQ
        cases hdi : syms0.drop i with
        | nil => rw [hdi] at hpref_i; simp [PNP.HeytingFPBinaryBridge.readTapePrefix] at hpref_i; omega
        | cons s ss =>
          rw [hdi] at hpref_i dH dR
          cases s with
          | none => simp [PNP.HeytingFPBinaryBridge.readTapePrefix] at hpref_i; omega
          | some b =>
            simp only [List.head?_cons, Option.getD_some] at dH
            simp only [List.tail_cons] at dR
            have hnz : dCur (uL bRHead) ≠ 0 := by rw [dH]; cases b <;> decide
            have hheadVal : dCur (uL bRHead) = bmSymCode (some b) := dH
            set d1 := Function.update dCur (uL bRHead) (dCur (uL bRHead) - 1)
            have hd1K : maxRegVal d1 ≤ K := maxRegVal_update_le_of_le hdK (uL bRHead)
              (by rw [hheadVal]; cases b with | false => simp [bmSymCode] | true => simp [bmSymCode]; omega)
            have hinner : WRunsAny (.inc (uL bRHead) ;; .inc (uL bRQ) ;; wDivMod3U bRRight bRHead bRRight)
                x ip d1 true ip
                (fun nxt => RInv (i + 1) (Function.update (nxt ∘ uL) bRI (i + 1)) ∧ nxt (uL bRI) = i) K := by
              refine WRunsAny.seq_true (WRunsAny.of_runs (wInc_runs_le (uL bRHead) x ip d1 hd1K
                (by simp only [d1, Function.update_self, hheadVal]; cases b <;> (simp [bmSymCode]; omega))))
                fun d2 hd2 h2d => ?_
              refine WRunsAny.seq_true (WRunsAny.of_runs (wInc_runs_le (uL bRQ) x ip d2 h2d
                (by rw [hd2]; simp only [Function.update, uL_eq_uL_iff, (by decide : bRQ ≠ bRHead),
                      ↓reduceDIte, d1, dQ]
                    have := qNext.isLt; omega))) fun d3 hd3 h3d => ?_
              refine (wDivMod3U_runs bRRight bRHead bRRight (by decide) x ip K d3 h3d hK2).mono
                (fun d4 ⟨h4r, h4h, h4p⟩ => ?_) le_rfl
              have h3r : d3 (uL bRRight) = bmTapeCode ss := by
                rw [hd3, hd2]; simp [d1, (by decide : bRRight ≠ bRQ), (by decide : bRRight ≠ bRHead), dR]
              have hdrop1 : syms0.drop (i + 1) = ss := by rw [← List.drop_drop, hdi]; rfl
              refine ⟨⟨by simp [Function.update, (by decide : bRN ≠ bRI), h4p bRN (by decide) (by decide),
                  hd3, hd2, d1, (by decide : bRN ≠ bRQ), (by decide : bRN ≠ bRHead), dN],
                by simp [Function.update, (by decide : bRX ≠ bRI), h4p bRX (by decide) (by decide),
                  hd3, hd2, d1, (by decide : bRX ≠ bRQ), (by decide : bRX ≠ bRHead), dX],
                by simp [Function.update, (by decide : bRE ≠ bRI), h4p bRE (by decide) (by decide),
                  hd3, hd2, d1, (by decide : bRE ≠ bRQ), (by decide : bRE ≠ bRHead), dE],
                by simp [Function.update, (by decide : bRLim ≠ bRI), h4p bRLim (by decide) (by decide),
                  hd3, hd2, d1, (by decide : bRLim ≠ bRQ), (by decide : bRLim ≠ bRHead), dLim],
                by simp [Function.update, (by decide : bRT ≠ bRI), h4p bRT (by decide) (by decide),
                  hd3, hd2, d1, (by decide : bRT ≠ bRQ), (by decide : bRT ≠ bRHead), dT],
                ?_⟩,
                by rw [h4p bRI (by decide) (by decide), hd3, hd2]
                   simp [d1, (by decide : bRI ≠ bRQ), (by decide : bRI ≠ bRHead), hiEq]⟩
              simp only [show i + 1 ≤ qNext.val by omega, ↓reduceIte, Function.update,
                (by decide : bRQ ≠ bRI), (by decide : bRHead ≠ bRI), (by decide : bRRight ≠ bRI),
                ↓reduceDIte, Function.comp_apply, hdrop1]
              refine ⟨by rw [h4p bRQ (by decide) (by decide), hd3, hd2]; simp [d1, (by decide : bRQ ≠ bRHead), dQ],
                by rw [h4h, h3r, bmTapeCode_head_mod],
                by rw [h4r, h3r, bmTapeCode_tail_div]⟩
            obtain ⟨Sb, hSb⟩ := hinner
            refine ⟨Sb + 2, ?_, ?_, ?_, ?_, ?_⟩
            · dsimp only [readBody, WProg.eval]; simp only [hnz, ↓reduceIte]; exact hSb.ok_eq
            · intro hok; dsimp only [readBody, WProg.eval]; simp only [hnz, ↓reduceIte]; exact hSb.inPos_eq hok
            · intro hok; dsimp only [readBody, WProg.eval]; simp only [hnz, ↓reduceIte]; exact hSb.regs_prop hok
            · dsimp only [readBody, WProg.eval]; simp only [hnz, ↓reduceIte]; exact Nat.add_le_add_right hSb.steps_le 2
            · dsimp only [readBody, WProg.eval]; simp only [hnz, ↓reduceIte]; exact max_le hdK hSb.peak_le
      · have hhead0 : dCur (uL bRHead) = 0 ∧ dCur (uL bRQ) = qNext.val := by
          by_cases heq : i = qNext.val
          · subst heq
            simp only [le_rfl, ↓reduceIte] at dState
            have hpref_q := hdrop_pref qNext.val le_rfl
            simp only [Nat.sub_self, List.replicate_zero] at hpref_q
            have hhd : (syms0.drop qNext.val).head?.getD none = none := by
              cases hd : syms0.drop qNext.val with
              | nil => rfl
              | cons s ss =>
                rw [hd] at hpref_q
                cases s with
                | none => rfl
                | some b => simp [PNP.HeytingFPBinaryBridge.readTapePrefix] at hpref_q
            exact ⟨by rw [dState.2.1, hhd]; rfl, dState.1⟩
          · have hgt : ¬ i ≤ qNext.val := by omega
            simp only [hgt, ↓reduceIte] at dState
            exact ⟨dState.2, dState.1⟩
        refine ⟨2, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [readBody, WProg.eval]; simp [hhead0.1]
        · intro _; dsimp only [readBody, WProg.eval]; simp [hhead0.1]
        · intro _; dsimp only [readBody, WProg.eval]; simp only [hhead0.1, ↓reduceIte]
          refine ⟨⟨by simp [Function.update, (by decide : bRN ≠ bRI), dN],
            by simp [Function.update, (by decide : bRX ≠ bRI), dX],
            by simp [Function.update, (by decide : bRE ≠ bRI), dE],
            by simp [Function.update, (by decide : bRLim ≠ bRI), dLim],
            by simp [Function.update, (by decide : bRT ≠ bRI), dT], ?_⟩, hiEq⟩
          simp only [show ¬ i + 1 ≤ qNext.val by omega, ↓reduceIte, Function.update,
            (by decide : bRQ ≠ bRI), (by decide : bRHead ≠ bRI), ↓reduceDIte, Function.comp_apply,
            hhead0.1, hhead0.2, and_self]
        · dsimp only [readBody, WProg.eval]; simp [hhead0.1]
        · dsimp only [readBody, WProg.eval]; simp only [hhead0.1, ↓reduceIte]; exact max_le hdK hdK)
  refine hReadRun.mono (fun c6 ⟨⟨h6N, h6X, h6E, h6Lim, h6T, h6State⟩, _⟩ => ?_) le_rfl
  dsimp only [Function.comp_apply] at h6N h6X h6E h6Lim h6T h6State
  rw [h5T] at h6State
  have hgtW : ¬ W ≤ qNext.val := by have := qNext.isLt; omega
  simp only [hgtW, ↓reduceIte] at h6State
  exact ⟨h6N, h6X, h6E, h6Lim, h6T, h6State.1⟩

private theorem bottleneckOuterBody_runs {W : ℕ} (hW : 0 < W)
    (M : ClockedUniformBottleneckMachine W) (hH : M.HaltsOnAll hW)
    (x : Word) (t ip K : ℕ) (htLt : t < 2 ^ M.expBound x.length)
    (cur : Fin (bmU + 12) → ℕ) (hcurK : maxRegVal cur ≤ K)
    (hcN : cur (uL bRN) = x.length) (hcX : cur (uL bRX) = wordToNatBE x)
    (hcE : cur (uL bRE) = M.expBound x.length) (hcL : cur (uL bRLim) = 2 ^ M.expBound x.length)
    (htEq : cur (uL bRT) = t) (hcQ : cur (uL bRQ) = (M.runPasses hW x t).val)
    (hK2 : 2 ≤ K)
    (hpow3_K : ∀ m ≤ (2 * x.length + 2 * M.expBound x.length + W + 2) +
        M.passCoeff * (2 * x.length + 2 * M.expBound x.length + W + 2 + 1) ^ M.passDeg + 2,
        3 ^ m ≤ K)
    (hlin_K : ∀ a ≤ (2 * x.length + 2 * M.expBound x.length + W + 2) +
        M.passCoeff * (2 * x.length + 2 * M.expBound x.length + W + 2 + 1) ^ M.passDeg +
        M.expBound x.length + x.length + W + M.passProg.length + 10, a ≤ K) :
    let readBody : WProg (bmU + 12) :=
      .ifDec (uL bRHead) .skip (.inc (uL bRHead) ;; .inc (uL bRQ) ;; wDivMod3U bRRight bRHead bRRight)
    let outerBody : WProg (bmU + 12) :=
      wInitPacketTapeU ;;
      wCopyU bRTmp bRN ;; wAddU bRTmp bRTmp bRN ;; wAddU bRTmp bRTmp bRE ;;
      wAddU bRTmp bRTmp bRE ;; wAddU bRTmp bRTmp bRQ ;; .inc (uL bRTmp) ;; .inc (uL bRTmp) ;;
      wPolyPowU bRSteps bRTmp M.passCoeff 1 M.passDeg ;;
      wForLoopU bRI bRSteps 1 (wBMStepU M.passProg) ;;
      wConstU bRQ 0 ;; wConstU bRTmp W ;; wForLoopU bRI bRTmp 1 readBody
    WRunsAny outerBody x ip cur true ip
      (fun c6 =>
        c6 (uL bRN) = x.length ∧ c6 (uL bRX) = wordToNatBE x ∧
        c6 (uL bRE) = M.expBound x.length ∧ c6 (uL bRLim) = 2 ^ M.expBound x.length ∧
        c6 (uL bRQ) = (M.runPasses hW x (t + 1)).val ∧ c6 (uL bRT) = t) K := by
  intro readBody outerBody
  set E := M.expBound x.length
  set maxPkt := 2 * x.length + 2 * E + W + 2
  set maxSteps := M.passCoeff * (maxPkt + 1) ^ M.passDeg
  set qCur : Fin W := M.runPasses hW x t
  set pkt := M.passPacket x t qCur
  set steps := M.passClock pkt.length
  have hpkt_len : pkt.length = 2 * x.length + 2 * E + qCur.val + 2 := by
    simp [pkt, E, ClockedUniformBottleneckMachine.passPacket, pairWord, SATCertificate.unary,
      encFinUnary]; omega
  have hpkt_le : pkt.length ≤ maxPkt := by have := qCur.isLt; omega
  have hsteps_le : steps ≤ maxSteps := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  dsimp only [outerBody]
  -- 4a. Initialize BM tape
  refine WRunsAny.seq_true (wInitPacketTapeU_runs M x t qCur x ip K cur hcurK hcN hcX hcE htEq
    hcQ (hpow3_K pkt.length (by omega)) hK2) fun c1 ⟨hc1S, hc1L, hc1H, hc1R, hc1p⟩ h1K' => ?_
  have h1N : c1 (uL bRN) = x.length := (hc1p bRN (by simp)).trans hcN
  have h1X : c1 (uL bRX) = wordToNatBE x := (hc1p bRX (by simp)).trans hcX
  have h1E : c1 (uL bRE) = E := (hc1p bRE (by simp)).trans hcE
  have h1Lim : c1 (uL bRLim) = 2 ^ E := (hc1p bRLim (by simp)).trans hcL
  have h1T : c1 (uL bRT) = t := (hc1p bRT (by simp)).trans htEq
  have h1Q : c1 (uL bRQ) = qCur.val := (hc1p bRQ (by simp)).trans hcQ
  -- 4b. Compute pktLen = 2*n + 2*E + q + 2 in bRTmp
  refine WRunsAny.seq_true ((WRunsAny.of_runs (wCopyU_runs bRTmp bRN x ip c1)).mono
    (fun _ h => h) h1K') fun a1 ha1 h1a => ?_
  have ha1T : a1 (uL bRTmp) = x.length := (UserUpd_self ha1).trans h1N
  have ha1N : a1 (uL bRN) = x.length := (UserUpd_ne ha1 (by decide : bRN ≠ bRTmp)).trans h1N
  refine WRunsAny.seq_true ((WRunsAny.of_runs (wAddU_runs bRTmp bRTmp bRN x ip a1)).mono
    (fun _ h => h) (max_le h1a (by rw [ha1T, ha1N]; exact hlin_K _ (by omega)))) fun a2 ha2 h2a => ?_
  have ha2T : a2 (uL bRTmp) = x.length + x.length := by rw [UserUpd_self ha2, ha1T, ha1N]
  have ha2E : a2 (uL bRE) = E :=
    (UserUpd_ne ha2 (by decide : bRE ≠ bRTmp)).trans ((UserUpd_ne ha1 (by decide : bRE ≠ bRTmp)).trans h1E)
  refine WRunsAny.seq_true ((WRunsAny.of_runs (wAddU_runs bRTmp bRTmp bRE x ip a2)).mono
    (fun _ h => h) (max_le h2a (by rw [ha2T, ha2E]; exact hlin_K _ (by omega)))) fun a3 ha3 h3a => ?_
  have ha3T : a3 (uL bRTmp) = x.length + x.length + E := by rw [UserUpd_self ha3, ha2T, ha2E]
  have ha3E : a3 (uL bRE) = E := (UserUpd_ne ha3 (by decide : bRE ≠ bRTmp)).trans ha2E
  refine WRunsAny.seq_true ((WRunsAny.of_runs (wAddU_runs bRTmp bRTmp bRE x ip a3)).mono
    (fun _ h => h) (max_le h3a (by rw [ha3T, ha3E]; exact hlin_K _ (by omega)))) fun a4 ha4 h4a => ?_
  have ha4T : a4 (uL bRTmp) = x.length + x.length + E + E := by rw [UserUpd_self ha4, ha3T, ha3E]
  have ha4Q : a4 (uL bRQ) = qCur.val :=
    (UserUpd_ne ha4 (by decide : bRQ ≠ bRTmp)).trans ((UserUpd_ne ha3 (by decide : bRQ ≠ bRTmp)).trans
      ((UserUpd_ne ha2 (by decide : bRQ ≠ bRTmp)).trans ((UserUpd_ne ha1 (by decide : bRQ ≠ bRTmp)).trans h1Q)))
  refine WRunsAny.seq_true ((WRunsAny.of_runs (wAddU_runs bRTmp bRTmp bRQ x ip a4)).mono
    (fun _ h => h) (max_le h4a (by rw [ha4T, ha4Q]; exact hlin_K _ (by have := qCur.isLt; omega))))
    fun a5 ha5 h5a => ?_
  have ha5T : a5 (uL bRTmp) = 2 * x.length + 2 * E + qCur.val := by rw [UserUpd_self ha5, ha4T, ha4Q]; omega
  refine WRunsAny.seq_true (WRunsAny.of_runs (wInc_runs_le (uL bRTmp) x ip a5 h5a
    (by rw [ha5T]; exact hlin_K _ (by have := qCur.isLt; omega)))) fun a6 ha6 h6a => ?_
  have ha6T : a6 (uL bRTmp) = 2 * x.length + 2 * E + qCur.val + 1 := by
    rw [ha6]; simp only [Function.update_self, ha5T]
  refine WRunsAny.seq_true (WRunsAny.of_runs (wInc_runs_le (uL bRTmp) x ip a6 h6a
    (by rw [ha6T]; exact hlin_K _ (by have := qCur.isLt; omega)))) fun a7 ha7 h7a => ?_
  have ha7T : a7 (uL bRTmp) = pkt.length := by
    rw [ha7]; simp only [Function.update_self, ha6T, hpkt_len]
  have ha7p : ∀ u : Fin bmU, u ≠ bRTmp → a7 (uL u) = c1 (uL u) := fun u hu => by
    rw [ha7, ha6]; simp only [Function.update, uL_eq_uL_iff, hu, ↓reduceDIte]
    exact (UserUpd_ne ha5 hu).trans ((UserUpd_ne ha4 hu).trans ((UserUpd_ne ha3 hu).trans
      ((UserUpd_ne ha2 hu).trans (UserUpd_ne ha1 hu))))
  -- 4c. Compute bRSteps = steps
  refine WRunsAny.seq_true (wPolyPowU_runs bRSteps bRTmp M.passCoeff 1 (by decide) (by decide)
    (by decide) M.passDeg x ip K a7 h7a (fun j hj => by
      rw [ha7T]
      have : M.passCoeff * (pkt.length + 1) ^ j ≤ steps :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hj)
      exact hlin_K _ (by omega)) (by rw [ha7T]; exact hlin_K _ (by omega)))
    fun c2 ⟨hc2St, hc2p⟩ h2K'' => ?_
  rw [ha7T] at hc2St
  have h2p : ∀ u : Fin bmU, u ≠ bRSteps → u ≠ bRTmp → u ≠ bRAux → c2 (uL u) = c1 (uL u) :=
    fun u h1 h2 h3 => (hc2p u h1 h3).trans (ha7p u h2)
  -- 4d. Run steps transitions of M.passProg
  let SimInv (k : ℕ) (u : Fin bmU → ℕ) : Prop :=
    let cfg := (PNP.BinaryMachine.boundedRun M.passProg k (PNP.BinaryMachine.initial pkt)).1
    u bRN = x.length ∧ u bRX = wordToNatBE x ∧ u bRE = E ∧ u bRLim = 2 ^ E ∧ u bRT = t ∧
    u bRState = cfg.1 ∧ u bRLeft = bmTapeCode cfg.2.1 ∧
    u bRHead = bmSymCode cfg.2.2.1 ∧ u bRRight = bmTapeCode cfg.2.2.2
  refine WRunsAny.seq_true (WRunsAny.forLoopU_true bRI bRSteps 1 (wBMStepU M.passProg)
    ((wBMStepU_nhs _).mono (by omega)) SimInv h2K''
    ⟨by simp [Function.update, (by decide : bRN ≠ bRI), h2p bRN (by decide) (by decide) (by decide), h1N],
     by simp [Function.update, (by decide : bRX ≠ bRI), h2p bRX (by decide) (by decide) (by decide), h1X],
     by simp [Function.update, (by decide : bRE ≠ bRI), h2p bRE (by decide) (by decide) (by decide), h1E],
     by simp [Function.update, (by decide : bRLim ≠ bRI), h2p bRLim (by decide) (by decide) (by decide), h1Lim],
     by simp [Function.update, (by decide : bRT ≠ bRI), h2p bRT (by decide) (by decide) (by decide), h1T],
     by simp only [Function.update, (by decide : bRState ≠ bRI), ↓reduceDIte, Function.comp_apply,
          h2p bRState (by decide) (by decide) (by decide), hc1S, pkt]; rfl,
     by simp only [Function.update, (by decide : bRLeft ≠ bRI), ↓reduceDIte, Function.comp_apply,
          h2p bRLeft (by decide) (by decide) (by decide), hc1L, pkt]; rfl,
     by simp only [Function.update, (by decide : bRHead ≠ bRI), ↓reduceDIte, Function.comp_apply,
          h2p bRHead (by decide) (by decide) (by decide), hc1H, pkt]; rfl,
     by simp only [Function.update, (by decide : bRRight ≠ bRI), ↓reduceDIte, Function.comp_apply,
          h2p bRRight (by decide) (by decide) (by decide), hc1R, pkt]; rfl⟩
    (fun k sCur hkLt hkEq hsK ⟨sN, sX, sE, sLim, sT, sSt, sL, sH, sR⟩ => by
      dsimp only [Function.comp_apply] at sN sX sE sLim sT sSt sL sH sR
      rw [hc2St] at hkLt
      have hk_steps : k < steps := hkLt
      set cfg := (PNP.BinaryMachine.boundedRun M.passProg k (PNP.BinaryMachine.initial pkt)).1
      have hlen := boundedRun_tape_lengths M.passProg pkt k
      have hl_len : cfg.2.1.length ≤ k := hlen.1
      have hr_len : cfg.2.2.2.length ≤ pkt.length + k := hlen.2
      have hfitL : 3 * bmTapeCode cfg.2.1 + 2 ≤ K := by
        have hlt := bmTapeCode_lt cfg.2.1
        have hp : 3 ^ (cfg.2.1.length + 1) ≤ K := hpow3_K _ (by omega)
        rw [pow_succ'] at hp; omega
      have hfitR : 3 * bmTapeCode cfg.2.2.2 + 2 ≤ K := by
        have hlt := bmTapeCode_lt cfg.2.2.2
        have hp : 3 ^ (cfg.2.2.2.length + 1) ≤ K := hpow3_K _ (by omega)
        rw [pow_succ'] at hp; omega
      refine (wBMStepU_runs M.passProg cfg x ip K sCur hsK sSt sL sH sR hfitL hfitR
        (hlin_K _ (by omega)) hK2).mono (fun nxt ⟨nS, nL, nH, nR, np⟩ => ?_) le_rfl
      have hcfg1 : (PNP.BinaryMachine.boundedRun M.passProg (k + 1)
          (PNP.BinaryMachine.initial pkt)).1 = (PNP.BinaryMachine.step M.passProg cfg).getD cfg := by
        simp only [PNP.BinaryMachine.boundedRun_succ, PNP.BinaryMachine.tick, cfg]
        cases PNP.BinaryMachine.step M.passProg cfg <;> rfl
      refine ⟨⟨by simp [Function.update, (by decide : bRN ≠ bRI),
          np bRN (by decide) (by decide) (by decide) (by decide) (by decide), sN],
        by simp [Function.update, (by decide : bRX ≠ bRI),
          np bRX (by decide) (by decide) (by decide) (by decide) (by decide), sX],
        by simp [Function.update, (by decide : bRE ≠ bRI),
          np bRE (by decide) (by decide) (by decide) (by decide) (by decide), sE],
        by simp [Function.update, (by decide : bRLim ≠ bRI),
          np bRLim (by decide) (by decide) (by decide) (by decide) (by decide), sLim],
        by simp [Function.update, (by decide : bRT ≠ bRI),
          np bRT (by decide) (by decide) (by decide) (by decide) (by decide), sT],
        by simp only [Function.update, (by decide : bRState ≠ bRI), ↓reduceDIte, Function.comp_apply, nS, hcfg1],
        by simp only [Function.update, (by decide : bRLeft ≠ bRI), ↓reduceDIte, Function.comp_apply, nL, hcfg1],
        by simp only [Function.update, (by decide : bRHead ≠ bRI), ↓reduceDIte, Function.comp_apply, nH, hcfg1],
        by simp only [Function.update, (by decide : bRRight ≠ bRI), ↓reduceDIte, Function.comp_apply, nR, hcfg1]⟩,
        (np bRI (by decide) (by decide) (by decide) (by decide) (by decide)).trans hkEq⟩))
    fun c3 ⟨⟨h3N, h3X, h3E, h3Lim, h3T, _, _, h3H, h3R⟩, _⟩ h3K' => ?_
  dsimp only [Function.comp_apply] at h3N h3X h3E h3Lim h3T h3H h3R
  rw [hc2St] at h3H h3R
  obtain ⟨qNext, hqNext⟩ := hH x t qCur htLt
  have hpassEq : M.passStep hW x t qCur = qNext := by
    simp [ClockedUniformBottleneckMachine.passStep, pkt, steps, hqNext]
  have htapeEq : PNP.HeytingFPBinaryBridge.tapeWord
      (PNP.BinaryMachine.boundedRun M.passProg steps (PNP.BinaryMachine.initial pkt)).1.2 =
      encFinUnary qNext := by
    unfold evalTransducer PNP.HeytingFPBinaryBridge.haltWordOutput at hqNext
    split_ifs at hqNext; exact Option.some.inj hqNext
  set finTape := (PNP.BinaryMachine.boundedRun M.passProg steps (PNP.BinaryMachine.initial pkt)).1.2
  set syms0 : List PNP.BinaryMachine.Symbol := finTape.2.1 :: finTape.2.2
  refine (bottleneckReadOutput_runs M x E t qNext syms0 htapeEq ip K c3 h3K' h3N h3X h3E h3Lim h3T
    h3H h3R (hlin_K _ (by omega)) hK2).mono (fun c6 ⟨h6N, h6X, h6E, h6Lim, h6T, h6Q⟩ => ?_) le_rfl
  exact ⟨h6N, h6X, h6E, h6Lim, by simp [h6Q, ClockedUniformBottleneckMachine.runPasses, qCur, hpassEq], h6T⟩

private theorem bottleneckSimBody_runs {W : ℕ} (hW : 0 < W)
    (M : ClockedUniformBottleneckMachine W) (hH : M.HaltsOnAll hW)
    (x : Word) (ip : ℕ) (regs0 : Fin (bmU + 12) → ℕ)
    (hRN : regs0 (uL bRN) = x.length) (hRX : regs0 (uL bRX) = wordToNatBE x) :
    let E := M.expBound x.length
    let maxPkt := 2 * x.length + 2 * E + W + 2
    let maxSteps := M.passCoeff * (maxPkt + 1) ^ M.passDeg
    let S₀ := 2 * (maxPkt + maxSteps + E + x.length + W + M.passProg.length + 10) + 2
    let K := 2 ^ S₀ - 1
    maxRegVal regs0 ≤ K →
    WRunsAny (bottleneckSimBody M) x ip regs0 (M.eval hW x) ip (fun _ => True) K := by
  intro E maxPkt maxSteps S₀ K hK0
  have h2K : 2 ≤ K := by
    have : 4 ≤ 2 ^ S₀ := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have hpow3_K : ∀ m ≤ maxPkt + maxSteps + 2, 3 ^ m ≤ K := fun m hm => by
    have h1 : 3 ^ m < 2 ^ (2 * m + 1) := by
      calc 3 ^ m < 4 ^ m + 1 := Nat.lt_succ_of_le (Nat.pow_le_pow_left (by decide) m)
        _ ≤ 4 ^ m + 4 ^ m := by have := Nat.one_le_pow m 4 (by decide); omega
        _ = 2 ^ (2 * m + 1) := by rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← Nat.pow_mul, pow_succ]; ring
    have h2 : 2 ^ (2 * m + 1) ≤ 2 ^ S₀ := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have htwo_E_K : 2 ^ E ≤ K := by
    have : 2 ^ E < 2 ^ S₀ := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have hlin_K : ∀ a ≤ maxPkt + maxSteps + E + x.length + W + M.passProg.length + 10, a ≤ K := fun a ha => by
    have : a < 2 ^ a := Nat.lt_two_pow_self
    have : 2 ^ a < 2 ^ S₀ := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  unfold bottleneckSimBody
  -- 1. bRE := M.expBound x.length
  refine WRunsAny.seq_true (wPolyPowU_runs bRE bRN M.expC 2 (by decide) (by decide) (by decide)
    M.expD x ip K regs0 hK0 (fun j hj => by
      rw [hRN]
      have : M.expC * (x.length + 2) ^ j ≤ E :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hj)
      exact hlin_K _ (by omega)) (by rw [hRN]; exact hlin_K _ (by omega)))
    fun r1 ⟨hr1E, hr1p⟩ h1K => ?_
  rw [hRN] at hr1E
  have hr1N : r1 (uL bRN) = x.length := (hr1p bRN (by decide) (by decide)).trans hRN
  have hr1X : r1 (uL bRX) = wordToNatBE x := (hr1p bRX (by decide) (by decide)).trans hRX
  -- 2. bRLim := 2 ^ E
  refine WRunsAny.seq_true ((WRunsAny.of_runs (wConstU_runs bRLim 1 x ip r1)).mono
    (fun _ h => h) (max_le h1K (by omega))) fun r2 hr2 h2K' => ?_
  let ExpInv (i : ℕ) (u : Fin bmU → ℕ) : Prop :=
    u bRN = x.length ∧ u bRX = wordToNatBE x ∧ u bRE = E ∧ u bRLim = 2 ^ i
  refine WRunsAny.seq_true (WRunsAny.forLoopU_true bRI bRE 0
    (wCopyU bRAux bRLim ;; wAddU bRLim bRLim bRAux)
    (((wCopyU_nhs _ _).mono (by omega)).seq ((wAddU_nhs _ _ _).mono (by omega)))
    ExpInv h2K'
    ⟨by simp [Function.update, (by decide : bRN ≠ bRI), UserUpd_ne hr2 (by decide : bRN ≠ bRLim), hr1N],
     by simp [Function.update, (by decide : bRX ≠ bRI), UserUpd_ne hr2 (by decide : bRX ≠ bRLim), hr1X],
     by simp [Function.update, (by decide : bRE ≠ bRI), UserUpd_ne hr2 (by decide : bRE ≠ bRLim), hr1E, E,
       ClockedUniformBottleneckMachine.expBound],
     by simp [Function.update, (by decide : bRLim ≠ bRI), UserUpd_self hr2]⟩
    (fun i cur hilt hiEq hcurK ⟨hcN, hcX, hcE, hcL⟩ => by
      dsimp only [Function.comp_apply] at hcN hcX hcE hcL
      have hre2 : r2 (uL bRE) = E := (UserUpd_ne hr2 (by decide : bRE ≠ bRLim)).trans hr1E
      rw [hre2] at hilt
      refine WRunsAny.seq_true ((WRunsAny.of_runs (wCopyU_runs bRAux bRLim x ip cur)).mono
        (fun _ h => h) hcurK) fun c1 hc1 h1K'' => ?_
      have hfit2 : c1 (uL bRLim) + c1 (uL bRAux) ≤ K := by
        rw [UserUpd_ne hc1 (by decide : bRLim ≠ bRAux), UserUpd_self hc1, hcL, ← two_mul, ← pow_succ']
        exact le_trans (Nat.pow_le_pow_right (by decide) hilt) htwo_E_K
      refine (WRunsAny.of_runs (wAddU_runs bRLim bRLim bRAux x ip c1)).mono
        (fun c2 hc2 => ?_) (max_le h1K'' hfit2)
      refine ⟨⟨by simp [Function.update, (by decide : bRN ≠ bRI), UserUpd_ne hc2 (by decide : bRN ≠ bRLim),
          UserUpd_ne hc1 (by decide : bRN ≠ bRAux), hcN],
        by simp [Function.update, (by decide : bRX ≠ bRI), UserUpd_ne hc2 (by decide : bRX ≠ bRLim),
          UserUpd_ne hc1 (by decide : bRX ≠ bRAux), hcX],
        by simp [Function.update, (by decide : bRE ≠ bRI), UserUpd_ne hc2 (by decide : bRE ≠ bRLim),
          UserUpd_ne hc1 (by decide : bRE ≠ bRAux), hcE],
        by simp only [Function.update, (by decide : bRLim ≠ bRI), ↓reduceDIte, Function.comp_apply,
          UserUpd_self hc2, UserUpd_ne hc1 (by decide : bRLim ≠ bRAux), UserUpd_self hc1, hcL, pow_succ]
           omega⟩,
        (UserUpd_ne hc2 (by decide : bRI ≠ bRLim)).trans ((UserUpd_ne hc1 (by decide : bRI ≠ bRAux)).trans hiEq)⟩))
    fun r3 ⟨⟨hr3N, hr3X, hr3E, hr3L⟩, _⟩ h3K => ?_
  dsimp only [Function.comp_apply] at hr3N hr3X hr3E hr3L
  have hr2E : r2 (uL bRE) = E := (UserUpd_ne hr2 (by decide : bRE ≠ bRLim)).trans hr1E
  rw [hr2E] at hr3L
  -- 3. bRQ := M.init.val
  refine WRunsAny.seq_true ((WRunsAny.of_runs (wConstU_runs bRQ M.init.val x ip r3)).mono
    (fun _ h => h) (max_le h3K (hlin_K _ (by have := M.init.isLt; omega))))
    fun r4 hr4 h4K => ?_
  -- 4. Outer loop over t = 0 .. 2^E - 1
  let readBody : WProg (bmU + 12) :=
    .ifDec (uL bRHead) .skip (.inc (uL bRHead) ;; .inc (uL bRQ) ;; wDivMod3U bRRight bRHead bRRight)
  let outerBody : WProg (bmU + 12) :=
    wInitPacketTapeU ;;
    wCopyU bRTmp bRN ;; wAddU bRTmp bRTmp bRN ;; wAddU bRTmp bRTmp bRE ;;
    wAddU bRTmp bRTmp bRE ;; wAddU bRTmp bRTmp bRQ ;; .inc (uL bRTmp) ;; .inc (uL bRTmp) ;;
    wPolyPowU bRSteps bRTmp M.passCoeff 1 M.passDeg ;;
    wForLoopU bRI bRSteps 1 (wBMStepU M.passProg) ;;
    wConstU bRQ 0 ;; wConstU bRTmp W ;; wForLoopU bRI bRTmp 1 readBody
  have hStepN : NoHighScratch 11 (wForLoopU bRI bRSteps 1 (wBMStepU M.passProg)) :=
    wForLoopU_nhs _ _ 1 ((wBMStepU_nhs _).mono (by omega))
  have hReadN : NoHighScratch 11 (wForLoopU bRI bRTmp 1 readBody) :=
    wForLoopU_nhs _ _ 1 (fun i hi => by
      simp [readBody, WProg.writes, sL_ne_uL, wDivMod3U_nhs _ _ _ i (by omega)])
  have hIncN : ∀ r : Fin bmU, NoHighScratch 11 (.inc (uL r)) := fun _ _ _ => by
    simp [WProg.writes, sL_ne_uL]
  have hOuterN : NoHighScratch 11 outerBody :=
    (wInitPacketTapeU_nhs.mono (by omega)).seq (((wCopyU_nhs _ _).mono (by omega)).seq
      (((wAddU_nhs _ _ _).mono (by omega)).seq (((wAddU_nhs _ _ _).mono (by omega)).seq
      (((wAddU_nhs _ _ _).mono (by omega)).seq (((wAddU_nhs _ _ _).mono (by omega)).seq
      ((hIncN _).seq ((hIncN _).seq (((wPolyPowU_nhs _ _ _ _ _).mono (by omega)).seq
      (hStepN.seq (((wConstU_nhs _ _).mono (by omega)).seq
      (((wConstU_nhs _ _).mono (by omega)).seq hReadN)))))))))))
  let OutInv (t : ℕ) (u : Fin bmU → ℕ) : Prop :=
    u bRN = x.length ∧ u bRX = wordToNatBE x ∧ u bRE = E ∧ u bRLim = 2 ^ E ∧
    u bRQ = (M.runPasses hW x t).val
  have hr4L : r4 (uL bRLim) = 2 ^ E := (UserUpd_ne hr4 (by decide : bRLim ≠ bRQ)).trans hr3L
  refine WRunsAny.seq_true (WRunsAny.forLoopU_true bRT bRLim 2 outerBody hOuterN OutInv h4K
    ⟨by simp [Function.update, (by decide : bRN ≠ bRT), UserUpd_ne hr4 (by decide : bRN ≠ bRQ), hr3N],
     by simp [Function.update, (by decide : bRX ≠ bRT), UserUpd_ne hr4 (by decide : bRX ≠ bRQ), hr3X],
     by simp [Function.update, (by decide : bRE ≠ bRT), UserUpd_ne hr4 (by decide : bRE ≠ bRQ), hr3E],
     by simp [Function.update, (by decide : bRLim ≠ bRT), hr4L],
     by simp [Function.update, (by decide : bRQ ≠ bRT), UserUpd_self hr4,
       ClockedUniformBottleneckMachine.runPasses]⟩
    (fun t cur htLt htEq hcurK ⟨hcN, hcX, hcE, hcL, hcQ⟩ => by
      dsimp only [Function.comp_apply] at hcN hcX hcE hcL hcQ
      rw [hr4L] at htLt
      refine (bottleneckOuterBody_runs hW M hH x t ip K htLt cur hcurK hcN hcX hcE hcL htEq hcQ
        h2K hpow3_K hlin_K).mono (fun c6 ⟨h6N, h6X, h6E, h6Lim, h6Q, h6T⟩ => ?_) le_rfl
      exact ⟨⟨by simp [Function.update, (by decide : bRN ≠ bRT), h6N],
        by simp [Function.update, (by decide : bRX ≠ bRT), h6X],
        by simp [Function.update, (by decide : bRE ≠ bRT), h6E, E],
        by simp [Function.update, (by decide : bRLim ≠ bRT), h6Lim, E],
        by simp [Function.update, (by decide : bRQ ≠ bRT), h6Q]⟩, h6T⟩))
    fun r5 ⟨⟨_, _, _, _, hr5Q⟩, _⟩ h5K => ?_
  rw [hr4L] at hr5Q
  -- 5. Final acceptance switch
  refine wSwitchLocalU_runs bRQ W _ .fail x ip K r5 h5K fun r6 hr6 h6K => ?_
  have hqFin : r5 (uL bRQ) = (M.runPasses hW x (2 ^ E)).val := hr5Q
  have hltW : r5 (uL bRQ) < W := hqFin ▸ (M.runPasses hW x (2 ^ E)).isLt
  rw [ite_eq_left_iff.mpr fun h => absurd hltW h]
  simp only [hltW, ↓reduceDIte]
  have hfinEq : (⟨r5 (uL bRQ), hltW⟩ : Fin W) = M.runPasses hW x (2 ^ E) := Fin.ext hqFin
  rw [hfinEq]
  change WRunsAny (if M.eval hW x = true then .skip else .fail) x ip r6 (M.eval hW x) ip (fun _ => True) K
  cases M.eval hW x with
  | true => exact ⟨0, rfl, fun _ => rfl, fun _ => trivial, le_rfl, h6K⟩
  | false => exact ⟨0, rfl, (fun h => by cases h), (fun h => by cases h), le_rfl, h6K⟩

private theorem scanRawHeader_runs {R : ℕ} (rN rX rTmp : Fin R) (rejPC : ℕ)
    (hneNX : rN ≠ rX) (hneNT : rN ≠ rTmp) (hneXT : rX ≠ rTmp)
    (body : List (SRInstr R)) (x : Word) (S : ℕ) (hS : x.length + 1 ≤ S) :
    let full := scanRawHeader rN rX rTmp rejPC ++ body
    ∃ t : ℕ, SRRunsTo full x S t ⟨0, 0, fun _ => 0⟩
      ⟨11, x.length + 1, Function.update (Function.update (fun _ => 0) rN x.length) rX (wordToNatBE x)⟩ := by
  intro full
  have hhdr : ∀ idx < 11, full[idx]? = GetElem?.getElem? (scanRawHeader rN rX rTmp rejPC) idx := fun idx hlt => by
    dsimp only [full]; rw [List.getElem?_append_left (by simp [scanRawHeader]; omega)]
  have hsp0 : ∀ r, (fun _ : Fin R => 0) r < 2 ^ S := fun _ => Nat.two_pow_pos S
  have hstep0 : SRRunsTo full x S 1 ⟨0, 0, fun _ => 0⟩ ⟨1, 1, fun _ => 0⟩ := by
    have hat := hhdr 0 (by omega)
    have hmov : PNP.SHL65OfflineSpaceTMCore.moveInput x.length 0 .right = 1 := by
      simp [PNP.SHL65OfflineSpaceTMCore.moveInput]
    exact .step (Nat.zero_le _) hsp0 (by simp [srStep, hat, scanRawHeader, hmov])
      (.refl _ (by dsimp only; omega) hsp0)
  have hmul2 : ∀ (k a c ip : ℕ) (base : Fin R → ℕ),
      ip ≤ x.length + 1 → base rX = k → base rTmp = c → (∀ r, r ≠ rX → r ≠ rTmp → base r < 2 ^ S) →
      2 * k + c < 2 ^ S →
      ∃ t, SRRunsTo full x S t ⟨2, ip, base⟩
        ⟨5, ip, Function.update (Function.update base rX 0) rTmp (2 * k + c)⟩ := by
    intro k; induction k with
    | zero =>
      intro a c ip base hip hrx hrt hbo hfit
      have hat := hhdr 2 (by omega)
      have hupd : Function.update (Function.update base rX 0) rTmp (2 * 0 + c) = base := by
        funext r; by_cases h1 : r = rTmp
        · subst h1; simp [hrt]
        · by_cases h2 : r = rX
          · subst h2; simp [h1, hrx]
          · simp [Function.update, h1, h2]
      have hspB : ∀ r, base r < 2 ^ S := fun r => by
        by_cases h1 : r = rX
        · subst h1; omega
        · by_cases h2 : r = rTmp
          · subst h2; omega
          · exact hbo r h1 h2
      refine ⟨1, .step hip hspB (by simp [srStep, hat, scanRawHeader, hrx]; rfl) ?_⟩
      rw [hupd]; exact .refl _ hip hspB
    | succ k ih =>
      intro a c ip base hip hrx hrt hbo hfit
      have h2 := hhdr 2 (by omega); have h3 := hhdr 3 (by omega); have h4 := hhdr 4 (by omega)
      set b1 := Function.update base rX k
      set b2 := Function.update b1 rTmp (c + 1)
      set b3 := Function.update b2 rTmp (c + 2)
      have hspB : ∀ r, base r < 2 ^ S := fun r => by
        by_cases h1 : r = rX
        · subst h1; omega
        · by_cases h2 : r = rTmp
          · subst h2; omega
          · exact hbo r h1 h2
      have hsp1 : ∀ r, b1 r < 2 ^ S := fun r => by
        by_cases h1 : r = rX
        · subst h1; simp [b1]; omega
        · simp [b1, h1, hspB r]
      have hsp2 : ∀ r, b2 r < 2 ^ S := fun r => by
        by_cases h1 : r = rTmp
        · subst h1; simp [b2]; omega
        · simp [b2, h1, hsp1 r]
      have hsp3 : ∀ r, b3 r < 2 ^ S := fun r => by
        by_cases h1 : r = rTmp
        · subst h1; simp [b3]; omega
        · simp [b3, h1, hsp2 r]
      have h3steps : SRRunsTo full x S 3 ⟨2, ip, base⟩ ⟨2, ip, b3⟩ := by
        refine .step hip hspB (by simp [srStep, h2, scanRawHeader, hrx, b1]; rfl) ?_
        refine .step hip hsp1 (by simp [srStep, h3, scanRawHeader, b1, b2, hneXT.symm, hrt]; rfl) ?_
        exact .step hip hsp2 (by simp [srStep, h4, scanRawHeader, b2, b3]; rfl) (.refl _ hip hsp3)
      obtain ⟨t', ht'⟩ := ih a (c + 2) ip b3 hip (by simp [b3, b2, b1, hneXT])
        (by simp [b3]) (fun r hr1 hr2 => by simp [b3, b2, b1, hr1, hr2, hbo r hr1 hr2]) (by omega)
      have hEq : Function.update (Function.update b3 rX 0) rTmp (2 * k + (c + 2)) =
          Function.update (Function.update base rX 0) rTmp (2 * (k + 1) + c) := by
        funext r; by_cases h1 : r = rTmp
        · subst h1; simp; omega
        · by_cases h2 : r = rX
          · subst h2; simp [h1]
          · simp [Function.update, b3, b2, b1, h1, h2]
      rw [hEq] at ht'
      exact ⟨3 + t', h3steps.trans ht'⟩
  have hcopyBack : ∀ (k c ip : ℕ) (base : Fin R → ℕ),
      ip ≤ x.length + 1 → base rTmp = k → base rX = c → (∀ r, r ≠ rX → r ≠ rTmp → base r < 2 ^ S) →
      k + c < 2 ^ S →
      ∃ t, SRRunsTo full x S t ⟨5, ip, base⟩
        ⟨7, ip, Function.update (Function.update base rTmp 0) rX (k + c)⟩ := by
    intro k; induction k with
    | zero =>
      intro c ip base hip hrt hrx hbo hfit
      have h5 := hhdr 5 (by omega)
      have hupd : Function.update (Function.update base rTmp 0) rX (0 + c) = base := by
        funext r; by_cases h1 : r = rX
        · subst h1; simp [hrx]
        · by_cases h2 : r = rTmp
          · subst h2; simp [h1, hrt]
          · simp [Function.update, h1, h2]
      have hspB : ∀ r, base r < 2 ^ S := fun r => by
        by_cases h1 : r = rX
        · subst h1; omega
        · by_cases h2 : r = rTmp
          · subst h2; omega
          · exact hbo r h1 h2
      refine ⟨1, .step hip hspB (by simp [srStep, h5, scanRawHeader, hrt]; rfl) ?_⟩
      rw [hupd]; exact .refl _ hip hspB
    | succ k ih =>
      intro c ip base hip hrt hrx hbo hfit
      have h5 := hhdr 5 (by omega); have h6 := hhdr 6 (by omega)
      set b1 := Function.update base rTmp k
      set b2 := Function.update b1 rX (c + 1)
      have hspB : ∀ r, base r < 2 ^ S := fun r => by
        by_cases h1 : r = rX
        · subst h1; omega
        · by_cases h2 : r = rTmp
          · subst h2; omega
          · exact hbo r h1 h2
      have hsp1 : ∀ r, b1 r < 2 ^ S := fun r => by
        by_cases h1 : r = rTmp
        · subst h1; simp [b1]; omega
        · simp [b1, h1, hspB r]
      have hsp2 : ∀ r, b2 r < 2 ^ S := fun r => by
        by_cases h1 : r = rX
        · subst h1; simp [b2]; omega
        · simp [b2, h1, hsp1 r]
      have h2steps : SRRunsTo full x S 2 ⟨5, ip, base⟩ ⟨5, ip, b2⟩ := by
        refine .step hip hspB (by simp [srStep, h5, scanRawHeader, hrt, b1]; rfl) ?_
        exact .step hip hsp1 (by simp [srStep, h6, scanRawHeader, b1, b2, hneXT, hrx]) (.refl _ hip hsp2)
      obtain ⟨t', ht'⟩ := ih (c + 1) ip b2 hip (by simp [b2, b1, hneXT.symm])
        (by simp [b2]) (fun r hr1 hr2 => by simp [b2, b1, hr1, hr2, hbo r hr1 hr2]) (by omega)
      have hEq : Function.update (Function.update b2 rTmp 0) rX (k + (c + 1)) =
          Function.update (Function.update base rTmp 0) rX (k + 1 + c) := by
        funext r; by_cases h1 : r = rX
        · subst h1; simp; omega
        · by_cases h2 : r = rTmp
          · subst h2; simp [h1]
          · simp [Function.update, b2, b1, h1, h2]
      rw [hEq] at ht'
      exact ⟨2 + t', h2steps.trans ht'⟩
  let stAt (i : ℕ) : Fin R → ℕ :=
    Function.update (Function.update (fun _ => 0) rN i) rX (wordToNatBE (x.take i))
  have hspSt : ∀ i ≤ x.length, ∀ r, stAt i r < 2 ^ S := fun i hi r => by
    by_cases h1 : r = rX
    · subst h1; simp only [stAt, Function.update_self]
      have h1 := wordToNatBE_lt (x.take i)
      have h2 : (x.take i).length ≤ x.length := by simp
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
    · by_cases h2 : r = rN
      · subst h2; simp only [stAt, Function.update, h1, ↓reduceDIte]
        have : i < 2 ^ i := Nat.lt_two_pow_self
        exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))
      · simp [stAt, h1, h2, Nat.two_pow_pos S]
  have hscan : ∀ k ≤ x.length, ∃ t, SRRunsTo full x S t ⟨1, 1, stAt 0⟩ ⟨1, k + 1, stAt k⟩ := by
    intro k; induction k with
    | zero => intro _; exact ⟨0, .refl _ (by dsimp only; omega) (hspSt 0 (Nat.zero_le _))⟩
    | succ k ih =>
      intro hk
      obtain ⟨t0, ht0⟩ := ih (by omega)
      have hlt : k < x.length := by omega
      have hsym : PNP.SHL65OfflineSpaceTMCore.inputSymAt x (k + 1) = .sym (x[k]'hlt) := by
        simp [PNP.SHL65OfflineSpaceTMCore.inputSymAt, hlt]
      have h1 := hhdr 1 (by omega); have h7 := hhdr 7 (by omega)
      have h8 := hhdr 8 (by omega); have h9 := hhdr 9 (by omega); have h10 := hhdr 10 (by omega)
      have hip_k : k + 1 ≤ x.length + 1 := by omega
      have hip_k1 : k + 2 ≤ x.length + 1 := by omega
      have hs1 : SRRunsTo full x S 1 ⟨1, k + 1, stAt k⟩ ⟨2, k + 1, stAt k⟩ :=
        .step hip_k (hspSt k (by omega))
          (by cases hb : x[k]'hlt <;> simp [srStep, h1, scanRawHeader, hsym, hb])
          (.refl _ hip_k (hspSt k (by omega)))
      have h2w : 2 * wordToNatBE (x.take k) < 2 ^ S := by
        have hlt1 := wordToNatBE_lt (x.take k)
        have hlen : (x.take k).length = k := List.length_take_of_le (by omega)
        rw [hlen] at hlt1
        have hp : 2 ^ (k + 1) ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) (by omega)
        rw [pow_succ'] at hp; omega
      obtain ⟨tm, htm⟩ := hmul2 (wordToNatBE (x.take k)) 0 0 (k + 1) (stAt k) hip_k
        (by simp [stAt]) (by simp [stAt, hneXT.symm, hneNT.symm])
        (fun r _ _ => hspSt k (by omega) r) (by omega)
      set mReg := Function.update (Function.update (stAt k) rX 0) rTmp (2 * wordToNatBE (x.take k) + 0)
      obtain ⟨tc, htc⟩ := hcopyBack (2 * wordToNatBE (x.take k)) 0 (k + 1) mReg hip_k
        (by simp [mReg]) (by simp [mReg, hneXT])
        (fun r hr1 hr2 => by simp [mReg, hr1, hr2, hspSt k (by omega) r]) (by omega)
      set cReg := Function.update (Function.update mReg rTmp 0) rX (2 * wordToNatBE (x.take k) + 0)
      have hcReg_eq : cReg = Function.update (Function.update (fun _ => 0) rN k) rX
          (2 * wordToNatBE (x.take k)) := by
        funext r; by_cases h1' : r = rX
        · subst h1'; simp [cReg]
        · by_cases h2' : r = rTmp
          · subst h2'; simp [cReg, h1', hneNT.symm]
          · by_cases h3' : r = rN
            · subst h3'; simp [cReg, mReg, stAt, h1', h2']
            · simp [cReg, mReg, stAt, h1', h2', h3']
      have htake1 : x.take (k + 1) = x.take k ++ [x[k]'hlt] := List.take_succ_eq_append_getElem hlt
      have hval1 : wordToNatBE (x.take (k + 1)) =
          2 * wordToNatBE (x.take k) + (if x[k]'hlt then 1 else 0) := by
        rw [htake1, wordToNatBE_append_singleton]
      have hspC : ∀ r, cReg r < 2 ^ S := fun r => by
        rw [hcReg_eq]; by_cases h1' : r = rX
        · subst h1'; simp [h2w]
        · by_cases h2' : r = rN
          · subst h2'; simp only [Function.update, h1', ↓reduceDIte]
            exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega))
          · simp [h1', h2', Nat.two_pow_pos S]
      set r9 := Function.update (Function.update (fun _ => 0) rN k) rX (wordToNatBE (x.take (k + 1)))
      have hsp9 : ∀ r, r9 r < 2 ^ S := fun r => by
        by_cases h1' : r = rX
        · subst h1'; simp only [r9, Function.update_self]
          have := wordToNatBE_lt (x.take (k + 1))
          have hlen : (x.take (k + 1)).length = k + 1 := List.length_take_of_le (by omega)
          rw [hlen] at this; exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))
        · by_cases h2' : r = rN
          · subst h2'; simp only [r9, Function.update, h1', ↓reduceDIte]
            exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega))
          · simp [r9, h1', h2', Nat.two_pow_pos S]
      have hbit : ∃ tb, SRRunsTo full x S tb ⟨7, k + 1, cReg⟩ ⟨9, k + 1, r9⟩ := by
        cases hb : x[k]'hlt with
        | false =>
          have hEq : cReg = r9 := by dsimp only [r9]; rw [hcReg_eq, hval1, hb]; simp
          have hst7 : srStep full x ⟨7, k + 1, cReg⟩ = .next ⟨9, k + 1, r9⟩ := by
            simp [srStep, h7, scanRawHeader, hsym, hb, hEq]
          exact ⟨1, .step hip_k hspC hst7 (.refl _ hip_k hsp9)⟩
        | true =>
          have hEq : Function.update cReg rX (cReg rX + 1) = r9 := by
            funext r; dsimp only [r9]; rw [hcReg_eq, hval1, hb]
            by_cases h1' : r = rX
            · subst h1'; simp
            · simp [Function.update, h1']
          have hst7 : srStep full x ⟨7, k + 1, cReg⟩ = .next ⟨8, k + 1, cReg⟩ := by
            simp [srStep, h7, scanRawHeader, hsym, hb]
          have hst8 : srStep full x ⟨8, k + 1, cReg⟩ = .next ⟨9, k + 1, r9⟩ := by
            simp [srStep, h8, scanRawHeader, hEq]
          exact ⟨2, .step hip_k hspC hst7 (.step hip_k hspC hst8 (.refl _ hip_k hsp9))⟩
      obtain ⟨tb, htb⟩ := hbit
      have hupdN : Function.update r9 rN (r9 rN + 1) = stAt (k + 1) := by
        funext r; by_cases h1' : r = rX
        · subst h1'; simp [r9, stAt, hneNX.symm]
        · by_cases h2' : r = rN
          · subst h2'; simp [r9, stAt, hneNX]
          · simp [r9, stAt, h1', h2']
      have hmov : PNP.SHL65OfflineSpaceTMCore.moveInput x.length (k + 1) .right = k + 2 := by
        dsimp only [PNP.SHL65OfflineSpaceTMCore.moveInput]; omega
      have h910 : SRRunsTo full x S 2 ⟨9, k + 1, r9⟩ ⟨1, k + 2, stAt (k + 1)⟩ :=
        .step hip_k hsp9 (by simp [srStep, h9, scanRawHeader, hupdN]; rfl)
          (.step hip_k (hspSt (k + 1) hk) (by simp [srStep, h10, scanRawHeader, hmov])
            (.refl _ hip_k1 (hspSt (k + 1) hk)))
      exact ⟨_, (((ht0.trans hs1).trans htm).trans htc).trans (htb.trans h910)⟩
  obtain ⟨ts, hts⟩ := hscan x.length le_rfl
  have hst0 : stAt 0 = fun _ => 0 := by funext r; simp [stAt, wordToNatBE]
  rw [hst0] at hts
  have hfinSym : PNP.SHL65OfflineSpaceTMCore.inputSymAt x (x.length + 1) = .rightEnd := by
    simp [PNP.SHL65OfflineSpaceTMCore.inputSymAt]
  have h1 := hhdr 1 (by omega)
  have hstEnd : stAt x.length =
      Function.update (Function.update (fun _ => 0) rN x.length) rX (wordToNatBE x) := by
    simp [stAt]
  have hstExit : srStep full x ⟨1, x.length + 1, stAt x.length⟩ =
      .next ⟨11, x.length + 1, Function.update (Function.update (fun _ => 0) rN x.length) rX (wordToNatBE x)⟩ := by
    simp [srStep, h1, scanRawHeader, hfinSym, hstEnd]
  have hexit : SRRunsTo full x S 1 ⟨1, x.length + 1, stAt x.length⟩
      ⟨11, x.length + 1, Function.update (Function.update (fun _ => 0) rN x.length) rX (wordToNatBE x)⟩ := by
    refine .step le_rfl (hspSt x.length le_rfl) hstExit ?_
    rw [← hstEnd]; exact .refl _ le_rfl (hspSt x.length le_rfl)
  exact ⟨_, (hstep0.trans hts).trans hexit⟩

private theorem coeff_mul_pow_le_pow (c d n : ℕ) : c * (n + 2) ^ d ≤ (n + 2) ^ (c + d) := by
  have hc : c ≤ (n + 2) ^ c := by
    induction c with
    | zero => simp
    | succ c ih =>
      calc c + 1 ≤ (n + 2) ^ c + (n + 2) ^ c := by
            have := Nat.one_le_pow c (n + 2) (by omega); omega
        _ = 2 * (n + 2) ^ c := by ring
        _ ≤ (n + 2) * (n + 2) ^ c := Nat.mul_le_mul_right _ (by omega)
        _ = (n + 2) ^ (c + 1) := by rw [pow_succ']
  calc c * (n + 2) ^ d ≤ (n + 2) ^ c * (n + 2) ^ d := Nat.mul_le_mul_right _ hc
    _ = (n + 2) ^ (c + d) := (Nat.pow_add _ _ _).symm

/-- **Direction 1 (`clocked_cf91_bottleneck_subset_pspace`):** Every language decided by a clocked
width-`W` uniform bottleneck machine lies in `InClockedPSPACE` (decided by a deterministic
polynomial-space `CKS.TapeATM`). -/
theorem clocked_cf91_bottleneck_subset_pspace {W : ℕ} {L : List Bool → Bool}
    (h : InClockedUniformBottleneck W L) : InClockedPSPACE L := by
  obtain ⟨hW, M, hH, hEval⟩ := h
  let body := (bottleneckSimBody M).compile 11
  let rejPC := 11 + body.length + 1
  let full := scanRawHeader (uL bRN) (uL bRX) (uL bRTmp) rejPC ++ body ++ [.accept, .reject]
  have hNL_full : SRNoLeft full := fun ins hmem nxt => by
    simp only [full, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (h1 | h2) | (rfl | rfl)
    · exact scanRawHeader_noLeft _ _ _ _ ins h1 nxt
    · exact wProgPureArith_compile_noLeft _ 11 (bottleneckSimBody_pure M) ins h2 nxt
    · simp
    · simp
  let D1 : ℕ := (2 + 2 * M.expC + W + 2) + (M.expD + 1)
  let D2 : ℕ := M.passCoeff + (D1 + 1) * M.passDeg
  let D : ℕ := (2 * (4 + W + M.passProg.length + 10) + 4) + max D1 D2 + 2
  refine ⟨D, SRTMState (bmU + 12) full.length × Bool, TrackSym (bmU + 12),
    inferInstance, inferInstance, offlineTMToTapeATM (srToOfflineTM full),
    offlineTMToTapeATM_isDet _, fun x => ?_⟩
  let n := x.length
  let E := M.expBound n
  let maxPkt := 2 * n + 2 * E + W + 2
  let maxSteps := M.passCoeff * (maxPkt + 1) ^ M.passDeg
  let S₀ := 2 * (maxPkt + maxSteps + E + n + W + M.passProg.length + 10) + 2
  have hmp_le : maxPkt ≤ (n + 2) ^ D1 := by
    have h1 : 1 ≤ (n + 2) ^ (M.expD + 1) := Nat.one_le_pow _ _ (by omega)
    have hn1 : n ≤ (n + 2) ^ (M.expD + 1) := le_trans (by omega) (Nat.le_self_pow (by omega) (n + 2))
    have hE1 : E ≤ M.expC * (n + 2) ^ (M.expD + 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
    have hsum : maxPkt ≤ (2 + 2 * M.expC + W + 2) * (n + 2) ^ (M.expD + 1) := by
      dsimp only [maxPkt]; nlinarith
    exact le_trans hsum (coeff_mul_pow_le_pow _ _ n)
  have hms_le : maxSteps ≤ (n + 2) ^ D2 := by
    have h1 : 1 ≤ (n + 2) ^ D1 := Nat.one_le_pow _ _ (by omega)
    have hmp1 : maxPkt + 1 ≤ (n + 2) ^ (D1 + 1) := by
      calc maxPkt + 1 ≤ (n + 2) ^ D1 + (n + 2) ^ D1 := by omega
        _ = 2 * (n + 2) ^ D1 := by ring
        _ ≤ (n + 2) * (n + 2) ^ D1 := Nat.mul_le_mul_right _ (by omega)
        _ = (n + 2) ^ (D1 + 1) := by rw [pow_succ']
    calc maxSteps ≤ M.passCoeff * ((n + 2) ^ (D1 + 1)) ^ M.passDeg :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmp1 _)
      _ = M.passCoeff * (n + 2) ^ ((D1 + 1) * M.passDeg) := by rw [← Nat.pow_mul]
      _ ≤ (n + 2) ^ D2 := coeff_mul_pow_le_pow _ _ n
  have hS0_le : S₀ + 1 ≤ (n + 2) ^ D := by
    set Mpow := (n + 2) ^ max D1 D2
    have h1 : 1 ≤ Mpow := Nat.one_le_pow _ _ (by omega)
    have hmpM : maxPkt ≤ Mpow := le_trans hmp_le (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    have hmsM : maxSteps ≤ Mpow := le_trans hms_le (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
    have hEM : E ≤ Mpow := le_trans (by dsimp only [maxPkt]; omega) hmpM
    have hnM : n ≤ Mpow := le_trans (by dsimp only [maxPkt]; omega) hmpM
    have hlin : S₀ + 1 ≤ (2 * (4 + W + M.passProg.length + 10) + 4) * Mpow := by
      dsimp only [S₀]; nlinarith
    exact le_trans hlin (le_trans (coeff_mul_pow_le_pow _ _ n)
      (Nat.pow_le_pow_right (by omega) (by dsimp only [D]; omega)))
  let S : ℕ := (n + 2) ^ D - 1
  have hS_pos : 1 ≤ S + 1 := Nat.succ_pos S
  have hS_eq : S + 1 = (n + 2) ^ D := by
    have : 1 ≤ (n + 2) ^ D := Nat.one_le_pow _ _ (by omega)
    omega
  have hS0_S : S₀ ≤ S := by omega
  let regs0 : Fin (bmU + 12) → ℕ :=
    Function.update (Function.update (fun _ => 0) (uL bRN) n) (uL bRX) (wordToNatBE x)
  obtain ⟨tHdr, htHdr⟩ := scanRawHeader_runs (uL bRN) (uL bRX) (uL bRTmp) rejPC
    (uL_inj.ne (by decide)) (uL_inj.ne (by decide)) (uL_inj.ne (by decide))
    (body ++ [.accept, .reject]) x S (by dsimp only [S₀] at hS0_S; omega)
  have hfull_assoc : scanRawHeader (uL bRN) (uL bRX) (uL bRTmp) rejPC ++ (body ++ [.accept, .reject]) = full := by
    simp [full, List.append_assoc]
  rw [hfull_assoc] at htHdr
  have hK0 : maxRegVal regs0 ≤ 2 ^ S₀ - 1 := by
    rw [maxRegVal_le_iff]; intro r
    by_cases h1 : r = uL bRX
    · subst h1; simp only [regs0, Function.update_self]
      have hltX : wordToNatBE x < 2 ^ n := wordToNatBE_lt x
      have hltS : 2 ^ n < 2 ^ S₀ := Nat.pow_lt_pow_right (by decide) (by dsimp only [S₀, n]; omega)
      omega
    · by_cases h2 : r = uL bRN
      · subst h2; simp only [regs0, Function.update, h1, ↓reduceDIte]
        have hltN : n < 2 ^ n := Nat.lt_two_pow_self
        have hltS : 2 ^ n < 2 ^ S₀ := Nat.pow_lt_pow_right (by decide) (by dsimp only [S₀, n]; omega)
        omega
      · simp [regs0, h1, h2]
  obtain ⟨Sb, hBody⟩ := bottleneckSimBody_runs hW M hH x (n + 1) regs0
    (by simp [regs0, n]) (by simp [regs0]) hK0
  have hpk : ((bottleneckSimBody M).eval x (n + 1) regs0).peak < 2 ^ S := by
    have h1 : ((bottleneckSimBody M).eval x (n + 1) regs0).peak ≤ 2 ^ S₀ - 1 := hBody.peak_le
    have h2 : 2 ^ S₀ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hS0_S
    have h3 : 1 ≤ 2 ^ S₀ := Nat.one_le_pow _ _ (by decide)
    omega
  have hsub : ∀ i (hi : i < body.length), full[11 + i]? = some (body[i]'hi) := fun i hi => by
    have hlen1 : (scanRawHeader (uL bRN) (uL bRX) (uL bRTmp) rejPC).length = 11 := rfl
    have hlt1 : 11 + i < (scanRawHeader (uL bRN) (uL bRX) (uL bRTmp) rejPC ++ body).length := by
      rw [List.length_append, hlen1]; omega
    rw [List.getElem?_append_left hlt1, List.getElem?_append_right (by rw [hlen1]; omega)]
    simp [hlen1, List.getElem?_eq_getElem hi]
  have hruns := WProg.compile_runs full x S (bottleneckSimBody M) 11 (n + 1) regs0
    (bottleneckSimBody_wf M) hsub le_rfl hpk
  cases hok : ((bottleneckSimBody M).eval x (n + 1) regs0).ok with
  | true =>
    have hLx : L x = true := by rw [← hEval x, ← hBody.ok_eq, hok]
    obtain ⟨tB, _, hrunB⟩ := hruns.1 hok
    have hacc : srStep full x ⟨11 + body.length, ((bottleneckSimBody M).eval x (n + 1) regs0).inPos,
        ((bottleneckSimBody M).eval x (n + 1) regs0).regs⟩ = .acc := by
      have hat : full[11 + body.length]? = some .accept := by
        have hlen1 : (scanRawHeader (uL bRN) (uL bRX) (uL bRTmp) rejPC).length = 11 := rfl
        have hlen2 : (scanRawHeader (uL bRN) (uL bRX) (uL bRTmp) rejPC ++ body).length =
            11 + body.length := by rw [List.length_append, hlen1]
        rw [List.getElem?_append_right (by rw [hlen2]), hlen2, Nat.sub_self]; rfl
      simp [srStep, hat]
    obtain ⟨hHalt, hSp⟩ := srToOfflineTM_halts_and_space full x (acc := true) (htHdr.trans hrunB) hacc
    have hSim := offlineTMToTapeATM_simulates (srToOfflineTM full) (srToOfflineTM_step_noLeft hNL_full)
      x hS_pos hHalt hSp
    rw [hS_eq] at hSim
    exact ⟨hSim.1, hSim.2.1, by simp [hSim.2.2, hLx]⟩
  | false =>
    have hLx : L x = false := by rw [← hEval x, ← hBody.ok_eq, hok]
    obtain ⟨tB, _, cEnd, hrunB, hrej⟩ := hruns.2 hok
    obtain ⟨hHalt, hSp⟩ := srToOfflineTM_halts_and_space full x (acc := false) (htHdr.trans hrunB) hrej
    have hSim := offlineTMToTapeATM_simulates (srToOfflineTM full) (srToOfflineTM_step_noLeft hNL_full)
      x hS_pos hHalt hSp
    rw [hS_eq] at hSim
    exact ⟨hSim.1, hSim.2.1, by simp [hSim.2.2, hLx]⟩

end PNP.ClockedCF91BottleneckToPSpaceCore
