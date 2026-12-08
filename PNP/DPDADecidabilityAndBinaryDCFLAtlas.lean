/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BinaryDCFLSeparationAndLLHierarchyTheorem
import PNP.SenizerguesStirlingJancarDPDAEquivCore
import PNP.StearnsValiantDPDARegularityAndStrictDetCore
import PNP.Knuth65LRkDPDAEquivalenceTheorem
import PNP.Greib65RealTimePDATheorem
import PNP.GG69AFLExamplesAndSeparationTheorem
import PNP.Ogden68InherentAmbiguityTheorem
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# DPDA Decidability, Binary `DCFL ⊊ CFL` Separation, Closures, & Unified Chomsky–Barriers Atlas

This capstone module completes the deterministic pushdown automaton (`DPDA`) and deterministic
context-free language (`DCFL`) synthesis with **zero direct `Mathlib` imports** (all algebraic and
language-theoretic infrastructure is imported transitively through the `PNP.*` foundation):

1. **Bidirectional `KnuthDPDA ↔ atlas PDA` Equivalence, Totalization, Closures, & `StrictDet ⊆ DCFL`:**
   - Bridges normalized two-phase `KnuthDPDA` (`PNP.Knuth65LRkDPDAEquivalenceTheorem.IsDCFL`) and
     endmarker empty-stack deterministic `PDA` (`PNP.BinaryDCFL.IsDeterministicContextFree`) in both
     directions (`knuthDCFL_iff_atlasDCFL`).
   - Totalizes arbitrary endmarker DPDAs via `ε`-divergence stack summaries (`WillEpsLoop`,
     `loopTable`) to prove closure under complement (`dcfl_closed_complement`) and regular
     intersection (`dcfl_closed_inter_regular`), and proves `strictDet_subset_dcfl`
     (`StrictDet ⊆ DCFL`) from Harrison–Havel (1973, `doi:10.1016/s0022-0000(73)80008-x`).
2. **Strict One-Counter Hierarchy (`REG ⊊ OneCounter ⊊ DCFL`):**
   - Proves `L_anbn_oneCounter_not_regular` (`{0^n 1^n}` over `Fin 2`) and
     `L_wcwR_dcfl_not_oneCounter` (`{u ++ [2] ++ u.reverse}` over `Fin 3` via a linear
     counter-growth pigeonhole bound), packaged in `oneCounter_strict_hierarchy`.
3. **Prior-Art Deductions & `atlas-lean` Discharge:**
   - Explicitly credits and deducts `nielstron/langlib@54e073a8` (`StrictContextFree.lean` requiring
     `|Σ| ≥ 3`, `Complement.lean`, `Totalization.lean`, and `OneTurnDPDA` at `k = 1`) and
     `cslib-frontier` (`DPDA/Basic`, `DeterministicContextFree`).
   - Re-exports the binary (`Fin 2`, `|Σ| = 2`) discharge of `facebookresearch/atlas-lean`
     `WantedExt/TheoryOfComputation/DeterministicCFLSeparationWanted.lean` (`L44-L47`) from
     Ginsburg–Greibach (1966, `doi:10.1016/s0019-9958(66)80019-0`).
4. **Unified Peano-Free Atlas & Isolated `Peano`-Consistent Grand-Barrier Capstone:**
   - Unifies Ginsburg–Greibach (1966), Rosenkrantz–Stearns (1970, `doi:10.1016/s0019-9958(70)90446-8`),
     Sénizergues (2001, `doi:10.1016/s0304-3975(00)00285-1`), Stirling (2001,
     `doi:10.1016/s0304-3975(00)00389-3`; 2002, `doi:10.1007/3-540-45465-9_70`), Jančar (2012,
     `doi:10.1109/lics.2012.51`; 2014, `doi:10.1007/978-3-642-54830-7_1`), Jančar–Schmitz (2019,
     `doi:10.1109/lics.2019.8785848`), Stearns (1967, `doi:10.1016/s0019-9958(67)90591-8`),
     Valiant (1974, `doi:10.1016/s0019-9958(74)90839-0`; 1975, `doi:10.1145/321864.321865`), and
     Harrison–Havel (1973) with live Chomsky-hierarchy anchors (`Knuth65`, `Greib65`, `GG69`,
     `Ogden68`) and all four Peano-free complexity barriers, followed by a single isolated
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` grand-barrier capstone.
-/

namespace PNP.DPDADecidabilityAndBinaryDCFLAtlas

open PNP.BinaryDCFL
open PNP.Knuth65LRGrammarAndHandleCore
open PNP.Knuth65LRkDPDAHelpers
open PNP.Knuth65LRkDPDAEquivalenceTheorem
open PNP.StearnsValiantStrictDet
open PNP.SenizerguesStirlingJancarDPDAEquivCore
  (WillEpsLoop not_willEpsLoop_nil willEpsLoop_cons_iff willEpsLoop_false_of_accepting
   pdaDerivesN_trans pdaDerivesN_split_last pdaDerivesN_det_sub pdaDerivesN_det_split_to_empty
   runSteps_add atlasToKnuthDPDA atlasToKnuthDPDA_accepts_iff atlasDCFL_subset_knuthDCFL
   dpdaToDetFOG dpda_equiv_iff_detFOG_equiv checkFOProof checkFOProof_sound
   SimpleDetGrammar simpleDet_equiv_decidable BoolCircuit evalBoolCircuit cvpToDPDA constTrueDPDA
   cvp_eval_iff_dpda_equiv tower nfogChoice nfogBranch StrongBisim
   tower_vs_ackermann_separation)

/-! ## Section 1: `KnuthDPDA ↔ atlas PDA` Equivalence, Totalization, Closures, & `StrictDet ⊆ DCFL` -/
section KnuthForwardBridge

/-- Control states bridging a normalized `KnuthDPDA` into a standard `PDA (T ⊕ Unit)`. -/
inductive KnuthBridgeState (Q1 Q2 : Type) where | init | run (q : Q1 ⊕ Q2) | done
  deriving DecidableEq

-- `Fintype` instance for `KnuthBridgeState`.
instance instFintypeKnuthBridgeState {Q1 Q2 : Type} [Fintype Q1] [Fintype Q2] :
    Fintype (KnuthBridgeState Q1 Q2) :=
  Fintype.ofEquiv (Unit ⊕ (Q1 ⊕ Q2) ⊕ Unit)
    ⟨fun | .inl () => .init | .inr (.inl q) => .run q | .inr (.inr ()) => .done,
     fun | .init => .inl () | .run q => .inr (.inl q) | .done => .inr (.inr ()),
     fun | .inl () | .inr (.inl _) | .inr (.inr ()) => rfl, fun | .init | .run _ | .done => rfl⟩

/-- Decode a `PushOp Q Γ` into a singleton-or-empty `PDA` transition set over `Option Γ`. -/
def pushOpSet {α Q Γ : Type} (f : Q → α) : PushOp Q Γ → Finset (α × List (Option Γ))
  | .reject => ∅ | .pop q => {(f q, [])} | .push1 q Y => {(f q, [some Y])}
  | .push2 q Y Z => {(f q, [some Y, some Z])}

private theorem card_pushOpSet_le_one {α Q Γ : Type} (f : Q → α) (op : PushOp Q Γ) :
    (pushOpSet f op).card ≤ 1 := by cases op <;> simp [pushOpSet]

private def step1EpsOp {Q1 Q2 Γ T : Type} : Step1 Q1 Q2 Γ T → PushOp Q1 Γ
  | .epsPop q => .pop q | .epsPush1 q Y => .push1 q Y | .epsPush2 q Y Z => .push2 q Y Z | _ => .reject

private def step2ToOp {Q2 Γ : Type} : Step2 Q2 Γ → PushOp Q2 Γ
  | .reject => .reject | .epsPop q => .pop q | .epsPush1 q Y => .push1 q Y | .epsPush2 q Y Z => .push2 q Y Z

/-- Standard endmarker `PDA (T ⊕ Unit)` equivalent to a normalized `KnuthDPDA`. -/
def knuthBridgePDA {T : Type} [Fintype T] [DecidableEq T] (M : KnuthDPDA T) :
    PDA (T ⊕ Unit) (KnuthBridgeState M.Q1 M.Q2) (Option M.Γ) where
  start := .init
  startStack := none
  step st aOpt top := match st, aOpt, top with
    | .init, none, none => {(.run (.inl M.q0), [some M.Z0, none])}
    | .run (.inl p), none, some X => pushOpSet (.run ∘ .inl) (step1EpsOp (M.step1 p X))
    | .run (.inl p), some (.inl a), some X =>
        match M.step1 p X with | .read f _ => pushOpSet (.run ∘ .inl) (f a) | _ => ∅
    | .run (.inl p), some (.inr ()), some X =>
        match M.step1 p X with | .read _ g => pushOpSet (.run ∘ .inr) g | _ => ∅
    | .run (.inr p), none, some X => pushOpSet (.run ∘ .inr) (step2ToOp (M.step2 p X))
    | .run (.inr p), none, none => if p = M.qAcc then {(.done, [])} else ∅
    | _, _, _ => ∅

private theorem knuthBridgePDA_det {T : Type} [Fintype T] [DecidableEq T]
    (M : KnuthDPDA T) : (knuthBridgePDA M).IsDeterministic := by
  refine ⟨fun st top => ?_, fun st a top => ?_, fun st top hne a => ?_⟩
  · rcases st with _ | (p | p) | _ <;> cases top <;> simp only [knuthBridgePDA] <;>
      first | simp | (split_ifs <;> simp) | exact card_pushOpSet_le_one _ _
  · rcases st with _ | (p | p) | _ <;> cases a <;> cases top <;> simp only [knuthBridgePDA] <;> try simp
    all_goals (cases M.step1 p ‹M.Γ› <;> first | exact card_pushOpSet_le_one _ _ | simp)
  · rcases st with _ | (p | p) | _ <;> cases top <;> cases a <;>
      simp only [knuthBridgePDA] at hne ⊢ <;> try exact False.elim (Finset.not_nonempty_empty hne)
    · cases h1 : M.step1 p _ <;> simp [h1, step1EpsOp, pushOpSet] at hne ⊢
    · cases h1 : M.step1 p _ <;> simp [h1, step1EpsOp, pushOpSet] at hne ⊢

private theorem knuthBridgePDA_done_sound {T : Type} [Fintype T] [DecidableEq T] {M : KnuthDPDA T} :
    ∀ {n : ℕ} {inp : List (T ⊕ Unit)} {s : List (Option M.Γ)} {qf : KnuthBridgeState M.Q1 M.Q2},
      PDADerivesN (knuthBridgePDA M) n ⟨.done, inp, s⟩ ⟨qf, [], []⟩ → inp = [] ∧ s = []
  | 0, _, _, _, h0 => by cases h0; exact ⟨rfl, rfl⟩
  | _ + 1, _, _, _, h => by cases h with | succ h1 _ => cases h1 <;> simp [knuthBridgePDA] at *

private theorem knuthBridge_pushOp_sound {T Q : Type} [Fintype T] [DecidableEq T]
    (M : KnuthDPDA T) {f : Q → M.State} {st2 : KnuthBridgeState M.Q1 M.Q2}
    {pushed : List (Option M.Γ)} {op : PushOp Q M.Γ}
    (hm : (st2, pushed) ∈ pushOpSet (KnuthBridgeState.run ∘ f) op) :
    (∃ q, op = .pop q ∧ st2 = .run (f q) ∧ pushed = []) ∨
    (∃ q Y, op = .push1 q Y ∧ st2 = .run (f q) ∧ pushed = [some Y]) ∨
    (∃ q Y Z, op = .push2 q Y Z ∧ st2 = .run (f q) ∧ pushed = [some Y, some Z]) := by
  cases op with
  | reject => simp [pushOpSet] at hm
  | pop q => obtain ⟨rfl, rfl⟩ := Finset.mem_singleton.mp hm; exact Or.inl ⟨q, rfl, rfl, rfl⟩
  | push1 q Y => obtain ⟨rfl, rfl⟩ := Finset.mem_singleton.mp hm; exact Or.inr (Or.inl ⟨q, Y, rfl, rfl, rfl⟩)
  | push2 q Y Z => obtain ⟨rfl, rfl⟩ := Finset.mem_singleton.mp hm; exact Or.inr (Or.inr ⟨q, Y, Z, rfl, rfl, rfl⟩)

private theorem knuthBridgePDA_sound {T : Type} [Fintype T] [DecidableEq T] (M : KnuthDPDA T) :
    ∀ (n : ℕ) (q : M.State) (inp : List (T ⊕ Unit)) (s : List M.Γ) (qf : KnuthBridgeState M.Q1 M.Q2),
      PDADerivesN (knuthBridgePDA M) n ⟨.run q, inp, s.map some ++ [none]⟩ ⟨qf, [], []⟩ →
      match q with
      | .inl p => ∃ u : List T, inp = endMarkerEncode u ∧ ∃ m : ℕ, M.runSteps m ⟨.inl p, s, u⟩ = some M.acceptCfg
      | .inr p => inp = [] ∧ ∃ m : ℕ, M.runSteps m ⟨.inr p, s, []⟩ = some M.acceptCfg := by
  intro n; induction n with
  | zero =>
      intro q inp s qf h0
      generalize hc : (⟨.run q, inp, s.map some ++ [none]⟩ :
          PDAConfig (T ⊕ Unit) (KnuthBridgeState M.Q1 M.Q2) (Option M.Γ)) = c at h0
      cases h0; exfalso; have hs := congrArg PDAConfig.stack hc; simp at hs
  | succ k ih =>
      intro q inp s qf hn; cases hn with | succ h1 hrem => cases s with
      | nil => cases q with
        | inl p => cases h1 <;> simp [knuthBridgePDA] at *
        | inr p => cases h1 with
          | consume hm => simp [knuthBridgePDA] at hm
          | epsilon hm =>
              dsimp only [knuthBridgePDA] at hm; split_ifs at hm with hp
              · obtain ⟨rfl, rfl⟩ := Finset.mem_singleton.mp hm; subst hp
                exact ⟨(knuthBridgePDA_done_sound hrem).1, 0, rfl⟩
              · exact False.elim (Finset.notMem_empty _ hm)
      | cons X tail => cases q with
        | inl p => cases h1 with
          | epsilon hm =>
              dsimp only [knuthBridgePDA] at hm
              rcases knuthBridge_pushOp_sound M hm with
                ⟨q1, hop, rfl, rfl⟩ | ⟨q1, Y, hop, rfl, rfl⟩ | ⟨q1, Y, Z, hop, rfl, rfl⟩ <;>
              cases hstep : M.step1 p X <;> simp only [hstep, step1EpsOp] at hop <;> cases hop <;>
              [have hm' := ih (.inl q1) inp tail qf (by simpa using hrem);
               have hm' := ih (.inl q1) inp (Y :: tail) qf (by simpa using hrem);
               have hm' := ih (.inl q1) inp (Y :: Z :: tail) qf (by simpa using hrem)] <;>
              (rcases hm' with ⟨u, rfl, m, hm''⟩
               exact ⟨u, rfl, m + 1, by simp [KnuthDPDA.runSteps, KnuthDPDA.stepCfg, hstep, hm'']⟩)
          | @consume _ _ tok inp' _ _ _ hm =>
              dsimp only [knuthBridgePDA] at hm; cases hstep : M.step1 p X with
              | reject | epsPop _ | epsPush1 _ _ | epsPush2 _ _ _ =>
                  cases tok <;> simp only [hstep] at hm <;> exact False.elim (Finset.notMem_empty _ hm)
              | read onTerm onEnd => cases tok with
                | inl a =>
                    simp only [hstep] at hm
                    rcases knuthBridge_pushOp_sound M hm with
                      ⟨q1, hop, rfl, rfl⟩ | ⟨q1, Y, hop, rfl, rfl⟩ | ⟨q1, Y, Z, hop, rfl, rfl⟩ <;>
                    [have hm' := ih (.inl q1) inp' tail qf (by simpa using hrem);
                     have hm' := ih (.inl q1) inp' (Y :: tail) qf (by simpa using hrem);
                     have hm' := ih (.inl q1) inp' (Y :: Z :: tail) qf (by simpa using hrem)] <;>
                    (rcases hm' with ⟨u, rfl, m, hm''⟩
                     exact ⟨a :: u, rfl, m + 1, by simp [KnuthDPDA.runSteps, KnuthDPDA.stepCfg, hstep, hop, hm'']⟩)
                | inr u0 =>
                    cases u0; simp only [hstep] at hm
                    rcases knuthBridge_pushOp_sound M hm with
                      ⟨q1, hop, rfl, rfl⟩ | ⟨q1, Y, hop, rfl, rfl⟩ | ⟨q1, Y, Z, hop, rfl, rfl⟩ <;>
                    [have hm' := ih (.inr q1) inp' tail qf (by simpa using hrem);
                     have hm' := ih (.inr q1) inp' (Y :: tail) qf (by simpa using hrem);
                     have hm' := ih (.inr q1) inp' (Y :: Z :: tail) qf (by simpa using hrem)] <;>
                    (rcases hm' with ⟨rfl, m, hm''⟩
                     exact ⟨[], rfl, m + 1, by simp [KnuthDPDA.runSteps, KnuthDPDA.stepCfg, hstep, hop, hm'']⟩)
        | inr p => cases h1 with
          | consume hm => simp [knuthBridgePDA] at hm
          | epsilon hm =>
              dsimp only [knuthBridgePDA] at hm
              rcases knuthBridge_pushOp_sound M hm with
                ⟨q1, hop, rfl, rfl⟩ | ⟨q1, Y, hop, rfl, rfl⟩ | ⟨q1, Y, Z, hop, rfl, rfl⟩ <;>
              cases hstep : M.step2 p X <;> simp only [hstep, step2ToOp] at hop <;> cases hop <;>
              [have hm' := ih (.inr q1) inp tail qf (by simpa using hrem);
               have hm' := ih (.inr q1) inp (Y :: tail) qf (by simpa using hrem);
               have hm' := ih (.inr q1) inp (Y :: Z :: tail) qf (by simpa using hrem)] <;>
              (rcases hm' with ⟨rfl, m, hm''⟩
               exact ⟨rfl, m + 1, by simp [KnuthDPDA.runSteps, KnuthDPDA.stepCfg, hstep, hm'']⟩)

private def pushOpStack {Q Γ : Type} : PushOp Q Γ → List Γ → Option (Q × List Γ)
  | .reject, _ => none | .pop q, t => some (q, t)
  | .push1 q Y, t => some (q, Y :: t) | .push2 q Y Z, t => some (q, Y :: Z :: t)

private theorem pushOpSet_mem_of_pushOpStack {α Q Γ : Type} (f : Q → α)
    {op : PushOp Q Γ} {t : List Γ} {q' : Q} {s' : List Γ} (h : pushOpStack op t = some (q', s')) :
    ∃ pushed : List (Option Γ), (f q', pushed) ∈ pushOpSet f op ∧
      pushed ++ (t.map some ++ [none]) = s'.map some ++ [none] := by
  cases op <;> simp [pushOpStack, pushOpSet] at h ⊢ <;> obtain ⟨rfl, rfl⟩ := h <;> simp

private theorem knuthBridgePDA_complete {T : Type} [Fintype T] [DecidableEq T] (M : KnuthDPDA T) :
    ∀ (m : ℕ) (cfg : DPDAConfig M),
      (∀ p2 : M.Q2, cfg.state = .inr p2 → cfg.input = []) →
      M.runSteps m cfg = some M.acceptCfg →
      ∃ qf, PDADerives (knuthBridgePDA M)
        ⟨.run cfg.state, match cfg.state with
          | .inl _ => endMarkerEncode cfg.input | .inr _ => [], cfg.stack.map some ++ [none]⟩
        ⟨qf, [], []⟩ := by
  intro m; induction m with
  | zero =>
      intro cfg _ h0; simp only [KnuthDPDA.runSteps, Option.some.injEq] at h0; subst h0
      exact ⟨.done, .single (.epsilon (M := knuthBridgePDA M) (q' := .done) (s := []) (pushed := [])
        (by simp [knuthBridgePDA, KnuthDPDA.acceptCfg]))⟩
  | succ k ih =>
      intro ⟨st, stk, inp⟩ hinp hm; simp only [KnuthDPDA.runSteps] at hm
      cases stk with
      | nil => simp [KnuthDPDA.stepCfg] at hm
      | cons X tail => cases st with
        | inl p =>
            dsimp only [KnuthDPDA.stepCfg] at hm; cases hstep : M.step1 p X with
            | reject => simp [hstep] at hm
            | epsPop _ | epsPush1 _ _ | epsPush2 _ _ _ =>
                have hop : ∃ q' s', pushOpStack (step1EpsOp (M.step1 p X)) tail = some (q', s') ∧
                    M.runSteps k ⟨.inl q', s', inp⟩ = some M.acceptCfg := by
                  simp only [hstep] at hm ⊢; exact ⟨_, _, by simp [step1EpsOp, pushOpStack], hm⟩
                rcases hop with ⟨q', s', hpush, hrem⟩
                rcases pushOpSet_mem_of_pushOpStack
                  (fun q => (KnuthBridgeState.run (.inl q) : KnuthBridgeState M.Q1 M.Q2)) hpush with
                  ⟨pushed, hm', hstk⟩
                rcases ih ⟨.inl q', s', inp⟩ (fun _ h => by cases h) hrem with ⟨qf, df⟩
                have hst : PDAStep (knuthBridgePDA M)
                    ⟨.run (.inl p), endMarkerEncode inp, some X :: (tail.map some ++ [none])⟩
                    ⟨.run (.inl q'), endMarkerEncode inp, s'.map some ++ [none]⟩ :=
                  hstk ▸ .epsilon (M := knuthBridgePDA M) (q' := .run (.inl q'))
                    (s := tail.map some ++ [none]) (pushed := pushed) (by simp only [knuthBridgePDA]; exact hm')
                exact ⟨qf, .head hst df⟩
            | read onTerm onEnd => cases inp with
              | nil =>
                  simp only [hstep] at hm
                  have hop : ∃ q' s', pushOpStack onEnd tail = some (q', s') ∧
                      M.runSteps k ⟨.inr q', s', []⟩ = some M.acceptCfg := by
                    cases he : onEnd <;> simp only [he] at hm; · cases hm
                    all_goals exact ⟨_, _, by simp [pushOpStack], hm⟩
                  rcases hop with ⟨q', s', hpush, hrem⟩
                  rcases pushOpSet_mem_of_pushOpStack
                    (fun q => (KnuthBridgeState.run (.inr q) : KnuthBridgeState M.Q1 M.Q2)) hpush with
                    ⟨pushed, hm', hstk⟩
                  rcases ih ⟨.inr q', s', []⟩ (fun _ _ => rfl) hrem with ⟨qf, df⟩
                  have hst : PDAStep (knuthBridgePDA M)
                      ⟨.run (.inl p), [Sum.inr ()], some X :: (tail.map some ++ [none])⟩
                      ⟨.run (.inr q'), [], s'.map some ++ [none]⟩ :=
                    hstk ▸ .consume (M := knuthBridgePDA M) (q' := .run (.inr q'))
                      (w := []) (s := tail.map some ++ [none]) (pushed := pushed)
                      (by simp only [knuthBridgePDA, hstep]; exact hm')
                  exact ⟨qf, .head (by simpa [endMarkerEncode] using hst) df⟩
              | cons a inp' =>
                  simp only [hstep] at hm
                  have hop : ∃ q' s', pushOpStack (onTerm a) tail = some (q', s') ∧
                      M.runSteps k ⟨.inl q', s', inp'⟩ = some M.acceptCfg := by
                    cases ht : onTerm a <;> simp only [ht] at hm; · cases hm
                    all_goals exact ⟨_, _, by simp [pushOpStack], hm⟩
                  rcases hop with ⟨q', s', hpush, hrem⟩
                  rcases pushOpSet_mem_of_pushOpStack
                    (fun q => (KnuthBridgeState.run (.inl q) : KnuthBridgeState M.Q1 M.Q2)) hpush with
                    ⟨pushed, hm', hstk⟩
                  rcases ih ⟨.inl q', s', inp'⟩ (fun _ h => by cases h) hrem with ⟨qf, df⟩
                  have hst : PDAStep (knuthBridgePDA M)
                      ⟨.run (.inl p), Sum.inl a :: endMarkerEncode inp', some X :: (tail.map some ++ [none])⟩
                      ⟨.run (.inl q'), endMarkerEncode inp', s'.map some ++ [none]⟩ :=
                    hstk ▸ .consume (M := knuthBridgePDA M) (q' := .run (.inl q'))
                      (w := endMarkerEncode inp') (s := tail.map some ++ [none]) (pushed := pushed)
                      (by simp only [knuthBridgePDA, hstep]; exact hm')
                  exact ⟨qf, .head (by simpa [endMarkerEncode] using hst) df⟩
        | inr p =>
            obtain rfl := hinp p rfl; dsimp only [KnuthDPDA.stepCfg] at hm
            have hop : ∃ q' s', pushOpStack (step2ToOp (M.step2 p X)) tail = some (q', s') ∧
                M.runSteps k ⟨.inr q', s', []⟩ = some M.acceptCfg := by
              cases hstep : M.step2 p X <;> simp only [hstep] at hm; · cases hm
              all_goals exact ⟨_, _, by simp [step2ToOp, pushOpStack], hm⟩
            rcases hop with ⟨q', s', hpush, hrem⟩
            rcases pushOpSet_mem_of_pushOpStack
              (fun q => (KnuthBridgeState.run (.inr q) : KnuthBridgeState M.Q1 M.Q2)) hpush with
              ⟨pushed, hm', hstk⟩
            rcases ih ⟨.inr q', s', []⟩ (fun _ _ => rfl) hrem with ⟨qf, df⟩
            have hst : PDAStep (knuthBridgePDA M) ⟨.run (.inr p), [], some X :: (tail.map some ++ [none])⟩
                ⟨.run (.inr q'), [], s'.map some ++ [none]⟩ :=
              hstk ▸ .epsilon (M := knuthBridgePDA M) (q' := .run (.inr q'))
                (s := tail.map some ++ [none]) (pushed := pushed) (by simp only [knuthBridgePDA]; exact hm')
            exact ⟨qf, .head hst df⟩

/-- Forward equivalence: every normalized `Knuth65.IsDCFL` language is `IsDeterministicContextFree`. -/
theorem knuthDCFL_subset_atlasDCFL {T : Type} [Fintype T] [DecidableEq T]
    {L : Language T} (hL : IsDCFL L) : IsDeterministicContextFree L := by
  rcases hL with ⟨M, rfl⟩; let M' := knuthBridgePDA M
  refine ⟨KnuthBridgeState M.Q1 M.Q2, Option M.Γ, inferInstance, inferInstance, M',
    knuthBridgePDA_det M, ⟨Finset.univ, fun _ _ _ hx => False.elim (hx (Finset.mem_univ _))⟩, ?_⟩
  ext z; change z ∈ M'.accepts ↔ z ∈ (fun u : List T => endMarkerEncode u) '' M.language; constructor
  · rintro ⟨qf, hder⟩; rcases (pdaDerives_iff_exists_n M').mp hder with ⟨n, hn⟩
    cases n with | zero => cases hn | succ m => cases hn with | succ h1 hrem => cases h1 with
      | epsilon hm =>
          dsimp only [M', knuthBridgePDA] at hm; obtain ⟨rfl, rfl⟩ := Finset.mem_singleton.mp hm
          rcases knuthBridgePDA_sound M m (.inl M.q0) z [M.Z0] qf (by simpa using hrem) with ⟨u, rfl, k, hk⟩
          exact ⟨u, ⟨k, hk⟩, rfl⟩
      | consume hm => simp [M', knuthBridgePDA] at hm
  · rintro ⟨u, ⟨k, hk⟩, rfl⟩
    have hinit : PDAStep M' ⟨.init, endMarkerEncode u, [none]⟩
        ⟨.run (.inl M.q0), endMarkerEncode u, [M.Z0].map some ++ [none]⟩ := by
      simpa using (PDAStep.epsilon (M := M') (s := []) (pushed := [some M.Z0, none])
        (by simp [M', knuthBridgePDA]))
    rcases knuthBridgePDA_complete M k (M.initCfg u) (fun _ h => by cases h) hk with ⟨qf, df⟩
    exact ⟨qf, .head hinit df⟩

end KnuthForwardBridge

/-! ### Totalization via `ε`-Divergence Stack Summaries, Complementation, & Regular Intersection -/
section TotalizationAndClosures

/-- Boolean table recording which states diverge on `ε`-moves over stack `s`. -/
noncomputable def loopTable {α σ Γ : Type} (M : PDA α σ Γ) (s : List Γ) : σ → Bool :=
  fun q => @decide (WillEpsLoop M q s) (Classical.propDecidable _)

/-- One-symbol recurrence updating the `ε`-divergence table when pushing `γ` above `tbl`. -/
noncomputable def updateLoopTable {α σ Γ : Type} (M : PDA α σ Γ) (γ : Γ) (tbl : σ → Bool) :
    σ → Bool :=
  fun q => @decide
    ((∃ r, PDADerives M ⟨q, [], [γ]⟩ ⟨r, [], []⟩ ∧ tbl r = true) ∨ WillEpsLoop M q [γ])
    (Classical.propDecidable _)


private theorem loopTable_nil {α σ Γ : Type} (M : PDA α σ Γ) :
    loopTable M [] = fun _ => false := by funext q; simp [loopTable, not_willEpsLoop_nil]


private theorem loopTable_cons {α σ Γ : Type} {M : PDA α σ Γ} (hdet : M.IsDeterministic)
    (γ : Γ) (s : List Γ) : loopTable M (γ :: s) = updateLoopTable M γ (loopTable M s) := by
  funext q; simp only [loopTable, updateLoopTable]
  exact decide_eq_decide.mpr (by simpa [decide_eq_true_iff] using willEpsLoop_cons_iff hdet q γ s)

/-- Iterated `updateLoopTable` along a stack prefix. -/
noncomputable def foldLoopTable {α σ Γ : Type} (M : PDA α σ Γ) : List Γ → (σ → Bool) → (σ → Bool)
  | [], tbl => tbl
  | γ :: rest, tbl => updateLoopTable M γ (foldLoopTable M rest tbl)

private theorem foldLoopTable_eq {α σ Γ : Type} {M : PDA α σ Γ} (hdet : M.IsDeterministic) :
    ∀ (p s : List Γ), foldLoopTable M p (loopTable M s) = loopTable M (p ++ s)
  | [], _ => rfl
  | γ :: rest, s => by simp only [foldLoopTable, List.cons_append, loopTable_cons hdet, foldLoopTable_eq hdet rest s]

/-- Annotate each pushed symbol with the `ε`-divergence table of the stack below it. -/
noncomputable def annotatePush {α σ Γ : Type} (M : PDA α σ Γ) :
    List Γ → (σ → Bool) → List (Option (Γ × (σ → Bool)))
  | [], _ => []
  | γ :: rest, tbl => some (γ, foldLoopTable M rest tbl) :: annotatePush M rest tbl

/-- Annotated stack with bottom sentinel `none` for totalized simulation of `M`. -/
noncomputable def annotateStack {α σ Γ : Type} (M : PDA α σ Γ) (s : List Γ) :
    List (Option (Γ × (σ → Bool))) :=
  annotatePush M s (fun _ => false) ++ [none]

private theorem annotatePush_append {α σ Γ : Type} {M : PDA α σ Γ} (hdet : M.IsDeterministic) :
    ∀ (p s : List Γ), annotatePush M p (loopTable M s) ++ annotateStack M s = annotateStack M (p ++ s)
  | [], _ => rfl
  | γ :: rest, s => by
      simp only [annotatePush, annotateStack, List.cons_append, List.cons.injEq]
      exact ⟨by rw [foldLoopTable_eq hdet rest s, ← loopTable_nil M, foldLoopTable_eq hdet (rest ++ s) [],
          List.append_nil], by simpa [annotateStack] using annotatePush_append hdet rest s⟩

private theorem annotateStack_cons {α σ Γ : Type} {M : PDA α σ Γ} (hdet : M.IsDeterministic)
    (γ : Γ) (s : List Γ) :
    annotateStack M (γ :: s) = some (γ, loopTable M s) :: annotateStack M s := by
  have h := annotatePush_append hdet [γ] s
  simpa [annotatePush, foldLoopTable] using h.symm

/-- Control states for the totalized complement DPDA `compPDA`. -/
inductive CompState (σ : Type) where | init | sim (q : σ) | afterEnd (q : σ) | sink | acceptDrain | done
  deriving DecidableEq

-- `Fintype` instance for `CompState`.
instance instFintypeCompState {σ : Type} [Fintype σ] : Fintype (CompState σ) :=
  Fintype.ofEquiv (Unit ⊕ σ ⊕ σ ⊕ Unit ⊕ Unit ⊕ Unit)
    ⟨fun | .inl () => .init | .inr (.inl q) => .sim q | .inr (.inr (.inl q)) => .afterEnd q
         | .inr (.inr (.inr (.inl ()))) => .sink | .inr (.inr (.inr (.inr (.inl ())))) => .acceptDrain
         | .inr (.inr (.inr (.inr (.inr ())))) => .done,
     fun | .init => .inl () | .sim q => .inr (.inl q) | .afterEnd q => .inr (.inr (.inl q))
         | .sink => .inr (.inr (.inr (.inl ()))) | .acceptDrain => .inr (.inr (.inr (.inr (.inl ()))))
         | .done => .inr (.inr (.inr (.inr (.inr ())))),
     fun | .inl () | .inr (.inl _) | .inr (.inr (.inl _)) | .inr (.inr (.inr (.inl ())))
         | .inr (.inr (.inr (.inr (.inl ())))) | .inr (.inr (.inr (.inr (.inr ())))) => rfl,
     fun | .init | .sim _ | .afterEnd _ | .sink | .acceptDrain | .done => rfl⟩

/-- Totalized complement DPDA accepting `endMarkerEncode '' Lᶜ` for any deterministic `PDA` `M`
accepting `endMarkerEncode '' L` (deducting `nielstron/langlib` `Complement.lean`/`Totalization.lean`
and bridging into endmarker empty-stack `IsDeterministicContextFree`). -/
noncomputable def compPDA {T σ Γ : Type} (M : PDA (T ⊕ Unit) σ Γ) :
    PDA (T ⊕ Unit) (CompState σ) (Option (Γ × (σ → Bool))) where
  start := .init
  startStack := none
  step st aOpt top := match st, aOpt, top with
    | .init, none, none => {(.sim M.start, [some (M.startStack, fun _ => false), none])}
    | .sim q, none, some (γ, tbl) =>
        if updateLoopTable M γ tbl q = true then {(.sink, [some (γ, tbl)])}
        else if h : (M.step q none γ).Nonempty then
          {(.sim h.choose.1, annotatePush M h.choose.2 tbl)}
        else ∅
    | .sim _, none, none => {(.sink, [none])}
    | .sim q, some (.inl a), some (γ, tbl) =>
        if updateLoopTable M γ tbl q = false ∧ ¬ (M.step q none γ).Nonempty then
          if h : (M.step q (some (.inl a)) γ).Nonempty then
            {(.sim h.choose.1, annotatePush M h.choose.2 tbl)}
          else {(.sink, [some (γ, tbl)])}
        else ∅
    | .sim q, some (.inr ()), some (γ, tbl) =>
        if updateLoopTable M γ tbl q = false ∧ ¬ (M.step q none γ).Nonempty then
          if h : (M.step q (some (.inr ())) γ).Nonempty then
            {(.afterEnd h.choose.1, annotatePush M h.choose.2 tbl)}
          else {(.acceptDrain, [some (γ, tbl)])}
        else ∅
    | .afterEnd q, none, some (γ, tbl) =>
        if updateLoopTable M γ tbl q = true then {(.acceptDrain, [some (γ, tbl)])}
        else if h : (M.step q none γ).Nonempty then
          {(.afterEnd h.choose.1, annotatePush M h.choose.2 tbl)}
        else {(.acceptDrain, [some (γ, tbl)])}
    | .sink, some (.inl _), top => {(.sink, [top])}
    | .sink, some (.inr ()), top => {(.acceptDrain, [top])}
    | .acceptDrain, none, some _ => {(.acceptDrain, [])}
    | .acceptDrain, none, none => {(.done, [])}
    | _, _, _ => ∅

private theorem compPDA_det {T σ Γ : Type} (M : PDA (T ⊕ Unit) σ Γ) :
    (compPDA M).IsDeterministic := by
  refine ⟨fun st top => ?_, fun st a top => ?_, fun st top hne a => ?_⟩
  · cases st <;> cases top <;> simp only [compPDA] <;> try simp
    all_goals (split_ifs <;> simp)
  · cases st <;> cases a <;> cases top <;> simp only [compPDA] <;> try simp
    all_goals (split_ifs <;> simp)
  · cases st <;> cases top <;> cases a <;> simp only [compPDA] at hne ⊢ <;>
      try exact False.elim (Finset.not_nonempty_empty hne)
    · split_ifs at hne ⊢ with h1 h2 <;> simp_all
    · split_ifs at hne ⊢ with h1 h2 <;> simp_all

private theorem compPDA_acceptDrain_accepts {T σ Γ : Type} (M : PDA (T ⊕ Unit) σ Γ) :
    ∀ (s : List (Γ × (σ → Bool))),
      PDADerives (compPDA M) ⟨.acceptDrain, [], s.map some ++ [none]⟩ ⟨.done, [], []⟩
  | [] => .single (by simpa using (PDAStep.epsilon (M := compPDA M) (s := []) (pushed := []) (by simp [compPDA])))
  | x :: xs =>
      .head (by simpa using (PDAStep.epsilon (M := compPDA M) (γ := some x) (s := xs.map some ++ [none])
        (pushed := []) (by simp [compPDA]))) (compPDA_acceptDrain_accepts M xs)

private theorem compPDA_annotateStack_map {T σ Γ : Type} (M : PDA (T ⊕ Unit) σ Γ) (s : List Γ) :
    ∃ l : List (Γ × (σ → Bool)), annotateStack M s = l.map some ++ [none] := by
  induction s with
  | nil => exact ⟨[], rfl⟩
  | cons γ rest ih =>
      rcases ih with ⟨l, hl⟩
      exact ⟨(γ, foldLoopTable M rest (fun _ => false)) :: l, by
        simpa [annotateStack, annotatePush] using congrArg (some (γ, foldLoopTable M rest (fun _ => false)) :: ·) hl⟩

private theorem compPDA_sink_accepts {T σ Γ : Type} (M : PDA (T ⊕ Unit) σ Γ) :
    ∀ (w : List T) (top : Option (Γ × (σ → Bool))) (s : List (Option (Γ × (σ → Bool)))),
      (∃ l : List (Γ × (σ → Bool)), top :: s = l.map some ++ [none]) →
      PDADerives (compPDA M) ⟨.sink, endMarkerEncode w, top :: s⟩ ⟨.done, [], []⟩
  | [], top, s, ⟨l, hl⟩ => by
      have h1 : PDAStep (compPDA M) ⟨.sink, [Sum.inr ()], top :: s⟩ ⟨.acceptDrain, [], top :: s⟩ := by
        simpa using PDAStep.consume (M := compPDA M) (q := .sink) (q' := .acceptDrain) (a := .inr ())
          (w := []) (γ := top) (s := s) (pushed := [top]) (by simp [compPDA])
      exact .head (by simpa [endMarkerEncode] using h1) (hl ▸ compPDA_acceptDrain_accepts M l)
  | a :: ws, top, s, hl => by
      have h1 : PDAStep (compPDA M) ⟨.sink, Sum.inl a :: endMarkerEncode ws, top :: s⟩
          ⟨.sink, endMarkerEncode ws, top :: s⟩ := by
        simpa using PDAStep.consume (M := compPDA M) (q := .sink) (q' := .sink) (a := .inl a)
          (w := endMarkerEncode ws) (γ := top) (s := s) (pushed := [top]) (by simp [compPDA])
      exact .head (by simpa [endMarkerEncode] using h1) (compPDA_sink_accepts M ws top s hl)


private theorem compPDA_simulates_M {T σ Γ : Type} {M : PDA (T ⊕ Unit) σ Γ}
    (hdet : M.IsDeterministic) :
    ∀ {n : ℕ} {q qf : σ} {inp : List (T ⊕ Unit)} {s : List Γ},
      PDADerivesN M n ⟨q, inp, s⟩ ⟨qf, [], []⟩ →
      (∀ u : List T, inp = endMarkerEncode u →
        PDADerives (compPDA M) ⟨.sim q, endMarkerEncode u, annotateStack M s⟩
          ⟨.afterEnd qf, [], [none]⟩) ∧
      (inp = [] →
        PDADerives (compPDA M) ⟨.afterEnd q, [], annotateStack M s⟩
          ⟨.afterEnd qf, [], [none]⟩) := by
  intro n; induction n with
  | zero =>
      intro q qf inp s h0; cases h0; constructor
      · intro u hu; exfalso; have hlen := congrArg List.length hu; simp [endMarkerEncode] at hlen
      · intro _; exact .refl
  | succ k ih =>
      intro q qf inp s hn
      have hnotloop : ¬ WillEpsLoop M q s :=
        willEpsLoop_false_of_accepting hdet ((pdaDerives_iff_exists_n M).mpr ⟨k + 1, hn⟩)
      cases hn with | succ hstep hrem => cases hstep with
      | @epsilon _ q' _ γ s' pushed hm =>
          have htbl : updateLoopTable M γ (loopTable M s') q = false := by
            rw [← loopTable_cons hdet]; simp [loopTable, hnotloop]
          have hne : (M.step q none γ).Nonempty := ⟨(q', pushed), hm⟩
          have hch : hne.choose = (q', pushed) := Finset.card_le_one.mp (hdet.1 q γ) _ hne.choose_spec _ hm
          have h1 : hne.choose.1 = q' := congrArg Prod.fst hch
          have h2 : hne.choose.2 = pushed := congrArg Prod.snd hch
          rcases ih hrem with ⟨ih1, ih2⟩; constructor
          · intro u hu; subst hu
            have hst : PDAStep (compPDA M)
                ⟨.sim q, endMarkerEncode u, some (γ, loopTable M s') :: annotateStack M s'⟩
                ⟨.sim q', endMarkerEncode u, annotatePush M pushed (loopTable M s') ++ annotateStack M s'⟩ :=
              .epsilon (by simp [compPDA, htbl, hne, h1, h2])
            rw [annotateStack_cons hdet]
            exact .head hst (by rw [annotatePush_append hdet]; exact ih1 u rfl)
          · intro hinp; subst hinp
            have hst : PDAStep (compPDA M)
                ⟨.afterEnd q, [], some (γ, loopTable M s') :: annotateStack M s'⟩
                ⟨.afterEnd q', [], annotatePush M pushed (loopTable M s') ++ annotateStack M s'⟩ :=
              .epsilon (by simp [compPDA, htbl, hne, h1, h2])
            rw [annotateStack_cons hdet]
            exact .head hst (by rw [annotatePush_append hdet]; exact ih2 rfl)
      | @consume _ q' tok inp' γ s' pushed hm =>
          have htbl : updateLoopTable M γ (loopTable M s') q = false := by
            rw [← loopTable_cons hdet]; simp [loopTable, hnotloop]
          have hnoEps : ¬ (M.step q none γ).Nonempty := fun hne => by
            rw [hdet.2.2 q γ hne tok] at hm; exact Finset.notMem_empty _ hm
          have hne : (M.step q (some tok) γ).Nonempty := ⟨(q', pushed), hm⟩
          have hch : hne.choose = (q', pushed) := Finset.card_le_one.mp (hdet.2.1 q tok γ) _ hne.choose_spec _ hm
          have h1 : hne.choose.1 = q' := congrArg Prod.fst hch
          have h2 : hne.choose.2 = pushed := congrArg Prod.snd hch
          rcases ih hrem with ⟨ih1, ih2⟩; constructor
          · intro u hu; cases u with
            | nil =>
                simp only [endMarkerEncode, List.map_nil, List.nil_append, List.cons.injEq] at hu
                obtain ⟨rfl, rfl⟩ := hu
                have hst : PDAStep (compPDA M)
                    ⟨.sim q, [Sum.inr ()], some (γ, loopTable M s') :: annotateStack M s'⟩
                    ⟨.afterEnd q', [], annotatePush M pushed (loopTable M s') ++ annotateStack M s'⟩ :=
                  .consume (by simp [compPDA, htbl, hnoEps, hne, h1, h2])
                rw [annotateStack_cons hdet]
                exact .head (by simpa [endMarkerEncode] using hst) (by rw [annotatePush_append hdet]; exact ih2 rfl)
            | cons a u' =>
                simp only [endMarkerEncode, List.map_cons, List.cons_append, List.cons.injEq] at hu
                obtain ⟨rfl, rfl⟩ := hu
                have hst : PDAStep (compPDA M)
                    ⟨.sim q, Sum.inl a :: endMarkerEncode u', some (γ, loopTable M s') :: annotateStack M s'⟩
                    ⟨.sim q', endMarkerEncode u', annotatePush M pushed (loopTable M s') ++ annotateStack M s'⟩ :=
                  .consume (by simp [compPDA, htbl, hnoEps, hne, h1, h2])
                rw [annotateStack_cons hdet]
                exact .head (by simpa [endMarkerEncode] using hst) (by rw [annotatePush_append hdet]; exact ih1 u' rfl)
          · intro hnil; cases hnil

private theorem compPDA_afterEnd_none_stuck {T σ Γ : Type} (M : PDA (T ⊕ Unit) σ Γ) (q : σ)
    {c' : PDAConfig (T ⊕ Unit) (CompState σ) (Option (Γ × (σ → Bool)))}
    (hd : PDADerives (compPDA M) ⟨.afterEnd q, [], [none]⟩ c') : c' = ⟨.afterEnd q, [], [none]⟩ := by
  generalize hc : PDAConfig.mk (CompState.afterEnd q) ([] : List (T ⊕ Unit))
    ([none] : List (Option (Γ × (σ → Bool)))) = c at hd
  cases Relation.ReflTransGen.cases_head hd with
  | inl heq => subst heq; rfl
  | inr h => rcases h with ⟨c₁, hs, _⟩; rw [← hc] at hs; (cases hs; simp [compPDA] at *)

private theorem compPDA_only_endMarker {T σ Γ : Type} (M : PDA (T ⊕ Unit) σ Γ) :
    ∀ {n : ℕ} {st qf : CompState σ} {z : List (T ⊕ Unit)} {s : List (Option (Γ × (σ → Bool)))},
      PDADerivesN (compPDA M) n ⟨st, z, s⟩ ⟨qf, [], []⟩ →
      (none ∈ s → match st with
        | .init | .sim _ | .sink => ∃ w : List T, z = endMarkerEncode w
        | .afterEnd _ | .acceptDrain | .done => z = []) ∧
      (match st with | .afterEnd _ | .acceptDrain | .done => z = [] | _ => True) := by
  intro n; induction n with
  | zero =>
      intro st qf z s h0; cases h0
      exact ⟨fun hm => by simp at hm, by cases st <;> trivial⟩
  | succ k ih =>
      intro st qf z s hn; cases hn with | succ hst hrem =>
      have ih' := ih hrem
      cases st with
      | init => cases hst with
        | epsilon hm =>
            dsimp only [compPDA] at hm; cases ‹Option _› with
            | some _ => simp at hm
            | none => obtain ⟨rfl, rfl⟩ := Finset.mem_singleton.mp hm
                      exact ⟨fun _ => ih'.1 (by simp), trivial⟩
        | consume hm => cases ‹Option _› <;> simp [compPDA] at hm
      | done => cases hst <;> simp [compPDA] at *
      | acceptDrain => cases hst with
        | epsilon hm =>
            dsimp only [compPDA] at hm; cases ‹Option _› <;>
            (obtain ⟨rfl, rfl⟩ := Finset.mem_singleton.mp hm; exact ⟨fun _ => ih'.2, ih'.2⟩)
        | consume hm => simp [compPDA] at hm
      | afterEnd q => cases hst with
        | epsilon hm =>
            dsimp only [compPDA] at hm; cases ‹Option _› with
            | none => simp at hm
            | some x =>
                rcases x with ⟨γ, tbl⟩; dsimp only at hm
                split_ifs at hm <;> (obtain ⟨rfl, rfl⟩ := Finset.mem_singleton.mp hm; exact ⟨fun _ => ih'.2, ih'.2⟩)
        | consume hm => simp [compPDA] at hm
      | sink => cases hst with
        | epsilon hm => simp [compPDA] at hm
        | @consume _ _ tok _ top s' _ hm => cases tok with
          | inl a =>
              dsimp only [compPDA] at hm; obtain ⟨rfl, rfl⟩ := Finset.mem_singleton.mp hm
              exact ⟨fun hm0 => by rcases ih'.1 (by simpa using hm0) with ⟨w, rfl⟩; exact ⟨a :: w, rfl⟩, trivial⟩
          | inr u0 =>
              cases u0; dsimp only [compPDA] at hm; obtain ⟨rfl, rfl⟩ := Finset.mem_singleton.mp hm
              have hz : _ = [] := ih'.2; dsimp only at hz; exact ⟨fun _ => ⟨[], by rw [hz]; rfl⟩, trivial⟩
      | sim q => cases hst with
        | @epsilon _ _ _ top s' _ hm =>
            dsimp only [compPDA] at hm; cases top with
            | none => obtain ⟨rfl, rfl⟩ := Finset.mem_singleton.mp hm
                      exact ⟨fun _ => ih'.1 (by simp), trivial⟩
            | some x =>
                rcases x with ⟨γ, tbl⟩; dsimp only at hm; split_ifs at hm with h1 h2
                · obtain ⟨rfl, rfl⟩ := Finset.mem_singleton.mp hm
                  exact ⟨fun hm0 => ih'.1 (by simpa using hm0), trivial⟩
                · obtain ⟨rfl, rfl⟩ := Finset.mem_singleton.mp hm
                  exact ⟨fun hm0 => by
                    have htail : none ∈ s' := by simpa using hm0
                    exact ih'.1 (List.mem_append_right _ htail), trivial⟩
                · exact False.elim (Finset.notMem_empty _ hm)
        | @consume _ _ tok _ top s' _ hm => cases tok with
          | inl a =>
              dsimp only [compPDA] at hm; cases top with
              | none => simp at hm
              | some x =>
                  rcases x with ⟨γ, tbl⟩; dsimp only at hm; split_ifs at hm with h1 h2
                  · obtain ⟨rfl, rfl⟩ := Finset.mem_singleton.mp hm
                    exact ⟨fun hm0 => by
                      have htail : none ∈ s' := by simpa using hm0
                      rcases ih'.1 (List.mem_append_right _ htail) with ⟨w, rfl⟩
                      exact ⟨a :: w, rfl⟩, trivial⟩
                  · obtain ⟨rfl, rfl⟩ := Finset.mem_singleton.mp hm
                    exact ⟨fun hm0 => by
                      rcases ih'.1 (by simpa using hm0) with ⟨w, rfl⟩
                      exact ⟨a :: w, rfl⟩, trivial⟩
                  · exact False.elim (Finset.notMem_empty _ hm)
          | inr u0 =>
              cases u0; dsimp only [compPDA] at hm; cases top with
              | none => simp at hm
              | some x =>
                  rcases x with ⟨γ, tbl⟩; dsimp only at hm; split_ifs at hm with h1 h2
                  · obtain ⟨rfl, rfl⟩ := Finset.mem_singleton.mp hm
                    have hz : _ = [] := ih'.2; dsimp only at hz; exact ⟨fun _ => ⟨[], by rw [hz]; rfl⟩, trivial⟩
                  · obtain ⟨rfl, rfl⟩ := Finset.mem_singleton.mp hm
                    have hz : _ = [] := ih'.2; dsimp only at hz; exact ⟨fun _ => ⟨[], by rw [hz]; rfl⟩, trivial⟩
                  · exact False.elim (Finset.notMem_empty _ hm)

private theorem compPDA_eps_chase_afterEnd {T σ Γ : Type} {M : PDA (T ⊕ Unit) σ Γ}
    (hdet : M.IsDeterministic) :
    ∀ (n : ℕ) (q : σ) (s : List Γ),
      ((∃ r, PDADerivesN M n ⟨q, [], s⟩ ⟨r, [], []⟩) ∨
       (∃ r γ' t', PDADerivesN M n ⟨q, [], s⟩ ⟨r, [], γ' :: t'⟩ ∧ M.step r none γ' = ∅)) →
      (∃ r, PDADerives M ⟨q, [], s⟩ ⟨r, [], []⟩) ∨
      PDADerives (compPDA M) ⟨.afterEnd q, [], annotateStack M s⟩ ⟨.done, [], []⟩ := by
  intro n; induction n with
  | zero =>
      intro q s h; rcases h with ⟨r, h0⟩ | ⟨r, γ', t', h0, hst0⟩
      · cases h0; exact Or.inl ⟨q, .refl⟩
      · cases h0; right
        have hnotloop : ¬ WillEpsLoop M q (γ' :: t') := fun hl => hl.2 ⟨q, γ', t', .refl, hst0⟩
        have htbl : updateLoopTable M γ' (loopTable M t') q = false := by
          rw [← loopTable_cons hdet]; simp [loopTable, hnotloop]
        have hnoEps : ¬ (M.step q none γ').Nonempty := by simp [hst0]
        rcases compPDA_annotateStack_map M (γ' :: t') with ⟨l, hl⟩
        have h1 : PDAStep (compPDA M)
            ⟨.afterEnd q, [], some (γ', loopTable M t') :: annotateStack M t'⟩
            ⟨.acceptDrain, [], some (γ', loopTable M t') :: annotateStack M t'⟩ := by
          simpa using PDAStep.epsilon (M := compPDA M) (q := .afterEnd q) (q' := .acceptDrain)
            (w := []) (γ := some (γ', loopTable M t')) (s := annotateStack M t')
            (pushed := [some (γ', loopTable M t')]) (by simp [compPDA, htbl, hnoEps])
        rw [annotateStack_cons hdet]
        exact .head h1 (by rw [← annotateStack_cons hdet, hl]; exact compPDA_acceptDrain_accepts M l)
  | succ k ih =>
      intro q s h
      have hnotloop : ¬ WillEpsLoop M q s := by
        rcases h with ⟨r, hn⟩ | ⟨r, γ', t', hn, h0⟩
        · exact fun hl => hl.1 ⟨r, (pdaDerives_iff_exists_n M).mpr ⟨k + 1, hn⟩⟩
        · exact fun hl => hl.2 ⟨r, γ', t', (pdaDerives_iff_exists_n M).mpr ⟨k + 1, hn⟩, h0⟩
      rcases h with ⟨r, hn⟩ | ⟨r, γ', t', hn, h0⟩
      · exact Or.inl ⟨r, (pdaDerives_iff_exists_n M).mpr ⟨k + 1, hn⟩⟩
      · cases hn with | succ hstep hrem => cases hstep with
        | @epsilon _ q' _ γ s' pushed hm =>
            have htbl : updateLoopTable M γ (loopTable M s') q = false := by
              rw [← loopTable_cons hdet]; simp [loopTable, hnotloop]
            have hne : (M.step q none γ).Nonempty := ⟨(q', pushed), hm⟩
            have hch : hne.choose = (q', pushed) := Finset.card_le_one.mp (hdet.1 q γ) _ hne.choose_spec _ hm
            have h1 : hne.choose.1 = q' := congrArg Prod.fst hch
            have h2 : hne.choose.2 = pushed := congrArg Prod.snd hch
            rcases ih q' (pushed ++ s') (Or.inr ⟨r, γ', t', hrem, h0⟩) with ⟨r', dr'⟩ | dacc
            · exact Or.inl ⟨r', .head (.epsilon hm) dr'⟩
            · right
              have hst : PDAStep (compPDA M)
                  ⟨.afterEnd q, [], some (γ, loopTable M s') :: annotateStack M s'⟩
                  ⟨.afterEnd q', [], annotatePush M pushed (loopTable M s') ++ annotateStack M s'⟩ :=
                .epsilon (by simp [compPDA, htbl, hne, h1, h2])
              rw [annotateStack_cons hdet]
              exact .head hst (by rw [annotatePush_append hdet]; exact dacc)

private theorem compPDA_afterEnd_complete {T σ Γ : Type} {M : PDA (T ⊕ Unit) σ Γ}
    (hdet : M.IsDeterministic) (q : σ) (s : List Γ) :
    (∃ r, PDADerives M ⟨q, [], s⟩ ⟨r, [], []⟩) ∨
    PDADerives (compPDA M) ⟨.afterEnd q, [], annotateStack M s⟩ ⟨.done, [], []⟩ := by
  by_cases hloop : WillEpsLoop M q s
  · cases s with
    | nil => exact False.elim (not_willEpsLoop_nil M q hloop)
    | cons γ s' =>
        right
        have htbl : updateLoopTable M γ (loopTable M s') q = true := by
          rw [← loopTable_cons hdet]; simp [loopTable, hloop]
        rcases compPDA_annotateStack_map M (γ :: s') with ⟨l, hl⟩
        have h1 : PDAStep (compPDA M)
            ⟨.afterEnd q, [], some (γ, loopTable M s') :: annotateStack M s'⟩
            ⟨.acceptDrain, [], some (γ, loopTable M s') :: annotateStack M s'⟩ := by
          simpa using PDAStep.epsilon (M := compPDA M) (q := .afterEnd q) (q' := .acceptDrain)
            (w := []) (γ := some (γ, loopTable M s')) (s := annotateStack M s')
            (pushed := [some (γ, loopTable M s')]) (by simp [compPDA, htbl])
        rw [annotateStack_cons hdet]
        exact .head h1 (by rw [← annotateStack_cons hdet, hl]; exact compPDA_acceptDrain_accepts M l)
  · have hex : (∃ r, PDADerives M ⟨q, [], s⟩ ⟨r, [], []⟩) ∨
        (∃ r γ' t', PDADerives M ⟨q, [], s⟩ ⟨r, [], γ' :: t'⟩ ∧ M.step r none γ' = ∅) := by
      unfold WillEpsLoop at hloop; tauto
    rcases hex with ⟨r, dr⟩ | ⟨r, γ', t', dr, h0⟩
    · exact Or.inl ⟨r, dr⟩
    · rcases (pdaDerives_iff_exists_n M).mp dr with ⟨n, hn⟩
      exact compPDA_eps_chase_afterEnd hdet n q s (Or.inr ⟨r, γ', t', hn, h0⟩)

private theorem compPDA_eps_chase_sim {T σ Γ : Type} {M : PDA (T ⊕ Unit) σ Γ}
    (hdet : M.IsDeterministic) (w : List T) :
    ∀ (n : ℕ) (q : σ) (s : List Γ),
      ((∃ r, PDADerivesN M n ⟨q, [], s⟩ ⟨r, [], []⟩) ∨
       (∃ r γ' t', PDADerivesN M n ⟨q, [], s⟩ ⟨r, [], γ' :: t'⟩ ∧ M.step r none γ' = ∅)) →
      (∃ r γ' t', PDADerives M ⟨q, [], s⟩ ⟨r, [], γ' :: t'⟩ ∧ M.step r none γ' = ∅ ∧
        PDADerives (compPDA M) ⟨.sim q, endMarkerEncode w, annotateStack M s⟩
          ⟨.sim r, endMarkerEncode w, annotateStack M (γ' :: t')⟩) ∨
      PDADerives (compPDA M) ⟨.sim q, endMarkerEncode w, annotateStack M s⟩ ⟨.done, [], []⟩ := by
  intro n; induction n with
  | zero =>
      intro q s h; rcases h with ⟨r, h0⟩ | ⟨r, γ', t', h0, hst0⟩
      · cases h0; right
        have h1 : PDAStep (compPDA M) ⟨.sim q, endMarkerEncode w, [none]⟩
            ⟨.sink, endMarkerEncode w, [none]⟩ := by
          simpa using PDAStep.epsilon (M := compPDA M) (q := .sim q) (q' := .sink)
            (w := endMarkerEncode w) (γ := none) (s := []) (pushed := [none]) (by simp [compPDA])
        exact .head h1 (compPDA_sink_accepts M w none [] ⟨[], rfl⟩)
      · cases h0; exact Or.inl ⟨q, γ', t', .refl, hst0, .refl⟩
  | succ k ih =>
      intro q s h
      have hnotloop : ¬ WillEpsLoop M q s := by
        rcases h with ⟨r, hn⟩ | ⟨r, γ', t', hn, h0⟩
        · exact fun hl => hl.1 ⟨r, (pdaDerives_iff_exists_n M).mpr ⟨k + 1, hn⟩⟩
        · exact fun hl => hl.2 ⟨r, γ', t', (pdaDerives_iff_exists_n M).mpr ⟨k + 1, hn⟩, h0⟩
      have hstep_ex : ∃ q' γ s' pushed, s = γ :: s' ∧ (q', pushed) ∈ M.step q none γ ∧
          ((∃ r, PDADerivesN M k ⟨q', [], pushed ++ s'⟩ ⟨r, [], []⟩) ∨
           (∃ r γ' t', PDADerivesN M k ⟨q', [], pushed ++ s'⟩ ⟨r, [], γ' :: t'⟩ ∧ M.step r none γ' = ∅)) := by
        rcases h with ⟨r, hn⟩ | ⟨r, γ', t', hn, h0⟩
        · cases hn with | succ hst hrem => cases hst with
          | epsilon hm => exact ⟨_, _, _, _, rfl, hm, Or.inl ⟨r, hrem⟩⟩
        · cases hn with | succ hst hrem => cases hst with
          | epsilon hm => exact ⟨_, _, _, _, rfl, hm, Or.inr ⟨r, γ', t', hrem, h0⟩⟩
      rcases hstep_ex with ⟨q', γ, s', pushed, rfl, hm, hrem⟩
      have htbl : updateLoopTable M γ (loopTable M s') q = false := by
        rw [← loopTable_cons hdet]; simp [loopTable, hnotloop]
      have hne : (M.step q none γ).Nonempty := ⟨(q', pushed), hm⟩
      have hch : hne.choose = (q', pushed) := Finset.card_le_one.mp (hdet.1 q γ) _ hne.choose_spec _ hm
      have h1 : hne.choose.1 = q' := congrArg Prod.fst hch
      have h2 : hne.choose.2 = pushed := congrArg Prod.snd hch
      have hst : PDAStep (compPDA M)
          ⟨.sim q, endMarkerEncode w, some (γ, loopTable M s') :: annotateStack M s'⟩
          ⟨.sim q', endMarkerEncode w, annotatePush M pushed (loopTable M s') ++ annotateStack M s'⟩ :=
        .epsilon (by simp [compPDA, htbl, hne, h1, h2])
      rw [annotateStack_cons hdet]
      rcases ih q' (pushed ++ s') hrem with ⟨r, γ', t', dr, h0, dc⟩ | dacc
      · exact Or.inl ⟨r, γ', t', .head (.epsilon hm) dr, h0, .head hst (by rw [annotatePush_append hdet]; exact dc)⟩
      · exact Or.inr (.head hst (by rw [annotatePush_append hdet]; exact dacc))

private theorem compPDA_sim_to_ready {T σ Γ : Type} {M : PDA (T ⊕ Unit) σ Γ}
    (hdet : M.IsDeterministic) (w : List T) (q : σ) (s : List Γ) :
    (∃ r γ' t', PDADerives M ⟨q, [], s⟩ ⟨r, [], γ' :: t'⟩ ∧ M.step r none γ' = ∅ ∧
      PDADerives (compPDA M) ⟨.sim q, endMarkerEncode w, annotateStack M s⟩
        ⟨.sim r, endMarkerEncode w, annotateStack M (γ' :: t')⟩) ∨
    PDADerives (compPDA M) ⟨.sim q, endMarkerEncode w, annotateStack M s⟩ ⟨.done, [], []⟩ := by
  by_cases hloop : WillEpsLoop M q s
  · cases s with
    | nil => exact False.elim (not_willEpsLoop_nil M q hloop)
    | cons γ s' =>
        right
        have htbl : updateLoopTable M γ (loopTable M s') q = true := by
          rw [← loopTable_cons hdet]; simp [loopTable, hloop]
        rcases compPDA_annotateStack_map M (γ :: s') with ⟨l, hl⟩
        have h1 : PDAStep (compPDA M)
            ⟨.sim q, endMarkerEncode w, some (γ, loopTable M s') :: annotateStack M s'⟩
            ⟨.sink, endMarkerEncode w, some (γ, loopTable M s') :: annotateStack M s'⟩ := by
          simpa using PDAStep.epsilon (M := compPDA M) (q := .sim q) (q' := .sink)
            (w := endMarkerEncode w) (γ := some (γ, loopTable M s')) (s := annotateStack M s')
            (pushed := [some (γ, loopTable M s')]) (by simp [compPDA, htbl])
        rw [annotateStack_cons hdet]
        exact .head h1 (compPDA_sink_accepts M w _ _ (by rw [← annotateStack_cons hdet]; exact ⟨l, hl⟩))
  · have hex : (∃ r, PDADerives M ⟨q, [], s⟩ ⟨r, [], []⟩) ∨
        (∃ r γ' t', PDADerives M ⟨q, [], s⟩ ⟨r, [], γ' :: t'⟩ ∧ M.step r none γ' = ∅) := by
      unfold WillEpsLoop at hloop; tauto
    rcases hex with ⟨r, dr⟩ | ⟨r, γ', t', dr, h0⟩
    · rcases (pdaDerives_iff_exists_n M).mp dr with ⟨n, hn⟩
      exact compPDA_eps_chase_sim hdet w n q s (Or.inl ⟨r, hn⟩)
    · rcases (pdaDerives_iff_exists_n M).mp dr with ⟨n, hn⟩
      exact compPDA_eps_chase_sim hdet w n q s (Or.inr ⟨r, γ', t', hn, h0⟩)

private theorem compPDA_sim_complete {T σ Γ : Type} {M : PDA (T ⊕ Unit) σ Γ}
    (hdet : M.IsDeterministic) :
    ∀ (w : List T) (q : σ) (s : List Γ),
      (∃ r, PDADerives M ⟨q, endMarkerEncode w, s⟩ ⟨r, [], []⟩) ∨
      PDADerives (compPDA M) ⟨.sim q, endMarkerEncode w, annotateStack M s⟩ ⟨.done, [], []⟩ := by
  intro w; induction w with
  | nil =>
      intro q s
      rcases compPDA_sim_to_ready hdet [] q s with ⟨r, γ', t', dr, h0, dc⟩ | dacc
      · have hnotloop' : ¬ WillEpsLoop M r (γ' :: t') := fun hl => hl.2 ⟨r, γ', t', .refl, h0⟩
        have htbl' : updateLoopTable M γ' (loopTable M t') r = false := by
          rw [← loopTable_cons hdet]; simp [loopTable, hnotloop']
        have hnoEps' : ¬ (M.step r none γ').Nonempty := by simp [h0]
        by_cases hne : (M.step r (some (.inr ())) γ').Nonempty
        · have hsp := hne.choose_spec
          have hst : PDAStep (compPDA M)
              ⟨.sim r, [Sum.inr ()], some (γ', loopTable M t') :: annotateStack M t'⟩
              ⟨.afterEnd hne.choose.1, [], annotatePush M hne.choose.2 (loopTable M t') ++ annotateStack M t'⟩ :=
            .consume (by simp [compPDA, htbl', hnoEps', hne])
          rcases compPDA_afterEnd_complete hdet hne.choose.1 (hne.choose.2 ++ t') with ⟨rf, drf⟩ | dacc'
          · exact Or.inl ⟨rf, (pdaDerives_eps_add_input (endMarkerEncode []) dr).trans
              (.head (by simpa [endMarkerEncode] using
                (PDAStep.consume (M := M) (w := []) (s := t')
                  (show (hne.choose.1, hne.choose.2) ∈ M.step r (some (.inr ())) γ' from hsp))) drf)⟩
          · right; refine dc.trans ?_
            rw [annotateStack_cons hdet]
            exact .head (by simpa [endMarkerEncode] using hst) (by rw [annotatePush_append hdet]; exact dacc')
        · right; refine dc.trans ?_
          rcases compPDA_annotateStack_map M (γ' :: t') with ⟨l, hl⟩
          have hst : PDAStep (compPDA M)
              ⟨.sim r, [Sum.inr ()], some (γ', loopTable M t') :: annotateStack M t'⟩
              ⟨.acceptDrain, [], some (γ', loopTable M t') :: annotateStack M t'⟩ := by
            simpa using PDAStep.consume (M := compPDA M) (q := .sim r) (q' := .acceptDrain)
              (a := .inr ()) (w := []) (γ := some (γ', loopTable M t')) (s := annotateStack M t')
              (pushed := [some (γ', loopTable M t')]) (by simp [compPDA, htbl', hnoEps', hne])
          rw [annotateStack_cons hdet]
          exact .head (by simpa [endMarkerEncode] using hst)
            (by rw [← annotateStack_cons hdet, hl]; exact compPDA_acceptDrain_accepts M l)
      · exact Or.inr dacc
  | cons a ws ih =>
      intro q s
      rcases compPDA_sim_to_ready hdet (a :: ws) q s with ⟨r, γ', t', dr, h0, dc⟩ | dacc
      · have hnotloop' : ¬ WillEpsLoop M r (γ' :: t') := fun hl => hl.2 ⟨r, γ', t', .refl, h0⟩
        have htbl' : updateLoopTable M γ' (loopTable M t') r = false := by
          rw [← loopTable_cons hdet]; simp [loopTable, hnotloop']
        have hnoEps' : ¬ (M.step r none γ').Nonempty := by simp [h0]
        by_cases hne : (M.step r (some (.inl a)) γ').Nonempty
        · have hsp := hne.choose_spec
          have hst : PDAStep (compPDA M)
              ⟨.sim r, Sum.inl a :: endMarkerEncode ws, some (γ', loopTable M t') :: annotateStack M t'⟩
              ⟨.sim hne.choose.1, endMarkerEncode ws,
                annotatePush M hne.choose.2 (loopTable M t') ++ annotateStack M t'⟩ :=
            .consume (by simp [compPDA, htbl', hnoEps', hne])
          rcases ih hne.choose.1 (hne.choose.2 ++ t') with ⟨rf, drf⟩ | dacc'
          · exact Or.inl ⟨rf, (pdaDerives_eps_add_input (endMarkerEncode (a :: ws)) dr).trans
              (.head (by simpa [endMarkerEncode] using
                (PDAStep.consume (M := M) (w := endMarkerEncode ws) (s := t')
                  (show (hne.choose.1, hne.choose.2) ∈ M.step r (some (.inl a)) γ' from hsp))) drf)⟩
          · right; refine dc.trans ?_
            rw [annotateStack_cons hdet]
            exact .head (by simpa [endMarkerEncode] using hst) (by rw [annotatePush_append hdet]; exact dacc')
        · right; refine dc.trans ?_
          rcases compPDA_annotateStack_map M (γ' :: t') with ⟨l, hl⟩
          have hst : PDAStep (compPDA M)
              ⟨.sim r, Sum.inl a :: endMarkerEncode ws, some (γ', loopTable M t') :: annotateStack M t'⟩
              ⟨.sink, endMarkerEncode ws, some (γ', loopTable M t') :: annotateStack M t'⟩ := by
            simpa using PDAStep.consume (M := compPDA M) (q := .sim r) (q' := .sink)
              (a := .inl a) (w := endMarkerEncode ws) (γ := some (γ', loopTable M t')) (s := annotateStack M t')
              (pushed := [some (γ', loopTable M t')]) (by simp [compPDA, htbl', hnoEps', hne])
          rw [annotateStack_cons hdet]
          exact .head (by simpa [endMarkerEncode] using hst)
            (compPDA_sink_accepts M ws _ _ (by rw [← annotateStack_cons hdet]; exact ⟨l, hl⟩))
      · exact Or.inr dacc

/-- **Ginsburg–Greibach (1966) Complementation Closure (`dcfl_closed_complement`):**
`IsDeterministicContextFree` is closed under complementation via `ε`-divergence stack-summary
totalization. -/
theorem dcfl_closed_complement {T : Type} [Fintype T] {L : Language T}
    (hL : IsDeterministicContextFree L) : IsDeterministicContextFree Lᶜ := by
  classical
  rcases hL with ⟨σ, Γ, _, _, M, hdet, _, hacc⟩
  refine ⟨CompState σ, Option (Γ × (σ → Bool)), inferInstance, inferInstance, compPDA M,
    compPDA_det M, ⟨Finset.univ, fun _ _ _ hx => False.elim (hx (Finset.mem_univ _))⟩, ?_⟩
  ext z; change z ∈ (compPDA M).accepts ↔ z ∈ (fun w : List T => endMarkerEncode w) '' Lᶜ
  constructor
  · intro hz
    rcases hz with ⟨qc, d2⟩
    rcases (pdaDerives_iff_exists_n (compPDA M)).mp d2 with ⟨nc, hnc⟩
    rcases (compPDA_only_endMarker M hnc).1 (by simp [compPDA]) with ⟨w, rfl⟩
    refine ⟨w, ?_, rfl⟩
    intro hw
    have hM : endMarkerEncode w ∈ M.accepts := by rw [hacc]; exact ⟨w, hw, rfl⟩
    rcases hM with ⟨qf, dM⟩
    rcases (pdaDerives_iff_exists_n M).mp dM with ⟨n, hn⟩
    have hinit : PDAStep (compPDA M) ⟨.init, endMarkerEncode w, [none]⟩
        ⟨.sim M.start, endMarkerEncode w, annotateStack M [M.startStack]⟩ := by
      simpa [annotateStack, annotatePush, foldLoopTable] using
        PDAStep.epsilon (M := compPDA M) (q := .init) (q' := .sim M.start) (w := endMarkerEncode w)
          (γ := none) (s := []) (pushed := [some (M.startStack, fun _ => false), none]) (by simp [compPDA])
    have d1 : PDADerives (compPDA M) ⟨.init, endMarkerEncode w, [none]⟩ ⟨.afterEnd qf, [], [none]⟩ :=
      .head hinit ((compPDA_simulates_M hdet hn).1 w rfl)
    rcases pdaDerives_det_linear (compPDA_det M) d1 d2 with d12 | d21
    · have heq := compPDA_afterEnd_none_stuck M qf d12; cases heq
    · have heq := pdaDerives_nil_stack_eq d21; cases heq
  · rintro ⟨w, hw, rfl⟩
    have hinit : PDAStep (compPDA M) ⟨.init, endMarkerEncode w, [none]⟩
        ⟨.sim M.start, endMarkerEncode w, annotateStack M [M.startStack]⟩ := by
      simpa [annotateStack, annotatePush, foldLoopTable] using
        PDAStep.epsilon (M := compPDA M) (q := .init) (q' := .sim M.start) (w := endMarkerEncode w)
          (γ := none) (s := []) (pushed := [some (M.startStack, fun _ => false), none]) (by simp [compPDA])
    rcases compPDA_sim_complete hdet w M.start [M.startStack] with ⟨rf, drf⟩ | dacc
    · exfalso; apply hw
      have hmem : endMarkerEncode w ∈ M.accepts := ⟨rf, drf⟩
      rw [hacc] at hmem; rcases hmem with ⟨u, hu, heq⟩
      exact endMarkerEncode_injective heq ▸ hu
    · exact ⟨.done, .head hinit dacc⟩

/-- Product PDA intersecting an endmarker `PDA` `M` with a `DFA` `D` on `Sum.inl` symbols and
checking `D.accept` on the endmarker `Sum.inr ()`. -/
noncomputable def interRegPDA {T σ Γ Q : Type} [DecidableEq σ] [DecidableEq Γ] [DecidableEq Q]
    (M : PDA (T ⊕ Unit) σ Γ) (D : DFA T Q) : PDA (T ⊕ Unit) (σ × Q) Γ where
  start := (M.start, D.start)
  startStack := M.startStack
  step pq aOpt γ :=
    letI := Classical.propDecidable (pq.2 ∈ D.accept)
    match aOpt with
    | none => (M.step pq.1 none γ).image fun x => ((x.1, pq.2), x.2)
    | some (.inl a) => (M.step pq.1 (some (.inl a)) γ).image fun x => ((x.1, D.step pq.2 a), x.2)
    | some (.inr ()) =>
        if pq.2 ∈ D.accept then (M.step pq.1 (some (.inr ())) γ).image fun x => ((x.1, pq.2), x.2)
        else ∅

private theorem interRegPDA_det {T σ Γ Q : Type} [DecidableEq σ] [DecidableEq Γ] [DecidableEq Q]
    {M : PDA (T ⊕ Unit) σ Γ} (hdet : M.IsDeterministic) (D : DFA T Q) :
    (interRegPDA M D).IsDeterministic := by
  refine ⟨fun pq γ => Finset.card_image_le.trans (hdet.1 pq.1 γ), fun pq a γ => ?_, fun pq γ hne a => ?_⟩
  · cases a with
    | inl x => exact Finset.card_image_le.trans (hdet.2.1 pq.1 (.inl x) γ)
    | inr u =>
        cases u; dsimp only [interRegPDA]; split_ifs
        · exact Finset.card_image_le.trans (hdet.2.1 pq.1 (.inr ()) γ)
        · simp
  · have hne' : (M.step pq.1 none γ).Nonempty := Finset.image_nonempty.mp hne
    cases a with
    | inl x => simp [interRegPDA, hdet.2.2 pq.1 γ hne' (.inl x)]
    | inr u => cases u; dsimp only [interRegPDA]; split_ifs <;> simp [hdet.2.2 pq.1 γ hne' (.inr ())]

private theorem interRegPDA_sound {T σ Γ Q : Type} [DecidableEq σ] [DecidableEq Γ] [DecidableEq Q]
    (M : PDA (T ⊕ Unit) σ Γ) (D : DFA T Q) :
    ∀ {n : ℕ} {p qf : σ} {q qfD : Q} {inp : List (T ⊕ Unit)} {s : List Γ},
      PDADerivesN (interRegPDA M D) n ⟨(p, q), inp, s⟩ ⟨(qf, qfD), [], []⟩ →
      PDADerives M ⟨p, inp, s⟩ ⟨qf, [], []⟩ ∧
      (∀ w : List T, inp = endMarkerEncode w → D.evalFrom q w ∈ D.accept) := by
  intro n; induction n with
  | zero =>
      intro p qf q qfD inp s h0; cases h0; refine ⟨.refl, fun w hw => ?_⟩
      exfalso; have hlen := congrArg List.length hw; simp [endMarkerEncode] at hlen
  | succ _ ih =>
      intro p qf q qfD inp s hn; cases hn with | succ hst hrem => cases hst with
      | @epsilon _ pq' _ γ s' pushed hm =>
          dsimp only [interRegPDA] at hm
          rcases Finset.mem_image.mp hm with ⟨⟨p', pushed'⟩, hm', heq⟩
          cases heq; rcases ih hrem with ⟨dM, hD⟩; exact ⟨.head (.epsilon hm') dM, hD⟩
      | @consume _ pq' tok inp' γ s' pushed hm => cases tok with
        | inl a =>
            dsimp only [interRegPDA] at hm
            rcases Finset.mem_image.mp hm with ⟨⟨p', pushed'⟩, hm', heq⟩
            cases heq; rcases ih hrem with ⟨dM, hD⟩
            refine ⟨.head (.consume hm') dM, fun w hw => ?_⟩
            cases w with
            | nil => simp [endMarkerEncode] at hw
            | cons b ws =>
                simp only [endMarkerEncode, List.map_cons, List.cons_append, List.cons.injEq,
                  Sum.inl.injEq] at hw
                obtain ⟨rfl, rfl⟩ := hw; simpa [DFA.evalFrom_cons] using hD ws rfl
        | inr u =>
            cases u; dsimp only [interRegPDA] at hm; split_ifs at hm with hacc
            · rcases Finset.mem_image.mp hm with ⟨⟨p', pushed'⟩, hm', heq⟩
              cases heq; rcases ih hrem with ⟨dM, _⟩
              refine ⟨.head (.consume hm') dM, fun w hw => ?_⟩
              cases w with
              | nil => simpa [DFA.evalFrom] using hacc
              | cons _ _ => simp [endMarkerEncode] at hw
            · exact False.elim (Finset.notMem_empty _ hm)

private theorem interRegPDA_complete {T σ Γ Q : Type} [DecidableEq σ] [DecidableEq Γ] [DecidableEq Q]
    (M : PDA (T ⊕ Unit) σ Γ) (D : DFA T Q) :
    ∀ {n : ℕ} {p qf : σ} {q : Q} {inp : List (T ⊕ Unit)} {s : List Γ},
      PDADerivesN M n ⟨p, inp, s⟩ ⟨qf, [], []⟩ →
      (∀ w : List T, inp = endMarkerEncode w → D.evalFrom q w ∈ D.accept →
        ∃ qfD, PDADerives (interRegPDA M D) ⟨(p, q), endMarkerEncode w, s⟩ ⟨(qf, qfD), [], []⟩) ∧
      (inp = [] →
        ∃ qfD, PDADerives (interRegPDA M D) ⟨(p, q), [], s⟩ ⟨(qf, qfD), [], []⟩) := by
  intro n; induction n with
  | zero =>
      intro p qf q inp s h0; cases h0; constructor
      · intro w hw _; exfalso; have hlen := congrArg List.length hw; simp [endMarkerEncode] at hlen
      · intro _; exact ⟨q, .refl⟩
  | succ _ ih =>
      intro p qf q inp s hn; cases hn with | succ hst hrem => cases hst with
      | @epsilon _ p' _ γ s' pushed hm =>
          rcases ih (q := q) hrem with ⟨ih1, ih2⟩
          have hm' : ((p', q), pushed) ∈ (interRegPDA M D).step (p, q) none γ := by
            dsimp only [interRegPDA]; exact Finset.mem_image.mpr ⟨(p', pushed), hm, rfl⟩
          constructor
          · intro w hw hacc; rcases ih1 w hw hacc with ⟨qfD, df⟩; exact ⟨qfD, .head (.epsilon hm') df⟩
          · intro hinp; rcases ih2 hinp with ⟨qfD, df⟩; exact ⟨qfD, .head (.epsilon hm') df⟩
      | @consume _ p' tok inp' γ s' pushed hm => cases tok with
        | inl a =>
            rcases ih (q := D.step q a) hrem with ⟨ih1, _⟩
            have hm' : ((p', D.step q a), pushed) ∈ (interRegPDA M D).step (p, q) (some (.inl a)) γ := by
              dsimp only [interRegPDA]; exact Finset.mem_image.mpr ⟨(p', pushed), hm, rfl⟩
            constructor
            · intro w hw hacc; cases w with
              | nil => simp [endMarkerEncode] at hw
              | cons b ws =>
                  simp only [endMarkerEncode, List.map_cons, List.cons_append, List.cons.injEq,
                    Sum.inl.injEq] at hw
                  obtain ⟨rfl, rfl⟩ := hw
                  rcases ih1 ws rfl (by simpa [DFA.evalFrom_cons] using hacc) with ⟨qfD, df⟩
                  exact ⟨qfD, .head (by simpa [endMarkerEncode] using PDAStep.consume hm') df⟩
            · intro hnil; cases hnil
        | inr u =>
            cases u; rcases ih (q := q) hrem with ⟨_, ih2⟩
            constructor
            · intro w hw hacc; cases w with
              | nil =>
                  simp only [endMarkerEncode, List.map_nil, List.nil_append, List.cons.injEq,
                    true_and] at hw
                  subst hw; simp only [DFA.evalFrom_nil] at hacc
                  have hm' : ((p', q), pushed) ∈ (interRegPDA M D).step (p, q) (some (.inr ())) γ := by
                    simp only [interRegPDA, hacc, ↓reduceIte]
                    exact Finset.mem_image.mpr ⟨(p', pushed), hm, rfl⟩
                  rcases ih2 rfl with ⟨qfD, df⟩
                  exact ⟨qfD, .head (by simpa [endMarkerEncode] using PDAStep.consume hm') df⟩
              | cons _ _ => simp [endMarkerEncode] at hw
            · intro hnil; cases hnil

/-- **Ginsburg–Greibach (1966) Regular Intersection Closure (`dcfl_closed_inter_regular`):**
The intersection of any `IsDeterministicContextFree` language with any regular language is
`IsDeterministicContextFree`. -/
theorem dcfl_closed_inter_regular {T : Type} [Fintype T] {L R : Language T}
    (hL : IsDeterministicContextFree L)
    (hR : ∃ (Q : Type) (_ : Fintype Q) (D : DFA T Q), D.accepts = R) :
    IsDeterministicContextFree { w : List T | w ∈ L ∧ w ∈ R } := by
  classical
  rcases hL with ⟨σ, Γ, _, _, M, hdet, _, hacc⟩
  rcases hR with ⟨Q, _, D, hD⟩
  refine ⟨σ × Q, Γ, inferInstance, inferInstance, interRegPDA M D, interRegPDA_det hdet D,
    ⟨Finset.univ, fun _ _ _ hx => False.elim (hx (Finset.mem_univ _))⟩, ?_⟩
  ext z; change z ∈ (interRegPDA M D).accepts ↔
    z ∈ (fun w : List T => endMarkerEncode w) '' ({ w : List T | w ∈ L ∧ w ∈ R } : Language T)
  constructor
  · rintro ⟨⟨qf, qfD⟩, hder⟩
    rcases (pdaDerives_iff_exists_n (interRegPDA M D)).mp hder with ⟨n, hn⟩
    rcases interRegPDA_sound M D hn with ⟨dM, haccD⟩
    have hmem : z ∈ M.accepts := ⟨qf, dM⟩
    rw [hacc] at hmem; rcases hmem with ⟨w, hw, rfl⟩
    refine ⟨w, ⟨hw, ?_⟩, rfl⟩; rw [← hD]; exact haccD w rfl
  · rintro ⟨w, ⟨hwL, hwR⟩, rfl⟩
    have hmem : endMarkerEncode w ∈ M.accepts := by rw [hacc]; exact ⟨w, hwL, rfl⟩
    rcases hmem with ⟨qf, dM⟩
    rcases (pdaDerives_iff_exists_n M).mp dM with ⟨n, hn⟩
    have hwD : D.evalFrom D.start w ∈ D.accept := by rw [← hD] at hwR; exact hwR
    rcases (interRegPDA_complete M D hn).1 w rfl hwD with ⟨qfD, df⟩
    exact ⟨(qf, qfD), df⟩

end TotalizationAndClosures

/-- **Bidirectional Equivalence (`Knuth65.IsDCFL ↔ IsDeterministicContextFree`):**
Normalized rank-acyclic two-phase `KnuthDPDA` languages coincide identically with endmarker
empty-stack deterministic `PDA` languages. -/
theorem knuthDCFL_iff_atlasDCFL {T : Type} [Fintype T] [DecidableEq T] (L : Language T) :
    IsDCFL L ↔ IsDeterministicContextFree L :=
  ⟨knuthDCFL_subset_atlasDCFL, atlasDCFL_subset_knuthDCFL⟩



/-- Every strict deterministic language is a deterministic context-free language
(`StrictDet ⊆ DCFL`), obtained by wrapping an empty-stack DPDA with a bottom stack sentinel that
consumes the endmarker `Sum.inr ()`. -/
theorem strictDet_subset_dcfl {T : Type} {L : Language T} (hL : IsStrictDetLanguage L) :
    IsDeterministicContextFree L := by
  classical
  rcases harrison_havel_73_strictDet_iff_emptyStack_dpda.mp hL with ⟨σ, Γ, _, _, M, hdet, ⟨T₀, hT₀⟩, rfl⟩
  let M' : PDA (T ⊕ Unit) (Option σ) (Option Γ) :=
    { start := none
      startStack := none
      step := fun st aOpt top =>
        match st, aOpt, top with
        | none, none, none => {(some M.start, [some M.startStack, none])}
        | some q, none, some γ => (M.step q none γ).image fun x => (some x.1, x.2.map some)
        | some q, some (Sum.inl a), some γ => (M.step q (some a) γ).image fun x => (some x.1, x.2.map some)
        | some q, some (Sum.inr ()), none => {(some q, [])}
        | _, _, _ => ∅ }
  have hdet' : M'.IsDeterministic := by
    refine ⟨fun q γ => ?_, fun q a γ => ?_, fun q γ hne a => ?_⟩
    · cases q <;> cases γ <;> simp only [M']
      · exact le_refl 1
      · simp
      · simp
      · exact le_trans Finset.card_image_le (hdet.1 _ _)
    · cases q <;> cases a <;> cases γ <;> simp only [M']
      · simp
      · simp
      · simp
      · simp
      · simp
      · exact le_trans Finset.card_image_le (hdet.2.1 _ _ _)
      · exact le_refl 1
      · simp
    · cases q with
      | none => cases γ <;> simp [M'] at hne ⊢
      | some q =>
          cases γ with
          | none => simp [M'] at hne
          | some γ =>
              cases a with
              | inl a =>
                  simp only [M'] at hne ⊢
                  rw [Finset.image_nonempty] at hne; rw [hdet.2.2 _ _ hne]; simp
              | inr u => cases u; simp [M']
  have hsup : ∃ T₁ : Finset (T ⊕ Unit), ∀ p a γ, a ∉ T₁ → M'.step p (some a) γ = ∅ := by
    refine ⟨insert (Sum.inr ()) (T₀.image Sum.inl), fun p a γ hna => ?_⟩
    cases p <;> cases a <;> cases γ <;> simp only [M']
    · rename_i q a' γ'
      have ha' : a' ∉ T₀ := fun h => hna (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h))
      rw [hT₀ q a' γ' ha']; simp
    · exact False.elim (hna (Finset.mem_insert_self _ _))
  have hliftM : ∀ {p q : σ} {w : List T} {s s' : List Γ},
      PDADerives M ⟨p, w, s⟩ ⟨q, [], s'⟩ →
      PDADerives M' ⟨some p, w.map Sum.inl, s.map some⟩ ⟨some q, [], s'.map some⟩ := by
    intro p q w s s' h
    generalize hc1 : (⟨p, w, s⟩ : PDAConfig T σ Γ) = c1 at h
    generalize hc2 : (⟨q, [], s'⟩ : PDAConfig T σ Γ) = c2 at h
    induction h using Relation.ReflTransGen.head_induction_on generalizing p w s with
    | refl => cases hc1.trans hc2.symm; exact .refl
    | head hst _ ih =>
        subst hc1
        cases hst with
        | @epsilon _ q1 _ γ sr pushed h1 =>
            have hs1 : (some q1, pushed.map some) ∈ M'.step (some p) none (some γ) := by
              simp only [M', Finset.mem_image]; exact ⟨(q1, pushed), h1, rfl⟩
            exact .head (.epsilon hs1) (by simpa [List.map_append] using ih rfl)
        | @consume _ q1 a w' γ sr pushed h1 =>
            have hs1 : (some q1, pushed.map some) ∈ M'.step (some p) (some (Sum.inl a)) (some γ) := by
              simp only [M', Finset.mem_image]; exact ⟨(q1, pushed), h1, rfl⟩
            exact .head (.consume hs1) (by simpa [List.map_append] using ih rfl)
  have hunlift : ∀ (n : ℕ) {p : σ} {u : List (T ⊕ Unit)} {s : List Γ} {qf : Option σ},
      PDADerivesN M' n ⟨some p, u, s.map some⟩ ⟨qf, [], []⟩ →
      ∃ (q : σ) (w : List T), qf = some q ∧ u = w.map Sum.inl ∧ PDADerives M ⟨p, w, s⟩ ⟨q, [], []⟩ := by
    intro n; induction n with
    | zero =>
        intro p u s qf h
        generalize hs0 : s.map some = s0 at h
        cases h with
        | zero _ =>
            have hs : s = [] := by cases s <;> simp at hs0; rfl
            subst hs; exact ⟨p, [], rfl, rfl, .refl⟩
    | succ k ih =>
        intro p u s qf h; cases h with
        | succ h1 h2 =>
            cases s with
            | nil => cases h1
            | cons γ sr =>
                cases h1 with
                | @epsilon _ q1 _ _ _ pushed hst =>
                    simp only [M', Finset.mem_image] at hst
                    rcases hst with ⟨⟨q1', p'⟩, hp1, hpeq⟩
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpeq
                    rcases ih (s := p' ++ sr) (by simpa [List.map_append] using h2) with ⟨q, w, rfl, rfl, hdm⟩
                    exact ⟨q, w, rfl, rfl, .head (.epsilon hp1) hdm⟩
                | @consume _ q1 a u' _ _ pushed hst =>
                    cases a with
                    | inr u0 => cases u0; simp [M'] at hst
                    | inl a0 =>
                        simp only [M', Finset.mem_image] at hst
                        rcases hst with ⟨⟨q1', p'⟩, hp1, hpeq⟩
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpeq
                        rcases ih (s := p' ++ sr) (by simpa [List.map_append] using h2) with ⟨q, w, rfl, rfl, hdm⟩
                        exact ⟨q, a0 :: w, rfl, rfl, .head (.consume hp1) hdm⟩
  refine ⟨Option σ, Option Γ, inferInstance, inferInstance, M', hdet', hsup, ?_⟩
  ext u; constructor
  · rintro ⟨qf, hder⟩
    rcases (pdaDerives_iff_exists_n M').mp hder with ⟨n, hn⟩
    cases hn with
    | succ h1 h2 =>
        cases h1 with
        | consume hbad => simp [M'] at hbad
        | @epsilon _ _ _ _ _ _ hst =>
            simp only [M', Finset.mem_singleton, Prod.mk.injEq] at hst
            obtain ⟨rfl, rfl⟩ := hst
            have h2' : PDADerives M' ⟨some M.start, u, [some M.startStack] ++ [none]⟩ ⟨qf, [], []⟩ :=
              (pdaDerives_iff_exists_n M').mpr ⟨_, by simpa using h2⟩
            rcases pdaDerives_stack_split h2' with ⟨u1, u2, q1, rfl, d1, d2⟩
            rcases (pdaDerives_iff_exists_n M').mp d1 with ⟨n1, dn1⟩
            rcases hunlift n1 (s := [M.startStack]) (by simpa using dn1) with ⟨q, w, rfl, rfl, hdm⟩
            rcases (pdaDerives_iff_exists_n M').mp d2 with ⟨n2, dn2⟩
            cases dn2 with
            | succ hs2 d2' =>
                cases hs2 with
                | epsilon hbad => simp [M'] at hbad
                | @consume _ _ a u2' _ _ _ hst2 =>
                    cases a with
                    | inl _ => simp [M'] at hst2
                    | inr u0 =>
                        cases u0; simp only [M', Finset.mem_singleton, Prod.mk.injEq] at hst2
                        obtain ⟨rfl, rfl⟩ := hst2
                        cases d2' with
                        | zero _ => exact ⟨w, ⟨q, hdm⟩, rfl⟩
                        | succ hbad _ => cases hbad
  · rintro ⟨w, ⟨q, hdm⟩, rfl⟩
    have h0 : (some M.start, [some M.startStack, none]) ∈ M'.step none none none := by simp [M']
    have h1 := pdaDerives_lift [Sum.inr ()] [none] (hliftM hdm)
    have h2 : (some q, []) ∈ M'.step (some q) (some (Sum.inr ())) none := by simp [M']
    have hpre : PDADerives M' ⟨none, endMarkerEncode w, [none]⟩ ⟨some q, [Sum.inr ()], [none]⟩ :=
      Relation.ReflTransGen.head (.epsilon h0) (by simpa [endMarkerEncode] using h1)
    exact ⟨some q, hpre.trans (.head (.consume h2) .refl)⟩


/-! ## Section 2: Strict One-Counter Hierarchy (`REG ⊊ OneCounter ⊊ DCFL`) -/
section OneCounterStrictHierarchy


/-- Classical binary `{ 0^n 1^n }` language separating `OneCounter` from `REG`. -/
def L_anbn_bin : Language (Fin 2) :=
  { w | ∃ n : ℕ, w = List.replicate n 0 ++ List.replicate n 1 }

/-- `REG ⊊ OneCounter`: `{ 0^n 1^n }` is accepted by a `2`-state `IsOneCounterPDA` and is not regular. -/
theorem L_anbn_oneCounter_not_regular : IsOneCounterDCFL L_anbn_bin ∧ ¬ L_anbn_bin.IsRegular := by
  let M : PDA (Fin 2 ⊕ Unit) Bool (Option Unit) :=
    { start := false, startStack := none
      step := fun q aOpt top => match q, aOpt, top with
        | false, some (.inl 0), none => {(false, [some (), none])}
        | false, some (.inl 0), some () => {(false, [some (), some ()])}
        | false, some (.inl 1), some () => {(true, [])}
        | true, some (.inl 1), some () => {(true, [])}
        | false, some (.inr ()), none => {(true, [])}
        | true, some (.inr ()), none => {(true, [])}
        | _, _, _ => ∅ }
  have h1c : IsOneCounterPDA M := by
    refine ⟨⟨fun _ _ => by simp [M], fun q a top => ?_, fun _ _ h => by simp [M] at h⟩,
      rfl, fun q aOpt q' pushed hm => ?_, fun q aOpt q' pushed hm => ?_⟩
    · cases q <;> cases a with
      | inl x => fin_cases x <;> cases top <;> simp [M]
      | inr u => cases u; cases top <;> simp [M]
    · cases q <;> cases aOpt with
      | none => simp [M] at hm
      | some tok => cases tok with
        | inl x => fin_cases x <;> simp [M] at hm <;> obtain ⟨rfl, rfl⟩ := hm <;> simp
        | inr u => cases u; simp [M] at hm
    · cases q <;> cases aOpt with
      | none => simp [M] at hm
      | some tok => cases tok with
        | inl x => fin_cases x <;> simp [M] at hm <;> (obtain ⟨rfl, rfl⟩ := hm; exact Or.inr ⟨1, rfl⟩)
        | inr u => cases u; simp [M] at hm; exact Or.inl hm.2
  have hpop : ∀ (n : ℕ) (w : List (Fin 2 ⊕ Unit)),
      (∃ qf, PDADerives M ⟨true, w, List.replicate n (some ()) ++ [none]⟩ ⟨qf, [], []⟩) ↔
      w = endMarkerEncode (List.replicate n 1) := by
    intro n; induction n with
    | zero =>
        intro w; constructor
        · rintro ⟨qf, hder⟩; rcases (pdaDerives_iff_exists_n M).mp hder with ⟨m, hm⟩
          cases m with
          | zero => cases hm
          | succ m' => cases hm with | succ h1 hrem => cases h1 with
            | epsilon hmE => simp [M] at hmE
            | @consume _ _ tok _ _ _ _ hmC => cases tok with
              | inl x => fin_cases x <;> simp [M] at hmC
              | inr u =>
                  cases u; simp only [M, Finset.mem_singleton, Prod.mk.injEq] at hmC
                  obtain ⟨rfl, rfl⟩ := hmC
                  cases m' with
                  | zero => cases hrem; rfl
                  | succ _ => cases hrem with | succ h2 _ => exact False.elim (not_pdaStep_nil_stack h2)
        · rintro rfl
          exact ⟨true, .single (by simpa [endMarkerEncode] using (PDAStep.consume (M := M) (q := true)
            (q' := true) (a := .inr ()) (w := []) (γ := none) (s := []) (pushed := []) (by simp [M])))⟩
    | succ k ih =>
        intro w; constructor
        · rintro ⟨qf, hder⟩; rcases (pdaDerives_iff_exists_n M).mp hder with ⟨m, hm⟩
          cases m with
          | zero => cases hm
          | succ m' => cases hm with | succ h1 hrem => cases h1 with
            | epsilon hmE => simp [M] at hmE
            | @consume _ _ tok ws _ _ _ hmC => cases tok with
              | inr u => cases u; simp [M] at hmC
              | inl x =>
                  fin_cases x
                  · simp [M] at hmC
                  · simp [M] at hmC; obtain ⟨rfl, rfl⟩ := hmC
                    have hws := (ih ws).mp ⟨qf, (pdaDerives_iff_exists_n M).mpr ⟨m', by simpa using hrem⟩⟩
                    simp [endMarkerEncode, List.replicate_succ, hws]
        · rintro rfl
          rcases (ih (endMarkerEncode (List.replicate k 1))).mpr rfl with ⟨qf, drem⟩
          have hst : PDAStep M ⟨true, endMarkerEncode (List.replicate (k + 1) 1),
              List.replicate (k + 1) (some ()) ++ [none]⟩
              ⟨true, endMarkerEncode (List.replicate k 1), List.replicate k (some ()) ++ [none]⟩ := by
            simpa [endMarkerEncode, List.replicate_succ] using (PDAStep.consume (M := M) (q := true)
              (q' := true) (a := .inl 1) (w := endMarkerEncode (List.replicate k 1))
              (γ := some ()) (s := List.replicate k (some ()) ++ [none]) (pushed := []) (by simp [M]))
          exact ⟨qf, .head hst drem⟩
  have hpush : ∀ (k : ℕ) (w : List (Fin 2 ⊕ Unit)),
      (∃ qf, PDADerives M ⟨false, w, List.replicate k (some ()) ++ [none]⟩ ⟨qf, [], []⟩) ↔
      ∃ d : ℕ, w = endMarkerEncode (List.replicate d 0 ++ List.replicate (k + d) 1) := by
    intro k w; constructor
    · rintro ⟨qf, hder⟩; rcases (pdaDerives_iff_exists_n M).mp hder with ⟨m, hm⟩; clear hder
      induction m generalizing k w with
      | zero =>
          generalize hs0 : List.replicate k (some ()) ++ [none] = stk at hm
          cases hm; simp at hs0
      | succ m' ih =>
          cases k with
          | zero =>
              simp only [List.replicate_zero, List.nil_append] at hm
              cases hm with | succ h1 hrem => cases h1 with
              | epsilon hmE => simp [M] at hmE
              | @consume _ q' tok ws γ rest pushed hmC => cases tok with
                | inl x =>
                    fin_cases x
                    · simp [M] at hmC; obtain ⟨rfl, rfl⟩ := hmC
                      rcases ih 1 ws hrem with ⟨d, rfl⟩
                      exact ⟨d + 1, by simp [endMarkerEncode, List.replicate_succ, Nat.add_comm]⟩
                    · simp [M] at hmC
                | inr u =>
                    cases u; simp only [M, Finset.mem_singleton, Prod.mk.injEq] at hmC; obtain ⟨rfl, rfl⟩ := hmC
                    cases m' with
                    | zero => cases hrem; exact ⟨0, rfl⟩
                    | succ _ => cases hrem with | succ h2 _ => exact False.elim (not_pdaStep_nil_stack h2)
          | succ k' =>
              simp only [List.replicate_succ, List.cons_append] at hm
              cases hm with | succ h1 hrem => cases h1 with
              | epsilon hmE => simp [M] at hmE
              | @consume _ q' tok ws γ rest pushed hmC => cases tok with
                | inr u => cases u; simp [M] at hmC
                | inl x =>
                    fin_cases x
                    · simp [M] at hmC; obtain ⟨rfl, rfl⟩ := hmC
                      have hstk : some () :: some () :: (List.replicate k' (some ()) ++ [none]) =
                          List.replicate (k' + 2) (some ()) ++ [none] := by simp [List.replicate_succ]
                      rcases ih (k' + 2) ws (hstk ▸ hrem) with ⟨d, rfl⟩
                      exact ⟨d + 1, by
                        have hsum : k' + 1 + (d + 1) = k' + 2 + d := by omega
                        rw [hsum]; simp [endMarkerEncode, List.replicate_succ]⟩
                    · simp [M] at hmC; obtain ⟨rfl, rfl⟩ := hmC
                      have hws := (hpop k' ws).mp ⟨qf, (pdaDerives_iff_exists_n M).mpr ⟨m', by simpa using hrem⟩⟩
                      exact ⟨0, by simp [endMarkerEncode, List.replicate_succ, hws]⟩
    · rintro ⟨d, rfl⟩; induction d generalizing k with
      | zero =>
          cases k with
          | zero =>
              exact ⟨true, .single (by simpa [endMarkerEncode] using (PDAStep.consume (M := M) (q := false)
                (q' := true) (a := .inr ()) (w := []) (γ := none) (s := []) (pushed := []) (by simp [M])))⟩
          | succ k' =>
              rcases (hpop k' (endMarkerEncode (List.replicate k' 1))).mpr rfl with ⟨qf, drem⟩
              have hst : PDAStep M ⟨false, endMarkerEncode (List.replicate 0 0 ++ List.replicate (k' + 1 + 0) 1),
                  List.replicate (k' + 1) (some ()) ++ [none]⟩
                  ⟨true, endMarkerEncode (List.replicate k' 1), List.replicate k' (some ()) ++ [none]⟩ := by
                simpa [endMarkerEncode, List.replicate_succ] using (PDAStep.consume (M := M) (q := false)
                  (q' := true) (a := .inl 1) (w := endMarkerEncode (List.replicate k' 1))
                  (γ := some ()) (s := List.replicate k' (some ()) ++ [none]) (pushed := []) (by simp [M]))
              exact ⟨qf, .head hst drem⟩
      | succ d' ih =>
          rcases ih (k + 1) with ⟨qf, drem⟩
          have hstep : PDAStep M
              ⟨false, endMarkerEncode (List.replicate (d' + 1) 0 ++ List.replicate (k + (d' + 1)) 1),
                List.replicate k (some ()) ++ [none]⟩
              ⟨false, endMarkerEncode (List.replicate d' 0 ++ List.replicate (k + 1 + d') 1),
                List.replicate (k + 1) (some ()) ++ [none]⟩ := by
            have hadd : k + (d' + 1) = k + 1 + d' := by omega
            have hw : endMarkerEncode (List.replicate (d' + 1) (0 : Fin 2) ++
                  List.replicate (k + (d' + 1)) (1 : Fin 2)) =
                Sum.inl (0 : Fin 2) :: endMarkerEncode (List.replicate d' (0 : Fin 2) ++
                  List.replicate (k + 1 + d') (1 : Fin 2)) := by
              rw [hadd]; simp [endMarkerEncode, List.replicate_succ]
            rw [hw]
            cases k with
            | zero =>
                exact PDAStep.consume (M := M) (q := false) (q' := false) (a := .inl 0)
                  (w := endMarkerEncode (List.replicate d' 0 ++ List.replicate (0 + 1 + d') 1))
                  (γ := none) (s := []) (pushed := [some (), none]) (by simp [M])
            | succ k' =>
                have hstk1 : List.replicate (k' + 1) (some ()) ++ [none] =
                    some () :: (List.replicate k' (some ()) ++ [none]) := by simp [List.replicate_succ]
                have hstk2 : List.replicate (k' + 1 + 1) (some ()) ++ [none] =
                    [some (), some ()] ++ (List.replicate k' (some ()) ++ [none]) := by simp [List.replicate_succ]
                rw [hstk1, hstk2]
                exact PDAStep.consume (M := M) (q := false) (q' := false) (a := .inl 0)
                  (w := endMarkerEncode (List.replicate d' 0 ++ List.replicate (k' + 1 + 1 + d') 1))
                  (γ := some ()) (s := List.replicate k' (some ()) ++ [none])
                  (pushed := [some (), some ()]) (by simp [M])
          exact ⟨qf, .head hstep drem⟩
  constructor
  · refine ⟨Bool, inferInstance, M, h1c, ?_⟩
    ext z; have h0 := hpush 0 z; simp only [List.replicate_zero, List.nil_append, Nat.zero_add] at h0
    change (∃ qf, PDADerives M ⟨false, z, [none]⟩ ⟨qf, [], []⟩) ↔ _; rw [h0]
    exact ⟨fun ⟨n, h⟩ => ⟨_, ⟨n, rfl⟩, h.symm⟩, fun ⟨_, ⟨n, rfl⟩, h⟩ => ⟨n, h.symm⟩⟩
  · rintro ⟨Q, _, D, hD⟩
    let f : Fin (Fintype.card Q + 1) → Q := fun i => D.eval (List.replicate i.1 0)
    have hinj : Function.Injective f := by
      intro i j hij; by_contra hne
      have h1 : D.eval (List.replicate i.1 0 ++ List.replicate i.1 1) ∈ D.accept := by
        change List.replicate i.1 0 ++ List.replicate i.1 1 ∈ D.accepts; rw [hD]; exact ⟨i.1, rfl⟩
      rw [DFA.eval, DFA.evalFrom_of_append] at h1
      have h2 : List.replicate j.1 0 ++ List.replicate i.1 1 ∈ D.accepts := by
        change D.eval (List.replicate j.1 0 ++ List.replicate i.1 1) ∈ D.accept
        rw [DFA.eval, DFA.evalFrom_of_append]; change D.evalFrom (f j) _ ∈ D.accept
        rw [← hij]; exact h1
      rw [hD] at h2; rcases h2 with ⟨m, heq⟩
      have hc0 := congrArg (List.count (0 : Fin 2)) heq
      have hc1 := congrArg (List.count (1 : Fin 2)) heq
      simp [List.count_replicate] at hc0 hc1
      exact hne (Fin.ext (by omega))
    have hle := Fintype.card_le_of_injective f hinj
    simp at hle

/-- Marked palindrome language `L_wcwR = { u ++ [2] ++ u.reverse | u ∈ {0, 1}^* }` over `Fin 3`. -/
def L_wcwR : Language (Fin 3) :=
  { w | ∃ u : List Bool, w = u.map (fun b => if b then (1 : Fin 3) else 0) ++ [2] ++
      u.reverse.map (fun b => if b then (1 : Fin 3) else 0) }

private theorem oneCounter_stack_form {T σ : Type} {M : PDA (T ⊕ Unit) σ (Option Unit)}
    (h1c : IsOneCounterPDA M) :
    ∀ {n : ℕ} {q q' : σ} {w w' : List (T ⊕ Unit)} {s' : List (Option Unit)},
      PDADerivesN M n ⟨q, w, [none]⟩ ⟨q', w', s'⟩ →
      s' = [] ∨ ∃ h : ℕ, s' = List.replicate h (some ()) ++ [none] := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ h0; cases h0; exact Or.inr ⟨0, rfl⟩
  | succ m ih =>
      intro q q' w w' s' hn
      rcases pdaDerivesN_split_last hn with ⟨⟨qm, wm, sm⟩, hpre, hlast⟩
      rcases ih hpre with hnil | ⟨h, hs⟩
      · rw [hnil] at hlast; exact False.elim (not_pdaStep_nil_stack hlast)
      · rw [hs] at hlast
        cases h with
        | zero =>
            cases hlast with
            | @consume _ _ _ _ _ _ pushed hm =>
                rcases h1c.2.2.2 _ _ _ _ hm with rfl | ⟨k, rfl⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨k, by simp⟩
            | @epsilon _ _ _ _ _ pushed hm =>
                rcases h1c.2.2.2 _ _ _ _ hm with rfl | ⟨k, rfl⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨k, by simp⟩
        | succ h' =>
            cases hlast with
            | @consume _ _ _ _ _ _ pushed hm =>
                have hall := h1c.2.2.1 _ _ _ _ hm
                have hp : pushed = List.replicate pushed.length (some ()) :=
                  List.eq_replicate_iff.mpr ⟨rfl, hall⟩
                refine Or.inr ⟨pushed.length + h', ?_⟩
                rw [List.replicate_add, List.append_assoc, ← hp]; rfl
            | @epsilon _ _ _ _ _ pushed hm =>
                have hall := h1c.2.2.1 _ _ _ _ hm
                have hp : pushed = List.replicate pushed.length (some ()) :=
                  List.eq_replicate_iff.mpr ⟨rfl, hall⟩
                refine Or.inr ⟨pushed.length + h', ?_⟩
                rw [List.replicate_add, List.append_assoc, ← hp]; rfl

private theorem oneCounter_eps_positive_lift {T σ : Type} {M : PDA (T ⊕ Unit) σ (Option Unit)}
    (h1c : IsOneCounterPDA M) :
    ∀ {n : ℕ} {q₁ q₂ : σ} {w : List (T ⊕ Unit)} {h₁ h₂ : ℕ} (d : ℕ),
      (∀ (k : ℕ) (c : PDAConfig (T ⊕ Unit) σ (Option Unit)),
        k < n → PDADerivesN M k ⟨q₁, w, List.replicate h₁ (some ()) ++ [none]⟩ c →
        ∃ h ≥ 1, c.stack = List.replicate h (some ()) ++ [none] ∧ c.input = w) →
      PDADerivesN M n ⟨q₁, w, List.replicate h₁ (some ()) ++ [none]⟩
        ⟨q₂, w, List.replicate h₂ (some ()) ++ [none]⟩ →
      PDADerivesN M n ⟨q₁, w, List.replicate (h₁ + d) (some ()) ++ [none]⟩
        ⟨q₂, w, List.replicate (h₂ + d) (some ()) ++ [none]⟩ := by
  intro n; induction n with
  | zero =>
      intro q₁ q₂ w h₁ h₂ d _ h0
      generalize hc1 : PDAConfig.mk q₁ w (List.replicate h₁ (some ()) ++ [none]) = c1 at h0
      cases h0
      have hq : q₁ = q₂ := congrArg PDAConfig.state hc1
      have hs : List.replicate h₁ (some ()) ++ [none] = List.replicate h₂ (some ()) ++ [none] :=
        congrArg PDAConfig.stack hc1
      have hh : h₁ = h₂ := by have hl := congrArg List.length hs; simp at hl; exact hl
      subst hq; subst hh; exact .zero _
  | succ m ih =>
      intro q₁ q₂ w h₁ h₂ d hpos hn
      rcases hpos 0 _ (Nat.zero_lt_succ m) (.zero _) with ⟨h0, hh0, hs0, _⟩
      have hh1 : h₁ = h0 := by have hl := congrArg List.length hs0; simp at hl; exact hl
      subst hh1; cases h₁ with
      | zero => omega
      | succ h' =>
          cases hn with | succ hst hrem =>
          cases hst with
          | @consume q0 q' a ws γ rest pushed hm =>
              cases m with
              | zero =>
                  generalize hc0 : PDAConfig.mk q' ws (pushed ++ (List.replicate h' (some ()) ++ [none])) = c0 at hrem
                  cases hrem
                  have hi := congrArg PDAConfig.input hc0
                  have hl := congrArg List.length hi; simp at hl
              | succ m' =>
                  rcases hpos 1 _ (by omega) (.succ (.consume hm) (.zero _)) with ⟨_, _, _, hinp⟩
                  have hl := congrArg List.length hinp; simp at hl
          | @epsilon _ q' _ _ _ pushed hm =>
              have hall := h1c.2.2.1 _ _ _ _ hm
              have hp : pushed = List.replicate pushed.length (some ()) :=
                List.eq_replicate_iff.mpr ⟨rfl, hall⟩
              have hmid : pushed ++ (List.replicate h' (some ()) ++ [none]) =
                  List.replicate (pushed.length + h') (some ()) ++ [none] := by
                rw [List.replicate_add, List.append_assoc, ← hp]
              have hst' : PDAStep M ⟨q₁, w, List.replicate (h' + 1 + d) (some ()) ++ [none]⟩
                  ⟨q', w, List.replicate (pushed.length + h' + d) (some ()) ++ [none]⟩ := by
                have h1 : List.replicate (h' + 1 + d) (some ()) ++ [none] =
                    some () :: (List.replicate (h' + d) (some ()) ++ [none]) := by
                  rw [show h' + 1 + d = (h' + d) + 1 by omega, List.replicate_succ]; rfl
                have h2 : pushed ++ (List.replicate (h' + d) (some ()) ++ [none]) =
                    List.replicate (pushed.length + h' + d) (some ()) ++ [none] := by
                  conv_rhs => rw [Nat.add_assoc, List.replicate_add, List.append_assoc, ← hp]
                rw [h1, ← h2]; exact .epsilon hm
              have hpos' : ∀ (k : ℕ) (c : PDAConfig (T ⊕ Unit) σ (Option Unit)),
                  k < m → PDADerivesN M k ⟨q', w, List.replicate (pushed.length + h') (some ()) ++ [none]⟩ c →
                  ∃ h ≥ 1, c.stack = List.replicate h (some ()) ++ [none] ∧ c.input = w := fun k c hk hc =>
                hpos (k + 1) c (by omega) (.succ (.epsilon hm) (hmid.symm ▸ hc))
              exact .succ hst' (ih d hpos' (hmid ▸ hrem))

private theorem oneCounter_eps_positive_no_nondec_repeat {T σ : Type}
    {M : PDA (T ⊕ Unit) σ (Option Unit)} (h1c : IsOneCounterPDA M)
    {n k : ℕ} {q qf : σ} {w : List (T ⊕ Unit)} {h₁ h₂ : ℕ}
    (hkpos : 0 < k) (hle : h₁ ≤ h₂)
    (hpos : ∀ (t : ℕ) (c : PDAConfig (T ⊕ Unit) σ (Option Unit)),
      t < k → PDADerivesN M t ⟨q, w, List.replicate h₁ (some ()) ++ [none]⟩ c →
      ∃ h ≥ 1, c.stack = List.replicate h (some ()) ++ [none] ∧ c.input = w)
    (hseg : PDADerivesN M k ⟨q, w, List.replicate h₁ (some ()) ++ [none]⟩
      ⟨q, w, List.replicate h₂ (some ()) ++ [none]⟩)
    (hacc : PDADerivesN M n ⟨q, w, List.replicate h₁ (some ()) ++ [none]⟩ ⟨qf, [], []⟩) : False := by
  have hiter : ∀ (r : ℕ), ∃ d : ℕ,
      PDADerivesN M (r * k) ⟨q, w, List.replicate h₁ (some ()) ++ [none]⟩
        ⟨q, w, List.replicate (h₁ + d) (some ()) ++ [none]⟩ := by
    intro r; induction r with
    | zero => exact ⟨0, by simpa using PDADerivesN.zero (M := M) ⟨q, w, List.replicate h₁ (some ()) ++ [none]⟩⟩
    | succ r' ih =>
        rcases ih with ⟨d, hd⟩
        have hstep := oneCounter_eps_positive_lift h1c d hpos hseg
        refine ⟨d + (h₂ - h₁), ?_⟩
        rw [Nat.succ_mul]
        have heq : h₂ + d = h₁ + (d + (h₂ - h₁)) := by omega
        rw [heq] at hstep
        exact pdaDerivesN_trans hd hstep
  rcases hiter (n + 1) with ⟨d, hlong⟩
  have hgt : n < (n + 1) * k := by nlinarith
  have hsub := pdaDerivesN_det_sub h1c.1 hacc hlong (le_of_lt hgt)
  cases hdif : (n + 1) * k - n with
  | zero => omega
  | succ e => rw [hdif] at hsub; cases hsub with | succ hs _ => exact not_pdaStep_nil_stack hs

private theorem oneCounter_suffix_min_bound {σ : Type} [Fintype σ]
    (L B : ℕ) (a : ℕ → ℕ) (q : ℕ → σ)
    (hstep : ∀ i, i < L → a (i + 1) ≤ a i + B)
    (hnoRepeat : ∀ i j, i < j → j ≤ L → (∀ t, i ≤ t → t ≤ L → a i ≤ a t) → q i ≠ q j) :
    a L ≤ a 0 + Fintype.card σ * B := by
  classical
  let H : ℕ → Finset σ := fun i =>
    Finset.univ.filter fun s => ∃ j, i ≤ j ∧ j ≤ L ∧ (∀ t, j ≤ t → t ≤ L → a j ≤ a t) ∧ q j = s
  have haux : ∀ (d i : ℕ), i + d = L → a L ≤ a i + (H i).card * B := by
    intro d; induction d using Nat.strong_induction_on with
    | h d ih =>
        intro i hid
        cases d with
        | zero => simp at hid; subst hid; omega
        | succ d' =>
            by_cases hle : ∃ j, i < j ∧ j ≤ L ∧ a j ≤ a i
            · rcases hle with ⟨j, hij, hjL, haj⟩
              have hsub : H j ⊆ H i := fun s hs => by
                simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
                rcases hs with ⟨r, hjr, hrL, hmin, hqr⟩
                exact ⟨r, by omega, hrL, hmin, hqr⟩
              have hcard := Finset.card_le_card hsub
              have hj := ih (L - j) (by omega) j (by omega)
              nlinarith
            · push Not at hle
              have hmin_i : ∀ t, i ≤ t → t ≤ L → a i ≤ a t := fun t hit htL => by
                rcases eq_or_lt_of_le hit with rfl | hlt
                · exact le_refl _
                · exact le_of_lt (hle t hlt htL)
              have hmem : q i ∈ H i := by
                simp only [H, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨i, le_refl i, by omega, hmin_i, rfl⟩
              have hnotmem : q i ∉ H (i + 1) := by
                simp only [H, Finset.mem_filter, Finset.mem_univ, true_and]; rintro ⟨j, hij, hjL, _, hqj⟩
                exact hnoRepeat i j (by omega) hjL hmin_i hqj.symm
              have hsub : H (i + 1) ⊆ H i := fun s hs => by
                simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
                rcases hs with ⟨r, hr1, hrL, hmin, hqr⟩
                exact ⟨r, by omega, hrL, hmin, hqr⟩
              have hcard : (H (i + 1)).card + 1 ≤ (H i).card := by
                have hss : H (i + 1) ⊂ H i := Finset.ssubset_iff_subset_ne.mpr
                  ⟨hsub, fun heq => hnotmem (heq ▸ hmem)⟩
                exact Finset.card_lt_card hss
              have hnext := ih d' (by omega) (i + 1) (by omega)
              have hst := hstep i (by omega)
              nlinarith
  have h0 := haux L 0 (Nat.zero_add L)
  have hle : (H 0).card ≤ Fintype.card σ := Finset.card_le_univ _
  nlinarith

private theorem exp_beats_linear (C : ℕ) : ∃ m : ℕ, C * (m + 1) < 2 ^ m := by
  have hpow : ∀ n : ℕ, n * n < 2 ^ (n + 5) := by
    intro n; induction n with
    | zero => simp
    | succ k ih =>
        have hk : 2 * k + 1 ≤ 2 ^ (k + 5) := by
          clear ih; induction k with
          | zero => simp
          | succ j ihj =>
              have h2 : 2 ^ (j + 1 + 5) = 2 ^ (j + 5) * 2 := by
                rw [show j + 1 + 5 = (j + 5) + 1 by omega, Nat.pow_succ]
              have hge : 2 ≤ 2 ^ (j + 5) := by
                have : 2 ^ 1 ≤ 2 ^ (j + 5) := Nat.pow_le_pow_right (by omega) (by omega)
                simpa using this
              omega
        have h2 : 2 ^ (k + 1 + 5) = 2 ^ (k + 5) * 2 := by
          rw [show k + 1 + 5 = (k + 5) + 1 by omega, Nat.pow_succ]
        nlinarith
  have h6 : 6 * C ≤ 2 ^ (C + 6) := by
    induction C with
    | zero => simp
    | succ j ih =>
        have h2 : 2 ^ (j + 1 + 6) = 2 ^ (j + 6) * 2 := by
          rw [show j + 1 + 6 = (j + 6) + 1 by omega, Nat.pow_succ]
        have hge : 6 ≤ 2 ^ (j + 6) := by
          have : 2 ^ 6 ≤ 2 ^ (j + 6) := Nat.pow_le_pow_right (by omega) (by omega)
          norm_num at this; omega
        omega
  refine ⟨C + 7, ?_⟩
  have h := hpow (C + 1)
  rw [show C + 1 + 5 = C + 6 by omega] at h
  have h1 : C * (C + 7 + 1) ≤ (C + 1) * (C + 1) + 6 * C := by nlinarith
  have h2 : 2 ^ (C + 7) = 2 ^ (C + 6) * 2 := by
    rw [show C + 7 = (C + 6) + 1 by omega, Nat.pow_succ]
  omega

private theorem pdaDerivesN_prefix_replace {α σ Γ : Type} {M : PDA α σ Γ} :
    ∀ {n : ℕ} {q₁ q₂ : σ} {u rem₁ rem₂ : List α} {s₁ s₂ : List Γ},
      PDADerivesN M n ⟨q₁, u ++ rem₁, s₁⟩ ⟨q₂, rem₁, s₂⟩ →
      (∀ k c, k < n → PDADerivesN M k ⟨q₁, u ++ rem₁, s₁⟩ c → rem₁.length < c.input.length ∨ c.input = rem₁) →
      PDADerivesN M n ⟨q₁, u ++ rem₂, s₁⟩ ⟨q₂, rem₂, s₂⟩ := by
  intro n; induction n with
  | zero =>
      intro q₁ q₂ u rem₁ rem₂ s₁ s₂ h0 _
      generalize hc : PDAConfig.mk q₁ (u ++ rem₁) s₁ = c at h0
      cases h0
      have hq : q₁ = q₂ := congrArg PDAConfig.state hc
      have hi : u ++ rem₁ = rem₁ := congrArg PDAConfig.input hc
      have hs : s₁ = s₂ := congrArg PDAConfig.stack hc
      have hu : u = [] := by
        have hl := congrArg List.length hi; simp at hl; exact hl
      subst hq; subst hu; subst hs; exact .zero _
  | succ m ih =>
      intro q₁ q₂ u rem₁ rem₂ s₁ s₂ hn hlen
      cases hn with | succ hst hrem =>
      generalize hc1 : PDAConfig.mk q₁ (u ++ rem₁) s₁ = c1 at hst
      cases hst with
      | @epsilon q0 q' inp γ rest pushed hm =>
          cases hc1
          exact .succ (.epsilon hm) (ih hrem (fun k c hk hc => hlen (k + 1) c (by omega) (.succ (.epsilon hm) hc)))
      | @consume q0 q' a ws γ rest pushed hm =>
          have hq0 : q₁ = q0 := congrArg PDAConfig.state hc1
          have hi0 : u ++ rem₁ = a :: ws := congrArg PDAConfig.input hc1
          have hs0 : s₁ = γ :: rest := congrArg PDAConfig.stack hc1
          subst hq0; subst hs0
          cases u with
          | nil =>
              exfalso
              cases m with
              | zero =>
                  generalize hc2 : PDAConfig.mk q' ws (pushed ++ rest) = c2 at hrem
                  cases hrem
                  have hi2 : ws = rem₁ := congrArg PDAConfig.input hc2
                  have hl := congrArg List.length (hi0.trans (congrArg (a :: ·) hi2))
                  simp at hl
              | succ m' =>
                  have hst' : PDAStep M ⟨q₁, [] ++ rem₁, γ :: rest⟩ ⟨q', ws, pushed ++ rest⟩ := by
                    simp only [List.nil_append] at hi0 ⊢; rw [hi0]; exact .consume hm
                  rcases hlen 1 ⟨q', ws, pushed ++ rest⟩ (by omega) (.succ hst' (.zero _)) with hlt | heq
                  · have hl := congrArg List.length hi0; simp at hl hlt; omega
                  · dsimp only at heq
                    have hl := congrArg List.length (hi0.trans (congrArg (a :: ·) heq))
                    simp at hl
          | cons b us =>
              simp only [List.cons_append, List.cons.injEq] at hi0
              obtain ⟨rfl, rfl⟩ := hi0
              have hstep' : PDAStep M ⟨q₁, (b :: us) ++ rem₂, γ :: rest⟩ ⟨q', us ++ rem₂, pushed ++ rest⟩ :=
                .consume hm
              exact .succ hstep' (ih hrem (fun k c hk hc => hlen (k + 1) c (by omega) (.succ (.consume hm) hc)))

private theorem oneCounter_prefix_height {T σ : Type} [Fintype T] [Fintype σ]
    {M : PDA (T ⊕ Unit) σ (Option Unit)} (h1c : IsOneCounterPDA M) :
    ∃ K : ℕ, ∀ (u : List T) (rem : List (T ⊕ Unit)) (qf : σ),
      rem ≠ [] →
      PDADerives M ⟨M.start, u.map Sum.inl ++ rem, [none]⟩ ⟨qf, [], []⟩ →
      ∃ (q : σ) (h : ℕ), h ≤ u.length * K ∧
        (∀ rem' : List (T ⊕ Unit),
          PDADerives M ⟨M.start, u.map Sum.inl ++ rem', [none]⟩ ⟨q, rem', List.replicate h (some ()) ++ [none]⟩) ∧
        PDADerives M ⟨q, rem, List.replicate h (some ()) ++ [none]⟩ ⟨qf, [], []⟩ := by
  classical
  let B : ℕ :=
    (Finset.univ : Finset (σ × Option (T ⊕ Unit) × Option Unit)).sup fun x =>
      (M.step x.1 x.2.1 x.2.2).sup fun y => y.2.length
  have hB : ∀ q aOpt γ q' pushed, (q', pushed) ∈ M.step q aOpt γ → pushed.length ≤ B := by
    intro q aOpt γ q' pushed hm
    have h1 : pushed.length ≤ (M.step q aOpt γ).sup (fun y => y.2.length) :=
      Finset.le_sup (f := fun y : σ × List (Option Unit) => y.2.length) hm
    have h2 : (M.step q aOpt γ).sup (fun y => y.2.length) ≤ B :=
      Finset.le_sup (f := fun x : σ × Option (T ⊕ Unit) × Option Unit =>
        (M.step x.1 x.2.1 x.2.2).sup fun y => y.2.length) (Finset.mem_univ (q, aOpt, γ))
    exact le_trans h1 h2
  have hstep_le : ∀ {q₁ q₂ : σ} {w₁ w₂ : List (T ⊕ Unit)} {h₁ h₂ : ℕ},
      PDAStep M ⟨q₁, w₁, List.replicate h₁ (some ()) ++ [none]⟩
        ⟨q₂, w₂, List.replicate h₂ (some ()) ++ [none]⟩ → h₂ ≤ h₁ + B := by
    intro q₁ q₂ w₁ w₂ h₁ h₂ hst
    generalize hc1 : PDAConfig.mk q₁ w₁ (List.replicate h₁ (some ()) ++ [none]) = c1 at hst
    generalize hc2 : PDAConfig.mk q₂ w₂ (List.replicate h₂ (some ()) ++ [none]) = c2 at hst
    cases hst with
    | @consume _ _ a _ γ rest pushed hm =>
        have hp := hB _ _ _ _ _ hm
        have hs1 := congrArg PDAConfig.stack hc1; have hs2 := congrArg PDAConfig.stack hc2
        have hlen1 := congrArg List.length hs1; have hlen2 := congrArg List.length hs2
        simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hlen1 hlen2
        omega
    | @epsilon _ _ _ γ rest pushed hm =>
        have hp := hB _ _ _ _ _ hm
        have hs1 := congrArg PDAConfig.stack hc1; have hs2 := congrArg PDAConfig.stack hc2
        have hlen1 := congrArg List.length hs1; have hlen2 := congrArg List.length hs2
        simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hlen1 hlen2
        omega
  have heps_bound : ∀ {L n : ℕ} {q₀ qL qf : σ} {w : List (T ⊕ Unit)} {h₀ hL : ℕ},
      PDADerivesN M L ⟨q₀, w, List.replicate h₀ (some ()) ++ [none]⟩
        ⟨qL, w, List.replicate hL (some ()) ++ [none]⟩ →
      PDADerivesN M n ⟨q₀, w, List.replicate h₀ (some ()) ++ [none]⟩ ⟨qf, [], []⟩ →
      (∀ k c, k ≤ L → PDADerivesN M k ⟨q₀, w, List.replicate h₀ (some ()) ++ [none]⟩ c →
        c.input = w ∧ ∃ h : ℕ, c.stack = List.replicate h (some ()) ++ [none]) →
      hL ≤ h₀ + (Fintype.card σ + 1) * B := by
    intro L n q₀ qL qf w h₀ hL hseg hacc hall
    have hcfg : ∀ k : ℕ, k ≤ L → ∃ c, PDADerivesN M k ⟨q₀, w, List.replicate h₀ (some ()) ++ [none]⟩ c := by
      intro k hk; induction k with
      | zero => exact ⟨_, .zero _⟩
      | succ j ih =>
          rcases ih (by omega) with ⟨c, hc⟩
          have hrem := pdaDerivesN_det_sub h1c.1 hc hseg (by omega)
          cases hLj : L - j with
          | zero => omega
          | succ d => rw [hLj] at hrem; cases hrem with
              | succ hs _ => exact ⟨_, pdaDerivesN_trans hc (.succ hs (.zero _))⟩
    let qAt : ℕ → σ := fun k => if hk : k ≤ L then (hcfg k hk).choose.state else qL
    let hAt : ℕ → ℕ := fun k => if hk : k ≤ L then (hall k _ hk (hcfg k hk).choose_spec).2.choose else hL
    have hreach : ∀ k (hk : k ≤ L),
        PDADerivesN M k ⟨q₀, w, List.replicate h₀ (some ()) ++ [none]⟩
          ⟨qAt k, w, List.replicate (hAt k) (some ()) ++ [none]⟩ := by
      intro k hk
      have hc := (hcfg k hk).choose_spec
      have ha := hall k _ hk hc
      have hq : qAt k = (hcfg k hk).choose.state := by simp [qAt, hk]
      have hh : hAt k = ha.2.choose := by simp [hAt, hk]
      have hceq : (hcfg k hk).choose = ⟨qAt k, w, List.replicate (hAt k) (some ()) ++ [none]⟩ := by
        cases hc0 : (hcfg k hk).choose with | mk qs is ss =>
        have h1 : is = w := by simpa [hc0] using ha.1
        have h2 : ss = List.replicate (hAt k) (some ()) ++ [none] := by
          rw [hh]; simpa [hc0] using ha.2.choose_spec
        have h3 : qs = qAt k := by rw [hq, hc0]
        rw [h1, h2, h3]
      exact hceq ▸ hc
    have h0_eq : hAt 0 = h₀ := by
      have h0 := hreach 0 (Nat.zero_le L)
      generalize hc0 : PDAConfig.mk q₀ w (List.replicate h₀ (some ()) ++ [none]) = c0 at h0
      cases h0
      have hs := congrArg PDAConfig.stack hc0; have hl := congrArg List.length hs; simp at hl; exact hl.symm
    have hL_eq : hAt L = hL := by
      have h1 := pdaDerivesN_det_sub h1c.1 (hreach L (le_refl L)) hseg (le_refl L)
      rw [Nat.sub_self] at h1
      generalize hc1 : PDAConfig.mk (qAt L) w (List.replicate (hAt L) (some ()) ++ [none]) = c1 at h1
      cases h1
      have hs := congrArg PDAConfig.stack hc1; have hl := congrArg List.length hs; simp at hl; exact hl
    have hstepAt : ∀ i, i < L → hAt (i + 1) ≤ hAt i + B := by
      intro i hi
      have hsub := pdaDerivesN_det_sub h1c.1 (hreach i (by omega)) (hreach (i + 1) (by omega)) (by omega)
      rw [show i + 1 - i = 1 by omega] at hsub
      cases hsub with | succ hs hr => cases hr; exact hstep_le hs
    have hnoRep : ∀ (s0 : ℕ), s0 ≤ L → (∀ t, s0 ≤ t → t ≤ L → 1 ≤ hAt t) →
        ∀ i j, i < j → j ≤ L - s0 → (∀ t, i ≤ t → t ≤ L - s0 → hAt (s0 + i) ≤ hAt (s0 + t)) →
          qAt (s0 + i) ≠ qAt (s0 + j) := by
      intro s0 hs0 hpos i j hij hjL hmin hqeq
      have hsub := pdaDerivesN_det_sub h1c.1 (hreach (s0 + i) (by omega)) (hreach (s0 + j) (by omega)) (by omega)
      rw [show s0 + j - (s0 + i) = j - i by omega, ← hqeq] at hsub
      obtain ⟨_, hrem⟩ := pdaDerivesN_det_split_to_empty h1c.1 (hreach (s0 + i) (by omega)) hacc
      refine oneCounter_eps_positive_no_nondec_repeat h1c (by omega) (hmin j (le_of_lt hij) hjL) ?_ hsub hrem
      intro t c ht hc
      have htot := pdaDerivesN_trans (hreach (s0 + i) (by omega)) hc
      have hsub0 := pdaDerivesN_det_sub h1c.1 htot (hreach (s0 + i + t) (by omega)) (le_refl _)
      rw [Nat.sub_self] at hsub0
      generalize hcc : PDAConfig.mk (qAt (s0 + i + t)) w
        (List.replicate (hAt (s0 + i + t)) (some ()) ++ [none]) = c' at hsub0
      cases hsub0
      exact ⟨hAt (s0 + i + t), hpos (s0 + i + t) (by omega) (by omega),
        by rw [← hcc], by rw [← hcc]⟩
    by_cases hzero : ∃ t, t ≤ L ∧ hAt t = 0
    · let Z := (Finset.range (L + 1)).filter fun t => hAt t = 0
      have hZne : Z.Nonempty := by
        rcases hzero with ⟨t, htL, ht0⟩
        exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ht0⟩⟩
      let t₀ := Z.max' hZne
      have ht₀_mem := Finset.mem_filter.mp (Finset.max'_mem Z hZne)
      have ht₀L : t₀ ≤ L := by have := Finset.mem_range.mp ht₀_mem.1; omega
      have ht₀0 : hAt t₀ = 0 := ht₀_mem.2
      by_cases heqL : t₀ = L
      · rw [← hL_eq, ← heqL, ht₀0]; exact Nat.zero_le _
      · have hpos : ∀ t, t₀ + 1 ≤ t → t ≤ L → 1 ≤ hAt t := by
          intro t ht1 htL; by_contra hlt
          have h0 : hAt t = 0 := by omega
          have hmem : t ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h0⟩
          have hle := Finset.le_max' Z t hmem; omega
        have hb := oneCounter_suffix_min_bound (L - (t₀ + 1)) B
          (fun k => hAt (t₀ + 1 + k)) (fun k => qAt (t₀ + 1 + k))
          (fun i hi => by simpa [Nat.add_assoc] using hstepAt (t₀ + 1 + i) (by omega))
          (hnoRep (t₀ + 1) (by omega) hpos)
        rw [show t₀ + 1 + (L - (t₀ + 1)) = L by omega, hL_eq, Nat.add_zero] at hb
        have hst1 := hstepAt t₀ (by omega); rw [ht₀0, Nat.zero_add] at hst1
        nlinarith
    · push Not at hzero
      have hpos : ∀ t, 0 ≤ t → t ≤ L → 1 ≤ hAt t := fun t _ htL => Nat.pos_of_ne_zero (hzero t htL)
      have hb := oneCounter_suffix_min_bound L B (fun k => hAt (0 + k)) (fun k => qAt (0 + k))
        (fun i hi => by simpa using hstepAt i hi) (hnoRep 0 (Nat.zero_le L) hpos)
      simp only [Nat.zero_add, hL_eq, h0_eq] at hb; nlinarith
  refine ⟨(Fintype.card σ + 2) * B, fun u rem qf hrem_ne hder => ?_⟩
  rcases (pdaDerives_iff_exists_n M).mp hder with ⟨n, hn⟩
  have haux : ∀ (u : List T) (n : ℕ) (q₀ : σ) (h₀ : ℕ),
      PDADerivesN M n ⟨q₀, u.map Sum.inl ++ rem, List.replicate h₀ (some ()) ++ [none]⟩ ⟨qf, [], []⟩ →
      (∀ k c, k ≤ n → PDADerivesN M k ⟨q₀, u.map Sum.inl ++ rem, List.replicate h₀ (some ()) ++ [none]⟩ c →
        c.stack = [] ∨ ∃ h, c.stack = List.replicate h (some ()) ++ [none]) →
      ∃ (q : σ) (h : ℕ), h ≤ h₀ + u.length * ((Fintype.card σ + 2) * B) ∧
        (∀ rem' : List (T ⊕ Unit),
          PDADerives M ⟨q₀, u.map Sum.inl ++ rem', List.replicate h₀ (some ()) ++ [none]⟩
            ⟨q, rem', List.replicate h (some ()) ++ [none]⟩) ∧
        PDADerives M ⟨q, rem, List.replicate h (some ()) ++ [none]⟩ ⟨qf, [], []⟩ := by
    intro u; induction u with
    | nil =>
        intro n q₀ h₀ hn _
        exact ⟨q₀, h₀, by simp, fun _ => .refl, (pdaDerives_iff_exists_n M).mpr ⟨n, hn⟩⟩
    | cons a us ih =>
        intro n q₀ h₀ hn hstack
        have hfind : ∀ (m : ℕ) (q : σ) (h : ℕ),
            PDADerivesN M m ⟨q, Sum.inl a :: (us.map Sum.inl ++ rem), List.replicate h (some ()) ++ [none]⟩
              ⟨qf, [], []⟩ →
            (∀ k c, k ≤ m → PDADerivesN M k
                ⟨q, Sum.inl a :: (us.map Sum.inl ++ rem), List.replicate h (some ()) ++ [none]⟩ c →
              c.stack = [] ∨ ∃ h', c.stack = List.replicate h' (some ()) ++ [none]) →
            ∃ (L : ℕ) (q1 q2 : σ) (h1 h2 : ℕ) (m2 : ℕ), L + 1 + m2 = m ∧
              PDADerivesN M L ⟨q, Sum.inl a :: (us.map Sum.inl ++ rem), List.replicate h (some ()) ++ [none]⟩
                ⟨q1, Sum.inl a :: (us.map Sum.inl ++ rem), List.replicate h1 (some ()) ++ [none]⟩ ∧
              (∀ k c, k ≤ L → PDADerivesN M k
                  ⟨q, Sum.inl a :: (us.map Sum.inl ++ rem), List.replicate h (some ()) ++ [none]⟩ c →
                c.input = Sum.inl a :: (us.map Sum.inl ++ rem) ∧
                  ∃ h', c.stack = List.replicate h' (some ()) ++ [none]) ∧
              PDAStep M ⟨q1, Sum.inl a :: (us.map Sum.inl ++ rem), List.replicate h1 (some ()) ++ [none]⟩
                ⟨q2, us.map Sum.inl ++ rem, List.replicate h2 (some ()) ++ [none]⟩ ∧
              PDADerivesN M m2 ⟨q2, us.map Sum.inl ++ rem, List.replicate h2 (some ()) ++ [none]⟩ ⟨qf, [], []⟩ := by
          intro m; induction m with
          | zero =>
              intro q h hrun _
              generalize hc0 : PDAConfig.mk q (Sum.inl a :: (us.map Sum.inl ++ rem))
                (List.replicate h (some ()) ++ [none]) = c0 at hrun
              cases hrun; have hi := congrArg PDAConfig.input hc0; simp at hi
          | succ m' ihf =>
              intro q h hrun hst
              cases hrun with | succ hs hr =>
              have hs_ne : ∀ {q' w' s'}, PDADerivesN M m' ⟨q', w', s'⟩ ⟨qf, [], []⟩ → w' ≠ [] → s' ≠ [] := by
                intro q' w' s' hd hw' hs'
                subst hs'; cases m' with
                | zero =>
                    generalize hc0 : PDAConfig.mk q' w' [] = c0 at hd
                    cases hd; exact hw' (congrArg PDAConfig.input hc0)
                | succ _ => cases hd with | succ hs0 _ => exact not_pdaStep_nil_stack hs0
              have hs_copy := hs
              generalize hc0 : PDAConfig.mk q (Sum.inl a :: (us.map Sum.inl ++ rem))
                (List.replicate h (some ()) ++ [none]) = c0 at hs_copy
              cases hs_copy with
              | @consume q0 q' tok ws γ rest pushed hm =>
                  have hq0 : q = q0 := congrArg PDAConfig.state hc0
                  have hi0 : Sum.inl a :: (us.map Sum.inl ++ rem) = tok :: ws := congrArg PDAConfig.input hc0
                  have hs0 : List.replicate h (some ()) ++ [none] = γ :: rest := congrArg PDAConfig.stack hc0
                  obtain ⟨rfl, rfl⟩ := List.cons.inj hi0; subst hq0
                  have hne_w : us.map Sum.inl ++ rem ≠ [] := fun hnil => hrem_ne (List.append_eq_nil_iff.mp hnil).2
                  have hstepC : PDAStep M ⟨q, Sum.inl a :: (us.map Sum.inl ++ rem),
                      List.replicate h (some ()) ++ [none]⟩ ⟨q', us.map Sum.inl ++ rem, pushed ++ rest⟩ := by
                    rw [hs0]; exact .consume hm
                  rcases hst 1 _ (by omega) (.succ hstepC (.zero _)) with hnil | ⟨h2, hs2⟩
                  · exact False.elim (hs_ne hr hne_w hnil)
                  · dsimp only at hs2
                    have hr' : PDADerivesN M m'
                        ⟨q', us.map Sum.inl ++ rem, List.replicate h2 (some ()) ++ [none]⟩ ⟨qf, [], []⟩ := by
                      simpa [← hs2] using hr
                    have hstepC' : PDAStep M ⟨q, Sum.inl a :: (us.map Sum.inl ++ rem),
                        List.replicate h (some ()) ++ [none]⟩
                        ⟨q', us.map Sum.inl ++ rem, List.replicate h2 (some ()) ++ [none]⟩ := by
                      simpa [← hs2] using hstepC
                    rw [← hs0]
                    refine ⟨0, q, q', h, h2, m', by omega, .zero _, ?_, hstepC', hr'⟩
                    intro k c hk hc; obtain rfl : k = 0 := by omega
                    cases hc; exact ⟨rfl, h, rfl⟩
              | @epsilon q0 q' inp γ rest pushed hm =>
                  have hq0 : q = q0 := congrArg PDAConfig.state hc0
                  have hi0 : Sum.inl a :: (us.map Sum.inl ++ rem) = inp := congrArg PDAConfig.input hc0
                  have hs0 : List.replicate h (some ()) ++ [none] = γ :: rest := congrArg PDAConfig.stack hc0
                  subst hq0; subst hi0
                  have hstepE : PDAStep M ⟨q, Sum.inl a :: (us.map Sum.inl ++ rem),
                      List.replicate h (some ()) ++ [none]⟩
                      ⟨q', Sum.inl a :: (us.map Sum.inl ++ rem), pushed ++ rest⟩ := by
                    rw [hs0]; exact .epsilon hm
                  rcases hst 1 _ (by omega) (.succ hstepE (.zero _)) with hnil | ⟨h1, hs1⟩
                  · exact False.elim (hs_ne hr (List.cons_ne_nil _ _) hnil)
                  · dsimp only at hs1
                    have hstepE' : PDAStep M ⟨q, Sum.inl a :: (us.map Sum.inl ++ rem),
                        List.replicate h (some ()) ++ [none]⟩
                        ⟨q', Sum.inl a :: (us.map Sum.inl ++ rem), List.replicate h1 (some ()) ++ [none]⟩ := by
                      simpa [← hs1] using hstepE
                    have hr' : PDADerivesN M m' ⟨q', Sum.inl a :: (us.map Sum.inl ++ rem),
                        List.replicate h1 (some ()) ++ [none]⟩ ⟨qf, [], []⟩ := by
                      simpa [← hs1] using hr
                    rcases ihf q' h1 hr' (fun k c hk hc => hst (k + 1) c (by omega) (.succ hstepE' hc)) with
                      ⟨L, q1, q2, hL, h2, m2, hsum, dL, hallL, hcon, d2⟩
                    rw [← hs0]
                    refine ⟨L + 1, q1, q2, hL, h2, m2, by omega, .succ hstepE' dL, ?_, hcon, d2⟩
                    intro k c hk hc; cases k with
                    | zero => cases hc; exact ⟨rfl, h, rfl⟩
                    | succ k' =>
                        cases hc with | succ hs' hr' =>
                        have hceq := pdaStep_det h1c.1 hs' hstepE'
                        rw [hceq] at hr'
                        exact hallL k' c (by omega) hr'
        rcases hfind n q₀ h₀ hn hstack with ⟨L, q1, q2, h1, h2, m2, hsum, dL, hallL, hcon, d2⟩
        have hh1 : h1 ≤ h₀ + (Fintype.card σ + 1) * B := heps_bound dL hn hallL
        have hh2 : h2 ≤ h1 + B := hstep_le hcon
        have hstack2 : ∀ k c, k ≤ m2 →
            PDADerivesN M k ⟨q2, us.map Sum.inl ++ rem, List.replicate h2 (some ()) ++ [none]⟩ c →
            c.stack = [] ∨ ∃ h, c.stack = List.replicate h (some ()) ++ [none] := by
          intro k c hk hc
          have hcomb := pdaDerivesN_trans dL (.succ hcon hc)
          have hlen_eq : L + (k + 1) = L + 1 + k := by omega
          rw [hlen_eq] at hcomb
          exact hstack (L + 1 + k) c (by omega) (by simpa using hcomb)
        rcases ih m2 q2 h2 d2 hstack2 with ⟨q, h, hle, hpref, hsuf⟩
        refine ⟨q, h, by simp only [List.length_cons]; nlinarith, fun rem' => ?_, hsuf⟩
        have hstep_full : PDADerivesN M (L + 1)
            ⟨q₀, [Sum.inl a] ++ (us.map Sum.inl ++ rem), List.replicate h₀ (some ()) ++ [none]⟩
            ⟨q2, us.map Sum.inl ++ rem, List.replicate h2 (some ()) ++ [none]⟩ := by
          simpa using pdaDerivesN_trans dL (.succ hcon (.zero _))
        have hrep : PDADerivesN M (L + 1)
            ⟨q₀, [Sum.inl a] ++ (us.map Sum.inl ++ rem'), List.replicate h₀ (some ()) ++ [none]⟩
            ⟨q2, us.map Sum.inl ++ rem', List.replicate h2 (some ()) ++ [none]⟩ := by
          refine pdaDerivesN_prefix_replace hstep_full (fun k c hk hc => ?_)
          have h1' := (hallL k c (by omega) hc).1
          left; rw [h1']; simp
        exact ((pdaDerives_iff_exists_n M).mpr ⟨L + 1, by simpa using hrep⟩).trans (hpref rem')
  simpa using haux u n M.start 0 hn (fun k c _ hc => oneCounter_stack_form h1c hc)

/-- `OneCounter ⊊ DCFL`: `L_wcwR` is deterministic context-free but NOT `IsOneCounterDCFL`. -/
theorem L_wcwR_dcfl_not_oneCounter : IsDeterministicContextFree L_wcwR ∧ ¬ IsOneCounterDCFL L_wcwR := by
  constructor
  · let M : PDA (Fin 3 ⊕ Unit) Bool (Option Bool) :=
      { start := false, startStack := none
        step := fun q aOpt top => match q, aOpt, top with
          | false, some (.inl 0), top => {(false, [some false, top])}
          | false, some (.inl 1), top => {(false, [some true, top])}
          | false, some (.inl 2), top => {(true, [top])}
          | true, some (.inl 0), some false => {(true, [])}
          | true, some (.inl 1), some true => {(true, [])}
          | true, some (.inr ()), none => {(true, [])}
          | _, _, _ => ∅ }
    have hdet : M.IsDeterministic := by
      refine ⟨fun _ _ => by simp [M], fun q a top => ?_, fun _ _ h => by simp [M] at h⟩
      cases q <;> cases a with
      | inl x => fin_cases x <;> cases top with
        | none => simp [M] | some b => cases b <;> simp [M]
      | inr u => cases u; cases top <;> simp [M]
    let enc : Bool → Fin 3 := fun b => if b then 1 else 0
    have hpop : ∀ (s : List Bool) (w : List (Fin 3 ⊕ Unit)),
        (∃ qf, PDADerives M ⟨true, w, s.map some ++ [none]⟩ ⟨qf, [], []⟩) ↔
        w = endMarkerEncode (s.map enc) := by
      intro s; induction s with
      | nil =>
          intro w; constructor
          · rintro ⟨qf, hder⟩; rcases (pdaDerives_iff_exists_n M).mp hder with ⟨m, hm⟩
            cases m with
            | zero => cases hm
            | succ m' => cases hm with | succ h1 hrem => cases h1 with
              | epsilon hmE => simp [M] at hmE
              | @consume _ _ tok _ _ _ _ hmC => cases tok with
                | inl x => fin_cases x <;> simp [M] at hmC
                | inr u =>
                    cases u; simp only [M, Finset.mem_singleton, Prod.mk.injEq] at hmC
                    obtain ⟨rfl, rfl⟩ := hmC
                    cases m' with
                    | zero => cases hrem; rfl
                    | succ _ => cases hrem with | succ h2 _ => exact False.elim (not_pdaStep_nil_stack h2)
          · rintro rfl
            exact ⟨true, .single (by simpa [endMarkerEncode] using (PDAStep.consume (M := M) (q := true)
              (q' := true) (a := .inr ()) (w := []) (γ := none) (s := []) (pushed := []) (by simp [M])))⟩
      | cons b bs ih =>
          intro w; constructor
          · rintro ⟨qf, hder⟩; rcases (pdaDerives_iff_exists_n M).mp hder with ⟨m, hm⟩
            cases m with
            | zero => cases hm
            | succ m' => cases hm with | succ h1 hrem => cases h1 with
              | epsilon hmE => simp [M] at hmE
              | @consume _ _ tok ws _ _ _ hmC => cases tok with
                | inr u => cases u; simp [M] at hmC
                | inl x =>
                    cases b <;> fin_cases x <;> simp [M] at hmC
                    · obtain ⟨rfl, rfl⟩ := hmC
                      have hws := (ih ws).mp ⟨qf, (pdaDerives_iff_exists_n M).mpr ⟨m', by simpa using hrem⟩⟩
                      simp [endMarkerEncode, enc, hws]
                    · obtain ⟨rfl, rfl⟩ := hmC
                      have hws := (ih ws).mp ⟨qf, (pdaDerives_iff_exists_n M).mpr ⟨m', by simpa using hrem⟩⟩
                      simp [endMarkerEncode, enc, hws]
          · rintro rfl
            rcases (ih (endMarkerEncode (bs.map enc))).mpr rfl with ⟨qf, drem⟩
            have hst : PDAStep M ⟨true, endMarkerEncode ((b :: bs).map enc), some b :: (bs.map some ++ [none])⟩
                ⟨true, endMarkerEncode (bs.map enc), bs.map some ++ [none]⟩ := by
              cases b with
              | false =>
                  simpa [endMarkerEncode, enc] using (PDAStep.consume (M := M) (q := true) (q' := true)
                    (a := .inl 0) (w := endMarkerEncode (bs.map enc)) (γ := some false)
                    (s := bs.map some ++ [none]) (pushed := []) (by simp [M]))
              | true =>
                  simpa [endMarkerEncode, enc] using (PDAStep.consume (M := M) (q := true) (q' := true)
                    (a := .inl 1) (w := endMarkerEncode (bs.map enc)) (γ := some true)
                    (s := bs.map some ++ [none]) (pushed := []) (by simp [M]))
            exact ⟨qf, .head hst drem⟩
    have hpush : ∀ (s : List Bool) (w : List (Fin 3 ⊕ Unit)),
        (∃ qf, PDADerives M ⟨false, w, s.map some ++ [none]⟩ ⟨qf, [], []⟩) ↔
        ∃ u : List Bool, w = endMarkerEncode (u.map enc ++ [2] ++ (u.reverse ++ s).map enc) := by
      intro s w; constructor
      · rintro ⟨qf, hder⟩; rcases (pdaDerives_iff_exists_n M).mp hder with ⟨m, hm⟩; clear hder
        induction m generalizing s w with
        | zero =>
            generalize hs0 : s.map some ++ [none] = stk at hm
            cases hm; simp at hs0
        | succ m' ih =>
            generalize hs0 : s.map some ++ [none] = stk at hm
            cases hm with | succ h1 hrem => cases h1 with
            | epsilon hmE => simp [M] at hmE
            | @consume _ q' tok ws γ rest pushed hmC => cases tok with
              | inr u => cases u; simp [M] at hmC
              | inl x =>
                  fin_cases x
                  · simp [M] at hmC; obtain ⟨rfl, rfl⟩ := hmC
                    rcases ih (false :: s) ws (by simpa [hs0] using hrem) with ⟨u, rfl⟩
                    exact ⟨false :: u, by simp [endMarkerEncode, enc, List.reverse_cons, List.append_assoc]⟩
                  · simp [M] at hmC; obtain ⟨rfl, rfl⟩ := hmC
                    rcases ih (true :: s) ws (by simpa [hs0] using hrem) with ⟨u, rfl⟩
                    exact ⟨true :: u, by simp [endMarkerEncode, enc, List.reverse_cons, List.append_assoc]⟩
                  · simp [M] at hmC; obtain ⟨rfl, rfl⟩ := hmC
                    have hws := (hpop s ws).mp ⟨qf, (pdaDerives_iff_exists_n M).mpr ⟨m', by simpa [hs0] using hrem⟩⟩
                    exact ⟨[], by simpa [endMarkerEncode] using hws⟩
      · rintro ⟨u, rfl⟩; induction u generalizing s with
        | nil =>
            rcases (hpop s (endMarkerEncode (s.map enc))).mpr rfl with ⟨qf, drem⟩
            have hst : PDAStep M ⟨false, Sum.inl 2 :: endMarkerEncode (s.map enc), s.map some ++ [none]⟩
                ⟨true, endMarkerEncode (s.map enc), s.map some ++ [none]⟩ := by
              cases hs : s.map some ++ [none] with
              | nil => simp at hs
              | cons γ rest => simpa [← hs] using (PDAStep.consume (M := M) (q := false) (q' := true)
                  (a := .inl 2) (w := endMarkerEncode (s.map enc)) (γ := γ) (s := rest) (pushed := [γ]) (by simp [M]))
            exact ⟨qf, .head (by simpa [endMarkerEncode] using hst) drem⟩
        | cons b us ih =>
            rcases ih (b :: s) with ⟨qf, drem⟩
            have hst : PDAStep M
                ⟨false, endMarkerEncode ((b :: us).map enc ++ [2] ++ ((b :: us).reverse ++ s).map enc),
                  s.map some ++ [none]⟩
                ⟨false, endMarkerEncode (us.map enc ++ [2] ++ (us.reverse ++ (b :: s)).map enc),
                  (b :: s).map some ++ [none]⟩ := by
              have hw : endMarkerEncode ((b :: us).map enc ++ [2] ++ ((b :: us).reverse ++ s).map enc) =
                  Sum.inl (enc b) :: endMarkerEncode (us.map enc ++ [2] ++ (us.reverse ++ (b :: s)).map enc) := by
                simp [endMarkerEncode, List.reverse_cons, List.append_assoc]
              rw [hw]
              cases hs : s.map some ++ [none] with
              | nil => simp at hs
              | cons γ rest =>
                  cases b with
                  | false =>
                      have h0 : Sum.inl (enc false) = (Sum.inl (0 : Fin 3) : Fin 3 ⊕ Unit) := rfl
                      have hst1 : (false :: s).map some ++ [none] = [some false, γ] ++ rest := by
                        simp [← hs]
                      rw [h0, hst1]
                      exact PDAStep.consume (M := M) (q := false) (q' := false) (a := .inl 0)
                        (w := endMarkerEncode (us.map enc ++ [2] ++ (us.reverse ++ false :: s).map enc))
                        (γ := γ) (s := rest) (pushed := [some false, γ]) (by simp [M])
                  | true =>
                      have h1 : Sum.inl (enc true) = (Sum.inl (1 : Fin 3) : Fin 3 ⊕ Unit) := rfl
                      have hst1 : (true :: s).map some ++ [none] = [some true, γ] ++ rest := by
                        simp [← hs]
                      rw [h1, hst1]
                      exact PDAStep.consume (M := M) (q := false) (q' := false) (a := .inl 1)
                        (w := endMarkerEncode (us.map enc ++ [2] ++ (us.reverse ++ true :: s).map enc))
                        (γ := γ) (s := rest) (pushed := [some true, γ]) (by simp [M])
            exact ⟨qf, .head hst drem⟩
    refine ⟨Bool, Option Bool, inferInstance, inferInstance, M, hdet,
      ⟨Finset.univ, fun _ _ _ hx => False.elim (hx (Finset.mem_univ _))⟩, ?_⟩
    ext z; have h0 := hpush [] z; simp only [List.map_nil, List.nil_append, List.append_nil] at h0
    change (∃ qf, PDADerives M ⟨false, z, [none]⟩ ⟨qf, [], []⟩) ↔ _; rw [h0]
    exact ⟨fun ⟨u, h⟩ => ⟨_, ⟨u, rfl⟩, h.symm⟩, fun ⟨_, ⟨u, rfl⟩, h⟩ => ⟨u, h.symm⟩⟩
  · rintro ⟨σ, _, M, h1c, hacc⟩
    rcases oneCounter_prefix_height h1c with ⟨K, hK⟩
    rcases exp_beats_linear (Fintype.card σ * (K + 1)) with ⟨m, hm⟩
    let enc : Bool → Fin 3 := fun b => if b then 1 else 0
    have henc_inj : Function.Injective enc := by intro a b h; cases a <;> cases b <;> simp [enc] at h ⊢
    have hwit : ∀ g : Fin m → Bool, ∃ (q : σ) (h : Fin (m * K + 1)),
        (∀ rem' : List (Fin 3 ⊕ Unit),
          PDADerives M ⟨M.start, ((List.ofFn g).map enc).map Sum.inl ++ rem', [none]⟩
            ⟨q, rem', List.replicate h.1 (some ()) ++ [none]⟩) ∧
        ∃ qf, PDADerives M
          ⟨q, endMarkerEncode ([2] ++ (List.ofFn g).reverse.map enc), List.replicate h.1 (some ()) ++ [none]⟩
          ⟨qf, [], []⟩ := by
      intro g
      have hmem : endMarkerEncode ((List.ofFn g).map enc ++ [2] ++ (List.ofFn g).reverse.map enc) ∈ M.accepts := by
        rw [hacc]; exact ⟨_, ⟨List.ofFn g, rfl⟩, rfl⟩
      rcases hmem with ⟨qf, hder⟩
      have hsplit : endMarkerEncode ((List.ofFn g).map enc ++ [2] ++ (List.ofFn g).reverse.map enc) =
          ((List.ofFn g).map enc).map Sum.inl ++ endMarkerEncode ([2] ++ (List.ofFn g).reverse.map enc) := by
        simp [endMarkerEncode, List.map_append, List.append_assoc]
      rw [hsplit, h1c.2.1] at hder
      rcases hK ((List.ofFn g).map enc) (endMarkerEncode ([2] ++ (List.ofFn g).reverse.map enc)) qf
        (by simp [endMarkerEncode]) hder with ⟨q, h, hle, hpref, hsuf⟩
      have hlen : ((List.ofFn g).map enc).length = m := by simp
      rw [hlen] at hle
      exact ⟨q, ⟨h, by omega⟩, hpref, qf, hsuf⟩
    let F : (Fin m → Bool) → σ × Fin (m * K + 1) := fun g => ((hwit g).choose, (hwit g).choose_spec.choose)
    have hinj : Function.Injective F := by
      intro g₁ g₂ hEq
      have h1 := (hwit g₁).choose_spec.choose_spec
      have h2 := (hwit g₂).choose_spec.choose_spec
      have hq : (hwit g₁).choose = (hwit g₂).choose := congrArg Prod.fst hEq
      have hh : (hwit g₁).choose_spec.choose.1 = (hwit g₂).choose_spec.choose.1 :=
        congrArg (fun p => p.2.1) hEq
      have dpref := h2.1 (endMarkerEncode ([2] ++ (List.ofFn g₁).reverse.map enc))
      rcases h1.2 with ⟨qf₁, dsuf⟩
      have hpair : (((hwit g₁).choose, (hwit g₁).choose_spec.choose.1) : σ × ℕ) =
          ((hwit g₂).choose, (hwit g₂).choose_spec.choose.1) := Prod.ext hq hh
      have dsuf' : PDADerives M ⟨(hwit g₂).choose, endMarkerEncode ([2] ++ (List.ofFn g₁).reverse.map enc),
          List.replicate (hwit g₂).choose_spec.choose.1 (some ()) ++ [none]⟩ ⟨qf₁, [], []⟩ :=
        (congrArg (fun p : σ × ℕ => PDADerives M ⟨p.1,
          endMarkerEncode ([2] ++ (List.ofFn g₁).reverse.map enc),
          List.replicate p.2 (some ()) ++ [none]⟩ ⟨qf₁, [], []⟩) hpair).mp dsuf
      have hsplit2 : endMarkerEncode ((List.ofFn g₂).map enc ++ [2] ++ (List.ofFn g₁).reverse.map enc) =
          ((List.ofFn g₂).map enc).map Sum.inl ++ endMarkerEncode ([2] ++ (List.ofFn g₁).reverse.map enc) := by
        simp [endMarkerEncode, List.map_append, List.append_assoc]
      have hcomb : endMarkerEncode ((List.ofFn g₂).map enc ++ [2] ++ (List.ofFn g₁).reverse.map enc) ∈ M.accepts :=
        ⟨qf₁, by rw [hsplit2, h1c.2.1]; exact dpref.trans dsuf'⟩
      rw [hacc] at hcomb; rcases hcomb with ⟨w, ⟨u, rfl⟩, hweq⟩
      have hword := endMarkerEncode_injective hweq
      have hpre : (List.ofFn g₂).map enc = u.map enc := by
        have hlen_u : u.length = m := by
          have hl := congrArg List.length hword; simp at hl; omega
        have htk := congrArg (List.take m) hword
        rw [List.append_assoc, List.take_append_of_le_length (by simp [hlen_u]),
          List.take_of_length_le (by simp [hlen_u]), List.append_assoc,
          List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)] at htk
        exact htk.symm
      have hsuf_eq : (List.ofFn g₁).reverse.map enc = u.reverse.map enc := by
        have hlen_u : u.length = m := by
          have hl := congrArg List.length hword; simp at hl; omega
        have hdr := congrArg (List.drop (m + 1)) hword
        rw [List.drop_append_of_le_length (by simp [hlen_u]),
          List.drop_of_length_le (by simp [hlen_u]), List.nil_append,
          List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp), List.nil_append] at hdr
        exact hdr.symm
      have hu2 : List.ofFn g₂ = u := List.map_injective_iff.mpr henc_inj hpre
      have hu1 : List.ofFn g₁ = u := List.reverse_injective (List.map_injective_iff.mpr henc_inj hsuf_eq)
      exact List.ofFn_injective (hu1.trans hu2.symm)
    have hcard := Fintype.card_le_of_injective F hinj
    simp only [Fintype.card_pi, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin] at hcard
    have hpow2 : (∏ _ : Fin m, 2) = 2 ^ m := by simp
    rw [hpow2] at hcard
    have hbound : Fintype.card σ * (m * K + 1) ≤ Fintype.card σ * (K + 1) * (m + 1) := by nlinarith
    omega


/-- Packaged strict hierarchy `REG ⊊ OneCounter ⊊ DCFL`: regular languages embed into one-counter
DPDAs (`regular_subset_oneCounter`), one-counter DPDAs embed into `DCFL` (`oneCounter_subset_dcfl`),
`L_anbn_bin` separates `OneCounter \ REG`, and `L_wcwR` separates `DCFL \ OneCounter`. -/
theorem oneCounter_strict_hierarchy :
    (∀ {T : Type} [Fintype T] {L : Language T}, L.IsRegular → IsOneCounterDCFL L) ∧
    (∀ {T : Type} [Fintype T] {L : Language T}, IsOneCounterDCFL L → IsDeterministicContextFree L) ∧
    (IsOneCounterDCFL L_anbn_bin ∧ ¬ L_anbn_bin.IsRegular) ∧
    (IsDeterministicContextFree L_wcwR ∧ ¬ IsOneCounterDCFL L_wcwR) :=
  ⟨fun hR => regular_subset_oneCounter hR,
   fun h1 => oneCounter_subset_dcfl h1,
   L_anbn_oneCounter_not_regular,
   L_wcwR_dcfl_not_oneCounter⟩

end OneCounterStrictHierarchy

/-! ## Section 3: `atlas-lean` Discharge, Peano-Free Unified Atlas, & Grand-Barrier Capstone -/
section UnifiedDPDAChomskyBarriersAtlas

/-- Re-export of the binary (`Fin 2`, `|Σ| = 2`) `DCFL ⊊ CFL` separation discharging
`facebookresearch/atlas-lean` `WantedExt/TheoryOfComputation/DeterministicCFLSeparationWanted.lean`
(`L44-L47`), strictly strengthening prior ternary (`|Σ| ≥ 3`) formalizations. -/
theorem atlas_deterministic_cfl_separation_binary :
    ∃ L : Language (Fin 2), L.IsContextFree ∧ ¬ IsDeterministicContextFree L :=
  exists_isContextFree_not_isDeterministicContextFree

/-- **Peano-Free Unified DPDA–DCFL–Chomsky–Complexity–Barriers Atlas:**
Unifies all four core DPDA/DCFL formalization pillars (Ginsburg–Greibach binary separation &
closures, Rosenkrantz–Stearns `LL(k)` hierarchy, Sénizergues–Stirling–Jančar–Schmitz `DetFOG`
equivalence / `TOWER` vs. Ackermann / `PTIME`-hardness, Stearns–Valiant regularity / succinctness /
one-counter / `k`-turn / Harrison–Havel strict deterministic grammars) with live Chomsky-hierarchy
anchors (`Knuth65`, `Greib65`, `GG69`, `Ogden68`) and all four Peano-free complexity barriers
(Relativization, Natural Proofs, Algebrization, and `V⁰`/`VTC⁰`/`VNC¹` bounded-arithmetic
witnessing). -/
theorem dpda_dcfl_chomsky_complexity_barriers_atlas :
    -- (1) Ginsburg–Greibach (1966) binary separation (`|Σ| = 2`), closures, & Knuth↔atlas bridge:
    ((∃ L : Language (Fin 2), L.IsContextFree ∧ ¬ IsDeterministicContextFree L) ∧
     (∀ {T : Type} [Fintype T] [DecidableEq T] (L : Language T),
       IsDCFL L ↔ IsDeterministicContextFree L) ∧
     (∀ {T : Type} [Fintype T] {L : Language T},
       IsDeterministicContextFree L → IsDeterministicContextFree Lᶜ) ∧
     (∀ {T : Type} [Fintype T] {L R : Language T},
       IsDeterministicContextFree L →
       (∃ (Q : Type) (_ : Fintype Q) (D : DFA T Q), D.accepts = R) →
       IsDeterministicContextFree { w : List T | w ∈ L ∧ w ∈ R }) ∧
     (∀ {α β : Type} [Fintype α] [Fintype β] (G : PNP.GG69TrioAndTransducerCore.GSM α β)
       {L : Language β}, IsDeterministicContextFree L → IsDeterministicContextFree (invGSM G L)) ∧
     (∀ {T : Type} [Fintype T] (L R : Language T),
       IsDeterministicContextFree L → R.IsRegular →
       IsDeterministicContextFree (rightQuotient L R))) ∧
    -- (2) Rosenkrantz–Stearns (1970) `LL(k)` hierarchy & `LL(k) ⊆ DCFL = LR(1)`:
    ((∃ L : Set (List Bool), IsLLkLanguage 1 L ∧ ¬ IsLLkLanguage 0 L) ∧
     (∀ k : ℕ, IsStrongLL (kurkiSuonio k) (k + 1) ∧ IsLLk (kurkiSuonio k) (k + 1) ∧
       ¬ IsLLk (kurkiSuonio k) k ∧ ¬ IsStrongLL (kurkiSuonio k) k) ∧
     (∀ m : ℕ, IsDCFL (L_sep m) ∧ IsLR1Language (L_sep m) ∧
       ∀ K : ℕ, ¬ IsLLkLanguage K (L_sep m)) ∧
     (∀ {T : Type} [Fintype T] [DecidableEq T] {k : ℕ} {L : Language T},
       IsLLkLanguage k L →
       IsDeterministicContextFree L ∧ IsDCFL L ∧ IsLR1Language L ∧
       (∀ j, 1 ≤ j → IsLRkLanguage j L))) ∧
    -- (3) Sénizergues–Stirling–Jančar–Schmitz `DetFOG` equivalence, `PTIME`-hardness, & `TOWER` vs Ackermann:
    ((∀ {T : Type} (M₁ M₂ : KnuthDPDA T),
       M₁.language = M₂.language ↔ (dpdaToDetFOG M₁).language = (dpdaToDetFOG M₂).language) ∧
     (∀ {n : ℕ} (C : BoolCircuit n),
       evalBoolCircuit C = true ↔ (cvpToDPDA C).language = constTrueDPDA.language) ∧
     (Primrec₂ tower ∧ tower 4 1 = 65536 ∧ 2 ^ (2 ^ 3) = 256 ∧ ¬ Primrec₂ ack ∧
       (∀ f : ℕ → ℕ, Nat.Primrec f → ∃ m : ℕ, ∀ n : ℕ, f n < ack m n) ∧
       (nfogChoice.language = nfogBranch.language ∧
         ¬ StrongBisim nfogChoice nfogBranch nfogChoice.start nfogBranch.start))) ∧
    -- (4) Stearns–Valiant regularity, succinctness, `REG ⊊ 1-counter ⊊ DCFL`, `k`-turn, & Harrison–Havel:
    ((Primrec₂ valiant75Bound ∧ valiant75Bound 1 1 = 256 ∧ valiant75Bound 1 2 = 65536) ∧
     (∀ n : ℕ,
       (∀ (Q : Type) [Fintype Q] (D : DFA Bool Q), D.accepts = L_pow2Len n →
         2 ^ n + 1 ≤ Fintype.card Q) ∧
       (∀ (Q : Type) [Fintype Q] (D : DFA Bool Q), D.accepts = L_palFixed (2 ^ n) →
         2 ^ (2 ^ n) ≤ Fintype.card Q)) ∧
     (IsOneCounterDCFL L_anbn_bin ∧ ¬ L_anbn_bin.IsRegular ∧
      IsDeterministicContextFree L_wcwR ∧ ¬ IsOneCounterDCFL L_wcwR) ∧
     ((∀ k : ℕ, 1 ≤ k → IsKTurnDCFL k (L_kTurn k)) ∧
      IsOneTurnDCFL (L_kTurn 1) ∧ ¬ (L_kTurn 1).IsRegular) ∧
     ((∀ {T : Type} {L : Language T}, IsStrictDetLanguage L ↔ IsEmptyStackDCFL L) ∧
      (∀ {T : Type} {L : Language T}, IsStrictDetLanguage L → IsDeterministicContextFree L) ∧
      (∀ {N T : Type} {G : LRGrammar N T}, IsStrictDetGrammar G →
        ∀ {w₁ r : List T}, w₁ ∈ language G → w₁ ++ r ∈ language G → r = []))) ∧
    -- (5) Live Chomsky-hierarchy anchors (`Knuth65`, `Greib65`, `GG69`, `Ogden68`):
    ((IsLR1Language (language prefixGrammar) ∧ ¬ IsLR0Language (language prefixGrammar) ∧
      ∀ k : ℕ, ¬ IsLRk ambigExprGrammar k) ∧
     (∀ n : ℕ, List.replicate (n + 1) false ++ List.replicate (n + 1) true ∈
       PNP.Greib65RealTimePDATheorem.pdaLang PNP.Greib65RealTimePDATheorem.pdaAnBn) ∧
     (PNP.GG69TrioAndTransducerCore.IsFullAFL
        PNP.GG69AFLExamplesAndSeparationTheorem.CFLFamily ∧
      PNP.GG69TrioAndTransducerCore.IsFullSemiAFL
        PNP.GG69AFLExamplesAndSeparationTheorem.LinearCFLFamily ∧
      ¬ PNP.GG69TrioAndTransducerCore.IsAFL
        PNP.GG69AFLExamplesAndSeparationTheorem.LinearCFLFamily) ∧
     (PNP.Ogden68.SatisfiesBarHillel PNP.Ogden68.L_pump 2 ∧
      (∀ p, ¬ PNP.Ogden68.SatisfiesOgden PNP.Ogden68.L_pump p) ∧
      ¬ PNP.Ogden68.IsCFL PNP.Ogden68.L_pump)) ∧
    -- (6) All four Peano-free complexity barriers (Relativization, Natural Proofs, Algebrization, `V⁰`/`VTC⁰`/`VNC¹`):
    (((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
        PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
      (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
       ¬ PNP.OracleComplexityClasses.InPA
        (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle))) ∧
     (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
       PNP.NaturalProofsBarrier.PRFSecure F invDenom →
       ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
         ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
     (Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]))) := by
  have hRS := rosenkrantz_stearns_70_ll_hierarchy
  have hK65 := PNP.Knuth65LRkDPDAEquivalenceTheorem.knuth65_hierarchy_sharpness_and_witnesses
  have hG65 := PNP.Greib65RealTimePDATheorem.greib65_sharpness_and_concrete_witnesses
  have hGG69 := PNP.GG69AFLExamplesAndSeparationTheorem.gg69_canonical_hierarchy_summary
  have hOg := PNP.Ogden68.ogden68_sharpness_and_witnesses
  have hBar := PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis
  have hPich := PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast
  refine ⟨⟨exists_isContextFree_not_isDeterministicContextFree,
      knuthDCFL_iff_atlasDCFL,
      fun hL => dcfl_closed_complement hL,
      fun hL hR => dcfl_closed_inter_regular hL hR,
      @dcfl_closed_invGSM,
      fun L R hL hR => dcfl_closed_rightQuotient_regular L R hL hR⟩,
    ⟨hRS.1, hRS.2.1, hRS.2.2, fun hL => llk_subset_lrk_and_dcfl hL⟩,
    ⟨dpda_equiv_iff_detFOG_equiv, fun C => cvp_eval_iff_dpda_equiv C,
      tower_vs_ackermann_separation⟩,
    ⟨⟨primrec₂_valiant75Bound, valiant75Bound_concrete.1, valiant75Bound_concrete.2⟩,
      fun n => ⟨(pow2Len_succinctness n).2, (palFixed_succinctness n).2.2⟩,
      ⟨L_anbn_oneCounter_not_regular.1, L_anbn_oneCounter_not_regular.2,
       L_wcwR_dcfl_not_oneCounter.1, L_wcwR_dcfl_not_oneCounter.2⟩,
      ⟨fun k hk => L_kTurn_isKTurnDCFL k hk, L_kTurn_one_not_regular.1, L_kTurn_one_not_regular.2⟩,
      ⟨harrison_havel_73_strictDet_iff_emptyStack_dpda,
       fun hL => strictDet_subset_dcfl hL,
       @strictDet_prefix_free⟩⟩,
    ⟨⟨hK65.1.1, hK65.1.2, hK65.2.2.1⟩,
      hG65.2.1,
      ⟨hGG69.2.1.1, hGG69.2.2.1.1, hGG69.2.2.1.2⟩,
      hOg.1⟩,
    ⟨⟨hBar.1.1, hBar.2.2.2.2.2⟩, hBar.2.1.1, ⟨hPich.1.2.2.2.1, hPich.1.2.2.2.2.2⟩⟩⟩

/-- **Isolated `Peano`-Consistent Grand-Barrier Capstone:**
Combines the Peano-free DPDA–DCFL–Chomsky atlas with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` and
`PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample` under the single
explicit hypothesis `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem dpda_dcfl_peano_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∃ L : Language (Fin 2), L.IsContextFree ∧ ¬ IsDeterministicContextFree L) ∧
    (∀ {T : Type} [Fintype T] [DecidableEq T] (L : Language T),
      IsDCFL L ↔ IsDeterministicContextFree L) ∧
    (∀ {T : Type} {L : Language T}, IsStrictDetLanguage L ↔ IsEmptyStackDCFL L) ∧
    (IsOneCounterDCFL L_anbn_bin ∧ ¬ L_anbn_bin.IsRegular ∧
     IsDeterministicContextFree L_wcwR ∧ ¬ IsOneCounterDCFL L_wcwR) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
       (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
     (∀ q : List Bool, PNP.OracleCounterexample.counterexampleOracle q =
       PNP.CircuitClosureOracle.bstar q) ∧
     (FFL.FirstOrder.Arithmetic.Peano ⊬
       PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
    (∀ n S : Nat, S + 1 ≤ 2 ^ n →
      ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
        (PNP.ConstructiveKarpLipton.evalTable n
          (PNP.NaturalProofsBarrier.switchedHardTable n S)) n S) ∧
    (SATCertificate.InNP (fun x => !SATCertificate.satWord x) ↔
      PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![]) := by
  have hGrand := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  have hThree := PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample
  exact ⟨exists_isContextFree_not_isDeterministicContextFree,
    knuthDCFL_iff_atlasDCFL,
    harrison_havel_73_strictDet_iff_emptyStack_dpda,
    ⟨L_anbn_oneCounter_not_regular.1, L_anbn_oneCounter_not_regular.2,
     L_wcwR_dcfl_not_oneCounter.1, L_wcwR_dcfl_not_oneCounter.2⟩,
    ⟨hGrand.1.1.1, hThree.2.2.1, hThree.2.2.2.1⟩,
    hThree.2.2.2.2,
    hGrand.2.2.2.2.2.2⟩

end UnifiedDPDAChomskyBarriersAtlas

end PNP.DPDADecidabilityAndBinaryDCFLAtlas
