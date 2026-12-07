/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Selman79TallyAndAdviceCore

/-!
# Selman (1979) `NP` Reducibility Separations, Positive-TT Collapse, and Sharpness Witnesses

This module proves the main `NP`-reducibility collapse and separation theorems of Alan L. Selman
(*"P-selective sets, tally languages, and the behavior of polynomial time reducibilities on NP"*,
*Mathematical Systems Theory* **13**(1):55–65, 1979, `doi:10.1007/bf01744288`; together with
Selman 1982, *Theor. Comput. Sci.* **19**:287–304) and supplies concrete sharpness counterexamples
and kernel-checked `rfl`/`decide` witnesses:

1. **Unbounded Polynomial-Size Positive Truth-Table Reductions (`PositiveTTReduces`):**
   Formalizes `≤^p_{ptt}` via `CorePolyTimeFn`-emitted reverse-Polish (RPN) monotone Boolean
   expressions (`evalPosRPN`, `posRPNDepth`, `PositiveTTWitness`), embeds `ManyOneReduces`,
   `DisjunctiveBTTReduces k`, and `ConjunctiveBTTReduces k` into `PositiveTTReduces`, and proves
   Selman's collapse theorem: for any P-selective oracle `A`, every positive truth-table reduction
   `L ≤^p_{ptt} A` collapses to `ManyOneReduces L A` (when `A` is non-trivial) and preserves
   P-selectivity unconditionally (`positiveTT_to_pSelective_implies_manyOne`,
   `isPSelective_of_positiveTT`).
2. **Main `NP`-Hardness Collapse & `≤_m^p` / `≤_{ptt}^p` vs. `≤_{1-tt}^p` / `≤_T^p` Separations:**
   - Proves `pSelective_satWord_implies_p_eq_np`, `pSelective_np_hard_manyOne_implies_p_eq_np`,
     `pSelective_np_hard_positiveTT_implies_p_eq_np`, and the contrapositive
     `p_ne_np_implies_no_pSelective_np_hard`.
   - Defines disjoint union `joinLang A B` (`A ⊕ B`), proves `join_compl_pSelective_implies_inP`
     (`A ⊕ ¬A` P-selective implies `A ∈ P`) and `pSelective_not_inP_separates_1tt_from_ptt`
     (every P-selective `A ∉ P` satisfies `A ⊕ ¬A ≤^p_{1-tt} A` yet `¬(A ⊕ ¬A ≤^p_{ptt} A)`).
   - Proves `selman79_tally_np_witness` and `selman79_reducibility_separation_on_np`:
     * From any tally language `T ∈ NP \ P`: `standardLeftCut T ∈ NP \ P` is P-selective,
       `T ≡^p_T standardLeftCut T`, `standardLeftCut T` is neither `≤^p_m`-hard nor
       `≤^p_{ptt}`-hard for `NP`, and `L(T) ⊕ ¬L(T)` separates `≤^p_{1-tt}` / `≤^p_T` from
       `≤^p_{ptt}` / `≤^p_m` relative to `L(T)`.
     * From any tally language `T ∈ (NP ∩ coNP) \ P` (or `T ∈ NP \ P` with `NP = coNP` or
       `¬IsPSelective T`): `≤^p_m` and `≤^p_{ptt}` strictly differ from `≤^p_T` on `NP × NP`.
3. **Sharpness Counterexamples & Kernel-Checked `rfl`/`decide` Witnesses:**
   - Non-closure of P-selective sets under disjoint union (`pSelective_not_closed_under_join_of_not_inP`)
     and an explicit length-2 simultaneous-selector impossibility witness
     (`join_leftCuts_no_uniform_selector_len2`).
   - Cyclic non-transitive P-selector on `{0,1}^2` admitting no single boundary word
     (`cyclic_pselector_no_single_boundary`), demonstrating the necessity of Ko's multi-word
     dominating-set advice in the non-transitive case.
   - Complete 3-step `SAT` selector-pruning traces on explicit satisfiable and unsatisfiable
     3-variable CNF formulas (`cnf3Sat`, `cnf3Unsat`) verified by `rfl`/`decide`.
   - Concrete `{0,1}^3` (`8`-string) tournament Hamiltonian-path linearization, 2-element
     dominating-set recovery, and single-boundary left-cut recovery verified by `decide`.
-/

set_option autoImplicit false

namespace PNP.Selman79NPReducibilityAndSharpnessTheorem

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word InP InNP
open PNP.HeytingRefutationLattice (pairWord fstWord sndWord isPairWord
  pairWord_length fstWord_pairWord sndWord_pairWord isPairWord_pairWord
  fstWord_length_le sndWord_length_le encodeWordList)
open PNP.HeytingFPBinaryBridge
open PNP.ConstructiveKarpLipton (wordsOfLen)
open PNP.SecondOrderPHHierarchy (InBM_SigmaP core_andBool core_orBool)
open PNP.ProofSystemsWithAdvice (inBM_SigmaP1_iff_inNP)
open PNP.PolyTimeTransducerBridge (inBM_P_iff_clockedInBM_P inBM_P_iff_corePolyTimeFn_singleton)
open PNP.YapThirdLevelCollapseCore (evalFormulaWord evalFormulaWord_encodeFormula core_headD_false)
open PNP.ImpagliazzoFiveWorldsCore (InP InNP inP_satWord_implies_all_inNP_inP)
open PNP.OgiwaraWatanabeLeftSetCore (IsTally ManyOneWitness ManyOneReduces KTTWitness BTTReduces
  DisjunctiveBTTReduces ConjunctiveBTTReduces leadingTrues)
open PNP.OgiwaraWatanabePeqNPTheorem (decodeWordList decodeWordList_encodeWordList
  core_foldWordList core_foldWordList_add)
open PNP.Selman79PSelectiveCore
open PNP.Selman79TallyAndAdviceCore

/-- Binary word alias (`List Bool`). -/
abbrev Word := List Bool

private theorem core_notBool {p : Word → Bool} (hp : CorePolyTimeFn (fun u => [p u])) :
    CorePolyTimeFn (fun u => [!p u]) :=
  (core_iteBool hp (core_const [false]) (core_const [true])).of_eq fun u => by cases p u <;> rfl

/-! ## Section 1: Positive Truth-Table Reducibility (`≤^p_{ptt}`) and Selman Collapse -/

/-- One Boolean stack step for a reverse-Polish monotone truth-table token relative to oracle `A`.
Token format:
- `false :: q`: push oracle answer `A q`,
- `[true, false]`: binary OR (`∨`),
- `[true, true]`: binary AND (`∧`),
- `[true, false, false]`: push constant `false`,
- `[true, true, true]`: push constant `true`. -/
def posRPNBoolStep (A : Word → Bool) (st : List Bool) (tok : Word) : List Bool :=
  match tok with
  | false :: q => A q :: st
  | [true, false] =>
      match st with
      | b :: a :: rest => (a || b) :: rest
      | _ => st
  | [true, true] =>
      match st with
      | b :: a :: rest => (a && b) :: rest
      | _ => st
  | [true, false, false] => false :: st
  | [true, true, true] => true :: st
  | _ => st

/-- Evaluate an RPN monotone token list against oracle `A`, returning the top of the final stack. -/
def evalPosRPN (A : Word → Bool) (tokens : List Word) : Bool :=
  (tokens.foldl (posRPNBoolStep A) []).headD false

/-- Static stack-depth checker for a reverse-Polish monotone token list. -/
def posRPNDepth : List Word → Nat → Option Nat
  | [], d => some d
  | tok :: ts, d =>
      match tok with
      | false :: _ => posRPNDepth ts (d + 1)
      | [true, false] => if 2 ≤ d then posRPNDepth ts (d - 1) else none
      | [true, true] => if 2 ≤ d then posRPNDepth ts (d - 1) else none
      | [true, false, false] => posRPNDepth ts (d + 1)
      | [true, true, true] => posRPNDepth ts (d + 1)
      | _ => none

/-- Well-formedness predicate for a monotone RPN token list: starting from depth `0`, every
operation has enough operands and the final stack has exact depth `1`. -/
def posRPNValid (tokens : List Word) : Prop :=
  posRPNDepth tokens 0 = some 1

/-- Concrete polynomial-time positive truth-table reduction witness (`L ≤^p_{ptt} A`):
a `CorePolyTimeFn` emits an `encodeWordList`-packed well-formed monotone RPN expression whose
evaluation under oracle `A` equals `L x`. -/
structure PositiveTTWitness (L A : Word → Bool) where
  -- Polynomial-time monotone RPN emitter (packed via `encodeWordList`).
  emit : Word → Word
  -- Polynomial-time computability of `emit`.
  emit_poly : CorePolyTimeFn emit
  -- Every emitted RPN token list is stack-valid with final depth `1`.
  valid : ∀ x : Word, posRPNValid (decodeWordList (emit x))
  -- Exact reduction correctness relative to oracle `A`.
  correct : ∀ x : Word, L x = evalPosRPN A (decodeWordList (emit x))

/-- Polynomial-time positive truth-table reducibility `L ≤^p_{ptt} A`. -/
def PositiveTTReduces (L A : Word → Bool) : Prop :=
  Nonempty (PositiveTTWitness L A)

/-- Every polynomial-time many-one reduction `L ≤^p_m A` is a positive truth-table reduction. -/
theorem manyOneReduces_implies_positiveTT {L A : Word → Bool}
    (h : ManyOneReduces L A) : PositiveTTReduces L A := by
  rcases h with ⟨m⟩
  refine ⟨⟨fun x => encodeWordList [false :: m.map x],
    (core_pair (core_consBit_of m.map_poly false) (core_const [])).of_eq fun _ => rfl,
    fun x => by simp [posRPNValid, decodeWordList_encodeWordList, posRPNDepth],
    fun x => by
      simp [evalPosRPN, decodeWordList_encodeWordList, posRPNBoolStep, m.correct x]⟩⟩

private theorem posRPNDepth_append : ∀ (ts₁ ts₂ : List Word) (d₀ d₁ : Nat),
    posRPNDepth ts₁ d₀ = some d₁ →
    posRPNDepth (ts₁ ++ ts₂) d₀ = posRPNDepth ts₂ d₁
  | [], _, _, _, h0 => by cases Option.some.inj h0; rfl
  | t :: ts, ts₂, d₀, d₁, h0 => by
      cases t with
      | nil => simp [posRPNDepth] at h0
      | cons b bs =>
          cases b with
          | false => exact posRPNDepth_append ts ts₂ (d₀ + 1) d₁ h0
          | true =>
              cases bs with
              | nil => simp [posRPNDepth] at h0
              | cons b1 bs1 =>
                  cases b1 <;> cases bs1 with
                  | nil =>
                      simp only [List.cons_append, posRPNDepth] at h0 ⊢
                      split_ifs at h0 ⊢
                      exact posRPNDepth_append ts ts₂ (d₀ - 1) d₁ h0
                  | cons b2 bs2 =>
                      cases b2 <;> cases bs2 with
                      | nil =>
                          simp only [List.cons_append, posRPNDepth] at h0 ⊢
                          first
                            | cases h0
                            | exact posRPNDepth_append ts ts₂ (d₀ + 1) d₁ h0
                      | cons _ _ => simp [posRPNDepth] at h0

private def buildDisjToks : ∀ (m : Nat), (Fin m → Word → Word) → Word → List Word
  | 0, _, _ => [[true, false, false]]
  | m + 1, qf, x => (false :: qf 0 x) :: (buildDisjToks m (fun i => qf i.succ) x ++ [[true, false]])

private def buildConjToks : ∀ (m : Nat), (Fin m → Word → Word) → Word → List Word
  | 0, _, _ => [[true, true, true]]
  | m + 1, qf, x => (false :: qf 0 x) :: (buildConjToks m (fun i => qf i.succ) x ++ [[true, true]])

/-- Every bounded disjunctive truth-table reduction `L ≤^p_{k-dtt} A` is a positive truth-table
reduction `L ≤^p_{ptt} A`. -/
theorem disjunctiveBTT_implies_positiveTT {k : Nat} {L A : Word → Bool}
    (h : DisjunctiveBTTReduces k L A) : PositiveTTReduces L A := by
  rcases h with ⟨q, hq, hspec⟩
  have hpoly : ∀ (m : Nat) (qf : Fin m → Word → Word),
      (∀ i : Fin m, CorePolyTimeFn (qf i)) →
      CorePolyTimeFn (fun x => encodeWordList (buildDisjToks m qf x)) := by
    intro m qf hqf
    induction m with
    | zero =>
        exact (core_const (encodeWordList [[true, false, false]])).of_eq fun _ => rfl
    | succ m ih =>
        have htl := ih (fun i => qf i.succ) (fun i => hqf i.succ)
        have hhead := core_consBit_of (hqf 0) false
        have happ := PNP.OgiwaraWatanabePeqNPTheorem.core_appendWordListW htl
          (core_const (encodeWordList [[true, false]]))
        exact (core_pair hhead happ).of_eq fun x => by
          rw [PNP.OgiwaraWatanabePeqNPTheorem.appendWordListW_encodeWordList]
          rfl
  have hdepth : ∀ (m : Nat) (qf : Fin m → Word → Word) (x : Word) (d : Nat),
      posRPNDepth (buildDisjToks m qf x) d = some (d + 1) := by
    intro m
    induction m with
    | zero => intro _ _ d; rfl
    | succ m ih =>
        intro qf x d
        simp only [buildDisjToks, posRPNDepth]
        rw [posRPNDepth_append (buildDisjToks m (fun i => qf i.succ) x) [[true, false]]
          (d + 1) (d + 1 + 1) (ih (fun i => qf i.succ) x (d + 1))]
        simp [posRPNDepth]
  have heval : ∀ (m : Nat) (qf : Fin m → Word → Word) (x : Word) (st : List Bool),
      (buildDisjToks m qf x).foldl (posRPNBoolStep A) st =
        ((List.ofFn fun i : Fin m => A (qf i x)).any id) :: st := by
    intro m
    induction m with
    | zero =>
        intro _ _ st
        simp [buildDisjToks, posRPNBoolStep]
    | succ m ih =>
        intro qf x st
        simp only [buildDisjToks, List.foldl_cons, List.foldl_append, List.foldl_nil,
          posRPNBoolStep, ih (fun i => qf i.succ) x (A (qf 0 x) :: st), List.ofFn_succ,
          List.any_cons, id_eq]
  refine ⟨⟨fun x => encodeWordList (buildDisjToks k q x), hpoly k q hq,
    fun x => by
      simp only [posRPNValid, decodeWordList_encodeWordList]
      exact hdepth k q x 0,
    fun x => by
      simp only [evalPosRPN, decodeWordList_encodeWordList, heval k q x [], List.headD_cons]
      exact hspec x⟩⟩

/-- Every bounded conjunctive truth-table reduction `L ≤^p_{k-ctt} A` is a positive truth-table
reduction `L ≤^p_{ptt} A`. -/
theorem conjunctiveBTT_implies_positiveTT {k : Nat} {L A : Word → Bool}
    (h : ConjunctiveBTTReduces k L A) : PositiveTTReduces L A := by
  rcases h with ⟨q, hq, hspec⟩
  have hpoly : ∀ (m : Nat) (qf : Fin m → Word → Word),
      (∀ i : Fin m, CorePolyTimeFn (qf i)) →
      CorePolyTimeFn (fun x => encodeWordList (buildConjToks m qf x)) := by
    intro m qf hqf
    induction m with
    | zero =>
        exact (core_const (encodeWordList [[true, true, true]])).of_eq fun _ => rfl
    | succ m ih =>
        have htl := ih (fun i => qf i.succ) (fun i => hqf i.succ)
        have hhead := core_consBit_of (hqf 0) false
        have happ := PNP.OgiwaraWatanabePeqNPTheorem.core_appendWordListW htl
          (core_const (encodeWordList [[true, true]]))
        exact (core_pair hhead happ).of_eq fun x => by
          rw [PNP.OgiwaraWatanabePeqNPTheorem.appendWordListW_encodeWordList]
          rfl
  have hdepth : ∀ (m : Nat) (qf : Fin m → Word → Word) (x : Word) (d : Nat),
      posRPNDepth (buildConjToks m qf x) d = some (d + 1) := by
    intro m
    induction m with
    | zero => intro _ _ d; rfl
    | succ m ih =>
        intro qf x d
        simp only [buildConjToks, posRPNDepth]
        rw [posRPNDepth_append (buildConjToks m (fun i => qf i.succ) x) [[true, true]]
          (d + 1) (d + 1 + 1) (ih (fun i => qf i.succ) x (d + 1))]
        simp [posRPNDepth]
  have heval : ∀ (m : Nat) (qf : Fin m → Word → Word) (x : Word) (st : List Bool),
      (buildConjToks m qf x).foldl (posRPNBoolStep A) st =
        ((List.ofFn fun i : Fin m => A (qf i x)).all id) :: st := by
    intro m
    induction m with
    | zero =>
        intro _ _ st
        simp [buildConjToks, posRPNBoolStep]
    | succ m ih =>
        intro qf x st
        simp only [buildConjToks, List.foldl_cons, List.foldl_append, List.foldl_nil,
          posRPNBoolStep, ih (fun i => qf i.succ) x (A (qf 0 x) :: st), List.ofFn_succ,
          List.all_cons, id_eq]
  refine ⟨⟨fun x => encodeWordList (buildConjToks k q x), hpoly k q hq,
    fun x => by
      simp only [posRPNValid, decodeWordList_encodeWordList]
      exact hdepth k q x 0,
    fun x => by
      simp only [evalPosRPN, decodeWordList_encodeWordList, heval k q x [], List.headD_cons]
      exact hspec x⟩⟩

/-- Precomposing a `PositiveTTReduces L₂ A` with a `ManyOneReduces L₁ L₂` yields
`PositiveTTReduces L₁ A`. -/
theorem manyOne_comp_positiveTT {L₁ L₂ A : Word → Bool}
    (h₁₂ : ManyOneReduces L₁ L₂) (h₂A : PositiveTTReduces L₂ A) : PositiveTTReduces L₁ A := by
  rcases h₁₂ with ⟨m⟩
  rcases h₂A with ⟨w⟩
  exact ⟨⟨fun x => w.emit (m.map x), core_comp w.emit_poly m.map_poly,
    fun x => w.valid (m.map x),
    fun x => (m.correct x).trans (w.correct (m.map x))⟩⟩

/-- Packed word-stack step collapsing a monotone RPN expression to a single query word using a
selector `sel`, its dual `dualSel sel`, and witness strings `y0 ∉ A`, `y1 ∈ A`. -/
def posRPNWordStep (sel : Word → Word → Word) (y0 y1 : Word) (tok st : Word) : Word :=
  if tok == [true, false] then
    let b := fstWord st
    let r1 := sndWord st
    let a := fstWord r1
    let rest := sndWord r1
    pairWord (sel a b) rest
  else if tok == [true, true] then
    let b := fstWord st
    let r1 := sndWord st
    let a := fstWord r1
    let rest := sndWord r1
    pairWord (dualSel sel a b) rest
  else if tok == [true, false, false] then
    pairWord y0 st
  else if tok == [true, true, true] then
    pairWord y1 st
  else if !tok.isEmpty && !(tok.headD true) then
    pairWord tok.tail st
  else st

private theorem two_fst_add_snd_le : ∀ st : Word,
    2 * (fstWord st).length + (sndWord st).length ≤ st.length := by
  intro st
  unfold fstWord sndWord PNP.HeytingRefutationLattice.unpairWord
  cases hp : SATCertificate.parseUnary st with
  | none => simp
  | some p =>
      have hs := SATCertificate.parseUnary_sound hp
      have hlen := congrArg List.length hs
      simp only [List.length_append, SATCertificate.unary_length] at hlen
      dsimp only
      split_ifs with hle
      · simp only [Option.getD_some, List.length_take,
          List.length_drop, Nat.min_eq_left hle]
        omega
      · simp

private theorem posRPNWordStep_length_le_exact (sel : Word → Word → Word) {A : Word → Bool}
    (hsel : IsSelector sel A) (y0 y1 tok st : Word) :
    (posRPNWordStep sel y0 y1 tok st).length ≤
      st.length + (2 * (tok.length + y0.length + y1.length) + 1) := by
  have hpop_bound : ∀ (w : Word), w = fstWord (sndWord st) ∨ w = fstWord st →
      (pairWord w (sndWord (sndWord st))).length ≤ st.length + 1 := by
    intro w hw
    have h1 := two_fst_add_snd_le st
    have h2 := two_fst_add_snd_le (sndWord st)
    rw [pairWord_length]
    rcases hw with rfl | rfl <;> omega
  unfold posRPNWordStep
  by_cases h1 : tok = [true, false]
  · simp only [beq_iff_eq, h1, ↓reduceIte]
    have h := hpop_bound (sel (fstWord (sndWord st)) (fstWord st))
      (hsel (fstWord (sndWord st)) (fstWord st)).1
    omega
  · simp only [beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : tok = [true, true]
    · simp only [beq_iff_eq, h2, ↓reduceIte]
      have h := hpop_bound (dualSel sel (fstWord (sndWord st)) (fstWord st))
        ((isSelector_dualSel hsel) (fstWord (sndWord st)) (fstWord st)).1
      omega
    · simp only [beq_eq_false_iff_ne.mpr h2, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> (try simp only [pairWord_length, List.length_tail]) <;> omega

private theorem foldl_posRPNWordStep_sim {sel : Word → Word → Word} {A : Word → Bool}
    (hsel : IsSelector sel A) {y0 y1 : Word} (hy0 : A y0 = false) (hy1 : A y1 = true) :
    ∀ (ts : List Word) (ws : List Word) (d : Nat),
      posRPNDepth ts ws.length = some d →
      ∃ ws' : List Word,
        ws'.length = d ∧
        ts.foldl (fun st tok => posRPNWordStep sel y0 y1 tok st) (encodeWordList ws) =
          encodeWordList ws' ∧
        ws'.map A = ts.foldl (posRPNBoolStep A) (ws.map A)
  | [], ws, d, hdep => by
      simp only [posRPNDepth, Option.some.injEq] at hdep
      exact ⟨ws, hdep, rfl, rfl⟩
  | tok :: ts, ws, d, hdep => by
      cases tok with
      | nil => simp [posRPNDepth] at hdep
      | cons b bs =>
          cases b with
          | false =>
              have hstep : posRPNWordStep sel y0 y1 (false :: bs) (encodeWordList ws) =
                  encodeWordList (bs :: ws) := by
                simp [posRPNWordStep, encodeWordList]
              simp only [List.foldl_cons, hstep, posRPNBoolStep]
              exact foldl_posRPNWordStep_sim hsel hy0 hy1 ts (bs :: ws) d hdep
          | true =>
              cases bs with
              | nil => simp [posRPNDepth] at hdep
              | cons b1 bs1 =>
                  cases b1 with
                  | false =>
                      cases bs1 with
                      | nil =>
                          simp only [posRPNDepth] at hdep
                          split_ifs at hdep with h2
                          cases ws with
                          | nil => simp at h2
                          | cons w1 ws1 =>
                              cases ws1 with
                              | nil => simp at h2
                              | cons w2 rest =>
                                  have hstep : posRPNWordStep sel y0 y1 [true, false]
                                      (encodeWordList (w1 :: w2 :: rest)) =
                                      encodeWordList (sel w2 w1 :: rest) := by
                                    simp [posRPNWordStep, encodeWordList]
                                  have hlen : (sel w2 w1 :: rest).length =
                                      (w1 :: w2 :: rest).length - 1 := by simp
                                  simp only [List.foldl_cons, hstep, posRPNBoolStep, List.map_cons]
                                  have hsim := foldl_posRPNWordStep_sim hsel hy0 hy1 ts
                                    (sel w2 w1 :: rest) d (by rw [hlen]; exact hdep)
                                  simpa [selector_or_eq hsel w2 w1] using hsim
                      | cons b2 bs2 =>
                          cases b2 <;> cases bs2
                          · have hstep : posRPNWordStep sel y0 y1 [true, false, false]
                                (encodeWordList ws) = encodeWordList (y0 :: ws) := by
                              simp [posRPNWordStep, encodeWordList]
                            simp only [List.foldl_cons, hstep, posRPNBoolStep]
                            simpa [hy0] using
                              foldl_posRPNWordStep_sim hsel hy0 hy1 ts (y0 :: ws) d hdep
                          · simp [posRPNDepth] at hdep
                          · simp [posRPNDepth] at hdep
                          · simp [posRPNDepth] at hdep
                  | true =>
                      cases bs1 with
                      | nil =>
                          simp only [posRPNDepth] at hdep
                          split_ifs at hdep with h2
                          cases ws with
                          | nil => simp at h2
                          | cons w1 ws1 =>
                              cases ws1 with
                              | nil => simp at h2
                              | cons w2 rest =>
                                  have hstep : posRPNWordStep sel y0 y1 [true, true]
                                      (encodeWordList (w1 :: w2 :: rest)) =
                                      encodeWordList (dualSel sel w2 w1 :: rest) := by
                                    simp [posRPNWordStep, encodeWordList]
                                  have hlen : (dualSel sel w2 w1 :: rest).length =
                                      (w1 :: w2 :: rest).length - 1 := by simp
                                  simp only [List.foldl_cons, hstep, posRPNBoolStep, List.map_cons]
                                  have hsim := foldl_posRPNWordStep_sim hsel hy0 hy1 ts
                                    (dualSel sel w2 w1 :: rest) d (by rw [hlen]; exact hdep)
                                  simpa [dualSelector_and_eq hsel w2 w1] using hsim
                      | cons b2 bs2 =>
                          cases b2 <;> cases bs2
                          · simp [posRPNDepth] at hdep
                          · simp [posRPNDepth] at hdep
                          · have hstep : posRPNWordStep sel y0 y1 [true, true, true]
                                (encodeWordList ws) = encodeWordList (y1 :: ws) := by
                              simp [posRPNWordStep, encodeWordList]
                            simp only [List.foldl_cons, hstep, posRPNBoolStep]
                            simpa [hy1] using
                              foldl_posRPNWordStep_sim hsel hy0 hy1 ts (y1 :: ws) d hdep
                          · simp [posRPNDepth] at hdep

/-- **Selman Positive-TT Collapse to Many-One (`positiveTT_to_pSelective_implies_manyOne`):**
if `A` is non-trivial (`∃ y0, A y0 = false` and `∃ y1, A y1 = true`) and P-selective, then every
positive truth-table reduction `L ≤^p_{ptt} A` collapses to a polynomial-time many-one reduction
`L ≤^p_m A`. -/
theorem positiveTT_to_pSelective_implies_manyOne {L A : Word → Bool}
    (hSel : IsPSelective A) (h0 : ∃ y0, A y0 = false) (h1 : ∃ y1, A y1 = true)
    (hred : PositiveTTReduces L A) : ManyOneReduces L A := by
  rcases hSel with ⟨W⟩
  rcases h0 with ⟨y0, hy0⟩
  rcases h1 with ⟨y1, hy1⟩
  rcases hred with ⟨P⟩
  have hdual_poly : CorePolyTimeFn (fun p => dualSel W.sel (fstWord p) (sndWord p)) :=
    (core_iteBool (core_eq W.sel_poly core_fst) core_snd core_fst).of_eq fun p => by
      simp [dualSel]
  have hstep_poly : CorePolyTimeFn (fun p =>
      posRPNWordStep W.sel y0 y1 (fstWord p) (fstWord (sndWord p))) := by
    have htok := core_fst
    have hst := core_fst_of core_snd
    have hb := core_fst_of hst
    have hr1 := core_snd_of hst
    have ha := core_fst_of hr1
    have hrest := core_snd_of hr1
    have hor_res := core_pair (core_comp W.sel_poly (core_pair ha hb)) hrest
    have hand_res := core_pair (core_comp hdual_poly (core_pair ha hb)) hrest
    have hc0 := core_pair (core_const y0) hst
    have hc1 := core_pair (core_const y1) hst
    have hq_cond := core_andBool (core_notBool (core_isNil_of htok))
      (core_notBool (core_headD_false htok))
    have hq_res := core_pair (core_tailW_of htok) hst
    exact (core_iteBool (core_eq htok (core_const [true, false])) hor_res
      (core_iteBool (core_eq htok (core_const [true, true])) hand_res
        (core_iteBool (core_eq htok (core_const [true, false, false])) hc0
          (core_iteBool (core_eq htok (core_const [true, true, true])) hc1
            (core_iteBool hq_cond hq_res hst))))).of_eq fun p => by
      dsimp only [posRPNWordStep]
      cases fstWord p with
      | nil => simp
      | cons b bs =>
          cases b with
          | false => simp
          | true =>
              simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                List.headD_cons, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  rcases P.emit_poly with ⟨wE⟩
  let Cg := 2 * (wE.coeff + y0.length + y1.length) + 1
  have hfold := core_foldWordList_add
    (stepFn := fun tok st _ => posRPNWordStep W.sel y0 y1 tok st)
    ⟨wE⟩ (core_const []) hstep_poly Cg wE.deg
    fun u w acc hle => by
      have he := posRPNWordStep_length_le_exact W.sel W.is_selector y0 y1 w acc
      have hbd := wE.len_le u
      have h1pow : 1 ≤ (u.length + 1) ^ wE.deg := Nat.pow_pos (Nat.succ_pos _)
      have hmul : Cg * (u.length + 1) ^ wE.deg =
          2 * wE.coeff * (u.length + 1) ^ wE.deg +
          (2 * (y0.length + y1.length) + 1) * (u.length + 1) ^ wE.deg := by
        dsimp only [Cg]; ring
      have hc1 : 2 * (y0.length + y1.length) + 1 ≤
          (2 * (y0.length + y1.length) + 1) * (u.length + 1) ^ wE.deg :=
        Nat.le_mul_of_pos_right _ h1pow
      have h2w : 2 * w.length ≤ 2 * wE.coeff * (u.length + 1) ^ wE.deg := by
        calc 2 * w.length ≤ 2 * (wE.coeff * (u.length + 1) ^ wE.deg) :=
              Nat.mul_le_mul_left 2 (Nat.le_trans hle hbd)
          _ = 2 * wE.coeff * (u.length + 1) ^ wE.deg := (Nat.mul_assoc _ _ _).symm
      omega
  let mapFn : Word → Word := fun x =>
    fstWord ((decodeWordList (P.emit x)).foldl (fun st tok => posRPNWordStep W.sel y0 y1 tok st) [])
  refine ⟨⟨mapFn, core_fst_of hfold, fun x => ?_⟩⟩
  obtain ⟨ws', hlen', hfold_eq, hmap_eq⟩ :=
    foldl_posRPNWordStep_sim W.is_selector hy0 hy1 (decodeWordList (P.emit x)) [] 1 (P.valid x)
  cases ws' with
  | nil => simp at hlen'
  | cons w0 rest =>
      cases rest with
      | cons _ _ => simp at hlen'
      | nil =>
          simp only [List.map_cons, List.map_nil] at hmap_eq
          have htop : evalPosRPN A (decodeWordList (P.emit x)) = A w0 := by
            unfold evalPosRPN
            rw [← hmap_eq]; rfl
          rw [P.correct x, htop]
          simp only [mapFn]
          change A w0 = A (fstWord ((decodeWordList (P.emit x)).foldl
            (fun st tok => posRPNWordStep W.sel y0 y1 tok st) (encodeWordList [])))
          rw [hfold_eq]
          simp [encodeWordList]

/-- **Downward Closure of P-Selectivity Under Positive Truth-Table Reductions (`≤^p_{ptt}`):**
for any P-selective language `A`, `L ≤^p_{ptt} A` implies `L` is P-selective. -/
theorem isPSelective_of_positiveTT {L A : Word → Bool}
    (hred : PositiveTTReduces L A) (hSel : IsPSelective A) : IsPSelective L := by
  by_cases h0 : ∃ y0, A y0 = false
  · by_cases h1 : ∃ y1, A y1 = true
    · exact isPSelective_of_manyOne (positiveTT_to_pSelective_implies_manyOne hSel h0 h1 hred) hSel
    · have hallFalse : ∀ y, A y = false := fun y => by
        cases hy : A y with
        | false => rfl
        | true => exact absurd ⟨y, hy⟩ h1
      rcases hred with ⟨P⟩
      -- Constant-`false` oracle reduces `evalPosRPN A` to a pure `CorePolyTimeFn` decider for `L`.
      let evalConstStep : Word → Word → Word := fun tok st =>
        if tok == [true, false] then
          let b := (fstWord st).headD false
          let r1 := sndWord st
          let a := (fstWord r1).headD false
          pairWord [a || b] (sndWord r1)
        else if tok == [true, true] then
          let b := (fstWord st).headD false
          let r1 := sndWord st
          let a := (fstWord r1).headD false
          pairWord [a && b] (sndWord r1)
        else if tok == [true, false, false] then pairWord [false] st
        else if tok == [true, true, true] then pairWord [true] st
        else if !tok.isEmpty && !(tok.headD true) then pairWord [false] st
        else st
      have hstep_poly : CorePolyTimeFn (fun p => evalConstStep (fstWord p) (fstWord (sndWord p))) := by
        have htok := core_fst
        have hst := core_fst_of core_snd
        have hb := core_headD_false (core_fst_of hst)
        have hr1 := core_snd_of hst
        have ha := core_headD_false (core_fst_of hr1)
        have hrest := core_snd_of hr1
        have hq_cond := core_andBool (core_notBool (core_isNil_of htok))
          (core_notBool (core_headD_false htok))
        exact (core_iteBool (core_eq htok (core_const [true, false]))
          (core_pair (core_orBool ha hb) hrest)
          (core_iteBool (core_eq htok (core_const [true, true]))
            (core_pair (core_andBool ha hb) hrest)
            (core_iteBool (core_eq htok (core_const [true, false, false]))
              (core_pair (core_const [false]) hst)
              (core_iteBool (core_eq htok (core_const [true, true, true]))
                (core_pair (core_const [true]) hst)
                (core_iteBool hq_cond (core_pair (core_const [false]) hst) hst))))).of_eq fun p => by
          dsimp only [evalConstStep]
          cases fstWord p with
          | nil => simp
          | cons b _ =>
              cases b with
              | false => simp
              | true =>
                  simp only [List.isEmpty_cons, List.headD_cons, Bool.not_true,
                    Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have hfold := core_foldWordList_add
        (stepFn := fun tok st _ => evalConstStep tok st)
        P.emit_poly (core_const []) hstep_poly 4 0 fun _ _ acc _ => by
        dsimp only [evalConstStep]
        have h1 := two_fst_add_snd_le acc
        have h2 := two_fst_add_snd_le (sndWord acc)
        split_ifs <;> simp only [pairWord_length, List.length_singleton, Nat.pow_zero, Nat.mul_one] <;> omega
      have hsim : ∀ (ts : List Word) (bs : List Bool) (d : Nat),
          posRPNDepth ts bs.length = some d →
          ts.foldl (fun st tok => evalConstStep tok st) (encodeWordList (bs.map fun b => [b])) =
            encodeWordList ((ts.foldl (posRPNBoolStep A) bs).map fun b => [b]) := by
        intro ts
        induction ts with
        | nil => intro _ _ _; rfl
        | cons tok ts ih =>
            intro bs d hdep
            cases tok with
            | nil => simp [posRPNDepth] at hdep
            | cons b xs =>
                cases b with
                | false =>
                    have hs : evalConstStep (false :: xs) (encodeWordList (bs.map fun b => [b])) =
                        encodeWordList ((A xs :: bs).map fun b => [b]) := by
                      simp [evalConstStep, encodeWordList, hallFalse xs]
                    simp only [List.foldl_cons, hs, posRPNBoolStep]
                    exact ih (A xs :: bs) d hdep
                | true =>
                    cases xs with
                    | nil => simp [posRPNDepth] at hdep
                    | cons b1 xs1 =>
                        cases b1 with
                        | false =>
                            cases xs1 with
                            | nil =>
                                simp only [posRPNDepth] at hdep
                                split_ifs at hdep with h2
                                cases bs with
                                | nil => simp at h2
                                | cons c1 bs1 =>
                                    cases bs1 with
                                    | nil => simp at h2
                                    | cons c2 rest =>
                                        have hs : evalConstStep [true, false]
                                            (encodeWordList ((c1 :: c2 :: rest).map fun b => [b])) =
                                            encodeWordList (((c2 || c1) :: rest).map fun b => [b]) := by
                                          simp [evalConstStep, encodeWordList]
                                        simp only [List.foldl_cons, hs, posRPNBoolStep]
                                        exact ih ((c2 || c1) :: rest) d (by simpa using hdep)
                            | cons b2 xs2 =>
                                cases b2 <;> cases xs2
                                · have hs : evalConstStep [true, false, false]
                                      (encodeWordList (bs.map fun b => [b])) =
                                      encodeWordList ((false :: bs).map fun b => [b]) := by
                                    simp [evalConstStep, encodeWordList]
                                  simp only [List.foldl_cons, hs, posRPNBoolStep]
                                  exact ih (false :: bs) d hdep
                                · simp [posRPNDepth] at hdep
                                · simp [posRPNDepth] at hdep
                                · simp [posRPNDepth] at hdep
                        | true =>
                            cases xs1 with
                            | nil =>
                                simp only [posRPNDepth] at hdep
                                split_ifs at hdep with h2
                                cases bs with
                                | nil => simp at h2
                                | cons c1 bs1 =>
                                    cases bs1 with
                                    | nil => simp at h2
                                    | cons c2 rest =>
                                        have hs : evalConstStep [true, true]
                                            (encodeWordList ((c1 :: c2 :: rest).map fun b => [b])) =
                                            encodeWordList (((c2 && c1) :: rest).map fun b => [b]) := by
                                          simp [evalConstStep, encodeWordList]
                                        simp only [List.foldl_cons, hs, posRPNBoolStep]
                                        exact ih ((c2 && c1) :: rest) d (by simpa using hdep)
                            | cons b2 xs2 =>
                                cases b2 <;> cases xs2
                                · simp [posRPNDepth] at hdep
                                · simp [posRPNDepth] at hdep
                                · have hs : evalConstStep [true, true, true]
                                      (encodeWordList (bs.map fun b => [b])) =
                                      encodeWordList ((true :: bs).map fun b => [b]) := by
                                    simp [evalConstStep, encodeWordList]
                                  simp only [List.foldl_cons, hs, posRPNBoolStep]
                                  exact ih (true :: bs) d hdep
                                · simp [posRPNDepth] at hdep
      have hLP : InP L := by
        have hcore : CorePolyTimeFn (fun x => [L x]) :=
          (core_headD_false (core_fst_of hfold)).of_eq fun x => by
            have hs := hsim (decodeWordList (P.emit x)) [] 1 (P.valid x)
            simp only [List.map_nil, encodeWordList] at hs
            rw [hs, P.correct x]
            unfold evalPosRPN
            cases (decodeWordList (P.emit x)).foldl (posRPNBoolStep A) [] with
            | nil => rfl
            | cons b bs => simp [encodeWordList]
        exact (inBM_P_iff_clockedInBM_P L).mp ((inBM_P_iff_corePolyTimeFn_singleton L).mpr hcore)
      exact isPSelective_of_inP hLP
  · have hallTrue : ∀ y, A y = true := fun y => by
      cases hy : A y with
      | true => rfl
      | false => exact absurd ⟨y, hy⟩ h0
    rcases hred with ⟨P⟩
    let evalConstStep : Word → Word → Word := fun tok st =>
      if tok == [true, false] then
        let b := (fstWord st).headD false
        let r1 := sndWord st
        let a := (fstWord r1).headD false
        pairWord [a || b] (sndWord r1)
      else if tok == [true, true] then
        let b := (fstWord st).headD false
        let r1 := sndWord st
        let a := (fstWord r1).headD false
        pairWord [a && b] (sndWord r1)
      else if tok == [true, false, false] then pairWord [false] st
      else if tok == [true, true, true] then pairWord [true] st
      else if !tok.isEmpty && !(tok.headD true) then pairWord [true] st
      else st
    have hstep_poly : CorePolyTimeFn (fun p => evalConstStep (fstWord p) (fstWord (sndWord p))) := by
      have htok := core_fst
      have hst := core_fst_of core_snd
      have hb := core_headD_false (core_fst_of hst)
      have hr1 := core_snd_of hst
      have ha := core_headD_false (core_fst_of hr1)
      have hrest := core_snd_of hr1
      have hq_cond := core_andBool (core_notBool (core_isNil_of htok))
        (core_notBool (core_headD_false htok))
      exact (core_iteBool (core_eq htok (core_const [true, false]))
        (core_pair (core_orBool ha hb) hrest)
        (core_iteBool (core_eq htok (core_const [true, true]))
          (core_pair (core_andBool ha hb) hrest)
          (core_iteBool (core_eq htok (core_const [true, false, false]))
            (core_pair (core_const [false]) hst)
            (core_iteBool (core_eq htok (core_const [true, true, true]))
              (core_pair (core_const [true]) hst)
              (core_iteBool hq_cond (core_pair (core_const [true]) hst) hst))))).of_eq fun p => by
        dsimp only [evalConstStep]
        cases fstWord p with
        | nil => simp
        | cons b _ =>
            cases b with
            | false => simp
            | true =>
                simp only [List.isEmpty_cons, List.headD_cons, Bool.not_true,
                  Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    have hfold := core_foldWordList_add
      (stepFn := fun tok st _ => evalConstStep tok st)
      P.emit_poly (core_const []) hstep_poly 4 0 fun _ _ acc _ => by
      dsimp only [evalConstStep]
      have h1 := two_fst_add_snd_le acc
      have h2 := two_fst_add_snd_le (sndWord acc)
      split_ifs <;> simp only [pairWord_length, List.length_singleton, Nat.pow_zero, Nat.mul_one] <;> omega
    have hsim : ∀ (ts : List Word) (bs : List Bool) (d : Nat),
        posRPNDepth ts bs.length = some d →
        ts.foldl (fun st tok => evalConstStep tok st) (encodeWordList (bs.map fun b => [b])) =
          encodeWordList ((ts.foldl (posRPNBoolStep A) bs).map fun b => [b]) := by
      intro ts
      induction ts with
      | nil => intro _ _ _; rfl
      | cons tok ts ih =>
          intro bs d hdep
          cases tok with
          | nil => simp [posRPNDepth] at hdep
          | cons b xs =>
              cases b with
              | false =>
                  have hs : evalConstStep (false :: xs) (encodeWordList (bs.map fun b => [b])) =
                      encodeWordList ((A xs :: bs).map fun b => [b]) := by
                    simp [evalConstStep, encodeWordList, hallTrue xs]
                  simp only [List.foldl_cons, hs, posRPNBoolStep]
                  exact ih (A xs :: bs) d hdep
              | true =>
                  cases xs with
                  | nil => simp [posRPNDepth] at hdep
                  | cons b1 xs1 =>
                      cases b1 with
                      | false =>
                          cases xs1 with
                          | nil =>
                              simp only [posRPNDepth] at hdep
                              split_ifs at hdep with h2
                              cases bs with
                              | nil => simp at h2
                              | cons c1 bs1 =>
                                  cases bs1 with
                                  | nil => simp at h2
                                  | cons c2 rest =>
                                      have hs : evalConstStep [true, false]
                                          (encodeWordList ((c1 :: c2 :: rest).map fun b => [b])) =
                                          encodeWordList (((c2 || c1) :: rest).map fun b => [b]) := by
                                        simp [evalConstStep, encodeWordList]
                                      simp only [List.foldl_cons, hs, posRPNBoolStep]
                                      exact ih ((c2 || c1) :: rest) d (by simpa using hdep)
                          | cons b2 xs2 =>
                              cases b2 <;> cases xs2
                              · have hs : evalConstStep [true, false, false]
                                    (encodeWordList (bs.map fun b => [b])) =
                                    encodeWordList ((false :: bs).map fun b => [b]) := by
                                  simp [evalConstStep, encodeWordList]
                                simp only [List.foldl_cons, hs, posRPNBoolStep]
                                exact ih (false :: bs) d hdep
                              · simp [posRPNDepth] at hdep
                              · simp [posRPNDepth] at hdep
                              · simp [posRPNDepth] at hdep
                      | true =>
                          cases xs1 with
                          | nil =>
                              simp only [posRPNDepth] at hdep
                              split_ifs at hdep with h2
                              cases bs with
                              | nil => simp at h2
                              | cons c1 bs1 =>
                                  cases bs1 with
                                  | nil => simp at h2
                                  | cons c2 rest =>
                                      have hs : evalConstStep [true, true]
                                          (encodeWordList ((c1 :: c2 :: rest).map fun b => [b])) =
                                          encodeWordList (((c2 && c1) :: rest).map fun b => [b]) := by
                                        simp [evalConstStep, encodeWordList]
                                      simp only [List.foldl_cons, hs, posRPNBoolStep]
                                      exact ih ((c2 && c1) :: rest) d (by simpa using hdep)
                          | cons b2 xs2 =>
                              cases b2 <;> cases xs2
                              · simp [posRPNDepth] at hdep
                              · simp [posRPNDepth] at hdep
                              · have hs : evalConstStep [true, true, true]
                                    (encodeWordList (bs.map fun b => [b])) =
                                    encodeWordList ((true :: bs).map fun b => [b]) := by
                                  simp [evalConstStep, encodeWordList]
                                simp only [List.foldl_cons, hs, posRPNBoolStep]
                                exact ih (true :: bs) d hdep
                              · simp [posRPNDepth] at hdep
    have hLP : InP L := by
      have hcore : CorePolyTimeFn (fun x => [L x]) :=
        (core_headD_false (core_fst_of hfold)).of_eq fun x => by
          have hs := hsim (decodeWordList (P.emit x)) [] 1 (P.valid x)
          simp only [List.map_nil, encodeWordList] at hs
          rw [hs, P.correct x]
          unfold evalPosRPN
          cases (decodeWordList (P.emit x)).foldl (posRPNBoolStep A) [] with
          | nil => rfl
          | cons b bs => simp [encodeWordList]
      exact (inBM_P_iff_clockedInBM_P L).mp ((inBM_P_iff_corePolyTimeFn_singleton L).mpr hcore)
    exact isPSelective_of_inP hLP

/-! ## Section 2: Flagship Theorem 3 — `NP`-Hardness Collapse & Reducibility Separations on `NP` -/

/-- **Selman's `P = NP` Collapse from P-Selective `SAT` (`pSelective_satWord_implies_p_eq_np`):**
if `SATCertificate.satWord` is P-selective, then `P = NP` (`∀ L, InNP L → InP L`). -/
theorem pSelective_satWord_implies_p_eq_np (hSel : IsPSelective SATCertificate.satWord) :
    ∀ L : Word → Bool, InNP L → InP L :=
  inP_satWord_implies_all_inNP_inP (satWord_pSelective_implies_inP hSel)

/-- **No P-Selective `≤^p_m`-Hard Set for `NP` Unless `P = NP`:**
if `H` is P-selective and `≤^p_m`-hard for `NP`, then `P = NP`. -/
theorem pSelective_np_hard_manyOne_implies_p_eq_np {H : Word → Bool}
    (hHard : ∀ L : Word → Bool, InNP L → ManyOneReduces L H)
    (hSel : IsPSelective H) :
    ∀ L : Word → Bool, InNP L → InP L :=
  pSelective_satWord_implies_p_eq_np
    (isPSelective_of_manyOne (hHard SATCertificate.satWord UniversalMachineNKt.inBM_NP_satWord) hSel)

/-- **No P-Selective `≤^p_{ptt}`-Hard Set for `NP` Unless `P = NP`:**
if `H` is P-selective and `≤^p_{ptt}`-hard for `NP`, then `P = NP`. -/
theorem pSelective_np_hard_positiveTT_implies_p_eq_np {H : Word → Bool}
    (hHard : ∀ L : Word → Bool, InNP L → PositiveTTReduces L H)
    (hSel : IsPSelective H) :
    ∀ L : Word → Bool, InNP L → InP L :=
  pSelective_satWord_implies_p_eq_np
    (isPSelective_of_positiveTT (hHard SATCertificate.satWord UniversalMachineNKt.inBM_NP_satWord) hSel)

/-- **Contrapositive under `P ≠ NP` (`p_ne_np_implies_no_pSelective_np_hard`):**
assuming `¬InP SATCertificate.satWord`, no P-selective language can receive a `≤^p_m` or
`≤^p_{ptt}` reduction from `SATCertificate.satWord`. -/
theorem p_ne_np_implies_no_pSelective_np_hard (hSep : ¬InP SATCertificate.satWord) :
    ∀ H : Word → Bool, IsPSelective H →
      ¬ManyOneReduces SATCertificate.satWord H ∧ ¬PositiveTTReduces SATCertificate.satWord H :=
  fun _ hSel =>
    ⟨fun hm => hSep (satWord_pSelective_implies_inP (isPSelective_of_manyOne hm hSel)),
     fun hp => hSep (satWord_pSelective_implies_inP (isPSelective_of_positiveTT hp hSel))⟩

/-- Disjoint union (`A ⊕ B`) of two binary languages: tags `A` with leading `false` and `B` with
leading `true`, rejecting the empty word. -/
def joinLang (A B : Word → Bool) : Word → Bool
  | [] => false
  | false :: x => A x
  | true :: x => B x

/-- `InNP` is closed under disjoint union `joinLang`. -/
theorem inNP_joinLang {A B : Word → Bool} (hA : InNP A) (hB : InNP B) :
    InNP (joinLang A B) := by
  have hSA : InBM_SigmaP 1 A :=
    (inBM_SigmaP1_iff_inNP A).mpr ((UniversalMachineNKt.inBM_NP_iff_satCertificate_inNP A).mp hA)
  have hSB : InBM_SigmaP 1 B :=
    (inBM_SigmaP1_iff_inNP B).mpr ((UniversalMachineNKt.inBM_NP_iff_satCertificate_inNP B).mp hB)
  rcases hSA with ⟨dA, RA, hRA_P, hRA_spec⟩
  rcases hSB with ⟨dB, RB, hRB_P, hRB_spec⟩
  let d := max (dA 0) (dB 0)
  let R : Word → Bool := fun p =>
    let x := fstWord p
    let w := sndWord p
    if x.isEmpty then false
    else if x.headD false then
      decide (w.length ≤ (x.tail.length + 2) ^ dB 0) && RB (pairWord x.tail w)
    else
      decide (w.length ≤ (x.tail.length + 2) ^ dA 0) && RA (pairWord x.tail w)
  have hR_core : CorePolyTimeFn (fun p => [R p]) := by
    have hx := core_fst
    have hw := core_snd
    have hxt := core_tailW_of hx
    have hlenA : CorePolyTimeFn (fun p => [decide ((sndWord p).length ≤ ((fstWord p).tail.length + 2) ^ dA 0)]) :=
      (PNP.SecondOrderPHHierarchy.core_lenLe hw
        (PNP.OgiwaraWatanabePeqNPTheorem.core_unaryPowNat (dA 0)
          (core_consBit_of (core_consBit_of (PNP.SecondOrderPHHierarchy.core_toUnary hxt) true)
            true))).of_eq fun p => by
        simp [PNP.OgiwaraWatanabePeqNPTheorem.unaryPowNat,
          PNP.OgiwaraWatanabePeqNPTheorem.unaryWord, Nat.add_assoc]
    have hlenB : CorePolyTimeFn (fun p => [decide ((sndWord p).length ≤ ((fstWord p).tail.length + 2) ^ dB 0)]) :=
      (PNP.SecondOrderPHHierarchy.core_lenLe hw
        (PNP.OgiwaraWatanabePeqNPTheorem.core_unaryPowNat (dB 0)
          (core_consBit_of (core_consBit_of (PNP.SecondOrderPHHierarchy.core_toUnary hxt) true)
            true))).of_eq fun p => by
        simp [PNP.OgiwaraWatanabePeqNPTheorem.unaryPowNat,
          PNP.OgiwaraWatanabePeqNPTheorem.unaryWord, Nat.add_assoc]
    have hRA_c : CorePolyTimeFn (fun p => [RA (pairWord (fstWord p).tail (sndWord p))]) :=
      core_comp ((inBM_P_iff_corePolyTimeFn_singleton RA).mp hRA_P) (core_pair hxt hw)
    have hRB_c : CorePolyTimeFn (fun p => [RB (pairWord (fstWord p).tail (sndWord p))]) :=
      core_comp ((inBM_P_iff_corePolyTimeFn_singleton RB).mp hRB_P) (core_pair hxt hw)
    exact (core_iteBool (core_isNil_of hx) (core_const [false])
      (core_iteBool (core_headD_false hx) (core_andBool hlenB hRB_c)
        (core_andBool hlenA hRA_c))).of_eq fun p => by
      dsimp only [R]
      cases fstWord p with
      | nil => rfl
      | cons b _ => cases b <;> rfl
  have hSig : InBM_SigmaP 1 (joinLang A B) := by
    refine ⟨fun _ => d, R, (inBM_P_iff_corePolyTimeFn_singleton R).mpr hR_core, fun x => ?_⟩
    cases x with
    | nil =>
        simp only [joinLang, Bool.false_eq_true, false_iff]
        rintro ⟨w, _, hR⟩
        have hR' : R (pairWord [] w) = true := hR
        simp [R] at hR'
    | cons b xs =>
        have hle_base : xs.length + 2 ≤ (b :: xs).length + 2 := by simp
        cases b with
        | false =>
            simp only [joinLang]
            constructor
            · intro hAxs
              obtain ⟨w, hw, hRw⟩ := (hRA_spec xs).mp hAxs
              have hRw' : RA (pairWord xs w) = true := hRw
              refine ⟨w, Nat.le_trans hw (Nat.le_trans
                (Nat.pow_le_pow_left hle_base (dA 0))
                (Nat.pow_le_pow_right (by omega) (le_max_left (dA 0) (dB 0)))), ?_⟩
              change R (pairWord (false :: xs) w) = true
              simp [R, hw, hRw']
            · rintro ⟨w, _, hRw⟩
              have hRw' : R (pairWord (false :: xs) w) = true := hRw
              simp only [R, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons,
                Bool.and_eq_true, decide_eq_true_eq] at hRw'
              exact (hRA_spec xs).mpr ⟨w, hRw'.1, hRw'.2⟩
        | true =>
            simp only [joinLang]
            constructor
            · intro hBxs
              obtain ⟨w, hw, hRw⟩ := (hRB_spec xs).mp hBxs
              have hRw' : RB (pairWord xs w) = true := hRw
              refine ⟨w, Nat.le_trans hw (Nat.le_trans
                (Nat.pow_le_pow_left hle_base (dB 0))
                (Nat.pow_le_pow_right (by omega) (le_max_right (dA 0) (dB 0)))), ?_⟩
              change R (pairWord (true :: xs) w) = true
              simp [R, hw, hRw']
            · rintro ⟨w, _, hRw⟩
              have hRw' : R (pairWord (true :: xs) w) = true := hRw
              simp only [R, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons,
                Bool.and_eq_true, decide_eq_true_eq] at hRw'
              exact (hRB_spec xs).mpr ⟨w, hRw'.1, hRw'.2⟩
  exact (UniversalMachineNKt.inBM_NP_iff_satCertificate_inNP _).mpr
    ((inBM_SigmaP1_iff_inNP _).mp hSig)

/-- **Complement-Join Collapse Lemma (`join_compl_pSelective_implies_inP`):**
if `A ⊕ ¬A` (`joinLang A (!A)`) is P-selective, then `A ∈ InP`. -/
theorem join_compl_pSelective_implies_inP {A : Word → Bool}
    (hSel : IsPSelective (joinLang A (fun x => !A x))) : InP A := by
  rcases hSel with ⟨W⟩
  have hdec : CorePolyTimeFn (fun x => [W.sel (false :: x) (true :: x) == false :: x]) :=
    (core_eq (core_comp W.sel_poly
      (core_pair (core_consBit_of core_id false) (core_consBit_of core_id true)))
      (core_consBit_of core_id false)).of_eq fun x => by
      simp [fstWord_pairWord, sndWord_pairWord]
  have heq : ∀ x : Word, (W.sel (false :: x) (true :: x) == false :: x) = A x := fun x => by
    cases hAx : A x with
    | true =>
        have h1 : joinLang A (fun y => !A y) (false :: x) = true := hAx
        have h2 : joinLang A (fun y => !A y) (true :: x) = false := by simp [joinLang, hAx]
        have hp := selector_prefers_mem_left W.is_selector h1 h2
        simp [hp]
    | false =>
        have h1 : joinLang A (fun y => !A y) (false :: x) = false := hAx
        have h2 : joinLang A (fun y => !A y) (true :: x) = true := by simp [joinLang, hAx]
        have hp := selector_prefers_mem_right W.is_selector h1 h2
        simp [hp]
  exact (inBM_P_iff_clockedInBM_P A).mp
    ((inBM_P_iff_corePolyTimeFn_singleton A).mpr (hdec.of_eq fun x => by rw [heq x]))

/-- `A ⊕ ¬A` always reduces to `A` via a single `1`-truth-table query (`BTTReduces 1`, hence
`PolyTuringReduces`). -/
theorem join_compl_oneTT_reduces (A : Word → Bool) :
    BTTReduces 1 (joinLang A (fun x => !A x)) A := by
  refine ⟨⟨fun _ x => x.tail, fun _ => core_tailW,
    fun x b => if x.isEmpty then false else if x.headD false then !b 0 else b 0,
    fun b => (core_iteBool core_isNil (core_const [false])
      (core_iteBool (core_headD_false core_id) (core_const [!b 0]) (core_const [b 0]))).of_eq
        fun x => by cases x with | nil => rfl | cons c _ => cases c <;> rfl,
    fun x => by
      cases x with
      | nil => rfl
      | cons c xs => cases c <;> rfl⟩⟩

/-- **Unconditional `1-tt` vs. `ptt` Separation for Every Non-`P` P-Selective Set:**
every P-selective language `A ∉ InP` satisfies `A ⊕ ¬A ≤^p_{1-tt} A` (hence `≤^p_T`), while
`¬(A ⊕ ¬A ≤^p_{ptt} A)` and `¬(A ⊕ ¬A ≤^p_m A)`. -/
theorem pSelective_not_inP_separates_1tt_from_ptt {A : Word → Bool}
    (hSel : IsPSelective A) (hNotP : ¬InP A) :
    BTTReduces 1 (joinLang A (fun x => !A x)) A ∧
    PolyTuringReduces (joinLang A (fun x => !A x)) A ∧
    ¬PositiveTTReduces (joinLang A (fun x => !A x)) A ∧
    ¬ManyOneReduces (joinLang A (fun x => !A x)) A := by
  have h1 := join_compl_oneTT_reduces A
  have hT := bttReduces_implies_polyTuringReduces h1
  have hNotPtt : ¬PositiveTTReduces (joinLang A (fun x => !A x)) A := fun hp =>
    hNotP (join_compl_pSelective_implies_inP (isPSelective_of_positiveTT hp hSel))
  have hNotM : ¬ManyOneReduces (joinLang A (fun x => !A x)) A := fun hm =>
    hNotPtt (manyOneReduces_implies_positiveTT hm)
  exact ⟨h1, hT, hNotPtt, hNotM⟩

/-- **Selman (1979) Tally-Set `NP`-Intermediate & Reducibility Witness (`selman79_tally_np_witness`):**
for every tally language `T ∈ NP \ P`, its standard left cut `L(T) := standardLeftCut T` satisfies:
1. `L(T) ∈ NP \ P` and `L(T)` is P-selective,
2. `T ≤^p_T L(T)` and `L(T) ≤^p_T T`,
3. `L(T)` is neither `≤^p_m`-hard nor `≤^p_{ptt}`-hard for `NP` (an explicit NP-intermediate set),
4. `L(T) ⊕ ¬L(T)` separates `≤^p_{1-tt}` / `≤^p_T` from `≤^p_{ptt}` / `≤^p_m` relative to `L(T)`. -/
theorem selman79_tally_np_witness {T : Word → Bool}
    (hTally : IsTally T) (hNP : InNP T) (hNotP : ¬InP T) :
    InNP (standardLeftCut T) ∧
    ¬InP (standardLeftCut T) ∧
    IsPSelective (standardLeftCut T) ∧
    PolyTuringReduces T (standardLeftCut T) ∧
    PolyTuringReduces (standardLeftCut T) T ∧
    ¬ManyOneReduces SATCertificate.satWord (standardLeftCut T) ∧
    ¬PositiveTTReduces SATCertificate.satWord (standardLeftCut T) ∧
    BTTReduces 1 (joinLang (standardLeftCut T) (fun x => !standardLeftCut T x)) (standardLeftCut T) ∧
    ¬PositiveTTReduces (joinLang (standardLeftCut T) (fun x => !standardLeftCut T x)) (standardLeftCut T) ∧
    ¬ManyOneReduces (joinLang (standardLeftCut T) (fun x => !standardLeftCut T x)) (standardLeftCut T) := by
  have hLC_NP := leftCut_in_np_of_tally_in_np hNP
  have hLC_notP : ¬InP (standardLeftCut T) := fun h =>
    hNotP ((tally_inP_iff_standardLeftCut_inP hTally).mpr h)
  have hLC_sel := isPSelective_standardLeftCut T
  have hSat_notP : ¬InP SATCertificate.satWord := fun hsat =>
    hNotP (inP_satWord_implies_all_inNP_inP hsat T hNP)
  obtain ⟨hSat_notM, hSat_notPtt⟩ := p_ne_np_implies_no_pSelective_np_hard hSat_notP _ hLC_sel
  obtain ⟨h1tt, _, hJ_notPtt, hJ_notM⟩ := pSelective_not_inP_separates_1tt_from_ptt hLC_sel hLC_notP
  exact ⟨hLC_NP, hLC_notP, hLC_sel, manyOne_self_turing_leftCut hTally,
    leftCut_polyTuringReduces_tally T, hSat_notM, hSat_notPtt, h1tt, hJ_notPtt, hJ_notM⟩

/-- **Flagship Theorem 3 — Selman's `NP × NP` Reducibility Separation (`selman79_reducibility_separation_on_np`):**
- **Part (a) (`E ≠ NE ∩ coNE` form):** if there exists a tally language `T ∈ (NP ∩ coNP) \ P`,
  then `A := L(T) ⊕ ¬L(T)` and `B := L(T)` both belong to `NP`, `A ≤^p_{1-tt} B` (hence `A ≤^p_T B`),
  yet `¬(A ≤^p_{ptt} B)` and `¬(A ≤^p_m B)`.
- **Part (b) (non-P-selective tally form):** if there exists a non-P-selective tally language
  `T ∈ NP \ P`, then `T` and `L(T)` both belong to `NP`, `T ≤^p_T L(T)`, yet `¬(T ≤^p_{ptt} L(T))`
  and `¬(T ≤^p_m L(T))`. -/
theorem selman79_reducibility_separation_on_np :
    ((∃ T : Word → Bool, IsTally T ∧ InNP T ∧ InNP (fun x => !T x) ∧ ¬InP T) →
      ∃ A B : Word → Bool,
        InNP A ∧ InNP B ∧
        BTTReduces 1 A B ∧ PolyTuringReduces A B ∧
        ¬PositiveTTReduces A B ∧ ¬ManyOneReduces A B) ∧
    ((∃ T : Word → Bool, IsTally T ∧ InNP T ∧ ¬InP T ∧ ¬IsPSelective T) →
      ∃ A B : Word → Bool,
        InNP A ∧ InNP B ∧
        PolyTuringReduces A B ∧
        ¬PositiveTTReduces A B ∧ ¬ManyOneReduces A B) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨T, hTally, hNP, hcoNP, hNotP⟩
    let B := standardLeftCut T
    let A := joinLang B (fun x => !B x)
    have hB_NP : InNP B := leftCut_in_np_of_tally_in_np hNP
    have hB_coNP : InNP (fun x => !B x) := compl_leftCut_in_np_of_tally_in_conp hcoNP
    have hA_NP : InNP A := inNP_joinLang hB_NP hB_coNP
    have hB_notP : ¬InP B := fun h => hNotP ((tally_inP_iff_standardLeftCut_inP hTally).mpr h)
    have hB_sel : IsPSelective B := isPSelective_standardLeftCut T
    obtain ⟨h1, hT, hNotPtt, hNotM⟩ := pSelective_not_inP_separates_1tt_from_ptt hB_sel hB_notP
    exact ⟨A, B, hA_NP, hB_NP, h1, hT, hNotPtt, hNotM⟩
  · rintro ⟨T, hTally, hNP, _, hNotSel⟩
    let B := standardLeftCut T
    have hB_sel : IsPSelective B := isPSelective_standardLeftCut T
    have hNotPtt : ¬PositiveTTReduces T B := fun hp =>
      hNotSel (isPSelective_of_positiveTT hp hB_sel)
    have hNotM : ¬ManyOneReduces T B := fun hm =>
      hNotPtt (manyOneReduces_implies_positiveTT hm)
    exact ⟨T, B, hNP, leftCut_in_np_of_tally_in_np hNP,
      manyOne_self_turing_leftCut hTally, hNotPtt, hNotM⟩

/-- Unified `NP × NP` separation dichotomy combining `NP = coNP`, `T ∈ coNP`, and non-P-selectivity
of `T`. -/
theorem selman79_np_reducibility_separation_dichotomy {T : Word → Bool}
    (hTally : IsTally T) (hNP : InNP T) (hNotP : ¬InP T)
    (hDich : InNP (fun x => !T x) ∨ (∀ L, InNP L → InNP (fun x => !L x)) ∨ ¬IsPSelective T) :
    ∃ A B : Word → Bool,
      InNP A ∧ InNP B ∧ PolyTuringReduces A B ∧ ¬PositiveTTReduces A B ∧ ¬ManyOneReduces A B := by
  rcases hDich with hcoT | hNPcoNP | hNotSel
  · obtain ⟨A, B, hA, hB, _, hT, hPtt, hM⟩ :=
      selman79_reducibility_separation_on_np.1 ⟨T, hTally, hNP, hcoT, hNotP⟩
    exact ⟨A, B, hA, hB, hT, hPtt, hM⟩
  · obtain ⟨A, B, hA, hB, _, hT, hPtt, hM⟩ :=
      selman79_reducibility_separation_on_np.1 ⟨T, hTally, hNP, hNPcoNP T hNP, hNotP⟩
    exact ⟨A, B, hA, hB, hT, hPtt, hM⟩
  · exact selman79_reducibility_separation_on_np.2 ⟨T, hTally, hNP, hNotP, hNotSel⟩

/-! ## Section 3: Flagship Theorem 4 — Sharpness Counterexamples & Kernel-Checked Witnesses -/

/-- **Non-Closure of P-Selective Sets Under Disjoint Union (`A ⊕ B`):** for any P-selective
language `A ∉ InP`, both `A` and `fun x => !A x` are P-selective, yet `joinLang A (!A)` fails
to be P-selective. -/
theorem pSelective_not_closed_under_join_of_not_inP {A : Word → Bool}
    (hSel : IsPSelective A) (hNotP : ¬InP A) :
    IsPSelective A ∧ IsPSelective (fun x => !A x) ∧
      ¬IsPSelective (joinLang A (fun x => !A x)) :=
  ⟨hSel, isPSelective_compl hSel, fun hJ => hNotP (join_compl_pSelective_implies_inP hJ)⟩

/-- First concrete cut sequence `α₀ = (true, false, false, ...)`. -/
def alphaCut0 (i : Nat) : Bool := i == 0

/-- Second concrete cut sequence `α₁ = (true, true, false, ...)`. -/
def alphaCut1 (i : Nat) : Bool := i == 0 || i == 1

/-- **Concrete Length-2 Join Non-Uniformity Sharpness Witness:**
`leftCut alphaCut0` and `leftCut alphaCut1` share the identical selector `minLex`, and their
complements share the identical selector `dualSel minLex`, yet no single selector `f` can select
for both disjoint unions `joinLang (leftCut alphaCut0) (!leftCut alphaCut0)` and
`joinLang (leftCut alphaCut1) (!leftCut alphaCut1)` even on the length-2 string `[true, true]`. -/
theorem join_leftCuts_no_uniform_selector_len2 :
    IsSelector minLex (leftCut alphaCut0) ∧
    IsSelector minLex (leftCut alphaCut1) ∧
    IsSelector (dualSel minLex) (fun x => !leftCut alphaCut0 x) ∧
    IsSelector (dualSel minLex) (fun x => !leftCut alphaCut1 x) ∧
    ¬∃ f : Word → Word → Word,
      IsSelector f (joinLang (leftCut alphaCut0) (fun x => !leftCut alphaCut0 x)) ∧
      IsSelector f (joinLang (leftCut alphaCut1) (fun x => !leftCut alphaCut1 x)) := by
  refine ⟨isSelector_minLex_leftCut alphaCut0, isSelector_minLex_leftCut alphaCut1,
    isSelector_dualSel (isSelector_minLex_leftCut alphaCut0),
    isSelector_dualSel (isSelector_minLex_leftCut alphaCut1), ?_⟩
  rintro ⟨f, hf0, hf1⟩
  let x : Word := false :: [true, true]
  let y : Word := true :: [true, true]
  have hx0 : joinLang (leftCut alphaCut0) (fun w => !leftCut alphaCut0 w) x = false := by decide
  have hy0 : joinLang (leftCut alphaCut0) (fun w => !leftCut alphaCut0 w) y = true := by decide
  have hx1 : joinLang (leftCut alphaCut1) (fun w => !leftCut alphaCut1 w) x = true := by decide
  have hy1 : joinLang (leftCut alphaCut1) (fun w => !leftCut alphaCut1 w) y = false := by decide
  have hfy : f x y = y := selector_prefers_mem_right hf0 hx0 hy0
  have hfx : f x y = x := selector_prefers_mem_left hf1 hx1 hy1
  have hxy : (false :: [true, true]) = (true :: [true, true]) := hfx.symm.trans hfy
  cases hxy

/-- Concrete 3-element subset of `{0,1}^2`: `{[false,false], [false,true], [true,false]}`. -/
def cycLang2 (w : Word) : Bool :=
  w == [false, false] || w == [false, true] || w == [true, false]

/-- Concrete cyclic non-transitive selector on `{0,1}^2` realizing a directed 3-cycle
`00 → 01 → 10 → 00` inside `cycLang2` while preferring all members of `cycLang2` over non-members. -/
def cycSel2 (x y : Word) : Word :=
  if x == y then x
  else if !cycLang2 x && !cycLang2 y then minLex x y
  else if cycLang2 x && !cycLang2 y then x
  else if !cycLang2 x && cycLang2 y then y
  else
    -- Both `x, y ∈ cycLang2` and `x ≠ y`: directed 3-cycle `00 → 01 → 10 → 00`
    if (x == [false, false] && y == [false, true]) ||
       (x == [false, true] && y == [true, false]) ||
       (x == [true, false] && y == [false, false]) then x
    else y

/-- `cycSel2` is a genuine selector for `cycLang2` on all binary words. -/
theorem isSelector_cycSel2 : IsSelector cycSel2 cycLang2 := by
  intro x y
  refine ⟨?_, fun hor => ?_⟩
  · unfold cycSel2
    split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl | exact minLex_mem x y
  · cases hx : cycLang2 x <;> cases hy : cycLang2 y
    · rcases hor with h | h <;> simp_all
    · unfold cycSel2
      by_cases hxy : x = y
      · subst hxy; rw [hx] at hy; cases hy
      · simp [beq_eq_false_iff_ne.mpr hxy, hx, hy]
    · unfold cycSel2
      by_cases hxy : x = y
      · subst hxy; rw [hx] at hy; cases hy
      · simp [beq_eq_false_iff_ne.mpr hxy, hx, hy]
    · unfold cycSel2
      split_ifs <;> first | simp [hx, hy] | (rcases minLex_mem x y with h | h <;> simp [h, hx, hy])

/-- **Cyclic Non-Transitive Sharpness Witness (`cyclic_pselector_no_single_boundary`):**
no single boundary word `w* ∈ {0,1}^2` satisfies `∀ x ∈ {0,1}^2, cycLang2 x = (cycSel2 x w* == x)`,
showing why Ko's `O(n)`-element (`O(n^2)`-bit) tournament dominating set is strictly necessary for
non-transitive P-selectors. -/
theorem cyclic_pselector_no_single_boundary :
    (wordsOfLen 2).all (fun w =>
      !((wordsOfLen 2).all fun x => cycLang2 x == (cycSel2 x w == x))) = true := by
  decide

/-! ### Concrete 3-Variable CNF `SAT` Selector-Pruning Traces (`rfl` / `decide`) -/

/-- Propositional disjunction `a ∨ b` encoded as `¬(¬a ∧ ¬b)`. -/
def fOr {n : Nat} (a b : Formula n) : Formula n := .neg (.conj (.neg a) (.neg b))

/-- Concrete satisfiable 3-variable CNF formula `(x₀ ∨ ¬x₁) ∧ (x₁ ∨ x₂) ∧ (¬x₀ ∨ ¬x₂)`
(satisfied by `x₀ = false, x₁ = false, x₂ = true`). -/
def cnf3Sat : Formula 3 :=
  .conj (fOr (.var 0) (.neg (.var 1)))
    (.conj (fOr (.var 1) (.var 2)) (fOr (.neg (.var 0)) (.neg (.var 2))))

/-- Concrete unsatisfiable 3-variable CNF formula `x₀ ∧ ¬x₀ ∧ (x₁ ∨ x₂)`. -/
def cnf3Unsat : Formula 3 :=
  .conj (.var 0) (.conj (.neg (.var 0)) (fOr (.var 1) (.var 2)))

/-- Executable selector for `SATCertificate.satWord` used for concrete bounded pruning traces. -/
def satTraceSel (x y : Word) : Word :=
  if satWord x then x else y

/-- One concrete self-reduction pruning step on a raw formula word using `satTraceSel`. -/
def satPruneStep (w : Word) : Word :=
  satTraceSel (restrictFormulaWord false w) (restrictFormulaWord true w)

private theorem satPruneStep_encodeFormula {n : Nat} (f : Formula (n + 1)) :
    satPruneStep (encodeFormula f) =
      if FiniteSearch.sat (f.restrict false) then encodeFormula (f.restrict false)
      else encodeFormula (f.restrict true) := by
  simp only [satPruneStep, satTraceSel, restrictFormulaWord_encodeFormula, satWord_encodeFormula]

/-- **Kernel-Checked 3-Variable Satisfiable CNF Selector-Pruning Trace:**
starting from `w0 := encodeFormula cnf3Sat`, three iterations of `satPruneStep` strictly shrink
depth `3 → 2 → 1 → 0` and bit-length, ending at a closed `Formula 0` evaluating to `[true]`. -/
theorem cnf3Sat_selector_pruning_trace :
    let w0 := encodeFormula cnf3Sat
    let w1 := satPruneStep w0
    let w2 := satPruneStep w1
    let w3 := satPruneStep w2
    satWord w0 = true ∧
    (leadingTrues w0).length = 3 ∧
    (leadingTrues w1).length = 2 ∧
    (leadingTrues w2).length = 1 ∧
    (leadingTrues w3).length = 0 ∧
    w3.length < w2.length ∧ w2.length < w1.length ∧ w1.length < w0.length ∧
    evalFormulaWord w3 [] = [true] := by
  dsimp only
  have h1 : satPruneStep (encodeFormula cnf3Sat) = encodeFormula (cnf3Sat.restrict false) := by
    rw [satPruneStep_encodeFormula]; decide
  have h2 : satPruneStep (encodeFormula (cnf3Sat.restrict false)) =
      encodeFormula ((cnf3Sat.restrict false).restrict false) := by
    rw [satPruneStep_encodeFormula]; decide
  have h3 : satPruneStep (encodeFormula ((cnf3Sat.restrict false).restrict false)) =
      encodeFormula (((cnf3Sat.restrict false).restrict false).restrict true) := by
    rw [satPruneStep_encodeFormula]; decide
  rw [h1, h2, h3, evalFormulaWord_encodeFormula _ [] Fin.elim0 (fun i => Fin.elim0 i)]
  simp only [satWord_encodeFormula]
  decide

/-- **Kernel-Checked 3-Variable Unsatisfiable CNF Selector-Pruning Trace:**
starting from `w0 := encodeFormula cnf3Unsat`, three iterations of `satPruneStep` strictly shrink
depth `3 → 2 → 1 → 0` and bit-length, ending at a closed `Formula 0` evaluating to `[false]`. -/
theorem cnf3Unsat_selector_pruning_trace :
    let w0 := encodeFormula cnf3Unsat
    let w1 := satPruneStep w0
    let w2 := satPruneStep w1
    let w3 := satPruneStep w2
    satWord w0 = false ∧
    (leadingTrues w0).length = 3 ∧
    (leadingTrues w1).length = 2 ∧
    (leadingTrues w2).length = 1 ∧
    (leadingTrues w3).length = 0 ∧
    w3.length < w2.length ∧ w2.length < w1.length ∧ w1.length < w0.length ∧
    evalFormulaWord w3 [] = [false] := by
  dsimp only
  have h1 : satPruneStep (encodeFormula cnf3Unsat) = encodeFormula (cnf3Unsat.restrict true) := by
    rw [satPruneStep_encodeFormula]; decide
  have h2 : satPruneStep (encodeFormula (cnf3Unsat.restrict true)) =
      encodeFormula ((cnf3Unsat.restrict true).restrict true) := by
    rw [satPruneStep_encodeFormula]; decide
  have h3 : satPruneStep (encodeFormula ((cnf3Unsat.restrict true).restrict true)) =
      encodeFormula (((cnf3Unsat.restrict true).restrict true).restrict true) := by
    rw [satPruneStep_encodeFormula]; decide
  rw [h1, h2, h3, evalFormulaWord_encodeFormula _ [] Fin.elim0 (fun i => Fin.elim0 i)]
  simp only [satWord_encodeFormula]
  decide

/-! ### Concrete `{0,1}^3` (`8`-String) Tournament-Linearization & Advice Recovery Witnesses -/

/-- Concrete 5-element subset of `{0,1}^3`. -/
def slice3Set (w : Word) : Bool :=
  w == [false, false, false] ||
  w == [false, false, true] ||
  w == [false, true, false] ||
  w == [false, true, true] ||
  w == [true, false, false]

/-- Concrete non-transitive selector on `{0,1}^3` with a 3-cycle among `{000, 001, 010}` and
strict dominance of all 5 members of `slice3Set` over all 3 non-members. -/
def slice3Sel (x y : Word) : Word :=
  if x == y then x
  else if slice3Set x && !slice3Set y then x
  else if !slice3Set x && slice3Set y then y
  else if (x == [false, false, false] && y == [false, false, true]) ||
          (x == [false, false, true] && y == [false, true, false]) ||
          (x == [false, true, false] && y == [false, false, false]) then x
  else if (y == [false, false, false] && x == [false, false, true]) ||
          (y == [false, false, true] && x == [false, true, false]) ||
          (y == [false, true, false] && x == [false, false, false]) then y
  else minLex x y

/-- Constructed Hamiltonian-path linearization of `{0,1}^3` for `slice3Set` under `slice3Sel`. -/
def slice3Chain : List Word :=
  hamPath (selEdge slice3Sel) ((wordsOfLen 3).filter slice3Set) ++
  hamPath (selEdge slice3Sel) ((wordsOfLen 3).filter (fun w => !slice3Set w))

/-- Explicit 2-element dominating advice set `D ⊆ slice3Set` (`|D| = 2 ≤ 3 + 1`). -/
def slice3Dom : List Word :=
  [[false, false, true], [true, false, false]]

/-- Boolean adjacency checker verifying that every consecutive pair in `L` satisfies `E`. -/
def checkChain (E : Word → Word → Bool) : List Word → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => E a b && checkChain E (b :: rest)

/-- **Kernel-Checked `{0,1}^3` Tournament Linearization & Dominating-Set Recovery Witness:**
verifies on all `8` strings of `{0,1}^3` that `slice3Chain` is a duplicate-free Hamiltonian path of
`selEdge slice3Sel` with `slice3Set` as its exact prefix of length `5`, strict cut dominance across
all `5 × 3` pairs, and exact recovery of `slice3Set` from the 2-string advice `slice3Dom`. -/
theorem slice3_tournament_linearization_and_advice_witness :
    slice3Chain.length = 8 ∧
    slice3Chain.Nodup ∧
    checkChain (selEdge slice3Sel) slice3Chain = true ∧
    (slice3Chain.take 5).all slice3Set = true ∧
    (slice3Chain.drop 5).all (fun w => !slice3Set w) = true ∧
    ((slice3Chain.take 5).all fun a =>
      (slice3Chain.drop 5).all fun b => slice3Sel a b == a && slice3Sel b a == a) = true ∧
    slice3Dom.length = 2 ∧
    slice3Dom.all slice3Set = true ∧
    (wordsOfLen 3).all (fun x =>
      slice3Set x == slice3Dom.any (fun v => selBeats slice3Sel x v)) = true := by
  decide

/-- Concrete infinite sequence `α₃ = (true, false, true, false, ...)` for `{0,1}^3` left-cut check. -/
def alphaCut3 (i : Nat) : Bool := i == 0 || i == 2

/-- **Kernel-Checked `{0,1}^3` Single-Boundary Left-Cut Recovery Witness:**
the single 3-bit boundary string `[true, false, true]` recovers `leftCut alphaCut3` on all `8`
strings of `{0,1}^3` via `minLex x [true, false, true] == x`. -/
theorem slice3_leftCut_single_boundary_witness :
    prefixOf alphaCut3 3 = [true, false, true] ∧
    (wordsOfLen 3).all (fun x =>
      leftCut alphaCut3 x == (minLex x [true, false, true] == x)) = true := by
  decide

end PNP.Selman79NPReducibilityAndSharpnessTheorem
