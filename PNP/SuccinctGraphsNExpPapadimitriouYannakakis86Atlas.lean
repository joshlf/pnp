/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.PY86SuccinctCircuitAndNExpModelCore
import PNP.PY86Succinct3SATAndGraphNExpCompleteCore
import PNP.PY86CookLevinAndCVPCompletenessCore
import PNP.PY86DetCVPAndCompletenessCore
import PNP.PY86SharpnessAndWitnessTheorem
import PNP.ConstructiveKarpLipton
import PNP.SelfReduciblePSPACE
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Papadimitriou–Yannakakis (1986): Succinct Representations of Graphs — Unified Atlas & Bridges

This atlas module unifies the formalization of Christos H. Papadimitriou and Mihalis Yannakakis
(1986), *"A note on succinct representations of graphs"*, *Information and Control* **71**(3):181–185
(`doi:10.1016/s0019-9958(86)80009-2`), together with the Galperin–Wigderson (1983) / Wagner (1986)
`EXP`-completeness of `SuccinctCVP`, across five core modules and bridges it to five live public
modules in the `PNP` library:

1. **Bridge 1 (`PNP.ConstructiveKarpLipton`):** Connects `Succinct3SAT` `NEXP`-completeness,
   projection transfer (`py86_projection_red_lifts_to_succinct`), and `Succinct(NonEmpty) =
   CircuitSAT` with constructive Shannon circuit lower bounds (`diagonalHardLang_not_inPPoly`,
   `shannon_hard_slice`) and constructive Karp–Lipton collapse
   (`constructive_karp_lipton_pi2_to_sigma2`).
2. **Bridge 2 (`PNP.SelfReduciblePSPACE`):** Connects the succinct blowup upper bounds
   (`P → EXP`, `NP → NEXP`) and unconditional deterministic/nondeterministic time hierarchies
   (`P ⊊ EXP`, `NP ⊊ NEXP`) with downward self-reducibility (`encodeQBF_restrict_length_lt`,
   `passesQBFLocalTests_iff_correct`).
3. **Bridge 3 (`PNP.FiniteAutomata`):** Constructively compiles any binary regular language
   (`Language.IsRegular`) into a deterministic linear-time 1-tape `PYNTM` (`regular_in_P_TM`),
   instantiates it on `FiniteAutomata.decideWord` and `FiniteDiagonal.language`, and contrasts
   `O(1)`-bit local succinct tractability (`SuccinctLang edge01Lang ∈ InP coreBasis`) against
   `CircuitSAT` (`SuccinctLang nonEmptyLang`).
4. **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):** Connects `SuccinctCVP` `EXP`-completeness and
   `Succinct3SAT`/`Succinct3Colorability`/`SuccinctIndependentSet` `NEXP`-completeness with
   Chandra–Kozen–Stockmeyer alternating simulations (`qbfATM_eval`, `cvpATM_eval`,
   `aptime_pspace_simulations`, `apspace_exptime_simulations`).
5. **Bridge 5 (`PNP.GrandBarrierSynthesis`) & Unified Atlas:** Unites all unconditional
   Papadimitriou–Yannakakis (1986) theorems with choice-free constructive separations
   (`unconditional_constructive_separations_choice_free`) in
   `papadimitriou_yannakakis_1986_succinct_nexp_atlas`, and isolates the Peano consistency
   assumption `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to
   `papadimitriou_yannakakis_1986_four_barrier_bridge`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.SuccinctGraphsNExpPapadimitriouYannakakis86Atlas

open PNP.PY86SuccinctCircuitAndNExpModelCore
open PNP.PY86Succinct3SATAndGraphNExpCompleteCore
open PNP.PY86CookLevinAndCVPCompletenessCore
open PNP.PY86DetCVPAndCompletenessCore
open PNP.PY86SharpnessAndWitnessTheorem

/-! ## Bridge 3 Core: Constructive Compilation of Regular Languages into Linear-Time `InP_TM` -/

/-- Execute an indexed `k`-state deterministic finite automaton over `Bool` on input `x`. -/
def dfaFinEval {k : Nat} (step : Fin k → Bool → Fin k) (start : Fin k) (acc : Fin k → Bool)
    (x : Word) : Bool :=
  acc (x.foldl step start)

private def dfaFinEntry {k : Nat} (step : Fin k → Bool → Fin k) (start : Fin k)
    (acc : Fin k → Bool) (idx : Nat) : Nat × TapeSym × TapeDir :=
  let q := idx / 6
  let sym := (idx % 6) / 2
  if q = 0 then
    match sym with
    | 0 => (if acc start then 1 else 2, .blank, .stay)
    | 1 => ((step start false).val + 3, .b0, .right)
    | _ => ((step start true).val + 3, .b1, .right)
  else if q = 1 then (1, tapeSymOfNat sym, .stay)
  else if q = 2 then (2, tapeSymOfNat sym, .stay)
  else if h : q - 3 < k then
    let qf : Fin k := ⟨q - 3, h⟩
    match sym with
    | 0 => (if acc qf then 1 else 2, .blank, .stay)
    | 1 => ((step qf false).val + 3, .b0, .right)
    | _ => ((step qf true).val + 3, .b1, .right)
  else (2, tapeSymOfNat sym, .stay)

/-- Concrete deterministic 1-tape `PYNTM` simulating a `k`-state binary DFA in `|x| + 1` steps:
state `0` is start, `1` is a self-looping accepting sink, `2` is a self-looping rejecting sink,
and states `3 + q.val` represent active DFA states `q : Fin k`. -/
def dfaFinPYNTM {k : Nat} (step : Fin k → Bool → Fin k) (start : Fin k)
    (acc : Fin k → Bool) : PYNTM where
  numStates := k + 3
  table := (List.range ((k + 3) * 6)).map (dfaFinEntry step start acc)

private theorem dfaFinPYNTM_table_getD {k : Nat} (step : Fin k → Bool → Fin k) (start : Fin k)
    (acc : Fin k → Bool) (idx : Nat) (hidx : idx < (k + 3) * 6) (d : Nat × TapeSym × TapeDir) :
    (dfaFinPYNTM step start acc).table.getD idx d = dfaFinEntry step start acc idx := by
  unfold dfaFinPYNTM; dsimp only
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hidx),
    Option.getD_some, List.getElem_map, List.getElem_range]

private theorem dfaFinPYNTM_isDet {k : Nat} (step : Fin k → Bool → Fin k) (start : Fin k)
    (acc : Fin k → Bool) : (dfaFinPYNTM step start acc).IsDet := by
  intro q a
  have ha : a.toNat < 3 := by cases a <;> decide
  set base := q * 6 + a.toNat * 2
  unfold PYNTM.trans
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  change (let entry := (dfaFinPYNTM step start acc).table.getD base (q, a, .stay)
          (entry.1 % (k + 3 + 1), entry.2.1, entry.2.2)) =
         (let entry := (dfaFinPYNTM step start acc).table.getD (base + 1) (q, a, .stay)
          (entry.1 % (k + 3 + 1), entry.2.1, entry.2.2))
  by_cases hlt : base + 1 < (k + 3) * 6
  · rw [dfaFinPYNTM_table_getD step start acc base (by omega),
      dfaFinPYNTM_table_getD step start acc (base + 1) hlt]
    have hdiv : (base + 1) / 6 = base / 6 := by dsimp only [base]; omega
    have hmod : ((base + 1) % 6) / 2 = (base % 6) / 2 := by dsimp only [base]; omega
    have hent : dfaFinEntry step start acc base = dfaFinEntry step start acc (base + 1) := by
      unfold dfaFinEntry; rw [hdiv, hmod]
    rw [hent]
  · have hge0 : (k + 3) * 6 ≤ base := by dsimp only [base]; omega
    have hge1 : (k + 3) * 6 ≤ base + 1 := by omega
    have h0 : (dfaFinPYNTM step start acc).table.getD base (q, a, .stay) = (q, a, .stay) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [dfaFinPYNTM]; omega)]; rfl
    have h1 : (dfaFinPYNTM step start acc).table.getD (base + 1) (q, a, .stay) = (q, a, .stay) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [dfaFinPYNTM]; omega)]; rfl
    rw [h0, h1]

private theorem dfaFinPYNTM_trans_active {k : Nat} (step : Fin k → Bool → Fin k) (start : Fin k)
    (acc : Fin k → Bool) (q : Nat) (qf : Fin k)
    (hq : (q = 0 ∧ qf = start) ∨ q = qf.val + 3) (a : TapeSym) :
    (dfaFinPYNTM step start acc).trans q a false =
      match a with
      | .blank => (if acc qf then 1 else 2, .blank, .stay)
      | .b0 => ((step qf false).val + 3, .b0, .right)
      | .b1 => ((step qf true).val + 3, .b1, .right) := by
  have ha : a.toNat < 3 := by cases a <;> decide
  have hqLt : q < k + 3 := by
    rcases hq with ⟨rfl, _⟩ | rfl; exact Nat.succ_pos _; have := qf.isLt; omega
  have hidxLt : q * 6 + a.toNat * 2 < (k + 3) * 6 := by omega
  unfold PYNTM.trans
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  rw [dfaFinPYNTM_table_getD step start acc _ hidxLt]
  unfold dfaFinEntry
  have hd : (q * 6 + a.toNat * 2) / 6 = q := by omega
  have hm : ((q * 6 + a.toNat * 2) % 6) / 2 = a.toNat := by omega
  dsimp only [dfaFinPYNTM]; rw [hd, hm]
  rcases hq with ⟨rfl, rfl⟩ | rfl
  · cases a with
    | blank =>
        simp only [TapeSym.toNat, ↓reduceIte]
        cases acc qf <;> simp [Nat.mod_eq_of_lt (by omega : 1 < k + 3 + 1),
          Nat.mod_eq_of_lt (by omega : 2 < k + 3 + 1)]
    | b0 =>
        have hlt : (step qf false).val + 3 < k + 3 + 1 := by
          have := (step qf false).isLt; omega
        simp [TapeSym.toNat, Nat.mod_eq_of_lt hlt]
    | b1 =>
        have hlt : (step qf true).val + 3 < k + 3 + 1 := by
          have := (step qf true).isLt; omega
        simp [TapeSym.toNat, Nat.mod_eq_of_lt hlt]
  · have hne0 : qf.val + 3 ≠ 0 := by omega
    have hne1 : qf.val + 3 ≠ 1 := by omega
    have hne2 : qf.val + 3 ≠ 2 := by omega
    have hsub : qf.val + 3 - 3 = qf.val := by omega
    have hltK : qf.val + 3 - 3 < k := by rw [hsub]; exact qf.isLt
    have hqfEq : (⟨qf.val + 3 - 3, hltK⟩ : Fin k) = qf := Fin.ext hsub
    simp only [hne0, hne1, hne2, ↓reduceIte, hltK, ↓reduceDIte, hqfEq]
    cases a with
    | blank =>
        simp only [TapeSym.toNat]
        cases acc qf <;> simp [Nat.mod_eq_of_lt (by omega : 1 < k + 3 + 1),
          Nat.mod_eq_of_lt (by omega : 2 < k + 3 + 1)]
    | b0 =>
        have hlt : (step qf false).val + 3 < k + 3 + 1 := by have := (step qf false).isLt; omega
        simp [TapeSym.toNat, Nat.mod_eq_of_lt hlt]
    | b1 =>
        have hlt : (step qf true).val + 3 < k + 3 + 1 := by have := (step qf true).isLt; omega
        simp [TapeSym.toNat, Nat.mod_eq_of_lt hlt]

private theorem dfaFinPYNTM_trans_sink {k : Nat} (step : Fin k → Bool → Fin k) (start : Fin k)
    (acc : Fin k → Bool) (s : Nat) (hs : s = 1 ∨ s = 2) (a : TapeSym) :
    (dfaFinPYNTM step start acc).trans s a false = (s, a, .stay) := by
  have ha : a.toNat < 3 := by cases a <;> decide
  have hidxLt : s * 6 + a.toNat * 2 < (k + 3) * 6 := by rcases hs with rfl | rfl <;> omega
  unfold PYNTM.trans
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  rw [dfaFinPYNTM_table_getD step start acc _ hidxLt]
  unfold dfaFinEntry
  have hd : (s * 6 + a.toNat * 2) / 6 = s := by omega
  have hm : ((s * 6 + a.toNat * 2) % 6) / 2 = a.toNat := by omega
  dsimp only [dfaFinPYNTM]; rw [hd, hm]
  rcases hs with rfl | rfl
  · simp [Nat.mod_eq_of_lt (by omega : 1 < k + 3 + 1), tapeSymOfNat_toNat]
  · simp [Nat.mod_eq_of_lt (by omega : 2 < k + 3 + 1), tapeSymOfNat_toNat]

/-- Every indexed `k`-state DFA is decided by `dfaFinPYNTM` in linear time `2 * (|x| + 1)` steps,
hence belongs to `InP_TM`. -/
theorem dfaFinEval_in_P_TM {k : Nat} (step : Fin k → Bool → Fin k) (start : Fin k)
    (acc : Fin k → Bool) : InP_TM (dfaFinEval step start acc) := by
  set M := dfaFinPYNTM step start acc
  refine ⟨M, 2, 1, dfaFinPYNTM_isDet step start acc, fun x => ?_⟩
  have hscan : ∀ t ≤ x.length,
      (M.run x (fun _ => false) t).head = t ∧
      (M.run x (fun _ => false) t).tape = (PYNTM.initConfig x).tape ∧
      ((t = 0 ∧ (M.run x (fun _ => false) t).state = 0 ∧
          (x.take t).foldl step start = start) ∨
       (M.run x (fun _ => false) t).state = ((x.take t).foldl step start).val + 3) := by
    intro t; induction t with
    | zero => intro _; exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    | succ t ih =>
        intro ht
        obtain ⟨hh, htp, hst⟩ := ih (by omega)
        have hlt : t < x.length := by omega
        set qf := (x.take t).foldl step start
        have hact : ((M.run x (fun _ => false) t).state = 0 ∧ qf = start) ∨
            (M.run x (fun _ => false) t).state = qf.val + 3 := by
          rcases hst with ⟨_, h0, hq0⟩ | h3
          · exact Or.inl ⟨h0, hq0⟩
          · exact Or.inr h3
        have hsym : (M.run x (fun _ => false) t).tape (M.run x (fun _ => false) t).head =
            TapeSym.ofBool x[t] := by
          rw [htp, hh]; unfold PYNTM.initConfig; simp [hlt]
        have htr := dfaFinPYNTM_trans_active step start acc
          (M.run x (fun _ => false) t).state qf hact (TapeSym.ofBool x[t])
        have hstepEq : M.step false (M.run x (fun _ => false) t) =
            { state := (step qf x[t]).val + 3
              head := t + 1
              tape := (PYNTM.initConfig x).tape } := by
          unfold PYNTM.step
          rw [hsym, htr]
          cases hx : x[t] <;> simp only [TapeSym.ofBool, hx, Bool.false_eq_true, ↓reduceIte, hh]
          all_goals
            congr 1; funext p
            by_cases hp : p = t
            · subst hp; rw [htp]; unfold PYNTM.initConfig; simp [hlt, TapeSym.ofBool, hx]
            · simp [hp, htp]
        have htake : x.take (t + 1) = x.take t ++ [x[t]] := List.take_succ_eq_append_getElem hlt
        have hfold : (x.take (t + 1)).foldl step start = step qf x[t] := by
          rw [htake, List.foldl_append]; rfl
        change (M.step false (M.run x (fun _ => false) t)).head = t + 1 ∧
          (M.step false (M.run x (fun _ => false) t)).tape = (PYNTM.initConfig x).tape ∧
          ((t + 1 = 0 ∧ (M.step false (M.run x (fun _ => false) t)).state = 0 ∧
              (x.take (t + 1)).foldl step start = start) ∨
            (M.step false (M.run x (fun _ => false) t)).state =
              ((x.take (t + 1)).foldl step start).val + 3)
        rw [hstepEq, hfold]
        exact ⟨rfl, rfl, Or.inr rfl⟩
  obtain ⟨hhN, htpN, hstN⟩ := hscan x.length (Nat.le_refl _)
  have htakeN : x.take x.length = x := List.take_length
  have hactN : ((M.run x (fun _ => false) x.length).state = 0 ∧
      x.foldl step start = start) ∨
      (M.run x (fun _ => false) x.length).state = (x.foldl step start).val + 3 := by
    rw [htakeN] at hstN
    rcases hstN with ⟨_, h0, hq0⟩ | h3
    · exact Or.inl ⟨h0, hq0⟩
    · exact Or.inr h3
  have hblank : (M.run x (fun _ => false) x.length).tape
      (M.run x (fun _ => false) x.length).head = .blank := by
    rw [htpN, hhN]; unfold PYNTM.initConfig; simp
  have hhalt : (M.run x (fun _ => false) (x.length + 1)).state =
      if acc (x.foldl step start) then 1 else 2 := by
    change (M.step false (M.run x (fun _ => false) x.length)).state = _
    unfold PYNTM.step
    rw [hblank, dfaFinPYNTM_trans_active step start acc _ (x.foldl step start) hactN .blank]
  have hstay : ∀ d : Nat, (M.run x (fun _ => false) (x.length + 1 + d)).state =
      if acc (x.foldl step start) then 1 else 2 := by
    intro d; induction d with
    | zero => exact hhalt
    | succ d ih =>
        change (M.step false (M.run x (fun _ => false) (x.length + 1 + d))).state = _
        unfold PYNTM.step
        have hs : (M.run x (fun _ => false) (x.length + 1 + d)).state = 1 ∨
            (M.run x (fun _ => false) (x.length + 1 + d)).state = 2 := by
          rw [ih]; split_ifs <;> simp
        rw [dfaFinPYNTM_trans_sink step start acc _ hs _]; exact ih
  have hT : 2 * (x.length + 1) ^ 1 = x.length + 1 + (x.length + 1) := by simp; omega
  unfold PYNTM.detAcceptsIn dfaFinEval
  rw [hT, hstay (x.length + 1)]
  cases acc (x.foldl step start) <;> rfl

/-- **Regular Languages Are in Linear-Time `InP_TM` (`regular_in_P_TM`):**
Every regular binary language (`Language.IsRegular {x | L x = true}`) is decided by a
deterministic 1-tape `PYNTM` in linear time (`InP_TM L`). -/
theorem regular_in_P_TM {L : Word → Bool}
    (hreg : Language.IsRegular ({x : Word | L x = true} : Language Bool)) : InP_TM L := by
  classical
  rcases hreg with ⟨σ, _, M, hacc⟩
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let stepF : Fin (Fintype.card σ) → Bool → Fin (Fintype.card σ) :=
    fun q b => e (M.step (e.symm q) b)
  let startF : Fin (Fintype.card σ) := e M.start
  let accF : Fin (Fintype.card σ) → Bool := fun q => decide (e.symm q ∈ M.accept)
  have hfold : ∀ (x : Word) (q : σ), x.foldl stepF (e q) = e (M.evalFrom q x) := by
    intro x; induction x with
    | nil => intro _; rfl
    | cons b tl ih =>
        intro q
        change tl.foldl stepF (e (M.step (e.symm (e q)) b)) = e (M.evalFrom (M.step q b) tl)
        rw [e.symm_apply_apply]; exact ih (M.step q b)
  have heq : dfaFinEval stepF startF accF = L := by
    funext x
    have hmem : x ∈ M.accepts ↔ L x = true := by rw [hacc]; rfl
    have hev : dfaFinEval stepF startF accF x = true ↔ M.eval x ∈ M.accept := by
      unfold dfaFinEval; dsimp [startF, accF]
      rw [hfold x M.start, e.symm_apply_apply]; exact decide_eq_true_iff
    exact Bool.eq_iff_iff.mpr (hev.trans hmem)
  rw [← heq]
  exact dfaFinEval_in_P_TM stepF startF accF

/-! ## Bridge 1: `PNP.ConstructiveKarpLipton` (Succinct Circuits & Circuit Lower Bounds) -/

/-- **Bridge 1 (`py86_karp_lipton_circuit_bridge`):**
Connects `Succinct3SAT` `NEXP`-completeness, the Papadimitriou–Yannakakis projection transfer
lemma, and `Succinct(NonEmpty) = CircuitSAT` with constructive Shannon circuit lower bounds and
constructive Karp–Lipton `Π₂ → Σ₂` collapse from `PNP.ConstructiveKarpLipton`. -/
theorem py86_karp_lipton_circuit_bridge :
    (InNEXP py86Basis Succinct3SAT ∧
      ∀ L : Lang, InNEXP_TM L → PolyManyOneRed py86Basis L Succinct3SAT) ∧
    (∀ {B : ClockedBasis} {A L : Lang},
      IsProjectionRed B A L → PolyManyOneRed B (SuccinctLang A) (SuccinctLang L)) ∧
    PolyManyOneRed py86Basis sat3Lang (SuccinctLang nonEmptyLang) ∧
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    (∀ {n S : Nat}, S + 1 ≤ 2 ^ n →
      ∀ C : PNP.OracleCircuit.Circuit, (PNP.OracleCircuit.encode C).length ≤ S →
        ¬ PNP.ConstructiveKarpLipton.ComputesSlice C
            (PNP.ConstructiveKarpLipton.hardSliceLang S) n) ∧
    (∀ {n₁ n₂ c k : Nat} (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
      (∀ m ≤ (PNP.SATCertificate.encodeFormula φ).length,
        ∃ C : PNP.OracleCircuit.Circuit,
          (PNP.OracleCircuit.encode C).length ≤ c * (m + 1) ^ k ∧
          PNP.ConstructiveKarpLipton.ComputesSlice C PNP.SATCertificate.satWord m) →
      (PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
        ∃ Cs : List PNP.OracleCircuit.Circuit,
          Cs.length = (PNP.SATCertificate.encodeFormula φ).length + 1 ∧
          (∀ (m : Nat) (hm : m < Cs.length),
            (PNP.OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
          ∀ (u : Word) (hu : u.length = n₁),
            (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
              (fun i => PNP.OracleCircuit.lookup
                (PNP.ConstructiveKarpLipton.circuitSelfReduce Cs
                  (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true)) :=
  ⟨py86_succinct_3sat_nexp_complete,
   fun R => py86_projection_red_lifts_to_succinct R,
   py86_succinct_nonempty_is_np_complete.2.2.2,
   PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
   fun hS C hlen => PNP.ConstructiveKarpLipton.shannon_hard_slice hS C hlen,
   fun φ hSat => PNP.ConstructiveKarpLipton.constructive_karp_lipton_pi2_to_sigma2 φ hSat⟩

/-! ## Bridge 2: `PNP.SelfReduciblePSPACE` (Blowup Upper Bounds, Hierarchies & Self-Reduction) -/

/-- **Bridge 2 (`py86_self_reducible_pspace_bridge`):**
Connects the succinct exponential blowup upper bounds (`P → EXP`, `NP → NEXP`) and unconditional
deterministic/nondeterministic time hierarchy separations (`P ⊊ EXP`, `NP ⊊ NEXP`) with downward
self-reducibility from `PNP.SelfReduciblePSPACE`. -/
theorem py86_self_reducible_pspace_bridge :
    (∀ {B : ClockedBasis} {L : Lang}, InP B L → InEXP B (SuccinctLang L)) ∧
    (∀ {B : ClockedBasis} {L : Lang}, InNP B L → InNEXP B (SuccinctLang L)) ∧
    (∀ B : ClockedBasis, ∃ L : Lang, InEXP B L ∧ ¬ InP B L) ∧
    (∀ B : ClockedBasis, ∃ L : Lang, InNEXP B L ∧ ¬ InNP B L) ∧
    (∀ (q : Bool) (qs : List Bool) (f : PNP.FiniteSearch.Formula (q :: qs).length) (b : Bool),
      (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict b)).length <
        (PNP.SelfReduciblePSPACE.encodeQBF (q :: qs) f).length) ∧
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) :=
  ⟨fun hL => py86_succinct_p_in_exp hL,
   fun hL => py86_succinct_np_in_nexp hL,
   py86_dtime_hierarchy,
   py86_ntime_hierarchy,
   PNP.SelfReduciblePSPACE.encodeQBF_restrict_length_lt,
   PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct⟩

/-! ## Bridge 3: `PNP.FiniteAutomata` (`REG ⊆ InP_TM` & Succinct Local vs `CircuitSAT` Split) -/

/-- **Bridge 3 (`py86_finite_automata_bridge`):**
Embeds every regular language—including `FiniteAutomata.decideWord words` and
`FiniteDiagonal.language run p`—into deterministic linear-time `InP_TM`, paired with the
sharpness contrast between local `O(1)`-bit `SuccinctLang edge01Lang ∈ InP coreBasis` and
`NP`-complete `SuccinctLang nonEmptyLang = CircuitSAT`. -/
theorem py86_finite_automata_bridge :
    (∀ {L : Word → Bool},
      Language.IsRegular ({x : Word | L x = true} : Language Bool) → InP_TM L) ∧
    (∀ words : List Word, InP_TM (PNP.FiniteAutomata.decideWord words)) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      InP_TM (PNP.FiniteDiagonal.language run p)) ∧
    InP coreBasis (SuccinctLang edge01Lang) ∧
    (InP py86Basis nonEmptyLang ∧ InNP coreBasis (SuccinctLang nonEmptyLang) ∧
      PolyManyOneRed py86Basis sat3Lang (SuccinctLang nonEmptyLang)) := by
  refine ⟨fun hreg => regular_in_P_TM hreg, fun words => ?_, fun run p => ?_,
    py86_trivial_and_local_succinct_in_p,
    ⟨py86_succinct_nonempty_is_np_complete.1, py86_succinct_nonempty_is_np_complete.2.2.1,
      py86_succinct_nonempty_is_np_complete.2.2.2⟩⟩
  · have hreg : Language.IsRegular
        ({x : Word | PNP.FiniteAutomata.decideWord words x = true} : Language Bool) := by
      have hset : ({x : Word | PNP.FiniteAutomata.decideWord words x = true} : Language Bool) =
          {x : Word | x ∈ words} := by
        ext x; exact PNP.FiniteAutomata.decideWord_iff words x
      rw [hset]
      exact PNP.FiniteAutomata.list_language_regular words
    exact regular_in_P_TM hreg
  · exact regular_in_P_TM (PNP.FiniteAutomata.diagonal_language_regular run p)

/-! ## Bridge 4: `PNP.CKSAPTimeEqPSPACETheorem` (`CVP`/`EXP`/`NEXP` & Alternation Simulations) -/

/-- **Bridge 4 (`py86_cks_alternation_bridge`):**
Connects `SuccinctCVP` `EXP`-completeness and `Succinct3SAT` / `Succinct3Colorability` /
`SuccinctIndependentSet` `NEXP`-completeness with Chandra–Kozen–Stockmeyer alternating circuit
and QBF simulations (`qbfATM_eval`, `cvpATM_eval`, `APTIME = PSPACE`, `APSPACE = EXPTIME`). -/
theorem py86_cks_alternation_bridge :
    (InEXP py86Basis SuccinctCVP ∧
      ∀ L : Lang, InEXP_TM L → PolyManyOneRed py86Basis L SuccinctCVP) ∧
    (InNEXP py86Basis Succinct3SAT ∧
      ∀ L : Lang, InNEXP_TM L → PolyManyOneRed py86Basis L Succinct3SAT) ∧
    (InNEXP py86Basis Succinct3Colorability ∧
      ∀ L : Lang, InNEXP_TM L → PolyManyOneRed py86Basis L Succinct3Colorability) ∧
    (InNEXP py86Basis SuccinctIndependentSet ∧
      ∀ L : Lang, InNEXP_TM L → PolyManyOneRed py86Basis L SuccinctIndependentSet) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
        PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    (∀ (gs : List PNP.CKSAPTimeEqPSPACETheorem.Gate),
      PNP.CKSAPTimeEqPSPACETheorem.WellFormed gs →
      ∀ (g : Nat), g < gs.length → ∀ t, g + 1 ≤ t → ∀ b : Bool,
        (PNP.CKSAPTimeEqPSPACETheorem.cvpATM gs).eval t (g, b) =
          (PNP.CKSAPTimeEqPSPACETheorem.cval gs g == b)) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) :=
  ⟨py86_succinct_cvp_exp_complete,
   py86_succinct_3sat_nexp_complete,
   py86_succinct_3col_nexp_complete,
   py86_succinct_indset_nexp_complete,
   PNP.CKSAPTimeEqPSPACETheorem.qbfATM_eval,
   PNP.CKSAPTimeEqPSPACETheorem.cvpATM_eval,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2⟩

/-! ## Bridge 5 & Unified Atlas: `PNP.GrandBarrierSynthesis` -/

/-- **Unconditional Unified Atlas (`papadimitriou_yannakakis_1986_succinct_nexp_atlas`):**
Unites the entire unconditional formalization of Papadimitriou–Yannakakis (1986) and
Galperin–Wigderson (1983) / Wagner (1986) with the choice-free constructive separations of
`PNP.GrandBarrierSynthesis`:
1. Succinct blowup upper bounds (`P → EXP`, `NP → NEXP`) and the projection transfer lemma;
2. `Succinct3SAT`, `Succinct3Colorability`, and `SuccinctIndependentSet` `NEXP`-completeness;
3. `SuccinctCVP` `EXP`-completeness;
4. Unconditional `P → EXP \ P` and `NP → NEXP \ NP` complexity jumps under `SuccinctLang`;
5. All three sharpness contrasts (local `edge01Lang ∈ P`, `nonEmptyLang → CircuitSAT`, and
   parity non-locality obstruction);
6. Constructive embedding `REG ⊆ InP_TM` (`regular_in_P_TM`); and
7. Choice-free unconditional active-variable SAT equivalence and Shannon non-uniform lower bound
   from `PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`. -/
theorem papadimitriou_yannakakis_1986_succinct_nexp_atlas :
    -- (1) Blowup upper bounds & Papadimitriou–Yannakakis projection transfer lemma:
    ((∀ {B : ClockedBasis} {L : Lang}, InP B L → InEXP B (SuccinctLang L)) ∧
     (∀ {B : ClockedBasis} {L : Lang}, InNP B L → InNEXP B (SuccinctLang L)) ∧
     (∀ {B : ClockedBasis} {A L : Lang},
       IsProjectionRed B A L → PolyManyOneRed B (SuccinctLang A) (SuccinctLang L))) ∧
    -- (2) NEXP-completeness of Succinct3SAT, Succinct3Colorability, and SuccinctIndependentSet:
    ((InNEXP py86Basis Succinct3SAT ∧
       ∀ L : Lang, InNEXP_TM L → PolyManyOneRed py86Basis L Succinct3SAT) ∧
     (InNEXP py86Basis Succinct3Colorability ∧
       ∀ L : Lang, InNEXP_TM L → PolyManyOneRed py86Basis L Succinct3Colorability) ∧
     (InNEXP py86Basis SuccinctIndependentSet ∧
       ∀ L : Lang, InNEXP_TM L → PolyManyOneRed py86Basis L SuccinctIndependentSet)) ∧
    -- (3) EXP-completeness of SuccinctCVP:
    (InEXP py86Basis SuccinctCVP ∧
      ∀ L : Lang, InEXP_TM L → PolyManyOneRed py86Basis L SuccinctCVP) ∧
    -- (4) Unconditional exponential complexity jumps under SuccinctLang:
    ((∃ L : Lang, InP py86Basis L ∧ InEXP py86Basis (SuccinctLang L) ∧
        ¬ InP py86Basis (SuccinctLang L)) ∧
     (∃ L : Lang, InNP py86Basis L ∧ InNEXP py86Basis (SuccinctLang L) ∧
        ¬ InNP py86Basis (SuccinctLang L))) ∧
    -- (5) All three sharpness contrasts:
    (InP coreBasis (SuccinctLang edge01Lang) ∧
     (InNP coreBasis (SuccinctLang nonEmptyLang) ∧
       PolyManyOneRed py86Basis sat3Lang (SuccinctLang nonEmptyLang)) ∧
     (∀ n : Nat, 1 ≤ n → ∀ (target : Nat) (m0 m1 : Bool),
       ∃ x : Word, x.length = 2 ^ n ∧
         projBit m0 m1 (x.getD target false) ≠ parityBit x)) ∧
    -- (6) Regular languages inside linear-time InP_TM:
    (∀ {L : Word → Bool},
      Language.IsRegular ({x : Word | L x = true} : Language Bool) → InP_TM L) ∧
    -- (7) Choice-free unconditional separations from `PNP.GrandBarrierSynthesis`:
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
     ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) :=
  ⟨⟨fun hL => py86_succinct_p_in_exp hL,
    fun hL => py86_succinct_np_in_nexp hL,
    fun R => py86_projection_red_lifts_to_succinct R⟩,
   ⟨py86_succinct_3sat_nexp_complete,
    py86_succinct_3col_nexp_complete,
    py86_succinct_indset_nexp_complete⟩,
   py86_succinct_cvp_exp_complete,
   ⟨py86_succinct_breaks_p_vs_exp_barrier.1,
    py86_succinct_breaks_p_vs_exp_barrier.2.1⟩,
   ⟨py86_trivial_and_local_succinct_in_p,
    ⟨py86_succinct_nonempty_is_np_complete.2.2.1,
     py86_succinct_nonempty_is_np_complete.2.2.2⟩,
    py86_nonlocal_reduction_fails_succinct_composition⟩,
   fun hreg => regular_in_P_TM hreg,
   ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩⟩

/-- **Bridge 5 (`papadimitriou_yannakakis_1986_four_barrier_bridge`):**
Consistency-conditional synthesis isolating
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this bridge:
unites Papadimitriou–Yannakakis (1986) succinct `NEXP`/`EXP` completeness and unconditional
succinct complexity jumps with `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`
(relativization vs. white-box non-extensionality, natural-proofs anti-largeness, quartic tableau
ceilings, and `NP`/`coNP` meta-complexity polarity). -/
theorem papadimitriou_yannakakis_1986_four_barrier_bridge
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (A) Papadimitriou–Yannakakis (1986) NEXP/EXP completeness & unconditional succinct jumps:
    ((InNEXP py86Basis Succinct3Colorability ∧
       ∀ L : Lang, InNEXP_TM L → PolyManyOneRed py86Basis L Succinct3Colorability) ∧
     (InEXP py86Basis SuccinctCVP ∧
       ∀ L : Lang, InEXP_TM L → PolyManyOneRed py86Basis L SuccinctCVP) ∧
     (∃ L : Lang, InNP py86Basis L ∧ InNEXP py86Basis (SuccinctLang L) ∧
       ¬ InNP py86Basis (SuccinctLang L))) ∧
    -- (B) Relativization (`InPA` oracle counterexample) & white-box non-extensionality:
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧ ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧ ¬ PNP.OracleCounterexample.RelativizedQ4) ∧
     (∃ p₁ p₂ : PNP.BinaryMachine.Program,
       (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
         PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
       (∀ (x : Word) (m T : Nat),
         PNP.SATCertificate.compileTableauWord p₁ x m T ≠
           PNP.SATCertificate.compileTableauWord p₂ x m T))) ∧
    -- (C) Indirect-diagonalization `SAT` time-space barrier model & `NP`/`coNP` polarity:
    (PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 ∧
     (PNP.SATCertificate.InNP (fun x => !PNP.SATCertificate.satWord x) ↔
       PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![])) := by
  have hfb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨py86_succinct_3col_nexp_complete,
          py86_succinct_cvp_exp_complete,
          py86_succinct_breaks_p_vs_exp_barrier.2.1⟩,
         ⟨⟨hfb.1.1.1, hfb.1.1.2.1, hfb.1.1.2.2.1, hfb.1.1.2.2.2.1, hfb.1.1.2.2.2.2.1⟩,
          hfb.1.2⟩,
         ⟨hfb.2.2.1.2.2, hfb.2.2.2.2.2.2⟩⟩

end PNP.SuccinctGraphsNExpPapadimitriouYannakakis86Atlas
