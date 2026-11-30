/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.IRCalcCore

/-!
# `LD-Q-Res` Circuit Strategy Extraction, `IR-calc`, & `IR(M)-calc` (`PNP.IRMCalcCore`)

This module finishes polynomial Boolean circuit strategy extraction for `LD-Q-Res` and formalizes
the Beyersdorff–Chew–Janota instantiation-resolution calculi `IR-calc` and `IR(M)-calc` together
with all core `p`-simulations:

1. **Polynomial Boolean Circuit Strategy Extraction for `LD-Q-Res` (`ldQResToCircuit`):**
   - Threads `stepRestrictLDRoundWire` and `evalLDWireDecision` across the quantifier prefix of
     `Φ` (`runLDQResWirePrefix`), proving `ldQRes_extracts_poly_circuit_strategy` in explicit
     polynomial gate size (`≤ ldMaxVar Φ + 3 + Φ.qprefix.length * π.size * (142 * π.litSize + 75)`).

2. **`IR-calc` (`IRCalcProof`) & Core `p`-Simulations:**
   - Formalizes annotated literals `x^τ` (`IRLit`), axiom instantiation, resolution, and explicit
     instantiation (`inst`), together with `stripDAGWeaken`, `irCalc_p_simulates_forallExpRes`
     (`∀Exp+Res ≤_p IR-calc`), and `irCalc_p_simulates_qRes` (`Q-Res ≤_p IR-calc`).

3. **`IR(M)-calc` (`IRMCalcProof`) & Core `p`-Simulations:**
   - Extends annotations to `{0, 1, *}` (`LDPol`) with the Beyersdorff–Chew–Janota resolution and
     merging rules (`IRMStep`), proving `irmCalc_p_simulates_irCalc` (`IR-calc ≤_p IR(M)-calc`)
     and `irmCalc_p_simulates_ldQRes` (`LD-Q-Res ≤_p IR(M)-calc`).
-/

namespace PNP.IRMCalcCore

open PNP.OracleCircuit
open PNP.PigeonholeTreeResolution hiding Word Clause CNF
open PNP.DAGResolutionWidthSize
open PNP.QBFProofComplexityCore
open PNP.LongDistanceQResCore
open PNP.IRCalcCore

/-! ## Section 1: `LD-Q-Res` Prefix Wire Runner & Polynomial Circuit Strategy Extraction -/

/-- Maximum variable identifier occurring in the quantifier prefix of `Φ`. -/
def ldMaxVar (Φ : PCNF) : Nat :=
  (Φ.qprefix.map Prod.snd).foldl max 0

private theorem foldl_max_ge_init_irm : ∀ (l : List Nat) (init : Nat),
    init ≤ l.foldl max init
  | [], _ => Nat.le_refl _
  | x :: xs, init =>
      Nat.le_trans (Nat.le_max_left _ _) (foldl_max_ge_init_irm xs (max init x))

private theorem ldMaxVar_ge_mem {Φ : PCNF} {v : Nat} (hv : v ∈ prefixVars Φ.qprefix) :
    v ≤ ldMaxVar Φ := by
  dsimp only [ldMaxVar, prefixVars] at hv ⊢
  suffices h : ∀ (l : List Nat) (init : Nat), v ∈ l → v ≤ l.foldl max init from h _ 0 hv
  intro l
  induction l with
  | nil => intro _ hmem; cases hmem
  | cons x xs ih =>
      intro init hmem
      rcases List.mem_cons.mp hmem with rfl | hxs
      · exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge_init_irm xs (max init v))
      · exact ih (max init x) hxs

private theorem mergeLitInto_length_le (acc : LDClause) (l : LDLit) :
    (mergeLitInto acc l).length ≤ acc.length + 1 := by
  induction acc with
  | nil => simp [mergeLitInto]
  | cons h t ih =>
      dsimp only [mergeLitInto]
      split_ifs
      · simp
      · simp only [List.length_cons]
        omega

private theorem normLDClause_length_le (c : LDClause) :
    (normLDClause c).length ≤ c.length := by
  dsimp only [normLDClause]
  suffices h : ∀ (c' acc : LDClause), (c'.foldl mergeLitInto acc).length ≤ acc.length + c'.length from
    by simpa using h c []
  intro c'
  induction c' with
  | nil => intro acc; simp
  | cons l ls ih =>
      intro acc
      dsimp only [List.foldl]
      have := mergeLitInto_length_le acc l
      have ih1 := ih (mergeLitInto acc l)
      simp only [List.length_cons]
      omega

private theorem ldMaxClauseLen_le_litSize (steps : List LDStep) :
    ldMaxClauseLen steps ≤ steps.foldl (fun acc s => acc + s.litCost) 0 := by
  dsimp only [ldMaxClauseLen]
  suffices h : ∀ (ss : List LDStep) (accM accS : Nat), accM ≤ accS →
      (ss.map (fun s => s.clause.length)).foldl max accM ≤
        ss.foldl (fun acc s => acc + s.litCost) accS from
    h steps 0 0 (Nat.le_refl 0)
  intro ss
  induction ss with
  | nil => intro _ _ hle; exact hle
  | cons s rest ih =>
      intro accM accS hle
      have hsl : s.clause.length ≤ s.litCost := by
        cases s with
        | axiomClause c =>
            dsimp only [LDStep.clause, LDStep.litCost]
            exact Nat.le_trans (normLDClause_length_le _) (by simp [ldClauseFromQClause])
        | univRed _ _ _ | ldResolve _ _ _ _ => simp [LDStep.clause, LDStep.litCost]
      exact ih (max accM s.clause.length) (accS + s.litCost) (by omega)

/-- Causal prefix circuit builder mirroring `runLDQResStrategyAux` over `P_rem`. -/
def runLDQResWirePrefix (PFull : Prefix) (steps : List LDStep) (wFalse : Nat) :
    Prefix → CBState → List LDWireStep → Nat → CBState × Nat
  | [], cb, _, _ => (cb, wFalse)
  | (.exist, x) :: rest, cb, ws, targetU =>
      let (cb1, ws1) := stepRestrictLDRoundWire PFull wFalse x x cb steps ws
      runLDQResWirePrefix PFull steps wFalse rest cb1 ws1 targetU
  | (.univ, v) :: rest, cb, ws, targetU =>
      let (cb1, wB) := evalLDWireDecision PFull wFalse cb steps ws v
      if targetU = v then (cb1, wB)
      else
        let (cb2, ws2) := stepRestrictLDRoundWire PFull wFalse v wB cb1 steps ws
        runLDQResWirePrefix PFull steps wFalse rest cb2 ws2 targetU

private theorem ldRoundInv_exist_noSatAt {Φ : PCNF} {steps : List LDStep}
    {t : Nat} (ht : t < Φ.qprefix.length) {a : QAssign} {st : List LDStepState}
    (hst : ldRoundInv Φ t a steps st)
    (hq : (Φ.qprefix[t]'ht).1 = .exist)
    {m : Nat} (hm : m < steps.length)
    (hm_empty : ∃ sm, st[m]? = some sm ∧ sm.core = some []) (b : Bool) :
    ∀ u₀ idx qc, steps[m]'hm = .univRed u₀ idx qc →
      levelOf Φ.qprefix u₀ ≤ t →
      ∀ st₀ d₀, st[idx]? = some st₀ → st₀.core = some d₀ →
        noSatAt (Φ.qprefix[t]'ht).2 b d₀ := by
  intro u₀ idx qc hm_eq _ st₀ d₀ hst₀ hd₀ l hl hlv
  have hidx_inv := (hst.2.2 m hm).2.1 u₀ idx qc hm_eq
  have hi_st : idx < st.length := hst.1 ▸ Nat.lt_trans hidx_inv.1 hm
  have hm_st : m < st.length := hst.1 ▸ hm
  have hcore_m : (st[m]'hm_st).core = some [] := by
    obtain ⟨sm', hsm', hc'⟩ := hm_empty
    rw [List.getElem?_eq_getElem hm_st] at hsm'
    injection hsm' with hmeq
    rw [hmeq]
    exact hc'
  have hcore_idx : (st[idx]'hi_st).core = some d₀ := by
    rw [List.getElem?_eq_getElem hi_st] at hst₀
    injection hst₀ with hieq
    rw [hieq]
    exact hd₀
  have hfilt_eq : d₀.filter (fun l' => !(isUnivVar Φ.qprefix l'.var &&
      decide (levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix l'.var))) = [] := by
    have h1 := hidx_inv.2.2.2
    rw [hcore_m, hcore_idx] at h1
    exact Option.some.inj h1.symm
  have hq_v : quantOf Φ.qprefix (Φ.qprefix[t]'ht).2 = some .exist := by
    rw [quantOf_getElem_eq Φ.wf_prefix ht, hq]
  have hnot_u : isUnivVar Φ.qprefix l.var = false := by
    have hqe : quantOf Φ.qprefix l.var = some .exist := hlv ▸ hq_v
    simp [isUnivVar, hqe]
  have hsurv : l ∈ d₀.filter (fun l' => !(isUnivVar Φ.qprefix l'.var &&
      decide (levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix l'.var))) :=
    List.mem_filter.mpr ⟨hl, by simp [hnot_u]⟩
  rw [hfilt_eq] at hsurv
  cases hsurv

private theorem ldRoundInv_univ_noSatAt {Φ : PCNF} {steps : List LDStep}
    {t : Nat} (ht : t < Φ.qprefix.length) {a : QAssign} {st : List LDStepState}
    (hst : ldRoundInv Φ t a steps st)
    (_hq : (Φ.qprefix[t]'ht).1 = .univ)
    {m : Nat} (hm : m < steps.length)
    (_hm_empty : ∃ sm, st[m]? = some sm ∧ sm.core = some [])
    (hfind_m : (List.range steps.length).find?
      (fun k => match st[k]? with | some sk => decide (sk.core = some []) | none => false) = some m) :
    let v₀ := (Φ.qprefix[t]'ht).2
    let b := evalLDQResDecision Φ.qprefix steps st v₀
    ∀ u₀ idx qc, steps[m]'hm = .univRed u₀ idx qc →
      levelOf Φ.qprefix u₀ ≤ t →
      ∀ st₀ d₀, st[idx]? = some st₀ → st₀.core = some d₀ →
        noSatAt v₀ b d₀ := by
  intro v₀ b u₀ idx qc hm_eq hle_u₀ st₀ d₀ hst₀ hd₀ l hl hlv
  have hlev_v₀ : levelOf Φ.qprefix v₀ = t := levelOf_getElem_eq Φ.wf_prefix ht
  have hidx_inv := (hst.2.2 m hm).2.1 u₀ idx qc hm_eq
  have hi_st : idx < st.length := hst.1 ▸ Nat.lt_trans hidx_inv.1 hm
  have hd₀_inv := (hst.2.2 idx (Nat.lt_trans hidx_inv.1 hm)).2.2.2.1 d₀
    (by
      rw [List.getElem?_eq_getElem hi_st] at hst₀
      injection hst₀ with heq
      rw [heq]
      exact hd₀)
  have hns_t : l.pol ≠ .star := hd₀_inv.2.2.1 l hl (hlv ▸ hlev_v₀)
  have hb_eq : b = !decide (⟨v₀, .pos⟩ ∈ d₀) := by
    dsimp only [b, evalLDQResDecision]
    erw [hfind_m]
    dsimp only
    rw [List.getElem?_eq_getElem hm, hm_eq]
    dsimp only
    have hcond : decide (levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix v₀) = true :=
      decide_eq_true (by rw [hlev_v₀]; exact hle_u₀)
    simp only [hcond, ↓reduceIte, hst₀, Option.bind_some, hd₀]
  rw [hb_eq]
  by_cases hpos : ⟨v₀, .pos⟩ ∈ d₀
  · have hleq := eq_of_mem_ld_nodup hd₀_inv.2.2.2.1 hl hpos hlv
    simp [hpos, hleq, ldLitSat]
  · have hneg : l = ⟨v₀, .neg⟩ := by
      cases l with | mk lv lp =>
      dsimp only at hlv hns_t
      subst hlv
      cases lp with
      | pos => exact absurd hl hpos
      | neg => rfl
      | star => exact absurd rfl hns_t
    simp [hpos, hneg, ldLitSat]

private theorem runLDQResWirePrefix_spec {Φ : PCNF} (π : LDQResProof Φ)
    (wFalse targetU : Nat) (A : Word → Bool) (x : Word) (e : QAssign)
    (hA_ex : ∀ v, quantOf Φ.qprefix v = some .exist → lookup x v = e v) :
    ∀ (P_rem : Prefix) (t : Nat) (a : QAssign) (st : List LDStepState)
      (cb : CBState) (ws : List LDWireStep),
      (∀ (i : Nat) (hi : i < P_rem.length),
        ∃ ht : t + i < Φ.qprefix.length, Φ.qprefix[t + i]'ht = P_rem[i]'hi) →
      t + P_rem.length = Φ.qprefix.length →
      ldRoundInv Φ t a π.steps st →
      (∃ m < π.steps.length, ∃ sm, st[m]? = some sm ∧ sm.core = some []) →
      cb.Valid →
      wFalse < cb.gates.length →
      (∀ A' x', cb.evalAt A' x' wFalse = false) →
      (∀ v ∈ prefixVars Φ.qprefix, v < cb.gates.length ∧ cb.evalAt A x v = lookup x v) →
      LDWireRoundInv π.steps cb A x st ws →
      let (cb', wOut) := runLDQResWirePrefix Φ.qprefix π.steps wFalse P_rem cb ws targetU
      cb'.varCount = cb.varCount ∧
      cb.gates.length ≤ cb'.gates.length ∧
      cb'.gates.length ≤ cb.gates.length +
        P_rem.length * (π.steps.length * (142 * ldMaxClauseLen π.steps + 75)) ∧
      cb'.Valid ∧
      wOut < cb'.gates.length ∧
      (∀ A' x' w, w < cb.gates.length → cb'.evalAt A' x' w = cb.evalAt A' x' w) ∧
      (quantOf P_rem targetU = some .univ →
        cb'.evalAt A x wOut =
          runLDQResStrategyAux Φ.qprefix π.steps P_rem st targetU e) := by
  intro P_rem
  induction P_rem with
  | nil =>
      intro t a st cb ws _ _ _ _ hcbv hfb _ _ _
      refine ⟨rfl, Nat.le_refl _, by simp, hcbv, hfb, fun _ _ _ _ => rfl, ?_⟩
      intro hu
      cases hu
  | cons hd tl ih =>
      intro t a st cb ws hmatch hlen hinv hm_ex hcbv hfb hf_ev hinp hwinv
      obtain ⟨ht0, hq0⟩ := hmatch 0 (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at ht0 hq0
      have hmatch_tl : ∀ (i : Nat) (hi : i < tl.length),
          ∃ ht : (t + 1) + i < Φ.qprefix.length, Φ.qprefix[(t + 1) + i]'ht = tl[i]'hi := by
        intro i hi
        obtain ⟨ht', hq'⟩ := hmatch (i + 1) (Nat.succ_lt_succ hi)
        exact ⟨by omega, by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hq'⟩
      have hlen_tl : (t + 1) + tl.length = Φ.qprefix.length := by
        simp only [List.length_cons] at hlen; omega
      let pMin : Nat → Bool := fun k =>
        match st[k]? with
        | some sk => decide (sk.core = some [])
        | none => false
      have hex_pMin : ∃ k < π.steps.length, pMin k = true := by
        obtain ⟨m₀, hm₀, sm₀, hsm₀, hc₀⟩ := hm_ex
        exact ⟨m₀, hm₀, by simp [pMin, hsm₀, hc₀]⟩
      obtain ⟨m, hm, hfind_m, hpm_true, hmin_lt⟩ := list_range_find_min hex_pMin
      have hm_empty : ∃ sm, st[m]? = some sm ∧ sm.core = some [] := by
        dsimp only [pMin] at hpm_true
        cases hsm : st[m]? with
        | none => rw [hsm] at hpm_true; cases hpm_true
        | some sm => rw [hsm] at hpm_true; exact ⟨sm, rfl, decide_eq_true_eq.mp hpm_true⟩
      have hmin_props : ∀ j < m, ∀ sj, st[j]? = some sj → sj.core ≠ some [] := by
        intro j hjm sj hsj hbad
        have hf := hmin_lt j hjm
        dsimp only [pMin] at hf
        rw [hsj] at hf; simp [hbad] at hf
      let v₀ := (Φ.qprefix[t]'ht0).2
      have hv₀_eq : hd.2 = v₀ := by rw [← hq0]
      have hv₀_mem : v₀ ∈ prefixVars Φ.qprefix :=
        List.mem_map.mpr ⟨Φ.qprefix[t], List.getElem_mem ht0, rfl⟩
      rcases hd with ⟨q1, w1⟩
      dsimp only at hv₀_eq
      cases q1 with
      | exist =>
          have hq_ex : (Φ.qprefix[t]'ht0).1 = .exist := by rw [hq0]
          have hw1_q : quantOf Φ.qprefix w1 = some .exist := by
            rw [hv₀_eq]; exact (quantOf_getElem_eq Φ.wf_prefix ht0).trans (congrArg some hq_ex)
          have hAx : lookup x w1 = e w1 := hA_ex w1 hw1_q
          have hw1_mem : w1 ∈ prefixVars Φ.qprefix := hv₀_eq ▸ hv₀_mem
          obtain ⟨hw1_b, hw1_ev⟩ := hinp w1 hw1_mem
          have huniv_m := ldRoundInv_exist_noSatAt ht0 hinv hq_ex hm hm_empty (e v₀)
          have hstep_sem := restrictLDRound_step π.valid ht0 a (e v₀) hinv hm hm_empty hmin_props huniv_m
          have hv₀_is_w1 : (Φ.qprefix[t]'ht0).2 = w1 := hv₀_eq.symm
          dsimp only [v₀] at hstep_sem
          rw [hv₀_is_w1] at hstep_sem
          have hstep_w := stepRestrictLDRoundWire_spec π.valid hinv hstep_sem.1 hcbv hfb
            hw1_b (hf_ev A x) (hw1_ev.trans hAx) hwinv
          rcases h1 : stepRestrictLDRoundWire Φ.qprefix wFalse w1 w1 cb π.steps ws with ⟨cb1, ws1⟩
          rw [h1] at hstep_w
          obtain ⟨hvc1, hge1, hle1, hval1, hm1, hwinv1⟩ := hstep_w
          have hinp1 : ∀ v ∈ prefixVars Φ.qprefix,
              v < cb1.gates.length ∧ cb1.evalAt A x v = lookup x v := by
            intro v hv
            obtain ⟨hvb, hve⟩ := hinp v hv
            exact ⟨by omega, (hm1 A x v hvb).trans hve⟩
          have hrec := ih (t + 1) (updateAssign a w1 (e w1)) (restrictLDRound Φ.qprefix w1 (e w1) π.steps st)
            cb1 ws1 hmatch_tl hlen_tl hstep_sem.1 ⟨m, hm, hstep_sem.2⟩
            hval1 (by omega) (fun A' x' => (hm1 A' x' wFalse hfb).trans (hf_ev A' x'))
            hinp1 hwinv1
          dsimp only [runLDQResWirePrefix]
          rw [h1]
          rcases h2 : runLDQResWirePrefix Φ.qprefix π.steps wFalse tl cb1 ws1 targetU with ⟨cb2, wOut2⟩
          rw [h2] at hrec
          dsimp only
          obtain ⟨hvc2, hge2, hle2, hval2, hw2, hm2, hev2⟩ := hrec
          refine ⟨hvc2.trans hvc1, by omega, ?_, hval2, hw2, fun A' x' w hw => ?_, ?_⟩
          · have hstep_le : π.steps.length * (130 * ldMaxClauseLen π.steps + 60) ≤
                π.steps.length * (142 * ldMaxClauseLen π.steps + 75) :=
              Nat.mul_le_mul_left _ (by omega)
            calc cb2.gates.length
                ≤ cb1.gates.length + tl.length * (π.steps.length * (142 * ldMaxClauseLen π.steps + 75)) := hle2
              _ ≤ (cb.gates.length + π.steps.length * (130 * ldMaxClauseLen π.steps + 60)) +
                    tl.length * (π.steps.length * (142 * ldMaxClauseLen π.steps + 75)) :=
                  Nat.add_le_add_right hle1 _
              _ ≤ cb.gates.length + ((Quant.exist, w1) :: tl).length *
                    (π.steps.length * (142 * ldMaxClauseLen π.steps + 75)) := by
                  rw [List.length_cons, Nat.succ_mul]
                  linarith
          · rw [hm2 A' x' w (by omega), hm1 A' x' w hw]
          · intro hu_cons
            have htu_ne : targetU ≠ w1 := by
              intro heq; subst heq; simp [quantOf] at hu_cons
            have hu_tl : quantOf tl targetU = some .univ := by
              simpa [quantOf, htu_ne] using hu_cons
            dsimp only [runLDQResStrategyAux, v₀]
            exact hev2 hu_tl
      | univ =>
          have hq_un : (Φ.qprefix[t]'ht0).1 = .univ := by rw [hq0]
          rcases h1 : evalLDWireDecision Φ.qprefix wFalse cb π.steps ws w1 with ⟨cb1, wB⟩
          have heval_w' := evalLDWireDecision_spec (targetU := w1) hinv hcbv hfb (hf_ev A x) hwinv
          rw [h1] at heval_w'
          obtain ⟨hvc1, hge1, hle1, hval1, hwB1, hm1, hev1⟩ := heval_w'
          dsimp only [runLDQResWirePrefix]
          rw [h1]
          by_cases htu_eq : targetU = w1
          · simp only [htu_eq, ↓reduceIte]
            refine ⟨hvc1, hge1, ?_, hval1, hwB1, hm1, ?_⟩
            · have hle_eval : π.steps.length * (12 * ldMaxClauseLen π.steps + 15) ≤
                  π.steps.length * (142 * ldMaxClauseLen π.steps + 75) :=
                Nat.mul_le_mul_left _ (by omega)
              calc cb1.gates.length
                  ≤ cb.gates.length + π.steps.length * (12 * ldMaxClauseLen π.steps + 15) := hle1
                _ ≤ cb.gates.length + (π.steps.length * (142 * ldMaxClauseLen π.steps + 75) +
                      tl.length * (π.steps.length * (142 * ldMaxClauseLen π.steps + 75))) :=
                    Nat.add_le_add_left (Nat.le_trans hle_eval (Nat.le_add_right _ _)) _
                _ = cb.gates.length + ((Quant.univ, w1) :: tl).length *
                      (π.steps.length * (142 * ldMaxClauseLen π.steps + 75)) := by
                    rw [List.length_cons, Nat.succ_mul]
                    ring
            · intro _
              dsimp only [runLDQResStrategyAux]
              simp only [↓reduceIte]
              exact hev1
          · simp only [htu_eq, ↓reduceIte]
            let b := evalLDQResDecision Φ.qprefix π.steps st w1
            have huniv_m := ldRoundInv_univ_noSatAt ht0 hinv hq_un hm hm_empty hfind_m
            have hv₀_is_w1 : (Φ.qprefix[t]'ht0).2 = w1 := hv₀_eq.symm
            dsimp only [v₀] at huniv_m
            rw [hv₀_is_w1] at huniv_m
            have hstep_sem := restrictLDRound_step π.valid ht0 a b hinv hm hm_empty hmin_props
              (fun u₀ idx qc hm_eq hle st₀ d₀ hst₀ hd₀ => by
                simpa only [hv₀_is_w1] using huniv_m u₀ idx qc hm_eq hle st₀ d₀ hst₀ hd₀)
            dsimp only [v₀] at hstep_sem
            rw [hv₀_is_w1] at hstep_sem
            have hwinv1 : LDWireRoundInv π.steps cb1 A x st ws :=
              ldWireRoundInv_mono hge1 (fun w hw => hm1 A x w hw) hwinv
            have hstep_w := stepRestrictLDRoundWire_spec π.valid hinv hstep_sem.1 hval1
              (by omega) hwB1 ((hm1 A x wFalse hfb).trans (hf_ev A x)) hev1 hwinv1
            rcases h2 : stepRestrictLDRoundWire Φ.qprefix wFalse w1 wB cb1 π.steps ws with ⟨cb2, ws2⟩
            rw [h2] at hstep_w
            obtain ⟨hvc2, hge2, hle2, hval2, hm2, hwinv2⟩ := hstep_w
            have hinp2 : ∀ v ∈ prefixVars Φ.qprefix,
                v < cb2.gates.length ∧ cb2.evalAt A x v = lookup x v := by
              intro v hv
              obtain ⟨hvb, hve⟩ := hinp v hv
              have hvb1 : v < cb1.gates.length := Nat.lt_of_lt_of_le hvb hge1
              exact ⟨Nat.lt_of_lt_of_le hvb1 hge2,
                (hm2 A x v hvb1).trans ((hm1 A x v hvb).trans hve)⟩
            have hrec := ih (t + 1) (updateAssign a w1 b) (restrictLDRound Φ.qprefix w1 b π.steps st)
              cb2 ws2 hmatch_tl hlen_tl hstep_sem.1 ⟨m, hm, hstep_sem.2⟩
              hval2 (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hfb hge1) hge2)
              (fun A' x' => (hm2 A' x' wFalse (Nat.lt_of_lt_of_le hfb hge1)).trans
                ((hm1 A' x' wFalse hfb).trans (hf_ev A' x')))
              hinp2 hwinv2
            dsimp only
            rcases h3 : runLDQResWirePrefix Φ.qprefix π.steps wFalse tl cb2 ws2 targetU with ⟨cb3, wOut3⟩
            rw [h3] at hrec
            dsimp only
            obtain ⟨hvc3, hge3, hle3, hval3, hw3, hm3, hev3⟩ := hrec
            refine ⟨hvc3.trans (hvc2.trans hvc1), Nat.le_trans hge1 (Nat.le_trans hge2 hge3), ?_,
              hval3, hw3, fun A' x' w hw => ?_, ?_⟩
            · have hsum_le : π.steps.length * (12 * ldMaxClauseLen π.steps + 15) +
                  π.steps.length * (130 * ldMaxClauseLen π.steps + 60) =
                  π.steps.length * (142 * ldMaxClauseLen π.steps + 75) := by ring
              calc cb3.gates.length
                  ≤ cb2.gates.length + tl.length * (π.steps.length * (142 * ldMaxClauseLen π.steps + 75)) := hle3
                _ ≤ (cb1.gates.length + π.steps.length * (130 * ldMaxClauseLen π.steps + 60)) +
                      tl.length * (π.steps.length * (142 * ldMaxClauseLen π.steps + 75)) :=
                    Nat.add_le_add_right hle2 _
                _ ≤ ((cb.gates.length + π.steps.length * (12 * ldMaxClauseLen π.steps + 15)) +
                      π.steps.length * (130 * ldMaxClauseLen π.steps + 60)) +
                      tl.length * (π.steps.length * (142 * ldMaxClauseLen π.steps + 75)) :=
                    Nat.add_le_add_right (Nat.add_le_add_right hle1 _) _
                _ = cb.gates.length + ((Quant.univ, w1) :: tl).length *
                      (π.steps.length * (142 * ldMaxClauseLen π.steps + 75)) := by
                    rw [List.length_cons, Nat.succ_mul]
                    linarith [hsum_le]
            · have hw1 : w < cb1.gates.length := Nat.lt_of_lt_of_le hw hge1
              have hw2 : w < cb2.gates.length := Nat.lt_of_lt_of_le hw1 hge2
              rw [hm3 A' x' w hw2, hm2 A' x' w hw1, hm1 A' x' w hw]
            · intro hu_cons
              have hu_tl : quantOf tl targetU = some .univ := by
                simpa [quantOf, htu_eq] using hu_cons
              dsimp only [runLDQResStrategyAux, v₀]
              simp only [htu_eq, ↓reduceIte]
              exact hev3 hu_tl

/-- Compile an `LDQResProof Φ` and universal target variable `targetU` into a polynomial-size
Boolean `OracleCircuit.Circuit` computing `(extractLDQResStrategy π).resp targetU`. -/
def ldQResToCircuit {Φ : PCNF} (π : LDQResProof Φ) (targetU : Nat) : Circuit :=
  let c0 := CBState.initInputs (ldMaxVar Φ + 1)
  let (c1, wTrue) := c0.mkConst true
  let (c2, wFalse) := c1.mkConst false
  let wsInit := initLDWireState Φ.qprefix π.steps c2 wTrue wFalse
  let (cbOut, wOut) := runLDQResWirePrefix Φ.qprefix π.steps wFalse Φ.qprefix c2 wsInit targetU
  { varCount := cbOut.varCount
    gates := cbOut.gates
    output := wOut }

/-- **Polynomial Boolean Circuit Strategy Extraction for `LD-Q-Res`:**
From any `π : LDQResProof Φ`, `extractLDQResStrategy π` is a winning universal strategy (`falsifies`)
and for every universal variable `targetU`, `ldQResToCircuit π targetU` is a well-formed Boolean
`Circuit` of polynomial gate size `≤ ldMaxVar Φ + 3 + Φ.qprefix.length * π.size * (142 * π.litSize + 75)`
computing `(extractLDQResStrategy π).resp targetU`. -/
theorem ldQRes_extracts_poly_circuit_strategy {Φ : PCNF} (π : LDQResProof Φ) (targetU : Nat) :
    let S := extractLDQResStrategy π
    let C := ldQResToCircuit π targetU
    S.falsifies ∧ C.WellFormed ∧ C.varCount = ldMaxVar Φ + 1 ∧
    C.gates.length ≤ ldMaxVar Φ + 3 + Φ.qprefix.length * π.size * (142 * π.litSize + 75) ∧
    (quantOf Φ.qprefix targetU = some .univ →
      ∀ (x : Word) (e : QAssign),
        (∀ v, quantOf Φ.qprefix v = some .exist → e v = lookup x v) →
        S.resp targetU e = evaluate (fun _ => false) C x) := by
  intro S C
  have hfals : S.falsifies := ldQRes_extracts_winning_strategy π
  let c0 := CBState.initInputs (ldMaxVar Φ + 1)
  rcases h0 : cbState_initInputs_valid (ldMaxVar Φ + 1) with ⟨hv0, hvc0, hgl0, hev0⟩
  rcases h1 : c0.mkConst true with ⟨c1, wTrue⟩
  have hm1 := cbState_mkConst_spec c0 true hv0
  rw [h1] at hm1
  obtain ⟨hvc1, hgl1, hgle1, hv1, hwT, hpres1, hevT⟩ := hm1
  rcases h2 : c1.mkConst false with ⟨c2, wFalse⟩
  have hm2 := cbState_mkConst_spec c1 false hv1
  rw [h2] at hm2
  obtain ⟨hvc2, hgl2, hgle2, hv2, hwF, hpres2, hevF⟩ := hm2
  have hwT2 : wTrue < c2.gates.length := by omega
  have hevT2 : ∀ A' x', c2.evalAt A' x' wTrue = true := fun A' x' =>
    (hpres2 A' x' wTrue hwT).trans (hevT A' x')
  have hinp2 : ∀ A' x' v, v ∈ prefixVars Φ.qprefix →
      v < c2.gates.length ∧ c2.evalAt A' x' v = lookup x' v := by
    intro A' x' v hv
    have hv_lt : v < ldMaxVar Φ + 1 := Nat.lt_succ_of_le (ldMaxVar_ge_mem hv)
    have hvc0' : v < c0.gates.length := by rw [hgl0]; exact hv_lt
    have hvc1' : v < c1.gates.length := by omega
    refine ⟨by omega, ?_⟩
    rw [hpres2 A' x' v hvc1', hpres1 A' x' v hvc0', hev0 A' x' v hv_lt]
  have hinit0 := initLDState_inv π.valid (fun _ => false)
  have hinv0 := hinit0.1
  have hm_init : ∃ m < π.steps.length,
      ∃ sm, let st0 := initLDState Φ.qprefix π.steps; st0[m]? = some sm ∧ sm.core = some [] := by
    have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
    let m := π.steps.length - 1
    have hm_lt : m < π.steps.length := Nat.sub_lt hpos Nat.one_pos
    obtain ⟨sm, hsm_eq, hsm_core⟩ := hinit0.2 π.nonempty π.concludes_empty
    exact ⟨m, hm_lt, sm, hsm_eq, hsm_core⟩
  have hspec_all : ∀ (A' : Word → Bool) (x' : Word) (e' : QAssign),
      (∀ v, quantOf Φ.qprefix v = some .exist → lookup x' v = e' v) →
      let (cbOut, wOut) := runLDQResWirePrefix Φ.qprefix π.steps wFalse Φ.qprefix c2
        (initLDWireState Φ.qprefix π.steps c2 wTrue wFalse) targetU
      cbOut.varCount = c2.varCount ∧
      c2.gates.length ≤ cbOut.gates.length ∧
      cbOut.gates.length ≤ c2.gates.length +
        Φ.qprefix.length * (π.steps.length * (142 * ldMaxClauseLen π.steps + 75)) ∧
      cbOut.Valid ∧
      wOut < cbOut.gates.length ∧
      (quantOf Φ.qprefix targetU = some .univ →
        cbOut.evalAt A' x' wOut =
          runLDQResStrategyAux Φ.qprefix π.steps Φ.qprefix
            (initLDState Φ.qprefix π.steps) targetU e') := by
    intro A' x' e' hA'
    have hwinv0 := initLDWireState_inv (Φ := Φ) (steps := π.steps) hwT2 hwF hevT2 hevF A' x'
    have hrun := runLDQResWirePrefix_spec π wFalse targetU A' x' e' hA'
      Φ.qprefix 0 (fun _ => false) (initLDState Φ.qprefix π.steps) c2
      (initLDWireState Φ.qprefix π.steps c2 wTrue wFalse)
      (fun i hi => ⟨by omega, by simp⟩) (Nat.zero_add _) hinv0 hm_init hv2 hwF hevF
      (hinp2 A' x') hwinv0
    rcases hrun with ⟨hvc, hge, hle, hval, hw, _, hev⟩
    exact ⟨hvc, hge, hle, hval, hw, hev⟩
  have htriv := hspec_all (fun _ => false) [] (fun _ => false) (fun _ _ => rfl)
  rcases hrun_eq : runLDQResWirePrefix Φ.qprefix π.steps wFalse Φ.qprefix c2
      (initLDWireState Φ.qprefix π.steps c2 wTrue wFalse) targetU with ⟨cbOut, wOut⟩
  rw [hrun_eq] at htriv
  obtain ⟨hvcOut, _, hleOut, hvalOut, hwOut, _⟩ := htriv
  have hwfC : C.WellFormed := by
    dsimp only [C, ldQResToCircuit]
    rw [h1, h2, hrun_eq]
    dsimp only
    refine ⟨hwOut, fun i => by simpa only [Nat.zero_add] using pureGatesValid_to_circuit_valid hvalOut i⟩
  have hmax_le : ldMaxClauseLen π.steps ≤ π.litSize := by
    dsimp only [LDQResProof.litSize]
    exact ldMaxClauseLen_le_litSize π.steps
  have hmul_le : Φ.qprefix.length * (π.steps.length * (142 * ldMaxClauseLen π.steps + 75)) ≤
      Φ.qprefix.length * π.size * (142 * π.litSize + 75) := by
    calc Φ.qprefix.length * (π.steps.length * (142 * ldMaxClauseLen π.steps + 75))
        ≤ Φ.qprefix.length * (π.steps.length * (142 * π.litSize + 75)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = Φ.qprefix.length * π.size * (142 * π.litSize + 75) := by
          dsimp only [LDQResProof.size]; rw [Nat.mul_assoc]
  have hc2_le : c2.gates.length ≤ ldMaxVar Φ + 3 := by
    have h1_le : c1.gates.length ≤ ldMaxVar Φ + 2 := by
      have hc0_len : c0.gates.length = ldMaxVar Φ + 1 := hgl0
      omega
    omega
  have hlen_bound : cbOut.gates.length ≤
      ldMaxVar Φ + 3 + Φ.qprefix.length * π.size * (142 * π.litSize + 75) := by
    calc cbOut.gates.length
        ≤ c2.gates.length + Φ.qprefix.length * (π.steps.length * (142 * ldMaxClauseLen π.steps + 75)) := hleOut
      _ ≤ (ldMaxVar Φ + 3) + Φ.qprefix.length * π.size * (142 * π.litSize + 75) :=
          Nat.add_le_add hc2_le hmul_le
  refine ⟨hfals, hwfC,
    by
      dsimp only [C, ldQResToCircuit]; rw [h1, h2, hrun_eq]; dsimp only
      exact hvcOut.trans (hvc2.trans (hvc1.trans hvc0)),
    by dsimp only [C, ldQResToCircuit]; rw [h1, h2, hrun_eq]; dsimp only; exact hlen_bound, ?_⟩
  intro hu x e hxe
  have hsp := hspec_all (fun _ => false) x e (fun v hv => (hxe v hv).symm)
  rw [hrun_eq] at hsp
  have heq_eval := hsp.2.2.2.2.2 hu
  dsimp only [C, ldQResToCircuit]
  rw [h1, h2, hrun_eq]
  dsimp only [evaluate, CBState.evalAt] at heq_eval ⊢
  exact heq_eval.symm

/-! ## Section 2: `IR-calc` (`IRCalcProof`) & Core `p`-Simulations -/

/-- An annotated existential literal `x^τ` in `IR-calc`, where `τ` maps preceding universal
variables to Boolean values. -/
structure IRLit where
  -- Underlying existential variable index.
  var : Nat
  -- Literal sign (`true` = positive, `false` = negative).
  sign : Bool
  -- Canonical partial universal assignment over preceding universal variables.
  annot : List (Nat × Bool)
  deriving DecidableEq, Repr, Inhabited

/-- A clause in `IR-calc`, represented as a list of annotated existential literals. -/
abbrev IRClause := List IRLit

/-- Partial lookup of universal variable `u` in an `IR-calc` annotation `τ`. -/
def irLookup (τ : List (Nat × Bool)) (u : Nat) : Option Bool :=
  (τ.find? (fun p => p.1 == u)).map Prod.snd

/-- Canonicalize a partial universal assignment `τ` for existential variable `x` relative to prefix
`P`: retains `(u, b)` in prefix order strictly for universal variables `u` with `levelOf P u < levelOf P x`. -/
def canonAnnot (P : Prefix) (x : Nat) (τ : List (Nat × Bool)) : List (Nat × Bool) :=
  P.filterMap fun (q, u) =>
    if q == .univ && decide (levelOf P u < levelOf P x) then
      (irLookup τ u).map (u, ·)
    else none

/-- Complete annotation `τ` with fallback `ξ` (`τ ◦ ξ`), canonicalized for existential variable `x`. -/
def irInstAnnot (P : Prefix) (x : Nat) (τ ξ : List (Nat × Bool)) : List (Nat × Bool) :=
  canonAnnot P x (τ ++ ξ)

/-- Apply partial universal instantiation `ξ` to a single `IRLit`. -/
def irInstLit (P : Prefix) (ξ : List (Nat × Bool)) (l : IRLit) : IRLit :=
  ⟨l.var, l.sign, irInstAnnot P l.var l.annot ξ⟩

/-- Apply partial universal instantiation `ξ` across an `IRClause`. -/
def irInstClause (P : Prefix) (ξ : List (Nat × Bool)) (c : IRClause) : IRClause :=
  c.map (irInstLit P ξ)

/-- Extract the minimal partial universal assignment falsifying every universal literal of `c`,
returning `none` iff `c` contains complementary universal literals. -/
def univLitsFalsifying (P : Prefix) : QClause → Option (List (Nat × Bool))
  | [] => some []
  | l :: ls =>
      match univLitsFalsifying P ls with
      | none => none
      | some acc =>
          if isUnivVar P l.var then
            match irLookup acc l.var with
            | some b => if b == !l.sign then some acc else none
            | none => some ((l.var, !l.sign) :: acc)
          else some acc

/-- Lift the existential literals of a raw matrix clause `raw` under universal assignment `ξ`. -/
def irAxiomClause (P : Prefix) (raw : QClause) (ξ : List (Nat × Bool)) : IRClause :=
  (raw.filter fun l => isExistVar P l.var).map fun l =>
    ⟨l.var, l.sign, canonAnnot P l.var ξ⟩

/-- Check extensional literal-set equality of two `IRClause`s. -/
def irClauseEq (c₁ c₂ : IRClause) : Bool :=
  c₁.all (· ∈ c₂) && c₂.all (· ∈ c₁)

/-- Check that every literal `l ∈ c` is existential and carries a canonical annotation. -/
def irClauseWF (P : Prefix) (c : IRClause) : Bool :=
  c.all fun l => isExistVar P l.var && decide (l.annot = canonAnnot P l.var l.annot)

/-- Derivation steps in Beyersdorff–Chew–Janota `IR-calc`. -/
inductive IRStep where
  -- Introduce an axiom clause from `Φ.matrix` annotated by its falsifying universal literals.
  | axiomClause (raw : QClause) (c : IRClause) : IRStep
  -- Instantiate every literal of step `idx` with partial universal assignment `ξ`.
  | inst (idx : Nat) (ξ : List (Nat × Bool)) (c : IRClause) : IRStep
  -- Resolve step `iL` (`⟨v, true, τ⟩`) and step `iR` (`⟨v, false, τ⟩`) on matching `τ`.
  | resolve (v : Nat) (τ : List (Nat × Bool)) (iL iR : Nat) (c : IRClause) : IRStep
  deriving DecidableEq, Repr

/-- Extract the derived `IRClause` of a single `IRStep`. -/
def IRStep.clause : IRStep → IRClause
  | .axiomClause _ c => c
  | .inst _ _ c => c
  | .resolve _ _ _ _ c => c

/-- Validate a single `IRStep` against `Φ` and previously derived `IRClause`s `prev`. -/
def IRStep.isValid (Φ : PCNF) (prev : List IRClause) : IRStep → Bool
  | .axiomClause raw c =>
      decide (raw ∈ Φ.matrix) &&
      irClauseWF Φ.qprefix c &&
      match univLitsFalsifying Φ.qprefix raw with
      | none => false
      | some ξ => irClauseEq c (irAxiomClause Φ.qprefix raw ξ)
  | .inst idx ξ c =>
      irClauseWF Φ.qprefix c &&
      match prev[idx]? with
      | none => false
      | some c₀ => irClauseEq c (irInstClause Φ.qprefix ξ c₀)
  | .resolve v τ iL iR c =>
      isExistVar Φ.qprefix v &&
      decide (τ = canonAnnot Φ.qprefix v τ) &&
      irClauseWF Φ.qprefix c &&
      match prev[iL]?, prev[iR]? with
      | some cL, some cR =>
          decide (⟨v, true, τ⟩ ∈ cL) &&
          decide (⟨v, false, τ⟩ ∈ cR) &&
          irClauseEq c (cL.filter (· != ⟨v, true, τ⟩) ++ cR.filter (· != ⟨v, false, τ⟩))
      | _, _ => false

/-- Sequentially validate a list of `IRStep`s accumulating `prev`. -/
def irStepsValid (Φ : PCNF) : List IRClause → List IRStep → Bool
  | _, [] => true
  | prev, s :: ss => s.isValid Φ prev && irStepsValid Φ (prev ++ [s.clause]) ss

/-- **Beyersdorff–Chew–Janota `IR-calc` Refutation Proof:**
A valid sequence of `IRStep` derivations from `Φ` ending in the empty clause `[]`. -/
structure IRCalcProof (Φ : PCNF) where
  -- Ordered sequence of `IRStep` derivations.
  steps : List IRStep
  -- The derivation is nonempty.
  nonempty : steps ≠ []
  -- Every step is valid relative to `Φ` and all prior derived clauses.
  valid : irStepsValid Φ [] steps = true
  -- The last step derives the empty clause `[]`.
  concludes_empty : (steps.getLast nonempty).clause = []

/-- Proof size (step count) of an `IRCalcProof`. -/
def IRCalcProof.size {Φ : PCNF} (π : IRCalcProof Φ) : Nat :=
  π.steps.length

/-- Every `IRCalcProof` has size at least `1`. -/
theorem IRCalcProof.one_le_size {Φ : PCNF} (π : IRCalcProof Φ) : 1 ≤ π.size :=
  List.length_pos_of_ne_nil π.nonempty

private theorem irLookup_append (τ₁ τ₂ : List (Nat × Bool)) (u : Nat) :
    irLookup (τ₁ ++ τ₂) u =
      match irLookup τ₁ u with
      | some b => some b
      | none => irLookup τ₂ u := by
  induction τ₁ with
  | nil => simp [irLookup]
  | cons p ps ih =>
      rcases p with ⟨v, b⟩
      dsimp only [irLookup, List.cons_append, List.find?]
      by_cases hvu : v = u
      · have hbeq : (v == u) = true := beq_iff_eq.mpr hvu
        simp [hbeq]
      · have hbeq : (v == u) = false := beq_false_of_ne hvu
        simp only [hbeq]
        exact ih

private theorem quantOf_of_mem_prefix {P : Prefix} (hnd : (prefixVars P).Nodup)
    {q : Quant} {u : Nat} (hmem : (q, u) ∈ P) : quantOf P u = some q := by
  induction P with
  | nil => cases hmem
  | cons hd tl ih =>
      obtain ⟨hnin, htl⟩ := List.nodup_cons.mp hnd
      rcases hd with ⟨q0, w0⟩
      rcases List.mem_cons.mp hmem with hhead | htail
      · cases hhead; simp [quantOf]
      · have hne : u ≠ w0 := fun heq => hnin (heq ▸ List.mem_map.mpr ⟨(q, u), htail, rfl⟩)
        simpa [quantOf, hne] using ih htl htail

private theorem irLookup_filterMap_prefix (P : Prefix) (hnd : (prefixVars P).Nodup)
    (p : Quant × Nat → Bool) (f : Quant × Nat → Option Bool) (u : Nat) :
    irLookup (P.filterMap fun qv => if p qv then (f qv).map (qv.2, ·) else none) u =
      match P.find? (fun qv => qv.2 == u) with
      | some qv => if p qv then f qv else none
      | none => none := by
  induction P with
  | nil => simp [irLookup]
  | cons hd rest ih =>
      obtain ⟨hnotin, hrest_nd⟩ := List.nodup_cons.mp hnd
      rcases hd with ⟨q, w⟩
      dsimp only [prefixVars, List.map_cons] at hnotin hrest_nd
      dsimp only [List.filterMap, List.find?]
      by_cases hwu : w = u
      · subst hwu
        simp only [beq_self_eq_true]
        by_cases hp : p (q, w)
        · simp only [hp, ↓reduceIte]
          cases hf : f (q, w) with
          | none =>
              simp only [Option.map_none]
              rw [ih hrest_nd]
              have hfind_none : rest.find? (fun qv => qv.2 == w) = none := by
                rw [List.find?_eq_none]
                intro ⟨q', w'⟩ hmem hbeq
                exact hnotin ((beq_iff_eq.mp hbeq) ▸ List.mem_map.mpr ⟨(q', w'), hmem, rfl⟩)
              rw [hfind_none]
          | some b =>
              simp [Option.map, irLookup]
        · simp only [hp, Bool.false_eq_true, ↓reduceIte]
          rw [ih hrest_nd]
          have hfind_none : rest.find? (fun qv => qv.2 == w) = none := by
            rw [List.find?_eq_none]
            intro ⟨q', w'⟩ hmem hbeq
            exact hnotin ((beq_iff_eq.mp hbeq) ▸ List.mem_map.mpr ⟨(q', w'), hmem, rfl⟩)
          rw [hfind_none]
      · have hne : (w == u) = false := beq_false_of_ne hwu
        simp only [hne]
        by_cases hp : p (q, w)
        · simp only [hp, ↓reduceIte]
          cases hf : f (q, w) with
          | none => exact ih hrest_nd
          | some b =>
              dsimp only [Option.map, irLookup, List.find?] at ih ⊢
              simp only [hne]
              exact ih hrest_nd
        · simp only [hp, Bool.false_eq_true, ↓reduceIte]
          exact ih hrest_nd

private theorem irLookup_canonAnnot {P : Prefix} (hnd : (prefixVars P).Nodup)
    (x : Nat) (τ : List (Nat × Bool)) (u : Nat) :
    irLookup (canonAnnot P x τ) u =
      if isUnivVar P u && decide (levelOf P u < levelOf P x) then
        irLookup τ u
      else none := by
  dsimp only [canonAnnot]
  rw [irLookup_filterMap_prefix P hnd]
  cases hf : P.find? (fun qv => qv.2 == u) with
  | none =>
      have hqu : quantOf P u = none := by
        rw [quantOf_eq_none_iff_not_mem]
        intro hm
        rcases List.mem_map.mp hm with ⟨⟨q', w'⟩, hmem_p, rfl⟩
        have hnone := (List.find?_eq_none.mp hf) (q', w') hmem_p
        simp at hnone
      simp [isUnivVar, hqu]
  | some qv =>
      rcases qv with ⟨q, w⟩
      have hwu : w = u := by
        have hp := (List.find?_eq_some_iff_append.mp hf).1
        exact beq_iff_eq.mp hp
      subst hwu
      have hqu : quantOf P w = some q :=
        quantOf_of_mem_prefix hnd (List.mem_of_find?_eq_some hf)
      cases q with
      | exist => simp [isUnivVar, hqu]
      | univ => simp [isUnivVar, hqu]

private theorem canonAnnot_eq_of_pointwise {P : Prefix} (hnd : (prefixVars P).Nodup)
    {x : Nat} {τ₁ τ₂ : List (Nat × Bool)}
    (hpt : ∀ u, isUnivVar P u = true → levelOf P u < levelOf P x →
      irLookup τ₁ u = irLookup τ₂ u) :
    canonAnnot P x τ₁ = canonAnnot P x τ₂ := by
  dsimp only [canonAnnot]
  suffices hgen : ∀ (P' : Prefix), (∀ q u, (q, u) ∈ P' → (q, u) ∈ P) →
      P'.filterMap (fun (q, u) =>
        if q == .univ && decide (levelOf P u < levelOf P x) then (irLookup τ₁ u).map (u, ·) else none) =
      P'.filterMap (fun (q, u) =>
        if q == .univ && decide (levelOf P u < levelOf P x) then (irLookup τ₂ u).map (u, ·) else none) from
    hgen P fun _ _ h => h
  intro P' hsub
  induction P' with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨q, u⟩
      have hmemP := hsub q u List.mem_cons_self
      have htl := ih fun q' u' hm => hsub q' u' (List.mem_cons_of_mem _ hm)
      dsimp only [List.filterMap]
      by_cases hc : q == .univ && decide (levelOf P u < levelOf P x)
      · have hq' : q = .univ := by
          have h1 := (Bool.and_eq_true_iff.mp hc).1
          cases q <;> first | rfl | cases h1
        have hle := of_decide_eq_true (Bool.and_eq_true_iff.mp hc).2
        subst hq'
        have hu_u : isUnivVar P u = true := by
          simp [isUnivVar, quantOf_of_mem_prefix hnd hmemP]
        have heql := hpt u hu_u hle
        simp only [hc, ↓reduceIte, heql]
        cases irLookup τ₂ u with
        | none => exact htl
        | some b => exact congrArg ((u, b) :: ·) htl
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact htl

private theorem canonAnnot_idem {P : Prefix} (hnd : (prefixVars P).Nodup)
    (x : Nat) (τ : List (Nat × Bool)) :
    canonAnnot P x (canonAnnot P x τ) = canonAnnot P x τ := by
  refine canonAnnot_eq_of_pointwise hnd fun u hu hlt => ?_
  simp only [irLookup_canonAnnot hnd, hu, decide_eq_true hlt, Bool.and_self, ↓reduceIte]

private theorem isNonTaut_cons_inv {hd : QLit} {tl : QClause}
    (hnt : isNonTaut (hd :: tl) = true) :
    isNonTaut tl = true ∧ ⟨hd.var, !hd.sign⟩ ∉ tl := by
  have hnt_tl : isNonTaut tl = true := by
    dsimp only [isNonTaut, isTautology] at hnt ⊢
    cases htl_any : tl.any (fun l => decide ({ var := l.var, sign := !l.sign } ∈ tl)) with
    | false => rfl
    | true =>
        exfalso
        obtain ⟨l, hl, hcmp⟩ := List.any_eq_true.mp htl_any
        have hmem_l : (⟨l.var, !l.sign⟩ : QLit) ∈ hd :: tl :=
          List.mem_cons_of_mem _ (of_decide_eq_true hcmp)
        have hbad : (hd :: tl).any (fun a => decide ({ var := a.var, sign := !a.sign } ∈ hd :: tl)) = true :=
          List.any_eq_true.mpr ⟨l, List.mem_cons_of_mem _ hl, decide_eq_true hmem_l⟩
        rw [hbad] at hnt
        cases hnt
  refine ⟨hnt_tl, fun hmem => ?_⟩
  exact nonTaut_no_complementary hnt List.mem_cons_self (List.mem_cons_of_mem _ hmem)

private theorem univLitsFalsifying_none_iff {P : Prefix} {raw : QClause} :
    (∀ ξ, univLitsFalsifying P raw = some ξ →
      ∀ u b, irLookup ξ u = some b ↔ isUnivVar P u = true ∧ ⟨u, !b⟩ ∈ raw) ∧
    (∀ τ, univLitsFalsified P raw τ = true →
      ∃ ξ, univLitsFalsifying P raw = some ξ ∧
        ∀ u b, irLookup ξ u = some b → lookupUAssign τ u = b) ∧
    (isNonTaut raw = true → (univLitsFalsifying P raw).isSome = true) := by
  induction raw with
  | nil =>
      refine ⟨?_, ?_, ?_⟩
      · intro ξ hξ u b
        simp only [univLitsFalsifying, Option.some.injEq] at hξ
        subst hξ
        simp [irLookup]
      · intro τ _
        exact ⟨[], rfl, fun u b h => by simp [irLookup] at h⟩
      · intro _; rfl
  | cons hd tl ih =>
      obtain ⟨ih1, ih2, ih3⟩ := ih
      rcases hd with ⟨hv, hs⟩
      refine ⟨?_, ?_, ?_⟩
      · intro ξ hξ u b
        dsimp only [univLitsFalsifying] at hξ
        cases htl : univLitsFalsifying P tl with
        | none => rw [htl] at hξ; cases hξ
        | some acc =>
            rw [htl] at hξ
            have ih1' := ih1 acc htl
            by_cases hvu : isUnivVar P hv = true
            · simp only [hvu, ↓reduceIte] at hξ
              cases hlkp : irLookup acc hv with
              | some b0 =>
                  rw [hlkp] at hξ
                  by_cases hbeq : b0 == !hs
                  · simp only [hbeq, ↓reduceIte, Option.some.injEq] at hξ
                    subst hξ
                    rw [ih1' u b]
                    constructor
                    · rintro ⟨hu, hm⟩; exact ⟨hu, List.mem_cons_of_mem _ hm⟩
                    · rintro ⟨hu, hm⟩
                      rcases List.mem_cons.mp hm with hhead | htail
                      · injection hhead with h1 h2
                        subst h1
                        have hb0 : b0 = b := by cases b0 <;> cases b <;> cases hs <;> simp_all
                        rw [← hb0]
                        exact (ih1' u b0).mp hlkp
                      · exact ⟨hu, htail⟩
                  · simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hξ; cases hξ
              | none =>
                  rw [hlkp] at hξ
                  injection hξ with hξ_eq
                  subst hξ_eq
                  dsimp only [irLookup, List.find?]
                  by_cases heq : hv = u
                  · subst heq
                    simp only [beq_self_eq_true, Option.map_some, Option.some.injEq]
                    constructor
                    · intro hb
                      subst hb
                      rw [Bool.not_not]
                      exact ⟨hvu, List.mem_cons_self⟩
                    · rintro ⟨_, hm⟩
                      rcases List.mem_cons.mp hm with hhead | htail
                      · injection hhead with _ h2
                        cases b <;> cases hs <;> simp_all
                      · exfalso
                        have hsome := (ih1' hv b).mpr ⟨hvu, htail⟩
                        rw [hlkp] at hsome; cases hsome
                  · have hne : (hv == u) = false := beq_false_of_ne heq
                    simp only [hne]
                    change irLookup acc u = some b ↔ _
                    rw [ih1' u b]
                    constructor
                    · rintro ⟨hu, hm⟩; exact ⟨hu, List.mem_cons_of_mem _ hm⟩
                    · rintro ⟨hu, hm⟩
                      rcases List.mem_cons.mp hm with hhead | htail
                      · injection hhead with h1 _
                        exact absurd h1.symm heq
                      · exact ⟨hu, htail⟩
            · have hvf : isUnivVar P hv = false := Bool.eq_false_iff.mpr hvu
              simp only [hvf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hξ
              subst hξ
              rw [ih1' u b]
              constructor
              · rintro ⟨hu, hm⟩; exact ⟨hu, List.mem_cons_of_mem _ hm⟩
              · rintro ⟨hu, hm⟩
                rcases List.mem_cons.mp hm with hhead | htail
                · injection hhead with h1 _
                  subst h1; rw [hu] at hvf; cases hvf
                · exact ⟨hu, htail⟩
      · intro τ huf
        simp only [univLitsFalsified, List.all_cons, Bool.and_eq_true] at huf
        obtain ⟨ξ, hξ, hsub⟩ := ih2 τ huf.2
        dsimp only [univLitsFalsifying]
        rw [hξ]
        by_cases hvu : isUnivVar P hv = true
        · have hqu : quantOf P hv = some .univ := by
            simp only [isUnivVar, beq_iff_eq] at hvu
            cases hq : quantOf P hv with
            | none => rw [hq] at hvu; cases hvu
            | some q => cases q <;> simp_all
          have hhd := huf.1
          simp only [hqu, beq_self_eq_true, ↓reduceIte] at hhd
          have hτ_hv : lookupUAssign τ hv = !hs := by
            cases hl : lookupUAssign τ hv <;> cases hs <;>
              simp [hl] at hhd <;> rfl
          simp only [hvu, ↓reduceIte]
          cases hlkp : irLookup ξ hv with
          | some b0 =>
              have hτ0 := hsub hv b0 hlkp
              rw [hτ_hv] at hτ0
              have hbeq : (b0 == !hs) = true := beq_iff_eq.mpr hτ0.symm
              simp only [hbeq, ↓reduceIte]
              exact ⟨ξ, rfl, hsub⟩
          | none =>
              refine ⟨(hv, !hs) :: ξ, rfl, fun u b hu => ?_⟩
              dsimp only [irLookup, List.find?] at hu
              by_cases heq : hv = u
              · subst heq
                simp only [beq_self_eq_true, Option.map_some, Option.some.injEq] at hu
                rw [← hu]; exact hτ_hv
              · have hne : (hv == u) = false := beq_false_of_ne heq
                simp only [hne] at hu
                exact hsub u b hu
        · have hvf : isUnivVar P hv = false := Bool.eq_false_iff.mpr hvu
          simp only [hvf, Bool.false_eq_true, ↓reduceIte]
          exact ⟨ξ, rfl, hsub⟩
      · intro hnt
        obtain ⟨hnt_tl, hnot_comp⟩ := isNonTaut_cons_inv hnt
        obtain ⟨ξ, hξ⟩ := Option.isSome_iff_exists.mp (ih3 hnt_tl)
        have hξ_spec := ih1 ξ hξ
        dsimp only [univLitsFalsifying]
        rw [hξ]
        by_cases hvu : isUnivVar P hv = true
        · simp only [hvu, ↓reduceIte]
          cases hlkp : irLookup ξ hv with
          | none => rfl
          | some b0 =>
              have hmem := (hξ_spec hv b0).mp hlkp |>.2
              cases hbeq : (b0 == !hs)
              · exfalso
                have hb0_eq : b0 = hs := by cases b0 <;> cases hs <;> first | rfl | cases hbeq
                have hmem' : (⟨hv, !hs⟩ : QLit) ∈ tl := by
                  cases hs <;> cases b0 <;> simp_all
                exact hnot_comp hmem'
              · simp [hbeq]
        · simp [hvu]

private theorem irStepsValid_append {Φ : PCNF} {prev : List IRClause}
    {s₁ s₂ : List IRStep}
    (h1 : irStepsValid Φ prev s₁ = true)
    (h2 : irStepsValid Φ (prev ++ s₁.map IRStep.clause) s₂ = true) :
    irStepsValid Φ prev (s₁ ++ s₂) = true := by
  induction s₁ generalizing prev with
  | nil => simpa using h2
  | cons s ss ih =>
      dsimp only [List.cons_append, irStepsValid] at h1 ⊢
      obtain ⟨hs, hss⟩ := Bool.and_eq_true_iff.mp h1
      refine Bool.and_eq_true_iff.mpr ⟨hs, ih hss ?_⟩
      simpa [List.append_assoc] using h2

private theorem irStepsValid_indexed {Φ : PCNF} {steps : List IRStep}
    (hv : irStepsValid Φ [] steps = true) :
    ∀ (k : Nat) (hk : k < steps.length),
      (steps[k]'hk).isValid Φ ((steps.take k).map IRStep.clause) = true := by
  suffices h : ∀ (prev : List IRClause) (ss : List IRStep),
      irStepsValid Φ prev ss = true →
      ∀ (k : Nat) (hk : k < ss.length),
        (ss[k]'hk).isValid Φ (prev ++ (ss.take k).map IRStep.clause) = true by
    intro k hk
    simpa using h [] steps hv k hk
  intro prev ss
  induction ss generalizing prev with
  | nil => intro _ k hk; cases hk
  | cons s rest ih =>
      intro hval k hk
      obtain ⟨hs, hrest⟩ := Bool.and_eq_true_iff.mp hval
      cases k with
      | zero => simpa using hs
      | succ k' =>
          have h1 := ih (prev ++ [s.clause]) hrest k' (Nat.lt_of_succ_lt_succ hk)
          simpa [List.append_assoc] using h1

private theorem canonAnnot_total_eq_annotOf (P : Prefix) (hnd : (prefixVars P).Nodup)
    (x : Nat) (uMap : List (Nat × Bool)) :
    canonAnnot P x (P.filterMap fun (q, u) =>
      if q == .univ then some (u, lookupUAssign uMap u) else none) =
    (annotOf P x uMap).annot := by
  dsimp only [canonAnnot, annotOf, precUnivVars]
  suffices hgen : ∀ (P' : Prefix), (∀ q u, (q, u) ∈ P' → quantOf P u = some q) →
      P'.filterMap (fun (q, u) =>
        if q == .univ && decide (levelOf P u < levelOf P x) then
          (irLookup (P.filterMap fun (q', u') =>
            if q' == .univ then some (u', lookupUAssign uMap u') else none) u).map (u, ·)
        else none) =
      ((P'.filter fun p => (p.1 == .univ) && decide (levelOf P p.2 < levelOf P x)).map Prod.snd).map
        fun u => (u, lookupUAssign uMap u) from
    hgen P fun q u hmem => quantOf_of_mem_prefix hnd hmem
  intro P' hsub
  induction P' with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨q, u⟩
      have hqu := hsub q u List.mem_cons_self
      have htl := ih fun q' u' hm => hsub q' u' (List.mem_cons_of_mem _ hm)
      dsimp only [List.filterMap, List.filter, List.map]
      by_cases hc : q == .univ && decide (levelOf P u < levelOf P x)
      · have hq' : q = .univ := by
          have h1 := (Bool.and_eq_true_iff.mp hc).1
          cases q <;> first | rfl | cases h1
        subst hq'
        have hlkp : irLookup (P.filterMap fun (q', u') =>
            if q' == .univ then some (u', lookupUAssign uMap u') else none) u =
            some (lookupUAssign uMap u) := by
          have hconv : (fun qv : Quant × Nat =>
              if qv.1 == .univ then (some (lookupUAssign uMap qv.2)).map (qv.2, ·) else none) =
              (fun (q', u') => if q' == .univ then some (u', lookupUAssign uMap u') else none) := by
            funext ⟨q', u'⟩; cases q' <;> rfl
          rw [← hconv, irLookup_filterMap_prefix P hnd]
          have hex : ∃ p ∈ P, (p.2 == u) = true := by
            rcases List.mem_map.mp (mem_vars_of_quantOf_eq_some hqu) with ⟨p, hp, rfl⟩
            exact ⟨p, hp, beq_self_eq_true _⟩
          obtain ⟨⟨q', w'⟩, hfind_eq⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
          have hwu : ((q', w').2 == u) = true :=
            List.find?_some (p := fun (x : Quant × Nat) => x.2 == u) hfind_eq
          have hw' : w' = u := beq_iff_eq.mp hwu
          subst hw'
          have hq'' := quantOf_of_mem_prefix hnd (List.mem_of_find?_eq_some hfind_eq)
          rw [hqu] at hq''
          injection hq'' with hq_eq
          subst hq_eq
          rw [hfind_eq]
          rfl
        simp only [hc, ↓reduceIte, hlkp, Option.map_some]
        exact congrArg ((u, lookupUAssign uMap u) :: ·) htl
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact htl

private theorem irClauseEq_refl (c : IRClause) : irClauseEq c c = true := by
  dsimp only [irClauseEq]
  rw [Bool.and_self, List.all_eq_true]
  intro l hl; exact decide_eq_true hl

private theorem irClauseWF_filter {P : Prefix} {c : IRClause} (hwf : irClauseWF P c = true)
    (p : IRLit → Bool) : irClauseWF P (c.filter p) = true := by
  rw [irClauseWF, List.all_eq_true]
  intro l hl
  exact (List.all_eq_true.mp hwf) l (List.mem_filter.mp hl).1

private theorem irClauseWF_append {P : Prefix} {c₁ c₂ : IRClause}
    (h1 : irClauseWF P c₁ = true) (h2 : irClauseWF P c₂ = true) :
    irClauseWF P (c₁ ++ c₂) = true := by
  rw [irClauseWF, List.all_eq_true]
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · exact (List.all_eq_true.mp h1) l h
  · exact (List.all_eq_true.mp h2) l h

private theorem irClauseWF_inst {P : Prefix} (hnd : (prefixVars P).Nodup)
    {c : IRClause} (hwf : irClauseWF P c = true) (ξ : List (Nat × Bool)) :
    irClauseWF P (irInstClause P ξ c) = true := by
  rw [irClauseWF, List.all_eq_true]
  intro l hl
  rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
  have hwf₀ := (List.all_eq_true.mp hwf) l₀ hl₀
  obtain ⟨hex, _⟩ := Bool.and_eq_true_iff.mp hwf₀
  dsimp only [irInstLit, irInstAnnot]
  exact Bool.and_eq_true_iff.mpr ⟨hex, decide_eq_true (canonAnnot_idem hnd l₀.var (l₀.annot ++ ξ)).symm⟩

private theorem irClauseWF_axiom {P : Prefix} (hnd : (prefixVars P).Nodup)
    (raw : QClause) (ξ : List (Nat × Bool)) :
    irClauseWF P (irAxiomClause P raw ξ) = true := by
  rw [irClauseWF, List.all_eq_true]
  intro l hl
  rcases List.mem_map.mp hl with ⟨ql, hql, rfl⟩
  have hex := (List.mem_filter.mp hql).2
  exact Bool.and_eq_true_iff.mpr ⟨hex, decide_eq_true (canonAnnot_idem hnd ql.var ξ).symm⟩

private def expandIRLitOf (P : Prefix) (annVars : List AnnVar)
    (lt : PigeonholeTreeResolution.Lit annVars.length) : IRLit :=
  let av := annVars[lt.1.val]
  ⟨av.var, lt.2, canonAnnot P av.var av.annot⟩

private def allUnivFalse (P : Prefix) : List (Nat × Bool) :=
  P.filterMap fun (q, u) => if q == .univ then some (u, false) else none

private theorem irLookup_allUnivFalse (P : Prefix) (hnd : (prefixVars P).Nodup)
    (u : Nat) (hu : isUnivVar P u = true) :
    irLookup (allUnivFalse P) u = some false := by
  dsimp only [allUnivFalse]
  have hconv : (fun qv : Quant × Nat => if qv.1 == .univ then some (qv.2, false) else none) =
      (fun qv : Quant × Nat => if qv.1 == .univ then (some false).map (qv.2, ·) else none) := by
    funext ⟨q, w⟩; cases q <;> rfl
  rw [hconv, irLookup_filterMap_prefix P hnd]
  have hqu : ∃ q, quantOf P u = some q ∧ q = .univ := by
    simp only [isUnivVar] at hu
    cases hq : quantOf P u with
    | none => rw [hq] at hu; cases hu
    | some q => cases q <;> simp_all
  obtain ⟨q, hqu_eq, rfl⟩ := hqu
  have hex : ∃ p ∈ P, (p.2 == u) = true := by
    rcases List.mem_map.mp (mem_vars_of_quantOf_eq_some hqu_eq) with ⟨p, hp, rfl⟩
    exact ⟨p, hp, beq_self_eq_true _⟩
  obtain ⟨⟨q', w'⟩, hfind_eq⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  have hwu : ((q', w').2 == u) = true :=
    List.find?_some (p := fun (x : Quant × Nat) => x.2 == u) hfind_eq
  have hw' : w' = u := beq_iff_eq.mp hwu
  subst hw'
  have hq'' := quantOf_of_mem_prefix hnd (List.mem_of_find?_eq_some hfind_eq)
  rw [hqu_eq] at hq''
  injection hq'' with hq_u
  subst hq_u
  rw [hfind_eq]
  rfl

private theorem expandExistLits_to_ir {P : Prefix} (hnd : (prefixVars P).Nodup)
    (annVars : List AnnVar) (raw : QClause) (ξ τ : List (Nat × Bool))
    (hξ_sub : ∀ u b, irLookup ξ u = some b → lookupUAssign τ u = b)
    (ec : PigeonholeTreeResolution.Clause annVars.length)
    (hexp : expandExistLits P annVars raw τ = some ec) :
    ∀ l ∈ irInstClause P (τ ++ allUnivFalse P) (irAxiomClause P raw ξ),
      ∃ lt ∈ ec, isExistVar P (annVars[lt.1.val]).var = true ∧
        l = expandIRLitOf P annVars lt := by
  induction raw generalizing ec with
  | nil =>
      intro l hl
      simp [irInstClause, irAxiomClause] at hl
  | cons hd tl ih =>
      rcases hd with ⟨hv, hs⟩
      dsimp only [expandExistLits] at hexp
      by_cases hqe : quantOf P hv == some .exist
      · simp only [hqe, ↓reduceIte] at hexp
        cases hidx : indexOfAnnVar? annVars (annotOf P hv τ) with
        | none => rw [hidx] at hexp; cases hexp
        | some idx =>
            cases hrest : expandExistLits P annVars tl τ with
            | none => rw [hidx, hrest] at hexp; cases hexp
            | some ecRest =>
                rw [hidx, hrest] at hexp
                injection hexp with hec
                subst hec
                have hev_hv : isExistVar P hv = true := hqe
                intro l hl
                dsimp only [irInstClause, irAxiomClause] at hl
                simp only [List.filter_cons, hev_hv, ↓reduceIte, List.map_cons] at hl
                rcases List.mem_cons.mp hl with rfl | hl_tl
                · have hav_eq : annVars[idx.val] = annotOf P hv τ := indexOfAnnVar?_getElem hidx
                  refine ⟨⟨idx, hs⟩, List.mem_cons_self, by rw [hav_eq]; exact hev_hv, ?_⟩
                  dsimp only [expandIRLitOf, irInstLit, irInstAnnot]
                  rw [hav_eq]
                  have heq_annot : canonAnnot P hv (canonAnnot P hv ξ ++ (τ ++ allUnivFalse P)) =
                      canonAnnot P hv (annotOf P hv τ).annot := by
                    rw [← canonAnnot_total_eq_annotOf P hnd hv τ, canonAnnot_idem hnd]
                    refine canonAnnot_eq_of_pointwise hnd fun u hu hlt => ?_
                    simp only [irLookup_append, irLookup_canonAnnot hnd, hu, decide_eq_true hlt,
                      Bool.and_self, ↓reduceIte]
                    cases hlu : irLookup ξ u with
                    | some b =>
                        dsimp only
                        rw [← hξ_sub u b hlu]
                        have hconv : (fun qv : Quant × Nat =>
                            if qv.1 == .univ then some (qv.2, lookupUAssign τ qv.2) else none) =
                            (fun qv : Quant × Nat =>
                              if qv.1 == .univ then (some (lookupUAssign τ qv.2)).map (qv.2, ·) else none) := by
                          funext ⟨q, w⟩; cases q <;> rfl
                        rw [hconv, irLookup_filterMap_prefix P hnd]
                        have hex : ∃ p ∈ P, (p.2 == u) = true := by
                          simp only [isUnivVar] at hu
                          cases hq : quantOf P u with
                          | none => rw [hq] at hu; cases hu
                          | some q =>
                              rcases List.mem_map.mp (mem_vars_of_quantOf_eq_some hq) with ⟨p, hp, rfl⟩
                              exact ⟨p, hp, beq_self_eq_true _⟩
                        obtain ⟨⟨q', w'⟩, hf⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
                        have hwu : ((q', w').2 == u) = true :=
                          List.find?_some (p := fun (x : Quant × Nat) => x.2 == u) hf
                        have hw' : w' = u := beq_iff_eq.mp hwu
                        subst hw'
                        have hq'' := quantOf_of_mem_prefix hnd (List.mem_of_find?_eq_some hf)
                        have hqu : quantOf P w' = some .univ := by
                          simp only [isUnivVar] at hu
                          cases hq : quantOf P w' with
                          | none => rw [hq] at hu; cases hu
                          | some q => cases q <;> simp_all
                        rw [hqu] at hq''
                        injection hq'' with hq_u
                        subst hq_u
                        rw [hf]
                        rfl
                    | none =>
                        dsimp only
                        have hconv : (fun qv : Quant × Nat =>
                            if qv.1 == .univ then some (qv.2, lookupUAssign τ qv.2) else none) =
                            (fun qv : Quant × Nat =>
                              if qv.1 == .univ then (some (lookupUAssign τ qv.2)).map (qv.2, ·) else none) := by
                          funext ⟨q, w⟩; cases q <;> rfl
                        rw [hconv, irLookup_filterMap_prefix P hnd]
                        have hex : ∃ p ∈ P, (p.2 == u) = true := by
                          simp only [isUnivVar] at hu
                          cases hq : quantOf P u with
                          | none => rw [hq] at hu; cases hu
                          | some q =>
                              rcases List.mem_map.mp (mem_vars_of_quantOf_eq_some hq) with ⟨p, hp, rfl⟩
                              exact ⟨p, hp, beq_self_eq_true _⟩
                        obtain ⟨⟨q', w'⟩, hf⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
                        have hwu : ((q', w').2 == u) = true :=
                          List.find?_some (p := fun (x : Quant × Nat) => x.2 == u) hf
                        have hw' : w' = u := beq_iff_eq.mp hwu
                        subst hw'
                        have hq'' := quantOf_of_mem_prefix hnd (List.mem_of_find?_eq_some hf)
                        have hqu : quantOf P w' = some .univ := by
                          simp only [isUnivVar] at hu
                          cases hq : quantOf P w' with
                          | none => rw [hq] at hu; cases hu
                          | some q => cases q <;> simp_all
                        rw [hqu] at hq''
                        injection hq'' with hq_u
                        subst hq_u
                        rw [hf]
                        dsimp only [lookupUAssign]
                        cases hfτ : irLookup τ w' with
                        | some b =>
                            have hf' : τ.find? (fun p => p.1 == w') = some (w', b) := by
                              dsimp only [irLookup] at hfτ
                              cases hft : τ.find? (fun p => p.1 == w') with
                              | none => rw [hft] at hfτ; cases hfτ
                              | some p =>
                                  have hwu : ((p : Nat × Bool).1 == w') = true :=
                                    List.find?_some (p := fun (q : Nat × Bool) => q.1 == w') hft
                                  have hp1 : p.1 = w' := beq_iff_eq.mp hwu
                                  rw [hft] at hfτ
                                  injection hfτ with hb
                                  rcases p with ⟨p1, p2⟩
                                  dsimp at hp1 hb; subst hp1 hb; rfl
                            simp [hf']
                        | none =>
                            have htn : τ.find? (fun p => p.1 == w') = none := by
                              dsimp only [irLookup] at hfτ
                              cases hft : τ.find? (fun p => p.1 == w') with
                              | none => rfl
                              | some p => rw [hft] at hfτ; cases hfτ
                            simp [htn, irLookup_allUnivFalse P hnd w' hu]
                  have hvar : (annotOf P hv τ).var = hv := rfl
                  rw [hvar]
                  exact congrArg (fun a => (⟨hv, hs, a⟩ : IRLit)) heq_annot
                · obtain ⟨lt, hlt_ec, hlt_ex, hlt_eq⟩ := ih ecRest hrest l hl_tl
                  refine ⟨lt, List.mem_cons_of_mem _ hlt_ec, hlt_ex, hlt_eq⟩
      · have hne : (quantOf P hv == some .exist) = false := Bool.eq_false_iff.mpr hqe
        have hev_f : isExistVar P hv = false := hne
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hexp
        intro l hl
        simp only [irInstClause, irAxiomClause, List.filter_cons, hev_f, Bool.false_eq_true,
          ↓reduceIte] at hl
        exact ih ec hexp l hl

private def translateForallExpAcc {Φ : PCNF} (π : ForallExpResProof Φ) :
    List (DAGResStep π.annVars.length) → (List IRStep × List Nat) → (List IRStep × List Nat)
  | [], acc => acc
  | s :: ss, (irSteps, stepMap) =>
      match s with
      | .axiomClause c =>
          let instOpt := π.instantiations.find? fun p =>
            match expandAxiom Φ π.annVars p with
            | some c' => decide (c' = c)
            | none => false
          let (raw, τ) := instOpt.getD ([], [])
          let ξ₀ := (univLitsFalsifying Φ.qprefix raw).getD []
          let cAx := irAxiomClause Φ.qprefix raw ξ₀
          let τFull := τ ++ allUnivFalse Φ.qprefix
          let cInst := irInstClause Φ.qprefix τFull cAx
          let sAx := IRStep.axiomClause raw cAx
          let sInst := IRStep.inst irSteps.length τFull cInst
          translateForallExpAcc π ss (irSteps ++ [sAx, sInst], stepMap ++ [irSteps.length + 1])
      | .weaken idx _ =>
          let m := stepMap[idx]?.getD 0
          translateForallExpAcc π ss (irSteps, stepMap ++ [m])
      | .resolve v iL iR _ =>
          let mL := stepMap[iL]?.getD 0
          let mR := stepMap[iR]?.getD 0
          let dL := (irSteps[mL]?.map IRStep.clause).getD []
          let dR := (irSteps[mR]?.map IRStep.clause).getD []
          let av := π.annVars[v.val]
          let τ := canonAnnot Φ.qprefix av.var av.annot
          let pPos : IRLit := ⟨av.var, true, τ⟩
          let pNeg : IRLit := ⟨av.var, false, τ⟩
          if (dL.any (· == pPos)) then
            if (dR.any (· == pNeg)) then
              let dRes := dL.filter (· != pPos) ++ dR.filter (· != pNeg)
              let sRes := IRStep.resolve av.var τ mL mR dRes
              translateForallExpAcc π ss (irSteps ++ [sRes], stepMap ++ [irSteps.length])
            else
              translateForallExpAcc π ss (irSteps, stepMap ++ [mR])
          else
            translateForallExpAcc π ss (irSteps, stepMap ++ [mL])

/-- **Polynomial `p`-Simulation (`∀Exp+Res ≤_p IR-calc`):**
Every general DAG `ForallExpResProof Φ` translates constructively into an `IRCalcProof Φ` of
size `≤ 2 * π.size + 1` via axiom instantiation followed by mirroring resolution steps. -/
theorem irCalc_p_simulates_forallExpRes {Φ : PCNF} (π : ForallExpResProof Φ) :
    ∃ π' : IRCalcProof Φ, π'.size ≤ 2 * π.size + 1 := by
  let cnf := expandedCNF Φ π.annVars π.instantiations
  have hsteps_gen : ∀ (ss : List (DAGResStep π.annVars.length))
      (prevDAG : List (PigeonholeTreeResolution.Clause π.annVars.length))
      (ir0 : List IRStep) (map0 : List Nat),
      dagStepsValid cnf prevDAG ss = true →
      irStepsValid Φ [] ir0 = true →
      map0.length = prevDAG.length →
      (∀ (j : Nat) (hj : j < prevDAG.length),
        ∃ m < ir0.length, map0[j]? = some m ∧
        let d := (ir0[m]?).map IRStep.clause |>.getD []
        irClauseWF Φ.qprefix d = true ∧
        ∀ l ∈ d, ∃ lt ∈ prevDAG[j]'hj,
          isExistVar Φ.qprefix (π.annVars[lt.1.val]).var = true ∧
          l = expandIRLitOf Φ.qprefix π.annVars lt) →
      let (ir1, map1) := translateForallExpAcc π ss (ir0, map0)
      irStepsValid Φ [] ir1 = true ∧
      ir1.length ≤ ir0.length + 2 * ss.length ∧
      map1.length = prevDAG.length + ss.length ∧
      (∀ (j : Nat) (hj : j < prevDAG.length + ss.length),
        ∃ m < ir1.length, map1[j]? = some m ∧
        let d := (ir1[m]?).map IRStep.clause |>.getD []
        irClauseWF Φ.qprefix d = true ∧
        let dagCls := prevDAG ++ ss.map DAGResStep.clause
        ∀ l ∈ d, ∃ lt ∈ dagCls[j]'(by simp [dagCls, hj]),
          isExistVar Φ.qprefix (π.annVars[lt.1.val]).var = true ∧
          l = expandIRLitOf Φ.qprefix π.annVars lt) := by
    intro ss
    induction ss with
    | nil =>
        intro prevDAG ir0 map0 _ hir0 hlen0 hinv0
        refine ⟨hir0, by simp, by simp [hlen0], fun j hj => ?_⟩
        obtain ⟨m, hm, hm_eq, hwf, hsub⟩ := hinv0 j (by simpa using hj)
        exact ⟨m, hm, hm_eq, hwf, fun l hl => by simpa using hsub l hl⟩
    | cons s rest ih =>
        intro prevDAG ir0 map0 hdag hir0 hlen0 hinv0
        simp only [dagStepsValid, Bool.and_eq_true] at hdag
        obtain ⟨hs_val, hrest_val⟩ := hdag
        cases s with
        | axiomClause c =>
            dsimp only [DAGResStep.isValid, decide_eq_true_eq] at hs_val
            obtain ⟨inst, hinst_mem, hexp_eq⟩ := List.mem_filterMap.mp (of_decide_eq_true hs_val)
            have hex_find : ∃ p ∈ π.instantiations,
                (match expandAxiom Φ π.annVars p with
                  | some c' => decide (c' = c)
                  | none => false) = true :=
              ⟨inst, hinst_mem, by rw [hexp_eq]; exact decide_eq_true rfl⟩
            obtain ⟨p, hp_eq⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex_find)
            have hp_pred := List.find?_some hp_eq
            rcases p with ⟨raw, τ⟩
            have hexp_p : expandAxiom Φ π.annVars (raw, τ) = some c := by
              cases h : expandAxiom Φ π.annVars (raw, τ) with
              | none => rw [h] at hp_pred; cases hp_pred
              | some c' =>
                  rw [h] at hp_pred
                  rw [of_decide_eq_true hp_pred]
            dsimp only [expandAxiom] at hexp_p
            cases hcond : (decide (raw ∈ Φ.matrix) && univLitsFalsified Φ.qprefix raw τ) with
            | false => simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hexp_p; cases hexp_p
            | true =>
                simp only [hcond, ↓reduceIte] at hexp_p
                obtain ⟨hraw_mem, huf⟩ := Bool.and_eq_true_iff.mp hcond
                obtain ⟨ξ₀, hξ₀, hξ₀_sub⟩ := univLitsFalsifying_none_iff.2.1 τ huf
                dsimp only [translateForallExpAcc]
                rw [hp_eq]
                dsimp only [Option.getD]
                rw [hξ₀]
                dsimp only [Option.getD]
                let cAx := irAxiomClause Φ.qprefix raw ξ₀
                let τFull := τ ++ allUnivFalse Φ.qprefix
                let cInst := irInstClause Φ.qprefix τFull cAx
                let sAx := IRStep.axiomClause raw cAx
                let sInst := IRStep.inst ir0.length τFull cInst
                have hwf_ax : irClauseWF Φ.qprefix cAx = true := irClauseWF_axiom Φ.wf_prefix raw ξ₀
                have hwf_inst : irClauseWF Φ.qprefix cInst = true :=
                  irClauseWF_inst Φ.wf_prefix hwf_ax τFull
                have hsAx_val : sAx.isValid Φ (ir0.map IRStep.clause) = true := by
                  simp [sAx, cAx, IRStep.isValid, hraw_mem, hwf_ax, hξ₀, irClauseEq_refl]
                have hsInst_val : sInst.isValid Φ (ir0.map IRStep.clause ++ [sAx.clause]) = true := by
                  have hidx : getElem? (ir0.map IRStep.clause ++ [sAx.clause]) ir0.length = some cAx := by
                    rw [List.getElem?_append_right (by simp), List.length_map, Nat.sub_self]
                    rfl
                  simp [sInst, IRStep.isValid, IRStep.clause, hwf_inst, sAx, cAx, irClauseEq_refl, cInst]
                have hir0' : irStepsValid Φ [] (ir0 ++ [sAx, sInst]) = true := by
                  refine irStepsValid_append hir0 ?_
                  simp only [List.nil_append, irStepsValid, hsAx_val, hsInst_val, Bool.and_true]
                have hlen0' : (map0 ++ [ir0.length + 1]).length = (prevDAG ++ [c]).length := by
                  simp [hlen0]
                have hinv0' : ∀ (j : Nat) (hj : j < (prevDAG ++ [c]).length),
                    ∃ m < (ir0 ++ [sAx, sInst]).length,
                      getElem? (map0 ++ [ir0.length + 1]) j = some m ∧
                    let d := (getElem? (ir0 ++ [sAx, sInst]) m).map IRStep.clause |>.getD []
                    irClauseWF Φ.qprefix d = true ∧
                    ∀ l ∈ d, ∃ lt ∈ getElem (prevDAG ++ [c]) j hj,
                      isExistVar Φ.qprefix (π.annVars[lt.1.val]).var = true ∧
                      l = expandIRLitOf Φ.qprefix π.annVars lt := by
                  intro j hj
                  by_cases hj_lt : j < prevDAG.length
                  · obtain ⟨m, hm, hm_eq, hwf, hsub⟩ := hinv0 j hj_lt
                    have hm' : m < (ir0 ++ [sAx, sInst]).length := by simp; omega
                    have hm_map : getElem? (map0 ++ [ir0.length + 1]) j = some m := by
                      rw [List.getElem?_append_left (hlen0 ▸ hj_lt)]; exact hm_eq
                    have hd_eq : ((getElem? (ir0 ++ [sAx, sInst]) m).map IRStep.clause).getD [] =
                        ((ir0[m]?).map IRStep.clause).getD [] := by
                      rw [List.getElem?_append_left hm]
                    have hprev_eq : getElem (prevDAG ++ [c]) j hj = prevDAG[j]'hj_lt :=
                      List.getElem_append_left hj_lt
                    exact ⟨m, hm', hm_map, hd_eq ▸ hwf, fun l hl => by
                      rw [hprev_eq]; exact hsub l (hd_eq ▸ hl)⟩
                  · have hj_eq : j = prevDAG.length := by simp at hj; omega
                    subst hj_eq
                    have hm_map : getElem? (map0 ++ [ir0.length + 1]) prevDAG.length = some (ir0.length + 1) := by
                      rw [List.getElem?_append_right (by simp [hlen0]), hlen0, Nat.sub_self]; rfl
                    have hd_eq : ((getElem? (ir0 ++ [sAx, sInst]) (ir0.length + 1)).map IRStep.clause).getD [] =
                        cInst := by
                      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; rfl
                    have hprev_eq : getElem (prevDAG ++ [c]) prevDAG.length hj = c := by simp
                    refine ⟨ir0.length + 1, by simp, hm_map, hd_eq ▸ hwf_inst, fun l hl => ?_⟩
                    rw [hprev_eq]
                    have hl' : l ∈ irInstClause Φ.qprefix (τ ++ allUnivFalse Φ.qprefix)
                        (irAxiomClause Φ.qprefix raw ξ₀) := by
                      change l ∈ cInst
                      rw [← hd_eq]; exact hl
                    exact expandExistLits_to_ir Φ.wf_prefix π.annVars raw ξ₀ τ hξ₀_sub c hexp_p l hl'
                have hrec := ih (prevDAG ++ [c]) (ir0 ++ [sAx, sInst]) (map0 ++ [ir0.length + 1])
                  (by simpa [DAGResStep.clause] using hrest_val) hir0' hlen0' hinv0'
                rcases htr : translateForallExpAcc π rest (ir0 ++ [sAx, sInst], map0 ++ [ir0.length + 1]) with
                  ⟨ir1, map1⟩
                rw [htr] at hrec
                obtain ⟨hir1, hle1, hmap1, hinv1⟩ := hrec
                refine ⟨hir1, by simp only [List.length_append, List.length_cons, List.length_nil] at hle1 ⊢; omega,
                  by simp only [hmap1, List.length_append, List.length_cons, List.length_nil]; omega, fun j hj => ?_⟩
                have hj' : j < (prevDAG ++ [c]).length + rest.length := by
                  simp only [List.length_append, List.length_cons, List.length_nil] at *; omega
                simpa only [List.map_cons, DAGResStep.clause, List.append_assoc, List.singleton_append,
                  Option.getD] using hinv1 j hj'
        | weaken idx c =>
            dsimp only [DAGResStep.isValid] at hs_val
            cases hget : prevDAG[idx]? with
            | none => rw [hget] at hs_val; cases hs_val
            | some c₀ =>
                rw [hget] at hs_val
                have hidx_lt : idx < prevDAG.length := by
                  by_contra hge
                  rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; cases hget
                have hc₀_eq : prevDAG[idx]'hidx_lt = c₀ := by
                  rw [List.getElem?_eq_getElem hidx_lt] at hget; exact Option.some.inj hget
                obtain ⟨m, hm, hm_eq, hwf_m, hsub_m⟩ := hinv0 idx hidx_lt
                dsimp only [translateForallExpAcc]
                have hget_m : map0[idx]?.getD 0 = m := by rw [hm_eq]; rfl
                rw [hget_m]
                have hlen0' : (map0 ++ [m]).length = (prevDAG ++ [c]).length := by simp [hlen0]
                have hinv0' : ∀ (j : Nat) (hj : j < (prevDAG ++ [c]).length),
                    ∃ m' < ir0.length, getElem? (map0 ++ [m]) j = some m' ∧
                    let d := (ir0[m']?).map IRStep.clause |>.getD []
                    irClauseWF Φ.qprefix d = true ∧
                    ∀ l ∈ d, ∃ lt ∈ getElem (prevDAG ++ [c]) j hj,
                      isExistVar Φ.qprefix (π.annVars[lt.1.val]).var = true ∧
                      l = expandIRLitOf Φ.qprefix π.annVars lt := by
                  intro j hj
                  by_cases hj_lt : j < prevDAG.length
                  · obtain ⟨m', hm', hm'_eq, hwf', hsub'⟩ := hinv0 j hj_lt
                    refine ⟨m', hm', by rw [List.getElem?_append_left (hlen0 ▸ hj_lt)]; exact hm'_eq,
                      hwf', fun l hl => ?_⟩
                    rw [List.getElem_append_left hj_lt]
                    exact hsub' l hl
                  · have hj_eq : j = prevDAG.length := by simp at hj; omega
                    subst hj_eq
                    refine ⟨m, hm, by rw [List.getElem?_append_right (by simp [hlen0]), hlen0, Nat.sub_self]; rfl,
                      hwf_m, fun l hl => ?_⟩
                    obtain ⟨lt, hlt_c₀, hlt_ex, hlt_eq⟩ := hsub_m l hl
                    rw [hc₀_eq] at hlt_c₀
                    have hlt_c : lt ∈ c := of_decide_eq_true ((List.all_eq_true.mp hs_val) lt hlt_c₀)
                    refine ⟨lt, by simpa using hlt_c, hlt_ex, hlt_eq⟩
                have hrec := ih (prevDAG ++ [c]) ir0 (map0 ++ [m])
                  (by simpa [DAGResStep.clause] using hrest_val) hir0 hlen0' hinv0'
                rcases htr : translateForallExpAcc π rest (ir0, map0 ++ [m]) with ⟨ir1, map1⟩
                rw [htr] at hrec
                obtain ⟨hir1, hle1, hmap1, hinv1⟩ := hrec
                refine ⟨hir1, by simp only [List.length_cons] at hle1 ⊢; omega,
                  by simp only [hmap1, List.length_append, List.length_cons, List.length_nil]; omega, fun j hj => ?_⟩
                have hj' : j < (prevDAG ++ [c]).length + rest.length := by
                  simp only [List.length_append, List.length_cons, List.length_nil] at *; omega
                simpa only [List.map_cons, DAGResStep.clause, List.append_assoc,
                  List.singleton_append] using hinv1 j hj'
        | resolve v iL iR c =>
            dsimp only [DAGResStep.isValid] at hs_val
            cases hL : prevDAG[iL]? with
            | none => rw [hL] at hs_val; cases hs_val
            | some cL =>
                cases hR : prevDAG[iR]? with
                | none => rw [hL, hR] at hs_val; cases hs_val
                | some cR =>
                    rw [hL, hR] at hs_val
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs_val
                    obtain ⟨⟨⟨hpL, hpR⟩, hsubL⟩, hsubR⟩ := hs_val
                    have hiL : iL < prevDAG.length := by
                      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hL; cases hL
                    have hiR : iR < prevDAG.length := by
                      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hR; cases hR
                    have hcL_eq : prevDAG[iL]'hiL = cL := by
                      rw [List.getElem?_eq_getElem hiL] at hL; exact Option.some.inj hL
                    have hcR_eq : prevDAG[iR]'hiR = cR := by
                      rw [List.getElem?_eq_getElem hiR] at hR; exact Option.some.inj hR
                    obtain ⟨mL, hmL, hmL_eq, hwfL, hsubL_d⟩ := hinv0 iL hiL
                    obtain ⟨mR, hmR, hmR_eq, hwfR, hsubR_d⟩ := hinv0 iR hiR
                    have hmL_g : map0[iL]?.getD 0 = mL := by rw [hmL_eq]; rfl
                    have hmR_g : map0[iR]?.getD 0 = mR := by rw [hmR_eq]; rfl
                    let dL := (ir0[mL]?.map IRStep.clause).getD []
                    let dR := (ir0[mR]?.map IRStep.clause).getD []
                    let av := π.annVars[v.val]
                    let τ := canonAnnot Φ.qprefix av.var av.annot
                    let pPos : IRLit := ⟨av.var, true, τ⟩
                    let pNeg : IRLit := ⟨av.var, false, τ⟩
                    have htr_unfold : translateForallExpAcc π (DAGResStep.resolve v iL iR c :: rest) (ir0, map0) =
                        if (dL.any (· == pPos)) then
                          if (dR.any (· == pNeg)) then
                            translateForallExpAcc π rest
                              (ir0 ++ [IRStep.resolve av.var τ mL mR (dL.filter (· != pPos) ++ dR.filter (· != pNeg))],
                                map0 ++ [ir0.length])
                          else translateForallExpAcc π rest (ir0, map0 ++ [mR])
                        else translateForallExpAcc π rest (ir0, map0 ++ [mL]) := by
                      dsimp only [translateForallExpAcc]; rw [hmL_g, hmR_g]
                    rw [htr_unfold]
                    by_cases hpos : (dL.any (· == pPos)) = true
                    · have hpPos_mem : pPos ∈ dL := by
                        obtain ⟨x, hx, heq⟩ := List.any_eq_true.mp hpos
                        rw [← beq_iff_eq.mp heq]; exact hx
                      obtain ⟨ltP, hltP_cL, hltP_ex, hltP_eq⟩ := hsubL_d pPos hpPos_mem
                      have hex_av : isExistVar Φ.qprefix av.var = true := by
                        have h1 := (List.all_eq_true.mp hwfL) pPos hpPos_mem
                        exact (Bool.and_eq_true_iff.mp h1).1
                      by_cases hneg : (dR.any (· == pNeg)) = true
                      · simp only [hpos, hneg, ↓reduceIte]
                        have hpNeg_mem : pNeg ∈ dR := by
                          obtain ⟨x, hx, heq⟩ := List.any_eq_true.mp hneg
                          rw [← beq_iff_eq.mp heq]; exact hx
                        let dRes := dL.filter (· != pPos) ++ dR.filter (· != pNeg)
                        let sRes := IRStep.resolve av.var τ mL mR dRes
                        have hwf_res : irClauseWF Φ.qprefix dRes = true :=
                          irClauseWF_append (irClauseWF_filter hwfL _) (irClauseWF_filter hwfR _)
                        have hsRes_val : sRes.isValid Φ (ir0.map IRStep.clause) = true := by
                          have hτ_id : τ = canonAnnot Φ.qprefix av.var τ :=
                            (canonAnnot_idem Φ.wf_prefix av.var av.annot).symm
                          have hiL' : getElem? (ir0.map IRStep.clause) mL = some dL := by
                            dsimp only [dL]; rw [List.getElem?_map, List.getElem?_eq_getElem hmL]; rfl
                          have hiR' : getElem? (ir0.map IRStep.clause) mR = some dR := by
                            dsimp only [dR]; rw [List.getElem?_map, List.getElem?_eq_getElem hmR]; rfl
                          simp [sRes, IRStep.isValid, hex_av, ← hτ_id, hwf_res, hiL', hiR',
                            hpPos_mem, hpNeg_mem, irClauseEq_refl, dRes, pPos, pNeg]
                        have hir0' : irStepsValid Φ [] (ir0 ++ [sRes]) = true := by
                          refine irStepsValid_append hir0 ?_
                          simp [irStepsValid, hsRes_val]
                        have hinv0' : ∀ (j : Nat) (hj : j < (prevDAG ++ [c]).length),
                            ∃ m' < (ir0 ++ [sRes]).length, getElem? (map0 ++ [ir0.length]) j = some m' ∧
                            let d := ((getElem? (ir0 ++ [sRes]) m').map IRStep.clause).getD []
                            irClauseWF Φ.qprefix d = true ∧
                            ∀ l ∈ d, ∃ lt ∈ getElem (prevDAG ++ [c]) j hj,
                              isExistVar Φ.qprefix (π.annVars[lt.1.val]).var = true ∧
                              l = expandIRLitOf Φ.qprefix π.annVars lt := by
                          intro j hj
                          by_cases hj_lt : j < prevDAG.length
                          · obtain ⟨m', hm', hm'_eq, hwf', hsub'⟩ := hinv0 j hj_lt
                            have hd_eq : ((getElem? (ir0 ++ [sRes]) m').map IRStep.clause).getD [] =
                                ((ir0[m']?).map IRStep.clause).getD [] := by
                              rw [List.getElem?_append_left hm']
                            refine ⟨m', by simp; omega,
                              by rw [List.getElem?_append_left (hlen0 ▸ hj_lt)]; exact hm'_eq,
                              hd_eq ▸ hwf', fun l hl => ?_⟩
                            rw [List.getElem_append_left hj_lt]
                            exact hsub' l (hd_eq ▸ hl)
                          · have hj_eq : j = prevDAG.length := by simp at hj; omega
                            subst hj_eq
                            have hd_eq : ((getElem? (ir0 ++ [sRes]) ir0.length).map IRStep.clause).getD [] = dRes := by
                              rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
                            refine ⟨ir0.length, by simp,
                              by rw [List.getElem?_append_right (by simp [hlen0]), hlen0, Nat.sub_self]; rfl,
                              hd_eq ▸ hwf_res, fun l hl => ?_⟩
                            rw [hd_eq] at hl
                            have hprev_eq : getElem (prevDAG ++ [c]) prevDAG.length hj = c := by simp
                            rw [hprev_eq]
                            rcases List.mem_append.mp hl with hlL | hlR
                            · obtain ⟨hl_dL, hne_p⟩ := List.mem_filter.mp hlL
                              obtain ⟨lt, hlt_cL, hlt_ex, hlt_eq⟩ := hsubL_d l hl_dL
                              rw [hcL_eq] at hlt_cL
                              have hlt_ne : lt ≠ ⟨v, true⟩ := by
                                intro heq; subst heq
                                rw [hlt_eq] at hne_p
                                simp [expandIRLitOf, pPos, av, τ] at hne_p
                              have h1 := List.all_eq_true.mp hsubL lt hlt_cL
                              rcases Bool.or_eq_true_iff.mp h1 with heq | hmem_c
                              · exact absurd (of_decide_eq_true heq) hlt_ne
                              · exact ⟨lt, of_decide_eq_true hmem_c, hlt_ex, hlt_eq⟩
                            · obtain ⟨hl_dR, hne_p⟩ := List.mem_filter.mp hlR
                              obtain ⟨lt, hlt_cR, hlt_ex, hlt_eq⟩ := hsubR_d l hl_dR
                              rw [hcR_eq] at hlt_cR
                              have hlt_ne : lt ≠ ⟨v, false⟩ := by
                                intro heq; subst heq
                                rw [hlt_eq] at hne_p
                                simp [expandIRLitOf, pNeg, av, τ] at hne_p
                              have h1 := List.all_eq_true.mp hsubR lt hlt_cR
                              rcases Bool.or_eq_true_iff.mp h1 with heq | hmem_c
                              · exact absurd (of_decide_eq_true heq) hlt_ne
                              · exact ⟨lt, of_decide_eq_true hmem_c, hlt_ex, hlt_eq⟩
                        have hrec := ih (prevDAG ++ [c]) (ir0 ++ [sRes]) (map0 ++ [ir0.length])
                          (by simpa [DAGResStep.clause] using hrest_val) hir0' (by simp [hlen0]) hinv0'
                        rcases htr : translateForallExpAcc π rest (ir0 ++ [sRes], map0 ++ [ir0.length]) with ⟨ir1, map1⟩
                        rw [htr] at hrec
                        obtain ⟨hir1, hle1, hmap1, hinv1⟩ := hrec
                        refine ⟨hir1, by
                          simp only [List.length_append, List.length_cons, List.length_nil] at hle1 ⊢; omega, by
                          simp only [hmap1, List.length_append, List.length_cons, List.length_nil]; omega,
                          fun j hj => ?_⟩
                        have hj' : j < (prevDAG ++ [c]).length + rest.length := by
                          simp only [List.length_append, List.length_cons, List.length_nil] at *; omega
                        simpa only [List.map_cons, DAGResStep.clause, List.append_assoc,
                  List.singleton_append] using hinv1 j hj'
                      · have hneg_f : (dR.any (· == pNeg)) = false := Bool.eq_false_iff.mpr hneg
                        simp only [hpos, hneg_f, Bool.false_eq_true, ↓reduceIte]
                        have hnpNeg : pNeg ∉ dR := fun hm => by
                          have : (dR.any (· == pNeg)) = true := List.any_eq_true.mpr ⟨pNeg, hm, beq_self_eq_true _⟩
                          rw [hneg_f] at this; cases this
                        have hinv0' : ∀ (j : Nat) (hj : j < (prevDAG ++ [c]).length),
                            ∃ m' < ir0.length, getElem? (map0 ++ [mR]) j = some m' ∧
                            let d := ((ir0[m']?).map IRStep.clause).getD []
                            irClauseWF Φ.qprefix d = true ∧
                            ∀ l ∈ d, ∃ lt ∈ getElem (prevDAG ++ [c]) j hj,
                              isExistVar Φ.qprefix (π.annVars[lt.1.val]).var = true ∧
                              l = expandIRLitOf Φ.qprefix π.annVars lt := by
                          intro j hj
                          by_cases hj_lt : j < prevDAG.length
                          · obtain ⟨m', hm', hm'_eq, hwf', hsub'⟩ := hinv0 j hj_lt
                            refine ⟨m', hm', by rw [List.getElem?_append_left (hlen0 ▸ hj_lt)]; exact hm'_eq,
                              hwf', fun l hl => ?_⟩
                            rw [List.getElem_append_left hj_lt]
                            exact hsub' l hl
                          · have hj_eq : j = prevDAG.length := by simp at hj; omega
                            subst hj_eq
                            refine ⟨mR, hmR, by
                              rw [List.getElem?_append_right (by simp [hlen0]), hlen0, Nat.sub_self]; rfl,
                              hwfR, fun l hl => ?_⟩
                            obtain ⟨lt, hlt_cR, hlt_ex, hlt_eq⟩ := hsubR_d l hl
                            rw [hcR_eq] at hlt_cR
                            have hlt_ne : lt ≠ ⟨v, false⟩ := by
                              intro heq; subst heq
                              have heq_neg : l = pNeg := hlt_eq
                              rw [heq_neg] at hl; exact hnpNeg hl
                            have h1 := List.all_eq_true.mp hsubR lt hlt_cR
                            rcases Bool.or_eq_true_iff.mp h1 with heq | hmem_c
                            · exact absurd (of_decide_eq_true heq) hlt_ne
                            · exact ⟨lt, by simpa using of_decide_eq_true hmem_c, hlt_ex, hlt_eq⟩
                        have hrec := ih (prevDAG ++ [c]) ir0 (map0 ++ [mR])
                          (by simpa [DAGResStep.clause] using hrest_val) hir0 (by simp [hlen0]) hinv0'
                        rcases htr : translateForallExpAcc π rest (ir0, map0 ++ [mR]) with ⟨ir1, map1⟩
                        rw [htr] at hrec
                        obtain ⟨hir1, hle1, hmap1, hinv1⟩ := hrec
                        refine ⟨hir1, by simp only [List.length_cons] at hle1 ⊢; omega,
                          by
                            simp only [hmap1, List.length_append, List.length_cons, List.length_nil]; omega,
                          fun j hj => ?_⟩
                        have hj' : j < (prevDAG ++ [c]).length + rest.length := by
                          simp only [List.length_append, List.length_cons, List.length_nil] at *; omega
                        simpa only [List.map_cons, DAGResStep.clause, List.append_assoc,
                  List.singleton_append] using hinv1 j hj'
                    · have hpos_f : (dL.any (· == pPos)) = false := Bool.eq_false_iff.mpr hpos
                      simp only [hpos_f, Bool.false_eq_true, ↓reduceIte]
                      have hnpPos : pPos ∉ dL := fun hm => by
                        have : (dL.any (· == pPos)) = true := List.any_eq_true.mpr ⟨pPos, hm, beq_self_eq_true _⟩
                        rw [hpos_f] at this; cases this
                      have hinv0' : ∀ (j : Nat) (hj : j < (prevDAG ++ [c]).length),
                          ∃ m' < ir0.length, getElem? (map0 ++ [mL]) j = some m' ∧
                          let d := ((ir0[m']?).map IRStep.clause).getD []
                          irClauseWF Φ.qprefix d = true ∧
                          ∀ l ∈ d, ∃ lt ∈ getElem (prevDAG ++ [c]) j hj,
                            isExistVar Φ.qprefix (π.annVars[lt.1.val]).var = true ∧
                            l = expandIRLitOf Φ.qprefix π.annVars lt := by
                        intro j hj
                        by_cases hj_lt : j < prevDAG.length
                        · obtain ⟨m', hm', hm'_eq, hwf', hsub'⟩ := hinv0 j hj_lt
                          refine ⟨m', hm', by rw [List.getElem?_append_left (hlen0 ▸ hj_lt)]; exact hm'_eq,
                            hwf', fun l hl => ?_⟩
                          rw [List.getElem_append_left hj_lt]
                          exact hsub' l hl
                        · have hj_eq : j = prevDAG.length := by simp at hj; omega
                          subst hj_eq
                          refine ⟨mL, hmL, by
                            rw [List.getElem?_append_right (by simp [hlen0]), hlen0, Nat.sub_self]; rfl,
                            hwfL, fun l hl => ?_⟩
                          obtain ⟨lt, hlt_cL, hlt_ex, hlt_eq⟩ := hsubL_d l hl
                          rw [hcL_eq] at hlt_cL
                          have hlt_ne : lt ≠ ⟨v, true⟩ := by
                            intro heq; subst heq
                            have heq_pos : l = pPos := hlt_eq
                            rw [heq_pos] at hl; exact hnpPos hl
                          have h1 := List.all_eq_true.mp hsubL lt hlt_cL
                          rcases Bool.or_eq_true_iff.mp h1 with heq | hmem_c
                          · exact absurd (of_decide_eq_true heq) hlt_ne
                          · exact ⟨lt, by simpa using of_decide_eq_true hmem_c, hlt_ex, hlt_eq⟩
                      have hrec := ih (prevDAG ++ [c]) ir0 (map0 ++ [mL])
                        (by simpa [DAGResStep.clause] using hrest_val) hir0 (by simp [hlen0]) hinv0'
                      rcases htr : translateForallExpAcc π rest (ir0, map0 ++ [mL]) with ⟨ir1, map1⟩
                      rw [htr] at hrec
                      obtain ⟨hir1, hle1, hmap1, hinv1⟩ := hrec
                      refine ⟨hir1, by simp only [List.length_cons] at hle1 ⊢; omega,
                        by
                          simp only [hmap1, List.length_append, List.length_cons, List.length_nil]; omega,
                        fun j hj => ?_⟩
                      have hj' : j < (prevDAG ++ [c]).length + rest.length := by
                        simp only [List.length_append, List.length_cons, List.length_nil] at *; omega
                      simpa only [List.map_cons, DAGResStep.clause, List.append_assoc,
                  List.singleton_append] using hinv1 j hj'
  have hrun := hsteps_gen π.dagProof.steps [] [] [] π.dagProof.valid rfl rfl (fun _ hj => by cases hj)
  rcases htr : translateForallExpAcc π π.dagProof.steps ([], []) with ⟨ir1, map1⟩
  rw [htr] at hrun
  obtain ⟨hir1, hle1, hmap1, hinv1⟩ := hrun
  have hpos_dag : 0 < π.dagProof.steps.length := List.length_pos_of_ne_nil π.dagProof.nonempty
  let lastIdx := π.dagProof.steps.length - 1
  have hlast_lt : lastIdx < ([] : List (PigeonholeTreeResolution.Clause π.annVars.length)).length +
      π.dagProof.steps.length := by
    simp only [List.length_nil, Nat.zero_add]; exact Nat.sub_lt hpos_dag Nat.one_pos
  obtain ⟨mLast, hmLast_lt, _, _, hsubLast⟩ := hinv1 lastIdx hlast_lt
  have hlast_lt' : lastIdx < (([] : List (PigeonholeTreeResolution.Clause π.annVars.length)) ++
      π.dagProof.steps.map DAGResStep.clause).length := by
    simpa using hlast_lt
  have hlast_nil_dag : getElem (([] : List (PigeonholeTreeResolution.Clause π.annVars.length)) ++
      π.dagProof.steps.map DAGResStep.clause) lastIdx hlast_lt' = [] := by
    simp only [List.nil_append, List.getElem_map]
    rw [← List.getLast_eq_getElem π.dagProof.nonempty]
    exact π.dagProof.last_nil
  have hdLast_nil : ((ir1[mLast]?).map IRStep.clause).getD [] = [] := by
    cases hdm : ((ir1[mLast]?).map IRStep.clause).getD [] with
    | nil => rfl
    | cons l ls =>
        exfalso
        obtain ⟨lt, hlt, _⟩ := hsubLast l (by rw [hdm]; exact List.mem_cons_self)
        rw [hlast_nil_dag] at hlt
        cases hlt
  let sFinal := IRStep.inst mLast [] []
  let stepsOut := ir1 ++ [sFinal]
  have hsFinal_val : sFinal.isValid Φ (ir1.map IRStep.clause) = true := by
    have hm_get : getElem? (ir1.map IRStep.clause) mLast = some [] := by
      rw [List.getElem?_map, List.getElem?_eq_getElem hmLast_lt]
      simpa [List.getElem?_eq_getElem hmLast_lt] using hdLast_nil
    simp [sFinal, IRStep.isValid, irClauseWF, hm_get, irClauseEq, irInstClause]
  have hvalidOut : irStepsValid Φ [] stepsOut = true :=
    irStepsValid_append hir1 (by simp [irStepsValid, hsFinal_val])
  have hneOut : stepsOut ≠ [] := by simp [stepsOut]
  have hlastOut : (stepsOut.getLast hneOut).clause = [] := by
    simp [stepsOut, sFinal, IRStep.clause]
  refine ⟨⟨stepsOut, hneOut, hvalidOut, hlastOut⟩, ?_⟩
  simp only [IRCalcProof.size, ForallExpResProof.size, DAGResProof.size, stepsOut, List.length_append,
    List.length_singleton]
  simp only [List.length_nil, Nat.zero_add] at hle1
  omega


private theorem univLitsFalsifying_canonAnnot_eq {P : Prefix} (hnd : (prefixVars P).Nodup)
    {c₀ c : QClause} {ξ₀ ξ : List (Nat × Bool)}
    (hξ₀ : univLitsFalsifying P c₀ = some ξ₀)
    (hξ : univLitsFalsifying P c = some ξ)
    {x : Nat}
    (heq : ∀ u b, isUnivVar P u = true → levelOf P u < levelOf P x →
      ((⟨u, b⟩ : QLit) ∈ c₀ ↔ (⟨u, b⟩ : QLit) ∈ c)) :
    canonAnnot P x ξ₀ = canonAnnot P x ξ := by
  refine canonAnnot_eq_of_pointwise hnd fun u hu hlt => ?_
  have h1 := univLitsFalsifying_none_iff.1 ξ₀ hξ₀ u
  have h2 := univLitsFalsifying_none_iff.1 ξ hξ u
  cases hb₀ : irLookup ξ₀ u with
  | some b =>
      have hm₀ := ((h1 b).mp hb₀).2
      have hmc := (heq u (!b) hu hlt).mp hm₀
      exact ((h2 b).mpr ⟨hu, hmc⟩).symm
  | none =>
      cases hb : irLookup ξ u with
      | none => rfl
      | some b =>
          have hmc := ((h2 b).mp hb).2
          have hm₀ := (heq u (!b) hu hlt).mpr hmc
          have hsome := (h1 b).mpr ⟨hu, hm₀⟩
          rw [hb₀] at hsome
          cases hsome

private theorem canonAnnot_inst_of_subUniv {P : Prefix} (hnd : (prefixVars P).Nodup)
    {x : Nat} {ξ₀ ξ₁ : List (Nat × Bool)}
    (hsub : ∀ u b, isUnivVar P u = true → levelOf P u < levelOf P x →
      irLookup ξ₀ u = some b → irLookup ξ₁ u = some b) :
    canonAnnot P x (canonAnnot P x ξ₀ ++ ξ₁) = canonAnnot P x ξ₁ := by
  refine canonAnnot_eq_of_pointwise hnd fun u hu hlt => ?_
  simp only [irLookup_append, irLookup_canonAnnot hnd, hu, decide_eq_true hlt,
    Bool.and_self, ↓reduceIte]
  cases hl : irLookup ξ₀ u with
  | none => rfl
  | some b => exact (hsub u b hu hlt hl).symm

private def translateQResAcc (Φ : PCNF) :
    List QBFResStep → (List IRStep × List Nat) → (List IRStep × List Nat)
  | [], acc => acc
  | s :: ss, (irSteps, stepMap) =>
      match s with
      | .axiomClause raw =>
          let ξ₀ := (univLitsFalsifying Φ.qprefix raw).getD []
          let cAx := irAxiomClause Φ.qprefix raw ξ₀
          let sAx := IRStep.axiomClause raw cAx
          translateQResAcc Φ ss (irSteps ++ [sAx], stepMap ++ [irSteps.length])
      | .univRed _ idx _ =>
          let m := stepMap[idx]?.getD 0
          translateQResAcc Φ ss (irSteps, stepMap ++ [m])
      | .resolve piv iL iR c =>
          let mL := stepMap[iL]?.getD 0
          let mR := stepMap[iR]?.getD 0
          let ξc := (univLitsFalsifying Φ.qprefix c).getD []
          let dL := (irSteps[mL]?.map IRStep.clause).getD []
          let dR := (irSteps[mR]?.map IRStep.clause).getD []
          let dL' := irInstClause Φ.qprefix ξc dL
          let dR' := irInstClause Φ.qprefix ξc dR
          let sInstL := IRStep.inst mL ξc dL'
          let sInstR := IRStep.inst mR ξc dR'
          let τ := canonAnnot Φ.qprefix piv ξc
          let pPos : IRLit := ⟨piv, true, τ⟩
          let pNeg : IRLit := ⟨piv, false, τ⟩
          let dRes := dL'.filter (· != pPos) ++ dR'.filter (· != pNeg)
          let sRes := IRStep.resolve piv τ irSteps.length (irSteps.length + 1) dRes
          translateQResAcc Φ ss (irSteps ++ [sInstL, sInstR, sRes], stepMap ++ [irSteps.length + 2])

/-- **Polynomial `p`-Simulation (`Q-Res ≤_p IR-calc`):**
Every `QResProof Φ` translates constructively into an `IRCalcProof Φ` of size `≤ 3 * π.size + 1`. -/
theorem irCalc_p_simulates_qRes {Φ : PCNF} (π : QResProof Φ) :
    ∃ π' : IRCalcProof Φ, π'.size ≤ 3 * π.size + 1 := by
  have hsteps_gen : ∀ (ss : List QBFResStep) (prevQ : List QClause)
      (ir0 : List IRStep) (map0 : List Nat),
      qbfStepsValid false Φ prevQ ss = true →
      irStepsValid Φ [] ir0 = true →
      map0.length = prevQ.length →
      (∀ (j : Nat) (hj : j < prevQ.length),
        ∃ m < ir0.length, map0[j]? = some m ∧
        let cQ := prevQ[j]'hj
        let d := (ir0[m]?).map IRStep.clause |>.getD []
        irClauseWF Φ.qprefix d = true ∧
        isNonTaut cQ = true ∧
        ∃ ξ, univLitsFalsifying Φ.qprefix cQ = some ξ ∧
          ∀ l : IRLit, l ∈ d ↔
            ∃ ql ∈ cQ, isExistVar Φ.qprefix ql.var = true ∧
              l = ⟨ql.var, ql.sign, canonAnnot Φ.qprefix ql.var ξ⟩) →
      let (ir1, map1) := translateQResAcc Φ ss (ir0, map0)
      irStepsValid Φ [] ir1 = true ∧
      ir1.length ≤ ir0.length + 3 * ss.length ∧
      map1.length = prevQ.length + ss.length ∧
      (∀ (j : Nat) (hj : j < prevQ.length + ss.length),
        ∃ m < ir1.length, map1[j]? = some m ∧
        let qCls := prevQ ++ ss.map QBFResStep.clause
        let cQ := getElem qCls j (by simp [qCls, hj])
        let d := (ir1[m]?).map IRStep.clause |>.getD []
        irClauseWF Φ.qprefix d = true ∧
        isNonTaut cQ = true ∧
        ∃ ξ, univLitsFalsifying Φ.qprefix cQ = some ξ ∧
          ∀ l : IRLit, l ∈ d ↔
            ∃ ql ∈ cQ, isExistVar Φ.qprefix ql.var = true ∧
              l = ⟨ql.var, ql.sign, canonAnnot Φ.qprefix ql.var ξ⟩) := by
    intro ss
    induction ss with
    | nil =>
        intro prevQ ir0 map0 _ hir0 hlen0 hinv0
        refine ⟨hir0, by simp, by simp [hlen0], fun j hj => ?_⟩
        obtain ⟨m, hm, hm_eq, hwf, hnt, ξ, hξ, hiff⟩ := hinv0 j (by simpa using hj)
        exact ⟨m, hm, hm_eq, hwf, by simpa using hnt, ξ, by simpa using hξ, fun l => by simpa using hiff l⟩
    | cons s rest ih =>
        intro prevQ ir0 map0 hqval hir0 hlen0 hinv0
        simp only [qbfStepsValid, Bool.and_eq_true] at hqval
        obtain ⟨hs_val, hrest_val⟩ := hqval
        cases s with
        | axiomClause raw =>
            simp only [QBFResStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs_val
            obtain ⟨hraw_mem, hnt⟩ := hs_val
            obtain ⟨ξ₀, hξ₀⟩ := Option.isSome_iff_exists.mp (univLitsFalsifying_none_iff.2.2 hnt)
            dsimp only [translateQResAcc]
            rw [hξ₀]
            dsimp only [Option.getD]
            let cAx := irAxiomClause Φ.qprefix raw ξ₀
            let sAx := IRStep.axiomClause raw cAx
            have hwf_ax : irClauseWF Φ.qprefix cAx = true := irClauseWF_axiom Φ.wf_prefix raw ξ₀
            have hsAx_val : sAx.isValid Φ (ir0.map IRStep.clause) = true := by
              simp [sAx, cAx, IRStep.isValid, hraw_mem, hwf_ax, hξ₀, irClauseEq_refl]
            have hir0' : irStepsValid Φ [] (ir0 ++ [sAx]) = true :=
              irStepsValid_append hir0 (by simp [irStepsValid, hsAx_val])
            have hlen0' : (map0 ++ [ir0.length]).length = (prevQ ++ [raw]).length := by
              simp [hlen0]
            have hinv0' : ∀ (j : Nat) (hj : j < (prevQ ++ [raw]).length),
                ∃ m < (ir0 ++ [sAx]).length, getElem? (map0 ++ [ir0.length]) j = some m ∧
                let cQ := getElem (prevQ ++ [raw]) j hj
                let d := ((getElem? (ir0 ++ [sAx]) m).map IRStep.clause).getD []
                irClauseWF Φ.qprefix d = true ∧
                isNonTaut cQ = true ∧
                ∃ ξ, univLitsFalsifying Φ.qprefix cQ = some ξ ∧
                  ∀ l : IRLit, l ∈ d ↔
                    ∃ ql ∈ cQ, isExistVar Φ.qprefix ql.var = true ∧
                      l = ⟨ql.var, ql.sign, canonAnnot Φ.qprefix ql.var ξ⟩ := by
              intro j hj
              by_cases hj_lt : j < prevQ.length
              · obtain ⟨m, hm, hm_eq, hwf, hnt_j, ξ_j, hξ_j, hiff⟩ := hinv0 j hj_lt
                have hm' : m < (ir0 ++ [sAx]).length := by simp; omega
                have hm_map : getElem? (map0 ++ [ir0.length]) j = some m := by
                  rw [List.getElem?_append_left (hlen0 ▸ hj_lt)]; exact hm_eq
                have hd_eq : ((getElem? (ir0 ++ [sAx]) m).map IRStep.clause).getD [] =
                    ((ir0[m]?).map IRStep.clause).getD [] := by
                  rw [List.getElem?_append_left hm]
                have hprev_eq : getElem (prevQ ++ [raw]) j hj = prevQ[j]'hj_lt :=
                  List.getElem_append_left hj_lt
                refine ⟨m, hm', hm_map, hd_eq ▸ hwf, hprev_eq ▸ hnt_j, ξ_j, hprev_eq ▸ hξ_j, fun l => ?_⟩
                rw [hd_eq, hprev_eq]; exact hiff l
              · have hj_eq : j = prevQ.length := by simp at hj; omega
                subst hj_eq
                have hm_map : getElem? (map0 ++ [ir0.length]) prevQ.length = some ir0.length := by
                  rw [List.getElem?_append_right (by simp [hlen0]), hlen0, Nat.sub_self]; rfl
                have hd_eq : ((getElem? (ir0 ++ [sAx]) ir0.length).map IRStep.clause).getD [] = cAx := by
                  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
                have hprev_eq : getElem (prevQ ++ [raw]) prevQ.length hj = raw := by simp
                refine ⟨ir0.length, by simp, hm_map, hd_eq ▸ hwf_ax,
                  by rw [hprev_eq]; exact hnt, ξ₀, by rw [hprev_eq]; exact hξ₀, fun l => ?_⟩
                rw [hd_eq, hprev_eq]
                dsimp only [cAx, irAxiomClause]
                constructor
                · intro hl
                  rcases List.mem_map.mp hl with ⟨ql, hql, rfl⟩
                  exact ⟨ql, (List.mem_filter.mp hql).1, (List.mem_filter.mp hql).2, rfl⟩
                · rintro ⟨ql, hql, hex, rfl⟩
                  exact List.mem_map.mpr ⟨ql, List.mem_filter.mpr ⟨hql, hex⟩, rfl⟩
            have hrec := ih (prevQ ++ [raw]) (ir0 ++ [sAx]) (map0 ++ [ir0.length])
              (by simpa [QBFResStep.clause] using hrest_val) hir0' hlen0' hinv0'
            rcases htr : translateQResAcc Φ rest (ir0 ++ [sAx], map0 ++ [ir0.length]) with ⟨ir1, map1⟩
            rw [htr] at hrec
            obtain ⟨hir1, hle1, hmap1, hinv1⟩ := hrec
            refine ⟨hir1, by simp only [List.length_append, List.length_cons, List.length_nil] at hle1 ⊢; omega,
              by simp only [hmap1, List.length_append, List.length_cons, List.length_nil]; omega, fun j hj => ?_⟩
            have hj' : j < (prevQ ++ [raw]).length + rest.length := by
              simp only [List.length_append, List.length_cons, List.length_nil] at *; omega
            simpa only [List.map_cons, QBFResStep.clause, List.append_assoc, List.singleton_append,
              Option.getD] using hinv1 j hj'
        | univRed u idx c =>
            dsimp only [QBFResStep.isValid] at hs_val
            cases hget : prevQ[idx]? with
            | none => rw [hget] at hs_val; cases hs_val
            | some c₀ =>
                rw [hget] at hs_val
                simp only [Bool.and_eq_true, beq_iff_eq] at hs_val
                obtain ⟨⟨⟨⟨hu_q, hlev⟩, hsub1⟩, hsub2⟩, hnt⟩ := hs_val
                have hidx_lt : idx < prevQ.length := by
                  by_contra hge
                  rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; cases hget
                have hc₀_eq : prevQ[idx]'hidx_lt = c₀ := by
                  rw [List.getElem?_eq_getElem hidx_lt] at hget; exact Option.some.inj hget
                obtain ⟨m, hm, hm_eq, hwf_m, _, ξ₀, hξ₀, hiff_m⟩ := hinv0 idx hidx_lt
                rw [hc₀_eq] at hξ₀ hiff_m
                obtain ⟨ξc, hξc⟩ := Option.isSome_iff_exists.mp (univLitsFalsifying_none_iff.2.2 hnt)
                have hm_g : map0[idx]?.getD 0 = m := by rw [hm_eq]; rfl
                have htr_unfold : translateQResAcc Φ (QBFResStep.univRed u idx c :: rest) (ir0, map0) =
                    translateQResAcc Φ rest (ir0, map0 ++ [m]) := by
                  simp only [translateQResAcc, hm_g]
                rw [htr_unfold]
                have hinv0' : ∀ (j : Nat) (hj : j < (prevQ ++ [c]).length),
                    ∃ m' < ir0.length, getElem? (map0 ++ [m]) j = some m' ∧
                    let cQ := getElem (prevQ ++ [c]) j hj
                    let d := ((ir0[m']?).map IRStep.clause).getD []
                    irClauseWF Φ.qprefix d = true ∧
                    isNonTaut cQ = true ∧
                    ∃ ξ, univLitsFalsifying Φ.qprefix cQ = some ξ ∧
                      ∀ l : IRLit, l ∈ d ↔
                        ∃ ql ∈ cQ, isExistVar Φ.qprefix ql.var = true ∧
                          l = ⟨ql.var, ql.sign, canonAnnot Φ.qprefix ql.var ξ⟩ := by
                  intro j hj
                  by_cases hj_lt : j < prevQ.length
                  · obtain ⟨m', hm', hm'_eq, hwf', hnt', ξ', hξ', hiff'⟩ := hinv0 j hj_lt
                    refine ⟨m', hm', by rw [List.getElem?_append_left (hlen0 ▸ hj_lt)]; exact hm'_eq,
                      hwf', ?_⟩
                    rw [List.getElem_append_left hj_lt]
                    exact ⟨hnt', ξ', hξ', hiff'⟩
                  · have hj_eq : j = prevQ.length := by simp at hj; omega
                    subst hj_eq
                    have hm_map : getElem? (map0 ++ [m]) prevQ.length = some m := by
                      rw [List.getElem?_append_right (by simp [hlen0]), hlen0, Nat.sub_self]; rfl
                    have hprev_eq : getElem (prevQ ++ [c]) prevQ.length hj = c := by simp
                    refine ⟨m, hm, hm_map, hwf_m, by rw [hprev_eq]; exact hnt,
                      ξc, by rw [hprev_eq]; exact hξc, fun l => ?_⟩
                    rw [hprev_eq, hiff_m l]
                    have hcanon_eq : ∀ ql : QLit, ql ∈ c₀ → isExistVar Φ.qprefix ql.var = true →
                        ql.var ≠ u ∧ canonAnnot Φ.qprefix ql.var ξ₀ = canonAnnot Φ.qprefix ql.var ξc := by
                      intro ql hql_c₀ hex_ql
                      have hne_u : ql.var ≠ u := by
                        intro heq
                        rw [heq] at hex_ql
                        simp [isExistVar, hu_q] at hex_ql
                      have hlt_u : levelOf Φ.qprefix ql.var < levelOf Φ.qprefix u := by
                        have h1 := (List.all_eq_true.mp hlev) ql hql_c₀
                        rcases Bool.or_eq_true_iff.mp h1 with hb | hlt
                        · exfalso
                          have h1' : (quantOf Φ.qprefix ql.var == some .exist) = true := hex_ql
                          simp [h1'] at hb
                        · exact of_decide_eq_true hlt
                      refine ⟨hne_u, univLitsFalsifying_canonAnnot_eq Φ.wf_prefix hξ₀ hξc fun w b _ hlt_w => ?_⟩
                      have hw_ne_u : w ≠ u := by intro heq; rw [heq] at hlt_w; omega
                      constructor
                      · intro hmem
                        rcases Bool.or_eq_true_iff.mp ((List.all_eq_true.mp hsub1) ⟨w, b⟩ hmem) with
                          heq | hc_mem
                        · exact absurd (of_decide_eq_true heq) hw_ne_u
                        · exact of_decide_eq_true hc_mem
                      · intro hmem
                        have hmem' := (List.all_eq_true.mp hsub2) ⟨w, b⟩ hmem
                        exact of_decide_eq_true (Bool.and_eq_true_iff.mp hmem').1
                    constructor
                    · rintro ⟨ql, hql_c₀, hex_ql, rfl⟩
                      have ⟨hne_u, heq_c⟩ := hcanon_eq ql hql_c₀ hex_ql
                      have hql_c : ql ∈ c := by
                        rcases Bool.or_eq_true_iff.mp ((List.all_eq_true.mp hsub1) ql hql_c₀) with
                          heq | hmem
                        · exact absurd (of_decide_eq_true heq) hne_u
                        · exact of_decide_eq_true hmem
                      exact ⟨ql, hql_c, hex_ql, by rw [heq_c]⟩
                    · rintro ⟨ql, hql_c, hex_ql, rfl⟩
                      have hql_c₀ : ql ∈ c₀ :=
                        of_decide_eq_true (Bool.and_eq_true_iff.mp ((List.all_eq_true.mp hsub2) ql hql_c)).1
                      have ⟨_, heq_c⟩ := hcanon_eq ql hql_c₀ hex_ql
                      exact ⟨ql, hql_c₀, hex_ql, by rw [heq_c]⟩
                have hrec := ih (prevQ ++ [c]) ir0 (map0 ++ [m])
                  (by simpa [QBFResStep.clause] using hrest_val) hir0 (by simp [hlen0]) hinv0'
                rcases htr : translateQResAcc Φ rest (ir0, map0 ++ [m]) with ⟨ir1, map1⟩
                rw [htr] at hrec
                obtain ⟨hir1, hle1, hmap1, hinv1⟩ := hrec
                refine ⟨hir1, by simp only [List.length_cons] at hle1 ⊢; omega,
                  by simp only [hmap1, List.length_append, List.length_cons, List.length_nil]; omega, fun j hj => ?_⟩
                have hj' : j < (prevQ ++ [c]).length + rest.length := by
                  simp only [List.length_append, List.length_cons, List.length_nil] at *; omega
                simpa only [List.map_cons, QBFResStep.clause, List.append_assoc, List.singleton_append,
                  Option.getD] using hinv1 j hj'
        | resolve piv iL iR c =>
            dsimp only [QBFResStep.isValid] at hs_val
            cases hL : prevQ[iL]? with
            | none => rw [hL] at hs_val; cases hs_val
            | some cL =>
                cases hR : prevQ[iR]? with
                | none => rw [hL, hR] at hs_val; cases hs_val
                | some cR =>
                    rw [hL, hR] at hs_val
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs_val
                    obtain ⟨⟨⟨⟨⟨⟨hpiv_q, hmL_q⟩, hmR_q⟩, hsubL_q⟩, hsubR_q⟩, hc_q⟩, hnt⟩ := hs_val
                    have hiL : iL < prevQ.length := by
                      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hL; cases hL
                    have hiR : iR < prevQ.length := by
                      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hR; cases hR
                    have hcL_eq : prevQ[iL]'hiL = cL := by
                      rw [List.getElem?_eq_getElem hiL] at hL; exact Option.some.inj hL
                    have hcR_eq : prevQ[iR]'hiR = cR := by
                      rw [List.getElem?_eq_getElem hiR] at hR; exact Option.some.inj hR
                    obtain ⟨mL, hmL, hmL_eq, hwfL, _, ξL, hξL, hiffL⟩ := hinv0 iL hiL
                    obtain ⟨mR, hmR, hmR_eq, hwfR, _, ξR, hξR, hiffR⟩ := hinv0 iR hiR
                    rw [hcL_eq] at hξL hiffL
                    rw [hcR_eq] at hξR hiffR
                    obtain ⟨ξc, hξc⟩ := Option.isSome_iff_exists.mp (univLitsFalsifying_none_iff.2.2 hnt)
                    have hmL_g : map0[iL]?.getD 0 = mL := by rw [hmL_eq]; rfl
                    have hmR_g : map0[iR]?.getD 0 = mR := by rw [hmR_eq]; rfl
                    let dL := (ir0[mL]?.map IRStep.clause).getD []
                    let dR := (ir0[mR]?.map IRStep.clause).getD []
                    let dL' := irInstClause Φ.qprefix ξc dL
                    let dR' := irInstClause Φ.qprefix ξc dR
                    let sInstL := IRStep.inst mL ξc dL'
                    let sInstR := IRStep.inst mR ξc dR'
                    let τ := canonAnnot Φ.qprefix piv ξc
                    let pPos : IRLit := ⟨piv, true, τ⟩
                    let pNeg : IRLit := ⟨piv, false, τ⟩
                    let dRes := dL'.filter (· != pPos) ++ dR'.filter (· != pNeg)
                    let sRes := IRStep.resolve piv τ ir0.length (ir0.length + 1) dRes
                    have htr_unfold : translateQResAcc Φ (QBFResStep.resolve piv iL iR c :: rest) (ir0, map0) =
                        translateQResAcc Φ rest (ir0 ++ [sInstL, sInstR, sRes], map0 ++ [ir0.length + 2]) := by
                      dsimp only [translateQResAcc]; rw [hξc, hmL_eq, hmR_eq]; rfl
                    rw [htr_unfold]
                    have hpiv_ex : isExistVar Φ.qprefix piv = true := hpiv_q
                    have hsubξL : ∀ u b, isUnivVar Φ.qprefix u = true →
                        irLookup ξL u = some b → irLookup ξc u = some b := by
                      intro u b hu hlkp
                      have hmemL := ((univLitsFalsifying_none_iff.1 ξL hξL u b).mp hlkp).2
                      have hmemc : (⟨u, !b⟩ : QLit) ∈ c := by
                        rcases Bool.or_eq_true_iff.mp ((List.all_eq_true.mp hsubL_q) ⟨u, !b⟩ hmemL) with
                          heq | hmem
                        · exfalso
                          have hvu : u = piv := congrArg QLit.var (of_decide_eq_true heq)
                          rw [hvu] at hu
                          simp only [isUnivVar, beq_iff_eq] at hu
                          have hpiv_e : quantOf Φ.qprefix piv = some .exist := beq_iff_eq.mp hpiv_q
                          rw [hpiv_e] at hu; cases hu
                        · exact of_decide_eq_true hmem
                      exact (univLitsFalsifying_none_iff.1 ξc hξc u b).mpr ⟨hu, hmemc⟩
                    have hsubξR : ∀ u b, isUnivVar Φ.qprefix u = true →
                        irLookup ξR u = some b → irLookup ξc u = some b := by
                      intro u b hu hlkp
                      have hmemR := ((univLitsFalsifying_none_iff.1 ξR hξR u b).mp hlkp).2
                      have hmemc : (⟨u, !b⟩ : QLit) ∈ c := by
                        rcases Bool.or_eq_true_iff.mp ((List.all_eq_true.mp hsubR_q) ⟨u, !b⟩ hmemR) with
                          heq | hmem
                        · exfalso
                          have hvu : u = piv := congrArg QLit.var (of_decide_eq_true heq)
                          rw [hvu] at hu
                          simp only [isUnivVar, beq_iff_eq] at hu
                          have hpiv_e : quantOf Φ.qprefix piv = some .exist := beq_iff_eq.mp hpiv_q
                          rw [hpiv_e] at hu; cases hu
                        · exact of_decide_eq_true hmem
                      exact (univLitsFalsifying_none_iff.1 ξc hξc u b).mpr ⟨hu, hmemc⟩
                    have hdL'_iff : ∀ l : IRLit, l ∈ dL' ↔
                        ∃ ql ∈ cL, isExistVar Φ.qprefix ql.var = true ∧
                          l = ⟨ql.var, ql.sign, canonAnnot Φ.qprefix ql.var ξc⟩ := by
                      intro l
                      constructor
                      · intro hl
                        rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
                        obtain ⟨ql, hql, hex, rfl⟩ := (hiffL l₀).mp hl₀
                        refine ⟨ql, hql, hex, ?_⟩
                        dsimp only [irInstLit, irInstAnnot]
                        rw [canonAnnot_inst_of_subUniv Φ.wf_prefix fun u b hu _ h => hsubξL u b hu h]
                      · rintro ⟨ql, hql, hex, rfl⟩
                        have hl₀ : (⟨ql.var, ql.sign, canonAnnot Φ.qprefix ql.var ξL⟩ : IRLit) ∈ dL :=
                          (hiffL _).mpr ⟨ql, hql, hex, rfl⟩
                        refine List.mem_map.mpr ⟨_, hl₀, ?_⟩
                        dsimp only [irInstLit, irInstAnnot]
                        rw [canonAnnot_inst_of_subUniv Φ.wf_prefix fun u b hu _ h => hsubξL u b hu h]
                    have hdR'_iff : ∀ l : IRLit, l ∈ dR' ↔
                        ∃ ql ∈ cR, isExistVar Φ.qprefix ql.var = true ∧
                          l = ⟨ql.var, ql.sign, canonAnnot Φ.qprefix ql.var ξc⟩ := by
                      intro l
                      constructor
                      · intro hl
                        rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
                        obtain ⟨ql, hql, hex, rfl⟩ := (hiffR l₀).mp hl₀
                        refine ⟨ql, hql, hex, ?_⟩
                        dsimp only [irInstLit, irInstAnnot]
                        rw [canonAnnot_inst_of_subUniv Φ.wf_prefix fun u b hu _ h => hsubξR u b hu h]
                      · rintro ⟨ql, hql, hex, rfl⟩
                        have hl₀ : (⟨ql.var, ql.sign, canonAnnot Φ.qprefix ql.var ξR⟩ : IRLit) ∈ dR :=
                          (hiffR _).mpr ⟨ql, hql, hex, rfl⟩
                        refine List.mem_map.mpr ⟨_, hl₀, ?_⟩
                        dsimp only [irInstLit, irInstAnnot]
                        rw [canonAnnot_inst_of_subUniv Φ.wf_prefix fun u b hu _ h => hsubξR u b hu h]
                    have hwf_dL' : irClauseWF Φ.qprefix dL' = true :=
                      irClauseWF_inst Φ.wf_prefix hwfL ξc
                    have hwf_dR' : irClauseWF Φ.qprefix dR' = true :=
                      irClauseWF_inst Φ.wf_prefix hwfR ξc
                    have hwf_dRes : irClauseWF Φ.qprefix dRes = true :=
                      irClauseWF_append (irClauseWF_filter hwf_dL' _) (irClauseWF_filter hwf_dR' _)
                    have hpPos_mem : pPos ∈ dL' := (hdL'_iff pPos).mpr ⟨⟨piv, true⟩, hmL_q, hpiv_ex, rfl⟩
                    have hpNeg_mem : pNeg ∈ dR' := (hdR'_iff pNeg).mpr ⟨⟨piv, false⟩, hmR_q, hpiv_ex, rfl⟩
                    have hsInstL_val : sInstL.isValid Φ (ir0.map IRStep.clause) = true := by
                      have hiL' : getElem? (ir0.map IRStep.clause) mL = some dL := by
                        dsimp only [dL]; rw [List.getElem?_map, List.getElem?_eq_getElem hmL]; rfl
                      simp [sInstL, IRStep.isValid, hwf_dL', hiL', irClauseEq_refl, dL']
                    have hsInstR_val : sInstR.isValid Φ (ir0.map IRStep.clause ++ [sInstL.clause]) = true := by
                      have hiR' : getElem? (ir0.map IRStep.clause ++ [sInstL.clause]) mR = some dR := by
                        dsimp only [dR]
                        rw [List.getElem?_append_left (by simp [hmR]), List.getElem?_map,
                          List.getElem?_eq_getElem hmR]; rfl
                      simp [sInstR, IRStep.isValid, hwf_dR', hiR', irClauseEq_refl, dR']
                    have hsRes_val : sRes.isValid Φ
                        ((ir0.map IRStep.clause ++ [sInstL.clause]) ++ [sInstR.clause]) = true := by
                      have hτ_id : τ = canonAnnot Φ.qprefix piv τ :=
                        (canonAnnot_idem Φ.wf_prefix piv ξc).symm
                      have hi1 : getElem? ((ir0.map IRStep.clause ++ [sInstL.clause]) ++ [sInstR.clause])
                          ir0.length = some dL' := by
                        rw [List.getElem?_append_left (by simp),
                          List.getElem?_append_right (by simp), List.length_map, Nat.sub_self]; rfl
                      have hi2 : getElem? ((ir0.map IRStep.clause ++ [sInstL.clause]) ++ [sInstR.clause])
                          (ir0.length + 1) = some dR' := by
                        rw [List.getElem?_append_right (by simp), List.length_append, List.length_map,
                          List.length_cons, List.length_nil, Nat.sub_self]; rfl
                      dsimp only [sRes, IRStep.isValid]
                      rw [hi1, hi2]
                      simp [hpiv_ex, ← hτ_id, hwf_dRes, hpPos_mem, hpNeg_mem, irClauseEq_refl, dRes, pPos, pNeg]
                    have hir0' : irStepsValid Φ [] (ir0 ++ [sInstL, sInstR, sRes]) = true := by
                      refine irStepsValid_append hir0 ?_
                      simp only [List.nil_append, irStepsValid, hsInstL_val, hsInstR_val, hsRes_val,
                        Bool.and_true]
                    have hlen0' : (map0 ++ [ir0.length + 2]).length = (prevQ ++ [c]).length := by
                      simp [hlen0]
                    have hinv0' : ∀ (j : Nat) (hj : j < (prevQ ++ [c]).length),
                        ∃ m < (ir0 ++ [sInstL, sInstR, sRes]).length,
                          getElem? (map0 ++ [ir0.length + 2]) j = some m ∧
                        let cQ := getElem (prevQ ++ [c]) j hj
                        let d := ((getElem? (ir0 ++ [sInstL, sInstR, sRes]) m).map IRStep.clause).getD []
                        irClauseWF Φ.qprefix d = true ∧
                        isNonTaut cQ = true ∧
                        ∃ ξ, univLitsFalsifying Φ.qprefix cQ = some ξ ∧
                          ∀ l : IRLit, l ∈ d ↔
                            ∃ ql ∈ cQ, isExistVar Φ.qprefix ql.var = true ∧
                              l = ⟨ql.var, ql.sign, canonAnnot Φ.qprefix ql.var ξ⟩ := by
                      intro j hj
                      by_cases hj_lt : j < prevQ.length
                      · obtain ⟨m', hm', hm'_eq, hwf', hnt', ξ', hξ', hiff'⟩ := hinv0 j hj_lt
                        have hm'' : m' < (ir0 ++ [sInstL, sInstR, sRes]).length := by simp; omega
                        have hm_map : getElem? (map0 ++ [ir0.length + 2]) j = some m' := by
                          rw [List.getElem?_append_left (hlen0 ▸ hj_lt)]; exact hm'_eq
                        have hd_eq : ((getElem? (ir0 ++ [sInstL, sInstR, sRes]) m').map
                            IRStep.clause).getD [] = ((ir0[m']?).map IRStep.clause).getD [] := by
                          rw [List.getElem?_append_left hm']
                        have hprev_eq : getElem (prevQ ++ [c]) j hj = prevQ[j]'hj_lt :=
                          List.getElem_append_left hj_lt
                        refine ⟨m', hm'', hm_map, hd_eq ▸ hwf', hprev_eq ▸ hnt', ξ', hprev_eq ▸ hξ',
                          fun l => ?_⟩
                        rw [hd_eq, hprev_eq]; exact hiff' l
                      · have hj_eq : j = prevQ.length := by simp at hj; omega
                        subst hj_eq
                        have hm_map : getElem? (map0 ++ [ir0.length + 2]) prevQ.length =
                            some (ir0.length + 2) := by
                          rw [List.getElem?_append_right (by simp [hlen0]), hlen0, Nat.sub_self]; rfl
                        have hd_eq : ((getElem? (ir0 ++ [sInstL, sInstR, sRes])
                            (ir0.length + 2)).map IRStep.clause).getD [] = dRes := by
                          rw [List.getElem?_append_right (by omega),
                            show ir0.length + 2 - ir0.length = 2 by omega]; rfl
                        have hprev_eq : getElem (prevQ ++ [c]) prevQ.length hj = c := by simp
                        refine ⟨ir0.length + 2, by simp, hm_map, hd_eq ▸ hwf_dRes,
                          by rw [hprev_eq]; exact hnt, ξc, by rw [hprev_eq]; exact hξc, fun l => ?_⟩
                        rw [hd_eq, hprev_eq]
                        constructor
                        · intro hl
                          rcases List.mem_append.mp hl with hlL | hlR
                          · obtain ⟨hl_dL, hne_p⟩ := List.mem_filter.mp hlL
                            obtain ⟨ql, hql_cL, hql_ex, rfl⟩ := (hdL'_iff l).mp hl_dL
                            have hne_piv : ql ≠ ⟨piv, true⟩ := by
                              intro heq; subst heq; simp [pPos, τ] at hne_p
                            rcases Bool.or_eq_true_iff.mp ((List.all_eq_true.mp hsubL_q) ql hql_cL) with
                              heq | hmem_c
                            · exact absurd (of_decide_eq_true heq) hne_piv
                            · exact ⟨ql, of_decide_eq_true hmem_c, hql_ex, rfl⟩
                          · obtain ⟨hl_dR, hne_p⟩ := List.mem_filter.mp hlR
                            obtain ⟨ql, hql_cR, hql_ex, rfl⟩ := (hdR'_iff l).mp hl_dR
                            have hne_piv : ql ≠ ⟨piv, false⟩ := by
                              intro heq; subst heq; simp [pNeg, τ] at hne_p
                            rcases Bool.or_eq_true_iff.mp ((List.all_eq_true.mp hsubR_q) ql hql_cR) with
                              heq | hmem_c
                            · exact absurd (of_decide_eq_true heq) hne_piv
                            · exact ⟨ql, of_decide_eq_true hmem_c, hql_ex, rfl⟩
                        · rintro ⟨ql, hql_c, hql_ex, rfl⟩
                          have h1 := (List.all_eq_true.mp hc_q) ql hql_c
                          rcases Bool.or_eq_true_iff.mp h1 with hL_case | hR_case
                          · obtain ⟨hL_mem, hL_ne⟩ := Bool.and_eq_true_iff.mp hL_case
                            have hl_dL' : (⟨ql.var, ql.sign, canonAnnot Φ.qprefix ql.var ξc⟩ : IRLit) ∈ dL' :=
                              (hdL'_iff _).mpr ⟨ql, of_decide_eq_true hL_mem, hql_ex, rfl⟩
                            have hne_pPos : ((⟨ql.var, ql.sign, canonAnnot Φ.qprefix ql.var ξc⟩ : IRLit) !=
                                pPos) = true := by
                              rw [bne_iff_ne]
                              intro heq
                              apply of_decide_eq_true hL_ne
                              cases ql with | mk qv qs =>
                              have hv : qv = piv := congrArg IRLit.var heq
                              have hs : qs = true := congrArg IRLit.sign heq
                              subst hv hs; rfl
                            exact List.mem_append_left _ (List.mem_filter.mpr ⟨hl_dL', hne_pPos⟩)
                          · obtain ⟨hR_mem, hR_ne⟩ := Bool.and_eq_true_iff.mp hR_case
                            have hl_dR' : (⟨ql.var, ql.sign, canonAnnot Φ.qprefix ql.var ξc⟩ : IRLit) ∈ dR' :=
                              (hdR'_iff _).mpr ⟨ql, of_decide_eq_true hR_mem, hql_ex, rfl⟩
                            have hne_pNeg : ((⟨ql.var, ql.sign, canonAnnot Φ.qprefix ql.var ξc⟩ : IRLit) !=
                                pNeg) = true := by
                              rw [bne_iff_ne]
                              intro heq
                              apply of_decide_eq_true hR_ne
                              cases ql with | mk qv qs =>
                              have hv : qv = piv := congrArg IRLit.var heq
                              have hs : qs = false := congrArg IRLit.sign heq
                              subst hv hs; rfl
                            exact List.mem_append_right _ (List.mem_filter.mpr ⟨hl_dR', hne_pNeg⟩)
                    have hrec := ih (prevQ ++ [c]) (ir0 ++ [sInstL, sInstR, sRes]) (map0 ++ [ir0.length + 2])
                      (by simpa [QBFResStep.clause] using hrest_val) hir0' hlen0' hinv0'
                    rcases htr : translateQResAcc Φ rest
                        (ir0 ++ [sInstL, sInstR, sRes], map0 ++ [ir0.length + 2]) with ⟨ir1, map1⟩
                    rw [htr] at hrec
                    obtain ⟨hir1, hle1, hmap1, hinv1⟩ := hrec
                    refine ⟨hir1, by simp only [List.length_append, List.length_cons, List.length_nil] at hle1 ⊢; omega,
                      by simp only [hmap1, List.length_append, List.length_cons, List.length_nil]; omega,
                      fun j hj => ?_⟩
                    have hj' : j < (prevQ ++ [c]).length + rest.length := by
                      simp only [List.length_append, List.length_cons, List.length_nil] at *; omega
                    simpa only [List.map_cons, QBFResStep.clause, List.append_assoc, List.singleton_append,
                      Option.getD] using hinv1 j hj'
  have hrun := hsteps_gen π.steps [] [] [] π.valid rfl rfl (fun _ hj => by cases hj)
  rcases htr : translateQResAcc Φ π.steps ([], []) with ⟨ir1, map1⟩
  rw [htr] at hrun
  obtain ⟨hir1, hle1, _, hinv1⟩ := hrun
  have hpos_q : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  let lastIdx := π.steps.length - 1
  have hlast_lt : lastIdx < ([] : List QClause).length + π.steps.length := by
    simp only [List.length_nil, Nat.zero_add]; exact Nat.sub_lt hpos_q Nat.one_pos
  obtain ⟨mLast, hmLast_lt, _, _, _, _, _, hiffLast⟩ := hinv1 lastIdx hlast_lt
  have hlast_lt' : lastIdx < (([] : List QClause) ++ π.steps.map QBFResStep.clause).length := by
    simpa using hlast_lt
  have hlast_nil_q : getElem (([] : List QClause) ++ π.steps.map QBFResStep.clause) lastIdx hlast_lt' = [] := by
    simp only [List.nil_append, List.getElem_map]
    rw [← List.getLast_eq_getElem π.nonempty]
    exact π.last_nil
  have hdLast_nil : ((ir1[mLast]?).map IRStep.clause).getD [] = [] := by
    cases hdm : ((ir1[mLast]?).map IRStep.clause).getD [] with
    | nil => rfl
    | cons l ls =>
        exfalso
        obtain ⟨ql, hql, _⟩ := (hiffLast l).mp (by rw [hdm]; exact List.mem_cons_self)
        rw [hlast_nil_q] at hql
        cases hql
  let sFinal := IRStep.inst mLast [] []
  let stepsOut := ir1 ++ [sFinal]
  have hsFinal_val : sFinal.isValid Φ (ir1.map IRStep.clause) = true := by
    have hm_get : getElem? (ir1.map IRStep.clause) mLast = some [] := by
      rw [List.getElem?_map, List.getElem?_eq_getElem hmLast_lt]
      simpa [List.getElem?_eq_getElem hmLast_lt] using hdLast_nil
    simp [sFinal, IRStep.isValid, irClauseWF, hm_get, irClauseEq, irInstClause]
  have hvalidOut : irStepsValid Φ [] stepsOut = true :=
    irStepsValid_append hir1 (by simp [irStepsValid, hsFinal_val])
  have hneOut : stepsOut ≠ [] := by simp [stepsOut]
  have hlastOut : (stepsOut.getLast hneOut).clause = [] := by
    simp [stepsOut, sFinal, IRStep.clause]
  refine ⟨⟨stepsOut, hneOut, hvalidOut, hlastOut⟩, ?_⟩
  simp only [IRCalcProof.size, QResProof.size, stepsOut, List.length_append, List.length_cons,
    List.length_nil]
  simp only [List.length_nil, Nat.zero_add] at hle1
  omega


/-! ## Section 3: `IR(M)-calc` (`IRMCalcProof`) & Lattice `p`-Simulations -/

/-- Dualize a literal polarity (`pos ↔ neg`, `star ↦ star`), converting a universal literal
polarity in `LD-Q-Res` to its corresponding falsifying annotation polarity in `IR(M)-calc`. -/
def ldPolDual : LDPol → LDPol
  | .pos => .neg
  | .neg => .pos
  | .star => .star

/-- Convert a Boolean universal assignment polarity (`true` / `false`) to `LDPol` (`pos` / `neg`). -/
def ldPolOfBool (b : Bool) : LDPol :=
  if b then .pos else .neg

/-- An annotated existential literal `x^τ` in `IR(M)-calc`, where annotations `τ` may map
preceding universal variables to `0` (`.neg`), `1` (`.pos`), or `*` (`.star`). -/
structure IRMLit where
  -- Underlying existential variable index.
  var : Nat
  -- Literal sign (`true` = positive, `false` = negative).
  sign : Bool
  -- Canonical partial universal annotation over preceding universal variables.
  annot : List (Nat × LDPol)
  deriving DecidableEq, Repr, Inhabited

/-- A clause in `IR(M)-calc`, represented as a list of `IRMLit`s. -/
abbrev IRMClause := List IRMLit

/-- Partial lookup of universal variable `u` in an `IR(M)-calc` annotation `τ`. -/
def irmLookup (τ : List (Nat × LDPol)) (u : Nat) : Option LDPol :=
  (τ.find? (fun p => p.1 == u)).map Prod.snd

/-- Lift a Boolean partial universal assignment to `IR(M)-calc` annotation entries. -/
def irmBoolAnnot (τ : List (Nat × Bool)) : List (Nat × LDPol) :=
  τ.map fun (u, b) => (u, ldPolOfBool b)

/-- Canonicalize an `IR(M)-calc` annotation `τ` for existential variable `x` relative to prefix
`P`, keeping `(u, p)` in prefix order strictly for universal `u` with `levelOf P u < levelOf P x`. -/
def irmCanonAnnot (P : Prefix) (x : Nat) (τ : List (Nat × LDPol)) : List (Nat × LDPol) :=
  P.filterMap fun (q, u) =>
    if q == .univ && decide (levelOf P u < levelOf P x) then
      (irmLookup τ u).map (u, ·)
    else none

/-- Instantiate `IR(M)` annotation `τ` with a Boolean partial assignment `ξ` (`τ ◦ ξ`). -/
def irmInstAnnot (P : Prefix) (x : Nat) (τ : List (Nat × LDPol)) (ξ : List (Nat × Bool)) :
    List (Nat × LDPol) :=
  irmCanonAnnot P x (τ ++ irmBoolAnnot ξ)

/-- Apply Boolean partial universal instantiation `ξ` to a single `IRMLit`. -/
def irmInstLit (P : Prefix) (ξ : List (Nat × Bool)) (l : IRMLit) : IRMLit :=
  ⟨l.var, l.sign, irmInstAnnot P l.var l.annot ξ⟩

/-- Apply Boolean partial universal instantiation `ξ` across an `IRMClause`. -/
def irmInstClause (P : Prefix) (ξ : List (Nat × Bool)) (c : IRMClause) : IRMClause :=
  c.map (irmInstLit P ξ)

/-- Instantiate `IR(M)` annotation `τ` with a disjoint `IR(M)` annotation extension `σ` (`τ ◦ σ`)
for the resolution rule. -/
def irmInstAnnotLD (P : Prefix) (x : Nat) (τ σ : List (Nat × LDPol)) : List (Nat × LDPol) :=
  irmCanonAnnot P x (τ ++ σ)

/-- Apply `IR(M)` annotation extension `σ` to a single `IRMLit`. -/
def irmInstLitLD (P : Prefix) (σ : List (Nat × LDPol)) (l : IRMLit) : IRMLit :=
  ⟨l.var, l.sign, irmInstAnnotLD P l.var l.annot σ⟩

/-- Apply `IR(M)` annotation extension `σ` across an `IRMClause`. -/
def irmInstClauseLD (P : Prefix) (σ : List (Nat × LDPol)) (c : IRMClause) : IRMClause :=
  c.map (irmInstLitLD P σ)

/-- Pointwise merge of two same-domain `IR(M)` annotations `τ₁` and `τ₂` preceding `x`, combining
polarities via `mergeLDPol`. -/
def irmMergeAnnot (P : Prefix) (x : Nat) (τ₁ τ₂ : List (Nat × LDPol)) : List (Nat × LDPol) :=
  P.filterMap fun (q, u) =>
    if q == .univ && decide (levelOf P u < levelOf P x) then
      match irmLookup τ₁ u, irmLookup τ₂ u with
      | some p₁, some p₂ => some (u, mergeLDPol p₁ p₂)
      | _, _ => none
    else none

/-- Check that `τ₁` and `τ₂` are canonical for `x` and share the exact same domain. -/
def irmSameDomain (P : Prefix) (x : Nat) (τ₁ τ₂ : List (Nat × LDPol)) : Bool :=
  decide (τ₁ = irmCanonAnnot P x τ₁) &&
  decide (τ₂ = irmCanonAnnot P x τ₂) &&
  decide (τ₁.map Prod.fst = τ₂.map Prod.fst)

/-- Check the Beyersdorff–Chew–Janota `IR(M)-calc` resolution domain invariants for `(τ, ξ, σ)`:
`τ` is purely Boolean and canonical, `ξ, σ` are canonical, and `dom(τ), dom(ξ), dom(σ)` are
pairwise disjoint. -/
def irmResolveDomainsOK (P : Prefix) (v : Nat) (τ : List (Nat × Bool))
    (ξ σ : List (Nat × LDPol)) : Bool :=
  decide (τ = canonAnnot P v τ) &&
  decide (ξ = irmCanonAnnot P v ξ) &&
  decide (σ = irmCanonAnnot P v σ) &&
  τ.all (fun p => (irmLookup ξ p.1).isNone && (irmLookup σ p.1).isNone) &&
  ξ.all (fun p => (irmLookup σ p.1).isNone)

/-- Lift the existential literals of a raw matrix clause `raw` under Boolean universal assignment `ξ`
into `IR(M)-calc`. -/
def irmAxiomClause (P : Prefix) (raw : QClause) (ξ : List (Nat × Bool)) : IRMClause :=
  (raw.filter fun l => isExistVar P l.var).map fun l =>
    ⟨l.var, l.sign, irmCanonAnnot P l.var (irmBoolAnnot ξ)⟩

/-- Check extensional literal-set equality of two `IRMClause`s. -/
def irmClauseEq (c₁ c₂ : IRMClause) : Bool :=
  c₁.all (· ∈ c₂) && c₂.all (· ∈ c₁)

/-- Check that every literal `l ∈ c` is existential and carries a canonical `IR(M)` annotation. -/
def irmClauseWF (P : Prefix) (c : IRMClause) : Bool :=
  c.all fun l => isExistVar P l.var && decide (l.annot = irmCanonAnnot P l.var l.annot)

/-- Derivation steps in Beyersdorff–Chew–Janota `IR(M)-calc`. -/
inductive IRMStep where
  -- Introduce an axiom clause from `Φ.matrix` annotated by its falsifying universal literals.
  | axiomClause (raw : QClause) (c : IRMClause) : IRMStep
  -- Instantiate every literal of step `idx` with Boolean partial universal assignment `ξ`.
  | inst (idx : Nat) (ξ : List (Nat × Bool)) (c : IRMClause) : IRMStep
  -- Resolve step `iL` (`⟨v, true, τ ∪ ξ⟩`) and `iR` (`⟨v, false, τ ∪ σ⟩`) with `τ` Boolean and
  -- `dom(τ), dom(ξ), dom(σ)` pairwise disjoint.
  | resolve (v : Nat) (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol))
      (iL iR : Nat) (c : IRMClause) : IRMStep
  -- Merge same-domain literals `⟨v, s, τ₁⟩` and `⟨v, s, τ₂⟩` in step `idx` via `mergeLDPol`.
  | merge (idx : Nat) (v : Nat) (s : Bool) (τ₁ τ₂ : List (Nat × LDPol))
      (c : IRMClause) : IRMStep
  deriving DecidableEq, Repr

/-- Extract the derived `IRMClause` of a single `IRMStep`. -/
def IRMStep.clause : IRMStep → IRMClause
  | .axiomClause _ c => c
  | .inst _ _ c => c
  | .resolve _ _ _ _ _ _ c => c
  | .merge _ _ _ _ _ c => c

/-- Validate a single `IRMStep` against `Φ` and previously derived `IRMClause`s `prev`. -/
def IRMStep.isValid (Φ : PCNF) (prev : List IRMClause) : IRMStep → Bool
  | .axiomClause raw c =>
      decide (raw ∈ Φ.matrix) &&
      irmClauseWF Φ.qprefix c &&
      match univLitsFalsifying Φ.qprefix raw with
      | none => false
      | some ξ => irmClauseEq c (irmAxiomClause Φ.qprefix raw ξ)
  | .inst idx ξ c =>
      irmClauseWF Φ.qprefix c &&
      match prev[idx]? with
      | none => false
      | some c₀ => irmClauseEq c (irmInstClause Φ.qprefix ξ c₀)
  | .resolve v τ ξ σ iL iR c =>
      isExistVar Φ.qprefix v &&
      irmResolveDomainsOK Φ.qprefix v τ ξ σ &&
      irmClauseWF Φ.qprefix c &&
      match prev[iL]?, prev[iR]? with
      | some cL, some cR =>
          let τL := irmCanonAnnot Φ.qprefix v (irmBoolAnnot τ ++ ξ)
          let τR := irmCanonAnnot Φ.qprefix v (irmBoolAnnot τ ++ σ)
          let pL : IRMLit := ⟨v, true, τL⟩
          let pR : IRMLit := ⟨v, false, τR⟩
          decide (pL ∈ cL) &&
          decide (pR ∈ cR) &&
          irmClauseEq c
            (irmInstClauseLD Φ.qprefix σ (cL.filter (· != pL)) ++
             irmInstClauseLD Φ.qprefix ξ (cR.filter (· != pR)))
      | _, _ => false
  | .merge idx v s τ₁ τ₂ c =>
      isExistVar Φ.qprefix v &&
      irmSameDomain Φ.qprefix v τ₁ τ₂ &&
      irmClauseWF Φ.qprefix c &&
      match prev[idx]? with
      | none => false
      | some c₀ =>
          let p₁ : IRMLit := ⟨v, s, τ₁⟩
          let p₂ : IRMLit := ⟨v, s, τ₂⟩
          let pM : IRMLit := ⟨v, s, irmMergeAnnot Φ.qprefix v τ₁ τ₂⟩
          decide (p₁ ∈ c₀) &&
          decide (p₂ ∈ c₀) &&
          irmClauseEq c (c₀.filter (fun l => l != p₁ && l != p₂) ++ [pM])

/-- Sequentially validate a list of `IRMStep`s accumulating `prev`. -/
def irmStepsValid (Φ : PCNF) : List IRMClause → List IRMStep → Bool
  | _, [] => true
  | prev, s :: ss => s.isValid Φ prev && irmStepsValid Φ (prev ++ [s.clause]) ss

/-- **Beyersdorff–Chew–Janota `IR(M)-calc` Refutation Proof:**
`IR-calc` augmented with same-domain literal annotation merging (`*` polarities) on universal
variables. -/
structure IRMCalcProof (Φ : PCNF) where
  -- Ordered sequence of `IRMStep` derivations.
  steps : List IRMStep
  -- The derivation is nonempty.
  nonempty : steps ≠ []
  -- Every step is valid relative to `Φ` and all prior derived clauses.
  valid : irmStepsValid Φ [] steps = true
  -- The last step derives the empty clause `[]`.
  concludes_empty : (steps.getLast nonempty).clause = []

/-- Proof size (step count) of an `IRMCalcProof`. -/
def IRMCalcProof.size {Φ : PCNF} (π : IRMCalcProof Φ) : Nat :=
  π.steps.length

/-- Every `IRMCalcProof` has size at least `1`. -/
theorem IRMCalcProof.one_le_size {Φ : PCNF} (π : IRMCalcProof Φ) : 1 ≤ π.size :=
  List.length_pos_of_ne_nil π.nonempty

private theorem irmClauseEq_refl (c : IRMClause) : irmClauseEq c c = true := by
  dsimp only [irmClauseEq]
  rw [Bool.and_self, List.all_eq_true]
  intro l hl; exact decide_eq_true hl

private theorem irmLookup_append (τ₁ τ₂ : List (Nat × LDPol)) (u : Nat) :
    irmLookup (τ₁ ++ τ₂) u =
      match irmLookup τ₁ u with
      | some p => some p
      | none => irmLookup τ₂ u := by
  induction τ₁ with
  | nil => simp [irmLookup]
  | cons p ps ih =>
      rcases p with ⟨v, b⟩
      dsimp only [irmLookup, List.cons_append, List.find?]
      by_cases hvu : v = u
      · simp [beq_iff_eq.mpr hvu]
      · simp only [beq_false_of_ne hvu]
        exact ih

private theorem irmLookup_irmBoolAnnot (τ : List (Nat × Bool)) (u : Nat) :
    irmLookup (irmBoolAnnot τ) u = (irLookup τ u).map ldPolOfBool := by
  induction τ with
  | nil => simp [irmLookup, irLookup, irmBoolAnnot]
  | cons p ps ih =>
      rcases p with ⟨v, b⟩
      by_cases hvu : v = u
      · simp [irmLookup, irLookup, irmBoolAnnot, beq_iff_eq.mpr hvu]
      · dsimp only [irmLookup, irLookup, irmBoolAnnot] at ih ⊢
        simp only [List.map_cons, List.find?, beq_false_of_ne hvu]
        exact ih

private theorem irmBoolAnnot_append (τ₁ τ₂ : List (Nat × Bool)) :
    irmBoolAnnot (τ₁ ++ τ₂) = irmBoolAnnot τ₁ ++ irmBoolAnnot τ₂ :=
  List.map_append

private theorem irmCanonAnnot_irmBoolAnnot (P : Prefix) (x : Nat) (τ : List (Nat × Bool)) :
    irmCanonAnnot P x (irmBoolAnnot τ) = irmBoolAnnot (canonAnnot P x τ) := by
  dsimp only [irmCanonAnnot, canonAnnot, irmBoolAnnot]
  suffices hgen : ∀ (P' : Prefix),
      P'.filterMap (fun (q, u) =>
        if q == .univ && decide (levelOf P u < levelOf P x) then (irmLookup (irmBoolAnnot τ) u).map (u, ·)
        else none) =
      (P'.filterMap (fun (q, u) =>
        if q == .univ && decide (levelOf P u < levelOf P x) then (irLookup τ u).map (u, ·)
        else none)).map (fun (u, b) => (u, ldPolOfBool b)) from hgen P
  intro P'
  induction P' with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨q, u⟩
      dsimp only [List.filterMap]
      by_cases hc : q == .univ && decide (levelOf P u < levelOf P x)
      · simp only [hc, ↓reduceIte]
        rw [irmLookup_irmBoolAnnot]
        cases hlu : irLookup τ u with
        | none => rw [Option.map_none, Option.map_none]; exact ih
        | some b =>
            rw [Option.map_some, Option.map_some]
            exact congrArg ((u, ldPolOfBool b) :: ·) ih
      · have hcf : (q == .univ && decide (levelOf P u < levelOf P x)) = false := Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ↓reduceIte]
        exact ih

private theorem irmLookup_filterMap_prefix (P : Prefix) (hnd : (prefixVars P).Nodup)
    (p : Quant × Nat → Bool) (f : Quant × Nat → Option LDPol) (u : Nat) :
    irmLookup (P.filterMap fun qv => if p qv then (f qv).map (qv.2, ·) else none) u =
      match P.find? (fun qv => qv.2 == u) with
      | some qv => if p qv then f qv else none
      | none => none := by
  induction P with
  | nil => simp [irmLookup]
  | cons hd rest ih =>
      obtain ⟨hnotin, hrest_nd⟩ := List.nodup_cons.mp hnd
      rcases hd with ⟨q, w⟩
      dsimp only [prefixVars, List.map_cons] at hnotin hrest_nd
      dsimp only [List.filterMap, List.find?]
      by_cases hwu : w = u
      · subst hwu
        simp only [beq_self_eq_true]
        by_cases hp : p (q, w)
        · simp only [hp, ↓reduceIte]
          cases hf : f (q, w) with
          | none =>
              simp only [Option.map_none]
              rw [ih hrest_nd]
              have hfind_none : rest.find? (fun qv => qv.2 == w) = none := by
                rw [List.find?_eq_none]
                intro ⟨q', w'⟩ hmem hbeq
                exact hnotin ((beq_iff_eq.mp hbeq) ▸ List.mem_map.mpr ⟨(q', w'), hmem, rfl⟩)
              rw [hfind_none]
          | some b =>
              simp [Option.map, irmLookup]
        · simp only [hp, Bool.false_eq_true, ↓reduceIte]
          rw [ih hrest_nd]
          have hfind_none : rest.find? (fun qv => qv.2 == w) = none := by
            rw [List.find?_eq_none]
            intro ⟨q', w'⟩ hmem hbeq
            exact hnotin ((beq_iff_eq.mp hbeq) ▸ List.mem_map.mpr ⟨(q', w'), hmem, rfl⟩)
          rw [hfind_none]
      · have hne : (w == u) = false := beq_false_of_ne hwu
        simp only [hne]
        by_cases hp : p (q, w)
        · simp only [hp, ↓reduceIte]
          cases hf : f (q, w) with
          | none => exact ih hrest_nd
          | some b =>
              dsimp only [Option.map, irmLookup, List.find?] at ih ⊢
              simp only [hne]
              exact ih hrest_nd
        · simp only [hp, Bool.false_eq_true, ↓reduceIte]
          exact ih hrest_nd

private theorem irmLookup_irmCanonAnnot {P : Prefix} (hnd : (prefixVars P).Nodup)
    (x : Nat) (τ : List (Nat × LDPol)) (u : Nat) :
    irmLookup (irmCanonAnnot P x τ) u =
      if isUnivVar P u && decide (levelOf P u < levelOf P x) then irmLookup τ u else none := by
  dsimp only [irmCanonAnnot]
  have hconv : (fun (q, u) => if q == .univ && decide (levelOf P u < levelOf P x) then
      (irmLookup τ u).map (u, ·) else none) =
      (fun qv : Quant × Nat => if qv.1 == .univ && decide (levelOf P qv.2 < levelOf P x) then
      (irmLookup τ qv.2).map (qv.2, ·) else none) := by
    funext ⟨q, u⟩; rfl
  rw [hconv, irmLookup_filterMap_prefix P hnd]
  by_cases hu : isUnivVar P u && decide (levelOf P u < levelOf P x)
  · obtain ⟨huv, hlt⟩ := Bool.and_eq_true_iff.mp hu
    have hex : ∃ p ∈ P, (p.2 == u) = true := by
      simp only [isUnivVar] at huv
      cases hq : quantOf P u with
      | none => rw [hq] at huv; cases huv
      | some q =>
          rcases List.mem_map.mp (mem_vars_of_quantOf_eq_some hq) with ⟨p, hp, rfl⟩
          exact ⟨p, hp, beq_self_eq_true _⟩
    obtain ⟨⟨q', w'⟩, hf⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
    have hwu : ((q', w').2 == u) = true :=
      List.find?_some (p := fun (x : Quant × Nat) => x.2 == u) hf
    have hw' : w' = u := beq_iff_eq.mp hwu
    subst hw'
    have hq'' := quantOf_of_mem_prefix hnd (List.mem_of_find?_eq_some hf)
    have hqu : quantOf P w' = some .univ := by
      simp only [isUnivVar] at huv
      cases hq : quantOf P w' with
      | none => rw [hq] at huv; cases huv
      | some q => cases q <;> simp_all
    rw [hqu] at hq''
    injection hq'' with hq_u
    subst hq_u
    rw [hf]
    simp only [beq_self_eq_true, huv, hlt, Bool.and_self, ↓reduceIte]
  · simp only [hu, Bool.false_eq_true, ↓reduceIte]
    cases hf : P.find? (fun qv => qv.2 == u) with
    | none => rfl
    | some qv =>
        rcases qv with ⟨q', w'⟩
        have hwu : ((q', w').2 == u) = true :=
          List.find?_some (p := fun (x : Quant × Nat) => x.2 == u) hf
        have hw' : w' = u := beq_iff_eq.mp hwu
        subst hw'
        have hq'' := quantOf_of_mem_prefix hnd (List.mem_of_find?_eq_some hf)
        cases hcond : (q' == .univ && decide (levelOf P w' < levelOf P x)) with
        | false => simp [hcond]
        | true =>
            obtain ⟨hq', hlt⟩ := Bool.and_eq_true_iff.mp hcond
            have huv : isUnivVar P w' = true := by simp [isUnivVar, hq'', hq']
            have hu' : (isUnivVar P w' && decide (levelOf P w' < levelOf P x)) = true :=
              Bool.and_eq_true_iff.mpr ⟨huv, hlt⟩
            exact False.elim (hu hu')

private theorem irmCanonAnnot_eq_of_pointwise {P : Prefix} (hnd : (prefixVars P).Nodup)
    {x : Nat} {τ₁ τ₂ : List (Nat × LDPol)}
    (hpt : ∀ u, isUnivVar P u = true → levelOf P u < levelOf P x → irmLookup τ₁ u = irmLookup τ₂ u) :
    irmCanonAnnot P x τ₁ = irmCanonAnnot P x τ₂ := by
  dsimp only [irmCanonAnnot]
  have hgen : ∀ (P' : Prefix), (∀ q u, (q, u) ∈ P' → quantOf P u = some q) →
      P'.filterMap (fun (q, u) =>
        if q == .univ && decide (levelOf P u < levelOf P x) then (irmLookup τ₁ u).map (u, ·)
        else none) =
      P'.filterMap (fun (q, u) =>
        if q == .univ && decide (levelOf P u < levelOf P x) then (irmLookup τ₂ u).map (u, ·)
        else none) := by
    intro P' hsub
    induction P' with
    | nil => rfl
    | cons hd tl ih =>
        rcases hd with ⟨q, u⟩
        have hqu := hsub q u List.mem_cons_self
        have htl := ih fun q' u' hm => hsub q' u' (List.mem_cons_of_mem _ hm)
        dsimp only [List.filterMap]
        by_cases hc : q == .univ && decide (levelOf P u < levelOf P x)
        · obtain ⟨hq, hlt⟩ := Bool.and_eq_true_iff.mp hc
          have hqu' : isUnivVar P u = true := by simp [isUnivVar, hqu, hq]
          simp only [hc, ↓reduceIte, hpt u hqu' (of_decide_eq_true hlt)]
          cases irmLookup τ₂ u with
          | none => rw [Option.map_none]; exact htl
          | some p => rw [Option.map_some]; exact congrArg ((u, p) :: ·) htl
        · have hcf : (q == .univ && decide (levelOf P u < levelOf P x)) = false :=
            Bool.eq_false_iff.mpr hc
          simp only [hcf, Bool.false_eq_true, ↓reduceIte]
          exact htl
  exact hgen P fun q u hmem => quantOf_of_mem_prefix hnd hmem

private theorem irmCanonAnnot_idem {P : Prefix} (hnd : (prefixVars P).Nodup)
    (x : Nat) (τ : List (Nat × LDPol)) :
    irmCanonAnnot P x (irmCanonAnnot P x τ) = irmCanonAnnot P x τ := by
  refine irmCanonAnnot_eq_of_pointwise hnd fun u hu hlt => ?_
  rw [irmLookup_irmCanonAnnot hnd]
  simp [hu, hlt]

private def irmLiftLit (l : IRLit) : IRMLit :=
  ⟨l.var, l.sign, irmBoolAnnot l.annot⟩

private theorem irmLiftLit_inj {l₁ l₂ : IRLit} (h : irmLiftLit l₁ = irmLiftLit l₂) : l₁ = l₂ := by
  cases l₁ with | mk v₁ s₁ a₁ =>
  cases l₂ with | mk v₂ s₂ a₂ =>
  dsimp [irmLiftLit] at h
  have hv : v₁ = v₂ := congrArg IRMLit.var h
  have hs : s₁ = s₂ := congrArg IRMLit.sign h
  have ha : irmBoolAnnot a₁ = irmBoolAnnot a₂ := congrArg IRMLit.annot h
  subst hv hs
  have ha' : a₁ = a₂ := by
    refine List.map_injective_iff.mpr ?_ ha
    intro ⟨u₁, b₁⟩ ⟨u₂, b₂⟩ hpair
    dsimp at hpair
    injection hpair with hu hb
    subst hu
    cases b₁ <;> cases b₂ <;> simp_all [ldPolOfBool]
  subst ha'
  rfl

private def irmLiftClause (c : IRClause) : IRMClause :=
  c.map irmLiftLit

private def translateIRToIRMStep : IRStep → IRMStep
  | .axiomClause raw c => .axiomClause raw (irmLiftClause c)
  | .inst idx ξ c => .inst idx ξ (irmLiftClause c)
  | .resolve v τ iL iR c => .resolve v τ [] [] iL iR (irmLiftClause c)

private theorem irmStepsValid_append {Φ : PCNF} {prev : List IRMClause}
    {s₁ s₂ : List IRMStep}
    (h1 : irmStepsValid Φ prev s₁ = true)
    (h2 : irmStepsValid Φ (prev ++ s₁.map IRMStep.clause) s₂ = true) :
    irmStepsValid Φ prev (s₁ ++ s₂) = true := by
  induction s₁ generalizing prev with
  | nil => simpa using h2
  | cons s ss ih =>
      dsimp only [List.cons_append, irmStepsValid] at h1 ⊢
      obtain ⟨hs, hss⟩ := Bool.and_eq_true_iff.mp h1
      refine Bool.and_eq_true_iff.mpr ⟨hs, ih hss ?_⟩
      simpa [List.append_assoc] using h2

private theorem irmClauseWF_lift {P : Prefix} {c : IRClause} (hwf : irClauseWF P c = true) :
    irmClauseWF P (irmLiftClause c) = true := by
  rw [irmClauseWF, List.all_eq_true]
  intro l hl
  rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
  have h0 := (List.all_eq_true.mp hwf) l₀ hl₀
  obtain ⟨hex, hcan⟩ := Bool.and_eq_true_iff.mp h0
  refine Bool.and_eq_true_iff.mpr ⟨hex, decide_eq_true ?_⟩
  dsimp [irmLiftLit]
  rw [irmCanonAnnot_irmBoolAnnot, ← of_decide_eq_true hcan]

private theorem irmClauseEq_lift {c₁ c₂ : IRClause} (heq : irClauseEq c₁ c₂ = true) :
    irmClauseEq (irmLiftClause c₁) (irmLiftClause c₂) = true := by
  obtain ⟨hc1, hc2⟩ := Bool.and_eq_true_iff.mp heq
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr fun l hl => ?_,
    List.all_eq_true.mpr fun l hl => ?_⟩
  · rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
    exact decide_eq_true (List.mem_map.mpr ⟨l₀, of_decide_eq_true ((List.all_eq_true.mp hc1) l₀ hl₀), rfl⟩)
  · rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
    exact decide_eq_true (List.mem_map.mpr ⟨l₀, of_decide_eq_true ((List.all_eq_true.mp hc2) l₀ hl₀), rfl⟩)

private theorem irmLiftClause_filter_ne (c : IRClause) (p : IRLit) :
    (irmLiftClause c).filter (· != irmLiftLit p) = irmLiftClause (c.filter (· != p)) := by
  induction c with
  | nil => rfl
  | cons a cs ih =>
      change (irmLiftLit a :: irmLiftClause cs).filter (· != irmLiftLit p) =
        irmLiftClause ((a :: cs).filter (· != p))
      rw [List.filter_cons, List.filter_cons]
      by_cases ha : a = p
      · subst ha
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact ih
      · have hne1 : (a != p) = true := bne_iff_ne.mpr ha
        have hne2 : (irmLiftLit a != irmLiftLit p) = true :=
          bne_iff_ne.mpr fun heq => ha (irmLiftLit_inj heq)
        simp only [hne1, hne2, ↓reduceIte]
        exact congrArg (irmLiftLit a :: ·) ih

private theorem irmInstClauseLD_nil_of_wf {P : Prefix} {c : IRClause} (hwf : irClauseWF P c = true) :
    irmInstClauseLD P [] (irmLiftClause c) = irmLiftClause c := by
  dsimp only [irmInstClauseLD, irmLiftClause]
  rw [List.map_map]
  refine List.map_congr_left fun l hl => ?_
  have hcan := of_decide_eq_true (Bool.and_eq_true_iff.mp ((List.all_eq_true.mp hwf) l hl)).2
  dsimp [Function.comp, irmInstLitLD, irmInstAnnotLD, irmLiftLit]
  rw [List.append_nil, irmCanonAnnot_irmBoolAnnot, ← hcan]

/-- **Polynomial `p`-Simulation (`IR-calc ≤_p IR(M)-calc`):**
Every `IRCalcProof Φ` translates step-for-step (`π'.size = π.size`) into an `IRMCalcProof Φ`. -/
theorem irmCalc_p_simulates_irCalc {Φ : PCNF} (π : IRCalcProof Φ) :
    ∃ π' : IRMCalcProof Φ, π'.size = π.size := by
  have hsteps_gen : ∀ (ss : List IRStep) (prev : List IRClause),
      (∀ c₀ ∈ prev, irClauseWF Φ.qprefix c₀ = true) →
      irStepsValid Φ prev ss = true →
      irmStepsValid Φ (prev.map irmLiftClause) (ss.map translateIRToIRMStep) = true := by
    intro ss
    induction ss with
    | nil => intro prev _ _; rfl
    | cons s rest ih =>
        intro prev hprev_wf hval
        simp only [irStepsValid, Bool.and_eq_true] at hval
        obtain ⟨hs, hrest⟩ := hval
        simp only [List.map_cons, irmStepsValid, Bool.and_eq_true]
        have hs_wf : irClauseWF Φ.qprefix s.clause = true := by
          cases s with
          | axiomClause raw c =>
              simp only [IRStep.isValid, Bool.and_eq_true] at hs; exact hs.1.2
          | inst idx ξ c =>
              simp only [IRStep.isValid, Bool.and_eq_true] at hs; exact hs.1
          | resolve v τ iL iR c =>
              simp only [IRStep.isValid, Bool.and_eq_true] at hs; exact hs.1.2
        have hprev_wf' : ∀ c₀ ∈ prev ++ [s.clause], irClauseWF Φ.qprefix c₀ = true := by
          intro c₀ hc₀
          rcases List.mem_append.mp hc₀ with hm | hm
          · exact hprev_wf c₀ hm
          · simp only [List.mem_singleton] at hm; rw [hm]; exact hs_wf
        refine ⟨?_, ?_⟩
        · cases s with
          | axiomClause raw c =>
              simp only [IRStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
              obtain ⟨⟨hraw, hwf⟩, hξ⟩ := hs
              cases hu : univLitsFalsifying Φ.qprefix raw with
              | none => rw [hu] at hξ; cases hξ
              | some ξ =>
                  rw [hu] at hξ
                  have hax_eq : irmAxiomClause Φ.qprefix raw ξ = irmLiftClause (irAxiomClause Φ.qprefix raw ξ) := by
                    simp [irmAxiomClause, irAxiomClause, irmLiftClause, irmLiftLit,
                      irmCanonAnnot_irmBoolAnnot, List.map_map, Function.comp]
                  have heq' : irmClauseEq (irmLiftClause c) (irmAxiomClause Φ.qprefix raw ξ) = true := by
                    rw [hax_eq]; exact irmClauseEq_lift hξ
                  simp [translateIRToIRMStep, IRMStep.isValid, hraw, irmClauseWF_lift hwf, hu, heq']
          | inst idx ξ c =>
              simp only [IRStep.isValid, Bool.and_eq_true] at hs
              obtain ⟨hwf, hprev⟩ := hs
              cases hget : prev[idx]? with
              | none => rw [hget] at hprev; cases hprev
              | some c₀ =>
                  rw [hget] at hprev
                  have hinst_eq : irmInstClause Φ.qprefix ξ (irmLiftClause c₀) =
                      irmLiftClause (irInstClause Φ.qprefix ξ c₀) := by
                    dsimp only [irmInstClause, irInstClause, irmLiftClause]
                    rw [List.map_map, List.map_map]
                    refine List.map_congr_left fun l₀ _ => ?_
                    dsimp [Function.comp, irmLiftLit, irmInstLit, irInstLit, irmInstAnnot, irInstAnnot]
                    rw [← irmBoolAnnot_append, irmCanonAnnot_irmBoolAnnot]
                  have heq' : irmClauseEq (irmLiftClause c)
                      (irmInstClause Φ.qprefix ξ (irmLiftClause c₀)) = true := by
                    rw [hinst_eq]; exact irmClauseEq_lift hprev
                  have hget' : getElem? (prev.map irmLiftClause) idx = some (irmLiftClause c₀) := by
                    rw [List.getElem?_map, hget]; rfl
                  simp [translateIRToIRMStep, IRMStep.isValid, irmClauseWF_lift hwf, hget', heq']
          | resolve v τ iL iR c =>
              simp only [IRStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
              obtain ⟨⟨⟨hex, hcanτ⟩, hwf⟩, hparents⟩ := hs
              cases hL : prev[iL]? with
              | none => rw [hL] at hparents; cases hparents
              | some cL =>
                  cases hR : prev[iR]? with
                  | none => rw [hL, hR] at hparents; cases hparents
                  | some cR =>
                      rw [hL, hR] at hparents
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hparents
                      obtain ⟨⟨hpL, hpR⟩, heqc⟩ := hparents
                      have hdom : irmResolveDomainsOK Φ.qprefix v τ [] [] = true := by
                        have hnil : irmCanonAnnot Φ.qprefix v [] = [] := by
                          dsimp [irmCanonAnnot, irmLookup]; induction Φ.qprefix <;> simp [*]
                        simp [irmResolveDomainsOK, ← hcanτ, hnil, irmLookup]
                      have hτ_eq : irmCanonAnnot Φ.qprefix v (irmBoolAnnot τ ++ []) = irmBoolAnnot τ := by
                        rw [List.append_nil, irmCanonAnnot_irmBoolAnnot, ← hcanτ]
                      have hL' : getElem? (prev.map irmLiftClause) iL = some (irmLiftClause cL) := by
                        rw [List.getElem?_map, hL]; rfl
                      have hR' : getElem? (prev.map irmLiftClause) iR = some (irmLiftClause cR) := by
                        rw [List.getElem?_map, hR]; rfl
                      have hpL' : irmLiftLit ⟨v, true, τ⟩ ∈ irmLiftClause cL :=
                        List.mem_map.mpr ⟨⟨v, true, τ⟩, hpL, rfl⟩
                      have hpR' : irmLiftLit ⟨v, false, τ⟩ ∈ irmLiftClause cR :=
                        List.mem_map.mpr ⟨⟨v, false, τ⟩, hpR, rfl⟩
                      have hwfL : irClauseWF Φ.qprefix cL = true :=
                        hprev_wf cL (List.mem_of_getElem? hL)
                      have hwfR : irClauseWF Φ.qprefix cR = true :=
                        hprev_wf cR (List.mem_of_getElem? hR)
                      have hres_eq : (irmInstClauseLD Φ.qprefix []
                            ((irmLiftClause cL).filter (· != irmLiftLit ⟨v, true, τ⟩)) ++
                          irmInstClauseLD Φ.qprefix []
                            ((irmLiftClause cR).filter (· != irmLiftLit ⟨v, false, τ⟩))) =
                          irmLiftClause (cL.filter (· != ⟨v, true, τ⟩) ++
                            cR.filter (· != ⟨v, false, τ⟩)) := by
                        rw [irmLiftClause_filter_ne, irmLiftClause_filter_ne]
                        have hwfLf : irClauseWF Φ.qprefix (cL.filter (· != ⟨v, true, τ⟩)) = true :=
                          irClauseWF_filter hwfL _
                        have hwfRf : irClauseWF Φ.qprefix (cR.filter (· != ⟨v, false, τ⟩)) = true :=
                          irClauseWF_filter hwfR _
                        rw [irmInstClauseLD_nil_of_wf hwfLf, irmInstClauseLD_nil_of_wf hwfRf]
                        exact List.map_append.symm
                      have heq' : irmClauseEq (irmLiftClause c)
                          (irmInstClauseLD Φ.qprefix []
                            ((irmLiftClause cL).filter (· != irmLiftLit ⟨v, true, τ⟩)) ++
                           irmInstClauseLD Φ.qprefix []
                            ((irmLiftClause cR).filter (· != irmLiftLit ⟨v, false, τ⟩))) = true := by
                        rw [hres_eq]; exact irmClauseEq_lift heqc
                      dsimp only [translateIRToIRMStep, IRMStep.isValid]
                      rw [hL', hR']
                      dsimp only [irmLiftLit] at hpL' hpR' heq'
                      simp only [hex, hdom, irmClauseWF_lift hwf, hτ_eq, decide_eq_true hpL',
                        decide_eq_true hpR', heq', Bool.and_self]
        · have hcl : (translateIRToIRMStep s).clause = irmLiftClause s.clause := by
            cases s <;> rfl
          simpa [List.map_append, hcl] using
            ih (prev ++ [s.clause]) hprev_wf' hrest
  let stepsOut := π.steps.map translateIRToIRMStep
  have hvalidOut : irmStepsValid Φ [] stepsOut = true :=
    hsteps_gen π.steps [] (fun _ h => by cases h) π.valid
  have hneOut : stepsOut ≠ [] := by
    intro h; apply π.nonempty; exact List.map_eq_nil_iff.mp h
  have hlastOut : (stepsOut.getLast hneOut).clause = [] := by
    have hl : (π.steps.getLast π.nonempty).clause = [] := π.concludes_empty
    have hget : stepsOut.getLast hneOut = translateIRToIRMStep (π.steps.getLast π.nonempty) := by
      simp [stepsOut, List.getLast_map]
    rw [hget]
    cases hls : π.steps.getLast π.nonempty with
    | axiomClause _ c =>
        rw [hls] at hl; dsimp [IRStep.clause] at hl; subst hl; rfl
    | inst _ _ c =>
        rw [hls] at hl; dsimp [IRStep.clause] at hl; subst hl; rfl
    | resolve _ _ _ _ c =>
        rw [hls] at hl; dsimp [IRStep.clause] at hl; subst hl; rfl
  exact ⟨⟨stepsOut, hneOut, hvalidOut, hlastOut⟩, by simp [IRMCalcProof.size, IRCalcProof.size, stepsOut]⟩
