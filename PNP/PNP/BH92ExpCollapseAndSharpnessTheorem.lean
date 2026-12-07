/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BH92AdviceTournamentCore

/-!
# Buhrman–Homer (1992) Exponential-Hierarchy Collapse and Sharpness Theorems

This module completes the concrete `ExpOracleProg` self-verifying advice tournament
(`execProgStep_duelCandidatesProg`, `execProgStep_replayWithAdvProg`, `tournamentProg`,
`adviceTournament_in_EXPOracle`, `adviceTournament_in_EXP`) and proves the flagship theorems of
Harry Buhrman and Steven Homer (1992), *"Superpolynomial circuits, almost sparse oracles and the
exponential hierarchy"*, FSTTCS '92, LNCS Vol. 652, pp. 116–127 (`doi:10.1007/3-540-56287-7_99`):

1. **Flagship Theorem 1 (`buhrmanHomer92_expNP_in_expPoly_eq_exp`):**
   `EXP^{NP} ⊆ EXP/poly → EXP^{NP} = EXP`, together with its immediate corollaries for `P/poly`,
   `P^S` with sparse `S`, and `EXP^{S[poly]}` with sparse `S`.
2. **Flagship Theorem 2 (`buhrmanHomer92_expSigmaK_inductive_collapse` &
   `buhrmanHomer92_expSigmaK_full_collapse`):**
   For every `k ≥ 1`, `EXP^{Σ_k^P} ⊆ EXP/poly → EXP^{Σ_k^P} ⊆ EXP^{Σ_{k-1}^P}`, collapsing
   `EXP^{Σ_k^P}` all the way down to `EXP` by induction on `k`, together with the contrapositive
   superpolynomial-advice lower bound (`buhrmanHomer92_superpoly_advice_lb_contrapositive`).
3. **Flagship Theorem 3 (Sharpness & Kernel-Checked `decide` Witnesses):**
   - `exp_advice_captures_all_languages`: `EXP/exp` decides EVERY language `L : Word → Bool`,
     showing polynomial advice is the exact sharp threshold for collapse.
   - `unverified_duel_fooled_by_false_yes`: omitting witness verification allows a false-YES liar
     to defeat the truthful advice string in a pairwise duel.
   - `quadratic_advice_exceeds_linear_exp`: `∀ c, ∃ n, 2^(n^2) > 2^(c * n)`, separating
     `EXP = DTIME(2^{poly(n)})` from linear exponential time `E = DTIME(2^{O(n)})`.
   - Concrete 3-query adaptive oracle machine with 8 candidates (truthful, false-YES, false-NO,
     and partial-truth liars) verified by kernel `decide` across orderings and all `24`
     permutations of the verified survivors.
-/

namespace PNP.BH92

/-! ## Section 1: Concrete Tournament Subroutines & Full `ExpOracleProg` Compilation -/

/-- Query-index-aware variant of `execProgStep_replaceOracle_sim`: passes `q < B` to the
handler hypothesis whenever `q₀ + execCostStep simReply p regs q₀ ≤ B`. -/
private theorem execProgStep_replaceOracle_sim_q
    (R simReply : Nat → Word → Bool) (H : Nat → Nat → ExpOracleProg) (off B C : Nat)
    (Inv : Regs → Nat → Prop)
    (hInvFrame : ∀ regs₁ regs₂ q, (∀ r ≥ off, regs₁ r = regs₂ r) → Inv regs₁ q → Inv regs₂ q)
    (hH : ∀ dst src regs q rIdx,
      dst < off → src < off → Inv regs q → q < B → (regs src).length < B →
      let res := execProgStep R (H dst src) regs rIdx
      Inv res.1 (q + 1) ∧
      (∀ r < off, res.1 r = regUpdate regs dst [simReply q (regs src)] r) ∧
      res.2.1 ≤ C)
    (p : ExpOracleProg) (hp : p.maxReg ≤ off) (regs regs' : Regs) (q₀ rIdx₀ : Nat)
    (hInv : Inv regs' q₀) (hAgree : ∀ r < off, regs' r = regs r)
    (hCost : q₀ + execCostStep simReply p regs q₀ ≤ B) :
    let resSim := execProgStep simReply p regs q₀
    let resRep := execProgStep R (p.replaceOracle H) regs' rIdx₀
    Inv resRep.1 resSim.2.2 ∧ (∀ r < off, resRep.1 r = resSim.1 r) ∧
    resRep.2.1 ≤ resSim.2.1 * (C + 1) := by
  induction p generalizing regs regs' q₀ rIdx₀ with
  | skip =>
    exact ⟨hInv, hAgree, by simp [ExpOracleProg.replaceOracle, execProgStep]⟩
  | assign dst op =>
    simp only [ExpOracleProg.maxReg] at hp
    have hev := evalWordOp_congr op (fun r hr => hAgree r (by omega))
    have hwc := wordOpCost_congr op (fun r hr => hAgree r (by omega))
    simp only [ExpOracleProg.replaceOracle, execProgStep, hev, hwc]
    exact ⟨hInvFrame _ _ _ (fun r hr => by rw [regUpdate_other _ (by omega)]) hInv,
      fun r hr => by by_cases h : r = dst <;> simp [regUpdate, h, hAgree r hr],
      Nat.le_mul_of_pos_right _ (by omega)⟩
  | query dst src =>
    simp only [ExpOracleProg.maxReg] at hp; simp only [execCostStep, execProgStep] at hCost
    have hsrc := hAgree src (by omega)
    rcases hH dst src regs' q₀ rIdx₀ (by omega) (by omega) hInv (by omega) (by rw [hsrc]; omega)
      with ⟨hi', hlo, hc⟩
    simp only [ExpOracleProg.replaceOracle, execProgStep]; rw [hsrc] at hlo
    refine ⟨hi', fun r hr => by rw [hlo r hr]; by_cases h : r = dst <;> simp [regUpdate, h, hAgree r hr], ?_⟩
    have hm : 1 * (C + 1) ≤ ((regs src).length + 1) * (C + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  | seq p1 p2 ih1 ih2 =>
    simp only [ExpOracleProg.maxReg] at hp; simp only [execCostStep, execProgStep] at hCost
    have hq1 := execNextQStep_le_add_cost simReply p1 regs q₀
    simp only [execNextQStep, execCostStep] at hq1
    rcases ih1 (by omega) regs regs' q₀ rIdx₀ hInv hAgree (by simp [execCostStep]; omega)
      with ⟨hi1, hag1, hc1⟩
    rcases ih2 (by omega) _ _ _ _ hi1 hag1 (by simp [execCostStep]; omega)
      with ⟨hi2, hag2, hc2⟩
    exact ⟨hi2, hag2, by simp only [ExpOracleProg.replaceOracle, execProgStep]; rw [Nat.add_mul]; omega⟩
  | ite c t f iht ihf =>
    simp only [ExpOracleProg.maxReg] at hp; have hc : regs' c = regs c := hAgree c (by omega)
    simp only [execCostStep, execProgStep] at hCost
    simp only [ExpOracleProg.replaceOracle, execProgStep, hc]
    by_cases hb : wordToBool (regs c) = true
    · simp only [hb, ite_true] at hCost ⊢
      rcases iht (by omega) regs regs' q₀ rIdx₀ hInv hAgree (by simp [execCostStep]; omega)
        with ⟨hi', hag', hc'⟩
      exact ⟨hi', hag', by rw [Nat.add_mul]; omega⟩
    · simp only [hb, Bool.false_eq_true, ite_false] at hCost ⊢
      rcases ihf (by omega) regs regs' q₀ rIdx₀ hInv hAgree (by simp [execCostStep]; omega)
        with ⟨hi', hag', hc'⟩
      exact ⟨hi', hag', by rw [Nat.add_mul]; omega⟩
  | loop bReg body ih =>
    simp only [ExpOracleProg.maxReg] at hp; have hb : regs' bReg = regs bReg := hAgree bReg (by omega)
    simp only [execCostStep, execProgStep] at hCost
    simp only [ExpOracleProg.replaceOracle, execProgStep, hb]
    suffices hl : ∀ k r r' q ri, Inv r' q → (∀ i < off, r' i = r i) →
        q + (execLoop (execProgStep simReply body) k r q).2.1 ≤ B →
        let lS := execLoop (execProgStep simReply body) k r q
        let lR := execLoop (execProgStep R (body.replaceOracle H)) k r' ri
        Inv lR.1 lS.2.2 ∧ (∀ i < off, lR.1 i = lS.1 i) ∧ lR.2.1 ≤ lS.2.1 * (C + 1) by
      rcases hl (bitsToNat (regs bReg)) regs regs' q₀ rIdx₀ hInv hAgree (by omega) with ⟨hi', hag', hc'⟩
      refine ⟨hi', hag', ?_⟩
      have hbl : (regs bReg).length + 1 ≤ ((regs bReg).length + 1) * (C + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      have hmul : ((execLoop (execProgStep simReply body) (bitsToNat (regs bReg)) regs q₀).2.1 +
          (regs bReg).length + 1) * (C + 1) =
          (execLoop (execProgStep simReply body) (bitsToNat (regs bReg)) regs q₀).2.1 * (C + 1) +
          ((regs bReg).length + 1) * (C + 1) := by ring
      omega
    intro k; induction k with
    | zero => intro r r' q ri hI hA _; exact ⟨hI, hA, by simp [execLoop]⟩
    | succ k ihk =>
      intro r r' q ri hI hA hB'
      simp only [execLoop] at hB' ⊢
      have hq1 := execNextQStep_le_add_cost simReply body r q
      simp only [execNextQStep, execCostStep] at hq1
      rcases ih (by omega) r r' q ri hI hA (by simp [execCostStep]; omega) with ⟨hI1, hA1, hC1⟩
      rcases ihk _ _ _ _ hI1 hA1 (by omega) with ⟨hI2, hA2, hC2⟩
      exact ⟨hI2, hA2, by rw [Nat.add_mul]; omega⟩

/-- Relating `duelOutcomeStep` to the cutoff reply stream
`R_duel q _ = if q ≤ qStar then fA q else false` when `qStar` is the least disagreement `< B`. -/
private theorem duelOutcomeStep_iff_qStar (fA fB : Nat → Bool) (B qStar : Nat)
    (hLt : ∀ q < qStar, fA q = fB q)
    (hNe : qStar < B → fA qStar ≠ fB qStar)
    (p : ExpOracleProg) (regs : Regs) (q₀ : Nat)
    (hq₀ : q₀ ≤ qStar) (hCost : q₀ + execCostStep (fun q _ => fA q) p regs q₀ ≤ B) :
    let R_duel : Nat → Word → Bool := fun q _ => if q ≤ qStar then fA q else false
    match duelOutcomeStep fA fB p regs q₀ with
    | none => execProgStep R_duel p regs q₀ = execProgStep (fun q _ => fA q) p regs q₀ ∧
        (execProgStep R_duel p regs q₀).2.2 ≤ qStar
    | some b => qStar < (execProgStep R_duel p regs q₀).2.2 ∧ fA qStar = b := by
  induction p generalizing regs q₀ with
  | skip => simp [duelOutcomeStep, execProgStep, hq₀]
  | assign dst op => simp [duelOutcomeStep, execProgStep, hq₀]
  | query dst src =>
    simp only [execCostStep, execProgStep] at hCost
    simp only [duelOutcomeStep]
    by_cases hlt : q₀ < qStar
    · have heq := hLt q₀ hlt
      simp only [heq, beq_self_eq_true, ite_true, execProgStep, Nat.le_of_lt hlt]
      exact ⟨trivial, hlt⟩
    · have hEq : q₀ = qStar := by omega
      subst hEq
      have hne := hNe (by omega)
      have hbeq : (fA q₀ == fB q₀) = false := beq_false_of_ne hne
      simp only [hbeq, Bool.false_eq_true, ite_false, execProgStep, Nat.le_refl, ite_true]
      exact ⟨by omega, trivial⟩
  | seq p1 p2 ih1 ih2 =>
    simp only [execCostStep, execProgStep] at hCost
    have hq1_le := execNextQStep_le_add_cost (fun q _ => fA q) p1 regs q₀
    simp only [execNextQStep, execCostStep] at hq1_le
    have h1 := ih1 regs q₀ hq₀ (by simp [execCostStep]; omega)
    simp only [duelOutcomeStep, execProgStep]
    cases hd1 : duelOutcomeStep fA fB p1 regs q₀ with
    | some b =>
      rw [hd1] at h1
      have hmono := execNextQStep_ge (fun q _ => if q ≤ qStar then fA q else false) p2
        (execProgStep (fun q _ => if q ≤ qStar then fA q else false) p1 regs q₀).1
        (execProgStep (fun q _ => if q ≤ qStar then fA q else false) p1 regs q₀).2.2
      simp only [execNextQStep] at hmono
      exact ⟨by omega, h1.2⟩
    | none =>
      rw [hd1] at h1
      have h2 := ih2 (execProgStep (fun q _ => fA q) p1 regs q₀).1
        (execProgStep (fun q _ => fA q) p1 regs q₀).2.2 (by rw [← h1.1]; exact h1.2)
        (by simp [execCostStep]; omega)
      rw [h1.1]
      cases hd2 : duelOutcomeStep fA fB p2
          (execProgStep (fun q _ => fA q) p1 regs q₀).1
          (execProgStep (fun q _ => fA q) p1 regs q₀).2.2 with
      | none => rw [hd2] at h2; exact ⟨by rw [h2.1], h2.2⟩
      | some b => rw [hd2] at h2; exact h2
  | ite c t f iht ihf =>
    simp only [execCostStep, execProgStep] at hCost
    simp only [duelOutcomeStep, execProgStep]
    by_cases hb : wordToBool (regs c) = true
    · simp only [hb, ite_true] at hCost ⊢
      have ht := iht regs q₀ hq₀ (by simp [execCostStep]; omega)
      cases hd : duelOutcomeStep fA fB t regs q₀ with
      | none => rw [hd] at ht; exact ⟨by rw [ht.1], ht.2⟩
      | some b => rw [hd] at ht; exact ht
    · simp only [hb, Bool.false_eq_true, ite_false] at hCost ⊢
      have hf' := ihf regs q₀ hq₀ (by simp [execCostStep]; omega)
      cases hd : duelOutcomeStep fA fB f regs q₀ with
      | none => rw [hd] at hf'; exact ⟨by rw [hf'.1], hf'.2⟩
      | some b => rw [hd] at hf'; exact hf'
  | loop bReg body ih =>
    simp only [execCostStep, execProgStep] at hCost
    simp only [duelOutcomeStep, execProgStep]
    suffices hl : ∀ k r q, q ≤ qStar →
        q + (execLoop (execProgStep (fun q _ => fA q) body) k r q).2.1 ≤ B →
        match duelOutcomeLoop (duelOutcomeStep fA fB body)
            (execProgStep (fun q _ => fA q) body) k r q with
        | none =>
            execLoop (execProgStep (fun q _ => if q ≤ qStar then fA q else false) body) k r q =
              execLoop (execProgStep (fun q _ => fA q) body) k r q ∧
            (execLoop (execProgStep (fun q _ => if q ≤ qStar then fA q else false) body) k r q).2.2 ≤ qStar
        | some b =>
            qStar < (execLoop (execProgStep (fun q _ => if q ≤ qStar then fA q else false) body) k r q).2.2 ∧
            fA qStar = b by
      have h := hl (bitsToNat (regs bReg)) regs q₀ hq₀ (by omega)
      cases hd : duelOutcomeLoop (duelOutcomeStep fA fB body)
          (execProgStep (fun q _ => fA q) body) (bitsToNat (regs bReg)) regs q₀ with
      | none => rw [hd] at h; exact ⟨by rw [h.1], h.2⟩
      | some b => rw [hd] at h; exact h
    intro k; induction k with
    | zero => intro r q hq _; simp [duelOutcomeLoop, execLoop, hq]
    | succ k ihk =>
      intro r q hq hB'
      simp only [execLoop] at hB' ⊢
      have hq1 := execNextQStep_le_add_cost (fun q _ => fA q) body r q
      simp only [execNextQStep, execCostStep] at hq1
      have h1 := ih r q hq (by simp [execCostStep]; omega)
      simp only [duelOutcomeLoop]
      cases hd1 : duelOutcomeStep fA fB body r q with
      | some b =>
        rw [hd1] at h1
        have hmono : ∀ n r' q', q' ≤ (execLoop (execProgStep (fun q _ => if q ≤ qStar then fA q else false)
            body) n r' q').2.2 := by
          intro n; induction n with
          | zero => intro _ _; simp [execLoop]
          | succ n ihn =>
            intro r' q'; simp only [execLoop]
            have hge := execNextQStep_ge (fun q _ => if q ≤ qStar then fA q else false) body r' q'
            simp only [execNextQStep] at hge
            exact le_trans hge (ihn _ _)
        have hm := hmono k
          (execProgStep (fun q _ => if q ≤ qStar then fA q else false) body r q).1
          (execProgStep (fun q _ => if q ≤ qStar then fA q else false) body r q).2.2
        exact ⟨by omega, h1.2⟩
      | none =>
        rw [hd1] at h1
        have h2 := ihk (execProgStep (fun q _ => fA q) body r q).1
          (execProgStep (fun q _ => fA q) body r q).2.2 (by rw [← h1.1]; exact h1.2) (by omega)
        rw [h1.1]
        cases hd2 : duelOutcomeLoop (duelOutcomeStep fA fB body)
            (execProgStep (fun q _ => fA q) body) k (execProgStep (fun q _ => fA q) body r q).1
            (execProgStep (fun q _ => fA q) body r q).2.2 with
        | none => rw [hd2] at h2; exact ⟨by rw [h2.1], h2.2⟩
        | some b => rw [hd2] at h2; exact h2

/-- Exact semantics and uniform step-cost bound for `duelCandidatesProg` on
`initRegsAdv x (pairWord a b)` under ANY reply stream `R`. -/
theorem execProgStep_duelCandidatesProg (R : Nat → Word → Bool)
    (P_M P_adv : ExpOracleProg) (hf : P_adv.oracleFree = true)
    (t_M jW pAdv pTime : PolyBound)
    (hMcost : ∀ (R' : Nat → Word → Bool) (x : Word),
      execCostStep R' P_M (initRegs x) 0 ≤ expBound t_M x.length)
    (hAdvCost : ∀ u a, a.length ≤ pAdv.eval u.length →
      execCostStep (fun _ _ => false) P_adv (initRegsAdv u a) 0 ≤ expBound pTime u.length)
    (x a b : Word) (qi : Nat)
    (ha : a.length ≤ pAdv.eval (auxLen t_M jW x.length))
    (hb : b.length ≤ pAdv.eval (auxLen t_M jW x.length)) :
    let B := expBound t_M x.length
    let Cadv := advCallBound P_adv t_M jW pAdv pTime x.length
    let fA : Nat → Bool := fun q => advBit P_adv t_M jW a false x q 0
    let fB : Nat → Bool := fun q => advBit P_adv t_M jW b false x q 0
    let res := execProgStep R (duelCandidatesProg P_M P_adv t_M jW) (initRegsAdv x (pairWord a b)) qi
    res.1 0 = (match duelOutcomeStep fA fB P_M (initRegs x) 0 with
      | some false => b | _ => a) ∧
    res.2.2 = qi ∧
    res.2.1 ≤ (max P_M.maxReg 2) + 4 * x.length + 10 * (a.length + b.length) + 40 +
      B * (2 * Cadv + 2 * B + 2 * (a.length + b.length) + 25) := by
  let B := expBound t_M x.length
  let Cadv := advCallBound P_adv t_M jW pAdv pTime x.length
  let off := max P_M.maxReg 2
  let fA : Nat → Bool := fun q => advBit P_adv t_M jW a false x q 0
  let fB : Nat → Bool := fun q => advBit P_adv t_M jW b false x q 0
  let qStar : Nat := ((List.range B).find? (fun q => fA q != fB q)).getD B
  have hqStar_le : qStar ≤ B := by
    dsimp only [qStar]
    cases h : (List.range B).find? (fun q => fA q != fB q) with
    | none => simp
    | some q =>
      have hmem := List.mem_of_find?_eq_some h
      rw [List.mem_range] at hmem; simp; omega
  have hLt : ∀ q < qStar, fA q = fB q := by
    intro q hq
    have hqB : q < B := by omega
    by_contra hne
    have hmem : q ∈ List.range B := List.mem_range.mpr hqB
    have hpred : (fA q != fB q) = true := bne_iff_ne.mpr hne
    dsimp only [qStar] at hq
    cases h : (List.range B).find? (fun q => fA q != fB q) with
    | none =>
      have := List.find?_eq_none.mp h q hmem; rw [hpred] at this; exact this rfl
    | some q0 =>
      rw [h] at hq; simp only [Option.getD_some] at hq
      have hmin := List.find?_eq_some_iff_append.mp h
      rcases hmin with ⟨_, xs, ys, hxs, hall⟩
      have hidx : q ∈ xs := by
        have hlen : (List.range B)[q]? = some q := by simp [hqB]
        have hlen_xs : xs.length = q0 := by
          have := congrArg (fun l => l[xs.length]?) hxs
          simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at this
          have hlt2 : xs.length < B := by
            have := congrArg List.length hxs; simp at this; omega
          simp [hlt2] at this; exact this
        have hget : (xs ++ q0 :: ys)[q]? = some q := by rw [← hxs]; exact hlen
        rw [List.getElem?_append_left (by omega)] at hget
        exact List.mem_of_getElem? hget
      have := hall q hidx; rw [hpred] at this; exact absurd this (by decide)
  have hNe : qStar < B → fA qStar ≠ fB qStar := by
    intro hlt
    dsimp only [qStar] at hlt ⊢
    cases h : (List.range B).find? (fun q => fA q != fB q) with
    | none => rw [h] at hlt; simp at hlt
    | some q0 =>
      simp only [Option.getD_some]
      have hs := List.find?_some h
      exact bne_iff_ne.mp hs
  let R_duel : Nat → Word → Bool := fun q _ => if q ≤ qStar then fA q else false
  let winW : Word := if fA qStar then a else b
  let Cstep : Nat := 2 * Cadv + 2 * B + 2 * (a.length + b.length) + 24
  have h0lt : 0 < expBound jW x.length := Nat.one_le_pow _ _ (by omega)
  have hCadvA : P_adv.maxReg + 25 * auxLen t_M jW x.length + 5 * a.length +
      5 * expBound pTime (auxLen t_M jW x.length) + 50 ≤ Cadv := by
    dsimp only [Cadv, advCallBound]; omega
  have hCadvB : P_adv.maxReg + 25 * auxLen t_M jW x.length + 5 * b.length +
      5 * expBound pTime (auxLen t_M jW x.length) + 50 ≤ Cadv := by
    dsimp only [Cadv, advCallBound]; omega
  let Inv : Regs → Nat → Prop := fun regs q =>
    regs off = x ∧ regs (off + 1) = a ∧ regs (off + 2) = b ∧
    regs (off + 3) = natToBits q ∧ regs (off + 4) = [decide (qStar < q)] ∧
    regs (off + 5) = (if qStar < q then winW else a) ∧
    regs (off + 6) = [false] ∧ regs (off + 7) = []
  have hInvFrame : ∀ r1 r2 q, (∀ r ≥ off, r1 r = r2 r) → Inv r1 q → Inv r2 q := by
    intro r1 r2 q h ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨by rw [← h off (by omega), h0], by rw [← h (off + 1) (by omega), h1],
      by rw [← h (off + 2) (by omega), h2], by rw [← h (off + 3) (by omega), h3],
      by rw [← h (off + 4) (by omega), h4], by rw [← h (off + 5) (by omega), h5],
      by rw [← h (off + 6) (by omega), h6], by rw [← h (off + 7) (by omega), h7]⟩
  have hDuelH : ∀ dst src regs q rIdx,
      dst < off → src < off → Inv regs q → q < B → (regs src).length < B →
      let res := execProgStep R (duelHandler P_adv t_M jW off dst src) regs rIdx
      Inv res.1 (q + 1) ∧
      (∀ r < off, res.1 r = regUpdate regs dst [R_duel q (regs src)] r) ∧
      res.2.1 ≤ Cstep := by
    intro dst src regs q rIdx hdst hsrc ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ hqB _
    have hnbq : (natToBits q).length ≤ B := le_trans (natToBits_length_le q) (Nat.le_of_lt hqB)
    have hnbq1 : (natToBits (q + 1)).length ≤ B := le_trans (natToBits_length_le (q + 1)) (by omega)
    set s0 := regUpdate regs (off + 11) [!decide (qStar < q)]
    have hs0 : execProgStep R (.assign (off + 11) (.notBit (off + 4))) regs rIdx = (s0, 3, rIdx) := by
      simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, h4, wordToBool, s0]
    have hs0_lt : ∀ r < off + 11, s0 r = regs r := fun r hr => by
      dsimp only [s0]; rw [regUpdate_other _ (by omega)]
    have hs0_11 : s0 (off + 11) = [!decide (qStar < q)] := regUpdate_self ..
    unfold duelHandler; simp only [seqList]
    rw [execProgStep_seq_parts _ _ _ _ s0 _ rIdx (by rw [hs0]) (by rw [hs0]), hs0]; dsimp only
    by_cases hgt : qStar < q
    · have hgt1 : qStar < q + 1 := by omega
      have hnot : (!decide (qStar < q)) = false := by simp [hgt]
      set s1 := regUpdate s0 dst [false]
      have hs1 : ∀ pT, execProgStep R (.ite (off + 11) pT (.assign dst (.const [false]))) s0 rIdx =
          (s1, 3, rIdx) := fun pT => by
        conv_lhs => rw [execProgStep]; simp only [hs0_11, hnot, wordToBool, List.headD_cons,
          Bool.false_eq_true, ite_false]
        simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, s1]
      have hs1_3 : s1 (off + 3) = natToBits q := by
        dsimp only [s1]; rw [regUpdate_other _ (by omega), hs0_lt _ (by omega), h3]
      rw [execProgStep_seq_parts _ _ _ _ s1 _ rIdx (by rw [hs1]) (by rw [hs1]), hs1]; dsimp only
      simp only [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, hs1_3, bitsToNat_natToBits]
      have hgtR : R_duel q (regs src) = false := by dsimp only [R_duel]; simp [Nat.not_le.mpr hgt]
      refine ⟨⟨by rw [regUpdate_other _ (by omega)]; dsimp only [s1]
                  rw [regUpdate_other _ (by omega), hs0_lt _ (by omega), h0],
          by rw [regUpdate_other _ (by omega)]; dsimp only [s1]
             rw [regUpdate_other _ (by omega), hs0_lt _ (by omega), h1],
          by rw [regUpdate_other _ (by omega)]; dsimp only [s1]
             rw [regUpdate_other _ (by omega), hs0_lt _ (by omega), h2],
          regUpdate_self ..,
          by rw [regUpdate_other _ (by omega)]; dsimp only [s1]
             rw [regUpdate_other _ (by omega), hs0_lt _ (by omega), h4]; simp [hgt, hgt1],
          by rw [regUpdate_other _ (by omega)]; dsimp only [s1]
             rw [regUpdate_other _ (by omega), hs0_lt _ (by omega), h5]; simp [hgt, hgt1],
          by rw [regUpdate_other _ (by omega)]; dsimp only [s1]
             rw [regUpdate_other _ (by omega), hs0_lt _ (by omega), h6],
          by rw [regUpdate_other _ (by omega)]; dsimp only [s1]
             rw [regUpdate_other _ (by omega), hs0_lt _ (by omega), h7]⟩,
        fun r hr => by
          rw [regUpdate_other _ (by omega), hgtR]; dsimp only [s1]
          by_cases h : r = dst <;> simp [regUpdate, h, hs0_lt r (by omega)],
        by dsimp only [Cstep]; omega⟩
    · have hle : q ≤ qStar := by omega
      have hnot : (!decide (qStar < q)) = true := by simp [hgt]
      have hR : R_duel q (regs src) = fA q := by dsimp only [R_duel]; simp [hle]
      have hevA := execProgStep_evalAdvBit R P_adv hf t_M jW pAdv pTime hAdvCost
        (off + 12) off (off + 6) (off + 3) (off + 7) (off + 1) (off + 8)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        s0 rIdx false q 0
        (by rw [hs0_lt _ (by omega), h6]) (by rw [hs0_lt _ (by omega), h3])
        (by rw [hs0_lt _ (by omega), h7]; simp [natToBits])
        (by rw [hs0_lt _ (by omega), h0]; exact hqB) (by rw [hs0_lt _ (by omega), h0]; exact h0lt)
        (by rw [hs0_lt (off + 1) (by omega), h1, hs0_lt off (by omega), h0]; exact ha)
      rcases hevA with ⟨heAr, heAq, heAc⟩
      rw [hs0_lt off (by omega), h0, hs0_lt (off + 1) (by omega), h1] at heAr heAc
      set sA := (execProgStep R (evalAdvBitProg P_adv t_M jW (off + 12) off (off + 6) (off + 3)
        (off + 7) (off + 1) (off + 8)) s0 rIdx).1
      have hsA_lt : ∀ r < off + 8, sA r = regs r := fun r hr => by
        rw [heAr r (by omega), regUpdate_other _ (by omega), hs0_lt r (by omega)]
      have hsA_8 : sA (off + 8) = [fA q] := by rw [heAr (off + 8) (by omega), regUpdate_self]
      have hevB := execProgStep_evalAdvBit R P_adv hf t_M jW pAdv pTime hAdvCost
        (off + 12) off (off + 6) (off + 3) (off + 7) (off + 2) (off + 9)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        sA rIdx false q 0
        (by rw [hsA_lt _ (by omega), h6]) (by rw [hsA_lt _ (by omega), h3])
        (by rw [hsA_lt _ (by omega), h7]; simp [natToBits])
        (by rw [hsA_lt _ (by omega), h0]; exact hqB) (by rw [hsA_lt _ (by omega), h0]; exact h0lt)
        (by rw [hsA_lt (off + 2) (by omega), h2, hsA_lt off (by omega), h0]; exact hb)
      rcases hevB with ⟨heBr, heBq, heBc⟩
      rw [hsA_lt off (by omega), h0, hsA_lt (off + 2) (by omega), h2] at heBr heBc
      set sB := (execProgStep R (evalAdvBitProg P_adv t_M jW (off + 12) off (off + 6) (off + 3)
        (off + 7) (off + 2) (off + 9)) sA rIdx).1
      have hsB_lt : ∀ r < off + 8, sB r = regs r := fun r hr => by
        rw [heBr r (by omega), regUpdate_other _ (by omega), hsA_lt r hr]
      have hsB_8 : sB (off + 8) = [fA q] := by
        rw [heBr (off + 8) (by omega), regUpdate_other _ (by omega), hsA_8]
      have hsB_9 : sB (off + 9) = [fB q] := by rw [heBr (off + 9) (by omega), regUpdate_self]
      set sEq := regUpdate sB (off + 10) [fA q == fB q]
      have hsEq : execProgStep R (.assign (off + 10) (.eqWord (off + 8) (off + 9))) sB rIdx =
          (sEq, 4, rIdx) := by
        simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, hsB_8, hsB_9, sEq]
      have hsEq_lt : ∀ r < off + 8, sEq r = regs r := fun r hr => by
        dsimp only [sEq]; rw [regUpdate_other _ (by omega), hsB_lt r hr]
      have hsEq_8 : sEq (off + 8) = [fA q] := by
        dsimp only [sEq]; rw [regUpdate_other _ (by omega), hsB_8]
      have hsEq_10 : sEq (off + 10) = [decide (fA q = fB q)] := by
        dsimp only [sEq]; rw [regUpdate_self]; cases fA q <;> cases fB q <;> rfl
      let branchProg : ExpOracleProg := .ite (off + 10)
        (.assign dst (.copy (off + 8)))
        (seqList [.assign (off + 4) (.const [true]),
          .ite (off + 8) (.assign (off + 5) (.copy (off + 1))) (.assign (off + 5) (.copy (off + 2))),
          .assign dst (.copy (off + 8))])
      have hbr : let rb := execProgStep R branchProg sEq rIdx
          rb.1 off = x ∧ rb.1 (off + 1) = a ∧ rb.1 (off + 2) = b ∧
          rb.1 (off + 3) = natToBits q ∧ rb.1 (off + 4) = [decide (qStar < q + 1)] ∧
          rb.1 (off + 5) = (if qStar < q + 1 then winW else a) ∧
          rb.1 (off + 6) = [false] ∧ rb.1 (off + 7) = [] ∧
          (∀ r < off, rb.1 r = regUpdate regs dst [fA q] r) ∧
          rb.2.2 = rIdx ∧ rb.2.1 ≤ 2 * (a.length + b.length) + 12 := by
        by_cases hlt : q < qStar
        · have heq := hLt q hlt
          have hng : ¬(qStar < q + 1) := by omega
          have hrun : execProgStep R branchProg sEq rIdx = (regUpdate sEq dst [fA q], 4, rIdx) := by
            conv_lhs => dsimp only [branchProg]; rw [execProgStep]; simp only [hsEq_10, heq,
              decide_true, wordToBool, List.headD_cons, ite_true]
            simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, hsEq_8]
          rw [hrun]; dsimp only
          refine ⟨by rw [regUpdate_other _ (by omega), hsEq_lt _ (by omega), h0],
            by rw [regUpdate_other _ (by omega), hsEq_lt _ (by omega), h1],
            by rw [regUpdate_other _ (by omega), hsEq_lt _ (by omega), h2],
            by rw [regUpdate_other _ (by omega), hsEq_lt _ (by omega), h3],
            by rw [regUpdate_other _ (by omega), hsEq_lt _ (by omega), h4]; simp [hgt, hng],
            by rw [regUpdate_other _ (by omega), hsEq_lt _ (by omega), h5]; simp [hgt, hng],
            by rw [regUpdate_other _ (by omega), hsEq_lt _ (by omega), h6],
            by rw [regUpdate_other _ (by omega), hsEq_lt _ (by omega), h7],
            fun r hr => by by_cases h : r = dst <;> simp [regUpdate, h, hsEq_lt r (by omega)],
            rfl, by omega⟩
        · have hEqQ : q = qStar := by omega
          have hne : fA q ≠ fB q := by rw [hEqQ]; exact hNe (by omega)
          have hgt1 : qStar < q + 1 := by omega
          have hdecF : decide (fA q = fB q) = false := decide_eq_false hne
          set t1 := regUpdate sEq (off + 4) [true]
          have ht1 : execProgStep R (.assign (off + 4) (.const [true])) sEq rIdx = (t1, 2, rIdx) := by
            simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, t1]
          have ht1_8 : t1 (off + 8) = [fA q] := by
            dsimp only [t1]; rw [regUpdate_other _ (by omega), hsEq_8]
          have ht1_1 : t1 (off + 1) = a := by
            dsimp only [t1]; rw [regUpdate_other _ (by omega), hsEq_lt _ (by omega), h1]
          have ht1_2 : t1 (off + 2) = b := by
            dsimp only [t1]; rw [regUpdate_other _ (by omega), hsEq_lt _ (by omega), h2]
          set t2 := regUpdate t1 (off + 5) winW
          have ht2 : execProgStep R (.ite (off + 8) (.assign (off + 5) (.copy (off + 1)))
              (.assign (off + 5) (.copy (off + 2)))) t1 rIdx =
              (t2, (if fA q then 2 * a.length + 1 else 2 * b.length + 1) + 1, rIdx) := by
            cases hfA : fA q with
            | true =>
              have hwin : winW = a := by dsimp only [winW]; rw [← hEqQ, hfA]; rfl
              simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, ht1_8, ht1_1, wordToBool,
                hfA, t2, hwin]; omega
            | false =>
              have hwin : winW = b := by dsimp only [winW]; rw [← hEqQ, hfA]; rfl
              simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, ht1_8, ht1_2, wordToBool,
                hfA, t2, hwin]; omega
          have ht2_8 : t2 (off + 8) = [fA q] := by
            dsimp only [t2]; rw [regUpdate_other _ (by omega), ht1_8]
          have hrun : execProgStep R branchProg sEq rIdx =
              (regUpdate t2 dst [fA q], 2 + (((if fA q then 2 * a.length + 1 else 2 * b.length + 1) + 1) + 3) + 1,
                rIdx) := by
            conv_lhs => dsimp only [branchProg]; rw [execProgStep]; simp only [hsEq_10, hdecF,
              wordToBool, List.headD_cons, Bool.false_eq_true, ite_false, seqList]
            rw [execProgStep_seq_parts _ _ _ _ t1 _ rIdx (by rw [ht1]) (by rw [ht1]), ht1]; dsimp only
            rw [execProgStep_seq_parts _ _ _ _ t2 _ rIdx (by rw [ht2]) (by rw [ht2]), ht2]; dsimp only
            simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, ht2_8]
          rw [hrun]; dsimp only
          have ht2_lo : ∀ r < off + 8, r ≠ off + 4 → r ≠ off + 5 → t2 r = regs r := fun r hr h4n h5n => by
            dsimp only [t2, t1]; rw [regUpdate_other _ h5n, regUpdate_other _ h4n, hsEq_lt r hr]
          refine ⟨by rw [regUpdate_other _ (by omega), ht2_lo _ (by omega) (by omega) (by omega), h0],
            by rw [regUpdate_other _ (by omega), ht2_lo _ (by omega) (by omega) (by omega), h1],
            by rw [regUpdate_other _ (by omega), ht2_lo _ (by omega) (by omega) (by omega), h2],
            by rw [regUpdate_other _ (by omega), ht2_lo _ (by omega) (by omega) (by omega), h3],
            by rw [regUpdate_other _ (by omega)]; dsimp only [t2, t1]
               rw [regUpdate_other _ (by omega), regUpdate_self]; simp [hgt1],
            by rw [regUpdate_other _ (by omega)]; dsimp only [t2]; rw [regUpdate_self]; simp [hgt1],
            by rw [regUpdate_other _ (by omega), ht2_lo _ (by omega) (by omega) (by omega), h6],
            by rw [regUpdate_other _ (by omega), ht2_lo _ (by omega) (by omega) (by omega), h7],
            fun r hr => by by_cases h : r = dst <;> simp [regUpdate, h, ht2_lo r (by omega) (by omega) (by omega)],
            rfl, by split <;> omega⟩
      set rb := execProgStep R branchProg sEq rIdx
      rcases hbr with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hblo, hbq, hbc⟩
      have hite_run : execProgStep R (.ite (off + 11)
          (.seq (evalAdvBitProg P_adv t_M jW (off + 12) off (off + 6) (off + 3) (off + 7) (off + 1) (off + 8))
            (.seq (evalAdvBitProg P_adv t_M jW (off + 12) off (off + 6) (off + 3) (off + 7) (off + 2) (off + 9))
              (.seq (.assign (off + 10) (.eqWord (off + 8) (off + 9))) branchProg)))
          (.assign dst (.const [false]))) s0 rIdx =
          (rb.1,
            (execProgStep R (evalAdvBitProg P_adv t_M jW (off + 12) off (off + 6) (off + 3) (off + 7)
              (off + 1) (off + 8)) s0 rIdx).2.1 +
            ((execProgStep R (evalAdvBitProg P_adv t_M jW (off + 12) off (off + 6) (off + 3) (off + 7)
              (off + 2) (off + 9)) sA rIdx).2.1 + (4 + rb.2.1)) + 1, rIdx) := by
        conv_lhs => rw [execProgStep]; simp only [hs0_11, hnot, wordToBool, List.headD_cons, ite_true]
        rw [execProgStep_seq_parts _ _ _ _ sA _ rIdx rfl heAq]; dsimp only
        rw [execProgStep_seq_parts _ _ _ _ sB _ rIdx rfl heBq]; dsimp only
        rw [execProgStep_seq_parts _ _ _ _ sEq _ rIdx (by rw [hsEq]) (by rw [hsEq]), hsEq]; dsimp only
        rw [show execProgStep R branchProg sEq rIdx = (rb.1, rb.2.1, rIdx) from by
          cases h : execProgStep R branchProg sEq rIdx with
          | mk a1 a2 => cases a2 with | mk c1 q1 => simp only [rb, h] at hbq ⊢; rw [hbq]]
      dsimp only [branchProg, seqList] at hite_run
      rw [execProgStep_seq_parts _ _ _ _ rb.1 _ rIdx (by rw [hite_run]) (by rw [hite_run]), hite_run]; dsimp only
      simp only [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, hb3, bitsToNat_natToBits]
      refine ⟨⟨by rw [regUpdate_other _ (by omega), hb0], by rw [regUpdate_other _ (by omega), hb1],
          by rw [regUpdate_other _ (by omega), hb2], regUpdate_self ..,
          by rw [regUpdate_other _ (by omega), hb4], by rw [regUpdate_other _ (by omega), hb5],
          by rw [regUpdate_other _ (by omega), hb6], by rw [regUpdate_other _ (by omega), hb7]⟩,
        fun r hr => by rw [regUpdate_other _ (by omega), hblo r hr, hR],
        by dsimp only [Cstep, rb] at hbc ⊢; omega⟩
  set r0 := initRegsAdv x (pairWord a b)
  set pInit : ExpOracleProg := seqList [
    .assign off (.copy 0), .assign (off + 1) (.unpairFst 1), .assign (off + 2) (.unpairSnd 1),
    .assign (off + 3) (.const []), .assign (off + 4) (.const [false]), .assign (off + 5) (.copy (off + 1)),
    .assign (off + 6) (.const [false]), .assign (off + 7) (.const []),
    clearRegs 0 off, .assign 0 (.copy off)
  ]
  have hpInit : let rI := execProgStep R pInit r0 qi
      Inv rI.1 0 ∧ (∀ r < off, rI.1 r = initRegs x r) ∧ rI.2.2 = qi ∧
      rI.2.1 ≤ off + 4 * x.length + 8 * (a.length + b.length) + 30 := by
    have hpl : (pairWord a b).length = 2 * a.length + 2 + b.length := pairWord_length a b
    set u1 := regUpdate r0 off x; set u2 := regUpdate u1 (off + 1) a; set u3 := regUpdate u2 (off + 2) b
    set u4 := regUpdate u3 (off + 3) []; set u5 := regUpdate u4 (off + 4) [false]
    set u6 := regUpdate u5 (off + 5) a; set u7 := regUpdate u6 (off + 6) [false]
    set u8 := regUpdate u7 (off + 7) []
    have hu1 : execProgStep R (.assign off (.copy 0)) r0 qi = (u1, 2 * x.length + 1, qi) := by
      simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, r0, initRegsAdv, u1]; omega
    have hu1_1 : u1 1 = pairWord a b := by dsimp only [u1]; rw [regUpdate_other _ (by omega)]; simp [r0, initRegsAdv]
    have hu2 : execProgStep R (.assign (off + 1) (.unpairFst 1)) u1 qi =
        (u2, a.length + (pairWord a b).length + 1, qi) := by
      simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, hu1_1, unpairWord_pairWord, u2]
    have hu2_1 : u2 1 = pairWord a b := by dsimp only [u2]; rw [regUpdate_other _ (by omega), hu1_1]
    have hu3 : execProgStep R (.assign (off + 2) (.unpairSnd 1)) u2 qi =
        (u3, b.length + (pairWord a b).length + 1, qi) := by
      simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, hu2_1, unpairWord_pairWord, u3]
    have hu4 : execProgStep R (.assign (off + 3) (.const [])) u3 qi = (u4, 1, qi) := by
      simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, u4]
    have hu5 : execProgStep R (.assign (off + 4) (.const [false])) u4 qi = (u5, 2, qi) := by
      simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, u5]
    have hu5_1 : u5 (off + 1) = a := by
      dsimp only [u5, u4, u3, u2]
      rw [regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_self]
    have hu6 : execProgStep R (.assign (off + 5) (.copy (off + 1))) u5 qi = (u6, 2 * a.length + 1, qi) := by
      simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, hu5_1, u6]; omega
    have hu7 : execProgStep R (.assign (off + 6) (.const [false])) u6 qi = (u7, 2, qi) := by
      simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, u7]
    have hu8 : execProgStep R (.assign (off + 7) (.const [])) u7 qi = (u8, 1, qi) := by
      simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, u8]
    rcases execProgStep_clearRegs R 0 off u8 qi with ⟨_, hcmid, hchi, hccost, hcq⟩
    have hu8_off : u8 off = x := by
      dsimp only [u8, u7, u6, u5, u4, u3, u2, u1]
      rw [regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_other _ (by omega),
        regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_other _ (by omega),
        regUpdate_other _ (by omega), regUpdate_self]
    have hclr_off : (execProgStep R (clearRegs 0 off) u8 qi).1 off = x := by rw [hchi off (by omega), hu8_off]
    dsimp only [pInit]; simp only [seqList]
    rw [execProgStep_seq_parts _ _ _ _ u1 _ qi (by rw [hu1]) (by rw [hu1]), hu1]; dsimp only
    rw [execProgStep_seq_parts _ _ _ _ u2 _ qi (by rw [hu2]) (by rw [hu2]), hu2]; dsimp only
    rw [execProgStep_seq_parts _ _ _ _ u3 _ qi (by rw [hu3]) (by rw [hu3]), hu3]; dsimp only
    rw [execProgStep_seq_parts _ _ _ _ u4 _ qi (by rw [hu4]) (by rw [hu4]), hu4]; dsimp only
    rw [execProgStep_seq_parts _ _ _ _ u5 _ qi (by rw [hu5]) (by rw [hu5]), hu5]; dsimp only
    rw [execProgStep_seq_parts _ _ _ _ u6 _ qi (by rw [hu6]) (by rw [hu6]), hu6]; dsimp only
    rw [execProgStep_seq_parts _ _ _ _ u7 _ qi (by rw [hu7]) (by rw [hu7]), hu7]; dsimp only
    rw [execProgStep_seq_parts _ _ _ _ u8 _ qi (by rw [hu8]) (by rw [hu8]), hu8]; dsimp only
    rw [execProgStep_seq_parts _ _ _ _ (execProgStep R (clearRegs 0 off) u8 qi).1 _ qi rfl hcq]
    dsimp only [execProgStep, evalWordOp, wordOpCost, wordOpInputLen]; rw [hclr_off]
    refine ⟨⟨by rw [regUpdate_other _ (by omega), hclr_off],
        by rw [regUpdate_other _ (by omega), hchi (off + 1) (by omega)]; dsimp only [u8, u7, u6, u5, u4, u3, u2];
           rw [regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_other _ (by omega),
             regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_self],
        by rw [regUpdate_other _ (by omega), hchi (off + 2) (by omega)]; dsimp only [u8, u7, u6, u5, u4, u3];
           rw [regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_other _ (by omega),
             regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_self],
        by rw [regUpdate_other _ (by omega), hchi (off + 3) (by omega)]; dsimp only [u8, u7, u6, u5, u4];
           rw [regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_other _ (by omega),
             regUpdate_other _ (by omega), regUpdate_self]; simp [natToBits],
        by rw [regUpdate_other _ (by omega), hchi (off + 4) (by omega)]; dsimp only [u8, u7, u6, u5];
           rw [regUpdate_other _ (by omega), regUpdate_other _ (by omega),
             regUpdate_other _ (by omega), regUpdate_self]; simp,
        by rw [regUpdate_other _ (by omega), hchi (off + 5) (by omega)]; dsimp only [u8, u7, u6];
           rw [regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_self]; simp,
        by rw [regUpdate_other _ (by omega), hchi (off + 6) (by omega)]; dsimp only [u8, u7];
           rw [regUpdate_other _ (by omega), regUpdate_self],
        by rw [regUpdate_other _ (by omega), hchi (off + 7) (by omega)]; exact regUpdate_self ..⟩,
      fun r hr => by
        by_cases h0' : r = 0
        · subst h0'; simp [regUpdate, initRegs]
        · rw [regUpdate_other _ h0']; simp only [initRegs, h0', ite_false]; simpa using hcmid r hr,
      rfl, by omega⟩
  rcases hpInit with ⟨hiInv, hiLo, hiQ, hiC⟩
  have hM := hMcost R_duel x
  rcases execProgStep_replaceOracle_sim_q R R_duel (duelHandler P_adv t_M jW off) off B Cstep Inv
    hInvFrame hDuelH P_M (Nat.le_max_left _ _) (initRegs x) (execProgStep R pInit r0 qi).1 0 qi
    hiInv hiLo (by simpa using hM) with ⟨⟨_, _, _, _, _, hS5, _, _⟩, _, hSC⟩
  have hqRep : (execProgStep R (P_M.replaceOracle (duelHandler P_adv t_M jW off))
      (execProgStep R pInit r0 qi).1 qi).2.2 = qi :=
    (execProgStep_oracleFree_q R _ (replaceOracle_oracleFree _ (fun d s => by
      simp [duelHandler, seqList, ExpOracleProg.oracleFree, evalAdvBitProg_oracleFree, hf]) P_M) _ qi 0).2.2
  have hduel := duelOutcomeStep_iff_qStar fA fB B qStar hLt hNe P_M (initRegs x) 0 (Nat.zero_le _)
    (by simpa using hMcost (fun q _ => fA q) x)
  dsimp only at hduel ⊢
  unfold duelCandidatesProg
  rw [execProgStep_seq_parts _ _ _ _ (execProgStep R pInit r0 qi).1 _ qi rfl hiQ]; dsimp only
  rw [execProgStep_seq_parts _ _ _ _ _ _ qi rfl hqRep]
  dsimp only [execProgStep, evalWordOp, wordOpCost, wordOpInputLen]; rw [hS5]
  refine ⟨?_, rfl, ?_⟩
  · rw [regUpdate_self]
    cases hd : duelOutcomeStep fA fB P_M (initRegs x) 0 with
    | none =>
      rw [hd] at hduel
      have hng : ¬(qStar < (execProgStep R_duel P_M (initRegs x) 0).2.2) := by
        dsimp only [R_duel]; omega
      simp [hng]
    | some bit =>
      rw [hd] at hduel
      have hgt : qStar < (execProgStep R_duel P_M (initRegs x) 0).2.2 := hduel.1
      cases bit with
      | true => simp [hgt, winW, hduel.2]
      | false => simp [hgt, winW, hduel.2]
  · simp only [execCostStep] at hM
    have hmul : (execProgStep R_duel P_M (initRegs x) 0).2.1 * (Cstep + 1) ≤ B * (Cstep + 1) :=
      Nat.mul_le_mul_right _ hM
    have hSC' : (execProgStep R (P_M.replaceOracle (duelHandler P_adv t_M jW off))
        (execProgStep R pInit r0 qi).1 qi).2.1 ≤ B * (Cstep + 1) := le_trans hSC hmul
    have hCstep1 : Cstep + 1 = 2 * Cadv + 2 * B + 2 * (a.length + b.length) + 25 := rfl
    rw [hCstep1] at hSC'
    have hlen5 : (if qStar < (execProgStep R_duel P_M (initRegs x) 0).2.2 then winW else a).length ≤
        a.length + b.length := by
      dsimp only [winW]; split <;> [split <;> omega; omega]
    dsimp only [off, B, Cadv, pInit, r0] at hiC hSC' ⊢; omega

/-- Exact semantics and uniform step-cost bound for `replayWithAdvProg` on `initRegsAdv x a`
under ANY reply stream `R`. -/
theorem execProgStep_replayWithAdvProg (R : Nat → Word → Bool)
    (P_M P_adv : ExpOracleProg) (hf : P_adv.oracleFree = true)
    (t_M jW pAdv pTime : PolyBound)
    (hMcost : ∀ (R' : Nat → Word → Bool) (x : Word),
      execCostStep R' P_M (initRegs x) 0 ≤ expBound t_M x.length)
    (hAdvCost : ∀ u a, a.length ≤ pAdv.eval u.length →
      execCostStep (fun _ _ => false) P_adv (initRegsAdv u a) 0 ≤ expBound pTime u.length)
    (x a : Word) (qi : Nat) (ha : a.length ≤ pAdv.eval (auxLen t_M jW x.length)) :
    let B := expBound t_M x.length
    let Cadv := advCallBound P_adv t_M jW pAdv pTime x.length
    let ansA : Nat → Word → Bool := fun q _ => advBit P_adv t_M jW a false x q 0
    let res := execProgStep R (replayWithAdvProg P_M P_adv t_M jW) (initRegsAdv x a) qi
    res.1 0 = (execProgStep ansA P_M (initRegs x) 0).1 0 ∧
    res.2.2 = qi ∧
    res.2.1 ≤ (max P_M.maxReg 2) + 4 * x.length + 2 * a.length + 20 + B * (Cadv + 2 * B + 5) := by
  let B := expBound t_M x.length
  let Cadv := advCallBound P_adv t_M jW pAdv pTime x.length
  let off := max P_M.maxReg 2
  let ansA : Nat → Word → Bool := fun q _ => advBit P_adv t_M jW a false x q 0
  let Cstep : Nat := Cadv + 2 * B + 4
  have h0lt : 0 < expBound jW x.length := Nat.one_le_pow _ _ (by omega)
  have hCadv : P_adv.maxReg + 25 * auxLen t_M jW x.length + 5 * a.length +
      5 * expBound pTime (auxLen t_M jW x.length) + 50 ≤ Cadv := by
    dsimp only [Cadv, advCallBound]; omega
  let Inv : Regs → Nat → Prop := fun regs q =>
    regs off = x ∧ regs (off + 1) = a ∧ regs (off + 2) = natToBits q ∧
    regs (off + 3) = [false] ∧ regs (off + 4) = []
  have hInvFrame : ∀ r1 r2 q, (∀ r ≥ off, r1 r = r2 r) → Inv r1 q → Inv r2 q := by
    intro r1 r2 q h ⟨h0, h1, h2, h3, h4⟩
    exact ⟨by rw [← h off (by omega), h0], by rw [← h (off + 1) (by omega), h1],
      by rw [← h (off + 2) (by omega), h2], by rw [← h (off + 3) (by omega), h3],
      by rw [← h (off + 4) (by omega), h4]⟩
  have hRepH : ∀ dst src regs q rIdx,
      dst < off → src < off → Inv regs q → q < B → (regs src).length < B →
      let res := execProgStep R (replayHandler P_adv t_M jW off dst src) regs rIdx
      Inv res.1 (q + 1) ∧ (∀ r < off, res.1 r = regUpdate regs dst [ansA q (regs src)] r) ∧
      res.2.1 ≤ Cstep := by
    intro dst src regs q rIdx hdst hsrc ⟨h0, h1, h2, h3, h4⟩ hqB _
    have hnbq : (natToBits q).length ≤ B := le_trans (natToBits_length_le q) (Nat.le_of_lt hqB)
    have hnbq1 : (natToBits (q + 1)).length ≤ B := le_trans (natToBits_length_le (q + 1)) (by omega)
    have hev := execProgStep_evalAdvBit R P_adv hf t_M jW pAdv pTime hAdvCost
      (off + 6) off (off + 3) (off + 2) (off + 4) (off + 1) dst
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      regs rIdx false q 0 h3 h2 (by rw [h4]; simp [natToBits]) (by rw [h0]; exact hqB)
      (by rw [h0]; exact h0lt) (by rw [h0, h1]; exact ha)
    rcases hev with ⟨her, heq, hec⟩; rw [h0, h1] at her hec
    set s1 := (execProgStep R (evalAdvBitProg P_adv t_M jW (off + 6) off (off + 3) (off + 2)
      (off + 4) (off + 1) dst) regs rIdx).1
    have hs1_2 : s1 (off + 2) = natToBits q := by
      rw [her (off + 2) (by omega), regUpdate_other _ (by omega), h2]
    unfold replayHandler
    rw [execProgStep_seq_parts _ _ _ _ s1 _ rIdx rfl heq]; dsimp only
    simp only [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, hs1_2, bitsToNat_natToBits]
    refine ⟨⟨by rw [regUpdate_other _ (by omega), her off (by omega), regUpdate_other _ (by omega), h0],
        by rw [regUpdate_other _ (by omega), her (off + 1) (by omega), regUpdate_other _ (by omega), h1],
        regUpdate_self ..,
        by rw [regUpdate_other _ (by omega), her (off + 3) (by omega), regUpdate_other _ (by omega), h3],
        by rw [regUpdate_other _ (by omega), her (off + 4) (by omega), regUpdate_other _ (by omega), h4]⟩,
      fun r hr => by rw [regUpdate_other _ (by omega), her r (by omega)],
      by dsimp only [Cstep]; omega⟩
  set r0 := initRegsAdv x a
  set pInit : ExpOracleProg := seqList [
    .assign off (.copy 0), .assign (off + 1) (.copy 1), .assign (off + 2) (.const []),
    .assign (off + 3) (.const [false]), .assign (off + 4) (.const []),
    clearRegs 0 off, .assign 0 (.copy off)
  ]
  have hpInit : let rI := execProgStep R pInit r0 qi
      Inv rI.1 0 ∧ (∀ r < off, rI.1 r = initRegs x r) ∧ rI.2.2 = qi ∧
      rI.2.1 ≤ off + 4 * x.length + 2 * a.length + 18 := by
    set u1 := regUpdate r0 off x; set u2 := regUpdate u1 (off + 1) a
    set u3 := regUpdate u2 (off + 2) []; set u4 := regUpdate u3 (off + 3) [false]
    set u5 := regUpdate u4 (off + 4) []
    have hu1 : execProgStep R (.assign off (.copy 0)) r0 qi = (u1, 2 * x.length + 1, qi) := by
      simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, r0, initRegsAdv, u1]; omega
    have hu1_1 : u1 1 = a := by dsimp only [u1]; rw [regUpdate_other _ (by omega)]; simp [r0, initRegsAdv]
    have hu2 : execProgStep R (.assign (off + 1) (.copy 1)) u1 qi = (u2, 2 * a.length + 1, qi) := by
      simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, hu1_1, u2]; omega
    have hu3 : execProgStep R (.assign (off + 2) (.const [])) u2 qi = (u3, 1, qi) := by
      simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, u3]
    have hu4 : execProgStep R (.assign (off + 3) (.const [false])) u3 qi = (u4, 2, qi) := by
      simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, u4]
    have hu5 : execProgStep R (.assign (off + 4) (.const [])) u4 qi = (u5, 1, qi) := by
      simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, u5]
    rcases execProgStep_clearRegs R 0 off u5 qi with ⟨_, hcmid, hchi, hccost, hcq⟩
    have hu5_off : u5 off = x := by
      dsimp only [u5, u4, u3, u2, u1]
      rw [regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_other _ (by omega),
        regUpdate_other _ (by omega), regUpdate_self]
    have hclr_off : (execProgStep R (clearRegs 0 off) u5 qi).1 off = x := by rw [hchi off (by omega), hu5_off]
    dsimp only [pInit]; simp only [seqList]
    rw [execProgStep_seq_parts _ _ _ _ u1 _ qi (by rw [hu1]) (by rw [hu1]), hu1]; dsimp only
    rw [execProgStep_seq_parts _ _ _ _ u2 _ qi (by rw [hu2]) (by rw [hu2]), hu2]; dsimp only
    rw [execProgStep_seq_parts _ _ _ _ u3 _ qi (by rw [hu3]) (by rw [hu3]), hu3]; dsimp only
    rw [execProgStep_seq_parts _ _ _ _ u4 _ qi (by rw [hu4]) (by rw [hu4]), hu4]; dsimp only
    rw [execProgStep_seq_parts _ _ _ _ u5 _ qi (by rw [hu5]) (by rw [hu5]), hu5]; dsimp only
    rw [execProgStep_seq_parts _ _ _ _ (execProgStep R (clearRegs 0 off) u5 qi).1 _ qi rfl hcq]
    dsimp only [execProgStep, evalWordOp, wordOpCost, wordOpInputLen]; rw [hclr_off]
    refine ⟨⟨by rw [regUpdate_other _ (by omega), hclr_off],
        by rw [regUpdate_other _ (by omega), hchi (off + 1) (by omega)]; dsimp only [u5, u4, u3, u2];
           rw [regUpdate_other _ (by omega), regUpdate_other _ (by omega),
             regUpdate_other _ (by omega), regUpdate_self],
        by rw [regUpdate_other _ (by omega), hchi (off + 2) (by omega)]; dsimp only [u5, u4, u3];
           rw [regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_self]; simp [natToBits],
        by rw [regUpdate_other _ (by omega), hchi (off + 3) (by omega)]; dsimp only [u5, u4];
           rw [regUpdate_other _ (by omega), regUpdate_self],
        by rw [regUpdate_other _ (by omega), hchi (off + 4) (by omega)]; exact regUpdate_self ..⟩,
      fun r hr => by
        by_cases h0' : r = 0
        · subst h0'; simp [regUpdate, initRegs]
        · rw [regUpdate_other _ h0']; simp only [initRegs, h0', ite_false]; simpa using hcmid r hr,
      rfl, by omega⟩
  rcases hpInit with ⟨hiInv, hiLo, hiQ, hiC⟩
  have hM := hMcost ansA x
  rcases execProgStep_replaceOracle_sim_q R ansA (replayHandler P_adv t_M jW off) off B Cstep Inv
    hInvFrame hRepH P_M (Nat.le_max_left _ _) (initRegs x) (execProgStep R pInit r0 qi).1 0 qi
    hiInv hiLo (by simpa using hM) with ⟨_, hSlo, hSC⟩
  have hqRep : (execProgStep R (P_M.replaceOracle (replayHandler P_adv t_M jW off))
      (execProgStep R pInit r0 qi).1 qi).2.2 = qi :=
    (execProgStep_oracleFree_q R _ (replaceOracle_oracleFree _ (fun d s => by
      simp [replayHandler, ExpOracleProg.oracleFree, evalAdvBitProg_oracleFree, hf]) P_M) _ qi 0).2.2
  dsimp only
  unfold replayWithAdvProg
  rw [execProgStep_seq_parts _ _ _ _ (execProgStep R pInit r0 qi).1 _ qi rfl hiQ]; dsimp only
  refine ⟨hSlo 0 (by omega), hqRep, ?_⟩
  simp only [execCostStep] at hM
  have hmul : (execProgStep ansA P_M (initRegs x) 0).2.1 * (Cstep + 1) ≤ B * (Cstep + 1) :=
    Nat.mul_le_mul_right _ hM
  have hSC' : (execProgStep R (P_M.replaceOracle (replayHandler P_adv t_M jW off))
      (execProgStep R pInit r0 qi).1 qi).2.1 ≤ B * (Cstep + 1) := le_trans hSC hmul
  have hCstep1 : Cstep + 1 = Cadv + 2 * B + 5 := rfl
  rw [hCstep1] at hSC'
  dsimp only [off, B, Cadv, pInit, r0] at hiC hSC' ⊢; omega

/-- Inner loop body of `tournamentProg`: tests one candidate `rCand := padTo rIdx rLen` of length
`len ≤ L_a`, self-verifies it via `verifyCandidateProg`, and duels verified survivors against the
current champion `rChamp` via `duelCandidatesProg`. -/
def tournamentInnerBody (P_M P_adv : ExpOracleProg) (t_M jW wBound : PolyBound) : ExpOracleProg :=
  seqList [
    .assign 5 (.padTo 4 2),
    callSub2 16 (verifyCandidateProg P_M P_adv t_M jW wBound) 0 5 8,
    .ite 8
      (.ite 6
        (seqList [
          .assign 9 (.pair 7 5),
          callSub2 16 (duelCandidatesProg P_M P_adv t_M jW) 0 9 7
        ])
        (seqList [
          .assign 7 (.copy 5),
          .assign 6 (.const [true])
        ]))
      .skip,
    .assign 4 (.succBin 4)
  ]

/-- Outer loop body of `tournamentProg`: enumerates all `2^len` candidate advice words of length
`len` (`0 .. L_a`) using `tournamentInnerBody`, then increments `rLen`. -/
def tournamentOuterBody (P_M P_adv : ExpOracleProg) (t_M jW wBound : PolyBound) : ExpOracleProg :=
  seqList [
    .assign 3 (.pow2Bin 2),
    .assign 4 (.const []),
    .loop 3 (tournamentInnerBody P_M P_adv t_M jW wBound),
    .assign 2 (.succBin 2)
  ]

/-- Initializer for `tournamentProg`: constructs a dummy auxiliary word of exact length
`auxLen t_M jW |x|`, evaluates `L_a + 1 = pAdv(auxLen) + 1` into register `1`, and initializes
registers `2`, `6`, and `7`. -/
def tournamentInitProg (t_M jW pAdv : PolyBound) : ExpOracleProg :=
  seqList [
    .assign 11 (.const []),
    .assign 12 (.polyEval t_M 0),
    .assign 13 (.polyEval jW 0),
    .assign 14 (.padTo 11 12),
    .assign 15 (.padTo 11 13),
    .assign 10 (.append 14 15),
    .assign 10 (.pushBit false 10),
    .assign 10 (.pair 0 10),
    .assign 1 (.polyEval pAdv 10),
    .assign 1 (.succBin 1),
    .assign 2 (.const []),
    .assign 6 (.const [false]),
    .assign 7 (.const [])
  ]

/-- Full concrete Buhrman–Homer self-verifying advice tournament `ExpOracleProg`: computes
`L_a = pAdv.eval (auxLen t_M jW |x|)`, enumerates all candidates `a` of length `≤ L_a`, runs
self-verification and lockstep pairwise duels, and replays `P_M(x)` under the surviving champion
advice into register `0`. -/
def tournamentProg (P_M P_adv : ExpOracleProg) (t_M jW wBound pAdv : PolyBound) : ExpOracleProg :=
  .seq (tournamentInitProg t_M jW pAdv)
    (.seq (.loop 1 (tournamentOuterBody P_M P_adv t_M jW wBound))
      (callSub2 16 (replayWithAdvProg P_M P_adv t_M jW) 0 7 0))

/-- Pure arithmetic bound collapsing the nested tournament step counts into `2 ^ (6 * p + 20)`. -/
private theorem tournament_cost_expBound (pBaseVal n m L_a B_M W_M Cadv K
    rMaxM rMaxV rMaxD rMaxR cInit cLoop cRep : Nat)
    (hE_eq : 1 ≤ 2 ^ pBaseVal)
    (hn : n ≤ 2 ^ pBaseVal) (hm : m ≤ 2 ^ pBaseVal) (hLa : L_a ≤ 2 ^ pBaseVal)
    (hB : B_M ≤ 2 ^ pBaseVal) (hW : W_M ≤ 2 ^ pBaseVal) (h2La : 2 ^ L_a ≤ 2 ^ pBaseVal)
    (hK : K ≤ 2 ^ pBaseVal) (hCadv : Cadv ≤ 40 * 2 ^ pBaseVal)
    (hRm : rMaxM + rMaxV + rMaxD + rMaxR + 100 ≤ K)
    (hInit : cInit ≤ 12 * m + 4 * L_a + 30)
    (hLoop : cLoop ≤ (L_a + 1) * (2 ^ L_a *
      ((rMaxV + 4 * n + 4 * L_a +
          3 * ((max rMaxM 2) + 4 * n + 2 * L_a + 30 +
            B_M * (W_M * (Cadv + 4 * W_M + 15) + Cadv + 12 * B_M + 10 * W_M + 65)) + 15) +
       (rMaxD + 4 * n + 4 * (2 * L_a + 2 + L_a) +
          3 * ((max rMaxM 2) + 4 * n + 10 * (L_a + L_a) + 40 +
            B_M * (2 * Cadv + 2 * B_M + 2 * (L_a + L_a) + 25)) + 15) +
       12 * L_a + 4 * 2 ^ L_a + 40) + 6 * L_a + 12))
    (hRep : cRep ≤ rMaxR + 4 * n + 4 * L_a +
      3 * ((max rMaxM 2) + 4 * n + 2 * L_a + 20 + B_M * (Cadv + 2 * B_M + 5)) + 15) :
    cInit + ((cLoop + (L_a + 1) + 1) + cRep) ≤ 2 ^ (6 * pBaseVal + 20) := by
  set E := 2 ^ pBaseVal
  have hE2 : E ≤ E * E := Nat.le_mul_of_pos_right _ hE_eq
  have hE3 : E * E ≤ E * E * E := Nat.le_mul_of_pos_right _ hE_eq
  have hE4 : E * E * E ≤ E * E * E * E := Nat.le_mul_of_pos_right _ hE_eq
  have hE5 : E * E * E * E ≤ E * E * E * E * E := Nat.le_mul_of_pos_right _ hE_eq
  have hE6 : E * E * E * E * E ≤ E * E * E * E * E * E := Nat.le_mul_of_pos_right _ hE_eq
  have hmaxM : max rMaxM 2 ≤ E := by omega
  have hmul_W : W_M * (Cadv + 4 * W_M + 15) ≤ E * (59 * E) :=
    Nat.mul_le_mul hW (by omega)
  have h1 : E * (59 * E) = 59 * (E * E) := by ring
  have hmul_BW : B_M * (W_M * (Cadv + 4 * W_M + 15) + Cadv + 12 * B_M + 10 * W_M + 65) ≤
      E * (186 * (E * E)) := Nat.mul_le_mul hB (by omega)
  have h2 : E * (186 * (E * E)) = 186 * (E * E * E) := by ring
  have hmul_BD : B_M * (2 * Cadv + 2 * B_M + 2 * (L_a + L_a) + 25) ≤ E * (111 * E) :=
    Nat.mul_le_mul hB (by omega)
  have h3 : E * (111 * E) = 111 * (E * E) := by ring
  have hmul_BR : B_M * (Cadv + 2 * B_M + 5) ≤ E * (47 * E) :=
    Nat.mul_le_mul hB (by omega)
  have h4 : E * (47 * E) = 47 * (E * E) := by ring
  have hCver : rMaxV + 4 * n + 4 * L_a +
      3 * ((max rMaxM 2) + 4 * n + 2 * L_a + 30 +
        B_M * (W_M * (Cadv + 4 * W_M + 15) + Cadv + 12 * B_M + 10 * W_M + 65)) + 15 ≤
      600 * (E * E * E) := by omega
  have hCduel : rMaxD + 4 * n + 4 * (2 * L_a + 2 + L_a) +
      3 * ((max rMaxM 2) + 4 * n + 10 * (L_a + L_a) + 40 +
        B_M * (2 * Cadv + 2 * B_M + 2 * (L_a + L_a) + 25)) + 15 ≤
      600 * (E * E * E) := by omega
  have hInner_mul : 2 ^ L_a *
      ((rMaxV + 4 * n + 4 * L_a +
          3 * ((max rMaxM 2) + 4 * n + 2 * L_a + 30 +
            B_M * (W_M * (Cadv + 4 * W_M + 15) + Cadv + 12 * B_M + 10 * W_M + 65)) + 15) +
       (rMaxD + 4 * n + 4 * (2 * L_a + 2 + L_a) +
          3 * ((max rMaxM 2) + 4 * n + 10 * (L_a + L_a) + 40 +
            B_M * (2 * Cadv + 2 * B_M + 2 * (L_a + L_a) + 25)) + 15) +
       12 * L_a + 4 * 2 ^ L_a + 40) ≤ E * (1260 * (E * E * E)) :=
    Nat.mul_le_mul h2La (by omega)
  have h5 : E * (1260 * (E * E * E)) = 1260 * (E * E * E * E) := by ring
  have hLoop_mul : cLoop ≤ (2 * E) * (1280 * (E * E * E * E)) :=
    le_trans hLoop (Nat.mul_le_mul (by omega) (by omega))
  have h6 : (2 * E) * (1280 * (E * E * E * E)) = 2560 * (E * E * E * E * E) := by ring
  have hsum : cInit + ((cLoop + (L_a + 1) + 1) + cRep) ≤ 3000 * (E * E * E * E * E * E) := by omega
  have h3000 : 3000 ≤ 2 ^ 20 := by decide
  have hE6_eq : E * E * E * E * E * E = 2 ^ (6 * pBaseVal) := by
    dsimp only [E]
    rw [show 6 * pBaseVal = pBaseVal + pBaseVal + pBaseVal + pBaseVal + pBaseVal + pBaseVal by omega]
    simp only [Nat.pow_add]
  have hpow : 3000 * (E * E * E * E * E * E) ≤ 2 ^ (6 * pBaseVal + 20) := by
    rw [hE6_eq, Nat.pow_add, Nat.mul_comm (2 ^ (6 * pBaseVal))]
    exact Nat.mul_le_mul_right (2 ^ (6 * pBaseVal)) h3000
  exact le_trans hsum hpow

/-- **Concrete Self-Verifying Advice Tournament in `EXP^{O_base}`:**
Given an exponential-time oracle machine `P_M` deciding `L` with oracle
`A φ := prefixOracle wBound B (pairWord φ [])` (equivalently `∃ w` of length `wBound |φ|` with
`B (pairWord φ w) = true`), if its auxiliary answer-and-prefix-witness language `auxLang` lies in
`InEXPPoly`, then `L` lies in `InEXPOracle (fun u => !B u)` via `tournamentProg`. -/
theorem adviceTournament_in_EXPOracle
    (P_M : ExpOracleProg) (t_M wBound : PolyBound) (B L : Word → Bool)
    (hMcost : ∀ (R : Nat → Word → Bool) (x : Word),
      execCostStep R P_M (initRegs x) 0 ≤ expBound t_M x.length)
    (hMdec : ∀ x : Word,
      wordToBool (execRegsStep (fun _ φ => prefixOracle wBound B (pairWord φ []))
        P_M (initRegs x) 0 0) = L x)
    (hAuxPoly : InEXPPoly (auxLang P_M t_M wBound B)) :
    InEXPOracle (fun u => !B u) L := by
  rcases hAuxPoly with ⟨P_adv, pAdv, pTime, adv, hf, hAdvLen, hAdvCost, hAdvDec⟩
  let jW := wBound.expOfPoly t_M
  let A : Word → Bool := fun φ => prefixOracle wBound B (pairWord φ [])
  let O_base : Word → Bool := fun u => !B u
  let P_ver := verifyCandidateProg P_M P_adv t_M jW wBound
  let P_duel := duelCandidatesProg P_M P_adv t_M jW
  let P_rep := replayWithAdvProg P_M P_adv t_M jW
  let P_tour := tournamentProg P_M P_adv t_M jW wBound pAdv
  let K : Nat := P_M.maxReg + P_adv.maxReg + P_ver.maxReg + P_duel.maxReg + P_rep.maxReg + 100
  let pM := auxLenPoly t_M jW
  let pBase : PolyBound :=
    (((((t_M.add jW).add (pAdv.comp pM)).add (pTime.comp pM)).add pM).add PolyBound.id).add
      (PolyBound.const K)
  let pTotal : PolyBound := (pBase.scale 6).add (PolyBound.const 20)
  have hBase_ge : ∀ n : Nat,
      t_M.eval n ≤ pBase.eval n ∧ jW.eval n ≤ pBase.eval n ∧
      (pAdv.comp pM).eval n ≤ pBase.eval n ∧ (pTime.comp pM).eval n ≤ pBase.eval n ∧
      pM.eval n ≤ pBase.eval n ∧ n ≤ pBase.eval n ∧ K ≤ pBase.eval n := by
    intro n
    have h1 := PolyBound.add_le_eval t_M jW n
    have h2 := PolyBound.add_le_eval (t_M.add jW) (pAdv.comp pM) n
    have h3 := PolyBound.add_le_eval ((t_M.add jW).add (pAdv.comp pM)) (pTime.comp pM) n
    have h4 := PolyBound.add_le_eval (((t_M.add jW).add (pAdv.comp pM)).add (pTime.comp pM)) pM n
    have h5 := PolyBound.add_le_eval
      ((((t_M.add jW).add (pAdv.comp pM)).add (pTime.comp pM)).add pM) PolyBound.id n
    have h6 := PolyBound.add_le_eval
      (((((t_M.add jW).add (pAdv.comp pM)).add (pTime.comp pM)).add pM).add PolyBound.id)
      (PolyBound.const K) n
    have hid := PolyBound.le_id_eval n
    have hK := PolyBound.le_const_eval K n
    dsimp only [pBase]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hSound : ∀ φ w, w.length = wBound.eval φ.length → O_base (pairWord φ w) = false → A φ = true := by
    intro φ w hw hO
    dsimp only [O_base] at hO
    have hB : B (pairWord φ w) = true := by cases h : B (pairWord φ w) <;> simp [h] at hO ⊢
    exact (prefixOracle_nil_iff wBound B φ).mpr ⟨w, hw, hB⟩
  -- Unified inner + outer loop invariant over ANY reply stream `R`
  have hTourRun : ∀ (R : Nat → Word → Bool) (x : Word),
      let res := execProgStep R P_tour (initRegs x) 0
      res.2.1 ≤ expBound pTotal x.length ∧
      ((∀ q u, R q u = O_base u) → wordToBool (res.1 0) = L x) := by
    intro R x
    set n := x.length
    set m := auxLen t_M jW n
    set L_a := pAdv.eval m
    set B_M := expBound t_M n
    set W_M := expBound jW n
    set Cadv := advCallBound P_adv t_M jW pAdv pTime n
    set E := expBound pBase n
    have hE_pos : 1 ≤ E := Nat.one_le_pow _ _ (by omega)
    have hBge := hBase_ge n
    have hm_le_pM : m ≤ pM.eval n := auxLen_le_poly t_M jW n
    have hLa_le_base : L_a ≤ pBase.eval n :=
      le_trans (pAdv.eval_mono hm_le_pM) (le_trans (PolyBound.comp_le_eval pAdv pM n) hBge.2.2.1)
    have hPT_le_base : pTime.eval m ≤ pBase.eval n :=
      le_trans (pTime.eval_mono hm_le_pM) (le_trans (PolyBound.comp_le_eval pTime pM n) hBge.2.2.2.1)
    have hB_le_E : B_M ≤ E := Nat.pow_le_pow_right (by omega) hBge.1
    have hW_le_E : W_M ≤ E := Nat.pow_le_pow_right (by omega) hBge.2.1
    have h2La_le_E : 2 ^ L_a ≤ E := Nat.pow_le_pow_right (by omega) hLa_le_base
    have hPT_le_E : expBound pTime m ≤ E := Nat.pow_le_pow_right (by omega) hPT_le_base
    have hbase_le_E : pBase.eval n ≤ E := poly_le_exp pBase n
    have hn_le_E : n ≤ E := le_trans hBge.2.2.2.2.2.1 hbase_le_E
    have hm_le_E : m ≤ E := le_trans hm_le_pM (le_trans hBge.2.2.2.2.1 hbase_le_E)
    have hLa_le_E : L_a ≤ E := le_trans hLa_le_base hbase_le_E
    have hK_le_E : K ≤ E := le_trans hBge.2.2.2.2.2.2 hbase_le_E
    have hCadv_le : Cadv ≤ 40 * E := by
      have hm_eq : auxLen t_M jW n = m := rfl
      have hLa_eq : pAdv.eval m = L_a := rfl
      dsimp only [Cadv, advCallBound]
      rw [hm_eq, hLa_eq]
      dsimp only [K] at hK_le_E; omega
    -- Uniform upper bounds for subroutine calls
    let Cver : Nat := P_ver.maxReg + 4 * n + 4 * L_a +
      3 * ((max P_M.maxReg 2) + 4 * n + 2 * L_a + 30 +
        B_M * (W_M * (Cadv + 4 * W_M + 15) + Cadv + 12 * B_M + 10 * W_M + 65)) + 15
    let Cduel : Nat := P_duel.maxReg + 4 * n + 4 * (2 * L_a + 2 + L_a) +
      3 * ((max P_M.maxReg 2) + 4 * n + 10 * (L_a + L_a) + 40 +
        B_M * (2 * Cadv + 2 * B_M + 2 * (L_a + L_a) + 25)) + 15
    let Cinner : Nat := Cver + Cduel + 12 * L_a + 4 * 2 ^ L_a + 40
    let aStar : Word := adv m
    have haStar_len : aStar.length ≤ L_a := hAdvLen m
    have haStar_dec : ∀ tag t j, t < B_M → j < W_M →
        advBit P_adv t_M jW aStar tag x t j = auxLang P_M t_M wBound B (encodeAux t_M jW tag x t j) := by
      intro tag t j _ _
      dsimp only [advBit, aStar]
      have hlen : (encodeAux t_M jW tag x t j).length = m := encodeAux_length t_M jW tag x t j
      have hdec := hAdvDec (encodeAux t_M jW tag x t j)
      rw [hlen] at hdec; exact hdec
    have haStar_tv := trueAdvice_verified_and_truthful P_M P_adv t_M wBound B hMcost x aStar haStar_dec
    let CandVer : Word → Prop := fun a =>
      candVerifiedStep P_adv t_M jW wBound O_base a x P_M (initRegs x) 0 = true
    let CandTruth : Word → Prop := fun a =>
      candTruthStep A (fun q => advBit P_adv t_M jW a false x q 0) P_M (initRegs x) 0 = true
    -- Single inner iteration lemma
    have hInnerStep : ∀ (len idx : Nat) (regs : Regs) (q : Nat) (hasC : Bool) (champ : Word),
        len ≤ L_a → idx < 2 ^ len →
        regs 0 = x → regs 2 = natToBits len → regs 4 = natToBits idx →
        regs 6 = [hasC] → regs 7 = champ → champ.length ≤ L_a →
        ((∀ q' u, R q' u = O_base u) → hasC = true → CandVer champ) →
        ((∀ q' u, R q' u = O_base u) →
          (aStar.length < len ∨ (aStar.length = len ∧ bitsToNat aStar < idx)) →
          hasC = true ∧ CandTruth champ) →
        let res := execProgStep R (tournamentInnerBody P_M P_adv t_M jW wBound) regs q
        res.1 0 = x ∧ res.1 2 = natToBits len ∧ res.1 4 = natToBits (idx + 1) ∧
        (∃ hasC' champ', res.1 6 = [hasC'] ∧ res.1 7 = champ' ∧ champ'.length ≤ L_a ∧
          ((∀ q' u, R q' u = O_base u) → hasC' = true → CandVer champ') ∧
          ((∀ q' u, R q' u = O_base u) →
            (aStar.length < len ∨ (aStar.length = len ∧ bitsToNat aStar < idx + 1)) →
            hasC' = true ∧ CandTruth champ')) ∧
        res.2.1 ≤ Cinner := by
      intro len idx regs q hasC champ hlen hidx hr0 hr2 hr4 hr6 hr7 hclen hSafe hTruth
      have hlen_le : (natToBits len).length ≤ L_a := le_trans (natToBits_length_le len) hlen
      have h2len_le : 2 ^ len ≤ 2 ^ L_a := Nat.pow_le_pow_right (by omega) hlen
      have hidx_len : (natToBits idx).length ≤ 2 ^ L_a :=
        le_trans (natToBits_length_le idx) (le_trans (Nat.le_of_lt hidx) h2len_le)
      have hidx1_len : (natToBits (idx + 1)).length ≤ 2 ^ L_a :=
        le_trans (natToBits_length_le (idx + 1)) (le_trans hidx h2len_le)
      set cand : Word := natToBitsFixed len idx
      have hcand_len : cand.length = len := natToBitsFixed_length len idx
      have hpad : padWord (natToBits idx) len = cand := padWord_natToBits_eq_fixed hidx
      set s1 := regUpdate regs 5 cand
      have hs1 : execProgStep R (.assign 5 (.padTo 4 2)) regs q =
          (s1, len + ((natToBits idx).length + (natToBits len).length) + 1, q) := by
        simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, hr4, hr2, bitsToNat_natToBits,
          hpad, hcand_len, s1]
      have hs1_ne : ∀ r, r ≠ 5 → s1 r = regs r := fun r hr => regUpdate_other _ hr _
      have hs1_5 : s1 5 = cand := regUpdate_self ..
      have hcallV := execProgStep_callSub2 R 16 P_ver 0 5 8 (by omega) (by omega) (by omega) s1 q
      rcases hcallV with ⟨hvr, hvc, hvq⟩
      rw [hs1_ne 0 (by omega), hr0, hs1_5] at hvr hvc hvq
      have hver := execProgStep_verifyCandidateProg R P_M P_adv hf t_M wBound pAdv pTime hMcost hAdvCost
        x cand q (by rw [hcand_len]; exact hlen)
      rcases hver with ⟨⟨vOk, hv0⟩, hvCost, hvO⟩
      set s2 := (execProgStep R (callSub2 16 P_ver 0 5 8) s1 q).1
      set q2 := (execProgStep R (callSub2 16 P_ver 0 5 8) s1 q).2.2
      have hs2_lt : ∀ r < 16, r ≠ 8 → s2 r = s1 r := fun r hr h8 => by
        rw [hvr r hr, regUpdate_other _ h8]
      have hs2_8 : s2 8 = [vOk] := by rw [hvr 8 (by omega), regUpdate_self]; exact hv0
      have hvCost_le : (execProgStep R (callSub2 16 P_ver 0 5 8) s1 q).2.1 ≤ Cver := by
        dsimp only [Cver, P_ver, jW, B_M, W_M, Cadv, n] at hvCost hvc ⊢; omega
      -- Now evaluate the `.ite 8 ... .skip`
      let iteP : ExpOracleProg := .ite 8
        (.ite 6 (seqList [.assign 9 (.pair 7 5), callSub2 16 P_duel 0 9 7])
          (seqList [.assign 7 (.copy 5), .assign 6 (.const [true])])) .skip
      have hiteP : let ri := execProgStep R iteP s2 q2
          ri.1 0 = x ∧ ri.1 2 = natToBits len ∧ ri.1 4 = natToBits idx ∧
          (∃ hasC' champ', ri.1 6 = [hasC'] ∧ ri.1 7 = champ' ∧ champ'.length ≤ L_a ∧
            ((∀ q' u, R q' u = O_base u) → hasC' = true → CandVer champ') ∧
            ((∀ q' u, R q' u = O_base u) →
              (aStar.length < len ∨ (aStar.length = len ∧ bitsToNat aStar < idx + 1)) →
              hasC' = true ∧ CandTruth champ')) ∧
          ri.2.1 ≤ Cduel + 8 * L_a + 20 := by
        cases hvOk : vOk with
        | false =>
          have hrun : execProgStep R iteP s2 q2 = (s2, 2, q2) := by
            conv_lhs => dsimp only [iteP]; rw [execProgStep]; simp only [hs2_8, hvOk, wordToBool,
              List.headD_cons, Bool.false_eq_true, ite_false]
            simp only [execProgStep]
          rw [hrun]; dsimp only
          refine ⟨by rw [hs2_lt 0 (by omega) (by omega), hs1_ne 0 (by omega), hr0],
            by rw [hs2_lt 2 (by omega) (by omega), hs1_ne 2 (by omega), hr2],
            by rw [hs2_lt 4 (by omega) (by omega), hs1_ne 4 (by omega), hr4],
            ⟨hasC, champ, by rw [hs2_lt 6 (by omega) (by omega), hs1_ne 6 (by omega), hr6],
              by rw [hs2_lt 7 (by omega) (by omega), hs1_ne 7 (by omega), hr7], hclen, hSafe,
              fun hRO hvis => by
                have hne_now : ¬(aStar.length = len ∧ bitsToNat aStar = idx) := by
                  intro ⟨hl, hb⟩
                  have hceq : cand = aStar := by
                    dsimp only [cand]; rw [← hl, ← hb]; exact natToBitsFixed_bitsToNat aStar
                  have hvEq := hvO O_base hRO
                  rw [hv0, hvOk, hceq] at hvEq
                  have hT := haStar_tv.2
                  rw [hT] at hvEq; cases hvEq
                exact hTruth hRO (by omega)⟩, by omega⟩
        | true =>
          have hCandVer : (∀ q' u, R q' u = O_base u) → CandVer cand := by
            intro hRO
            have hvEq := hvO O_base hRO
            rw [hv0, hvOk] at hvEq
            exact (List.cons.inj hvEq).1.symm
          cases hhas : hasC with
          | false =>
            set t1 := regUpdate s2 7 cand
            set t2 := regUpdate t1 6 [true]
            have ht1 : execProgStep R (.assign 7 (.copy 5)) s2 q2 = (t1, 2 * len + 1, q2) := by
              have hs2_5 : s2 5 = cand := by rw [hs2_lt 5 (by omega) (by omega), hs1_5]
              simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, hs2_5, hcand_len, t1]; omega
            have ht2 : execProgStep R (.assign 6 (.const [true])) t1 q2 = (t2, 2, q2) := by
              simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, t2]
            have hs2_6 : s2 6 = [false] := by
              rw [hs2_lt 6 (by omega) (by omega), hs1_ne 6 (by omega), hr6, hhas]
            have hrun : execProgStep R iteP s2 q2 = (t2, ((2 * len + 1) + 2) + 1 + 1, q2) := by
              conv_lhs => dsimp only [iteP]; rw [execProgStep]; simp only [hs2_8, hvOk, wordToBool,
                List.headD_cons, ite_true]
              conv_lhs => rw [execProgStep]; simp only [hs2_6, wordToBool, List.headD_cons,
                Bool.false_eq_true, ite_false, seqList]
              rw [execProgStep_seq_parts _ _ _ _ t1 _ q2 (by rw [ht1]) (by rw [ht1]), ht1, ht2]; simp
            rw [hrun]; dsimp only
            have ht2_lo : ∀ r < 16, r ≠ 6 → r ≠ 7 → r ≠ 8 → t2 r = s1 r := fun r hr h6 h7 h8 => by
              dsimp only [t2, t1]; rw [regUpdate_other _ h6, regUpdate_other _ h7, hs2_lt r hr h8]
            refine ⟨by rw [ht2_lo 0 (by omega) (by omega) (by omega) (by omega), hs1_ne 0 (by omega), hr0],
              by rw [ht2_lo 2 (by omega) (by omega) (by omega) (by omega), hs1_ne 2 (by omega), hr2],
              by rw [ht2_lo 4 (by omega) (by omega) (by omega) (by omega), hs1_ne 4 (by omega), hr4],
              ⟨true, cand, regUpdate_self .., by dsimp only [t2, t1]; rw [regUpdate_other _ (by omega), regUpdate_self],
                by omega, fun hRO _ => hCandVer hRO, fun hRO hvis => by
                  have hprev : ¬(aStar.length < len ∨ (aStar.length = len ∧ bitsToNat aStar < idx)) := by
                    intro hp; have := (hTruth hRO hp).1; rw [hhas] at this; cases this
                  have hnow : aStar.length = len ∧ bitsToNat aStar = idx := by omega
                  have hceq : cand = aStar := by
                    dsimp only [cand]; rw [← hnow.1, ← hnow.2]; exact natToBitsFixed_bitsToNat aStar
                  exact ⟨rfl, by rw [hceq]; exact haStar_tv.1⟩⟩, by omega⟩
          | true =>
            have hs2_5 : s2 5 = cand := by rw [hs2_lt 5 (by omega) (by omega), hs1_5]
            have hs2_6 : s2 6 = [true] := by
              rw [hs2_lt 6 (by omega) (by omega), hs1_ne 6 (by omega), hr6, hhas]
            have hs2_7 : s2 7 = champ := by
              rw [hs2_lt 7 (by omega) (by omega), hs1_ne 7 (by omega), hr7]
            set t1 := regUpdate s2 9 (pairWord champ cand)
            have ht1 : execProgStep R (.assign 9 (.pair 7 5)) s2 q2 =
                (t1, (pairWord champ cand).length + (champ.length + len) + 1, q2) := by
              simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, hs2_7, hs2_5, hcand_len, t1]
            have hcallD := execProgStep_callSub2 R 16 P_duel 0 9 7 (by omega) (by omega) (by omega) t1 q2
            rcases hcallD with ⟨hdr, hdc, hdq⟩
            have ht1_0 : t1 0 = x := by
              dsimp only [t1]; rw [regUpdate_other _ (by omega), hs2_lt 0 (by omega) (by omega),
                hs1_ne 0 (by omega), hr0]
            have ht1_9 : t1 9 = pairWord champ cand := regUpdate_self ..
            rw [ht1_0, ht1_9] at hdr hdc hdq
            have hduel := execProgStep_duelCandidatesProg R P_M P_adv hf t_M jW pAdv pTime
              hMcost hAdvCost x champ cand q2 hclen (by rw [hcand_len]; exact hlen)
            rcases hduel with ⟨hd0, _, hdCost⟩
            set dRes := execProgStep R (callSub2 16 P_duel 0 9 7) t1 q2
            let fA : Nat → Bool := fun q => advBit P_adv t_M jW champ false x q 0
            let fB : Nat → Bool := fun q => advBit P_adv t_M jW cand false x q 0
            let win : Word := match duelOutcomeStep fA fB P_M (initRegs x) 0 with
              | some false => cand | _ => champ
            have hwin_eq : dRes.1 7 = win := by rw [hdr 7 (by omega), regUpdate_self]; exact hd0
            have hwin_len : win.length ≤ L_a := by
              dsimp only [win]; cases duelOutcomeStep fA fB P_M (initRegs x) 0 with
              | none => exact hclen
              | some b => cases b with | false => dsimp only; omega | true => exact hclen
            have hpl : (pairWord champ cand).length ≤ 2 * L_a + 2 + L_a := by
              rw [pairWord_length, hcand_len]; omega
            have hdCost_le : dRes.2.1 ≤ Cduel := by
              have hmul : B_M * (2 * Cadv + 2 * B_M + 2 * (champ.length + cand.length) + 25) ≤
                  B_M * (2 * Cadv + 2 * B_M + 2 * (L_a + L_a) + 25) :=
                Nat.mul_le_mul_left _ (by omega)
              dsimp only [dRes, Cduel, P_duel, B_M, Cadv, n] at hdc hdCost hmul ⊢; omega
            have hrun : execProgStep R iteP s2 q2 =
                (dRes.1, ((pairWord champ cand).length + (champ.length + len) + 1 + dRes.2.1) + 1 + 1,
                  dRes.2.2) := by
              conv_lhs => dsimp only [iteP]; rw [execProgStep]; simp only [hs2_8, hvOk, wordToBool,
                List.headD_cons, ite_true]
              conv_lhs => rw [execProgStep]; simp only [hs2_6, wordToBool, List.headD_cons,
                ite_true, seqList]
              rw [execProgStep_seq_parts _ _ _ _ t1 _ q2 (by rw [ht1]) (by rw [ht1]), ht1]
            rw [hrun]; dsimp only
            have hd_lo : ∀ r < 16, r ≠ 7 → r ≠ 8 → r ≠ 9 → dRes.1 r = s1 r := fun r hr h7 h8 h9 => by
              rw [hdr r hr, regUpdate_other _ h7]; dsimp only [t1]; rw [regUpdate_other _ h9, hs2_lt r hr h8]
            refine ⟨by rw [hd_lo 0 (by omega) (by omega) (by omega) (by omega), hs1_ne 0 (by omega), hr0],
              by rw [hd_lo 2 (by omega) (by omega) (by omega) (by omega), hs1_ne 2 (by omega), hr2],
              by rw [hd_lo 4 (by omega) (by omega) (by omega) (by omega), hs1_ne 4 (by omega), hr4],
              ⟨true, win, by rw [hd_lo 6 (by omega) (by omega) (by omega) (by omega), hs1_ne 6 (by omega), hr6, hhas],
                hwin_eq, hwin_len, fun hRO _ => by
                  dsimp only [win]; cases duelOutcomeStep fA fB P_M (initRegs x) 0 with
                  | none => exact hSafe hRO hhas
                  | some b => cases b with | false => exact hCandVer hRO | true => exact hSafe hRO hhas,
                fun hRO hvis => by
                  refine ⟨rfl, ?_⟩
                  have hOr : CandTruth champ ∨ CandTruth cand := by
                    by_cases hp : aStar.length < len ∨ (aStar.length = len ∧ bitsToNat aStar < idx)
                    · exact Or.inl (hTruth hRO hp).2
                    · have hnow : aStar.length = len ∧ bitsToNat aStar = idx := by omega
                      have hceq : cand = aStar := by
                        dsimp only [cand]; rw [← hnow.1, ← hnow.2]; exact natToBitsFixed_bitsToNat aStar
                      exact Or.inr (by rw [hceq]; exact haStar_tv.1)
                  exact duelOutcomeStep_preserves_truth P_adv t_M jW wBound A O_base hSound
                    champ cand x P_M (initRegs x) 0 (hSafe hRO hhas) (hCandVer hRO) hOr⟩,
              by omega⟩
      set ri := execProgStep R iteP s2 q2
      rcases hiteP with ⟨hi0, hi2, hi4, ⟨hasC', champ', hi6, hi7, hcl', hS', hT'⟩, hiCost⟩
      have hbody : tournamentInnerBody P_M P_adv t_M jW wBound =
          .seq (.assign 5 (.padTo 4 2))
            (.seq (callSub2 16 P_ver 0 5 8) (.seq iteP (.assign 4 (.succBin 4)))) := rfl
      rw [hbody]
      rw [execProgStep_seq_parts _ _ _ _ s1 _ q (by rw [hs1]) (by rw [hs1]), hs1]; dsimp only
      rw [execProgStep_seq_parts _ _ _ _ s2 _ q2 rfl rfl]; dsimp only
      rw [execProgStep_seq_parts _ _ _ _ ri.1 _ ri.2.2 rfl rfl]; dsimp only
      simp only [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, hi4, bitsToNat_natToBits]
      refine ⟨by rw [regUpdate_other _ (by omega), hi0],
        by rw [regUpdate_other _ (by omega), hi2], regUpdate_self ..,
        ⟨hasC', champ', by rw [regUpdate_other _ (by omega), hi6],
          by rw [regUpdate_other _ (by omega), hi7], hcl', hS', hT'⟩,
        by dsimp only [Cinner, ri] at hiCost ⊢; omega⟩
    -- Inner loop induction over `k` steps starting from `idx`
    have hInnerLoop : ∀ (len k idx : Nat) (regs : Regs) (q : Nat) (hasC : Bool) (champ : Word),
        len ≤ L_a → idx + k ≤ 2 ^ len →
        regs 0 = x → regs 2 = natToBits len → regs 4 = natToBits idx →
        regs 6 = [hasC] → regs 7 = champ → champ.length ≤ L_a →
        ((∀ q' u, R q' u = O_base u) → hasC = true → CandVer champ) →
        ((∀ q' u, R q' u = O_base u) →
          (aStar.length < len ∨ (aStar.length = len ∧ bitsToNat aStar < idx)) →
          hasC = true ∧ CandTruth champ) →
        let l := execLoop (execProgStep R (tournamentInnerBody P_M P_adv t_M jW wBound)) k regs q
        l.1 0 = x ∧ l.1 2 = natToBits len ∧ l.1 4 = natToBits (idx + k) ∧
        (∃ hasC' champ', l.1 6 = [hasC'] ∧ l.1 7 = champ' ∧ champ'.length ≤ L_a ∧
          ((∀ q' u, R q' u = O_base u) → hasC' = true → CandVer champ') ∧
          ((∀ q' u, R q' u = O_base u) →
            (aStar.length < len ∨ (aStar.length = len ∧ bitsToNat aStar < idx + k)) →
            hasC' = true ∧ CandTruth champ')) ∧
        l.2.1 ≤ k * Cinner := by
      intro len k; induction k with
      | zero =>
        intro idx regs q hasC champ _ _ hr0 hr2 hr4 hr6 hr7 hcl hS hT
        exact ⟨hr0, hr2, hr4, ⟨hasC, champ, hr6, hr7, hcl, hS, hT⟩, by simp [execLoop]⟩
      | succ k ihk =>
        intro idx regs q hasC champ hlen hik hr0 hr2 hr4 hr6 hr7 hcl hS hT
        simp only [execLoop]
        rcases hInnerStep len idx regs q hasC champ hlen (by omega) hr0 hr2 hr4 hr6 hr7 hcl hS hT
          with ⟨h10, h12, h14, ⟨has1, ch1, h16, h17, h1cl, h1S, h1T⟩, h1c⟩
        rcases ihk (idx + 1) _ _ has1 ch1 hlen (by omega) h10 h12 h14 h16 h17 h1cl h1S h1T
          with ⟨h20, h22, h24, ⟨has2, ch2, h26, h27, h2cl, h2S, h2T⟩, h2c⟩
        rw [show idx + 1 + k = idx + (k + 1) by omega] at h24 h2T
        exact ⟨h20, h22, h24, ⟨has2, ch2, h26, h27, h2cl, h2S, h2T⟩, by rw [Nat.succ_mul]; omega⟩
    -- Outer loop induction over `k` lengths starting from `len`
    let Couter : Nat := 2 ^ L_a * Cinner + 6 * L_a + 12
    have hOuterLoop : ∀ (k len : Nat) (regs : Regs) (q : Nat) (hasC : Bool) (champ : Word),
        len + k ≤ L_a + 1 →
        regs 0 = x → regs 2 = natToBits len →
        regs 6 = [hasC] → regs 7 = champ → champ.length ≤ L_a →
        ((∀ q' u, R q' u = O_base u) → hasC = true → CandVer champ) →
        ((∀ q' u, R q' u = O_base u) → aStar.length < len → hasC = true ∧ CandTruth champ) →
        let l := execLoop (execProgStep R (tournamentOuterBody P_M P_adv t_M jW wBound)) k regs q
        l.1 0 = x ∧ l.1 2 = natToBits (len + k) ∧
        (∃ hasC' champ', l.1 6 = [hasC'] ∧ l.1 7 = champ' ∧ champ'.length ≤ L_a ∧
          ((∀ q' u, R q' u = O_base u) → hasC' = true → CandVer champ') ∧
          ((∀ q' u, R q' u = O_base u) → aStar.length < len + k → hasC' = true ∧ CandTruth champ')) ∧
        l.2.1 ≤ k * Couter := by
      intro k; induction k with
      | zero =>
        intro len regs q hasC champ _ hr0 hr2 hr6 hr7 hcl hS hT
        exact ⟨hr0, hr2, ⟨hasC, champ, hr6, hr7, hcl, hS, hT⟩, by simp [execLoop]⟩
      | succ k ihk =>
        intro len regs q hasC champ hlk hr0 hr2 hr6 hr7 hcl hS hT
        have hlen : len ≤ L_a := by omega
        have hlen_l : (natToBits len).length ≤ L_a := le_trans (natToBits_length_le len) hlen
        have hlen1_l : (natToBits (len + 1)).length ≤ L_a + 1 :=
          le_trans (natToBits_length_le (len + 1)) (by omega)
        set p2w : Word := List.replicate len false ++ [true]
        have hp2_len : p2w.length = len + 1 := by simp [p2w]
        have hp2_val : bitsToNat p2w = 2 ^ len := bitsToNat_pow2Bin len
        set s1 := regUpdate regs 3 p2w
        set s2 := regUpdate s1 4 []
        have hs1 : execProgStep R (.assign 3 (.pow2Bin 2)) regs q =
            (s1, (len + 1) + (natToBits len).length + 1, q) := by
          simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, hr2, bitsToNat_natToBits, s1, p2w]
        have hs2 : execProgStep R (.assign 4 (.const [])) s1 q = (s2, 1, q) := by
          simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, s2]
        have hs2_3 : s2 3 = p2w := by dsimp only [s2, s1]; rw [regUpdate_other _ (by omega), regUpdate_self]
        have hs2_ne : ∀ r, r ≠ 3 → r ≠ 4 → s2 r = regs r := fun r h3 h4 => by
          dsimp only [s2, s1]; rw [regUpdate_other _ h4, regUpdate_other _ h3]
        have hl := hInnerLoop len (2 ^ len) 0 s2 q hasC champ hlen (by omega)
          (by rw [hs2_ne 0 (by omega) (by omega), hr0])
          (by rw [hs2_ne 2 (by omega) (by omega), hr2])
          (by dsimp only [s2]; rw [regUpdate_self]; simp [natToBits])
          (by rw [hs2_ne 6 (by omega) (by omega), hr6])
          (by rw [hs2_ne 7 (by omega) (by omega), hr7]) hcl hS
          (fun hRO h => hT hRO (by omega))
        rcases hl with ⟨hl0, hl2, _, ⟨has1, ch1, hl6, hl7, h1cl, h1S, h1T⟩, hlc⟩
        have h1T' : (∀ q' u, R q' u = O_base u) → aStar.length < len + 1 →
            has1 = true ∧ CandTruth ch1 := fun hRO hlt => by
          apply h1T hRO
          by_cases hlt0 : aStar.length < len
          · exact Or.inl hlt0
          · have heq : aStar.length = len := by omega
            refine Or.inr ⟨heq, ?_⟩
            rw [Nat.zero_add, ← heq]; exact bitsToNat_lt_two_pow aStar
        set lRes := execLoop (execProgStep R (tournamentInnerBody P_M P_adv t_M jW wBound)) (2 ^ len) s2 q
        have hstep : execProgStep R (tournamentOuterBody P_M P_adv t_M jW wBound) regs q =
            (regUpdate lRes.1 2 (natToBits (len + 1)),
              ((len + 1) + (natToBits len).length + 1) +
                (1 + ((lRes.2.1 + (len + 1) + 1) +
                  ((natToBits (len + 1)).length + (natToBits len).length + 1))), lRes.2.2) := by
          unfold tournamentOuterBody; simp only [seqList]
          rw [execProgStep_seq_parts _ _ _ _ s1 _ q (by rw [hs1]) (by rw [hs1]), hs1]; dsimp only
          rw [execProgStep_seq_parts _ _ _ _ s2 _ q (by rw [hs2]) (by rw [hs2]), hs2]; dsimp only
          have hlp : execProgStep R (.loop 3 (tournamentInnerBody P_M P_adv t_M jW wBound)) s2 q =
              (lRes.1, lRes.2.1 + (len + 1) + 1, lRes.2.2) := by
            simp [execProgStep, hs2_3, hp2_val, hp2_len, lRes]
          rw [execProgStep_seq_parts _ _ _ _ lRes.1 _ lRes.2.2 (by rw [hlp]) (by rw [hlp]), hlp]; dsimp only
          simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, hl2, bitsToNat_natToBits]
        have hmul_in : 2 ^ len * Cinner ≤ 2 ^ L_a * Cinner :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hlen)
        simp only [execLoop, hstep]
        rcases ihk (len + 1) (regUpdate lRes.1 2 (natToBits (len + 1))) lRes.2.2 has1 ch1 (by omega)
          (by rw [regUpdate_other _ (by omega), hl0]) (regUpdate_self ..)
          (by rw [regUpdate_other _ (by omega), hl6]) (by rw [regUpdate_other _ (by omega), hl7])
          h1cl h1S h1T' with ⟨h20, h22, ⟨has2, ch2, h26, h27, h2cl, h2S, h2T⟩, h2c⟩
        rw [show len + 1 + k = len + (k + 1) by omega] at h22 h2T
        refine ⟨h20, h22, ⟨has2, ch2, h26, h27, h2cl, h2S, h2T⟩, ?_⟩
        dsimp only [Couter, lRes] at hlc h2c hmul_in ⊢
        rw [Nat.succ_mul]; omega
    -- Initial setup computing `r1 = natToBits (L_a + 1)`
    let pInit : ExpOracleProg := tournamentInitProg t_M jW pAdv
    have hpInit : let rI := execProgStep R pInit (initRegs x) 0
        rI.1 0 = x ∧ rI.1 1 = natToBits (L_a + 1) ∧ rI.1 2 = natToBits 0 ∧
        rI.1 6 = [false] ∧ rI.1 7 = [] ∧ rI.2.1 ≤ 12 * m + 4 * L_a + 30 := by
      have ht_len : (natToBits (t_M.eval n)).length ≤ m :=
        le_trans (natToBits_length_le _) (by dsimp only [m, auxLen]; omega)
      have hj_len : (natToBits (jW.eval n)).length ≤ m :=
        le_trans (natToBits_length_le _) (by dsimp only [m, auxLen]; omega)
      have hLa_len : (natToBits L_a).length ≤ L_a := natToBits_length_le L_a
      have hLa1_len : (natToBits (L_a + 1)).length ≤ L_a + 1 := natToBits_length_le (L_a + 1)
      set wT := padWord [] (t_M.eval n); set wJ := padWord [] (jW.eval n)
      have hwT : wT.length = t_M.eval n := padWord_length [] _
      have hwJ : wJ.length = jW.eval n := padWord_length [] _
      set u0 := pairWord x (false :: (wT ++ wJ))
      have hu0_len : u0.length = m := by
        simp [u0, pairWord_length, hwT, hwJ, m, auxLen, n]; omega
      set u1 := regUpdate (initRegs x) 11 []
      set u2 := regUpdate u1 12 (natToBits (t_M.eval n))
      set u3 := regUpdate u2 13 (natToBits (jW.eval n))
      set u4 := regUpdate u3 14 wT
      set u5 := regUpdate u4 15 wJ
      set u6 := regUpdate u5 10 (wT ++ wJ)
      set u7 := regUpdate u6 10 (false :: (wT ++ wJ))
      set u8 := regUpdate u7 10 u0
      set u9 := regUpdate u8 1 (natToBits L_a)
      set u10 := regUpdate u9 1 (natToBits (L_a + 1))
      set u11 := regUpdate u10 2 []
      set u12 := regUpdate u11 6 [false]
      set u13 := regUpdate u12 7 []
      have h0_u1 : u1 0 = x := by dsimp only [u1]; rw [regUpdate_other _ (by omega)]; simp [initRegs]
      have h0_u2 : u2 0 = x := by dsimp only [u2]; rw [regUpdate_other _ (by omega), h0_u1]
      have h0_u7 : u7 0 = x := by
        dsimp only [u7, u6, u5, u4, u3]
        rw [regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_other _ (by omega),
          regUpdate_other _ (by omega), regUpdate_other _ (by omega), h0_u2]
      have hu1 : execProgStep R (.assign 11 (.const [])) (initRegs x) 0 = (u1, 1, 0) := by
        simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, u1]
      have hu2 : execProgStep R (.assign 12 (.polyEval t_M 0)) u1 0 =
          (u2, (natToBits (t_M.eval n)).length + n + 1, 0) := by
        simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, h0_u1, u2, n]
      have hu3 : execProgStep R (.assign 13 (.polyEval jW 0)) u2 0 =
          (u3, (natToBits (jW.eval n)).length + n + 1, 0) := by
        simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, h0_u2, u3, n]
      have hu3_11 : u3 11 = [] := by
        dsimp only [u3, u2, u1]; rw [regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_self]
      have hu3_12 : u3 12 = natToBits (t_M.eval n) := by
        dsimp only [u3, u2]; rw [regUpdate_other _ (by omega), regUpdate_self]
      have hu4 : execProgStep R (.assign 14 (.padTo 11 12)) u3 0 =
          (u4, t_M.eval n + (natToBits (t_M.eval n)).length + 1, 0) := by
        simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, hu3_11, hu3_12, bitsToNat_natToBits,
          wT, hwT, u4]
      have hu4_11 : u4 11 = [] := by dsimp only [u4]; rw [regUpdate_other _ (by omega), hu3_11]
      have hu4_13 : u4 13 = natToBits (jW.eval n) := by
        dsimp only [u4, u3]; rw [regUpdate_other _ (by omega), regUpdate_self]
      have hu5 : execProgStep R (.assign 15 (.padTo 11 13)) u4 0 =
          (u5, jW.eval n + (natToBits (jW.eval n)).length + 1, 0) := by
        simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, hu4_11, hu4_13, bitsToNat_natToBits,
          wJ, hwJ, u5]
      have hu5_14 : u5 14 = wT := by dsimp only [u5, u4]; rw [regUpdate_other _ (by omega), regUpdate_self]
      have hu5_15 : u5 15 = wJ := regUpdate_self ..
      have hu6 : execProgStep R (.assign 10 (.append 14 15)) u5 0 =
          (u6, (t_M.eval n + jW.eval n) + (t_M.eval n + jW.eval n) + 1, 0) := by
        simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, hu5_14, hu5_15, hwT, hwJ, u6]
      have hu6_10 : u6 10 = wT ++ wJ := regUpdate_self ..
      have hu7 : execProgStep R (.assign 10 (.pushBit false 10)) u6 0 =
          (u7, (t_M.eval n + jW.eval n + 1) + (t_M.eval n + jW.eval n) + 1, 0) := by
        simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, hu6_10, hwT, hwJ, u7]
      have hu7_10 : u7 10 = false :: (wT ++ wJ) := regUpdate_self ..
      have hu8 : execProgStep R (.assign 10 (.pair 0 10)) u7 0 =
          (u8, m + (n + (t_M.eval n + jW.eval n + 1)) + 1, 0) := by
        simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, h0_u7, hu7_10, u0, hu0_len,
          hwT, hwJ, n, u8]
      have hu8_10 : u8 10 = u0 := regUpdate_self ..
      have hu9 : execProgStep R (.assign 1 (.polyEval pAdv 10)) u8 0 =
          (u9, (natToBits L_a).length + m + 1, 0) := by
        simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, hu8_10, hu0_len, L_a, u9]
      have hu9_1 : u9 1 = natToBits L_a := regUpdate_self ..
      have hu10 : execProgStep R (.assign 1 (.succBin 1)) u9 0 =
          (u10, (natToBits (L_a + 1)).length + (natToBits L_a).length + 1, 0) := by
        simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, hu9_1, bitsToNat_natToBits, u10]
      have hu11 : execProgStep R (.assign 2 (.const [])) u10 0 = (u11, 1, 0) := by
        simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, u11]
      have hu12 : execProgStep R (.assign 6 (.const [false])) u11 0 = (u12, 2, 0) := by
        simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, u12]
      have hu13 : execProgStep R (.assign 7 (.const [])) u12 0 = (u13, 1, 0) := by
        simp [execProgStep, evalWordOp, wordOpCost, wordOpInputLen, u13]
      dsimp only [pInit, tournamentInitProg]; simp only [seqList]
      rw [execProgStep_seq_parts _ _ _ _ u1 _ 0 (by rw [hu1]) (by rw [hu1]), hu1]; dsimp only
      rw [execProgStep_seq_parts _ _ _ _ u2 _ 0 (by rw [hu2]) (by rw [hu2]), hu2]; dsimp only
      rw [execProgStep_seq_parts _ _ _ _ u3 _ 0 (by rw [hu3]) (by rw [hu3]), hu3]; dsimp only
      rw [execProgStep_seq_parts _ _ _ _ u4 _ 0 (by rw [hu4]) (by rw [hu4]), hu4]; dsimp only
      rw [execProgStep_seq_parts _ _ _ _ u5 _ 0 (by rw [hu5]) (by rw [hu5]), hu5]; dsimp only
      rw [execProgStep_seq_parts _ _ _ _ u6 _ 0 (by rw [hu6]) (by rw [hu6]), hu6]; dsimp only
      rw [execProgStep_seq_parts _ _ _ _ u7 _ 0 (by rw [hu7]) (by rw [hu7]), hu7]; dsimp only
      rw [execProgStep_seq_parts _ _ _ _ u8 _ 0 (by rw [hu8]) (by rw [hu8]), hu8]; dsimp only
      rw [execProgStep_seq_parts _ _ _ _ u9 _ 0 (by rw [hu9]) (by rw [hu9]), hu9]; dsimp only
      rw [execProgStep_seq_parts _ _ _ _ u10 _ 0 (by rw [hu10]) (by rw [hu10]), hu10]; dsimp only
      rw [execProgStep_seq_parts _ _ _ _ u11 _ 0 (by rw [hu11]) (by rw [hu11]), hu11]; dsimp only
      rw [execProgStep_seq_parts _ _ _ _ u12 _ 0 (by rw [hu12]) (by rw [hu12]), hu12]; dsimp only
      rw [hu13]; dsimp only
      refine ⟨by dsimp only [u13, u12, u11, u10, u9, u8]; rw [regUpdate_other _ (by omega),
            regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_other _ (by omega),
            regUpdate_other _ (by omega), regUpdate_other _ (by omega)]; exact h0_u7,
        by dsimp only [u13, u12, u11, u10]; rw [regUpdate_other _ (by omega),
            regUpdate_other _ (by omega), regUpdate_other _ (by omega), regUpdate_self],
        by dsimp only [u13, u12, u11]; rw [regUpdate_other _ (by omega),
            regUpdate_other _ (by omega), regUpdate_self]; simp [natToBits],
        by dsimp only [u13, u12]; rw [regUpdate_other _ (by omega), regUpdate_self],
        regUpdate_self .., by dsimp only [m, auxLen] at ht_len hj_len ⊢; omega⟩
    -- Assemble `pInit`, `.loop 1 tournamentOuterBody`, and `callSub2 16 replayWithAdvProg 0 7 0`
    rcases hpInit with ⟨hi0, hi1, hi2, hi6, hi7, hiC⟩
    set rI := execProgStep R pInit (initRegs x) 0
    have hOut := hOuterLoop (L_a + 1) 0 rI.1 rI.2.2 false [] (by omega) hi0 hi2 hi6 hi7 (by simp)
      (fun _ h => by cases h) (fun _ h => by omega)
    rcases hOut with ⟨ho0, _, ⟨hasF, chF, ho6, ho7, hclF, hSF, hTF⟩, hoC⟩
    set rO := execLoop (execProgStep R (tournamentOuterBody P_M P_adv t_M jW wBound)) (L_a + 1) rI.1 rI.2.2
    have hloopO : execProgStep R (.loop 1 (tournamentOuterBody P_M P_adv t_M jW wBound)) rI.1 rI.2.2 =
        (rO.1, rO.2.1 + (natToBits (L_a + 1)).length + 1, rO.2.2) := by
      simp [execProgStep, hi1, bitsToNat_natToBits, rO]
    have hcallR := execProgStep_callSub2 R 16 P_rep 0 7 0 (by omega) (by omega) (by omega) rO.1 rO.2.2
    rcases hcallR with ⟨hrr, hrc, _⟩
    rw [ho0, ho7] at hrr hrc
    have hrep := execProgStep_replayWithAdvProg R P_M P_adv hf t_M jW pAdv pTime hMcost hAdvCost
      x chF rO.2.2 hclF
    rcases hrep with ⟨hrep0, _, hrepC⟩
    have hrun_full : execProgStep R P_tour (initRegs x) 0 =
        let rFin := execProgStep R (callSub2 16 P_rep 0 7 0) rO.1 rO.2.2
        (rFin.1, rI.2.1 + ((rO.2.1 + (natToBits (L_a + 1)).length + 1) + rFin.2.1), rFin.2.2) := by
      have hpt : P_tour = .seq pInit (.seq (.loop 1 (tournamentOuterBody P_M P_adv t_M jW wBound))
            (callSub2 16 P_rep 0 7 0)) := rfl
      rw [hpt]
      rw [execProgStep_seq_parts _ _ _ _ rI.1 _ rI.2.2 rfl rfl]; dsimp only
      rw [execProgStep_seq_parts _ _ _ _ rO.1 _ rO.2.2 (by rw [hloopO]) (by rw [hloopO]), hloopO]
    rw [hrun_full]; dsimp only
    refine ⟨?_, ?_⟩
    · have hLa1_l : (natToBits (L_a + 1)).length ≤ L_a + 1 := natToBits_length_le (L_a + 1)
      have hRep_b : (execProgStep R (callSub2 16 P_rep 0 7 0) rO.1 rO.2.2).2.1 ≤
          P_rep.maxReg + 4 * n + 4 * L_a +
          3 * ((max P_M.maxReg 2) + 4 * n + 2 * L_a + 20 + B_M * (Cadv + 2 * B_M + 5)) + 15 := by
        dsimp only [P_rep, B_M, Cadv, n] at hrc hrepC ⊢; omega
      have hBound := tournament_cost_expBound (pBase.eval n) n m L_a B_M W_M Cadv K
        P_M.maxReg P_ver.maxReg P_duel.maxReg P_rep.maxReg rI.2.1 rO.2.1
        (execProgStep R (callSub2 16 P_rep 0 7 0) rO.1 rO.2.2).2.1
        hE_pos hn_le_E hm_le_E hLa_le_E hB_le_E hW_le_E h2La_le_E hK_le_E hCadv_le
        (by dsimp only [K]; omega) hiC hoC hRep_b
      have hpT_ge : 6 * pBase.eval n + 20 ≤ pTotal.eval n := by
        dsimp only [pTotal]
        have hsc := PolyBound.scale_eval 6 pBase n
        have hc20 := PolyBound.le_const_eval 20 n
        have hadd := PolyBound.add_le_eval (pBase.scale 6) (PolyBound.const 20) n
        omega
      exact le_trans (by omega) (le_trans hBound (Nat.pow_le_pow_right (by omega) hpT_ge))
    · intro hRO
      have hchT : CandTruth chF := (hTF hRO (by omega)).2
      have h0eq : (execProgStep R (callSub2 16 P_rep 0 7 0) rO.1 rO.2.2).1 0 =
          (execProgStep (fun q _ => advBit P_adv t_M jW chF false x q 0) P_M (initRegs x) 0).1 0 := by
        rw [hrr 0 (by omega), regUpdate_self]; exact hrep0
      rw [h0eq, execProgStep_eq_of_candTruthStep A (fun q => advBit P_adv t_M jW chF false x q 0)
        P_M (initRegs x) 0 hchT]
      exact hMdec x
  exact ⟨P_tour, pTotal, fun R x => (hTourRun R x).1,
    fun x => (hTourRun (fun _ u => O_base u) x).2 (fun _ _ => rfl)⟩

/-- **Concrete Self-Verifying Advice Tournament in `EXP` (Base Case `k = 0` / `EXP^{NP}`):**
When the verifier `B` is in `P` (`InP B`, equivalently `InP (fun u => !B u)`), the oracle
tournament collapses `L` directly into deterministic exponential time `InEXP L` via
`inEXPSigmaP_zero_iff_inEXP`. -/
theorem adviceTournament_in_EXP
    (P_M : ExpOracleProg) (t_M wBound : PolyBound) (B L : Word → Bool)
    (hBP : InP B)
    (hMcost : ∀ (R : Nat → Word → Bool) (x : Word),
      execCostStep R P_M (initRegs x) 0 ≤ expBound t_M x.length)
    (hMdec : ∀ x : Word,
      wordToBool (execRegsStep (fun _ φ => prefixOracle wBound B (pairWord φ []))
        P_M (initRegs x) 0 0) = L x)
    (hAuxPoly : InEXPPoly (auxLang P_M t_M wBound B)) :
    InEXP L := by
  have hO_exp : InEXPOracle (fun u => !B u) L :=
    adviceTournament_in_EXPOracle P_M t_M wBound B L hMcost hMdec hAuxPoly
  have hSig0 : InEXPSigmaP 0 L :=
    ⟨fun u => !B u, (inSigmaP_zero_iff_inP _).mpr (inP_compl hBP), hO_exp⟩
  exact (inEXPSigmaP_zero_iff_inEXP L).mp hSig0

/-! ## Section 2: Flagship Theorems 1 & 2 — Buhrman–Homer (1992) Collapse Theorems -/

/-- **Flagship Theorem 2 (Inductive Step — Buhrman & Homer 1992):**
For every level `k ≥ 1` of the exponential-time polynomial-hierarchy oracle tower, if
`EXP^{Σ_k^P} ⊆ EXP/poly`, then `EXP^{Σ_k^P} ⊆ EXP^{Σ_{k-1}^P}`.

Proof architecture: given `L ∈ EXP^{Σ_k^P}` witnessed by `P_M` with `Σ_k^P` oracle `A`
(`A φ ↔ ∃ w ∈ {0,1}^{wBound(|φ|)}, B(pairWord φ w) = true` with `¬B ∈ Σ_{k-1}^P`), the auxiliary
answer-and-prefix-witness language `auxLang P_M t_M wBound B` lies in `EXP^{Σ_k^P}`
(`auxLang_in_inEXPSigmaP`), hence in `EXP/poly` by hypothesis. Running the concrete self-verifying
advice tournament `tournamentProg` over all `2^{p_adv(m)}` candidate advice strings decides `L`
with oracle `¬B ∈ Σ_{k-1}^P` in exponential time (`adviceTournament_in_EXPOracle`). -/
theorem buhrmanHomer92_expSigmaK_inductive_collapse (k : Nat) (hk : 1 ≤ k)
    (hHyp : ∀ L : Word → Bool, InEXPSigmaP k L → InEXPPoly L) :
    ∀ L : Word → Bool, InEXPSigmaP k L → InEXPSigmaP (k - 1) L := by
  cases k with
  | zero => omega
  | succ k' =>
    intro L hL
    rcases hL with ⟨A, hAsig, P_M, t_M, hMcost, hMdec⟩
    rcases hAsig with ⟨wBound, B, hB_compl, hA_iff⟩
    have hA_eq : (fun φ => prefixOracle wBound B (pairWord φ [])) = A := by
      funext φ
      apply Bool.eq_iff_iff.mpr
      rw [prefixOracle_nil_iff, hA_iff]
    have hAuxSig : InEXPSigmaP (k' + 1) (auxLang P_M t_M wBound B) :=
      auxLang_in_inEXPSigmaP P_M t_M wBound hB_compl hMcost
    have hAuxPoly : InEXPPoly (auxLang P_M t_M wBound B) := hHyp _ hAuxSig
    have hMdec' : ∀ x : Word,
        wordToBool (execRegsStep (fun _ φ => prefixOracle wBound B (pairWord φ []))
          P_M (initRegs x) 0 0) = L x := by
      intro x
      have heq : (fun (_ : Nat) (φ : Word) => prefixOracle wBound B (pairWord φ [])) =
          (fun _ φ => A φ) := by
        funext _ φ; exact congrFun hA_eq φ
      rw [heq]; exact hMdec x
    have hO_exp : InEXPOracle (fun u => !B u) L :=
      adviceTournament_in_EXPOracle P_M t_M wBound B L hMcost hMdec' hAuxPoly
    exact ⟨fun u => !B u, hB_compl, hO_exp⟩

/-- **Flagship Theorem 1 (Buhrman & Homer 1992 — Scaled-Up Karp–Lipton Collapse):**
If `EXP^{NP} ⊆ EXP/poly`, then `EXP^{NP} ⊆ EXP` (hence `EXP^{NP} = EXP`). -/
theorem buhrmanHomer92_expNP_in_expPoly_eq_exp
    (hHyp : ∀ L : Word → Bool, InEXPNP L → InEXPPoly L) :
    ∀ L : Word → Bool, InEXPNP L → InEXP L := by
  intro L hL
  have hSig0 : InEXPSigmaP 0 L :=
    buhrmanHomer92_expSigmaK_inductive_collapse 1 (by omega) hHyp L hL
  exact (inEXPSigmaP_zero_iff_inEXP L).mp hSig0

/-- Biconditional form of Flagship Theorem 1: `EXP^{NP} ⊆ EXP/poly → (∀ L, EXP^{NP} L ↔ EXP L)`. -/
theorem buhrmanHomer92_expNP_eq_exp_iff
    (hHyp : ∀ L : Word → Bool, InEXPNP L → InEXPPoly L) :
    ∀ L : Word → Bool, InEXPNP L ↔ InEXP L :=
  fun L => ⟨buhrmanHomer92_expNP_in_expPoly_eq_exp hHyp L, inEXP_subset_inEXPNP⟩

/-- Corollary 1a (`P/poly` hypothesis): `EXP^{NP} ⊆ P/poly → EXP^{NP} = EXP`. -/
theorem buhrmanHomer92_expNP_in_pPoly_eq_exp
    (hHyp : ∀ L : Word → Bool, InEXPNP L → InPPoly L) :
    ∀ L : Word → Bool, InEXPNP L → InEXP L :=
  buhrmanHomer92_expNP_in_expPoly_eq_exp (fun L hL => inPPoly_subset_inEXPPoly (hHyp L hL))

/-- Corollary 1b (sparse oracle `P^S` hypothesis): if `EXP^{NP} ⊆ P^S` for some sparse oracle `S`,
then `EXP^{NP} = EXP`. -/
theorem buhrmanHomer92_expNP_in_pSparse_eq_exp
    (hHyp : ∃ S : Word → Bool, IsSparse S ∧ ∀ L : Word → Bool, InEXPNP L → InPOracle S L) :
    ∀ L : Word → Bool, InEXPNP L → InEXP L := by
  rcases hHyp with ⟨S, hS, hSub⟩
  exact buhrmanHomer92_expNP_in_expPoly_eq_exp
    (fun L hL => inPSparse_subset_inEXPPoly hS (hSub L hL))

/-- Corollary 1c (sparse oracle polynomial-query-length `EXP^{S[poly]}` hypothesis): if
`EXP^{NP} ⊆ EXP^{S[poly]}` for some sparse oracle `S`, then `EXP^{NP} = EXP`. -/
theorem buhrmanHomer92_expNP_in_expPolyQuerySparse_eq_exp
    (hHyp : ∃ S : Word → Bool, IsSparse S ∧
      ∀ L : Word → Bool, InEXPNP L → InEXPPolyQueryOracle S L) :
    ∀ L : Word → Bool, InEXPNP L → InEXP L := by
  rcases hHyp with ⟨S, hS, hSub⟩
  exact buhrmanHomer92_expNP_in_expPoly_eq_exp
    (fun L hL => inEXPSparse_subset_inEXPPoly hS (hSub L hL))

/-- **Flagship Theorem 2 (Full Inductive Collapse — Buhrman & Homer 1992):**
If every level `j ≤ k` of `EXP^{Σ_j^P}` lies in `EXP/poly`, then `EXP^{Σ_k^P} ⊆ EXP`
(proved by downward induction on `k` via `buhrmanHomer92_expSigmaK_inductive_collapse`). -/
theorem buhrmanHomer92_expSigmaK_full_collapse :
    ∀ k : Nat, (∀ j ≤ k, ∀ L : Word → Bool, InEXPSigmaP j L → InEXPPoly L) →
      ∀ L : Word → Bool, InEXPSigmaP k L → InEXP L
  | 0, _, L, hL => (inEXPSigmaP_zero_iff_inEXP L).mp hL
  | k + 1, hHyp, L, hL => by
    have hStep : InEXPSigmaP k L :=
      buhrmanHomer92_expSigmaK_inductive_collapse (k + 1) (by omega)
        (hHyp (k + 1) (Nat.le_refl _)) L hL
    exact buhrmanHomer92_expSigmaK_full_collapse k
      (fun j hj => hHyp j (Nat.le_succ_of_le hj)) L hStep

/-- Single-hypothesis form of Flagship Theorem 2: since `EXP^{Σ_j^P} ⊆ EXP^{Σ_k^P}` for all
`j ≤ k` (`inEXPSigmaP_mono_le`), `EXP^{Σ_k^P} ⊆ EXP/poly` alone collapses `EXP^{Σ_k^P}` to `EXP`. -/
theorem buhrmanHomer92_expSigmaK_single_hyp_collapse (k : Nat)
    (hHyp : ∀ L : Word → Bool, InEXPSigmaP k L → InEXPPoly L) :
    ∀ L : Word → Bool, InEXPSigmaP k L → InEXP L :=
  buhrmanHomer92_expSigmaK_full_collapse k
    (fun _ hj L hL => hHyp L (inEXPSigmaP_mono_le hj hL))

/-- **Flagship Theorem 2 (Superpolynomial-Advice Lower Bound Contrapositive for `EXP^{NP}`):**
If `EXP^{NP} ≠ EXP`, then some language in `EXP^{NP}` requires super-polynomial advice even for
deterministic exponential-time machines (`¬ InEXPPoly L`). -/
theorem buhrmanHomer92_superpoly_advice_lb_contrapositive
    (hSep : ∃ L : Word → Bool, InEXPNP L ∧ ¬InEXP L) :
    ∃ L : Word → Bool, InEXPNP L ∧ ¬InEXPPoly L := by
  apply Classical.byContradiction
  intro hNo
  have hAll : ∀ L : Word → Bool, InEXPNP L → InEXPPoly L := by
    intro L hL
    apply Classical.byContradiction
    intro hNot
    exact hNo ⟨L, hL, hNot⟩
  rcases hSep with ⟨L, hL, hNotExp⟩
  exact hNotExp (buhrmanHomer92_expNP_in_expPoly_eq_exp hAll L hL)

/-- **Flagship Theorem 2 (Superpolynomial-Advice Lower Bound Contrapositive for `EXP^{Σ_k^P}`):**
If `EXP^{Σ_k^P} ≠ EXP`, then some language in `EXP^{Σ_k^P}` fails to lie in `EXP/poly`. -/
theorem buhrmanHomer92_expSigmaK_superpoly_advice_lb_contrapositive (k : Nat)
    (hSep : ∃ L : Word → Bool, InEXPSigmaP k L ∧ ¬InEXP L) :
    ∃ L : Word → Bool, InEXPSigmaP k L ∧ ¬InEXPPoly L := by
  apply Classical.byContradiction
  intro hNo
  have hAll : ∀ L : Word → Bool, InEXPSigmaP k L → InEXPPoly L := by
    intro L hL
    apply Classical.byContradiction
    intro hNot
    exact hNo ⟨L, hL, hNot⟩
  rcases hSep with ⟨L, hL, hNotExp⟩
  exact hNotExp (buhrmanHomer92_expSigmaK_single_hyp_collapse k hAll L hL)

/-! ## Section 3: Flagship Theorem 3 — Sharpness & Kernel-Checked `decide` Witnesses -/

/-- **Sharpness 3a (Exponential-Advice Collapse Boundary):**
With `2^n`-bit advice (`InEXPExpAdvice`), EVERY language `L : Word → Bool` — even arbitrary
non-computable languages — is decidable by the 1-instruction table-lookup program
`.assign 0 (.getBit 1 0)`. Thus polynomial advice (`|a_n| ≤ poly(n)`) is the sharp boundary of
Buhrman–Homer's collapse theorem. -/
theorem exp_advice_captures_all_languages (L : Word → Bool) : InEXPExpAdvice L := by
  let P : ExpOracleProg := .assign 0 (.getBit 1 0)
  let pTime : PolyBound := PolyBound.id.add (PolyBound.const 4)
  let adv : Nat → Word := fun n => (List.range (2 ^ n)).map (fun i => L (natToBitsFixed n i))
  refine ⟨P, pTime, adv, rfl, ?_, ?_, ?_⟩
  · intro n; simp [adv]
  · intro x a ha
    have hcost : execCostStep (fun _ _ => false) P (initRegsAdv x a) 0 =
        1 + (a.length + x.length) + 1 := by
      simp [execCostStep, execProgStep, P, evalWordOp, wordOpCost, wordOpInputLen, initRegsAdv]
    rw [hcost]
    have hlen_le : x.length ≤ 2 ^ x.length := nat_le_two_pow x.length
    have hsum : 1 + (a.length + x.length) + 1 ≤ 2 ^ (x.length + 4) := by
      have hp : 2 ^ (x.length + 4) = 2 ^ x.length * 16 := by rw [Nat.pow_add]
      have h1 : 1 ≤ 2 ^ x.length := Nat.one_le_pow _ _ (by omega)
      omega
    have hpT : x.length + 4 ≤ pTime.eval x.length := by
      dsimp only [pTime]
      have hid := PolyBound.le_id_eval x.length
      have hc4 := PolyBound.le_const_eval 4 x.length
      have hadd := PolyBound.add_le_eval PolyBound.id (PolyBound.const 4) x.length
      omega
    exact le_trans hsum (Nat.pow_le_pow_right (by omega) hpT)
  · intro x
    have hidx : bitsToNat x < 2 ^ x.length := bitsToNat_lt_two_pow x
    have hget : (adv x.length).getD (bitsToNat x) false = L x := by
      dsimp only [adv]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx]
      simp [natToBitsFixed_bitsToNat]
    simp only [execRegsStep, execProgStep, P, evalWordOp, initRegsAdv, regUpdate_self, wordToBool]
    simpa [List.getD_eq_getElem?_getD] using hget

/-- **Sharpness 3b (Unverified-Duel Failure Witness):**
Concrete 1-query `AdaptiveOracleRun` where the true oracle answers `false` (`verif () w = false`),
so omitting `verifyCandidate` allows a false-YES liar (`true`) to defeat the truthful advice
(`false`) in `duelCandidates`. Including `verifyCandidate` rejects the false-YES liar and
recovers the exact true output. -/
def unverifiedDuelRun : AdaptiveOracleRun Bool Unit Bool Bool where
  init := false
  queryOf := fun _ => ()
  step := fun _ b => b
  finish := fun s => s
  numQueries := 1
  verif := fun _ _ => false

/-- Omitting witness verification lets the false-YES liar `true` beat the truthful candidate `false`
in `duelCandidates`, whereas `verifyCandidate` catches the liar and `adviceTournament` outputs the
exact true answer `false`. -/
theorem unverified_duel_fooled_by_false_yes :
    let R := unverifiedDuelRun
    let oracle : Unit → Bool := fun _ => false
    let ans : Bool → Nat → Bool := fun c _ => c
    let wit : Bool → Nat → Bool := fun _ _ => false
    IsTruthfulOnRun R oracle (ans false) ∧
    R.trueOutput oracle = false ∧
    duelCandidates R ans false true = true ∧
    R.outputWith (ans (duelCandidates R ans false true)) ≠ R.trueOutput oracle ∧
    verifyCandidate R ans wit true = false ∧
    verifyCandidate R ans wit false = true ∧
    (adviceTournament R ans wit [true, false]).map (fun c => R.outputWith (ans c)) =
      some (R.trueOutput oracle) := by
  refine ⟨?_, rfl, rfl, by decide, rfl, rfl, rfl⟩
  intro t ht
  have ht0 : t = 0 := by simp [unverifiedDuelRun] at ht; omega
  subst ht0; rfl

/-- **Sharpness 3c (`E` vs `EXP` Advice-Search Separation):**
Quadratic advice (`n^2` bits) induces a `2^(n^2)` candidate search space that strictly exceeds
linear-exponential time `2^(c * n)` for every constant `c`, explaining why Buhrman–Homer's
polynomial-advice tournament closes in `EXP = DTIME(2^{poly(n)})` while `E = DTIME(2^{O(n)})`
requires linear `O(n)` advice. -/
theorem quadratic_advice_exceeds_linear_exp (c : Nat) :
    ∃ n : Nat, 2 ^ (n ^ 2) > 2 ^ (c * n) := by
  refine ⟨c + 1, ?_⟩
  apply Nat.pow_lt_pow_right (by omega)
  have h1 : (c + 1) ^ 2 = (c + 1) * (c + 1) := Nat.pow_two (c + 1)
  have h2 : c * (c + 1) < (c + 1) * (c + 1) :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  omega

/-- Concrete 3-query adaptive oracle computation demonstrating the full Buhrman–Homer
self-verifying tournament:
- Query `0`: TRUE (unique valid witness `1`),
- Query `1`: FALSE (no valid witness),
- Query `2`: TRUE (unique valid witness `1`),
- Query `3`: TRUE (unique valid witness `1`, asked ONLY on the adaptive false-branch after
  `q0 = false`). -/
def concreteAdaptiveRun3 : AdaptiveOracleRun (List Bool) Nat Nat (List Bool) where
  init := []
  queryOf := fun hist =>
    match hist with
    | [] => 0
    | [true] => 1
    | [false] => 3
    | [true, false] => 2
    | _ => 1
  step := fun hist b => hist ++ [b]
  finish := fun hist => hist
  numQueries := 3
  verif := fun q w => (q == 0 || q == 2 || q == 3) && (w == 1)

/-- True existential oracle for `concreteAdaptiveRun3`. -/
def concreteAdaptiveOracle3 (q : Nat) : Bool :=
  q == 0 || q == 2 || q == 3

/-- Predicted oracle answers for 8 candidate advice strings (`Fin 8`) on `concreteAdaptiveRun3`:
- `0`: truthful advice `(true, false, true)` with valid witnesses on `q0, q2`,
- `1`: false-YES liar on `q1`,
- `2`: false-YES liar on `q0` (invalid witness `0`),
- `3`: false-YES liar on `q2` (invalid witness `0`),
- `4`: false-NO liar on `q0` (truthful on the adaptive `q3` branch; passes `verifyCandidate`),
- `5`: false-NO liar on `q2` (agrees on `q0, q1`, lies `false` on `q2`; passes `verifyCandidate`),
- `6`: partial-truth liar (false-NO on `q0`, false-YES with fake witness on `q3`),
- `7`: all-false conservative candidate (passes `verifyCandidate` vacuously). -/
def concreteCandAns3 (c : Fin 8) (t : Nat) : Bool :=
  match c.val, t with
  | 0, 0 => true  | 0, 1 => false | 0, 2 => true
  | 1, 0 => true  | 1, 1 => true  | 1, 2 => false
  | 2, 0 => true  | 2, 1 => false | 2, 2 => true
  | 3, 0 => true  | 3, 1 => false | 3, 2 => true
  | 4, 0 => false | 4, 1 => true  | 4, 2 => false
  | 5, 0 => true  | 5, 1 => false | 5, 2 => false
  | 6, 0 => false | 6, 1 => true  | 6, 2 => false
  | _, _ => false

/-- Reconstructed witnesses for the 8 candidates on `concreteAdaptiveRun3`. -/
def concreteCandWit3 (c : Fin 8) (t : Nat) : Nat :=
  match c.val, t with
  | 0, 0 => 1 | 0, 2 => 1
  | 1, 0 => 1 | 1, 1 => 0
  | 2, 0 => 0 | 2, 2 => 1
  | 3, 0 => 1 | 3, 2 => 0
  | 4, 1 => 1
  | 5, 0 => 1
  | 6, 1 => 0
  | _, _ => 0

/-- All 8 candidates in ascending order for `concreteAdaptiveRun3`. -/
def allEightCandidates : List (Fin 8) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
   ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩]

/-- The 4 verified survivors `{0, 4, 5, 7}` of `concreteAdaptiveRun3`. -/
def verifiedFourSurvivors : List (Fin 8) :=
  [⟨0, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩]

/-- Enumerates all `n!` permutations of a list (for finite exhaustive `decide` checks). -/
private def listPerms {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: xs =>
    let ins (l : List α) : List (List α) :=
      (List.range (l.length + 1)).map (fun i => l.take i ++ a :: l.drop i)
    (listPerms xs).flatMap ins

/-- Soundness of `concreteAdaptiveRun3.verif` relative to `concreteAdaptiveOracle3`. -/
theorem concreteAdaptiveRun3_verif_sound (q w : Nat)
    (h : concreteAdaptiveRun3.verif q w = true) : concreteAdaptiveOracle3 q = true := by
  simp only [concreteAdaptiveRun3, concreteAdaptiveOracle3, Bool.and_eq_true] at h ⊢
  exact h.1

/-- Candidate `0` is truthful with valid witnesses on the entire 3-query adaptive trace of
`concreteAdaptiveRun3`. -/
theorem concreteAdaptiveRun3_truthful_zero :
    IsTruthfulOnRun concreteAdaptiveRun3 concreteAdaptiveOracle3 (concreteCandAns3 ⟨0, by decide⟩) ∧
    (∀ t < concreteAdaptiveRun3.numQueries,
      concreteCandAns3 ⟨0, by decide⟩ t = true →
      concreteAdaptiveRun3.verif
        (concreteAdaptiveRun3.queryAt (concreteCandAns3 ⟨0, by decide⟩) t)
        (concreteCandWit3 ⟨0, by decide⟩ t) = true) := by
  constructor
  · intro t ht
    have : t = 0 ∨ t = 1 ∨ t = 2 := by simp [concreteAdaptiveRun3] at ht; omega
    rcases this with rfl | rfl | rfl <;> decide
  · intro t ht ha
    have : t = 0 ∨ t = 1 ∨ t = 2 := by simp [concreteAdaptiveRun3] at ht; omega
    rcases this with rfl | rfl | rfl <;> simp_all [concreteAdaptiveRun3, concreteCandAns3,
      concreteCandWit3, AdaptiveOracleRun.queryAt, AdaptiveOracleRun.stateAt]

/-- Kernel-checked `decide` classification of all 8 candidates under `verifyCandidate`:
candidates `{0, 4, 5, 7}` pass verification while false-YES liars `{1, 2, 3, 6}` are rejected. -/
theorem concreteAdaptiveRun3_verify_classification :
    allEightCandidates.map (verifyCandidate concreteAdaptiveRun3 concreteCandAns3 concreteCandWit3) =
      [true, false, false, false, true, true, false, true] ∧
    allEightCandidates.filter (verifyCandidate concreteAdaptiveRun3 concreteCandAns3 concreteCandWit3) =
      verifiedFourSurvivors ∧
    concreteAdaptiveRun3.trueOutput concreteAdaptiveOracle3 = [true, false, true] := by
  decide

/-- Kernel-checked `decide` verification of `adviceTournament` across distinct 8-candidate
orderings (ascending, reversed, liars-first, truth-last) AND across all `24` permutations
of the 4 verified survivors `{0, 4, 5, 7}`. -/
theorem concreteAdaptiveRun3_tournament_decide_witnesses :
    (adviceTournament concreteAdaptiveRun3 concreteCandAns3 concreteCandWit3 allEightCandidates).map
      (fun c => concreteAdaptiveRun3.outputWith (concreteCandAns3 c)) = some [true, false, true] ∧
    (adviceTournament concreteAdaptiveRun3 concreteCandAns3 concreteCandWit3 allEightCandidates.reverse).map
      (fun c => concreteAdaptiveRun3.outputWith (concreteCandAns3 c)) = some [true, false, true] ∧
    (adviceTournament concreteAdaptiveRun3 concreteCandAns3 concreteCandWit3
      [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩,
       ⟨7, by decide⟩, ⟨5, by decide⟩, ⟨4, by decide⟩, ⟨0, by decide⟩]).map
      (fun c => concreteAdaptiveRun3.outputWith (concreteCandAns3 c)) = some [true, false, true] ∧
    (listPerms verifiedFourSurvivors).length = 24 ∧
    ((listPerms verifiedFourSurvivors).all fun perm =>
      ((adviceTournament concreteAdaptiveRun3 concreteCandAns3 concreteCandWit3 perm).map
        (fun c => concreteAdaptiveRun3.outputWith (concreteCandAns3 c))) ==
        some [true, false, true]) = true := by
  decide

/-- Universal order-independence witness on `concreteAdaptiveRun3`: EVERY candidate list `cs`
containing the truthful candidate `0` (in any order or multiplicity) yields a surviving champion
whose simulated output equals the exact adaptive oracle output `[true, false, true]`. -/
theorem concreteAdaptiveRun3_all_orderings (cs : List (Fin 8))
    (hmem : (⟨0, by decide⟩ : Fin 8) ∈ cs) :
    (adviceTournament concreteAdaptiveRun3 concreteCandAns3 concreteCandWit3 cs).map
      (fun c => concreteAdaptiveRun3.outputWith (concreteCandAns3 c)) = some [true, false, true] := by
  rcases adviceTournament_exact concreteAdaptiveRun3 concreteAdaptiveOracle3
      concreteAdaptiveRun3_verif_sound concreteCandAns3 concreteCandWit3 cs ⟨0, by decide⟩ hmem
      (by decide) concreteAdaptiveRun3_truthful_zero.1
    with ⟨champ, hT, _, _, hOut⟩
  rw [hT]; simp [hOut, concreteAdaptiveRun3_verify_classification.2.2]

end PNP.BH92
