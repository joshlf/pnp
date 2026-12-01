/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ColoredPLSAndT22Core
import PNP.SATTimeSpaceTradeoff

/-!
# Game Induction (`GI_k`), `k`-Turn Total Search Games, `GI_1 ≡_m PLS`, & Sub-`PSPACE` Bounds

This module formalizes the finite `k`-turn game-induction search hierarchy `GI_k` introduced by
Alan Skelley and Neil Thapen (*Proc. London Math. Soc.* 103(1):106–138, 2011, Section 2) and the
alternating local-search framework of Arnold Beckmann and Samuel R. Buss (*Ann. Pure Appl. Logic*
159(1–2):1–29, 2009; *J. Symbolic Logic* 79(4):1090–1126, 2014):

1. **Section 1 — Finite `k`-Turn Alternating Games & Choice-Free Zermelo Determinacy:**
   - Defines `KTurnGame k` over bounded moves `[0, b]`, causal full-history strategies
     `CausalStrat k`, and Zermelo backward-induction value `zermeloValue`.
   - Proves constructive choice-free Zermelo minimax determinacy (`kTurnGame_zermelo_determinacy`):
     explicit optimal strategies `optWhiteStrat` and `optBlackStrat` win against every bounded
     counter-strategy according as `zermeloValue` is `true` or `false`.
2. **Section 2 — Skelley–Thapen `k`-Turn Game Induction (`GIKInstance k`) & Choice-Free Totality:**
   - Defines `GIKInstance k` over levels `0, ..., a` and move bound `b`, with candidate initial
     White strategy `rootWhite`, adjacent `k`-turn game reductions `stepRed`, and terminal Black
     counter-strategy `termBlack`, together with the three polynomial-time checkable violation
     clauses (`GIKSolution`: `rootFail`, `stepFail`, `termFail`).
   - Proves **100% choice-free constructive totality (`giK_total`)** via `k` alternating forward and
     backward sweeps across `[0, a]`.
3. **Section 3 — Syntactic `PV₁` Instances, `GI_k ≤_m GI_{k+1}`, `GI_1 ≡_m PLS`, & `CPLS ≤_m GI_2`:**
   - Defines `PV1GIKInstance k ctx`, `ManyOneEquiv` (`≡_m`), and `toSearchProblem`.
   - Proves syntactic hierarchy monotonicity `giK_reduces_to_succ` (`GI_k ≤_m GI_{k+1}`),
     exact base equivalence **`gi1_manyOneEquiv_pls` (`GI_1 ≡_m PLS`)**, and **`cpls_reduces_to_gi2`
     (`CPLS ≤_m GI_2`)**.
4. **Section 4 — Physical `BinaryMachine` Polynomial-Space (`InBM_PSPACE` / `FPSPACE`) Bounds:**
   - Defines `InBM_PSPACE` and `InBM_FPSPACE_Search` over `SATTimeSpaceTradeoff.SpaceBounded`
     physical 3-symbol `BinaryMachine` executions, proving `∀ k, GI_k ⊆ FPSPACE`
     (`giK_in_bm_fpspace` and `giK_solutionBit_in_bm_pspace`).

## References

- A. Skelley and N. Thapen, *The provably total search problems of bounded arithmetic*, Proc.
  London Math. Soc. 103(1), 106–138 (2011).
- A. Beckmann and S. R. Buss, *Polynomial local search in the polynomial hierarchy and witnessing
  in fragments of bounded arithmetic*, J. Math. Logic 9(1), 103–138 (2009); *Ann. Pure Appl. Logic*
  159(1–2), 1–29 (2009); *J. Symbolic Logic* 79(4), 1090–1126 (2014).
- J. Krajíček, A. Skelley, and N. Thapen, *NP search problems in low fragments of bounded
  arithmetic*, J. Symbolic Logic 72(2), 649–672 (2007).
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace PNP.GameInductionAndKTurnSearchCore

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing hiding evalTermPure pairNat fstNat sndNat fstNat_pairNat sndNat_pairNat
open PNP.BoundedArithmeticCollapseCore
open PNP.KPTStudentTeacherAndT12PLS hiding succTerm predTerm bitLenTerm
  evalTerm_succTerm evalTerm_predTerm evalTerm_bitLenTerm
open PNP.TFNPBoundedArithLattice hiding evalTermPure_succTerm evalTermPure_predTerm
open PNP.ColoredPLSAndT22Core
open PNP.HeytingFPBinaryBridge
open PNP.HeytingRefutationLattice hiding Word
open PNP.SATTimeSpaceTradeoff hiding Word

/-! ## Section 1: Finite `k`-Turn Alternating Games & Choice-Free Zermelo Determinacy -/

private theorem gi_ite_pos {α : Sort _} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by
  cases ‹Decidable c› with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn h)

private theorem gi_ite_neg {α : Sort _} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by
  cases ‹Decidable c› with
  | isTrue hp => exact False.elim (h hp)
  | isFalse _ => rfl

private theorem gi_dite_pos {α : Sort _} {n m : Nat} (h : n < m)
    (a : n < m → α) (b : α) :
    (if hc : n < m then a hc else b) = a h := by
  cases Nat.decLt n m with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn h)

private theorem gi_dite_neg {α : Sort _} {n m : Nat} (h : ¬ (n < m))
    (a : n < m → α) (b : α) :
    (if hc : n < m then a hc else b) = b := by
  cases Nat.decLt n m with
  | isTrue hp => exact False.elim (h hp)
  | isFalse _ => rfl

/-- Causal prefix mask setting all coordinates at index `≥ len` to `0` while preserving `< len`. -/
def prefixMask {k : Nat} (len : Nat) (u : Fin k → Nat) : Fin k → Nat :=
  fun j => if j.val < len then u j else 0

/-- `prefixMask` agrees on two move vectors whenever they agree strictly below `len`. -/
theorem prefixMask_congr {k : Nat} (len : Nat) {u v : Fin k → Nat}
    (h : ∀ j : Fin k, j.val < len → u j = v j) :
    prefixMask len u = prefixMask len v := by
  funext j
  dsimp only [prefixMask]
  exact if hj : j.val < len then by rw [gi_ite_pos hj, gi_ite_pos hj, h j hj]
    else by rw [gi_ite_neg hj, gi_ite_neg hj]

/-- Predicate asserting that every move in a `k`-turn play `u` lies in `[0, b]`. -/
def PlayBounded {k : Nat} (b : Nat) (u : Fin k → Nat) : Prop :=
  ∀ r : Fin k, u r ≤ b

/-- `prefixMask` preserves `PlayBounded b`. -/
theorem playBounded_prefixMask {k : Nat} (len b : Nat) {u : Fin k → Nat}
    (hu : PlayBounded b u) : PlayBounded b (prefixMask len u) := by
  intro j
  dsimp only [prefixMask]
  exact if hj : j.val < len then by rw [gi_ite_pos hj]; exact hu j
    else by rw [gi_ite_neg hj]; exact Nat.zero_le b

/-- Finite `k`-turn two-player zero-sum game over move alphabet `[0, b]`.
Player I (White / existential) moves on even 0-based rounds (`r.val % 2 = 0`, i.e. Turns 1, 3, ...)
aiming for `payoff u = true`; Player II (Black / universal) moves on odd 0-based rounds
(`r.val % 2 = 1`, i.e. Turns 2, 4, ...) aiming for `payoff u = false`. -/
structure KTurnGame (k : Nat) where
  -- Inclusive upper bound `b` on legal moves `0, 1, ..., b` at each turn.
  b : Nat
  -- Boolean payoff predicate (`true` = White wins, `false` = Black wins).
  payoff : (Fin k → Nat) → Bool

/-- Causal full-history strategy for a player in a `k`-turn game: given round `r` and the history
play vector (causally masked to indices `< r.val`), chooses a move in `[0, b]`. -/
abbrev CausalStrat (k : Nat) := Fin k → (Fin k → Nat) → Nat

/-- Boundedness of a `CausalStrat k` on `[0, b]`. -/
def StratBounded {k : Nat} (b : Nat) (σ : CausalStrat k) : Prop :=
  ∀ (r : Fin k) (u : Fin k → Nat), σ r u ≤ b

private def buildPlayPrefix {k : Nat} (whiteTurnZero : Bool) (σ τ : CausalStrat k) :
    Nat → (Fin k → Nat)
  | 0 => fun _ => 0
  | t + 1 =>
      let prev := buildPlayPrefix whiteTurnZero σ τ t
      if ht : t < k then
        let r : Fin k := ⟨t, ht⟩
        let mv :=
          if (t % 2 == 0) == whiteTurnZero then σ r (prefixMask t prev)
          else τ r (prefixMask t prev)
        fun j => if j.val = t then mv else prev j
      else prev

private theorem buildPlayPrefix_stable {k : Nat} (wt : Bool) (σ τ : CausalStrat k) :
    ∀ {t₁ t₂ : Nat} (j : Fin k), j.val < t₁ → t₁ ≤ t₂ →
      buildPlayPrefix wt σ τ t₂ j = buildPlayPrefix wt σ τ t₁ j := by
  intro t₁ t₂ j hj hle
  induction t₂ with
  | zero => omega
  | succ t₂ ih =>
      rcases Nat.eq_or_lt_of_le hle with rfl | hlt
      · rfl
      · have ih' := ih (Nat.le_of_lt_succ hlt)
        have hne : j.val ≠ t₂ := by omega
        dsimp only [buildPlayPrefix]
        refine if ht2 : t₂ < k then ?_ else ?_
        · rw [gi_dite_pos ht2, gi_ite_neg hne]; exact ih'
        · rw [gi_dite_neg ht2]; exact ih'

private theorem buildPlayPrefix_at {k : Nat} (wt : Bool) (σ τ : CausalStrat k) (r : Fin k) :
    buildPlayPrefix wt σ τ k r =
      if (r.val % 2 == 0) == wt then
        σ r (prefixMask r.val (buildPlayPrefix wt σ τ k))
      else
        τ r (prefixMask r.val (buildPlayPrefix wt σ τ k)) := by
  have hstep : buildPlayPrefix wt σ τ (r.val + 1) r =
      if (r.val % 2 == 0) == wt then
        σ r (prefixMask r.val (buildPlayPrefix wt σ τ r.val))
      else
        τ r (prefixMask r.val (buildPlayPrefix wt σ τ r.val)) := by
    dsimp only [buildPlayPrefix]
    rw [gi_dite_pos r.isLt, gi_ite_pos rfl]
  have hstab := buildPlayPrefix_stable wt σ τ r (Nat.lt_succ_self r.val) r.isLt
  have hmask : prefixMask r.val (buildPlayPrefix wt σ τ r.val) =
      prefixMask r.val (buildPlayPrefix wt σ τ k) := by
    apply prefixMask_congr
    intro j hj
    exact (buildPlayPrefix_stable wt σ τ j hj (Nat.le_of_lt r.isLt)).symm
  rw [hstab, hstep, hmask]

/-- Play resulting from White playing causal strategy `σ` against Black playing `τ`. -/
def playStrategies {k : Nat} (σ τ : CausalStrat k) : Fin k → Nat :=
  buildPlayPrefix true σ τ k

/-- Unfolding law at round `r` for `playStrategies σ τ`. -/
theorem playStrategies_at {k : Nat} (σ τ : CausalStrat k) (r : Fin k) :
    playStrategies σ τ r =
      if r.val % 2 = 0 then σ r (prefixMask r.val (playStrategies σ τ))
      else τ r (prefixMask r.val (playStrategies σ τ)) := by
  have h := buildPlayPrefix_at true σ τ r
  dsimp only [playStrategies]
  refine if he : r.val % 2 = 0 then ?_ else ?_
  · have hb : ((r.val % 2 == 0) == true) = true := by rw [beq_iff_eq.mpr he]; rfl
    rw [gi_ite_pos hb] at h
    rw [gi_ite_pos he]
    exact h
  · have hne : (r.val % 2 == 0) = false := beq_false_of_ne he
    have hb : ¬ (((r.val % 2 == 0) == true) = true) := by rw [hne]; decide
    rw [gi_ite_neg hb] at h
    rw [gi_ite_neg he]
    exact h

/-- Two bounded strategies `σ` and `τ` always generate a `PlayBounded b` play. -/
theorem playStrategies_bounded {k : Nat} {b : Nat} {σ τ : CausalStrat k}
    (hσ : StratBounded b σ) (hτ : StratBounded b τ) :
    PlayBounded b (playStrategies σ τ) := by
  intro r
  rw [playStrategies_at]
  refine if he : r.val % 2 = 0 then ?_ else ?_
  · rw [gi_ite_pos he]; exact hσ r _
  · rw [gi_ite_neg he]; exact hτ r _

/-- Recursive Zermelo minimax game-value evaluator with explicit turn polarity `whiteTurn`. -/
def zermeloValAux : (whiteTurn : Bool) → {k : Nat} → (b : Nat) → ((Fin k → Nat) → Bool) → Bool
  | _, 0, _, pay => pay Fin.elim0
  | true, _ + 1, b, pay =>
      (List.range (b + 1)).any (fun x => zermeloValAux false b (fun rest => pay (Fin.cases x rest)))
  | false, _ + 1, b, pay =>
      (List.range (b + 1)).all (fun x => zermeloValAux true b (fun rest => pay (Fin.cases x rest)))

/-- Backward-induction Zermelo value of a `KTurnGame k` (`true` iff White has a winning strategy). -/
def KTurnGame.zermeloValue {k : Nat} (G : KTurnGame k) : Bool :=
  zermeloValAux true G.b G.payoff

private def shiftStrat {k : Nat} (σ : CausalStrat (k + 1)) (x : Nat) : CausalStrat k :=
  fun r u => σ r.succ (Fin.cases x u)

private theorem prefixMask_cons_succ {k : Nat} (x : Nat) (u : Fin k → Nat) (t : Nat) :
    prefixMask (t + 1) (Fin.cases x u) = Fin.cases x (prefixMask t u) := by
  funext j
  cases j using Fin.cases with
  | zero =>
      dsimp only [prefixMask, Fin.val_zero, Fin.cases_zero]
      exact gi_ite_pos (Nat.succ_pos t) _ _
  | succ r =>
      dsimp only [prefixMask, Fin.val_succ, Fin.cases_succ]
      refine if hr : r.val < t then ?_ else ?_
      · have hrs : r.val + 1 < t + 1 := Nat.succ_lt_succ hr
        rw [gi_ite_pos hrs, gi_ite_pos hr]
      · have hrns : ¬ (r.val + 1 < t + 1) := by omega
        rw [gi_ite_neg hrns, gi_ite_neg hr]

private theorem buildPlayPrefix_succ {k : Nat} (wt : Bool) (σ τ : CausalStrat k) (t : Nat)
    (j : Fin k) :
    buildPlayPrefix wt σ τ (t + 1) j =
      if ht : t < k then
        if j.val = t then
          if (t % 2 == 0) == wt then σ ⟨t, ht⟩ (prefixMask t (buildPlayPrefix wt σ τ t))
          else τ ⟨t, ht⟩ (prefixMask t (buildPlayPrefix wt σ τ t))
        else buildPlayPrefix wt σ τ t j
      else buildPlayPrefix wt σ τ t j := by
  dsimp only [buildPlayPrefix]
  refine if ht : t < k then ?_ else ?_
  · rw [gi_dite_pos ht, gi_dite_pos ht]
  · rw [gi_dite_neg ht, gi_dite_neg ht]

private theorem buildPlayPrefix_cons {k : Nat} (wt : Bool) (σ τ : CausalStrat (k + 1)) :
    let x := if wt then σ 0 (fun _ => 0) else τ 0 (fun _ => 0)
    buildPlayPrefix wt σ τ (k + 1) =
      Fin.cases x (buildPlayPrefix (!wt) (shiftStrat σ x) (shiftStrat τ x) k) := by
  intro x
  suffices ∀ (t : Nat), t ≤ k →
      ∀ j : Fin (k + 1), j.val < t + 1 →
        buildPlayPrefix wt σ τ (t + 1) j =
          (Fin.cases x (buildPlayPrefix (!wt) (shiftStrat σ x) (shiftStrat τ x) t) :
            Fin (k + 1) → Nat) j by
    funext j
    exact this k (Nat.le_refl k) j j.isLt
  intro t htk
  induction t with
  | zero =>
      intro j hj
      have hjv : j.val < 1 := hj
      have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp hjv)
      subst hj0
      rw [buildPlayPrefix_succ]
      have hpos : 0 < k + 1 := Nat.succ_pos k
      have hv0 : (0 : Fin (k + 1)).val = 0 := rfl
      rw [gi_dite_pos hpos, gi_ite_pos hv0]
      dsimp only [Fin.cases_zero]
      have hmask0 : prefixMask 0 (buildPlayPrefix wt σ τ 0) = (fun _ => 0) := by
        funext i; dsimp only [prefixMask, buildPlayPrefix]
        exact gi_ite_neg (Nat.not_lt_zero i.val) _ _
      rw [hmask0]
      cases wt <;> rfl
  | succ t ih =>
      intro j hj
      have htlt : t < k := htk
      have hlt : t + 1 < k + 1 := Nat.succ_lt_succ htlt
      refine if hjt : j.val = t + 1 then ?_ else ?_
      · have hjEq : j = Fin.succ ⟨t, htlt⟩ := Fin.ext hjt
        subst hjEq
        rw [buildPlayPrefix_succ]
        have hsv : (Fin.succ ⟨t, htlt⟩).val = t + 1 := rfl
        rw [gi_dite_pos hlt, gi_ite_pos hsv]
        dsimp only [Fin.cases_succ]
        rw [buildPlayPrefix_succ]
        have htv : (⟨t, htlt⟩ : Fin k).val = t := rfl
        rw [gi_dite_pos htlt, gi_ite_pos htv]
        have hprev : prefixMask (t + 1) (buildPlayPrefix wt σ τ (t + 1)) =
            Fin.cases x (prefixMask t
              (buildPlayPrefix (!wt) (shiftStrat σ x) (shiftStrat τ x) t)) := by
          rw [← prefixMask_cons_succ]
          apply prefixMask_congr
          intro i hi
          exact ih (Nat.le_of_lt htlt) i hi
        rw [hprev]
        have hpar : (((t + 1) % 2 == 0) == wt) = ((t % 2 == 0) == !wt) := by
          rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
          · have hs1 : (t + 1) % 2 = 1 := by omega
            rw [h0, hs1]; cases wt <;> rfl
          · have hs0 : (t + 1) % 2 = 0 := by omega
            rw [h1, hs0]; cases wt <;> rfl
        rw [hpar]
        rfl
      · have hjlt : j.val < t + 1 := by omega
        rw [buildPlayPrefix_succ, gi_dite_pos hlt, gi_ite_neg hjt]
        rw [ih (Nat.le_of_lt htlt) j hjlt]
        cases j using Fin.cases with
        | zero => rfl
        | succ r =>
            dsimp only [Fin.cases_succ]
            rw [buildPlayPrefix_succ]
            have hrne : r.val ≠ t := by
              intro he; apply hjt; change r.val + 1 = t + 1; omega
            rw [gi_dite_pos htlt, gi_ite_neg hrne]

/-- Constructive Zermelo optimal strategy synthesizer (`isWhite = true` synthesizes White's
strategy; `isWhite = false` synthesizes Black's strategy). -/
def optStratAux (isWhite : Bool) :
    (whiteTurn : Bool) → {k : Nat} → (b : Nat) → ((Fin k → Nat) → Bool) → CausalStrat k
  | _, 0, _, _ => fun r => Fin.elim0 r
  | wt, _ + 1, b, pay =>
      fun r u =>
        Fin.cases
          (if wt == isWhite then
            match (List.range (b + 1)).find? (fun x =>
              zermeloValAux (!wt) b (fun rest => pay (Fin.cases x rest)) == isWhite) with
            | some x => x
            | none => 0
          else 0)
          (fun r' =>
            optStratAux isWhite (!wt) b (fun rest => pay (Fin.cases (u 0) rest)) r'
              (fun j => u j.succ))
          r

/-- Optimal causal White strategy synthesized by Zermelo backward induction. -/
def KTurnGame.optWhiteStrat {k : Nat} (G : KTurnGame k) : CausalStrat k :=
  optStratAux true true G.b G.payoff

/-- Optimal causal Black strategy synthesized by Zermelo backward induction. -/
def KTurnGame.optBlackStrat {k : Nat} (G : KTurnGame k) : CausalStrat k :=
  optStratAux false true G.b G.payoff

private theorem list_find_mem_and_pred {p : Nat → Bool} :
    ∀ {l : List Nat} {x : Nat}, l.find? p = some x → x ∈ l ∧ p x = true
  | [], _, h => by cases h
  | a :: ls, x, h => by
      dsimp only [List.find?] at h
      cases hp : p a with
      | true =>
          rw [hp] at h; injection h with hax; subst hax
          exact ⟨List.mem_cons_self, hp⟩
      | false =>
          rw [hp] at h
          obtain ⟨hm, hpx⟩ := list_find_mem_and_pred h
          exact ⟨List.mem_cons_of_mem _ hm, hpx⟩

private theorem optStratAux_bounded (isWhite : Bool) :
    ∀ (wt : Bool) {k : Nat} (b : Nat) (pay : (Fin k → Nat) → Bool),
      StratBounded b (optStratAux isWhite wt b pay)
  | _, 0, _, _, r, _ => Fin.elim0 r
  | wt, _ + 1, b, pay, r, u => by
      cases r using Fin.cases with
      | zero =>
          dsimp only [optStratAux, Fin.cases_zero]
          refine if hc : (wt == isWhite) = true then ?_ else ?_
          · rw [gi_ite_pos hc]
            cases hf : (List.range (b + 1)).find? _ with
            | none => exact Nat.zero_le b
            | some x =>
                dsimp only []
                have hm := (list_find_mem_and_pred hf).1
                have hlt := List.mem_range.mp hm
                omega
          · rw [gi_ite_neg hc]; exact Nat.zero_le b
      | succ r' =>
          exact optStratAux_bounded isWhite (!wt) b _ r' _

/-- `G.optWhiteStrat` always plays legal moves in `[0, G.b]`. -/
theorem KTurnGame.optWhiteStrat_bounded {k : Nat} (G : KTurnGame k) :
    StratBounded G.b G.optWhiteStrat :=
  optStratAux_bounded true true G.b G.payoff

/-- `G.optBlackStrat` always plays legal moves in `[0, G.b]`. -/
theorem KTurnGame.optBlackStrat_bounded {k : Nat} (G : KTurnGame k) :
    StratBounded G.b G.optBlackStrat :=
  optStratAux_bounded false true G.b G.payoff

private theorem shift_optStratAux (isWhite wt : Bool) {k : Nat} (b : Nat)
    (pay : (Fin (k + 1) → Nat) → Bool) (x : Nat) :
    shiftStrat (optStratAux isWhite wt b pay) x =
      optStratAux isWhite (!wt) b (fun rest => pay (Fin.cases x rest)) := by
  funext r u
  dsimp only [shiftStrat, optStratAux]
  simp only [Fin.cases_succ, Fin.cases_zero]

private theorem gi_exists_false_of_all_eq_false {q : Nat → Bool} :
    ∀ {l : List Nat}, l.all q = false → ∃ w ∈ l, q w = false
  | [], h => by cases h
  | a :: ls, h => by
      dsimp only [List.all_cons] at h
      cases hqa : q a with
      | false => exact ⟨a, List.mem_cons_self, hqa⟩
      | true =>
          rw [hqa, Bool.true_and] at h
          obtain ⟨w, hw, hqw⟩ := gi_exists_false_of_all_eq_false h
          exact ⟨w, List.mem_cons_of_mem _ hw, hqw⟩

private theorem zermeloValAux_sound :
    ∀ {k : Nat} (wt : Bool) (b : Nat) (pay : (Fin k → Nat) → Bool),
      (zermeloValAux wt b pay = true →
        ∀ τ : CausalStrat k, StratBounded b τ →
          pay (buildPlayPrefix wt (optStratAux true wt b pay) τ k) = true) ∧
      (zermeloValAux wt b pay = false →
        ∀ σ : CausalStrat k, StratBounded b σ →
          pay (buildPlayPrefix wt σ (optStratAux false wt b pay) k) = false)
  | 0, wt, b, pay => by
      refine ⟨fun h τ _ => ?_, fun h σ _ => ?_⟩
      · have heq : buildPlayPrefix wt (optStratAux true wt b pay) τ 0 = Fin.elim0 := by
          funext i; exact Fin.elim0 i
        rw [heq]; exact h
      · have heq : buildPlayPrefix wt σ (optStratAux false wt b pay) 0 = Fin.elim0 := by
          funext i; exact Fin.elim0 i
        rw [heq]; exact h
  | k + 1, true, b, pay => by
      refine ⟨fun h τ hτ => ?_, fun h σ hσ => ?_⟩
      · dsimp only [zermeloValAux] at h
        rw [List.any_eq_true] at h
        obtain ⟨w, hwMem, hwVal⟩ := h
        let p : Nat → Bool := fun x =>
          zermeloValAux false b (fun rest => pay (Fin.cases x rest)) == true
        have hfind : ∃ x₀, (List.range (b + 1)).find? p = some x₀ := by
          cases hf : (List.range (b + 1)).find? p with
          | some x₀ => exact ⟨x₀, rfl⟩
          | none =>
              have hall := List.find?_eq_none.mp hf w hwMem
              exact False.elim (hall (beq_iff_eq.mpr hwVal))
        obtain ⟨x₀, hx₀⟩ := hfind
        obtain ⟨_, hx₀Pred⟩ := list_find_mem_and_pred hx₀
        have hx₀Val : zermeloValAux false b (fun rest => pay (Fin.cases x₀ rest)) = true :=
          beq_iff_eq.mp hx₀Pred
        have hhead : optStratAux true true b pay 0 (fun _ => 0) = x₀ := by
          change (match (List.range (b + 1)).find? p with | some x => x | none => 0) = x₀
          rw [hx₀]
        rw [buildPlayPrefix_cons true (optStratAux true true b pay) τ]
        change pay (Fin.cases (optStratAux true true b pay 0 (fun _ => 0))
          (buildPlayPrefix false (shiftStrat (optStratAux true true b pay)
            (optStratAux true true b pay 0 (fun _ => 0)))
            (shiftStrat τ (optStratAux true true b pay 0 (fun _ => 0))) k)) = true
        rw [hhead, shift_optStratAux]
        exact (zermeloValAux_sound false b (fun rest => pay (Fin.cases x₀ rest))).1 hx₀Val
          (shiftStrat τ x₀) (fun r u => by dsimp only [shiftStrat]; exact hτ r.succ _)
      · dsimp only [zermeloValAux] at h
        let x₀ := σ 0 (fun _ => 0)
        have hx₀Le : x₀ ≤ b := hσ 0 (fun _ => 0)
        have hx₀Mem : x₀ ∈ List.range (b + 1) := List.mem_range.mpr (Nat.lt_succ_of_le hx₀Le)
        have hx₀Val : zermeloValAux false b (fun rest => pay (Fin.cases x₀ rest)) = false := by
          cases hv : zermeloValAux false b (fun rest => pay (Fin.cases x₀ rest)) with
          | false => rfl
          | true =>
              have hany : (List.range (b + 1)).any
                  (fun x => zermeloValAux false b (fun rest => pay (Fin.cases x rest))) = true :=
                List.any_eq_true.mpr ⟨x₀, hx₀Mem, hv⟩
              rw [hany] at h; cases h
        rw [buildPlayPrefix_cons true σ (optStratAux false true b pay)]
        change pay (Fin.cases x₀ (buildPlayPrefix false (shiftStrat σ x₀)
          (shiftStrat (optStratAux false true b pay) x₀) k)) = false
        rw [shift_optStratAux]
        exact (zermeloValAux_sound false b (fun rest => pay (Fin.cases x₀ rest))).2 hx₀Val
          (shiftStrat σ x₀) (fun r u => by dsimp only [shiftStrat]; exact hσ r.succ _)
  | k + 1, false, b, pay => by
      refine ⟨fun h τ hτ => ?_, fun h σ hσ => ?_⟩
      · dsimp only [zermeloValAux] at h
        rw [List.all_eq_true] at h
        let x₀ := τ 0 (fun _ => 0)
        have hx₀Le : x₀ ≤ b := hτ 0 (fun _ => 0)
        have hx₀Val := h x₀ (List.mem_range.mpr (Nat.lt_succ_of_le hx₀Le))
        rw [buildPlayPrefix_cons false (optStratAux true false b pay) τ]
        change pay (Fin.cases x₀ (buildPlayPrefix true
          (shiftStrat (optStratAux true false b pay) x₀) (shiftStrat τ x₀) k)) = true
        rw [shift_optStratAux]
        exact (zermeloValAux_sound true b (fun rest => pay (Fin.cases x₀ rest))).1 hx₀Val
          (shiftStrat τ x₀) (fun r u => by dsimp only [shiftStrat]; exact hτ r.succ _)
      · dsimp only [zermeloValAux] at h
        let p : Nat → Bool := fun x =>
          zermeloValAux true b (fun rest => pay (Fin.cases x rest)) == false
        obtain ⟨w, hwMem, hwVal⟩ := gi_exists_false_of_all_eq_false h
        have hwPred : p w = true := beq_iff_eq.mpr hwVal
        have hfind : ∃ x₀, (List.range (b + 1)).find? p = some x₀ := by
          cases hf : (List.range (b + 1)).find? p with
          | some x₀ => exact ⟨x₀, rfl⟩
          | none =>
              have hall := List.find?_eq_none.mp hf w hwMem
              rw [hwPred] at hall; exact False.elim ( hall rfl )
        obtain ⟨x₀, hx₀⟩ := hfind
        obtain ⟨_, hx₀Pred⟩ := list_find_mem_and_pred hx₀
        have hx₀Val : zermeloValAux true b (fun rest => pay (Fin.cases x₀ rest)) = false :=
          beq_iff_eq.mp hx₀Pred
        have hhead : optStratAux false false b pay 0 (fun _ => 0) = x₀ := by
          change (match (List.range (b + 1)).find? p with | some x => x | none => 0) = x₀
          rw [hx₀]
        rw [buildPlayPrefix_cons false σ (optStratAux false false b pay)]
        change pay (Fin.cases (optStratAux false false b pay 0 (fun _ => 0))
          (buildPlayPrefix true (shiftStrat σ (optStratAux false false b pay 0 (fun _ => 0)))
            (shiftStrat (optStratAux false false b pay)
              (optStratAux false false b pay 0 (fun _ => 0))) k)) = false
        rw [hhead, shift_optStratAux]
        exact (zermeloValAux_sound true b (fun rest => pay (Fin.cases x₀ rest))).2 hx₀Val
          (shiftStrat σ x₀) (fun r u => by dsimp only [shiftStrat]; exact hσ r.succ _)

/-- **Choice-Free Zermelo Minimax Determinacy (`kTurnGame_zermelo_determinacy`):**
For every finite `KTurnGame k`, either `G.zermeloValue = true` and `G.optWhiteStrat` beats every
bounded Black strategy `τ`, or `G.zermeloValue = false` and `G.optBlackStrat` beats every bounded
White strategy `σ`; in particular, White and Black cannot simultaneously hold winning strategies. -/
theorem kTurnGame_zermelo_determinacy {k : Nat} (G : KTurnGame k) :
    (G.zermeloValue = true →
      ∀ τ : CausalStrat k, StratBounded G.b τ →
        G.payoff (playStrategies G.optWhiteStrat τ) = true) ∧
    (G.zermeloValue = false →
      ∀ σ : CausalStrat k, StratBounded G.b σ →
        G.payoff (playStrategies σ G.optBlackStrat) = false) ∧
    ¬ ((∃ σ : CausalStrat k, StratBounded G.b σ ∧
          ∀ τ : CausalStrat k, StratBounded G.b τ → G.payoff (playStrategies σ τ) = true) ∧
       (∃ τ : CausalStrat k, StratBounded G.b τ ∧
          ∀ σ : CausalStrat k, StratBounded G.b σ → G.payoff (playStrategies σ τ) = false)) := by
  have hs := zermeloValAux_sound true G.b G.payoff
  refine ⟨hs.1, hs.2, ?_⟩
  rintro ⟨⟨σ, hσB, hσW⟩, ⟨τ, hτB, hτW⟩⟩
  have h1 := hσW τ hτB
  have h2 := hτW σ hσB
  rw [h1] at h2
  cases h2

/-! ## Section 2: Skelley–Thapen `k`-Turn Game Induction (`GIKInstance k`) & Choice-Free Totality -/

/-- Abstract Skelley–Thapen (*PLMS* 2011) `k`-Turn Game Induction instance over levels `0 .. a`
and move alphabet `0 .. b`:
- `payoff i u` evaluates whether White wins play `u` in the `i`-th `k`-turn game `M_i`,
- `rootWhite` is White's candidate strategy at level `0`,
- `stepRed i` is the `k`-turn game reduction transporting White's win from `M_i` to `M_{i+1}`,
- `termBlack` is Black's candidate counter-strategy at level `a`. -/
structure GIKInstance (k : Nat) where
  -- Maximum game index `a` (games are `M_0, M_1, ..., M_a`).
  a : Nat
  -- Maximum move index `b` per turn (moves lie in `0, 1, ..., b`).
  b : Nat
  -- Payoff predicate `W(i, u)` for game `M_i`.
  payoff : Nat → (Fin k → Nat) → Bool
  -- Candidate White strategy at game `M_0`.
  rootWhite : Fin k → (Fin k → Nat) → Nat
  -- Local `k`-turn game reduction between `M_i` and `M_{i+1}`.
  stepRed : Nat → Fin k → (Fin k → Nat) → Nat
  -- Candidate Black counter-strategy at game `M_a`.
  termBlack : Fin k → (Fin k → Nat) → Nat
  -- Range preservation for `rootWhite`.
  rootWhite_le : ∀ r u, rootWhite r u ≤ b
  -- Range preservation for `stepRed`.
  stepRed_le : ∀ i r u, stepRed i r u ≤ b
  -- Range preservation for `termBlack`.
  termBlack_le : ∀ r u, termBlack r u ≤ b

/-- Extract the `i`-th `k`-turn game `M_i` of a `GIKInstance k`. -/
def GIKInstance.gameAt {k : Nat} (I : GIKInstance k) (i : Nat) : KTurnGame k where
  b := I.b
  payoff := I.payoff i

/-- Play generated at game `M_0` when White plays `I.rootWhite` against Black's move vector `m`. -/
def GIKInstance.rootPlay {k : Nat} (I : GIKInstance k) (m : Fin k → Nat) : Fin k → Nat :=
  playStrategies I.rootWhite (fun r _ => m r)

/-- Top-level (`M_i`) play induced by master move vector `m` under reduction `I.stepRed i`:
White plays `m r` on even rounds; Black plays `stepRed i r (prefixMask (r + 1) m)` on odd rounds. -/
def GIKInstance.topPlay {k : Nat} (I : GIKInstance k) (i : Nat) (m : Fin k → Nat) : Fin k → Nat :=
  fun r => if r.val % 2 = 0 then m r else I.stepRed i r (prefixMask (r.val + 1) m)

/-- Bottom-level (`M_{i+1}`) play induced by master move vector `m` under reduction `I.stepRed i`:
White plays `stepRed i r (prefixMask (r + 1) m)` on even rounds; Black plays `m r` on odd rounds. -/
def GIKInstance.botPlay {k : Nat} (I : GIKInstance k) (i : Nat) (m : Fin k → Nat) : Fin k → Nat :=
  fun r => if r.val % 2 = 0 then I.stepRed i r (prefixMask (r.val + 1) m) else m r

/-- Play generated at game `M_a` when White plays move vector `m` against `I.termBlack`. -/
def GIKInstance.termPlay {k : Nat} (I : GIKInstance k) (m : Fin k → Nat) : Fin k → Nat :=
  playStrategies (fun r _ => m r) I.termBlack

/-- All four derived plays (`rootPlay`, `topPlay`, `botPlay`, `termPlay`) stay within `[0, I.b]`. -/
theorem GIKInstance.plays_bounded {k : Nat} (I : GIKInstance k) (i : Nat) {m : Fin k → Nat}
    (hm : PlayBounded I.b m) :
    PlayBounded I.b (I.rootPlay m) ∧
    PlayBounded I.b (I.topPlay i m) ∧
    PlayBounded I.b (I.botPlay i m) ∧
    PlayBounded I.b (I.termPlay m) := by
  refine ⟨playStrategies_bounded I.rootWhite_le (fun r _ => hm r),
    fun r => by
      dsimp only [GIKInstance.topPlay]
      exact if h : r.val % 2 = 0 then by rw [gi_ite_pos h]; exact hm r
        else by rw [gi_ite_neg h]; exact I.stepRed_le i r _,
    fun r => by
      dsimp only [GIKInstance.botPlay]
      exact if h : r.val % 2 = 0 then by rw [gi_ite_pos h]; exact I.stepRed_le i r _
        else by rw [gi_ite_neg h]; exact hm r,
    playStrategies_bounded (fun r _ => hm r) I.termBlack_le⟩

/-- The three polynomial-time checkable Skelley–Thapen `GI_k` violation clauses:
1. `rootFail m`: Black move vector `m` (`≤ b`) defeats `I.rootWhite` in `M_0`.
2. `stepFail i m`: at step `i < a`, master vector `m` (`≤ b`) wins `M_i` (`topPlay`) yet loses
   `M_{i+1}` (`botPlay`).
3. `termFail m`: White move vector `m` (`≤ b`) defeats `I.termBlack` in `M_a`. -/
inductive GIKSolution {k : Nat} (I : GIKInstance k) where
  | rootFail (m : Fin k → Nat) (hm : PlayBounded I.b m)
      (hpay : I.payoff 0 (I.rootPlay m) = false)
  | stepFail (i : Nat) (m : Fin k → Nat) (hi : i + 1 ≤ I.a) (hm : PlayBounded I.b m)
      (htop : I.payoff i (I.topPlay i m) = true)
      (hbot : I.payoff (i + 1) (I.botPlay i m) = false)
  | termFail (m : Fin k → Nat) (hm : PlayBounded I.b m)
      (hpay : I.payoff I.a (I.termPlay m) = true)

private def mergeMaster {k : Nat} (pTop pBot : Fin k → Nat) : Fin k → Nat :=
  fun r => if r.val % 2 = 0 then pTop r else pBot r

private def forwardSweep {k : Nat} (I : GIKInstance k) (prev : Nat → Fin k → Nat) (r : Fin k) :
    Nat → Nat
  | 0 => I.rootWhite r (prefixMask r.val (prev 0))
  | i + 1 =>
      let u_i := forwardSweep I prev r i
      let m := fun j : Fin k =>
        if j.val < r.val then
          if j.val % 2 = 0 then prev i j else prev (i + 1) j
        else if j.val = r.val then u_i else 0
      I.stepRed i r (prefixMask (r.val + 1) m)

private def backwardSweepRev {k : Nat} (I : GIKInstance k) (prev : Nat → Fin k → Nat) (r : Fin k) :
    Nat → Nat
  | 0 => I.termBlack r (prefixMask r.val (prev I.a))
  | d + 1 =>
      let v_next := backwardSweepRev I prev r d
      let i := I.a - (d + 1)
      let m := fun j : Fin k =>
        if j.val < r.val then
          if j.val % 2 = 0 then prev i j else prev (i + 1) j
        else if j.val = r.val then v_next else 0
      I.stepRed i r (prefixMask (r.val + 1) m)

private def sweepPlays {k : Nat} (I : GIKInstance k) : Nat → Nat → (Fin k → Nat)
  | 0, _ => fun _ => 0
  | t + 1, i =>
      let prev := sweepPlays I t
      if ht : t < k then
        let r : Fin k := ⟨t, ht⟩
        let mv :=
          if t % 2 = 0 then forwardSweep I prev r i
          else backwardSweepRev I prev r (I.a - i)
        fun j => if j.val = t then mv else prev i j
      else prev i

private theorem forwardSweep_le {k : Nat} (I : GIKInstance k) (prev : Nat → Fin k → Nat)
    (r : Fin k) : ∀ i : Nat, forwardSweep I prev r i ≤ I.b
  | 0 => I.rootWhite_le r _
  | i + 1 => I.stepRed_le i r _

private theorem backwardSweepRev_le {k : Nat} (I : GIKInstance k) (prev : Nat → Fin k → Nat)
    (r : Fin k) : ∀ d : Nat, backwardSweepRev I prev r d ≤ I.b
  | 0 => I.termBlack_le r _
  | d + 1 => I.stepRed_le _ r _

private theorem sweepPlays_succ {k : Nat} (I : GIKInstance k) (t i : Nat) (j : Fin k) :
    sweepPlays I (t + 1) i j =
      if ht : t < k then
        if j.val = t then
          if t % 2 = 0 then forwardSweep I (sweepPlays I t) ⟨t, ht⟩ i
          else backwardSweepRev I (sweepPlays I t) ⟨t, ht⟩ (I.a - i)
        else sweepPlays I t i j
      else sweepPlays I t i j := by
  dsimp only [sweepPlays]
  refine if ht : t < k then ?_ else ?_
  · rw [gi_dite_pos ht, gi_dite_pos ht]
  · rw [gi_dite_neg ht, gi_dite_neg ht]

private theorem sweepPlays_bounded {k : Nat} (I : GIKInstance k) :
    ∀ (t i : Nat), PlayBounded I.b (sweepPlays I t i)
  | 0, _, _ => Nat.zero_le I.b
  | t + 1, i, j => by
      rw [sweepPlays_succ]
      refine if ht : t < k then ?_ else ?_
      · rw [gi_dite_pos ht]
        refine if hjt : j.val = t then ?_ else ?_
        · rw [gi_ite_pos hjt]
          refine if hev : t % 2 = 0 then ?_ else ?_
          · rw [gi_ite_pos hev]; exact forwardSweep_le I _ _ i
          · rw [gi_ite_neg hev]; exact backwardSweepRev_le I _ _ (I.a - i)
        · rw [gi_ite_neg hjt]; exact sweepPlays_bounded I t i j
      · rw [gi_dite_neg ht]; exact sweepPlays_bounded I t i j

private theorem sweepPlays_stable {k : Nat} (I : GIKInstance k) (i : Nat) :
    ∀ {t₁ t₂ : Nat} (j : Fin k), j.val < t₁ → t₁ ≤ t₂ →
      sweepPlays I t₂ i j = sweepPlays I t₁ i j := by
  intro t₁ t₂ j hj hle
  induction t₂ with
  | zero => omega
  | succ t₂ ih =>
      rcases Nat.eq_or_lt_of_le hle with rfl | hlt
      · rfl
      · have ih' := ih (Nat.le_of_lt_succ hlt)
        have hne : j.val ≠ t₂ := by omega
        rw [sweepPlays_succ]
        refine if ht2 : t₂ < k then ?_ else ?_
        · rw [gi_dite_pos ht2, gi_ite_neg hne]; exact ih'
        · rw [gi_dite_neg ht2]; exact ih'

private theorem sweepPlays_prefix_eq {k : Nat} (I : GIKInstance k) (i : Nat) (r : Fin k) :
    prefixMask r.val (sweepPlays I r.val i) = prefixMask r.val (sweepPlays I k i) := by
  apply prefixMask_congr
  intro j hj
  exact (sweepPlays_stable I i j hj (Nat.le_of_lt r.isLt)).symm

private theorem sweepPlays_even_zero {k : Nat} (I : GIKInstance k) (r : Fin k)
    (hev : r.val % 2 = 0) :
    sweepPlays I k 0 r = I.rootWhite r (prefixMask r.val (sweepPlays I k 0)) := by
  have hst := sweepPlays_stable I 0 r (Nat.lt_succ_self r.val) r.isLt
  rw [hst, sweepPlays_succ, gi_dite_pos r.isLt, gi_ite_pos rfl, gi_ite_pos hev]
  dsimp only [forwardSweep]
  rw [sweepPlays_prefix_eq]

private theorem sweepPlays_odd_end {k : Nat} (I : GIKInstance k) (r : Fin k)
    (hodd : r.val % 2 ≠ 0) :
    sweepPlays I k I.a r = I.termBlack r (prefixMask r.val (sweepPlays I k I.a)) := by
  have hst := sweepPlays_stable I I.a r (Nat.lt_succ_self r.val) r.isLt
  rw [hst, sweepPlays_succ, gi_dite_pos r.isLt, gi_ite_pos rfl, gi_ite_neg hodd, Nat.sub_self]
  dsimp only [backwardSweepRev]
  rw [sweepPlays_prefix_eq]

private theorem sweepPlays_step_even {k : Nat} (I : GIKInstance k) (i : Nat) (r : Fin k)
    (hev : r.val % 2 = 0) :
    sweepPlays I k (i + 1) r =
      I.stepRed i r (prefixMask (r.val + 1) (mergeMaster (sweepPlays I k i) (sweepPlays I k (i + 1)))) := by
  have hst1 := sweepPlays_stable I (i + 1) r (Nat.lt_succ_self r.val) r.isLt
  have hst0 := sweepPlays_stable I i r (Nat.lt_succ_self r.val) r.isLt
  rw [hst1, sweepPlays_succ, gi_dite_pos r.isLt, gi_ite_pos rfl, gi_ite_pos hev]
  dsimp only [forwardSweep]
  congr 1
  apply prefixMask_congr
  intro j hj
  refine if hjlt : j.val < r.val then ?_ else ?_
  · rw [gi_ite_pos hjlt]
    dsimp only [mergeMaster]
    refine if hje : j.val % 2 = 0 then ?_ else ?_
    · rw [gi_ite_pos hje, gi_ite_pos hje]
      exact (sweepPlays_stable I i j hjlt (Nat.le_of_lt r.isLt)).symm
    · rw [gi_ite_neg hje, gi_ite_neg hje]
      exact (sweepPlays_stable I (i + 1) j hjlt (Nat.le_of_lt r.isLt)).symm
  · have hjeq : j.val = r.val := by omega
    have hjFin : j = r := Fin.ext hjeq
    subst hjFin
    rw [gi_ite_neg (Nat.lt_irrefl j.val), gi_ite_pos rfl]
    dsimp only [mergeMaster]
    rw [gi_ite_pos hev, hst0, sweepPlays_succ, gi_dite_pos j.isLt, gi_ite_pos rfl, gi_ite_pos hev]

private theorem sweepPlays_step_odd {k : Nat} (I : GIKInstance k) {i : Nat} (hi : i + 1 ≤ I.a)
    (r : Fin k) (hodd : r.val % 2 ≠ 0) :
    sweepPlays I k i r =
      I.stepRed i r (prefixMask (r.val + 1) (mergeMaster (sweepPlays I k i) (sweepPlays I k (i + 1)))) := by
  have hst0 := sweepPlays_stable I i r (Nat.lt_succ_self r.val) r.isLt
  have hst1 := sweepPlays_stable I (i + 1) r (Nat.lt_succ_self r.val) r.isLt
  rw [hst0, sweepPlays_succ, gi_dite_pos r.isLt, gi_ite_pos rfl, gi_ite_neg hodd]
  have hsub : I.a - i = (I.a - (i + 1)) + 1 := by omega
  have hsub2 : I.a - ((I.a - (i + 1)) + 1) = i := by omega
  rw [hsub]
  dsimp only [backwardSweepRev]
  rw [hsub2]
  congr 1
  apply prefixMask_congr
  intro j hj
  refine if hjlt : j.val < r.val then ?_ else ?_
  · rw [gi_ite_pos hjlt]
    dsimp only [mergeMaster]
    refine if hje : j.val % 2 = 0 then ?_ else ?_
    · rw [gi_ite_pos hje, gi_ite_pos hje]
      exact (sweepPlays_stable I i j hjlt (Nat.le_of_lt r.isLt)).symm
    · rw [gi_ite_neg hje, gi_ite_neg hje]
      exact (sweepPlays_stable I (i + 1) j hjlt (Nat.le_of_lt r.isLt)).symm
  · have hjeq : j.val = r.val := by omega
    have hjFin : j = r := Fin.ext hjeq
    subst hjFin
    rw [gi_ite_neg (Nat.lt_irrefl j.val), gi_ite_pos rfl]
    dsimp only [mergeMaster]
    rw [gi_ite_neg hodd, hst1, sweepPlays_succ, gi_dite_pos j.isLt, gi_ite_pos rfl, gi_ite_neg hodd]

private theorem causalPlay_unique {k : Nat} {σ τ : CausalStrat k} {p : Fin k → Nat}
    (hp : ∀ r : Fin k, p r =
      if r.val % 2 = 0 then σ r (prefixMask r.val p) else τ r (prefixMask r.val p)) :
    playStrategies σ τ = p := by
  suffices ∀ n : Nat, ∀ r : Fin k, r.val < n → playStrategies σ τ r = p r by
    funext r; exact this k r r.isLt
  intro n
  induction n with
  | zero => intro _ hr; omega
  | succ n ih =>
      intro r hr
      refine if hlt : r.val < n then ih r hlt else ?_
      have hreq : r.val = n := by omega
      rw [playStrategies_at, hp r]
      have hm : prefixMask r.val (playStrategies σ τ) = prefixMask r.val p := by
        apply prefixMask_congr
        intro j hj
        exact ih j (by omega)
      rw [hm]

private theorem rootPlay_sweep_eq {k : Nat} (I : GIKInstance k) :
    I.rootPlay (sweepPlays I k 0) = sweepPlays I k 0 := by
  apply causalPlay_unique
  intro r
  refine if hev : r.val % 2 = 0 then ?_ else ?_
  · rw [gi_ite_pos hev]; exact sweepPlays_even_zero I r hev
  · rw [gi_ite_neg hev]

private theorem termPlay_sweep_eq {k : Nat} (I : GIKInstance k) :
    I.termPlay (sweepPlays I k I.a) = sweepPlays I k I.a := by
  apply causalPlay_unique
  intro r
  refine if hev : r.val % 2 = 0 then ?_ else ?_
  · rw [gi_ite_pos hev]
  · rw [gi_ite_neg hev]; exact sweepPlays_odd_end I r hev

private theorem topPlay_sweep_eq {k : Nat} (I : GIKInstance k) {i : Nat} (hi : i + 1 ≤ I.a) :
    I.topPlay i (mergeMaster (sweepPlays I k i) (sweepPlays I k (i + 1))) = sweepPlays I k i := by
  funext r
  dsimp only [GIKInstance.topPlay, mergeMaster]
  refine if hev : r.val % 2 = 0 then ?_ else ?_
  · rw [gi_ite_pos hev, gi_ite_pos hev]
  · rw [gi_ite_neg hev]; exact (sweepPlays_step_odd I hi r hev).symm

private theorem botPlay_sweep_eq {k : Nat} (I : GIKInstance k) (i : Nat) :
    I.botPlay i (mergeMaster (sweepPlays I k i) (sweepPlays I k (i + 1))) =
      sweepPlays I k (i + 1) := by
  funext r
  dsimp only [GIKInstance.botPlay, mergeMaster]
  refine if hev : r.val % 2 = 0 then ?_ else ?_
  · rw [gi_ite_pos hev]; exact (sweepPlays_step_even I i r hev).symm
  · rw [gi_ite_neg hev, gi_ite_neg hev]

private def findBoolDrop {k : Nat} (I : GIKInstance k) :
    ∀ (m : Nat), m ≤ I.a →
      I.payoff 0 (sweepPlays I k 0) = true →
      I.payoff m (sweepPlays I k m) = false →
      GIKSolution I
  | 0, _, h0, hm => by rw [h0] at hm; cases hm
  | m + 1, hle, h0, hsucc =>
      match hcur : I.payoff m (sweepPlays I k m) with
      | true =>
          let mst := mergeMaster (sweepPlays I k m) (sweepPlays I k (m + 1))
          have hmst : PlayBounded I.b mst := fun r => by
            dsimp only [mst, mergeMaster]
            exact if h : r.val % 2 = 0 then by rw [gi_ite_pos h]; exact sweepPlays_bounded I k _ r
              else by rw [gi_ite_neg h]; exact sweepPlays_bounded I k _ r
          have htop : I.payoff m (I.topPlay m mst) = true := by
            rw [topPlay_sweep_eq I hle]; exact hcur
          have hbot : I.payoff (m + 1) (I.botPlay m mst) = false := by
            rw [botPlay_sweep_eq I m]; exact hsucc
          .stepFail m mst hle hmst htop hbot
      | false =>
          findBoolDrop I m (Nat.le_of_succ_le hle) h0 hcur

/-- **Choice-Free Constructive `GI_k` Totality (`giK_total`, `[propext, Quot.sound]`):**
Every `GIKInstance k` constructively yields a `GIKSolution I` via `k` alternating forward and
backward sweeps across `[0, I.a]`. -/
def giK_total {k : Nat} (I : GIKInstance k) : GIKSolution I :=
  match h0 : I.payoff 0 (sweepPlays I k 0) with
  | false =>
      .rootFail (sweepPlays I k 0) (sweepPlays_bounded I k 0)
        (by rw [rootPlay_sweep_eq]; exact h0)
  | true =>
      match ha : I.payoff I.a (sweepPlays I k I.a) with
      | true =>
          .termFail (sweepPlays I k I.a) (sweepPlays_bounded I k I.a)
            (by rw [termPlay_sweep_eq]; exact ha)
      | false =>
          findBoolDrop I I.a (Nat.le_refl I.a) h0 ha

/-- Abstract structural lifting `GI_k → GI_{k+1}` padding a dummy `(k + 1)`-st move ignored by
`payoff` (`GIKInstance.liftSucc`). -/
def GIKInstance.liftSucc {k : Nat} (I : GIKInstance k) : GIKInstance (k + 1) where
  a := I.a
  b := I.b
  payoff i u := I.payoff i (fun r => u r.castSucc)
  rootWhite r u :=
    if h : r.val < k then I.rootWhite ⟨r.val, h⟩ (fun j => u j.castSucc) else 0
  stepRed i r u :=
    if h : r.val < k then I.stepRed i ⟨r.val, h⟩ (fun j => u j.castSucc) else 0
  termBlack r u :=
    if h : r.val < k then I.termBlack ⟨r.val, h⟩ (fun j => u j.castSucc) else 0
  rootWhite_le r u :=
    if h : r.val < k then by rw [gi_dite_pos h]; exact I.rootWhite_le _ _
    else by rw [gi_dite_neg h]; exact Nat.zero_le _
  stepRed_le i r u :=
    if h : r.val < k then by rw [gi_dite_pos h]; exact I.stepRed_le _ _ _
    else by rw [gi_dite_neg h]; exact Nat.zero_le _
  termBlack_le r u :=
    if h : r.val < k then by rw [gi_dite_pos h]; exact I.termBlack_le _ _
    else by rw [gi_dite_neg h]; exact Nat.zero_le _

/-! ## Section 3: Pure `PV₁` Syntactic `GI_k` Instances, `GI_1 ≡_m PLS`, & `CPLS ≤_m GI_2` -/

@[simp] private theorem gi_evalTermPure_succTerm {ctx : Nat} (ρ : Fin ctx → Nat)
    (t : PV1Term false ctx) :
    evalTermPure ρ (succTerm t) = evalTermPure ρ t + 1 :=
  BoundedArithmeticCollapseCore.evalTermPure_succTerm ρ t

@[simp] private theorem gi_evalTermPure_addTerm {ctx : Nat} (ρ : Fin ctx → Nat)
    (t₁ t₂ : PV1Term false ctx) :
    evalTermPure ρ (addTerm t₁ t₂) = evalTermPure ρ t₁ + evalTermPure ρ t₂ :=
  BoundedArithmeticCollapseCore.evalTermPure_addTerm ρ t₁ t₂

/-- Pack a `k`-tuple of natural numbers into a single `Nat` via right-nested `pairNat`. -/
def packMoves : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 0
  | _ + 1, u => pairNat (u 0) (packMoves (fun j => u j.succ))

/-- Unpack a `Nat` into a `k`-tuple of natural numbers via `fstNat` / `sndNat`. -/
def unpackMoves : {k : Nat} → Nat → (Fin k → Nat)
  | 0, _ => Fin.elim0
  | _ + 1, w => Fin.cases (fstNat w) (unpackMoves (sndNat w))

/-- `unpackMoves` is a left inverse to `packMoves`. -/
@[simp] theorem unpackMoves_packMoves :
    ∀ {k : Nat} (u : Fin k → Nat), unpackMoves (packMoves u) = u
  | 0, u => by funext i; exact Fin.elim0 i
  | _ + 1, u => by
      funext i
      cases i using Fin.cases with
      | zero => simp [packMoves, unpackMoves]
      | succ j =>
          simp only [packMoves, unpackMoves, Fin.cases_succ, sndNat_pairNat]
          exact congrFun (unpackMoves_packMoves (fun r => u r.succ)) j

/-- Pure `PV₁` upper-bound term for `packMoves u` when every entry satisfies `u r ≤ bT`. -/
def movesBoundTerm : (k : Nat) → {ctx : Nat} → PV1Term false ctx → PV1Term false ctx
  | 0, _, _ => zeroTerm
  | k + 1, _, bT => pairBoundTerm bT (movesBoundTerm k bT)

/-- Pure `PV₁` term packing `k` component terms into a single `pairTerm`-nested term. -/
def packMovesTerm : {k ctx : Nat} → (Fin k → PV1Term false ctx) → PV1Term false ctx
  | 0, _, _ => zeroTerm
  | _ + 1, _, ts => pairTerm (ts 0) (packMovesTerm (fun j => ts j.succ))

/-- Pure `PV₁` component extraction `r : Fin k` from a packed move term `t`. -/
def unpackMovesTerm : {k ctx : Nat} → PV1Term false ctx → Fin k → PV1Term false ctx
  | 0, _, _, r => Fin.elim0 r
  | _ + 1, _, t, r => Fin.cases (fstTerm t) (unpackMovesTerm (sndTerm t)) r

/-- Evaluation of `packMovesTerm` matches `packMoves`. -/
@[simp] theorem evalTermPure_packMovesTerm :
    ∀ {k ctx : Nat} (ρ : Fin ctx → Nat) (ts : Fin k → PV1Term false ctx),
      evalTermPure ρ (packMovesTerm ts) = packMoves (fun r => evalTermPure ρ (ts r))
  | 0, _, _, _ => rfl
  | _ + 1, _, ρ, ts => by
      simp only [packMovesTerm, packMoves, evalTermPure_pairTerm,
        evalTermPure_packMovesTerm ρ (fun j => ts j.succ)]

/-- Evaluation of `unpackMovesTerm` matches `unpackMoves`. -/
@[simp] theorem evalTermPure_unpackMovesTerm :
    ∀ {k ctx : Nat} (ρ : Fin ctx → Nat) (t : PV1Term false ctx) (r : Fin k),
      evalTermPure ρ (unpackMovesTerm t r) = unpackMoves (evalTermPure ρ t) r
  | 0, _, _, _, r => Fin.elim0 r
  | _ + 1, _, ρ, t, r => by
      cases r using Fin.cases with
      | zero => simp [unpackMovesTerm, unpackMoves]
      | succ j =>
          have ih := evalTermPure_unpackMovesTerm ρ (sndTerm t) j
          simp only [unpackMovesTerm, unpackMoves, Fin.cases_succ, evalTermPure_sndTerm] at ih ⊢
          exact ih

/-- Every `PlayBounded (evalTermPure ρ bT) u` tuple packs within `movesBoundTerm k bT`. -/
theorem packMoves_le_movesBoundTerm :
    ∀ {k ctx : Nat} (ρ : Fin ctx → Nat) (bT : PV1Term false ctx) {u : Fin k → Nat},
      PlayBounded (evalTermPure ρ bT) u →
      packMoves u ≤ evalTermPure ρ (movesBoundTerm k bT)
  | 0, _, _, _, _, _ => Nat.le_refl 0
  | k + 1, _, ρ, bT, u, hu => by
      dsimp only [packMoves, movesBoundTerm]
      exact pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ bT (movesBoundTerm k bT)
        (hu 0) (packMoves_le_movesBoundTerm ρ bT (fun j => hu j.succ))

/-- Pure `PV₁` term masking coordinates `≥ len` of a packed `k`-move term `t` to `0`. -/
def prefixMaskTerm {k ctx : Nat} (len : Nat) (t : PV1Term false ctx) : PV1Term false ctx :=
  packMovesTerm (fun j : Fin k => if j.val < len then unpackMovesTerm t j else zeroTerm)

/-- Evaluation of `prefixMaskTerm` equals `packMoves (prefixMask len (unpackMoves ...))`. -/
@[simp] theorem evalTermPure_prefixMaskTerm {k ctx : Nat} (ρ : Fin ctx → Nat) (len : Nat)
    (t : PV1Term false ctx) :
    evalTermPure ρ (prefixMaskTerm (k := k) len t) =
      packMoves (prefixMask len (unpackMoves (k := k) (evalTermPure ρ t))) := by
  rw [prefixMaskTerm, evalTermPure_packMovesTerm]
  congr 1; funext j
  dsimp only [prefixMask]
  split_ifs <;> simp

/-- Pure `PV₁` check (`= 1`) that every unpacked coordinate `r : Fin k` of `t` satisfies `≤ bT`. -/
def allMovesBoundedBTerm : (k : Nat) → {ctx : Nat} →
    PV1Term false ctx → PV1Term false ctx → PV1Term false ctx
  | 0, _, _, _ => oneTerm
  | k + 1, _, bT, t =>
      andBTerm (leBTerm (fstTerm t) bT) (allMovesBoundedBTerm k bT (sndTerm t))

private theorem gi_allMovesBoundedBTerm_zero_or_one :
    ∀ (k : Nat) {ctx : Nat} (ρ : Fin ctx → Nat) (bT t : PV1Term false ctx),
      evalTermPure ρ (allMovesBoundedBTerm k bT t) = 0 ∨
      evalTermPure ρ (allMovesBoundedBTerm k bT t) = 1
  | 0, _, _, _, _ => Or.inr (evalTermPure_oneTerm _)
  | k + 1, _, ρ, bT, t => by
      simp only [allMovesBoundedBTerm, evalTermPure_andBTerm]
      split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

/-- `allMovesBoundedBTerm` evaluates to `1` iff `PlayBounded (evalTermPure ρ bT) (unpackMoves w)`. -/
theorem eval_allMovesBoundedBTerm_iff :
    ∀ (k : Nat) {ctx : Nat} (ρ : Fin ctx → Nat) (bT t : PV1Term false ctx),
      evalTermPure ρ (allMovesBoundedBTerm k bT t) = 1 ↔
        PlayBounded (evalTermPure ρ bT) (unpackMoves (k := k) (evalTermPure ρ t))
  | 0, _, _, _, _ => by
      simp only [allMovesBoundedBTerm, evalTermPure_oneTerm, true_iff]
      intro r; exact Fin.elim0 r
  | k + 1, _, ρ, bT, t => by
      simp only [allMovesBoundedBTerm, evalTermPure_andBTerm, evalTermPure_leBTerm,
        evalTermPure_fstTerm]
      have ih := eval_allMovesBoundedBTerm_iff k ρ bT (sndTerm t)
      have h01 := gi_allMovesBoundedBTerm_zero_or_one k ρ bT (sndTerm t)
      simp only [evalTermPure_sndTerm] at ih
      constructor
      · intro h
        by_cases h0 : fstNat (evalTermPure ρ t) ≤ evalTermPure ρ bT
        · rcases h01 with hr0 | hr1
          · simp [h0, hr0] at h
          · have hr' := ih.mp hr1
            intro r
            cases r using Fin.cases with
            | zero => exact h0
            | succ j => exact hr' j
        · simp [h0] at h
      · intro hpb
        have h0 : fstNat (evalTermPure ρ t) ≤ evalTermPure ρ bT := hpb 0
        have hr : evalTermPure ρ (allMovesBoundedBTerm k bT (sndTerm t)) = 1 := by
          rw [ih]; intro j; exact hpb j.succ
        simp [h0, hr]

/-- Syntactic pure-`PV₁` `k`-Turn Game Induction instance (`PV1GIKInstance k ctx`):
all move vectors are passed as packed naturals (`packMoves`), keeping fixed context arities:
- `payoffPred` has context `ctx + 2` (`0 = packedMoves`, `1 = i`, tail `= ρ`),
- `rootWhiteRaw r` has context `ctx + 1` (`0 = packedHist`, tail `= ρ`),
- `stepRedRaw r` has context `ctx + 2` (`0 = packedHist`, `1 = i`, tail `= ρ`),
- `termBlackRaw r` has context `ctx + 1` (`0 = packedHist`, tail `= ρ`). -/
structure PV1GIKInstance (k ctx : Nat) where
  -- Level bound `a(ρ)`.
  aBound : PV1Term false ctx
  -- Move bound `b(ρ)`.
  bBound : PV1Term false ctx
  -- Payoff indicator (`= 1` iff White wins `(i, unpackMoves u)`).
  payoffPred : PV1Term false (ctx + 2)
  -- Raw White root strategy at round `r`.
  rootWhiteRaw : Fin k → PV1Term false (ctx + 1)
  -- Raw step game-reduction map at round `r`.
  stepRedRaw : Fin k → PV1Term false (ctx + 2)
  -- Raw Black terminal counter-strategy at round `r`.
  termBlackRaw : Fin k → PV1Term false (ctx + 1)

/-- Feasibility-capped root strategy term `min(rootWhiteRaw r, bBound)`. -/
def PV1GIKInstance.rootWhite {k ctx : Nat} (I : PV1GIKInstance k ctx) (r : Fin k) :
    PV1Term false (ctx + 1) :=
  minTerm (I.rootWhiteRaw r) (I.bBound.rename Fin.succ)

/-- Feasibility-capped step reduction term `min(stepRedRaw r, bBound)`. -/
def PV1GIKInstance.stepRed {k ctx : Nat} (I : PV1GIKInstance k ctx) (r : Fin k) :
    PV1Term false (ctx + 2) :=
  minTerm (I.stepRedRaw r) ((I.bBound.rename Fin.succ).rename Fin.succ)

/-- Feasibility-capped terminal strategy term `min(termBlackRaw r, bBound)`. -/
def PV1GIKInstance.termBlack {k ctx : Nat} (I : PV1GIKInstance k ctx) (r : Fin k) :
    PV1Term false (ctx + 1) :=
  minTerm (I.termBlackRaw r) (I.bBound.rename Fin.succ)

/-- Semantic evaluation of `I` at environment `ρ : Fin ctx → Nat` as an abstract `GIKInstance k`. -/
def PV1GIKInstance.toAbstract {k ctx : Nat} (I : PV1GIKInstance k ctx)
    (ρ : Fin ctx → Nat) : GIKInstance k where
  a := evalTermPure ρ I.aBound
  b := evalTermPure ρ I.bBound
  payoff i u := decide (evalTermPure (consEnv (packMoves u) (consEnv i ρ)) I.payoffPred = 1)
  rootWhite r u := evalTermPure (consEnv (packMoves u) ρ) (I.rootWhite r)
  stepRed i r u := evalTermPure (consEnv (packMoves u) (consEnv i ρ)) (I.stepRed r)
  termBlack r u := evalTermPure (consEnv (packMoves u) ρ) (I.termBlack r)
  rootWhite_le r u := by
    simp only [PV1GIKInstance.rootWhite, evalTermPure_minTerm, evalTermPure_weaken]
    exact Nat.min_le_right _ _
  stepRed_le i r u := by
    simp only [PV1GIKInstance.stepRed, evalTermPure_minTerm, evalTermPure_weaken]
    exact Nat.min_le_right _ _
  termBlack_le r u := by
    simp only [PV1GIKInstance.termBlack, evalTermPure_minTerm, evalTermPure_weaken]
    exact Nat.min_le_right _ _

private def substCtx1 {ctx ctx' : Nat} (pMap : Fin ctx → PV1Term false ctx')
    (t0 : PV1Term false ctx') (e : PV1Term false (ctx + 1)) : PV1Term false ctx' :=
  e.subst (Fin.cases t0 pMap)

private def substCtx2 {ctx ctx' : Nat} (pMap : Fin ctx → PV1Term false ctx')
    (tI t0 : PV1Term false ctx') (e : PV1Term false (ctx + 2)) : PV1Term false ctx' :=
  e.subst (Fin.cases t0 (Fin.cases tI pMap))

private theorem eval_substCtx1 {ctx ctx' : Nat} (pMap : Fin ctx → PV1Term false ctx')
    (t0 : PV1Term false ctx') (e : PV1Term false (ctx + 1)) (ρ' : Fin ctx' → Nat) :
    evalTermPure ρ' (substCtx1 pMap t0 e) =
      evalTermPure (consEnv (evalTermPure ρ' t0) (fun j => evalTermPure ρ' (pMap j))) e := by
  simp only [substCtx1, evalTermPure_subst]
  congr 1; funext j; cases j using Fin.cases <;> rfl

private theorem eval_substCtx2 {ctx ctx' : Nat} (pMap : Fin ctx → PV1Term false ctx')
    (tI t0 : PV1Term false ctx') (e : PV1Term false (ctx + 2)) (ρ' : Fin ctx' → Nat) :
    evalTermPure ρ' (substCtx2 pMap tI t0 e) =
      evalTermPure
        (consEnv (evalTermPure ρ' t0)
          (consEnv (evalTermPure ρ' tI) (fun j => evalTermPure ρ' (pMap j)))) e := by
  simp only [substCtx2, evalTermPure_subst]
  congr 1; funext j; cases j using Fin.cases with
  | zero => rfl
  | succ q => cases q using Fin.cases <;> rfl

private def rootPlayPrefixTerm {k ctx ctx' : Nat} (I : PV1GIKInstance k ctx)
    (pMap : Fin ctx → PV1Term false ctx') (mT : PV1Term false ctx') :
    Nat → PV1Term false ctx'
  | 0 => packMovesTerm (fun _ : Fin k => zeroTerm)
  | t + 1 =>
      let prev := rootPlayPrefixTerm I pMap mT t
      if ht : t < k then
        let r : Fin k := ⟨t, ht⟩
        let mv :=
          if t % 2 = 0 then substCtx1 pMap (prefixMaskTerm (k := k) t prev) (I.rootWhite r)
          else unpackMovesTerm mT r
        packMovesTerm (fun j : Fin k => if j.val = t then mv else unpackMovesTerm prev j)
      else prev

private def termPlayPrefixTerm {k ctx ctx' : Nat} (I : PV1GIKInstance k ctx)
    (pMap : Fin ctx → PV1Term false ctx') (mT : PV1Term false ctx') :
    Nat → PV1Term false ctx'
  | 0 => packMovesTerm (fun _ : Fin k => zeroTerm)
  | t + 1 =>
      let prev := termPlayPrefixTerm I pMap mT t
      if ht : t < k then
        let r : Fin k := ⟨t, ht⟩
        let mv :=
          if t % 2 = 0 then unpackMovesTerm mT r
          else substCtx1 pMap (prefixMaskTerm (k := k) t prev) (I.termBlack r)
        packMovesTerm (fun j : Fin k => if j.val = t then mv else unpackMovesTerm prev j)
      else prev

/-- Pure `PV₁` term computing `packMoves ((I.toAbstract ρ).rootPlay (unpackMoves m))`. -/
def PV1GIKInstance.rootPlayTerm {k ctx ctx' : Nat} (I : PV1GIKInstance k ctx)
    (pMap : Fin ctx → PV1Term false ctx') (mT : PV1Term false ctx') : PV1Term false ctx' :=
  rootPlayPrefixTerm I pMap mT k

/-- Pure `PV₁` term computing `packMoves ((I.toAbstract ρ).termPlay (unpackMoves m))`. -/
def PV1GIKInstance.termPlayTerm {k ctx ctx' : Nat} (I : PV1GIKInstance k ctx)
    (pMap : Fin ctx → PV1Term false ctx') (mT : PV1Term false ctx') : PV1Term false ctx' :=
  termPlayPrefixTerm I pMap mT k

/-- Pure `PV₁` term computing `packMoves ((I.toAbstract ρ).topPlay i (unpackMoves m))`. -/
def PV1GIKInstance.topPlayTerm {k ctx ctx' : Nat} (I : PV1GIKInstance k ctx)
    (pMap : Fin ctx → PV1Term false ctx') (iT mT : PV1Term false ctx') : PV1Term false ctx' :=
  packMovesTerm fun r : Fin k =>
    if r.val % 2 = 0 then unpackMovesTerm mT r
    else substCtx2 pMap iT (prefixMaskTerm (k := k) (r.val + 1) mT) (I.stepRed r)

/-- Pure `PV₁` term computing `packMoves ((I.toAbstract ρ).botPlay i (unpackMoves m))`. -/
def PV1GIKInstance.botPlayTerm {k ctx ctx' : Nat} (I : PV1GIKInstance k ctx)
    (pMap : Fin ctx → PV1Term false ctx') (iT mT : PV1Term false ctx') : PV1Term false ctx' :=
  packMovesTerm fun r : Fin k =>
    if r.val % 2 = 0 then substCtx2 pMap iT (prefixMaskTerm (k := k) (r.val + 1) mT) (I.stepRed r)
    else unpackMovesTerm mT r

private theorem eval_rootPlayTerm {k ctx ctx' : Nat} (I : PV1GIKInstance k ctx)
    (pMap : Fin ctx → PV1Term false ctx') (mT : PV1Term false ctx') (ρ' : Fin ctx' → Nat) :
    let ρ := fun j => evalTermPure ρ' (pMap j)
    evalTermPure ρ' (I.rootPlayTerm pMap mT) =
      packMoves ((I.toAbstract ρ).rootPlay (unpackMoves (evalTermPure ρ' mT))) := by
  intro ρ
  suffices ∀ t : Nat, evalTermPure ρ' (rootPlayPrefixTerm I pMap mT t) =
      packMoves (buildPlayPrefix true (I.toAbstract ρ).rootWhite
        (fun r _ => unpackMoves (evalTermPure ρ' mT) r) t) by
    exact this k
  intro t
  induction t with
  | zero =>
      dsimp only [rootPlayPrefixTerm, buildPlayPrefix]
      simp only [evalTermPure_packMovesTerm, evalTermPure_zeroTerm]
  | succ t ih =>
      dsimp only [rootPlayPrefixTerm, buildPlayPrefix]
      by_cases ht : t < k
      · simp only [ht, ↓reduceDIte, evalTermPure_packMovesTerm]
        congr 1; funext j
        by_cases hjt : j.val = t
        · simp only [hjt, ↓reduceIte]
          by_cases hev : t % 2 = 0
          · simp [hev, eval_substCtx1, evalTermPure_prefixMaskTerm, ih, unpackMoves_packMoves]
            rfl
          · have hne : (t % 2 == 0) = false := beq_false_of_ne hev
            simp [hev, hne, evalTermPure_unpackMovesTerm]
        · simp only [hjt, ↓reduceIte, evalTermPure_unpackMovesTerm, ih, unpackMoves_packMoves]
      · simp only [ht, ↓reduceDIte, ih]

private theorem eval_termPlayTerm {k ctx ctx' : Nat} (I : PV1GIKInstance k ctx)
    (pMap : Fin ctx → PV1Term false ctx') (mT : PV1Term false ctx') (ρ' : Fin ctx' → Nat) :
    let ρ := fun j => evalTermPure ρ' (pMap j)
    evalTermPure ρ' (I.termPlayTerm pMap mT) =
      packMoves ((I.toAbstract ρ).termPlay (unpackMoves (evalTermPure ρ' mT))) := by
  intro ρ
  suffices ∀ t : Nat, evalTermPure ρ' (termPlayPrefixTerm I pMap mT t) =
      packMoves (buildPlayPrefix true (fun r _ => unpackMoves (evalTermPure ρ' mT) r)
        (I.toAbstract ρ).termBlack t) by
    exact this k
  intro t
  induction t with
  | zero =>
      dsimp only [termPlayPrefixTerm, buildPlayPrefix]
      simp only [evalTermPure_packMovesTerm, evalTermPure_zeroTerm]
  | succ t ih =>
      dsimp only [termPlayPrefixTerm, buildPlayPrefix]
      by_cases ht : t < k
      · simp only [ht, ↓reduceDIte, evalTermPure_packMovesTerm]
        congr 1; funext j
        by_cases hjt : j.val = t
        · simp only [hjt, ↓reduceIte]
          by_cases hev : t % 2 = 0
          · simp [hev, evalTermPure_unpackMovesTerm]
          · have hne : (t % 2 == 0) = false := beq_false_of_ne hev
            simp [hev, hne, eval_substCtx1, evalTermPure_prefixMaskTerm, ih, unpackMoves_packMoves]
            rfl
        · simp only [hjt, ↓reduceIte, evalTermPure_unpackMovesTerm, ih, unpackMoves_packMoves]
      · simp only [ht, ↓reduceDIte, ih]

private theorem eval_topPlayTerm {k ctx ctx' : Nat} (I : PV1GIKInstance k ctx)
    (pMap : Fin ctx → PV1Term false ctx') (iT mT : PV1Term false ctx') (ρ' : Fin ctx' → Nat) :
    let ρ := fun j => evalTermPure ρ' (pMap j)
    evalTermPure ρ' (I.topPlayTerm pMap iT mT) =
      packMoves ((I.toAbstract ρ).topPlay (evalTermPure ρ' iT) (unpackMoves (evalTermPure ρ' mT))) := by
  intro ρ
  rw [PV1GIKInstance.topPlayTerm, evalTermPure_packMovesTerm]
  congr 1; funext r
  dsimp only [GIKInstance.topPlay]
  split_ifs
  · exact evalTermPure_unpackMovesTerm ρ' mT r
  · rw [eval_substCtx2, evalTermPure_prefixMaskTerm]; rfl

private theorem eval_botPlayTerm {k ctx ctx' : Nat} (I : PV1GIKInstance k ctx)
    (pMap : Fin ctx → PV1Term false ctx') (iT mT : PV1Term false ctx') (ρ' : Fin ctx' → Nat) :
    let ρ := fun j => evalTermPure ρ' (pMap j)
    evalTermPure ρ' (I.botPlayTerm pMap iT mT) =
      packMoves ((I.toAbstract ρ).botPlay (evalTermPure ρ' iT) (unpackMoves (evalTermPure ρ' mT))) := by
  intro ρ
  rw [PV1GIKInstance.botPlayTerm, evalTermPure_packMovesTerm]
  congr 1; funext r
  dsimp only [GIKInstance.botPlay]
  split_ifs
  · rw [eval_substCtx2, evalTermPure_prefixMaskTerm]; rfl
  · exact evalTermPure_unpackMovesTerm ρ' mT r

/-- Polynomial witness bound for encoded `GI_k` solutions `(tag, pay)`:
- `(0, packMoves m)` for `rootFail`,
- `(1, pairNat i (packMoves m))` for `stepFail`,
- `(2, packMoves m)` for `termFail`. -/
def PV1GIKInstance.witBound {k ctx : Nat} (I : PV1GIKInstance k ctx) : PV1Term false ctx :=
  let mb := movesBoundTerm k I.bBound
  pairBoundTerm twoTerm (maxTerm mb (pairBoundTerm I.aBound mb))

/-- Sharply bounded `PV₁` verifier formula `verForm` (context `ctx + 1`, variable `0 = sol`)
accepting valid `GI_k` solutions. -/
def PV1GIKInstance.verForm {k ctx : Nat} (I : PV1GIKInstance k ctx) : PV1SharpFormula (ctx + 1) :=
  let tag := fstTerm (.var 0)
  let pay := sndTerm (.var 0)
  let pMap : Fin ctx → PV1Term false (ctx + 1) := fun j => .var j.succ
  let aT := I.aBound.rename Fin.succ
  let bT := I.bBound.rename Fin.succ
  let c0 : PV1SharpFormula (ctx + 1) :=
    .conj (.eq tag zeroTerm)
      (.conj (.eq (allMovesBoundedBTerm k bT pay) oneTerm)
        (.neg (.eq (substCtx2 pMap zeroTerm (I.rootPlayTerm pMap pay) I.payoffPred) oneTerm)))
  let iT := fstTerm pay
  let mT := sndTerm pay
  let c1 : PV1SharpFormula (ctx + 1) :=
    .conj (.eq tag oneTerm)
      (.conj (.le (succTerm iT) aT)
        (.conj (.eq (allMovesBoundedBTerm k bT mT) oneTerm)
          (.conj (.eq (substCtx2 pMap iT (I.topPlayTerm pMap iT mT) I.payoffPred) oneTerm)
            (.neg (.eq (substCtx2 pMap (succTerm iT) (I.botPlayTerm pMap iT mT) I.payoffPred)
              oneTerm)))))
  let c2 : PV1SharpFormula (ctx + 1) :=
    .conj (.eq tag twoTerm)
      (.conj (.eq (allMovesBoundedBTerm k bT pay) oneTerm)
        (.eq (substCtx2 pMap aT (I.termPlayTerm pMap pay) I.payoffPred) oneTerm))
  .disj c0 (.disj c1 c2)

/-- Semantic solution predicate for `PV1GIKInstance k ctx` at input `ρ` and witness `sol`. -/
def PV1GIKInstance.IsSolution {k ctx : Nat} (I : PV1GIKInstance k ctx)
    (ρ : Fin ctx → Nat) (sol : Nat) : Prop :=
  let A := I.toAbstract ρ
  let tag := fstNat sol
  let pay := sndNat sol
  (tag = 0 ∧ PlayBounded A.b (unpackMoves (k := k) pay) ∧
    A.payoff 0 (A.rootPlay (unpackMoves pay)) = false) ∨
  (tag = 1 ∧ fstNat pay + 1 ≤ A.a ∧ PlayBounded A.b (unpackMoves (k := k) (sndNat pay)) ∧
    A.payoff (fstNat pay) (A.topPlay (fstNat pay) (unpackMoves (sndNat pay))) = true ∧
    A.payoff (fstNat pay + 1) (A.botPlay (fstNat pay) (unpackMoves (sndNat pay))) = false) ∨
  (tag = 2 ∧ PlayBounded A.b (unpackMoves (k := k) pay) ∧
    A.payoff A.a (A.termPlay (unpackMoves pay)) = true)

/-- Canonical `Nat` encoding of an abstract `GIKSolution (I.toAbstract ρ)`. -/
def PV1GIKInstance.encodeSolution {k ctx : Nat} (I : PV1GIKInstance k ctx)
    (ρ : Fin ctx → Nat) : GIKSolution (I.toAbstract ρ) → Nat
  | .rootFail m _ _ => pairNat 0 (packMoves m)
  | .stepFail i m _ _ _ _ => pairNat 1 (pairNat i (packMoves m))
  | .termFail m _ _ => pairNat 2 (packMoves m)

/-- `evalSharp` on `I.verForm` matches `I.IsSolution` on all environments and candidate codes. -/
theorem PV1GIKInstance.evalSharp_verForm_iff {k ctx : Nat} (I : PV1GIKInstance k ctx)
    (ρ : Fin ctx → Nat) (sol : Nat) :
    evalSharp (consEnv sol ρ) I.verForm = true ↔ I.IsSolution ρ sol := by
  have hp : (fun j : Fin ctx => consEnv sol ρ j.succ) = ρ := rfl
  have hpTerm : (fun j : Fin ctx => evalTermPure (consEnv sol ρ) (.var j.succ)) = ρ := rfl
  simp only [PV1GIKInstance.verForm, PV1GIKInstance.IsSolution, evalSharp,
    Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not]
  change
    ((evalTermPure (consEnv sol ρ) (fstTerm (.var 0)) = evalTermPure (consEnv sol ρ) zeroTerm ∧
      evalTermPure (consEnv sol ρ)
        (allMovesBoundedBTerm k (I.bBound.rename Fin.succ) (sndTerm (.var 0))) =
        evalTermPure (consEnv sol ρ) oneTerm ∧
      ¬ evalTermPure (consEnv sol ρ)
          (substCtx2 (fun j => .var j.succ) zeroTerm
            (I.rootPlayTerm (fun j => .var j.succ) (sndTerm (.var 0))) I.payoffPred) =
          evalTermPure (consEnv sol ρ) oneTerm) ∨
     (evalTermPure (consEnv sol ρ) (fstTerm (.var 0)) = evalTermPure (consEnv sol ρ) oneTerm ∧
      evalTermPure (consEnv sol ρ) (succTerm (fstTerm (sndTerm (.var 0)))) ≤
        evalTermPure (consEnv sol ρ) (I.aBound.rename Fin.succ) ∧
      evalTermPure (consEnv sol ρ)
        (allMovesBoundedBTerm k (I.bBound.rename Fin.succ) (sndTerm (sndTerm (.var 0)))) =
        evalTermPure (consEnv sol ρ) oneTerm ∧
      evalTermPure (consEnv sol ρ)
        (substCtx2 (fun j => .var j.succ) (fstTerm (sndTerm (.var 0)))
          (I.topPlayTerm (fun j => .var j.succ) (fstTerm (sndTerm (.var 0)))
            (sndTerm (sndTerm (.var 0)))) I.payoffPred) =
        evalTermPure (consEnv sol ρ) oneTerm ∧
      ¬ evalTermPure (consEnv sol ρ)
          (substCtx2 (fun j => .var j.succ) (succTerm (fstTerm (sndTerm (.var 0))))
            (I.botPlayTerm (fun j => .var j.succ) (fstTerm (sndTerm (.var 0)))
              (sndTerm (sndTerm (.var 0)))) I.payoffPred) =
          evalTermPure (consEnv sol ρ) oneTerm) ∨
     (evalTermPure (consEnv sol ρ) (fstTerm (.var 0)) = evalTermPure (consEnv sol ρ) twoTerm ∧
      evalTermPure (consEnv sol ρ)
        (allMovesBoundedBTerm k (I.bBound.rename Fin.succ) (sndTerm (.var 0))) =
        evalTermPure (consEnv sol ρ) oneTerm ∧
      evalTermPure (consEnv sol ρ)
        (substCtx2 (fun j => .var j.succ) (I.aBound.rename Fin.succ)
          (I.termPlayTerm (fun j => .var j.succ) (sndTerm (.var 0))) I.payoffPred) =
        evalTermPure (consEnv sol ρ) oneTerm)) ↔ _
  simp only [evalTermPure_fstTerm, evalTermPure_sndTerm, evalTermPure_var, consEnv_zero,
    evalTermPure_zeroTerm, evalTermPure_oneTerm, evalTermPure_twoTerm, gi_evalTermPure_succTerm,
    evalTermPure_weaken, eval_allMovesBoundedBTerm_iff, eval_substCtx2,
    eval_rootPlayTerm, eval_termPlayTerm, eval_topPlayTerm, eval_botPlayTerm, hp, hpTerm,
    PV1GIKInstance.toAbstract, decide_eq_true_eq, decide_eq_false_iff_not]

/-- Every encoded `GIKSolution` lies below `I.witBound` and satisfies `I.IsSolution`. -/
theorem PV1GIKInstance.encodeSolution_spec {k ctx : Nat} (I : PV1GIKInstance k ctx)
    (ρ : Fin ctx → Nat) (s : GIKSolution (I.toAbstract ρ)) :
    I.encodeSolution ρ s ≤ evalTermPure ρ I.witBound ∧
    I.IsSolution ρ (I.encodeSolution ρ s) := by
  have htwo : evalTerm defaultOracleFamily ρ twoTerm = 2 := evalTermPure_twoTerm ρ
  cases s with
  | rootFail m hm hpay =>
      simp only [PV1GIKInstance.encodeSolution, PV1GIKInstance.IsSolution,
        fstNat_pairNat, sndNat_pairNat, unpackMoves_packMoves]
      refine ⟨?_, Or.inl ⟨trivial, hm, hpay⟩⟩
      apply pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ
      · rw [htwo]; omega
      · simp only [evalTermPure, evalTerm_maxTerm]
        exact Nat.le_trans (packMoves_le_movesBoundTerm ρ I.bBound hm) (Nat.le_max_left _ _)
  | stepFail i m hi hm htop hbot =>
      simp only [PV1GIKInstance.encodeSolution, PV1GIKInstance.IsSolution,
        fstNat_pairNat, sndNat_pairNat, unpackMoves_packMoves]
      refine ⟨?_, Or.inr (Or.inl ⟨trivial, hi, hm, htop, hbot⟩)⟩
      apply pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ
      · rw [htwo]; omega
      · simp only [evalTermPure, evalTerm_maxTerm]
        apply Nat.le_trans _ (Nat.le_max_right _ _)
        exact pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ I.aBound
          (movesBoundTerm k I.bBound) (Nat.le_of_succ_le hi)
          (packMoves_le_movesBoundTerm ρ I.bBound hm)
  | termFail m hm hpay =>
      simp only [PV1GIKInstance.encodeSolution, PV1GIKInstance.IsSolution,
        fstNat_pairNat, sndNat_pairNat, unpackMoves_packMoves]
      refine ⟨?_, Or.inr (Or.inr ⟨trivial, hm, hpay⟩)⟩
      apply pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ
      · rw [htwo]
      · simp only [evalTermPure, evalTerm_maxTerm]
        exact Nat.le_trans (packMoves_le_movesBoundTerm ρ I.bBound hm) (Nat.le_max_left _ _)

/-- Package any `PV1GIKInstance k ctx` as a total `PV1SearchProblem ctx` (`TFNP`) via choice-free
`giK_total`. -/
def PV1GIKInstance.toSearchProblem {k ctx : Nat} (I : PV1GIKInstance k ctx) :
    PV1SearchProblem ctx where
  ver := I.verForm.toFunc
  witBound := I.witBound
  total ρ := by
    let s := giK_total (I.toAbstract ρ)
    have hsp := I.encodeSolution_spec ρ s
    refine ⟨I.encodeSolution ρ s, hsp.1, ?_⟩
    rw [evalPV1_sharpToFunc (consEnv (I.encodeSolution ρ s) ρ) I.verForm]
    rw [(I.evalSharp_verForm_iff ρ (I.encodeSolution ρ s)).mpr hsp.2]
    rfl

/-- Exact witness characterization for `I.toSearchProblem`. -/
theorem PV1GIKInstance.toSearchProblem_isSolution_iff {k ctx : Nat} (I : PV1GIKInstance k ctx)
    (ρ : Fin ctx → Nat) (sol : Nat) :
    I.toSearchProblem.IsSolution ρ sol ↔
      sol ≤ evalTermPure ρ I.witBound ∧ I.IsSolution ρ sol := by
  simp only [PV1SearchProblem.IsSolution, PV1GIKInstance.toSearchProblem, evalPV1_sharpToFunc]
  constructor
  · rintro ⟨hle, hv⟩
    refine ⟨hle, (I.evalSharp_verForm_iff ρ sol).mp ?_⟩
    cases h : evalSharp (consEnv sol ρ) I.verForm with
    | true => rfl
    | false => rw [h] at hv; cases hv
  · rintro ⟨hle, hsol⟩
    refine ⟨hle, ?_⟩
    rw [(I.evalSharp_verForm_iff ρ sol).mpr hsol]
    rfl

/-- Bidirectional polynomial-time many-one equivalence (`P ≡_m Q`) between `PV1SearchProblem`s. -/
structure ManyOneEquiv {ctxP ctxQ : Nat}
    (P : PV1SearchProblem ctxP) (Q : PV1SearchProblem ctxQ) where
  -- Forward reduction `P ≤_m Q`.
  toFun : ManyOneReduces P Q
  -- Backward reduction `Q ≤_m P`.
  invFun : ManyOneReduces Q P

/-- Syntactic lifting of `PV1GIKInstance k ctx` to `PV1GIKInstance (k + 1) ctx` by ignoring the
final round `k`. -/
def PV1GIKInstance.liftSucc {k ctx : Nat} (I : PV1GIKInstance k ctx) :
    PV1GIKInstance (k + 1) ctx where
  aBound := I.aBound
  bBound := I.bBound
  payoffPred :=
    let projK := packMovesTerm (fun j : Fin k => unpackMovesTerm (k := k + 1) (.var 0) j.castSucc)
    I.payoffPred.subst (Fin.cases projK (fun q => .var q.succ))
  rootWhiteRaw r :=
    if h : r.val < k then
      let projK := packMovesTerm (fun j : Fin k => unpackMovesTerm (k := k + 1) (.var 0) j.castSucc)
      (I.rootWhiteRaw ⟨r.val, h⟩).subst (Fin.cases projK (fun q => .var q.succ))
    else zeroTerm
  stepRedRaw r :=
    if h : r.val < k then
      let projK := packMovesTerm (fun j : Fin k => unpackMovesTerm (k := k + 1) (.var 0) j.castSucc)
      (I.stepRedRaw ⟨r.val, h⟩).subst (Fin.cases projK (fun q => .var q.succ))
    else zeroTerm
  termBlackRaw r :=
    if h : r.val < k then
      let projK := packMovesTerm (fun j : Fin k => unpackMovesTerm (k := k + 1) (.var 0) j.castSucc)
      (I.termBlackRaw ⟨r.val, h⟩).subst (Fin.cases projK (fun q => .var q.succ))
    else zeroTerm

private theorem toAbstract_liftSucc_eq {k ctx : Nat} (I : PV1GIKInstance k ctx)
    (ρ : Fin ctx → Nat) :
    I.liftSucc.toAbstract ρ = (I.toAbstract ρ).liftSucc := by
  have hproj1 : ∀ (u : Fin (k + 1) → Nat),
      evalTermPure (consEnv (packMoves u) ρ)
        (packMovesTerm (fun j : Fin k => unpackMovesTerm (k := k + 1) (.var 0) j.castSucc)) =
        packMoves (fun j : Fin k => u j.castSucc) := by
    intro u
    rw [evalTermPure_packMovesTerm]
    congr 1; funext j
    simp [unpackMoves_packMoves]
  have hproj2 : ∀ (i : Nat) (u : Fin (k + 1) → Nat),
      evalTermPure (consEnv (packMoves u) (consEnv i ρ))
        (packMovesTerm (fun j : Fin k => unpackMovesTerm (k := k + 1) (.var 0) j.castSucc)) =
        packMoves (fun j : Fin k => u j.castSucc) := by
    intro i u
    rw [evalTermPure_packMovesTerm]
    congr 1; funext j
    simp [unpackMoves_packMoves]
  dsimp only [PV1GIKInstance.toAbstract, GIKInstance.liftSucc, PV1GIKInstance.liftSucc,
    PV1GIKInstance.rootWhite, PV1GIKInstance.stepRed, PV1GIKInstance.termBlack]
  congr 1
  · funext i u
    congr 2
    rw [evalTermPure_subst]
    congr 1; funext q; cases q using Fin.cases with
    | zero => exact hproj2 i u
    | succ s => rfl
  · funext r u
    split_ifs with h
    · simp only [evalTermPure_minTerm, evalTermPure_weaken, evalTermPure_subst]
      congr 2; funext q; cases q using Fin.cases with
      | zero => exact hproj1 u
      | succ s => rfl
    · simp [evalTermPure_minTerm]
  · funext i r u
    split_ifs with h
    · simp only [evalTermPure_minTerm, evalTermPure_weaken, evalTermPure_subst]
      congr 2; funext q; cases q using Fin.cases with
      | zero => exact hproj2 i u
      | succ s => rfl
    · simp [evalTermPure_minTerm]
  · funext r u
    split_ifs with h
    · simp only [evalTermPure_minTerm, evalTermPure_weaken, evalTermPure_subst]
      congr 2; funext q; cases q using Fin.cases with
      | zero => exact hproj1 u
      | succ s => rfl
    · simp [evalTermPure_minTerm]

private theorem liftSucc_rootPlay_cast {k : Nat} (A : GIKInstance k) (m : Fin (k + 1) → Nat) :
    (fun j : Fin k => (A.liftSucc.rootPlay m) j.castSucc) =
      A.rootPlay (fun j => m j.castSucc) := by
  apply Eq.symm
  apply causalPlay_unique
  intro r
  have hp := playStrategies_at A.liftSucc.rootWhite (fun q _ => m q) r.castSucc
  change (A.liftSucc.rootPlay m) r.castSucc =
    (if r.castSucc.val % 2 = 0 then
      A.liftSucc.rootWhite r.castSucc (prefixMask r.castSucc.val (A.liftSucc.rootPlay m))
     else m r.castSucc) at hp
  rw [hp]
  have hm : (fun j : Fin k =>
      prefixMask r.castSucc.val (A.liftSucc.rootPlay m) j.castSucc) =
      prefixMask r.val (fun j : Fin k => (A.liftSucc.rootPlay m) j.castSucc) := by
    funext j; dsimp only [prefixMask, Fin.val_castSucc]
  dsimp only [Fin.val_castSucc]
  by_cases hev : r.val % 2 = 0
  · simp only [hev, ↓reduceIte]
    change (if h : r.castSucc.val < k then
      A.rootWhite ⟨r.castSucc.val, h⟩
        (fun j => prefixMask r.val (A.liftSucc.rootPlay m) j.castSucc) else 0) = _
    simp only [Fin.val_castSucc, r.isLt, ↓reduceDIte]
    congr 1
  · simp only [hev, ↓reduceIte]

private theorem liftSucc_termPlay_cast {k : Nat} (A : GIKInstance k) (m : Fin (k + 1) → Nat) :
    (fun j : Fin k => (A.liftSucc.termPlay m) j.castSucc) =
      A.termPlay (fun j => m j.castSucc) := by
  apply Eq.symm
  apply causalPlay_unique
  intro r
  have hp := playStrategies_at (fun q _ => m q) A.liftSucc.termBlack r.castSucc
  change (A.liftSucc.termPlay m) r.castSucc =
    (if r.castSucc.val % 2 = 0 then m r.castSucc
     else A.liftSucc.termBlack r.castSucc (prefixMask r.castSucc.val (A.liftSucc.termPlay m))) at hp
  rw [hp]
  have hm : (fun j : Fin k =>
      prefixMask r.castSucc.val (A.liftSucc.termPlay m) j.castSucc) =
      prefixMask r.val (fun j : Fin k => (A.liftSucc.termPlay m) j.castSucc) := by
    funext j; dsimp only [prefixMask, Fin.val_castSucc]
  dsimp only [Fin.val_castSucc]
  by_cases hev : r.val % 2 = 0
  · simp only [hev, ↓reduceIte]
  · simp only [hev, ↓reduceIte]
    change (if h : r.castSucc.val < k then
      A.termBlack ⟨r.castSucc.val, h⟩
        (fun j => prefixMask r.val (A.liftSucc.termPlay m) j.castSucc) else 0) = _
    simp only [Fin.val_castSucc, r.isLt, ↓reduceDIte]
    congr 1

private def projectMovesSuccTerm {k ctx : Nat} (t : PV1Term false ctx) : PV1Term false ctx :=
  packMovesTerm (fun j : Fin k => unpackMovesTerm (k := k + 1) t j.castSucc)

/-- **Syntactic Hierarchy Monotonicity (`giK_reduces_to_succ`, `GI_k ≤_m GI_{k+1}`):**
Every `k`-turn `PV1GIKInstance` many-one reduces (`ManyOneReduces`) to `(I.liftSucc)`. -/
def giK_reduces_to_succ {k ctx : Nat} (I : PV1GIKInstance k ctx) :
    ManyOneReduces I.toSearchProblem I.liftSucc.toSearchProblem where
  instMap i := .proj i
  witMap :=
    let tag := fstTerm (.var 0)
    let pay := sndTerm (.var 0)
    let outPay :=
      iteTerm (eqBTerm tag oneTerm)
        (pairTerm (fstTerm pay) (projectMovesSuccTerm (k := k) (sndTerm pay)))
        (projectMovesSuccTerm (k := k) pay)
    (pairTerm tag outPay).toFunc
  sound ρ z hz := by
    have hz' := (I.liftSucc.toSearchProblem_isSolution_iff ρ z).mp hz
    rw [I.toSearchProblem_isSolution_iff, evalPV1Pure_toFunc]
    have hA := toAbstract_liftSucc_eq I ρ
    dsimp only [PV1GIKInstance.IsSolution] at hz'
    rw [hA] at hz'
    have hprojEval : ∀ {c : Nat} (ρ' : Fin c → Nat) (t : PV1Term false c),
        evalTermPure ρ' (projectMovesSuccTerm (k := k) t) =
          packMoves (fun j : Fin k => unpackMoves (k := k + 1) (evalTermPure ρ' t) j.castSucc) := by
      intro c ρ' t
      rw [projectMovesSuccTerm, evalTermPure_packMovesTerm]
      congr 1; funext j; exact evalTermPure_unpackMovesTerm ρ' t j.castSucc
    rcases hz'.2 with ⟨ht0, hmb, hpay⟩ | ⟨ht1, hi, hmb, htop, hbot⟩ | ⟨ht2, hmb, hpay⟩
    · let m' : Fin k → Nat := fun j => unpackMoves (k := k + 1) (sndNat z) j.castSucc
      have hm' : PlayBounded (I.toAbstract ρ).b m' := fun j => hmb j.castSucc
      let hsol : GIKSolution (I.toAbstract ρ) := .rootFail m' hm' (by
        change (I.toAbstract ρ).payoff 0
          (fun r => ((I.toAbstract ρ).liftSucc.rootPlay (unpackMoves (sndNat z))) r.castSucc) =
          false at hpay
        rwa [liftSucc_rootPlay_cast] at hpay)
      have hsp := I.encodeSolution_spec ρ hsol
      have heq : evalTermPure (consEnv z ρ)
          (pairTerm (fstTerm (.var 0))
            (iteTerm (eqBTerm (fstTerm (.var 0)) oneTerm)
              (pairTerm (fstTerm (sndTerm (.var 0)))
                (projectMovesSuccTerm (k := k) (sndTerm (sndTerm (.var 0)))))
              (projectMovesSuccTerm (k := k) (sndTerm (.var 0))))) =
          I.encodeSolution ρ hsol := by
        simp [ht0, hprojEval, PV1GIKInstance.encodeSolution, hsol, m']
      rw [heq]; exact hsp
    · let i := fstNat (sndNat z)
      let m11 := unpackMoves (k := k + 1) (sndNat (sndNat z))
      let m' : Fin k → Nat := fun j => m11 j.castSucc
      have hm' : PlayBounded (I.toAbstract ρ).b m' := fun j => hmb j.castSucc
      have htop' : (I.toAbstract ρ).payoff i ((I.toAbstract ρ).topPlay i m') = true := by
        change (I.toAbstract ρ).payoff i
          (fun r => ((I.toAbstract ρ).liftSucc.topPlay i m11) r.castSucc) = true at htop
        have htc : (fun r : Fin k => ((I.toAbstract ρ).liftSucc.topPlay i m11) r.castSucc) =
            (I.toAbstract ρ).topPlay i m' := by
          funext r; dsimp only [GIKInstance.topPlay, GIKInstance.liftSucc, Fin.val_castSucc]
          by_cases hev : r.val % 2 = 0
          · simp only [hev, ↓reduceIte]; rfl
          · simp only [hev, ↓reduceIte, r.isLt, ↓reduceDIte]; congr 1
        rwa [htc] at htop
      have hbot' : (I.toAbstract ρ).payoff (i + 1) ((I.toAbstract ρ).botPlay i m') = false := by
        change (I.toAbstract ρ).payoff (i + 1)
          (fun r => ((I.toAbstract ρ).liftSucc.botPlay i m11) r.castSucc) = false at hbot
        have hbc : (fun r : Fin k => ((I.toAbstract ρ).liftSucc.botPlay i m11) r.castSucc) =
            (I.toAbstract ρ).botPlay i m' := by
          funext r; dsimp only [GIKInstance.botPlay, GIKInstance.liftSucc, Fin.val_castSucc]
          by_cases hev : r.val % 2 = 0
          · simp only [hev, ↓reduceIte, r.isLt, ↓reduceDIte]; congr 1
          · simp only [hev, ↓reduceIte]; rfl
        rwa [hbc] at hbot
      let hsol : GIKSolution (I.toAbstract ρ) := .stepFail i m' hi hm' htop' hbot'
      have hsp := I.encodeSolution_spec ρ hsol
      have heq : evalTermPure (consEnv z ρ)
          (pairTerm (fstTerm (.var 0))
            (iteTerm (eqBTerm (fstTerm (.var 0)) oneTerm)
              (pairTerm (fstTerm (sndTerm (.var 0)))
                (projectMovesSuccTerm (k := k) (sndTerm (sndTerm (.var 0)))))
              (projectMovesSuccTerm (k := k) (sndTerm (.var 0))))) =
          I.encodeSolution ρ hsol := by
        simp [ht1, hprojEval, PV1GIKInstance.encodeSolution, hsol, i, m', m11]
      rw [heq]; exact hsp
    · let m' : Fin k → Nat := fun j => unpackMoves (k := k + 1) (sndNat z) j.castSucc
      have hm' : PlayBounded (I.toAbstract ρ).b m' := fun j => hmb j.castSucc
      let hsol : GIKSolution (I.toAbstract ρ) := .termFail m' hm' (by
        change (I.toAbstract ρ).payoff (I.toAbstract ρ).a
          (fun r => ((I.toAbstract ρ).liftSucc.termPlay (unpackMoves (sndNat z))) r.castSucc) =
          true at hpay
        rwa [liftSucc_termPlay_cast] at hpay)
      have hsp := I.encodeSolution_spec ρ hsol
      have heq : evalTermPure (consEnv z ρ)
          (pairTerm (fstTerm (.var 0))
            (iteTerm (eqBTerm (fstTerm (.var 0)) oneTerm)
              (pairTerm (fstTerm (sndTerm (.var 0)))
                (projectMovesSuccTerm (k := k) (sndTerm (sndTerm (.var 0)))))
              (projectMovesSuccTerm (k := k) (sndTerm (.var 0))))) =
          I.encodeSolution ρ hsol := by
        simp [ht2, hprojEval, PV1GIKInstance.encodeSolution, hsol, m']
      rw [heq]; exact hsp

/-- Compile any 1-turn `PV1GIKInstance 1 ctx` into an equivalent `PV1PLSInstance ctx` over state
pairs `s = pairNat i u` with cost `a - i` on winning nodes `(i, u)` (`W(i, u) = true`). -/
def gi1ToPLS {ctx : Nat} (I : PV1GIKInstance 1 ctx) : PV1PLSInstance ctx where
  bound := pairBoundTerm I.aBound I.bBound
  initRaw :=
    let u0 := substCtx1 (fun j => .var j) (pairTerm zeroTerm zeroTerm) (I.rootWhite 0)
    pairTerm zeroTerm u0
  cost :=
    let pMap : Fin ctx → PV1Term false (ctx + 1) := fun j => .var j.succ
    let aT := I.aBound.rename Fin.succ
    let bT := I.bBound.rename Fin.succ
    let iT := fstTerm (.var 0)
    let uT := sndTerm (.var 0)
    let u0 := substCtx1 pMap (pairTerm zeroTerm zeroTerm) (I.rootWhite 0)
    let rootOk := eqBTerm (substCtx2 pMap zeroTerm (pairTerm u0 zeroTerm) I.payoffPred) oneTerm
    let curOk := andBTerm (leBTerm iT aT)
      (andBTerm (leBTerm uT bT)
        (eqBTerm (substCtx2 pMap iT (pairTerm uT zeroTerm) I.payoffPred) oneTerm))
    iteTerm rootOk (iteTerm curOk (subTerm aT iT) (succTerm aT)) zeroTerm
  nextRaw :=
    let pMap : Fin ctx → PV1Term false (ctx + 1) := fun j => .var j.succ
    let aT := I.aBound.rename Fin.succ
    let bT := I.bBound.rename Fin.succ
    let iT := fstTerm (.var 0)
    let uT := sndTerm (.var 0)
    let u0 := substCtx1 pMap (pairTerm zeroTerm zeroTerm) (I.rootWhite 0)
    let rootOk := eqBTerm (substCtx2 pMap zeroTerm (pairTerm u0 zeroTerm) I.payoffPred) oneTerm
    let curOk := andBTerm (leBTerm iT aT)
      (andBTerm (leBTerm uT bT)
        (eqBTerm (substCtx2 pMap iT (pairTerm uT zeroTerm) I.payoffPred) oneTerm))
    let uNext := substCtx2 pMap iT (pairTerm uT zeroTerm) (I.stepRed 0)
    let stepOk := andBTerm (ltBTerm iT aT)
      (eqBTerm (substCtx2 pMap (succTerm iT) (pairTerm uNext zeroTerm) I.payoffPred) oneTerm)
    iteTerm rootOk
      (iteTerm curOk
        (iteTerm stepOk (pairTerm (succTerm iT) uNext) (.var 0))
        (pairTerm zeroTerm u0))
      (.var 0)
  proj := .var 0

/-- **Direction 1 of `GI_1 ≡_m PLS` (`gi1_reduces_to_pls`, `GI_1 ≤_m PLS`):**
Every 1-turn `PV1GIKInstance 1 ctx` many-one reduces (`ManyOneReduces`) to `gi1ToPLS I`. -/
def gi1_reduces_to_pls {ctx : Nat} (I : PV1GIKInstance 1 ctx) :
    ManyOneReduces I.toSearchProblem (plsToSearchProblem (gi1ToPLS I)) where
  instMap i := .proj i
  witMap :=
    let pMap : Fin ctx → PV1Term false (ctx + 1) := fun j => .var j.succ
    let aT := I.aBound.rename Fin.succ
    let iT := fstTerm (.var 0)
    let uT := sndTerm (.var 0)
    let u0 := substCtx1 pMap (pairTerm zeroTerm zeroTerm) (I.rootWhite 0)
    let rootOk := eqBTerm (substCtx2 pMap zeroTerm (pairTerm u0 zeroTerm) I.payoffPred) oneTerm
    (iteTerm rootOk
      (iteTerm (ltBTerm iT aT)
        (pairTerm oneTerm (pairTerm iT (pairTerm uT zeroTerm)))
        (pairTerm twoTerm (pairTerm uT zeroTerm)))
      (pairTerm zeroTerm (pairTerm zeroTerm zeroTerm))).toFunc
  sound ρ s hs := by
    have hs' := (plsToSearchProblem_isSolution_iff (gi1ToPLS I) ρ s).mp hs
    rw [I.toSearchProblem_isSolution_iff, evalPV1Pure_toFunc]
    let A := I.toAbstract ρ
    have hpack1 : ∀ x : Nat, packMoves (fun _ : Fin 1 => x) = pairNat x 0 := fun _ => rfl
    have hrootPlay1 : ∀ m : Fin 1 → Nat, A.rootPlay m = (fun _ => A.rootWhite 0 (fun _ => 0)) := by
      intro m; funext r; have hr0 : r = 0 := Fin.ext (by omega); subst hr0
      rw [GIKInstance.rootPlay, playStrategies_at]
      simp only [Fin.val_zero, Nat.zero_mod, ↓reduceIte]
      congr 1
    have htermPlay1 : ∀ m : Fin 1 → Nat, A.termPlay m = m := by
      intro m; funext r; have hr0 : r = 0 := Fin.ext (by omega); subst hr0
      rw [GIKInstance.termPlay, playStrategies_at]; simp
    have htopPlay1 : ∀ i : Nat, ∀ m : Fin 1 → Nat, A.topPlay i m = m := by
      intro i m; funext r; have hr0 : r = 0 := Fin.ext (by omega); subst hr0
      dsimp only [GIKInstance.topPlay, Fin.val_zero]; simp
    have hbotPlay1 : ∀ i : Nat, ∀ m : Fin 1 → Nat,
        A.botPlay i m = (fun _ => A.stepRed i 0 (fun _ => m 0)) := by
      intro i m; funext r; have hr0 : r = 0 := Fin.ext (by omega); subst hr0
      dsimp only [GIKInstance.botPlay, Fin.val_zero]; simp
      congr 1; funext j; have hj0 : j = 0 := Fin.ext (by omega); subst hj0
      dsimp only [prefixMask, Fin.val_zero]; simp
    let u0Val := A.rootWhite 0 (fun _ => 0)
    have hu0Val_eq : ∀ {c : Nat} (ρ' : Fin c → Nat) (pm : Fin ctx → PV1Term false c),
        (fun j => evalTermPure ρ' (pm j)) = ρ →
        evalTermPure ρ' (substCtx1 pm (pairTerm zeroTerm zeroTerm) (I.rootWhite 0)) = u0Val := by
      intro c ρ' pm hpm
      rw [eval_substCtx1, hpm, evalTermPure_pairTerm, evalTermPure_zeroTerm]
      rfl
    have hrootOk_eval : ∀ {c : Nat} (ρ' : Fin c → Nat) (pm : Fin ctx → PV1Term false c),
        (fun j => evalTermPure ρ' (pm j)) = ρ →
        evalTermPure ρ' (eqBTerm
          (substCtx2 pm zeroTerm
            (pairTerm (substCtx1 pm (pairTerm zeroTerm zeroTerm) (I.rootWhite 0)) zeroTerm)
            I.payoffPred)
          oneTerm) =
          if A.payoff 0 (fun _ => u0Val) = true then 1 else 0 := by
      intro c ρ' pm hpm
      rw [evalTermPure_eqBTerm, eval_substCtx2, hpm, evalTermPure_pairTerm,
        hu0Val_eq ρ' pm hpm, evalTermPure_zeroTerm, evalTermPure_oneTerm]
      have hpay0 : A.payoff 0 (fun _ => u0Val) =
          decide (evalTermPure (consEnv (pairNat u0Val 0) (consEnv 0 ρ)) I.payoffPred = 1) := rfl
      rw [hpay0]
      by_cases hp : evalTermPure (consEnv (pairNat u0Val 0) (consEnv 0 ρ)) I.payoffPred = 1
      · simp [hp]
      · simp [hp]
    by_cases hroot : A.payoff 0 (fun _ => u0Val) = true
    · have hopt := hs'.2
      let iV := fstNat s
      let uV := sndNat s
      have hcost_at : ∀ z : Nat,
          evalTermPure (consEnv z ρ) (gi1ToPLS I).cost =
            if fstNat z ≤ A.a ∧ sndNat z ≤ A.b ∧ A.payoff (fstNat z) (fun _ => sndNat z) = true
            then A.a - fstNat z else A.a + 1 := by
        intro z
        dsimp only [gi1ToPLS]
        rw [evalTermPure_iteTerm, hrootOk_eval (consEnv z ρ) (fun j => .var j.succ) rfl]
        simp only [hroot, ↓reduceIte, Nat.one_ne_zero, evalTermPure_iteTerm]
        simp only [evalTermPure_andBTerm, evalTermPure_leBTerm, evalTermPure_eqBTerm,
          eval_substCtx2, evalTermPure_pairTerm, evalTermPure_fstTerm, evalTermPure_sndTerm,
          evalTermPure_var, consEnv_zero, evalTermPure_zeroTerm, evalTermPure_oneTerm,
          evalTermPure_weaken, evalTermPure_subTerm, gi_evalTermPure_succTerm]
        have hpayZ : A.payoff (fstNat z) (fun _ => sndNat z) =
            decide (evalTermPure (consEnv (pairNat (sndNat z) 0) (consEnv (fstNat z) ρ))
              I.payoffPred = 1) := rfl
        rw [hpayZ]
        have haEq : A.a = evalTermPure ρ I.aBound := rfl
        have hbEq : A.b = evalTermPure ρ I.bBound := rfl
        rw [haEq, hbEq]
        by_cases hc1 : fstNat z ≤ evalTermPure ρ I.aBound <;>
          by_cases hc2 : sndNat z ≤ evalTermPure ρ I.bBound <;>
          by_cases hp : evalTermPure (consEnv (pairNat (sndNat z) 0) (consEnv (fstNat z) ρ))
            I.payoffPred = 1 <;>
          simp [hc1, hc2, hp]
      have hcurValid : iV ≤ A.a ∧ uV ≤ A.b ∧ A.payoff iV (fun _ => uV) = true := by
        by_contra hbad
        have hcs : evalTermPure (consEnv s ρ) (gi1ToPLS I).cost = A.a + 1 := by
          rw [hcost_at s]; simp only [iV, uV, hbad, ↓reduceIte]
        have hnxRaw : evalTermPure (consEnv s ρ) (gi1ToPLS I).nextRaw = pairNat 0 u0Val := by
          dsimp only [gi1ToPLS]
          rw [evalTermPure_iteTerm, hrootOk_eval (consEnv s ρ) (fun j => .var j.succ) rfl]
          simp only [hroot, ↓reduceIte, Nat.one_ne_zero, evalTermPure_iteTerm]
          have hc0 : evalTermPure (consEnv s ρ)
              (andBTerm (leBTerm (fstTerm (.var 0)) (I.aBound.rename Fin.succ))
                (andBTerm (leBTerm (sndTerm (.var 0)) (I.bBound.rename Fin.succ))
                  (eqBTerm (substCtx2 (fun j => .var j.succ) (fstTerm (.var 0))
                    (pairTerm (sndTerm (.var 0)) zeroTerm) I.payoffPred) oneTerm))) = 0 := by
            have hpm : (fun j : Fin ctx => evalTermPure (consEnv s ρ) (.var j.succ)) = ρ := rfl
            rw [evalTermPure_andBTerm, evalTermPure_leBTerm, evalTermPure_andBTerm,
              evalTermPure_leBTerm, evalTermPure_eqBTerm, eval_substCtx2, hpm]
            simp only [evalTermPure_pairTerm, evalTermPure_fstTerm, evalTermPure_sndTerm,
              evalTermPure_var, consEnv_zero, evalTermPure_zeroTerm, evalTermPure_oneTerm,
              evalTermPure_weaken]
            have haEq : A.a = evalTermPure ρ I.aBound := rfl
            have hbEq : A.b = evalTermPure ρ I.bBound := rfl
            rw [← haEq, ← hbEq]
            by_cases hc1 : fstNat s ≤ A.a <;> by_cases hc2 : sndNat s ≤ A.b
            · have hc3 : ¬ (A.payoff iV (fun _ => uV) = true) := fun h => hbad ⟨hc1, hc2, h⟩
              have hp0 : evalTermPure (consEnv (pairNat (sndNat s) 0) (consEnv (fstNat s) ρ))
                  I.payoffPred ≠ 1 := of_decide_eq_false (Bool.eq_false_iff.mpr hc3)
              simp [hc1, hc2, hp0]
            all_goals simp [hc1, hc2]
          rw [hc0]; simp only [↓reduceIte, evalTermPure_pairTerm, evalTermPure_zeroTerm,
            hu0Val_eq (consEnv s ρ) (fun j => .var j.succ) rfl]
        have hu0Le : u0Val ≤ A.b := A.rootWhite_le 0 _
        have hpairLe : pairNat 0 u0Val ≤ evalTermPure ρ (gi1ToPLS I).bound :=
          pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ I.aBound I.bBound
            (Nat.zero_le _) hu0Le
        have hnx : evalTermPure (consEnv s ρ) (gi1ToPLS I).next = pairNat 0 u0Val := by
          simp only [PV1PLSInstance.next, evalTermPure_minTerm, hnxRaw, evalTermPure_weaken]
          exact Nat.min_eq_left hpairLe
        have hcn : evalTermPure (consEnv (pairNat 0 u0Val) ρ) (gi1ToPLS I).cost = A.a := by
          rw [hcost_at (pairNat 0 u0Val)]
          simp [fstNat_pairNat, sndNat_pairNat, hu0Le, hroot]
        rw [hcs, hnx, hcn] at hopt
        omega
      by_cases hlt : iV < A.a
      · have hnextFalse : A.payoff (iV + 1) (fun _ => A.stepRed iV 0 (fun _ => uV)) = false := by
          cases hnf : A.payoff (iV + 1) (fun _ => A.stepRed iV 0 (fun _ => uV)) with
          | false => rfl
          | true =>
              exfalso
              let uNx := A.stepRed iV 0 (fun _ => uV)
              have hnf' : A.payoff (iV + 1) (fun _ => uNx) = true := hnf
              have huNxLe : uNx ≤ A.b := A.stepRed_le iV 0 _
              have hnxRaw : evalTermPure (consEnv s ρ) (gi1ToPLS I).nextRaw =
                  pairNat (iV + 1) uNx := by
                dsimp only [gi1ToPLS]
                rw [evalTermPure_iteTerm, hrootOk_eval (consEnv s ρ) (fun j => .var j.succ) rfl]
                simp only [hroot, ↓reduceIte, Nat.one_ne_zero, evalTermPure_iteTerm]
                have hpm : (fun j : Fin ctx => evalTermPure (consEnv s ρ) (.var j.succ)) = ρ := rfl
                have hpCur : evalTermPure (consEnv (pairNat (sndNat s) 0) (consEnv (fstNat s) ρ))
                    I.payoffPred = 1 := of_decide_eq_true hcurValid.2.2
                have hpNx : evalTermPure (consEnv (pairNat uNx 0) (consEnv (fstNat s + 1) ρ))
                    I.payoffPred = 1 := of_decide_eq_true hnf'
                have huNxEq : evalTermPure (consEnv s ρ)
                    (substCtx2 (fun j => .var j.succ) (fstTerm (.var 0))
                      (pairTerm (sndTerm (.var 0)) zeroTerm) (I.stepRed 0)) = uNx := by
                  rw [eval_substCtx2, hpm]
                  simp only [evalTermPure_fstTerm, evalTermPure_sndTerm, evalTermPure_pairTerm,
                    evalTermPure_var, consEnv_zero, evalTermPure_zeroTerm]
                  rfl
                have hc1 : fstNat s ≤ evalTermPure ρ I.aBound := hcurValid.1
                have hc2 : sndNat s ≤ evalTermPure ρ I.bBound := hcurValid.2.1
                have hlt' : fstNat s < evalTermPure ρ I.aBound := hlt
                simp [evalTermPure_andBTerm, evalTermPure_leBTerm, evalTermPure_ltBTerm,
                  evalTermPure_eqBTerm, huNxEq, eval_substCtx2, hpm, evalTermPure_pairTerm,
                  evalTermPure_fstTerm, evalTermPure_sndTerm, evalTermPure_var, consEnv_zero,
                  evalTermPure_zeroTerm, evalTermPure_oneTerm, evalTermPure_weaken,
                  gi_evalTermPure_succTerm, hc1, hc2, hpCur, hlt', hpNx, iV]
              have hpairLe : pairNat (iV + 1) uNx ≤ evalTermPure ρ (gi1ToPLS I).bound :=
                pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ I.aBound I.bBound
                  (Nat.succ_le_of_lt hlt) huNxLe
              have hnx : evalTermPure (consEnv s ρ) (gi1ToPLS I).next = pairNat (iV + 1) uNx := by
                simp only [PV1PLSInstance.next, evalTermPure_minTerm, hnxRaw, evalTermPure_weaken]
                exact Nat.min_eq_left hpairLe
              have hcs : evalTermPure (consEnv s ρ) (gi1ToPLS I).cost = A.a - iV := by
                rw [hcost_at s]; simp only [iV, uV, hcurValid, and_self, ↓reduceIte]
              have hcn : evalTermPure (consEnv (pairNat (iV + 1) uNx) ρ) (gi1ToPLS I).cost =
                  A.a - (iV + 1) := by
                rw [hcost_at (pairNat (iV + 1) uNx)]
                simp [fstNat_pairNat, sndNat_pairNat, Nat.succ_le_of_lt hlt, huNxLe, hnf']
              rw [hcs, hnx, hcn] at hopt
              omega
        let m1 : Fin 1 → Nat := fun _ => uV
        let hsol : GIKSolution A := .stepFail iV m1 (Nat.succ_le_of_lt hlt)
          (fun _ => hcurValid.2.1)
          (by rw [htopPlay1]; exact hcurValid.2.2)
          (by rw [hbotPlay1]; exact hnextFalse)
        have hsp := I.encodeSolution_spec ρ hsol
        have heq : evalTermPure (consEnv s ρ)
            (iteTerm (eqBTerm (substCtx2 (fun j => .var j.succ) zeroTerm
                (pairTerm (substCtx1 (fun j => .var j.succ) (pairTerm zeroTerm zeroTerm)
                  (I.rootWhite 0)) zeroTerm)
                I.payoffPred) oneTerm)
              (iteTerm (ltBTerm (fstTerm (.var 0)) (I.aBound.rename Fin.succ))
                (pairTerm oneTerm (pairTerm (fstTerm (.var 0)) (pairTerm (sndTerm (.var 0)) zeroTerm)))
                (pairTerm twoTerm (pairTerm (sndTerm (.var 0)) zeroTerm)))
              (pairTerm zeroTerm (pairTerm zeroTerm zeroTerm))) = I.encodeSolution ρ hsol := by
          rw [evalTermPure_iteTerm, hrootOk_eval (consEnv s ρ) (fun j => .var j.succ) rfl]
          simp only [hroot, ↓reduceIte, Nat.one_ne_zero]
          have hlt' : fstNat s < evalTermPure ρ I.aBound := hlt
          simp [evalTermPure_iteTerm, evalTermPure_ltBTerm, evalTermPure_weaken, hlt',
            PV1GIKInstance.encodeSolution, hsol, iV, uV, m1, hpack1]
        rw [heq]; exact hsp
      · have hiEq : iV = A.a := by omega
        let m1 : Fin 1 → Nat := fun _ => uV
        let hsol : GIKSolution A := .termFail m1 (fun _ => hcurValid.2.1)
          (by rw [htermPlay1, ← hiEq]; exact hcurValid.2.2)
        have hsp := I.encodeSolution_spec ρ hsol
        have heq : evalTermPure (consEnv s ρ)
            (iteTerm (eqBTerm (substCtx2 (fun j => .var j.succ) zeroTerm
                (pairTerm (substCtx1 (fun j => .var j.succ) (pairTerm zeroTerm zeroTerm)
                  (I.rootWhite 0)) zeroTerm)
                I.payoffPred) oneTerm)
              (iteTerm (ltBTerm (fstTerm (.var 0)) (I.aBound.rename Fin.succ))
                (pairTerm oneTerm (pairTerm (fstTerm (.var 0)) (pairTerm (sndTerm (.var 0)) zeroTerm)))
                (pairTerm twoTerm (pairTerm (sndTerm (.var 0)) zeroTerm)))
              (pairTerm zeroTerm (pairTerm zeroTerm zeroTerm))) = I.encodeSolution ρ hsol := by
          rw [evalTermPure_iteTerm, hrootOk_eval (consEnv s ρ) (fun j => .var j.succ) rfl]
          simp only [hroot, ↓reduceIte, Nat.one_ne_zero]
          have hlt' : ¬ (fstNat s < evalTermPure ρ I.aBound) := hlt
          simp [evalTermPure_iteTerm, evalTermPure_ltBTerm, evalTermPure_weaken, hlt',
            PV1GIKInstance.encodeSolution, hsol, iV, uV, m1, hpack1]
        rw [heq]; exact hsp
    · have hrf : A.payoff 0 (fun _ => u0Val) = false := Bool.eq_false_iff.mpr hroot
      let m0 : Fin 1 → Nat := fun _ => 0
      let hsol : GIKSolution A := .rootFail m0 (fun _ => Nat.zero_le _)
        (by rw [hrootPlay1]; exact hrf)
      have hsp := I.encodeSolution_spec ρ hsol
      have heq : evalTermPure (consEnv s ρ)
          (iteTerm (eqBTerm (substCtx2 (fun j => .var j.succ) zeroTerm
              (pairTerm (substCtx1 (fun j => .var j.succ) (pairTerm zeroTerm zeroTerm)
                (I.rootWhite 0)) zeroTerm)
              I.payoffPred) oneTerm)
            (iteTerm (ltBTerm (fstTerm (.var 0)) (I.aBound.rename Fin.succ))
              (pairTerm oneTerm (pairTerm (fstTerm (.var 0)) (pairTerm (sndTerm (.var 0)) zeroTerm)))
              (pairTerm twoTerm (pairTerm (sndTerm (.var 0)) zeroTerm)))
            (pairTerm zeroTerm (pairTerm zeroTerm zeroTerm))) = I.encodeSolution ρ hsol := by
        rw [evalTermPure_iteTerm, hrootOk_eval (consEnv s ρ) (fun j => .var j.succ) rfl]
        simp [hroot, PV1GIKInstance.encodeSolution, hsol, m0, hpack1]
      rw [heq]; exact hsp

/-- Compile any `PV1PLSInstance ctx` into an equivalent 1-turn `PV1GIKInstance 1 ctx` with
`a = costBound + 1`, `b = bound`, and `W(i, u) :≡ (u ≤ B) ∧ (cost(u) + i ≤ C + 1) ∧ ¬IsLocalOpt(u)`. -/
def plsToGI1 {ctx : Nat} (P : PV1PLSInstance ctx) : PV1GIKInstance 1 ctx where
  aBound := succTerm P.costBound
  bBound := P.bound
  payoffPred :=
    let pMap : Fin ctx → PV1Term false (ctx + 2) := fun j => .var j.succ.succ
    let bT := (P.bound.rename Fin.succ).rename Fin.succ
    let cBdT := (P.costBound.rename Fin.succ).rename Fin.succ
    let uT := fstTerm (.var 0)
    let iT : PV1Term false (ctx + 2) := .var 1
    let subU : Fin (ctx + 1) → PV1Term false (ctx + 2) := Fin.cases uT pMap
    let costU := P.cost.subst subU
    let nextCostU := P.nextCost.subst subU
    andBTerm (leBTerm uT bT)
      (andBTerm (leBTerm (addTerm costU iT) (succTerm cBdT))
        (ltBTerm nextCostU costU))
  rootWhiteRaw _ := P.init.rename Fin.succ
  stepRedRaw _ :=
    let pMap : Fin ctx → PV1Term false (ctx + 2) := fun j => .var j.succ.succ
    let uT := fstTerm (.var 0)
    P.next.subst (Fin.cases uT pMap)
  termBlackRaw _ := zeroTerm

/-- **Direction 2 of `GI_1 ≡_m PLS` (`pls_reduces_to_gi1`, `PLS ≤_m GI_1`):**
Every `PV1PLSInstance` many-one reduces (`ManyOneReduces`) to `plsToGI1 P`. -/
def pls_reduces_to_gi1 {ctx : Nat} (P : PV1PLSInstance ctx) :
    ManyOneReduces (plsToSearchProblem P) (plsToGI1 P).toSearchProblem where
  instMap i := .proj i
  witMap :=
    let pMap : Fin ctx → PV1Term false (ctx + 1) := fun j => .var j.succ
    let tag := fstTerm (.var 0)
    let pay := sndTerm (.var 0)
    let uStep := fstTerm (sndTerm pay)
    (iteTerm (eqBTerm tag zeroTerm)
      (P.init.rename Fin.succ)
      (P.next.subst (Fin.cases uStep pMap))).toFunc
  sound ρ z hz := by
    have hz' := ((plsToGI1 P).toSearchProblem_isSolution_iff ρ z).mp hz
    rw [plsToSearchProblem_isSolution_iff, evalPV1Pure_toFunc]
    let B := evalTermPure ρ P.bound
    let C := evalTermPure ρ P.costBound
    have hpayEval : ∀ (i u : Nat),
        ((plsToGI1 P).toAbstract ρ).payoff i (fun _ => u) = true ↔
          u ≤ B ∧ evalTermPure (consEnv u ρ) P.cost + i ≤ C + 1 ∧
          evalTermPure (consEnv (evalTermPure (consEnv u ρ) P.next) ρ) P.cost <
            evalTermPure (consEnv u ρ) P.cost := by
      intro i u
      dsimp only [PV1GIKInstance.toAbstract, plsToGI1]
      have hp1 : packMoves (fun _ : Fin 1 => u) = pairNat u 0 := rfl
      rw [hp1]
      have hsub : (fun j : Fin (ctx + 1) =>
          evalTermPure (consEnv (pairNat u 0) (consEnv i ρ))
            (Fin.cases (fstTerm (.var 0)) (fun q => .var q.succ.succ) j)) = consEnv u ρ := by
        funext j; cases j using Fin.cases <;> simp
      simp only [decide_eq_true_eq, evalTermPure_andBTerm, evalTermPure_leBTerm,
        evalTermPure_ltBTerm, gi_evalTermPure_addTerm, gi_evalTermPure_succTerm,
        evalTermPure_subst, hsub, evalTermPure_fstTerm, evalTermPure_var,
        consEnv_zero, consEnv_succ, evalTermPure_weaken, P.eval_nextCost, fstNat_pairNat]
      by_cases h1 : u ≤ B <;>
        by_cases h2 : evalTermPure (consEnv u ρ) P.cost + i ≤ C + 1 <;>
        by_cases h3 : evalTermPure (consEnv (evalTermPure (consEnv u ρ) P.next) ρ) P.cost <
          evalTermPure (consEnv u ρ) P.cost <;>
        simp [B, C, h1, h2, h3]
    rcases hz'.2 with ⟨ht0, _, hrf⟩ | ⟨ht1, hi, hmb, htop, hbot⟩ | ⟨ht2, _, htf⟩
    · have hinitEq : ((plsToGI1 P).toAbstract ρ).rootPlay (unpackMoves (sndNat z)) =
          (fun _ => evalTermPure ρ P.init) := by
        funext r; have hr0 : r = 0 := Fin.ext (by omega); subst hr0
        rw [GIKInstance.rootPlay, playStrategies_at]
        simp only [Fin.val_zero, Nat.zero_mod, ↓reduceIte]
        dsimp only [PV1GIKInstance.toAbstract, PV1GIKInstance.rootWhite, plsToGI1]
        simp only [evalTermPure_minTerm, evalTermPure_weaken]
        exact Nat.min_eq_left (P.eval_init_le ρ)
      rw [hinitEq] at hrf
      have hnot := mt (hpayEval 0 (evalTermPure ρ P.init)).mpr (by rw [hrf]; decide)
      have hiLe : evalTermPure ρ P.init ≤ B := P.eval_init_le ρ
      have hcLe : evalTermPure (consEnv (evalTermPure ρ P.init) ρ) P.cost + 0 ≤ C + 1 := by
        have := P.eval_cost_le_costBound ρ hiLe; omega
      have hopt : evalTermPure (consEnv (evalTermPure ρ P.init) ρ) P.cost ≤
          evalTermPure (consEnv (evalTermPure (consEnv (evalTermPure ρ P.init) ρ) P.next) ρ) P.cost := by
        by_contra hlt; exact hnot ⟨hiLe, hcLe, by omega⟩
      have hout : evalTermPure (consEnv z ρ)
          (iteTerm (eqBTerm (fstTerm (.var 0)) zeroTerm) (P.init.rename Fin.succ)
            (P.next.subst (Fin.cases (fstTerm (sndTerm (sndTerm (.var 0))))
              (fun j => .var j.succ)))) = evalTermPure ρ P.init := by
        simp [ht0, evalTermPure_weaken]
      rw [hout]; exact ⟨hiLe, hopt⟩
    · let i := fstNat (sndNat z)
      let u := fstNat (sndNat (sndNat z))
      have htopEq : ((plsToGI1 P).toAbstract ρ).topPlay i (unpackMoves (sndNat (sndNat z))) =
          (fun _ => u) := by
        funext r; have hr0 : r = 0 := Fin.ext (by omega); subst hr0; rfl
      have hbotEq : ((plsToGI1 P).toAbstract ρ).botPlay i (unpackMoves (sndNat (sndNat z))) =
          (fun _ => evalTermPure (consEnv u ρ) P.next) := by
        funext r; have hr0 : r = 0 := Fin.ext (by omega); subst hr0
        dsimp only [GIKInstance.botPlay, Fin.val_zero, Nat.zero_mod, ↓reduceIte,
          PV1GIKInstance.toAbstract, PV1GIKInstance.stepRed, plsToGI1]
        simp only [evalTermPure_minTerm, evalTermPure_weaken, evalTermPure_subst]
        have hsub : (fun j : Fin (ctx + 1) =>
            evalTermPure
              (consEnv (packMoves (prefixMask 1 (unpackMoves (k := 1) (sndNat (sndNat z)))))
                (consEnv i ρ))
              (Fin.cases (fstTerm (.var 0)) (fun q => .var q.succ.succ) j)) = consEnv u ρ := by
          funext j; cases j using Fin.cases with
          | zero => simp [prefixMask, packMoves, unpackMoves, u]
          | succ q => rfl
        rw [hsub]
        exact Nat.min_eq_left (P.eval_next_le ρ u)
      rw [htopEq] at htop
      rw [hbotEq] at hbot
      obtain ⟨huB, hcI, hltU⟩ := (hpayEval i u).mp htop
      let u' := evalTermPure (consEnv u ρ) P.next
      have hu'B : u' ≤ B := P.eval_next_le ρ u
      have hc'I : evalTermPure (consEnv u' ρ) P.cost + (i + 1) ≤ C + 1 := by
        dsimp only [u']; omega
      have hnot := mt (hpayEval (i + 1) u').mpr (by rw [hbot]; decide)
      have hopt : evalTermPure (consEnv u' ρ) P.cost ≤
          evalTermPure (consEnv (evalTermPure (consEnv u' ρ) P.next) ρ) P.cost := by
        by_contra hlt; exact hnot ⟨hu'B, hc'I, by omega⟩
      have hout : evalTermPure (consEnv z ρ)
          (iteTerm (eqBTerm (fstTerm (.var 0)) zeroTerm) (P.init.rename Fin.succ)
            (P.next.subst (Fin.cases (fstTerm (sndTerm (sndTerm (.var 0))))
              (fun j => .var j.succ)))) = u' := by
        rw [evalTermPure_iteTerm, evalTermPure_eqBTerm]
        simp only [evalTermPure_fstTerm, evalTermPure_var, consEnv_zero, evalTermPure_zeroTerm,
          ht1, Nat.one_ne_zero, ↓reduceIte, evalTermPure_subst]
        congr 1; funext j; cases j using Fin.cases <;> simp [u]
      rw [hout]; exact ⟨hu'B, hopt⟩
    · exfalso
      let u := fstNat (sndNat z)
      have htermEq : ((plsToGI1 P).toAbstract ρ).termPlay (unpackMoves (sndNat z)) =
          (fun _ => u) := by
        funext r; have hr0 : r = 0 := Fin.ext (by omega); subst hr0
        rw [GIKInstance.termPlay, playStrategies_at]; rfl
      have haEq : ((plsToGI1 P).toAbstract ρ).a = C + 1 := by
        dsimp only [PV1GIKInstance.toAbstract, plsToGI1]
        exact BoundedArithmeticCollapseCore.evalTermPure_succTerm ρ P.costBound
      rw [htermEq, haEq] at htf
      obtain ⟨_, hcEnd, hltEnd⟩ := (hpayEval (C + 1) u).mp htf
      omega

/-- **Base Equivalence `GI_1 ≡_m PLS` (`gi1_manyOneEquiv_pls`):**
1-turn Game Induction and Polynomial Local Search are mutually polynomial-time many-one
reducible (`GI_1 ≤_m PLS` via `gi1_reduces_to_pls` and `PLS ≤_m GI_1` via `pls_reduces_to_gi1`). -/
def gi1_manyOneEquiv_pls {ctx : Nat} :
    (∀ I : PV1GIKInstance 1 ctx, ManyOneReduces I.toSearchProblem (plsToSearchProblem (gi1ToPLS I))) ×
    (∀ P : PV1PLSInstance ctx, ManyOneReduces (plsToSearchProblem P) (plsToGI1 P).toSearchProblem) :=
  (gi1_reduces_to_pls, pls_reduces_to_gi1)

/-- Compile any `PV1CPLSInstance ctx` into a 2-turn `PV1GIKInstance 2 ctx` with move bound
`max(bBound, cBound)` and payoff `(u₀ ≤ b) ∧ (u₁ > c ∨ ¬hasColor(i, u₀, u₁))`. -/
def cplsToGI2 {ctx : Nat} (C : PV1CPLSInstance ctx) : PV1GIKInstance 2 ctx where
  aBound := C.aBound
  bBound := maxTerm C.bBound C.cBound
  payoffPred :=
    let pMap : Fin ctx → PV1Term false (ctx + 2) := fun j => .var j.succ.succ
    let bT := (C.bBound.rename Fin.succ).rename Fin.succ
    let cT := (C.cBound.rename Fin.succ).rename Fin.succ
    let u0 := fstTerm (.var 0)
    let u1 := fstTerm (sndTerm (.var 0))
    let iT : PV1Term false (ctx + 2) := .var 1
    andBTerm (leBTerm u0 bT)
      (orBTerm (ltBTerm cT u1)
        (notBTerm (eqBTerm (C.colorPredAt pMap iT u0 u1) oneTerm)))
  rootWhiteRaw _ := zeroTerm
  stepRedRaw r :=
    if r.val = 0 then
      let pMap : Fin ctx → PV1Term false (ctx + 2) := fun j => .var j.succ.succ
      let bT := (C.bBound.rename Fin.succ).rename Fin.succ
      let u0 := minTerm (fstTerm (.var 0)) bT
      let iT : PV1Term false (ctx + 2) := .var 1
      C.stepAt pMap iT u0
    else
      fstTerm (sndTerm (.var 0))
  termBlackRaw _ :=
    let pMap : Fin ctx → PV1Term false (ctx + 1) := fun j => .var j.succ
    let bT := C.bBound.rename Fin.succ
    let u0 := minTerm (fstTerm (.var 0)) bT
    C.botColAt pMap u0

/-- **Syntactic Reduction `CPLS ≤_m GI_2` (`cpls_reduces_to_gi2`):**
Every Krajíček–Skelley–Thapen `PV1CPLSInstance` many-one reduces (`ManyOneReduces`) to the 2-turn
game-induction instance `cplsToGI2 C`. -/
def cpls_reduces_to_gi2 {ctx : Nat} (C : PV1CPLSInstance ctx) :
    ManyOneReduces C.toSearchProblem (cplsToGI2 C).toSearchProblem where
  instMap i := .proj i
  witMap :=
    let tag := fstTerm (.var 0)
    let pay := sndTerm (.var 0)
    let y0 := fstTerm (sndTerm pay)
    let i1 := fstTerm pay
    let m1 := sndTerm pay
    let x1 := fstTerm m1
    let y1 := fstTerm (sndTerm m1)
    let x2 := fstTerm pay
    (iteTerm (eqBTerm tag zeroTerm)
      (pairTerm zeroTerm y0)
      (iteTerm (eqBTerm tag oneTerm)
        (pairTerm oneTerm (pairTerm i1 (pairTerm x1 y1)))
        (pairTerm twoTerm x2))).toFunc
  sound ρ z hz := by
    have hz' := ((cplsToGI2 C).toSearchProblem_isSolution_iff ρ z).mp hz
    rw [C.toSearchProblem_isSolution_iff, evalPV1Pure_toFunc]
    let bV := evalTermPure ρ C.bBound
    let cV := evalTermPure ρ C.cBound
    have hpay2 : ∀ (i : Nat) (u : Fin 2 → Nat),
        ((cplsToGI2 C).toAbstract ρ).payoff i u = true ↔
          u 0 ≤ bV ∧ (cV < u 1 ∨ C.evalHasColor ρ i (u 0) (u 1) = false) := by
      intro i u
      dsimp only [PV1GIKInstance.toAbstract, cplsToGI2]
      have hu0 : fstNat (packMoves u) = u 0 := by simp [packMoves]
      have hu1 : fstNat (sndNat (packMoves u)) = u 1 := by simp [packMoves]
      simp only [decide_eq_true_eq, evalTermPure_andBTerm, evalTermPure_orBTerm,
        evalTermPure_notBTerm, evalTermPure_leBTerm, evalTermPure_ltBTerm, evalTermPure_eqBTerm,
        evalTermPure_fstTerm, evalTermPure_sndTerm, evalTermPure_var, consEnv_zero, consEnv_succ,
        evalTermPure_oneTerm, evalTermPure_weaken, C.eval_colorPredAt, hu0, hu1]
      by_cases h1 : u 0 ≤ bV <;> by_cases h2 : cV < u 1 <;>
        cases hc : C.evalHasColor ρ i (u 0) (u 1)
      · have hp0 : evalTermPure (consEnv (u 1) (consEnv (u 0) (consEnv i ρ))) C.colorPred ≠ 1 :=
          of_decide_eq_false hc
        simp [bV, cV, h1, h2, hc, hp0]
      · have hp1 : evalTermPure (consEnv (u 1) (consEnv (u 0) (consEnv i ρ))) C.colorPred = 1 :=
          of_decide_eq_true hc
        simp [bV, cV, h1, h2, hc, hp1]
      · have hp0 : evalTermPure (consEnv (u 1) (consEnv (u 0) (consEnv i ρ))) C.colorPred ≠ 1 :=
          of_decide_eq_false hc
        simp [bV, cV, h1, h2, hc, hp0]
      · have hp1 : evalTermPure (consEnv (u 1) (consEnv (u 0) (consEnv i ρ))) C.colorPred = 1 :=
          of_decide_eq_true hc
        simp [bV, cV, h1, h2, hc, hp1]
      all_goals simp [bV, cV, h1, h2]
    rcases hz'.2 with ⟨ht0, _, hrf⟩ | ⟨ht1, hi, hmb, htop, hbot⟩ | ⟨ht2, _, htf⟩
    · let y := fstNat (sndNat (sndNat z))
      have hrp0 : (((cplsToGI2 C).toAbstract ρ).rootPlay (unpackMoves (sndNat z))) 0 = 0 := by
        rw [GIKInstance.rootPlay, playStrategies_at]
        simp [PV1GIKInstance.toAbstract, PV1GIKInstance.rootWhite, cplsToGI2, evalTermPure_minTerm]
      have hrp1 : (((cplsToGI2 C).toAbstract ρ).rootPlay (unpackMoves (sndNat z))) 1 = y := by
        rw [GIKInstance.rootPlay, playStrategies_at]
        simp only [Fin.val_one, Nat.one_mod, Nat.one_ne_zero, ↓reduceIte]
        rfl
      have hnot := mt (hpay2 0 (((cplsToGI2 C).toAbstract ρ).rootPlay (unpackMoves (sndNat z)))).mpr
        (by rw [hrf]; decide)
      rw [hrp0, hrp1] at hnot
      have hyLe : y ≤ cV := by by_contra hgt; exact hnot ⟨Nat.zero_le bV, Or.inl (by omega)⟩
      have hcol : C.evalHasColor ρ 0 0 y = true := by
        cases hc : C.evalHasColor ρ 0 0 y with
        | true => rfl
        | false => exact False.elim (hnot ⟨Nat.zero_le bV, Or.inr hc⟩)
      let hsol : CPLSSolution (C.toAbstract ρ) := .rootColored y hyLe hcol
      have hsp := C.encodeSolution_spec ρ hsol
      have hout : evalTermPure (consEnv z ρ)
          (iteTerm (eqBTerm (fstTerm (.var 0)) zeroTerm)
            (pairTerm zeroTerm (fstTerm (sndTerm (sndTerm (.var 0)))))
            (iteTerm (eqBTerm (fstTerm (.var 0)) oneTerm)
              (pairTerm oneTerm (pairTerm (fstTerm (sndTerm (.var 0)))
                (pairTerm (fstTerm (sndTerm (sndTerm (.var 0))))
                  (fstTerm (sndTerm (sndTerm (sndTerm (.var 0))))))))
              (pairTerm twoTerm (fstTerm (sndTerm (.var 0)))))) =
          C.encodeSolution ρ hsol := by
        simp [ht0, PV1CPLSInstance.encodeSolution, hsol, y]
      rw [hout]; exact hsp
    · let i := fstNat (sndNat z)
      let m := sndNat (sndNat z)
      let x := fstNat m
      let y := fstNat (sndNat m)
      have htop0 : (((cplsToGI2 C).toAbstract ρ).topPlay i (unpackMoves m)) 0 = x := rfl
      have htop1 : (((cplsToGI2 C).toAbstract ρ).topPlay i (unpackMoves m)) 1 = y := by
        dsimp only [GIKInstance.topPlay]
        simp only [Fin.val_one, Nat.one_mod, Nat.one_ne_zero, ↓reduceIte]
        dsimp only [PV1GIKInstance.toAbstract, PV1GIKInstance.stepRed, cplsToGI2]
        simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte, evalTermPure_minTerm,
          evalTermPure_fstTerm, evalTermPure_sndTerm, evalTermPure_var, consEnv_zero,
          evalTermPure_weaken]
        have hm1 : fstNat (sndNat (packMoves (prefixMask (1 + 1) (unpackMoves (k := 2) m)))) = y := by
          simp only [packMoves, prefixMask, Fin.val_zero, Fin.val_succ, ↓reduceIte,
            fstNat_pairNat, sndNat_pairNat]
          rfl
        have hmx : evalTermPure ρ (maxTerm C.bBound C.cBound) = max bV cV := by
          simp [evalTermPure, evalTerm_maxTerm, bV, cV]
        rw [hm1, hmx]
        have hyMax : y ≤ max bV cV := by
          have hmb1 : unpackMoves (k := 2) m 1 ≤ evalTermPure ρ (maxTerm C.bBound C.cBound) := hmb 1
          have hu1 : unpackMoves (k := 2) m 1 = y := rfl
          rw [hu1, hmx] at hmb1
          exact hmb1
        exact Nat.min_eq_left hyMax
      obtain ⟨hxLe, htopCol⟩ := (hpay2 i _).mp htop
      rw [htop0] at hxLe
      rw [htop0, htop1] at htopCol
      have hbot0 : (((cplsToGI2 C).toAbstract ρ).botPlay i (unpackMoves m)) 0 =
          C.evalStep ρ i x := by
        dsimp only [GIKInstance.botPlay, Fin.val_zero, Nat.zero_mod, ↓reduceIte,
          PV1GIKInstance.toAbstract, PV1GIKInstance.stepRed, cplsToGI2]
        simp only [↓reduceIte, evalTermPure_minTerm, C.eval_stepAt, evalTermPure_fstTerm,
          evalTermPure_var, consEnv_zero, consEnv_succ, evalTermPure_weaken]
        have hm0 : fstNat (packMoves (prefixMask (0 + 1) (unpackMoves (k := 2) m))) = x := by
          simp only [packMoves, prefixMask, Fin.val_zero, ↓reduceIte, fstNat_pairNat]
          rfl
        have hxMin : x.min (evalTermPure ρ C.bBound) = x := Nat.min_eq_left hxLe
        rw [hm0, hxMin]
        have hmx : evalTermPure ρ (maxTerm C.bBound C.cBound) = max bV cV := by
          simp [evalTermPure, evalTerm_maxTerm, bV, cV]
        rw [hmx]
        exact Nat.min_eq_left (Nat.le_trans (C.evalStep_le ρ i x) (Nat.le_max_left bV cV))
      have hbot1 : (((cplsToGI2 C).toAbstract ρ).botPlay i (unpackMoves m)) 1 = y := rfl
      have hnot := mt (hpay2 (i + 1) _).mpr (by rw [hbot]; decide)
      rw [hbot0, hbot1] at hnot
      have hstepLe : C.evalStep ρ i x ≤ bV := C.evalStep_le ρ i x
      have hyLe : y ≤ cV := by by_contra hgt; exact hnot ⟨hstepLe, Or.inl (by omega)⟩
      have hnextCol : C.evalHasColor ρ (i + 1) (C.evalStep ρ i x) y = true := by
        cases hc : C.evalHasColor ρ (i + 1) (C.evalStep ρ i x) y with
        | true => rfl
        | false => exact False.elim (hnot ⟨hstepLe, Or.inr hc⟩)
      have hcurCol : C.evalHasColor ρ i x y = false := by
        rcases htopCol with hgt | hf
        · omega
        · exact hf
      let hsol : CPLSSolution (C.toAbstract ρ) := .colorDrop i x y hi hxLe hyLe hnextCol hcurCol
      have hsp := C.encodeSolution_spec ρ hsol
      have hout : evalTermPure (consEnv z ρ)
          (iteTerm (eqBTerm (fstTerm (.var 0)) zeroTerm)
            (pairTerm zeroTerm (fstTerm (sndTerm (sndTerm (.var 0)))))
            (iteTerm (eqBTerm (fstTerm (.var 0)) oneTerm)
              (pairTerm oneTerm (pairTerm (fstTerm (sndTerm (.var 0)))
                (pairTerm (fstTerm (sndTerm (sndTerm (.var 0))))
                  (fstTerm (sndTerm (sndTerm (sndTerm (.var 0))))))))
              (pairTerm twoTerm (fstTerm (sndTerm (.var 0)))))) =
          C.encodeSolution ρ hsol := by
        simp [ht1, PV1CPLSInstance.encodeSolution, hsol, i, m, x, y]
      rw [hout]; exact hsp
    · let x := fstNat (sndNat z)
      let tp := ((cplsToGI2 C).toAbstract ρ).termPlay (unpackMoves (sndNat z))
      have htp0 : tp 0 = x := by
        dsimp only [tp]
        rw [GIKInstance.termPlay, playStrategies_at]
        simp only [Fin.val_zero, Nat.zero_mod, ↓reduceIte]
        rfl
      obtain ⟨hxLe, htfCol⟩ := (hpay2 (evalTermPure ρ C.aBound) tp).mp htf
      rw [htp0] at hxLe htfCol
      have htb : ∀ u : Fin 2 → Nat,
          ((cplsToGI2 C).toAbstract ρ).termBlack 1 u =
            (C.evalBotCol ρ ((u 0).min (evalTermPure ρ C.bBound))).min
              (evalTermPure ρ (maxTerm C.bBound C.cBound)) := by
        intro u
        dsimp only [PV1GIKInstance.toAbstract, PV1GIKInstance.termBlack, cplsToGI2]
        have hpm : (fun j : Fin ctx => consEnv (packMoves u) ρ j.succ) = ρ := rfl
        have hu0 : fstNat (packMoves u) = u 0 := by simp [packMoves]
        simp only [evalTermPure_minTerm, C.eval_botColAt, evalTermPure_fstTerm, evalTermPure_var,
          consEnv_zero, evalTermPure_weaken, hpm, hu0]
      have htp1 : tp 1 = C.evalBotCol ρ x := by
        have hstep := playStrategies_at (fun q _ => unpackMoves (k := 2) (sndNat z) q)
          ((cplsToGI2 C).toAbstract ρ).termBlack 1
        change tp 1 = _ at hstep
        rw [hstep]
        simp only [Fin.val_one, Nat.one_mod, Nat.one_ne_zero, ↓reduceIte]
        rw [htb]
        have hp0 : prefixMask 1
            (playStrategies (fun q _ => unpackMoves (k := 2) (sndNat z) q)
              ((cplsToGI2 C).toAbstract ρ).termBlack) 0 = x := by
          dsimp only [prefixMask, Fin.val_zero]
          simp only [Nat.zero_lt_one, ↓reduceIte]
          exact htp0
        have hxMin : x.min (evalTermPure ρ C.bBound) = x := Nat.min_eq_left hxLe
        rw [hp0, hxMin]
        have hmx : evalTermPure ρ (maxTerm C.bBound C.cBound) = max bV cV := by
          simp [evalTermPure, evalTerm_maxTerm, bV, cV]
        rw [hmx]
        exact Nat.min_eq_left (Nat.le_trans (C.evalBotCol_le ρ x) (Nat.le_max_right bV cV))
      rw [htp1] at htfCol
      have hbotLe : C.evalBotCol ρ x ≤ cV := C.evalBotCol_le ρ x
      have hbotCol : C.evalHasColor ρ (evalTermPure ρ C.aBound) x (C.evalBotCol ρ x) = false := by
        rcases htfCol with hgt | hf
        · omega
        · exact hf
      let hsol : CPLSSolution (C.toAbstract ρ) := .bottomUncolored x hxLe hbotCol
      have hsp := C.encodeSolution_spec ρ hsol
      have hout : evalTermPure (consEnv z ρ)
          (iteTerm (eqBTerm (fstTerm (.var 0)) zeroTerm)
            (pairTerm zeroTerm (fstTerm (sndTerm (sndTerm (.var 0)))))
            (iteTerm (eqBTerm (fstTerm (.var 0)) oneTerm)
              (pairTerm oneTerm (pairTerm (fstTerm (sndTerm (.var 0)))
                (pairTerm (fstTerm (sndTerm (sndTerm (.var 0))))
                  (fstTerm (sndTerm (sndTerm (sndTerm (.var 0))))))))
              (pairTerm twoTerm (fstTerm (sndTerm (.var 0)))))) =
          C.encodeSolution ρ hsol := by
        simp [ht2, PV1CPLSInstance.encodeSolution, hsol, x]
      rw [hout]; exact hsp

/-! ## Section 4: Physical `BinaryMachine` Polynomial-Space (`InBM_PSPACE` / `FPSPACE`) Bounds -/

private theorem step_spaceBounded {p : BinaryMachine.Program} {S : Nat}
    {c c' : BinaryMachine.Config} (hs : SpaceBounded S c) (hst : BinaryMachine.step p c = some c') :
    SpaceBounded (S + 1) c' := by
  dsimp only [BinaryMachine.step] at hst
  cases hl : BinaryMachine.lookup p c.1 c.2.2.1 with
  | none => simp [hl] at hst
  | some ins =>
      rw [hl] at hst; dsimp only [Option.bind] at hst
      split_ifs at hst with hq
      dsimp only [BinaryMachine.action] at hst
      unfold SpaceBounded at hs ⊢
      split_ifs at hst with o1 o2 o3 o4 o5
      · injection hst with hc'; subst hc'
        dsimp only [BinaryMachine.left]
        rcases c with ⟨q, l, h, r⟩
        cases l <;> simp at hs ⊢ <;> omega
      · injection hst with hc'; subst hc'
        dsimp only [BinaryMachine.right]
        rcases c with ⟨q, l, h, r⟩
        cases r <;> simp at hs ⊢ <;> omega
      · injection hst with hc'; subst hc'; dsimp only [BinaryMachine.write]; omega
      · injection hst with hc'; subst hc'; dsimp only [BinaryMachine.write]; omega
      · injection hst with hc'; subst hc'; dsimp only [BinaryMachine.write]; omega
      · cases hst

private theorem executes_to_stepNSpace {p : BinaryMachine.Program} :
    ∀ {t : Nat} {c c' : BinaryMachine.Config} {S₀ : Nat},
      ClockedSearch.Executes (BinaryMachine.step p) c t c' →
      SpaceBounded S₀ c →
      ∀ S : Nat, S₀ + t ≤ S → stepNSpace p S t c = some c'
  | 0, c, _, S₀, .refl _, hs, S, hS => by
      have hs' : SpaceBounded S c := by unfold SpaceBounded at hs ⊢; omega
      simp [stepNSpace, hs']
  | t + 1, c, c', S₀, .next h1 hrest, hs, S, hS => by
      have hs0 : SpaceBounded S c := by unfold SpaceBounded at hs ⊢; omega
      have hs1 : SpaceBounded (S₀ + 1) _ := step_spaceBounded hs h1
      simp only [stepNSpace, hs0, ↓reduceIte, h1, Option.bind_some]
      exact executes_to_stepNSpace hrest hs1 S (by omega)

private theorem initial_spaceBounded (w : Word) :
    SpaceBounded (w.length + 1) (BinaryMachine.initial w) := by
  unfold SpaceBounded BinaryMachine.initial
  cases w <;> simp <;> omega

/-- Every `BMPolyTimeFn` execution halts within `stepNSpace` using polynomial physical tape space
`SpaceBounded ((C + 2) * (|w| + 1) ^ (D + 1))`. -/
theorem bmPolyTimeFn_runs_spaceBounded {f : Word → Word} (hf : BMPolyTimeFn f) :
    ∃ (p : BinaryMachine.Program) (cS dS : Nat),
      ∀ w : Word, ∃ t ≤ cS * (w.length + 1) ^ dS, ∃ final : BinaryMachine.Config,
        stepNSpace p (cS * (w.length + 1) ^ dS) t (BinaryMachine.initial w) = some final ∧
        haltWordOutput p final = some (f w) := by
  rcases hf with ⟨⟨p, C, D, hspec⟩⟩
  refine ⟨p, C + 2, D + 1, fun w => ?_⟩
  obtain ⟨t, ht, final, hex, hout⟩ :=
    (evalTransducer_spec p w (C * (w.length + 1) ^ D) (f w)).mp (hspec w)
  have hpow : (w.length + 1) ^ D ≤ (w.length + 1) ^ (D + 1) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ D)
  have hw1 : w.length + 1 ≤ (w.length + 1) ^ (D + 1) := by
    have h1 := Nat.pow_le_pow_right (Nat.succ_pos w.length) (Nat.succ_pos D)
    rwa [Nat.pow_one] at h1
  have hS : (w.length + 1) + t ≤ (C + 2) * (w.length + 1) ^ (D + 1) := by
    have ht' : t ≤ C * (w.length + 1) ^ (D + 1) :=
      Nat.le_trans ht (Nat.mul_le_mul_left C hpow)
    rw [Nat.add_mul]
    omega
  exact ⟨t, by omega, final,
    executes_to_stepNSpace hex (initial_spaceBounded w) _ hS, hout⟩

private theorem stepNSpace_mono_S {p : BinaryMachine.Program} {S₁ S₂ : Nat} (hS : S₁ ≤ S₂) :
    ∀ {t : Nat} {c c' : BinaryMachine.Config},
      stepNSpace p S₁ t c = some c' → stepNSpace p S₂ t c = some c'
  | 0, c, c', h => by
      by_cases hs1 : SpaceBounded S₁ c
      · simp only [stepNSpace, hs1, ↓reduceIte, Option.some.injEq] at h
        subst h
        have hs2 : SpaceBounded S₂ c := by unfold SpaceBounded at hs1 ⊢; omega
        simp [stepNSpace, hs2]
      · simp [stepNSpace, hs1] at h
  | t + 1, c, c', h => by
      by_cases hs1 : SpaceBounded S₁ c
      · simp only [stepNSpace, hs1, ↓reduceIte] at h
        have hs2 : SpaceBounded S₂ c := by unfold SpaceBounded at hs1 ⊢; omega
        simp only [stepNSpace, hs2, ↓reduceIte]
        cases hst : BinaryMachine.step p c with
        | none => simp [hst] at h
        | some cm =>
            simp only [hst, Option.bind_some] at h ⊢
            exact stepNSpace_mono_S hS h
      · simp [stepNSpace, hs1] at h

/-- Space-bounded physical `BinaryMachine` configuration-loop decision class (`InBM_PSPACE`):
a language `L : Word → Bool` decided by iterating a physical `SpaceBounded` `BinaryMachine`
configuration transition `pStep` for at most `2 ^ (cT * (|x| + 2)^dT)` steps while maintaining
explicit state size `≤ cS * (|x| + 2)^dS` and physical tape space `≤ cB * (|x| + 2)^dB`. -/
def InBM_PSPACE (L : Word → Bool) : Prop :=
  ∃ (pStep : BinaryMachine.Program) (cS dS cB dB cT dT : Nat) (runLoop : Word → Nat → Word),
    (∀ x : Word, (runLoop x 0).length ≤ cS * (x.length + 2) ^ dS) ∧
    (∀ x : Word, ∀ k : Nat, k < 2 ^ (cT * (x.length + 2) ^ dT) →
      (runLoop x (k + 1)).length ≤ cS * (x.length + 2) ^ dS ∧
      ∃ t ≤ cB * (x.length + 2) ^ dB, ∃ final : BinaryMachine.Config,
        stepNSpace pStep (cB * (x.length + 2) ^ dB) t
          (BinaryMachine.initial (pairWord (runLoop x k) x)) = some final ∧
        haltWordOutput pStep final = some (runLoop x (k + 1))) ∧
    (∀ x : Word, (runLoop x (2 ^ (cT * (x.length + 2) ^ dT))).headD false = L x)

/-- Space-bounded physical `BinaryMachine` total search solver (`InBM_FPSPACE_Search`):
computes for every input `x : Word` a canonical `natToBits sol` witness satisfying
`P.IsSolution (decodeNatVec x) sol` via a polynomial-space `stepNSpace`-bounded `BinaryMachine`
configuration loop. -/
def InBM_FPSPACE_Search {ctx : Nat} (P : PV1SearchProblem ctx) : Prop :=
  ∃ (pStep : BinaryMachine.Program) (cS dS cB dB cT dT : Nat) (runLoop : Word → Nat → Word),
    (∀ x : Word, (runLoop x 0).length ≤ cS * (x.length + 2) ^ dS) ∧
    (∀ x : Word, ∀ k : Nat, k < 2 ^ (cT * (x.length + 2) ^ dT) →
      (runLoop x (k + 1)).length ≤ cS * (x.length + 2) ^ dS ∧
      ∃ t ≤ cB * (x.length + 2) ^ dB, ∃ final : BinaryMachine.Config,
        stepNSpace pStep (cB * (x.length + 2) ^ dB) t
          (BinaryMachine.initial (pairWord (runLoop x k) x)) = some final ∧
        haltWordOutput pStep final = some (runLoop x (k + 1))) ∧
    (∀ x : Word, ∃ sol : Nat,
      runLoop x (2 ^ (cT * (x.length + 2) ^ dT)) = natToBits sol ∧
      P.IsSolution (decodeNatVec x) sol)

private def searchStepTerm {ctx : Nat} (P : PV1SearchProblem ctx) : PV1Term false (ctx + 1) :=
  let cand := minTerm (.var 0) (P.witBound.rename Fin.succ)
  let pMap : Fin ctx → PV1Term false (ctx + 1) := fun j => .var j.succ
  let verCand := PV1Term.app P.ver (Fin.cases cand pMap)
  iteTerm (eqBTerm verCand oneTerm) cand (minTerm (succTerm cand) (P.witBound.rename Fin.succ))

private def iterSearch {ctx : Nat} (P : PV1SearchProblem ctx) (ρ : Fin ctx → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => evalTermPure (consEnv (iterSearch P ρ k) ρ) (searchStepTerm P)

private theorem iterSearch_le_witBound {ctx : Nat} (P : PV1SearchProblem ctx)
    (ρ : Fin ctx → Nat) : ∀ k : Nat, iterSearch P ρ k ≤ evalTermPure ρ P.witBound
  | 0 => Nat.zero_le _
  | k + 1 => by
      dsimp only [iterSearch, searchStepTerm]
      simp only [evalTermPure_iteTerm, evalTermPure_minTerm, evalTermPure_weaken]
      split_ifs
      · exact Nat.min_le_right _ _
      · exact Nat.min_le_right _ _

private theorem iterSearch_step_eq {ctx : Nat} (P : PV1SearchProblem ctx)
    (ρ : Fin ctx → Nat) (k : Nat) :
    iterSearch P ρ (k + 1) =
      if evalPV1Pure P.ver (consEnv (iterSearch P ρ k) ρ) = 1 then iterSearch P ρ k
      else min (iterSearch P ρ k + 1) (evalTermPure ρ P.witBound) := by
  have hle := iterSearch_le_witBound P ρ k
  have hcand : evalTermPure (consEnv (iterSearch P ρ k) ρ)
      (minTerm (.var 0) (P.witBound.rename Fin.succ)) = iterSearch P ρ k := by
    rw [evalTermPure_minTerm, evalTermPure_var, consEnv_zero, evalTermPure_weaken]
    exact Nat.min_eq_left hle
  have hver : evalTermPure (consEnv (iterSearch P ρ k) ρ)
      (PV1Term.app P.ver (Fin.cases (minTerm (.var 0) (P.witBound.rename Fin.succ))
        (fun q => .var q.succ))) =
      evalPV1Pure P.ver (consEnv (iterSearch P ρ k) ρ) := by
    change evalPV1Pure P.ver _ = evalPV1Pure P.ver _
    congr 1; funext j; cases j using Fin.cases with
    | zero => exact hcand
    | succ q => rfl
  have hsucc : evalTermPure (consEnv (iterSearch P ρ k) ρ)
      (minTerm (succTerm (minTerm (.var 0) (P.witBound.rename Fin.succ)))
        (P.witBound.rename Fin.succ)) =
      min (iterSearch P ρ k + 1) (evalTermPure ρ P.witBound) := by
    rw [evalTermPure_minTerm, evalTermPure_weaken]
    congr 1
    rw [gi_evalTermPure_succTerm]
    exact congrArg (· + 1) hcand
  dsimp only [iterSearch, searchStepTerm]
  rw [evalTermPure_iteTerm, evalTermPure_eqBTerm, hver, evalTermPure_oneTerm, hcand, hsucc]
  by_cases hv : evalPV1Pure P.ver (consEnv (iterSearch P ρ k) ρ) = 1 <;> simp [hv]

private theorem iterSearch_reaches_sol {ctx : Nat} (P : PV1SearchProblem ctx)
    (ρ : Fin ctx → Nat) {y : Nat} (hy : P.IsSolution ρ y) :
    ∀ k : Nat, y ≤ k → P.IsSolution ρ (iterSearch P ρ k) := by
  have hyLe : y ≤ evalTermPure ρ P.witBound := hy.1
  have hyVer : evalPV1Pure P.ver (consEnv y ρ) = 1 := hy.2
  have hmono_or_sol : ∀ j : Nat, j ≤ y →
      (∃ m ≤ j, P.IsSolution ρ (iterSearch P ρ m)) ∨ iterSearch P ρ j = j := by
    intro j hj
    induction j with
    | zero => exact Or.inr rfl
    | succ j ih =>
        rcases ih (Nat.le_of_succ_le hj) with ⟨m, hm, hsol⟩ | heq
        · exact Or.inl ⟨m, Nat.le_succ_of_le hm, hsol⟩
        · by_cases hv : evalPV1Pure P.ver (consEnv (iterSearch P ρ j) ρ) = 1
          · exact Or.inl ⟨j, Nat.le_succ j, iterSearch_le_witBound P ρ j, hv⟩
          · right
            rw [iterSearch_step_eq, heq]
            rw [heq] at hv
            simp only [hv, ↓reduceIte]
            exact Nat.min_eq_left (by omega)
  have hat_y : P.IsSolution ρ (iterSearch P ρ y) := by
    have hstay : ∀ m n : Nat, m ≤ n → P.IsSolution ρ (iterSearch P ρ m) →
        P.IsSolution ρ (iterSearch P ρ n) := by
      intro m n hmn hsol
      induction n with
      | zero =>
          have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmn
          rwa [hm0] at hsol
      | succ n ihn =>
          rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
          · exact hsol
          · have ihs := ihn (Nat.le_of_lt_succ hlt)
            rw [iterSearch_step_eq]
            simp only [ihs.2, ↓reduceIte]
            exact ihs
    rcases hmono_or_sol y (Nat.le_refl y) with ⟨m, hm, hsol⟩ | heq
    · exact hstay m y hm hsol
    · rw [heq]; exact ⟨hyLe, hyVer⟩
  intro k hky
  induction k with
  | zero =>
      have hy0 : y = 0 := Nat.eq_zero_of_le_zero hky
      rwa [hy0] at hat_y
  | succ k ihk =>
      rcases Nat.eq_or_lt_of_le hky with rfl | hlt
      · exact hat_y
      · have ihs := ihk (Nat.le_of_lt_succ hlt)
        rw [iterSearch_step_eq]
        simp only [ihs.2, ↓reduceIte]
        exact ihs

private theorem readTapePrefix_len_le : ∀ xs : List BinaryMachine.Symbol,
    (readTapePrefix xs).length ≤ xs.length
  | [] => Nat.le_refl 0
  | none :: _ => Nat.zero_le _
  | some _ :: rest => Nat.succ_le_succ (readTapePrefix_len_le rest)

private theorem haltWordOutput_len_le_space {p : BinaryMachine.Program} {S : Nat}
    {c : BinaryMachine.Config} {w : Word}
    (hs : SpaceBounded S c) (ho : haltWordOutput p c = some w) :
    w.length ≤ S := by
  dsimp only [haltWordOutput] at ho
  split_ifs at ho with hh
  injection ho with hw; subst hw
  dsimp only [tapeWord]
  have h1 := readTapePrefix_len_le (c.2.2.1 :: c.2.2.2)
  dsimp only [List.length_cons] at h1
  unfold SpaceBounded at hs
  omega

/-- **Every `PV1SearchProblem` Lies in Physical `FPSPACE` (`pv1SearchProblem_in_bm_fpspace`):**
Iterating `searchStepTerm P` from `0` up to `2 ^ (cT * (|x| + 2) ^ dT)` finds the canonical least
witness in polynomial physical `BinaryMachine` tape space. -/
theorem pv1SearchProblem_in_bm_fpspace {ctx : Nat} (P : PV1SearchProblem ctx) :
    InBM_FPSPACE_Search P := by
  obtain ⟨pW, cW, dW, hW⟩ :=
    bmPolyTimeFn_runs_spaceBounded (pv1Term_to_bmPolyTimeFn P.witBound)
  obtain ⟨pStep, cStep, dStep, hStep⟩ :=
    bmPolyTimeFn_runs_spaceBounded (pv1Term_to_bmPolyTimeFn (searchStepTerm P))
  let cS := cW + 1
  let dS := dW + 1
  let cPair := 2 * cS + 4
  let dPair := dS
  let cB := cStep * cPair ^ dStep + 1
  let dB := dPair * dStep
  let runLoop : Word → Nat → Word := fun x k => natToBits (iterSearch P (decodeNatVec x) k)
  have hlenW : ∀ x : Word, bitLen (evalTermPure (decodeNatVec x) P.witBound) ≤
      cS * (x.length + 2) ^ dS := by
    intro x
    obtain ⟨tW, _, finalW, hspW, houtW⟩ := hW x
    have hsbW := (stepNSpace_implies_executes pW _ tW hspW).2.2
    have h1 := haltWordOutput_len_le_space hsbW houtW
    rw [KPTStudentTeacherAndT12PLS.natToBits_length_eq_bitLen] at h1
    have hp1 : (x.length + 1) ^ dW ≤ (x.length + 2) ^ dS := by
      calc (x.length + 1) ^ dW
          ≤ (x.length + 2) ^ dW := Nat.pow_le_pow_left (by omega) _
        _ ≤ (x.length + 2) ^ (dW + 1) :=
            Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
    calc bitLen (evalTermPure (decodeNatVec x) P.witBound)
        ≤ cW * (x.length + 1) ^ dW := h1
      _ ≤ cW * (x.length + 2) ^ dS := Nat.mul_le_mul_left _ hp1
      _ ≤ (cW + 1) * (x.length + 2) ^ dS := Nat.mul_le_mul_right _ (by omega)
  have hlenRun : ∀ x : Word, ∀ k : Nat, (runLoop x k).length ≤ cS * (x.length + 2) ^ dS := by
    intro x k
    dsimp only [runLoop]
    rw [KPTStudentTeacherAndT12PLS.natToBits_length_eq_bitLen]
    exact Nat.le_trans (bitLen_mono (iterSearch_le_witBound P (decodeNatVec x) k)) (hlenW x)
  refine ⟨pStep, cS, dS, cB, dB, cS, dS, runLoop, fun x => hlenRun x 0, ?_, ?_⟩
  · intro x k _
    refine ⟨hlenRun x (k + 1), ?_⟩
    let wIn := pairWord (runLoop x k) x
    obtain ⟨t, ht, final, hsp, hout⟩ := hStep wIn
    have hwLen : wIn.length + 1 ≤ cPair * (x.length + 2) ^ dPair := by
      have hr := hlenRun x k
      have hp1 : x.length + 2 ≤ (x.length + 2) ^ dPair := by
        have h1 := Nat.pow_le_pow_right (by omega : 0 < x.length + 2) (Nat.succ_pos dW)
        rwa [Nat.pow_one] at h1
      have hpw : wIn.length = 2 * (runLoop x k).length + x.length + 1 := by
        simp [wIn, pairWord_length]
      have hmul2 : 2 * (runLoop x k).length ≤ (2 * cS) * (x.length + 2) ^ dPair := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hr
      have hmul4 : x.length + 2 ≤ 4 * (x.length + 2) ^ dPair := by omega
      dsimp only [cPair]
      rw [Nat.add_mul, hpw]
      omega
    have hBound : cStep * (wIn.length + 1) ^ dStep ≤ cB * (x.length + 2) ^ dB := by
      have hp := Nat.pow_le_pow_left hwLen dStep
      rw [Nat.mul_pow, ← Nat.pow_mul] at hp
      calc cStep * (wIn.length + 1) ^ dStep
          ≤ cStep * (cPair ^ dStep * (x.length + 2) ^ (dPair * dStep)) :=
            Nat.mul_le_mul_left cStep hp
        _ = (cStep * cPair ^ dStep) * (x.length + 2) ^ dB := by
            dsimp only [dB]; rw [Nat.mul_assoc]
        _ ≤ cB * (x.length + 2) ^ dB := Nat.mul_le_mul_right _ (by dsimp only [cB]; omega)
    have hdec : decodeNatVec (k := ctx + 1) wIn =
        consEnv (iterSearch P (decodeNatVec x) k) (decodeNatVec x) := by
      dsimp only [wIn, runLoop, KPTStudentTeacherAndT12PLS.decodeNatVec]
      rw [fstWord_pairWord, sndWord_pairWord, KPTStudentTeacherAndT12PLS.bitsToNat_natToBits]
    have hout' : haltWordOutput pStep final = some (runLoop x (k + 1)) := by
      rw [hout, hdec]; rfl
    exact ⟨t, Nat.le_trans ht hBound, final, stepNSpace_mono_S hBound hsp, hout'⟩
  · intro x
    refine ⟨iterSearch P (decodeNatVec x) (2 ^ (cS * (x.length + 2) ^ dS)), rfl, ?_⟩
    obtain ⟨y, hy⟩ := P.total (decodeNatVec x)
    apply iterSearch_reaches_sol P (decodeNatVec x) hy
    have hyW : y ≤ evalTermPure (decodeNatVec x) P.witBound := hy.1
    have hWlt : evalTermPure (decodeNatVec x) P.witBound <
        2 ^ bitLen (evalTermPure (decodeNatVec x) P.witBound) := lt_two_pow_bitLen _
    have hpow : 2 ^ bitLen (evalTermPure (decodeNatVec x) P.witBound) ≤
        2 ^ (cS * (x.length + 2) ^ dS) :=
      Nat.pow_le_pow_right (by decide) (hlenW x)
    omega

/-- **Sub-`PSPACE` Inclusion for All `GI_k` (`giK_in_bm_fpspace`, `∀ k, GI_k ⊆ FPSPACE`):**
For every alternation depth `k : Nat` and parameter context `ctx`, every `PV1GIKInstance k ctx`
is solvable in physical `BinaryMachine` polynomial space (`InBM_FPSPACE_Search`). -/
theorem giK_in_bm_fpspace (k : Nat) {ctx : Nat} (I : PV1GIKInstance k ctx) :
    InBM_FPSPACE_Search I.toSearchProblem :=
  pv1SearchProblem_in_bm_fpspace I.toSearchProblem

/-- Leading witness-bit decision projection of any `PV1GIKInstance k ctx` lies in `InBM_PSPACE`. -/
theorem giK_solutionBit_in_bm_pspace (k : Nat) {ctx : Nat} (I : PV1GIKInstance k ctx) :
    ∃ L : Word → Bool, InBM_PSPACE L ∧
      ∀ x : Word, ∃ sol : Nat, I.toSearchProblem.IsSolution (decodeNatVec x) sol ∧
        (natToBits sol).headD false = L x := by
  obtain ⟨pStep, cS, dS, cB, dB, cT, dT, runLoop, h0, hstep, hsol⟩ := giK_in_bm_fpspace k I
  let L : Word → Bool := fun x => (runLoop x (2 ^ (cT * (x.length + 2) ^ dT))).headD false
  refine ⟨L, ⟨pStep, cS, dS, cB, dB, cT, dT, runLoop, h0, hstep, fun _ => rfl⟩, fun x => ?_⟩
  obtain ⟨sol, hrunEq, hIsSol⟩ := hsol x
  refine ⟨sol, hIsSol, ?_⟩
  dsimp only [L]
  rw [hrunEq]

end PNP.GameInductionAndKTurnSearchCore
