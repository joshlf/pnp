/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AS87ExpAndNPMinimalPairsCore

/-!
# Ambos-Spies (1987): Conditional `NP \ P` Turing-Minimal Pairs and Degree Non-Linearity

This module completes Flagship Theorem 2 and its degree-lattice structural corollaries from
Klaus Ambos-Spies (1987), *"Minimal pairs for polynomial time reducibilities"*,
in *Computation Theory and Logic*, Lecture Notes in Computer Science **270**, pp. 1–13,
Springer, 1987 (`doi:10.1007/3-540-18170-9_149`).

## Contents

1. **Section 1 (Ladner 4-Phase Delayed Diagonalization State Machine):**
   - Alternating 4-phase state machine `ladnerState DL cL : Nat → Nat × Nat × Nat` cycling through
     gap-before-`A` (`phase = 3`), `A`-active (`phase = 0`), gap-before-`B` (`phase = 1`), and
     `B`-active (`phase = 2`), separated by `startLen ^ 2 ≤ Nat.log2 m`.
   - Exact invariants (`ladnerState_bounds`, `ladnerState_active_block`, `ladnerMask_gap`),
     unbounded rank progress (`ladner_reaches_all_ranks`), and non-`P` diagonalization
     (`ladnerLangA_not_inP`, `ladnerLangB_not_inP`).
2. **Section 2 (Polynomial-Time Mask Programs & Flagship Theorem 2):**
   - Syntactic `WordProg` implementation `ladnerStepProg`, `ladnerStateProg`, `ladnerMaskAProg`,
     and `ladnerMaskBProg` with explicit polynomial step bounds.
   - **Flagship Theorem 2 (`as87_p_ne_np_implies_np_turing_minimal_pair`):**
     `P ≠ NP → ∃ A B ∈ NP, IsMinimalPairT A B ∧ IsMinimalPairM A B ∧ A ≰_T^p B ∧ B ≰_T^p A`.
   - **SAT Specialization (`as87_sat_not_inP_implies_np_turing_minimal_pair`):**
     `satLang ∉ P → ∃ A B ∈ NP, IsMinimalPairT A B`.
   - **Degree Non-Linearity (`as87_np_degree_not_linear_order`):**
     Assuming `P ≠ NP`, the `≤_T^p`- and `≤_m^p`-degrees of `NP \ P` are neither linearly ordered
     nor possess any minimum non-`P` degree.
-/

set_option autoImplicit false

namespace PNP.AS87

/-! ## Section 1: Ladner 4-Phase Delayed Diagonalization State Machine -/

/-- Witness-check predicate at length step `m` for active phase (`phase = 0` or `phase = 2`),
testing candidate word `w = decodeWordNat (Nat.unpair m).1` against `(decodeWordProg e, b)`
where `e = (Nat.unpair stg).1` and `b = decodePolyBound (Nat.unpair stg).2`. -/
def ladnerWit (DL : WordProg) (cL m stg sLen : Nat) : Bool :=
  let w := decodeWordNat (Nat.unpair m).1
  let e := (Nat.unpair stg).1
  let b := decodePolyBound (Nat.unpair stg).2
  let t := cappedPolyEval b w.length m
  if sLen ≤ w.length ∧ w.length < m ∧ cL * (w.length + 1) ≤ Nat.log2 m ∧ t ≤ m then
    match DL.runBool w m, (decodeWordProg e).runBool w t with
    | some lv, some pv => decide (pv ≠ lv)
    | some _, none => true
    | none, _ => false
  else false

/-- Single step of the 4-phase Ladner delayed diagonalization automaton on `(ph, stg, sLen)`. -/
def ladnerStep (DL : WordProg) (cL m ph stg sLen : Nat) : Nat × Nat × Nat :=
  if ph = 0 then
    if ladnerWit DL cL m stg sLen then (1, stg, m + 1) else (0, stg, sLen)
  else if ph = 1 then
    if sLen * sLen ≤ Nat.log2 m then (2, stg, m + 1) else (1, stg, sLen)
  else if ph = 2 then
    if ladnerWit DL cL m stg sLen then (3, stg + 1, m + 1) else (2, stg, sLen)
  else
    if sLen * sLen ≤ Nat.log2 m then (0, stg, m + 1) else (3, stg, sLen)

/-- State `(phase, stage, startLen)` of the Ladner automaton at word length `m`. -/
def ladnerState (DL : WordProg) (cL : Nat) : Nat → Nat × Nat × Nat
  | 0 => (3, 0, 2)
  | m + 1 =>
      let st := ladnerState DL cL m
      ladnerStep DL cL m st.1 st.2.1 st.2.2

/-- Length mask for the first `NP` minimal-pair component (`phase = 0`). -/
def ladnerMaskA (DL : WordProg) (cL m : Nat) : Bool :=
  decide ((ladnerState DL cL m).1 = 0)

/-- Length mask for the second `NP` minimal-pair component (`phase = 2`). -/
def ladnerMaskB (DL : WordProg) (cL m : Nat) : Bool :=
  decide ((ladnerState DL cL m).1 = 2)

/-- First `NP` minimal-pair component `L ∩ Mask_A`. -/
def ladnerLangA (L : Lang) (DL : WordProg) (cL : Nat) : Lang :=
  fun x => L x && ladnerMaskA DL cL x.length

/-- Second `NP` minimal-pair component `L ∩ Mask_B`. -/
def ladnerLangB (L : Lang) (DL : WordProg) (cL : Nat) : Lang :=
  fun x => L x && ladnerMaskB DL cL x.length

/-- Structural bounds on `(ph, stg, sLen) = ladnerState DL cL m`. -/
theorem ladnerState_bounds (DL : WordProg) (cL m : Nat) :
    let st := ladnerState DL cL m
    st.1 ≤ 3 ∧ st.2.1 ≤ m ∧ 2 ≤ st.2.2 ∧ st.2.2 ≤ m + 2 := by
  induction m with
  | zero => simp [ladnerState]
  | succ m ih =>
      rcases ih with ⟨hph, hstg, hs2, hsM⟩
      simp only [ladnerState, ladnerStep]
      split_ifs with h0 hw0 h1 hg1 h2 hw2 hg3
      · have hm1 : 1 ≤ m := by
          unfold ladnerWit at hw0; dsimp only at hw0
          split_ifs at hw0 with hc; omega
        dsimp only; exact ⟨by omega, by omega, by omega, by omega⟩
      · dsimp only; exact ⟨by omega, by omega, by omega, by omega⟩
      · have hm1 : 1 ≤ m := by
          have h4 : 4 ≤ (ladnerState DL cL m).2.2 * (ladnerState DL cL m).2.2 :=
            Nat.mul_le_mul hs2 hs2
          cases hm0 : m with
          | zero =>
              rw [hm0] at hg1 h4
              have hlog0 : Nat.log2 0 = 0 := by decide
              rw [hlog0] at hg1; omega
          | succ _ => omega
        dsimp only; exact ⟨by omega, by omega, by omega, by omega⟩
      · dsimp only; exact ⟨by omega, by omega, by omega, by omega⟩
      · have hm1 : 1 ≤ m := by
          unfold ladnerWit at hw2; dsimp only at hw2
          split_ifs at hw2 with hc; omega
        dsimp only; exact ⟨by omega, by omega, by omega, by omega⟩
      · dsimp only; exact ⟨by omega, by omega, by omega, by omega⟩
      · have hm1 : 1 ≤ m := by
          have h4 : 4 ≤ (ladnerState DL cL m).2.2 * (ladnerState DL cL m).2.2 :=
            Nat.mul_le_mul hs2 hs2
          cases hm0 : m with
          | zero =>
              rw [hm0] at hg3 h4
              have hlog0 : Nat.log2 0 = 0 := by decide
              rw [hlog0] at hg3; omega
          | succ _ => omega
        dsimp only; exact ⟨by omega, by omega, by omega, by omega⟩
      · dsimp only; exact ⟨by omega, by omega, by omega, by omega⟩

/-- While in an active phase (`ph = 0` or `ph = 2`), every length `k ∈ [sLen, m]` shares `ph`. -/
theorem ladnerState_active_block (DL : WordProg) (cL : Nat) :
    ∀ m : Nat,
      ((ladnerState DL cL m).1 = 0 ∨ (ladnerState DL cL m).1 = 2) →
      ∀ k : Nat, (ladnerState DL cL m).2.2 ≤ k → k ≤ m →
        (ladnerState DL cL k).1 = (ladnerState DL cL m).1 := by
  intro m
  induction m with
  | zero => simp [ladnerState]
  | succ m ih =>
      intro hAct k hk1 hk2
      by_cases hkm : k = m + 1
      · subst hkm; rfl
      · have hle : k ≤ m := by omega
        dsimp only [ladnerState, ladnerStep] at hAct hk1 ⊢
        split_ifs at hAct hk1 ⊢ with h0 hw0 h1 hg1 h2 hw2 hg3
        · rcases hAct with h | h <;> simp at h
        · simp only at hk1 ⊢; rw [ih (Or.inl h0) k hk1 hle, h0]
        · dsimp only at hk1; omega
        · rcases hAct with h | h <;> simp at h
        · rcases hAct with h | h <;> simp at h
        · simp only at hk1 ⊢; rw [ih (Or.inr h2) k hk1 hle, h2]
        · dsimp only at hk1; omega
        · rcases hAct with h | h <;> simp at h

/-- Inductive gap invariant linking earlier `A`-active (resp. `B`-active) lengths to later
gap and opposite-active phases. -/
private theorem ladnerState_gap_inv (DL : WordProg) (cL : Nat) :
    ∀ m : Nat,
      (∀ a : Nat, a ≤ m → (ladnerState DL cL a).1 = 0 →
        ((ladnerState DL cL m).1 = 1 → a < (ladnerState DL cL m).2.2) ∧
        ((ladnerState DL cL m).1 = 2 → 2 ^ (a * a) ≤ m)) ∧
      (∀ b : Nat, b ≤ m → (ladnerState DL cL b).1 = 2 →
        ((ladnerState DL cL m).1 = 3 → b < (ladnerState DL cL m).2.2) ∧
        ((ladnerState DL cL m).1 = 0 → 2 ^ (b * b) ≤ m)) := by
  intro m
  induction m with
  | zero =>
      constructor
      · intro a ha hph; have ha0 : a = 0 := by omega
        subst ha0; simp [ladnerState] at hph
      · intro b hb hph; have hb0 : b = 0 := by omega
        subst hb0; simp [ladnerState] at hph
  | succ m ih =>
      rcases ih with ⟨ihA, ihB⟩
      have hB := ladnerState_bounds DL cL m
      constructor
      · intro a ha hA
        have hne : a ≠ m + 1 → a ≤ m := by omega
        dsimp only [ladnerState, ladnerStep]
        split_ifs with h0 hw0 h1 hg1 h2 hw2 hg3
        · refine ⟨fun _ => ?_, fun h => by simp at h⟩
          have haNe : a ≠ m + 1 := by
            intro hEq; subst hEq; simp [ladnerState, ladnerStep, h0, hw0] at hA
          dsimp only; omega
        · exact ⟨fun h => by simp at h, fun h => by simp at h⟩
        · refine ⟨fun h => by simp at h, fun _ => ?_⟩
          have haNe : a ≠ m + 1 := by
            intro hEq; subst hEq; simp [ladnerState, ladnerStep, h1, hg1] at hA
          have haLt : a < (ladnerState DL cL m).2.2 := (ihA a (hne haNe) hA).1 h1
          have hsq : a * a ≤ (ladnerState DL cL m).2.2 * (ladnerState DL cL m).2.2 :=
            Nat.mul_le_mul (Nat.le_of_lt haLt) (Nat.le_of_lt haLt)
          have hm1 : 1 ≤ m := by
            have h4 : 4 ≤ (ladnerState DL cL m).2.2 * (ladnerState DL cL m).2.2 :=
              Nat.mul_le_mul hB.2.2.1 hB.2.2.1
            cases hm0 : m with
            | zero =>
                rw [hm0] at hg1 h4
                have hlog0 : Nat.log2 0 = 0 := by decide
                rw [hlog0] at hg1; omega
            | succ _ => omega
          exact le_trans (two_pow_le_of_le_log2 hm1 (le_trans hsq hg1)) (by omega)
        · refine ⟨fun _ => ?_, fun h => by simp at h⟩
          have haNe : a ≠ m + 1 := by
            intro hEq; subst hEq; simp [ladnerState, ladnerStep, h1, hg1] at hA
          exact (ihA a (hne haNe) hA).1 h1
        · exact ⟨fun h => by simp at h, fun h => by simp at h⟩
        · refine ⟨fun h => by simp at h, fun _ => ?_⟩
          have haNe : a ≠ m + 1 := by
            intro hEq; subst hEq; simp [ladnerState, ladnerStep, h2, hw2] at hA
          exact le_trans ((ihA a (hne haNe) hA).2 h2) (by omega)
        · exact ⟨fun h => by simp at h, fun h => by simp at h⟩
        · exact ⟨fun h => by simp at h, fun h => by simp at h⟩
      · intro b hb hB2
        have hne : b ≠ m + 1 → b ≤ m := by omega
        dsimp only [ladnerState, ladnerStep]
        split_ifs with h0 hw0 h1 hg1 h2 hw2 hg3
        · exact ⟨fun h => by simp at h, fun h => by simp at h⟩
        · refine ⟨fun h => by simp at h, fun _ => ?_⟩
          have hbNe : b ≠ m + 1 := by
            intro hEq; subst hEq; simp [ladnerState, ladnerStep, h0, hw0] at hB2
          exact le_trans ((ihB b (hne hbNe) hB2).2 h0) (by omega)
        · exact ⟨fun h => by simp at h, fun h => by simp at h⟩
        · exact ⟨fun h => by simp at h, fun h => by simp at h⟩
        · refine ⟨fun _ => ?_, fun h => by simp at h⟩
          have hbNe : b ≠ m + 1 := by
            intro hEq; subst hEq; simp [ladnerState, ladnerStep, h2, hw2] at hB2
          dsimp only; omega
        · exact ⟨fun h => by simp at h, fun h => by simp at h⟩
        · refine ⟨fun h => by simp at h, fun _ => ?_⟩
          have hbNe : b ≠ m + 1 := by
            intro hEq; subst hEq; simp [ladnerState, ladnerStep, h0, h1, h2, hg3] at hB2
          have hph3 : (ladnerState DL cL m).1 = 3 := by dsimp only at hB; omega
          have hbLt : b < (ladnerState DL cL m).2.2 := (ihB b (hne hbNe) hB2).1 hph3
          have hsq : b * b ≤ (ladnerState DL cL m).2.2 * (ladnerState DL cL m).2.2 :=
            Nat.mul_le_mul (Nat.le_of_lt hbLt) (Nat.le_of_lt hbLt)
          have hm1 : 1 ≤ m := by
            have h4 : 4 ≤ (ladnerState DL cL m).2.2 * (ladnerState DL cL m).2.2 :=
              Nat.mul_le_mul hB.2.2.1 hB.2.2.1
            cases hm0 : m with
            | zero =>
                rw [hm0] at hg3 h4
                have hlog0 : Nat.log2 0 = 0 := by decide
                rw [hlog0] at hg3; omega
            | succ _ => omega
          exact le_trans (two_pow_le_of_le_log2 hm1 (le_trans hsq hg3)) (by omega)
        · refine ⟨fun _ => ?_, fun h => by simp at h⟩
          have hbNe : b ≠ m + 1 := by
            intro hEq; subst hEq; simp [ladnerState, ladnerStep, h0, h1, h2, hg3] at hB2
          have hph3 : (ladnerState DL cL m).1 = 3 := by dsimp only at hB; omega
          exact (ihB b (hne hbNe) hB2).1 hph3

/-- Super-polynomial tower-gap separation between `ladnerMaskA` and `ladnerMaskB`. -/
theorem ladnerMask_gap (DL : WordProg) (cL a b : Nat)
    (ha : ladnerMaskA DL cL a = true) (hb : ladnerMaskB DL cL b = true) :
    a ≠ b ∧ (a < b → 2 ^ (a * a) ≤ b) ∧ (b < a → 2 ^ (b * b) ≤ a) := by
  have hA : (ladnerState DL cL a).1 = 0 := of_decide_eq_true ha
  have hB : (ladnerState DL cL b).1 = 2 := of_decide_eq_true hb
  refine ⟨fun hEq => by rw [hEq] at hA; omega,
    fun hlt => ((ladnerState_gap_inv DL cL b).1 a (Nat.le_of_lt hlt) hA).2 hB,
    fun hgt => ((ladnerState_gap_inv DL cL a).2 b (Nat.le_of_lt hgt) hB).2 hA⟩

/-- Monotone rank of a Ladner automaton state: `3 → 0 → 1 → 2 → 3(stg+1)`. -/
def ladnerRank (ph stg : Nat) : Nat :=
  match ph with
  | 3 => 4 * stg
  | 0 => 4 * stg + 1
  | 1 => 4 * stg + 2
  | _ => 4 * stg + 3

/-- Each step of `ladnerState` either preserves `ladnerRank` or advances it by exactly `1`. -/
theorem ladnerRank_step (DL : WordProg) (cL m : Nat) :
    let r1 := ladnerRank (ladnerState DL cL m).1 (ladnerState DL cL m).2.1
    let r2 := ladnerRank (ladnerState DL cL (m + 1)).1 (ladnerState DL cL (m + 1)).2.1
    r2 = r1 ∨ r2 = r1 + 1 := by
  have hB := ladnerState_bounds DL cL m
  dsimp only [ladnerState, ladnerStep]
  split_ifs with h0 hw0 h1 hg1 h2 hw2 hg3
  · right; simp [ladnerRank, h0]
  · left; simp [ladnerRank, h0]
  · right; simp [ladnerRank, h1]
  · left; simp [ladnerRank, h1]
  · right; simp [ladnerRank, h2]; omega
  · left; simp [ladnerRank, h2]
  · have h3 : (ladnerState DL cL m).1 = 3 := by dsimp only at hB; omega
    right; simp [ladnerRank, h3]
  · have h3 : (ladnerState DL cL m).1 = 3 := by dsimp only at hB; omega
    left; simp [ladnerRank, h3]

/-- `ladnerRank` is monotone in `m`. -/
theorem ladnerRank_mono (DL : WordProg) (cL : Nat) {m₁ m₂ : Nat} (h : m₁ ≤ m₂) :
    ladnerRank (ladnerState DL cL m₁).1 (ladnerState DL cL m₁).2.1 ≤
      ladnerRank (ladnerState DL cL m₂).1 (ladnerState DL cL m₂).2.1 := by
  induction h with
  | refl => exact le_refl _
  | step _ ih =>
      rcases ladnerRank_step DL cL _ with hEq | hInc
      · exact le_trans ih (le_of_eq hEq.symm)
      · exact le_trans ih (le_trans (Nat.le_succ _) (le_of_eq hInc.symm))

/-- If a `WordProg` `P` agrees with `L` within `b.eval |w|` steps on all sufficiently long words
`|w| ≥ sLen`, then `L ∈ InP`. -/
private theorem inP_of_agree_ge {L : Lang} (P : WordProg) (b : PolyBound) (sLen : Nat)
    (hAgree : ∀ w : Word, sLen ≤ w.length → P.runBool w (b.eval w.length) = some (L w)) :
    InP L := by
  let isShort : WordProg := wpBinOp .le (wpBinOp .add .lenBin (.constNat 1)) (.constNat sLen)
  let L' : Lang := fun x => if x.length < sLen then false else L x
  have hL' : InP L' := by
    let bT : PolyBound := PolyBound.mk (120 * (sLen + 4) * (sLen + 4)) 2
    refine ⟨.cond isShort .constFalse P, PolyBound.add b bT, fun x => ?_⟩
    set K := x.length + sLen + 4
    have hK1 : 1 ≤ K := by omega
    have hKsq : K ≤ K * K := Nat.le_mul_self K
    have hLx : (natToWord x.length).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
    have hLx1 : (natToWord (x.length + 1)).length ≤ K :=
      le_trans (natToWord_length_le_self _) (by omega)
    have hLs : (natToWord sLen).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
    have hAdd : EvaluatesTo (wpBinOp .add .lenBin (.constNat 1)) x (natToWord (x.length + 1))
        (45 * (K * K)) := by
      have hOp := evalTo_wpBinOp_le .add (evalTo_lenBin x) (evalTo_constNat 1 x) hK1 hLx
        (by simp only [natToWord_one, List.length_singleton]; omega)
      apply evalTo_weaken (by simpa [evalNatOp] using hOp); omega
    have hLe : EvaluatesTo isShort x (natToWord (if x.length + 1 ≤ sLen then 1 else 0))
        (95 * (K * K)) := by
      have hOp := evalTo_wpBinOp_le .le hAdd (evalTo_constNat sLen x) hK1 hLx1 hLs
      apply evalTo_weaken (by simpa [isShort, evalNatOp] using hOp); omega
    have hKbound : 100 * (K * K) ≤ bT.eval x.length := by
      have hKle : K ≤ (sLen + 4) * (x.length + 1) := by
        have : (sLen + 4) * (x.length + 1) = (sLen + 4) * x.length + (sLen + 4) := by ring
        have h1 : x.length ≤ (sLen + 4) * x.length := Nat.le_mul_of_pos_left _ (by omega)
        omega
      have hSq : K * K ≤ (sLen + 4) * (sLen + 4) * (x.length + 1) ^ 2 := by
        calc K * K ≤ ((sLen + 4) * (x.length + 1)) * ((sLen + 4) * (x.length + 1)) :=
              Nat.mul_le_mul hKle hKle
          _ = (sLen + 4) * (sLen + 4) * (x.length + 1) ^ 2 := by ring
      have h100 : 100 * (K * K) ≤ 100 * ((sLen + 4) * (sLen + 4) * (x.length + 1) ^ 2) :=
        Nat.mul_le_mul_left 100 hSq
      have h120 : 100 * ((sLen + 4) * (sLen + 4) * (x.length + 1) ^ 2) ≤
          120 * (sLen + 4) * (sLen + 4) * (x.length + 1) ^ 2 := by
        have hEq : 120 * (sLen + 4) * (sLen + 4) * (x.length + 1) ^ 2 =
            120 * ((sLen + 4) * (sLen + 4) * (x.length + 1) ^ 2) := by ring
        omega
      simp only [bT, PolyBound.eval]; omega
    have hTestB : EvaluatesTo isShort x
        (natToWord (if x.length + 1 ≤ sLen then 1 else 0)) (bT.eval x.length - 5) :=
      evalTo_weaken hLe (by omega)
    have hA := PolyBound.eval_add_le b bT x.length
    have hBge5 : 5 ≤ bT.eval x.length := by omega
    by_cases hlt : x.length < sLen
    · have h1 : x.length + 1 ≤ sLen := by omega
      have hC := evalTo_cond_true .constFalse P hTestB (by simp [h1, natToWord_one])
        (evalTo_constFalse x)
      have hEq : L' x = false := by simp [L', hlt]
      rw [hEq]; exact evalTo_runBool (evalTo_weaken hC (by omega))
    · have h0 : ¬(x.length + 1 ≤ sLen) := by omega
      have hPx := hAgree x (by omega)
      unfold WordProg.runBool at hPx ⊢
      cases hEP : evalWordProg P x (b.eval x.length) with
      | none => rw [hEP] at hPx; cases hPx
      | some rP =>
          rcases rP with ⟨outP, cP⟩; rw [hEP] at hPx; injection hPx with hOP; dsimp only at hOP
          have hcP := evalWordProg_steps_le hEP
          obtain ⟨ct, hct, hEt⟩ := hTestB
          have hC := evalWordProg_cond_false .constFalse P hEt (by simp [h0, natToWord_zero])
            (evalWordProg_tight hEP) (le_refl _)
          have hEq : L' x = L x := by simp [L', hlt]
          rw [hEq, evalWordProg_mono hC (by omega)]; exact congrArg some hOP
  exact (finiteDiff_preserves_inP (finiteDiff_of_agree_ge sLen (fun x hx => by
    have : ¬(x.length < sLen) := by omega
    simp [L', this]))).mp hL'

/-- Whenever `L ∉ P` and `DL` decides `L` in `2 ^ (cL * (|x| + 1))` steps, the Ladner automaton
reaches every rank `r : Nat` (hence every stage and every phase infinitely often). -/
theorem ladner_reaches_all_ranks {L : Lang} {DL : WordProg} {cL : Nat}
    (hNotP : ¬InP L)
    (hDL : ∀ x : Word, EvaluatesTo DL x [L x] (2 ^ (cL * (x.length + 1)))) :
    ∀ r : Nat, ∃ m : Nat, ladnerRank (ladnerState DL cL m).1 (ladnerState DL cL m).2.1 = r := by
  intro r
  induction r with
  | zero => exact ⟨0, by simp [ladnerState, ladnerRank]⟩
  | succ r ih =>
      obtain ⟨m₀, hm₀⟩ := ih
      by_contra hNo
      have hStuck : ∀ m : Nat, m₀ ≤ m →
          ladnerRank (ladnerState DL cL m).1 (ladnerState DL cL m).2.1 = r := by
        intro m hm
        induction hm with
        | refl => exact hm₀
        | step hle ihM =>
            rename_i m
            rcases ladnerRank_step DL cL m with hEq | hInc
            · exact hEq.trans ihM
            · exfalso; exact hNo ⟨m + 1, hInc.trans (congrArg (· + 1) ihM)⟩
      have hSameSt : ∀ m : Nat, m₀ ≤ m → ladnerState DL cL m = ladnerState DL cL m₀ := by
        intro m hm
        induction hm with
        | refl => rfl
        | step hle ihM =>
            rename_i m
            have hR1 := hStuck m hle
            have hR2 := hStuck (m + 1) (Nat.le_succ_of_le hle)
            have hB := ladnerState_bounds DL cL m
            dsimp only [ladnerState, ladnerStep] at hR2 ⊢
            split_ifs at hR2 ⊢ with h0 hw0 h1 hg1 h2 hw2 hg3
            · simp [ladnerRank, h0] at hR1 hR2; omega
            · rw [← ihM]; exact Prod.ext h0.symm rfl
            · simp [ladnerRank, h1] at hR1 hR2; omega
            · rw [← ihM]; exact Prod.ext h1.symm rfl
            · simp [ladnerRank, h2] at hR1 hR2; omega
            · rw [← ihM]; exact Prod.ext h2.symm rfl
            · have h3 : (ladnerState DL cL m).1 = 3 := by dsimp only at hB; omega
              simp [ladnerRank, h3] at hR1 hR2; omega
            · have h3 : (ladnerState DL cL m).1 = 3 := by dsimp only at hB; omega
              rw [← ihM]; exact Prod.ext h3.symm rfl
      set st₀ := ladnerState DL cL m₀
      have hB₀ := ladnerState_bounds DL cL m₀
      dsimp only at hB₀
      by_cases hGap : st₀.1 = 1 ∨ st₀.1 = 3
      · let m := max m₀ (2 ^ (st₀.2.2 * st₀.2.2))
        have hmGe : m₀ ≤ m := le_max_left _ _
        have hPow : 2 ^ (st₀.2.2 * st₀.2.2) ≤ m := le_max_right _ _
        have hLog : st₀.2.2 * st₀.2.2 ≤ Nat.log2 m := le_log2_of_two_pow_le hPow
        have hEqM := hSameSt m hmGe
        have hStepR := hStuck (m + 1) (Nat.le_succ_of_le hmGe)
        have hR0 := hStuck m hmGe
        rcases hGap with h1 | h3
        · have hAdv : ladnerState DL cL (m + 1) = (2, st₀.2.1, m + 1) := by
            simp [ladnerState, ladnerStep, hEqM, h1, hLog]
          rw [hAdv] at hStepR; rw [hEqM] at hR0
          simp [ladnerRank, h1] at hR0 hStepR; omega
        · have hAdv : ladnerState DL cL (m + 1) = (0, st₀.2.1, m + 1) := by
            simp [ladnerState, ladnerStep, hEqM, h3, hLog]
          rw [hAdv] at hStepR; rw [hEqM] at hR0
          simp [ladnerRank, h3] at hR0 hStepR; omega
      · have hAct : st₀.1 = 0 ∨ st₀.1 = 2 := by dsimp only [st₀] at hGap ⊢; omega
        set e := (Nat.unpair st₀.2.1).1
        set b := decodePolyBound (Nat.unpair st₀.2.1).2
        have hExW : ∃ w : Word, st₀.2.2 ≤ w.length ∧
            (decodeWordProg e).runBool w (b.eval w.length) ≠ some (L w) := by
          by_contra hAll
          push Not at hAll
          exact hNotP (inP_of_agree_ge (decodeWordProg e) b st₀.2.2 hAll)
        obtain ⟨w, hwLen, hwNe⟩ := hExW
        let M₀ := max (max m₀ (w.length + 1)) (max (2 ^ (cL * (w.length + 1))) (b.eval w.length))
        let m := Nat.pair (encodeWordNat w) M₀
        have hmGeM0 : M₀ ≤ m := Nat.right_le_pair _ _
        have hmGe : m₀ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hmGeM0
        have hwLt : w.length < m := by
          have : w.length + 1 ≤ M₀ := le_trans (le_max_right _ _) (le_max_left _ _)
          omega
        have hPowDL : 2 ^ (cL * (w.length + 1)) ≤ m :=
          le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hmGeM0
        have hLogDL : cL * (w.length + 1) ≤ Nat.log2 m := le_log2_of_two_pow_le hPowDL
        have hbLe : b.eval w.length ≤ m :=
          le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hmGeM0
        have hCapEq : cappedPolyEval b w.length m = b.eval w.length := by
          unfold cappedPolyEval; exact min_eq_right (by omega)
        have hDLRun : DL.runBool w m = some (L w) :=
          WordProg.runBool_mono (evalTo_runBool (hDL w)) hPowDL
        have hDecW : decodeWordNat (Nat.unpair m).1 = w := by
          have h1 : (Nat.unpair m).1 = encodeWordNat w :=
            congrArg Prod.fst (Nat.unpair_pair _ _)
          rw [h1, decodeWordNat_encodeWordNat]
        have hWitT : ladnerWit DL cL m st₀.2.1 st₀.2.2 = true := by
          unfold ladnerWit
          dsimp only
          rw [hDecW]
          have hC : st₀.2.2 ≤ w.length ∧ w.length < m ∧ cL * (w.length + 1) ≤ Nat.log2 m ∧
              cappedPolyEval (decodePolyBound (Nat.unpair st₀.2.1).2) w.length m ≤ m := by
            have hEqB : decodePolyBound (Nat.unpair st₀.2.1).2 = b := rfl
            rw [hEqB]; exact ⟨hwLen, hwLt, hLogDL, by omega⟩
          simp only [hC.1, hC.2.1, hC.2.2.1, hC.2.2.2, and_self, ↓reduceIte, hDLRun]
          have hEqE : (Nat.unpair st₀.2.1).1 = e := rfl
          have hEqB : decodePolyBound (Nat.unpair st₀.2.1).2 = b := rfl
          rw [hEqE, hEqB, hCapEq]
          cases hRun : (decodeWordProg e).runBool w (b.eval w.length) with
          | none => rfl
          | some pv =>
              simp only [decide_eq_true_eq]
              intro hEq; subst hEq; exact hwNe hRun
        have hEqM := hSameSt m hmGe
        have hStepR := hStuck (m + 1) (Nat.le_succ_of_le hmGe)
        have hR0 := hStuck m hmGe
        rcases hAct with h0 | h2
        · have hAdv : ladnerState DL cL (m + 1) = (1, st₀.2.1, m + 1) := by
            simp [ladnerState, ladnerStep, hEqM, h0, hWitT]
          rw [hAdv] at hStepR; rw [hEqM] at hR0
          simp [ladnerRank, h0] at hR0 hStepR; omega
        · have hAdv : ladnerState DL cL (m + 1) = (3, st₀.2.1 + 1, m + 1) := by
            simp [ladnerState, ladnerStep, hEqM, h2, hWitT]
          rw [hAdv] at hStepR; rw [hEqM] at hR0
          simp [ladnerRank, h2] at hR0 hStepR; omega

/-- Helper extracting the exact transition step `m` where `ladnerRank` advances from `r` to `r + 1`. -/
private theorem exists_rank_transition {L : Lang} {DL : WordProg} {cL : Nat}
    (hNotP : ¬InP L)
    (hDL : ∀ x : Word, EvaluatesTo DL x [L x] (2 ^ (cL * (x.length + 1))))
    (r : Nat) :
    ∃ m : Nat,
      ladnerRank (ladnerState DL cL m).1 (ladnerState DL cL m).2.1 = r ∧
      ladnerRank (ladnerState DL cL (m + 1)).1 (ladnerState DL cL (m + 1)).2.1 = r + 1 := by
  obtain ⟨M, hM⟩ := ladner_reaches_all_ranks hNotP hDL (r + 1)
  have hEx : ∃ k ≤ M, ladnerRank (ladnerState DL cL k).1 (ladnerState DL cL k).2.1 = r + 1 :=
    ⟨M, le_refl _, hM⟩
  set k := Nat.find hEx
  have hkSpec := Nat.find_spec hEx
  have hkPos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    have hR0 : ladnerRank (ladnerState DL cL k).1 (ladnerState DL cL k).2.1 = r + 1 := hkSpec.2
    rw [hk0] at hR0; simp [ladnerState, ladnerRank] at hR0
  have hPrevLt : ladnerRank (ladnerState DL cL (k - 1)).1 (ladnerState DL cL (k - 1)).2.1 < r + 1 := by
    have hMin := Nat.find_min hEx (by omega : k - 1 < k)
    have hLe := ladnerRank_mono DL cL (by omega : k - 1 ≤ k)
    have hkEqR : ladnerRank (ladnerState DL cL k).1 (ladnerState DL cL k).2.1 = r + 1 := hkSpec.2
    rw [hkEqR] at hLe
    by_contra hGe
    exact hMin ⟨by omega, by omega⟩
  have hStep := ladnerRank_step DL cL (k - 1)
  have hkEq : (k - 1) + 1 = k := by omega
  have hkEqR : ladnerRank (ladnerState DL cL k).1 (ladnerState DL cL k).2.1 = r + 1 := hkSpec.2
  rw [hkEq, hkEqR] at hStep
  refine ⟨k - 1, ?_, by rw [hkEq]; exact hkEqR⟩
  omega

/-- Diagonalization: `ladnerLangA L DL cL ∉ P`. -/
theorem ladnerLangA_not_inP {L : Lang} {DL : WordProg} {cL : Nat}
    (hNotP : ¬InP L)
    (hDL : ∀ x : Word, EvaluatesTo DL x [L x] (2 ^ (cL * (x.length + 1)))) :
    ¬InP (ladnerLangA L DL cL) := by
  rintro ⟨P, b, hP⟩
  let stg := Nat.pair (encodeWordProg P) (encodePolyBound b)
  obtain ⟨m, hR1, hR2⟩ := exists_rank_transition hNotP hDL (4 * stg + 1)
  have hB := ladnerState_bounds DL cL m
  dsimp only at hB
  have hPh0 : (ladnerState DL cL m).1 = 0 ∧ (ladnerState DL cL m).2.1 = stg := by
    unfold ladnerRank at hR1
    rcases (by omega : (ladnerState DL cL m).1 = 0 ∨ (ladnerState DL cL m).1 = 1 ∨
      (ladnerState DL cL m).1 = 2 ∨ (ladnerState DL cL m).1 = 3) with h | h | h | h
    · rw [h] at hR1; simp at hR1; exact ⟨h, by omega⟩
    · rw [h] at hR1; simp at hR1; omega
    · rw [h] at hR1; simp at hR1; omega
    · rw [h] at hR1; simp at hR1; omega
  have hWit : ladnerWit DL cL m stg (ladnerState DL cL m).2.2 = true := by
    by_contra hF
    have hF' : ladnerWit DL cL m stg (ladnerState DL cL m).2.2 = false :=
      Bool.eq_false_iff.mpr hF
    have hNext : ladnerState DL cL (m + 1) = ladnerState DL cL m := by
      simp [ladnerState, ladnerStep, hPh0.1, hPh0.2, hF']
      exact Prod.ext hPh0.1.symm (Prod.ext hPh0.2.symm rfl)
    rw [hNext] at hR2; omega
  set w := decodeWordNat (Nat.unpair m).1
  unfold ladnerWit at hWit; dsimp only at hWit
  split_ifs at hWit with hCond
  rcases hCond with ⟨hsLe, hwLt, hLogDL, htLe⟩
  have hPowDL : 2 ^ (cL * (w.length + 1)) ≤ m :=
    two_pow_le_of_le_log2 (by omega) hLogDL
  have hDLRun : DL.runBool w m = some (L w) :=
    WordProg.runBool_mono (evalTo_runBool (hDL w)) hPowDL
  have heEq : (Nat.unpair stg).1 = encodeWordProg P := congrArg Prod.fst (Nat.unpair_pair _ _)
  have hbEq : decodePolyBound (Nat.unpair stg).2 = b := by
    have : (Nat.unpair stg).2 = encodePolyBound b := congrArg Prod.snd (Nat.unpair_pair _ _)
    rw [this, decodePolyBound_encodePolyBound]
  rw [hbEq] at htLe
  have htEq : cappedPolyEval b w.length m = b.eval w.length := by
    unfold cappedPolyEval at htLe ⊢
    by_cases hle : b.eval w.length ≤ m + 1
    · rw [min_eq_right hle]
    · rw [min_eq_left (Nat.le_of_not_le hle)] at htLe; omega
  have hMaskW : ladnerMaskA DL cL w.length = true := by
    unfold ladnerMaskA; rw [decide_eq_true_eq]
    have := ladnerState_active_block DL cL m (Or.inl hPh0.1) w.length hsLe (Nat.le_of_lt hwLt)
    omega
  have hAw : ladnerLangA L DL cL w = L w := by simp [ladnerLangA, hMaskW]
  have hPRun : (decodeWordProg (Nat.unpair stg).1).runBool w
      (cappedPolyEval (decodePolyBound (Nat.unpair stg).2) w.length m) = some (L w) := by
    rw [heEq, hbEq, htEq, decodeWordProg_encodeWordProg, ← hAw]; exact hP w
  rw [hDLRun, hPRun] at hWit
  simp at hWit

/-- Diagonalization: `ladnerLangB L DL cL ∉ P`. -/
theorem ladnerLangB_not_inP {L : Lang} {DL : WordProg} {cL : Nat}
    (hNotP : ¬InP L)
    (hDL : ∀ x : Word, EvaluatesTo DL x [L x] (2 ^ (cL * (x.length + 1)))) :
    ¬InP (ladnerLangB L DL cL) := by
  rintro ⟨P, b, hP⟩
  let stg := Nat.pair (encodeWordProg P) (encodePolyBound b)
  obtain ⟨m, hR1, hR2⟩ := exists_rank_transition hNotP hDL (4 * stg + 3)
  have hB := ladnerState_bounds DL cL m
  dsimp only at hB
  have hPh2 : (ladnerState DL cL m).1 = 2 ∧ (ladnerState DL cL m).2.1 = stg := by
    unfold ladnerRank at hR1
    rcases (by omega : (ladnerState DL cL m).1 = 0 ∨ (ladnerState DL cL m).1 = 1 ∨
      (ladnerState DL cL m).1 = 2 ∨ (ladnerState DL cL m).1 = 3) with h | h | h | h
    · rw [h] at hR1; simp at hR1; omega
    · rw [h] at hR1; simp at hR1; omega
    · rw [h] at hR1; simp at hR1; exact ⟨h, by omega⟩
    · rw [h] at hR1; simp at hR1; omega
  have hWit : ladnerWit DL cL m stg (ladnerState DL cL m).2.2 = true := by
    by_contra hF
    have hF' : ladnerWit DL cL m stg (ladnerState DL cL m).2.2 = false :=
      Bool.eq_false_iff.mpr hF
    have hNext : ladnerState DL cL (m + 1) = ladnerState DL cL m := by
      simp [ladnerState, ladnerStep, hPh2.1, hPh2.2, hF']
      exact Prod.ext hPh2.1.symm (Prod.ext hPh2.2.symm rfl)
    rw [hNext] at hR2; omega
  set w := decodeWordNat (Nat.unpair m).1
  unfold ladnerWit at hWit; dsimp only at hWit
  split_ifs at hWit with hCond
  rcases hCond with ⟨hsLe, hwLt, hLogDL, htLe⟩
  have hPowDL : 2 ^ (cL * (w.length + 1)) ≤ m :=
    two_pow_le_of_le_log2 (by omega) hLogDL
  have hDLRun : DL.runBool w m = some (L w) :=
    WordProg.runBool_mono (evalTo_runBool (hDL w)) hPowDL
  have heEq : (Nat.unpair stg).1 = encodeWordProg P := congrArg Prod.fst (Nat.unpair_pair _ _)
  have hbEq : decodePolyBound (Nat.unpair stg).2 = b := by
    have : (Nat.unpair stg).2 = encodePolyBound b := congrArg Prod.snd (Nat.unpair_pair _ _)
    rw [this, decodePolyBound_encodePolyBound]
  rw [hbEq] at htLe
  have htEq : cappedPolyEval b w.length m = b.eval w.length := by
    unfold cappedPolyEval at htLe ⊢
    by_cases hle : b.eval w.length ≤ m + 1
    · rw [min_eq_right hle]
    · rw [min_eq_left (Nat.le_of_not_le hle)] at htLe; omega
  have hMaskW : ladnerMaskB DL cL w.length = true := by
    unfold ladnerMaskB; rw [decide_eq_true_eq]
    have := ladnerState_active_block DL cL m (Or.inr hPh2.1) w.length hsLe (Nat.le_of_lt hwLt)
    omega
  have hBw : ladnerLangB L DL cL w = L w := by simp [ladnerLangB, hMaskW]
  have hPRun : (decodeWordProg (Nat.unpair stg).1).runBool w
      (cappedPolyEval (decodePolyBound (Nat.unpair stg).2) w.length m) = some (L w) := by
    rw [heEq, hbEq, htEq, decodeWordProg_encodeWordProg, ← hBw]; exact hP w
  rw [hDLRun, hPRun] at hWit
  simp at hWit

/-! ## Section 2: Polynomial-Time Ladner Mask Programs & Flagship Theorem 2 -/

/-- Encodes a Ladner automaton state `(ph, stg, sLen)` as a `Word`. -/
def encodeLadnerSt (st : Nat × Nat × Nat) : Word :=
  pairWord (natToWord st.1) (pairWord (natToWord st.2.1) (natToWord st.2.2))

/-- Subprogram computing `w = decodeWordNat (Nat.unpair m).1` from `(m, st)`. -/
private def ladnerGetWProg : WordProg :=
  .comp (wpUnOp .natUnpair1 .fst) .wordDecNat

/-- Subprogram computing `t = cappedPolyEval b w.length m` from `(m, st)`. -/
private def ladnerGetTProg : WordProg :=
  let stStg : WordProg := .comp .snd wpSnd3
  let getBIdx : WordProg := wpUnOp .natUnpair2 stStg
  let getC : WordProg := wpUnOp .natUnpair1 getBIdx
  let getD : WordProg := wpUnOp .natUnpair2 getBIdx
  let getWLen : WordProg := .comp ladnerGetWProg .lenBin
  .comp (.pair .fst (wpPair3 getC getD getWLen)) cappedPolyEvalProg

/-- Subprogram evaluating the 4-conjunct witness guard of `ladnerWit`. -/
private def ladnerWitGuardProg (cL : Nat) : WordProg :=
  let stSLen : WordProg := .comp .snd wpThd3
  let getWLen : WordProg := .comp ladnerGetWProg .lenBin
  let c1 : WordProg := wpBinOp .le stSLen getWLen
  let c2 : WordProg := wpBinOp .le (wpBinOp .add getWLen (.constNat 1)) .fst
  let c3 : WordProg :=
    wpBinOp .le (wpBinOp .mul (.constNat cL) (wpBinOp .add getWLen (.constNat 1)))
      (wpUnOp .log2 .fst)
  let c4 : WordProg := wpBinOp .le ladnerGetTProg .fst
  .comp (.pair (.comp (.pair c1 c2) .boolAnd) (.comp (.pair c3 c4) .boolAnd)) .boolAnd

/-- Subprogram running the two universal `.sim` checks inside `ladnerWit`. -/
private def ladnerWitSimProg (eDL : Nat) : WordProg :=
  let stStg : WordProg := .comp .snd wpSnd3
  let getE : WordProg := wpUnOp .natUnpair1 stStg
  let simDL : WordProg := .comp (wpPair3 (.constNat eDL) .fst ladnerGetWProg) .sim
  let simE : WordProg := .comp (wpPair3 getE ladnerGetTProg ladnerGetWProg) .sim
  let lvBit : WordProg := .comp (.pair simDL (.constNat 1)) .getBit
  let pvBit : WordProg := .comp (.pair simE (.constNat 1)) .getBit
  let disagree : WordProg := .comp (.comp (.pair pvBit lvBit) .wordEq) .boolNot
  let eFail : WordProg := .cond simE disagree .constTrue
  .comp (.pair simDL eFail) .boolAnd

/-- Syntactic `WordProg` computing `ladnerWit` from `pairWord (natToWord m) (encodeLadnerSt st)`. -/
private def ladnerWitProg (eDL cL : Nat) : WordProg :=
  .cond (ladnerWitGuardProg cL) (ladnerWitSimProg eDL) .constFalse

/-- Subprogram testing the tower-gap exit guard `sLen * sLen ≤ Nat.log2 m`. -/
private def ladnerGapProg : WordProg :=
  let stSLen : WordProg := .comp .snd wpThd3
  wpBinOp .le (wpBinOp .mul stSLen stSLen) (wpUnOp .log2 .fst)

/-- Phase-0 branch of `ladnerStepProg`. -/
private def ladnerStepBr0Prog (eDL cL : Nat) : WordProg :=
  let stStg : WordProg := .comp .snd wpSnd3
  let stSLen : WordProg := .comp .snd wpThd3
  let mP1 : WordProg := wpBinOp .add .fst (.constNat 1)
  .cond (ladnerWitProg eDL cL) (wpPair3 (.constNat 1) stStg mP1) (wpPair3 (.constNat 0) stStg stSLen)

/-- Phase-1 branch of `ladnerStepProg`. -/
private def ladnerStepBr1Prog : WordProg :=
  let stStg : WordProg := .comp .snd wpSnd3
  let stSLen : WordProg := .comp .snd wpThd3
  let mP1 : WordProg := wpBinOp .add .fst (.constNat 1)
  .cond ladnerGapProg (wpPair3 (.constNat 2) stStg mP1) (wpPair3 (.constNat 1) stStg stSLen)

/-- Phase-2 branch of `ladnerStepProg`. -/
private def ladnerStepBr2Prog (eDL cL : Nat) : WordProg :=
  let stStg : WordProg := .comp .snd wpSnd3
  let stSLen : WordProg := .comp .snd wpThd3
  let mP1 : WordProg := wpBinOp .add .fst (.constNat 1)
  let stgP1 : WordProg := wpBinOp .add stStg (.constNat 1)
  .cond (ladnerWitProg eDL cL) (wpPair3 (.constNat 3) stgP1 mP1) (wpPair3 (.constNat 2) stStg stSLen)

/-- Phase-3 branch of `ladnerStepProg`. -/
private def ladnerStepBr3Prog : WordProg :=
  let stStg : WordProg := .comp .snd wpSnd3
  let stSLen : WordProg := .comp .snd wpThd3
  let mP1 : WordProg := wpBinOp .add .fst (.constNat 1)
  .cond ladnerGapProg (wpPair3 (.constNat 0) stStg mP1) (wpPair3 (.constNat 3) stStg stSLen)

/-- Syntactic `WordProg` for a single step of `ladnerStep`. -/
private def ladnerStepProg (eDL cL : Nat) : WordProg :=
  let stPh : WordProg := .comp .snd wpFst3
  .cond (wpBinOp .eq stPh (.constNat 0)) (ladnerStepBr0Prog eDL cL)
    (.cond (wpBinOp .eq stPh (.constNat 1)) ladnerStepBr1Prog
      (.cond (wpBinOp .eq stPh (.constNat 2)) (ladnerStepBr2Prog eDL cL) ladnerStepBr3Prog))

/-- Concrete `WordProg` computing `encodeLadnerSt (ladnerState DL cL m)` from `natToWord m`. -/
def ladnerStateProg (eDL cL : Nat) : WordProg :=
  let initSt : WordProg := wpPair3 (.constNat 3) (.constNat 0) (.constNat 2)
  .comp (.pair .id initSt) (.loop (ladnerStepProg eDL cL))

/-- Concrete `WordProg` computing `[ladnerMaskA DL cL m]` from `natToWord m`. -/
def ladnerMaskAProg (eDL cL : Nat) : WordProg :=
  .comp (wpBinOp .eq (.comp (ladnerStateProg eDL cL) wpFst3) (.constNat 0))
    (.comp .boolNot .boolNot)

/-- Concrete `WordProg` computing `[ladnerMaskB DL cL m]` from `natToWord m`. -/
def ladnerMaskBProg (eDL cL : Nat) : WordProg :=
  .comp (wpBinOp .eq (.comp (ladnerStateProg eDL cL) wpFst3) (.constNat 2))
    (.comp .boolNot .boolNot)

/-- Step bound for `ladnerGetWProg`. -/
private theorem ladnerGetWProg_spec (m ph stg sLen K : Nat)
    (hph : ph ≤ 3) (hstg : stg ≤ m) (hsLen : sLen ≤ m + 2) (hK : m + 8 ≤ K) :
    EvaluatesTo ladnerGetWProg (pairWord (natToWord m) (encodeLadnerSt (ph, stg, sLen)))
      (decodeWordNat (Nat.unpair m).1) (55 * (K * K)) := by
  have hK1 : 1 ≤ K := by omega
  have hKsq : K ≤ K * K := Nat.le_mul_self K
  have hLm : (natToWord m).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
  have hLph : (natToWord ph).length ≤ 3 := le_trans (natToWord_length_le_self _) hph
  have hLstg : (natToWord stg).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
  have hLsL : (natToWord sLen).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
  set inp := pairWord (natToWord m) (encodeLadnerSt (ph, stg, sLen))
  have hGetM : EvaluatesTo .fst inp (natToWord m) (12 * K) :=
    evalTo_weaken (evalTo_fst _ _) (by simp only [encodeLadnerSt, pairWord_length]; omega)
  set u1 := (Nat.unpair m).1
  have hu1Le : u1 ≤ m := Nat.unpair_left_le m
  have hwLe : (decodeWordNat u1).length ≤ m :=
    decodeWordNat_length_le_of_lt_two_pow m u1 (lt_of_le_of_lt hu1Le (lt_two_pow_self m))
  have hLu1 : (natToWord u1).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
  have hU1 : EvaluatesTo (wpUnOp .natUnpair1 .fst) inp (natToWord u1) (50 * (K * K)) := by
    have hOp := evalTo_wpUnOp_le .natUnpair1 hGetM hK1 hLm
    apply evalTo_weaken (by simpa [evalNatOp, u1] using hOp); omega
  exact evalTo_weaken (evalTo_comp hU1 (evalTo_wordDecNat u1)) (by omega)

/-- Step bound for `ladnerGetTProg`. -/
private theorem ladnerGetTProg_spec (m ph stg sLen K : Nat)
    (hph : ph ≤ 3) (hstg : stg ≤ m) (hsLen : sLen ≤ m + 2) (hK : m + 8 ≤ K) :
    EvaluatesTo ladnerGetTProg (pairWord (natToWord m) (encodeLadnerSt (ph, stg, sLen)))
      (natToWord (cappedPolyEval (decodePolyBound (Nat.unpair stg).2)
        (decodeWordNat (Nat.unpair m).1).length m))
      (13500 * (K * (K * K))) := by
  have hK1 : 1 ≤ K := by omega
  have hKsq : K ≤ K * K := Nat.le_mul_self K
  have hK3 : K * K ≤ K * (K * K) := Nat.le_mul_of_pos_left _ (by omega)
  set inp := pairWord (natToWord m) (encodeLadnerSt (ph, stg, sLen))
  have hLm : (natToWord m).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
  have hLph : (natToWord ph).length ≤ 3 := le_trans (natToWord_length_le_self _) hph
  have hLstg : (natToWord stg).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
  have hLsL : (natToWord sLen).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
  have hGetM : EvaluatesTo .fst inp (natToWord m) (12 * K) :=
    evalTo_weaken (evalTo_fst _ _) (by simp only [encodeLadnerSt, pairWord_length]; omega)
  have hStStg : EvaluatesTo (.comp .snd wpSnd3) inp (natToWord stg) (25 * K) :=
    evalTo_weaken (evalTo_comp (evalTo_snd _ _) (evalTo_snd3 _ _ _))
      (by simp only [encodeLadnerSt, pairWord_length]; omega)
  set w := decodeWordNat (Nat.unpair m).1
  have hwLe : w.length ≤ m :=
    decodeWordNat_length_le_of_lt_two_pow m _ (lt_of_le_of_lt (Nat.unpair_left_le m) (lt_two_pow_self m))
  have hGetW : EvaluatesTo ladnerGetWProg inp w (55 * (K * K)) :=
    ladnerGetWProg_spec m ph stg sLen K hph hstg hsLen hK
  have hGetWLen : EvaluatesTo (.comp ladnerGetWProg .lenBin) inp (natToWord w.length) (60 * (K * K)) :=
    evalTo_weaken (evalTo_comp hGetW (evalTo_lenBin w)) (by omega)
  set bIdx := (Nat.unpair stg).2
  set b := decodePolyBound bIdx
  have hbIdxLe : bIdx ≤ m := le_trans (Nat.unpair_right_le stg) hstg
  have hcLe : b.coeff ≤ m := le_trans (Nat.unpair_left_le bIdx) hbIdxLe
  have hdLe : b.deg ≤ m := le_trans (Nat.unpair_right_le bIdx) hbIdxLe
  have hLbIdx : (natToWord bIdx).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
  have hLc : (natToWord b.coeff).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
  have hLd : (natToWord b.deg).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
  have hLwLen : (natToWord w.length).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
  have hGetBIdx : EvaluatesTo (wpUnOp .natUnpair2 (.comp .snd wpSnd3)) inp (natToWord bIdx) (60 * (K * K)) := by
    have hOp := evalTo_wpUnOp_le .natUnpair2 hStStg hK1 hLstg
    apply evalTo_weaken (by simpa [evalNatOp, bIdx] using hOp); omega
  have hGetC : EvaluatesTo (wpUnOp .natUnpair1 (wpUnOp .natUnpair2 (.comp .snd wpSnd3)))
      inp (natToWord b.coeff) (100 * (K * K)) := by
    have hOp := evalTo_wpUnOp_le .natUnpair1 hGetBIdx hK1 hLbIdx
    apply evalTo_weaken (by simpa [evalNatOp, b, decodePolyBound] using hOp); omega
  have hGetD : EvaluatesTo (wpUnOp .natUnpair2 (wpUnOp .natUnpair2 (.comp .snd wpSnd3)))
      inp (natToWord b.deg) (100 * (K * K)) := by
    have hOp := evalTo_wpUnOp_le .natUnpair2 hGetBIdx hK1 hLbIdx
    apply evalTo_weaken (by simpa [evalNatOp, b, decodePolyBound] using hOp); omega
  have hIn := evalTo_pair hGetM (evalTo_pair hGetC (evalTo_pair hGetD hGetWLen))
  have hCap := cappedPolyEvalProg_spec m b.coeff b.deg w.length
  have hCmp := evalTo_comp hIn hCap
  apply evalTo_weaken (by simpa [ladnerGetTProg, wpPair3, b, bIdx, w] using hCmp)
  have h4K : m + b.coeff + b.deg + w.length + 4 ≤ 4 * K := by omega
  have hSq : (m + b.coeff + b.deg + w.length + 4) ^ 2 ≤ 16 * (K * K) := by
    calc (m + b.coeff + b.deg + w.length + 4) ^ 2
        ≤ (4 * K) ^ 2 := Nat.pow_le_pow_left h4K 2
      _ = 16 * (K * K) := by ring
  have hCube : 800 * (b.deg + 1) * (m + b.coeff + b.deg + w.length + 4) ^ 2 ≤
      12800 * (K * (K * K)) := by
    calc 800 * (b.deg + 1) * (m + b.coeff + b.deg + w.length + 4) ^ 2
        ≤ 800 * K * (16 * (K * K)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 800 (by omega)) hSq
      _ = 12800 * (K * (K * K)) := by ring
  dsimp only [b, bIdx, w] at hCube hLc hLd hLwLen
  omega

/-- Step bound for `ladnerWitGuardProg`. -/
private theorem ladnerWitGuardProg_spec (cL m ph stg sLen K : Nat)
    (hph : ph ≤ 3) (hstg : stg ≤ m) (hsLen : sLen ≤ m + 2) (hK : m + cL + 8 ≤ K) :
    let w := decodeWordNat (Nat.unpair m).1
    let t := cappedPolyEval (decodePolyBound (Nat.unpair stg).2) w.length m
    EvaluatesTo (ladnerWitGuardProg cL) (pairWord (natToWord m) (encodeLadnerSt (ph, stg, sLen)))
      [decide (sLen ≤ w.length ∧ w.length < m ∧ cL * (w.length + 1) ≤ Nat.log2 m ∧ t ≤ m)]
      (14400 * (K * (K * K))) := by
  intro w t
  have hK1 : 1 ≤ K := by omega
  have hKsq : K ≤ K * K := Nat.le_mul_self K
  have hK3 : K * K ≤ K * (K * K) := Nat.le_mul_of_pos_left _ (by omega)
  set inp := pairWord (natToWord m) (encodeLadnerSt (ph, stg, sLen))
  have hLm : (natToWord m).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
  have hLph : (natToWord ph).length ≤ 3 := le_trans (natToWord_length_le_self _) hph
  have hLstg : (natToWord stg).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
  have hLsL : (natToWord sLen).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
  have hLcL : (natToWord cL).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
  have hwLe : w.length ≤ m :=
    decodeWordNat_length_le_of_lt_two_pow m _ (lt_of_le_of_lt (Nat.unpair_left_le m) (lt_two_pow_self m))
  have hLwLen : (natToWord w.length).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
  have hLwP1 : (natToWord (w.length + 1)).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
  have htBound : t ≤ m + 1 := Nat.min_le_left _ _
  have hLt : (natToWord t).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
  have hGetM : EvaluatesTo .fst inp (natToWord m) (12 * K) :=
    evalTo_weaken (evalTo_fst _ _) (by simp only [encodeLadnerSt, pairWord_length]; omega)
  have hStSLen : EvaluatesTo (.comp .snd wpThd3) inp (natToWord sLen) (25 * K) :=
    evalTo_weaken (evalTo_comp (evalTo_snd _ _) (evalTo_thd3 _ _ _))
      (by simp only [encodeLadnerSt, pairWord_length]; omega)
  have hGetWLen : EvaluatesTo (.comp ladnerGetWProg .lenBin) inp (natToWord w.length) (60 * (K * K)) :=
    evalTo_weaken (evalTo_comp (ladnerGetWProg_spec m ph stg sLen K hph hstg hsLen (by omega))
      (evalTo_lenBin w)) (by omega)
  have hGetT : EvaluatesTo ladnerGetTProg inp (natToWord t) (13500 * (K * (K * K))) :=
    ladnerGetTProg_spec m ph stg sLen K hph hstg hsLen (by omega)
  have hC1 : EvaluatesTo (wpBinOp .le (.comp .snd wpThd3) (.comp ladnerGetWProg .lenBin)) inp
      (natToWord (if sLen ≤ w.length then 1 else 0)) (140 * (K * K)) := by
    have hOp := evalTo_wpBinOp_le .le hStSLen hGetWLen hK1 hLsL hLwLen
    apply evalTo_weaken (by simpa [evalNatOp] using hOp); omega
  have hWLenP1 : EvaluatesTo (wpBinOp .add (.comp ladnerGetWProg .lenBin) (.constNat 1)) inp
      (natToWord (w.length + 1)) (110 * (K * K)) := by
    have hOp := evalTo_wpBinOp_le .add hGetWLen (evalTo_constNat 1 inp) hK1 hLwLen
      (by simp only [natToWord_one, List.length_singleton]; omega)
    apply evalTo_weaken (by simpa [evalNatOp] using hOp); omega
  have hC2 : EvaluatesTo
      (wpBinOp .le (wpBinOp .add (.comp ladnerGetWProg .lenBin) (.constNat 1)) .fst) inp
      (natToWord (if w.length + 1 ≤ m then 1 else 0)) (170 * (K * K)) := by
    have hOp := evalTo_wpBinOp_le .le hWLenP1 hGetM hK1 hLwP1 hLm
    apply evalTo_weaken (by simpa [evalNatOp] using hOp); omega
  have hMulCL : EvaluatesTo
      (wpBinOp .mul (.constNat cL) (wpBinOp .add (.comp ladnerGetWProg .lenBin) (.constNat 1))) inp
      (natToWord (cL * (w.length + 1))) (165 * (K * K)) := by
    have hOp := evalTo_wpBinOp_le .mul (evalTo_constNat cL inp) hWLenP1 hK1 hLcL hLwP1
    apply evalTo_weaken (by simpa [evalNatOp] using hOp); omega
  have hLmulCL : (natToWord (cL * (w.length + 1))).length ≤ 2 * K := by
    have hlt : cL * (w.length + 1) < 2 ^ (2 * K) := by
      have h1 : cL < 2 ^ K := lt_of_le_of_lt (by omega) (lt_two_pow_self K)
      have h2 : w.length + 1 < 2 ^ K := lt_of_le_of_lt (by omega) (lt_two_pow_self K)
      have hm := Nat.mul_lt_mul_of_lt_of_lt h1 h2
      rwa [← Nat.pow_add, ← Nat.two_mul] at hm
    exact natToWord_length_le_of_lt_two_pow _ _ hlt
  have hLogM : EvaluatesTo (wpUnOp .log2 .fst) inp (natToWord (Nat.log2 m)) (50 * (K * K)) := by
    have hOp := evalTo_wpUnOp_le .log2 hGetM hK1 hLm
    apply evalTo_weaken (by simpa [evalNatOp] using hOp); omega
  have hLlogM : (natToWord (Nat.log2 m)).length ≤ 2 * K :=
    le_trans (natToWord_length_le_self _) (le_trans (Nat.log2_le_self m) (by omega))
  have h2K : 1 ≤ 2 * K := by omega
  have h4K : (2 * K) * (2 * K) = 4 * (K * K) := by ring
  have hC3 : EvaluatesTo (wpBinOp .le
      (wpBinOp .mul (.constNat cL) (wpBinOp .add (.comp ladnerGetWProg .lenBin) (.constNat 1)))
      (wpUnOp .log2 .fst)) inp
      (natToWord (if cL * (w.length + 1) ≤ Nat.log2 m then 1 else 0)) (400 * (K * K)) := by
    have hOp := evalTo_wpBinOp_le .le hMulCL hLogM h2K hLmulCL hLlogM
    apply evalTo_weaken (by simpa [evalNatOp] using hOp); omega
  have hC4 : EvaluatesTo (wpBinOp .le ladnerGetTProg .fst) inp
      (natToWord (if t ≤ m then 1 else 0)) (13600 * (K * (K * K))) := by
    have hOp := evalTo_wpBinOp_le .le hGetT hGetM hK1 hLt hLm
    apply evalTo_weaken (by simpa [evalNatOp] using hOp); omega
  have h12 := evalTo_comp (evalTo_pair hC1 hC2) (evalTo_boolAnd _ _)
  have h34 := evalTo_comp (evalTo_pair hC3 hC4) (evalTo_boolAnd _ _)
  have hAll := evalTo_comp (evalTo_pair h12 h34) (evalTo_boolAnd _ _)
  have hOutEq :
      [((natToWord (if sLen ≤ w.length then 1 else 0)).headD false &&
        (natToWord (if w.length + 1 ≤ m then 1 else 0)).headD false) &&
      ((natToWord (if cL * (w.length + 1) ≤ Nat.log2 m then 1 else 0)).headD false &&
        (natToWord (if t ≤ m then 1 else 0)).headD false)] =
      [decide (sLen ≤ w.length ∧ w.length < m ∧ cL * (w.length + 1) ≤ Nat.log2 m ∧ t ≤ m)] := by
    by_cases h1 : sLen ≤ w.length <;> by_cases h2 : w.length < m <;>
      by_cases h3 : cL * (w.length + 1) ≤ Nat.log2 m <;> by_cases h4 : t ≤ m <;>
      simp [h1, h2, h3, h4, show (w.length + 1 ≤ m ↔ w.length < m) by omega,
        natToWord_one, natToWord_zero]
  rw [List.headD_cons, List.headD_cons, hOutEq] at hAll
  apply evalTo_weaken (by simpa [ladnerWitGuardProg] using hAll)
  have hL1 : (natToWord (if sLen ≤ w.length then 1 else 0)).length ≤ 1 := by
    by_cases h : sLen ≤ w.length <;> simp [h, natToWord_one, natToWord_zero]
  have hL2 : (natToWord (if w.length + 1 ≤ m then 1 else 0)).length ≤ 1 := by
    by_cases h : w.length + 1 ≤ m <;> simp [h, natToWord_one, natToWord_zero]
  have hL3 : (natToWord (if cL * (w.length + 1) ≤ Nat.log2 m then 1 else 0)).length ≤ 1 := by
    by_cases h : cL * (w.length + 1) ≤ Nat.log2 m <;> simp [h, natToWord_one, natToWord_zero]
  have hL4 : (natToWord (if t ≤ m then 1 else 0)).length ≤ 1 := by
    by_cases h : t ≤ m <;> simp [h, natToWord_one, natToWord_zero]
  omega

/-- Step bound for `ladnerWitSimProg`. -/
private theorem ladnerWitSimProg_spec (DL : WordProg) (m ph stg sLen K : Nat)
    (hph : ph ≤ 3) (hstg : stg ≤ m) (hsLen : sLen ≤ m + 2)
    (hK : m + encodeWordProg DL + 8 ≤ K) :
    let w := decodeWordNat (Nat.unpair m).1
    let e := (Nat.unpair stg).1
    let t := cappedPolyEval (decodePolyBound (Nat.unpair stg).2) w.length m
    EvaluatesTo (ladnerWitSimProg (encodeWordProg DL))
      (pairWord (natToWord m) (encodeLadnerSt (ph, stg, sLen)))
      [match DL.runBool w m, (decodeWordProg e).runBool w t with
        | some lv, some pv => decide (pv ≠ lv)
        | some _, none => true
        | none, _ => false]
      (29000 * (K * (K * K))) := by
  intro w e t
  set eDL := encodeWordProg DL
  have hK1 : 1 ≤ K := by omega
  have hKsq : K ≤ K * K := Nat.le_mul_self K
  have hK3 : K * K ≤ K * (K * K) := Nat.le_mul_of_pos_left _ (by omega)
  set inp := pairWord (natToWord m) (encodeLadnerSt (ph, stg, sLen))
  have hLm : (natToWord m).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
  have hLph : (natToWord ph).length ≤ 3 := le_trans (natToWord_length_le_self _) hph
  have hLstg : (natToWord stg).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
  have hLsL : (natToWord sLen).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
  have hLeDL : (natToWord eDL).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
  have hwLe : w.length ≤ m :=
    decodeWordNat_length_le_of_lt_two_pow m _ (lt_of_le_of_lt (Nat.unpair_left_le m) (lt_two_pow_self m))
  have heLe : e ≤ m := le_trans (Nat.unpair_left_le stg) hstg
  have htBound : t ≤ m + 1 := Nat.min_le_left _ _
  have hLe : (natToWord e).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
  have hLt : (natToWord t).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
  have hGetM : EvaluatesTo .fst inp (natToWord m) (12 * K) :=
    evalTo_weaken (evalTo_fst _ _) (by simp only [encodeLadnerSt, pairWord_length]; omega)
  have hStStg : EvaluatesTo (.comp .snd wpSnd3) inp (natToWord stg) (25 * K) :=
    evalTo_weaken (evalTo_comp (evalTo_snd _ _) (evalTo_snd3 _ _ _))
      (by simp only [encodeLadnerSt, pairWord_length]; omega)
  have hGetW : EvaluatesTo ladnerGetWProg inp w (55 * (K * K)) :=
    ladnerGetWProg_spec m ph stg sLen K hph hstg hsLen (by omega)
  have hGetE : EvaluatesTo (wpUnOp .natUnpair1 (.comp .snd wpSnd3)) inp (natToWord e) (60 * (K * K)) := by
    have hOp := evalTo_wpUnOp_le .natUnpair1 hStStg hK1 hLstg
    apply evalTo_weaken (by simpa [evalNatOp, e] using hOp); omega
  have hGetT : EvaluatesTo ladnerGetTProg inp (natToWord t) (13500 * (K * (K * K))) :=
    ladnerGetTProg_spec m ph stg sLen K hph hstg hsLen (by omega)
  let simDL : WordProg := .comp (wpPair3 (.constNat eDL) .fst ladnerGetWProg) .sim
  let simE : WordProg := .comp (wpPair3 (wpUnOp .natUnpair1 (.comp .snd wpSnd3)) ladnerGetTProg ladnerGetWProg) .sim
  let lvBit : WordProg := .comp (.pair simDL (.constNat 1)) .getBit
  let pvBit : WordProg := .comp (.pair simE (.constNat 1)) .getBit
  let disagree : WordProg := .comp (.comp (.pair pvBit lvBit) .wordEq) .boolNot
  let eFail : WordProg := .cond simE disagree .constTrue
  set sDLOut := match DL.runBool w m with | none => [false] | some lv => [true, lv]
  set sEOut := match (decodeWordProg e).runBool w t with | none => [false] | some pv => [true, pv]
  have hsDLLen : sDLOut.length ≤ 2 := by simp only [sDLOut]; cases DL.runBool w m <;> simp
  have hsELen : sEOut.length ≤ 2 := by simp only [sEOut]; cases (decodeWordProg e).runBool w t <;> simp
  have hSimDL : EvaluatesTo simDL inp sDLOut (200 * (K * K)) := by
    have hP3 := evalTo_pair (evalTo_constNat eDL inp) (evalTo_pair hGetM hGetW)
    have hSim0 : EvaluatesTo .sim (pairWord (natToWord eDL) (pairWord (natToWord m) w)) sDLOut
        ((eDL + 1) * (m + 1) + w.length + 3) := by
      have h0 := evalTo_sim eDL m w
      have hDec : decodeWordProg eDL = DL := decodeWordProg_encodeWordProg DL
      rw [hDec] at h0; exact h0
    have hS := evalTo_comp hP3 hSim0
    apply evalTo_weaken (by simpa [simDL, wpPair3] using hS)
    have hMul : (eDL + 1) * (m + 1) ≤ K * K := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hSimE : EvaluatesTo simE inp sEOut (13800 * (K * (K * K))) := by
    have hP3 := evalTo_pair hGetE (evalTo_pair hGetT hGetW)
    have hSim0 : EvaluatesTo .sim (pairWord (natToWord e) (pairWord (natToWord t) w)) sEOut
        ((e + 1) * (t + 1) + w.length + 3) := evalTo_sim e t w
    apply evalTo_weaken (evalTo_comp hP3 hSim0)
    have hMul : (e + 1) * (t + 1) ≤ K * K := Nat.mul_le_mul (by omega) (by omega)
    simp only [pairWord_length]; omega
  set eFailB : Bool := match (decodeWordProg e).runBool w t with
    | none => true
    | some pv => decide (pv ≠ sDLOut.getD 1 false)
  have hEFail : EvaluatesTo eFail inp [eFailB] (28200 * (K * (K * K))) := by
    cases hRunE : (decodeWordProg e).runBool w t with
    | none =>
        have hsE : sEOut = [false] := by simp [sEOut, hRunE]
        have hefb : eFailB = true := by simp [eFailB, hRunE]
        rw [hefb]
        exact evalTo_weaken
          (evalTo_cond_false disagree .constTrue hSimE (by simp [hsE]) (evalTo_constTrue inp))
          (by omega)
    | some pv =>
        have hsE : sEOut = [true, pv] := by simp [sEOut, hRunE]
        have hefb : eFailB = decide (pv ≠ sDLOut.getD 1 false) := by simp [eFailB, hRunE]
        rw [hefb]
        have hLv : EvaluatesTo lvBit inp [sDLOut.getD 1 false] (220 * (K * K)) := by
          have h1 := evalTo_comp (evalTo_pair hSimDL (evalTo_constNat 1 inp))
            (evalTo_getBit sDLOut 1)
          apply evalTo_weaken h1
          simp only [pairWord_length, natToWord_one, List.length_singleton]; omega
        have hPv : EvaluatesTo pvBit inp [pv] (13850 * (K * (K * K))) := by
          have h1 := evalTo_comp (evalTo_pair hSimE (evalTo_constNat 1 inp))
            (evalTo_getBit sEOut 1)
          have hGet : sEOut.getD 1 false = pv := by simp [hsE]
          rw [hGet] at h1
          apply evalTo_weaken h1
          simp only [pairWord_length, natToWord_one, List.length_singleton]; omega
        have hEqW := evalTo_comp (evalTo_pair hPv hLv)
          (evalTo_wordEq [pv] [sDLOut.getD 1 false])
        have hDis0 := evalTo_comp hEqW (evalTo_boolNot _)
        simp only [List.headD_cons] at hDis0
        have hBoolEq : [!(decide ([pv] = [sDLOut.getD 1 false]))] =
            [decide (pv ≠ sDLOut.getD 1 false)] := by
          cases pv <;> cases sDLOut.getD 1 false <;> rfl
        rw [hBoolEq] at hDis0
        have hDis : EvaluatesTo disagree inp [decide (pv ≠ sDLOut.getD 1 false)]
            (14200 * (K * (K * K))) := by
          apply evalTo_weaken hDis0
          simp only [pairWord_length, List.length_singleton]; omega
        exact evalTo_weaken
          (evalTo_cond_true disagree .constTrue hSimE (by simp [hsE]) hDis) (by omega)
  have hAll := evalTo_comp (evalTo_pair hSimDL hEFail) (evalTo_boolAnd sDLOut [eFailB])
  simp only [List.headD_cons] at hAll
  have hOutEq : (sDLOut.headD false && eFailB) =
      match DL.runBool w m, (decodeWordProg e).runBool w t with
      | some lv, some pv => decide (pv ≠ lv)
      | some _, none => true
      | none, _ => false := by
    cases hDLr : DL.runBool w m with
    | none => simp [sDLOut, hDLr]
    | some lv =>
        cases hEr : (decodeWordProg e).runBool w t with
        | none => simp [sDLOut, eFailB, hDLr, hEr]
        | some pv => simp [sDLOut, eFailB, hDLr, hEr]
  rw [hOutEq] at hAll
  apply evalTo_weaken (by simpa [ladnerWitSimProg, simDL, simE, lvBit, pvBit, disagree, eFail] using hAll)
  omega

/-- Polynomial step bound for `ladnerWitProg`. -/
theorem ladnerWitProg_spec (DL : WordProg) (cL m ph stg sLen : Nat)
    (hph : ph ≤ 3) (hstg : stg ≤ m) (hsLen : sLen ≤ m + 2) :
    let K := m + cL + encodeWordProg DL + 8
    EvaluatesTo (ladnerWitProg (encodeWordProg DL) cL)
      (pairWord (natToWord m) (encodeLadnerSt (ph, stg, sLen)))
      [ladnerWit DL cL m stg sLen]
      (50000 * (K * (K * K))) := by
  intro K
  have hK1 : 1 ≤ K := by omega
  have hKsq : K ≤ K * K := Nat.le_mul_self K
  have hK3 : K * K ≤ K * (K * K) := Nat.le_mul_of_pos_left _ (by omega)
  set inp := pairWord (natToWord m) (encodeLadnerSt (ph, stg, sLen))
  set w := decodeWordNat (Nat.unpair m).1
  set t := cappedPolyEval (decodePolyBound (Nat.unpair stg).2) w.length m
  have hG := ladnerWitGuardProg_spec cL m ph stg sLen K hph hstg hsLen (by omega)
  dsimp only at hG
  by_cases hC : sLen ≤ w.length ∧ w.length < m ∧ cL * (w.length + 1) ≤ Nat.log2 m ∧ t ≤ m
  · have hSim := ladnerWitSimProg_spec DL m ph stg sLen K hph hstg hsLen (by omega)
    have hEq : ladnerWit DL cL m stg sLen =
        match DL.runBool w m, (decodeWordProg (Nat.unpair stg).1).runBool w t with
        | some lv, some pv => decide (pv ≠ lv)
        | some _, none => true
        | none, _ => false := by
      unfold ladnerWit; dsimp only
      have hC' : sLen ≤ (decodeWordNat (Nat.unpair m).1).length ∧
          (decodeWordNat (Nat.unpair m).1).length < m ∧
          cL * ((decodeWordNat (Nat.unpair m).1).length + 1) ≤ Nat.log2 m ∧
          cappedPolyEval (decodePolyBound (Nat.unpair stg).2)
            (decodeWordNat (Nat.unpair m).1).length m ≤ m := hC
      simp only [hC'.1, hC'.2.1, hC'.2.2.1, hC'.2.2.2, and_self, ↓reduceIte]; rfl
    have hGT : [decide (sLen ≤ (decodeWordNat (Nat.unpair m).1).length ∧
        (decodeWordNat (Nat.unpair m).1).length < m ∧
        cL * ((decodeWordNat (Nat.unpair m).1).length + 1) ≤ Nat.log2 m ∧
        cappedPolyEval (decodePolyBound (Nat.unpair stg).2)
          (decodeWordNat (Nat.unpair m).1).length m ≤ m)].headD false = true := by
      simp only [List.headD_cons, decide_eq_true_eq]; exact hC
    rw [hEq]
    exact evalTo_weaken
      (evalTo_cond_true (ladnerWitSimProg (encodeWordProg DL)) .constFalse hG hGT hSim)
      (by omega)
  · have hEq : ladnerWit DL cL m stg sLen = false := by
      unfold ladnerWit; dsimp only
      have hC' : ¬(sLen ≤ (decodeWordNat (Nat.unpair m).1).length ∧
          (decodeWordNat (Nat.unpair m).1).length < m ∧
          cL * ((decodeWordNat (Nat.unpair m).1).length + 1) ≤ Nat.log2 m ∧
          cappedPolyEval (decodePolyBound (Nat.unpair stg).2)
            (decodeWordNat (Nat.unpair m).1).length m ≤ m) := hC
      simp only [hC', ↓reduceIte]
    have hGF : [decide (sLen ≤ (decodeWordNat (Nat.unpair m).1).length ∧
        (decodeWordNat (Nat.unpair m).1).length < m ∧
        cL * ((decodeWordNat (Nat.unpair m).1).length + 1) ≤ Nat.log2 m ∧
        cappedPolyEval (decodePolyBound (Nat.unpair stg).2)
          (decodeWordNat (Nat.unpair m).1).length m ≤ m)].headD false = false := by
      simp only [List.headD_cons, decide_eq_false_iff_not]; exact hC
    rw [hEq]
    exact evalTo_weaken
      (evalTo_cond_false (ladnerWitSimProg (encodeWordProg DL)) .constFalse hG
        hGF (evalTo_constFalse inp))
      (by omega)

/-- Step bound for `ladnerGapProg`. -/
private theorem ladnerGapProg_spec (m ph stg sLen K : Nat)
    (hph : ph ≤ 3) (hstg : stg ≤ m) (hsLen : sLen ≤ m + 2) (hK : m + 8 ≤ K) :
    EvaluatesTo ladnerGapProg (pairWord (natToWord m) (encodeLadnerSt (ph, stg, sLen)))
      (natToWord (if sLen * sLen ≤ Nat.log2 m then 1 else 0)) (400 * (K * K)) := by
  have hK1 : 1 ≤ K := by omega
  have hKsq : K ≤ K * K := Nat.le_mul_self K
  set inp := pairWord (natToWord m) (encodeLadnerSt (ph, stg, sLen))
  have hLm : (natToWord m).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
  have hLph : (natToWord ph).length ≤ 3 := le_trans (natToWord_length_le_self _) hph
  have hLstg : (natToWord stg).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
  have hLsL : (natToWord sLen).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
  have hGetM : EvaluatesTo .fst inp (natToWord m) (12 * K) :=
    evalTo_weaken (evalTo_fst _ _) (by simp only [encodeLadnerSt, pairWord_length]; omega)
  have hStSLen : EvaluatesTo (.comp .snd wpThd3) inp (natToWord sLen) (25 * K) :=
    evalTo_weaken (evalTo_comp (evalTo_snd _ _) (evalTo_thd3 _ _ _))
      (by simp only [encodeLadnerSt, pairWord_length]; omega)
  have hMul : EvaluatesTo (wpBinOp .mul (.comp .snd wpThd3) (.comp .snd wpThd3)) inp
      (natToWord (sLen * sLen)) (100 * (K * K)) := by
    have hOp := evalTo_wpBinOp_le .mul hStSLen hStSLen hK1 hLsL hLsL
    apply evalTo_weaken (by simpa [evalNatOp] using hOp); omega
  have hLmul : (natToWord (sLen * sLen)).length ≤ 2 * K := by
    have hlt : sLen * sLen < 2 ^ (2 * K) := by
      have h1 : sLen < 2 ^ K := lt_of_le_of_lt (by omega) (lt_two_pow_self K)
      have hm := Nat.mul_lt_mul_of_lt_of_lt h1 h1
      rwa [← Nat.pow_add, ← Nat.two_mul] at hm
    exact natToWord_length_le_of_lt_two_pow _ _ hlt
  have hLogM : EvaluatesTo (wpUnOp .log2 .fst) inp (natToWord (Nat.log2 m)) (50 * (K * K)) := by
    have hOp := evalTo_wpUnOp_le .log2 hGetM hK1 hLm
    apply evalTo_weaken (by simpa [evalNatOp] using hOp); omega
  have hLlogM : (natToWord (Nat.log2 m)).length ≤ 2 * K :=
    le_trans (natToWord_length_le_self _) (le_trans (Nat.log2_le_self m) (by omega))
  have h2K : 1 ≤ 2 * K := by omega
  have h4K : (2 * K) * (2 * K) = 4 * (K * K) := by ring
  have hOp := evalTo_wpBinOp_le .le hMul hLogM h2K hLmul hLlogM
  apply evalTo_weaken (by simpa [ladnerGapProg, evalNatOp] using hOp); omega

/-- Helper evaluating the 3 state-repacking `wpPair3` terms used across all 4 `ladnerStep` branches. -/
private theorem ladnerStep_pack_spec (m ph stg sLen K p0 : Nat)
    (hph : ph ≤ 3) (hstg : stg ≤ m) (hsLen : sLen ≤ m + 2) (hK : m + 8 ≤ K) (hp0 : p0 ≤ 3) :
    let inp := pairWord (natToWord m) (encodeLadnerSt (ph, stg, sLen))
    let stStg : WordProg := .comp .snd wpSnd3
    let stSLen : WordProg := .comp .snd wpThd3
    let mP1 : WordProg := wpBinOp .add .fst (.constNat 1)
    let stgP1 : WordProg := wpBinOp .add stStg (.constNat 1)
    EvaluatesTo (wpPair3 (.constNat p0) stStg mP1) inp (encodeLadnerSt (p0, stg, m + 1))
      (100 * (K * K)) ∧
    EvaluatesTo (wpPair3 (.constNat p0) stStg stSLen) inp (encodeLadnerSt (p0, stg, sLen))
      (100 * (K * K)) ∧
    EvaluatesTo (wpPair3 (.constNat p0) stgP1 mP1) inp (encodeLadnerSt (p0, stg + 1, m + 1))
      (200 * (K * K)) := by
  intro inp stStg stSLen mP1 stgP1
  have hK1 : 1 ≤ K := by omega
  have hKsq : K ≤ K * K := Nat.le_mul_self K
  have hLm : (natToWord m).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
  have hLph : (natToWord ph).length ≤ 3 := le_trans (natToWord_length_le_self _) hph
  have hLstg : (natToWord stg).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
  have hLsL : (natToWord sLen).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
  have hLmP1 : (natToWord (m + 1)).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
  have hLstgP1 : (natToWord (stg + 1)).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
  have hLp0 : (natToWord p0).length ≤ 3 := le_trans (natToWord_length_le_self _) hp0
  have hGetM : EvaluatesTo .fst inp (natToWord m) (12 * K) :=
    evalTo_weaken (evalTo_fst _ _) (by simp only [encodeLadnerSt, pairWord_length]; omega)
  have hStStg : EvaluatesTo stStg inp (natToWord stg) (25 * K) :=
    evalTo_weaken (evalTo_comp (evalTo_snd _ _) (evalTo_snd3 _ _ _))
      (by simp only [encodeLadnerSt, pairWord_length]; omega)
  have hStSLen : EvaluatesTo stSLen inp (natToWord sLen) (25 * K) :=
    evalTo_weaken (evalTo_comp (evalTo_snd _ _) (evalTo_thd3 _ _ _))
      (by simp only [encodeLadnerSt, pairWord_length]; omega)
  have hMP1 : EvaluatesTo mP1 inp (natToWord (m + 1)) (60 * (K * K)) := by
    have hOp := evalTo_wpBinOp_le .add hGetM (evalTo_constNat 1 inp) hK1 hLm
      (by simp only [natToWord_one, List.length_singleton]; omega)
    apply evalTo_weaken (by simpa [evalNatOp] using hOp); omega
  have hStgP1 : EvaluatesTo stgP1 inp (natToWord (stg + 1)) (75 * (K * K)) := by
    have hOp := evalTo_wpBinOp_le .add hStStg (evalTo_constNat 1 inp) hK1 hLstg
      (by simp only [natToWord_one, List.length_singleton]; omega)
    apply evalTo_weaken (by simpa [evalNatOp] using hOp); omega
  refine ⟨?_, ?_, ?_⟩
  · exact evalTo_weaken (evalTo_pair (evalTo_constNat p0 inp) (evalTo_pair hStStg hMP1))
      (by simp only [pairWord_length]; omega)
  · exact evalTo_weaken (evalTo_pair (evalTo_constNat p0 inp) (evalTo_pair hStStg hStSLen))
      (by simp only [pairWord_length]; omega)
  · exact evalTo_weaken (evalTo_pair (evalTo_constNat p0 inp) (evalTo_pair hStgP1 hMP1))
      (by simp only [pairWord_length]; omega)

/-- Phase-0 branch step bound for `ladnerStepBr0Prog`. -/
private theorem ladnerStepBr0Prog_spec (DL : WordProg) (cL m stg sLen : Nat)
    (hstg : stg ≤ m) (hsLen : sLen ≤ m + 2) :
    let K := m + cL + encodeWordProg DL + 8
    EvaluatesTo (ladnerStepBr0Prog (encodeWordProg DL) cL)
      (pairWord (natToWord m) (encodeLadnerSt (0, stg, sLen)))
      (encodeLadnerSt (ladnerStep DL cL m 0 stg sLen))
      (51000 * (K * (K * K))) := by
  intro K
  have hK1 : 1 ≤ K := by omega
  have hKsq : K ≤ K * K := Nat.le_mul_self K
  have hK3 : K * K ≤ K * (K * K) := Nat.le_mul_of_pos_left _ (by omega)
  have hWitOk : EvaluatesTo (ladnerWitProg (encodeWordProg DL) cL)
      (pairWord (natToWord m) (encodeLadnerSt (0, stg, sLen)))
      [ladnerWit DL cL m stg sLen] (50000 * (K * (K * K))) :=
    ladnerWitProg_spec DL cL m 0 stg sLen (by omega) hstg hsLen
  let stStg : WordProg := .comp .snd wpSnd3
  let stSLen : WordProg := .comp .snd wpThd3
  let mP1 : WordProg := wpBinOp .add .fst (.constNat 1)
  cases hW : ladnerWit DL cL m stg sLen with
  | true =>
      simp only [ladnerStep, ↓reduceIte, hW]
      have hP := (ladnerStep_pack_spec m 0 stg sLen K 1 (by omega) hstg hsLen (by omega) (by omega)).1
      exact evalTo_weaken
        (evalTo_cond_true (wpPair3 (.constNat 1) stStg mP1) (wpPair3 (.constNat 0) stStg stSLen)
          hWitOk (by simp [hW]) hP) (by omega)
  | false =>
      simp only [ladnerStep, ↓reduceIte, hW]
      have hP := (ladnerStep_pack_spec m 0 stg sLen K 0 (by omega) hstg hsLen (by omega) (by omega)).2.1
      exact evalTo_weaken
        (evalTo_cond_false (wpPair3 (.constNat 1) stStg mP1) (wpPair3 (.constNat 0) stStg stSLen)
          hWitOk (by simp [hW]) hP) (by omega)

/-- Phase-2 branch step bound for `ladnerStepBr2Prog`. -/
private theorem ladnerStepBr2Prog_spec (DL : WordProg) (cL m stg sLen : Nat)
    (hstg : stg ≤ m) (hsLen : sLen ≤ m + 2) :
    let K := m + cL + encodeWordProg DL + 8
    EvaluatesTo (ladnerStepBr2Prog (encodeWordProg DL) cL)
      (pairWord (natToWord m) (encodeLadnerSt (2, stg, sLen)))
      (encodeLadnerSt (ladnerStep DL cL m 2 stg sLen))
      (51000 * (K * (K * K))) := by
  intro K
  have hK1 : 1 ≤ K := by omega
  have hKsq : K ≤ K * K := Nat.le_mul_self K
  have hK3 : K * K ≤ K * (K * K) := Nat.le_mul_of_pos_left _ (by omega)
  have hWitOk : EvaluatesTo (ladnerWitProg (encodeWordProg DL) cL)
      (pairWord (natToWord m) (encodeLadnerSt (2, stg, sLen)))
      [ladnerWit DL cL m stg sLen] (50000 * (K * (K * K))) :=
    ladnerWitProg_spec DL cL m 2 stg sLen (by omega) hstg hsLen
  let stStg : WordProg := .comp .snd wpSnd3
  let stSLen : WordProg := .comp .snd wpThd3
  let mP1 : WordProg := wpBinOp .add .fst (.constNat 1)
  let stgP1 : WordProg := wpBinOp .add stStg (.constNat 1)
  cases hW : ladnerWit DL cL m stg sLen with
  | true =>
      simp only [ladnerStep, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
        ↓reduceIte, hW]
      have hP := (ladnerStep_pack_spec m 2 stg sLen K 3 (by omega) hstg hsLen (by omega) (by omega)).2.2
      exact evalTo_weaken
        (evalTo_cond_true (wpPair3 (.constNat 3) stgP1 mP1) (wpPair3 (.constNat 2) stStg stSLen)
          hWitOk (by simp [hW]) hP) (by omega)
  | false =>
      simp only [ladnerStep, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
        ↓reduceIte, hW]
      have hP := (ladnerStep_pack_spec m 2 stg sLen K 2 (by omega) hstg hsLen (by omega) (by omega)).2.1
      exact evalTo_weaken
        (evalTo_cond_false (wpPair3 (.constNat 3) stgP1 mP1) (wpPair3 (.constNat 2) stStg stSLen)
          hWitOk (by simp [hW]) hP) (by omega)

/-- Polynomial step bound for `ladnerStepProg`. -/
theorem ladnerStepProg_spec (DL : WordProg) (cL m : Nat) (st : Nat × Nat × Nat)
    (hph : st.1 ≤ 3) (hstg : st.2.1 ≤ m) (hsLen : st.2.2 ≤ m + 2) :
    let K := m + cL + encodeWordProg DL + 8
    EvaluatesTo (ladnerStepProg (encodeWordProg DL) cL)
      (pairWord (natToWord m) (encodeLadnerSt st))
      (encodeLadnerSt (ladnerStep DL cL m st.1 st.2.1 st.2.2))
      (60000 * (K * (K * K))) := by
  rcases st with ⟨ph, stg, sLen⟩
  dsimp only at hph hstg hsLen ⊢
  set K := m + cL + encodeWordProg DL + 8
  set eDL := encodeWordProg DL
  have hK1 : 1 ≤ K := by omega
  have hKsq : K ≤ K * K := Nat.le_mul_self K
  have hK3 : K * K ≤ K * (K * K) := Nat.le_mul_of_pos_left _ (by omega)
  set inp := pairWord (natToWord m) (encodeLadnerSt (ph, stg, sLen))
  have hLm : (natToWord m).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
  have hLph : (natToWord ph).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
  have hLstg : (natToWord stg).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
  have hLsL : (natToWord sLen).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
  let stPh : WordProg := .comp .snd wpFst3
  let stStg : WordProg := .comp .snd wpSnd3
  let stSLen : WordProg := .comp .snd wpThd3
  let mP1 : WordProg := wpBinOp .add .fst (.constNat 1)
  have hStPh : EvaluatesTo stPh inp (natToWord ph) (25 * K) :=
    evalTo_weaken (evalTo_comp (evalTo_snd _ _) (evalTo_fst _ _))
      (by simp only [encodeLadnerSt, pairWord_length]; omega)
  have hEq0 : EvaluatesTo (wpBinOp .eq stPh (.constNat 0)) inp
      (natToWord (if ph = 0 then 1 else 0)) (80 * (K * K)) := by
    have hOp := evalTo_wpBinOp_le .eq hStPh (evalTo_constNat 0 inp) hK1 hLph
      (by simp only [natToWord_zero, List.length_nil]; omega)
    apply evalTo_weaken (by simpa [evalNatOp] using hOp); omega
  have hEq1 : EvaluatesTo (wpBinOp .eq stPh (.constNat 1)) inp
      (natToWord (if ph = 1 then 1 else 0)) (80 * (K * K)) := by
    have hOp := evalTo_wpBinOp_le .eq hStPh (evalTo_constNat 1 inp) hK1 hLph
      (by simp only [natToWord_one, List.length_singleton]; omega)
    apply evalTo_weaken (by simpa [evalNatOp] using hOp); omega
  have hEq2 : EvaluatesTo (wpBinOp .eq stPh (.constNat 2)) inp
      (natToWord (if ph = 2 then 1 else 0)) (80 * (K * K)) := by
    have hL2 : (natToWord 2).length ≤ 2 := natToWord_length_le_self 2
    have hOp := evalTo_wpBinOp_le .eq hStPh (evalTo_constNat 2 inp) hK1 hLph (by omega)
    apply evalTo_weaken (by simpa [evalNatOp] using hOp); omega
  have hGapOk := ladnerGapProg_spec m ph stg sLen K hph hstg hsLen (by omega)
  let tail2 : WordProg :=
    .cond (wpBinOp .eq stPh (.constNat 2)) (ladnerStepBr2Prog eDL cL) ladnerStepBr3Prog
  let tail1 : WordProg := .cond (wpBinOp .eq stPh (.constNat 1)) ladnerStepBr1Prog tail2
  rcases (by omega : ph = 0 ∨ ph = 1 ∨ ph = 2 ∨ ph = 3) with rfl | rfl | rfl | rfl
  · have hBr : EvaluatesTo (ladnerStepBr0Prog eDL cL) inp
        (encodeLadnerSt (ladnerStep DL cL m 0 stg sLen)) (51000 * (K * (K * K))) :=
      ladnerStepBr0Prog_spec DL cL m stg sLen hstg hsLen
    exact evalTo_weaken
      (evalTo_cond_true (ladnerStepBr0Prog eDL cL) tail1 hEq0 (by simp [natToWord_one]) hBr)
      (by omega)
  · have hBr : EvaluatesTo ladnerStepBr1Prog inp
        (encodeLadnerSt (ladnerStep DL cL m 1 stg sLen)) (1000 * (K * K)) := by
      by_cases hG : sLen * sLen ≤ Nat.log2 m
      · simp only [ladnerStep, show (1 : Nat) ≠ 0 by omega, ↓reduceIte, hG]
        have hP := (ladnerStep_pack_spec m 1 stg sLen K 2 (by omega) hstg hsLen (by omega) (by omega)).1
        exact evalTo_weaken
          (evalTo_cond_true (wpPair3 (.constNat 2) stStg mP1) (wpPair3 (.constNat 1) stStg stSLen)
            hGapOk (by simp [hG, natToWord_one]) hP) (by omega)
      · simp only [ladnerStep, show (1 : Nat) ≠ 0 by omega, ↓reduceIte, hG]
        have hP := (ladnerStep_pack_spec m 1 stg sLen K 1 (by omega) hstg hsLen (by omega) (by omega)).2.1
        exact evalTo_weaken
          (evalTo_cond_false (wpPair3 (.constNat 2) stStg mP1) (wpPair3 (.constNat 1) stStg stSLen)
            hGapOk (by simp [hG, natToWord_zero]) hP) (by omega)
    have hC1 := evalTo_cond_true ladnerStepBr1Prog tail2 hEq1 (by simp [natToWord_one]) hBr
    exact evalTo_weaken
      (evalTo_cond_false (ladnerStepBr0Prog eDL cL) tail1 hEq0 (by simp [natToWord_zero]) hC1)
      (by omega)
  · have hBr : EvaluatesTo (ladnerStepBr2Prog eDL cL) inp
        (encodeLadnerSt (ladnerStep DL cL m 2 stg sLen)) (51000 * (K * (K * K))) :=
      ladnerStepBr2Prog_spec DL cL m stg sLen hstg hsLen
    have hC2 := evalTo_cond_true (ladnerStepBr2Prog eDL cL) ladnerStepBr3Prog hEq2
      (by simp [natToWord_one]) hBr
    have hC1 := evalTo_cond_false ladnerStepBr1Prog tail2 hEq1 (by simp [natToWord_zero]) hC2
    exact evalTo_weaken
      (evalTo_cond_false (ladnerStepBr0Prog eDL cL) tail1 hEq0 (by simp [natToWord_zero]) hC1)
      (by omega)
  · have hBr : EvaluatesTo ladnerStepBr3Prog inp
        (encodeLadnerSt (ladnerStep DL cL m 3 stg sLen)) (1000 * (K * K)) := by
      by_cases hG : sLen * sLen ≤ Nat.log2 m
      · simp only [ladnerStep, show (3 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 1 by omega,
          show (3 : Nat) ≠ 2 by omega, ↓reduceIte, hG]
        have hP := (ladnerStep_pack_spec m 3 stg sLen K 0 (by omega) hstg hsLen (by omega) (by omega)).1
        exact evalTo_weaken
          (evalTo_cond_true (wpPair3 (.constNat 0) stStg mP1) (wpPair3 (.constNat 3) stStg stSLen)
            hGapOk (by simp [hG, natToWord_one]) hP) (by omega)
      · simp only [ladnerStep, show (3 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 1 by omega,
          show (3 : Nat) ≠ 2 by omega, ↓reduceIte, hG]
        have hP := (ladnerStep_pack_spec m 3 stg sLen K 3 (by omega) hstg hsLen (by omega) (by omega)).2.1
        exact evalTo_weaken
          (evalTo_cond_false (wpPair3 (.constNat 0) stStg mP1) (wpPair3 (.constNat 3) stStg stSLen)
            hGapOk (by simp [hG, natToWord_zero]) hP) (by omega)
    have hC2 := evalTo_cond_false (ladnerStepBr2Prog eDL cL) ladnerStepBr3Prog hEq2
      (by simp [natToWord_zero]) hBr
    have hC1 := evalTo_cond_false ladnerStepBr1Prog tail2 hEq1 (by simp [natToWord_zero]) hC2
    exact evalTo_weaken
      (evalTo_cond_false (ladnerStepBr0Prog eDL cL) tail1 hEq0 (by simp [natToWord_zero]) hC1)
      (by omega)

/-- Pure state-transition fold helper for `ladnerStateProg_spec`. -/
private def ladnerStateF (DL : WordProg) (cL : Nat) : Nat → Word → Word :=
  fun j _ => encodeLadnerSt (ladnerState DL cL (j + 1))

/-- Exact polynomial step bound for `ladnerStateProg`. -/
theorem ladnerStateProg_spec (DL : WordProg) (cL m : Nat) :
    let K := m + cL + encodeWordProg DL + 8
    EvaluatesTo (ladnerStateProg (encodeWordProg DL) cL) (natToWord m)
      (encodeLadnerSt (ladnerState DL cL m)) (70000 * (K * (K * (K * K)))) := by
  intro K
  set eDL := encodeWordProg DL
  have hK1 : 1 ≤ K := by omega
  have hKsq : K ≤ K * K := Nat.le_mul_self K
  have hK3 : K * K ≤ K * (K * K) := Nat.le_mul_of_pos_left _ (by omega)
  have hK4 : K * (K * K) ≤ K * (K * (K * K)) := Nat.le_mul_of_pos_left _ (by omega)
  have hFold : ∀ k : Nat,
      foldIdx (ladnerStateF DL cL) 0 k (encodeLadnerSt (3, 0, 2)) =
        encodeLadnerSt (ladnerState DL cL k) := by
    intro k
    cases k with
    | zero => simp [foldIdx, ladnerState]
    | succ k => rw [foldIdx_succ_right]; simp [ladnerStateF]
  have hInitSt : EvaluatesTo (wpPair3 (.constNat 3) (.constNat 0) (.constNat 2))
      (natToWord m) (encodeLadnerSt (3, 0, 2)) 40 := by
    have h1 := evalTo_pair (evalTo_constNat 3 (natToWord m))
      (evalTo_pair (evalTo_constNat 0 (natToWord m)) (evalTo_constNat 2 (natToWord m)))
    apply evalTo_weaken (by simpa [wpPair3, encodeLadnerSt] using h1)
    have hL3 : (natToWord 3).length ≤ 3 := natToWord_length_le_self 3
    have hL2 : (natToWord 2).length ≤ 2 := natToWord_length_le_self 2
    omega
  have hPairIn : EvaluatesTo (.pair .id (wpPair3 (.constNat 3) (.constNat 0) (.constNat 2)))
      (natToWord m) (pairWord (natToWord m) (encodeLadnerSt (3, 0, 2))) (5 * K + 60) := by
    have h1 := evalTo_pair (evalTo_id (natToWord m)) hInitSt
    apply evalTo_weaken h1
    have hLm : (natToWord m).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
    have hL3 : (natToWord 3).length ≤ 3 := natToWord_length_le_self 3
    have hL2 : (natToWord 2).length ≤ 2 := natToWord_length_le_self 2
    simp only [encodeLadnerSt, pairWord_length, natToWord_zero, List.length_nil]; omega
  have hLoop := evalTo_loop_foldIdx (ladnerStepProg eDL cL) (ladnerStateF DL cL) m
    (60000 * (K * (K * K))) (encodeLadnerSt (3, 0, 2)) (fun j s hj hs => by
      rw [hFold j] at hs; subst hs
      have hB := ladnerState_bounds DL cL j
      dsimp only at hB
      set st := ladnerState DL cL j
      have hStep := ladnerStepProg_spec DL cL j st hB.1 hB.2.1 hB.2.2.2
      have hEqSt : encodeLadnerSt (ladnerStep DL cL j st.1 st.2.1 st.2.2) =
          ladnerStateF DL cL j (encodeLadnerSt st) := rfl
      rw [hEqSt] at hStep
      apply evalTo_weaken hStep
      set Kj := j + cL + eDL + 8
      have hLeK : Kj ≤ K := by omega
      have hSq : Kj * Kj ≤ K * K := Nat.mul_le_mul hLeK hLeK
      have hCube : Kj * (Kj * Kj) ≤ K * (K * K) := Nat.mul_le_mul hLeK hSq
      exact Nat.mul_le_mul_left 60000 hCube)
  rw [hFold m] at hLoop
  have hCmp := evalTo_comp hPairIn hLoop
  have hMulM : m * (60000 * (K * (K * K)) + 1) ≤ 65000 * (K * (K * (K * K))) := by
    have hmK : m ≤ K := by omega
    have hK4ge : K ≤ K * (K * (K * K)) := le_trans (le_trans hKsq hK3) hK4
    have h1 : m * (60000 * (K * (K * K))) ≤ K * (60000 * (K * (K * K))) :=
      Nat.mul_le_mul_right _ hmK
    have h2 : K * (60000 * (K * (K * K))) = 60000 * (K * (K * (K * K))) := by ring
    have h3 : m * (60000 * (K * (K * K)) + 1) = m * (60000 * (K * (K * K))) + m := by ring
    rw [h3]
    have h4 : m * (60000 * (K * (K * K))) + m ≤
        60000 * (K * (K * (K * K))) + K * (K * (K * K)) :=
      Nat.add_le_add (le_trans h1 (le_of_eq h2)) (le_trans hmK hK4ge)
    have h5 : 60000 * (K * (K * (K * K))) + K * (K * (K * K)) ≤
        65000 * (K * (K * (K * K))) := by
      have hEq : 60000 * (K * (K * (K * K))) + K * (K * (K * K)) =
          60001 * (K * (K * (K * K))) := by ring
      rw [hEq]; exact Nat.mul_le_mul_right _ (by decide)
    exact le_trans h4 h5
  have hL3 : (natToWord 3).length ≤ 3 := natToWord_length_le_self 3
  have hL2 : (natToWord 2).length ≤ 2 := natToWord_length_le_self 2
  have hLinit : (encodeLadnerSt (3, 0, 2)).length ≤ 20 := by
    simp only [encodeLadnerSt, pairWord_length, natToWord_zero, List.length_nil]; omega
  have hK4ge : K ≤ K * (K * (K * K)) := le_trans (le_trans hKsq hK3) hK4
  have hK4ge1 : 1 ≤ K * (K * (K * K)) := le_trans hK1 hK4ge
  have hBnd : 5 * K + 60 + (m * (60000 * (K * (K * K)) + 1) +
      (encodeLadnerSt (3, 0, 2)).length + 2) + 1 ≤ 70000 * (K * (K * (K * K))) := by
    have hSmall : 5 * K + 60 + ((encodeLadnerSt (3, 0, 2)).length + 2) + 1 ≤
        100 * (K * (K * (K * K))) := by
      have h1 : 5 * K + 60 + ((encodeLadnerSt (3, 0, 2)).length + 2) + 1 ≤ 5 * K + 85 := by omega
      have h2 : 5 * K + 85 ≤ 100 * K := by omega
      have h3 : 100 * K ≤ 100 * (K * (K * (K * K))) := Nat.mul_le_mul_left 100 hK4ge
      exact le_trans (le_trans h1 h2) h3
    have h651 : 65000 * (K * (K * (K * K))) + 100 * (K * (K * (K * K))) ≤
        70000 * (K * (K * (K * K))) := by
      have hEq : 65000 * (K * (K * (K * K))) + 100 * (K * (K * (K * K))) =
          65100 * (K * (K * (K * K))) := by ring
      rw [hEq]; exact Nat.mul_le_mul_right _ (by decide)
    have hRearr : 5 * K + 60 + (m * (60000 * (K * (K * K)) + 1) +
        (encodeLadnerSt (3, 0, 2)).length + 2) + 1 =
        m * (60000 * (K * (K * K)) + 1) +
        (5 * K + 60 + ((encodeLadnerSt (3, 0, 2)).length + 2) + 1) := by ring
    rw [hRearr]
    exact le_trans (Nat.add_le_add hMulM hSmall) h651
  exact evalTo_weaken hCmp hBnd

/-- Polynomial-time bound for `ladnerMaskAProg` in `PolyBound.eval m` form. -/
theorem ladnerMaskAProg_spec (DL : WordProg) (cL m : Nat) :
    EvaluatesTo (ladnerMaskAProg (encodeWordProg DL) cL) (natToWord m) [ladnerMaskA DL cL m]
      ((PolyBound.mk (80000 * (cL + encodeWordProg DL + 8) ^ 4) 4).eval m) := by
  set eDL := encodeWordProg DL
  set K := m + cL + eDL + 8
  have hK1 : 1 ≤ K := by omega
  have hKsq : K ≤ K * K := Nat.le_mul_self K
  have hK3 : K * K ≤ K * (K * K) := Nat.le_mul_of_pos_left _ (by omega)
  have hK4 : K * (K * K) ≤ K * (K * (K * K)) := Nat.le_mul_of_pos_left _ (by omega)
  have hSt : EvaluatesTo (ladnerStateProg eDL cL) (natToWord m)
      (encodeLadnerSt (ladnerState DL cL m)) (70000 * (K * (K * (K * K)))) :=
    ladnerStateProg_spec DL cL m
  have hB := ladnerState_bounds DL cL m
  dsimp only at hB
  set st := ladnerState DL cL m
  have hLph : (natToWord st.1).length ≤ 3 := le_trans (natToWord_length_le_self _) hB.1
  have hLstg : (natToWord st.2.1).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
  have hLsL : (natToWord st.2.2).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
  have hPh : EvaluatesTo (.comp (ladnerStateProg eDL cL) wpFst3) (natToWord m) (natToWord st.1)
      (70100 * (K * (K * (K * K)))) := by
    apply evalTo_weaken (evalTo_comp hSt (evalTo_fst _ _))
    simp only [pairWord_length]; omega
  have hEq : EvaluatesTo (wpBinOp .eq (.comp (ladnerStateProg eDL cL) wpFst3) (.constNat 0))
      (natToWord m) (natToWord (if st.1 = 0 then 1 else 0)) (70200 * (K * (K * (K * K)))) := by
    have hOp := evalTo_wpBinOp_le .eq hPh (evalTo_constNat 0 _) hK1 (by omega)
      (by simp only [natToWord_zero, List.length_nil]; omega)
    apply evalTo_weaken (by simpa [evalNatOp] using hOp); omega
  have hNN := evalTo_comp hEq (evalTo_comp (evalTo_boolNot _) (evalTo_boolNot _))
  simp only [List.headD_cons] at hNN
  have hOutEq : [!(!(natToWord (if st.1 = 0 then 1 else 0)).headD false)] =
      [ladnerMaskA DL cL m] := by
    unfold ladnerMaskA
    by_cases h0 : (ladnerState DL cL m).1 = 0 <;> simp [st, h0, natToWord_one, natToWord_zero]
  rw [hOutEq] at hNN
  apply evalTo_weaken (by simpa [ladnerMaskAProg] using hNN)
  set C0 := cL + eDL + 8
  have hKle : K ≤ C0 * (m + 1) := by
    have : C0 * (m + 1) = C0 * m + C0 := by ring
    have h1 : m ≤ C0 * m := Nat.le_mul_of_pos_left m (by omega)
    omega
  have hK4le : K * (K * (K * K)) ≤ C0 ^ 4 * (m + 1) ^ 4 := by
    have hPowEq : K * (K * (K * K)) = K ^ 4 := by ring
    rw [hPowEq]
    calc K ^ 4 ≤ (C0 * (m + 1)) ^ 4 := Nat.pow_le_pow_left hKle 4
      _ = C0 ^ 4 * (m + 1) ^ 4 := Nat.mul_pow C0 (m + 1) 4
  have h80 : 75000 * (K * (K * (K * K))) ≤ 80000 * C0 ^ 4 * (m + 1) ^ 4 := by
    have h1 : 80000 * (K * (K * (K * K))) ≤ 80000 * (C0 ^ 4 * (m + 1) ^ 4) :=
      Nat.mul_le_mul_left 80000 hK4le
    have h2 : 80000 * (C0 ^ 4 * (m + 1) ^ 4) = 80000 * C0 ^ 4 * (m + 1) ^ 4 := by ring
    omega
  have h75 : 70200 * (K * (K * (K * K))) + (2 + 2 + 1) + 1 ≤ 75000 * (K * (K * (K * K))) := by omega
  have hEvalEq : (PolyBound.mk (80000 * (cL + eDL + 8) ^ 4) 4).eval m =
      80000 * C0 ^ 4 * (m + 1) ^ 4 := rfl
  rw [hEvalEq]; exact le_trans h75 h80

/-- Polynomial-time bound for `ladnerMaskBProg` in `PolyBound.eval m` form. -/
theorem ladnerMaskBProg_spec (DL : WordProg) (cL m : Nat) :
    EvaluatesTo (ladnerMaskBProg (encodeWordProg DL) cL) (natToWord m) [ladnerMaskB DL cL m]
      ((PolyBound.mk (80000 * (cL + encodeWordProg DL + 8) ^ 4) 4).eval m) := by
  set eDL := encodeWordProg DL
  set K := m + cL + eDL + 8
  have hK1 : 1 ≤ K := by omega
  have hKsq : K ≤ K * K := Nat.le_mul_self K
  have hK3 : K * K ≤ K * (K * K) := Nat.le_mul_of_pos_left _ (by omega)
  have hK4 : K * (K * K) ≤ K * (K * (K * K)) := Nat.le_mul_of_pos_left _ (by omega)
  have hSt : EvaluatesTo (ladnerStateProg eDL cL) (natToWord m)
      (encodeLadnerSt (ladnerState DL cL m)) (70000 * (K * (K * (K * K)))) :=
    ladnerStateProg_spec DL cL m
  have hB := ladnerState_bounds DL cL m
  dsimp only at hB
  set st := ladnerState DL cL m
  have hLph : (natToWord st.1).length ≤ 3 := le_trans (natToWord_length_le_self _) hB.1
  have hLstg : (natToWord st.2.1).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
  have hLsL : (natToWord st.2.2).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
  have hPh : EvaluatesTo (.comp (ladnerStateProg eDL cL) wpFst3) (natToWord m) (natToWord st.1)
      (70100 * (K * (K * (K * K)))) := by
    apply evalTo_weaken (evalTo_comp hSt (evalTo_fst _ _))
    simp only [pairWord_length]; omega
  have hEq : EvaluatesTo (wpBinOp .eq (.comp (ladnerStateProg eDL cL) wpFst3) (.constNat 2))
      (natToWord m) (natToWord (if st.1 = 2 then 1 else 0)) (70200 * (K * (K * (K * K)))) := by
    have hL2 : (natToWord 2).length ≤ 2 := natToWord_length_le_self 2
    have hOp := evalTo_wpBinOp_le .eq hPh (evalTo_constNat 2 _) hK1 (by omega) (by omega)
    apply evalTo_weaken (by simpa [evalNatOp] using hOp); omega
  have hNN := evalTo_comp hEq (evalTo_comp (evalTo_boolNot _) (evalTo_boolNot _))
  simp only [List.headD_cons] at hNN
  have hOutEq : [!(!(natToWord (if st.1 = 2 then 1 else 0)).headD false)] =
      [ladnerMaskB DL cL m] := by
    unfold ladnerMaskB
    by_cases h2 : (ladnerState DL cL m).1 = 2 <;> simp [st, h2, natToWord_one, natToWord_zero]
  rw [hOutEq] at hNN
  apply evalTo_weaken (by simpa [ladnerMaskBProg] using hNN)
  set C0 := cL + eDL + 8
  have hKle : K ≤ C0 * (m + 1) := by
    have : C0 * (m + 1) = C0 * m + C0 := by ring
    have h1 : m ≤ C0 * m := Nat.le_mul_of_pos_left m (by omega)
    omega
  have hK4le : K * (K * (K * K)) ≤ C0 ^ 4 * (m + 1) ^ 4 := by
    have hPowEq : K * (K * (K * K)) = K ^ 4 := by ring
    rw [hPowEq]
    calc K ^ 4 ≤ (C0 * (m + 1)) ^ 4 := Nat.pow_le_pow_left hKle 4
      _ = C0 ^ 4 * (m + 1) ^ 4 := Nat.mul_pow C0 (m + 1) 4
  have h80 : 75000 * (K * (K * (K * K))) ≤ 80000 * C0 ^ 4 * (m + 1) ^ 4 := by
    have h1 : 80000 * (K * (K * (K * K))) ≤ 80000 * (C0 ^ 4 * (m + 1) ^ 4) :=
      Nat.mul_le_mul_left 80000 hK4le
    have h2 : 80000 * (C0 ^ 4 * (m + 1) ^ 4) = 80000 * C0 ^ 4 * (m + 1) ^ 4 := by ring
    omega
  have h75 : 70200 * (K * (K * (K * K))) + (2 + 2 + 1) + 1 ≤ 75000 * (K * (K * (K * K))) := by omega
  have hEvalEq : (PolyBound.mk (80000 * (cL + eDL + 8) ^ 4) 4).eval m =
      80000 * C0 ^ 4 * (m + 1) ^ 4 := rfl
  rw [hEvalEq]; exact le_trans h75 h80

/-- The length mask `ladnerMaskA` is decidable in polynomial time (`InP`). -/
theorem ladnerMaskA_inP (DL : WordProg) (cL : Nat) :
    InP (fun x : Word => ladnerMaskA DL cL x.length) := by
  let bM := PolyBound.mk (80000 * (cL + encodeWordProg DL + 8) ^ 4) 4
  refine ⟨.comp .lenBin (ladnerMaskAProg (encodeWordProg DL) cL),
    PolyBound.add bM (PolyBound.mk 2 1), fun x => ?_⟩
  have hEv := evalTo_comp (evalTo_lenBin x) (ladnerMaskAProg_spec DL cL x.length)
  have hA := PolyBound.eval_add_le bM (PolyBound.mk 2 1) x.length
  simp only [PolyBound.eval_mk_one, bM] at hA ⊢
  exact evalTo_runBool (evalTo_weaken hEv (by omega))

/-- The length mask `ladnerMaskB` is decidable in polynomial time (`InP`). -/
theorem ladnerMaskB_inP (DL : WordProg) (cL : Nat) :
    InP (fun x : Word => ladnerMaskB DL cL x.length) := by
  let bM := PolyBound.mk (80000 * (cL + encodeWordProg DL + 8) ^ 4) 4
  refine ⟨.comp .lenBin (ladnerMaskBProg (encodeWordProg DL) cL),
    PolyBound.add bM (PolyBound.mk 2 1), fun x => ?_⟩
  have hEv := evalTo_comp (evalTo_lenBin x) (ladnerMaskBProg_spec DL cL x.length)
  have hA := PolyBound.eval_add_le bM (PolyBound.mk 2 1) x.length
  simp only [PolyBound.eval_mk_one, bM] at hA ⊢
  exact evalTo_runBool (evalTo_weaken hEv (by omega))

/-- Intersecting a `2 ^ (cL * (|x| + 1))`-evaluatable language with a polynomial-time length mask
remains `2 ^ (c' * (|x| + 1))`-evaluatable. -/
private theorem evalTo_inter_polyMask_exp {L : Lang} {DL PM : WordProg} {cL : Nat}
    {mask : Nat → Bool} {bM : PolyBound}
    (hDL : ∀ x : Word, EvaluatesTo DL x [L x] (2 ^ (cL * (x.length + 1))))
    (hPM : ∀ m : Nat, EvaluatesTo PM (natToWord m) [mask m] (bM.eval m)) :
    ∃ (DA : WordProg) (cA : Nat), ∀ x : Word,
      EvaluatesTo DA x [L x && mask x.length] (2 ^ (cA * (x.length + 1))) := by
  let DA : WordProg := .comp (.pair DL (.comp .lenBin PM)) .boolAnd
  let cA : Nat := cL + bM.coeff + bM.deg + 12
  refine ⟨DA, cA, fun x => ?_⟩
  set n := x.length
  have h1 := evalTo_comp (evalTo_pair (hDL x) (evalTo_comp (evalTo_lenBin x) (hPM n)))
    (evalTo_boolAnd [L x] [mask n])
  apply evalTo_weaken (by simpa [DA] using h1)
  have hBM : bM.eval n ≤ 2 ^ ((bM.coeff + bM.deg + 1) * (n + 1)) := by
    simp only [PolyBound.eval]
    have ha : bM.coeff ≤ 2 ^ (bM.coeff * (n + 1)) :=
      le_trans (Nat.le_of_lt (lt_two_pow_self bM.coeff))
        (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega)))
    have hb : (n + 1) ^ bM.deg ≤ 2 ^ (bM.deg * (n + 1)) := by
      calc (n + 1) ^ bM.deg
          ≤ (2 ^ (n + 1)) ^ bM.deg :=
            Nat.pow_le_pow_left (Nat.le_of_lt (lt_two_pow_self (n + 1))) _
        _ = 2 ^ ((n + 1) * bM.deg) := (Nat.pow_mul 2 _ _).symm
        _ = 2 ^ (bM.deg * (n + 1)) := by rw [Nat.mul_comm]
    calc bM.coeff * (n + 1) ^ bM.deg
        ≤ 2 ^ (bM.coeff * (n + 1)) * 2 ^ (bM.deg * (n + 1)) := Nat.mul_le_mul ha hb
      _ = 2 ^ (bM.coeff * (n + 1) + bM.deg * (n + 1)) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ ((bM.coeff + bM.deg + 1) * (n + 1)) := by
          have : bM.coeff * (n + 1) + bM.deg * (n + 1) ≤ (bM.coeff + bM.deg + 1) * (n + 1) := by
            have hEq : (bM.coeff + bM.deg + 1) * (n + 1) =
                bM.coeff * (n + 1) + bM.deg * (n + 1) + (n + 1) := by ring
            omega
          exact Nat.pow_le_pow_right (by omega) this
  have hN : n + 20 ≤ 2 ^ (6 * (n + 1)) := by
    have h20 : 20 ≤ 2 ^ 5 := by decide
    have hN2 : n + 1 ≤ 2 ^ (n + 1) := Nat.le_of_lt (lt_two_pow_self (n + 1))
    have h6 : 2 ^ 5 + 2 ^ (n + 1) ≤ 2 ^ (6 * (n + 1)) := by
      have h1a : 2 ^ 5 ≤ 2 ^ (5 * (n + 1)) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h1b : 2 ^ (n + 1) ≤ 2 ^ (5 * (n + 1)) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hEq : 2 ^ (5 * (n + 1)) + 2 ^ (5 * (n + 1)) = 2 ^ (5 * (n + 1) + 1) := by
        rw [Nat.pow_succ]; omega
      have h1c : 2 ^ (5 * (n + 1) + 1) ≤ 2 ^ (6 * (n + 1)) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    omega
  have hS1 : 2 ^ (cL * (n + 1)) ≤ 2 ^ ((cA - 2) * (n + 1)) :=
    Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right (n + 1) (by simp only [cA]; omega))
  have hS2 : bM.eval n ≤ 2 ^ ((cA - 3) * (n + 1)) :=
    le_trans hBM (Nat.pow_le_pow_right (by omega)
      (Nat.mul_le_mul_right (n + 1) (by simp only [cA]; omega)))
  have hS3 : n + 20 ≤ 2 ^ ((cA - 3) * (n + 1)) :=
    le_trans hN (Nat.pow_le_pow_right (by omega)
      (Nat.mul_le_mul_right (n + 1) (by simp only [cA]; omega)))
  have hD1 : 2 ^ ((cA - 3) * (n + 1)) + 2 ^ ((cA - 3) * (n + 1)) ≤ 2 ^ ((cA - 2) * (n + 1)) := by
    have hEq : 2 ^ ((cA - 3) * (n + 1)) + 2 ^ ((cA - 3) * (n + 1)) =
        2 ^ ((cA - 3) * (n + 1) + 1) := by rw [Nat.pow_succ]; omega
    have hExp : (cA - 3) * (n + 1) + 1 ≤ (cA - 2) * (n + 1) := by
      have hc : cA - 2 = (cA - 3) + 1 := by simp only [cA]; omega
      have : (cA - 2) * (n + 1) = (cA - 3) * (n + 1) + (n + 1) := by
        conv_lhs => rw [hc, Nat.add_mul, Nat.one_mul]
      omega
    rw [hEq]; exact Nat.pow_le_pow_right (by omega) hExp
  have hD2 : 2 ^ ((cA - 2) * (n + 1)) + 2 ^ ((cA - 2) * (n + 1)) ≤ 2 ^ (cA * (n + 1)) := by
    have hEq : 2 ^ ((cA - 2) * (n + 1)) + 2 ^ ((cA - 2) * (n + 1)) =
        2 ^ ((cA - 2) * (n + 1) + 1) := by rw [Nat.pow_succ]; omega
    have hExp : (cA - 2) * (n + 1) + 1 ≤ cA * (n + 1) := by
      have hc : cA = (cA - 2) + 2 := by simp only [cA]; omega
      have : cA * (n + 1) = (cA - 2) * (n + 1) + 2 * (n + 1) := by
        conv_lhs => rw [hc, Nat.add_mul]
      omega
    rw [hEq]; exact Nat.pow_le_pow_right (by omega) hExp
  dsimp only [n] at hS1 hS2 hS3 hD1 hD2 ⊢
  omega

/-- `(ladnerLangA L DL cL, ladnerLangB L DL cL)` satisfies `PolyTimeGap`. -/
theorem ladnerLangA_ladnerLangB_polyTimeGap (L : Lang) (DL : WordProg) (cL : Nat) :
    PolyTimeGap (ladnerLangA L DL cL) (ladnerLangB L DL cL) := by
  intro a b ⟨x, hxL, hxA⟩ ⟨y, hyL, hyB⟩
  have hma : ladnerMaskA DL cL a = true := by
    rw [← hxL]; exact (Bool.and_eq_true_iff.mp hxA).2
  have hmb : ladnerMaskB DL cL b = true := by
    rw [← hyL]; exact (Bool.and_eq_true_iff.mp hyB).2
  exact ladnerMask_gap DL cL a b hma hmb

/-- `(ladnerLangA L DL cL, ladnerLangB L DL cL)` is a `≤_T^p`-minimal pair whenever `L ∉ P`
has an exponential evaluator `DL`. -/
theorem ladnerLangA_ladnerLangB_isMinimalPairT {L : Lang} {DL : WordProg} {cL : Nat}
    (hNotP : ¬InP L)
    (hDL : ∀ x : Word, EvaluatesTo DL x [L x] (2 ^ (cL * (x.length + 1)))) :
    IsMinimalPairT (ladnerLangA L DL cL) (ladnerLangB L DL cL) := by
  obtain ⟨DA, cA, hDA⟩ := evalTo_inter_polyMask_exp hDL (ladnerMaskAProg_spec DL cL)
  obtain ⟨DB, cB, hDB⟩ := evalTo_inter_polyMask_exp hDL (ladnerMaskBProg_spec DL cL)
  apply minimalPairT_of_gap_and_short_solvers
    (ladnerLangA_not_inP hNotP hDL) (ladnerLangB_not_inP hNotP hDL)
    (short_solver_of_evalTo_exp hDA) (short_solver_of_evalTo_exp hDB)
  exact windowSwitcher_of_polyMask
    (ladnerMaskAProg (encodeWordProg DL) cL)
    (PolyBound.mk (80000 * (cL + encodeWordProg DL + 8) ^ 4) 4)
    (ladnerMaskAProg_spec DL cL)
    (ladnerMask_gap DL cL)
    (fun q hq => by simp [ladnerLangA, hq])
    (fun q hq => by simp [ladnerLangB, hq])

/-- **Flagship Theorem 2 (Ambos-Spies 1987 — Conditional `≤_T^p`-Minimal Pairs in `NP \ P`):**
If `P ≠ NP`, then there exist two languages `A, B ∈ NP` forming a `≤_T^p`-minimal pair
(hence also a `≤_m^p`-minimal pair and `≤_T^p`-incomparable). -/
theorem as87_p_ne_np_implies_np_turing_minimal_pair
    (hPneNP : ¬∀ L : Lang, InNP L → InP L) :
    ∃ A B : Lang, InNP A ∧ InNP B ∧
      IsMinimalPairT A B ∧ IsMinimalPairM A B ∧ ¬PolyTuringRed A B ∧ ¬PolyTuringRed B A := by
  obtain ⟨L₀, hL₀⟩ := Classical.not_forall.mp hPneNP
  obtain ⟨hL₀NP, hL₀NotP⟩ := not_imp.mp hL₀
  rcases hL₀NP with ⟨V, bV, wLen, hVtot, hViff⟩
  let pPad : PolyBound := PolyBound.add wLen bV
  let L : Lang := padLang L₀ pPad
  have hLNP : InNP L := padLang_inNP ⟨V, bV, wLen, hVtot, hViff⟩ pPad
  have hLNotP : ¬InP L := fun hLP =>
    hL₀NotP (inP_of_polyManyOneRed_inP (polyManyOneRed_padLang L₀ pPad) hLP)
  obtain ⟨DL, cL, hDL⟩ := padLang_evalTo_exp V bV wLen hViff
  have hMinT := ladnerLangA_ladnerLangB_isMinimalPairT hLNotP hDL
  exact ⟨ladnerLangA L DL cL, ladnerLangB L DL cL,
    inNP_inter_inP hLNP (ladnerMaskA_inP DL cL),
    inNP_inter_inP hLNP (ladnerMaskB_inP DL cL),
    hMinT, isMinimalPairT_implies_isMinimalPairM hMinT,
    (incomparable_of_minimalPairT hMinT).1,
    (incomparable_of_minimalPairT hMinT).2⟩

/-- **SAT Specialization:** If concrete bit-stream CNF satisfiability `satLang ∉ P`, then
there exist two languages `A, B ∈ NP` forming a `≤_T^p`-minimal pair. -/
theorem as87_sat_not_inP_implies_np_turing_minimal_pair
    (hSatNotP : ¬InP satLang) :
    ∃ A B : Lang, InNP A ∧ InNP B ∧
      IsMinimalPairT A B ∧ IsMinimalPairM A B ∧ ¬PolyTuringRed A B ∧ ¬PolyTuringRed B A :=
  as87_p_ne_np_implies_np_turing_minimal_pair fun hAll => hSatNotP (hAll satLang satLang_inNP)

/-- **Structural Degree-Lattice Corollary (`as87_np_degree_not_linear_order`):**
Assuming `P ≠ NP`, the `≤_T^p`-degrees and `≤_m^p`-degrees of `NP \ P` are neither linearly
ordered nor possess any minimum non-`P` degree. -/
theorem as87_np_degree_not_linear_order
    (hPneNP : ¬∀ L : Lang, InNP L → InP L) :
    (∃ A B : Lang, InNP A ∧ ¬InP A ∧ InNP B ∧ ¬InP B ∧
      ¬PolyTuringRed A B ∧ ¬PolyTuringRed B A ∧
      ¬PolyManyOneRed A B ∧ ¬PolyManyOneRed B A) ∧
    (¬∃ M : Lang, InNP M ∧ ¬InP M ∧ ∀ B : Lang, InNP B → ¬InP B → PolyTuringRed M B) ∧
    (¬∃ M : Lang, InNP M ∧ ¬InP M ∧ ∀ B : Lang, InNP B → ¬InP B → PolyManyOneRed M B) := by
  obtain ⟨A, B, hANP, hBNP, hMinT, hMinM, hABT, hBAT⟩ :=
    as87_p_ne_np_implies_np_turing_minimal_pair hPneNP
  obtain ⟨hABM, hBAM⟩ := incomparable_of_minimalPairM hMinM
  refine ⟨⟨A, B, hANP, hMinT.1, hBNP, hMinT.2.1, hABT, hBAT, hABM, hBAM⟩, ?_, ?_⟩
  · rintro ⟨M, _, hMNotP, hMin⟩
    exact hMNotP (hMinT.2.2 M (hMin A hANP hMinT.1) (hMin B hBNP hMinT.2.1))
  · rintro ⟨M, _, hMNotP, hMin⟩
    exact hMNotP (hMinM.2.2 M (hMin A hANP hMinM.1) (hMin B hBNP hMinM.2.1))

end PNP.AS87
