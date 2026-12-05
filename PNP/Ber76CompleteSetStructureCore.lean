/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Ber76MachineAndSpeedupModelCore

/-!
# Berman (1976): Structure of Complete Sets for `E` and `EXP`

This module formalizes the three flagship theorems of Leonard Berman (1976),
*"On the structure of complete sets: Almost everywhere complexity and infinitely
often speedup"*, *17th Annual IEEE Symposium on Foundations of Computer Science
(FOCS '76)*, pp. 76–80 (`doi:10.1109/sfcs.1976.22`):

1. **Flagship Theorem 1 — One-to-One, Length-Increasing Reductions to Complete Sets
   (`ber76_e_complete_reduces_one_one_li`, `ber76_exp_complete_reduces_one_one_li`,
   `ber76_e_hard_reduces_one_one`):**
   - Compiles Berman's self-referential tag/padding diagonalizer `ber76TagSet K A`
     into a concrete `WordProg` (`ber76DiagProg pK pA`) and proves it lies in `InE`
     (resp. `InEXP`) whenever `K, A ∈ InE` (resp. `InEXP`).
   - Proves that every `≤_m^p`-complete set `K` for `E` (resp. `EXP`) is
     `≤_{1-1,li}^p`-complete: every `A ∈ E` (resp. `A ∈ EXP`) reduces to `K` via a
     polynomial-time, injective, strictly length-increasing reduction.
   - Also proves that every `≤_m^p`-hard set `K` for `E` (even without assuming
     `K ∈ E`) receives a `≤_{1-1}^p` reduction from every `A ∈ E`.
2. **Flagship Theorem 2 — Non-`P`-Immunity and Infinitely-Often Speedup of All
   `≤_m^p`-Complete Sets (`ber76_complete_e_not_p_immune_and_io_easy`,
   `ber76_complete_exp_not_p_immune_and_io_easy`):**
   - For any strictly length-increasing `PolyFn` `f`, proves the tally image
     `tallyImage f := { y | ∃ k < |y|, f(0^k) = y }` belongs to `InP` via a concrete
     polynomial-time `WordProg` (`tallyImageProg`).
   - Applying Flagship Theorem 1 to `0^* ∈ P ⊆ E` and `∅ ∈ P ⊆ E` yields infinite
     `P`-decidable subsets of both `K` and `Kᶜ`, proving `¬ IsPImmune K`,
     `¬ IsPImmune (complLang K)`, `¬ IsPBiImmune K`, `HasPolyIOSpeedup K`, and
     `¬ IsPolyHardAE K`.
3. **Flagship Theorem 3 — `≤_{2-tt}^p`-Complete `P`-Bi-Immune / `a.e.`-Hard Set in `E`
   (`ber76_two_tt_complete_e_bi_immune`):**
   - Constructs a concrete `≤_m^p`-complete set `univELang ∈ E` (`univELang_isMCompleteE`).
   - Constructs the priority-cancellation XOR language `ber76TwoTTLang` (`B(0x) = diag(x)`,
     `B(1x) = diag(x) ⊕ K_E(x)`) as a concrete `WordProg` inside `InE`, proves it is
     `≤_{2-tt}^p`-complete for `E`, and proves it is `DTIME(2^n)`-bi-immune, `P`-bi-immune,
     and almost-everywhere hard for `P` (`IsPolyHardAE`).
-/

set_option autoImplicit false

namespace PNP.Ber76

/-! ## Section 1: Concrete `WordProg` for Berman's Diagonalizer `ber76TagSet` -/

/-- Value-casting helper for `EvalBound` (rewrites only the output word). -/
theorem EvalBound.cast_val {p : WordProg} {env : List Word} {v₁ v₂ : Word} {c : Nat}
    (h : EvalBound p env v₁ c) (heq : v₁ = v₂) : EvalBound p env v₂ c :=
  heq ▸ h

/-- Branch-true `ite` evaluation bound with target cost monotonicity (infers `f` from goal). -/
theorem evalBound_ite_true_mono {env : List Word} {c t f : WordProg} {vc v : Word}
    {c₁ c₂ c₃ : Nat} (hc : EvalBound c env vc c₁) (hvc : vc.isEmpty = false)
    (ht : EvalBound t env v c₂) (hle : c₁ + c₂ + 1 ≤ c₃) :
    EvalBound (.ite c t f) env v c₃ :=
  (evalBound_ite hc (by simpa [hvc] using ht)).mono hle

/-- Branch-false `ite` evaluation bound with target cost monotonicity (infers `t` from goal). -/
theorem evalBound_ite_false_mono {env : List Word} {c t f : WordProg} {vc v : Word}
    {c₁ c₂ c₃ : Nat} (hc : EvalBound c env vc c₁) (hvc : vc.isEmpty = true)
    (hf : EvalBound f env v c₂) (hle : c₁ + c₂ + 1 ≤ c₃) :
    EvalBound (.ite c t f) env v c₃ :=
  (evalBound_ite hc (by simpa [hvc] using hf)).mono hle

/-- Length bound on `natToWord k` when `k < 2 ^ (n + 1)`: `(natToWord k).length ≤ n + 1`. -/
theorem natToWord_length_le_of_lt_pow {k n : Nat} (hk : k < 2 ^ (n + 1)) :
    (natToWord k).length ≤ n + 1 := by
  by_contra hgt
  have hge : n + 2 ≤ (natToWord k).length := by omega
  have hpow : 2 ^ (n + 2) ≤ 2 ^ (natToWord k).length := Nat.pow_le_pow_right (by omega) hge
  have hwn : 2 ^ (natToWord k).length - 1 ≤ wordToNat (natToWord k) := Nat.le_add_right _ _
  rw [wordToNat_natToWord] at hwn
  have h2 : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by rw [pow_succ, Nat.mul_comm]
  have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
  omega

/-- Encodes `Option Word` as `[]` for `none` and `true :: w` for `some w`. -/
def optWordToWord : Option Word → Word
  | none => []
  | some w => true :: w

/-- Concrete `WordProg` loop body scanning `cur = natToWord k` for the first collision
with `y` under `e` within budget `bud`.
Environment layout inside the loop body:
- `var 0`: `acc = pairWord cur (pairWord doneFlag foundWord)`
- `var 1`: loop counter `0^k`
- `var 2`: `y`
- `var 3`: `simRes = true :: y`
- `var 4`: `bud = 0 ^ (2 ^ z.length)`
- `var 5`: `x`
- `var 6`: `e`
- `var 7`: `z` -/
def ber76CollStepProg : WordProg :=
  .letIn (.fst (.var 0))
    (.letIn (.fst (.snd (.var 1)))
      (.letIn (.snd (.snd (.var 2)))
        (.ite (.var 1)
          (.pair (.nextWord (.var 2)) (.pair (.const [true]) (.var 0)))
          (.ite (.eqWord (.var 2) (.var 8))
            (.pair (.nextWord (.var 2)) (.pair (.const [true]) (.var 0)))
            (.ite (.var 0)
              (.pair (.nextWord (.var 2)) (.pair (.const []) (.var 0)))
              (.ite (.eqWord (.sim (.var 9) (.pair (.var 9) (.var 2)) (.var 7)) (.var 6))
                (.pair (.nextWord (.var 2)) (.pair (.const []) (.consBit true (.var 2))))
                (.pair (.nextWord (.var 2)) (.pair (.const []) (.const [])))))))))

/-- Concrete `WordProg` deciding `ber76TagSet K A` given deciders `pK` for `K` and `pA` for `A`. -/
def ber76DiagProg (pK pA : WordProg) : WordProg :=
  .ite (.isPair (.var 0))
    (.letIn (.fst (.var 0))
      (.letIn (.snd (.var 1))
        (.letIn (exp2Prog (.var 2))
          (.letIn (.sim (.var 2) (.var 3) (.var 0))
            (.ite (.isNil (.var 0))
              (.call pA (.var 2))
              (.letIn (.tail (.var 0))
                (.ite (.isNil (.ltLen (.var 5) (.var 0)))
                  (.isNil (.call pK (.var 0)))
                  (.letIn
                    (.loop (exp2Prog (.consBit false (.var 3)))
                      (.pair (.const []) (.pair (.const []) (.const [])))
                      ber76CollStepProg)
                    (.letIn (.snd (.snd (.var 0)))
                      (.ite (.isNil (.var 0))
                        (.call pA (.var 5))
                        (.isNil (.call pA (.tail (.var 0))))))))))))))
    (.const [])

/-- Length bound on `optWordToWord (ber76FirstCollision q e y bud limit)` for `limit ≤ wordToNat x`. -/
theorem optWord_ber76FirstCollision_length_le (q : WordProg) (e y x : Word) (bud limit : Nat)
    (hlim : limit ≤ wordToNat x) :
    (optWordToWord (ber76FirstCollision q e y bud limit)).length ≤ x.length + 1 := by
  cases h : ber76FirstCollision q e y bud limit with
  | none => simp [optWordToWord]
  | some x₀ =>
    have hlt := (ber76FirstCollision_spec q e y bud limit).1 x₀ h |>.1
    have hlen := length_le_of_wordToNat_le (Nat.le_of_lt (Nat.lt_of_lt_of_le hlt hlim))
    simp [optWordToWord]; omega

/-- Single-iteration evaluation bound for `ber76CollStepProg`. -/
theorem evalBound_ber76CollStepProg (q : WordProg) (e x y z : Word) (k : Nat)
    (hz : z = pairWord e x) (hdec : decodeProg e = some q)
    (hk : k < 2 ^ (x.length + 1)) (hylen : y.length ≤ z.length + 2 ^ z.length) :
    let cur := natToWord k
    let doneF := boolToWord (decide (wordToNat x < k))
    let found := optWordToWord (ber76FirstCollision q e y (2 ^ z.length) (min k (wordToNat x)))
    let cur' := natToWord (k + 1)
    let doneF' := boolToWord (decide (wordToNat x < k + 1))
    let found' := optWordToWord (ber76FirstCollision q e y (2 ^ z.length) (min (k + 1) (wordToNat x)))
    EvalBound ber76CollStepProg
      [pairWord cur (pairWord doneF found), List.replicate k false,
       y, true :: y, List.replicate (2 ^ z.length) false, x, e, z]
      (pairWord cur' (pairWord doneF' found'))
      (8 * 2 ^ z.length + 32 * z.length + 96) := by
  intro cur doneF found cur' doneF' found'
  set env0 : List Word :=
    [pairWord cur (pairWord doneF found), List.replicate k false,
     y, true :: y, List.replicate (2 ^ z.length) false, x, e, z]
  set env1 : List Word := cur :: env0
  set env2 : List Word := doneF :: env1
  set env3 : List Word := found :: env2
  have hcur_len : cur.length ≤ x.length + 1 := natToWord_length_le_of_lt_pow hk
  have hz_len : z.length = 2 * e.length + x.length + 1 := by rw [hz, pairWord_length]
  have he_len : e.length ≤ z.length := by omega
  have hx_len : x.length ≤ z.length := by omega
  have hcur_z : cur.length ≤ z.length := by omega
  have hcur'_eq : nextWordFn cur = cur' := rfl
  have hcur'_len : cur'.length ≤ z.length + 1 := by
    have := nextWordFn_length_le cur; rw [hcur'_eq] at this; omega
  have hdone_len : doneF.length ≤ 1 := boolToWord_length_le _
  have hfound_len : found.length ≤ x.length + 1 :=
    optWord_ber76FirstCollision_length_le q e y x (2 ^ z.length) _ (Nat.min_le_right _ _)
  have hfound_z : found.length ≤ z.length := by omega
  have hacc_len : (pairWord cur (pairWord doneF found)).length ≤ 3 * z.length + 6 := by
    simp only [pairWord_length]; omega
  have hrest_len : (pairWord doneF found).length ≤ z.length + 4 := by
    simp only [pairWord_length]; omega
  have h_cur : EvalBound (.fst (.var 0)) env0 cur (1 + (pairWord cur (pairWord doneF found)).length + 1) := by
    simpa [env0] using evalBound_fst (evalBound_var env0 0)
  have h_done : EvalBound (.fst (.snd (.var 1))) env1 doneF
      (1 + (pairWord cur (pairWord doneF found)).length + 1 + (pairWord doneF found).length + 1) := by
    have h1 := evalBound_snd (evalBound_var env1 1)
    have h1' : EvalBound (.snd (.var 1)) env1 (pairWord doneF found)
        (1 + (pairWord cur (pairWord doneF found)).length + 1) := by simpa [env1, env0] using h1
    simpa using evalBound_fst h1'
  have h_found : EvalBound (.snd (.snd (.var 2))) env2 found
      (1 + (pairWord cur (pairWord doneF found)).length + 1 + (pairWord doneF found).length + 1) := by
    have h1 := evalBound_snd (evalBound_var env2 2)
    have h1' : EvalBound (.snd (.var 2)) env2 (pairWord doneF found)
        (1 + (pairWord cur (pairWord doneF found)).length + 1) := by simpa [env2, env1, env0] using h1
    simpa using evalBound_snd h1'
  have h_next : EvalBound (.nextWord (.var 2)) env3 cur' (1 + cur.length + 1) := by
    simpa [env3, env2, env1, hcur'_eq] using evalBound_nextWord (evalBound_var env3 2)
  have h_body : EvalBound
      (.ite (.var 1)
        (.pair (.nextWord (.var 2)) (.pair (.const [true]) (.var 0)))
        (.ite (.eqWord (.var 2) (.var 8))
          (.pair (.nextWord (.var 2)) (.pair (.const [true]) (.var 0)))
          (.ite (.var 0)
            (.pair (.nextWord (.var 2)) (.pair (.const []) (.var 0)))
            (.ite (.eqWord (.sim (.var 9) (.pair (.var 9) (.var 2)) (.var 7)) (.var 6))
              (.pair (.nextWord (.var 2)) (.pair (.const []) (.consBit true (.var 2))))
              (.pair (.nextWord (.var 2)) (.pair (.const []) (.const [])))))))
      env3 (pairWord cur' (pairWord doneF' found')) (8 * 2 ^ z.length + 18 * z.length + 50) := by
    by_cases hgt : wordToNat x < k
    · have hdone_eq : doneF = [true] := by simp [doneF, hgt, boolToWord]
      have hdone'_eq : doneF' = [true] := by simp [doneF', show wordToNat x < k + 1 by omega, boolToWord]
      have hfound'_eq : found' = found := by
        simp only [found', found, Nat.min_eq_right (Nat.le_of_lt hgt),
          Nat.min_eq_right (show wordToNat x ≤ k + 1 by omega)]
      have hp1 := evalBound_pair (evalBound_const env3 [true]) (evalBound_var env3 0)
      have hp1' : EvalBound (.pair (.const [true]) (.var 0)) env3 (pairWord [true] found)
          (2 + 1 + 2 * 1 + found.length + 2) := by simpa [env3] using hp1
      have hp2 := (evalBound_pair h_next hp1').cast_val (by rw [← hdone'_eq, ← hfound'_eq])
      have hite := evalBound_ite (t := .pair (.nextWord (.var 2)) (.pair (.const [true]) (.var 0)))
        (f := .ite (.eqWord (.var 2) (.var 8))
          (.pair (.nextWord (.var 2)) (.pair (.const [true]) (.var 0)))
          (.ite (.var 0)
            (.pair (.nextWord (.var 2)) (.pair (.const []) (.var 0)))
            (.ite (.eqWord (.sim (.var 9) (.pair (.var 9) (.var 2)) (.var 7)) (.var 6))
              (.pair (.nextWord (.var 2)) (.pair (.const []) (.consBit true (.var 2))))
              (.pair (.nextWord (.var 2)) (.pair (.const []) (.const []))))))
        (evalBound_var env3 1) (by simpa [env3, env2, hdone_eq] using hp2)
      exact hite.mono (by omega)
    · have hdone_eq : doneF = [] := by simp [doneF, hgt, boolToWord]
      by_cases heqx : wordToNat x = k
      · have hcur_eq : cur = x := by simp [cur, ← heqx]
        have hdone'_eq : doneF' = [true] := by simp [doneF', show wordToNat x < k + 1 by omega, boolToWord]
        have hfound'_eq : found' = found := by
          simp only [found', found, heqx, Nat.min_self, Nat.min_eq_right (Nat.le_succ k)]
        have heqw : EvalBound (.eqWord (.var 2) (.var 8)) env3 [true] (1 + 1 + cur.length + x.length + 1) := by
          have h := evalBound_eqWord (evalBound_var env3 2) (evalBound_var env3 8)
          simpa [env3, env2, env1, env0, hcur_eq, boolToWord] using h
        have hp1 := evalBound_pair (evalBound_const env3 [true]) (evalBound_var env3 0)
        have hp1' : EvalBound (.pair (.const [true]) (.var 0)) env3 (pairWord [true] found)
            (2 + 1 + 2 * 1 + found.length + 2) := by simpa [env3] using hp1
        have hp2 := (evalBound_pair h_next hp1').cast_val (by rw [← hdone'_eq, ← hfound'_eq])
        have hite2 := evalBound_ite (t := .pair (.nextWord (.var 2)) (.pair (.const [true]) (.var 0)))
          (f := .ite (.var 0)
            (.pair (.nextWord (.var 2)) (.pair (.const []) (.var 0)))
            (.ite (.eqWord (.sim (.var 9) (.pair (.var 9) (.var 2)) (.var 7)) (.var 6))
              (.pair (.nextWord (.var 2)) (.pair (.const []) (.consBit true (.var 2))))
              (.pair (.nextWord (.var 2)) (.pair (.const []) (.const [])))))
          heqw (by simpa using hp2)
        have hite1 := evalBound_ite (t := .pair (.nextWord (.var 2)) (.pair (.const [true]) (.var 0)))
          (f := .ite (.eqWord (.var 2) (.var 8))
            (.pair (.nextWord (.var 2)) (.pair (.const [true]) (.var 0)))
            (.ite (.var 0)
              (.pair (.nextWord (.var 2)) (.pair (.const []) (.var 0)))
              (.ite (.eqWord (.sim (.var 9) (.pair (.var 9) (.var 2)) (.var 7)) (.var 6))
                (.pair (.nextWord (.var 2)) (.pair (.const []) (.consBit true (.var 2))))
                (.pair (.nextWord (.var 2)) (.pair (.const []) (.const []))))))
          (evalBound_var env3 1) (by simpa [env3, env2, hdone_eq] using hite2)
        exact hite1.mono (by omega)
      · have hlt : k < wordToNat x := by omega
        have hdone'_eq : doneF' = [] := by
          simp [doneF', show ¬ (wordToNat x < k + 1) by omega, boolToWord]
        have hcur_ne_x : cur ≠ x := by
          intro h; have := congrArg wordToNat h; simp [cur] at this; omega
        have heqw : EvalBound (.eqWord (.var 2) (.var 8)) env3 [] (1 + 1 + cur.length + x.length + 1) := by
          have h := evalBound_eqWord (evalBound_var env3 2) (evalBound_var env3 8)
          have hbeq : (cur == x) = false := beq_false_of_ne hcur_ne_x
          simpa [env3, env2, env1, env0, hbeq, boolToWord] using h
        have hm1 : min k (wordToNat x) = k := Nat.min_eq_left (Nat.le_of_lt hlt)
        have hm2 : min (k + 1) (wordToNat x) = k + 1 := Nat.min_eq_left hlt
        cases hfprev : ber76FirstCollision q e y (2 ^ z.length) k with
        | some x₀ =>
          have hfound_eq : found = true :: x₀ := by simp [found, hm1, hfprev, optWordToWord]
          have hfound'_eq : found' = found := by
            simp [found', found, hm1, hm2, ber76FirstCollision, hfprev]
          have hp1 := evalBound_pair (evalBound_const env3 []) (evalBound_var env3 0)
          have hp1' : EvalBound (.pair (.const []) (.var 0)) env3 (pairWord [] found)
              (1 + 1 + 0 + found.length + 2) := by simpa [env3] using hp1
          have hp2 := (evalBound_pair h_next hp1').cast_val (by rw [← hdone'_eq, ← hfound'_eq])
          have hite3 := evalBound_ite (t := .pair (.nextWord (.var 2)) (.pair (.const []) (.var 0)))
            (f := .ite (.eqWord (.sim (.var 9) (.pair (.var 9) (.var 2)) (.var 7)) (.var 6))
              (.pair (.nextWord (.var 2)) (.pair (.const []) (.consBit true (.var 2))))
              (.pair (.nextWord (.var 2)) (.pair (.const []) (.const []))))
            (evalBound_var env3 0) (by simpa [env3, hfound_eq] using hp2)
          have hite2 := evalBound_ite (t := .pair (.nextWord (.var 2)) (.pair (.const [true]) (.var 0)))
            (f := .ite (.var 0)
              (.pair (.nextWord (.var 2)) (.pair (.const []) (.var 0)))
              (.ite (.eqWord (.sim (.var 9) (.pair (.var 9) (.var 2)) (.var 7)) (.var 6))
                (.pair (.nextWord (.var 2)) (.pair (.const []) (.consBit true (.var 2))))
                (.pair (.nextWord (.var 2)) (.pair (.const []) (.const [])))))
            heqw (by simpa using hite3)
          have hite1 := evalBound_ite (t := .pair (.nextWord (.var 2)) (.pair (.const [true]) (.var 0)))
            (f := .ite (.eqWord (.var 2) (.var 8))
              (.pair (.nextWord (.var 2)) (.pair (.const [true]) (.var 0)))
              (.ite (.var 0)
                (.pair (.nextWord (.var 2)) (.pair (.const []) (.var 0)))
                (.ite (.eqWord (.sim (.var 9) (.pair (.var 9) (.var 2)) (.var 7)) (.var 6))
                  (.pair (.nextWord (.var 2)) (.pair (.const []) (.consBit true (.var 2))))
                  (.pair (.nextWord (.var 2)) (.pair (.const []) (.const []))))))
            (evalBound_var env3 1) (by simpa [env3, env2, hdone_eq] using hite2)
          have hx0_len : x₀.length ≤ z.length := by
            rw [hfound_eq] at hfound_z; simp at hfound_z; omega
          exact hite1.mono (by simp; omega)
        | none =>
          have hfound_eq : found = [] := by simp [found, hm1, hfprev, optWordToWord]
          have hpair_ec' : EvalBound (.pair (.var 9) (.var 2)) env3 (pairWord e cur)
              (2 * e.length + cur.length + 4) := by
            have h1 := evalBound_pair ((evalBound_var env3 9).cast_val (by rfl : env3[9]?.getD [] = e))
              ((evalBound_var env3 2).cast_val (by rfl : env3[2]?.getD [] = cur))
            exact h1.mono (by omega)
          have hsim := evalBound_sim
            ((evalBound_var env3 9).cast_val (by rfl : env3[9]?.getD [] = e))
            hpair_ec'
            ((evalBound_var env3 7).cast_val (by rfl : env3[7]?.getD [] = List.replicate (2 ^ z.length) false))
          set simOut : Word := match evalWordProg q (pairWord e cur) (2 ^ z.length) with
            | none => []
            | some out => true :: out
          have hsim' : EvalBound (.sim (.var 9) (.pair (.var 9) (.var 2)) (.var 7)) env3 simOut
              (2 ^ z.length + 5 * e.length + 2 * cur.length + 9) :=
            (hsim.cast_val (by rw [hdec, List.length_replicate]; rfl)).mono
              (by simp only [pairWord_length, List.length_replicate]; omega)
          have hsim_len : simOut.length ≤ (pairWord e cur).length + 2 ^ z.length + 1 := by
            cases hs : evalWordProg q (pairWord e cur) (2 ^ z.length) with
            | none => simp [simOut, hs]
            | some out =>
              have := evalWordProg_output_length_le hs
              simp only [simOut, hs, List.length_cons]; omega
          have heq_sim := evalBound_eqWord hsim'
            ((evalBound_var env3 6).cast_val (by rfl : env3[6]?.getD [] = true :: y))
          have hbeq_sim : (simOut == true :: y) =
              decide (evalWordProg q (pairWord e cur) (2 ^ z.length) = some y) := by
            cases hs : evalWordProg q (pairWord e cur) (2 ^ z.length) with
            | none => simp [simOut, hs]
            | some out =>
              apply Bool.eq_iff_iff.mpr
              simp [simOut, hs]
          have heq_sim' : EvalBound
              (.eqWord (.sim (.var 9) (.pair (.var 9) (.var 2)) (.var 7)) (.var 6)) env3
              (boolToWord (decide (evalWordProg q (pairWord e cur) (2 ^ z.length) = some y)))
              (3 * 2 ^ z.length + 7 * e.length + 3 * cur.length + y.length + 14) :=
            (heq_sim.cast_val (by rw [hbeq_sim])).mono (by
              simp only [pairWord_length, List.length_cons] at hsim_len ⊢; omega)
          have hite4 : EvalBound
              (.ite (.eqWord (.sim (.var 9) (.pair (.var 9) (.var 2)) (.var 7)) (.var 6))
                (.pair (.nextWord (.var 2)) (.pair (.const []) (.consBit true (.var 2))))
                (.pair (.nextWord (.var 2)) (.pair (.const []) (.const []))))
              env3 (pairWord cur' (pairWord doneF' found'))
              (8 * 2 ^ z.length + 14 * z.length + 34) := by
            by_cases hhit : evalWordProg q (pairWord e cur) (2 ^ z.length) = some y
            · have hfound'_eq : found' = true :: cur := by
                simp [found', hm2, ber76FirstCollision, hfprev, cur, hhit, optWordToWord]
              have hcons : EvalBound (.consBit true (.var 2)) env3 (true :: cur) (1 + 1) := by
                simpa [env3, env2, env1] using evalBound_consBit (b := true) (evalBound_var env3 2)
              have hp1 := evalBound_pair (evalBound_const env3 []) hcons
              have hp2 := (evalBound_pair h_next hp1).cast_val
                (show pairWord cur' (pairWord [] (true :: cur)) =
                  pairWord cur' (pairWord doneF' found') by rw [hdone'_eq, hfound'_eq])
              exact evalBound_ite_true_mono heq_sim' (by simp [hhit, boolToWord]) hp2
                (by simp only [pairWord_length, List.length_nil, List.length_cons]; omega)
            · have hfound'_eq : found' = [] := by
                simp [found', hm2, ber76FirstCollision, hfprev, cur, hhit, optWordToWord]
              have hp1 := evalBound_pair (evalBound_const env3 []) (evalBound_const env3 [])
              have hp2 := (evalBound_pair h_next hp1).cast_val
                (show pairWord cur' (pairWord [] []) =
                  pairWord cur' (pairWord doneF' found') by rw [hdone'_eq, hfound'_eq])
              exact evalBound_ite_false_mono heq_sim' (by simp [hhit, boolToWord]) hp2
                (by simp only [pairWord_length, List.length_nil]; omega)
          have hite3 := evalBound_ite (t := .pair (.nextWord (.var 2)) (.pair (.const []) (.var 0)))
            (f := .ite (.eqWord (.sim (.var 9) (.pair (.var 9) (.var 2)) (.var 7)) (.var 6))
              (.pair (.nextWord (.var 2)) (.pair (.const []) (.consBit true (.var 2))))
              (.pair (.nextWord (.var 2)) (.pair (.const []) (.const []))))
            (evalBound_var env3 0) (by simpa [env3, hfound_eq] using hite4)
          have hite2 := evalBound_ite (t := .pair (.nextWord (.var 2)) (.pair (.const [true]) (.var 0)))
            (f := .ite (.var 0)
              (.pair (.nextWord (.var 2)) (.pair (.const []) (.var 0)))
              (.ite (.eqWord (.sim (.var 9) (.pair (.var 9) (.var 2)) (.var 7)) (.var 6))
                (.pair (.nextWord (.var 2)) (.pair (.const []) (.consBit true (.var 2))))
                (.pair (.nextWord (.var 2)) (.pair (.const []) (.const [])))))
            heqw (by simpa using hite3)
          have hite1 := evalBound_ite (t := .pair (.nextWord (.var 2)) (.pair (.const [true]) (.var 0)))
            (f := .ite (.eqWord (.var 2) (.var 8))
              (.pair (.nextWord (.var 2)) (.pair (.const [true]) (.var 0)))
              (.ite (.var 0)
                (.pair (.nextWord (.var 2)) (.pair (.const []) (.var 0)))
                (.ite (.eqWord (.sim (.var 9) (.pair (.var 9) (.var 2)) (.var 7)) (.var 6))
                  (.pair (.nextWord (.var 2)) (.pair (.const []) (.consBit true (.var 2))))
                  (.pair (.nextWord (.var 2)) (.pair (.const []) (.const []))))))
            (evalBound_var env3 1) (by simpa [env3, env2, hdone_eq] using hite2)
          exact hite1.mono (by omega)
  exact (evalBound_letIn h_cur (evalBound_letIn h_done (evalBound_letIn h_found h_body))).mono (by omega)

/-- Unified correctness and time-bound theorem for `ber76DiagProg pK pA`: for any
monotone time bound `T` dominating `K` and `A`, `ber76DiagProg pK pA` decides
`ber76TagSet K A` in time `T n + 2 ^ (8 * (n + 1))`. -/
theorem ber76DiagProg_decides {pK pA : WordProg} {K A : Lang} {T : Nat → Nat}
    (hmono : ∀ a b, a ≤ b → T a ≤ T b)
    (hpK : DecidesIn pK K T) (hpA : DecidesIn pA A T) :
    DecidesIn (ber76DiagProg pK pA) (ber76TagSet K A) (fun n => T n + 2 ^ (8 * (n + 1))) := by
  intro z
  have hpow_z : z.length + 1 ≤ 2 ^ z.length := add_one_le_two_pow z.length
  have h1_pow : 1 ≤ 2 ^ z.length := Nat.one_le_two_pow
  have hsq_pos : 1 ≤ (2 ^ z.length) ^ 2 := by nlinarith
  have h2_256 : 256 * (2 ^ z.length) ^ 2 ≤ 2 ^ (8 * (z.length + 1)) := by
    have hsq : (2 ^ z.length) ^ 2 = 2 ^ (2 * z.length) := by rw [← pow_mul, Nat.mul_comm]
    rw [hsq]
    have h256 : 256 = 2 ^ 8 := by decide
    rw [h256, ← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hisp := evalBound_isPair (evalBound_var [z] 0)
  simp only [List.getElem?_cons_zero, Option.getD_some] at hisp
  cases hunp : unpairWord z with
  | none =>
    have hb := evalBound_ite (f := .const []) (t :=
      .letIn (.fst (.var 0))
        (.letIn (.snd (.var 1))
          (.letIn (exp2Prog (.var 2))
            (.letIn (.sim (.var 2) (.var 3) (.var 0))
              (.ite (.isNil (.var 0))
                (.call pA (.var 2))
                (.letIn (.tail (.var 0))
                  (.ite (.isNil (.ltLen (.var 5) (.var 0)))
                    (.isNil (.call pK (.var 0)))
                    (.letIn
                      (.loop (exp2Prog (.consBit false (.var 3)))
                        (.pair (.const []) (.pair (.const []) (.const [])))
                        ber76CollStepProg)
                      (.letIn (.snd (.snd (.var 0)))
                        (.ite (.isNil (.var 0))
                          (.call pA (.var 5))
                          (.isNil (.call pA (.tail (.var 0))))))))))))))
      hisp (by simpa [hunp, boolToWord] using evalBound_const [z] [])
    have htag : ber76TagSet K A z = false := by simp [ber76TagSet, hunp]
    rw [htag]
    exact (hb.mono (by simp; nlinarith)).to_evalWordProg
  | some p =>
    rcases p with ⟨e, x⟩
    have hz : z = pairWord e x := unpairWord_sound hunp
    have hz_len : z.length = 2 * e.length + x.length + 1 := by rw [hz, pairWord_length]
    have hx_le_z : x.length ≤ z.length := by omega
    have he_le_z : e.length ≤ z.length := by omega
    have hfst : EvalBound (.fst (.var 0)) [z] e (1 + z.length + 1) := by
      simpa [hz] using evalBound_fst (evalBound_var [z] 0)
    have hsnd : EvalBound (.snd (.var 1)) [e, z] x (1 + z.length + 1) := by
      simpa [hz] using evalBound_snd (evalBound_var [e, z] 1)
    have hexp' : EvalBound (exp2Prog (.var 2)) [x, e, z] (List.replicate (2 ^ z.length) false)
        (z.length * (2 * 2 ^ z.length + 3) + 6) :=
      (evalBound_exp2Prog ((evalBound_var [x, e, z] 2).cast_val (by rfl : [x, e, z][2]?.getD [] = z))).mono
        (by omega)
    set envB : List Word := [List.replicate (2 ^ z.length) false, x, e, z]
    set simOut : Word := match decodeProg e with
      | none => []
      | some q => match evalWordProg q z (2 ^ z.length) with
        | none => []
        | some y => true :: y
    have hsim' : EvalBound (.sim (.var 2) (.var 3) (.var 0)) envB simOut
        (e.length + z.length + 2 ^ z.length + 6) :=
      ((evalBound_sim
        ((evalBound_var envB 2).cast_val (by rfl : envB[2]?.getD [] = e))
        ((evalBound_var envB 3).cast_val (by rfl : envB[3]?.getD [] = z))
        ((evalBound_var envB 0).cast_val (by rfl : envB[0]?.getD [] = List.replicate (2 ^ z.length) false))).cast_val
        (by rw [List.length_replicate]; rfl)).mono (by simp only [List.length_replicate]; omega)
    have hbody_let : EvalBound
        (.ite (.isNil (.var 0))
          (.call pA (.var 2))
          (.letIn (.tail (.var 0))
            (.ite (.isNil (.ltLen (.var 5) (.var 0)))
              (.isNil (.call pK (.var 0)))
              (.letIn
                (.loop (exp2Prog (.consBit false (.var 3)))
                  (.pair (.const []) (.pair (.const []) (.const [])))
                  ber76CollStepProg)
                (.letIn (.snd (.snd (.var 0)))
                  (.ite (.isNil (.var 0))
                    (.call pA (.var 5))
                    (.isNil (.call pA (.tail (.var 0))))))))))
        (simOut :: envB) (boolToWord (ber76TagSet K A z))
        (T z.length + 64 * (2 ^ z.length) ^ 2 + 160 * 2 ^ z.length + 160) := by
      have hisnil := evalBound_isNil (evalBound_var (simOut :: envB) 0)
      cases hdec : decodeProg e with
      | none =>
        have hsim_nil : simOut = [] := by simp [simOut, hdec]
        have htag : ber76TagSet K A z = A x := by simp [ber76TagSet, hunp, hdec]
        have hcallA := evalBound_call (evalBound_var (simOut :: envB) 2)
          (evalBound_of_evalWordProg (hpA x))
        have hcallA' : EvalBound (.call pA (.var 2)) (simOut :: envB) (boolToWord (A x))
            (1 + T x.length + 1) := by simpa [envB] using hcallA
        have hTx := hmono x.length z.length hx_le_z
        rw [htag]
        exact evalBound_ite_true_mono hisnil (by simp [hsim_nil, boolToWord]) hcallA' (by omega)
      | some q =>
        cases hevq : evalWordProg q z (2 ^ z.length) with
        | none =>
          have hsim_nil : simOut = [] := by simp [simOut, hdec, hevq]
          have htag : ber76TagSet K A z = A x := by simp [ber76TagSet, hunp, hdec, hevq]
          have hcallA := evalBound_call (evalBound_var (simOut :: envB) 2)
            (evalBound_of_evalWordProg (hpA x))
          have hcallA' : EvalBound (.call pA (.var 2)) (simOut :: envB) (boolToWord (A x))
              (1 + T x.length + 1) := by simpa [envB] using hcallA
          have hTx := hmono x.length z.length hx_le_z
          rw [htag]
          exact evalBound_ite_true_mono hisnil (by simp [hsim_nil, boolToWord]) hcallA' (by omega)
        | some y =>
          have hsim_cons : simOut = true :: y := by simp [simOut, hdec, hevq]
          have hylen : y.length ≤ z.length + 2 ^ z.length := evalWordProg_output_length_le hevq
          have htail : EvalBound (.tail (.var 0)) (simOut :: envB) y (1 + 1) := by
            simpa [hsim_cons] using evalBound_tail (evalBound_var (simOut :: envB) 0)
          set envY : List Word := y :: simOut :: envB
          have hlt' : EvalBound (.isNil (.ltLen (.var 5) (.var 0))) envY
              (boolToWord (decide (y.length ≤ z.length))) (z.length + y.length + 6) := by
            have hb : (boolToWord (decide (z.length < y.length))).isEmpty =
                decide (y.length ≤ z.length) := by
              by_cases h : z.length < y.length
              · simp [h, show ¬ (y.length ≤ z.length) by omega, boolToWord]
              · simp [h, show y.length ≤ z.length by omega, boolToWord]
            have h1 := evalBound_isNil (evalBound_ltLen
              ((evalBound_var envY 5).cast_val (by rfl : envY[5]?.getD [] = z))
              ((evalBound_var envY 0).cast_val (by rfl : envY[0]?.getD [] = y)))
            exact (h1.cast_val (by rw [hb])).mono (by omega)
          have hinner : EvalBound
              (.ite (.isNil (.ltLen (.var 5) (.var 0)))
                (.isNil (.call pK (.var 0)))
                (.letIn
                  (.loop (exp2Prog (.consBit false (.var 3)))
                    (.pair (.const []) (.pair (.const []) (.const [])))
                    ber76CollStepProg)
                  (.letIn (.snd (.snd (.var 0)))
                    (.ite (.isNil (.var 0))
                      (.call pA (.var 5))
                      (.isNil (.call pA (.tail (.var 0))))))))
              envY (boolToWord (ber76TagSet K A z))
              (T z.length + 64 * (2 ^ z.length) ^ 2 + 140 * 2 ^ z.length + 140) := by
            by_cases hshr : y.length ≤ z.length
            · have htag : ber76TagSet K A z = !K y := by simp [ber76TagSet, hunp, hdec, hevq, hshr]
              have hbK : (boolToWord (K y)).isEmpty = !K y := by cases K y <;> rfl
              have hcallK' : EvalBound (.isNil (.call pK (.var 0))) envY (boolToWord (!K y))
                  (T y.length + 4) :=
                ((evalBound_isNil (evalBound_call
                  ((evalBound_var envY 0).cast_val (by rfl : envY[0]?.getD [] = y))
                  (evalBound_of_evalWordProg (hpK y)))).cast_val (by rw [hbK])).mono (by omega)
              have hTy := hmono y.length z.length hshr
              rw [htag]
              exact evalBound_ite_true_mono hlt' (by simp [hshr, boolToWord]) hcallK' (by omega)
            · have hexpx' : EvalBound (exp2Prog (.consBit false (.var 3))) envY
                  (List.replicate (2 ^ (x.length + 1)) false)
                  ((x.length + 1) * (2 * 2 ^ (x.length + 1) + 3) + 8) :=
                (evalBound_exp2Prog (evalBound_consBit (b := false)
                  ((evalBound_var envY 3).cast_val (by rfl : envY[3]?.getD [] = x)))).mono
                  (by simp only [List.length_cons]; omega)
              have hinit := evalBound_pair (evalBound_const envY [])
                (evalBound_pair (evalBound_const envY []) (evalBound_const envY []))
              let acc : Nat → Word := fun k =>
                pairWord (natToWord k)
                  (pairWord (boolToWord (decide (wordToNat x < k)))
                    (optWordToWord (ber76FirstCollision q e y (2 ^ z.length) (min k (wordToNat x)))))
              have hinit' : EvalBound (.pair (.const []) (.pair (.const []) (.const []))) envY (acc 0) 8 := by
                simpa [acc, natToWord, ber76FirstCollision, optWordToWord, boolToWord] using hinit.mono (by simp)
              have hstep : ∀ k < (List.replicate (2 ^ (x.length + 1)) false).length,
                  EvalBound ber76CollStepProg (acc k :: List.replicate k false :: envY)
                    (acc (k + 1)) (8 * 2 ^ z.length + 32 * z.length + 96) := by
                intro k hk
                rw [List.length_replicate] at hk
                simpa [acc, envY, envB, hsim_cons] using
                  evalBound_ber76CollStepProg q e x y z k hz hdec hk hylen
              have hloop := evalBound_loop acc hexpx' hinit' hstep
              rw [List.length_replicate] at hloop
              set finalAcc := acc (2 ^ (x.length + 1))
              have hmin_end : min (2 ^ (x.length + 1)) (wordToNat x) = wordToNat x :=
                Nat.min_eq_right (Nat.le_of_lt (wordToNat_lt_pow x))
              set foundEnd := optWordToWord (ber76FirstCollision q e y (2 ^ z.length) (wordToNat x))
              have hfound_end_len : foundEnd.length ≤ x.length + 1 :=
                optWord_ber76FirstCollision_length_le q e y x (2 ^ z.length) (wordToNat x) (Nat.le_refl _)
              have hfinal_len : finalAcc.length ≤ 3 * z.length + 10 := by
                have hcur_end : (natToWord (2 ^ (x.length + 1))).length ≤ x.length + 2 :=
                  natToWord_length_le_of_lt_pow (Nat.pow_lt_pow_right (by omega) (by omega))
                have hb1 := boolToWord_length_le (decide (wordToNat x < 2 ^ (x.length + 1)))
                simp only [finalAcc, acc, pairWord_length, hmin_end]
                change 2 * (natToWord (2 ^ (x.length + 1))).length +
                  (2 * (boolToWord (decide (wordToNat x < 2 ^ (x.length + 1)))).length +
                    foundEnd.length + 1) + 1 ≤ 3 * z.length + 10
                omega
              have hextr : EvalBound (.snd (.snd (.var 0))) (finalAcc :: envY) foundEnd
                  (2 * finalAcc.length + 6) := by
                have h1 := evalBound_snd (evalBound_snd
                  ((evalBound_var (finalAcc :: envY) 0).cast_val (by rfl : (finalAcc :: envY)[0]?.getD [] = finalAcc)))
                have hsnd_len : (sndWord finalAcc).length ≤ finalAcc.length := sndWord_length_le finalAcc
                exact (h1.cast_val (by simp [finalAcc, acc, hmin_end, foundEnd])).mono (by omega)
              have hres : EvalBound
                  (.ite (.isNil (.var 0)) (.call pA (.var 5)) (.isNil (.call pA (.tail (.var 0)))))
                  (foundEnd :: finalAcc :: envY) (boolToWord (ber76TagSet K A z))
                  (T z.length + 10) := by
                have hisnil_f := evalBound_isNil (evalBound_var (foundEnd :: finalAcc :: envY) 0)
                cases hfc : ber76FirstCollision q e y (2 ^ z.length) (wordToNat x) with
                | none =>
                  have hf_nil : foundEnd = [] := by simp [foundEnd, hfc, optWordToWord]
                  have htag : ber76TagSet K A z = A x := by simp [ber76TagSet, hunp, hdec, hevq, hshr, hfc]
                  have hcallA := evalBound_call (evalBound_var (foundEnd :: finalAcc :: envY) 5)
                    (evalBound_of_evalWordProg (hpA x))
                  have hcallA' : EvalBound (.call pA (.var 5)) (foundEnd :: finalAcc :: envY)
                      (boolToWord (A x)) (1 + T x.length + 1) := by simpa [envY, envB] using hcallA
                  have hTx := hmono x.length z.length hx_le_z
                  rw [htag]
                  exact evalBound_ite_true_mono hisnil_f (by simp [hf_nil, boolToWord]) hcallA' (by omega)
                | some x₀ =>
                  have hf_cons : foundEnd = true :: x₀ := by simp [foundEnd, hfc, optWordToWord]
                  have htag : ber76TagSet K A z = !A x₀ := by simp [ber76TagSet, hunp, hdec, hevq, hshr, hfc]
                  have hlt_x0 := (ber76FirstCollision_spec q e y (2 ^ z.length) (wordToNat x)).1 x₀ hfc |>.1
                  have hx0_le : x₀.length ≤ x.length := length_le_of_wordToNat_le (Nat.le_of_lt hlt_x0)
                  have htail_f : EvalBound (.tail (.var 0)) (foundEnd :: finalAcc :: envY) x₀ (1 + 1) := by
                    simpa [hf_cons] using evalBound_tail (evalBound_var (foundEnd :: finalAcc :: envY) 0)
                  have hcallA := evalBound_isNil (evalBound_call htail_f (evalBound_of_evalWordProg (hpA x₀)))
                  have hbA : (boolToWord (A x₀)).isEmpty = !A x₀ := by cases A x₀ <;> rfl
                  rw [hbA] at hcallA
                  have hTx0 := hmono x₀.length z.length (Nat.le_trans hx0_le hx_le_z)
                  rw [htag]
                  exact evalBound_ite_false_mono hisnil_f (by simp [hf_cons, boolToWord]) hcallA (by omega)
              have hlet_end := evalBound_letIn hloop (evalBound_letIn hextr hres)
              have hpow_x : 2 ^ (x.length + 1) ≤ 2 ^ z.length :=
                Nat.pow_le_pow_right (by omega) (by omega)
              have hxz : x.length + 1 ≤ 2 ^ z.length := by omega
              have hmul1 : (x.length + 1) * (2 * 2 ^ (x.length + 1) + 3) ≤
                  2 * (2 ^ z.length) ^ 2 + 3 * 2 ^ z.length := by
                have h1 : (x.length + 1) * (2 * 2 ^ (x.length + 1)) ≤ 2 ^ z.length * (2 * 2 ^ z.length) :=
                  Nat.mul_le_mul hxz (by omega)
                have h2 : (x.length + 1) * 3 ≤ 3 * 2 ^ z.length := by omega
                nlinarith
              have hmul2 : 2 ^ (x.length + 1) * (8 * 2 ^ z.length + 32 * z.length + 96) ≤
                  40 * (2 ^ z.length) ^ 2 + 96 * 2 ^ z.length := by
                have hzl : z.length ≤ 2 ^ z.length := by omega
                nlinarith
              exact evalBound_ite_false_mono hlt' (by simp [hshr, boolToWord]) hlet_end (by omega)
          exact evalBound_ite_false_mono hisnil (by simp [hsim_cons, boolToWord])
            (evalBound_letIn htail hinner) (by omega)
    have hfull := evalBound_letIn hfst (evalBound_letIn hsnd (evalBound_letIn hexp'
      (evalBound_letIn hsim' hbody_let)))
    have hmul_z : z.length * (2 * 2 ^ z.length + 3) ≤ 2 * (2 ^ z.length) ^ 2 + 3 * 2 ^ z.length := by
      have hzl : z.length ≤ 2 ^ z.length := by omega
      nlinarith
    have htop : EvalBound (ber76DiagProg pK pA) [z] (boolToWord (ber76TagSet K A z))
        (T z.length + 2 ^ (8 * (z.length + 1))) :=
      evalBound_ite_true_mono hisp (by simp [hunp, boolToWord]) hfull (by nlinarith)
    exact htop.to_evalWordProg

/-- If `K ∈ E` and `A ∈ E`, then Berman's diagonalizer `ber76TagSet K A` belongs to `E`. -/
theorem ber76TagSet_inE {K A : Lang} (hK : InE K) (hA : InE A) :
    InE (ber76TagSet K A) := by
  rcases hK with ⟨cK, pK, hpK⟩
  rcases hA with ⟨cA, pA, hpA⟩
  set cM := max (max cK cA) 8
  have hmono : ∀ a b, a ≤ b → expLinBound cM a ≤ expLinBound cM b := fun a b hab =>
    Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left cM (Nat.add_le_add_right hab 1))
  have hpK' : DecidesIn pK K (expLinBound cM) :=
    decidesIn_mono hpK (fun n => Nat.pow_le_pow_right (by omega)
      (Nat.mul_le_mul_right (n + 1) (Nat.le_trans (Nat.le_max_left cK cA) (Nat.le_max_left _ _))))
  have hpA' : DecidesIn pA A (expLinBound cM) :=
    decidesIn_mono hpA (fun n => Nat.pow_le_pow_right (by omega)
      (Nat.mul_le_mul_right (n + 1) (Nat.le_trans (Nat.le_max_right cK cA) (Nat.le_max_left _ _))))
  refine ⟨cM + 1, ber76DiagProg pK pA,
    decidesIn_mono (ber76DiagProg_decides hmono hpK' hpA') (fun n => ?_)⟩
  simp only [expLinBound]
  have h8 : 2 ^ (8 * (n + 1)) ≤ 2 ^ (cM * (n + 1)) :=
    Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right (n + 1) (Nat.le_max_right _ _))
  have hsum : (cM + 1) * (n + 1) = cM * (n + 1) + (n + 1) := by ring
  rw [hsum, pow_add]
  have h1 : 1 ≤ 2 ^ (cM * (n + 1)) := Nat.one_le_two_pow
  have h2 : 2 ≤ 2 ^ (n + 1) := by
    calc 2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (Nat.succ_pos n)
  nlinarith

/-- If `K ∈ EXP` and `A ∈ EXP`, then Berman's diagonalizer `ber76TagSet K A` belongs to `EXP`. -/
theorem ber76TagSet_inEXP {K A : Lang} (hK : InEXP K) (hA : InEXP A) :
    InEXP (ber76TagSet K A) := by
  rcases hK with ⟨cK, dK, pK, hpK⟩
  rcases hA with ⟨cA, dA, pA, hpA⟩
  set cM := max (max cK cA) 8
  set dM := max (max dK dA) 1
  have hmono : ∀ a b, a ≤ b → expPolyBound cM dM a ≤ expPolyBound cM dM b := fun a b hab =>
    Nat.pow_le_pow_right (by omega)
      (Nat.mul_le_mul_left cM (Nat.pow_le_pow_left (Nat.add_le_add_right hab 1) dM))
  have hpK' : DecidesIn pK K (expPolyBound cM dM) :=
    decidesIn_mono hpK (fun n => Nat.pow_le_pow_right (by omega)
      (Nat.mul_le_mul (Nat.le_trans (Nat.le_max_left cK cA) (Nat.le_max_left _ _))
        (Nat.pow_le_pow_right (Nat.succ_pos n)
          (Nat.le_trans (Nat.le_max_left dK dA) (Nat.le_max_left _ _)))))
  have hpA' : DecidesIn pA A (expPolyBound cM dM) :=
    decidesIn_mono hpA (fun n => Nat.pow_le_pow_right (by omega)
      (Nat.mul_le_mul (Nat.le_trans (Nat.le_max_right cK cA) (Nat.le_max_left _ _))
        (Nat.pow_le_pow_right (Nat.succ_pos n)
          (Nat.le_trans (Nat.le_max_right dK dA) (Nat.le_max_left _ _)))))
  refine ⟨cM + 1, dM, ber76DiagProg pK pA,
    decidesIn_mono (ber76DiagProg_decides hmono hpK' hpA') (fun n => ?_)⟩
  simp only [expPolyBound]
  have hnd : n + 1 ≤ (n + 1) ^ dM := by
    calc n + 1 = (n + 1) ^ 1 := by simp
      _ ≤ (n + 1) ^ dM := Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right _ _)
  have h8 : 2 ^ (8 * (n + 1)) ≤ 2 ^ (cM * (n + 1) ^ dM) :=
    Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul (Nat.le_max_right _ _) hnd)
  have hsum : (cM + 1) * (n + 1) ^ dM = cM * (n + 1) ^ dM + (n + 1) ^ dM := by ring
  rw [hsum, pow_add]
  have h1 : 1 ≤ 2 ^ (cM * (n + 1) ^ dM) := Nat.one_le_two_pow
  have h2 : 2 ≤ 2 ^ ((n + 1) ^ dM) := by
    calc 2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ ((n + 1) ^ dM) :=
        Nat.pow_le_pow_right (by omega) (Nat.one_le_pow dM _ (Nat.succ_pos n))
  nlinarith

/-- Collision-only Berman tag set (independent of `K`, for `≤_m^p`-hard sets not assumed in `E`). -/
def ber76InjTagSet (A : Lang) : Lang := fun z =>
  match unpairWord z with
  | none => false
  | some (e, x) =>
    match decodeProg e with
    | none => A x
    | some q =>
      match evalWordProg q z (2 ^ z.length) with
      | none => A x
      | some y =>
        match ber76FirstCollision q e y (2 ^ z.length) (wordToNat x) with
        | some x₀ => !A x₀
        | none => A x

/-- Concrete `WordProg` deciding `ber76InjTagSet A` given a decider `pA` for `A`. -/
def ber76InjDiagProg (pA : WordProg) : WordProg :=
  .ite (.isPair (.var 0))
    (.letIn (.fst (.var 0))
      (.letIn (.snd (.var 1))
        (.letIn (exp2Prog (.var 2))
          (.letIn (.sim (.var 2) (.var 3) (.var 0))
            (.ite (.isNil (.var 0))
              (.call pA (.var 2))
              (.letIn (.tail (.var 0))
                (.letIn
                  (.loop (exp2Prog (.consBit false (.var 3)))
                    (.pair (.const []) (.pair (.const []) (.const [])))
                    ber76CollStepProg)
                  (.letIn (.snd (.snd (.var 0)))
                    (.ite (.isNil (.var 0))
                      (.call pA (.var 5))
                      (.isNil (.call pA (.tail (.var 0)))))))))))))
    (.const [])

/-- If `A ∈ E`, then `ber76InjTagSet A` belongs to `E` without any complexity assumption on `K`. -/
theorem ber76InjTagSet_inE {A : Lang} (hA : InE A) : InE (ber76InjTagSet A) := by
  rcases hA with ⟨cA, pA, hpA⟩
  set cM := max cA 8
  have hmono : ∀ a b, a ≤ b → expLinBound cM a ≤ expLinBound cM b := fun a b hab =>
    Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left cM (Nat.add_le_add_right hab 1))
  have hpA' : DecidesIn pA A (expLinBound cM) :=
    decidesIn_mono hpA (fun n => Nat.pow_le_pow_right (by omega)
      (Nat.mul_le_mul_right (n + 1) (Nat.le_max_left cA 8)))
  refine ⟨cM + 1, ber76InjDiagProg pA, fun z => ?_⟩
  have hpow_z : z.length + 1 ≤ 2 ^ z.length := add_one_le_two_pow z.length
  have h1_pow : 1 ≤ 2 ^ z.length := Nat.one_le_two_pow
  have hsq_pos : 1 ≤ (2 ^ z.length) ^ 2 := by nlinarith
  have h2_256 : 256 * (2 ^ z.length) ^ 2 ≤ 2 ^ (8 * (z.length + 1)) := by
    have hsq : (2 ^ z.length) ^ 2 = 2 ^ (2 * z.length) := by rw [← pow_mul, Nat.mul_comm]
    rw [hsq]
    have h256 : 256 = 2 ^ 8 := by decide
    rw [h256, ← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have h8 : 2 ^ (8 * (z.length + 1)) ≤ expLinBound cM z.length :=
    Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right (z.length + 1) (Nat.le_max_right cA 8))
  have htot_bound : expLinBound cM z.length + 2 ^ (8 * (z.length + 1)) ≤
      expLinBound (cM + 1) z.length := by
    simp only [expLinBound] at h8 ⊢
    have hsum : (cM + 1) * (z.length + 1) = cM * (z.length + 1) + (z.length + 1) := by ring
    rw [hsum, pow_add]
    have h1 : 1 ≤ 2 ^ (cM * (z.length + 1)) := Nat.one_le_two_pow
    have h2 : 2 ≤ 2 ^ (z.length + 1) := by
      calc 2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ (z.length + 1) := Nat.pow_le_pow_right (by omega) (Nat.succ_pos z.length)
    nlinarith
  have hisp := evalBound_isPair (evalBound_var [z] 0)
  simp only [List.getElem?_cons_zero, Option.getD_some] at hisp
  cases hunp : unpairWord z with
  | none =>
    have htag : ber76InjTagSet A z = false := by simp [ber76InjTagSet, hunp]
    rw [htag]
    exact (evalBound_ite_false_mono hisp (by simp [hunp, boolToWord])
      (evalBound_const [z] []) (by simp; nlinarith) :
      EvalBound (ber76InjDiagProg pA) [z] (boolToWord false) (expLinBound (cM + 1) z.length)).to_evalWordProg
  | some p =>
    rcases p with ⟨e, x⟩
    have hz : z = pairWord e x := unpairWord_sound hunp
    have hz_len : z.length = 2 * e.length + x.length + 1 := by rw [hz, pairWord_length]
    have hx_le_z : x.length ≤ z.length := by omega
    have he_le_z : e.length ≤ z.length := by omega
    have hfst : EvalBound (.fst (.var 0)) [z] e (1 + z.length + 1) := by
      simpa [hz] using evalBound_fst (evalBound_var [z] 0)
    have hsnd : EvalBound (.snd (.var 1)) [e, z] x (1 + z.length + 1) := by
      simpa [hz] using evalBound_snd (evalBound_var [e, z] 1)
    have hexp' : EvalBound (exp2Prog (.var 2)) [x, e, z] (List.replicate (2 ^ z.length) false)
        (z.length * (2 * 2 ^ z.length + 3) + 6) :=
      (evalBound_exp2Prog ((evalBound_var [x, e, z] 2).cast_val (by rfl : [x, e, z][2]?.getD [] = z))).mono
        (by omega)
    set envB : List Word := [List.replicate (2 ^ z.length) false, x, e, z]
    set simOut : Word := match decodeProg e with
      | none => []
      | some q => match evalWordProg q z (2 ^ z.length) with
        | none => []
        | some y => true :: y
    have hsim' : EvalBound (.sim (.var 2) (.var 3) (.var 0)) envB simOut
        (e.length + z.length + 2 ^ z.length + 6) :=
      ((evalBound_sim
        ((evalBound_var envB 2).cast_val (by rfl : envB[2]?.getD [] = e))
        ((evalBound_var envB 3).cast_val (by rfl : envB[3]?.getD [] = z))
        ((evalBound_var envB 0).cast_val (by rfl : envB[0]?.getD [] = List.replicate (2 ^ z.length) false))).cast_val
        (by rw [List.length_replicate]; rfl)).mono (by simp only [List.length_replicate]; omega)
    have hbody_let : EvalBound
        (.ite (.isNil (.var 0))
          (.call pA (.var 2))
          (.letIn (.tail (.var 0))
            (.letIn
              (.loop (exp2Prog (.consBit false (.var 3)))
                (.pair (.const []) (.pair (.const []) (.const [])))
                ber76CollStepProg)
              (.letIn (.snd (.snd (.var 0)))
                (.ite (.isNil (.var 0))
                  (.call pA (.var 5))
                  (.isNil (.call pA (.tail (.var 0)))))))))
        (simOut :: envB) (boolToWord (ber76InjTagSet A z))
        (expLinBound cM z.length + 64 * (2 ^ z.length) ^ 2 + 160 * 2 ^ z.length + 160) := by
      have hisnil := evalBound_isNil (evalBound_var (simOut :: envB) 0)
      cases hdec : decodeProg e with
      | none =>
        have hsim_nil : simOut = [] := by simp [simOut, hdec]
        have htag : ber76InjTagSet A z = A x := by simp [ber76InjTagSet, hunp, hdec]
        have hcallA := evalBound_call (evalBound_var (simOut :: envB) 2)
          (evalBound_of_evalWordProg (hpA' x))
        have hcallA' : EvalBound (.call pA (.var 2)) (simOut :: envB) (boolToWord (A x))
            (1 + expLinBound cM x.length + 1) := by simpa [envB] using hcallA
        have hTx := hmono x.length z.length hx_le_z
        rw [htag]
        exact evalBound_ite_true_mono hisnil (by simp [hsim_nil, boolToWord]) hcallA' (by omega)
      | some q =>
        cases hevq : evalWordProg q z (2 ^ z.length) with
        | none =>
          have hsim_nil : simOut = [] := by simp [simOut, hdec, hevq]
          have htag : ber76InjTagSet A z = A x := by simp [ber76InjTagSet, hunp, hdec, hevq]
          have hcallA := evalBound_call (evalBound_var (simOut :: envB) 2)
            (evalBound_of_evalWordProg (hpA' x))
          have hcallA' : EvalBound (.call pA (.var 2)) (simOut :: envB) (boolToWord (A x))
              (1 + expLinBound cM x.length + 1) := by simpa [envB] using hcallA
          have hTx := hmono x.length z.length hx_le_z
          rw [htag]
          exact evalBound_ite_true_mono hisnil (by simp [hsim_nil, boolToWord]) hcallA' (by omega)
        | some y =>
          have hsim_cons : simOut = true :: y := by simp [simOut, hdec, hevq]
          have hylen : y.length ≤ z.length + 2 ^ z.length := evalWordProg_output_length_le hevq
          have htail : EvalBound (.tail (.var 0)) (simOut :: envB) y (1 + 1) := by
            simpa [hsim_cons] using evalBound_tail (evalBound_var (simOut :: envB) 0)
          set envY : List Word := y :: simOut :: envB
          have hexpx' : EvalBound (exp2Prog (.consBit false (.var 3))) envY
              (List.replicate (2 ^ (x.length + 1)) false)
              ((x.length + 1) * (2 * 2 ^ (x.length + 1) + 3) + 8) :=
            (evalBound_exp2Prog (evalBound_consBit (b := false)
              ((evalBound_var envY 3).cast_val (by rfl : envY[3]?.getD [] = x)))).mono
              (by simp only [List.length_cons]; omega)
          have hinit := evalBound_pair (evalBound_const envY [])
            (evalBound_pair (evalBound_const envY []) (evalBound_const envY []))
          let acc : Nat → Word := fun k =>
            pairWord (natToWord k)
              (pairWord (boolToWord (decide (wordToNat x < k)))
                (optWordToWord (ber76FirstCollision q e y (2 ^ z.length) (min k (wordToNat x)))))
          have hinit' : EvalBound (.pair (.const []) (.pair (.const []) (.const []))) envY (acc 0) 8 := by
            simpa [acc, natToWord, ber76FirstCollision, optWordToWord, boolToWord] using hinit.mono (by simp)
          have hstep : ∀ k < (List.replicate (2 ^ (x.length + 1)) false).length,
              EvalBound ber76CollStepProg (acc k :: List.replicate k false :: envY)
                (acc (k + 1)) (8 * 2 ^ z.length + 32 * z.length + 96) := by
            intro k hk
            rw [List.length_replicate] at hk
            simpa [acc, envY, envB, hsim_cons] using
              evalBound_ber76CollStepProg q e x y z k hz hdec hk hylen
          have hloop := evalBound_loop acc hexpx' hinit' hstep
          rw [List.length_replicate] at hloop
          set finalAcc := acc (2 ^ (x.length + 1))
          have hmin_end : min (2 ^ (x.length + 1)) (wordToNat x) = wordToNat x :=
            Nat.min_eq_right (Nat.le_of_lt (wordToNat_lt_pow x))
          set foundEnd := optWordToWord (ber76FirstCollision q e y (2 ^ z.length) (wordToNat x))
          have hfound_end_len : foundEnd.length ≤ x.length + 1 :=
            optWord_ber76FirstCollision_length_le q e y x (2 ^ z.length) (wordToNat x) (Nat.le_refl _)
          have hfinal_len : finalAcc.length ≤ 3 * z.length + 10 := by
            have hcur_end : (natToWord (2 ^ (x.length + 1))).length ≤ x.length + 2 :=
              natToWord_length_le_of_lt_pow (Nat.pow_lt_pow_right (by omega) (by omega))
            have hb1 := boolToWord_length_le (decide (wordToNat x < 2 ^ (x.length + 1)))
            simp only [finalAcc, acc, pairWord_length, hmin_end]
            change 2 * (natToWord (2 ^ (x.length + 1))).length +
              (2 * (boolToWord (decide (wordToNat x < 2 ^ (x.length + 1)))).length +
                foundEnd.length + 1) + 1 ≤ 3 * z.length + 10
            omega
          have hextr : EvalBound (.snd (.snd (.var 0))) (finalAcc :: envY) foundEnd
              (2 * finalAcc.length + 6) := by
            have h1 := evalBound_snd (evalBound_snd
              ((evalBound_var (finalAcc :: envY) 0).cast_val (by rfl : (finalAcc :: envY)[0]?.getD [] = finalAcc)))
            have hsnd_len : (sndWord finalAcc).length ≤ finalAcc.length := sndWord_length_le finalAcc
            exact (h1.cast_val (by simp [finalAcc, acc, hmin_end, foundEnd])).mono (by omega)
          have hres : EvalBound
              (.ite (.isNil (.var 0)) (.call pA (.var 5)) (.isNil (.call pA (.tail (.var 0)))))
              (foundEnd :: finalAcc :: envY) (boolToWord (ber76InjTagSet A z))
              (expLinBound cM z.length + 10) := by
            have hisnil_f := evalBound_isNil (evalBound_var (foundEnd :: finalAcc :: envY) 0)
            cases hfc : ber76FirstCollision q e y (2 ^ z.length) (wordToNat x) with
            | none =>
              have hf_nil : foundEnd = [] := by simp [foundEnd, hfc, optWordToWord]
              have htag : ber76InjTagSet A z = A x := by simp [ber76InjTagSet, hunp, hdec, hevq, hfc]
              have hcallA := evalBound_call (evalBound_var (foundEnd :: finalAcc :: envY) 5)
                (evalBound_of_evalWordProg (hpA' x))
              have hcallA' : EvalBound (.call pA (.var 5)) (foundEnd :: finalAcc :: envY)
                  (boolToWord (A x)) (1 + expLinBound cM x.length + 1) := by simpa [envY, envB] using hcallA
              have hTx := hmono x.length z.length hx_le_z
              rw [htag]
              exact evalBound_ite_true_mono hisnil_f (by simp [hf_nil, boolToWord]) hcallA' (by omega)
            | some x₀ =>
              have hf_cons : foundEnd = true :: x₀ := by simp [foundEnd, hfc, optWordToWord]
              have htag : ber76InjTagSet A z = !A x₀ := by simp [ber76InjTagSet, hunp, hdec, hevq, hfc]
              have hlt_x0 := (ber76FirstCollision_spec q e y (2 ^ z.length) (wordToNat x)).1 x₀ hfc |>.1
              have hx0_le : x₀.length ≤ x.length := length_le_of_wordToNat_le (Nat.le_of_lt hlt_x0)
              have htail_f : EvalBound (.tail (.var 0)) (foundEnd :: finalAcc :: envY) x₀ (1 + 1) := by
                simpa [hf_cons] using evalBound_tail (evalBound_var (foundEnd :: finalAcc :: envY) 0)
              have hcallA := evalBound_isNil (evalBound_call htail_f (evalBound_of_evalWordProg (hpA' x₀)))
              have hbA : (boolToWord (A x₀)).isEmpty = !A x₀ := by cases A x₀ <;> rfl
              rw [hbA] at hcallA
              have hTx0 := hmono x₀.length z.length (Nat.le_trans hx0_le hx_le_z)
              rw [htag]
              exact evalBound_ite_false_mono hisnil_f (by simp [hf_cons, boolToWord]) hcallA (by omega)
          have hlet_end := evalBound_letIn hloop (evalBound_letIn hextr hres)
          have hpow_x : 2 ^ (x.length + 1) ≤ 2 ^ z.length :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have hxz : x.length + 1 ≤ 2 ^ z.length := by omega
          have hmul1 : (x.length + 1) * (2 * 2 ^ (x.length + 1) + 3) ≤
              2 * (2 ^ z.length) ^ 2 + 3 * 2 ^ z.length := by
            have h1 : (x.length + 1) * (2 * 2 ^ (x.length + 1)) ≤ 2 ^ z.length * (2 * 2 ^ z.length) :=
              Nat.mul_le_mul hxz (by omega)
            have h2 : (x.length + 1) * 3 ≤ 3 * 2 ^ z.length := by omega
            nlinarith
          have hmul2 : 2 ^ (x.length + 1) * (8 * 2 ^ z.length + 32 * z.length + 96) ≤
              40 * (2 ^ z.length) ^ 2 + 96 * 2 ^ z.length := by
            have hzl : z.length ≤ 2 ^ z.length := by omega
            nlinarith
          exact evalBound_ite_false_mono hisnil (by simp [hsim_cons, boolToWord])
            (evalBound_letIn htail hlet_end) (by omega)
    have hfull := evalBound_letIn hfst (evalBound_letIn hsnd (evalBound_letIn hexp'
      (evalBound_letIn hsim' hbody_let)))
    have hmul_z : z.length * (2 * 2 ^ z.length + 3) ≤ 2 * (2 ^ z.length) ^ 2 + 3 * 2 ^ z.length := by
      have hzl : z.length ≤ 2 ^ z.length := by omega
      nlinarith
    have htop : EvalBound (ber76InjDiagProg pA) [z] (boolToWord (ber76InjTagSet A z))
        (expLinBound (cM + 1) z.length) :=
      evalBound_ite_true_mono hisp (by simp [hunp, boolToWord]) hfull (by nlinarith)
    exact htop.to_evalWordProg

/-! ## Section 2: Flagship Theorem 1 (`≤_{1-1,li}^p` Reductions to `E`/`EXP`-Complete Sets) -/

/-- Padded second-component wrapper language `paddedSndLang A u` accepting `pairWord pad x` iff `A x`. -/
def paddedSndLang (A : Lang) : Lang := fun u =>
  if (unpairWord u).isSome then A (sndWord u) else false

/-- `paddedSndLang A` agrees with `A x` on `pairWord pad x`. -/
@[simp] theorem paddedSndLang_pairWord (A : Lang) (pad x : Word) :
    paddedSndLang A (pairWord pad x) = A x := by
  simp [paddedSndLang]

/-- If `A ∈ E`, then `paddedSndLang A ∈ E`. -/
theorem paddedSndLang_inE {A : Lang} (hA : InE A) : InE (paddedSndLang A) := by
  rcases hA with ⟨c, pA, hpA⟩
  refine ⟨c + 4, .ite (.isPair (.var 0)) (.call pA (.snd (.var 0))) (.const []), fun u => ?_⟩
  have hisp := evalBound_isPair (evalBound_var [u] 0)
  simp only [List.getElem?_cons_zero, Option.getD_some] at hisp
  have hbound : 2 * u.length + expLinBound c u.length + 12 ≤ expLinBound (c + 4) u.length := by
    simp only [expLinBound]
    have hu : u.length + 1 ≤ 2 ^ u.length := add_one_le_two_pow u.length
    have h1 : 1 ≤ 2 ^ (c * (u.length + 1)) := Nat.one_le_two_pow
    have h16 : 16 * 2 ^ u.length ≤ 2 ^ (4 * (u.length + 1)) := by
      have h16e : 16 * 2 ^ u.length = 2 ^ (u.length + 4) := by
        rw [show (16 : Nat) = 2 ^ 4 by decide, ← pow_add, Nat.add_comm]
      rw [h16e]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hsum : (c + 4) * (u.length + 1) = c * (u.length + 1) + 4 * (u.length + 1) := by ring
    have h16b : 16 ≤ 2 ^ (4 * (u.length + 1)) := by
      calc 16 = 2 ^ 4 := by decide
        _ ≤ 2 ^ (4 * (u.length + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [hsum, pow_add]; nlinarith
  cases hunp : unpairWord u with
  | none =>
    simp only [paddedSndLang, hunp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    exact (evalBound_ite_false_mono hisp (by simp [hunp, boolToWord])
      (evalBound_const [u] []) (by simp; omega) :
      EvalBound _ [u] (boolToWord false) (expLinBound (c + 4) u.length)).to_evalWordProg
  | some p =>
    have hsnd := evalBound_snd (evalBound_var [u] 0)
    simp only [List.getElem?_cons_zero, Option.getD_some] at hsnd
    have hcall := evalBound_call hsnd (evalBound_of_evalWordProg (hpA (sndWord u)))
    have hlen : (sndWord u).length ≤ u.length := sndWord_length_le u
    have hmon : expLinBound c (sndWord u).length ≤ expLinBound c u.length :=
      Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left c (Nat.add_le_add_right hlen 1))
    simp only [paddedSndLang, hunp, Option.isSome_some, ↓reduceIte]
    exact (evalBound_ite_true_mono hisp (by simp [hunp, boolToWord]) hcall (by omega) :
      EvalBound _ [u] (boolToWord (A (sndWord u))) (expLinBound (c + 4) u.length)).to_evalWordProg

/-- If `A ∈ EXP`, then `paddedSndLang A ∈ EXP`. -/
theorem paddedSndLang_inEXP {A : Lang} (hA : InEXP A) : InEXP (paddedSndLang A) := by
  rcases hA with ⟨c, d, pA, hpA⟩
  set dM := max d 1
  refine ⟨c + 4, dM, .ite (.isPair (.var 0)) (.call pA (.snd (.var 0))) (.const []), fun u => ?_⟩
  have hisp := evalBound_isPair (evalBound_var [u] 0)
  simp only [List.getElem?_cons_zero, Option.getD_some] at hisp
  have hnd : u.length + 1 ≤ (u.length + 1) ^ dM := by
    calc u.length + 1 = (u.length + 1) ^ 1 := by simp
      _ ≤ (u.length + 1) ^ dM := Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_right d 1)
  have hbound : 2 * u.length + expPolyBound c d u.length + 12 ≤ expPolyBound (c + 4) dM u.length := by
    simp only [expPolyBound]
    have hle1 : 2 ^ (c * (u.length + 1) ^ d) ≤ 2 ^ (c * (u.length + 1) ^ dM) :=
      Nat.pow_le_pow_right (by omega)
        (Nat.mul_le_mul_left c (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_left d 1)))
    have hsum : (c + 4) * (u.length + 1) ^ dM = c * (u.length + 1) ^ dM + 4 * (u.length + 1) ^ dM := by ring
    have hu : u.length + 1 ≤ 2 ^ u.length := add_one_le_two_pow u.length
    have h16u : 16 * 2 ^ u.length ≤ 2 ^ (4 * (u.length + 1) ^ dM) := by
      have h16e : 16 * 2 ^ u.length = 2 ^ (u.length + 4) := by
        rw [show (16 : Nat) = 2 ^ 4 by decide, ← pow_add, Nat.add_comm]
      rw [h16e]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have h16 : 16 ≤ 2 ^ (4 * (u.length + 1) ^ dM) := by
      calc 16 = 2 ^ 4 := by decide
        _ ≤ 2 ^ (4 * (u.length + 1) ^ dM) := Nat.pow_le_pow_right (by omega) (by omega)
    have h1p : 1 ≤ 2 ^ (c * (u.length + 1) ^ dM) := Nat.one_le_two_pow
    rw [hsum, pow_add]; nlinarith
  cases hunp : unpairWord u with
  | none =>
    simp only [paddedSndLang, hunp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    exact (evalBound_ite_false_mono hisp (by simp [hunp, boolToWord])
      (evalBound_const [u] []) (by simp; omega) :
      EvalBound _ [u] (boolToWord false) (expPolyBound (c + 4) dM u.length)).to_evalWordProg
  | some p =>
    have hsnd := evalBound_snd (evalBound_var [u] 0)
    simp only [List.getElem?_cons_zero, Option.getD_some] at hsnd
    have hcall := evalBound_call hsnd (evalBound_of_evalWordProg (hpA (sndWord u)))
    have hlen : (sndWord u).length ≤ u.length := sndWord_length_le u
    have hmon : expPolyBound c d (sndWord u).length ≤ expPolyBound c d u.length :=
      Nat.pow_le_pow_right (by omega)
        (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) d))
    simp only [paddedSndLang, hunp, Option.isSome_some, ↓reduceIte]
    exact (evalBound_ite_true_mono hisp (by simp [hunp, boolToWord]) hcall (by omega) :
      EvalBound _ [u] (boolToWord (A (sndWord u))) (expPolyBound (c + 4) dM u.length)).to_evalWordProg

/-- **Berman's Core Self-Diagonalization Lemma:** If `f` (computed by `p` in time `polyBound c d`)
many-one reduces `ber76TagSet K A'` to `K`, then above the polynomial-vs.-exponential threshold `N₀`,
`f (pairWord (encodeProg p) u)` never shrinks, never collides with any smaller `u'`, and agrees
with `A' u`. -/
theorem ber76_tag_no_shrink_no_collision {K A' : Lang} {f : Word → Word} {p : WordProg} {c d N₀ : Nat}
    (hp : ComputesIn p f (polyBound c d))
    (hred : ∀ z, ber76TagSet K A' z = K (f z))
    (hN₀ : ∀ m ≥ N₀, polyBound c d m ≤ 2 ^ m) :
    ∀ u : Word, N₀ ≤ (pairWord (encodeProg p) u).length →
      (pairWord (encodeProg p) u).length < (f (pairWord (encodeProg p) u)).length ∧
      (∀ u' : Word, wordToNat u' < wordToNat u →
        f (pairWord (encodeProg p) u') ≠ f (pairWord (encodeProg p) u)) ∧
      A' u = K (f (pairWord (encodeProg p) u)) := by
  intro u hu
  set e := encodeProg p
  set z := pairWord e u
  set y := f z
  have hdec : decodeProg e = some p := decodeProg_encodeProg p
  have hevz : evalWordProg p z (2 ^ z.length) = some y :=
    evalWordProg_fuel_mono (hp z) (hN₀ z.length hu)
  have hnoshrink : z.length < y.length := by
    by_contra hle
    have hshr : y.length ≤ (pairWord e u).length := by change y.length ≤ z.length; omega
    have htag : ber76TagSet K A' z = !K y := by
      simp only [ber76TagSet, z, unpairWord_pairWord, hdec]
      rw [show evalWordProg p (pairWord e u) (2 ^ (pairWord e u).length) = some y from hevz]
      simp only [hshr, ↓reduceIte]
    have hK := hred z
    rw [htag] at hK
    cases hKy : K y <;> simp [y, hKy] at hK
  have hnocoll : ∀ u' : Word, wordToNat u' < wordToNat u → f (pairWord e u') ≠ y := by
    intro u' hu' hcol
    have hlen_u' : u'.length ≤ u.length := length_le_of_wordToNat_le (Nat.le_of_lt hu')
    have hlen_z' : (pairWord e u').length ≤ z.length := by simp [z, pairWord_length]; omega
    have hpoly_le : polyBound c d (pairWord e u').length ≤ 2 ^ z.length := by
      have h1 : polyBound c d (pairWord e u').length ≤ polyBound c d z.length :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hlen_z' 1) d)
      exact Nat.le_trans h1 (hN₀ z.length hu)
    have hevu' : evalWordProg p (pairWord e u') (2 ^ z.length) = some y := by
      rw [← hcol]
      exact evalWordProg_fuel_mono (hp (pairWord e u')) hpoly_le
    cases hfc : ber76FirstCollision p e y (2 ^ z.length) (wordToNat u) with
    | none =>
      exact (ber76FirstCollision_spec p e y (2 ^ z.length) (wordToNat u)).2 hfc u' hu' hevu'
    | some x₀ =>
      obtain ⟨hx0_lt, hx0_ev, hx0_min⟩ :=
        (ber76FirstCollision_spec p e y (2 ^ z.length) (wordToNat u)).1 x₀ hfc
      have hnoshr_p : ¬ (y.length ≤ (pairWord e u).length) := by
        change ¬ (y.length ≤ z.length); omega
      have htag_z : ber76TagSet K A' z = !A' x₀ := by
        simp only [ber76TagSet, z, unpairWord_pairWord, hdec]
        rw [show evalWordProg p (pairWord e u) (2 ^ (pairWord e u).length) = some y from hevz]
        simp only [hnoshr_p, ↓reduceIte]
        rw [show ber76FirstCollision p e y (2 ^ (pairWord e u).length) (wordToNat u) = some x₀ from hfc]
      have hfx0 : f (pairWord e x₀) = y :=
        evalWordProg_deterministic (hp (pairWord e x₀)) hx0_ev
      set z₀ := pairWord e x₀
      have hz0_le : z₀.length ≤ z.length := by
        have hx0_len := length_le_of_wordToNat_le (Nat.le_of_lt hx0_lt)
        simp [z₀, z, pairWord_length]; omega
      have htag_z0 : ber76TagSet K A' z₀ = A' x₀ := by
        simp only [ber76TagSet, z₀, unpairWord_pairWord, hdec]
        cases hevz0 : evalWordProg p (pairWord e x₀) (2 ^ (pairWord e x₀).length) with
        | none => rfl
        | some y₀ =>
          have hy0 : y₀ = y := by
            have := evalWordProg_deterministic hevz0 (hp (pairWord e x₀))
            rw [this, hfx0]
          subst hy0
          have hnoshr0 : ¬ (y.length ≤ (pairWord e x₀).length) := by
            change ¬ (y.length ≤ z₀.length); omega
          simp only [hnoshr0, ↓reduceIte]
          cases hfc0 : ber76FirstCollision p e y (2 ^ (pairWord e x₀).length) (wordToNat x₀) with
          | none => rfl
          | some x₁ =>
            obtain ⟨hx1_lt, hx1_ev, _⟩ :=
              (ber76FirstCollision_spec p e y (2 ^ (pairWord e x₀).length) (wordToNat x₀)).1 x₁ hfc0
            have hpow_le : 2 ^ (pairWord e x₀).length ≤ 2 ^ z.length :=
              Nat.pow_le_pow_right (by omega) hz0_le
            exact False.elim (hx0_min x₁ hx1_lt (evalWordProg_fuel_mono hx1_ev hpow_le))
      have hKz := hred z
      have hKz0 := hred z₀
      rw [htag_z] at hKz
      rw [htag_z0] at hKz0
      change (!A' x₀) = K y at hKz
      rw [show f z₀ = y from hfx0] at hKz0
      rw [← hKz0] at hKz
      cases A' x₀ <;> simp at hKz
  have hfc_none : ber76FirstCollision p e y (2 ^ z.length) (wordToNat u) = none := by
    cases hfc : ber76FirstCollision p e y (2 ^ z.length) (wordToNat u) with
    | none => rfl
    | some x₀ =>
      obtain ⟨hx0_lt, hx0_ev, _⟩ :=
        (ber76FirstCollision_spec p e y (2 ^ z.length) (wordToNat u)).1 x₀ hfc
      have hfx0 : f (pairWord e x₀) = y := evalWordProg_deterministic (hp (pairWord e x₀)) hx0_ev
      exact False.elim (hnocoll x₀ hx0_lt hfx0)
  have htag_ok : ber76TagSet K A' z = A' u := by
    have hnoshr_p : ¬ (y.length ≤ (pairWord e u).length) := by
      change ¬ (y.length ≤ z.length); omega
    simp only [ber76TagSet, z, unpairWord_pairWord, hdec]
    rw [show evalWordProg p (pairWord e u) (2 ^ (pairWord e u).length) = some y from hevz]
    simp only [hnoshr_p, ↓reduceIte]
    rw [show ber76FirstCollision p e y (2 ^ (pairWord e u).length) (wordToNat u) = none from hfc_none]
  exact ⟨hnoshrink, hnocoll, by rw [← htag_ok, hred z]⟩

/-- Helper turning a many-one reduction from `ber76TagSet K (paddedSndLang A)` to `K` into
a global `≤_{1-1,li}^p` reduction `A ≤_{1-1,li}^p K`. -/
theorem isInjLengthIncRed_of_tagRed {K A : Lang}
    (hred : PolyManyOneRed (ber76TagSet K (paddedSndLang A)) K) :
    IsInjLengthIncRed A K := by
  rcases hred with ⟨f, ⟨p, c, d, hp⟩, hrf⟩
  rcases exists_poly_le_two_pow c d with ⟨N₀, hN₀⟩
  set e := encodeProg p
  set pad := List.replicate N₀ false
  let g : Word → Word := fun x => f (pairWord e (pairWord pad x))
  have hkey := ber76_tag_no_shrink_no_collision hp hrf hN₀
  have hge : ∀ x : Word, N₀ ≤ (pairWord e (pairWord pad x)).length := fun x => by
    simp [pad, pairWord_length]; omega
  refine ⟨g, polyFn_comp ⟨p, c, d, hp⟩ (polyFn_pairConst e (polyFn_pairConst pad polyFn_id)),
    ?_, ?_, ?_⟩
  · intro x₁ x₂ hg
    by_contra hne
    set u₁ := pairWord pad x₁
    set u₂ := pairWord pad x₂
    have hu_ne : u₁ ≠ u₂ := fun h => hne (pairWord_injective h).2
    have hwn_ne : wordToNat u₁ ≠ wordToNat u₂ := fun h => hu_ne (wordToNat_injective h)
    rcases Nat.lt_or_gt_of_ne hwn_ne with hlt | hgt
    · exact (hkey u₂ (hge x₂)).2.1 u₁ hlt hg
    · exact (hkey u₁ (hge x₁)).2.1 u₂ hgt hg.symm
  · intro x
    have hlen := (hkey (pairWord pad x) (hge x)).1
    have hpx : x.length < (pairWord e (pairWord pad x)).length := by simp only [pairWord_length]; omega
    exact Nat.lt_trans hpx hlen
  · intro x
    have hA := (hkey (pairWord pad x) (hge x)).2.2
    simpa [g, paddedSndLang_pairWord] using hA

/-- **Flagship Theorem 1 (Berman 1976 — `E`-Complete Sets Reduce `≤_{1-1,li}^p`):**
If `K` is `≤_m^p`-complete for `E`, then every `A ∈ E` reduces to `K` via a one-to-one,
strictly length-increasing polynomial-time reduction (`A ≤_{1-1,li}^p K`). -/
theorem ber76_e_complete_reduces_one_one_li {K : Lang} (hK : IsMCompleteE K) :
    ∀ A : Lang, InE A → IsInjLengthIncRed A K := by
  intro A hA
  have hD : InE (ber76TagSet K (paddedSndLang A)) :=
    ber76TagSet_inE hK.1 (paddedSndLang_inE hA)
  exact isInjLengthIncRed_of_tagRed (hK.2 _ hD)

/-- **Flagship Theorem 1 (Berman 1976 — `EXP`-Complete Sets Reduce `≤_{1-1,li}^p`):**
If `K` is `≤_m^p`-complete for `EXP`, then every `A ∈ EXP` reduces to `K` via a one-to-one,
strictly length-increasing polynomial-time reduction (`A ≤_{1-1,li}^p K`). -/
theorem ber76_exp_complete_reduces_one_one_li {K : Lang} (hK : IsMCompleteEXP K) :
    ∀ A : Lang, InEXP A → IsInjLengthIncRed A K := by
  intro A hA
  have hD : InEXP (ber76TagSet K (paddedSndLang A)) :=
    ber76TagSet_inEXP hK.1 (paddedSndLang_inEXP hA)
  exact isInjLengthIncRed_of_tagRed (hK.2 _ hD)

/-- **Berman (1976) `≤_{1-1}^p` Reduction for Arbitrary `≤_m^p`-Hard Sets for `E`:**
Even without assuming `K ∈ E`, every `≤_m^p`-hard set `K` for `E` receives a one-to-one
polynomial-time reduction (`A ≤_{1-1}^p K`) from every `A ∈ E`. -/
theorem ber76_e_hard_reduces_one_one {K : Lang} (hK : IsMHardE K) :
    ∀ A : Lang, InE A → PolyOneOneRed A K := by
  intro A hA
  set A' := paddedSndLang A
  have hD : InE (ber76InjTagSet A') := ber76InjTagSet_inE (paddedSndLang_inE hA)
  rcases hK _ hD with ⟨f, ⟨p, c, d, hp⟩, hrf⟩
  rcases exists_poly_le_two_pow c d with ⟨N₀, hN₀⟩
  set e := encodeProg p
  set pad := List.replicate N₀ false
  have hdec : decodeProg e = some p := decodeProg_encodeProg p
  have hkey : ∀ u : Word, N₀ ≤ (pairWord e u).length →
      (∀ u' : Word, wordToNat u' < wordToNat u → f (pairWord e u') ≠ f (pairWord e u)) ∧
      A' u = K (f (pairWord e u)) := by
    intro u hu
    set z := pairWord e u
    set y := f z
    have hevz : evalWordProg p z (2 ^ z.length) = some y :=
      evalWordProg_fuel_mono (hp z) (hN₀ z.length hu)
    have hnocoll : ∀ u' : Word, wordToNat u' < wordToNat u → f (pairWord e u') ≠ y := by
      intro u' hu' hcol
      have hlen_z' : (pairWord e u').length ≤ z.length := by
        have := length_le_of_wordToNat_le (Nat.le_of_lt hu')
        simp [z, pairWord_length]; omega
      have hpoly_le : polyBound c d (pairWord e u').length ≤ 2 ^ z.length :=
        Nat.le_trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hlen_z' 1) d))
          (hN₀ z.length hu)
      have hevu' : evalWordProg p (pairWord e u') (2 ^ z.length) = some y := by
        rw [← hcol]; exact evalWordProg_fuel_mono (hp (pairWord e u')) hpoly_le
      cases hfc : ber76FirstCollision p e y (2 ^ z.length) (wordToNat u) with
      | none =>
        exact (ber76FirstCollision_spec p e y (2 ^ z.length) (wordToNat u)).2 hfc u' hu' hevu'
      | some x₀ =>
        obtain ⟨hx0_lt, hx0_ev, hx0_min⟩ :=
          (ber76FirstCollision_spec p e y (2 ^ z.length) (wordToNat u)).1 x₀ hfc
        have htag_z : ber76InjTagSet A' z = !A' x₀ := by
          simp only [ber76InjTagSet, z, unpairWord_pairWord, hdec]
          rw [show evalWordProg p (pairWord e u) (2 ^ (pairWord e u).length) = some y from hevz]
          dsimp only
          rw [show ber76FirstCollision p e y (2 ^ (pairWord e u).length) (wordToNat u) = some x₀ from hfc]
        have hfx0 : f (pairWord e x₀) = y := evalWordProg_deterministic (hp (pairWord e x₀)) hx0_ev
        set z₀ := pairWord e x₀
        have hz0_le : z₀.length ≤ z.length := by
          have := length_le_of_wordToNat_le (Nat.le_of_lt hx0_lt)
          simp [z₀, z, pairWord_length]; omega
        have htag_z0 : ber76InjTagSet A' z₀ = A' x₀ := by
          simp only [ber76InjTagSet, z₀, unpairWord_pairWord, hdec]
          cases hevz0 : evalWordProg p (pairWord e x₀) (2 ^ (pairWord e x₀).length) with
          | none => rfl
          | some y₀ =>
            have hy0 : y₀ = y := by
              rw [evalWordProg_deterministic hevz0 (hp (pairWord e x₀)), hfx0]
            subst hy0
            dsimp only
            cases hfc0 : ber76FirstCollision p e y (2 ^ (pairWord e x₀).length) (wordToNat x₀) with
            | none => rfl
            | some x₁ =>
              obtain ⟨hx1_lt, hx1_ev, _⟩ :=
                (ber76FirstCollision_spec p e y (2 ^ (pairWord e x₀).length) (wordToNat x₀)).1 x₁ hfc0
              have hpow_le : 2 ^ (pairWord e x₀).length ≤ 2 ^ z.length :=
                Nat.pow_le_pow_right (by omega) hz0_le
              exact False.elim (hx0_min x₁ hx1_lt (evalWordProg_fuel_mono hx1_ev hpow_le))
        have hKz := hrf z
        have hKz0 := hrf z₀
        rw [htag_z] at hKz; rw [htag_z0] at hKz0
        change (!A' x₀) = K y at hKz
        rw [show f z₀ = y from hfx0] at hKz0
        rw [← hKz0] at hKz
        cases A' x₀ <;> simp at hKz
    have hfc_none : ber76FirstCollision p e y (2 ^ z.length) (wordToNat u) = none := by
      cases hfc : ber76FirstCollision p e y (2 ^ z.length) (wordToNat u) with
      | none => rfl
      | some x₀ =>
        obtain ⟨hx0_lt, hx0_ev, _⟩ :=
          (ber76FirstCollision_spec p e y (2 ^ z.length) (wordToNat u)).1 x₀ hfc
        exact False.elim (hnocoll x₀ hx0_lt (evalWordProg_deterministic (hp (pairWord e x₀)) hx0_ev))
    have htag_ok : ber76InjTagSet A' z = A' u := by
      simp only [ber76InjTagSet, z, unpairWord_pairWord, hdec]
      rw [show evalWordProg p (pairWord e u) (2 ^ (pairWord e u).length) = some y from hevz]
      dsimp only
      rw [show ber76FirstCollision p e y (2 ^ (pairWord e u).length) (wordToNat u) = none from hfc_none]
    exact ⟨hnocoll, by rw [← htag_ok, hrf z]⟩
  have hge : ∀ x : Word, N₀ ≤ (pairWord e (pairWord pad x)).length := fun x => by
    simp [pad, pairWord_length]; omega
  refine ⟨fun x => f (pairWord e (pairWord pad x)),
    polyFn_comp ⟨p, c, d, hp⟩ (polyFn_pairConst e (polyFn_pairConst pad polyFn_id)), ?_, ?_⟩
  · intro x₁ x₂ hg
    by_contra hne
    set u₁ := pairWord pad x₁
    set u₂ := pairWord pad x₂
    have hwn_ne : wordToNat u₁ ≠ wordToNat u₂ := fun h =>
      hne (pairWord_injective (wordToNat_injective h)).2
    rcases Nat.lt_or_gt_of_ne hwn_ne with hlt | hgt
    · exact (hkey u₂ (hge x₂)).1 u₁ hlt hg
    · exact (hkey u₁ (hge x₁)).1 u₂ hgt hg.symm
  · intro x
    simpa [A', paddedSndLang_pairWord] using (hkey (pairWord pad x) (hge x)).2

/-! ## Section 3: Flagship Theorem 2 (Non-`P`-Immunity and `i.o.` Speedup of Complete Sets) -/

/-- Bounded search checking whether `y = f (0^k)` for some `k < limit`. -/
def tallyHitUpTo (f : Word → Word) (y : Word) : Nat → Bool
  | 0 => false
  | k + 1 => tallyHitUpTo f y k || (f (List.replicate k false) == y)

/-- `tallyHitUpTo f y limit = true` iff `∃ k < limit, f (0^k) = y`. -/
theorem tallyHitUpTo_iff (f : Word → Word) (y : Word) (limit : Nat) :
    tallyHitUpTo f y limit = true ↔ ∃ k < limit, f (List.replicate k false) = y := by
  induction limit with
  | zero => simp [tallyHitUpTo]
  | succ k ih =>
    simp only [tallyHitUpTo, Bool.or_eq_true, ih, beq_iff_eq]
    constructor
    · rintro (⟨j, hj, hfj⟩ | hfk)
      · exact ⟨j, Nat.lt_succ_of_lt hj, hfj⟩
      · exact ⟨k, Nat.lt_succ_self k, hfk⟩
    · rintro ⟨j, hj, hfj⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact Or.inl ⟨j, hlt, hfj⟩
      · exact Or.inr hfj

/-- Length-bounded tally image `f(0^*) := { y | ∃ k < |y|, f(0^k) = y }`. -/
def tallyImage (f : Word → Word) : Lang := fun y => tallyHitUpTo f y y.length

/-- Characterization of `tallyImage f y = true`. -/
theorem tallyImage_iff (f : Word → Word) (y : Word) :
    tallyImage f y = true ↔ ∃ k < y.length, f (List.replicate k false) = y :=
  tallyHitUpTo_iff f y y.length

/-- Concrete polynomial-time `WordProg` deciding `tallyImage f` given a `WordProg` `pf` for `f`. -/
def tallyImageProg (pf : WordProg) : WordProg :=
  .loop (.var 0) (.const [])
    (.ite (.var 0) (.const [true]) (.eqWord (.call pf (.var 1)) (.var 2)))

/-- For any `PolyFn` `f`, its length-bounded tally image `tallyImage f` belongs to `InP`. -/
theorem tallyImage_inP {f : Word → Word} (hf : PolyFn f) : InP (tallyImage f) := by
  rcases hf with ⟨pf, cf, df, hpf⟩
  rcases polyFn_length_bound ⟨pf, cf, df, hpf⟩ with ⟨cl, dl, hlen⟩
  refine ⟨cf + cl + 12, max (max df dl) 1 + 1, tallyImageProg pf, fun y => ?_⟩
  let acc : Nat → Word := fun i => boolToWord (tallyHitUpTo f y i)
  have hstep : ∀ i < y.length,
      EvalBound (.ite (.var 0) (.const [true]) (.eqWord (.call pf (.var 1)) (.var 2)))
        (acc i :: List.replicate i false :: [y]) (acc (i + 1))
        (polyBound cf df y.length + polyBound cl dl y.length + y.length + 8) := by
    intro i hi
    cases hprev : tallyHitUpTo f y i with
    | true =>
      have hacc_t : acc i = [true] := by simp [acc, hprev, boolToWord]
      have hacc'_t : acc (i + 1) = [true] := by simp [acc, tallyHitUpTo, hprev, boolToWord]
      have hb := evalBound_ite (t := .const [true]) (f := .eqWord (.call pf (.var 1)) (.var 2))
        (evalBound_var (acc i :: List.replicate i false :: [y]) 0)
        (by simpa [hacc_t] using evalBound_const (acc i :: List.replicate i false :: [y]) [true])
      exact (hb.cast_val hacc'_t.symm).mono (by omega)
    | false =>
      have hacc_f : acc i = [] := by simp [acc, hprev, boolToWord]
      have hcall := evalBound_call (evalBound_var (acc i :: List.replicate i false :: [y]) 1)
        (evalBound_of_evalWordProg (hpf (List.replicate i false)))
      have hcall' : EvalBound (.call pf (.var 1)) (acc i :: List.replicate i false :: [y])
          (f (List.replicate i false)) (1 + polyBound cf df i + 1) := by
        simpa [List.length_replicate] using hcall
      have heq := evalBound_eqWord hcall' (evalBound_var (acc i :: List.replicate i false :: [y]) 2)
      have hval : boolToWord (f (List.replicate i false) == y) = acc (i + 1) := by
        simp [acc, tallyHitUpTo, hprev]
      have heq' : EvalBound (.eqWord (.call pf (.var 1)) (.var 2))
          (acc i :: List.replicate i false :: [y]) (acc (i + 1))
          (1 + polyBound cf df i + 1 + 1 + (f (List.replicate i false)).length + y.length + 1) := by
        simpa [hval] using heq
      have hcf_mon : polyBound cf df i ≤ polyBound cf df y.length :=
        Nat.mul_le_mul_left cf (Nat.pow_le_pow_left (by omega) df)
      have hcl_mon : (f (List.replicate i false)).length ≤ polyBound cl dl y.length := by
        have h1 := hlen (List.replicate i false)
        rw [List.length_replicate] at h1
        exact Nat.le_trans h1 (Nat.mul_le_mul_left cl (Nat.pow_le_pow_left (by omega) dl))
      have hb := evalBound_ite (t := .const [true]) (f := .eqWord (.call pf (.var 1)) (.var 2))
        (evalBound_var (acc i :: List.replicate i false :: [y]) 0)
        (by simpa [hacc_f] using heq')
      exact hb.mono (by omega)
  have hinit : EvalBound (.const []) [y] (acc 0) 1 := by
    simpa [acc, tallyHitUpTo, boolToWord] using evalBound_const [y] []
  have hloop := evalBound_loop acc (evalBound_var [y] 0) hinit
    (by simpa using hstep)
  simp only [List.getElem?_cons_zero, Option.getD_some] at hloop
  apply (hloop.mono ?_).to_evalWordProg
  simp only [polyBound, pow_succ]
  set n := y.length + 1
  set dM := max (max df dl) 1
  have hn1 : 1 ≤ n := by omega
  have h1 : n ^ df ≤ n ^ dM :=
    Nat.pow_le_pow_right hn1 (Nat.le_trans (Nat.le_max_left df dl) (Nat.le_max_left _ _))
  have h2 : n ^ dl ≤ n ^ dM :=
    Nat.pow_le_pow_right hn1 (Nat.le_trans (Nat.le_max_right df dl) (Nat.le_max_left _ _))
  have h3 : n ≤ n ^ dM := by
    calc n = n ^ 1 := by simp
      _ ≤ n ^ dM := Nat.pow_le_pow_right hn1 (Nat.le_max_right _ _)
  have h0 : 1 ≤ n ^ dM := Nat.one_le_pow _ n hn1
  have hy_le : y.length ≤ n := by omega
  have hmul1 : y.length * (cf * n ^ df) ≤ cf * (n ^ dM * n) := by
    calc y.length * (cf * n ^ df) ≤ n * (cf * n ^ dM) :=
          Nat.mul_le_mul hy_le (Nat.mul_le_mul_left cf h1)
      _ = cf * (n ^ dM * n) := by ring
  have hmul2 : y.length * (cl * n ^ dl) ≤ cl * (n ^ dM * n) := by
    calc y.length * (cl * n ^ dl) ≤ n * (cl * n ^ dM) :=
          Nat.mul_le_mul hy_le (Nat.mul_le_mul_left cl h2)
      _ = cl * (n ^ dM * n) := by ring
  have hmul3 : y.length * y.length ≤ n ^ dM * n := Nat.mul_le_mul (by omega) hy_le
  nlinarith

/-- If `f` is strictly length-increasing, then `tallyImage f` is infinite. -/
theorem tallyImage_infinite_of_lengthInc {f : Word → Word}
    (hli : ∀ x : Word, x.length < (f x).length) :
    {y : Word | tallyImage f y = true}.Infinite := by
  rw [set_infinite_iff_unbounded]
  intro N
  refine ⟨f (List.replicate N false), ?_, ?_⟩
  · change tallyImage f (f (List.replicate N false)) = true
    rw [tallyImage_iff]
    refine ⟨N, ?_, rfl⟩
    have := hli (List.replicate N false)
    simpa [List.length_replicate] using this
  · have := hli (List.replicate N false)
    rw [List.length_replicate] at this
    omega

/-- **Flagship Theorem 2 (Berman 1976 — Every `≤_m^p`-Complete Set for `E` Fails `P`-Immunity
and Admits `i.o.` Polynomial Speedup):**
For every `≤_m^p`-complete set `K` for `E`:
1. `K` contains an infinite `P`-decidable subset (`f(0^*)`);
2. `Kᶜ` contains an infinite `P`-decidable subset (`f'(0^*)`);
3. `K` is neither `P`-immune nor co-`P`-immune nor `P`-bi-immune;
4. `K` admits infinitely-often polynomial-time speedup (`HasPolyIOSpeedup K`) and is NOT
   almost-everywhere hard for `P` (`¬ IsPolyHardAE K`). -/
theorem ber76_complete_e_not_p_immune_and_io_easy {K : Lang} (hK : IsMCompleteE K) :
    (∃ S : Lang, InP S ∧ {y : Word | S y = true}.Infinite ∧ ∀ y, S y = true → K y = true) ∧
    (∃ S' : Lang, InP S' ∧ {y : Word | S' y = true}.Infinite ∧
      ∀ y, S' y = true → complLang K y = true) ∧
    ¬ IsPImmune K ∧ ¬ IsPImmune (complLang K) ∧ ¬ IsPBiImmune K ∧
    HasPolyIOSpeedup K ∧ ¬ IsPolyHardAE K := by
  rcases ber76_e_complete_reduces_one_one_li hK allFalseLang (inP_subset_inE allFalseLang_inP) with
    ⟨f, hf, _, hli, hrf⟩
  rcases ber76_e_complete_reduces_one_one_li hK emptyLang (inP_subset_inE emptyLang_inP) with
    ⟨f', hf', _, hli', hrf'⟩
  have hSP : InP (tallyImage f) := tallyImage_inP hf
  have hSinf : {y : Word | tallyImage f y = true}.Infinite := tallyImage_infinite_of_lengthInc hli
  have hSsub : ∀ y, tallyImage f y = true → K y = true := by
    intro y hy
    rcases (tallyImage_iff f y).mp hy with ⟨k, _, rfl⟩
    have := hrf (List.replicate k false)
    simpa using this.symm
  have hS'P : InP (tallyImage f') := tallyImage_inP hf'
  have hS'inf : {y : Word | tallyImage f' y = true}.Infinite := tallyImage_infinite_of_lengthInc hli'
  have hS'sub : ∀ y, tallyImage f' y = true → complLang K y = true := by
    intro y hy
    rcases (tallyImage_iff f' y).mp hy with ⟨k, _, rfl⟩
    have := hrf' (List.replicate k false)
    simp only [emptyLang] at this
    simp [complLang, ← this]
  have hnot_imm : ¬ IsPImmune K := fun himm => hSinf (himm.2 (tallyImage f) hSP hSsub)
  have hnot_coimm : ¬ IsPImmune (complLang K) := fun himm => hS'inf (himm.2 (tallyImage f') hS'P hS'sub)
  have hnot_bi : ¬ IsPBiImmune K := fun hbi => hnot_imm hbi.1
  rcases hK.1 with ⟨cK, hdtK⟩
  have hio : HasPolyIOSpeedup K :=
    infinite_p_subset_imp_hasPolyIOSpeedup (decidesTotal_of_inDTIME hdtK) hSP hSinf (Or.inl hSsub)
  have hnot_ae : ¬ IsPolyHardAE K := (hasPolyIOSpeedup_iff_not_isPolyHardAE K).mp hio
  exact ⟨⟨tallyImage f, hSP, hSinf, hSsub⟩, ⟨tallyImage f', hS'P, hS'inf, hS'sub⟩,
    hnot_imm, hnot_coimm, hnot_bi, hio, hnot_ae⟩

/-- **Flagship Theorem 2 (`EXP` Version):** Every `≤_m^p`-complete set `K` for `EXP` contains
infinite `P`-decidable subsets of both `K` and `Kᶜ`, fails `P`-immunity and `P`-bi-immunity,
and admits infinitely-often polynomial-time speedup. -/
theorem ber76_complete_exp_not_p_immune_and_io_easy {K : Lang} (hK : IsMCompleteEXP K) :
    (∃ S : Lang, InP S ∧ {y : Word | S y = true}.Infinite ∧ ∀ y, S y = true → K y = true) ∧
    (∃ S' : Lang, InP S' ∧ {y : Word | S' y = true}.Infinite ∧
      ∀ y, S' y = true → complLang K y = true) ∧
    ¬ IsPImmune K ∧ ¬ IsPImmune (complLang K) ∧ ¬ IsPBiImmune K ∧
    HasPolyIOSpeedup K ∧ ¬ IsPolyHardAE K := by
  rcases ber76_exp_complete_reduces_one_one_li hK allFalseLang
      (inE_subset_inEXP (inP_subset_inE allFalseLang_inP)) with ⟨f, hf, _, hli, hrf⟩
  rcases ber76_exp_complete_reduces_one_one_li hK emptyLang
      (inE_subset_inEXP (inP_subset_inE emptyLang_inP)) with ⟨f', hf', _, hli', hrf'⟩
  have hSP : InP (tallyImage f) := tallyImage_inP hf
  have hSinf : {y : Word | tallyImage f y = true}.Infinite := tallyImage_infinite_of_lengthInc hli
  have hSsub : ∀ y, tallyImage f y = true → K y = true := by
    intro y hy
    rcases (tallyImage_iff f y).mp hy with ⟨k, _, rfl⟩
    simpa using (hrf (List.replicate k false)).symm
  have hS'P : InP (tallyImage f') := tallyImage_inP hf'
  have hS'inf : {y : Word | tallyImage f' y = true}.Infinite := tallyImage_infinite_of_lengthInc hli'
  have hS'sub : ∀ y, tallyImage f' y = true → complLang K y = true := by
    intro y hy
    rcases (tallyImage_iff f' y).mp hy with ⟨k, _, rfl⟩
    have := hrf' (List.replicate k false)
    simp only [emptyLang] at this
    simp [complLang, ← this]
  have hnot_imm : ¬ IsPImmune K := fun himm => hSinf (himm.2 (tallyImage f) hSP hSsub)
  have hnot_coimm : ¬ IsPImmune (complLang K) := fun himm => hS'inf (himm.2 (tallyImage f') hS'P hS'sub)
  have hnot_bi : ¬ IsPBiImmune K := fun hbi => hnot_imm hbi.1
  rcases hK.1 with ⟨cK, dK, hdtK⟩
  have hio : HasPolyIOSpeedup K :=
    infinite_p_subset_imp_hasPolyIOSpeedup (decidesTotal_of_inDTIME hdtK) hSP hSinf (Or.inl hSsub)
  have hnot_ae : ¬ IsPolyHardAE K := (hasPolyIOSpeedup_iff_not_isPolyHardAE K).mp hio
  exact ⟨⟨tallyImage f, hSP, hSinf, hSsub⟩, ⟨tallyImage f', hS'P, hS'inf, hS'sub⟩,
    hnot_imm, hnot_coimm, hnot_bi, hio, hnot_ae⟩

/-! ## Section 4: Universal `E`-Complete Set `univELang` and Flagship Theorem 3 -/

/-- Canonical universal bounded-halting language `K_E`: accepts `pairWord e u` iff
`decodeProg e = some q` halts on `u` within `2 ^ (pairWord e u).length` steps returning `[true]`. -/
def univELang (w : Word) : Bool :=
  match unpairWord w with
  | none => false
  | some (e, u) =>
    match decodeProg e with
    | none => false
    | some q => decide (evalWordProg q u (2 ^ w.length) = some [true])

/-- Concrete `WordProg` deciding `univELang` in linear-exponential time. -/
def univEProg : WordProg :=
  .ite (.isPair (.var 0))
    (.eqWord (.sim (.fst (.var 0)) (.snd (.var 0)) (exp2Prog (.var 0))) (.const [true, true]))
    (.const [])

/-- `univEProg` decides `univELang` in `expLinBound 4`. -/
theorem univEProg_decides : DecidesIn univEProg univELang (expLinBound 4) := by
  intro w
  have hisp := evalBound_isPair (evalBound_var [w] 0)
  simp only [List.getElem?_cons_zero, Option.getD_some] at hisp
  have hw_le : w.length + 1 ≤ 2 ^ w.length := add_one_le_two_pow w.length
  have h1p : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
  have hsq : 16 * (2 ^ w.length) ^ 2 ≤ expLinBound 4 w.length := by
    simp only [expLinBound]
    have h2 : (2 ^ w.length) ^ 2 = 2 ^ (2 * w.length) := by rw [← pow_mul, Nat.mul_comm]
    rw [h2, show (16 : Nat) = 2 ^ 4 by decide, ← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  cases hunp : unpairWord w with
  | none =>
    have hb := evalBound_ite
      (t := .eqWord (.sim (.fst (.var 0)) (.snd (.var 0)) (exp2Prog (.var 0))) (.const [true, true]))
      (f := .const []) hisp (by simpa [hunp, boolToWord] using evalBound_const [w] [])
    simp only [univELang, hunp]
    exact (hb.mono (by nlinarith)).to_evalWordProg
  | some p =>
    rcases p with ⟨e, u⟩
    have hw : w = pairWord e u := unpairWord_sound hunp
    have hw_len : w.length = 2 * e.length + u.length + 1 := by rw [hw, pairWord_length]
    have hfst : EvalBound (.fst (.var 0)) [w] e (1 + w.length + 1) := by
      simpa [hw] using evalBound_fst (evalBound_var [w] 0)
    have hsnd : EvalBound (.snd (.var 0)) [w] u (1 + w.length + 1) := by
      simpa [hw] using evalBound_snd (evalBound_var [w] 0)
    have hexp : EvalBound (exp2Prog (.var 0)) [w] (List.replicate (2 ^ w.length) false)
        (1 + 3 + w.length * (2 * 2 ^ w.length + 3) + 1) := by
      simpa using evalBound_exp2Prog (evalBound_var [w] 0)
    have hsim := evalBound_sim hfst hsnd hexp
    rw [List.length_replicate] at hsim
    set simVal : Word := match decodeProg e with
      | none => []
      | some q => match evalWordProg q u (2 ^ w.length) with
        | none => []
        | some out => true :: out
    have hsim_len : simVal.length ≤ u.length + 2 ^ w.length + 1 := by
      cases hdec : decodeProg e with
      | none => simp [simVal, hdec]
      | some q =>
        cases hev : evalWordProg q u (2 ^ w.length) with
        | none => simp [simVal, hdec, hev]
        | some out =>
          have := evalWordProg_output_length_le hev
          simp [simVal, hdec, hev]; omega
    have heq := evalBound_eqWord hsim (evalBound_const [w] [true, true])
    have hbool : (simVal == [true, true]) = univELang w := by
      cases hdec : decodeProg e with
      | none => simp [simVal, univELang, hunp, hdec]
      | some q =>
        cases hev : evalWordProg q u (2 ^ w.length) with
        | none => simp [simVal, univELang, hunp, hdec, hev]
        | some out =>
          apply Bool.eq_iff_iff.mpr
          simp [simVal, univELang, hunp, hdec, hev]
    have heq' := heq.cast_val (congrArg boolToWord hbool)
    have hb := evalBound_ite
      (t := .eqWord (.sim (.fst (.var 0)) (.snd (.var 0)) (exp2Prog (.var 0))) (.const [true, true]))
      (f := .const []) hisp (by simpa [hunp, boolToWord] using heq')
    change EvalBound univEProg [w] (boolToWord (univELang w))
      ((1 + w.length + 1) +
        ((1 + w.length + 1 + (1 + w.length + 1) + (1 + 3 + w.length * (2 * 2 ^ w.length + 3) + 1) +
          e.length + u.length + 2 ^ w.length + 2) + 3 + simVal.length + 2 + 1) + 1) at hb
    apply (hb.mono ?_).to_evalWordProg
    have hmul : w.length * (2 * 2 ^ w.length + 3) ≤ 2 * (2 ^ w.length) ^ 2 + 3 * 2 ^ w.length := by
      have hwl : w.length ≤ 2 ^ w.length := by omega
      nlinarith
    nlinarith

/-- `univELang` belongs to `E`. -/
theorem univELang_inE : InE univELang := ⟨4, univEProg, univEProg_decides⟩

/-- `univELang` is `≤_m^p`-complete for `E`. -/
theorem univELang_isMCompleteE : IsMCompleteE univELang := by
  refine ⟨univELang_inE, fun A hA => ?_⟩
  rcases hA with ⟨c, pA, hpA⟩
  let pWrap : WordProg := .call pA (.snd (.var 0))
  set eA := encodeProg pWrap
  rcases polyUnaryProg_computes (c + 2) 1 with ⟨cp, dp, hcp⟩
  have hpad_poly : PolyFn (fun x : Word =>
      pairWord (List.replicate (polyBound (c + 2) 1 x.length) false) x) := by
    refine ⟨.pair (polyUnaryProg (c + 2) 1) (.var 0), cp + 3 * (c + 2) + 8, max dp 1, fun x => ?_⟩
    have hb := evalBound_pair (evalBound_of_evalWordProg (hcp x)) (evalBound_var [x] 0)
    simp only [List.getElem?_cons_zero, Option.getD_some, List.length_replicate] at hb
    apply (hb.mono ?_).to_evalWordProg
    simp only [polyBound, pow_one]
    set n := x.length + 1
    have hn1 : 1 ≤ n := by omega
    have h1 : n ^ dp ≤ n ^ max dp 1 := Nat.pow_le_pow_right hn1 (Nat.le_max_left dp 1)
    have h2 : n ≤ n ^ max dp 1 := by
      calc n = n ^ 1 := by simp
        _ ≤ n ^ max dp 1 := Nat.pow_le_pow_right hn1 (Nat.le_max_right dp 1)
    have h0 : 1 ≤ n ^ max dp 1 := Nat.one_le_pow _ n hn1
    have hxl : x.length ≤ n := by omega
    nlinarith
  let f : Word → Word := fun x =>
    pairWord eA (pairWord (List.replicate (polyBound (c + 2) 1 x.length) false) x)
  refine ⟨f, polyFn_pairConst eA hpad_poly, fun x => ?_⟩
  set pad := List.replicate (polyBound (c + 2) 1 x.length) false
  set u := pairWord pad x
  have hu_len : u.length = 2 * ((c + 2) * (x.length + 1)) + x.length + 1 := by
    simp [u, pad, pairWord_length, polyBound]
  have hfx_len : (f x).length = 2 * eA.length + u.length + 1 := by
    simp [f, u, pad, pairWord_length]
  have hev_wrap : evalWordProg pWrap u (1 + u.length + 1 + expLinBound c x.length + 1) =
      some (boolToWord (A x)) := by
    have hsnd := evalBound_snd (evalBound_var [u] 0)
    simp only [List.getElem?_cons_zero, Option.getD_some, u, sndWord_pairWord] at hsnd
    exact (evalBound_call hsnd (evalBound_of_evalWordProg (hpA x))).to_evalWordProg
  have hfuel_le : 1 + u.length + 1 + expLinBound c x.length + 1 ≤ 2 ^ (f x).length := by
    simp only [expLinBound]
    have hge_f : u.length + 3 ≤ (f x).length := by
      have he_pos : 1 ≤ eA.length := by
        change 1 ≤ (encodeProg (.call pA (.snd (.var 0)))).length
        simp [encodeProg]; omega
      omega
    have hu_pow : u.length + 3 ≤ 2 ^ (u.length + 2) := by
      have := add_one_le_two_pow (u.length + 2); omega
    have hcx : c * (x.length + 1) ≤ (c + 2) * (x.length + 1) := Nat.mul_le_mul_right _ (by omega)
    have hpow2 : 2 ^ (c * (x.length + 1)) ≤ 2 ^ (u.length - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hpow3 : 2 ^ (u.length - 1) + 2 ^ (u.length + 2) ≤ 2 ^ (u.length + 3) := by
      have h1 : 2 ^ (u.length - 1) ≤ 2 ^ (u.length + 2) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 2 ^ (u.length + 3) = 2 ^ (u.length + 2) * 2 := by
        rw [show u.length + 3 = (u.length + 2) + 1 by omega, pow_succ]
      omega
    have hpow4 : 2 ^ (u.length + 3) ≤ 2 ^ (f x).length := Nat.pow_le_pow_right (by omega) hge_f
    omega
  have hev_f : evalWordProg pWrap u (2 ^ (f x).length) = some (boolToWord (A x)) :=
    evalWordProg_fuel_mono hev_wrap hfuel_le
  simp only [univELang, f, unpairWord_pairWord, eA, decodeProg_encodeProg]
  change A x = decide (evalWordProg pWrap u (2 ^ (f x).length) = some [true])
  rw [hev_f]
  cases A x <;> decide

/-! ### Priority-Cancellation `≤_{2-tt}^p`-Complete `P`-Bi-Immune Language `ber76TwoTTLang` -/

/-- Encodes `Option (Bool × Bool)` (`none ↦ []`, `some (side, want) ↦ [true, side, want]`). -/
def optActionToWord : Option (Bool × Bool) → Word
  | none => []
  | some (side, want) => [true, side, want]

/-- Single-machine priority probe at word `x'` for machine index `e` and current bitmask `cancelled`:
checks `b = false` (bit `2*e`) then `b = true` (bit `2*e + 1`) against `false :: x'` and `true :: x'`
within budget `2 ^ (x'.length + 1)`. -/
def diagTryE (x' : Word) (e : Nat) (cancelled : Word) : Word × Option (Bool × Bool) :=
  let bud := 2 ^ (x'.length + 1)
  let hit0 : Bool := match decodeProg (natToWord e) with
    | none => false
    | some q => decide (evalWordProg q (false :: x') bud = some [true])
  let hit1 : Bool := match decodeProg (natToWord e) with
    | none => false
    | some q => decide (evalWordProg q (true :: x') bud = some [true])
  if !getBitFn cancelled (2 * e) && (hit0 || hit1) then
    (setBitFn cancelled (2 * e), some (if hit0 then (false, false) else (true, false)))
  else if !getBitFn cancelled (2 * e + 1) && (hit0 || hit1) then
    (setBitFn cancelled (2 * e + 1), some (if hit0 then (false, true) else (true, true)))
  else
    (cancelled, none)

/-- Priority scan across indices `e = 0, 1, ..., limit - 1` at stage `x'`. -/
def diagScanE (x' : Word) (cancelled : Word) : Nat → Word × Option (Bool × Bool)
  | 0 => (cancelled, none)
  | limit + 1 =>
    match diagScanE x' cancelled limit with
    | (c', some act) => (c', some act)
    | (c', none) => diagTryE x' limit c'

/-- Cumulative priority-cancellation history after processing stages `natToWord 0 .. natToWord (k - 1)`. -/
def diagHistory : Nat → Word × Option (Bool × Bool)
  | 0 => ([], none)
  | k + 1 => diagScanE (natToWord k) (diagHistory k).1 ((natToWord k).length + 1)

/-- Diagonal mask bit `diagLang x` computed from stage `wordToNat x`. -/
def diagLang (x : Word) : Bool :=
  match (diagHistory (wordToNat x + 1)).2 with
  | none => false
  | some (false, want) => want
  | some (true, want) => xor want (univELang x)

/-- Berman (1976) Section 3 `≤_{2-tt}^p`-complete `P`-bi-immune language in `E`:
`B(0x) = diagLang x`, `B(1x) = diagLang x ⊕ univELang x`. -/
def ber76TwoTTLang : Lang
  | [] => false
  | false :: x => diagLang x
  | true :: x => xor (diagLang x) (univELang x)

/-- Monotonicity of the cancellation bitmask under `diagTryE`. -/
theorem diagTryE_mono (x' : Word) (e : Nat) (c : Word) (r : Nat) :
    getBitFn c r = true → getBitFn (diagTryE x' e c).1 r = true := by
  intro hr
  unfold diagTryE
  dsimp only
  by_cases h1 : (!getBitFn c (2 * e) &&
      ((match decodeProg (natToWord e) with
        | none => false
        | some q => decide (evalWordProg q (false :: x') (2 ^ (x'.length + 1)) = some [true])) ||
       (match decodeProg (natToWord e) with
        | none => false
        | some q => decide (evalWordProg q (true :: x') (2 ^ (x'.length + 1)) = some [true])))) = true
  · simp [h1, getBitFn_setBitFn, hr]
  · simp only [h1]
    by_cases h2 : (!getBitFn c (2 * e + 1) &&
        ((match decodeProg (natToWord e) with
          | none => false
          | some q => decide (evalWordProg q (false :: x') (2 ^ (x'.length + 1)) = some [true])) ||
         (match decodeProg (natToWord e) with
          | none => false
          | some q => decide (evalWordProg q (true :: x') (2 ^ (x'.length + 1)) = some [true])))) = true
    · simp [h2, getBitFn_setBitFn, hr]
    · simp [h2, hr]

/-- Length bound on the cancellation bitmask updated by `diagTryE`. -/
theorem diagTryE_length_le (x' : Word) (e : Nat) (c : Word) :
    (diagTryE x' e c).1.length ≤ max c.length (2 * e + 2) := by
  unfold diagTryE
  dsimp only
  by_cases h1 : (!getBitFn c (2 * e) &&
      ((match decodeProg (natToWord e) with
        | none => false
        | some q => decide (evalWordProg q (false :: x') (2 ^ (x'.length + 1)) = some [true])) ||
       (match decodeProg (natToWord e) with
        | none => false
        | some q => decide (evalWordProg q (true :: x') (2 ^ (x'.length + 1)) = some [true])))) = true
  · simp [h1, setBitFn_length]; omega
  · simp only [h1]
    by_cases h2 : (!getBitFn c (2 * e + 1) &&
        ((match decodeProg (natToWord e) with
          | none => false
          | some q => decide (evalWordProg q (false :: x') (2 ^ (x'.length + 1)) = some [true])) ||
         (match decodeProg (natToWord e) with
          | none => false
          | some q => decide (evalWordProg q (true :: x') (2 ^ (x'.length + 1)) = some [true])))) = true
    · simp [h2, setBitFn_length]
    · simp [h2]

/-- Soundness of `diagTryE`: whenever `diagTryE x' e c = (c', some (side, want))`,
bit `r = 2 * e + (if want then 1 else 0)` transitions from `false` to `true` and
`decodeProg (natToWord e)` accepts `side :: x'` within `2 ^ (x'.length + 1)` steps. -/
theorem diagTryE_sound {x' c c' : Word} {e : Nat} {side want : Bool}
    (h : diagTryE x' e c = (c', some (side, want))) :
    let r := 2 * e + (if want then 1 else 0)
    getBitFn c r = false ∧ getBitFn c' r = true ∧
    (∃ q : WordProg, decodeProg (natToWord e) = some q ∧
      evalWordProg q (side :: x') (2 ^ (x'.length + 1)) = some [true]) ∧
    (∀ r', r' ≠ r → getBitFn c' r' = getBitFn c r') := by
  unfold diagTryE at h
  dsimp only at h
  set bud := 2 ^ (x'.length + 1)
  set hit0 : Bool := match decodeProg (natToWord e) with
    | none => false
    | some q => decide (evalWordProg q (false :: x') bud = some [true])
  set hit1 : Bool := match decodeProg (natToWord e) with
    | none => false
    | some q => decide (evalWordProg q (true :: x') bud = some [true])
  change (if (!getBitFn c (2 * e) && (hit0 || hit1)) = true then
      (setBitFn c (2 * e), some (if hit0 = true then (false, false) else (true, false)))
    else if (!getBitFn c (2 * e + 1) && (hit0 || hit1)) = true then
      (setBitFn c (2 * e + 1), some (if hit0 = true then (false, true) else (true, true)))
    else (c, none)) = (c', some (side, want)) at h
  by_cases h1 : (!getBitFn c (2 * e) && (hit0 || hit1)) = true
  · simp only [h1, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at h
    rcases h with ⟨rfl, hsw⟩
    have hbit0 : getBitFn c (2 * e) = false := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1; exact h1.1
    have hhit : hit0 = true ∨ hit1 = true := by
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h1; exact h1.2
    cases hh0 : hit0 with
    | true =>
      simp only [hh0, ↓reduceIte, Prod.mk.injEq] at hsw
      rcases hsw with ⟨rfl, rfl⟩
      refine ⟨hbit0, by simp [getBitFn_setBitFn], ?_, fun r' hr' => ?_⟩
      · cases hdec : decodeProg (natToWord e) with
        | none => simp [hit0, hdec] at hh0
        | some q =>
          simp only [hit0, hdec, decide_eq_true_eq] at hh0
          exact ⟨q, rfl, hh0⟩
      · have hne : (2 * e == r') = false := beq_false_of_ne (by simp at hr'; omega)
        simp [getBitFn_setBitFn, hne]
    | false =>
      simp only [hh0, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hsw
      rcases hsw with ⟨rfl, rfl⟩
      have hh1 : hit1 = true := by
        rcases hhit with h0 | h1'
        · simp [hh0] at h0
        · exact h1'
      refine ⟨hbit0, by simp [getBitFn_setBitFn], ?_, fun r' hr' => ?_⟩
      · cases hdec : decodeProg (natToWord e) with
        | none => simp [hit1, hdec] at hh1
        | some q =>
          simp only [hit1, hdec, decide_eq_true_eq] at hh1
          exact ⟨q, rfl, hh1⟩
      · have hne : (2 * e == r') = false := beq_false_of_ne (by simp at hr'; omega)
        simp [getBitFn_setBitFn, hne]
  · have h1f : (!getBitFn c (2 * e) && (hit0 || hit1)) = false := Bool.eq_false_iff.mpr h1
    simp only [h1f, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : (!getBitFn c (2 * e + 1) && (hit0 || hit1)) = true
    · simp only [h2, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at h
      rcases h with ⟨rfl, hsw⟩
      have hbit1 : getBitFn c (2 * e + 1) = false := by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2; exact h2.1
      have hhit : hit0 = true ∨ hit1 = true := by
        simp only [Bool.and_eq_true, Bool.or_eq_true] at h2; exact h2.2
      cases hh0 : hit0 with
      | true =>
        simp only [hh0, ↓reduceIte, Prod.mk.injEq] at hsw
        rcases hsw with ⟨rfl, rfl⟩
        refine ⟨hbit1, by simp [getBitFn_setBitFn], ?_, fun r' hr' => ?_⟩
        · cases hdec : decodeProg (natToWord e) with
          | none => simp [hit0, hdec] at hh0
          | some q =>
            simp only [hit0, hdec, decide_eq_true_eq] at hh0
            exact ⟨q, rfl, hh0⟩
        · have hne : (2 * e + 1 == r') = false := beq_false_of_ne (by simp at hr'; omega)
          simp [getBitFn_setBitFn, hne]
      | false =>
        simp only [hh0, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hsw
        rcases hsw with ⟨rfl, rfl⟩
        have hh1 : hit1 = true := by
          rcases hhit with h0 | h1'
          · simp [hh0] at h0
          · exact h1'
        refine ⟨hbit1, by simp [getBitFn_setBitFn], ?_, fun r' hr' => ?_⟩
        · cases hdec : decodeProg (natToWord e) with
          | none => simp [hit1, hdec] at hh1
          | some q =>
            simp only [hit1, hdec, decide_eq_true_eq] at hh1
            exact ⟨q, rfl, hh1⟩
        · have hne : (2 * e + 1 == r') = false := beq_false_of_ne (by simp at hr'; omega)
          simp [getBitFn_setBitFn, hne]
    · have h2f : (!getBitFn c (2 * e + 1) && (hit0 || hit1)) = false := Bool.eq_false_iff.mpr h2
      simp [h2f] at h

/-- When `diagTryE` returns `none`, the bitmask is unchanged. -/
theorem diagTryE_none {x' c c' : Word} {e : Nat} (h : diagTryE x' e c = (c', none)) :
    c' = c := by
  unfold diagTryE at h; dsimp only at h
  set cond1 : Bool := !getBitFn c (2 * e) &&
    ((match decodeProg (natToWord e) with
      | none => false
      | some q => decide (evalWordProg q (false :: x') (2 ^ (x'.length + 1)) = some [true])) ||
     (match decodeProg (natToWord e) with
      | none => false
      | some q => decide (evalWordProg q (true :: x') (2 ^ (x'.length + 1)) = some [true])))
  set cond2 : Bool := !getBitFn c (2 * e + 1) &&
    ((match decodeProg (natToWord e) with
      | none => false
      | some q => decide (evalWordProg q (false :: x') (2 ^ (x'.length + 1)) = some [true])) ||
     (match decodeProg (natToWord e) with
      | none => false
      | some q => decide (evalWordProg q (true :: x') (2 ^ (x'.length + 1)) = some [true])))
  change (if cond1 = true then _ else if cond2 = true then _ else (c, none)) = (c', none) at h
  cases hc1 : cond1 with
  | true => simp [hc1] at h
  | false =>
    cases hc2 : cond2 with
    | true => simp [hc1, hc2] at h
    | false =>
      simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
      exact h.1.symm

/-- When `diagScanE` returns `none`, the bitmask is unchanged. -/
theorem diagScanE_none {x' c c' : Word} {limit : Nat} (h : diagScanE x' c limit = (c', none)) :
    c' = c := by
  induction limit generalizing c' with
  | zero => simp [diagScanE] at h; exact h.symm
  | succ m ih =>
    simp only [diagScanE] at h
    cases hm : diagScanE x' c m with
    | mk c2 act2 =>
      rw [hm] at h
      cases act2 with
      | some _ => simp at h
      | none => rw [diagTryE_none h, ih hm]

/-- Monotonicity of the cancellation bitmask under `diagScanE`. -/
theorem diagScanE_mono (x' : Word) (c : Word) (limit r : Nat) :
    getBitFn c r = true → getBitFn (diagScanE x' c limit).1 r = true := by
  induction limit with
  | zero => exact id
  | succ limit ih =>
    intro hr
    simp only [diagScanE]
    cases h : diagScanE x' c limit with
    | mk c1 act =>
      have hc1 : getBitFn c1 r = true := by have := ih hr; rw [h] at this; exact this
      cases act with
      | some a => exact hc1
      | none => dsimp only; exact diagTryE_mono x' limit c1 r hc1

/-- Length bound on the cancellation bitmask updated by `diagScanE`. -/
theorem diagScanE_length_le (x' : Word) (c : Word) (limit : Nat) :
    (diagScanE x' c limit).1.length ≤ max c.length (2 * limit) := by
  induction limit with
  | zero => simp [diagScanE]
  | succ limit ih =>
    simp only [diagScanE]
    cases h : diagScanE x' c limit with
    | mk c1 act =>
      have hc1 : c1.length ≤ max c.length (2 * limit) := by have := ih; rw [h] at this; exact this
      cases act with
      | some a => dsimp only; omega
      | none =>
        dsimp only
        have h2 := diagTryE_length_le x' limit c1
        omega

/-- Soundness of `diagScanE`: whenever it returns `(c', some (side, want))`, some requirement
`r = 2 * e + (if want then 1 else 0)` (`e < limit`) flips from `false` to `true` and
`decodeProg (natToWord e)` accepts `side :: x'` within `2 ^ (x'.length + 1)` steps. -/
theorem diagScanE_sound {x' c c' : Word} {limit : Nat} {side want : Bool}
    (h : diagScanE x' c limit = (c', some (side, want))) :
    ∃ e < limit,
      let r := 2 * e + (if want then 1 else 0)
      getBitFn c r = false ∧ getBitFn c' r = true ∧
      (∃ q : WordProg, decodeProg (natToWord e) = some q ∧
        evalWordProg q (side :: x') (2 ^ (x'.length + 1)) = some [true]) ∧
      (∀ r', r' ≠ r → getBitFn c' r' = getBitFn c r') := by
  induction limit generalizing c' with
  | zero => simp [diagScanE] at h
  | succ limit ih =>
    simp only [diagScanE] at h
    cases hp : diagScanE x' c limit with
    | mk c1 act =>
      rw [hp] at h
      cases act with
      | some a =>
        simp only [Prod.mk.injEq, Option.some.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rcases ih hp with ⟨e, he, hrest⟩
        exact ⟨e, Nat.lt_succ_of_lt he, hrest⟩
      | none =>
        have hc1 : c1 = c := diagScanE_none hp
        subst hc1
        exact ⟨limit, Nat.lt_succ_self limit, diagTryE_sound h⟩

/-- Monotonicity of `diagHistory` bitmask in stage number `k`. -/
theorem diagHistory_mono {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) (r : Nat) :
    getBitFn (diagHistory k₁).1 r = true → getBitFn (diagHistory k₂).1 r = true := by
  induction hle with
  | refl => exact id
  | @step m _ ih =>
    intro hr
    exact diagScanE_mono (natToWord m) (diagHistory m).1 ((natToWord m).length + 1) r (ih hr)

/-- Length bound on `(diagHistory k).1`: when `k ≤ 2 ^ (n + 1)`, its bitmask has length `≤ 2 * n + 4`. -/
theorem diagHistory_length_le (k n : Nat) (hk : k ≤ 2 ^ (n + 1)) :
    (diagHistory k).1.length ≤ 2 * n + 4 := by
  induction k with
  | zero => simp [diagHistory]
  | succ k ih =>
    have hlt : k < 2 ^ (n + 1) := by omega
    have hlen_k : (natToWord k).length ≤ n + 1 := natToWord_length_le_of_lt_pow hlt
    have h1 := ih (by omega)
    have h2 := diagScanE_length_le (natToWord k) (diagHistory k).1 ((natToWord k).length + 1)
    change (diagScanE (natToWord k) (diagHistory k).1 ((natToWord k).length + 1)).1.length ≤ 2 * n + 4
    omega

/-- Stabilization lemma: for any requirement prefix `r₀`, there exists a stage `M` after which
no bit `r < r₀` ever flips in `diagHistory`. -/
theorem diagHistory_stabilizes (r₀ : Nat) :
    ∃ M : Nat, ∀ k ≥ M, ∀ r < r₀, getBitFn (diagHistory k).1 r = getBitFn (diagHistory M).1 r := by
  induction r₀ with
  | zero => exact ⟨0, fun _ _ _ hr => by omega⟩
  | succ r₀ ih =>
    rcases ih with ⟨M₀, hM₀⟩
    by_cases hever : ∃ k : Nat, getBitFn (diagHistory k).1 r₀ = true
    · rcases hever with ⟨k₀, hk₀⟩
      refine ⟨max M₀ k₀, fun k hk r hr => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | hreq
      · rw [hM₀ k (le_trans (le_max_left _ _) hk) r hlt,
          hM₀ (max M₀ k₀) (le_max_left _ _) r hlt]
      · subst hreq
        rw [diagHistory_mono (le_trans (le_max_right _ _) hk) r hk₀,
          diagHistory_mono (le_max_right _ _) r hk₀]
    · have hever' : ∀ k : Nat, getBitFn (diagHistory k).1 r₀ ≠ true := fun k hk => hever ⟨k, hk⟩
      refine ⟨M₀, fun k hk r hr => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | hreq
      · exact hM₀ k hk r hlt
      · subst hreq
        have h1 : getBitFn (diagHistory k).1 r = false := Bool.eq_false_iff.mpr (hever' k)
        have h2 : getBitFn (diagHistory M₀).1 r = false := Bool.eq_false_iff.mpr (hever' M₀)
        rw [h1, h2]

/-- Completeness of `diagScanE`: if `e < limit`, bit `r = 2 * e + (if b then 1 else 0)` is
currently `false` in `c`, `decodeProg (natToWord e) = some q` accepts `side :: x'` within
`2 ^ (x'.length + 1)` steps, and no earlier requirement `r' < r` flips at `x'`, then bit `r`
becomes `true` in `(diagScanE x' c limit).1`. -/
theorem diagScanE_triggers {x' c : Word} {limit e : Nat} {side b : Bool} {q : WordProg}
    (he : e < limit)
    (hdec : decodeProg (natToWord e) = some q)
    (hacc : evalWordProg q (side :: x') (2 ^ (x'.length + 1)) = some [true])
    (hnostab : ∀ r' < 2 * e + (if b then 1 else 0),
      getBitFn (diagScanE x' c limit).1 r' = getBitFn c r') :
    getBitFn (diagScanE x' c limit).1 (2 * e + (if b then 1 else 0)) = true := by
  by_contra hnot
  have hfalse : getBitFn (diagScanE x' c limit).1 (2 * e + (if b then 1 else 0)) = false :=
    Bool.eq_false_iff.mpr hnot
  have hc_false : getBitFn c (2 * e + (if b then 1 else 0)) = false := by
    by_contra hc_t
    have hc_true : getBitFn c (2 * e + (if b then 1 else 0)) = true := by
      cases h : getBitFn c (2 * e + (if b then 1 else 0)) <;> simp_all
    exact hnot (diagScanE_mono x' c limit _ hc_true)
  -- Look at `diagScanE x' c e`: can it return `some`?
  cases hpre : diagScanE x' c e with
  | mk c1 act1 =>
    cases act1 with
    | some sw =>
      rcases sw with ⟨s1, w1⟩
      rcases diagScanE_sound hpre with ⟨e1, he1, h0, h1, _, _⟩
      have hr1_lt : 2 * e1 + (if w1 then 1 else 0) < 2 * e + (if b then 1 else 0) := by
        cases w1 <;> cases b <;> simp <;> omega
      have hmono_lim : getBitFn (diagScanE x' c limit).1 (2 * e1 + (if w1 then 1 else 0)) = true := by
        -- `diagScanE x' c (e + 1)` keeps `(c1, some (s1, w1))`, and so does `limit`!
        have hkeep : ∀ m, e ≤ m → diagScanE x' c m = (c1, some (s1, w1)) := by
          intro m hm
          induction hm with
          | refl => exact hpre
          | @step k _ ihk => simp [diagScanE, ihk]
        rw [hkeep limit (Nat.le_of_lt he)]; exact h1
      have hst := hnostab _ hr1_lt
      rw [hmono_lim, h0] at hst; cases hst
    | none =>
      have hc1_eq : c1 = c := diagScanE_none hpre
      subst c1
      -- Now evaluate `diagScanE x' c (e + 1) = diagTryE x' e c`
      have hhit : ((match decodeProg (natToWord e) with
          | none => false
          | some q' => decide (evalWordProg q' (false :: x') (2 ^ (x'.length + 1)) = some [true])) ||
        (match decodeProg (natToWord e) with
          | none => false
          | some q' => decide (evalWordProg q' (true :: x') (2 ^ (x'.length + 1)) = some [true]))) = true := by
        cases side <;> simp [hdec, hacc]
      have hstep_e : diagScanE x' c (e + 1) = diagTryE x' e c := by simp [diagScanE, hpre]
      have htry_some : ∃ c2 s2 w2, diagTryE x' e c = (c2, some (s2, w2)) ∧
          (w2 = false ∧ getBitFn c (2 * e) = false ∧ getBitFn c2 (2 * e) = true ∨
           w2 = true ∧ getBitFn c (2 * e + 1) = false ∧ getBitFn c2 (2 * e + 1) = true) := by
        set h0b : Bool := match decodeProg (natToWord e) with
          | none => false
          | some q' => decide (evalWordProg q' (false :: x') (2 ^ (x'.length + 1)) = some [true])
        by_cases hb0 : getBitFn c (2 * e) = false
        · have heq : diagTryE x' e c = (setBitFn c (2 * e), some (!h0b, false)) := by
            unfold diagTryE; dsimp only
            rw [hb0, Bool.not_false, Bool.true_and, hhit]
            change (if true = true then
              (setBitFn c (2 * e), some (if h0b = true then (false, false) else (true, false)))
              else _) = _
            cases h0b <;> rfl
          exact ⟨setBitFn c (2 * e), !h0b, false, heq, Or.inl ⟨rfl, hb0, by simp [getBitFn_setBitFn]⟩⟩
        · have hb0t : getBitFn c (2 * e) = true := by cases h : getBitFn c (2 * e) <;> simp_all
          have hb_true : b = true := by cases b with | true => rfl | false => simp [hb0t] at hc_false
          subst hb_true
          have hb1 : getBitFn c (2 * e + 1) = false := by simpa using hc_false
          have heq : diagTryE x' e c = (setBitFn c (2 * e + 1), some (!h0b, true)) := by
            unfold diagTryE; dsimp only
            rw [hb0t, Bool.not_true, Bool.false_and]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hb1, Bool.not_false, Bool.true_and, hhit]
            change (if true = true then
              (setBitFn c (2 * e + 1), some (if h0b = true then (false, true) else (true, true)))
              else _) = _
            cases h0b <;> rfl
          exact ⟨setBitFn c (2 * e + 1), !h0b, true, heq, Or.inr ⟨rfl, hb1, by simp [getBitFn_setBitFn]⟩⟩
      rcases htry_some with ⟨c2, s2, w2, htry, hcases⟩
      have hkeep : ∀ m, e + 1 ≤ m → diagScanE x' c m = (c2, some (s2, w2)) := by
        intro m hm
        induction hm with
        | refl => rw [hstep_e, htry]
        | @step k _ ihk => simp [diagScanE, ihk]
      have hlim_eq := hkeep limit he
      rcases hcases with ⟨rfl, h0, h1⟩ | ⟨rfl, _, h1⟩
      · cases b with
        | false =>
          rw [hlim_eq] at hfalse; simp [h1] at hfalse
        | true =>
          have hst := hnostab (2 * e) (by simp)
          rw [hlim_eq] at hst; simp [h1, h0] at hst
      · cases b with
        | false =>
          have hb0_check : getBitFn c (2 * e) = false := by simpa using hc_false
          unfold diagTryE at htry; dsimp only at htry
          rw [hb0_check, Bool.not_false, Bool.true_and, hhit] at htry
          simp only [↓reduceIte, Prod.mk.injEq, Option.some.injEq] at htry
          have h2 := htry.2
          simp only [hdec] at h2
          split at h2 <;> simp at h2
        | true =>
          rw [hlim_eq] at hfalse; simp [h1] at hfalse

/-- Every infinite language decided by a `WordProg` `p` that halts within `2 ^ n` steps on
all sufficiently large inputs intersects BOTH `ber76TwoTTLang` and `complLang ber76TwoTTLang`. -/
theorem ber76TwoTTLang_intersects_eventually_exp {S : Lang} {p : WordProg} {N₀ : Nat}
    (hinf : {w : Word | S w = true}.Infinite)
    (hp_det : ∀ w, ∃ f, evalWordProg p w f = some (boolToWord (S w)))
    (hp_fast : ∀ w, N₀ ≤ w.length → evalWordProg p w (2 ^ w.length) = some (boolToWord (S w))) :
    (∃ w : Word, S w = true ∧ ber76TwoTTLang w = false) ∧
    (∃ w : Word, S w = true ∧ ber76TwoTTLang w = true) := by
  set e := wordToNat (encodeProg p)
  have hdec : decodeProg (natToWord e) = some p := by simp [e]
  have hhit : ∀ want : Bool, ∃ w : Word, S w = true ∧ ber76TwoTTLang w = want := by
    intro want
    set r := 2 * e + (if want then 1 else 0)
    rcases diagHistory_stabilizes r with ⟨M, hM⟩
    rcases (set_infinite_iff_unbounded _).mp hinf (max (max e N₀) (M + 2) + 1) with ⟨w, hwS, hwlen⟩
    change S w = true at hwS
    cases w with
    | nil => simp at hwlen
    | cons side x =>
      have hxlen : max (max e N₀) (M + 2) ≤ x.length := by simp at hwlen; omega
      have hx_wn : M ≤ wordToNat x := by
        have h1 : x.length ≤ 2 ^ x.length - 1 := by
          have := add_one_le_two_pow x.length; omega
        have h2 : 2 ^ x.length - 1 ≤ wordToNat x := Nat.le_add_right _ _
        omega
      have hacc : evalWordProg p (side :: x) (2 ^ (x.length + 1)) = some [true] := by
        have h1 := hp_fast (side :: x) (by simp; omega)
        simpa [hwS, boolToWord] using h1
      have htrig : getBitFn (diagHistory (wordToNat x + 1)).1 r = true := by
        by_cases halr : getBitFn (diagHistory (wordToNat x)).1 r = true
        · exact diagHistory_mono (Nat.le_succ _) r halr
        · have hnostab : ∀ r' < r,
              getBitFn (diagScanE (natToWord (wordToNat x)) (diagHistory (wordToNat x)).1
                ((natToWord (wordToNat x)).length + 1)).1 r' =
              getBitFn (diagHistory (wordToNat x)).1 r' := by
            intro r' hr'
            have h1 := hM (wordToNat x + 1) (by omega) r' hr'
            have h2 := hM (wordToNat x) hx_wn r' hr'
            exact h1.trans h2.symm
          have htr := diagScanE_triggers (x' := x) (c := (diagHistory (wordToNat x)).1)
            (limit := x.length + 1) (e := e) (side := side) (b := want) (q := p)
            (by omega) hdec hacc (by simpa using hnostab)
          simpa [diagHistory] using htr
      -- Find the LEAST stage `k` where bit `r` flips from `false` to `true`!
      have hex_flip : ∃ k, getBitFn (diagHistory k).1 r = false ∧
          getBitFn (diagHistory (k + 1)).1 r = true := by
        have hfind : ∀ n, getBitFn (diagHistory n).1 r = true →
            ∃ k < n, getBitFn (diagHistory k).1 r = false ∧
              getBitFn (diagHistory (k + 1)).1 r = true := by
          intro n
          induction n with
          | zero => simp [diagHistory, getBitFn]
          | succ n ihn =>
            intro hn
            cases hprev : getBitFn (diagHistory n).1 r with
            | false => exact ⟨n, Nat.lt_succ_self n, hprev, hn⟩
            | true =>
              rcases ihn hprev with ⟨k, hk, h0, h1⟩
              exact ⟨k, Nat.lt_succ_of_lt hk, h0, h1⟩
        rcases hfind (wordToNat x + 1) htrig with ⟨k, _, h0, h1⟩
        exact ⟨k, h0, h1⟩
      rcases hex_flip with ⟨k, hk0, hk1⟩
      cases hact : (diagHistory (k + 1)).2 with
      | none =>
        have hsc : diagScanE (natToWord k) (diagHistory k).1 ((natToWord k).length + 1) =
            ((diagHistory (k + 1)).1, none) := by
          rw [← hact]; rfl
        have hc_eq : (diagHistory (k + 1)).1 = (diagHistory k).1 := diagScanE_none hsc
        rw [hc_eq] at hk1; rw [hk0] at hk1; cases hk1
      | some sw =>
        rcases sw with ⟨side₀, want₀⟩
        have hsc : diagScanE (natToWord k) (diagHistory k).1 ((natToWord k).length + 1) =
            ((diagHistory (k + 1)).1, some (side₀, want₀)) := by rw [← hact]; rfl
        rcases diagScanE_sound hsc with ⟨e₀, _, h0₀, _, ⟨q₀, hdec₀, hacc₀⟩, hother⟩
        have hr_eq : 2 * e₀ + (if want₀ then 1 else 0) = 2 * e + (if want then 1 else 0) := by
          by_contra hne
          have := hother r (Ne.symm hne)
          rw [hk0, hk1] at this; cases this
        have he_eq : e₀ = e := by cases want <;> cases want₀ <;> simp at hr_eq <;> omega
        have hw_eq : want₀ = want := by
          cases want <;> cases want₀ <;> simp at hr_eq <;> first | rfl | omega
        subst e₀
        subst want₀
        rw [hdec] at hdec₀; injection hdec₀ with hqp; subst hqp
        set x₀ := natToWord k
        have hSx₀ : S (side₀ :: x₀) = true := by
          rcases hp_det (side₀ :: x₀) with ⟨f₀, hf₀⟩
          have hdet := evalWordProg_deterministic hacc₀ hf₀
          cases hSv : S (side₀ :: x₀) with
          | true => rfl
          | false => rw [hSv] at hdet; simp [boolToWord] at hdet
        have hBx₀ : ber76TwoTTLang (side₀ :: x₀) = want := by
          have hdh : (diagHistory (wordToNat x₀ + 1)).2 = some (side₀, want) := by
            simpa [x₀] using hact
          cases side₀ with
          | false =>
            simp [ber76TwoTTLang, diagLang, hdh]
          | true =>
            simp only [ber76TwoTTLang, diagLang, hdh]
            cases want <;> cases univELang x₀ <;> decide
        exact ⟨side₀ :: x₀, hSx₀, hBx₀⟩
  exact ⟨hhit false, hhit true⟩

/-- `ber76TwoTTLang` is `P`-bi-immune (`IsPBiImmune`). -/
theorem ber76TwoTTLang_isPBiImmune : IsPBiImmune ber76TwoTTLang := by
  have hinf_pos : {w : Word | ber76TwoTTLang w = true}.Infinite := by
    rw [set_infinite_iff_unbounded]
    intro N
    rcases lenGeLang_inP N with ⟨c, d, p, hp⟩
    rcases exists_poly_le_two_pow c d with ⟨N₀, hN₀⟩
    have hinf_ge : {w : Word | lenGeLang N w = true}.Infinite := by
      rw [set_infinite_iff_unbounded]
      intro M
      refine ⟨List.replicate (max N M) false, ?_, by simp⟩
      simp [lenGeLang]
    have hinter := ber76TwoTTLang_intersects_eventually_exp hinf_ge
      (fun w => ⟨polyBound c d w.length, hp w⟩)
      (fun w hw => evalWordProg_fuel_mono (hp w) (hN₀ w.length hw))
    rcases hinter.2 with ⟨w, hwge, hwB⟩
    exact ⟨w, hwB, by simpa [lenGeLang] using hwge⟩
  have hinf_neg : {w : Word | complLang ber76TwoTTLang w = true}.Infinite := by
    rw [set_infinite_iff_unbounded]
    intro N
    rcases lenGeLang_inP N with ⟨c, d, p, hp⟩
    rcases exists_poly_le_two_pow c d with ⟨N₀, hN₀⟩
    have hinf_ge : {w : Word | lenGeLang N w = true}.Infinite := by
      rw [set_infinite_iff_unbounded]
      intro M
      refine ⟨List.replicate (max N M) false, ?_, by simp⟩
      simp [lenGeLang]
    have hinter := ber76TwoTTLang_intersects_eventually_exp hinf_ge
      (fun w => ⟨polyBound c d w.length, hp w⟩)
      (fun w hw => evalWordProg_fuel_mono (hp w) (hN₀ w.length hw))
    rcases hinter.1 with ⟨w, hwge, hwB⟩
    exact ⟨w, by simp [complLang, hwB], by simpa [lenGeLang] using hwge⟩
  refine ⟨⟨hinf_pos, fun S hSP hsub => ?_⟩, ⟨hinf_neg, fun S hSP hsub => ?_⟩⟩
  · by_contra hSinf
    rcases hSP with ⟨c, d, p, hp⟩
    rcases exists_poly_le_two_pow c d with ⟨N₀, hN₀⟩
    rcases (ber76TwoTTLang_intersects_eventually_exp hSinf
      (fun w => ⟨polyBound c d w.length, hp w⟩)
      (fun w hw => evalWordProg_fuel_mono (hp w) (hN₀ w.length hw))).1 with ⟨w, hwS, hwB⟩
    have := hsub w hwS; rw [hwB] at this; cases this
  · by_contra hSinf
    rcases hSP with ⟨c, d, p, hp⟩
    rcases exists_poly_le_two_pow c d with ⟨N₀, hN₀⟩
    rcases (ber76TwoTTLang_intersects_eventually_exp hSinf
      (fun w => ⟨polyBound c d w.length, hp w⟩)
      (fun w hw => evalWordProg_fuel_mono (hp w) (hN₀ w.length hw))).2 with ⟨w, hwS, hwB⟩
    have := hsub w hwS; simp [complLang, hwB] at this

/-- `ber76TwoTTLang` is also `DTIME(2^n)`-bi-immune (`IsDTIMEBiImmune (fun n => 2 ^ n)`). -/
theorem ber76TwoTTLang_isDTIMEExpBiImmune : IsDTIMEBiImmune (fun n => 2 ^ n) ber76TwoTTLang := by
  refine ⟨⟨ber76TwoTTLang_isPBiImmune.1.1, fun S hS hsub => ?_⟩,
    ⟨ber76TwoTTLang_isPBiImmune.2.1, fun S hS hsub => ?_⟩⟩
  · by_contra hSinf
    rcases hS with ⟨p, hp⟩
    rcases (ber76TwoTTLang_intersects_eventually_exp (N₀ := 0) hSinf
      (fun w => ⟨2 ^ w.length, hp w⟩) (fun w _ => hp w)).1 with ⟨w, hwS, hwB⟩
    have := hsub w hwS; rw [hwB] at this; cases this
  · by_contra hSinf
    rcases hS with ⟨p, hp⟩
    rcases (ber76TwoTTLang_intersects_eventually_exp (N₀ := 0) hSinf
      (fun w => ⟨2 ^ w.length, hp w⟩) (fun w _ => hp w)).2 with ⟨w, hwS, hwB⟩
    have := hsub w hwS; simp [complLang, hwB] at this

/-- Inner priority-scan step `WordProg` for `diagScanE`.
Environment layout inside the loop body:
- `var 0`: `acc = pairWord code_e (pairWord cancelled action)`
- `var 1`: `0^e` (length `e`)
- `var 2`: `bud = 0 ^ (2 ^ (x'.length + 1))`
- `var 3`: `x'` -/
def diagInnerStepProg : WordProg :=
  .letIn (.fst (.var 0))
    (.letIn (.fst (.snd (.var 1)))
      (.letIn (.snd (.snd (.var 2)))
        (.ite (.var 0)
          (.pair (.nextWord (.var 2)) (.pair (.var 1) (.var 0)))
          (.letIn (.eqWord (.sim (.var 2) (.consBit false (.var 6)) (.var 5)) (.const [true, true]))
            (.letIn (.eqWord (.sim (.var 3) (.consBit true (.var 7)) (.var 6)) (.const [true, true]))
              (.letIn (.append (.var 6) (.var 6))
                (.ite (.ite (.var 2) (.const [true]) (.var 1))
                  (.ite (.isNil (.getBit (.var 4) (.var 0)))
                    (.pair (.nextWord (.var 5))
                      (.pair (.setBit (.var 4) (.var 0))
                        (.ite (.var 2) (.const [true, false, false]) (.const [true, true, false]))))
                    (.ite (.isNil (.getBit (.var 4) (.consBit false (.var 0))))
                      (.pair (.nextWord (.var 5))
                        (.pair (.setBit (.var 4) (.consBit false (.var 0)))
                          (.ite (.var 2) (.const [true, false, true]) (.const [true, true, true]))))
                      (.pair (.nextWord (.var 5)) (.pair (.var 4) (.const [])))))
                  (.pair (.nextWord (.var 5)) (.pair (.var 4) (.const []))))))))))

/-- Outer stage step `WordProg` computing `diagHistory (min k (wordToNat x + 1))`.
Environment layout inside the outer loop body:
- `var 0`: `acc = pairWord cur (pairWord doneF (pairWord cancelled lastAct))`
- `var 1`: `0^k`
- `var 2`: `x` -/
def diagOuterStepProg : WordProg :=
  .letIn (.fst (.var 0))
    (.letIn (.fst (.snd (.var 1)))
      (.letIn (.snd (.snd (.var 2)))
        (.ite (.var 1)
          (.pair (.nextWord (.var 2)) (.pair (.const [true]) (.var 0)))
          (.letIn (.fst (.var 0))
            (.letIn (.var 3)
              (.letIn (exp2Prog (.consBit false (.var 0)))
                (.letIn
                  (.loop (.consBit false (.lenZeros (.var 1)))
                    (.pair (.const []) (.pair (.var 2) (.const [])))
                    diagInnerStepProg)
                  (.pair (.nextWord (.var 2))
                    (.pair (.eqWord (.var 2) (.var 9)) (.snd (.var 0)))))))))))

/-- Concrete `WordProg` deciding `diagLang x` in `DTIME(2^{O(|x|)})`. -/
def diagProg : WordProg :=
  .letIn
    (.loop (exp2Prog (.consBit false (.var 0)))
      (.pair (.const []) (.pair (.const []) (.pair (.const []) (.const []))))
      diagOuterStepProg)
    (.letIn (.snd (.snd (.snd (.var 0))))
      (.ite (.isNil (.var 0))
        (.const [])
        (.ite (.headIsTrue (.tail (.var 0)))
          (.ite (.headIsTrue (.tail (.tail (.var 0))))
            (.isNil (.call univEProg (.var 2)))
            (.call univEProg (.var 2)))
          (.headIsTrue (.tail (.tail (.var 0)))))))

/-- Concrete `WordProg` deciding `ber76TwoTTLang` (`B(0x) = diag(x)`, `B(1x) = diag(x) ⊕ K_E(x)`). -/
def ber76TwoTTProg : WordProg :=
  .ite (.isNil (.var 0))
    (.const [])
    (.letIn (.tail (.var 0))
      (.ite (.headIsTrue (.var 1))
        (.ite (.call diagProg (.var 0))
          (.isNil (.call univEProg (.var 0)))
          (.call univEProg (.var 0)))
        (.call diagProg (.var 0))))

/-- Single-iteration evaluation bound for `diagInnerStepProg` with arbitrary trailing environment. -/
theorem evalBound_diagInnerStepProg (x' c0 : Word) (e n : Nat) (tailEnv : List Word)
    (hx' : x'.length ≤ n + 1) (he : e ≤ x'.length) (hc0 : c0.length ≤ 2 * n + 4) :
    let res := diagScanE x' c0 e
    let res' := diagScanE x' c0 (e + 1)
    EvalBound diagInnerStepProg
      (pairWord (natToWord e) (pairWord res.1 (optActionToWord res.2)) ::
       List.replicate e false ::
       List.replicate (2 ^ (x'.length + 1)) false ::
       x' :: tailEnv)
      (pairWord (natToWord (e + 1)) (pairWord res'.1 (optActionToWord res'.2)))
      (16 * 2 ^ (x'.length + 1) + 100 * n + 400) := by
  intro res res'
  set bud := 2 ^ (x'.length + 1)
  set env0 : List Word :=
    pairWord (natToWord e) (pairWord res.1 (optActionToWord res.2)) ::
      List.replicate e false :: List.replicate bud false :: x' :: tailEnv
  set code := natToWord e
  set c := res.1
  set act := optActionToWord res.2
  set env1 : List Word := code :: env0
  set env2 : List Word := c :: env1
  set env3 : List Word := act :: env2
  have hcode_len : code.length ≤ n + 2 := by
    have hlt : e < 2 ^ (n + 2) := by
      have := add_one_le_two_pow (n + 2); omega
    exact natToWord_length_le_of_lt_pow hlt
  have hcode'_len : (natToWord (e + 1)).length ≤ n + 3 := by
    have := nextWordFn_length_le code; exact Nat.le_trans this (by omega)
  have hc_len : c.length ≤ 2 * n + 4 := by
    have := diagScanE_length_le x' c0 e
    change (diagScanE x' c0 e).1.length ≤ 2 * n + 4
    omega
  have hact_len : act.length ≤ 3 := by
    cases h2 : res.2 with
    | none => simp [act, h2, optActionToWord]
    | some p => rcases p with ⟨_, _⟩; simp [act, h2, optActionToWord]
  have hrest_len : (pairWord c act).length ≤ 4 * n + 12 := by simp only [pairWord_length]; omega
  have hacc_len : (pairWord code (pairWord c act)).length ≤ 6 * n + 20 := by
    simp only [pairWord_length]; omega
  have h_code : EvalBound (.fst (.var 0)) env0 code
      (1 + (pairWord code (pairWord c act)).length + 1) := by
    simpa [env0, code, c, act] using evalBound_fst (evalBound_var env0 0)
  have h_c : EvalBound (.fst (.snd (.var 1))) env1 c
      (1 + (pairWord code (pairWord c act)).length + 1 + (pairWord c act).length + 1) := by
    have h1 := evalBound_snd (evalBound_var env1 1)
    have h1' : EvalBound (.snd (.var 1)) env1 (pairWord c act)
        (1 + (pairWord code (pairWord c act)).length + 1) := by simpa [env1, env0, code, c, act] using h1
    simpa using evalBound_fst h1'
  have h_act : EvalBound (.snd (.snd (.var 2))) env2 act
      (1 + (pairWord code (pairWord c act)).length + 1 + (pairWord c act).length + 1) := by
    have h1 := evalBound_snd (evalBound_var env2 2)
    have h1' : EvalBound (.snd (.var 2)) env2 (pairWord c act)
        (1 + (pairWord code (pairWord c act)).length + 1) := by
      simpa [env2, env1, env0, code, c, act] using h1
    simpa using evalBound_snd h1'
  have h_body : EvalBound
      (.ite (.var 0)
        (.pair (.nextWord (.var 2)) (.pair (.var 1) (.var 0)))
        (.letIn (.eqWord (.sim (.var 2) (.consBit false (.var 6)) (.var 5)) (.const [true, true]))
          (.letIn (.eqWord (.sim (.var 3) (.consBit true (.var 7)) (.var 6)) (.const [true, true]))
            (.letIn (.append (.var 6) (.var 6))
              (.ite (.ite (.var 2) (.const [true]) (.var 1))
                (.ite (.isNil (.getBit (.var 4) (.var 0)))
                  (.pair (.nextWord (.var 5))
                    (.pair (.setBit (.var 4) (.var 0))
                      (.ite (.var 2) (.const [true, false, false]) (.const [true, true, false]))))
                  (.ite (.isNil (.getBit (.var 4) (.consBit false (.var 0))))
                    (.pair (.nextWord (.var 5))
                      (.pair (.setBit (.var 4) (.consBit false (.var 0)))
                        (.ite (.var 2) (.const [true, false, true]) (.const [true, true, true]))))
                    (.pair (.nextWord (.var 5)) (.pair (.var 4) (.const [])))))
                (.pair (.nextWord (.var 5)) (.pair (.var 4) (.const []))))))))
      env3 (pairWord (natToWord (e + 1)) (pairWord res'.1 (optActionToWord res'.2)))
      (16 * bud + 60 * n + 260) := by
    cases hres : res.2 with
    | some p =>
      rcases p with ⟨s0, w0⟩
      have hact_eq : act = [true, s0, w0] := by simp [act, hres, optActionToWord]
      have hres'_eq : res' = res := by
        simp only [res', diagScanE]
        cases hpair : diagScanE x' c0 e with
        | mk c1 a1 =>
          have ha1 : a1 = some (s0, w0) := by
            rw [← hres]; exact (congrArg Prod.snd hpair).symm
          rw [ha1] at hpair ⊢; exact hpair.symm
      have hnext : EvalBound (.nextWord (.var 2)) env3 (natToWord (e + 1)) (1 + code.length + 1) := by
        simpa [env3, env2, env1, code, natToWord] using evalBound_nextWord (evalBound_var env3 2)
      have hp1 : EvalBound (.pair (.var 1) (.var 0)) env3 (pairWord c act)
          (1 + 1 + 2 * c.length + act.length + 2) := by
        simpa [env3, env2] using evalBound_pair (evalBound_var env3 1) (evalBound_var env3 0)
      have hp2 : EvalBound (.pair (.nextWord (.var 2)) (.pair (.var 1) (.var 0))) env3
          (pairWord (natToWord (e + 1)) (pairWord res'.1 (optActionToWord res'.2)))
          ((1 + code.length + 1) + (1 + 1 + 2 * c.length + act.length + 2) +
            2 * (natToWord (e + 1)).length + (pairWord c act).length + 2) :=
        (evalBound_pair hnext hp1).cast_val (by rw [hres'_eq])
      have hite := evalBound_ite (t := .pair (.nextWord (.var 2)) (.pair (.var 1) (.var 0)))
        (f := .letIn (.eqWord (.sim (.var 2) (.consBit false (.var 6)) (.var 5)) (.const [true, true]))
          (.letIn (.eqWord (.sim (.var 3) (.consBit true (.var 7)) (.var 6)) (.const [true, true]))
            (.letIn (.append (.var 6) (.var 6))
              (.ite (.ite (.var 2) (.const [true]) (.var 1))
                (.ite (.isNil (.getBit (.var 4) (.var 0)))
                  (.pair (.nextWord (.var 5))
                    (.pair (.setBit (.var 4) (.var 0))
                      (.ite (.var 2) (.const [true, false, false]) (.const [true, true, false]))))
                  (.ite (.isNil (.getBit (.var 4) (.consBit false (.var 0))))
                    (.pair (.nextWord (.var 5))
                      (.pair (.setBit (.var 4) (.consBit false (.var 0)))
                        (.ite (.var 2) (.const [true, false, true]) (.const [true, true, true]))))
                    (.pair (.nextWord (.var 5)) (.pair (.var 4) (.const [])))))
                (.pair (.nextWord (.var 5)) (.pair (.var 4) (.const [])))))))
        (evalBound_var env3 0) (by simpa [env3, hact_eq] using hp2)
      exact hite.mono (by omega)
    | none =>
      have hact_eq : act = [] := by simp [act, hres, optActionToWord]
      have hres'_eq : res' = diagTryE x' e c := by
        simp only [res', diagScanE]
        cases hpair : diagScanE x' c0 e with
        | mk c1 a1 =>
          have ha1 : a1 = none := by
            rw [← hres]; exact (congrArg Prod.snd hpair).symm
          have hc1 : c1 = c := (congrArg Prod.fst hpair).symm
          rw [ha1, hc1]
      set hit0 : Bool := match decodeProg code with
        | none => false
        | some q => decide (evalWordProg q (false :: x') bud = some [true])
      set hit1 : Bool := match decodeProg code with
        | none => false
        | some q => decide (evalWordProg q (true :: x') bud = some [true])
      -- Evaluate hit0 in env3
      have hsim0_arg : EvalBound (.consBit false (.var 6)) env3 (false :: x') (1 + 1) := by
        simpa [env3, env2, env1, env0] using evalBound_consBit (b := false) (evalBound_var env3 6)
      have hsim0 := evalBound_sim (evalBound_var env3 2) hsim0_arg (evalBound_var env3 5)
      set s0Val : Word := match decodeProg code with
        | none => []
        | some q => match evalWordProg q (false :: x') bud with
          | none => []
          | some out => true :: out
      have hs0_len : s0Val.length ≤ (false :: x').length + bud + 1 := by
        cases hd : decodeProg code with
        | none => simp [s0Val, hd]
        | some q =>
          cases hev : evalWordProg q (false :: x') bud with
          | none => simp [s0Val, hd, hev]
          | some out => have := evalWordProg_output_length_le hev; simp [s0Val, hd, hev]; omega
      have hbeq0 : (s0Val == [true, true]) = hit0 := by
        cases hd : decodeProg code with
        | none => simp [s0Val, hit0, hd]
        | some q =>
          cases hev : evalWordProg q (false :: x') bud with
          | none => simp [s0Val, hit0, hd, hev]
          | some out => apply Bool.eq_iff_iff.mpr; simp [s0Val, hit0, hd, hev]
      have h_hit0 : EvalBound (.eqWord (.sim (.var 2) (.consBit false (.var 6)) (.var 5)) (.const [true, true]))
          env3 (boolToWord hit0) (3 * bud + 4 * n + 28) := by
        have h1 := evalBound_eqWord hsim0 (evalBound_const env3 [true, true])
        simp only [env3, env2, env1, env0, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, List.length_replicate] at h1
        have h1' := h1.cast_val (congrArg boolToWord hbeq0)
        change EvalBound _ env3 (boolToWord hit0)
          ((1 + (1 + 1) + 1 + code.length + (false :: x').length + bud + 2) +
            3 + s0Val.length + 2 + 1) at h1'
        exact h1'.mono (by simp only [List.length_cons] at hs0_len ⊢; omega)
      set env4 : List Word := boolToWord hit0 :: env3
      -- Evaluate hit1 in env4
      have hsim1_arg : EvalBound (.consBit true (.var 7)) env4 (true :: x') (1 + 1) := by
        simpa [env4, env3, env2, env1, env0] using evalBound_consBit (b := true) (evalBound_var env4 7)
      have hsim1 := evalBound_sim (evalBound_var env4 3) hsim1_arg (evalBound_var env4 6)
      set s1Val : Word := match decodeProg code with
        | none => []
        | some q => match evalWordProg q (true :: x') bud with
          | none => []
          | some out => true :: out
      have hs1_len : s1Val.length ≤ (true :: x').length + bud + 1 := by
        cases hd : decodeProg code with
        | none => simp [s1Val, hd]
        | some q =>
          cases hev : evalWordProg q (true :: x') bud with
          | none => simp [s1Val, hd, hev]
          | some out => have := evalWordProg_output_length_le hev; simp [s1Val, hd, hev]; omega
      have hbeq1 : (s1Val == [true, true]) = hit1 := by
        cases hd : decodeProg code with
        | none => simp [s1Val, hit1, hd]
        | some q =>
          cases hev : evalWordProg q (true :: x') bud with
          | none => simp [s1Val, hit1, hd, hev]
          | some out => apply Bool.eq_iff_iff.mpr; simp [s1Val, hit1, hd, hev]
      have h_hit1 : EvalBound (.eqWord (.sim (.var 3) (.consBit true (.var 7)) (.var 6)) (.const [true, true]))
          env4 (boolToWord hit1) (3 * bud + 4 * n + 28) := by
        have h1 := evalBound_eqWord hsim1 (evalBound_const env4 [true, true])
        simp only [env4, env3, env2, env1, env0, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, List.length_replicate] at h1
        have h1' := h1.cast_val (congrArg boolToWord hbeq1)
        change EvalBound _ env4 (boolToWord hit1)
          ((1 + (1 + 1) + 1 + code.length + (true :: x').length + bud + 2) +
            3 + s1Val.length + 2 + 1) at h1'
        exact h1'.mono (by simp only [List.length_cons] at hs1_len ⊢; omega)
      set env5 : List Word := boolToWord hit1 :: env4
      -- Evaluate idx0 = 0^(2*e) in env5
      have h_idx0 : EvalBound (.append (.var 6) (.var 6)) env5 (List.replicate (2 * e) false)
          (2 * n + 8) := by
        have h1 := evalBound_append (evalBound_var env5 6) (evalBound_var env5 6)
        have hrep : List.replicate e false ++ List.replicate e false = List.replicate (2 * e) false := by
          rw [← List.replicate_add, two_mul]
        have h1' : EvalBound (.append (.var 6) (.var 6)) env5 (List.replicate (2 * e) false)
            (1 + 1 + e + e + 1) := by
          simpa [env5, env4, env3, env2, env1, env0, hrep] using h1
        exact h1'.mono (by omega)
      set env6 : List Word := List.replicate (2 * e) false :: env5
      -- Evaluate hit0 || hit1 in env6
      have h_or : EvalBound (.ite (.var 2) (.const [true]) (.var 1)) env6
          (boolToWord (hit0 || hit1)) 4 := by
        cases hh0 : hit0 with
        | true =>
          have hb := evalBound_ite (t := .const [true]) (f := .var 1) (evalBound_var env6 2)
            (by simpa [env6, env5, env4, hh0, boolToWord] using evalBound_const env6 [true])
          exact (hb.cast_val (by simp [boolToWord])).mono (by omega)
        | false =>
          have hb := evalBound_ite (t := .const [true]) (f := .var 1) (evalBound_var env6 2)
            (by simpa [env6, env5, env4, hh0, boolToWord] using evalBound_var env6 1)
          exact (hb.cast_val rfl).mono (by omega)
      have h_next6 : EvalBound (.nextWord (.var 5)) env6 (natToWord (e + 1)) (1 + code.length + 1) := by
        simpa [env6, env5, env4, env3, env2, env1, code, natToWord] using evalBound_nextWord (evalBound_var env6 5)
      have h_noop : EvalBound (.pair (.nextWord (.var 5)) (.pair (.var 4) (.const []))) env6
          (pairWord (natToWord (e + 1)) (pairWord c [])) (12 * n + 40) := by
        have hp1 : EvalBound (.pair (.var 4) (.const [])) env6 (pairWord c [])
            (1 + 1 + 2 * c.length + 0 + 2) := by
          simpa [env6, env5, env4, env3, env2] using evalBound_pair (evalBound_var env6 4) (evalBound_const env6 [])
        exact (evalBound_pair h_next6 hp1).mono (by simp only [pairWord_length, List.length_nil]; omega)
      have h_dec_inner : EvalBound
          (.ite (.ite (.var 2) (.const [true]) (.var 1))
            (.ite (.isNil (.getBit (.var 4) (.var 0)))
              (.pair (.nextWord (.var 5))
                (.pair (.setBit (.var 4) (.var 0))
                  (.ite (.var 2) (.const [true, false, false]) (.const [true, true, false]))))
              (.ite (.isNil (.getBit (.var 4) (.consBit false (.var 0))))
                (.pair (.nextWord (.var 5))
                  (.pair (.setBit (.var 4) (.consBit false (.var 0)))
                    (.ite (.var 2) (.const [true, false, true]) (.const [true, true, true]))))
                (.pair (.nextWord (.var 5)) (.pair (.var 4) (.const [])))))
            (.pair (.nextWord (.var 5)) (.pair (.var 4) (.const []))))
          env6 (pairWord (natToWord (e + 1)) (pairWord res'.1 (optActionToWord res'.2)))
          (40 * n + 160) := by
        cases hor : (hit0 || hit1) with
        | false =>
          have hres_f : res' = (c, none) := by
            rw [hres'_eq]; unfold diagTryE; dsimp only
            change (if !getBitFn c (2 * e) && (hit0 || hit1) then _
              else if !getBitFn c (2 * e + 1) && (hit0 || hit1) then _ else (c, none)) = (c, none)
            simp [hor]
          have hb := evalBound_ite
            (t := .ite (.isNil (.getBit (.var 4) (.var 0)))
              (.pair (.nextWord (.var 5))
                (.pair (.setBit (.var 4) (.var 0))
                  (.ite (.var 2) (.const [true, false, false]) (.const [true, true, false]))))
              (.ite (.isNil (.getBit (.var 4) (.consBit false (.var 0))))
                (.pair (.nextWord (.var 5))
                  (.pair (.setBit (.var 4) (.consBit false (.var 0)))
                    (.ite (.var 2) (.const [true, false, true]) (.const [true, true, true]))))
                (.pair (.nextWord (.var 5)) (.pair (.var 4) (.const [])))))
            (f := .pair (.nextWord (.var 5)) (.pair (.var 4) (.const [])))
            h_or (by simpa [hor, boolToWord] using h_noop)
          exact (hb.cast_val (by simp [hres_f, optActionToWord])).mono (by omega)
        | true =>
          have hgb0 := evalBound_isNil (evalBound_getBit (evalBound_var env6 4) (evalBound_var env6 0))
          have hgb0' : EvalBound (.isNil (.getBit (.var 4) (.var 0))) env6
              (boolToWord (!getBitFn c (2 * e))) (1 + 1 + c.length + 2 * e + 1 + 1) := by
            have hb : (boolToWord (getBitFn c (2 * e))).isEmpty = !getBitFn c (2 * e) := by
              cases getBitFn c (2 * e) <;> rfl
            simpa [env6, env5, env4, env3, env2, List.length_replicate, hb] using hgb0
          cases hb0 : getBitFn c (2 * e) with
          | false =>
            have hres_0 : res' = (setBitFn c (2 * e), some (if hit0 then (false, false) else (true, false))) := by
              rw [hres'_eq]; unfold diagTryE; dsimp only
              change (if !getBitFn c (2 * e) && (hit0 || hit1) then
                (setBitFn c (2 * e), some (if hit0 then (false, false) else (true, false))) else _) = _
              simp [hb0, hor]
            have hsb0 : EvalBound (.setBit (.var 4) (.var 0)) env6 (setBitFn c (2 * e))
                (1 + 1 + c.length + 2 * e + 2) := by
              simpa [env6, env5, env4, env3, env2, List.length_replicate] using
                evalBound_setBit (evalBound_var env6 4) (evalBound_var env6 0)
            have hact0 : EvalBound (.ite (.var 2) (.const [true, false, false]) (.const [true, true, false]))
                env6 (optActionToWord (some (if hit0 then (false, false) else (true, false)))) 6 := by
              cases hh0 : hit0 with
              | true =>
                exact evalBound_ite_true_mono (vc := [true])
                  ((evalBound_var env6 2).cast_val (by simp [env6, env5, env4, hh0, boolToWord]))
                  (by decide) ((evalBound_const env6 [true, false, false]).cast_val (by simp [optActionToWord]))
                  (by simp)
              | false =>
                exact evalBound_ite_false_mono (vc := [])
                  ((evalBound_var env6 2).cast_val (by simp [env6, env5, env4, hh0, boolToWord]))
                  rfl ((evalBound_const env6 [true, true, false]).cast_val (by simp [optActionToWord]))
                  (by simp)
            have hp1 := evalBound_pair hsb0 hact0
            have hp2 := evalBound_pair h_next6 hp1
            have hsb_len : (setBitFn c (2 * e)).length ≤ 2 * n + 4 := by
              rw [setBitFn_length]; omega
            have hact0_len : (optActionToWord (some (if hit0 then (false, false) else (true, false)))).length = 3 := by
              cases hit0 <;> rfl
            have hite0 := evalBound_ite
              (t := .pair (.nextWord (.var 5))
                (.pair (.setBit (.var 4) (.var 0))
                  (.ite (.var 2) (.const [true, false, false]) (.const [true, true, false]))))
              (f := .ite (.isNil (.getBit (.var 4) (.consBit false (.var 0))))
                (.pair (.nextWord (.var 5))
                  (.pair (.setBit (.var 4) (.consBit false (.var 0)))
                    (.ite (.var 2) (.const [true, false, true]) (.const [true, true, true]))))
                (.pair (.nextWord (.var 5)) (.pair (.var 4) (.const []))))
              hgb0' (by simpa [hb0, boolToWord] using hp2)
            have hb := evalBound_ite
              (t := .ite (.isNil (.getBit (.var 4) (.var 0)))
                (.pair (.nextWord (.var 5))
                  (.pair (.setBit (.var 4) (.var 0))
                    (.ite (.var 2) (.const [true, false, false]) (.const [true, true, false]))))
                (.ite (.isNil (.getBit (.var 4) (.consBit false (.var 0))))
                  (.pair (.nextWord (.var 5))
                    (.pair (.setBit (.var 4) (.consBit false (.var 0)))
                      (.ite (.var 2) (.const [true, false, true]) (.const [true, true, true]))))
                  (.pair (.nextWord (.var 5)) (.pair (.var 4) (.const [])))))
              (f := .pair (.nextWord (.var 5)) (.pair (.var 4) (.const [])))
              h_or (by simpa [hor, boolToWord] using hite0)
            exact (hb.cast_val (by rw [hres_0])).mono (by omega)
          | true =>
            have hidx1 : EvalBound (.consBit false (.var 0)) env6
                (List.replicate (2 * e + 1) false) (1 + 1) := by
              have hrep : false :: List.replicate (2 * e) false = List.replicate (2 * e + 1) false := by
                rw [List.replicate_succ]
              simpa [env6, hrep] using evalBound_consBit (b := false) (evalBound_var env6 0)
            have hgb1 := evalBound_isNil (evalBound_getBit (evalBound_var env6 4) hidx1)
            have hgb1' : EvalBound (.isNil (.getBit (.var 4) (.consBit false (.var 0)))) env6
                (boolToWord (!getBitFn c (2 * e + 1))) (1 + (1 + 1) + c.length + (2 * e + 1) + 1 + 1) := by
              have hb : (boolToWord (getBitFn c (2 * e + 1))).isEmpty = !getBitFn c (2 * e + 1) := by
                cases getBitFn c (2 * e + 1) <;> rfl
              simpa [env6, env5, env4, env3, env2, List.length_replicate, hb] using hgb1
            cases hb1 : getBitFn c (2 * e + 1) with
            | false =>
              have hres_1 : res' = (setBitFn c (2 * e + 1), some (if hit0 then (false, true) else (true, true))) := by
                rw [hres'_eq]; unfold diagTryE; dsimp only
                change (if !getBitFn c (2 * e) && (hit0 || hit1) then _
                  else if !getBitFn c (2 * e + 1) && (hit0 || hit1) then
                    (setBitFn c (2 * e + 1), some (if hit0 then (false, true) else (true, true))) else _) = _
                simp [hb0, hb1, hor]
              have hsb1 : EvalBound (.setBit (.var 4) (.consBit false (.var 0))) env6
                  (setBitFn c (2 * e + 1)) (1 + (1 + 1) + c.length + (2 * e + 1) + 2) := by
                simpa [env6, env5, env4, env3, env2, List.length_replicate] using
                  evalBound_setBit (evalBound_var env6 4) hidx1
              have hact1 : EvalBound (.ite (.var 2) (.const [true, false, true]) (.const [true, true, true]))
                  env6 (optActionToWord (some (if hit0 then (false, true) else (true, true)))) 6 := by
                cases hh0 : hit0 with
                | true =>
                  exact evalBound_ite_true_mono (vc := [true])
                    ((evalBound_var env6 2).cast_val (by simp [env6, env5, env4, hh0, boolToWord]))
                    (by decide) ((evalBound_const env6 [true, false, true]).cast_val (by simp [optActionToWord]))
                    (by simp)
                | false =>
                  exact evalBound_ite_false_mono (vc := [])
                    ((evalBound_var env6 2).cast_val (by simp [env6, env5, env4, hh0, boolToWord]))
                    rfl ((evalBound_const env6 [true, true, true]).cast_val (by simp [optActionToWord]))
                    (by simp)
              have hp1 := evalBound_pair hsb1 hact1
              have hp2 := evalBound_pair h_next6 hp1
              have hsb_len : (setBitFn c (2 * e + 1)).length ≤ 2 * n + 4 := by
                rw [setBitFn_length]; omega
              have hact1_len : (optActionToWord (some (if hit0 then (false, true) else (true, true)))).length = 3 := by
                cases hit0 <;> rfl
              have hite1 := evalBound_ite
                (t := .pair (.nextWord (.var 5))
                  (.pair (.setBit (.var 4) (.consBit false (.var 0)))
                    (.ite (.var 2) (.const [true, false, true]) (.const [true, true, true]))))
                (f := .pair (.nextWord (.var 5)) (.pair (.var 4) (.const [])))
                hgb1' (by simpa [hb1, boolToWord] using hp2)
              have hite0 := evalBound_ite
                (t := .pair (.nextWord (.var 5))
                  (.pair (.setBit (.var 4) (.var 0))
                    (.ite (.var 2) (.const [true, false, false]) (.const [true, true, false]))))
                (f := .ite (.isNil (.getBit (.var 4) (.consBit false (.var 0))))
                  (.pair (.nextWord (.var 5))
                    (.pair (.setBit (.var 4) (.consBit false (.var 0)))
                      (.ite (.var 2) (.const [true, false, true]) (.const [true, true, true]))))
                  (.pair (.nextWord (.var 5)) (.pair (.var 4) (.const []))))
                hgb0' (by simpa [hb0, boolToWord] using hite1)
              have hb := evalBound_ite
                (t := .ite (.isNil (.getBit (.var 4) (.var 0)))
                  (.pair (.nextWord (.var 5))
                    (.pair (.setBit (.var 4) (.var 0))
                      (.ite (.var 2) (.const [true, false, false]) (.const [true, true, false]))))
                  (.ite (.isNil (.getBit (.var 4) (.consBit false (.var 0))))
                    (.pair (.nextWord (.var 5))
                      (.pair (.setBit (.var 4) (.consBit false (.var 0)))
                        (.ite (.var 2) (.const [true, false, true]) (.const [true, true, true]))))
                    (.pair (.nextWord (.var 5)) (.pair (.var 4) (.const [])))))
                (f := .pair (.nextWord (.var 5)) (.pair (.var 4) (.const [])))
                h_or (by simpa [hor, boolToWord] using hite0)
              exact (hb.cast_val (by rw [hres_1])).mono (by omega)
            | true =>
              have hres_n : res' = (c, none) := by
                rw [hres'_eq]; unfold diagTryE; dsimp only
                change (if !getBitFn c (2 * e) && (hit0 || hit1) then _
                  else if !getBitFn c (2 * e + 1) && (hit0 || hit1) then _ else _) = _
                simp [hb0, hb1]
              have hite1 := evalBound_ite
                (t := .pair (.nextWord (.var 5))
                  (.pair (.setBit (.var 4) (.consBit false (.var 0)))
                    (.ite (.var 2) (.const [true, false, true]) (.const [true, true, true]))))
                (f := .pair (.nextWord (.var 5)) (.pair (.var 4) (.const [])))
                hgb1' (by simpa [hb1, boolToWord] using h_noop)
              have hite0 := evalBound_ite
                (t := .pair (.nextWord (.var 5))
                  (.pair (.setBit (.var 4) (.var 0))
                    (.ite (.var 2) (.const [true, false, false]) (.const [true, true, false]))))
                (f := .ite (.isNil (.getBit (.var 4) (.consBit false (.var 0))))
                  (.pair (.nextWord (.var 5))
                    (.pair (.setBit (.var 4) (.consBit false (.var 0)))
                      (.ite (.var 2) (.const [true, false, true]) (.const [true, true, true]))))
                  (.pair (.nextWord (.var 5)) (.pair (.var 4) (.const []))))
                hgb0' (by simpa [hb0, boolToWord] using hite1)
              have hb := evalBound_ite
                (t := .ite (.isNil (.getBit (.var 4) (.var 0)))
                  (.pair (.nextWord (.var 5))
                    (.pair (.setBit (.var 4) (.var 0))
                      (.ite (.var 2) (.const [true, false, false]) (.const [true, true, false]))))
                  (.ite (.isNil (.getBit (.var 4) (.consBit false (.var 0))))
                    (.pair (.nextWord (.var 5))
                      (.pair (.setBit (.var 4) (.consBit false (.var 0)))
                        (.ite (.var 2) (.const [true, false, true]) (.const [true, true, true]))))
                    (.pair (.nextWord (.var 5)) (.pair (.var 4) (.const [])))))
                (f := .pair (.nextWord (.var 5)) (.pair (.var 4) (.const [])))
                h_or (by simpa [hor, boolToWord] using hite0)
              exact (hb.cast_val (by simp [hres_n, optActionToWord])).mono (by omega)
      have hlet := evalBound_letIn h_hit0 (evalBound_letIn h_hit1 (evalBound_letIn h_idx0 h_dec_inner))
      have hite := evalBound_ite (t := .pair (.nextWord (.var 2)) (.pair (.var 1) (.var 0)))
        (f := .letIn (.eqWord (.sim (.var 2) (.consBit false (.var 6)) (.var 5)) (.const [true, true]))
          (.letIn (.eqWord (.sim (.var 3) (.consBit true (.var 7)) (.var 6)) (.const [true, true]))
            (.letIn (.append (.var 6) (.var 6))
              (.ite (.ite (.var 2) (.const [true]) (.var 1))
                (.ite (.isNil (.getBit (.var 4) (.var 0)))
                  (.pair (.nextWord (.var 5))
                    (.pair (.setBit (.var 4) (.var 0))
                      (.ite (.var 2) (.const [true, false, false]) (.const [true, true, false]))))
                  (.ite (.isNil (.getBit (.var 4) (.consBit false (.var 0))))
                    (.pair (.nextWord (.var 5))
                      (.pair (.setBit (.var 4) (.consBit false (.var 0)))
                        (.ite (.var 2) (.const [true, false, true]) (.const [true, true, true]))))
                    (.pair (.nextWord (.var 5)) (.pair (.var 4) (.const [])))))
                (.pair (.nextWord (.var 5)) (.pair (.var 4) (.const [])))))))
        (evalBound_var env3 0) (by simpa [env3, hact_eq] using hlet)
      exact hite.mono (by simp only [pairWord_length, List.length_cons] at *; omega)
  exact (evalBound_letIn h_code (evalBound_letIn h_c (evalBound_letIn h_act h_body))).mono
    (by simp only [pairWord_length] at *; omega)

/-- Single-iteration evaluation bound for `diagOuterStepProg`. -/
theorem evalBound_diagOuterStepProg (x : Word) (k : Nat) (hk : k < 2 ^ (x.length + 1)) :
    let cur := natToWord k
    let doneF := boolToWord (decide (wordToNat x < k))
    let hist := diagHistory (min k (wordToNat x + 1))
    let cur' := natToWord (k + 1)
    let doneF' := boolToWord (decide (wordToNat x < k + 1))
    let hist' := diagHistory (min (k + 1) (wordToNat x + 1))
    EvalBound diagOuterStepProg
      [pairWord cur (pairWord doneF (pairWord hist.1 (optActionToWord hist.2))),
       List.replicate k false, x]
      (pairWord cur' (pairWord doneF' (pairWord hist'.1 (optActionToWord hist'.2))))
      (64 * (x.length + 2) * 2 ^ (x.length + 1) + 400 * (x.length + 2) ^ 2 + 400) := by
  intro cur doneF hist cur' doneF' hist'
  set n := x.length
  set pairH := pairWord hist.1 (optActionToWord hist.2)
  set pairDH := pairWord doneF pairH
  set env0 : List Word := [pairWord cur pairDH, List.replicate k false, x]
  set env1 : List Word := cur :: env0
  set env2 : List Word := doneF :: env1
  set env3 : List Word := pairH :: env2
  have hcur_len : cur.length ≤ n + 1 := natToWord_length_le_of_lt_pow hk
  have hcur'_len : cur'.length ≤ n + 2 := by
    have := nextWordFn_length_le cur; exact Nat.le_trans this (by omega)
  have hmin_le : min k (wordToNat x + 1) ≤ 2 ^ (n + 1) :=
    Nat.le_trans (Nat.min_le_left _ _) (Nat.le_of_lt hk)
  have hhist_len : hist.1.length ≤ 2 * n + 4 := diagHistory_length_le _ n hmin_le
  have hact_len : (optActionToWord hist.2).length ≤ 3 := by
    cases hist.2 with
    | none => simp [optActionToWord]
    | some p => rcases p with ⟨_, _⟩; simp [optActionToWord]
  have hpairH_len : pairH.length ≤ 4 * n + 12 := by simp [pairH, pairWord_length]; omega
  have hdone_len : doneF.length ≤ 1 := boolToWord_length_le _
  have hpairDH_len : pairDH.length ≤ 4 * n + 16 := by simp [pairDH, pairWord_length]; omega
  have hacc_len : (pairWord cur pairDH).length ≤ 6 * n + 20 := by simp only [pairWord_length]; omega
  have h_cur : EvalBound (.fst (.var 0)) env0 cur (1 + (pairWord cur pairDH).length + 1) := by
    simpa [env0] using evalBound_fst (evalBound_var env0 0)
  have h_done : EvalBound (.fst (.snd (.var 1))) env1 doneF
      (1 + (pairWord cur pairDH).length + 1 + pairDH.length + 1) := by
    have h1 : EvalBound (.snd (.var 1)) env1 pairDH (1 + (pairWord cur pairDH).length + 1) := by
      simpa [env1, env0] using evalBound_snd (evalBound_var env1 1)
    exact (evalBound_fst h1).cast_val (fstWord_pairWord doneF pairH)
  have h_pairH : EvalBound (.snd (.snd (.var 2))) env2 pairH
      (1 + (pairWord cur pairDH).length + 1 + pairDH.length + 1) := by
    have h1 : EvalBound (.snd (.var 2)) env2 pairDH (1 + (pairWord cur pairDH).length + 1) := by
      simpa [env2, env1, env0] using evalBound_snd (evalBound_var env2 2)
    exact (evalBound_snd h1).cast_val (sndWord_pairWord doneF pairH)
  have h_body : EvalBound
      (.ite (.var 1)
        (.pair (.nextWord (.var 2)) (.pair (.const [true]) (.var 0)))
        (.letIn (.fst (.var 0))
          (.letIn (.var 3)
            (.letIn (exp2Prog (.consBit false (.var 0)))
              (.letIn
                (.loop (.consBit false (.lenZeros (.var 1)))
                  (.pair (.const []) (.pair (.var 2) (.const [])))
                  diagInnerStepProg)
                (.pair (.nextWord (.var 2))
                  (.pair (.eqWord (.var 2) (.var 9)) (.snd (.var 0)))))))))
      env3 (pairWord cur' (pairWord doneF' (pairWord hist'.1 (optActionToWord hist'.2))))
      (64 * (n + 2) * 2 ^ (n + 1) + 380 * (n + 2) ^ 2 + 340) := by
    by_cases hgt : wordToNat x < k
    · have hdone_eq : doneF = [true] := by simp [doneF, hgt, boolToWord]
      have hdone'_eq : doneF' = [true] := by simp [doneF', show wordToNat x < k + 1 by omega, boolToWord]
      have hhist'_eq : hist' = hist := by
        simp only [hist', hist, Nat.min_eq_right (show wordToNat x + 1 ≤ k by omega),
          Nat.min_eq_right (show wordToNat x + 1 ≤ k + 1 by omega)]
      have hnext : EvalBound (.nextWord (.var 2)) env3 cur' (1 + cur.length + 1) := by
        simpa [env3, env2, env1, cur, cur', natToWord] using evalBound_nextWord (evalBound_var env3 2)
      have hp1 : EvalBound (.pair (.const [true]) (.var 0)) env3 (pairWord [true] pairH)
          (2 + 1 + 2 + pairH.length + 2) := by
        simpa [env3] using evalBound_pair (evalBound_const env3 [true]) (evalBound_var env3 0)
      have hp2 := (evalBound_pair hnext hp1).cast_val
        (show pairWord cur' (pairWord [true] pairH) =
          pairWord cur' (pairWord doneF' (pairWord hist'.1 (optActionToWord hist'.2))) by
            simp [pairH, hdone'_eq, hhist'_eq])
      exact evalBound_ite_true_mono
        ((evalBound_var env3 1).cast_val (by rfl : env3[1]?.getD [] = doneF))
        (by simp [hdone_eq]) hp2
        (by simp only [pairWord_length, List.length_cons, List.length_nil]; nlinarith)
    · have hdone_eq : doneF = [] := by simp [doneF, hgt, boolToWord]
      have hle_x : k ≤ wordToNat x := by omega
      have hmin1 : min k (wordToNat x + 1) = k := Nat.min_eq_left (by omega)
      have hmin2 : min (k + 1) (wordToNat x + 1) = k + 1 := Nat.min_eq_left (by omega)
      have hcur_x : cur.length ≤ n := length_le_of_wordToNat_le (by simpa [cur] using hle_x)
      have hhist'_eq : hist' = diagScanE cur hist.1 (cur.length + 1) := by
        simp [hist', hist, hmin1, hmin2, diagHistory, cur]
      have hfstH : EvalBound (.fst (.var 0)) env3 hist.1 (1 + pairH.length + 1) := by
        simpa [env3, pairH] using evalBound_fst (evalBound_var env3 0)
      set env4 : List Word := hist.1 :: env3
      have hcur4 : EvalBound (.var 3) env4 cur 1 := by
        simpa [env4, env3, env2, env1] using evalBound_var env4 3
      set env4' : List Word := cur :: env4
      have hcons_cur : EvalBound (.consBit false (.var 0)) env4' (false :: cur) (1 + 1) := by
        simpa [env4'] using evalBound_consBit (b := false) (evalBound_var env4' 0)
      have hexp := evalBound_exp2Prog hcons_cur
      have hexp' : EvalBound (exp2Prog (.consBit false (.var 0))) env4'
          (List.replicate (2 ^ (cur.length + 1)) false)
          ((1 + 1) + 3 + (cur.length + 1) * (2 * 2 ^ (cur.length + 1) + 3) + 1) := by
        simpa using hexp
      set env5 : List Word := List.replicate (2 ^ (cur.length + 1)) false :: env4'
      have hcnt : EvalBound (.consBit false (.lenZeros (.var 1))) env5
          (List.replicate (cur.length + 1) false) (1 + cur.length + 1 + 1) := by
        have h1 := evalBound_consBit (b := false) (evalBound_lenZeros (evalBound_var env5 1))
        have hrep : false :: List.replicate cur.length false = List.replicate (cur.length + 1) false := by
          rw [List.replicate_succ]
        simpa [env5, env4', hrep] using h1
      let iacc : Nat → Word := fun e =>
        let r := diagScanE cur hist.1 e
        pairWord (natToWord e) (pairWord r.1 (optActionToWord r.2))
      have hinit : EvalBound (.pair (.const []) (.pair (.var 2) (.const []))) env5
          (iacc 0) (10 * n + 30) := by
        have hp1 : EvalBound (.pair (.var 2) (.const [])) env5 (pairWord hist.1 [])
            (1 + 1 + 2 * hist.1.length + 0 + 2) := by
          simpa [env5, env4', env4] using evalBound_pair (evalBound_var env5 2) (evalBound_const env5 [])
        have hp2 := evalBound_pair (evalBound_const env5 []) hp1
        exact (hp2.cast_val (by simp [iacc, natToWord, diagScanE, optActionToWord])).mono
          (by simp; omega)
      have hstep : ∀ e < (List.replicate (cur.length + 1) false).length,
          EvalBound diagInnerStepProg (iacc e :: List.replicate e false :: env5) (iacc (e + 1))
            (16 * 2 ^ (cur.length + 1) + 100 * n + 400) := by
        intro e he
        rw [List.length_replicate] at he
        simpa [iacc, env5, env4'] using
          evalBound_diagInnerStepProg cur hist.1 e n env4 (by omega) (by omega) hhist_len
      have hloop := evalBound_loop iacc hcnt hinit hstep
      rw [List.length_replicate] at hloop
      set loopOut := iacc (cur.length + 1)
      set env6 : List Word := loopOut :: env5
      have hhist'_len : hist'.1.length ≤ 2 * n + 4 := by
        have h1 := diagHistory_length_le (min (k + 1) (wordToNat x + 1)) n
          (Nat.le_trans (Nat.min_le_left _ _) hk)
        exact h1
      have hact'_len : (optActionToWord hist'.2).length ≤ 3 := by
        cases hist'.2 with
        | none => simp [optActionToWord]
        | some p => rcases p with ⟨_, _⟩; simp [optActionToWord]
      have hloopOut_len : loopOut.length ≤ 6 * n + 28 := by
        have hcode_end : (natToWord (cur.length + 1)).length ≤ n + 2 := by
          have hlt : cur.length + 1 < 2 ^ (n + 2) := by
            have := add_one_le_two_pow (n + 2); omega
          exact natToWord_length_le_of_lt_pow hlt
        simp only [loopOut, iacc, ← hhist'_eq, pairWord_length]
        omega
      have hnext6 : EvalBound (.nextWord (.var 2)) env6 cur' (1 + cur.length + 1) := by
        simpa [env6, env5, env4', cur, cur', natToWord] using evalBound_nextWord (evalBound_var env6 2)
      have hdone'_beq : (cur == x) = decide (wordToNat x < k + 1) := by
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq, decide_eq_true_eq]
        constructor
        · intro heq; have := congrArg wordToNat heq; simp [cur] at this; omega
        · intro hlt; have hk_eq : k = wordToNat x := by omega
          simp [cur, hk_eq]
      have heq6 : EvalBound (.eqWord (.var 2) (.var 9)) env6 doneF'
          (1 + 1 + cur.length + x.length + 1) := by
        simpa [env6, env5, env4', env4, env3, env2, env1, env0, doneF', hdone'_beq] using
          evalBound_eqWord (evalBound_var env6 2) (evalBound_var env6 9)
      have hsnd6 : EvalBound (.snd (.var 0)) env6 (pairWord hist'.1 (optActionToWord hist'.2))
          (1 + loopOut.length + 1) := by
        simpa [env6, loopOut, iacc, ← hhist'_eq] using evalBound_snd (evalBound_var env6 0)
      have hp_res1 := evalBound_pair heq6 hsnd6
      have hp_res2 := evalBound_pair hnext6 hp_res1
      have hdone'_len : doneF'.length ≤ 1 := boolToWord_length_le _
      have hlet_f := evalBound_letIn hfstH (evalBound_letIn hcur4
        (evalBound_letIn hexp' (evalBound_letIn hloop hp_res2)))
      have hite := evalBound_ite (t := .pair (.nextWord (.var 2)) (.pair (.const [true]) (.var 0)))
        (f := .letIn (.fst (.var 0))
          (.letIn (.var 3)
            (.letIn (exp2Prog (.consBit false (.var 0)))
              (.letIn
                (.loop (.consBit false (.lenZeros (.var 1)))
                  (.pair (.const []) (.pair (.var 2) (.const [])))
                  diagInnerStepProg)
                (.pair (.nextWord (.var 2))
                  (.pair (.eqWord (.var 2) (.var 9)) (.snd (.var 0))))))))
        (evalBound_var env3 1) (by simpa [env3, env2, hdone_eq] using hlet_f)
      have hpow_cur : 2 ^ (cur.length + 1) ≤ 2 ^ (n + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hmul1 : (cur.length + 1) * (2 * 2 ^ (cur.length + 1) + 3) ≤
          2 * (n + 2) * 2 ^ (n + 1) + 3 * (n + 2) := by
        have h1 : (cur.length + 1) * (2 * 2 ^ (cur.length + 1)) ≤ (n + 2) * (2 * 2 ^ (n + 1)) :=
          Nat.mul_le_mul (by omega) (by omega)
        nlinarith
      have hmul2 : (cur.length + 1) * (16 * 2 ^ (cur.length + 1) + 100 * n + 400) ≤
          16 * (n + 2) * 2 ^ (n + 1) + 100 * (n + 2) ^ 2 + 400 * (n + 2) := by
        have h1 : (cur.length + 1) * (16 * 2 ^ (cur.length + 1)) ≤ (n + 2) * (16 * 2 ^ (n + 1)) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h2 : (cur.length + 1) * (100 * n) ≤ (n + 2) * (100 * (n + 2)) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h3 : (cur.length + 1) * 400 ≤ (n + 2) * 400 := Nat.mul_le_mul_right 400 (by omega)
        nlinarith
      exact hite.mono (by nlinarith)
  exact (evalBound_letIn h_cur (evalBound_letIn h_done (evalBound_letIn h_pairH h_body))).mono (by nlinarith)

/-- `diagProg` decides `diagLang` in `expLinBound 14`. -/
theorem diagProg_decides : DecidesIn diagProg diagLang (expLinBound 14) := by
  intro x
  set n := x.length
  have hconsx : EvalBound (.consBit false (.var 0)) [x] (false :: x) (1 + 1) := by
    simpa using evalBound_consBit (b := false) (evalBound_var [x] 0)
  have hexp : EvalBound (exp2Prog (.consBit false (.var 0))) [x]
      (List.replicate (2 ^ (n + 1)) false)
      ((1 + 1) + 3 + (n + 1) * (2 * 2 ^ (n + 1) + 3) + 1) := by
    simpa [n] using evalBound_exp2Prog hconsx
  let oacc : Nat → Word := fun k =>
    let hist := diagHistory (min k (wordToNat x + 1))
    pairWord (natToWord k)
      (pairWord (boolToWord (decide (wordToNat x < k)))
        (pairWord hist.1 (optActionToWord hist.2)))
  have hinit : EvalBound
      (.pair (.const []) (.pair (.const []) (.pair (.const []) (.const [])))) [x] (oacc 0) 14 := by
    have hp1 := evalBound_pair (evalBound_const [x] []) (evalBound_const [x] [])
    have hp2 := evalBound_pair (evalBound_const [x] []) hp1
    have hp3 := evalBound_pair (evalBound_const [x] []) hp2
    exact (hp3.cast_val (by simp [oacc, natToWord, diagHistory, optActionToWord, boolToWord])).mono
      (by simp)
  have hstep : ∀ k < (List.replicate (2 ^ (n + 1)) false).length,
      EvalBound diagOuterStepProg (oacc k :: List.replicate k false :: [x]) (oacc (k + 1))
        (64 * (n + 2) * 2 ^ (n + 1) + 400 * (n + 2) ^ 2 + 400) := by
    intro k hk
    rw [List.length_replicate] at hk
    simpa [oacc, n] using evalBound_diagOuterStepProg x k hk
  have hloop := evalBound_loop oacc hexp hinit hstep
  rw [List.length_replicate] at hloop
  set finalAcc := oacc (2 ^ (n + 1))
  have hmin_end : min (2 ^ (n + 1)) (wordToNat x + 1) = wordToNat x + 1 :=
    Nat.min_eq_right (Nat.le_of_lt (wordToNat_add_one_lt_pow x))
  set histEnd := diagHistory (wordToNat x + 1)
  set actEnd := optActionToWord histEnd.2
  have hhistEnd_len : histEnd.1.length ≤ 2 * n + 4 :=
    diagHistory_length_le (wordToNat x + 1) n (Nat.le_of_lt (wordToNat_add_one_lt_pow x))
  have hactEnd_len : actEnd.length ≤ 3 := by
    cases h : histEnd.2 with
    | none => simp [actEnd, h, optActionToWord]
    | some p => rcases p with ⟨_, _⟩; simp [actEnd, h, optActionToWord]
  have hfinal_len : finalAcc.length ≤ 6 * n + 32 := by
    have hcur_end : (natToWord (2 ^ (n + 1))).length ≤ n + 2 :=
      natToWord_length_le_of_lt_pow (Nat.pow_lt_pow_right (by omega) (by omega))
    have hb1 := boolToWord_length_le (decide (wordToNat x < 2 ^ (n + 1)))
    simp only [finalAcc, oacc, hmin_end, pairWord_length]
    change 2 * (natToWord (2 ^ (n + 1))).length +
      (2 * (boolToWord (decide (wordToNat x < 2 ^ (n + 1)))).length +
        (2 * histEnd.1.length + actEnd.length + 1) + 1) + 1 ≤ 6 * n + 32
    omega
  have hextr : EvalBound (.snd (.snd (.snd (.var 0)))) [finalAcc, x] actEnd
      (3 * finalAcc.length + 10) := by
    have h1 := evalBound_snd (evalBound_var [finalAcc, x] 0)
    have h2 := evalBound_snd h1
    have h3 := evalBound_snd h2
    have hl1 := sndWord_length_le finalAcc
    have hl2 := sndWord_length_le (sndWord finalAcc)
    have hval : sndWord (sndWord (sndWord finalAcc)) = actEnd := by
      simp [finalAcc, oacc, hmin_end, histEnd, actEnd]
    exact ((h3.cast_val (by simpa using hval)).mono (by simp; omega))
  set env2 : List Word := [actEnd, finalAcc, x]
  have hbody : EvalBound
      (.ite (.isNil (.var 0))
        (.const [])
        (.ite (.headIsTrue (.tail (.var 0)))
          (.ite (.headIsTrue (.tail (.tail (.var 0))))
            (.isNil (.call univEProg (.var 2)))
            (.call univEProg (.var 2)))
          (.headIsTrue (.tail (.tail (.var 0))))))
      env2 (boolToWord (diagLang x)) (expLinBound 4 n + 32) := by
    have hisnil := evalBound_isNil (evalBound_var env2 0)
    cases hact : histEnd.2 with
    | none =>
      have ha_eq : actEnd = [] := by simp [actEnd, hact, optActionToWord]
      have hd_eq : diagLang x = false := by simp [diagLang, histEnd, hact]
      have hb := evalBound_ite (t := .const [])
        (f := .ite (.headIsTrue (.tail (.var 0)))
          (.ite (.headIsTrue (.tail (.tail (.var 0))))
            (.isNil (.call univEProg (.var 2)))
            (.call univEProg (.var 2)))
          (.headIsTrue (.tail (.tail (.var 0)))))
        hisnil (by simpa [env2, ha_eq, boolToWord] using evalBound_const env2 [])
      rw [hd_eq]; exact hb.mono (by omega)
    | some p =>
      rcases p with ⟨side, want⟩
      have ha_eq : actEnd = [true, side, want] := by simp [actEnd, hact, optActionToWord]
      have hside : EvalBound (.headIsTrue (.tail (.var 0))) env2 (boolToWord side) 3 := by
        have h1 := evalBound_headIsTrue (evalBound_tail (evalBound_var env2 0))
        have hv : headIsTrueFn actEnd.tail = boolToWord side := by
          rw [ha_eq]; cases side <;> rfl
        simpa [env2, hv] using h1
      have hwant : EvalBound (.headIsTrue (.tail (.tail (.var 0)))) env2 (boolToWord want) 4 := by
        have h1 := evalBound_headIsTrue (evalBound_tail (evalBound_tail (evalBound_var env2 0)))
        have hv : headIsTrueFn actEnd.tail.tail = boolToWord want := by
          rw [ha_eq]; cases want <;> rfl
        simpa [env2, hv] using h1
      cases side with
      | false =>
        have hd_eq : diagLang x = want := by simp [diagLang, histEnd, hact]
        have hite2 : EvalBound
            (.ite (.headIsTrue (.tail (.var 0)))
              (.ite (.headIsTrue (.tail (.tail (.var 0))))
                (.isNil (.call univEProg (.var 2))) (.call univEProg (.var 2)))
              (.headIsTrue (.tail (.tail (.var 0)))))
            env2 (boolToWord want) 10 :=
          evalBound_ite_false_mono hside (by simp [boolToWord]) hwant (by omega)
        rw [hd_eq]
        exact evalBound_ite_false_mono hisnil (by simp [env2, ha_eq, boolToWord]) hite2 (by omega)
      | true =>
        have hd_eq : diagLang x = xor want (univELang x) := by simp [diagLang, histEnd, hact]
        have hcallU : EvalBound (.call univEProg (.var 2)) env2 (boolToWord (univELang x))
            (1 + expLinBound 4 n + 1) := by
          simpa [env2, n] using evalBound_call (evalBound_var env2 2)
            (evalBound_of_evalWordProg (univEProg_decides x))
        cases want with
        | false =>
          have hite3 : EvalBound
              (.ite (.headIsTrue (.tail (.tail (.var 0))))
                (.isNil (.call univEProg (.var 2))) (.call univEProg (.var 2)))
              env2 (boolToWord (univELang x)) (expLinBound 4 n + 10) :=
            evalBound_ite_false_mono hwant (by simp [boolToWord]) hcallU (by omega)
          have hite2 : EvalBound
              (.ite (.headIsTrue (.tail (.var 0)))
                (.ite (.headIsTrue (.tail (.tail (.var 0))))
                  (.isNil (.call univEProg (.var 2))) (.call univEProg (.var 2)))
                (.headIsTrue (.tail (.tail (.var 0)))))
              env2 (boolToWord (univELang x)) (expLinBound 4 n + 20) :=
            evalBound_ite_true_mono hside (by simp [boolToWord]) hite3 (by omega)
          have hxor : diagLang x = univELang x := by simpa using hd_eq
          rw [hxor]
          exact evalBound_ite_false_mono hisnil (by simp [env2, ha_eq, boolToWord]) hite2 (by omega)
        | true =>
          have hnotU : EvalBound (.isNil (.call univEProg (.var 2))) env2
              (boolToWord (!univELang x)) (1 + expLinBound 4 n + 1 + 1) := by
            have h1 := evalBound_isNil hcallU
            have hb : (boolToWord (univELang x)).isEmpty = !univELang x := by cases univELang x <;> rfl
            rwa [hb] at h1
          have hite3 : EvalBound
              (.ite (.headIsTrue (.tail (.tail (.var 0))))
                (.isNil (.call univEProg (.var 2))) (.call univEProg (.var 2)))
              env2 (boolToWord (!univELang x)) (expLinBound 4 n + 10) :=
            evalBound_ite_true_mono hwant (by simp [boolToWord]) hnotU (by omega)
          have hite2 : EvalBound
              (.ite (.headIsTrue (.tail (.var 0)))
                (.ite (.headIsTrue (.tail (.tail (.var 0))))
                  (.isNil (.call univEProg (.var 2))) (.call univEProg (.var 2)))
                (.headIsTrue (.tail (.tail (.var 0)))))
              env2 (boolToWord (!univELang x)) (expLinBound 4 n + 20) :=
            evalBound_ite_true_mono hside (by simp [boolToWord]) hite3 (by omega)
          have hxor : diagLang x = !univELang x := by simpa using hd_eq
          rw [hxor]
          exact evalBound_ite_false_mono hisnil (by simp [env2, ha_eq, boolToWord]) hite2 (by omega)
  have hfull := evalBound_letIn hloop (evalBound_letIn hextr hbody)
  apply (hfull.mono ?_).to_evalWordProg
  simp only [expLinBound]
  have h2n1 : n + 2 ≤ 2 ^ (n + 1) := add_one_le_two_pow (n + 1)
  have h1p : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
  have h2_4 : 2 ^ (4 * (n + 1)) ≤ 2 ^ (13 * (n + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
  have hcube : 1024 * (2 ^ (n + 1)) ^ 3 ≤ 2 ^ (13 * (n + 1)) := by
    have h3 : (2 ^ (n + 1)) ^ 3 = 2 ^ (3 * (n + 1)) := by rw [← pow_mul, Nat.mul_comm]
    rw [h3, show (1024 : Nat) = 2 ^ 10 by decide, ← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hrw : 2 ^ (14 * (n + 1)) = 2 ^ (13 * (n + 1)) * 2 ^ (n + 1) := by
    have hsum : 14 * (n + 1) = 13 * (n + 1) + (n + 1) := by ring
    rw [hsum, pow_add]
  rw [hrw]
  have h2ge : 2 ≤ 2 ^ (n + 1) := by
    calc 2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (Nat.succ_pos n)
  have hsq : (n + 2) ^ 2 ≤ (2 ^ (n + 1)) ^ 2 := Nat.pow_le_pow_left h2n1 2
  have hmul_a : (n + 2) * 2 ^ (n + 1) ≤ (2 ^ (n + 1)) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_right _ h2n1
  have hmul_b : 2 ^ (n + 1) * (64 * (n + 2) * 2 ^ (n + 1) + 400 * (n + 2) ^ 2 + 400) ≤
      864 * (2 ^ (n + 1)) ^ 3 := by
    have h1 : 64 * (n + 2) * 2 ^ (n + 1) ≤ 64 * (2 ^ (n + 1)) ^ 2 := by nlinarith
    have h2 : 400 * (n + 2) ^ 2 ≤ 400 * (2 ^ (n + 1)) ^ 2 := by nlinarith
    have h3 : 400 ≤ 400 * (2 ^ (n + 1)) ^ 2 := by nlinarith
    have h4 : 64 * (n + 2) * 2 ^ (n + 1) + 400 * (n + 2) ^ 2 + 400 ≤ 864 * (2 ^ (n + 1)) ^ 2 := by
      omega
    calc 2 ^ (n + 1) * (64 * (n + 2) * 2 ^ (n + 1) + 400 * (n + 2) ^ 2 + 400)
        ≤ 2 ^ (n + 1) * (864 * (2 ^ (n + 1)) ^ 2) := Nat.mul_le_mul_left _ h4
      _ = 864 * (2 ^ (n + 1)) ^ 3 := by ring
  have hmul_c : (n + 1) * (2 * 2 ^ (n + 1) + 3) ≤ 5 * (2 ^ (n + 1)) ^ 3 := by
    have h1 : n + 1 ≤ 2 ^ (n + 1) := by omega
    have h2 : 2 * 2 ^ (n + 1) + 3 ≤ 5 * 2 ^ (n + 1) := by omega
    have h3 : (n + 1) * (2 * 2 ^ (n + 1) + 3) ≤ 2 ^ (n + 1) * (5 * 2 ^ (n + 1)) :=
      Nat.mul_le_mul h1 h2
    have h4 : 2 ^ (n + 1) * (5 * 2 ^ (n + 1)) ≤ 5 * (2 ^ (n + 1)) ^ 3 := by
      have : (2 ^ (n + 1)) ^ 2 ≤ (2 ^ (n + 1)) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    omega
  have hlin : 3 * (6 * n + 32) + 10 + 32 + 12 + 20 ≤ 150 * (2 ^ (n + 1)) ^ 3 := by
    have h1 : 1 ≤ (2 ^ (n + 1)) ^ 3 := Nat.one_le_pow 3 _ (by omega)
    have h2 : n ≤ (2 ^ (n + 1)) ^ 3 := by
      have : n ≤ 2 ^ (n + 1) := by omega
      have : 2 ^ (n + 1) ≤ (2 ^ (n + 1)) ^ 3 := by
        calc 2 ^ (n + 1) = (2 ^ (n + 1)) ^ 1 := by simp
          _ ≤ (2 ^ (n + 1)) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    nlinarith
  nlinarith

/-- `ber76TwoTTLang` belongs to `E` (`DTIME(2^{O(n)})`). -/
theorem ber76TwoTTLang_inE : InE ber76TwoTTLang := by
  refine ⟨16, ber76TwoTTProg, fun w => ?_⟩
  have hisnil := evalBound_isNil (evalBound_var [w] 0)
  have h1p : 1 ≤ 2 ^ (14 * (w.length + 1)) := Nat.one_le_two_pow
  have h4_le : expLinBound 4 w.length ≤ expLinBound 14 w.length :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h16_ge : expLinBound 14 w.length + expLinBound 4 w.length + 32 ≤ expLinBound 16 w.length := by
    simp only [expLinBound] at h4_le ⊢
    have hsum : 16 * (w.length + 1) = 14 * (w.length + 1) + 2 * (w.length + 1) := by ring
    rw [hsum, pow_add]
    have h4 : 4 ≤ 2 ^ (2 * (w.length + 1)) := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (2 * (w.length + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
    have h14 : 32 ≤ 2 ^ (14 * (w.length + 1)) := by
      calc 32 = 2 ^ 5 := by decide
        _ ≤ 2 ^ (14 * (w.length + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  cases w with
  | nil =>
    have hb := evalBound_ite (t := .const [])
      (f := .letIn (.tail (.var 0))
        (.ite (.headIsTrue (.var 1))
          (.ite (.call diagProg (.var 0))
            (.isNil (.call univEProg (.var 0))) (.call univEProg (.var 0)))
          (.call diagProg (.var 0))))
      hisnil (by simpa [boolToWord] using evalBound_const [[]] [])
    exact (hb.mono (by omega)).to_evalWordProg
  | cons b x =>
    have htail : EvalBound (.tail (.var 0)) [b :: x] x (1 + 1) := by
      simpa using evalBound_tail (evalBound_var [b :: x] 0)
    have hhead : EvalBound (.headIsTrue (.var 1)) [x, b :: x] (boolToWord b) (1 + 1) := by
      have hv : headIsTrueFn (b :: x) = boolToWord b := by cases b <;> rfl
      simpa [hv] using evalBound_headIsTrue (evalBound_var [x, b :: x] 1)
    have hx_le : x.length ≤ (b :: x).length := by simp
    have hmon14 : expLinBound 14 x.length ≤ expLinBound 14 (b :: x).length :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hmon4 : expLinBound 4 x.length ≤ expLinBound 4 (b :: x).length :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hcallD : EvalBound (.call diagProg (.var 0)) [x, b :: x] (boolToWord (diagLang x))
        (1 + expLinBound 14 x.length + 1) := by
      simpa using evalBound_call (evalBound_var [x, b :: x] 0)
        (evalBound_of_evalWordProg (diagProg_decides x))
    cases b with
    | false =>
      have hite2 : EvalBound
          (.ite (.headIsTrue (.var 1))
            (.ite (.call diagProg (.var 0))
              (.isNil (.call univEProg (.var 0))) (.call univEProg (.var 0)))
            (.call diagProg (.var 0)))
          [x, false :: x] (boolToWord (diagLang x)) (expLinBound 14 x.length + 8) :=
        evalBound_ite_false_mono hhead (by simp [boolToWord]) hcallD (by omega)
      have hlet := evalBound_letIn htail hite2
      have hite1 : EvalBound ber76TwoTTProg [false :: x] (boolToWord (ber76TwoTTLang (false :: x)))
          (expLinBound 16 (false :: x).length) :=
        evalBound_ite_false_mono hisnil (by simp [boolToWord]) hlet (by omega)
      exact hite1.to_evalWordProg
    | true =>
      have hcallU : EvalBound (.call univEProg (.var 0)) [x, true :: x] (boolToWord (univELang x))
          (1 + expLinBound 4 x.length + 1) := by
        simpa using evalBound_call (evalBound_var [x, true :: x] 0)
          (evalBound_of_evalWordProg (univEProg_decides x))
      cases hd : diagLang x with
      | false =>
        have hite3 : EvalBound
            (.ite (.call diagProg (.var 0))
              (.isNil (.call univEProg (.var 0))) (.call univEProg (.var 0)))
            [x, true :: x] (boolToWord (univELang x)) (expLinBound 14 x.length + expLinBound 4 x.length + 8) :=
          evalBound_ite_false_mono hcallD (by simp [hd, boolToWord]) hcallU (by omega)
        have hite2 : EvalBound
            (.ite (.headIsTrue (.var 1))
              (.ite (.call diagProg (.var 0))
                (.isNil (.call univEProg (.var 0))) (.call univEProg (.var 0)))
              (.call diagProg (.var 0)))
            [x, true :: x] (boolToWord (univELang x)) (expLinBound 14 x.length + expLinBound 4 x.length + 14) :=
          evalBound_ite_true_mono hhead (by simp [boolToWord]) hite3 (by omega)
        have hlet := evalBound_letIn htail hite2
        have hbx : ber76TwoTTLang (true :: x) = univELang x := by simp [ber76TwoTTLang, hd]
        rw [hbx]
        have hite1 : EvalBound ber76TwoTTProg [true :: x] (boolToWord (univELang x))
            (expLinBound 16 (true :: x).length) :=
          evalBound_ite_false_mono hisnil (by simp [boolToWord]) hlet (by omega)
        exact hite1.to_evalWordProg
      | true =>
        have hnotU : EvalBound (.isNil (.call univEProg (.var 0))) [x, true :: x]
            (boolToWord (!univELang x)) (1 + expLinBound 4 x.length + 1 + 1) := by
          have h1 := evalBound_isNil hcallU
          have hb : (boolToWord (univELang x)).isEmpty = !univELang x := by cases univELang x <;> rfl
          rwa [hb] at h1
        have hite3 : EvalBound
            (.ite (.call diagProg (.var 0))
              (.isNil (.call univEProg (.var 0))) (.call univEProg (.var 0)))
            [x, true :: x] (boolToWord (!univELang x)) (expLinBound 14 x.length + expLinBound 4 x.length + 8) :=
          evalBound_ite_true_mono hcallD (by simp [hd, boolToWord]) hnotU (by omega)
        have hite2 : EvalBound
            (.ite (.headIsTrue (.var 1))
              (.ite (.call diagProg (.var 0))
                (.isNil (.call univEProg (.var 0))) (.call univEProg (.var 0)))
              (.call diagProg (.var 0)))
            [x, true :: x] (boolToWord (!univELang x)) (expLinBound 14 x.length + expLinBound 4 x.length + 14) :=
          evalBound_ite_true_mono hhead (by simp [boolToWord]) hite3 (by omega)
        have hlet := evalBound_letIn htail hite2
        have hbx : ber76TwoTTLang (true :: x) = !univELang x := by simp [ber76TwoTTLang, hd]
        rw [hbx]
        have hite1 : EvalBound ber76TwoTTProg [true :: x] (boolToWord (!univELang x))
            (expLinBound 16 (true :: x).length) :=
          evalBound_ite_false_mono hisnil (by simp [boolToWord]) hlet (by omega)
        exact hite1.to_evalWordProg

/-- `ber76TwoTTLang` is `≤_{2-tt}^p`-complete for `E`. -/
theorem ber76TwoTTLang_isTwoTTCompleteE : IsTwoTTCompleteE ber76TwoTTLang := by
  refine ⟨ber76TwoTTLang_inE, fun A hA => ?_⟩
  rcases univELang_isMCompleteE.2 A hA with ⟨f, hf, hrf⟩
  refine ⟨fun x => false :: f x, fun x => true :: f x, xor,
    polyFn_consBit false hf, polyFn_consBit true hf, fun x => ?_⟩
  simp only [ber76TwoTTLang, hrf x]
  cases diagLang (f x) <;> cases univELang (f x) <;> decide

/-- **Flagship Theorem 3 (Berman 1976 Section 3 — `≤_{2-tt}^p`-Complete `P`-Bi-Immune /
`a.e.`-Hard Set in `E`):**
There exists a language `B ∈ E` that is `≤_{2-tt}^p`-complete for `E` yet is `DTIME(2^n)`-bi-immune,
`P`-bi-immune, and almost-everywhere polynomial-time hard (`IsPolyHardAE B`), hence NOT
`≤_m^p`-complete for `E`. -/
theorem ber76_two_tt_complete_e_bi_immune :
    ∃ B : Lang,
      IsTwoTTCompleteE B ∧
      IsDTIMEBiImmune (fun n => 2 ^ n) B ∧
      IsPBiImmune B ∧
      IsPolyHardAE B ∧
      ¬ IsMCompleteE B := by
  refine ⟨ber76TwoTTLang, ber76TwoTTLang_isTwoTTCompleteE, ber76TwoTTLang_isDTIMEExpBiImmune,
    ber76TwoTTLang_isPBiImmune, isPBiImmune_imp_isPolyHardAE ber76TwoTTLang_isPBiImmune, fun hmc => ?_⟩
  exact (ber76_complete_e_not_p_immune_and_io_easy hmc).2.2.2.2.1 ber76TwoTTLang_isPBiImmune

end PNP.Ber76

