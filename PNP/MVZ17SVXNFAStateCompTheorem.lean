/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import PNP.MVZ17PrimitivePolyOrbitCore
import PNP.RS59DecisionAndSeparationTheorem

/-!
# Non-Unary SV-XNFA State Complexity and Basis-Change Equivalence (Marais–van Zijl 2017)

Proves the main state-complexity and basis-change theorems of:

- Laurette Marais and Lynette van Zijl, *"Descriptional Complexity of Non-Unary Self-Verifying
  Symmetric Difference Automata"*, *EPTCS* 252:157–169, 2017 (`doi:10.4204/EPTCS.252.16`,
  `https://arxiv.org/abs/1708.06466`; journal version *IJFCS* 33(06n07):667–685, 2022,
  `doi:10.1142/S0129054122410076`).

## Main Contents

1. **Theorem 3 (`mvz17_theorem3_binary_state_complexity`):** For every `n ≥ 2`, constructs an
   `n`-state binary `SV-XNFA` whose language `L_n` is accepted by a `2^(n-1)`-state `RS59DFA` and
   requires at least `2^(n-1)` states in every equivalent `RS59DFA`. For `n = 2`, uses an explicit
   2-state parity witness; for `n ≥ 3`, proves direct `a^*`-suffix pairwise Myhill–Nerode
   distinguishability of all `2^(n-1)` odd-weight states and applies
   `RS59DecisionAndSeparationTheorem.myhill_nerode_card_lower_bound`. Also records the overall
   state-complexity bracket `2^(n-1) ≤ max sc(n) ≤ 2^n - 1` (`mvz17_state_complexity_bracket`).
2. **Corollary 3.1 (`mvz17_corollary3_1_mary_state_complexity`):** Extends Theorem 3 to every
   `m`-ary alphabet (`m ≥ 2`, `n ≥ 2`).
3. **Theorem 4 (`mvz17_theorem4_change_of_basis`) & `|GL(n, Z_2)|` Bound:** Formalizes
   `GL(n, ZMod 2)` change of basis (`M'_σ = A⁻¹ M_σ A`, `v(Q'_0) = v(Q_0) A`,
   `v(F'^a)^T = A⁻¹ v(F^a)^T`, `v(F'^r)^T = A⁻¹ v(F^r)^T`), proves language equivalence,
   self-verification invariance, `XDFA` state-graph isomorphism, and right group-action laws,
   proves the exact formula `Fintype.card (GL (Fin n) (ZMod 2)) = ∏_{k=0}^{n-1} (2^n - 2^k)`, and
   bounds distinct non-identity basis-change equivalents by `|GL(n, Z_2)| - 1`.
4. **Example 3 and Stabilizer Sharpness:** Verifies the 4-state ternary change of basis in
   Example 3 (including nonempty `F'^a ∩ F'^r = {q_2}` and reject state `{q_0, q_1, q_2}`) and
   exhibits a non-identity stabilizer witnessing strictness of the `|GL(n, Z_2)| - 1` upper bound.
-/

namespace PNP.MVZ17SVXNFAStateCompTheorem

open Polynomial Matrix
open PNP.RS59FiniteAutomataCore
open PNP.RS59DecisionAndSeparationTheorem
open PNP.MVZ17SVXNFACore
open PNP.MVZ17PrimitivePolyOrbitCore

/-! ## Section 1: Theorem 3 (`n = 2` Witness and `n ≥ 3` Direct `a^*`-Suffix Myhill–Nerode) -/

/-- Explicit 2-state binary `SV-XNFA` witness for `n = 2`: `M_a` swaps `q_0 ↔ q_1`, `M_b = I_2`,
`Q_0 = {q_0}`, `F^a = {q_0}`, `F^r = {q_1}`. -/
def witnessSVXNFA2 : SVXNFA 2 BinSym :=
  SVXNFA.ofMatrices
    (fun s => match s with
      | BinSym.a => !![(0 : ZMod 2), 1; 1, 0]
      | BinSym.b => !![(1 : ZMod 2), 0; 0, 1])
    ({0} : Finset (Fin 2)) ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2)) <| by
      intro w
      have horb : ∀ u : List BinSym,
          stateVec ({0} : Finset (Fin 2)) ᵥ*
            XNFA.wordMatrix (fun s => match s with
              | BinSym.a => !![(0 : ZMod 2), 1; 1, 0]
              | BinSym.b => !![(1 : ZMod 2), 0; 0, 1]) u = stateVec ({0} : Finset (Fin 2)) ∨
          stateVec ({0} : Finset (Fin 2)) ᵥ*
            XNFA.wordMatrix (fun s => match s with
              | BinSym.a => !![(0 : ZMod 2), 1; 1, 0]
              | BinSym.b => !![(1 : ZMod 2), 0; 0, 1]) u = stateVec ({1} : Finset (Fin 2)) := by
        intro u
        induction u using List.reverseRecOn with
        | nil => left; simp
        | append_singleton u s ih =>
          rw [XNFA.wordMatrix_append, ← Matrix.vecMul_vecMul]
          have h1 : XNFA.wordMatrix (fun s => match s with
              | BinSym.a => !![(0 : ZMod 2), 1; 1, 0]
              | BinSym.b => !![(1 : ZMod 2), 0; 0, 1]) [s] =
              match s with
              | BinSym.a => !![(0 : ZMod 2), 1; 1, 0]
              | BinSym.b => !![(1 : ZMod 2), 0; 0, 1] := by simp
          rw [h1]
          rcases ih with h | h <;> rw [h] <;> cases s
          · right; decide
          · left; decide
          · left; decide
          · right; decide
      rcases horb w with h | h <;> rw [h] <;> decide

/-- Equivalent 2-state `RS59DFA` for `witnessSVXNFA2`. -/
def witnessDFA2 : RS59DFA Bool BinSym where
  start := true
  step := fun q s => match s with | BinSym.a => !q | BinSym.b => q
  accept := id

/-- Transition matrix of `witnessSVXNFA2` on symbol `s`. -/
theorem witnessSVXNFA2_transMatrix (s : BinSym) :
    witnessSVXNFA2.transMatrix s =
      match s with
      | BinSym.a => !![(0 : ZMod 2), 1; 1, 0]
      | BinSym.b => !![(1 : ZMod 2), 0; 0, 1] := by
  unfold witnessSVXNFA2
  exact SVXNFA.transMatrix_ofMatrices _ _ _ _ _ s

/-- Exact correspondence between `witnessDFA2` and `witnessSVXNFA2` on all binary words. -/
theorem witnessDFA2_accepts_iff (w : List BinSym) :
    witnessDFA2.accepts w ↔ witnessSVXNFA2.accepts w := by
  have hvec : ∀ u : List BinSym,
      stateVec (witnessSVXNFA2.evalSubset u) =
        if witnessDFA2.eval u then stateVec ({0} : Finset (Fin 2))
        else stateVec ({1} : Finset (Fin 2)) := by
    intro u
    induction u using List.reverseRecOn with
    | nil =>
      rw [witnessSVXNFA2.stateVec_evalSubset, SVXNFA.wordMatrix]
      simp [witnessDFA2, RS59DFA.eval, witnessSVXNFA2, SVXNFA.ofMatrices]
    | append_singleton u s ih =>
      rw [witnessSVXNFA2.stateVec_evalSubset, SVXNFA.wordMatrix, XNFA.wordMatrix_append,
        ← Matrix.vecMul_vecMul, ← SVXNFA.wordMatrix, ← witnessSVXNFA2.stateVec_evalSubset, ih]
      have h1 : XNFA.wordMatrix witnessSVXNFA2.transMatrix [s] = witnessSVXNFA2.transMatrix s := by
        simp
      rw [h1, witnessSVXNFA2_transMatrix s, RS59DFA.eval_append]
      change _ = if witnessDFA2.step (witnessDFA2.eval u) s then _ else _
      cases hq : witnessDFA2.eval u <;> cases s <;> simp [witnessDFA2] <;> decide
  rw [witnessSVXNFA2.accepts_iff_acceptWeight]
  unfold SVXNFA.acceptWeight RS59DFA.accepts
  have hFa : witnessSVXNFA2.acceptF = ({0} : Finset (Fin 2)) := rfl
  rw [← witnessSVXNFA2.stateVec_evalSubset, hvec w, hFa]
  cases hq : witnessDFA2.eval w <;> simp [witnessDFA2] <;> decide

/-- Minimal `RS59DFA` lower bound for `witnessSVXNFA2`: every `RS59DFA` recognizing
`witnessSVXNFA2.accepts` has at least `2 = 2^(2 - 1)` states. -/
theorem witnessSVXNFA2_min_dfa_lb {Q : Type} [Fintype Q] (A : RS59DFA Q BinSym)
    (hA : ∀ w, A.accepts w ↔ witnessSVXNFA2.accepts w) :
    2 ≤ Fintype.card Q := by
  let ws : Fin 2 → List BinSym := fun i => if i.val = 0 then [] else [BinSym.a]
  have hlb := myhill_nerode_card_lower_bound A witnessSVXNFA2.accepts hA ws <| by
    intro i j hij
    refine ⟨[], ?_⟩
    simp only [List.append_nil, ← witnessDFA2_accepts_iff]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp [ws, witnessDFA2, RS59DFA.accepts, RS59DFA.eval]
    · simp [ws, witnessDFA2, RS59DFA.accepts, RS59DFA.eval]
    · exact absurd rfl hij
  simpa [Fintype.card_fin] using hlb

/-- Acceptance criterion for `witnessSVXNFA n hn φ hφ`: `w` is accepted iff the `0`-th coordinate
of the reached state vector equals `1`. -/
theorem witnessSVXNFA_accepts_iff_coord0 {n : ℕ} (hn : 3 ≤ n) {φ : (ZMod 2)[X]}
    (hφ : IsPrimitivePoly (n - 1) φ) (w : List BinSym) :
    (witnessSVXNFA n hn φ hφ).accepts w ↔
      (stateVec ((witnessSVXNFA n hn φ hφ).evalSubset w)) ⟨0, by omega⟩ = 1 := by
  rw [SVXNFA.accepts_iff_acceptWeight]
  unfold SVXNFA.acceptWeight
  rw [← SVXNFA.stateVec_evalSubset]
  have hFa : (witnessSVXNFA n hn φ hφ).acceptF = ({⟨0, by omega⟩} : Finset (Fin n)) := rfl
  rw [hFa]
  unfold dotProduct stateVec
  rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
  · simp
  · intro i _ hne
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **Direct `a^*`-Suffix Myhill–Nerode Distinguishability (`n ≥ 3`):** any two distinct odd-weight
subsets `S₁ ≠ S₂` of `Fin n` are separated by some unary suffix `a^t` under `M_a =
companionMatrix n ((X + 1) φ)`. -/
theorem witnessSVXNFA_a_suffix_distinguish {n : ℕ} (hn : 3 ≤ n) {φ : (ZMod 2)[X]}
    (hφ : IsPrimitivePoly (n - 1) φ) {S₁ S₂ : Finset (Fin n)}
    (hS₁ : Odd S₁.card) (hS₂ : Odd S₂.card) (hne : S₁ ≠ S₂) :
    ∃ t : ℕ,
      (stateVec S₁ ᵥ* (companionMatrix n (witnessPolyA φ)) ^ t) ⟨0, by omega⟩ ≠
      (stateVec S₂ ᵥ* (companionMatrix n (witnessPolyA φ)) ^ t) ⟨0, by omega⟩ := by
  let cA := witnessPolyA φ
  let MA := companionMatrix n cA
  let q0 : Finset (Fin n) := {⟨0, by omega⟩}
  let P := 2 ^ (n - 1) - 1
  have hcA_monic : cA.Monic := witnessPolyA_monic hφ.monic
  have hcA_deg : cA.natDegree = n := witnessPolyA_natDegree (by omega) hφ.monic hφ.natDegree_eq
  have hcyc := mvz17_theorem2_a_cycle hn hφ
  have hP_pos : 1 ≤ P := by
    have : 4 ≤ 2 ^ (n - 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hcoord0_of_poly : ∀ (v : Fin n → ZMod 2), v ⟨0, by omega⟩ = (vecToPoly v).coeff 0 := by
    intro v
    rw [coeff_vecToPoly]
    have h0 : 0 < n := by omega
    simp [h0]
  have hq0_a1_zero : (stateVec q0 ᵥ* MA ^ 1) ⟨0, by omega⟩ = 0 := by
    rw [hcoord0_of_poly (stateVec q0 ᵥ* MA ^ 1),
      mvz17_lemma1_start_q0_pow (by omega) hcA_monic hcA_deg, pow_one,
      (Polynomial.modByMonic_eq_self_iff hcA_monic).mpr]
    · simp
    · rw [Polynomial.degree_X, Polynomial.degree_eq_natDegree hcA_monic.ne_zero, hcA_deg]
      change ((1 : ℕ) : WithBot ℕ) < (n : WithBot ℕ)
      exact Nat.cast_lt.mpr (by omega)
  have hdphi_zero_eq_one : (stateVec (dPhiSet n φ)) ⟨0, by omega⟩ = 1 := by
    have hmem := (dPhiSet_odd_and_mem_zero hn hφ).2
    simp [stateVec, hmem]
  -- Case 1: one of `S₁, S₂` is `d_φ`.
  by_cases h1d : S₁ = dPhiSet n φ
  · subst h1d
    have h2ne : S₂ ≠ dPhiSet n φ := hne.symm
    obtain ⟨j, hjlt, hj⟩ := hcyc.2.2.2 S₂ hS₂ h2ne
    refine ⟨(P - j) + 1, ?_⟩
    rw [mvz17_lemma3_dphi_fixed_pow (by omega) hφ.monic hφ.natDegree_eq, hdphi_zero_eq_one]
    have hS2v : stateVec S₂ = stateVec q0 ᵥ* MA ^ j := by
      rw [← hj, stateVec_vecState]
    rw [hS2v, Matrix.vecMul_vecMul, ← pow_add,
      show j + (P - j + 1) = P + 1 by omega, pow_add, ← Matrix.vecMul_vecMul, hcyc.1,
      hq0_a1_zero]
    decide
  · by_cases h2d : S₂ = dPhiSet n φ
    · subst h2d
      obtain ⟨j, hjlt, hj⟩ := hcyc.2.2.2 S₁ hS₁ h1d
      refine ⟨(P - j) + 1, ?_⟩
      rw [mvz17_lemma3_dphi_fixed_pow (by omega) hφ.monic hφ.natDegree_eq, hdphi_zero_eq_one]
      have hS1v : stateVec S₁ = stateVec q0 ᵥ* MA ^ j := by
        rw [← hj, stateVec_vecState]
      rw [hS1v, Matrix.vecMul_vecMul, ← pow_add,
        show j + (P - j + 1) = P + 1 by omega, pow_add, ← Matrix.vecMul_vecMul, hcyc.1,
        hq0_a1_zero]
      decide
    · -- Case 2: both `S₁, S₂` lie on the `a`-cycle of `{q_0}`.
      obtain ⟨j, hjlt, hj⟩ := hcyc.2.2.2 S₁ hS₁ h1d
      obtain ⟨k, hklt, hk⟩ := hcyc.2.2.2 S₂ hS₂ h2d
      let r := P - j
      have hS1v : stateVec S₁ = stateVec q0 ᵥ* MA ^ j := by rw [← hj, stateVec_vecState]
      have hS2v : stateVec S₂ = stateVec q0 ᵥ* MA ^ k := by rw [← hk, stateVec_vecState]
      have hS1r : stateVec S₁ ᵥ* MA ^ r = stateVec q0 := by
        rw [hS1v, Matrix.vecMul_vecMul, ← pow_add, show j + r = P by omega, hcyc.1]
      let u : Fin n → ZMod 2 := stateVec S₂ ᵥ* MA ^ r
      have hu_odd : Odd (vecState u).card := by
        have hodd_pow : ∀ m : ℕ, Odd (vecState (stateVec S₂ ᵥ* MA ^ m)).card := by
          intro m
          induction m with
          | zero => simpa using hS₂
          | succ m ih =>
            rw [pow_succ, ← Matrix.vecMul_vecMul]
            have h := odd_card_vecState_vecMul_companion (by omega) hcA_monic hcA_deg
              (X_add_one_dvd_witnessPolyA φ) ih
            simpa [stateVec_vecState] using h
        exact hodd_pow r
      have hu_ne_q0 : u ≠ stateVec q0 := by
        intro huq0
        have hback : stateVec S₂ = stateVec S₁ := by
          calc stateVec S₂ = stateVec q0 ᵥ* MA ^ k := hS2v
            _ = (stateVec q0 ᵥ* MA ^ P) ᵥ* MA ^ k := by rw [hcyc.1]
            _ = stateVec q0 ᵥ* MA ^ (P + k) := by rw [Matrix.vecMul_vecMul, pow_add]
            _ = stateVec q0 ᵥ* MA ^ ((k + r) + j) := by congr 2; omega
            _ = (stateVec q0 ᵥ* MA ^ k ᵥ* MA ^ r) ᵥ* MA ^ j := by
              rw [pow_add, pow_add, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, Matrix.mul_assoc]
            _ = u ᵥ* MA ^ j := by rw [← hS2v]
            _ = stateVec q0 ᵥ* MA ^ j := by rw [huq0]
            _ = stateVec S₁ := hS1v.symm
        exact hne ((stateVecEquiv n).injective hback.symm)
      let p : (ZMod 2)[X] := vecToPoly u
      have hp_ne0 : p ≠ 0 := by
        intro hp0
        have hu0 : u = 0 := vecToPoly_injective (by simpa [p] using hp0)
        have hemp : vecState u = ∅ := by rw [hu0]; ext x; simp [vecState]
        rw [hemp, Finset.card_empty] at hu_odd
        exact Nat.not_odd_zero hu_odd
      have hp_deg_lt : p.natDegree < n := by
        have hlt := degree_vecToPoly_lt u
        rw [Polynomial.degree_eq_natDegree hp_ne0] at hlt
        exact Nat.cast_lt.mp hlt
      have hp_deg_pos : 1 ≤ p.natDegree := by
        by_contra h0
        have hd0 : p.natDegree = 0 := by omega
        have hlc : p.coeff 0 = 1 := by
          have hne0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ne0
          rw [Polynomial.leadingCoeff, hd0] at hne0
          exact (zmod2_eq_one_iff_ne_zero _).mpr hne0
        have hp1 : p = 1 := by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, hlc, map_one]
        have huq0 : u = stateVec q0 := vecToPoly_injective (by
          simpa [p, vecToPoly_stateVec_singleton, q0] using hp1)
        exact hu_ne_q0 huq0
      let D := p.natDegree
      let m := n - D
      have hm_pos : 1 ≤ m := by omega
      have hm_lt : m < n := by omega
      refine ⟨r + m, ?_⟩
      -- Left side (`S₁`): `q_0 · M_a^m` corresponds to `X^m`, whose constant term is `0`.
      have hleft : (stateVec S₁ ᵥ* MA ^ (r + m)) ⟨0, by omega⟩ = 0 := by
        rw [pow_add, ← Matrix.vecMul_vecMul, hS1r,
          hcoord0_of_poly (stateVec q0 ᵥ* MA ^ m),
          mvz17_lemma1_start_q0_pow (by omega) hcA_monic hcA_deg,
          (Polynomial.modByMonic_eq_self_iff hcA_monic).mpr]
        · simp [coeff_X_pow, show (0 : ℕ) ≠ m by omega]
        · rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hcA_monic.ne_zero, hcA_deg]
          exact Nat.cast_lt.mpr hm_lt
      -- Right side (`S₂`): `(X^m * p) %ₘ cA = cA + X^n + X^m * (p + X^D)` has constant term `1`.
      have hright : (stateVec S₂ ᵥ* MA ^ (r + m)) ⟨0, by omega⟩ = 1 := by
        rw [pow_add, ← Matrix.vecMul_vecMul]
        change (u ᵥ* MA ^ m) ⟨0, by omega⟩ = 1
        rw [hcoord0_of_poly (u ᵥ* MA ^ m),
          mvz17_lemma1_companion_pow_poly_map (by omega) hcA_monic hcA_deg]
        let q : (ZMod 2)[X] := p + X ^ D
        have hq_deg : q.degree < (D : WithBot ℕ) := by
          refine degree_lt_of_coeff_zero fun t ht => ?_
          rw [coeff_add, coeff_X_pow]
          by_cases htD : t = D
          · rw [htD]
            have hlc : p.coeff D = 1 := by
              have hne0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ne0
              rw [Polynomial.leadingCoeff] at hne0
              exact (zmod2_eq_one_iff_ne_zero _).mpr hne0
            simp [hlc, zmod2_add_self]
          · have hp0 : p.coeff t = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            simp [hp0, htD]
        let rem : (ZMod 2)[X] := cA + X ^ n + X ^ m * q
        have hrem_deg : rem.degree < cA.degree := by
          rw [Polynomial.degree_eq_natDegree hcA_monic.ne_zero, hcA_deg]
          refine degree_lt_of_coeff_zero fun t ht => ?_
          rw [coeff_add, coeff_add, coeff_X_pow]
          have h1 : (cA.coeff t + if t = n then (1 : ZMod 2) else 0) = 0 := by
            by_cases htn : t = n
            · rw [htn]
              have hlc : cA.coeff n = 1 := by rw [← hcA_deg]; exact hcA_monic.leadingCoeff
              simp [hlc, zmod2_add_self]
            · have hc0 : cA.coeff t = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
              simp [hc0, htn]
          have h2 : (X ^ m * q).coeff t = 0 := by
            have hdeg_mq : (X ^ m * q).degree < (n : WithBot ℕ) := by
              by_cases hq0 : q = 0
              · rw [hq0, mul_zero, Polynomial.degree_zero]
                exact WithBot.bot_lt_coe n
              · rw [Polynomial.degree_mul, Polynomial.degree_X_pow]
                have hq_nat : q.natDegree < D := by
                  rw [Polynomial.degree_eq_natDegree hq0] at hq_deg
                  exact Nat.cast_lt.mp hq_deg
                rw [Polynomial.degree_eq_natDegree hq0]
                have hsum : ((m : WithBot ℕ) + (q.natDegree : WithBot ℕ)) =
                    ((m + q.natDegree : ℕ) : WithBot ℕ) := rfl
                rw [hsum]
                exact Nat.cast_lt.mpr (by omega)
            exact Polynomial.coeff_eq_zero_of_degree_lt
              (lt_of_lt_of_le hdeg_mq (Nat.cast_le.mpr ht))
          rw [h1, h2, add_zero]
        have hdecomp : rem + cA * 1 = X ^ m * p := by
          have hp_eq : p = X ^ D + q := by
            simp only [q]
            rw [add_comm (X ^ D), add_assoc, zmod2_poly_add_self, add_zero]
          have hmd : m + D = n := by omega
          calc rem + cA * 1
              = (cA + cA) + X ^ n + X ^ m * q := by simp only [rem]; ring
            _ = 0 + X ^ n + X ^ m * q := by rw [zmod2_poly_add_self]
            _ = X ^ (m + D) + X ^ m * q := by rw [zero_add, hmd]
            _ = X ^ m * (X ^ D + q) := by rw [pow_add, ← mul_add]
            _ = X ^ m * p := by rw [← hp_eq]
        have hmod : (X ^ m * p) %ₘ cA = rem :=
          (Polynomial.div_modByMonic_unique (f := X ^ m * p) 1 rem hcA_monic
            ⟨hdecomp, hrem_deg⟩).2
        rw [hmod]
        simp only [rem, coeff_add, coeff_X_pow]
        have h0n : (0 : ℕ) ≠ n := by omega
        have hXm0 : (X ^ m * q).coeff 0 = 0 := by
          obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
          rw [hm', pow_succ', mul_assoc, Polynomial.coeff_X_mul_zero]
        simp only [h0n, ↓reduceIte, add_zero, hXm0]
        exact witnessPolyA_coeff_zero hn hφ
      rw [hleft, hright]
      decide

/-- Minimal `RS59DFA` state lower bound for `witnessSVXNFA n hn φ hφ` (`n ≥ 3`): every `RS59DFA`
accepting its language requires at least `2 ^ (n - 1)` states, via
`RS59DecisionAndSeparationTheorem.myhill_nerode_card_lower_bound`. -/
theorem witnessSVXNFA_min_dfa_lb {n : ℕ} (hn : 3 ≤ n) {φ : (ZMod 2)[X]}
    (hφ : IsPrimitivePoly (n - 1) φ) {Q : Type} [Fintype Q] (A : RS59DFA Q BinSym)
    (hA : ∀ w, A.accepts w ↔ (witnessSVXNFA n hn φ hφ).accepts w) :
    2 ^ (n - 1) ≤ Fintype.card Q := by
  let N := witnessSVXNFA n hn φ hφ
  have hreach := (mvz17_lemma4_witness_reachability hn hφ).2.2.1
  let ws : { S : Finset (Fin n) // Odd S.card } → List BinSym :=
    fun S => Classical.choose ((hreach S.1).mpr S.2)
  have hws : ∀ S : { S : Finset (Fin n) // Odd S.card }, N.evalSubset (ws S) = S.1 :=
    fun S => Classical.choose_spec ((hreach S.1).mpr S.2)
  have hlb := myhill_nerode_card_lower_bound A N.accepts hA ws <| by
    intro S₁ S₂ hne
    have hne1 : S₁.1 ≠ S₂.1 := fun h => hne (Subtype.ext h)
    obtain ⟨t, ht⟩ := witnessSVXNFA_a_suffix_distinguish hn hφ S₁.2 S₂.2 hne1
    refine ⟨List.replicate t BinSym.a, ?_⟩
    rw [witnessSVXNFA_accepts_iff_coord0 hn hφ, witnessSVXNFA_accepts_iff_coord0 hn hφ]
    have hstep : ∀ S : { S : Finset (Fin n) // Odd S.card },
        stateVec (N.evalSubset (ws S ++ List.replicate t BinSym.a)) =
          stateVec S.1 ᵥ* (companionMatrix n (witnessPolyA φ)) ^ t := by
      intro S
      rw [N.stateVec_evalSubset, SVXNFA.wordMatrix, XNFA.wordMatrix_append,
        ← Matrix.vecMul_vecMul, ← SVXNFA.wordMatrix, ← N.stateVec_evalSubset, hws S,
        XNFA.wordMatrix_replicate, witnessSVXNFA_transMatrix hn hφ BinSym.a]
      rfl
    rw [hstep S₁, hstep S₂]
    intro hiff
    apply ht
    rcases zmod2_eq_zero_or_one
        ((stateVec S₁.1 ᵥ* (companionMatrix n (witnessPolyA φ)) ^ t) ⟨0, by omega⟩) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one
        ((stateVec S₂.1 ᵥ* (companionMatrix n (witnessPolyA φ)) ^ t) ⟨0, by omega⟩) with h2 | h2
    · rw [h1, h2]
    · exfalso
      have h1eq : (stateVec S₁.1 ᵥ* (companionMatrix n (witnessPolyA φ)) ^ t) ⟨0, by omega⟩ = 1 :=
        hiff.mpr h2
      rw [h1] at h1eq
      exact absurd h1eq (by decide)
    · exfalso
      have h2eq : (stateVec S₂.1 ᵥ* (companionMatrix n (witnessPolyA φ)) ^ t) ⟨0, by omega⟩ = 1 :=
        hiff.mp h1
      rw [h2] at h2eq
      exact absurd h2eq (by decide)
    · rw [h1, h2]
  rwa [card_odd_finset_eq (by omega)] at hlb

/-- **Theorem 3 (Marais–van Zijl 2017, Section 4, all `n ≥ 2`):** for every `n ≥ 2`, there exists
a language `L_n` over `{a, b}` accepted by an `n`-state binary `SV-XNFA` such that:
1. `L_n` is accepted by an explicit `RS59DFA` with `2 ^ (n - 1)` states, and
2. every `RS59DFA` accepting `L_n` has at least `2 ^ (n - 1)` states. -/
theorem mvz17_theorem3_binary_state_complexity {n : ℕ} (hn : 2 ≤ n) :
    ∃ (L : List BinSym → Prop) (N : SVXNFA n BinSym),
      (∀ w, N.accepts w ↔ L w) ∧
      (∃ (Q₀ : Type) (_ : Fintype Q₀) (_ : DecidableEq Q₀) (D₀ : RS59DFA Q₀ BinSym),
        (∀ w, D₀.accepts w ↔ L w) ∧ Fintype.card Q₀ = 2 ^ (n - 1)) ∧
      (∀ {Q : Type} [Fintype Q] (A : RS59DFA Q BinSym),
        (∀ w, A.accepts w ↔ L w) → 2 ^ (n - 1) ≤ Fintype.card Q) := by
  by_cases hn2 : n = 2
  · subst hn2
    refine ⟨witnessSVXNFA2.accepts, witnessSVXNFA2, fun _ => Iff.rfl,
      ⟨Bool, inferInstance, inferInstance, witnessDFA2, witnessDFA2_accepts_iff, by decide⟩,
      fun A hA => witnessSVXNFA2_min_dfa_lb A hA⟩
  · have hn3 : 3 ≤ n := by omega
    obtain ⟨φ, hφ⟩ := exists_primitivePoly (d := n - 1) (by omega)
    let N := witnessSVXNFA n hn3 φ hφ
    let D₀ := companionOddWeightDFA (by omega : 1 ≤ n)
      (witnessPoly n φ)
      (fun s => by
        cases s
        · exact witnessPolyA_monic hφ.monic
        · exact (witnessPolyB_monic_and_deg (by omega) hφ.natDegree_eq).1)
      (fun s => by
        cases s
        · exact witnessPolyA_natDegree (by omega) hφ.monic hφ.natDegree_eq
        · exact (witnessPolyB_monic_and_deg (by omega) hφ.natDegree_eq).2)
      (fun s => by
        cases s
        · exact X_add_one_dvd_witnessPolyA φ
        · exact (witnessPolyB_dvd_and_coeff_zero hn3 hφ).1)
      ({⟨0, by omega⟩} : Finset (Fin n))
    have hD0_acc : ∀ w, D₀.accepts w ↔ N.accepts w := by
      intro w
      have hvec : stateVec (N.evalSubset w) = stateVec (D₀.eval w).1 := by
        rw [N.stateVec_evalSubset, companionOddWeightDFA_eval_stateVec]
        have hM : N.transMatrix = fun s => companionMatrix n (witnessPoly n φ s) := by
          funext s
          exact witnessSVXNFA_transMatrix hn3 hφ s
        have hstart : N.start = ({⟨0, by omega⟩} : Finset (Fin n)) := rfl
        rw [SVXNFA.wordMatrix, hM, hstart]
      have hsub : N.evalSubset w = (D₀.eval w).1 := (stateVecEquiv n).injective hvec
      unfold RS59DFA.accepts SVXNFA.accepts XNFA.accepts
      change decide (Odd ((D₀.eval w).1 ∩ ({⟨0, by omega⟩} : Finset (Fin n))).card) = true ↔
        decide (Odd (N.evalSubset w ∩ ({⟨0, by omega⟩} : Finset (Fin n))).card) = true
      rw [hsub]
    refine ⟨N.accepts, N, fun _ => Iff.rfl,
      ⟨{ S : Finset (Fin n) // Odd S.card }, inferInstance, inferInstance, D₀,
        hD0_acc, card_odd_finset_eq (by omega)⟩,
      fun A hA => witnessSVXNFA_min_dfa_lb hn3 hφ A hA⟩

/-- **Overall Non-Unary `SV-XNFA` State-Complexity Bracket (`2^(n-1) ≤ max sc(n) ≤ 2^n - 1`):**
combines the general `2^n - 1` upper bound (`toSVXDFA`) with Theorem 3's exact `2^(n-1)`
witness lower bound for every `n ≥ 2`. -/
theorem mvz17_state_complexity_bracket {n : ℕ} (hn : 2 ≤ n) :
    (∀ {α : Type} (N : SVXNFA n α),
      RecognizedBy1DFA N.accepts ∧
      ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (A : RS59DFA Q α),
        (∀ w, A.accepts w ↔ N.accepts w) ∧ Fintype.card Q = 2 ^ n - 1) ∧
    (∃ (L : List BinSym → Prop) (N : SVXNFA n BinSym),
      (∀ w, N.accepts w ↔ L w) ∧
      (∀ {Q : Type} [Fintype Q] (A : RS59DFA Q BinSym),
        (∀ w, A.accepts w ↔ L w) → 2 ^ (n - 1) ≤ Fintype.card Q)) := by
  constructor
  · intro α N
    obtain ⟨Q, hF, hD, A, hA, hcard⟩ := N.mvz17_svxnfa_upper_bound_2_pow_sub_one
    exact ⟨⟨Q, hF, hD, A, hA⟩, Q, hF, hD, A, hA, hcard⟩
  · obtain ⟨L, N, hN, _, hlb⟩ := mvz17_theorem3_binary_state_complexity hn
    exact ⟨L, N, hN, hlb⟩

/-! ## Section 2: Corollary 3.1 (`m`-ary Alphabets for all `m, n ≥ 2`) -/

/-- Pull back an `SVXNFA` along an alphabet map `f : β → α`. -/
def pullbackAlphabet {n : ℕ} {α β : Type} (N : SVXNFA n α) (f : β → α) : SVXNFA n β where
  delta := fun p b => N.delta p (f b)
  start := N.start
  acceptF := N.acceptF
  rejectF := N.rejectF
  sv_cond := by
    intro w
    have hwm : XNFA.wordMatrix (fun b p q => if q ∈ N.delta p (f b) then (1 : ZMod 2) else 0) w =
        XNFA.wordMatrix (fun a p q => if q ∈ N.delta p a then (1 : ZMod 2) else 0) (w.map f) := by
      induction w with
      | nil => rfl
      | cons b w ih =>
        let M : Matrix (Fin n) (Fin n) (ZMod 2) :=
          fun p q => if q ∈ N.delta p (f b) then 1 else 0
        change M * XNFA.wordMatrix (fun b p q => if q ∈ N.delta p (f b) then (1 : ZMod 2) else 0) w =
          M * XNFA.wordMatrix (fun a p q => if q ∈ N.delta p a then (1 : ZMod 2) else 0) (w.map f)
        rw [ih]
    rw [hwm]
    exact N.sv_cond (w.map f)

/-- `pullbackAlphabet` evaluates on `w` identically to `N` on `w.map f`. -/
theorem pullbackAlphabet_accepts {n : ℕ} {α β : Type} (N : SVXNFA n α)
    (f : β → α) (w : List β) :
    (pullbackAlphabet N f).accepts w ↔ N.accepts (w.map f) := by
  rw [SVXNFA.accepts_iff_acceptWeight, SVXNFA.accepts_iff_acceptWeight]
  unfold SVXNFA.acceptWeight SVXNFA.wordMatrix
  have hwm : XNFA.wordMatrix (pullbackAlphabet N f).transMatrix w =
      XNFA.wordMatrix N.transMatrix (w.map f) := by
    induction w with
    | nil => rfl
    | cons b w ih =>
      simp only [List.map_cons, XNFA.wordMatrix_cons, ih]
      rfl
  rw [hwm]
  rfl

/-- Pull back an `RS59DFA` along an alphabet map `f : β → α`. -/
def pullbackDFA {Q α β : Type} (D : RS59DFA Q α) (f : β → α) : RS59DFA Q β where
  start := D.start
  step := fun q b => D.step q (f b)
  accept := D.accept

/-- `pullbackDFA` runs identically to `D` on `w.map f`. -/
theorem pullbackDFA_accepts {Q α β : Type} (D : RS59DFA Q α) (f : β → α) (w : List β) :
    (pullbackDFA D f).accepts w ↔ D.accepts (w.map f) := by
  have heval : ∀ (q : Q) (u : List β), (pullbackDFA D f).evalFrom q u = D.evalFrom q (u.map f) := by
    intro q u
    induction u generalizing q with
    | nil => rfl
    | cons b u ih => exact ih (D.step q (f b))
  unfold RS59DFA.accepts RS59DFA.eval
  rw [heval]
  rfl

/-- **Corollary 3.1 (Marais–van Zijl 2017, Section 4):** for every `m ≥ 2` and `n ≥ 2`, there
exists an `m`-ary language `L'_n` accepted by an `n`-state `m`-ary `SV-XNFA` whose equivalent
minimal `RS59DFA` has exact cardinality `2 ^ (n - 1)`. -/
theorem mvz17_corollary3_1_mary_state_complexity {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ∃ (L' : List (Fin m) → Prop) (N' : SVXNFA n (Fin m)),
      (∀ w, N'.accepts w ↔ L' w) ∧
      (∃ (Q₀ : Type) (_ : Fintype Q₀) (_ : DecidableEq Q₀) (D₀ : RS59DFA Q₀ (Fin m)),
        (∀ w, D₀.accepts w ↔ L' w) ∧ Fintype.card Q₀ = 2 ^ (n - 1)) ∧
      (∀ {Q : Type} [Fintype Q] (A : RS59DFA Q (Fin m)),
        (∀ w, A.accepts w ↔ L' w) → 2 ^ (n - 1) ≤ Fintype.card Q) := by
  obtain ⟨L, N, hN, ⟨Q₀, hF₀, hD₀, D₀, hD₀_acc, hcard₀⟩, hlb⟩ :=
    mvz17_theorem3_binary_state_complexity hn
  let proj : Fin m → BinSym := fun i => if i.val = 0 then BinSym.a else BinSym.b
  let emb : BinSym → Fin m := fun s => match s with
    | BinSym.a => ⟨0, by omega⟩
    | BinSym.b => ⟨1, by omega⟩
  have hproj_emb : ∀ s : BinSym, proj (emb s) = s := by
    intro s; cases s <;> simp [proj, emb]
  let N' := pullbackAlphabet N proj
  refine ⟨fun w => L (w.map proj), N',
    fun w => (pullbackAlphabet_accepts N proj w).trans (hN (w.map proj)),
    ⟨Q₀, hF₀, hD₀, pullbackDFA D₀ proj,
      fun w => (pullbackDFA_accepts D₀ proj w).trans (hD₀_acc (w.map proj)), hcard₀⟩,
    fun {Q} _ A hA => ?_⟩
  apply hlb (pullbackDFA A emb)
  intro w
  rw [pullbackDFA_accepts, hA]
  have hmap : (w.map emb).map proj = w := by
    induction w with
    | nil => rfl
    | cons s w ih => simp [hproj_emb, ih]
  dsimp only
  rw [hmap]

/-! ## Section 3: Theorem 4 (`GL(n, Z_2)` Change of Basis) and Exact Cardinality -/

/-- Extensionality lemma for `SVXNFA`: two `SVXNFA`s with identical `delta`, `start`, `acceptF`,
and `rejectF` are equal. -/
theorem svxnfa_ext {n : ℕ} {α : Type} {N₁ N₂ : SVXNFA n α}
    (hdelta : N₁.delta = N₂.delta) (hstart : N₁.start = N₂.start)
    (hacc : N₁.acceptF = N₂.acceptF) (hrej : N₁.rejectF = N₂.rejectF) :
    N₁ = N₂ := by
  cases N₁; cases N₂; cases hdelta; cases hstart; cases hacc; cases hrej; rfl

/-- Change-of-basis construction on an `SVXNFA` by `A ∈ GL(n, ZMod 2)` (Theorem 4 of
Marais–van Zijl 2017, with explicit column-vector transposes on `v(F^a)` and `v(F^r)`):
- `M'_σ = A⁻¹ M_σ A` for all `σ ∈ α`,
- `v(Q'_0) = v(Q_0) · A`,
- `v(F'^a)^T = A⁻¹ · v(F^a)^T`,
- `v(F'^r)^T = A⁻¹ · v(F^r)^T`. -/
def changeOfBasis {n : ℕ} {α : Type} (N : SVXNFA n α)
    (A : GL (Fin n) (ZMod 2)) : SVXNFA n α :=
  SVXNFA.ofMatrices
    (fun a => A⁻¹.val * N.transMatrix a * A.val)
    (vecState (stateVec N.start ᵥ* A.val))
    (vecState (A⁻¹.val *ᵥ stateVec N.acceptF))
    (vecState (A⁻¹.val *ᵥ stateVec N.rejectF)) <| by
      intro w
      have hwm : XNFA.wordMatrix (fun a => A⁻¹.val * N.transMatrix a * A.val) w =
          A⁻¹.val * N.wordMatrix w * A.val := by
        induction w with
        | nil =>
          simp [SVXNFA.wordMatrix]
        | cons a w ih =>
          rw [XNFA.wordMatrix_cons, ih]
          change (A⁻¹.val * N.transMatrix a * A.val) * (A⁻¹.val * N.wordMatrix w * A.val) =
            A⁻¹.val * (N.transMatrix a * N.wordMatrix w) * A.val
          have hAA : A.val * A⁻¹.val = 1 := Units.mul_inv A
          calc (A⁻¹.val * N.transMatrix a * A.val) * (A⁻¹.val * N.wordMatrix w * A.val)
              = A⁻¹.val * N.transMatrix a * (A.val * A⁻¹.val) * N.wordMatrix w * A.val := by
                simp only [Matrix.mul_assoc]
            _ = A⁻¹.val * N.transMatrix a * 1 * N.wordMatrix w * A.val := by rw [hAA]
            _ = A⁻¹.val * (N.transMatrix a * N.wordMatrix w) * A.val := by
                simp only [Matrix.mul_one, Matrix.mul_assoc]
      have hAA : A.val * A⁻¹.val = 1 := Units.mul_inv A
      have hconj : ∀ v : Fin n → ZMod 2,
          dotProduct (stateVec (vecState (stateVec N.start ᵥ* A.val)) ᵥ*
            (A⁻¹.val * N.wordMatrix w * A.val)) (stateVec (vecState (A⁻¹.val *ᵥ v))) =
          dotProduct (stateVec N.start ᵥ* N.wordMatrix w) v := by
        intro v
        rw [stateVec_vecState, stateVec_vecState, Matrix.vecMul_vecMul]
        have hmid : A.val * (A⁻¹.val * N.wordMatrix w * A.val) = N.wordMatrix w * A.val := by
          calc A.val * (A⁻¹.val * N.wordMatrix w * A.val)
              = (A.val * A⁻¹.val) * N.wordMatrix w * A.val := by simp only [Matrix.mul_assoc]
            _ = N.wordMatrix w * A.val := by rw [hAA, Matrix.one_mul]
        rw [hmid, ← Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          hAA, Matrix.one_mulVec]
      rw [hwm, hconj, hconj]
      exact N.sv_cond w

/-- Transition matrix of `changeOfBasis N A` equals `A⁻¹ * M_a * A`. -/
@[simp] theorem transMatrix_changeOfBasis {n : ℕ} {α : Type} (N : SVXNFA n α)
    (A : GL (Fin n) (ZMod 2)) (a : α) :
    (changeOfBasis N A).transMatrix a = A⁻¹.val * N.transMatrix a * A.val := by
  unfold changeOfBasis
  exact SVXNFA.transMatrix_ofMatrices _ _ _ _ _ a

/-- Word matrix of `changeOfBasis N A` equals `A⁻¹ * M_w * A`. -/
theorem wordMatrix_changeOfBasis {n : ℕ} {α : Type} (N : SVXNFA n α)
    (A : GL (Fin n) (ZMod 2)) (w : List α) :
    (changeOfBasis N A).wordMatrix w = A⁻¹.val * N.wordMatrix w * A.val := by
  induction w with
  | nil => simp [SVXNFA.wordMatrix]
  | cons a w ih =>
    change (changeOfBasis N A).transMatrix a * (changeOfBasis N A).wordMatrix w =
      A⁻¹.val * (N.transMatrix a * N.wordMatrix w) * A.val
    rw [transMatrix_changeOfBasis, ih]
    have hAA : A.val * A⁻¹.val = 1 := Units.mul_inv A
    calc (A⁻¹.val * N.transMatrix a * A.val) * (A⁻¹.val * N.wordMatrix w * A.val)
        = A⁻¹.val * N.transMatrix a * (A.val * A⁻¹.val) * N.wordMatrix w * A.val := by
          simp only [Matrix.mul_assoc]
      _ = A⁻¹.val * N.transMatrix a * 1 * N.wordMatrix w * A.val := by rw [hAA]
      _ = A⁻¹.val * (N.transMatrix a * N.wordMatrix w) * A.val := by
          simp only [Matrix.mul_one, Matrix.mul_assoc]

/-- Reached `XDFA` state isomorphism under basis change: `v(evalSubset' w) = v(evalSubset w) · A`. -/
theorem stateVec_evalSubset_changeOfBasis {n : ℕ} {α : Type} (N : SVXNFA n α)
    (A : GL (Fin n) (ZMod 2)) (w : List α) :
    stateVec ((changeOfBasis N A).evalSubset w) = stateVec (N.evalSubset w) ᵥ* A.val := by
  rw [SVXNFA.stateVec_evalSubset, SVXNFA.stateVec_evalSubset, wordMatrix_changeOfBasis]
  have hstart : (changeOfBasis N A).start = vecState (stateVec N.start ᵥ* A.val) := rfl
  rw [hstart, stateVec_vecState, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul]
  have hAA : A.val * A⁻¹.val = 1 := Units.mul_inv A
  congr 1
  calc A.val * (A⁻¹.val * N.wordMatrix w * A.val)
      = (A.val * A⁻¹.val) * N.wordMatrix w * A.val := by simp only [Matrix.mul_assoc]
    _ = N.wordMatrix w * A.val := by rw [hAA, Matrix.one_mul]

/-- **Theorem 4 (Marais–van Zijl 2017, Section 4):** for every `SVXNFA` `N` and every invertible
matrix `A ∈ GL(n, ZMod 2)`, `N' = changeOfBasis N A` is an `SVXNFA` with identical acceptance
weights, identical rejection weights, identical recognized language, and an isomorphic `XDFA`
transition graph via `S ↦ vecState (stateVec S ᵥ* A)`. -/
theorem mvz17_theorem4_change_of_basis {n : ℕ} {α : Type} (N : SVXNFA n α)
    (A : GL (Fin n) (ZMod 2)) :
    (∀ w, (changeOfBasis N A).acceptWeight w = N.acceptWeight w) ∧
    (∀ w, (changeOfBasis N A).rejectWeight w = N.rejectWeight w) ∧
    (∀ w, (changeOfBasis N A).accepts w ↔ N.accepts w) ∧
    (∀ w, (changeOfBasis N A).evalSubset w = vecState (stateVec (N.evalSubset w) ᵥ* A.val)) := by
  have hAA : A.val * A⁻¹.val = 1 := Units.mul_inv A
  have hacc : ∀ w, (changeOfBasis N A).acceptWeight w = N.acceptWeight w := by
    intro w
    unfold SVXNFA.acceptWeight
    rw [← SVXNFA.stateVec_evalSubset, ← SVXNFA.stateVec_evalSubset,
      stateVec_evalSubset_changeOfBasis]
    have hFa : (changeOfBasis N A).acceptF = vecState (A⁻¹.val *ᵥ stateVec N.acceptF) := rfl
    rw [hFa, stateVec_vecState, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hAA,
      Matrix.one_mulVec]
  have hrej : ∀ w, (changeOfBasis N A).rejectWeight w = N.rejectWeight w := by
    intro w
    unfold SVXNFA.rejectWeight
    rw [← SVXNFA.stateVec_evalSubset, ← SVXNFA.stateVec_evalSubset,
      stateVec_evalSubset_changeOfBasis]
    have hFr : (changeOfBasis N A).rejectF = vecState (A⁻¹.val *ᵥ stateVec N.rejectF) := rfl
    rw [hFr, stateVec_vecState, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hAA,
      Matrix.one_mulVec]
  refine ⟨hacc, hrej, fun w => ?_, fun w => ?_⟩
  · rw [SVXNFA.accepts_iff_acceptWeight, SVXNFA.accepts_iff_acceptWeight, hacc w]
  · apply (stateVecEquiv n).injective
    change stateVec ((changeOfBasis N A).evalSubset w) =
      stateVec (vecState (stateVec (N.evalSubset w) ᵥ* A.val))
    rw [stateVec_vecState, stateVec_evalSubset_changeOfBasis]

/-- Changing basis by the identity matrix leaves `N` unchanged. -/
theorem changeOfBasis_one {n : ℕ} {α : Type} (N : SVXNFA n α) :
    changeOfBasis N 1 = N := by
  apply svxnfa_ext
  · funext p a
    ext q
    simp only [changeOfBasis, SVXNFA.ofMatrices, Units.val_one, inv_one, Matrix.one_mul,
      Matrix.mul_one, Finset.mem_filter, Finset.mem_univ, true_and]
    change (if q ∈ N.delta p a then (1 : ZMod 2) else 0) = 1 ↔ q ∈ N.delta p a
    by_cases h : q ∈ N.delta p a <;> simp [h]
  · simp [changeOfBasis, SVXNFA.ofMatrices]
  · simp [changeOfBasis, SVXNFA.ofMatrices]
  · simp [changeOfBasis, SVXNFA.ofMatrices]

/-- Right group action property: `changeOfBasis (changeOfBasis N A) B = changeOfBasis N (A * B)`. -/
theorem changeOfBasis_mul {n : ℕ} {α : Type} (N : SVXNFA n α)
    (A B : GL (Fin n) (ZMod 2)) :
    changeOfBasis (changeOfBasis N A) B = changeOfBasis N (A * B) := by
  have hinv : (A * B)⁻¹.val = B⁻¹.val * A⁻¹.val := by
    rw [_root_.mul_inv_rev]; rfl
  apply svxnfa_ext
  · funext p a
    ext q
    change q ∈ Finset.univ.filter (fun q =>
        (B⁻¹.val * (changeOfBasis N A).transMatrix a * B.val) p q = 1) ↔
      q ∈ Finset.univ.filter (fun q =>
        ((A * B)⁻¹.val * N.transMatrix a * (A * B).val) p q = 1)
    rw [transMatrix_changeOfBasis, hinv]
    simp only [Units.val_mul, Matrix.mul_assoc]
  · simp only [changeOfBasis, SVXNFA.ofMatrices, stateVec_vecState, Matrix.vecMul_vecMul,
      Units.val_mul]
  · simp only [changeOfBasis, SVXNFA.ofMatrices, stateVec_vecState, Matrix.mulVec_mulVec, hinv]
  · simp only [changeOfBasis, SVXNFA.ofMatrices, stateVec_vecState, Matrix.mulVec_mulVec, hinv]

/-- **Exact Cardinality of `GL(n, Z_2)` (Section 4):**
`|GL(n, Z_2)| = ∏_{k=0}^{n-1} (2^n - 2^k)`. -/
theorem mvz17_card_GL_zmod2 (n : ℕ) :
    Fintype.card (GL (Fin n) (ZMod 2)) = ∏ k ∈ Finset.range n, (2 ^ n - 2 ^ k) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← Nat.card_eq_fintype_card, Matrix.card_GL_field, ZMod.card]
  exact Fin.prod_univ_eq_prod_range (fun k => 2 ^ n - 2 ^ k) n

/-- Concrete cardinalities of `GL(n, Z_2)` for `n = 1, 2, 3, 4`: `1, 6, 168, 20160`. -/
theorem mvz17_card_GL_zmod2_small :
    Fintype.card (GL (Fin 1) (ZMod 2)) = 1 ∧
    Fintype.card (GL (Fin 2) (ZMod 2)) = 6 ∧
    Fintype.card (GL (Fin 3) (ZMod 2)) = 168 ∧
    Fintype.card (GL (Fin 4) (ZMod 2)) = 20160 := by
  simp only [mvz17_card_GL_zmod2]
  decide

/-- **Equivalent Basis-Change Family Upper Bound (`≤ |GL(n, Z_2)| - 1`):** for any `n`-state
`SVXNFA` `N`, the set of distinct OTHER equivalent `SVXNFA`s obtained from `N` via `GL(n, Z_2)`
change of basis has cardinality at most `(∏_{k=0}^{n-1} (2^n - 2^k)) - 1`. -/
theorem mvz17_change_of_basis_other_card_le {n : ℕ} {α : Type} (N : SVXNFA n α) :
    letI : DecidableEq (SVXNFA n α) := Classical.decEq _
    ((Finset.univ.image (fun A : GL (Fin n) (ZMod 2) => changeOfBasis N A)).erase N).card ≤
      (∏ k ∈ Finset.range n, (2 ^ n - 2 ^ k)) - 1 := by
  let : DecidableEq (SVXNFA n α) := Classical.decEq _
  have hmem : N ∈ Finset.univ.image (fun A : GL (Fin n) (ZMod 2) => changeOfBasis N A) :=
    Finset.mem_image.mpr ⟨1, Finset.mem_univ _, changeOfBasis_one N⟩
  rw [Finset.card_erase_of_mem hmem, ← mvz17_card_GL_zmod2]
  have hle : (Finset.univ.image (fun A : GL (Fin n) (ZMod 2) => changeOfBasis N A)).card ≤
      Fintype.card (GL (Fin n) (ZMod 2)) := by
    simpa [Finset.card_univ] using Finset.card_image_le
      (f := fun A : GL (Fin n) (ZMod 2) => changeOfBasis N A) (s := Finset.univ)
  omega

/-! ## Section 4: Example 3 (Non-Disjoint `F'^a ∩ F'^r`) and Stabilizer Sharpness -/

/-- Three-letter alphabet `{a, b, c}` for Example 3 (Section 4 of Marais–van Zijl 2017). -/
inductive TernSym : Type
  | a
  | b
  | c
  deriving DecidableEq, Repr

instance : Fintype TernSym where
  elems := {TernSym.a, TernSym.b, TernSym.c}
  complete := fun x => by cases x <;> simp

/-- Characteristic polynomial assignment for Example 3 (`n = 4`, ternary alphabet `{a, b, c}`):
`a ↦ X^4 + X^3 + X^2 + 1`, `b ↦ X^4 + X^3 + X + 1`, `c ↦ X^4 + X^2 + X + 1`. -/
noncomputable def example3Poly : TernSym → (ZMod 2)[X]
  | TernSym.a => X ^ 4 + X ^ 3 + X ^ 2 + 1
  | TernSym.b => X ^ 4 + X ^ 3 + X + 1
  | TernSym.c => X ^ 4 + X ^ 2 + X + 1

/-- Original 4-state ternary `SV-XNFA` `N` of Example 3 (`Q_0 = {0}`, `F^a = {0, 2}`,
`F^r = {1, 3}`). -/
noncomputable def example3N : SVXNFA 4 TernSym :=
  companionPartitionSVXNFA (by omega)
    example3Poly
    (fun s => by
      cases s
      · have h : example3Poly TernSym.a = X ^ 4 + (X ^ 3 + X ^ 2 + 1) := by
          simp [example3Poly, add_assoc]
        rw [h]
        exact Polynomial.monic_X_pow_add (by
          refine degree_lt_of_coeff_zero fun k hk => ?_
          simp [coeff_X_pow, coeff_one, show k ≠ 3 by omega, show k ≠ 2 by omega,
            show k ≠ 0 by omega])
      · have h : example3Poly TernSym.b = X ^ 4 + (X ^ 3 + X + 1) := by
          simp [example3Poly, add_assoc]
        rw [h]
        exact Polynomial.monic_X_pow_add (by
          refine degree_lt_of_coeff_zero fun k hk => ?_
          simp [coeff_X_pow, coeff_X, coeff_one, show k ≠ 3 by omega, show (1 : ℕ) ≠ k by omega,
            show k ≠ 0 by omega])
      · have h : example3Poly TernSym.c = X ^ 4 + (X ^ 2 + X + 1) := by
          simp [example3Poly, add_assoc]
        rw [h]
        exact Polynomial.monic_X_pow_add (by
          refine degree_lt_of_coeff_zero fun k hk => ?_
          simp [coeff_X_pow, coeff_X, coeff_one, show k ≠ 2 by omega, show (1 : ℕ) ≠ k by omega,
            show k ≠ 0 by omega]))
    (fun s => by
      cases s
      · have hlt : (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]).natDegree < (X ^ 4 : (ZMod 2)[X]).natDegree := by
          have hd := degree_lt_of_coeff_zero (n := 4) (p := X ^ 3 + X ^ 2 + 1) fun k hk => by
            simp [coeff_X_pow, coeff_one, show k ≠ 3 by omega, show k ≠ 2 by omega,
              show k ≠ 0 by omega]
          rw [Polynomial.natDegree_X_pow]
          exact Polynomial.natDegree_lt_iff_degree_lt (by
            intro h0
            have hc := congrArg (fun p : (ZMod 2)[X] => p.coeff 0) h0
            simp [coeff_X_pow] at hc) |>.mpr hd
        rw [show example3Poly TernSym.a = X ^ 4 + (X ^ 3 + X ^ 2 + 1) by
          simp [example3Poly, add_assoc],
          Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
      · have hlt : (X ^ 3 + X + 1 : (ZMod 2)[X]).natDegree < (X ^ 4 : (ZMod 2)[X]).natDegree := by
          have hd := degree_lt_of_coeff_zero (n := 4) (p := X ^ 3 + X + 1) fun k hk => by
            simp [coeff_X_pow, coeff_X, coeff_one, show k ≠ 3 by omega, show (1 : ℕ) ≠ k by omega,
              show k ≠ 0 by omega]
          rw [Polynomial.natDegree_X_pow]
          exact Polynomial.natDegree_lt_iff_degree_lt (by
            intro h0
            have hc := congrArg (fun p : (ZMod 2)[X] => p.coeff 0) h0
            simp [coeff_X_pow] at hc) |>.mpr hd
        rw [show example3Poly TernSym.b = X ^ 4 + (X ^ 3 + X + 1) by
          simp [example3Poly, add_assoc],
          Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
      · have hlt : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree < (X ^ 4 : (ZMod 2)[X]).natDegree := by
          have hd := degree_lt_of_coeff_zero (n := 4) (p := X ^ 2 + X + 1) fun k hk => by
            simp [coeff_X_pow, coeff_X, coeff_one, show k ≠ 2 by omega, show (1 : ℕ) ≠ k by omega,
              show k ≠ 0 by omega]
          rw [Polynomial.natDegree_X_pow]
          exact Polynomial.natDegree_lt_iff_degree_lt (by
            intro h0
            have hc := congrArg (fun p : (ZMod 2)[X] => p.coeff 0) h0
            simp [coeff_X_pow] at hc) |>.mpr hd
        rw [show example3Poly TernSym.c = X ^ 4 + (X ^ 2 + X + 1) by
          simp [example3Poly, add_assoc],
          Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow])
    (fun s => by
      cases s <;> rw [X_add_one_dvd_iff_eval_one] <;>
        simp only [example3Poly, eval_add, eval_pow, eval_X, eval_one, one_pow] <;> decide)
    ({0, 2} : Finset (Fin 4)) ({1, 3} : Finset (Fin 4))
    (by decide) (by decide)

/-- Basis-change matrix `A ∈ GL(4, Z_2)` of Example 3 (Section 4 of Marais–van Zijl 2017). -/
def example3A : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  !![0, 1, 1, 1;
     1, 0, 1, 0;
     1, 1, 0, 0;
     0, 1, 0, 1]

/-- Explicit inverse `A⁻¹` of `example3A` over `ZMod 2`. -/
def example3AInv : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  !![1, 1, 0, 1;
     1, 1, 1, 1;
     1, 0, 0, 1;
     1, 1, 1, 0]

/-- `example3A` packaged as an element of `GL (Fin 4) (ZMod 2)`. -/
def example3GL : GL (Fin 4) (ZMod 2) where
  val := example3A
  inv := example3AInv
  val_inv := by decide
  inv_val := by decide

/-- **Example 3 Verification (Section 4):** under the change of basis `example3GL`, `N' =
changeOfBasis example3N example3GL` satisfies:
1. `Q'_0 = {q_1, q_2, q_3}`,
2. `F'^a = {q_0, q_2}` and `F'^r = {q_2, q_3}`, with NONEMPTY overlap `F'^a ∩ F'^r = {q_2}`
   (confirming why Definition 2 must allow `F^a ∩ F^r ≠ ∅`),
3. The subset `{q_0, q_1, q_2}` is a reject state of `N'_D` (even count `2` in `F'^a`, odd count
   `1` in `F'^r`), and
4. `N'` accepts the exact same language as `example3N`. -/
theorem mvz17_example3_verified :
    let N' := changeOfBasis example3N example3GL
    N'.start = ({1, 2, 3} : Finset (Fin 4)) ∧
    N'.acceptF = ({0, 2} : Finset (Fin 4)) ∧
    N'.rejectF = ({2, 3} : Finset (Fin 4)) ∧
    N'.acceptF ∩ N'.rejectF = ({2} : Finset (Fin 4)) ∧
    (¬ Odd (({0, 1, 2} : Finset (Fin 4)) ∩ N'.acceptF).card ∧
      Odd (({0, 1, 2} : Finset (Fin 4)) ∩ N'.rejectF).card) ∧
    (∀ w, N'.accepts w ↔ example3N.accepts w) := by
  intro N'
  have hQ0 : N'.start = ({1, 2, 3} : Finset (Fin 4)) := by
    change vecState (stateVec ({0} : Finset (Fin 4)) ᵥ* example3A) = {1, 2, 3}
    decide
  have hFa : N'.acceptF = ({0, 2} : Finset (Fin 4)) := by
    change vecState (example3AInv *ᵥ stateVec ({0, 2} : Finset (Fin 4))) = {0, 2}
    decide
  have hFr : N'.rejectF = ({2, 3} : Finset (Fin 4)) := by
    change vecState (example3AInv *ᵥ stateVec ({1, 3} : Finset (Fin 4))) = {2, 3}
    decide
  refine ⟨hQ0, hFa, hFr, ?_, ?_, (mvz17_theorem4_change_of_basis example3N example3GL).2.2.1⟩
  · rw [hFa, hFr]; decide
  · rw [hFa, hFr]; decide

/-- Symmetric 4-state `SV-XNFA` witnessing a non-trivial basis-change stabilizer: `M` swaps
`q_0 ↔ q_1` and fixes `q_2, q_3`; `Q_0 = {q_0}`, `F^a = {q_0}`, `F^r = {q_1, q_2, q_3}`. -/
def stabilizerWitnessSVXNFA : SVXNFA 4 Unit :=
  SVXNFA.ofMatrices
    (fun _ => !![(0 : ZMod 2), 1, 0, 0;
                 1, 0, 0, 0;
                 0, 0, 1, 0;
                 0, 0, 0, 1])
    ({0} : Finset (Fin 4)) ({0} : Finset (Fin 4)) ({1, 2, 3} : Finset (Fin 4)) <| by
      intro w
      let M : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
        !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
      have horb : ∀ u : List Unit,
          stateVec ({0} : Finset (Fin 4)) ᵥ* XNFA.wordMatrix (fun (_ : Unit) => M) u =
            stateVec ({0} : Finset (Fin 4)) ∨
          stateVec ({0} : Finset (Fin 4)) ᵥ* XNFA.wordMatrix (fun (_ : Unit) => M) u =
            stateVec ({1} : Finset (Fin 4)) := by
        intro u
        induction u using List.reverseRecOn with
        | nil => left; simp
        | append_singleton u _ ih =>
          rw [XNFA.wordMatrix_append, ← Matrix.vecMul_vecMul]
          have h1 : XNFA.wordMatrix (fun (_ : Unit) => M) [()] = M := by simp
          rw [h1]
          rcases ih with h | h <;> rw [h]
          · right; decide
          · left; decide
      rcases horb w with h | h <;> rw [h] <;> decide

/-- Transposition matrix `P_{23} ∈ GL(4, Z_2)` swapping coordinates `2` and `3`. -/
def swap23GL : GL (Fin 4) (ZMod 2) where
  val := !![1, 0, 0, 0;
            0, 1, 0, 0;
            0, 0, 0, 1;
            0, 0, 1, 0]
  inv := !![1, 0, 0, 0;
            0, 1, 0, 0;
            0, 0, 0, 1;
            0, 0, 1, 0]
  val_inv := by decide
  inv_val := by decide

/-- If a non-identity element `g ≠ 1` in a finite group `G` satisfies `f g = f 1`, then the image
of `G` under `f` excluding `f 1` has cardinality strictly less than `|G| - 1`. -/
theorem card_image_erase_lt_of_stabilizer {G X : Type*} [Group G] [Fintype G] [DecidableEq G]
    [DecidableEq X] (f : G → X) (g : G) (hg : g ≠ 1) (hfix : f g = f 1) :
    ((Finset.univ.image f).erase (f 1)).card < Fintype.card G - 1 := by
  have hsub : Finset.univ.image f = (Finset.univ.erase g).image f := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨a, rfl⟩
      by_cases ha : a = g
      · exact ⟨1, ⟨hg.symm, trivial⟩, by rw [ha, hfix]⟩
      · exact ⟨a, ⟨ha, trivial⟩, rfl⟩
    · rintro ⟨a, _, rfl⟩
      exact ⟨a, rfl⟩
  have hmem : f 1 ∈ Finset.univ.image f := Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
  have hle : (Finset.univ.image f).card ≤ Fintype.card G - 1 := by
    rw [hsub]
    calc ((Finset.univ.erase g).image f).card
        ≤ (Finset.univ.erase g).card := Finset.card_image_le
      _ = Fintype.card G - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ g), Finset.card_univ]
  have hpos : 1 ≤ (Finset.univ.image f).card := Finset.one_le_card.mpr ⟨f 1, hmem⟩
  have hge2 : 2 ≤ Fintype.card G := by
    have hcard_pair : ({1, g} : Finset G).card = 2 := Finset.card_pair hg.symm
    have hle' : ({1, g} : Finset G).card ≤ Fintype.card G := Finset.card_le_univ _
    omega
  rw [Finset.card_erase_of_mem hmem]
  omega

/-- **Stabilizer Sharpness for Theorem 4:** `swap23GL ≠ 1` fixes `stabilizerWitnessSVXNFA`
verbatim under `changeOfBasis`, proving that the number of distinct non-identity equivalent
`SV-XNFA`s can be strictly less than `|GL(4, Z_2)| - 1 = 20159` (justifying the paper's sharp
upper-bound qualifier *"at most another `|GL(n, Z_2)| - 1`"*). -/
theorem mvz17_e6_stabilizer_sharpness :
    swap23GL ≠ 1 ∧
    changeOfBasis stabilizerWitnessSVXNFA swap23GL = stabilizerWitnessSVXNFA ∧
    letI : DecidableEq (SVXNFA 4 Unit) := Classical.decEq _
    ((Finset.univ.image (fun A : GL (Fin 4) (ZMod 2) =>
        changeOfBasis stabilizerWitnessSVXNFA A)).erase stabilizerWitnessSVXNFA).card <
      (∏ k ∈ Finset.range 4, (2 ^ 4 - 2 ^ k)) - 1 := by
  have hne1 : swap23GL ≠ 1 := by
    intro h
    have hv := congrArg Units.val h
    exact absurd hv (by decide)
  have hfix : changeOfBasis stabilizerWitnessSVXNFA swap23GL = stabilizerWitnessSVXNFA := by
    apply svxnfa_ext
    · funext p u
      ext q
      have hM : stabilizerWitnessSVXNFA.transMatrix u =
          !![(0 : ZMod 2), 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
        unfold stabilizerWitnessSVXNFA
        exact SVXNFA.transMatrix_ofMatrices _ _ _ _ _ u
      change q ∈ Finset.univ.filter (fun q =>
          (swap23GL⁻¹.val * stabilizerWitnessSVXNFA.transMatrix u * swap23GL.val) p q = 1) ↔
        q ∈ Finset.univ.filter (fun q =>
          (!![(0 : ZMod 2), 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]) p q = 1)
      rw [hM]
      have hconj : swap23GL⁻¹.val *
          !![(0 : ZMod 2), 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] * swap23GL.val =
          !![(0 : ZMod 2), 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
        decide
      rw [hconj]
    · change vecState (stateVec ({0} : Finset (Fin 4)) ᵥ* swap23GL.val) = {0}
      decide
    · change vecState (swap23GL⁻¹.val *ᵥ stateVec ({0} : Finset (Fin 4))) = {0}
      decide
    · change vecState (swap23GL⁻¹.val *ᵥ stateVec ({1, 2, 3} : Finset (Fin 4))) = {1, 2, 3}
      decide
  refine ⟨hne1, hfix, ?_⟩
  let : DecidableEq (SVXNFA 4 Unit) := Classical.decEq _
  have h1 : changeOfBasis stabilizerWitnessSVXNFA swap23GL =
      changeOfBasis stabilizerWitnessSVXNFA 1 := by
    rw [hfix, changeOfBasis_one]
  have hlt := card_image_erase_lt_of_stabilizer
    (fun A : GL (Fin 4) (ZMod 2) => changeOfBasis stabilizerWitnessSVXNFA A)
    swap23GL hne1 h1
  rw [changeOfBasis_one, mvz17_card_GL_zmod2] at hlt
  exact hlt

end PNP.MVZ17SVXNFAStateCompTheorem
