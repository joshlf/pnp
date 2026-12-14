/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.RS59FiniteAutomataCore
import PNP.PetrovOkhotin2NFAtoUFACore
import PNP.MF71AutomataSuccinctnessCore
import PNP.Raskin18TournamentAndChebyshevCore
import PNP.Raskin18ModularRemainderCore
import PNP.Raskin18UnaryUFAComplementTheorem

/-!
# Raskin (2018) Atlas: Unary 1UFA Complementation and Sweeping 2DFA-to-1NFA Succinctness

Zero-direct-`Mathlib` synthesis atlas integrating Mikhail Raskin,
*"A Superpolynomial Lower Bound for the Size of Non-Deterministic Complement of an Unambiguous
Automaton"* (*ICALP 2018*, LIPIcs Vol. 107, Art. 138, pp. 138:1-138:11,
`https://doi.org/10.4230/LIPIcs.ICALP.2018.138`; `https://arxiv.org/abs/1711.03993`),
with the clean public automata anchors `PNP.RS59FiniteAutomataCore`,
`PNP.PetrovOkhotin2NFAtoUFACore`, and `PNP.MF71AutomataSuccinctnessCore`:

1. **`MF71AutomataSuccinctnessCore.nfaSize` <-> `RS59NFA` Bridge (`Section 1`):**
   - Bidirectional language-preserving, state-count-preserving conversion between Mathlib `NFA`
     (`nfaSize`) and `RS59NFA` (`rs59NFAToMathlibNFA`, `mathlibNFAToRS59NFA`).
   - Transfers both `ICALP Theorem 1` (unary `1UFA -> 1NFA` complement lower bound) and
     `ICALP Theorem 15` (unary `swDFA -> 1NFA` lower bound) directly onto `MF71.nfaSize`.
2. **Full `0`-BB / `0`-PNT / `0`-MT Scope Record (`Section 2`):**
   - `Raskin18ScopeRecord` packages the tournament Bernoulli bound, pure-`Rat` `(1 - 1/b^2)^(b^2)
     < 2/5` bound, elementary `[M, 8M]` Chebyshev prime supply, `ICALP Lemmas 5, 6, 7, 9, 11, 12,
     14`, `ICALP Theorems 1 & 15`, and `+1` `acceptSweep` `TwoWayDFA` size `<= 2 + sum_i m_i`.
3. **Boundary Controls and Master Atlas Synthesis (`Section 3`):**
   - Bundles the transitive tournament, `b = 1` base degeneracy, `n < min P` (`q = 2 <= n = 3`),
     and `1`-indexing collapse controls in `raskin18_unary_ufa_complement_atlas`.
-/

set_option autoImplicit false

namespace PNP.Raskin18UnaryUFAComplementAtlas

open PNP.RS59FiniteAutomataCore
open PNP.PetrovOkhotin2NFAtoUFACore
open PNP.MF71AutomataSuccinctnessCore
open PNP.Raskin18TournamentAndChebyshevCore
open PNP.Raskin18ModularRemainderCore
open PNP.Raskin18UnaryUFAComplementTheorem

/-! ## Section 1: Bridge Between `RS59NFA` and `MF71AutomataSuccinctnessCore.nfaSize` -/

/-- Converts an `RS59NFA Q alpha` into a Mathlib `NFA alpha Q` on the exact same state type. -/
def rs59NFAToMathlibNFA {Q α : Type} (N : RS59NFA Q α) : NFA α Q where
  step q a := { q' | N.step q a q' = true }
  start := { q | N.start q = true }
  accept := { q | N.accept q = true }

/-- Converts a Mathlib `NFA alpha Q` into an `RS59NFA Q alpha` on the exact same state type. -/
noncomputable def mathlibNFAToRS59NFA {Q α : Type} (M : NFA α Q) : RS59NFA Q α where
  start q := by classical exact decide (q ∈ M.start)
  step q a q' := by classical exact decide (q' ∈ M.step q a)
  accept q := by classical exact decide (q ∈ M.accept)

/-- `rs59NFAToMathlibNFA` preserves `nfaSize = Fintype.card Q`. -/
theorem rs59NFAToMathlibNFA_size {Q α : Type} [Fintype Q] (N : RS59NFA Q α) :
    nfaSize (rs59NFAToMathlibNFA N) = Fintype.card Q :=
  rfl

/-- State-set evolution bridge for `rs59NFAToMathlibNFA`. -/
theorem rs59NFAToMathlibNFA_evalFrom {Q α : Type} (N : RS59NFA Q α) :
    ∀ (w : List α) (S : Set Q) (q' : Q),
      q' ∈ (rs59NFAToMathlibNFA N).evalFrom S w ↔ ∃ q ∈ S, N.reaches q w q'
  | [], S, q' => by
      simp only [NFA.evalFrom_nil, RS59NFA.reaches_nil]
      exact ⟨fun h => ⟨q', h, rfl⟩, fun ⟨_, hq, hEq⟩ => hEq ▸ hq⟩
  | a :: v, S, q' => by
      rw [NFA.evalFrom_cons, rs59NFAToMathlibNFA_evalFrom N v]
      simp only [NFA.mem_stepSet, rs59NFAToMathlibNFA, Set.mem_ofPred_eq, RS59NFA.reaches_cons]
      exact ⟨fun ⟨q₁, ⟨q, hq, hst⟩, hrest⟩ => ⟨q, hq, q₁, hst, hrest⟩,
        fun ⟨q, hq, q₁, hst, hrest⟩ => ⟨q₁, ⟨q, hq, hst⟩, hrest⟩⟩

/-- Language equivalence between `rs59NFAToMathlibNFA N` and `N`. -/
theorem rs59NFAToMathlibNFA_accepts {Q α : Type} (N : RS59NFA Q α) (w : List α) :
    w ∈ (rs59NFAToMathlibNFA N).accepts ↔ N.accepts w := by
  change (∃ q₁ ∈ (rs59NFAToMathlibNFA N).accept,
      q₁ ∈ (rs59NFAToMathlibNFA N).evalFrom (rs59NFAToMathlibNFA N).start w) ↔ N.accepts w
  simp only [rs59NFAToMathlibNFA_evalFrom]
  simp only [rs59NFAToMathlibNFA, Set.mem_ofPred_eq, RS59NFA.accepts]
  exact ⟨fun ⟨q₁, hacc, q₀, h0, hreach⟩ => ⟨q₀, q₁, h0, hreach, hacc⟩,
    fun ⟨q₀, q₁, h0, hreach, hacc⟩ => ⟨q₁, hacc, q₀, h0, hreach⟩⟩

/-- State-set evolution bridge for `mathlibNFAToRS59NFA`. -/
theorem mathlibNFAToRS59NFA_evalFrom {Q α : Type} (M : NFA α Q) :
    ∀ (w : List α) (S : Set Q) (q' : Q),
      q' ∈ M.evalFrom S w ↔ ∃ q ∈ S, (mathlibNFAToRS59NFA M).reaches q w q'
  | [], S, q' => by
      simp only [NFA.evalFrom_nil, RS59NFA.reaches_nil]
      exact ⟨fun h => ⟨q', h, rfl⟩, fun ⟨_, hq, hEq⟩ => hEq ▸ hq⟩
  | a :: v, S, q' => by
      rw [NFA.evalFrom_cons, mathlibNFAToRS59NFA_evalFrom M v]
      simp only [NFA.mem_stepSet, mathlibNFAToRS59NFA, decide_eq_true_eq, RS59NFA.reaches_cons]
      exact ⟨fun ⟨q₁, ⟨q, hq, hst⟩, hrest⟩ => ⟨q, hq, q₁, hst, hrest⟩,
        fun ⟨q, hq, q₁, hst, hrest⟩ => ⟨q₁, ⟨q, hq, hst⟩, hrest⟩⟩

/-- Language equivalence between `mathlibNFAToRS59NFA M` and `M`. -/
theorem mathlibNFAToRS59NFA_accepts {Q α : Type} (M : NFA α Q) (w : List α) :
    (mathlibNFAToRS59NFA M).accepts w ↔ w ∈ M.accepts := by
  change (∃ q₀ q₁, (mathlibNFAToRS59NFA M).start q₀ = true ∧
      (mathlibNFAToRS59NFA M).reaches q₀ w q₁ ∧ (mathlibNFAToRS59NFA M).accept q₁ = true) ↔
    ∃ q₁ ∈ M.accept, q₁ ∈ M.evalFrom M.start w
  simp only [mathlibNFAToRS59NFA_evalFrom, mathlibNFAToRS59NFA, decide_eq_true_eq]
  exact ⟨fun ⟨q₀, q₁, h0, hreach, hacc⟩ => ⟨q₁, hacc, q₀, h0, hreach⟩,
    fun ⟨q₁, hacc, q₀, h0, hreach⟩ => ⟨q₀, q₁, h0, hreach, hacc⟩⟩

/-- **MF71 `nfaSize` Transfer of `ICALP Theorem 1`:**
For every `d >= 1`, there exists an unambiguous unary `RS59NFA` `raskinUFA p` such that every
Mathlib `NFA Unit Q` (`[Fintype Q]`) recognizing the complement of `L(raskinUFA p)` has
`nfaSize M > (nfaSize (rs59NFAToMathlibNFA (raskinUFA p))) ^ d`. -/
theorem mf71_raskin18_ufa_complement_nfaSize_lb {d : ℕ} (hd : 1 ≤ d) :
    ∃ p : RaskinParams,
      IsUnambiguousNFA (raskinUFA p) ∧
      (∀ (Q : Type) [Fintype Q] (M : NFA Unit Q),
        (∀ w : List Unit, w ∈ M.accepts ↔ w ∉ (rs59NFAToMathlibNFA (raskinUFA p)).accepts) →
          (nfaSize (rs59NFAToMathlibNFA (raskinUFA p))) ^ d < nfaSize M) := by
  obtain ⟨p, _, _, hufa, _, _, _, _, _, _, _, hlb⟩ :=
    theorem1_raskin18_unary_ufa_complement_lb hd
  refine ⟨p, hufa, fun Q _ M hM => ?_⟩
  have hcomp : ∀ w : List Unit, (mathlibNFAToRS59NFA M).accepts w ↔ ¬ (raskinUFA p).accepts w := by
    intro w
    rw [mathlibNFAToRS59NFA_accepts, hM w, rs59NFAToMathlibNFA_accepts]
  exact (hlb Q (mathlibNFAToRS59NFA M) hcomp).1

/-- **MF71 `nfaSize` Transfer of `ICALP Theorem 15` (`swDFA -> 1NFA`):**
For every `d >= 1`, there exists a halting unary sweeping `TwoWayDFA` `S` (with `+1` `acceptSweep`
state, `<= 2 + sum_i m_i` states) such that every equivalent Mathlib `NFA Unit Q` (`[Fintype Q]`)
satisfies `|Q_S| ^ d < nfaSize M`. -/
theorem mf71_raskin18_swdfa_to_nfaSize_lb {d : ℕ} (hd : 1 ≤ d) :
    ∃ (p : RaskinParams),
      IsSweepingTwoWayDFA (raskinSwDFACompl p) ∧
      Fintype.card (Option (CycleState p)) ≤ 2 + ∑ i : Fin p.n, p.modulus i ∧
      (∀ w, (raskinSwDFACompl p).halts w) ∧
      (∀ (Q : Type) [Fintype Q] (M : NFA Unit Q),
        (∀ w : List Unit, w ∈ M.accepts ↔ (raskinSwDFACompl p).accepts w) →
          (Fintype.card (Option (CycleState p))) ^ d < nfaSize M) := by
  obtain ⟨p, _, _, _, _, _, _, hswC, _, hswC_spec, _, hlb⟩ :=
    theorem1_raskin18_unary_ufa_complement_lb hd
  refine ⟨p, hswC, (lemma14_swdfa_languages_and_size p).2.2.2.1, fun w => (hswC_spec w).1, ?_⟩
  intro Q _ M hM
  have hcomp : ∀ w : List Unit, (mathlibNFAToRS59NFA M).accepts w ↔ ¬ (raskinUFA p).accepts w := by
    intro w
    rw [mathlibNFAToRS59NFA_accepts, hM w, (hswC_spec w).2]
  exact (hlb Q (mathlibNFAToRS59NFA M) hcomp).2

/-! ## Section 2: Full Zero-Black-Box / Zero-PNT Scope Record -/

/-- Complete scope record for Raskin (2018) `ICALP 2018 Art. 138` / `arXiv:1711.03993`, uniting
all combinatorial, number-theoretic, and automata-theoretic milestones. -/
structure Raskin18ScopeRecord : Prop where
  -- Pure-Nat tournament Bernoulli inequality `2 * 3^k * k^(2k) < 2^(2k^2)` (`k >= 3`).
  tournament_bernoulli : type_of% @tournament_bernoulli_ineq
  -- Pure-Rat three-term binomial bound `(1 - 1/b^2)^(b^2) < 2/5` (`b >= 2`).
  rat_two_fifths_bound : type_of% @one_sub_inv_sq_pow_lt_two_fifths
  -- ICALP Lemma 9 / arXiv Lemma 6: exact-size tournament with no small inbound-covering set.
  lemma9_tournament_existence : type_of% @Tournament.exists_tournament_noSmallInboundCovering_exact
  -- ICALP Lemma 7: greedy vertex-disjoint matching extraction.
  lemma7_disjoint_matching : type_of% @Tournament.exists_tournament_with_matching_property
  -- Elementary `[M, 8M]` Chebyshev prime supply (`0`-PNT replacement for ICALP Lemma 10).
  chebyshev_prime_supply : type_of% @exists_chebyshev_primes
  -- ICALP Lemma 5 / arXiv Lemma 8: unambiguity of 1-indexed acceptable remainders.
  lemma5_unambiguity : type_of% @RaskinParams.acceptableRem_unique
  -- ICALP Lemma 12 / arXiv Lemma 9: controlled-edge CRT prime-divisor lower bound.
  lemma12_crt_prime_count : type_of% @RaskinParams.lemma12_prime_divisors_card
  -- ICALP Lemma 12 pure-Nat `3/5` power bound `M^(3 * b^n) < x^5`.
  lemma12_pow_bound : type_of% @RaskinParams.lemma12_pow_lower_bound
  -- ICALP Lemma 5 automaton-level `IsUnambiguousNFA` on `PetrovOkhotin2NFAtoUFACore`.
  ufa_unambiguous : type_of% @raskinUFA_isUnambiguous
  -- ICALP Lemma 14: halting sweeping `TwoWayDFA` with `+1` `acceptSweep` state (`<= 2 + sum m_i`).
  lemma14_swdfa : type_of% @lemma14_swdfa_languages_and_size
  -- ICALP Lemma 11: unary complement `RS59NFA` state lower bound via cycle pumping.
  lemma11_nfa_lb : type_of% @lemma11_complement_nfa_pow_bound
  -- ICALP Theorem 1 / arXiv Theorems 4 & 10: superpolynomial `1UFA -> 1NFA` complement LB for all `d >= 1`.
  theorem1_main_lb : type_of% @theorem1_raskin18_unary_ufa_complement_lb
  -- ICALP Theorem 15: superpolynomial `swDFA -> 1NFA` unary separation for all `d >= 1`.
  theorem15_swdfa_lb : type_of% @theorem15_raskin18_swdfa_to_nfa_superpolynomial

/-- Verified witness of `Raskin18ScopeRecord`. -/
theorem raskin18_scope_record : Raskin18ScopeRecord where
  tournament_bernoulli := @tournament_bernoulli_ineq
  rat_two_fifths_bound := @one_sub_inv_sq_pow_lt_two_fifths
  lemma9_tournament_existence := @Tournament.exists_tournament_noSmallInboundCovering_exact
  lemma7_disjoint_matching := @Tournament.exists_tournament_with_matching_property
  chebyshev_prime_supply := @exists_chebyshev_primes
  lemma5_unambiguity := @RaskinParams.acceptableRem_unique
  lemma12_crt_prime_count := @RaskinParams.lemma12_prime_divisors_card
  lemma12_pow_bound := @RaskinParams.lemma12_pow_lower_bound
  ufa_unambiguous := @raskinUFA_isUnambiguous
  lemma14_swdfa := @lemma14_swdfa_languages_and_size
  lemma11_nfa_lb := @lemma11_complement_nfa_pow_bound
  theorem1_main_lb := @theorem1_raskin18_unary_ufa_complement_lb
  theorem15_swdfa_lb := @theorem15_raskin18_swdfa_to_nfa_superpolynomial

/-! ## Section 3: Boundary Controls and Master Atlas Synthesis -/

/-- Bundled negative boundary controls verifying the sharpness of all guards:
transitive tournament (`1`-covering set), `b = 1` base degeneracy, `n < min P` (`q = 2 <= n = 3`)
collision, and `1`-indexing collapse when label `0` is used. -/
theorem raskin18_boundary_controls :
    (type_of% @Tournament.transitive_tournament_inboundCovering_one) ∧
    (type_of% @base_one_degenerate_control) ∧
    (type_of% @guard_n_lt_min_P_counterexample) ∧
    (type_of% @zero_indexing_collapse_counterexample) :=
  ⟨@Tournament.transitive_tournament_inboundCovering_one,
   base_one_degenerate_control,
   guard_n_lt_min_P_counterexample,
   @zero_indexing_collapse_counterexample⟩

/-- **Master Raskin (2018) Atlas Theorem (`raskin18_unary_ufa_complement_atlas`):**
Unites the complete `0`-BB / `0`-PNT / `0`-MT formalization (`Raskin18ScopeRecord`), the
`MF71AutomataSuccinctnessCore.nfaSize` bridges for both `ICALP Theorem 1` and `ICALP Theorem 15`,
and all boundary-guard negative controls. -/
theorem raskin18_unary_ufa_complement_atlas :
    Raskin18ScopeRecord ∧
    (type_of% @mf71_raskin18_ufa_complement_nfaSize_lb) ∧
    (type_of% @mf71_raskin18_swdfa_to_nfaSize_lb) ∧
    (type_of% @raskin18_boundary_controls) :=
  ⟨raskin18_scope_record,
   @mf71_raskin18_ufa_complement_nfaSize_lb,
   @mf71_raskin18_swdfa_to_nfaSize_lb,
   raskin18_boundary_controls⟩

end PNP.Raskin18UnaryUFAComplementAtlas
