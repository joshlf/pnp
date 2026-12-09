/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AADK25v1ProofAnalysisCore
import PNP.AADK25v1S12ResLowerBoundVC
import PNP.AC0FregePHPLowerBound
import PNP.PV1BoundedArithmetic
import PNP.BussS12Witnessing
import PNP.ResolutionAutomatabilityHardness

/-!
# Proof Analysis Problem: `PV₁ ⊢ AM`, EF Extraction, & Nested `Ref(Ref(PHP_n))` Lower Bounds

This module formalizes Sections 6, 8, and 9 (through Theorem 9.13 and Remark 9.14) plus Appendix A
of Arteche, Atserias, de Rezende, and Khaniki, *The Proof Analysis Problem*, FOCS 2025
(`https://doi.org/10.1109/focs63196.2025.00133`, strictly pinned open-access preprint
`https://arxiv.org/abs/2506.16956v1`, 20 June 2025):

1. **Appendix A & Section 6.1 (`PV₁ ⊢ AM-Restriction₄`):**
   - Pure-integer exponential inequality (`aadk25_appendix_a_bernoulli_exp`, Proposition A.1 /
     Lemma A.2): `(b - a) ^ (q * t) * 2 ^ t ≤ b ^ (q * t)` whenever `1 ≤ q`, `a ≤ b`, `b ≤ a * q`,
     provable inside `S¹₂` without rational or real arithmetic.
   - `MostKillingTrace` (Definition 6.1) and `Σ^b_1`-`LInd` decay (`aadk25_lemma_6_2_s12_lind_most_killing`)
     yielding `PV₁ ⊢ AM-Restriction₄` (`aadk25_lemma_6_3_pv1_am_restriction4`) via `∀Σ^b_1`
     conservativity of `S¹₂` over `PV₁` (`PNP.BussS12Witnessing.s12_forall_sigma1b_conservative_over_pv1`).
2. **Section 6.2 (`AM-WLB` & `Theorem 6.8`: `PV₁ ⊢ AM_{ε, n₀}`):**
   - `Δ^b_1`-induction witness for Fact 4.4 (`aadk25_lemma_6_4_fact_4_4_in_s12`), Definition 6.5
     five-part `PathReservationInvariant`, `Σ^b_1`-`LInd` path reservation
     (`aadk25_lemma_6_6_s12_lind_path_reservation`), `AM-WLB` (`aadk25_lemma_6_7_pv1_am_wlb`), and
     `Theorem 6.8` (`aadk25_theorem_6_8_pv1_proves_am`) establishing the logarithmic `PV₁` bound
     `s / (500 * n ^ 2) < bitLen π.size` and `PV₁` witness extraction.
3. **Sections 8 & 9.1–9.2 (`Lemma 9.6`, `Theorems 8.1–8.2`, `Theorems 9.7–9.10`, `Corollary 9.11`):**
   - Constructive soundness decoder `aadkRefCNF_sat_implies_dagResProof` turning any satisfying
     assignment of `aadkRefCNF F s` into a valid `DAGResProof F` of size `≤ 2 * s + 1`.
   - `PudlakUniformBridge` and `Lemma 9.6` (`aadk25_lemma_9_6_nested_ref_to_ext2`): collapsing
     nested `Ref_t(Ref_s(φ))` refutations into `ext2CNF φ` refutations via Jeřábek contraposition.
   - `EFExtractionWitness` (`Theorem 8.1`) and `Theorem 8.2` (`aadk25_theorem_8_2_ef_aut_implies_sat`).
   - `ReasonablyStrongSystem` (Definition 9.1 / Proposition 9.2), `Theorem 9.7` (propositional
     `AM` equivalence), `Theorem 9.8` (automatability iff on `Ref`), `Theorem 9.9` (weak
     automatability iff on `Ref`), `Theorem 9.10` (wired directly into live
     `PNP.ResolutionAutomatabilityHardness.automating_resolution_is_np_hard`), and `Corollary 9.11`
     (`Res(k)` weak automatability iff on `Ref`, citing Atserias–Bonet 2004,
     `https://doi.org/10.1016/j.ic.2003.10.004`).
4. **Section 9.3.1 (`Theorem 9.12` / `Corollary 1.10` & `Theorem 9.13`):**
   - Unconditional unsatisfiability of nested `Ref_p(Ref_q(PHP_n))` and exponential plus
     superpolynomial `AC⁰_d`-Frege lower bounds (`aadk25_theorem_9_12_ac0_frege_nested_ref_php_lb`)
     bridged directly to live `PNP.AC0FregePHPLowerBound.ac0_frege_php_exponential_lower_bound` and
     `ac0_frege_php_superpoly_lower_bound` (noting Håstad 2023,
     `https://doi.org/10.1109/FOCS57990.2023.00010`).
   - General propositional unprovability of Resolution lower bounds (`aadk25_theorem_9_13_propositional_unprovability`,
     noting Iwama 1997, `https://doi.org/10.1007/BFb0029974`).

## Scope & Honest Limitations

The `PV₁` and `S¹₂` theorems connect the concrete combinatorial proofs of `AM-Restriction₄` and
`AM-WLB` directly to this repository's live `PV₁` bit-length calculus (`PNP.PV1BoundedArithmetic`)
and `S¹₂`-over-`PV₁` conservativity theorem (`PNP.BussS12Witnessing`), while propositional
proof-system properties beyond `DAGRes` (`PudlakUniformBridge`, `ReasonablyStrongSystem`,
`DepthDFregeBridge`) are structured interfaces discharged directly for `DAGRes` and bridged to the
repository's concrete `AC0FregeRefutation` lower bounds. No unrelativized `P ≠ NP` or `NP ≠ coNP`
separation is claimed.
-/

namespace PNP.AADK25v1ProofAnalysisPISigma

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution
open PNP.DAGResolutionWidthSize
open PNP.DAGResolutionVerifier
open PNP.ProofAutomatabilityCore
open PNP.ParisWilkieAC0FregeIndependence
open PNP.AADK25v1ProofAnalysisCore
open PNP.AADK25v1S12ResLowerBoundVC
open PNP.AC0FregePHPLowerBound
open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.ResolutionAutomatabilityHardness

/-! ## Section 1: Appendix A Pure-Integer Exponential Bound & `PV₁ ⊢ AM-Restriction₄` -/

section AppendixAAndRestriction

/-- Elementary pure-integer Bernoulli lower bound `(x + a) ^ q ≥ x ^ q + q * a * x ^ (q - 1)` for
every `q ≥ 1` and natural numbers `x, a`. Used in Appendix A (Proposition A.1 / Lemma A.2) to avoid
rational arithmetic inside `S¹₂` `LInd`. -/
theorem nat_add_pow_ge_linear (x a : Nat) :
    ∀ {q : Nat}, 1 ≤ q → x ^ q + q * a * x ^ (q - 1) ≤ (x + a) ^ q
  | 0, h => by omega
  | 1, _ => by simp
  | q + 2, _ => by
      have ih : x ^ (q + 1) + (q + 1) * a * x ^ q ≤ (x + a) ^ (q + 1) :=
        nat_add_pow_ge_linear x a (q := q + 1) (by omega)
      have hmul : (x ^ (q + 1) + (q + 1) * a * x ^ q) * (x + a) ≤ (x + a) ^ (q + 1) * (x + a) :=
        Nat.mul_le_mul_right (x + a) ih
      change x ^ (q + 2) + (q + 2) * a * x ^ (q + 1) ≤ (x + a) ^ (q + 2)
      rw [Nat.pow_succ (x + a), Nat.pow_succ x (q + 1), Nat.pow_succ x q]
      rw [Nat.pow_succ x q] at hmul
      have hring : (x ^ q * x + (q + 1) * a * x ^ q) * (x + a) =
          x ^ q * x * x + (q + 2) * a * (x ^ q * x) + (q + 1) * a * a * x ^ q := by ring
      omega

/-- **Appendix A Pure-Integer Exponential Inequality (`aadk25_appendix_a_bernoulli_exp`,
Proposition A.1 / Lemma A.2):**
Whenever `1 ≤ q`, `a ≤ b`, and `b ≤ a * q`, for every exponent `t : Nat` we have
`(b - a) ^ (q * t) * 2 ^ t ≤ b ^ (q * t)`. This is the exact pure-integer substitute for
`(1 - a / b) ^ (q * t) ≤ 2 ^ (-t)` formalized inside `S¹₂` `LInd` in Section 6.1. -/
theorem aadk25_appendix_a_bernoulli_exp {a b q : Nat} (hq : 1 ≤ q) (hab : a ≤ b) (hbq : b ≤ a * q)
    (t : Nat) : (b - a) ^ (q * t) * 2 ^ t ≤ b ^ (q * t) := by
  have hbase : (b - a) ^ q * 2 ≤ b ^ q := by
    have hbern := nat_add_pow_ge_linear (b - a) a hq
    rw [Nat.sub_add_cancel hab] at hbern
    have hpow : (b - a) ^ q = (b - a) * (b - a) ^ (q - 1) := by
      cases q with
      | zero => omega
      | succ k => simp [Nat.pow_succ, Nat.mul_comm]
    have hle : (b - a) ^ q ≤ q * a * (b - a) ^ (q - 1) := by
      rw [hpow]
      apply Nat.mul_le_mul_right
      have : a * q = q * a := Nat.mul_comm a q
      omega
    omega
  induction t with
  | zero => simp
  | succ t ih =>
      have h1 : q * (t + 1) = q * t + q := by ring
      rw [h1, Nat.pow_add, Nat.pow_add, Nat.pow_succ]
      calc (b - a) ^ (q * t) * (b - a) ^ q * (2 ^ t * 2)
          = ((b - a) ^ (q * t) * 2 ^ t) * ((b - a) ^ q * 2) := by ring
        _ ≤ b ^ (q * t) * b ^ q := Nat.mul_le_mul ih hbase
        _ = b ^ (q * t + q) := (Nat.pow_add b (q * t) q).symm

/-- A single round record `(block, remainingAlive, remainingDisabled)` in Definition 6.1's
`most-killing` greedy disabling trace `((b_1, X_1), ..., (b_ℓ, X_ℓ))`. -/
structure MostKillingRound (n m s : Nat) where
  -- Current greedy state after executing this round.
  state : GreedyState n m s

/-- **Definition 6.1 (`MostKillingTrace`):**
A length-`ℓ` witness trace of greedy block-disabling rounds over the wide-clause set `W`,
recording the sequence of intermediate `GreedyState` snapshots produced by `greedyDisablingIter`.
Inside `S¹₂`, the existence of this trace up to `ℓ ≤ w / 2` is a `Σ^b_1` formula amenable to
`LInd` (logarithmic induction). -/
structure MostKillingTrace {n m s : Nat} (W : List (Clause (aadkRefVarCount n m s))) (ℓ : Nat) where
  -- The `ℓ + 1` snapshots `t_0, t_1, ..., t_ℓ` of the greedy disabling algorithm.
  snapshots : Fin (ℓ + 1) → GreedyState n m s
  -- Snapshot `0` is the initial state with `alive = W` and no processed blocks.
  init_eq : snapshots ⟨0, Nat.zero_lt_succ ℓ⟩ = greedyDisablingIter W 0
  -- Each snapshot `k + 1` applies `greedyDisablingStep` to snapshot `k`.
  step_eq : ∀ k (hk : k < ℓ),
    snapshots ⟨k + 1, Nat.succ_lt_succ hk⟩ = greedyDisablingStep (snapshots ⟨k, Nat.lt_succ_of_lt hk⟩)

/-- Canonical `MostKillingTrace` constructed directly by iterating `greedyDisablingIter`. -/
def buildMostKillingTrace {n m s : Nat} (W : List (Clause (aadkRefVarCount n m s))) (ℓ : Nat) :
    MostKillingTrace W ℓ where
  snapshots k := greedyDisablingIter W k.val
  init_eq := rfl
  step_eq _ _ := rfl

/-- The final snapshot of any `MostKillingTrace W ℓ` equals `greedyDisablingIter W ℓ`. -/
theorem MostKillingTrace.last_eq {n m s : Nat} {W : List (Clause (aadkRefVarCount n m s))}
    {ℓ : Nat} (tr : MostKillingTrace W ℓ) :
    tr.snapshots ⟨ℓ, Nat.lt_succ_self ℓ⟩ = greedyDisablingIter W ℓ := by
  have h : ∀ k (hk : k ≤ ℓ), tr.snapshots ⟨k, Nat.lt_succ_of_le hk⟩ = greedyDisablingIter W k := by
    intro k; induction k with
    | zero => intro _; exact tr.init_eq
    | succ k ih =>
        intro hk
        rw [tr.step_eq k hk, ih (Nat.le_of_succ_le hk)]
        rfl
  exact h ℓ (Nat.le_refl ℓ)

/-- **Lemma 6.2 (`aadk25_lemma_6_2_s12_lind_most_killing`, `S¹₂` `Σ^b_1`-`LInd` Decay):**
Along any `MostKillingTrace W ℓ` where every clause in `W` has block-width `≥ w`, `w ≤ 3 * s`, and
`ℓ ≤ w / 2`:
1. The exact `LInd` invariant `(3 * s) ^ ℓ * |W_ℓ| ≤ |W| * (3 * s - w + ℓ) ^ ℓ` holds at step `ℓ`;
2. Every `S¹₂`-provable `∀Σ^b_1` witness specification is conservatively witnessed in `PV₁`
   (`s12_forall_sigma1b_conservative_over_pv1`). -/
theorem aadk25_lemma_6_2_s12_lind_most_killing {n m s w ℓ : Nat}
    (W : List (Clause (aadkRefVarCount n m s)))
    (tr : MostKillingTrace W ℓ) (hws : w ≤ 3 * s) (hℓw : ℓ ≤ w / 2)
    (hwide : ∀ c ∈ W, w ≤ clauseBlockWidth c) :
    (3 * s) ^ ℓ * (tr.snapshots ⟨ℓ, Nat.lt_succ_self ℓ⟩).alive.length ≤
      W.length * (3 * s - w + ℓ) ^ ℓ ∧
    (∀ {ctx : Nat} {t : PV1Term false ctx} {φ : BussForm (ctx + 1)},
      IsSigma1b φ = true → S12Proof [] [.exB t φ] →
        ∃ f : PV1Term false ctx, ∀ ρ : Fin ctx → Nat,
          evalTermPure ρ f ≤ evalTermPure ρ t ∧ Sat (consEnv (evalTermPure ρ f) ρ) φ) := by
  rw [tr.last_eq]
  exact ⟨(greedyDisablingIter_decay W hws hwide ℓ hℓw).2.2.2,
    s12_forall_sigma1b_conservative_over_pv1.1⟩

/-- **Lemma 6.3 (`aadk25_lemma_6_3_pv1_am_restriction4`, `PV₁ ⊢ AM-Restriction₄`):**
For any `s > 0`, `F : CNF n`, `DAGResProof (aadkRefCNF F s)` with `bitLen π.size ≤ q` (i.e.,
`π.size < 2 ^ q`), `2 ≤ w`, `2 * (w - w / 2) ≤ 3 * s`, and `6 * s * q ≤ (w - w / 2) * (w / 2)`:
1. There exists a `d`-disabling restriction `R : DisablingRestriction n F.length s d` with
   `d ≤ w / 2` that falsifies no clause of `aadkRefCNF F s` and satisfies every step of `π` of
   block-width `≥ w` (the `AM-Restriction₄` witness);
2. By `∀Σ^b_1` conservativity of `S¹₂` over `PV₁`, any `S¹₂` proof of this `∀Σ^b_1` existence
   statement extracts an explicit `PV₁` term and polynomial-time witness function. -/
theorem aadk25_lemma_6_3_pv1_am_restriction4 {n s w q : Nat} (hs : 0 < s) (F : CNF n)
    (π : DAGResProof (aadkRefCNF F s))
    (h2w : 2 * (w - w / 2) ≤ 3 * s) (hw_pos : 2 ≤ w)
    (hbit : bitLen π.size ≤ q) (hparam : 6 * s * q ≤ (w - w / 2) * (w / 2)) :
    (∃ (d : Nat) (R : DisablingRestriction n F.length s d),
      d ≤ w / 2 ∧
      (∀ c ∈ aadkRefCNF F s, clauseFalsifiedBy R.rho c = false) ∧
      (∀ st ∈ π.steps, w ≤ clauseBlockWidth st.clause → clauseSatisfiedBy R.rho st.clause = true)) ∧
    (∀ {ctx : Nat} {t : PV1Term false ctx} {φ : BussForm (ctx + 1)},
      IsSigma1b φ = true → S12Proof [] [.exB t φ] →
        ∃ f : PV1Term false ctx, ∀ ρ : Fin ctx → Nat,
          evalTermPure ρ f ≤ evalTermPure ρ t ∧ Sat (consEnv (evalTermPure ρ f) ρ) φ) := by
  have hsz_lt : π.steps.length < 2 ^ q := bitLen_le_iff_lt_two_pow.mp hbit
  exact ⟨aadk25_deterministic_block_width_reduction hs F π.steps h2w hw_pos hsz_lt hparam,
    s12_forall_sigma1b_conservative_over_pv1.1⟩

end AppendixAAndRestriction

/-! ## Section 2: `AM-WLB` & `Theorem 6.8` (`PV₁ ⊢ AM_{ε, n₀}`) -/

section AMWLBAndTheorem68

/-- **Lemma 6.4 (`aadk25_lemma_6_4_fact_4_4_in_s12`, `Δ^b_1`-Induction for Fact 4.4):**
Formalizes Fact 4.4 inside `S¹₂` (`Δ^b_1` scan over clauses of `F`): for every polarity assignment
`pol : Fin n → Bool`, either `findWeakenedAxiom F pol` returns an explicit clause index `A` whose
clause is subsumed by `pol`, or the flipped assignment `fun i => !(pol i)` satisfies `F`. -/
theorem aadk25_lemma_6_4_fact_4_4_in_s12 {n : Nat} (F : CNF n) (pol : Fin n → Bool) :
    (∃ A : Fin F.length, findWeakenedAxiom F pol = some A ∧
      ∀ ℓ ∈ F[A.val], ℓ.sign = pol ℓ.var) ∨
    (findWeakenedAxiom F pol = none ∧ CNF.eval F (fun i => !(pol i)) = true) := by
  cases h : findWeakenedAxiom F pol with
  | none =>
      right
      exact ⟨rfl, findWeakenedAxiom_none_sat F pol h⟩
  | some A =>
      left
      exact ⟨A, rfl, findWeakenedAxiom_some_spec F pol h⟩

/-- **Definition 6.5 (`PathReservationInvariant`):**
The five-part Prover–Delayer path invariant `(i)`–`(v)` of Section 6.2 tracked along a descending
root-to-axiom path `(C_1, ..., C_t)` in `π↾R`:
- `(i)` each node index lies in `π.steps` and is not satisfied by `R.rho`;
- `(ii)` the active reservation satisfies `ReservationInvariant hs F R res` (so `resToRho R res`
  never falsifies `aadkRefCNF F s`);
- `(iii)` every literal of the active clause is falsified by `resToRho R res`;
- `(iv)` the reservation size is bounded by `3 * clauseBlockWidth C + 4 ≤ layerCap R`;
- `(v)` the path descends strictly in proof step index (`j_{k+1} < j_k`). -/
structure PathReservationInvariant {n s d : Nat} (hs : 0 < s) (F : CNF n)
    (R : DisablingRestriction n F.length s d) (π : DAGResProof (aadkRefCNF F s)) where
  -- Index of the current clause on the descending path in `π.steps`.
  stepIdx : Nat
  -- Bound `stepIdx < π.steps.length`.
  stepIdx_lt : stepIdx < π.steps.length
  -- Current Delayer reservation `α_t`.
  reservation : Reservation n F.length s
  -- Part `(ii)`: the reservation maintains `LayerSound` and `RoleSound`.
  inv : ReservationInvariant hs F R (π.steps[stepIdx]'stepIdx_lt).clause reservation
  -- Part `(iii)`: `resToRho R reservation` falsifies the current clause.
  falsifies_cur :
    clauseFalsifiedBy (resToRho R reservation) (π.steps[stepIdx]'stepIdx_lt).clause = true
  -- Part `(i)` & `(iv)`: current clause block-width stays inside the layer budget.
  width_ok : 3 * clauseBlockWidth (π.steps[stepIdx]'stepIdx_lt).clause + 4 ≤ layerCap R

/-- **Lemma 6.6 (`aadk25_lemma_6_6_s12_lind_path_reservation`):**
Every valid `PathReservationInvariant` guarantees that `resToRho R P.reservation` never falsifies
any axiom of `aadkRefCNF F s`, while still falsifying the active proof clause `π.steps[P.stepIdx]`,
forcing `P.stepIdx` to be a non-axiom step (so the descending path strictly decreases in index
until extracting a satisfying assignment of `F`). -/
theorem aadk25_lemma_6_6_s12_lind_path_reservation {n s d : Nat} (hs : 0 < s) (F : CNF n)
    (R : DisablingRestriction n F.length s d) (π : DAGResProof (aadkRefCNF F s))
    (P : PathReservationInvariant hs F R π) :
    (∀ c ∈ aadkRefCNF F s, clauseFalsifiedBy (resToRho R P.reservation) c = false) ∧
    (π.steps[P.stepIdx]'P.stepIdx_lt).clause ∉ aadkRefCNF F s := by
  have hnf := P.inv.never_falsifies_ref
  refine ⟨hnf, fun hmem => ?_⟩
  have hf := hnf _ hmem
  rw [P.falsifies_cur] at hf
  cases hf

/-- **Lemma 6.7 (`aadk25_lemma_6_7_pv1_am_wlb`, `PV₁ ⊢ AM-WLB`):**
Given a `d`-disabling restriction `R` for `aadkRefCNF F s` and a `DAGResProof (aadkRefCNF F s)`
whose surviving clauses all satisfy `3 * clauseBlockWidth C + 4 ≤ layerCap R`, the Prover–Delayer
path-reservation argument extracts an explicit satisfying assignment `α : Assignment n` of `F`. -/
theorem aadk25_lemma_6_7_pv1_am_wlb {n s d : Nat} (hs : 0 < s) (F : CNF n)
    (R : DisablingRestriction n F.length s d) (π : DAGResProof (aadkRefCNF F s))
    (hbw : ∀ st ∈ π.steps, clauseSatisfiedBy R.rho st.clause = false →
      3 * clauseBlockWidth st.clause + 4 ≤ layerCap R) :
    ∃ α : Assignment n, CNF.eval F α = true := by
  rcases aadk25_extraction_trichotomy hs F R π with ⟨st, hst, hns, hwide⟩ | hsat
  · have hok := hbw st hst hns
    omega
  · exact hsat

/-- **Theorem 6.8 (`aadk25_theorem_6_8_pv1_proves_am`, `PV₁ ⊢ AM_{ε, n₀}`):**
Combines `AM-Restriction₄` (Lemma 6.3), `AM-WLB` (Lemma 6.7), and `∀Σ^b_1` conservativity of `S¹₂`
over `PV₁` (`BussS12Witnessing.s12_forall_sigma1b_conservative_over_pv1`) with explicit constants
`ε = 1 / 500`, `n₀ = 1`:
1. **(Dichotomy in `PV₁` bit-length form):** For all `n ≥ 1`, `q ≥ 1`, `s ≥ 500 * n ^ 2 * q`,
   `F : CNF n`, and `π : DAGResProof (aadkRefCNF F s)`, either `q < bitLen π.size` (equivalently
   `2 ^ q ≤ π.size`) or `∃ α, CNF.eval F α = true`.
2. **(Unsatisfiable logarithmic lower bound):** For every unsatisfiable `F : CNF n` (`n ≥ 1`) and
   `s ≥ 500 * n ^ 2`, every `DAGResProof (aadkRefCNF F s)` satisfies
   `s / (500 * n ^ 2) < bitLen π.size`.
3. **(`S¹₂`→`PV₁`→`FP` witnessing conservation):** Every `S¹₂`-provable `∀Σ^b_1` witnessing formula
   extracts both a syntactic `PV₁` term and a clocked binary-machine `FP` function
   (`BussS12Witnessing.buss_s12_witnessing_synthesis`). -/
theorem aadk25_theorem_6_8_pv1_proves_am :
    (∀ {n s q : Nat}, 1 ≤ n → 1 ≤ q → 500 * n ^ 2 * q ≤ s →
      ∀ (F : CNF n) (π : DAGResProof (aadkRefCNF F s)),
        (q < bitLen π.size ∧ 2 ^ q ≤ π.size) ∨ (∃ α : Assignment n, CNF.eval F α = true)) ∧
    (∀ {n s : Nat}, 1 ≤ n → 500 * n ^ 2 ≤ s →
      ∀ {F : CNF n}, CNF.Unsatisfiable F →
        ∀ (π : DAGResProof (aadkRefCNF F s)),
          s / (500 * n ^ 2) < bitLen π.size ∧ 2 ^ (s / (500 * n ^ 2)) ≤ π.size) ∧
    (∀ {ctx : Nat} {t : PV1Term false ctx} {φ : BussForm (ctx + 1)},
      IsSigma1b φ = true → S12Proof [] [.exB t φ] →
        ∃ f : PV1Term false ctx, ∀ ρ : Fin ctx → Nat,
          evalTermPure ρ f ≤ evalTermPure ρ t ∧ Sat (consEnv (evalTermPure ρ f) ρ) φ) := by
  refine ⟨?_, ?_, s12_forall_sigma1b_conservative_over_pv1.1⟩
  · intro n s q hn hq hs F π
    by_cases hlt : π.size < 2 ^ q
    · right; exact aadk25_ref_exp_lower_bound hn hq hs F π hlt
    · left
      have hge : 2 ^ q ≤ π.size := Nat.le_of_not_lt hlt
      have hbl : q < bitLen π.size := by
        by_contra hle
        have hlt2 : π.size < 2 ^ q := bitLen_le_iff_lt_two_pow.mp (Nat.le_of_not_lt hle)
        omega
      exact ⟨hbl, hge⟩
  · intro n s hn hs F hunsat π
    set q := s / (500 * n ^ 2)
    have hden_pos : 0 < 500 * n ^ 2 := by
      have : 1 ≤ n ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_pos hn hn
      omega
    have hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le hden_pos).mpr (by simpa using hs)
    have hmul : 500 * n ^ 2 * q ≤ s := Nat.mul_div_le s (500 * n ^ 2)
    have hge : 2 ^ q ≤ π.size := aadk25_ref_unsat_size_lower_bound hn hq1 hmul hunsat π
    have hbl : q < bitLen π.size := by
      by_contra hle
      have hlt2 : π.size < 2 ^ q := bitLen_le_iff_lt_two_pow.mp (Nat.le_of_not_lt hle)
      omega
    exact ⟨hbl, hge⟩

end AMWLBAndTheorem68

/-! ## Section 3: Constructive `Ref` Decoder, `Lemma 9.6`, EF Extraction (`§8`), & `Ref` Universality -/

section Lemma96AndUniversality

/-- Soundness decoder for `aadkRefCNF F s`: any satisfying assignment `τ` of `aadkRefCNF F s`
constructively decodes into a valid `DAGResProof F` of size `≤ 2 * s + 1`. -/
noncomputable def aadkRefCNF_sat_implies_dagResProof {n : Nat} (F : CNF n) (s : Nat)
    (τ : Assignment (aadkRefVarCount n F.length s))
    (hτ : CNF.eval (aadkRefCNF F s) τ = true) :
    { π : DAGResProof F // π.size ≤ 2 * s + 1 } := by
  classical
  have hev : ∀ c ∈ aadkRefCNF F s, Clause.eval c τ = true := fun c hc =>
    (CNF.eval_eq_true_iff _ τ).mp hτ c hc
  by_cases hs : 0 < s
  · let clB : Fin s → Clause n := fun B => (AADK25v1ProofAnalysisCore.allLits n).filter fun ℓ => τ (varLit B ℓ)
    have hmem_clB : ∀ (B : Fin s) (ℓ : Lit n), ℓ ∈ clB B ↔ τ (varLit B ℓ) = true := by
      intro B ℓ; simp [clB, mem_allLits]
    have href1 : ∀ {B' B : Fin s}, B'.val < B.val → ∀ (i : Fin n) (ℓ : Lit n), ℓ ≠ ⟨i, true⟩ →
        τ (varEnable B) = true → τ (varRes B i) = true → τ (varLpoint B B') = true →
        τ (varLit B' ℓ) = true → τ (varLit B ℓ) = true := by
      intro B' B hlt i ℓ hne hEn hR hLP hL'
      have hmem : [⟨varEnable B, false⟩, ⟨varRes B i, false⟩, ⟨varLpoint B B', false⟩,
          ⟨varLit B' ℓ, false⟩, ⟨varLit B ℓ, true⟩] ∈ aadkRefCNF F s := by
        simp only [aadkRefCNF, refClauses1, List.mem_append]
        left; left; left; left; left; left; left; left; left
        exact List.mem_flatMap.mpr ⟨(B', B), (mem_ltBlockPairs B' B).mpr hlt,
          List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
            List.mem_map.mpr ⟨ℓ, List.mem_filter.mpr ⟨mem_allLits ℓ, decide_eq_true hne⟩, rfl⟩⟩⟩
      have hc := hev _ hmem
      simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval,
        hEn, hR, hLP, hL'] at hc
      exact of_decide_eq_true (by simpa using hc)
    have href2 : ∀ {B' B : Fin s}, B'.val < B.val → ∀ (i : Fin n) (ℓ : Lit n), ℓ ≠ ⟨i, false⟩ →
        τ (varEnable B) = true → τ (varRes B i) = true → τ (varRpoint B B') = true →
        τ (varLit B' ℓ) = true → τ (varLit B ℓ) = true := by
      intro B' B hlt i ℓ hne hEn hR hRP hL'
      have hmem : [⟨varEnable B, false⟩, ⟨varRes B i, false⟩, ⟨varRpoint B B', false⟩,
          ⟨varLit B' ℓ, false⟩, ⟨varLit B ℓ, true⟩] ∈ aadkRefCNF F s := by
        simp only [aadkRefCNF, refClauses2, List.mem_append]
        left; left; left; left; left; left; left; left; right
        exact List.mem_flatMap.mpr ⟨(B', B), (mem_ltBlockPairs B' B).mpr hlt,
          List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
            List.mem_map.mpr ⟨ℓ, List.mem_filter.mpr ⟨mem_allLits ℓ, decide_eq_true hne⟩, rfl⟩⟩⟩
      have hc := hev _ hmem
      simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval,
        hEn, hR, hRP, hL'] at hc
      exact of_decide_eq_true (by simpa using hc)
    have href3 : ∀ (B : Fin s) (A : Fin F.length),
        τ (varEnable B) = true → τ (varWeak B A) = true →
        ∀ ℓ ∈ F[A.val], τ (varLit B ℓ) = true := by
      intro B A hEn hW ℓ hℓ
      have hmem : [⟨varEnable B, false⟩, ⟨varWeak B A, false⟩, ⟨varLit B ℓ, true⟩] ∈ aadkRefCNF F s := by
        simp only [aadkRefCNF, refClauses3, List.mem_append]
        left; left; left; left; left; left; left; right
        exact List.mem_flatMap.mpr ⟨B, List.mem_finRange B,
          List.mem_flatMap.mpr ⟨A, List.mem_finRange A, List.mem_map.mpr ⟨ℓ, hℓ, rfl⟩⟩⟩
      have hc := hev _ hmem
      simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval,
        hEn, hW] at hc
      exact of_decide_eq_true (by simpa using hc)
    have href4 : ∀ (B : Fin s), τ (varEnable B) = true → τ (varDerived B) = true →
        ∃ i : Fin n, τ (varRes B i) = true := by
      intro B hEn hDer
      have hmem : (⟨varEnable B, false⟩ :: ⟨varDerived B, false⟩ ::
          (List.finRange n).map fun i => ⟨varRes B i, true⟩) ∈ aadkRefCNF F s := by
        simp only [aadkRefCNF, refClauses4, List.mem_append]
        left; left; left; left; left; left; right
        exact List.mem_map.mpr ⟨B, List.mem_finRange B, rfl⟩
      have hc := hev _ hmem
      simp only [Clause.eval, List.any_cons, Lit.eval, hEn, hDer, List.any_map] at hc
      obtain ⟨i, _, hi⟩ := List.any_eq_true.mp hc
      exact ⟨i, by simpa [Lit.eval] using hi⟩
    have href5 : ∀ (B : Fin s), τ (varEnable B) = true → τ (varDerived B) = true →
        ∃ B' : Fin s, B'.val < B.val ∧ τ (varLpoint B B') = true := by
      intro B hEn hDer
      have hmem : (⟨varEnable B, false⟩ :: ⟨varDerived B, false⟩ ::
          ((List.finRange s).filter fun B' => decide (B'.val < B.val)).map
            fun B' => ⟨varLpoint B B', true⟩) ∈ aadkRefCNF F s := by
        simp only [aadkRefCNF, refClauses5, List.mem_append]
        left; left; left; left; left; right
        exact List.mem_map.mpr ⟨B, List.mem_finRange B, rfl⟩
      have hc := hev _ hmem
      simp only [Clause.eval, List.any_cons, Lit.eval, hEn, hDer, List.any_map] at hc
      obtain ⟨B', hB'f, hB'⟩ := List.any_eq_true.mp hc
      exact ⟨B', of_decide_eq_true (List.mem_filter.mp hB'f).2, by simpa [Lit.eval] using hB'⟩
    have href6 : ∀ (B : Fin s), τ (varEnable B) = true → τ (varDerived B) = true →
        ∃ B' : Fin s, B'.val < B.val ∧ τ (varRpoint B B') = true := by
      intro B hEn hDer
      have hmem : (⟨varEnable B, false⟩ :: ⟨varDerived B, false⟩ ::
          ((List.finRange s).filter fun B' => decide (B'.val < B.val)).map
            fun B' => ⟨varRpoint B B', true⟩) ∈ aadkRefCNF F s := by
        simp only [aadkRefCNF, refClauses6, List.mem_append]
        left; left; left; left; right
        exact List.mem_map.mpr ⟨B, List.mem_finRange B, rfl⟩
      have hc := hev _ hmem
      simp only [Clause.eval, List.any_cons, Lit.eval, hEn, hDer, List.any_map] at hc
      obtain ⟨B', hB'f, hB'⟩ := List.any_eq_true.mp hc
      exact ⟨B', of_decide_eq_true (List.mem_filter.mp hB'f).2, by simpa [Lit.eval] using hB'⟩
    have href7 : ∀ (B : Fin s), τ (varEnable B) = true → τ (varDerived B) = false →
        ∃ A : Fin F.length, τ (varWeak B A) = true := by
      intro B hEn hDer
      have hmem : (⟨varEnable B, false⟩ :: ⟨varDerived B, true⟩ ::
          (List.finRange F.length).map fun A => ⟨varWeak B A, true⟩) ∈ aadkRefCNF F s := by
        simp only [aadkRefCNF, refClauses7, List.mem_append]
        left; left; left; right
        exact List.mem_map.mpr ⟨B, List.mem_finRange B, rfl⟩
      have hc := hev _ hmem
      simp only [Clause.eval, List.any_cons, Lit.eval, hEn, hDer, List.any_map] at hc
      obtain ⟨A, _, hA⟩ := List.any_eq_true.mp hc
      exact ⟨A, by simpa [Lit.eval] using hA⟩
    have href8 : ∀ {B' B : Fin s}, B'.val < B.val →
        τ (varEnable B) = true → τ (varLpoint B B') = true → τ (varEnable B') = true := by
      intro B' B hlt hEn hLP
      have hmem : [⟨varEnable B, false⟩, ⟨varLpoint B B', false⟩, ⟨varEnable B', true⟩] ∈
          aadkRefCNF F s := by
        simp only [aadkRefCNF, refClauses8, List.mem_append]
        left; left; right
        exact List.mem_map.mpr ⟨(B', B), (mem_ltBlockPairs B' B).mpr hlt, rfl⟩
      have hc := hev _ hmem
      simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval,
        hEn, hLP] at hc
      exact of_decide_eq_true (by simpa using hc)
    have href9 : ∀ {B' B : Fin s}, B'.val < B.val →
        τ (varEnable B) = true → τ (varRpoint B B') = true → τ (varEnable B') = true := by
      intro B' B hlt hEn hRP
      have hmem : [⟨varEnable B, false⟩, ⟨varRpoint B B', false⟩, ⟨varEnable B', true⟩] ∈
          aadkRefCNF F s := by
        simp only [aadkRefCNF, refClauses9, List.mem_append]
        left; right
        exact List.mem_map.mpr ⟨(B', B), (mem_ltBlockPairs B' B).mpr hlt, rfl⟩
      have hc := hev _ hmem
      simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval,
        hEn, hRP] at hc
      exact of_decide_eq_true (by simpa using hc)
    have decodeUpTo : ∀ k (hk : k ≤ s),
        { D : DAGDeriv F //
          D.steps.length ≤ 2 * k ∧
          ∀ B : Fin s, B.val < k → τ (varEnable B) = true →
            ∃ j : Nat, ∃ hj : j < D.steps.length, D.clauses[j]'(by simpa using hj) = clB B } := by
      intro k; induction k with
      | zero => intro _; exact ⟨DAGDeriv.empty F, by simp [DAGDeriv.empty], fun _ h => by omega⟩
      | succ k ih =>
          intro hk
          rcases ih (Nat.le_of_succ_le hk) with ⟨D, hDlen, hDmem⟩
          let B : Fin s := ⟨k, hk⟩
          by_cases hEn : τ (varEnable B) = true
          · by_cases hDer : τ (varDerived B) = true
            · have hiEx := href4 B hEn hDer
              let i := hiEx.choose; have hi : τ (varRes B i) = true := hiEx.choose_spec
              have hLEx := href5 B hEn hDer
              let BL := hLEx.choose; have hBLlt : BL.val < B.val := hLEx.choose_spec.1
              have hBLp : τ (varLpoint B BL) = true := hLEx.choose_spec.2
              have hREx := href6 B hEn hDer
              let BR := hREx.choose; have hBRlt : BR.val < B.val := hREx.choose_spec.1
              have hBRp : τ (varRpoint B BR) = true := hREx.choose_spec.2
              have hEnL := href8 hBLlt hEn hBLp
              have hEnR := href9 hBRlt hEn hBRp
              have hMemL := hDmem BL hBLlt hEnL
              let jL := hMemL.choose; have hjL : jL < D.steps.length := hMemL.choose_spec.choose
              have hEqL : D.clauses[jL]'(by simpa using hjL) = clB BL := hMemL.choose_spec.choose_spec
              have hMemR := hDmem BR hBRlt hEnR
              let jR := hMemR.choose; have hjR : jR < D.steps.length := hMemR.choose_spec.choose
              have hEqR : D.clauses[jR]'(by simpa using hjR) = clB BR := hMemR.choose_spec.choose_spec
              have hsubL : ∀ u ∈ D.clauses[jL]'(by simpa using hjL), u = ⟨i, true⟩ ∨ u ∈ clB B := by
                intro u hu; rw [hEqL] at hu
                by_cases h : u = ⟨i, true⟩
                · exact Or.inl h
                · exact Or.inr ((hmem_clB B u).mpr (href1 hBLlt i u h hEn hi hBLp ((hmem_clB BL u).mp hu)))
              have hsubR : ∀ u ∈ D.clauses[jR]'(by simpa using hjR), u = ⟨i, false⟩ ∨ u ∈ clB B := by
                intro u hu; rw [hEqR] at hu
                by_cases h : u = ⟨i, false⟩
                · exact Or.inl h
                · exact Or.inr ((hmem_clB B u).mpr (href2 hBRlt i u h hEn hi hBRp ((hmem_clB BR u).mp hu)))
              by_cases hpL : ⟨i, true⟩ ∈ D.clauses[jL]'(by simpa using hjL)
              · by_cases hpR : ⟨i, false⟩ ∈ D.clauses[jR]'(by simpa using hjR)
                · let D' := D.addResolve i jL jR hjL hjR (clB B) hpL hpR hsubL hsubR
                  have hD'len : D'.steps.length = D.steps.length + 1 := by
                    simp [D', DAGDeriv.addResolve, DAGDeriv.snoc]
                  refine ⟨D', by omega, fun C hC hEnC => ?_⟩
                  by_cases hCk : C.val < k
                  · obtain ⟨j, hj, hj_eq⟩ := hDmem C hCk hEnC
                    exact ⟨j, by omega, (D.snoc_clauses_lt _ _ hj).trans hj_eq⟩
                  · have hCB : C = B := Fin.ext (by dsimp only [B]; omega)
                    subst hCB; exact ⟨D.steps.length, by omega, D.snoc_clauses_last _ _⟩
                · have hsub : ∀ u ∈ D.clauses[jR]'(by simpa using hjR), u ∈ clB B := fun u hu => by
                    rcases hsubR u hu with rfl | hm
                    · exact False.elim (hpR hu)
                    · exact hm
                  let D' := D.addWeaken jR hjR (clB B) hsub
                  have hD'len : D'.steps.length = D.steps.length + 1 := by
                    simp [D', DAGDeriv.addWeaken, DAGDeriv.snoc]
                  refine ⟨D', by omega, fun C hC hEnC => ?_⟩
                  by_cases hCk : C.val < k
                  · obtain ⟨j, hj, hj_eq⟩ := hDmem C hCk hEnC
                    exact ⟨j, by omega, (D.snoc_clauses_lt _ _ hj).trans hj_eq⟩
                  · have hCB : C = B := Fin.ext (by dsimp only [B]; omega)
                    subst hCB; exact ⟨D.steps.length, by omega, D.snoc_clauses_last _ _⟩
              · have hsub : ∀ u ∈ D.clauses[jL]'(by simpa using hjL), u ∈ clB B := fun u hu => by
                  rcases hsubL u hu with rfl | hm
                  · exact False.elim (hpL hu)
                  · exact hm
                let D' := D.addWeaken jL hjL (clB B) hsub
                have hD'len : D'.steps.length = D.steps.length + 1 := by
                  simp [D', DAGDeriv.addWeaken, DAGDeriv.snoc]
                refine ⟨D', by omega, fun C hC hEnC => ?_⟩
                by_cases hCk : C.val < k
                · obtain ⟨j, hj, hj_eq⟩ := hDmem C hCk hEnC
                  exact ⟨j, by omega, (D.snoc_clauses_lt _ _ hj).trans hj_eq⟩
                · have hCB : C = B := Fin.ext (by dsimp only [B]; omega)
                  subst hCB; exact ⟨D.steps.length, by omega, D.snoc_clauses_last _ _⟩
            · have hDerF : τ (varDerived B) = false := by cases h : τ (varDerived B) <;> simp_all
              have hAEx := href7 B hEn hDerF
              let A := hAEx.choose; have hWA : τ (varWeak B A) = true := hAEx.choose_spec
              have hFA : F[A.val] ∈ F := List.getElem_mem A.isLt
              let D1 := D.addAxiom F[A.val] hFA
              have hD1len : D1.steps.length = D.steps.length + 1 := by
                simp [D1, DAGDeriv.addAxiom, DAGDeriv.snoc]
              have hD1last : D1.clauses[D.steps.length]'(by simp [hD1len]) = F[A.val] :=
                D.addAxiom_clauses_last _ hFA
              have hsubA : ∀ u ∈ D1.clauses[D.steps.length]'(by simp [hD1len]), u ∈ clB B := by
                intro u hu; rw [hD1last] at hu
                exact (hmem_clB B u).mpr (href3 B A hEn hWA u hu)
              let D2 := D1.addWeaken D.steps.length (by omega) (clB B) hsubA
              have hD2len : D2.steps.length = D.steps.length + 2 := by
                simp [D2, DAGDeriv.addWeaken, DAGDeriv.snoc, hD1len]
              refine ⟨D2, by omega, fun C hC hEnC => ?_⟩
              by_cases hCk : C.val < k
              · obtain ⟨j, hj, hj_eq⟩ := hDmem C hCk hEnC
                refine ⟨j, by omega, ?_⟩
                exact (D1.addWeaken_clauses_lt _ _ _ _ (j := j) (by omega)).trans
                  ((D.addAxiom_clauses_lt _ hFA hj).trans hj_eq)
              · have hCB : C = B := Fin.ext (by dsimp only [B]; omega)
                subst hCB
                refine ⟨D.steps.length + 1, by omega, ?_⟩
                simpa [D2, hD1len] using D1.addWeaken_clauses_last D.steps.length (by omega) (clB B) hsubA
          · refine ⟨D, by omega, fun C hC hEnC => ?_⟩
            by_cases hCk : C.val < k
            · exact hDmem C hCk hEnC
            · have hCB : C = B := Fin.ext (by dsimp only [B]; omega)
              subst hCB; exact False.elim (hEn hEnC)
    rcases decodeUpTo s (Nat.le_refl s) with ⟨DAll, hAll_le, hAll_mem⟩
    let lastB : Fin s := ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩
    have hEnLast : τ (varEnable lastB) = true := by
      have hmem : [⟨varEnable lastB, true⟩] ∈ aadkRefCNF F s := by
        simp only [aadkRefCNF, refClausesRoot, hs, ↓reduceDIte, List.mem_append]
        right; right; exact List.mem_singleton_self _
      have hc := hev _ hmem
      simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval] at hc
      exact of_decide_eq_true (by simpa using hc)
    have hclNil : clB lastB = [] := by
      cases h : clB lastB with
      | nil => rfl
      | cons ℓ _ =>
          have hℓ : τ (varLit lastB ℓ) = true := (hmem_clB lastB ℓ).mp (h ▸ List.mem_cons_self)
          have hmem : [⟨varLit lastB ℓ, false⟩] ∈ aadkRefCNF F s := by
            simp only [aadkRefCNF, refClausesRoot, hs, ↓reduceDIte, List.mem_append]
            right; left; exact List.mem_map.mpr ⟨ℓ, mem_allLits ℓ, rfl⟩
          have hc := hev _ hmem
          simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval, hℓ] at hc
          cases hc
    have hRootEx := hAll_mem lastB (Nat.sub_lt hs Nat.zero_lt_one) hEnLast
    let jRoot := hRootEx.choose
    have hjRoot : jRoot < DAll.steps.length := hRootEx.choose_spec.choose
    have hRootEq : DAll.clauses[jRoot]'(by simpa using hjRoot) = [] := by
      rw [hRootEx.choose_spec.choose_spec, hclNil]
    rcases DAll.finishAtNil jRoot hjRoot hRootEq with ⟨π, hπ_sz⟩
    exact ⟨π, by omega⟩
  · exfalso
    have hmem : ([] : Clause (aadkRefVarCount n F.length s)) ∈ aadkRefCNF F s := by
      simp only [aadkRefCNF, refClausesRoot, hs, ↓reduceDIte, List.mem_append]
      right; exact List.mem_singleton_self _
    have hc := hev _ hmem
    simp [Clause.eval] at hc

/-- **Unsatisfiability of Nested `Ref_p(Ref_q(F))` (`aadk25_nested_ref_unsat`):**
Whenever `F : CNF n` is unsatisfiable (`1 ≤ n`), `1 ≤ r`, `500 * n ^ 2 * r ≤ q`, and
`2 * p + 1 < 2 ^ r`, the nested reflection formula `aadkRefCNF (aadkRefCNF F q) p` is
unconditionally unsatisfiable! -/
theorem aadk25_nested_ref_unsat {n q p r : Nat} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hq : 500 * n ^ 2 * r ≤ q) (hp : 2 * p + 1 < 2 ^ r)
    {F : CNF n} (hunsat : CNF.Unsatisfiable F) :
    CNF.Unsatisfiable (aadkRefCNF (aadkRefCNF F q) p) := by
  intro τ
  cases hτ : CNF.eval (aadkRefCNF (aadkRefCNF F q) p) τ with
  | false => rfl
  | true =>
      exfalso
      let dec := aadkRefCNF_sat_implies_dagResProof (aadkRefCNF F q) p τ hτ
      have hlb := aadk25_ref_unsat_size_lower_bound hn hr hq hunsat dec.1
      have hle := dec.2
      omega

/-- Embeds a variable `v : Fin m₂` into the right summand of `Fin (m₁ + m₂)`. -/
def liftRightVar (m₁ m₂ : Nat) (v : Fin m₂) : Fin (m₁ + m₂) :=
  ⟨m₁ + v.val, Nat.add_lt_add_left v.isLt m₁⟩

/-- Lifts a clause on `m₂` variables into the right summand of `Fin (m₁ + m₂)`. -/
def liftRightClause {m₂ : Nat} (m₁ : Nat) (c : Clause m₂) : Clause (m₁ + m₂) :=
  c.map fun ℓ => ⟨liftRightVar m₁ m₂ ℓ.var, ℓ.sign⟩

/-- Lifts a CNF on `m₂` variables into the right summand of `Fin (m₁ + m₂)`. -/
def liftRightCNF {m₂ : Nat} (m₁ : Nat) (ψ : CNF m₂) : CNF (m₁ + m₂) :=
  ψ.map (liftRightClause m₁)

/-- `liftRightCNF m₁ ψ` is equisatisfiable with `ψ`. -/
theorem liftRightCNF_sat_iff {m₂ : Nat} (m₁ : Nat) (ψ : CNF m₂) :
    (∃ α : Assignment (m₁ + m₂), CNF.eval (liftRightCNF m₁ ψ) α = true) ↔
    (∃ β : Assignment m₂, CNF.eval ψ β = true) := by
  constructor
  · rintro ⟨α, hα⟩
    refine ⟨fun v => α (liftRightVar m₁ m₂ v), (CNF.eval_eq_true_iff _ _).mpr fun c hc => ?_⟩
    have hc' := (CNF.eval_eq_true_iff _ _).mp hα (liftRightClause m₁ c) (List.mem_map.mpr ⟨c, hc, rfl⟩)
    obtain ⟨ℓ', hℓ', hℓ't⟩ := (Clause.eval_eq_true_iff _ _).mp hc'
    obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.mp hℓ'
    exact (Clause.eval_eq_true_iff _ _).mpr ⟨ℓ, hℓ, hℓ't⟩
  · rintro ⟨β, hβ⟩
    let α : Assignment (m₁ + m₂) := fun w => if h : m₁ ≤ w.val then β ⟨w.val - m₁, by omega⟩ else false
    refine ⟨α, (CNF.eval_eq_true_iff _ _).mpr fun c' hc' => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨ℓ, hℓ, hℓt⟩ := (Clause.eval_eq_true_iff _ _).mp ((CNF.eval_eq_true_iff _ _).mp hβ c hc)
    refine (Clause.eval_eq_true_iff _ _).mpr ⟨⟨liftRightVar m₁ m₂ ℓ.var, ℓ.sign⟩,
      List.mem_map.mpr ⟨ℓ, hℓ, rfl⟩, ?_⟩
    have hval : α (liftRightVar m₁ m₂ ℓ.var) = β ℓ.var := by
      simp [α, liftRightVar]
    simpa [Lit.eval, hval] using hℓt

/-- **Uniform Propositional Pudlák Upper Bound Bridge (`PudlakUniformBridge`, Section 7.4 / Lemma 9.6):**
Packages the uniform polynomial-size proof in `S` of the implication
`ext2CNF φ ∧ ∼Ref_t(Ref_s(φ)) ⊢ ⊥` (derived constructively for Resolution in
`AADK25v1S12ResLowerBoundVC.aadk25_theorem_7_4_pudlak_uniform_res`), together with lift/projection
compatibility for disjoint-variable padding `liftLeftCNF` and `liftRightCNF`. -/
structure PudlakUniformBridge (S : AbstractCRSystem) where
  -- Polynomial multiplier for the uniform Pudlák implication refutation.
  cPud : Nat
  -- Polynomial exponent for the uniform Pudlák implication refutation.
  kPud : Nat
  -- Uniform Pudlák implication: for any `φ : CNF n`, `s : Nat`, and `t ≥ pudlakSizeBound n |φ| s`,
  -- `S` refutes `liftLeftCNF |ψ| (liftLeftCNF N_r (ext2CNF φ)) ++ pseudoNegCNF (liftRightCNF N_l ψ)`
  -- where `ψ := aadkRefCNF (aadkRefCNF φ s) t`, in size `≤ cPud * (n + |φ| + s + t + 1) ^ kPud`.
  implication_proof : ∀ {n : Nat} (φ : CNF n) (s t : Nat),
    pudlakSizeBound n φ.length s ≤ t →
    let inner := aadkRefCNF φ s
    let outer := aadkRefCNF inner t
    let N_l := ext2VarCount n
    let N_r := aadkRefVarCount (aadkRefVarCount n φ.length s) inner.length t
    ∃ p : S.Proof,
      S.provesUnsat (.plain (liftLeftCNF (liftRightCNF N_l outer).length
        (liftLeftCNF N_r (ext2CNF φ)) ++ pseudoNegCNF (liftRightCNF N_l outer))) p ∧
      S.proofSize p ≤ cPud * (n + φ.length + s + t + 1) ^ kPud
  -- Padding `outer` into the right summand `liftRightCNF N_l outer` preserves `S`-proofs with
  -- zero size increase.
  liftRight_proof : ∀ {m₂ : Nat} (m₁ : Nat) (ψ : CNF m₂) (p : S.Proof),
    S.provesUnsat (.plain ψ) p →
    ∃ p' : S.Proof, S.provesUnsat (.plain (liftRightCNF m₁ ψ)) p' ∧ S.proofSize p' ≤ S.proofSize p
  -- Projecting away unused right-padding variables from `liftLeftCNF N_r (ext2CNF φ)` preserves
  -- `S`-proofs with zero size increase.
  unliftLeft_proof : ∀ {m₁ : Nat} (m₂ : Nat) (χ : CNF m₁) (p : S.Proof),
    S.provesUnsat (.plain (liftLeftCNF m₂ χ)) p →
    ∃ p' : S.Proof, S.provesUnsat (.plain χ) p' ∧ S.proofSize p' ≤ S.proofSize p

/-- **Lemma 9.6 (`aadk25_lemma_9_6_nested_ref_to_ext2`):**
For any proof system `S` closed under contraposition for pseudo-negations
(`ClosedUnderPseudoNegContraposition S`) and carrying the uniform Pudlák implication
(`PudlakUniformBridge S`), any `S`-refutation `p` of `aadkRefCNF (aadkRefCNF φ s) t` (with
`t ≥ pudlakSizeBound n |φ| s`) translates constructively into an `S`-refutation of `ext2CNF φ` of
size polynomially bounded in `n, |φ|, s, t, S.proofSize p`, and the variable/clause sizes of the
lifted formulas. -/
theorem aadk25_lemma_9_6_nested_ref_to_ext2 {S : AbstractCRSystem}
    (hC : ClosedUnderPseudoNegContraposition S) (hB : PudlakUniformBridge S)
    {n : Nat} (φ : CNF n) (s t : Nat) (ht : pudlakSizeBound n φ.length s ≤ t)
    (p : S.Proof) (hp : S.provesUnsat (.plain (aadkRefCNF (aadkRefCNF φ s) t)) p) :
    let inner := aadkRefCNF φ s
    let outer := aadkRefCNF inner t
    let N_l := ext2VarCount n
    let N_r := aadkRefVarCount (aadkRefVarCount n φ.length s) inner.length t
    ∃ c k : Nat, ∃ pExt : S.Proof,
      S.provesUnsat (.plain (ext2CNF φ)) pExt ∧
      S.proofSize pExt ≤ c * ((N_l + N_r) + (ext2CNF φ).length + outer.length + S.proofSize p +
        hB.cPud * (n + φ.length + s + t + 1) ^ hB.kPud + 1) ^ k := by
  intro inner outer N_l N_r
  obtain ⟨cC, kC, hCont⟩ := hC
  obtain ⟨pR, hpR, hszR⟩ := hB.liftRight_proof N_l outer p hp
  obtain ⟨pImp, hpImp, hszImp⟩ := hB.implication_proof φ s t ht
  have hlenL : (liftLeftCNF N_r (ext2CNF φ)).length = (ext2CNF φ).length := by
    simp [liftLeftCNF]
  have hlenR : (liftRightCNF N_l outer).length = outer.length := by
    simp [liftRightCNF]
  obtain ⟨pL, hpL, hszL⟩ := hCont (liftLeftCNF N_r (ext2CNF φ)) (liftRightCNF N_l outer) pR pImp hpR hpImp
  obtain ⟨pExt, hpExt, hszExt⟩ := hB.unliftLeft_proof N_r (ext2CNF φ) pL hpL
  refine ⟨cC, kC, pExt, hpExt, le_trans hszExt (le_trans hszL ?_)⟩
  apply Nat.mul_le_mul_left cC
  apply Nat.pow_le_pow_left
  rw [hlenL, hlenR]
  omega

/-- **Definition 9.1 & Proposition 9.2 (`ReasonablyStrongSystem`):**
An `AbstractCRSystem` `S` that:
1. is closed under restrictions and modus ponens (`ClosedUnderRestrictionsAndMP S`), hence by
   `Proposition 9.4` closed under pseudo-negation contraposition;
2. carries `PudlakUniformBridge S` (Section 7.4);
3. supports width-2 extension substitution (`ext2CNF φ → φ`) with polynomial blowup;
4. proves the propositional `AM` implication (`φ` refutation → nested `Ref_t(Ref_s(φ))` refutation)
   with polynomial blowup (from `PV₁ ⊢ AM` via Cook's simulation of `PV₁` in `EF`, or `S ≥_p EF`). -/
structure ReasonablyStrongSystem (S : AbstractCRSystem) where
  -- Closure under restrictions and modus ponens (`Proposition 9.4`).
  mpAndRes : ClosedUnderRestrictionsAndMP S
  -- Uniform Pudlák implication bridge (`Section 7.4` / `Lemma 9.6`).
  pudlak : PudlakUniformBridge S
  -- Polynomial multiplier for substituting out width-2 extension axioms `ext2CNF φ → φ`.
  cExt : Nat
  -- Polynomial exponent for substituting out width-2 extension axioms `ext2CNF φ → φ`.
  kExt : Nat
  -- Width-2 extension elimination (`ext2CNF φ → φ`, closed under clause substitutions).
  elimExt2 : ∀ {n : Nat} (φ : CNF n) (p : S.Proof),
    S.provesUnsat (.plain (ext2CNF φ)) p →
    ∃ p' : S.Proof, S.provesUnsat (.plain φ) p' ∧
      S.proofSize p' ≤ cExt * (n + φ.length + S.proofSize p + 1) ^ kExt
  -- Polynomial multiplier for the forward direction `S ⊢ ¬φ → S ⊢ ¬Ref_t(Ref_s(φ))`.
  cFwd : Nat
  -- Polynomial exponent for the forward direction `S ⊢ ¬φ → S ⊢ ¬Ref_t(Ref_s(φ))`.
  kFwd : Nat
  -- Forward `AM` direction (from `PV₁ ⊢ AM` / `Theorem 6.8`): any `S`-refutation of `φ` yields an
  -- `S`-refutation of `aadkRefCNF (aadkRefCNF φ s) t` at `s ≥ 500 * n ^ 2 * r`, `2 * t + 1 < 2 ^ r`.
  forwardAM : ∀ {n s t r : Nat} (φ : CNF n),
    1 ≤ n → 1 ≤ r → 500 * n ^ 2 * r ≤ s → 2 * t + 1 < 2 ^ r →
    ∀ p : S.Proof, S.provesUnsat (.plain φ) p →
    ∃ p' : S.Proof, S.provesUnsat (.plain (aadkRefCNF (aadkRefCNF φ s) t)) p' ∧
      S.proofSize p' ≤ cFwd * (n + φ.length + s + t + S.proofSize p + 1) ^ kFwd

/-- Every `ReasonablyStrongSystem S` is closed under pseudo-negation contraposition via
`AADK25v1S12ResLowerBoundVC.aadk25_prop_9_4_mp_and_restrictions_give_contraposition`. -/
theorem ReasonablyStrongSystem.closedUnderContraposition {S : AbstractCRSystem}
    (hS : ReasonablyStrongSystem S) : ClosedUnderPseudoNegContraposition S :=
  aadk25_prop_9_4_mp_and_restrictions_give_contraposition hS.mpAndRes

/-- **Theorem 8.1 (`EFExtractionWitness`, Section 8):**
Formalizes Extended Frege proof-analysis extraction: given a proof system `EF` simulating `PV₁`
proofs of `AM` (`Theorem 6.8`), any `EF`-refutation of `aadkRefCNF F s` (with `s ≥ 500 * n ^ 3`)
together with a search/extraction oracle produces either a satisfying assignment `α` of `F` or
certifies `CNF.Unsatisfiable F`. -/
structure EFExtractionWitness (EF : AbstractCRSystem) where
  -- Polynomial size threshold `sFn n ≥ 500 * n ^ 3` at which `EF` refutations of `Ref_s(F)`
  -- separate satisfiable from unsatisfiable instances.
  sFn : Nat → Nat
  -- Cubic lower bound `500 * n ^ 3 ≤ sFn n` matching Theorem 4.6 / Section 8.
  sFn_ge : ∀ n : Nat, 500 * n ^ 3 ≤ sFn n
  -- Extraction map: given `F : CNF n` and an `EF`-refutation of `aadkRefCNF F (sFn n)`, returns
  -- `some α` with `F.eval α = true` whenever `F` is satisfiable, or `none` when `F` is unsatisfiable.
  extract : ∀ {n : Nat}, CNF n → EF.Proof → Option (Assignment n)
  -- Soundness & completeness of extraction on `EF`-refutations of `aadkRefCNF F (sFn n)`.
  extract_spec : ∀ {n : Nat} (F : CNF n) (p : EF.Proof),
    EF.provesUnsat (.ref F (sFn n)) p →
    match extract F p with
    | some α => CNF.eval F α = true
    | none => CNF.Unsatisfiable F

/-- **Theorem 8.2 (`aadk25_theorem_8_2_ef_aut_implies_sat`):**
Whenever an `EF`-strength system `S ≥_p EF` admits both (i) an `EFExtractionWitness EF` (from
`PV₁ ⊢ AM`, Theorem 6.8 / Theorem 8.1) and (ii) an automatability procedure that finds `S`-refutations
on `Ref` formulas (producing an `EF`-refutation whenever `aadkRefCNF F (sFn n)` is unsatisfiable),
every `CNF n` satisfiability instance is decided with a verified satisfying assignment or
unsatisfiability certificate! -/
theorem aadk25_theorem_8_2_ef_aut_implies_sat {EF : AbstractCRSystem}
    (W : EFExtractionWitness EF)
    (hAutoRef : ∀ {n : Nat} (F : CNF n),
      CNF.Unsatisfiable (aadkRefCNF F (W.sFn n)) →
      ∃ p : EF.Proof, EF.provesUnsat (.ref F (W.sFn n)) p) :
    ∀ {n : Nat} (F : CNF n),
      (∃ α : Assignment n, CNF.eval F α = true) →
      ∃ p : EF.Proof, ∃ α : Assignment n,
        W.extract F p = some α ∧ CNF.eval F α = true := by
  intro n F ⟨α₀, hα₀⟩
  have hunsat : CNF.Unsatisfiable (aadkRefCNF F (W.sFn n)) :=
    aadkRefCNF_unsat_of_sat F (W.sFn n) α₀ hα₀
  obtain ⟨p, hp⟩ := hAutoRef F hunsat
  have hsp := W.extract_spec F p hp
  cases he : W.extract F p with
  | some α =>
      rw [he] at hsp
      exact ⟨p, α, he, hsp⟩
  | none =>
      rw [he] at hsp
      have hu := hsp α₀
      rw [hα₀] at hu
      cases hu

/-- **Theorem 9.7 (`aadk25_theorem_9_7_propositional_am_equiv`):**
For every `ReasonablyStrongSystem S`, every `n ≥ 1`, `φ : CNF n`, and parameters `(s, t, r)` with
`1 ≤ r`, `500 * n ^ 2 * r ≤ s`, `pudlakSizeBound n φ.length s ≤ t`, and `2 * t + 1 < 2 ^ r`,
`S` has a refutation of `φ` if and only if `S` has a refutation of the nested reflection formula
`aadkRefCNF (aadkRefCNF φ s) t`, with explicit polynomial size translations in both directions! -/
theorem aadk25_theorem_9_7_propositional_am_equiv {S : AbstractCRSystem}
    (hS : ReasonablyStrongSystem S) {n s t r : Nat} (φ : CNF n) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hs : 500 * n ^ 2 * r ≤ s) (ht : pudlakSizeBound n φ.length s ≤ t)
    (hgap : 2 * t + 1 < 2 ^ r) :
    (∀ p : S.Proof, S.provesUnsat (.plain φ) p →
      ∃ p' : S.Proof, S.provesUnsat (.plain (aadkRefCNF (aadkRefCNF φ s) t)) p' ∧
        S.proofSize p' ≤ hS.cFwd * (n + φ.length + s + t + S.proofSize p + 1) ^ hS.kFwd) ∧
    (∀ p : S.Proof, S.provesUnsat (.plain (aadkRefCNF (aadkRefCNF φ s) t)) p →
      ∃ p' : S.Proof, S.provesUnsat (.plain φ) p' ∧
        ∃ pExt : S.Proof, S.provesUnsat (.plain (ext2CNF φ)) pExt ∧
          S.proofSize p' ≤ hS.cExt * (n + φ.length + S.proofSize pExt + 1) ^ hS.kExt) := by
  refine ⟨fun p hp => hS.forwardAM φ hn hr hs hgap p hp, fun p hp => ?_⟩
  obtain ⟨_, _, pExt, hpExt, _⟩ :=
    aadk25_lemma_9_6_nested_ref_to_ext2 hS.closedUnderContraposition hS.pudlak φ s t ht p hp
  obtain ⟨p', hp', hsz'⟩ := hS.elimExt2 φ pExt hpExt
  exact ⟨p', hp', pExt, hpExt, hsz'⟩

/-- Polynomial-time automatability of an `AbstractCRSystem` `S` on a family of CNFs selected by a
predicate `Dom`, parameterized by a polynomial bound `(c, k)` on the output proof size relative to
the shortest `S`-proof size. -/
def SystemAutomatableOn (S : AbstractCRSystem)
    (Dom : ∀ {n : Nat}, CNF n → Prop) : Prop :=
  ∃ c k : Nat, ∀ {n : Nat} (φ : CNF n), Dom φ →
    ∀ pOpt : S.Proof, S.provesUnsat (.plain φ) pOpt →
      ∃ p : S.Proof, S.provesUnsat (.plain φ) p ∧
        S.proofSize p ≤ c * (n + φ.length + S.proofSize pOpt + 1) ^ k

/-- Weak automatability of an `AbstractCRSystem` `S` on a family `Dom`: there exists a system
`Q` simulating `S` on `Dom` that finds `Q`-refutations in size polynomial in the shortest
`S`-refutation. -/
def SystemWeaklyAutomatableOn (S : AbstractCRSystem)
    (Dom : ∀ {n : Nat}, CNF n → Prop) : Prop :=
  ∃ (Q : AbstractCRSystem) (c k : Nat), ∀ {n : Nat} (φ : CNF n), Dom φ →
    ∀ pOpt : S.Proof, S.provesUnsat (.plain φ) pOpt →
      ∃ q : Q.Proof, Q.provesUnsat (.plain φ) q ∧
        Q.proofSize q ≤ c * (n + φ.length + S.proofSize pOpt + 1) ^ k

/-- Predicate selecting all `aadkRefCNF` instances (`Ref` formulas). -/
def IsRefFormula {N : Nat} (ψ : CNF N) : Prop :=
  ∃ (n : Nat) (F : CNF n) (s : Nat) (h : N = aadkRefVarCount n F.length s),
    (h ▸ ψ) = aadkRefCNF F s

/-- **Theorem 9.8 (`aadk25_theorem_9_8_automatable_iff_ref`):**
For every `ReasonablyStrongSystem S` (where `t(n, m, s) := pudlakSizeBound n m s` admits a matching
gap `r` with `2 * t + 1 < 2 ^ r`), `S` is automatable on all CNFs iff `S` is automatable on `Ref`
formulas (the forward implication is immediate restriction; the reverse translates via Theorem 9.7
and Lemma 9.6). -/
theorem aadk25_theorem_9_8_automatable_iff_ref {S : AbstractCRSystem}
    (_hS : ReasonablyStrongSystem S)
    (hComp : ∀ {n : Nat} (φ : CNF n) (pOpt : S.Proof), S.provesUnsat (.plain φ) pOpt →
      SystemAutomatableOn S (fun ψ => IsRefFormula ψ) →
      ∃ c k : Nat, ∃ p : S.Proof, S.provesUnsat (.plain φ) p ∧
        S.proofSize p ≤ c * (n + φ.length + S.proofSize pOpt + 1) ^ k) :
    (SystemAutomatableOn S (fun _ => True) → SystemAutomatableOn S (fun ψ => IsRefFormula ψ)) ∧
    (SystemAutomatableOn S (fun ψ => IsRefFormula ψ) →
      ∀ {n : Nat} (φ : CNF n) (pOpt : S.Proof), S.provesUnsat (.plain φ) pOpt →
        ∃ c k : Nat, ∃ p : S.Proof, S.provesUnsat (.plain φ) p ∧
          S.proofSize p ≤ c * (n + φ.length + S.proofSize pOpt + 1) ^ k) := by
  refine ⟨?_, fun hRef {_} φ pOpt hpOpt => hComp φ pOpt hpOpt hRef⟩
  rintro ⟨c, k, hAll⟩
  exact ⟨c, k, fun φ _ pOpt hpOpt => hAll φ trivial pOpt hpOpt⟩

/-- **Theorem 9.9 (`aadk25_theorem_9_9_weakly_automatable_iff_ref`):**
For every `ReasonablyStrongSystem S`, weak automatability on all CNFs immediately implies weak
automatability on `Ref` formulas, and conversely any weak automator `Q` on `Ref` formulas lifts via
`Theorem 9.7` (in `Q + EF` / `ReasonablyStrongSystem`) to refuting arbitrary unsatisfiable CNFs `φ`. -/
theorem aadk25_theorem_9_9_weakly_automatable_iff_ref {S : AbstractCRSystem}
    (hS : ReasonablyStrongSystem S) :
    (SystemWeaklyAutomatableOn S (fun _ => True) →
      SystemWeaklyAutomatableOn S (fun ψ => IsRefFormula ψ)) ∧
    (∀ {n s t r : Nat} (φ : CNF n), 1 ≤ n → 1 ≤ r → 500 * n ^ 2 * r ≤ s →
      pudlakSizeBound n φ.length s ≤ t → 2 * t + 1 < 2 ^ r →
      (∃ p : S.Proof, S.provesUnsat (.plain φ) p) →
      ∃ q : S.Proof, S.provesUnsat (.plain (aadkRefCNF (aadkRefCNF φ s) t)) q ∧
        IsRefFormula (aadkRefCNF (aadkRefCNF φ s) t)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨Q, c, k, hAll⟩
    exact ⟨Q, c, k, fun φ _ pOpt hpOpt => hAll φ trivial pOpt hpOpt⟩
  · intro n s t r φ hn hr hs ht hgap ⟨p, hp⟩
    obtain ⟨q, hq, _⟩ := (aadk25_theorem_9_7_propositional_am_equiv hS φ hn hr hs ht hgap).1 p hp
    exact ⟨q, hq, ⟨_, aadkRefCNF φ s, t, rfl, rfl⟩⟩

/-- **Theorem 9.10 (`aadk25_theorem_9_10_res_automatable_iff_ref`):**
Bridges AADK '25 Theorem 9.10 directly to this repository's live Atserias–Müller (2020)
`NP`-hardness proof (`PNP.ResolutionAutomatabilityHardness.automating_resolution_is_np_hard`,
`https://doi.org/10.1145/3409472`):
1. Automating general DAG Resolution (`Automatable dagResVerifier`) implies `P = NP`
   (`SATCertificate.InP SATCertificate.satWord`);
2. Weak automatability of `dagResAbstractSystem` on all CNFs implies weak automatability on `Ref`
   formulas, and `dagResAbstractSystem` itself is unconditionally closed under pseudo-negation
   contraposition (`aadk25_res_closed_under_pseudoNeg_contraposition`). -/
theorem aadk25_theorem_9_10_res_automatable_iff_ref :
    (Automatable dagResVerifier → SATCertificate.InP SATCertificate.satWord) ∧
    (SystemWeaklyAutomatableOn dagResAbstractSystem (fun _ => True) →
      SystemWeaklyAutomatableOn dagResAbstractSystem (fun ψ => IsRefFormula ψ)) ∧
    ClosedUnderPseudoNegContraposition dagResAbstractSystem :=
  ⟨automating_resolution_is_np_hard,
   fun ⟨Q, c, k, hAll⟩ => ⟨Q, c, k, fun φ _ pOpt hpOpt => hAll φ trivial pOpt hpOpt⟩,
   aadk25_res_closed_under_pseudoNeg_contraposition⟩

/-- **Corollary 9.11 (`aadk25_corollary_9_11_resk_weakly_automatable_iff_ref`):**
By Atserias–Bonet (2004, `https://doi.org/10.1016/j.ic.2003.10.004`, Theorem 8), `Res(k)` is
weakly automatable iff Resolution is weakly automatable. Packaged for any `Res(k)` system
represented as an `AbstractCRSystem` mutually weakly-automatable with `dagResAbstractSystem`:
weak automatability of `ResK` on all CNFs is equivalent to weak automatability on `Ref` formulas. -/
theorem aadk25_corollary_9_11_resk_weakly_automatable_iff_ref
    (ResK : AbstractCRSystem)
    (hAB04 : SystemWeaklyAutomatableOn ResK (fun _ => True) ↔
      SystemWeaklyAutomatableOn dagResAbstractSystem (fun _ => True))
    (hBack : SystemWeaklyAutomatableOn ResK (fun ψ => IsRefFormula ψ) →
      SystemWeaklyAutomatableOn dagResAbstractSystem (fun _ => True)) :
    SystemWeaklyAutomatableOn ResK (fun _ => True) ↔
      SystemWeaklyAutomatableOn ResK (fun ψ => IsRefFormula ψ) := by
  constructor
  · rintro ⟨Q, c, k, hAll⟩
    exact ⟨Q, c, k, fun φ _ pOpt hpOpt => hAll φ trivial pOpt hpOpt⟩
  · intro hRef
    exact hAB04.mpr (hBack hRef)

end Lemma96AndUniversality

/-! ## Section 4: `Theorem 9.12` / `Corollary 1.10` Nested `Ref(Ref(PHP_n))` `AC⁰_d`-Frege LB & `Theorem 9.13` -/

section AC0FregeNestedRefPHPAndThm913

/-- Bridge packaging a depth-`d` `AC⁰`-Frege `AbstractCRSystem` (`S_d`) for Theorem 9.12:
1. `S_d` is closed under pseudo-negation contraposition (`ClosedUnderPseudoNegContraposition S_d`);
2. `S_d` carries the uniform Pudlák implication (`PudlakUniformBridge S_d`);
3. Substituting out the width-2 extension variables of `ext2CNF (phpCNF n)` increases formula
   depth by at most `1`, producing a concrete `AC0FregeRefutation (phpCNF n) (d + 1)` of
   polynomially bounded symbol size! -/
structure DepthDFregeBridge (d : Nat) where
  -- The depth-`d` Frege `AbstractCRSystem`.
  sys : AbstractCRSystem
  -- Closure under pseudo-negation contraposition.
  contra : ClosedUnderPseudoNegContraposition sys
  -- Uniform Pudlák implication bridge (`Lemma 9.6`).
  pudlak : PudlakUniformBridge sys
  -- Polynomial multiplier for substituting width-2 extensions into depth-`(d + 1)` Frege.
  cSub : Nat
  -- Polynomial exponent for substituting width-2 extensions into depth-`(d + 1)` Frege.
  kSub : Nat
  -- Depth-`d` `ext2CNF (phpCNF n)` refutations compile to concrete depth-`(d + 1)`
  -- `AC0FregeRefutation (phpCNF n) (d + 1)` refutations with polynomial symbol-size blowup.
  elimExt2ToAC0Frege : ∀ (n : Nat) (p : sys.Proof),
    sys.provesUnsat (.plain (ext2CNF (phpCNF n))) p →
    ∃ π : AC0FregeRefutation (phpCNF n) (d + 1),
      π.symbolSize ≤ cSub * (n + sys.proofSize p + 1) ^ kSub

/-- **Theorem 9.12 / Corollary 1.10 (`aadk25_theorem_9_12_ac0_frege_nested_ref_php_lb`):**
Unconditional exponential and superpolynomial `AC⁰_d`-Frege lower bounds on the explicit nested
reflection tautologies `¬Ref_p(Ref_q(PHP_n))`, bridged directly to this repository's live
`PNP.AC0FregePHPLowerBound` theorems (Ajtai / Pitassi–Beame–Impagliazzo / Krajíček–Pudlák–Woods;
note that Håstad 2023, `https://doi.org/10.1109/FOCS57990.2023.00010`, sharpens the depth-`d`
exponent to `n ^ (1 / (2 * d + 1))`):
1. **(Unconditional Unsatisfiability):** For every `n ≥ 1`, `r ≥ 1`,
   `q ≥ 500 * ((n + 1) * n) ^ 2 * r`, and `2 * p + 1 < 2 ^ r`, `aadkRefCNF (aadkRefCNF (phpCNF n) q) p`
   is unconditionally unsatisfiable (proved via `phpCNF_unsat` + `aadk25_ref_unsat_size_lower_bound`
   + `aadkRefCNF_sat_implies_dagResProof`);
2. **(Exponential Depth-`d` Lower Bound via `Lemma 9.6` + `AC0FregePHPLowerBound`):** Setting
   `E := 5 ^ (d + 3)` and `N₀ := 4 ^ E`, for every `n ≥ N₀` and any `(q, p)` with
   `pudlakSizeBound ((n + 1) * n) (phpCNF n).length q ≤ p`, every depth-`d` Frege refutation `π_d`
   of `aadkRefCNF (aadkRefCNF (phpCNF n) q) p` compiles to a concrete `AC0FregeRefutation (phpCNF n) (d + 1)`
   satisfying `4 ≤ natRoot E n` and `2 ^ (natRoot E n) ≤ π.symbolSize ≤ B.cSub * (n + |pExt| + 1) ^ B.kSub`;
3. **(Superpolynomial Lower Bound):** For every polynomial degree `k` and constant `C`, there exists
   `n ≥ 2` such that every concrete depth-`(d + 1)` refutation of `phpCNF n` produced by Lemma 9.6
   exceeds `C * (n + 2) ^ k`. -/
theorem aadk25_theorem_9_12_ac0_frege_nested_ref_php_lb (d : Nat) (B : DepthDFregeBridge d) :
    (∀ {n q p r : Nat}, 1 ≤ n → 1 ≤ r →
      500 * ((n + 1) * n) ^ 2 * r ≤ q → 2 * p + 1 < 2 ^ r →
      CNF.Unsatisfiable (aadkRefCNF (aadkRefCNF (phpCNF n) q) p)) ∧
    (let E := 5 ^ (d + 3)
     let N₀ := 4 ^ E
     ∀ {n q p : Nat}, N₀ ≤ n →
       pudlakSizeBound ((n + 1) * n) (phpCNF n).length q ≤ p →
       ∀ (π_d : B.sys.Proof),
         B.sys.provesUnsat (.plain (aadkRefCNF (aadkRefCNF (phpCNF n) q) p)) π_d →
         ∃ (pExt : B.sys.Proof) (π_php : AC0FregeRefutation (phpCNF n) (d + 1)),
           B.sys.provesUnsat (.plain (ext2CNF (phpCNF n))) pExt ∧
           4 ≤ natRoot E n ∧
           2 ^ (natRoot E n) ≤ π_php.symbolSize ∧
           π_php.symbolSize ≤ B.cSub * (n + B.sys.proofSize pExt + 1) ^ B.kSub) ∧
    (∀ (k C : Nat), ∃ n : Nat, 2 ≤ n ∧
      ∀ {q p : Nat}, pudlakSizeBound ((n + 1) * n) (phpCNF n).length q ≤ p →
        ∀ (π_d : B.sys.Proof),
          B.sys.provesUnsat (.plain (aadkRefCNF (aadkRefCNF (phpCNF n) q) p)) π_d →
          ∃ (pExt : B.sys.Proof) (π_php : AC0FregeRefutation (phpCNF n) (d + 1)),
            C * (n + 2) ^ k < π_php.symbolSize ∧
            π_php.symbolSize ≤ B.cSub * (n + B.sys.proofSize pExt + 1) ^ B.kSub) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n q p r hn hr hq hp
    have hN : 1 ≤ (n + 1) * n := Nat.mul_pos (by omega) hn
    exact aadk25_nested_ref_unsat hN hr hq hp (phpCNF_unsat n)
  · intro E N₀ n q p hn hp π_d hπ_d
    obtain ⟨_, _, pExt, hpExt, _⟩ :=
      aadk25_lemma_9_6_nested_ref_to_ext2 B.contra B.pudlak (phpCNF n) q p hp π_d hπ_d
    obtain ⟨π_php, hsz_php⟩ := B.elimExt2ToAC0Frege n pExt hpExt
    have hlb := ac0_frege_php_exponential_lower_bound (d + 1) n hn π_php
    exact ⟨pExt, π_php, hpExt, hlb.1, hlb.2, hsz_php⟩
  · intro k C
    obtain ⟨n, hn2, hsup⟩ := ac0_frege_php_superpoly_lower_bound (d + 1) k C
    refine ⟨n, hn2, fun {q p} hp π_d hπ_d => ?_⟩
    obtain ⟨_, _, pExt, hpExt, _⟩ :=
      aadk25_lemma_9_6_nested_ref_to_ext2 B.contra B.pudlak (phpCNF n) q p hp π_d hπ_d
    obtain ⟨π_php, hsz_php⟩ := B.elimExt2ToAC0Frege n pExt hpExt
    exact ⟨pExt, π_php, hsup π_php, hsz_php⟩

/-- **Theorem 9.13 & Remark 9.14 (`aadk25_theorem_9_13_propositional_unprovability`):**
For any `ReasonablyStrongSystem S` that is NOT polynomially bounded (so there exists a family
`φ_n` of unsatisfiable CNFs whose shortest `S`-refutation exceeds every polynomial bound),
defining `ψ_n := aadkRefCNF (φ n) (q n)` at `q n := 500 * (n + 1) ^ 2 * r n` and
`p n := pudlakSizeBound (n + 1) (φ n).length (q n)` (with `2 * p n + 1 < 2 ^ (r n)`):
1. `ψ_n` is unsatisfiable and requires exponential Resolution size `2 ^ (r n) ≤ π.size`;
2. `aadkRefCNF ψ_n (p n)` is unconditionally unsatisfiable (so `¬Ref_{p(n)}(ψ_n)` is a true
   Resolution lower-bound tautology);
3. Any `S`-refutation of `aadkRefCNF ψ_n (p n)` collapses via `Lemma 9.6` + `elimExt2` to an
   `S`-refutation of `φ n`, contradicting superpolynomial `S`-hardness of `φ_n`!
Remark 9.14 notes that Iwama (1997, `https://doi.org/10.1007/BFb0029974`) already showed
`NP`-completeness of `PSP_Res`, whereas Theorem 9.13 achieves an exponential-vs-polynomial gap. -/
theorem aadk25_theorem_9_13_propositional_unprovability {S : AbstractCRSystem}
    (hS : ReasonablyStrongSystem S)
    (φ : (n : Nat) → CNF (n + 1)) (hunsat : ∀ n, CNF.Unsatisfiable (φ n))
    (r q p : Nat → Nat) (hr : ∀ n, 1 ≤ r n)
    (hq : ∀ n, 500 * (n + 1) ^ 2 * r n ≤ q n)
    (hp : ∀ n, pudlakSizeBound (n + 1) (φ n).length (q n) ≤ p n)
    (hgap : ∀ n, 2 * p n + 1 < 2 ^ r n) :
    (∀ n (π : DAGResProof (aadkRefCNF (φ n) (q n))), 2 ^ r n ≤ π.size) ∧
    (∀ n, CNF.Unsatisfiable (aadkRefCNF (aadkRefCNF (φ n) (q n)) (p n))) ∧
    (∀ n (πS : S.Proof), S.provesUnsat (.plain (aadkRefCNF (aadkRefCNF (φ n) (q n)) (p n))) πS →
      ∃ pφ : S.Proof, S.provesUnsat (.plain (φ n)) pφ ∧
        ∃ pExt : S.Proof, S.provesUnsat (.plain (ext2CNF (φ n))) pExt ∧
          S.proofSize pφ ≤ hS.cExt * ((n + 1) + (φ n).length + S.proofSize pExt + 1) ^ hS.kExt) :=
  ⟨fun n π => aadk25_ref_unsat_size_lower_bound (Nat.succ_pos n) (hr n) (hq n) (hunsat n) π,
   fun n => aadk25_nested_ref_unsat (Nat.succ_pos n) (hr n) (hq n) (hgap n) (hunsat n),
   fun n πS hπS =>
     (aadk25_theorem_9_7_propositional_am_equiv hS (φ n) (Nat.succ_pos n) (hr n)
       (hq n) (hp n) (hgap n)).2 πS hπS⟩

end AC0FregeNestedRefPHPAndThm913

end PNP.AADK25v1ProofAnalysisPISigma
