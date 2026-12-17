/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Sergeev12FormulaEncoderCore
import PNP.HanerS22ANFAndSchnorrLBCore
import PNP.HanerS22AndOrChainAndComparisonCore
import PNP.HanerS22IntervalCheckTheorem

/-!
# Multiplicative Complexity of Interval Checking: Unified Atlas

This atlas module packages the complete formalization of Thomas Häner and Mathias Soeken,
*The multiplicative complexity of interval checking* (`arXiv:2201.10200v1`, 2022), built
exclusively over core Lean 4 (`Init`) and the monotone/full-basis formula anchor
`PNP.Sergeev12FormulaEncoderCore` with zero external library imports.

## Packaged Suites

1. **`ANFAndSchnorrSuite` (Section 2, Definitions 1–2 & Lemma 1):**
   - GF(2) Möbius ANF inversion bijection and uniqueness (`evalANF_anfCoeff`, `anfCoeff_evalANF`,
     `anf_unique`).
   - Exact Schnorr (1988) algebraic-degree lower bound `deg(f) - 1 ≤ c_∧(f)` over full
     straight-line `{∧, ⊕, ¬}` DAGs with arbitrary fan-out (`deg_prodWires_le`,
     `anfDeg_sub_one_le_multComp`), paired with the shared-fanout DAG witness
     (`sharedFanoutWitnessDAG_tight`).
2. **`AndOrChainAndComparatorSuite` (Sections 2.2 & 3.1, Definition 4, Lemmas 2–3, Listing 1,
   Corollary 1):**
   - Structurally prefix-aligned `AndOrChain` representation and exact `B0Form` bridge
     (`eval_toB0Form`, `leafSize_toB0Form`, `dual_toB0Form`, `not_eval_eq_flipOps_eval`).
   - Lemma 2 (`anfDeg_chain_eq`, `multComp_chain_eq`), Lemma 3 (`eval_comparisonChain_odd`),
     Corollary 1 (`eval_comparisonChain`, `anfDeg_geConst_eq`, `multComp_geConst_eq`), and
     the `B0Form` size bound `hasB0FormulaSizeLe_geConst`.
3. **`IntervalCheckSuite` (Sections 3.2 & 4, Eqs. 5–9d, Lemmas 4–7, Repaired Listing 2,
   Theorem 1):**
   - Recursive `iteBarDAG` (Lemma 4) and `xorChainsDAG` (Lemma 5) upper bounds, and exact
     degree lower bounds (Lemmas 6 & 7).
   - Repaired Listing 2 circuit correctness and exact AND-gate count (`eval_repairedListing2DAG`,
     `andCount_repairedListing2DAG`) covering all `0 ≤ a < b < 2^n` including `a = 0`.
   - Theorem 1 (`anfDeg_intervalCheck_eq`, `multComp_intervalCheck_eq`), single-comparison
     dominance (`multComp_intervalCheck_le_max_single`), and the strict `> 2x` AND-gate
     savings separation on `[1 ≤ x < 2^n - 1]` (`intervalCheck_gt_twox_savings`).
4. **`AdversarialRepairsSuite` (Boundary Guards & Formal Counterexamples):**
   - Natural-number underflow guard `j_a = j_b → j_a + 2 ≤ n` (`trailingZeros_eq_add_two_le`).
   - Kernel-checked refutations of unparenthesized Listing 2 precedence (`∧ > ∨`),
     boundary omissions at `a = 0` and `b = 2^n`, and unaligned chain prefixes.
-/

namespace PNP.HanerS22MultCompIntervalAtlas

open PNP.Sergeev12FormulaEncoderCore
open PNP.HanerS22ANFAndSchnorrLBCore
open PNP.HanerS22AndOrChainAndComparisonCore
open PNP.HanerS22IntervalCheckTheorem

/-- Suite 1: GF(2) ANF Möbius bijection, algebraic degree, and Schnorr's Lemma 1 over
arbitrary-fanout `{∧, ⊕, ¬}` DAGs. -/
structure ANFAndSchnorrSuite : Prop where
  -- Evaluating the Möbius ANF recovers any Boolean function identically.
  anf_roundtrip :
    ∀ (n : Nat) (f : (Fin n → Bool) → Bool) (x : Fin n → Bool),
      evalANF n (anfCoeff n f) x = f x
  -- Extracting Möbius coefficients from an ANF recovers its coefficients below `2^n`.
  anf_coeff_roundtrip :
    ∀ (n : Nat) (c : Nat → Bool) {m : Nat}, m < 2 ^ n →
      anfCoeff n (evalANF n c) m = c m
  -- Uniqueness of ANF coefficients below `2^n`.
  anf_uniqueness :
    ∀ {n : Nat} {c1 c2 : Nat → Bool},
      (∀ x, evalANF n c1 x = evalANF n c2 x) → ∀ {m : Nat}, m < 2 ^ n → c1 m = c2 m
  -- Schnorr's topological invariant for wire-subset products in arbitrary-fanout SLPs.
  schnorr_subset_product :
    ∀ {n k : Nat} (slp : XorAndSLP n k) (L : List (Fin (n + k))),
      anfDeg n (prodWires slp L) ≤ slp.andCount + L.length
  -- Lemma 1 (Schnorr 1988): `deg(f) - 1 ≤ c_∧(f)` for every Boolean function `f`.
  schnorr_lower_bound :
    ∀ {n : Nat} (f : (Fin n → Bool) → Bool), anfDeg n f - 1 ≤ multComp f
  -- Tight shared-fanout DAG witness (`2` AND gates, degree `3`, fan-out `2` on `g_1`).
  shared_fanout_witness :
    sharedFanoutWitnessDAG.andCount = 2 ∧ anfDeg 4 sharedFanoutWitnessDAG.eval = 3

/-- Suite 2: Prefix-aligned AND/OR chains, `B0Form` bridge, Lemma 2, Lemma 3, Listing 1, and
Corollary 1. -/
structure AndOrChainAndComparatorSuite : Prop where
  -- Exact evaluation bridge between `AndOrChain` and `B0Form`.
  chain_to_b0form_eval :
    ∀ {n : Nat} (c : AndOrChain n) (x : Fin n → Bool), c.toB0Form.eval x = c.eval x
  -- Exact leaf size `ℓ + 1` of the `B0Form` image of a length-`ℓ` chain.
  chain_to_b0form_leafSize :
    ∀ {n : Nat} (c : AndOrChain n), c.toB0Form.leafSize = c.length + 1
  -- De Morgan duality on chains via `B0Form.dual` and `B0Form.eval_dual`.
  chain_to_b0form_dual :
    ∀ {n : Nat} (c : AndOrChain n) (x : Fin n → Bool),
      c.toB0Form.dual = c.flipOps.toB0Form ∧
      (!(c.eval x)) = c.flipOps.eval (fun i => !(x i))
  -- Lemma 2: exact algebraic degree `ℓ + 1` and multiplicative complexity `ℓ` of a chain.
  lemma2_chain_exact :
    ∀ {n : Nat} (c : AndOrChain n),
      anfDeg n c.eval = c.length + 1 ∧ multComp c.eval = c.length
  -- Lemma 3: exactness of the Listing 1 chain for odd constants `a < 2^n`.
  lemma3_odd_comparator :
    ∀ {n a : Nat} (hn : 0 < n), a < 2 ^ n → a % 2 = 1 → ∀ x : Fin n → Bool,
      (comparisonSubchain n a 0 (n - 1) (Nat.zero_le _) (by omega)).eval x = geConstFn n a x
  -- Corollary 1: exact comparator correctness, degree, multiplicative complexity, and
  -- `B0Form` formula-size bound for all `0 < a < 2^n`.
  corollary1_comparator :
    ∀ {n a : Nat} (ha0 : 0 < a) (halt : a < 2 ^ n),
      (∀ x, (comparisonChain n a ha0 halt).eval x = geConstFn n a x) ∧
      anfDeg n (geConstFn n a) = n - trailingZeros n a ∧
      multComp (geConstFn n a) = n - trailingZeros n a - 1 ∧
      HasB0FormulaSizeLe (geConstFn n a) (n - trailingZeros n a)

/-- Suite 3: Lemmas 4–7, Repaired Listing 2, Theorem 1, single-comparison dominance, and
strict `> 2x` AND-gate savings separation. -/
structure IntervalCheckSuite : Prop where
  -- Lemma 4: correctness and exact AND-gate count of `iteBarDAG`.
  lemma4_iteBar :
    ∀ {n : Nat} (xi : Fin n) (s : Nat) (ops1 ops2 : List Bool)
      (h : s + max ops1.length ops2.length < n),
      (∀ x, (iteBarDAG xi s ops1 ops2 h).eval x =
        iteBool (x xi) (!(evalChainOps s ops2 (by omega) x)) (evalChainOps s ops1 (by omega) x)) ∧
      (iteBarDAG xi s ops1 ops2 h).andCount =
        if ops1.length = ops2.length then ops1.length else max ops1.length ops2.length + 1
  -- Lemma 5: correctness and exact AND-gate count of `xorChainsDAG`.
  lemma5_xorChains :
    ∀ {n : Nat} (s : Nat) (ops1 ops2 : List Bool)
      (h : s + max ops1.length ops2.length < n),
      (∀ x, (xorChainsDAG s ops1 ops2 h).eval x =
        Bool.xor (evalChainOps s ops1 (by omega) x) (evalChainOps s ops2 (by omega) x)) ∧
      (ops1 ≠ ops2 →
        (xorChainsDAG s ops1 ops2 h).andCount =
          if ops1.length = ops2.length then ops1.length - 1 else max ops1.length ops2.length)
  -- Lemma 6: top-monomial cancellation and degree-`ℓ` witness for equal-length distinct chains.
  lemma6_same_length_witness :
    ∀ {n : Nat} (c1 c2 : AndOrChain n),
      c1.start = c2.start → c1.length = c2.length → c1.ops ≠ c2.ops →
      let mTop := rangeMask c1.start c1.length
      (mTop < 2 ^ n ∧ popcount n mTop = c1.length + 1 ∧
        anfCoeff n c1.eval mTop = true ∧ anfCoeff n c2.eval mTop = true ∧
        anfCoeff n (fun x => Bool.xor (c1.eval x) (c2.eval x)) mTop = false) ∧
      (∃ m, m < 2 ^ n ∧ popcount n m = c1.length ∧
        anfCoeff n (fun x => Bool.xor (c1.eval x) (c2.eval x)) m = true)
  -- Lemma 7: exact algebraic degree of `c1 ⊕ c2` for distinct prefix-aligned chains.
  lemma7_xor_degree :
    ∀ {n : Nat} (c1 c2 : AndOrChain n),
      c1.start = c2.start → c1.ops ≠ c2.ops →
      anfDeg n (fun x => Bool.xor (c1.eval x) (c2.eval x)) =
        if c1.length = c2.length then c1.length else max c1.length c2.length + 1
  -- Repaired Listing 2: exact evaluation and exact AND-gate count for all `0 ≤ a < b < 2^n`.
  repaired_listing2 :
    ∀ {n a b : Nat} (hab : a < b) (hb : b < 2 ^ n),
      (∀ x, (repairedListing2DAG hab hb).eval x = intervalCheckFn n a b x) ∧
      (repairedListing2DAG hab hb).andCount = intervalMultCompFormula n a b
  -- Theorem 1: exact algebraic degree and exact multiplicative complexity of `[a ≤ x < b]`
  -- for every `n > 0` and all `0 ≤ a < b < 2^n`.
  theorem1_interval_check :
    ∀ {n a b : Nat}, a < b → b < 2 ^ n →
      anfDeg n (intervalCheckFn n a b) = intervalMultCompFormula n a b + 1 ∧
      multComp (intervalCheckFn n a b) = intervalMultCompFormula n a b
  -- Single-comparison dominance for `0 < a < b < 2^n`.
  single_comparison_dominance :
    ∀ {n a b : Nat}, 0 < a → a < b → b < 2 ^ n →
      multComp (intervalCheckFn n a b) ≤
        max (multComp (geConstFn n a)) (multComp (geConstFn n b))
  -- Strict `> 2x` AND-gate savings separation on `[1 ≤ x < 2^n - 1]` for every `n ≥ 2`.
  gt_twox_savings :
    ∀ {n : Nat}, 2 ≤ n →
      let b := 2 ^ n - 1
      multComp (intervalCheckFn n 1 b) = n - 2 ∧
      multComp (geConstFn n 1) + multComp (geConstFn n b) = 2 * n - 2 ∧
      2 * multComp (intervalCheckFn n 1 b) + 2 =
        multComp (geConstFn n 1) + multComp (geConstFn n b)

/-- Suite 4: Boundary underflow guard and kernel-checked refutations of published pseudocode
and proof edge cases. -/
structure AdversarialRepairsSuite : Prop where
  -- Natural-number underflow guard: `a < b < 2^n` and `j_a = j_b` imply `j_a + 2 ≤ n`.
  underflow_guard :
    ∀ {n a b : Nat}, a < b → b < 2 ^ n →
      trailingZeros n a = trailingZeros n b → trailingZeros n a + 2 ≤ n
  -- Refutation of unparenthesized Listing 2 precedence (`∧ > ∨`) at `(n = 3, a = 3, b = 6)`.
  refute_unparenthesized_precedence :
    let x := bitsOfNat 3 1
    let unparen := ((Bool.xor (x ⟨0, by omega⟩) (x ⟨1, by omega⟩)) && x ⟨0, by omega⟩) || x ⟨2, by omega⟩
    let repaired := (repairedListing2DAG (n := 3) (a := 3) (b := 6) (by omega) (by omega)).eval x
    unparen ≠ intervalCheckFn 3 3 6 x ∧ repaired = intervalCheckFn 3 3 6 x
  -- Refutation of omitting `b < 2^n` (`(2, 0, 4)`) and naive `a = 0` chain length (`(1, 0, 1)`).
  refute_boundary_a0_and_b_two_pow :
    (multComp (intervalCheckFn 2 0 4) = 0 ∧ ((2 : Int) - (trailingZeros 2 0 : Int) - 2 ≠ 0)) ∧
    ((1 : Int) - (trailingZeros 1 0 : Int) - 1 = -1 ∧ multComp (intervalCheckFn 1 0 1) = 0)
  -- Refutation of unaligned variable prefixes in Lemmas 6–7 (`x_0 ∧ x_1` vs `x_2 ∧ x_3`).
  refute_unaligned_prefixes :
    let c1 : AndOrChain 4 := ⟨0, [true], by decide⟩
    let c2 : AndOrChain 4 := ⟨2, [true], by decide⟩
    c1.length = 1 ∧ c2.length = 1 ∧ anfDeg 4 (fun x => Bool.xor (c1.eval x) (c2.eval x)) = 2

/-- Complete unified formalization package for Häner & Soeken (2022). -/
structure HanerS22MultCompIntervalPackage : Prop where
  -- Suite 1: GF(2) ANF Möbius bijection and Schnorr's Lemma 1.
  anfAndSchnorr : ANFAndSchnorrSuite
  -- Suite 2: Prefix-aligned AND/OR chains, `B0Form` bridge, Lemmas 2–3, Corollary 1.
  andOrChains : AndOrChainAndComparatorSuite
  -- Suite 3: Lemmas 4–7, Repaired Listing 2, Theorem 1, dominance, and `> 2x` savings.
  intervalCheck : IntervalCheckSuite
  -- Suite 4: Boundary underflow guard and formal adversarial counterexamples.
  adversarialRepairs : AdversarialRepairsSuite

/-- Master atlas theorem witnessing the complete Häner & Soeken (2022) formalization package. -/
theorem hanerS22_multCompInterval_atlas : HanerS22MultCompIntervalPackage where
  anfAndSchnorr := {
    anf_roundtrip := evalANF_anfCoeff
    anf_coeff_roundtrip := fun n c {_} hm => anfCoeff_evalANF n c hm
    anf_uniqueness := fun {_ _ _} h {_} hm => anf_unique h hm
    schnorr_subset_product := fun slp L => deg_prodWires_le slp L
    schnorr_lower_bound := fun f => anfDeg_sub_one_le_multComp f
    shared_fanout_witness := sharedFanoutWitnessDAG_tight
  }
  andOrChains := {
    chain_to_b0form_eval := fun c x => AndOrChain.eval_toB0Form c x
    chain_to_b0form_leafSize := fun c => AndOrChain.leafSize_toB0Form c
    chain_to_b0form_dual := fun c x =>
      ⟨AndOrChain.dual_toB0Form c, AndOrChain.not_eval_eq_flipOps_eval c x⟩
    lemma2_chain_exact := fun c => ⟨anfDeg_chain_eq c, multComp_chain_eq c⟩
    lemma3_odd_comparator := fun hn ha_lt ha_odd x => eval_comparisonChain_odd hn ha_lt ha_odd x
    corollary1_comparator := fun ha0 halt =>
      ⟨fun x => eval_comparisonChain ha0 halt x,
       anfDeg_geConst_eq ha0 halt,
       multComp_geConst_eq ha0 halt,
       hasB0FormulaSizeLe_geConst ha0 halt⟩
  }
  intervalCheck := {
    lemma4_iteBar := fun xi s ops1 ops2 h =>
      ⟨fun x => eval_iteBarDAG xi s ops1 ops2 h x, andCount_iteBarDAG xi s ops1 ops2 h⟩
    lemma5_xorChains := fun s ops1 ops2 h =>
      ⟨fun x => eval_xorChainsDAG s ops1 ops2 h x, fun hne => andCount_xorChainsDAG s ops1 ops2 h hne⟩
    lemma6_same_length_witness := fun c1 c2 hstart hlen hne =>
      lemma6_sameLen_xor_monomials c1 c2 hstart hlen hne
    lemma7_xor_degree := fun c1 c2 hstart hne => anfDeg_xorChains_eq c1 c2 hstart hne
    repaired_listing2 := fun hab hb =>
      ⟨fun x => eval_repairedListing2DAG hab hb x, andCount_repairedListing2DAG hab hb⟩
    theorem1_interval_check := fun hab hb =>
      ⟨anfDeg_intervalCheck_eq hab hb, multComp_intervalCheck_eq hab hb⟩
    single_comparison_dominance := fun ha0 hab hb => multComp_intervalCheck_le_max_single ha0 hab hb
    gt_twox_savings := fun hn => intervalCheck_gt_twox_savings hn
  }
  adversarialRepairs := {
    underflow_guard := fun hab hb hjeq => trailingZeros_eq_add_two_le hab hb hjeq
    refute_unparenthesized_precedence := refutation_unparenthesized_listing2_precedence
    refute_boundary_a0_and_b_two_pow := refutation_boundary_a0_and_b_two_pow
    refute_unaligned_prefixes := refutation_unaligned_prefix_chains
  }

end PNP.HanerS22MultCompIntervalAtlas
