/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BF99OneSidedTwoSidedCore

/-!
# Relativizing Positive Inclusions for One-Sided vs. Two-Sided Error (Buhrman–Fortnow 1999)

This module formalizes the relativizing positive inclusions and collapse theorems of
Harry Buhrman and Lance Fortnow, *"One-Sided Versus Two-Sided Error in Probabilistic
Computation"* (*STACS 1999*, LNCS 1563, pp. 100–109, `doi:10.1007/3-540-49116-3_9`, §3).

## Main Contents

1. **Oracle Composition and Self-Low Theorems (`Section 1`):**
   - Exact deterministic auxiliary oracle substitution (`composeDetAuxMachine`) proving
     `P^{P^A} = P^A`, `RP^{P^A} = RP^A`, `coRP^{P^A} = coRP^A`, `ZPP^{P^A} = ZPP^A`, and
     `NP^{P^A} = NP^A`.
   - Exact adaptive `P^{BPP^A} = BPP^A` (`p_bpp_eq_bpp`) via independent coin-block tree
     simulation and union bound over amplified queries.
   - Exact adaptive `RP^{ZPP^A} = RP^A`, `coRP^{ZPP^A} = coRP^A`, `ZPP^{ZPP^A} = ZPP^A`,
     and `P^{ZPP^A} = ZPP^A` via certified `RP`/`coRP` query resolution with abort-on-unknown.
   - Uniform coin truncation preservation (`accProb_mod_two_pow`) and single-query `RP`
     composition (`composeSinglePosRP`).
2. **Shift-Covering Oracles and Relativizing `BPP` Inclusions (`Section 2`):**
   - The `PromiseRP^A` shift-uncoveredness problem `slUncoveredPromise M A` and its `NP^A`
     counterpart `slUncoveredNP M A`.
   - **Buhrman–Fortnow / Gács–Lautemann Zero-Error Shift Search:**
     - `bf99_bpp_subset_zpp_np`: `BPP^A ⊆ ZPP^{NP^A}` unconditionally for every oracle `A`.
     - `bf99_p_bpp_subset_zpp_np`: `P^{BPP^A} ⊆ ZPP^{NP^A}`.
   - **One-Sided Error with a `PromiseRP` Oracle:**
     - `bf99_bpp_subset_rp_promise_rp`: `BPP^A ⊆ RP^{PromiseRP^A}`.
     - `bf99_bpp_subset_corp_promise_rp`: `BPP^A ⊆ coRP^{PromiseRP^A}`.
     - `bf99_bpp_subset_zpp_promise_rp`: `BPP^A ⊆ ZPP^{PromiseRP^A}`.
   - **Nondeterministic Oracle Reduction:**
     - `bf99_np_bpp_subset_np_promise_rp`: `NP^{BPP^A} ⊆ NP^{PromiseRP^A}`.
     - `bf99_np_promise_rp_subset_np_promise_bpp`: `NP^{PromiseRP^A} ⊆ NP^{PromiseBPP^A}`.
3. **Buhrman–Fortnow Relativizing Collapse Corollaries (`Section 3`):**
   - `bf99_p_eq_np_implies_bpp_eq_p`: `P^A = NP^A → BPP^A = P^A`.
   - `bf99_np_eq_zpp_implies_bpp_eq_zpp`: `NP^A = ZPP^A → BPP^A = ZPP^A`.
   - `bf99_promise_rp_in_p_implies_bpp_eq_p`: `(PromiseRP^A ⊆ P^A) → BPP^A = P^A`.
   - `bf99_promise_rp_in_corp_implies_bpp_eq_zpp`: `(PromiseRP^A ⊆ coRP^A) → BPP^A = ZPP^A`.
   - `bf99_promise_rp_in_zpp_implies_bpp_eq_zpp`: `(PromiseRP^A ⊆ ZPP^A) → BPP^A = ZPP^A`.
-/

namespace PNP.BF99BPPInPRPSeparationCore

open scoped BigOperators
open PNP.BF99OneSidedTwoSidedCore

/-! ## Section 1: Oracle Composition, Coin Projection, and Self-Low Closures -/

/-- Project `r : Fin (2 ^ n)` onto its lower `m` bits when `m ≤ n`. -/
def truncCoins {m n : Nat} (_h : m ≤ n) (r : Fin (2 ^ n)) : Fin (2 ^ m) :=
  ⟨r.val % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩

/-- Exact cardinality preservation under `truncCoins`: every `m`-bit value has exactly
`2 ^ (n - m)` preimages in `Fin (2 ^ n)`. -/
theorem card_filter_truncCoins {m n : Nat} (h : m ≤ n) (P : Fin (2 ^ m) → Bool) :
    (Finset.univ.filter fun r : Fin (2 ^ n) => P (truncCoins h r) = true).card =
      (Finset.univ.filter fun y : Fin (2 ^ m) => P y = true).card * 2 ^ (n - m) := by
  have hsum : m + (n - m) = n := Nat.add_sub_of_le h
  let S : Finset (Fin (2 ^ m)) := Finset.univ.filter fun y => P y = true
  have hbij :
      (Finset.univ.filter fun r : Fin (2 ^ n) => P (truncCoins h r) = true).card =
      (S ×ˢ (Finset.univ : Finset (Fin (2 ^ (n - m))))).card := by
    refine Finset.card_bij
      (fun r _ => unpairCoins m (n - m) (r.cast (by rw [hsum]))) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rw [Finset.mem_product]
      refine ⟨?_, Finset.mem_univ _⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [unpairCoins, truncCoins] using hr
    · intro r₁ _ r₂ _ heq
      have hp := congrArg (fun p : Fin (2 ^ m) × Fin (2 ^ (n - m)) => pairCoins m (n - m) p.1 p.2) heq
      have h1 : pairCoins m (n - m)
          (unpairCoins m (n - m) (r₁.cast (by rw [hsum]))).1
          (unpairCoins m (n - m) (r₁.cast (by rw [hsum]))).2 = r₁.cast (by rw [hsum]) :=
        (pairCoinsEquiv m (n - m)).left_inv _
      have h2 : pairCoins m (n - m)
          (unpairCoins m (n - m) (r₂.cast (by rw [hsum]))).1
          (unpairCoins m (n - m) (r₂.cast (by rw [hsum]))).2 = r₂.cast (by rw [hsum]) :=
        (pairCoinsEquiv m (n - m)).left_inv _
      rw [h1, h2] at hp
      ext
      simpa using congrArg Fin.val hp
    · intro p hp
      rw [Finset.mem_product] at hp
      refine ⟨(pairCoins m (n - m) p.1 p.2).cast (by rw [hsum]), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hp1 := (Finset.mem_filter.mp hp.1).2
        have hmod : truncCoins h ((pairCoins m (n - m) p.1 p.2).cast (by rw [hsum])) = p.1 := by
          ext
          simp [truncCoins, pairCoins, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.1.isLt]
        rw [hmod]
        exact hp1
      · have hcast : ((pairCoins m (n - m) p.1 p.2).cast (by rw [hsum])).cast (by rw [hsum]) =
            pairCoins m (n - m) p.1 p.2 := by ext; rfl
        rw [hcast]
        exact (pairCoinsEquiv m (n - m)).right_inv p
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]

/-- Rational probability invariance under `truncCoins`: sampling `n ≥ m` coins and using the
lower `m` bits induces the exact uniform distribution on `Fin (2 ^ m)`. -/
theorem prob_truncCoins {m n : Nat} (h : m ≤ n) (P : Fin (2 ^ m) → Bool) :
    ((Finset.univ.filter fun r : Fin (2 ^ n) => P (truncCoins h r) = true).card : ℚ) /
      (2 ^ n : ℚ) =
    ((Finset.univ.filter fun y : Fin (2 ^ m) => P y = true).card : ℚ) / (2 ^ m : ℚ) := by
  rw [card_filter_truncCoins h P, Nat.cast_mul]
  have hsum : n = m + (n - m) := (Nat.add_sub_of_le h).symm
  have hpow : (2 ^ n : ℚ) = (2 ^ m : ℚ) * (2 ^ (n - m) : ℚ) := by
    conv_lhs => rw [hsum]
    rw [pow_add]
  rw [hpow]
  have hne : (2 ^ (n - m) : ℚ) ≠ 0 := by positivity
  push_cast
  rw [mul_div_mul_right _ _ hne]

/-- Rational probability invariance for a single `c`-bit coin block inside `q` independent blocks:
an event depending only on `coinSlice q c r j` has the exact same probability over `Fin (2 ^ (q * c))`
as over `Fin (2 ^ c)`. -/
theorem prob_coinSlice_single_block {q c : Nat} (j : Fin q) (P : Fin (2 ^ c) → Bool) :
    ((Finset.univ.filter fun r : Fin (2 ^ (q * c)) => P (coinSlice q c r j) = true).card : ℚ) /
      (2 ^ (q * c) : ℚ) =
    ((Finset.univ.filter fun blk : Fin (2 ^ c) => P blk = true).card : ℚ) / (2 ^ c : ℚ) := by
  let Sblk : Finset (Fin (2 ^ c)) := Finset.univ.filter fun blk => P blk = true
  let piSet : Finset (Fin q → Fin (2 ^ c)) :=
    Fintype.piFinset fun i : Fin q => if i = j then Sblk else Finset.univ
  have hbij :
      (Finset.univ.filter fun r : Fin (2 ^ (q * c)) => P (coinSlice q c r j) = true).card =
      piSet.card := by
    refine Finset.card_bij (fun r _ => coinSlice q c r) ?_ ?_ ?_
    · intro r hr
      rw [Fintype.mem_piFinset]
      intro i
      by_cases hi : i = j
      · subst hi
        simp only [↓reduceIte, Sblk, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        exact hr
      · simp [hi]
    · intro r₁ _ r₂ _ heq
      have := congrArg (joinCoins q c) heq
      simpa [joinCoins_coinSlice] using this
    · intro f hf
      refine ⟨joinCoins q c f, ?_, funext (coinSlice_joinCoins q c f)⟩
      rw [Fintype.mem_piFinset] at hf
      have hfj := hf j
      simp only [↓reduceIte, Sblk, Finset.mem_filter, Finset.mem_univ, true_and] at hfj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, coinSlice_joinCoins]
      exact hfj
  have hpi_card : piSet.card = Sblk.card * (2 ^ c) ^ (q - 1) := by
    have hprod : piSet.card = ∏ i : Fin q, (if i = j then Sblk else Finset.univ).card := by
      simp [piSet, Fintype.card_piFinset]
    rw [hprod]
    have hsplit :
        ∏ i : Fin q, (if i = j then Sblk else Finset.univ).card =
        (if j = j then Sblk else Finset.univ).card *
          ∏ i ∈ Finset.univ.erase j, (if i = j then Sblk else Finset.univ).card :=
      (Finset.mul_prod_erase Finset.univ
        (fun i : Fin q => (if i = j then Sblk else Finset.univ).card) (Finset.mem_univ j)).symm
    rw [hsplit]
    simp only [↓reduceIte]
    have hrest :
        ∏ i ∈ Finset.univ.erase j, (if i = j then Sblk else Finset.univ).card =
        (2 ^ c) ^ (q - 1) := by
      have hcongr :
          ∏ i ∈ Finset.univ.erase j, (if i = j then Sblk else Finset.univ).card =
          ∏ _i ∈ Finset.univ.erase j, (2 ^ c) :=
        Finset.prod_congr rfl fun i hi => by
          have hne : i ≠ j := (Finset.mem_erase.mp hi).1
          simp [hne]
      rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
        Finset.card_univ, Fintype.card_fin]
    rw [hrest]
  have hqpos : 1 ≤ q := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (by
    intro h0; exact Fin.elim0 (h0 ▸ j)))
  have hpow : (2 ^ (q * c) : ℚ) = (2 ^ c : ℚ) * (2 ^ c : ℚ) ^ (q - 1) := by
    have hq_split : q = 1 + (q - 1) := by omega
    have hnat : 2 ^ (q * c) = 2 ^ c * (2 ^ c) ^ (q - 1) := by
      rw [Nat.mul_comm, pow_mul]
      conv_lhs => rw [hq_split]
      rw [pow_add, pow_one]
    exact_mod_cast hnat
  rw [hbij, hpi_card, Nat.cast_mul, Nat.cast_pow, hpow]
  have hne : (2 ^ c : ℚ) ^ (q - 1) ≠ 0 := by positivity
  push_cast
  rw [mul_div_mul_right _ _ hne]

/-- Deterministic oracle substitution: replace every auxiliary query `true :: w` of `M`
(written for `oracleSum A E`) with the deterministic machine `D` (with `coinBound = 0`). -/
def composeDetAuxMachine (M D : ProbOracleMachine)
    (hD : ∀ n, D.coinBound n = 0) : ProbOracleMachine where
  polyCoeff :=
    M.polyCoeff +
    M.polyCoeff * (D.polyCoeff * (M.polyCoeff + 1) ^ D.polyExp + 1) +
    D.polyCoeff * (M.polyCoeff + 1) ^ D.polyExp
  polyExp := M.polyExp + D.polyExp * M.polyExp
  coinBound := M.coinBound
  coinBound_le := fun n =>
    le_trans (M.coinBound_le n)
      (polyBound_mono_cd (by omega) (Nat.le_add_right _ _))
  tree := fun x r =>
    QueryTree.composeAuxTree (M.tree x r) fun w =>
      D.tree w ⟨0, by rw [hD w.length]; exact Nat.zero_lt_one⟩
  depth_le := fun x r => by
    let B := polyBound (D.polyCoeff * (M.polyCoeff + 1) ^ D.polyExp) (D.polyExp * M.polyExp) x.length + 1
    have hD_le : ∀ w : Word, w.length ≤ (M.tree x r).maxQueryLen →
        (D.tree w ⟨0, by rw [hD w.length]; exact Nat.zero_lt_one⟩).depth ≤ B := by
      intro w hw
      have h1 := D.depth_le w ⟨0, by rw [hD w.length]; exact Nat.zero_lt_one⟩
      have h2 : w.length ≤ polyBound M.polyCoeff M.polyExp x.length :=
        le_trans hw (M.qlen_le x r)
      have h3 := polyBound_mono_n (c := D.polyCoeff) (d := D.polyExp) h2
      have h4 := polyBound_comp_le D.polyCoeff D.polyExp M.polyCoeff M.polyExp x.length
      exact le_trans h1 (le_trans h3 (le_trans h4 (Nat.le_succ _)))
    have hd := QueryTree.depth_composeAuxTree_le (D := B) (Nat.succ_pos _) (M.tree x r) hD_le
    have hB_le :
        B ≤ polyBound (D.polyCoeff * (M.polyCoeff + 1) ^ D.polyExp + 1)
              (D.polyExp * M.polyExp) x.length := by
      have hone : 1 ≤ (x.length + 1) ^ (D.polyExp * M.polyExp) :=
        Nat.one_le_pow _ _ (Nat.succ_pos _)
      dsimp only [B]
      simp only [polyBound, Nat.add_mul, Nat.one_mul]
      omega
    calc
      (QueryTree.composeAuxTree (M.tree x r) _).depth
          ≤ (M.tree x r).depth * B := hd
      _ ≤ polyBound M.polyCoeff M.polyExp x.length *
          polyBound (D.polyCoeff * (M.polyCoeff + 1) ^ D.polyExp + 1)
            (D.polyExp * M.polyExp) x.length :=
        Nat.mul_le_mul (M.depth_le x r) hB_le
      _ = polyBound (M.polyCoeff * (D.polyCoeff * (M.polyCoeff + 1) ^ D.polyExp + 1))
            (M.polyExp + D.polyExp * M.polyExp) x.length :=
        polyBound_mul_eq _ _ _ _ _
      _ ≤ _ := polyBound_mono_cd (by omega) le_rfl
  qlen_le := fun x r => by
    let L := polyBound
      (M.polyCoeff + M.polyCoeff * (D.polyCoeff * (M.polyCoeff + 1) ^ D.polyExp + 1) +
        D.polyCoeff * (M.polyCoeff + 1) ^ D.polyExp)
      (M.polyExp + D.polyExp * M.polyExp) x.length
    refine QueryTree.maxQueryLen_composeAuxTree_le (L := L) (M.tree x r) ?_ ?_
    · exact le_trans (M.qlen_le x r) (polyBound_mono_cd (by omega) (Nat.le_add_right _ _))
    · intro w hw
      have h1 := D.qlen_le w ⟨0, by rw [hD w.length]; exact Nat.zero_lt_one⟩
      have h2 : w.length ≤ polyBound M.polyCoeff M.polyExp x.length :=
        le_trans hw (M.qlen_le x r)
      have h3 := polyBound_mono_n (c := D.polyCoeff) (d := D.polyExp) h2
      have h4 := polyBound_comp_le D.polyCoeff D.polyExp M.polyCoeff M.polyExp x.length
      exact le_trans h1 (le_trans h3 (le_trans h4
        (polyBound_mono_cd (by omega) (Nat.le_add_left _ _))))

/-- When `D` deterministically decides `E` relative to `A`, `composeDetAuxMachine M D hD`
preserves the exact acceptance probability of `M` against `oracleSum A E`. -/
theorem accProb_composeDetAuxMachine {M D : ProbOracleMachine} {A : Oracle} {E : Language}
    (hD : DecidesDet D A E) (x : Word) :
    accProb (composeDetAuxMachine M D hD.1) A x = accProb M (oracleSum A E) x := by
  have hDeval : ∀ w : Word,
      (D.tree w ⟨0, by rw [hD.1 w.length]; exact Nat.zero_lt_one⟩).eval A = E w := by
    intro w
    have hacc := hD.2 w
    cases hEw : E w with
    | true =>
        rw [hEw] at hacc
        simp only [↓reduceIte] at hacc
        exact (accProb_eq_one_iff D A w).1 hacc _
    | false =>
        rw [hEw] at hacc
        simp only [Bool.false_eq_true, ↓reduceIte] at hacc
        exact (accProb_eq_zero_iff D A w).1 hacc _
  unfold accProb accCount composeDetAuxMachine evalRun
  congr 3
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, QueryTree.eval_composeAuxTree]
  have hfun : (fun q => (D.tree q ⟨0, by rw [hD.1 q.length]; exact Nat.zero_lt_one⟩).eval A) = E :=
    funext hDeval
  rw [hfun]

/-- `P^{P^A} = P^A`. -/
theorem p_p_eq_p {A : Oracle} {E L : Language}
    (hE : InP A E) (hL : InP (oracleSum A E) L) : InP A L := by
  rcases hE with ⟨D, hD⟩
  rcases hL with ⟨M, hMcoin, hMacc⟩
  refine ⟨composeDetAuxMachine M D hD.1, hMcoin, fun x => ?_⟩
  rw [accProb_composeDetAuxMachine hD x, hMacc x]

/-- `RP^{P^A} = RP^A`. -/
theorem rp_p_eq_rp {A : Oracle} {E L : Language}
    (hE : InP A E) (hL : InRP (oracleSum A E) L) : InRP A L := by
  rcases hE with ⟨D, hD⟩
  rcases hL with ⟨M, hM⟩
  refine ⟨composeDetAuxMachine M D hD.1, fun x => ?_⟩
  rw [accProb_composeDetAuxMachine hD x]
  exact hM x

/-- `coRP^{P^A} = coRP^A`. -/
theorem corp_p_eq_corp {A : Oracle} {E L : Language}
    (hE : InP A E) (hL : InCoRP (oracleSum A E) L) : InCoRP A L := by
  rcases hE with ⟨D, hD⟩
  rcases hL with ⟨M, hM⟩
  refine ⟨composeDetAuxMachine M D hD.1, fun x => ?_⟩
  rw [accProb_composeDetAuxMachine hD x]
  exact hM x

/-- `ZPP^{P^A} = ZPP^A`. -/
theorem zpp_p_eq_zpp {A : Oracle} {E L : Language}
    (hE : InP A E) (hL : InZPP (oracleSum A E) L) : InZPP A L :=
  ⟨rp_p_eq_rp hE hL.1, corp_p_eq_corp hE hL.2⟩

/-- `NP^{P^A} = NP^A`. -/
theorem np_p_eq_np {A : Oracle} {E L : Language}
    (hE : InP A E) (hL : InNP (oracleSum A E) L) : InNP A L := by
  rcases hE with ⟨D, hD⟩
  rcases hL with ⟨M, hM⟩
  refine ⟨composeDetAuxMachine M D hD.1, fun x => ?_⟩
  rw [accProb_composeDetAuxMachine hD x]
  exact hM x

/-- Adaptive query-tree simulator that steps through a base `QueryTree` written against
`oracleSum A E`, answering each `j`-th auxiliary query `true :: w` via `sim j w` (starting at
step index `idx`). -/
def simAuxTree : Nat → QueryTree → (Nat → Word → QueryTree) → QueryTree
  | _, .ret b, _ => .ret b
  | idx, .query [] onFalse _, sim => simAuxTree (idx + 1) onFalse sim
  | idx, .query (false :: w) onFalse onTrue, sim =>
      .query w (simAuxTree (idx + 1) onFalse sim) (simAuxTree (idx + 1) onTrue sim)
  | idx, .query (true :: w) onFalse onTrue, sim =>
      QueryTree.seqTree (sim idx w) fun b =>
        if b then simAuxTree (idx + 1) onTrue sim else simAuxTree (idx + 1) onFalse sim

/-- Depth bound of `simAuxTree` when every simulated auxiliary sub-tree has depth `≤ D` (`1 ≤ D`). -/
theorem depth_simAuxTree_le {sim : Nat → Word → QueryTree} {D : Nat} (hD : 1 ≤ D) :
    ∀ (idx : Nat) (t : QueryTree),
      (∀ j w, w.length ≤ t.maxQueryLen → (sim j w).depth ≤ D) →
      (simAuxTree idx t sim).depth ≤ t.depth * D
  | _, .ret _, _ => by simp [simAuxTree, QueryTree.depth]
  | idx, .query [] onFalse onTrue, h => by
      have h1 := depth_simAuxTree_le hD (idx + 1) onFalse fun j w hw =>
        h j w (le_trans hw (le_trans (le_max_left _ _) (le_max_right _ _)))
      simp only [simAuxTree, QueryTree.depth, Nat.add_mul, Nat.one_mul]
      have hmax : onFalse.depth * D ≤ max onFalse.depth onTrue.depth * D :=
        Nat.mul_le_mul_right D (le_max_left _ _)
      omega
  | idx, .query (false :: w) onFalse onTrue, h => by
      have h1 := depth_simAuxTree_le hD (idx + 1) onFalse fun j u hu =>
        h j u (le_trans hu (le_trans (le_max_left _ _) (le_max_right _ _)))
      have h2 := depth_simAuxTree_le hD (idx + 1) onTrue fun j u hu =>
        h j u (le_trans hu (le_trans (le_max_right _ _) (le_max_right _ _)))
      simp only [simAuxTree, QueryTree.depth, Nat.add_mul, Nat.one_mul]
      have hmax : max (onFalse.depth * D) (onTrue.depth * D) ≤ max onFalse.depth onTrue.depth * D :=
        max_le (Nat.mul_le_mul_right D (le_max_left _ _))
          (Nat.mul_le_mul_right D (le_max_right _ _))
      omega
  | idx, .query (true :: w) onFalse onTrue, h => by
      have hw : (sim idx w).depth ≤ D := h idx w (by
        simp only [QueryTree.maxQueryLen, List.length_cons]
        omega)
      have h1 := depth_simAuxTree_le hD (idx + 1) onFalse fun j u hu =>
        h j u (le_trans hu (le_trans (le_max_left _ _) (le_max_right _ _)))
      have h2 := depth_simAuxTree_le hD (idx + 1) onTrue fun j u hu =>
        h j u (le_trans hu (le_trans (le_max_right _ _) (le_max_right _ _)))
      have hstep := QueryTree.depth_seqTree_le (sim idx w)
        (fun b => if b then simAuxTree (idx + 1) onTrue sim else simAuxTree (idx + 1) onFalse sim)
      simp only [simAuxTree, QueryTree.depth, Nat.add_mul, Nat.one_mul]
      simp only [Bool.false_eq_true, ↓reduceIte] at hstep
      have hmax : max (onFalse.depth * D) (onTrue.depth * D) ≤ max onFalse.depth onTrue.depth * D :=
        max_le (Nat.mul_le_mul_right D (le_max_left _ _))
          (Nat.mul_le_mul_right D (le_max_right _ _))
      omega

/-- Maximum query length bound of `simAuxTree`. -/
theorem maxQueryLen_simAuxTree_le {sim : Nat → Word → QueryTree} {L : Nat} :
    ∀ (idx : Nat) (t : QueryTree),
      t.maxQueryLen ≤ L →
      (∀ j w, w.length ≤ t.maxQueryLen → (sim j w).maxQueryLen ≤ L) →
      (simAuxTree idx t sim).maxQueryLen ≤ L
  | _, .ret _, _, _ => by simp [simAuxTree, QueryTree.maxQueryLen]
  | idx, .query [] onFalse onTrue, htL, h => by
      have h1 := maxQueryLen_simAuxTree_le (idx + 1) onFalse
        (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) htL)
        (fun j u hu => h j u (le_trans hu (le_trans (le_max_left _ _) (le_max_right _ _))))
      exact h1
  | idx, .query (false :: w) onFalse onTrue, htL, h => by
      have h1 := maxQueryLen_simAuxTree_le (idx + 1) onFalse
        (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) htL)
        (fun j u hu => h j u (le_trans hu (le_trans (le_max_left _ _) (le_max_right _ _))))
      have h2 := maxQueryLen_simAuxTree_le (idx + 1) onTrue
        (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) htL)
        (fun j u hu => h j u (le_trans hu (le_trans (le_max_right _ _) (le_max_right _ _))))
      simp only [simAuxTree, QueryTree.maxQueryLen, List.length_cons] at htL ⊢
      omega
  | idx, .query (true :: w) onFalse onTrue, htL, h => by
      have hw : (sim idx w).maxQueryLen ≤ L := h idx w (by
        simp only [QueryTree.maxQueryLen, List.length_cons]
        omega)
      have h1 := maxQueryLen_simAuxTree_le (idx + 1) onFalse
        (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) htL)
        (fun j u hu => h j u (le_trans hu (le_trans (le_max_left _ _) (le_max_right _ _))))
      have h2 := maxQueryLen_simAuxTree_le (idx + 1) onTrue
        (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) htL)
        (fun j u hu => h j u (le_trans hu (le_trans (le_max_right _ _) (le_max_right _ _))))
      have hstep := QueryTree.maxQueryLen_seqTree_le (sim idx w)
        (fun b => if b then simAuxTree (idx + 1) onTrue sim else simAuxTree (idx + 1) onFalse sim)
      simp only [simAuxTree]
      simp only [Bool.false_eq_true, ↓reduceIte] at hstep
      omega

/-- Exact trace-agreement theorem for `simAuxTree`: if along the true execution trace
`trace (oracleSum A E) t`, every `j`-th step that queries `true :: w` receives the true
answer `E w` from `sim (idx + j) w`, then `simAuxTree idx t sim` evaluates identically to `t`. -/
theorem eval_simAuxTree_eq_of_trace_correct (A E : Oracle) (sim : Nat → Word → QueryTree) :
    ∀ (idx : Nat) (t : QueryTree),
      (∀ (j : Nat) (hj : j < (t.trace (oracleSum A E)).length),
        match (t.trace (oracleSum A E))[j] with
        | true :: w => (sim (idx + j) w).eval A = E w
        | _ => True) →
      (simAuxTree idx t sim).eval A = t.eval (oracleSum A E)
  | _, .ret _, _ => rfl
  | idx, .query [] onFalse onTrue, h => by
      simp only [simAuxTree, QueryTree.eval, oracleSum, Bool.false_eq_true, ↓reduceIte]
      refine eval_simAuxTree_eq_of_trace_correct A E sim (idx + 1) onFalse fun j hj => ?_
      have h' := h (j + 1) (by
        simp only [QueryTree.trace, oracleSum, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega)
      simpa [QueryTree.trace, oracleSum, Nat.add_assoc, Nat.add_comm 1 j] using h'
  | idx, .query (false :: w) onFalse onTrue, h => by
      simp only [simAuxTree, QueryTree.eval, oracleSum]
      by_cases hAw : A w = true
      · simp only [hAw, ↓reduceIte]
        refine eval_simAuxTree_eq_of_trace_correct A E sim (idx + 1) onTrue fun j hj => ?_
        have h' := h (j + 1) (by
          simp only [QueryTree.trace, oracleSum, hAw, ↓reduceIte, List.length_cons]
          omega)
        simpa [QueryTree.trace, oracleSum, hAw, Nat.add_assoc, Nat.add_comm 1 j] using h'
      · have hAwF : A w = false := by cases hv : A w <;> simp [hv] at hAw ⊢
        simp only [hAwF, Bool.false_eq_true, ↓reduceIte]
        refine eval_simAuxTree_eq_of_trace_correct A E sim (idx + 1) onFalse fun j hj => ?_
        have h' := h (j + 1) (by
          simp only [QueryTree.trace, oracleSum, hAwF, Bool.false_eq_true, ↓reduceIte,
            List.length_cons]
          omega)
        simpa [QueryTree.trace, oracleSum, hAwF, Nat.add_assoc, Nat.add_comm 1 j] using h'
  | idx, .query (true :: w) onFalse onTrue, h => by
      have h0 : (sim idx w).eval A = E w := by
        have h' := h 0 (by simp [QueryTree.trace])
        simpa [QueryTree.trace] using h'
      simp only [simAuxTree, QueryTree.eval_seqTree, QueryTree.eval, oracleSum, h0]
      by_cases hEw : E w = true
      · simp only [hEw, ↓reduceIte]
        refine eval_simAuxTree_eq_of_trace_correct A E sim (idx + 1) onTrue fun j hj => ?_
        have h' := h (j + 1) (by
          simp only [QueryTree.trace, oracleSum, hEw, ↓reduceIte, List.length_cons]
          omega)
        simpa [QueryTree.trace, oracleSum, hEw, Nat.add_assoc, Nat.add_comm 1 j] using h'
      · have hEwF : E w = false := by cases hv : E w <;> simp [hv] at hEw ⊢
        simp only [hEwF, Bool.false_eq_true, ↓reduceIte]
        refine eval_simAuxTree_eq_of_trace_correct A E sim (idx + 1) onFalse fun j hj => ?_
        have h' := h (j + 1) (by
          simp only [QueryTree.trace, oracleSum, hEwF, Bool.false_eq_true, ↓reduceIte,
            List.length_cons]
          omega)
        simpa [QueryTree.trace, oracleSum, hEwF, Nat.add_assoc, Nat.add_comm 1 j] using h'

/-- Elementary bound `n ≤ 2 ^ n` for union bounds over `n` queries. -/
private theorem nat_le_two_pow (n : Nat) : n ≤ 2 ^ n :=
  le_of_lt Nat.lt_two_pow_self

/-- **Closure of `BPP^A` under Deterministic Turing Reductions (`P^{BPP^A} = BPP^A`):**
every language in `P^{BPP^A}` belongs to `BPP^A`. -/
theorem p_bpp_eq_bpp {A : Oracle} {L : Language} (h : InP_BPP A L) : InBPP A L := by
  rcases h with ⟨E, ⟨M, hM⟩, ⟨D, hDcoin, hDacc⟩⟩
  -- For input length `n`, every query of `D` has length `≤ Q n := D.timeBound n`.
  -- Amplify `M` with constant-in-`w` repetitions `k(n) = 6 * (Q n + 2)` so error on each query
  -- is at most `(1 / 2) ^ (Q n + 2)`.
  let Q : Nat → Nat := fun n => D.timeBound n
  let rep : Nat → Nat := fun n => 6 * (Q n + 2)
  let C : Nat → Nat := fun n => (2 * rep n + 1) * M.timeBound (Q n)
  -- Polynomial upper bounds for `Q`, `rep`, `C`, and `Q * C`.
  have hMcomp : ∀ n, M.timeBound (Q n) ≤
      polyBound (M.polyCoeff * (D.polyCoeff + 1) ^ M.polyExp) (M.polyExp * D.polyExp) n :=
    fun n => polyBound_comp_le M.polyCoeff M.polyExp D.polyCoeff D.polyExp n
  have h2rep : ∀ n, 2 * rep n + 1 ≤ polyBound (12 * D.polyCoeff + 25) D.polyExp n := by
    intro n
    have h1 : 1 ≤ (n + 1) ^ D.polyExp := Nat.one_le_pow _ _ (Nat.succ_pos n)
    dsimp only [rep, Q, ProbOracleMachine.timeBound]
    simp only [polyBound, Nat.add_mul]
    nlinarith
  let cC := (12 * D.polyCoeff + 25) * (M.polyCoeff * (D.polyCoeff + 1) ^ M.polyExp)
  let dC := D.polyExp + M.polyExp * D.polyExp
  have hC_le : ∀ n, C n ≤ polyBound cC dC n := by
    intro n
    calc
      C n = (2 * rep n + 1) * M.timeBound (Q n) := rfl
      _ ≤ polyBound (12 * D.polyCoeff + 25) D.polyExp n *
          polyBound (M.polyCoeff * (D.polyCoeff + 1) ^ M.polyExp) (M.polyExp * D.polyExp) n :=
        Nat.mul_le_mul (h2rep n) (hMcomp n)
      _ = polyBound cC dC n := polyBound_mul_eq _ _ _ _ _
  let cTot := D.polyCoeff * (cC + 1) + D.polyCoeff + cC
  let dTot := D.polyExp + dC
  -- Shared single-query simulation helper for `p_bpp_eq_bpp`.
  let simStep (n : Nat) (r : Fin (2 ^ (Q n * C n))) (j : Nat) (w : Word) : QueryTree :=
    if hj : j < Q n then
      if hw : w.length ≤ Q n then
        let blk := coinSlice (Q n) (C n) r ⟨j, hj⟩
        have hle : (2 * rep n + 1) * M.coinBound w.length ≤ C n :=
          Nat.mul_le_mul_left _ (le_trans (M.coinBound_le w.length) (polyBound_mono_n hw))
        (majorityAmplify M (rep n)).tree w (truncCoins hle blk)
      else QueryTree.ret false
    else QueryTree.ret false
  -- Construct the `BPP^A` machine simulating `D` with `Q n` independent `C n`-bit coin blocks.
  let simM : ProbOracleMachine := {
    polyCoeff := cTot
    polyExp := dTot
    coinBound := fun n => Q n * C n
    coinBound_le := fun n => by
      calc
        Q n * C n ≤ polyBound D.polyCoeff D.polyExp n * polyBound cC dC n :=
          Nat.mul_le_mul le_rfl (hC_le n)
        _ = polyBound (D.polyCoeff * cC) dTot n := polyBound_mul_eq _ _ _ _ _
        _ ≤ polyBound cTot dTot n := polyBound_mono_cd (by dsimp [cTot]; nlinarith) le_rfl
    tree := fun x r =>
      let n := x.length
      let baseTree := D.tree x ⟨0, by rw [hDcoin n]; exact Nat.zero_lt_one⟩
      simAuxTree 0 baseTree (simStep n r)
    depth_le := fun x r => by
      let n := x.length
      let B := C n + 1
      have hsim : ∀ j w, w.length ≤ (D.tree x ⟨0, by rw [hDcoin n]; exact Nat.zero_lt_one⟩).maxQueryLen →
          (simStep n r j w).depth ≤ B := by
        intro j w _
        dsimp only [simStep]
        split_ifs with hj hw
        · have hdep := (majorityAmplify M (rep n)).depth_le w (truncCoins
            (Nat.mul_le_mul_left _ (le_trans (M.coinBound_le w.length) (polyBound_mono_n hw)))
            (coinSlice (Q n) (C n) r ⟨j, hj⟩))
          have hmono := polyBound_mono_n (c := (2 * rep n + 1) * M.polyCoeff) (d := M.polyExp) hw
          have heq : polyBound ((2 * rep n + 1) * M.polyCoeff) M.polyExp (Q n) = C n := by
            simp [C, ProbOracleMachine.timeBound, polyBound, Nat.mul_assoc]
          exact le_trans hdep (le_trans hmono (by rw [heq]; exact Nat.le_succ _))
        · simp [QueryTree.depth]
        · simp [QueryTree.depth]
      have hd := depth_simAuxTree_le (D := B) (Nat.succ_pos _) 0
        (D.tree x ⟨0, by rw [hDcoin n]; exact Nat.zero_lt_one⟩) hsim
      have hB_le : B ≤ polyBound (cC + 1) dC n := by
        have h1 : 1 ≤ (n + 1) ^ dC := Nat.one_le_pow _ _ (Nat.succ_pos n)
        have hCn := hC_le n
        dsimp only [B]
        simp only [polyBound, Nat.add_mul, Nat.one_mul] at hCn ⊢
        omega
      calc
        (simAuxTree 0 _ _).depth
            ≤ (D.tree x ⟨0, by rw [hDcoin n]; exact Nat.zero_lt_one⟩).depth * B := hd
        _ ≤ Q n * polyBound (cC + 1) dC n := Nat.mul_le_mul (D.depth_le x _) hB_le
        _ = polyBound (D.polyCoeff * (cC + 1)) dTot n := polyBound_mul_eq _ _ _ _ _
        _ ≤ polyBound cTot dTot n := polyBound_mono_cd (by dsimp [cTot]; omega) le_rfl
    qlen_le := fun x r => by
      let n := x.length
      refine maxQueryLen_simAuxTree_le (L := polyBound cTot dTot n) 0
        (D.tree x ⟨0, by rw [hDcoin n]; exact Nat.zero_lt_one⟩) ?_ ?_
      · exact le_trans (D.qlen_le x _)
          (polyBound_mono_cd (by dsimp [cTot]; omega) (Nat.le_add_right _ _))
      · intro j w _
        dsimp only [simStep]
        split_ifs with hj hw
        · have hq := (majorityAmplify M (rep n)).qlen_le w (truncCoins
            (Nat.mul_le_mul_left _ (le_trans (M.coinBound_le w.length) (polyBound_mono_n hw)))
            (coinSlice (Q n) (C n) r ⟨j, hj⟩))
          have hmono := polyBound_mono_n (c := (2 * rep n + 1) * M.polyCoeff) (d := M.polyExp) hw
          have heq : polyBound ((2 * rep n + 1) * M.polyCoeff) M.polyExp (Q n) = C n := by
            simp [C, ProbOracleMachine.timeBound, polyBound, Nat.mul_assoc]
          exact le_trans hq (le_trans hmono (by
            rw [heq]
            exact le_trans (hC_le n)
              (polyBound_mono_cd (by dsimp [cTot]; omega) (Nat.le_add_left _ _))))
        · simp [QueryTree.maxQueryLen]
        · simp [QueryTree.maxQueryLen]
  }
  refine ⟨simM, fun x => ?_⟩
  let n := x.length
  let baseTree := D.tree x ⟨0, by rw [hDcoin n]; exact Nat.zero_lt_one⟩
  have hDeval : baseTree.eval (oracleSum A E) = L x := by
    have hacc := hDacc x
    cases hLx : L x with
    | true =>
        rw [hLx] at hacc; simp only [↓reduceIte] at hacc
        exact (accProb_eq_one_iff D (oracleSum A E) x).1 hacc _
    | false =>
        rw [hLx] at hacc; simp only [Bool.false_eq_true, ↓reduceIte] at hacc
        exact (accProb_eq_zero_iff D (oracleSum A E) x).1 hacc _
  let tr := baseTree.trace (oracleSum A E)
  have htr_le : tr.length ≤ Q n :=
    le_trans (QueryTree.trace_length_le_depth (oracleSum A E) baseTree) (D.depth_le x _)
  let errSet : Finset (Fin (2 ^ (Q n * C n))) :=
    Finset.univ.filter fun r => evalRun simM A x r ≠ L x
  let stepErr (j : Fin tr.length) : Finset (Fin (2 ^ (Q n * C n))) :=
    match tr[j.val] with
    | true :: w => Finset.univ.filter fun r => (simStep n r j.val w).eval A ≠ E w
    | _ => ∅
  have herr_sub : errSet ⊆ Finset.univ.biUnion stepErr := by
    intro r hr
    have hne : evalRun simM A x r ≠ L x := (Finset.mem_filter.mp hr).2
    by_contra hnot
    apply hne
    rw [← hDeval]
    refine eval_simAuxTree_eq_of_trace_correct A E (simStep n r) 0 baseTree fun j hj => ?_
    have hjnot : r ∉ stepErr ⟨j, hj⟩ := fun hm =>
      hnot (Finset.mem_biUnion.mpr ⟨⟨j, hj⟩, Finset.mem_univ _, hm⟩)
    cases hq : tr[j] with
    | nil => trivial
    | cons b w =>
        cases b with
        | false => trivial
        | true =>
            simp only [stepErr, hq, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hjnot
            simpa [Nat.zero_add] using hjnot
  have hstep_bound : ∀ j : Fin tr.length,
      ((stepErr j).card : ℚ) / (2 ^ (Q n * C n) : ℚ) ≤ (1 / 2 : ℚ) ^ (Q n + 2) := by
    intro j
    cases hq : tr[j.val] with
    | nil =>
        have hempty : stepErr j = ∅ := by simp [stepErr, hq]
        rw [hempty, Finset.card_empty]; simp
    | cons b w =>
        cases b with
        | false =>
            have hempty : stepErr j = ∅ := by simp [stepErr, hq]
            rw [hempty, Finset.card_empty]; simp
        | true =>
            have hjQ : j.val < Q n := lt_of_lt_of_le j.isLt htr_le
            have hmem : true :: w ∈ tr := by rw [← hq]; exact List.getElem_mem j.isLt
            have hwlen : w.length ≤ Q n := by
              have h1 := QueryTree.mem_trace_length_le (oracleSum A E) baseTree hmem
              have h2 := D.qlen_le x ⟨0, by rw [hDcoin n]; exact Nat.zero_lt_one⟩
              simp only [List.length_cons] at h1
              exact le_trans (Nat.le_of_succ_le h1) h2
            have hle : (majorityAmplify M (rep n)).coinBound w.length ≤ C n :=
              Nat.mul_le_mul_left _ (le_trans (M.coinBound_le w.length) (polyBound_mono_n hwlen))
            let Pblk : Fin (2 ^ C n) → Bool := fun blk =>
              decide (((majorityAmplify M (rep n)).tree w (truncCoins hle blk)).eval A ≠ E w)
            have hset_eq : (stepErr j).card =
                (Finset.univ.filter fun r : Fin (2 ^ (Q n * C n)) =>
                  Pblk (coinSlice (Q n) (C n) r ⟨j.val, hjQ⟩) = true).card := by
              congr 1
              ext r
              simp only [stepErr, hq, simStep, hjQ, hwlen, ↓reduceDIte, Pblk,
                Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
            rw [hset_eq, prob_coinSlice_single_block ⟨j.val, hjQ⟩ Pblk]
            have htrunc := prob_truncCoins hle
              (fun z : Fin (2 ^ (majorityAmplify M (rep n)).coinBound w.length) =>
                decide (((majorityAmplify M (rep n)).tree w z).eval A ≠ E w))
            have hPeq :
                ((Finset.univ.filter fun blk : Fin (2 ^ C n) => Pblk blk = true).card : ℚ) /
                  (2 ^ C n : ℚ) =
                ((Finset.univ.filter fun z : Fin (2 ^ (majorityAmplify M (rep n)).coinBound w.length) =>
                  decide (((majorityAmplify M (rep n)).tree w z).eval A ≠ E w) = true).card : ℚ) /
                  (2 ^ (majorityAmplify M (rep n)).coinBound w.length : ℚ) := htrunc
            rw [hPeq]
            have hamp := majorityAmplify_decidesBPP_error hM (Q n + 2) w
            cases hEw : E w with
            | true =>
                have hge := hamp.1 hEw
                have hcomp : accProb (complementMachine (majorityAmplify M (rep n))) A w ≤
                    (1 / 2 : ℚ) ^ (Q n + 2) := by
                  rw [accProb_complement]
                  change 1 - accProb (majorityAmplify M (6 * (Q n + 2))) A w ≤ _
                  linarith
                have hcard_same :
                    (Finset.univ.filter fun z : Fin (2 ^ (majorityAmplify M (rep n)).coinBound w.length) =>
                      decide (((majorityAmplify M (rep n)).tree w z).eval A ≠ true) = true).card =
                    accCount (complementMachine (majorityAmplify M (rep n))) A w := by
                  unfold accCount complementMachine evalRun
                  congr 1; ext z; simp [QueryTree.eval_notTree]
                rw [hcard_same]
                exact hcomp
            | false =>
                have hle_acc : accProb (majorityAmplify M (rep n)) A w ≤ (1 / 2 : ℚ) ^ (Q n + 2) :=
                  hamp.2 hEw
                have hcard_same :
                    (Finset.univ.filter fun z : Fin (2 ^ (majorityAmplify M (rep n)).coinBound w.length) =>
                      decide (((majorityAmplify M (rep n)).tree w z).eval A ≠ false) = true).card =
                    accCount (majorityAmplify M (rep n)) A w := by
                  unfold accCount evalRun
                  congr 1; ext z; simp
                rw [hcard_same]
                exact hle_acc
  have herr_prob :
      (errSet.card : ℚ) / (2 ^ (Q n * C n) : ℚ) ≤ 1 / 3 := by
    have hcard_le : errSet.card ≤ ∑ j : Fin tr.length, (stepErr j).card :=
      le_trans (Finset.card_le_card herr_sub) Finset.card_biUnion_le
    have hpos : (0 : ℚ) < (2 ^ (Q n * C n) : ℚ) := by positivity
    have hdiv_le :
        (errSet.card : ℚ) / (2 ^ (Q n * C n) : ℚ) ≤
        ∑ j : Fin tr.length, ((stepErr j).card : ℚ) / (2 ^ (Q n * C n) : ℚ) := by
      have hsum_div :
          (∑ j : Fin tr.length, ((stepErr j).card : ℚ)) / (2 ^ (Q n * C n) : ℚ) =
          ∑ j : Fin tr.length, ((stepErr j).card : ℚ) / (2 ^ (Q n * C n) : ℚ) := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        simp only [div_eq_mul_inv]
      rw [← hsum_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (le_of_lt hpos)
    have hsum_le :
        ∑ j : Fin tr.length, ((stepErr j).card : ℚ) / (2 ^ (Q n * C n) : ℚ) ≤
        (tr.length : ℚ) * (1 / 2 : ℚ) ^ (Q n + 2) := by
      calc
        ∑ j : Fin tr.length, ((stepErr j).card : ℚ) / (2 ^ (Q n * C n) : ℚ)
            ≤ ∑ _j : Fin tr.length, (1 / 2 : ℚ) ^ (Q n + 2) :=
          Finset.sum_le_sum fun j _ => hstep_bound j
        _ = (tr.length : ℚ) * (1 / 2 : ℚ) ^ (Q n + 2) := by simp
    have hq_le : (tr.length : ℚ) * (1 / 2 : ℚ) ^ (Q n + 2) ≤ 1 / 4 := by
      have htrQ : (tr.length : ℚ) ≤ (Q n : ℚ) := by exact_mod_cast htr_le
      have hQpow : (Q n : ℚ) ≤ (2 ^ Q n : ℚ) := by exact_mod_cast nat_le_two_pow (Q n)
      have hpow_alg : (2 ^ Q n : ℚ) * (1 / 2 : ℚ) ^ (Q n + 2) = 1 / 4 := by
        rw [pow_add, one_div, inv_pow]
        have hne : (2 ^ Q n : ℚ) ≠ 0 := by positivity
        field_simp [hne]
        norm_num
      have hnn : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ (Q n + 2) := by positivity
      calc
        (tr.length : ℚ) * (1 / 2 : ℚ) ^ (Q n + 2)
            ≤ (2 ^ Q n : ℚ) * (1 / 2 : ℚ) ^ (Q n + 2) :=
          mul_le_mul_of_nonneg_right (le_trans htrQ hQpow) hnn
        _ = 1 / 4 := hpow_alg
    linarith
  constructor
  · intro hx
    have hcomp : accProb (complementMachine simM) A x ≤ 1 / 3 := by
      have hcard_eq : accCount (complementMachine simM) A x = errSet.card := by
        unfold accCount complementMachine evalRun
        congr 1; ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, errSet, evalRun, hx,
          QueryTree.eval_notTree, Bool.not_eq_true', ne_eq, Bool.eq_false_iff]
      unfold accProb
      rw [hcard_eq]
      exact herr_prob
    rw [accProb_complement] at hcomp
    linarith
  · intro hx
    have hcard_eq : accCount simM A x = errSet.card := by
      unfold accCount evalRun
      congr 1; ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, errSet, evalRun, hx,
        ne_eq, Bool.not_eq_false]
    unfold accProb
    rw [hcard_eq]
    exact herr_prob

/-- Certified query simulator for a `ZPP^A` oracle `E`: at each `true :: w` query, runs an
`RP^A` machine `Mpos` and a `coRP^A` machine `Mneg`; branches `onTrue` if `Mpos` accepts,
`onFalse` if `Mneg` rejects, and aborts (`ret false`) otherwise. -/
def simZppAuxTree :
    Nat → QueryTree → (Nat → Word → QueryTree) → (Nat → Word → QueryTree) → QueryTree
  | _, .ret b, _, _ => .ret b
  | idx, .query [] onFalse _, sPos, sNeg => simZppAuxTree (idx + 1) onFalse sPos sNeg
  | idx, .query (false :: w) onFalse onTrue, sPos, sNeg =>
      .query w (simZppAuxTree (idx + 1) onFalse sPos sNeg)
        (simZppAuxTree (idx + 1) onTrue sPos sNeg)
  | idx, .query (true :: w) onFalse onTrue, sPos, sNeg =>
      QueryTree.seqTree (sPos idx w) fun bPos =>
        if bPos then simZppAuxTree (idx + 1) onTrue sPos sNeg
        else QueryTree.seqTree (sNeg idx w) fun bNeg =>
          if bNeg then .ret false else simZppAuxTree (idx + 1) onFalse sPos sNeg

/-- Depth bound of `simZppAuxTree` when every `sPos` and `sNeg` tree has depth `≤ D` (`1 ≤ D`). -/
theorem depth_simZppAuxTree_le {sPos sNeg : Nat → Word → QueryTree} {D : Nat} (hD : 1 ≤ D) :
    ∀ (idx : Nat) (t : QueryTree),
      (∀ j w, w.length ≤ t.maxQueryLen → (sPos j w).depth ≤ D ∧ (sNeg j w).depth ≤ D) →
      (simZppAuxTree idx t sPos sNeg).depth ≤ t.depth * (2 * D)
  | _, .ret _, _ => by simp [simZppAuxTree, QueryTree.depth]
  | idx, .query [] onFalse onTrue, h => by
      have h1 := depth_simZppAuxTree_le hD (idx + 1) onFalse fun j w hw =>
        h j w (le_trans hw (le_trans (le_max_left _ _) (le_max_right _ _)))
      simp only [simZppAuxTree, QueryTree.depth, Nat.add_mul, Nat.one_mul]
      have hmax : onFalse.depth * (2 * D) ≤ max onFalse.depth onTrue.depth * (2 * D) :=
        Nat.mul_le_mul_right _ (le_max_left _ _)
      omega
  | idx, .query (false :: w) onFalse onTrue, h => by
      have h1 := depth_simZppAuxTree_le hD (idx + 1) onFalse fun j u hu =>
        h j u (le_trans hu (le_trans (le_max_left _ _) (le_max_right _ _)))
      have h2 := depth_simZppAuxTree_le hD (idx + 1) onTrue fun j u hu =>
        h j u (le_trans hu (le_trans (le_max_right _ _) (le_max_right _ _)))
      simp only [simZppAuxTree, QueryTree.depth, Nat.add_mul, Nat.one_mul]
      have hmax : max (onFalse.depth * (2 * D)) (onTrue.depth * (2 * D)) ≤
          max onFalse.depth onTrue.depth * (2 * D) :=
        max_le (Nat.mul_le_mul_right _ (le_max_left _ _))
          (Nat.mul_le_mul_right _ (le_max_right _ _))
      omega
  | idx, .query (true :: w) onFalse onTrue, h => by
      have hw := h idx w (by
        simp only [QueryTree.maxQueryLen, List.length_cons]
        omega)
      have h1 := depth_simZppAuxTree_le hD (idx + 1) onFalse fun j u hu =>
        h j u (le_trans hu (le_trans (le_max_left _ _) (le_max_right _ _)))
      have h2 := depth_simZppAuxTree_le hD (idx + 1) onTrue fun j u hu =>
        h j u (le_trans hu (le_trans (le_max_right _ _) (le_max_right _ _)))
      have hstep1 := QueryTree.depth_seqTree_le (sPos idx w)
        (fun bPos => if bPos then simZppAuxTree (idx + 1) onTrue sPos sNeg
          else QueryTree.seqTree (sNeg idx w) fun bNeg =>
            if bNeg then .ret false else simZppAuxTree (idx + 1) onFalse sPos sNeg)
      have hstep2 := QueryTree.depth_seqTree_le (sNeg idx w)
        (fun bNeg => if bNeg then .ret false else simZppAuxTree (idx + 1) onFalse sPos sNeg)
      simp only [simZppAuxTree, QueryTree.depth, Nat.add_mul, Nat.one_mul]
      simp only [Bool.false_eq_true, ↓reduceIte, QueryTree.depth] at hstep1 hstep2
      have hmax : max (onFalse.depth * (2 * D)) (onTrue.depth * (2 * D)) ≤
          max onFalse.depth onTrue.depth * (2 * D) :=
        max_le (Nat.mul_le_mul_right _ (le_max_left _ _))
          (Nat.mul_le_mul_right _ (le_max_right _ _))
      omega

/-- Maximum query length bound of `simZppAuxTree`. -/
theorem maxQueryLen_simZppAuxTree_le {sPos sNeg : Nat → Word → QueryTree} {L : Nat} :
    ∀ (idx : Nat) (t : QueryTree),
      t.maxQueryLen ≤ L →
      (∀ j w, w.length ≤ t.maxQueryLen → (sPos j w).maxQueryLen ≤ L ∧ (sNeg j w).maxQueryLen ≤ L) →
      (simZppAuxTree idx t sPos sNeg).maxQueryLen ≤ L
  | _, .ret _, _, _ => by simp [simZppAuxTree, QueryTree.maxQueryLen]
  | idx, .query [] onFalse onTrue, htL, h =>
      maxQueryLen_simZppAuxTree_le (idx + 1) onFalse
        (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) htL)
        (fun j u hu => h j u (le_trans hu (le_trans (le_max_left _ _) (le_max_right _ _))))
  | idx, .query (false :: w) onFalse onTrue, htL, h => by
      have h1 := maxQueryLen_simZppAuxTree_le (idx + 1) onFalse
        (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) htL)
        (fun j u hu => h j u (le_trans hu (le_trans (le_max_left _ _) (le_max_right _ _))))
      have h2 := maxQueryLen_simZppAuxTree_le (idx + 1) onTrue
        (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) htL)
        (fun j u hu => h j u (le_trans hu (le_trans (le_max_right _ _) (le_max_right _ _))))
      simp only [simZppAuxTree, QueryTree.maxQueryLen, List.length_cons] at htL ⊢
      omega
  | idx, .query (true :: w) onFalse onTrue, htL, h => by
      have hw := h idx w (by
        simp only [QueryTree.maxQueryLen, List.length_cons]
        omega)
      have h1 := maxQueryLen_simZppAuxTree_le (idx + 1) onFalse
        (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) htL)
        (fun j u hu => h j u (le_trans hu (le_trans (le_max_left _ _) (le_max_right _ _))))
      have h2 := maxQueryLen_simZppAuxTree_le (idx + 1) onTrue
        (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) htL)
        (fun j u hu => h j u (le_trans hu (le_trans (le_max_right _ _) (le_max_right _ _))))
      have hstep1 := QueryTree.maxQueryLen_seqTree_le (sPos idx w)
        (fun bPos => if bPos then simZppAuxTree (idx + 1) onTrue sPos sNeg
          else QueryTree.seqTree (sNeg idx w) fun bNeg =>
            if bNeg then .ret false else simZppAuxTree (idx + 1) onFalse sPos sNeg)
      have hstep2 := QueryTree.maxQueryLen_seqTree_le (sNeg idx w)
        (fun bNeg => if bNeg then .ret false else simZppAuxTree (idx + 1) onFalse sPos sNeg)
      simp only [simZppAuxTree]
      simp only [Bool.false_eq_true, ↓reduceIte, QueryTree.maxQueryLen] at hstep1 hstep2
      omega

/-- Soundness of `simZppAuxTree`: when `sPos` has zero false positives (`sPos = true → E = true`)
and `sNeg` has zero false negatives (`sNeg = false → E = false`), any accepting evaluation of
`simZppAuxTree` certifies that `t` truly evaluates to `true` under `oracleSum A E`. -/
theorem eval_simZppAuxTree_sound (A E : Oracle) (sPos sNeg : Nat → Word → QueryTree)
    (hsPos : ∀ j w, (sPos j w).eval A = true → E w = true)
    (hsNeg : ∀ j w, (sNeg j w).eval A = false → E w = false) :
    ∀ (idx : Nat) (t : QueryTree),
      (simZppAuxTree idx t sPos sNeg).eval A = true → t.eval (oracleSum A E) = true
  | _, .ret b, h => h
  | idx, .query [] onFalse _, h => by
      simp only [QueryTree.eval, oracleSum, Bool.false_eq_true, ↓reduceIte]
      exact eval_simZppAuxTree_sound A E sPos sNeg hsPos hsNeg (idx + 1) onFalse h
  | idx, .query (false :: w) onFalse onTrue, h => by
      simp only [simZppAuxTree, QueryTree.eval, oracleSum] at h ⊢
      by_cases hAw : A w = true
      · simp only [hAw, ↓reduceIte] at h ⊢
        exact eval_simZppAuxTree_sound A E sPos sNeg hsPos hsNeg (idx + 1) onTrue h
      · have hAwF : A w = false := by cases hv : A w <;> simp [hv] at hAw ⊢
        simp only [hAwF, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact eval_simZppAuxTree_sound A E sPos sNeg hsPos hsNeg (idx + 1) onFalse h
  | idx, .query (true :: w) onFalse onTrue, h => by
      simp only [simZppAuxTree, QueryTree.eval_seqTree] at h
      cases hp : (sPos idx w).eval A with
      | true =>
          simp only [hp, ↓reduceIte] at h
          have hEw := hsPos idx w hp
          simp only [QueryTree.eval, oracleSum, hEw, ↓reduceIte]
          exact eval_simZppAuxTree_sound A E sPos sNeg hsPos hsNeg (idx + 1) onTrue h
      | false =>
          simp only [hp, Bool.false_eq_true, ↓reduceIte, QueryTree.eval_seqTree] at h
          cases hn : (sNeg idx w).eval A with
          | true =>
              simp only [hn, ↓reduceIte, QueryTree.eval] at h
              exact Bool.noConfusion h
          | false =>
              simp only [hn, Bool.false_eq_true, ↓reduceIte] at h
              have hEw := hsNeg idx w hn
              simp only [QueryTree.eval, oracleSum, hEw, Bool.false_eq_true, ↓reduceIte]
              exact eval_simZppAuxTree_sound A E sPos sNeg hsPos hsNeg (idx + 1) onFalse h

/-- Completeness of `simZppAuxTree` along a certified execution trace: if along
`t.trace (oracleSum A E)`, every `true :: w` step is certified (`sPos = true` when `E w = true`,
and `sPos = false ∧ sNeg = false` when `E w = false`), then `simZppAuxTree` matches `t.eval`. -/
theorem eval_simZppAuxTree_complete (A E : Oracle) (sPos sNeg : Nat → Word → QueryTree)
    (hsPos : ∀ j w, (sPos j w).eval A = true → E w = true) :
    ∀ (idx : Nat) (t : QueryTree),
      (∀ (j : Nat) (hj : j < (t.trace (oracleSum A E)).length),
        match (t.trace (oracleSum A E))[j] with
        | true :: w =>
            (E w = true → (sPos (idx + j) w).eval A = true) ∧
            (E w = false → (sNeg (idx + j) w).eval A = false)
        | _ => True) →
      (simZppAuxTree idx t sPos sNeg).eval A = t.eval (oracleSum A E)
  | _, .ret _, _ => rfl
  | idx, .query [] onFalse _, h => by
      simp only [simZppAuxTree, QueryTree.eval, oracleSum, Bool.false_eq_true, ↓reduceIte]
      refine eval_simZppAuxTree_complete A E sPos sNeg hsPos (idx + 1) onFalse fun j hj => ?_
      have h' := h (j + 1) (by
        simp only [QueryTree.trace, oracleSum, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega)
      simpa [QueryTree.trace, oracleSum, Nat.add_assoc, Nat.add_comm 1 j] using h'
  | idx, .query (false :: w) onFalse onTrue, h => by
      simp only [simZppAuxTree, QueryTree.eval, oracleSum]
      by_cases hAw : A w = true
      · simp only [hAw, ↓reduceIte]
        refine eval_simZppAuxTree_complete A E sPos sNeg hsPos (idx + 1) onTrue fun j hj => ?_
        have h' := h (j + 1) (by
          simp only [QueryTree.trace, oracleSum, hAw, ↓reduceIte, List.length_cons]
          omega)
        simpa [QueryTree.trace, oracleSum, hAw, Nat.add_assoc, Nat.add_comm 1 j] using h'
      · have hAwF : A w = false := by cases hv : A w <;> simp [hv] at hAw ⊢
        simp only [hAwF, Bool.false_eq_true, ↓reduceIte]
        refine eval_simZppAuxTree_complete A E sPos sNeg hsPos (idx + 1) onFalse fun j hj => ?_
        have h' := h (j + 1) (by
          simp only [QueryTree.trace, oracleSum, hAwF, Bool.false_eq_true, ↓reduceIte,
            List.length_cons]
          omega)
        simpa [QueryTree.trace, oracleSum, hAwF, Nat.add_assoc, Nat.add_comm 1 j] using h'
  | idx, .query (true :: w) onFalse onTrue, h => by
      have h0 :
          (E w = true → (sPos idx w).eval A = true) ∧
          (E w = false → (sNeg idx w).eval A = false) := by
        have h' := h 0 (by simp [QueryTree.trace])
        simpa [QueryTree.trace] using h'
      simp only [simZppAuxTree, QueryTree.eval_seqTree, QueryTree.eval, oracleSum]
      by_cases hEw : E w = true
      · have hp := h0.1 hEw
        simp only [hEw, hp, ↓reduceIte]
        refine eval_simZppAuxTree_complete A E sPos sNeg hsPos (idx + 1) onTrue fun j hj => ?_
        have h' := h (j + 1) (by
          simp only [QueryTree.trace, oracleSum, hEw, ↓reduceIte, List.length_cons]
          omega)
        simpa [QueryTree.trace, oracleSum, hEw, Nat.add_assoc, Nat.add_comm 1 j] using h'
      · have hEwF : E w = false := by cases hEv : E w <;> simp [hEv] at hEw ⊢
        have hp : (sPos idx w).eval A = false := by
          cases hsp : (sPos idx w).eval A with
          | false => rfl
          | true =>
              have ht := hsPos idx w hsp
              rw [hEwF] at ht
              exact Bool.noConfusion ht
        have hn := h0.2 hEwF
        simp only [hEwF, hp, hn, Bool.false_eq_true, ↓reduceIte, QueryTree.eval_seqTree]
        refine eval_simZppAuxTree_complete A E sPos sNeg hsPos (idx + 1) onFalse fun j hj => ?_
        have h' := h (j + 1) (by
          simp only [QueryTree.trace, oracleSum, hEwF, Bool.false_eq_true, ↓reduceIte,
            List.length_cons]
          omega)
        simpa [QueryTree.trace, oracleSum, hEwF, Nat.add_assoc, Nat.add_comm 1 j] using h'

/-- **`RP^{ZPP^A} = RP^A`:** an `RP` machine with a `ZPP^A` oracle can be simulated in `RP^A`
with zero false positives by certifying every oracle query with amplified `RP^A`/`coRP^A` runs. -/
theorem rp_zpp_eq_rp {A : Oracle} {E L : Language}
    (hE : InZPP A E) (hL : InRP (oracleSum A E) L) : InRP A L := by
  rcases hE with ⟨⟨Mp, hMp⟩, ⟨Mn, hMn⟩⟩
  rcases hL with ⟨M, hM⟩
  let Q : Nat → Nat := fun n => M.timeBound n
  let kAmp : Nat → Nat := fun n => Q n + 3
  let Cp : Nat → Nat := fun n => kAmp n * Mp.timeBound (Q n)
  let Cn : Nat → Nat := fun n => kAmp n * Mn.timeBound (Q n)
  let C : Nat → Nat := fun n => Cp n + Cn n
  have hk_le : ∀ n, kAmp n ≤ polyBound (M.polyCoeff + 3) M.polyExp n := by
    intro n
    have h1 : 1 ≤ (n + 1) ^ M.polyExp := Nat.one_le_pow _ _ (Nat.succ_pos n)
    dsimp only [kAmp, Q, ProbOracleMachine.timeBound]
    simp only [polyBound, Nat.add_mul]
    omega
  have hMp_comp : ∀ n, Mp.timeBound (Q n) ≤
      polyBound (Mp.polyCoeff * (M.polyCoeff + 1) ^ Mp.polyExp) (Mp.polyExp * M.polyExp) n :=
    fun n => polyBound_comp_le Mp.polyCoeff Mp.polyExp M.polyCoeff M.polyExp n
  have hMn_comp : ∀ n, Mn.timeBound (Q n) ≤
      polyBound (Mn.polyCoeff * (M.polyCoeff + 1) ^ Mn.polyExp) (Mn.polyExp * M.polyExp) n :=
    fun n => polyBound_comp_le Mn.polyCoeff Mn.polyExp M.polyCoeff M.polyExp n
  let cCp := (M.polyCoeff + 3) * (Mp.polyCoeff * (M.polyCoeff + 1) ^ Mp.polyExp)
  let dCp := M.polyExp + Mp.polyExp * M.polyExp
  let cCn := (M.polyCoeff + 3) * (Mn.polyCoeff * (M.polyCoeff + 1) ^ Mn.polyExp)
  let dCn := M.polyExp + Mn.polyExp * M.polyExp
  let cC := cCp + cCn
  let dC := max dCp dCn
  have hC_le : ∀ n, C n ≤ polyBound cC dC n := by
    intro n
    have h1 : Cp n ≤ polyBound cCp dCp n :=
      (Nat.mul_le_mul (hk_le n) (hMp_comp n)).trans (le_of_eq (polyBound_mul_eq _ _ _ _ _))
    have h2 : Cn n ≤ polyBound cCn dCn n :=
      (Nat.mul_le_mul (hk_le n) (hMn_comp n)).trans (le_of_eq (polyBound_mul_eq _ _ _ _ _))
    exact (Nat.add_le_add h1 h2).trans (polyBound_add_le cCp dCp cCn dCn n)
  let cTot := M.polyCoeff + M.polyCoeff * (2 * (cC + 1)) + cC
  let dTot := M.polyExp + dC
  -- Shared positive/negative certification helpers for `rp_zpp_eq_rp`.
  let simPos (n : Nat) (rSim : Fin (2 ^ (Q n * C n))) (j : Nat) (w : Word) : QueryTree :=
    if hj : j < Q n then
      if hw : w.length ≤ Q n then
        let blk := coinSlice (Q n) (C n) rSim ⟨j, hj⟩
        let bp := (unpairCoins (Cp n) (Cn n) blk).1
        have hle : kAmp n * Mp.coinBound w.length ≤ Cp n :=
          Nat.mul_le_mul_left _ (le_trans (Mp.coinBound_le w.length) (polyBound_mono_n hw))
        (orAmplify Mp (kAmp n)).tree w (truncCoins hle bp)
      else QueryTree.ret false
    else QueryTree.ret false
  let simNeg (n : Nat) (rSim : Fin (2 ^ (Q n * C n))) (j : Nat) (w : Word) : QueryTree :=
    if hj : j < Q n then
      if hw : w.length ≤ Q n then
        let blk := coinSlice (Q n) (C n) rSim ⟨j, hj⟩
        let bn := (unpairCoins (Cp n) (Cn n) blk).2
        have hle : kAmp n * Mn.coinBound w.length ≤ Cn n :=
          Nat.mul_le_mul_left _ (le_trans (Mn.coinBound_le w.length) (polyBound_mono_n hw))
        (andAmplify Mn (kAmp n)).tree w (truncCoins hle bn)
      else QueryTree.ret true
    else QueryTree.ret true
  -- Base machine `simM` uses `M.coinBound n + Q n * C n` coins and achieves `≥ 7/16` on YES, `0` on NO.
  let simM : ProbOracleMachine := {
    polyCoeff := cTot
    polyExp := dTot
    coinBound := fun n => M.coinBound n + Q n * C n
    coinBound_le := fun n => by
      have h1 : M.coinBound n ≤ polyBound M.polyCoeff dTot n :=
        le_trans (M.coinBound_le n) (polyBound_mono_cd le_rfl (Nat.le_add_right _ _))
      have h2 : Q n * C n ≤ polyBound (M.polyCoeff * cC) dTot n :=
        (Nat.mul_le_mul le_rfl (hC_le n)).trans (le_of_eq (polyBound_mul_eq _ _ _ _ _))
      have hsum := Nat.add_le_add h1 h2
      have hpoly : polyBound M.polyCoeff dTot n + polyBound (M.polyCoeff * cC) dTot n =
          polyBound (M.polyCoeff + M.polyCoeff * cC) dTot n := by
        simp [polyBound, Nat.add_mul]
      rw [hpoly] at hsum
      exact le_trans hsum (polyBound_mono_cd (by dsimp [cTot]; nlinarith) le_rfl)
    tree := fun x r =>
      let n := x.length
      let p := unpairCoins (M.coinBound n) (Q n * C n) r
      simZppAuxTree 0 (M.tree x p.1) (simPos n p.2) (simNeg n p.2)
    depth_le := fun x r => by
      let n := x.length
      let B := C n + 1
      let p := unpairCoins (M.coinBound n) (Q n * C n) r
      have hsim : ∀ j w, w.length ≤ (M.tree x p.1).maxQueryLen →
          (simPos n p.2 j w).depth ≤ B ∧ (simNeg n p.2 j w).depth ≤ B := by
        intro j w _
        constructor
        · dsimp only [simPos]
          split_ifs with hj hw
          · have hd := (orAmplify Mp (kAmp n)).depth_le w (truncCoins
              (Nat.mul_le_mul_left _ (le_trans (Mp.coinBound_le w.length) (polyBound_mono_n hw)))
              (unpairCoins (Cp n) (Cn n) (coinSlice (Q n) (C n) p.2 ⟨j, hj⟩)).1)
            have hm := polyBound_mono_n (c := kAmp n * Mp.polyCoeff) (d := Mp.polyExp) hw
            have heq : polyBound (kAmp n * Mp.polyCoeff) Mp.polyExp (Q n) = Cp n := by
              simp [Cp, ProbOracleMachine.timeBound, polyBound, Nat.mul_assoc]
            exact le_trans hd (le_trans hm (by rw [heq]; dsimp [B, C]; omega))
          · simp [QueryTree.depth]
          · simp [QueryTree.depth]
        · dsimp only [simNeg]
          split_ifs with hj hw
          · have hd := (andAmplify Mn (kAmp n)).depth_le w (truncCoins
              (Nat.mul_le_mul_left _ (le_trans (Mn.coinBound_le w.length) (polyBound_mono_n hw)))
              (unpairCoins (Cp n) (Cn n) (coinSlice (Q n) (C n) p.2 ⟨j, hj⟩)).2)
            have hm := polyBound_mono_n (c := kAmp n * Mn.polyCoeff) (d := Mn.polyExp) hw
            have heq : polyBound (kAmp n * Mn.polyCoeff) Mn.polyExp (Q n) = Cn n := by
              simp [Cn, ProbOracleMachine.timeBound, polyBound, Nat.mul_assoc]
            exact le_trans hd (le_trans hm (by rw [heq]; dsimp [B, C]; omega))
          · simp [QueryTree.depth]
          · simp [QueryTree.depth]
      have hd := depth_simZppAuxTree_le (D := B) (Nat.succ_pos _) 0 (M.tree x p.1) hsim
      have h2B : 2 * B ≤ polyBound (2 * (cC + 1)) dC n := by
        have h1 : 1 ≤ (n + 1) ^ dC := Nat.one_le_pow _ _ (Nat.succ_pos n)
        have hCn := hC_le n
        dsimp only [B]
        simp only [polyBound] at hCn ⊢
        nlinarith
      calc
        (simZppAuxTree 0 (M.tree x p.1) (simPos n p.2) (simNeg n p.2)).depth
            ≤ (M.tree x p.1).depth * (2 * B) := hd
        _ ≤ Q n * polyBound (2 * (cC + 1)) dC n := Nat.mul_le_mul (M.depth_le x _) h2B
        _ = polyBound (M.polyCoeff * (2 * (cC + 1))) dTot n := polyBound_mul_eq _ _ _ _ _
        _ ≤ polyBound cTot dTot n := polyBound_mono_cd (by dsimp [cTot]; omega) le_rfl
    qlen_le := fun x r => by
      let n := x.length
      let p := unpairCoins (M.coinBound n) (Q n * C n) r
      refine maxQueryLen_simZppAuxTree_le (L := polyBound cTot dTot n) 0 (M.tree x p.1) ?_ ?_
      · exact le_trans (M.qlen_le x _)
          (polyBound_mono_cd (by dsimp [cTot]; omega) (Nat.le_add_right _ _))
      · intro j w _
        constructor
        · dsimp only [simPos]
          split_ifs with hj hw
          · have hq := (orAmplify Mp (kAmp n)).qlen_le w (truncCoins
              (Nat.mul_le_mul_left _ (le_trans (Mp.coinBound_le w.length) (polyBound_mono_n hw)))
              (unpairCoins (Cp n) (Cn n) (coinSlice (Q n) (C n) p.2 ⟨j, hj⟩)).1)
            have hm := polyBound_mono_n (c := kAmp n * Mp.polyCoeff) (d := Mp.polyExp) hw
            have heq : polyBound (kAmp n * Mp.polyCoeff) Mp.polyExp (Q n) = Cp n := by
              simp [Cp, ProbOracleMachine.timeBound, polyBound, Nat.mul_assoc]
            exact le_trans hq (le_trans hm (by
              rw [heq]
              have hCp : Cp n ≤ C n := Nat.le_add_right _ _
              exact le_trans hCp (le_trans (hC_le n)
                (polyBound_mono_cd (by dsimp [cTot]; omega) (Nat.le_add_left _ _)))))
          · simp [QueryTree.maxQueryLen]
          · simp [QueryTree.maxQueryLen]
        · dsimp only [simNeg]
          split_ifs with hj hw
          · have hq := (andAmplify Mn (kAmp n)).qlen_le w (truncCoins
              (Nat.mul_le_mul_left _ (le_trans (Mn.coinBound_le w.length) (polyBound_mono_n hw)))
              (unpairCoins (Cp n) (Cn n) (coinSlice (Q n) (C n) p.2 ⟨j, hj⟩)).2)
            have hm := polyBound_mono_n (c := kAmp n * Mn.polyCoeff) (d := Mn.polyExp) hw
            have heq : polyBound (kAmp n * Mn.polyCoeff) Mn.polyExp (Q n) = Cn n := by
              simp [Cn, ProbOracleMachine.timeBound, polyBound, Nat.mul_assoc]
            exact le_trans hq (le_trans hm (by
              rw [heq]
              have hCn : Cn n ≤ C n := Nat.le_add_left _ _
              exact le_trans hCn (le_trans (hC_le n)
                (polyBound_mono_cd (by dsimp [cTot]; omega) (Nat.le_add_left _ _)))))
          · simp [QueryTree.maxQueryLen]
          · simp [QueryTree.maxQueryLen]
  }
  have hsimPos_sound : ∀ n rSim j w, (simPos n rSim j w).eval A = true → E w = true := by
    intro n rSim j w hpos
    dsimp only [simPos] at hpos
    split_ifs at hpos with hj hw
    · cases hEw : E w with
      | true => rfl
      | false =>
          exfalso
          have h0 := (orAmplify_decidesRP_error hMp (kAmp n) w).2 hEw
          have hfa := (accProb_eq_zero_iff (orAmplify Mp (kAmp n)) A w).1 h0
          have hcontra := (hfa _).symm.trans hpos
          exact Bool.noConfusion hcontra
    · simp [QueryTree.eval] at hpos
    · simp [QueryTree.eval] at hpos
  have hsimNeg_sound : ∀ n rSim j w, (simNeg n rSim j w).eval A = false → E w = false := by
    intro n rSim j w hneg
    dsimp only [simNeg] at hneg
    split_ifs at hneg with hj hw
    · cases hEw : E w with
      | false => rfl
      | true =>
          exfalso
          have h1 := (andAmplify_decidesCoRP_error hMn (kAmp n) w).1 hEw
          have htr := (accProb_eq_one_iff (andAmplify Mn (kAmp n)) A w).1 h1
          exact Bool.noConfusion ((htr _).symm.trans hneg)
    · simp [QueryTree.eval] at hneg
    · simp [QueryTree.eval] at hneg
  have hzero_fp : ∀ x, L x = false → accProb simM A x = 0 := by
    intro x hLx
    rw [accProb_eq_zero_iff]
    intro r
    cases hev : evalRun simM A x r with
    | false => rfl
    | true =>
        exfalso
        let n := x.length
        let p := unpairCoins (M.coinBound n) (Q n * C n) r
        have hsound : (M.tree x p.1).eval (oracleSum A E) = true :=
          eval_simZppAuxTree_sound A E (simPos n p.2) (simNeg n p.2)
            (hsimPos_sound n p.2) (hsimNeg_sound n p.2) 0 (M.tree x p.1) hev
        have hM0 := (accProb_eq_zero_iff M (oracleSum A E) x).1 ((hM x).2 hLx) p.1
        rw [evalRun, hsound] at hM0
        exact Bool.noConfusion hM0
  have hyes_ge : ∀ x, L x = true → (7 / 16 : ℚ) ≤ accProb simM A x := by
    intro x hLx
    let n := x.length
    let goodR0 : Finset (Fin (2 ^ M.coinBound n)) :=
      Finset.univ.filter fun r0 => evalRun M (oracleSum A E) x r0 = true
    have hgoodR0_prob : (1 / 2 : ℚ) ≤ (goodR0.card : ℚ) / (2 ^ M.coinBound n : ℚ) :=
      (hM x).1 hLx
    have hfiber : ∀ r0 ∈ goodR0,
        (7 / 8 : ℚ) ≤
          ((Finset.univ.filter fun rSim : Fin (2 ^ (Q n * C n)) =>
            evalRun simM A x (pairCoins (M.coinBound n) (Q n * C n) r0 rSim) = true).card : ℚ) /
            (2 ^ (Q n * C n) : ℚ) := by
      intro r0 hr0
      have hMtrue : (M.tree x r0).eval (oracleSum A E) = true := (Finset.mem_filter.mp hr0).2
      let tr := (M.tree x r0).trace (oracleSum A E)
      have htr_le : tr.length ≤ Q n :=
        le_trans (QueryTree.trace_length_le_depth (oracleSum A E) (M.tree x r0)) (M.depth_le x r0)
      let failSet : Finset (Fin (2 ^ (Q n * C n))) :=
        Finset.univ.filter fun rSim =>
          evalRun simM A x (pairCoins (M.coinBound n) (Q n * C n) r0 rSim) = false
      let stepFail (j : Fin tr.length) : Finset (Fin (2 ^ (Q n * C n))) :=
        match tr[j.val] with
        | true :: w =>
            Finset.univ.filter fun rSim =>
              if E w then (simPos n rSim j.val w).eval A = false
              else (simNeg n rSim j.val w).eval A = true
        | _ => ∅
      have hfail_sub : failSet ⊆ Finset.univ.biUnion stepFail := by
        intro rSim hrSim
        have hfa : evalRun simM A x (pairCoins (M.coinBound n) (Q n * C n) r0 rSim) = false :=
          (Finset.mem_filter.mp hrSim).2
        by_contra hnot
        have heq_true :
            evalRun simM A x (pairCoins (M.coinBound n) (Q n * C n) r0 rSim) = true := by
          rw [← hMtrue]
          have hunp : unpairCoins (M.coinBound n) (Q n * C n)
              (pairCoins (M.coinBound n) (Q n * C n) r0 rSim) = (r0, rSim) :=
            (pairCoinsEquiv (M.coinBound n) (Q n * C n)).right_inv (r0, rSim)
          unfold evalRun simM
          dsimp only
          rw [hunp]
          refine eval_simZppAuxTree_complete A E (simPos n rSim) (simNeg n rSim)
            (hsimPos_sound n rSim) 0 (M.tree x r0) fun j hj => ?_
          have hjnot : rSim ∉ stepFail ⟨j, hj⟩ := fun hm =>
            hnot (Finset.mem_biUnion.mpr ⟨⟨j, hj⟩, Finset.mem_univ _, hm⟩)
          cases hq : tr[j] with
          | nil => trivial
          | cons b w =>
              cases b with
              | false => trivial
              | true =>
                  simp only [stepFail, hq, Finset.mem_filter, Finset.mem_univ, true_and] at hjnot
                  constructor
                  · intro hEw
                    simp only [hEw, ↓reduceIte, Bool.not_eq_false] at hjnot
                    simpa [Nat.zero_add] using hjnot
                  · intro hEw
                    simp only [hEw, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true] at hjnot
                    simpa [Nat.zero_add] using hjnot
        rw [heq_true] at hfa
        exact Bool.noConfusion hfa
      have hstep_le : ∀ j : Fin tr.length,
          ((stepFail j).card : ℚ) / (2 ^ (Q n * C n) : ℚ) ≤ (1 / 2 : ℚ) ^ (Q n + 3) := by
        intro j
        cases hq : tr[j.val] with
        | nil =>
            have hempty : stepFail j = ∅ := by simp [stepFail, hq]
            rw [hempty, Finset.card_empty]; simp
        | cons b w =>
            cases b with
            | false =>
                have hempty : stepFail j = ∅ := by simp [stepFail, hq]
                rw [hempty, Finset.card_empty]; simp
            | true =>
                have hjQ : j.val < Q n := lt_of_lt_of_le j.isLt htr_le
                have hmem : true :: w ∈ tr := by rw [← hq]; exact List.getElem_mem j.isLt
                have hwlen : w.length ≤ Q n := by
                  have h1 := QueryTree.mem_trace_length_le (oracleSum A E) (M.tree x r0) hmem
                  have h2 := M.qlen_le x r0
                  simp only [List.length_cons] at h1
                  exact le_trans (Nat.le_of_succ_le h1) h2
                have hlep : (orAmplify Mp (kAmp n)).coinBound w.length ≤ Cp n :=
                  Nat.mul_le_mul_left _ (le_trans (Mp.coinBound_le w.length) (polyBound_mono_n hwlen))
                have hlen : (andAmplify Mn (kAmp n)).coinBound w.length ≤ Cn n :=
                  Nat.mul_le_mul_left _ (le_trans (Mn.coinBound_le w.length) (polyBound_mono_n hwlen))
                let Pblk : Fin (2 ^ C n) → Bool := fun blk =>
                  if E w then
                    !(((orAmplify Mp (kAmp n)).tree w
                      (truncCoins hlep (unpairCoins (Cp n) (Cn n) blk).1)).eval A)
                  else
                    ((andAmplify Mn (kAmp n)).tree w
                      (truncCoins hlen (unpairCoins (Cp n) (Cn n) blk).2)).eval A
                have hset_eq : (stepFail j).card =
                    (Finset.univ.filter fun rSim : Fin (2 ^ (Q n * C n)) =>
                      Pblk (coinSlice (Q n) (C n) rSim ⟨j.val, hjQ⟩) = true).card := by
                  congr 1
                  ext rSim
                  simp only [stepFail, hq, simPos, simNeg, hjQ, hwlen, ↓reduceDIte, Pblk,
                    Finset.mem_filter, Finset.mem_univ, true_and]
                  cases E w <;> simp
                rw [hset_eq, prob_coinSlice_single_block ⟨j.val, hjQ⟩ Pblk]
                let Sblk : Finset (Fin (2 ^ C n)) := Finset.univ.filter fun blk => Pblk blk = true
                change (Sblk.card : ℚ) / (2 ^ C n : ℚ) ≤ _
                cases hEw : E w with
                | true =>
                    let Sp : Finset (Fin (2 ^ Cp n)) := Finset.univ.filter fun bp =>
                      ((orAmplify Mp (kAmp n)).tree w (truncCoins hlep bp)).eval A = false
                    have hbij_p : Sblk.card = Sp.card * 2 ^ Cn n := by
                      have h1 : Sblk.card = (Sp ×ˢ (Finset.univ : Finset (Fin (2 ^ Cn n)))).card := by
                        refine Finset.card_bij (fun blk _ => unpairCoins (Cp n) (Cn n) blk) ?_ ?_ ?_
                        · intro blk hblk
                          rw [Finset.mem_product]
                          refine ⟨?_, Finset.mem_univ _⟩
                          simp only [Sblk, Pblk, hEw, ↓reduceIte, Bool.not_eq_true',
                            Finset.mem_filter, Finset.mem_univ, true_and] at hblk
                          simpa [Sp] using hblk
                        · intro b₁ _ b₂ _ heq
                          have h1 := congrArg (fun p : Fin (2 ^ Cp n) × Fin (2 ^ Cn n) =>
                            pairCoins (Cp n) (Cn n) p.1 p.2) heq
                          have hl1 : pairCoins (Cp n) (Cn n) (unpairCoins (Cp n) (Cn n) b₁).1
                              (unpairCoins (Cp n) (Cn n) b₁).2 = b₁ :=
                            (pairCoinsEquiv (Cp n) (Cn n)).left_inv b₁
                          have hl2 : pairCoins (Cp n) (Cn n) (unpairCoins (Cp n) (Cn n) b₂).1
                              (unpairCoins (Cp n) (Cn n) b₂).2 = b₂ :=
                            (pairCoinsEquiv (Cp n) (Cn n)).left_inv b₂
                          rwa [hl1, hl2] at h1
                        · intro p hp
                          rw [Finset.mem_product] at hp
                          have hright : unpairCoins (Cp n) (Cn n) (pairCoins (Cp n) (Cn n) p.1 p.2) = p :=
                            (pairCoinsEquiv (Cp n) (Cn n)).right_inv p
                          refine ⟨pairCoins (Cp n) (Cn n) p.1 p.2, ?_, hright⟩
                          have hp1 := (Finset.mem_filter.mp hp.1).2
                          simp only [Sblk, Pblk, hEw, ↓reduceIte, Bool.not_eq_true',
                            Finset.mem_filter, Finset.mem_univ, true_and, hright]
                          exact hp1
                      rw [h1, Finset.card_product, Finset.card_univ, Fintype.card_fin]
                    have hdiv_p : (Sblk.card : ℚ) / (2 ^ C n : ℚ) = (Sp.card : ℚ) / (2 ^ Cp n : ℚ) := by
                      rw [hbij_p, Nat.cast_mul]
                      have hpow : (2 ^ C n : ℚ) = (2 ^ Cp n : ℚ) * (2 ^ Cn n : ℚ) := by
                        dsimp [C]; rw [pow_add]
                      rw [hpow]
                      have hne : (2 ^ Cn n : ℚ) ≠ 0 := by positivity
                      push_cast
                      rw [mul_div_mul_right _ _ hne]
                    rw [hdiv_p]
                    have htrunc := prob_truncCoins hlep
                      (fun z : Fin (2 ^ (orAmplify Mp (kAmp n)).coinBound w.length) =>
                        !(((orAmplify Mp (kAmp n)).tree w z).eval A))
                    have hSp_eq :
                        (Sp.card : ℚ) / (2 ^ Cp n : ℚ) =
                        ((Finset.univ.filter fun z : Fin (2 ^ (orAmplify Mp (kAmp n)).coinBound w.length) =>
                          (!(((orAmplify Mp (kAmp n)).tree w z).eval A)) = true).card : ℚ) /
                          (2 ^ (orAmplify Mp (kAmp n)).coinBound w.length : ℚ) := by
                      have hset : Sp.card =
                          (Finset.univ.filter fun bp : Fin (2 ^ Cp n) =>
                            (!(((orAmplify Mp (kAmp n)).tree w (truncCoins hlep bp)).eval A)) = true).card := by
                        congr 1; ext bp; simp [Sp]
                      rw [hset]; exact htrunc
                    rw [hSp_eq]
                    have hamp := (orAmplify_decidesRP_error hMp (kAmp n) w).1 hEw
                    have hcomp : accProb (complementMachine (orAmplify Mp (kAmp n))) A w ≤
                        (1 / 2 : ℚ) ^ (kAmp n) := by
                      rw [accProb_complement]; linarith
                    have hcard_same :
                        (Finset.univ.filter fun z : Fin (2 ^ (orAmplify Mp (kAmp n)).coinBound w.length) =>
                          (!(((orAmplify Mp (kAmp n)).tree w z).eval A)) = true).card =
                        accCount (complementMachine (orAmplify Mp (kAmp n))) A w := by
                      unfold accCount complementMachine evalRun
                      congr 1; ext z; simp [QueryTree.eval_notTree]
                    rw [hcard_same]
                    exact hcomp
                | false =>
                    let Sn : Finset (Fin (2 ^ Cn n)) := Finset.univ.filter fun bn =>
                      ((andAmplify Mn (kAmp n)).tree w (truncCoins hlen bn)).eval A = true
                    have hbij_n : Sblk.card = 2 ^ Cp n * Sn.card := by
                      have h1 : Sblk.card = ((Finset.univ : Finset (Fin (2 ^ Cp n))) ×ˢ Sn).card := by
                        refine Finset.card_bij (fun blk _ => unpairCoins (Cp n) (Cn n) blk) ?_ ?_ ?_
                        · intro blk hblk
                          rw [Finset.mem_product]
                          refine ⟨Finset.mem_univ _, ?_⟩
                          simp only [Sblk, Pblk, hEw, Bool.false_eq_true, ↓reduceIte,
                            Finset.mem_filter, Finset.mem_univ, true_and] at hblk
                          simpa [Sn] using hblk
                        · intro b₁ _ b₂ _ heq
                          have h1 := congrArg (fun p : Fin (2 ^ Cp n) × Fin (2 ^ Cn n) =>
                            pairCoins (Cp n) (Cn n) p.1 p.2) heq
                          have hl1 : pairCoins (Cp n) (Cn n) (unpairCoins (Cp n) (Cn n) b₁).1
                              (unpairCoins (Cp n) (Cn n) b₁).2 = b₁ :=
                            (pairCoinsEquiv (Cp n) (Cn n)).left_inv b₁
                          have hl2 : pairCoins (Cp n) (Cn n) (unpairCoins (Cp n) (Cn n) b₂).1
                              (unpairCoins (Cp n) (Cn n) b₂).2 = b₂ :=
                            (pairCoinsEquiv (Cp n) (Cn n)).left_inv b₂
                          rwa [hl1, hl2] at h1
                        · intro p hp
                          rw [Finset.mem_product] at hp
                          have hright : unpairCoins (Cp n) (Cn n) (pairCoins (Cp n) (Cn n) p.1 p.2) = p :=
                            (pairCoinsEquiv (Cp n) (Cn n)).right_inv p
                          refine ⟨pairCoins (Cp n) (Cn n) p.1 p.2, ?_, hright⟩
                          have hp2 := (Finset.mem_filter.mp hp.2).2
                          simp only [Sblk, Pblk, hEw, Bool.false_eq_true, ↓reduceIte,
                            Finset.mem_filter, Finset.mem_univ, true_and, hright]
                          exact hp2
                      rw [h1, Finset.card_product, Finset.card_univ, Fintype.card_fin]
                    have hdiv_n : (Sblk.card : ℚ) / (2 ^ C n : ℚ) = (Sn.card : ℚ) / (2 ^ Cn n : ℚ) := by
                      rw [hbij_n, Nat.cast_mul]
                      have hpow : (2 ^ C n : ℚ) = (2 ^ Cp n : ℚ) * (2 ^ Cn n : ℚ) := by
                        dsimp [C]; rw [pow_add]
                      rw [hpow]
                      have hne : (2 ^ Cp n : ℚ) ≠ 0 := by positivity
                      push_cast
                      rw [mul_div_mul_left _ _ hne]
                    rw [hdiv_n]
                    have htrunc := prob_truncCoins hlen
                      (fun z : Fin (2 ^ (andAmplify Mn (kAmp n)).coinBound w.length) =>
                        ((andAmplify Mn (kAmp n)).tree w z).eval A)
                    change ((Finset.univ.filter fun bn : Fin (2 ^ Cn n) =>
                      ((andAmplify Mn (kAmp n)).tree w (truncCoins hlen bn)).eval A = true).card : ℚ) /
                      (2 ^ Cn n : ℚ) ≤ _
                    rw [htrunc]
                    have hamp := (andAmplify_decidesCoRP_error hMn (kAmp n) w).2 hEw
                    exact hamp
      have hfail_prob : (failSet.card : ℚ) / (2 ^ (Q n * C n) : ℚ) ≤ 1 / 8 := by
        have hcard_le : failSet.card ≤ ∑ j : Fin tr.length, (stepFail j).card :=
          le_trans (Finset.card_le_card hfail_sub) Finset.card_biUnion_le
        have hpos : (0 : ℚ) < (2 ^ (Q n * C n) : ℚ) := by positivity
        have hdiv_le :
            (failSet.card : ℚ) / (2 ^ (Q n * C n) : ℚ) ≤
            ∑ j : Fin tr.length, ((stepFail j).card : ℚ) / (2 ^ (Q n * C n) : ℚ) := by
          have hsum_div :
              (∑ j : Fin tr.length, ((stepFail j).card : ℚ)) / (2 ^ (Q n * C n) : ℚ) =
              ∑ j : Fin tr.length, ((stepFail j).card : ℚ) / (2 ^ (Q n * C n) : ℚ) := by
            rw [div_eq_mul_inv, Finset.sum_mul]
            simp only [div_eq_mul_inv]
          rw [← hsum_div]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (le_of_lt hpos)
        have hsum_le :
            ∑ j : Fin tr.length, ((stepFail j).card : ℚ) / (2 ^ (Q n * C n) : ℚ) ≤
            (tr.length : ℚ) * (1 / 2 : ℚ) ^ (Q n + 3) := by
          calc
            ∑ j : Fin tr.length, ((stepFail j).card : ℚ) / (2 ^ (Q n * C n) : ℚ)
                ≤ ∑ _j : Fin tr.length, (1 / 2 : ℚ) ^ (Q n + 3) :=
              Finset.sum_le_sum fun j _ => hstep_le j
            _ = (tr.length : ℚ) * (1 / 2 : ℚ) ^ (Q n + 3) := by simp
        have htrQ : (tr.length : ℚ) ≤ (Q n : ℚ) := by exact_mod_cast htr_le
        have hQpow : (Q n : ℚ) ≤ (2 ^ Q n : ℚ) := by exact_mod_cast nat_le_two_pow (Q n)
        have hpow_alg : (2 ^ Q n : ℚ) * (1 / 2 : ℚ) ^ (Q n + 3) = 1 / 8 := by
          rw [pow_add, one_div, inv_pow]
          have hne : (2 ^ Q n : ℚ) ≠ 0 := by positivity
          field_simp [hne]
          norm_num
        have hnn : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ (Q n + 3) := by positivity
        calc
          (failSet.card : ℚ) / (2 ^ (Q n * C n) : ℚ)
              ≤ (tr.length : ℚ) * (1 / 2 : ℚ) ^ (Q n + 3) := le_trans hdiv_le hsum_le
          _ ≤ (2 ^ Q n : ℚ) * (1 / 2 : ℚ) ^ (Q n + 3) :=
            mul_le_mul_of_nonneg_right (le_trans htrQ hQpow) hnn
          _ = 1 / 8 := hpow_alg
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (2 ^ (Q n * C n)))))
        (p := fun rSim => evalRun simM A x (pairCoins (M.coinBound n) (Q n * C n) r0 rSim) = true)
      have hneg_eq :
          (Finset.univ.filter fun rSim : Fin (2 ^ (Q n * C n)) =>
            ¬ evalRun simM A x (pairCoins (M.coinBound n) (Q n * C n) r0 rSim) = true) = failSet := by
        ext rSim; simp [failSet]
      rw [hneg_eq, Finset.card_univ, Fintype.card_fin] at hpart
      have hpartQ :
          ((Finset.univ.filter fun rSim : Fin (2 ^ (Q n * C n)) =>
            evalRun simM A x (pairCoins (M.coinBound n) (Q n * C n) r0 rSim) = true).card : ℚ) +
          (failSet.card : ℚ) = (2 ^ (Q n * C n) : ℚ) := by exact_mod_cast hpart
      have hpos : (0 : ℚ) < (2 ^ (Q n * C n) : ℚ) := by positivity
      have hsum1 :
          ((Finset.univ.filter fun rSim : Fin (2 ^ (Q n * C n)) =>
            evalRun simM A x (pairCoins (M.coinBound n) (Q n * C n) r0 rSim) = true).card : ℚ) /
            (2 ^ (Q n * C n) : ℚ) +
          (failSet.card : ℚ) / (2 ^ (Q n * C n) : ℚ) = 1 := by
        rw [← add_div, hpartQ, div_self (ne_of_gt hpos)]
      linarith
    -- Sum fiber lower bounds over all `r0 ∈ goodR0`.
    let goodPairs : Finset (Fin (2 ^ M.coinBound n) × Fin (2 ^ (Q n * C n))) :=
      Finset.univ.filter fun p =>
        evalRun simM A x (pairCoins (M.coinBound n) (Q n * C n) p.1 p.2) = true
    have hbij_tot : accCount simM A x = goodPairs.card := by
      unfold accCount
      refine Finset.card_bij (fun r _ => unpairCoins (M.coinBound n) (Q n * C n) r) ?_ ?_ ?_
      · intro r hr
        simp only [goodPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        have hl : pairCoins (M.coinBound n) (Q n * C n)
            (unpairCoins (M.coinBound n) (Q n * C n) r).1
            (unpairCoins (M.coinBound n) (Q n * C n) r).2 = r :=
          (pairCoinsEquiv (M.coinBound n) (Q n * C n)).left_inv r
        rwa [hl]
      · intro r₁ _ r₂ _ heq
        have h1 := congrArg (fun p : Fin (2 ^ M.coinBound n) × Fin (2 ^ (Q n * C n)) =>
          pairCoins (M.coinBound n) (Q n * C n) p.1 p.2) heq
        have hl1 : pairCoins (M.coinBound n) (Q n * C n)
            (unpairCoins (M.coinBound n) (Q n * C n) r₁).1
            (unpairCoins (M.coinBound n) (Q n * C n) r₁).2 = r₁ :=
          (pairCoinsEquiv (M.coinBound n) (Q n * C n)).left_inv r₁
        have hl2 : pairCoins (M.coinBound n) (Q n * C n)
            (unpairCoins (M.coinBound n) (Q n * C n) r₂).1
            (unpairCoins (M.coinBound n) (Q n * C n) r₂).2 = r₂ :=
          (pairCoinsEquiv (M.coinBound n) (Q n * C n)).left_inv r₂
        rwa [hl1, hl2] at h1
      · intro p hp
        refine ⟨pairCoins (M.coinBound n) (Q n * C n) p.1 p.2, ?_,
          (pairCoinsEquiv (M.coinBound n) (Q n * C n)).right_inv p⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
    have hsum_card :
        ∑ r0 ∈ goodR0,
          (Finset.univ.filter fun rSim : Fin (2 ^ (Q n * C n)) =>
            evalRun simM A x (pairCoins (M.coinBound n) (Q n * C n) r0 rSim) = true).card ≤
        goodPairs.card := by
      let imgSet := (goodR0.sigma fun r0 => Finset.univ.filter fun rSim : Fin (2 ^ (Q n * C n)) =>
        evalRun simM A x (pairCoins (M.coinBound n) (Q n * C n) r0 rSim) = true).image
        (fun s => (s.1, s.2))
      have hsub : imgSet ⊆ goodPairs := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨s, hs, rfl⟩
        rw [Finset.mem_sigma] at hs
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs.2).2⟩
      have hinj :
          imgSet.card =
          ∑ r0 ∈ goodR0,
            (Finset.univ.filter fun rSim : Fin (2 ^ (Q n * C n)) =>
              evalRun simM A x (pairCoins (M.coinBound n) (Q n * C n) r0 rSim) = true).card := by
        dsimp only [imgSet]
        rw [Finset.card_image_of_injective]
        · exact Finset.card_sigma _ _
        · intro a b hab
          cases a; cases b
          simp only [Prod.mk.injEq] at hab
          rcases hab with ⟨rfl, rfl⟩
          rfl
      rw [← hinj]
      exact Finset.card_le_card hsub
    have hsumQ :
        (goodR0.card : ℚ) * ((7 / 8 : ℚ) * (2 ^ (Q n * C n) : ℚ)) ≤ (accCount simM A x : ℚ) := by
      have hpos2 : (0 : ℚ) < (2 ^ (Q n * C n) : ℚ) := by positivity
      have h1 :
          ∑ _r0 ∈ goodR0, ((7 / 8 : ℚ) * (2 ^ (Q n * C n) : ℚ)) ≤
          ∑ r0 ∈ goodR0,
            ((Finset.univ.filter fun rSim : Fin (2 ^ (Q n * C n)) =>
              evalRun simM A x (pairCoins (M.coinBound n) (Q n * C n) r0 rSim) = true).card : ℚ) := by
        refine Finset.sum_le_sum fun r0 hr0 => ?_
        have hf := hfiber r0 hr0
        rw [le_div_iff₀ hpos2] at hf
        exact hf
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have h2 :
          ∑ r0 ∈ goodR0,
            ((Finset.univ.filter fun rSim : Fin (2 ^ (Q n * C n)) =>
              evalRun simM A x (pairCoins (M.coinBound n) (Q n * C n) r0 rSim) = true).card : ℚ) ≤
          (accCount simM A x : ℚ) := by
        rw [hbij_tot]
        exact_mod_cast hsum_card
      exact le_trans h1 h2
    have hpos1 : (0 : ℚ) < (2 ^ M.coinBound n : ℚ) := by positivity
    have hpos2 : (0 : ℚ) < (2 ^ (Q n * C n) : ℚ) := by positivity
    have hR0_mul : (1 / 2 : ℚ) * (2 ^ M.coinBound n : ℚ) ≤ (goodR0.card : ℚ) := by
      rwa [le_div_iff₀ hpos1] at hgoodR0_prob
    have hpow_tot : (2 ^ (M.coinBound n + Q n * C n) : ℚ) =
        (2 ^ M.coinBound n : ℚ) * (2 ^ (Q n * C n) : ℚ) := by
      rw [pow_add]
    unfold accProb
    change (accCount simM A x : ℚ) / (2 ^ (M.coinBound n + Q n * C n) : ℚ) ≥ 7 / 16
    rw [ge_iff_le, hpow_tot, le_div_iff₀ (mul_pos hpos1 hpos2)]
    have hnn : (0 : ℚ) ≤ (7 / 8 : ℚ) * (2 ^ (Q n * C n) : ℚ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hR0_mul hnn
    linarith
  -- Amplify `simM` by `orAmplify simM 2`: `1 - (9/16)^2 = 175/256 ≥ 1/2`.
  refine ⟨orAmplify simM 2, fun x => ?_⟩
  rw [orAmplify_accProb]
  constructor
  · intro hx
    have hge := hyes_ge x hx
    have hle1 := accProb_le_one simM A x
    have hsq : (1 - accProb simM A x) ^ 2 ≤ (9 / 16 : ℚ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    norm_num at hsq ⊢
    linarith
  · intro hx
    rw [hzero_fp x hx]
    norm_num

/-- `coRP^{ZPP^A} = coRP^A`. -/
theorem corp_zpp_eq_corp {A : Oracle} {E L : Language}
    (hE : InZPP A E) (hL : InCoRP (oracleSum A E) L) : InCoRP A L := by
  have hcompl : InRP (oracleSum A E) (fun x => !(L x)) :=
    (inRP_compl_iff_inCoRP (oracleSum A E) L).2 hL
  exact (inRP_compl_iff_inCoRP A L).1 (rp_zpp_eq_rp hE hcompl)

/-- `ZPP^{ZPP^A} = ZPP^A`. -/
theorem zpp_zpp_eq_zpp {A : Oracle} {E L : Language}
    (hE : InZPP A E) (hL : InZPP (oracleSum A E) L) : InZPP A L :=
  ⟨rp_zpp_eq_rp hE hL.1, corp_zpp_eq_corp hE hL.2⟩

/-- `P^{ZPP^A} = ZPP^A`. -/
theorem p_zpp_eq_zpp {A : Oracle} {E L : Language}
    (hE : InZPP A E) (hL : InP (oracleSum A E) L) : InZPP A L :=
  zpp_zpp_eq_zpp hE (inP_subset_inZPP hL)

/-! ## Section 2: Sipser–Lautemann Shift Oracles and Buhrman–Fortnow Relativizing Inclusions -/

/-- The shift-uncoveredness `PromiseRP^A` problem associated with a `ProbOracleMachine M`
and oracle `A`: on `pairWord x shiftBits` (with `shiftBits` encoding `k = slShiftCount(T)`
shifts of length `m = slAmpCoinLen(T)`), YES instances have at least half of `{0,1}^m`
uncovered, while NO instances cover all of `{0,1}^m`. -/
def slUncoveredPromise (M : ProbOracleMachine) (A : Oracle) : PromiseProblem where
  yes := fun w =>
    ∃ (x : Word) (shiftsFlat : Fin (2 ^ (slShiftCount (M.coinBound x.length) *
        slAmpCoinLen (M.coinBound x.length)))),
      w = pairWord x (bitsOfFin _ shiftsFlat) ∧
      (1 / 2 : ℚ) ≤
        ((Finset.univ.filter fun y : Fin (2 ^ slAmpCoinLen (M.coinBound x.length)) =>
          isCoveredAt (slAmpCoinLen (M.coinBound x.length)) (slShiftCount (M.coinBound x.length))
            (fun z => evalRun (slAmplifiedMachine M) A x (z.cast (by simp)))
            (coinSlice _ _ shiftsFlat) y = false).card : ℚ) /
          (2 ^ slAmpCoinLen (M.coinBound x.length) : ℚ)
  no := fun w =>
    ∃ (x : Word) (shiftsFlat : Fin (2 ^ (slShiftCount (M.coinBound x.length) *
        slAmpCoinLen (M.coinBound x.length)))),
      w = pairWord x (bitsOfFin _ shiftsFlat) ∧
      IsShiftCover (slAmpCoinLen (M.coinBound x.length)) (slShiftCount (M.coinBound x.length))
        (fun z => evalRun (slAmplifiedMachine M) A x (z.cast (by simp)))
        (coinSlice _ _ shiftsFlat)
  disjoint := by
    intro w ⟨⟨x₁, s₁, hw₁, hge⟩, ⟨x₂, s₂, hw₂, hcov⟩⟩
    have hpair := pairWord_injective (hw₁.symm.trans hw₂)
    rcases hpair with ⟨rfl, hbits⟩
    have hs : s₁ = s₂ := bitsOfFin_injective _ hbits
    subst hs
    have hempty :
        (Finset.univ.filter fun y : Fin (2 ^ slAmpCoinLen (M.coinBound x₁.length)) =>
          isCoveredAt (slAmpCoinLen (M.coinBound x₁.length)) (slShiftCount (M.coinBound x₁.length))
            (fun z => evalRun (slAmplifiedMachine M) A x₁ (z.cast (by simp)))
            (coinSlice _ _ s₁) y = false) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro y _
      have ht := (isCoveredAt_eq_true_iff
        (slAmpCoinLen (M.coinBound x₁.length)) (slShiftCount (M.coinBound x₁.length))
        (fun z => evalRun (slAmplifiedMachine M) A x₁ (z.cast (by simp)))
        (coinSlice _ _ s₁) y).2 (hcov y)
      simp [ht]
    rw [hempty, Finset.card_empty] at hge
    norm_num at hge

/-- Helper: if `decodePair w = some (x, sBits)` then `x.length ≤ w.length`. -/
private theorem decodePair_fst_length_le :
    ∀ (w x sBits : Word), decodePair w = some (x, sBits) → x.length ≤ w.length
  | [], _, _, h => by simp [decodePair] at h
  | [false], _, _, h => by simp [decodePair] at h
  | [true], _, _, h => by simp [decodePair] at h
  | false :: false :: _, _, _, h => by simp [decodePair] at h
  | false :: true :: rest, x, sBits, h => by
      simp only [decodePair, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩; simp
  | true :: b :: rest, x, sBits, h => by
      simp only [decodePair, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨u', v'⟩, hrec, heq⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      have hsub := decodePair_fst_length_le rest u' v' hrec
      simp only [List.length_cons] at hsub ⊢
      omega

/-- Exact verifier machine for `slUncoveredPromise M A` (and its `NP^A` language `slUncoveredNP M A`). -/
def slUncoveredVerifier (M : ProbOracleMachine) : ProbOracleMachine :=
  let Mamp := slAmplifiedMachine M
  let cTot := (13 * M.polyCoeff + 2) * Mamp.polyCoeff + Mamp.polyCoeff + 1
  let dTot := M.polyExp + Mamp.polyExp + 1
  { polyCoeff := cTot
    polyExp := dTot
    coinBound := fun n => n
    coinBound_le := fun n => by
      have h1 : n ≤ polyBound 1 1 n := id_le_polyBound n
      exact le_trans h1 (polyBound_mono_cd (by dsimp [cTot]; omega) (by dsimp [dTot]; omega))
    tree := fun w r =>
      match decodePair w with
      | none => QueryTree.ret false
      | some (x, sBits) =>
          let k := slShiftCount (M.coinBound x.length)
          let m := slAmpCoinLen (M.coinBound x.length)
          if hlen : sBits.length = k * m then
            if hmw : m ≤ w.length then
              let shiftsFlat : Fin (2 ^ (k * m)) := (finOfBits sBits).cast (by rw [hlen])
              let y : Fin (2 ^ m) := truncCoins hmw r
              (QueryTree.foldOrTree (List.ofFn fun i : Fin k =>
                Mamp.tree x ((xorFin m y (coinSlice k m shiftsFlat i)).cast
                  (by simp [Mamp, m])))).notTree
            else QueryTree.ret false
          else QueryTree.ret false
    depth_le := fun w r => by
      cases hdec : decodePair w with
      | none => simp [QueryTree.depth]
      | some p =>
          rcases p with ⟨x, sBits⟩
          dsimp only
          split_ifs with hlen hmw
          · simp only [QueryTree.depth_notTree]
            let k := slShiftCount (M.coinBound x.length)
            let m := slAmpCoinLen (M.coinBound x.length)
            have hxw : x.length ≤ w.length := decodePair_fst_length_le w x sBits hdec
            have hd := QueryTree.depth_foldOrTree_le (D := Mamp.timeBound x.length)
              (List.ofFn fun i : Fin k =>
                Mamp.tree x ((xorFin m (truncCoins hmw r)
                  (coinSlice k m ((finOfBits sBits).cast (by rw [hlen])) i)).cast
                    (by simp [Mamp, m]))) (by
                intro t ht
                rw [List.mem_ofFn] at ht
                rcases ht with ⟨i, rfl⟩
                exact Mamp.depth_le x _)
            simp only [List.length_ofFn, ProbOracleMachine.timeBound] at hd
            have hk : k ≤ polyBound (13 * M.polyCoeff + 2) M.polyExp w.length := by
              have hcb := le_trans (M.coinBound_le x.length) (polyBound_mono_n hxw)
              have h1 : 1 ≤ (w.length + 1) ^ M.polyExp := Nat.one_le_pow _ _ (Nat.succ_pos _)
              dsimp only [k, slShiftCount]
              unfold polyBound at hcb ⊢
              nlinarith
            have hmamp := polyBound_mono_n (c := Mamp.polyCoeff) (d := Mamp.polyExp) hxw
            refine le_trans hd ?_
            calc
              k * polyBound Mamp.polyCoeff Mamp.polyExp x.length
                  ≤ polyBound (13 * M.polyCoeff + 2) M.polyExp w.length *
                    polyBound Mamp.polyCoeff Mamp.polyExp w.length := Nat.mul_le_mul hk hmamp
              _ = polyBound ((13 * M.polyCoeff + 2) * Mamp.polyCoeff)
                    (M.polyExp + Mamp.polyExp) w.length := polyBound_mul_eq _ _ _ _ _
              _ ≤ polyBound cTot dTot w.length :=
                polyBound_mono_cd (by dsimp [cTot]; omega) (by dsimp [dTot]; omega)
          · simp [QueryTree.depth]
          · simp [QueryTree.depth]
    qlen_le := fun w r => by
      cases hdec : decodePair w with
      | none => simp [QueryTree.maxQueryLen]
      | some p =>
          rcases p with ⟨x, sBits⟩
          dsimp only
          split_ifs with hlen hmw
          · simp only [QueryTree.maxQueryLen_notTree]
            let k := slShiftCount (M.coinBound x.length)
            let m := slAmpCoinLen (M.coinBound x.length)
            have hxw : x.length ≤ w.length := decodePair_fst_length_le w x sBits hdec
            have hq := QueryTree.maxQueryLen_foldOrTree_le (L := Mamp.timeBound x.length)
              (List.ofFn fun i : Fin k =>
                Mamp.tree x ((xorFin m (truncCoins hmw r)
                  (coinSlice k m ((finOfBits sBits).cast (by rw [hlen])) i)).cast
                    (by simp [Mamp, m]))) (by
                intro t ht
                rw [List.mem_ofFn] at ht
                rcases ht with ⟨i, rfl⟩
                exact Mamp.qlen_le x _)
            exact le_trans hq (le_trans (polyBound_mono_n hxw)
              (polyBound_mono_cd (by dsimp [cTot]; omega) (by dsimp [dTot]; omega)))
          · simp [QueryTree.maxQueryLen]
          · simp [QueryTree.maxQueryLen]
  }

/-- Exact acceptance probability of `slUncoveredVerifier M` on a well-formed shift query
`pairWord x (bitsOfFin _ shiftsFlat)` equals the fraction of uncovered `y ∈ {0,1}^m`. -/
theorem accProb_slUncoveredVerifier (M : ProbOracleMachine) (A : Oracle) (x : Word)
    (shiftsFlat : Fin (2 ^ (slShiftCount (M.coinBound x.length) *
      slAmpCoinLen (M.coinBound x.length)))) :
    accProb (slUncoveredVerifier M) A (pairWord x (bitsOfFin _ shiftsFlat)) =
      ((Finset.univ.filter fun y : Fin (2 ^ slAmpCoinLen (M.coinBound x.length)) =>
        isCoveredAt (slAmpCoinLen (M.coinBound x.length)) (slShiftCount (M.coinBound x.length))
          (fun z => evalRun (slAmplifiedMachine M) A x (z.cast (by simp)))
          (coinSlice _ _ shiftsFlat) y = false).card : ℚ) /
        (2 ^ slAmpCoinLen (M.coinBound x.length) : ℚ) := by
  let k := slShiftCount (M.coinBound x.length)
  let m := slAmpCoinLen (M.coinBound x.length)
  let w := pairWord x (bitsOfFin (k * m) shiftsFlat)
  have hmw : m ≤ w.length := by
    have hk2 : 2 ≤ k := by dsimp [k, slShiftCount]; omega
    have hkm : m ≤ k * m := Nat.le_mul_of_pos_left m (by omega)
    dsimp [w]
    rw [pairWord_length, bitsOfFin_length]
    omega
  have hlen : (bitsOfFin (k * m) shiftsFlat).length = k * m := bitsOfFin_length _ _
  have hfin : ((finOfBits (bitsOfFin (k * m) shiftsFlat)).cast (by rw [hlen])) = shiftsFlat := by
    ext; simp [finOfBits]
  let P : Fin (2 ^ m) → Bool := fun y =>
    !(isCoveredAt m k (fun z => evalRun (slAmplifiedMachine M) A x (z.cast (by simp [m])))
      (coinSlice k m shiftsFlat) y)
  have hprob := prob_truncCoins hmw P
  have hev : ∀ r : Fin (2 ^ w.length),
      evalRun (slUncoveredVerifier M) A w r = P (truncCoins hmw r) := by
    intro r
    dsimp only [evalRun, slUncoveredVerifier, w, P]
    rw [decodePair_pairWord]
    dsimp only
    split_ifs with h1
    · rw [QueryTree.eval_notTree, QueryTree.eval_foldOrTree]
      congr 1
      simp only [isCoveredAt, List.ofFn_eq_map, List.any_map]
      congr 1
      ext i
      dsimp only [Function.comp_apply, evalRun]
      have hfin' : (finOfBits (bitsOfFin (k * m) shiftsFlat)).cast (by rw [h1]) = shiftsFlat := hfin
      rw [hfin']
    · exact absurd hlen h1
  have heq_pred :
      (Finset.univ.filter fun r : Fin (2 ^ (slUncoveredVerifier M).coinBound w.length) =>
        evalRun (slUncoveredVerifier M) A w r = true).card =
      (Finset.univ.filter fun r : Fin (2 ^ w.length) => P (truncCoins hmw r) = true).card := by
    refine Finset.card_bij (fun r _ => (r.cast rfl : Fin (2 ^ w.length)))
      (fun r hr => ?_) (fun _ _ _ _ h => Fin.ext (congrArg Fin.val h))
      (fun r hr => ⟨(r.cast rfl : Fin (2 ^ (slUncoveredVerifier M).coinBound w.length)), ?_, by ext; rfl⟩)
    · rw [Finset.mem_filter] at hr ⊢
      exact ⟨Finset.mem_univ _, (hev (r.cast rfl)).symm.trans hr.2⟩
    · rw [Finset.mem_filter] at hr ⊢
      exact ⟨Finset.mem_univ _, (hev r).trans hr.2⟩
  unfold accProb accCount
  change ((Finset.univ.filter fun r : Fin (2 ^ (slUncoveredVerifier M).coinBound w.length) =>
    evalRun (slUncoveredVerifier M) A w r = true).card : ℚ) / (2 ^ w.length : ℚ) = _
  rw [heq_pred, hprob]
  dsimp only [k, m]
  congr 3
  ext y
  simp [P, k, m]

/-- `slUncoveredPromise M A` belongs unconditionally to `PromiseRP^A`. -/
theorem slUncoveredPromise_inPromiseRP (M : ProbOracleMachine) (A : Oracle) :
    InPromiseRP A (slUncoveredPromise M A) := by
  refine ⟨slUncoveredVerifier M, ?_, ?_⟩
  · rintro w ⟨x, shiftsFlat, rfl, hge⟩
    rw [accProb_slUncoveredVerifier]
    exact hge
  · rintro w ⟨x, shiftsFlat, rfl, hcov⟩
    rw [accProb_slUncoveredVerifier]
    have hempty :
        (Finset.univ.filter fun y : Fin (2 ^ slAmpCoinLen (M.coinBound x.length)) =>
          isCoveredAt (slAmpCoinLen (M.coinBound x.length)) (slShiftCount (M.coinBound x.length))
            (fun z => evalRun (slAmplifiedMachine M) A x (z.cast (by simp)))
            (coinSlice _ _ shiftsFlat) y = false) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro y _
      have ht := (isCoveredAt_eq_true_iff
        (slAmpCoinLen (M.coinBound x.length)) (slShiftCount (M.coinBound x.length))
        (fun z => evalRun (slAmplifiedMachine M) A x (z.cast (by simp)))
        (coinSlice _ _ shiftsFlat) y).2 (hcov y)
      simp [ht]
    rw [hempty, Finset.card_empty]
    simp

/-- The `NP^A` language of shift tuples failing to cover `{0,1}^m` for `M` under `A`. -/
def slUncoveredNP (M : ProbOracleMachine) (A : Oracle) : Language :=
  fun w => decide (0 < accCount (slUncoveredVerifier M) A w)

/-- `slUncoveredNP M A` belongs unconditionally to `NP^A`. -/
theorem slUncoveredNP_inNP (M : ProbOracleMachine) (A : Oracle) :
    InNP A (slUncoveredNP M A) := by
  refine ⟨slUncoveredVerifier M, fun w => ?_⟩
  unfold slUncoveredNP accProb
  have hpos : (0 : ℚ) < (2 ^ (slUncoveredVerifier M).coinBound w.length : ℚ) := by positivity
  rw [decide_eq_true_eq, div_pos_iff_of_pos_right hpos, Nat.cast_pos]

/-- Every `slUncoveredNP M A` oracle is in particular a valid separator for `slUncoveredPromise M A`. -/
theorem slUncoveredNP_solves_promise (M : ProbOracleMachine) (A : Oracle) :
    SolvesPromise (slUncoveredNP M A) (slUncoveredPromise M A) := by
  have hprp : DecidesPromiseRP (slUncoveredVerifier M) A (slUncoveredPromise M A) := by
    refine ⟨?_, ?_⟩
    · rintro w ⟨x, s, rfl, hge⟩; rw [accProb_slUncoveredVerifier]; exact hge
    · rintro w ⟨x, s, rfl, hcov⟩
      rw [accProb_slUncoveredVerifier]
      have hempty :
          (Finset.univ.filter fun y : Fin (2 ^ slAmpCoinLen (M.coinBound x.length)) =>
            isCoveredAt (slAmpCoinLen (M.coinBound x.length)) (slShiftCount (M.coinBound x.length))
              (fun z => evalRun (slAmplifiedMachine M) A x (z.cast (by simp)))
              (coinSlice _ _ s) y = false) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro y _
        have ht := (isCoveredAt_eq_true_iff
          (slAmpCoinLen (M.coinBound x.length)) (slShiftCount (M.coinBound x.length))
          (fun z => evalRun (slAmplifiedMachine M) A x (z.cast (by simp)))
          (coinSlice _ _ s) y).2 (hcov y)
        simp [ht]
      rw [hempty, Finset.card_empty]; simp
  constructor
  · intro w hw
    have hge := hprp.1 w hw
    have hpos : 0 < accProb (slUncoveredVerifier M) A w := by linarith
    unfold accProb at hpos
    have hden : (0 : ℚ) < (2 ^ (slUncoveredVerifier M).coinBound w.length : ℚ) := by positivity
    rw [div_pos_iff_of_pos_right hden, Nat.cast_pos] at hpos
    simp [slUncoveredNP, hpos]
  · intro w hw
    have h0 := hprp.2 w hw
    unfold accProb at h0
    have hne : (2 ^ (slUncoveredVerifier M).coinBound w.length : ℚ) ≠ 0 := by positivity
    rw [div_eq_zero_iff] at h0
    have hc0 : accCount (slUncoveredVerifier M) A w = 0 := by
      rcases h0 with h | h
      · exact_mod_cast h
      · exact absurd h hne
    simp [slUncoveredNP, hc0]

/-- The single-query shift-sampling `RP` machine: given `x`, samples `k = slShiftCount(T)`
uniform `m`-bit shifts, queries auxiliary oracle `true :: pairWord x shiftBits`, and negates. -/
def slShiftSamplerMachine (M : ProbOracleMachine) : ProbOracleMachine :=
  let Mamp := slAmplifiedMachine M
  let kFn : Nat → Nat := fun n => slShiftCount (M.coinBound n)
  let mFn : Nat → Nat := fun n => slAmpCoinLen (M.coinBound n)
  let cKm := (13 * M.polyCoeff + 2) * Mamp.polyCoeff
  let dKm := M.polyExp + Mamp.polyExp
  let cTot := cKm + 5
  let dTot := dKm + 1
  { polyCoeff := cTot
    polyExp := dTot
    coinBound := fun n => kFn n * mFn n
    coinBound_le := fun n => by
      have hk : kFn n ≤ polyBound (13 * M.polyCoeff + 2) M.polyExp n := by
        have hcb := M.coinBound_le n
        have h1 : 1 ≤ (n + 1) ^ M.polyExp := Nat.one_le_pow _ _ (Nat.succ_pos n)
        dsimp only [kFn, slShiftCount]; unfold polyBound at hcb ⊢; nlinarith
      have hm : mFn n ≤ polyBound Mamp.polyCoeff Mamp.polyExp n := by
        show slAmpCoinLen (M.coinBound n) ≤ _
        rw [← slAmplifiedMachine_coinBound M n]
        exact Mamp.coinBound_le n
      calc
        kFn n * mFn n ≤ polyBound (13 * M.polyCoeff + 2) M.polyExp n *
            polyBound Mamp.polyCoeff Mamp.polyExp n := Nat.mul_le_mul hk hm
        _ = polyBound cKm dKm n := polyBound_mul_eq _ _ _ _ _
        _ ≤ polyBound cTot dTot n :=
          polyBound_mono_cd (by dsimp [cTot]; omega) (by dsimp [dTot]; omega)
    tree := fun x shiftsFlat =>
      QueryTree.query (true :: pairWord x (bitsOfFin (kFn x.length * mFn x.length) shiftsFlat))
        (QueryTree.ret true) (QueryTree.ret false)
    depth_le := fun x _ => by
      simp only [QueryTree.depth]
      exact le_trans (const_le_polyBound 1 dTot x.length)
        (polyBound_mono_cd (by dsimp [cTot]; omega) le_rfl)
    qlen_le := fun x shiftsFlat => by
      simp only [QueryTree.maxQueryLen, List.length_cons, pairWord_length, bitsOfFin_length,
        Nat.max_self, Nat.max_zero]
      have hk : kFn x.length ≤ polyBound (13 * M.polyCoeff + 2) M.polyExp x.length := by
        have hcb := M.coinBound_le x.length
        have h1 : 1 ≤ (x.length + 1) ^ M.polyExp := Nat.one_le_pow _ _ (Nat.succ_pos _)
        dsimp only [kFn, slShiftCount]; unfold polyBound at hcb ⊢; nlinarith
      have hm : mFn x.length ≤ polyBound Mamp.polyCoeff Mamp.polyExp x.length := by
        show slAmpCoinLen (M.coinBound x.length) ≤ _
        rw [← slAmplifiedMachine_coinBound M x.length]
        exact Mamp.coinBound_le x.length
      have hkm : kFn x.length * mFn x.length ≤ polyBound cKm dTot x.length := by
        calc
          kFn x.length * mFn x.length
              ≤ polyBound (13 * M.polyCoeff + 2) M.polyExp x.length *
                polyBound Mamp.polyCoeff Mamp.polyExp x.length := Nat.mul_le_mul hk hm
          _ = polyBound cKm dKm x.length := polyBound_mul_eq _ _ _ _ _
          _ ≤ polyBound cKm dTot x.length := polyBound_mono_cd le_rfl (by dsimp [dTot]; omega)
      have h2x : 2 * x.length + 3 ≤ polyBound 5 dTot x.length := by
        have h1 : x.length + 1 ≤ (x.length + 1) ^ dTot := by
          have hd : 1 ≤ dTot := by dsimp [dTot]; omega
          calc
            x.length + 1 = (x.length + 1) ^ 1 := (Nat.pow_one _).symm
            _ ≤ (x.length + 1) ^ dTot := Nat.pow_le_pow_right (Nat.succ_pos _) hd
        unfold polyBound
        omega
      have hsum := Nat.add_le_add h2x hkm
      have hpoly : polyBound 5 dTot x.length + polyBound cKm dTot x.length =
          polyBound cTot dTot x.length := by
        simp [polyBound, cTot, Nat.add_mul, Nat.add_comm]
      omega
  }

/-- For EVERY oracle `O` separating `slUncoveredPromise M A`, `slShiftSamplerMachine M` decides
`L` in `RP^{A ⊕ O}` whenever `M` decides `L` in `BPP^A`. -/
theorem slShiftSampler_decidesRP {M : ProbOracleMachine} {A O : Oracle} {L : Language}
    (hM : DecidesBPP M A L) (hO : SolvesPromise O (slUncoveredPromise M A)) :
    DecidesRP (slShiftSamplerMachine M) (oracleSum A O) L := by
  intro x
  let k := slShiftCount (M.coinBound x.length)
  let m := slAmpCoinLen (M.coinBound x.length)
  let S : Fin (2 ^ m) → Bool := fun z => evalRun (slAmplifiedMachine M) A x (z.cast (by simp [m]))
  have hpar := sl_params_valid (M.coinBound x.length)
  have hsl := sipser_lautemann_shift_cover m k (slErrorExp (M.coinBound x.length)) S hpar.1 hpar.2
  have herr := slAmplifiedMachine_error hM x
  constructor
  · intro hx
    have hcov_prob := (hsl.1 (herr.1 hx)).1
    let coverSet : Finset (Fin k → Fin (2 ^ m)) :=
      Finset.univ.filter fun shifts => ∀ y : Fin (2 ^ m), isCoveredAt m k S shifts y = true
    -- Every covering shift tuple causes `O` to return `false`, hence `slShiftSamplerMachine` accepts.
    have hcard_ge : coverSet.card ≤ accCount (slShiftSamplerMachine M) (oracleSum A O) x := by
      unfold accCount
      refine Finset.card_le_card_of_injOn
        (fun shifts => ((joinCoins k m shifts).cast rfl :
          Fin (2 ^ (slShiftSamplerMachine M).coinBound x.length))) ?_ ?_
      · intro shifts hsh
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        dsimp only [evalRun, slShiftSamplerMachine, QueryTree.eval, oracleSum]
        have hno : (slUncoveredPromise M A).no (pairWord x (bitsOfFin (k * m) (joinCoins k m shifts))) := by
          refine ⟨x, joinCoins k m shifts, rfl, fun y => ?_⟩
          have hy := (Finset.mem_filter.mp hsh).2 y
          have hcov := (isCoveredAt_eq_true_iff m k S shifts y).1 hy
          rcases hcov with ⟨i, hi⟩
          refine ⟨i, ?_⟩
          rw [coinSlice_joinCoins]
          exact hi
        have hOf : O (pairWord x (bitsOfFin (k * m) (joinCoins k m shifts))) = false := hO.2 _ hno
        change (if O (pairWord x (bitsOfFin (k * m) (joinCoins k m shifts))) = true then false else true) = true
        rw [hOf]; rfl
      · intro s₁ _ s₂ _ heq
        funext i
        have heq' : joinCoins k m s₁ = joinCoins k m s₂ := Fin.ext (congrArg Fin.val heq)
        have := congrArg (fun r => coinSlice k m r i) heq'
        simpa [coinSlice_joinCoins] using this
    have hpow : (2 ^ (k * m) : ℚ) = (2 ^ m : ℚ) ^ k := by
      rw [Nat.mul_comm, pow_mul]
    have hpos : (0 : ℚ) < (2 ^ (k * m) : ℚ) := by positivity
    unfold accProb
    change (1 / 2 : ℚ) ≤
      (accCount (slShiftSamplerMachine M) (oracleSum A O) x : ℚ) / (2 ^ (k * m) : ℚ)
    calc
      (1 / 2 : ℚ) ≤ (coverSet.card : ℚ) / (2 ^ m : ℚ) ^ k := hcov_prob
      _ = (coverSet.card : ℚ) / (2 ^ (k * m) : ℚ) := by rw [hpow]
      _ ≤ (accCount (slShiftSamplerMachine M) (oracleSum A O) x : ℚ) / (2 ^ (k * m) : ℚ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcard_ge) (le_of_lt hpos)
  · intro hx
    rw [accProb_eq_zero_iff]
    intro shiftsFlat
    simp only [evalRun, slShiftSamplerMachine, QueryTree.eval, oracleSum]
    have hyes : (slUncoveredPromise M A).yes (pairWord x (bitsOfFin (k * m) shiftsFlat)) :=
      ⟨x, shiftsFlat, rfl, (hsl.2 (herr.2 hx) (coinSlice k m shiftsFlat)).1⟩
    have hOt : O (pairWord x (bitsOfFin (k * m) shiftsFlat)) = true := hO.1 _ hyes
    change (if O (pairWord x (bitsOfFin (k * m) shiftsFlat)) = true then false else true) = false
    rw [hOt]; rfl

/-- **Buhrman–Fortnow (1999) Relativizing Inclusion (`BPP^A ⊆ RP^{PromiseRP^A}`):**
two-sided error reduces unconditionally to one-sided error with a single query to a
`PromiseRP^A` oracle. -/
theorem bf99_bpp_subset_rp_promise_rp {A : Oracle} {L : Language} (h : InBPP A L) :
    InRP_PromiseRP A L := by
  rcases h with ⟨M, hM⟩
  exact ⟨slUncoveredPromise M A, slUncoveredPromise_inPromiseRP M A,
    slShiftSamplerMachine M, fun _ hO => slShiftSampler_decidesRP hM hO⟩

/-- **Dual Relativizing Inclusion (`BPP^A ⊆ coRP^{PromiseRP^A}`):**
by complement closure of `BPP^A`, every `BPP^A` language also lies in `coRP^{PromiseRP^A}`. -/
theorem bf99_bpp_subset_corp_promise_rp {A : Oracle} {L : Language} (h : InBPP A L) :
    InCoRP_PromiseRP A L := by
  rcases bf99_bpp_subset_rp_promise_rp (inBPP_compl h) with ⟨P, hP, M, hM⟩
  refine ⟨P, hP, complementMachine M, fun O hO => ?_⟩
  intro x
  rw [accProb_complement]
  have hMx := hM O hO x
  constructor
  · intro hx
    have h0 := hMx.2 (by simp [hx])
    linarith
  · intro hx
    have hge := hMx.1 (by simp [hx])
    linarith

/-- **Zero-Error Promise-Oracle Inclusion (`BPP^A ⊆ ZPP^{PromiseRP^A}`):**
combining both one-sided inclusions yields `BPP^A ⊆ RP^{PromiseRP^A} ∩ coRP^{PromiseRP^A}`. -/
theorem bf99_bpp_subset_zpp_promise_rp {A : Oracle} {L : Language} (h : InBPP A L) :
    InZPP_PromiseRP A L :=
  ⟨bf99_bpp_subset_rp_promise_rp h, bf99_bpp_subset_corp_promise_rp h⟩

/-- Tagged disjoint union of two `NP^A` languages stays in `NP^A`. -/
theorem inNP_oracleSum {A : Oracle} {E₁ E₂ : Language}
    (h₁ : InNP A E₁) (h₂ : InNP A E₂) : InNP A (oracleSum E₁ E₂) := by
  rcases h₁ with ⟨M₁, hM₁⟩
  rcases h₂ with ⟨M₂, hM₂⟩
  let cTot := M₁.polyCoeff + M₂.polyCoeff
  let dTot := max M₁.polyExp M₂.polyExp
  let Msum : ProbOracleMachine := {
    polyCoeff := cTot
    polyExp := dTot
    coinBound := fun n => polyBound cTot dTot n
    coinBound_le := fun _ => le_rfl
    tree := fun w r =>
      match w with
      | [] => QueryTree.ret false
      | false :: u =>
          have hle : M₁.coinBound u.length ≤ polyBound cTot dTot (u.length + 1) :=
            le_trans (M₁.coinBound_le u.length)
              (le_trans (polyBound_mono_n (Nat.le_succ u.length))
                (polyBound_mono_cd (by dsimp [cTot]; omega) (le_max_left _ _)))
          M₁.tree u (truncCoins hle r)
      | true :: u =>
          have hle : M₂.coinBound u.length ≤ polyBound cTot dTot (u.length + 1) :=
            le_trans (M₂.coinBound_le u.length)
              (le_trans (polyBound_mono_n (Nat.le_succ u.length))
                (polyBound_mono_cd (by dsimp [cTot]; omega) (le_max_right _ _)))
          M₂.tree u (truncCoins hle r)
    depth_le := fun w r => by
      cases w with
      | nil => simp [QueryTree.depth]
      | cons b u =>
          cases b with
          | false =>
              exact le_trans (M₁.depth_le u _)
                (le_trans (polyBound_mono_n (Nat.le_succ u.length))
                  (polyBound_mono_cd (by dsimp [cTot]; omega) (le_max_left _ _)))
          | true =>
              exact le_trans (M₂.depth_le u _)
                (le_trans (polyBound_mono_n (Nat.le_succ u.length))
                  (polyBound_mono_cd (by dsimp [cTot]; omega) (le_max_right _ _)))
    qlen_le := fun w r => by
      cases w with
      | nil => simp [QueryTree.maxQueryLen]
      | cons b u =>
          cases b with
          | false =>
              exact le_trans (M₁.qlen_le u _)
                (le_trans (polyBound_mono_n (Nat.le_succ u.length))
                  (polyBound_mono_cd (by dsimp [cTot]; omega) (le_max_left _ _)))
          | true =>
              exact le_trans (M₂.qlen_le u _)
                (le_trans (polyBound_mono_n (Nat.le_succ u.length))
                  (polyBound_mono_cd (by dsimp [cTot]; omega) (le_max_right _ _)))
  }
  refine ⟨Msum, fun w => ?_⟩
  cases w with
  | nil =>
      simp only [oracleSum, Bool.false_eq_true, false_iff]
      have h0 : accProb Msum A [] = 0 := by
        rw [accProb_eq_zero_iff]
        intro r; rfl
      linarith
  | cons b u =>
      cases b with
      | false =>
          have hle : M₁.coinBound u.length ≤ polyBound cTot dTot (u.length + 1) :=
            le_trans (M₁.coinBound_le u.length)
              (le_trans (polyBound_mono_n (Nat.le_succ u.length))
                (polyBound_mono_cd (by dsimp [cTot]; omega) (le_max_left _ _)))
          have hprob : accProb Msum A (false :: u) = accProb M₁ A u := by
            unfold accProb accCount evalRun
            exact prob_truncCoins hle (fun s => evalRun M₁ A u s)
          rw [oracleSum, hprob]
          exact hM₁ u
      | true =>
          have hle : M₂.coinBound u.length ≤ polyBound cTot dTot (u.length + 1) :=
            le_trans (M₂.coinBound_le u.length)
              (le_trans (polyBound_mono_n (Nat.le_succ u.length))
                (polyBound_mono_cd (by dsimp [cTot]; omega) (le_max_right _ _)))
          have hprob : accProb Msum A (true :: u) = accProb M₂ A u := by
            unfold accProb accCount evalRun
            exact prob_truncCoins hle (fun s => evalRun M₂ A u s)
          rw [oracleSum, hprob]
          exact hM₂ u

/-- Re-tag auxiliary queries `true :: w` to `true :: (tag :: w)` while keeping base queries `false :: w`. -/
def retagAuxMachine (M : ProbOracleMachine) (tag : Bool) : ProbOracleMachine where
  polyCoeff := M.polyCoeff + 1
  polyExp := M.polyExp
  coinBound := M.coinBound
  coinBound_le := fun n =>
    le_trans (M.coinBound_le n) (polyBound_mono_cd (Nat.le_succ _) le_rfl)
  tree := fun x r =>
    (M.tree x r).mapQuery fun
      | [] => []
      | false :: w => false :: w
      | true :: w => true :: tag :: w
  depth_le := fun x r => by
    simp only [QueryTree.depth_mapQuery]
    exact le_trans (M.depth_le x r) (polyBound_mono_cd (Nat.le_succ _) le_rfl)
  qlen_le := fun x r => by
    have h1 := QueryTree.maxQueryLen_mapQuery_le
      (f := fun q => match q with | [] => [] | false :: w => false :: w | true :: w => true :: tag :: w)
      (δ := 1) (fun w => by cases w with | nil => simp | cons b u => cases b <;> simp) (M.tree x r)
    have h2 := M.qlen_le x r
    have h3 : 1 ≤ (x.length + 1) ^ M.polyExp := Nat.one_le_pow _ _ (Nat.succ_pos _)
    simp only [polyBound, Nat.add_mul, Nat.one_mul] at h2 ⊢
    omega

/-- Evaluation invariance of `retagAuxMachine` against a tagged sum of two auxiliary oracles. -/
theorem accProb_retagAuxMachine (M : ProbOracleMachine) (tag : Bool) (A E₀ E₁ : Oracle) (x : Word) :
    accProb (retagAuxMachine M tag) (oracleSum A (oracleSum E₀ E₁)) x =
      accProb M (oracleSum A (if tag then E₁ else E₀)) x := by
  unfold accProb accCount retagAuxMachine evalRun
  congr 3
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, QueryTree.eval_mapQuery]
  have hfun :
      (fun q => oracleSum A (oracleSum E₀ E₁)
        (match q with | [] => [] | false :: w => false :: w | true :: w => true :: tag :: w)) =
      oracleSum A (if tag then E₁ else E₀) := by
    funext q
    cases q with
    | nil => rfl
    | cons b w =>
        cases b with
        | false => rfl
        | true => cases tag <;> rfl
  rw [hfun]

/-- **Buhrman–Fortnow / Gács–Lautemann Zero-Error Shift Search (`BPP^A ⊆ ZPP^{NP^A}`):**
every `BPP^A` language is decided with zero error using a single `NP^A` oracle testing
whether randomly sampled XOR shifts cover the amplified acceptance set (and its complement). -/
theorem bf99_bpp_subset_zpp_np {A : Oracle} {L : Language} (h : InBPP A L) :
    InZPP_NP A L := by
  rcases h with ⟨M, hM⟩
  let M' := complementMachine M
  have hM' : DecidesBPP M' A (fun x => !(L x)) := by
    intro x
    rw [accProb_complement]
    constructor
    · intro hx
      have hf : L x = false := by cases hL : L x <;> simp [hL] at hx ⊢
      have hle := (hM x).2 hf; linarith
    · intro hx
      have ht : L x = true := by cases hL : L x <;> simp [hL] at hx ⊢
      have hge := (hM x).1 ht; linarith
  let E₀ := slUncoveredNP M A
  let E₁ := slUncoveredNP M' A
  let E := oracleSum E₀ E₁
  refine ⟨E, inNP_oracleSum (slUncoveredNP_inNP M A) (slUncoveredNP_inNP M' A), ?_, ?_⟩
  · -- `InRP (oracleSum A E) L` via `retagAuxMachine (slShiftSamplerMachine M) false`.
    refine ⟨retagAuxMachine (slShiftSamplerMachine M) false, fun x => ?_⟩
    rw [accProb_retagAuxMachine]
    simpa [E₀] using slShiftSampler_decidesRP hM (slUncoveredNP_solves_promise M A) x
  · -- `InCoRP (oracleSum A E) L` via `complementMachine (retagAuxMachine (slShiftSamplerMachine M') true)`.
    refine ⟨complementMachine (retagAuxMachine (slShiftSamplerMachine M') true), fun x => ?_⟩
    rw [accProb_complement, accProb_retagAuxMachine]
    simp only [↓reduceIte]
    have hdec := slShiftSampler_decidesRP hM' (slUncoveredNP_solves_promise M' A) x
    constructor
    · intro hx
      have h0 := hdec.2 (by simp [hx])
      dsimp only [E₁] at *
      linarith
    · intro hx
      have hge := hdec.1 (by simp [hx])
      dsimp only [E₁] at *
      linarith

/-- **`P^{BPP^A} ⊆ ZPP^{NP^A}`:** immediate from `P^{BPP^A} = BPP^A` and `BPP^A ⊆ ZPP^{NP^A}`. -/
theorem bf99_p_bpp_subset_zpp_np {A : Oracle} {L : Language} (h : InP_BPP A L) :
    InZPP_NP A L :=
  bf99_bpp_subset_zpp_np (p_bpp_eq_bpp h)

/-- Tagged disjoint union of two `PromiseRP^A` promise problems stays in `PromiseRP^A`. -/
def promiseSum (P₀ P₁ : PromiseProblem) : PromiseProblem where
  yes := fun w => match w with | false :: u => P₀.yes u | true :: u => P₁.yes u | [] => False
  no := fun w => match w with | false :: u => P₀.no u | true :: u => P₁.no u | [] => True
  disjoint := by
    intro w ⟨hy, hn⟩
    cases w with
    | nil => exact hy
    | cons b u => cases b with
      | false => exact P₀.disjoint u ⟨hy, hn⟩
      | true => exact P₁.disjoint u ⟨hy, hn⟩

/-- `promiseSum` preserves membership in `PromiseRP^A`. -/
theorem inPromiseRP_promiseSum {A : Oracle} {P₀ P₁ : PromiseProblem}
    (h₀ : InPromiseRP A P₀) (h₁ : InPromiseRP A P₁) :
    InPromiseRP A (promiseSum P₀ P₁) := by
  rcases h₀ with ⟨M₀, hM₀⟩
  rcases h₁ with ⟨M₁, hM₁⟩
  let cTot := M₀.polyCoeff + M₁.polyCoeff
  let dTot := max M₀.polyExp M₁.polyExp
  let Msum : ProbOracleMachine := {
    polyCoeff := cTot
    polyExp := dTot
    coinBound := fun n => polyBound cTot dTot n
    coinBound_le := fun _ => le_rfl
    tree := fun w r =>
      match w with
      | [] => QueryTree.ret false
      | false :: u =>
          have hle : M₀.coinBound u.length ≤ polyBound cTot dTot (u.length + 1) :=
            le_trans (M₀.coinBound_le u.length)
              (le_trans (polyBound_mono_n (Nat.le_succ u.length))
                (polyBound_mono_cd (by dsimp [cTot]; omega) (le_max_left _ _)))
          M₀.tree u (truncCoins hle r)
      | true :: u =>
          have hle : M₁.coinBound u.length ≤ polyBound cTot dTot (u.length + 1) :=
            le_trans (M₁.coinBound_le u.length)
              (le_trans (polyBound_mono_n (Nat.le_succ u.length))
                (polyBound_mono_cd (by dsimp [cTot]; omega) (le_max_right _ _)))
          M₁.tree u (truncCoins hle r)
    depth_le := fun w r => by
      cases w with
      | nil => simp [QueryTree.depth]
      | cons b u =>
          cases b with
          | false =>
              exact le_trans (M₀.depth_le u _)
                (le_trans (polyBound_mono_n (Nat.le_succ u.length))
                  (polyBound_mono_cd (by dsimp [cTot]; omega) (le_max_left _ _)))
          | true =>
              exact le_trans (M₁.depth_le u _)
                (le_trans (polyBound_mono_n (Nat.le_succ u.length))
                  (polyBound_mono_cd (by dsimp [cTot]; omega) (le_max_right _ _)))
    qlen_le := fun w r => by
      cases w with
      | nil => simp [QueryTree.maxQueryLen]
      | cons b u =>
          cases b with
          | false =>
              exact le_trans (M₀.qlen_le u _)
                (le_trans (polyBound_mono_n (Nat.le_succ u.length))
                  (polyBound_mono_cd (by dsimp [cTot]; omega) (le_max_left _ _)))
          | true =>
              exact le_trans (M₁.qlen_le u _)
                (le_trans (polyBound_mono_n (Nat.le_succ u.length))
                  (polyBound_mono_cd (by dsimp [cTot]; omega) (le_max_right _ _)))
  }
  refine ⟨Msum, ?_, ?_⟩
  · intro w hw
    cases w with
    | nil => exact False.elim hw
    | cons b u =>
        cases b with
        | false =>
            have hle : M₀.coinBound u.length ≤ polyBound cTot dTot (u.length + 1) :=
              le_trans (M₀.coinBound_le u.length)
                (le_trans (polyBound_mono_n (Nat.le_succ u.length))
                  (polyBound_mono_cd (by dsimp [cTot]; omega) (le_max_left _ _)))
            have hprob : accProb Msum A (false :: u) = accProb M₀ A u := by
              unfold accProb accCount evalRun
              exact prob_truncCoins hle (fun s => evalRun M₀ A u s)
            rw [hprob]
            exact hM₀.1 u hw
        | true =>
            have hle : M₁.coinBound u.length ≤ polyBound cTot dTot (u.length + 1) :=
              le_trans (M₁.coinBound_le u.length)
                (le_trans (polyBound_mono_n (Nat.le_succ u.length))
                  (polyBound_mono_cd (by dsimp [cTot]; omega) (le_max_right _ _)))
            have hprob : accProb Msum A (true :: u) = accProb M₁ A u := by
              unfold accProb accCount evalRun
              exact prob_truncCoins hle (fun s => evalRun M₁ A u s)
            rw [hprob]
            exact hM₁.1 u hw
  · intro w hw
    cases w with
    | nil =>
        rw [accProb_eq_zero_iff]
        intro r; rfl
    | cons b u =>
        cases b with
        | false =>
            have hle : M₀.coinBound u.length ≤ polyBound cTot dTot (u.length + 1) :=
              le_trans (M₀.coinBound_le u.length)
                (le_trans (polyBound_mono_n (Nat.le_succ u.length))
                  (polyBound_mono_cd (by dsimp [cTot]; omega) (le_max_left _ _)))
            have hprob : accProb Msum A (false :: u) = accProb M₀ A u := by
              unfold accProb accCount evalRun
              exact prob_truncCoins hle (fun s => evalRun M₀ A u s)
            rw [hprob]
            exact hM₀.2 u hw
        | true =>
            have hle : M₁.coinBound u.length ≤ polyBound cTot dTot (u.length + 1) :=
              le_trans (M₁.coinBound_le u.length)
                (le_trans (polyBound_mono_n (Nat.le_succ u.length))
                  (polyBound_mono_cd (by dsimp [cTot]; omega) (le_max_right _ _)))
            have hprob : accProb Msum A (true :: u) = accProb M₁ A u := by
              unfold accProb accCount evalRun
              exact prob_truncCoins hle (fun s => evalRun M₁ A u s)
            rw [hprob]
            exact hM₁.2 u hw

/-- Helper tree builder for `bf99_np_bpp_subset_np_promise_rp`: replaces each `true :: u` query
at step `idx` with a `PromiseRP^A` shift-cover verification query using guessed answer bit
`rAns.val.testBit idx` and shift-cover block `coinSlice Q S rSh ⟨idx, hq⟩`. -/
private def npBuildTree (M : ProbOracleMachine) (Q S : Nat)
    (hS : ∀ u : Word, u.length ≤ Q →
      slShiftCount (M.coinBound u.length) * slAmpCoinLen (M.coinBound u.length) ≤ S)
    (rAns : Fin (2 ^ Q)) (rSh : Fin (2 ^ (Q * S))) : Nat → QueryTree → QueryTree
  | _, .ret b => .ret b
  | idx, .query [] onFalse _ => npBuildTree M Q S hS rAns rSh (idx + 1) onFalse
  | idx, .query (false :: u) onFalse onTrue =>
      .query (false :: u)
        (npBuildTree M Q S hS rAns rSh (idx + 1) onFalse)
        (npBuildTree M Q S hS rAns rSh (idx + 1) onTrue)
  | idx, .query (true :: u) onFalse onTrue =>
      if hq : idx < Q then
        if hu : u.length ≤ Q then
          let b := rAns.val.testBit idx
          let km := slShiftCount (M.coinBound u.length) * slAmpCoinLen (M.coinBound u.length)
          let blk := coinSlice Q S rSh ⟨idx, hq⟩
          let sFlat : Fin (2 ^ km) := truncCoins (hS u hu) blk
          let qWord := true :: (!b) :: pairWord u (bitsOfFin km sFlat)
          .query qWord
            (if b then npBuildTree M Q S hS rAns rSh (idx + 1) onTrue
             else npBuildTree M Q S hS rAns rSh (idx + 1) onFalse)
            (.ret false)
        else .ret false
      else .ret false

private theorem depth_npBuildTree_le (M : ProbOracleMachine) (Q S : Nat)
    (hS : ∀ u : Word, u.length ≤ Q →
      slShiftCount (M.coinBound u.length) * slAmpCoinLen (M.coinBound u.length) ≤ S)
    (rAns : Fin (2 ^ Q)) (rSh : Fin (2 ^ (Q * S))) :
    ∀ (idx : Nat) (t : QueryTree), (npBuildTree M Q S hS rAns rSh idx t).depth ≤ t.depth
  | _, .ret _ => le_rfl
  | idx, .query [] onFalse _ => by
      have h1 := depth_npBuildTree_le M Q S hS rAns rSh (idx + 1) onFalse
      simp only [npBuildTree, QueryTree.depth]; omega
  | idx, .query (false :: u) onFalse onTrue => by
      have h1 := depth_npBuildTree_le M Q S hS rAns rSh (idx + 1) onFalse
      have h2 := depth_npBuildTree_le M Q S hS rAns rSh (idx + 1) onTrue
      simp only [npBuildTree, QueryTree.depth]; omega
  | idx, .query (true :: u) onFalse onTrue => by
      simp only [npBuildTree]
      split_ifs with hq hu hb
      · simp only [QueryTree.depth]
        have h2 := depth_npBuildTree_le M Q S hS rAns rSh (idx + 1) onTrue
        omega
      · simp only [QueryTree.depth]
        have h1 := depth_npBuildTree_le M Q S hS rAns rSh (idx + 1) onFalse
        omega
      · exact Nat.zero_le _
      · exact Nat.zero_le _

private theorem maxQueryLen_npBuildTree_le (M : ProbOracleMachine) (Q S : Nat)
    (hS : ∀ u : Word, u.length ≤ Q →
      slShiftCount (M.coinBound u.length) * slAmpCoinLen (M.coinBound u.length) ≤ S)
    (rAns : Fin (2 ^ Q)) (rSh : Fin (2 ^ (Q * S))) :
    ∀ (idx : Nat) (t : QueryTree),
      (npBuildTree M Q S hS rAns rSh idx t).maxQueryLen ≤ 2 * t.maxQueryLen + 4 + S
  | _, .ret _ => by simp [npBuildTree, QueryTree.maxQueryLen]
  | idx, .query [] onFalse _ => by
      have h1 := maxQueryLen_npBuildTree_le M Q S hS rAns rSh (idx + 1) onFalse
      simp only [npBuildTree, QueryTree.maxQueryLen]; omega
  | idx, .query (false :: u) onFalse onTrue => by
      have h1 := maxQueryLen_npBuildTree_le M Q S hS rAns rSh (idx + 1) onFalse
      have h2 := maxQueryLen_npBuildTree_le M Q S hS rAns rSh (idx + 1) onTrue
      simp only [npBuildTree, QueryTree.maxQueryLen, List.length_cons]; omega
  | idx, .query (true :: u) onFalse onTrue => by
      simp only [npBuildTree]
      split_ifs with hq hu hb
      · have h2 := maxQueryLen_npBuildTree_le M Q S hS rAns rSh (idx + 1) onTrue
        have hkm := hS u hu
        simp only [QueryTree.maxQueryLen, List.length_cons, pairWord_length, bitsOfFin_length]
        omega
      · have h1 := maxQueryLen_npBuildTree_le M Q S hS rAns rSh (idx + 1) onFalse
        have hkm := hS u hu
        simp only [QueryTree.maxQueryLen, List.length_cons, pairWord_length, bitsOfFin_length]
        omega
      · exact Nat.zero_le _
      · exact Nat.zero_le _

/-- **Buhrman–Fortnow (1999) Nondeterministic Oracle Reduction (`NP^{BPP^A} ⊆ NP^{PromiseRP^A}`):**
every `NP^{BPP^A}` language lies in `NP^{PromiseRP^A}` by nondeterministically guessing both
the `BPP^A` query answers and their Sipser–Lautemann XOR shift covers, then verifying every
shift cover with a single `PromiseRP^A` oracle. -/
theorem bf99_np_bpp_subset_np_promise_rp {A : Oracle} {L : Language} (h : InNP_BPP A L) :
    InNP_PromiseRP A L := by
  rcases h with ⟨E, ⟨M, hM⟩, ⟨N, hN⟩⟩
  let M' := complementMachine M
  have hM' : DecidesBPP M' A (fun x => !(E x)) := by
    intro x
    rw [accProb_complement]
    constructor
    · intro hx
      have hf : E x = false := by cases hE : E x <;> simp [hE] at hx ⊢
      have hle := (hM x).2 hf; linarith
    · intro hx
      have ht : E x = true := by cases hE : E x <;> simp [hE] at hx ⊢
      have hge := (hM x).1 ht; linarith
  let Psum := promiseSum (slUncoveredPromise M A) (slUncoveredPromise M' A)
  have hPsum : InPromiseRP A Psum :=
    inPromiseRP_promiseSum (slUncoveredPromise_inPromiseRP M A) (slUncoveredPromise_inPromiseRP M' A)
  let Q : Nat → Nat := fun n => N.timeBound n
  let Tmax : Nat → Nat := fun n => M.timeBound (Q n)
  let S : Nat → Nat := fun n => slShiftCount (Tmax n) * slAmpCoinLen (Tmax n)
  have hS_bound : ∀ n (u : Word), u.length ≤ Q n →
      slShiftCount (M.coinBound u.length) * slAmpCoinLen (M.coinBound u.length) ≤ S n := by
    intro n u hu
    have hcb : M.coinBound u.length ≤ Tmax n :=
      le_trans (M.coinBound_le u.length) (polyBound_mono_n hu)
    have hk_m : slShiftCount (M.coinBound u.length) ≤ slShiftCount (Tmax n) := by
      dsimp [slShiftCount]; omega
    have hm_m : slAmpCoinLen (M.coinBound u.length) ≤ slAmpCoinLen (Tmax n) := by
      dsimp [slAmpCoinLen, slErrorExp, slShiftCount]; nlinarith
    exact Nat.mul_le_mul hk_m hm_m
  have hTmax_le : ∀ n, Tmax n ≤
      polyBound (M.polyCoeff * (N.polyCoeff + 1) ^ M.polyExp) (M.polyExp * N.polyExp) n :=
    fun n => polyBound_comp_le M.polyCoeff M.polyExp N.polyCoeff N.polyExp n
  let cT := M.polyCoeff * (N.polyCoeff + 1) ^ M.polyExp
  let dT := M.polyExp * N.polyExp
  have hS_le : ∀ n, S n ≤ polyBound ((13 * cT + 2) * ((156 * cT + 49) * cT)) (3 * dT) n := by
    intro n
    have hT : Tmax n ≤ polyBound cT dT n := hTmax_le n
    have h1 : 1 ≤ (n + 1) ^ dT := Nat.one_le_pow _ _ (Nat.succ_pos n)
    have hk : slShiftCount (Tmax n) ≤ polyBound (13 * cT + 2) dT n := by
      dsimp only [slShiftCount]; unfold polyBound at hT ⊢; nlinarith
    have hm : slAmpCoinLen (Tmax n) ≤ polyBound ((156 * cT + 49) * cT) (2 * dT) n := by
      have hfac : 12 * slErrorExp (Tmax n) + 1 ≤ polyBound (156 * cT + 49) dT n := by
        dsimp only [slErrorExp, slShiftCount]; unfold polyBound at hT ⊢; nlinarith
      calc
        slAmpCoinLen (Tmax n) = (12 * slErrorExp (Tmax n) + 1) * Tmax n := rfl
        _ ≤ polyBound (156 * cT + 49) dT n * polyBound cT dT n := Nat.mul_le_mul hfac hT
        _ = polyBound ((156 * cT + 49) * cT) (dT + dT) n := polyBound_mul_eq _ _ _ _ _
        _ = polyBound ((156 * cT + 49) * cT) (2 * dT) n := by congr 1; omega
    calc
      S n = slShiftCount (Tmax n) * slAmpCoinLen (Tmax n) := rfl
      _ ≤ polyBound (13 * cT + 2) dT n * polyBound ((156 * cT + 49) * cT) (2 * dT) n :=
        Nat.mul_le_mul hk hm
      _ = polyBound ((13 * cT + 2) * ((156 * cT + 49) * cT)) (dT + 2 * dT) n :=
        polyBound_mul_eq _ _ _ _ _
      _ = polyBound ((13 * cT + 2) * ((156 * cT + 49) * cT)) (3 * dT) n := by congr 1; omega
  let cS := (13 * cT + 2) * ((156 * cT + 49) * cT)
  let dS := 3 * dT
  let cTot := N.polyCoeff + N.polyCoeff * (1 + cS) + 2 * N.polyCoeff + 4 + cS
  let dTot := N.polyExp + dS
  let buildTree (n : Nat) := npBuildTree M (Q n) (S n) (hS_bound n)
  have hbuild_depth : ∀ n rAns rSh idx t, (buildTree n rAns rSh idx t).depth ≤ t.depth :=
    fun n => depth_npBuildTree_le M (Q n) (S n) (hS_bound n)
  have hbuild_qlen : ∀ n rAns rSh idx t,
      (buildTree n rAns rSh idx t).maxQueryLen ≤ 2 * t.maxQueryLen + 4 + S n :=
    fun n => maxQueryLen_npBuildTree_le M (Q n) (S n) (hS_bound n)
  -- Construct the `NP^{PromiseRP^A}` machine `Mnp`.
  let Mnp : ProbOracleMachine := {
    polyCoeff := cTot
    polyExp := dTot
    coinBound := fun n => N.coinBound n + (Q n + Q n * S n)
    coinBound_le := fun n => by
      have h1 : N.coinBound n ≤ polyBound N.polyCoeff dTot n :=
        le_trans (N.coinBound_le n) (polyBound_mono_cd le_rfl (Nat.le_add_right _ _))
      have h2 : Q n + Q n * S n ≤ polyBound (N.polyCoeff * (1 + cS)) dTot n := by
        have h1s : 1 + S n ≤ polyBound (1 + cS) dS n := by
          have hSn : S n ≤ polyBound cS dS n := hS_le n
          have hone : 1 ≤ (n + 1) ^ dS := Nat.one_le_pow _ _ (Nat.succ_pos n)
          simp only [polyBound, Nat.add_mul, Nat.one_mul] at hSn ⊢
          linarith
        calc
          Q n + Q n * S n = Q n * (1 + S n) := by ring
          _ ≤ polyBound N.polyCoeff N.polyExp n * polyBound (1 + cS) dS n :=
            Nat.mul_le_mul le_rfl h1s
          _ = polyBound (N.polyCoeff * (1 + cS)) dTot n := polyBound_mul_eq _ _ _ _ _
      have hsum := Nat.add_le_add h1 h2
      have hpoly : polyBound N.polyCoeff dTot n + polyBound (N.polyCoeff * (1 + cS)) dTot n =
          polyBound (N.polyCoeff + N.polyCoeff * (1 + cS)) dTot n := by
        simp [polyBound, Nat.add_mul]
      rw [hpoly] at hsum
      exact le_trans hsum (polyBound_mono_cd (by dsimp [cTot]; omega) le_rfl)
    tree := fun x r =>
      let n := x.length
      let p1 := unpairCoins (N.coinBound n) (Q n + Q n * S n) r
      let p2 := unpairCoins (Q n) (Q n * S n) p1.2
      buildTree n p2.1 p2.2 0 (N.tree x p1.1)
    depth_le := fun x r => by
      let n := x.length
      let p1 := unpairCoins (N.coinBound n) (Q n + Q n * S n) r
      let p2 := unpairCoins (Q n) (Q n * S n) p1.2
      have h1 := hbuild_depth n p2.1 p2.2 0 (N.tree x p1.1)
      exact le_trans h1 (le_trans (N.depth_le x p1.1)
        (polyBound_mono_cd (by dsimp [cTot]; omega) (Nat.le_add_right _ _)))
    qlen_le := fun x r => by
      let n := x.length
      let p1 := unpairCoins (N.coinBound n) (Q n + Q n * S n) r
      let p2 := unpairCoins (Q n) (Q n * S n) p1.2
      have h1 := hbuild_qlen n p2.1 p2.2 0 (N.tree x p1.1)
      have h2 : (N.tree x p1.1).maxQueryLen ≤ polyBound N.polyCoeff N.polyExp n := N.qlen_le x p1.1
      have hSn : S n ≤ polyBound cS dS n := hS_le n
      have hone : 1 ≤ (n + 1) ^ dTot := Nat.one_le_pow _ _ (Nat.succ_pos n)
      have hNpoly : polyBound N.polyCoeff N.polyExp n ≤ polyBound N.polyCoeff dTot n :=
        polyBound_mono_cd le_rfl (Nat.le_add_right _ _)
      have hSpoly : polyBound cS dS n ≤ polyBound cS dTot n :=
        polyBound_mono_cd le_rfl (Nat.le_add_left _ _)
      change (buildTree n p2.1 p2.2 0 (N.tree x p1.1)).maxQueryLen ≤ polyBound cTot dTot n
      dsimp only [polyBound, cTot] at h2 hNpoly hSpoly hSn ⊢
      have hlin : (2 * N.polyCoeff + 4 + cS) * (n + 1) ^ dTot ≤
          (N.polyCoeff + N.polyCoeff * (1 + cS) + 2 * N.polyCoeff + 4 + cS) * (n + 1) ^ dTot :=
        Nat.mul_le_mul_right _ (by omega)
      nlinarith
  }
  refine ⟨Psum, hPsum, Mnp, fun O hO x => ?_⟩
  let n := x.length
  rw [accProb_pos_iff]
  constructor
  · -- Completeness: `L x = true` → pick `N`'s accepting witness `w`, trace answers, and shift covers.
    intro hLx
    have hposN : 0 < accProb N (oracleSum A E) x := (hN x).1 hLx
    rcases (accProb_pos_iff N (oracleSum A E) x).1 hposN with ⟨w, hw⟩
    let baseTree := N.tree x w
    let tr := baseTree.trace (oracleSum A E)
    have htr_le : tr.length ≤ Q n :=
      le_trans (QueryTree.trace_length_le_depth (oracleSum A E) baseTree) (N.depth_le x w)
    -- Choose answer bits and shift-cover blocks along `tr`.
    let ansFn : Fin (Q n) → Bool := fun j =>
      if hj : j.val < tr.length then
        match tr[j.val] with
        | true :: u => E u
        | _ => false
      else false
    let rAns : Fin (2 ^ Q n) := finOfBits (List.ofFn ansFn) |>.cast (by simp)
    have hrAns_bit : ∀ j : Fin (Q n), rAns.val.testBit j.val = ansFn j := by
      intro j
      have hbits := bitsOfFin_finOfBits (List.ofFn ansFn)
      have hget := congrArg (fun l => l[j.val]?) hbits
      simp only [bitsOfFin, List.getElem?_ofFn, j.isLt, ↓reduceDIte, List.length_ofFn,
        Option.some.injEq] at hget
      simpa [rAns, finOfBits] using hget
    -- For each `j < Q n`, choose a valid shift cover if `tr[j] = true :: u`.
    have hsh_ex : ∀ j : Fin (Q n), ∃ blk : Fin (2 ^ S n),
        ∀ (hj : j.val < tr.length) (u : Word), tr[j.val] = true :: u →
          ∀ (hu : u.length ≤ Q n),
            O ((!E u) :: pairWord u (bitsOfFin _ (truncCoins (hS_bound n u hu) blk))) = false := by
      intro j
      by_cases hj : j.val < tr.length
      · cases hq : tr[j.val] with
        | nil =>
            exact ⟨⟨0, Nat.two_pow_pos _⟩, fun _ u hu _ => by rw [hq] at hu; simp at hu⟩
        | cons b u =>
            cases b with
            | false =>
                exact ⟨⟨0, Nat.two_pow_pos _⟩, fun _ u' hu' _ => by
                  rw [hq] at hu'; exact Bool.noConfusion (List.cons.inj hu').1⟩
            | true =>
                by_cases hu : u.length ≤ Q n
                · let km := slShiftCount (M.coinBound u.length) * slAmpCoinLen (M.coinBound u.length)
                  have hkm_le : km ≤ S n := hS_bound n u hu
                  have hpar := sl_params_valid (M.coinBound u.length)
                  cases hEu : E u with
                  | true =>
                      let Sset : Fin (2 ^ slAmpCoinLen (M.coinBound u.length)) → Bool :=
                        fun z => evalRun (slAmplifiedMachine M) A u (z.cast (by simp))
                      have hsl := sipser_lautemann_shift_cover _ _ _ Sset hpar.1 hpar.2
                      rcases (hsl.1 ((slAmplifiedMachine_error hM u).1 hEu)).2 with ⟨shifts, hcov⟩
                      let sFlat : Fin (2 ^ km) := joinCoins _ _ shifts
                      let blk : Fin (2 ^ S n) :=
                        ⟨sFlat.val, lt_of_lt_of_le sFlat.isLt (Nat.pow_le_pow_right (by omega) hkm_le)⟩
                      refine ⟨blk, fun _ u' hu' hu'le => ?_⟩
                      have hu_eq : u' = u := (List.cons.inj (hq.symm.trans hu')).2.symm
                      rcases hu_eq with rfl
                      have htr_eq : truncCoins (hS_bound n u' hu'le) blk = sFlat := by
                        ext; simp only [truncCoins, blk]; exact Nat.mod_eq_of_lt sFlat.isLt
                      rw [hEu, htr_eq]
                      have hno : Psum.no (false :: pairWord u' (bitsOfFin km sFlat)) := by
                        refine ⟨u', sFlat, rfl, fun y => ?_⟩
                        rcases hcov y with ⟨i, hi⟩
                        refine ⟨i, ?_⟩
                        simpa [sFlat, coinSlice_joinCoins] using hi
                      exact hO.2 _ hno
                  | false =>
                      let Sset : Fin (2 ^ slAmpCoinLen (M'.coinBound u.length)) → Bool :=
                        fun z => evalRun (slAmplifiedMachine M') A u (z.cast (by simp))
                      have hsl := sipser_lautemann_shift_cover _ _ _ Sset hpar.1 hpar.2
                      rcases (hsl.1 ((slAmplifiedMachine_error hM' u).1 (by simp [hEu]))).2 with
                        ⟨shifts, hcov⟩
                      let sFlat : Fin (2 ^ km) := joinCoins _ _ shifts
                      let blk : Fin (2 ^ S n) :=
                        ⟨sFlat.val, lt_of_lt_of_le sFlat.isLt (Nat.pow_le_pow_right (by omega) hkm_le)⟩
                      refine ⟨blk, fun _ u' hu' hu'le => ?_⟩
                      have hu_eq : u' = u := (List.cons.inj (hq.symm.trans hu')).2.symm
                      rcases hu_eq with rfl
                      have htr_eq : truncCoins (hS_bound n u' hu'le) blk = sFlat := by
                        ext; simp only [truncCoins, blk]; exact Nat.mod_eq_of_lt sFlat.isLt
                      rw [hEu, htr_eq]
                      have hno : Psum.no (true :: pairWord u' (bitsOfFin km sFlat)) := by
                        refine ⟨u', sFlat, rfl, fun y => ?_⟩
                        rcases hcov y with ⟨i, hi⟩
                        refine ⟨i, ?_⟩
                        have hci : coinSlice (slShiftCount (M'.coinBound u'.length))
                            (slAmpCoinLen (M'.coinBound u'.length)) sFlat i = shifts i :=
                          coinSlice_joinCoins _ _ shifts i
                        simpa [Sset, hci] using hi
                      exact hO.2 _ hno
                · exact ⟨⟨0, Nat.two_pow_pos _⟩, fun _ u' hu' hu'le => by
                    have hu_eq : u' = u := (List.cons.inj (hq.symm.trans hu')).2.symm
                    exact absurd (hu_eq ▸ hu'le) hu⟩
      · exact ⟨⟨0, Nat.two_pow_pos _⟩, fun hj' => absurd hj' hj⟩
    choose blkFn hblk using hsh_ex
    let rSh : Fin (2 ^ (Q n * S n)) := joinCoins (Q n) (S n) blkFn
    let rTot := pairCoins (N.coinBound n) (Q n + Q n * S n) w (pairCoins (Q n) (Q n * S n) rAns rSh)
    refine ⟨rTot, ?_⟩
    -- Unpack `unpairCoins` on `rTot`.
    have hunp1 : unpairCoins (N.coinBound n) (Q n + Q n * S n) rTot =
        (w, pairCoins (Q n) (Q n * S n) rAns rSh) :=
      (pairCoinsEquiv (N.coinBound n) (Q n + Q n * S n)).right_inv
        (w, pairCoins (Q n) (Q n * S n) rAns rSh)
    have hunp2 : unpairCoins (Q n) (Q n * S n) (pairCoins (Q n) (Q n * S n) rAns rSh) =
        (rAns, rSh) :=
      (pairCoinsEquiv (Q n) (Q n * S n)).right_inv (rAns, rSh)
    change (buildTree n (unpairCoins (Q n) (Q n * S n)
      (unpairCoins (N.coinBound n) (Q n + Q n * S n) rTot).2).1
      (unpairCoins (Q n) (Q n * S n)
      (unpairCoins (N.coinBound n) (Q n + Q n * S n) rTot).2).2 0
      (N.tree x (unpairCoins (N.coinBound n) (Q n + Q n * S n) rTot).1)).eval (oracleSum A O) = true
    rw [hunp1, hunp2]
    -- Induct along `baseTree` maintaining that the remaining trace matches `tr[idx..]`.
    have hwalk : ∀ (idx : Nat) (t : QueryTree),
        t.maxQueryLen ≤ Q n →
        (hidx : idx + (t.trace (oracleSum A E)).length ≤ Q n) →
        (∀ (j : Nat) (hj : j < (t.trace (oracleSum A E)).length),
          match (t.trace (oracleSum A E))[j] with
          | true :: u =>
              rAns.val.testBit (idx + j) = E u ∧
              ∀ (hu : u.length ≤ Q n),
                O ((!E u) :: pairWord u (bitsOfFin _
                  (truncCoins (hS_bound n u hu)
                    (coinSlice (Q n) (S n) rSh ⟨idx + j, lt_of_lt_of_le (Nat.add_lt_add_left hj idx) hidx⟩)))) = false
          | _ => True) →
        (buildTree n rAns rSh idx t).eval (oracleSum A O) = t.eval (oracleSum A E) := by
      intro idx t
      induction t generalizing idx with
      | ret b => intro _ _ _; rfl
      | query q onFalse onTrue ihF ihT =>
          intro hqlen hidx hspec
          cases q with
          | nil =>
              simp only [buildTree, npBuildTree, QueryTree.eval, oracleSum, Bool.false_eq_true, ↓reduceIte]
              refine ihF (idx + 1)
                (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hqlen)
                (by simp only [QueryTree.trace, oracleSum, Bool.false_eq_true, ↓reduceIte,
                      List.length_cons] at hidx; omega)
                (fun j hj => ?_)
              have h' := hspec (j + 1) (by
                simp only [QueryTree.trace, oracleSum, Bool.false_eq_true, ↓reduceIte,
                  List.length_cons]; omega)
              simpa [QueryTree.trace, oracleSum, Nat.add_assoc, Nat.add_comm 1 j] using h'
          | cons b u =>
              cases b with
              | false =>
                  simp only [buildTree, npBuildTree, QueryTree.eval, oracleSum]
                  by_cases hAu : A u = true
                  · simp only [hAu, ↓reduceIte]
                    refine ihT (idx + 1)
                      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hqlen)
                      (by simp only [QueryTree.trace, oracleSum, hAu, ↓reduceIte,
                            List.length_cons] at hidx; omega)
                      (fun j hj => ?_)
                    have h' := hspec (j + 1) (by
                      simp only [QueryTree.trace, oracleSum, hAu, ↓reduceIte,
                        List.length_cons]; omega)
                    simpa [QueryTree.trace, oracleSum, hAu, Nat.add_assoc, Nat.add_comm 1 j] using h'
                  · have hAuF : A u = false := by cases hv : A u <;> simp [hv] at hAu ⊢
                    simp only [hAuF, Bool.false_eq_true, ↓reduceIte]
                    refine ihF (idx + 1)
                      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hqlen)
                      (by simp only [QueryTree.trace, oracleSum, hAuF, Bool.false_eq_true,
                            ↓reduceIte, List.length_cons] at hidx; omega)
                      (fun j hj => ?_)
                    have h' := hspec (j + 1) (by
                      simp only [QueryTree.trace, oracleSum, hAuF, Bool.false_eq_true,
                        ↓reduceIte, List.length_cons]; omega)
                    simpa [QueryTree.trace, oracleSum, hAuF, Nat.add_assoc, Nat.add_comm 1 j] using h'
              | true =>
                  have hidx_lt : idx < Q n := by
                    simp only [QueryTree.trace, List.length_cons] at hidx; omega
                  have hu_le : u.length ≤ Q n := by
                    have h1 := le_max_left (true :: u).length
                      (max onFalse.maxQueryLen onTrue.maxQueryLen)
                    simp only [List.length_cons] at h1
                    have := le_trans h1 hqlen; omega
                  have h0 := hspec 0 (by simp [QueryTree.trace])
                  simp only [QueryTree.trace, List.getElem_cons_zero, Nat.add_zero] at h0
                  have hbit := h0.1
                  have hOf := h0.2 hu_le
                  simp only [buildTree, npBuildTree, hidx_lt, hu_le, ↓reduceDIte, QueryTree.eval,
                    oracleSum, hbit, hOf, Bool.false_eq_true, ↓reduceIte]
                  by_cases hEu : E u = true
                  · simp only [hEu, ↓reduceIte]
                    refine ihT (idx + 1)
                      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hqlen)
                      (by simp only [QueryTree.trace, oracleSum, hEu, ↓reduceIte,
                            List.length_cons] at hidx; omega)
                      (fun j hj => ?_)
                    have h' := hspec (j + 1) (by
                      simp only [QueryTree.trace, oracleSum, hEu, ↓reduceIte,
                        List.length_cons]; omega)
                    simpa [QueryTree.trace, oracleSum, hEu, Nat.add_assoc, Nat.add_comm 1 j] using h'
                  · have hEuF : E u = false := by cases hv : E u <;> simp [hv] at hEu ⊢
                    simp only [hEuF, Bool.false_eq_true, ↓reduceIte]
                    refine ihF (idx + 1)
                      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hqlen)
                      (by simp only [QueryTree.trace, oracleSum, hEuF, Bool.false_eq_true,
                            ↓reduceIte, List.length_cons] at hidx; omega)
                      (fun j hj => ?_)
                    have h' := hspec (j + 1) (by
                      simp only [QueryTree.trace, oracleSum, hEuF, Bool.false_eq_true,
                        ↓reduceIte, List.length_cons]; omega)
                    simpa [QueryTree.trace, oracleSum, hEuF, Nat.add_assoc, Nat.add_comm 1 j] using h'
    rw [hwalk 0 baseTree (N.qlen_le x w) (by simpa [tr] using htr_le)]
    · exact hw
    · intro j hj
      cases hq : tr[j] with
      | nil => trivial
      | cons b u =>
          cases b with
          | false => trivial
          | true =>
              have hjQ : j < Q n := lt_of_lt_of_le hj htr_le
              constructor
              · rw [Nat.zero_add, hrAns_bit ⟨j, hjQ⟩]
                have hj' : j < tr.length := hj
                simp only [ansFn, hj', ↓reduceDIte, hq]
              · intro hu
                simpa [Nat.zero_add, rSh, coinSlice_joinCoins] using hblk ⟨j, hjQ⟩ hj u hq hu
  · -- Soundness: if `Mnp` accepts on some witness `r`, then `N` accepts on `p1.1`, so `L x = true`.
    rintro ⟨r, hr⟩
    let p1 := unpairCoins (N.coinBound n) (Q n + Q n * S n) r
    let p2 := unpairCoins (Q n) (Q n * S n) p1.2
    have hsound : ∀ (idx : Nat) (t : QueryTree),
        (buildTree n p2.1 p2.2 idx t).eval (oracleSum A O) = true →
        t.eval (oracleSum A E) = true := by
      intro idx t
      induction t generalizing idx with
      | ret b => intro h; exact h
      | query q onFalse onTrue ihF ihT =>
          intro hacc
          cases q with
          | nil =>
              simp only [QueryTree.eval, oracleSum, Bool.false_eq_true, ↓reduceIte]
              exact ihF (idx + 1) hacc
          | cons b u =>
              cases b with
              | false =>
                  simp only [buildTree, npBuildTree, QueryTree.eval, oracleSum] at hacc ⊢
                  by_cases hAu : A u = true
                  · simp only [hAu, ↓reduceIte] at hacc ⊢
                    exact ihT (idx + 1) hacc
                  · have hAuF : A u = false := by cases hv : A u <;> simp [hv] at hAu ⊢
                    simp only [hAuF, Bool.false_eq_true, ↓reduceIte] at hacc ⊢
                    exact ihF (idx + 1) hacc
              | true =>
                  simp only [buildTree, npBuildTree] at hacc
                  by_cases hq : idx < Q n
                  · by_cases hu : u.length ≤ Q n
                    · simp only [hq, hu, ↓reduceDIte, QueryTree.eval, oracleSum] at hacc
                      let bGuess := p2.1.val.testBit idx
                      let km := slShiftCount (M.coinBound u.length) * slAmpCoinLen (M.coinBound u.length)
                      let sFlat : Fin (2 ^ km) := truncCoins (hS_bound n u hu)
                        (coinSlice (Q n) (S n) p2.2 ⟨idx, hq⟩)
                      cases hOq : O ((!bGuess) :: pairWord u (bitsOfFin km sFlat)) with
                      | true =>
                          simp only [bGuess, km, sFlat, hOq, ↓reduceIte] at hacc
                          exact Bool.noConfusion hacc
                      | false =>
                          simp only [bGuess, km, sFlat, hOq, Bool.false_eq_true, ↓reduceIte] at hacc
                          have hpar := sl_params_valid (M.coinBound u.length)
                          have hmatch : bGuess = E u := by
                            cases hb : bGuess with
                            | true =>
                                cases hEu : E u with
                                | true => rfl
                                | false =>
                                    exfalso
                                    let Sset : Fin (2 ^ slAmpCoinLen (M.coinBound u.length)) → Bool :=
                                      fun z => evalRun (slAmplifiedMachine M) A u (z.cast (by simp))
                                    have hsl := sipser_lautemann_shift_cover _ _ _ Sset hpar.1 hpar.2
                                    have hyes : Psum.yes (false :: pairWord u (bitsOfFin km sFlat)) :=
                                      ⟨u, sFlat, rfl, (hsl.2 ((slAmplifiedMachine_error hM u).2 hEu)
                                        (coinSlice _ _ sFlat)).1⟩
                                    have hOt := hO.1 _ hyes
                                    rw [hb] at hOq
                                    simp only [Bool.not_true] at hOq
                                    rw [hOq] at hOt
                                    exact Bool.noConfusion hOt
                            | false =>
                                cases hEu : E u with
                                | false => rfl
                                | true =>
                                    exfalso
                                    let Sset : Fin (2 ^ slAmpCoinLen (M'.coinBound u.length)) → Bool :=
                                      fun z => evalRun (slAmplifiedMachine M') A u (z.cast (by simp))
                                    have hsl := sipser_lautemann_shift_cover _ _ _ Sset hpar.1 hpar.2
                                    have hyes : Psum.yes (true :: pairWord u (bitsOfFin km sFlat)) :=
                                      ⟨u, sFlat, rfl, (hsl.2 ((slAmplifiedMachine_error hM' u).2
                                        (by simp [hEu])) (coinSlice _ _ sFlat)).1⟩
                                    have hOt := hO.1 _ hyes
                                    rw [hb] at hOq
                                    simp only [Bool.not_false] at hOq
                                    rw [hOq] at hOt
                                    exact Bool.noConfusion hOt
                          simp only [QueryTree.eval, oracleSum, ← hmatch]
                          by_cases hb : bGuess = true
                          · simp only [bGuess, hb, ↓reduceIte] at hacc ⊢
                            exact ihT (idx + 1) hacc
                          · have hbF : bGuess = false := by cases hv : bGuess <;> simp [hv] at hb ⊢
                            simp only [bGuess, hbF, Bool.false_eq_true, ↓reduceIte] at hacc ⊢
                            exact ihF (idx + 1) hacc
                    · simp [hq, hu, QueryTree.eval] at hacc
                  · simp [hq, QueryTree.eval] at hacc
    have hNtrue : evalRun N (oracleSum A E) x p1.1 = true := hsound 0 (N.tree x p1.1) hr
    exact (hN x).2 ((accProb_pos_iff N (oracleSum A E) x).2 ⟨p1.1, hNtrue⟩)

/-- `PromiseRP^A ⊆ PromiseBPP^A` via `2`-fold `OR`-amplification. -/
theorem inPromiseRP_subset_inPromiseBPP {A : Oracle} {P : PromiseProblem}
    (h : InPromiseRP A P) : InPromiseBPP A P := by
  rcases h with ⟨M, hM⟩
  refine ⟨orAmplify M 2, ?_, ?_⟩
  · intro x hx
    rw [orAmplify_accProb]
    have hge := hM.1 x hx
    have hle1 := accProb_le_one M A x
    have hsq : (1 - accProb M A x) ^ 2 ≤ (1 / 2 : ℚ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    norm_num at hsq ⊢
    linarith
  · intro x hx
    rw [orAmplify_accProb, hM.2 x hx]
    norm_num

/-- `NP^{PromiseRP^A} ⊆ NP^{PromiseBPP^A}`. -/
theorem bf99_np_promise_rp_subset_np_promise_bpp {A : Oracle} {L : Language}
    (h : InNP_PromiseRP A L) : InNP_PromiseBPP A L := by
  rcases h with ⟨P, hP, M, hM⟩
  exact ⟨P, inPromiseRP_subset_inPromiseBPP hP, M, hM⟩

/-! ## Section 3: Buhrman–Fortnow Relativizing Collapse Corollaries -/

/-- Hypothesis asserting that every `PromiseRP^A` problem has a deterministic `P^A` separator. -/
def PromiseRPInP (A : Oracle) : Prop :=
  ∀ P : PromiseProblem, InPromiseRP A P → ∃ O : Language, SolvesPromise O P ∧ InP A O

/-- Hypothesis asserting that every `PromiseRP^A` problem has a `coRP^A` separator. -/
def PromiseRPInCoRP (A : Oracle) : Prop :=
  ∀ P : PromiseProblem, InPromiseRP A P → ∃ O : Language, SolvesPromise O P ∧ InCoRP A O

/-- Hypothesis asserting that every `PromiseRP^A` problem has a `ZPP^A` separator. -/
def PromiseRPInZPP (A : Oracle) : Prop :=
  ∀ P : PromiseProblem, InPromiseRP A P → ∃ O : Language, SolvesPromise O P ∧ InZPP A O

/-- **`P^A = NP^A → BPP^A = P^A`:** if `NP^A ⊆ P^A`, then `BPP^A ⊆ ZPP^{NP^A} ⊆ ZPP^{P^A} = ZPP^A ⊆ NP^A ⊆ P^A`. -/
theorem bf99_p_eq_np_implies_bpp_eq_p {A : Oracle} (hPeqNP : ∀ L, InNP A L → InP A L) :
    ∀ L, InBPP A L → InP A L := by
  intro L hL
  rcases bf99_bpp_subset_zpp_np hL with ⟨E, hEnp, hLzpp⟩
  have hEp : InP A E := hPeqNP E hEnp
  have hLzppA : InZPP A L := zpp_p_eq_zpp hEp hLzpp
  exact hPeqNP L (inRP_subset_inNP hLzppA.1)

/-- **`NP^A = ZPP^A → BPP^A = ZPP^A`:** if `NP^A ⊆ ZPP^A`, then `BPP^A ⊆ ZPP^{NP^A} ⊆ ZPP^{ZPP^A} = ZPP^A`. -/
theorem bf99_np_eq_zpp_implies_bpp_eq_zpp {A : Oracle} (hNPeqZPP : ∀ L, InNP A L → InZPP A L) :
    ∀ L, InBPP A L → InZPP A L := by
  intro L hL
  rcases bf99_bpp_subset_zpp_np hL with ⟨E, hEnp, hLzpp⟩
  exact zpp_zpp_eq_zpp (hNPeqZPP E hEnp) hLzpp

/-- **Buhrman–Fortnow Promise Collapse (`PromiseRP^A ⊆ P^A → BPP^A = P^A`):**
if every `PromiseRP^A` problem has a `P^A` separator, then `RP^A = P^A` AND
`BPP^A ⊆ RP^{PromiseRP^A} ⊆ RP^{P^A} = RP^A = P^A`. -/
theorem bf99_promise_rp_in_p_implies_bpp_eq_p {A : Oracle} (h : PromiseRPInP A) :
    ∀ L, InBPP A L → InP A L := by
  have hRP_in_P : ∀ L', InRP A L' → InP A L' := by
    intro L' ⟨M, hM⟩
    have hprp : InPromiseRP A (languageToPromise L') := ⟨M, fun x hx => (hM x).1 hx, fun x hx => (hM x).2 hx⟩
    rcases h (languageToPromise L') hprp with ⟨O, hO, hOp⟩
    have heq : O = L' := by
      funext x
      cases hLx : L' x with
      | true => exact hO.1 x hLx
      | false => exact hO.2 x hLx
    exact heq ▸ hOp
  intro L hL
  rcases bf99_bpp_subset_rp_promise_rp hL with ⟨P, hP, M, hM⟩
  rcases h P hP with ⟨O, hO, hOp⟩
  have hLrp : InRP A L := rp_p_eq_rp hOp ⟨M, hM O hO⟩
  exact hRP_in_P L hLrp

/-- **`PromiseRP^A ⊆ ZPP^A → BPP^A = ZPP^A`:** if every `PromiseRP^A` problem has a `ZPP^A`
separator, then `BPP^A ⊆ ZPP^{PromiseRP^A} ⊆ ZPP^{ZPP^A} = ZPP^A`. -/
theorem bf99_promise_rp_in_zpp_implies_bpp_eq_zpp {A : Oracle} (h : PromiseRPInZPP A) :
    ∀ L, InBPP A L → InZPP A L := by
  intro L hL
  rcases bf99_bpp_subset_zpp_promise_rp hL with ⟨⟨P₁, hP₁, M₁, hM₁⟩, ⟨P₂, hP₂, M₂, hM₂⟩⟩
  rcases h P₁ hP₁ with ⟨O₁, hO₁, hO₁z⟩
  rcases h P₂ hP₂ with ⟨O₂, hO₂, hO₂z⟩
  exact ⟨rp_zpp_eq_rp hO₁z ⟨M₁, hM₁ O₁ hO₁⟩, corp_zpp_eq_corp hO₂z ⟨M₂, hM₂ O₂ hO₂⟩⟩

/-- **Single-query `RP` composition:** composing the single-query shift sampler
`slShiftSamplerMachine M` with an `RP^A` machine for `¬O` (i.e., `O ∈ coRP^A`) yields `L ∈ RP^A`. -/
theorem slShiftSampler_compose_coRP {M N : ProbOracleMachine} {A : Oracle} {O L : Language}
    (hM : DecidesBPP M A L) (hO : SolvesPromise O (slUncoveredPromise M A))
    (hN : DecidesRP N A (fun w => !(O w))) : InRP A L := by
  let S := slShiftSamplerMachine M
  let kFn : Nat → Nat := fun n => slShiftCount (M.coinBound n)
  let mFn : Nat → Nat := fun n => slAmpCoinLen (M.coinBound n)
  let qLenMax : Nat → Nat := fun n => S.timeBound n
  let C : Nat → Nat := fun n => N.timeBound (qLenMax n)
  have hC_le : ∀ n, C n ≤
      polyBound (N.polyCoeff * (S.polyCoeff + 1) ^ N.polyExp) (N.polyExp * S.polyExp) n :=
    fun n => polyBound_comp_le N.polyCoeff N.polyExp S.polyCoeff S.polyExp n
  let cC := N.polyCoeff * (S.polyCoeff + 1) ^ N.polyExp
  let dC := N.polyExp * S.polyExp
  let cTot := S.polyCoeff + cC
  let dTot := max S.polyExp dC
  let compM : ProbOracleMachine := {
    polyCoeff := cTot
    polyExp := dTot
    coinBound := fun n => S.coinBound n + C n
    coinBound_le := fun n =>
      (Nat.add_le_add (S.coinBound_le n) (hC_le n)).trans (polyBound_add_le _ _ _ _ _)
    tree := fun x r =>
      let n := x.length
      let p := unpairCoins (S.coinBound n) (C n) r
      let q := pairWord x (bitsOfFin (kFn n * mFn n) p.1)
      have hq_le : q.length ≤ qLenMax n := by
        have hql := S.qlen_le x p.1
        simp only [S, slShiftSamplerMachine, QueryTree.maxQueryLen, List.length_cons,
          Nat.max_self, Nat.max_zero] at hql
        dsimp only [qLenMax, ProbOracleMachine.timeBound, q, kFn, mFn, n, S, slShiftSamplerMachine] at hql ⊢
        omega
      have hcb_le : N.coinBound q.length ≤ C n :=
        le_trans (N.coinBound_le q.length) (polyBound_mono_n hq_le)
      N.tree q (truncCoins hcb_le p.2)
    depth_le := fun x r => by
      let n := x.length
      let p := unpairCoins (S.coinBound n) (C n) r
      let q := pairWord x (bitsOfFin (kFn n * mFn n) p.1)
      have hq_le : q.length ≤ qLenMax n := by
        have hql := S.qlen_le x p.1
        simp only [S, slShiftSamplerMachine, QueryTree.maxQueryLen, List.length_cons,
          Nat.max_self, Nat.max_zero] at hql
        dsimp only [qLenMax, ProbOracleMachine.timeBound, q, kFn, mFn, n, S, slShiftSamplerMachine] at hql ⊢
        omega
      exact le_trans (N.depth_le q _)
        (le_trans (polyBound_mono_n hq_le)
          (le_trans (hC_le n) (polyBound_mono_cd (by dsimp [cTot]; omega) (le_max_right _ _))))
    qlen_le := fun x r => by
      let n := x.length
      let p := unpairCoins (S.coinBound n) (C n) r
      let q := pairWord x (bitsOfFin (kFn n * mFn n) p.1)
      have hq_le : q.length ≤ qLenMax n := by
        have hql := S.qlen_le x p.1
        simp only [S, slShiftSamplerMachine, QueryTree.maxQueryLen, List.length_cons,
          Nat.max_self, Nat.max_zero] at hql
        dsimp only [qLenMax, ProbOracleMachine.timeBound, q, kFn, mFn, n, S, slShiftSamplerMachine] at hql ⊢
        omega
      exact le_trans (N.qlen_le q _)
        (le_trans (polyBound_mono_n hq_le)
          (le_trans (hC_le n) (polyBound_mono_cd (by dsimp [cTot]; omega) (le_max_right _ _))))
  }
  have hSdec := slShiftSampler_decidesRP hM hO
  -- `compM` has zero false positives and acceptance probability `≥ 1 / 4` on YES;
  -- `orAmplify compM 3` gives `1 - (3/4)^3 = 37/64 ≥ 1/2`.
  have hzero : ∀ x, L x = false → accProb compM A x = 0 := by
    intro x hLx
    rw [accProb_eq_zero_iff]
    intro r
    let n := x.length
    let p := unpairCoins (S.coinBound n) (C n) r
    let q := pairWord x (bitsOfFin (kFn n * mFn n) p.1)
    have hS0 := (accProb_eq_zero_iff S (oracleSum A O) x).1 ((hSdec x).2 hLx) p.1
    simp only [evalRun, S, slShiftSamplerMachine, QueryTree.eval, oracleSum] at hS0
    have hOt : O q = true := by
      change (if O q = true then false else true) = false at hS0
      cases hOq : O q with
      | true => rfl
      | false => rw [hOq] at hS0; exact Bool.noConfusion hS0
    have hN0 := (accProb_eq_zero_iff N A q).1 ((hN q).2 (by simp [hOt]))
    exact hN0 _
  have hge : ∀ x, L x = true → (1 / 4 : ℚ) ≤ accProb compM A x := by
    intro x hLx
    let n := x.length
    let goodR1 : Finset (Fin (2 ^ S.coinBound n)) :=
      Finset.univ.filter fun r1 => evalRun S (oracleSum A O) x r1 = true
    have hR1 : (1 / 2 : ℚ) ≤ (goodR1.card : ℚ) / (2 ^ S.coinBound n : ℚ) := (hSdec x).1 hLx
    let goodPairs : Finset (Fin (2 ^ S.coinBound n) × Fin (2 ^ C n)) :=
      Finset.univ.filter fun p => evalRun compM A x (pairCoins (S.coinBound n) (C n) p.1 p.2) = true
    have hbij : accCount compM A x = goodPairs.card := by
      unfold accCount
      refine Finset.card_bij (fun r _ => unpairCoins (S.coinBound n) (C n) r) ?_ ?_ ?_
      · intro r hr
        simp only [goodPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        have hl : pairCoins (S.coinBound n) (C n)
            (unpairCoins (S.coinBound n) (C n) r).1
            (unpairCoins (S.coinBound n) (C n) r).2 = r :=
          (pairCoinsEquiv (S.coinBound n) (C n)).left_inv r
        rwa [hl]
      · intro r₁ _ r₂ _ heq
        have h1 := congrArg (fun p : Fin (2 ^ S.coinBound n) × Fin (2 ^ C n) =>
          pairCoins (S.coinBound n) (C n) p.1 p.2) heq
        have hl1 : pairCoins (S.coinBound n) (C n)
            (unpairCoins (S.coinBound n) (C n) r₁).1
            (unpairCoins (S.coinBound n) (C n) r₁).2 = r₁ :=
          (pairCoinsEquiv (S.coinBound n) (C n)).left_inv r₁
        have hl2 : pairCoins (S.coinBound n) (C n)
            (unpairCoins (S.coinBound n) (C n) r₂).1
            (unpairCoins (S.coinBound n) (C n) r₂).2 = r₂ :=
          (pairCoinsEquiv (S.coinBound n) (C n)).left_inv r₂
        rwa [hl1, hl2] at h1
      · intro p hp
        refine ⟨pairCoins (S.coinBound n) (C n) p.1 p.2, ?_,
          (pairCoinsEquiv (S.coinBound n) (C n)).right_inv p⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
    have hfiber : ∀ r1 ∈ goodR1,
        (1 / 2 : ℚ) * (2 ^ C n : ℚ) ≤
          ((Finset.univ.filter fun r2 : Fin (2 ^ C n) =>
            evalRun compM A x (pairCoins (S.coinBound n) (C n) r1 r2) = true).card : ℚ) := by
      intro r1 hr1
      let q := pairWord x (bitsOfFin (kFn n * mFn n) r1)
      have hSt := (Finset.mem_filter.mp hr1).2
      simp only [evalRun, S, slShiftSamplerMachine, QueryTree.eval, oracleSum] at hSt
      have hOf : O q = false := by
        change (if O q = true then false else true) = true at hSt
        cases hOq : O q with
        | false => rfl
        | true => rw [hOq] at hSt; exact Bool.noConfusion hSt
      have hq_le : q.length ≤ qLenMax n := by
        have hql := S.qlen_le x r1
        simp only [S, slShiftSamplerMachine, QueryTree.maxQueryLen, List.length_cons,
          Nat.max_self, Nat.max_zero] at hql
        dsimp only [qLenMax, ProbOracleMachine.timeBound, q, kFn, mFn, n, S, slShiftSamplerMachine] at hql ⊢
        omega
      have hcb_le : N.coinBound q.length ≤ C n :=
        le_trans (N.coinBound_le q.length) (polyBound_mono_n hq_le)
      have hNge : (1 / 2 : ℚ) ≤ accProb N A q := (hN q).1 (by simp [hOf])
      have htrunc := prob_truncCoins hcb_le (fun s => evalRun N A q s)
      have hEqSet :
          (Finset.univ.filter fun r2 : Fin (2 ^ C n) =>
            evalRun compM A x (pairCoins (S.coinBound n) (C n) r1 r2) = true) =
          (Finset.univ.filter fun r2 : Fin (2 ^ C n) =>
            evalRun N A q (truncCoins hcb_le r2) = true) := by
        ext r2
        have hunp : unpairCoins (S.coinBound n) (C n) (pairCoins (S.coinBound n) (C n) r1 r2) = (r1, r2) :=
          (pairCoinsEquiv (S.coinBound n) (C n)).right_inv (r1, r2)
        have hev_pair : ∀ (p : Fin (2 ^ S.coinBound n) × Fin (2 ^ C n)), p = (r1, r2) →
            ∀ (hcb : N.coinBound (pairWord x (bitsOfFin (kFn n * mFn n) p.1)).length ≤ C n),
              (N.tree (pairWord x (bitsOfFin (kFn n * mFn n) p.1)) (truncCoins hcb p.2)).eval A =
              (N.tree q (truncCoins hcb_le r2)).eval A := by
          rintro ⟨a, b⟩ h
          rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          intro hcb; rfl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [evalRun, compM]
        rw [hev_pair _ hunp]
      rw [hEqSet]
      have hposC : (0 : ℚ) < (2 ^ C n : ℚ) := by positivity
      rw [← le_div_iff₀ hposC, htrunc]
      exact hNge
    have hsum_card :
        ∑ r1 ∈ goodR1,
          (Finset.univ.filter fun r2 : Fin (2 ^ C n) =>
            evalRun compM A x (pairCoins (S.coinBound n) (C n) r1 r2) = true).card ≤
        goodPairs.card := by
      have hsub :
          (goodR1.sigma fun r1 => Finset.univ.filter fun r2 : Fin (2 ^ C n) =>
            evalRun compM A x (pairCoins (S.coinBound n) (C n) r1 r2) = true).image
            (fun s => (s.1, s.2)) ⊆ goodPairs := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨s, hs, rfl⟩
        rw [Finset.mem_sigma] at hs
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs.2).2⟩
      have hinj :
          ((goodR1.sigma fun r1 => Finset.univ.filter fun r2 : Fin (2 ^ C n) =>
            evalRun compM A x (pairCoins (S.coinBound n) (C n) r1 r2) = true).image
            (fun s => (s.1, s.2))).card =
          ∑ r1 ∈ goodR1,
            (Finset.univ.filter fun r2 : Fin (2 ^ C n) =>
              evalRun compM A x (pairCoins (S.coinBound n) (C n) r1 r2) = true).card := by
        rw [Finset.card_image_of_injective]
        · exact Finset.card_sigma _ _
        · intro a b hab; cases a; cases b; simp only [Prod.mk.injEq] at hab
          rcases hab with ⟨rfl, rfl⟩; rfl
      rw [← hinj]
      exact Finset.card_le_card hsub
    have hsumQ : (goodR1.card : ℚ) * ((1 / 2 : ℚ) * (2 ^ C n : ℚ)) ≤ (accCount compM A x : ℚ) := by
      have h1 :
          ∑ _r1 ∈ goodR1, ((1 / 2 : ℚ) * (2 ^ C n : ℚ)) ≤
          ∑ r1 ∈ goodR1,
            ((Finset.univ.filter fun r2 : Fin (2 ^ C n) =>
              evalRun compM A x (pairCoins (S.coinBound n) (C n) r1 r2) = true).card : ℚ) :=
        Finset.sum_le_sum fun r1 hr1 => hfiber r1 hr1
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have h2 :
          ∑ r1 ∈ goodR1,
            ((Finset.univ.filter fun r2 : Fin (2 ^ C n) =>
              evalRun compM A x (pairCoins (S.coinBound n) (C n) r1 r2) = true).card : ℚ) ≤
          (accCount compM A x : ℚ) := by
        rw [hbij]; exact_mod_cast hsum_card
      exact le_trans h1 h2
    have hpos1 : (0 : ℚ) < (2 ^ S.coinBound n : ℚ) := by positivity
    have hpos2 : (0 : ℚ) < (2 ^ C n : ℚ) := by positivity
    have hR1_mul : (1 / 2 : ℚ) * (2 ^ S.coinBound n : ℚ) ≤ (goodR1.card : ℚ) := by
      rwa [le_div_iff₀ hpos1] at hR1
    have hpow : (2 ^ (S.coinBound n + C n) : ℚ) = (2 ^ S.coinBound n : ℚ) * (2 ^ C n : ℚ) := by
      rw [pow_add]
    unfold accProb
    change (1 / 4 : ℚ) ≤ (accCount compM A x : ℚ) / (2 ^ (S.coinBound n + C n) : ℚ)
    rw [hpow, le_div_iff₀ (mul_pos hpos1 hpos2)]
    have hnn : (0 : ℚ) ≤ (1 / 2 : ℚ) * (2 ^ C n : ℚ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hR1_mul hnn
    linarith
  refine ⟨orAmplify compM 3, fun x => ?_⟩
  rw [orAmplify_accProb]
  constructor
  · intro hx
    have hg := hge x hx
    have hle1 := accProb_le_one compM A x
    have hcub : (1 - accProb compM A x) ^ 3 ≤ (3 / 4 : ℚ) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    norm_num at hcub ⊢
    linarith
  · intro hx
    rw [hzero x hx]
    norm_num

/-- **Buhrman–Fortnow One-Sided Promise Collapse (`PromiseRP^A ⊆ coRP^A → BPP^A = ZPP^A`):**
if every `PromiseRP^A` problem has a `coRP^A` separator, then every `BPP^A` language belongs
to `RP^A` (and by complement closure to `coRP^A`, hence `ZPP^A = RP^A = coRP^A`). -/
theorem bf99_promise_rp_in_corp_implies_bpp_eq_zpp {A : Oracle} (h : PromiseRPInCoRP A) :
    ∀ L, InBPP A L → InZPP A L := by
  have hBPP_in_RP : ∀ L', InBPP A L' → InRP A L' := by
    intro L' ⟨M, hM⟩
    rcases h (slUncoveredPromise M A) (slUncoveredPromise_inPromiseRP M A) with ⟨O, hO, hOcorp⟩
    rcases (inRP_compl_iff_inCoRP A O).2 hOcorp with ⟨N, hN⟩
    exact slShiftSampler_compose_coRP hM hO hN
  intro L hL
  exact ⟨hBPP_in_RP L hL, (inRP_compl_iff_inCoRP A L).1 (hBPP_in_RP _ (inBPP_compl hL))⟩

/-- Unified summary of Buhrman–Fortnow (1999) §3 relativizing positive inclusions and collapses. -/
theorem bf99_positive_inclusions_summary (A : Oracle) :
    (∀ L, InBPP A L → InZPP_NP A L) ∧
    (∀ L, InP_BPP A L → InZPP_NP A L) ∧
    (∀ L, InBPP A L → InZPP_PromiseRP A L) ∧
    (∀ L, InNP_BPP A L → InNP_PromiseRP A L) ∧
    ((∀ L, InNP A L → InP A L) → ∀ L, InBPP A L → InP A L) ∧
    ((∀ L, InNP A L → InZPP A L) → ∀ L, InBPP A L → InZPP A L) ∧
    (PromiseRPInP A → ∀ L, InBPP A L → InP A L) ∧
    (PromiseRPInCoRP A → ∀ L, InBPP A L → InZPP A L) :=
  ⟨fun _ h => bf99_bpp_subset_zpp_np h,
   fun _ h => bf99_p_bpp_subset_zpp_np h,
   fun _ h => bf99_bpp_subset_zpp_promise_rp h,
   fun _ h => bf99_np_bpp_subset_np_promise_rp h,
   bf99_p_eq_np_implies_bpp_eq_p,
   bf99_np_eq_zpp_implies_bpp_eq_zpp,
   bf99_promise_rp_in_p_implies_bpp_eq_p,
   bf99_promise_rp_in_corp_implies_bpp_eq_zpp⟩

end PNP.BF99BPPInPRPSeparationCore

