/-
Copyright (c) 2026 Josh Lehner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.PropositionalLiarGamesCore
import PNP.LeastNumberPrincipleSeparations
import PNP.OrderingPrincipleSeparation
import PNP.ResolutionSpaceTimeGrandAtlas

/-!
# Propositional Liar Game Lower Bounds, Frege Speedups, and DAG Separations

This module establishes the exponential and super-linear lower-bound and speedup separations for
propositional Skeptic–Liar games, building directly on `PNP.PropositionalLiarGamesCore`,
`PNP.LeastNumberPrincipleSeparations`, `PNP.OrderingPrincipleSeparation`, and
`PNP.ResolutionSpaceTimeGrandAtlas`.

## Main Results

1. **Literal, Clause, and `AC⁰_d` Lower Bounds vs. `O(log n)` Frege Speedup on `phpCNF n`:**
   - `liar_survives_n_rounds_boundedDepth0_php` and `liar_survives_n_rounds_literal_php`: explicit
     `n - 1`-round Liar survival (`LiarSurvivesIn`) against depth-`0` and literal queries on
     `phpCNF n` (`n ≥ 2`), together with the matching `n`-round and `2^n`-leaf lower bounds on
     every `CNFQueryTree`, `DPLLRefutation`, and `TreeResProof` (driven by `phpDelayer n`).
   - `liar_survives_clauses_php`: explicit bounded-width `k`-clause Liar survival on `phpCNF n`
     for `3 * k + 1 < 2 ^ (natRoot 125 n / 8)` and `r < natRoot 125 n / 8`.
   - `ac0_boundedDepth_liar_php_lower_bound`: `Ω(n^(1/E))` round and `2^{Ω(n^(1/E))}` query-size
     lower bound against `QueryClass.boundedDepth d S` (`E = 5^(max d 1 + 2)`).
   - `frege_query_log_n_rounds_php` & `php_omega_n_vs_log_n_round_separation`: Buss–Pudlák
     `O(log n)`-round Frege-query refutation (`≤ 190 * ceilLog2 (n + 2) + 500` rounds, formula
     size `≤ 2^52 * (n + 2)^19`) yielding unconditional `Ω(n)` and `Ω(n^(1/E))` vs. `O(log n)`
     round separations.

2. **DAG Memory vs. Tree Game Separations (`dag_liar_game_beats_tree_liar_game`):**
   - `lnp_dagLiar_poly_vs_tree_exp`: `O(n^3)`-state `DAGLiarStrategy` vs. `2^(n - 1)` / `2^(n - 2)`
     tree lower bounds (and arbitrary polynomial gap `∀ C K, ∃ n`) on `lnpCNF n`.
   - `gt_dagLiar_poly_vs_tree_exp`: `O(n^3)`-state `DAGLiarStrategy` vs. `2^(n - 1)` / `2^(n - 2)`
     tree lower bounds on `gtCNF n`.
   - `pebXor_dagLiar_linear_vs_clauseSpace`: linear `26 * G.numVerts + 6`-state `DAGLiarStrategy`
     on constant-width `6`-CNF `pebXorCNF (treePebDAG (2 * W + 2) _)` vs. clause-space `> W`
     (hence `TreeResProof` size `≥ 2 ^ (W - 2)` via Esteban–Torán).
-/

namespace PNP.PropositionalLiarGames

open PNP
open PNP.BussPudlakLiarGame
open PNP.BussFregePHP
open PNP.AC0FregePHPLowerBound
open PNP.PigeonholeTreeResolution
open PNP.DAGResolutionWidthSize
open PNP.RegularResAndROBP
open PNP.LeastNumberPrincipleSeparations
open PNP.OrderingPrincipleSeparation
open PNP.ResolutionSpaceTimeGrandAtlas
open PNP.BlackboardProofSpaceCore
open PNP.ResolutionBlackboardSpaceCore

/-! ### Elementary Leaf-vs-Depth Bounds for Tree Games -/

private theorem two_pow_pred_add (a b : Nat) : 2 ^ a + 2 ^ b ≤ 2 ^ (1 + max a b) := by
  have ha : 2 ^ a ≤ 2 ^ max a b := Nat.pow_le_pow_right (by decide) (Nat.le_max_left a b)
  have hb : 2 ^ b ≤ 2 ^ max a b := Nat.pow_le_pow_right (by decide) (Nat.le_max_right a b)
  rw [Nat.add_comm 1 (max a b), Nat.pow_succ]
  omega

/-- Every `DPLLTree` of depth `r` has at most `2 ^ r` leaves. -/
theorem dpllTree_leaves_le_two_pow_depth {n : Nat} :
    ∀ d : DPLLTree n, d.leaves ≤ 2 ^ dpllDepth d
  | .falsified _ => by simp [DPLLTree.leaves, dpllDepth]
  | .branch _ l r => by
      have ihl := dpllTree_leaves_le_two_pow_depth l
      have ihr := dpllTree_leaves_le_two_pow_depth r
      dsimp only [DPLLTree.leaves, dpllDepth]
      exact Nat.le_trans (Nat.add_le_add ihl ihr) (two_pow_pred_add _ _)

/-- A `2 ^ k` leaf lower bound on a `DPLLTree` forces depth at least `k`. -/
theorem dpllDepth_ge_of_two_pow_le_leaves {n k : Nat} {d : DPLLTree n}
    (hle : 2 ^ k ≤ d.leaves) : k ≤ dpllDepth d := by
  have hpow : 2 ^ k ≤ 2 ^ dpllDepth d := Nat.le_trans hle (dpllTree_leaves_le_two_pow_depth d)
  by_contra hlt
  have hk : dpllDepth d < k := Nat.lt_of_not_ge hlt
  have hstrict : 2 ^ dpllDepth d < 2 ^ k := Nat.pow_lt_pow_right (by decide) hk
  omega

/-- Every `ProverTree` of round depth `r` has at most `2 ^ r` leaves. -/
theorem proverTree_leaves_le_two_pow_rounds :
    ∀ T : ProverTree, T.leaves ≤ 2 ^ T.rounds
  | .leaf => by simp [ProverTree.leaves, ProverTree.rounds]
  | .query _ t₀ t₁ => by
      have ih₀ := proverTree_leaves_le_two_pow_rounds t₀
      have ih₁ := proverTree_leaves_le_two_pow_rounds t₁
      dsimp only [ProverTree.leaves, ProverTree.rounds]
      exact Nat.le_trans (Nat.add_le_add ih₀ ih₁) (two_pow_pred_add _ _)

private theorem form_altDepth_le_size : ∀ φ : Form, φ.altDepth ≤ φ.size
  | .var _ | .bot => Nat.zero_le _
  | .neg α => by
      have ih := form_altDepth_le_size α
      dsimp only [Form.altDepth, Form.altDepthInfo, Form.size] at ih ⊢
      omega
  | .and α β => by
      have h1 := form_altDepth_le_size α
      have h2 := form_altDepth_le_size β
      dsimp only [Form.altDepth, Form.altDepthInfo, Form.size] at h1 h2 ⊢
      cases hα : α.altDepthInfo with
      | mk d₁ k₁ =>
          cases hβ : β.altDepthInfo with
          | mk d₂ k₂ =>
              rw [hα] at h1; rw [hβ] at h2
              dsimp only at h1 h2 ⊢
              split <;> split <;> omega
  | .or α β => by
      have h1 := form_altDepth_le_size α
      have h2 := form_altDepth_le_size β
      dsimp only [Form.altDepth, Form.altDepthInfo, Form.size] at h1 h2 ⊢
      cases hα : α.altDepthInfo with
      | mk d₁ k₁ =>
          cases hβ : β.altDepthInfo with
          | mk d₂ k₂ =>
              rw [hα] at h1; rw [hβ] at h2
              dsimp only at h1 h2 ⊢
              split <;> split <;> omega
  | .imp α β => by
      have h1 := form_altDepth_le_size α
      have h2 := form_altDepth_le_size β
      simp only [Form.altDepth_imp, Form.size]
      omega

private theorem allQueries_bounded_of_maxFormSize_le {S : Nat} :
    ∀ T : ProverTree, T.maxFormSize ≤ S → T.AllQueries (DepthBoundedQuery S S)
  | .leaf, _ => trivial
  | .query θ t₀ t₁, h => by
      dsimp only [ProverTree.maxFormSize] at h
      have hθ : θ.size ≤ S := Nat.le_trans (Nat.le_max_left _ _) h
      have ht₀ : t₀.maxFormSize ≤ S :=
        Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) h)
      have ht₁ : t₁.maxFormSize ≤ S :=
        Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) h)
      exact ⟨⟨Nat.le_trans (form_altDepth_le_size θ) hθ, hθ⟩,
        allQueries_bounded_of_maxFormSize_le t₀ ht₀,
        allQueries_bounded_of_maxFormSize_le t₁ ht₁⟩

/-! ### Section 1: `Ω(n)` & `Ω(n^(1/E))` Liar Lower Bounds vs. `O(log n)` Frege Speedup on `phpCNF n` -/

/-- **Depth-`0` `n - 1`-Round Liar Survival on `phpCNF n`:**
For every `n ≥ 2` and formula-size bound `S`, Liar survives `n - 1` rounds against all
alternation-depth-`0` queries on `phpCNF n`, so no Skeptic strategy in `QueryClass.boundedDepth 0 S`
wins within `n - 1` rounds. -/
theorem liar_survives_n_rounds_boundedDepth0_php (n S : Nat) (hn : 2 ≤ n) :
    LiarSurvivesIn (.boundedDepth 0 S) (n - 1) (cnfInitState (phpCNF n)) ∧
    ¬SkepticWinsFrom (.boundedDepth 0 S) (n - 1) (cnfInitState (phpCNF n)) := by
  have hsurv : LiarSurvivesIn (.boundedDepth 0 S) (n - 1) (cnfInitState (phpCNF n)) :=
    (liarSurvivesIn_boundedDepth_iff 0 S (n - 1) (cnfInitState (phpCNF n))).mpr
      (php_depthZero_liar_survives n S hn)
  exact ⟨hsurv, fun hw => skepticWinsFrom_not_liarSurvivesIn hw hsurv⟩

/-- **Literal-Query `Ω(n)` Liar Lower Bound on `phpCNF n`:**
1. Against literal queries (`QueryClass.literals ((n + 1) * n)`), Liar survives `n - 1` rounds
   for every `n ≥ 2`, so Skeptic cannot win within `n - 1` rounds.
2. Driven by the explicit delayer strategy `phpDelayer n` (which tracks matched pigeons/holes and
   maintains `phpInv` for potential `n - splits.length`), every winning `CNFQueryTree`,
   `DPLLRefutation`, and `TreeResProof` for `phpCNF n` has at least `2 ^ n` leaves and requires
   at least `n` rounds (`t.rounds ≥ n`, `dpllDepth d.tree ≥ n`). -/
theorem liar_survives_n_rounds_literal_php (n : Nat) :
    (2 ≤ n →
      LiarSurvivesIn (.literals ((n + 1) * n)) (n - 1) (cnfInitState (phpCNF n)) ∧
      ¬SkepticWinsFrom (.literals ((n + 1) * n)) (n - 1) (cnfInitState (phpCNF n))) ∧
    ((phpDelayer n).pot ⟨emptyAssign ((n + 1) * n), []⟩ = n ∧
      (phpDelayer n).Inv ⟨emptyAssign ((n + 1) * n), []⟩) ∧
    (∀ d : DPLLRefutation (phpCNF n), 2 ^ n ≤ d.tree.leaves ∧ n ≤ dpllDepth d.tree) ∧
    (∀ t : TreeResProof (phpCNF n), 2 ^ n ≤ t.tree.leaves ∧ n ≤ treeResDepth t.tree) ∧
    (∀ q : CNFQueryTree ((n + 1) * n),
      q.WinsFrom (phpCNF n) (emptyAssign ((n + 1) * n)) →
        2 ^ n ≤ q.leaves ∧ n ≤ q.rounds) := by
  have hlit :
      2 ≤ n →
        LiarSurvivesIn (.literals ((n + 1) * n)) (n - 1) (cnfInitState (phpCNF n)) ∧
        ¬SkepticWinsFrom (.literals ((n + 1) * n)) (n - 1) (cnfInitState (phpCNF n)) := by
    intro hn
    have h0 := (liar_survives_n_rounds_boundedDepth0_php n 2 hn).1
    have hsurv : LiarSurvivesIn (.literals ((n + 1) * n)) (n - 1) (cnfInitState (phpCNF n)) :=
      liarSurvivesIn_mono (QueryClass.literals_sub_boundedDepth ((n + 1) * n)) h0
    exact ⟨hsurv, fun hw => skepticWinsFrom_not_liarSurvivesIn hw hsurv⟩
  have hdel :
      (phpDelayer n).pot ⟨emptyAssign ((n + 1) * n), []⟩ = n ∧
      (phpDelayer n).Inv ⟨emptyAssign ((n + 1) * n), []⟩ := by
    refine ⟨by simp [phpDelayer], ?_⟩
    exact ⟨(fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h),
      (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
  have hdpll : ∀ d : DPLLRefutation (phpCNF n), 2 ^ n ≤ d.tree.leaves ∧ n ≤ dpllDepth d.tree := by
    intro d
    have hl := (php_dpll_exp_lower_bound n d.tree d.valid).1
    exact ⟨hl, dpllDepth_ge_of_two_pow_le_leaves hl⟩
  have htr : ∀ t : TreeResProof (phpCNF n), 2 ^ n ≤ t.tree.leaves ∧ n ≤ treeResDepth t.tree := by
    intro t
    have hl := (php_tree_resolution_exp_lower_bound n t.tree t.valid t.root_nil).1
    have hd := hdpll t.toDPLL
    have hdl : dpllDepth t.toDPLL.tree ≤ treeResDepth t.tree := by
      simpa [TreeResProof.toDPLL] using treeResToDPLL_depth_le t.tree (emptyAssign ((n + 1) * n))
    exact ⟨hl, Nat.le_trans hd.2 hdl⟩
  have hq : ∀ q : CNFQueryTree ((n + 1) * n),
      q.WinsFrom (phpCNF n) (emptyAssign ((n + 1) * n)) →
        2 ^ n ≤ q.leaves ∧ n ≤ q.rounds := by
    intro q hw
    obtain ⟨hv, hdep, hle⟩ := cnfQueryTreeToDPLL_bounds (phpCNF n) q (emptyAssign ((n + 1) * n)) hw
    let d : DPLLRefutation (phpCNF n) := ⟨cnfQueryTreeToDPLL (phpCNF n) q (emptyAssign ((n + 1) * n)), hv⟩
    obtain ⟨hdl, hdd⟩ := hdpll d
    exact ⟨Nat.le_trans hdl hle, Nat.le_trans hdd hdep⟩
  exact ⟨hlit, hdel, hdpll, htr, hq⟩

/-- **`AC⁰_d` Polynomial-Query-Size `Ω(n^(1/E))` Liar Lower Bound on `phpCNF n`:**
For every depth `d`, setting `E = 5^(max d 1 + 2)` and `N₀ = ((16 * E + 16)^2)^E`, whenever
`n ≥ N₀`, `S < 2 ^ (natRoot E n / 8)`, and `r < natRoot E n / 8`, Liar survives `r` rounds of
the `QueryClass.boundedDepth d S` game on `phpCNF n`, and Skeptic cannot win. -/
theorem ac0_boundedDepth_liar_php_lower_bound (d : Nat) :
    let E := 5 ^ (max d 1 + 2)
    let N₀ := ((16 * E + 16) ^ 2) ^ E
    ∀ (n S r : Nat), N₀ ≤ n → S < 2 ^ (natRoot E n / 8) → r < natRoot E n / 8 →
      ¬SkepticWinsFrom (.boundedDepth d S) r (cnfInitState (phpCNF n)) ∧
      LiarSurvivesIn (.boundedDepth d S) r (cnfInitState (phpCNF n)) := by
  intro E N₀ n S r hn hS hr
  obtain ⟨hnw, hsurv⟩ := ac0_liar_game_php_lower_bound d n S r hn hS hr
  exact ⟨by simpa [skepticWinsFrom_boundedDepth_iff] using hnw,
    (liarSurvivesIn_boundedDepth_iff d S r _).mpr hsurv⟩

/-- **Bounded-Width `k`-Clause Liar Survival on `phpCNF n`:**
Because every `k`-clause query embeds into `QueryClass.boundedDepth 1 (3 * k + 1)`, Liar also
survives `< natRoot 125 n / 8` rounds against arbitrary `k`-clause queries whenever
`3 * k + 1 < 2 ^ (natRoot 125 n / 8)` and `n ≥ ((16 * 125 + 16) ^ 2) ^ 125`. -/
theorem liar_survives_clauses_php :
    let E := 5 ^ (max 1 1 + 2)
    let N₀ := ((16 * E + 16) ^ 2) ^ E
    ∀ (n k r : Nat), N₀ ≤ n → 3 * k + 1 < 2 ^ (natRoot E n / 8) → r < natRoot E n / 8 →
      LiarSurvivesIn (.kClauses ((n + 1) * n) k) r (cnfInitState (phpCNF n)) ∧
      ¬SkepticWinsFrom (.kClauses ((n + 1) * n) k) r (cnfInitState (phpCNF n)) := by
  intro E N₀ n k r hn hk hr
  have h1 := (ac0_boundedDepth_liar_php_lower_bound 1 n (3 * k + 1) r hn hk hr).2
  have hsurv : LiarSurvivesIn (.kClauses ((n + 1) * n) k) r (cnfInitState (phpCNF n)) :=
    liarSurvivesIn_mono (QueryClass.kClauses_sub_boundedDepth ((n + 1) * n) k) h1
  exact ⟨hsurv, fun hw => skepticWinsFrom_not_liarSurvivesIn hw hsurv⟩

/-- **`O(log n)`-Round Frege-Query Skeptic Refutation of `phpCNF n`:**
For every `n`, Skeptic wins the propositional Liar game on `phpCNF n` in
`190 * ceilLog2 (n + 2) + 500` rounds with Frege-formula queries of size `≤ 2^52 * (n + 2)^19`
(witnessed both directly in `QueryClass.boundedDepth S S` and in `QueryClass.unrestricted`).
In addition, Buss's explicit polynomial-size `FregeRefutation (phpCNF n)` provides the underlying
proof-complexity upper bound. -/
theorem frege_query_log_n_rounds_php (n : Nat) :
    let r := 190 * ceilLog2 (n + 2) + 500
    let S := 2 ^ 52 * (n + 2) ^ 19
    (∃ π : FregeRefutation (phpCNF n), π.symbolSize ≤ 2 ^ 49 * (n + 2) ^ 19) ∧
    SkepticWinsFrom (.boundedDepth S S) r (cnfInitState (phpCNF n)) ∧
    SkepticWinsFrom .unrestricted r (cnfInitState (phpCNF n)) := by
  intro r S
  obtain ⟨T, hTr, hTS, hTw⟩ := php_unrestricted_liar_log_rounds n
  have hT_bd : T.AllQueries (QueryClass.boundedDepth S S).Allowed :=
    allQueries_bounded_of_maxFormSize_le T hTS
  have hbd : SkepticWinsFrom (.boundedDepth S S) r (cnfInitState (phpCNF n)) :=
    ⟨T, hTr, hT_bd, hTw⟩
  have hun : SkepticWinsFrom .unrestricted r (cnfInitState (phpCNF n)) :=
    ⟨T, hTr, allQueries_mono (QueryClass.sub_unrestricted (.boundedDepth S S)) T hT_bd, hTw⟩
  exact ⟨buss_frege_php_poly_proof n, hbd, hun⟩

private theorem ceilLog2_two_pow : ∀ r : Nat, ceilLog2 (2 ^ r) ≤ r
  | 0 => by rw [Nat.pow_zero, ceilLog2]
  | r + 1 => by
      have hge : 2 ≤ 2 ^ (r + 1) := Nat.le_self_pow (Nat.succ_ne_zero r) 2
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hge
      rw [hk, ceilLog2]
      have hdiv : (k + 3) / 2 ≤ 2 ^ r := by
        have hp : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      rw [Nat.add_comm 1 (ceilLog2 ((k + 3) / 2))]
      exact Nat.succ_le_succ (Nat.le_trans (ceilLog2_mono _ _ hdiv) (ceilLog2_two_pow r))

private theorem ceilLog2_le_of_le_two_pow {m r : Nat} (h : m ≤ 2 ^ r) : ceilLog2 m ≤ r :=
  Nat.le_trans (ceilLog2_mono m (2 ^ r) h) (ceilLog2_two_pow r)

private theorem php_depth_sep_witness (d : Nat) :
    let E := 5 ^ (max d 1 + 2)
    let N₀ := ((16 * E + 16) ^ 2) ^ E
    ∃ n : Nat, N₀ ≤ n ∧
      2 ^ 52 * (n + 2) ^ 19 < 2 ^ (natRoot E n / 8) ∧
      190 * ceilLog2 (n + 2) + 500 < natRoot E n / 8 := by
  intro E N₀
  have hE1 : 1 ≤ E := Nat.pow_pos (by decide)
  let B := (16 * E + 16) ^ 2 + 380 * E + 552
  obtain ⟨m, hm2, hm⟩ := exp_dominates_poly 1 B
  have hpow_m : B * (m + 2) < 2 ^ m := by simpa [Nat.pow_one] using hm
  let k := 2 ^ m
  let n := (8 * k) ^ E
  have hk_gt : B * (m + 2) < k := hpow_m
  have hN_base : (16 * E + 16) ^ 2 ≤ 8 * k := by
    have h1 : (16 * E + 16) ^ 2 ≤ B := by dsimp only [B]; omega
    have h2 : B ≤ B * (m + 2) := Nat.le_mul_of_pos_right B (by omega)
    omega
  have hn_ge : N₀ ≤ n := Nat.pow_le_pow_left hN_base E
  have hroot_ge : 8 * k ≤ natRoot E n := natRoot_ge_of_pow_le hE1 (Nat.le_refl n)
  have hk_div : k ≤ natRoot E n / 8 := by
    have := Nat.div_le_div_right (c := 8) hroot_ge
    simpa [Nat.mul_div_right k (by decide : 0 < 8)] using this
  have hn_eq_pow : n = 2 ^ (E * (m + 3)) := by
    have h8k : 8 * k = 2 ^ (m + 3) := by
      dsimp only [k]
      rw [show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_add, Nat.add_comm 3 m]
    dsimp only [n]
    rw [h8k, ← Nat.pow_mul, Nat.mul_comm (m + 3) E]
  have h2_le_pow : 2 ≤ 2 ^ (E * (m + 3)) := by
    have hpos : 1 ≤ E * (m + 3) := Nat.mul_pos hE1 (by omega)
    exact Nat.le_self_pow (by omega) 2
  have hn_ub : n + 2 ≤ 2 ^ (E * (m + 4)) := by
    rw [hn_eq_pow]
    have hadd : 2 ^ (E * (m + 3)) + 2 ≤ 2 ^ (E * (m + 3)) + 2 ^ (E * (m + 3)) := by omega
    have hmul : 2 ^ (E * (m + 3)) + 2 ^ (E * (m + 3)) = 2 ^ (E * (m + 3) + 1) := by
      rw [Nat.pow_succ]; omega
    have hexp : E * (m + 3) + 1 ≤ E * (m + 4) := by
      rw [Nat.mul_add E m 4, Nat.mul_add E m 3]; omega
    exact Nat.le_trans hadd (hmul ▸ Nat.pow_le_pow_right (by decide) hexp)
  have hceil : ceilLog2 (n + 2) ≤ E * (m + 4) := ceilLog2_le_of_le_two_pow hn_ub
  have hm4 : m + 4 ≤ 2 * (m + 2) := by omega
  have hB1 : 190 * E * (m + 4) + 500 < natRoot E n / 8 := by
    have h1 : E * (m + 4) ≤ E * (2 * (m + 2)) := Nat.mul_le_mul_left E hm4
    have h2 : 190 * (E * (m + 4)) ≤ (380 * E) * (m + 2) := by
      have := Nat.mul_le_mul_left 190 h1
      calc 190 * (E * (m + 4)) ≤ 190 * (E * (2 * (m + 2))) := this
        _ = (380 * E) * (m + 2) := by ring
    have h3 : 500 ≤ 552 * (m + 2) := by nlinarith
    have h4 : (380 * E + 552) * (m + 2) ≤ B * (m + 2) := by
      apply Nat.mul_le_mul_right; dsimp only [B]; omega
    have h5 : 190 * E * (m + 4) + 500 ≤ B * (m + 2) := by
      rw [← Nat.mul_assoc 190 E (m + 4)] at h2
      rw [Nat.add_mul (380 * E) 552 (m + 2)] at h4
      exact Nat.le_trans (Nat.add_le_add h2 h3) h4
    exact lt_of_le_of_lt h5 (lt_of_lt_of_le hk_gt hk_div)
  have hr_lt : 190 * ceilLog2 (n + 2) + 500 < natRoot E n / 8 := by
    have h1 := Nat.mul_le_mul_left 190 hceil
    rw [← Nat.mul_assoc 190 E (m + 4)] at h1
    exact lt_of_le_of_lt (Nat.add_le_add_right h1 500) hB1
  have hexp_lt : 52 + 19 * E * (m + 4) < natRoot E n / 8 := by
    have h1 : 19 * (E * (m + 4)) ≤ 19 * (E * (2 * (m + 2))) :=
      Nat.mul_le_mul_left 19 (Nat.mul_le_mul_left E hm4)
    have h2 : 19 * E * (m + 4) ≤ (38 * E) * (m + 2) := by
      calc 19 * E * (m + 4) = 19 * (E * (m + 4)) := by ring
        _ ≤ 19 * (E * (2 * (m + 2))) := h1
        _ = (38 * E) * (m + 2) := by ring
    have h3 : 52 ≤ 552 * (m + 2) := by nlinarith
    have h4 : (38 * E + 552) * (m + 2) ≤ B * (m + 2) := by
      apply Nat.mul_le_mul_right; dsimp only [B]; omega
    have h5 : 52 + 19 * E * (m + 4) ≤ B * (m + 2) := by
      rw [Nat.add_mul (38 * E) 552 (m + 2)] at h4
      exact Nat.le_trans (Nat.add_le_add h3 h2) (by rw [Nat.add_comm (552 * (m + 2))]; exact h4)
    exact lt_of_le_of_lt h5 (lt_of_lt_of_le hk_gt hk_div)
  have hS_lt : 2 ^ 52 * (n + 2) ^ 19 < 2 ^ (natRoot E n / 8) := by
    have h19 : (n + 2) ^ 19 ≤ 2 ^ (19 * E * (m + 4)) := by
      have hp := Nat.pow_le_pow_left hn_ub 19
      rw [← Nat.pow_mul, show E * (m + 4) * 19 = 19 * E * (m + 4) by ring] at hp
      exact hp
    have hmul : 2 ^ 52 * (n + 2) ^ 19 ≤ 2 ^ (52 + 19 * E * (m + 4)) := by
      rw [Nat.pow_add]
      exact Nat.mul_le_mul_left (2 ^ 52) h19
    exact lt_of_le_of_lt hmul (Nat.pow_lt_pow_right (by decide) hexp_lt)
  exact ⟨n, hn_ge, hS_lt, hr_lt⟩

/-- **`Ω(n)` & `Ω(n^(1/E))` vs. `O(log n)` Round Separation on `phpCNF n`:**
Unifies three simultaneous separations between restricted and unrestricted propositional Liar games
on `phpCNF n`:
1. Literal and depth-`0` games require `≥ n` rounds (`LiarSurvivesIn` for `n - 1` rounds,
   `CNFQueryTree.rounds ≥ n` and `≥ 2^n` leaves) while Frege-query games win in
   `≤ 190 * ceilLog2 (n + 2) + 500` rounds with `≤ 2^52 * (n + 2)^19` formula size.
2. For every depth `d`, bounded-depth queries of quasi-polynomial/subexponential size
   `< 2 ^ (natRoot E n / 8)` still allow Liar to survive `< natRoot E n / 8` rounds.
3. For every depth `d`, there exists an explicit `n` where the bounded-depth lower bound strictly
   exceeds the `O(log n)` unrestricted Frege-query round count. -/
theorem php_omega_n_vs_log_n_round_separation (d : Nat) :
    let E := 5 ^ (max d 1 + 2)
    let N₀ := ((16 * E + 16) ^ 2) ^ E
    (∀ n : Nat,
      (2 ≤ n →
        LiarSurvivesIn (.literals ((n + 1) * n)) (n - 1) (cnfInitState (phpCNF n)) ∧
        LiarSurvivesIn (.boundedDepth 0 (2 ^ 52 * (n + 2) ^ 19)) (n - 1)
          (cnfInitState (phpCNF n))) ∧
      (∀ q : CNFQueryTree ((n + 1) * n),
        q.WinsFrom (phpCNF n) (emptyAssign ((n + 1) * n)) →
          n ≤ q.rounds ∧ 2 ^ n ≤ q.leaves) ∧
      SkepticWinsFrom .unrestricted (190 * ceilLog2 (n + 2) + 500) (cnfInitState (phpCNF n))) ∧
    (∀ (n S r : Nat), N₀ ≤ n → S < 2 ^ (natRoot E n / 8) → r < natRoot E n / 8 →
      ¬SkepticWinsFrom (.boundedDepth d S) r (cnfInitState (phpCNF n)) ∧
      LiarSurvivesIn (.boundedDepth d S) r (cnfInitState (phpCNF n))) ∧
    (∃ n : Nat,
      let R := 190 * ceilLog2 (n + 2) + 500
      let S := 2 ^ 52 * (n + 2) ^ 19
      SkepticWinsFrom (.boundedDepth S S) R (cnfInitState (phpCNF n)) ∧
      ¬SkepticWinsFrom (.boundedDepth d S) R (cnfInitState (phpCNF n)) ∧
      LiarSurvivesIn (.boundedDepth d S) R (cnfInitState (phpCNF n))) := by
  intro E N₀
  have hpart1 : ∀ n : Nat,
      (2 ≤ n →
        LiarSurvivesIn (.literals ((n + 1) * n)) (n - 1) (cnfInitState (phpCNF n)) ∧
        LiarSurvivesIn (.boundedDepth 0 (2 ^ 52 * (n + 2) ^ 19)) (n - 1)
          (cnfInitState (phpCNF n))) ∧
      (∀ q : CNFQueryTree ((n + 1) * n),
        q.WinsFrom (phpCNF n) (emptyAssign ((n + 1) * n)) →
          n ≤ q.rounds ∧ 2 ^ n ≤ q.leaves) ∧
      SkepticWinsFrom .unrestricted (190 * ceilLog2 (n + 2) + 500)
        (cnfInitState (phpCNF n)) := by
    intro n
    have hlit := liar_survives_n_rounds_literal_php n
    have hbd0 := fun hn => (liar_survives_n_rounds_boundedDepth0_php n (2 ^ 52 * (n + 2) ^ 19) hn).1
    have hlog := (frege_query_log_n_rounds_php n).2.2
    exact ⟨fun hn => ⟨(hlit.1 hn).1, hbd0 hn⟩,
      fun q hw => ⟨(hlit.2.2.2.2 q hw).2, (hlit.2.2.2.2 q hw).1⟩, hlog⟩
  have hpart2 := ac0_boundedDepth_liar_php_lower_bound d
  obtain ⟨n, hn, hS_lt, hr_lt⟩ := php_depth_sep_witness d
  have hlog := frege_query_log_n_rounds_php n
  have hlb := hpart2 n (2 ^ 52 * (n + 2) ^ 19) (190 * ceilLog2 (n + 2) + 500) hn hS_lt hr_lt
  exact ⟨hpart1, hpart2, ⟨n, hlog.2.1, hlb.1, hlb.2⟩⟩

/-! ### Section 2: `DAGLiarStrategy` vs. Tree Liar Games (`lnpCNF`, `gtCNF`, `pebXorCNF`) -/

private theorem tree_game_lbs_of_treeRes_lb {n : Nat} {cnf : CNF n} {k : Nat}
    (hTreeRes : ∀ t : TreeResProof cnf, 2 ^ k ≤ t.tree.leaves) :
    (∀ t : TreeResProof cnf, 2 ^ k ≤ t.tree.leaves) ∧
    (∀ d : DPLLRefutation cnf, 2 ^ k ≤ d.tree.leaves ∧ k ≤ dpllDepth d.tree) ∧
    (∀ q : CNFQueryTree n, q.WinsFrom cnf (emptyAssign n) →
      2 ^ k ≤ q.leaves ∧ k ≤ q.rounds) ∧
    (∀ T : ProverTree, T.AllQueries (fun θ => θ.altDepth = 0) →
      T.WinsFrom (cnfInitState cnf) → 2 ^ k ≤ 2 * T.leaves) := by
  have hdpll : ∀ d : DPLLRefutation cnf, 2 ^ k ≤ d.tree.leaves ∧ k ≤ dpllDepth d.tree := by
    intro d
    have htr := hTreeRes d.toTreeRes
    have hle : d.toTreeRes.tree.leaves ≤ d.tree.leaves := by
      simpa [DPLLRefutation.toTreeRes] using dpllToTreeRes_leaves_le d.tree (emptyAssign n)
    have hl : 2 ^ k ≤ d.tree.leaves := Nat.le_trans htr hle
    exact ⟨hl, dpllDepth_ge_of_two_pow_le_leaves hl⟩
  have hq : ∀ q : CNFQueryTree n, q.WinsFrom cnf (emptyAssign n) →
      2 ^ k ≤ q.leaves ∧ k ≤ q.rounds := by
    intro q hw
    obtain ⟨hv, hdep, hle⟩ := cnfQueryTreeToDPLL_bounds cnf q (emptyAssign n) hw
    let d : DPLLRefutation cnf := ⟨cnfQueryTreeToDPLL cnf q (emptyAssign n), hv⟩
    obtain ⟨hdl, hdd⟩ := hdpll d
    exact ⟨Nat.le_trans hdl hle, Nat.le_trans hdd hdep⟩
  have hpt : ∀ T : ProverTree, T.AllQueries (fun θ => θ.altDepth = 0) →
      T.WinsFrom (cnfInitState cnf) → 2 ^ k ≤ 2 * T.leaves := by
    intro T hqT hwT
    obtain ⟨d, _, hdl⟩ := depthZero_proverTree_to_dpll cnf T hqT hwT
    exact Nat.le_trans (hdpll d).1 hdl
  exact ⟨hTreeRes, hdpll, hq, hpt⟩

private theorem two_pow_pred_le_of_two_pow_le_two_mul {k a : Nat} (hk : 1 ≤ k)
    (h : 2 ^ k ≤ 2 * a) : 2 ^ (k - 1) ≤ a := by
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  rw [hk_eq, Nat.pow_succ, Nat.mul_comm] at h
  omega

private theorem poly_lt_two_pow_sub_two (B C K : Nat) :
    ∃ n : Nat, 2 ≤ n ∧ C * (B * n ^ 3 + B * n) ^ K < 2 ^ (n - 2) := by
  have hB : 2 * B ≤ 2 * B := Nat.le_refl _
  obtain ⟨m, hm2, hm⟩ := exp_dominates_poly (3 * K) (C * (2 * B + 1) ^ K)
  refine ⟨m + 2, by omega, ?_⟩
  have hn_eq : m + 2 - 2 = m := by omega
  rw [hn_eq]
  have hpoly : B * (m + 2) ^ 3 + B * (m + 2) ≤ (2 * B + 1) * (m + 2) ^ 3 := by
    have h1 : B * (m + 2) ≤ B * (m + 2) ^ 3 :=
      Nat.mul_le_mul_left B (Nat.le_self_pow (by decide : 3 ≠ 0) (m + 2))
    have hadd : B * (m + 2) ^ 3 + B * (m + 2) ≤ 2 * B * (m + 2) ^ 3 := by
      rw [Nat.mul_assoc 2 B ((m + 2) ^ 3), Nat.two_mul]
      exact Nat.add_le_add_left h1 _
    have hle : 2 * B * (m + 2) ^ 3 ≤ (2 * B + 1) * (m + 2) ^ 3 :=
      Nat.mul_le_mul_right _ (Nat.le_succ _)
    exact Nat.le_trans hadd hle
  have hpow : (B * (m + 2) ^ 3 + B * (m + 2)) ^ K ≤
      (2 * B + 1) ^ K * (m + 2) ^ (3 * K) := by
    have hp := Nat.pow_le_pow_left hpoly K
    rw [Nat.mul_pow, ← Nat.pow_mul] at hp
    exact hp
  have hmul := Nat.mul_le_mul_left C hpow
  rw [← Nat.mul_assoc] at hmul
  exact Nat.lt_of_le_of_lt hmul hm

/-- **Minimal-Record `DAGLiarStrategy` vs. Tree Liar Games on `lnpCNF n`:**
1. For every `n ≥ 1`, `lnpCNF n` admits a `DAGLiarStrategy` of size `≤ 3 * n ^ 3 + 3 * n`.
2. Every `TreeResProof`, `DPLLRefutation`, and `CNFQueryTree` for `lnpCNF n` has at least
   `2 ^ (n - 1)` leaves (and depth/rounds `≥ n - 1`), and every depth-`0` formula `ProverTree`
   has at least `2 ^ (n - 2)` leaves for `n ≥ 2`.
3. For every polynomial `(C, K)`, there exists `n ≥ 2` where `C * D.size ^ K` lies strictly below
   the tree lower bound `2 ^ (n - 2)`. -/
theorem lnp_dagLiar_poly_vs_tree_exp :
    (∀ n : Nat, 1 ≤ n →
      ∃ D : DAGLiarStrategy (lnpCNF n), D.size ≤ 3 * n ^ 3 + 3 * n) ∧
    (∀ n : Nat,
      (∀ t : TreeResProof (lnpCNF n), 2 ^ (n - 1) ≤ t.tree.leaves) ∧
      (∀ d : DPLLRefutation (lnpCNF n),
        2 ^ (n - 1) ≤ d.tree.leaves ∧ n - 1 ≤ dpllDepth d.tree) ∧
      (∀ q : CNFQueryTree (n * n), q.WinsFrom (lnpCNF n) (emptyAssign (n * n)) →
        2 ^ (n - 1) ≤ q.leaves ∧ n - 1 ≤ q.rounds) ∧
      (∀ T : ProverTree, T.AllQueries (fun θ => θ.altDepth = 0) →
        T.WinsFrom (cnfInitState (lnpCNF n)) → 2 ≤ n → 2 ^ (n - 2) ≤ T.leaves)) ∧
    (∀ C K : Nat, ∃ n : Nat, 2 ≤ n ∧
      ∃ D : DAGLiarStrategy (lnpCNF n),
        C * D.size ^ K < 2 ^ (n - 2) ∧
        (∀ q : CNFQueryTree (n * n), q.WinsFrom (lnpCNF n) (emptyAssign (n * n)) →
          C * D.size ^ K < q.leaves) ∧
        (∀ T : ProverTree, T.AllQueries (fun θ => θ.altDepth = 0) →
          T.WinsFrom (cnfInitState (lnpCNF n)) → C * D.size ^ K < T.leaves)) := by
  have hdag : ∀ n : Nat, 1 ≤ n →
      ∃ D : DAGLiarStrategy (lnpCNF n), D.size ≤ 3 * n ^ 3 + 3 * n := by
    intro n hn
    obtain ⟨δ, hδ⟩ := lnpCNF_poly_dagRes_refutation n hn
    obtain ⟨D, hD⟩ := (dagLiarStrategy_equiv_dagRes (lnpCNF n)).2 δ
    exact ⟨D, Nat.le_trans hD hδ⟩
  have htree : ∀ n : Nat,
      (∀ t : TreeResProof (lnpCNF n), 2 ^ (n - 1) ≤ t.tree.leaves) ∧
      (∀ d : DPLLRefutation (lnpCNF n),
        2 ^ (n - 1) ≤ d.tree.leaves ∧ n - 1 ≤ dpllDepth d.tree) ∧
      (∀ q : CNFQueryTree (n * n), q.WinsFrom (lnpCNF n) (emptyAssign (n * n)) →
        2 ^ (n - 1) ≤ q.leaves ∧ n - 1 ≤ q.rounds) ∧
      (∀ T : ProverTree, T.AllQueries (fun θ => θ.altDepth = 0) →
        T.WinsFrom (cnfInitState (lnpCNF n)) → 2 ≤ n → 2 ^ (n - 2) ≤ T.leaves) := by
    intro n
    have hcore := tree_game_lbs_of_treeRes_lb (n := n * n) (cnf := lnpCNF n) (k := n - 1)
      (fun t => (lnpCNF_exp_treeRes_lower_bound n t).1)
    refine ⟨hcore.1, hcore.2.1, hcore.2.2.1, fun T hqT hwT hn => ?_⟩
    have h2 := hcore.2.2.2 T hqT hwT
    have hle := two_pow_pred_le_of_two_pow_le_two_mul (by omega : 1 ≤ n - 1) h2
    simpa [show n - 1 - 1 = n - 2 by omega] using hle
  have hsep : ∀ C K : Nat, ∃ n : Nat, 2 ≤ n ∧
      ∃ D : DAGLiarStrategy (lnpCNF n),
        C * D.size ^ K < 2 ^ (n - 2) ∧
        (∀ q : CNFQueryTree (n * n), q.WinsFrom (lnpCNF n) (emptyAssign (n * n)) →
          C * D.size ^ K < q.leaves) ∧
        (∀ T : ProverTree, T.AllQueries (fun θ => θ.altDepth = 0) →
          T.WinsFrom (cnfInitState (lnpCNF n)) → C * D.size ^ K < T.leaves) := by
    intro C K
    obtain ⟨n, hn, hlt⟩ := poly_lt_two_pow_sub_two 3 C K
    obtain ⟨D, hD⟩ := hdag n (by omega)
    have hpow : C * D.size ^ K ≤ C * (3 * n ^ 3 + 3 * n) ^ K :=
      Nat.mul_le_mul_left C (Nat.pow_le_pow_left hD K)
    have hD_lt : C * D.size ^ K < 2 ^ (n - 2) := Nat.lt_of_le_of_lt hpow hlt
    have h2pow : 2 ^ (n - 2) ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    refine ⟨n, hn, D, hD_lt, fun q hqw => ?_, fun T hqT hwT => ?_⟩
    · exact Nat.lt_of_lt_of_le hD_lt (Nat.le_trans h2pow ((htree n).2.2.1 q hqw).1)
    · exact Nat.lt_of_lt_of_le hD_lt ((htree n).2.2.2 T hqT hwT hn)
  exact ⟨hdag, htree, hsep⟩

/-- **Minimal-Record `DAGLiarStrategy` vs. Tree Liar Games on `gtCNF n`:**
1. For every `n ≥ 1`, `gtCNF n` admits a `DAGLiarStrategy` of size `≤ 3 * n ^ 3 + n`.
2. Every `TreeResProof`, `DPLLRefutation`, and `CNFQueryTree` for `gtCNF n` has at least
   `2 ^ (n - 1)` leaves (and depth/rounds `≥ n - 1`), and every depth-`0` formula `ProverTree`
   has at least `2 ^ (n - 2)` leaves for `n ≥ 2`.
3. For every polynomial `(C, K)`, there exists `n ≥ 2` separating `D.size` polynomially from
   all tree game sizes. -/
theorem gt_dagLiar_poly_vs_tree_exp :
    (∀ n : Nat, 1 ≤ n →
      ∃ D : DAGLiarStrategy (gtCNF n), D.size ≤ 3 * n ^ 3 + n) ∧
    (∀ n : Nat,
      (∀ t : TreeResProof (gtCNF n), 2 ^ (n - 1) ≤ t.tree.leaves) ∧
      (∀ d : DPLLRefutation (gtCNF n),
        2 ^ (n - 1) ≤ d.tree.leaves ∧ n - 1 ≤ dpllDepth d.tree) ∧
      (∀ q : CNFQueryTree (n * n), q.WinsFrom (gtCNF n) (emptyAssign (n * n)) →
        2 ^ (n - 1) ≤ q.leaves ∧ n - 1 ≤ q.rounds) ∧
      (∀ T : ProverTree, T.AllQueries (fun θ => θ.altDepth = 0) →
        T.WinsFrom (cnfInitState (gtCNF n)) → 2 ≤ n → 2 ^ (n - 2) ≤ T.leaves)) ∧
    (∀ C K : Nat, ∃ n : Nat, 2 ≤ n ∧
      ∃ D : DAGLiarStrategy (gtCNF n),
        C * D.size ^ K < 2 ^ (n - 2) ∧
        (∀ q : CNFQueryTree (n * n), q.WinsFrom (gtCNF n) (emptyAssign (n * n)) →
          C * D.size ^ K < q.leaves) ∧
        (∀ T : ProverTree, T.AllQueries (fun θ => θ.altDepth = 0) →
          T.WinsFrom (cnfInitState (gtCNF n)) → C * D.size ^ K < T.leaves)) := by
  have hdag : ∀ n : Nat, 1 ≤ n →
      ∃ D : DAGLiarStrategy (gtCNF n), D.size ≤ 3 * n ^ 3 + n := by
    intro n hn
    obtain ⟨π, hπ⟩ := gtCNF_regularRes_poly_refutation n hn
    obtain ⟨D, hD⟩ := regularRes_to_dagLiarStrategy π
    exact ⟨D, Nat.le_trans hD hπ⟩
  have htree : ∀ n : Nat,
      (∀ t : TreeResProof (gtCNF n), 2 ^ (n - 1) ≤ t.tree.leaves) ∧
      (∀ d : DPLLRefutation (gtCNF n),
        2 ^ (n - 1) ≤ d.tree.leaves ∧ n - 1 ≤ dpllDepth d.tree) ∧
      (∀ q : CNFQueryTree (n * n), q.WinsFrom (gtCNF n) (emptyAssign (n * n)) →
        2 ^ (n - 1) ≤ q.leaves ∧ n - 1 ≤ q.rounds) ∧
      (∀ T : ProverTree, T.AllQueries (fun θ => θ.altDepth = 0) →
        T.WinsFrom (cnfInitState (gtCNF n)) → 2 ≤ n → 2 ^ (n - 2) ≤ T.leaves) := by
    intro n
    have hcore := tree_game_lbs_of_treeRes_lb (n := n * n) (cnf := gtCNF n) (k := n - 1)
      (fun t => (gtCNF_treeRes_exp_lower_bound n t).1)
    refine ⟨hcore.1, hcore.2.1, hcore.2.2.1, fun T hqT hwT hn => ?_⟩
    have h2 := hcore.2.2.2 T hqT hwT
    have hle := two_pow_pred_le_of_two_pow_le_two_mul (by omega : 1 ≤ n - 1) h2
    simpa [show n - 1 - 1 = n - 2 by omega] using hle
  have hsep : ∀ C K : Nat, ∃ n : Nat, 2 ≤ n ∧
      ∃ D : DAGLiarStrategy (gtCNF n),
        C * D.size ^ K < 2 ^ (n - 2) ∧
        (∀ q : CNFQueryTree (n * n), q.WinsFrom (gtCNF n) (emptyAssign (n * n)) →
          C * D.size ^ K < q.leaves) ∧
        (∀ T : ProverTree, T.AllQueries (fun θ => θ.altDepth = 0) →
          T.WinsFrom (cnfInitState (gtCNF n)) → C * D.size ^ K < T.leaves) := by
    intro C K
    obtain ⟨n, hn, hlt⟩ := poly_lt_two_pow_sub_two 3 C K
    obtain ⟨D, hD⟩ := hdag n (by omega)
    have hD_bnd : D.size ≤ 3 * n ^ 3 + 3 * n := by omega
    have hpow : C * D.size ^ K ≤ C * (3 * n ^ 3 + 3 * n) ^ K :=
      Nat.mul_le_mul_left C (Nat.pow_le_pow_left hD_bnd K)
    have hD_lt : C * D.size ^ K < 2 ^ (n - 2) := Nat.lt_of_le_of_lt hpow hlt
    have h2pow : 2 ^ (n - 2) ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    refine ⟨n, hn, D, hD_lt, fun q hqw => ?_, fun T hqT hwT => ?_⟩
    · exact Nat.lt_of_lt_of_le hD_lt (Nat.le_trans h2pow ((htree n).2.2.1 q hqw).1)
    · exact Nat.lt_of_lt_of_le hD_lt ((htree n).2.2.2 T hqT hwT hn)
  exact ⟨hdag, htree, hsep⟩

/-- **DAG Memory/Width vs. Tree Clause-Space Separation on `pebXorCNF`:**
For every target clause-space threshold `W`, the `6`-CNF pebbling-XOR formula
`pebXorCNF (treePebDAG (2 * W + 2) _)` simultaneously admits:
1. a linear-size minimal-record `DAGLiarStrategy` (`≤ 26 * G.numVerts + 6`, mirroring the
   width-`≤ 6` DAG refutation), while
2. every clause-space refutation (`ResConfigProof` and `ResSpaceProof`) requires clause space
   strictly greater than `W`, and by Esteban–Torán every `TreeResProof` requires
   `W < Nat.clog 2 (t.tree.size + 1) + 2` (so `2 ^ (W - 2) ≤ t.tree.size` for `2 ≤ W`). -/
theorem pebXor_dagLiar_linear_vs_clauseSpace (W : Nat) :
    let h := 2 * W + 2
    let hh : 1 ≤ h := by omega
    let G := treePebDAG h hh
    cnfWidth (pebXorCNF G) ≤ 6 ∧
    (pebXorCNF G).Unsatisfiable ∧
    (∃ D : DAGLiarStrategy (pebXorCNF G), D.size ≤ 26 * G.numVerts + 6) ∧
    (∀ π : ResConfigProof (pebXorCNF G), W < π.clauseSpace) ∧
    (∀ π : ResSpaceProof (pebXorCNF G), W < resClauseSpace π) ∧
    (∀ t : TreeResProof (pebXorCNF G),
      W < Nat.clog 2 (t.tree.size + 1) + 2 ∧ (2 ≤ W → 2 ^ (W - 2) ≤ t.tree.size)) := by
  intro h hh G
  obtain ⟨hw, hunsat, _, ⟨pDag, hDag_sz, _⟩, hcfg_lb, hsp_lb⟩ :=
    clauseSpace_strictly_exceeds_width_with_witness W
  obtain ⟨D, hD⟩ := (dagLiarStrategy_equiv_dagRes (pebXorCNF G)).2 pDag
  have htree_lb : ∀ t : TreeResProof (pebXorCNF G),
      W < Nat.clog 2 (t.tree.size + 1) + 2 ∧ (2 ≤ W → 2 ^ (W - 2) ≤ t.tree.size) := by
    intro t
    obtain ⟨π_cfg, hπ_cs, _⟩ := resolution_space_time_width_grand_atlas.2.1 t
    have hW := hcfg_lb π_cfg
    have hclog : W < Nat.clog 2 (t.tree.size + 1) + 2 := Nat.lt_of_lt_of_le hW hπ_cs
    refine ⟨hclog, fun hW2 => ?_⟩
    have hlt_clog : W - 2 < Nat.clog 2 (t.tree.size + 1) := by omega
    have hlt_pow : 2 ^ (W - 2) < t.tree.size + 1 :=
      Nat.lt_of_not_ge fun hle => by
        have hclog_le := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hle
        omega
    omega
  exact ⟨hw, hunsat, ⟨D, Nat.le_trans hD hDag_sz⟩, hcfg_lb, hsp_lb, htree_lb⟩

/-- **DAG Liar Games Exponentially Beat Tree Liar Games (`dag_liar_game_beats_tree_liar_game`):**
Unites the polynomial-vs-exponential DAG-vs-tree separations on `lnpCNF` and `gtCNF` with the
linear-DAG-memory / constant-width vs. unbounded clause-space separation on `pebXorCNF`. -/
theorem dag_liar_game_beats_tree_liar_game :
    (∀ C K : Nat, ∃ n : Nat, 2 ≤ n ∧
      ∃ D : DAGLiarStrategy (lnpCNF n),
        C * D.size ^ K < 2 ^ (n - 2) ∧
        (∀ q : CNFQueryTree (n * n), q.WinsFrom (lnpCNF n) (emptyAssign (n * n)) →
          C * D.size ^ K < q.leaves) ∧
        (∀ T : ProverTree, T.AllQueries (fun θ => θ.altDepth = 0) →
          T.WinsFrom (cnfInitState (lnpCNF n)) → C * D.size ^ K < T.leaves)) ∧
    (∀ C K : Nat, ∃ n : Nat, 2 ≤ n ∧
      ∃ D : DAGLiarStrategy (gtCNF n),
        C * D.size ^ K < 2 ^ (n - 2) ∧
        (∀ q : CNFQueryTree (n * n), q.WinsFrom (gtCNF n) (emptyAssign (n * n)) →
          C * D.size ^ K < q.leaves) ∧
        (∀ T : ProverTree, T.AllQueries (fun θ => θ.altDepth = 0) →
          T.WinsFrom (cnfInitState (gtCNF n)) → C * D.size ^ K < T.leaves)) ∧
    (∀ W : Nat,
      let h := 2 * W + 2
      let hh : 1 ≤ h := by omega
      let G := treePebDAG h hh
      cnfWidth (pebXorCNF G) ≤ 6 ∧
      (∃ D : DAGLiarStrategy (pebXorCNF G), D.size ≤ 26 * G.numVerts + 6) ∧
      (∀ π : ResConfigProof (pebXorCNF G), W < π.clauseSpace) ∧
      (∀ t : TreeResProof (pebXorCNF G), W < Nat.clog 2 (t.tree.size + 1) + 2)) :=
  ⟨lnp_dagLiar_poly_vs_tree_exp.2.2,
   gt_dagLiar_poly_vs_tree_exp.2.2,
   fun W =>
     let h := pebXor_dagLiar_linear_vs_clauseSpace W
     ⟨h.1, h.2.2.1, h.2.2.2.1, fun t => (h.2.2.2.2.2 t).1⟩⟩

end PNP.PropositionalLiarGames
