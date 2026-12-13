/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Ring
import PNP.WeaklyLinearResolutionCore

/-!
# Linear Hypergraphs, Vandermonde Construction, & Exponential Width/Size Bounds (SCH10 §2)

Formalizes Section 2 (`Theorem 1.2` and `Lemmas 2.1–2.4`) of Dominik Scheder,
*Unsatisfiable Linear CNF Formulas Are Large and Complex* (`https://arxiv.org/abs/0905.1587`,
STACS 2010, `https://doi.org/10.4230/LIPIcs.STACS.2010.2490`):

1. **Hypergraph Density to Unsatisfiable Linear `k`-CNF (`Lemma 2.1`):**
   - Pure finite-counting proof (`lemma2_1_dense_hg_to_unsat_linear_cnf`): every `k`-uniform
     linear hypergraph with `n` vertices and `m ≥ max 1 (n * 2^k)` edges admits a literal-sign
     orientation yielding an unsatisfiable linear `k`-CNF with `m` clauses.
2. **Guarded Vandermonde Construction & `[SCH10-E2]` Counterexamples (`Lemma 2.2`):**
   - Formalizes Eq. `(2.1)` over any finite field `F` with `2 ≤ k` and an injective evaluation
     map `α : Fin k → F` (`vandermondeLinearHG`), proving `k`-uniformity, linearity, and exact
     edge count `(Fintype.card F) ^ 2` via `Polynomial F` dual annihilation.
   - Proves the general integer Plotkin bound (`linear_hg_plotkin_bound`) refuting `(q, k) =
     (2, 4), (2, 5), (3, 7)` (`sch10_e2_plotkin_counterexamples`), plus the `GF(4)` `char < k ≤ q`
     collision witness on `1..3` vs. distinct elements (`gf4_char_lt_k_collision_and_fix`).
3. **Constructive Lopsided LLL, `Lemma 2.3`, Welzl `Lemma 2.4`, & `Theorem 1.2` (`[SCH10-E3]`):**
   - Proves the `0`-BB variable-model Lopsided Lovász Local Lemma (`lopsided_lll_kcnf_sat`)
     giving `SatAtMaxOcc k (foccLB k)` whenever `3 * (k * d + 1) ≤ 2^k`.
   - Proves `Lemma 2.3` (`lemma2_3_weaklyLinear_sat_of_few_highOcc`), Welzl's `(d, d)`-rich linear
     hypergraph bound `Lemma 2.4` (`lemma2_4_rich_linear_hg_edges`, plus tight `K_{d+1}`),
     `Theorem 1.2` lower (`2 ≤ k`) and Bertrand-prime upper (`1 ≤ k`) bounds, and `[SCH10-E3]`
     `k = 0` / `k = 1` boundary refutations.
-/

set_option autoImplicit false

namespace PNP.WeaklyLinearExpWidthCore

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution
open PNP.WeaklyLinearResolutionCore

/-! ## Section 1: Uniform Linear Hypergraphs & `Lemma 2.1` -/

/-- A hypergraph `E` on vertex type `V` is `k`-uniform if every hyperedge has size `k`. -/
def IsUniformHG {V : Type*} [DecidableEq V] (k : Nat) (E : Finset (Finset V)) : Prop :=
  ∀ e ∈ E, e.card = k

/-- A hypergraph `E` on `V` is linear if any two distinct edges share at most `1` vertex. -/
def IsLinearHG {V : Type*} [DecidableEq V] (E : Finset (Finset V)) : Prop :=
  ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1

/-- Degree of vertex `v` in hypergraph `E`. -/
def hgDeg {V : Type*} [DecidableEq V] (E : Finset (Finset V)) (v : V) : Nat :=
  (E.filter (fun e => v ∈ e)).card

/-- A hypergraph `E` on `V` is `(j, d)`-rich if at least `j` vertices have degree `≥ d`. -/
def IsRichHG {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)) (j d : Nat) : Prop :=
  j ≤ (Finset.univ.filter (fun v : V => d ≤ hgDeg E v)).card

-- Helper arithmetic for Lemma 2.1: `(a + 1) ^ (a + 1) > 2 * a ^ (a + 1)` for `a ≥ 1`.
private theorem succ_pow_ge_add_mul (a : Nat) :
    ∀ n : Nat, 1 ≤ n → a ^ n + n * a ^ (n - 1) ≤ (a + 1) ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
      have h1 : (a + 1) ^ (m + 1) = (a + 1) * (a + 1) ^ m := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have h2 : (a + 1) * (a ^ m + m * a ^ (m - 1)) ≤ (a + 1) ^ (m + 1) := by
        rw [h1]
        exact Nat.mul_le_mul_left (a + 1) ih
      have hpow_m : a * a ^ (m - 1) = a ^ m := by
        calc a * a ^ (m - 1) = a ^ (m - 1) * a := Nat.mul_comm _ _
          _ = a ^ (m - 1 + 1) := (Nat.pow_succ _ _).symm
          _ = a ^ m := by rw [Nat.sub_add_cancel hm]
      have hexp : (a + 1) * (a ^ m + m * a ^ (m - 1)) =
          a ^ (m + 1) + (m + 1) * a ^ m + m * a ^ (m - 1) := by
        calc (a + 1) * (a ^ m + m * a ^ (m - 1))
            = a * a ^ m + a * (m * a ^ (m - 1)) + a ^ m + m * a ^ (m - 1) := by ring
          _ = a ^ (m + 1) + m * (a * a ^ (m - 1)) + a ^ m + m * a ^ (m - 1) := by
              rw [Nat.pow_succ, Nat.mul_comm (a ^ m) a, Nat.mul_left_comm]
          _ = a ^ (m + 1) + m * a ^ m + a ^ m + m * a ^ (m - 1) := by rw [hpow_m]
          _ = a ^ (m + 1) + (m + 1) * a ^ m + m * a ^ (m - 1) := by ring
      have hm_sub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
      rw [hm_sub]
      omega

private theorem two_mul_pred_pow_lt_pow {K : Nat} (hK : 2 ≤ K) :
    2 * (K - 1) ^ K < K ^ K := by
  set a := K - 1
  have ha : 1 ≤ a := by omega
  have hKa : K = a + 1 := by omega
  rw [hKa]
  have hge := succ_pow_ge_add_mul a (a + 1) (by omega)
  rw [Nat.add_sub_cancel] at hge
  have hapos : 0 < a ^ a := Nat.pow_pos ha
  have hpow : a ^ (a + 1) = a * a ^ a := by rw [Nat.pow_succ, Nat.mul_comm]
  have hsum : a ^ (a + 1) + (a + 1) * a ^ a = 2 * a ^ (a + 1) + a ^ a := by
    rw [hpow]
    ring
  omega

private theorem lemma2_1_count_lt {n k m : Nat} (hm : 1 ≤ m) (hnm : n * 2 ^ k ≤ m) :
    2 ^ n * (2 ^ k - 1) ^ m < (2 ^ k) ^ m := by
  by_cases hk0 : k = 0
  · subst hk0
    have h0 : (2 ^ 0 - 1 : Nat) ^ m = 0 := by
      rw [show (2 ^ 0 - 1 : Nat) = 0 by decide, Nat.zero_pow (by omega)]
    rw [h0, Nat.mul_zero]
    exact Nat.pow_pos (by decide)
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    set K := 2 ^ k
    have hK2 : 2 ≤ K := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk1
    have hbase : 2 * (K - 1) ^ K < K ^ K := two_mul_pred_pow_lt_pow hK2
    by_cases hn0 : n = 0
    · subst hn0
      rw [Nat.pow_zero, Nat.one_mul]
      exact Nat.pow_lt_pow_left (by omega) (by omega)
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hpow_n : (2 * (K - 1) ^ K) ^ n < (K ^ K) ^ n :=
        Nat.pow_lt_pow_left hbase (by omega)
      have hlhs : (2 * (K - 1) ^ K) ^ n = 2 ^ n * (K - 1) ^ (n * K) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm K n]
      have hrhs : (K ^ K) ^ n = K ^ (n * K) := by
        rw [← Nat.pow_mul, Nat.mul_comm K n]
      rw [hlhs, hrhs] at hpow_n
      have hsub : (K - 1) ^ (m - n * K) ≤ K ^ (m - n * K) :=
        Nat.pow_le_pow_left (Nat.sub_le K 1) _
      have hkm_pos : 0 < K ^ (m - n * K) := Nat.pow_pos (by omega)
      calc 2 ^ n * (K - 1) ^ m
          = 2 ^ n * ((K - 1) ^ (n * K) * (K - 1) ^ (m - n * K)) := by
            rw [← Nat.pow_add, Nat.add_sub_of_le hnm]
        _ = (2 ^ n * (K - 1) ^ (n * K)) * (K - 1) ^ (m - n * K) := by ring
        _ ≤ (2 ^ n * (K - 1) ^ (n * K)) * K ^ (m - n * K) :=
            Nat.mul_le_mul_left _ hsub
        _ < K ^ (n * K) * K ^ (m - n * K) :=
            Nat.mul_lt_mul_of_pos_right hpow_n hkm_pos
        _ = K ^ m := by rw [← Nat.pow_add, Nat.add_sub_of_le hnm]

/-- Build a clean signed clause from hyperedge `e : Finset (Fin n)` and sign function `s`. -/
def signedClauseOfEdge {n : Nat} (e : Finset (Fin n)) (s : Fin n → Bool) : Clause n :=
  (e.sort (· ≤ ·)).map (fun v => ⟨v, s v⟩)

/-- `signedClauseOfEdge e s` is clean. -/
theorem signedClauseOfEdge_clean {n : Nat} (e : Finset (Fin n)) (s : Fin n → Bool) :
    clauseIsClean (signedClauseOfEdge e s) := by
  dsimp only [clauseIsClean, signedClauseOfEdge]
  rw [List.map_map]
  simp [Function.comp_def, Finset.sort_nodup]

/-- `clauseVars (signedClauseOfEdge e s) = e`. -/
theorem signedClauseOfEdge_vars {n : Nat} (e : Finset (Fin n)) (s : Fin n → Bool) :
    clauseVars (signedClauseOfEdge e s) = e := by
  ext v
  simp only [mem_clauseVars_iff, signedClauseOfEdge, List.mem_map, Finset.mem_sort]
  constructor
  · rintro ⟨l, ⟨u, hu, rfl⟩, rfl⟩; exact hu
  · intro hv; exact ⟨⟨v, s v⟩, ⟨v, hv, rfl⟩, rfl⟩

/-- `signedClauseOfEdge e s` has size `e.card`. -/
theorem signedClauseOfEdge_card {n : Nat} (e : Finset (Fin n)) (s : Fin n → Bool) :
    (signedClauseOfEdge e s).toFinset.card = e.card := by
  change (clauseLitSet (signedClauseOfEdge e s)).card = e.card
  rw [clauseIsClean_litSet_card (signedClauseOfEdge_clean e s)]
  dsimp only [signedClauseOfEdge]
  rw [List.length_map, Finset.length_sort]

/-- Evaluating `signedClauseOfEdge e s` under `a` returns `true` iff `∃ v ∈ e, s v = a v`. -/
theorem signedClauseOfEdge_eval_iff {n : Nat} (e : Finset (Fin n)) (s : Fin n → Bool)
    (a : Assignment n) :
    Clause.eval (signedClauseOfEdge e s) a = true ↔ ∃ v ∈ e, s v = a v := by
  rw [Clause.eval_eq_true_iff]
  simp only [signedClauseOfEdge, List.mem_map, Finset.mem_sort]
  constructor
  · rintro ⟨l, ⟨v, hv, rfl⟩, hev⟩
    exact ⟨v, hv, (beq_iff_eq.mp hev).symm⟩
  · rintro ⟨v, hv, heq⟩
    exact ⟨⟨v, s v⟩, ⟨v, hv, rfl⟩, beq_iff_eq.mpr heq.symm⟩

private theorem card_signFuncs_falsifying {n k : Nat} (e : Finset (Fin n)) (he : e.card = k)
    (a : Assignment n) :
    (Finset.univ.filter (fun s : Fin n → Bool => ∀ v ∈ e, s v = !(a v))).card = 2 ^ (n - k) := by
  let T := Finset.univ.filter (fun s : Fin n → Bool => ∀ v ∈ e, s v = !(a v))
  have hEqv : T ≃ ({v : Fin n // v ∉ e} → Bool) :=
    { toFun := fun s v => s.1 v.1
      invFun := fun g => ⟨fun v => if hv : v ∈ e then !(a v) else g ⟨v, hv⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => by simp [hv]⟩⟩
      left_inv := fun ⟨s, hs⟩ => by
        ext v
        have hs' := (Finset.mem_filter.mp hs).2
        by_cases hv : v ∈ e
        · simp [hv, hs' v hv]
        · simp [hv]
      right_inv := fun g => by
        ext ⟨v, hv⟩
        simp [hv] }
  have hcard : Fintype.card T = Fintype.card ({v : Fin n // v ∉ e} → Bool) :=
    Fintype.card_congr hEqv
  rw [Fintype.card_coe] at hcard
  rw [hcard, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl]
  rw [Fintype.card_fin, Fintype.card_coe, he]

private theorem card_signFuncs_sat {n k : Nat} (e : Finset (Fin n)) (he : e.card = k)
    (a : Assignment n) :
    (Finset.univ.filter (fun s : Fin n → Bool => ∃ v ∈ e, s v = a v)).card =
      2 ^ (n - k) * (2 ^ k - 1) := by
  let S := Finset.univ.filter (fun s : Fin n → Bool => ∃ v ∈ e, s v = a v)
  let T := Finset.univ.filter (fun s : Fin n → Bool => ∀ v ∈ e, s v = !(a v))
  have hdisj : Disjoint S T := Finset.disjoint_filter.mpr fun s _ ⟨v, hv, hsv⟩ hall => by
    have hbad := hall v hv
    rw [hsv] at hbad
    cases ha : a v <;> rw [ha] at hbad <;> cases hbad
  have hunion : S ∪ T = Finset.univ := by
    ext s
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, S, T]
    by_cases hex : ∃ v ∈ e, s v = a v
    · exact Or.inl hex
    · refine Or.inr fun v hv => ?_
      push Not at hex
      have hne := hex v hv
      cases ha : a v <;> cases hs : s v <;> simp_all
  have hsum : S.card + T.card = 2 ^ n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hT := card_signFuncs_falsifying e he a
  have hkn : k ≤ n := by rw [← he]; exact le_trans (Finset.card_le_univ e) (by simp)
  have h2n : 2 ^ n = 2 ^ (n - k) * 2 ^ k := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hkn]
  have hpos : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
  have hmul : 2 ^ (n - k) * 2 ^ k = 2 ^ (n - k) * (2 ^ k - 1) + 2 ^ (n - k) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    have hle : 2 ^ (n - k) ≤ 2 ^ (n - k) * 2 ^ k := Nat.le_mul_of_pos_right _ hpos
    omega
  rw [hT, h2n, hmul] at hsum
  exact Nat.add_right_cancel hsum

/-- **Scheder `Lemma 2.1` (Dense Linear Hypergraph → Unsatisfiable Linear `k`-CNF):**
Every `k`-uniform linear hypergraph `E` on `Fin n` with `1 ≤ E.card` and `n * 2 ^ k ≤ E.card`
can be oriented by literal negations into an unsatisfiable linear `k`-CNF with `E.card` distinct
clauses. -/
theorem lemma2_1_dense_hg_to_unsat_linear_cnf {n k : Nat}
    {E : Finset (Finset (Fin n))} (hU : IsUniformHG k E) (hL : IsLinearHG E)
    (hm : 1 ≤ E.card) (hn : n * 2 ^ k ≤ E.card) :
    ∃ F : CNF n, F.length = E.card ∧ IsKCNF k F ∧ IsLinearCNF F ∧
      (F.map List.toFinset).Nodup ∧ CNF.Unsatisfiable F := by
  let EdgeT := { e : Finset (Fin n) // e ∈ E }
  let S (e : EdgeT) (a : Assignment n) : Finset (Fin n → Bool) :=
    Finset.univ.filter (fun s : Fin n → Bool => ∃ v ∈ e.1, s v = a v)
  let satOf (a : Assignment n) : Finset (EdgeT → (Fin n → Bool)) :=
    Fintype.piFinset (fun e => S e a)
  let badAll : Finset (EdgeT → (Fin n → Bool)) :=
    Finset.univ.filter (fun σ => ∃ a : Assignment n, σ ∈ satOf a)
  have hbad_sub : badAll ⊆ Finset.univ.biUnion satOf := by
    intro σ hσ
    rcases (Finset.mem_filter.mp hσ).2 with ⟨a, ha⟩
    exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, ha⟩
  have hsat_card : ∀ a : Assignment n,
      (satOf a).card = (2 ^ (n - k) * (2 ^ k - 1)) ^ E.card := by
    intro a
    dsimp only [satOf]
    rw [Fintype.card_piFinset]
    have hconst : ∀ e : EdgeT, (S e a).card = 2 ^ (n - k) * (2 ^ k - 1) := fun e =>
      card_signFuncs_sat e.1 (hU e.1 e.2) a
    simp only [hconst, Finset.prod_const, Finset.card_univ]
    congr 1
    exact Fintype.card_coe E
  have hkn : k ≤ n := by
    obtain ⟨e, he⟩ := Finset.card_pos.mp hm
    rw [← hU e he]
    exact le_trans (Finset.card_le_univ e) (by simp)
  have hbad_lt : badAll.card < (Finset.univ : Finset (EdgeT → (Fin n → Bool))).card := by
    have h1 : badAll.card ≤ ∑ a : Assignment n, (satOf a).card :=
      le_trans (Finset.card_le_card hbad_sub) Finset.card_biUnion_le
    have h2 : ∑ a : Assignment n, (satOf a).card =
        2 ^ n * (2 ^ (n - k) * (2 ^ k - 1)) ^ E.card := by
      simp only [hsat_card, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, smul_eq_mul]
    have h3 : 2 ^ n * (2 ^ (n - k) * (2 ^ k - 1)) ^ E.card < (2 ^ n) ^ E.card := by
      have h2n : 2 ^ n = 2 ^ (n - k) * 2 ^ k := by
        rw [← Nat.pow_add, Nat.sub_add_cancel hkn]
      rw [Nat.mul_pow, ← Nat.mul_assoc, Nat.mul_comm (2 ^ n) _, Nat.mul_assoc]
      have hpow_pos : 0 < (2 ^ (n - k)) ^ E.card := Nat.pow_pos (Nat.pow_pos (by decide))
      conv_rhs => rw [h2n, Nat.mul_pow]
      exact Nat.mul_lt_mul_of_pos_left (lemma2_1_count_lt hm hn) hpow_pos
    have huniv : (Finset.univ : Finset (EdgeT → (Fin n → Bool))).card = (2 ^ n) ^ E.card := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, Fintype.card_coe]
    omega
  have hne_comp : (Finset.univ \ badAll).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff]
    have hsub : badAll ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.inter_eq_left.mpr hsub]
    omega
  obtain ⟨σ, hσ⟩ := hne_comp
  have hσ_not_bad : σ ∉ badAll := (Finset.mem_sdiff.mp hσ).2
  let F : CNF n := E.attach.toList.map (fun e => signedClauseOfEdge e.1 (σ e))
  refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [F]
    rw [List.length_map, Finset.length_toList, Finset.card_attach]
  · intro c hc
    rcases List.mem_map.mp hc with ⟨e, _, rfl⟩
    exact ⟨signedClauseOfEdge_clean e.1 (σ e), by rw [signedClauseOfEdge_card, hU e.1 e.2]⟩
  · refine ⟨fun c hc => ?_, fun c₁ hc₁ c₂ hc₂ hne => ?_⟩
    · rcases List.mem_map.mp hc with ⟨e, _, rfl⟩
      exact signedClauseOfEdge_clean e.1 (σ e)
    · rcases List.mem_map.mp hc₁ with ⟨e₁, _, rfl⟩
      rcases List.mem_map.mp hc₂ with ⟨e₂, _, rfl⟩
      rw [signedClauseOfEdge_vars, signedClauseOfEdge_vars]
      have hne_e : e₁.1 ≠ e₂.1 := fun heq => by
        apply hne
        have heq_sub : e₁ = e₂ := Subtype.ext heq
        subst heq_sub
        rfl
      exact hL e₁.1 e₁.2 e₂.1 e₂.2 hne_e
  · dsimp only [F]
    rw [List.map_map]
    refine List.Nodup.map ?_ (Finset.nodup_toList E.attach)
    intro e₁ e₂ heq
    dsimp only [Function.comp_def] at heq
    have hv : clauseVars (signedClauseOfEdge e₁.1 (σ e₁)) =
        clauseVars (signedClauseOfEdge e₂.1 (σ e₂)) := by
      have hcv : ∀ c : Clause n, clauseVars c = clauseSetVars c.toFinset := fun c => by
        ext v
        simp only [clauseVars, clauseSetVars, Finset.mem_image, List.mem_toFinset, List.mem_map]
      rw [hcv, hcv, heq]
    rw [signedClauseOfEdge_vars, signedClauseOfEdge_vars] at hv
    exact Subtype.ext hv
  · intro a
    cases hcnf : CNF.eval F a with
    | false => rfl
    | true =>
        exfalso
        apply hσ_not_bad
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ?_⟩
        refine Fintype.mem_piFinset.mpr fun e => ?_
        have hmem : signedClauseOfEdge e.1 (σ e) ∈ F :=
          List.mem_map.mpr ⟨e, Finset.mem_toList.mpr (Finset.mem_attach E e), rfl⟩
        have hcev := (CNF.eval_eq_true_iff F a).mp hcnf _ hmem
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (signedClauseOfEdge_eval_iff e.1 (σ e) a).mp hcev⟩

/-! ## Section 2: Guarded Vandermonde Construction (`Lemma 2.2`, `[SCH10-E2]`) & Plotkin Bounds -/

/-- Vandermonde parity-check equations `(2.1)` of Scheder `Lemma 2.2` over a field `F`,
parameterized by `k` evaluation points `α : Fin k → F`:
`∑_{j < k} (α j)^r * x j = 0` for every `0 ≤ r < k - 2`. -/
def vandermondeEq21 {F : Type*} [Field F] (k : Nat) (α : Fin k → F) (x : Fin k → F) : Prop :=
  ∀ r : Fin (k - 2), ∑ j : Fin k, (α j) ^ r.val * x j = 0

/-- Decidability of `vandermondeEq21` over fields with decidable equality. -/
instance decidableVandermondeEq21 {F : Type*} [Field F] [DecidableEq F]
    (k : Nat) (α : Fin k → F) (x : Fin k → F) : Decidable (vandermondeEq21 k α x) :=
  inferInstanceAs (Decidable (∀ r : Fin (k - 2), ∑ j : Fin k, (α j) ^ r.val * x j = 0))

/-- Hyperedge corresponding to solution vector `x : Fin k → F` inside `Fin k × F`. -/
def vandermondeEdge {F : Type*} [DecidableEq F] (k : Nat) (x : Fin k → F) :
    Finset (Fin k × F) :=
  Finset.univ.image (fun j : Fin k => (j, x j))

/-- Full hypergraph edge family of Scheder's guarded `Lemma 2.2` inside `Fin k × F`. -/
def vandermondeLinearHG {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (k : Nat) (α : Fin k → F) : Finset (Finset (Fin k × F)) :=
  (Finset.univ.filter (fun x : Fin k → F => vandermondeEq21 k α x)).image (vandermondeEdge k)

/-- Every `vandermondeEdge k x` has cardinality `k`. -/
theorem vandermondeEdge_card {F : Type*} [DecidableEq F] (k : Nat) (x : Fin k → F) :
    (vandermondeEdge k x).card = k := by
  dsimp only [vandermondeEdge]
  rw [Finset.card_image_of_injective _ fun j₁ j₂ h => (Prod.mk.inj h).1, Finset.card_univ,
    Fintype.card_fin]

/-- Two `vandermondeEdge`s are equal iff their defining vectors are equal. -/
theorem vandermondeEdge_injective {F : Type*} [DecidableEq F] (k : Nat) :
    Function.Injective (vandermondeEdge (F := F) k) := by
  intro x y hxy
  ext j
  have hm : (j, x j) ∈ vandermondeEdge k y := by
    rw [← hxy]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  rcases Finset.mem_image.mp hm with ⟨j', _, hpair⟩
  have hj := (Prod.mk.inj hpair).1
  subst hj
  exact (Prod.mk.inj hpair).2.symm

-- Core Vandermonde uniqueness over any field `F` when `β : I → F` is injective.
private theorem vandermonde_hom_injective {F : Type*} [Field F] [DecidableEq F]
    {I : Type*} [Fintype I] [DecidableEq I]
    {β : I → F} (hβ : Function.Injective β) (d : Nat) (hd : Fintype.card I = d)
    (y : I → F) (hy : ∀ r : Fin d, ∑ i : I, (β i) ^ r.val * y i = 0) :
    ∀ i : I, y i = 0 := by
  classical
  intro i₀
  by_cases hd0 : d = 0
  · subst hd0
    have hI0 : Fintype.card I = 0 := hd
    exact False.elim ((Fintype.card_eq_zero_iff.mp hI0).false i₀)
  · let P : Polynomial F :=
      ∏ i ∈ Finset.univ.erase i₀, (Polynomial.X - Polynomial.C (β i))
    have hdeg : P.natDegree < d := by
      have hcard_erase : (Finset.univ.erase i₀).card = d - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, hd]
      have hnd : P.natDegree ≤ (Finset.univ.erase i₀).card := by
        calc P.natDegree
            ≤ ∑ i ∈ Finset.univ.erase i₀, (Polynomial.X - Polynomial.C (β i)).natDegree :=
              Polynomial.natDegree_prod_le _ _
          _ ≤ ∑ _i ∈ Finset.univ.erase i₀, 1 := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [Polynomial.natDegree_X_sub_C]
          _ = (Finset.univ.erase i₀).card := by simp
      omega
    have hsum_P : ∑ i : I, y i * P.eval (β i) = 0 := by
      have hexp : ∀ i : I, P.eval (β i) = ∑ r : Fin d, P.coeff r.val * (β i) ^ r.val := by
        intro i
        rw [Polynomial.eval_eq_sum_range' hdeg,
          ← Fin.sum_univ_eq_sum_range (fun r => P.coeff r * (β i) ^ r) d]
      simp_rw [hexp, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hrew : (∑ i : I, y i * (P.coeff r.val * (β i) ^ r.val)) =
          P.coeff r.val * ∑ i : I, (β i) ^ r.val * y i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hrew, hy r, mul_zero]
    have hterm : ∀ i : I, i ≠ i₀ → y i * P.eval (β i) = 0 := by
      intro i hne
      have hmem : i ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩
      have hev : P.eval (β i) = 0 := by
        dsimp only [P]
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero hmem (by simp)
      rw [hev, mul_zero]
    have hsplit : ∑ i : I, y i * P.eval (β i) = y i₀ * P.eval (β i₀) := by
      rw [← Finset.add_sum_erase Finset.univ (fun i => y i * P.eval (β i)) (Finset.mem_univ i₀)]
      have hrest : ∑ i ∈ Finset.univ.erase i₀, y i * P.eval (β i) = 0 :=
        Finset.sum_eq_zero fun i hi => hterm i (Finset.mem_erase.mp hi).1
      rw [hrest, add_zero]
    rw [hsplit] at hsum_P
    have hPne : P.eval (β i₀) ≠ 0 := by
      dsimp only [P]
      rw [Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
      exact fun heq => hne (hβ heq).symm
    exact (mul_eq_zero.mp hsum_P).resolve_right hPne

/-- Fixing any two distinct coordinates `i₁ ≠ i₂` and values `u₁, u₂ : F` uniquely determines
a solution `x : Fin k → F` of Eq. `(2.1)` (`[SCH10-E2]` guarded `Lemma 2.2` core). -/
theorem vandermonde_unique_of_two {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k : Nat} (hk : 2 ≤ k) {α : Fin k → F} (hα : Function.Injective α)
    {i₁ i₂ : Fin k} (hne : i₁ ≠ i₂) (u₁ u₂ : F) :
    ∃! x : Fin k → F, vandermondeEq21 k α x ∧ x i₁ = u₁ ∧ x i₂ = u₂ := by
  classical
  let Rest := { j : Fin k // j ≠ i₁ ∧ j ≠ i₂ }
  have hcard_rest : Fintype.card Rest = k - 2 := by
    let S : Finset (Fin k) := (Finset.univ.erase i₁).erase i₂
    have hS_eq : S = Finset.univ.filter (fun j : Fin k => j ≠ i₁ ∧ j ≠ i₂) := by
      ext j
      simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, and_true, true_and]
      tauto
    have hScard : S.card = k - 2 := by
      have hi₂_mem : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      rw [show S = (Finset.univ.erase i₁).erase i₂ from rfl, Finset.card_erase_of_mem hi₂_mem,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    rw [Fintype.card_subtype, ← hS_eq, hScard]
  let L : (Rest → F) → (Fin (k - 2) → F) := fun y r =>
    ∑ m : Rest, (α m.1) ^ r.val * y m
  have hL_inj : Function.Injective L := by
    intro y₁ y₂ heq
    have hdiff : ∀ r : Fin (k - 2), ∑ m : Rest, (α m.1) ^ r.val * (y₁ m - y₂ m) = 0 := by
      intro r
      have hr := congrFun heq r
      have hsub : (∑ m : Rest, (α m.1) ^ r.val * (y₁ m - y₂ m)) = L y₁ r - L y₂ r := by
        dsimp only [L]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        ring
      rw [hsub, hr, sub_self]
    have hβ : Function.Injective (fun m : Rest => α m.1) := fun m₁ m₂ h =>
      Subtype.ext (hα h)
    have h0 := vandermonde_hom_injective hβ (k - 2) hcard_rest (fun m => y₁ m - y₂ m) hdiff
    ext m
    exact sub_eq_zero.mp (h0 m)
  have hL_bij : Function.Bijective L := by
    refine (Fintype.bijective_iff_injective_and_card L).mpr ⟨hL_inj, ?_⟩
    rw [Fintype.card_fun, Fintype.card_fun, hcard_rest, Fintype.card_fin]
  let rhs : Fin (k - 2) → F := fun r => -((α i₁) ^ r.val * u₁ + (α i₂) ^ r.val * u₂)
  obtain ⟨y₀, hy₀, hy₀_uniq⟩ := hL_bij.existsUnique rhs
  let x₀ : Fin k → F := fun j =>
    if h1 : j = i₁ then u₁
    else if h2 : j = i₂ then u₂
    else y₀ ⟨j, h1, h2⟩
  have hx₀_eq : ∀ (r : Fin (k - 2)),
      (∑ j : Fin k, (α j) ^ r.val * x₀ j) =
        L y₀ r + ((α i₁) ^ r.val * u₁ + (α i₂) ^ r.val * u₂) := by
    intro r
    have hi₂_mem : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase Finset.univ (fun j => (α j) ^ r.val * x₀ j) (Finset.mem_univ i₁)]
    rw [← Finset.add_sum_erase (Finset.univ.erase i₁) (fun j => (α j) ^ r.val * x₀ j) hi₂_mem]
    have hxi1 : x₀ i₁ = u₁ := by simp [x₀]
    have hxi2 : x₀ i₂ = u₂ := by simp [x₀, hne.symm]
    have hrest : (∑ j ∈ (Finset.univ.erase i₁).erase i₂, (α j) ^ r.val * x₀ j) = L y₀ r := by
      dsimp only [L]
      refine Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1,
          (Finset.mem_erase.mp hj).1⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j₁ _ j₂ _ h; exact congrArg Subtype.val h
      · intro m _
        exact ⟨m.1, Finset.mem_erase.mpr ⟨m.2.2, Finset.mem_erase.mpr ⟨m.2.1, Finset.mem_univ _⟩⟩,
          rfl⟩
      · intro j hj
        have hne1 : j ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hne2 : j ≠ i₂ := (Finset.mem_erase.mp hj).1
        simp [x₀, hne1, hne2]
    rw [hxi1, hxi2, hrest]
    ring
  refine ⟨x₀, ⟨fun r => ?_, by simp [x₀], by simp [x₀, hne.symm]⟩, fun x ⟨hx_eq, h1, h2⟩ => ?_⟩
  · rw [hx₀_eq r, hy₀]
    dsimp only [rhs]
    ring
  · have hy_eq : L (fun m : Rest => x m.1) = rhs := by
      ext r
      have hsum : ∑ j : Fin k, (α j) ^ r.val * x j =
          L (fun m : Rest => x m.1) r + ((α i₁) ^ r.val * u₁ + (α i₂) ^ r.val * u₂) := by
        have hi₂_mem : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase Finset.univ (fun j => (α j) ^ r.val * x j) (Finset.mem_univ i₁)]
        rw [← Finset.add_sum_erase (Finset.univ.erase i₁) (fun j => (α j) ^ r.val * x j) hi₂_mem]
        have hrest : (∑ j ∈ (Finset.univ.erase i₁).erase i₂, (α j) ^ r.val * x j) =
            L (fun m : Rest => x m.1) r := by
          dsimp only [L]
          refine Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1,
              (Finset.mem_erase.mp hj).1⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro j₁ _ j₂ _ h; exact congrArg Subtype.val h
          · intro m _
            exact ⟨m.1, Finset.mem_erase.mpr ⟨m.2.2, Finset.mem_erase.mpr ⟨m.2.1, Finset.mem_univ _⟩⟩,
              rfl⟩
          · intro _ _; rfl
        rw [h1, h2, hrest]
        ring
      have hz := hx_eq r
      rw [hsum] at hz
      exact eq_neg_of_add_eq_zero_left hz
    have hy_is_y0 : (fun m : Rest => x m.1) = y₀ := hy₀_uniq _ hy_eq
    ext j
    dsimp only [x₀]
    split_ifs with hj1 hj2
    · subst hj1; exact h1
    · subst hj2; exact h2
    · exact congrFun hy_is_y0 ⟨j, hj1, hj2⟩

/-- **Guarded `Lemma 2.2` (`[SCH10-E2]`):**
For any finite field `F` with `q = Fintype.card F`, `k ≥ 2`, and any injective evaluation
vector `α : Fin k → F`, `vandermondeLinearHG k α` is a `k`-uniform linear hypergraph on
`Fin k × F` (which has `k * q` vertices) with exactly `q ^ 2` edges. -/
theorem lemma2_2_vandermonde_linear_hg {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k : Nat} (hk : 2 ≤ k) {α : Fin k → F} (hα : Function.Injective α) :
    IsUniformHG k (vandermondeLinearHG k α) ∧
    IsLinearHG (vandermondeLinearHG k α) ∧
    (vandermondeLinearHG k α).card = (Fintype.card F) ^ 2 := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    dsimp only [vandermondeLinearHG] at he
    rcases Finset.mem_image.mp he with ⟨x, _, rfl⟩
    exact vandermondeEdge_card k x
  · intro e₁ he₁ e₂ he₂ hne
    dsimp only [vandermondeLinearHG] at he₁ he₂
    rcases Finset.mem_image.mp he₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨x₂, hx₂, rfl⟩
    have hx₁' := (Finset.mem_filter.mp hx₁).2
    have hx₂' := (Finset.mem_filter.mp hx₂).2
    have hnex : x₁ ≠ x₂ := fun h => hne (by rw [h])
    by_contra hgt
    have h2 : 2 ≤ (vandermondeEdge k x₁ ∩ vandermondeEdge k x₂).card := by omega
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp h2
    rw [Finset.mem_inter] at hp hq
    rcases Finset.mem_image.mp hp.1 with ⟨i₁, _, hp1⟩
    rcases Finset.mem_image.mp hp.2 with ⟨i₁', _, hp2⟩
    have hi1 : i₁ = i₁' := (Prod.mk.inj (hp1.trans hp2.symm)).1
    subst hi1
    have hu1 : x₁ i₁ = x₂ i₁ := (Prod.mk.inj (hp1.trans hp2.symm)).2
    rcases Finset.mem_image.mp hq.1 with ⟨i₂, _, hq1⟩
    rcases Finset.mem_image.mp hq.2 with ⟨i₂', _, hq2⟩
    have hi2 : i₂ = i₂' := (Prod.mk.inj (hq1.trans hq2.symm)).1
    subst hi2
    have hu2 : x₁ i₂ = x₂ i₂ := (Prod.mk.inj (hq1.trans hq2.symm)).2
    have hnei : i₁ ≠ i₂ := fun h => by
      apply hpq
      rw [← hp1, ← hq1, h]
    obtain ⟨x₀, _, huniq⟩ := vandermonde_unique_of_two hk hα hnei (x₁ i₁) (x₁ i₂)
    exact hnex ((huniq x₁ ⟨hx₁', rfl, rfl⟩).trans (huniq x₂ ⟨hx₂', hu1.symm, hu2.symm⟩).symm)
  · dsimp only [vandermondeLinearHG]
    rw [Finset.card_image_of_injective _ (vandermondeEdge_injective k)]
    let i₀ : Fin k := ⟨0, by omega⟩
    let i₁ : Fin k := ⟨1, by omega⟩
    have hnei : i₀ ≠ i₁ := fun h => by have := Fin.mk.inj h; omega
    let S := Finset.univ.filter (fun x : Fin k → F => vandermondeEq21 k α x)
    have hEqv : S ≃ (F × F) :=
      { toFun := fun x => (x.1 i₀, x.1 i₁)
        invFun := fun uv =>
          let x := Classical.choose (vandermonde_unique_of_two hk hα hnei uv.1 uv.2)
          have hx := (Classical.choose_spec (vandermonde_unique_of_two hk hα hnei uv.1 uv.2)).1
          ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1⟩⟩
        left_inv := fun ⟨x, hx⟩ => by
          have hx' := (Finset.mem_filter.mp hx).2
          have huniq := (Classical.choose_spec
            (vandermonde_unique_of_two hk hα hnei (x i₀) (x i₁))).2
          exact Subtype.ext (huniq x ⟨hx', rfl, rfl⟩).symm
        right_inv := fun ⟨u₁, u₂⟩ => by
          have hx := (Classical.choose_spec
            (vandermonde_unique_of_two hk hα hnei u₁ u₂)).1
          exact Prod.ext hx.2.1 hx.2.2 }
    have hcard : Fintype.card S = Fintype.card (F × F) := Fintype.card_congr hEqv
    rw [Fintype.card_coe, Fintype.card_prod, ← Nat.pow_two] at hcard
    exact hcard

/-- Transport `vandermondeLinearHG` from `Fin k × F` onto `Fin (k * Fintype.card F)` whenever
`2 ≤ k ≤ Fintype.card F` (`[SCH10-E2]` guarded `Lemma 2.2`). -/
theorem lemma2_2_vandermonde_fin {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k : Nat} (hk : 2 ≤ k) (hkq : k ≤ Fintype.card F) :
    ∃ E : Finset (Finset (Fin (k * Fintype.card F))),
      IsUniformHG k E ∧ IsLinearHG E ∧ E.card = (Fintype.card F) ^ 2 := by
  classical
  let eF := Fintype.equivFin F
  let α : Fin k → F := fun j => eF.symm ⟨j.val, lt_of_lt_of_le j.isLt hkq⟩
  have hα : Function.Injective α := fun j₁ j₂ h => by
    have h' := eF.symm.injective h
    exact Fin.ext (Fin.mk.inj h')
  obtain ⟨hU, hL, hC⟩ := lemma2_2_vandermonde_linear_hg hk hα
  let q := Fintype.card F
  let φ : Fin k × F → Fin (k * q) := fun p =>
    ⟨p.1.val * q + (eF p.2).val, by
      have h2 : (eF p.2).val < q := (eF p.2).isLt
      calc p.1.val * q + (eF p.2).val
          < p.1.val * q + q := Nat.add_lt_add_left h2 _
        _ = (p.1.val + 1) * q := (Nat.succ_mul _ _).symm
        _ ≤ k * q := Nat.mul_le_mul_right q p.1.isLt⟩
  have hφ : Function.Injective φ := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have hv : a₁.val * q + (eF b₁).val = a₂.val * q + (eF b₂).val := Fin.mk.inj h
    have h1lt : (eF b₁).val < q := (eF b₁).isLt
    have h2lt : (eF b₂).val < q := (eF b₂).isLt
    have ha : a₁.val = a₂.val := by
      cases Nat.lt_trichotomy a₁.val a₂.val with
      | inl hlt =>
          have hbad : a₁.val * q + (eF b₁).val < a₂.val * q + (eF b₂).val :=
            calc a₁.val * q + (eF b₁).val
                < a₁.val * q + q := Nat.add_lt_add_left h1lt _
              _ = (a₁.val + 1) * q := (Nat.succ_mul _ _).symm
              _ ≤ a₂.val * q := Nat.mul_le_mul_right q hlt
              _ ≤ a₂.val * q + (eF b₂).val := Nat.le_add_right _ _
          omega
      | inr hge =>
          cases hge with
          | inl heq => exact heq
          | inr hgt =>
              have hbad : a₂.val * q + (eF b₂).val < a₁.val * q + (eF b₁).val :=
                calc a₂.val * q + (eF b₂).val
                    < a₂.val * q + q := Nat.add_lt_add_left h2lt _
                  _ = (a₂.val + 1) * q := (Nat.succ_mul _ _).symm
                  _ ≤ a₁.val * q := Nat.mul_le_mul_right q hgt
                  _ ≤ a₁.val * q + (eF b₁).val := Nat.le_add_right _ _
              omega
    have hb : (eF b₁).val = (eF b₂).val := by rw [ha] at hv; exact Nat.add_left_cancel hv
    exact Prod.ext (Fin.ext ha) (eF.injective (Fin.ext hb))
  let E := (vandermondeLinearHG k α).image (Finset.image φ)
  refine ⟨E, ?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
    rw [Finset.card_image_of_injective _ hφ]
    exact hU e₀ he₀
  · intro e₁ he₁ e₂ he₂ hne
    rcases Finset.mem_image.mp he₁ with ⟨e₁₀, he₁₀, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨e₂₀, he₂₀, rfl⟩
    have hne₀ : e₁₀ ≠ e₂₀ := fun h => hne (by rw [h])
    have hinter : e₁₀.image φ ∩ e₂₀.image φ = (e₁₀ ∩ e₂₀).image φ := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_image]
      constructor
      · rintro ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, heq⟩⟩
        exact ⟨x₁, ⟨hx₁, (hφ heq) ▸ hx₂⟩, rfl⟩
      · rintro ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
        exact ⟨⟨x, hx₁, rfl⟩, ⟨x, hx₂, rfl⟩⟩
    rw [hinter, Finset.card_image_of_injective _ hφ]
    exact hL e₁₀ he₁₀ e₂₀ he₂₀ hne₀
  · dsimp only [E]
    have himg_inj : Function.Injective (Finset.image φ) := fun s₁ s₂ heq => by
      ext x
      have hx : ∀ s : Finset (Fin k × F), x ∈ s ↔ φ x ∈ s.image φ := fun s =>
        ⟨fun h => Finset.mem_image_of_mem _ h, fun h => by
          rcases Finset.mem_image.mp h with ⟨y, hy, hyx⟩
          exact (hφ hyx) ▸ hy⟩
      rw [hx s₁, hx s₂, heq]
    rw [Finset.card_image_of_injective _ himg_inj, hC]

section
open Classical

/-- **`[SCH10-E2]` `GF(4)` Characteristic `< k ≤ q` Collision & Guarded Fix:**
In `GF(4) = GaloisField 2 2`, `char(GF(4)) = 2 < 3, 4 ≤ 4 = q`, so Scheder's printed index
choice `1..k` already collapses `1 = 3` at `k = 3`, and at `k = 4` yields two distinct Eq. `(2.1)`
solutions sharing `2` vertices (breaking linearity), whereas selecting `k` distinct elements of
`GF(4)` fixes both `(4, 3)` (`16` edges on `12` vertices) and `(4, 4)` (`16` edges on `16`). -/
theorem gf4_char_lt_k_collision_and_fix :
    let α_raw3 : Fin 3 → GaloisField 2 2 := fun j => ((j.val + 1 : Nat) : GaloisField 2 2)
    let α_raw4 : Fin 4 → GaloisField 2 2 := fun j => ((j.val + 1 : Nat) : GaloisField 2 2)
    let x4 : Fin 4 → GaloisField 2 2 := ![1, 0, 1, 0]
    let y4 : Fin 4 → GaloisField 2 2 := ![1, 1, 1, 1]
    (α_raw3 0 = α_raw3 2) ∧
    (vandermondeEq21 4 α_raw4 x4 ∧ vandermondeEq21 4 α_raw4 y4 ∧
      vandermondeEdge 4 x4 ≠ vandermondeEdge 4 y4 ∧
      2 ≤ (vandermondeEdge 4 x4 ∩ vandermondeEdge 4 y4).card) ∧
    (∃ E3 : Finset (Finset (Fin (3 * 4))),
      IsUniformHG 3 E3 ∧ IsLinearHG E3 ∧ E3.card = 16) ∧
    (∃ E4 : Finset (Finset (Fin (4 * 4))),
      IsUniformHG 4 E4 ∧ IsLinearHG E4 ∧ E4.card = 16) := by
  dsimp only
  have hchar : ((2 : Nat) : GaloisField 2 2) = 0 := CharP.cast_eq_zero (GaloisField 2 2) 2
  have htwo : (1 : GaloisField 2 2) + 1 = 0 := by
    calc (1 : GaloisField 2 2) + 1 = ((2 : Nat) : GaloisField 2 2) := by norm_num
      _ = 0 := hchar
  have h13 : ((1 : Nat) : GaloisField 2 2) = ((3 : Nat) : GaloisField 2 2) := by
    rw [show (3 : Nat) = 1 + 2 by decide, Nat.cast_add, hchar, add_zero]
  have h04 : ((4 : Nat) : GaloisField 2 2) = 0 := by
    rw [show (4 : Nat) = 2 + 2 by decide, Nat.cast_add, hchar, add_zero]
  have hα3 : (fun j : Fin 3 => ((j.val + 1 : Nat) : GaloisField 2 2)) 0 =
      (fun j : Fin 3 => ((j.val + 1 : Nat) : GaloisField 2 2)) 2 := by
    simpa using h13
  have hx_eq : vandermondeEq21 4 (fun j : Fin 4 => ((j.val + 1 : Nat) : GaloisField 2 2))
      ![1, 0, 1, 0] := by
    intro r
    fin_cases r
    · simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, pow_zero, one_mul, add_zero]
      exact htwo
    · simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, pow_one, mul_zero, add_zero, mul_one]
      rw [show ((0 : Fin 4).val + 1 : Nat) = 1 from rfl,
        show ((2 : Fin 4).val + 1 : Nat) = 3 from rfl, ← h13, Nat.cast_one]
      exact htwo
  have hy_eq : vandermondeEq21 4 (fun j : Fin 4 => ((j.val + 1 : Nat) : GaloisField 2 2))
      ![1, 1, 1, 1] := by
    intro r
    fin_cases r
    · simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, pow_zero, one_mul]
      calc (1 : GaloisField 2 2) + 1 + 1 + 1 = (1 + 1) + (1 + 1) := by ring
        _ = 0 + 0 := by rw [htwo]
        _ = 0 := add_zero 0
    · simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, pow_one, mul_one]
      rw [show ((0 : Fin 4).val + 1 : Nat) = 1 from rfl,
        show ((1 : Fin 4).val + 1 : Nat) = 2 from rfl,
        show ((2 : Fin 4).val + 1 : Nat) = 3 from rfl,
        show ((3 : Fin 4).val + 1 : Nat) = 4 from rfl,
        Nat.cast_one, hchar, ← h13, h04, add_zero, add_zero]
      exact htwo
  have hne_edge : vandermondeEdge 4 (![1, 0, 1, 0] : Fin 4 → GaloisField 2 2) ≠
      vandermondeEdge 4 (![1, 1, 1, 1] : Fin 4 → GaloisField 2 2) := by
    intro heq
    have hxy := vandermondeEdge_injective 4 heq
    have h01 := congrFun hxy 1
    simp at h01
  have hinter : 2 ≤ (vandermondeEdge 4 (![1, 0, 1, 0] : Fin 4 → GaloisField 2 2) ∩
      vandermondeEdge 4 (![1, 1, 1, 1] : Fin 4 → GaloisField 2 2)).card := by
    have hsub : ({(0, (1 : GaloisField 2 2)), (2, (1 : GaloisField 2 2))} :
        Finset (Fin 4 × GaloisField 2 2)) ⊆
        vandermondeEdge 4 ![1, 0, 1, 0] ∩ vandermondeEdge 4 ![1, 1, 1, 1] := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rw [Finset.mem_inter]
      rcases hp with rfl | rfl
      · exact ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩,
          Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
      · exact ⟨Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩,
          Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩⟩
    have hne02 : ((0, (1 : GaloisField 2 2)) : Fin 4 × GaloisField 2 2) ≠ (2, 1) := by
      intro h; cases (Prod.mk.inj h).1
    simpa [Finset.card_pair hne02] using Finset.card_le_card hsub
  have : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hcard_gf4 : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
    norm_num
  have castHG : ∀ {k : Nat} (E : Finset (Finset (Fin (k * Fintype.card (GaloisField 2 2))))),
      IsUniformHG k E → IsLinearHG E → E.card = 16 →
      ∃ E' : Finset (Finset (Fin (k * 4))),
        IsUniformHG k E' ∧ IsLinearHG E' ∧ E'.card = 16 := by
    intro k E hU hL hC
    let castF : Fin (k * Fintype.card (GaloisField 2 2)) → Fin (k * 4) :=
      Fin.cast (by rw [hcard_gf4])
    have hcast_inj : Function.Injective castF := Fin.cast_injective _
    refine ⟨E.image (Finset.image castF), ?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
      rw [Finset.card_image_of_injective _ hcast_inj]
      exact hU e₀ he₀
    · intro e₁ he₁ e₂ he₂ hne
      rcases Finset.mem_image.mp he₁ with ⟨e₁₀, he₁₀, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨e₂₀, he₂₀, rfl⟩
      have hne₀ : e₁₀ ≠ e₂₀ := fun h => hne (by rw [h])
      have hinter_eq : e₁₀.image castF ∩ e₂₀.image castF = (e₁₀ ∩ e₂₀).image castF := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_image]
        constructor
        · rintro ⟨⟨a₁, ha₁, rfl⟩, ⟨a₂, ha₂, heq⟩⟩
          exact ⟨a₁, ⟨ha₁, (hcast_inj heq) ▸ ha₂⟩, rfl⟩
        · rintro ⟨a, ⟨ha₁, ha₂⟩, rfl⟩
          exact ⟨⟨a, ha₁, rfl⟩, ⟨a, ha₂, rfl⟩⟩
      rw [hinter_eq, Finset.card_image_of_injective _ hcast_inj]
      exact hL e₁₀ he₁₀ e₂₀ he₂₀ hne₀
    · have himg_inj : Function.Injective (Finset.image castF) := fun s₁ s₂ heq => by
        ext x
        have hx : ∀ s : Finset (Fin (k * Fintype.card (GaloisField 2 2))),
            x ∈ s ↔ castF x ∈ s.image castF := fun s =>
          ⟨fun h => Finset.mem_image_of_mem _ h, fun h => by
            rcases Finset.mem_image.mp h with ⟨y, hy, hyx⟩
            exact (hcast_inj hyx) ▸ hy⟩
        rw [hx s₁, hx s₂, heq]
      rw [Finset.card_image_of_injective _ himg_inj, hC]
  obtain ⟨E3₀, hU3, hL3, hC3⟩ := lemma2_2_vandermonde_fin (F := GaloisField 2 2)
    (k := 3) (by decide) (by omega)
  obtain ⟨E4₀, hU4, hL4, hC4⟩ := lemma2_2_vandermonde_fin (F := GaloisField 2 2)
    (k := 4) (by decide) (by omega)
  have hC3_16 : E3₀.card = 16 := by rw [hC3, hcard_gf4]; norm_num
  have hC4_16 : E4₀.card = 16 := by rw [hC4, hcard_gf4]; norm_num
  obtain ⟨E3, hU3', hL3', hC3'⟩ := castHG E3₀ hU3 hL3 hC3_16
  obtain ⟨E4, hU4', hL4', hC4'⟩ := castHG E4₀ hU4 hL4 hC4_16
  exact ⟨hα3, ⟨hx_eq, hy_eq, hne_edge, hinter⟩, ⟨E3, hU3', hL3', hC3'⟩, ⟨E4, hU4', hL4', hC4'⟩⟩

end

/-- **Integer Plotkin Bound for `k`-Uniform Linear Hypergraphs:**
Every `k`-uniform linear hypergraph `E` on `n` vertices with `m = E.card` edges obeys
`m * k * (m * k - n) ≤ n * m * (m - 1)`. -/
theorem linear_hg_plotkin_bound {n k : Nat} {E : Finset (Finset (Fin n))}
    (hU : IsUniformHG k E) (hL : IsLinearHG E) :
    E.card * k * (E.card * k - n) ≤ n * E.card * (E.card - 1) := by
  have hsum_deg : ∑ v : Fin n, hgDeg E v = E.card * k := by
    have h1 : ∑ v : Fin n, hgDeg E v =
        ∑ v : Fin n, ∑ e ∈ E, if v ∈ e then (1 : Nat) else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp only [hgDeg]
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [h1, Finset.sum_comm]
    have h2 : ∑ e ∈ E, ∑ v : Fin n, (if v ∈ e then (1 : Nat) else 0) = ∑ e ∈ E, k := by
      refine Finset.sum_congr rfl fun e he => ?_
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
      have hfe : Finset.univ.filter (fun v : Fin n => v ∈ e) = e := by
        ext v; simp
      rw [hfe, hU e he]
    rw [h2, Finset.sum_const, smul_eq_mul]
  have hpair_deg : ∑ v : Fin n, hgDeg E v * (hgDeg E v - 1) ≤ E.card * (E.card - 1) := by
    have h1 : ∀ v : Fin n, hgDeg E v * (hgDeg E v - 1) =
        ∑ e₁ ∈ E, ∑ e₂ ∈ E.erase e₁, if v ∈ e₁ ∧ v ∈ e₂ then (1 : Nat) else 0 := by
      intro v
      let S := E.filter (fun e => v ∈ e)
      have hScard : S.card * (S.card - 1) =
          ∑ e₁ ∈ S, ∑ _e₂ ∈ S.erase e₁, (1 : Nat) := by
        have hconst : ∀ e₁ ∈ S, (∑ _e₂ ∈ S.erase e₁, (1 : Nat)) = S.card - 1 := fun e₁ he₁ => by
          rw [Finset.sum_const, Finset.card_erase_of_mem he₁, smul_eq_mul, mul_one]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
      rw [show hgDeg E v = S.card from rfl, hScard]
      have hin : ∀ e₁ ∈ E, (∑ e₂ ∈ E.erase e₁, if v ∈ e₁ ∧ v ∈ e₂ then (1 : Nat) else 0) =
          if v ∈ e₁ then (S.erase e₁).card else 0 := by
        intro e₁ _
        by_cases hv1 : v ∈ e₁
        · simp only [hv1, true_and, ↓reduceIte, ← Finset.sum_filter, ← Finset.card_eq_sum_ones]
          congr 1
          ext e₂
          simp only [Finset.mem_filter, Finset.mem_erase, S]
          tauto
        · simp [hv1]
      rw [Finset.sum_congr rfl hin, ← Finset.sum_filter]
      refine Finset.sum_congr rfl fun e₁ he₁ => ?_
      simp
    rw [Finset.sum_congr rfl (fun v _ => h1 v), Finset.sum_comm]
    have hswap : (∑ e₁ ∈ E, ∑ v : Fin n, ∑ e₂ ∈ E.erase e₁,
          if v ∈ e₁ ∧ v ∈ e₂ then (1 : Nat) else 0) =
        ∑ e₁ ∈ E, ∑ e₂ ∈ E.erase e₁, (e₁ ∩ e₂).card := by
      refine Finset.sum_congr rfl fun e₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e₂ _ => ?_
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
      congr 1
      ext v
      simp [Finset.mem_inter]
    rw [hswap]
    have hle_each : ∑ e₁ ∈ E, ∑ e₂ ∈ E.erase e₁, (e₁ ∩ e₂).card ≤
        ∑ e₁ ∈ E, ∑ _e₂ ∈ E.erase e₁, (1 : Nat) := by
      refine Finset.sum_le_sum fun e₁ he₁ => Finset.sum_le_sum fun e₂ he₂ => ?_
      exact hL e₁ he₁ e₂ (Finset.mem_erase.mp he₂).2 (Finset.mem_erase.mp he₂).1.symm
    have hconst : ∑ e₁ ∈ E, ∑ _e₂ ∈ E.erase e₁, (1 : Nat) = E.card * (E.card - 1) := by
      have hi : ∀ e₁ ∈ E, (∑ _e₂ ∈ E.erase e₁, (1 : Nat)) = E.card - 1 := fun e₁ he₁ => by
        rw [Finset.sum_const, Finset.card_erase_of_mem he₁, smul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl hi, Finset.sum_const, smul_eq_mul]
    exact le_trans hle_each (le_of_eq hconst)
  have hcs : (∑ v : Fin n, hgDeg E v) ^ 2 ≤ n * ∑ v : Fin n, (hgDeg E v) ^ 2 := by
    have hz : (0 : Int) ≤ ∑ u : Fin n, ∑ v : Fin n,
        ((hgDeg E u : Int) - (hgDeg E v : Int)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : (∑ u : Fin n, ∑ v : Fin n, ((hgDeg E u : Int) - (hgDeg E v : Int)) ^ 2) =
        2 * ((n : Int) * ∑ v : Fin n, (hgDeg E v : Int) ^ 2 -
          (∑ v : Fin n, (hgDeg E v : Int)) ^ 2) := by
      have hsq : ∀ u v : Fin n, ((hgDeg E u : Int) - (hgDeg E v : Int)) ^ 2 =
          (hgDeg E u : Int) ^ 2 + (hgDeg E v : Int) ^ 2 -
            2 * (hgDeg E u : Int) * (hgDeg E v : Int) := fun u v => by ring
      simp_rw [hsq, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hs1 : ∑ u : Fin n, ∑ _v : Fin n, (hgDeg E u : Int) ^ 2 =
          (n : Int) * ∑ u : Fin n, (hgDeg E u : Int) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]
      have hs2 : ∑ _u : Fin n, ∑ v : Fin n, (hgDeg E v : Int) ^ 2 =
          (n : Int) * ∑ v : Fin n, (hgDeg E v : Int) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hs3 : ∑ u : Fin n, ∑ v : Fin n, 2 * (hgDeg E u : Int) * (hgDeg E v : Int) =
          2 * (∑ v : Fin n, (hgDeg E v : Int)) ^ 2 := by
        have hfac : ∀ u : Fin n, ∑ v : Fin n, 2 * (hgDeg E u : Int) * (hgDeg E v : Int) =
            2 * (hgDeg E u : Int) * ∑ v : Fin n, (hgDeg E v : Int) := fun u => by
          rw [← Finset.mul_sum]
        simp_rw [hfac, ← Finset.sum_mul, ← Finset.mul_sum]
        ring
      rw [hs1, hs2, hs3]
      ring
    rw [hexp] at hz
    have hint : (∑ v : Fin n, (hgDeg E v : Int)) ^ 2 ≤
        (n : Int) * ∑ v : Fin n, (hgDeg E v : Int) ^ 2 := by linarith
    exact_mod_cast hint
  have hmul : (E.card * k) ^ 2 ≤ n * (E.card * (E.card - 1) + E.card * k) := by
    have hsq_eq : ∑ v : Fin n, (hgDeg E v) ^ 2 =
        ∑ v : Fin n, hgDeg E v * (hgDeg E v - 1) + ∑ v : Fin n, hgDeg E v := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      cases hgDeg E v
      · simp
      · simp [Nat.pow_two]; ring
    have hcs' : (E.card * k) ^ 2 ≤ n * ∑ v : Fin n, (hgDeg E v) ^ 2 := by
      simpa only [hsum_deg] using hcs
    rw [hsq_eq, hsum_deg] at hcs'
    exact le_trans hcs' (Nat.mul_le_mul_left n (Nat.add_le_add_right hpair_deg _))
  by_cases hle : E.card * k ≤ n
  · rw [Nat.sub_eq_zero_of_le hle, Nat.mul_zero]
    exact Nat.zero_le _
  · rw [Nat.pow_two, Nat.mul_add] at hmul
    rw [Nat.mul_sub_left_distrib]
    have hmul' : E.card * k * (E.card * k) ≤ n * E.card * (E.card - 1) + E.card * k * n := by
      rw [Nat.mul_assoc n E.card (E.card - 1), Nat.mul_comm (E.card * k) n]
      exact hmul
    omega

/-- **`[SCH10-E2]` Unconditional Plotkin Counterexamples `(2, 4)`, `(2, 5)`, and `(3, 7)`:**
Scheder's unguarded `Lemma 2.2` claim fails at `(q, k) = (2, 4), (2, 5), (3, 7)` for ALL
`k`-uniform linear hypergraphs (not merely Vandermonde ones). -/
theorem sch10_e2_plotkin_counterexamples :
    (¬∃ E : Finset (Finset (Fin (4 * 2))), IsUniformHG 4 E ∧ IsLinearHG E ∧ E.card = 4) ∧
    (¬∃ E : Finset (Finset (Fin (5 * 2))), IsUniformHG 5 E ∧ IsLinearHG E ∧ E.card = 4) ∧
    (¬∃ E : Finset (Finset (Fin (7 * 3))), IsUniformHG 7 E ∧ IsLinearHG E ∧ E.card = 9) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rintro ⟨E, hU, hL, hC⟩
    have hp := linear_hg_plotkin_bound hU hL
    rw [hC] at hp
    omega

/-! ## Section 3: Lopsided LLL, `Lemma 2.3`, Welzl `Lemma 2.4`, & `Theorem 1.2` (`[SCH10-E3]`) -/

/-- Finite enumeration instance for literals `Lit n` via `Fin n × Bool`. -/
instance instFintypeLit (n : Nat) : Fintype (Lit n) :=
  Fintype.ofEquiv (Fin n × Bool)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun l => (l.var, l.sign)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

/-- Literal occurrence degree `occ_G(l)` in a set-CNF `G`. -/
def occLit {n : Nat} (G : Finset (Finset (Lit n))) (l : Lit n) : Nat :=
  (G.filter (fun C => l ∈ C)).card

/-- Specification predicate `SatAtMaxOcc k d`: every clean `k`-uniform set-CNF with every
literal occurring at most `d` times is satisfiable. -/
def SatAtMaxOcc (k d : Nat) : Prop :=
  ∀ (n : Nat) (G : Finset (Finset (Lit n))),
    IsCleanClauseSet G → (∀ C ∈ G, C.card = k) → (∀ l : Lit n, occLit G l ≤ d) →
    ∃ a : Assignment n, ∀ C ∈ G, ∃ l ∈ C, l.eval a = true

private def lopsidedConflict {n : Nat} (C₁ C₂ : Finset (Lit n)) : Prop :=
  ∃ l ∈ C₁, litNegate l ∈ C₂

private instance decidableLopsidedConflict {n : Nat} (C₁ C₂ : Finset (Lit n)) :
    Decidable (lopsidedConflict C₁ C₂) :=
  inferInstanceAs (Decidable (∃ l ∈ C₁, litNegate l ∈ C₂))

private theorem factorial_ge_pow2 : ∀ j : Nat, 1 ≤ j → 2 ^ (j - 1) ≤ j.factorial
  | 0, h => by cases h
  | 1, _ => by decide
  | j + 2, _ => by
      have ih := factorial_ge_pow2 (j + 1) (by omega)
      rw [Nat.factorial_succ, show j + 2 - 1 = (j + 1 - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      exact Nat.mul_le_mul (by omega) ih

private theorem choose_mul_factorial_le_pow (D : Nat) :
    ∀ j : Nat, D.choose j * j.factorial ≤ D ^ j
  | 0 => by simp
  | j + 1 => by
      have ih := choose_mul_factorial_le_pow D j
      have hrec : D.choose (j + 1) * (j + 1) = D.choose j * (D - j) :=
        Nat.choose_succ_right_eq D j
      calc D.choose (j + 1) * (j + 1).factorial
          = D.choose (j + 1) * ((j + 1) * j.factorial) := by rw [Nat.factorial_succ]
        _ = (D.choose (j + 1) * (j + 1)) * j.factorial := by ring
        _ = (D.choose j * (D - j)) * j.factorial := by rw [hrec]
        _ = (D - j) * (D.choose j * j.factorial) := by ring
        _ ≤ D * D ^ j := Nat.mul_le_mul (Nat.sub_le D j) ih
        _ = D ^ (j + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

private theorem sum_pow2_sub (D : Nat) :
    ∑ j ∈ Finset.range D, 2 ^ (D - (j + 1)) = 2 ^ D - 1 := by
  induction D with
  | zero => simp
  | succ D ih =>
      rw [Finset.sum_range_succ']
      simp only [Nat.succ_sub_succ_eq_sub, tsub_zero]
      have hshift : ∑ x ∈ Finset.range D, 2 ^ (D - (x + 1)) = 2 ^ D - 1 := ih
      have hpos : 1 ≤ 2 ^ D := Nat.pow_pos (by decide)
      rw [hshift, Nat.pow_succ]
      omega

private theorem succ_pow_lt_three_mul_pow {D : Nat} (hD : 1 ≤ D) :
    (D + 1) ^ D < 3 * D ^ D := by
  have h2pow : 0 < 2 ^ (D - 1) := Nat.pow_pos (by decide)
  have hexp : (D + 1) ^ D = D ^ D + ∑ j ∈ Finset.range D, D.choose (j + 1) * D ^ (D - (j + 1)) := by
    rw [Nat.add_comm D 1, add_pow (1 : Nat) D D, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.sub_zero, one_pow, Nat.cast_one, mul_one, one_mul]
    rw [Nat.add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => Nat.mul_comm _ _
  have hterm : ∀ j ∈ Finset.range D,
      2 ^ (D - 1) * (D.choose (j + 1) * D ^ (D - (j + 1))) ≤ 2 ^ (D - (j + 1)) * D ^ D := by
    intro j hj
    have hj_lt : j < D := Finset.mem_range.mp hj
    have hfac1 : 2 ^ j ≤ (j + 1).factorial := by
      simpa using factorial_ge_pow2 (j + 1) (by omega)
    have hfac2 : D.choose (j + 1) * (j + 1).factorial ≤ D ^ (j + 1) :=
      choose_mul_factorial_le_pow D (j + 1)
    have hch : D.choose (j + 1) * 2 ^ j ≤ D ^ (j + 1) :=
      le_trans (Nat.mul_le_mul_left _ hfac1) hfac2
    have hsplit : 2 ^ (D - 1) = 2 ^ (D - (j + 1)) * 2 ^ j := by
      rw [← Nat.pow_add, show D - (j + 1) + j = D - 1 by omega]
    have hDpow : D ^ (j + 1) * D ^ (D - (j + 1)) = D ^ D := by
      rw [← Nat.pow_add, show j + 1 + (D - (j + 1)) = D by omega]
    calc 2 ^ (D - 1) * (D.choose (j + 1) * D ^ (D - (j + 1)))
        = 2 ^ (D - (j + 1)) * ((D.choose (j + 1) * 2 ^ j) * D ^ (D - (j + 1))) := by
          rw [hsplit]; ring
      _ ≤ 2 ^ (D - (j + 1)) * (D ^ (j + 1) * D ^ (D - (j + 1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hch)
      _ = 2 ^ (D - (j + 1)) * D ^ D := by rw [hDpow]
  have hsum_le : 2 ^ (D - 1) * (D + 1) ^ D ≤
      2 ^ (D - 1) * D ^ D + (2 ^ D - 1) * D ^ D := by
    rw [hexp, Nat.mul_add, Finset.mul_sum]
    refine Nat.add_le_add_left ?_ _
    calc ∑ j ∈ Finset.range D, 2 ^ (D - 1) * (D.choose (j + 1) * D ^ (D - (j + 1)))
        ≤ ∑ j ∈ Finset.range D, 2 ^ (D - (j + 1)) * D ^ D := Finset.sum_le_sum hterm
      _ = (∑ j ∈ Finset.range D, 2 ^ (D - (j + 1))) * D ^ D := by rw [Finset.sum_mul]
      _ = (2 ^ D - 1) * D ^ D := by rw [sum_pow2_sub]
  have hrhs : 2 ^ (D - 1) * D ^ D + (2 ^ D - 1) * D ^ D < 2 ^ (D - 1) * (3 * D ^ D) := by
    have h2 : 2 ^ D = 2 * 2 ^ (D - 1) := by
      conv_lhs => rw [show D = (D - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hDpos : 0 < D ^ D := Nat.pow_pos hD
    have hsum_coeff : 2 ^ (D - 1) + (2 ^ D - 1) < 3 * 2 ^ (D - 1) := by omega
    calc 2 ^ (D - 1) * D ^ D + (2 ^ D - 1) * D ^ D
        = (2 ^ (D - 1) + (2 ^ D - 1)) * D ^ D := by ring
      _ < (3 * 2 ^ (D - 1)) * D ^ D := Nat.mul_lt_mul_of_pos_right hsum_coeff hDpos
      _ = 2 ^ (D - 1) * (3 * D ^ D) := by ring
  exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hsum_le hrhs)

private theorem lll_factor_ineq {k D r : Nat} (hD : 1 ≤ D) (hr : r ≤ D)
    (hkD : 3 * (D + 1) ≤ 2 ^ k) :
    (D + 1) ^ (r + 1) ≤ 2 ^ k * D ^ r := by
  have hpow : (D + 1) ^ D < 3 * D ^ D := succ_pow_lt_three_mul_pow hD
  have hDr : 0 < D ^ (D - r) := Nat.pow_pos hD
  have hstep : (D + 1) * (D + 1) ^ r * D ^ (D - r) ≤
      (D + 1) * (D + 1) ^ D := by
    have hle : (D + 1) ^ r * D ^ (D - r) ≤ (D + 1) ^ D := by
      have hD_le : D ^ (D - r) ≤ (D + 1) ^ (D - r) :=
        Nat.pow_le_pow_left (Nat.le_succ D) _
      calc (D + 1) ^ r * D ^ (D - r)
          ≤ (D + 1) ^ r * (D + 1) ^ (D - r) := Nat.mul_le_mul_left _ hD_le
        _ = (D + 1) ^ (r + (D - r)) := (Nat.pow_add _ _ _).symm
        _ = (D + 1) ^ D := by rw [Nat.add_sub_of_le hr]
    calc (D + 1) * (D + 1) ^ r * D ^ (D - r)
        = (D + 1) * ((D + 1) ^ r * D ^ (D - r)) := by ring
      _ ≤ (D + 1) * (D + 1) ^ D := Nat.mul_le_mul_left _ hle
  have h2 : (D + 1) * (D + 1) ^ D < 2 ^ k * D ^ D := by
    calc (D + 1) * (D + 1) ^ D
        < (D + 1) * (3 * D ^ D) := Nat.mul_lt_mul_of_pos_left hpow (Nat.succ_pos D)
      _ = 3 * (D + 1) * D ^ D := by ring
      _ ≤ 2 ^ k * D ^ D := Nat.mul_le_mul_right _ hkD
  have h3 : (D + 1) ^ (r + 1) * D ^ (D - r) < (2 ^ k * D ^ r) * D ^ (D - r) := by
    have hpow1 : (D + 1) ^ (r + 1) = (D + 1) * (D + 1) ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpow2 : D ^ r * D ^ (D - r) = D ^ D := by rw [← Nat.pow_add, Nat.add_sub_of_le hr]
    rw [hpow1]
    calc (D + 1) * (D + 1) ^ r * D ^ (D - r)
        ≤ (D + 1) * (D + 1) ^ D := hstep
      _ < 2 ^ k * D ^ D := h2
      _ = (2 ^ k * D ^ r) * D ^ (D - r) := by rw [← hpow2]; ring
  exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right h3)

private def evalClauseSetBool {n : Nat} (C : Finset (Lit n)) (a : Assignment n) : Bool :=
  decide (∃ l ∈ C, l.eval a = true)

private theorem clauseSet_bad_injection {n k : Nat}
    {C₀ : Finset (Lit n)} (hC₀_clean : clauseSetIsClean C₀) (hC₀_card : C₀.card = k)
    (S₁ : Finset (Finset (Lit n))) (hS₁_nc : ∀ C ∈ S₁, ¬ lopsidedConflict C₀ C) :
    2 ^ k * (Finset.univ.filter (fun a : Assignment n =>
      evalClauseSetBool C₀ a = false ∧ ∀ C ∈ S₁, evalClauseSetBool C a = true)).card ≤
    (Finset.univ.filter (fun a : Assignment n =>
      ∀ C ∈ S₁, evalClauseSetBool C a = true)).card := by
  classical
  let A_bad := Finset.univ.filter (fun a : Assignment n =>
    evalClauseSetBool C₀ a = false ∧ ∀ C ∈ S₁, evalClauseSetBool C a = true)
  let A_good := Finset.univ.filter (fun a : Assignment n =>
    ∀ C ∈ S₁, evalClauseSetBool C a = true)
  let V₀ := clauseSetVars C₀
  have hV₀_card : V₀.card = k := by
    rw [clauseSetIsClean_vars_card hC₀_clean, hC₀_card]
  let f : A_bad × (V₀ → Bool) → A_good := fun ⟨⟨a, ha⟩, β⟩ =>
    let a' : Assignment n := fun v => if hv : v ∈ V₀ then β ⟨v, hv⟩ else a v
    ⟨a', Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun C hC => by
      have ha' := Finset.mem_filter.mp ha
      have hCa : evalClauseSetBool C a = true := ha'.2.2 C hC
      obtain ⟨l, hlC, hla⟩ := of_decide_eq_true hCa
      have hbad0 : ∀ l₀ ∈ C₀, l₀.eval a = false := by
        intro l₀ hl₀
        have hfalse : ¬ (∃ l' ∈ C₀, l'.eval a = true) :=
          decide_eq_false_iff_not.mp ha'.2.1
        cases hv : l₀.eval a
        · rfl
        · exact False.elim (hfalse ⟨l₀, hl₀, hv⟩)
      have hl_not_V₀ : l.var ∉ V₀ := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨l₀, hl₀, hvar⟩
        have hnc := hS₁_nc C hC
        have hs_eq : l.sign = l₀.sign := by
          by_contra hns
          apply hnc
          refine ⟨l₀, hl₀, ?_⟩
          rcases l with ⟨lv, ls⟩
          rcases l₀ with ⟨lv₀, ls₀⟩
          dsimp only at hvar hns
          subst hvar
          have hneg : litNegate ⟨lv₀, ls₀⟩ = ⟨lv₀, ls⟩ := by
            cases ls <;> cases ls₀ <;> simp_all [litNegate]
          rwa [hneg]
        have hl₀_eq : l = l₀ := by
          rcases l with ⟨lv, ls⟩
          rcases l₀ with ⟨lv₀, ls₀⟩
          dsimp only at hvar hs_eq
          subst hvar; subst hs_eq; rfl
        have hf0 := hbad0 l₀ hl₀
        rw [← hl₀_eq, hla] at hf0
        cases hf0
      refine decide_eq_true ⟨l, hlC, ?_⟩
      dsimp only [Lit.eval, a']
      simp only [hl_not_V₀, ↓reduceDIte]
      exact hla⟩⟩
  have hf_inj : Function.Injective f := by
    intro ⟨⟨a₁, ha₁⟩, β₁⟩ ⟨⟨a₂, ha₂⟩, β₂⟩ heq
    have hfun : (f ⟨⟨a₁, ha₁⟩, β₁⟩).1 = (f ⟨⟨a₂, ha₂⟩, β₂⟩).1 := congrArg Subtype.val heq
    have hβ : β₁ = β₂ := by
      ext ⟨v, hv⟩
      have hv_eq := congrFun hfun v
      dsimp only [f] at hv_eq
      simpa [hv] using hv_eq
    have ha : a₁ = a₂ := by
      ext v
      by_cases hv : v ∈ V₀
      · rcases Finset.mem_image.mp hv with ⟨l₀, hl₀, rfl⟩
        have hf1 : ∀ l ∈ C₀, l.eval a₁ = false := fun l hl => by
          have hfalse := decide_eq_false_iff_not.mp (Finset.mem_filter.mp ha₁).2.1
          cases hev : l.eval a₁
          · rfl
          · exact False.elim (hfalse ⟨l, hl, hev⟩)
        have hf2 : ∀ l ∈ C₀, l.eval a₂ = false := fun l hl => by
          have hfalse := decide_eq_false_iff_not.mp (Finset.mem_filter.mp ha₂).2.1
          cases hev : l.eval a₂
          · rfl
          · exact False.elim (hfalse ⟨l, hl, hev⟩)
        have e1 := hf1 l₀ hl₀
        have e2 := hf2 l₀ hl₀
        dsimp only [Lit.eval] at e1 e2
        cases ha1 : a₁ l₀.var <;> cases ha2 : a₂ l₀.var <;> cases hs : l₀.sign <;>
          simp_all
      · have hv_eq := congrFun hfun v
        dsimp only [f] at hv_eq
        simpa [hv] using hv_eq
    subst ha; subst hβ; rfl
  have hcard := Fintype.card_le_of_injective f hf_inj
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
    Fintype.card_coe, Fintype.card_coe, hV₀_card, Nat.mul_comm] at hcard
  exact hcard

/-- **Constructive `0`-BB Variable-Model Lopsided Lovász Local Lemma (`lopsided_lll_kcnf_sat`):**
For all `k ≥ 1` and `d : Nat` with `3 * (k * d + 1) ≤ 2 ^ k`, every clean `k`-uniform CNF `G`
with `∀ l, occLit G l ≤ d` is satisfiable (`SatAtMaxOcc k d`). -/
theorem lopsided_lll_kcnf_sat {k d : Nat} (hk : 1 ≤ k) (hbound : 3 * (k * d + 1) ≤ 2 ^ k) :
    SatAtMaxOcc k d := by
  intro n G hclean hcard hocc
  let D := k * d
  have hDbound : 3 * (D + 1) ≤ 2 ^ k := hbound
  let goodCount : Finset (Finset (Lit n)) → Nat := fun S =>
    (Finset.univ.filter (fun a : Assignment n => ∀ C ∈ S, evalClauseSetBool C a = true)).card
  have hkey : ∀ (m : Nat) (S : Finset (Finset (Lit n))),
      S ⊆ G → S.card ≤ m → ∀ C₀ ∈ G, C₀ ∉ S →
      (Finset.univ.filter (fun a : Assignment n =>
        evalClauseSetBool C₀ a = false ∧ ∀ C ∈ S, evalClauseSetBool C a = true)).card * (D + 1) ≤
      goodCount S := by
    intro m
    induction m with
    | zero =>
        intro S _ hSm C₀ hC₀ _
        have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hSm)
        subst hS0
        have hinj := clauseSet_bad_injection (hclean C₀ hC₀) (hcard C₀ hC₀) ∅ (fun _ h => by cases h)
        have hDk : D + 1 ≤ 2 ^ k := by omega
        calc _ * (D + 1) ≤ _ * 2 ^ k := Nat.mul_le_mul_left _ hDk
          _ = 2 ^ k * _ := Nat.mul_comm _ _
          _ ≤ goodCount ∅ := hinj
    | succ m ih =>
        intro S hSG hSm C₀ hC₀ hC₀nS
        let S₁ := S.filter (fun C => ¬ lopsidedConflict C₀ C)
        let S₂ := S.filter (fun C => lopsidedConflict C₀ C)
        have hS₂_card : S₂.card ≤ D := by
          have hsub : S₂ ⊆ C₀.biUnion (fun l => G.filter (fun C => litNegate l ∈ C)) := by
            intro C hC
            have hC' := Finset.mem_filter.mp hC
            rcases hC'.2 with ⟨l, hlC₀, hneg⟩
            exact Finset.mem_biUnion.mpr ⟨l, hlC₀, Finset.mem_filter.mpr ⟨hSG hC'.1, hneg⟩⟩
          calc S₂.card
              ≤ (C₀.biUnion (fun l => G.filter (fun C => litNegate l ∈ C))).card :=
                Finset.card_le_card hsub
            _ ≤ ∑ l ∈ C₀, (G.filter (fun C => litNegate l ∈ C)).card := Finset.card_biUnion_le
            _ ≤ ∑ _l ∈ C₀, d := Finset.sum_le_sum fun l _ => hocc (litNegate l)
            _ = C₀.card * d := by rw [Finset.sum_const, smul_eq_mul]
            _ = D := by rw [hcard C₀ hC₀]
        have hstep_good : ∀ (T : Finset (Finset (Lit n))) (C : Finset (Lit n)),
            T ⊆ G → T.card ≤ m → C ∈ G → C ∉ T →
            D * goodCount T ≤ goodCount (insert C T) * (D + 1) := by
          intro T C hTG hTm hCG hCnT
          have hbad := ih T hTG hTm C hCG hCnT
          let A := Finset.univ.filter (fun a : Assignment n => ∀ B ∈ T, evalClauseSetBool B a = true)
          let A₁ := A.filter (fun a => evalClauseSetBool C a = true)
          let A₀ := A.filter (fun a => evalClauseSetBool C a = false)
          have hpart : A₁.card + A₀.card = goodCount T := by
            have hdisj : Disjoint A₁ A₀ := Finset.disjoint_filter.mpr fun a _ ht hf => by
              rw [ht] at hf; cases hf
            have hun : A₁ ∪ A₀ = A := by
              ext a; simp only [Finset.mem_union, Finset.mem_filter, A₁, A₀]
              cases evalClauseSetBool C a <;> tauto
            rw [← Finset.card_union_of_disjoint hdisj, hun]
          have hA₁_eq : A₁.card = goodCount (insert C T) := by
            congr 1; ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, A₁, A]
            constructor
            · rintro ⟨hT, hC⟩ B (rfl | hBT)
              · exact hC
              · exact hT B hBT
            · intro h
              exact ⟨fun B hB => h B (Or.inr hB), h C (Or.inl rfl)⟩
          have hA₀_eq : A₀.card = (Finset.univ.filter (fun a : Assignment n =>
              evalClauseSetBool C a = false ∧ ∀ B ∈ T, evalClauseSetBool B a = true)).card := by
            congr 1; ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, A₀, A]
            tauto
          rw [← hA₀_eq] at hbad
          rw [Nat.mul_add, Nat.mul_one, ← hpart, Nat.mul_comm A₀.card D] at hbad
          have hDA₀ : D * A₀.card ≤ A₁.card := by omega
          calc D * goodCount T = D * (A₁.card + A₀.card) := by rw [hpart]
            _ = D * A₁.card + D * A₀.card := Nat.mul_add _ _ _
            _ ≤ D * A₁.card + A₁.card := Nat.add_le_add_left hDA₀ _
            _ = goodCount (insert C T) * (D + 1) := by rw [← hA₁_eq]; ring
        have hS_split : S = S₁ ∪ S₂ := by
          ext C; simp only [Finset.mem_union, Finset.mem_filter, S₁, S₂]; tauto
        have hS₁_disj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
        have hS₁_sub : S₁ ⊆ G := Finset.Subset.trans (Finset.filter_subset _ S) hSG
        have hchain : ∀ (T : Finset (Finset (Lit n))),
            T ⊆ S₂ → S₁.card + T.card ≤ m + 1 →
            D ^ T.card * goodCount S₁ ≤ goodCount (S₁ ∪ T) * (D + 1) ^ T.card := by
          intro T
          induction T using Finset.induction_on with
          | empty => intro _ _; simp
          | insert C T hCnT ihT =>
              intro hTsub hTm
              have hC_in_S₂ : C ∈ S₂ := hTsub (Finset.mem_insert_self C T)
              have hC_in_S : C ∈ S := (Finset.mem_filter.mp hC_in_S₂).1
              have hC_in_G : C ∈ G := hSG hC_in_S
              have hT_sub : T ⊆ S₂ := Finset.Subset.trans (Finset.subset_insert C T) hTsub
              have hT_card_lt : S₁.card + T.card < S₁.card + (insert C T).card := by
                rw [Finset.card_insert_of_notMem hCnT]; omega
              have hih := ihT hT_sub (by omega)
              have hC_nin_union : C ∉ S₁ ∪ T := by
                intro hmem
                rcases Finset.mem_union.mp hmem with h1 | h2
                · exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp hC_in_S₂).2
                · exact hCnT h2
              have hcard_union : (S₁ ∪ T).card ≤ m := by
                calc (S₁ ∪ T).card ≤ S₁.card + T.card := Finset.card_union_le S₁ T
                  _ ≤ m := by omega
              have hsub_union : S₁ ∪ T ⊆ G := Finset.union_subset hS₁_sub
                (Finset.Subset.trans hT_sub (Finset.Subset.trans (Finset.filter_subset _ S) hSG))
              have hstep := hstep_good (S₁ ∪ T) C hsub_union hcard_union hC_in_G hC_nin_union
              have hU_eq : insert C (S₁ ∪ T) = S₁ ∪ insert C T := by
                ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto
              rw [hU_eq] at hstep
              rw [Finset.card_insert_of_notMem hCnT, Nat.pow_succ, Nat.pow_succ]
              calc D ^ T.card * D * goodCount S₁
                  = D * (D ^ T.card * goodCount S₁) := by ring
                _ ≤ D * (goodCount (S₁ ∪ T) * (D + 1) ^ T.card) := Nat.mul_le_mul_left D hih
                _ = (D * goodCount (S₁ ∪ T)) * (D + 1) ^ T.card := by ring
                _ ≤ (goodCount (S₁ ∪ insert C T) * (D + 1)) * (D + 1) ^ T.card :=
                    Nat.mul_le_mul_right _ hstep
                _ = goodCount (S₁ ∪ insert C T) * ((D + 1) ^ T.card * (D + 1)) := by ring
        have hinj := clauseSet_bad_injection (hclean C₀ hC₀) (hcard C₀ hC₀) S₁
          (fun C hC => (Finset.mem_filter.mp hC).2)
        have hbad_le_S₁ : (Finset.univ.filter (fun a : Assignment n =>
            evalClauseSetBool C₀ a = false ∧ ∀ C ∈ S, evalClauseSetBool C a = true)).card ≤
            (Finset.univ.filter (fun a : Assignment n =>
              evalClauseSetBool C₀ a = false ∧ ∀ C ∈ S₁, evalClauseSetBool C a = true)).card := by
          refine Finset.card_le_card fun a ha => ?_
          have ha' := Finset.mem_filter.mp ha
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'.2.1,
            fun C hC => ha'.2.2 C (Finset.filter_subset _ S hC)⟩
        by_cases hD0 : D = 0
        · have hS₂_0 : S₂.card = 0 := by rw [hD0] at hS₂_card; omega
          have hS₂_e : S₂ = ∅ := Finset.card_eq_zero.mp hS₂_0
          have hSeq : S = S₁ := by rw [hS_split, hS₂_e, Finset.union_empty]
          have h2k_pos : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
          rw [hSeq, hD0]
          calc _ * (0 + 1) ≤ _ * 2 ^ k := Nat.mul_le_mul_left _ h2k_pos
            _ = 2 ^ k * _ := Nat.mul_comm _ _
            _ ≤ goodCount S₁ := hinj
        · have hD1 : 1 ≤ D := Nat.pos_of_ne_zero hD0
          have hScard_eq : S₁.card + S₂.card = S.card := by
            rw [← Finset.card_union_of_disjoint hS₁_disj, ← hS_split]
          have hch := hchain S₂ (Finset.Subset.refl S₂) (by omega)
          rw [← hS_split] at hch
          have hfac := lll_factor_ineq hD1 hS₂_card hDbound
          have hpow_eq : (D + 1) ^ (S₂.card + 1) = (D + 1) * (D + 1) ^ S₂.card := by
            rw [Nat.pow_succ, Nat.mul_comm]
          have hDr_pos : 0 < (D + 1) ^ S₂.card := Nat.pow_pos (Nat.succ_pos D)
          have hprod : (Finset.univ.filter (fun a : Assignment n =>
              evalClauseSetBool C₀ a = false ∧ ∀ C ∈ S, evalClauseSetBool C a = true)).card *
              (D + 1) * (D + 1) ^ S₂.card ≤ goodCount S * (D + 1) ^ S₂.card := by
            calc _ * (D + 1) * (D + 1) ^ S₂.card
                = _ * (D + 1) ^ (S₂.card + 1) := by rw [hpow_eq, Nat.mul_assoc]
              _ ≤ (Finset.univ.filter (fun a : Assignment n =>
                    evalClauseSetBool C₀ a = false ∧
                    ∀ C ∈ S₁, evalClauseSetBool C a = true)).card * (D + 1) ^ (S₂.card + 1) :=
                  Nat.mul_le_mul_right _ hbad_le_S₁
              _ ≤ (Finset.univ.filter (fun a : Assignment n =>
                    evalClauseSetBool C₀ a = false ∧
                    ∀ C ∈ S₁, evalClauseSetBool C a = true)).card * (2 ^ k * D ^ S₂.card) :=
                  Nat.mul_le_mul_left _ hfac
              _ = D ^ S₂.card * (2 ^ k * (Finset.univ.filter (fun a : Assignment n =>
                    evalClauseSetBool C₀ a = false ∧
                    ∀ C ∈ S₁, evalClauseSetBool C a = true)).card) := by ring
              _ ≤ D ^ S₂.card * goodCount S₁ := Nat.mul_le_mul_left _ hinj
              _ ≤ goodCount S * (D + 1) ^ S₂.card := hch
          exact Nat.le_of_mul_le_mul_right hprod hDr_pos
  have hpos_all : ∀ T : Finset (Finset (Lit n)), T ⊆ G → 0 < goodCount T := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
        intro _
        have heq : goodCount ∅ = 2 ^ n := by
          dsimp only [goodCount]
          simp [Finset.card_univ, Fintype.card_bool, Fintype.card_fin]
        rw [heq]
        exact Nat.pow_pos (by decide)
    | insert C T hCnT ihT =>
        intro hTsub
        have hCG := hTsub (Finset.mem_insert_self C T)
        have hTsub' : T ⊆ G := Finset.Subset.trans (Finset.subset_insert C T) hTsub
        have hposT := ihT hTsub'
        let A := Finset.univ.filter (fun a : Assignment n => ∀ B ∈ T, evalClauseSetBool B a = true)
        let A₁ := A.filter (fun a => evalClauseSetBool C a = true)
        let A₀ := A.filter (fun a => evalClauseSetBool C a = false)
        have hpart : A₁.card + A₀.card = goodCount T := by
          have hdisj : Disjoint A₁ A₀ := Finset.disjoint_filter.mpr fun a _ ht hf => by
            rw [ht] at hf; cases hf
          have hun : A₁ ∪ A₀ = A := by
            ext a; simp only [Finset.mem_union, Finset.mem_filter, A₁, A₀]
            cases evalClauseSetBool C a <;> tauto
          rw [← Finset.card_union_of_disjoint hdisj, hun]
        have hA₁_eq : A₁.card = goodCount (insert C T) := by
          congr 1; ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, A₁, A]
          constructor
          · rintro ⟨hT, hC⟩ B (rfl | hBT)
            · exact hC
            · exact hT B hBT
          · intro h
            exact ⟨fun B hB => h B (Or.inr hB), h C (Or.inl rfl)⟩
        have hA₀_eq : A₀.card = (Finset.univ.filter (fun a : Assignment n =>
            evalClauseSetBool C a = false ∧ ∀ B ∈ T, evalClauseSetBool B a = true)).card := by
          congr 1; ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, A₀, A]
          tauto
        by_cases hD0 : D = 0
        · have hinj := clauseSet_bad_injection (hclean C hCG) (hcard C hCG) T (fun B hB => by
            rintro ⟨l, _, _⟩
            have hocc0 : occLit G (litNegate l) = 0 := by
              have hle := hocc (litNegate l)
              have hkpos : 0 < k := hk
              have hd0 : d = 0 := by
                rcases Nat.eq_zero_or_pos d with rfl | hdpos
                · rfl
                · have : 0 < k * d := Nat.mul_pos hkpos hdpos
                  omega
              omega
            have hmemG : B ∈ G.filter (fun C' => litNegate l ∈ C') :=
              Finset.mem_filter.mpr ⟨hTsub' hB, by assumption⟩
            have hcardPos : 0 < occLit G (litNegate l) := Finset.card_pos.mpr ⟨B, hmemG⟩
            omega)
          have h2k : 2 ≤ 2 ^ k := by
            calc 2 = 2 ^ 1 := rfl
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
          have h2le : 2 * A₀.card ≤ goodCount T := by
            rw [hA₀_eq]
            exact le_trans (Nat.mul_le_mul_right _ h2k) hinj
          rw [hA₁_eq] at hpart
          omega
        · have hbad := hkey G.card T hTsub' (Finset.card_le_card hTsub') C hCG hCnT
          have h2le : 2 * A₀.card ≤ goodCount T := by
            have hbad' : A₀.card * (D + 1) ≤ goodCount T := hA₀_eq ▸ hbad
            calc 2 * A₀.card = A₀.card * 2 := Nat.mul_comm _ _
              _ ≤ A₀.card * (D + 1) := Nat.mul_le_mul_left _ (by omega)
              _ ≤ goodCount T := hbad'
          rw [hA₁_eq] at hpart
          omega
  have hposG := hpos_all G (Finset.Subset.refl G)
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hposG
  have ha' := (Finset.mem_filter.mp ha).2
  exact ⟨a, fun C hC => of_decide_eq_true (ha' C hC)⟩

/-- Explicit constructive `0`-BB lower bound on `focc(k)` from `lopsided_lll_kcnf_sat`:
`foccLB k = (2^k - 3) / (3 * k)` for `k ≥ 1` (and `0` at `k = 0`). -/
def foccLB (k : Nat) : Nat :=
  if k = 0 then 0 else (2 ^ k - 3) / (3 * k)

/-- Every `k ≥ 1` satisfies `SatAtMaxOcc k (foccLB k)`. -/
theorem satAtMaxOcc_foccLB {k : Nat} (hk : 1 ≤ k) : SatAtMaxOcc k (foccLB k) := by
  by_cases hk1 : k = 1
  · subst hk1
    intro n G _ hcard hocc
    have hf0 : foccLB 1 = 0 := by decide
    have hGe : G = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro C hC
      have hc1 : C.card = 1 := hcard C hC
      obtain ⟨l, hl⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
      have hpos : 1 ≤ occLit G l := Finset.card_pos.mpr ⟨C, Finset.mem_filter.mpr ⟨hC, hl⟩⟩
      have hle0 := hocc l
      rw [hf0] at hle0
      omega
    subst hGe
    exact ⟨fun _ => false, fun C hC => by cases hC⟩
  · have hk2 : 2 ≤ k := by omega
    have h4 : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk2
    have hk_ne : k ≠ 0 := by omega
    have h3k_pos : 0 < 3 * k := by omega
    have hdiv : 3 * k * foccLB k ≤ 2 ^ k - 3 := by
      dsimp only [foccLB]
      rw [ite_eq_right_iff.mpr ?_]
      · exact Nat.mul_div_le (2 ^ k - 3) (3 * k)
      · intro h; exact absurd h hk_ne
    have hbound : 3 * (k * foccLB k + 1) ≤ 2 ^ k := by
      calc 3 * (k * foccLB k + 1) = 3 * k * foccLB k + 3 := by ring
        _ ≤ (2 ^ k - 3) + 3 := Nat.add_le_add_right hdiv 3
        _ = 2 ^ k := Nat.sub_add_cancel (by omega)
    exact lopsided_lll_kcnf_sat hk hbound

/-- **Scheder `Lemma 2.3`:**
Let `k ≥ 1`, `G` be a clean `k`-uniform weakly linear set-CNF, and suppose `SatAtMaxOcc (k - 1) d`.
If at most `d + 1` literals have `occLit G l ≥ d + 1`, then `G` is satisfiable. -/
theorem lemma2_3_weaklyLinear_sat_of_few_highOcc {n k d : Nat} (hk : 1 ≤ k)
    {G : Finset (Finset (Lit n))} (hwl : IsWeaklyLinearClauseSet G)
    (hcard : ∀ C ∈ G, C.card = k) (hsat : SatAtMaxOcc (k - 1) d)
    (hfew : (Finset.univ.filter (fun l : Lit n => d + 1 ≤ occLit G l)).card ≤ d + 1) :
    ∃ a : Assignment n, ∀ C ∈ G, ∃ l ∈ C, l.eval a = true := by
  classical
  by_cases hGe : G = ∅
  · subst hGe
    exact ⟨fun _ => false, fun C hC => by cases hC⟩
  · have hGne : G.Nonempty := Finset.nonempty_iff_ne_empty.mpr hGe
    obtain ⟨C₀, hC₀⟩ := hGne
    obtain ⟨l₀, _⟩ := Finset.card_pos.mp (by rw [hcard C₀ hC₀]; omega)
    have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) l₀.var.isLt
    let pickMax : Finset (Lit n) → Lit n := fun C =>
      if hne : C.Nonempty then Classical.choose (Finset.exists_max_image C (occLit G) hne)
      else ⟨⟨0, hn_pos⟩, false⟩
    have hpick_mem : ∀ C ∈ G, pickMax C ∈ C := by
      intro C hC
      have hne : C.Nonempty := Finset.card_pos.mp (by rw [hcard C hC]; omega)
      dsimp only [pickMax]
      simp only [hne, ↓reduceDIte]
      exact (Classical.choose_spec (Finset.exists_max_image C (occLit G) hne)).1
    have hpick_max : ∀ C ∈ G, ∀ l ∈ C, occLit G l ≤ occLit G (pickMax C) := by
      intro C hC l hl
      have hne : C.Nonempty := Finset.card_pos.mp (by rw [hcard C hC]; omega)
      dsimp only [pickMax]
      simp only [hne, ↓reduceDIte]
      exact (Classical.choose_spec (Finset.exists_max_image C (occLit G) hne)).2 l hl
    let drop : Finset (Lit n) → Finset (Lit n) := fun C => C.erase (pickMax C)
    let G' := G.image drop
    have hG'_clean : IsCleanClauseSet G' := by
      intro C' hC'
      rcases Finset.mem_image.mp hC' with ⟨C, hCG, rfl⟩
      exact clauseSetIsClean_erase (hwl.1 C hCG) _
    have hG'_card : ∀ C' ∈ G', C'.card = k - 1 := by
      intro C' hC'
      rcases Finset.mem_image.mp hC' with ⟨C, hCG, rfl⟩
      rw [Finset.card_erase_of_mem (hpick_mem C hCG), hcard C hCG]
    have hG'_occ : ∀ u : Lit n, occLit G' u ≤ d := by
      intro u
      by_contra hgt
      have htu : d + 1 ≤ occLit G' u := by omega
      let S := G'.filter (fun C' => u ∈ C')
      have hScard : d + 1 ≤ S.card := htu
      let pre : Finset (Lit n) → Finset (Lit n) := fun C' =>
        if h : ∃ C ∈ G, drop C = C' then Classical.choose h else ∅
      have hpre_spec : ∀ C' ∈ S, pre C' ∈ G ∧ drop (pre C') = C' := by
        intro C' hC'
        have hC'G' := (Finset.mem_filter.mp hC').1
        obtain ⟨C, hCG, hCeq⟩ := Finset.mem_image.mp hC'G'
        have hex : ∃ C ∈ G, drop C = C' := ⟨C, hCG, hCeq⟩
        dsimp only [pre]
        simp only [hex, ↓reduceDIte]
        exact Classical.choose_spec hex
      have hpre_inj : ∀ C₁' ∈ S, ∀ C₂' ∈ S, pre C₁' = pre C₂' → C₁' = C₂' := by
        intro C₁' h₁ C₂' h₂ heq
        have h1 := (hpre_spec C₁' h₁).2
        have h2 := (hpre_spec C₂' h₂).2
        rw [← h1, ← h2, heq]
      have hu_in_pre : ∀ C' ∈ S, u ∈ pre C' := by
        intro C' hC'
        have hmem := (Finset.mem_filter.mp hC').2
        rw [← (hpre_spec C' hC').2] at hmem
        exact Finset.mem_of_mem_erase hmem
      have hu_occ : d + 1 ≤ occLit G u := by
        have hsub : S.image pre ⊆ G.filter (fun C => u ∈ C) := by
          intro C hC
          rcases Finset.mem_image.mp hC with ⟨C', hC'S, rfl⟩
          exact Finset.mem_filter.mpr ⟨(hpre_spec C' hC'S).1, hu_in_pre C' hC'S⟩
        have himg_card : (S.image pre).card = S.card :=
          Finset.card_image_of_injOn fun C₁' h₁ C₂' h₂ h => hpre_inj C₁' h₁ C₂' h₂ h
        calc d + 1 ≤ S.card := hScard
          _ = (S.image pre).card := himg_card.symm
          _ ≤ occLit G u := Finset.card_le_card hsub
      let remLit : Finset (Lit n) → Lit n := fun C' => pickMax (pre C')
      have hrem_ne_u : ∀ C' ∈ S, remLit C' ≠ u := by
        intro C' hC' heq
        have huC' : u ∈ C' := (Finset.mem_filter.mp hC').2
        rw [← (hpre_spec C' hC').2] at huC'
        dsimp only [drop] at huC'
        rw [← heq] at huC'
        exact Finset.notMem_erase _ _ huC'
      have hrem_inj : ∀ C₁' ∈ S, ∀ C₂' ∈ S, remLit C₁' = remLit C₂' → C₁' = C₂' := by
        intro C₁' h₁ C₂' h₂ heq
        by_contra hne
        have hpre_ne : pre C₁' ≠ pre C₂' := fun h => hne (hpre_inj C₁' h₁ C₂' h₂ h)
        have hsub : ({u, remLit C₁'} : Finset (Lit n)) ⊆ pre C₁' ∩ pre C₂' := by
          intro l hl
          simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          rw [Finset.mem_inter]
          rcases hl with rfl | rfl
          · exact ⟨hu_in_pre C₁' h₁, hu_in_pre C₂' h₂⟩
          · exact ⟨hpick_mem _ (hpre_spec C₁' h₁).1,
              heq ▸ hpick_mem _ (hpre_spec C₂' h₂).1⟩
        have hne_ur : u ≠ remLit C₁' := (hrem_ne_u C₁' h₁).symm
        have h2le : 2 ≤ (pre C₁' ∩ pre C₂').card := by
          simpa [Finset.card_pair hne_ur] using Finset.card_le_card hsub
        have h1le := hwl.2 _ (hpre_spec C₁' h₁).1 _ (hpre_spec C₂' h₂).1 hpre_ne
        omega
      have hrem_high : ∀ C' ∈ S, d + 1 ≤ occLit G (remLit C') := by
        intro C' hC'
        exact le_trans hu_occ (hpick_max _ (hpre_spec C' hC').1 u (hu_in_pre C' hC'))
      let High := Finset.univ.filter (fun l : Lit n => d + 1 ≤ occLit G l)
      have hhigh_sub : insert u (S.image remLit) ⊆ High := by
        intro l hl
        rcases Finset.mem_insert.mp hl with rfl | him
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_occ⟩
        · rcases Finset.mem_image.mp him with ⟨C', hC'S, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrem_high C' hC'S⟩
      have hu_nin : u ∉ S.image remLit := by
        intro hm
        rcases Finset.mem_image.mp hm with ⟨C', hC'S, heq⟩
        exact hrem_ne_u C' hC'S heq
      have hcard_big : S.card + 1 ≤ High.card := by
        calc S.card + 1
            = (S.image remLit).card + 1 := by
              rw [Finset.card_image_of_injOn fun C₁' h₁ C₂' h₂ h => hrem_inj C₁' h₁ C₂' h₂ h]
          _ = (insert u (S.image remLit)).card := (Finset.card_insert_of_notMem hu_nin).symm
          _ ≤ High.card := Finset.card_le_card hhigh_sub
      have hfew' : High.card ≤ d + 1 := hfew
      omega
    obtain ⟨a, ha⟩ := hsat n G' hG'_clean hG'_card hG'_occ
    refine ⟨a, fun C hC => ?_⟩
    obtain ⟨l, hl, hla⟩ := ha (drop C) (Finset.mem_image_of_mem drop hC)
    exact ⟨l, Finset.mem_of_mem_erase hl, hla⟩

/-- **Welzl's Lemma (`Lemma 2.4`):**
For every `d : Nat`, every linear `(d, d)`-rich hypergraph `E` on a finite type `V` has at least
`d * (d + 1) / 2` edges (`Nat.choose (d + 1) 2`). -/
theorem lemma2_4_rich_linear_hg_edges {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ (d : Nat) (E : Finset (Finset V)),
      IsLinearHG E → IsRichHG E d d → d * (d + 1) / 2 ≤ E.card
  | 0, E, _, _ => by simp
  | d + 1, E, hlin, hrich => by
      let High := Finset.univ.filter (fun v : V => d + 1 ≤ hgDeg E v)
      have hpos : 0 < High.card := by
        have h : d + 1 ≤ High.card := hrich
        omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      have hv_deg : d + 1 ≤ hgDeg E v := (Finset.mem_filter.mp hv).2
      let Ev := E.filter (fun e => v ∈ e)
      let E' := E.filter (fun e => v ∉ e)
      have hpart : E'.card + Ev.card = E.card := by
        have hdisj : Disjoint E' Ev := Finset.disjoint_filter.mpr fun e _ hn hm => hn hm
        have hun : E' ∪ Ev = E := by
          ext e; simp only [Finset.mem_union, Finset.mem_filter, E', Ev]; tauto
        rw [← Finset.card_union_of_disjoint hdisj, hun]
      have hlin' : IsLinearHG E' := fun e₁ h₁ e₂ h₂ hne =>
        hlin e₁ (Finset.filter_subset _ E h₁) e₂ (Finset.filter_subset _ E h₂) hne
      have hrich' : IsRichHG E' d d := by
        let High' := Finset.univ.filter (fun u : V => d ≤ hgDeg E' u)
        have hsub : High.erase v ⊆ High' := by
          intro u hu
          have hne : u ≠ v := (Finset.mem_erase.mp hu).1
          have huH := (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2
          have hubad : (E.filter (fun e => u ∈ e ∧ v ∈ e)).card ≤ 1 := by
            refine Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ => ?_
            by_contra hne_e
            have h₁' := Finset.mem_filter.mp h₁
            have h₂' := Finset.mem_filter.mp h₂
            have hsub_uv : ({u, v} : Finset V) ⊆ e₁ ∩ e₂ := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rw [Finset.mem_inter]
              rcases hz with rfl | rfl
              · exact ⟨h₁'.2.1, h₂'.2.1⟩
              · exact ⟨h₁'.2.2, h₂'.2.2⟩
            have h2le : 2 ≤ (e₁ ∩ e₂).card := by
              simpa [Finset.card_pair hne] using Finset.card_le_card hsub_uv
            have h1le := hlin e₁ h₁'.1 e₂ h₂'.1 hne_e
            omega
          have hdeg_split : hgDeg E' u + (E.filter (fun e => u ∈ e ∧ v ∈ e)).card = hgDeg E u := by
            dsimp only [hgDeg]
            let Au := E.filter (fun e => u ∈ e)
            have hdisj : Disjoint (E'.filter (fun e => u ∈ e))
                (E.filter (fun e => u ∈ e ∧ v ∈ e)) :=
              Finset.disjoint_left.mpr fun e h1 h2 =>
                (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).2.2
            have hun : E'.filter (fun e => u ∈ e) ∪ E.filter (fun e => u ∈ e ∧ v ∈ e) = Au := by
              ext e; simp only [Finset.mem_union, Finset.mem_filter, E', Au]; tauto
            rw [← Finset.card_union_of_disjoint hdisj, hun]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have hcard_erase : d ≤ (High.erase v).card := by
          rw [Finset.card_erase_of_mem hv]
          have h : d + 1 ≤ High.card := hrich
          omega
        exact le_trans hcard_erase (Finset.card_le_card hsub)
      have hih := lemma2_4_rich_linear_hg_edges d E' hlin' hrich'
      have hEv_ge : d + 1 ≤ Ev.card := hv_deg
      have htri : (d + 1) * (d + 2) / 2 = d * (d + 1) / 2 + (d + 1) := by
        have hmul : (d + 1) * (d + 2) = d * (d + 1) + 2 * (d + 1) := by ring
        rw [hmul, Nat.add_mul_div_left _ _ (by decide)]
      change (d + 1) * (d + 2) / 2 ≤ E.card
      omega

/-- Tightness of `Lemma 2.4`: the complete graph `K_{d+1}` (`2`-uniform hypergraph on `d + 1`
vertices) is linear, `(d, d)`-rich, and has exactly `d * (d + 1) / 2` edges. -/
theorem lemma2_4_tight_complete_graph (d : Nat) :
    let E := (Finset.univ : Finset (Fin (d + 1))).powersetCard 2
    IsUniformHG 2 E ∧ IsLinearHG E ∧ IsRichHG E d d ∧ E.card = d * (d + 1) / 2 := by
  let E := (Finset.univ : Finset (Fin (d + 1))).powersetCard 2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    exact (Finset.mem_powersetCard.mp he).2
  · intro e₁ he₁ e₂ he₂ hne
    have h1 := (Finset.mem_powersetCard.mp he₁).2
    have h2 := (Finset.mem_powersetCard.mp he₂).2
    by_contra hgt
    have h2le : 2 ≤ (e₁ ∩ e₂).card := by omega
    have hsub1 : e₁ ∩ e₂ = e₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have hsub2 : e₁ ∩ e₂ = e₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hne (hsub1.symm.trans hsub2)
  · have hdeg : ∀ v : Fin (d + 1), hgDeg E v = d := by
      intro v
      dsimp only [hgDeg, E]
      let f : Fin (d + 1) → Finset (Fin (d + 1)) := fun u => {u, v}
      have heq : (Finset.univ.powersetCard 2).filter (fun e => v ∈ e) =
          (Finset.univ.erase v).image f := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, f]
        constructor
        · rintro ⟨hc2, hv⟩
          have hc1 : 1 ≤ (e.erase v).card := by rw [Finset.card_erase_of_mem hv, hc2]
          obtain ⟨u, hu⟩ := Finset.card_pos.mp hc1
          have hne : u ≠ v := (Finset.mem_erase.mp hu).1
          refine ⟨u, hne, ?_⟩
          have hsub : {u, v} ⊆ e := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_of_mem_erase hu
            · exact hv
          exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne, hc2])
        · rintro ⟨u, hne, rfl⟩
          exact ⟨Finset.card_pair hne, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩
      rw [heq, Finset.card_image_of_injOn]
      · rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
        omega
      · intro u₁ h₁ u₂ h₂ hfeq
        have h1 := (Finset.mem_erase.mp h₁).1
        have h2 := (Finset.mem_erase.mp h₂).1
        have hm : u₁ ∈ f u₂ := by
          rw [← hfeq]; exact Finset.mem_insert_self u₁ {v}
        rcases Finset.mem_insert.mp hm with rfl | hv1
        · rfl
        · exfalso; exact h1 (Finset.mem_singleton.mp hv1)
    have hall : Finset.univ.filter (fun v : Fin (d + 1) => d ≤ hgDeg E v) = Finset.univ := by
      ext v; simp [hdeg v]
    dsimp only [IsRichHG]
    rw [hall, Finset.card_univ, Fintype.card_fin]
    omega
  · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_two_right]
    simp only [Nat.add_sub_cancel]
    rw [Nat.mul_comm]

/-- **Scheder `Theorem 1.2` Lower Bound (Parametric Form, `k ≥ 2`):**
If `SatAtMaxOcc (k - 1) d` holds, every unsatisfiable weakly linear `k`-CNF `F` has at least
`(d + 1) * (d + 2) / 2` distinct clauses. -/
theorem thm1_2_weaklyLinear_lower_bound_of {n k d : Nat} (hk : 2 ≤ k)
    {F : CNF n} (hkF : IsKCNF k F) (hwl : IsWeaklyLinearCNF F)
    (hunsat : CNF.Unsatisfiable F) (hsat : SatAtMaxOcc (k - 1) d) :
    (d + 1) * (d + 2) / 2 ≤ (cnfToClauseFinsets F).card ∧
    (d + 1) * (d + 2) / 2 ≤ F.length := by
  let G := cnfToClauseFinsets F
  have hG_clean_card := IsKCNF.toClauseFinsets hkF
  have hG_wl : IsWeaklyLinearClauseSet G := IsWeaklyBLinearCNF.toClauseFinsets hwl
  have hG_unsat : ¬ ∃ a : Assignment n, ∀ C ∈ G, ∃ l ∈ C, l.eval a = true := by
    rintro ⟨a, ha⟩
    have hsatF : CNF.eval F a = true := by
      refine (CNF.eval_eq_true_iff F a).mpr fun c hc => ?_
      have hCG : c.toFinset ∈ G := mem_cnfToClauseFinsets_iff.mpr ⟨c, hc, rfl⟩
      obtain ⟨l, hl, hla⟩ := ha c.toFinset hCG
      exact (Clause.eval_eq_true_iff c a).mpr ⟨l, List.mem_toFinset.mp hl, hla⟩
    have hfa := hunsat a
    rw [hsatF] at hfa
    cases hfa
  have hrich_plus2 : d + 2 ≤ (Finset.univ.filter (fun l : Lit n => d + 1 ≤ occLit G l)).card := by
    by_contra hle
    have hfew : (Finset.univ.filter (fun l : Lit n => d + 1 ≤ occLit G l)).card ≤ d + 1 := by omega
    exact hG_unsat (lemma2_3_weaklyLinear_sat_of_few_highOcc (by omega : 1 ≤ k) hG_wl
      (fun C hC => (hG_clean_card C hC).2) hsat hfew)
  have hG_lin_hg : IsLinearHG G := hG_wl.2
  have hG_rich : IsRichHG G (d + 1) (d + 1) := by
    dsimp only [IsRichHG, hgDeg, occLit] at hrich_plus2 ⊢
    exact Nat.le_of_succ_le hrich_plus2
  have h24 := lemma2_4_rich_linear_hg_edges (d + 1) G hG_lin_hg hG_rich
  have hlen : (cnfToClauseFinsets F).card ≤ F.length := by
    calc (cnfToClauseFinsets F).card
        = (F.map List.toFinset).toFinset.card := rfl
      _ ≤ (F.map List.toFinset).length := List.toFinset_card_le _
      _ = F.length := List.length_map _
  exact ⟨h24, le_trans h24 hlen⟩

/-- **Scheder `Theorem 1.2` Unconditional `0`-BB Lower Bound (`k ≥ 2`):**
Every unsatisfiable weakly linear `k`-CNF `F` (`k ≥ 2`) satisfies both the Welzl–LLL lower bound
`(foccLB (k - 1) + 1) * (foccLB (k - 1) + 2) / 2 ≤ (cnfToClauseFinsets F).card` and the explicit
quadratic-exponent bound `2 ^ (2 * k) ≤ 144 * (k - 1) ^ 2 * (cnfToClauseFinsets F).card`. -/
theorem thm1_2_weaklyLinear_lower_bound {n k : Nat} (hk : 2 ≤ k)
    {F : CNF n} (hkF : IsKCNF k F) (hwl : IsWeaklyLinearCNF F)
    (hunsat : CNF.Unsatisfiable F) :
    (foccLB (k - 1) + 1) * (foccLB (k - 1) + 2) / 2 ≤ (cnfToClauseFinsets F).card ∧
    2 ^ (2 * k) ≤ 144 * (k - 1) ^ 2 * (cnfToClauseFinsets F).card := by
  have h1 := (thm1_2_weaklyLinear_lower_bound_of hk hkF hwl hunsat
    (satAtMaxOcc_foccLB (by omega : 1 ≤ k - 1))).1
  refine ⟨h1, ?_⟩
  by_cases hk2 : k = 2
  · subst hk2
    have hpos : 1 ≤ (cnfToClauseFinsets F).card := by
      by_contra h0
      have hGe : cnfToClauseFinsets F = ∅ := Finset.card_eq_zero.mp (by omega)
      have hFe : F = [] := by
        cases F with
        | nil => rfl
        | cons c cs =>
            exfalso
            have hm : c.toFinset ∈ cnfToClauseFinsets (c :: cs) :=
              mem_cnfToClauseFinsets_iff.mpr ⟨c, List.mem_cons_self, rfl⟩
            rw [hGe] at hm
            cases hm
      have hev : CNF.eval F (fun _ => false) = true := by rw [hFe]; rfl
      have hf := hunsat (fun _ => false)
      rw [hev] at hf
      cases hf
    calc 2 ^ (2 * 2) = 16 := by decide
      _ ≤ 144 * (2 - 1) ^ 2 * (cnfToClauseFinsets F).card := by omega
  · have hk3 : 3 ≤ k := by omega
    let A := 2 ^ (k - 1)
    let b := 3 * (k - 1)
    let q := foccLB (k - 1)
    have hA4 : 4 ≤ A := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hkne1 : k - 1 ≠ 0 := by omega
    have hq_eq : q = (A - 3) / b := by
      dsimp only [q, foccLB]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hkne1)]
    have hbpos : 0 < b := by omega
    have hb_ge6 : 6 ≤ b := by omega
    have hmod_lt : (A - 3) % b < b := Nat.mod_lt (A - 3) hbpos
    have hdiv_eq : b * q + (A - 3) % b = A - 3 := by
      rw [hq_eq]
      exact Nat.div_add_mod (A - 3) b
    have hbq1 : A ≤ 2 * (b * (q + 1)) := by
      have h1' : A - 2 ≤ b * (q + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      omega
    have hbq2 : A ≤ b * (q + 2) := by
      rw [Nat.mul_add, show b * 2 = b + b by ring]
      omega
    have heven : 2 * ((q + 1) * (q + 2) / 2) = (q + 1) * (q + 2) := by
      have hmod2 : ((q + 1) * (q + 2)) % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
        · rw [Nat.mul_mod, Nat.add_mod q 1 2, Nat.add_mod q 2 2, h0]
        · rw [Nat.mul_mod, Nat.add_mod q 1 2, Nat.add_mod q 2 2, h1]
      omega
    have h4A : A ^ 2 ≤ 4 * b ^ 2 * ((q + 1) * (q + 2) / 2) := by
      calc A ^ 2 = A * A := by rw [Nat.pow_two]
        _ ≤ (2 * (b * (q + 1))) * (b * (q + 2)) := Nat.mul_le_mul hbq1 hbq2
        _ = 2 * b ^ 2 * ((q + 1) * (q + 2)) := by ring
        _ = 2 * b ^ 2 * (2 * ((q + 1) * (q + 2) / 2)) := by rw [heven]
        _ = 4 * b ^ 2 * ((q + 1) * (q + 2) / 2) := by ring
    have h2k : 2 ^ (2 * k) = 4 * A ^ 2 := by
      calc 2 ^ (2 * k) = 2 ^ (2 + (k - 1) * 2) := by congr 1; omega
        _ = 2 ^ 2 * 2 ^ ((k - 1) * 2) := Nat.pow_add _ _ _
        _ = 4 * A ^ 2 := by rw [Nat.pow_mul]
    have hcoeff : 4 * (4 * b ^ 2) = 144 * (k - 1) ^ 2 := by
      dsimp only [b]
      ring
    calc 2 ^ (2 * k) = 4 * A ^ 2 := h2k
      _ ≤ 4 * (4 * b ^ 2 * ((q + 1) * (q + 2) / 2)) := Nat.mul_le_mul_left 4 h4A
      _ = 144 * (k - 1) ^ 2 * ((q + 1) * (q + 2) / 2) := by rw [← Nat.mul_assoc, hcoeff]
      _ ≤ 144 * (k - 1) ^ 2 * (cnfToClauseFinsets F).card :=
          Nat.mul_le_mul_left _ h1

/-- **Scheder `Theorem 1.2` Constructive Upper Bound (`1 ≤ k`):**
For every `k ≥ 1`, there exists an unsatisfiable linear `k`-CNF formula `F` with at most
`4 * k ^ 2 * 4 ^ k` distinct clauses (via Bertrand's postulate, guarded `Lemma 2.2`, and
`Lemma 2.1`). -/
theorem thm1_2_linear_upper_bound {k : Nat} (hk : 1 ≤ k) :
    ∃ (n : Nat) (F : CNF n),
      IsKCNF k F ∧ IsLinearCNF F ∧ (F.map List.toFinset).Nodup ∧
      CNF.Unsatisfiable F ∧ F.length ≤ 4 * k ^ 2 * 4 ^ k := by
  by_cases hk1 : k = 1
  · subst hk1
    refine ⟨1, [[⟨0, true⟩], [⟨0, false⟩]], ?_, ?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · decide
    · intro a
      cases ha : a 0 <;> simp [CNF.eval, Clause.eval, Lit.eval, ha]
    · decide
  · have hk2 : 2 ≤ k := by omega
    have hk2k : 8 ≤ k * 2 ^ k := by
      have h2k : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := rfl
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk2
      exact Nat.mul_le_mul hk2 h2k
    obtain ⟨p, hp_prime, hp_lt, hp_le⟩ :=
      Nat.exists_prime_lt_and_le_two_mul (k * 2 ^ k - 1) (by omega)
    have hkp_le : k * 2 ^ k ≤ p := by
      have : k * 2 ^ k - 1 < p := hp_lt
      omega
    have hp_ub : p ≤ 2 * k * 2 ^ k := by
      calc p ≤ 2 * (k * 2 ^ k - 1) := hp_le
        _ ≤ 2 * (k * 2 ^ k) := Nat.mul_le_mul_left 2 (Nat.sub_le _ _)
        _ = 2 * k * 2 ^ k := by ring
    have hk_le_p : k ≤ p := by
      have h2k_pos : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
      calc k = k * 1 := (Nat.mul_one k).symm
        _ ≤ k * 2 ^ k := Nat.mul_le_mul_left k h2k_pos
        _ ≤ p := hkp_le
    have : Fact p.Prime := ⟨hp_prime⟩
    have hcard_zmod : Fintype.card (ZMod p) = p := ZMod.card p
    obtain ⟨E, hU, hL, hC⟩ :=
      lemma2_2_vandermonde_fin (F := ZMod p) hk2 (by rw [hcard_zmod]; exact hk_le_p)
    have hC_p : E.card = p ^ 2 := by rw [hC, hcard_zmod]
    have hm1 : 1 ≤ E.card := by
      rw [hC_p]
      have hp2 : 2 ≤ p := hp_prime.two_le
      nlinarith
    have hdens : (k * Fintype.card (ZMod p)) * 2 ^ k ≤ E.card := by
      calc (k * Fintype.card (ZMod p)) * 2 ^ k = (k * p) * 2 ^ k := by rw [hcard_zmod]
        _ = (k * 2 ^ k) * p := by ring
        _ ≤ p * p := Nat.mul_le_mul_right p hkp_le
        _ = p ^ 2 := by rw [Nat.pow_two]
        _ = E.card := hC_p.symm
    obtain ⟨F, hFlen, hFk, hFl, hFnd, hFunsat⟩ :=
      lemma2_1_dense_hg_to_unsat_linear_cnf hU hL hm1 hdens
    refine ⟨k * Fintype.card (ZMod p), F, hFk, hFl, hFnd, hFunsat, ?_⟩
    rw [hFlen, hC_p]
    calc p ^ 2 ≤ (2 * k * 2 ^ k) ^ 2 := Nat.pow_le_pow_left hp_ub 2
      _ = 4 * k ^ 2 * (2 ^ k) ^ 2 := by ring
      _ = 4 * k ^ 2 * 4 ^ k := by
          rw [← Nat.pow_mul, Nat.mul_comm k 2, Nat.pow_mul]

/-- **`[SCH10-E3]` `Theorem 1.2` Boundary Guards (`k = 0` and `k = 1`):**
1. At `k = 0`, `4 * 0 ^ 2 * 4 ^ 0 = 0 < 1`, whereas `[[]]` is an unsatisfiable linear `0`-CNF
   with `1` clause, confirming the `1 ≤ k` guard on `thm1_2_linear_upper_bound`;
2. At `k = 1`, `(k - 1) ^ 2 = 0` annihilates Scheder's printed denominator `8 * e^2 * (k - 1)^2`,
   `foccLB 0 = 0`, and `[[⟨0, true⟩], [⟨0, false⟩]]` is an unsatisfiable linear `1`-CNF with
   `2` clauses while `[]` witnesses `¬ SatAtMaxOcc 0 0`. -/
theorem sch10_e3_guards :
    (4 * 0 ^ 2 * 4 ^ 0 = 0 ∧
      let F₀ : CNF 0 := [[]]
      IsKCNF 0 F₀ ∧ IsLinearCNF F₀ ∧ CNF.Unsatisfiable F₀ ∧ 4 * 0 ^ 2 * 4 ^ 0 < F₀.length) ∧
    ((1 - 1) ^ 2 = 0 ∧ foccLB 0 = 0 ∧ ¬ SatAtMaxOcc 0 0 ∧
      let F₁ : CNF 1 := [[⟨0, true⟩], [⟨0, false⟩]]
      IsKCNF 1 F₁ ∧ IsLinearCNF F₁ ∧ CNF.Unsatisfiable F₁ ∧ F₁.length = 2) := by
  refine ⟨⟨rfl, ?_⟩, ⟨rfl, rfl, ?_, ?_⟩⟩
  · refine ⟨by decide, by decide, ?_, by decide⟩
    intro a; rfl
  · intro hsat
    obtain ⟨a, ha⟩ := hsat 0 {∅} (fun C hC => by
      rcases Finset.mem_singleton.mp hC with rfl
      intro l₁ l₂ h₁; cases h₁)
      (fun C hC => by rcases Finset.mem_singleton.mp hC with rfl; rfl)
      (fun l => Fin.elim0 l.var)
    obtain ⟨l, hl, _⟩ := ha ∅ (Finset.mem_singleton_self ∅)
    cases hl
  · refine ⟨by decide, by decide, ?_, by decide⟩
    intro a
    cases ha : a 0 <;> simp [CNF.eval, Clause.eval, Lit.eval, ha]

end PNP.WeaklyLinearExpWidthCore
