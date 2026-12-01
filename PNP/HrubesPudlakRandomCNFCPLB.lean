/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CuttingPlanesRealInterpolationCore

/-!
# Hrubeš–Pudlák Exponential Cutting Planes Lower Bounds for Random `Θ(log n)`-CNFs

This module formalizes the finite random `k`-CNF distribution, Hrubeš–Pudlák (*FOCS 2017* /
*J. ACM* 2018) random-versus-planted monotone real-circuit indistinguishability, and the
unconditional high-probability `2 ^ Ω(n ^ (1 / 8))` Cutting Planes (`CP`) refutation size lower
bound for random `Θ(log n)`-CNFs at clause density `m = 4 * n₀ * 2 ^ k`:

1. **Finite Uniform `k`-CNF Model & High-Probability Unsatisfiability (`random_kcnf_whp_unsat`):**
   - `KClause n k := Fin k → Lit n` (`Fintype.card = (2 * n) ^ k`) and
     `KCNF n k m := Fin m → KClause n k` (`Fintype.card = ((2 * n) ^ k) ^ m`).
   - Exact finite clause-satisfaction counting proves that whenever `1 ≤ n`, `1 ≤ k`, and
     `2 * n * 2 ^ k ≤ m`, at least a `1 - 2 ^ (-n)` fraction of all `m`-clause `k`-CNFs are
     unsatisfiable (`2 ^ n * (satKCNFs n k m).card ≤ Fintype.card (KCNF n k m)`).

2. **Random-vs-Planted Monotone Real Indistinguishability (`hp_random_vs_planted_monotone_real_lb`):**
   - Over the universal clause table `kcnfUniversalTable n k` of length `(2 * n) ^ k`, any
     `MonotoneRealCircuit` separating ≥ `1 / 2` of random `k`-CNFs from any planted-assignment
     `k`-CNF family `plantedKCNFs n k m α` must satisfy `(2 * n) ^ k ≤ 2 * m * (2 * C.size + 1)`.

3. **Partitioned Unsatisfiability Certificate & Exponential `CP` Lower Bound
   (`hrubes_pudlak_random_kcnf_cp_exp_lb`):**
   - On `n = n₀ + n₀` variables with `112 ≤ Nat.log2 n₀`, `L = Nat.log2 n₀ + 2`,
     `k = 48 * L = Θ(log n)`, `m = 4 * n₀ * 2 ^ k`, and `t = 2 ^ (Nat.log2 n₀ / 8) = n₀ ^ (1 / 8)`:
   - Using `cp_to_monotone_real_unsatCert`, `hp_unsatCert_subcnf_projection`, and the generic
     sunflower-approximation engine `gen_mrc_approx_circuit` from
     `PNP.CuttingPlanesRealInterpolationCore`, any `CP` refutation of any formula in the
     typical event `HrubesPudlakGoodKCNF` (`≥ 1 - 2 ^ (-L)` fraction of `KCNF n k m`) requires
     size `≥ 2 ^ (t - 1)`. Combining with `random_kcnf_whp_unsat`, at least a
     `1 - 2 ^ (-(Nat.log2 n₀ + 1))` fraction of all `m`-clause `k`-CNFs are simultaneously
     unsatisfiable and require exponential `CP` proof size `≥ 2 ^ (2 ^ (Nat.log2 n₀ / 8) - 1)`.

## Prior Art & Dependencies

Built directly on `PNP.CuttingPlanesRealInterpolationCore` and published `PNP.*` Cutting Planes
and monotone circuit formalizations (`PudlakRealMonotoneCore`, `PudlakCuttingPlanesLowerBound`,
`MonotoneUnsatCertificateCore`, `MonotoneKWAndRazborovBarrier`), alongside Mathlib finite set
and binomial combinatorics, cleanly adapted to the finite `KCNF` and sunflower-certificate
framework alongside external formalization ecosystems such as `cslib-community/cslib-frontier`
and `open-goat/pequalnp-proofs`.
-/

namespace PNP.HrubesPudlakRandomCNFCPLB

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution
open PNP.PudlakRealMonotoneCore
open PNP.PudlakCuttingPlanesLowerBound
open PNP.MonotoneUnsatCertificateCore
open PNP.MonotoneKWAndRazborovBarrier
open PNP.BoundedDepthFregeAndInterpolation
open PNP.CuttingPlanesRealInterpolationCore

/-! ## Section 1: Finite Random `k`-CNF Model & High-Probability Unsatisfiability -/

/-- A `k`-literal clause represented as a length-`k` vector of literals over `Fin n`. -/
abbrev KClause (n k : Nat) : Type := Fin k → Lit n

/-- An `m`-clause `k`-CNF formula represented as an `m`-tuple of `KClause n k`. -/
abbrev KCNF (n k m : Nat) : Type := Fin m → KClause n k

/-- Explicit equivalence `Lit n ≃ Fin n × Bool` for exact finite cardinality counting. -/
def litEquiv (n : Nat) : Lit n ≃ Fin n × Bool where
  toFun l := (l.var, l.sign)
  invFun p := ⟨p.1, p.2⟩
  left_inv l := by cases l; rfl
  right_inv p := by cases p; rfl

noncomputable instance (n : Nat) : Fintype (Lit n) :=
  Fintype.ofEquiv (Fin n × Bool) (litEquiv n).symm

/-- Exact cardinality of `Lit n`: `2 * n` literals. -/
theorem card_lit (n : Nat) : Fintype.card (Lit n) = 2 * n := by
  rw [Fintype.card_congr (litEquiv n), Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- Exact cardinality of `KClause n k`: `(2 * n) ^ k`. -/
theorem card_kClause (n k : Nat) : Fintype.card (KClause n k) = (2 * n) ^ k := by
  rw [Fintype.card_fun, card_lit, Fintype.card_fin]

/-- Exact cardinality of `KCNF n k m`: `((2 * n) ^ k) ^ m`. -/
theorem card_kCNF (n k m : Nat) : Fintype.card (KCNF n k m) = ((2 * n) ^ k) ^ m := by
  rw [Fintype.card_fun, card_kClause, Fintype.card_fin]

/-- Convert a `KClause n k` into a concrete `Clause n` (`List (Lit n)`). -/
def KClause.toClause {n k : Nat} (c : KClause n k) : Clause n :=
  (List.finRange k).map c

/-- Convert a `KCNF n k m` into a concrete `CNF n` (`List (Clause n)`). -/
def KCNF.toCNF {n k m : Nat} (F : KCNF n k m) : CNF n :=
  (List.finRange m).map (fun j => (F j).toClause)

/-- `KCNF.toCNF` has exact length `m`. -/
@[simp] theorem KCNF.toCNF_length {n k m : Nat} (F : KCNF n k m) : F.toCNF.length = m := by
  simp [KCNF.toCNF]

/-- Injectivity of `KClause.toClause`: equal underlying literal vectors yield equal clauses. -/
theorem kClause_toClause_inj {n k : Nat} : Function.Injective (@KClause.toClause n k) := by
  intro c₁ c₂ h
  funext i
  have h1 := congrArg (fun l => l[i.val]?) h
  dsimp only [KClause.toClause] at h1
  rw [List.getElem?_map, List.getElem?_map,
    List.getElem?_eq_getElem (by simp), List.getElem_finRange] at h1
  simpa using h1

/-- Characterization of `KClause.toClause.eval`: true iff some literal position evaluates true. -/
theorem kClause_eval_iff {n k : Nat} (c : KClause n k) (α : Assignment n) :
    c.toClause.eval α = true ↔ ∃ i : Fin k, (c i).eval α = true := by
  dsimp only [KClause.toClause, Clause.eval]
  rw [List.any_eq_true]
  constructor
  · rintro ⟨l, hl, hev⟩
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
    exact ⟨i, hev⟩
  · rintro ⟨i, hi⟩
    exact ⟨c i, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, hi⟩

/-- Characterization of `KCNF.toCNF.eval`: true iff every clause index `j` is satisfied. -/
theorem kCNF_eval_iff {n k m : Nat} (F : KCNF n k m) (α : Assignment n) :
    F.toCNF.eval α = true ↔ ∀ j : Fin m, (F j).toClause.eval α = true := by
  dsimp only [KCNF.toCNF, CNF.eval]
  rw [List.all_eq_true]
  constructor
  · intro h j
    exact h _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
  · intro h c hc
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
    exact h j

/-- Exact falsification count for a random `k`-clause under a fixed assignment `α`: `n ^ k`. -/
theorem card_kClause_falsifying (n k : Nat) (α : Assignment n) :
    ((Finset.univ : Finset (KClause n k)).filter (fun c => c.toClause.eval α = false)).card =
      n ^ k := by
  classical
  let bad : Finset (KClause n k) :=
    Finset.univ.filter (fun c => c.toClause.eval α = false)
  let toVars : KClause n k → (Fin k → Fin n) := fun c i => (c i).var
  let fromVars : (Fin k → Fin n) → KClause n k := fun v i => ⟨v i, !(α (v i))⟩
  have hbij : bad.card = (Finset.univ : Finset (Fin k → Fin n)).card := by
    refine Finset.card_bij (fun c _ => toVars c) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro c₁ hc₁ c₂ hc₂ heq
      have hf₁ : ∀ i : Fin k, (c₁ i).eval α = false := by
        intro i
        have hf := (Finset.mem_filter.mp hc₁).2
        by_contra hne
        have htrue : (c₁ i).eval α = true := Bool.eq_true_of_not_eq_false hne
        have : c₁.toClause.eval α = true := (kClause_eval_iff c₁ α).mpr ⟨i, htrue⟩
        rw [this] at hf; cases hf
      have hf₂ : ∀ i : Fin k, (c₂ i).eval α = false := by
        intro i
        have hf := (Finset.mem_filter.mp hc₂).2
        by_contra hne
        have htrue : (c₂ i).eval α = true := Bool.eq_true_of_not_eq_false hne
        have : c₂.toClause.eval α = true := (kClause_eval_iff c₂ α).mpr ⟨i, htrue⟩
        rw [this] at hf; cases hf
      funext i
      have hv : (c₁ i).var = (c₂ i).var := congrFun heq i
      have hs₁ : (c₁ i).sign = !(α (c₁ i).var) := by
        have h := hf₁ i; dsimp only [Lit.eval] at h
        cases hα : α (c₁ i).var <;> cases hs : (c₁ i).sign <;> simp [hα, hs] at h ⊢
      have hs₂ : (c₂ i).sign = !(α (c₂ i).var) := by
        have h := hf₂ i; dsimp only [Lit.eval] at h
        cases hα : α (c₂ i).var <;> cases hs : (c₂ i).sign <;> simp [hα, hs] at h ⊢
      cases hc1 : c₁ i with
      | mk v1 s1 =>
        cases hc2 : c₂ i with
        | mk v2 s2 =>
          have hv' : v1 = v2 := by simpa [hc1, hc2] using hv
          have hs' : s1 = s2 := by
            rw [hc1] at hs₁; rw [hc2] at hs₂; simp only at hs₁ hs₂; rw [hs₁, hs₂, hv']
          subst hv'; subst hs'; rfl
    · intro v _
      refine ⟨fromVars v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · by_contra hne
        have ht : (fromVars v).toClause.eval α = true := Bool.eq_true_of_not_eq_false hne
        obtain ⟨i, hi⟩ := (kClause_eval_iff (fromVars v) α).mp ht
        dsimp only [fromVars, Lit.eval] at hi
        cases hα : α (v i) <;> simp [hα] at hi
      · rfl
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Exact satisfaction count for a random `k`-clause under `α`: `(2 ^ k - 1) * n ^ k`. -/
theorem card_kClause_satisfying (n k : Nat) (α : Assignment n) :
    ((Finset.univ : Finset (KClause n k)).filter (fun c => c.toClause.eval α = true)).card =
      (2 ^ k - 1) * n ^ k := by
  classical
  let S := (Finset.univ : Finset (KClause n k)).filter (fun c => c.toClause.eval α = true)
  let F := (Finset.univ : Finset (KClause n k)).filter (fun c => c.toClause.eval α = false)
  have hdisj : Disjoint S F := by
    rw [Finset.disjoint_left]
    intro c hcS hcF
    have h1 := (Finset.mem_filter.mp hcS).2
    have h2 := (Finset.mem_filter.mp hcF).2
    rw [h1] at h2; cases h2
  have hunion : S ∪ F = Finset.univ := by
    ext c
    simp only [S, F, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases h : c.toClause.eval α
    · exact Or.inr rfl
    · exact Or.inl rfl
  have htot : S.card + F.card = (2 * n) ^ k := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, card_kClause]
  rw [card_kClause_falsifying n k α] at htot
  have hmul : (2 * n) ^ k = 2 ^ k * n ^ k := Nat.mul_pow 2 n k
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  have heq : (2 ^ k - 1) * n ^ k + n ^ k = (2 * n) ^ k := by
    calc (2 ^ k - 1) * n ^ k + n ^ k
        = (2 ^ k - 1) * n ^ k + 1 * n ^ k := by ring
      _ = ((2 ^ k - 1) + 1) * n ^ k := by rw [← Nat.add_mul]
      _ = 2 ^ k * n ^ k := by rw [Nat.sub_add_cancel hpos]
      _ = (2 * n) ^ k := hmul.symm
  rw [← heq] at htot
  exact Nat.add_right_cancel htot

/-- Exact count of `m`-clause `k`-CNFs satisfied by a fixed assignment `α`. -/
theorem card_kCNF_eval_true (n k m : Nat) (α : Assignment n) :
    ((Finset.univ : Finset (KCNF n k m)).filter (fun F => F.toCNF.eval α = true)).card =
      ((2 ^ k - 1) * n ^ k) ^ m := by
  classical
  let SatC : Finset (KClause n k) :=
    Finset.univ.filter (fun c => c.toClause.eval α = true)
  have hfilt : (Finset.univ : Finset (KCNF n k m)).filter (fun F => F.toCNF.eval α = true) =
      Fintype.piFinset (fun _ : Fin m => SatC) := by
    ext F
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, kCNF_eval_iff,
      Fintype.mem_piFinset, SatC]
  rw [hfilt, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    card_kClause_satisfying]

/-- Finset of all satisfiable `m`-clause `k`-CNFs over `n` variables. -/
noncomputable def satKCNFs (n k m : Nat) : Finset (KCNF n k m) := by
  classical
  exact Finset.univ.filter (fun F => ∃ α : Assignment n, F.toCNF.eval α = true)

private theorem nat_add_one_pow_ge (a M : Nat) (hM : 1 ≤ M) :
    a ^ M + M * a ^ (M - 1) ≤ (a + 1) ^ M := by
  induction M with
  | zero => omega
  | succ j ih =>
      cases j with
      | zero => simp
      | succ j' =>
          have hih := ih (by omega)
          have hr1 : a ^ (j' + 1) + (j' + 1) * a ^ j' ≤ (a + 1) ^ (j' + 1) := hih
          have hstep : a ^ (j' + 2) + (j' + 2) * a ^ (j' + 1) ≤
              (a + 1) * (a ^ (j' + 1) + (j' + 1) * a ^ j') := by
            have hnn : 0 ≤ j' * a ^ j' := Nat.zero_le _
            calc a ^ (j' + 2) + (j' + 2) * a ^ (j' + 1)
                = a * a ^ (j' + 1) + (j' + 1) * a ^ (j' + 1) + a ^ (j' + 1) := by ring
              _ ≤ (a + 1) * a ^ (j' + 1) + (a + 1) * ((j' + 1) * a ^ j') := by
                  have h1 : (j' + 1) * a ^ (j' + 1) = a * ((j' + 1) * a ^ j') := by ring
                  have h2 : a ^ (j' + 1) ≤ (j' + 1) * a ^ j' + a ^ (j' + 1) := by omega
                  calc a * a ^ (j' + 1) + (j' + 1) * a ^ (j' + 1) + a ^ (j' + 1)
                      = a * a ^ (j' + 1) + a * ((j' + 1) * a ^ j') + a ^ (j' + 1) := by rw [h1]
                    _ ≤ a * a ^ (j' + 1) + a * ((j' + 1) * a ^ j') +
                          (a ^ (j' + 1) + (j' + 1) * a ^ j') := by omega
                    _ = (a + 1) * a ^ (j' + 1) + (a + 1) * ((j' + 1) * a ^ j') := by ring
              _ = (a + 1) * (a ^ (j' + 1) + (j' + 1) * a ^ j') := by ring
          calc a ^ (j' + 2) + (j' + 2) * a ^ (j' + 1)
              ≤ (a + 1) * (a ^ (j' + 1) + (j' + 1) * a ^ j') := hstep
            _ ≤ (a + 1) * (a + 1) ^ (j' + 1) := Nat.mul_le_mul_left _ hr1
            _ = (a + 1) ^ (j' + 2) := (Nat.pow_succ' ..).symm

/-- **High-Probability Unsatisfiability of Random `k`-CNFs (`[propext, Classical.choice]`):**
for all `1 ≤ n`, `1 ≤ k`, and `2 * n * 2 ^ k ≤ m`, at most `2 ^ (-n)` fraction of all
`m`-clause `k`-CNFs are satisfiable (`2 ^ n * |satKCNFs n k m| ≤ |KCNF n k m|`). -/
theorem random_kcnf_whp_unsat {n k m : Nat} (_hn : 1 ≤ n) (hk : 1 ≤ k)
    (hm : 2 * n * 2 ^ k ≤ m) :
    2 ^ n * (satKCNFs n k m).card ≤ Fintype.card (KCNF n k m) := by
  classical
  have hunion : satKCNFs n k m =
      (Finset.univ : Finset (Assignment n)).biUnion
        (fun α => Finset.univ.filter (fun F : KCNF n k m => F.toCNF.eval α = true)) := by
    ext F
    simp only [satKCNFs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
  have hsat_le : (satKCNFs n k m).card ≤ 2 ^ n * ((2 ^ k - 1) * n ^ k) ^ m := by
    calc (satKCNFs n k m).card
        = ((Finset.univ : Finset (Assignment n)).biUnion
            (fun α => Finset.univ.filter (fun F : KCNF n k m => F.toCNF.eval α = true))).card :=
          congrArg Finset.card hunion
      _ ≤ ∑ α ∈ (Finset.univ : Finset (Assignment n)),
            ((Finset.univ : Finset (KCNF n k m)).filter
              (fun F => F.toCNF.eval α = true)).card := Finset.card_biUnion_le
      _ = ∑ _α ∈ (Finset.univ : Finset (Assignment n)), ((2 ^ k - 1) * n ^ k) ^ m := by
          refine Finset.sum_congr rfl fun α _ => card_kCNF_eval_true n k m α
      _ = (Finset.univ : Finset (Assignment n)).card * ((2 ^ k - 1) * n ^ k) ^ m := by simp
      _ = 2 ^ n * ((2 ^ k - 1) * n ^ k) ^ m := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  let M := 2 ^ k
  have hM2 : 2 ≤ M := by
    dsimp only [M]
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  have hpowM : 2 * (M - 1) ^ M ≤ M ^ M := by
    let a := M - 1
    have hMa : M = a + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ M)).symm
    have hge := nat_add_one_pow_ge a M (by omega)
    rw [← hMa] at hge
    have h1 : a ^ M + a ^ M ≤ a ^ M + M * a ^ (M - 1) := by
      have hsub : M = (M - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
      have hmul : a ^ M = a * a ^ (M - 1) := by
        calc a ^ M = a ^ ((M - 1) + 1) := by conv_lhs => rw [hsub]
          _ = a * a ^ (M - 1) := by rw [Nat.pow_succ']
      have ha_le : a ≤ M := Nat.sub_le M 1
      calc a ^ M + a ^ M = a ^ M + a * a ^ (M - 1) := by rw [hmul]
        _ ≤ a ^ M + M * a ^ (M - 1) := Nat.add_le_add_left (Nat.mul_le_mul_right _ ha_le) _
    change 2 * a ^ M ≤ M ^ M
    omega
  let r := m - 2 * n * M
  have hm_eq : m = 2 * n * M + r := (Nat.add_sub_of_le hm).symm
  have hrem_le : (M - 1) ^ r ≤ M ^ r := Nat.pow_le_pow_left (Nat.sub_le M 1) r
  have hpow_2n : 2 ^ (2 * n) * (M - 1) ^ (2 * n * M) ≤ M ^ (2 * n * M) := by
    calc 2 ^ (2 * n) * (M - 1) ^ (2 * n * M)
        = 2 ^ (2 * n) * ((M - 1) ^ M) ^ (2 * n) := by
          conv_lhs => arg 2; rw [show 2 * n * M = M * (2 * n) by ring, Nat.pow_mul]
      _ = (2 * (M - 1) ^ M) ^ (2 * n) := (Nat.mul_pow 2 ((M - 1) ^ M) (2 * n)).symm
      _ ≤ (M ^ M) ^ (2 * n) := Nat.pow_le_pow_left hpowM (2 * n)
      _ = M ^ (2 * n * M) := by rw [← Nat.pow_mul, Nat.mul_comm M (2 * n)]
  have hpow_m : 2 ^ (2 * n) * (M - 1) ^ m ≤ M ^ m := by
    rw [hm_eq, Nat.pow_add, Nat.pow_add]
    calc 2 ^ (2 * n) * ((M - 1) ^ (2 * n * M) * (M - 1) ^ r)
        = (2 ^ (2 * n) * (M - 1) ^ (2 * n * M)) * (M - 1) ^ r := by ring
      _ ≤ M ^ (2 * n * M) * M ^ r := Nat.mul_le_mul hpow_2n hrem_le
  have h2n_split : 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [Nat.two_mul, Nat.pow_add]
  calc 2 ^ n * (satKCNFs n k m).card
      ≤ 2 ^ n * (2 ^ n * ((2 ^ k - 1) * n ^ k) ^ m) := Nat.mul_le_mul_left _ hsat_le
    _ = (2 ^ (2 * n) * (M - 1) ^ m) * (n ^ k) ^ m := by
        rw [Nat.mul_pow, ← mul_assoc, ← h2n_split]; ring
    _ ≤ M ^ m * (n ^ k) ^ m := Nat.mul_le_mul_right _ hpow_m
    _ = ((2 * n) ^ k) ^ m := by rw [← Nat.mul_pow, ← Nat.mul_pow]
    _ = Fintype.card (KCNF n k m) := (card_kCNF n k m).symm

/-! ## Section 2: Random-vs-Planted Monotone Real Indistinguishability -/

/-- Explicit computable list of all `2 * n` literals over `Fin n`. -/
def allLitsList (n : Nat) : List (Lit n) :=
  (List.finRange n).flatMap fun v => [⟨v, true⟩, ⟨v, false⟩]

/-- Every literal `l : Lit n` appears in `allLitsList n`. -/
theorem mem_allLitsList {n : Nat} (l : Lit n) : l ∈ allLitsList n := by
  dsimp only [allLitsList]
  rw [List.mem_flatMap]
  refine ⟨l.var, List.mem_finRange _, ?_⟩
  rcases l with ⟨v, s⟩
  cases s <;> simp

private theorem list_sum_map_const {α : Type*} (l : List α) (c : Nat) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

/-- Exact length of `allLitsList n`: `2 * n`. -/
theorem allLitsList_length (n : Nat) : (allLitsList n).length = 2 * n := by
  dsimp only [allLitsList]
  rw [List.length_flatMap]
  have hmap : ((List.finRange n).map fun v : Fin n => ([⟨v, true⟩, ⟨v, false⟩] : List (Lit n)).length) =
      (List.finRange n).map fun _ => 2 := by
    refine List.map_congr_left fun _ _ => rfl
  rw [hmap, list_sum_map_const, List.length_finRange]
  ring

/-- Exact computable enumeration of all `(2 * n) ^ k` vectors `Fin k → Lit n`. -/
def allKClausesList (n : Nat) : (k : Nat) → List (KClause n k)
  | 0 => [Fin.elim0]
  | k + 1 => (allLitsList n).flatMap fun l => (allKClausesList n k).map fun c => Fin.cons l c

/-- Every `c : KClause n k` appears in `allKClausesList n k`. -/
theorem mem_allKClausesList {n : Nat} : ∀ {k : Nat} (c : KClause n k), c ∈ allKClausesList n k
  | 0, c => by
      have hc : c = Fin.elim0 := funext fun i => Fin.elim0 i
      subst hc; exact List.mem_singleton.mpr rfl
  | k + 1, c => by
      dsimp only [allKClausesList]
      rw [List.mem_flatMap]
      refine ⟨c 0, mem_allLitsList _, List.mem_map.mpr ⟨Fin.tail c, mem_allKClausesList _, ?_⟩⟩
      exact Fin.cons_self_tail c

/-- Exact length of `allKClausesList n k`: `(2 * n) ^ k`. -/
theorem allKClausesList_length (n : Nat) : ∀ k : Nat, (allKClausesList n k).length = (2 * n) ^ k
  | 0 => rfl
  | k + 1 => by
      dsimp only [allKClausesList]
      rw [List.length_flatMap]
      have hmap : ((allLitsList n).map fun l =>
          ((allKClausesList n k).map fun c : KClause n k =>
            (Fin.cons (α := fun _ => Lit n) l c : KClause n (k + 1))).length) =
          (allLitsList n).map fun _ => (2 * n) ^ k := by
        refine List.map_congr_left fun _ _ => ?_
        rw [List.length_map, allKClausesList_length n k]
      change ((allLitsList n).map fun l =>
          ((allKClausesList n k).map fun c : KClause n k =>
            (Fin.cons (α := fun _ => Lit n) l c : KClause n (k + 1))).length).sum = _
      rw [hmap, list_sum_map_const, allLitsList_length n, Nat.pow_succ']

/-- Universal CNF clause table indexing all `(2 * n) ^ k` `k`-clauses over `Fin n`. -/
def kcnfUniversalTable (n k : Nat) : CNF n :=
  (allKClausesList n k).map KClause.toClause

/-- Length of `kcnfUniversalTable n k` is `(2 * n) ^ k`. -/
theorem kcnfUniversalTable_length (n k : Nat) :
    (kcnfUniversalTable n k).length = (2 * n) ^ k := by
  dsimp only [kcnfUniversalTable]
  rw [List.length_map, allKClausesList_length n k]

/-- Characteristic indicator vector of the clauses occurring in `F : KCNF n k m` inside
`kcnfUniversalTable n k`. -/
def kcnfClauseVec (n k : Nat) {m : Nat} (F : KCNF n k m) :
    Assignment (kcnfUniversalTable n k).length :=
  fun i => decide (∃ j : Fin m, (F j).toClause = (kcnfUniversalTable n k).get i)

/-- Planted-assignment `k`-CNF family for assignment `α`: all `m`-clause `k`-CNFs satisfied by `α`. -/
noncomputable def plantedKCNFs (n k m : Nat) (α : Assignment n) : Finset (KCNF n k m) := by
  classical
  exact Finset.univ.filter (fun F => F.toCNF.eval α = true)

/-- The all-false `k`-CNF formula indicator is pointwise below every `kcnfClauseVec`, so
any monotone real circuit satisfies `C.eval (fun _ => false) ≤ C.eval (kcnfClauseVec n k F')`. -/
theorem mrc_allFalse_le_kcnfClauseVec {n k m : Nat} (C : MonotoneRealCircuit (kcnfUniversalTable n k).length)
    (F' : KCNF n k m) :
    C.eval (fun _ => false) ≤ C.eval (kcnfClauseVec n k F') :=
  C.eval_monotone fun _ h => False.elim (Bool.false_ne_true h)

/-- Input wire variables read by an `MRCWire N`. -/
def mrcWireVars {N : Nat} : MRCWire N → Finset (Fin N)
  | .const _ => ∅
  | .var v => {v}
  | .gate _ => ∅

/-- Cardinality of `mrcWireVars w` is at most `1`. -/
theorem mrcWireVars_card_le {N : Nat} (w : MRCWire N) : (mrcWireVars w).card ≤ 1 := by
  cases w <;> simp [mrcWireVars]

/-- Input wire variables read by an `MRCGate N`. -/
def mrcGateVars {N : Nat} : MRCGate N → Finset (Fin N)
  | .unary _ _ w => mrcWireVars w
  | .binary _ _ wL wR => mrcWireVars wL ∪ mrcWireVars wR

/-- Cardinality of `mrcGateVars g` is at most `2`. -/
theorem mrcGateVars_card_le {N : Nat} (g : MRCGate N) : (mrcGateVars g).card ≤ 2 := by
  cases g with
  | unary _ _ w => exact Nat.le_trans (mrcWireVars_card_le w) (by omega)
  | binary _ _ wL wR =>
      calc (mrcWireVars wL ∪ mrcWireVars wR).card
          ≤ (mrcWireVars wL).card + (mrcWireVars wR).card := Finset.card_union_le _ _
        _ ≤ 1 + 1 := Nat.add_le_add (mrcWireVars_card_le wL) (mrcWireVars_card_le wR)
        _ = 2 := rfl

/-- Input wire variables read anywhere in a `MonotoneRealCircuit N`. -/
def mrcCircuitVars {N : Nat} (C : MonotoneRealCircuit N) : Finset (Fin N) :=
  mrcWireVars C.output ∪ C.gates.foldl (fun s g => s ∪ mrcGateVars g) ∅

/-- Every `MonotoneRealCircuit N` reads at most `2 * C.size + 1` input wires. -/
theorem mrcCircuitVars_card_le {N : Nat} (C : MonotoneRealCircuit N) :
    (mrcCircuitVars C).card ≤ 2 * C.size + 1 := by
  have hfold : ∀ (gs : List (MRCGate N)) (init : Finset (Fin N)),
      (gs.foldl (fun s g => s ∪ mrcGateVars g) init).card ≤ init.card + 2 * gs.length := by
    intro gs
    induction gs with
    | nil => intro init; simp
    | cons g gs ih =>
        intro init
        simp only [List.foldl_cons, List.length_cons]
        have h1 := ih (init ∪ mrcGateVars g)
        have h2 := Finset.card_union_le init (mrcGateVars g)
        have h3 := mrcGateVars_card_le g
        omega
  dsimp only [mrcCircuitVars, MonotoneRealCircuit.size]
  have hf := hfold C.gates ∅
  simp only [Finset.card_empty, Nat.zero_add] at hf
  calc (mrcWireVars C.output ∪ C.gates.foldl (fun s g => s ∪ mrcGateVars g) ∅).card
      ≤ (mrcWireVars C.output).card + (C.gates.foldl (fun s g => s ∪ mrcGateVars g) ∅).card :=
        Finset.card_union_le _ _
    _ ≤ 1 + 2 * C.gates.length := Nat.add_le_add (mrcWireVars_card_le C.output) hf
    _ = 2 * C.gates.length + 1 := Nat.add_comm _ _

/-- Congruence of `MonotoneRealCircuit.eval` on assignments agreeing on `mrcCircuitVars C`. -/
theorem mrc_eval_eq_of_eq_on_vars {N : Nat} (C : MonotoneRealCircuit N) {x y : Assignment N}
    (hxy : ∀ v ∈ mrcCircuitVars C, x v = y v) :
    C.eval x = C.eval y := by
  have hwire : ∀ (w : MRCWire N) {vals₁ vals₂ : List ℚ},
      (∀ v ∈ mrcWireVars w, x v = y v) → vals₁ = vals₂ → w.eval x vals₁ = w.eval y vals₂ := by
    intro w vals₁ vals₂ hw hv
    subst hv
    cases w with
    | const c => rfl
    | var v =>
        dsimp only [MRCWire.eval]
        rw [hw v (by simp [mrcWireVars])]
    | gate idx => rfl
  have hgate : ∀ (g : MRCGate N) {vals : List ℚ},
      (∀ v ∈ mrcGateVars g, x v = y v) → g.eval x vals = g.eval y vals := by
    intro g vals hg
    cases g with
    | unary fn _ w =>
        dsimp only [MRCGate.eval]
        rw [hwire w hg rfl]
    | binary fn _ wL wR =>
        dsimp only [MRCGate.eval]
        rw [hwire wL (fun v hv => hg v (Finset.mem_union_left _ hv)) rfl,
          hwire wR (fun v hv => hg v (Finset.mem_union_right _ hv)) rfl]
  have hgates : ∀ (gs : List (MRCGate N)) (init : Finset (Fin N)) (acc : List ℚ),
      (∀ v ∈ gs.foldl (fun s g => s ∪ mrcGateVars g) init, x v = y v) →
      (∀ v ∈ init, x v = y v) →
      evalMRCGates x gs acc = evalMRCGates y gs acc := by
    intro gs
    have hfold_sub : ∀ (l : List (MRCGate N)) (s : Finset (Fin N)),
        s ⊆ l.foldl (fun acc g => acc ∪ mrcGateVars g) s := by
      intro l
      induction l with
      | nil => intro s; exact Finset.Subset.refl _
      | cons g gs' ih =>
          intro s
          exact Finset.Subset.trans Finset.subset_union_left (ih (s ∪ mrcGateVars g))
    induction gs with
    | nil => intro _ acc _ _; rfl
    | cons g gs ih =>
        intro init acc htot hinit
        dsimp only [evalMRCGates]
        have hg_sub : mrcGateVars g ⊆ (g :: gs).foldl (fun s g => s ∪ mrcGateVars g) init := by
          simp only [List.foldl_cons]
          exact Finset.Subset.trans Finset.subset_union_right (hfold_sub gs (init ∪ mrcGateVars g))
        have hg_eq : g.eval x acc = g.eval y acc := hgate g (fun v hv => htot v (hg_sub hv))
        rw [hg_eq]
        refine ih (init ∪ mrcGateVars g) (acc ++ [g.eval y acc]) htot ?_
        intro v hv
        rcases Finset.mem_union.mp hv with hv1 | hv2
        · exact hinit v hv1
        · exact htot v (hg_sub hv2)
  dsimp only [MonotoneRealCircuit.eval]
  refine hwire C.output (fun v hv => hxy v (Finset.mem_union_left _ hv)) ?_
  exact hgates C.gates ∅ [] (fun v hv => hxy v (Finset.mem_union_right _ hv))
    (fun v hv => False.elim (Finset.notMem_empty v hv))

/-- Count of formulas `F : KCNF n k m` hitting a single clause table index `i` is at most
`m * ((2 * n) ^ k) ^ (m - 1)`. -/
private theorem card_kCNF_hitting_wire_le {n k m : Nat} (_hm : 1 ≤ m)
    (i : Fin (kcnfUniversalTable n k).length) :
    ((Finset.univ : Finset (KCNF n k m)).filter
      (fun F => kcnfClauseVec n k F i = true)).card ≤
      m * ((2 * n) ^ k) ^ (m - 1) := by
  classical
  let cl := allKClausesList n k
  let tbl := kcnfUniversalTable n k
  have hi_lt : i.val < cl.length := by
    have := i.isLt
    simpa [cl, kcnfUniversalTable, List.length_map] using this
  let i' : Fin cl.length := ⟨i.val, hi_lt⟩
  let c₀ : KClause n k := cl.get i'
  have hc₀_eq : c₀.toClause = tbl.get i := by
    have htbl : tbl = cl.map KClause.toClause := rfl
    rw [show tbl.get i = tbl[i.val] from List.get_eq_getElem ..]
    rw [show c₀ = cl[i.val] from List.get_eq_getElem ..]
    simp only [htbl, List.getElem_map]
  let slice (j₀ : Fin m) : Finset (KCNF n k m) :=
    Finset.univ.filter (fun F => F j₀ = c₀)
  have hsub : (Finset.univ : Finset (KCNF n k m)).filter
      (fun F => kcnfClauseVec n k F i = true) ⊆
      (Finset.univ : Finset (Fin m)).biUnion slice := by
    intro F hF
    rw [Finset.mem_filter] at hF
    dsimp only [kcnfClauseVec] at hF
    rw [decide_eq_true_eq] at hF
    obtain ⟨j₀, hj₀⟩ := hF.2
    refine Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact kClause_toClause_inj (hj₀.trans hc₀_eq.symm)
  have hslice_card : ∀ j₀ : Fin m, (slice j₀).card = ((2 * n) ^ k) ^ (m - 1) := by
    intro j₀
    let restDom : Finset (Fin m) := Finset.univ.erase j₀
    have hrest_card : restDom.card = m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
    have hbij : (slice j₀).card =
        (Fintype.piFinset (fun _ : ↥restDom => (Finset.univ : Finset (KClause n k)))).card := by
      refine Finset.card_bij (fun F _ j => F j.1) ?_ ?_ ?_
      · intro _ _; exact Fintype.mem_piFinset.mpr fun _ => Finset.mem_univ _
      · intro F₁ h₁ F₂ h₂ heq
        have hj₁ := (Finset.mem_filter.mp h₁).2
        have hj₂ := (Finset.mem_filter.mp h₂).2
        funext j
        by_cases hj : j = j₀
        · subst hj; exact hj₁.trans hj₂.symm
        · exact congrFun heq ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩
      · intro g _
        let F : KCNF n k m := fun j =>
          if hj : j = j₀ then c₀ else g ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩
        refine ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [F]⟩, ?_⟩
        ext ⟨j, hj⟩
        have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        simp [F, hne]
    rw [hbij]
    simp only [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      hrest_card, card_kClause]
  calc ((Finset.univ : Finset (KCNF n k m)).filter (fun F => kcnfClauseVec n k F i = true)).card
      ≤ ((Finset.univ : Finset (Fin m)).biUnion slice).card := Finset.card_le_card hsub
    _ ≤ ∑ j₀ ∈ (Finset.univ : Finset (Fin m)), (slice j₀).card := Finset.card_biUnion_le
    _ = ∑ _j₀ ∈ (Finset.univ : Finset (Fin m)), ((2 * n) ^ k) ^ (m - 1) :=
        Finset.sum_congr rfl fun j₀ _ => hslice_card j₀
    _ = m * ((2 * n) ^ k) ^ (m - 1) := by simp

/-- **Hrubeš–Pudlák Statistical Indistinguishability / Random-vs-Planted Monotone Real LB
(`[propext, Classical.choice]`):**
if `C : MonotoneRealCircuit (kcnfUniversalTable n k).length` outputs `≤ 0` on all planted
formulas for `α` (assuming `1 ≤ m` so at least one planted formula exists, or even `C.eval 0 ≤ 0`),
then the number of `m`-clause `k`-CNFs `F` on which `C.eval (kcnfClauseVec n k F) ≥ 1` is at most
`m * (2 * C.size + 1) * ((2 * n) ^ k) ^ (m - 1)`. -/
theorem hp_random_vs_planted_monotone_real_lb {n k m : Nat} (hm : 1 ≤ m)
    (α : Assignment n)
    (hplanted_nonempty : (plantedKCNFs n k m α).Nonempty)
    (C : MonotoneRealCircuit (kcnfUniversalTable n k).length)
    (hplanted_neg : ∀ F' ∈ plantedKCNFs n k m α, C.eval (kcnfClauseVec n k F') ≤ 0) :
    ((Finset.univ : Finset (KCNF n k m)).filter
      (fun F => (1 : ℚ) ≤ C.eval (kcnfClauseVec n k F))).card ≤
      m * (2 * C.size + 1) * ((2 * n) ^ k) ^ (m - 1) := by
  classical
  obtain ⟨F', hF'⟩ := hplanted_nonempty
  have hfalse_le_zero : C.eval (fun _ => false) ≤ 0 :=
    le_trans (mrc_allFalse_le_kcnfClauseVec C F') (hplanted_neg F' hF')
  let good : Finset (KCNF n k m) :=
    Finset.univ.filter (fun F => (1 : ℚ) ≤ C.eval (kcnfClauseVec n k F))
  have hsub : good ⊆ (mrcCircuitVars C).biUnion
      (fun i => Finset.univ.filter (fun F : KCNF n k m => kcnfClauseVec n k F i = true)) := by
    intro F hF
    have hge1 : (1 : ℚ) ≤ C.eval (kcnfClauseVec n k F) := (Finset.mem_filter.mp hF).2
    by_contra hnot
    have hzero : ∀ i ∈ mrcCircuitVars C, kcnfClauseVec n k F i = false := by
      intro i hi
      by_contra hne
      have htrue : kcnfClauseVec n k F i = true := Bool.eq_true_of_not_eq_false hne
      exact hnot (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrue⟩⟩)
    have heq : C.eval (kcnfClauseVec n k F) = C.eval (fun _ => false) :=
      mrc_eval_eq_of_eq_on_vars C hzero
    linarith
  calc good.card
      ≤ ((mrcCircuitVars C).biUnion
          (fun i => Finset.univ.filter (fun F : KCNF n k m => kcnfClauseVec n k F i = true))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ i ∈ mrcCircuitVars C,
          ((Finset.univ : Finset (KCNF n k m)).filter
            (fun F => kcnfClauseVec n k F i = true)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ mrcCircuitVars C, m * ((2 * n) ^ k) ^ (m - 1) :=
        Finset.sum_le_sum fun i _ => card_kCNF_hitting_wire_le hm i
    _ = (mrcCircuitVars C).card * (m * ((2 * n) ^ k) ^ (m - 1)) := by simp
    _ ≤ (2 * C.size + 1) * (m * ((2 * n) ^ k) ^ (m - 1)) :=
        Nat.mul_le_mul_right _ (mrcCircuitVars_card_le C)
    _ = m * (2 * C.size + 1) * ((2 * n) ^ k) ^ (m - 1) := by ring

/-- Quasipolynomial size corollary: any `MonotoneRealCircuit` distinguishing ≥ `1 / 2` of random
`k`-CNFs from `plantedKCNFs n k m α` must satisfy `(2 * n) ^ k ≤ 2 * m * (2 * C.size + 1)`. -/
theorem hp_random_vs_planted_quasipoly_size_lb {n k m : Nat} (hm : 1 ≤ m)
    (α : Assignment n)
    (hplanted_nonempty : (plantedKCNFs n k m α).Nonempty)
    (C : MonotoneRealCircuit (kcnfUniversalTable n k).length)
    (hplanted_neg : ∀ F' ∈ plantedKCNFs n k m α, C.eval (kcnfClauseVec n k F') ≤ 0)
    (hdist : Fintype.card (KCNF n k m) ≤
      2 * ((Finset.univ : Finset (KCNF n k m)).filter
        (fun F => (1 : ℚ) ≤ C.eval (kcnfClauseVec n k F))).card) :
    (2 * n) ^ k ≤ 2 * m * (2 * C.size + 1) := by
  have h1 := hp_random_vs_planted_monotone_real_lb hm α hplanted_nonempty C hplanted_neg
  have h2 : ((2 * n) ^ k) ^ m ≤ 2 * (m * (2 * C.size + 1) * ((2 * n) ^ k) ^ (m - 1)) := by
    calc ((2 * n) ^ k) ^ m = Fintype.card (KCNF n k m) := (card_kCNF n k m).symm
      _ ≤ 2 * _ := hdist
      _ ≤ 2 * (m * (2 * C.size + 1) * ((2 * n) ^ k) ^ (m - 1)) := Nat.mul_le_mul_left 2 h1
  have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
  have hpow : ((2 * n) ^ k) ^ m = (2 * n) ^ k * ((2 * n) ^ k) ^ (m - 1) := by
    conv_lhs => rw [hm_eq, Nat.pow_succ']
  rw [hpow] at h2
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hmul : 1 ≤ m * (2 * C.size + 1) := Nat.mul_pos hm (by omega)
      calc (2 * 0) ^ 0 = 1 := rfl
        _ ≤ 2 * (m * (2 * C.size + 1)) := by omega
        _ = 2 * m * (2 * C.size + 1) := by ring
    · rw [Nat.mul_zero, Nat.zero_pow hk_pos]
      exact Nat.zero_le _
  · have hbase_pos : 0 < ((2 * n) ^ k) ^ (m - 1) :=
      Nat.pow_pos (Nat.pow_pos (by omega))
    have h2' : (2 * n) ^ k * ((2 * n) ^ k) ^ (m - 1) ≤
        (2 * m * (2 * C.size + 1)) * ((2 * n) ^ k) ^ (m - 1) := by
      calc (2 * n) ^ k * ((2 * n) ^ k) ^ (m - 1)
          ≤ 2 * (m * (2 * C.size + 1) * ((2 * n) ^ k) ^ (m - 1)) := h2
        _ = (2 * m * (2 * C.size + 1)) * ((2 * n) ^ k) ^ (m - 1) := by ring
    exact Nat.le_of_mul_le_mul_right h2' hbase_pos

/-! ## Section 3: Variable Partition, Expansion, and Exact Typical-Event Bounds -/

/-- Explicit logarithmic scale `L(n₀) := Nat.log2 n₀ + 2`. -/
@[irreducible] def hpParamL (n₀ : Nat) : Nat := Nat.log2 n₀ + 2

/-- Clause width `k(n₀) := 48 * L(n₀) = Θ(log n)`. -/
@[irreducible] def hpParamK (n₀ : Nat) : Nat := 48 * hpParamL n₀

/-- Minimum distinct variables per half in a balanced clause: `k₀(n₀) := 4 * L(n₀)`. -/
@[irreducible] def hpParamK0 (n₀ : Nat) : Nat := 4 * hpParamL n₀

/-- Maximum allowed per-clause variable collisions: `rC0(n₀) := 2 * L(n₀)`. -/
@[irreducible] def hpParamRC0 (n₀ : Nat) : Nat := 2 * hpParamL n₀

/-- Clause count `m(n₀) := 4 * n₀ * 2 ^ k(n₀)`. -/
@[irreducible] def hpParamM (n₀ : Nat) : Nat := 4 * n₀ * 2 ^ hpParamK n₀

/-- Sunflower width parameter `t(n₀) := 2 ^ (Nat.log2 n₀ / 8) = n₀ ^ (1 / 8)`. -/
@[irreducible] def hpParamT (n₀ : Nat) : Nat := 2 ^ (Nat.log2 n₀ / 8)

/-- Sunflower cardinality parameter `p(n₀) := 2 * t(n₀)`. -/
@[irreducible] def hpParamP (n₀ : Nat) : Nat := 2 * hpParamT n₀

/-- Definitional unfolding lemma for `hpParamL`. -/
theorem hpParamL_eq (n₀ : Nat) : hpParamL n₀ = Nat.log2 n₀ + 2 := by unfold hpParamL; rfl

/-- Definitional unfolding lemma for `hpParamK`. -/
theorem hpParamK_eq (n₀ : Nat) : hpParamK n₀ = 48 * hpParamL n₀ := by unfold hpParamK; rfl

/-- Definitional unfolding lemma for `hpParamK0`. -/
theorem hpParamK0_eq (n₀ : Nat) : hpParamK0 n₀ = 4 * hpParamL n₀ := by unfold hpParamK0; rfl

/-- Definitional unfolding lemma for `hpParamRC0`. -/
theorem hpParamRC0_eq (n₀ : Nat) : hpParamRC0 n₀ = 2 * hpParamL n₀ := by unfold hpParamRC0; rfl

/-- Definitional unfolding lemma for `hpParamM`. -/
theorem hpParamM_eq (n₀ : Nat) : hpParamM n₀ = 4 * n₀ * 2 ^ hpParamK n₀ := by unfold hpParamM; rfl

/-- Definitional unfolding lemma for `hpParamT`. -/
theorem hpParamT_eq (n₀ : Nat) : hpParamT n₀ = 2 ^ (Nat.log2 n₀ / 8) := by unfold hpParamT; rfl

/-- Definitional unfolding lemma for `hpParamP`. -/
theorem hpParamP_eq (n₀ : Nat) : hpParamP n₀ = 2 * hpParamT n₀ := by unfold hpParamP; rfl

/-- Distinct `X₀`-variables (`< n₀`) appearing in a clause `c : KClause (n₀ + n₀) k`. -/
noncomputable def kClauseVars0 {n₀ k : Nat} (c : KClause (n₀ + n₀) k) : Finset (Fin n₀) := by
  classical
  exact Finset.univ.filter (fun v : Fin n₀ => ∃ i : Fin k, (c i).var.val = v.val)

/-- Distinct `X₁`-variables (`≥ n₀`) appearing in a clause `c : KClause (n₀ + n₀) k`. -/
noncomputable def kClauseVars1 {n₀ k : Nat} (c : KClause (n₀ + n₀) k) : Finset (Fin n₀) := by
  classical
  exact Finset.univ.filter (fun v : Fin n₀ => ∃ i : Fin k, (c i).var.val = n₀ + v.val)

/-- Membership in `kClauseVars0 c` characterized existentially over positions `i : Fin k`. -/
theorem mem_kClauseVars0_iff {n₀ k : Nat} (c : KClause (n₀ + n₀) k) (v : Fin n₀) :
    v ∈ kClauseVars0 c ↔ ∃ i : Fin k, (c i).var.val = v.val := by
  classical
  simp [kClauseVars0]

/-- Membership in `kClauseVars1 c` characterized existentially over positions `i : Fin k`. -/
theorem mem_kClauseVars1_iff {n₀ k : Nat} (c : KClause (n₀ + n₀) k) (v : Fin n₀) :
    v ∈ kClauseVars1 c ↔ ∃ i : Fin k, (c i).var.val = n₀ + v.val := by
  classical
  simp [kClauseVars1]

/-- Predicate: `c` is a balanced clause (`≥ hpParamK0 n₀` distinct variables in both `X₀` and `X₁`). -/
noncomputable def isBalancedKClause (n₀ k : Nat) (c : KClause (n₀ + n₀) k) : Bool := by
  classical
  exact decide (hpParamK0 n₀ ≤ (kClauseVars0 c).card ∧ hpParamK0 n₀ ≤ (kClauseVars1 c).card)

/-- Predicate: `c` is an `X₀`-heavy bad clause (`< hpParamK0 n₀` distinct variables in `X₁`). -/
noncomputable def isBad0KClause (n₀ k : Nat) (c : KClause (n₀ + n₀) k) : Bool := by
  classical
  exact decide ((kClauseVars1 c).card < hpParamK0 n₀)

/-- Predicate: `c` is an `X₁`-heavy bad clause (`< hpParamK0 n₀` distinct variables in `X₀`). -/
noncomputable def isBad1KClause (n₀ k : Nat) (c : KClause (n₀ + n₀) k) : Bool := by
  classical
  exact decide ((kClauseVars0 c).card < hpParamK0 n₀)

/-- Filtered list of balanced clause indices in `F : KCNF (n₀ + n₀) k m`. -/
noncomputable def hpGoodIndices {n₀ k m : Nat} (F : KCNF (n₀ + n₀) k m) : List (Fin m) :=
  (List.finRange m).filter (fun j => isBalancedKClause n₀ k (F j))

/-- Balanced sub-CNF extracted from `F`. -/
noncomputable def hpGoodCNF {n₀ k m : Nat} (F : KCNF (n₀ + n₀) k m) : CNF (n₀ + n₀) :=
  (hpGoodIndices F).map (fun j => (F j).toClause)

/-- `X₀`-side promise set `Γ₀(F)`: assignments satisfying `c⁰` for all `X₀`-heavy clauses. -/
def hpGamma0 {n₀ k m : Nat} (F : KCNF (n₀ + n₀) k m) (α₀ : Assignment n₀) : Prop :=
  ∀ j : Fin m, isBad0KClause n₀ k (F j) = true → (clausePart0 (F j).toClause).eval α₀ = true

/-- `X₁`-side promise set `Γ₁(F)`: assignments satisfying `c¹` for all `X₁`-heavy clauses. -/
def hpGamma1 {n₀ k m : Nat} (F : KCNF (n₀ + n₀) k m) (α₁ : Assignment n₀) : Prop :=
  ∀ j : Fin m, isBad1KClause n₀ k (F j) = true → (clausePart1 (F j).toClause).eval α₁ = true

/-- Distinct variables of a `Clause N`. -/
noncomputable def clauseVarsSet {N : Nat} (c : Clause N) : Finset (Fin N) :=
  (c.map (fun l => l.var)).toFinset

/-- Exact membership characterization for `clausePart0 c`. -/
theorem mem_clausePart0_iff {n₀ n₁ : Nat} (c : Clause (n₀ + n₁)) (l₀ : Lit n₀) :
    l₀ ∈ clausePart0 c ↔
      ∃ l ∈ c, ∃ h : l.var.val < n₀, l₀ = ⟨⟨l.var.val, h⟩, l.sign⟩ := by
  induction c with
  | nil => simp [clausePart0]
  | cons a as ih =>
      dsimp only [clausePart0]
      split_ifs with ha
      · rw [List.mem_cons, ih]
        constructor
        · rintro (rfl | ⟨l, hl, h, rfl⟩)
          · exact ⟨a, List.mem_cons_self .., ha, rfl⟩
          · exact ⟨l, List.mem_cons_of_mem _ hl, h, rfl⟩
        · rintro ⟨l, hl, h, rfl⟩
          rcases List.mem_cons.mp hl with rfl | htail
          · exact Or.inl rfl
          · exact Or.inr ⟨l, htail, h, rfl⟩
      · rw [ih]
        constructor
        · rintro ⟨l, hl, h, rfl⟩
          exact ⟨l, List.mem_cons_of_mem _ hl, h, rfl⟩
        · rintro ⟨l, hl, h, rfl⟩
          rcases List.mem_cons.mp hl with rfl | htail
          · exact absurd h ha
          · exact ⟨l, htail, h, rfl⟩

/-- Exact membership characterization for `clausePart1 c`. -/
theorem mem_clausePart1_iff {n₀ n₁ : Nat} (c : Clause (n₀ + n₁)) (l₁ : Lit n₁) :
    l₁ ∈ clausePart1 c ↔
      ∃ l ∈ c, ∃ h : ¬ l.var.val < n₀,
        l₁ = ⟨⟨l.var.val - n₀, by have := l.var.isLt; omega⟩, l.sign⟩ := by
  induction c with
  | nil => simp [clausePart1]
  | cons a as ih =>
      dsimp only [clausePart1]
      split_ifs with ha
      · rw [ih]
        constructor
        · rintro ⟨l, hl, h, rfl⟩
          exact ⟨l, List.mem_cons_of_mem _ hl, h, rfl⟩
        · rintro ⟨l, hl, h, rfl⟩
          rcases List.mem_cons.mp hl with rfl | htail
          · exact absurd ha h
          · exact ⟨l, htail, h, rfl⟩
      · rw [List.mem_cons, ih]
        constructor
        · rintro (rfl | ⟨l, hl, h, rfl⟩)
          · exact ⟨a, List.mem_cons_self .., ha, rfl⟩
          · exact ⟨l, List.mem_cons_of_mem _ hl, h, rfl⟩
        · rintro ⟨l, hl, h, rfl⟩
          rcases List.mem_cons.mp hl with rfl | htail
          · exact Or.inl rfl
          · exact Or.inr ⟨l, htail, h, rfl⟩

/-- Exact equality `clauseVarsSet (clausePart0 c.toClause) = kClauseVars0 c`. -/
theorem clauseVarsSet_clausePart0 {n₀ k : Nat} (c : KClause (n₀ + n₀) k) :
    clauseVarsSet (clausePart0 c.toClause) = kClauseVars0 c := by
  classical
  ext v
  simp only [clauseVarsSet, List.mem_toFinset, List.mem_map, mem_clausePart0_iff,
    mem_kClauseVars0_iff]
  constructor
  · rintro ⟨l₀, ⟨l, hl, hlt, rfl⟩, rfl⟩
    dsimp only [KClause.toClause] at hl
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
    exact ⟨i, rfl⟩
  · rintro ⟨i, hi⟩
    have hlt : (c i).var.val < n₀ := by rw [hi]; exact v.isLt
    have hl : c i ∈ c.toClause := List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    refine ⟨⟨⟨(c i).var.val, hlt⟩, (c i).sign⟩, ⟨c i, hl, hlt, rfl⟩, Fin.ext hi⟩

/-- Exact equality `clauseVarsSet (clausePart1 c.toClause) = kClauseVars1 c`. -/
theorem clauseVarsSet_clausePart1 {n₀ k : Nat} (c : KClause (n₀ + n₀) k) :
    clauseVarsSet (clausePart1 c.toClause) = kClauseVars1 c := by
  classical
  ext v
  simp only [clauseVarsSet, List.mem_toFinset, List.mem_map, mem_clausePart1_iff,
    mem_kClauseVars1_iff]
  constructor
  · rintro ⟨l₁, ⟨l, hl, hge, rfl⟩, rfl⟩
    dsimp only [KClause.toClause] at hl
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
    exact ⟨i, by dsimp; omega⟩
  · rintro ⟨i, hi⟩
    have hge : ¬ (c i).var.val < n₀ := by omega
    have hl : c i ∈ c.toClause := List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    refine ⟨⟨⟨(c i).var.val - n₀, by have := (c i).var.isLt; omega⟩, (c i).sign⟩,
      ⟨c i, hl, hge, rfl⟩, Fin.ext (by dsimp; omega)⟩

/-- Exact count of assignments `α : Assignment n` matching a fixed bit pattern on `S`:
`2 ^ (n - S.card)`. -/
theorem card_assignment_eq_on {n : Nat} (S : Finset (Fin n)) (f : Fin n → Bool) :
    ((Finset.univ : Finset (Assignment n)).filter (fun α => ∀ v ∈ S, α v = f v)).card =
      2 ^ (n - S.card) := by
  classical
  let dom : Finset (Fin n) := Finset.univ \ S
  have hdom_card : dom.card = n - S.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hbij : ((Finset.univ : Finset (Assignment n)).filter (fun α => ∀ v ∈ S, α v = f v)).card =
      (Fintype.piFinset (fun _ : ↥dom => (Finset.univ : Finset Bool))).card := by
    refine Finset.card_bij (fun α _ v => α v.1) ?_ ?_ ?_
    · intro _ _; exact Fintype.mem_piFinset.mpr fun _ => Finset.mem_univ _
    · intro α₁ h₁ α₂ h₂ heq
      have hα₁ := (Finset.mem_filter.mp h₁).2
      have hα₂ := (Finset.mem_filter.mp h₂).2
      funext v
      by_cases hv : v ∈ S
      · exact (hα₁ v hv).trans (hα₂ v hv).symm
      · exact congrFun heq ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩
    · intro g _
      refine ⟨fun v => if hv : v ∈ S then f v else g ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => by simp [hv]⟩, ?_⟩
      ext ⟨v, hv⟩
      have hnot : v ∉ S := (Finset.mem_sdiff.mp hv).2
      simp [hnot]
  rw [hbij]
  simp only [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
    hdom_card, Fintype.card_bool]

/-- Upper bound on the number of assignments falsifying any clause `c : Clause n`:
at most `2 ^ (n - (clauseVarsSet c).card)`, cleanly handling repeated or tautological literals. -/
theorem card_clause_falsifying_le {n : Nat} (c : Clause n) :
    ((Finset.univ : Finset (Assignment n)).filter (fun α => c.eval α = false)).card ≤
      2 ^ (n - (clauseVarsSet c).card) := by
  classical
  by_cases htaut : ∃ l₁ ∈ c, ∃ l₂ ∈ c, l₁.var = l₂.var ∧ l₁.sign ≠ l₂.sign
  · obtain ⟨l₁, hl₁, l₂, hl₂, hvar, hne⟩ := htaut
    have hemp : (Finset.univ : Finset (Assignment n)).filter (fun α => c.eval α = false) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro α hα
      have hf := (Finset.mem_filter.mp hα).2
      have h1 : l₁.eval α = false := by
        by_contra hc
        have ht : l₁.eval α = true := Bool.eq_true_of_not_eq_false hc
        have : c.eval α = true := by dsimp only [Clause.eval]; rw [List.any_eq_true]; exact ⟨l₁, hl₁, ht⟩
        rw [this] at hf; cases hf
      have h2 : l₂.eval α = false := by
        by_contra hc
        have ht : l₂.eval α = true := Bool.eq_true_of_not_eq_false hc
        have : c.eval α = true := by dsimp only [Clause.eval]; rw [List.any_eq_true]; exact ⟨l₂, hl₂, ht⟩
        rw [this] at hf; cases hf
      dsimp only [Lit.eval] at h1 h2
      rw [hvar] at h1
      cases hαv : α l₂.var <;> cases hs1 : l₁.sign <;> cases hs2 : l₂.sign <;> simp_all
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _
  · have hex : ∀ v ∈ clauseVarsSet c, ∃ l ∈ c, l.var = v := by
      intro v hv
      simp only [clauseVarsSet, List.mem_toFinset, List.mem_map] at hv
      exact hv
    let forced : Fin n → Bool := fun v =>
      if hv : v ∈ clauseVarsSet c then !(hex v hv).choose.sign else false
    have hsub : (Finset.univ : Finset (Assignment n)).filter (fun α => c.eval α = false) ⊆
        (Finset.univ : Finset (Assignment n)).filter (fun α => ∀ v ∈ clauseVarsSet c, α v = forced v) := by
      intro α hα
      have hf := (Finset.mem_filter.mp hα).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩
      dsimp only [forced]
      split_ifs
      let l := (hex v hv).choose
      have hl : l ∈ c := (hex v hv).choose_spec.1
      have hlv : l.var = v := (hex v hv).choose_spec.2
      have hl_false : l.eval α = false := by
        by_contra hc
        have ht : l.eval α = true := Bool.eq_true_of_not_eq_false hc
        have : c.eval α = true := by dsimp only [Clause.eval]; rw [List.any_eq_true]; exact ⟨l, hl, ht⟩
        rw [this] at hf; cases hf
      dsimp only [Lit.eval] at hl_false
      rw [hlv] at hl_false
      cases hαv : α v <;> cases hls : l.sign <;> simp [hαv, hls] at hl_false ⊢
    calc ((Finset.univ : Finset (Assignment n)).filter (fun α => c.eval α = false)).card
        ≤ ((Finset.univ : Finset (Assignment n)).filter
            (fun α => ∀ v ∈ clauseVarsSet c, α v = forced v)).card := Finset.card_le_card hsub
      _ = 2 ^ (n - (clauseVarsSet c).card) := card_assignment_eq_on (clauseVarsSet c) forced

/-- Universal falsification bound for a family of clauses indexed by `J`: any subset `J` whose
clauses jointly contain at least `W` distinct variables is falsified by at most `2 ^ (n - W)`
assignments. -/
theorem card_clauses_all_falsifying_le {n : Nat} {ι : Type*} [DecidableEq ι]
    (J : Finset ι) (cls : ι → Clause n) (W : Nat)
    (hW : W ≤ (J.biUnion (fun j => clauseVarsSet (cls j))).card) :
    ((Finset.univ : Finset (Assignment n)).filter
      (fun α => ∀ j ∈ J, (cls j).eval α = false)).card ≤ 2 ^ (n - W) := by
  classical
  let flat : Clause n := J.toList.flatMap cls
  have hvars : J.biUnion (fun j => clauseVarsSet (cls j)) ⊆ clauseVarsSet flat := by
    intro v hv
    rw [Finset.mem_biUnion] at hv
    obtain ⟨j, hj, hvj⟩ := hv
    simp only [clauseVarsSet, List.mem_toFinset, List.mem_map] at hvj ⊢
    obtain ⟨l, hl, rfl⟩ := hvj
    refine ⟨l, ?_, rfl⟩
    dsimp only [flat]
    rw [List.mem_flatMap]
    exact ⟨j, Finset.mem_toList.mpr hj, hl⟩
  have hcardW : W ≤ (clauseVarsSet flat).card :=
    Nat.le_trans hW (Finset.card_le_card hvars)
  have hsub : (Finset.univ : Finset (Assignment n)).filter
      (fun α => ∀ j ∈ J, (cls j).eval α = false) ⊆
      (Finset.univ : Finset (Assignment n)).filter (fun α => flat.eval α = false) := by
    intro α hα
    have hforall := (Finset.mem_filter.mp hα).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hne
    have ht : flat.eval α = true := Bool.eq_true_of_not_eq_false hne
    dsimp only [Clause.eval] at ht
    rw [List.any_eq_true] at ht
    obtain ⟨l, hl, hlev⟩ := ht
    dsimp only [flat] at hl
    rw [List.mem_flatMap] at hl
    obtain ⟨j, hj, hlj⟩ := hl
    have hj_mem : j ∈ J := Finset.mem_toList.mp hj
    have hsat : (cls j).eval α = true := by
      dsimp only [Clause.eval]; rw [List.any_eq_true]; exact ⟨l, hlj, hlev⟩
    have hf := hforall j hj_mem
    rw [hsat] at hf; cases hf
  calc ((Finset.univ : Finset (Assignment n)).filter
        (fun α => ∀ j ∈ J, (cls j).eval α = false)).card
      ≤ ((Finset.univ : Finset (Assignment n)).filter (fun α => flat.eval α = false)).card :=
        Finset.card_le_card hsub
    _ ≤ 2 ^ (n - (clauseVarsSet flat).card) := card_clause_falsifying_le flat
    _ ≤ 2 ^ (n - W) := Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_left hcardW n)

private theorem card_clauses_all_falsifying_pred_le {n : Nat} {ι : Type*} [DecidableEq ι]
    (J : Finset ι) (cls : ι → Clause n) (W : Nat)
    (hW : W ≤ (J.biUnion (fun j => clauseVarsSet (cls j))).card)
    (S : Finset (Assignment n)) (hS : ∀ α ∈ S, ∀ j ∈ J, (cls j).eval α = false) :
    S.card ≤ 2 ^ (n - W) := by
  refine le_trans (Finset.card_le_card fun α hα =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS α hα⟩)
    (card_clauses_all_falsifying_le J cls W hW)

/-! ### Typical Event A: Bounded Per-Clause Variable Collisions -/

/-- A clause `c : KClause (n₀ + n₀) k` has at most `r` variable collisions (`k - r ≤ |vars0| + |vars1|`). -/
def hpNoManyCollisions {n₀ k : Nat} (r : Nat) (c : KClause (n₀ + n₀) k) : Prop :=
  k - r ≤ (kClauseVars0 c).card + (kClauseVars1 c).card

/-- Formula-level typical event A (`hpEventA`): every clause has at most `hpParamRC0 n₀` collisions. -/
def hpEventA {n₀ : Nat} (F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)) : Prop :=
  ∀ j : Fin (hpParamM n₀), hpNoManyCollisions (hpParamRC0 n₀) (F j)

/-- Exact equality `(Finset.univ.image (fun i => (c i).var)).card = |kClauseVars0 c| + |kClauseVars1 c|`. -/
theorem card_allVars_eq_vars0_add_vars1 {n₀ k : Nat} (c : KClause (n₀ + n₀) k) :
    ((Finset.univ : Finset (Fin k)).image (fun i => (c i).var)).card =
      (kClauseVars0 c).card + (kClauseVars1 c).card := by
  classical
  let allV : Finset (Fin (n₀ + n₀)) := Finset.univ.image (fun i => (c i).var)
  let V0 : Finset (Fin (n₀ + n₀)) := allV.filter (fun v => v.val < n₀)
  let V1 : Finset (Fin (n₀ + n₀)) := allV.filter (fun v => n₀ ≤ v.val)
  have hdisj : Disjoint V0 V1 := by
    rw [Finset.disjoint_left]
    intro v hv0 hv1
    have h0 := (Finset.mem_filter.mp hv0).2
    have h1 := (Finset.mem_filter.mp hv1).2
    omega
  have hunion : V0 ∪ V1 = allV := by
    ext v
    simp only [V0, V1, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hv
      by_cases hlt : v.val < n₀
      · exact Or.inl ⟨hv, hlt⟩
      · exact Or.inr ⟨hv, Nat.le_of_not_lt hlt⟩
  have h0_eq : V0.card = (kClauseVars0 c).card := by
    refine Finset.card_bij (fun v hv => ⟨v.val, (Finset.mem_filter.mp hv).2⟩) ?_ ?_ ?_
    · intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hv).1
      exact (mem_kClauseVars0_iff c _).mpr ⟨i, rfl⟩
    · intro v₁ _ v₂ _ heq
      exact Fin.ext (by simpa using @congrArg (Fin n₀) Nat _ _ Fin.val heq)
    · intro v hv
      obtain ⟨i, hi⟩ := (mem_kClauseVars0_iff c v).mp hv
      have hmem : (c i).var ∈ V0 := Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), by rw [hi]; exact v.isLt⟩
      exact ⟨(c i).var, hmem, Fin.ext hi⟩
  have h1_eq : V1.card = (kClauseVars1 c).card := by
    refine Finset.card_bij
      (fun v hv => ⟨v.val - n₀, by have := (Finset.mem_filter.mp hv).2; have := v.isLt; omega⟩)
      ?_ ?_ ?_
    · intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hv).1
      exact (mem_kClauseVars1_iff c _).mpr ⟨i, by dsimp; have := (Finset.mem_filter.mp hv).2; omega⟩
    · intro v₁ hv₁ v₂ hv₂ heq
      have h₁ := (Finset.mem_filter.mp hv₁).2
      have h₂ := (Finset.mem_filter.mp hv₂).2
      have hv := congrArg Fin.val heq
      dsimp at hv
      exact Fin.ext (by omega)
    · intro v hv
      obtain ⟨i, hi⟩ := (mem_kClauseVars1_iff c v).mp hv
      have hmem : (c i).var ∈ V1 := Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), by omega⟩
      exact ⟨(c i).var, hmem, Fin.ext (by dsimp; omega)⟩
  calc allV.card = (V0 ∪ V1).card := congrArg Finset.card hunion.symm
    _ = V0.card + V1.card := Finset.card_union_of_disjoint hdisj
    _ = (kClauseVars0 c).card + (kClauseVars1 c).card := by rw [h0_eq, h1_eq]

private theorem exists_subset_card_eq_of_le {α : Type*} [DecidableEq α] :
    ∀ {r : Nat} (S : Finset α), r ≤ S.card → ∃ T ⊆ S, T.card = r
  | 0, _, _ => ⟨∅, Finset.empty_subset _, rfl⟩
  | r' + 1, S, hr => by
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      let S' := S.erase a
      have hcard' : S'.card = S.card - 1 := Finset.card_erase_of_mem ha
      obtain ⟨T, hTs, hT⟩ := exists_subset_card_eq_of_le (r := r') S' (by omega)
      have haT : a ∉ T := fun h => (Finset.mem_erase.mp (hTs h)).1 rfl
      refine ⟨insert a T, Finset.insert_subset ha (Finset.Subset.trans hTs (Finset.erase_subset a S)), ?_⟩
      rw [Finset.card_insert_of_notMem haT, hT]

/-- Binomial bound `Nat.choose n r ≤ 2 ^ n` proved by Pascal induction. -/
theorem nat_choose_le_two_pow : ∀ (n r : Nat), Nat.choose n r ≤ 2 ^ n
  | 0, 0 => by simp
  | 0, _ + 1 => by simp
  | n + 1, 0 => by simpa using Nat.one_le_pow (n + 1) 2 (by omega)
  | n + 1, r + 1 => by
      rw [Nat.choose_succ_succ, Nat.pow_succ]
      have h1 := nat_choose_le_two_pow n r
      have h2 := nat_choose_le_two_pow n (r + 1)
      change n.choose r + n.choose (r + 1) ≤ 2 ^ n * 2
      omega

/-- Finset of all `k`-clauses over `n₀ + n₀` variables failing `hpNoManyCollisions r`. -/
noncomputable def hpCollidingClauses (n₀ k r : Nat) : Finset (KClause (n₀ + n₀) k) := by
  classical
  exact Finset.univ.filter (fun c => ¬ hpNoManyCollisions r c)

/-- Exact upper bound on the number of `k`-clauses having `< k - r` distinct variables:
`count ≤ 2 ^ k * (2 * k) ^ r * (4 * n₀) ^ (k - r)`. -/
theorem card_colliding_kClauses_le {n₀ k r : Nat} (hn : 1 ≤ n₀) (hr : r ≤ k) :
    (hpCollidingClauses n₀ k r).card ≤ 2 ^ k * (2 * k) ^ r * (4 * n₀) ^ (k - r) := by
  classical
  have hn' : 0 < n₀ + n₀ := by omega
  let badC : Finset (KClause (n₀ + n₀) k) := hpCollidingClauses n₀ k r
  by_cases hk0 : k = 0
  · subst hk0
    have hr0 : r = 0 := by omega
    subst hr0
    have hsub0 : badC = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro c hc
      dsimp only [badC, hpCollidingClauses] at hc
      have := (Finset.mem_filter.mp hc).2
      dsimp only [hpNoManyCollisions] at this
      omega
    change badC.card ≤ _
    rw [hsub0, Finset.card_empty]
    exact Nat.zero_le _
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
  let badForT (T : Finset (Fin k)) : Finset (KClause (n₀ + n₀) k) :=
    Finset.univ.filter (fun c => ∀ j ∈ T, ∃ i : Fin k, i < j ∧ (c i).var = (c j).var)
  have hsub_union : badC ⊆ ((Finset.univ : Finset (Fin k)).powersetCard r).biUnion badForT := by
    intro c hc
    dsimp only [badC, hpCollidingClauses] at hc
    have hlt : (kClauseVars0 c).card + (kClauseVars1 c).card < k - r :=
      Nat.lt_of_not_ge (Finset.mem_filter.mp hc).2
    let allV : Finset (Fin (n₀ + n₀)) := Finset.univ.image (fun i => (c i).var)
    have hall_lt : allV.card < k - r := by
      rw [card_allVars_eq_vars0_add_vars1]; exact hlt
    let rep : Finset (Fin k) :=
      Finset.univ.filter (fun j => ∃ i : Fin k, i < j ∧ (c i).var = (c j).var)
    have hnonrep_le_all : ((Finset.univ : Finset (Fin k)) \ rep).card ≤ allV.card := by
      refine Finset.card_le_card_of_injOn (fun i => (c i).var)
        (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i)) ?_
      intro i₁ hi₁ i₂ hi₂ heq
      have h1_not : i₁ ∉ rep := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hi₁)).2
      have h2_not : i₂ ∉ rep := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hi₂)).2
      by_contra hne
      rcases lt_or_gt_of_ne hne with h12 | h21
      · exact h2_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i₁, h12, heq⟩)
      · exact h1_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i₂, h21, heq.symm⟩)
    have hnonrep_card : ((Finset.univ : Finset (Fin k)) \ rep).card = k - rep.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hk_le_all : k - rep.card ≤ allV.card := hnonrep_card ▸ hnonrep_le_all
    have hrep_le : rep.card ≤ k := by simpa using Finset.card_le_univ rep
    have hsub_add : k - rep.card + rep.card = k := Nat.sub_add_cancel hrep_le
    have hkr_add : k - r + r = k := Nat.sub_add_cancel hr
    have hrep_ge : r ≤ rep.card := by omega
    obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq_of_le rep hrep_ge
    refine Finset.mem_biUnion.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => (Finset.mem_filter.mp (hTsub hj)).2⟩⟩
  have hforT_card : ∀ T ∈ (Finset.univ : Finset (Fin k)).powersetCard r,
      (badForT T).card ≤ (2 * k) ^ r * (4 * n₀) ^ (k - r) := by
    intro T hT
    have hTcard : T.card = r := (Finset.mem_powersetCard.mp hT).2
    let witDom : Finset (Fin k) := T
    let restDom : Finset (Fin k) := Finset.univ \ T
    have hrest_card : restDom.card = k - r := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hTcard]
    let witChoice (c : KClause (n₀ + n₀) k) (hc : c ∈ badForT T) (j : Fin k) (hj : j ∈ T) :
        Fin k × Bool :=
      let ex := (Finset.mem_filter.mp hc).2 j hj
      (ex.choose, (c j).sign)
    let target :=
      (Fintype.piFinset (fun _ : ↥witDom => (Finset.univ : Finset (Fin k × Bool)))) ×ˢ
        (Fintype.piFinset (fun _ : ↥restDom => (Finset.univ : Finset (Lit (n₀ + n₀)))))
    let enc (c : KClause (n₀ + n₀) k) :
        (↥witDom → Fin k × Bool) × (↥restDom → Lit (n₀ + n₀)) :=
      if hc : c ∈ badForT T then
        (fun j => witChoice c hc j.1 j.2, fun j => c j.1)
      else
        (fun _ => (⟨0, hk_pos⟩, true), fun _ => ⟨⟨0, hn'⟩, true⟩)
    have hinj : Set.InjOn enc (badForT T) := by
      intro c₁ hc₁ c₂ hc₂ heq
      have hc₁' : c₁ ∈ badForT T := hc₁
      have hc₂' : c₂ ∈ badForT T := hc₂
      dsimp only [enc] at heq
      split_ifs at heq
      have hwit := congrArg Prod.fst heq
      have hrest := congrArg Prod.snd heq
      have hstrong : ∀ jv : Nat, ∀ hj : jv < k, c₁ ⟨jv, hj⟩ = c₂ ⟨jv, hj⟩ := by
        intro jv
        induction jv using Nat.strong_induction_on with
        | h jv ih =>
            intro hj
            let j : Fin k := ⟨jv, hj⟩
            by_cases hjT : j ∈ T
            · have hpair := congrFun hwit ⟨j, hjT⟩
              dsimp only [witChoice] at hpair
              have hi1_lt : ((Finset.mem_filter.mp hc₁').2 j hjT).choose < j :=
                ((Finset.mem_filter.mp hc₁').2 j hjT).choose_spec.1
              have hi1_eq : (c₁ ((Finset.mem_filter.mp hc₁').2 j hjT).choose).var = (c₁ j).var :=
                ((Finset.mem_filter.mp hc₁').2 j hjT).choose_spec.2
              have hi2_eq : (c₂ ((Finset.mem_filter.mp hc₂').2 j hjT).choose).var = (c₂ j).var :=
                ((Finset.mem_filter.mp hc₂').2 j hjT).choose_spec.2
              have hich : ((Finset.mem_filter.mp hc₁').2 j hjT).choose =
                  ((Finset.mem_filter.mp hc₂').2 j hjT).choose := congrArg Prod.fst hpair
              have hsign : (c₁ j).sign = (c₂ j).sign := congrArg Prod.snd hpair
              let i₁ := ((Finset.mem_filter.mp hc₁').2 j hjT).choose
              have hci := ih i₁.val hi1_lt i₁.isLt
              have hvar : (c₁ j).var = (c₂ j).var := by
                rw [← hi1_eq, ← hi2_eq, ← hich]
                exact congrArg Lit.var hci
              cases hc1 : c₁ j with
              | mk v1 s1 =>
                cases hc2 : c₂ j with
                | mk v2 s2 =>
                  have hv' : v1 = v2 := by simpa [hc1, hc2] using hvar
                  have hs' : s1 = s2 := by simpa [hc1, hc2] using hsign
                  subst hv'; subst hs'; rfl
            · exact congrFun hrest ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjT⟩⟩
      funext j
      exact hstrong j.val j.isLt
    have himg : (badForT T).image enc ⊆ target := by
      intro p hp
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hp
      refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun _ => Finset.mem_univ _,
        Fintype.mem_piFinset.mpr fun _ => Finset.mem_univ _⟩
    calc (badForT T).card = ((badForT T).image enc).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ target.card := Finset.card_le_card himg
      _ = (Fintype.piFinset (fun _ : ↥witDom => (Finset.univ : Finset (Fin k × Bool)))).card *
            (Fintype.piFinset (fun _ : ↥restDom => (Finset.univ : Finset (Lit (n₀ + n₀))))).card :=
          Finset.card_product _ _
      _ = (k * 2) ^ r * (2 * (n₀ + n₀)) ^ (k - r) := by
          simp only [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
            Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, card_lit]
          rw [show witDom.card = r from hTcard, show restDom.card = k - r from hrest_card]
      _ = (2 * k) ^ r * (4 * n₀) ^ (k - r) := by
          have hk2 : k * 2 = 2 * k := by ring
          have hn4 : 2 * (n₀ + n₀) = 4 * n₀ := by ring
          rw [hk2, hn4]
  calc badC.card
      ≤ (((Finset.univ : Finset (Fin k)).powersetCard r).biUnion badForT).card :=
        Finset.card_le_card hsub_union
    _ ≤ ∑ T ∈ (Finset.univ : Finset (Fin k)).powersetCard r, (badForT T).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _T ∈ (Finset.univ : Finset (Fin k)).powersetCard r,
          (2 * k) ^ r * (4 * n₀) ^ (k - r) := Finset.sum_le_sum hforT_card
    _ = ((Finset.univ : Finset (Fin k)).powersetCard r).card *
          ((2 * k) ^ r * (4 * n₀) ^ (k - r)) := by simp
    _ = k.choose r * ((2 * k) ^ r * (4 * n₀) ^ (k - r)) := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    _ ≤ 2 ^ k * ((2 * k) ^ r * (4 * n₀) ^ (k - r)) :=
          Nat.mul_le_mul_right _ (nat_choose_le_two_pow k r)
    _ = 2 ^ k * (2 * k) ^ r * (4 * n₀) ^ (k - r) := by ring

private theorem mem_univ_filter_classical_iff {α : Type*} [Fintype α]
    (p : α → Prop) (x : α) :
    x ∈ @Finset.filter _ p (Classical.decPred p) Finset.univ ↔ p x := by
  rw [@Finset.mem_filter _ p (Classical.decPred p)]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ x, h⟩⟩

/-- Formula-level typical event `hpBadA n₀`: formulas having some clause with `> rC0` collisions. -/
noncomputable def hpBadA (n₀ : Nat) :
    Finset (KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)) :=
  @Finset.filter _ (fun F => ¬ hpEventA F) (Classical.decPred _) Finset.univ

private theorem mem_hpBadA_iff {n₀ : Nat} {F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)} :
    F ∈ hpBadA n₀ ↔ ¬ hpEventA F :=
  mem_univ_filter_classical_iff _ F

private theorem mem_sdiff_kcnf {n k m : Nat} {s t : Finset (KCNF n k m)} {F : KCNF n k m} :
    F ∈ s \ t ↔ F ∈ s ∧ F ∉ t :=
  Finset.mem_sdiff

private theorem pow_log2_le_self (n₀ : Nat) (hn : 1 ≤ n₀) : 2 ^ Nat.log2 n₀ ≤ n₀ := by
  by_contra hlt
  have h1 : n₀ < 2 ^ Nat.log2 n₀ := Nat.lt_of_not_ge hlt
  have h2 := (Nat.log2_lt (by omega : n₀ ≠ 0)).mpr h1
  exact Nat.lt_irrefl _ h2

private theorem lt_pow_log2_succ (n₀ : Nat) (hn : 1 ≤ n₀) : n₀ < 2 ^ (Nat.log2 n₀ + 1) :=
  (Nat.log2_lt (by omega : n₀ ≠ 0)).mp (Nat.lt_succ_self _)

private theorem mul_96_le_pow_half : ∀ L : Nat, 30 ≤ L → 96 * L ≤ 2 ^ (L / 2) := by
  intro L hL
  have hdiv : ∀ a : Nat, 15 ≤ a → 192 * a + 96 ≤ 2 ^ a := by
    intro a ha
    induction a, ha using Nat.le_induction with
    | base => decide
    | succ a ha ih =>
        have h15 : 2 ^ 15 ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
        have hpos : 192 ≤ 2 ^ a := by
          have : 192 ≤ 2 ^ 15 := by decide
          exact Nat.le_trans this h15
        rw [Nat.pow_succ]
        omega
  have ha : 15 ≤ L / 2 := by omega
  have hmod : L = 2 * (L / 2) + L % 2 := (Nat.div_add_mod L 2).symm
  have hrem : L % 2 < 2 := Nat.mod_lt L (by omega)
  calc 96 * L = 96 * (2 * (L / 2) + L % 2) := by rw [← hmod]
    _ ≤ 192 * (L / 2) + 96 := by omega
    _ ≤ 2 ^ (L / 2) := hdiv (L / 2) ha

private theorem hpParam_400_le_pow : ∀ q : Nat, 14 ≤ q → 400 * q + 460 ≤ 2 ^ q := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ q hq ih =>
      have h14 : 2 ^ 14 ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) hq
      have h400 : 400 ≤ 2 ^ q := Nat.le_trans (by decide : 400 ≤ 2 ^ 14) h14
      rw [Nat.pow_succ]
      omega

private theorem hpParam_six_L_le_pow : ∀ L : Nat, 2 ≤ L → 6 * L ≤ 2 ^ (4 * L) := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => decide
  | succ L hL ih =>
      have h2 : 2 ^ 8 ≤ 2 ^ (4 * L) := Nat.pow_le_pow_right (by omega) (by omega)
      have hmul : 2 ^ (4 * (L + 1)) = 16 * 2 ^ (4 * L) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]; ring
      rw [hmul]
      omega

private theorem hpParam_basic_bounds {n₀ : Nat} (hln : 112 ≤ Nat.log2 n₀) :
    let L := hpParamL n₀
    let t := hpParamT n₀
    1 ≤ n₀ ∧
    114 ≤ L ∧
    2 ^ L ≤ 4 * n₀ ∧
    4 * n₀ ≤ 2 ^ (L + 1) ∧
    hpParamM n₀ ≤ 2 ^ (49 * L + 1) ∧
    14 ≤ Nat.log2 n₀ / 8 ∧
    t ^ 8 ≤ n₀ ∧
    50 * L + 10 ≤ t ∧
    4 * L ≤ t := by
  have hn1 : 1 ≤ n₀ := by
    by_contra h0
    have hz : n₀ = 0 := by omega
    subst hz
    simp at hln
  let ln := Nat.log2 n₀
  let L := hpParamL n₀
  let q := ln / 8
  let t := hpParamT n₀
  have hL : 114 ≤ L := by dsimp only [L]; rw [hpParamL_eq]; omega
  have hpow_le : 2 ^ ln ≤ n₀ := pow_log2_le_self n₀ hn1
  have hlt_pow : n₀ < 2 ^ (ln + 1) := lt_pow_log2_succ n₀ hn1
  have h2L_le : 2 ^ L ≤ 4 * n₀ := by
    dsimp only [L]; rw [hpParamL_eq, Nat.pow_add]
    have h4 : 2 ^ 2 = 4 := rfl
    rw [h4, show Nat.log2 n₀ = ln from rfl]; omega
  have h4n_le : 4 * n₀ ≤ 2 ^ (L + 1) := by
    dsimp only [L]; rw [hpParamL_eq, show Nat.log2 n₀ + 2 + 1 = (ln + 1) + 2 from rfl, Nat.pow_add]
    have h4 : 2 ^ 2 = 4 := rfl
    rw [h4]; omega
  have hm_le : hpParamM n₀ ≤ 2 ^ (49 * L + 1) := by
    rw [hpParamM_eq, hpParamK_eq]
    calc 4 * n₀ * 2 ^ (48 * L) ≤ 2 ^ (L + 1) * 2 ^ (48 * L) :=
          Nat.mul_le_mul_right _ h4n_le
      _ = 2 ^ (49 * L + 1) := by rw [← Nat.pow_add]; congr 1; omega
  have hq : 14 ≤ q := by dsimp only [q, ln]; omega
  have h8q : 8 * q ≤ ln := by
    have hdm := Nat.div_add_mod ln 8
    omega
  have ht8 : t ^ 8 ≤ n₀ := by
    dsimp only [t]; rw [hpParamT_eq, ← Nat.pow_mul, Nat.mul_comm q 8]
    calc 2 ^ (8 * q) ≤ 2 ^ ln := Nat.pow_le_pow_right (by omega) h8q
      _ ≤ n₀ := hpow_le
  have h50L : 50 * L + 10 ≤ t := by
    have h400 := hpParam_400_le_pow q hq
    have hdm : ln = 8 * q + ln % 8 := (Nat.div_add_mod ln 8).symm
    have hrm : ln % 8 < 8 := Nat.mod_lt ln (by omega)
    dsimp only [L, t]; rw [hpParamL_eq, hpParamT_eq]
    have h50 : 50 * (ln + 2) + 10 ≤ 400 * q + 460 := by omega
    exact Nat.le_trans h50 h400
  have h4L : 4 * L ≤ t := by omega
  exact ⟨hn1, hL, h2L_le, h4n_le, hm_le, hq, ht8, h50L, h4L⟩

/-- Typical-event counting bound for Event A (`hpBadA n₀`):
`2 ^ (hpParamL n₀ + 3) * (hpBadA n₀).card ≤ Fintype.card (KCNF _ _ _)`. -/
theorem card_hpBadA_le {n₀ : Nat} (hln : 112 ≤ Nat.log2 n₀) :
    2 ^ (hpParamL n₀ + 3) * (hpBadA n₀).card ≤
      Fintype.card (KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)) := by
  classical
  obtain ⟨hn1, hL, h2L_le, _, hm_le, _, _, _, _⟩ := hpParam_basic_bounds hln
  let L := hpParamL n₀
  let k := hpParamK n₀
  let r := hpParamRC0 n₀
  let m := hpParamM n₀
  have hrk : r ≤ k := by dsimp only [r, k]; rw [hpParamRC0_eq, hpParamK_eq]; omega
  let badSlice (j₀ : Fin m) : Finset (KCNF (n₀ + n₀) k m) :=
    @Finset.filter _ (fun F => F j₀ ∈ hpCollidingClauses n₀ k r) (Classical.decPred _) Finset.univ
  have hsub : hpBadA n₀ ⊆ (Finset.univ : Finset (Fin m)).biUnion badSlice := by
    intro F hF
    have hnot : ¬ hpEventA F := mem_hpBadA_iff.mp hF
    dsimp only [hpEventA] at hnot
    push Not at hnot
    obtain ⟨j₀, hj₀⟩ := hnot
    refine Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ _, ?_⟩
    exact (mem_univ_filter_classical_iff _ F).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩)
  have hslice_card : ∀ j₀ : Fin m,
      (badSlice j₀).card = (hpCollidingClauses n₀ k r).card * ((4 * n₀) ^ k) ^ (m - 1) := by
    intro j₀
    let restDom : Finset (Fin m) := Finset.univ.erase j₀
    have hrest_card : restDom.card = m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
    have hbij : (badSlice j₀).card =
        ((hpCollidingClauses n₀ k r) ×ˢ
          Fintype.piFinset (fun _ : ↥restDom => (Finset.univ : Finset (KClause (n₀ + n₀) k)))).card := by
      refine Finset.card_bij (fun F _ => (F j₀, fun j => F j.1)) ?_ ?_ ?_
      · intro F hF
        exact Finset.mem_product.mpr ⟨(mem_univ_filter_classical_iff _ F).mp hF,
          Fintype.mem_piFinset.mpr fun _ => Finset.mem_univ _⟩
      · intro F₁ _ F₂ _ heq
        have hj := congrArg Prod.fst heq
        have hr := congrArg Prod.snd heq
        funext j
        by_cases hjj : j = j₀
        · subst hjj; exact hj
        · exact congrFun hr ⟨j, Finset.mem_erase.mpr ⟨hjj, Finset.mem_univ j⟩⟩
      · rintro ⟨c₀, g⟩ hp
        have hc₀ := (Finset.mem_product.mp hp).1
        let F : KCNF (n₀ + n₀) k m := fun j =>
          if hj : j = j₀ then c₀ else g ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩
        refine ⟨F, (mem_univ_filter_classical_iff _ F).mpr (by simp [F, hc₀]), ?_⟩
        refine Prod.ext (by simp [F]) (funext fun ⟨j, hj⟩ => ?_)
        have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        simp [F, hne]
    rw [hbij, Finset.card_product]
    simp only [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      hrest_card, card_kClause, show 2 * (n₀ + n₀) = 4 * n₀ from by ring]
  have hbad_mul : (hpBadA n₀).card * (4 * n₀) ^ r ≤
      m * 2 ^ k * (2 * k) ^ r * Fintype.card (KCNF (n₀ + n₀) k m) := by
    have hcol := card_colliding_kClauses_le hn1 hrk
    have hm_pos : 1 ≤ m := by
      dsimp only [m]; rw [hpParamM_eq]
      exact Nat.mul_pos (Nat.mul_pos (by omega) hn1) (Nat.pow_pos (by omega))
    have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm_pos).symm
    have hpow_m : (4 * n₀) ^ k * ((4 * n₀) ^ k) ^ (m - 1) = Fintype.card (KCNF (n₀ + n₀) k m) := by
      rw [card_kCNF, show 2 * (n₀ + n₀) = 4 * n₀ from by ring]
      conv_rhs => rw [hm_eq, Nat.pow_succ']
    have hkr_add : k - r + r = k := Nat.sub_add_cancel hrk
    have hpow_kr : (4 * n₀) ^ (k - r) * (4 * n₀) ^ r = (4 * n₀) ^ k := by
      rw [← Nat.pow_add, hkr_add]
    calc (hpBadA n₀).card * (4 * n₀) ^ r
        ≤ ((Finset.univ : Finset (Fin m)).biUnion badSlice).card * (4 * n₀) ^ r :=
          Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
      _ ≤ (∑ j₀ ∈ (Finset.univ : Finset (Fin m)), (badSlice j₀).card) * (4 * n₀) ^ r :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = m * ((hpCollidingClauses n₀ k r).card * ((4 * n₀) ^ k) ^ (m - 1)) * (4 * n₀) ^ r := by
          have hsum : ∑ j₀ ∈ (Finset.univ : Finset (Fin m)), (badSlice j₀).card =
              m * ((hpCollidingClauses n₀ k r).card * ((4 * n₀) ^ k) ^ (m - 1)) := by
            simp only [hslice_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_id]
          rw [hsum]
      _ ≤ m * ((2 ^ k * (2 * k) ^ r * (4 * n₀) ^ (k - r)) * ((4 * n₀) ^ k) ^ (m - 1)) * (4 * n₀) ^ r :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcol))
      _ = m * 2 ^ k * (2 * k) ^ r * ((4 * n₀) ^ (k - r) * (4 * n₀) ^ r * ((4 * n₀) ^ k) ^ (m - 1)) := by
          ring
      _ = m * 2 ^ k * (2 * k) ^ r * Fintype.card (KCNF (n₀ + n₀) k m) := by
          rw [hpow_kr, hpow_m]
  have h2k_le : 2 * k ≤ 2 ^ (L / 2) := by
    have hk_eq : 2 * k = 96 * L := by dsimp only [k]; rw [hpParamK_eq]; ring
    rw [hk_eq]
    exact mul_96_le_pow_half L (by omega)
  have hr_pow : (2 * k) ^ r ≤ 2 ^ (L * L) := by
    have hr_eq : r = 2 * L := hpParamRC0_eq n₀
    calc (2 * k) ^ r ≤ (2 ^ (L / 2)) ^ (2 * L) := by
          rw [hr_eq]; exact Nat.pow_le_pow_left h2k_le (2 * L)
      _ = 2 ^ ((L / 2) * (2 * L)) := (Nat.pow_mul 2 (L / 2) (2 * L)).symm
      _ ≤ 2 ^ (L * L) := Nat.pow_le_pow_right (by omega) (by
          have hdiv : 2 * (L / 2) ≤ L := Nat.mul_div_le L 2
          calc (L / 2) * (2 * L) = (2 * (L / 2)) * L := by ring
            _ ≤ L * L := Nat.mul_le_mul_right L hdiv)
  have hlhs_le : 2 ^ (L + 3) * (m * 2 ^ k * (2 * k) ^ r) ≤ (4 * n₀) ^ r := by
    have h98' : (L + 3) + (49 * L + 1) + 48 * L ≤ L * L := by nlinarith
    have h98 : (L + 3) + (49 * L + 1) + 48 * L + L * L ≤ 2 * L * L := by
      calc (L + 3) + (49 * L + 1) + 48 * L + L * L ≤ L * L + L * L := Nat.add_le_add_right h98' _
        _ = 2 * L * L := by ring
    have hrhs_ge : 2 ^ (2 * L * L) ≤ (4 * n₀) ^ r := by
      have hr_eq : r = 2 * L := hpParamRC0_eq n₀
      calc 2 ^ (2 * L * L) = (2 ^ L) ^ (2 * L) := by
            rw [← Nat.pow_mul, show L * (2 * L) = 2 * L * L from by ring]
        _ ≤ (4 * n₀) ^ r := by rw [hr_eq]; exact Nat.pow_le_pow_left h2L_le _
    have hk_eq : k = 48 * L := hpParamK_eq n₀
    calc 2 ^ (L + 3) * (m * 2 ^ k * (2 * k) ^ r)
        ≤ 2 ^ (L + 3) * (2 ^ (49 * L + 1) * 2 ^ (48 * L) * 2 ^ (L * L)) := by
          have hk1 : 2 ^ k = 2 ^ (48 * L) := by rw [hk_eq]
          rw [hk1]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ hm_le) hr_pow)
      _ = 2 ^ ((L + 3) + (49 * L + 1) + 48 * L + L * L) := by
          rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; ring
      _ ≤ 2 ^ (2 * L * L) := Nat.pow_le_pow_right (by omega) h98
      _ ≤ (4 * n₀) ^ r := hrhs_ge
  have hmul : (2 ^ (L + 3) * (hpBadA n₀).card) * (4 * n₀) ^ r ≤
      Fintype.card (KCNF (n₀ + n₀) k m) * (4 * n₀) ^ r := by
    calc (2 ^ (L + 3) * (hpBadA n₀).card) * (4 * n₀) ^ r
        = 2 ^ (L + 3) * ((hpBadA n₀).card * (4 * n₀) ^ r) := by ring
      _ ≤ 2 ^ (L + 3) * (m * 2 ^ k * (2 * k) ^ r * Fintype.card (KCNF (n₀ + n₀) k m)) :=
          Nat.mul_le_mul_left _ hbad_mul
      _ = (2 ^ (L + 3) * (m * 2 ^ k * (2 * k) ^ r)) * Fintype.card (KCNF (n₀ + n₀) k m) := by ring
      _ ≤ (4 * n₀) ^ r * Fintype.card (KCNF (n₀ + n₀) k m) := Nat.mul_le_mul_right _ hlhs_le
      _ = Fintype.card (KCNF (n₀ + n₀) k m) * (4 * n₀) ^ r := by ring
  exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by omega))

/-! ### Typical Event B: Heavy Bad Clauses Falsify at Most 1/4 of Assignments -/

/-- Exact `(a + 1) ^ n` binomial identity via Pascal's rule, proved without external imports. -/
private theorem sum_range_choose_mul_pow (a : Nat) :
    ∀ k : Nat, (∑ i ∈ Finset.range (k + 1), k.choose i * a ^ (k - i)) = (a + 1) ^ k
  | 0 => by simp
  | k + 1 => by
      have ih := sum_range_choose_mul_pow a k
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, Nat.pow_zero, Nat.one_mul]
      rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.sub_zero]
      have hsplit : ∑ i ∈ Finset.range k, (k + 1).choose (i + 1) * a ^ (k + 1 - (i + 1)) =
          (∑ i ∈ Finset.range k, k.choose i * a ^ (k - i)) +
            (∑ i ∈ Finset.range k, k.choose (i + 1) * a ^ (k - i)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.add_sub_add_right, Nat.choose_succ_succ, Nat.add_mul]
      have hleft : (∑ i ∈ Finset.range k, k.choose i * a ^ (k - i)) + 1 = (a + 1) ^ k := by
        have := ih
        rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, Nat.pow_zero, Nat.one_mul] at this
        exact this
      have hright : a ^ (k + 1) + ∑ i ∈ Finset.range k, k.choose (i + 1) * a ^ (k - i) =
          a * (a + 1) ^ k := by
        have hmul : a * (a + 1) ^ k = ∑ i ∈ Finset.range (k + 1), k.choose i * a ^ (k + 1 - i) := by
          rw [← ih, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [show k + 1 - i = (k - i) + 1 from by omega, Nat.pow_succ']
          ring
        rw [hmul, Finset.sum_range_succ', Nat.choose_zero_right, Nat.sub_zero, Nat.one_mul]
        have hcongr : ∑ i ∈ Finset.range k, k.choose (i + 1) * a ^ (k + 1 - (i + 1)) =
            ∑ i ∈ Finset.range k, k.choose (i + 1) * a ^ (k - i) := by
          refine Finset.sum_congr rfl fun i _ => by rw [Nat.add_sub_add_right]
        rw [hcongr, Nat.add_comm]
      calc (∑ i ∈ Finset.range k, (k + 1).choose (i + 1) * a ^ (k + 1 - (i + 1))) +
            1 * a ^ (k + 1) + 1
          = (∑ i ∈ Finset.range k, k.choose i * a ^ (k - i)) + 1 +
              (a ^ (k + 1) + ∑ i ∈ Finset.range k, k.choose (i + 1) * a ^ (k - i)) := by
            rw [hsplit]; ring
        _ = (a + 1) ^ k + a * (a + 1) ^ k := by rw [hleft, hright]
        _ = (a + 1) ^ (k + 1) := by rw [Nat.pow_succ']; ring

/-- Elementary `(1 + 7) ^ k` binomial tail bound: `∑_{i < 6*L} (48*L).choose i ≤ 2 ^ (29 * L)`. -/
theorem sum_choose_lt_six_L_le (L : Nat) :
    (∑ i ∈ Finset.range (6 * L), (48 * L).choose i) ≤ 2 ^ (29 * L) := by
  have hbin := sum_range_choose_mul_pow 7 (48 * L)
  have h7_4 : 2 ^ 11 ≤ 7 ^ 4 := by decide
  have h7_2 : 2 ^ 5 ≤ 7 ^ 2 := by decide
  have hpow7 : 2 ^ (115 * L) ≤ 7 ^ (42 * L) := by
    calc 2 ^ (115 * L) = (2 ^ 11) ^ (10 * L) * (2 ^ 5) ^ L := by
          rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
          congr 1; omega
      _ ≤ (7 ^ 4) ^ (10 * L) * (7 ^ 2) ^ L :=
          Nat.mul_le_mul (Nat.pow_le_pow_left h7_4 _) (Nat.pow_le_pow_left h7_2 _)
      _ = 7 ^ (42 * L) := by
          rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
          congr 1; omega
  have h8 : (7 + 1) ^ (48 * L) = 2 ^ (144 * L) := by
    rw [show 7 + 1 = 2 ^ 3 from rfl, ← Nat.pow_mul]
    congr 1; omega
  have hsub : Finset.range (6 * L) ⊆ Finset.range (48 * L + 1) := by
    intro i hi
    rw [Finset.mem_range] at hi ⊢
    omega
  have hsum_le : (∑ i ∈ Finset.range (6 * L), (48 * L).choose i) * 7 ^ (42 * L) ≤
      ∑ i ∈ Finset.range (48 * L + 1), (48 * L).choose i * 7 ^ (48 * L - i) := by
    rw [Finset.sum_mul]
    calc ∑ i ∈ Finset.range (6 * L), (48 * L).choose i * 7 ^ (42 * L)
        ≤ ∑ i ∈ Finset.range (6 * L), (48 * L).choose i * 7 ^ (48 * L - i) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi6 : i < 6 * L := Finset.mem_range.mp hi
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ ∑ i ∈ Finset.range (48 * L + 1), (48 * L).choose i * 7 ^ (48 * L - i) :=
          Finset.sum_le_sum_of_subset hsub
  have h2pow_mul : (∑ i ∈ Finset.range (6 * L), (48 * L).choose i) * 2 ^ (115 * L) ≤
      2 ^ (29 * L) * 2 ^ (115 * L) := by
    calc (∑ i ∈ Finset.range (6 * L), (48 * L).choose i) * 2 ^ (115 * L)
        ≤ (∑ i ∈ Finset.range (6 * L), (48 * L).choose i) * 7 ^ (42 * L) :=
          Nat.mul_le_mul_left _ hpow7
      _ ≤ (7 + 1) ^ (48 * L) := le_trans hsum_le (le_of_eq hbin)
      _ = 2 ^ (144 * L) := h8
      _ = 2 ^ (29 * L) * 2 ^ (115 * L) := by rw [← Nat.pow_add]; congr 1; omega
  exact Nat.le_of_mul_le_mul_right h2pow_mul (Nat.pow_pos (by omega))

/-- Set of `X₁`-positions (`n₀ ≤ var`) in a `k`-clause over `n₀ + n₀` variables. -/
def kClausePos1 {n₀ k : Nat} (c : KClause (n₀ + n₀) k) : Finset (Fin k) :=
  Finset.univ.filter (fun i => n₀ ≤ (c i).var.val)

/-- Set of `X₀`-positions (`var < n₀`) in a `k`-clause over `n₀ + n₀` variables. -/
def kClausePos0 {n₀ k : Nat} (c : KClause (n₀ + n₀) k) : Finset (Fin k) :=
  Finset.univ.filter (fun i => (c i).var.val < n₀)

/-- Relation `(kClauseVars0 c).card ≤ (kClausePos0 c).card`. -/
theorem card_kClauseVars0_le_pos0 {n₀ k : Nat} (c : KClause (n₀ + n₀) k) :
    (kClauseVars0 c).card ≤ (kClausePos0 c).card := by
  classical
  let img := (kClausePos0 c).attach.image
    (fun i => (⟨(c i.1).var.val,
      (Finset.mem_filter.mp (show i.1 ∈ Finset.univ.filter (fun j => (c j).var.val < n₀) from i.2)).2⟩ :
        Fin n₀))
  have hsub : kClauseVars0 c ⊆ img := by
    intro v hv
    obtain ⟨i, hi⟩ := (mem_kClauseVars0_iff c v).mp hv
    have hi0 : i ∈ kClausePos0 c :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hi]; exact v.isLt⟩
    refine Finset.mem_image.mpr ⟨⟨i, hi0⟩, Finset.mem_attach _ _, Fin.ext hi⟩
  calc (kClauseVars0 c).card ≤ img.card := Finset.card_le_card hsub
    _ ≤ (kClausePos0 c).attach.card := Finset.card_image_le
    _ = (kClausePos0 c).card := Finset.card_attach

/-- Partition identity `(kClausePos0 c).card + (kClausePos1 c).card = k`. -/
theorem card_kClausePos0_add_pos1 {n₀ k : Nat} (c : KClause (n₀ + n₀) k) :
    (kClausePos0 c).card + (kClausePos1 c).card = k := by
  classical
  have hdisj : Disjoint (kClausePos0 c) (kClausePos1 c) := by
    rw [Finset.disjoint_left]
    intro i hi0 hi1
    have h0 := (Finset.mem_filter.mp hi0).2
    have h1 := (Finset.mem_filter.mp hi1).2
    omega
  have hunion : kClausePos0 c ∪ kClausePos1 c = Finset.univ := by
    ext i
    simp only [kClausePos0, kClausePos1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    omega
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

/-- Exact count of `k`-clauses with `(kClausePos1 c).card < b`:
`(∑ i ∈ Finset.range b, k.choose i) * (2 * n₀) ^ k`. -/
theorem card_kClausePos1_lt_le {n₀ k b : Nat} :
    ((Finset.univ : Finset (KClause (n₀ + n₀) k)).filter
      (fun c => (kClausePos1 c).card < b)).card ≤
      (∑ i ∈ Finset.range b, k.choose i) * (2 * n₀) ^ k := by
  classical
  let sets : Finset (Finset (Fin k)) :=
    (Finset.univ : Finset (Finset (Fin k))).filter (fun S => S.card < b)
  let slice (S : Finset (Fin k)) : Finset (KClause (n₀ + n₀) k) :=
    Finset.univ.filter (fun c => kClausePos1 c = S)
  have hsub : (Finset.univ : Finset (KClause (n₀ + n₀) k)).filter
      (fun c => (kClausePos1 c).card < b) ⊆ sets.biUnion slice := by
    intro c hc
    have hlt : (kClausePos1 c).card < b := (Finset.mem_filter.mp hc).2
    exact Finset.mem_biUnion.mpr ⟨kClausePos1 c,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hslice_le : ∀ S : Finset (Fin k), (slice S).card ≤ (2 * n₀) ^ k := by
    intro S
    let target := (Finset.univ : Finset (Fin k → Fin n₀ × Bool))
    let enc (c : KClause (n₀ + n₀) k) : Fin k → Fin n₀ × Bool := fun i =>
      if hi : n₀ ≤ (c i).var.val then
        (⟨(c i).var.val - n₀, by have := (c i).var.isLt; omega⟩, (c i).sign)
      else
        (⟨(c i).var.val, Nat.lt_of_not_ge hi⟩, (c i).sign)
    have hinj : Set.InjOn enc (slice S) := by
      intro c₁ hc₁ c₂ hc₂ heq
      have hs₁ : kClausePos1 c₁ = S := (Finset.mem_filter.mp hc₁).2
      have hs₂ : kClausePos1 c₂ = S := (Finset.mem_filter.mp hc₂).2
      funext i
      have hi_mem : i ∈ kClausePos1 c₁ ↔ i ∈ kClausePos1 c₂ := by rw [hs₁, hs₂]
      simp only [kClausePos1, Finset.mem_filter, Finset.mem_univ, true_and] at hi_mem
      have hp := congrFun heq i
      dsimp only [enc] at hp
      by_cases h1 : n₀ ≤ (c₁ i).var.val
      · have h2 : n₀ ≤ (c₂ i).var.val := hi_mem.mp h1
        simp only [h1, h2, ↓reduceDIte] at hp
        have hv : (c₁ i).var = (c₂ i).var := Fin.ext (by
          have := congrArg (fun x : Fin n₀ × Bool => x.1.val) hp
          dsimp at this; omega)
        have hs : (c₁ i).sign = (c₂ i).sign := congrArg Prod.snd hp
        cases hc1 : c₁ i with
        | mk v1 s1 =>
          cases hc2 : c₂ i with
          | mk v2 s2 =>
            have hv' : v1 = v2 := by simpa [hc1, hc2] using hv
            have hs' : s1 = s2 := by simpa [hc1, hc2] using hs
            subst hv'; subst hs'; rfl
      · have h2 : ¬ n₀ ≤ (c₂ i).var.val := fun h => h1 (hi_mem.mpr h)
        simp only [h1, h2, ↓reduceDIte] at hp
        have hv : (c₁ i).var = (c₂ i).var := Fin.ext (by
          have := congrArg (fun x : Fin n₀ × Bool => x.1.val) hp
          dsimp at this; exact this)
        have hs : (c₁ i).sign = (c₂ i).sign := congrArg Prod.snd hp
        cases hc1 : c₁ i with
        | mk v1 s1 =>
          cases hc2 : c₂ i with
          | mk v2 s2 =>
            have hv' : v1 = v2 := by simpa [hc1, hc2] using hv
            have hs' : s1 = s2 := by simpa [hc1, hc2] using hs
            subst hv'; subst hs'; rfl
    calc (slice S).card = ((slice S).image enc).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ target.card := Finset.card_le_card (Finset.subset_univ _)
      _ = (2 * n₀) ^ k := by
          dsimp only [target]
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_bool, Fintype.card_fin]
          ring_nf
  have hsets_eq : sets = (Finset.range b).biUnion (fun i => (Finset.univ : Finset (Fin k)).powersetCard i) := by
    ext S
    simp only [sets, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun h => ⟨S.card, h, rfl⟩, fun ⟨i, hi, heq⟩ => heq ▸ hi⟩
  have hsets_card : sets.card ≤ ∑ i ∈ Finset.range b, k.choose i := by
    rw [hsets_eq]
    calc ((Finset.range b).biUnion
          (fun i => (Finset.univ : Finset (Fin k)).powersetCard i)).card
        ≤ ∑ i ∈ Finset.range b, ((Finset.univ : Finset (Fin k)).powersetCard i).card :=
          Finset.card_biUnion_le
      _ = ∑ i ∈ Finset.range b, k.choose i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  calc ((Finset.univ : Finset (KClause (n₀ + n₀) k)).filter
        (fun c => (kClausePos1 c).card < b)).card
      ≤ (sets.biUnion slice).card := Finset.card_le_card hsub
    _ ≤ ∑ S ∈ sets, (slice S).card := Finset.card_biUnion_le
    _ ≤ ∑ _S ∈ sets, (2 * n₀) ^ k := Finset.sum_le_sum fun S _ => hslice_le S
    _ = sets.card * (2 * n₀) ^ k := by simp
    _ ≤ (∑ i ∈ Finset.range b, k.choose i) * (2 * n₀) ^ k :=
        Nat.mul_le_mul_right _ hsets_card

/-- Assignments on `X₀` failing `hpGamma0 F`. -/
noncomputable def hpBad0Assigns {n₀ k m : Nat} (F : KCNF (n₀ + n₀) k m) :
    Finset (Assignment n₀) :=
  @Finset.filter _ (fun α₀ => ¬ hpGamma0 F α₀) (Classical.decPred _) Finset.univ

private theorem mem_hpBad0Assigns_iff {n₀ k m : Nat} {F : KCNF (n₀ + n₀) k m}
    {α₀ : Assignment n₀} :
    α₀ ∈ hpBad0Assigns F ↔ ¬ hpGamma0 F α₀ := by
  dsimp only [hpBad0Assigns]
  rw [@Finset.mem_filter _ (fun α₀ => ¬ hpGamma0 F α₀) (Classical.decPred _)]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- Assignments on `X₁` failing `hpGamma1 F`. -/
noncomputable def hpBad1Assigns {n₀ k m : Nat} (F : KCNF (n₀ + n₀) k m) :
    Finset (Assignment n₀) :=
  @Finset.filter _ (fun α₁ => ¬ hpGamma1 F α₁) (Classical.decPred _) Finset.univ

private theorem mem_hpBad1Assigns_iff {n₀ k m : Nat} {F : KCNF (n₀ + n₀) k m}
    {α₁ : Assignment n₀} :
    α₁ ∈ hpBad1Assigns F ↔ ¬ hpGamma1 F α₁ := by
  dsimp only [hpBad1Assigns]
  rw [@Finset.mem_filter _ (fun α₁ => ¬ hpGamma1 F α₁) (Classical.decPred _)]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- Formula-level Event `B₀`: `hpGamma0 F` fails to preserve at least `3/4` of `Assignment n₀`. -/
noncomputable def hpBadB0 (n₀ : Nat) :
    Finset (KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)) :=
  @Finset.filter _ (fun F => ¬ (4 * (hpBad0Assigns F).card ≤ 2 ^ n₀))
    (Classical.decPred _) Finset.univ

private theorem mem_hpBadB0_iff {n₀ : Nat} {F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)} :
    F ∈ hpBadB0 n₀ ↔ ¬ (4 * (hpBad0Assigns F).card ≤ 2 ^ n₀) :=
  mem_univ_filter_classical_iff _ F

/-- Formula-level Event `B₁`: `hpGamma1 F` fails to preserve at least `3/4` of `Assignment n₀`. -/
noncomputable def hpBadB1 (n₀ : Nat) :
    Finset (KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)) :=
  @Finset.filter _ (fun F => ¬ (4 * (hpBad1Assigns F).card ≤ 2 ^ n₀))
    (Classical.decPred _) Finset.univ

private theorem mem_hpBadB1_iff {n₀ : Nat} {F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)} :
    F ∈ hpBadB1 n₀ ↔ ¬ (4 * (hpBad1Assigns F).card ≤ 2 ^ n₀) :=
  mem_univ_filter_classical_iff _ F

/-- Clean Markov bound for `hpBadB0 n₀ \ hpBadA n₀`:
`2 ^ (hpParamL n₀ + 3) * (hpBadB0 n₀ \ hpBadA n₀).card ≤ Fintype.card (KCNF _ _ _)`. -/
theorem card_hpBadB0_diff_le {n₀ : Nat} (hln : 112 ≤ Nat.log2 n₀) :
    2 ^ (hpParamL n₀ + 3) * (hpBadB0 n₀ \ hpBadA n₀).card ≤
      Fintype.card (KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)) := by
  classical
  obtain ⟨hn1, hL, _, _, hm_le, _, _, _, _⟩ := hpParam_basic_bounds hln
  let L := hpParamL n₀
  let k := hpParamK n₀
  let k₀ := hpParamK0 n₀
  let r := hpParamRC0 n₀
  let m := hpParamM n₀
  let isCleanBad0 (c : KClause (n₀ + n₀) k) : Prop :=
    isBad0KClause n₀ k c = true ∧ hpNoManyCollisions r c
  let badClauses : Finset (KClause (n₀ + n₀) k) := Finset.univ.filter isCleanBad0
  let falsPred (F : KCNF (n₀ + n₀) k m) (α₀ : Assignment n₀) : Prop :=
    ∃ j : Fin m, isCleanBad0 (F j) ∧ (clausePart0 (F j).toClause).eval α₀ = false
  let falsSet (F : KCNF (n₀ + n₀) k m) : Finset (Assignment n₀) :=
    @Finset.filter _ (falsPred F) (Classical.decPred _) Finset.univ
  let falsCount (F : KCNF (n₀ + n₀) k m) : Nat := (falsSet F).card
  have hfals_bound : ∀ F ∈ hpBadB0 n₀ \ hpBadA n₀, 2 ^ n₀ < 4 * falsCount F := by
    intro F hF
    have hF' := mem_sdiff_kcnf.mp hF
    have hB := mem_hpBadB0_iff.mp hF'.1
    have hA : hpEventA F := by
      by_contra hnot
      exact hF'.2 (mem_hpBadA_iff.mpr hnot)
    have hsub : hpBad0Assigns F ⊆ falsSet F := by
      intro α₀ hα
      have hnot := mem_hpBad0Assigns_iff.mp hα
      dsimp only [hpGamma0] at hnot
      push Not at hnot
      obtain ⟨j, hj_bad, hj_f⟩ := hnot
      have hj_false : (clausePart0 (F j).toClause).eval α₀ = false :=
        Bool.eq_false_iff.mpr hj_f
      exact (mem_univ_filter_classical_iff _ α₀).mpr ⟨j, ⟨hj_bad, hA j⟩, hj_false⟩
    have hle := Finset.card_le_card hsub
    have hgt : 2 ^ n₀ < 4 * (hpBad0Assigns F).card := Nat.lt_of_not_ge hB
    dsimp only [falsCount]
    omega
  have hclean_vars : ∀ c ∈ badClauses,
      42 * L ≤ (kClauseVars0 c).card ∧ (kClausePos1 c).card < 6 * L := by
    intro c hc
    have hcl := (Finset.mem_filter.mp hc).2
    have h1 : (kClauseVars1 c).card < k₀ := by
      have hb := hcl.1; dsimp only [isBad0KClause] at hb; exact of_decide_eq_true hb
    have h2 : k - r ≤ (kClauseVars0 c).card + (kClauseVars1 c).card := hcl.2
    have hk_eq : k = 48 * L := hpParamK_eq n₀
    have hk0_eq : k₀ = 4 * L := hpParamK0_eq n₀
    have hr_eq : r = 2 * L := hpParamRC0_eq n₀
    have h42 : 42 * L ≤ (kClauseVars0 c).card := by omega
    have hpos : (kClauseVars0 c).card ≤ (kClausePos0 c).card := card_kClauseVars0_le_pos0 c
    have hsum : (kClausePos0 c).card + (kClausePos1 c).card = k := card_kClausePos0_add_pos1 c
    omega
  have hbadClauses_card : badClauses.card * 2 ^ k ≤ 2 ^ (29 * L) * (4 * n₀) ^ k := by
    have hsub : badClauses ⊆
        (Finset.univ : Finset (KClause (n₀ + n₀) k)).filter
          (fun c => (kClausePos1 c).card < 6 * L) :=
      fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hclean_vars c hc).2⟩
    have hpos1 := card_kClausePos1_lt_le (n₀ := n₀) (k := k) (b := 6 * L)
    have htail : (∑ i ∈ Finset.range (6 * L), k.choose i) ≤ 2 ^ (29 * L) := by
      rw [show k = 48 * L from hpParamK_eq n₀]
      exact sum_choose_lt_six_L_le L
    have hpow : (2 * n₀) ^ k * 2 ^ k = (4 * n₀) ^ k := by
      rw [← Nat.mul_pow, show 2 * n₀ * 2 = 4 * n₀ from by ring]
    calc badClauses.card * 2 ^ k
        ≤ ((Finset.univ : Finset (KClause (n₀ + n₀) k)).filter
            (fun c => (kClausePos1 c).card < 6 * L)).card * 2 ^ k :=
          Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
      _ ≤ ((∑ i ∈ Finset.range (6 * L), k.choose i) * (2 * n₀) ^ k) * 2 ^ k :=
          Nat.mul_le_mul_right _ hpos1
      _ = (∑ i ∈ Finset.range (6 * L), k.choose i) * ((2 * n₀) ^ k * 2 ^ k) := by ring
      _ ≤ 2 ^ (29 * L) * (4 * n₀) ^ k := by rw [hpow]; exact Nat.mul_le_mul_right _ htail
  have hc_fals : ∀ c ∈ badClauses,
      ((Finset.univ : Finset (Assignment n₀)).filter
        (fun α₀ => (clausePart0 c.toClause).eval α₀ = false)).card * 2 ^ (42 * L) ≤ 2 ^ n₀ := by
    intro c hc
    have h42 := (hclean_vars c hc).1
    have hcf := card_clause_falsifying_le (clausePart0 c.toClause)
    rw [clauseVarsSet_clausePart0] at hcf
    have hpow_le : (n₀ - (kClauseVars0 c).card) + 42 * L ≤ n₀ := by
      by_cases hle : (kClauseVars0 c).card ≤ n₀
      · omega
      · have hsub0 : n₀ - (kClauseVars0 c).card = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hle)
        have hn_big : 42 * L ≤ n₀ := by
          have h1 := hpParam_basic_bounds hln
          have h4n : 2 ^ L ≤ 4 * n₀ := h1.2.2.1
          have hL42 : 4 * (42 * L) ≤ 2 ^ L := by
            have h1 := mul_96_le_pow_half L (by omega)
            have hdiv : L / 2 + L / 2 ≤ L := by omega
            have hle2 : (96 * L) * (96 * L) ≤ 2 ^ L :=
              calc (96 * L) * (96 * L) ≤ 2 ^ (L / 2) * 2 ^ (L / 2) := Nat.mul_le_mul h1 h1
                _ = 2 ^ (L / 2 + L / 2) := (Nat.pow_add 2 _ _).symm
                _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hdiv
            have h168 : 4 * (42 * L) ≤ (96 * L) * (96 * L) := by nlinarith
            exact Nat.le_trans h168 hle2
          exact Nat.le_of_mul_le_mul_left (Nat.le_trans hL42 h4n) (by omega)
        rw [hsub0, Nat.zero_add]
        exact hn_big
    calc ((Finset.univ : Finset (Assignment n₀)).filter
          (fun α₀ => (clausePart0 c.toClause).eval α₀ = false)).card * 2 ^ (42 * L)
        ≤ 2 ^ (n₀ - (kClauseVars0 c).card) * 2 ^ (42 * L) := Nat.mul_le_mul_right _ hcf
      _ = 2 ^ (n₀ - (kClauseVars0 c).card + 42 * L) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ n₀ := Nat.pow_le_pow_right (by omega) hpow_le
  have hsum_fals :
      (∑ F : KCNF (n₀ + n₀) k m, falsCount F) * (2 ^ k * 2 ^ (42 * L)) ≤
        m * 2 ^ (29 * L) * Fintype.card (KCNF (n₀ + n₀) k m) * 2 ^ n₀ := by
    let term (F : KCNF (n₀ + n₀) k m) (j : Fin m) : Nat :=
      if isCleanBad0 (F j) then
        ((Finset.univ : Finset (Assignment n₀)).filter
          (fun α₀ => (clausePart0 (F j).toClause).eval α₀ = false)).card
      else 0
    have hF_le : ∀ F : KCNF (n₀ + n₀) k m, falsCount F ≤ ∑ j : Fin m, term F j := by
      intro F
      let sliceF (j : Fin m) : Finset (Assignment n₀) :=
        if isCleanBad0 (F j) then
          Finset.univ.filter (fun α₀ => (clausePart0 (F j).toClause).eval α₀ = false)
        else ∅
      have hsubF : falsSet F ⊆ (Finset.univ : Finset (Fin m)).biUnion sliceF := by
        intro α₀ hα
        have hmem := (@Finset.mem_filter _ (falsPred F) (Classical.decPred _) Finset.univ α₀).mp hα
        obtain ⟨j, hj_cl, hj_f⟩ := hmem.2
        refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ?_⟩
        dsimp only [sliceF]; simp only [hj_cl, ↓reduceIte]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_f⟩
      have hsc : ∀ j : Fin m, (sliceF j).card = term F j := by
        intro j; dsimp only [sliceF, term]
        split_ifs <;> simp
      calc falsCount F ≤ ((Finset.univ : Finset (Fin m)).biUnion sliceF).card :=
            Finset.card_le_card hsubF
        _ ≤ ∑ j : Fin m, (sliceF j).card := Finset.card_biUnion_le
        _ = ∑ j : Fin m, term F j := Finset.sum_congr rfl fun j _ => hsc j
    have hj_sum : ∀ j₀ : Fin m,
        (∑ F : KCNF (n₀ + n₀) k m, term F j₀) * (2 ^ k * 2 ^ (42 * L)) ≤
          2 ^ (29 * L) * Fintype.card (KCNF (n₀ + n₀) k m) * 2 ^ n₀ := by
      intro j₀
      let restDom : Finset (Fin m) := Finset.univ.erase j₀
      have hrest_card : restDom.card = m - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
      let pairEquiv : KCNF (n₀ + n₀) k m ≃
          KClause (n₀ + n₀) k × (↥restDom → KClause (n₀ + n₀) k) :=
        { toFun := fun F => (F j₀, fun j => F j.1)
          invFun := fun p j =>
            if hj : j = j₀ then p.1 else p.2 ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩
          left_inv := fun F => by
            funext j; by_cases hj : j = j₀ <;> simp [hj]
          right_inv := fun ⟨c, g⟩ => by
            refine Prod.ext (by simp) (funext fun ⟨j, hj⟩ => ?_)
            have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
            simp [hne] }
      have hsplit : ∑ F : KCNF (n₀ + n₀) k m, term F j₀ =
          ((4 * n₀) ^ k) ^ (m - 1) * ∑ c : KClause (n₀ + n₀) k,
            if isCleanBad0 c then
              ((Finset.univ : Finset (Assignment n₀)).filter
                (fun α₀ => (clausePart0 c.toClause).eval α₀ = false)).card
            else 0 := by
        rw [← Equiv.sum_comp pairEquiv.symm, Fintype.sum_prod_type]
        have hinner : ∀ c : KClause (n₀ + n₀) k,
            ∑ g : (↥restDom → KClause (n₀ + n₀) k), term (pairEquiv.symm (c, g)) j₀ =
              ((4 * n₀) ^ k) ^ (m - 1) * (if isCleanBad0 c then
                ((Finset.univ : Finset (Assignment n₀)).filter
                  (fun α₀ => (clausePart0 c.toClause).eval α₀ = false)).card
              else 0) := by
          intro c
          have heq : ∀ g, pairEquiv.symm (c, g) j₀ = c := fun g => by simp [pairEquiv]
          simp only [term, heq, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_coe, Fintype.card_fin, hrest_card, card_lit, nsmul_eq_mul, Nat.cast_id,
            show 2 * (n₀ + n₀) = 4 * n₀ from by ring]
        simp_rw [hinner, ← Finset.mul_sum]
      have hc_sum : (∑ c : KClause (n₀ + n₀) k,
          if isCleanBad0 c then
            ((Finset.univ : Finset (Assignment n₀)).filter
              (fun α₀ => (clausePart0 c.toClause).eval α₀ = false)).card
          else 0) * 2 ^ (42 * L) ≤ badClauses.card * 2 ^ n₀ := by
        rw [Finset.sum_mul]
        have hrew : ∑ c : KClause (n₀ + n₀) k,
            (if isCleanBad0 c then
              ((Finset.univ : Finset (Assignment n₀)).filter
                (fun α₀ => (clausePart0 c.toClause).eval α₀ = false)).card
            else 0) * 2 ^ (42 * L) =
            ∑ c ∈ badClauses, ((Finset.univ : Finset (Assignment n₀)).filter
              (fun α₀ => (clausePart0 c.toClause).eval α₀ = false)).card * 2 ^ (42 * L) := by
          simp only [ite_mul, zero_mul, badClauses]
          rw [Finset.sum_filter]
        rw [hrew]
        calc ∑ c ∈ badClauses, ((Finset.univ : Finset (Assignment n₀)).filter
              (fun α₀ => (clausePart0 c.toClause).eval α₀ = false)).card * 2 ^ (42 * L)
            ≤ ∑ _c ∈ badClauses, 2 ^ n₀ := Finset.sum_le_sum hc_fals
          _ = badClauses.card * 2 ^ n₀ := by simp
      have hm_pos : 1 ≤ m := by
        dsimp only [m]; rw [hpParamM_eq]
        exact Nat.mul_pos (Nat.mul_pos (by omega) hn1) (Nat.pow_pos (by omega))
      have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm_pos).symm
      have hpow_m : (4 * n₀) ^ k * ((4 * n₀) ^ k) ^ (m - 1) = Fintype.card (KCNF (n₀ + n₀) k m) := by
        rw [card_kCNF, show 2 * (n₀ + n₀) = 4 * n₀ from by ring]
        conv_rhs => rw [hm_eq, Nat.pow_succ']
      calc (∑ F : KCNF (n₀ + n₀) k m, term F j₀) * (2 ^ k * 2 ^ (42 * L))
          = ((4 * n₀) ^ k) ^ (m - 1) * ((∑ c : KClause (n₀ + n₀) k,
              if isCleanBad0 c then
                ((Finset.univ : Finset (Assignment n₀)).filter
                  (fun α₀ => (clausePart0 c.toClause).eval α₀ = false)).card
              else 0) * 2 ^ (42 * L)) * 2 ^ k := by
            rw [hsplit]; ring
        _ ≤ ((4 * n₀) ^ k) ^ (m - 1) * (badClauses.card * 2 ^ n₀) * 2 ^ k :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc_sum)
        _ = ((4 * n₀) ^ k) ^ (m - 1) * (badClauses.card * 2 ^ k) * 2 ^ n₀ := by ring
        _ ≤ ((4 * n₀) ^ k) ^ (m - 1) * (2 ^ (29 * L) * (4 * n₀) ^ k) * 2 ^ n₀ :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hbadClauses_card)
        _ = 2 ^ (29 * L) * ((4 * n₀) ^ k * ((4 * n₀) ^ k) ^ (m - 1)) * 2 ^ n₀ := by ring
        _ = 2 ^ (29 * L) * Fintype.card (KCNF (n₀ + n₀) k m) * 2 ^ n₀ := by rw [hpow_m]
    calc (∑ F : KCNF (n₀ + n₀) k m, falsCount F) * (2 ^ k * 2 ^ (42 * L))
        ≤ (∑ F : KCNF (n₀ + n₀) k m, ∑ j : Fin m, term F j) * (2 ^ k * 2 ^ (42 * L)) :=
          Nat.mul_le_mul_right _ (Finset.sum_le_sum fun F _ => hF_le F)
      _ = (∑ j : Fin m, ∑ F : KCNF (n₀ + n₀) k m, term F j) * (2 ^ k * 2 ^ (42 * L)) := by
          rw [Finset.sum_comm]
      _ = ∑ j : Fin m, (∑ F : KCNF (n₀ + n₀) k m, term F j) * (2 ^ k * 2 ^ (42 * L)) := by
          rw [Finset.sum_mul]
      _ ≤ ∑ _j : Fin m, 2 ^ (29 * L) * Fintype.card (KCNF (n₀ + n₀) k m) * 2 ^ n₀ :=
          Finset.sum_le_sum fun j _ => hj_sum j
      _ = m * 2 ^ (29 * L) * Fintype.card (KCNF (n₀ + n₀) k m) * 2 ^ n₀ := by
          simp; ring
  have hmkv : (hpBadB0 n₀ \ hpBadA n₀).card * 2 ^ n₀ ≤
      4 * ∑ F : KCNF (n₀ + n₀) k m, falsCount F := by
    calc (hpBadB0 n₀ \ hpBadA n₀).card * 2 ^ n₀
        = ∑ _F ∈ hpBadB0 n₀ \ hpBadA n₀, 2 ^ n₀ := by simp
      _ ≤ ∑ F ∈ hpBadB0 n₀ \ hpBadA n₀, 4 * falsCount F :=
          Finset.sum_le_sum fun F hF => Nat.le_of_lt (hfals_bound F hF)
      _ = 4 * ∑ F ∈ hpBadB0 n₀ \ hpBadA n₀, falsCount F := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * ∑ F : KCNF (n₀ + n₀) k m, falsCount F :=
          Nat.mul_le_mul_left 4 (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
  have hcoef : 2 ^ (L + 3) * (4 * m * 2 ^ (29 * L)) ≤ 2 ^ k * 2 ^ (42 * L) := by
    have h4_le : 4 = 2 ^ 2 := rfl
    have hk_eq : 2 ^ k * 2 ^ (42 * L) = 2 ^ (90 * L) := by
      dsimp only [k]; rw [hpParamK_eq, ← Nat.pow_add]; congr 1; omega
    have h79 : (L + 3) + 2 + (49 * L + 1) + 29 * L ≤ 90 * L := by omega
    calc 2 ^ (L + 3) * (4 * m * 2 ^ (29 * L))
        = 2 ^ (L + 3) * 2 ^ 2 * m * 2 ^ (29 * L) := by rw [h4_le]; ring
      _ ≤ 2 ^ (L + 3) * 2 ^ 2 * 2 ^ (49 * L + 1) * 2 ^ (29 * L) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm_le)
      _ = 2 ^ ((L + 3) + 2 + (49 * L + 1) + 29 * L) := by
          rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
      _ ≤ 2 ^ (90 * L) := Nat.pow_le_pow_right (by omega) h79
      _ = 2 ^ k * 2 ^ (42 * L) := hk_eq.symm
  have hfinal : (2 ^ (L + 3) * (hpBadB0 n₀ \ hpBadA n₀).card) * (2 ^ n₀ * (2 ^ k * 2 ^ (42 * L))) ≤
      Fintype.card (KCNF (n₀ + n₀) k m) * (2 ^ n₀ * (2 ^ k * 2 ^ (42 * L))) := by
    calc (2 ^ (L + 3) * (hpBadB0 n₀ \ hpBadA n₀).card) * (2 ^ n₀ * (2 ^ k * 2 ^ (42 * L)))
        = 2 ^ (L + 3) * ((hpBadB0 n₀ \ hpBadA n₀).card * 2 ^ n₀) * (2 ^ k * 2 ^ (42 * L)) := by
          ring
      _ ≤ 2 ^ (L + 3) * (4 * ∑ F : KCNF (n₀ + n₀) k m, falsCount F) * (2 ^ k * 2 ^ (42 * L)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmkv)
      _ = 2 ^ (L + 3) * 4 * ((∑ F : KCNF (n₀ + n₀) k m, falsCount F) * (2 ^ k * 2 ^ (42 * L))) := by
          ring
      _ ≤ 2 ^ (L + 3) * 4 * (m * 2 ^ (29 * L) * Fintype.card (KCNF (n₀ + n₀) k m) * 2 ^ n₀) :=
          Nat.mul_le_mul_left _ hsum_fals
      _ = (2 ^ (L + 3) * (4 * m * 2 ^ (29 * L))) * (2 ^ n₀ * Fintype.card (KCNF (n₀ + n₀) k m)) := by
          ring
      _ ≤ (2 ^ k * 2 ^ (42 * L)) * (2 ^ n₀ * Fintype.card (KCNF (n₀ + n₀) k m)) :=
          Nat.mul_le_mul_right _ hcoef
      _ = Fintype.card (KCNF (n₀ + n₀) k m) * (2 ^ n₀ * (2 ^ k * 2 ^ (42 * L))) := by ring
  exact Nat.le_of_mul_le_mul_right hfinal (Nat.mul_pos (Nat.pow_pos (by omega))
    (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))))

/-- Variable-swap involution exchanging `X₀` (`< n₀`) and `X₁` (`≥ n₀`) coordinates. -/
def hpSwapVar (n₀ : Nat) (v : Fin (n₀ + n₀)) : Fin (n₀ + n₀) :=
  if h : v.val < n₀ then ⟨n₀ + v.val, by omega⟩ else ⟨v.val - n₀, by omega⟩

/-- `hpSwapVar n₀` is an involution. -/
theorem hpSwapVar_invol (n₀ : Nat) (v : Fin (n₀ + n₀)) :
    hpSwapVar n₀ (hpSwapVar n₀ v) = v := by
  dsimp only [hpSwapVar]
  split_ifs with h1 h2 h3
  · exfalso; dsimp at h2; omega
  · apply Fin.ext; dsimp; omega
  · apply Fin.ext; dsimp; omega
  · exfalso; dsimp at h3; have := v.isLt; omega

/-- Lift `hpSwapVar` to `Lit (n₀ + n₀)`. -/
def hpSwapLit (n₀ : Nat) (l : Lit (n₀ + n₀)) : Lit (n₀ + n₀) :=
  ⟨hpSwapVar n₀ l.var, l.sign⟩

/-- Lift `hpSwapLit` to `KClause (n₀ + n₀) k`. -/
def hpSwapKClause {n₀ k : Nat} (c : KClause (n₀ + n₀) k) : KClause (n₀ + n₀) k :=
  fun i => hpSwapLit n₀ (c i)

/-- Lift `hpSwapKClause` to an involution equivalence on `KCNF (n₀ + n₀) k m`. -/
def hpSwapKCNFEquiv (n₀ k m : Nat) : Equiv.Perm (KCNF (n₀ + n₀) k m) where
  toFun F j := hpSwapKClause (F j)
  invFun F j := hpSwapKClause (F j)
  left_inv F := by
    funext j i
    dsimp only [hpSwapKClause, hpSwapLit]
    cases h : F j i with
    | mk v s => simp [hpSwapVar_invol]
  right_inv F := by
    funext j i
    dsimp only [hpSwapKClause, hpSwapLit]
    cases h : F j i with
    | mk v s => simp [hpSwapVar_invol]

/-- Swapping `X₀` and `X₁` maps `kClauseVars0` to `kClauseVars1`. -/
theorem kClauseVars0_swap {n₀ k : Nat} (c : KClause (n₀ + n₀) k) :
    kClauseVars0 (hpSwapKClause c) = kClauseVars1 c := by
  classical
  ext v
  simp only [mem_kClauseVars0_iff, mem_kClauseVars1_iff, hpSwapKClause, hpSwapLit, hpSwapVar]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    by_cases hlt : (c i).var.val < n₀
    · simp only [hlt, ↓reduceDIte] at hi
      omega
    · simp only [hlt, ↓reduceDIte] at hi
      have h1 := Nat.le_of_not_lt hlt
      omega
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    have hnot : ¬ (c i).var.val < n₀ := by omega
    simp only [hnot, ↓reduceDIte]
    omega

/-- Swapping `X₀` and `X₁` maps `kClauseVars1` to `kClauseVars0`. -/
theorem kClauseVars1_swap {n₀ k : Nat} (c : KClause (n₀ + n₀) k) :
    kClauseVars1 (hpSwapKClause c) = kClauseVars0 c := by
  classical
  ext v
  simp only [mem_kClauseVars1_iff, mem_kClauseVars0_iff, hpSwapKClause, hpSwapLit, hpSwapVar]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    by_cases hlt : (c i).var.val < n₀
    · simp only [hlt, ↓reduceDIte] at hi
      omega
    · simp only [hlt, ↓reduceDIte] at hi
      have := (c i).var.isLt
      omega
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    have hlt : (c i).var.val < n₀ := by rw [hi]; exact v.isLt
    simp only [hlt, ↓reduceDIte]
    omega

/-- Swapping exchanges `clausePart0` and `clausePart1` on `(hpSwapKClause c).toClause`. -/
theorem clausePart0_swap_eq_clausePart1 {n₀ k : Nat} (c : KClause (n₀ + n₀) k) :
    clausePart0 (hpSwapKClause c).toClause = clausePart1 c.toClause := by
  have hgen : ∀ l : List (Lit (n₀ + n₀)),
      clausePart0 (l.map (hpSwapLit n₀)) = clausePart1 l := by
    intro l
    induction l with
    | nil => rfl
    | cons a as ih =>
        simp only [List.map_cons, hpSwapLit, hpSwapVar]
        by_cases ha : a.var.val < n₀
        · have hnot : ¬ ((⟨n₀ + a.var.val, by omega⟩ : Fin (n₀ + n₀)).val < n₀) := by
            dsimp; omega
          simp only [ha, ↓reduceDIte, clausePart0, clausePart1, hnot, ih]
        · have hlt : (⟨a.var.val - n₀, by have := a.var.isLt; omega⟩ : Fin (n₀ + n₀)).val < n₀ := by
            dsimp; have := a.var.isLt; omega
          simp only [ha, ↓reduceDIte, clausePart0, clausePart1, hlt, ih]
  change clausePart0 (List.map (hpSwapLit n₀ ∘ c) (List.finRange k)) =
    clausePart1 (List.map c (List.finRange k))
  rw [← List.map_map]
  exact hgen (List.map c (List.finRange k))

/-- Symmetry corollary: `hpBadB1 n₀ \ hpBadA n₀` has the exact same bound as `hpBadB0 n₀ \ hpBadA n₀`. -/
theorem card_hpBadB1_diff_le {n₀ : Nat} (hln : 112 ≤ Nat.log2 n₀) :
    2 ^ (hpParamL n₀ + 3) * (hpBadB1 n₀ \ hpBadA n₀).card ≤
      Fintype.card (KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)) := by
  classical
  have hcard_eq : (hpBadB1 n₀ \ hpBadA n₀).card = (hpBadB0 n₀ \ hpBadA n₀).card := by
    refine Finset.card_bij (fun F _ => hpSwapKCNFEquiv n₀ (hpParamK n₀) (hpParamM n₀) F) ?_ ?_ ?_
    · intro F hF
      have hF' := mem_sdiff_kcnf.mp hF
      have hB1 := mem_hpBadB1_iff.mp hF'.1
      have hA : hpEventA F := by
        by_contra hnot
        exact hF'.2 (mem_hpBadA_iff.mpr hnot)
      have hG_eq : ∀ α : Assignment n₀,
          hpGamma0 (hpSwapKCNFEquiv n₀ (hpParamK n₀) (hpParamM n₀) F) α ↔ hpGamma1 F α := by
        intro α
        simp only [hpGamma0, hpGamma1, hpSwapKCNFEquiv, Equiv.coe_fn_mk, isBad0KClause, isBad1KClause,
          kClauseVars1_swap, clausePart0_swap_eq_clausePart1]
      refine mem_sdiff_kcnf.mpr ⟨mem_hpBadB0_iff.mpr fun hle => ?_,
        fun hbadA => ?_⟩
      · apply hB1
        have heq_f : hpBad1Assigns F =
            hpBad0Assigns (hpSwapKCNFEquiv n₀ (hpParamK n₀) (hpParamM n₀) F) := by
          ext α
          rw [mem_hpBad1Assigns_iff, mem_hpBad0Assigns_iff, hG_eq α]
        rw [heq_f]; exact hle
      · have hnotA := mem_hpBadA_iff.mp hbadA
        apply hnotA
        intro j
        have hAj := hA j
        dsimp only [hpSwapKCNFEquiv, Equiv.coe_fn_mk, hpNoManyCollisions] at hAj ⊢
        rw [kClauseVars0_swap, kClauseVars1_swap]; omega
    · intro F₁ _ F₂ _ heq
      exact (hpSwapKCNFEquiv n₀ (hpParamK n₀) (hpParamM n₀)).injective heq
    · intro F' hF'
      have hF'_mem := mem_sdiff_kcnf.mp hF'
      let F := (hpSwapKCNFEquiv n₀ (hpParamK n₀) (hpParamM n₀)).symm F'
      have hFF' : hpSwapKCNFEquiv n₀ (hpParamK n₀) (hpParamM n₀) F = F' :=
        (hpSwapKCNFEquiv n₀ (hpParamK n₀) (hpParamM n₀)).apply_symm_apply F'
      refine ⟨F, mem_sdiff_kcnf.mpr ⟨mem_hpBadB1_iff.mpr fun hle => ?_,
        fun hbadA => ?_⟩, hFF'⟩
      · have hB0 := mem_hpBadB0_iff.mp hF'_mem.1
        have hG_eq : ∀ α : Assignment n₀, hpGamma0 F' α ↔ hpGamma1 F α := by
          intro α
          rw [← hFF']
          simp only [hpGamma0, hpGamma1, hpSwapKCNFEquiv, Equiv.coe_fn_mk, isBad0KClause,
            isBad1KClause, kClauseVars1_swap, clausePart0_swap_eq_clausePart1]
        apply hB0
        have heq_f : hpBad0Assigns F' = hpBad1Assigns F := by
          ext α
          rw [mem_hpBad0Assigns_iff, mem_hpBad1Assigns_iff, hG_eq α]
        rw [heq_f]; exact hle
      · have hA' : hpEventA F' := by
          by_contra hnot
          exact hF'_mem.2 (mem_hpBadA_iff.mpr hnot)
        have hnotA := mem_hpBadA_iff.mp hbadA
        apply hnotA
        intro j
        have hAj := hA' j
        have hsymm : F j = hpSwapKClause (F' j) := rfl
        dsimp only [hpNoManyCollisions] at hAj ⊢
        rw [hsymm, kClauseVars0_swap, kClauseVars1_swap]; omega
  rw [hcard_eq]
  exact card_hpBadB0_diff_le hln

/-! ### Typical Event C: Sublinear Expansion of Balanced Clauses -/

/-- `X₀`-expansion predicate up to size `p`: every `J` of `≤ p` balanced clauses jointly spans
at least `w0 * J.card` distinct `X₀`-variables. -/
def hpExpands0 {n₀ k m : Nat} (w0 p : Nat) (F : KCNF (n₀ + n₀) k m) : Prop :=
  ∀ J : Finset (Fin m), J.card ≤ p → (∀ j ∈ J, isBalancedKClause n₀ k (F j) = true) →
    w0 * J.card ≤ (J.biUnion (fun j => kClauseVars0 (F j))).card

/-- `X₁`-expansion predicate up to size `p`: symmetric `X₁`-variable expansion. -/
def hpExpands1 {n₀ k m : Nat} (w1 p : Nat) (F : KCNF (n₀ + n₀) k m) : Prop :=
  ∀ J : Finset (Fin m), J.card ≤ p → (∀ j ∈ J, isBalancedKClause n₀ k (F j) = true) →
    w1 * J.card ≤ (J.biUnion (fun j => kClauseVars1 (F j))).card

/-- Event `C₀`: balanced formulas violating `hpExpands0 (2 * hpParamL n₀) (hpParamP n₀)`. -/
noncomputable def hpBadC0 (n₀ : Nat) :
    Finset (KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)) :=
  @Finset.filter _ (fun F => ¬ hpExpands0 (2 * hpParamL n₀) (hpParamP n₀) F)
    (Classical.decPred _) Finset.univ

private theorem mem_hpBadC0_iff {n₀ : Nat} {F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)} :
    F ∈ hpBadC0 n₀ ↔ ¬ hpExpands0 (2 * hpParamL n₀) (hpParamP n₀) F :=
  mem_univ_filter_classical_iff _ F

/-- Event `C₁`: balanced formulas violating `hpExpands1 (2 * hpParamL n₀) (hpParamP n₀)`. -/
noncomputable def hpBadC1 (n₀ : Nat) :
    Finset (KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)) :=
  @Finset.filter _ (fun F => ¬ hpExpands1 (2 * hpParamL n₀) (hpParamP n₀) F)
    (Classical.decPred _) Finset.univ

private theorem mem_hpBadC1_iff {n₀ : Nat} {F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)} :
    F ∈ hpBadC1 n₀ ↔ ¬ hpExpands1 (2 * hpParamL n₀) (hpParamP n₀) F :=
  mem_univ_filter_classical_iff _ F

private theorem exists_superset_card_eq {α : Type*} [DecidableEq α] [Fintype α] :
    ∀ {w : Nat} (S : Finset α), S.card ≤ w → w ≤ Fintype.card α →
      ∃ W : Finset α, S ⊆ W ∧ W.card = w := by
  intro w S hSw hwn
  let diff : Finset α := Finset.univ \ S
  have hdiff_card : diff.card = Fintype.card α - S.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hneed : w - S.card ≤ diff.card := by omega
  obtain ⟨T, hTd, hTc⟩ := exists_subset_card_eq_of_le diff hneed
  refine ⟨S ∪ T, Finset.subset_union_left, ?_⟩
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro x hx hxT
    exact (Finset.mem_sdiff.mp (hTd hxT)).2 hx
  rw [Finset.card_union_of_disjoint hdisj, hTc]
  omega

/-- Counting bound for Event `C₀`:
`2 ^ (hpParamL n₀ + 3) * (hpBadC0 n₀).card ≤ Fintype.card (KCNF _ _ _)`. -/
theorem card_hpBadC0_le {n₀ : Nat} (hln : 112 ≤ Nat.log2 n₀) :
    2 ^ (hpParamL n₀ + 3) * (hpBadC0 n₀).card ≤
      Fintype.card (KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)) := by
  classical
  obtain ⟨hn1, hL, _, _, hm_le, hq, ht8, _, h4L⟩ := hpParam_basic_bounds hln
  let L := hpParamL n₀
  let k := hpParamK n₀
  let k₀ := hpParamK0 n₀
  let m := hpParamM n₀
  let t := hpParamT n₀
  let p := hpParamP n₀
  have hp_pos : 1 ≤ p := by
    dsimp only [p]; rw [hpParamP_eq, hpParamT_eq]
    exact Nat.mul_pos (by omega) (Nat.one_le_pow (Nat.log2 n₀ / 8) 2 (by omega))
  let badPred (s : Nat) (F : KCNF (n₀ + n₀) k m) : Prop :=
    ∃ J : Finset (Fin m),
      J.card = s ∧ (∀ j ∈ J, isBalancedKClause n₀ k (F j) = true) ∧
      (J.biUnion (fun j => kClauseVars0 (F j))).card < 2 * L * s
  let badSlice (s : Nat) : Finset (KCNF (n₀ + n₀) k m) :=
    @Finset.filter _ (badPred s) (Classical.decPred _) Finset.univ
  have hsub_slice : hpBadC0 n₀ ⊆ (Finset.Icc 2 p).biUnion badSlice := by
    intro F hF
    have hnot := mem_hpBadC0_iff.mp hF
    dsimp only [hpExpands0] at hnot
    push Not at hnot
    obtain ⟨J, hJp, hJbal, hlt⟩ := hnot
    have h2J : 2 ≤ J.card := by
      by_contra hlt2
      have h01 : J.card = 0 ∨ J.card = 1 := by omega
      rcases h01 with h0 | h1
      · rw [h0, Nat.mul_zero] at hlt; omega
      · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp h1
        have hbal := hJbal j₀ (hj₀ ▸ Finset.mem_singleton_self _)
        dsimp only [isBalancedKClause] at hbal
        have hk0_le := (of_decide_eq_true hbal).1
        have hk0_eq : k₀ = 4 * L := hpParamK0_eq n₀
        have hsub_v : kClauseVars0 (F j₀) ⊆ J.biUnion (fun j => kClauseVars0 (F j)) :=
          Finset.subset_biUnion_of_mem (fun j => kClauseVars0 (F j))
            (hj₀ ▸ Finset.mem_singleton_self _)
        have hcv := Finset.card_le_card hsub_v
        rw [h1] at hlt
        omega
    exact Finset.mem_biUnion.mpr ⟨J.card, Finset.mem_Icc.mpr ⟨h2J, hJp⟩,
      (mem_univ_filter_classical_iff _ F).mpr ⟨J, rfl, hJbal, hlt⟩⟩
  have hslice_bound : ∀ s ∈ Finset.Icc 2 p,
      2 ^ (L + 3) * p * (badSlice s).card ≤ Fintype.card (KCNF (n₀ + n₀) k m) := by
    intro s hs
    have hs2 : 2 ≤ s := (Finset.mem_Icc.mp hs).1
    have hsp : s ≤ p := (Finset.mem_Icc.mp hs).2
    have hsp' : s ≤ 2 * t := by simpa [p, t, hpParamP_eq] using hsp
    let w := 2 * L * s
    have hw_le_t2 : w ≤ t * t := by
      dsimp only [w]
      calc 2 * L * s ≤ 2 * L * (2 * t) := Nat.mul_le_mul_left _ hsp'
        _ = (4 * L) * t := by ring
        _ ≤ t * t := Nat.mul_le_mul_right _ h4L
    have ht_eq_t2 : t * t = t ^ 2 := (Nat.pow_two t).symm
    have ht2_le_n0 : t * t ≤ n₀ := by
      have ht_ge1 : 1 ≤ t := by dsimp only [t]; rw [hpParamT_eq]; exact Nat.one_le_pow _ 2 (by omega)
      calc t * t = t ^ 2 := ht_eq_t2
        _ ≤ t ^ 8 := Nat.pow_le_pow_right ht_ge1 (by omega)
        _ ≤ n₀ := ht8
    have hw_le_n0 : w ≤ n₀ := Nat.le_trans hw_le_t2 ht2_le_n0
    have h2w_eq : 2 * w = k₀ * s := by dsimp only [w, k₀]; rw [hpParamK0_eq]; ring
    have hm_pos : 1 ≤ m := by
      dsimp only [m]; rw [hpParamM_eq]
      exact Nat.mul_pos (Nat.mul_pos (by omega) hn1) (Nat.pow_pos (by omega))
    have h2w_le_km : 2 * w ≤ m * k := by
      calc 2 * w ≤ 2 * n₀ := Nat.mul_le_mul_left 2 hw_le_n0
        _ ≤ 4 * n₀ * 2 ^ k := by
          have hk1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
          nlinarith
        _ = m := (hpParamM_eq n₀).symm
        _ ≤ m * k := Nat.le_mul_of_pos_right m (by dsimp only [k]; rw [hpParamK_eq]; omega)
    let boxPred (W : Finset (Fin n₀)) (P : Finset (Fin m × Fin k))
        (F : KCNF (n₀ + n₀) k m) : Prop :=
      ∀ q ∈ P, ∃ h : (F q.1 q.2).var.val < n₀, ⟨(F q.1 q.2).var.val, h⟩ ∈ W
    let box (W : Finset (Fin n₀)) (P : Finset (Fin m × Fin k)) : Finset (KCNF (n₀ + n₀) k m) :=
      @Finset.filter _ (boxPred W P) (Classical.decPred _) Finset.univ
    let powJ : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard s
    let powW : Finset (Finset (Fin n₀)) := (Finset.univ : Finset (Fin n₀)).powersetCard w
    let powK0 : Finset (Finset (Fin k)) := (Finset.univ : Finset (Fin k)).powersetCard k₀
    let TFam (J : Finset (Fin m)) : Finset (↥J → Finset (Fin k)) :=
      Fintype.piFinset (fun _ : ↥J => powK0)
    let pairsOf (J : Finset (Fin m)) (T : ↥J → Finset (Fin k)) : Finset (Fin m × Fin k) :=
      J.attach.biUnion fun j => (T j).image fun i => (j.1, i)
    have hpairs_card : ∀ J ∈ powJ, ∀ T ∈ TFam J, (pairsOf J T).card = 2 * w := by
      intro J hJ T hT
      have hJcard : J.card = s := (Finset.mem_powersetCard.mp hJ).2
      have hTmem := Fintype.mem_piFinset.mp hT
      have hdisj : Set.PairwiseDisjoint (J.attach : Set (↥J))
          (fun j => (T j).image fun i => (j.1, i)) := by
        intro j₁ _ j₂ _ hne
        exact Finset.disjoint_left.mpr fun q hq₁ hq₂ => by
          obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hq₁
          obtain ⟨i₂, _, heq⟩ := Finset.mem_image.mp hq₂
          exact hne (Subtype.ext (congrArg Prod.fst heq).symm)
      rw [show pairsOf J T = J.attach.biUnion (fun j => (T j).image fun i => (j.1, i)) from rfl,
        Finset.card_biUnion hdisj]
      have hfib : ∀ j ∈ J.attach, ((T j).image fun i : Fin k => (j.1, i)).card = k₀ := by
        intro j _
        rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
        exact (Finset.mem_powersetCard.mp (hTmem j)).2
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_attach, hJcard,
        nsmul_eq_mul, Nat.cast_id]
      dsimp only [k₀, w]; rw [hpParamK0_eq]; ring
    have hbox_card : ∀ (W : Finset (Fin n₀)) (P : Finset (Fin m × Fin k)),
        W.card = w → P.card = 2 * w →
        (box W P).card ≤ (2 * w) ^ (2 * w) * (4 * n₀) ^ (m * k - 2 * w) := by
      intro W P hWcard hPcard
      let rest : Finset (Fin m × Fin k) := Finset.univ \ P
      have hrest_card : rest.card = m * k - 2 * w := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
          Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hPcard]
      let target :=
        (Fintype.piFinset (fun _ : ↥P => W ×ˢ (Finset.univ : Finset Bool))) ×ˢ
          (Fintype.piFinset (fun _ : ↥rest => (Finset.univ : Finset (Lit (n₀ + n₀)))))
      let enc (F : KCNF (n₀ + n₀) k m) : (↥P → Fin n₀ × Bool) × (↥rest → Lit (n₀ + n₀)) :=
        if hF : F ∈ box W P then
          (fun q =>
            let hbox := (mem_univ_filter_classical_iff _ F).mp hF
            let ex := hbox q.1 q.2
            (⟨(F q.1.1 q.1.2).var.val, ex.choose⟩, (F q.1.1 q.1.2).sign),
           fun q => F q.1.1 q.1.2)
        else
          (fun _ => (⟨0, hn1⟩, true), fun _ => ⟨⟨0, by omega⟩, true⟩)
      have hinj : Set.InjOn enc (box W P) := by
        intro F₁ hF₁ F₂ hF₂ heq
        have hF₁' : F₁ ∈ box W P := hF₁
        have hF₂' : F₂ ∈ box W P := hF₂
        dsimp only [enc] at heq
        simp only [hF₁', hF₂', ↓reduceDIte] at heq
        have hp := congrArg Prod.fst heq
        have hr := congrArg Prod.snd heq
        funext j i
        by_cases hq : (j, i) ∈ P
        · have hpair := congrFun hp ⟨(j, i), hq⟩
          dsimp only at hpair
          have hval : (F₁ j i).var.val = (F₂ j i).var.val := by
            have hfst := congrArg Prod.fst hpair
            dsimp only at hfst
            exact congrArg (Fin.val : Fin n₀ → Nat) hfst
          have hsign : (F₁ j i).sign = (F₂ j i).sign := congrArg Prod.snd hpair
          cases h1 : F₁ j i with
          | mk v₁ s₁ =>
            cases h2 : F₂ j i with
            | mk v₂ s₂ =>
              have hv : v₁ = v₂ := Fin.ext (by simpa [h1, h2] using hval)
              have hs : s₁ = s₂ := by simpa [h1, h2] using hsign
              subst hv; subst hs; rfl
        · exact congrFun hr ⟨(j, i), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hq⟩⟩
      have himg : (box W P).image enc ⊆ target := by
        intro y hy
        obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hy
        dsimp only [enc]; simp only [hF, ↓reduceDIte]
        refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun q => ?_,
          Fintype.mem_piFinset.mpr fun _ => Finset.mem_univ _⟩
        have hbox := (mem_univ_filter_classical_iff _ F).mp hF
        exact Finset.mem_product.mpr ⟨(hbox q.1 q.2).choose_spec, Finset.mem_univ _⟩
      calc (box W P).card = ((box W P).image enc).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ target.card := Finset.card_le_card himg
        _ = (Fintype.piFinset (fun _ : ↥P => W ×ˢ (Finset.univ : Finset Bool))).card *
              (Fintype.piFinset (fun _ : ↥rest => (Finset.univ : Finset (Lit (n₀ + n₀))))).card :=
            Finset.card_product _ _
        _ = (W.card * 2) ^ P.card * (2 * (n₀ + n₀)) ^ rest.card := by
            simp only [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
              Finset.card_product, Fintype.card_bool, card_lit]
        _ = (2 * w) ^ (2 * w) * (4 * n₀) ^ (m * k - 2 * w) := by
            rw [hWcard, hPcard, hrest_card]
            have h1 : w * 2 = 2 * w := by ring
            have h2 : 2 * (n₀ + n₀) = 4 * n₀ := by ring
            rw [h1, h2]
    let coverSet : Finset (KCNF (n₀ + n₀) k m) :=
      powJ.biUnion fun J => powW.biUnion fun W => (TFam J).biUnion fun T => box W (pairsOf J T)
    have hcover : badSlice s ⊆ coverSet := by
      intro F hF
      have hF' := (mem_univ_filter_classical_iff _ F).mp hF
      obtain ⟨J, hJcard, hJbal, hWlt⟩ := hF'
      let W0 := J.biUnion (fun j => kClauseVars0 (F j))
      obtain ⟨W, hW0W, hWcard⟩ :=
        exists_superset_card_eq W0 (Nat.le_of_lt hWlt) (by rw [Fintype.card_fin]; exact hw_le_n0)
      have hTj : ∀ j ∈ J, ∃ Tj : Finset (Fin k),
          Tj.card = k₀ ∧ ∀ i ∈ Tj, ∃ h : (F j i).var.val < n₀, ⟨(F j i).var.val, h⟩ ∈ W := by
        intro j hj
        have hbal := hJbal j hj
        dsimp only [isBalancedKClause] at hbal
        have hk0_le : k₀ ≤ (kClauseVars0 (F j)).card := (of_decide_eq_true hbal).1
        obtain ⟨Vj, hVj_sub, hVj_card⟩ := exists_subset_card_eq_of_le (kClauseVars0 (F j)) hk0_le
        have hVpos : ∀ v : Fin n₀, v ∈ Vj → ∃ i : Fin k, (F j i).var.val = v.val :=
          fun v hv => (mem_kClauseVars0_iff (F j) v).mp (hVj_sub hv)
        let pick : Fin n₀ → Fin k := fun v =>
          if hv : v ∈ Vj then (hVpos v hv).choose else ⟨0, by dsimp only [k]; rw [hpParamK_eq]; omega⟩
        have hinj_p : Set.InjOn pick Vj := by
          intro v₁ hv₁ v₂ hv₂ heq
          have hv₁' : v₁ ∈ Vj := Finset.mem_coe.mp hv₁
          have hv₂' : v₂ ∈ Vj := Finset.mem_coe.mp hv₂
          dsimp only [pick] at heq
          simp only [hv₁', hv₂', ↓reduceDIte] at heq
          have h1 := (hVpos v₁ hv₁').choose_spec
          have h2 := (hVpos v₂ hv₂').choose_spec
          exact Fin.ext (by rw [← h1, ← h2, heq])
        refine ⟨Vj.image pick, ?_, fun i hi => ?_⟩
        · rw [Finset.card_image_of_injOn hinj_p, hVj_card]
        · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
          dsimp only [pick]; simp only [hv, ↓reduceDIte]
          have hspec := (hVpos v hv).choose_spec
          have hlt : (F j (hVpos v hv).choose).var.val < n₀ := by rw [hspec]; exact v.isLt
          have hvW : ⟨(F j (hVpos v hv).choose).var.val, hlt⟩ ∈ W := by
            have hv_eq : (⟨(F j (hVpos v hv).choose).var.val, hlt⟩ : Fin n₀) = v := Fin.ext hspec
            rw [hv_eq]
            exact hW0W (Finset.mem_biUnion.mpr ⟨j, hj, hVj_sub hv⟩)
          exact ⟨hlt, hvW⟩
      let T : ↥J → Finset (Fin k) := fun j => (hTj j.1 j.2).choose
      have hT_mem : T ∈ TFam J := by
        refine Fintype.mem_piFinset.mpr fun j => Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, (hTj j.1 j.2).choose_spec.1⟩
      have hF_box : F ∈ box W (pairsOf J T) := by
        refine (mem_univ_filter_classical_iff _ F).mpr fun q hq => ?_
        obtain ⟨j, _, hqi⟩ := Finset.mem_biUnion.mp hq
        obtain ⟨i, hiT, rfl⟩ := Finset.mem_image.mp hqi
        exact (hTj j.1 j.2).choose_spec.2 i hiT
      exact Finset.mem_biUnion.mpr ⟨J, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hJcard⟩,
        Finset.mem_biUnion.mpr ⟨W, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hWcard⟩,
          Finset.mem_biUnion.mpr ⟨T, hT_mem, hF_box⟩⟩⟩
    have hpowJ_le : powJ.card ≤ 2 ^ ((49 * L + 1) * s) := by
      rw [show powJ = (Finset.univ : Finset (Fin m)).powersetCard s from rfl,
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      calc m.choose s = m.descFactorial s / s.factorial := Nat.choose_eq_descFactorial_div_factorial m s
        _ ≤ m.descFactorial s := Nat.div_le_self _ _
        _ ≤ m ^ s := Nat.descFactorial_le_pow m s
        _ ≤ (2 ^ (49 * L + 1)) ^ s := Nat.pow_le_pow_left hm_le s
        _ = 2 ^ ((49 * L + 1) * s) := (Nat.pow_mul 2 _ s).symm
    have hpowW_le : powW.card ≤ n₀ ^ w := by
      rw [show powW = (Finset.univ : Finset (Fin n₀)).powersetCard w from rfl,
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      calc n₀.choose w = n₀.descFactorial w / w.factorial := Nat.choose_eq_descFactorial_div_factorial n₀ w
        _ ≤ n₀.descFactorial w := Nat.div_le_self _ _
        _ ≤ n₀ ^ w := Nat.descFactorial_le_pow n₀ w
    have hTFam_le : ∀ J ∈ powJ, (TFam J).card ≤ 2 ^ (48 * L * s) := by
      intro J hJ
      have hJcard : J.card = s := (Finset.mem_powersetCard.mp hJ).2
      rw [show TFam J = Fintype.piFinset (fun _ : ↥J => powK0) from rfl,
        Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hJcard,
        show powK0 = (Finset.univ : Finset (Fin k)).powersetCard k₀ from rfl,
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      calc (k.choose k₀) ^ s ≤ (2 ^ k) ^ s := Nat.pow_le_pow_left (nat_choose_le_two_pow k k₀) s
        _ = 2 ^ (48 * L * s) := by
            rw [← Nat.pow_mul]
            have : k * s = 48 * L * s := by dsimp only [k]; rw [hpParamK_eq]
            rw [this]
    have hslice_le : (badSlice s).card ≤
        2 ^ ((49 * L + 1) * s) * n₀ ^ w * 2 ^ (48 * L * s) *
          ((2 * w) ^ (2 * w) * (4 * n₀) ^ (m * k - 2 * w)) := by
      have h1 : (badSlice s).card ≤ coverSet.card := Finset.card_le_card hcover
      have h2 : coverSet.card ≤
          ∑ J ∈ powJ, ∑ W ∈ powW, ∑ T ∈ TFam J, (box W (pairsOf J T)).card := by
        calc coverSet.card
            ≤ ∑ J ∈ powJ, (powW.biUnion fun W => (TFam J).biUnion fun T =>
                box W (pairsOf J T)).card := Finset.card_biUnion_le
          _ ≤ ∑ J ∈ powJ, ∑ W ∈ powW, ((TFam J).biUnion fun T =>
                box W (pairsOf J T)).card :=
              Finset.sum_le_sum fun J _ => Finset.card_biUnion_le
          _ ≤ ∑ J ∈ powJ, ∑ W ∈ powW, ∑ T ∈ TFam J, (box W (pairsOf J T)).card :=
              Finset.sum_le_sum fun J _ => Finset.sum_le_sum fun W _ => Finset.card_biUnion_le
      have h3 : ∑ J ∈ powJ, ∑ W ∈ powW, ∑ T ∈ TFam J, (box W (pairsOf J T)).card ≤
          ∑ J ∈ powJ, ∑ _W ∈ powW, ∑ _T ∈ TFam J,
            ((2 * w) ^ (2 * w) * (4 * n₀) ^ (m * k - 2 * w)) := by
        refine Finset.sum_le_sum fun J hJ => Finset.sum_le_sum fun W hW => Finset.sum_le_sum fun T hT => ?_
        exact hbox_card W (pairsOf J T) (Finset.mem_powersetCard.mp hW).2 (hpairs_card J hJ T hT)
      have h4 : (∑ J ∈ powJ, ∑ _W ∈ powW, ∑ _T ∈ TFam J,
            ((2 * w) ^ (2 * w) * (4 * n₀) ^ (m * k - 2 * w))) ≤
          powJ.card * (powW.card * (2 ^ (48 * L * s) *
            ((2 * w) ^ (2 * w) * (4 * n₀) ^ (m * k - 2 * w)))) := by
        simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
        calc ∑ J ∈ powJ, powW.card * ((TFam J).card * ((2 * w) ^ (2 * w) * (4 * n₀) ^ (m * k - 2 * w)))
            ≤ ∑ _J ∈ powJ, powW.card * (2 ^ (48 * L * s) *
                ((2 * w) ^ (2 * w) * (4 * n₀) ^ (m * k - 2 * w))) := by
              refine Finset.sum_le_sum fun J hJ => Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hTFam_le J hJ))
          _ = powJ.card * (powW.card * (2 ^ (48 * L * s) *
                ((2 * w) ^ (2 * w) * (4 * n₀) ^ (m * k - 2 * w)))) := by
              rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
      calc (badSlice s).card
          ≤ powJ.card * (powW.card * (2 ^ (48 * L * s) *
              ((2 * w) ^ (2 * w) * (4 * n₀) ^ (m * k - 2 * w)))) :=
            Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h3 h4))
        _ ≤ 2 ^ ((49 * L + 1) * s) * (n₀ ^ w * (2 ^ (48 * L * s) *
              ((2 * w) ^ (2 * w) * (4 * n₀) ^ (m * k - 2 * w)))) :=
            Nat.mul_le_mul hpowJ_le (Nat.mul_le_mul_right _ hpowW_le)
        _ = 2 ^ ((49 * L + 1) * s) * n₀ ^ w * 2 ^ (48 * L * s) *
              ((2 * w) ^ (2 * w) * (4 * n₀) ^ (m * k - 2 * w)) := by ring
    have h2w_le_t2 : 2 * w ≤ t * t := by
      have h8L : 8 * L ≤ t := by
        obtain ⟨_, _, _, _, _, _, _, h50L, _⟩ := hpParam_basic_bounds hln
        dsimp only [t]; omega
      calc 2 * w = 4 * L * s := by dsimp only [w]; ring
        _ ≤ 4 * L * (2 * t) := Nat.mul_le_mul_left _ hsp'
        _ = (8 * L) * t := by ring
        _ ≤ t * t := Nat.mul_le_mul_right _ h8L
    have hw_pow_le : (2 * w) ^ (2 * w) ≤ (t ^ 4) ^ w := by
      calc (2 * w) ^ (2 * w) ≤ (t * t) ^ (2 * w) := Nat.pow_le_pow_left h2w_le_t2 _
        _ = (t ^ 2) ^ (2 * w) := by rw [Nat.pow_two]
        _ = t ^ (2 * (2 * w)) := (Nat.pow_mul t 2 (2 * w)).symm
        _ = t ^ (4 * w) := by congr 1; ring
        _ = (t ^ 4) ^ w := Nat.pow_mul t 4 w
    have ht4_sq_le : (t ^ 4) ^ w * (t ^ 4) ^ w ≤ n₀ ^ w := by
      rw [← Nat.mul_pow, ← Nat.pow_add, show 4 + 4 = 8 from rfl]
      exact Nat.pow_le_pow_left ht8 w
    let q := Nat.log2 n₀ / 8
    have hp_le : p ≤ 2 ^ L := by
      dsimp only [p, t, L]; rw [hpParamP_eq, hpParamT_eq, hpParamL_eq]
      rw [show 2 * 2 ^ q = 2 ^ (q + 1) from by rw [Nat.pow_succ]; ring]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hpre_le : 2 ^ (L + 3) * p * 2 ^ ((49 * L + 1) * s) * 2 ^ (48 * L * s) ≤
        2 ^ (4 * w) * (t ^ 4) ^ w := by
      have hexp1 : 2 ^ (L + 3) * p ≤ 2 ^ (2 * L * s) := by
        calc 2 ^ (L + 3) * p ≤ 2 ^ (L + 3) * 2 ^ L := Nat.mul_le_mul_left _ hp_le
          _ = 2 ^ (2 * L + 3) := (Nat.pow_add 2 (L + 3) L).symm.trans (by congr 1; omega)
          _ ≤ 2 ^ (2 * L * s) := Nat.pow_le_pow_right (by omega) (by nlinarith)
      have hexp2 : 2 ^ (2 * L * s) * 2 ^ ((49 * L + 1) * s) * 2 ^ (48 * L * s) ≤
          2 ^ (100 * L * s) := by
        rw [← Nat.pow_add, ← Nat.pow_add]
        refine Nat.pow_le_pow_right (by omega) ?_
        have hsL : s ≤ L * s := Nat.le_mul_of_pos_left s (by omega)
        nlinarith
      have hrhs_eq : 2 ^ (4 * w) * (t ^ 4) ^ w = 2 ^ ((8 + 8 * q) * L * s) := by
        dsimp only [t, w]; rw [hpParamT_eq]
        rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
        congr 1
        dsimp only [q]
        ring
      rw [hrhs_eq]
      calc 2 ^ (L + 3) * p * 2 ^ ((49 * L + 1) * s) * 2 ^ (48 * L * s)
          ≤ 2 ^ (2 * L * s) * 2 ^ ((49 * L + 1) * s) * 2 ^ (48 * L * s) := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hexp1)
        _ ≤ 2 ^ (100 * L * s) := hexp2
        _ ≤ 2 ^ ((8 + 8 * q) * L * s) := by
            refine Nat.pow_le_pow_right (by omega) ?_
            have h100 : 100 ≤ 8 + 8 * q := by dsimp only [q] at hq ⊢; omega
            exact Nat.mul_le_mul_right s (Nat.mul_le_mul_right L h100)
    have h4n0_pow : (2 ^ (4 * w) * (t ^ 4) ^ w) * n₀ ^ w * (t ^ 4) ^ w ≤ (4 * n₀) ^ (2 * w) := by
      calc (2 ^ (4 * w) * (t ^ 4) ^ w) * n₀ ^ w * (t ^ 4) ^ w
          = 2 ^ (4 * w) * n₀ ^ w * ((t ^ 4) ^ w * (t ^ 4) ^ w) := by ring
        _ ≤ 2 ^ (4 * w) * n₀ ^ w * n₀ ^ w := Nat.mul_le_mul_left _ ht4_sq_le
        _ = (2 ^ 2) ^ (2 * w) * (n₀ * n₀) ^ w := by
            rw [← Nat.pow_mul, show 2 * (2 * w) = 4 * w from by ring, Nat.mul_pow]; ring
        _ = 4 ^ (2 * w) * n₀ ^ (2 * w) := by
            have h4 : (2 ^ 2 : Nat) = 4 := rfl
            rw [h4, ← Nat.pow_two n₀, ← Nat.pow_mul]
        _ = (4 * n₀) ^ (2 * w) := (Nat.mul_pow 4 n₀ (2 * w)).symm
    calc 2 ^ (L + 3) * p * (badSlice s).card
        ≤ 2 ^ (L + 3) * p * (2 ^ ((49 * L + 1) * s) * n₀ ^ w * 2 ^ (48 * L * s) *
            ((2 * w) ^ (2 * w) * (4 * n₀) ^ (m * k - 2 * w))) := Nat.mul_le_mul_left _ hslice_le
      _ ≤ (2 ^ (L + 3) * p * 2 ^ ((49 * L + 1) * s) * 2 ^ (48 * L * s)) *
            n₀ ^ w * (t ^ 4) ^ w * (4 * n₀) ^ (m * k - 2 * w) := by
            have h1 : 2 ^ (L + 3) * p * (2 ^ ((49 * L + 1) * s) * n₀ ^ w * 2 ^ (48 * L * s) *
                ((2 * w) ^ (2 * w) * (4 * n₀) ^ (m * k - 2 * w))) =
                (2 ^ (L + 3) * p * 2 ^ ((49 * L + 1) * s) * 2 ^ (48 * L * s)) *
                  n₀ ^ w * (2 * w) ^ (2 * w) * (4 * n₀) ^ (m * k - 2 * w) := by ring
            rw [h1]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw_pow_le)
      _ ≤ (2 ^ (4 * w) * (t ^ 4) ^ w) * n₀ ^ w * (t ^ 4) ^ w * (4 * n₀) ^ (m * k - 2 * w) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpre_le))
      _ ≤ (4 * n₀) ^ (2 * w) * (4 * n₀) ^ (m * k - 2 * w) :=
            Nat.mul_le_mul_right _ h4n0_pow
      _ = (4 * n₀) ^ (2 * w + (m * k - 2 * w)) := (Nat.pow_add (4 * n₀) _ _).symm
      _ = (4 * n₀) ^ (m * k) := by rw [Nat.add_sub_of_le h2w_le_km]
      _ = Fintype.card (KCNF (n₀ + n₀) k m) := by
            rw [card_kCNF, ← Nat.pow_mul, show k * m = m * k from Nat.mul_comm k m,
              show 2 * (n₀ + n₀) = 4 * n₀ from by ring]
  have hcard_Icc : (Finset.Icc 2 p).card ≤ p := by
    rw [Nat.card_Icc]; omega
  have hmul : p * (2 ^ (L + 3) * (hpBadC0 n₀).card) ≤
      p * Fintype.card (KCNF (n₀ + n₀) k m) := by
    calc p * (2 ^ (L + 3) * (hpBadC0 n₀).card)
        ≤ p * (2 ^ (L + 3) * ((Finset.Icc 2 p).biUnion badSlice).card) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Finset.card_le_card hsub_slice))
      _ ≤ p * (2 ^ (L + 3) * ∑ s ∈ Finset.Icc 2 p, (badSlice s).card) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ Finset.card_biUnion_le)
      _ = (2 ^ (L + 3) * p) * ∑ s ∈ Finset.Icc 2 p, (badSlice s).card := by ring
      _ = ∑ s ∈ Finset.Icc 2 p, 2 ^ (L + 3) * p * (badSlice s).card := by rw [Finset.mul_sum]
      _ ≤ ∑ _s ∈ Finset.Icc 2 p, Fintype.card (KCNF (n₀ + n₀) k m) :=
          Finset.sum_le_sum hslice_bound
      _ = (Finset.Icc 2 p).card * Fintype.card (KCNF (n₀ + n₀) k m) := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
      _ ≤ p * Fintype.card (KCNF (n₀ + n₀) k m) :=
          Nat.mul_le_mul_right _ hcard_Icc
  exact Nat.le_of_mul_le_mul_left hmul hp_pos

/-- Symmetric counting bound for Event `C₁` (`hpBadC1 n₀`), proved by exchanging `X₀` and `X₁`. -/
theorem card_hpBadC1_le {n₀ : Nat} (hln : 112 ≤ Nat.log2 n₀) :
    2 ^ (hpParamL n₀ + 3) * (hpBadC1 n₀).card ≤
      Fintype.card (KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)) := by
  classical
  have hbal_swap : ∀ (k : Nat) (c : KClause (n₀ + n₀) k),
      isBalancedKClause n₀ k (hpSwapKClause c) = isBalancedKClause n₀ k c := by
    intro k c
    simp only [isBalancedKClause, kClauseVars0_swap, kClauseVars1_swap]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, and_comm])
  have hcard_eq : (hpBadC1 n₀).card = (hpBadC0 n₀).card := by
    refine Finset.card_bij (fun F _ => hpSwapKCNFEquiv n₀ (hpParamK n₀) (hpParamM n₀) F)
      ?_ ?_ ?_
    · intro F hF
      have hnot := mem_hpBadC1_iff.mp hF
      refine mem_hpBadC0_iff.mpr fun h0 => hnot ?_
      intro J hJp hJbal
      have hJbal' : ∀ j ∈ J,
          isBalancedKClause n₀ (hpParamK n₀)
            ((hpSwapKCNFEquiv n₀ (hpParamK n₀) (hpParamM n₀) F) j) = true := by
        intro j hj
        dsimp only [hpSwapKCNFEquiv, Equiv.coe_fn_mk]
        rw [hbal_swap]
        exact hJbal j hj
      have hex := h0 J hJp hJbal'
      have hrew : J.biUnion (fun j =>
          kClauseVars0 ((hpSwapKCNFEquiv n₀ (hpParamK n₀) (hpParamM n₀) F) j)) =
          J.biUnion (fun j => kClauseVars1 (F j)) := by
        ext v
        simp only [Finset.mem_biUnion, hpSwapKCNFEquiv, Equiv.coe_fn_mk, kClauseVars0_swap]
      rw [hrew] at hex
      exact hex
    · intro F₁ _ F₂ _ heq
      exact (hpSwapKCNFEquiv n₀ (hpParamK n₀) (hpParamM n₀)).injective heq
    · intro F' hF'
      let F := (hpSwapKCNFEquiv n₀ (hpParamK n₀) (hpParamM n₀)).symm F'
      have hFF' : hpSwapKCNFEquiv n₀ (hpParamK n₀) (hpParamM n₀) F = F' :=
        (hpSwapKCNFEquiv n₀ (hpParamK n₀) (hpParamM n₀)).apply_symm_apply F'
      refine ⟨F, mem_hpBadC1_iff.mpr fun h1 => ?_, hFF'⟩
      have hnot := mem_hpBadC0_iff.mp hF'
      apply hnot
      intro J hJp hJbal
      have hJbal' : ∀ j ∈ J, isBalancedKClause n₀ (hpParamK n₀) (F j) = true := by
        intro j hj
        have hb := hJbal j hj
        rw [← hFF'] at hb
        dsimp only [hpSwapKCNFEquiv, Equiv.coe_fn_mk] at hb
        rwa [hbal_swap] at hb
      have hex := h1 J hJp hJbal'
      have hrew : J.biUnion (fun j => kClauseVars0 (F' j)) =
          J.biUnion (fun j => kClauseVars1 (F j)) := by
        ext v
        have hv : ∀ j, kClauseVars0 (F' j) = kClauseVars1 (F j) := by
          intro j; rw [← hFF']; exact kClauseVars0_swap (F j)
        simp only [Finset.mem_biUnion, hv]
      rw [hrew]
      exact hex
  rw [hcard_eq]
  exact card_hpBadC0_le hln

/-! ## Section 4: High-Probability Exponential Cutting Planes Lower Bound for Random `Θ(log n)`-CNFs -/

/-- Good typical-event predicate for Hrubeš–Pudlák random `k`-CNFs (`A`, `B₀`, `B₁`, `C₀`, `C₁` hold). -/
def HrubesPudlakGoodKCNF (n₀ : Nat)
    (F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)) : Prop :=
  F ∉ hpBadA n₀ ∧ F ∉ hpBadB0 n₀ ∧ F ∉ hpBadB1 n₀ ∧ F ∉ hpBadC0 n₀ ∧ F ∉ hpBadC1 n₀

/-- Finite set of all `m`-clause `k`-CNFs failing the typical-event predicate `HrubesPudlakGoodKCNF n₀`. -/
noncomputable def hpAllBadKCNFs (n₀ : Nat) :
    Finset (KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)) :=
  @Finset.filter _ (fun F => ¬ HrubesPudlakGoodKCNF n₀ F) (Classical.decPred _) Finset.univ

private theorem mem_hpAllBadKCNFs_iff {n₀ : Nat}
    {F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)} :
    F ∈ hpAllBadKCNFs n₀ ↔ ¬ HrubesPudlakGoodKCNF n₀ F :=
  mem_univ_filter_classical_iff _ F

private theorem card_filter_or_le {α : Type*} [Fintype α] (p q : α → Prop) :
    (@Finset.filter _ (fun x => p x ∨ q x) (Classical.decPred _) Finset.univ).card ≤
      (@Finset.filter _ p (Classical.decPred _) Finset.univ).card +
        (@Finset.filter _ q (Classical.decPred _) Finset.univ).card := by
  classical
  have hsub : @Finset.filter _ (fun x => p x ∨ q x) (Classical.decPred _) Finset.univ ⊆
      @Finset.filter _ p (Classical.decPred _) Finset.univ ∪
        @Finset.filter _ q (Classical.decPred _) Finset.univ := fun x hx =>
    ((mem_univ_filter_classical_iff _ x).mp hx).elim
      (fun hp => Finset.mem_union_left _ ((mem_univ_filter_classical_iff _ x).mpr hp))
      (fun hq => Finset.mem_union_right _ ((mem_univ_filter_classical_iff _ x).mpr hq))
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

private theorem card_filter_pos_add_neg {α : Type*} [Fintype α] (p : α → Prop) :
    (@Finset.filter _ p (Classical.decPred _) Finset.univ).card +
      (@Finset.filter _ (fun x => ¬ p x) (Classical.decPred _) Finset.univ).card =
      Fintype.card α := by
  classical
  let s₁ := @Finset.filter _ p (Classical.decPred _) Finset.univ
  let s₂ := @Finset.filter _ (fun x => ¬ p x) (Classical.decPred _) Finset.univ
  have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun x h1 h2 =>
    ((mem_univ_filter_classical_iff _ x).mp h2) ((mem_univ_filter_classical_iff _ x).mp h1)
  have hunion : s₁ ∪ s₂ = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    exact (Classical.em (p x)).imp (mem_univ_filter_classical_iff _ x).mpr
      (mem_univ_filter_classical_iff _ x).mpr
  rw [← Finset.card_union_of_disjoint hdisj]
  convert congrArg Finset.card hunion
  exact (Finset.card_univ).symm

private theorem card_satKCNFs_filter_eq (n k m : Nat) :
    (@Finset.filter _ (fun F : KCNF n k m => ∃ α : Assignment n, F.toCNF.eval α = true)
      (Classical.decPred _) Finset.univ).card = (satKCNFs n k m).card := by
  classical
  have heq : @Finset.filter _ (fun F : KCNF n k m => ∃ α : Assignment n, F.toCNF.eval α = true)
      (Classical.decPred _) Finset.univ = satKCNFs n k m := by
    ext F
    rw [mem_univ_filter_classical_iff]
    simp only [satKCNFs, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [heq]

private theorem card_hpAllBadKCNFs_mul8_le {n₀ : Nat} (hln : 112 ≤ Nat.log2 n₀) :
    2 ^ (hpParamL n₀ + 3) * (hpAllBadKCNFs n₀).card ≤
      5 * Fintype.card (KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)) := by
  let L := hpParamL n₀
  let sBad : Finset (KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)) :=
    @Finset.filter _ (fun F =>
      F ∈ hpBadA n₀ ∨ F ∈ hpBadB0 n₀ \ hpBadA n₀ ∨ F ∈ hpBadB1 n₀ \ hpBadA n₀ ∨
        F ∈ hpBadC0 n₀ ∨ F ∈ hpBadC1 n₀) (Classical.decPred _) Finset.univ
  have hsub_bad : hpAllBadKCNFs n₀ ⊆ sBad := by
    intro F hF
    have hnot := mem_hpAllBadKCNFs_iff.mp hF
    dsimp only [HrubesPudlakGoodKCNF] at hnot
    refine (mem_univ_filter_classical_iff _ F).mpr ?_
    by_cases hA : F ∈ hpBadA n₀
    · exact Or.inl hA
    · by_cases hB0 : F ∈ hpBadB0 n₀
      · exact Or.inr (Or.inl (mem_sdiff_kcnf.mpr ⟨hB0, hA⟩))
      · by_cases hB1 : F ∈ hpBadB1 n₀
        · exact Or.inr (Or.inr (Or.inl (mem_sdiff_kcnf.mpr ⟨hB1, hA⟩)))
        · by_cases hC0 : F ∈ hpBadC0 n₀
          · exact Or.inr (Or.inr (Or.inr (Or.inl hC0)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (by_contra fun hC1 => hnot ⟨hA, hB0, hB1, hC0, hC1⟩))))
  have hmem_card : ∀ (S : Finset (KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀))),
      (@Finset.filter _ (fun F => F ∈ S) (Classical.decPred _) Finset.univ).card ≤ S.card :=
    fun S => Finset.card_le_card_of_injOn id (fun F hF => (mem_univ_filter_classical_iff _ F).mp hF)
      (fun _ _ _ _ h => h)
  have h1 := card_filter_or_le (fun F => F ∈ hpBadA n₀)
    (fun F => F ∈ hpBadB0 n₀ \ hpBadA n₀ ∨ F ∈ hpBadB1 n₀ \ hpBadA n₀ ∨ F ∈ hpBadC0 n₀ ∨ F ∈ hpBadC1 n₀)
  have h2 := card_filter_or_le (fun F => F ∈ hpBadB0 n₀ \ hpBadA n₀)
    (fun F => F ∈ hpBadB1 n₀ \ hpBadA n₀ ∨ F ∈ hpBadC0 n₀ ∨ F ∈ hpBadC1 n₀)
  have h3 := card_filter_or_le (fun F => F ∈ hpBadB1 n₀ \ hpBadA n₀)
    (fun F => F ∈ hpBadC0 n₀ ∨ F ∈ hpBadC1 n₀)
  have h4 := card_filter_or_le (fun F => F ∈ hpBadC0 n₀) (fun F => F ∈ hpBadC1 n₀)
  have hcard_le : (hpAllBadKCNFs n₀).card ≤
      (hpBadA n₀).card + (hpBadB0 n₀ \ hpBadA n₀).card + (hpBadB1 n₀ \ hpBadA n₀).card +
        (hpBadC0 n₀).card + (hpBadC1 n₀).card := by
    have hstep := le_trans (Finset.card_le_card hsub_bad)
      (le_trans h1 (Nat.add_le_add (hmem_card _)
        (le_trans h2 (Nat.add_le_add (hmem_card _)
          (le_trans h3 (Nat.add_le_add (hmem_card _)
            (le_trans h4 (Nat.add_le_add (hmem_card _) (hmem_card _)))))))))
    omega
  calc 2 ^ (L + 3) * (hpAllBadKCNFs n₀).card
      ≤ 2 ^ (L + 3) * ((hpBadA n₀).card + (hpBadB0 n₀ \ hpBadA n₀).card +
          (hpBadB1 n₀ \ hpBadA n₀).card + (hpBadC0 n₀).card + (hpBadC1 n₀).card) :=
        Nat.mul_le_mul_left _ hcard_le
    _ = 2 ^ (L + 3) * (hpBadA n₀).card + 2 ^ (L + 3) * (hpBadB0 n₀ \ hpBadA n₀).card +
          2 ^ (L + 3) * (hpBadB1 n₀ \ hpBadA n₀).card + 2 ^ (L + 3) * (hpBadC0 n₀).card +
          2 ^ (L + 3) * (hpBadC1 n₀).card := by ring
    _ ≤ 5 * Fintype.card (KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)) := by
        have hA := card_hpBadA_le hln; have hB0 := card_hpBadB0_diff_le hln
        have hB1 := card_hpBadB1_diff_le hln; have hC0 := card_hpBadC0_le hln
        have hC1 := card_hpBadC1_le hln
        dsimp only [L]; omega

/-- Union bound showing at most a `2 ^ (-hpParamL n₀)` fraction of formulas fail `HrubesPudlakGoodKCNF n₀`. -/
theorem card_not_hrubesPudlakGoodKCNF_le {n₀ : Nat} (hln : 112 ≤ Nat.log2 n₀) :
    2 ^ hpParamL n₀ * (hpAllBadKCNFs n₀).card ≤
      Fintype.card (KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)) := by
  let L := hpParamL n₀
  have h5 := card_hpAllBadKCNFs_mul8_le hln
  have h8 : 8 * (2 ^ L * (hpAllBadKCNFs n₀).card) ≤
      8 * Fintype.card (KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)) := by
    have heq : 2 ^ (L + 3) = 2 ^ L * 8 := Nat.pow_add 2 L 3
    rw [heq] at h5
    calc 8 * (2 ^ L * (hpAllBadKCNFs n₀).card) = 2 ^ L * 8 * (hpAllBadKCNFs n₀).card := by ring
      _ ≤ 5 * Fintype.card (KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)) := h5
      _ ≤ 8 * Fintype.card (KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)) :=
          Nat.mul_le_mul_right _ (by omega)
  exact Nat.le_of_mul_le_mul_left h8 (by omega)

private def listFilterIdxMap {α : Type*} (p : α → Bool) :
    (l : List α) → Fin l.length → Option (Fin (l.filter p).length)
  | [], i => Fin.elim0 i
  | a :: as, i =>
      Fin.cases
        (if h : p a = true then some ⟨0, by simp [h]⟩ else none)
        (fun i' =>
          (listFilterIdxMap p as i').map fun j =>
            if h : p a = true then ⟨j.val + 1, by simp [h]⟩
            else ⟨j.val, by simp [h]⟩)
        i

private theorem listFilterIdxMap_some {α : Type*} (p : α → Bool) :
    ∀ (l : List α) (i : Fin l.length) (j : Fin (l.filter p).length),
      listFilterIdxMap p l i = some j →
      let fp := l.filter p
      fp[j.val]'j.isLt = l[i.val]'i.isLt := by
  intro l
  induction l with
  | nil => intro i; exact Fin.elim0 i
  | cons a as ih =>
      intro i j hj
      induction i using Fin.induction with
      | zero =>
          dsimp only [listFilterIdxMap, Fin.cases_zero] at hj
          by_cases ha : p a = true
          · simp only [ha, ↓reduceDIte, Option.some.injEq] at hj
            have hv : j.val = 0 := congrArg Fin.val hj.symm
            simp [ha, hv]
          · simp only [ha] at hj; cases hj
      | succ i' _ =>
          dsimp only [listFilterIdxMap, Fin.cases_succ] at hj
          cases hrec : listFilterIdxMap p as i' with
          | none => rw [hrec] at hj; simp at hj
          | some j' =>
              rw [hrec] at hj; simp only [Option.map_some, Option.some.injEq] at hj
              by_cases ha : p a = true
              · simp only [ha, ↓reduceDIte] at hj; subst hj; simpa [ha] using ih i' j' hrec
              · simp only [ha] at hj; subst hj; simpa [ha] using ih i' j' hrec

private theorem listFilterIdxMap_none {α : Type*} (p : α → Bool) :
    ∀ (l : List α) (i : Fin l.length),
      listFilterIdxMap p l i = none →
      p (l[i.val]'i.isLt) = false := by
  intro l
  induction l with
  | nil => intro i; exact Fin.elim0 i
  | cons a as ih =>
      intro i hi
      induction i using Fin.induction with
      | zero =>
          dsimp only [listFilterIdxMap, Fin.cases_zero] at hi
          by_cases ha : p a = true
          · simp only [ha, ↓reduceDIte] at hi; cases hi
          · exact Bool.eq_false_iff.mpr ha
      | succ i' _ =>
          dsimp only [listFilterIdxMap, Fin.cases_succ] at hi
          cases hrec : listFilterIdxMap p as i' with
          | none => simpa using ih i' hrec
          | some j' => rw [hrec] at hi; simp only [Option.map_some] at hi; cases hi

private theorem factorial_le_pow_self_hp (t : Nat) : t.factorial ≤ t ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Nat.factorial_succ, Nat.pow_succ']
      exact Nat.mul_le_mul_left (t + 1) (Nat.le_trans ih (Nat.pow_le_pow_left (Nat.le_succ t) t))

private theorem succ_le_two_pow_hp {t : Nat} (ht : 1 ≤ t) : t + 1 ≤ 2 ^ t := by
  induction t with
  | zero => omega
  | succ t ih =>
      cases t with
      | zero => decide
      | succ k =>
          have ih' := ih (by omega)
          rw [Nat.pow_succ']
          omega

/-- **Generic Gamma-Certificate Monotone Real Lower Bound for Good Random `k`-CNFs:**
for any `112 ≤ Nat.log2 n₀` and `F` satisfying `HrubesPudlakGoodKCNF n₀ F`, every monotone real
`(hpGamma0 F, hpGamma1 F)`-certificate `C` over `hpGoodCNF F` has size `≥ 2 ^ hpParamT n₀`. -/
theorem hp_gamma_mrc_exp_lb {n₀ : Nat} (hln : 112 ≤ Nat.log2 n₀)
    {F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)}
    (hgood : HrubesPudlakGoodKCNF n₀ F)
    {C : MonotoneRealCircuit (hpGoodCNF F).length}
    (hcert : IsRealGammaCertificate (hpGoodCNF F) (hpGamma0 F) (hpGamma1 F) C) :
    2 ^ hpParamT n₀ ≤ C.size := by
  classical
  obtain ⟨hn1, hL, h2L_le, _, _, hq, ht8, h50L, h4L⟩ := hpParam_basic_bounds hln
  let L := hpParamL n₀; let k := hpParamK n₀; let m := hpParamM n₀
  let t := hpParamT n₀; let p := hpParamP n₀; let q := Nat.log2 n₀ / 8
  let cnf₀ := hpGoodCNF F; let idxList := hpGoodIndices F; let n := cnf₀.length
  have hlen_eq : n = idxList.length := List.length_map _
  have hp2 : 2 ≤ p := by dsimp only [p]; rw [hpParamP_eq]; omega
  have ht1 : 1 ≤ t := by dsimp only [t]; rw [hpParamT_eq]; exact Nat.one_le_pow _ 2 (by omega)
  have ht_le_t8 : t * t ≤ n₀ :=
    le_trans (by rw [← Nat.pow_two]; exact Nat.pow_le_pow_right ht1 (by omega)) ht8
  have hnodup_idx : idxList.Nodup := (List.nodup_finRange m).filter _
  let idxOf (j : Fin n) : Fin m := idxList[j.val]'(hlen_eq ▸ j.isLt)
  have hidxOf_inj : Function.Injective idxOf := fun j₁ j₂ heq =>
    Fin.ext ((List.Nodup.getElem_inj_iff hnodup_idx).mp heq)
  have hidxOf_bal : ∀ j : Fin n, isBalancedKClause n₀ k (F (idxOf j)) = true := fun j => by
    have hmem : idxOf j ∈ (List.finRange m).filter (fun idx => isBalancedKClause n₀ k (F idx)) :=
      List.getElem_mem (hlen_eq ▸ j.isLt)
    exact (List.mem_filter.mp hmem).2
  have hcnf₀_eq : ∀ j : Fin n, cnf₀[j.val]'j.isLt = (F (idxOf j)).toClause := fun j =>
    @List.getElem_map _ _ (fun idx => (F idx).toClause) idxList j.val _
  have hB0 : 4 * (hpBad0Assigns F).card ≤ 2 ^ n₀ := by
    have := hgood.2.1; rw [mem_hpBadB0_iff] at this; exact not_not.mp this
  have hB1 : 4 * (hpBad1Assigns F).card ≤ 2 ^ n₀ := by
    have := hgood.2.2.1; rw [mem_hpBadB1_iff] at this; exact not_not.mp this
  have hC0 : hpExpands0 (2 * L) p F := by
    have := hgood.2.2.2.1; rw [mem_hpBadC0_iff] at this; exact not_not.mp this
  have hC1 : hpExpands1 (2 * L) p F := by
    have := hgood.2.2.2.2; rw [mem_hpBadC1_iff] at this; exact not_not.mp this
  rw [isRealGammaCertificate_iff_vecs] at hcert
  obtain ⟨_, hcert1, hcert0⟩ := hcert
  let posDom : Finset (Assignment n₀) :=
    @Finset.filter _ (hpGamma1 F) (Classical.decPred _) Finset.univ
  let posAssign : Assignment n₀ → Assignment n := certVec1 cnf₀
  let posOk (α₁ : Assignment n₀) (Z : Finset (Fin n)) : Bool :=
    decide (∀ j ∈ Z, posAssign α₁ j = true)
  let negAssign : Assignment n₀ → Assignment n := certVec0 cnf₀
  let negOk (α₀ : Assignment n₀) (A : Finset (Fin n)) : Bool :=
    decide (∀ j ∈ A, negAssign α₀ j = true)
  let posSetBound := 2 ^ (n₀ - 2 * L * (t + 1))
  let negStepBound := t ^ (2 * t) * 2 ^ (n₀ - 4 * L * t)
  have hpos_empty : ∀ α₁ ∈ posDom, posOk α₁ ∅ = true := fun _ _ => decide_eq_true (by simp)
  have hpos_anti : ∀ α₁ ∈ posDom, ∀ {A B : Finset (Fin n)},
      A ⊆ B → posOk α₁ B = true → posOk α₁ A = true := by
    intro α₁ _ A B hAB hB
    exact decide_eq_true (fun j hj => (of_decide_eq_true hB) j (hAB hj))
  have hpos_union : ∀ α₁ ∈ posDom, ∀ A B : Finset (Fin n),
      posOk α₁ A = true → posOk α₁ B = true → posOk α₁ (A ∪ B) = true := by
    intro α₁ _ A B hA hB
    refine decide_eq_true fun j hj => ?_
    rcases Finset.mem_union.mp hj with hjA | hjB
    · exact (of_decide_eq_true hA) j hjA
    · exact (of_decide_eq_true hB) j hjB
  have hpos_big : ∀ Z : Finset (Fin n), t < Z.card →
      (posDom.filter (fun α₁ => posOk α₁ Z = true)).card ≤ posSetBound := by
    intro Z hZt
    obtain ⟨Z', hZ'Z, hZ'c⟩ := exists_subset_card_eq_of_le Z (by omega : t + 1 ≤ Z.card)
    let J' : Finset (Fin m) := Z'.image idxOf
    have hJ'c : J'.card = t + 1 := by
      rw [Finset.card_image_of_injOn (fun a _ b _ h => hidxOf_inj h), hZ'c]
    have hJ'p : J'.card ≤ p := by
      rw [hJ'c]; dsimp only [p]; rw [hpParamP_eq]; omega
    have hJ'bal : ∀ jm ∈ J', isBalancedKClause n₀ k (F jm) = true := by
      intro jm hjm
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hjm
      exact hidxOf_bal j
    have hexp1 := hC1 J' hJ'p hJ'bal
    rw [hJ'c] at hexp1
    have hvars_eq : J'.biUnion (fun jm => kClauseVars1 (F jm)) =
        Z'.biUnion (fun j => clauseVarsSet (clausePart1 (cnf₀[j.val]'j.isLt))) := by
      ext v
      simp only [Finset.mem_biUnion, J', Finset.mem_image]
      constructor
      · rintro ⟨jm, ⟨j, hjZ', rfl⟩, hv⟩
        refine ⟨j, hjZ', ?_⟩
        rw [hcnf₀_eq j, clauseVarsSet_clausePart1]
        exact hv
      · rintro ⟨j, hjZ', hv⟩
        refine ⟨idxOf j, ⟨j, hjZ', rfl⟩, ?_⟩
        rw [hcnf₀_eq j, clauseVarsSet_clausePart1] at hv
        exact hv
    rw [hvars_eq] at hexp1
    dsimp only [posSetBound]
    refine card_clauses_all_falsifying_pred_le Z'
      (fun j => clausePart1 (cnf₀[j.val]'j.isLt)) (2 * L * (t + 1)) hexp1 _
      (fun α₁ hα j hjZ' => ?_)
    have hok := of_decide_eq_true (Finset.mem_filter.mp hα).2
    simpa [posAssign, certVec1] using hok j (hZ'Z hjZ')
  have hneg_anti : ∀ α₀ : Assignment n₀, ∀ {A B : Finset (Fin n)},
      A ⊆ B → negOk α₀ B = true → negOk α₀ A = true := by
    intro α₀ A B hAB hB
    exact decide_eq_true (fun j hj => (of_decide_eq_true hB) j (hAB hj))
  let choices (T : Finset (Finset (Fin n))) (core : Finset (Fin n)) :
      Finset (↥T → Fin n) :=
    Fintype.piFinset (fun A : ↥T => A.1 \ core)
  let badPred (T : Finset (Finset (Fin n))) (f : ↥T → Fin n)
      (α₀ : Assignment n₀) : Prop :=
    ∀ A : ↥T, negAssign α₀ (f A) = false
  let badOfPluck (T : Finset (Finset (Fin n))) (core : Finset (Fin n)) :
      Finset (Assignment n₀) :=
    (choices T core).biUnion fun f =>
      @Finset.filter _ (badPred T f) (Classical.decPred _) Finset.univ
  have hbad_spec : ∀ (T : Finset (Finset (Fin n))) (core : Finset (Fin n)),
      T.card = p → IsSunflower T core → core ∉ T → (∀ X ∈ T, X.card ≤ t) →
      ∀ α₀ : Assignment n₀, α₀ ∉ badOfPluck T core → negOk α₀ core = true →
      ∃ A ∈ T, negOk α₀ A = true := by
    intro T core _ _ _ _ α₀ hnotBad hcore
    by_contra hnone
    push Not at hnone
    have hcore_ok : ∀ j ∈ core, negAssign α₀ j = true := of_decide_eq_true hcore
    have hpick : ∀ A : ↥T, ∃ j ∈ A.1 \ core, negAssign α₀ j = false := by
      intro A
      have hAf := Bool.eq_false_iff.mpr (hnone A.1 A.2)
      have hnotAll : ¬ ∀ j ∈ A.1, negAssign α₀ j = true := by
        intro hall
        have := decide_eq_true hall
        dsimp only [negOk] at hAf
        rw [this] at hAf; cases hAf
      push Not at hnotAll
      obtain ⟨j, hjA, hjf⟩ := hnotAll
      have hjnotc : j ∉ core := fun hc => hjf (hcore_ok j hc)
      exact ⟨j, Finset.mem_sdiff.mpr ⟨hjA, hjnotc⟩, Bool.eq_false_iff.mpr hjf⟩
    let f : ↥T → Fin n := fun A => (hpick A).choose
    have hf_mem : f ∈ choices T core :=
      Fintype.mem_piFinset.mpr fun A => (hpick A).choose_spec.1
    have hbad_f : α₀ ∈ @Finset.filter _ (badPred T f) (Classical.decPred _) Finset.univ :=
      (mem_univ_filter_classical_iff _ α₀).mpr fun A => (hpick A).choose_spec.2
    exact hnotBad (Finset.mem_biUnion.mpr ⟨f, hf_mem, hbad_f⟩)
  have hbad_card : ∀ (T : Finset (Finset (Fin n))) (core : Finset (Fin n)),
      T.card = p → IsSunflower T core → core ∉ T → (∀ X ∈ T, X.card ≤ t) →
      (badOfPluck T core).card ≤ negStepBound := by
    intro T core hTp hTsun _ hTsz
    have hchoices_le : (choices T core).card ≤ t ^ (2 * t) := by
      rw [show choices T core = Fintype.piFinset (fun A : ↥T => A.1 \ core) from rfl,
        Fintype.card_piFinset]
      calc ∏ A : ↥T, (A.1 \ core).card
          ≤ ∏ _A : ↥T, t := Finset.prod_le_prod fun A _ =>
            le_trans (Finset.card_le_card Finset.sdiff_subset) (hTsz A.1 A.2)
        _ = t ^ Fintype.card ↥T := by rw [Finset.prod_const, Finset.card_univ]
        _ = t ^ (2 * t) := by
            rw [Fintype.card_coe, hTp]; dsimp only [p]; rw [hpParamP_eq]
    have hfib_le : ∀ f ∈ choices T core,
        (@Finset.filter _ (badPred T f) (Classical.decPred _) Finset.univ).card ≤
          2 ^ (n₀ - 4 * L * t) := by
      intro f hf
      have hf_mem := Fintype.mem_piFinset.mp hf
      have hf_inj : Function.Injective f := by
        intro A₁ A₂ heq
        by_contra hne
        have hsub_ne : A₁.1 ≠ A₂.1 := fun h => hne (Subtype.ext h)
        have hinter : A₁.1 ∩ A₂.1 = core := hTsun A₁.1 A₁.2 A₂.1 A₂.2 hsub_ne
        have h1 := Finset.mem_sdiff.mp (hf_mem A₁)
        have h2 := Finset.mem_sdiff.mp (heq ▸ hf_mem A₂)
        have hmem_core : f A₁ ∈ core := hinter ▸ Finset.mem_inter.mpr ⟨h1.1, h2.1⟩
        exact h1.2 hmem_core
      let Z' : Finset (Fin n) := Finset.univ.image f
      have hZ'c : Z'.card = p := by
        rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_coe, hTp]
      let J' : Finset (Fin m) := Z'.image idxOf
      have hJ'c : J'.card = p := by
        rw [Finset.card_image_of_injOn (fun a _ b _ h => hidxOf_inj h), hZ'c]
      have hJ'p : J'.card ≤ p := le_of_eq hJ'c
      have hJ'bal : ∀ jm ∈ J', isBalancedKClause n₀ k (F jm) = true := by
        intro jm hjm
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hjm
        exact hidxOf_bal j
      have hexp0 := hC0 J' hJ'p hJ'bal
      rw [hJ'c] at hexp0
      have h4Lt : 4 * L * t ≤ 2 * L * p := by
        dsimp only [p]; rw [hpParamP_eq]; nlinarith
      have hvars_eq : J'.biUnion (fun jm => kClauseVars0 (F jm)) =
          Z'.biUnion (fun j => clauseVarsSet (clausePart0 (cnf₀[j.val]'j.isLt))) := by
        ext v
        simp only [Finset.mem_biUnion, J', Finset.mem_image]
        constructor
        · rintro ⟨jm, ⟨j, hjZ', rfl⟩, hv⟩
          refine ⟨j, hjZ', ?_⟩
          rw [hcnf₀_eq j, clauseVarsSet_clausePart0]
          exact hv
        · rintro ⟨j, hjZ', hv⟩
          refine ⟨idxOf j, ⟨j, hjZ', rfl⟩, ?_⟩
          rw [hcnf₀_eq j, clauseVarsSet_clausePart0] at hv
          exact hv
      rw [hvars_eq] at hexp0
      have hW0 : 4 * L * t ≤
          (Z'.biUnion (fun j => clauseVarsSet (clausePart0 (cnf₀[j.val]'j.isLt)))).card :=
        le_trans h4Lt hexp0
      refine card_clauses_all_falsifying_pred_le Z'
        (fun j => clausePart0 (cnf₀[j.val]'j.isLt)) (4 * L * t) hW0 _
        (fun α₀ hα j hjZ' => ?_)
      have hbad := (mem_univ_filter_classical_iff _ α₀).mp hα
      obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hjZ'
      exact hbad A
    calc (badOfPluck T core).card
        ≤ ∑ f ∈ choices T core,
            (@Finset.filter _ (badPred T f) (Classical.decPred _) Finset.univ).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _f ∈ choices T core, 2 ^ (n₀ - 4 * L * t) := Finset.sum_le_sum hfib_le
      _ = (choices T core).card * 2 ^ (n₀ - 4 * L * t) := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
      _ ≤ t ^ (2 * t) * 2 ^ (n₀ - 4 * L * t) := Nat.mul_le_mul_right _ hchoices_le
  let varApprox (v : Fin n) : GenRealApprox (Fin n) :=
    { base := 0
      supp := {({v} : Finset (Fin n))}
      weight := fun _ => 1 }
  have hvar_val : ∀ v : Fin n, ValidGenRealApprox t p (varApprox v) := by
    intro v
    refine ⟨?_, fun X hX => ?_⟩
    · rw [Finset.card_singleton, sunflowerThreshold]
      exact Nat.mul_pos (Nat.factorial_pos t) (Nat.pow_pos (by omega))
    · rw [Finset.mem_singleton.mp hX, Finset.card_singleton]
      exact ht1
  have hvar_pos : ∀ α₁ ∈ posDom, ∀ v : Fin n,
      boolToRat (posAssign α₁ v) ≤ (varApprox v).evalOn (posOk α₁) := by
    intro α₁ _ v
    dsimp only [GenRealApprox.evalOn, varApprox]
    cases hv : posAssign α₁ v
    · simp [boolToRat, le_evalMax_base]
    · have hmem : ({v} : Finset (Fin n)) ∈
          ({({v} : Finset (Fin n))} : Finset (Finset (Fin n))).filter
            (fun X => posOk α₁ X = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,
          decide_eq_true fun j hj => by rw [Finset.mem_singleton.mp hj]; exact hv⟩
      simpa [boolToRat] using le_evalMax_of_mem (0 : ℚ) (fun _ => (1 : ℚ)) hmem
  have hvar_neg : ∀ α₀ : Assignment n₀, ∀ v : Fin n,
      (varApprox v).evalOn (negOk α₀) ≤ boolToRat (negAssign α₀ v) := by
    intro α₀ v
    dsimp only [GenRealApprox.evalOn, varApprox]
    rw [evalMax_le_iff]
    refine ⟨?_, fun X hX => ?_⟩
    · cases negAssign α₀ v <;> norm_num [boolToRat]
    · have ⟨hXs, hXok⟩ := Finset.mem_filter.mp hX
      rw [Finset.mem_singleton.mp hXs] at hXok
      have htr : negAssign α₀ v = true := (of_decide_eq_true hXok) v (Finset.mem_singleton_self v)
      simp [htr, boolToRat]
  obtain ⟨Φout, posErr, negErr, hΦ_val, hpe_card, hne_card, hpos_ok, hneg_ok⟩ :=
    gen_mrc_approx_circuit hp2 posDom posAssign posOk hpos_empty hpos_anti hpos_union hpos_big
      negAssign negOk hneg_anti badOfPluck hbad_spec hbad_card varApprox hvar_val hvar_pos hvar_neg C
  by_contra hlt
  have hC_lt : C.size < 2 ^ t := Nat.lt_of_not_ge hlt
  let m' := sunflowerThreshold t (p + 1)
  have hm'1_sq : (m' + 1) ^ 2 ≤ 2 ^ ((4 * q + 4) * t) := by
    have hm'_le : m' ≤ 2 ^ ((2 * q + 1) * t) := by
      have hp_eq : p = 2 ^ (q + 1) := by
        dsimp only [p, q]; rw [hpParamP_eq, hpParamT_eq, Nat.pow_succ]; ring
      calc m' = t.factorial * p ^ t := rfl
        _ ≤ t ^ t * p ^ t := Nat.mul_le_mul_right _ (factorial_le_pow_self_hp t)
        _ = (2 ^ q) ^ t * (2 ^ (q + 1)) ^ t := by dsimp only [t]; rw [hpParamT_eq n₀, hp_eq]
        _ = 2 ^ (q * t) * 2 ^ ((q + 1) * t) := by rw [← Nat.pow_mul, ← Nat.pow_mul]
        _ = 2 ^ ((2 * q + 1) * t) := by rw [← Nat.pow_add]; congr 1; ring
    have hm'1_le : m' + 1 ≤ 2 ^ ((2 * q + 2) * t) := by
      have hm'_pos : 1 ≤ m' :=
        Nat.mul_pos (Nat.factorial_pos t) (Nat.pow_pos (by omega))
      have h2_le_t : 2 ≤ 2 ^ t := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) ht1)
      calc m' + 1 ≤ 2 * m' := by omega
        _ ≤ 2 ^ t * 2 ^ ((2 * q + 1) * t) := Nat.mul_le_mul h2_le_t hm'_le
        _ = 2 ^ ((2 * q + 2) * t) := by rw [← Nat.pow_add]; congr 1; ring
    calc (m' + 1) ^ 2 ≤ (2 ^ ((2 * q + 2) * t)) ^ 2 := Nat.pow_le_pow_left hm'1_le 2
      _ = 2 ^ ((4 * q + 4) * t) := by rw [← Nat.pow_mul]; congr 1; ring
  have h8q : 8 * q ≤ L := by
    have hdm := Nat.div_add_mod (Nat.log2 n₀) 8; dsimp only [L, q]; rw [hpParamL_eq]; omega
  have hposErr_lt : 4 * posErr.card < 2 ^ n₀ := by
    have hexp_pos : 2 + t + (4 * q + 4) * t ≤ 2 * L * (t + 1) := by
      have h45 : 4 * q + 5 ≤ 2 * L := by omega
      calc 2 + t + (4 * q + 4) * t = 2 + (4 * q + 5) * t := by ring
        _ ≤ 2 * L + (2 * L) * t := Nat.add_le_add (by omega) (Nat.mul_le_mul_right t h45)
        _ = 2 * L * (t + 1) := by ring
    have h2L_le_n0 : 2 * L * (t + 1) ≤ n₀ := by
      have h4Lt : 4 * L ≤ t := by dsimp only [L, t] at h50L ⊢; omega
      have ht2 : t + 1 ≤ 2 * t := by omega
      have hmul : 2 * L * (t + 1) ≤ t * t := calc
        2 * L * (t + 1) ≤ 2 * L * (2 * t) := Nat.mul_le_mul_left _ ht2
        _ = (4 * L) * t := by ring
        _ ≤ t * t := Nat.mul_le_mul_right t h4Lt
      exact le_trans hmul ht_le_t8
    have h4C_lt : 4 * C.size * (m' + 1) ^ 2 < 2 ^ (2 * L * (t + 1)) := by
      calc 4 * C.size * (m' + 1) ^ 2
          < 2 ^ 2 * 2 ^ t * 2 ^ ((4 * q + 4) * t) :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hC_lt (by omega))
              (Nat.pow_pos (by omega)) |>.trans_le (Nat.mul_le_mul_left _ hm'1_sq)
        _ = 2 ^ (2 + t + (4 * q + 4) * t) := by rw [← Nat.pow_add, ← Nat.pow_add]
        _ ≤ 2 ^ (2 * L * (t + 1)) := Nat.pow_le_pow_right (by omega) hexp_pos
    calc 4 * posErr.card
        ≤ (4 * C.size * (m' + 1) ^ 2) * 2 ^ (n₀ - 2 * L * (t + 1)) := by
          have := Nat.mul_le_mul_left 4 hpe_card
          calc 4 * posErr.card ≤ 4 * (C.size * ((m' + 1) ^ 2 * 2 ^ (n₀ - 2 * L * (t + 1)))) := this
            _ = _ := by ring
      _ < 2 ^ (2 * L * (t + 1)) * 2 ^ (n₀ - 2 * L * (t + 1)) :=
          Nat.mul_lt_mul_of_pos_right h4C_lt (Nat.pow_pos (by omega))
      _ = 2 ^ n₀ := by rw [← Nat.pow_add, Nat.add_sub_of_le h2L_le_n0]
  have hnegErr_lt : 4 * negErr.card < 2 ^ n₀ := by
    have hexp_neg : 2 + t + t + (4 * q + 4) * t + 2 * q * t ≤ 4 * L * t := by
      calc 2 + t + t + (4 * q + 4) * t + 2 * q * t = 2 + (6 * q + 6) * t := by ring
        _ ≤ 2 * t + (6 * q + 6) * t := Nat.add_le_add_right (by omega) _
        _ = (6 * q + 8) * t := by ring
        _ ≤ (4 * L) * t := Nat.mul_le_mul_right t (by omega)
        _ = 4 * L * t := by ring
    have h4Lt_le_n0 : 4 * L * t ≤ n₀ := le_trans (Nat.mul_le_mul_right t h4L) ht_le_t8
    have ht1_pow : t + 1 ≤ 2 ^ t := succ_le_two_pow_hp ht1
    have ht2t_pow : t ^ (2 * t) = 2 ^ (2 * q * t) := by
      dsimp only [t, q]; rw [hpParamT_eq, ← Nat.pow_mul]; congr 1; ring
    have h4C_lt : 4 * C.size * (t + 1) * (m' + 1) ^ 2 * t ^ (2 * t) < 2 ^ (4 * L * t) := by
      have hp0 : 0 < 2 ^ t * 2 ^ ((4 * q + 4) * t) * 2 ^ (2 * q * t) :=
        Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
          (Nat.pow_pos (by omega))
      have h1 : 4 * C.size < 2 ^ 2 * 2 ^ t := by
        rw [show (4 : Nat) = 2 ^ 2 from rfl]; exact Nat.mul_lt_mul_of_pos_left hC_lt (by omega)
      calc 4 * C.size * (t + 1) * (m' + 1) ^ 2 * t ^ (2 * t)
          ≤ (4 * C.size) * (2 ^ t * 2 ^ ((4 * q + 4) * t) * 2 ^ (2 * q * t)) := by
            rw [ht2t_pow]
            calc 4 * C.size * (t + 1) * (m' + 1) ^ 2 * 2 ^ (2 * q * t)
                ≤ 4 * C.size * 2 ^ t * 2 ^ ((4 * q + 4) * t) * 2 ^ (2 * q * t) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ ht1_pow) hm'1_sq)
              _ = _ := by ring
        _ < (2 ^ 2 * 2 ^ t) * (2 ^ t * 2 ^ ((4 * q + 4) * t) * 2 ^ (2 * q * t)) :=
            Nat.mul_lt_mul_of_pos_right h1 hp0
        _ = 2 ^ (2 + t + t + (4 * q + 4) * t + 2 * q * t) := by
            rw [show (2 ^ 2 * 2 ^ t) * (2 ^ t * 2 ^ ((4 * q + 4) * t) * 2 ^ (2 * q * t)) =
                2 ^ 2 * 2 ^ t * 2 ^ t * 2 ^ ((4 * q + 4) * t) * 2 ^ (2 * q * t) from by ring]
            rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
        _ ≤ 2 ^ (4 * L * t) := Nat.pow_le_pow_right (by omega) hexp_neg
    calc 4 * negErr.card
        ≤ (4 * C.size * (t + 1) * (m' + 1) ^ 2 * t ^ (2 * t)) * 2 ^ (n₀ - 4 * L * t) := by
          have := Nat.mul_le_mul_left 4 hne_card
          calc 4 * negErr.card ≤ 4 * (C.size * ((t + 1) * (m' + 1) ^ 2 * negStepBound)) := this
            _ = _ := by dsimp only [negStepBound]; ring
      _ < 2 ^ (4 * L * t) * 2 ^ (n₀ - 4 * L * t) :=
          Nat.mul_lt_mul_of_pos_right h4C_lt (Nat.pow_pos (by omega))
      _ = 2 ^ n₀ := by rw [← Nat.pow_add, Nat.add_sub_of_le h4Lt_le_n0]
  have hpos_sum : posDom.card + (hpBad1Assigns F).card = 2 ^ n₀ := by
    have hcard := card_filter_pos_add_neg (hpGamma1 F)
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard; exact hcard
  have hposDom_gt : posErr.card < posDom.card := by omega
  obtain ⟨α₁, hα₁_dom, hα₁_not⟩ : ∃ α₁ ∈ posDom, α₁ ∉ posErr := by
    by_contra hnone; push Not at hnone
    exact Nat.not_lt_of_ge (Finset.card_le_card hnone) hposDom_gt
  have h1_phi : (1 : ℚ) ≤ Φout.evalOn (posOk α₁) :=
    le_trans (hcert1 α₁ ((mem_univ_filter_classical_iff _ α₁).mp hα₁_dom)) (hpos_ok α₁ hα₁_dom hα₁_not)
  rcases evalMax_attained Φout.base Φout.weight (Φout.supp.filter (fun X => posOk α₁ X = true)) with
      hbase | ⟨X, hXf, hXeq⟩
  · have h1_base : (1 : ℚ) ≤ Φout.base := by simpa [GenRealApprox.evalOn, hbase] using h1_phi
    have hbad0_union : (hpBad0Assigns F ∪ negErr).card < (Finset.univ : Finset (Assignment n₀)).card := by
      have hu := Finset.card_union_le (hpBad0Assigns F) negErr
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; omega
    obtain ⟨α₀, _, hα₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad0_union
    have hα₀_gamma : hpGamma0 F α₀ := by
      by_contra hnot; exact hα₀_not (Finset.mem_union_left _ (mem_hpBad0Assigns_iff.mpr hnot))
    have h0_phi : Φout.evalOn (negOk α₀) ≤ 0 :=
      le_trans (hneg_ok α₀ (fun h => hα₀_not (Finset.mem_union_right _ h))) (hcert0 α₀ hα₀_gamma)
    have hbase_le : Φout.base ≤ Φout.evalOn (negOk α₀) := le_evalMax_base _ _ _
    linarith
  · have hX_mem := Finset.mem_filter.mp hXf
    have hX_le_t : X.card ≤ t := hΦ_val.2 X hX_mem.1
    have h1_w : (1 : ℚ) ≤ Φout.weight X := by simpa [GenRealApprox.evalOn, hXeq] using h1_phi
    let falsX : Finset (Assignment n₀) :=
      @Finset.filter _ (fun α₀ : Assignment n₀ => negOk α₀ X = false) (Classical.decPred _) Finset.univ
    have hfalsX_le : 4 * falsX.card < 2 ^ n₀ := by
      let badClause (j : Fin n) : Finset (Assignment n₀) :=
        @Finset.filter _ (fun α₀ : Assignment n₀ =>
          (clausePart0 (cnf₀[j.val]'j.isLt)).eval α₀ = false) (Classical.decPred _) Finset.univ
      have hsub_fx : falsX ⊆ X.biUnion badClause := by
        intro α₀ hα₀
        have hfals := (mem_univ_filter_classical_iff _ α₀).mp hα₀
        have hnotAll : ¬ ∀ j ∈ X, negAssign α₀ j = true := fun hall => by
          have hdec := decide_eq_true hall; dsimp only [negOk] at hfals; rw [hdec] at hfals; cases hfals
        push Not at hnotAll; obtain ⟨j, hjX, hjf⟩ := hnotAll
        exact Finset.mem_biUnion.mpr ⟨j, hjX,
          (mem_univ_filter_classical_iff _ α₀).mpr (Bool.eq_false_iff.mpr hjf)⟩
      have hfib_fx : ∀ j ∈ X, (badClause j).card ≤ 2 ^ (n₀ - 4 * L) := fun j _ => by
        have hk0_le : 4 * L ≤ (kClauseVars0 (F (idxOf j))).card := by
          rw [← hpParamK0_eq n₀]; exact (of_decide_eq_true (hidxOf_bal j)).1
        have hW : 4 * L ≤ (({j} : Finset (Fin n)).biUnion
            (fun j' => clauseVarsSet (clausePart0 (cnf₀[j'.val]'j'.isLt)))).card := by
          simpa [hcnf₀_eq j, clauseVarsSet_clausePart0] using hk0_le
        exact card_clauses_all_falsifying_pred_le ({j} : Finset (Fin n))
          (fun j' => clausePart0 (cnf₀[j'.val]'j'.isLt)) (4 * L) hW (badClause j)
          (fun α₀ hα₀ j' hj' => by
            rw [Finset.mem_singleton.mp hj']; exact (mem_univ_filter_classical_iff _ α₀).mp hα₀)
      have hcard_fx : falsX.card ≤ t * 2 ^ (n₀ - 4 * L) :=
        le_trans (Finset.card_le_card hsub_fx) (le_trans Finset.card_biUnion_le (le_trans
          (Finset.sum_le_sum hfib_fx) (by rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
                                          exact Nat.mul_le_mul_right _ hX_le_t)))
      have h4t_lt : 4 * t < 2 ^ (4 * L) := by
        rw [show 4 * t = 2 ^ (q + 2) from by
          dsimp only [t, q]; rw [hpParamT_eq, show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add]; congr 1; omega]
        exact Nat.pow_lt_pow_right (by omega) (by omega)
      have h4L_le_n0 : 4 * L ≤ n₀ := by
        have h4Lt : 4 * L ≤ t := by dsimp only [L, t] at h50L ⊢; omega
        exact le_trans (le_trans h4Lt (by calc t = 1 * t := (Nat.one_mul t).symm
                                          _ ≤ t * t := Nat.mul_le_mul_right t ht1)) ht_le_t8
      calc 4 * falsX.card ≤ 4 * (t * 2 ^ (n₀ - 4 * L)) := Nat.mul_le_mul_left 4 hcard_fx
        _ = 4 * t * 2 ^ (n₀ - 4 * L) := by ring
        _ < 2 ^ (4 * L) * 2 ^ (n₀ - 4 * L) := Nat.mul_lt_mul_of_pos_right h4t_lt (Nat.pow_pos (by omega))
        _ = 2 ^ n₀ := by rw [← Nat.pow_add, Nat.add_sub_of_le h4L_le_n0]
    have hbad0_all : (hpBad0Assigns F ∪ negErr ∪ falsX).card < (Finset.univ : Finset (Assignment n₀)).card := by
      have hu1 := Finset.card_union_le (hpBad0Assigns F ∪ negErr) falsX
      have hu2 := Finset.card_union_le (hpBad0Assigns F) negErr
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; omega
    obtain ⟨α₀, _, hα₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad0_all
    have hα₀_gamma : hpGamma0 F α₀ := by
      by_contra hnot; exact hα₀_not (Finset.mem_union_left _ (Finset.mem_union_left _ (mem_hpBad0Assigns_iff.mpr hnot)))
    have hα₀_okX : negOk α₀ X = true := by
      by_contra hnot
      exact hα₀_not (Finset.mem_union_right _ ((mem_univ_filter_classical_iff _ α₀).mpr (Bool.eq_false_iff.mpr hnot)))
    have hmem_neg : X ∈ Φout.supp.filter (fun Z => negOk α₀ Z = true) :=
      Finset.mem_filter.mpr ⟨hX_mem.1, hα₀_okX⟩
    have hw_le : Φout.weight X ≤ Φout.evalOn (negOk α₀) := le_evalMax_of_mem _ _ hmem_neg
    have h0_phi := le_trans (hneg_ok α₀ fun h => hα₀_not (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
      (hcert0 α₀ hα₀_gamma)
    linarith

/-- **Hrubeš–Pudlák Certificate Extraction for Good Typical-Event Formulas:**
every `CPProof F.toCNF` on a formula satisfying `HrubesPudlakGoodKCNF n₀ F` projects to an
`AllBinaryMRC` `(hpGamma0 F, hpGamma1 F)`-certificate of size `≤ π.size + 3 * F.toCNF.length + 2`
and therefore enforces `2 ^ (hpParamT n₀ - 1) ≤ π.size`. -/
theorem hp_unsatCert_of_goodKCNF {n₀ : Nat} (hln : 112 ≤ Nat.log2 n₀)
    {F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)}
    (hgood : HrubesPudlakGoodKCNF n₀ F) (π : CPProof F.toCNF) :
    ∃ C' : MonotoneRealCircuit (hpGoodCNF F).length,
      C'.size ≤ π.size + 3 * F.toCNF.length + 2 ∧
      AllBinaryMRC C' ∧
      IsRealGammaCertificate (hpGoodCNF F) (hpGamma0 F) (hpGamma1 F) C' ∧
      2 ^ (hpParamT n₀ - 1) ≤ π.size := by
  obtain ⟨hn1, hL, _, _, hm_le, _, _, h50L, _⟩ := hpParam_basic_bounds hln
  obtain ⟨C₀, hC₀sz, hC₀bin, hC₀cert⟩ := cp_to_monotone_real_unsatCert F.toCNF π
  let L := hpParamL n₀; let k := hpParamK n₀; let m := hpParamM n₀; let t := hpParamT n₀
  let pBal : Fin m → Bool := fun j => isBalancedKClause n₀ k (F j)
  let baseList := List.finRange m
  have hlen_full : F.toCNF.length = baseList.length := by rw [KCNF.toCNF_length, List.length_finRange]
  let good := hpGoodCNF F
  have hlen_good : (baseList.filter pBal).length = good.length := by
    dsimp only [good, hpGoodCNF, hpGoodIndices, baseList, pBal]; exact (List.length_map _).symm
  let idxMap (i : Fin F.toCNF.length) : Option (Fin good.length) :=
    (listFilterIdxMap pBal baseList (i.cast hlen_full)).map (Fin.cast hlen_good)
  have hmap_clause : ∀ (i : Fin F.toCNF.length) (j : Fin good.length),
      idxMap i = some j → F.toCNF[i.val]'i.isLt = good[j.val]'j.isLt := by
    intro i j hij
    dsimp only [idxMap] at hij
    cases hrec : listFilterIdxMap pBal baseList (i.cast hlen_full) with
    | none => rw [hrec] at hij; cases hij
    | some j₀ =>
        rw [hrec] at hij; simp only [Option.map_some, Option.some.injEq] at hij; subst hij
        have hmatch := listFilterIdxMap_some pBal baseList (i.cast hlen_full) j₀ hrec
        let flt := baseList.filter pBal
        have hLHS : F.toCNF[i.val]'i.isLt =
            (F (baseList[(i.cast hlen_full).val]'(i.cast hlen_full).isLt)).toClause :=
          @List.getElem_map _ _ (fun idx => (F idx).toClause) baseList i.val _
        have hRHS : good[(j₀.cast hlen_good).val]'(j₀.cast hlen_good).isLt =
            (F (flt[j₀.val]'j₀.isLt)).toClause :=
          @List.getElem_map _ _ (fun idx => (F idx).toClause) flt j₀.val _
        exact hLHS.trans (Eq.trans (congrArg (fun x => (F x).toClause) hmatch.symm) hRHS.symm)
  have hdropped : ∀ i : Fin F.toCNF.length, idxMap i = none →
      ∀ α₀ α₁, hpGamma0 F α₀ → hpGamma1 F α₁ →
      (F.toCNF[i.val]'i.isLt).eval (joinAssign α₀ α₁) = true := by
    intro i hnone α₀ α₁ hG0 hG1
    dsimp only [idxMap] at hnone
    cases hrec : listFilterIdxMap pBal baseList (i.cast hlen_full) with
    | some j₀ => rw [hrec] at hnone; cases hnone
    | none =>
        have hpf := listFilterIdxMap_none pBal baseList (i.cast hlen_full) hrec
        let j := baseList[(i.cast hlen_full).val]'(i.cast hlen_full).isLt
        have hLHS : F.toCNF[i.val]'i.isLt = (F j).toClause :=
          @List.getElem_map _ _ (fun idx => (F idx).toClause) baseList i.val _
        rw [hLHS, clause_eval_joinAssign]
        have hnotbal : ¬ (hpParamK0 n₀ ≤ (kClauseVars0 (F j)).card ∧
            hpParamK0 n₀ ≤ (kClauseVars1 (F j)).card) := fun hb => by
          have hdec := decide_eq_true hb; dsimp only [pBal, isBalancedKClause] at hpf; rw [hdec] at hpf; cases hpf
        by_cases h0 : (kClauseVars0 (F j)).card < hpParamK0 n₀
        · rw [hG1 j (decide_eq_true h0), Bool.or_true]
        · rw [hG0 j (decide_eq_true (by omega : (kClauseVars1 (F j)).card < hpParamK0 n₀)), Bool.true_or]
  obtain ⟨C', hC'sz, hC'bin, hC'cert⟩ :=
    hp_unsatCert_subcnf_projection hC₀bin hC₀cert idxMap hmap_clause hdropped
  have hlow : 2 ^ t ≤ C'.size := hp_gamma_mrc_exp_lb hln hgood hC'cert
  have ht_pos : 1 ≤ t := by dsimp only [t]; rw [hpParamT_eq]; exact Nat.one_le_pow _ 2 (by omega)
  have hslack : 3 * F.toCNF.length + 2 ≤ 2 ^ (t - 1) := by
    have h49 : 49 * L + 3 ≤ t - 1 := by
      have h50' : 50 * L + 10 ≤ t := h50L; omega
    calc 3 * F.toCNF.length + 2 = 3 * m + 2 := by rw [KCNF.toCNF_length]
      _ ≤ 4 * m := by
          have hm4 : 4 ≤ m := by
            dsimp only [m]; rw [hpParamM_eq]
            have hp1 : 1 ≤ 2 ^ hpParamK n₀ := Nat.one_le_pow _ 2 (by omega)
            exact le_trans (by omega : 4 ≤ 4 * n₀ * 1)
              (Nat.mul_le_mul_left (4 * n₀) hp1)
          omega
      _ ≤ 2 ^ 2 * 2 ^ (49 * L + 1) := by
          rw [show (4 : Nat) = 2 ^ 2 from rfl]; exact Nat.mul_le_mul_left _ hm_le
      _ = 2 ^ (49 * L + 3) := by rw [← Nat.pow_add]; congr 1; omega
      _ ≤ 2 ^ (t - 1) := Nat.pow_le_pow_right (by omega) h49
  have h2t : 2 ^ t = 2 ^ (t - 1) + 2 ^ (t - 1) := by
    rw [show (2 : Nat) ^ (t - 1) + 2 ^ (t - 1) = 2 ^ (t - 1) * 2 from by ring, ← Nat.pow_succ]
    congr 1; omega
  have hfinal : 2 ^ (t - 1) ≤ π.size := by
    have hlen_c0 : C₀.size ≤ π.size + 3 * F.toCNF.length + 2 := hC₀sz
    have hlen_cp : C'.size ≤ C₀.size := hC'sz; omega
  exact ⟨C', le_trans hC'sz hC₀sz, hC'bin, hC'cert, hfinal⟩

/-- **Hrubeš–Pudlák (*FOCS 2017* / *J. ACM* 2018) High-Probability Exponential `CP` Lower Bound
for Random `Θ(log n)`-CNFs (`[propext, Classical.choice, Quot.sound]`):**
for every `112 ≤ Nat.log2 n₀` (`n = n₀ + n₀`, `L = Nat.log2 n₀ + 2`, `k = 48 * L = Θ(log n)`,
`m = 4 * n₀ * 2 ^ k`, `t = 2 ^ (Nat.log2 n₀ / 8) = n₀ ^ (1 / 8)`):
- at least a `1 - 2 ^ (-L)` fraction of all `m`-clause `k`-CNFs are simultaneously **unsatisfiable**
  and satisfy `HrubesPudlakGoodKCNF n₀ F`; and
- every `CPProof F.toCNF` refuting any such formula requires proof size `≥ 2 ^ (t - 1)`. -/
theorem hrubes_pudlak_random_kcnf_cp_exp_lb {n₀ : Nat} (hln : 112 ≤ Nat.log2 n₀) :
    let badAndSat := @Finset.filter _
      (fun F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀) =>
        ¬ HrubesPudlakGoodKCNF n₀ F ∨ ∃ α : Assignment (n₀ + n₀), F.toCNF.eval α = true)
      (Classical.decPred _) Finset.univ
    2 ^ hpParamL n₀ * badAndSat.card ≤
      Fintype.card (KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)) ∧
    ∀ F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀),
      F ∉ badAndSat →
      F.toCNF.Unsatisfiable ∧
      ∀ π : CPProof F.toCNF, 2 ^ (hpParamT n₀ - 1) ≤ π.size := by
  intro badAndSat
  obtain ⟨hn1, hL, h2L_le, _, _, _, _, _, _⟩ := hpParam_basic_bounds hln
  let L := hpParamL n₀; let k := hpParamK n₀; let m := hpParamM n₀
  have h5 := card_hpAllBadKCNFs_mul8_le hln
  have hcard_or := card_filter_or_le
    (fun F : KCNF (n₀ + n₀) k m => ¬ HrubesPudlakGoodKCNF n₀ F)
    (fun F : KCNF (n₀ + n₀) k m => ∃ α : Assignment (n₀ + n₀), F.toCNF.eval α = true)
  have hsat_eq := card_satKCNFs_filter_eq (n₀ + n₀) k m
  have hk1 : 1 ≤ k := by dsimp only [k]; rw [hpParamK_eq]; omega
  have hm_req : 2 * (n₀ + n₀) * 2 ^ k ≤ m := by
    dsimp only [m, k]; rw [hpParamM_eq, show 2 * (n₀ + n₀) = 4 * n₀ from by ring]
  have hunsat := random_kcnf_whp_unsat (by omega : 1 ≤ n₀ + n₀) hk1 hm_req
  have hL3_le : L + 3 ≤ n₀ + n₀ := by
    have h1 := mul_96_le_pow_half L (by omega)
    have h2 : 2 ^ (L / 2) ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : 4 * (L + 3) ≤ 4 * n₀ :=
      le_trans (by omega : 4 * (L + 3) ≤ 96 * L) (le_trans h1 (le_trans h2 h2L_le))
    omega
  have hsat_mul : 2 ^ (L + 3) * (satKCNFs (n₀ + n₀) k m).card ≤
      Fintype.card (KCNF (n₀ + n₀) k m) :=
    le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hL3_le)) hunsat
  have h8 : 8 * (2 ^ L * badAndSat.card) ≤ 8 * Fintype.card (KCNF (n₀ + n₀) k m) := by
    calc 8 * (2 ^ L * badAndSat.card) = 2 ^ (L + 3) * badAndSat.card := by
          rw [Nat.pow_add 2 L 3]; ring
      _ ≤ 2 ^ (L + 3) * ((hpAllBadKCNFs n₀).card + (satKCNFs (n₀ + n₀) k m).card) := by
          rw [← hsat_eq]; exact Nat.mul_le_mul_left _ hcard_or
      _ = 2 ^ (L + 3) * (hpAllBadKCNFs n₀).card +
            2 ^ (L + 3) * (satKCNFs (n₀ + n₀) k m).card := by ring
      _ ≤ 5 * Fintype.card (KCNF (n₀ + n₀) k m) + Fintype.card (KCNF (n₀ + n₀) k m) :=
          Nat.add_le_add h5 hsat_mul
      _ ≤ 8 * Fintype.card (KCNF (n₀ + n₀) k m) := by omega
  refine ⟨Nat.le_of_mul_le_mul_left h8 (by omega), fun F hF => ?_⟩
  have hnot_or : ¬ (¬ HrubesPudlakGoodKCNF n₀ F ∨
      ∃ α : Assignment (n₀ + n₀), F.toCNF.eval α = true) :=
    fun h => hF ((mem_univ_filter_classical_iff
      (fun F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀) =>
        ¬ HrubesPudlakGoodKCNF n₀ F ∨ ∃ α : Assignment (n₀ + n₀), F.toCNF.eval α = true) F).mpr h)
  have hgood : HrubesPudlakGoodKCNF n₀ F := by_contra fun hg => hnot_or (Or.inl hg)
  have hunsatF : F.toCNF.Unsatisfiable := fun α =>
    by_contra fun hsat => hnot_or (Or.inr ⟨α, Bool.eq_true_of_not_eq_false hsat⟩)
  exact ⟨hunsatF, fun π => by
    obtain ⟨_, _, _, _, hsz⟩ := hp_unsatCert_of_goodKCNF hln hgood π; exact hsz⟩

end PNP.HrubesPudlakRandomCNFCPLB
