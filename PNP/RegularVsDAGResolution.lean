/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OrderingPrincipleSeparation
import PNP.AC02FregeResXorSim
import PNP.AC0FregePHPLowerBound

/-!
# AJPU Guarded Ordering Principle `GT'_n`, `RegularRes ⊊_p DAGRes`, and the Three-Tier Resolution Hierarchy

Formalizes the Alekhnovich–Johannsen–Pitassi–Urquhart (*STOC 2002* / *Theory of Computing 2007*,
Section 3) exponential separation between Regular Resolution and general DAG Resolution
(`0` custom axioms, `100%` computable definitions), and synthesizes the complete
unconditional Resolution refinement hierarchy:
`TreeRes ⊊_p RegularRes = SearchROBP ⊊_p DAGRes ⊊_p {CP, AC⁰[2]-Frege, Res(⊕)}`.

Prior-art acknowledgement: builds on `PNP.RegularResAndROBP`, `PNP.OrderingPrincipleSeparation`,
`PNP.DAGResolutionWidthSize`, `PNP.BoundedDepthFregeAndInterpolation`, `PNP.AC02FregeResXorSim`,
and `PNP.AC0FregePHPLowerBound`; complements `cslib-frontier`
(`Logics/Propositional/Resolution/*` and `Computability/BranchingProgram/ReadOnce.lean`),
which does not formalize Regular Resolution, `GT_n`, `GT'_n`, or `RegularRes ⊊_p DAGRes`.

## Main Components

1. **Explicit Guarded Ordering Principle `ajpuGtCNF k` (`N = 27 * k`):**
   - Replaces each canonical 3-cycle axiom `¬x_{a,b} ∨ ¬x_{b,c} ∨ ¬x_{c,a}` (`a < b, a < c, b ≠ c`)
     by a pair of guarded clauses weakened with `±ajpuRho k a b c`, where `ajpuRho` is an explicit
     modular bijection-block map requiring zero probability or entropy estimates.
   - Proves `ajpuRho_exists_fresh_triple` constructively: for any forbidden set `S` with
     `3 * S.length < k` and any target variable `gtVar N p q`, there exist fresh `a, b, c ∉ S`
     with `a < b < c` and `ajpuRho k a b c = gtVar N p q`.

2. **Polynomial `O(k^3)` General DAG Resolution Upper Bound (`ajpuGtCNF_dagRes_poly_refutation`):**
   - Compiles the `O(N^3)` `RegularResProof (gtCNF N)` from `OrderingPrincipleSeparation` into an
     explicit general `DAGResProof (ajpuGtCNF k)` of size `≤ 300000 * k ^ 3` by resolving each
     guarded 3-cycle pair on `ajpuRho k a b c` and combining with totality `x_{l,i} ∨ x_{i,l}`.

3. **Exponential `2 ^ ((k - 4) / 6)` `SearchROBP` & Regular Resolution Lower Bound:**
   - Proves `ajpuGtCNF_searchROBP_exp_lower_bound`: every valid `SearchROBP (ajpuGtCNF k)` has at
     least `2 ^ ((k - 4) / 6)` distinct nodes by constructing a binary tree of partial linear orders
     whose leaves are pairwise non-merging via `ajpuRho_exists_fresh_triple` and read-once
     forgotten-variable isolation.
   - Transfers via `regularRes_to_searchROBP` to `ajpuGtCNF_regularRes_exp_lower_bound` and proves
     `regularRes_strictly_p_dominated_by_dagRes` (`RegularRes ⊊_p DAGRes`).

4. **Complete Three-Tier Resolution Hierarchy (`complete_resolution_refinement_hierarchy`):**
   - Bundles `TreeRes ⊊_p RegularRes`, `RegularRes ↔ SearchROBP`, `RegularRes ⊊_p DAGRes`,
     and `DAGRes ⊊_p {CP, AC⁰[2]-Frege, Res(⊕)}` together with the `AC⁰`-Frege `PHP` lower bound.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RegularVsDAGResolution

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.OptimalProofSystems
open PNP.RegularResAndROBP
open PNP.OrderingPrincipleSeparation
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.AC0FregePHPLowerBound

/-! ## Section 1: Explicit Guard Map `ajpuRho` & Guarded Ordering Principle `ajpuGtCNF k` -/

/-- Number of elements `N = 27 * k` in the `k`-th explicit AJPU guarded ordering instance. -/
abbrev ajpuN (k : Nat) : Nat := 27 * k

private theorem memBool_eq_true_v3 {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => exact Iff.intro (fun h => by cases h) (fun h => by cases h)
  | cons y ys ih =>
      dsimp only [memBool, List.any_cons]
      constructor
      · intro h
        rcases (Bool.or_eq_true _ _).mp h with hxy | hys
        · exact (of_decide_eq_true hxy) ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem y (ih.mp hys)
      · intro h
        rcases List.mem_cons.mp h with rfl | hys
        · exact (Bool.or_eq_true _ _).mpr (Or.inl (decide_eq_true rfl))
        · exact (Bool.or_eq_true _ _).mpr (Or.inr (ih.mpr hys))

private theorem memBool_eq_false_v3 {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = false ↔ x ∉ xs := by
  cases hm : memBool x xs with
  | false =>
      exact Iff.intro
        (fun _ h => by have ht := memBool_eq_true_v3.mpr h; rw [hm] at ht; cases ht)
        (fun _ => rfl)
  | true =>
      exact Iff.intro
        (fun h => by cases h)
        (fun h => False.elim (h (memBool_eq_true_v3.mp hm)))

/-- Explicit deterministic guard map `ρ : (Fin N)³ → Fin (N * N)` for `N = 27 * k`:
uses `a / k` to select the `(bp, bq) ∈ {0,1,2}²` block pair and modular sums
`(b % (9*k) + a) % (9*k)`, `(c % (9*k) + a) % (9*k)` for offsets. -/
def ajpuRho (k : Nat) (a b c : Fin (ajpuN k)) : Fin (ajpuN k * ajpuN k) :=
  if hk : k = 0 then
    gtVar (ajpuN k) a b
  else
    let M := 9 * k
    have hMpos : 0 < M := by omega
    let code := a.val / k
    let bp := (code / 3) % 3
    let bq := code % 3
    let rp := (b.val % M + a.val) % M
    let rq := (c.val % M + a.val) % M
    have hbp : bp < 3 := Nat.mod_lt _ (by decide)
    have hbq : bq < 3 := Nat.mod_lt _ (by decide)
    have hrp : rp < M := Nat.mod_lt _ hMpos
    have hrq : rq < M := Nat.mod_lt _ hMpos
    have hbpM : bp * M ≤ 2 * M := Nat.mul_le_mul_right M (by omega)
    have hbqM : bq * M ≤ 2 * M := Nat.mul_le_mul_right M (by omega)
    gtVar (ajpuN k)
      ⟨bp * M + rp, by dsimp only [ajpuN, M] at *; omega⟩
      ⟨bq * M + rq, by dsimp only [ajpuN, M] at *; omega⟩

private theorem add_mod_cancel_left {M r x : Nat} (hr : r < M) (hx : x < M) :
    ((r + M - x) % M + x) % M = r := by
  by_cases hxr : x ≤ r
  · have h1 : r + M - x = (r - x) + M := by omega
    have h2 : (r + M - x) % M = r - x := by
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h2]
    have h3 : r - x + x = r := by omega
    rw [h3, Nat.mod_eq_of_lt hr]
  · have h1 : r + M - x < M := by omega
    rw [Nat.mod_eq_of_lt h1]
    have h2 : r + M - x + x = r + M := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hr]

private theorem mod_sub_inj {M r x₁ x₂ : Nat} (hr : r < M) (hx₁ : x₁ < M) (hx₂ : x₂ < M)
    (heq : (r + M - x₁) % M = (r + M - x₂) % M) : x₁ = x₂ := by
  have h1 := add_mod_cancel_left hr hx₁
  have h2 := add_mod_cancel_left hr hx₂
  set y := (r + M - x₁) % M
  have hy : y < M := Nat.mod_lt _ (by omega)
  rw [← heq] at h2
  have hmodEq : (y + x₁) % M = (y + x₂) % M := h1.trans h2.symm
  by_cases hlt1 : y + x₁ < M
  · by_cases hlt2 : y + x₂ < M
    · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmodEq; omega
    · have h2' : (y + x₂) % M = y + x₂ - M := by
        have hsp : y + x₂ = (y + x₂ - M) + M := by omega
        conv_lhs => rw [hsp]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt hlt1, h2'] at hmodEq; omega
  · by_cases hlt2 : y + x₂ < M
    · have h1' : (y + x₁) % M = y + x₁ - M := by
        have hsp : y + x₁ = (y + x₁ - M) + M := by omega
        conv_lhs => rw [hsp]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1', Nat.mod_eq_of_lt hlt2] at hmodEq; omega
    · have h1' : (y + x₁) % M = y + x₁ - M := by
        have hsp : y + x₁ = (y + x₁ - M) + M := by omega
        conv_lhs => rw [hsp]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2' : (y + x₂) % M = y + x₂ - M := by
        have hsp : y + x₂ = (y + x₂ - M) + M := by omega
        conv_lhs => rw [hsp]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1', h2'] at hmodEq; omega

/-- **Constructive Deterministic Covering Lemma (AJPU Lemma 3.9 without Probability):**
Whenever `3 * S.length < k` (`1 ≤ k`), for every target variable `gtVar (ajpuN k) p q`,
there exist three fresh elements `a, b, c ∉ S` with `a.val < b.val < c.val` and
`ajpuRho k a b c = gtVar (ajpuN k) p q`. -/
theorem ajpuRho_exists_fresh_triple {k : Nat} (hk : 1 ≤ k) (S : List (Fin (ajpuN k)))
    (hS : 3 * S.length < k) (p q : Fin (ajpuN k)) :
    ∃ a b c : Fin (ajpuN k),
      a ∉ S ∧ b ∉ S ∧ c ∉ S ∧ a.val < b.val ∧ b.val < c.val ∧
      ajpuRho k a b c = gtVar (ajpuN k) p q := by
  let M := 9 * k
  have hMpos : 0 < M := by omega
  let bp := p.val / M
  let bq := q.val / M
  have hbp : bp < 3 := by
    have : p.val < M * 3 := by have := p.isLt; dsimp only [ajpuN, M] at *; omega
    by_cases hlt : bp < 3
    · exact hlt
    · exfalso
      have hmul : M * 3 ≤ M * bp := Nat.mul_le_mul_left M (Nat.le_of_not_lt hlt)
      have hdm : M * bp + p.val % M = p.val := Nat.div_add_mod p.val M
      omega
  have hbq : bq < 3 := by
    have : q.val < M * 3 := by have := q.isLt; dsimp only [ajpuN, M] at *; omega
    by_cases hlt : bq < 3
    · exact hlt
    · exfalso
      have hmul : M * 3 ≤ M * bq := Nat.mul_le_mul_left M (Nat.le_of_not_lt hlt)
      have hdm : M * bq + q.val % M = q.val := Nat.div_add_mod q.val M
      omega
  let code := 3 * bp + bq
  have hcode : code < 9 := by omega
  let fa : Fin k → Fin (ajpuN k) := fun t =>
    ⟨code * k + t.val, by
      have h1 : (code + 1) * k ≤ 9 * k := Nat.mul_le_mul_right k hcode
      rw [Nat.add_mul, Nat.one_mul] at h1
      dsimp only [ajpuN]; omega⟩
  have hfa_lt_M : ∀ t : Fin k, (fa t).val < M := fun t => by
    dsimp only [fa, M]
    have h1 : (code + 1) * k ≤ 9 * k := Nat.mul_le_mul_right k hcode
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  let fb : Fin k → Fin (ajpuN k) := fun t =>
    ⟨M + (p.val % M + M - (fa t).val) % M, by
      have hmod : (p.val % M + M - (fa t).val) % M < M := Nat.mod_lt _ hMpos
      dsimp only [ajpuN, M] at *; omega⟩
  let fc : Fin k → Fin (ajpuN k) := fun t =>
    ⟨2 * M + (q.val % M + M - (fa t).val) % M, by
      have hmod : (q.val % M + M - (fa t).val) % M < M := Nat.mod_lt _ hMpos
      dsimp only [ajpuN, M] at *; omega⟩
  have hfa_inj : ∀ t₁ t₂ : Fin k, fa t₁ = fa t₂ → t₁ = t₂ := fun t₁ t₂ h => by
    have hv := congrArg Fin.val h
    dsimp only [fa] at hv
    exact Fin.ext (by omega)
  have hfb_inj : ∀ t₁ t₂ : Fin k, fb t₁ = fb t₂ → t₁ = t₂ := fun t₁ t₂ h => by
    have hv := congrArg Fin.val h
    dsimp only [fb] at hv
    have heqM : (p.val % M + M - (fa t₁).val) % M = (p.val % M + M - (fa t₂).val) % M := by omega
    have hxa := mod_sub_inj (Nat.mod_lt p.val hMpos) (hfa_lt_M t₁) (hfa_lt_M t₂) heqM
    exact hfa_inj t₁ t₂ (Fin.ext hxa)
  have hfc_inj : ∀ t₁ t₂ : Fin k, fc t₁ = fc t₂ → t₁ = t₂ := fun t₁ t₂ h => by
    have hv := congrArg Fin.val h
    dsimp only [fc] at hv
    have heqM : (q.val % M + M - (fa t₁).val) % M = (q.val % M + M - (fa t₂).val) % M := by omega
    have hxa := mod_sub_inj (Nat.mod_lt q.val hMpos) (hfa_lt_M t₁) (hfa_lt_M t₂) heqM
    exact hfa_inj t₁ t₂ (Fin.ext hxa)
  let good := (List.finRange k).filter fun t =>
    !memBool (fa t) S && !memBool (fb t) S && !memBool (fc t) S
  cases hg : good with
  | cons t _ =>
      have ht_mem : t ∈ good := hg ▸ List.mem_cons_self
      have hf := (List.mem_filter.mp ht_mem).2
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hf
      have ha_nin : fa t ∉ S := memBool_eq_false_v3.mp hf.1.1
      have hb_nin : fb t ∉ S := memBool_eq_false_v3.mp hf.1.2
      have hc_nin : fc t ∉ S := memBool_eq_false_v3.mp hf.2
      have hab : (fa t).val < (fb t).val := by
        have h1 := hfa_lt_M t
        dsimp only [fb]; omega
      have hbc : (fb t).val < (fc t).val := by
        have h1 : (p.val % M + M - (fa t).val) % M < M := Nat.mod_lt _ hMpos
        dsimp only [fb, fc]; omega
      refine ⟨fa t, fb t, fc t, ha_nin, hb_nin, hc_nin, hab, hbc, ?_⟩
      have hk0 : k ≠ 0 := by omega
      dsimp only [ajpuRho]
      split
      · next h => exact absurd h hk0
      · next _ =>
          have hdiv_a : (fa t).val / k = code := by
            dsimp only [fa]
            rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt t.isLt, Nat.add_zero]
          have hbp_eq : ((fa t).val / k / 3) % 3 = bp := by
            rw [hdiv_a]; dsimp only [code]
            rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hbq, Nat.add_zero, Nat.mod_eq_of_lt hbp]
          have hbq_eq : ((fa t).val / k) % 3 = bq := by
            rw [hdiv_a]; dsimp only [code]
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hbq]
          have hrp_eq : ((fb t).val % M + (fa t).val) % M = p.val % M := by
            have hbm : (fb t).val % M = (p.val % M + M - (fa t).val) % M := by
              dsimp only [fb]
              rw [Nat.add_mod_left, Nat.mod_mod]
            rw [hbm]
            exact add_mod_cancel_left (Nat.mod_lt p.val hMpos) (hfa_lt_M t)
          have hrq_eq : ((fc t).val % M + (fa t).val) % M = q.val % M := by
            have hcm : (fc t).val % M = (q.val % M + M - (fa t).val) % M := by
              dsimp only [fc]
              have h2m : 2 * M = M + M := by omega
              rw [h2m, Nat.add_assoc, Nat.add_mod_left, Nat.add_mod_left, Nat.mod_mod]
            rw [hcm]
            exact add_mod_cancel_left (Nat.mod_lt q.val hMpos) (hfa_lt_M t)
          congr 1
          · apply Fin.ext
            dsimp only
            rw [hbp_eq, hrp_eq]
            dsimp only [bp]
            rw [Nat.mul_comm]
            exact Nat.div_add_mod p.val M
          · apply Fin.ext
            dsimp only
            rw [hbq_eq, hrq_eq]
            dsimp only [bq]
            rw [Nat.mul_comm]
            exact Nat.div_add_mod q.val M
  | nil =>
      exfalso
      let badA := (List.finRange k).filter fun t => memBool (fa t) S
      let badB := (List.finRange k).filter fun t => memBool (fb t) S
      let badC := (List.finRange k).filter fun t => memBool (fc t) S
      have hlenA : badA.length ≤ S.length := by
        have hnd : (badA.map fa).Nodup :=
          ((List.nodup_finRange k).filter _).map hfa_inj
        have hsub : ∀ x ∈ badA.map fa, x ∈ S := fun x hx => by
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
          exact memBool_eq_true_v3.mp (List.mem_filter.mp ht).2
        have hle := PigeonholeTreeResolution.nodup_length_le_of_subset _ _ hnd hsub
        rwa [List.length_map] at hle
      have hlenB : badB.length ≤ S.length := by
        have hnd : (badB.map fb).Nodup :=
          ((List.nodup_finRange k).filter _).map hfb_inj
        have hsub : ∀ x ∈ badB.map fb, x ∈ S := fun x hx => by
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
          exact memBool_eq_true_v3.mp (List.mem_filter.mp ht).2
        have hle := PigeonholeTreeResolution.nodup_length_le_of_subset _ _ hnd hsub
        rwa [List.length_map] at hle
      have hlenC : badC.length ≤ S.length := by
        have hnd : (badC.map fc).Nodup :=
          ((List.nodup_finRange k).filter _).map hfc_inj
        have hsub : ∀ x ∈ badC.map fc, x ∈ S := fun x hx => by
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
          exact memBool_eq_true_v3.mp (List.mem_filter.mp ht).2
        have hle := PigeonholeTreeResolution.nodup_length_le_of_subset _ _ hnd hsub
        rwa [List.length_map] at hle
      have hcov : ∀ t ∈ List.finRange k, t ∈ badA ++ badB ++ badC := fun t ht => by
        cases ha : memBool (fa t) S with
        | true =>
            exact List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.mpr ⟨ht, ha⟩))
        | false =>
            cases hb : memBool (fb t) S with
            | true =>
                exact List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨ht, hb⟩))
            | false =>
                cases hc : memBool (fc t) S with
                | true =>
                    exact List.mem_append_right _ (List.mem_filter.mpr ⟨ht, hc⟩)
                | false =>
                    exfalso
                    have hin : t ∈ good := List.mem_filter.mpr ⟨ht, by
                      simp only [ha, hb, hc, Bool.not_false, Bool.and_self]⟩
                    rw [hg] at hin; cases hin
      have hle := PigeonholeTreeResolution.nodup_length_le_of_subset
        (List.finRange k) (badA ++ badB ++ badC) (List.nodup_finRange k) hcov
      simp only [List.length_finRange, List.length_append] at hle
      omega

/-- Totality clause `x_{i, j} ∨ x_{j, i}` for `i ≠ j`. -/
def gtTotClause (n : Nat) (i j : Fin n) : Clause (n * n) :=
  [⟨gtVar n i j, true⟩, ⟨gtVar n j i, true⟩]

/-- All totality clauses `x_{i, j} ∨ x_{j, i}` (`i ≠ j`) over `n` elements. -/
def gtTotClauses (n : Nat) : CNF (n * n) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter (fun j => decide (j ≠ i))).map fun j => gtTotClause n i j

/-- Positive guarded 3-cycle clause `¬x_{a,b} ∨ ¬x_{b,c} ∨ ¬x_{c,a} ∨ ρ(a,b,c)`. -/
def ajpuCyclePos (k : Nat) (a b c : Fin (ajpuN k)) : Clause (ajpuN k * ajpuN k) :=
  [⟨gtVar (ajpuN k) a b, false⟩, ⟨gtVar (ajpuN k) b c, false⟩,
   ⟨gtVar (ajpuN k) c a, false⟩, ⟨ajpuRho k a b c, true⟩]

/-- Negative guarded 3-cycle clause `¬x_{a,b} ∨ ¬x_{b,c} ∨ ¬x_{c,a} ∨ ¬ρ(a,b,c)`. -/
def ajpuCycleNeg (k : Nat) (a b c : Fin (ajpuN k)) : Clause (ajpuN k * ajpuN k) :=
  [⟨gtVar (ajpuN k) a b, false⟩, ⟨gtVar (ajpuN k) b c, false⟩,
   ⟨gtVar (ajpuN k) c a, false⟩, ⟨ajpuRho k a b c, false⟩]

/-- All canonical guarded 3-cycle clauses (`a < b`, `a < c`, `b ≠ c`) of `ajpuGtCNF k`. -/
def ajpuCycleClauses (k : Nat) : CNF (ajpuN k * ajpuN k) :=
  (List.finRange (ajpuN k)).flatMap fun a =>
    ((List.finRange (ajpuN k)).filter (fun b => decide (a.val < b.val))).flatMap fun b =>
      ((List.finRange (ajpuN k)).filter (fun c => decide (a.val < c.val) && decide (b ≠ c))).flatMap
        fun c => [ajpuCyclePos k a b c, ajpuCycleNeg k a b c]

/-- The explicit AJPU Guarded Total Ordering Principle `GT'_{27k, ρ}` over `(27 * k)^2` variables. -/
def ajpuGtCNF (k : Nat) : CNF (ajpuN k * ajpuN k) :=
  gtAsymClauses (ajpuN k) ++ gtTotClauses (ajpuN k) ++
  gtNoMaxClauses (ajpuN k) ++ ajpuCycleClauses k

/-- Compiled `FiniteSearch.Formula` of `ajpuGtCNF k`. -/
def ajpuGtFormula (k : Nat) : Formula (ajpuN k * ajpuN k) :=
  (ajpuGtCNF k).toFormula

/-- Membership of `gtAsymClause (ajpuN k) i j` (`i ≠ j`) in `ajpuGtCNF k`. -/
theorem gtAsymClause_mem_ajpuGtCNF {k : Nat} {i j : Fin (ajpuN k)} (hne : i ≠ j) :
    gtAsymClause (ajpuN k) i j ∈ ajpuGtCNF k := by
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
  refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
  refine List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hne.symm⟩, rfl⟩

/-- Membership of `gtTotClause (ajpuN k) i j` (`i ≠ j`) in `ajpuGtCNF k`. -/
theorem gtTotClause_mem_ajpuGtCNF {k : Nat} {i j : Fin (ajpuN k)} (hne : i ≠ j) :
    gtTotClause (ajpuN k) i j ∈ ajpuGtCNF k := by
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
  refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
  refine List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hne.symm⟩, rfl⟩

/-- Membership of `gtNoMaxClause (ajpuN k) i` in `ajpuGtCNF k`. -/
theorem gtNoMaxClause_mem_ajpuGtCNF {k : Nat} (i : Fin (ajpuN k)) :
    gtNoMaxClause (ajpuN k) i ∈ ajpuGtCNF k :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))

/-- Membership of `ajpuCyclePos k a b c` (`a < b`, `a < c`, `b ≠ c`) in `ajpuGtCNF k`. -/
theorem ajpuCyclePos_mem_ajpuGtCNF {k : Nat} {a b c : Fin (ajpuN k)}
    (hab : a.val < b.val) (hac : a.val < c.val) (hbc : b ≠ c) :
    ajpuCyclePos k a b c ∈ ajpuGtCNF k := by
  refine List.mem_append_right _ ?_
  refine List.mem_flatMap.mpr ⟨a, List.mem_finRange a, ?_⟩
  refine List.mem_flatMap.mpr ⟨b, List.mem_filter.mpr ⟨List.mem_finRange b, decide_eq_true hab⟩, ?_⟩
  refine List.mem_flatMap.mpr ⟨c, List.mem_filter.mpr ⟨List.mem_finRange c, ?_⟩, List.mem_cons_self⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hac, hbc⟩

/-- Membership of `ajpuCycleNeg k a b c` (`a < b`, `a < c`, `b ≠ c`) in `ajpuGtCNF k`. -/
theorem ajpuCycleNeg_mem_ajpuGtCNF {k : Nat} {a b c : Fin (ajpuN k)}
    (hab : a.val < b.val) (hac : a.val < c.val) (hbc : b ≠ c) :
    ajpuCycleNeg k a b c ∈ ajpuGtCNF k := by
  refine List.mem_append_right _ ?_
  refine List.mem_flatMap.mpr ⟨a, List.mem_finRange a, ?_⟩
  refine List.mem_flatMap.mpr ⟨b, List.mem_filter.mpr ⟨List.mem_finRange b, decide_eq_true hab⟩, ?_⟩
  refine List.mem_flatMap.mpr
    ⟨c, List.mem_filter.mpr ⟨List.mem_finRange c, ?_⟩, List.mem_cons_of_mem _ List.mem_cons_self⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hac, hbc⟩

/-! ## Section 2: Polynomial `O(k^3)` General DAG Resolution Refutation of `ajpuGtCNF k` -/

/-- Rotate any distinct triple `(i, j, l)` to its unique cyclic shift `(a, b, c)` with minimal `a`. -/
def canonCyclicTriple {n : Nat} (i j l : Fin n) : Fin n × Fin n × Fin n :=
  if i.val < j.val && i.val < l.val then (i, j, l)
  else if j.val < l.val then (j, l, i)
  else (l, i, j)

private theorem canonCyclicTriple_spec {n : Nat} {i j l : Fin n}
    (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) :
    let (a, b, c) := canonCyclicTriple i j l
    a.val < b.val ∧ a.val < c.val ∧ b ≠ c ∧
    (∀ lt : Lit (n * n),
      lt ∈ [⟨gtVar n a b, false⟩, ⟨gtVar n b c, false⟩, ⟨gtVar n c a, false⟩] ↔
      lt ∈ [⟨gtVar n i j, false⟩, ⟨gtVar n j l, false⟩, ⟨gtVar n l i, false⟩]) := by
  have hne_ij : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hne_jl : j.val ≠ l.val := fun h => hjl (Fin.ext h)
  have hne_il : i.val ≠ l.val := fun h => hil (Fin.ext h)
  dsimp only [canonCyclicTriple]
  cases hb : (decide (i.val < j.val) && decide (i.val < l.val)) with
  | true =>
      have h1 : i.val < j.val ∧ i.val < l.val := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb; exact hb
      rw [ite_eq_left_iff.mpr fun h => absurd rfl h]
      exact ⟨h1.1, h1.2, hjl, fun _ => Iff.rfl⟩
  | false =>
      have h1 : ¬(i.val < j.val ∧ i.val < l.val) := fun h => by
        have ht : (decide (i.val < j.val) && decide (i.val < l.val)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h
        rw [ht] at hb; cases hb
      rw [ite_eq_right_iff.mpr fun h => Bool.noConfusion h]
      by_cases h2 : j.val < l.val
      · rw [ite_eq_left_iff.mpr fun h => absurd h2 h]
        dsimp only
        refine ⟨h2, by omega, hil.symm, fun lt => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro (rfl | rfl | rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl rfl
        · rintro (rfl | rfl | rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
      · rw [ite_eq_right_iff.mpr fun h => absurd h h2]
        dsimp only
        refine ⟨by omega, by omega, hij, fun lt => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro (rfl | rfl | rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · rintro (rfl | rfl | rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl rfl

private structure TransCompileState (k : Nat) where
  steps : List (DAGResStep (ajpuN k * ajpuN k))
  idxMap : List Nat

private def compileGtAxiom (k : Nat) (base : Nat) (c : Clause (ajpuN k * ajpuN k)) :
    List (DAGResStep (ajpuN k * ajpuN k)) :=
  match c with
  | [⟨v₁, false⟩, ⟨v₂, false⟩, ⟨v₃, true⟩] =>
      let ij := decodeGtVar (ajpuN k) v₁
      let jl := decodeGtVar (ajpuN k) v₂
      let il := decodeGtVar (ajpuN k) v₃
      let i := ij.1
      let j := ij.2
      let l := jl.2
      if jl.1 = j ∧ il.1 = i ∧ il.2 = l ∧ i ≠ j ∧ j ≠ l ∧ i ≠ l then
        let abc := canonCyclicTriple i j l
        let a := abc.1
        let b := abc.2.1
        let c' := abc.2.2
        let cyc : Clause (ajpuN k * ajpuN k) :=
          [⟨gtVar (ajpuN k) a b, false⟩, ⟨gtVar (ajpuN k) b c', false⟩,
           ⟨gtVar (ajpuN k) c' a, false⟩]
        [ .axiomClause (ajpuCyclePos k a b c'),
          .axiomClause (ajpuCycleNeg k a b c'),
          .resolve (ajpuRho k a b c') base (base + 1) cyc,
          .axiomClause (gtTotClause (ajpuN k) l i),
          .resolve (gtVar (ajpuN k) l i) (base + 3) (base + 2) c ]
      else
        [.axiomClause c]
  | _ => [.axiomClause c]

private def compileGtStep (k : Nat) (st : TransCompileState k) :
    DAGResStep (ajpuN k * ajpuN k) → TransCompileState k
  | .axiomClause c =>
      let emitted := compileGtAxiom k st.steps.length c
      { steps := st.steps ++ emitted
        idxMap := st.idxMap ++ [st.steps.length + emitted.length - 1] }
  | .weaken idx c =>
      { steps := st.steps ++ [.weaken (st.idxMap.getD idx 0) c]
        idxMap := st.idxMap ++ [st.steps.length] }
  | .resolve v iL iR c =>
      { steps := st.steps ++ [.resolve v (st.idxMap.getD iL 0) (st.idxMap.getD iR 0) c]
        idxMap := st.idxMap ++ [st.steps.length] }

private def compileGtRun (k : Nat) (st : TransCompileState k) :
    List (DAGResStep (ajpuN k * ajpuN k)) → TransCompileState k
  | [] => st
  | s :: ss => compileGtRun k (compileGtStep k st s) ss

private theorem dagStepsValid_append_v3 {n : Nat} {cnf : CNF n}
    {s₁ s₂ : List (DAGResStep n)} :
    ∀ {prev : List (Clause n)},
      dagStepsValid cnf prev (s₁ ++ s₂) =
        (dagStepsValid cnf prev s₁ && dagStepsValid cnf (prev ++ s₁.map DAGResStep.clause) s₂) := by
  induction s₁ with
  | nil =>
      intro prev
      simp only [List.nil_append, dagStepsValid, List.map_nil, List.append_nil, Bool.true_and]
  | cons s ss ih =>
      intro prev
      simp only [List.cons_append, dagStepsValid, List.map_cons, ih, List.append_assoc,
        List.singleton_append, List.nil_append, Bool.and_assoc]

private theorem compileGtAxiom_valid (k : Nat) (prev : List (Clause (ajpuN k * ajpuN k)))
    (c : Clause (ajpuN k * ajpuN k)) (hc : c ∈ gtCNF (ajpuN k)) :
    let em := compileGtAxiom k prev.length c
    1 ≤ em.length ∧ em.length ≤ 5 ∧
    dagStepsValid (ajpuGtCNF k) prev em = true ∧
    (prev ++ em.map DAGResStep.clause).getD (prev.length + em.length - 1) [] = c := by
  dsimp only [gtCNF] at hc
  rcases List.mem_append.mp hc with hc12 | hcNM
  · rcases List.mem_append.mp hc12 with hcAsym | hcTrans
    · dsimp only [gtAsymClauses] at hcAsym
      obtain ⟨i, _, hj_mem⟩ := List.mem_flatMap.mp hcAsym
      obtain ⟨j, hjf, rfl⟩ := List.mem_map.mp hj_mem
      have hij : i ≠ j := (of_decide_eq_true (List.mem_filter.mp hjf).2).symm
      have hmem : gtAsymClause (ajpuN k) i j ∈ ajpuGtCNF k := gtAsymClause_mem_ajpuGtCNF hij
      dsimp only [gtAsymClause] at hmem
      dsimp only [compileGtAxiom, gtAsymClause]
      refine ⟨Nat.le_refl 1, by simp only [List.length_singleton]; omega, ?_, ?_⟩
      · simp only [dagStepsValid, DAGResStep.isValid, decide_eq_true hmem, Bool.and_true]
      · simp only [List.length_singleton, Nat.add_sub_cancel, List.map_singleton,
          DAGResStep.clause, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
        rfl
    · dsimp only [gtTransClauses] at hcTrans
      obtain ⟨i, _, hj_mem⟩ := List.mem_flatMap.mp hcTrans
      obtain ⟨j, hjf, hl_mem⟩ := List.mem_flatMap.mp hj_mem
      obtain ⟨l, hlf, rfl⟩ := List.mem_map.mp hl_mem
      have hij : i ≠ j := (of_decide_eq_true (List.mem_filter.mp hjf).2).symm
      have hlf2 := (List.mem_filter.mp hlf).2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hlf2
      have hil : i ≠ l := hlf2.1.symm
      have hjl : j ≠ l := hlf2.2.symm
      dsimp only [compileGtAxiom, gtTransClause]
      simp only [decodeGtVar_gtVar, hij, hjl, hil, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      let abc := canonCyclicTriple i j l
      let a := abc.1
      let b := abc.2.1
      let c' := abc.2.2
      obtain ⟨hab, hac, hbc, hcycIff⟩ := canonCyclicTriple_spec hij hjl hil
      have hposMem : ajpuCyclePos k a b c' ∈ ajpuGtCNF k := ajpuCyclePos_mem_ajpuGtCNF hab hac hbc
      have hnegMem : ajpuCycleNeg k a b c' ∈ ajpuGtCNF k := ajpuCycleNeg_mem_ajpuGtCNF hab hac hbc
      have htotMem : gtTotClause (ajpuN k) l i ∈ ajpuGtCNF k := gtTotClause_mem_ajpuGtCNF hil.symm
      refine ⟨by simp only [List.length_cons, List.length_nil]; omega,
        by simp only [List.length_cons, List.length_nil]; omega, ?_, ?_⟩
      · simp only [dagStepsValid, DAGResStep.isValid, DAGResStep.clause, Bool.and_eq_true,
          Bool.and_true, decide_eq_true htotMem, true_and]
        let p2 := prev ++ [ajpuCyclePos k a b c'] ++ [ajpuCycleNeg k a b c']
        have hget0 : p2[prev.length]? = some (ajpuCyclePos k a b c') := by
          dsimp only [p2]
          rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
        have hget1 : p2[prev.length + 1]? = some (ajpuCycleNeg k a b c') := by
          dsimp only [p2]
          rw [List.append_assoc, List.getElem?_append_right (by omega)]
          have hsub : prev.length + 1 - prev.length = 1 := by omega
          rw [hsub]; rfl
        refine ⟨decide_eq_true hposMem, decide_eq_true hnegMem, ?_, ?_⟩
        · dsimp only [p2, a, b, c', abc] at hget0 hget1
          rw [hget0, hget1]
          simp only [ajpuCyclePos, ajpuCycleNeg, Bool.and_eq_true, decide_eq_true_eq,
            List.mem_cons, List.not_mem_nil, or_false, List.all_cons, List.all_nil,
            Bool.or_eq_true, true_or, or_true, and_self]
        · let cyc : Clause (ajpuN k * ajpuN k) :=
            [⟨gtVar (ajpuN k) a b, false⟩, ⟨gtVar (ajpuN k) b c', false⟩,
             ⟨gtVar (ajpuN k) c' a, false⟩]
          let p4 := prev ++ [ajpuCyclePos k a b c'] ++ [ajpuCycleNeg k a b c'] ++ [cyc] ++
            [gtTotClause (ajpuN k) l i]
          have hget3 : p4[prev.length + 3]? = some (gtTotClause (ajpuN k) l i) := by
            dsimp only [p4]
            rw [List.append_assoc, List.append_assoc, List.append_assoc,
              List.getElem?_append_right (by omega)]
            have hsub : prev.length + 3 - prev.length = 3 := by omega
            rw [hsub]; rfl
          have hget2 : p4[prev.length + 2]? = some cyc := by
            dsimp only [p4]
            rw [List.append_assoc, List.append_assoc, List.append_assoc,
              List.getElem?_append_right (by omega)]
            have hsub : prev.length + 2 - prev.length = 2 := by omega
            rw [hsub]; rfl
          dsimp only [p4, a, b, c', abc, cyc] at hget3 hget2
          rw [hget3, hget2]
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
          refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
          · exact List.mem_cons_self
          · exact (hcycIff _).mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          · intro lt hlt
            simp only [gtTotClause, List.mem_cons, List.not_mem_nil, or_false] at hlt
            rcases hlt with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          · intro lt hlt
            have hlt' := (hcycIff lt).mp hlt
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt'
            rcases hlt' with rfl | rfl | rfl
            · exact Or.inr List.mem_cons_self
            · exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)
            · exact Or.inl rfl
      · simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
          DAGResStep.clause, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by omega)]
        have hsub : prev.length + 5 - 1 - prev.length = 4 := by omega
        rw [hsub]; rfl
  · dsimp only [gtNoMaxClauses] at hcNM
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hcNM
    have hmem : gtNoMaxClause (ajpuN k) i ∈ ajpuGtCNF k := gtNoMaxClause_mem_ajpuGtCNF i
    have hnoMatch : compileGtAxiom k prev.length (gtNoMaxClause (ajpuN k) i) =
        [.axiomClause (gtNoMaxClause (ajpuN k) i)] := by
      have hallTrue : ∀ lt ∈ gtNoMaxClause (ajpuN k) i, lt.sign = true := by
        intro lt hlt
        dsimp only [gtNoMaxClause] at hlt
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hlt
        rfl
      cases hcl : gtNoMaxClause (ajpuN k) i with
      | nil => rfl
      | cons l₁ r₁ =>
          have hs1 : l₁.sign = true := hallTrue l₁ (hcl ▸ List.mem_cons_self)
          cases l₁ with
          | mk v₁ s₁ =>
              dsimp only at hs1; subst hs1
              rfl
    rw [hnoMatch]
    refine ⟨Nat.le_refl 1, by simp only [List.length_singleton]; omega, ?_, ?_⟩
    · simp only [dagStepsValid, DAGResStep.isValid, decide_eq_true hmem, Bool.and_true]
    · simp only [List.length_singleton, Nat.add_sub_cancel, List.map_singleton,
        DAGResStep.clause, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
      rfl

private theorem compileGtRun_inv (k : Nat) (ss : List (DAGResStep (ajpuN k * ajpuN k))) :
    ∀ (prevSrc : List (Clause (ajpuN k * ajpuN k))) (st : TransCompileState k),
      st.idxMap.length = prevSrc.length →
      st.steps.length ≤ 5 * prevSrc.length →
      dagStepsValid (ajpuGtCNF k) [] st.steps = true →
      (∀ i < prevSrc.length, st.idxMap.getD i 0 < st.steps.length) →
      (∀ i < prevSrc.length,
        (st.steps.map DAGResStep.clause).getD (st.idxMap.getD i 0) [] = prevSrc.getD i []) →
      dagStepsValid (gtCNF (ajpuN k)) prevSrc ss = true →
      let st' := compileGtRun k st ss
      st'.idxMap.length = prevSrc.length + ss.length ∧
      st'.steps.length ≤ 5 * (prevSrc.length + ss.length) ∧
      dagStepsValid (ajpuGtCNF k) [] st'.steps = true ∧
      (∀ i < prevSrc.length + ss.length, st'.idxMap.getD i 0 < st'.steps.length) ∧
      (∀ i < prevSrc.length + ss.length,
        (st'.steps.map DAGResStep.clause).getD (st'.idxMap.getD i 0) [] =
          (prevSrc ++ ss.map DAGResStep.clause).getD i []) := by
  induction ss with
  | nil =>
      intro prevSrc st hml hsl hv hlt heq _
      simp only [compileGtRun, List.length_nil, Nat.add_zero, List.map_nil, List.append_nil]
      exact ⟨hml, hsl, hv, hlt, heq⟩
  | cons s ss ih =>
      intro prevSrc st hml hsl hv hlt heq hdv
      simp only [dagStepsValid, Bool.and_eq_true] at hdv
      let st1 := compileGtStep k st s
      let prevC := st.steps.map DAGResStep.clause
      have hprevLen : prevC.length = st.steps.length := List.length_map _
      have hstep :
          st1.idxMap.length = prevSrc.length + 1 ∧
          st1.steps.length ≤ 5 * (prevSrc.length + 1) ∧
          dagStepsValid (ajpuGtCNF k) [] st1.steps = true ∧
          (∀ i < prevSrc.length + 1, st1.idxMap.getD i 0 < st1.steps.length) ∧
          (∀ i < prevSrc.length + 1,
            (st1.steps.map DAGResStep.clause).getD (st1.idxMap.getD i 0) [] =
              (prevSrc ++ [s.clause]).getD i []) := by
        cases s with
        | axiomClause c =>
            have hc : c ∈ gtCNF (ajpuN k) := of_decide_eq_true hdv.1
            have hax := compileGtAxiom_valid k prevC c hc
            rw [hprevLen] at hax
            obtain ⟨hge1, hle5, haxV, haxLast⟩ := hax
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · simp only [st1, compileGtStep, List.length_append, List.length_singleton, hml]
            · simp only [st1, compileGtStep, List.length_append]; omega
            · dsimp only [st1, compileGtStep]
              rw [dagStepsValid_append_v3, hv, Bool.true_and, List.nil_append]
              exact haxV
            · intro i hi
              dsimp only [st1, compileGtStep]
              by_cases hlti : i < prevSrc.length
              · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hml]; exact hlti),
                  ← List.getD_eq_getElem?_getD, List.length_append]
                have := hlt i hlti; omega
              · have heqi : i = prevSrc.length := by omega
                subst heqi
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hml]),
                  hml, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, List.length_append]
                omega
            · intro i hi
              dsimp only [st1, compileGtStep, DAGResStep.clause]
              rw [List.map_append]
              by_cases hlti : i < prevSrc.length
              · have h1 : (st.idxMap ++ [st.steps.length + (compileGtAxiom k st.steps.length c).length - 1]).getD i 0 =
                    st.idxMap.getD i 0 := by
                  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                    List.getElem?_append_left (by rw [hml]; exact hlti)]
                rw [h1]
                have h2 : (prevSrc ++ [c]).getD i [] = prevSrc.getD i [] := by
                  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                    List.getElem?_append_left hlti]
                rw [h2]
                have h3 : (st.steps.map DAGResStep.clause ++
                    (compileGtAxiom k st.steps.length c).map DAGResStep.clause).getD (st.idxMap.getD i 0) [] =
                    (st.steps.map DAGResStep.clause).getD (st.idxMap.getD i 0) [] := by
                  rw [List.getD_eq_getElem?_getD,
                    List.getElem?_append_left (by rw [List.length_map]; exact hlt i hlti),
                    ← List.getD_eq_getElem?_getD]
                rw [h3]
                exact heq i hlti
              · have heqi : i = prevSrc.length := by omega
                subst heqi
                have h1 : (st.idxMap ++
                    [st.steps.length + (compileGtAxiom k st.steps.length c).length - 1]).getD
                    prevSrc.length 0 =
                    st.steps.length + (compileGtAxiom k st.steps.length c).length - 1 := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hml]),
                    hml, Nat.sub_self, List.getElem?_cons_zero]; rfl
                have h2 : (prevSrc ++ [c]).getD prevSrc.length [] = c := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
                    Nat.sub_self, List.getElem?_cons_zero]; rfl
                rw [h1, h2]
                exact haxLast
        | weaken idx c =>
            dsimp only [DAGResStep.isValid] at hdv
            rcases hget : prevSrc[idx]? with _ | c₀
            · rw [hget] at hdv; cases hdv.1
            · rw [hget] at hdv
              have hidxLt : idx < prevSrc.length := (List.getElem?_eq_some_iff.mp hget).1
              have hc0Eq : prevSrc.getD idx [] = c₀ := by
                rw [List.getD_eq_getElem?_getD, hget]; rfl
              let jIdx := st.idxMap.getD idx 0
              have hjLt : jIdx < prevC.length := by rw [hprevLen]; exact hlt idx hidxLt
              have hgetP : prevC[jIdx]? = some c₀ := by
                have h1 : prevC.getD jIdx [] = c₀ := (heq idx hidxLt).trans hc0Eq
                rw [List.getElem?_eq_getElem hjLt]
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjLt] at h1
                exact congrArg some h1
              refine ⟨?_, ?_, ?_, ?_, ?_⟩
              · simp only [st1, compileGtStep, List.length_append, List.length_singleton, hml]
              · simp only [st1, compileGtStep, List.length_append, List.length_singleton]; omega
              · dsimp only [st1, compileGtStep]
                rw [dagStepsValid_append_v3, hv, Bool.true_and, List.nil_append]
                simp only [dagStepsValid, DAGResStep.isValid, Bool.and_true]
                dsimp only [prevC, jIdx] at hgetP
                rw [hgetP]; exact hdv.1
              · intro i hi
                dsimp only [st1, compileGtStep]
                by_cases hlti : i < prevSrc.length
                · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hml]; exact hlti),
                    ← List.getD_eq_getElem?_getD, List.length_append, List.length_singleton]
                  have := hlt i hlti; omega
                · have heqi : i = prevSrc.length := by omega
                  subst heqi
                  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hml]),
                    hml, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some,
                    List.length_append, List.length_singleton]; omega
              · intro i hi
                dsimp only [st1, compileGtStep, DAGResStep.clause]
                rw [List.map_append, List.map_singleton]
                dsimp only [DAGResStep.clause]
                by_cases hlti : i < prevSrc.length
                · have h1 : (st.idxMap ++ [st.steps.length]).getD i 0 = st.idxMap.getD i 0 := by
                    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                      List.getElem?_append_left (by rw [hml]; exact hlti)]
                  have h2 : (prevSrc ++ [c]).getD i [] = prevSrc.getD i [] := by
                    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                      List.getElem?_append_left hlti]
                  have h3 : (st.steps.map DAGResStep.clause ++ [c]).getD (st.idxMap.getD i 0) [] =
                      (st.steps.map DAGResStep.clause).getD (st.idxMap.getD i 0) [] := by
                    rw [List.getD_eq_getElem?_getD,
                      List.getElem?_append_left (by rw [List.length_map]; exact hlt i hlti),
                      ← List.getD_eq_getElem?_getD]
                  rw [h1, h2, h3]; exact heq i hlti
                · have heqi : i = prevSrc.length := by omega
                  subst heqi
                  have h1 : (st.idxMap ++ [st.steps.length]).getD prevSrc.length 0 = st.steps.length := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hml]),
                      hml, Nat.sub_self, List.getElem?_cons_zero]; rfl
                  have h2 : (prevSrc ++ [c]).getD prevSrc.length [] = c := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
                      Nat.sub_self, List.getElem?_cons_zero]; rfl
                  rw [h1, h2, List.getD_eq_getElem?_getD,
                    List.getElem?_append_right (by rw [List.length_map]),
                    List.length_map, Nat.sub_self, List.getElem?_cons_zero]; rfl
        | resolve v iL iR c =>
            dsimp only [DAGResStep.isValid] at hdv
            rcases hL : prevSrc[iL]? with _ | cL
            · rw [hL] at hdv; cases hdv.1
            · rcases hR : prevSrc[iR]? with _ | cR
              · rw [hL, hR] at hdv; cases hdv.1
              · rw [hL, hR] at hdv
                have hiLLt : iL < prevSrc.length := (List.getElem?_eq_some_iff.mp hL).1
                have hiRLt : iR < prevSrc.length := (List.getElem?_eq_some_iff.mp hR).1
                let jL := st.idxMap.getD iL 0
                let jR := st.idxMap.getD iR 0
                have hjLLt : jL < prevC.length := by rw [hprevLen]; exact hlt iL hiLLt
                have hjRLt : jR < prevC.length := by rw [hprevLen]; exact hlt iR hiRLt
                have hgetPL : prevC[jL]? = some cL := by
                  have h1 : prevC.getD jL [] = cL := (heq iL hiLLt).trans (by rw [List.getD_eq_getElem?_getD, hL]; rfl)
                  rw [List.getElem?_eq_getElem hjLLt]
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjLLt] at h1
                  exact congrArg some h1
                have hgetPR : prevC[jR]? = some cR := by
                  have h1 : prevC.getD jR [] = cR := (heq iR hiRLt).trans (by rw [List.getD_eq_getElem?_getD, hR]; rfl)
                  rw [List.getElem?_eq_getElem hjRLt]
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjRLt] at h1
                  exact congrArg some h1
                refine ⟨?_, ?_, ?_, ?_, ?_⟩
                · simp only [st1, compileGtStep, List.length_append, List.length_singleton, hml]
                · simp only [st1, compileGtStep, List.length_append, List.length_singleton]; omega
                · dsimp only [st1, compileGtStep]
                  rw [dagStepsValid_append_v3, hv, Bool.true_and, List.nil_append]
                  simp only [dagStepsValid, DAGResStep.isValid, Bool.and_true]
                  dsimp only [prevC, jL, jR] at hgetPL hgetPR
                  rw [hgetPL, hgetPR]; exact hdv.1
                · intro i hi
                  dsimp only [st1, compileGtStep]
                  by_cases hlti : i < prevSrc.length
                  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hml]; exact hlti),
                      ← List.getD_eq_getElem?_getD, List.length_append, List.length_singleton]
                    have := hlt i hlti; omega
                  · have heqi : i = prevSrc.length := by omega
                    subst heqi
                    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hml]),
                      hml, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some,
                      List.length_append, List.length_singleton]; omega
                · intro i hi
                  dsimp only [st1, compileGtStep, DAGResStep.clause]
                  rw [List.map_append, List.map_singleton]
                  dsimp only [DAGResStep.clause]
                  by_cases hlti : i < prevSrc.length
                  · have h1 : (st.idxMap ++ [st.steps.length]).getD i 0 = st.idxMap.getD i 0 := by
                      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                        List.getElem?_append_left (by rw [hml]; exact hlti)]
                    have h2 : (prevSrc ++ [c]).getD i [] = prevSrc.getD i [] := by
                      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                        List.getElem?_append_left hlti]
                    have h3 : (st.steps.map DAGResStep.clause ++ [c]).getD (st.idxMap.getD i 0) [] =
                        (st.steps.map DAGResStep.clause).getD (st.idxMap.getD i 0) [] := by
                      rw [List.getD_eq_getElem?_getD,
                        List.getElem?_append_left (by rw [List.length_map]; exact hlt i hlti),
                        ← List.getD_eq_getElem?_getD]
                    rw [h1, h2, h3]; exact heq i hlti
                  · have heqi : i = prevSrc.length := by omega
                    subst heqi
                    have h1 : (st.idxMap ++ [st.steps.length]).getD prevSrc.length 0 = st.steps.length := by
                      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hml]),
                        hml, Nat.sub_self, List.getElem?_cons_zero]; rfl
                    have h2 : (prevSrc ++ [c]).getD prevSrc.length [] = c := by
                      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
                        Nat.sub_self, List.getElem?_cons_zero]; rfl
                    rw [h1, h2, List.getD_eq_getElem?_getD,
                      List.getElem?_append_right (by rw [List.length_map]),
                      List.length_map, Nat.sub_self, List.getElem?_cons_zero]; rfl
      obtain ⟨hml1, hsl1, hv1, hlt1, heq1⟩ := hstep
      have hlenP1 : (prevSrc ++ [s.clause]).length = prevSrc.length + 1 := by
        simp only [List.length_append, List.length_singleton]
      have hrec := ih (prevSrc ++ [s.clause]) st1 (by rw [hlenP1]; exact hml1)
        (by rw [hlenP1]; exact hsl1) hv1 (by rw [hlenP1]; exact hlt1)
        (by rw [hlenP1]; exact heq1) hdv.2
      simp only [hlenP1, List.append_assoc, List.singleton_append] at hrec
      simpa only [compileGtRun, List.length_cons, List.map_cons, Nat.add_assoc, Nat.add_comm 1] using hrec

/-- **AJPU Polynomial `O(k^3)` General DAG Resolution Upper Bound:**
For every `k ≥ 1`, `ajpuGtCNF k` (`N = 27 * k` elements) admits a general `DAGResProof` of size
`≤ 300000 * k ^ 3` (re-resolving guard variables across distinct branches). -/
theorem ajpuGtCNF_dagRes_poly_refutation (k : Nat) (hk : 1 ≤ k) :
    ∃ π : DAGResProof (ajpuGtCNF k), π.size ≤ 300000 * k ^ 3 := by
  have hN : 1 ≤ ajpuN k := by dsimp only [ajpuN]; omega
  obtain ⟨π0, hsz0⟩ := gtCNF_regularRes_poly_refutation (ajpuN k) hN
  let st := compileGtRun k ⟨[], []⟩ π0.steps
  have hinv := compileGtRun_inv k π0.steps [] ⟨[], []⟩ rfl (Nat.le_refl 0) rfl
    (fun _ h => by cases h) (fun _ h => by cases h) π0.valid
  have hpos : 0 < π0.steps.length := List.length_pos_of_ne_nil π0.nonempty
  let lastIdx := st.idxMap.getD (π0.steps.length - 1) 0
  have hlastLt : lastIdx < st.steps.length := hinv.2.2.2.1 (π0.steps.length - 1) (by omega)
  have hlastClause : (st.steps.map DAGResStep.clause).getD lastIdx [] = [] := by
    have h1 := hinv.2.2.2.2 (π0.steps.length - 1) (by omega)
    simp only [List.nil_append] at h1
    let cs := π0.steps.map DAGResStep.clause
    have hget : cs[π0.steps.length - 1]? = some (π0.steps.getLast π0.nonempty).clause := by
      dsimp only [cs]
      rw [List.getElem?_map, List.getLast_eq_getElem, List.getElem?_eq_getElem (by omega)]; rfl
    have h2 : cs.getD (π0.steps.length - 1) [] = [] := by
      rw [List.getD_eq_getElem?_getD, hget, π0.last_nil]; rfl
    exact h1.trans h2
  let finalSteps := st.steps ++ [.weaken lastIdx []]
  have hfinalValid : dagStepsValid (ajpuGtCNF k) [] finalSteps = true := by
    dsimp only [finalSteps]
    rw [dagStepsValid_append_v3, hinv.2.2.1, Bool.true_and, List.nil_append]
    simp only [dagStepsValid, DAGResStep.isValid, Bool.and_true]
    let sc := st.steps.map DAGResStep.clause
    have hget : sc[lastIdx]? = some [] := by
      have hl : lastIdx < sc.length := by dsimp only [sc]; rw [List.length_map]; exact hlastLt
      rw [List.getElem?_eq_getElem hl]
      change sc.getD lastIdx [] = [] at hlastClause
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl] at hlastClause
      exact congrArg some hlastClause
    dsimp only [sc] at hget
    rw [hget]; rfl
  have hne : finalSteps ≠ [] := by
    dsimp only [finalSteps]; intro h
    have hl := congrArg List.length h
    simp only [List.length_append, List.length_singleton, List.length_nil] at hl
    omega
  have hlastNil : (finalSteps.getLast hne).clause = [] := by
    dsimp only [finalSteps]
    rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton]
    rfl
  refine ⟨⟨finalSteps, hfinalValid, hne, hlastNil⟩, ?_⟩
  dsimp only [DAGResProof.size, finalSteps]
  rw [List.length_append, List.length_singleton]
  have hstLe : st.steps.length ≤ 5 * π0.steps.length := by
    have := hinv.2.1; simp only [List.length_nil, Nat.zero_add] at this; exact this
  have hsz0' : π0.steps.length ≤ 3 * (27 * k) ^ 3 + 27 * k := hsz0
  have hpow27 : (27 * k) ^ 3 = 19683 * k ^ 3 := by
    rw [Nat.mul_pow]
  have hkLe : k ≤ k ^ 3 := by
    calc k = k ^ 1 := (Nat.pow_one k).symm
      _ ≤ k ^ 3 := Nat.pow_le_pow_right hk (by decide)
  have hk1 : 1 ≤ k ^ 3 := Nat.pow_pos hk
  rw [hpow27] at hsz0'
  omega

/-- Constructive unsatisfiability of `ajpuGtCNF k` for every `k ≥ 1`. -/
theorem ajpuGtCNF_unsat (k : Nat) (hk : 1 ≤ k) :
    (ajpuGtCNF k).Unsatisfiable ∧
    OptimalProofSystems.unSatWord (SATCertificate.encodeFormula (ajpuGtFormula k)) = true := by
  obtain ⟨π, _⟩ := ajpuGtCNF_dagRes_poly_refutation k hk
  exact ⟨dagRes_sound π, dagRes_sound_unSatWord π⟩

/-! ## Section 3: Exponential `2 ^ ((k - 4) / 6)` `SearchROBP` & `RegularRes` Lower Bound -/

private theorem robpPath_snoc {n : Nat} {nodes : List (ROBPNode n)}
    {root u target : Nat} {tr : List (Fin n × Bool)} {step : Fin n × Bool}
    (hp : ROBPPath nodes root u tr) (hstep : ROBPPath nodes u target [step]) :
    ROBPPath nodes root target (tr ++ [step]) := by
  induction hp with
  | refl _ => exact hstep
  | stepFalse hget _ ih => exact ROBPPath.stepFalse hget (ih hstep)
  | stepTrue hget _ ih => exact ROBPPath.stepTrue hget (ih hstep)

/-- Extend a partial linear order `ord` by inserting `i` and/or `j` (`i ≠ j`) so that
`(pos(i) < pos(j)) = b`, preserving the relative order of all elements already in `ord`. -/
def ordExtend {N : Nat} (ord : List (Fin N)) (i j : Fin N) (b : Bool) : List (Fin N) :=
  if memBool i ord then
    if b then ord ++ [j] else j :: ord
  else if memBool j ord then
    if b then i :: ord else ord ++ [i]
  else
    if b then ord ++ [i, j] else ord ++ [j, i]

private theorem ordExtend_spec {N : Nat} {ord : List (Fin N)} (hnd : ord.Nodup)
    {i j : Fin N} (hij : i ≠ j) (hnotBoth : ¬(i ∈ ord ∧ j ∈ ord)) (b : Bool) :
    let ord' := ordExtend ord i j b
    ord'.Nodup ∧
    ord'.length ≤ ord.length + 2 ∧
    (∀ u ∈ ord, u ∈ ord') ∧
    (∀ u ∈ ord, ∀ v ∈ ord, posInList u ord' < posInList v ord' ↔ posInList u ord < posInList v ord) ∧
    i ∈ ord' ∧ j ∈ ord' ∧ decide (posInList i ord' < posInList j ord') = b := by
  dsimp only [ordExtend]
  cases hiB : memBool i ord with
  | true =>
      have hi : i ∈ ord := memBool_eq_true_v3.mp hiB
      have hj : j ∉ ord := fun hm => hnotBoth ⟨hi, hm⟩
      simp only [↓reduceIte]
      cases b with
      | true =>
          simp only [↓reduceIte]
          have hnd' : (ord ++ [j]).Nodup :=
            List.nodup_append.mpr ⟨hnd, List.nodup_singleton j, fun a ha c hc heq => by
              rw [List.mem_singleton] at hc; subst hc; subst heq; exact hj ha⟩
          refine ⟨hnd', by simp only [List.length_append, List.length_singleton]; omega,
            fun u hu => List.mem_append_left _ hu,
            fun u hu v hv => by rw [posInList_append_left hu, posInList_append_left hv],
            List.mem_append_left _ hi, List.mem_append_right _ List.mem_cons_self, ?_⟩
          rw [posInList_append_left hi, posInList_append_singleton hj]
          exact decide_eq_true (posInList_lt_length hi)
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨List.nodup_cons.mpr ⟨hj, hnd⟩, by simp only [List.length_cons]; omega,
            fun u hu => List.mem_cons_of_mem j hu,
            fun u hu v hv => by
              have huj : u ≠ j := fun heq => hj (heq ▸ hu)
              have hvj : v ≠ j := fun heq => hj (heq ▸ hv)
              rw [posInList_cons_ne ord huj, posInList_cons_ne ord hvj]; omega,
            List.mem_cons_of_mem j hi, List.mem_cons_self, ?_⟩
          rw [posInList_cons_ne ord hij]
          simp only [posInList, ↓reduceIte]
          exact decide_eq_false (by omega)
  | false =>
      have hi : i ∉ ord := memBool_eq_false_v3.mp hiB
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hjB : memBool j ord with
      | true =>
          have hj : j ∈ ord := memBool_eq_true_v3.mp hjB
          simp only [↓reduceIte]
          cases b with
          | true =>
              simp only [↓reduceIte]
              refine ⟨List.nodup_cons.mpr ⟨hi, hnd⟩, by simp only [List.length_cons]; omega,
                fun u hu => List.mem_cons_of_mem i hu,
                fun u hu v hv => by
                  have hui : u ≠ i := fun heq => hi (heq ▸ hu)
                  have hvi : v ≠ i := fun heq => hi (heq ▸ hv)
                  rw [posInList_cons_ne ord hui, posInList_cons_ne ord hvi]; omega,
                List.mem_cons_self, List.mem_cons_of_mem i hj, ?_⟩
              rw [posInList_cons_ne ord hij.symm]
              simp only [posInList, ↓reduceIte]
              exact decide_eq_true (by omega)
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hnd' : (ord ++ [i]).Nodup :=
                List.nodup_append.mpr ⟨hnd, List.nodup_singleton i, fun a ha c hc heq => by
                  rw [List.mem_singleton] at hc; subst hc; subst heq; exact hi ha⟩
              refine ⟨hnd', by simp only [List.length_append, List.length_singleton]; omega,
                fun u hu => List.mem_append_left _ hu,
                fun u hu v hv => by rw [posInList_append_left hu, posInList_append_left hv],
                List.mem_append_right _ List.mem_cons_self, List.mem_append_left _ hj, ?_⟩
              rw [posInList_append_left hj, posInList_append_singleton hi]
              have := posInList_lt_length hj
              exact decide_eq_false (by omega)
      | false =>
          have hj : j ∉ ord := memBool_eq_false_v3.mp hjB
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases b with
          | true =>
              simp only [↓reduceIte]
              have hnd2 : ([i, j]).Nodup :=
                List.nodup_cons.mpr ⟨fun h => hij (List.mem_singleton.mp h), List.nodup_singleton j⟩
              have hnd' : (ord ++ [i, j]).Nodup :=
                List.nodup_append.mpr ⟨hnd, hnd2, fun a ha c hc heq => by
                  subst heq
                  rcases List.mem_cons.mp hc with rfl | hc'
                  · exact hi ha
                  · rw [List.mem_singleton] at hc'; subst hc'; exact hj ha⟩
              refine ⟨hnd', by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
                fun u hu => List.mem_append_left _ hu,
                fun u hu v hv => by rw [posInList_append_left hu, posInList_append_left hv],
                List.mem_append_right _ List.mem_cons_self,
                List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
              rw [posInList_append_right hi, posInList_append_right hj]
              simp only [posInList, hij.symm, ↓reduceIte]
              exact decide_eq_true (by omega)
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hnd2 : ([j, i]).Nodup :=
                List.nodup_cons.mpr ⟨fun h => hij.symm (List.mem_singleton.mp h), List.nodup_singleton i⟩
              have hnd' : (ord ++ [j, i]).Nodup :=
                List.nodup_append.mpr ⟨hnd, hnd2, fun a ha c hc heq => by
                  subst heq
                  rcases List.mem_cons.mp hc with rfl | hc'
                  · exact hj ha
                  · rw [List.mem_singleton] at hc'; subst hc'; exact hi ha⟩
              refine ⟨hnd', by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
                fun u hu => List.mem_append_left _ hu,
                fun u hu v hv => by rw [posInList_append_left hu, posInList_append_left hv],
                List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self),
                List.mem_append_right _ List.mem_cons_self, ?_⟩
              rw [posInList_append_right hi, posInList_append_right hj]
              simp only [posInList, hij, ↓reduceIte]
              exact decide_eq_false (by omega)

/-- Consistency of a path trace `tr` with a partial linear order `ord`. -/
def ordConsistent {N : Nat} (ord : List (Fin N)) (tr : List (Fin (N * N) × Bool)) : Prop :=
  ∀ p ∈ tr,
    let ij := decodeGtVar N p.1
    if ij.1 = ij.2 then p.2 = false
    else ij.1 ∈ ord ∧ ij.2 ∈ ord ∧ decide (posInList ij.1 ord < posInList ij.2 ord) = p.2

/-- Total assignment extending `ord` with a single directed 3-cycle `a → b → c → a` placed strictly
above all other elements `base := ord ++ rest` (AJPU Lemma 3.8). -/
def ajpuCycleAssign {N : Nat} (ord : List (Fin N)) (a b c : Fin N) : Assignment (N * N) := fun v =>
  let ij := decodeGtVar N v
  let u := ij.1
  let w := ij.2
  let rest := (List.finRange N).filter fun x =>
    !memBool x ord && decide (x ≠ a) && decide (x ≠ b) && decide (x ≠ c)
  let base := ord ++ rest
  if u = w then false
  else if memBool u base then
    if memBool w base then decide (posInList u base < posInList w base) else true
  else if memBool w base then false
  else
    (decide (u = a) && decide (w = b)) ||
    (decide (u = b) && decide (w = c)) ||
    (decide (u = c) && decide (w = a))

private theorem ajpuCycleAssign_mem_base_iff {N : Nat} (ord : List (Fin N))
    {a b c : Fin N} (ha : a ∉ ord) (hb : b ∉ ord) (hc : c ∉ ord) (x : Fin N) :
    let rest := (List.finRange N).filter fun z =>
      !memBool z ord && decide (z ≠ a) && decide (z ≠ b) && decide (z ≠ c)
    x ∈ ord ++ rest ↔ (x ≠ a ∧ x ≠ b ∧ x ≠ c) := by
  intro rest
  constructor
  · intro hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact ⟨fun h => ha (h ▸ h1), fun h => hb (h ▸ h1), fun h => hc (h ▸ h1)⟩
    · have hf := (List.mem_filter.mp h2).2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
      exact ⟨hf.1.1.2, hf.1.2, hf.2⟩
  · rintro ⟨hxa, hxb, hxc⟩
    cases hm : memBool x ord with
    | true => exact List.mem_append_left _ (memBool_eq_true_v3.mp hm)
    | false =>
        refine List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_finRange x, ?_⟩)
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
        exact ⟨⟨⟨hm, hxa⟩, hxb⟩, hxc⟩

private theorem ajpuCycleAssign_agrees {N : Nat} {ord : List (Fin N)}
    {a b c : Fin N} {tr : List (Fin (N * N) × Bool)}
    (hcons : ordConsistent ord tr) :
    ∀ p ∈ tr, ajpuCycleAssign ord a b c p.1 = p.2 := by
  intro p hp
  have h1 := hcons p hp
  dsimp only [ajpuCycleAssign]
  by_cases heq : (decodeGtVar N p.1).1 = (decodeGtVar N p.1).2
  · simp only [heq, ↓reduceIte] at h1 ⊢
    exact h1.symm
  · simp only [heq, ↓reduceIte] at h1 ⊢
    obtain ⟨hu, hw, hdec⟩ := h1
    let rest := (List.finRange N).filter fun x =>
      !memBool x ord && decide (x ≠ a) && decide (x ≠ b) && decide (x ≠ c)
    have huB : memBool (decodeGtVar N p.1).1 (ord ++ rest) = true :=
      memBool_eq_true_v3.mpr (List.mem_append_left rest hu)
    have hwB : memBool (decodeGtVar N p.1).2 (ord ++ rest) = true :=
      memBool_eq_true_v3.mpr (List.mem_append_left rest hw)
    dsimp only [rest] at huB hwB
    rw [huB, hwB]
    simp only [↓reduceIte]
    rw [posInList_append_left hu, posInList_append_left hw]
    exact hdec

private theorem ajpuCycleAssign_eval_gtVar {N : Nat} (ord : List (Fin N)) (a b c u w : Fin N) :
    ajpuCycleAssign ord a b c (gtVar N u w) =
      let rest := (List.finRange N).filter fun x =>
        !memBool x ord && decide (x ≠ a) && decide (x ≠ b) && decide (x ≠ c)
      let base := ord ++ rest
      if u = w then false
      else if memBool u base then
        if memBool w base then decide (posInList u base < posInList w base) else true
      else if memBool w base then false
      else
        (decide (u = a) && decide (w = b)) ||
        (decide (u = b) && decide (w = c)) ||
        (decide (u = c) && decide (w = a)) := by
  dsimp only [ajpuCycleAssign]
  rw [decodeGtVar_gtVar]

private theorem ajpuCycleAssign_anti {N : Nat} (ord : List (Fin N))
    {a b c : Fin N} (ha : a ∉ ord) (hb : b ∉ ord) (hc : c ∉ ord)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    {u w : Fin N} (huw : u ≠ w) :
    ajpuCycleAssign ord a b c (gtVar N w u) = !ajpuCycleAssign ord a b c (gtVar N u w) := by
  rw [ajpuCycleAssign_eval_gtVar, ajpuCycleAssign_eval_gtVar]
  simp only [huw, huw.symm, ↓reduceIte]
  let rest := (List.finRange N).filter fun x =>
    !memBool x ord && decide (x ≠ a) && decide (x ≠ b) && decide (x ≠ c)
  let base := ord ++ rest
  cases hu : memBool u base with
  | true =>
      cases hw : memBool w base with
      | true =>
          simp only [↓reduceIte]
          have huM := memBool_eq_true_v3.mp hu
          have hwM := memBool_eq_true_v3.mp hw
          have hneP : posInList u base ≠ posInList w base := fun h => huw (eq_of_posInList_eq huM hwM h)
          dsimp only [base, rest] at hneP
          by_cases hlt : posInList u (ord ++ (List.finRange N).filter fun x =>
              !memBool x ord && decide (x ≠ a) && decide (x ≠ b) && decide (x ≠ c)) <
              posInList w (ord ++ (List.finRange N).filter fun x =>
              !memBool x ord && decide (x ≠ a) && decide (x ≠ b) && decide (x ≠ c))
          · rw [decide_eq_true hlt, decide_eq_false (by omega)]; rfl
          · rw [decide_eq_false hlt, decide_eq_true (by omega)]; rfl
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]; rfl
  | false =>
      cases hw : memBool w base with
      | true =>
          simp only [Bool.false_eq_true, ↓reduceIte]; rfl
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have huN : ¬(u ≠ a ∧ u ≠ b ∧ u ≠ c) := fun h =>
            memBool_eq_false_v3.mp hu ((ajpuCycleAssign_mem_base_iff ord ha hb hc u).mpr h)
          have hwN : ¬(w ≠ a ∧ w ≠ b ∧ w ≠ c) := fun h =>
            memBool_eq_false_v3.mp hw ((ajpuCycleAssign_mem_base_iff ord ha hb hc w).mpr h)
          have huCases : u = a ∨ u = b ∨ u = c := by
            by_cases h1 : u = a
            · exact Or.inl h1
            · by_cases h2 : u = b
              · exact Or.inr (Or.inl h2)
              · by_cases h3 : u = c
                · exact Or.inr (Or.inr h3)
                · exact False.elim (huN ⟨h1, h2, h3⟩)
          have hwCases : w = a ∨ w = b ∨ w = c := by
            by_cases h1 : w = a
            · exact Or.inl h1
            · by_cases h2 : w = b
              · exact Or.inr (Or.inl h2)
              · by_cases h3 : w = c
                · exact Or.inr (Or.inr h3)
                · exact False.elim (hwN ⟨h1, h2, h3⟩)
          rcases huCases with rfl | rfl | rfl <;> rcases hwCases with rfl | rfl | rfl <;>
            simp only [hab, hbc, hac, hab.symm, hbc.symm, hac.symm, decide_true, decide_false,
              Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
              Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or,
              Bool.not_true, Bool.not_false] <;>
            first | rfl | exact False.elim (huw rfl)

/-- **Unique Falsified Clause Pair Lemma (AJPU Lemma 3.8):**
Under `β := ajpuCycleAssign ord a b c` (`a, b, c ∉ ord` with `a < b < c`), EVERY clause of
`ajpuGtCNF k` is satisfied by `β` EXCEPT the guarded 3-cycle pair
`{ajpuCyclePos k a b c, ajpuCycleNeg k a b c}`. -/
theorem ajpuCycleAssign_only_falsifies {k : Nat} {ord : List (Fin (ajpuN k))}
    {a b c : Fin (ajpuN k)} (ha : a ∉ ord) (hb : b ∉ ord) (hc : c ∉ ord)
    (hab : a.val < b.val) (hbc : b.val < c.val)
    {C : Clause (ajpuN k * ajpuN k)} (hC : C ∈ ajpuGtCNF k)
    (hfal : Clause.eval C (ajpuCycleAssign ord a b c) = false) :
    C = ajpuCyclePos k a b c ∨ C = ajpuCycleNeg k a b c := by
  let β := ajpuCycleAssign ord a b c
  have habNe : a ≠ b := fun h => by subst h; omega
  have hbcNe : b ≠ c := fun h => by subst h; omega
  have hacNe : a ≠ c := fun h => by subst h; omega
  dsimp only [ajpuGtCNF] at hC
  rcases List.mem_append.mp hC with h123 | hCyc
  · exfalso
    rcases List.mem_append.mp h123 with h12 | hNM
    · rcases List.mem_append.mp h12 with hAsym | hTot
      · dsimp only [gtAsymClauses] at hAsym
        obtain ⟨i, _, hj⟩ := List.mem_flatMap.mp hAsym
        obtain ⟨j, hjf, rfl⟩ := List.mem_map.mp hj
        have hij : i ≠ j := (of_decide_eq_true (List.mem_filter.mp hjf).2).symm
        have hanti : β (gtVar (ajpuN k) j i) = !β (gtVar (ajpuN k) i j) :=
          ajpuCycleAssign_anti ord ha hb hc habNe hbcNe hacNe hij
        change Clause.eval (gtAsymClause (ajpuN k) i j) β = false at hfal
        dsimp only [gtAsymClause, Clause.eval, List.any_cons, List.any_nil, Lit.eval] at hfal
        rw [hanti] at hfal
        cases hbv : β (gtVar (ajpuN k) i j) <;> rw [hbv] at hfal <;> cases hfal
      · dsimp only [gtTotClauses] at hTot
        obtain ⟨i, _, hj⟩ := List.mem_flatMap.mp hTot
        obtain ⟨j, hjf, rfl⟩ := List.mem_map.mp hj
        have hij : i ≠ j := (of_decide_eq_true (List.mem_filter.mp hjf).2).symm
        have hanti : β (gtVar (ajpuN k) j i) = !β (gtVar (ajpuN k) i j) :=
          ajpuCycleAssign_anti ord ha hb hc habNe hbcNe hacNe hij
        change Clause.eval (gtTotClause (ajpuN k) i j) β = false at hfal
        dsimp only [gtTotClause, Clause.eval, List.any_cons, List.any_nil, Lit.eval] at hfal
        rw [hanti] at hfal
        cases hbv : β (gtVar (ajpuN k) i j) <;> rw [hbv] at hfal <;> cases hfal
    · dsimp only [gtNoMaxClauses] at hNM
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hNM
      let rest := (List.finRange (ajpuN k)).filter fun x =>
        !memBool x ord && decide (x ≠ a) && decide (x ≠ b) && decide (x ≠ c)
      let base := ord ++ rest
      have hsucc : ∃ w : Fin (ajpuN k), w ≠ i ∧ β (gtVar (ajpuN k) i w) = true := by
        by_cases hia : i = a
        · refine ⟨b, hia ▸ habNe.symm, ?_⟩
          rw [hia]
          dsimp only [β]; rw [ajpuCycleAssign_eval_gtVar]
          have haM : memBool a base = false :=
            memBool_eq_false_v3.mpr fun hm => ((ajpuCycleAssign_mem_base_iff ord ha hb hc a).mp hm).1 rfl
          have hbM : memBool b base = false :=
            memBool_eq_false_v3.mpr fun hm => ((ajpuCycleAssign_mem_base_iff ord ha hb hc b).mp hm).2.1 rfl
          dsimp only [base, rest] at haM hbM
          simp only [habNe, haM, hbM, Bool.false_eq_true, ↓reduceIte, decide_true, Bool.and_self,
            Bool.true_or]
        · by_cases hib : i = b
          · refine ⟨c, hib ▸ hbcNe.symm, ?_⟩
            rw [hib]
            dsimp only [β]; rw [ajpuCycleAssign_eval_gtVar]
            have hbM : memBool b base = false :=
              memBool_eq_false_v3.mpr fun hm => ((ajpuCycleAssign_mem_base_iff ord ha hb hc b).mp hm).2.1 rfl
            have hcM : memBool c base = false :=
              memBool_eq_false_v3.mpr fun hm => ((ajpuCycleAssign_mem_base_iff ord ha hb hc c).mp hm).2.2 rfl
            dsimp only [base, rest] at hbM hcM
            simp only [hbcNe, hbM, hcM, Bool.false_eq_true, ↓reduceIte, decide_true, Bool.and_self,
              Bool.or_true, Bool.true_or]
          · by_cases hic : i = c
            · refine ⟨a, hic ▸ hacNe, ?_⟩
              rw [hic]
              dsimp only [β]; rw [ajpuCycleAssign_eval_gtVar]
              have hcM : memBool c base = false :=
                memBool_eq_false_v3.mpr fun hm => ((ajpuCycleAssign_mem_base_iff ord ha hb hc c).mp hm).2.2 rfl
              have haM : memBool a base = false :=
                memBool_eq_false_v3.mpr fun hm => ((ajpuCycleAssign_mem_base_iff ord ha hb hc a).mp hm).1 rfl
              dsimp only [base, rest] at hcM haM
              simp only [hacNe.symm, hcM, haM, Bool.false_eq_true, ↓reduceIte, decide_true,
                Bool.and_self, Bool.or_true]
            · refine ⟨a, Ne.symm hia, ?_⟩
              dsimp only [β]; rw [ajpuCycleAssign_eval_gtVar]
              have hiM : memBool i base = true :=
                memBool_eq_true_v3.mpr ((ajpuCycleAssign_mem_base_iff ord ha hb hc i).mpr ⟨hia, hib, hic⟩)
              have haM : memBool a base = false :=
                memBool_eq_false_v3.mpr fun hm => ((ajpuCycleAssign_mem_base_iff ord ha hb hc a).mp hm).1 rfl
              dsimp only [base, rest] at hiM haM
              simp only [hia, hiM, haM, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨w, hwi, hwT⟩ := hsucc
      have hlit : ⟨gtVar (ajpuN k) i w, true⟩ ∈ gtNoMaxClause (ajpuN k) i :=
        List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨List.mem_finRange w, decide_eq_true hwi⟩, rfl⟩
      have htr : Clause.eval (gtNoMaxClause (ajpuN k) i) β = true :=
        (Clause.eval_eq_true_iff _ β).mpr ⟨⟨gtVar (ajpuN k) i w, true⟩, hlit, by
          dsimp only [Lit.eval]; rw [hwT]; rfl⟩
      rw [htr] at hfal; cases hfal
  · dsimp only [ajpuCycleClauses] at hCyc
    obtain ⟨u, _, hb_mem⟩ := List.mem_flatMap.mp hCyc
    obtain ⟨v, hvf, hc_mem⟩ := List.mem_flatMap.mp hb_mem
    obtain ⟨w, hwf, hpair⟩ := List.mem_flatMap.mp hc_mem
    have huv : u.val < v.val := of_decide_eq_true (List.mem_filter.mp hvf).2
    have hwf2 := (List.mem_filter.mp hwf).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf2
    have huw : u.val < w.val := hwf2.1
    have hvw : v ≠ w := hwf2.2
    have htrue3 : β (gtVar (ajpuN k) u v) = true ∧ β (gtVar (ajpuN k) v w) = true ∧
        β (gtVar (ajpuN k) w u) = true := by
      have hfLit : ∀ lt ∈ C, lt.eval β = false := fun lt hlt => by
        cases hev : lt.eval β with
        | false => rfl
        | true =>
            have ht := (Clause.eval_eq_true_iff C β).mpr ⟨lt, hlt, hev⟩
            rw [ht] at hfal; cases hfal
      have hC3 :
          ⟨gtVar (ajpuN k) u v, false⟩ ∈ C ∧
          ⟨gtVar (ajpuN k) v w, false⟩ ∈ C ∧
          ⟨gtVar (ajpuN k) w u, false⟩ ∈ C := by
        rcases List.mem_cons.mp hpair with rfl | h2
        · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
        · obtain rfl := List.mem_singleton.mp h2
          exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
      have h1 := hfLit _ hC3.1
      have h2 := hfLit _ hC3.2.1
      have h3 := hfLit _ hC3.2.2
      dsimp only [Lit.eval] at h1 h2 h3
      refine ⟨?_, ?_, ?_⟩
      · cases hb1 : β (gtVar (ajpuN k) u v) <;> [rw [hb1] at h1; rfl]; cases h1
      · cases hb2 : β (gtVar (ajpuN k) v w) <;> [rw [hb2] at h2; rfl]; cases h2
      · cases hb3 : β (gtVar (ajpuN k) w u) <;> [rw [hb3] at h3; rfl]; cases h3
    let rest := (List.finRange (ajpuN k)).filter fun x =>
      !memBool x ord && decide (x ≠ a) && decide (x ≠ b) && decide (x ≠ c)
    let base := ord ++ rest
    have hnoBase : ∀ x y z : Fin (ajpuN k),
        x ∈ base → β (gtVar (ajpuN k) x y) = true →
        β (gtVar (ajpuN k) y z) = true → β (gtVar (ajpuN k) z x) = true → False := by
      intro x y z hx hxy hyz hzx
      have hxB : memBool x base = true := memBool_eq_true_v3.mpr hx
      dsimp only [base, rest] at hxB
      have hzB : memBool z (ord ++ (List.finRange (ajpuN k)).filter fun x =>
          !memBool x ord && decide (x ≠ a) && decide (x ≠ b) && decide (x ≠ c)) = true := by
        dsimp only [β] at hzx; rw [ajpuCycleAssign_eval_gtVar] at hzx
        cases hzb : memBool z (ord ++ (List.finRange (ajpuN k)).filter fun x =>
            !memBool x ord && decide (x ≠ a) && decide (x ≠ b) && decide (x ≠ c)) with
        | true => rfl
        | false =>
            simp only [hzb, hxB, Bool.false_eq_true, ↓reduceIte] at hzx
            by_cases hzeq : z = x
            · simp only [hzeq, ↓reduceIte] at hzx; cases hzx
            · simp only [hzeq, ↓reduceIte] at hzx; cases hzx
      have hyB : memBool y (ord ++ (List.finRange (ajpuN k)).filter fun x =>
          !memBool x ord && decide (x ≠ a) && decide (x ≠ b) && decide (x ≠ c)) = true := by
        dsimp only [β] at hyz; rw [ajpuCycleAssign_eval_gtVar] at hyz
        cases hyb : memBool y (ord ++ (List.finRange (ajpuN k)).filter fun x =>
            !memBool x ord && decide (x ≠ a) && decide (x ≠ b) && decide (x ≠ c)) with
        | true => rfl
        | false =>
            simp only [hyb, hzB, Bool.false_eq_true, ↓reduceIte] at hyz
            by_cases hyeq : y = z
            · simp only [hyeq, ↓reduceIte] at hyz; cases hyz
            · simp only [hyeq, ↓reduceIte] at hyz; cases hyz
      have hlt_xy : posInList x base < posInList y base := by
        dsimp only [β] at hxy; rw [ajpuCycleAssign_eval_gtVar] at hxy
        simp only [hxB, hyB, ↓reduceIte] at hxy
        by_cases hxeq : x = y
        · simp only [hxeq, ↓reduceIte] at hxy; cases hxy
        · simp only [hxeq, ↓reduceIte] at hxy; exact of_decide_eq_true hxy
      have hlt_yz : posInList y base < posInList z base := by
        dsimp only [β] at hyz; rw [ajpuCycleAssign_eval_gtVar] at hyz
        simp only [hyB, hzB, ↓reduceIte] at hyz
        by_cases hyeq : y = z
        · simp only [hyeq, ↓reduceIte] at hyz; cases hyz
        · simp only [hyeq, ↓reduceIte] at hyz; exact of_decide_eq_true hyz
      have hlt_zx : posInList z base < posInList x base := by
        dsimp only [β] at hzx; rw [ajpuCycleAssign_eval_gtVar] at hzx
        simp only [hzB, hxB, ↓reduceIte] at hzx
        by_cases hzeq : z = x
        · simp only [hzeq, ↓reduceIte] at hzx; cases hzx
        · simp only [hzeq, ↓reduceIte] at hzx; exact of_decide_eq_true hzx
      omega
    have huOut : u ∉ base := fun h => hnoBase u v w h htrue3.1 htrue3.2.1 htrue3.2.2
    have hvOut : v ∉ base := fun h => hnoBase v w u h htrue3.2.1 htrue3.2.2 htrue3.1
    have hwOut : w ∉ base := fun h => hnoBase w u v h htrue3.2.2 htrue3.1 htrue3.2.1
    have hmem3 : ∀ x : Fin (ajpuN k), x ∉ base → x = a ∨ x = b ∨ x = c := fun x hx => by
      by_cases h1 : x = a
      · exact Or.inl h1
      · by_cases h2 : x = b
        · exact Or.inr (Or.inl h2)
        · by_cases h3 : x = c
          · exact Or.inr (Or.inr h3)
          · exact False.elim (hx ((ajpuCycleAssign_mem_base_iff ord ha hb hc x).mpr ⟨h1, h2, h3⟩))
    have hvwVal : v.val ≠ w.val := fun h => hvw (Fin.ext h)
    have hu_eq : u = a := by
      rcases hmem3 u huOut with hu1 | hu1 | hu1
      · exact hu1
      · exfalso
        have hvu : v = a ∨ v = b ∨ v = c := hmem3 v hvOut
        have hwu : w = a ∨ w = b ∨ w = c := hmem3 w hwOut
        rw [hu1] at huv huw
        rcases hvu with hv1 | hv1 | hv1 <;> rcases hwu with hw1 | hw1 | hw1 <;>
          (rw [hv1] at huv hvwVal; rw [hw1] at huw hvwVal; omega)
      · exfalso
        have hvu : v = a ∨ v = b ∨ v = c := hmem3 v hvOut
        rw [hu1] at huv
        rcases hvu with hv1 | hv1 | hv1 <;> (rw [hv1] at huv; omega)
    subst u
    have hv_eq : v = b := by
      rcases hmem3 v hvOut with hv1 | hv1 | hv1
      · rw [hv1] at huv; omega
      · exact hv1
      · exfalso
        have h1 := htrue3.1
        rw [hv1] at h1
        dsimp only [β] at h1; rw [ajpuCycleAssign_eval_gtVar] at h1
        have haB : memBool a base = false := memBool_eq_false_v3.mpr huOut
        have hcB : memBool c base = false := memBool_eq_false_v3.mpr (hv1 ▸ hvOut)
        dsimp only [base, rest] at haB hcB
        simp only [hacNe, haB, hcB, Bool.false_eq_true, ↓reduceIte, habNe, hbcNe,
          hacNe.symm, hbcNe.symm, habNe.symm, decide_true, decide_false,
          Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
          Bool.or_false, Bool.false_or] at h1
    subst v
    have hw_eq : w = c := by
      rcases hmem3 w hwOut with hw1 | hw1 | hw1
      · rw [hw1] at huw; omega
      · exact False.elim (hvw hw1.symm)
      · exact hw1
    subst w
    rcases List.mem_cons.mp hpair with rfl | h2
    · exact Or.inl rfl
    · exact Or.inr (List.mem_singleton.mp h2)

/-- No path in a valid `SearchROBP (ajpuGtCNF k)` can reach a sink while `3 * ord.length < k`. -/
private theorem ajpu_no_early_sink {k : Nat} (hk : 1 ≤ k) (B : SearchROBP (ajpuGtCNF k))
    {u : Nat} {ord : List (Fin (ajpuN k))} {tr : List (Fin (ajpuN k * ajpuN k) × Bool)}
    (hp : ROBPPath B.nodes (B.nodes.length - 1) u tr)
    (hcons : ordConsistent ord tr) (hS : 3 * ord.length < k)
    {C : Clause (ajpuN k * ajpuN k)} (hsink : B.nodes[u]? = some (.sink C)) : False := by
  let z0 : Fin (ajpuN k) := ⟨0, by dsimp only [ajpuN]; omega⟩
  obtain ⟨a, b, c, ha, hb, hc, hab, hbc, _⟩ := ajpuRho_exists_fresh_triple hk ord hS z0 z0
  let β1 := ajpuCycleAssign ord a b c
  have hev1 : robpEvalAt B.nodes β1 (B.nodes.length - 1) = C := by
    rw [robpPath_eval_eq B.valid hp (ajpuCycleAssign_agrees hcons), robpEvalAt_sink hsink]
  have hfal1 : Clause.eval C β1 = false := by
    have := B.correct β1; rwa [hev1] at this
  have hCmem : C ∈ ajpuGtCNF k := (robpNodesValid_at B.valid hsink).1
  have hCeq := ajpuCycleAssign_only_falsifies ha hb hc hab hbc hCmem hfal1
  -- Flip orientation to `a → c → b → a`: `β2` still agrees with `tr` yet satisfies `¬x_{a,b} ∈ C`.
  let β2 := ajpuCycleAssign ord a c b
  have hev2 : robpEvalAt B.nodes β2 (B.nodes.length - 1) = C := by
    rw [robpPath_eval_eq B.valid hp (ajpuCycleAssign_agrees hcons), robpEvalAt_sink hsink]
  have hfal2 : Clause.eval C β2 = false := by
    have := B.correct β2; rwa [hev2] at this
  have habFalse : β2 (gtVar (ajpuN k) a b) = false := by
    dsimp only [β2]; rw [ajpuCycleAssign_eval_gtVar]
    have habNe : a ≠ b := fun h => by subst h; omega
    have hbcNe : b ≠ c := fun h => by subst h; omega
    have hacNe : a ≠ c := fun h => by subst h; omega
    let rest := (List.finRange (ajpuN k)).filter fun x =>
      !memBool x ord && decide (x ≠ a) && decide (x ≠ c) && decide (x ≠ b)
    have haB : memBool a (ord ++ rest) = false :=
      memBool_eq_false_v3.mpr fun hm => ((ajpuCycleAssign_mem_base_iff ord ha hc hb a).mp hm).1 rfl
    have hbB : memBool b (ord ++ rest) = false :=
      memBool_eq_false_v3.mpr fun hm => ((ajpuCycleAssign_mem_base_iff ord ha hc hb b).mp hm).2.2 rfl
    dsimp only [rest] at haB hbB
    simp only [habNe, haB, hbB, Bool.false_eq_true, ↓reduceIte, hbcNe, hacNe,
      habNe.symm, hbcNe.symm, hacNe.symm, decide_true, decide_false,
      Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
      Bool.or_false, Bool.false_or]
  have hlitMem : ⟨gtVar (ajpuN k) a b, false⟩ ∈ C := by
    rcases hCeq with rfl | rfl <;> exact List.mem_cons_self
  have hsat2 : Clause.eval C β2 = true :=
    (Clause.eval_eq_true_iff C β2).mpr ⟨⟨gtVar (ajpuN k) a b, false⟩, hlitMem, by
      dsimp only [Lit.eval]; rw [habFalse]; rfl⟩
  rw [hsat2] at hfal2
  cases hfal2

/-- Recorded stopping endpoint of the AJPU branching tree inside a `SearchROBP (ajpuGtCNF k)`. -/
private structure AjpuEndpoint (k : Nat) (B : SearchROBP (ajpuGtCNF k)) where
  node : Nat
  node_lt : node < B.nodes.length
  ord : List (Fin (ajpuN k))
  tr : List (Fin (ajpuN k * ajpuN k) × Bool)
  ord_nodup : ord.Nodup
  ord_len : 3 * ord.length < k
  path : ROBPPath B.nodes (B.nodes.length - 1) node tr
  cons : ordConsistent ord tr

/-- **Read-Once Non-Merging Core Lemma (AJPU Theorem 3.10):**
No two endpoints whose paths disagree on some variable `v` can land on the same `SearchROBP` node. -/
private theorem ajpu_endpoints_disjoint {k : Nat} (hk : 1 ≤ k) (B : SearchROBP (ajpuGtCNF k))
    (e₁ e₂ : AjpuEndpoint k B) (v : Fin (ajpuN k * ajpuN k))
    (h1F : (v, false) ∈ e₁.tr) (h2T : (v, true) ∈ e₂.tr) :
    e₁.node ≠ e₂.node := by
  intro heqNode
  let pq := decodeGtVar (ajpuN k) v
  obtain ⟨a, b, c, ha, hb, hc, hab, hbc, hrho⟩ :=
    ajpuRho_exists_fresh_triple hk e₁.ord e₁.ord_len pq.1 pq.2
  have hrhoV : ajpuRho k a b c = v := hrho.trans (gtVar_decodeGtVar (ajpuN k) v)
  let β := ajpuCycleAssign e₁.ord a b c
  have hβ_agrees1 : ∀ p ∈ e₁.tr, β p.1 = p.2 := ajpuCycleAssign_agrees e₁.cons
  have hβv : β v = false := hβ_agrees1 (v, false) h1F
  let C := robpEvalAt B.nodes β e₁.node
  have hC_root : robpEvalAt B.nodes β (B.nodes.length - 1) = C :=
    robpPath_eval_eq B.valid e₁.path hβ_agrees1
  have hC_fal : Clause.eval C β = false := by
    have := B.correct β; rwa [hC_root] at this
  have hC_mem : C ∈ ajpuGtCNF k := robpEvalAt_mem_cnf B.valid β e₁.node e₁.node_lt
  have hC_pair := ajpuCycleAssign_only_falsifies ha hb hc hab hbc hC_mem hC_fal
  have hC_pos : C = ajpuCyclePos k a b c := by
    rcases hC_pair with hpos | hneg
    · exact hpos
    · exfalso
      have hlit : ⟨v, false⟩ ∈ C := by
        rw [hneg, ← hrhoV]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hsat : Clause.eval C β = true :=
        (Clause.eval_eq_true_iff C β).mpr ⟨⟨v, false⟩, hlit, by dsimp only [Lit.eval]; rw [hβv]; rfl⟩
      rw [hsat] at hC_fal; cases hC_fal
  -- Construct `γ` agreeing with `e₂.tr` on queried variables of path 2 and with `β` elsewhere.
  let γ : Assignment (ajpuN k * ajpuN k) := fun x =>
    if memBool (x, true) e₂.tr then true
    else if memBool (x, false) e₂.tr then false
    else β x
  have htr2_func : ∀ x b₁ b₂, (x, b₁) ∈ e₂.tr → (x, b₂) ∈ e₂.tr → b₁ = b₂ := by
    intro x b₁ b₂ hm1 hm2
    have h1 := e₂.cons (x, b₁) hm1
    have h2 := e₂.cons (x, b₂) hm2
    dsimp only at h1 h2
    split_ifs at h1 h2
    · exact h1.trans h2.symm
    · exact h1.2.2.symm.trans h2.2.2
  have hγ_agrees2 : ∀ p ∈ e₂.tr, γ p.1 = p.2 := by
    intro p hp
    rcases p with ⟨x, b'⟩
    dsimp only [γ]
    cases b' with
    | true =>
        rw [memBool_eq_true_v3.mpr hp]; rfl
    | false =>
        have hninT : (x, true) ∉ e₂.tr := fun hm => by
          have := htr2_func x true false hm hp; cases this
        rw [memBool_eq_false_v3.mpr hninT, memBool_eq_true_v3.mpr hp]; rfl
  have hγ_root : robpEvalAt B.nodes γ (B.nodes.length - 1) = robpEvalAt B.nodes γ e₂.node :=
    robpPath_eval_eq B.valid e₂.path hγ_agrees2
  have hγ_agreeQ : ∀ x ∈ robpQueriedAt B.nodes e₂.node, γ x = β x := by
    intro x hx
    have hdisj := robpPath_disjoint_queried B.valid e₂.path
    have hninT : (x, true) ∉ e₂.tr := fun hm => hdisj (x, true) hm hx
    have hninF : (x, false) ∉ e₂.tr := fun hm => hdisj (x, false) hm hx
    dsimp only [γ]
    rw [memBool_eq_false_v3.mpr hninT, memBool_eq_false_v3.mpr hninF]; rfl
  have hγ_eqC : robpEvalAt B.nodes γ (B.nodes.length - 1) = C := by
    rw [hγ_root, robpEvalAt_eq_of_agree_on_queried B.valid e₂.node e₂.node_lt hγ_agreeQ, ← heqNode]
  have hγ_fal : Clause.eval C γ = false := by
    have := B.correct γ; rwa [hγ_eqC] at this
  have hγv : γ v = true := hγ_agrees2 (v, true) h2T
  have hlitV : ⟨v, true⟩ ∈ C := by
    rw [hC_pos, ← hrhoV]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hγ_sat : Clause.eval C γ = true :=
    (Clause.eval_eq_true_iff C γ).mpr ⟨⟨v, true⟩, hlitV, by dsimp only [Lit.eval]; rw [hγv]; rfl⟩
  rw [hγ_sat] at hγ_fal
  cases hγ_fal

/-- Structural-induction collector proving the existence of `≥ 2 ^ ((L - ord.length) / 2)`
endpoints with pairwise distinct node indices in a `SearchROBP (ajpuGtCNF k)` (`L := (k - 4) / 3`). -/
private theorem ajpuCollectEndpoints {k : Nat} (hk : 4 ≤ k) (B : SearchROBP (ajpuGtCNF k)) :
    ∀ (fuel u : Nat), u < fuel → u < B.nodes.length →
      ∀ (ord : List (Fin (ajpuN k))) (tr : List (Fin (ajpuN k * ajpuN k) × Bool)),
        ord.Nodup →
        ord.length ≤ (k - 4) / 3 + 1 →
        ROBPPath B.nodes (B.nodes.length - 1) u tr →
        ordConsistent ord tr →
        ∃ eps : List (AjpuEndpoint k B),
          2 ^ (((k - 4) / 3 - ord.length) / 2) ≤ eps.length ∧
          (eps.map AjpuEndpoint.node).Nodup ∧
          (∀ e ∈ eps, ∀ p ∈ tr, p ∈ e.tr) := by
  intro fuel
  induction fuel with
  | zero => intro u hfu; omega
  | succ fuel ih =>
      intro u hfu hu ord tr hnd hlen hp hcons
      let L := (k - 4) / 3
      have h3ord : 3 * ord.length < k := by omega
      by_cases hstop : L ≤ ord.length
      · let ep : AjpuEndpoint k B := ⟨u, hu, ord, tr, hnd, h3ord, hp, hcons⟩
        refine ⟨[ep], ?_, List.nodup_singleton u, fun e he p hp_tr => ?_⟩
        · have hsub : (L - ord.length) / 2 = 0 := by omega
          change 2 ^ ((L - ord.length) / 2) ≤ 1
          rw [hsub]; exact Nat.le_refl 1
        · obtain rfl := List.mem_singleton.mp he; exact hp_tr
      · cases hget : B.nodes[u]? with
        | none =>
            exfalso; have := List.getElem?_eq_none_iff.mp hget; omega
        | some nd =>
            cases nd with
            | sink C =>
                exact False.elim (ajpu_no_early_sink (by omega) B hp hcons h3ord hget)
            | branch v iF iT =>
                have hloc := robpNodesValid_at B.valid hget
                have hiF : iF < u := hloc.1
                have hiT : iT < u := hloc.2.1
                let ij := decodeGtVar (ajpuN k) v
                let i := ij.1
                let j := ij.2
                by_cases hij : i = j
                · let trF := tr ++ [(v, false)]
                  have hpF : ROBPPath B.nodes (B.nodes.length - 1) iF trF :=
                    robpPath_snoc hp (ROBPPath.stepFalse hget (ROBPPath.refl iF))
                  have hconsF : ordConsistent ord trF := by
                    intro p hm
                    rcases List.mem_append.mp hm with h1 | h2
                    · exact hcons p h1
                    · obtain rfl := List.mem_singleton.mp h2
                      dsimp only
                      rw [ite_eq_left_iff.mpr fun hn => absurd hij hn]
                  obtain ⟨eps, h1, h2, h3⟩ := ih iF (by omega) (by omega) ord trF hnd hlen hpF hconsF
                  exact ⟨eps, h1, h2, fun e he p hp_tr => h3 e he p (List.mem_append_left _ hp_tr)⟩
                · by_cases hboth : (memBool i ord && memBool j ord) = true
                  · have hboth' : i ∈ ord ∧ j ∈ ord := by
                      simp only [Bool.and_eq_true] at hboth
                      exact ⟨memBool_eq_true_v3.mp hboth.1, memBool_eq_true_v3.mp hboth.2⟩
                    by_cases hltP : posInList i ord < posInList j ord
                    · let trT := tr ++ [(v, true)]
                      have hpT : ROBPPath B.nodes (B.nodes.length - 1) iT trT :=
                        robpPath_snoc hp (ROBPPath.stepTrue hget (ROBPPath.refl iT))
                      have hconsT : ordConsistent ord trT := by
                        intro p hm
                        rcases List.mem_append.mp hm with h1 | h2
                        · exact hcons p h1
                        · obtain rfl := List.mem_singleton.mp h2
                          dsimp only
                          rw [ite_eq_right_iff.mpr fun h => absurd h hij]
                          exact ⟨hboth'.1, hboth'.2, decide_eq_true hltP⟩
                      obtain ⟨eps, h1, h2, h3⟩ := ih iT (by omega) (by omega) ord trT hnd hlen hpT hconsT
                      exact ⟨eps, h1, h2, fun e he p hp_tr => h3 e he p (List.mem_append_left _ hp_tr)⟩
                    · let trF := tr ++ [(v, false)]
                      have hpF : ROBPPath B.nodes (B.nodes.length - 1) iF trF :=
                        robpPath_snoc hp (ROBPPath.stepFalse hget (ROBPPath.refl iF))
                      have hconsF : ordConsistent ord trF := by
                        intro p hm
                        rcases List.mem_append.mp hm with h1 | h2
                        · exact hcons p h1
                        · obtain rfl := List.mem_singleton.mp h2
                          dsimp only
                          rw [ite_eq_right_iff.mpr fun h => absurd h hij]
                          exact ⟨hboth'.1, hboth'.2, decide_eq_false hltP⟩
                      obtain ⟨eps, h1, h2, h3⟩ := ih iF (by omega) (by omega) ord trF hnd hlen hpF hconsF
                      exact ⟨eps, h1, h2, fun e he p hp_tr => h3 e he p (List.mem_append_left _ hp_tr)⟩
                  · have hnotBoth : ¬(i ∈ ord ∧ j ∈ ord) := fun ⟨hiM, hjM⟩ => by
                      have htr : (memBool i ord && memBool j ord) = true := by
                        rw [memBool_eq_true_v3.mpr hiM, memBool_eq_true_v3.mpr hjM]; rfl
                      exact hboth htr
                    let ordF := ordExtend ord i j false
                    let ordT := ordExtend ord i j true
                    have hspF := ordExtend_spec hnd hij hnotBoth false
                    have hspT := ordExtend_spec hnd hij hnotBoth true
                    let trF := tr ++ [(v, false)]
                    let trT := tr ++ [(v, true)]
                    have hpF : ROBPPath B.nodes (B.nodes.length - 1) iF trF :=
                      robpPath_snoc hp (ROBPPath.stepFalse hget (ROBPPath.refl iF))
                    have hpT : ROBPPath B.nodes (B.nodes.length - 1) iT trT :=
                      robpPath_snoc hp (ROBPPath.stepTrue hget (ROBPPath.refl iT))
                    have hconsF : ordConsistent ordF trF := by
                      intro p hm
                      rcases List.mem_append.mp hm with h1 | h2
                      · have hc0 := hcons p h1
                        dsimp only at hc0 ⊢
                        split_ifs at hc0 ⊢
                        · exact hc0
                        · obtain ⟨hu', hw', hdec⟩ := hc0
                          refine ⟨hspF.2.2.1 _ hu', hspF.2.2.1 _ hw', ?_⟩
                          have hiff := hspF.2.2.2.1 _ hu' _ hw'
                          cases hb : decide (posInList (decodeGtVar (ajpuN k) p.1).1 ord <
                              posInList (decodeGtVar (ajpuN k) p.1).2 ord) with
                          | true =>
                              rw [hb] at hdec; rw [← hdec]
                              exact decide_eq_true (hiff.mpr (of_decide_eq_true hb))
                          | false =>
                              rw [hb] at hdec; rw [← hdec]
                              exact decide_eq_false fun hlt => by
                                have := decide_eq_true (hiff.mp hlt); rw [hb] at this; cases this
                      · obtain rfl := List.mem_singleton.mp h2
                        dsimp only
                        rw [ite_eq_right_iff.mpr fun h => absurd h hij]
                        exact hspF.2.2.2.2
                    have hconsT : ordConsistent ordT trT := by
                      intro p hm
                      rcases List.mem_append.mp hm with h1 | h2
                      · have hc0 := hcons p h1
                        dsimp only at hc0 ⊢
                        split_ifs at hc0 ⊢
                        · exact hc0
                        · obtain ⟨hu', hw', hdec⟩ := hc0
                          refine ⟨hspT.2.2.1 _ hu', hspT.2.2.1 _ hw', ?_⟩
                          have hiff := hspT.2.2.2.1 _ hu' _ hw'
                          cases hb : decide (posInList (decodeGtVar (ajpuN k) p.1).1 ord <
                              posInList (decodeGtVar (ajpuN k) p.1).2 ord) with
                          | true =>
                              rw [hb] at hdec; rw [← hdec]
                              exact decide_eq_true (hiff.mpr (of_decide_eq_true hb))
                          | false =>
                              rw [hb] at hdec; rw [← hdec]
                              exact decide_eq_false fun hlt => by
                                have := decide_eq_true (hiff.mp hlt); rw [hb] at this; cases this
                      · obtain rfl := List.mem_singleton.mp h2
                        dsimp only
                        rw [ite_eq_right_iff.mpr fun h => absurd h hij]
                        exact hspT.2.2.2.2
                    have hlenF : ordF.length ≤ L + 1 := by
                      have := hspF.2.1; dsimp only [ordF] at *; omega
                    have hlenT : ordT.length ≤ L + 1 := by
                      have := hspT.2.1; dsimp only [ordT] at *; omega
                    obtain ⟨epsF, hF1, hFnd, hFtr⟩ :=
                      ih iF (by omega) (by omega) ordF trF hspF.1 hlenF hpF hconsF
                    obtain ⟨epsT, hT1, hTnd, hTtr⟩ :=
                      ih iT (by omega) (by omega) ordT trT hspT.1 hlenT hpT hconsT
                    refine ⟨epsF ++ epsT, ?_, ?_, ?_⟩
                    · rw [List.length_append]
                      have hF1' : 2 ^ ((L - ordF.length) / 2) ≤ epsF.length := hF1
                      have hT1' : 2 ^ ((L - ordT.length) / 2) ≤ epsT.length := hT1
                      have hlenF2 : ordF.length ≤ ord.length + 2 := hspF.2.1
                      have hlenT2 : ordT.length ≤ ord.length + 2 := hspT.2.1
                      by_cases hrem2 : 2 ≤ L - ord.length
                      · have hstepF : (L - ord.length) / 2 - 1 ≤ (L - ordF.length) / 2 := by omega
                        have hstepT : (L - ord.length) / 2 - 1 ≤ (L - ordT.length) / 2 := by omega
                        have hpF2 := Nat.le_trans (Nat.pow_le_pow_right Nat.zero_lt_two hstepF) hF1'
                        have hpT2 := Nat.le_trans (Nat.pow_le_pow_right Nat.zero_lt_two hstepT) hT1'
                        have hsucc : 2 ^ ((L - ord.length) / 2) =
                            2 ^ ((L - ord.length) / 2 - 1) + 2 ^ ((L - ord.length) / 2 - 1) := by
                          have hposD : 1 ≤ (L - ord.length) / 2 := by omega
                          have heq : (L - ord.length) / 2 = ((L - ord.length) / 2 - 1) + 1 := by omega
                          conv_lhs => rw [heq, Nat.pow_succ]
                          omega
                        change 2 ^ ((L - ord.length) / 2) ≤ epsF.length + epsT.length
                        rw [hsucc]
                        exact Nat.add_le_add hpF2 hpT2
                      · have hz : (L - ord.length) / 2 = 0 := by omega
                        change 2 ^ ((L - ord.length) / 2) ≤ epsF.length + epsT.length
                        rw [hz]
                        have hposF : 1 ≤ epsF.length :=
                          Nat.le_trans (Nat.pow_pos Nat.zero_lt_two) hF1'
                        omega
                    · rw [List.map_append]
                      refine List.nodup_append.mpr ⟨hFnd, hTnd, ?_⟩
                      intro x hx y hy heq
                      obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp hx
                      obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp hy
                      have hvF : (v, false) ∈ e₁.tr :=
                        hFtr e₁ he₁ (v, false) (List.mem_append_right _ List.mem_cons_self)
                      have hvT : (v, true) ∈ e₂.tr :=
                        hTtr e₂ he₂ (v, true) (List.mem_append_right _ List.mem_cons_self)
                      exact ajpu_endpoints_disjoint (by omega) B e₁ e₂ v hvF hvT heq
                    · intro e he p hp_tr
                      rcases List.mem_append.mp he with h1 | h2
                      · exact hFtr e h1 p (List.mem_append_left _ hp_tr)
                      · exact hTtr e h2 p (List.mem_append_left _ hp_tr)

/-- **AJPU Exponential `SearchROBP` Lower Bound:**
For every `k : Nat`, every valid `SearchROBP (ajpuGtCNF k)` has size at least
`2 ^ ((k - 4) / 6)` (i.e., `2 ^ Ω(N)` at `N = 27 * k`). -/
theorem ajpuGtCNF_searchROBP_exp_lower_bound (k : Nat) (B : SearchROBP (ajpuGtCNF k)) :
    2 ^ ((k - 4) / 6) ≤ B.size := by
  by_cases hk : 4 ≤ k
  · have hpos : 0 < B.nodes.length := B.one_le_size
    obtain ⟨eps, hcnt0, hnd, _⟩ := ajpuCollectEndpoints hk B B.nodes.length (B.nodes.length - 1)
      (by omega) (by omega) [] []
      List.nodup_nil (by simp only [List.length_nil]; omega)
      (ROBPPath.refl (B.nodes.length - 1)) (fun _ h => by cases h)
    have hsub : ∀ x ∈ eps.map AjpuEndpoint.node, x ∈ List.range B.nodes.length := by
      intro x hx
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
      exact List.mem_range.mpr e.node_lt
    have hle := PigeonholeTreeResolution.nodup_length_le_of_subset
      (eps.map AjpuEndpoint.node) (List.range B.nodes.length) hnd hsub
    simp only [List.length_map, List.length_range] at hle
    have hdiv : ((k - 4) / 3 - 0) / 2 = (k - 4) / 6 := by omega
    have hcnt : 2 ^ ((k - 4) / 6) ≤ eps.length := by
      have h0 : 2 ^ (((k - 4) / 3 - 0) / 2) ≤ eps.length := hcnt0
      rwa [hdiv] at h0
    exact Nat.le_trans hcnt hle
  · have hz : (k - 4) / 6 = 0 := by omega
    rw [hz]
    exact B.one_le_size

/-- **AJPU Exponential Regular Resolution Lower Bound (*STOC 2002* / *ToC 2007*, Theorem 3.10):**
For every `k : Nat`, every valid `RegularResProof (ajpuGtCNF k)` has size at least
`2 ^ ((k - 4) / 6)` (via exact `RegularRes → SearchROBP` duality). -/
theorem ajpuGtCNF_regularRes_exp_lower_bound (k : Nat) (π : RegularResProof (ajpuGtCNF k)) :
    2 ^ ((k - 4) / 6) ≤ π.size := by
  obtain ⟨B, hBle⟩ := regularRes_to_searchROBP π
  exact Nat.le_trans (ajpuGtCNF_searchROBP_exp_lower_bound k B) hBle

/-! ## Section 4: Strict Separation `RegularRes ⊊_p DAGRes` & Complete Three-Tier Hierarchy -/

private theorem sq_le_two_pow_v3 : ∀ r : Nat, 4 ≤ r → r ^ 2 ≤ 2 ^ r
  | 0, h | 1, h | 2, h | 3, h => by omega
  | 4, _ => by decide
  | r + 5, _ => by
      have ih := sq_le_two_pow_v3 (r + 4) (by omega)
      have hsq1 : (r + 5) ^ 2 = (r + 4) ^ 2 + 2 * (r + 4) + 1 := by
        have heq : r + 5 = (r + 4) + 1 := by omega
        rw [heq, Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      have hsq2 : 2 * (r + 4) + 1 ≤ (r + 4) ^ 2 := by
        rw [Nat.pow_two]
        have := Nat.mul_le_mul_right (r + 4) (by omega : 4 ≤ r + 4)
        omega
      rw [Nat.pow_succ 2 (r + 4)]
      omega

private theorem lt_two_pow_v3 : ∀ m : Nat, m < 2 ^ m
  | 0 => by decide
  | m + 1 => by
      have ih := lt_two_pow_v3 m
      rw [Nat.pow_succ]; omega

/-- **Strict Separation `RegularRes ⊊_p DAGRes` (`0` custom axioms):**
1. Every `RegularResProof` embeds directly into `DAGResProof` with identical size.
2. Conversely, no polynomial `(c, d)` bounds `RegularResProof` size in terms of `DAGResProof`
   size: on `ajpuGtCNF k`, general `DAGResProof` has size `≤ 300000 * k ^ 3` while every
   `RegularResProof` (and every `SearchROBP`) requires size `≥ 2 ^ ((k - 4) / 6)`. -/
theorem regularRes_strictly_p_dominated_by_dagRes :
    (∀ {n : Nat} {cnf : CNF n} (π : RegularResProof cnf),
      ∃ δ : DAGResProof cnf, δ.size = π.size) ∧
    (∀ c d : Nat, ∃ k : Nat, 1 ≤ k ∧
      (ajpuGtCNF k).Unsatisfiable ∧
      OptimalProofSystems.unSatWord (SATCertificate.encodeFormula (ajpuGtFormula k)) = true ∧
      (∃ δ : DAGResProof (ajpuGtCNF k), δ.size ≤ 300000 * k ^ 3) ∧
      (∀ π : RegularResProof (ajpuGtCNF k), c * (300000 * k ^ 3 + 1) ^ d < π.size)) := by
  refine ⟨fun π => ⟨regularRes_to_dagRes π, rfl⟩, fun c d => ?_⟩
  let r := max 4 (c + 3 * d + 30 * d + 4)
  let k := 6 * 2 ^ r + 4
  have hr4 : 4 ≤ r := Nat.le_max_left _ _
  have h2r : 16 ≤ 2 ^ r := by
    calc 16 = 2 ^ 4 := rfl
      _ ≤ 2 ^ r := Nat.pow_le_pow_right Nat.zero_lt_two hr4
  have hk1 : 1 ≤ k := by omega
  have huns := ajpuGtCNF_unsat k hk1
  refine ⟨k, hk1, huns.1, huns.2, ajpuGtCNF_dagRes_poly_refutation k hk1, fun π => ?_⟩
  have hlb : 2 ^ (2 ^ r) ≤ π.size := by
    have h1 := ajpuGtCNF_regularRes_exp_lower_bound k π
    have hdiv : (k - 4) / 6 = 2 ^ r := by dsimp only [k]; omega
    rwa [hdiv] at h1
  have hbase : 300000 * k ^ 3 + 1 ≤ 2 ^ (3 * r + 30) := by
    have hk_le : k ≤ 2 ^ (r + 3) := by
      dsimp only [k]
      have h8 : 2 ^ (r + 3) = 8 * 2 ^ r := by
        rw [Nat.pow_add]; have : (2 ^ 3 : Nat) = 8 := rfl; rw [this, Nat.mul_comm]
      omega
    have hcub : k ^ 3 ≤ (2 ^ (r + 3)) ^ 3 := Nat.pow_le_pow_left hk_le 3
    have hpow3 : (2 ^ (r + 3)) ^ 3 = 2 ^ (3 * r + 9) := by
      rw [← Nat.pow_mul]; congr 1; omega
    have hcub' : k ^ 3 ≤ 2 ^ (3 * r + 9) := by
      rwa [hpow3] at hcub
    have h1 : 300000 * k ^ 3 + 1 ≤ 2 ^ 19 * k ^ 3 := by
      have h5 : (2 ^ 5 : Nat) = 32 := rfl
      have h4 : (2 ^ 4 : Nat) = 16 := rfl
      have h10 : 1000 ≤ 2 ^ 10 := by
        rw [show (10 : Nat) = 5 + 5 from rfl, Nat.pow_add, h5]; omega
      have h19 : 300001 ≤ 2 ^ 19 := by
        rw [show (19 : Nat) = 10 + 5 + 4 from rfl, Nat.pow_add, Nat.pow_add, h5, h4]
        have := Nat.mul_le_mul_right (32 * 16) h10
        omega
      have hmul := Nat.mul_le_mul_right (k ^ 3) h19
      have hpos : 1 ≤ k ^ 3 := Nat.pow_pos hk1
      omega
    have h2 : 2 ^ 19 * k ^ 3 ≤ 2 ^ 19 * 2 ^ (3 * r + 9) :=
      Nat.mul_le_mul_left (2 ^ 19) hcub'
    have h3 : 2 ^ 19 * 2 ^ (3 * r + 9) = 2 ^ (3 * r + 28) := by
      rw [← Nat.pow_add]; congr 1; omega
    have h4 : 2 ^ (3 * r + 28) ≤ 2 ^ (3 * r + 30) :=
      Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans (Nat.le_of_eq h3) h4))
  have hpoly : c * (300000 * k ^ 3 + 1) ^ d < 2 ^ (c + (3 * r + 30) * d) := by
    have h1 : (300000 * k ^ 3 + 1) ^ d ≤ (2 ^ (3 * r + 30)) ^ d := Nat.pow_le_pow_left hbase d
    have h2 : (2 ^ (3 * r + 30)) ^ d = 2 ^ ((3 * r + 30) * d) := by rw [← Nat.pow_mul]
    have h1' : (300000 * k ^ 3 + 1) ^ d ≤ 2 ^ ((3 * r + 30) * d) := by rwa [h2] at h1
    have hc_lt : c < 2 ^ c := lt_two_pow_v3 c
    have hpos : 0 < 2 ^ ((3 * r + 30) * d) := Nat.pow_pos Nat.zero_lt_two
    calc c * (300000 * k ^ 3 + 1) ^ d
        ≤ c * 2 ^ ((3 * r + 30) * d) := Nat.mul_le_mul_left c h1'
      _ < 2 ^ c * 2 ^ ((3 * r + 30) * d) := Nat.mul_lt_mul_of_pos_right hc_lt hpos
      _ = 2 ^ (c + (3 * r + 30) * d) := by rw [← Nat.pow_add]
  have hexp : c + (3 * r + 30) * d ≤ 2 ^ r := by
    have hsq : r ^ 2 ≤ 2 ^ r := sq_le_two_pow_v3 r hr4
    have hge : c + 3 * d + 30 * d + 4 ≤ r := Nat.le_max_right _ _
    have h1 : (3 * r + 30) * d = r * (3 * d) + 30 * d := by
      rw [Nat.add_mul, Nat.mul_comm 3 r, Nat.mul_assoc]
    have h2 : r * (3 * d) + r ≤ r * r := by
      have hle1 : 3 * d + 1 ≤ r := by omega
      calc r * (3 * d) + r = r * (3 * d + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ r * r := Nat.mul_le_mul_left r hle1
    have hr2 : r ^ 2 = r * r := Nat.pow_two r
    omega
  exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hpoly (Nat.pow_le_pow_right Nat.zero_lt_two hexp)) hlb

/-- **Complete Unconditional Three-Tier Resolution Refinement Hierarchy
(`TreeRes ⊊_p RegularRes = SearchROBP ⊊_p DAGRes ⊊_p {CP, AC⁰[2]-Frege, Res(⊕)}`):**
Synthesizes the full Resolution hierarchy and upper proof-system separations with `0` custom axioms:
1. **Exact Regular-Resolution / `SearchROBP` Duality (Krajíček 1995):** `RegularRes ↔ SearchROBP`
   with exact size preservation.
2. **Tier 0 → Tier 1 (`TreeRes ⊊_p RegularRes`, Stålmarck / BEGJ):** `TreeRes ≤_p RegularRes`
   (`≤ 2 * size`), separated exponentially on `gtCNF n` (`≤ 3 * n^3 + n` vs `≥ 2 ^ (n - 1)`).
3. **Tier 1 → Tier 2 (`RegularRes ⊊_p DAGRes`, AJPU 2002/2007):** `RegularRes ≤_p DAGRes`
   (exact size), separated exponentially on `ajpuGtCNF k` (`≤ 300000 * k^3` vs `≥ 2 ^ ((k - 4) / 6)`).
4. **Tier 2 → Tier 3 (`DAGRes ⊊_p {CP, AC⁰[2]-Frege, Res(⊕)}` & `AC⁰`-Frege `PHP` LB):**
   - `Res(⊕)` and depth-`6` `AC⁰[2]`-Frege polynomially refute `gridTseitinCNF` (`≤ 2 * m^4 + 1`
     and `O(m^12)`) where every `DAGResProof` requires `≥ 2 ^ (m^2 / 4096)`.
   - Cutting Planes (`CP`) polynomially refutes `phpCNF n` (`≤ 3 * (n + 1)^3`) where `TreeRes`
     requires `≥ 2 ^ n` and every fixed-depth `AC⁰`-Frege proof requires `≥ 2 ^ ⌊n^(1/5^(d+2))⌋`. -/
theorem complete_resolution_refinement_hierarchy :
    -- (1) Exact size-preserving RegularRes <-> SearchROBP duality
    (∀ {n : Nat} (cnf : CNF n),
      (∀ π : RegularResProof cnf, ∃ B : SearchROBP cnf, B.size ≤ π.size) ∧
      (∀ B : SearchROBP cnf, ∃ π : RegularResProof cnf, π.size = B.size)) ∧
    -- (2) Tier 0 -> Tier 1: TreeRes ⊊_p RegularRes via GT_n
    ((∀ {n : Nat} {cnf : CNF n} (t : TreeResProof cnf),
        ∃ π : RegularResProof cnf, π.size ≤ 2 * t.tree.size) ∧
      (∀ c k : Nat, ∃ n : Nat, 2 ≤ n ∧
        (gtCNF n).Unsatisfiable ∧
        OptimalProofSystems.unSatWord (SATCertificate.encodeFormula (gtFormula n)) = true ∧
        (∃ π : RegularResProof (gtCNF n), π.size ≤ 3 * n ^ 3 + n) ∧
        (∀ t : TreeResProof (gtCNF n), c * (3 * n ^ 3 + n + 1) ^ k < t.tree.size))) ∧
    -- (3) Tier 1 -> Tier 2: RegularRes ⊊_p DAGRes via explicit AJPU GT'_n
    ((∀ {n : Nat} {cnf : CNF n} (π : RegularResProof cnf),
        ∃ δ : DAGResProof cnf, δ.size = π.size) ∧
      (∀ c d : Nat, ∃ k : Nat, 1 ≤ k ∧
        (ajpuGtCNF k).Unsatisfiable ∧
        OptimalProofSystems.unSatWord (SATCertificate.encodeFormula (ajpuGtFormula k)) = true ∧
        (∃ δ : DAGResProof (ajpuGtCNF k), δ.size ≤ 300000 * k ^ 3) ∧
        (∀ π : RegularResProof (ajpuGtCNF k), c * (300000 * k ^ 3 + 1) ^ d < π.size))) ∧
    -- (4) Tier 2 -> Tier 3: DAGRes ⊊_p {Res(⊕), AC⁰[2]-Frege, CP} & AC⁰-Frege PHP LB
    (((∀ (m : Nat) (hm : 2 ≤ m),
          ∃ π : ParityExtendedResProof (gridTseitinCNF m hm), π.size ≤ 2 * m ^ 4 + 1) ∧
        (∀ (m : Nat) (hm : 2 ≤ m),
          ∃ π : AC02BoundedProof (gridTseitinCNF m hm) 6,
            π.proof.stepCount ≤ 500000 * m ^ 8 ∧
            π.proof.symbolSize ≤ 130000000000 * m ^ 12) ∧
        (∀ (m : Nat) (hm : 2 ≤ m) (δ : DAGResProof (gridTseitinCNF m hm)),
          2 ^ (m ^ 2 / 4096) ≤ δ.size)) ∧
      ((∀ n : Nat,
          (∃ π : CPProof (phpCNF n), π.size ≤ 3 * (n + 1) ^ 3) ∧
          (∀ t : TreeResProof (phpCNF n), 2 ^ n ≤ t.tree.size)) ∧
        (∀ (d : Nat),
          let E := 5 ^ (d + 2)
          let N₀ := 4 ^ E
          ∀ (n : Nat), N₀ ≤ n →
            ∀ (π : PNP.ParisWilkieAC0FregeIndependence.AC0FregeRefutation (phpCNF n) d),
            4 ≤ natRoot E n ∧ 2 ^ (natRoot E n) ≤ π.symbolSize))) :=
  ⟨fun cnf => regularRes_searchROBP_equiv cnf,
   treeRes_strictly_p_dominated_by_regularRes,
   regularRes_strictly_p_dominated_by_dagRes,
   ⟨⟨gridTseitin_parity_refutation_linear,
     gridTseitin_ac02_poly_refutation,
     gridTseitin_dag_resolution_lower_bound⟩,
    ⟨fun n =>
      let h := cuttingPlanes_exponentially_separates_from_treeRes_on_php n
      ⟨h.1, h.2.1⟩,
     ac0_frege_php_exponential_lower_bound⟩⟩⟩

end PNP.RegularVsDAGResolution
