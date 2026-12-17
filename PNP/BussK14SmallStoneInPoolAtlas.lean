/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BussK14RegRTIAndDagSimTheorem

/-!
# Buss–Kołodziejczyk (2014) Small Stone in Pool Atlas

This top-level Atlas integrates the complete zero-Mathlib (`ml = 0`) formalization of Samuel R.
Buss and Leszek Aleksander Kołodziejczyk, *"Small Stone in Pool"* (*Logical Methods in Computer
Science* 10(2:16), 2014, `arXiv:1405.5626v2`, `https://doi.org/10.2168/LMCS-10(2:16)2014`),
anchored cleanly over `PNP.FregeTreeAndDepthCore`:

1. **Resolution & Pebble Foundations (`PNP.BussK14StoneAndResSystemsCore`):**
   - `StoneDAG` and `Stone(G, m)` CNF encoding (`stoneClauses`), `BForm` / `cnfToBForm` tautology
     semantics (`bussK14_soundness`), `ResTree`, regular `regRTL` / `regWRTL` / `pool` / `regRTI`
     proof systems, decidable `verifyProofBool` verifier, constructive **Proposition 1.8**
     (`bussK14_prop18`), and the generic spine combinator (`Theorems 2.2–2.3`).
2. **`Theorem 1.14` & Unfinished Stone Invariant (`PNP.BussK14PoolAndRegWRTLCore`):**
   - Complete `O(N m^3)` `regWRTL` and `PoolRes` refutations for `Stone(G, m)` across all
     `m ≥ 1` (`bussK14_theorem114`, including `m = 1` 7-node strict `regRTI`, `n = 0`, `n = 1`,
     and `2 ≤ m`), plus the Section 4 `UClause` / `WellFormedUnfinished` / `Claim 4.4–4.5` /
     `Lemma 4.11` infrastructure.
3. **Inline `[BHJ08] Theorem 3.3` & Sub-Graph DAGs (`PNP.BussK14DagSimAndSubGraphCore`):**
   - Self-contained `0`-blackbox tree-like `regRTI` simulation of learned-clause `regRTI` DAGs
     (`dagToRegRTI`, `size ≤ 2 * s * h + 1`), `Figure 6` step combinator, `Lemma 4.12` (`B_2`
     side tree), and `Lemma 4.13(a)` (`buildSubGraphDAG`).
4. **Full `Theorem 1.15` Synthesis (`PNP.BussK14RegRTIAndDagSimTheorem`):**
   - Equation `(4.6)` (`Lemma 4.13(b)`), `Lemma 4.6` (`buildNonExtendible`), the green-leaf
     potential bound (`remBudget`), and **Theorem 1.15** (`bussK14_theorem115`: strict `regRTI`
     refutations of size `≤ 75 * G.N^3 * m^4` for all `m ≥ G.N`).
5. **Decidable Finite Witnesses (`Section 2` below):**
   - `decide`-verified `verifyProofBool` witnesses for `m = 1` strict `regRTI` (size `7`),
     `n = 1, m = 2 < N = 3` `regWRTL` & `PoolRes` refutations, and the `m = 2 < N = 6`
     `Claim 4.5` omitted-vertex sharpness counterexample (`preds = {1:(2,5), 2:(3,6), 3:(4,6)}`).
-/

namespace PNP.BussK14

/-! ## Section 1: Public Theorem Exports and Unified Synthesis -/

/-- Constructive **Proposition 1.8**: every `regWRTL` refutation translates to a `PoolRes`
refutation of equal or smaller size (`prop18_regWRTL_to_pool_refut`). -/
theorem bussK14_prop18 {Γ : List Clause} {t : ResTree} (hw : IsRegWRTL Γ t []) :
    IsPoolProof Γ (regWRTLToPool t) [] ∧ (regWRTLToPool t).size ≤ t.size :=
  prop18_regWRTL_to_pool_refut hw

/-- Soundness of all four resolution proof systems (`regRTL`, `regWRTL`, `pool`, `regRTI`): any
refutation of `Γ` certifies `(cnfToBForm Γ).neg.IsTautology`. -/
theorem bussK14_soundness {mode : ProofMode} {Γ : List Clause} {t : ResTree}
    (hp : IsProofOf mode Γ t []) :
    (cnfToBForm Γ).neg.IsTautology :=
  refutation_implies_bForm_neg_taut hp

/-- Unsatisfiability of `Stone(G, m)` as a Boolean tautology for every `G : StoneDAG` and
every `m ≥ 1`. -/
theorem bussK14_stone_bForm_tautology (G : StoneDAG) (m : Nat) (hm : 1 ≤ m) :
    (cnfToBForm (stoneClauses G m)).neg.IsTautology := by
  obtain ⟨⟨tW, hW, _⟩, _⟩ := bussK14_theorem114 G m hm
  exact bussK14_soundness hW

/-- Unified `BussK14` main synthesis combining `Theorem 1.14`, `Theorem 1.15`, `Proposition 1.8`,
`[BHJ08] Theorem 3.3`, and `BForm` soundness over a single zero-Mathlib import chain. -/
theorem bussK14_main_synthesis (G : StoneDAG) :
    (∀ m, 1 ≤ m →
      (∃ tW, IsRegWRTL (stoneClauses G m) tW [] ∧ tW.size ≤ 28 * G.N * (m * m * m)) ∧
      (∃ tP, IsPoolProof (stoneClauses G m) tP [] ∧ tP.size ≤ 28 * G.N * (m * m * m)) ∧
      (cnfToBForm (stoneClauses G m)).neg.IsTautology) ∧
    (∀ m, G.N ≤ m →
      ∃ tR : ResTree, IsRegRTI (stoneClauses G m) tR [] ∧
        tR.size ≤ 75 * (G.N * G.N * G.N) * (m * m * m * m) ∧
        (cnfToBForm (stoneClauses G m)).neg.IsTautology) ∧
    (∀ (Γ : List Clause) (t : ResTree), IsRegWRTL Γ t [] →
      IsPoolProof Γ (regWRTLToPool t) [] ∧ (regWRTLToPool t).size ≤ t.size) ∧
    (∀ (Γ learned0 : List Clause) (D : List DAGNode) (u : Nat) (banned : List Nat),
      DAGWellFormed D → DAGValid Γ learned0 D → u < D.length →
      DAGIsRegularFrom D u banned →
      (dagToRegRTI D u).ValidDeriv .regRTI Γ learned0 ∧
      (dagToRegRTI D u).IsRegularFrom banned ∧
      Clause.Eqv (dagToRegRTI D u).root (dagClause D u) ∧
      (dagToRegRTI D u).size ≤ 2 * D.length * dagHeight D u + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨hW, hP⟩ := bussK14_theorem114 G m hm
    exact ⟨hW, hP, bussK14_stone_bForm_tautology G m hm⟩
  · intro m hNm
    obtain ⟨tR, hR, hsz⟩ := bussK14_theorem115 G m hNm
    exact ⟨tR, hR, hsz, bussK14_soundness hR⟩
  · intro Γ t hw
    exact bussK14_prop18 hw
  · intro Γ learned0 D u banned hwf hval hu hreg
    exact bussK14_bhj08_thm33 hwf hval hu banned hreg

/-! ## Section 2: `decide`-Verified Finite Witnesses -/

/-- Minimal non-trivial Stone DAG (`N = 3, n = 1, pred(1) = (2, 3)`). -/
def witnessDagM1 : StoneDAG where
  N := 3
  n := 1
  n_lt_N := by decide
  pred1 := fun _ => 2
  pred2 := fun _ => 3
  pred_spec := fun i hi1 hi => by
    have : i = 1 := by omega
    subst this
    decide

/-- Concrete 7-node strict `regRTI` refutation of `Stone(witnessDagM1, 1)`. -/
def witnessRefuteM1 : ResTree :=
  stoneRefuteM1 witnessDagM1

/-- The `m = 1` witness has exact tree size `7`. -/
theorem witnessRefuteM1_size : witnessRefuteM1.size = 7 := rfl

/-- `decide`-verified `verifyProofBool` certificate for the 7-node strict `regRTI` refutation. -/
theorem witnessRefuteM1_verify_bool :
    verifyProofBool .regRTI (stoneClauses witnessDagM1 1) witnessRefuteM1 [] = true := by
  decide

/-- Prop-level strict `regRTI` validity and Boolean tautology witness for `m = 1`. -/
theorem witnessRefuteM1_valid :
    IsRegRTI (stoneClauses witnessDagM1 1) witnessRefuteM1 [] ∧
    (cnfToBForm (stoneClauses witnessDagM1 1)).neg.IsTautology := by
  have hv := verifyProofBool_eq_true_iff.mp witnessRefuteM1_verify_bool
  exact ⟨hv, bussK14_soundness hv⟩

/-- Concrete `regWRTL` refutation of `Stone(witnessDagM1, 2)` (`n = 1, m = 2 < N = 3`). -/
def witnessRefuteWRTL_N1 : ResTree :=
  stoneRefuteWRTL witnessDagM1 2

/-- Constructive `Proposition 1.8` `PoolRes` image of `witnessRefuteWRTL_N1`. -/
def witnessPool_N1 : ResTree :=
  regWRTLToPool witnessRefuteWRTL_N1

/-- `decide`-verified `verifyProofBool` certificate for `witnessRefuteWRTL_N1` (`regWRTL`). -/
theorem witnessRefuteWRTL_N1_verify_bool :
    verifyProofBool .regWRTL (stoneClauses witnessDagM1 2) witnessRefuteWRTL_N1 [] = true := by
  decide

/-- `decide`-verified `verifyProofBool` certificate for `witnessPool_N1` (`pool`). -/
theorem witnessPool_N1_verify_bool :
    verifyProofBool .pool (stoneClauses witnessDagM1 2) witnessPool_N1 [] = true := by
  decide

/-- Prop-level `regWRTL` and `PoolRes` validity and explicit size bound for `n = 1, m = 2`. -/
theorem witnessRefute_N1_M2_valid :
    IsRegWRTL (stoneClauses witnessDagM1 2) witnessRefuteWRTL_N1 [] ∧
    IsPoolProof (stoneClauses witnessDagM1 2) witnessPool_N1 [] ∧
    witnessRefuteWRTL_N1.size ≤ 28 * witnessDagM1.N * (2 * 2 * 2) ∧
    witnessPool_N1.size ≤ witnessRefuteWRTL_N1.size := by
  refine ⟨verifyProofBool_eq_true_iff.mp witnessRefuteWRTL_N1_verify_bool,
    verifyProofBool_eq_true_iff.mp witnessPool_N1_verify_bool, by decide, by decide⟩

/-- Sharpness DAG (`N = 6, n = 4, preds = {1:(2,5), 2:(3,6), 3:(4,6), 4:(5,6)}`) showing why
`Claim 4.5` requires `m ≥ G.N`. -/
def witnessDagE2 : StoneDAG where
  N := 6
  n := 4
  n_lt_N := by decide
  pred1 := fun i => i + 1
  pred2 := fun i => if i = 1 then 5 else 6
  pred_spec := fun i hi1 hi => by
    have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide

/-- Unfinished stone clause `C = [(1, 1), (2, 2), (3, 2)]` over `m = 2 < 6` stones. -/
def witnessUClauseE2 : UClause :=
  [(1, 1), (2, 2), (3, 2)]

/-- `witnessUClauseE2` is well-formed (`Definition 4.2`) under the zero learning map and
`poolDoms = [1, 2, 3]`. -/
theorem witnessE2_wellFormed :
    WellFormedUnfinished witnessDagE2 2 (fun _ _ => 0) witnessUClauseE2 [1, 2, 3] := by
  have hsort : witnessUClauseE2.IsSorted := by
    intro ℓ₁ ℓ₂ h12 h2
    simp only [witnessUClauseE2, List.length_cons, List.length_nil] at h2
    have hcases : (ℓ₁ = 0 ∧ ℓ₂ = 1) ∨ (ℓ₁ = 0 ∧ ℓ₂ = 2) ∨ (ℓ₁ = 1 ∧ ℓ₂ = 2) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  dsimp only [WellFormedUnfinished]
  rw [ite_false_of (by decide)]
  refine ⟨hsort, by decide, by decide, by decide, by decide, by decide, ?_, by decide⟩
  intro ℓ hℓ hnb p hp
  have hℓ_cases : ℓ = 0 ∨ ℓ = 2 := by
    have : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 := by
      simp only [witnessUClauseE2, List.length_cons, List.length_nil] at hℓ
      omega
    rcases this with rfl | rfl | rfl
    · exact Or.inl rfl
    · simp only [isBypassed, witnessUClauseE2, maxBypasserIdx] at hnb
      contradiction
    · exact Or.inr rfl
  rcases hℓ_cases with rfl | rfl
  · simp only [witnessDagE2, witnessUClauseE2, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact Or.inl (by decide)
    · refine Or.inr (Or.inl ⟨Or.inl (by decide), by decide⟩)
  · simp only [witnessDagE2, witnessUClauseE2, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine Or.inr (Or.inr ⟨by decide, by decide, ?_⟩)
      rintro (h4 | hall)
      · exact absurd h4 (by decide)
      · exact absurd (hall 1 (by decide) (by decide)) (by decide)
    · refine Or.inr (Or.inl ⟨Or.inl (by decide), by decide⟩)

/-- `chooseNextVertex` selects vertex `i_4 = 4` on `witnessUClauseE2`. -/
theorem witnessE2_chooseNext :
    chooseNextVertex witnessDagE2 2 (fun _ _ => 0) witnessUClauseE2 = some 4 := by
  decide

/-- **`Claim 4.5` sharpness (`m = 2 < N = 6`):** extending `witnessUClauseE2` at `i_4 = 4`
omits at least one vertex of `witnessUClauseE2` from `nextCt` for every stone `t ∈ {1, 2}`
(specifically omitting `(2, 2)` and `(3, 2)` for `t = 1`, and `(3, 2)` for `t = 2`). -/
theorem witnessE2_omitted_vertex :
    ∀ t ∈ range1 2, ∃ p ∈ witnessUClauseE2, p ∉ nextCt witnessDagE2 witnessUClauseE2 4 t := by
  decide

end PNP.BussK14
