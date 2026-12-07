/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RandomKCNFExpansionConcentrationCore
import PNP.BSWWidthSizeAndExpanderRes

/-!
# Chvátal–Szemerédi (1988) & Ben-Sasson–Wigderson (2001) High-Probability `2^{Ω(n)}` `DAGRes` Lower Bounds

Couples the finite `k`-CNF boundary-expansion concentration and unsatisfiability threshold from
`PNP.RandomKCNFExpansionConcentrationCore` with the Ben-Sasson–Wigderson (2001) size–width engine
(`PNP.DAGResolutionWidthSize` / `PNP.BSWWidthSizeAndExpanderRes`) to formalize:

1. **Fractional Boundary-Expander `DAGRes` & `TreeRes` Width Engine (`Section 1`):**
   - Proves `cnfWidth_kcnf_le` (`cnfWidth F.toCNF ≤ k`).
   - Proves `kcnf_fracBoundaryExpander_dagRes_width_lb`: whenever `IsFracBoundaryExpander (kcnfMatrix F)
     r cNum cDen` with `1 ≤ cNum`, `1 ≤ cDen`, `2 ≤ r`, every `DAGResProof F.toCNF` satisfies
     `cNum * (r / 2 + 1) ≤ cDen * π.width` (directly accommodating `k = 3`, where `cNum / cDen = 3 / 4`,
     as well as all `k ≥ 4`).
   - Deduces exponential size lower bounds `2 ^ ((w - k) ^ 2 / (8 * n))` for `DAGResProof` via
     `bsw_dag_width_to_size` and `2 ^ (w - k)` for `TreeResProof` via `treeRes_embeds_in_dagRes` and
     `bsw_tree_width_to_size`.

2. **Chvátal–Szemerédi / BSW High-Probability Linear-Density Lower Bounds (`Section 2`):**
   - Proves `chvatal_szemeredi_random_kcnf_dagRes_exp_lb`: for every constant `k ≥ 3` and every
     density `Δ` above the unsatisfiability threshold `(2 : ℝ) ^ k * Real.log 2 ≤ (Δ : ℝ)`,
     for all `n ≥ n₀(k, Δ)`, outside a bad event of fraction `≤ C_bad / n` (`O(1 / n)`), every
     `F : KCNF n k (Δ * n)` in `goodRandomKCNFs n k Δ` is simultaneously unsatisfiable, requires
     `DAGRes` width `≥ n / C_w`, requires `DAGRes` size `≥ 2 ^ (n / C_sz)`, and requires `TreeRes`
     size `≥ 2 ^ (n / C_w - k)`.
   - Specializes explicitly to random `3`-CNFs (`k = 3`, every `Δ ≥ 6`) in `random_3cnf_dagRes_exp_lb`.

3. **Superlinear Density–Width & Size–Width Trade-Off Regime (`Section 3`):**
   - Formalizes `bsw_superlinear_density_width_and_size_tradeoff` for parametric rational slack
     `2 * b < d * (k - 2)` (`d / b = 2 / (k - 2) + δ`) and growing density `Δ`:
     width `Ω(n / (T * Δ ^ (d / b)))` and `TreeRes` size `2 ^ Ω(n / (T * Δ ^ (d / b)))` up to
     `m = n ^ (k / 2 - ε)`, and `DAGRes` size `2 ^ Ω(n / (T ^ 2 * Δ ^ (2 * d / b)))` via
     `bsw_dag_width_to_size` up to `m = n ^ ((k + 2) / 4 - ε)`.
   - Documents honestly in `bsw_density_exponent_thresholds` why `n / Δ ^ (2 / (k - 2))` collapses
     to `O(1)` at `m = Θ(n ^ (k / 2))` (the birthday/unit-cascade barrier, strictly below
     `n ^ ((k + 1) / 2 - ε)`) and why `w ^ 2 / n` collapses at `m = Θ(n ^ ((k + 2) / 4))`.

## References

- Vašek Chvátal and Endre Szemerédi (1988), *"Many hard examples for resolution"*, J. ACM 35(4),
  759–766 (`doi:10.1145/48014.48016`).
- Eli Ben-Sasson and Avi Wigderson (2001), *"Short proofs are narrow — resolution made simple"*,
  J. ACM 48(2), 149–169 (`doi:10.1145/375827.375835`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ChvatalSzemerediRandomResLB

open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BSWWidthSizeAndExpanderRes
open PNP.ABSRWGenerator
open PNP.HrubesPudlakRandomCNFCPLB
open PNP.RandomKCNFExpansionConcentrationCore
open PNP.FiniteSearch (Assignment)

/-! ## Section 1: `KCNF` Width & Fractional Boundary-Expander Resolution Width Engine -/

private theorem kcnf_toCNF_mem_iff {n k m : Nat} (F : KCNF n k m) (c : Clause n) :
    c ∈ F.toCNF ↔ ∃ i : Fin m, (F i).toClause = c := by
  simp only [KCNF.toCNF, List.mem_map, List.mem_finRange, true_and]

private theorem list_foldl_max_le_bound {α : Type} (l : List α) (f : α → Nat) (init B : Nat)
    (hi : init ≤ B) (h : ∀ x ∈ l, f x ≤ B) :
    l.foldl (fun acc x => max acc (f x)) init ≤ B := by
  induction l generalizing init with
  | nil => exact hi
  | cons x xs ih =>
      exact ih (max init (f x)) (max_le hi (h x List.mem_cons_self))
        (fun y hy => h y (List.mem_cons_of_mem x hy))

/-- Every `m`-clause `k`-CNF formula `F : KCNF n k m` has initial CNF clause width at most `k`. -/
theorem cnfWidth_kcnf_le {n k m : Nat} (F : KCNF n k m) :
    cnfWidth F.toCNF ≤ k := by
  dsimp only [cnfWidth]
  refine list_foldl_max_le_bound F.toCNF clauseWidth 0 k (Nat.zero_le k) fun c hc => ?_
  obtain ⟨i, rfl⟩ := (kcnf_toCNF_mem_iff F c).mp hc
  calc clauseWidth (F i).toClause
      = (dedupLits (F i).toClause).length := rfl
    _ ≤ (F i).toClause.length := length_dedupLits_le _
    _ = k := by simp [KClause.toClause, List.length_map, List.length_finRange]

/-- Semantic implication from a row subset `I : List (Fin m)` of `F` to a clause `c : Clause n`:
every assignment satisfying all clauses `(F i).toClause` for `i ∈ I` also satisfies `c`. -/
def ClauseImpliesRows {n k m : Nat} (F : KCNF n k m) (I : List (Fin m)) (c : Clause n) : Prop :=
  ∀ a : Assignment n, (∀ i ∈ I, (F i).toClause.eval a = true) → c.eval a = true

/-- A duplicate-free list `I : List (Fin m)` is a minimum-cardinality implying row set for `c`
under `F` when `ClauseImpliesRows F I c` holds and no shorter duplicate-free list implies `c`. -/
def MinImplyingRows {n k m : Nat} (F : KCNF n k m) (I : List (Fin m)) (c : Clause n) : Prop :=
  I.Nodup ∧ ClauseImpliesRows F I c ∧
    ∀ J : List (Fin m), J.Nodup → J.length < I.length → ¬ ClauseImpliesRows F J c

private theorem clauseImpliesRows_of_exists_le {n k m : Nat} (F : KCNF n k m)
    {c : Clause n} {r : Nat}
    (hex : ∃ J : List (Fin m), J.Nodup ∧ J.length ≤ r ∧ ClauseImpliesRows F J c) :
    ∃ I : List (Fin m), I.length ≤ r ∧ MinImplyingRows F I c := by
  classical
  let P : Nat → Prop := fun len =>
    ∃ I : List (Fin m), I.Nodup ∧ I.length = len ∧ ClauseImpliesRows F I c
  have hexP : ∃ len : Nat, P len := by
    rcases hex with ⟨J, hJnd, _, hJimp⟩
    exact ⟨J.length, J, hJnd, rfl, hJimp⟩
  let minLen : Nat := Nat.find hexP
  obtain ⟨I, hInd, hIlen, hIimp⟩ := Nat.find_spec hexP
  rcases hex with ⟨J₀, hJ₀nd, hJ₀len, hJ₀imp⟩
  have hmin_le : minLen ≤ J₀.length := Nat.find_min' hexP ⟨J₀, hJ₀nd, rfl, hJ₀imp⟩
  refine ⟨I, by omega, hInd, hIimp, fun J hJnd hJlt hJimp => ?_⟩
  have hlt : J.length < minLen := by omega
  exact Nat.find_min hexP hlt ⟨J, hJnd, rfl, hJimp⟩

private theorem clauseImpliesRows_weaken {n k m : Nat} (F : KCNF n k m)
    {I : List (Fin m)} {c₀ c : Clause n}
    (himp : ClauseImpliesRows F I c₀) (hsub : ∀ l ∈ c₀, l ∈ c) :
    ClauseImpliesRows F I c := by
  intro a ha
  have h0 := himp a ha
  rw [Clause.eval_eq_true_iff] at h0 ⊢
  rcases h0 with ⟨l, hl0, hla⟩
  exact ⟨l, hsub l hl0, hla⟩

private theorem clauseImpliesRows_resolve {n k m : Nat} (F : KCNF n k m)
    {I_L I_R : List (Fin m)} {v : Fin n} {c_L c_R c : Clause n}
    (hL : ClauseImpliesRows F I_L c_L) (hR : ClauseImpliesRows F I_R c_R)
    (hcL : ∀ l ∈ c_L, l = ⟨v, true⟩ ∨ l ∈ c)
    (hcR : ∀ l ∈ c_R, l = ⟨v, false⟩ ∨ l ∈ c) :
    ClauseImpliesRows F (dedupLits (I_L ++ I_R)) c := by
  intro a ha
  have haL : ∀ i ∈ I_L, (F i).toClause.eval a = true := fun i hi =>
    ha i (mem_dedupLits.mpr (List.mem_append_left _ hi))
  have haR : ∀ i ∈ I_R, (F i).toClause.eval a = true := fun i hi =>
    ha i (mem_dedupLits.mpr (List.mem_append_right _ hi))
  have hsatL := hL a haL
  have hsatR := hR a haR
  rw [Clause.eval_eq_true_iff] at hsatL hsatR ⊢
  rcases hsatL with ⟨lL, hlL_mem, hlL_eval⟩
  rcases hsatR with ⟨lR, hlR_mem, hlR_eval⟩
  rcases hcL lL hlL_mem with rfl | hlLc
  · rcases hcR lR hlR_mem with rfl | hlRc
    · dsimp only [Lit.eval] at hlL_eval hlR_eval
      cases hav : a v <;> simp [hav] at hlL_eval hlR_eval
    · exact ⟨lR, hlRc, hlR_eval⟩
  · exact ⟨lL, hlLc, hlL_eval⟩

private theorem dagSteps_first_bad {n k m r : Nat} (F : KCNF n k m)
    (hr2 : 2 ≤ r) (hsat_r : ∀ I : List (Fin m), I.Nodup → I.length ≤ r →
      ∃ a : Assignment n, ∀ i ∈ I, (F i).toClause.eval a = true)
    (π : DAGResProof F.toCNF) :
    ∃ c : Clause n, (∃ s ∈ π.steps, s.clause = c) ∧
      (∀ I : List (Fin m), I.Nodup → I.length ≤ r / 2 → ¬ ClauseImpliesRows F I c) ∧
      (∃ I : List (Fin m), I.Nodup ∧ I.length ≤ r ∧ ClauseImpliesRows F I c) := by
  let SmallImplies : Clause n → Prop := fun c =>
    ∃ I : List (Fin m), I.Nodup ∧ I.length ≤ r / 2 ∧ ClauseImpliesRows F I c
  have hstep : ∀ (steps : List (DAGResStep n)) (prev : List (Clause n)),
      dagStepsValid F.toCNF prev steps = true →
      (∀ c ∈ prev, SmallImplies c) →
      (∃ s ∈ steps, ¬ SmallImplies s.clause) →
      ∃ s ∈ steps, ¬ SmallImplies s.clause ∧
        ∃ I : List (Fin m), I.Nodup ∧ I.length ≤ r ∧ ClauseImpliesRows F I s.clause := by
    intro steps
    induction steps with
    | nil =>
        intro _ _ _ ⟨_, hs, _⟩
        cases hs
    | cons d ds ih =>
        intro prev hval hprev hbad
        simp only [dagStepsValid, Bool.and_eq_true] at hval
        obtain ⟨hdval, hdsval⟩ := hval
        by_cases hdSmall : SmallImplies d.clause
        · have hprev' : ∀ c ∈ prev ++ [d.clause], SmallImplies c := by
            intro c hc
            rcases List.mem_append.mp hc with h | h
            · exact hprev c h
            · rw [List.mem_singleton] at h; exact h ▸ hdSmall
          have hbad' : ∃ s ∈ ds, ¬ SmallImplies s.clause := by
            rcases hbad with ⟨s, hs, hns⟩
            rcases List.mem_cons.mp hs with rfl | hds
            · exact absurd hdSmall hns
            · exact ⟨s, hds, hns⟩
          obtain ⟨s, hs, hns, hI⟩ := ih (prev ++ [d.clause]) hdsval hprev' hbad'
          exact ⟨s, List.mem_cons_of_mem _ hs, hns, hI⟩
        · refine ⟨d, List.mem_cons_self, hdSmall, ?_⟩
          cases d with
          | axiomClause c =>
              exfalso
              apply hdSmall
              simp only [DAGResStep.isValid, decide_eq_true_eq] at hdval
              obtain ⟨i, rfl⟩ := (kcnf_toCNF_mem_iff F c).mp hdval
              refine ⟨[i], List.nodup_singleton i, by simp; omega, fun a ha => ?_⟩
              exact ha i List.mem_cons_self
          | weaken idx c =>
              exfalso
              apply hdSmall
              dsimp only [DAGResStep.isValid] at hdval
              cases hget : prev[idx]? with
              | none => rw [hget] at hdval; cases hdval
              | some c₀ =>
                  rw [hget] at hdval
                  simp only [List.all_eq_true, decide_eq_true_eq] at hdval
                  obtain ⟨I, hInd, hIlen, hIimp⟩ := hprev c₀ (List.mem_of_getElem? hget)
                  exact ⟨I, hInd, hIlen, clauseImpliesRows_weaken F hIimp hdval⟩
          | resolve v iL iR c =>
              dsimp only [DAGResStep.isValid] at hdval
              cases hgetL : prev[iL]? with
              | none => rw [hgetL] at hdval; cases hdval
              | some cL =>
                  cases hgetR : prev[iR]? with
                  | none => rw [hgetL, hgetR] at hdval; cases hdval
                  | some cR =>
                      rw [hgetL, hgetR] at hdval
                      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                        Bool.or_eq_true] at hdval
                      obtain ⟨⟨⟨_, _⟩, hcL⟩, hcR⟩ := hdval
                      obtain ⟨IL, hILnd, hILlen, hILimp⟩ := hprev cL (List.mem_of_getElem? hgetL)
                      obtain ⟨IR, hIRnd, hIRlen, hIRimp⟩ := hprev cR (List.mem_of_getElem? hgetR)
                      refine ⟨dedupLits (IL ++ IR), nodup_dedupLits _, ?_,
                        clauseImpliesRows_resolve F hILimp hIRimp hcL hcR⟩
                      calc (dedupLits (IL ++ IR)).length
                          ≤ (IL ++ IR).length := length_dedupLits_le _
                        _ = IL.length + IR.length := List.length_append
                        _ ≤ r / 2 + r / 2 := Nat.add_le_add hILlen hIRlen
                        _ ≤ r := by omega
  have hnil_bad : ∃ s ∈ π.steps, ¬ SmallImplies s.clause := by
    refine ⟨π.steps.getLast π.nonempty, List.getLast_mem π.nonempty, ?_⟩
    rw [π.last_nil]
    rintro ⟨I, hInd, hIlen, hIimp⟩
    obtain ⟨a, ha⟩ := hsat_r I hInd (le_trans hIlen (by omega))
    have hcontra := hIimp a ha
    cases hcontra
  obtain ⟨s, hs_mem, hns, hI⟩ := hstep π.steps [] π.valid (fun _ h => nomatch h) hnil_bad
  exact ⟨s.clause, ⟨s, hs_mem, rfl⟩, fun I hnd hlen => fun h => hns ⟨I, hnd, hlen, h⟩, hI⟩

private theorem clause_eval_update_irrel_clause {n : Nat} (c : Clause n) (a : Assignment n)
    (v : Fin n) (b : Bool) (hno : ∀ l ∈ c, l.var ≠ v) :
    c.eval (fun w => if w = v then b else a w) = c.eval a := by
  induction c with
  | nil => rfl
  | cons l rest ih =>
      simp only [Clause.eval_cons]
      have hl : l.eval (fun w => if w = v then b else a w) = l.eval a := by
        dsimp only [Lit.eval]
        simp [hno l List.mem_cons_self]
      have hrest := ih (fun l' hl' => hno l' (List.mem_cons_of_mem _ hl'))
      rw [hl, hrest]

private theorem minImplyingRows_uniqueNeighbor_mem_clause {n k m : Nat} (F : KCNF n k m)
    {I : List (Fin m)} {c : Clause n} (hmin : MinImplyingRows F I c)
    {v : Fin n} (hv : v ∈ uniqueNeighbors (kcnfMatrix F) I) :
    ∃ l ∈ c, l.var = v := by
  by_contra hno
  have hno' : ∀ l ∈ c, l.var ≠ v := fun l hl heq => hno ⟨l, hl, heq⟩
  obtain ⟨i₀, hi₀I, _, _, hrepair⟩ := kcnf_unique_flip_repair F hv
  let I' : List (Fin m) := I.erase i₀
  have hI'nd : I'.Nodup := hmin.1.erase i₀
  have hI'len : I'.length < I.length := by
    rw [List.length_erase_of_mem hi₀I]
    exact Nat.sub_lt (List.length_pos_of_mem hi₀I) Nat.zero_lt_one
  have hnot_imp : ¬ ClauseImpliesRows F I' c := hmin.2.2 I' hI'nd hI'len
  have hex_counter : ∃ a : Assignment n,
      (∀ i ∈ I', (F i).toClause.eval a = true) ∧ c.eval a = false := by
    by_contra hnone
    apply hnot_imp
    intro a ha
    by_contra hc_false
    exact hnone ⟨a, ha, Bool.eq_false_of_not_eq_true hc_false⟩
  obtain ⟨a, haI', hc_false⟩ := hex_counter
  obtain ⟨b, hb_i₀, hb_other⟩ := hrepair a
  let a' : Assignment n := fun w => if w = v then b else a w
  have haI_sat : ∀ i ∈ I, (F i).toClause.eval a' = true := by
    intro i hiI
    by_cases hi : i = i₀
    · rcases hi with rfl; exact hb_i₀
    · have hiI' : i ∈ I' := (List.mem_erase_of_ne hi).mpr hiI
      rw [hb_other i hiI hi]
      exact haI' i hiI'
  have hc_true := hmin.2.1 a' haI_sat
  rw [clause_eval_update_irrel_clause c a v b hno'] at hc_true
  rw [hc_true] at hc_false
  cases hc_false

private theorem uniqueNeighbors_length_le_clauseWidth {n k m : Nat} (F : KCNF n k m)
    (I : List (Fin m)) (c : Clause n)
    (hcov : ∀ v ∈ uniqueNeighbors (kcnfMatrix F) I, ∃ l ∈ c, l.var = v) :
    (uniqueNeighbors (kcnfMatrix F) I).length ≤ clauseWidth c := by
  classical
  have hnd : (uniqueNeighbors (kcnfMatrix F) I).Nodup := uniqueNeighbors_nodup (kcnfMatrix F) I
  have h1 : (uniqueNeighbors (kcnfMatrix F) I).length =
      (uniqueNeighbors (kcnfMatrix F) I).toFinset.card :=
    (List.toFinset_card_of_nodup hnd).symm
  have hsub : (uniqueNeighbors (kcnfMatrix F) I).toFinset ⊆
      (dedupLits c).toFinset.image Lit.var := by
    intro v hv
    rw [List.mem_toFinset] at hv
    obtain ⟨l, hl, rfl⟩ := hcov v hv
    exact Finset.mem_image_of_mem Lit.var (List.mem_toFinset.mpr (mem_dedupLits.mpr hl))
  calc (uniqueNeighbors (kcnfMatrix F) I).length
      = (uniqueNeighbors (kcnfMatrix F) I).toFinset.card := h1
    _ ≤ ((dedupLits c).toFinset.image Lit.var).card := Finset.card_le_card hsub
    _ ≤ (dedupLits c).toFinset.card := Finset.card_image_le
    _ ≤ (dedupLits c).length := List.toFinset_card_le _
    _ = clauseWidth c := rfl

/-- **Fractional Boundary-Expander `DAGRes` Width Lower Bound (`kcnf_fracBoundaryExpander_dagRes_width_lb`):**
if `F : KCNF n k m` has `IsFracBoundaryExpander (kcnfMatrix F) r cNum cDen` with `1 ≤ cNum`,
`1 ≤ cDen`, and `2 ≤ r`, then EVERY general `DAGResProof F.toCNF` satisfies
`cNum * (r / 2 + 1) ≤ cDen * π.width`. -/
theorem kcnf_fracBoundaryExpander_dagRes_width_lb {n k m r cNum cDen : Nat} (F : KCNF n k m)
    (hcNum : 1 ≤ cNum) (hcDen : 1 ≤ cDen) (hr2 : 2 ≤ r)
    (hexp : IsFracBoundaryExpander (kcnfMatrix F) r cNum cDen)
    (π : DAGResProof F.toCNF) :
    cNum * (r / 2 + 1) ≤ cDen * π.width := by
  have hsat_r : ∀ I : List (Fin m), I.Nodup → I.length ≤ r →
      ∃ a : Assignment n, ∀ i ∈ I, (F i).toClause.eval a = true :=
    fun I hInd hIlen => kcnf_fracBoundaryExpander_local_sat F hcNum hcDen hexp I hInd hIlen
  obtain ⟨c, ⟨s, hs_mem, rfl⟩, hno_small, hex_r⟩ := dagSteps_first_bad F hr2 hsat_r π
  obtain ⟨I, hIlen, hmin⟩ := clauseImpliesRows_of_exists_le F hex_r
  have hI_gt : r / 2 + 1 ≤ I.length := by
    by_contra hlt
    exact hno_small I hmin.1 (by omega) hmin.2.1
  have hcov : ∀ v ∈ uniqueNeighbors (kcnfMatrix F) I, ∃ l ∈ s.clause, l.var = v :=
    fun v hv => minImplyingRows_uniqueNeighbor_mem_clause F hmin hv
  have hu_le : (uniqueNeighbors (kcnfMatrix F) I).length ≤ clauseWidth s.clause :=
    uniqueNeighbors_length_le_clauseWidth F I s.clause hcov
  have hcw_le : clauseWidth s.clause ≤ π.width := clauseWidth_le_dagStepsWidth hs_mem
  have hexpI := hexp I hmin.1 hIlen
  calc cNum * (r / 2 + 1) ≤ cNum * I.length := Nat.mul_le_mul_left cNum hI_gt
    _ ≤ cDen * (uniqueNeighbors (kcnfMatrix F) I).length := hexpI
    _ ≤ cDen * clauseWidth s.clause := Nat.mul_le_mul_left cDen hu_le
    _ ≤ cDen * π.width := Nat.mul_le_mul_left cDen hcw_le

/-- Explicit width-to-size exponential lower bounds for `DAGResProof` (`2 ^ ((w - k) ^ 2 / (8 * n))`)
and `TreeResProof` (`2 ^ (w - k)`) from fractional boundary expansion of `kcnfMatrix F`. -/
theorem kcnf_fracBoundaryExpander_width_and_size_lb {n k m r cNum cDen : Nat} (F : KCNF n k m)
    (hcNum : 1 ≤ cNum) (hcDen : 1 ≤ cDen) (hr2 : 2 ≤ r)
    (hexp : IsFracBoundaryExpander (kcnfMatrix F) r cNum cDen) :
    let w := (cNum * (r / 2 + 1)) / cDen
    (∀ π : DAGResProof F.toCNF, w ≤ π.width ∧ 2 ^ ((w - k) ^ 2 / (8 * n)) ≤ π.size) ∧
    (∀ t : TreeResProof F.toCNF, w ≤ treeResWidth t.tree ∧
      2 ^ (w - k) ≤ t.tree.leaves ∧ 2 ^ (w - k) ≤ t.tree.size) := by
  intro w
  have hw_dag : ∀ π : DAGResProof F.toCNF, w ≤ π.width := by
    intro π
    dsimp only [w]
    exact Nat.div_le_of_le_mul (kcnf_fracBoundaryExpander_dagRes_width_lb F hcNum hcDen hr2 hexp π)
  have hw_tree : ∀ t : TreeResProof F.toCNF, w ≤ treeResWidth t.tree := by
    intro t
    obtain ⟨π, _, hweq⟩ := treeRes_embeds_in_dagRes t
    rw [← hweq]
    exact hw_dag π
  refine ⟨fun π => ⟨hw_dag π, ?_⟩, fun t => ⟨hw_tree t, ?_⟩⟩
  · have hsz := bsw_dag_width_to_size hw_dag π
    have hcw : cnfWidth F.toCNF ≤ k := cnfWidth_kcnf_le F
    have hsub : w - k ≤ w - cnfWidth F.toCNF := Nat.sub_le_sub_left hcw w
    have hsq : (w - k) ^ 2 / (8 * n) ≤ (w - cnfWidth F.toCNF) ^ 2 / (8 * n) :=
      Nat.div_le_div_right (Nat.pow_le_pow_left hsub 2)
    exact le_trans (Nat.pow_le_pow_right (by omega) hsq) hsz
  · have hts := bsw_tree_width_to_size hw_tree t
    have hcw : cnfWidth F.toCNF ≤ k := cnfWidth_kcnf_le F
    have hsub : w - k ≤ w - cnfWidth F.toCNF := Nat.sub_le_sub_left hcw w
    have hpow : 2 ^ (w - k) ≤ 2 ^ (w - cnfWidth F.toCNF) := Nat.pow_le_pow_right (by omega) hsub
    exact ⟨le_trans hpow hts.1, le_trans hpow hts.2.1⟩

/-! ## Section 2: Chvátal–Szemerédi (1988) & BSW (2001) Linear-Density Random `k`-CNF Lower Bounds -/

/-- Explicit linear width constant `16 * expM0 k Δ`: good `m = Δ * n` random `k`-CNFs require
Resolution width at least `n / randomKCNFWidthConst k Δ`. -/
def randomKCNFWidthConst (k Δ : Nat) : Nat :=
  16 * expM0 k Δ

/-- Explicit linear DAG-size exponent constant `2048 * (expM0 k Δ) ^ 2`: good `m = Δ * n` random
`k`-CNFs require `DAGRes` size at least `2 ^ (n / randomKCNFDAGSizeConst k Δ)`. -/
def randomKCNFDAGSizeConst (k Δ : Nat) : Nat :=
  2048 * (expM0 k Δ) ^ 2

/-- Minimum variable threshold `n₀(k, Δ) := 16 * expM0 k Δ * (k + 1)` above which the linear
boundary-expansion radius `expLinRadius k Δ n` guarantees positive linear width `≥ n / C_w`
and exponential `DAGRes` size `≥ 2 ^ (n / C_sz)`. -/
def randomKCNFDAGThreshold (k Δ : Nat) : Nat :=
  16 * expM0 k Δ * (k + 1)

/-- **Chvátal–Szemerédi (1988) & Ben-Sasson–Wigderson (2001) High-Probability `2^{Ω(n)}`
`DAGRes` & `TreeRes` Lower Bound (`chvatal_szemeredi_random_kcnf_dagRes_exp_lb`):**
for every constant `k ≥ 3` and every clause density `Δ` above the unsatisfiability threshold
`(2 : ℝ) ^ k * Real.log 2 ≤ (Δ : ℝ)` (covering `Δ ≥ 2 ^ k · ln 2 + 1`), for EVERY
`n ≥ randomKCNFDAGThreshold k Δ`:
1. Every `F ∈ goodRandomKCNFs n k Δ` is **unsatisfiable**, requires **`DAGRes` width `≥ n / C_w`**,
   requires **`DAGRes` size `≥ 2 ^ (n / C_sz)`**, and requires **`TreeRes` size `≥ 2 ^ (n / C_w)`**;
2. The fraction of `KCNF n k (Δ * n)` failing `goodRandomKCNFs n k Δ` is at most
   `goodRandomKCNFBadConst k Δ / n` (`O(1 / n)`), while the satisfiable fraction is at most
   `2 ^ (- (n / unsatDecayBase k Δ))`. -/
theorem chvatal_szemeredi_random_kcnf_dagRes_exp_lb {n k Δ : Nat}
    (hk : 3 ≤ k) (hΔ_thresh : (2 : ℝ) ^ k * Real.log 2 ≤ (Δ : ℝ))
    (hn : randomKCNFDAGThreshold k Δ ≤ n) :
    (∀ F ∈ goodRandomKCNFs n k Δ,
      F.toCNF.Unsatisfiable ∧
      (∀ π : DAGResProof F.toCNF,
        n / randomKCNFWidthConst k Δ ≤ π.width ∧
        2 ^ (n / randomKCNFDAGSizeConst k Δ) ≤ π.size) ∧
      (∀ t : TreeResProof F.toCNF,
        n / randomKCNFWidthConst k Δ ≤ treeResWidth t.tree ∧
        2 ^ (n / randomKCNFWidthConst k Δ) ≤ t.tree.size)) ∧
    (satKCNFs n k (Δ * n)).card * 2 ^ (n / unsatDecayBase k Δ) ≤ Fintype.card (KCNF n k (Δ * n)) ∧
    (Finset.univ \ goodRandomKCNFs n k Δ).card * n ≤
      goodRandomKCNFBadConst k Δ * Fintype.card (KCNF n k (Δ * n)) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hΔ_pos_R : (0 : ℝ) < (Δ : ℝ) := lt_of_lt_of_le (mul_pos (by positivity) hlog2_pos) hΔ_thresh
  have hΔ1 : 1 ≤ Δ := by
    by_contra h0
    have : Δ = 0 := by omega
    subst this
    norm_num at hΔ_pos_R
  have hM0_pos : 1 ≤ expM0 k Δ := by
    have h1 : 1 ≤ (k - 1) ^ k := Nat.one_le_pow k (k - 1) (by omega)
    have h3 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
    have hb : 1 ≤ expConcBase k * Δ := by
      dsimp only [expConcBase]
      exact Nat.mul_pos (Nat.mul_pos (by omega) h1) hΔ1
    exact Nat.one_le_pow 8 _ hb
  have hn1 : 1 ≤ n := by
    have : 1 ≤ randomKCNFDAGThreshold k Δ := by
      dsimp only [randomKCNFDAGThreshold]
      exact Nat.mul_pos (Nat.mul_pos (by omega) hM0_pos) (by omega)
    omega
  obtain ⟨hmem, hsat, hbad⟩ := goodRandomKCNF_simultaneous_whp hn1 hk hΔ_thresh
  refine ⟨fun F hF => ?_, hsat, hbad⟩
  obtain ⟨hunsat, hexp⟩ := hmem F hF
  let M0 : Nat := expM0 k Δ
  let r : Nat := expLinRadius k Δ n
  let q : Nat := n / (16 * M0)
  have hq_ge : k + 1 ≤ q := by
    dsimp only [q, M0]
    rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
    exact hn
  have h16Mq : 16 * M0 * q ≤ n := Nat.mul_div_le n (16 * M0)
  have hn_lt_32Mq : n ≤ 32 * M0 * q := by
    have hrem : n % (16 * M0) < 16 * M0 := Nat.mod_lt n (by omega)
    have hdiv : 16 * M0 * q + n % (16 * M0) = n := Nat.div_add_mod n (16 * M0)
    have hq1 : 1 ≤ q := by omega
    exact Nat.le_of_lt (calc n < 16 * M0 * q + 16 * M0 := by omega
      _ ≤ 16 * M0 * q + 16 * M0 * q := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hq1) _
      _ = 32 * M0 * q := by ring)
  have hr_ge : 8 * q ≤ r := by
    dsimp only [r, expLinRadius, M0]
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc (8 * q) * (2 * expM0 k Δ) = 16 * M0 * q := by dsimp only [M0]; ring
      _ ≤ n := h16Mq
  have hr2 : 2 ≤ r := by omega
  let w : Nat := ((8 * k - 18) * (r / 2 + 1)) / 8
  have hcNum6 : 6 ≤ 8 * k - 18 := by omega
  have hw_ge_3q : 3 * q ≤ w := by
    dsimp only [w]
    rw [Nat.le_div_iff_mul_le (by omega)]
    have hr21 : 4 * q + 1 ≤ r / 2 + 1 := by omega
    calc (3 * q) * 8 = 6 * (4 * q) := by ring
      _ ≤ 6 * (r / 2 + 1) := Nat.mul_le_mul_left 6 (by omega)
      _ ≤ (8 * k - 18) * (r / 2 + 1) := Nat.mul_le_mul_right _ hcNum6
  have hw_sub_ge : 2 * q ≤ w - k := by omega
  have hq_ge_sub : q ≤ w - k := by omega
  have ht_le_sz : n / randomKCNFDAGSizeConst k Δ ≤ (w - k) ^ 2 / (8 * n) := by
    let t : Nat := n / randomKCNFDAGSizeConst k Δ
    rw [Nat.le_div_iff_mul_le (by omega)]
    have ht_mul : 2048 * M0 ^ 2 * t ≤ n := Nat.mul_div_le n (randomKCNFDAGSizeConst k Δ)
    have h64Mt : 64 * M0 * t ≤ q := by
      have hmul : (32 * M0) * (64 * M0 * t) ≤ (32 * M0) * q := by
        calc (32 * M0) * (64 * M0 * t) = 2048 * M0 ^ 2 * t := by ring
          _ ≤ n := ht_mul
          _ ≤ 32 * M0 * q := hn_lt_32Mq
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    calc t * (8 * n) ≤ t * (8 * (32 * M0 * q)) :=
          Nat.mul_le_mul_left t (Nat.mul_le_mul_left 8 hn_lt_32Mq)
      _ = 4 * (64 * M0 * t) * q := by ring
      _ ≤ 4 * q * q := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 4 h64Mt)
      _ = (2 * q) ^ 2 := by ring
      _ ≤ (w - k) ^ 2 := Nat.pow_le_pow_left hw_sub_ge 2
  obtain ⟨hdag_all, htree_all⟩ := kcnf_fracBoundaryExpander_width_and_size_lb F
    (by omega) (by omega) hr2 hexp
  have hq_eq : q = n / randomKCNFWidthConst k Δ := rfl
  refine ⟨hunsat, fun π => ?_, fun t => ?_⟩
  · obtain ⟨hw_p, hsz_p⟩ := hdag_all π
    refine ⟨le_trans (by omega) hw_p, le_trans (Nat.pow_le_pow_right (by omega) ht_le_sz) hsz_p⟩
  · obtain ⟨hw_t, _, hsz_t⟩ := htree_all t
    exact ⟨le_trans (by omega) hw_t, le_trans (Nat.pow_le_pow_right (by omega) hq_ge_sub) hsz_t⟩

/-- **Explicit Random `3`-CNF High-Probability `2^{Ω(n)}` `DAGRes` & `TreeRes` Lower Bound
(`random_3cnf_dagRes_exp_lb`):** specialized directly to width `k = 3` and every integer density
`Δ ≥ 6` (since `8 * Real.log 2 < 6`). -/
theorem random_3cnf_dagRes_exp_lb {n Δ : Nat} (hΔ : 6 ≤ Δ)
    (hn : randomKCNFDAGThreshold 3 Δ ≤ n) :
    (∀ F ∈ goodRandomKCNFs n 3 Δ,
      F.toCNF.Unsatisfiable ∧
      (∀ π : DAGResProof F.toCNF,
        n / randomKCNFWidthConst 3 Δ ≤ π.width ∧
        2 ^ (n / randomKCNFDAGSizeConst 3 Δ) ≤ π.size) ∧
      (∀ t : TreeResProof F.toCNF,
        n / randomKCNFWidthConst 3 Δ ≤ treeResWidth t.tree ∧
        2 ^ (n / randomKCNFWidthConst 3 Δ) ≤ t.tree.size)) ∧
    (satKCNFs n 3 (Δ * n)).card * 2 ^ (n / (2 * 7 ^ Δ)) ≤ Fintype.card (KCNF n 3 (Δ * n)) ∧
    (Finset.univ \ goodRandomKCNFs n 3 Δ).card * n ≤
      goodRandomKCNFBadConst 3 Δ * Fintype.card (KCNF n 3 (Δ * n)) := by
  have hlog2_lt : Real.log 2 < 3 / 4 := by
    have hsum_gt : (2 : ℝ) < ∑ i ∈ Finset.range 4, (3 / 4 : ℝ) ^ i / i.factorial := by
      simp [Finset.sum_range_succ]
      norm_num
    have hexp_gt : (2 : ℝ) < Real.exp (3 / 4 : ℝ) :=
      lt_of_lt_of_le hsum_gt (Real.sum_le_exp_of_nonneg (by norm_num) 4)
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp_gt
  have hthresh : (2 : ℝ) ^ 3 * Real.log 2 ≤ (Δ : ℝ) := by
    have hΔR : (6 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    linarith
  simpa [unsatDecayBase] using chvatal_szemeredi_random_kcnf_dagRes_exp_lb (n := n) (k := 3)
    (Δ := Δ) (by omega) hthresh hn

/-! ## Section 3: Superlinear Density–Width & Size–Width Trade-Off Regime -/

/-- **BSW Superlinear Density–Width & Size–Width Trade-Off (`bsw_superlinear_density_width_and_size_tradeoff`):**
for any `k ≥ 3`, rational slack `2 * b < d * (k - 2)` (`d / b = 2 / (k - 2) + δ`), failure control
denominator `2 ≤ T`, and growing density `m ≤ Δ * n` with expansion scale `r ≥ 2` satisfying
`T ^ b * (expConcBase k * Δ) ^ d * r ^ b ≤ n ^ b` and `k * r ≤ n`:
1. The fraction of `KCNF n k m` failing `(r, kcnfThreshold b d k)`-vertex expansion is at most
   `(3 * d) / T`;
2. Every `F ∉ badVertexExpKCNFs n k m r b d` is an `(r, d * (k - 2) - 2 * b, d)`-fractional
   boundary expander, forcing `DAGRes` width `≥ w := ((d * (k - 2) - 2 * b) * (r / 2 + 1)) / d`,
   `DAGRes` size `≥ 2 ^ ((w - k) ^ 2 / (8 * n))` (non-trivial up to `m = n ^ ((k + 2) / 4 - ε)`),
   and `TreeRes` size `≥ 2 ^ (w - k)` (non-trivial up to `m = n ^ (k / 2 - ε)`). -/
theorem bsw_superlinear_density_width_and_size_tradeoff {n k m r b d T Δ : Nat}
    (hk : 3 ≤ k) (hn : 1 ≤ n) (hΔ : 1 ≤ Δ) (hm : m ≤ Δ * n)
    (hb1 : 1 ≤ b) (hd1 : 1 ≤ d) (hb : 2 * b < d * (k - 2))
    (hT : 2 ≤ T) (hkr : k * r ≤ n) (hr2 : 2 ≤ r)
    (hr_cond : T ^ b * (expConcBase k * Δ) ^ d * r ^ b ≤ n ^ b) :
    (badVertexExpKCNFs n k m r b d).card * T ≤ 3 * d * Fintype.card (KCNF n k m) ∧
    ∀ F : KCNF n k m, F ∉ badVertexExpKCNFs n k m r b d →
      let w := ((d * (k - 2) - 2 * b) * (r / 2 + 1)) / d
      (∀ π : DAGResProof F.toCNF, w ≤ π.width ∧ 2 ^ ((w - k) ^ 2 / (8 * n)) ≤ π.size) ∧
      (∀ t : TreeResProof F.toCNF, w ≤ treeResWidth t.tree ∧ 2 ^ (w - k) ≤ t.tree.size) := by
  refine ⟨badVertexExpKCNFs_card_parametric hk hn hΔ hm hb1 hd1 hb hT hkr hr_cond, ?_⟩
  intro F hgood w
  have hexp := badVertexExpKCNFs_complement_fracBoundaryExpander hk hd1 hb hgood
  have hcNum : 1 ≤ d * (k - 2) - 2 * b := by omega
  obtain ⟨hdag, htree⟩ := kcnf_fracBoundaryExpander_width_and_size_lb F hcNum hd1 hr2 hexp
  exact ⟨hdag, fun t => ⟨(htree t).1, (htree t).2.2⟩⟩

/-- **Maximal BSW Radius Witness (`bsw_max_radius_witness`):** for any `(n, k, Δ, b, d, T)` with
`1 ≤ n`, `1 ≤ k`, `1 ≤ b`, `1 ≤ d`, `1 ≤ Δ`, `2 ≤ T`, there exists a maximal `r ≤ n / k` satisfying
`T ^ b * (expConcBase k * Δ) ^ d * r ^ b ≤ n ^ b` and `k * r ≤ n`, and unless `r = n / k`, its
successor satisfies `n ^ b < T ^ b * (expConcBase k * Δ) ^ d * (r + 1) ^ b`, proving
`r + 1 = Ω(n / (T * Δ ^ (d / b)))` without fractional-power rounding loss. -/
theorem bsw_max_radius_witness {n k Δ b d T : Nat}
    (_hn : 1 ≤ n) (_hk : 1 ≤ k) (hb1 : 1 ≤ b) :
    ∃ r : Nat, r ≤ n / k ∧ k * r ≤ n ∧
      T ^ b * (expConcBase k * Δ) ^ d * r ^ b ≤ n ^ b ∧
      (r = n / k ∨ n ^ b < T ^ b * (expConcBase k * Δ) ^ d * (r + 1) ^ b) := by
  classical
  let A : Nat := T ^ b * (expConcBase k * Δ) ^ d
  let S : Finset Nat := (Finset.range (n / k + 1)).filter (fun r => A * r ^ b ≤ n ^ b)
  have h0S : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.succ_pos _, ?_⟩
    rw [Nat.zero_pow hb1, Nat.mul_zero]
    exact Nat.zero_le _
  let r : Nat := S.max' ⟨0, h0S⟩
  have hrS : r ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  have hr_mem := Finset.mem_filter.mp hrS
  have hr_nk : r ≤ n / k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_mem.1)
  have hkr : k * r ≤ n := by
    calc k * r ≤ k * (n / k) := Nat.mul_le_mul_left k hr_nk
      _ ≤ n := Nat.mul_div_le n k
  refine ⟨r, hr_nk, hkr, hr_mem.2, ?_⟩
  by_cases htop : r = n / k
  · exact Or.inl htop
  · right
    by_contra hle
    have hle' : A * (r + 1) ^ b ≤ n ^ b := Nat.le_of_not_lt hle
    have hr1S : r + 1 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hle'⟩
    have hlt := Finset.le_max' S (r + 1) hr1S
    change r + 1 ≤ r at hlt
    omega

/-- **Exact BSW Superlinear Density Exponent Boundaries (`bsw_density_exponent_thresholds`):**
documents why the BSW width lower bound `w = Θ(n / Δ ^ (2 / (k - 2)))` becomes `O(1)` at
`Δ = Θ(n ^ ((k - 2) / 2))` (`m = Δ * n = Θ(n ^ (k / 2))`, strictly below `n ^ ((k + 1) / 2 - ε)`),
and why BSW's `w ^ 2 / n` `DAGRes` size exponent becomes `O(1)` at `Δ = Θ(n ^ ((k - 2) / 4))`
(`m = Θ(n ^ ((k + 2) / 4))`):
1. If `n ^ (k - 2) ≤ Δ ^ 2`, then `Δ ≥ n ^ ((k - 2) / 2)` (`m ≥ n ^ (k / 2)`), so `(n / Δ ^ (2 / (k - 2)))`
   is at most `1`;
2. If `n ^ (k - 2) ≤ Δ ^ 4`, then `Δ ≥ n ^ ((k - 2) / 4)` (`m ≥ n ^ ((k + 2) / 4)`), so
   `r ^ 2 ≤ n` for any `r` satisfying `Δ ^ 2 * r ^ (k - 2) ≤ n ^ (k - 2)`. -/
theorem bsw_density_exponent_thresholds {n k Δ r : Nat} (hk : 3 ≤ k) (hΔ : 1 ≤ Δ) (hr : 1 ≤ r) :
    (Δ ^ 2 * r ^ (k - 2) ≤ n ^ (k - 2) → n ^ (k - 2) ≤ Δ ^ 2 → r ≤ 1) ∧
    (Δ ^ 2 * r ^ (k - 2) ≤ n ^ (k - 2) → n ^ (k - 2) ≤ Δ ^ 4 → r ^ 2 ≤ n) := by
  have hk2_pos : 0 < k - 2 := by omega
  have hΔ_pos : 0 < Δ := by omega
  constructor
  · intro h1 h2
    have hr_pow : r ^ (k - 2) ≤ 1 := by
      by_contra hgt
      have hgt1 : 1 < r ^ (k - 2) := Nat.lt_of_not_ge hgt
      have hΔ2_pos : 0 < Δ ^ 2 := Nat.pow_pos hΔ_pos
      have hn_pos : 0 < n ^ (k - 2) :=
        Nat.lt_of_lt_of_le (Nat.mul_pos hΔ2_pos (Nat.pow_pos hr)) h1
      have hprod : n ^ (k - 2) < Δ ^ 2 * r ^ (k - 2) := by
        calc n ^ (k - 2) ≤ Δ ^ 2 := h2
          _ = Δ ^ 2 * 1 := by ring
          _ < Δ ^ 2 * r ^ (k - 2) := Nat.mul_lt_mul_of_pos_left hgt1 hΔ2_pos
      omega
    by_contra h2r
    have hr2 : 2 ≤ r := by omega
    have hgt1 : 1 < r ^ (k - 2) := by
      calc 1 < 2 ^ 1 := by decide
        _ ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by omega) hk2_pos
        _ ≤ r ^ (k - 2) := Nat.pow_le_pow_left hr2 (k - 2)
    omega
  · intro h1 h2
    have hΔ4_pos : 0 < Δ ^ 4 := Nat.pow_pos hΔ_pos
    have hmul : (r ^ 2) ^ (k - 2) * Δ ^ 4 ≤ n ^ (k - 2) * Δ ^ 4 := by
      calc (r ^ 2) ^ (k - 2) * Δ ^ 4
          = (Δ ^ 2 * r ^ (k - 2)) ^ 2 := by
              rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
              ring
        _ ≤ (n ^ (k - 2)) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = n ^ (k - 2) * n ^ (k - 2) := by ring
        _ ≤ n ^ (k - 2) * Δ ^ 4 := Nat.mul_le_mul_left _ h2
    have hr2_pow : (r ^ 2) ^ (k - 2) ≤ n ^ (k - 2) := Nat.le_of_mul_le_mul_right hmul hΔ4_pos
    by_contra hlt
    have hgt : n < r ^ 2 := Nat.lt_of_not_ge hlt
    exact absurd (Nat.pow_lt_pow_left hgt hk2_pos.ne') (Nat.not_lt_of_ge hr2_pow)

end PNP.ChvatalSzemerediRandomResLB

