/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RandomResolutionCore
import PNP.WeakPigeonholeResArbitraryMCore
import PNP.RazRazborovWPHPDAGResLB

/-!
# Pudlák–Thapen Random Resolution Upper Bounds & `DAGRes ⊊_p RandRes`

This module constructs explicit polynomial-size Random Resolution (`RandResProof`) refutations of
the Weak Pigeonhole Principle `wphpCNF m n` (and functional `fwphpCNF m n`) for every surplus
ratio `m > n`, and deduces an unconditional exponential separation between general deterministic
DAG Resolution (`DAGRes`) and Random Resolution (`RandRes`) on `wphpCNF (2 * n) n`.

## Construction & Main Results

1. **Unique-Occupancy Exclusion Clauses (`wphpUniqueExclClause`, `wphpRandAux`):**
   Sampling a uniformly random pigeon `i* ∈ Fin m`, we add for each hole `j ∈ Fin n` the clause
   `D(i*, j) := ¬x_{i*, j} ∨ ⋁_{i ≠ i*} x_{i, j}`. An arbitrary truth assignment `a` falsifies
   `D(i*, j)` if and only if `i*` is the **unique** pigeon mapped to hole `j` under `a`. Because
   each hole has at most one unique occupant, at most `n` choices of `i* ∈ Fin m` can falsify
   `wphpRandAux m n i*` under **every** truth assignment `a` (`wphpRandAux_falsify_count_le`),
   giving exact soundness error `n / m` (`≤ 1 / 2` whenever `2 * n ≤ m`).
2. **Explicit `O(m * n)` Refutations (`wphpRandProof_of_pigeon`, `randRes_wphp_arbitrary_m_ub`):**
   Resolving `D(i*, j)` against the `m - 1` injectivity clauses `¬x_{i, j} ∨ ¬x_{i*, j}` derives
   each unit clause `[¬x_{i*, j}]` in `2 * m - 1` steps; resolving all `n` unit clauses against
   the totality clause `wphpTotalityClause m n i*` derives `[]` in total size `≤ 2 * m * n + n + 2`
   and width `≤ max m (max n 2)`.
3. **Structured Regimes (`randRes_wphp_poly_ub`, `randRes_wphp_kn_ub`, `randRes_wphp_nSq_ub`,
   `randRes_wphp2n_amplified`):**
   - `wphpCNF (2 * n) n` (`1 ≤ n`): size `≤ 4 * n ^ 2 + n + 2`, width `≤ 2 * n`, error `≤ 1 / 2`.
   - `wphpCNF m n` (`k * n ≤ m`): error `≤ 1 / k`.
   - `wphpCNF (n * n) n` (`2 ≤ n`): size `≤ 2 * n ^ 3 + n + 2`, error `≤ 1 / n`.
   - `t`-fold amplified `wphpCNF (2 * n) n`: error `≤ 1 / 2 ^ t`.
4. **Tight Width Floor on Verbatim `wphpCNF` (`randRes_wphp_width_floor`):**
   Because the all-false assignment satisfies all injectivity clauses and falsifies every totality
   clause (which has `n` distinct literals), every error-`< 1` `RandResProof` of verbatim
   `wphpCNF m n` must have width `≥ n`; hence our `2 * n` width bound on `wphpCNF (2 * n) n` is
   tight up to a factor of `2`.
5. **Unconditional Exponential Separation `DAGRes ⊊_p RandRes`
   (`dagRes_strictly_below_randRes_via_wphp`):**
   Combining `dagRes_le_randRes` (`DAGRes ≤_p RandRes`) and `randRes_wphp_poly_ub` (`O(n²)`,
   error `1 / 2`) with `RazRazborovWPHPDAGResLB.{wphp_dagRes_subexp_lb_le2n,
   wphp_dagRes_super_quasipoly_le2n}` (`2 ^ ⌊√n⌋ / (55 * (n + 1) ^ 4)` and super-quasi-polynomial)
   separates `DAGRes` strictly below `RandRes` on `wphpCNF (2 * n) n`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PudlakThapenRandResUpperBounds

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.ParallelKtAndWeakProofBarrier
open PNP.WeakPigeonholeComposition
open PNP.WeakPigeonholeResArbitraryM
open PNP.RazRazborovWPHPDAGResLB
open PNP.AC0FregePHPLowerBound (natRoot)
open PNP.BussPudlakLiarGame (ceilLog2 le_two_pow_ceilLog2)
open PNP.RandomResolutionCore

/-! ## Section 1: Unique-Occupancy Exclusion Clauses & Exact Counting -/

/-- The unique-occupancy exclusion clause `¬x_{i*, j} ∨ ⋁_{i ≠ i*} x_{i, j}` asserting that
pigeon `i*` is not the sole pigeon placed in hole `j`. -/
def wphpUniqueExclClause (m n : Nat) (iStar : Fin m) (j : Fin n) : Clause (m * n) :=
  ⟨wphpVar m n iStar j, false⟩ ::
    ((List.finRange m).filter fun i => decide (i ≠ iStar)).map
      fun i => ⟨wphpVar m n i j, true⟩

/-- The auxiliary CNF for outcome `i* : Fin m`, collecting `wphpUniqueExclClause m n i* j` over
all `n` holes `j : Fin n`. -/
def wphpRandAux (m n : Nat) (iStar : Fin m) : CNF (m * n) :=
  (List.finRange n).map (wphpUniqueExclClause m n iStar)

/-- Exact length bound on `wphpUniqueExclClause`: at most `m` literals. -/
theorem wphpUniqueExclClause_length_le (m n : Nat) (iStar : Fin m) (j : Fin n) :
    (wphpUniqueExclClause m n iStar j).length ≤ m := by
  dsimp only [wphpUniqueExclClause]
  rw [List.length_cons, List.length_map]
  have hlt : ((List.finRange m).filter fun i => decide (i ≠ iStar)).length < m := by
    have hnd : (List.finRange m).Nodup := List.nodup_finRange m
    have hmem : iStar ∈ List.finRange m := List.mem_finRange iStar
    have hne : decide (iStar ≠ iStar) = false := decide_eq_false (fun h => h rfl)
    have hsub : ((List.finRange m).filter fun i => decide (i ≠ iStar)) ⊆
        removeFirst iStar (List.finRange m) := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
      exact (List.mem_filter.mp hx |> fun _ => by
        have hxne : x ≠ iStar := of_decide_eq_true hx2
        have hrm : ∀ (l : List (Fin m)), x ∈ l → x ∈ removeFirst iStar l := by
          intro l hl
          induction l with
          | nil => cases hl
          | cons y ys ih =>
              dsimp only [removeFirst]
              split_ifs with hy
              · subst hy
                rcases List.mem_cons.mp hl with rfl | hys
                · exact False.elim (hxne rfl)
                · exact hys
              · rcases List.mem_cons.mp hl with rfl | hys
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (ih hys)
        exact hrm (List.finRange m) hx1)
    have hlen_rm : (removeFirst iStar (List.finRange m)).length = m - 1 := by
      have hgen : ∀ (l : List (Fin m)), iStar ∈ l → (removeFirst iStar l).length = l.length - 1 := by
        intro l hl
        induction l with
        | nil => cases hl
        | cons y ys ih =>
            dsimp only [removeFirst]
            split_ifs with hy
            · simp
            · rcases List.mem_cons.mp hl with rfl | hys
              · exact False.elim (hy rfl)
              · have hpos : 0 < ys.length := List.length_pos_of_mem hys
                rw [List.length_cons, List.length_cons, ih hys]
                omega
      rw [hgen (List.finRange m) hmem, List.length_finRange]
    have hle := nodup_length_le_of_subset _ _ (List.Nodup.filter _ hnd) hsub
    have hmpos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) iStar.isLt
    omega
  omega

/-- Every clause of `wphpRandAux m n iStar` has `clauseWidth ≤ m`. -/
theorem cnfWidth_wphpRandAux_le (m n : Nat) (iStar : Fin m) :
    cnfWidth (wphpRandAux m n iStar) ≤ m := by
  apply cnfWidth_le_of_all
  intro c hc
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
  exact Nat.le_trans (length_dedupLits_le _) (wphpUniqueExclClause_length_le m n iStar j)

/-- Exact clause count of `wphpRandAux m n iStar` is `n`. -/
theorem wphpRandAux_length (m n : Nat) (iStar : Fin m) :
    (wphpRandAux m n iStar).length = n := by
  simp [wphpRandAux]

/-- Exact falsification characterization: `a` falsifies `wphpUniqueExclClause m n iStar j` iff
`iStar` is the unique pigeon mapped to hole `j` by `a`. -/
theorem wphpUniqueExclClause_eval_false_iff {m n : Nat} (iStar : Fin m) (j : Fin n)
    (a : Assignment (m * n)) :
    Clause.eval (wphpUniqueExclClause m n iStar j) a = false ↔
      a (wphpVar m n iStar j) = true ∧ ∀ i : Fin m, i ≠ iStar → a (wphpVar m n i j) = false := by
  constructor
  · intro hf
    dsimp only [wphpUniqueExclClause] at hf
    rw [Clause.eval_cons, Bool.or_eq_false_iff] at hf
    refine ⟨?_, fun i hne => ?_⟩
    · have h1 := hf.1
      dsimp only [Lit.eval] at h1
      cases hv : a (wphpVar m n iStar j) with
      | true => rfl
      | false => rw [hv] at h1; cases h1
    · have hmem : (⟨wphpVar m n i j, true⟩ : Lit (m * n)) ∈
          ((List.finRange m).filter fun k => decide (k ≠ iStar)).map
            fun k => (⟨wphpVar m n k j, true⟩ : Lit (m * n)) :=
        List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hne⟩, rfl⟩
      cases hv : a (wphpVar m n i j) with
      | false => rfl
      | true =>
          exfalso
          have htrue : Clause.eval (((List.finRange m).filter fun k => decide (k ≠ iStar)).map
              fun k => ⟨wphpVar m n k j, true⟩) a = true :=
            (Clause.eval_eq_true_iff _ a).mpr ⟨⟨wphpVar m n i j, true⟩, hmem, by
              dsimp only [Lit.eval]; rw [hv]; rfl⟩
          rw [htrue] at hf; cases hf.2
  · rintro ⟨h1, hall⟩
    dsimp only [wphpUniqueExclClause]
    rw [Clause.eval_cons, Bool.or_eq_false_iff]
    refine ⟨by dsimp only [Lit.eval]; rw [h1]; rfl, ?_⟩
    cases htail : Clause.eval (((List.finRange m).filter fun k => decide (k ≠ iStar)).map
        fun k => ⟨wphpVar m n k j, true⟩) a with
    | false => rfl
    | true =>
        exfalso
        obtain ⟨l, hl, hlev⟩ := (Clause.eval_eq_true_iff _ a).mp htail
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
        have hne : i ≠ iStar := of_decide_eq_true (List.mem_filter.mp hi).2
        have hfa := hall i hne
        dsimp only [Lit.eval] at hlev
        rw [hfa] at hlev; cases hlev

private theorem find?_eq_some_of_unique {α : Type} {xs : List α} {p : α → Bool} {x : α}
    (hx : x ∈ xs) (hpx : p x = true) (huniq : ∀ y ∈ xs, y ≠ x → p y = false) :
    xs.find? p = some x := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
      rcases List.mem_cons.mp hx with rfl | hys
      · simp [List.find?, hpx]
      · by_cases hyx : y = x
        · subst hyx; simp [List.find?, hpx]
        · have hpy : p y = false := huniq y List.mem_cons_self hyx
          simp only [List.find?, hpy]
          exact ih hys fun z hz hzx => huniq z (List.mem_cons_of_mem _ hz) hzx

/-- **Universal Counting Bound (`wphpRandAux_falsify_count_le`):**
For **every** truth assignment `a : Assignment (m * n)`, at most `n` pigeons `i* ∈ Fin m`
falsify `wphpRandAux m n i*` under `a`. -/
theorem wphpRandAux_falsify_count_le (m n : Nat) (a : Assignment (m * n)) :
    ((List.finRange m).filter fun iStar => !CNF.eval (wphpRandAux m n iStar) a).length ≤ n := by
  let bad := (List.finRange m).filter fun iStar => !CNF.eval (wphpRandAux m n iStar) a
  let holeWitness : List (Option (Fin m)) :=
    (List.finRange n).map fun j => (List.finRange m).find? fun i => a (wphpVar m n i j)
  have hnd : (bad.map some).Nodup :=
    List.Nodup.map (fun _ _ h => Option.some.inj h) (List.Nodup.filter _ (List.nodup_finRange m))
  have hsub : ∀ x ∈ bad.map some, x ∈ holeWitness := by
    intro x hx
    obtain ⟨iStar, hiStar, rfl⟩ := List.mem_map.mp hx
    have hnot : CNF.eval (wphpRandAux m n iStar) a = false := by
      have hf := (List.mem_filter.mp hiStar).2
      cases hev : CNF.eval (wphpRandAux m n iStar) a with
      | false => rfl
      | true => rw [hev] at hf; cases hf
    have hex_j : ∃ j : Fin n, Clause.eval (wphpUniqueExclClause m n iStar j) a = false := by
      by_contra hno
      have hall : ∀ c ∈ wphpRandAux m n iStar, Clause.eval c a = true := by
        intro c hc
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
        cases hcj : Clause.eval (wphpUniqueExclClause m n iStar j) a with
        | true => rfl
        | false => exact False.elim (hno ⟨j, hcj⟩)
      have ht := (CNF.eval_eq_true_iff _ a).mpr hall
      rw [ht] at hnot; cases hnot
    obtain ⟨j, hcj⟩ := hex_j
    obtain ⟨htrue, huniq⟩ := (wphpUniqueExclClause_eval_false_iff iStar j a).mp hcj
    have hfind : (List.finRange m).find? (fun i => a (wphpVar m n i j)) = some iStar :=
      find?_eq_some_of_unique (List.mem_finRange iStar) htrue (fun y _ hne => huniq y hne)
    exact List.mem_map.mpr ⟨j, List.mem_finRange j, hfind⟩
  have hle := nodup_length_le_of_subset _ _ hnd hsub
  simp only [List.length_map, holeWitness, List.length_finRange] at hle
  exact hle

/-! ## Section 2: Explicit `O(m * n)`-Size `DAGRes` Refutations for Fixed Pigeon `i*` -/

private theorem dagStepsValid_append_of {N : Nat} {G : CNF N} {prev : List (Clause N)}
    {s₁ s₂ : List (DAGResStep N)}
    (h1 : dagStepsValid G prev s₁ = true)
    (h2 : dagStepsValid G (prev ++ s₁.map DAGResStep.clause) s₂ = true) :
    dagStepsValid G prev (s₁ ++ s₂) = true := by
  induction s₁ generalizing prev with
  | nil => simpa [dagStepsValid] using h2
  | cons s ss ih =>
      simp only [List.cons_append, dagStepsValid, Bool.and_eq_true] at h1 ⊢
      refine ⟨h1.1, ih h1.2 ?_⟩
      simpa [List.append_assoc] using h2

private theorem wphpInjectivity_for_ne {m n : Nat} {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂) (j : Fin n) :
    ∃ c : Clause (m * n), c ∈ wphpCNF m n ∧
      ⟨wphpVar m n i₁ j, false⟩ ∈ c ∧ ⟨wphpVar m n i₂ j, false⟩ ∈ c ∧
      (∀ lt ∈ c, lt = ⟨wphpVar m n i₁ j, false⟩ ∨ lt = ⟨wphpVar m n i₂ j, false⟩) ∧
      clauseWidth c ≤ 2 := by
  rcases Nat.lt_or_gt_of_ne (fun hval => hne (Fin.ext hval)) with hlt | hgt
  · refine ⟨wphpInjectivityClause m n i₁ i₂ j, wphpInjectivityClause_mem hlt j, ?_, ?_, ?_, ?_⟩
    · simp [wphpInjectivityClause, weakPhpInjectivityClause, wphpVar]
    · simp [wphpInjectivityClause, weakPhpInjectivityClause, wphpVar]
    · intro lt hlt'
      simp only [wphpInjectivityClause, weakPhpInjectivityClause, List.mem_cons,
        List.not_mem_nil, or_false] at hlt'
      exact hlt'
    · exact Nat.le_trans (length_dedupLits_le _) (Nat.le_refl 2)
  · refine ⟨wphpInjectivityClause m n i₂ i₁ j, wphpInjectivityClause_mem hgt j, ?_, ?_, ?_, ?_⟩
    · simp [wphpInjectivityClause, weakPhpInjectivityClause, wphpVar]
    · simp [wphpInjectivityClause, weakPhpInjectivityClause, wphpVar]
    · intro lt hlt'
      simp only [wphpInjectivityClause, weakPhpInjectivityClause, List.mem_cons,
        List.not_mem_nil, or_false] at hlt'
      exact hlt'.symm
    · exact Nat.le_trans (length_dedupLits_le _) (Nat.le_refl 2)

/-- Resolve away every positive literal `x_{i, j}` (`i ∈ ps`) from
`⟨x_{i*, j}, false⟩ :: ps.map (fun i => ⟨x_{i, j}, true⟩)` using injectivity clauses, deriving
the unit clause `[⟨x_{i*, j}, false⟩]` in `2 * ps.length` steps. -/
private theorem strip_other_pigeons {m n : Nat} (iStar : Fin m) (j : Fin n)
    (G : CNF (m * n)) (hW : ∀ c ∈ wphpCNF m n, c ∈ G) :
    ∀ (ps : List (Fin m)) (prev : List (Clause (m * n))) (curIdx : Nat),
      (∀ i ∈ ps, i ≠ iStar) →
      prev[curIdx]? = some (⟨wphpVar m n iStar j, false⟩ :: ps.map fun i => ⟨wphpVar m n i j, true⟩) →
      ∃ (added : List (DAGResStep (m * n))) (outIdx : Nat),
        dagStepsValid G prev added = true ∧
        added.length = 2 * ps.length ∧
        (∀ st ∈ added, clauseWidth st.clause ≤ max (ps.length + 1) 2) ∧
        GetElem?.getElem? (prev ++ added.map DAGResStep.clause) outIdx =
          some [⟨wphpVar m n iStar j, false⟩] := by
  intro ps
  induction ps with
  | nil =>
      intro prev curIdx _ hcur
      refine ⟨[], curIdx, rfl, rfl, (fun _ h => by cases h), ?_⟩
      simpa using hcur
  | cons i ps' ih =>
      intro prev curIdx hne hcur
      have hi_ne : i ≠ iStar := hne i List.mem_cons_self
      obtain ⟨injC, hinj_mem, hinj_i, hinj_star, hinj_all, hinj_w⟩ :=
        wphpInjectivity_for_ne hi_ne j
      let nextClause : Clause (m * n) :=
        ⟨wphpVar m n iStar j, false⟩ :: ps'.map fun k => ⟨wphpVar m n k j, true⟩
      let s1 : DAGResStep (m * n) := .axiomClause injC
      let s2 : DAGResStep (m * n) := .resolve (wphpVar m n i j) curIdx prev.length nextClause
      let prev' := prev ++ [injC, nextClause]
      have hcur_lt : curIdx < prev.length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hcur; cases hcur
      have hval12 : dagStepsValid G prev [s1, s2] = true := by
        simp only [dagStepsValid, Bool.and_eq_true, Bool.and_true, s1, s2, DAGResStep.clause,
          DAGResStep.isValid, decide_eq_true (hW injC hinj_mem), true_and]
        have hgetL : GetElem?.getElem? (prev ++ [injC]) curIdx =
            some (⟨wphpVar m n iStar j, false⟩ ::
              (⟨wphpVar m n i j, true⟩ :: ps'.map fun k => ⟨wphpVar m n k j, true⟩)) := by
          rw [List.getElem?_append_left hcur_lt]; simpa using hcur
        have hgetR : GetElem?.getElem? (prev ++ [injC]) prev.length = some injC := by
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
        rw [hgetL, hgetR]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
        refine ⟨⟨⟨List.mem_cons_of_mem _ List.mem_cons_self, hinj_i⟩, fun lt hlt => ?_⟩,
          fun lt hlt => ?_⟩
        · rcases List.mem_cons.mp hlt with rfl | htail
          · exact Or.inr List.mem_cons_self
          · rcases List.mem_cons.mp htail with rfl | hrest
            · exact Or.inl rfl
            · exact Or.inr (List.mem_cons_of_mem _ hrest)
        · rcases hinj_all lt hlt with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr List.mem_cons_self
      have hnext_get : prev'[prev.length + 1]? = some nextClause := by
        dsimp only [prev']
        rw [List.getElem?_append_right (by omega)]
        have hsub : prev.length + 1 - prev.length = 1 := by omega
        rw [hsub]; rfl
      obtain ⟨rest, outIdx, hrv, hrlen, hrw, hrget⟩ :=
        ih prev' (prev.length + 1) (fun k hk => hne k (List.mem_cons_of_mem _ hk)) hnext_get
      refine ⟨s1 :: s2 :: rest, outIdx, ?_, ?_, ?_, ?_⟩
      · have hsplit : s1 :: s2 :: rest = [s1, s2] ++ rest := rfl
        rw [hsplit]
        exact dagStepsValid_append_of hval12 (by simpa [prev', s1, s2, DAGResStep.clause] using hrv)
      · simp only [List.length_cons, hrlen]; omega
      · intro st hst
        rcases List.mem_cons.mp hst with rfl | hst'
        · exact Nat.le_trans hinj_w (Nat.le_max_right _ _)
        · rcases List.mem_cons.mp hst' with rfl | hst''
          · have hnw : clauseWidth nextClause ≤ ps'.length + 1 := by
              refine Nat.le_trans (length_dedupLits_le _) ?_
              simp [nextClause]
            exact Nat.le_trans hnw (Nat.le_trans (Nat.le_succ _) (Nat.le_max_left _ _))
          · exact Nat.le_trans (hrw st hst'') (Nat.max_le.mpr
              ⟨Nat.le_trans (Nat.succ_le_succ (Nat.le_succ _)) (Nat.le_max_left _ _),
                Nat.le_max_right _ _⟩)
      · have heq : prev ++ (s1 :: s2 :: rest).map DAGResStep.clause =
            prev' ++ rest.map DAGResStep.clause := by
          simp [prev', s1, s2, DAGResStep.clause, List.append_assoc]
        rw [heq]; exact hrget

/-- Derive the unit clause `[⟨wphpVar m n iStar j, false⟩]` for a single hole `j` from
`wphpCNF m n ++ wphpRandAux m n iStar` in at most `2 * m` steps and width `≤ max m 2`. -/
private theorem derive_unit_for_hole {m n : Nat} (iStar : Fin m) (j : Fin n)
    (prev : List (Clause (m * n))) :
    ∃ (added : List (DAGResStep (m * n))) (outIdx : Nat),
      dagStepsValid (wphpCNF m n ++ wphpRandAux m n iStar) prev added = true ∧
      added.length ≤ 2 * m ∧
      (∀ st ∈ added, clauseWidth st.clause ≤ max m 2) ∧
      GetElem?.getElem? (prev ++ added.map DAGResStep.clause) outIdx =
        some [⟨wphpVar m n iStar j, false⟩] := by
  let G := wphpCNF m n ++ wphpRandAux m n iStar
  let ps := (List.finRange m).filter fun i => decide (i ≠ iStar)
  let c0 := wphpUniqueExclClause m n iStar j
  have hc0_mem : c0 ∈ G :=
    List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange j))
  have hs0_val : dagStepsValid G prev [.axiomClause c0] = true := by
    simp [dagStepsValid, DAGResStep.isValid, hc0_mem]
  have hcur : GetElem?.getElem? (prev ++ [c0]) prev.length =
      some (⟨wphpVar m n iStar j, false⟩ :: ps.map fun i => ⟨wphpVar m n i j, true⟩) := by
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  obtain ⟨rest, outIdx, hrv, hrlen, hrw, hrget⟩ :=
    strip_other_pigeons iStar j G (fun c hc => List.mem_append_left _ hc) ps (prev ++ [c0])
      prev.length (fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2) hcur
  have hps_le : ps.length + 1 ≤ m := by
    have hlen := wphpUniqueExclClause_length_le m n iStar j
    dsimp only [wphpUniqueExclClause] at hlen
    rw [List.length_cons, List.length_map] at hlen
    exact hlen
  refine ⟨.axiomClause c0 :: rest, outIdx, ?_, ?_, ?_, ?_⟩
  · have hsplit : DAGResStep.axiomClause c0 :: rest = [.axiomClause c0] ++ rest := rfl
    rw [hsplit]
    exact dagStepsValid_append_of hs0_val (by simpa [DAGResStep.clause] using hrv)
  · rw [List.length_cons, hrlen]; omega
  · intro st hst
    rcases List.mem_cons.mp hst with rfl | hrest
    · exact Nat.le_trans (length_dedupLits_le _)
        (Nat.le_trans (wphpUniqueExclClause_length_le m n iStar j) (Nat.le_max_left _ _))
    · exact Nat.le_trans (hrw st hrest)
        (Nat.max_le.mpr ⟨Nat.le_trans hps_le (Nat.le_max_left _ _), Nat.le_max_right _ _⟩)
  · simpa [DAGResStep.clause, List.append_assoc] using hrget

/-- Collect unit clauses `[⟨wphpVar m n iStar j, false⟩]` for every hole `j ∈ js` in
`≤ 2 * m * js.length` steps. -/
private theorem derive_units_for_holes {m n : Nat} (iStar : Fin m) :
    ∀ (js : List (Fin n)) (prev : List (Clause (m * n))),
      ∃ (added : List (DAGResStep (m * n))),
        dagStepsValid (wphpCNF m n ++ wphpRandAux m n iStar) prev added = true ∧
        added.length ≤ 2 * m * js.length ∧
        (∀ st ∈ added, clauseWidth st.clause ≤ max m 2) ∧
        (∀ j ∈ js, ∃ idx : Nat, GetElem?.getElem? (prev ++ added.map DAGResStep.clause) idx =
          some ([⟨wphpVar m n iStar j, false⟩] : Clause (m * n))) := by
  intro js
  induction js with
  | nil =>
      intro prev
      exact ⟨[], rfl, Nat.zero_le _, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | cons j js' ih =>
      intro prev
      obtain ⟨add1, idx1, hv1, hl1, hw1, hget1⟩ := derive_unit_for_hole iStar j prev
      let prev1 := prev ++ add1.map DAGResStep.clause
      obtain ⟨add2, hv2, hl2, hw2, hall2⟩ := ih prev1
      refine ⟨add1 ++ add2, dagStepsValid_append_of hv1 hv2, ?_, ?_, fun k hk => ?_⟩
      · rw [List.length_append, List.length_cons, Nat.mul_succ, Nat.add_comm _ (2 * m)]
        exact Nat.add_le_add hl1 hl2
      · intro st hst
        rcases List.mem_append.mp hst with h1 | h2
        · exact hw1 st h1
        · exact hw2 st h2
      · rcases List.mem_cons.mp hk with rfl | hk'
        · have hidx_lt : idx1 < prev1.length := by
            by_contra hge
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget1; cases hget1
          refine ⟨idx1, ?_⟩
          have heq : prev ++ (add1 ++ add2).map DAGResStep.clause =
              prev1 ++ add2.map DAGResStep.clause := by
            simp [prev1, List.map_append, List.append_assoc]
          rw [heq, List.getElem?_append_left hidx_lt]; exact hget1
        · obtain ⟨idx2, hget2⟩ := hall2 k hk'
          refine ⟨idx2, ?_⟩
          have heq : prev ++ (add1 ++ add2).map DAGResStep.clause =
              prev1 ++ add2.map DAGResStep.clause := by
            simp [prev1, List.map_append, List.append_assoc]
          rw [heq]; exact hget2

/-- Resolve the totality clause suffix `js.map (fun j => ⟨wphpVar m n iStar j, true⟩)` against
already-derived unit clauses `[⟨wphpVar m n iStar j, false⟩]` down to `[]` in `js.length` steps. -/
private theorem strip_totality_holes {m n : Nat} (iStar : Fin m)
    (G : CNF (m * n)) :
    ∀ (js : List (Fin n)) (prev : List (Clause (m * n))) (curIdx : Nat),
      prev[curIdx]? = some (js.map fun j => ⟨wphpVar m n iStar j, true⟩) →
      (∀ j ∈ js, ∃ uIdx : Nat, prev[uIdx]? = some ([⟨wphpVar m n iStar j, false⟩] : Clause (m * n))) →
      ∃ (added : List (DAGResStep (m * n))),
        dagStepsValid G prev added = true ∧
        added.length = js.length ∧
        (∀ st ∈ added, clauseWidth st.clause ≤ js.length) ∧
        (js ≠ [] → ∀ hne : added ≠ [], (added.getLast hne).clause = []) := by
  intro js
  induction js with
  | nil =>
      intro prev curIdx _ _
      exact ⟨[], rfl, rfl, (fun _ h => by cases h), fun hne => False.elim (hne rfl)⟩
  | cons j js' ih =>
      intro prev curIdx hcur hunits
      obtain ⟨uIdx, hu⟩ := hunits j List.mem_cons_self
      let nextClause : Clause (m * n) := js'.map fun k => ⟨wphpVar m n iStar k, true⟩
      let st1 : DAGResStep (m * n) := .resolve (wphpVar m n iStar j) curIdx uIdx nextClause
      have hst1_val : st1.isValid G prev = true := by
        dsimp only [st1, DAGResStep.isValid]
        rw [hcur, hu]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
        refine ⟨⟨⟨List.mem_cons_self, List.mem_cons_self⟩, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
        · rcases List.mem_cons.mp hlt with rfl | htail
          · exact Or.inl rfl
          · exact Or.inr htail
        · rcases List.mem_singleton.mp hlt with rfl
          exact Or.inl rfl
      let prev1 := prev ++ [nextClause]
      have hcur1 : prev1[prev.length]? = some nextClause := by
        dsimp only [prev1]
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      have hunits1 : ∀ k ∈ js',
          ∃ idx : Nat, prev1[idx]? = some ([⟨wphpVar m n iStar k, false⟩] : Clause (m * n)) := by
        intro k hk
        obtain ⟨idx, hidx⟩ := hunits k (List.mem_cons_of_mem _ hk)
        have hlt : idx < prev.length := by
          by_contra hge
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hidx; cases hidx
        refine ⟨idx, ?_⟩
        dsimp only [prev1]; rw [List.getElem?_append_left hlt]; exact hidx
      obtain ⟨rest, hrv, hrlen, hrw, hrlast⟩ := ih prev1 prev.length hcur1 hunits1
      refine ⟨st1 :: rest, ?_, by simp [hrlen], ?_, fun _ hne => ?_⟩
      · simp only [dagStepsValid, Bool.and_eq_true, hst1_val, true_and]
        exact hrv
      · intro st hst
        rcases List.mem_cons.mp hst with rfl | hrest
        · refine Nat.le_trans (length_dedupLits_le _) ?_
          simp [st1, DAGResStep.clause, nextClause]
        · exact Nat.le_trans (hrw st hrest) (Nat.le_succ _)
      · cases js' with
        | nil =>
            have hnil : rest = [] := List.eq_nil_of_length_eq_zero hrlen
            subst hnil; rfl
        | cons j2 js2 =>
            have hrest_ne : rest ≠ [] := by
              intro hnil; rw [hnil] at hrlen; simp at hrlen
            rw [List.getLast_cons hrest_ne]
            exact hrlast (List.cons_ne_nil j2 js2) hrest_ne

/-- **Explicit `O(m * n)`-Size `DAGResProof` for Fixed Pigeon `i*` (`wphpRandProof_of_pigeon`):**
For every `m, n` and `iStar : Fin m`, refutes `wphpCNF m n ++ wphpRandAux m n iStar` in size
`≤ 2 * m * n + n + 2` and width `≤ max m (max n 2)`. -/
theorem wphpRandProof_of_pigeon (m n : Nat) (iStar : Fin m) :
    ∃ π : DAGResProof (wphpCNF m n ++ wphpRandAux m n iStar),
      π.size ≤ 2 * m * n + n + 2 ∧ π.width ≤ max m (max n 2) := by
  let G := wphpCNF m n ++ wphpRandAux m n iStar
  obtain ⟨unitsSteps, hvU, hlU, hwU, hallU⟩ := derive_units_for_holes iStar (List.finRange n) []
  rw [List.length_finRange] at hlU
  let prevU := unitsSteps.map DAGResStep.clause
  let totStep : DAGResStep (m * n) := .axiomClause (wphpTotalityClause m n iStar)
  have htot_mem : wphpTotalityClause m n iStar ∈ G :=
    List.mem_append_left _ (wphpTotalityClause_mem iStar)
  have htot_val : dagStepsValid G prevU [totStep] = true := by
    simp [dagStepsValid, DAGResStep.isValid, totStep, htot_mem]
  let prevT := prevU ++ [wphpTotalityClause m n iStar]
  have hcurT : prevT[prevU.length]? =
      some ((List.finRange n).map fun j => ⟨wphpVar m n iStar j, true⟩) := by
    dsimp only [prevT]
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have hunitsT : ∀ j ∈ List.finRange n,
      ∃ idx : Nat, prevT[idx]? = some ([⟨wphpVar m n iStar j, false⟩] : Clause (m * n)) := by
    intro j hj
    obtain ⟨idx, hidx⟩ := hallU j hj
    rw [List.nil_append] at hidx
    have hlt : idx < prevU.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hidx; cases hidx
    refine ⟨idx, ?_⟩
    dsimp only [prevT]; rw [List.getElem?_append_left hlt]; exact hidx
  obtain ⟨stripSteps, hvS, hlS, hwS, hlastS⟩ :=
    strip_totality_holes iStar G (List.finRange n) prevT prevU.length hcurT hunitsT
  rw [List.length_finRange] at hlS
  let allSteps := unitsSteps ++ [totStep] ++ stripSteps
  have hall_val : dagStepsValid G [] allSteps = true := by
    have h1 : dagStepsValid G [] (unitsSteps ++ [totStep]) = true :=
      dagStepsValid_append_of hvU (by simpa [prevU] using htot_val)
    exact dagStepsValid_append_of h1 (by simpa [prevT, prevU, totStep, DAGResStep.clause] using hvS)
  have hall_ne : allSteps ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    simp [allSteps] at hlen
  have hall_last : (allSteps.getLast hall_ne).clause = [] := by
    cases n with
    | zero =>
        have hsnil : stripSteps = [] := List.eq_nil_of_length_eq_zero hlS
        have heq : allSteps = unitsSteps ++ [totStep] := by simp [allSteps, hsnil]
        have hgl : allSteps.getLast hall_ne = totStep := by
          simp [allSteps, hsnil]
        rw [hgl]
        rfl
    | succ k =>
        have hsne : stripSteps ≠ [] := by
          intro hnil; rw [hnil] at hlS; simp at hlS
        have hfrne : List.finRange (k + 1) ≠ [] := by simp
        have hgl : allSteps.getLast hall_ne = stripSteps.getLast hsne := by
          dsimp only [allSteps]
          exact List.getLast_append_of_ne_nil _ hsne
        rw [hgl]
        exact hlastS hfrne hsne
  let π : DAGResProof G :=
    { steps := allSteps, valid := hall_val, nonempty := hall_ne, last_nil := hall_last }
  refine ⟨π, ?_, ?_⟩
  · dsimp only [π, DAGResProof.size, allSteps]
    simp only [List.length_append, List.length_singleton]
    omega
  · apply dagStepsWidth_le_of_all
    intro st hst
    rcases List.mem_append.mp hst with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · exact Nat.le_trans (hwU st h1)
          (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
            Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩)
      · rcases List.mem_singleton.mp h2 with rfl
        have htw : clauseWidth (wphpTotalityClause m n iStar) ≤ n := by
          refine Nat.le_trans (length_dedupLits_le _) ?_
          simp [wphpTotalityClause, weakPhpTotalityClause]
        exact Nat.le_trans htw (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    · have hsw := hwS st h3
      rw [List.length_finRange] at hsw
      exact Nat.le_trans hsw (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))

/-! ## Section 3: Polynomial `RandRes` Upper Bounds for `WPHP^m_n` & `WPHP^{2n}_n` -/

/-- **General Arbitrary-Surplus `WPHP^m_n` `RandRes` Upper Bound (`randRes_wphp_arbitrary_m_ub`):**
For every `m > 0` and `n`, `wphpCNF m n` admits a `RandResProof` with `m` outcomes, size
`≤ 2 * m * n + n + 2`, width `≤ max m (max n 2)`, auxiliary width `≤ m`, `n` auxiliary clauses per
outcome, and exact soundness error `n / m`. -/
theorem randRes_wphp_arbitrary_m_ub (m n : Nat) (hm : 0 < m) :
    ∃ π : RandResProof (wphpCNF m n) (2 * m * n + n + 2) (max m (max n 2)) n m,
      π.numOutcomes = m ∧ π.AuxWidthLe m ∧ π.AuxLenLe n := by
  classical
  let π : RandResProof (wphpCNF m n) (2 * m * n + n + 2) (max m (max n 2)) n m :=
    { numOutcomes := m
      numOutcomes_pos := hm
      aux := wphpRandAux m n
      proof := fun iStar => Classical.choose (wphpRandProof_of_pigeon m n iStar)
      size_le := fun iStar => (Classical.choose_spec (wphpRandProof_of_pigeon m n iStar)).1
      width_le := fun iStar => (Classical.choose_spec (wphpRandProof_of_pigeon m n iStar)).2
      errDen_pos := hm
      err_bound := fun a => Nat.mul_le_mul_right m (wphpRandAux_falsify_count_le m n a) }
  exact ⟨π, rfl, fun iStar => cnfWidth_wphpRandAux_le m n iStar,
    fun iStar => Nat.le_of_eq (wphpRandAux_length m n iStar)⟩

/-- Identical `O(m * n)` `RandRes` upper bound for the functional formula `fwphpCNF m n`. -/
theorem randRes_fwphp_arbitrary_m_ub (m n : Nat) (hm : 0 < m) :
    ∃ π : RandResProof (fwphpCNF m n) (2 * m * n + n + 2) (max m (max n 2)) n m,
      π.numOutcomes = m ∧ π.AuxWidthLe m ∧ π.AuxLenLe n := by
  obtain ⟨π, hm_eq, hwA, hlA⟩ := randRes_wphp_arbitrary_m_ub m n hm
  exact ⟨randRes_mono_cnf (fun _ hc => mem_fwphpCNF_of_mem_wphpCNF hc) π, hm_eq, hwA, hlA⟩

/-- **Structured Counting-Principle `RandRes` Upper Bound (`randRes_wphp_kn_ub`):**
Whenever `k * n ≤ m` (`1 ≤ k`, `0 < m`), `wphpCNF m n` has a `RandResProof` of size
`≤ 2 * m * n + n + 2`, width `≤ max m (max n 2)`, and soundness error `≤ 1 / k`. -/
theorem randRes_wphp_kn_ub (m n k : Nat) (hm : 0 < m) (hk : 1 ≤ k) (hkn : k * n ≤ m) :
    ∃ π : RandResProof (wphpCNF m n) (2 * m * n + n + 2) (max m (max n 2)) 1 k,
      π.numOutcomes = m ∧ π.AuxWidthLe m ∧ π.AuxLenLe n := by
  obtain ⟨π, hm_eq, hwA, hlA⟩ := randRes_wphp_arbitrary_m_ub m n hm
  have herr : n * k ≤ 1 * m := by rw [Nat.one_mul, Nat.mul_comm]; exact hkn
  exact ⟨randRes_mono_bounds π (Nat.le_refl _) (Nat.le_refl _) (by omega) herr, hm_eq, hwA, hlA⟩

/-- **Quadratic-Size Error-`1/2` `RandRes` Refutation of `WPHP^{2n}_n` (`randRes_wphp_poly_ub`):**
For every `n ≥ 1`, `wphpCNF (2 * n) n` admits a `RandResProof` with `2 * n` outcomes,
quadratic size `≤ 4 * n ^ 2 + n + 2`, linear width `≤ 2 * n`, and soundness error `≤ 1 / 2`. -/
theorem randRes_wphp_poly_ub (n : Nat) (hn : 1 ≤ n) :
    ∃ π : RandResProof (wphpCNF (2 * n) n) (4 * n ^ 2 + n + 2) (2 * n) 1 2,
      π.numOutcomes = 2 * n ∧ π.AuxWidthLe (2 * n) ∧ π.AuxLenLe n := by
  obtain ⟨π, hm_eq, hwA, hlA⟩ := randRes_wphp_kn_ub (2 * n) n 2 (by omega) (by decide) (Nat.le_refl _)
  have hS : 2 * (2 * n) * n + n + 2 ≤ 4 * n ^ 2 + n + 2 := by
    have : 2 * (2 * n) * n = 4 * n ^ 2 := by ring
    omega
  have hw : max (2 * n) (max n 2) ≤ 2 * n := by omega
  exact ⟨randRes_mono_bounds π hS hw (by decide) (by decide), hm_eq, hwA, hlA⟩

/-- **Cubic-Size Vanishing-Error (`1 / n`) `RandRes` Refutation of `WPHP^{n²}_n`
(`randRes_wphp_nSq_ub`):**
For every `n ≥ 2`, `wphpCNF (n * n) n` admits a `RandResProof` of size `≤ 2 * n ^ 3 + n + 2`,
width `≤ n * n`, and soundness error `≤ 1 / n` without amplification. -/
theorem randRes_wphp_nSq_ub (n : Nat) (hn : 2 ≤ n) :
    ∃ π : RandResProof (wphpCNF (n * n) n) (2 * n ^ 3 + n + 2) (n * n) 1 n,
      π.numOutcomes = n * n ∧ π.AuxWidthLe (n * n) ∧ π.AuxLenLe n := by
  have hpos : 0 < n * n := Nat.mul_pos (by omega) (by omega)
  obtain ⟨π, hm_eq, hwA, hlA⟩ := randRes_wphp_kn_ub (n * n) n n hpos (by omega) (Nat.le_refl _)
  have hS : 2 * (n * n) * n + n + 2 ≤ 2 * n ^ 3 + n + 2 := by
    have : 2 * (n * n) * n = 2 * n ^ 3 := by ring
    omega
  have hw : max (n * n) (max n 2) ≤ n * n := by
    have hnn : n ≤ n * n := Nat.le_mul_self n
    have h2n : 2 ≤ n * n := Nat.le_trans hn hnn
    omega
  exact ⟨randRes_mono_bounds π hS hw (by omega) (Nat.le_refl _), hm_eq, hwA, hlA⟩

/-- **Amplified `WPHP^{2n}_n` `RandRes` Refutation (`randRes_wphp2n_amplified`):**
For any `n ≥ 1` and repetition count `t ≥ 1`, `wphpCNF (2 * n) n` has a `RandResProof` with
soundness error `≤ 1 / 2 ^ t` and width `≤ t * (2 * n)`. -/
theorem randRes_wphp2n_amplified (n t : Nat) (hn : 1 ≤ n) (ht : 1 ≤ t) :
    ∃ π : RandResProof (wphpCNF (2 * n) n) ((2 * (4 * n ^ 2 + n + 2) + 1) ^ t)
        (t * (2 * n)) 1 (2 ^ t),
      π.numOutcomes = (2 * n) ^ t ∧ π.AuxWidthLe (t * (2 * n)) := by
  obtain ⟨π0, hm0, hwA0, _⟩ := randRes_wphp_poly_ub n hn
  obtain ⟨πt, hmt, hwAt⟩ := randRes_amplify π0 t ht
  have h1 : 1 ^ t = 1 := Nat.one_pow t
  have herr : 1 ^ t * 2 ^ t ≤ 1 * 2 ^ t := by rw [h1]
  refine ⟨randRes_mono_bounds πt (Nat.le_refl _) (Nat.le_refl _) (Nat.pow_pos (by decide)) herr,
    ?_, hwAt (2 * n) hwA0⟩
  dsimp only [randRes_mono_bounds]
  rw [hmt, hm0]

/-! ## Section 4: Tight Width Floor on Verbatim `wphpCNF` & Exponential Separation -/

private theorem clauseWidth_wphpTotalityClause (m n : Nat) (i : Fin m) :
    clauseWidth (wphpTotalityClause m n i) = n := by
  have hnd : (wphpTotalityClause m n i).Nodup := by
    dsimp only [wphpTotalityClause, weakPhpTotalityClause]
    refine List.Nodup.map (fun j₁ j₂ heq => ?_) (List.nodup_finRange n)
    have hv : weakPhpVar m n i j₁ = weakPhpVar m n i j₂ := congrArg Lit.var heq
    exact (weakPhpVar_inj hv).2
  have hlen : (wphpTotalityClause m n i).length = n := by
    simp [wphpTotalityClause, weakPhpTotalityClause]
  have hle1 : clauseWidth (wphpTotalityClause m n i) ≤ n := by
    exact Nat.le_trans (length_dedupLits_le _) (Nat.le_of_eq hlen)
  have hle2 : (wphpTotalityClause m n i).length ≤ clauseWidth (wphpTotalityClause m n i) :=
    nodup_length_le_of_subset _ _ hnd fun l hl => mem_dedupLits.mpr hl
  omega

/-- **Exact Width Floor for Verbatim `wphpCNF m n` (`randRes_wphp_width_floor`):**
For every sound (`errNum < errDen`) `RandResProof` of verbatim `wphpCNF m n`, there exists an
outcome whose refutation invokes at least one totality clause `wphpTotalityClause m n i`, forcing
`n ≤ w`. In particular, our `2 * n` width upper bound on `wphpCNF (2 * n) n` is optimal up to
the constant factor `2`. -/
theorem randRes_wphp_width_floor {m n S w errNum errDen : Nat}
    (π : RandResProof (wphpCNF m n) S w errNum errDen) (herr : errNum < errDen) :
    n ≤ w := by
  let allFalse : Assignment (m * n) := fun _ => false
  have hex_sat : ∃ ω : Fin π.numOutcomes, CNF.eval (π.aux ω) allFalse = true := by
    by_contra hno
    have hall : ∀ ω ∈ List.finRange π.numOutcomes, (!CNF.eval (π.aux ω) allFalse) = true := by
      intro ω _
      cases hv : CNF.eval (π.aux ω) allFalse with
      | false => rfl
      | true => exact False.elim (hno ⟨ω, hv⟩)
    have hfilt := filter_eq_self_of_all _ _ hall
    have hb := π.err_bound allFalse
    rw [hfilt, List.length_finRange, Nat.mul_comm π.numOutcomes errDen] at hb
    have hlt := Nat.mul_lt_mul_of_pos_right herr π.numOutcomes_pos
    omega
  obtain ⟨ω, hauxT⟩ := hex_sat
  let p := π.proof ω
  have hmust : ∃ i : Fin m, DAGResStep.axiomClause (wphpTotalityClause m n i) ∈ p.steps := by
    by_contra hno
    -- If no totality clause is invoked in `p.steps`, then every axiom used by `p` is either an
    -- injectivity clause of `wphpCNF m n` or a clause of `π.aux ω`, all satisfied by `allFalse`.
    have hsat_used : ∀ c ∈ usedAxiomClauses p.steps, Clause.eval c allFalse = true := by
      intro c hc
      have hs_mem := mem_usedAxiomClauses_imp_step hc
      have hvalid_step : ∀ (steps : List (DAGResStep (m * n))) (prev : List (Clause (m * n))),
          dagStepsValid (wphpCNF m n ++ π.aux ω) prev steps = true →
          DAGResStep.axiomClause c ∈ steps → c ∈ wphpCNF m n ++ π.aux ω := by
        intro steps
        induction steps with
        | nil => intro _ _ h; cases h
        | cons s ss ih =>
            intro prev hv hm
            simp only [dagStepsValid, Bool.and_eq_true] at hv
            rcases List.mem_cons.mp hm with rfl | htail
            · exact of_decide_eq_true hv.1
            · exact ih (prev ++ [s.clause]) hv.2 htail
      have hmem := hvalid_step p.steps [] p.valid hs_mem
      rcases List.mem_append.mp hmem with hW | hA
      · rcases mem_fwphpCNF_cases (mem_fwphpCNF_of_mem_wphpCNF hW) with
            ⟨i, rfl⟩ | ⟨i₁, i₂, j, _, rfl⟩ | ⟨i, j₁, j₂, _, hfc⟩
        · exact False.elim (hno ⟨i, hs_mem⟩)
        · simp [wphpInjectivityClause, weakPhpInjectivityClause, Clause.eval, Lit.eval, allFalse]
        · -- `wphpCNF` has no functionality clauses, but even if it did `allFalse` satisfies them!
          rw [hfc]
          simp [fwphpFunctionalityClause, Clause.eval, Lit.eval, allFalse]
      · exact (CNF.eval_eq_true_iff _ allFalse).mp hauxT c hA
    -- Revalidate `p` against `usedAxiomClauses p.steps` and apply `dagRes_sound` to `allFalse`!
    have hval_u : dagStepsValid (usedAxiomClauses p.steps) [] p.steps = true := by
      have haux : ∀ (steps : List (DAGResStep (m * n))) (prev : List (Clause (m * n))),
          (∀ s ∈ steps, s ∈ p.steps) →
          dagStepsValid (wphpCNF m n ++ π.aux ω) prev steps = true →
          dagStepsValid (usedAxiomClauses p.steps) prev steps = true := by
        intro steps
        induction steps with
        | nil => intro _ _ _; rfl
        | cons s ss ih =>
            intro prev hsub hv
            simp only [dagStepsValid, Bool.and_eq_true] at hv ⊢
            refine ⟨?_, ih (prev ++ [s.clause])
              (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hv.2⟩
            cases s with
            | axiomClause c =>
                exact decide_eq_true (axiomStep_mem_usedAxiomClauses (hsub _ List.mem_cons_self))
            | weaken _ _ => exact hv.1
            | resolve _ _ _ _ => exact hv.1
      exact haux p.steps [] (fun _ h => h) p.valid
    let pU : DAGResProof (usedAxiomClauses p.steps) :=
      { steps := p.steps, valid := hval_u, nonempty := p.nonempty, last_nil := p.last_nil }
    have hunsat := dagRes_sound pU allFalse
    have hsat := (CNF.eval_eq_true_iff _ allFalse).mpr hsat_used
    rw [hsat] at hunsat; cases hunsat
  obtain ⟨i, hi⟩ := hmust
  have hcw := clauseWidth_le_dagStepsWidth hi
  dsimp only [DAGResStep.clause] at hcw
  rw [clauseWidth_wphpTotalityClause] at hcw
  exact Nat.le_trans hcw (π.width_le ω)

/-- **Unconditional Exponential Separation `DAGRes ⊊_p RandRes`
(`dagRes_strictly_below_randRes_via_wphp`):**
1. Every deterministic `DAGResProof F` embeds into an error-`0` `RandResProof` of identical size
   and width (`DAGRes ≤_p RandRes`).
2. For all sufficiently large `n`, `wphpCNF (2 * n) n` admits an error-`1 / 2` `RandResProof` of
   quadratic size `≤ 4 * n ^ 2 + n + 2`, whereas every deterministic `DAGResProof (wphpCNF (2 * n) n)`
   satisfies `2 ^ ⌊√n⌋ < 55 * (n + 1) ^ 4 * size` and strictly beats every quasi-polynomial
   `C * 2 ^ (A * (⌈log₂ n⌉ + 2) ^ deg)` (and in particular every polynomial `C * (4 * n ^ 2 + n + 2) ^ K`). -/
theorem dagRes_strictly_below_randRes_via_wphp :
    (∀ {n : Nat} {F : CNF n} (δ : DAGResProof F),
      ∃ π : RandResProof F δ.size δ.width 0 1, π.numOutcomes = 1) ∧
    (∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → 1 ≤ n →
      (∃ π : RandResProof (wphpCNF (2 * n) n) (4 * n ^ 2 + n + 2) (2 * n) 1 2,
        π.numOutcomes = 2 * n) ∧
      (∀ δ : DAGResProof (wphpCNF (2 * n) n),
        2 ^ natRoot 2 n < 55 * (n + 1) ^ 4 * δ.size)) ∧
    (∀ (C A deg : Nat), 1 ≤ deg → ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → 1 ≤ n →
      (∃ π : RandResProof (wphpCNF (2 * n) n) (4 * n ^ 2 + n + 2) (2 * n) 1 2,
        π.numOutcomes = 2 * n) ∧
      (∀ δ : DAGResProof (wphpCNF (2 * n) n),
        C * 2 ^ (A * (ceilLog2 n + 2) ^ deg) < δ.size)) ∧
    (∀ (C K : Nat), ∃ n : Nat, 1 ≤ n ∧
      (∃ π : RandResProof (wphpCNF (2 * n) n) (4 * n ^ 2 + n + 2) (2 * n) 1 2,
        π.numOutcomes = 2 * n) ∧
      (∀ δ : DAGResProof (wphpCNF (2 * n) n),
        C * (4 * n ^ 2 + n + 2) ^ K < δ.size)) := by
  refine ⟨fun δ => ⟨dagRes_le_randRes δ, rfl⟩, ?_, ?_, ?_⟩
  · obtain ⟨N₀, hLB⟩ := wphp_dagRes_subexp_lb_le2n
    refine ⟨N₀, fun n hn hn1 => ⟨?_, fun δ => hLB n hn (2 * n) (Nat.le_refl _) δ⟩⟩
    obtain ⟨π, hm, _, _⟩ := randRes_wphp_poly_ub n hn1
    exact ⟨π, hm⟩
  · intro C A deg hdeg
    obtain ⟨N₀, hQ⟩ := wphp_dagRes_super_quasipoly_le2n C A deg hdeg
    refine ⟨N₀, fun n hn hn1 => ⟨?_, fun δ => hQ n hn (2 * n) (Nat.le_refl _) δ⟩⟩
    obtain ⟨π, hm, _, _⟩ := randRes_wphp_poly_ub n hn1
    exact ⟨π, hm⟩
  · intro C K
    obtain ⟨N₀, hQ⟩ := wphp_dagRes_super_quasipoly_le2n C (4 * K + 1) 1 (Nat.le_refl 1)
    let n := max N₀ 2
    have hn1 : 1 ≤ n := by omega
    have hN₀ : N₀ ≤ n := Nat.le_max_left _ _
    obtain ⟨π, hm, _, _⟩ := randRes_wphp_poly_ub n hn1
    refine ⟨n, hn1, ⟨π, hm⟩, fun δ => ?_⟩
    have hgt := hQ n hN₀ (2 * n) (Nat.le_refl _) δ
    have hpoly : 4 * n ^ 2 + n + 2 ≤ 2 ^ (4 * (ceilLog2 n + 2)) := by
      have hnle : n ≤ 2 ^ ceilLog2 n := le_two_pow_ceilLog2 n hn1
      have hn2 : n ≤ 2 ^ (ceilLog2 n + 2) :=
        Nat.le_trans hnle (Nat.pow_le_pow_right (by decide) (by omega))
      have hsq : n ^ 2 ≤ 2 ^ (2 * (ceilLog2 n + 2)) := by
        calc n ^ 2 ≤ (2 ^ (ceilLog2 n + 2)) ^ 2 := Nat.pow_le_pow_left hn2 2
          _ = 2 ^ (2 * (ceilLog2 n + 2)) := by rw [← Nat.pow_mul, Nat.mul_comm]
      have h4 : 4 * n ^ 2 + n + 2 ≤ 8 * n ^ 2 := by nlinarith
      have h8 : 8 ≤ 2 ^ (2 * (ceilLog2 n + 2)) := by
        calc 8 = 2 ^ 3 := by decide
          _ ≤ 2 ^ (2 * (ceilLog2 n + 2)) := Nat.pow_le_pow_right (by decide) (by omega)
      calc 4 * n ^ 2 + n + 2 ≤ 8 * n ^ 2 := h4
        _ ≤ 2 ^ (2 * (ceilLog2 n + 2)) * 2 ^ (2 * (ceilLog2 n + 2)) := Nat.mul_le_mul h8 hsq
        _ = 2 ^ (2 * (ceilLog2 n + 2) + 2 * (ceilLog2 n + 2)) := (Nat.pow_add _ _ _).symm
        _ = 2 ^ (4 * (ceilLog2 n + 2)) := by congr 1; ring
    have hpow : (4 * n ^ 2 + n + 2) ^ K ≤ 2 ^ ((4 * K + 1) * (ceilLog2 n + 2) ^ 1) := by
      calc (4 * n ^ 2 + n + 2) ^ K
          ≤ (2 ^ (4 * (ceilLog2 n + 2))) ^ K := Nat.pow_le_pow_left hpoly K
        _ = 2 ^ (4 * K * (ceilLog2 n + 2)) := by rw [← Nat.pow_mul]; congr 1; ring
        _ ≤ 2 ^ ((4 * K + 1) * (ceilLog2 n + 2) ^ 1) := by
            apply Nat.pow_le_pow_right (by decide)
            rw [Nat.pow_one]
            nlinarith
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left C hpow) hgt

end PNP.PudlakThapenRandResUpperBounds
