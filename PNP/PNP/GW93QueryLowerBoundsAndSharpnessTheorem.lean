/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GW93OracleDiagonalizationLowerBoundCore

/-!
# Gavaldà–Watanabe (1993): Query Lower Bounds, `Σ₂^{P, A}` Optimality, and Sharpness

This module completes the main separation, query-complexity, and sharpness theorems for computing
small Boolean circuits ("small descriptions") of sets in `P/poly`, following Ricard Gavaldà and
Osamu Watanabe, *"On the Computational Complexity of Small Descriptions"*, *SIAM Journal on
Computing* **22**(6):1257–1275 (1993), `doi:10.1137/0222075` (conference version: *6th IEEE
Structure in Complexity Theory Conference*, 1991, pp. 89–101, `doi:10.1109/sct.1991.160247`).

## Main Results

1. **Unconditional `1`-Sparse `InPPoly` Separation Against `FP^{A ⊕ NP}`
   (`gw93_exists_1sparse_ppoly_not_fp_a_plus_np_findable`).**
   Constructs an explicit `1`-sparse oracle `oneSparseDiagOracle` (`|A^{=n}| ≤ 1` for all `n`,
   hence `InPPoly` with linear-size circuits) whose polynomial-size circuits cannot be computed by
   any polynomial-time oracle machine with access to `A ⊕ S` for an unrelativized `NP` oracle `S`.
   This cleanly complements `gw93_sparse_np_oracle_finds_circuits` (where relativized `NP^A`
   recovers every polynomially sparse set), `gw93_exists_sparse_ppoly_fooling_budget` (where a
   single `(B² + 1)`-sparse `InPPoly` oracle defeats all budget-`B` `FP^{NP^A}` finders), and
   `gw93_exists_quasipoly_sparse_not_fp_np_findable` (where a single quasi-polynomially sparse
   oracle defeats all `FP^{NP^A}` finders of arbitrary polynomial degree).
2. **Unconditional Adaptive Query-Count Lower Bounds (`gw93_exact_n_queries_lower_bound_singletons`
   and `gw93_log_query_sigma2_insufficient`).**
   Prunes any adaptive `QueryTree` at depth `k` to obtain at most `2 ^ k` distinct output words.
   By pigeonhole over the `2 ^ n` singleton (`1`-sparse) `InPPoly` sets on `{0, 1}^n`, no
   `OracleProg` making `< n` adaptive queries—even to an arbitrary per-set `Σ₂^{P, A}` oracle—can
   output valid circuits for all `1`-sparse `InPPoly` sets at length `n`. In particular,
   `c * Nat.log 2 n` adaptive `Σ₂^{P, A}` queries are strictly insufficient for every constant `c`,
   while `n + 1` adaptive `NP^A` queries suffice (`gw93_n_plus_one_queries_suffice_singletons`).
3. **Master Optimality Synthesis (`gw93_sigma2_optimal_for_ppoly_descriptions`).**
   Unifies the `FP^{Σ₂^{P, A}}` upper bound, `EL₃` placement, sparse `FP^{NP^A}` and downward
   self-reducible unrelativized `FP^{Σ₂^P}` upper bounds, and all three lower-bound regimes.
4. **Sharpness Contrasts and Executable `decide` Witnesses.**
   Proves zero-query `FP` circuit computation for every finite language (`gw93_finite_language_zero_query_fp`),
   establishes exact `n = 2` (`2^2 = 4`) density-threshold sharpness, and verifies concrete `n = 3`
   locking, sparse lookup-circuit round-trip, and pruned-tree pigeonhole witnesses by `decide`.
-/

namespace PNP.GW93

/-! ## Section 1: `1`-Sparse `InPPoly` Separation Against `FP^{A ⊕ NP}` -/

/-- Relativized function class `FP^{A ⊕ NP}`: polynomial-time computation with oracle `A ⊕ S`
for an unrelativized `NP` language `S` (`InNPRel emptyOracle S`). -/
def InFPDirectPlusNPRel (A : Oracle) (f : Word → Word) : Prop :=
  ∃ S : Oracle, InNPRel emptyOracle S ∧ InFPRel (joinOracle A S) f

/-- Extracts all length-`n` left-tagged queries (`false :: u` with `u.length = n`) from a query list. -/
def leftSliceQueries (n : Nat) : List Word → List Word
  | [] => []
  | q :: qs =>
    match q with
    | false :: u => if u.length = n then u :: leftSliceQueries n qs else leftSliceQueries n qs
    | _ => leftSliceQueries n qs

/-- `leftSliceQueries n qs` never has more elements than `qs`. -/
theorem leftSliceQueries_length_le (n : Nat) (qs : List Word) :
    (leftSliceQueries n qs).length ≤ qs.length := by
  induction qs with
  | nil => exact le_rfl
  | cons q rest ih =>
    cases q with
    | nil => simp only [leftSliceQueries, List.length_cons]; omega
    | cons b u =>
      cases b with
      | true => simp only [leftSliceQueries, List.length_cons]; omega
      | false =>
        simp only [leftSliceQueries]
        split_ifs <;> simp only [List.length_cons] <;> omega

/-- Membership characterization for `leftSliceQueries n qs`. -/
theorem mem_leftSliceQueries_iff (n : Nat) (qs : List Word) (u : Word) :
    u ∈ leftSliceQueries n qs ↔ u.length = n ∧ (false :: u) ∈ qs := by
  induction qs with
  | nil => simp [leftSliceQueries]
  | cons q rest ih =>
    cases q with
    | nil =>
      simp only [leftSliceQueries, List.mem_cons, ih]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, Or.inr h2⟩,
        fun ⟨h1, h2⟩ => ⟨h1, h2.resolve_left (by simp)⟩⟩
    | cons b v =>
      cases b with
      | true =>
        simp only [leftSliceQueries, List.mem_cons, ih]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, Or.inr h2⟩,
          fun ⟨h1, h2⟩ => ⟨h1, h2.resolve_left (by simp)⟩⟩
      | false =>
        simp only [leftSliceQueries]
        by_cases hv : v.length = n
        · simp only [hv, ↓reduceIte, List.mem_cons, ih]
          constructor
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨hv, Or.inl rfl⟩
            · exact ⟨h1, Or.inr h2⟩
          · rintro ⟨h1, h2 | h2⟩
            · left; cases h2; rfl
            · right; exact ⟨h1, h2⟩
        · simp only [hv, ↓reduceIte, List.mem_cons, ih]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inr h2⟩
          · rintro ⟨h1, h2 | h2⟩
            · cases h2; exact absurd h1 hv
            · exact ⟨h1, h2⟩

/-- Single-stage `1`-sparse slice selector defeating `M^{A ⊕ S}(unary n)` against size bound `qB`. -/
noncomputable def directSingleStageSlice (A₀ S : Oracle) (n : Nat)
    (M : OracleProg) (qB : PolyBound) : List Word :=
  let qs := leftSliceQueries n (M.queries (joinOracle A₀ S) (unary n))
  if hlt : qs.length < 2 ^ n then
    let wStar := Classical.choose (exists_word_of_length_not_mem n qs hlt)
    let out := M.eval (joinOracle A₀ S) (unary n)
    match decodeCircuit n (qB.eval n) out with
    | none => []
    | some C => if C.eval wStar then [] else [wStar]
  else []

/-- **Single-Stage `1`-Sparse Fooling Lemma (`gw93_direct_single_stage_fooling`):**
Whenever `A₀` is false on all length-`n` strings and `M` makes fewer than `2 ^ n` queries on
`unary n` under `joinOracle A₀ S`, `W := directSingleStageSlice A₀ S n M qB` has length `≤ 1`
(so `sliceOracle A₀ n W` is `1`-sparse at length `n`) and fools `M^{sliceOracle A₀ n W ⊕ S}`! -/
theorem gw93_direct_single_stage_fooling (A₀ S : Oracle) (n : Nat)
    (M : OracleProg) (qB : PolyBound)
    (hZero : ∀ u : Word, u.length = n → A₀ u = false)
    (hSmall : (M.queries (joinOracle A₀ S) (unary n)).length < 2 ^ n) :
    let W := directSingleStageSlice A₀ S n M qB
    (∀ u ∈ W, u.length = n) ∧
    W.length ≤ 1 ∧
    ¬ ∃ C : Circuit,
      decodeCircuit n (qB.eval n) (M.eval (joinOracle (sliceOracle A₀ n W) S) (unary n)) = some C ∧
      ∀ x : Word, x.length = n → C.eval x = sliceOracle A₀ n W x := by
  set qs := leftSliceQueries n (M.queries (joinOracle A₀ S) (unary n))
  have hlt : qs.length < 2 ^ n := lt_of_le_of_lt (leftSliceQueries_length_le n _) hSmall
  have hexW := exists_word_of_length_not_mem n qs hlt
  set wStar := Classical.choose hexW
  have hwStar : wStar.length = n ∧ wStar ∉ qs := Classical.choose_spec hexW
  set out := M.eval (joinOracle A₀ S) (unary n)
  have hEmpty_eq : sliceOracle A₀ n [] = A₀ := by
    funext x
    by_cases hx : x.length = n
    · rw [sliceOracle_eq A₀ n [] hx, hZero x hx]; rfl
    · exact sliceOracle_ne A₀ n [] hx
  have hSingle_agree : M.eval (joinOracle (sliceOracle A₀ n [wStar]) S) (unary n) = out := by
    have hcongr := M.congr_queries (joinOracle A₀ S) (joinOracle (sliceOracle A₀ n [wStar]) S)
      (unary n) (fun q hq => by
        cases q with
        | nil => rfl
        | cons b u =>
          cases b with
          | true => rfl
          | false =>
            simp only [joinOracle_left]
            by_cases hu : u.length = n
            · rw [hZero u hu, sliceOracle_eq A₀ n [wStar] hu]
              have hne : u ≠ wStar := by
                intro heq; subst heq
                exact hwStar.2 ((mem_leftSliceQueries_iff n _ _).2 ⟨hu, hq⟩)
              simp [hne]
            · rw [sliceOracle_ne A₀ n [wStar] hu])
    exact hcongr.1.symm
  have hW_def : directSingleStageSlice A₀ S n M qB =
      match decodeCircuit n (qB.eval n) out with
      | none => []
      | some C => if C.eval wStar then [] else [wStar] := by
    unfold directSingleStageSlice
    exact dite_eq_left_of_eq_true (eq_true hlt)
  rw [hW_def]
  cases hdec : decodeCircuit n (qB.eval n) out with
  | none =>
    dsimp only
    refine ⟨(fun _ h => by cases h), Nat.zero_le 1, ?_⟩
    rintro ⟨C, hC, _⟩
    rw [hEmpty_eq] at hC
    change decodeCircuit n (qB.eval n) out = some C at hC
    rw [hdec] at hC; cases hC
  | some C₀ =>
    dsimp only
    cases hCw : C₀.eval wStar with
    | true =>
      simp only [↓reduceIte]
      refine ⟨(fun _ h => by cases h), Nat.zero_le 1, ?_⟩
      rintro ⟨C, hC, hEq⟩
      rw [hEmpty_eq] at hC
      change decodeCircuit n (qB.eval n) out = some C at hC
      rw [hdec] at hC; injection hC with hCEq; subst hCEq
      have hbad := hEq wStar hwStar.1
      rw [hCw, sliceOracle_eq A₀ n [] hwStar.1] at hbad
      simp at hbad
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun u hu => ?_, le_rfl, ?_⟩
      · simp only [List.mem_singleton] at hu; subst hu; exact hwStar.1
      · rintro ⟨C, hC, hEq⟩
        rw [hSingle_agree, hdec] at hC
        injection hC with hCEq; subst hCEq
        have hbad := hEq wStar hwStar.1
        rw [hCw, sliceOracle_eq A₀ n [wStar] hwStar.1] at hbad
        simp at hbad

/-- Stage-length threshold for the `1`-sparse `FP^{A ⊕ NP}` diagonalization. -/
noncomputable def oneSparseStageLen : Nat → Nat
  | 0 => ((progCostBound (enumFinderSpec 0).machine).eventually_lt_two_pow).choose
  | k + 1 =>
    let prev := oneSparseStageLen k
    let spPrev := enumFinderSpec k
    let qMax := max prev ((progCostBound spPrev.machine).eval prev)
    max (qMax + 1) (((progCostBound (enumFinderSpec (k + 1)).machine).eventually_lt_two_pow).choose)

/-- `oneSparseStageLen` is strictly increasing. -/
theorem oneSparseStageLen_strictMono : StrictMono oneSparseStageLen := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  dsimp only [oneSparseStageLen]
  have h1 : max (oneSparseStageLen k)
      ((progCostBound (enumFinderSpec k).machine).eval (oneSparseStageLen k)) + 1 ≤
      max (max (oneSparseStageLen k)
        ((progCostBound (enumFinderSpec k).machine).eval (oneSparseStageLen k)) + 1)
        (((progCostBound (enumFinderSpec (k + 1)).machine).eventually_lt_two_pow).choose) :=
    le_max_left _ _
  have h2 : oneSparseStageLen k ≤
      max (oneSparseStageLen k)
        ((progCostBound (enumFinderSpec k).machine).eval (oneSparseStageLen k)) :=
    le_max_left _ _
  omega

/-- At stage `k`, `progCostBound` of `(enumFinderSpec k).machine` is `< 2 ^ (oneSparseStageLen k)`. -/
theorem oneSparseStageLen_cost_lt (k : Nat) :
    (progCostBound (enumFinderSpec k).machine).eval (oneSparseStageLen k) <
      2 ^ (oneSparseStageLen k) := by
  have hge : ((progCostBound (enumFinderSpec k).machine).eventually_lt_two_pow).choose ≤
      oneSparseStageLen k := by
    cases k with
    | zero => exact le_rfl
    | succ m => exact le_max_right _ _
  exact ((progCostBound (enumFinderSpec k).machine).eventually_lt_two_pow).choose_spec
    (oneSparseStageLen k) hge

/-- `oneSparseStageLen (k + 1)` strictly exceeds the query-length ceiling of stage `k`. -/
theorem oneSparseStageLen_succ_gt_cost (k : Nat) :
    (progCostBound (enumFinderSpec k).machine).eval (oneSparseStageLen k) <
      oneSparseStageLen (k + 1) := by
  dsimp only [oneSparseStageLen]
  have h1 : max (oneSparseStageLen k)
      ((progCostBound (enumFinderSpec k).machine).eval (oneSparseStageLen k)) + 1 ≤
      max (max (oneSparseStageLen k)
        ((progCostBound (enumFinderSpec k).machine).eval (oneSparseStageLen k)) + 1)
        (((progCostBound (enumFinderSpec (k + 1)).machine).eventually_lt_two_pow).choose) :=
    le_max_left _ _
  have h2 : (progCostBound (enumFinderSpec k).machine).eval (oneSparseStageLen k) ≤
      max (oneSparseStageLen k)
        ((progCostBound (enumFinderSpec k).machine).eval (oneSparseStageLen k)) :=
    le_max_right _ _
  omega

/-- Prefix oracle for the `1`-sparse `FP^{A ⊕ NP}` diagonalization. -/
noncomputable def oneSparseOracleUpTo : Nat → Oracle
  | 0 => emptyOracle
  | k + 1 =>
    let Aprev := oneSparseOracleUpTo k
    let sp := enumFinderSpec k
    let S := npOracle sp.verifier sp.witnessBound emptyOracle
    let n := oneSparseStageLen k
    let W := directSingleStageSlice Aprev S n sp.machine sp.circSizeBound
    sliceOracle Aprev n W

/-- Stage slice of `oneSparseOracleUpTo` at stage `k`. -/
noncomputable def oneSparseStageSlice (k : Nat) : List Word :=
  let sp := enumFinderSpec k
  let S := npOracle sp.verifier sp.witnessBound emptyOracle
  directSingleStageSlice (oneSparseOracleUpTo k) S (oneSparseStageLen k)
    sp.machine sp.circSizeBound

/-- Unfolding identity for `oneSparseOracleUpTo (k + 1)`. -/
theorem oneSparseOracleUpTo_succ (k : Nat) :
    oneSparseOracleUpTo (k + 1) =
      sliceOracle (oneSparseOracleUpTo k) (oneSparseStageLen k) (oneSparseStageSlice k) := rfl

/-- `oneSparseOracleUpTo k` is `false` on every word of length `≥ oneSparseStageLen k`. -/
theorem oneSparseOracleUpTo_false_ge :
    ∀ (k : Nat) (x : Word), oneSparseStageLen k ≤ x.length → oneSparseOracleUpTo k x = false
  | 0, _, _ => rfl
  | k + 1, x, hx => by
    rw [oneSparseOracleUpTo_succ]
    have hlt : oneSparseStageLen k < oneSparseStageLen (k + 1) :=
      oneSparseStageLen_strictMono (Nat.lt_succ_self k)
    rw [sliceOracle_ne _ _ _ (by omega : x.length ≠ oneSparseStageLen k)]
    exact oneSparseOracleUpTo_false_ge k x (by omega)

/-- `oneSparseOracleUpTo` stabilizes on all words of length `< oneSparseStageLen k`. -/
theorem oneSparseOracleUpTo_stable (k : Nat) :
    ∀ (j : Nat), k ≤ j → ∀ (x : Word), x.length < oneSparseStageLen k →
      oneSparseOracleUpTo j x = oneSparseOracleUpTo k x := by
  intro j hkj
  induction j with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; intro _ _; rfl
  | succ m ih =>
    intro x hx
    by_cases hkm : k ≤ m
    · rw [oneSparseOracleUpTo_succ]
      have hle := oneSparseStageLen_strictMono.monotone hkm
      rw [sliceOracle_ne _ _ _ (by omega : x.length ≠ oneSparseStageLen m)]
      exact ih hkm x hx
    · have heq : k = m + 1 := by omega
      subst heq; rfl

/-- Globally stabilized `1`-sparse diagonal oracle defeating all `FP^{A ⊕ NP}` circuit finders. -/
noncomputable def oneSparseDiagOracle (x : Word) : Bool :=
  oneSparseOracleUpTo (x.length + 1) x

/-- `oneSparseDiagOracle` agrees with `oneSparseOracleUpTo k` on lengths `< oneSparseStageLen k`. -/
theorem oneSparseDiagOracle_eq_upTo (k : Nat) (x : Word) (hx : x.length < oneSparseStageLen k) :
    oneSparseDiagOracle x = oneSparseOracleUpTo k x := by
  unfold oneSparseDiagOracle
  by_cases h : k ≤ x.length + 1
  · exact oneSparseOracleUpTo_stable k (x.length + 1) h x hx
  · have hlt : x.length + 1 ≤ k := by omega
    have hx' : x.length < oneSparseStageLen (x.length + 1) :=
      lt_of_lt_of_le (Nat.lt_succ_self _) (oneSparseStageLen_strictMono.id_le (x.length + 1))
    exact (oneSparseOracleUpTo_stable (x.length + 1) k hlt x hx').symm

/-- Off stage lengths, `oneSparseDiagOracle` is identically `false`. -/
theorem oneSparseDiagOracle_false_off_stage (x : Word)
    (hoff : ∀ k, x.length ≠ oneSparseStageLen k) :
    oneSparseDiagOracle x = false := by
  unfold oneSparseDiagOracle
  have haux : ∀ k, (∀ j, j < k → x.length ≠ oneSparseStageLen j) →
      oneSparseOracleUpTo k x = false := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ m ih =>
      intro hne
      rw [oneSparseOracleUpTo_succ, sliceOracle_ne _ _ _ (hne m (Nat.lt_succ_self m))]
      exact ih (fun j hj => hne j (Nat.lt_succ_of_lt hj))
  exact haux (x.length + 1) (fun j _ => hoff j)

/-- **Flagship `1`-Sparse `InPPoly` Separation Against `FP^{A ⊕ NP}`
(`gw93_exists_1sparse_ppoly_not_fp_a_plus_np_findable`):**
The explicit oracle `A := oneSparseDiagOracle` satisfies:
1. **`1`-sparsity:** at every length `n`, `A^{=n}` contains at most `1` word (`IsSparse A (PolyBound.const 1)`),
2. **`P/poly` membership:** `InPPoly A` (via linear-size circuits),
3. **Unconditional non-findability in `FP^{A ⊕ NP}`:** NO polynomial-time oracle machine with
   access to `A ⊕ S` (for any unrelativized `S ∈ NP`) computes polynomial-size circuits for `A`. -/
theorem gw93_exists_1sparse_ppoly_not_fp_a_plus_np_findable :
    let A := oneSparseDiagOracle
    (∀ n : Nat, ∃ ws : List Word, ws.length ≤ 1 ∧ (∀ w ∈ ws, w.length = n) ∧
      ∀ x : Word, x.length = n → (A x = true ↔ x ∈ ws)) ∧
    IsSparse A (PolyBound.const 1) ∧
    InPPoly A ∧
    (∀ f : Word → Word, InFPDirectPlusNPRel A f →
      ∀ qB : PolyBound, ¬ FindsCircuitsFor f A qB) := by
  set A := oneSparseDiagOracle
  have h1Sp : ∀ n : Nat, ∃ ws : List Word, ws.length ≤ 1 ∧ (∀ w ∈ ws, w.length = n) ∧
      ∀ x : Word, x.length = n → (A x = true ↔ x ∈ ws) := by
    intro n
    by_cases hst : ∃ k : Nat, n = oneSparseStageLen k
    · obtain ⟨k, rfl⟩ := hst
      set sp := enumFinderSpec k
      set S := npOracle sp.verifier sp.witnessBound emptyOracle
      have hZero : ∀ u : Word, u.length = oneSparseStageLen k → oneSparseOracleUpTo k u = false :=
        fun u hu => oneSparseOracleUpTo_false_ge k u (by omega)
      have hSmall : (sp.machine.queries (joinOracle (oneSparseOracleUpTo k) S)
          (unary (oneSparseStageLen k))).length < 2 ^ oneSparseStageLen k :=
        lt_of_le_of_lt
          (le_trans (sp.machine.queries_le_cost _ _).1
            (by simpa using progCostBound_spec sp.machine _ (unary (oneSparseStageLen k))))
          (oneSparseStageLen_cost_lt k)
      have ⟨hLen, hCard, _⟩ := gw93_direct_single_stage_fooling (oneSparseOracleUpTo k) S
        (oneSparseStageLen k) sp.machine sp.circSizeBound hZero hSmall
      refine ⟨oneSparseStageSlice k, hCard, hLen, fun x hx => ?_⟩
      have hx_lt : x.length < oneSparseStageLen (k + 1) := by
        rw [hx]; exact oneSparseStageLen_strictMono (Nat.lt_succ_self k)
      dsimp only [A]
      rw [oneSparseDiagOracle_eq_upTo (k + 1) x hx_lt, oneSparseOracleUpTo_succ,
        sliceOracle_eq _ _ _ hx, decide_eq_true_iff]
    · push Not at hst
      refine ⟨[], Nat.zero_le 1, (fun _ h => by cases h), fun x hx => ?_⟩
      have hoff : ∀ k, x.length ≠ oneSparseStageLen k := fun k => by rw [hx]; exact hst k
      simp [A, oneSparseDiagOracle_false_off_stage x hoff]
  have hSp : IsSparse A (PolyBound.const 1) := by
    intro n
    obtain ⟨ws, hlen, hw, hmem⟩ := h1Sp n
    exact ⟨ws, le_trans hlen (PolyBound.le_const 1 n), hw, hmem⟩
  refine ⟨h1Sp, hSp, isSparse_inPPoly hSp, fun f hf qB hFinds => ?_⟩
  obtain ⟨S, ⟨V, wB, _, _, hS_spec⟩, ⟨M, _, hM_eval, _⟩⟩ := hf
  have hS_eq : S = npOracle V wB emptyOracle := eq_npOracle_of_spec hS_spec
  subst hS_eq
  obtain ⟨k, hk⟩ := enumFinderSpec_surj ⟨M, V, wB, qB⟩
  set n := oneSparseStageLen k
  set S₀ := npOracle V wB emptyOracle
  have hZero : ∀ u : Word, u.length = n → oneSparseOracleUpTo k u = false :=
    fun u hu => oneSparseOracleUpTo_false_ge k u (by omega)
  have hCost_lt : (progCostBound M).eval n < 2 ^ n := by
    have h := oneSparseStageLen_cost_lt k; rwa [hk] at h
  have hSmall : (M.queries (joinOracle (oneSparseOracleUpTo k) S₀) (unary n)).length < 2 ^ n :=
    lt_of_le_of_lt
      (le_trans (M.queries_le_cost _ _).1 (by simpa using progCostBound_spec M _ (unary n)))
      hCost_lt
  have ⟨_, _, hFool⟩ := gw93_direct_single_stage_fooling (oneSparseOracleUpTo k) S₀ n M qB
    hZero hSmall
  have hUpEq : oneSparseOracleUpTo (k + 1) =
      sliceOracle (oneSparseOracleUpTo k) n (directSingleStageSlice (oneSparseOracleUpTo k) S₀ n M qB) := by
    rw [oneSparseOracleUpTo_succ]; unfold oneSparseStageSlice; simp only [hk]; rfl
  have hCost_next : (progCostBound M).eval n < oneSparseStageLen (k + 1) := by
    have h := oneSparseStageLen_succ_gt_cost k; rwa [hk] at h
  have hJoin_agree : ∀ q ∈ M.queries (joinOracle (oneSparseOracleUpTo (k + 1)) S₀) (unary n),
      joinOracle (oneSparseOracleUpTo (k + 1)) S₀ q = joinOracle A S₀ q := by
    intro q hq
    have hq_le : q.length ≤ (progCostBound M).eval n :=
      le_trans ((M.queries_le_cost _ (unary n)).2 q hq)
        (by simpa using progCostBound_spec M _ (unary n))
    cases q with
    | nil => rfl
    | cons b u =>
      cases b with
      | true => rfl
      | false =>
        simp only [joinOracle_left]
        have hu_lt : u.length < oneSparseStageLen (k + 1) := by
          simp only [List.length_cons] at hq_le; omega
        exact (oneSparseDiagOracle_eq_upTo (k + 1) u hu_lt).symm
  have hM_congr := (M.congr_queries (joinOracle (oneSparseOracleUpTo (k + 1)) S₀)
    (joinOracle A S₀) (unary n) hJoin_agree).1
  obtain ⟨C, hdec, _, _, hC⟩ := hFinds n
  rw [← hM_eval (unary n), ← hM_congr, hUpEq] at hdec
  refine hFool ⟨C, hdec, fun x hx => ?_⟩
  have hx_lt : x.length < oneSparseStageLen (k + 1) := by
    rw [hx]; exact oneSparseStageLen_strictMono (Nat.lt_succ_self k)
  rw [hC x hx]
  dsimp only [A]
  rw [oneSparseDiagOracle_eq_upTo (k + 1) x hx_lt, hUpEq]

/-! ## Section 2: Adaptive Query-Tree Pruning, Leaf Counting, and the `ω(log n)` Lower Bound -/

/-- Prunes a `QueryTree` at query depth `k`, replacing deeper branches by an empty dummy leaf. -/
def QueryTree.prune : Nat → QueryTree → QueryTree
  | _, .leaf out => .leaf out
  | 0, .branch _ _ _ => .leaf []
  | k + 1, .branch q onFalse onTrue => .branch q (onFalse.prune k) (onTrue.prune k)

/-- Collects all terminal leaf outputs of a `QueryTree`. -/
def QueryTree.leaves : QueryTree → List Word
  | .leaf out => [out]
  | .branch _ onFalse onTrue => onFalse.leaves ++ onTrue.leaves

/-- Pruning at depth `k` preserves evaluation on every oracle making at most `k` queries. -/
theorem QueryTree.eval_prune_eq (O : Oracle) :
    ∀ (k : Nat) (T : QueryTree), (T.queries O).length ≤ k → (T.prune k).eval O = T.eval O
  | _, .leaf _, _ => by simp [QueryTree.prune]
  | 0, .branch _ _ _, hq => by simp [QueryTree.queries] at hq
  | k + 1, .branch q onFalse onTrue, hq => by
    simp only [QueryTree.queries, List.length_cons] at hq
    simp only [QueryTree.prune, QueryTree.eval]
    cases hOq : O q with
    | true =>
      simp only [hOq, ↓reduceIte] at hq ⊢
      exact QueryTree.eval_prune_eq O k onTrue (by omega)
    | false =>
      simp only [hOq, Bool.false_eq_true, ↓reduceIte] at hq ⊢
      exact QueryTree.eval_prune_eq O k onFalse (by omega)

/-- Every evaluation `T.eval O` appears among `T.leaves`. -/
theorem QueryTree.eval_mem_leaves (O : Oracle) (T : QueryTree) : T.eval O ∈ T.leaves := by
  induction T with
  | leaf out => simp [QueryTree.eval, QueryTree.leaves]
  | branch q onFalse onTrue ihF ihT =>
    simp only [QueryTree.eval, QueryTree.leaves, List.mem_append]
    cases O q
    · exact Or.inl ihF
    · exact Or.inr ihT

/-- A `QueryTree` pruned to depth `k` has at most `2 ^ k` leaves. -/
theorem QueryTree.leaves_prune_length_le :
    ∀ (k : Nat) (T : QueryTree), (T.prune k).leaves.length ≤ 2 ^ k
  | k, .leaf _ => by
    simp only [QueryTree.prune, QueryTree.leaves, List.length_singleton]
    exact Nat.one_le_two_pow
  | 0, .branch _ _ _ => by simp [QueryTree.prune, QueryTree.leaves]
  | k + 1, .branch _ onFalse onTrue => by
    simp only [QueryTree.prune, QueryTree.leaves, List.length_append, Nat.pow_succ]
    have hF := QueryTree.leaves_prune_length_le k onFalse
    have hT := QueryTree.leaves_prune_length_le k onTrue
    omega

/-- **Adaptive Query-Count Output Pigeonhole (`gw93_bounded_query_output_bound`):**
Any `OracleProg` `M` issuing at most `k` adaptive queries on input `w` across all oracles can
produce at most `2 ^ k` distinct output words as the oracle varies arbitrarily. -/
theorem gw93_bounded_query_output_bound (M : OracleProg) (w : Word) (k : Nat)
    (hQ : ∀ O : Oracle, (M.queries O w).length ≤ k) :
    ∃ outs : List Word, outs.length ≤ 2 ^ k ∧ ∀ O : Oracle, M.eval O w ∈ outs := by
  refine ⟨((M.toTree w).prune k).leaves, QueryTree.leaves_prune_length_le k (M.toTree w), fun O => ?_⟩
  have hspec := M.toTree_spec O w
  have hpr : ((M.toTree w).prune k).eval O = M.eval O w := by
    rw [QueryTree.eval_prune_eq O k (M.toTree w) (by rw [hspec.2]; exact hQ O), hspec.1]
  rw [← hpr]
  exact QueryTree.eval_mem_leaves O ((M.toTree w).prune k)

/-- The singleton (`1`-sparse) oracle accepting only the word `w`. -/
def singletonOracle (w : Word) : Oracle := fun x => decide (x = w)

/-- Every `singletonOracle w` is `1`-sparse (`IsSparse (singletonOracle w) (PolyBound.const 1)`). -/
theorem singletonOracle_isSparse (w : Word) :
    IsSparse (singletonOracle w) (PolyBound.const 1) := by
  intro n
  by_cases h : w.length = n
  · refine ⟨[w], by simpa using PolyBound.le_const 1 n,
      (fun u hu => by simp only [List.mem_singleton] at hu; rw [hu, h]),
      fun x _ => by simp [singletonOracle]⟩
  · refine ⟨[], Nat.zero_le _, (fun _ hmem => by cases hmem), fun x hx => ?_⟩
    have hne : x ≠ w := fun heq => h (heq ▸ hx)
    simp [singletonOracle, hne]

/-- Every `singletonOracle w` belongs to `InPPoly` with linear-size circuits. -/
theorem singletonOracle_inPPoly (w : Word) : InPPoly (singletonOracle w) :=
  isSparse_inPPoly (singletonOracle_isSparse w)

/-- Pigeonhole helper on finite lists: if `dom` is duplicate-free and `cod.length < dom.length`,
any function mapping `dom` into `cod` collides on two distinct elements of `dom`. -/
theorem exists_collision_of_maps_into_shorter {α β : Type} [DecidableEq β]
    (dom : List α) (cod : List β) (f : α → β)
    (hnodup : dom.Nodup) (hmaps : ∀ x ∈ dom, f x ∈ cod) (hlt : cod.length < dom.length) :
    ∃ x ∈ dom, ∃ y ∈ dom, x ≠ y ∧ f x = f y := by
  classical
  by_contra hno
  push Not at hno
  have hinj : Set.InjOn f {x | x ∈ dom.toFinset} := by
    intro x hx y hy hxy
    by_contra hne
    exact hno x (List.mem_toFinset.1 hx) y (List.mem_toFinset.1 hy) hne hxy
  have hsub : dom.toFinset.image f ⊆ cod.toFinset := by
    intro b hb
    rcases Finset.mem_image.1 hb with ⟨a, ha, rfl⟩
    exact List.mem_toFinset.2 (hmaps a (List.mem_toFinset.1 ha))
  have hcard_img : (dom.toFinset.image f).card = dom.length := by
    rw [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hnodup]
  have hcard_le : dom.length ≤ cod.length :=
    calc dom.length = (dom.toFinset.image f).card := hcard_img.symm
      _ ≤ cod.toFinset.card := Finset.card_le_card hsub
      _ ≤ cod.length := List.toFinset_card_le cod
  omega

/-- **Exact `n`-Query Lower Bound for `1`-Sparse `InPPoly` Circuit Finding
(`gw93_exact_n_queries_lower_bound_singletons`):**
For every input length `n`, every query budget `k < n`, every target circuit size `s`, every
`OracleProg` `M` making at most `k` adaptive queries on `unary n` across all oracles, and EVERY
assignment `oracleOf : Word → Oracle` of an arbitrary per-set oracle (including any `Σ₂^{P, A}`
oracle!) to each singleton set `singletonOracle w`, there exists `w ∈ {0, 1}^n` on which
`M.eval (oracleOf w) (unary n)` fails to decode to a size-`s` circuit deciding `singletonOracle w`! -/
theorem gw93_exact_n_queries_lower_bound_singletons (n k s : Nat) (hkn : k < n)
    (M : OracleProg) (hQ : ∀ O : Oracle, (M.queries O (unary n)).length ≤ k)
    (oracleOf : Word → Oracle) :
    ∃ w : Word, w.length = n ∧
      ¬ ∃ C : Circuit,
        decodeCircuit n s (M.eval (oracleOf w) (unary n)) = some C ∧
        ∀ x : Word, x.length = n → C.eval x = singletonOracle w x := by
  obtain ⟨outs, houts_len, houts_mem⟩ := gw93_bounded_query_output_bound M (unary n) k hQ
  have hpow : 2 ^ k < 2 ^ n := Nat.pow_lt_pow_right (by omega) hkn
  have hlt : outs.length < (allWordsOfLen n).length := by
    rw [allWordsOfLen_length]; omega
  obtain ⟨w₁, hw₁, w₂, hw₂, hne, heq⟩ := exists_collision_of_maps_into_shorter
    (allWordsOfLen n) outs (fun w => M.eval (oracleOf w) (unary n))
    (allWordsOfLen_nodup n) (fun w _ => houts_mem (oracleOf w)) hlt
  have hlen₁ : w₁.length = n := allWordsOfLen_mem_len n w₁ hw₁
  have hlen₂ : w₂.length = n := allWordsOfLen_mem_len n w₂ hw₂
  by_contra hall
  push Not at hall
  obtain ⟨C₁, hdec₁, hC₁⟩ := hall w₁ hlen₁
  obtain ⟨C₂, hdec₂, hC₂⟩ := hall w₂ hlen₂
  rw [heq, hdec₂] at hdec₁
  injection hdec₁ with hCEq; subst hCEq
  have h1 := hC₁ w₁ hlen₁
  have h2 := hC₂ w₁ hlen₁
  rw [h1] at h2
  simp [singletonOracle, hne] at h2

/-- Arithmetic growth lemma: for every constant `c`, eventually `c * Nat.log 2 n < n`. -/
theorem exists_const_mul_log_lt (c : Nat) : ∃ N : Nat, ∀ n : Nat, N ≤ n → c * Nat.log 2 n < n := by
  obtain ⟨Q, hQ⟩ := exists_linear_lt_two_pow c
  refine ⟨2 ^ (Q + 1), fun n hn => ?_⟩
  set l := Nat.log 2 n
  have hl_ge : Q + 1 ≤ l := by
    have h1 := Nat.log_mono_right (b := 2) hn
    rw [Nat.log_pow (by omega : 1 < 2)] at h1
    exact h1
  have hpow_le : 2 ^ l ≤ n := Nat.pow_log_le_self 2 (by
    have : 0 < 2 ^ (Q + 1) := Nat.two_pow_pos (Q + 1)
    omega)
  have hlt : c * (l + 1) < 2 ^ l := hQ l (by omega)
  have hc_le : c * l ≤ c * (l + 1) := Nat.mul_le_mul_left c (Nat.le_succ l)
  omega

/-- **Flagship `ω(log n)` Adaptive Query Lower Bound (`gw93_log_query_sigma2_insufficient`):**
For EVERY constant `c : Nat`, there exists `N` such that for EVERY `n ≥ N`, EVERY `OracleProg` `M`
making at most `c * Nat.log 2 n` adaptive queries on `unary n`, EVERY target circuit size `s`, and
EVERY family of per-set `Σ₂^{P, A}` oracles (indeed any oracle assignment `oracleOf w`), there is
a `1`-sparse `InPPoly` set `A = singletonOracle w` (`w.length = n`) for which `M` fails to output
a valid size-`s` circuit deciding `A` on `{0, 1}^n`. -/
theorem gw93_log_query_sigma2_insufficient (c : Nat) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n →
      ∀ (M : OracleProg) (s : Nat),
        (∀ O : Oracle, (M.queries O (unary n)).length ≤ c * Nat.log 2 n) →
        ∀ (oracleOf : Word → Oracle),
          (∀ w : Word, InSigma2Rel (singletonOracle w) (oracleOf w)) →
          ∃ w : Word, w.length = n ∧ IsSparse (singletonOracle w) (PolyBound.const 1) ∧
            InPPoly (singletonOracle w) ∧
            ¬ ∃ C : Circuit,
              decodeCircuit n s (M.eval (oracleOf w) (unary n)) = some C ∧
              ∀ x : Word, x.length = n → C.eval x = singletonOracle w x := by
  obtain ⟨N, hN⟩ := exists_const_mul_log_lt c
  refine ⟨N, fun n hn M s hQ oracleOf _ => ?_⟩
  obtain ⟨w, hlen, hfail⟩ :=
    gw93_exact_n_queries_lower_bound_singletons n (c * Nat.log 2 n) s (hN n hn) M hQ oracleOf
  exact ⟨w, hlen, singletonOracle_isSparse w, singletonOracle_inPPoly w, hfail⟩

/-- **Sharpness of the `n`-Query Lower Bound (`gw93_n_plus_one_queries_suffice_singletons`):**
Conversely, for EVERY `1`-sparse oracle `A` (`|A^{=n}| ≤ 1`), a concrete `OracleProg` querying an
`NP^A` prefix oracle makes at most `n + 1` adaptive queries on `unary n` and recovers a well-formed
circuit of size `≤ 3 * n + 2` deciding `A` on `{0, 1}^n`. -/
theorem gw93_n_plus_one_queries_suffice_singletons (A : Oracle)
    (h1Sp : ∀ n : Nat, ∃ ws : List Word, ws.length ≤ 1 ∧ (∀ w ∈ ws, w.length = n) ∧
      ∀ x : Word, x.length = n → (A x = true ↔ x ∈ ws)) :
    ∃ O_np : Oracle, InNPRel A O_np ∧
      ∃ M : OracleProg,
        (∀ n : Nat, (M.queries O_np (unary n)).length ≤ n + 1) ∧
        FindsCircuitsFor (M.eval O_np) A (PolyBound.linear 4) := by
  classical
  let O_np : Oracle := fun q =>
    let n := (fstWord q).length
    let pref := sndWord q
    decide (∃ ext : Word, (pref ++ ext).length = n ∧ A (pref ++ ext) = true)
  let V : OracleProg :=
    let uP := OracleProg.fst
    let prefP := OracleProg.snd
    let candP := OracleProg.app (OracleProg.comp prefP .fst) .snd
    .ite (.lenEq candP (OracleProg.comp uP .fst)) (.query candP) (.const [false])
  have hO_np : InNPRel A O_np := by
    obtain ⟨tV, htV⟩ := V.exists_poly_cost_pair2
    refine ⟨V, PolyBound.linear 1, tV, htV A, fun q => ?_⟩
    dsimp only [O_np]; rw [decide_eq_true_iff]
    set n := (fstWord q).length; set pref := sndWord q
    have hVacc : ∀ ext : Word,
        V.accepts A (pairWord q ext) = true ↔ (pref ++ ext).length = n ∧ A (pref ++ ext) = true := by
      intro ext
      dsimp only [V]
      simp only [OracleProg.accepts, OracleProg.eval, PrimOp.eval, fstWord_pairWord,
        sndWord_pairWord, wordToBool_singleton]
      change wordToBool (if decide ((pref ++ ext).length = n) then [A (pref ++ ext)] else [false]) = true ↔ _
      by_cases h1 : (pref ++ ext).length = n
      · simp [h1]
      · simp only [h1, decide_false, ↓reduceIte, wordToBool_singleton, Bool.false_eq_true,
          false_iff, not_and]
        intro h; cases h
    constructor
    · rintro ⟨ext, hlen, hA⟩
      have hext_le : ext.length ≤ (PolyBound.linear 1).eval q.length :=
        le_trans (le_trans (by simp at hlen; omega : ext.length ≤ n) (fstWord_length_le q))
          (PolyBound.le_linear q.length)
      exact ⟨ext, hext_le, (hVacc ext).2 ⟨hlen, hA⟩⟩
    · rintro ⟨ext, _, hacc⟩
      exact ⟨ext, (hVacc ext).1 hacc⟩
  let qB : PolyBound := PolyBound.linear 4
  let sizeP : OracleProg := .polyU qB .id
  let emptyEncP : OracleProg := .listCircEnc .id sizeP (.const [])
  let singEncP : OracleProg :=
    .listCircEnc .id sizeP (.pair (prefixSearchProg .id) (.const []))
  let M : OracleProg :=
    .ite (.query (.pair .id (.const []))) singEncP emptyEncP
  refine ⟨O_np, hO_np, M, fun n => ?_, fun n => ?_⟩
  · -- Query count bound: 1 emptiness query + at most `n` prefix-search queries = `n + 1`.
    have hq_empty : emptyEncP.queries O_np (unary n) = [] := rfl
    have hq_pref : (prefixSearchProg .id).queries O_np (unary n) =
        iterQueries (prefixStepProg.eval O_np) (prefixStepProg.queries O_np) (unary n) n n [] := by
      dsimp only [prefixSearchProg]
      simp only [OracleProg.queries, OracleProg.eval, PrimOp.eval, unary_length, List.nil_append]
    have hq_pref_len : ((prefixSearchProg .id).queries O_np (unary n)).length = n := by
      rw [hq_pref]
      exact iterQueries_prefixStep_length O_np (unary n) n n []
    dsimp only [M]
    simp only [OracleProg.queries, OracleProg.eval, PrimOp.eval, List.nil_append,
      wordToBool_singleton]
    by_cases hq0 : O_np (pairWord (unary n) []) = true
    · simp only [hq0, ↓reduceIte]
      have hsing_q : singEncP.queries O_np (unary n) = (prefixSearchProg .id).queries O_np (unary n) := by
        dsimp only [singEncP, sizeP]
        simp [OracleProg.queries]
      rw [hsing_q]
      simp only [List.length_append, List.length_singleton, hq_pref_len]
      omega
    · have hfalse : O_np (pairWord (unary n) []) = false := Bool.eq_false_iff.2 hq0
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, hq_empty, List.append_nil, List.length_singleton]
      omega
  · -- Circuit correctness at length `n`.
    obtain ⟨ws, hws_len, hws_wlen, hws_mem⟩ := h1Sp n
    set s := qB.eval n
    have hs_ge : 3 * n + 3 ≤ s := by
      simp only [s, qB, PolyBound.linear, PolyBound.eval, Nat.pow_one]; omega
    have hEmpty_iff : O_np (pairWord (unary n) []) = true ↔ ∃ w : Word, w.length = n ∧ A w = true := by
      dsimp only [O_np]
      simp only [fstWord_pairWord, sndWord_pairWord, unary_length, List.nil_append,
        decide_eq_true_iff]
    cases hEx : O_np (pairWord (unary n) []) with
    | false =>
      have hnone : ∀ x : Word, x.length = n → A x = false := by
        intro x hx
        cases hAx : A x with
        | false => rfl
        | true =>
          have ht := hEmpty_iff.2 ⟨x, hx, hAx⟩
          rw [hEx] at ht; cases ht
      have hMeval : M.eval O_np (unary n) = encodeCircuit n s (listCircuit n []) := by
        dsimp only [M, emptyEncP, sizeP]
        simp only [OracleProg.eval, PrimOp.eval, fstWord_pairWord, sndWord_pairWord,
          unary_length, wordToBool_singleton, hEx, Bool.false_eq_true, ↓reduceIte,
          encodeListCircuitWord]
        rfl
      have ⟨hwf, hsz, hev⟩ := listCircuit_spec n [] (fun _ h => by cases h)
      have hsz_le : (listCircuit n []).size ≤ s := by
        simp only [List.length_nil, zero_mul] at hsz; omega
      refine ⟨(listCircuit n []).padTo s, ?_, hwf.padTo s,
        by rw [(listCircuit n []).size_padTo s hsz_le], fun x hx => ?_⟩
      · rw [hMeval]; exact decodeCircuit_encodeCircuit n s (listCircuit n []) hwf hsz_le
      · rw [(listCircuit n []).eval_padTo s x hwf.1, hnone x hx]
        cases hc : (listCircuit n []).eval x with
        | false => rfl
        | true => have := (hev x hx).1 hc; cases this
    | true =>
      obtain ⟨w₀, hw₀_len, hw₀_A⟩ := hEmpty_iff.1 hEx
      let P : Word → Prop := fun w => w.length = n ∧ A w = true
      have hO_eq : ∀ pref : Word, pref.length ≤ n →
          (O_np (pairWord (unary n) pref) = true ↔
            ∃ ext : Word, ext.length = n - pref.length ∧ P (pref ++ ext)) := by
        intro pref hpref
        dsimp only [O_np, P]
        simp only [fstWord_pairWord, sndWord_pairWord, unary_length, decide_eq_true_iff]
        constructor
        · rintro ⟨ext, hlen, hA⟩
          exact ⟨ext, by simp at hlen; omega, hlen, hA⟩
        · rintro ⟨ext, _, hlen, hA⟩
          exact ⟨ext, hlen, hA⟩
      have hPref_eval : (prefixSearchProg .id).eval O_np (unary n) =
          prefixSearchRec O_np (unary n) n [] := by
        dsimp only [prefixSearchProg]
        simp only [OracleProg.eval, PrimOp.eval, unary_length]
        exact iterEval_prefixStep O_np (unary n) n n [] (by simp)
      have hFound := prefixSearchRec_correct O_np (unary n) P n hO_eq n [] (by simp)
        ⟨w₀, hw₀_len, by simpa [P] using And.intro hw₀_len hw₀_A⟩
        (fun _ _ _ => by simp [bitsToNatMSB_replicate_false])
      set wFound := prefixSearchRec O_np (unary n) n []
      have hwFound_len : wFound.length = n := hFound.1
      have hwFound_A : A wFound = true := hFound.2.1.2
      have hUnique : ∀ x : Word, x.length = n → (A x = true ↔ x = wFound) := by
        intro x hx
        constructor
        · intro hAx
          have hx_ws : x ∈ ws := (hws_mem x hx).1 hAx
          have hw_ws : wFound ∈ ws := (hws_mem wFound hwFound_len).1 hwFound_A
          cases ws with
          | nil => cases hx_ws
          | cons a rest =>
            cases rest with
            | nil =>
              simp only [List.mem_singleton] at hx_ws hw_ws
              rw [hx_ws, hw_ws]
            | cons b rest' =>
              simp only [List.length_cons] at hws_len; omega
        · rintro rfl; exact hwFound_A
      have hDecSing : decodeWordList (pairWord wFound []) = [wFound] := by
        have h := decodeWordList_encodeWordList [wFound]
        simpa [encodeWordList] using h
      have hMeval : M.eval O_np (unary n) = encodeCircuit n s (listCircuit n [wFound]) := by
        dsimp only [M, singEncP, sizeP]
        simp only [OracleProg.eval, PrimOp.eval, fstWord_pairWord, sndWord_pairWord,
          unary_length, wordToBool_singleton, hEx, ↓reduceIte, hPref_eval]
        dsimp only [encodeListCircuitWord]
        rw [hDecSing]
        simp [hwFound_len, s]
      have ⟨hwf, hsz, hev⟩ := listCircuit_spec n [wFound]
        (fun u hu => by simp only [List.mem_singleton] at hu; rw [hu, hwFound_len])
      have hsz_le : (listCircuit n [wFound]).size ≤ s := by
        simp only [List.length_singleton, one_mul] at hsz; omega
      refine ⟨(listCircuit n [wFound]).padTo s, ?_, hwf.padTo s,
        by rw [(listCircuit n [wFound]).size_padTo s hsz_le], fun x hx => ?_⟩
      · rw [hMeval]; exact decodeCircuit_encodeCircuit n s (listCircuit n [wFound]) hwf hsz_le
      · rw [(listCircuit n [wFound]).eval_padTo s x hwf.1]
        cases hAx : A x with
        | true =>
          have hxw : x = wFound := (hUnique x hx).1 hAx
          exact (hev x hx).2 (by simp [hxw])
        | false =>
          cases hc : (listCircuit n [wFound]).eval x with
          | false => rfl
          | true =>
            have hmem := (hev x hx).1 hc
            simp only [List.mem_singleton] at hmem
            have := (hUnique x hx).2 hmem
            rw [hAx] at this; cases this

/-! ## Section 3: Master Optimality Synthesis Theorem -/

/-- **Master Optimality Theorem (`gw93_sigma2_optimal_for_ppoly_descriptions`):**
Combines the complete Gavaldà–Watanabe (1993) small-description characterization:
1. **Universal `FP^{Σ₂^{P, A}}` upper bound:** every `A ∈ InPPoly` admits lexicographically minimal
   polynomial-size circuits computable in `FP^{Σ₂^{P, A}}`.
2. **Extended Low Hierarchy Level 3:** every `A ∈ InPPoly` satisfies `Σ₃^{P, A} ⊆ Σ₂^{P, A ⊕ S}` for
   some unrelativized `S ∈ NP`.
3. **Sparse `FP^{NP^A}` upper bound:** every polynomially sparse set admits polynomial-size circuits
   computable in `FP^{NP^A}`.
4. **Downward self-reducible unrelativized `FP^{Σ₂^P}` upper bound:** every downward self-reducible
   `A ∈ InPPoly` admits polynomial-size circuits computable in `FP^{Σ₂^P}` with zero `A`-queries.
5. **Unconditional `1`-sparse `InPPoly` lower bound against `FP^{A ⊕ NP}`:** `oneSparseDiagOracle`
   is `1`-sparse (`InPPoly`) yet defeats every `FP^{A ⊕ NP}` circuit finder.
6. **Fixed-budget sparse `InPPoly` lower bound against `FP^{NP^A}`:** for every polynomial query
   budget `B`, `budgetDiagOracle B` is `(B² + 1)`-sparse (`InPPoly`) yet defeats every budget-`B`
   `FP^{NP^A}` circuit finder.
7. **Global unbounded `FP^{NP^A}` lower bound:** `diagOracle` is quasi-polynomially sparse yet
   defeats every `FP^{NP^A}` circuit finder of arbitrary polynomial degree.
8. **Unconditional `ω(log n)` query lower bound:** for every `c`, `c * Nat.log 2 n` adaptive
   `Σ₂^{P, A}` queries are strictly insufficient for `1`-sparse `InPPoly` sets at large `n`. -/
theorem gw93_sigma2_optimal_for_ppoly_descriptions :
    (∀ A : Oracle, InPPoly A →
      ∃ f : Word → Word, ∃ p : PolyBound, InFPSigma2Rel A f ∧ FindsMinLexCircuitsFor f A p) ∧
    (∀ A : Oracle, InPPoly A → ∀ L : Oracle, InSigma3Rel A L →
      ∃ S : Oracle, InNPRel emptyOracle S ∧ InSigma2Rel (joinOracle A S) L) ∧
    (∀ A : Oracle, ∀ p : PolyBound, IsSparse A p →
      ∃ f : Word → Word, ∃ q : PolyBound, InFPSigma1Rel A f ∧ FindsCircuitsFor f A q) ∧
    (∀ A : Oracle, InPPoly A → IsDownwardSelfReducible A →
      ∃ f : Word → Word, ∃ p : PolyBound, InFPSigma2Rel emptyOracle f ∧ FindsCircuitsFor f A p) ∧
    (∃ A : Oracle, IsSparse A (PolyBound.const 1) ∧ InPPoly A ∧
      ∀ f : Word → Word, InFPDirectPlusNPRel A f → ∀ qB : PolyBound, ¬ FindsCircuitsFor f A qB) ∧
    (∀ B : PolyBound, ∃ A : Oracle, IsSparse A ((B.mul B).add (PolyBound.const 1)) ∧ InPPoly A ∧
      ∀ M V : OracleProg, ∀ wB qB : PolyBound, WithinNPBudget B M V wB →
        ¬ FindsCircuitsFor (M.eval (npOracle V wB A)) A qB) ∧
    (∃ A : Oracle,
      (∀ n : Nat, ∃ ws : List Word, ws.length ≤ n ^ (Nat.log 2 n + 1) ∧ (∀ w ∈ ws, w.length = n) ∧
        ∀ x : Word, x.length = n → (A x = true ↔ x ∈ ws)) ∧
      (∀ f : Word → Word, InFPSigma1Rel A f → ∀ qB : PolyBound, ¬ FindsCircuitsFor f A qB)) ∧
    (∀ c : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n →
      ∀ (M : OracleProg) (s : Nat),
        (∀ O : Oracle, (M.queries O (unary n)).length ≤ c * Nat.log 2 n) →
        ∀ (oracleOf : Word → Oracle),
          (∀ w : Word, InSigma2Rel (singletonOracle w) (oracleOf w)) →
          ∃ w : Word, w.length = n ∧
            ¬ ∃ C : Circuit,
              decodeCircuit n s (M.eval (oracleOf w) (unary n)) = some C ∧
              ∀ x : Word, x.length = n → C.eval x = singletonOracle w x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A ⟨p, hp⟩
    obtain ⟨f, hfp, hmin⟩ := gw93_sigma2_oracle_finds_circuits_for_ppoly A p hp
    exact ⟨f, p, hfp, hmin⟩
  · exact fun A hA L hL => gw93_ppoly_in_el3 A hA L hL
  · exact fun A p hs => gw93_sparse_np_oracle_finds_circuits A p hs
  · intro A ⟨p, hp⟩ hdsr
    obtain ⟨f, hfp, hfind⟩ := gw93_self_reducible_unrelativized_sigma2_finds_circuits A p hp hdsr
    exact ⟨f, p, hfp, hfind⟩
  · have ⟨_, hSp, hP, hNo⟩ := gw93_exists_1sparse_ppoly_not_fp_a_plus_np_findable
    exact ⟨oneSparseDiagOracle, hSp, hP, hNo⟩
  · intro B
    have ⟨hSp, hP, hNo⟩ := gw93_exists_sparse_ppoly_fooling_budget B
    exact ⟨budgetDiagOracle B, hSp, hP, hNo⟩
  · exact ⟨diagOracle, gw93_exists_quasipoly_sparse_not_fp_np_findable⟩
  · intro c
    obtain ⟨N, hN⟩ := gw93_log_query_sigma2_insufficient c
    refine ⟨N, fun n hn M s hQ oracleOf hSig => ?_⟩
    obtain ⟨w, hw, _, _, hfail⟩ := hN n hn M s hQ oracleOf hSig
    exact ⟨w, hw, hfail⟩

/-! ## Section 4: Sharpness Contrasts and Executable `decide` Witnesses -/

/-- Oracle deciding membership in a fixed finite list `ws : List Word`. -/
def finiteListOracle (ws : List Word) : Oracle := fun x => decide (x ∈ ws)

/-- **Sharpness Contrast 1 (Zero-Query `FP` Upper Bound for Every Finite Language):**
For every finite language `finiteListOracle ws`, there exists a polynomial-time `OracleProg` making
ZERO oracle queries that outputs valid polynomial-size circuits for `finiteListOracle ws` at every
input length `n`. This shows non-uniform oracle variation is essential for both the `Δ₂^{P, A}` and
`ω(log n)`-query lower bounds. -/
theorem gw93_finite_language_zero_query_fp (ws : List Word) :
    ∃ M : OracleProg, ∃ q : PolyBound,
      InFPRel emptyOracle (M.eval emptyOracle) ∧
      (∀ n : Nat, (M.queries emptyOracle (unary n)).length = 0) ∧
      FindsCircuitsFor (M.eval emptyOracle) (finiteListOracle ws) q := by
  let q : PolyBound := (PolyBound.const ws.length).mul (PolyBound.linear 5) |>.add (PolyBound.const 2)
  let M : OracleProg := .listCircEnc .id (.polyU q .id) (.const (encodeWordList ws))
  obtain ⟨tM, htM⟩ := M.exists_poly_cost
  refine ⟨M, q, ⟨M, tM, fun _ => rfl, htM emptyOracle⟩, fun n => rfl, fun n => ?_⟩
  set ws_n := ws.filter (fun w => w.length == n)
  have hws_len : ws_n.length ≤ ws.length := List.length_filter_le _ _
  have hws_wlen : ∀ u ∈ ws_n, u.length = n := fun u hu => by simpa using (List.mem_filter.1 hu).2
  have ⟨hwf, hsz, hev⟩ := listCircuit_spec n ws_n hws_wlen
  have hsz_le : (listCircuit n ws_n).size ≤ q.eval n := by
    have hc := PolyBound.le_const ws.length n
    have hlin : 3 * n + 2 ≤ (PolyBound.linear 5).eval n := by
      simp [PolyBound.linear, PolyBound.eval]; omega
    have hmul1 := Nat.mul_le_mul (le_trans hws_len hc) hlin
    have hmul2 := PolyBound.mul_le (PolyBound.const ws.length) (PolyBound.linear 5) n
    have hadd := PolyBound.add_le ((PolyBound.const ws.length).mul (PolyBound.linear 5))
      (PolyBound.const 2) n
    have hc2 := PolyBound.le_const 2 n
    dsimp only [q]; omega
  have hMeval : M.eval emptyOracle (unary n) = encodeCircuit n (q.eval n) (listCircuit n ws_n) := by
    dsimp only [M]
    simp only [OracleProg.eval, PrimOp.eval, fstWord_pairWord, sndWord_pairWord, unary_length]
    dsimp only [encodeListCircuitWord]
    rw [decodeWordList_encodeWordList]
  refine ⟨(listCircuit n ws_n).padTo (q.eval n), ?_, hwf.padTo (q.eval n),
    by rw [(listCircuit n ws_n).size_padTo (q.eval n) hsz_le], fun x hx => ?_⟩
  · rw [hMeval]; exact decodeCircuit_encodeCircuit n (q.eval n) (listCircuit n ws_n) hwf hsz_le
  · rw [(listCircuit n ws_n).eval_padTo (q.eval n) x hwf.1]
    cases hAx : finiteListOracle ws x with
    | true =>
      have hx_in : x ∈ ws := of_decide_eq_true hAx
      exact (hev x hx).2 (List.mem_filter.2 ⟨hx_in, by simp [hx]⟩)
    | false =>
      cases hc : (listCircuit n ws_n).eval x with
      | false => rfl
      | true =>
        have hmem := (List.mem_filter.1 ((hev x hx).1 hc)).1
        simp [finiteListOracle, hmem] at hAx

/-- **Sharpness Contrast 2 (Exact Density Threshold `|F| < 2^n` vs `|F| = 2^n` at `n = 2`):**
At `n = 2` (`2 ^ 2 = 4`), a frozen set `F` of size `4 = 2 ^ 2` exhausts `{0, 1}^2` (leaving no
unlocked string `w*`), whereas a frozen set of size `3 = 2 ^ 2 - 1` strictly leaves an unlocked
string `w* = [true, true]`. -/
theorem gw93_density_threshold_n2_exact :
    let F_full := allWordsOfLen 2
    let F_sub : List Word := [[false, false], [false, true], [true, false]]
    F_full.length = 2 ^ 2 ∧
    (∀ w ∈ allWordsOfLen 2, w ∈ F_full) ∧
    F_sub.length = 2 ^ 2 - 1 ∧
    ([true, true] : Word).length = 2 ∧
    ([true, true] : Word) ∉ F_sub := by
  decide

/-- Concrete `n = 3` (`8`-word slice) adaptive decision tree used in the executable locking witness. -/
def witnessTreeN3 : QueryTree :=
  .branch [false, false, false]
    (.branch [false, true, false]
      (.leaf [false, false, false])
      (.leaf [false, true, false]))
    (.branch [true, false, true]
      (.leaf [true, false, false])
      (.leaf [true, true, true]))

/-- Concrete `n = 3` sparse lookup circuit for the 2-element slice `{[false, true, true], [true, false, false]}`. -/
def witnessSliceN3 : List Word := [[false, true, true], [true, false, false]]

/-- **Executable `decide` Witness 1 (Concrete `n = 3` Pruned-Tree Leaf Pigeonhole `2^2 = 4 < 8 = 2^3`):**
Verifies on `witnessTreeN3` that pruning to depth `k = 2` yields `4 = 2 ^ 2 < 8 = (allWordsOfLen 3).length`
leaves, and that `witnessTreeN3` evaluates identically on any two oracles agreeing on its frozen queries. -/
theorem gw93_decide_witness_n3_pruned_pigeonhole :
    (witnessTreeN3.prune 2).leaves.length = 4 ∧
    (witnessTreeN3.prune 2).leaves.length < (allWordsOfLen 3).length ∧
    witnessTreeN3.eval (sliceOracle emptyOracle 3 [[false, false, false], [true, false, true]]) =
      [true, true, true] ∧
    witnessTreeN3.eval (sliceOracle emptyOracle 3
      [[true, true, true], [false, false, false], [true, false, true]]) = [true, true, true] ∧
    ([true, true, true] : Word) ∉
      witnessTreeN3.queries (sliceOracle emptyOracle 3 [[false, false, false], [true, false, true]]) := by
  decide

/-- **Executable `decide` Witness 2 (Concrete `n = 3` Sparse Lookup Circuit Evaluation):**
Verifies by kernel reduction that `listCircuit 3 witnessSliceN3` has exact size `23 ≤ 25` and
matches `sliceOracle emptyOracle 3 witnessSliceN3` on every one of the `8` inputs in `allWordsOfLen 3`. -/
theorem gw93_decide_witness_n3_lookup_circuit :
    let C := listCircuit 3 witnessSliceN3
    C.size ≤ 25 ∧
    (allWordsOfLen 3).all (fun x =>
      C.eval x == sliceOracle emptyOracle 3 witnessSliceN3 x) = true := by
  decide

/-- **Executable `decide` Witness 3 (Concrete `n = 2` Canonical Circuit Codec Round-Trip):**
Verifies by kernel reduction that `eqCircuit 2 [true, false]` encodes cleanly under `encodeCircuit 2 7`,
passes `isValidCircuitEnc 2 7`, and evaluates identically to `singletonOracle [true, false]` across
all `4` inputs in `allWordsOfLen 2`. -/
theorem gw93_decide_witness_n2_codec_roundtrip :
    let C := eqCircuit 2 [true, false]
    let e := encodeCircuit 2 7 C
    C.size ≤ 7 ∧
    isValidCircuitEnc 2 7 e = true ∧
    (allWordsOfLen 2).all (fun x =>
      evalEncodedCircuit 2 7 e x == singletonOracle [true, false] x) = true := by
  decide

end PNP.GW93
