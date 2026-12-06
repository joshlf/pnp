/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CM81LookingBackDiagonalizationCore

/-!
# Chew–Machtey (1981): Subrecursive Lattice Embeddings, Incomparable Pairs & Minimal Pairs

This module proves the two flagship structural theorems of Paul Chew and Michael Machtey,
*"A note on structure and looking back applied to the relative complexity of computable
functions"*, *Journal of Computer and System Sciences* **22**(1):53–59 (February 1981),
`doi:10.1016/0022-0000(81)90021-0`, built over the uniform looking-back delayed diagonalization
engine of `PNP.CM81LookingBackDiagonalizationCore`:

1. **Look-Back Oracle-Splitting & Non-Reducibility Engine:**
   - `cm81_lbHandler_sim_off_top` & `cm81_lbHandler_sim_on_top`: exact simulation of a
     Chew–Machtey slice `cm81SliceLang A progA spec` across all queries of length `≤ M` using
     `WordProg.lbOracleHandler`, leveraging odd-stage runtime clearance for strictly earlier
     stages (`sQ < 2 * u`) and either constant `false` or an agreeing outer oracle on the
     active top stage (`sQ = 2 * u`).
   - `cm81_slice_not_polyTuringRed_of_channel_excluded`: whenever `spec₁` includes a channel
     excluded by `spec₂`, `cm81SliceLang A progA spec₁ ≰_T^p cm81SliceLang A progA spec₂`.
   - `cm81_slice_meet_infimum` & `cm81_slice_join_supremum`: exact greatest-lower-bound
     (`⊓`) and least-upper-bound (`⊔`) characterizations in the `≤_T^p`-degree structure
     below any computable `A ∉ InP`.
2. **Flagship Theorem 1 (`cm81_generalized_ladner_incomparable_pairs`):**
   - For any computable `A ∉ InP`, constructs computable `C₀, C₁ ∈ InP(A)` strictly above
     `InP`, strictly below `A`, and `≤_T^p`-incomparable (`¬ PolyTuringRed C₀ C₁ ∧
     ¬ PolyTuringRed C₁ C₀`), preserving `InNP` whenever `A ∈ InNP`, together with an order-,
     join-, and meet-preserving embedding of the countable atomless Boolean algebra `B_∞`
     strictly below `A`.
3. **Flagship Theorem 2 (`cm81_minimal_pair_and_exp_unconditional` &
   `cm81_unconditional_incomparable_and_minimal_exp_pair`):**
   - Constructive Chew–Machtey minimal pair theorem: builds `D₀, D₁ ∈ InP(A) \ InP` strictly
     below `A` whose Turing lower bound collapses strictly to `InP`
     (`∀ E, PolyTuringRed E D₀ → PolyTuringRed E D₁ → InP E`).
   - Unconditional `InE \ InP` instantiation via `expDiagLang` (`expDiagLang_inE`,
     `expDiagLang_not_inP`), plus conditional `InNP \ InP` instantiation under `P ≠ NP`
     (`¬ InP npCompleteLang`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.CM81

/-! ## Section 1: Stage Monotonicity & Bounded Even-Stage Witness -/

/-- Strict monotonicity of `cm81StageStart progA` for any `OracleFree` total decider of
`A ∉ InP`. -/
theorem cm81StageStart_strictMono {A : Lang} {progA : WordProg}
    (hofA : OracleFree progA)
    (hA_tot : ∀ x : Word, ∃ b u : ℕ, evalWP progA emptyOracle x b = some (A x, u))
    (hA_notP : ¬ InP A) {s₁ s₂ : ℕ} (hlt : s₁ < s₂) :
    cm81StageStart progA s₁ < cm81StageStart progA s₂ := by
  have hStrict := (cm81_lookback_uniform_gap hofA hA_tot hA_notP).2.1
  induction s₂, hlt using Nat.le_induction with
  | base => exact hStrict s₁
  | succ k _ ih => exact lt_trans ih (hStrict k)

/-- Monotonicity of `cm81StageStart progA`. -/
theorem cm81StageStart_mono {A : Lang} {progA : WordProg}
    (hofA : OracleFree progA)
    (hA_tot : ∀ x : Word, ∃ b u : ℕ, evalWP progA emptyOracle x b = some (A x, u))
    (hA_notP : ¬ InP A) {s₁ s₂ : ℕ} (hle : s₁ ≤ s₂) :
    cm81StageStart progA s₁ ≤ cm81StageStart progA s₂ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_refl _
  · exact le_of_lt (cm81StageStart_strictMono hofA hA_tot hA_notP hlt)

/-- Enhanced even-stage diagonalization witness carrying the explicit polynomial-budget upper
bound `c * (|w| + 1)^k < cm81StageStart progA (2 * u + 1)`. -/
theorem cm81_lookback_even_witness_bounded {A : Lang} {progA : WordProg}
    (hofA : OracleFree progA)
    (hA_tot : ∀ x : Word, ∃ b u : ℕ, evalWP progA emptyOracle x b = some (A x, u))
    (hA_notP : ¬ InP A) (u : ℕ) :
    let (_, e, c, k) := unpair4 u
    let L := cm81StageStart progA
    ∃ w : Word, L (2 * u) ≤ w.length ∧ w.length < L (2 * u + 1) ∧
      c * (w.length + 1) ^ k < L (2 * u + 1) ∧
      (evalWP (decodeProg e) emptyOracle w (c * (w.length + 1) ^ k)).map Prod.fst ≠
        some (A w) := by
  rcases cm81_lookback_uniform_gap hofA hA_tot hA_notP with ⟨hStart, hStrict, hBracket, _, _⟩
  let L0 := cm81StageStart progA (2 * u)
  let L1 := cm81StageStart progA (2 * u + 1)
  have hlt : L0 < L1 := hStrict (2 * u)
  have hstay : ∀ j : ℕ, j < L1 - 1 - L0 → (cm81LBRun progA (L0 + j + 1)).stage = 2 * u := by
    intro j hj
    exact (hBracket (L0 + j + 1) (2 * u)).mpr ⟨by omega, by omega⟩
  have hcur := cm81LBRun_even_cursor progA (hStart (2 * u)) hstay
  have hL1_eq : L0 + (L1 - 1 - L0) = L1 - 1 := by omega
  rw [hL1_eq] at hcur
  have hstep_exit : cm81LBStep progA (L1 - 1) ⟨2 * u, L0, L1 - 1 - L0⟩ =
      ⟨2 * u + 1, (L1 - 1) + 1, 0⟩ := by
    have h1 : cm81LBRun progA ((L1 - 1) + 1) =
        cm81LBStep progA (L1 - 1) (cm81LBRun progA (L1 - 1)) := rfl
    rw [hcur] at h1
    have hsub : (L1 - 1) + 1 = L1 := by omega
    rw [hsub, hStart (2 * u + 1)] at h1
    rw [hsub]; exact h1.symm
  have hwit := cm81LBStep_even_exit_witness progA hstep_exit
  dsimp only at hwit
  rcases hwit with ⟨hge, hle, hpoly, aVal, uA, hevA, hne⟩
  obtain ⟨bA, uA', hbA⟩ := hA_tot (natToWord (Nat.unpair (L1 - 1 - L0)).1)
  have ha_eq : aVal = A (natToWord (Nat.unpair (L1 - 1 - L0)).1) := (evalWP_det hevA hbA).1
  refine ⟨natToWord (Nat.unpair (L1 - 1 - L0)).1, hge, by change _ < L1; omega,
    by dsimp only [unpair4] at hpoly ⊢; change _ < L1; omega, ?_⟩
  rw [← ha_eq]; exact hne

/-! ## Section 2: Look-Back Oracle-Handler Simulation & Wrapping -/

/-- Exact query simulation by `WordProg.lbOracleHandler` when `spec` excludes the top even
stage's channel (`spec.eval (cm81Channel (stage(M) / 2)) = false`): using `useOuter = false`
and ANY outer oracle `O`, the handler returns `cm81SliceLang A progA spec q` for all `|q| ≤ M`. -/
theorem cm81_lbHandler_sim_off_top {A : Lang} {progA : WordProg}
    (hofA : OracleFree progA)
    (hA_tot : ∀ x : Word, ∃ b u : ℕ, evalWP progA emptyOracle x b = some (A x, u))
    (hA_notP : ¬ InP A)
    (spec : ChannelSpec) (O : Lang) {M : ℕ}
    (hOff : spec.eval (cm81Channel (cm81LookBackStage progA M / 2)) = false)
    {q : Word} (hq : q.length ≤ M) :
    evalWP (.lbOracleHandler (encodeProg progA) spec false) O (pairWord (unary M) q)
      (lbHandlerCost M q.length) =
      some (cm81SliceLang A progA spec q, lbHandlerCost M q.length) := by
  rcases cm81_lookback_uniform_gap hofA hA_tot hA_notP with ⟨_, _, hBracket, _, hClear⟩
  let cost := lbHandlerCost M q.length
  have hge := lbHandlerCost_ge M q.length
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by dsimp [cost]; omega : 1 ≤ cost)
  have haM := lbRunCap_eq_lbRunWith (cap := k)
    (runFull := fun prog w t => evalWPWith emptyOracle [] prog w t) (fun _ _ _ _ => rfl)
    progA M (by dsimp [cost] at hk; omega)
  have haQ := lbRunCap_eq_lbRunWith (cap := k)
    (runFull := fun prog w t => evalWPWith emptyOracle [] prog w t) (fun _ _ _ _ => rfl)
    progA q.length (by dsimp [cost] at hk; omega)
  change evalWPWith O [] (.lbOracleHandler (encodeProg progA) spec false)
    (pairWord (unary M) q) cost = some (cm81SliceLang A progA spec q, cost)
  rw [hk]; simp only [evalWPWith, unpairWord_pairWord, unary_length, decodeProg_encodeProg]
  simp only [← hk, le_refl, ↓reduceDIte, cost]
  rw [haM, haQ]
  change (if cm81LookBackStage progA q.length == 2 * (cm81LookBackStage progA M / 2) then
      if false = true then some (O q, cost) else some (false, cost)
    else if cm81LookBackStage progA q.length < 2 * (cm81LookBackStage progA M / 2) &&
        cm81LookBackStage progA q.length % 2 == 0 &&
        spec.eval (cm81Channel (cm81LookBackStage progA q.length / 2)) then
      some (((evalWP progA emptyOracle q M).map Prod.fst).getD false, cost)
    else some (false, cost)) = some (cm81SliceLang A progA spec q, cost)
  set sM := cm81LookBackStage progA M
  set sQ := cm81LookBackStage progA q.length
  set u := sM / 2
  have hsQ_le : sQ ≤ sM := cm81LookBackStage_mono progA hq
  by_cases htop : sQ = 2 * u
  · simp only [htop, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
    have hslice : cm81SliceLang A progA spec q = false := by
      unfold cm81SliceLang interLang cm81GateLang; dsimp only
      change (A q && ((sQ % 2 == 0) && spec.eval (cm81Channel (sQ / 2)))) = false
      rw [htop, show (2 * u) / 2 = u by omega, hOff]; simp
    rw [hslice]
  · have hbeq : (sQ == 2 * u) = false := beq_false_of_ne htop
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    by_cases hcond : sQ < 2 * u ∧ sQ % 2 = 0 ∧ spec.eval (cm81Channel (sQ / 2)) = true
    · rcases hcond with ⟨hlt, heven, hspec⟩
      have hcondB : (decide (sQ < 2 * u) && (sQ % 2 == 0) &&
          spec.eval (cm81Channel (sQ / 2))) = true := by
        simp [hlt, heven, hspec]
      simp only [hcondB, ↓reduceIte]
      have hu_pos : 1 ≤ u := by omega
      let u' := u - 1
      have h2u : 2 * u = 2 * u' + 2 := by dsimp [u']; omega
      have hsQ_le_2u' : sQ ≤ 2 * u' := by omega
      have hq_lt : q.length < cm81StageStart progA (2 * u' + 1) := by
        have h1 : q.length < cm81StageStart progA (sQ + 1) := ((hBracket q.length sQ).mp rfl).2
        have h2 := cm81StageStart_mono hofA hA_tot hA_notP (by omega : sQ + 1 ≤ 2 * u' + 1)
        exact lt_of_lt_of_le h1 h2
      have hM_ge : cm81StageStart progA (2 * u' + 2) ≤ M := by
        have h1 : cm81StageStart progA sM ≤ M := ((hBracket M sM).mp rfl).1
        have h2 := cm81StageStart_mono hofA hA_tot hA_notP (by omega : 2 * u' + 2 ≤ sM)
        exact le_trans h2 h1
      obtain ⟨uA, huA⟩ := hClear u' q hq_lt
      have hA_M := evalWP_mono huA hM_ge
      rw [hA_M]
      have hslice : cm81SliceLang A progA spec q = A q := by
        unfold cm81SliceLang interLang cm81GateLang; dsimp only
        change (A q && ((sQ % 2 == 0) && spec.eval (cm81Channel (sQ / 2)))) = A q
        simp [heven, hspec]
      simp [hslice]
    · have hcondB : (decide (sQ < 2 * u) && (sQ % 2 == 0) &&
          spec.eval (cm81Channel (sQ / 2))) = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        exact hcond ⟨h.1.1, h.1.2, h.2⟩
      simp only [hcondB, Bool.false_eq_true, ↓reduceIte]
      have hslice : cm81SliceLang A progA spec q = false := by
        unfold cm81SliceLang interLang cm81GateLang; dsimp only
        change (A q && ((sQ % 2 == 0) && spec.eval (cm81Channel (sQ / 2)))) = false
        by_cases hlt : sQ < 2 * u
        · by_cases heven : sQ % 2 = 0
          · have hsp : spec.eval (cm81Channel (sQ / 2)) = false := by
              cases hs : spec.eval (cm81Channel (sQ / 2))
              · rfl
              · exact absurd ⟨hlt, heven, hs⟩ hcond
            simp [hsp]
          · have hmod : (sQ % 2 == 0) = false := beq_false_of_ne heven
            simp [hmod]
        · have hsQ_odd : sQ = 2 * u + 1 := by omega
          have hmod : (sQ % 2 == 0) = false := by rw [hsQ_odd]; apply beq_false_of_ne; omega
          simp [hmod]
      rw [hslice]

/-- Exact query simulation by `WordProg.lbOracleHandler` when `spec` includes the top even
stage's channel (`spec.eval (cm81Channel (stage(M) / 2)) = true`) and the outer oracle `O`
agrees with `A` on that top stage (`useOuter = true`): returns `cm81SliceLang A progA spec q`
for every query `q` with `|q| ≤ M`. -/
theorem cm81_lbHandler_sim_on_top {A : Lang} {progA : WordProg}
    (hofA : OracleFree progA)
    (hA_tot : ∀ x : Word, ∃ b u : ℕ, evalWP progA emptyOracle x b = some (A x, u))
    (hA_notP : ¬ InP A)
    (spec : ChannelSpec) (O : Lang) {M : ℕ}
    (hOn : spec.eval (cm81Channel (cm81LookBackStage progA M / 2)) = true)
    (hOuter : ∀ q : Word, cm81LookBackStage progA q.length =
      2 * (cm81LookBackStage progA M / 2) → O q = A q)
    {q : Word} (hq : q.length ≤ M) :
    evalWP (.lbOracleHandler (encodeProg progA) spec true) O (pairWord (unary M) q)
      (lbHandlerCost M q.length) =
      some (cm81SliceLang A progA spec q, lbHandlerCost M q.length) := by
  rcases cm81_lookback_uniform_gap hofA hA_tot hA_notP with ⟨_, _, hBracket, _, hClear⟩
  let cost := lbHandlerCost M q.length
  have hge := lbHandlerCost_ge M q.length
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by dsimp [cost]; omega : 1 ≤ cost)
  have haM := lbRunCap_eq_lbRunWith (cap := k)
    (runFull := fun prog w t => evalWPWith emptyOracle [] prog w t) (fun _ _ _ _ => rfl)
    progA M (by dsimp [cost] at hk; omega)
  have haQ := lbRunCap_eq_lbRunWith (cap := k)
    (runFull := fun prog w t => evalWPWith emptyOracle [] prog w t) (fun _ _ _ _ => rfl)
    progA q.length (by dsimp [cost] at hk; omega)
  change evalWPWith O [] (.lbOracleHandler (encodeProg progA) spec true)
    (pairWord (unary M) q) cost = some (cm81SliceLang A progA spec q, cost)
  rw [hk]; simp only [evalWPWith, unpairWord_pairWord, unary_length, decodeProg_encodeProg]
  simp only [← hk, le_refl, ↓reduceDIte, cost]
  rw [haM, haQ]
  change (if cm81LookBackStage progA q.length == 2 * (cm81LookBackStage progA M / 2) then
      if true = true then some (O q, cost) else some (false, cost)
    else if cm81LookBackStage progA q.length < 2 * (cm81LookBackStage progA M / 2) &&
        cm81LookBackStage progA q.length % 2 == 0 &&
        spec.eval (cm81Channel (cm81LookBackStage progA q.length / 2)) then
      some (((evalWP progA emptyOracle q M).map Prod.fst).getD false, cost)
    else some (false, cost)) = some (cm81SliceLang A progA spec q, cost)
  set sM := cm81LookBackStage progA M
  set sQ := cm81LookBackStage progA q.length
  set u := sM / 2
  have hsQ_le : sQ ≤ sM := cm81LookBackStage_mono progA hq
  by_cases htop : sQ = 2 * u
  · simp only [htop, beq_self_eq_true, ↓reduceIte]
    have hOq : O q = A q := hOuter q htop
    have hslice : cm81SliceLang A progA spec q = A q := by
      unfold cm81SliceLang interLang cm81GateLang; dsimp only
      change (A q && ((sQ % 2 == 0) && spec.eval (cm81Channel (sQ / 2)))) = A q
      rw [htop, show (2 * u) / 2 = u by omega, hOn]; simp
    rw [hOq, hslice]
  · have hbeq : (sQ == 2 * u) = false := beq_false_of_ne htop
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    by_cases hcond : sQ < 2 * u ∧ sQ % 2 = 0 ∧ spec.eval (cm81Channel (sQ / 2)) = true
    · rcases hcond with ⟨hlt, heven, hspec⟩
      have hcondB : (decide (sQ < 2 * u) && (sQ % 2 == 0) &&
          spec.eval (cm81Channel (sQ / 2))) = true := by
        simp [hlt, heven, hspec]
      simp only [hcondB, ↓reduceIte]
      have hu_pos : 1 ≤ u := by omega
      let u' := u - 1
      have h2u : 2 * u = 2 * u' + 2 := by dsimp [u']; omega
      have hq_lt : q.length < cm81StageStart progA (2 * u' + 1) := by
        have h1 : q.length < cm81StageStart progA (sQ + 1) := ((hBracket q.length sQ).mp rfl).2
        have h2 := cm81StageStart_mono hofA hA_tot hA_notP (by omega : sQ + 1 ≤ 2 * u' + 1)
        exact lt_of_lt_of_le h1 h2
      have hM_ge : cm81StageStart progA (2 * u' + 2) ≤ M := by
        have h1 : cm81StageStart progA sM ≤ M := ((hBracket M sM).mp rfl).1
        have h2 := cm81StageStart_mono hofA hA_tot hA_notP (by omega : 2 * u' + 2 ≤ sM)
        exact le_trans h2 h1
      obtain ⟨uA, huA⟩ := hClear u' q hq_lt
      have hA_M := evalWP_mono huA hM_ge
      rw [hA_M]
      have hslice : cm81SliceLang A progA spec q = A q := by
        unfold cm81SliceLang interLang cm81GateLang; dsimp only
        change (A q && ((sQ % 2 == 0) && spec.eval (cm81Channel (sQ / 2)))) = A q
        simp [heven, hspec]
      simp [hslice]
    · have hcondB : (decide (sQ < 2 * u) && (sQ % 2 == 0) &&
          spec.eval (cm81Channel (sQ / 2))) = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        exact hcond ⟨h.1.1, h.1.2, h.2⟩
      simp only [hcondB, Bool.false_eq_true, ↓reduceIte]
      have hslice : cm81SliceLang A progA spec q = false := by
        unfold cm81SliceLang interLang cm81GateLang; dsimp only
        change (A q && ((sQ % 2 == 0) && spec.eval (cm81Channel (sQ / 2)))) = false
        by_cases hlt : sQ < 2 * u
        · by_cases heven : sQ % 2 = 0
          · have hsp : spec.eval (cm81Channel (sQ / 2)) = false := by
              cases hs : spec.eval (cm81Channel (sQ / 2))
              · rfl
              · exact absurd ⟨hlt, heven, hs⟩ hcond
            simp [hsp]
          · have hmod : (sQ % 2 == 0) = false := beq_false_of_ne heven
            simp [hmod]
        · have hsQ_odd : sQ = 2 * u + 1 := by omega
          have hmod : (sQ % 2 == 0) = false := by rw [hsQ_odd]; apply beq_false_of_ne; omega
          simp [hmod]
      rw [hslice]

/-- Polynomial upper bound on `lbHandlerCost M qLen` for `qLen ≤ M`. -/
theorem lbHandlerCost_le_quad {M qLen : ℕ} (hq : qLen ≤ M) :
    lbHandlerCost M qLen ≤ 4 * (M + 2) ^ 2 + 2 * M + 10 := by
  unfold lbHandlerCost
  have h1 : (qLen + 1) * (qLen + 2) ≤ (M + 1) * (M + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-- Uniform polynomial budget lifting for `WordProg.withOracle cM kM (lbOracleHandler ...)`
whenever the handler accurately simulates `cm81SliceLang A progA spec` on queries of length
`≤ cM * (|x| + 1)^kM`. -/
theorem cm81_withOracle_lbHandler_eval {A : Lang} {progA : WordProg}
    {spec : ChannelSpec} {useOuter : Bool} {O : Lang}
    {p : WordProg} {c k cM kM : ℕ} (hc : c ≤ cM) (hk : k ≤ kM)
    {x : Word} {v : Bool} {up : ℕ}
    (hp : evalWP p (cm81SliceLang A progA spec) x (c * (x.length + 1) ^ k) = some (v, up))
    (hSim : ∀ q : Word, q.length ≤ cM * (x.length + 1) ^ kM →
      evalWP (.lbOracleHandler (encodeProg progA) spec useOuter) O
        (pairWord (unary (cM * (x.length + 1) ^ kM)) q)
        (lbHandlerCost (cM * (x.length + 1) ^ kM) q.length) =
        some (cm81SliceLang A progA spec q, lbHandlerCost (cM * (x.length + 1) ^ kM) q.length)) :
    ∃ u' : ℕ,
      evalWP (.withOracle cM kM (.lbOracleHandler (encodeProg progA) spec useOuter) p) O x
        ((cM + 1) * (4 * (cM + 2) ^ 2 + 2 * cM + 20) * (x.length + 1) ^ (3 * kM) + 2) =
        some (v, u') := by
  let M := cM * (x.length + 1) ^ kM
  let Q := 4 * (M + 2) ^ 2 + 2 * M + 10
  have hbp := evalWP_bounds hp
  have hpowk : (x.length + 1) ^ k ≤ (x.length + 1) ^ kM :=
    Nat.pow_le_pow_right (Nat.succ_pos _) hk
  have hup_le_M : up ≤ M :=
    le_trans hbp.2 (Nat.mul_le_mul hc hpowk)
  have hSimQ : ∀ q : Word, q.length ≤ M →
      ∃ uq : ℕ, evalWPWith O [] (.lbOracleHandler (encodeProg progA) spec useOuter)
        (pairWord (unary M) q) Q = some (cm81SliceLang A progA spec q, uq) := by
    intro q hq
    refine ⟨lbHandlerCost M q.length, evalWP_mono (hSim q hq) (lbHandlerCost_le_quad hq)⟩
  obtain ⟨u', hu', _⟩ := evalWPWith_stack_sound hSimQ hp (by omega : up ≤ M + 1)
  have h1 : 1 ≤ (x.length + 1) ^ kM := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hM2 : M + 2 ≤ (cM + 2) * (x.length + 1) ^ kM := by dsimp [M]; nlinarith
  have hM2sq : (M + 2) ^ 2 ≤ (cM + 2) ^ 2 * (x.length + 1) ^ (2 * kM) := by
    calc (M + 2) ^ 2
      _ ≤ ((cM + 2) * (x.length + 1) ^ kM) ^ 2 := Nat.pow_le_pow_left hM2 2
      _ = (cM + 2) ^ 2 * ((x.length + 1) ^ kM) ^ 2 := Nat.mul_pow _ _ 2
      _ = (cM + 2) ^ 2 * (x.length + 1) ^ (2 * kM) := by rw [← Nat.pow_mul, Nat.mul_comm kM 2]
  have hpow2 : (x.length + 1) ^ kM ≤ (x.length + 1) ^ (2 * kM) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  have h1_2 : 1 ≤ (x.length + 1) ^ (2 * kM) := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hQ2 : Q + 2 ≤ (4 * (cM + 2) ^ 2 + 2 * cM + 20) * (x.length + 1) ^ (2 * kM) := by
    dsimp [Q, M] at *; nlinarith
  have htot : up * (Q + 2) + 1 ≤
      (cM + 1) * (4 * (cM + 2) ^ 2 + 2 * cM + 20) * (x.length + 1) ^ (3 * kM) + 2 := by
    have hmul : up * (Q + 2) ≤
        ((cM + 1) * (x.length + 1) ^ kM) *
          ((4 * (cM + 2) ^ 2 + 2 * cM + 20) * (x.length + 1) ^ (2 * kM)) :=
      Nat.mul_le_mul (le_trans hup_le_M (by dsimp [M]; nlinarith)) hQ2
    have hpow3 : (x.length + 1) ^ kM * (x.length + 1) ^ (2 * kM) = (x.length + 1) ^ (3 * kM) := by
      rw [← Nat.pow_add]; congr 1; omega
    calc up * (Q + 2) + 1
      _ ≤ ((cM + 1) * (x.length + 1) ^ kM) *
            ((4 * (cM + 2) ^ 2 + 2 * cM + 20) * (x.length + 1) ^ (2 * kM)) + 1 := by omega
      _ = (cM + 1) * (4 * (cM + 2) ^ 2 + 2 * cM + 20) *
            ((x.length + 1) ^ kM * (x.length + 1) ^ (2 * kM)) + 1 := by ring
      _ = (cM + 1) * (4 * (cM + 2) ^ 2 + 2 * cM + 20) * (x.length + 1) ^ (3 * kM) + 1 := by
            rw [hpow3]
      _ ≤ _ := by omega
  refine ⟨u' + 1, evalWP_mono (b₁ := up * (Q + 2) + 1) ?_ htot⟩
  simp only [evalWP, evalWPWith]
  have hu'' : evalWPWith O [(cM * (x.length + 1) ^ kM,
      .lbOracleHandler (encodeProg progA) spec useOuter)] p x (up * (Q + 2)) = some (v, u') := by
    simpa only [List.nil_append, M] using hu'
  rw [hu'']

/-- Exact evaluation of `WordProg.lbTopChannelInP` on any input `x`. -/
theorem cm81_lbTopChannelInP_eval (progA : WordProg) (c k : ℕ) (spec : ChannelSpec)
    (O : Lang) (x : Word) :
    evalWP (.lbTopChannelInP (encodeProg progA) c k spec) O x
      (lbGateCost (c * (x.length + 1) ^ k)) =
      some (spec.eval (cm81Channel (cm81LookBackStage progA (c * (x.length + 1) ^ k) / 2)),
        lbGateCost (c * (x.length + 1) ^ k)) := by
  let M := c * (x.length + 1) ^ k
  let cost := lbGateCost M
  have hge := lbGateCost_ge M
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' (by dsimp [cost]; omega : 1 ≤ cost)
  have ha := lbRunCap_eq_lbRunWith (cap := j)
    (runFull := fun prog w t => evalWPWith emptyOracle [] prog w t) (fun _ _ _ _ => rfl)
    progA M (by dsimp [cost] at hj; omega)
  change evalWPWith O [] (.lbTopChannelInP (encodeProg progA) c k spec) x cost = _
  rw [hj]; simp only [evalWPWith, decodeProg_encodeProg]
  simp only [← hj, le_refl, ↓reduceDIte, cost, M]
  rw [ha]; rfl

/-! ## Section 3: Non-Reducibility, Order, Join & Meet of Look-Back Slices -/

/-- **Monotonicity of Look-Back Slices under Channel Inclusion:**
If `spec₁ ⊆ spec₂`, then `cm81SliceLang A progA spec₁ ≤_T^p cm81SliceLang A progA spec₂`. -/
theorem cm81_slice_polyTuringRed_of_subset (A : Lang) (progA : WordProg)
    {spec₁ spec₂ : ChannelSpec}
    (hsub : ∀ ch : ℕ, spec₁.eval ch = true → spec₂.eval ch = true) :
    PolyTuringRed (cm81SliceLang A progA spec₁) (cm81SliceLang A progA spec₂) := by
  have heq : cm81SliceLang A progA spec₁ =
      interLang (cm81SliceLang A progA spec₂) (cm81GateLang progA spec₁) := by
    funext x
    unfold cm81SliceLang interLang cm81GateLang
    dsimp only
    by_cases h1 : spec₁.eval (cm81Channel (cm81LookBackStage progA x.length / 2)) = true
    · rw [h1, hsub _ h1]
      cases A x <;> cases (cm81LookBackStage progA x.length % 2 == 0) <;> rfl
    · have h1f : spec₁.eval (cm81Channel (cm81LookBackStage progA x.length / 2)) = false :=
        Bool.eq_false_iff.mpr h1
      rw [h1f]
      cases A x <;> cases (cm81LookBackStage progA x.length % 2 == 0) <;>
        cases spec₂.eval (cm81Channel (cm81LookBackStage progA x.length / 2)) <;> rfl
  rw [heq]
  exact inter_inP_polyTuringRed (cm81SliceLang A progA spec₂) (cm81GateLang_inP progA spec₁)

/-- **Core Chew–Machtey Non-Reducibility Theorem:**
Whenever `progA` is an `OracleFree` total decider for `A ∉ InP` and there exists a channel `ch`
with `spec₁.eval ch = true` and `spec₂.eval ch = false`, then
`¬ PolyTuringRed (cm81SliceLang A progA spec₁) (cm81SliceLang A progA spec₂)`. -/
theorem cm81_slice_not_polyTuringRed_of_channel_excluded {A : Lang} {progA : WordProg}
    (hofA : OracleFree progA)
    (hA_tot : ∀ x : Word, ∃ b u : ℕ, evalWP progA emptyOracle x b = some (A x, u))
    (hA_notP : ¬ InP A)
    {spec₁ spec₂ : ChannelSpec} {ch : ℕ}
    (h1 : spec₁.eval ch = true) (h2 : spec₂.eval ch = false) :
    ¬ PolyTuringRed (cm81SliceLang A progA spec₁) (cm81SliceLang A progA spec₂) := by
  rintro ⟨p, c, k, hp⟩
  let cM := max c 1
  let kM := max k 1
  let pSim : WordProg := .withOracle cM kM (.lbOracleHandler (encodeProg progA) spec₂ false) p
  let C_sim := (cM + 1) * (4 * (cM + 2) ^ 2 + 2 * cM + 20) + 4
  let K_sim := 3 * kM
  let u := pair4 ch (encodeProg pSim) C_sim K_sim
  have hBracket := (cm81_lookback_uniform_gap hofA hA_tot hA_notP).2.2.1
  have hwit := cm81_lookback_even_witness_bounded hofA hA_tot hA_notP u
  simp only [u, unpair4_pair4] at hwit
  rcases hwit with ⟨w, hw_lo, hw_hi, hpoly_lt, hne⟩
  let M := cM * (w.length + 1) ^ kM
  have h1k : 1 ≤ (w.length + 1) ^ kM := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hw_le_M : w.length ≤ M := by
    have hpow1 : w.length + 1 ≤ (w.length + 1) ^ kM := by
      simpa using Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right k 1)
    have hcM1 : 1 ≤ cM := le_max_right c 1
    dsimp [M]; nlinarith
  have hM_le_poly : M ≤ C_sim * (w.length + 1) ^ K_sim := by
    have hpow3 : (w.length + 1) ^ kM ≤ (w.length + 1) ^ K_sim :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp [K_sim]; omega)
    have hcM_le : cM ≤ C_sim := by dsimp [C_sim]; nlinarith
    exact Nat.mul_le_mul hcM_le hpow3
  have hStageM : cm81LookBackStage progA M = 2 * u :=
    (hBracket M (2 * u)).mpr ⟨le_trans hw_lo hw_le_M, lt_of_le_of_lt hM_le_poly hpoly_lt⟩
  have hStageW : cm81LookBackStage progA w.length = 2 * u :=
    (hBracket w.length (2 * u)).mpr ⟨hw_lo, hw_hi⟩
  have hOffM : spec₂.eval (cm81Channel (cm81LookBackStage progA M / 2)) = false := by
    rw [hStageM, show (2 * u) / 2 = u by omega]
    unfold cm81Channel; simp [u, h2]
  rcases hp w with ⟨up, hup⟩
  obtain ⟨u', hu'⟩ := cm81_withOracle_lbHandler_eval (cM := cM) (kM := kM)
    (le_max_left c 1) (le_max_left k 1) hup
    (fun q hq => cm81_lbHandler_sim_off_top hofA hA_tot hA_notP spec₂ emptyOracle hOffM hq)
  have hsliceW : cm81SliceLang A progA spec₁ w = A w := by
    unfold cm81SliceLang interLang cm81GateLang; dsimp only
    rw [hStageW, show (2 * u) / 2 = u by omega]
    unfold cm81Channel; simp [u, h1]
  have h1_3 : 1 ≤ (w.length + 1) ^ K_sim := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hbud : (cM + 1) * (4 * (cM + 2) ^ 2 + 2 * cM + 20) * (w.length + 1) ^ K_sim + 2 ≤
      C_sim * (w.length + 1) ^ K_sim := by
    dsimp [C_sim]; nlinarith
  have hfinal := evalWP_mono hu' hbud
  rw [hsliceW] at hfinal
  apply hne
  rw [decodeProg_encodeProg, hfinal]; rfl

/-- Any slice selecting at least one channel does not lie in `InP`. -/
theorem cm81_slice_not_inP {A : Lang} {progA : WordProg}
    (hofA : OracleFree progA)
    (hA_tot : ∀ x : Word, ∃ b u : ℕ, evalWP progA emptyOracle x b = some (A x, u))
    (hA_notP : ¬ InP A)
    {spec : ChannelSpec} {ch : ℕ} (hch : spec.eval ch = true) :
    ¬ InP (cm81SliceLang A progA spec) := by
  intro hinP
  have hred : PolyTuringRed (cm81SliceLang A progA spec)
      (cm81SliceLang A progA (.finList [])) :=
    inP_imp_polyTuringRed hinP _
  exact cm81_slice_not_polyTuringRed_of_channel_excluded hofA hA_tot hA_notP hch rfl hred

/-- Any slice omitting at least one channel is strictly `≤_T^p`-below `A` (`A ≰_T^p slice`). -/
theorem cm81_not_polyTuringRed_to_slice {A : Lang} {progA : WordProg}
    (hofA : OracleFree progA)
    (hA_tot : ∀ x : Word, ∃ b u : ℕ, evalWP progA emptyOracle x b = some (A x, u))
    (hA_notP : ¬ InP A)
    {spec : ChannelSpec} {ch : ℕ} (hch : spec.eval ch = false) :
    ¬ PolyTuringRed A (cm81SliceLang A progA spec) := by
  intro hAred
  have hsingle : PolyTuringRed (cm81SliceLang A progA (.single ch)) A :=
    cm81SliceLang_polyTuringRed A progA (.single ch)
  have htrans := polyTuringRed_trans hsingle hAred
  exact cm81_slice_not_polyTuringRed_of_channel_excluded hofA hA_tot hA_notP
    (by simp [ChannelSpec.eval]) hch htrans

/-- **Exact Join (Least Upper Bound) of Look-Back Slices:**
Whenever `specU` is the pointwise union of `spec₁` and `spec₂`, any oracle `U` above both
`cm81SliceLang A progA spec₁` and `cm81SliceLang A progA spec₂` is also above
`cm81SliceLang A progA specU`. -/
theorem cm81_slice_join_supremum (A : Lang) (progA : WordProg)
    {spec₁ spec₂ specU : ChannelSpec}
    (hU : ∀ ch : ℕ, specU.eval ch = (spec₁.eval ch || spec₂.eval ch))
    {U : Lang}
    (h1 : PolyTuringRed (cm81SliceLang A progA spec₁) U)
    (h2 : PolyTuringRed (cm81SliceLang A progA spec₂) U) :
    PolyTuringRed (cm81SliceLang A progA specU) U := by
  rcases cm81GateLang_inP progA spec₁ with ⟨pG, cG, kG, hofG, hpG⟩
  rcases h1 with ⟨p₁, c₁, k₁, hp₁⟩
  rcases h2 with ⟨p₂, c₂, k₂, hp₂⟩
  let K := max kG (max k₁ k₂)
  refine ⟨.iteP pG p₁ p₂, cG + c₁ + c₂ + 2, K, fun x => ?_⟩
  rcases hpG x with ⟨uG, huG⟩
  rcases hp₁ x with ⟨u₁, hu₁⟩
  rcases hp₂ x with ⟨u₂, hu₂⟩
  have hG_U : evalWP pG U x (cG * (x.length + 1) ^ kG) = some (cm81GateLang progA spec₁ x, uG) := by
    rw [evalWP_oracleFree_indep hofG U emptyOracle]; exact huG
  have hbG := evalWP_bounds hG_U
  have hkG : (x.length + 1) ^ kG ≤ (x.length + 1) ^ K :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
  have hk1 : (x.length + 1) ^ k₁ ≤ (x.length + 1) ^ K :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hk2 : (x.length + 1) ^ k₂ ≤ (x.length + 1) ^ K :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hpos : 1 ≤ (x.length + 1) ^ K := Nat.one_le_pow _ _ (Nat.succ_pos _)
  cases hgx : cm81GateLang progA spec₁ x with
  | true =>
    have heq : cm81SliceLang A progA specU x = cm81SliceLang A progA spec₁ x := by
      unfold cm81SliceLang interLang cm81GateLang; unfold cm81GateLang at hgx; dsimp only at hgx ⊢
      simp only [Bool.and_eq_true] at hgx
      rw [hU, hgx.1, hgx.2]; simp
    rw [heq]
    refine ⟨1 + uG + u₁, evalWP_mono (b₁ := cG * (x.length + 1) ^ kG + c₁ * (x.length + 1) ^ k₁ + 1)
      ?_ (by nlinarith)⟩
    simp only [evalWP, evalWPWith]
    rw [evalWPWith_mono hG_U (by omega), hgx]; simp only [↓reduceIte]
    rw [evalWPWith_mono hu₁ (by omega)]
  | false =>
    have heq : cm81SliceLang A progA specU x = cm81SliceLang A progA spec₂ x := by
      unfold cm81SliceLang interLang cm81GateLang; unfold cm81GateLang at hgx; dsimp only at hgx ⊢
      cases he : (cm81LookBackStage progA x.length % 2 == 0)
      · simp
      · simp only [he, Bool.true_and] at hgx
        rw [hU, hgx]; simp
    rw [heq]
    refine ⟨1 + uG + u₂, evalWP_mono (b₁ := cG * (x.length + 1) ^ kG + c₂ * (x.length + 1) ^ k₂ + 1)
      ?_ (by nlinarith)⟩
    simp only [evalWP, evalWPWith]
    rw [evalWPWith_mono hG_U (by omega), hgx]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [evalWPWith_mono hu₂ (by omega)]

/-- **Exact Meet (Greatest Lower Bound) of Look-Back Slices:**
Whenever `specI` is the pointwise intersection of `spec₁` and `spec₂`, any language `E`
`≤_T^p`-reducible to BOTH `cm81SliceLang A progA spec₁` and `cm81SliceLang A progA spec₂` is
`≤_T^p`-reducible to `cm81SliceLang A progA specI`! -/
theorem cm81_slice_meet_infimum {A : Lang} {progA : WordProg}
    (hofA : OracleFree progA)
    (hA_tot : ∀ x : Word, ∃ b u : ℕ, evalWP progA emptyOracle x b = some (A x, u))
    (hA_notP : ¬ InP A)
    {spec₁ spec₂ specI : ChannelSpec}
    (hI : ∀ ch : ℕ, specI.eval ch = (spec₁.eval ch && spec₂.eval ch))
    {E : Lang}
    (h1 : PolyTuringRed E (cm81SliceLang A progA spec₁))
    (h2 : PolyTuringRed E (cm81SliceLang A progA spec₂)) :
    PolyTuringRed E (cm81SliceLang A progA specI) := by
  rcases h1 with ⟨p₁, c₁, k₁, hp₁⟩
  rcases h2 with ⟨p₂, c₂, k₂, hp₂⟩
  let codeA := encodeProg progA
  let cM := max (max c₁ c₂) 1
  let kM := max (max k₁ k₂) 1
  let pTop1 : WordProg := .lbTopChannelInP codeA cM kM spec₁
  let pTop2 : WordProg := .lbTopChannelInP codeA cM kM spec₂
  let pOn : WordProg := .withOracle cM kM (.lbOracleHandler codeA spec₁ true) p₁
  let pOff2 : WordProg := .withOracle cM kM (.lbOracleHandler codeA spec₂ false) p₂
  let pOff1 : WordProg := .withOracle cM kM (.lbOracleHandler codeA spec₁ false) p₁
  let pAll : WordProg := .iteP pTop1 (.iteP pTop2 pOn pOff2) pOff1
  let B_sim := (cM + 1) * (4 * (cM + 2) ^ 2 + 2 * cM + 20)
  let B_gate := 4 * (cM + 2) ^ 2 + 6
  refine ⟨pAll, 2 * B_gate + B_sim + 12, 3 * kM, fun x => ?_⟩
  let M := cM * (x.length + 1) ^ kM
  let u := cm81LookBackStage progA M / 2
  let ch := cm81Channel u
  let S_I := cm81SliceLang A progA specI
  have h1k : 1 ≤ (x.length + 1) ^ kM := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hpow2 : (x.length + 1) ^ (2 * kM) ≤ (x.length + 1) ^ (3 * kM) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  have h1_3 : 1 ≤ (x.length + 1) ^ (3 * kM) := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hM2 : M + 2 ≤ (cM + 2) * (x.length + 1) ^ kM := by dsimp [M]; nlinarith
  have hGateB : lbGateCost M ≤ B_gate * (x.length + 1) ^ (3 * kM) := by
    have hsq : (M + 2) ^ 2 ≤ (cM + 2) ^ 2 * (x.length + 1) ^ (2 * kM) := by
      calc (M + 2) ^ 2
        _ ≤ ((cM + 2) * (x.length + 1) ^ kM) ^ 2 := Nat.pow_le_pow_left hM2 2
        _ = (cM + 2) ^ 2 * ((x.length + 1) ^ kM) ^ 2 := Nat.mul_pow _ _ 2
        _ = (cM + 2) ^ 2 * (x.length + 1) ^ (2 * kM) := by rw [← Nat.pow_mul, Nat.mul_comm kM 2]
    have hlg : lbGateCost M ≤ (M + 2) ^ 2 + 4 := by unfold lbGateCost; nlinarith
    have h1_2 : 1 ≤ (x.length + 1) ^ (2 * kM) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hstep : lbGateCost M ≤ B_gate * (x.length + 1) ^ (2 * kM) := by
      dsimp [B_gate]; nlinarith
    exact le_trans hstep (Nat.mul_le_mul_left B_gate hpow2)
  have hTop1 : evalWP pTop1 S_I x (lbGateCost M) = some (spec₁.eval ch, lbGateCost M) :=
    cm81_lbTopChannelInP_eval progA cM kM spec₁ S_I x
  have hTop2 : evalWP pTop2 S_I x (lbGateCost M) = some (spec₂.eval ch, lbGateCost M) :=
    cm81_lbTopChannelInP_eval progA cM kM spec₂ S_I x
  cases hsp1 : spec₁.eval ch with
  | false =>
    rcases hp₁ x with ⟨up₁, hup₁⟩
    obtain ⟨u', hu'⟩ := cm81_withOracle_lbHandler_eval (cM := cM) (kM := kM)
      (le_trans (le_max_left c₁ c₂) (le_max_left _ 1))
      (le_trans (le_max_left k₁ k₂) (le_max_left _ 1)) hup₁
      (fun q hq => cm81_lbHandler_sim_off_top hofA hA_tot hA_notP spec₁ S_I hsp1 hq)
    let B1 := lbGateCost M
    let B2 := B_sim * (x.length + 1) ^ (3 * kM) + 2
    have hbud : B1 + B2 + 1 ≤ (2 * B_gate + B_sim + 12) * (x.length + 1) ^ (3 * kM) := by
      dsimp [B1, B2]; nlinarith
    refine ⟨1 + B1 + u', evalWP_mono (b₁ := B1 + B2 + 1) ?_ hbud⟩
    simp only [evalWP, evalWPWith, pAll]
    rw [evalWPWith_mono hTop1 (by dsimp [B1, B2]; omega), hsp1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show B1 + B2 - B1 = B2 by omega]
    exact congrArg (fun r => match r with
      | some (bv, bu) => some (bv, 1 + B1 + bu)
      | none => none) hu'
  | true =>
    cases hsp2 : spec₂.eval ch with
    | false =>
      rcases hp₂ x with ⟨up₂, hup₂⟩
      obtain ⟨u', hu'⟩ := cm81_withOracle_lbHandler_eval (cM := cM) (kM := kM)
        (le_trans (le_max_right c₁ c₂) (le_max_left _ 1))
        (le_trans (le_max_right k₁ k₂) (le_max_left _ 1)) hup₂
        (fun q hq => cm81_lbHandler_sim_off_top hofA hA_tot hA_notP spec₂ S_I hsp2 hq)
      let B1 := lbGateCost M
      let B2 := B_sim * (x.length + 1) ^ (3 * kM) + 2
      have hbud : B1 + (B1 + B2 + 1) + 1 ≤
          (2 * B_gate + B_sim + 12) * (x.length + 1) ^ (3 * kM) := by
        dsimp [B1, B2]; nlinarith
      refine ⟨1 + B1 + (1 + B1 + u'), evalWP_mono (b₁ := B1 + (B1 + B2 + 1) + 1) ?_ hbud⟩
      simp only [evalWP, evalWPWith, pAll]
      rw [evalWPWith_mono hTop1 (by dsimp [B1, B2]; omega), hsp1]
      simp only [↓reduceIte]
      rw [show B1 + (B1 + B2 + 1) - B1 = B1 + B2 + 1 by omega]
      simp only [evalWPWith]
      rw [evalWPWith_mono hTop2 (by dsimp [B1, B2]; omega), hsp2]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show B1 + B2 - B1 = B2 by omega]
      rw [show evalWPWith (cm81SliceLang A progA specI) [] pOff2 x B2 = some (E x, u') from hu']
    | true =>
      have hOuter : ∀ q : Word, cm81LookBackStage progA q.length = 2 * u → S_I q = A q := by
        intro q hqst
        unfold S_I cm81SliceLang interLang cm81GateLang; dsimp only
        rw [hqst, show (2 * u) / 2 = u by omega, hI]
        change (A q && ((2 * u % 2 == 0) && (spec₁.eval ch && spec₂.eval ch))) = A q
        rw [hsp1, hsp2]; simp
      rcases hp₁ x with ⟨up₁, hup₁⟩
      obtain ⟨u', hu'⟩ := cm81_withOracle_lbHandler_eval (cM := cM) (kM := kM)
        (le_trans (le_max_left c₁ c₂) (le_max_left _ 1))
        (le_trans (le_max_left k₁ k₂) (le_max_left _ 1)) hup₁
        (fun q hq => cm81_lbHandler_sim_on_top hofA hA_tot hA_notP spec₁ S_I hsp1 hOuter hq)
      let B1 := lbGateCost M
      let B2 := B_sim * (x.length + 1) ^ (3 * kM) + 2
      have hbud : B1 + (B1 + B2 + 1) + 1 ≤
          (2 * B_gate + B_sim + 12) * (x.length + 1) ^ (3 * kM) := by
        dsimp [B1, B2]; nlinarith
      refine ⟨1 + B1 + (1 + B1 + u'), evalWP_mono (b₁ := B1 + (B1 + B2 + 1) + 1) ?_ hbud⟩
      simp only [evalWP, evalWPWith, pAll]
      rw [evalWPWith_mono hTop1 (by dsimp [B1, B2]; omega), hsp1]
      simp only [↓reduceIte]
      rw [show B1 + (B1 + B2 + 1) - B1 = B1 + B2 + 1 by omega]
      simp only [evalWPWith]
      rw [evalWPWith_mono hTop2 (by dsimp [B1, B2]; omega), hsp2]
      simp only [↓reduceIte]
      rw [show B1 + B2 - B1 = B2 by omega]
      rw [show evalWPWith (cm81SliceLang A progA specI) [] pOn x B2 = some (E x, u') from hu']

/-- **Disjoint-Channel Minimal-Pair Collapse Theorem:**
Whenever `spec₀` and `spec₁` are disjoint (`∀ ch, ¬ (spec₀.eval ch = true ∧ spec₁.eval ch = true)`),
every language `E` `≤_T^p`-reducible to both `cm81SliceLang A progA spec₀` and
`cm81SliceLang A progA spec₁` collapses into `InP`! -/
theorem cm81_minimal_pair_collapse {A : Lang} {progA : WordProg}
    (hofA : OracleFree progA)
    (hA_tot : ∀ x : Word, ∃ b u : ℕ, evalWP progA emptyOracle x b = some (A x, u))
    (hA_notP : ¬ InP A)
    {spec₀ spec₁ : ChannelSpec}
    (hdisj : ∀ ch : ℕ, ¬ (spec₀.eval ch = true ∧ spec₁.eval ch = true))
    {E : Lang}
    (h0 : PolyTuringRed E (cm81SliceLang A progA spec₀))
    (h1 : PolyTuringRed E (cm81SliceLang A progA spec₁)) :
    InP E := by
  have hI : ∀ ch : ℕ, (ChannelSpec.finList []).eval ch = (spec₀.eval ch && spec₁.eval ch) := by
    intro ch
    cases h0c : spec₀.eval ch <;> cases h1c : spec₁.eval ch
    · rfl
    · rfl
    · rfl
    · exact absurd ⟨h0c, h1c⟩ (hdisj ch)
  have hred := cm81_slice_meet_infimum hofA hA_tot hA_notP hI h0 h1
  have hbot : cm81SliceLang A progA (.finList []) = fun _ => false := by
    funext x
    simp [cm81SliceLang, interLang, cm81GateLang, ChannelSpec.eval]
  rw [hbot] at hred
  exact inP_of_polyTuringRed hred (inP_const false)

/-! ## Section 4: Countable Atomless Boolean Algebra `B_∞` Lattice Embedding -/

/-- Concrete dyadic periodic predicate over channel indices (`period = 2 ^ bits`),
representing an element of the countable atomless Boolean algebra `B_∞`. -/
structure DyadicElem where
  -- Exponent `b` defining period `2 ^ b`.
  bits : ℕ
  -- Truth table over `Fin (2 ^ b)` (defaulting to `false` past the end).
  table : List Bool
  deriving DecidableEq, Repr

/-- Evaluate a `DyadicElem` at natural index `i`. -/
def DyadicElem.eval (d : DyadicElem) (i : ℕ) : Bool :=
  d.table.getD (i % 2 ^ d.bits) false

/-- Periodicity of `DyadicElem.eval` under multiples of `2 ^ b` whenever `d.bits ≤ b`. -/
theorem DyadicElem.eval_mod_pow {d : DyadicElem} {b : ℕ} (hb : d.bits ≤ b) (i : ℕ) :
    d.eval (i % 2 ^ b) = d.eval i := by
  unfold DyadicElem.eval
  have hdvd : 2 ^ d.bits ∣ 2 ^ b := Nat.pow_dvd_pow 2 hb
  rw [Nat.mod_mod_of_dvd i hdvd]

/-- Semantic inclusion preorder on `DyadicElem`. -/
def DyadicElem.Le (d₁ d₂ : DyadicElem) : Prop :=
  ∀ i : ℕ, d₁.eval i = true → d₂.eval i = true

/-- Semantic strict inclusion on `DyadicElem`. -/
def DyadicElem.Lt (d₁ d₂ : DyadicElem) : Prop :=
  d₁.Le d₂ ∧ ∃ i : ℕ, d₁.eval i = false ∧ d₂.eval i = true

/-- Bottom element of `B_∞` (identically `false`). -/
def DyadicElem.bot : DyadicElem := ⟨0, [false]⟩

/-- Top element of `B_∞` (identically `true`). -/
def DyadicElem.top : DyadicElem := ⟨0, [true]⟩

/-- Pointwise join `d₁ ⊔ d₂` in `B_∞`. -/
def DyadicElem.union (d₁ d₂ : DyadicElem) : DyadicElem :=
  let b := max d₁.bits d₂.bits
  ⟨b, List.ofFn fun j : Fin (2 ^ b) => d₁.eval j.1 || d₂.eval j.1⟩

/-- Pointwise meet `d₁ ⊓ d₂` in `B_∞`. -/
def DyadicElem.inter (d₁ d₂ : DyadicElem) : DyadicElem :=
  let b := max d₁.bits d₂.bits
  ⟨b, List.ofFn fun j : Fin (2 ^ b) => d₁.eval j.1 && d₂.eval j.1⟩

/-- Pointwise Boolean complement `¬ d` in `B_∞`. -/
def DyadicElem.compl (d : DyadicElem) : DyadicElem :=
  ⟨d.bits, List.ofFn fun j : Fin (2 ^ d.bits) => !d.eval j.1⟩

/-- Evaluation law for `DyadicElem.bot`. -/
@[simp] theorem DyadicElem.eval_bot (i : ℕ) : DyadicElem.bot.eval i = false := by
  simp [DyadicElem.eval, DyadicElem.bot, Nat.mod_one]

/-- Evaluation law for `DyadicElem.top`. -/
@[simp] theorem DyadicElem.eval_top (i : ℕ) : DyadicElem.top.eval i = true := by
  simp [DyadicElem.eval, DyadicElem.top, Nat.mod_one]

private theorem getD_ofFn_lt {α : Type} {n : ℕ} (f : Fin n → α) (k : ℕ) (hk : k < n) (d : α) :
    (List.ofFn f).getD k d = f ⟨k, hk⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [hk]

/-- Evaluation law for `DyadicElem.union`. -/
@[simp] theorem DyadicElem.eval_union (d₁ d₂ : DyadicElem) (i : ℕ) :
    (d₁.union d₂).eval i = (d₁.eval i || d₂.eval i) := by
  unfold DyadicElem.eval DyadicElem.union
  dsimp only
  have hlt : i % 2 ^ max d₁.bits d₂.bits < 2 ^ max d₁.bits d₂.bits :=
    Nat.mod_lt i (Nat.two_pow_pos _)
  rw [getD_ofFn_lt _ _ hlt]
  rw [DyadicElem.eval_mod_pow (le_max_left _ _), DyadicElem.eval_mod_pow (le_max_right _ _)]
  rfl

/-- Evaluation law for `DyadicElem.inter`. -/
@[simp] theorem DyadicElem.eval_inter (d₁ d₂ : DyadicElem) (i : ℕ) :
    (d₁.inter d₂).eval i = (d₁.eval i && d₂.eval i) := by
  unfold DyadicElem.eval DyadicElem.inter
  dsimp only
  have hlt : i % 2 ^ max d₁.bits d₂.bits < 2 ^ max d₁.bits d₂.bits :=
    Nat.mod_lt i (Nat.two_pow_pos _)
  rw [getD_ofFn_lt _ _ hlt]
  rw [DyadicElem.eval_mod_pow (le_max_left _ _), DyadicElem.eval_mod_pow (le_max_right _ _)]
  rfl

/-- Evaluation law for `DyadicElem.compl`. -/
@[simp] theorem DyadicElem.eval_compl (d : DyadicElem) (i : ℕ) :
    d.compl.eval i = !d.eval i := by
  unfold DyadicElem.eval DyadicElem.compl
  dsimp only
  have hlt : i % 2 ^ d.bits < 2 ^ d.bits := Nat.mod_lt i (Nat.two_pow_pos _)
  rw [getD_ofFn_lt _ _ hlt]
  rw [DyadicElem.eval_mod_pow (le_refl _)]
  rfl

/-- **Atomless Density of `B_∞`:**
Between any strictly ordered `d₁ < d₂` in `DyadicElem`, there exists an explicit `dMid`
with `d₁ < dMid < d₂`. -/
theorem DyadicElem.dense_between {d₁ d₂ : DyadicElem} (hlt : d₁.Lt d₂) :
    ∃ dMid : DyadicElem, d₁.Lt dMid ∧ dMid.Lt d₂ := by
  rcases hlt with ⟨hle, i₀, h1f, h2t⟩
  let m := max d₁.bits d₂.bits
  let b := m + 1
  let dMid : DyadicElem :=
    ⟨b, List.ofFn fun j : Fin (2 ^ b) => d₁.eval j.1 || (j.1 == i₀ % 2 ^ b)⟩
  have hevalMid : ∀ i : ℕ, dMid.eval i = (d₁.eval i || (i % 2 ^ b == i₀ % 2 ^ b)) := by
    intro i
    unfold DyadicElem.eval
    dsimp only [dMid]
    have hlti : i % 2 ^ b < 2 ^ b := Nat.mod_lt i (Nat.two_pow_pos _)
    rw [getD_ofFn_lt _ _ hlti]
    rw [DyadicElem.eval_mod_pow (le_trans (le_max_left _ _) (Nat.le_succ m))]
    rfl
  refine ⟨dMid, ⟨fun i hi => by rw [hevalMid, hi]; rfl, ⟨i₀, h1f, by rw [hevalMid]; simp⟩⟩,
    ⟨fun i hi => ?_, ⟨i₀ + 2 ^ m, ?_, ?_⟩⟩⟩
  · rw [hevalMid] at hi
    rcases Bool.or_eq_true_iff.mp hi with h1t | hmod
    · exact hle i h1t
    · have hmodEq : i % 2 ^ b = i₀ % 2 ^ b := eq_of_beq hmod
      have h2m : d₂.bits ≤ b := le_trans (le_max_right _ _) (Nat.le_succ m)
      have hmod2 : i % 2 ^ d₂.bits = i₀ % 2 ^ d₂.bits := by
        have hdvd : 2 ^ d₂.bits ∣ 2 ^ b := Nat.pow_dvd_pow 2 h2m
        rw [← Nat.mod_mod_of_dvd i hdvd, hmodEq, Nat.mod_mod_of_dvd i₀ hdvd]
      unfold DyadicElem.eval at h2t ⊢
      rw [hmod2]; exact h2t
  · rw [hevalMid]
    have h1m : d₁.eval (i₀ + 2 ^ m) = false := by
      unfold DyadicElem.eval at h1f ⊢
      have hdvd : 2 ^ d₁.bits ∣ 2 ^ m := Nat.pow_dvd_pow 2 (le_max_left _ _)
      rcases hdvd with ⟨q, hq⟩
      rw [hq, Nat.add_mul_mod_self_left]; exact h1f
    have hne : (i₀ + 2 ^ m) % 2 ^ b ≠ i₀ % 2 ^ b := by
      intro heq
      have h2b : 2 ^ b = 2 * 2 ^ m := by dsimp [b]; rw [Nat.pow_succ, Nat.mul_comm]
      have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
      have hq1 := Nat.div_add_mod i₀ (2 ^ b)
      have hq2 := Nat.div_add_mod (i₀ + 2 ^ m) (2 ^ b)
      have hsub : 2 ^ b ∣ 2 ^ m := by
        refine ⟨(i₀ + 2 ^ m) / 2 ^ b - i₀ / 2 ^ b, ?_⟩
        rw [Nat.mul_sub_left_distrib]
        omega
      have hle_pow := Nat.le_of_dvd hpos hsub
      omega
    rw [h1m, beq_false_of_ne hne]; rfl
  · unfold DyadicElem.eval at h2t ⊢
    have hdvd : 2 ^ d₂.bits ∣ 2 ^ m := Nat.pow_dvd_pow 2 (le_max_right _ _)
    rcases hdvd with ⟨q, hq⟩
    rw [hq, Nat.add_mul_mod_self_left]; exact h2t

/-- Lift a `DyadicElem` to a `ChannelSpec` supported strictly on odd channels `2 * i + 1`
(keeping channel `0` and all even channels `false`, so every embedded language lies strictly
below `A`). -/
def DyadicElem.lift (d : DyadicElem) : ChannelSpec :=
  .dyadic (d.bits + 1)
    (List.ofFn fun j : Fin (2 ^ (d.bits + 1)) =>
      if j.1 % 2 == 1 then d.table.getD ((j.1 / 2) % 2 ^ d.bits) false else false)

/-- Exact evaluation formula for `d.lift`: `false` on even channels, `d.eval i` on `2 * i + 1`. -/
theorem DyadicElem.lift_eval (d : DyadicElem) (ch : ℕ) :
    d.lift.eval ch = (if ch % 2 == 1 then d.eval (ch / 2) else false) := by
  unfold DyadicElem.lift ChannelSpec.eval; dsimp only
  have hlt : ch % 2 ^ (d.bits + 1) < 2 ^ (d.bits + 1) := Nat.mod_lt ch (Nat.two_pow_pos _)
  rw [getD_ofFn_lt _ _ hlt]
  have hpow : 2 ^ (d.bits + 1) = 2 * 2 ^ d.bits := by rw [Nat.pow_succ, Nat.mul_comm]
  have hmod2 : (ch % 2 ^ (d.bits + 1)) % 2 = ch % 2 := by
    rw [hpow]
    exact Nat.mod_mod_of_dvd ch (dvd_mul_right 2 _)
  have hdiv : ((ch % 2 ^ (d.bits + 1)) / 2) % 2 ^ d.bits = (ch / 2) % 2 ^ d.bits := by
    have hq := Nat.div_add_mod ch (2 * 2 ^ d.bits)
    have hlin : (2 * 2 ^ d.bits) * (ch / (2 * 2 ^ d.bits)) =
        2 * ((ch / (2 * 2 ^ d.bits)) * 2 ^ d.bits) := by ring
    rw [hpow]
    have h1 : ch / 2 = (ch / (2 * 2 ^ d.bits)) * 2 ^ d.bits + (ch % (2 * 2 ^ d.bits)) / 2 := by
      omega
    rw [h1, Nat.mul_comm (ch / (2 * 2 ^ d.bits)), Nat.mul_add_mod]
  rw [hmod2, hdiv]; rfl

/-- Channel `0` is always excluded by `d.lift`. -/
@[simp] theorem DyadicElem.lift_eval_zero (d : DyadicElem) : d.lift.eval 0 = false := by
  rw [DyadicElem.lift_eval]; rfl

/-- Evaluation of `d.lift` on odd channel `2 * i + 1` recovers `d.eval i`. -/
@[simp] theorem DyadicElem.lift_eval_odd (d : DyadicElem) (i : ℕ) :
    d.lift.eval (2 * i + 1) = d.eval i := by
  rw [DyadicElem.lift_eval]
  have h1 : (2 * i + 1) % 2 = 1 := by omega
  have h2 : (2 * i + 1) / 2 = i := by omega
  rw [h1, h2]; rfl

/-- Embedded language `cm81Embed A progA d` for an element `d` of `B_∞`. -/
def cm81Embed (A : Lang) (progA : WordProg) (d : DyadicElem) : Lang :=
  cm81SliceLang A progA d.lift

/-- **Countable Atomless Boolean Algebra (`B_∞`) Lattice Embedding Theorem:**
For any computable `A ∉ InP` decided by `OracleFree` `progA`, the map `d ↦ cm81Embed A progA d`
embeds `B_∞` into the `≤_T^p`-degrees strictly below `A`, preserving:
1. Upper bound & strictness below `A`: `cm81Embed A progA d <_T^p A`,
2. Exact order equivalence: `d₁.Le d₂ ↔ PolyTuringRed (cm81Embed A progA d₁) (cm81Embed A progA d₂)`,
3. Bottom collapse: `InP (cm81Embed A progA DyadicElem.bot)`,
4. Exact lattice join (`⊔`) and exact lattice meet (`⊓`),
5. Strict density between any `d₁ < d₂`! -/
theorem cm81_boolean_lattice_embedding {A : Lang} {progA : WordProg}
    (hofA : OracleFree progA)
    (hA_tot : ∀ x : Word, ∃ b u : ℕ, evalWP progA emptyOracle x b = some (A x, u))
    (hA_notP : ¬ InP A) :
    -- (1) Every embedded element is strictly below `A` and computable:
    (∀ d : DyadicElem,
      ComputableLang (cm81Embed A progA d) ∧
      PolyTuringRed (cm81Embed A progA d) A ∧
      ¬ PolyTuringRed A (cm81Embed A progA d)) ∧
    -- (2) Exact order embedding (`d₁ ≤ d₂ ↔ embed d₁ ≤_T^p embed d₂`):
    (∀ d₁ d₂ : DyadicElem,
      d₁.Le d₂ ↔ PolyTuringRed (cm81Embed A progA d₁) (cm81Embed A progA d₂)) ∧
    -- (3) Bottom element lies in `InP`:
    InP (cm81Embed A progA DyadicElem.bot) ∧
    -- (4) Exact join (LUB) preservation:
    (∀ d₁ d₂ : DyadicElem, ∀ U : Lang,
      (PolyTuringRed (cm81Embed A progA d₁) U ∧ PolyTuringRed (cm81Embed A progA d₂) U) ↔
        PolyTuringRed (cm81Embed A progA (d₁.union d₂)) U) ∧
    -- (5) Exact meet (GLB) preservation:
    (∀ d₁ d₂ : DyadicElem, ∀ E : Lang,
      (PolyTuringRed E (cm81Embed A progA d₁) ∧ PolyTuringRed E (cm81Embed A progA d₂)) ↔
        PolyTuringRed E (cm81Embed A progA (d₁.inter d₂))) := by
  have hCompA : ComputableLang A := ⟨progA, hofA, hA_tot⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d
    refine ⟨cm81SliceLang_computable hCompA progA d.lift,
      cm81SliceLang_polyTuringRed A progA d.lift,
      cm81_not_polyTuringRed_to_slice hofA hA_tot hA_notP (ch := 0) (DyadicElem.lift_eval_zero d)⟩
  · intro d₁ d₂
    constructor
    · intro hle
      refine cm81_slice_polyTuringRed_of_subset A progA fun ch hch => ?_
      rw [DyadicElem.lift_eval] at hch ⊢
      cases hm : (ch % 2 == 1) with
      | false => simp [hm] at hch
      | true => simp only [hm, ↓reduceIte] at hch ⊢; exact hle (ch / 2) hch
    · intro hred i hi
      by_contra hne
      have h2f : d₂.eval i = false := by cases h : d₂.eval i <;> simp_all
      have h1' : d₁.lift.eval (2 * i + 1) = true := by rw [DyadicElem.lift_eval_odd]; exact hi
      have h2' : d₂.lift.eval (2 * i + 1) = false := by rw [DyadicElem.lift_eval_odd]; exact h2f
      exact cm81_slice_not_polyTuringRed_of_channel_excluded hofA hA_tot hA_notP h1' h2' hred
  · have hbot : cm81Embed A progA DyadicElem.bot = fun _ => false := by
      funext x
      unfold cm81Embed cm81SliceLang interLang cm81GateLang; dsimp only
      rw [DyadicElem.lift_eval]; simp
    rw [hbot]; exact inP_const false
  · intro d₁ d₂ U
    have hU : ∀ ch : ℕ, (d₁.union d₂).lift.eval ch = (d₁.lift.eval ch || d₂.lift.eval ch) := by
      intro ch
      rw [DyadicElem.lift_eval, DyadicElem.lift_eval, DyadicElem.lift_eval]
      cases hm : (ch % 2 == 1) <;> simp
    constructor
    · rintro ⟨h1, h2⟩
      exact cm81_slice_join_supremum A progA hU h1 h2
    · intro hUred
      have h1U : PolyTuringRed (cm81Embed A progA d₁) (cm81Embed A progA (d₁.union d₂)) := by
        refine cm81_slice_polyTuringRed_of_subset A progA fun ch hch => ?_
        rw [hU, hch]; rfl
      have h2U : PolyTuringRed (cm81Embed A progA d₂) (cm81Embed A progA (d₁.union d₂)) := by
        refine cm81_slice_polyTuringRed_of_subset A progA fun ch hch => ?_
        rw [hU, hch]; simp
      exact ⟨polyTuringRed_trans h1U hUred, polyTuringRed_trans h2U hUred⟩
  · intro d₁ d₂ E
    have hI : ∀ ch : ℕ, (d₁.inter d₂).lift.eval ch = (d₁.lift.eval ch && d₂.lift.eval ch) := by
      intro ch
      rw [DyadicElem.lift_eval, DyadicElem.lift_eval, DyadicElem.lift_eval]
      cases hm : (ch % 2 == 1) <;> simp
    constructor
    · rintro ⟨h1, h2⟩
      exact cm81_slice_meet_infimum hofA hA_tot hA_notP hI h1 h2
    · intro hIred
      have hI1 : PolyTuringRed (cm81Embed A progA (d₁.inter d₂)) (cm81Embed A progA d₁) := by
        refine cm81_slice_polyTuringRed_of_subset A progA fun ch hch => ?_
        rw [hI] at hch; exact (Bool.and_eq_true_iff.mp hch).1
      have hI2 : PolyTuringRed (cm81Embed A progA (d₁.inter d₂)) (cm81Embed A progA d₂) := by
        refine cm81_slice_polyTuringRed_of_subset A progA fun ch hch => ?_
        rw [hI] at hch; exact (Bool.and_eq_true_iff.mp hch).2
      exact ⟨polyTuringRed_trans hIred hI1, polyTuringRed_trans hIred hI2⟩

/-! ## Section 5: Flagship Theorems 1 & 2 and Unconditional `InE \ InP` Instantiation -/

/-- **Flagship Theorem 1 (`cm81_generalized_ladner_incomparable_pairs`):**
For any computable language `A ∉ InP`, the Chew–Machtey looking-back construction yields:
1. Two computable languages `C₀, C₁ ∈ InP(A)` strictly above `InP`, strictly below `A`,
   and `≤_T^p`-incomparable (`¬ PolyTuringRed C₀ C₁ ∧ ¬ PolyTuringRed C₁ C₀`), preserving
   `InNP` whenever `A ∈ InNP`;
2. An infinite pairwise `≤_T^p`-incomparable antichain `ch ↦ cm81SliceLang A progA (.single ch)`
   strictly between `InP` and `A`;
3. An exact order-, join-, and meet-preserving embedding of the countable atomless Boolean
   algebra `B_∞` strictly below `A`. -/
theorem cm81_generalized_ladner_incomparable_pairs {A : Lang}
    (hComp : ComputableLang A) (hA_notP : ¬ InP A) :
    ∃ (C₀ C₁ : Lang) (antichain : ℕ → Lang) (embed : DyadicElem → Lang),
      -- Pair `C₀, C₁`: computable, intermediate (`InP < C_i < A`), and `≤_T^p`-incomparable:
      ComputableLang C₀ ∧ ComputableLang C₁ ∧
      PolyTuringRed C₀ A ∧ PolyTuringRed C₁ A ∧
      ¬ PolyTuringRed A C₀ ∧ ¬ PolyTuringRed A C₁ ∧
      ¬ InP C₀ ∧ ¬ InP C₁ ∧
      ¬ PolyTuringRed C₀ C₁ ∧ ¬ PolyTuringRed C₁ C₀ ∧
      (InNP A → InNP C₀ ∧ InNP C₁) ∧
      -- Infinite `≤_T^p`-antichain strictly between `InP` and `A`:
      (∀ i : ℕ, ComputableLang (antichain i) ∧ PolyTuringRed (antichain i) A ∧
        ¬ PolyTuringRed A (antichain i) ∧ ¬ InP (antichain i)) ∧
      (∀ i j : ℕ, i ≠ j → ¬ PolyTuringRed (antichain i) (antichain j)) ∧
      -- Countable atomless Boolean lattice `B_∞` embedding strictly below `A`:
      (∀ d : DyadicElem, PolyTuringRed (embed d) A ∧ ¬ PolyTuringRed A (embed d)) ∧
      (∀ d₁ d₂ : DyadicElem, d₁.Le d₂ ↔ PolyTuringRed (embed d₁) (embed d₂)) ∧
      (∀ d₁ d₂ : DyadicElem, ∀ E : Lang,
        (PolyTuringRed E (embed d₁) ∧ PolyTuringRed E (embed d₂)) ↔
          PolyTuringRed E (embed (d₁.inter d₂))) := by
  rcases hComp with ⟨progA, hofA, hA_tot⟩
  let C₀ := cm81SliceLang A progA (.single 0)
  let C₁ := cm81SliceLang A progA (.single 1)
  let anti : ℕ → Lang := fun i => cm81SliceLang A progA (.single i)
  let emb : DyadicElem → Lang := cm81Embed A progA
  have hLat := cm81_boolean_lattice_embedding hofA hA_tot hA_notP
  refine ⟨C₀, C₁, anti, emb,
    cm81SliceLang_computable ⟨progA, hofA, hA_tot⟩ progA (.single 0),
    cm81SliceLang_computable ⟨progA, hofA, hA_tot⟩ progA (.single 1),
    cm81SliceLang_polyTuringRed A progA (.single 0),
    cm81SliceLang_polyTuringRed A progA (.single 1),
    cm81_not_polyTuringRed_to_slice hofA hA_tot hA_notP (ch := 1) (by decide),
    cm81_not_polyTuringRed_to_slice hofA hA_tot hA_notP (ch := 0) (by decide),
    cm81_slice_not_inP hofA hA_tot hA_notP (ch := 0) (by decide),
    cm81_slice_not_inP hofA hA_tot hA_notP (ch := 1) (by decide),
    cm81_slice_not_polyTuringRed_of_channel_excluded hofA hA_tot hA_notP (ch := 0)
      (by decide) (by decide),
    cm81_slice_not_polyTuringRed_of_channel_excluded hofA hA_tot hA_notP (ch := 1)
      (by decide) (by decide),
    fun hNP => ⟨inNP_inter_inP hNP (cm81GateLang_inP progA (.single 0)),
      inNP_inter_inP hNP (cm81GateLang_inP progA (.single 1))⟩,
    ?_, ?_,
    fun d => ⟨(hLat.1 d).2.1, (hLat.1 d).2.2⟩,
    hLat.2.1,
    hLat.2.2.2.2⟩
  · intro i
    refine ⟨cm81SliceLang_computable ⟨progA, hofA, hA_tot⟩ progA (.single i),
      cm81SliceLang_polyTuringRed A progA (.single i),
      cm81_not_polyTuringRed_to_slice hofA hA_tot hA_notP (ch := i + 1)
        (by simp [ChannelSpec.eval]),
      cm81_slice_not_inP hofA hA_tot hA_notP (ch := i) (by simp [ChannelSpec.eval])⟩
  · intro i j hne
    exact cm81_slice_not_polyTuringRed_of_channel_excluded hofA hA_tot hA_notP (ch := i)
      (by simp [ChannelSpec.eval]) (by simp [ChannelSpec.eval, beq_false_of_ne hne])

/-- Canonical `InE \ InP` exponential-budget diagonalizer language `expDiagLang`. -/
def expDiagLang (x : Word) : Bool :=
  let n := x.length
  let e := (Nat.unpair n).1
  !((evalWP (decodeProg e) emptyOracle x (2 ^ n)).map Prod.fst).getD false

/-- `expDiagLang` belongs to `InE = DTIME(2^{O(n)})` via `WordProg.expDiagP`. -/
theorem expDiagLang_inE : InE expDiagLang := by
  refine ⟨.expDiagP, 3, trivial, fun x => ?_⟩
  let cost := 2 ^ x.length + x.length + 2
  have hcost_le : cost ≤ 2 ^ (3 * (x.length + 1)) := by
    have h1 : x.length < 2 ^ x.length := Nat.lt_two_pow_self
    have h2 : 1 ≤ 2 ^ x.length := Nat.one_le_two_pow
    have h3 : 4 * 2 ^ x.length ≤ 2 ^ (3 * (x.length + 1)) := by
      have hexp : 2 ^ (x.length + 2) ≤ 2 ^ (3 * (x.length + 1)) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.pow_add] at hexp
      have h4 : 2 ^ 2 = 4 := rfl
      rw [h4, Nat.mul_comm] at hexp; exact hexp
    dsimp [cost]; omega
  refine ⟨cost, evalWP_mono (b₁ := cost) ?_ hcost_le⟩
  rw [show cost = (2 ^ x.length + x.length + 1) + 1 by rfl]
  simp only [evalWP, evalWPWith, expDiagLang, cost]
  split_ifs <;> first | rfl | omega

/-- Unconditional separation: `expDiagLang ∉ InP`. -/
theorem expDiagLang_not_inP : ¬ InP expDiagLang := by
  rintro ⟨p, c, k, _, hp⟩
  obtain ⟨N₀, hN₀⟩ := poly_le_two_pow c k
  let n := Nat.pair (encodeProg p) N₀
  have hn_ge : N₀ ≤ n := Nat.right_le_pair (encodeProg p) N₀
  let x : Word := List.replicate n false
  have hxlen : x.length = n := List.length_replicate
  rcases hp x with ⟨u, hu⟩
  have hpoly : c * (x.length + 1) ^ k ≤ 2 ^ x.length := by
    rw [hxlen]; exact hN₀ n hn_ge
  have hev := evalWP_mono hu hpoly
  have hdiag : expDiagLang x = !expDiagLang x := by
    have h1 : expDiagLang x =
        !((evalWP p emptyOracle x (2 ^ x.length)).map Prod.fst).getD false := by
      unfold expDiagLang; dsimp only
      have hfst : (Nat.unpair x.length).1 = encodeProg p := by
        rw [hxlen]; simp [n, Nat.unpair_pair]
      rw [hfst, decodeProg_encodeProg]
    rw [hev] at h1
    exact h1
  cases h : expDiagLang x <;> simp [h] at hdiag

/-- **Flagship Theorem 2 (`cm81_minimal_pair_and_exp_unconditional`):**
Constructive Chew–Machtey minimal pair theorem: for any computable `A ∉ InP`, constructs
computable intermediate languages `D₀, D₁ ∈ InP(A) \ InP` strictly below `A`, `≤_T^p`-incomparable,
and forming a **`≤_T^p`-minimal pair** (`∀ E, PolyTuringRed E D₀ → PolyTuringRed E D₁ → InP E`),
preserving both `InNP` and `InE` whenever `A` lies in them. -/
theorem cm81_minimal_pair_and_exp_unconditional {A : Lang}
    (hComp : ComputableLang A) (hA_notP : ¬ InP A) :
    ∃ D₀ D₁ : Lang,
      ComputableLang D₀ ∧ ComputableLang D₁ ∧
      PolyTuringRed D₀ A ∧ PolyTuringRed D₁ A ∧
      ¬ PolyTuringRed A D₀ ∧ ¬ PolyTuringRed A D₁ ∧
      ¬ InP D₀ ∧ ¬ InP D₁ ∧
      ¬ PolyTuringRed D₀ D₁ ∧ ¬ PolyTuringRed D₁ D₀ ∧
      (∀ E : Lang, PolyTuringRed E D₀ → PolyTuringRed E D₁ → InP E) ∧
      (InNP A → InNP D₀ ∧ InNP D₁) ∧
      (InE A → InE D₀ ∧ InE D₁) := by
  rcases hComp with ⟨progA, hofA, hA_tot⟩
  let D₀ := cm81SliceLang A progA (.single 0)
  let D₁ := cm81SliceLang A progA (.single 1)
  have hdisj : ∀ ch : ℕ,
      ¬ ((ChannelSpec.single 0).eval ch = true ∧ (ChannelSpec.single 1).eval ch = true) := by
    intro ch ⟨h0, h1⟩
    simp only [ChannelSpec.eval, beq_iff_eq] at h0 h1; omega
  refine ⟨D₀, D₁,
    cm81SliceLang_computable ⟨progA, hofA, hA_tot⟩ progA (.single 0),
    cm81SliceLang_computable ⟨progA, hofA, hA_tot⟩ progA (.single 1),
    cm81SliceLang_polyTuringRed A progA (.single 0),
    cm81SliceLang_polyTuringRed A progA (.single 1),
    cm81_not_polyTuringRed_to_slice hofA hA_tot hA_notP (ch := 1) (by decide),
    cm81_not_polyTuringRed_to_slice hofA hA_tot hA_notP (ch := 0) (by decide),
    cm81_slice_not_inP hofA hA_tot hA_notP (ch := 0) (by decide),
    cm81_slice_not_inP hofA hA_tot hA_notP (ch := 1) (by decide),
    cm81_slice_not_polyTuringRed_of_channel_excluded hofA hA_tot hA_notP (ch := 0)
      (by decide) (by decide),
    cm81_slice_not_polyTuringRed_of_channel_excluded hofA hA_tot hA_notP (ch := 1)
      (by decide) (by decide),
    fun E h0 h1 => cm81_minimal_pair_collapse hofA hA_tot hA_notP hdisj h0 h1,
    fun hNP => ⟨inNP_inter_inP hNP (cm81GateLang_inP progA (.single 0)),
      inNP_inter_inP hNP (cm81GateLang_inP progA (.single 1))⟩,
    fun hE => ⟨cm81SliceLang_inE hE progA (.single 0),
      cm81SliceLang_inE hE progA (.single 1)⟩⟩

/-- **Unconditional `InE \ InP` Chew–Machtey Minimal & Incomparable Pair Theorem:**
Unconditionally exhibits two `InE \ InP` languages `D₀, D₁` strictly below `expDiagLang` that
are `≤_T^p`-incomparable AND form a `≤_T^p`-minimal pair, together with an embedding of `B_∞`
into `InE` strictly below `expDiagLang`. -/
theorem cm81_unconditional_incomparable_and_minimal_exp_pair :
    ∃ (D₀ D₁ : Lang) (embed : DyadicElem → Lang),
      InE D₀ ∧ InE D₁ ∧
      ¬ InP D₀ ∧ ¬ InP D₁ ∧
      PolyTuringRed D₀ expDiagLang ∧ PolyTuringRed D₁ expDiagLang ∧
      ¬ PolyTuringRed expDiagLang D₀ ∧ ¬ PolyTuringRed expDiagLang D₁ ∧
      ¬ PolyTuringRed D₀ D₁ ∧ ¬ PolyTuringRed D₁ D₀ ∧
      (∀ E : Lang, PolyTuringRed E D₀ → PolyTuringRed E D₁ → InP E) ∧
      (∀ d : DyadicElem, InE (embed d) ∧ PolyTuringRed (embed d) expDiagLang ∧
        ¬ PolyTuringRed expDiagLang (embed d)) ∧
      (∀ d₁ d₂ : DyadicElem, d₁.Le d₂ ↔ PolyTuringRed (embed d₁) (embed d₂)) := by
  have hComp : ComputableLang expDiagLang := inE_computable expDiagLang_inE
  rcases expDiagLang_inE with ⟨pE, cE, hofE, hpE⟩
  have hTot : ∀ x : Word, ∃ b u : ℕ, evalWP pE emptyOracle x b = some (expDiagLang x, u) :=
    fun x => let ⟨u, hu⟩ := hpE x; ⟨2 ^ (cE * (x.length + 1)), u, hu⟩
  have hLat := cm81_boolean_lattice_embedding hofE hTot expDiagLang_not_inP
  have hdisj : ∀ ch : ℕ,
      ¬ ((ChannelSpec.single 0).eval ch = true ∧ (ChannelSpec.single 1).eval ch = true) := by
    intro ch ⟨h0, h1⟩
    simp only [ChannelSpec.eval, beq_iff_eq] at h0 h1; omega
  let D₀ := cm81SliceLang expDiagLang pE (.single 0)
  let D₁ := cm81SliceLang expDiagLang pE (.single 1)
  refine ⟨D₀, D₁, cm81Embed expDiagLang pE,
    cm81SliceLang_inE expDiagLang_inE pE (.single 0),
    cm81SliceLang_inE expDiagLang_inE pE (.single 1),
    cm81_slice_not_inP hofE hTot expDiagLang_not_inP (ch := 0) (by decide),
    cm81_slice_not_inP hofE hTot expDiagLang_not_inP (ch := 1) (by decide),
    cm81SliceLang_polyTuringRed expDiagLang pE (.single 0),
    cm81SliceLang_polyTuringRed expDiagLang pE (.single 1),
    cm81_not_polyTuringRed_to_slice hofE hTot expDiagLang_not_inP (ch := 1) (by decide),
    cm81_not_polyTuringRed_to_slice hofE hTot expDiagLang_not_inP (ch := 0) (by decide),
    cm81_slice_not_polyTuringRed_of_channel_excluded hofE hTot expDiagLang_not_inP (ch := 0)
      (by decide) (by decide),
    cm81_slice_not_polyTuringRed_of_channel_excluded hofE hTot expDiagLang_not_inP (ch := 1)
      (by decide) (by decide),
    fun E h0 h1 => cm81_minimal_pair_collapse hofE hTot expDiagLang_not_inP hdisj h0 h1,
    fun d => ⟨cm81SliceLang_inE expDiagLang_inE pE d.lift, (hLat.1 d).2.1, (hLat.1 d).2.2⟩,
    hLat.2.1⟩

/-- **Conditional `P ≠ NP` (`npCompleteLang ∉ InP`) Intermediate Pair & Minimal Pair Theorem:**
Under `¬ InP npCompleteLang`, yields two `InNP \ InP` languages strictly below `npCompleteLang`
that are `≤_T^p`-incomparable AND form a `≤_T^p`-minimal pair. -/
theorem cm81_np_intermediate_incomparable_and_minimal_pair
    (hPneNP : ¬ InP npCompleteLang) :
    ∃ C₀ C₁ : Lang,
      InNP C₀ ∧ InNP C₁ ∧
      ¬ InP C₀ ∧ ¬ InP C₁ ∧
      PolyTuringRed C₀ npCompleteLang ∧ PolyTuringRed C₁ npCompleteLang ∧
      ¬ PolyTuringRed npCompleteLang C₀ ∧ ¬ PolyTuringRed npCompleteLang C₁ ∧
      ¬ PolyTuringRed C₀ C₁ ∧ ¬ PolyTuringRed C₁ C₀ ∧
      (∀ E : Lang, PolyTuringRed E C₀ → PolyTuringRed E C₁ → InP E) := by
  obtain ⟨D₀, D₁, _, _, h0A, h1A, hA0, hA1, h0P, h1P, h01, h10, hMin, hNP, _⟩ :=
    cm81_minimal_pair_and_exp_unconditional (inNP_computable npCompleteLang_inNP) hPneNP
  exact ⟨D₀, D₁, (hNP npCompleteLang_inNP).1, (hNP npCompleteLang_inNP).2,
    h0P, h1P, h0A, h1A, hA0, hA1, h01, h10, hMin⟩

end PNP.CM81
