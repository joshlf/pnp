/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FS88QueryHidingFoolingCore

/-!
# Non-Relativization Barrier for `IP = PSPACE`: `∃ A, co-NP^A ⊄ IP^A` (Fortnow–Sipser 1988)

This module proves the main diagonalization theorem, sharpness boundaries, `NP^A ⊆ IP^A`
relativization asymmetry, and kernel-checked finite witnesses for Lance Fortnow and Michael
Sipser, *"Are there interactive protocols for co-NP languages?"*, *Information Processing
Letters* 28(5):249–251 (August 1988), `doi:10.1016/0020-0190(88)90199-8`.

## Core Results

1. **Elementary Exponential-Beats-Polynomial Threshold (`three_mul_poly_lt_two_pow`):**
   - Explicit computable threshold `polyExpThreshold c d` guaranteeing
     `3 * (c * (n + 1) ^ d) < 2 ^ n` for all `n ≥ polyExpThreshold c d`.
2. **Staged Diagonal Oracle Construction (`diagOracle`, `fsOracle`):**
   - Strictly separated length stages `n_0 < n_1 < n_2 < ...` with `n_e` exceeding all
     earlier maximum query lengths `maxQueryLen (n_j)` (`j < e`) and satisfying
     `3 * q_e(n_e) < 2 ^ n_e`.
   - At each stage `e`, either leave length `n_e` empty (defeating completeness of `enumV e`)
     or insert the rarely-queried witness `w* = findMinHitWord ...` (defeating soundness of
     `enumV e` via `fooling_refutes_soundness`).
3. **Flagship Theorem 1 (`fortnow_sipser_1988_coNP_not_in_IP` & Corollaries):**
   - `CoUnaryLang fsOracle ∈ InOracleCoNP fsOracle` and
     `CoUnaryLang fsOracle ∉ InOracleIP fsOracle`.
   - Immediate consequences: `co-NP^{fsOracle} ⊄ IP^{fsOracle}`,
     `PSPACE^{fsOracle} ⊄ IP^{fsOracle}`, and `IP^{fsOracle} ≠ PSPACE^{fsOracle}`.
4. **Flagship Theorem 2 (Sharpness, `NP^A ⊆ IP^A` Asymmetry, and `decide` Witnesses):**
   - **Exponential-Query Sharpness (`exp_query_verifier_decides_coUnary`):** A deterministic
     verifier with `queryBound n = 2 ^ n` decides `CoUnaryLang A` with zero error for every
     oracle `A`.
   - **`NP^A ⊆ IP^A` Relativization (`np_relativizes_inside_ip`, `unaryLang_mem_np_inter_ip`):**
     Every language in `NP^A` (in particular `UnaryLang A`) lies in `IP^A` with zero error
     via a 1-round Merlin–Arthur protocol, exhibiting the exact polarity asymmetry with
     `co-NP^A`.
   - **Kernel-Checked `decide` Witnesses (`witness_n3_fortnow_sipser_decide`,
     `witness_n4_fortnow_sipser_decide`):** Explicit interactive verifiers at `n = 3`
     (`q = 2`, `3 * 2 = 6 < 8`) and `n = 4` (`q = 4`, `3 * 4 = 12 < 16`) verified directly by
     `decide` in the Lean kernel.
-/

namespace PNP.FS88

/-! ## Section 1: Elementary Exponential-Beats-Polynomial Threshold -/

/-- Elementary exponential lower bound `m + 1 ≤ 2 ^ m` for every natural number `m`. -/
theorem add_one_le_two_pow (m : ℕ) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.pow_succ, Nat.mul_two]
    omega

/-- Explicit computable threshold `N = polyExpThreshold c d` beyond which
`3 * (c * (n + 1) ^ d) < 2 ^ n`. -/
def polyExpThreshold (c d : ℕ) : ℕ :=
  2 * (3 * c * (2 * d + 2) ^ d + 1)

/-- Elementary pure-`ℕ` proof that exponential `2 ^ n` strictly dominates `3 * (c * (n + 1) ^ d)`
for all `n ≥ polyExpThreshold c d`. -/
theorem three_mul_poly_lt_two_pow (c d n : ℕ) (hn : polyExpThreshold c d ≤ n) :
    3 * (c * (n + 1) ^ d) < 2 ^ n := by
  set s : ℕ := 2 * d + 2
  have hs_pos : 0 < s := by omega
  have hdiv_bound : n + 1 ≤ s * (n / s + 1) := by
    have hmod : n % s < s := Nat.mod_lt n hs_pos
    have hdm : s * (n / s) + n % s = n := Nat.div_add_mod n s
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hpow1 : (n + 1) ^ d ≤ s ^ d * (n / s + 1) ^ d := by
    calc (n + 1) ^ d
        ≤ (s * (n / s + 1)) ^ d := Nat.pow_le_pow_left hdiv_bound d
      _ = s ^ d * (n / s + 1) ^ d := Nat.mul_pow s (n / s + 1) d
  have hpow2 : (n / s + 1) ^ d ≤ 2 ^ (d * (n / s)) := by
    calc (n / s + 1) ^ d
        ≤ (2 ^ (n / s)) ^ d := Nat.pow_le_pow_left (add_one_le_two_pow (n / s)) d
      _ = 2 ^ ((n / s) * d) := (Nat.pow_mul 2 (n / s) d).symm
      _ = 2 ^ (d * (n / s)) := by rw [Nat.mul_comm]
  have hhalf : d * (n / s) ≤ n / 2 := by
    have hmul : 2 * (d * (n / s)) ≤ n := by
      have h1 : 2 * (d * (n / s)) = (2 * d) * (n / s) := by
        rw [Nat.mul_assoc]
      have h2 : (2 * d) * (n / s) ≤ s * (n / s) := Nat.mul_le_mul_right (n / s) (by omega)
      have h3 : s * (n / s) ≤ n := Nat.mul_div_le n s
      omega
    omega
  have hpow3 : 2 ^ (d * (n / s)) ≤ 2 ^ (n / 2) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) hhalf
  have hstep : 3 * (c * (n + 1) ^ d) ≤ (3 * c * s ^ d) * 2 ^ (n / 2) := by
    have hcomb : (n + 1) ^ d ≤ s ^ d * 2 ^ (n / 2) :=
      le_trans hpow1 (le_trans (Nat.mul_le_mul_left _ hpow2) (Nat.mul_le_mul_left _ hpow3))
    calc 3 * (c * (n + 1) ^ d)
        ≤ 3 * (c * (s ^ d * 2 ^ (n / 2))) :=
          Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left c hcomb)
      _ = (3 * c * s ^ d) * 2 ^ (n / 2) := by
          ac_rfl
  have hrem_ge : 3 * c * s ^ d + 1 ≤ n - n / 2 := by
    have hn' : 2 * (3 * c * s ^ d + 1) ≤ n := hn
    omega
  have hcoef_lt : 3 * c * s ^ d < 2 ^ (n - n / 2) := by
    have h1 : 3 * c * s ^ d + 1 ≤ 2 ^ (3 * c * s ^ d) := add_one_le_two_pow _
    have h2 : 2 ^ (3 * c * s ^ d) ≤ 2 ^ (n - n / 2) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega
  have htwo_pos : 0 < 2 ^ (n / 2) := Nat.pow_pos (by decide : 0 < 2)
  calc 3 * (c * (n + 1) ^ d)
      ≤ (3 * c * s ^ d) * 2 ^ (n / 2) := hstep
    _ < 2 ^ (n - n / 2) * 2 ^ (n / 2) := Nat.mul_lt_mul_of_pos_right hcoef_lt htwo_pos
    _ = 2 ^ ((n - n / 2) + n / 2) := (Nat.pow_add 2 _ _).symm
    _ = 2 ^ n := by
        congr 1
        have hle : n / 2 ≤ n := Nat.div_le_self n 2
        omega

/-! ## Section 2: Parametric Staged Diagonalization Oracle Construction -/

/-- Recursive stage schedule producing `(n_e, maxQ_e)` where `n_e` is strictly increasing,
satisfies `thresh e ≤ n_e`, and strictly exceeds `maxQ_{e-1}` (the running maximum of all
previous stage lengths and query-length bounds). -/
def stagePair (enum : ℕ → OracleIPVerifier) (thresh : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 =>
    let n0 := max 1 (thresh 0)
    (n0, max n0 ((enum 0).maxQueryLen n0))
  | e + 1 =>
    let prevMax := (stagePair enum thresh e).2
    let ne := max (prevMax + 1) (thresh (e + 1))
    (ne, max ne (max prevMax ((enum (e + 1)).maxQueryLen ne)))

/-- Input length `n_e` diagonalized at stage `e`. -/
def stageLen (enum : ℕ → OracleIPVerifier) (thresh : ℕ → ℕ) (e : ℕ) : ℕ :=
  (stagePair enum thresh e).1

/-- Running upper bound on all stage lengths `n_j` and maximum query lengths
`(enum j).maxQueryLen n_j` for `j ≤ e`. -/
def stageMaxQ (enum : ℕ → OracleIPVerifier) (thresh : ℕ → ℕ) (e : ℕ) : ℕ :=
  (stagePair enum thresh e).2

/-- Every stage length satisfies `thresh e ≤ stageLen enum thresh e`. -/
theorem thresh_le_stageLen (enum : ℕ → OracleIPVerifier) (thresh : ℕ → ℕ) (e : ℕ) :
    thresh e ≤ stageLen enum thresh e := by
  cases e with
  | zero => exact le_max_right _ _
  | succ e => exact le_max_right _ _

/-- Every stage length is bounded by its running maximum `stageMaxQ`. -/
theorem stageLen_le_stageMaxQ (enum : ℕ → OracleIPVerifier) (thresh : ℕ → ℕ) (e : ℕ) :
    stageLen enum thresh e ≤ stageMaxQ enum thresh e := by
  cases e with
  | zero => exact le_max_left _ _
  | succ e => exact le_max_left _ _

/-- Every stage's maximum query length is bounded by `stageMaxQ`. -/
theorem maxQueryLen_le_stageMaxQ (enum : ℕ → OracleIPVerifier) (thresh : ℕ → ℕ) (e : ℕ) :
    (enum e).maxQueryLen (stageLen enum thresh e) ≤ stageMaxQ enum thresh e := by
  cases e with
  | zero => exact le_max_right _ _
  | succ e => exact le_trans (le_max_right _ _) (le_max_right _ _)

/-- `stageMaxQ` is monotone in the stage index. -/
theorem stageMaxQ_mono (enum : ℕ → OracleIPVerifier) (thresh : ℕ → ℕ) :
    ∀ {i j : ℕ}, i ≤ j → stageMaxQ enum thresh i ≤ stageMaxQ enum thresh j := by
  intro i j hij
  induction hij with
  | refl => exact le_rfl
  | @step m _ ih =>
    have hstep : stageMaxQ enum thresh m ≤ stageMaxQ enum thresh (m + 1) :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    exact le_trans ih hstep

/-- Every earlier running bound `stageMaxQ i` is strictly below every later stage length
`stageLen j` (`i < j`). -/
theorem stageMaxQ_lt_stageLen (enum : ℕ → OracleIPVerifier) (thresh : ℕ → ℕ) {i j : ℕ}
    (hij : i < j) :
    stageMaxQ enum thresh i < stageLen enum thresh j := by
  cases j with
  | zero => omega
  | succ j =>
    have hle : i ≤ j := Nat.lt_succ_iff.mp hij
    have hm := stageMaxQ_mono enum thresh hle
    have hnext : stageMaxQ enum thresh j + 1 ≤ stageLen enum thresh (j + 1) := le_max_left _ _
    omega

/-- Stage lengths are strictly increasing. -/
theorem stageLen_strictMono (enum : ℕ → OracleIPVerifier) (thresh : ℕ → ℕ) :
    StrictMono (stageLen enum thresh) := fun _ _ hij =>
  lt_of_le_of_lt (stageLen_le_stageMaxQ enum thresh _) (stageMaxQ_lt_stageLen enum thresh hij)

/-- Every stage length satisfies `e + 1 ≤ stageLen enum thresh e`. -/
theorem succ_le_stageLen (enum : ℕ → OracleIPVerifier) (thresh : ℕ → ℕ) (e : ℕ) :
    e + 1 ≤ stageLen enum thresh e := by
  induction e with
  | zero => exact le_max_left 1 _
  | succ e ih =>
    have hlt : stageLen enum thresh e < stageLen enum thresh (e + 1) :=
      stageLen_strictMono enum thresh (Nat.lt_succ_self e)
    omega

/-- Staged oracle approximation `A_e` built after diagonalizing stages `0 .. e - 1`. -/
noncomputable def stageOracle (enum : ℕ → OracleIPVerifier) (thresh : ℕ → ℕ) : ℕ → Oracle
  | 0 => emptyOracle
  | e + 1 =>
    let A := stageOracle enum thresh e
    let n := stageLen enum thresh e
    letI := Classical.dec (∃ P : Prover, (2 : ℚ) / 3 ≤ acceptProb (enum e) P A (unaryWord n))
    if h : ∃ P : Prover, (2 : ℚ) / 3 ≤ acceptProb (enum e) P A (unaryWord n) then
      insertOracle A (findMinHitWord (enum e) (Classical.choose h) A (unaryWord n) n)
    else
      A

/-- Stage `e` modifies the oracle only at words of length `stageLen enum thresh e`. -/
theorem stageOracle_succ_eq_of_ne_stageLen (enum : ℕ → OracleIPVerifier) (thresh : ℕ → ℕ)
    (e : ℕ) {w : Word} (hw : w.length ≠ stageLen enum thresh e) :
    stageOracle enum thresh (e + 1) w = stageOracle enum thresh e w := by
  classical
  simp only [stageOracle]
  split_ifs with h
  · apply insertOracle_ne
    intro heq
    apply hw
    rw [heq]
    exact findMinHitWord_length _ _ _ _ _
  · rfl

/-- Once `w.length < stageLen enum thresh k`, no stage `≥ k` ever modifies the answer at `w`. -/
theorem stageOracle_eq_of_lt_stageLen (enum : ℕ → OracleIPVerifier) (thresh : ℕ → ℕ)
    {k m : ℕ} (hkm : k ≤ m) {w : Word} (hw : w.length < stageLen enum thresh k) :
    stageOracle enum thresh m w = stageOracle enum thresh k w := by
  induction hkm with
  | refl => rfl
  | step hle ih =>
    rename_i j
    have hlt : w.length < stageLen enum thresh j :=
      lt_of_lt_of_le hw ((stageLen_strictMono enum thresh).monotone hle)
    rw [stageOracle_succ_eq_of_ne_stageLen enum thresh j (Nat.ne_of_lt hlt), ih]

/-- Before stage `e`, `stageOracle enum thresh e` answers `false` on every word of length
at least `stageLen enum thresh e`. -/
theorem stageOracle_empty_ge (enum : ℕ → OracleIPVerifier) (thresh : ℕ → ℕ) :
    ∀ (e : ℕ) (w : Word), stageLen enum thresh e ≤ w.length →
      stageOracle enum thresh e w = false := by
  intro e
  induction e with
  | zero =>
    intro _ _
    rfl
  | succ e ih =>
    intro w hw
    have hlt : stageLen enum thresh e < w.length :=
      lt_of_lt_of_le (stageLen_strictMono enum thresh (Nat.lt_succ_self e)) hw
    rw [stageOracle_succ_eq_of_ne_stageLen enum thresh e (Nat.ne_of_gt hlt)]
    exact ih w (Nat.le_of_lt hlt)

/-- Limit diagonal oracle `diagOracle enum thresh`: evaluates `w` at stage `w.length`,
after which every stage `j ≥ w.length` has `stageLen j > w.length` and never touches `w`. -/
noncomputable def diagOracle (enum : ℕ → OracleIPVerifier) (thresh : ℕ → ℕ) (w : Word) : Bool :=
  stageOracle enum thresh w.length w

/-- **Stage Stabilization Lemma:** For every word `w` with `w.length ≤ stageMaxQ e`,
the final diagonal oracle `diagOracle` agrees with `stageOracle (e + 1)` at `w`. -/
theorem diagOracle_eq_stageOracle_succ (enum : ℕ → OracleIPVerifier) (thresh : ℕ → ℕ)
    (e : ℕ) {w : Word} (hw : w.length ≤ stageMaxQ enum thresh e) :
    diagOracle enum thresh w = stageOracle enum thresh (e + 1) w := by
  unfold diagOracle
  let m := max w.length (e + 1)
  have h1 : w.length < stageLen enum thresh w.length := by
    have := succ_le_stageLen enum thresh w.length; omega
  have h2 : w.length < stageLen enum thresh (e + 1) :=
    lt_of_le_of_lt hw (stageMaxQ_lt_stageLen enum thresh (Nat.lt_succ_self e))
  have hm1 := stageOracle_eq_of_lt_stageLen enum thresh (le_max_left w.length (e + 1)) h1
  have hm2 := stageOracle_eq_of_lt_stageLen enum thresh (le_max_right w.length (e + 1)) h2
  exact hm1.symm.trans hm2

/-- **Parametric Diagonalization Theorem (`diagOracle_defeats_stage`):**
For any enumeration `enum : ℕ → OracleIPVerifier` and threshold `thresh : ℕ → ℕ` such that
`3 * (enum e).queryBound n < 2 ^ n` for all `n ≥ thresh e`, stage `e` unconditionally defeats
`enum e` on `CoUnaryLang (diagOracle enum thresh)`. -/
theorem diagOracle_defeats_stage (enum : ℕ → OracleIPVerifier) (thresh : ℕ → ℕ)
    (hsub : ∀ e n, thresh e ≤ n → 3 * (enum e).queryBound n < 2 ^ n) (e : ℕ) :
    ¬ DecidesInOracleIP (enum e) (diagOracle enum thresh)
        (CoUnaryLang (diagOracle enum thresh)) := by
  intro hDec
  set A_e := stageOracle enum thresh e
  set A_next := stageOracle enum thresh (e + 1)
  set A_lim := diagOracle enum thresh
  set n_e := stageLen enum thresh e
  have hAgree_q : ∀ w : Word, w.length ≤ (enum e).maxQueryLen (unaryWord n_e).length →
      A_lim w = A_next w := by
    intro w hw
    rw [unaryWord_length] at hw
    exact diagOracle_eq_stageOracle_succ enum thresh e
      (le_trans hw (maxQueryLen_le_stageMaxQ enum thresh e))
  have hAgree_n : ∀ w : Word, w.length = n_e → A_lim w = A_next w := by
    intro w hw
    exact diagOracle_eq_stageOracle_succ enum thresh e
      (hw ▸ stageLen_le_stageMaxQ enum thresh e)
  have hProb_eq : ∀ P : Prover,
      acceptProb (enum e) P A_lim (unaryWord n_e) =
        acceptProb (enum e) P A_next (unaryWord n_e) := fun P =>
    acceptProb_eq_of_oracle_agree_le_len (enum e) P A_next A_lim (unaryWord n_e) hAgree_q
  by_cases hEx : ∃ P : Prover, (2 : ℚ) / 3 ≤ acceptProb (enum e) P A_e (unaryWord n_e)
  · -- Case 2: Some prover achieves ≥ 2/3 on A_e. Insert rarely-queried w* to kill soundness!
    set P := Classical.choose hEx
    have hP : (2 : ℚ) / 3 ≤ acceptProb (enum e) P A_e (unaryWord n_e) :=
      Classical.choose_spec hEx
    have hAnext_eq : A_next = insertOracle A_e (findMinHitWord (enum e) P A_e (unaryWord n_e) n_e) := by
      change stageOracle enum thresh (e + 1) = _
      unfold stageOracle
      dsimp only
      split_ifs with h'
      · rfl
      · exact False.elim (h' hEx)
    have hq_lt : 3 * (enum e).queryBound n_e < 2 ^ n_e :=
      hsub e n_e (thresh_le_stageLen enum thresh e)
    have hfool := fooling_refutes_soundness (enum e) P A_e n_e hq_lt hP
    set wStar := findMinHitWord (enum e) P A_e (unaryWord n_e) n_e
    have hwStar_len : wStar.length = n_e := hfool.1
    have hNotMem : ¬ CoUnaryLang A_lim (unaryWord n_e) := by
      intro hmem
      have hfalse : A_lim wStar = false :=
        (mem_coUnaryLang_unaryWord A_lim n_e).mp hmem wStar hwStar_len
      rw [hAgree_n wStar hwStar_len, hAnext_eq, insertOracle_self] at hfalse
      exact Bool.noConfusion hfalse
    have hSound : acceptProb (enum e) P A_lim (unaryWord n_e) ≤ (1 : ℚ) / 3 :=
      hDec.2 (unaryWord n_e) hNotMem P
    rw [hProb_eq P, hAnext_eq] at hSound
    linarith [hfool.2.2]
  · -- Case 1: No prover achieves ≥ 2/3 on A_e. Leave length n_e empty to kill completeness!
    have hAnext_eq : A_next = A_e := by
      change stageOracle enum thresh (e + 1) = _
      unfold stageOracle
      dsimp only
      split_ifs with h'
      · exact False.elim (hEx h')
      · rfl
    have hMem : CoUnaryLang A_lim (unaryWord n_e) := by
      rw [mem_coUnaryLang_unaryWord]
      intro w hw
      rw [hAgree_n w hw, hAnext_eq]
      exact stageOracle_empty_ge enum thresh e w (le_of_eq hw.symm)
    obtain ⟨P, hP⟩ := hDec.1 (unaryWord n_e) hMem
    rw [hProb_eq P, hAnext_eq] at hP
    exact hEx ⟨P, hP⟩

/-! ## Section 3: Flagship Theorem 1 — Fortnow–Sipser 1988 (`co-NP^A ⊄ IP^A`, `IP^A ≠ PSPACE^A`) -/

/-- Query-domination threshold for the `e`-th polynomial-query interactive verifier program. -/
def enumThresh (e : ℕ) : ℕ :=
  polyExpThreshold (enumProgram e).queryCoeff (enumProgram e).queryDeg

/-- Every verifier `enumV e` satisfies `3 * (enumV e).queryBound n < 2 ^ n` above `enumThresh e`. -/
theorem enumV_subexp_queries (e n : ℕ) (hn : enumThresh e ≤ n) :
    3 * (enumV e).queryBound n < 2 ^ n :=
  three_mul_poly_lt_two_pow (enumProgram e).queryCoeff (enumProgram e).queryDeg n hn

/-- The explicit Fortnow–Sipser 1988 diagonal oracle separating `co-NP^A` (and `PSPACE^A`)
from `IP^A`. -/
noncomputable def fsOracle : Oracle :=
  diagOracle enumV enumThresh

/-- **Flagship Theorem 1 (Fortnow–Sipser 1988 Main Theorem):**
Relative to `fsOracle`, the unary witness language `CoUnaryLang fsOracle` lies in
`co-NP^{fsOracle}` yet does NOT lie in `IP^{fsOracle}`. -/
theorem fortnow_sipser_1988_coNP_not_in_IP :
    InOracleCoNP fsOracle (CoUnaryLang fsOracle) ∧
      ¬ InOracleIP fsOracle (CoUnaryLang fsOracle) := by
  refine ⟨coUnaryLang_mem_coNP fsOracle, ?_⟩
  rintro ⟨prog, hDec⟩
  obtain ⟨e, he⟩ := enumProgram_surjective prog
  have hdef := diagOracle_defeats_stage enumV enumThresh enumV_subexp_queries e
  apply hdef
  simpa [fsOracle, enumV, he] using hDec

/-- Corollary (`co-NP^A ⊄ IP^A`): There exists an oracle `A` and language `L` with
`L ∈ co-NP^A` and `L ∉ IP^A`. -/
theorem fortnow_sipser_1988_conp_not_subset_ip :
    ∃ A : Oracle, ∃ L : Word → Prop, InOracleCoNP A L ∧ ¬ InOracleIP A L :=
  ⟨fsOracle, CoUnaryLang fsOracle, fortnow_sipser_1988_coNP_not_in_IP⟩

/-- Corollary (`PSPACE^A ⊄ IP^A`): There exists an oracle `A` and language `L` with
`L ∈ PSPACE^A` and `L ∉ IP^A`. -/
theorem fortnow_sipser_1988_pspace_not_subset_ip :
    ∃ A : Oracle, ∃ L : Word → Prop, InOraclePSPACE A L ∧ ¬ InOracleIP A L :=
  ⟨fsOracle, CoUnaryLang fsOracle,
    coUnaryLang_mem_pspace fsOracle, fortnow_sipser_1988_coNP_not_in_IP.2⟩

/-- **Non-Relativization Barrier (`IP^A ≠ PSPACE^A`):**
There exists an oracle `A` such that `IP^A ≠ PSPACE^A`, demonstrating that Shamir's
`IP = PSPACE` theorem cannot be proved by any relativizing argument. -/
theorem fortnow_sipser_1988_ip_ne_pspace :
    ∃ A : Oracle, InOracleIP A ≠ InOraclePSPACE A := by
  refine ⟨fsOracle, fun heq => ?_⟩
  have hps : InOraclePSPACE fsOracle (CoUnaryLang fsOracle) := coUnaryLang_mem_pspace fsOracle
  rw [← heq] at hps
  exact fortnow_sipser_1988_coNP_not_in_IP.2 hps

/-! ## Section 4: Flagship Theorem 2a — Sharpness (`q(n) = 2^n` Escapes the Barrier) -/

/-- Deterministic exponential-query verifier (`q(n) = 2^n`, `0` rounds, `0` coin bits) that
exhaustively queries every word in `wordList n` and decides `CoUnaryLang A` with zero error. -/
def expCoUnaryVerifier : OracleIPVerifier where
  queryBound n := 2 ^ n
  maxQueryLen n := n
  rounds _ := 0
  coinBits _ := 0
  initState := 0
  step x _ state :=
    if x = unaryWord x.length then
      match (wordList x.length)[state]? with
      | some w => .query w (state + 1) (2 ^ x.length + 1)
      | none => if state = 2 ^ x.length then .halt true else .halt false
    else
      .halt false

/-- Step reduction of `expCoUnaryVerifier` on unary inputs `x = 1^n`. -/
theorem expCoUnaryVerifier_step_unary (x : Word) (hx : x = unaryWord x.length) (state : ℕ) :
    expCoUnaryVerifier.step x 0 state =
      match (wordList x.length)[state]? with
      | some w => .query w (state + 1) (2 ^ x.length + 1)
      | none => if state = 2 ^ x.length then .halt true else .halt false := by
  dsimp only [expCoUnaryVerifier]
  exact ite_eq_left_iff.mpr fun h => False.elim (h hx)

/-- Auxiliary correctness lemma for `expCoUnaryVerifier`'s sequential scan over `wordList n`. -/
theorem expCoUnaryVerifier_scan (P : Prover) (A : Oracle) (x : Word)
    (hx : x = unaryWord x.length) :
    ∀ rem state, state + rem = 2 ^ x.length →
      ((execSteps expCoUnaryVerifier P A x 0 (rem + 1) rem 0 0 [] state).1 = true ↔
        ∀ i (hi : i < (wordList x.length).length), state ≤ i → A (wordList x.length)[i] = false) := by
  intro rem
  induction rem with
  | zero =>
    intro state hsum
    have hst : state = 2 ^ x.length := by omega
    have hnone : (wordList x.length)[state]? = none := by
      rw [List.getElem?_eq_none_iff, wordList_length]; omega
    unfold execSteps
    rw [expCoUnaryVerifier_step_unary x hx state, hnone]
    simp only [hst, ↓reduceIte]
    constructor
    · intro _ i hi hge
      rw [wordList_length] at hi
      omega
    · intro _; trivial
  | succ rem ih =>
    intro state hsum
    have hlt : state < (wordList x.length).length := by
      rw [wordList_length]; omega
    have hsome : (wordList x.length)[state]? = some (wordList x.length)[state] :=
      List.getElem?_eq_getElem hlt
    have hwlen : (wordList x.length)[state].length ≤ expCoUnaryVerifier.maxQueryLen x.length := by
      have hmem : (wordList x.length)[state] ∈ wordList x.length := List.getElem_mem hlt
      exact le_of_eq ((mem_wordList_iff x.length _).mp hmem)
    unfold execSteps
    rw [expCoUnaryVerifier_step_unary x hx state, hsome]
    simp only [hwlen, ↓reduceIte]
    cases hAw : A (wordList x.length)[state] with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (state + 1) (by omega)]
      constructor
      · intro h i hi hge
        by_cases heq : i = state
        · subst heq; exact hAw
        · exact h i hi (by omega)
      · intro h i hi hge
        exact h i hi (by omega)
    | true =>
      simp only [↓reduceIte]
      have hrej : (execSteps expCoUnaryVerifier P A x 0 (rem + 1) rem 0 0 []
          (2 ^ x.length + 1)).1 = false := by
        have hnone : (wordList x.length)[2 ^ x.length + 1]? = none := by
          rw [List.getElem?_eq_none_iff, wordList_length]; omega
        unfold execSteps
        rw [expCoUnaryVerifier_step_unary x hx (2 ^ x.length + 1), hnone]
        simp
      rw [hrej]
      constructor
      · intro hf; exact Bool.noConfusion hf
      · intro h
        have hf := h state hlt le_rfl
        rw [hAw] at hf
        exact Bool.noConfusion hf

/-- Exact zero-error behavior of `expCoUnaryVerifier` on every oracle `A` and input `x`. -/
theorem expCoUnaryVerifier_runProtocol_iff (P : Prover) (A : Oracle) (x : Word)
    (c : Fin (2 ^ expCoUnaryVerifier.coinBits x.length)) :
    runProtocol expCoUnaryVerifier P A x c = true ↔ CoUnaryLang A x := by
  have hc0 : c.val = 0 := by
    have hlt : c.val < 1 := by simpa [expCoUnaryVerifier] using c.isLt
    omega
  unfold runProtocol runProtocolPair
  rw [hc0]
  by_cases hx : x = unaryWord x.length
  · have hscan := expCoUnaryVerifier_scan P A x hx (2 ^ x.length) 0 (by omega)
    have hstep : (execSteps expCoUnaryVerifier P A x 0
        (expCoUnaryVerifier.queryBound x.length + expCoUnaryVerifier.rounds x.length + 1)
        (expCoUnaryVerifier.queryBound x.length) (expCoUnaryVerifier.rounds x.length) 0 []
        expCoUnaryVerifier.initState).1 = true ↔
        ∀ i (hi : i < (wordList x.length).length), 0 ≤ i → A (wordList x.length)[i] = false := by
      simpa [expCoUnaryVerifier] using hscan
    rw [hstep]
    constructor
    · intro h
      refine ⟨hx, fun w hw => ?_⟩
      have hmem : w ∈ wordList x.length := (mem_wordList_iff x.length w).mpr hw
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
      exact h i hi (Nat.zero_le i)
    · rintro ⟨_, hA⟩ i hi _
      have hmem : (wordList x.length)[i] ∈ wordList x.length := List.getElem_mem hi
      exact hA _ ((mem_wordList_iff x.length _).mp hmem)
  · have hf : (execSteps expCoUnaryVerifier P A x 0
        (expCoUnaryVerifier.queryBound x.length + expCoUnaryVerifier.rounds x.length + 1)
        (expCoUnaryVerifier.queryBound x.length) (expCoUnaryVerifier.rounds x.length) 0 []
        expCoUnaryVerifier.initState).1 = false := by
      simp [execSteps, expCoUnaryVerifier, hx]
    rw [hf]
    simp [CoUnaryLang, hx]

/-- **Flagship Theorem 2a (Sharpness of Sub-Exponential Queries):**
With `q(n) = 2 ^ n`, `expCoUnaryVerifier` decides `CoUnaryLang A` with exact probability `1`
on YES inputs and `0` on NO inputs for EVERY oracle `A`, proving that the sub-exponential
query hypothesis `3 * q(n) < 2 ^ n` in Fortnow–Sipser 1988 is sharp. -/
theorem exp_query_verifier_decides_coUnary (A : Oracle) :
    (∀ x, CoUnaryLang A x → ∀ P, acceptProb expCoUnaryVerifier P A x = 1) ∧
    (∀ x, ¬ CoUnaryLang A x → ∀ P, acceptProb expCoUnaryVerifier P A x = 0) ∧
    DecidesInOracleIP expCoUnaryVerifier A (CoUnaryLang A) := by
  have hYes : ∀ x, CoUnaryLang A x → ∀ P, acceptProb expCoUnaryVerifier P A x = 1 := fun x hx P =>
    acceptProb_eq_one_of_forall expCoUnaryVerifier P A x fun c =>
      (expCoUnaryVerifier_runProtocol_iff P A x c).mpr hx
  have hNo : ∀ x, ¬ CoUnaryLang A x → ∀ P, acceptProb expCoUnaryVerifier P A x = 0 := fun x hx P =>
    acceptProb_eq_zero_of_forall expCoUnaryVerifier P A x fun c => by
      cases h : runProtocol expCoUnaryVerifier P A x c with
      | false => rfl
      | true => exact False.elim (hx ((expCoUnaryVerifier_runProtocol_iff P A x c).mp h))
  refine ⟨hYes, hNo, ?_, ?_⟩
  · intro x hx
    refine ⟨fun _ _ _ => [], ?_⟩
    rw [hYes x hx]
    norm_num
  · intro x hx P
    rw [hNo x hx P]
    norm_num

/-! ## Section 5: Flagship Theorem 2b — `NP^A ⊆ IP^A` Relativization Asymmetry -/

/-- State-shifting wrapper embedding a deterministic witness-verifier action code into
state space `1 + Nat.pair wCode vState`. -/
def shiftWitnessAction (wCode code : ℕ) : ℕ :=
  match code with
  | 0 => 0
  | 1 => 1
  | k + 2 =>
    if k % 2 = 0 then
      let m := k / 2
      encodeQueryAction (decodeWord m.unpair.1)
        (1 + Nat.pair wCode m.unpair.2.unpair.1)
        (1 + Nat.pair wCode m.unpair.2.unpair.2)
    else 0

/-- `shiftWitnessAction` is primitive recursive (hence computable in two arguments). -/
theorem primrec₂_shiftWitnessAction : Primrec₂ shiftWitnessAction := by
  have h : Primrec (fun p : ℕ × ℕ =>
      let wCode := p.1
      let code := p.2
      if code = 0 then 0
      else if code = 1 then 1
      else
        let k := code - 2
        if k % 2 = 0 then
          let m := k / 2
          encodeQueryAction (decodeWord m.unpair.1)
            (1 + Nat.pair wCode m.unpair.2.unpair.1)
            (1 + Nat.pair wCode m.unpair.2.unpair.2)
        else 0) := by
    have hw : Primrec (fun p : ℕ × ℕ => p.1) := Primrec.fst
    have hc : Primrec (fun p : ℕ × ℕ => p.2) := Primrec.snd
    have hk : Primrec (fun p : ℕ × ℕ => p.2 - 2) := Primrec.nat_sub.comp hc (Primrec.const 2)
    have hm : Primrec (fun p : ℕ × ℕ => (p.2 - 2) / 2) :=
      Primrec.nat_div.comp hk (Primrec.const 2)
    have hqWord : Primrec (fun p : ℕ × ℕ => decodeWord ((p.2 - 2) / 2).unpair.1) :=
      primrec_decodeWord.comp (Primrec.fst.comp (Primrec.unpair.comp hm))
    have hsF : Primrec (fun p : ℕ × ℕ => 1 + Nat.pair p.1 ((p.2 - 2) / 2).unpair.2.unpair.1) :=
      Primrec.nat_add.comp (Primrec.const 1)
        (Primrec₂.natPair.comp hw
          (Primrec.fst.comp (Primrec.unpair.comp
            (Primrec.snd.comp (Primrec.unpair.comp hm)))))
    have hsT : Primrec (fun p : ℕ × ℕ => 1 + Nat.pair p.1 ((p.2 - 2) / 2).unpair.2.unpair.2) :=
      Primrec.nat_add.comp (Primrec.const 1)
        (Primrec₂.natPair.comp hw
          (Primrec.snd.comp (Primrec.unpair.comp
            (Primrec.snd.comp (Primrec.unpair.comp hm)))))
    have hq := primrec_encodeQueryAction hqWord hsF hsT
    have heven : PrimrecPred (fun p : ℕ × ℕ => (p.2 - 2) % 2 = 0) :=
      Primrec.eq.comp (Primrec.nat_mod.comp hk (Primrec.const 2)) (Primrec.const 0)
    have h0 : PrimrecPred (fun p : ℕ × ℕ => p.2 = 0) := Primrec.eq.comp hc (Primrec.const 0)
    have h1 : PrimrecPred (fun p : ℕ × ℕ => p.2 = 1) := Primrec.eq.comp hc (Primrec.const 1)
    exact Primrec.ite h0 (Primrec.const 0)
      (Primrec.ite h1 (Primrec.const 1) (Primrec.ite heven hq (Primrec.const 0)))
  refine h.of_eq fun ⟨wCode, code⟩ => ?_
  cases code with
  | zero => rfl
  | succ code =>
    cases code with
    | zero => rfl
    | succ k => simp [shiftWitnessAction]

/-- Partial recursive transition function simulating an `OracleWitnessVerifier` inside a
1-round Merlin–Arthur `OracleIPProgram`. -/
def npSimAction (V : OracleWitnessVerifier) (n : ℕ) : Part ℕ :=
  let xCode := n.unpair.1.unpair.1
  let st := n.unpair.2
  Nat.casesOn st (Part.some (encodeAskProverAction [])) fun s' =>
    let wCode := s'.unpair.1
    let vSt := s'.unpair.2
    Nat.casesOn (if (decodeWord wCode).length = V.witnessLen (decodeWord xCode).length then 1 else 0)
      (Part.some 0)
      (fun _ => (V.actionCode.eval (Nat.pair (Nat.pair xCode wCode) vSt)).map
        (shiftWitnessAction wCode))

/-- Helper: `V.witnessLen` is primitive recursive. -/
theorem primrec_witnessLen (V : OracleWitnessVerifier) : Primrec V.witnessLen := by
  have hmd : Primrec (fun m : ℕ => m ^ V.witnessDeg) := by
    induction V.witnessDeg with
    | zero => simpa using (Primrec.const 1 : Primrec (fun _ : ℕ => 1))
    | succ d ih =>
      have := Primrec.nat_mul.comp ih Primrec.id
      exact this.of_eq fun m => (Nat.pow_succ m d).symm
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const V.witnessCoeff) hmd)
    (Primrec.const V.witnessConst)

/-- Packed inner partial-recursive step for `npSimAction V` operating on a single `m : ℕ`
to keep `Partrec` elaboration fast and flat over `ℕ`. -/
def npSimInner (V : OracleWitnessVerifier) (m : ℕ) : Part ℕ :=
  let xCode := m.unpair.1.unpair.1.unpair.1
  let wCode := m.unpair.2.unpair.1
  let vSt := m.unpair.2.unpair.2
  Nat.casesOn (if (decodeWord wCode).length = V.witnessLen (decodeWord xCode).length then 1 else 0)
    (Part.some 0)
    (fun _ => (V.actionCode.eval (Nat.pair (Nat.pair xCode wCode) vSt)).map
      (shiftWitnessAction wCode))

/-- `npSimInner V` is partial recursive (`Partrec`). -/
theorem partrec_npSimInner (V : OracleWitnessVerifier) : Partrec (npSimInner V) := by
  have hcond : Computable (fun m : ℕ =>
      if (decodeWord m.unpair.2.unpair.1).length =
          V.witnessLen (decodeWord m.unpair.1.unpair.1.unpair.1).length
      then 1 else 0) := by
    have hwLen : Primrec (fun m : ℕ => (decodeWord m.unpair.2.unpair.1).length) :=
      Primrec.list_length.comp
        (primrec_decodeWord.comp
          (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))
    have hxLen : Primrec (fun m : ℕ => (decodeWord m.unpair.1.unpair.1.unpair.1).length) :=
      Primrec.list_length.comp
        (primrec_decodeWord.comp
          (Primrec.fst.comp (Primrec.unpair.comp
            (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))))))
    have hpred : PrimrecPred (fun m : ℕ =>
        (decodeWord m.unpair.2.unpair.1).length =
          V.witnessLen (decodeWord m.unpair.1.unpair.1.unpair.1).length) :=
      Primrec.eq.comp hwLen ((primrec_witnessLen V).comp hxLen)
    exact (Primrec.ite hpred (Primrec.const 1) (Primrec.const 0)).to_comp
  have heval : Partrec (fun m : ℕ =>
      V.actionCode.eval
        (Nat.pair (Nat.pair m.unpair.1.unpair.1.unpair.1 m.unpair.2.unpair.1) m.unpair.2.unpair.2)) := by
    have hcode : Partrec V.actionCode.eval :=
      Partrec.nat_iff.mpr (Nat.Partrec.Code.exists_code.mpr ⟨V.actionCode, rfl⟩)
    have harg : Computable (fun m : ℕ =>
        Nat.pair (Nat.pair m.unpair.1.unpair.1.unpair.1 m.unpair.2.unpair.1) m.unpair.2.unpair.2) :=
      (Primrec₂.natPair.comp
        (Primrec₂.natPair.comp
          (Primrec.fst.comp (Primrec.unpair.comp
            (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))))
          (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))).to_comp
    exact hcode.comp harg
  have hshift : Computable₂ (fun (m code : ℕ) =>
      shiftWitnessAction m.unpair.2.unpair.1 code) :=
    primrec₂_shiftWitnessAction.to_comp.comp
      ((Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))).to_comp.comp
        Computable.fst)
      Computable.snd
  have hbranch : Partrec (fun m : ℕ =>
      (V.actionCode.eval
        (Nat.pair (Nat.pair m.unpair.1.unpair.1.unpair.1 m.unpair.2.unpair.1) m.unpair.2.unpair.2)).map
          (shiftWitnessAction m.unpair.2.unpair.1)) :=
    Partrec.map heval hshift
  have hbranch2 : Partrec₂ (fun (m _ : ℕ) =>
      (V.actionCode.eval
        (Nat.pair (Nat.pair m.unpair.1.unpair.1.unpair.1 m.unpair.2.unpair.1) m.unpair.2.unpair.2)).map
          (shiftWitnessAction m.unpair.2.unpair.1)) :=
    hbranch.comp Computable.fst
  exact (Partrec.nat_casesOn_right hcond (Computable.const 0) hbranch2).of_eq fun _ => rfl

/-- `npSimAction V` is partial recursive (`Nat.Partrec`). -/
theorem partrec_npSimAction (V : OracleWitnessVerifier) : Nat.Partrec (npSimAction V) := by
  apply Partrec.nat_iff.mp
  have hst : Computable (fun n : ℕ => n.unpair.2) :=
    (Primrec.snd.comp Primrec.unpair).to_comp
  have hg : Computable (fun _ : ℕ => encodeAskProverAction []) := Computable.const _
  have hinner : Partrec₂ (fun n s' : ℕ => npSimInner V (Nat.pair n s')) :=
    (partrec_npSimInner V).comp Primrec₂.natPair.to_comp
  refine (Partrec.nat_casesOn_right hst hg hinner).of_eq fun n => ?_
  unfold npSimAction
  cases n.unpair.2 with
  | zero => rfl
  | succ s' => simp [npSimInner]

/-- Computable reply-update function storing Merlin's witness `reply` alongside `V.initState`. -/
def npSimReply (V : OracleWitnessVerifier) (n : ℕ) : ℕ :=
  1 + Nat.pair n.unpair.2 V.initState

/-- `npSimReply V` is computable. -/
theorem computable_npSimReply (V : OracleWitnessVerifier) : Computable (npSimReply V) := by
  unfold npSimReply
  exact (Primrec.nat_add.comp (Primrec.const 1)
    (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const V.initState))).to_comp

/-- Concrete 1-round, zero-coin `OracleIPProgram` simulating any `OracleWitnessVerifier` `V`. -/
noncomputable def OracleWitnessVerifier.toIPProgram (V : OracleWitnessVerifier) :
    OracleIPProgram where
  queryCoeff := V.queryCoeff
  queryDeg := V.queryDeg
  lenCoeff := V.lenCoeff
  lenDeg := V.lenDeg
  roundCoeff := 1
  roundDeg := 0
  coinCoeff := 0
  coinDeg := 0
  initState := 0
  actionCode := Classical.choose (Nat.Partrec.Code.exists_code.mp (partrec_npSimAction V))
  replyCode := Classical.choose (exists_code_of_computable (computable_npSimReply V))

/-- Action-code evaluation spec for `V.toIPProgram`. -/
theorem toIPProgram_actionCode_eval (V : OracleWitnessVerifier) (n : ℕ) :
    V.toIPProgram.actionCode.eval n = npSimAction V n :=
  congrFun (Classical.choose_spec (Nat.Partrec.Code.exists_code.mp (partrec_npSimAction V))) n

/-- Reply-code evaluation spec for `V.toIPProgram`. -/
theorem toIPProgram_replyCode_spec (V : OracleWitnessVerifier) (n : ℕ) :
    evalTotal V.toIPProgram.replyCode n = npSimReply V n :=
  Classical.choose_spec (exists_code_of_computable (computable_npSimReply V)) n

/-- Step-by-step simulation equivalence between `V.toIPProgram` (after receiving witness `w` of
valid length) and `execWitnessSteps V`. -/
theorem toIPProgram_sim_steps (V : OracleWitnessVerifier) (P : Prover) (A : Oracle) (x w : Word)
    (hw : w.length = V.witnessLen x.length) :
    ∀ qRem vSt,
      (execSteps V.toIPProgram.toVerifier P A x 0 (qRem + 1) qRem 0 1 [[]]
        (1 + Nat.pair (encodeWord w) vSt)).1 =
        execWitnessSteps V A x w (qRem + 1) vSt := by
  intro qRem
  induction qRem with
  | zero =>
    intro vSt
    dsimp only [execSteps, execWitnessSteps, OracleIPProgram.toVerifier]
    have hev : V.toIPProgram.actionCode.eval
        (Nat.pair (Nat.pair (encodeWord x) 0) (1 + Nat.pair (encodeWord w) vSt)) =
        (V.actionCode.eval (Nat.pair (Nat.pair (encodeWord x) (encodeWord w)) vSt)).map
          (shiftWitnessAction (encodeWord w)) := by
      rw [toIPProgram_actionCode_eval]
      simp [npSimAction, Nat.add_comm 1, decodeWord_encodeWord, hw]
    by_cases hdom : (V.actionCode.eval (Nat.pair (Nat.pair (encodeWord x) (encodeWord w)) vSt)).Dom
    · set code := (V.actionCode.eval
        (Nat.pair (Nat.pair (encodeWord x) (encodeWord w)) vSt)).get hdom
      have hsome : V.actionCode.eval (Nat.pair (Nat.pair (encodeWord x) (encodeWord w)) vSt) =
          Part.some code := (Part.get_eq_iff_eq_some).mp rfl
      have htot1 : evalTotal V.actionCode
          (Nat.pair (Nat.pair (encodeWord x) (encodeWord w)) vSt) = code :=
        evalTotal_of_eval_eq_some hsome
      have htot2 : evalTotal V.toIPProgram.actionCode
          (Nat.pair (Nat.pair (encodeWord x) 0) (1 + Nat.pair (encodeWord w) vSt)) =
          shiftWitnessAction (encodeWord w) code := by
        apply evalTotal_of_eval_eq_some
        rw [hev, hsome]
        rfl
      rw [htot1, htot2]
      cases code with
      | zero => simp [shiftWitnessAction, decodeVAction]
      | succ c1 =>
        cases c1 with
        | zero => simp [shiftWitnessAction, decodeVAction]
        | succ k =>
          by_cases hk : k % 2 = 0
          · simp [shiftWitnessAction, hk]
          · simp [shiftWitnessAction, hk, decodeVAction]
    · have hnone1 : evalTotal V.actionCode
          (Nat.pair (Nat.pair (encodeWord x) (encodeWord w)) vSt) = 0 := by
        classical
        unfold evalTotal
        simp [hdom]
      have hnone2 : evalTotal V.toIPProgram.actionCode
          (Nat.pair (Nat.pair (encodeWord x) 0) (1 + Nat.pair (encodeWord w) vSt)) = 0 := by
        classical
        unfold evalTotal
        have hnd : ¬ (V.toIPProgram.actionCode.eval
            (Nat.pair (Nat.pair (encodeWord x) 0) (1 + Nat.pair (encodeWord w) vSt))).Dom := by
          rw [hev]; simpa using hdom
        simp only [hnd, ↓reduceDIte]
      rw [hnone1, hnone2]
      simp [decodeVAction]
  | succ q' ih =>
    intro vSt
    dsimp only [execSteps, execWitnessSteps, OracleIPProgram.toVerifier]
    have hev : V.toIPProgram.actionCode.eval
        (Nat.pair (Nat.pair (encodeWord x) 0) (1 + Nat.pair (encodeWord w) vSt)) =
        (V.actionCode.eval (Nat.pair (Nat.pair (encodeWord x) (encodeWord w)) vSt)).map
          (shiftWitnessAction (encodeWord w)) := by
      rw [toIPProgram_actionCode_eval]
      simp [npSimAction, Nat.add_comm 1, decodeWord_encodeWord, hw]
    by_cases hdom : (V.actionCode.eval (Nat.pair (Nat.pair (encodeWord x) (encodeWord w)) vSt)).Dom
    · set code := (V.actionCode.eval
        (Nat.pair (Nat.pair (encodeWord x) (encodeWord w)) vSt)).get hdom
      have hsome : V.actionCode.eval (Nat.pair (Nat.pair (encodeWord x) (encodeWord w)) vSt) =
          Part.some code := (Part.get_eq_iff_eq_some).mp rfl
      have htot1 : evalTotal V.actionCode
          (Nat.pair (Nat.pair (encodeWord x) (encodeWord w)) vSt) = code :=
        evalTotal_of_eval_eq_some hsome
      have htot2 : evalTotal V.toIPProgram.actionCode
          (Nat.pair (Nat.pair (encodeWord x) 0) (1 + Nat.pair (encodeWord w) vSt)) =
          shiftWitnessAction (encodeWord w) code := by
        apply evalTotal_of_eval_eq_some
        rw [hev, hsome]
        rfl
      rw [htot1, htot2]
      cases code with
      | zero => simp [shiftWitnessAction, decodeVAction]
      | succ c1 =>
        cases c1 with
        | zero => simp [shiftWitnessAction, decodeVAction]
        | succ k =>
          by_cases hk : k % 2 = 0
          · simp only [shiftWitnessAction, hk, ↓reduceIte, decodeVAction_encodeQueryAction]
            have hml : V.toIPProgram.maxQueryLen x.length = V.maxQueryLen x.length := rfl
            by_cases hlen : (decodeWord (k / 2).unpair.1).length ≤ V.maxQueryLen x.length
            · have hlen' : (decodeWord (k / 2).unpair.1).length ≤
                  V.toIPProgram.maxQueryLen x.length := hml ▸ hlen
              simp only [hlen, hlen', ↓reduceIte]
              cases hA : A (decodeWord (k / 2).unpair.1) with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                exact ih (k / 2).unpair.2.unpair.1
              | true =>
                simp only [↓reduceIte]
                exact ih (k / 2).unpair.2.unpair.2
            · have hlen' : ¬ (decodeWord (k / 2).unpair.1).length ≤
                  V.toIPProgram.maxQueryLen x.length := hml ▸ hlen
              simp [hlen, hlen']
          · simp [shiftWitnessAction, hk, decodeVAction]
    · have hnone1 : evalTotal V.actionCode
          (Nat.pair (Nat.pair (encodeWord x) (encodeWord w)) vSt) = 0 := by
        classical
        unfold evalTotal
        simp [hdom]
      have hnone2 : evalTotal V.toIPProgram.actionCode
          (Nat.pair (Nat.pair (encodeWord x) 0) (1 + Nat.pair (encodeWord w) vSt)) = 0 := by
        classical
        unfold evalTotal
        have hnd : ¬ (V.toIPProgram.actionCode.eval
            (Nat.pair (Nat.pair (encodeWord x) 0) (1 + Nat.pair (encodeWord w) vSt))).Dom := by
          rw [hev]; simpa using hdom
        simp only [hnd, ↓reduceDIte]
      rw [hnone1, hnone2]
      simp [decodeVAction]

/-- Step 0 of `V.toIPProgram.toVerifier` asks Merlin for the witness and transitions to
`1 + Nat.pair (encodeWord reply) V.initState`. -/
theorem toIPProgram_step_zero (V : OracleWitnessVerifier) (x : Word) :
    V.toIPProgram.toVerifier.step x 0 0 =
      .askProver [] (fun reply => 1 + Nat.pair (encodeWord reply) V.initState) := by
  dsimp only [OracleIPProgram.toVerifier]
  have hact0 : evalTotal V.toIPProgram.actionCode (Nat.pair (Nat.pair (encodeWord x) 0) 0) =
      encodeAskProverAction [] := by
    apply evalTotal_of_eval_eq_some
    rw [toIPProgram_actionCode_eval]
    simp [npSimAction]
  rw [hact0, decodeVAction_encodeAskProverAction]
  congr 1
  funext reply
  rw [toIPProgram_replyCode_spec]
  simp [npSimReply]

/-- Exact run-protocol characterization of `V.toIPProgram` on any prover `P`. -/
theorem toIPProgram_runProtocol_iff (V : OracleWitnessVerifier) (P : Prover) (A : Oracle)
    (x : Word) (c : Fin (2 ^ V.toIPProgram.toVerifier.coinBits x.length)) :
    runProtocol V.toIPProgram.toVerifier P A x c = true ↔
      (P x 0 [[]]).length = V.witnessLen x.length ∧ V.check A x (P x 0 [[]]) = true := by
  have hc0 : c.val = 0 := by
    have hlt : c.val < 1 := by
      simpa [OracleIPProgram.toVerifier, OracleIPProgram.coinBits,
        OracleWitnessVerifier.toIPProgram] using c.isLt
    omega
  have hrounds : V.toIPProgram.rounds x.length = 1 := by
    simp [OracleIPProgram.rounds, OracleWitnessVerifier.toIPProgram]
  have hqeq : V.toIPProgram.queryBound x.length = V.queryBound x.length := rfl
  unfold runProtocol runProtocolPair
  rw [hc0]
  change (execSteps V.toIPProgram.toVerifier P A x 0
    (V.toIPProgram.queryBound x.length + V.toIPProgram.rounds x.length + 1)
    (V.toIPProgram.queryBound x.length) (V.toIPProgram.rounds x.length) 0 [] 0).1 = true ↔ _
  rw [hrounds, hqeq]
  rw [execSteps, toIPProgram_step_zero]
  dsimp only [List.nil_append]
  set w := P x 0 [[]]
  by_cases hw : w.length = V.witnessLen x.length
  · rw [toIPProgram_sim_steps V P A x w hw (V.queryBound x.length) V.initState]
    simp [OracleWitnessVerifier.check, hw]
  · have hstep_bad : V.toIPProgram.toVerifier.step x 0 (1 + Nat.pair (encodeWord w) V.initState) =
        .halt false := by
      dsimp only [OracleIPProgram.toVerifier]
      have hact_bad : evalTotal V.toIPProgram.actionCode
          (Nat.pair (Nat.pair (encodeWord x) 0) (1 + Nat.pair (encodeWord w) V.initState)) = 0 := by
        apply evalTotal_of_eval_eq_some
        rw [toIPProgram_actionCode_eval]
        simp [npSimAction, Nat.add_comm 1, decodeWord_encodeWord, hw]
      rw [hact_bad]
      rfl
    rw [execSteps, hstep_bad]
    simp [hw]

/-- **Flagship Theorem 2b (`np_relativizes_inside_ip`):**
Unlike `co-NP^A`, the entire relativized class `NP^A` sits unconditionally inside `IP^A`
for EVERY oracle `A` via a 1-round zero-error Merlin–Arthur protocol! -/
theorem np_relativizes_inside_ip (A : Oracle) (L : Word → Prop) (hNP : InOracleNP A L) :
    InOracleIP A L := by
  obtain ⟨V, hV⟩ := hNP
  refine ⟨V.toIPProgram, ?_, ?_⟩
  · intro x hx
    obtain ⟨w, hw, hcheck⟩ := (hV x).mp hx
    refine ⟨fun _ _ _ => w, ?_⟩
    rw [acceptProb_eq_one_of_forall]
    · norm_num
    · intro c
      exact (toIPProgram_runProtocol_iff V _ A x c).mpr ⟨hw, hcheck⟩
  · intro x hx P
    rw [acceptProb_eq_zero_of_forall]
    · norm_num
    · intro c
      cases h : runProtocol V.toIPProgram.toVerifier P A x c with
      | false => rfl
      | true =>
        obtain ⟨hw, hcheck⟩ := (toIPProgram_runProtocol_iff V P A x c).mp h
        exact False.elim (hx ((hV x).mpr ⟨P x 0 [[]], hw, hcheck⟩))

/-- **Asymmetry Corollary (`unaryLang_mem_np_inter_ip`):**
For EVERY oracle `A`, `UnaryLang A ∈ NP^A ∩ IP^A` (whereas for `fsOracle`,
`CoUnaryLang fsOracle ∈ co-NP^{fsOracle} \ IP^{fsOracle}`). -/
theorem unaryLang_mem_np_inter_ip (A : Oracle) :
    InOracleNP A (UnaryLang A) ∧ InOracleIP A (UnaryLang A) :=
  ⟨unaryLang_mem_np A, np_relativizes_inside_ip A (UnaryLang A) (unaryLang_mem_np A)⟩

/-! ## Section 6: Flagship Theorem 2c — Kernel-Checked `decide` Witnesses (`n = 3` and `n = 4`) -/

/-- Concrete computable 1-round interactive verifier for `n = 3` (`8` length-3 strings,
`q = 2` queries per coin, `3 * 2 = 6 < 8`, `2` coin bits = `4` coin outcomes):
round 0 sends challenge `[true]` to Merlin and checks reply `[true]`; then on coin `c ∈ Fin 4`
it queries words `2 * c` and `2 * c + 1` from `wordList 3`, accepting iff both answer `false`. -/
def witnessVerifier3 : OracleIPVerifier where
  queryBound _ := 2
  maxQueryLen _ := 3
  rounds _ := 1
  coinBits _ := 2
  initState := 0
  step _ coins state :=
    match state with
    | 0 => .askProver [true] (fun reply => if reply = [true] then 1 else 99)
    | 1 => .query ((wordList 3).getD (2 * coins) []) 2 99
    | 2 => .query ((wordList 3).getD (2 * coins + 1) []) 3 99
    | 3 => .halt true
    | _ => .halt false

/-- Honest prover for `witnessVerifier3` and `witnessVerifier4`. -/
def witnessHonestProver : Prover := fun _ _ _ => [true]

/-- Concrete computable 1-round interactive verifier for `n = 4` (`16` length-4 strings,
`q = 4` queries per coin, `3 * 4 = 12 < 16`, `2` coin bits = `4` coin outcomes):
round 0 sends challenge `[true]` to Merlin and checks reply `[true]`; then on coin `c ∈ Fin 4`
it queries words `4 * c`, `4 * c + 1`, `4 * c + 2`, `4 * c + 3` from `wordList 4`, accepting
iff all four answer `false`. -/
def witnessVerifier4 : OracleIPVerifier where
  queryBound _ := 4
  maxQueryLen _ := 4
  rounds _ := 1
  coinBits _ := 2
  initState := 0
  step _ coins state :=
    match state with
    | 0 => .askProver [true] (fun reply => if reply = [true] then 1 else 99)
    | 1 => .query ((wordList 4).getD (4 * coins) []) 2 99
    | 2 => .query ((wordList 4).getD (4 * coins + 1) []) 3 99
    | 3 => .query ((wordList 4).getD (4 * coins + 2) []) 4 99
    | 4 => .query ((wordList 4).getD (4 * coins + 3) []) 5 99
    | 5 => .halt true
    | _ => .halt false

/-- Explicit length-3 witness string `w3* = [true, true, true]`. -/
def witnessWord3 : Word := [true, true, true]

/-- Explicit length-4 witness string `w4* = [true, true, true, true]`. -/
def witnessWord4 : Word := [true, true, true, true]

/-- Pure `List`-based operational executor (quotient-free mirror of `execSteps`) for fast
kernel-checked `decide` evaluation on concrete finite verifiers. -/
def execStepsList (V : OracleIPVerifier) (P : Prover) (A : Oracle) (x : Word) (coins : ℕ) :
    ℕ → ℕ → ℕ → ℕ → List Word → ℕ → Bool × List Word
  | 0, _, _, _, _, _ => (false, [])
  | fuel + 1, qRem, rRem, roundIdx, transcript, state =>
    match V.step x coins state with
    | .halt b => (b, [])
    | .query w sF sT =>
      if w.length ≤ V.maxQueryLen x.length then
        match qRem with
        | 0 => (false, [])
        | q' + 1 =>
          let next := if A w then sT else sF
          let res := execStepsList V P A x coins fuel q' rRem roundIdx transcript next
          (res.1, w :: res.2)
      else
        (false, [])
    | .askProver ch next =>
      match rRem with
      | 0 => (false, [])
      | r' + 1 =>
        let tr' := transcript ++ [ch]
        let reply := P x roundIdx tr'
        execStepsList V P A x coins fuel qRem r' (roundIdx + 1) tr' (next reply)

/-- `execStepsList` agrees exactly with `execSteps` on acceptance bit and queried-word membership. -/
theorem execStepsList_equiv (V : OracleIPVerifier) (P : Prover) (A : Oracle) (x : Word)
    (coins : ℕ) :
    ∀ fuel qRem rRem roundIdx transcript state,
      (execStepsList V P A x coins fuel qRem rRem roundIdx transcript state).1 =
        (execSteps V P A x coins fuel qRem rRem roundIdx transcript state).1 ∧
      ∀ w : Word,
        w ∈ (execStepsList V P A x coins fuel qRem rRem roundIdx transcript state).2 ↔
          w ∈ (execSteps V P A x coins fuel qRem rRem roundIdx transcript state).2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _
    simp [execStepsList, execSteps]
  | succ fuel ih =>
    intro qRem rRem roundIdx transcript state
    simp only [execStepsList, execSteps]
    cases V.step x coins state with
    | halt b => simp
    | query q sF sT =>
      dsimp only
      by_cases hlen : q.length ≤ V.maxQueryLen x.length
      · simp only [hlen, ↓reduceIte]
        cases qRem with
        | zero => simp
        | succ q' =>
          dsimp only
          have hrec := ih q' rRem roundIdx transcript (if A q then sT else sF)
          refine ⟨hrec.1, fun w => ?_⟩
          simp [hrec.2 w]
      · simp [hlen]
    | askProver ch next =>
      dsimp only
      cases rRem with
      | zero => simp
      | succ r' =>
        exact ih qRem r' (roundIdx + 1) (transcript ++ [ch])
          (next (P x roundIdx (transcript ++ [ch])))

/-- Quotient-free list acceptance count for fast kernel `decide` evaluation. -/
def acceptCountList (V : OracleIPVerifier) (P : Prover) (A : Oracle) (x : Word) : ℕ :=
  ((List.range (2 ^ V.coinBits x.length)).filter (fun c =>
    (execStepsList V P A x c (V.queryBound x.length + V.rounds x.length + 1)
      (V.queryBound x.length) (V.rounds x.length) 0 [] V.initState).1)).length

/-- Quotient-free list query-hit count for fast kernel `decide` evaluation. -/
def hitCountList (V : OracleIPVerifier) (P : Prover) (A : Oracle) (x w : Word) : ℕ :=
  ((List.range (2 ^ V.coinBits x.length)).filter (fun c =>
    decide (w ∈ (execStepsList V P A x c (V.queryBound x.length + V.rounds x.length + 1)
      (V.queryBound x.length) (V.rounds x.length) 0 [] V.initState).2))).length

/-- Helper connecting `Finset.univ.filter` over `Fin m` to `(List.range m).filter`. -/
theorem card_fin_filter_eq_range_filter (m : ℕ) (p : ℕ → Bool) :
    (Finset.univ.filter (fun c : Fin m => p c.val = true)).card =
      ((List.range m).filter p).length := by
  have h1 : (Finset.univ.filter (fun c : Fin m => p c.val = true)).card =
      ((Finset.range m).filter (fun k => p k = true)).card := by
    refine Finset.card_bij (fun (c : Fin m) _ => c.val) ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hc ⊢
      exact ⟨c.isLt, hc⟩
    · intro a _ b _ hab
      exact Fin.ext hab
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      exact ⟨⟨k, hk.1⟩, by simp [hk.2], rfl⟩
  rw [h1]
  have h2 : (Finset.range m).filter (fun k => p k = true) =
      ((List.range m).filter p).toFinset := by
    ext k
    simp
  rw [h2, List.toFinset_card_of_nodup (List.nodup_range.filter p)]

/-- `acceptCoins` cardinality equals the quotient-free `acceptCountList`. -/
theorem acceptCoins_card_eq_list (V : OracleIPVerifier) (P : Prover) (A : Oracle) (x : Word) :
    (acceptCoins V P A x).card = acceptCountList V P A x := by
  unfold acceptCoins acceptCountList
  let p : ℕ → Bool := fun c =>
    (execStepsList V P A x c (V.queryBound x.length + V.rounds x.length + 1)
      (V.queryBound x.length) (V.rounds x.length) 0 [] V.initState).1
  have hfn : ∀ c : Fin (2 ^ V.coinBits x.length), runProtocol V P A x c = p c.val := fun c =>
    (execStepsList_equiv V P A x c.val _ _ _ _ _ _).1.symm
  have hfilt : Finset.univ.filter (fun c : Fin (2 ^ V.coinBits x.length) =>
      runProtocol V P A x c = true) =
      Finset.univ.filter (fun c : Fin (2 ^ V.coinBits x.length) => p c.val = true) := by
    ext c; simp [hfn c]
  rw [hfilt]
  exact card_fin_filter_eq_range_filter (2 ^ V.coinBits x.length) p

/-- `hitCoins` cardinality equals the quotient-free `hitCountList`. -/
theorem hitCoins_card_eq_list (V : OracleIPVerifier) (P : Prover) (A : Oracle) (x w : Word) :
    (hitCoins V P A x w).card = hitCountList V P A x w := by
  unfold hitCoins hitCountList
  let p : ℕ → Bool := fun c =>
    decide (w ∈ (execStepsList V P A x c (V.queryBound x.length + V.rounds x.length + 1)
      (V.queryBound x.length) (V.rounds x.length) 0 [] V.initState).2)
  have hfn : ∀ c : Fin (2 ^ V.coinBits x.length),
      (w ∈ queriedStrings V P A x c) ↔ p c.val = true := fun c => by
    dsimp only [p]
    rw [decide_eq_true_eq]
    exact (execStepsList_equiv V P A x c.val _ _ _ _ _ _).2 w |>.symm
  have hfilt : Finset.univ.filter (fun c : Fin (2 ^ V.coinBits x.length) =>
      w ∈ queriedStrings V P A x c) =
      Finset.univ.filter (fun c : Fin (2 ^ V.coinBits x.length) => p c.val = true) := by
    ext c; simp [hfn c]
  rw [hfilt]
  exact card_fin_filter_eq_range_filter (2 ^ V.coinBits x.length) p

/-- Sum of `hitCoins` counts over `allWordsOfLen n` equals the pure list sum over `wordList n`. -/
theorem sum_hitCoins_eq_list (V : OracleIPVerifier) (P : Prover) (A : Oracle) (x : Word) (n : ℕ) :
    ∑ w ∈ allWordsOfLen n, (hitCoins V P A x w).card =
      ((wordList n).map (fun w => hitCountList V P A x w)).sum := by
  simp_rw [hitCoins_card_eq_list]
  rfl

/-- Pure kernel-decidable integer witness certificate for `n = 3` (`q = 2`, `4` coins):
checked directly by `decide` with zero quotient overhead. -/
theorem witness_n3_counts_decide :
    3 * witnessVerifier3.queryBound 3 < 2 ^ 3 ∧
    acceptCountList witnessVerifier3 witnessHonestProver emptyOracle (unaryWord 3) = 4 ∧
    ((wordList 3).map (fun w =>
      hitCountList witnessVerifier3 witnessHonestProver emptyOracle (unaryWord 3) w)).sum = 8 ∧
    witnessWord3.length = 3 ∧
    hitCountList witnessVerifier3 witnessHonestProver emptyOracle (unaryWord 3) witnessWord3 = 1 ∧
    acceptCountList witnessVerifier3 witnessHonestProver
      (insertOracle emptyOracle witnessWord3) (unaryWord 3) = 3 := by
  decide

/-- **Kernel-Checked `n = 3` Fortnow–Sipser Witness:**
Verifies `3 * 2 < 8`, exact acceptance probability `1 ≥ 2/3` on `emptyOracle`, tight double
counting `∑ hitProb = 2 ≤ 2`, explicit witness `w3*` with `hitProb = 1/4 < 1/3`, and
post-flip acceptance probability `3/4 > 1/3` after inserting `w3*`. -/
theorem witness_n3_fortnow_sipser_decide :
    3 * witnessVerifier3.queryBound 3 < 2 ^ 3 ∧
    acceptProb witnessVerifier3 witnessHonestProver emptyOracle (unaryWord 3) = 1 ∧
    (∑ w ∈ allWordsOfLen 3,
      hitProb witnessVerifier3 witnessHonestProver emptyOracle (unaryWord 3) w) = 2 ∧
    witnessWord3.length = 3 ∧
    hitProb witnessVerifier3 witnessHonestProver emptyOracle (unaryWord 3) witnessWord3 = 1 / 4 ∧
    hitProb witnessVerifier3 witnessHonestProver emptyOracle (unaryWord 3) witnessWord3 < 1 / 3 ∧
    acceptProb witnessVerifier3 witnessHonestProver
      (insertOracle emptyOracle witnessWord3) (unaryWord 3) = 3 / 4 ∧
    (1 : ℚ) / 3 < acceptProb witnessVerifier3 witnessHonestProver
      (insertOracle emptyOracle witnessWord3) (unaryWord 3) := by
  obtain ⟨hq, hacc, hsum, hlen, hhit, hflip⟩ := witness_n3_counts_decide
  have hsumQ : (∑ w ∈ allWordsOfLen 3,
      hitProb witnessVerifier3 witnessHonestProver emptyOracle (unaryWord 3) w) = 2 := by
    unfold hitProb
    rw [← Finset.sum_div]
    have hc : (∑ w ∈ allWordsOfLen 3,
        ((hitCoins witnessVerifier3 witnessHonestProver emptyOracle (unaryWord 3) w).card : ℚ)) =
        ((∑ w ∈ allWordsOfLen 3,
          (hitCoins witnessVerifier3 witnessHonestProver emptyOracle (unaryWord 3) w).card : ℕ) : ℚ) := by
      push_cast; rfl
    rw [hc, sum_hitCoins_eq_list, hsum]
    norm_num [witnessVerifier3]
  have haccQ : acceptProb witnessVerifier3 witnessHonestProver emptyOracle (unaryWord 3) = 1 := by
    unfold acceptProb
    rw [acceptCoins_card_eq_list, hacc]
    norm_num [witnessVerifier3]
  have hhitQ : hitProb witnessVerifier3 witnessHonestProver emptyOracle (unaryWord 3) witnessWord3 =
      1 / 4 := by
    unfold hitProb
    rw [hitCoins_card_eq_list, hhit]
    norm_num [witnessVerifier3]
  have hflipQ : acceptProb witnessVerifier3 witnessHonestProver
      (insertOracle emptyOracle witnessWord3) (unaryWord 3) = 3 / 4 := by
    unfold acceptProb
    rw [acceptCoins_card_eq_list, hflip]
    norm_num [witnessVerifier3]
  refine ⟨hq, haccQ, hsumQ, hlen, hhitQ, by rw [hhitQ]; norm_num, hflipQ, by rw [hflipQ]; norm_num⟩

/-- Pure kernel-decidable integer witness certificate for `n = 4` (`q = 4`, `4` coins):
checked directly by `decide` with zero quotient overhead. -/
theorem witness_n4_counts_decide :
    3 * witnessVerifier4.queryBound 4 < 2 ^ 4 ∧
    acceptCountList witnessVerifier4 witnessHonestProver emptyOracle (unaryWord 4) = 4 ∧
    ((wordList 4).map (fun w =>
      hitCountList witnessVerifier4 witnessHonestProver emptyOracle (unaryWord 4) w)).sum = 16 ∧
    witnessWord4.length = 4 ∧
    hitCountList witnessVerifier4 witnessHonestProver emptyOracle (unaryWord 4) witnessWord4 = 1 ∧
    acceptCountList witnessVerifier4 witnessHonestProver
      (insertOracle emptyOracle witnessWord4) (unaryWord 4) = 3 := by
  decide

/-- **Kernel-Checked `n = 4` Fortnow–Sipser Witness:**
Verifies `3 * 4 < 16`, exact acceptance probability `1 ≥ 2/3` on `emptyOracle`, tight double
counting `∑ hitProb = 4 ≤ 4`, explicit witness `w4*` with `hitProb = 1/4 < 1/3`, and
post-flip acceptance probability `3/4 > 1/3` after inserting `w4*`. -/
theorem witness_n4_fortnow_sipser_decide :
    3 * witnessVerifier4.queryBound 4 < 2 ^ 4 ∧
    acceptProb witnessVerifier4 witnessHonestProver emptyOracle (unaryWord 4) = 1 ∧
    (∑ w ∈ allWordsOfLen 4,
      hitProb witnessVerifier4 witnessHonestProver emptyOracle (unaryWord 4) w) = 4 ∧
    witnessWord4.length = 4 ∧
    hitProb witnessVerifier4 witnessHonestProver emptyOracle (unaryWord 4) witnessWord4 = 1 / 4 ∧
    hitProb witnessVerifier4 witnessHonestProver emptyOracle (unaryWord 4) witnessWord4 < 1 / 3 ∧
    acceptProb witnessVerifier4 witnessHonestProver
      (insertOracle emptyOracle witnessWord4) (unaryWord 4) = 3 / 4 ∧
    (1 : ℚ) / 3 < acceptProb witnessVerifier4 witnessHonestProver
      (insertOracle emptyOracle witnessWord4) (unaryWord 4) := by
  obtain ⟨hq, hacc, hsum, hlen, hhit, hflip⟩ := witness_n4_counts_decide
  have hsumQ : (∑ w ∈ allWordsOfLen 4,
      hitProb witnessVerifier4 witnessHonestProver emptyOracle (unaryWord 4) w) = 4 := by
    unfold hitProb
    rw [← Finset.sum_div]
    have hc : (∑ w ∈ allWordsOfLen 4,
        ((hitCoins witnessVerifier4 witnessHonestProver emptyOracle (unaryWord 4) w).card : ℚ)) =
        ((∑ w ∈ allWordsOfLen 4,
          (hitCoins witnessVerifier4 witnessHonestProver emptyOracle (unaryWord 4) w).card : ℕ) : ℚ) := by
      push_cast; rfl
    rw [hc, sum_hitCoins_eq_list, hsum]
    norm_num [witnessVerifier4]
  have haccQ : acceptProb witnessVerifier4 witnessHonestProver emptyOracle (unaryWord 4) = 1 := by
    unfold acceptProb
    rw [acceptCoins_card_eq_list, hacc]
    norm_num [witnessVerifier4]
  have hhitQ : hitProb witnessVerifier4 witnessHonestProver emptyOracle (unaryWord 4) witnessWord4 =
      1 / 4 := by
    unfold hitProb
    rw [hitCoins_card_eq_list, hhit]
    norm_num [witnessVerifier4]
  have hflipQ : acceptProb witnessVerifier4 witnessHonestProver
      (insertOracle emptyOracle witnessWord4) (unaryWord 4) = 3 / 4 := by
    unfold acceptProb
    rw [acceptCoins_card_eq_list, hflip]
    norm_num [witnessVerifier4]
  refine ⟨hq, haccQ, hsumQ, hlen, hhitQ, by rw [hhitQ]; norm_num, hflipQ, by rw [hflipQ]; norm_num⟩

/-- Both finite witnesses also refute `CoUnaryLang` membership after single-point insertion. -/
theorem witness_n3_n4_not_mem_coUnary :
    ¬ CoUnaryLang (insertOracle emptyOracle witnessWord3) (unaryWord 3) ∧
    ¬ CoUnaryLang (insertOracle emptyOracle witnessWord4) (unaryWord 4) := by
  constructor
  · intro h
    have hf := (mem_coUnaryLang_unaryWord _ 3).mp h witnessWord3 rfl
    simp [insertOracle] at hf
  · intro h
    have hf := (mem_coUnaryLang_unaryWord _ 4).mp h witnessWord4 rfl
    simp [insertOracle] at hf

end PNP.FS88
