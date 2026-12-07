/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Wrathall76QBFkCompletenessCore

/-!
# Wrathall 1976: Oracle Hierarchy vs. Alternating Quantifiers, Collapse, and Sharpness

This module formalizes Flagship Theorems 2 and 3 of Celia Wrathall, *"Complete sets and the
polynomial-time hierarchy"*, *Theoretical Computer Science* **3**(1):23–33 (October 1976),
`doi:10.1016/0304-3975(76)90062-1`.

## Main Contents

1. **Concrete Adaptive Polynomial-Time Oracle Machines (`PolyTimeOracleMachine`, `InOracleP`,
   `InOracleNP`, `InOracleSigma`, `InOraclePi`, `InOracleDelta`):**
   An adaptive polynomial-time oracle machine makes `qCnt(|x|)` sequential queries to an oracle
   `A : Lang`, computing each query `q_i` via a concrete `PolyTimeTransducer` on `(x, hist_i)`
   (where `hist_i` is the bitstring of prior oracle answers) and deciding acceptance via a concrete
   `PolyTimeMachine` on `(x, fullAns)`, with proved explicit polynomial bounds on query count,
   query length, and total step count.
2. **Flagship Theorem 2 (`wrathall76_oracle_iff_quantifier`, Wrathall 1976 Theorem 2.1):**
   For every `k : ℕ` and language `L : Lang`, `InOracleSigma k L ↔ InQuantSigma k L` and
   `InOraclePi k L ↔ InQuantPi k L`, together with `Δ_{k+1}^P ⊆ Σ_{k+1}^P ∩ Π_{k+1}^P`.
3. **Flagship Theorem 3 (Upward Collapse, Complete-Set Collapse, Sharpness, & `decide` Witnesses):**
   - `ph_upward_collapse_sigma_eq_pi`: if `Σ_k^P = Π_k^P` (`k ≥ 1`), then `Σ_j^P = Π_j^P = Σ_k^P`
     for all `j ≥ k`.
   - `ph_collapse_from_qbfk_reduction`: if `QBF_{k+1} ≤_m^p QBF_k` (`k ≥ 1`), then the entire
     polynomial hierarchy collapses to `Σ_k^P`.
   - `quant_contraction_vs_alternation_sharpness`: adjacent same-sign quantifier contraction adds
     zero alternation power while alternating `∃∀` vs `∀∃` strictly separates on the concrete
     2-variable `x ↔ y` matrix (`decide`-verified).
   - `tseitinExistCNF3_forall_wires_false` and `even_k_dual_wire_sharpness`: existential Tseitin
     3-CNF clauses can never hold universally over all gate-wire assignments on any nonempty
     circuit, explaining why even-`k` `QBF_k` completeness uses De Morgan dualized universal 3-DNF
     Tseitin compilation to avoid creating a spurious `(k+1)`-st alternation.
   - Kernel-checked `decide`/`rfl` witnesses for concrete true and false `QBF_1`, `QBF_2`, `QBF_3`
     instances and end-to-end execution of `compileQBFkInst` on concrete small verifiers.
-/

set_option autoImplicit false

namespace PNP.Wrathall76OracleVsQuantifierTheorem

open PNP.Wrathall76AlternatingQuantifierCore
open PNP.Wrathall76QBFkCompletenessCore

/-! ## Section 1: Concrete Adaptive Polynomial-Time Oracle Machines and Oracle Hierarchy -/

/-- Concrete adaptive polynomial-time oracle machine with explicit syntactic polynomial bounds:
on input `x`, it issues `qCnt.eval |x|` adaptive queries computed by `queryFn` from `(x, hist_i)`
(where `hist_i` records the previous `i` oracle answers) and decides acceptance via `acceptFn`
on `(x, fullAnswers)`. -/
structure PolyTimeOracleMachine where
  /- Explicit polynomial bound on the number of adaptive oracle queries. -/
  qCnt : PolyBound
  /- Deterministic polynomial-time transducer mapping `(x, priorAnswers)` to the next query. -/
  queryFn : PolyTimeTransducer
  /- Deterministic polynomial-time verifier mapping `(x, fullAnswers)` to the Boolean output. -/
  acceptFn : PolyTimeMachine

/-- Runs `m` sequential adaptive oracle queries for `M` with oracle `A` on input `x`, returning the
length-`m` word of oracle answer bits `[A q_0, ..., A q_{m-1}]`. -/
def oracleHistory (M : PolyTimeOracleMachine) (A : Lang) (x : Word) : ℕ → Word
  | 0 => []
  | i + 1 =>
    let h := oracleHistory M A x i
    h ++ [A (M.queryFn.run (pairWord x h))]

/-- Exact list of the first `m` adaptive queries issued by `M` with oracle `A` on input `x`. -/
def oracleQueries (M : PolyTimeOracleMachine) (A : Lang) (x : Word) : ℕ → List Word
  | 0 => []
  | i + 1 =>
    let h := oracleHistory M A x i
    oracleQueries M A x i ++ [M.queryFn.run (pairWord x h)]

/-- Concrete acceptance bit of `M` with oracle `A` on input `x`. -/
def PolyTimeOracleMachine.run (M : PolyTimeOracleMachine) (A : Lang) (x : Word) : Bool :=
  M.acceptFn.run (pairWord x (oracleHistory M A x (M.qCnt.eval x.length)))

/-- Exact cumulative step count across the first `m` adaptive query computations of `M`. -/
def oracleQuerySteps (M : PolyTimeOracleMachine) (A : Lang) (x : Word) : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
    let h := oracleHistory M A x i
    oracleQuerySteps M A x i + M.queryFn.steps (pairWord x h)

/-- Total concrete step count of `M` with oracle `A` on input `x` (all adaptive query
computations plus the final acceptance check). -/
def oracleSteps (M : PolyTimeOracleMachine) (A : Lang) (x : Word) : ℕ :=
  oracleQuerySteps M A x (M.qCnt.eval x.length) +
    M.acceptFn.steps (pairWord x (oracleHistory M A x (M.qCnt.eval x.length)))

/-- Explicit polynomial bound on `|pairWord x hist|` for any history of length `≤ qCnt(|x|)`. -/
def PolyTimeOracleMachine.stateLenBound (M : PolyTimeOracleMachine) : PolyBound :=
  (((PolyBound.const 2).mul PolyBound.linear).add (PolyBound.const 1)).add M.qCnt

/-- Explicit polynomial upper bound on the length of every adaptive query issued by `M`. -/
def PolyTimeOracleMachine.queryLenBound (M : PolyTimeOracleMachine) : PolyBound :=
  M.queryFn.outBound.comp M.stateLenBound

/-- Explicit polynomial upper bound on total steps `oracleSteps M A x`. -/
def PolyTimeOracleMachine.timeBound (M : PolyTimeOracleMachine) : PolyBound :=
  (M.qCnt.mul (M.queryFn.clock.comp M.stateLenBound)).add (M.acceptFn.clock.comp M.stateLenBound)

/-- Length of `oracleHistory M A x m` is always exactly `m`. -/
@[simp] theorem oracleHistory_length (M : PolyTimeOracleMachine) (A : Lang) (x : Word) :
    ∀ m : ℕ, (oracleHistory M A x m).length = m
  | 0 => rfl
  | i + 1 => by simp [oracleHistory, oracleHistory_length M A x i]

/-- Number of adaptive queries recorded in `oracleQueries M A x m` is exactly `m`. -/
@[simp] theorem oracleQueries_length (M : PolyTimeOracleMachine) (A : Lang) (x : Word) :
    ∀ m : ℕ, (oracleQueries M A x m).length = m
  | 0 => rfl
  | i + 1 => by simp [oracleQueries, oracleQueries_length M A x i]

/-- Taking the first `i ≤ m` bits of `oracleHistory M A x m` recovers `oracleHistory M A x i`. -/
theorem oracleHistory_take (M : PolyTimeOracleMachine) (A : Lang) (x : Word) :
    ∀ {i m : ℕ}, i ≤ m → (oracleHistory M A x m).take i = oracleHistory M A x i
  | 0, 0, _ => rfl
  | _ + 1, 0, h => by omega
  | i, m + 1, h => by
    by_cases him : i ≤ m
    · simp only [oracleHistory]
      rw [List.take_append_of_le_length (by rw [oracleHistory_length]; exact him)]
      exact oracleHistory_take M A x him
    · obtain rfl : i = m + 1 := by omega
      rw [List.take_of_length_le (by rw [oracleHistory_length])]

/-- Bit `i < m` of `oracleHistory M A x m` is `A` evaluated on the `i`-th adaptive query. -/
theorem oracleHistory_getD (M : PolyTimeOracleMachine) (A : Lang) (x : Word) :
    ∀ {i m : ℕ}, i < m →
      (oracleHistory M A x m).getD i false = A (M.queryFn.run (pairWord x (oracleHistory M A x i)))
  | _, 0, h => by cases h
  | i, m + 1, h => by
    simp only [oracleHistory]
    by_cases him : i < m
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [oracleHistory_length]; exact him),
        ← List.getD_eq_getElem?_getD]
      exact oracleHistory_getD M A x him
    · obtain rfl : i = m := by omega
      have hget := getD_append_singleton_last (oracleHistory M A x i)
        (A (M.queryFn.run (pairWord x (oracleHistory M A x i))))
      rwa [oracleHistory_length] at hget

/-- Uniqueness of adaptive oracle answer transcripts: any bitstring `ans` of length `m` whose
`i`-th bit matches `A (M.queryFn.run (pairWord x (ans.take i)))` equals `oracleHistory M A x m`. -/
theorem oracleHistory_eq_of_ans (M : PolyTimeOracleMachine) (A : Lang) (x : Word) :
    ∀ (m : ℕ) (ans : Word), ans.length = m →
      (∀ i < m, ans.getD i false = A (M.queryFn.run (pairWord x (ans.take i)))) →
      ans = oracleHistory M A x m
  | 0, ans, hlen, _ => List.eq_nil_of_length_eq_zero hlen
  | m + 1, ans, hlen, hbits => by
    have hpreLen : (ans.take m).length = m := by rw [List.length_take]; omega
    have hpre : ans.take m = oracleHistory M A x m :=
      oracleHistory_eq_of_ans M A x m (ans.take m) hpreLen (fun i hi => by
        have h1 := hbits i (by omega)
        have htake : (ans.take m).take i = ans.take i := by rw [List.take_take, Nat.min_eq_left (by omega)]
        rw [htake, ← h1, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi, List.getD_eq_getElem?_getD])
    have hlast : ans.drop m = [ans.getD m false] := by
      have hm : m < ans.length := by omega
      rw [List.drop_eq_getElem_cons hm, List.drop_of_length_le (by omega)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]
    rw [← List.take_append_drop m ans, hlast, hbits m (by omega), hpre]; rfl

private theorem pairWord_history_length_le (M : PolyTimeOracleMachine) (A : Lang) (x : Word) {i : ℕ}
    (hi : i ≤ M.qCnt.eval x.length) :
    (pairWord x (oracleHistory M A x i)).length ≤ M.stateLenBound.eval x.length := by
  rw [pairWord_length, oracleHistory_length]
  have hm := PolyBound.eval_mul_eq (PolyBound.const 2) PolyBound.linear x.length
  have ha1 := PolyBound.eval_add_le ((PolyBound.const 2).mul PolyBound.linear) (PolyBound.const 1) x.length
  have ha2 := PolyBound.eval_add_le (((PolyBound.const 2).mul PolyBound.linear).add (PolyBound.const 1)) M.qCnt x.length
  simp only [PolyBound.eval_const, PolyBound.eval_linear] at hm ha1 ha2
  change 2 * x.length + 1 + i ≤
    ((((PolyBound.const 2).mul PolyBound.linear).add (PolyBound.const 1)).add M.qCnt).eval x.length
  omega

/-- Every adaptive query issued by `M` within its `qCnt.eval |x|` query budget has length bounded
by `M.queryLenBound.eval |x|`. -/
theorem oracleQuery_len_le (M : PolyTimeOracleMachine) (A : Lang) (x : Word) {i : ℕ}
    (hi : i ≤ M.qCnt.eval x.length) :
    (M.queryFn.run (pairWord x (oracleHistory M A x i))).length ≤ M.queryLenBound.eval x.length :=
  Nat.le_trans (M.queryFn.length_le_outBound _)
    (Nat.le_trans (M.queryFn.outBound.eval_mono (pairWord_history_length_le M A x hi))
      (PolyBound.eval_comp_le M.queryFn.outBound M.stateLenBound x.length))

/-- Every query in `oracleQueries M A x (M.qCnt.eval |x|)` has length `≤ M.queryLenBound.eval |x|`. -/
theorem oracleQueries_mem_len_le (M : PolyTimeOracleMachine) (A : Lang) (x : Word) :
    ∀ {m : ℕ}, m ≤ M.qCnt.eval x.length →
      ∀ q ∈ oracleQueries M A x m, q.length ≤ M.queryLenBound.eval x.length
  | 0, _, _, hq => by simp [oracleQueries] at hq
  | i + 1, hi, q, hq => by
    simp only [oracleQueries, List.mem_append, List.mem_singleton] at hq
    rcases hq with hmem | rfl
    · exact oracleQueries_mem_len_le M A x (by omega) q hmem
    · exact oracleQuery_len_le M A x (by omega)

private theorem oracleQuerySteps_le (M : PolyTimeOracleMachine) (A : Lang) (x : Word) :
    ∀ {m : ℕ}, m ≤ M.qCnt.eval x.length →
      oracleQuerySteps M A x m ≤ m * (M.queryFn.clock.comp M.stateLenBound).eval x.length
  | 0, _ => Nat.zero_le _
  | i + 1, hi => by
    have ih := oracleQuerySteps_le M A x (m := i) (by omega)
    have hstep : M.queryFn.steps (pairWord x (oracleHistory M A x i)) ≤
        (M.queryFn.clock.comp M.stateLenBound).eval x.length :=
      Nat.le_trans (M.queryFn.steps_le_clock _)
        (Nat.le_trans (M.queryFn.clock.eval_mono (pairWord_history_length_le M A x (by omega)))
          (PolyBound.eval_comp_le M.queryFn.clock M.stateLenBound x.length))
    simp only [oracleQuerySteps, Nat.succ_mul]
    omega

/-- Total step count `oracleSteps M A x` is explicitly bounded by `M.timeBound.eval |x|`. -/
theorem oracleSteps_le_timeBound (M : PolyTimeOracleMachine) (A : Lang) (x : Word) :
    oracleSteps M A x ≤ M.timeBound.eval x.length := by
  unfold oracleSteps PolyTimeOracleMachine.timeBound
  have hq := oracleQuerySteps_le M A x (Nat.le_refl _)
  have ha : M.acceptFn.steps (pairWord x (oracleHistory M A x (M.qCnt.eval x.length))) ≤
      (M.acceptFn.clock.comp M.stateLenBound).eval x.length :=
    Nat.le_trans (M.acceptFn.steps_le_clock _)
      (Nat.le_trans (M.acceptFn.clock.eval_mono (pairWord_history_length_le M A x (Nat.le_refl _)))
        (PolyBound.eval_comp_le M.acceptFn.clock M.stateLenBound x.length))
  have hm := PolyBound.eval_mul_eq M.qCnt (M.queryFn.clock.comp M.stateLenBound) x.length
  have hadd := PolyBound.eval_add_le (M.qCnt.mul (M.queryFn.clock.comp M.stateLenBound))
    (M.acceptFn.clock.comp M.stateLenBound) x.length
  omega

/-- Deterministic polynomial-time oracle class `P^A`. -/
def InOracleP (A : Lang) (L : Lang) : Prop :=
  ∃ M : PolyTimeOracleMachine, ∀ x : Word, M.run A x = L x

/-- Nondeterministic polynomial-time oracle class `NP^A`. -/
def InOracleNP (A : Lang) (L : Lang) : Prop :=
  ∃ (p : PolyBound) (M : PolyTimeOracleMachine),
    ∀ x : Word, L x = true ↔ ∃ y : Word, y.length ≤ p.eval x.length ∧ M.run A (pairWord x y) = true

/-- Oracle polynomial hierarchy `Σ_k^{orac}`: `Σ_0^{orac} = P`, `Σ_{k+1}^{orac} = NP^{Σ_k^{orac}}`. -/
def InOracleSigma : ℕ → Lang → Prop
  | 0, L => InP L
  | k + 1, L => ∃ A : Lang, InOracleSigma k A ∧ InOracleNP A L

/-- Co-oracle polynomial hierarchy `Π_k^{orac} = co-Σ_k^{orac}`. -/
def InOraclePi (k : ℕ) (L : Lang) : Prop :=
  InOracleSigma k (complLang L)

/-- Deterministic oracle levels `Δ_0^{orac} = P`, `Δ_{k+1}^{orac} = P^{Σ_k^{orac}}`. -/
def InOracleDelta : ℕ → Lang → Prop
  | 0, L => InP L
  | k + 1, L => ∃ A : Lang, InOracleSigma k A ∧ InOracleP A L

/-- Every language in `P` lies in `P^A` for every oracle `A` (zero queries). -/
theorem inP_subset_inOracleP (A : Lang) {L : Lang} (hL : InP L) : InOracleP A L := by
  rcases hL with ⟨M, hM⟩
  refine ⟨⟨PolyBound.const 0, ⟨.id⟩, ⟨.comp M.prog (.fst .id)⟩⟩, fun x => ?_⟩
  simp only [PolyTimeOracleMachine.run, PolyTimeMachine.run, evalB, evalW, fstWord_pairWord]
  exact hM x

/-- `P^A` is closed under complementation for every oracle `A`. -/
theorem inOracleP_compl {A L : Lang} (hL : InOracleP A L) : InOracleP A (complLang L) := by
  rcases hL with ⟨M, hM⟩
  refine ⟨⟨M.qCnt, M.queryFn, ⟨.not M.acceptFn.prog⟩⟩, fun x => ?_⟩
  have hhist : ∀ m, oracleHistory ⟨M.qCnt, M.queryFn, ⟨.not M.acceptFn.prog⟩⟩ A x m = oracleHistory M A x m := by
    intro m; induction m with
    | zero => rfl
    | succ i ih => simp [oracleHistory, ih]
  simp only [PolyTimeOracleMachine.run, PolyTimeMachine.run, evalB, hhist, complLang]
  exact congrArg Bool.not (hM x)

/-- Every language in `P^A` lies in `NP^A` (dummy empty witness, truncating the adaptive answer
transcript to `M.qCnt.eval |x|`). -/
theorem inOracleP_subset_inOracleNP {A L : Lang} (hL : InOracleP A L) : InOracleNP A L := by
  rcases hL with ⟨M, hM⟩
  let M' : PolyTimeOracleMachine :=
    ⟨M.qCnt,
      ⟨.comp M.queryFn.prog (.pair (.fst (.fst .id)) (.snd .id))⟩,
      ⟨.comp M.acceptFn.prog (.pair (.fst (.fst .id))
        (.slice (.snd .id) (.const []) (polyBoundUnaryProg M.qCnt (.fst (.fst .id)))))⟩⟩
  refine ⟨PolyBound.const 0, M', fun x => ?_⟩
  have hhist : ∀ (y : Word) (m : ℕ), oracleHistory M' A (pairWord x y) m = oracleHistory M A x m := by
    intro y m; induction m with
    | zero => rfl
    | succ i ih =>
      simp only [oracleHistory, ih, M', PolyTimeTransducer.run, evalW, evalW_pair, fstWord_pairWord, sndWord_pairWord]
  have hrun : ∀ y : Word, M'.run A (pairWord x y) = M.run A x := fun y => by
    have hle : M.qCnt.eval x.length ≤ M.qCnt.eval (pairWord x y).length :=
      M.qCnt.eval_mono (by rw [pairWord_length]; omega)
    simp only [PolyTimeOracleMachine.run, PolyTimeMachine.run, M', evalB, evalW, evalW_pair, fstWord_pairWord,
      sndWord_pairWord, List.length_nil, List.drop_zero, evalW_polyBoundUnaryProg_length, hhist]
    rw [oracleHistory_take M A x hle]
  constructor
  · intro hx; exact ⟨[], by simp, by rw [hrun, hM, hx]⟩
  · rintro ⟨y, _, hy⟩; rw [hrun, hM] at hy; exact hy

/-! ## Section 2: Flagship Theorem 2 — Oracle Hierarchy ↔ Alternating Quantifiers (Wrathall 1976 Thm 2.1) -/

/-- Direction `Quant → Oracle`: every language in `Σ_k^P` belongs to `Σ_k^{orac}`. -/
theorem inQuantSigma_imp_inOracleSigma : ∀ (k : ℕ) (L : Lang), InQuantSigma k L → InOracleSigma k L
  | 0, _, h => h
  | k + 1, L, ⟨p, R, hR, hL⟩ => by
    have hA : InOracleSigma k (complLang R) :=
      inQuantSigma_imp_inOracleSigma k (complLang R) ((inQuantPi_iff_compl_inQuantSigma k R).mp hR)
    refine ⟨complLang R, hA, p, ⟨PolyBound.const 1, ⟨.fst .id⟩, ⟨.not (.bitAt (.snd .id) (.const []))⟩⟩, fun x => ?_⟩
    simp only [hL x, PolyTimeOracleMachine.run, PolyBound.eval_const, oracleHistory, List.nil_append,
      PolyTimeTransducer.run, PolyTimeMachine.run, evalB, evalB_bitAt, evalW, fstWord_pairWord,
      sndWord_pairWord, List.length_nil, List.getD_cons_zero, complLang, Bool.not_not]

private theorem poly_pair_bound (a b : PolyBound) (n : ℕ) :
    2 * a.eval n + 1 + b.eval n ≤ ((((PolyBound.const 2).mul a).add (PolyBound.const 1)).add b).eval n := by
  have hm := PolyBound.eval_mul_eq (PolyBound.const 2) a n
  have ha1 := PolyBound.eval_add_le ((PolyBound.const 2).mul a) (PolyBound.const 1) n
  have ha2 := PolyBound.eval_add_le (((PolyBound.const 2).mul a).add (PolyBound.const 1)) b n
  simp only [PolyBound.eval_const] at hm ha1 ha2; omega

private theorem pairWord_length_le_poly {a b : PolyBound} {u v : Word} {n : ℕ}
    (hu : u.length ≤ a.eval n) (hv : v.length ≤ b.eval n) :
    (pairWord u v).length ≤ ((((PolyBound.const 2).mul a).add (PolyBound.const 1)).add b).eval n := by
  rw [pairWord_length]; have := poly_pair_bound a b n; omega

/-- Helper: fixed-width `encodePad` table packing `N` words `f 0, ..., f (N - 1)` into width `W + 1`. -/
private def packPadTable (W N : ℕ) (f : ℕ → Word) : Word :=
  (List.range N).flatMap fun i => encodePad W (f i)

private theorem packPadTable_length (W : ℕ) (f : ℕ → Word) :
    ∀ N : ℕ, (packPadTable W N f).length = N * (W + 1)
  | 0 => by simp [packPadTable]
  | N + 1 => by
    simp only [packPadTable, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.length_append, encodePad_length, Nat.succ_mul]
    exact congrArg (· + (W + 1)) (packPadTable_length W f N)

private theorem packPadTable_slice (W : ℕ) (f : ℕ → Word) :
    ∀ {N i : ℕ}, i < N →
      ((packPadTable W N f).drop (i * (W + 1))).take (W + 1) = encodePad W (f i)
  | 0, _, hi => by cases hi
  | N + 1, i, hi => by
    have hpreLen : (packPadTable W N f).length = N * (W + 1) := packPadTable_length W f N
    have hdecomp : packPadTable W (N + 1) f = packPadTable W N f ++ encodePad W (f N) := by
      simp [packPadTable, List.range_succ]
    rw [hdecomp]
    by_cases hiN : i < N
    · have hle : i * (W + 1) + (W + 1) ≤ (packPadTable W N f).length := by
        rw [hpreLen]
        have := Nat.mul_le_mul_right (W + 1) (show i + 1 ≤ N by omega)
        rw [Nat.succ_mul] at this; exact this
      rw [List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by rw [List.length_drop]; omega)]
      exact packPadTable_slice W f hiN
    · obtain rfl : i = N := by omega
      rw [← hpreLen, List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append,
        List.take_of_length_le (by rw [encodePad_length])]

/-- Direction `Oracle → Quant` at level `k = 1`: `NP^P ⊆ Σ_1^P`. -/
private theorem inOracleNP_of_inP {A L : Lang} (hA : InP A) (hL : InOracleNP A L) : InQuantSigma 1 L := by
  rcases hA with ⟨MA, hMA⟩
  rcases hL with ⟨p, M, hM⟩
  let pairXYB : PolyBound := (((PolyBound.const 2).mul PolyBound.linear).add (PolyBound.const 1)).add p
  let cntB : PolyBound := M.qCnt.comp pairXYB
  let totalB : PolyBound := (((PolyBound.const 2).mul p).add (PolyBound.const 1)).add cntB
  let xW : WordProg := .fst .id
  let wW : WordProg := .snd .id
  let yW : WordProg := .fst wW
  let ansW : WordProg := .snd wW
  let xyW : WordProg := .pair xW yW
  let qCntW : WordProg := polyBoundUnaryProg M.qCnt xyW
  let inAns : BoolProg := .leLen (.append (.unaryExpr (.loopVar 0)) (.const [true])) ansW
  let queryAtI : WordProg := .comp M.queryFn.prog (.pair xyW (.slice ansW (.const []) (.unaryExpr (.loopVar 0))))
  let bitI : BoolProg := .bitAt ansW (.unaryExpr (.loopVar 0))
  let ansAtI : BoolProg := .comp MA.prog queryAtI
  let bitEqI : BoolProg := .or (.and bitI ansAtI) (.and (.not bitI) (.not ansAtI))
  let verM : PolyTimeMachine :=
    ⟨.and (.isPair wW)
      (.and (.leLen yW (polyBoundUnaryProg p xW))
        (.and (.and (.leLen ansW qCntW) (.leLen qCntW ansW))
          (.and (.forAllIdx .inputLen (.or (.not inAns) bitEqI))
            (.comp M.acceptFn.prog (.pair xyW ansW)))))⟩
  refine ⟨totalB, verM.run, ⟨verM, fun _ => rfl⟩, fun x => ?_⟩
  have hboolIff : ∀ a b : Bool, ((a && b) || (!a && !b)) = true ↔ a = b := by
    intro a b; cases a <;> cases b <;> decide
  rw [hM x]
  constructor
  · rintro ⟨y, hy, hacc⟩
    let ans := oracleHistory M A (pairWord x y) (M.qCnt.eval (pairWord x y).length)
    have hxyLen : (pairWord x y).length ≤ pairXYB.eval x.length :=
      pairWord_length_le_poly (by simp [PolyBound.eval_linear]) hy
    have hansLen : ans.length ≤ cntB.eval x.length := by
      rw [oracleHistory_length]
      exact Nat.le_trans (M.qCnt.eval_mono hxyLen) (PolyBound.eval_comp_le M.qCnt pairXYB x.length)
    refine ⟨pairWord y ans, pairWord_length_le_poly hy hansLen, ?_⟩
    simp only [verM, PolyTimeMachine.run, evalB, evalB_or, evalB_bitAt, evalW, evalW_pair, xW, wW, yW, ansW, xyW,
      qCntW, inAns, queryAtI, bitI, ansAtI, bitEqI, fstWord_pairWord, sndWord_pairWord, unpairWord_pairWord,
      Option.isSome_some, evalW_polyBoundUnaryProg_length, PolyNatExpr.eval, List.length_append,
      List.length_replicate, List.length_singleton, List.length_nil, List.drop_zero, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, hboolIff, List.getD_cons_zero]
    refine ⟨trivial, hy, ⟨by rw [oracleHistory_length], by rw [oracleHistory_length]⟩, fun i _ => ?_, hacc⟩
    by_cases hi : i < ans.length
    · right
      have hi' : i < M.qCnt.eval (pairWord x y).length := by rwa [oracleHistory_length] at hi
      change ans.getD i false = MA.run (M.queryFn.run (pairWord (pairWord x y) (ans.take i)))
      rw [hMA, oracleHistory_getD M A (pairWord x y) hi', oracleHistory_take M A (pairWord x y) (by omega)]
    · left; omega
  · rintro ⟨w, _, hok⟩
    simp only [verM, PolyTimeMachine.run, evalB, evalB_or, evalB_bitAt, evalW, evalW_pair, xW, wW, yW, ansW, xyW,
      qCntW, inAns, queryAtI, bitI, ansAtI, bitEqI, fstWord_pairWord, sndWord_pairWord,
      evalW_polyBoundUnaryProg_length, PolyNatExpr.eval, List.length_append, List.length_replicate,
      List.length_singleton, List.length_nil, List.drop_zero, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      hboolIff, List.getD_cons_zero, Option.isSome_iff_exists] at hok
    rcases hok with ⟨⟨⟨y, ans⟩, hu⟩, hy, ⟨hl1, hl2⟩, hall, hacc⟩
    have hw : w = pairWord y ans := unpairWord_sound hu
    subst hw
    simp only [fstWord_pairWord, sndWord_pairWord] at hy hl1 hl2 hall hacc
    have hEqLen : ans.length = M.qCnt.eval (pairWord x y).length := Nat.le_antisymm hl1 hl2
    have hansEq : ans = oracleHistory M A (pairWord x y) (M.qCnt.eval (pairWord x y).length) :=
      oracleHistory_eq_of_ans M A (pairWord x y) (M.qCnt.eval (pairWord x y).length) ans hEqLen (fun i hi => by
        have hltZ : i < (pairWord x (pairWord y ans)).length := by
          rw [pairWord_length, pairWord_length]; omega
        have hiAns : i + 1 ≤ ans.length := by omega
        have h1 := (hall i hltZ).resolve_left (not_not.mpr hiAns)
        change ans.getD i false = MA.run (M.queryFn.run (pairWord (pairWord x y) (ans.take i))) at h1
        rw [hMA] at h1; exact h1)
    refine ⟨y, hy, ?_⟩
    rw [PolyTimeOracleMachine.run, ← hansEq]; exact hacc

/-- Direction `Oracle → Quant` at level `k + 2` (`k' + 1` with `k' = k + 1 ≥ 1`):
`NP^{Σ_{k+1}^P} ⊆ Σ_{k+2}^P`. Uses one outer existential block guessing `(y, ans, uTable)` and
combines positive-query verification (`R_A ∈ Π_k^P ⊆ Π_{k+1}^P`) and negative-query verification
(`Aᶜ ∈ Π_{k+1}^P`) via `inQuantPi_bounded_forall` with zero extra quantifier alternations. -/
private theorem inOracleNP_of_inQuantSigma_succ {k : ℕ} {A L : Lang}
    (hA : InQuantSigma (k + 1) A) (hL : InOracleNP A L) : InQuantSigma (k + 2) L := by
  rcases hA with ⟨pA, RA, hRA, hAiff⟩
  rcases hL with ⟨p, M, hM⟩
  have hRA_pi : InQuantPi (k + 1) RA := inQuantPi_mono (Nat.le_succ k) hRA
  have hAc_pi : InQuantPi (k + 1) (complLang A) := (inQuantSigma_iff_compl_inQuantPi (k + 1) A).mp ⟨pA, RA, hRA, hAiff⟩
  let pairXYB : PolyBound := (((PolyBound.const 2).mul PolyBound.linear).add (PolyBound.const 1)).add p
  let cntB : PolyBound := M.qCnt.comp pairXYB
  let qLenB : PolyBound := M.queryLenBound.comp pairXYB
  let uMaxB : PolyBound := pA.comp qLenB
  let uSlotB : PolyBound := uMaxB.add (PolyBound.const 1)
  let uTabB : PolyBound := cntB.mul uSlotB
  let pairTailB : PolyBound := (((PolyBound.const 2).mul cntB).add (PolyBound.const 1)).add uTabB
  let totalB : PolyBound := (((PolyBound.const 2).mul p).add (PolyBound.const 1)).add pairTailB
  let xW : WordProg := .fst .id
  let wW : WordProg := .snd .id
  let yW : WordProg := .fst wW
  let tailW : WordProg := .snd wW
  let ansW : WordProg := .fst tailW
  let tabW : WordProg := .snd tailW
  let xyW : WordProg := .pair xW yW
  let qCntW : WordProg := polyBoundUnaryProg M.qCnt xyW
  let uSlotW : WordProg := polyBoundUnaryProg uSlotB xW
  let inAns : BoolProg := .leLen (.append (.unaryExpr (.loopVar 0)) (.const [true])) ansW
  let queryAtI : WordProg := .comp M.queryFn.prog (.pair xyW (.slice ansW (.const []) (.unaryExpr (.loopVar 0))))
  let uAtI : WordProg := .unpad (.slice tabW (.mulUnary (.unaryExpr (.loopVar 0)) uSlotW) uSlotW)
  let bitI : BoolProg := .bitAt ansW (.unaryExpr (.loopVar 0))
  let uLenOkI : BoolProg := .leLen uAtI (polyBoundUnaryProg pA queryAtI)
  let simM : PolyTimeMachine :=
    ⟨.and (.isPair wW)
      (.and (.isPair tailW)
        (.and (.leLen yW (polyBoundUnaryProg p xW))
          (.and (.and (.leLen ansW qCntW) (.leLen qCntW ansW))
            (.and (.forAllIdx .inputLen (.or (.not (.and inAns bitI)) uLenOkI))
              (.comp M.acceptFn.prog (.pair xyW ansW))))))⟩
  have hSimPi : InQuantPi (k + 1) simM.run := inQuantPi_mono (Nat.zero_le (k + 1)) ⟨simM, fun _ => rfl⟩
  -- Bounded universal check for positive answers `i < |ans| ∧ ans[i] = true → RA (pairWord q_i u_i) = true`.
  let zW : WordProg := .fst .id
  let idxW : WordProg := .snd .id
  let xZ : WordProg := .fst zW
  let wZ : WordProg := .snd zW
  let yZ : WordProg := .fst wZ
  let tailZ : WordProg := .snd wZ
  let ansZ : WordProg := .fst tailZ
  let tabZ : WordProg := .snd tailZ
  let xyZ : WordProg := .pair xZ yZ
  let qAtIdx : WordProg := .comp M.queryFn.prog (.pair xyZ (.slice ansZ (.const []) idxW))
  let uAtIdx : WordProg := .unpad (.slice tabZ (.mulUnary idxW (polyBoundUnaryProg uSlotB xZ))
    (polyBoundUnaryProg uSlotB xZ))
  let posGuardM : PolyTimeMachine :=
    ⟨.and (.leLen (.append idxW (.const [true])) ansZ) (.bitAt ansZ idxW)⟩
  let negGuardM : PolyTimeMachine :=
    ⟨.and (.leLen (.append idxW (.const [true])) ansZ) (.not (.bitAt ansZ idxW))⟩
  let posItemT : PolyTimeTransducer := ⟨.pair qAtIdx uAtIdx⟩
  let negItemT : PolyTimeTransducer := ⟨qAtIdx⟩
  let posLang : Lang := fun z =>
    decide (∀ i : ℕ, i < PolyBound.linear.eval z.length →
      posGuardM.run (pairWord z (List.replicate i true)) = true →
      RA (posItemT.run (pairWord z (List.replicate i true))) = true)
  let negLang : Lang := fun z =>
    decide (∀ i : ℕ, i < PolyBound.linear.eval z.length →
      negGuardM.run (pairWord z (List.replicate i true)) = true →
      complLang A (negItemT.run (pairWord z (List.replicate i true))) = true)
  have hPosPi : InQuantPi (k + 1) posLang :=
    inQuantPi_bounded_forall (Nat.succ_pos k) hRA_pi ⟨posGuardM, fun _ => rfl⟩ PolyBound.linear posItemT
      (fun z => by simp [posLang])
  have hNegPi : InQuantPi (k + 1) negLang :=
    inQuantPi_bounded_forall (Nat.succ_pos k) hAc_pi ⟨negGuardM, fun _ => rfl⟩ PolyBound.linear negItemT
      (fun z => by simp [negLang])
  let combLang : Lang := andLang simM.run (andLang posLang negLang)
  have hCombPi : InQuantPi (k + 1) combLang :=
    inQuantPi_and hSimPi (inQuantPi_and hPosPi hNegPi)
  refine ⟨totalB, combLang, hCombPi, fun x => ?_⟩
  rw [hM x]
  constructor
  · rintro ⟨y, hy, hacc⟩
    let N := M.qCnt.eval (pairWord x y).length
    let ans := oracleHistory M A (pairWord x y) N
    let W0 := uSlotB.eval x.length - 1
    have hW0pos : 1 ≤ uSlotB.eval x.length := by
      have := PolyBound.eval_add_le uMaxB (PolyBound.const 1) x.length
      simp only [PolyBound.eval_const] at this; dsimp only [uSlotB]; omega
    have hxyLen : (pairWord x y).length ≤ pairXYB.eval x.length :=
      pairWord_length_le_poly (by simp [PolyBound.eval_linear]) hy
    have hNle : N ≤ cntB.eval x.length :=
      Nat.le_trans (M.qCnt.eval_mono hxyLen) (PolyBound.eval_comp_le M.qCnt pairXYB x.length)
    have hUchoose : ∀ i : ℕ, ∃ u : Word,
        (i < N → ans.getD i false = true →
          u.length ≤ pA.eval (M.queryFn.run (pairWord (pairWord x y) (ans.take i))).length ∧
          RA (pairWord (M.queryFn.run (pairWord (pairWord x y) (ans.take i))) u) = true) ∧
        u.length ≤ W0 := fun i => by
      by_cases hc : i < N ∧ ans.getD i false = true
      · have hqA : A (M.queryFn.run (pairWord (pairWord x y) (ans.take i))) = true := by
          have hg := oracleHistory_getD M A (pairWord x y) hc.1
          have ht := oracleHistory_take M A (pairWord x y) (i := i) (m := N) (by omega)
          rw [ht, ← hg]; exact hc.2
        obtain ⟨u, huLen, huRA⟩ := (hAiff _).mp hqA
        have hqLen : (M.queryFn.run (pairWord (pairWord x y) (ans.take i))).length ≤ qLenB.eval x.length := by
          rw [oracleHistory_take M A (pairWord x y) (i := i) (m := N) (by omega)]
          exact Nat.le_trans (oracleQuery_len_le M A (pairWord x y) (by omega))
            (Nat.le_trans (M.queryLenBound.eval_mono hxyLen)
              (PolyBound.eval_comp_le M.queryLenBound pairXYB x.length))
        have huW0 : u.length ≤ W0 := by
          have h1 := Nat.le_trans huLen (Nat.le_trans (pA.eval_mono hqLen) (PolyBound.eval_comp_le pA qLenB x.length))
          have h2 := PolyBound.eval_add_le uMaxB (PolyBound.const 1) x.length
          simp only [PolyBound.eval_const] at h2; dsimp only [W0, uSlotB, uMaxB] at h2 ⊢; omega
        exact ⟨u, fun _ _ => ⟨huLen, huRA⟩, huW0⟩
      · exact ⟨[], fun h1 h2 => (hc ⟨h1, h2⟩).elim, Nat.zero_le _⟩
    choose uFn huSpec huW0 using hUchoose
    let tab := packPadTable W0 N uFn
    have htabLen : tab.length ≤ uTabB.eval x.length := by
      rw [packPadTable_length, show W0 + 1 = uSlotB.eval x.length by omega]
      rw [← PolyBound.eval_mul_eq cntB uSlotB x.length]
      exact Nat.mul_le_mul_right _ hNle
    have htailLen : (pairWord ans tab).length ≤ pairTailB.eval x.length :=
      pairWord_length_le_poly (by rw [oracleHistory_length]; exact hNle) htabLen
    have huDecode : ∀ i < N, decodePad ((tab.drop (i * uSlotB.eval x.length)).take (uSlotB.eval x.length)) = uFn i :=
      fun i hi => by
        rw [show uSlotB.eval x.length = W0 + 1 by omega, packPadTable_slice W0 uFn hi, decodePad_encodePad (huW0 i)]
    refine ⟨pairWord y (pairWord ans tab), pairWord_length_le_poly hy htailLen, ?_⟩
    simp only [combLang, andLang, Bool.and_eq_true]
    refine ⟨?_, ?_, ?_⟩
    · simp only [simM, PolyTimeMachine.run, evalB, evalB_or, evalB_bitAt, evalW, evalW_pair, xW, wW, yW, tailW, ansW,
        tabW, xyW, qCntW, uSlotW, inAns, queryAtI, uAtI, bitI, uLenOkI, fstWord_pairWord, sndWord_pairWord,
        unpairWord_pairWord, Option.isSome_some, evalW_polyBoundUnaryProg_length, PolyNatExpr.eval,
        List.length_append, List.length_replicate, List.length_singleton, List.length_nil, List.drop_zero,
        Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
        List.getD_cons_zero]
      refine ⟨trivial, trivial, hy, ⟨by rw [oracleHistory_length], by rw [oracleHistory_length]⟩, fun i _ => ?_, hacc⟩
      by_cases hi : i < N ∧ ans.getD i false = true
      · right; rw [huDecode i hi.1]; exact (huSpec i hi.1 hi.2).1
      · left; rw [Bool.and_eq_false_iff]; simp only [Bool.eq_false_iff]
        by_cases h1 : i + 1 ≤ ans.length
        · right; intro h2; rw [oracleHistory_length] at h1; exact hi ⟨by omega, h2⟩
        · left; simp [h1]
    · simp only [posLang, decide_eq_true_eq]
      intro i _ hgrd
      simp only [posGuardM, posItemT, PolyTimeMachine.run, PolyTimeTransducer.run, evalB, evalB_bitAt, evalW,
        evalW_pair, zW, idxW, xZ, wZ, yZ, tailZ, ansZ, tabZ, xyZ, qAtIdx, uAtIdx, fstWord_pairWord,
        sndWord_pairWord, evalW_polyBoundUnaryProg_length, List.length_append, List.length_replicate,
        List.length_singleton, List.length_nil, List.drop_zero, Bool.and_eq_true, decide_eq_true_eq] at hgrd ⊢
      have hiN : i < N := by rw [oracleHistory_length] at hgrd; omega
      rw [huDecode i hiN]; exact (huSpec i hiN hgrd.2).2
    · simp only [negLang, decide_eq_true_eq]
      intro i _ hgrd
      simp only [negGuardM, negItemT, PolyTimeMachine.run, PolyTimeTransducer.run, evalB, evalB_bitAt, evalW,
        evalW_pair, zW, idxW, xZ, wZ, yZ, tailZ, ansZ, xyZ, qAtIdx, fstWord_pairWord, sndWord_pairWord,
        List.length_append, List.length_replicate, List.length_singleton, List.length_nil, List.drop_zero,
        Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hgrd ⊢
      have hiN : i < N := by rw [oracleHistory_length] at hgrd; omega
      have hqA : A (M.queryFn.run (pairWord (pairWord x y) (ans.take i))) = false := by
        rw [oracleHistory_take M A (pairWord x y) (i := i) (m := N) (by omega),
          ← oracleHistory_getD M A (pairWord x y) hiN]
        exact hgrd.2
      change complLang A (M.queryFn.run (pairWord (pairWord x y) (ans.take i))) = true
      simp [complLang, hqA]
  · rintro ⟨w, _, hcomb⟩
    simp only [combLang, andLang, Bool.and_eq_true] at hcomb
    rcases hcomb with ⟨hsim, hpos, hneg⟩
    simp only [simM, PolyTimeMachine.run, evalB, evalB_or, evalB_bitAt, evalW, evalW_pair, xW, wW, yW, tailW, ansW,
      tabW, xyW, qCntW, uSlotW, inAns, queryAtI, uAtI, bitI, uLenOkI, fstWord_pairWord, sndWord_pairWord,
      evalW_polyBoundUnaryProg_length, PolyNatExpr.eval, List.length_append, List.length_replicate,
      List.length_singleton, List.length_nil, List.drop_zero, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      List.getD_cons_zero, Option.isSome_iff_exists] at hsim
    rcases hsim with ⟨⟨⟨y, tail⟩, hu1⟩, ⟨⟨ans, tab⟩, hu2⟩, hy, ⟨hl1, hl2⟩, huLenAll, hacc⟩
    have hw1 : w = pairWord y tail := unpairWord_sound hu1
    subst hw1
    simp only [fstWord_pairWord, sndWord_pairWord] at hu2 hy hl1 hl2 huLenAll hacc
    have hw2 : tail = pairWord ans tab := unpairWord_sound hu2
    subst hw2
    simp only [fstWord_pairWord, sndWord_pairWord] at hy hl1 hl2 huLenAll hacc
    have hEqLen : ans.length = M.qCnt.eval (pairWord x y).length := Nat.le_antisymm hl1 hl2
    simp only [posLang, decide_eq_true_eq] at hpos
    simp only [negLang, decide_eq_true_eq] at hneg
    have hansEq : ans = oracleHistory M A (pairWord x y) (M.qCnt.eval (pairWord x y).length) :=
      oracleHistory_eq_of_ans M A (pairWord x y) (M.qCnt.eval (pairWord x y).length) ans hEqLen (fun i hi => by
        have hltZ : i < (pairWord x (pairWord y (pairWord ans tab))).length := by
          rw [pairWord_length, pairWord_length, pairWord_length]; omega
        have hltLin : i < PolyBound.linear.eval (pairWord x (pairWord y (pairWord ans tab))).length := by
          simp only [PolyBound.eval_linear]; omega
        cases hbit : ans.getD i false
        · have hng := hneg i hltLin (by
            simp only [negGuardM, PolyTimeMachine.run, evalB, evalB_bitAt, evalW, zW, idxW, wZ, tailZ, ansZ,
              fstWord_pairWord, sndWord_pairWord, List.length_append, List.length_replicate,
              List.length_singleton, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
            exact ⟨by omega, hbit⟩)
          simp only [negItemT, PolyTimeTransducer.run, evalW, evalW_pair, zW, idxW, xZ, wZ, yZ, tailZ, ansZ, xyZ,
            qAtIdx, fstWord_pairWord, sndWord_pairWord, List.length_nil, List.drop_zero,
            List.length_replicate, complLang, Bool.not_eq_true'] at hng
          exact hng.symm
        · have huL : (decodePad ((tab.drop (i * uSlotB.eval x.length)).take (uSlotB.eval x.length))).length ≤
              pA.eval (M.queryFn.run (pairWord (pairWord x y) (ans.take i))).length :=
            (huLenAll i hltZ).resolve_left (by
              intro hf; rw [Bool.and_eq_false_iff] at hf
              rcases hf with h1 | h2
              · simp only [decide_eq_false_iff_not] at h1; omega
              · rw [hbit] at h2; cases h2)
          have hpg := hpos i hltLin (by
            simp only [posGuardM, PolyTimeMachine.run, evalB, evalB_bitAt, evalW, zW, idxW, wZ, tailZ, ansZ,
              fstWord_pairWord, sndWord_pairWord, List.length_append, List.length_replicate,
              List.length_singleton, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨by omega, hbit⟩)
          simp only [posItemT, PolyTimeTransducer.run, evalW, evalW_pair, zW, idxW, xZ, wZ, yZ, tailZ, ansZ, tabZ,
            xyZ, qAtIdx, uAtIdx, fstWord_pairWord, sndWord_pairWord, evalW_polyBoundUnaryProg_length,
            List.length_nil, List.drop_zero, List.length_replicate] at hpg
          exact ((hAiff _).mpr ⟨_, huL, hpg⟩).symm)
    refine ⟨y, hy, ?_⟩
    rw [PolyTimeOracleMachine.run, ← hansEq]; exact hacc

/-- Direction `Oracle → Quant`: every language in `Σ_k^{orac}` belongs to `Σ_k^P`. -/
theorem inOracleSigma_imp_inQuantSigma : ∀ (k : ℕ) (L : Lang), InOracleSigma k L → InQuantSigma k L
  | 0, _, h => h
  | 1, _, ⟨_, hA, hL⟩ => inOracleNP_of_inP hA hL
  | k + 2, _, ⟨A, hA, hL⟩ =>
    inOracleNP_of_inQuantSigma_succ (inOracleSigma_imp_inQuantSigma (k + 1) A hA) hL

/-- **Flagship Theorem 2 (Wrathall 1976, Theorem 2.1 — Oracle vs. Quantifier Equivalence):**
For every level `k : ℕ` and every language `L : Lang`, the oracle polynomial hierarchy
`Σ_k^{orac}` / `Π_k^{orac}` coincides identically with the alternating bounded-quantifier
hierarchy `Σ_k^P` / `Π_k^P`. -/
theorem wrathall76_oracle_iff_quantifier (k : ℕ) (L : Lang) :
    (InOracleSigma k L ↔ InQuantSigma k L) ∧ (InOraclePi k L ↔ InQuantPi k L) := by
  have hSig : ∀ M : Lang, InOracleSigma k M ↔ InQuantSigma k M :=
    fun M => ⟨inOracleSigma_imp_inQuantSigma k M, inQuantSigma_imp_inOracleSigma k M⟩
  exact ⟨hSig L, by rw [InOraclePi, hSig (complLang L), ← inQuantPi_iff_compl_inQuantSigma]⟩

/-- Deterministic oracle levels sit inside the intersection of `Σ_{k+1}^P` and `Π_{k+1}^P`:
`Δ_{k+1}^{orac} ⊆ Σ_{k+1}^P ∩ Π_{k+1}^P`. -/
theorem inOracleDelta_subset_sigma_inter_pi (k : ℕ) (L : Lang) (hL : InOracleDelta (k + 1) L) :
    InQuantSigma (k + 1) L ∧ InQuantPi (k + 1) L := by
  rcases hL with ⟨A, hA, hPA⟩
  have hSig : InOracleSigma (k + 1) L := ⟨A, hA, inOracleP_subset_inOracleNP hPA⟩
  have hPi : InOraclePi (k + 1) L := ⟨A, hA, inOracleP_subset_inOracleNP (inOracleP_compl hPA)⟩
  exact ⟨(wrathall76_oracle_iff_quantifier (k + 1) L).1.mp hSig,
    (wrathall76_oracle_iff_quantifier (k + 1) L).2.mp hPi⟩

/-! ## Section 3: Flagship Theorem 3 — Upward Collapse, Complete-Set Collapse, Sharpness, & Witnesses -/

/-- **Upward Collapse Theorem (`ph_upward_collapse_sigma_eq_pi`):**
If `Σ_k^P = Π_k^P` for some `k ≥ 1`, then the entire polynomial hierarchy collapses to level `k`:
for every `j ≥ k`, `Σ_j^P = Σ_k^P` and `Π_j^P = Σ_k^P`. -/
theorem ph_upward_collapse_sigma_eq_pi {k : ℕ} (hk : 1 ≤ k)
    (hCol : ∀ L : Lang, InQuantSigma k L ↔ InQuantPi k L) :
    ∀ j : ℕ, k ≤ j →
      (∀ L : Lang, InQuantSigma j L ↔ InQuantSigma k L) ∧
      (∀ L : Lang, InQuantPi j L ↔ InQuantSigma k L) := by
  intro j hkj
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
  induction d with
  | zero => exact ⟨fun _ => Iff.rfl, fun L => (hCol L).symm⟩
  | succ d ih =>
    obtain ⟨ihS, ihP⟩ := ih (Nat.le_add_right k d)
    have hSigSucc : ∀ L : Lang, InQuantSigma (k + d + 1) L ↔ InQuantSigma k L := fun L => by
      constructor
      · rintro ⟨p, R, hR, hL⟩
        have hRSig : InQuantSigma k R := (ihP R).mp hR
        obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
        rw [hk'] at hRSig ⊢
        exact quant_contraction_exists hRSig hL
      · exact inQuantSigma_mono (by omega)
    refine ⟨hSigSucc, fun L => ?_⟩
    rw [show k + (d + 1) = k + d + 1 by omega, inQuantPi_iff_compl_inQuantSigma, hSigSucc (complLang L),
      ← inQuantPi_iff_compl_inQuantSigma, ← hCol L]

/-- **Complete-Set Collapse Theorem (`ph_collapse_from_qbfk_reduction`):**
If `QBF_{k+1} ≤_m^p QBF_k` for some `k ≥ 1`, then `Σ_k^P = Π_k^P` and the entire polynomial
hierarchy collapses to `Σ_k^P`. -/
theorem ph_collapse_from_qbfk_reduction {k : ℕ} (hk : 1 ≤ k)
    (hRed : PolyTimeReducible (QBFkLang (k + 1)) (QBFkLang k)) :
    ∀ j : ℕ, k ≤ j →
      (∀ L : Lang, InQuantSigma j L ↔ InQuantSigma k L) ∧
      (∀ L : Lang, InQuantPi j L ↔ InQuantSigma k L) := by
  have hQk1InSk : InQuantSigma k (QBFkLang (k + 1)) :=
    inQuantSigma_of_reducible hRed (qbfk_mem_sigma k hk)
  have hPiSubSig : ∀ L : Lang, InQuantPi k L → InQuantSigma k L := fun L hL => by
    have hInSk1 : InQuantSigma (k + 1) L := (inQuant_step_inclusion k L (Or.inr hL)).1
    exact inQuantSigma_of_reducible (sigma_reduces_to_qbfk (k + 1) (by omega) hInSk1) hQk1InSk
  have hCol : ∀ L : Lang, InQuantSigma k L ↔ InQuantPi k L := fun L =>
    ⟨fun hS => (inQuantPi_iff_compl_inQuantSigma k L).mpr
        (hPiSubSig (complLang L) ((inQuantSigma_iff_compl_inQuantPi k L).mp hS)),
      hPiSubSig L⟩
  exact ph_upward_collapse_sigma_eq_pi hk hCol

/-! ### Sharpness (a): Contraction Adds Zero Alternation While `∃∀` vs `∀∃` Strictly Separates -/

/-- Concrete 2-variable 3-DNF matrix for `x ↔ y`: `(x ∧ y) ∨ (¬x ∧ ¬y)`. -/
def matIff2DNF : List Clause3 :=
  [⟨⟨0, true⟩, ⟨1, true⟩, ⟨0, true⟩⟩, ⟨⟨0, false⟩, ⟨1, false⟩, ⟨0, false⟩⟩]

/-- Concrete 2-variable 3-CNF matrix for `x ↔ y`: `(¬x ∨ y) ∧ (x ∨ ¬y)`. -/
def matIff2CNF : List Clause3 :=
  [⟨⟨0, false⟩, ⟨1, true⟩, ⟨1, true⟩⟩, ⟨⟨0, true⟩, ⟨1, false⟩, ⟨1, false⟩⟩]

/-- `QBF_2` instance `∃ x ∈ {0,1}, ∀ y ∈ {0,1}, x ↔ y` (false). -/
def qbf2ExistsForallIff : QBFkInst 2 :=
  ⟨fun _ => 1, 1, matIff2DNF⟩

/-- `co-QBF_2` instance `∀ x ∈ {0,1}, ∃ y ∈ {0,1}, x ↔ y` (true). -/
def coQBF2ForallExistsIff : QBFkInst 2 :=
  ⟨fun _ => 1, 1, matIff2CNF⟩

/-- **Sharpness (a) (`quant_contraction_vs_alternation_sharpness`):**
While adjacent same-sign quantifiers collapse without increasing alternation depth
(`quant_contraction_exists` / `quant_contraction_forall`), swapping the two alternating blocks
on the concrete 2-variable equivalence `x ↔ y` flips the truth value (`∃ x ∀ y (x ↔ y) = false`
versus `∀ x ∃ y (x ↔ y) = true`), verified directly in the kernel. -/
theorem quant_contraction_vs_alternation_sharpness :
    (evalQBFk 2 qbf2ExistsForallIff = false ∧ evalCoQBFk 2 coQBF2ForallExistsIff = true) ∧
    (∀ (k : ℕ) (R L : Lang) (p : PolyBound), InQuantSigma (k + 1) R →
      (∀ x, L x = true ↔ ∃ y, y.length ≤ p.eval x.length ∧ R (pairWord x y) = true) →
      InQuantSigma (k + 1) L) :=
  ⟨⟨by decide, by decide⟩, fun _ _ _ _ hR h => quant_contraction_exists hR h⟩

/-! ### Sharpness (b): Why Even-`k` Compilation Must Use Universal Dualized Tseitin Wires -/

/-- **Sharpness (b) Core Lemma (`tseitinExistCNF3_forall_wires_false`):**
For EVERY nonempty well-formed circuit `g :: gs` and EVERY input assignment `y` of length `numY`,
the existential Tseitin 3-CNF encoding `tseitinExistCNF3 numY (g :: gs)` is NEVER satisfied by
all gate-wire assignments `z` (falsifying wire `0` breaks gate `0`'s Tseitin constraint). -/
theorem tseitinExistCNF3_forall_wires_false {y : Word} {numY : ℕ} {g : Gate} {gs : List Gate}
    (hy : y.length = numY) (hwf : GatesWf numY 0 (g :: gs)) :
    ¬ (∀ z : Word, z.length = (g :: gs).length →
        evalCNF3 (y ++ z) (tseitinExistCNF3 numY (g :: gs)) = true) := by
  intro hall
  let z0 : Word := (!(evalGate y [] g)) :: List.replicate gs.length false
  have hz0 : z0.length = (g :: gs).length := by simp [z0]
  have hsat := hall z0 hz0
  simp only [tseitinExistCNF3, evalCNF3, List.all_append, Bool.and_eq_true] at hsat
  have heq := (evalCNF3_tseitinValid_iff hy hz0 hwf).mp hsat.1
  have h0 : z0.getD 0 false = (evalGatesAux y [] (g :: gs)).getD 0 false :=
    congrArg (fun w => w.getD 0 false) heq
  simp only [z0, evalGatesAux, List.nil_append] at h0
  rw [evalGatesAux_getD_prefix y [evalGate y [] g] gs (by simp)] at h0
  simp only [List.getD_cons_zero] at h0
  cases h : evalGate y [] g <;> simp [h] at h0

/-- **Even-`k` Dual-Wire Sharpness (`even_k_dual_wire_sharpness`):**
On any nonempty well-formed circuit `g :: gs`, replacing `∃ z` by `∀ z` on existential Tseitin
3-CNF is universally unsatisfiable (so keeping existential wires after an innermost `∀ y_k` block
would force a spurious `(k + 1)`-st alternation), whereas the De Morgan dual `tseitinUnivDNF3`
preserves exact circuit semantics under `∀ z`, allowing wire absorption into the `k`-th block. -/
theorem even_k_dual_wire_sharpness {y : Word} {numY : ℕ} {g : Gate} {gs : List Gate}
    (hy : y.length = numY) (hwf : GatesWf numY 0 (g :: gs)) :
    (¬ ∀ z : Word, z.length = (g :: gs).length →
      evalCNF3 (y ++ z) (tseitinExistCNF3 numY (g :: gs)) = true) ∧
    (evalCircuit y (g :: gs) = true ↔
      ∀ z : Word, z.length = (g :: gs).length →
        evalDNF3 (y ++ z) (tseitinUnivDNF3 numY (g :: gs)) = true) :=
  ⟨tseitinExistCNF3_forall_wires_false hy hwf, evalCircuit_iff_forall_tseitinDNF3 hy hwf⟩

/-! ### Kernel-Checked `decide`/`rfl` Witnesses for `QBF_1`, `QBF_2`, `QBF_3` and `compileQBFkInst` -/

/-- Concrete satisfiable `QBF_1` (3-CNF) instance: `∃ x₀ x₁, (x₀ ∨ x₁) ∧ (¬x₀ ∨ x₁)`. -/
def qbf1TrueWitness : QBFkInst 1 :=
  ⟨fun _ => 2, 1, [⟨⟨0, true⟩, ⟨1, true⟩, ⟨1, true⟩⟩, ⟨⟨0, false⟩, ⟨1, true⟩, ⟨1, true⟩⟩]⟩

/-- Concrete unsatisfiable `QBF_1` (3-CNF) instance: `∃ x₀, x₀ ∧ ¬x₀`. -/
def qbf1FalseWitness : QBFkInst 1 :=
  ⟨fun _ => 1, 1, [mkUnit3 ⟨0, true⟩, mkUnit3 ⟨0, false⟩]⟩

/-- Concrete true `QBF_2` (3-DNF) instance: `∃ x₀, ∀ x₁, x₀ ∨ (x₁ ∧ ¬x₁)` (`x₀ = true` wins). -/
def qbf2TrueWitness : QBFkInst 2 :=
  ⟨fun _ => 1, 1, [mkUnit3 ⟨0, true⟩]⟩

/-- Concrete false `QBF_2` (3-DNF) instance: `∃ x₀, ∀ x₁, x₀ ↔ x₁`. -/
def qbf2FalseWitness : QBFkInst 2 := qbf2ExistsForallIff

/-- Concrete true `QBF_3` (3-CNF) instance: `∃ x₀, ∀ x₁, ∃ x₂, (x₀ ∨ x₁ ∨ x₂) ∧ (¬x₁ ∨ x₂)`
(pick `x₀ = true`, then `x₂ = true` satisfies both clauses for every `x₁`). -/
def qbf3TrueWitness : QBFkInst 3 :=
  ⟨fun _ => 1, 2, [⟨⟨0, true⟩, ⟨1, true⟩, ⟨2, true⟩⟩, ⟨⟨1, false⟩, ⟨2, true⟩, ⟨2, true⟩⟩]⟩

/-- Concrete false `QBF_3` (3-CNF) instance: `∃ x₀, ∀ x₁, ∃ x₂, x₁ ∧ x₂`
(when `x₁ = false` the first clause fails regardless of `x₀, x₂`). -/
def qbf3FalseWitness : QBFkInst 3 :=
  ⟨fun _ => 1, 2, [mkUnit3 ⟨1, true⟩, mkUnit3 ⟨2, true⟩]⟩

/-- Kernel-checked `decide` evaluation of concrete true and false `QBF_1`, `QBF_2`, `QBF_3`
instances plus exact codec round-trip verification via `QBFkLang`. -/
theorem qbf123_decide_witnesses :
    evalQBFk 1 qbf1TrueWitness = true ∧ evalQBFk 1 qbf1FalseWitness = false ∧
    evalQBFk 2 qbf2TrueWitness = true ∧ evalQBFk 2 qbf2FalseWitness = false ∧
    evalQBFk 3 qbf3TrueWitness = true ∧ evalQBFk 3 qbf3FalseWitness = false ∧
    QBFkLang 1 (encodeQBFk 1 qbf1TrueWitness) = true ∧
    QBFkLang 2 (encodeQBFk 2 qbf2TrueWitness) = true ∧
    QBFkLang 3 (encodeQBFk 3 qbf3TrueWitness) = true := by
  decide

/-- Concrete constant-true verifier `PolyTimeMachine`. -/
def constTrueMachine : PolyTimeMachine := ⟨.const true⟩

/-- Concrete constant-false verifier `PolyTimeMachine`. -/
def constFalseMachine : PolyTimeMachine := ⟨.const false⟩

/-- End-to-end execution of `compileQBFkInst` for `k = 1, 2, 3` on concrete small verifiers:
the compiled `QBFkInst` round-trips through `decodeQBFk (encodeQBFk ...)`, evaluates to `true`
(for `constTrueMachine`) and `false` (for `constFalseMachine`) under `evalQBFk`, and its compiled
bit-width is strictly positive (verified by `decide`). -/
theorem compileQBFkInst_end_to_end_witnesses :
    (decodeQBFk 1 (encodeQBFk 1 (compileQBFkInst 1 (fun _ => PolyBound.const 0) constTrueMachine false [])) =
      some (compileQBFkInst 1 (fun _ => PolyBound.const 0) constTrueMachine false [])) ∧
    (decodeQBFk 2 (encodeQBFk 2 (compileQBFkInst 2 (fun _ => PolyBound.const 0) constTrueMachine false [])) =
      some (compileQBFkInst 2 (fun _ => PolyBound.const 0) constTrueMachine false [])) ∧
    (decodeQBFk 3 (encodeQBFk 3 (compileQBFkInst 3 (fun _ => PolyBound.const 0) constFalseMachine false [])) =
      some (compileQBFkInst 3 (fun _ => PolyBound.const 0) constFalseMachine false [])) ∧
    (0 < (compileQBFkInst 1 (fun _ => PolyBound.const 0) constTrueMachine false []).litWidth) ∧
    (evalQBFk 1 (compileQBFkInst 1 (fun _ => PolyBound.const 0) constTrueMachine false []) = true) ∧
    (evalQBFk 2 (compileQBFkInst 2 (fun _ => PolyBound.const 0) constTrueMachine false []) = true) ∧
    (evalQBFk 3 (compileQBFkInst 3 (fun _ => PolyBound.const 0) constFalseMachine false []) = false) := by
  have h1 : evalQBFk 1 (compileQBFkInst 1 (fun _ => PolyBound.const 0) constTrueMachine false []) = true := by
    have hsp := compileQBFkCircuitTpl_spec 1 (fun _ => PolyBound.const 0) constTrueMachine [] [[true]] rfl (fun j => by
      have hj : j = 0 := Subsingleton.elim j 0; subst hj; rfl)
    have hcirc : evalCircuit [true]
        ((compileQBFkCircuitTpl 1 (fun _ => PolyBound.const 0) constTrueMachine).instantiate [] []) = true := by
      simpa [constTrueMachine, PolyTimeMachine.run, evalB] using hsp.2.2.2.2
    obtain ⟨z, hzLen, hcnf⟩ := (evalCircuit_iff_exists_tseitinCNF3 (numY := 1) rfl hsp.2.2.2.1).mp hcirc
    rw [evalQBFk, evalQBFBlocksBool_eq_true_iff]
    simp only [evalQBFBlocksProp, List.nil_append, compileQBFkInst, qbfkBlockLenExpr, padBlockLenExpr,
      PolyNatExpr.eval, eval_polyBoundToExpr, PolyBound.eval_const, Fin.isValue, Fin.val_zero,
      Nat.zero_add, ↓reduceIte, qbfkMatrixEval]
    refine ⟨[true] ++ z, ?_, ?_⟩
    · rw [List.length_append, hzLen, (compileQBFkCircuitTpl 1 (fun _ => PolyBound.const 0)
        constTrueMachine).instantiate_length hsp.1 [] []]; simp
    · simpa [rawBlockOffsetExpr, padBlockLenExpr, PolyNatExpr.eval, eval_polyBoundToExpr] using hcnf
  have h2 : evalQBFk 2 (compileQBFkInst 2 (fun _ => PolyBound.const 0) constTrueMachine false []) = true := by
    let φ2 := compileQBFkInst 2 (fun _ => PolyBound.const 0) constTrueMachine false []
    change evalQBFk 2 φ2 = true
    have hnum2 : (rawBlockOffsetExpr 2 (fun _ => PolyBound.const 0)).eval 0 [] = 2 := by
      simp [rawBlockOffsetExpr, padBlockLenExpr, PolyNatExpr.eval, eval_polyBoundToExpr]
    have hbl0 : φ2.blockLens 0 = 1 := by
      simp [φ2, compileQBFkInst, qbfkBlockLenExpr, padBlockLenExpr, PolyNatExpr.eval, eval_polyBoundToExpr]
    have hbl1 : φ2.blockLens 1 = 1 + (compileQBFkCircuitTpl 2 (fun _ => PolyBound.const 0)
        constTrueMachine).size.eval 0 [] := by
      simp [φ2, compileQBFkInst, qbfkBlockLenExpr, padBlockLenExpr, PolyNatExpr.eval, eval_polyBoundToExpr]
    have hmat2 : ∀ a, qbfkMatrixEval 2 φ2.matrix a =
        evalDNF3 a (tseitinUnivDNF3 2 ((compileQBFkCircuitTpl 2 (fun _ => PolyBound.const 0)
          constTrueMachine).instantiate [] [])) := fun a => by
      simp only [φ2, compileQBFkInst, qbfkMatrixEval, List.length_nil, hnum2]; rfl
    rw [evalQBFk, evalQBFBlocksBool_eq_true_iff]
    refine ⟨[true], by simp [hbl0], fun yz hyz => ?_⟩
    dsimp only at hyz; rw [show (0 : Fin 1).succ = 1 from rfl, hbl1] at hyz
    have hy1 : (yz.take 1).length = 1 := by rw [List.length_take]; omega
    have hsp := compileQBFkCircuitTpl_spec 2 (fun _ => PolyBound.const 0) constTrueMachine [] [[true], yz.take 1] rfl
      (fun j => by
        rcases j with ⟨_ | _ | j, hj⟩
        · rfl
        · simpa using hy1
        · omega)
    have hwf2 : GatesWf 2 0 ((compileQBFkCircuitTpl 2 (fun _ => PolyBound.const 0)
        constTrueMachine).instantiate [] []) := by
      have h := hsp.2.2.2.1; rw [List.length_nil, hnum2] at h; exact h
    have hcirc : evalCircuit ([true] ++ yz.take 1)
        ((compileQBFkCircuitTpl 2 (fun _ => PolyBound.const 0) constTrueMachine).instantiate [] []) = true := by
      simpa [constTrueMachine, PolyTimeMachine.run, evalB] using hsp.2.2.2.2
    have hgsLen : ((compileQBFkCircuitTpl 2 (fun _ => PolyBound.const 0) constTrueMachine).instantiate [] []).length =
        (compileQBFkCircuitTpl 2 (fun _ => PolyBound.const 0) constTrueMachine).size.eval 0 [] := by
      simpa using (compileQBFkCircuitTpl 2 (fun _ => PolyBound.const 0) constTrueMachine).instantiate_length hsp.1 [] []
    have hdnf := (evalCircuit_iff_forall_tseitinDNF3 (numY := 2) (by simp [hy1]) hwf2).mp hcirc (yz.drop 1)
      (by rw [List.length_drop, hgsLen]; omega)
    dsimp only [evalQBFBlocksProp]; rw [hmat2, List.nil_append, ← List.take_append_drop 1 yz, ← List.append_assoc]
    exact hdnf
  have h3 : evalQBFk 3 (compileQBFkInst 3 (fun _ => PolyBound.const 0) constFalseMachine false []) = false := by
    let φ3 := compileQBFkInst 3 (fun _ => PolyBound.const 0) constFalseMachine false []
    change evalQBFk 3 φ3 = false
    have hnum3 : (rawBlockOffsetExpr 3 (fun _ => PolyBound.const 0)).eval 0 [] = 3 := by
      simp [rawBlockOffsetExpr, padBlockLenExpr, PolyNatExpr.eval, eval_polyBoundToExpr]
    have hmat3 : ∀ a, qbfkMatrixEval 3 φ3.matrix a =
        evalCNF3 a (tseitinExistCNF3 3 ((compileQBFkCircuitTpl 3 (fun _ => PolyBound.const 0)
          constFalseMachine).instantiate [] [])) := fun a => by
      simp only [φ3, compileQBFkInst, qbfkMatrixEval, List.length_nil, hnum3]; rfl
    rw [Bool.eq_false_iff]; intro ht
    rw [evalQBFk, evalQBFBlocksBool_eq_true_iff] at ht
    rcases ht with ⟨y0, hy0, hall⟩
    have hbl0 : φ3.blockLens 0 = 1 := by
      simp [φ3, compileQBFkInst, qbfkBlockLenExpr, padBlockLenExpr, PolyNatExpr.eval, eval_polyBoundToExpr]
    have hbl1 : φ3.blockLens 1 = 1 := by
      simp [φ3, compileQBFkInst, qbfkBlockLenExpr, padBlockLenExpr, PolyNatExpr.eval, eval_polyBoundToExpr]
    have hbl2 : φ3.blockLens 2 = 1 + (compileQBFkCircuitTpl 3 (fun _ => PolyBound.const 0)
        constFalseMachine).size.eval 0 [] := by
      simp [φ3, compileQBFkInst, qbfkBlockLenExpr, padBlockLenExpr, PolyNatExpr.eval, eval_polyBoundToExpr]
    rw [hbl0] at hy0
    obtain ⟨yz, hyz, hcnf⟩ := hall [true] (by simp [hbl1])
    dsimp only at hyz; rw [show (0 : Fin 1).succ.succ = 2 from rfl, hbl2] at hyz
    have hy2 : (yz.take 1).length = 1 := by rw [List.length_take]; omega
    have hsp := compileQBFkCircuitTpl_spec 3 (fun _ => PolyBound.const 0) constFalseMachine []
      [y0, [true], yz.take 1] rfl (fun j => by
        rcases j with ⟨_ | _ | _ | j, hj⟩
        · simpa using hy0
        · rfl
        · simpa using hy2
        · omega)
    have hwf3 : GatesWf 3 0 ((compileQBFkCircuitTpl 3 (fun _ => PolyBound.const 0)
        constFalseMachine).instantiate [] []) := by
      have h := hsp.2.2.2.1; rw [List.length_nil, hnum3] at h; exact h
    have hgsLen : ((compileQBFkCircuitTpl 3 (fun _ => PolyBound.const 0) constFalseMachine).instantiate [] []).length =
        (compileQBFkCircuitTpl 3 (fun _ => PolyBound.const 0) constFalseMachine).size.eval 0 [] := by
      simpa using (compileQBFkCircuitTpl 3 (fun _ => PolyBound.const 0) constFalseMachine).instantiate_length
        hsp.1 [] []
    dsimp only [evalQBFBlocksProp] at hcnf
    rw [hmat3, List.nil_append, ← List.take_append_drop 1 yz, ← List.append_assoc] at hcnf
    have hsat : evalCircuit (y0 ++ [true] ++ yz.take 1)
        ((compileQBFkCircuitTpl 3 (fun _ => PolyBound.const 0) constFalseMachine).instantiate [] []) = true :=
      (evalCircuit_iff_exists_tseitinCNF3 (numY := 3) (by simp [hy0, hy2]) hwf3).mpr
        ⟨yz.drop 1, by rw [List.length_drop, hgsLen]; omega, hcnf⟩
    have hfalse : evalCircuit (y0 ++ [true] ++ yz.take 1)
        ((compileQBFkCircuitTpl 3 (fun _ => PolyBound.const 0) constFalseMachine).instantiate [] []) = false := by
      simpa [constFalseMachine, PolyTimeMachine.run, evalB] using hsp.2.2.2.2
    rw [hfalse] at hsat; cases hsat
  exact ⟨decodeQBFk_encodeQBFk (compileQBFkInst_bounded 1 _ _ _ _),
    decodeQBFk_encodeQBFk (compileQBFkInst_bounded 2 _ _ _ _),
    decodeQBFk_encodeQBFk (compileQBFkInst_bounded 3 _ _ _ _),
    by simp [compileQBFkInst], h1, h2, h3⟩

end PNP.Wrathall76OracleVsQuantifierTheorem
