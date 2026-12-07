/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FL05SGaleAndLogLossPredictorCore
import PNP.SATCertificate

/-!
# Fortnow–Lutz (2005) Resource-Bounded Dimension, Prediction Equivalence, and Class Dimensions

This module develops the concrete clocked resource-bounded computation model and proves the
main structural theorems of Lance Fortnow and Jack H. Lutz (2005), *"Prediction and
Dimension"*, *Journal of Computer and System Sciences* **70**(4):570–589
(`doi:10.1016/j.jcss.2004.10.007`; STACS '02, `doi:10.1007/3-540-45435-7_26`).

## Main Components

1. **Concrete Clocked Program Model (`WordProg`, `runWordProg`, `stepCost`, `evalWordProg`):**
   A countable, executable syntax tree operating over binary histories `BinStr` and exact
   rationals `ℚ` with explicit step accounting, including universal bounded simulation of
   `BinaryMachine.Program` (`simBMOnLexLen`), prefix-likelihood loops (`prefixProd`),
   bounded index summation (`sumIdxUpToLen`), and greedy adversary diagonalization
   (`advDiag`, `halfAdvDiag`). Defines the three resource classes `ResourceClass.p`
   (`poly(n)`), `ResourceClass.p2` (`2 ^ (poly(log n))`), and `ResourceClass.pspace`
   (the `2 ^ (poly(n))` time envelope of polynomial space), together with concrete clocked
   language classes `InE` and `InEXP` alongside `SATCertificate.InP`.
2. **Main Fortnow–Lutz Equivalence Theorem (`fl05_resource_dimension_eq_prediction`):**
   Proves for every resource class `Δ ∈ {p, p2, pspace}` and every set `X : Set BitSeq` that
   the `Δ`-computable `s`-gale dimension `dim Δ X` equals **exactly** the infimum achievable
   log-loss prediction rate `predRate Δ X` of `Δ`-computable predictors on `X`.
3. **Stability, Monotonicity, and Measure Bridge:**
   Proves monotonicity (`dim_mono`), universal upper bound `dim Δ X ≤ 1`, exact finite
   stability `dim Δ (X ∪ Y) = max (dim Δ X) (dim Δ Y)` (`fl05_dim_union_max`), and the
   unconditional measure-zero implication `dim Δ X < 1 → HasMeasureZero Δ X`
   (`fl05_dim_lt_one_implies_measure_zero`).
4. **Exact Dimensions of `P`, `SPARSE`, `E`, and `EXP`:**
   - `fl05_p_and_sparse_dim_zero`: `dim .p ClassP = 0` (via an exact finite-tail collapsed
     `p`-computable universal `r`-gale over `BinaryMachine.evalCode`) and
     `dim .p ClassSPARSE = 0` (via a single constant-bias `O(|w|)` `r`-gale).
   - `fl05_exp_dim_one`: `dim .p ClassE = 1`, `dim .p2 ClassEXP = 1`,
     `¬ HasMeasureZero .p ClassE`, and `¬ HasMeasureZero .p2 ClassEXP` via constructive
     adversary diagonalization (`advDiag`).
-/

namespace PNP.FL05ResourceDimensionAndCompEquivCore

open PNP.FL05SGaleAndLogLossPredictorCore
open PNP.BinaryMachine
open PNP.SATCertificate

/-! ## Section 1: Elementary `Nat` Growth & `BinaryMachine` Monotonicity Helpers -/

/-- `BinaryMachine.tick` is absorbing once `haltOutput p c = some b`. -/
theorem bm_boundedRun_add_of_halt (p : BinaryMachine.Program) (c : BinaryMachine.Config)
    {b : Bool} (hh : BinaryMachine.haltOutput p c = some b) (extra : Nat) :
    (BinaryMachine.boundedRun p extra c).1 = c := by
  have hs : BinaryMachine.step p c = none := BinaryMachine.haltOutput_halts p c hh
  induction extra with
  | zero => rfl
  | succ k ih =>
      rw [BinaryMachine.boundedRun_succ]
      unfold BinaryMachine.tick
      rw [ih, hs]
      exact ih

/-- `BinaryMachine.boundedRun` composes additively in fuel. -/
theorem bm_boundedRun_add (p : BinaryMachine.Program) (c : BinaryMachine.Config)
    (t₁ t₂ : Nat) :
    (BinaryMachine.boundedRun p (t₁ + t₂) c).1 =
      (BinaryMachine.boundedRun p t₂ (BinaryMachine.boundedRun p t₁ c).1).1 := by
  induction t₂ with
  | zero => rfl
  | succ k ih =>
      rw [← Nat.add_assoc, BinaryMachine.boundedRun_succ, BinaryMachine.boundedRun_succ]
      unfold BinaryMachine.tick
      rw [ih]
      cases BinaryMachine.step p (BinaryMachine.boundedRun p k (BinaryMachine.boundedRun p t₁ c).1).1
      · exact ih
      · rfl

/-- Monotonicity of `BinaryMachine.evaluate` in the step budget. -/
theorem bm_evaluate_mono (p : BinaryMachine.Program) (input : BinStr) {t₁ t₂ : Nat} {b : Bool}
    (hle : t₁ ≤ t₂) (he : BinaryMachine.evaluate p input t₁ = some b) :
    BinaryMachine.evaluate p input t₂ = some b := by
  unfold BinaryMachine.evaluate at he ⊢
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [bm_boundedRun_add, bm_boundedRun_add_of_halt p _ he extra]
  exact he

/-- Elementary exponential-beats-polynomial bound in `Nat`: for all `c, k : Nat`,
`c * (m + 1) ^ k < 2 ^ m` holds for all sufficiently large `m`. -/
theorem exists_poly_lt_two_pow (c k : Nat) :
    ∃ M : Nat, ∀ m ≥ M, c * (m + 1) ^ k < 2 ^ m := by
  refine ⟨(k + 1) * (c * (k + 1) ^ k + 1), fun m hm => ?_⟩
  set q : Nat := m / (k + 1)
  have hpos : 0 < k + 1 := Nat.succ_pos k
  have hq_ge : c * (k + 1) ^ k + 1 ≤ q := by
    have h1 : (k + 1) * (c * (k + 1) ^ k + 1) ≤ m := hm
    exact (Nat.le_div_iff_mul_le hpos).mpr (by rw [Nat.mul_comm]; exact h1)
  have hm_lt : m < (k + 1) * (q + 1) := by
    have h := Nat.lt_mul_div_succ m hpos
    simpa [q, Nat.mul_comm] using h
  have hq_pow : q + 1 ≤ 2 ^ q := Nat.succ_le_of_lt (Nat.lt_two_pow_self)
  have hm1_le : m + 1 ≤ (k + 1) * 2 ^ q :=
    le_trans (Nat.succ_le_of_lt hm_lt) (Nat.mul_le_mul_left (k + 1) hq_pow)
  have hpow_le : (m + 1) ^ k ≤ (k + 1) ^ k * 2 ^ (q * k) := by
    calc
      (m + 1) ^ k ≤ ((k + 1) * 2 ^ q) ^ k := Nat.pow_le_pow_left hm1_le k
      _ = (k + 1) ^ k * (2 ^ q) ^ k := Nat.mul_pow _ _ _
      _ = (k + 1) ^ k * 2 ^ (q * k) := by rw [← Nat.pow_mul]
  have hc_lt : c * (k + 1) ^ k < 2 ^ q :=
    lt_of_lt_of_le (by omega) (Nat.lt_two_pow_self)
  have hmul_lt : c * (m + 1) ^ k < 2 ^ q * 2 ^ (q * k) := by
    calc
      c * (m + 1) ^ k ≤ c * ((k + 1) ^ k * 2 ^ (q * k)) := Nat.mul_le_mul_left c hpow_le
      _ = (c * (k + 1) ^ k) * 2 ^ (q * k) := by ring
      _ < 2 ^ q * 2 ^ (q * k) :=
          Nat.mul_lt_mul_of_pos_right hc_lt (Nat.pow_pos (by omega))
  have hqm : q + q * k ≤ m := by
    have hdiv : (k + 1) * q ≤ m := Nat.mul_div_le m (k + 1)
    have hlin : q + q * k = (k + 1) * q := by ring
    omega
  calc
    c * (m + 1) ^ k < 2 ^ q * 2 ^ (q * k) := hmul_lt
    _ = 2 ^ (q + q * k) := (Nat.pow_add 2 q (q * k)).symm
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hqm

/-- Polylog-vs-linear dominance: for all `c, k : Nat`, `c * (Nat.log 2 (n + 1) + 1) ^ k ≤ n`
for all sufficiently large `n`. -/
theorem exists_poly_log_le_nat (c k : Nat) :
    ∃ N : Nat, ∀ n ≥ N, c * (Nat.log 2 (n + 1) + 1) ^ k ≤ n := by
  obtain ⟨M, hM⟩ := exists_poly_lt_two_pow c k
  refine ⟨2 ^ M, fun n hn => ?_⟩
  have hlog_ge : M ≤ Nat.log 2 (n + 1) :=
    Nat.le_log_of_pow_le (by omega) (le_trans hn (Nat.le_succ n))
  have hlt := hM (Nat.log 2 (n + 1)) hlog_ge
  have hpow_le : 2 ^ Nat.log 2 (n + 1) ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
  omega

/-- Elementary bound `n + 1 ≤ 2 ^ (Nat.log 2 (n + 2) + 1)` for all `n : Nat`. -/
theorem succ_le_two_pow_log_succ (n : Nat) : n + 1 ≤ 2 ^ (Nat.log 2 (n + 2) + 1) := by
  have h : n + 2 < 2 ^ (Nat.log 2 (n + 2) + 1) := Nat.lt_pow_succ_log_self (by omega) (n + 2)
  omega

/-- Monotonicity bound for shifted log: `Nat.log 2 (n + 3) + 1 ≤ 2 * (Nat.log 2 (n + 2) + 1)`. -/
theorem log_shift_le_two_mul (n : Nat) :
    Nat.log 2 (n + 3) + 1 ≤ 2 * (Nat.log 2 (n + 2) + 1) := by
  have h1 : n + 3 ≤ 2 * (n + 2) := by omega
  have h2 : Nat.log 2 (n + 3) ≤ Nat.log 2 (2 * (n + 2)) := Nat.log_mono_right h1
  have h3 : Nat.log 2 (2 * (n + 2)) = Nat.log 2 (n + 2) + 1 := by
    rw [Nat.mul_comm, Nat.log_mul_base (by omega) (by omega)]
  have h4 : Nat.log 2 (n + 3) ≤ Nat.log 2 (n + 2) + 1 := by omega
  omega

/-! ## Section 2: Greedy Adversary Diagonalization Sequences -/

/-- Greedy adversary bit choice minimizing `d (w ++ [b])`. -/
def advBit (d : RGale) (w : BinStr) : Bool :=
  if d (w ++ [false]) ≤ d (w ++ [true]) then false else true

/-- Finite prefix of length `n` produced by greedy adversary diagonalization against `d`. -/
def advPrefix (d : RGale) : Nat → BinStr
  | 0 => []
  | n + 1 => advPrefix d n ++ [advBit d (advPrefix d n)]

/-- Length of `advPrefix d n` is `n`. -/
@[simp] theorem advPrefix_length (d : RGale) (n : Nat) : (advPrefix d n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [advPrefix, ih]

/-- Infinite binary sequence produced by greedy adversary diagonalization against `d`. -/
def advSeq (d : RGale) (n : Nat) : Bool :=
  advBit d (advPrefix d n)

/-- `prefixOf (advSeq d) n` coincides identically with `advPrefix d n`. -/
@[simp] theorem prefixOf_advSeq (d : RGale) (n : Nat) : prefixOf (advSeq d) n = advPrefix d n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [prefixOf_succ, advPrefix, advSeq, ih]

/-- Single-step contraction of `advBit`: `d (w ++ [advBit d w]) ≤ (r / 2) * d w`. -/
theorem advBit_step_le {r : ℚ} {d : RGale} (hd : IsRGale r d) (w : BinStr) :
    d (w ++ [advBit d w]) ≤ (r / 2) * d w := by
  unfold advBit
  have hsum := hd.2 w
  split_ifs with h
  · linarith
  · linarith

/-- **Exact Adversary Contraction Bound (`advSeq_capital_le`):**
For every `r`-gale `d` with `0 ≤ r`, `d (prefixOf (advSeq d) n) ≤ (r / 2) ^ n * d []`. -/
theorem advSeq_capital_le {r : ℚ} {d : RGale} (hr : 0 ≤ r) (hd : IsRGale r d) (n : Nat) :
    d (prefixOf (advSeq d) n) ≤ (r / 2) ^ n * d [] := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [prefixOf_succ]
      have hstep : d (prefixOf (advSeq d) n ++ [advSeq d n]) ≤ (r / 2) * d (prefixOf (advSeq d) n) := by
        rw [prefixOf_advSeq]
        exact advBit_step_le hd (advPrefix d n)
      have hmul : (r / 2) * d (prefixOf (advSeq d) n) ≤ (r / 2) * ((r / 2) ^ n * d []) :=
        mul_le_mul_of_nonneg_left ih (by linarith)
      rw [pow_succ]
      linarith

/-- Whenever `0 ≤ r ≤ 2`, no `r`-gale can succeed on its greedy adversary sequence `advSeq d`. -/
theorem advSeq_not_succeeds {r : ℚ} {d : RGale} (hr0 : 0 ≤ r) (hr2 : r ≤ 2) (hd : IsRGale r d) :
    ¬ RGaleSucceeds d (advSeq d) := by
  intro hsuc
  obtain ⟨n, hn⟩ := hsuc (d [])
  have hcap := advSeq_capital_le hr0 hd n
  have hpow : (r / 2) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hle : (r / 2) ^ n * d [] ≤ d [] := by nlinarith [hd.1 []]
  linarith

/-- Half-density adversary bit choice: fixes `false` on even positions and minimizes `d` on odd
positions (used for the `μ = 0 ∧ dim = 1/2` sharpness contrast). -/
def halfAdvBit (d : RGale) (w : BinStr) : Bool :=
  if w.length % 2 = 0 then false else advBit d w

/-- Finite prefix of length `n` produced by the half-density adversary against `d`. -/
def halfAdvPrefix (d : RGale) : Nat → BinStr
  | 0 => []
  | n + 1 => halfAdvPrefix d n ++ [halfAdvBit d (halfAdvPrefix d n)]

/-- Length of `halfAdvPrefix d n` is `n`. -/
@[simp] theorem halfAdvPrefix_length (d : RGale) (n : Nat) : (halfAdvPrefix d n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [halfAdvPrefix, ih]

/-- Infinite sequence produced by the half-density adversary against `d`. -/
def halfAdvSeq (d : RGale) (n : Nat) : Bool :=
  halfAdvBit d (halfAdvPrefix d n)

/-- `prefixOf (halfAdvSeq d) n = halfAdvPrefix d n`. -/
@[simp] theorem prefixOf_halfAdvSeq (d : RGale) (n : Nat) :
    prefixOf (halfAdvSeq d) n = halfAdvPrefix d n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [prefixOf_succ, halfAdvPrefix, halfAdvSeq, ih]

/-- Every even index of `halfAdvSeq d` is `false`. -/
theorem halfAdvSeq_even (d : RGale) (k : Nat) : halfAdvSeq d (2 * k) = false := by
  simp [halfAdvSeq, halfAdvBit]

/-- Every odd index of `halfAdvSeq d` equals `advBit d (halfAdvPrefix d (2 * k + 1))`. -/
theorem halfAdvSeq_odd (d : RGale) (k : Nat) :
    halfAdvSeq d (2 * k + 1) = advBit d (halfAdvPrefix d (2 * k + 1)) := by
  simp [halfAdvSeq, halfAdvBit]

/-- Two-step contraction bound for `halfAdvSeq d`:
`d (prefixOf (halfAdvSeq d) (2 * k)) ≤ (r ^ 2 / 2) ^ k * d []`. -/
theorem halfAdvSeq_even_capital_le {r : ℚ} {d : RGale} (hr : 0 ≤ r) (hd : IsRGale r d) (k : Nat) :
    d (prefixOf (halfAdvSeq d) (2 * k)) ≤ (r ^ 2 / 2) ^ k * d [] := by
  induction k with
  | zero => simp
  | succ k ih =>
      have heq : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
      rw [heq, prefixOf_succ, halfAdvSeq_odd]
      have hodd : d (prefixOf (halfAdvSeq d) (2 * k + 1) ++
          [advBit d (halfAdvPrefix d (2 * k + 1))]) ≤
          (r / 2) * d (prefixOf (halfAdvSeq d) (2 * k + 1)) := by
        rw [prefixOf_halfAdvSeq]
        exact advBit_step_le hd _
      rw [prefixOf_succ, halfAdvSeq_even] at hodd
      have heven : d (prefixOf (halfAdvSeq d) (2 * k) ++ [false]) ≤
          r * d (prefixOf (halfAdvSeq d) (2 * k)) := by
        have hsum := hd.2 (prefixOf (halfAdvSeq d) (2 * k))
        have h1 := hd.1 (prefixOf (halfAdvSeq d) (2 * k) ++ [true])
        linarith
      have hcomb : d (prefixOf (halfAdvSeq d) (2 * k + 1) ++
          [advBit d (halfAdvPrefix d (2 * k + 1))]) ≤
          (r ^ 2 / 2) * d (prefixOf (halfAdvSeq d) (2 * k)) := by
        have hmul := mul_le_mul_of_nonneg_left heven (show (0 : ℚ) ≤ r / 2 by linarith)
        have hring : (r / 2) * (r * d (prefixOf (halfAdvSeq d) (2 * k))) =
            (r ^ 2 / 2) * d (prefixOf (halfAdvSeq d) (2 * k)) := by ring
        rw [prefixOf_succ, halfAdvSeq_even]
        linarith
      have hnonneg : (0 : ℚ) ≤ r ^ 2 / 2 := by positivity
      have hmul2 := mul_le_mul_of_nonneg_left ih hnonneg
      rw [pow_succ]
      linarith

/-- Whenever `0 ≤ r` and `r ^ 2 ≤ 2`, no `r`-gale succeeds on `halfAdvSeq d`. -/
theorem halfAdvSeq_not_succeeds {r : ℚ} {d : RGale} (hr0 : 0 ≤ r) (hr2 : r ^ 2 ≤ 2)
    (hd : IsRGale r d) : ¬ RGaleSucceeds d (halfAdvSeq d) := by
  have hbound : ∀ n : Nat, d (prefixOf (halfAdvSeq d) n) ≤ max 1 r * d [] := by
    intro n
    have hpow_le : ∀ k : Nat, (r ^ 2 / 2) ^ k ≤ 1 :=
      fun k => pow_le_one₀ (by positivity) (by linarith)
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have h1 := halfAdvSeq_even_capital_le hr0 hd k
      have h2 : (r ^ 2 / 2) ^ k * d [] ≤ 1 * d [] :=
        mul_le_mul_of_nonneg_right (hpow_le k) (hd.1 [])
      have h3 : 1 * d [] ≤ max 1 r * d [] :=
        mul_le_mul_of_nonneg_right (le_max_left 1 r) (hd.1 [])
      linarith
    · rw [prefixOf_succ, halfAdvSeq_even]
      have hstep : d (prefixOf (halfAdvSeq d) (2 * k) ++ [false]) ≤
          r * d (prefixOf (halfAdvSeq d) (2 * k)) := by
        have hsum := hd.2 (prefixOf (halfAdvSeq d) (2 * k))
        have h1 := hd.1 (prefixOf (halfAdvSeq d) (2 * k) ++ [true])
        linarith
      have h1 := halfAdvSeq_even_capital_le hr0 hd k
      have h2 : d (prefixOf (halfAdvSeq d) (2 * k)) ≤ d [] := by
        have hle := mul_le_mul_of_nonneg_right (hpow_le k) (hd.1 [])
        linarith
      have h3 : r * d (prefixOf (halfAdvSeq d) (2 * k)) ≤ r * d [] :=
        mul_le_mul_of_nonneg_left h2 hr0
      have h4 : r * d [] ≤ max 1 r * d [] :=
        mul_le_mul_of_nonneg_right (le_max_right 1 r) (hd.1 [])
      linarith
  intro hsuc
  obtain ⟨n, hn⟩ := hsuc (max 1 r * d [])
  exact absurd hn (not_lt.mpr (hbound n))

/-! ## Section 3: Concrete Clocked `WordProg` Machine and Resource Classes -/

/-- Concrete countable clocked program syntax operating over binary strings `BinStr` and
exact rationals `ℚ` with an auxiliary loop index `idx : Nat`. -/
inductive WordProg where
  | const (q : ℚ) : WordProg
  | len : WordProg
  | idxVal : WordProg
  | isEvenLen : WordProg
  | popcount : WordProg
  | powLen (q : ℚ) : WordProg
  | powIdx (q : ℚ) : WordProg
  | add (a b : WordProg) : WordProg
  | sub (a b : WordProg) : WordProg
  | mul (a b : WordProg) : WordProg
  | div (a b : WordProg) : WordProg
  | ifLe (a b t f : WordProg) : WordProg
  | appendBit (b : Bool) (body : WordProg) : WordProg
  | prefixProd (body : WordProg) : WordProg
  | simBMOnLexLen : WordProg
  | simFixedBM (p : BinaryMachine.Program) (c k : Nat) : WordProg
  | sumIdxUpToLen (body : WordProg) : WordProg
  | advDiag (gale : WordProg) : WordProg
  | halfAdvDiag (gale : WordProg) : WordProg

/-- Deterministic exact rational semantics of `WordProg` on input string `w` and index `idx`. -/
def runWordProg : WordProg → BinStr → Nat → ℚ
  | .const q, _, _ => q
  | .len, w, _ => (w.length : ℚ)
  | .idxVal, _, idx => (idx : ℚ)
  | .isEvenLen, w, _ => if w.length % 2 = 0 then 1 else 0
  | .popcount, w, _ => (w.count true : ℚ)
  | .powLen q, w, _ => q ^ w.length
  | .powIdx q, _, idx => q ^ (idx + 1)
  | .add a b, w, idx => runWordProg a w idx + runWordProg b w idx
  | .sub a b, w, idx => runWordProg a w idx - runWordProg b w idx
  | .mul a b, w, idx => runWordProg a w idx * runWordProg b w idx
  | .div a b, w, idx => runWordProg a w idx / runWordProg b w idx
  | .ifLe a b t f, w, idx =>
      if runWordProg a w idx ≤ runWordProg b w idx then
        runWordProg t w idx
      else
        runWordProg f w idx
  | .appendBit b body, w, idx => runWordProg body (w ++ [b]) idx
  | .prefixProd body, w, idx => likelihood (fun u => runWordProg body u idx) w
  | .simBMOnLexLen, w, idx =>
      match BinaryMachine.evalCode idx (lexWord w.length) w.length with
      | some true => 1
      | some false => 0
      | none => -1
  | .simFixedBM p c k, w, _ =>
      match BinaryMachine.evaluate p w (c * (w.length + 1) ^ k) with
      | some true => 1
      | _ => 0
  | .sumIdxUpToLen body, w, _ =>
      ((List.range (w.length + 1)).map (fun j => runWordProg body w j)).sum
  | .advDiag gale, x, _ =>
      if advSeq (fun u => runWordProg gale u 0) (lexIndex x) then 1 else 0
  | .halfAdvDiag gale, x, _ =>
      if halfAdvSeq (fun u => runWordProg gale u 0) (lexIndex x) then 1 else 0

/-- Exact deterministic step-cost accounting of `WordProg` on input `w` and index `idx`.
Every loop sums the actual step cost of every sub-evaluation it performs. -/
def stepCost : WordProg → BinStr → Nat → Nat
  | .const _, _, _ => 1
  | .len, _, _ => 1
  | .idxVal, _, _ => 1
  | .isEvenLen, _, _ => 1
  | .popcount, w, _ => w.length + 1
  | .powLen _, w, _ => w.length + 1
  | .powIdx _, _, idx => idx + 2
  | .add a b, w, idx => 1 + stepCost a w idx + stepCost b w idx
  | .sub a b, w, idx => 1 + stepCost a w idx + stepCost b w idx
  | .mul a b, w, idx => 1 + stepCost a w idx + stepCost b w idx
  | .div a b, w, idx => 1 + stepCost a w idx + stepCost b w idx
  | .ifLe a b t f, w, idx =>
      1 + stepCost a w idx + stepCost b w idx +
        if runWordProg a w idx ≤ runWordProg b w idx then stepCost t w idx else stepCost f w idx
  | .appendBit b body, w, idx => w.length + 1 + stepCost body (w ++ [b]) idx
  | .prefixProd body, w, idx =>
      1 + ((List.range w.length).map (fun j => stepCost body (w.take j) idx + 2)).sum
  | .simBMOnLexLen, w, _ => w.length + 1
  | .simFixedBM _ c k, w, _ => c * (w.length + 1) ^ k + 1
  | .sumIdxUpToLen body, w, _ =>
      1 + ((List.range (w.length + 1)).map (fun j => stepCost body w j + 1)).sum
  | .advDiag gale, x, _ =>
      1 + ((List.range (lexIndex x + 1)).map (fun j =>
        let u := advPrefix (fun v => runWordProg gale v 0) j
        stepCost gale (u ++ [false]) 0 + stepCost gale (u ++ [true]) 0 + j + 2)).sum
  | .halfAdvDiag gale, x, _ =>
      1 + ((List.range (lexIndex x + 1)).map (fun j =>
        let u := halfAdvPrefix (fun v => runWordProg gale v 0) j
        stepCost gale (u ++ [false]) 0 + stepCost gale (u ++ [true]) 0 + j + 2)).sum

/-- Clocked rational evaluator: returns `some (runWordProg prog w idx)` iff `stepCost ≤ fuel`. -/
def evalWordProg (prog : WordProg) (w : BinStr) (idx fuel : Nat) : Option ℚ :=
  if stepCost prog w idx ≤ fuel then some (runWordProg prog w idx) else none

/-- Clocked Boolean decider evaluator: returns `some (val ≥ 1)` iff `stepCost ≤ fuel`. -/
def evalWordBool (prog : WordProg) (w : BinStr) (fuel : Nat) : Option Bool :=
  (evalWordProg prog w 0 fuel).map (fun q => decide (1 ≤ q))

/-- Concrete clocked linear-exponential time class `E = DTIME(2 ^ (O(n)))` on `WordProg`. -/
def InE (L : BinStr → Bool) : Prop :=
  ∃ (prog : WordProg) (c : Nat),
    ∀ x : BinStr, evalWordBool prog x (2 ^ (c * (x.length + 2))) = some (L x)

/-- Concrete clocked exponential time class `EXP = DTIME(2 ^ (poly(n)))` on `WordProg`. -/
def InEXP (L : BinStr → Bool) : Prop :=
  ∃ (prog : WordProg) (k : Nat),
    ∀ x : BinStr, evalWordBool prog x (2 ^ ((x.length + 2) ^ k)) = some (L x)

/-- Every `SATCertificate.InP` language belongs to `InE`. -/
theorem satInP_imp_inE {L : BinStr → Bool} (hL : SATCertificate.InP L) : InE L := by
  obtain ⟨p, c, k, hp⟩ := hL
  obtain ⟨M, hM⟩ := exists_poly_lt_two_pow (c + 1) k
  refine ⟨.simFixedBM p c k, M + 1, fun x => ?_⟩
  have hcost : stepCost (.simFixedBM p c k) x 0 ≤ 2 ^ ((M + 1) * (x.length + 2)) := by
    simp only [stepCost]
    have h1 : c * (x.length + 1) ^ k + 1 ≤ (c + 1) * (x.length + 1) ^ k := by
      have hp1 : 1 ≤ (x.length + 1) ^ k := Nat.one_le_pow k (x.length + 1) (by omega)
      nlinarith
    have h2 : (c + 1) * (x.length + 1) ^ k ≤ (c + 1) * ((M + 1) * (x.length + 2) + 1) ^ k := by
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_left
      nlinarith
    have h3 : (c + 1) * ((M + 1) * (x.length + 2) + 1) ^ k < 2 ^ ((M + 1) * (x.length + 2)) :=
      hM ((M + 1) * (x.length + 2)) (by nlinarith)
    omega
  simp only [evalWordBool, evalWordProg, hcost, ite_true, Option.map_some, runWordProg, hp x]
  cases L x <;> decide

/-- Every `InE` language belongs to `InEXP`. -/
theorem inE_imp_inEXP {L : BinStr → Bool} (hL : InE L) : InEXP L := by
  obtain ⟨prog, c, hprog⟩ := hL
  refine ⟨prog, c + 2, fun x => ?_⟩
  have hle : 2 ^ (c * (x.length + 2)) ≤ 2 ^ ((x.length + 2) ^ (c + 2)) := by
    apply Nat.pow_le_pow_right (by omega)
    have h1 : c ≤ 2 ^ c := Nat.le_of_lt Nat.lt_two_pow_self
    have h2 : 2 ^ c ≤ (x.length + 2) ^ c := Nat.pow_le_pow_left (by omega) c
    have h3 : c * (x.length + 2) ≤ (x.length + 2) ^ c * (x.length + 2) :=
      Nat.mul_le_mul_right _ (le_trans h1 h2)
    have h4 : (x.length + 2) ^ c * (x.length + 2) = (x.length + 2) ^ (c + 1) := by
      rw [Nat.pow_succ]
    have h5 : (x.length + 2) ^ (c + 1) ≤ (x.length + 2) ^ (c + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have horig := hprog x
  simp only [evalWordBool, evalWordProg] at horig ⊢
  split_ifs at horig with hcost
  · have hcost' : stepCost prog x 0 ≤ 2 ^ ((x.length + 2) ^ (c + 2)) := le_trans hcost hle
    simp only [hcost', ite_true]
    exact horig
  · simp at horig

/-- The three Fortnow–Lutz complexity resource classes for `s`-gales and predictors:
- `p`: polynomial time `c * (n + 1) ^ k` in prefix length `n = |w|`,
- `p2`: quasipolynomial time `2 ^ (c * (Nat.log 2 (n + 2) + 1) ^ k)` in `n = |w|`,
- `pspace`: exponential time envelope `2 ^ (c * (n + 1) ^ k)` of polynomial space in `n = |w|`. -/
inductive ResourceClass where
  | p
  | p2
  | pspace
  deriving DecidableEq

/-- Canonical step-bound envelope function for resource class `Δ` parameterized by `(c, k)`. -/
def resourceBoundFn : ResourceClass → Nat → Nat → Nat → Nat
  | .p, c, k, n => c * (n + 1) ^ k
  | .p2, c, k, n => 2 ^ (c * (Nat.log 2 (n + 2) + 1) ^ k)
  | .pspace, c, k, n => 2 ^ (c * (n + 1) ^ k)

/-- `resourceBoundFn Δ c k` is monotone in `n`. -/
theorem resourceBoundFn_mono (Δ : ResourceClass) (c k : Nat) {n₁ n₂ : Nat} (h : n₁ ≤ n₂) :
    resourceBoundFn Δ c k n₁ ≤ resourceBoundFn Δ c k n₂ := by
  cases Δ with
  | p =>
      exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) k)
  | p2 =>
      apply Nat.pow_le_pow_right (by omega)
      apply Nat.mul_le_mul_left c
      apply Nat.pow_le_pow_left
      exact Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
  | pspace =>
      apply Nat.pow_le_pow_right (by omega)
      exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) k)

/-- A rational function `f : BinStr → ℚ` is `Δ`-computable (`InResource Δ f`) iff there exists
a concrete `WordProg` computing `f w` on every `w` within step bound `resourceBoundFn Δ c k |w|`. -/
def InResource (Δ : ResourceClass) (f : BinStr → ℚ) : Prop :=
  ∃ (prog : WordProg) (c k : Nat),
    (∀ w : BinStr, runWordProg prog w 0 = f w) ∧
    (∀ w : BinStr, stepCost prog w 0 ≤ resourceBoundFn Δ c k w.length)

/-- Helper: polynomial bound `c * (n + 1) ^ k` embeds into every `ResourceClass`. -/
theorem poly_le_resourceBoundFn (Δ : ResourceClass) (c k : Nat) :
    ∃ c' k', ∀ n : Nat, c * (n + 1) ^ k ≤ resourceBoundFn Δ c' k' n := by
  cases Δ with
  | p => exact ⟨c, k, fun _ => le_refl _⟩
  | p2 =>
      refine ⟨c + k, 1, fun n => ?_⟩
      simp only [resourceBoundFn, pow_one]
      have hc : c ≤ 2 ^ c := Nat.le_of_lt Nat.lt_two_pow_self
      have hL : 1 ≤ Nat.log 2 (n + 2) + 1 := by omega
      have h1 : c ≤ 2 ^ (c * (Nat.log 2 (n + 2) + 1)) :=
        le_trans hc (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right c hL))
      have h2 : (n + 1) ^ k ≤ 2 ^ (k * (Nat.log 2 (n + 2) + 1)) := by
        calc
          (n + 1) ^ k ≤ (2 ^ (Nat.log 2 (n + 2) + 1)) ^ k :=
            Nat.pow_le_pow_left (succ_le_two_pow_log_succ n) k
          _ = 2 ^ ((Nat.log 2 (n + 2) + 1) * k) := (Nat.pow_mul _ _ _).symm
          _ = 2 ^ (k * (Nat.log 2 (n + 2) + 1)) := by rw [Nat.mul_comm]
      calc
        c * (n + 1) ^ k ≤ 2 ^ (c * (Nat.log 2 (n + 2) + 1)) * 2 ^ (k * (Nat.log 2 (n + 2) + 1)) :=
          Nat.mul_le_mul h1 h2
        _ = 2 ^ (c * (Nat.log 2 (n + 2) + 1) + k * (Nat.log 2 (n + 2) + 1)) :=
          (Nat.pow_add _ _ _).symm
        _ = 2 ^ ((c + k) * (Nat.log 2 (n + 2) + 1)) := by rw [Nat.add_mul]
  | pspace =>
      refine ⟨c + k, 1, fun n => ?_⟩
      simp only [resourceBoundFn, pow_one]
      have hc : c ≤ 2 ^ c := Nat.le_of_lt Nat.lt_two_pow_self
      have h1 : c ≤ 2 ^ (c * (n + 1)) :=
        le_trans hc (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right c (by omega)))
      have h2 : (n + 1) ^ k ≤ 2 ^ (k * (n + 1)) := by
        calc
          (n + 1) ^ k ≤ (2 ^ (n + 1)) ^ k :=
            Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) k
          _ = 2 ^ ((n + 1) * k) := (Nat.pow_mul _ _ _).symm
          _ = 2 ^ (k * (n + 1)) := by rw [Nat.mul_comm]
      calc
        c * (n + 1) ^ k ≤ 2 ^ (c * (n + 1)) * 2 ^ (k * (n + 1)) := Nat.mul_le_mul h1 h2
        _ = 2 ^ (c * (n + 1) + k * (n + 1)) := (Nat.pow_add _ _ _).symm
        _ = 2 ^ ((c + k) * (n + 1)) := by rw [Nat.add_mul]

/-- Inclusion `p ⊆ p2`. -/
theorem inResource_p_imp_p2 {f : BinStr → ℚ} (hf : InResource .p f) : InResource .p2 f := by
  obtain ⟨prog, c, k, hrun, hcost⟩ := hf
  obtain ⟨c', k', hle⟩ := poly_le_resourceBoundFn .p2 c k
  exact ⟨prog, c', k', hrun, fun w => le_trans (hcost w) (hle w.length)⟩

/-- Inclusion `p2 ⊆ pspace`. -/
theorem inResource_p2_imp_pspace {f : BinStr → ℚ} (hf : InResource .p2 f) :
    InResource .pspace f := by
  obtain ⟨prog, c, k, hrun, hcost⟩ := hf
  refine ⟨prog, c * 2 ^ k, k, hrun, fun w => le_trans (hcost w) ?_⟩
  simp only [resourceBoundFn]
  apply Nat.pow_le_pow_right (by omega)
  have hlog : Nat.log 2 (w.length + 2) + 1 ≤ 2 * (w.length + 1) := by
    have h2 : Nat.log 2 (w.length + 2) ≤ w.length + 1 := by
      cases hw : w.length with
      | zero => decide
      | succ m =>
          have hlt : Nat.log 2 (m + 3) < m + 3 := Nat.log_lt_self 2 (by omega)
          simpa only [Nat.add_assoc] using Nat.lt_succ_iff.mp hlt
    omega
  calc
    c * (Nat.log 2 (w.length + 2) + 1) ^ k ≤ c * (2 * (w.length + 1)) ^ k :=
      Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlog k)
    _ = c * (2 ^ k * (w.length + 1) ^ k) := by rw [Nat.mul_pow]
    _ = c * 2 ^ k * (w.length + 1) ^ k := by ring

/-- Every `p`-computable function is `Δ`-computable for all `Δ ∈ {p, p2, pspace}`. -/
theorem inResource_p_imp_all (Δ : ResourceClass) {f : BinStr → ℚ} (hf : InResource .p f) :
    InResource Δ f := by
  cases Δ with
  | p => exact hf
  | p2 => exact inResource_p_imp_p2 hf
  | pspace => exact inResource_p2_imp_pspace (inResource_p_imp_p2 hf)

/-- Closure of `resourceBoundFn Δ` under adding two bounds plus a constant `C`. -/
theorem resourceBoundFn_add_const (Δ : ResourceClass) (c₁ k₁ c₂ k₂ C : Nat) :
    ∃ c' k', ∀ n : Nat,
      resourceBoundFn Δ c₁ k₁ n + resourceBoundFn Δ c₂ k₂ n + C ≤ resourceBoundFn Δ c' k' n := by
  cases Δ with
  | p =>
      refine ⟨c₁ + c₂ + C, max k₁ k₂, fun n => ?_⟩
      simp only [resourceBoundFn]
      have h1 : (n + 1) ^ k₁ ≤ (n + 1) ^ max k₁ k₂ :=
        Nat.pow_le_pow_right (by omega) (le_max_left k₁ k₂)
      have h2 : (n + 1) ^ k₂ ≤ (n + 1) ^ max k₁ k₂ :=
        Nat.pow_le_pow_right (by omega) (le_max_right k₁ k₂)
      have h3 : 1 ≤ (n + 1) ^ max k₁ k₂ := Nat.one_le_pow _ _ (by omega)
      nlinarith
  | p2 =>
      refine ⟨max c₁ c₂ + C + 2, max k₁ k₂, fun n => ?_⟩
      simp only [resourceBoundFn]
      set L := Nat.log 2 (n + 2) + 1
      have hL1 : 1 ≤ L ^ max k₁ k₂ := Nat.one_le_pow _ _ (by omega)
      set A := max c₁ c₂ * L ^ max k₁ k₂
      have ha1 : c₁ * L ^ k₁ ≤ A :=
        Nat.mul_le_mul (le_max_left c₁ c₂) (Nat.pow_le_pow_right (by omega) (le_max_left k₁ k₂))
      have ha2 : c₂ * L ^ k₂ ≤ A :=
        Nat.mul_le_mul (le_max_right c₁ c₂) (Nat.pow_le_pow_right (by omega) (le_max_right k₁ k₂))
      have hp1 : 2 ^ (c₁ * L ^ k₁) ≤ 2 ^ A := Nat.pow_le_pow_right (by omega) ha1
      have hp2 : 2 ^ (c₂ * L ^ k₂) ≤ 2 ^ A := Nat.pow_le_pow_right (by omega) ha2
      have hC : C ≤ 2 ^ C := Nat.le_of_lt Nat.lt_two_pow_self
      have hC2 : C ≤ 2 ^ (A + C) := le_trans hC (Nat.pow_le_pow_right (by omega) (Nat.le_add_left C A))
      have hsum : 2 ^ (c₁ * L ^ k₁) + 2 ^ (c₂ * L ^ k₂) + C ≤ 2 ^ (A + C + 2) := by
        have h1 : 2 ^ A ≤ 2 ^ (A + C) := Nat.pow_le_pow_right (by omega) (Nat.le_add_right A C)
        have h4 : 2 ^ (A + C + 2) = 4 * 2 ^ (A + C) := by
          rw [Nat.pow_add]; ring
        omega
      refine le_trans hsum (Nat.pow_le_pow_right (by omega) ?_)
      dsimp [A]
      nlinarith
  | pspace =>
      refine ⟨max c₁ c₂ + C + 2, max k₁ k₂, fun n => ?_⟩
      simp only [resourceBoundFn]
      set L := n + 1
      have hL1 : 1 ≤ L ^ max k₁ k₂ := Nat.one_le_pow _ _ (by omega)
      set A := max c₁ c₂ * L ^ max k₁ k₂
      have ha1 : c₁ * L ^ k₁ ≤ A :=
        Nat.mul_le_mul (le_max_left c₁ c₂) (Nat.pow_le_pow_right (by omega) (le_max_left k₁ k₂))
      have ha2 : c₂ * L ^ k₂ ≤ A :=
        Nat.mul_le_mul (le_max_right c₁ c₂) (Nat.pow_le_pow_right (by omega) (le_max_right k₁ k₂))
      have hp1 : 2 ^ (c₁ * L ^ k₁) ≤ 2 ^ A := Nat.pow_le_pow_right (by omega) ha1
      have hp2 : 2 ^ (c₂ * L ^ k₂) ≤ 2 ^ A := Nat.pow_le_pow_right (by omega) ha2
      have hC : C ≤ 2 ^ C := Nat.le_of_lt Nat.lt_two_pow_self
      have hC2 : C ≤ 2 ^ (A + C) := le_trans hC (Nat.pow_le_pow_right (by omega) (Nat.le_add_left C A))
      have hsum : 2 ^ (c₁ * L ^ k₁) + 2 ^ (c₂ * L ^ k₂) + C ≤ 2 ^ (A + C + 2) := by
        have h1 : 2 ^ A ≤ 2 ^ (A + C) := Nat.pow_le_pow_right (by omega) (Nat.le_add_right A C)
        have h4 : 2 ^ (A + C + 2) = 4 * 2 ^ (A + C) := by
          rw [Nat.pow_add]; ring
        omega
      refine le_trans hsum (Nat.pow_le_pow_right (by omega) ?_)
      dsimp [A]
      nlinarith

/-- Closure of `resourceBoundFn Δ` under shifting input length `n ↦ n + 1` plus linear overhead. -/
theorem resourceBoundFn_shift_succ (Δ : ResourceClass) (c k : Nat) :
    ∃ c' k', ∀ n : Nat, n + 1 + resourceBoundFn Δ c k (n + 1) ≤ resourceBoundFn Δ c' k' n := by
  have hshift : ∃ c₁ k₁, ∀ n : Nat, resourceBoundFn Δ c k (n + 1) ≤ resourceBoundFn Δ c₁ k₁ n := by
    cases Δ with
    | p =>
        refine ⟨c * 2 ^ k, k, fun n => ?_⟩
        simp only [resourceBoundFn]
        have h2 : n + 2 ≤ 2 * (n + 1) := by omega
        calc
          c * (n + 1 + 1) ^ k ≤ c * (2 * (n + 1)) ^ k :=
            Nat.mul_le_mul_left c (Nat.pow_le_pow_left h2 k)
          _ = c * (2 ^ k * (n + 1) ^ k) := by rw [Nat.mul_pow]
          _ = c * 2 ^ k * (n + 1) ^ k := by ring
    | p2 =>
        refine ⟨c * 2 ^ k, k, fun n => ?_⟩
        simp only [resourceBoundFn]
        apply Nat.pow_le_pow_right (by omega)
        have h2 := log_shift_le_two_mul n
        calc
          c * (Nat.log 2 (n + 1 + 2) + 1) ^ k ≤ c * (2 * (Nat.log 2 (n + 2) + 1)) ^ k :=
            Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by simpa using h2) k)
          _ = c * (2 ^ k * (Nat.log 2 (n + 2) + 1) ^ k) := by rw [Nat.mul_pow]
          _ = c * 2 ^ k * (Nat.log 2 (n + 2) + 1) ^ k := by ring
    | pspace =>
        refine ⟨c * 2 ^ k, k, fun n => ?_⟩
        simp only [resourceBoundFn]
        apply Nat.pow_le_pow_right (by omega)
        have h2 : n + 2 ≤ 2 * (n + 1) := by omega
        calc
          c * (n + 1 + 1) ^ k ≤ c * (2 * (n + 1)) ^ k :=
            Nat.mul_le_mul_left c (Nat.pow_le_pow_left h2 k)
          _ = c * (2 ^ k * (n + 1) ^ k) := by rw [Nat.mul_pow]
          _ = c * 2 ^ k * (n + 1) ^ k := by ring
  obtain ⟨c₁, k₁, h₁⟩ := hshift
  obtain ⟨c₂, k₂, h₂⟩ := poly_le_resourceBoundFn Δ 1 1
  obtain ⟨c', k', hsum⟩ := resourceBoundFn_add_const Δ c₂ k₂ c₁ k₁ 0
  refine ⟨c', k', fun n => ?_⟩
  have h1 := h₁ n
  have hlin : n + 1 ≤ resourceBoundFn Δ c₂ k₂ n := by simpa using h₂ n
  have htot := hsum n
  omega

/-- Closure of `resourceBoundFn Δ` under multiplying by `n` (for prefix-product loops). -/
theorem resourceBoundFn_mul_prefix (Δ : ResourceClass) (c k : Nat) :
    ∃ c' k', ∀ n : Nat, 1 + n * (resourceBoundFn Δ c k n + 2) ≤ resourceBoundFn Δ c' k' n := by
  obtain ⟨c₁, k₁, hadd⟩ := resourceBoundFn_add_const Δ c k 0 0 2
  have hmul : ∃ c₂ k₂, ∀ n : Nat,
      (n + 1) * resourceBoundFn Δ c₁ k₁ n ≤ resourceBoundFn Δ c₂ k₂ n := by
    cases Δ with
    | p =>
        refine ⟨c₁, k₁ + 1, fun n => ?_⟩
        simp only [resourceBoundFn, Nat.pow_succ]
        have heq : (n + 1) * (c₁ * (n + 1) ^ k₁) = c₁ * ((n + 1) ^ k₁ * (n + 1)) := by ring
        omega
    | p2 =>
        refine ⟨c₁ + 1, max k₁ 1, fun n => ?_⟩
        simp only [resourceBoundFn]
        set L := Nat.log 2 (n + 2) + 1
        have h1 : n + 1 ≤ 2 ^ L := succ_le_two_pow_log_succ n
        have hL1 : L ≤ L ^ max k₁ 1 := by
          simpa using Nat.pow_le_pow_right (show 0 < L by omega) (le_max_right k₁ 1)
        have hLk : L ^ k₁ ≤ L ^ max k₁ 1 :=
          Nat.pow_le_pow_right (show 0 < L by omega) (le_max_left k₁ 1)
        calc
          (n + 1) * 2 ^ (c₁ * L ^ k₁) ≤ 2 ^ L * 2 ^ (c₁ * L ^ k₁) :=
            Nat.mul_le_mul_right _ h1
          _ = 2 ^ (L + c₁ * L ^ k₁) := (Nat.pow_add _ _ _).symm
          _ ≤ 2 ^ ((c₁ + 1) * L ^ max k₁ 1) := by
              apply Nat.pow_le_pow_right (by omega)
              nlinarith
    | pspace =>
        refine ⟨c₁ + 1, max k₁ 1, fun n => ?_⟩
        simp only [resourceBoundFn]
        set L := n + 1
        have h1 : L ≤ 2 ^ L := Nat.le_of_lt Nat.lt_two_pow_self
        have hL1 : L ≤ L ^ max k₁ 1 := by
          simpa using Nat.pow_le_pow_right (show 0 < L by omega) (le_max_right k₁ 1)
        have hLk : L ^ k₁ ≤ L ^ max k₁ 1 :=
          Nat.pow_le_pow_right (show 0 < L by omega) (le_max_left k₁ 1)
        calc
          L * 2 ^ (c₁ * L ^ k₁) ≤ 2 ^ L * 2 ^ (c₁ * L ^ k₁) := Nat.mul_le_mul_right _ h1
          _ = 2 ^ (L + c₁ * L ^ k₁) := (Nat.pow_add _ _ _).symm
          _ ≤ 2 ^ ((c₁ + 1) * L ^ max k₁ 1) := by
              apply Nat.pow_le_pow_right (by omega)
              nlinarith
  obtain ⟨c₂, k₂, hm⟩ := hmul
  obtain ⟨c', k', hfin⟩ := resourceBoundFn_add_const Δ c₂ k₂ 0 0 1
  refine ⟨c', k', fun n => ?_⟩
  have h1 : resourceBoundFn Δ c k n + 2 ≤ resourceBoundFn Δ c₁ k₁ n := by
    have ha := hadd n; omega
  have h2 : n * (resourceBoundFn Δ c k n + 2) ≤ (n + 1) * resourceBoundFn Δ c₁ k₁ n :=
    Nat.mul_le_mul (Nat.le_succ n) h1
  have h3 := hm n
  have h4 := hfin n
  omega

/-! ## Section 4: Closure of `InResource Δ` Under Gale and Predictor Operations -/

/-- Constant functions are `Δ`-computable for every `Δ`. -/
theorem inResource_const (Δ : ResourceClass) (q : ℚ) : InResource Δ (fun _ => q) := by
  apply inResource_p_imp_all Δ
  refine ⟨.const q, 1, 0, fun _ => rfl, fun _ => by simp [stepCost, resourceBoundFn]⟩

/-- Exponential length powers `w ↦ q ^ w.length` are `Δ`-computable for every `Δ`. -/
theorem inResource_powLen (Δ : ResourceClass) (q : ℚ) :
    InResource Δ (fun w => q ^ w.length) := by
  apply inResource_p_imp_all Δ
  refine ⟨.powLen q, 1, 1, fun _ => rfl, fun w => by simp [stepCost, resourceBoundFn]⟩

/-- Sum of two `Δ`-computable functions is `Δ`-computable. -/
theorem inResource_add {Δ : ResourceClass} {f g : BinStr → ℚ}
    (hf : InResource Δ f) (hg : InResource Δ g) : InResource Δ (fun w => f w + g w) := by
  obtain ⟨pf, cf, kf, hrf, hcf⟩ := hf
  obtain ⟨pg, cg, kg, hrg, hcg⟩ := hg
  obtain ⟨c', k', hbound⟩ := resourceBoundFn_add_const Δ cf kf cg kg 1
  refine ⟨.add pf pg, c', k', fun w => by simp [runWordProg, hrf, hrg], fun w => ?_⟩
  simp only [stepCost]
  have h1 := hcf w
  have h2 := hcg w
  have h3 := hbound w.length
  omega

/-- Product of two `Δ`-computable functions is `Δ`-computable. -/
theorem inResource_mul {Δ : ResourceClass} {f g : BinStr → ℚ}
    (hf : InResource Δ f) (hg : InResource Δ g) : InResource Δ (fun w => f w * g w) := by
  obtain ⟨pf, cf, kf, hrf, hcf⟩ := hf
  obtain ⟨pg, cg, kg, hrg, hcg⟩ := hg
  obtain ⟨c', k', hbound⟩ := resourceBoundFn_add_const Δ cf kf cg kg 1
  refine ⟨.mul pf pg, c', k', fun w => by simp [runWordProg, hrf, hrg], fun w => ?_⟩
  simp only [stepCost]
  have h1 := hcf w
  have h2 := hcg w
  have h3 := hbound w.length
  omega

/-- Quotient of two `Δ`-computable functions is `Δ`-computable. -/
theorem inResource_div {Δ : ResourceClass} {f g : BinStr → ℚ}
    (hf : InResource Δ f) (hg : InResource Δ g) : InResource Δ (fun w => f w / g w) := by
  obtain ⟨pf, cf, kf, hrf, hcf⟩ := hf
  obtain ⟨pg, cg, kg, hrg, hcg⟩ := hg
  obtain ⟨c', k', hbound⟩ := resourceBoundFn_add_const Δ cf kf cg kg 1
  refine ⟨.div pf pg, c', k', fun w => by simp [runWordProg, hrf, hrg], fun w => ?_⟩
  simp only [stepCost]
  have h1 := hcf w
  have h2 := hcg w
  have h3 := hbound w.length
  omega

/-- Shifting input by appending a single bit preserves `InResource Δ`. -/
theorem inResource_appendBit {Δ : ResourceClass} (b : Bool) {f : BinStr → ℚ}
    (hf : InResource Δ f) : InResource Δ (fun w => f (w ++ [b])) := by
  obtain ⟨pf, cf, kf, hrf, hcf⟩ := hf
  obtain ⟨c', k', hbound⟩ := resourceBoundFn_shift_succ Δ cf kf
  refine ⟨.appendBit b pf, c', k', fun w => by simp [runWordProg, hrf], fun w => ?_⟩
  simp only [stepCost]
  have h1 := hcf (w ++ [b])
  simp only [List.length_append, List.length_singleton] at h1
  have h2 := hbound w.length
  omega

/-- Helper: bounding a `List.sum` of mapped elements when each element is bounded by `M`. -/
theorem list_sum_map_le {α : Type} (l : List α) (f : α → Nat) (M : Nat)
    (h : ∀ x ∈ l, f x ≤ M) : (l.map f).sum ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have h1 := h a (List.mem_cons_self ..)
      have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      omega

/-- Helper: bounding a `List.sum` of mapped elements over `List.range n`. -/
theorem list_sum_map_range_le (n : Nat) (f : Nat → Nat) (M : Nat)
    (h : ∀ j < n, f j ≤ M) : ((List.range n).map f).sum ≤ n * M := by
  have h1 := list_sum_map_le (List.range n) f M (fun j hj => h j (List.mem_range.mp hj))
  simpa only [List.length_range] using h1

/-- Prefix likelihood `likelihood π` of a `Δ`-computable predictor is `Δ`-computable. -/
theorem inResource_likelihood {Δ : ResourceClass} {π : Predictor} (hπ : InResource Δ π) :
    InResource Δ (likelihood π) := by
  obtain ⟨p, c, k, hrun, hcost⟩ := hπ
  obtain ⟨c', k', hbound⟩ := resourceBoundFn_mul_prefix Δ c k
  refine ⟨.prefixProd p, c', k', ?_, fun w => ?_⟩
  · intro w
    simp only [runWordProg]
    have hfun : (fun u => runWordProg p u 0) = π := funext hrun
    rw [hfun]
  · simp only [stepCost]
    have hsum : ((List.range w.length).map (fun j => stepCost p (w.take j) 0 + 2)).sum ≤
        w.length * (resourceBoundFn Δ c k w.length + 2) := by
      apply list_sum_map_range_le
      intro j _
      have htake : (w.take j).length ≤ w.length := by simp
      have h1 := hcost (w.take j)
      have h2 := resourceBoundFn_mono Δ c k htake
      omega
    have hfin := hbound w.length
    omega

/-- `padPosRGale r d` preserves `InResource Δ`. -/
theorem inResource_padPosRGale {Δ : ResourceClass} (r : ℚ) {d : RGale} (hd : InResource Δ d) :
    InResource Δ (padPosRGale r d) :=
  inResource_add hd (inResource_powLen Δ (r / 2))

/-- `mixRGale d₁ d₂` preserves `InResource Δ`. -/
theorem inResource_mixRGale {Δ : ResourceClass} {d₁ d₂ : RGale}
    (h₁ : InResource Δ d₁) (h₂ : InResource Δ d₂) : InResource Δ (mixRGale d₁ d₂) :=
  inResource_div (inResource_add h₁ h₂) (inResource_const Δ 2)

/-- `scaleRGale r₁ r₂ d` preserves `InResource Δ`. -/
theorem inResource_scaleRGale {Δ : ResourceClass} (r₁ r₂ : ℚ) {d : RGale}
    (hd : InResource Δ d) : InResource Δ (scaleRGale r₁ r₂ d) :=
  inResource_mul (inResource_powLen Δ (r₂ / r₁)) hd

/-- `toMartingale r d` preserves `InResource Δ`. -/
theorem inResource_toMartingale {Δ : ResourceClass} (r : ℚ) {d : RGale}
    (hd : InResource Δ d) : InResource Δ (toMartingale r d) :=
  inResource_scaleRGale r 2 hd

/-- `predictorOfPosRGale r d` preserves `InResource Δ`. -/
theorem inResource_predictorOfPosRGale {Δ : ResourceClass} (r : ℚ) {d : RGale}
    (hd : InResource Δ d) : InResource Δ (predictorOfPosRGale r d) :=
  inResource_div (inResource_appendBit true hd) (inResource_mul (inResource_const Δ r) hd)

/-- `rgaleOfPredictor r c₀ π` preserves `InResource Δ`. -/
theorem inResource_rgaleOfPredictor {Δ : ResourceClass} (r c₀ : ℚ) {π : Predictor}
    (hπ : InResource Δ π) : InResource Δ (rgaleOfPredictor r c₀ π) :=
  inResource_mul (inResource_mul (inResource_const Δ c₀) (inResource_powLen Δ r))
    (inResource_likelihood hπ)

/-- `mixPredictor p₁ p₂` preserves `InResource Δ`. -/
theorem inResource_mixPredictor {Δ : ResourceClass} {p₁ p₂ : Predictor}
    (h₁ : InResource Δ p₁) (h₂ : InResource Δ p₂) : InResource Δ (mixPredictor p₁ p₂) := by
  have hL₁ := inResource_likelihood h₁
  have hL₂ := inResource_likelihood h₂
  exact inResource_div (inResource_add (inResource_mul hL₁ h₁) (inResource_mul hL₂ h₂))
    (inResource_add hL₁ hL₂)

/-! ## Section 5: Resource-Bounded Dimension, Prediction Rate, and Fortnow–Lutz Equivalence -/

/-- Set of achievable `s = log₂ r` (`r ≥ 1`) exponents for `Δ`-computable `r`-gales on `X`. -/
def GaleDimSet (Δ : ResourceClass) (X : Set BitSeq) : Set ℝ :=
  { s : ℝ | ∃ (r : ℚ) (d : RGale), 1 ≤ r ∧ Real.logb 2 (r : ℝ) = s ∧
      IsRGale r d ∧ InResource Δ d ∧ RGaleSucceedsOn d X }

/-- Resource-bounded dimension `dim_Δ(X)` defined as the infimum of `GaleDimSet Δ X`. -/
noncomputable def dim (Δ : ResourceClass) (X : Set BitSeq) : ℝ :=
  sInf (GaleDimSet Δ X)

/-- Set of non-negative log-loss rates achievable by `Δ`-computable valid predictors on `X`. -/
def PredRateSet (Δ : ResourceClass) (X : Set BitSeq) : Set ℝ :=
  { s : ℝ | 0 ≤ s ∧ ∃ π : Predictor, IsValidPredictor π ∧ InResource Δ π ∧
      BeatsLogLossRateOn π X s }

/-- Infimum achievable `Δ`-computable log-loss prediction rate on `X`. -/
noncomputable def predRate (Δ : ResourceClass) (X : Set BitSeq) : ℝ :=
  sInf (PredRateSet Δ X)

/-- Resource-bounded measure zero (`μ_Δ(X) = 0`): some `Δ`-computable martingale succeeds on `X`. -/
def HasMeasureZero (Δ : ResourceClass) (X : Set BitSeq) : Prop :=
  ∃ d : RGale, IsMartingale d ∧ InResource Δ d ∧ RGaleSucceedsOn d X

/-- The uniform `1/2` predictor assigning probability `1/2` to every bit. -/
def uniformPredictor : Predictor := fun _ => 1 / 2

/-- `uniformPredictor` is valid and `Δ`-computable for every `Δ`. -/
theorem uniformPredictor_valid_and_inResource (Δ : ResourceClass) :
    IsValidPredictor uniformPredictor ∧ InResource Δ uniformPredictor :=
  ⟨fun _ => by unfold uniformPredictor; norm_num, inResource_const Δ (1 / 2)⟩

/-- Exact likelihood of `uniformPredictor`: `L_{1/2}(w) = (1 / 2) ^ |w|`. -/
theorem likelihood_uniformPredictor (w : BinStr) :
    likelihood uniformPredictor w = (1 / 2 : ℚ) ^ w.length := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
      rw [likelihood_append_singleton, ih, List.length_append, List.length_singleton, pow_succ]
      cases b
      · simp [bitProb, uniformPredictor]; norm_num
      · simp [bitProb, uniformPredictor]

/-- Exact cumulative log-loss of `uniformPredictor`: `cumLogLoss uniformPredictor w = |w|`. -/
theorem cumLogLoss_uniformPredictor (w : BinStr) :
    cumLogLoss uniformPredictor w = (w.length : ℝ) := by
  unfold cumLogLoss
  rw [likelihood_uniformPredictor]
  push_cast
  rw [Real.logb_pow, one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
  ring

/-- `uniformPredictor` achieves exact average log-loss `1` for every `n > 0` and every `S`. -/
theorem avgLogLoss_uniformPredictor (S : BitSeq) {n : Nat} (hn : 0 < n) :
    avgLogLoss uniformPredictor S n = 1 := by
  unfold avgLogLoss
  rw [cumLogLoss_uniformPredictor, prefixOf_length]
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  exact div_self hne

/-- `uniformPredictor` beats log-loss rate `1` on the entire Cantor space `Set.univ`. -/
theorem uniformPredictor_beats_one (X : Set BitSeq) :
    BeatsLogLossRateOn uniformPredictor X 1 := by
  intro S _ ε hε N
  refine ⟨max N 1, le_max_left N 1, lt_of_lt_of_le zero_lt_one (le_max_right N 1), ?_⟩
  rw [avgLogLoss_uniformPredictor S (lt_of_lt_of_le zero_lt_one (le_max_right N 1))]
  linarith

/-- For every `r > 2`, the uniform `r`-gale `uniformRGale r` succeeds on every sequence. -/
theorem uniformRGale_succeeds_of_two_lt {r : ℚ} (hr : 2 < r) (S : BitSeq) :
    RGaleSucceeds (uniformRGale r) S := by
  intro M
  have hq : 1 < r / 2 := by linarith
  obtain ⟨n, hn⟩ := exists_pow_gt_of_one_lt hq M
  exact ⟨n, by simpa [uniformRGale, prefixOf_length] using hn⟩

/-- `GaleDimSet Δ X` is bounded below by `0` and non-empty (contains `log₂ 3`). -/
theorem galeDimSet_bddBelow_and_nonempty (Δ : ResourceClass) (X : Set BitSeq) :
    BddBelow (GaleDimSet Δ X) ∧ (GaleDimSet Δ X).Nonempty := by
  refine ⟨⟨0, ?_⟩, ⟨Real.logb 2 3, 3, uniformRGale 3, by norm_num, rfl,
    (isPosRGale_uniformRGale (by norm_num)).1.toIsRGale,
    inResource_powLen Δ (3 / 2), fun S _ => uniformRGale_succeeds_of_two_lt (by norm_num) S⟩⟩
  rintro s ⟨r, _, hr1, rfl, _, _, _⟩
  exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hr1)

/-- `PredRateSet Δ X` is bounded below by `0` and contains `1`. -/
theorem predRateSet_bddBelow_and_one_mem (Δ : ResourceClass) (X : Set BitSeq) :
    BddBelow (PredRateSet Δ X) ∧ (1 : ℝ) ∈ PredRateSet Δ X :=
  ⟨⟨0, fun _ hx => hx.1⟩,
   ⟨by norm_num, uniformPredictor, (uniformPredictor_valid_and_inResource Δ).1,
    (uniformPredictor_valid_and_inResource Δ).2, uniformPredictor_beats_one X⟩⟩

/-- **Fortnow–Lutz (2005) Main Equivalence Theorem (`fl05_resource_dimension_eq_prediction`):**
For every resource class `Δ ∈ {p, p2, pspace}` and every set of infinite binary sequences `X`,
the `Δ`-computable `s`-gale dimension equals the infimum achievable `Δ`-computable log-loss
prediction rate: `dim Δ X = predRate Δ X`. -/
theorem fl05_resource_dimension_eq_prediction (Δ : ResourceClass) (X : Set BitSeq) :
    dim Δ X = predRate Δ X := by
  unfold dim predRate
  have ⟨hGbdd, hGne⟩ := galeDimSet_bddBelow_and_nonempty Δ X
  have ⟨hPbdd, hP1⟩ := predRateSet_bddBelow_and_one_mem Δ X
  have hPne : (PredRateSet Δ X).Nonempty := ⟨1, hP1⟩
  have hG_sub_P : GaleDimSet Δ X ⊆ PredRateSet Δ X := by
    rintro s ⟨r, d, hr1, rfl, hd, hres, hsuc⟩
    have hr0 : (0 : ℚ) < r := lt_of_lt_of_le zero_lt_one hr1
    set d' : RGale := padPosRGale r d
    have ⟨hd'pos, hd'gt⟩ := isPosRGale_padPosRGale hr0 hd
    have hd'res : InResource Δ d' := inResource_padPosRGale r hres
    have hd'0 : 0 < d' [] := hd'pos.1 []
    set π : Predictor := predictorOfPosRGale r d'
    have hπval : IsValidPredictor π := isValidPredictor_predictorOfPosRGale hr0 hd'pos
    have hπres : InResource Δ π := inResource_predictorOfPosRGale r hd'res
    have hπeq : rgaleOfPredictor r (d' []) π = d' := by
      funext w
      unfold rgaleOfPredictor
      exact (fl05_pos_rgale_eq_likelihood hr0 hd'pos w).symm
    refine ⟨Real.logb_nonneg (by norm_num) (by exact_mod_cast hr1), π, hπval, hπres, ?_⟩
    intro S hS
    have hsuc' : RGaleSucceeds (rgaleOfPredictor r (d' []) π) S := by
      rw [hπeq]
      intro M
      obtain ⟨n, hn⟩ := hsuc S hS M
      exact ⟨n, lt_trans hn (hd'gt _)⟩
    exact fl05_sgale_succeeds_imp_beats_log_loss hr0 hd'0 hπval hsuc'
  apply le_antisymm
  · refine le_csInf hPne fun s hs => ?_
    rcases hs with ⟨hs0, π, hπval, hπres, hbeat⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨r, hr_gt, hr_lt⟩ := exists_rat_btwn (show (2 : ℝ) ^ s < (2 : ℝ) ^ (s + ε) from
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith))
    have h1_le_pow : (1 : ℝ) ≤ (2 : ℝ) ^ s := Real.one_le_rpow (by norm_num) hs0
    have hr1R : (1 : ℝ) < (r : ℝ) := lt_of_le_of_lt h1_le_pow hr_gt
    have hr1 : (1 : ℚ) ≤ r := le_of_lt (by exact_mod_cast hr1R)
    have hr0 : (0 : ℚ) < r := lt_of_lt_of_le zero_lt_one hr1
    have hlt_lo : s < Real.logb 2 (r : ℝ) := by
      have hlog := (Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2)
        (Real.rpow_pos_of_pos (by norm_num) s) (lt_trans zero_lt_one hr1R)).mpr hr_gt
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    have hlt_hi : Real.logb 2 (r : ℝ) < s + ε := by
      have hlog := (Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2)
        (lt_trans zero_lt_one hr1R) (Real.rpow_pos_of_pos (by norm_num) (s + ε))).mpr hr_lt
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    have hmem : Real.logb 2 (r : ℝ) ∈ GaleDimSet Δ X := by
      refine ⟨r, rgaleOfPredictor r 1 π, hr1, rfl,
        (isPosRGale_rgaleOfPredictor hr0 (by norm_num) hπval).1.toIsRGale,
        inResource_rgaleOfPredictor r 1 hπres, ?_⟩
      intro S hS
      exact fl05_beats_log_loss_lt_imp_sgale_succeeds hr0 (by norm_num) hπval (hbeat S hS) hlt_lo
    exact le_trans (csInf_le hGbdd hmem) (le_of_lt hlt_hi)
  · exact csInf_le_csInf hPbdd hGne hG_sub_P

/-- Alias naming the exact Fortnow–Lutz equivalence theorem `fl05_dim_eq_inf_log_loss_rate`. -/
theorem fl05_dim_eq_inf_log_loss_rate (Δ : ResourceClass) (X : Set BitSeq) :
    dim Δ X = predRate Δ X :=
  fl05_resource_dimension_eq_prediction Δ X

/-! ## Section 6: Bounds, Monotonicity, Finite Stability, and Measure Bridge -/

/-- `0 ≤ dim Δ X` and `dim Δ X ≤ 1` for every `Δ` and every `X`. -/
theorem dim_bounds (Δ : ResourceClass) (X : Set BitSeq) :
    0 ≤ dim Δ X ∧ dim Δ X ≤ 1 := by
  have ⟨hGbdd, hGne⟩ := galeDimSet_bddBelow_and_nonempty Δ X
  have ⟨hPbdd, hP1⟩ := predRateSet_bddBelow_and_one_mem Δ X
  refine ⟨le_csInf hGne fun s ⟨r, _, hr1, hrs, _, _, _⟩ => ?_, ?_⟩
  · rw [← hrs]
    exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hr1)
  · rw [fl05_resource_dimension_eq_prediction]
    exact csInf_le hPbdd hP1

/-- Monotonicity of resource-bounded dimension: `X ⊆ Y → dim Δ X ≤ dim Δ Y`. -/
theorem dim_mono (Δ : ResourceClass) {X Y : Set BitSeq} (hXY : X ⊆ Y) :
    dim Δ X ≤ dim Δ Y := by
  have ⟨hGbdd, _⟩ := galeDimSet_bddBelow_and_nonempty Δ X
  have ⟨_, hYne⟩ := galeDimSet_bddBelow_and_nonempty Δ Y
  exact csInf_le_csInf hGbdd hYne fun s ⟨r, d, hr1, hrs, hd, hres, hsuc⟩ =>
    ⟨r, d, hr1, hrs, hd, hres, fun S hS => hsuc S (hXY hS)⟩

/-- Monotonicity of resource-bounded measure zero: `X ⊆ Y → HasMeasureZero Δ Y → HasMeasureZero Δ X`. -/
theorem hasMeasureZero_mono (Δ : ResourceClass) {X Y : Set BitSeq} (hXY : X ⊆ Y)
    (hY : HasMeasureZero Δ Y) : HasMeasureZero Δ X := by
  obtain ⟨d, hm, hres, hsuc⟩ := hY
  exact ⟨d, hm, hres, fun S hS => hsuc S (hXY hS)⟩

/-- Resource monotonicity: `dim .p2 X ≤ dim .p X` and `dim .pspace X ≤ dim .p2 X`. -/
theorem dim_resource_antitone (X : Set BitSeq) :
    dim .pspace X ≤ dim .p2 X ∧ dim .p2 X ≤ dim .p X := by
  refine ⟨?_, ?_⟩
  · have ⟨hGbdd, _⟩ := galeDimSet_bddBelow_and_nonempty .pspace X
    have ⟨_, hne⟩ := galeDimSet_bddBelow_and_nonempty .p2 X
    exact csInf_le_csInf hGbdd hne fun s ⟨r, d, hr1, hrs, hd, hres, hsuc⟩ =>
      ⟨r, d, hr1, hrs, hd, inResource_p2_imp_pspace hres, hsuc⟩
  · have ⟨hGbdd, _⟩ := galeDimSet_bddBelow_and_nonempty .p2 X
    have ⟨_, hne⟩ := galeDimSet_bddBelow_and_nonempty .p X
    exact csInf_le_csInf hGbdd hne fun s ⟨r, d, hr1, hrs, hd, hres, hsuc⟩ =>
      ⟨r, d, hr1, hrs, hd, inResource_p_imp_p2 hres, hsuc⟩

/-- **Finite Stability (`fl05_dim_union_max`):**
For every resource class `Δ` and every `X, Y : Set BitSeq`,
`dim Δ (X ∪ Y) = max (dim Δ X) (dim Δ Y)`. -/
theorem fl05_dim_union_max (Δ : ResourceClass) (X Y : Set BitSeq) :
    dim Δ (X ∪ Y) = max (dim Δ X) (dim Δ Y) := by
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have ⟨hXbdd, hXne⟩ := galeDimSet_bddBelow_and_nonempty Δ X
    have ⟨hYbdd, hYne⟩ := galeDimSet_bddBelow_and_nonempty Δ Y
    have ⟨hUbdd, _⟩ := galeDimSet_bddBelow_and_nonempty Δ (X ∪ Y)
    obtain ⟨s₁, hs₁mem, hs₁lt⟩ := exists_lt_of_csInf_lt hXne (lt_add_of_pos_right (dim Δ X) hε)
    obtain ⟨s₂, hs₂mem, hs₂lt⟩ := exists_lt_of_csInf_lt hYne (lt_add_of_pos_right (dim Δ Y) hε)
    rcases hs₁mem with ⟨r₁, d₁, hr₁, rfl, hd₁, hres₁, hsuc₁⟩
    rcases hs₂mem with ⟨r₂, d₂, hr₂, rfl, hd₂, hres₂, hsuc₂⟩
    set r : ℚ := max r₁ r₂
    have hr₁0 : (0 : ℚ) < r₁ := lt_of_lt_of_le zero_lt_one hr₁
    have hr₂0 : (0 : ℚ) < r₂ := lt_of_lt_of_le zero_lt_one hr₂
    have hr_ge1 : (1 : ℚ) ≤ r := le_trans hr₁ (le_max_left r₁ r₂)
    have hr0 : (0 : ℚ) ≤ r := le_trans zero_le_one hr_ge1
    set d₁' : RGale := scaleRGale r₁ r d₁
    set d₂' : RGale := scaleRGale r₂ r d₂
    have hd₁' : IsRGale r d₁' := isRGale_scaleRGale hr₁0 hr0 hd₁
    have hd₂' : IsRGale r d₂' := isRGale_scaleRGale hr₂0 hr0 hd₂
    have hres₁' : InResource Δ d₁' := inResource_scaleRGale r₁ r hres₁
    have hres₂' : InResource Δ d₂' := inResource_scaleRGale r₂ r hres₂
    have hmemU : Real.logb 2 (r : ℝ) ∈ GaleDimSet Δ (X ∪ Y) := by
      refine ⟨r, mixRGale d₁' d₂', hr_ge1, rfl, isRGale_mixRGale hd₁' hd₂',
        inResource_mixRGale hres₁' hres₂', ?_⟩
      intro S hS
      apply mixRGale_succeeds_of_or hd₁' hd₂'
      rcases hS with hSX | hSY
      · left
        intro M
        obtain ⟨n, hn⟩ := hsuc₁ S hSX M
        exact ⟨n, lt_of_lt_of_le hn (scaleRGale_ge_of_le hr₁0 (le_max_left r₁ r₂) hd₁ _)⟩
      · right
        intro M
        obtain ⟨n, hn⟩ := hsuc₂ S hSY M
        exact ⟨n, lt_of_lt_of_le hn (scaleRGale_ge_of_le hr₂0 (le_max_right r₁ r₂) hd₂ _)⟩
    have hlog_max : Real.logb 2 (r : ℝ) = max (Real.logb 2 (r₁ : ℝ)) (Real.logb 2 (r₂ : ℝ)) := by
      rcases le_total r₁ r₂ with hle | hle
      · have hmax : r = r₂ := max_eq_right hle
        rw [hmax]
        have hlog_le : Real.logb 2 (r₁ : ℝ) ≤ Real.logb 2 (r₂ : ℝ) :=
          (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (Rat.cast_pos.mpr hr₁0)
            (Rat.cast_pos.mpr hr₂0)).mpr (by exact_mod_cast hle)
        exact (max_eq_right hlog_le).symm
      · have hmax : r = r₁ := max_eq_left hle
        rw [hmax]
        have hlog_le : Real.logb 2 (r₂ : ℝ) ≤ Real.logb 2 (r₁ : ℝ) :=
          (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (Rat.cast_pos.mpr hr₂0)
            (Rat.cast_pos.mpr hr₁0)).mpr (by exact_mod_cast hle)
        exact (max_eq_left hlog_le).symm
    have hleU : dim Δ (X ∪ Y) ≤ Real.logb 2 (r : ℝ) := csInf_le hUbdd hmemU
    rw [hlog_max] at hleU
    have hmax_lt : max (Real.logb 2 (r₁ : ℝ)) (Real.logb 2 (r₂ : ℝ)) ≤
        max (dim Δ X) (dim Δ Y) + ε := by
      apply max_le
      · linarith [le_max_left (dim Δ X) (dim Δ Y)]
      · linarith [le_max_right (dim Δ X) (dim Δ Y)]
    linarith
  · exact max_le (dim_mono Δ Set.subset_union_left) (dim_mono Δ Set.subset_union_right)

/-- **Measure-vs-Dimension Bridge (`fl05_dim_lt_one_implies_measure_zero`):**
Unconditionally, for every resource class `Δ` and every `X : Set BitSeq`,
`dim Δ X < 1 → HasMeasureZero Δ X`. -/
theorem fl05_dim_lt_one_implies_measure_zero (Δ : ResourceClass) (X : Set BitSeq)
    (hlt : dim Δ X < 1) : HasMeasureZero Δ X := by
  have ⟨_, hGne⟩ := galeDimSet_bddBelow_and_nonempty Δ X
  obtain ⟨s, ⟨r, d, hr1, rfl, hd, hres, hsuc⟩, hslt⟩ := exists_lt_of_csInf_lt hGne hlt
  have hr0 : (0 : ℚ) < r := lt_of_lt_of_le zero_lt_one hr1
  have hr2R : (r : ℝ) < 2 := by
    have h1 : Real.logb 2 (r : ℝ) < Real.logb 2 2 := by
      rwa [Real.logb_self_eq_one (by norm_num)]
    exact (Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2) (Rat.cast_pos.mpr hr0)
      (by norm_num)).mp h1
  have hr2 : r < 2 := by exact_mod_cast hr2R
  exact ⟨toMartingale r d, isMartingale_toMartingale hr0 hd, inResource_toMartingale r hres,
    fun S hS => rgale_lt_two_martingale_succeeds hr0 hr2 hd (hsuc S hS)⟩

/-! ## Section 7: `dim_p(P) = 0` and `dim_p(SPARSE) = 0` -/

/-- Characteristic-sequence set of `P` (`SATCertificate.InP`). -/
def ClassP : Set BitSeq :=
  { S : BitSeq | SATCertificate.InP (langOfSeq S) }

/-- Polynomial-sparsity predicate: `|L ∩ {0,1}^m| ≤ c * (m + 1) ^ k` for all lengths `m`. -/
def IsSparse (L : BinStr → Bool) : Prop :=
  ∃ c k : Nat, ∀ m : Nat, ((allWords m).filter L).length ≤ c * (m + 1) ^ k

/-- Characteristic-sequence set of `SPARSE`. -/
def ClassSPARSE : Set BitSeq :=
  { S : BitSeq | IsSparse (langOfSeq S) }

/-- Concrete `WordProg` for the `idx`-th truncated `P`-machine predictor with bias `ε ∈ (0, 1/2)`:
predicts `1/2` when `|u| < idx` or `BinaryMachine.evalCode idx (lexWord |u|) |u| = none`,
`ε` on `some false`, and `1 - ε` on `some true`. -/
def pMachinePredProg (ε : ℚ) : WordProg :=
  .ifLe (.add .len (.const 1)) .idxVal
    (.const (1 / 2))
    (.ifLe .simBMOnLexLen (.const (-1 / 2))
      (.const (1 / 2))
      (.ifLe .simBMOnLexLen (.const (1 / 2))
        (.const ε)
        (.const (1 - ε))))

/-- Exact rational evaluation of `pMachinePredProg ε` on string `u` and machine index `j`. -/
def pMachinePred (ε : ℚ) (j : Nat) (u : BinStr) : ℚ :=
  if u.length < j then 1 / 2
  else
    match BinaryMachine.evalCode j (lexWord u.length) u.length with
    | some true => 1 - ε
    | some false => ε
    | none => 1 / 2

/-- `runWordProg (pMachinePredProg ε) u j = pMachinePred ε j u`. -/
theorem runWordProg_pMachinePredProg (ε : ℚ) (u : BinStr) (j : Nat) :
    runWordProg (pMachinePredProg ε) u j = pMachinePred ε j u := by
  simp only [pMachinePredProg, pMachinePred, runWordProg]
  by_cases hlt : u.length < j
  · have hle : (u.length : ℚ) + 1 ≤ (j : ℚ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    simp [hlt, hle]
  · have hnot : ¬ ((u.length : ℚ) + 1 ≤ (j : ℚ)) := by
      intro h
      have hnat : u.length + 1 ≤ j := by exact_mod_cast h
      omega
    simp only [hlt, ite_false, hnot]
    have hcase : ∀ o : Option Bool,
        (if (match o with | some true => (1 : ℚ) | some false => 0 | none => -1) ≤ -1 / 2 then
          (1 / 2 : ℚ)
        else if (match o with | some true => (1 : ℚ) | some false => 0 | none => -1) ≤ 1 / 2 then
          ε
        else 1 - ε) =
        match o with | some true => 1 - ε | some false => ε | none => 1 / 2 := by
      rintro (_ | (_ | _)) <;> norm_num
    exact hcase (BinaryMachine.evalCode j (lexWord u.length) u.length)

/-- Linear step bound on `pMachinePredProg ε`: `stepCost ≤ 3 * u.length + 12`. -/
theorem stepCost_pMachinePredProg (ε : ℚ) (u : BinStr) (j : Nat) :
    stepCost (pMachinePredProg ε) u j ≤ 3 * u.length + 12 := by
  simp only [pMachinePredProg, stepCost]
  split_ifs <;> omega

/-- `pMachinePred ε j` is a valid predictor whenever `0 < ε < 1/2`. -/
theorem isValidPredictor_pMachinePred {ε : ℚ} (h0 : 0 < ε) (h1 : ε < 1 / 2) (j : Nat) :
    IsValidPredictor (pMachinePred ε j) := by
  intro u
  unfold pMachinePred
  split_ifs
  · norm_num
  · cases BinaryMachine.evalCode j (lexWord u.length) u.length with
    | none => norm_num
    | some b =>
        cases b <;> constructor <;> linarith

/-- The `j`-th component `r`-gale `d_j(w) = r ^ |w| * likelihood (pMachinePred ε j) w`. -/
def pMachineRGale (r ε : ℚ) (j : Nat) (w : BinStr) : ℚ :=
  rgaleOfPredictor r 1 (pMachinePred ε j) w

/-- Whenever `w.length ≤ j`, `pMachineRGale r ε j w = (r / 2) ^ w.length`. -/
theorem pMachineRGale_eq_uniform_of_le (r ε : ℚ) {j : Nat} {w : BinStr} (hw : w.length ≤ j) :
    pMachineRGale r ε j w = uniformRGale r w := by
  unfold pMachineRGale rgaleOfPredictor uniformRGale
  have hlik : likelihood (pMachinePred ε j) w = (1 / 2 : ℚ) ^ w.length := by
    induction w using List.reverseRecOn with
    | nil => simp
    | append_singleton w b ih =>
        simp only [List.length_append, List.length_singleton] at hw ⊢
        rw [likelihood_append_singleton, ih (by omega), pow_succ]
        have hpred : pMachinePred ε j w = 1 / 2 := by
          unfold pMachinePred
          simp [show w.length < j by omega]
        cases b
        · simp [bitProb, hpred]; norm_num
        · simp [bitProb, hpred]
  rw [one_mul, hlik, ← mul_pow]
  congr 1
  ring

/-- Exact finite-tail collapsed universal `P` `r`-gale:
`D(w) = ∑_{j = 0}^{|w|} (1/2)^{j + 1} d_j(w) + (1/2)^{|w| + 1} (r / 2)^{|w|}`. -/
def univPRGale (r ε : ℚ) (w : BinStr) : ℚ :=
  ((List.range (w.length + 1)).map (fun j => (1 / 2 : ℚ) ^ (j + 1) * pMachineRGale r ε j w)).sum +
    (1 / 2 : ℚ) * (1 / 2 : ℚ) ^ w.length * (r / 2) ^ w.length

/-- Concrete `WordProg` computing `univPRGale r ε` in `O((|w| + 1)^3)` steps. -/
def univPRGaleProg (r ε : ℚ) : WordProg :=
  .add
    (.sumIdxUpToLen (.mul (.powIdx (1 / 2)) (.mul (.powLen r) (.prefixProd (pMachinePredProg ε)))))
    (.mul (.mul (.const (1 / 2)) (.powLen (1 / 2))) (.powLen (r / 2)))

/-- `univPRGaleProg r ε` computes `univPRGale r ε` identically on every string `w`. -/
theorem runWordProg_univPRGaleProg (r ε : ℚ) (w : BinStr) :
    runWordProg (univPRGaleProg r ε) w 0 = univPRGale r ε w := by
  simp only [univPRGaleProg, univPRGale, runWordProg]
  congr 1
  congr 1
  apply List.map_congr_left
  intro j _
  have hfun : (fun u => runWordProg (pMachinePredProg ε) u j) = pMachinePred ε j :=
    funext fun u => runWordProg_pMachinePredProg ε u j
  rw [hfun]
  unfold pMachineRGale rgaleOfPredictor
  ring

/-- `univPRGale r ε` is `p`-computable (`InResource .p`). -/
theorem inResource_univPRGale (r ε : ℚ) : InResource .p (univPRGale r ε) := by
  refine ⟨univPRGaleProg r ε, 40, 3, runWordProg_univPRGaleProg r ε, fun w => ?_⟩
  simp only [univPRGaleProg, stepCost, resourceBoundFn]
  have hsum : ((List.range (w.length + 1)).map (fun j =>
      1 + (j + 2) + (1 + (w.length + 1) +
        (1 + ((List.range w.length).map (fun m =>
          stepCost (pMachinePredProg ε) (w.take m) j + 2)).sum)) + 1)).sum ≤
      (w.length + 1) * (20 * (w.length + 1) ^ 2) := by
    apply list_sum_map_range_le
    intro j hj
    have hjle : j ≤ w.length := Nat.lt_succ_iff.mp hj
    have hinner : ((List.range w.length).map (fun m =>
        stepCost (pMachinePredProg ε) (w.take m) j + 2)).sum ≤
        w.length * (3 * w.length + 14) := by
      apply list_sum_map_range_le
      intro m _
      have h1 := stepCost_pMachinePredProg ε (w.take m) j
      have h2 : (w.take m).length ≤ w.length := by simp
      omega
    nlinarith
  nlinarith

/-- `univPRGale r ε` is an exact strictly positive `r`-gale whenever `r > 0` and `0 < ε < 1/2`. -/
theorem isPosRGale_univPRGale {r ε : ℚ} (hr : 0 < r) (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    IsPosRGale r (univPRGale r ε) := by
  have hdj : ∀ j : Nat, IsPosRGale r (pMachineRGale r ε j) :=
    fun j => (isPosRGale_rgaleOfPredictor hr zero_lt_one (isValidPredictor_pMachinePred h0 h1 j)).1
  refine ⟨fun w => ?_, fun w => ?_⟩
  · unfold univPRGale
    have hsum_nn : 0 ≤ ((List.range (w.length + 1)).map
        (fun j => (1 / 2 : ℚ) ^ (j + 1) * pMachineRGale r ε j w)).sum := by
      apply List.sum_nonneg
      intro x hx
      rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
      exact mul_nonneg (by positivity) (le_of_lt ((hdj j).1 w))
    have htail : 0 < (1 / 2 : ℚ) * (1 / 2 : ℚ) ^ w.length * (r / 2) ^ w.length := by positivity
    linarith
  · unfold univPRGale
    simp only [List.length_append, List.length_singleton]
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hadd_sum : ∀ (l : List Nat),
        (l.map (fun j => (1 / 2 : ℚ) ^ (j + 1) * pMachineRGale r ε j (w ++ [false]))).sum +
        (l.map (fun j => (1 / 2 : ℚ) ^ (j + 1) * pMachineRGale r ε j (w ++ [true]))).sum =
        r * (l.map (fun j => (1 / 2 : ℚ) ^ (j + 1) * pMachineRGale r ε j w)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons j js ih =>
          simp only [List.map_cons, List.sum_cons]
          have hfair := (hdj j).2 w
          calc
            (1 / 2 : ℚ) ^ (j + 1) * pMachineRGale r ε j (w ++ [false]) +
                (js.map (fun j => (1 / 2 : ℚ) ^ (j + 1) * pMachineRGale r ε j (w ++ [false]))).sum +
                ((1 / 2 : ℚ) ^ (j + 1) * pMachineRGale r ε j (w ++ [true]) +
                (js.map (fun j => (1 / 2 : ℚ) ^ (j + 1) * pMachineRGale r ε j (w ++ [true]))).sum)
              = (1 / 2 : ℚ) ^ (j + 1) *
                  (pMachineRGale r ε j (w ++ [false]) + pMachineRGale r ε j (w ++ [true])) +
                ((js.map (fun j => (1 / 2 : ℚ) ^ (j + 1) * pMachineRGale r ε j (w ++ [false]))).sum +
                 (js.map (fun j => (1 / 2 : ℚ) ^ (j + 1) * pMachineRGale r ε j (w ++ [true]))).sum) := by
                ring
            _ = (1 / 2 : ℚ) ^ (j + 1) * (r * pMachineRGale r ε j w) +
                r * (js.map (fun j => (1 / 2 : ℚ) ^ (j + 1) * pMachineRGale r ε j w)).sum := by
                rw [hfair, ih]
            _ = r * ((1 / 2 : ℚ) ^ (j + 1) * pMachineRGale r ε j w +
                (js.map (fun j => (1 / 2 : ℚ) ^ (j + 1) * pMachineRGale r ε j w)).sum) := by ring
    have hmain := hadd_sum (List.range (w.length + 1))
    have hlast_fair : (1 / 2 : ℚ) ^ (w.length + 1 + 1) * pMachineRGale r ε (w.length + 1) (w ++ [false]) +
        (1 / 2 : ℚ) ^ (w.length + 1 + 1) * pMachineRGale r ε (w.length + 1) (w ++ [true]) =
        (1 / 2 : ℚ) ^ (w.length + 1 + 1) * (r * (r / 2) ^ w.length) := by
      rw [← mul_add, (hdj (w.length + 1)).2 w, pMachineRGale_eq_uniform_of_le r ε (by omega)]
      rfl
    have hpow_tail : (1 / 2 : ℚ) ^ (w.length + 1 + 1) * (r * (r / 2) ^ w.length) +
        (1 / 2 : ℚ) * (1 / 2 : ℚ) ^ (w.length + 1) * (r / 2) ^ (w.length + 1) +
        (1 / 2 : ℚ) * (1 / 2 : ℚ) ^ (w.length + 1) * (r / 2) ^ (w.length + 1) =
        r * ((1 / 2 : ℚ) * (1 / 2 : ℚ) ^ w.length * (r / 2) ^ w.length) := by
      rw [pow_succ, pow_succ, pow_succ]
      ring
    linarith

/-- Lower bound: for every `j ≤ w.length`, `(1 / 2) ^ (j + 1) * pMachineRGale r ε j w ≤ univPRGale r ε w`. -/
theorem univPRGale_ge_component {r ε : ℚ} (hr : 0 < r) (h0 : 0 < ε) (h1 : ε < 1 / 2)
    {j : Nat} {w : BinStr} (hj : j ≤ w.length) :
    (1 / 2 : ℚ) ^ (j + 1) * pMachineRGale r ε j w ≤ univPRGale r ε w := by
  have hdj : ∀ i : Nat, 0 ≤ (1 / 2 : ℚ) ^ (i + 1) * pMachineRGale r ε i w := fun i =>
    mul_nonneg (by positivity)
      (le_of_lt ((isPosRGale_rgaleOfPredictor hr zero_lt_one (isValidPredictor_pMachinePred h0 h1 i)).1.1 w))
  have hmem : ∀ (l : List Nat), j ∈ l → (∀ i ∈ l, 0 ≤ (1 / 2 : ℚ) ^ (i + 1) * pMachineRGale r ε i w) →
      (1 / 2 : ℚ) ^ (j + 1) * pMachineRGale r ε j w ≤
        (l.map (fun i => (1 / 2 : ℚ) ^ (i + 1) * pMachineRGale r ε i w)).sum := by
    intro l
    induction l with
    | nil => intro h; cases h
    | cons a as ih =>
        intro hmem hall
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hmem with rfl | htail
        · have hrest : 0 ≤ (as.map (fun i => (1 / 2 : ℚ) ^ (i + 1) * pMachineRGale r ε i w)).sum := by
            apply List.sum_nonneg
            intro x hx
            rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
            exact hall i (List.mem_cons_of_mem _ hi)
          linarith
        · have ha := hall a (List.mem_cons_self ..)
          have hrec := ih htail (fun i hi => hall i (List.mem_cons_of_mem _ hi))
          linarith
  have h1 := hmem (List.range (w.length + 1)) (List.mem_range.mpr (Nat.lt_succ_of_le hj))
    (fun i _ => hdj i)
  have htail : 0 ≤ (1 / 2 : ℚ) * (1 / 2 : ℚ) ^ w.length * (r / 2) ^ w.length := by positivity
  unfold univPRGale
  linarith

/-- For every `r > 1`, choosing `ε = (r - 1) / (2 * r)` makes `univPRGale r ε` succeed on all of `ClassP`. -/
theorem univPRGale_succeeds_on_classP {r : ℚ} (hr : 1 < r) :
    let ε : ℚ := (r - 1) / (2 * r)
    IsRGale r (univPRGale r ε) ∧ InResource .p (univPRGale r ε) ∧
      RGaleSucceedsOn (univPRGale r ε) ClassP := by
  intro ε
  have hr0 : (0 : ℚ) < r := lt_trans zero_lt_one hr
  have hε0 : 0 < ε := by dsimp [ε]; exact div_pos (by linarith) (by linarith)
  have hε1 : ε < 1 / 2 := by
    dsimp [ε]
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hα : 1 < r * (1 - ε) := by
    dsimp [ε]
    have hne : r ≠ 0 := ne_of_gt hr0
    have heq : r * (1 - (r - 1) / (2 * r)) = (r + 1) / 2 := by field_simp; ring
    rw [heq]
    linarith
  refine ⟨(isPosRGale_univPRGale hr0 hε0 hε1).toIsRGale, inResource_univPRGale r ε, ?_⟩
  intro S hS M
  obtain ⟨p, c, k, hp⟩ := hS
  set j₀ : Nat := Encodable.encode p
  obtain ⟨N₀, hN₀⟩ := exists_poly_log_le_nat c k
  set N : Nat := max N₀ j₀
  have hstep : ∀ m ≥ N,
      pMachineRGale r ε j₀ (prefixOf S (m + 1)) =
        (r * (1 - ε)) * pMachineRGale r ε j₀ (prefixOf S m) := by
    intro m hm
    rw [prefixOf_succ]
    unfold pMachineRGale rgaleOfPredictor
    simp only [List.length_append, List.length_singleton, prefixOf_length,
      likelihood_append_singleton, pow_succ]
    have hnotlt : ¬ (m < j₀) := by omega
    have htime : c * ((lexWord m).length + 1) ^ k ≤ m := by
      rw [lexWord_length]
      exact hN₀ m (le_trans (le_max_left N₀ j₀) hm)
    have heval : BinaryMachine.evalCode j₀ (lexWord m) m = some (S m) := by
      have h1 : BinaryMachine.evalCode j₀ (lexWord m) m =
          BinaryMachine.evaluate p (lexWord m) m := BinaryMachine.evalCode_encode p _ _
      rw [h1]
      have h2 := hp (lexWord m)
      have hS_eq : langOfSeq S (lexWord m) = S m := by simp [langOfSeq]
      rw [hS_eq] at h2
      exact bm_evaluate_mono p (lexWord m) htime h2
    have hbit : bitProb (pMachinePred ε j₀) (prefixOf S m) (S m) = 1 - ε := by
      have hpval : pMachinePred ε j₀ (prefixOf S m) = if S m then 1 - ε else ε := by
        unfold pMachinePred
        simp only [prefixOf_length, hnotlt, ite_false, heval]
        cases S m <;> rfl
      cases hSm : S m <;> simp [bitProb, hpval, hSm]
    rw [hbit]
    ring
  have hgrow : ∀ t : Nat,
      pMachineRGale r ε j₀ (prefixOf S (N + t)) =
        (r * (1 - ε)) ^ t * pMachineRGale r ε j₀ (prefixOf S N) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
        rw [← Nat.add_assoc, hstep (N + t) (by omega), ih, pow_succ]
        ring
  have hbase_pos : 0 < (1 / 2 : ℚ) ^ (j₀ + 1) * pMachineRGale r ε j₀ (prefixOf S N) :=
    mul_pos (by positivity)
      ((isPosRGale_rgaleOfPredictor hr0 zero_lt_one (isValidPredictor_pMachinePred hε0 hε1 j₀)).1.1 _)
  obtain ⟨t, ht⟩ := exists_pow_gt_of_one_lt hα
    (M / ((1 / 2 : ℚ) ^ (j₀ + 1) * pMachineRGale r ε j₀ (prefixOf S N)))
  refine ⟨N + t, ?_⟩
  have hcomp := univPRGale_ge_component hr0 hε0 hε1
    (j := j₀) (w := prefixOf S (N + t)) (by simp [N]; omega)
  rw [hgrow t] at hcomp
  have hmul : M < (r * (1 - ε)) ^ t * ((1 / 2 : ℚ) ^ (j₀ + 1) * pMachineRGale r ε j₀ (prefixOf S N)) :=
    (div_lt_iff₀ hbase_pos).mp ht
  linarith

/-- **`dim_p(P) = 0` (`fl05_p_dim_zero`):** The entire class `P` has `p`-dimension `0`. -/
theorem fl05_p_dim_zero : dim .p ClassP = 0 := by
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨r, hr_gt, hr_lt⟩ := exists_rat_btwn (show (1 : ℝ) < (2 : ℝ) ^ ε from by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hε)
    have hr1 : (1 : ℚ) < r := by exact_mod_cast hr_gt
    have ⟨hd, hres, hsuc⟩ := univPRGale_succeeds_on_classP hr1
    have hmem : Real.logb 2 (r : ℝ) ∈ GaleDimSet .p ClassP :=
      ⟨r, univPRGale r ((r - 1) / (2 * r)), le_of_lt hr1, rfl, hd, hres, hsuc⟩
    have ⟨hGbdd, _⟩ := galeDimSet_bddBelow_and_nonempty .p ClassP
    have hlog_lt : Real.logb 2 (r : ℝ) < ε := by
      have h := (Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2)
        (lt_trans zero_lt_one hr_gt) (Real.rpow_pos_of_pos (by norm_num) ε)).mpr hr_lt
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h
    exact le_trans (csInf_le hGbdd hmem) (by linarith)
  · exact (dim_bounds .p ClassP).1

/-- Constant-bias predictor `π_ε(w) = ε` (predicting `false` with probability `1 - ε`). -/
def sparsePredictor (ε : ℚ) : Predictor := fun _ => ε

/-- Exact likelihood formula for `sparsePredictor ε`:
`L_{π_ε}(w) = ε ^ (w.count true) * (1 - ε) ^ (w.length - w.count true)`. -/
theorem likelihood_sparsePredictor (ε : ℚ) (w : BinStr) :
    likelihood (sparsePredictor ε) w =
      ε ^ (w.count true) * (1 - ε) ^ (w.length - w.count true) := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
      rw [likelihood_append_singleton, ih]
      have hcnt : w.count true ≤ w.length := List.count_le_length
      cases b
      · have hcnt_eq : (w ++ [false]).count true = w.count true := by simp
        rw [bitProb_false, sparsePredictor, hcnt_eq, List.length_append, List.length_singleton]
        have hsub : w.length + 1 - w.count true = (w.length - w.count true) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      · have hcnt_eq : (w ++ [true]).count true = w.count true + 1 := by simp
        rw [bitProb_true, sparsePredictor, hcnt_eq, List.length_append, List.length_singleton]
        have hsub : w.length + 1 - (w.count true + 1) = w.length - w.count true := by omega
        rw [hsub, pow_succ]
        ring

/-- Helper: counting `true` bits in `prefixOf (charSeq L) n` is bounded by the sum of slice
cardinalities up to length `Nat.log 2 (n + 1)`. -/
theorem count_true_prefixOf_sparse {L : BinStr → Bool} {c k : Nat}
    (hsp : ∀ m : Nat, ((allWords m).filter L).length ≤ c * (m + 1) ^ k) (n : Nat) :
    (prefixOf (charSeq L) n).count true ≤ c * (Nat.log 2 (n + 1) + 1) ^ (k + 1) := by
  set M := Nat.log 2 (n + 1)
  have hcount_eq : (prefixOf (charSeq L) n).count true =
      ((List.range n).filter (fun i => L (lexWord i))).length := by
    unfold prefixOf charSeq
    rw [List.count_eq_length_filter, List.filter_map]
    simp [Function.comp_def]
  rw [hcount_eq]
  let mapped := ((List.range n).filter (fun i => L (lexWord i))).map lexWord
  let unionList := (List.range (M + 1)).flatMap (fun m => (allWords m).filter L)
  have hnodup : mapped.Nodup := by
    apply ((List.nodup_range).filter _).map
    intro a b hab
    have h := congrArg lexIndex hab
    simpa using h
  have hsub : ∀ w ∈ mapped, w ∈ unionList := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨i, hi, rfl⟩
    rw [List.mem_filter] at hi
    rw [List.mem_flatMap]
    refine ⟨(lexWord i).length, ?_, ?_⟩
    · rw [List.mem_range, lexWord_length]
      have hilt : i < n := List.mem_range.mp hi.1
      have hlog : Nat.log 2 (i + 1) ≤ M := Nat.log_mono_right (by omega)
      omega
    · rw [List.mem_filter, mem_allWords_iff]
      exact ⟨rfl, hi.2⟩
  have hcard : mapped.length ≤ unionList.length := by
    have h1 : mapped.toFinset.card ≤ unionList.toFinset.card :=
      Finset.card_le_card fun w hw => List.mem_toFinset.mpr (hsub w (List.mem_toFinset.mp hw))
    rw [List.toFinset_card_of_nodup hnodup] at h1
    exact le_trans h1 (List.toFinset_card_le unionList)
  have hmap_len : mapped.length = ((List.range n).filter (fun i => L (lexWord i))).length :=
    List.length_map _
  rw [← hmap_len]
  refine le_trans hcard ?_
  have hflat : unionList.length =
      ((List.range (M + 1)).map (fun m => ((allWords m).filter L).length)).sum := by
    dsimp [unionList]
    rw [List.length_flatMap]
  rw [hflat]
  have hsum : ((List.range (M + 1)).map (fun m => ((allWords m).filter L).length)).sum ≤
      (M + 1) * (c * (M + 1) ^ k) := by
    apply list_sum_map_range_le
    intro m hm
    have hmle : m ≤ M := Nat.lt_succ_iff.mp hm
    exact le_trans (hsp m) (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) k))
  have hring : (M + 1) * (c * (M + 1) ^ k) = c * (M + 1) ^ (k + 1) := by
    rw [Nat.pow_succ]; ring
  omega

/-- For every `r > 1`, the single `O(|w|)` `r`-gale `rgaleOfPredictor r 1 (sparsePredictor ε)`
with `ε = (r - 1) / (2 * r)` succeeds on EVERY sparse language simultaneously. -/
theorem sparseRGale_succeeds_on_classSPARSE {r : ℚ} (hr : 1 < r) :
    let ε : ℚ := (r - 1) / (2 * r)
    let d : RGale := rgaleOfPredictor r 1 (sparsePredictor ε)
    IsRGale r d ∧ InResource .p d ∧ RGaleSucceedsOn d ClassSPARSE := by
  intro ε d
  have hr0 : (0 : ℚ) < r := lt_trans zero_lt_one hr
  have hε0 : 0 < ε := by dsimp [ε]; exact div_pos (by linarith) (by linarith)
  have hε1 : ε < 1 / 2 := by
    dsimp [ε]
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hvalid : IsValidPredictor (sparsePredictor ε) := fun _ => by
    unfold sparsePredictor; exact ⟨hε0, by linarith⟩
  have hres : InResource .p d :=
    inResource_rgaleOfPredictor r 1 (inResource_const .p ε)
  refine ⟨(isPosRGale_rgaleOfPredictor hr0 zero_lt_one hvalid).1.toIsRGale, hres, ?_⟩
  intro S hS M
  obtain ⟨c, k, hsp⟩ := hS
  set α : ℚ := r * (1 - ε)
  have hα : 1 < α := by
    dsimp [α, ε]
    have hne : r ≠ 0 := ne_of_gt hr0
    have heq : r * (1 - (r - 1) / (2 * r)) = (r + 1) / 2 := by field_simp; ring
    rw [heq]
    linarith
  set β : ℚ := (1 - ε) / ε
  have hβ : 1 < β := by
    dsimp [β]
    rw [one_lt_div hε0]
    linarith
  obtain ⟨K, hK⟩ := exists_pow_gt_of_one_lt hα β
  set K' : Nat := K + 1
  have hK' : β ≤ α ^ K' := by
    have hle : α ^ K ≤ α ^ K' := by
      dsimp [K']; rw [pow_succ]; nlinarith [pow_pos (lt_trans zero_lt_one hα) K]
    exact le_trans (le_of_lt hK) hle
  obtain ⟨N₁, hN₁⟩ := exists_poly_log_le_nat (2 * K' * c) (k + 1)
  obtain ⟨N₂, hN₂⟩ := exists_pow_gt_of_one_lt hα M
  set n : Nat := max N₁ (2 * N₂)
  refine ⟨n, ?_⟩
  have hS_char : charSeq (langOfSeq S) = S := charSeq_langOfSeq S
  set t : Nat := (prefixOf S n).count true
  have ht_le : t ≤ c * (Nat.log 2 (n + 1) + 1) ^ (k + 1) := by
    dsimp [t]
    rw [← hS_char]
    exact count_true_prefixOf_sparse hsp n
  have h2Kt : 2 * K' * t ≤ n := by
    have h1 := hN₁ n (le_max_left N₁ (2 * N₂))
    have h2 : 2 * K' * t ≤ 2 * K' * (c * (Nat.log 2 (n + 1) + 1) ^ (k + 1)) :=
      Nat.mul_le_mul_left (2 * K') ht_le
    have h3 : 2 * K' * (c * (Nat.log 2 (n + 1) + 1) ^ (k + 1)) =
        (2 * K' * c) * (Nat.log 2 (n + 1) + 1) ^ (k + 1) := by ring
    omega
  have ht_le_n : t ≤ n := by
    have hKpos : 1 ≤ K' := by dsimp [K']; omega
    nlinarith
  have h2Kt_assoc : 2 * (K' * t) = 2 * K' * t := by ring
  have h2N2 : 2 * N₂ ≤ n := le_max_right N₁ (2 * N₂)
  have hKt_le_n : K' * t ≤ n := by omega
  have hrem_ge : N₂ ≤ n - K' * t := by omega
  have hd_eq : d (prefixOf S n) = α ^ n / β ^ t := by
    have h1m : 1 - ε ≠ 0 := by linarith
    have hεne : ε ≠ 0 := ne_of_gt hε0
    have hβne : β ^ t ≠ 0 := pow_ne_zero t (ne_of_gt (lt_trans zero_lt_one hβ))
    rw [eq_div_iff hβne]
    dsimp [d, α, β]
    unfold rgaleOfPredictor
    rw [one_mul, prefixOf_length, likelihood_sparsePredictor, prefixOf_length]
    change r ^ n * (ε ^ t * (1 - ε) ^ (n - t)) * ((1 - ε) / ε) ^ t = (r * (1 - ε)) ^ n
    have hcancel : ε ^ t * ((1 - ε) / ε) ^ t = (1 - ε) ^ t := by
      rw [← mul_pow]
      congr 1
      field_simp
    have hsplit : t + (n - t) = n := by omega
    calc
      r ^ n * (ε ^ t * (1 - ε) ^ (n - t)) * ((1 - ε) / ε) ^ t
        = r ^ n * ((ε ^ t * ((1 - ε) / ε) ^ t) * (1 - ε) ^ (n - t)) := by ring
      _ = r ^ n * ((1 - ε) ^ t * (1 - ε) ^ (n - t)) := by rw [hcancel]
      _ = r ^ n * (1 - ε) ^ (t + (n - t)) := by rw [← pow_add]
      _ = r ^ n * (1 - ε) ^ n := by rw [hsplit]
      _ = (r * (1 - ε)) ^ n := (mul_pow r (1 - ε) n).symm
  rw [hd_eq]
  have hα_pos : 0 < α := lt_trans zero_lt_one hα
  have hβ_pos : 0 < β := lt_trans zero_lt_one hβ
  have hβ_le : β ^ t ≤ α ^ (K' * t) := by
    calc
      β ^ t ≤ (α ^ K') ^ t := pow_le_pow_left₀ (le_of_lt hβ_pos) hK' t
      _ = α ^ (K' * t) := (pow_mul α K' t).symm
  have hge_rem : α ^ (n - K' * t) ≤ α ^ n / β ^ t := by
    rw [le_div_iff₀ (pow_pos hβ_pos t)]
    calc
      α ^ (n - K' * t) * β ^ t ≤ α ^ (n - K' * t) * α ^ (K' * t) :=
        mul_le_mul_of_nonneg_left hβ_le (le_of_lt (pow_pos hα_pos _))
      _ = α ^ ((n - K' * t) + K' * t) := (pow_add α _ _).symm
      _ = α ^ n := by rw [Nat.sub_add_cancel hKt_le_n]
  have hge_N2 : α ^ N₂ ≤ α ^ (n - K' * t) := pow_le_pow_right₀ (le_of_lt hα) hrem_ge
  linarith

/-- **`dim_p(SPARSE) = 0` (`fl05_sparse_dim_zero`):** Every sparse language family has `p`-dimension `0`. -/
theorem fl05_sparse_dim_zero : dim .p ClassSPARSE = 0 := by
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨r, hr_gt, hr_lt⟩ := exists_rat_btwn (show (1 : ℝ) < (2 : ℝ) ^ ε from by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hε)
    have hr1 : (1 : ℚ) < r := by exact_mod_cast hr_gt
    have ⟨hd, hres, hsuc⟩ := sparseRGale_succeeds_on_classSPARSE hr1
    have hmem : Real.logb 2 (r : ℝ) ∈ GaleDimSet .p ClassSPARSE :=
      ⟨r, rgaleOfPredictor r 1 (sparsePredictor ((r - 1) / (2 * r))),
        le_of_lt hr1, rfl, hd, hres, hsuc⟩
    have ⟨hGbdd, _⟩ := galeDimSet_bddBelow_and_nonempty .p ClassSPARSE
    have hlog_lt : Real.logb 2 (r : ℝ) < ε := by
      have h := (Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2)
        (lt_trans zero_lt_one hr_gt) (Real.rpow_pos_of_pos (by norm_num) ε)).mpr hr_lt
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h
    exact le_trans (csInf_le hGbdd hmem) (by linarith)
  · exact (dim_bounds .p ClassSPARSE).1

/-- **Combined Zero-Dimension Theorem for `P` and `SPARSE` (`fl05_p_and_sparse_dim_zero`):**
`dim_p(P) = 0`, `dim_p(SPARSE) = 0`, `dim_p(P ∪ SPARSE) = 0`, `μ_p(P) = 0`, and `μ_p(SPARSE) = 0`. -/
theorem fl05_p_and_sparse_dim_zero :
    dim .p ClassP = 0 ∧
      dim .p ClassSPARSE = 0 ∧
      dim .p (ClassP ∪ ClassSPARSE) = 0 ∧
      HasMeasureZero .p ClassP ∧
      HasMeasureZero .p ClassSPARSE := by
  have hP := fl05_p_dim_zero
  have hS := fl05_sparse_dim_zero
  refine ⟨hP, hS, ?_, fl05_dim_lt_one_implies_measure_zero .p ClassP (by linarith),
    fl05_dim_lt_one_implies_measure_zero .p ClassSPARSE (by linarith)⟩
  rw [fl05_dim_union_max, hP, hS]
  norm_num

/-! ## Section 8: `dim_p(E) = 1` and `dim_{p_2}(EXP) = 1` via Adversary Diagonalization -/

/-- Characteristic-sequence set of `E`. -/
def ClassE : Set BitSeq :=
  { S : BitSeq | InE (langOfSeq S) }

/-- Characteristic-sequence set of `EXP`. -/
def ClassEXP : Set BitSeq :=
  { S : BitSeq | InEXP (langOfSeq S) }

/-- Inclusions `ClassP ⊆ ClassE ⊆ ClassEXP`. -/
theorem classP_subset_classE_subset_classEXP :
    ClassP ⊆ ClassE ∧ ClassE ⊆ ClassEXP :=
  ⟨fun _ h => satInP_imp_inE h, fun _ h => inE_imp_inEXP h⟩

/-- For any `p`-computable `r`-gale `d`, its greedy adversary language belongs to `InE`. -/
theorem advSeq_inE_of_inResource_p {d : RGale} (hd : InResource .p d) :
    advSeq d ∈ ClassE := by
  obtain ⟨pg, c, k, hrun, hcost⟩ := hd
  refine ⟨.advDiag pg, c + k + 5, fun x => ?_⟩
  have hfun : (fun u => runWordProg pg u 0) = d := funext hrun
  have hcost_le : stepCost (.advDiag pg) x 0 ≤ 2 ^ ((c + k + 5) * (x.length + 2)) := by
    simp only [stepCost]
    set N := lexIndex x
    have hN_lt : N < 2 ^ (x.length + 1) := lexIndex_lt_two_pow x
    have hsum : ((List.range (N + 1)).map (fun j =>
        let u := advPrefix (fun v => runWordProg pg v 0) j
        stepCost pg (u ++ [false]) 0 + stepCost pg (u ++ [true]) 0 + j + 2)).sum ≤
        (N + 1) * (2 * c * (N + 2) ^ k + N + 2) := by
      apply list_sum_map_range_le
      intro j hj
      have hjle : j ≤ N := Nat.lt_succ_iff.mp hj
      have h0 := hcost (advPrefix (fun v => runWordProg pg v 0) j ++ [false])
      have h1 := hcost (advPrefix (fun v => runWordProg pg v 0) j ++ [true])
      simp only [List.length_append, List.length_singleton, advPrefix_length, resourceBoundFn] at h0 h1
      have hpow : (j + 1 + 1) ^ k ≤ (N + 2) ^ k := Nat.pow_le_pow_left (by omega) k
      have h0' : stepCost pg (advPrefix (fun v => runWordProg pg v 0) j ++ [false]) 0 ≤
          c * (N + 2) ^ k := le_trans h0 (Nat.mul_le_mul_left c hpow)
      have h1' : stepCost pg (advPrefix (fun v => runWordProg pg v 0) j ++ [true]) 0 ≤
          c * (N + 2) ^ k := le_trans h1 (Nat.mul_le_mul_left c hpow)
      have h2m : 2 * c * (N + 2) ^ k = c * (N + 2) ^ k + c * (N + 2) ^ k := by ring
      dsimp only
      omega
    have hN2 : N + 2 ≤ 2 ^ (x.length + 2) := by
      have h2 : 2 ^ (x.length + 2) = 2 * 2 ^ (x.length + 1) := by rw [Nat.pow_succ]; ring
      have hp : 1 ≤ 2 ^ (x.length + 1) := Nat.one_le_pow _ _ (by omega)
      omega
    have h2c : 2 * c + 2 ≤ 2 ^ (c + 2) := by
      have hc : c + 1 ≤ 2 ^ (c + 1) := Nat.le_of_lt Nat.lt_two_pow_self
      rw [Nat.pow_succ]
      omega
    have hbound1 : 1 + (N + 1) * (2 * c * (N + 2) ^ k + N + 2) ≤
        (2 * c + 2) * (N + 2) ^ (k + 2) := by
      have hp1 : 1 ≤ (N + 2) ^ k := Nat.one_le_pow _ _ (by omega)
      have hinner : 2 * c * (N + 2) ^ k + (N + 2) ≤ (2 * c + 1) * ((N + 2) ^ k * (N + 2)) := by
        have h1 : 2 * c * (N + 2) ^ k ≤ 2 * c * ((N + 2) ^ k * (N + 2)) :=
          Nat.mul_le_mul_left (2 * c) (Nat.le_mul_of_pos_right _ (by omega))
        have h2 : N + 2 ≤ (N + 2) ^ k * (N + 2) := Nat.le_mul_of_pos_left _ (by omega)
        have h3 : (2 * c + 1) * ((N + 2) ^ k * (N + 2)) =
            2 * c * ((N + 2) ^ k * (N + 2)) + (N + 2) ^ k * (N + 2) := by ring
        omega
      have hprod : (N + 1) * (2 * c * (N + 2) ^ k + N + 2) ≤
          (N + 2) * ((2 * c + 1) * ((N + 2) ^ k * (N + 2))) :=
        Nat.mul_le_mul (Nat.le_succ _) (by omega)
      have hpow : (N + 2) ^ (k + 2) = (N + 2) * ((N + 2) ^ k * (N + 2)) := by
        rw [Nat.pow_succ, Nat.pow_succ]; ring
      have h1le : 1 ≤ (N + 2) * ((N + 2) ^ k * (N + 2)) := by
        have h := Nat.one_le_pow (k + 2) (N + 2) (by omega); rw [hpow] at h; exact h
      rw [hpow]
      have hmul : (2 * c + 2) * ((N + 2) * ((N + 2) ^ k * (N + 2))) =
          (N + 2) * ((2 * c + 1) * ((N + 2) ^ k * (N + 2))) + (N + 2) * ((N + 2) ^ k * (N + 2)) := by
        ring
      omega
    have hbound2 : (2 * c + 2) * (N + 2) ^ (k + 2) ≤
        2 ^ (c + 2) * 2 ^ ((x.length + 2) * (k + 2)) := by
      apply Nat.mul_le_mul h2c
      calc
        (N + 2) ^ (k + 2) ≤ (2 ^ (x.length + 2)) ^ (k + 2) := Nat.pow_le_pow_left hN2 _
        _ = 2 ^ ((x.length + 2) * (k + 2)) := (Nat.pow_mul _ _ _).symm
    have hbound3 : 2 ^ (c + 2) * 2 ^ ((x.length + 2) * (k + 2)) ≤
        2 ^ ((c + k + 5) * (x.length + 2)) := by
      rw [← Nat.pow_add]
      apply Nat.pow_le_pow_right (by omega)
      nlinarith
    exact le_trans (Nat.add_le_add_left hsum 1) (le_trans hbound1 (le_trans hbound2 hbound3))
  simp only [evalWordBool, evalWordProg, hcost_le, ite_true, Option.map_some, runWordProg, hfun,
    langOfSeq]
  cases advSeq d (lexIndex x) <;> decide

/-- For any `p_2`-computable `r`-gale `d`, its greedy adversary language belongs to `InEXP`. -/
theorem advSeq_inEXP_of_inResource_p2 {d : RGale} (hd : InResource .p2 d) :
    advSeq d ∈ ClassEXP := by
  obtain ⟨pg, c, k, hrun, hcost⟩ := hd
  refine ⟨.advDiag pg, c + 2 * k + 4, fun x => ?_⟩
  have hfun : (fun u => runWordProg pg u 0) = d := funext hrun
  have hcost_le : stepCost (.advDiag pg) x 0 ≤ 2 ^ ((x.length + 2) ^ (c + 2 * k + 4)) := by
    simp only [stepCost]
    set N := lexIndex x
    have hN_lt : N < 2 ^ (x.length + 1) := lexIndex_lt_two_pow x
    have hN2 : N + 2 ≤ 2 ^ (x.length + 2) := by
      have h2 : 2 ^ (x.length + 2) = 2 * 2 ^ (x.length + 1) := by rw [Nat.pow_succ]; ring
      have hp : 1 ≤ 2 ^ (x.length + 1) := Nat.one_le_pow _ _ (by omega)
      omega
    have hlogN : Nat.log 2 (N + 3) + 1 ≤ x.length + 4 := by
      have hlt : N + 3 < 2 ^ (x.length + 3) := by
        have h3 : 2 ^ (x.length + 3) = 4 * 2 ^ (x.length + 1) := by
          rw [Nat.pow_succ, Nat.pow_succ]; ring
        have hp : 1 ≤ 2 ^ (x.length + 1) := Nat.one_le_pow _ _ (by omega)
        omega
      have hl : Nat.log 2 (N + 3) < x.length + 3 := Nat.log_lt_of_lt_pow (by omega) hlt
      omega
    set E := c * (x.length + 4) ^ k
    have hsum : ((List.range (N + 1)).map (fun j =>
        let u := advPrefix (fun v => runWordProg pg v 0) j
        stepCost pg (u ++ [false]) 0 + stepCost pg (u ++ [true]) 0 + j + 2)).sum ≤
        (N + 1) * (2 * 2 ^ E + N + 2) := by
      apply list_sum_map_range_le
      intro j hj
      have hjle : j ≤ N := Nat.lt_succ_iff.mp hj
      have h0 := hcost (advPrefix (fun v => runWordProg pg v 0) j ++ [false])
      have h1 := hcost (advPrefix (fun v => runWordProg pg v 0) j ++ [true])
      simp only [List.length_append, List.length_singleton, advPrefix_length, resourceBoundFn] at h0 h1
      have hlj : Nat.log 2 (j + 1 + 2) + 1 ≤ x.length + 4 :=
        le_trans (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1) hlogN
      have hpow : 2 ^ (c * (Nat.log 2 (j + 1 + 2) + 1) ^ k) ≤ 2 ^ E :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlj k))
      dsimp only
      omega
    have hN_pow : N + 2 ≤ 2 ^ (x.length + 2) := hN2
    have hterm : 1 + (N + 1) * (2 * 2 ^ E + N + 2) ≤ 2 ^ (E + 2 * (x.length + 2) + 3) := by
      have h2E : 1 ≤ 2 ^ E := Nat.one_le_pow _ _ (by omega)
      have h2x : 1 ≤ 2 ^ (x.length + 2) := Nat.one_le_pow _ _ (by omega)
      have hle1 : 2 * 2 ^ E + N + 2 ≤ 3 * (2 ^ E * 2 ^ (x.length + 2)) := by nlinarith
      have hle2 : 1 + (N + 1) * (2 * 2 ^ E + N + 2) ≤
          4 * (2 ^ (x.length + 2) * (2 ^ E * 2 ^ (x.length + 2))) := by nlinarith
      have hexp : 2 ^ (E + 2 * (x.length + 2) + 3) =
          8 * (2 ^ (x.length + 2) * (2 ^ E * 2 ^ (x.length + 2))) := by
        rw [Nat.pow_add, Nat.pow_add, Nat.two_mul, Nat.pow_add]
        ring
      omega
    refine le_trans (le_trans (Nat.add_le_add_left hsum 1) hterm) ?_
    apply Nat.pow_le_pow_right (by omega)
    set m := x.length + 2
    have hm2 : 2 ≤ m := by omega
    have hx4 : x.length + 4 ≤ 2 * m := by omega
    have hE_le : E ≤ c * 2 ^ k * m ^ k := by
      dsimp [E]
      calc
        c * (x.length + 4) ^ k ≤ c * (2 * m) ^ k :=
          Nat.mul_le_mul_left c (Nat.pow_le_pow_left hx4 k)
        _ = c * (2 ^ k * m ^ k) := by rw [Nat.mul_pow]
        _ = c * 2 ^ k * m ^ k := by ring
    have hc2 : c * 2 ^ k ≤ m ^ (c + k) := by
      have hc : c ≤ m ^ c := le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left hm2 c)
      have hk : 2 ^ k ≤ m ^ k := Nat.pow_le_pow_left hm2 k
      calc
        c * 2 ^ k ≤ m ^ c * m ^ k := Nat.mul_le_mul hc hk
        _ = m ^ (c + k) := (Nat.pow_add m c k).symm
    have hE2 : E ≤ m ^ (c + 2 * k) := by
      calc
        E ≤ c * 2 ^ k * m ^ k := hE_le
        _ ≤ m ^ (c + k) * m ^ k := Nat.mul_le_mul_right _ hc2
        _ = m ^ (c + k + k) := (Nat.pow_add m _ _).symm
        _ = m ^ (c + 2 * k) := by congr 1; omega
    have hpow_c : m ^ (c + 2 * k + 4) = m ^ (c + 2 * k) * (m * m * m * m) := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]; ring
    have hbase : 1 ≤ m ^ (c + 2 * k) := Nat.one_le_pow _ _ (by omega)
    have hm2sq : 4 ≤ m * m := by nlinarith
    have hm3cu : 4 * m ≤ m * m * m := by nlinarith
    have hm4' : 4 * m + 4 ≤ m * m * m * m := by nlinarith
    have h1 : m ^ (c + 2 * k) + (4 * m + 3) ≤ m ^ (c + 2 * k) * (m * m * m * m) := by
      have hm1 : 1 * (4 * m + 3) ≤ m ^ (c + 2 * k) * (4 * m + 3) :=
        Nat.mul_le_mul_right _ hbase
      have hm2' : m ^ (c + 2 * k) * 1 + m ^ (c + 2 * k) * (4 * m + 3) =
          m ^ (c + 2 * k) * (4 * m + 4) := by ring
      have hmul := Nat.mul_le_mul_left (m ^ (c + 2 * k)) hm4'
      omega
    rw [hpow_c]
    omega
  simp only [evalWordBool, evalWordProg, hcost_le, ite_true, Option.map_some, runWordProg, hfun,
    langOfSeq]
  cases advSeq d (lexIndex x) <;> decide

/-- For any `p`-computable `r`-gale `d`, its half-density adversary language belongs to `InE`. -/
theorem halfAdvSeq_inE_of_inResource_p {d : RGale} (hd : InResource .p d) :
    halfAdvSeq d ∈ ClassE := by
  obtain ⟨pg, c, k, hrun, hcost⟩ := hd
  refine ⟨.halfAdvDiag pg, c + k + 5, fun x => ?_⟩
  have hfun : (fun u => runWordProg pg u 0) = d := funext hrun
  have hcost_le : stepCost (.halfAdvDiag pg) x 0 ≤ 2 ^ ((c + k + 5) * (x.length + 2)) := by
    simp only [stepCost]
    set N := lexIndex x
    have hN_lt : N < 2 ^ (x.length + 1) := lexIndex_lt_two_pow x
    have hsum : ((List.range (N + 1)).map (fun j =>
        let u := halfAdvPrefix (fun v => runWordProg pg v 0) j
        stepCost pg (u ++ [false]) 0 + stepCost pg (u ++ [true]) 0 + j + 2)).sum ≤
        (N + 1) * (2 * c * (N + 2) ^ k + N + 2) := by
      apply list_sum_map_range_le
      intro j hj
      have hjle : j ≤ N := Nat.lt_succ_iff.mp hj
      have h0 := hcost (halfAdvPrefix (fun v => runWordProg pg v 0) j ++ [false])
      have h1 := hcost (halfAdvPrefix (fun v => runWordProg pg v 0) j ++ [true])
      simp only [List.length_append, List.length_singleton, halfAdvPrefix_length,
        resourceBoundFn] at h0 h1
      have hpow : (j + 1 + 1) ^ k ≤ (N + 2) ^ k := Nat.pow_le_pow_left (by omega) k
      have h0' : stepCost pg (halfAdvPrefix (fun v => runWordProg pg v 0) j ++ [false]) 0 ≤
          c * (N + 2) ^ k := le_trans h0 (Nat.mul_le_mul_left c hpow)
      have h1' : stepCost pg (halfAdvPrefix (fun v => runWordProg pg v 0) j ++ [true]) 0 ≤
          c * (N + 2) ^ k := le_trans h1 (Nat.mul_le_mul_left c hpow)
      have h2m : 2 * c * (N + 2) ^ k = c * (N + 2) ^ k + c * (N + 2) ^ k := by ring
      dsimp only
      omega
    have hN2 : N + 2 ≤ 2 ^ (x.length + 2) := by
      have h2 : 2 ^ (x.length + 2) = 2 * 2 ^ (x.length + 1) := by rw [Nat.pow_succ]; ring
      have hp : 1 ≤ 2 ^ (x.length + 1) := Nat.one_le_pow _ _ (by omega)
      omega
    have h2c : 2 * c + 2 ≤ 2 ^ (c + 2) := by
      have hc : c + 1 ≤ 2 ^ (c + 1) := Nat.le_of_lt Nat.lt_two_pow_self
      rw [Nat.pow_succ]
      omega
    have hbound1 : 1 + (N + 1) * (2 * c * (N + 2) ^ k + N + 2) ≤
        (2 * c + 2) * (N + 2) ^ (k + 2) := by
      have hp1 : 1 ≤ (N + 2) ^ k := Nat.one_le_pow _ _ (by omega)
      have hinner : 2 * c * (N + 2) ^ k + (N + 2) ≤ (2 * c + 1) * ((N + 2) ^ k * (N + 2)) := by
        have h1 : 2 * c * (N + 2) ^ k ≤ 2 * c * ((N + 2) ^ k * (N + 2)) :=
          Nat.mul_le_mul_left (2 * c) (Nat.le_mul_of_pos_right _ (by omega))
        have h2 : N + 2 ≤ (N + 2) ^ k * (N + 2) := Nat.le_mul_of_pos_left _ (by omega)
        have h3 : (2 * c + 1) * ((N + 2) ^ k * (N + 2)) =
            2 * c * ((N + 2) ^ k * (N + 2)) + (N + 2) ^ k * (N + 2) := by ring
        omega
      have hprod : (N + 1) * (2 * c * (N + 2) ^ k + N + 2) ≤
          (N + 2) * ((2 * c + 1) * ((N + 2) ^ k * (N + 2))) :=
        Nat.mul_le_mul (Nat.le_succ _) (by omega)
      have hpow : (N + 2) ^ (k + 2) = (N + 2) * ((N + 2) ^ k * (N + 2)) := by
        rw [Nat.pow_succ, Nat.pow_succ]; ring
      have h1le : 1 ≤ (N + 2) * ((N + 2) ^ k * (N + 2)) := by
        have h := Nat.one_le_pow (k + 2) (N + 2) (by omega); rw [hpow] at h; exact h
      rw [hpow]
      have hmul : (2 * c + 2) * ((N + 2) * ((N + 2) ^ k * (N + 2))) =
          (N + 2) * ((2 * c + 1) * ((N + 2) ^ k * (N + 2))) + (N + 2) * ((N + 2) ^ k * (N + 2)) := by
        ring
      omega
    have hbound2 : (2 * c + 2) * (N + 2) ^ (k + 2) ≤
        2 ^ (c + 2) * 2 ^ ((x.length + 2) * (k + 2)) := by
      apply Nat.mul_le_mul h2c
      calc
        (N + 2) ^ (k + 2) ≤ (2 ^ (x.length + 2)) ^ (k + 2) := Nat.pow_le_pow_left hN2 _
        _ = 2 ^ ((x.length + 2) * (k + 2)) := (Nat.pow_mul _ _ _).symm
    have hbound3 : 2 ^ (c + 2) * 2 ^ ((x.length + 2) * (k + 2)) ≤
        2 ^ ((c + k + 5) * (x.length + 2)) := by
      rw [← Nat.pow_add]
      apply Nat.pow_le_pow_right (by omega)
      nlinarith
    exact le_trans (Nat.add_le_add_left hsum 1) (le_trans hbound1 (le_trans hbound2 hbound3))
  simp only [evalWordBool, evalWordProg, hcost_le, ite_true, Option.map_some, runWordProg, hfun,
    langOfSeq]
  cases halfAdvSeq d (lexIndex x) <;> decide

/-- **Dimension One for `E` and `EXP` (`fl05_exp_dim_one`):**
`dim_p(E) = 1`, `dim_{p_2}(EXP) = 1`, `¬ HasMeasureZero .p ClassE`, and
`¬ HasMeasureZero .p2 ClassEXP`. -/
theorem fl05_exp_dim_one :
    dim .p ClassE = 1 ∧
      dim .p2 ClassEXP = 1 ∧
      ¬ HasMeasureZero .p ClassE ∧
      ¬ HasMeasureZero .p2 ClassEXP := by
  have hE_not_mz : ¬ HasMeasureZero .p ClassE := by
    rintro ⟨d, hm, hres, hsuc⟩
    exact advSeq_not_succeeds (by norm_num) (by norm_num) hm
      (hsuc (advSeq d) (advSeq_inE_of_inResource_p hres))
  have hEXP_not_mz : ¬ HasMeasureZero .p2 ClassEXP := by
    rintro ⟨d, hm, hres, hsuc⟩
    exact advSeq_not_succeeds (by norm_num) (by norm_num) hm
      (hsuc (advSeq d) (advSeq_inEXP_of_inResource_p2 hres))
  have hE_ge : 1 ≤ dim .p ClassE := by
    by_contra hlt
    exact hE_not_mz (fl05_dim_lt_one_implies_measure_zero .p ClassE (not_le.mp hlt))
  have hEXP_ge : 1 ≤ dim .p2 ClassEXP := by
    by_contra hlt
    exact hEXP_not_mz (fl05_dim_lt_one_implies_measure_zero .p2 ClassEXP (not_le.mp hlt))
  exact ⟨le_antisymm (dim_bounds .p ClassE).2 hE_ge,
    le_antisymm (dim_bounds .p2 ClassEXP).2 hEXP_ge,
    hE_not_mz, hEXP_not_mz⟩

end PNP.FL05ResourceDimensionAndCompEquivCore
