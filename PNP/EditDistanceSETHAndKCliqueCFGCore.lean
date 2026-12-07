/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.IPZSparsificationCore
import PNP.IPZSERFReductionsAndETHSETH
import PNP.Val75CNFNonAssocClosureCore
import PNP.Lee02BMMToCFGParsingTheorem

/-!
# `SETH` Hardness of `OV`, Edit Distance, `LCS`, and `k`-Clique Hardness of `O(n^{ω-ε})` CFG Parsing

This module formalizes the quadratic `SETH` lower bounds for Orthogonal Vectors (`OV`),
Levenshtein Edit Distance (`BI '15`), and Longest Common Subsequence (`LCS`, `ABW '15`), together
with the constant-size-grammar `k`-Clique to Context-Free Grammar parsing reduction
(`ABW '15` / `ABW '18`) and its contrast with Lee (`2002`):

1. **`k`-SAT to Orthogonal Vectors (`ksatToOV`, `ov_not_subquadratic_of_seth`):**
   - Splits `n`-variable `k`-CNF formulas into halves `n₁ = n / 2` and `n₂ = n - n₁` (`N = 2^n₂`),
     encoding clause non-satisfaction into `d = m + 1` Boolean coordinates with a dedicated
     terminator coordinate ensuring dummy slots (`a ≥ 2^n₁`) never produce false orthogonal pairs.
   - Proves `ov_not_subquadratic_of_seth`: an `O(N^{2 - 1/b} · poly(d))` decider for `ovProblem`
     plus `O(N · d)` reduction breaks `SETH` at exponent `(2b - 1) / (2b)`.
2. **Backurs–Indyk `OV → EditDistance` (`BI '15`, `STOC '15` / `SICOMP '18`):**
   - Defines exact edit distance `editDist` via `editDistDP` (`editDist_le_iff_exists_aligned`) together
     with alignment splitting, disjoint-symbol lower bounds (`editAligned_disjoint_le`), unused
     prefix/suffix stripping, and match-budget inequalities.
   - Proves the concrete **`ED = 4 + 2 · ⟨u, v⟩` `decide` witness** over all `16` Boolean vector
     pairs at `d = 2` (`ed_vector_gadget_d2_witness`), and proves the general `N, d` padded
     pattern-matching reduction `ovToEditDist` (`editDist_ovToEditDist_le_iff`), yielding
     `editDistance_not_subquadratic_of_seth`.
3. **Abboud–Backurs–Vassilevska Williams `OV → LCS` (`ABW '15`, `FOCS '15`):**
   - Formalizes `lcsLen`, `lcsRowStep`, `editDistNoSub`, the exact duality
     `editDistNoSub xs ys + 2 * lcsLen xs ys = xs.length + ys.length`, concrete `d = 2` `decide`
     witness (`lcs_vector_gadget_d2_witness`), and the general `N, d` `U_pad` reduction
     `ovToLCS` (`lcs_not_subquadratic_of_seth`).
4. **Constant-Size-Grammar `k`-Clique to CFG Parsing (`ABW '15`, `FOCS '15` / `SICOMP '18`):**
   - Constructs constant-size `abwGrammar : CNFGrammar (Fin 16) (Fin 69)` (`ruleCount = 147`) encoding
     tripartite `r`-Clique (`accepts_abwGrammar_iff_hasTripartiteRClique`) with `K₃`/`P₃` and
     `fastValiantComplete` witnesses, contrasting `O(|w|^{ω - ε})` with `lee02_poly_grammar_threshold` (`|G| = Θ(m²)`).

We credit and build complementary to https://github.com/cslib-community/cslib-frontier
(`EditDistance/*` `O(n²)` DP and `FineGrained/{OrthogonalVectors,CliqueGrouping}.lean`).
-/

namespace PNP.EditDistanceSETHAndKCliqueCFGCore

open scoped BigOperators
open PNP.IPZSparsificationCore
open PNP.IPZSERFReductionsAndETHSETH
open PNP.Val75CNFNonAssocClosureCore
open PNP.Val75SubcubicDivideConquerCore (valiantPow2Exp le_pow_valiantPow2Exp)
open PNP.Lee02BMMToCFGParsingTheorem

/-! ## Section 1: `k`-SAT to Orthogonal Vectors (`Williams '05`, `SETH` Lower Bound) -/
/-- Orthogonal Vectors predicate on two `N`-lists of `d`-dimensional Boolean vectors:
there exist `i, j : Fin N` whose bitwise inner product is zero. -/
def HasOrthogonalPair {N d : ℕ} (U V : Fin N → Fin d → Bool) : Prop :=
  ∃ i j : Fin N, ∀ c : Fin d, !(U i c && V j c) = true
instance {N d : ℕ} (U V : Fin N → Fin d → Bool) : Decidable (HasOrthogonalPair U V) :=
  inferInstanceAs (Decidable (∃ i j : Fin N, ∀ c : Fin d, !(U i c && V j c) = true))
/-- Orthogonal Vectors as a parameterized problem: `param` is list length `N`, and `size` is the
ambient dimension `d` (so `HasSubquadraticTime` expresses `O(N^{2 - 1/b} · poly(d))`). -/
def ovProblem : ParamProblem where
  Inst := Σ N d : ℕ, (Fin N → Fin d → Bool) × (Fin N → Fin d → Bool)
  param x := x.1; size x := x.2.1; Yes x := HasOrthogonalPair x.2.2.1 x.2.2.2
/-- Polynomial subquadratic running time `O((param + 1)^{2 - 1/b} · (size + 1)^c)` (`b ≥ 2`):
for `ovProblem`, this is `O(N^{2 - 1/b} · poly(d))`; for string problems (`size = 1`), `O(n^{2 - 1/b})`. -/
def HasSubquadraticTime (M : TimeModel) (P : ParamProblem) : Prop :=
  ∃ b K c : ℕ, 2 ≤ b ∧
    ∃ T : P.Inst → ℕ, (∀ x, T x ^ b ≤ K * (P.param x + 1) ^ (2 * b - 1) * (P.size x + 1) ^ c) ∧ M.Decides P T
/-- Decode a partial assignment on `m` variables from the low `m` bits of `a`. -/
def partialAssign (m a : ℕ) : Fin m → Bool := fun v => (a / 2 ^ v.val) % 2 == 1
/-- Stitch two half-assignments on `[0, n₁)` and `[n₁, n)` into an assignment on `Fin n`. -/
def stitchAssign (n n₁ : ℕ) (σ₁ : Fin n₁ → Bool) (σ₂ : Fin (n - n₁) → Bool) : Fin n → Bool :=
  fun v => if hv : v.val < n₁ then σ₁ ⟨v.val, hv⟩ else σ₂ ⟨v.val - n₁, by omega⟩
/-- Low half of an assignment on `Fin n` (`hn₁ : n₁ ≤ n`). -/
def splitLow {n n₁ : ℕ} (hn₁ : n₁ ≤ n) (τ : Fin n → Bool) : Fin n₁ → Bool :=
  fun v => τ ⟨v.val, lt_of_lt_of_le v.isLt hn₁⟩
/-- High half of an assignment on `Fin n`. -/
def splitHigh (n n₁ : ℕ) (τ : Fin n → Bool) : Fin (n - n₁) → Bool := fun v => τ ⟨n₁ + v.val, by omega⟩
private theorem stitchAssign_split {n n₁ : ℕ} (hn₁ : n₁ ≤ n) (τ : Fin n → Bool) :
    stitchAssign n n₁ (splitLow hn₁ τ) (splitHigh n n₁ τ) = τ := by
  ext v; dsimp only [stitchAssign, splitLow, splitHigh]; split_ifs with hv
  · rfl
  · exact congrArg τ (Fin.ext (by dsimp; omega))
/-- Encode a function `f : Fin m → Bool` into a natural number `< 2 ^ m`. -/
def encodeAssign : ∀ {m : ℕ}, (Fin m → Bool) → ℕ
  | 0, _ => 0
  | m + 1, σ => encodeAssign (fun i : Fin m => σ ⟨i.val, by omega⟩) + if σ ⟨m, Nat.lt_succ_self m⟩ then 2 ^ m else 0
private theorem encodeAssign_lt_pow : ∀ {m : ℕ} (σ : Fin m → Bool), encodeAssign σ < 2 ^ m
  | 0, _ => by simp [encodeAssign]
  | m + 1, σ => by
      have ih := encodeAssign_lt_pow (fun i : Fin m => σ ⟨i.val, by omega⟩)
      dsimp only [encodeAssign]; rw [pow_succ']; split_ifs <;> omega
private theorem partialAssign_encodeAssign :
    ∀ {m : ℕ} (σ : Fin m → Bool) (i : Fin m), partialAssign m (encodeAssign σ) i = σ i
  | 0, _, i => Fin.elim0 i
  | m + 1, σ, i => by
      dsimp only [partialAssign, encodeAssign]; set lo := encodeAssign (fun j : Fin m => σ ⟨j.val, by omega⟩)
      have hlo : lo < 2 ^ m := encodeAssign_lt_pow _
      by_cases hi : i.val < m
      · have ih := partialAssign_encodeAssign (fun j : Fin m => σ ⟨j.val, by omega⟩) ⟨i.val, hi⟩
        dsimp only [partialAssign] at ih; split_ifs with hmsb
        · obtain ⟨r, _⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hi)
          have hdiv : (2 ^ m) / 2 ^ i.val % 2 = 0 := by
            rw [congrArg (2 ^ ·) (by omega : m = i.val + 1 + r), pow_add, pow_add, Nat.mul_assoc,
              Nat.mul_div_cancel_left _ (pow_pos (by omega) _), pow_succ', Nat.mul_assoc, Nat.mul_mod_right]
          rw [Nat.add_div_of_dvd_left (Nat.pow_dvd_pow 2 hi.le), Nat.add_mod, hdiv, Nat.add_zero, Nat.mod_mod]; exact ih
        · rw [Nat.add_zero]; exact ih
      · have hieqFin : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (show i.val = m by have := i.isLt; omega)
        subst hieqFin; dsimp only [Fin.val_mk]; split_ifs with hmsb
        · rw [Nat.add_div_of_dvd_left (dvd_refl _), Nat.div_eq_of_lt hlo, Nat.zero_add,
            Nat.div_self (pow_pos (by omega) m)]; simp [hmsb]
        · rw [Nat.add_zero, Nat.div_eq_of_lt hlo]; simp [Bool.eq_false_iff.mpr hmsb]
private theorem partialAssign_encodeAssign_fun {m : ℕ} (σ : Fin m → Bool) :
    partialAssign m (encodeAssign σ) = σ := funext (partialAssign_encodeAssign σ)
/-- Left half coordinate indicator: `true` iff partial assignment `σ₁` does NOT satisfy any
literal of clause `C` whose variable lies in `[0, n₁)`. -/
def leftClauseUnsat (n n₁ : ℕ) (σ₁ : Fin n₁ → Bool) (C : Clause n) : Bool :=
  !decide (∃ l ∈ C, ∃ hv : l.var.val < n₁, σ₁ ⟨l.var.val, hv⟩ = l.val)
/-- Right half coordinate indicator: `true` iff partial assignment `σ₂` does NOT satisfy any
literal of clause `C` whose variable lies in `[n₁, n)`. -/
def rightClauseUnsat (n n₁ : ℕ) (σ₂ : Fin (n - n₁) → Bool) (C : Clause n) : Bool :=
  !decide (∃ l ∈ C, ∃ hv : n₁ ≤ l.var.val, σ₂ ⟨l.var.val - n₁, by omega⟩ = l.val)
private theorem left_or_right_clause_sat (n n₁ : ℕ) (σ₁ : Fin n₁ → Bool) (σ₂ : Fin (n - n₁) → Bool) (C : Clause n) :
    clauseHolds (stitchAssign n n₁ σ₁ σ₂) C ↔ !(leftClauseUnsat n n₁ σ₁ C && rightClauseUnsat n n₁ σ₂ C) = true := by
  have hiff : (∃ l ∈ C, stitchAssign n n₁ σ₁ σ₂ l.var = l.val) ↔
      ((∃ l ∈ C, ∃ hv : l.var.val < n₁, σ₁ ⟨l.var.val, hv⟩ = l.val) ∨
       (∃ l ∈ C, ∃ hv : n₁ ≤ l.var.val, σ₂ ⟨l.var.val - n₁, by omega⟩ = l.val)) := by
    constructor
    · rintro ⟨l, hl, hσ⟩; by_cases hv : l.var.val < n₁
      · exact Or.inl ⟨l, hl, hv, by simpa [stitchAssign, hv] using hσ⟩
      · exact Or.inr ⟨l, hl, Nat.le_of_not_lt hv, by simpa [stitchAssign, hv] using hσ⟩
    · rintro (⟨l, hl, hv, hσ⟩ | ⟨l, hl, hv, hσ⟩)
      · exact ⟨l, hl, by simpa [stitchAssign, hv] using hσ⟩
      · have hlt : ¬ l.var.val < n₁ := Nat.not_lt.mpr hv; exact ⟨l, hl, by simpa [stitchAssign, hlt] using hσ⟩
  dsimp only [clauseHolds, leftClauseUnsat, rightClauseUnsat]; rw [hiff]
  by_cases hL : ∃ l ∈ C, ∃ hv : l.var.val < n₁, σ₁ ⟨l.var.val, hv⟩ = l.val <;>
    by_cases hR : ∃ l ∈ C, ∃ hv : n₁ ≤ l.var.val, σ₂ ⟨l.var.val - n₁, by omega⟩ = l.val <;> simp [hL, hR]
/-- Construct the `OV` instance `ksatToOV x` from a `k`-SAT instance `x`. -/
def ksatToOV {k : ℕ} (x : (kSAT k).Inst) : ovProblem.Inst :=
  let n₁ := x.1 / 2; let n₂ := x.1 - n₁; let N := 2 ^ n₂; let cs := clauseList x.2.1; let d := cs.length + 1
  let U : Fin N → Fin d → Bool := fun a c =>
    if a.val < 2 ^ n₁ then
      if hc : c.val < cs.length then leftClauseUnsat x.1 n₁ (partialAssign n₁ a.val) cs[c.val] else false
    else true
  let V : Fin N → Fin d → Bool := fun b c =>
    if hc : c.val < cs.length then rightClauseUnsat x.1 n₁ (partialAssign n₂ b.val) cs[c.val] else true
  ⟨N, d, U, V⟩
/-- Exact completeness and soundness of `ksatToOV`: a `k`-CNF formula `x` is satisfiable if and
only if `ksatToOV x` has an orthogonal pair. -/
theorem ksatToOV_yes_iff {k : ℕ} (x : (kSAT k).Inst) : (kSAT k).Yes x ↔ ovProblem.Yes (ksatToOV x) := by
  dsimp only [kSAT, ovProblem, ksatToOV, HasOrthogonalPair]; set n₁ := x.1 / 2; set n₂ := x.1 - n₁
  have hpow_le : 2 ^ n₁ ≤ 2 ^ n₂ := Nat.pow_le_pow_right (by omega) (by omega)
  set cs := clauseList x.2.1; rw [Satisfiable]
  have hsplit : (∃ τ : Assignment x.1, cnfHolds τ x.2.1) ↔
      (∃ (σ₁ : Fin n₁ → Bool) (σ₂ : Fin n₂ → Bool), ∀ C ∈ cs, clauseHolds (stitchAssign x.1 n₁ σ₁ σ₂) C) :=
    ⟨fun ⟨τ, hτ⟩ => ⟨splitLow (Nat.div_le_self _ 2) τ, splitHigh x.1 n₁ τ, fun C hC => by
        rw [stitchAssign_split (Nat.div_le_self _ 2) τ]; exact hτ C (mem_clauseList.mp hC)⟩,
     fun ⟨σ₁, σ₂, hcs⟩ => ⟨stitchAssign x.1 n₁ σ₁ σ₂, fun C hC => hcs C (mem_clauseList.mpr hC)⟩⟩
  rw [hsplit]; constructor
  · rintro ⟨σ₁, σ₂, hsat⟩
    refine ⟨⟨encodeAssign σ₁, lt_of_lt_of_le (encodeAssign_lt_pow σ₁) hpow_le⟩,
      ⟨encodeAssign σ₂, encodeAssign_lt_pow σ₂⟩, fun c => ?_⟩
    have ha := encodeAssign_lt_pow σ₁
    by_cases hc : c.val < cs.length
    · simp only [ha, ↓reduceIte, hc, ↓reduceDIte]; rw [partialAssign_encodeAssign_fun, partialAssign_encodeAssign_fun]
      exact (left_or_right_clause_sat x.1 n₁ σ₁ σ₂ _).mp (hsat _ (List.getElem_mem hc))
    · simp [ha, hc]
  · rintro ⟨a, b, hab⟩
    have ha_lt : a.val < 2 ^ n₁ := by
      by_contra hge; have hlast := hab ⟨cs.length, Nat.lt_succ_self _⟩; simp [hge] at hlast
    refine ⟨partialAssign n₁ a.val, partialAssign n₂ b.val, fun C hC => ?_⟩
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hC
    have hc := hab ⟨idx, Nat.lt_succ_of_lt hidx⟩; simp only [ha_lt, ↓reduceIte, hidx, ↓reduceDIte] at hc
    exact (left_or_right_clause_sat x.1 n₁ _ _ _).mpr hc
/-- General polynomial-time / subquadratic reduction helper: any linear-time (`O(P.param x · poly)`)
many-one reduction `f` from `P` to `Q` with `Q.size (f x) + 1 ≤ Ks * (P.size x + 1)^cs` pulls back
`HasSubquadraticTime M Q` to `HasSubquadraticTime M P`. -/
theorem hasSubquadraticTime_pullback {M : TimeModel} {P Q : ParamProblem}
    (f : P.Inst → Q.Inst) (hf : ∀ x, P.Yes x ↔ Q.Yes (f x))
    (Kp cp : ℕ) (hparam : ∀ x, Q.param (f x) + 1 ≤ Kp * (P.param x + 1) * (P.size x + 1) ^ cp)
    (Ks cs : ℕ) (hsize : ∀ x, Q.size (f x) + 1 ≤ Ks * (P.size x + 1) ^ cs)
    (U : P.Inst → ℕ) (Ku cu : ℕ) (hU : ∀ x, U x ≤ Ku * (P.param x + 1) * (P.size x + 1) ^ cu)
    (hComp : M.Computes (fun x => [f x]) U) (hQ : HasSubquadraticTime M Q) : HasSubquadraticTime M P := by
  rcases hQ with ⟨b, K, c, hb2, T, hT_bd, hT_dec⟩
  have hDec : M.Decides P (fun x => U x + T (f x)) := by simpa using M.oracle hComp (fun x => by simp [hf x]) hT_dec
  refine ⟨b, 2 ^ b * (Ku ^ b + K * Kp ^ (2 * b - 1) * Ks ^ c),
    max (cu * b) ((2 * b - 1) * cp + c * cs), hb2, fun x => U x + T (f x), fun x => ?_, hDec⟩
  set N := P.param x + 1; set S := P.size x + 1; set Cexp := max (cu * b) ((2 * b - 1) * cp + c * cs)
  have hU_pow : U x ^ b ≤ Ku ^ b * N ^ (2 * b - 1) * S ^ Cexp := calc
    U x ^ b ≤ (Ku * N * S ^ cu) ^ b := Nat.pow_le_pow_left (hU x) b
    _ = Ku ^ b * N ^ b * S ^ (cu * b) := by rw [mul_pow, mul_pow, ← pow_mul]
    _ ≤ Ku ^ b * N ^ (2 * b - 1) * S ^ Cexp := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
        (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hT_pow : T (f x) ^ b ≤ K * Kp ^ (2 * b - 1) * Ks ^ c * N ^ (2 * b - 1) * S ^ Cexp := calc
    T (f x) ^ b ≤ K * (Q.param (f x) + 1) ^ (2 * b - 1) * (Q.size (f x) + 1) ^ c := hT_bd (f x)
    _ ≤ K * (Kp * N * S ^ cp) ^ (2 * b - 1) * (Ks * S ^ cs) ^ c :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hparam x) _)) (Nat.pow_le_pow_left (hsize x) _)
    _ = K * Kp ^ (2 * b - 1) * Ks ^ c * N ^ (2 * b - 1) * S ^ ((2 * b - 1) * cp + c * cs) := by
        rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add]; ring
    _ ≤ K * Kp ^ (2 * b - 1) * Ks ^ c * N ^ (2 * b - 1) * S ^ Cexp :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  calc (U x + T (f x)) ^ b ≤ 2 ^ b * (U x ^ b + T (f x) ^ b) := add_pow_le_two_pow _ _ _
    _ ≤ 2 ^ b * (Ku ^ b * N ^ (2 * b - 1) * S ^ Cexp + K * Kp ^ (2 * b - 1) * Ks ^ c * N ^ (2 * b - 1) * S ^ Cexp) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add hU_pow hT_pow)
    _ = 2 ^ b * (Ku ^ b + K * Kp ^ (2 * b - 1) * Ks ^ c) * N ^ (2 * b - 1) * S ^ Cexp := by ring
/-- **`SETH` Implies `OV` Has No Strongly Subquadratic Algorithm (`ov_not_subquadratic_of_seth`):**
Given `SETH M` and `O(2^{⌈n/2⌉} · poly(m, n))` compilers for `ksatToOV`, `ovProblem` admits NO
algorithm in time `O(N^{2 - 1/b} · poly(d))` for any `b ≥ 2`. -/
theorem ov_not_subquadratic_of_seth (M : TimeModel) (hSETH : SETH M)
    (hComp : ∀ k : ℕ, ∃ (U : (kSAT k).Inst → ℕ) (Ku cu : ℕ),
      (∀ x : (kSAT k).Inst, U x ≤ Ku * 2 ^ (x.1 - x.1 / 2) * ((kSAT k).size x + 1) ^ cu) ∧
      M.Computes (fun x => [ksatToOV x]) U) : ¬ HasSubquadraticTime M ovProblem := by
  rintro ⟨b, K, c, hb2, T, hT_bd, hT_dec⟩; obtain ⟨k, hk⟩ := hSETH (2 * b) (by omega); apply hk
  obtain ⟨U, Ku, cu, hU_bd, hU_comp⟩ := hComp k
  have hDec : M.Decides (kSAT k) (fun x => U x + T (ksatToOV x)) := by
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] using M.oracle hU_comp
      (fun x => by simpa only [List.mem_singleton, exists_eq_left] using ksatToOV_yes_iff x) hT_dec
  refine ⟨fun x => U x + T (ksatToOV x),
    ⟨2 ^ (2 * b) * (Ku ^ (2 * b) * 2 ^ b + K ^ 2 * 2 ^ (3 * (2 * b - 1) + 2 * c)), max (2 * b * cu) (2 * c),
     fun x => ?_⟩, hDec⟩
  set n := x.1; set n₂ := n - n / 2; set S := (kSAT k).size x + 1; set Cexp := max (2 * b * cu) (2 * c)
  have hU_pow : U x ^ (2 * b) ≤ Ku ^ (2 * b) * 2 ^ b * 2 ^ ((2 * b - 1) * n) * S ^ Cexp := calc
    U x ^ (2 * b) ≤ (Ku * 2 ^ n₂ * S ^ cu) ^ (2 * b) := Nat.pow_le_pow_left (hU_bd x) (2 * b)
    _ = Ku ^ (2 * b) * 2 ^ (2 * n₂ * b) * S ^ (2 * b * cu) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm cu (2 * b), show n₂ * (2 * b) = 2 * n₂ * b by ring]
    _ ≤ Ku ^ (2 * b) * 2 ^ ((n + 1) * b) * S ^ Cexp := Nat.mul_le_mul (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right b (by omega : 2 * n₂ ≤ n + 1))))
        (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    _ = Ku ^ (2 * b) * (2 ^ b * 2 ^ (n * b)) * S ^ Cexp := by rw [add_mul, one_mul, pow_add]; ring
    _ ≤ Ku ^ (2 * b) * (2 ^ b * 2 ^ ((2 * b - 1) * n)) * S ^ Cexp :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (by rw [mul_comm n b]; exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right n (by omega)))))
    _ = Ku ^ (2 * b) * 2 ^ b * 2 ^ ((2 * b - 1) * n) * S ^ Cexp := by ring
  have hT_pow : T (ksatToOV x) ^ (2 * b) ≤
      K ^ 2 * 2 ^ (3 * (2 * b - 1) + 2 * c) * 2 ^ ((2 * b - 1) * n) * S ^ Cexp := by
    have h2 : ovProblem.param (ksatToOV x) + 1 ≤ 2 ^ (n₂ + 1) := by
      show 2 ^ n₂ + 1 ≤ 2 ^ (n₂ + 1); have hpos : 1 ≤ 2 ^ n₂ := Nat.one_le_two_pow; rw [pow_succ']; omega
    have h3 : ovProblem.size (ksatToOV x) + 1 ≤ 2 * S := by
      show (clauseList x.2.1).length + 1 + 1 ≤ 2 * (x.2.1.card + x.1 + 1); rw [length_clauseList]; omega
    have hpow2 : (2 ^ (n₂ + 1)) ^ (2 * (2 * b - 1)) ≤ 2 ^ (2 * (2 * b - 1)) * 2 ^ ((2 * b - 1) * (n + 1)) := by
      rw [← pow_mul]
      have hn2 : (n₂ + 1) * (2 * (2 * b - 1)) ≤ 2 * (2 * b - 1) + (2 * b - 1) * (n + 1) := by
        have : 2 * n₂ ≤ n + 1 := by omega
        calc (n₂ + 1) * (2 * (2 * b - 1)) = (2 * n₂ + 2) * (2 * b - 1) := by ring
          _ ≤ (n + 3) * (2 * b - 1) := Nat.mul_le_mul_right _ (by omega)
          _ = 2 * (2 * b - 1) + (2 * b - 1) * (n + 1) := by ring
      exact (Nat.pow_le_pow_right (by omega) hn2).trans_eq (pow_add _ _ _)
    calc T (ksatToOV x) ^ (2 * b) = (T (ksatToOV x) ^ b) ^ 2 := by rw [← pow_mul, mul_comm b 2]
      _ ≤ (K * (ovProblem.param (ksatToOV x) + 1) ^ (2 * b - 1) * (ovProblem.size (ksatToOV x) + 1) ^ c) ^ 2 :=
          Nat.pow_le_pow_left (hT_bd (ksatToOV x)) 2
      _ = K ^ 2 * (ovProblem.param (ksatToOV x) + 1) ^ (2 * (2 * b - 1)) *
            (ovProblem.size (ksatToOV x) + 1) ^ (2 * c) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (2 * b - 1) 2, mul_comm c 2]
      _ ≤ K ^ 2 * (2 ^ (n₂ + 1)) ^ (2 * (2 * b - 1)) * (2 * S) ^ (2 * c) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)) (Nat.pow_le_pow_left h3 _)
      _ ≤ K ^ 2 * (2 ^ (2 * (2 * b - 1)) * 2 ^ ((2 * b - 1) * (n + 1))) * (2 ^ (2 * c) * S ^ Cexp) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow2)
            (by rw [mul_pow]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
      _ = K ^ 2 * 2 ^ (3 * (2 * b - 1) + 2 * c) * 2 ^ ((2 * b - 1) * n) * S ^ Cexp := by
          rw [mul_add, mul_one, pow_add, show 2 ^ (2 * (2 * b - 1)) * (2 ^ ((2 * b - 1) * n) * 2 ^ (2 * b - 1)) =
              2 ^ (3 * (2 * b - 1)) * 2 ^ ((2 * b - 1) * n) from by
            rw [show 3 * (2 * b - 1) = 2 * (2 * b - 1) + (2 * b - 1) by omega, pow_add]; ring, pow_add]; ring
  calc (U x + T (ksatToOV x)) ^ (2 * b) ≤ 2 ^ (2 * b) * (U x ^ (2 * b) + T (ksatToOV x) ^ (2 * b)) :=
        add_pow_le_two_pow _ _ _
    _ ≤ 2 ^ (2 * b) * (Ku ^ (2 * b) * 2 ^ b * 2 ^ ((2 * b - 1) * n) * S ^ Cexp +
          K ^ 2 * 2 ^ (3 * (2 * b - 1) + 2 * c) * 2 ^ ((2 * b - 1) * n) * S ^ Cexp) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add hU_pow hT_pow)
    _ = 2 ^ (2 * b) * (Ku ^ (2 * b) * 2 ^ b + K ^ 2 * 2 ^ (3 * (2 * b - 1) + 2 * c)) *
          2 ^ ((2 * b - 1) * (kSAT k).param x) * ((kSAT k).size x + 1) ^ Cexp := by
        show _ = 2 ^ (2 * b) * (Ku ^ (2 * b) * 2 ^ b + K ^ 2 * 2 ^ (3 * (2 * b - 1) + 2 * c)) *
          2 ^ ((2 * b - 1) * n) * S ^ Cexp; ring

/-! ## Section 2: Backurs–Indyk `OV → EditDistance` (`BI '15`) & `ED = 4 + 2·⟨u,v⟩` Witness -/
/-- Relational characterization of a unit-cost edit-distance alignment of cost `k`. -/
inductive EditAligned {α : Type} : List α → List α → ℕ → Prop where
  | nil : EditAligned [] [] 0
  | eqMatch (a : α) {xs ys : List α} {k : ℕ} : EditAligned xs ys k → EditAligned (a :: xs) (a :: ys) k
  | sub (a b : α) {xs ys : List α} {k : ℕ} : a ≠ b → EditAligned xs ys k → EditAligned (a :: xs) (b :: ys) (k + 1)
  | del (a : α) {xs ys : List α} {k : ℕ} : EditAligned xs ys k → EditAligned (a :: xs) ys (k + 1)
  | ins (b : α) {xs ys : List α} {k : ℕ} : EditAligned xs ys k → EditAligned xs (b :: ys) (k + 1)
private theorem editAligned_refl {α : Type} : ∀ xs : List α, EditAligned xs xs 0
  | [] => .nil | a :: xs => .eqMatch a (editAligned_refl xs)
private theorem editAligned_symm {α : Type} {xs ys : List α} {k : ℕ} (h : EditAligned xs ys k) :
    EditAligned ys xs k := by
  induction h with
  | nil => exact .nil | eqMatch a _ ih => exact .eqMatch a ih
  | sub a b hne _ ih => exact .sub b a hne.symm ih | del a _ ih => exact .ins a ih | ins b _ ih => exact .del b ih
private theorem editAligned_del_all {α : Type} : ∀ xs : List α, EditAligned xs [] xs.length
  | [] => .nil | a :: xs => .del a (editAligned_del_all xs)
private theorem editAligned_ins_all {α : Type} (ys : List α) : EditAligned [] ys ys.length :=
  editAligned_symm (editAligned_del_all ys)
private theorem editAligned_append {α : Type} {x1 y1 x2 y2 : List α} {k1 k2 : ℕ}
    (h1 : EditAligned x1 y1 k1) (h2 : EditAligned x2 y2 k2) : EditAligned (x1 ++ x2) (y1 ++ y2) (k1 + k2) := by
  induction h1 with
  | nil => simpa using h2 | eqMatch a _ ih => simpa using EditAligned.eqMatch a ih
  | sub a b hne _ ih => simpa [Nat.add_right_comm] using EditAligned.sub a b hne ih
  | del a _ ih => simpa [Nat.add_right_comm] using EditAligned.del a ih
  | ins b _ ih => simpa [Nat.add_right_comm] using EditAligned.ins b ih
private theorem editAligned_append_left {α : Type} {xs ys : List α} {k : ℕ} (h : EditAligned xs ys k) :
    ∀ x1 x2 : List α, xs = x1 ++ x2 →
      ∃ y1 y2 : List α, ∃ k1 k2 : ℕ, ys = y1 ++ y2 ∧ k = k1 + k2 ∧ EditAligned x1 y1 k1 ∧ EditAligned x2 y2 k2 := by
  induction h with
  | nil =>
      intro _ _ hxs; obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hxs.symm
      exact ⟨[], [], 0, 0, rfl, rfl, .nil, .nil⟩
  | @eqMatch a _ ys' _ h' ih => intro x1 x2 hxs; cases x1 with
      | nil => subst hxs; exact ⟨[], a :: ys', 0, _, rfl, (Nat.zero_add _).symm, .nil, .eqMatch a h'⟩
      | cons _ x1' =>
          simp only [List.cons_append, List.cons.injEq] at hxs; rcases hxs with ⟨rfl, hr⟩
          obtain ⟨y1, y2, k1, k2, hy, hk, ha1, ha2⟩ := ih x1' x2 hr
          exact ⟨a :: y1, y2, k1, k2, by simp [hy], hk, .eqMatch a ha1, ha2⟩
  | @sub a b _ ys' k' hne h' ih => intro x1 x2 hxs; cases x1 with
      | nil => subst hxs; exact ⟨[], b :: ys', 0, k' + 1, rfl, by omega, .nil, .sub a b hne h'⟩
      | cons _ x1' =>
          simp only [List.cons_append, List.cons.injEq] at hxs; rcases hxs with ⟨rfl, hr⟩
          obtain ⟨y1, y2, k1, k2, hy, hk, ha1, ha2⟩ := ih x1' x2 hr
          exact ⟨b :: y1, y2, k1 + 1, k2, by simp [hy], by omega, .sub a b hne ha1, ha2⟩
  | @del a _ ys' k' h' ih => intro x1 x2 hxs; cases x1 with
      | nil => subst hxs; exact ⟨[], ys', 0, k' + 1, rfl, by omega, .nil, .del a h'⟩
      | cons _ x1' =>
          simp only [List.cons_append, List.cons.injEq] at hxs; rcases hxs with ⟨rfl, hr⟩
          obtain ⟨y1, y2, k1, k2, hy, hk, ha1, ha2⟩ := ih x1' x2 hr
          exact ⟨y1, y2, k1 + 1, k2, hy, by omega, .del a ha1, ha2⟩
  | @ins b _ _ _ _ ih =>
      intro x1 x2 hxs; obtain ⟨y1, y2, k1, k2, hy, hk, ha1, ha2⟩ := ih x1 x2 hxs
      exact ⟨b :: y1, y2, k1 + 1, k2, by simp [hy], by omega, .ins b ha1, ha2⟩
private theorem editAligned_append_right {α : Type} {xs y1 y2 : List α} {k : ℕ} (h : EditAligned xs (y1 ++ y2) k) :
    ∃ x1 x2 : List α, ∃ k1 k2 : ℕ, xs = x1 ++ x2 ∧ k = k1 + k2 ∧ EditAligned x1 y1 k1 ∧ EditAligned x2 y2 k2 := by
  obtain ⟨x1, x2, k1, k2, hx, hk, h1, h2⟩ := editAligned_append_left (editAligned_symm h) y1 y2 rfl
  exact ⟨x1, x2, k1, k2, hx, hk, editAligned_symm h1, editAligned_symm h2⟩
private theorem editAligned_length_diff {α : Type} {xs ys : List α} {k : ℕ} (h : EditAligned xs ys k) :
    xs.length ≤ ys.length + k ∧ ys.length ≤ xs.length + k := by
  induction h with
  | nil => simp
  | eqMatch _ _ ih | sub _ _ _ _ ih | del _ _ ih | ins _ _ ih => simp only [List.length_cons]; omega
private theorem editAligned_disjoint_le {α : Type} {xs ys : List α} {k : ℕ}
    (hdisj : ∀ x ∈ xs, ∀ y ∈ ys, x ≠ y) (h : EditAligned xs ys k) : max xs.length ys.length ≤ k := by
  induction h with
  | nil => simp
  | eqMatch a _ _ => exact absurd rfl (hdisj a List.mem_cons_self a List.mem_cons_self)
  | sub _ _ _ _ ih =>
      have ih' := ih fun x hx y hy => hdisj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy); simp; omega
  | del _ _ ih => have ih' := ih fun x hx y hy => hdisj x (List.mem_cons_of_mem _ hx) y hy; simp; omega
  | ins _ _ ih => have ih' := ih fun x hx y hy => hdisj x hx y (List.mem_cons_of_mem _ hy); simp; omega
private theorem editAligned_unused_lower {α : Type} (Bad : α → Bool) {xs ys : List α} {k : ℕ}
    (hnone : ∀ x ∈ xs, Bad x = false) (h : EditAligned xs ys k) :
    xs.length + (ys.filter Bad).length ≤ ys.length + k := by
  induction h with
  | nil => simp
  | @eqMatch a _ _ _ _ ih =>
      have hB := hnone a List.mem_cons_self; have ih' := ih fun x hx => hnone x (List.mem_cons_of_mem _ hx)
      simp only [List.filter_cons, hB, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
  | sub _ _ _ _ ih =>
      have ih' := ih fun x hx => hnone x (List.mem_cons_of_mem _ hx)
      simp only [List.filter_cons, List.length_cons]; split_ifs <;> simp_all <;> omega
  | del _ _ ih => have ih' := ih fun x hx => hnone x (List.mem_cons_of_mem _ hx); simp; omega
  | ins _ _ ih => have ih' := ih hnone; simp only [List.filter_cons, List.length_cons]; split_ifs <;> simp_all <;> omega
private theorem editAligned_count_diff {α : Type} [DecidableEq α] (c : α) {xs ys : List α} {k : ℕ}
    (h : EditAligned xs ys k) : xs.count c ≤ ys.count c + k ∧ ys.count c ≤ xs.count c + k := by
  induction h with
  | nil => simp
  | eqMatch _ _ ih | sub _ _ _ _ ih | del _ _ ih | ins _ _ ih => simp only [List.count_cons]; split_ifs <;> omega
private theorem editAligned_drop_disjoint_cons_left {α : Type} (c : α) :
    ∀ {xs ys : List α} {k : ℕ}, (∀ y ∈ ys, y ≠ c) → EditAligned (c :: xs) ys k → ∃ k' ≤ k, EditAligned xs ys k'
  | _, [], _, _, h => by cases h with | del _ h' => exact ⟨_, Nat.le_succ _, h'⟩
  | _, b :: _, _, hnot, h => by
      cases h with
      | eqMatch _ _ => exact absurd rfl (hnot c List.mem_cons_self)
      | sub _ _ _ h' => exact ⟨_, le_refl _, .ins b h'⟩ | del _ h' => exact ⟨_, Nat.le_succ _, h'⟩
      | ins _ h' =>
          obtain ⟨k', hk', ha'⟩ :=
            editAligned_drop_disjoint_cons_left c (fun y hy => hnot y (List.mem_cons_of_mem _ hy)) h'
          exact ⟨k' + 1, Nat.succ_le_succ hk', .ins b ha'⟩
private theorem editAligned_drop_disjoint_prefix {α : Type} :
    ∀ (p xs ys : List α) {k : ℕ}, (∀ a ∈ p, ∀ y ∈ ys, y ≠ a) →
      EditAligned (p ++ xs) ys k → ∃ k' ≤ k, EditAligned xs ys k'
  | [], _, _, _, _, h => ⟨_, le_rfl, h⟩
  | a :: p, xs, ys, _, hnot, h => by
      simp only [List.cons_append] at h
      obtain ⟨k₁, hk₁, h₁⟩ := editAligned_drop_disjoint_cons_left a (fun y hy => hnot a List.mem_cons_self y hy) h
      obtain ⟨k₂, hk₂, h₂⟩ :=
        editAligned_drop_disjoint_prefix p xs ys (fun x hx y hy => hnot x (List.mem_cons_of_mem _ hx) y hy) h₁
      exact ⟨k₂, hk₂.trans hk₁, h₂⟩
private theorem editAligned_reverse {α : Type} {xs ys : List α} {k : ℕ} (h : EditAligned xs ys k) :
    EditAligned xs.reverse ys.reverse k := by
  induction h with
  | nil => simp; exact .nil
  | eqMatch a _ ih => simpa using editAligned_append ih (EditAligned.eqMatch a .nil)
  | sub a b hne _ ih => simpa using editAligned_append ih (EditAligned.sub a b hne .nil)
  | del a _ ih => simpa using editAligned_append ih (EditAligned.del a .nil)
  | ins b _ ih => simpa using editAligned_append ih (EditAligned.ins b .nil)
private theorem editAligned_drop_disjoint_suffix {α : Type} (xs s ys : List α) {k : ℕ}
    (hnot : ∀ a ∈ s, ∀ y ∈ ys, y ≠ a) (h : EditAligned (xs ++ s) ys k) : ∃ k' ≤ k, EditAligned xs ys k' := by
  have hr : EditAligned (s.reverse ++ xs.reverse) ys.reverse k := by
    simpa [List.reverse_append] using editAligned_reverse h
  obtain ⟨k', hk', h'⟩ := editAligned_drop_disjoint_prefix s.reverse xs.reverse ys.reverse
    (fun a ha y hy => hnot a (List.mem_reverse.mp ha) y (List.mem_reverse.mp hy)) hr
  exact ⟨k', hk', by simpa using editAligned_reverse h'⟩
private theorem list_drop_take_mid_eq {α : Type} (F mid F' x1 x2 x3 : List α)
    (hall : F ++ mid ++ F' = x1 ++ x2 ++ x3) :
    let dL := x1.length - F.length; let dR := x3.length - F'.length; let suffLen := F'.length - x3.length
    dL + dR < mid.length →
      x2 = F.drop x1.length ++ (mid.drop dL).take (mid.length - dL - dR) ++ F'.take suffLen := by
  intro dL dR suffLen hlt
  have hlen : F.length + mid.length + F'.length = x1.length + x2.length + x3.length := by
    simpa [List.length_append, Nat.add_assoc] using congrArg List.length hall
  have hx2_eq : x2 = ((F ++ mid ++ F').drop x1.length).take x2.length := by
    have h1 := congrArg (List.drop x1.length) hall
    rw [List.append_assoc x1 x2 x3, List.drop_left] at h1; rw [h1, List.take_left]
  have h1 : (F ++ mid ++ F').drop x1.length = F.drop x1.length ++ (mid.drop dL ++ F') := by
    rw [List.append_assoc F mid F', List.drop_append, List.drop_append]
    simp [dL, show dL - mid.length = 0 by omega]
  rw [hx2_eq, h1]
  have hx2l : x2.length = (F.drop x1.length).length + (mid.length - dL - dR + suffLen) := by
    simp [List.length_drop]; dsimp [dL, dR, suffLen] at *; omega
  rw [hx2l, List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left, List.take_append]
  have hm_len : (mid.drop dL).length = mid.length - dL := List.length_drop
  rw [show (mid.length - dL - dR + suffLen) - (mid.drop dL).length = suffLen by
    rw [hm_len]; dsimp [dR, suffLen] at *; omega]
  by_cases hdr : dR = 0
  · rw [hdr, Nat.sub_zero,
      List.take_of_length_le (show (mid.drop dL).length ≤ mid.length - dL + suffLen by rw [hm_len]; omega)]
    conv_rhs => rw [List.take_of_length_le (show (mid.drop dL).length ≤ mid.length - dL by rw [hm_len])]
    rw [List.append_assoc]
  · simp [show suffLen = 0 by dsimp [dR, suffLen] at *; omega]
private def editDistRec {α : Type} [DecidableEq α] : List α → List α → ℕ
  | [], ys => ys.length | xs, [] => xs.length
  | a :: xs, b :: ys => min (editDistRec xs (b :: ys) + 1)
      (min (editDistRec (a :: xs) ys + 1) (editDistRec xs ys + if a = b then 0 else 1))
private def editRowInit {α : Type} : List α → List ℕ | [] => [0] | _ :: ys => (ys.length + 1) :: editRowInit ys
private def editRowStep {α : Type} [DecidableEq α] (a : α) : List α → List ℕ → List ℕ
  | [], prev => [prev.headD 0 + 1]
  | b :: ys, prev =>
      let rest := editRowStep a ys prev.tail
      min (prev.headD 0 + 1) (min (rest.headD 0 + 1) (prev.tail.headD 0 + if a = b then 0 else 1)) :: rest
private def editDistDP {α : Type} [DecidableEq α] (xs ys : List α) : ℕ :=
  (xs.foldr (fun a row => editRowStep a ys row) (editRowInit ys)).headD 0
private def editTargetRow {α : Type} [DecidableEq α] (xs : List α) : List α → List ℕ
  | [] => [editDistRec xs []] | b :: ys => editDistRec xs (b :: ys) :: editTargetRow xs ys
@[simp] private theorem editDistRec_nil_left {α : Type} [DecidableEq α] (ys : List α) :
    editDistRec [] ys = ys.length := by cases ys <;> simp [editDistRec.eq_def]
@[simp] private theorem editDistRec_nil_right {α : Type} [DecidableEq α] (xs : List α) :
    editDistRec xs [] = xs.length := by cases xs <;> simp [editDistRec.eq_def]
@[simp] private theorem editDistRec_cons_cons {α : Type} [DecidableEq α] (a b : α) (xs ys : List α) :
    editDistRec (a :: xs) (b :: ys) = min (editDistRec xs (b :: ys) + 1)
      (min (editDistRec (a :: xs) ys + 1) (editDistRec xs ys + if a = b then 0 else 1)) := by
  conv_lhs => rw [editDistRec.eq_def]
private theorem editTargetRow_nil {α : Type} [DecidableEq α] (ys : List α) : editTargetRow [] ys = editRowInit ys := by
  induction ys with
  | nil => simp [editTargetRow, editRowInit]
  | cons _ _ ih => simp only [editTargetRow, editRowInit, editDistRec_nil_left, List.length_cons, ih]
private theorem editRowStep_target {α : Type} [DecidableEq α] (a : α) (xs ys : List α) :
    editRowStep a ys (editTargetRow xs ys) = editTargetRow (a :: xs) ys := by
  induction ys with
  | nil => simp only [editRowStep, editTargetRow, List.headD_cons, editDistRec_nil_right]; cases xs <;> simp
  | cons b ys ih =>
      simp only [editRowStep, editTargetRow, List.tail_cons, List.headD_cons, ih]
      cases ys <;> simp [editTargetRow, editDistRec_nil_right, editDistRec_cons_cons]
private theorem editDistDP_eq_rec {α : Type} [DecidableEq α] (xs ys : List α) :
    editDistDP xs ys = editDistRec xs ys := by
  dsimp only [editDistDP]
  have hfold : xs.foldr (fun a row => editRowStep a ys row) (editRowInit ys) = editTargetRow xs ys := by
    induction xs with
    | nil => exact (editTargetRow_nil ys).symm
    | cons a xs ih => simp only [List.foldr_cons, ih]; exact editRowStep_target a xs ys
  rw [hfold]; cases ys <;> rfl
/-- Computable Levenshtein edit distance `editDist` defined via `editDistDP`. -/
def editDist {α : Type} [DecidableEq α] (xs ys : List α) : ℕ := editDistDP xs ys
private theorem editAligned_self_editDist {α : Type} [DecidableEq α] (xs ys : List α) :
    EditAligned xs ys (editDist xs ys) := by
  rw [editDist, editDistDP_eq_rec]; fun_induction editDistRec xs ys with
  | case1 ys => exact editAligned_ins_all ys | case2 xs => exact editAligned_del_all xs
  | case3 a xs b ys ih1 ih2 ih3 =>
      set d1 := editDistRec xs (b :: ys) + 1; set d2 := editDistRec (a :: xs) ys + 1
      set d3 := editDistRec xs ys + if a = b then 0 else 1
      have hMS : EditAligned (a :: xs) (b :: ys) d3 := by
        by_cases hab : a = b
        · subst hab; simpa [d3] using EditAligned.eqMatch a ih3
        · simpa [d3, hab] using EditAligned.sub a b hab ih3
      by_cases h12 : d1 ≤ d2
      · by_cases h13 : d1 ≤ d3; · rw [min_eq_left (le_min h12 h13)]; exact .del a ih1
        · rw [min_eq_right (le_trans (by omega : d3 ≤ d1) h12), min_eq_right (by omega : d3 ≤ d1)]; exact hMS
      · by_cases h23 : d2 ≤ d3
        · rw [min_eq_right (le_trans (min_le_left _ _) (by omega)), min_eq_left h23]; exact .ins b ih2
        · rw [min_eq_right (by omega : d3 ≤ d2), min_eq_right (by omega : d3 ≤ d1)]; exact hMS
private theorem editDist_le_of_aligned {α : Type} [DecidableEq α] {xs ys : List α} {k : ℕ} (h : EditAligned xs ys k) :
    editDist xs ys ≤ k := by
  rw [editDist, editDistDP_eq_rec]; induction h with
  | nil => simp
  | @eqMatch a _ _ _ _ ih =>
      rw [editDistRec_cons_cons]; simp only [↓reduceIte, Nat.add_zero]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans ih)
  | @sub _ _ _ _ _ hne _ ih =>
      rw [editDistRec_cons_cons]; simp only [hne, ↓reduceIte]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (Nat.succ_le_succ ih))
  | @del _ _ ys' _ _ ih => cases ys' with
      | nil => simpa using Nat.succ_le_succ ih
      | cons _ _ => rw [editDistRec_cons_cons]; exact (min_le_left _ _).trans (Nat.succ_le_succ ih)
  | @ins _ xs' _ _ _ ih =>
      cases xs' with
      | nil => simpa using Nat.succ_le_succ ih
      | cons _ _ =>
          rw [editDistRec_cons_cons]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (Nat.succ_le_succ ih))
private theorem editDist_le_iff_exists_aligned {α : Type} [DecidableEq α] (xs ys : List α) (k : ℕ) :
    editDist xs ys ≤ k ↔ ∃ k' ≤ k, EditAligned xs ys k' :=
  ⟨fun h => ⟨editDist xs ys, h, editAligned_self_editDist xs ys⟩,
   fun ⟨_, hk', h⟩ => (editDist_le_of_aligned h).trans hk'⟩
/-- Concrete `d = 2` Backurs–Indyk vector/coordinate gadget (`U, V` over `Fin 5`). -/
def biCoordU (b : Bool) : List (Fin 5) := if b then [3, 3, 1, 1] else [0, 0, 3, 3]
/-- `d = 2` Backurs–Indyk coordinate gadget for vector `V` over `Fin 5`. -/
def biCoordV (b : Bool) : List (Fin 5) := if b then [0, 0, 2, 2] else [0, 0, 1, 1]
/-- `d = 2` Backurs–Indyk two-coordinate vector gadget `biVecU u` over `Fin 5`. -/
def biVecU (u : Bool × Bool) : List (Fin 5) := biCoordU u.1 ++ [4, 4, 4] ++ biCoordU u.2
/-- `d = 2` Backurs–Indyk two-coordinate vector gadget `biVecV v` over `Fin 5`. -/
def biVecV (v : Bool × Bool) : List (Fin 5) := biCoordV v.1 ++ [4, 4, 4] ++ biCoordV v.2
/-- Boolean inner product `u.1 ∧ v.1 + u.2 ∧ v.2` on `Bool × Bool`. -/
def innerProdPair (u v : Bool × Bool) : ℕ := (if u.1 && v.1 then 1 else 0) + (if u.2 && v.2 then 1 else 0)
/-- Concrete `d = 2` `BI '15` coordinate gadget and delimiter-padding witness. -/
theorem ed_coord_gadget_d2_witness : (∀ a b : Bool, editDist (biCoordU a) (biCoordV b) = if a && b then 4 else 2) ∧
    (∀ a b : Bool, ∀ p q r s : Fin 2, editDist (biCoordU a) (biCoordV b) ≤
        editDist (List.replicate p.val 4 ++ biCoordU a ++ List.replicate q.val 4)
          (List.replicate r.val 4 ++ biCoordV b ++ List.replicate s.val 4)) ∧
    (∀ a b : Bool, ∀ p : Fin 4, editDist (biCoordV b) (biCoordU a ++ List.replicate p.val 4) =
        editDist (biCoordU a) (biCoordV b) + p.val) ∧
    (∀ a b : Bool, ∀ q : Fin 4, editDist (biCoordV b) (List.replicate q.val 4 ++ biCoordU a) =
        editDist (biCoordU a) (biCoordV b) + q.val) :=
  ⟨fun a b => by cases a <;> cases b <;> decide,
   fun a b p q r s => by fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases s <;> cases a <;> cases b <;> decide,
   fun a b p => by fin_cases p <;> cases a <;> cases b <;> decide,
   fun a b q => by fin_cases q <;> cases a <;> cases b <;> decide⟩
/-- **Concrete `ED = 4 + 2 · ⟨u, v⟩` `decide` Witness (`ed_vector_gadget_d2_witness`):** -/
theorem ed_vector_gadget_d2_witness :
    (∀ u v : Bool × Bool, editDist (biVecU u) (biVecV v) = 4 + 2 * innerProdPair u v) ∧
    (∀ a b : Bool, ∀ p q r s : Fin 2, editDist (biCoordU a) (biCoordV b) ≤
        editDist (List.replicate p.val 4 ++ biCoordU a ++ List.replicate q.val 4)
          (List.replicate r.val 4 ++ biCoordV b ++ List.replicate s.val 4)) :=
  ⟨fun ⟨u1, u2⟩ ⟨v1, v2⟩ => by cases u1 <;> cases u2 <;> cases v1 <;> cases v2 <;> decide,
   ed_coord_gadget_d2_witness.2.1⟩

/-! ### Shared List, Separator-Gadget, and Block-Interleaving Helpers -/
private theorem filter_length_eq_self {α : Type} (p : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, p x = true) → (l.filter p).length = l.length
  | [], _ => rfl
  | a :: l, h => by simp [h a List.mem_cons_self, filter_length_eq_self p l fun x hx => h x (List.mem_cons_of_mem _ hx)]
private theorem filter_length_eq_zero {α : Type} (p : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, p x = false) → (l.filter p).length = 0
  | [], _ => rfl
  | a :: l, h => by simp [h a List.mem_cons_self, filter_length_eq_zero p l fun x hx => h x (List.mem_cons_of_mem _ hx)]
private theorem filter_length_take_le {α : Type} (p : α → Bool) (l : List α) (n : ℕ) :
    ((l.take n).filter p).length ≤ (l.filter p).length := by
  have h := congrArg (fun s => (s.filter p).length) (List.take_append_drop n l)
  rw [List.filter_append, List.length_append] at h; omega
private theorem filter_length_drop_le {α : Type} (p : α → Bool) (l : List α) (n : ℕ) :
    ((l.drop n).filter p).length ≤ (l.filter p).length := by
  have h := congrArg (fun s => (s.filter p).length) (List.take_append_drop n l)
  rw [List.filter_append, List.length_append] at h; omega
private theorem count_take_le {α : Type} [DecidableEq α] (c : α) (l : List α) (n : ℕ) :
    (l.take n).count c ≤ l.count c := by
  have h := congrArg (fun s => s.count c) (List.take_append_drop n l); rw [List.count_append] at h; omega
private theorem count_drop_le {α : Type} [DecidableEq α] (c : α) (l : List α) (n : ℕ) :
    (l.drop n).count c ≤ l.count c := by
  have h := congrArg (fun s => s.count c) (List.take_append_drop n l); rw [List.count_append] at h; omega
private theorem filter_or_disjoint_length {α : Type} (p q : α → Bool) (hpq : ∀ x, !(p x && q x) = true) :
    ∀ l : List α, (l.filter fun x => p x || q x).length = (l.filter p).length + (l.filter q).length
  | [] => rfl
  | a :: l => by
      have ih := filter_or_disjoint_length p q hpq l; have hdisj := hpq a
      by_cases hp : p a = true <;> by_cases hq : q a = true <;> simp_all <;> omega
private theorem filter_append_false {α : Type} (p : α → Bool) (A B : List α) (hA : ∀ x ∈ A, p x = false) :
    (A ++ B).filter p = B.filter p := by
  rw [List.filter_append, List.length_eq_zero_iff.mp (filter_length_eq_zero p A hA), List.nil_append]
private theorem filter_append_false_r {α : Type} (p : α → Bool) (A B : List α) (hB : ∀ x ∈ B, p x = false) :
    (A ++ B).filter p = A.filter p := by
  rw [List.filter_append, List.length_eq_zero_iff.mp (filter_length_eq_zero p B hB), List.append_nil]
private theorem list_sum_map_const_nat {α : Type} (l : List α) (c : ℕ) : (l.map fun _ => c).sum = l.length * c := by
  induction l with | nil => simp | cons _ l ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons]; ring
private theorem list_sum_map_const_fn {α : Type} (l : List α) (g : α → ℕ) (c : ℕ) (hc : ∀ x ∈ l, g x = c) :
    (l.map g).sum = l.length * c := by rw [List.map_congr_left hc, list_sum_map_const_nat]
private theorem scores_sum_one_special {N : ℕ} (j₀ : Fin N) (e0 e1 : ℕ) :
    ((List.finRange N).map fun j => if j = j₀ then e0 else e1).sum + e1 = N * e1 + e0 := by
  have hs : ∀ l : List (Fin N), l.Nodup → j₀ ∈ l →
      (l.map fun j => if j = j₀ then e0 else e1).sum + e1 = l.length * e1 + e0 := fun l hnd hmem => by
    induction l with
    | nil => simp at hmem
    | cons a l ih =>
        simp only [List.nodup_cons, List.map_cons, List.sum_cons, List.length_cons] at hnd ⊢
        by_cases ha : a = j₀
        · rw [list_sum_map_const_fn l _ e1 (fun j hj => by simp [show j ≠ j₀ from fun h => hnd.1 (ha ▸ h ▸ hj)])]
          simp only [ha, ↓reduceIte]; ring
        · have ih' := ih hnd.2 (by rcases List.mem_cons.mp hmem with rfl | h'; exact absurd rfl ha; exact h')
          simp only [ha, ↓reduceIte]; rw [Nat.succ_mul]; omega
  simpa using hs (List.finRange N) (List.nodup_finRange N) (List.mem_finRange j₀)
private theorem exists_true_pair_of_not_orth {N d : ℕ} {U V : Fin N → Fin d → Bool}
    (hno : ¬ HasOrthogonalPair U V) (i₀ j₀ : Fin N) : ∃ c₀ : Fin d, U i₀ c₀ = true ∧ V j₀ c₀ = true := by
  by_contra hnone; apply hno; refine ⟨i₀, j₀, fun c => ?_⟩
  by_cases hu : U i₀ c = true <;> by_cases hv : V j₀ c = true
  · exact absurd ⟨c, hu, hv⟩ hnone
  all_goals simp [hu, hv]
private theorem finRange_split_at {d : ℕ} (c₀ : Fin d) :
    List.finRange d = ((List.finRange c₀.val).map fun j => ⟨j.val, by omega⟩) ++
      c₀ :: ((List.finRange (d - 1 - c₀.val)).map fun j => ⟨c₀.val + 1 + j.val, by omega⟩) := by
  apply List.ext_getElem?; intro i; have hc := c₀.isLt
  by_cases hid : i < d
  · rcases Nat.lt_trichotomy i c₀.val with hlt | heq | hgt
    · rw [List.getElem?_eq_getElem (by simp; exact hid), List.getElem?_append_left (by simp; exact hlt),
        List.getElem?_map, List.getElem?_eq_getElem (by simp; exact hlt)]
      simp only [Option.map_some, List.getElem_finRange]; rfl
    · subst heq; rw [List.getElem?_eq_getElem (by simp), List.getElem?_append_right (by simp),
        show c₀.val - ((List.finRange c₀.val).map fun j : Fin c₀.val => (⟨j.val, by omega⟩ : Fin d)).length = 0
          by simp, List.getElem?_cons_zero]; simp
    · rw [List.getElem?_eq_getElem (by simp; exact hid), List.getElem?_append_right (by simp; omega),
        show i - ((List.finRange c₀.val).map fun j : Fin c₀.val => (⟨j.val, by omega⟩ : Fin d)).length =
          (i - c₀.val - 1) + 1 by simp; omega,
        List.getElem?_cons_succ, List.getElem?_map, List.getElem?_eq_getElem (by simp; omega)]
      simp only [Option.map_some, List.getElem_finRange, Option.some.injEq]; apply Fin.ext; dsimp; omega
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
private theorem list_shift_sep_eq {α : Type} (sep : List α) : ∀ (m : ℕ) (g : Fin m → List α),
      sep ++ ((List.finRange m).map fun i => g i ++ sep).flatten =
        ((List.finRange m).map fun i => sep ++ g i).flatten ++ sep
  | 0, _ => by simp
  | m + 1, g => by
      simp only [List.finRange_succ, List.map_cons, List.flatten_cons]
      have ih := list_shift_sep_eq sep m (fun i => g i.succ); simp only [List.map_map, Function.comp_def] at ih ⊢
      rw [List.append_assoc (g 0), ih]; simp [List.append_assoc]
private def sepVecBody {α : Type} (sep : α) (M d : ℕ) (f : Fin d → List α) : List α :=
  List.replicate M sep ++ ((List.finRange d).map fun i => f i ++ List.replicate M sep).flatten
private theorem sepVecBody_len {α : Type} (sep : α) (M d L : ℕ) (f : Fin d → List α)
    (hf : ∀ i, (f i).length = L) : (sepVecBody sep M d f).length = M + d * (L + M) := by
  dsimp only [sepVecBody]; rw [List.length_append, List.length_replicate, List.length_flatten]; congr 1
  have hlen : (((List.finRange d).map fun i => f i ++ List.replicate M sep).map List.length) =
      List.replicate d (L + M) := List.ext_getElem (by simp) (by simp [hf])
  rw [hlen, List.sum_replicate, smul_eq_mul]
private theorem sepVecBody_mem_iff {α : Type} (sep : α) {M d : ℕ} (hM : 1 ≤ M) (f : Fin d → List α) (x : α) :
    x ∈ sepVecBody sep M d f ↔ x = sep ∨ ∃ i : Fin d, x ∈ f i := by
  simp only [sepVecBody, List.mem_append, List.mem_replicate, List.mem_flatten, List.mem_map,
    List.mem_finRange, true_and]
  constructor
  · rintro (⟨_, rfl⟩ | ⟨_, ⟨i, rfl⟩, hxi⟩)
    · exact Or.inl rfl
    · rcases List.mem_append.mp hxi with h | h; exact Or.inr ⟨i, h⟩; exact Or.inl (List.mem_replicate.mp h).2
  · rintro (rfl | ⟨i, hxi⟩)
    · exact Or.inl ⟨by omega, rfl⟩
    · exact Or.inr ⟨_, ⟨i, rfl⟩, List.mem_append.mpr (Or.inl hxi)⟩
private theorem sepVecBody_split_coord {α : Type} (sep : α) (M : ℕ) {d : ℕ} (f : Fin d → List α) (c₀ : Fin d) :
    sepVecBody sep M d f = (List.replicate M sep ++
        ((List.finRange c₀.val).map fun j => f ⟨j.val, by omega⟩ ++ List.replicate M sep).flatten) ++ f c₀ ++
      (List.replicate M sep ++ ((List.finRange (d - 1 - c₀.val)).map
        fun j => f ⟨c₀.val + 1 + j.val, by omega⟩ ++ List.replicate M sep).flatten) := by
  dsimp only [sepVecBody]; conv_lhs => rw [finRange_split_at c₀]
  simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons, List.map_map,
    Function.comp_def, List.append_assoc]
private theorem sepMap_len_sum {α : Type} (sep : α) (M m L : ℕ) (g : Fin m → List α) (hg : ∀ j, (g j).length = L) :
    ((List.finRange m).map fun j => g j ++ List.replicate M sep).flatten.length = m * (L + M) := by
  rw [List.length_flatten, List.map_map, list_sum_map_const_fn _ _ (L + M)
    (fun j _ => by simp [hg j]), List.length_finRange]
private theorem sepMap_len_sum_pre {α : Type} (sep : α) (M m L : ℕ) (g : Fin m → List α)
    (hg : ∀ j, (g j).length = L) :
    ((List.finRange m).map fun j => List.replicate M sep ++ g j).flatten.length = m * (L + M) := by
  rw [List.length_flatten, List.map_map, list_sum_map_const_fn _ _ (L + M)
    (fun j _ => by simp [hg j, Nat.add_comm]), List.length_finRange]
private theorem sepMap_filter_eq {α : Type} (sep : α) (M k : ℕ) (f : Fin k → List α)
    (Bad : α → Bool) (hsep : Bad sep = false) (c : ℕ) (hc : ∀ i : Fin k, ((f i).filter Bad).length = c) :
    ((List.replicate M sep ++
      ((List.finRange k).map fun i => f i ++ List.replicate M sep).flatten).filter Bad).length = k * c := by
  have hM0 : ((List.replicate M sep).filter Bad).length = 0 :=
    filter_length_eq_zero _ _ fun x hx => by simp [(List.mem_replicate.mp hx).2, hsep]
  rw [List.filter_append, List.length_append, hM0, Nat.zero_add]
  have gen : ∀ l : List (Fin k),
      ((l.map fun i => f i ++ List.replicate M sep).flatten.filter Bad).length = l.length * c := fun l => by
    induction l with
    | nil => simp
    | cons i l ih =>
        simp only [List.map_cons, List.flatten_cons, List.filter_append, List.length_append, List.length_cons,
          Nat.succ_mul]
        rw [hc i, hM0, ih, Nat.add_zero, Nat.add_comm]
  simpa using gen (List.finRange k)
private theorem sepMap_count_sep {α : Type} [DecidableEq α] (sep : α) (M k : ℕ) (f : Fin k → List α)
    (hf : ∀ j, (f j).count sep = 0) :
    (List.replicate M sep ++ ((List.finRange k).map fun j => f j ++ List.replicate M sep).flatten).count sep =
      (k + 1) * M := by
  simp only [List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte]
  have gen : ∀ l : List (Fin k), (l.map fun j => f j ++ List.replicate M sep).flatten.count sep = l.length * M :=
    fun l => by
      induction l with
      | nil => simp
      | cons j l ih =>
          simp only [List.map_cons, List.flatten_cons, List.count_append, List.count_replicate,
            beq_self_eq_true, ↓reduceIte, hf j, ih, List.length_cons]; ring
  rw [gen, List.length_finRange]; ring
private def paddedBlocks {α : Type} (N : ℕ) (gD : List α) (gA : Fin N → List α) : List (List α) :=
  List.replicate (N - 1) gD ++ (List.finRange N).map gA ++ List.replicate (N - 1) gD
private theorem paddedBlocks_len {α : Type} (N : ℕ) (gD : List α) (gA : Fin N → List α) :
    (paddedBlocks N gD gA).length = (N - 1) + N + (N - 1) := by simp [paddedBlocks, Nat.add_assoc]
private theorem mem_paddedBlocks {α : Type} {N : ℕ} {gD : List α} {gA : Fin N → List α} {b : List α}
    (hb : b ∈ paddedBlocks N gD gA) : b = gD ∨ ∃ i : Fin N, b = gA i := by
  simp only [paddedBlocks, List.mem_append, List.mem_replicate, List.mem_map, List.mem_finRange, true_and] at hb
  rcases hb with (⟨_, rfl⟩ | ⟨i, rfl⟩) | ⟨_, rfl⟩ <;> [exact Or.inl rfl; exact Or.inr ⟨i, rfl⟩; exact Or.inl rfl]
private theorem paddedBlocks_getElem {α : Type} {N : ℕ} (gD : List α) (gA : Fin N → List α) (k : ℕ)
    (hk : k < (paddedBlocks N gD gA).length) :
    let B := paddedBlocks N gD gA
    B[k] = if k < N - 1 then gD else if _ : k < (N - 1) + N then gA ⟨k - (N - 1), by omega⟩ else gD := by
  have hk' : k < (N - 1) + N + (N - 1) := by rw [← paddedBlocks_len N gD gA]; exact hk
  intro B; apply Option.some.inj; rw [← List.getElem?_eq_getElem hk]; dsimp only [B, paddedBlocks]
  by_cases h1 : k < N - 1
  · simp only [h1, ↓reduceIte]; rw [List.getElem?_append_left (by simp; omega),
      List.getElem?_append_left (by simp; exact h1), List.getElem?_eq_getElem (by simp; exact h1),
      List.getElem_replicate]
  · simp only [h1, ↓reduceIte]; by_cases h2 : k < (N - 1) + N
    · simp only [h2, ↓reduceDIte]; rw [List.getElem?_append_left (by simp; exact h2),
        List.getElem?_append_right (by simp; omega), List.getElem?_map,
        List.getElem?_eq_getElem (by simp; omega)]; simp [List.length_replicate]
    · simp only [h2, ↓reduceDIte]; rw [List.getElem?_append_right (by simp; omega),
        List.getElem?_eq_getElem (by simp; omega), List.getElem_replicate]
private theorem interleaveF2_eq {α : Type} (F2 : List α) :
    ∀ bs : List (List α), F2 ++ (bs.map fun b => b ++ F2).flatten = bs.foldr (fun b rest => F2 ++ b ++ rest) F2
  | [] => by simp
  | b :: bs => by
      simp only [List.map_cons, List.flatten_cons, List.foldr_cons]
      rw [← interleaveF2_eq F2 bs, List.append_assoc, List.append_assoc]
private theorem foldr_blocks_append {α : Type} (F2 : List α) :
    ∀ (bs1 bs2 : List (List α)), (bs1 ++ bs2).foldr (fun b rest => F2 ++ b ++ rest) F2 =
      (bs1.map fun b => F2 ++ b).flatten ++ bs2.foldr (fun b rest => F2 ++ b ++ rest) F2
  | [], _ => by simp
  | b :: bs1, bs2 => by
      simp only [List.cons_append, List.foldr_cons, List.map_cons, List.flatten_cons]
      rw [foldr_blocks_append F2 bs1 bs2, List.append_assoc, List.append_assoc, List.append_assoc]
private theorem foldr_blocks_append_right {α : Type} (F2 : List α) :
    ∀ (bs2 bs3 : List (List α)), (bs2 ++ bs3).foldr (fun b rest => F2 ++ b ++ rest) F2 =
      bs2.foldr (fun b rest => F2 ++ b ++ rest) F2 ++ (bs3.map fun b => b ++ F2).flatten
  | [], bs3 => by simp only [List.nil_append, List.foldr_nil]; exact (interleaveF2_eq F2 bs3).symm
  | b :: bs2, bs3 => by
      simp only [List.cons_append, List.foldr_cons]; rw [foldr_blocks_append_right F2 bs2 bs3]
      simp only [List.append_assoc]
private theorem foldr_blocks_split_mid {α : Type} (F2 : List α) (bs1 bs2 bs3 : List (List α)) :
    (bs1 ++ bs2 ++ bs3).foldr (fun b rest => F2 ++ b ++ rest) F2 =
      (bs1.map fun b => F2 ++ b).flatten ++ bs2.foldr (fun b rest => F2 ++ b ++ rest) F2 ++
        (bs3.map fun b => b ++ F2).flatten := by
  rw [List.append_assoc, foldr_blocks_append, foldr_blocks_append_right, List.append_assoc]
private theorem foldr_blocks_count {α : Type} [DecidableEq α] (c : α) (F2 : List α)
    (hF2 : F2.count c = F2.length) (bs : List (List α)) (hbs : ∀ b ∈ bs, b.count c = 0) :
    (bs.foldr (fun b rest => F2 ++ b ++ rest) F2).count c = (bs.length + 1) * F2.length := by
  induction bs with
  | nil => simp [hF2]
  | cons b bs ih =>
      simp only [List.foldr_cons, List.count_append, hF2, hbs b List.mem_cons_self,
        ih (fun b' hb' => hbs b' (List.mem_cons_of_mem _ hb')), List.length_cons]; ring
private theorem blocks_interleave_len_le {α : Type} (bs : List (List α)) (F : List α) (W : ℕ)
    (hbs : ∀ b ∈ bs, b.length ≤ W) : ((bs.map fun b => b ++ F).flatten).length ≤ bs.length * (W + F.length) := by
  rw [List.length_flatten, List.map_map]; induction bs with
  | nil => simp
  | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Function.comp_def,
        List.length_append] at ih ⊢
      have := hbs b List.mem_cons_self; have := ih fun b' hb' => hbs b' (List.mem_cons_of_mem _ hb'); omega
private theorem interleave_count_zero {α : Type} [DecidableEq α] (c : α) (F2 : List α)
    (hF2 : F2.count c = F2.length) (l : List (List α)) (hl : ∀ b ∈ l, b.count c = 0) :
    (l.map fun b => b ++ F2).flatten.count c = l.length * F2.length ∧
      (l.map fun b => F2 ++ b).flatten.count c = l.length * F2.length := by
  induction l with
  | nil => simp
  | cons b l ih =>
      have ⟨h1, h2⟩ := ih fun b' hb' => hl b' (List.mem_cons_of_mem _ hb'); have hb := hl b List.mem_cons_self
      simp only [List.map_cons, List.flatten_cons, List.count_append, hb, hF2, h1, h2, List.length_cons]
      constructor <;> ring
private theorem paddedBlocks_mid_split {α : Type} {N : ℕ} (gD : List α) (gA : Fin N → List α) (s : ℕ) :
    let B := paddedBlocks N gD gA; B = B.take s ++ ((B.drop s).take N) ++ B.drop (s + N) := by
  intro B; conv_lhs => rw [← List.take_append_drop (s + N) B]
  congr 1; rw [← List.take_append_drop s (B.take (s + N)), List.take_take, List.drop_take]
  simp only [Nat.min_eq_left (by omega : s ≤ s + N), show s + N - s = N by omega]
/-- General Backurs–Indyk `OV → EditDistance` (`BI '15`) gadgets over `Fin 12`. -/
def bi6CoordU (b : Bool) : List (Fin 12) := if b then [0, 0, 1, 1, 3, 3] else [0, 0, 1, 1, 2, 2]
private def bi6CoordV (b : Bool) : List (Fin 12) := if b then [4, 4, 4, 4, 2, 2] else [0, 0, 4, 4, 4, 4]
private def bi6CoordZ : List (Fin 12) := [0, 0, 5, 5, 2, 2]
private def biSepM (d : ℕ) : ℕ := 6 * d + 2
private def biVecBody (d : ℕ) (f : Fin d → List (Fin 12)) : List (Fin 12) := sepVecBody 6 (biSepM d) d f
private def biVgUp {d : ℕ} (u : Fin d → Bool) : List (Fin 12) := biVecBody d (fun i => bi6CoordU (u i)) ++ [7, 7]
private def biVgVp {d : ℕ} (v : Fin d → Bool) : List (Fin 12) := biVecBody d (fun i => bi6CoordV (v i)) ++ [7, 7]
private def biZUp (d : ℕ) : List (Fin 12) := biVecBody d (fun _ => bi6CoordZ) ++ [8, 8]
private theorem biVecBody_length (d : ℕ) (f : Fin d → List (Fin 12)) (hf : ∀ i, (f i).length = 6) :
    (biVecBody d f).length = biSepM d + d * (6 + biSepM d) := sepVecBody_len 6 (biSepM d) d 6 f hf
private def biL (d : ℕ) : ℕ := biSepM d + d * (6 + biSepM d) + 2
private theorem biVgUp_length {d : ℕ} (u : Fin d → Bool) : (biVgUp u).length = biL d := by
  dsimp [biVgUp, biL]; rw [List.length_append, biVecBody_length d _ (fun i => by cases u i <;> rfl)]; rfl
private theorem biVgVp_length {d : ℕ} (v : Fin d → Bool) : (biVgVp v).length = biL d := by
  dsimp [biVgVp, biL]; rw [List.length_append, biVecBody_length d _ (fun i => by cases v i <;> rfl)]; rfl
private theorem biZUp_length (d : ℕ) : (biZUp d).length = biL d := by
  dsimp [biZUp, biL]; rw [List.length_append, biVecBody_length d _ (fun _ => rfl)]; rfl
private def biK (d : ℕ) : ℕ := 3 * biL d + 5
private def biE0 (d : ℕ) : ℕ := biL d + 4 * d
private def biE1 (d : ℕ) : ℕ := biE0 d + 2
private def biGA {d : ℕ} (u : Fin d → Bool) : List (Fin 12) :=
  List.replicate (biK d) 9 ++ biVgUp u ++ biZUp d ++ List.replicate (biK d) 9
private def biGB {d : ℕ} (v : Fin d → Bool) : List (Fin 12) :=
  List.replicate (biK d) 9 ++ biVgVp v ++ List.replicate (biK d) 9
private def biGD (d : ℕ) : List (Fin 12) :=
  List.replicate (biK d) 9 ++ biZUp d ++ biZUp d ++ List.replicate (biK d) 9
private theorem biGA_length {d : ℕ} (u : Fin d → Bool) : (biGA u).length = 2 * biK d + 2 * biL d := by
  simp only [biGA, List.length_append, List.length_replicate, biVgUp_length, biZUp_length]; ring
private theorem biGB_length {d : ℕ} (v : Fin d → Bool) : (biGB v).length = 2 * biK d + biL d := by
  simp only [biGB, List.length_append, List.length_replicate, biVgVp_length]; ring
private theorem biGD_length (d : ℕ) : (biGD d).length = 2 * biK d + 2 * biL d := by
  simp only [biGD, List.length_append, List.length_replicate, biZUp_length]; ring
private def ovToEdK2 (_N d : ℕ) : ℕ := 4 * biE1 d + 4 * (2 * biK d + 2 * biL d) + 20
private def ovToEdText {N d : ℕ} (U : Fin N → Fin d → Bool) : List (Fin 12) :=
  let F2 := List.replicate (ovToEdK2 N d) 10
  F2 ++ ((paddedBlocks N (biGD d) (fun i => biGA (U i))).map fun b => b ++ F2).flatten
private def ovToEdPat {N d : ℕ} (V : Fin N → Fin d → Bool) : List (Fin 12) :=
  let F2 := List.replicate (ovToEdK2 N d) 10
  F2 ++ (((List.finRange N).map fun j => biGB (V j)).map fun b => b ++ F2).flatten
private def ovToEdStrings (x : ovProblem.Inst) : List (Fin 12) × List (Fin 12) :=
  let T := ovToEdText x.2.2.1; let Zpad := List.replicate T.length (11 : Fin 12)
  (T, Zpad ++ ovToEdPat x.2.2.2 ++ Zpad)
private def ovToEdThresh (x : ovProblem.Inst) : ℕ := 2 * (ovToEdText x.2.2.1).length + x.1 * biE1 x.2.1 - 2
/-- Edit Distance decision problem parameterized by `max |s₁| |s₂|` (`size := 1`, alphabet `Fin 12`). -/
def editDistProblem : ParamProblem where
  Inst := List (Fin 12) × List (Fin 12) × ℕ; param x := max x.1.length x.2.1.length
  size _ := 1; Yes x := editDist x.1 x.2.1 ≤ x.2.2
/-- Map an `OV` instance (`N ≥ 1`) to `editDistProblem` via Backurs–Indyk. -/
def ovToEditDist (x : ovProblem.Inst) : editDistProblem.Inst :=
  if 1 ≤ x.1 then let s := ovToEdStrings x; (s.1, s.2, ovToEdThresh x) else ([], [0], 0)

/-! ### Completeness & Soundness of `ovToEditDist` (`BI '15`) -/
private theorem bi6CoordU_aligned (a b : Bool) : EditAligned (bi6CoordU a) (bi6CoordV b) (if a && b then 6 else 4) := by
  cases a <;> cases b <;> repeat' (first | exact .nil | (refine .eqMatch _ ?_) | (refine .sub _ _ (by decide) ?_))
private theorem bi6CoordZ_aligned (b : Bool) : EditAligned bi6CoordZ (bi6CoordV b) 4 := by
  cases b <;> repeat' (first | exact .nil | (refine .eqMatch _ ?_) | (refine .sub _ _ (by decide) ?_))
private theorem biVecBody_aligned {d : ℕ} (f g : Fin d → List (Fin 12)) {c : Fin d → ℕ}
    (h : ∀ i : Fin d, EditAligned (f i) (g i) (c i)) :
    EditAligned (biVecBody d f) (biVecBody d g) ((List.finRange d).map c).sum := by
  dsimp only [biVecBody, sepVecBody]; rw [← Nat.zero_add ((List.finRange d).map c).sum]
  refine editAligned_append (editAligned_refl _) ?_
  have gen : ∀ l : List (Fin d), EditAligned (l.map fun i => f i ++ List.replicate (biSepM d) 6).flatten
      (l.map fun i => g i ++ List.replicate (biSepM d) 6).flatten (l.map c).sum := fun l => by
    induction l with
    | nil => simp; exact .nil
    | cons i l ih =>
        simp only [List.map_cons, List.flatten_cons, List.sum_cons]
        exact editAligned_append (editAligned_append (h i) (editAligned_refl _)) ih
  exact gen (List.finRange d)
private theorem biVgUp_aligned_orth {d : ℕ} {u v : Fin d → Bool}
    (horth : ∀ c : Fin d, !(u c && v c) = true) : EditAligned (biVgUp u) (biVgVp v) (4 * d) := by
  have hcoord : ∀ c : Fin d, EditAligned (bi6CoordU (u c)) (bi6CoordV (v c)) 4 := fun c => by
    have h0 := horth c; have hf : (u c && v c) = false := by revert h0; cases u c <;> cases v c <;> simp
    simpa [hf] using bi6CoordU_aligned (u c) (v c)
  have hb := biVecBody_aligned (fun c => bi6CoordU (u c)) (fun c => bi6CoordV (v c)) hcoord
  rw [list_sum_map_const_nat, List.length_finRange, Nat.mul_comm] at hb
  simpa [biVgUp, biVgVp] using editAligned_append hb (editAligned_refl ([7, 7] : List (Fin 12)))
private theorem biZUp_aligned_vgVp {d : ℕ} (v : Fin d → Bool) : EditAligned (biZUp d) (biVgVp v) (4 * d + 2) := by
  have hb := biVecBody_aligned (fun _ : Fin d => bi6CoordZ) (fun c => bi6CoordV (v c))
    fun c => bi6CoordZ_aligned (v c)
  rw [list_sum_map_const_nat, List.length_finRange, Nat.mul_comm] at hb
  simpa [biZUp, biVgVp] using editAligned_append hb (.sub 8 7 (by decide) (.sub 8 7 (by decide) .nil))
private theorem biGA_aligned_orth {d : ℕ} {u v : Fin d → Bool}
    (horth : ∀ c : Fin d, !(u c && v c) = true) : EditAligned (biGA u) (biGB v) (biE0 d) := by
  have h1 := editAligned_append (biVgUp_aligned_orth horth) (editAligned_del_all (biZUp d))
  rw [List.append_nil, biZUp_length, Nat.add_comm] at h1
  have hall := editAligned_append (editAligned_append (editAligned_refl (List.replicate (biK d) (9 : Fin 12))) h1)
    (editAligned_refl (List.replicate (biK d) (9 : Fin 12)))
  rw [Nat.zero_add, Nat.add_zero] at hall; simpa [biGA, biGB, biE0, List.append_assoc] using hall
private theorem biBlock_aligned_any {d : ℕ} (pref : List (Fin 12)) (hp : pref.length = biL d) (v : Fin d → Bool) :
    EditAligned (List.replicate (biK d) 9 ++ pref ++ biZUp d ++ List.replicate (biK d) 9) (biGB v) (biE1 d) := by
  have h1 := editAligned_append (editAligned_del_all pref) (biZUp_aligned_vgVp v); rw [List.nil_append, hp] at h1
  have hall := editAligned_append (editAligned_append (editAligned_refl (List.replicate (biK d) (9 : Fin 12))) h1)
    (editAligned_refl (List.replicate (biK d) (9 : Fin 12)))
  rw [Nat.zero_add, Nat.add_zero] at hall; simpa [biGB, biE1, biE0, Nat.add_assoc, List.append_assoc] using hall
private theorem editAligned_disjoint_pad_left {α : Type} (xs pad : List α)
    (hlen : xs.length ≤ pad.length) (hdisj : ∀ x ∈ xs, ∀ y ∈ pad, x ≠ y) : EditAligned xs pad pad.length := by
  induction xs generalizing pad with
  | nil => exact editAligned_ins_all pad
  | cons a xs ih => cases pad with
      | nil => simp at hlen
      | cons b pad' =>
          have ih' := ih pad' (by simpa using hlen)
            fun x hx y hy => hdisj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
          simpa [List.length_cons] using EditAligned.sub a b (hdisj a List.mem_cons_self b List.mem_cons_self) ih'
private theorem editAligned_foldr_blocks {α : Type} (F2 : List α) :
    ∀ (bs1 bs2 : List (List α)) (cs : List ℕ), bs1.length = bs2.length → cs.length = bs1.length →
      (∀ i (hi1 : i < bs1.length) (hi2 : i < bs2.length) (hic : i < cs.length),
        EditAligned (bs1[i]'hi1) (bs2[i]'hi2) (cs[i]'hic)) →
      EditAligned (bs1.foldr (fun b rest => F2 ++ b ++ rest) F2)
        (bs2.foldr (fun b rest => F2 ++ b ++ rest) F2) cs.sum
  | [], [], [], _, _, _ => by simpa using editAligned_refl F2
  | b1 :: bs1, b2 :: bs2, c0 :: cs, hlen, hclen, hall => by
      simp only [List.foldr_cons, List.sum_cons]
      have hc0 := hall 0 (by simp) (by simp) (by simp); simp only [List.getElem_cons_zero] at hc0
      have hrest := editAligned_foldr_blocks F2 bs1 bs2 cs (by simpa using hlen) (by simpa using hclen)
        fun i hi1 hi2 hic => by
          simpa only [List.getElem_cons_succ] using
            hall (i + 1) (Nat.succ_lt_succ hi1) (Nat.succ_lt_succ hi2) (Nat.succ_lt_succ hic)
      have hpre := editAligned_append (editAligned_refl F2) hc0; rw [Nat.zero_add] at hpre
      simpa [List.append_assoc] using editAligned_append hpre hrest
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ | _ :: _, _ :: _, [], _, h, _ => by simp at h
private theorem bi6CoordU_no_ge4 (b : Bool) : ∀ x ∈ bi6CoordU b, x.val ≤ 3 := by cases b <;> decide
private theorem bi6CoordV_no_gt4 (b : Bool) : ∀ x ∈ bi6CoordV b, x.val ≤ 4 := by cases b <;> decide
private theorem biSepM_pos (d : ℕ) : 1 ≤ biSepM d := by dsimp [biSepM]; omega
private theorem biVecBody_bound {d : ℕ} (f : Fin d → List (Fin 12)) (k : ℕ) (hk : 6 ≤ k)
    (hf : ∀ i x, x ∈ f i → x.val ≤ k) : ∀ x ∈ biVecBody d f, x.val ≤ k := fun x hx => by
  rcases (sepVecBody_mem_iff 6 (biSepM_pos d) _ x).mp hx with rfl | ⟨i, hi⟩; exact hk; exact hf i x hi
private theorem biVgUp_bound {d : ℕ} (u : Fin d → Bool) : ∀ x ∈ biVgUp u, x.val ≤ 7 := fun x hx => by
  rcases List.mem_append.mp hx with h | h
  · exact biVecBody_bound _ 7 (by decide) (fun i x hx => (bi6CoordU_no_ge4 (u i) x hx).trans (by decide)) x h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> decide
private theorem biVgVp_bound {d : ℕ} (v : Fin d → Bool) : ∀ x ∈ biVgVp v, x.val ≤ 7 := fun x hx => by
  rcases List.mem_append.mp hx with h | h
  · exact biVecBody_bound _ 7 (by decide) (fun i x hx => (bi6CoordV_no_gt4 (v i) x hx).trans (by decide)) x h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> decide
private theorem biZUp_bound (d : ℕ) : ∀ x ∈ biZUp d, x.val ≤ 8 := fun x hx => by
  rcases List.mem_append.mp hx with h | h
  · exact biVecBody_bound _ 8 (by decide) (fun _ x hx => (by decide : ∀ x ∈ bi6CoordZ, x.val ≤ 8) x hx) x h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> decide
private theorem biGA_bound {d : ℕ} (u : Fin d → Bool) : ∀ x ∈ biGA u, x.val ≤ 9 := fun x hx => by
  simp only [biGA, List.mem_append, List.mem_replicate] at hx
  rcases hx with ((⟨_, rfl⟩ | h) | h) | ⟨_, rfl⟩ <;>
    first | decide | exact (biVgUp_bound u x h).trans (by decide) | exact (biZUp_bound d x h).trans (by decide)
private theorem biGB_bound {d : ℕ} (v : Fin d → Bool) : ∀ x ∈ biGB v, x.val ≤ 9 := fun x hx => by
  simp only [biGB, List.mem_append, List.mem_replicate] at hx
  rcases hx with (⟨_, rfl⟩ | h) | ⟨_, rfl⟩ <;> first | decide | exact (biVgVp_bound v x h).trans (by decide)
private theorem biGD_bound (d : ℕ) : ∀ x ∈ biGD d, x.val ≤ 9 := fun x hx => by
  simp only [biGD, List.mem_append, List.mem_replicate] at hx
  rcases hx with ((⟨_, rfl⟩ | h) | h) | ⟨_, rfl⟩ <;> first | decide | exact (biZUp_bound d x h).trans (by decide)
private theorem biGA_no10 {d : ℕ} (u : Fin d → Bool) : ∀ x ∈ biGA u, x ≠ (10 : Fin 12) := fun x hx h =>
  absurd (h ▸ biGA_bound u x hx) (by decide)
private theorem biGB_no10 {d : ℕ} (v : Fin d → Bool) : ∀ x ∈ biGB v, x ≠ (10 : Fin 12) := fun x hx h =>
  absurd (h ▸ biGB_bound v x hx) (by decide)
private theorem biGD_no10 (d : ℕ) : ∀ x ∈ biGD d, x ≠ (10 : Fin 12) := fun x hx h =>
  absurd (h ▸ biGD_bound d x hx) (by decide)
private theorem ovToEdText_no11 {N d : ℕ} (U : Fin N → Fin d → Bool) : ∀ x ∈ ovToEdText U, x ≠ (11 : Fin 12) := by
  intro x hx heq; subst heq; dsimp only [ovToEdText] at hx
  simp only [List.mem_append, List.mem_replicate, List.mem_flatten, List.mem_map] at hx
  rcases hx with ⟨_, h⟩ | ⟨_, ⟨b, hb, rfl⟩, hxb⟩
  · exact absurd h (by decide)
  · rcases List.mem_append.mp hxb with hxb | hxb
    · rcases mem_paddedBlocks hb with rfl | ⟨i, rfl⟩ <;>
        [exact absurd (biGD_bound d 11 hxb) (by decide); exact absurd (biGA_bound (U i) 11 hxb) (by decide)]
    · exact absurd (List.mem_replicate.mp hxb).2 (by decide)
private theorem editAligned_all_const_unused_left {α : Type} [DecidableEq α]
    {z ys : List α} {q : ℕ} (c : α) (hy : ∀ y ∈ ys, y = c) (h : EditAligned z ys q) :
    (z.filter fun x => !decide (x = c)).length ≤ q := by
  induction h with
  | nil => simp
  | @eqMatch a _ _ _ _ ih =>
      simp only [List.filter_cons, hy a List.mem_cons_self, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ih fun y hm => hy y (List.mem_cons_of_mem _ hm)
  | sub _ _ _ _ ih =>
      have := ih fun y hm => hy y (List.mem_cons_of_mem _ hm)
      simp only [List.filter_cons]; split_ifs <;> simp <;> omega
  | del _ _ ih => have := ih hy; simp only [List.filter_cons]; split_ifs <;> simp <;> omega
  | ins _ _ ih => exact (ih fun y hm => hy y (List.mem_cons_of_mem _ hm)).trans (Nat.le_succ _)
private theorem between_tens_in_foldr {α : Type} [DecidableEq α] (ten : α) (F2 : List α) (hF2 : ∀ x ∈ F2, x = ten) :
    ∀ (bs : List (List α)), (∀ b ∈ bs, ∀ x ∈ b, x ≠ ten) → ∀ (pref mid suf : List α),
      pref ++ (ten :: mid) ++ (ten :: suf) = bs.foldr (fun b rest => F2 ++ b ++ rest) F2 →
      (∀ x ∈ mid, x = ten) ∨ (∃ m1 m2 : List α, mid = m1 ++ F2 ++ m2) ∨
        (∃ b ∈ bs, ∃ mL mR : List α, (∀ x ∈ mL, x = ten) ∧ (∀ x ∈ mR, x = ten) ∧ mid = mL ++ b ++ mR)
  | [], _, pref, mid, suf, heq => by
      left; intro x hx; have hm : x ∈ pref ++ (ten :: mid) ++ (ten :: suf) := by simp [hx]
      rw [heq] at hm; exact hF2 x hm
  | b :: bs, hbs, pref, mid, suf, heq => by
      simp only [List.foldr_cons] at heq
      have hlen : pref.length + 1 + mid.length + 1 + suf.length =
          F2.length + b.length + (bs.foldr (fun b rest => F2 ++ b ++ rest) F2).length := by
        have := congrArg List.length heq; simp only [List.length_append, List.length_cons] at this; omega
      have hb_no : ∀ x ∈ b, x ≠ ten := hbs b List.mem_cons_self
      let LHS := pref ++ (ten :: mid) ++ (ten :: suf)
      let RHS := F2 ++ b ++ bs.foldr (fun b rest => F2 ++ b ++ rest) F2
      have get_ne_ten : ∀ idx, F2.length ≤ idx → idx < F2.length + b.length → LHS[idx]? ≠ some ten :=
        fun idx h1 h2 heq' => by
          have hget : LHS[idx]? = RHS[idx]? := congrArg (fun l => l[idx]?) heq; dsimp only [RHS] at hget
          rw [hget, List.append_assoc, List.getElem?_append_right h1, List.getElem?_append_left (by omega),
            List.getElem?_eq_getElem (by omega), Option.some.injEq] at heq'
          exact hb_no b[idx - F2.length] (List.getElem_mem (by omega)) heq'
      have hp1 : pref.length < F2.length ∨ F2.length + b.length ≤ pref.length := by
        by_contra; apply get_ne_ten pref.length (by omega) (by omega)
        dsimp only [LHS]; rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
      rcases hp1 with hp1_lt | hp1_ge
      · have hp2 : pref.length + 1 + mid.length < F2.length ∨ F2.length + b.length ≤ pref.length + 1 + mid.length := by
          by_contra; apply get_ne_ten (pref.length + 1 + mid.length) (by omega) (by omega)
          dsimp only [LHS]; rw [List.getElem?_append_right (by simp; omega),
            show pref.length + 1 + mid.length - (pref ++ ten :: mid).length = 0 by simp; omega]; rfl
        rcases hp2 with hp2_lt | hp2_ge
        · left; intro x hx; have htk := congrArg (List.take (pref.length + 1 + mid.length)) heq
          rw [List.take_left' (by simp; omega), List.append_assoc, List.take_append_of_le_length (by omega)] at htk
          have hx' : x ∈ pref ++ ten :: mid := by simp [hx]
          rw [htk] at hx'; exact hF2 x (List.mem_of_mem_take hx')
        · right; let k := F2.length - (pref.length + 1); have hk_le : k + b.length ≤ mid.length := by dsimp [k]; omega
          let R := bs.foldr (fun b rest => F2 ++ b ++ rest) F2
          let mL := mid.take k; let L2 := (mid.drop k).take b.length; let mR := mid.drop (k + b.length)
          have hm_len : mL.length = k := List.length_take_of_le (by omega)
          have hmid_eq : mid = mL ++ L2 ++ mR := by
            have hd : mid.drop k = L2 ++ mR := by
              dsimp only [L2, mR]; conv_lhs => rw [← List.take_append_drop b.length (mid.drop k), List.drop_drop]
            dsimp only [mL]; rw [List.append_assoc, ← hd, List.take_append_drop]
          have hL2_len : L2.length = b.length := by dsimp [L2]; rw [List.length_take, List.length_drop]; omega
          have hsplit : (pref ++ (ten :: mL)) ++ (L2 ++ (mR ++ (ten :: suf))) = F2 ++ (b ++ R) := by
            rw [show (pref ++ (ten :: mL)) ++ (L2 ++ (mR ++ (ten :: suf))) =
              pref ++ (ten :: (mL ++ L2 ++ mR)) ++ (ten :: suf) by simp [List.append_assoc], ← hmid_eq, heq]
            dsimp only [R]; rw [List.append_assoc]
          have hL1_len : (pref ++ (ten :: mL)).length = F2.length := by simp [hm_len, k]; omega
          have hL1_eq : pref ++ (ten :: mL) = F2 := by
            have htk := congrArg (List.take F2.length) hsplit; rwa [List.take_left' hL1_len, List.take_left] at htk
          have hrest1 : L2 ++ (mR ++ (ten :: suf)) = b ++ R := by
            have hdr := congrArg (List.drop F2.length) hsplit; rwa [List.drop_left' hL1_len, List.drop_left] at hdr
          have hL2_eq : L2 = b := by
            have htk := congrArg (List.take b.length) hrest1; rwa [List.take_left' hL2_len, List.take_left] at htk
          have hmR_eq : mR ++ (ten :: suf) = R := by
            have hdr := congrArg (List.drop b.length) hrest1; rwa [List.drop_left' hL2_len, List.drop_left] at hdr
          have hmL_ten : ∀ x ∈ mL, x = ten :=
            fun x hx => hF2 x (hL1_eq ▸ List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hx)))
          cases bs with
          | nil =>
              right; refine ⟨b, List.mem_cons_self, mL, mR, hmL_ten,
                (fun x hx => hF2 x (by dsimp [R] at hmR_eq; rw [← hmR_eq]; simp [hx])), by simpa [hL2_eq] using hmid_eq⟩
          | cons b' bs' =>
              dsimp only [R, List.foldr_cons] at hmR_eq; by_cases hmR_sm : mR.length ≤ F2.length
              · right; refine ⟨b, List.mem_cons_self, mL, mR, hmL_ten, (fun x hx => by
                  have htk := congrArg (List.take mR.length) hmR_eq
                  rw [List.take_left, List.append_assoc F2 b', List.take_append_of_le_length hmR_sm] at htk
                  exact hF2 x (List.mem_of_mem_take (htk ▸ hx))), by simpa [hL2_eq] using hmid_eq⟩
              · left; have htk := congrArg (List.take F2.length) hmR_eq
                rw [List.take_append_of_le_length (by omega), List.append_assoc F2 b', List.take_left] at htk
                refine ⟨mL ++ b, mR.drop F2.length, ?_⟩
                rw [hmid_eq, hL2_eq]; conv_lhs => rw [← List.take_append_drop F2.length mR, htk]
                simp [List.append_assoc]
      · have hdr := congrArg (List.drop (F2.length + b.length)) heq
        rw [List.append_assoc, List.drop_append_of_le_length hp1_ge, List.append_assoc, ← List.append_assoc F2 b,
          List.drop_left' (by simp),
          ← List.append_assoc (pref.drop (F2.length + b.length)) (ten :: mid) (ten :: suf)] at hdr
        exact between_tens_in_foldr ten F2 hF2 bs (fun b' hb' => hbs b' (List.mem_cons_of_mem _ hb'))
          (pref.drop (F2.length + b.length)) mid suf hdr |> Or.imp id (Or.imp id fun ⟨b', hb', d⟩ =>
            ⟨b', List.mem_cons_of_mem _ hb', d⟩)
private theorem ovToEditDist_completeness {N d : ℕ} (hN : 1 ≤ N) (U V : Fin N → Fin d → Bool)
    (horth : HasOrthogonalPair U V) :
    editDist (ovToEdStrings ⟨N, d, U, V⟩).1 (ovToEdStrings ⟨N, d, U, V⟩).2 ≤ ovToEdThresh ⟨N, d, U, V⟩ := by
  rcases horth with ⟨i₀, j₀, hij⟩; refine editDist_le_of_aligned ?_; dsimp only [ovToEdStrings, ovToEdThresh]
  set T := ovToEdText U; set P := ovToEdPat V
  set Zpad := List.replicate T.length (11 : Fin 12); set F2 := List.replicate (ovToEdK2 N d) (10 : Fin 12)
  let s := (N - 1) + i₀.val - j₀.val
  let blocksT := paddedBlocks N (biGD d) (fun i => biGA (U i))
  let blocksP : List (List (Fin 12)) := (List.finRange N).map (fun j => biGB (V j))
  have hblocksT_len : blocksT.length = (N - 1) + N + (N - 1) := paddedBlocks_len N _ _
  let bPre := blocksT.take s; let bMid := (blocksT.drop s).take N; let bSuf := blocksT.drop (s + N)
  have hblocks_split : blocksT = bPre ++ bMid ++ bSuf := paddedBlocks_mid_split _ _ s
  have hbMid_len : bMid.length = N := by dsimp [bMid]; rw [List.length_take, List.length_drop, hblocksT_len]; omega
  have hT_eq : T = (bPre.map fun b => F2 ++ b).flatten ++ bMid.foldr (fun b rest => F2 ++ b ++ rest) F2 ++
      (bSuf.map fun b => b ++ F2).flatten := by
    dsimp only [T, ovToEdText]; change F2 ++ (blocksT.map fun b => b ++ F2).flatten = _
    rw [interleaveF2_eq F2 blocksT, hblocks_split, foldr_blocks_split_mid]
  have hP_eq : P = blocksP.foldr (fun b rest => F2 ++ b ++ rest) F2 := interleaveF2_eq F2 blocksP
  let tPre := (bPre.map fun b => F2 ++ b).flatten; let tMid := bMid.foldr (fun b rest => F2 ++ b ++ rest) F2
  let tSuf := (bSuf.map fun b => b ++ F2).flatten
  have htLen : tPre.length + tMid.length + tSuf.length = T.length := by
    simpa only [tPre, tMid, tSuf, List.length_append] using (congrArg List.length hT_eq).symm
  have hpad : ∀ {w : List (Fin 12)}, w.length ≤ T.length → (∀ x ∈ w, x ∈ T) → EditAligned w Zpad T.length :=
    fun hwlen hwmem => by
      rw [show T.length = Zpad.length by simp [Zpad]]
      exact editAligned_disjoint_pad_left _ Zpad (by simpa [Zpad] using hwlen)
        fun x hx y hy => (List.mem_replicate.mp hy).2 ▸ ovToEdText_no11 U x (hwmem x hx)
  have hpre_pad := hpad (w := tPre) (by omega) (fun x hx => by rw [hT_eq]; simp [tPre, hx])
  have hsuf_pad := hpad (w := tSuf) (by omega) (fun x hx => by rw [hT_eq]; simp [tSuf, hx])
  let costs : List ℕ := (List.finRange N).map fun j => if j = j₀ then biE0 d else biE1 d
  have h2le : 2 ≤ N * biE1 d :=
    (show 2 ≤ biE1 d by dsimp [biE1, biE0, biL, biSepM]; omega).trans (Nat.le_mul_of_pos_left _ hN)
  have hcosts_sum : costs.sum = N * biE1 d - 2 := by
    have hs := scores_sum_one_special j₀ (biE0 d) (biE1 d); dsimp [costs, biE1] at hs ⊢; omega
  have hmid_al : EditAligned tMid P costs.sum := by
    rw [hP_eq]; refine editAligned_foldr_blocks F2 bMid blocksP costs (by simp [blocksP, hbMid_len])
      (by simp [costs, hbMid_len]) fun j hj1 hj2 hjc => ?_
    have hjN : j < N := by omega
    rw [show bMid[j]'hj1 = blocksT[s + j]'(by rw [hblocksT_len]; omega) by
        dsimp [bMid]; rw [List.getElem_take, List.getElem_drop],
      show blocksP[j]'hj2 = biGB (V ⟨j, hjN⟩) by simp [blocksP],
      show costs[j]'hjc = if (⟨j, hjN⟩ : Fin N) = j₀ then biE0 d else biE1 d by simp [costs]]
    dsimp only [blocksT]; rw [paddedBlocks_getElem]
    by_cases hj_eq : (⟨j, hjN⟩ : Fin N) = j₀
    · have hsj : s + j = (N - 1) + i₀.val := by have := congrArg Fin.val hj_eq; dsimp [s] at *; omega
      have h1 : ¬ (s + j < N - 1) := by omega
      have h2 : s + j < (N - 1) + N := by have := i₀.isLt; omega
      simp only [hj_eq, ↓reduceIte, h1, h2, ↓reduceDIte]
      rw [show (⟨s + j - (N - 1), by omega⟩ : Fin N) = i₀ from Fin.ext (by dsimp; omega)]
      exact biGA_aligned_orth hij
    · simp only [hj_eq, ↓reduceIte]; split_ifs <;> first
        | exact biBlock_aligned_any (biZUp d) (biZUp_length d) _
        | exact biBlock_aligned_any (biVgUp _) (biVgUp_length _) _
  have hall := editAligned_append (editAligned_append hpre_pad hmid_al) hsuf_pad; rw [hcosts_sum, ← hT_eq] at hall
  rwa [show T.length + (N * biE1 d - 2) + T.length = 2 * T.length + N * biE1 d - 2 by omega] at hall
private theorem prefix_ne_ten_append {α : Type} (ten : α) {u mL rest : List α}
    (hu : ∀ x ∈ u, x ≠ ten) (hmL : ∀ x ∈ mL, x = ten) (h : ∃ s, u ++ s = mL ++ rest) : u = [] ∨ mL = [] := by
  by_contra hboth; rcases h with ⟨s, hs⟩; cases u with
  | nil => exact hboth (Or.inl rfl)
  | cons a _ => cases mL with
      | nil => exact hboth (Or.inr rfl)
      | cons b _ =>
          simp only [List.cons_append, List.cons.injEq] at hs
          exact hu a List.mem_cons_self (hs.1 ▸ hmL b List.mem_cons_self)
private theorem strip_prefix_ten {α : Type} (ten : α) {u y v mL b mR : List α}
    (hmL : ∀ x ∈ mL, x = ten) (hmR : ∀ x ∈ mR, x = ten) (hu : ∀ x ∈ u, x ≠ ten) (hv : ∀ x ∈ v, x ≠ ten)
    (h : u ++ y ++ v = mL ++ b ++ mR) :
    ∃ yL y' : List α, ∃ i : ℕ, y = yL ++ y' ∧ (∀ x ∈ yL, x = ten) ∧ y' ++ v = b.drop i ++ mR := by
  rcases prefix_ne_ten_append ten hu hmL ⟨y ++ v, by simpa [List.append_assoc] using h⟩ with rfl | rfl
  · simp only [List.nil_append] at h
    have hmL_le : mL.length ≤ y.length := by
      by_contra hlt; have hlen_v : 0 < v.length := by have := congrArg List.length h; simp at this; omega
      have hget := congrArg (fun l => l[y.length]?) h
      rw [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_eq_getElem hlen_v,
        List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega),
        Option.some.injEq] at hget
      exact hv _ (List.getElem_mem _) (hget.trans (hmL _ (List.getElem_mem _)))
    have hy_eq : y.take mL.length = mL := by
      have htk := congrArg (List.take mL.length) h
      rwa [List.take_append_of_le_length hmL_le, List.append_assoc, List.take_left] at htk
    have hrest := congrArg (List.drop mL.length) h
    rw [List.drop_append_of_le_length hmL_le, List.append_assoc, List.drop_left] at hrest
    exact ⟨mL, y.drop mL.length, 0, by conv_lhs => rw [← List.take_append_drop mL.length y, hy_eq],
      hmL, by simpa using hrest⟩
  · simp only [List.nil_append] at h
    have hul : u.length ≤ b.length := by
      by_contra hgt; have hlen_mR : 0 < mR.length := by have := congrArg List.length h; simp at this; omega
      have hget := congrArg (fun l => l[b.length]?) h
      rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega),
        List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_eq_getElem hlen_mR,
        Option.some.injEq] at hget
      exact hu _ (List.getElem_mem _) (hget.trans (hmR _ (List.getElem_mem _)))
    have hrest := congrArg (List.drop u.length) h
    rw [List.append_assoc u, List.drop_left, List.drop_append_of_le_length hul] at hrest
    exact ⟨[], y, u.length, rfl, (fun _ hx => by simp at hx), hrest⟩
private theorem eq_append_of_no_ten {α : Type} (ten : α) {u y v mL b mR : List α}
    (hmL : ∀ x ∈ mL, x = ten) (hmR : ∀ x ∈ mR, x = ten) (hu : ∀ x ∈ u, x ≠ ten)
    (hv : ∀ x ∈ v, x ≠ ten) (_hb : ∀ x ∈ b, x ≠ ten) (h : u ++ y ++ v = mL ++ b ++ mR) :
    ∃ yL yMid yR : List α, y = yL ++ yMid ++ yR ∧
      (∀ x ∈ yL, x = ten) ∧ (∀ x ∈ yR, x = ten) ∧ ∃ i len : ℕ, yMid = (b.drop i).take len := by
  obtain ⟨yL, y', i, hy1, hyL, hy'v⟩ := strip_prefix_ten ten hmL hmR hu hv h
  have hrev : v.reverse ++ y'.reverse ++ [] = mR.reverse ++ (b.drop i).reverse ++ [] := by
    simpa [List.reverse_append, List.append_assoc] using congrArg List.reverse hy'v
  obtain ⟨yRr, yMr, j, hy'r, hyRr, hM⟩ := strip_prefix_ten ten (fun x hx => hmR x (List.mem_reverse.mp hx))
    (fun _ hx => by simp at hx) (fun x hx => hv x (List.mem_reverse.mp hx)) (fun _ hx => by simp at hx) hrev
  have hMr_eq : yMr = (b.drop i).reverse.drop j := by simpa using hM
  have hy'_eq : y' = yMr.reverse ++ yRr.reverse := by
    have := congrArg List.reverse hy'r; simpa [List.reverse_append] using this
  refine ⟨yL, yMr.reverse, yRr.reverse, by rw [hy1, hy'_eq, List.append_assoc], hyL,
    (fun x hx => hyRr x (List.mem_reverse.mp hx)), i, (b.drop i).length - j, ?_⟩
  by_cases hj : j ≤ (b.drop i).length
  · have hrev_drop : (b.drop i).reverse.drop j = ((b.drop i).take ((b.drop i).length - j)).reverse := by
      let l := b.drop i; have h := congrArg List.reverse (List.take_append_drop (l.length - j) l)
      rw [List.reverse_append] at h; have hdr := congrArg (List.drop (l.drop (l.length - j)).length) h
      have hld : (l.drop (l.length - j)).length = j := by rw [List.length_drop]; dsimp only [l] at *; omega
      rw [← List.length_reverse (as := l.drop (l.length - j)), List.drop_left, List.length_reverse, hld] at hdr
      exact hdr.symm
    rw [hMr_eq, hrev_drop, List.reverse_reverse]
  · rw [List.length_drop] at hj
    rw [hMr_eq, List.drop_eq_nil_of_le (by simp [List.length_reverse, List.length_drop]; omega), List.reverse_nil,
      show (b.drop i).length - j = 0 by rw [List.length_drop]; omega, List.take_zero]
private theorem bi_strip_unused_side (FL mid_T FR z1 rest : List (Fin 12)) (q1 : ℕ)
    (hFL9 : ∀ x ∈ FL, x = (9 : Fin 12)) (hmid9 : ∀ x ∈ mid_T, x ≠ (9 : Fin 12))
    (hz1_n9 : (z1.filter fun x => !decide (x = (9 : Fin 12))).length ≤ q1) (hall : FL ++ mid_T ++ FR = z1 ++ rest) :
    (mid_T.length ≤ z1.length - FL.length → mid_T.length ≤ q1) ∧
    (z1.length - FL.length < mid_T.length → FL.length ≤ z1.length → z1.length - FL.length ≤ q1) := by
  constructor
  · intro hd; by_cases hm0 : mid_T.length = 0; · omega
    have hsub : mid_T = (z1.drop FL.length).take mid_T.length := by
      have htk := congrArg (fun l => (l.drop FL.length).take mid_T.length) hall
      rwa [List.append_assoc, List.drop_left, List.take_left, List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by rw [List.length_drop]; omega)] at htk
    have hmf : mid_T.length ≤ (z1.filter fun x => !decide (x = (9 : Fin 12))).length := by
      rw [← filter_length_eq_self (fun x => !decide (x = (9 : Fin 12))) mid_T
        (fun x hx => by simp [hmid9 x hx]), hsub]
      exact (filter_length_take_le _ _ _).trans (filter_length_drop_le _ _ _)
    omega
  · intro hd hFL_z1
    have hz1_eq : z1 = FL ++ mid_T.take (z1.length - FL.length) := by
      have htk := congrArg (List.take z1.length) hall
      rw [List.take_left, List.append_assoc FL mid_T FR, List.take_append, List.take_of_length_le hFL_z1,
        List.take_append_of_le_length (by omega)] at htk; exact htk.symm
    have hf1 : (z1.filter fun x => !decide (x = (9 : Fin 12))).length = z1.length - FL.length := by
      conv_lhs => rw [hz1_eq]
      rw [List.filter_append, List.length_append,
        filter_length_eq_zero _ _ (fun x hx => by simp [hFL9 x hx]),
        filter_length_eq_self _ _ (fun x hx => by simp [hmid9 x (List.mem_of_mem_take hx)]),
        Nat.zero_add, List.length_take]; omega
    omega
private theorem bi_strip_F_sub (d : ℕ) (mid_T vgVp : List (Fin 12))
    (hmid : ∀ x ∈ mid_T, x ≠ (9 : Fin 12)) (hvg : ∀ x ∈ vgVp, x ≠ (9 : Fin 12)) (i len q : ℕ) (hq_lt : q < biK d)
    (h : EditAligned (((List.replicate (biK d) (9 : Fin 12) ++ mid_T ++
        List.replicate (biK d) (9 : Fin 12)).drop i).take len)
      (List.replicate (biK d) (9 : Fin 12) ++ vgVp ++ List.replicate (biK d) (9 : Fin 12)) q) :
    mid_T.length ≤ q ∨ ∃ q' ≤ q, EditAligned mid_T vgVp q' := by
  set F := List.replicate (biK d) (9 : Fin 12); set s := ((F ++ mid_T ++ F).drop i).take len
  have hF_len : F.length = biK d := List.length_replicate
  have hF_9 : ∀ x ∈ F, x = (9 : Fin 12) := fun x hx => (List.mem_replicate.mp hx).2
  have hF_c9 : F.count 9 = biK d := by simp [F]
  have hP_c9 : (F ++ vgVp ++ F).count 9 = 2 * biK d := by
    simp only [List.count_append, hF_c9, List.count_eq_zero.mpr (fun hm => hvg 9 hm rfl)]; omega
  have hm_c9 : mid_T.count 9 = 0 := List.count_eq_zero.mpr (fun hm => hmid 9 hm rfl)
  have hi_lt : i < F.length := by
    by_contra hi_ge
    have hs_eq : s = ((mid_T ++ F).drop (i - F.length)).take len := by
      dsimp [s]; rw [List.append_assoc, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
    have hsc := (count_take_le (9 : Fin 12) _ len).trans ((count_drop_le 9 (mid_T ++ F) (i - F.length)).trans_eq
      (by rw [List.count_append, hm_c9, Nat.zero_add, hF_c9]))
    rw [← hs_eq] at hsc; have hc := (editAligned_count_diff (9 : Fin 12) h).2; omega
  have hlen_gt : F.length + mid_T.length < i + len := by
    by_contra hle
    have hs_eq : s = ((F ++ mid_T).drop i).take len := by
      dsimp [s]; rw [List.append_assoc, List.drop_append, show i - F.length = 0 by omega, List.drop_zero,
        ← List.append_assoc, List.take_append_of_le_length (by simp [List.length_append, List.length_drop]; omega)]
      congr 1; rw [List.drop_append, show i - F.length = 0 by omega, List.drop_zero]
    have hsc := (count_take_le (9 : Fin 12) _ len).trans ((count_drop_le 9 (F ++ mid_T) i).trans_eq
      (by rw [List.count_append, hm_c9, Nat.add_zero, hF_c9]))
    rw [← hs_eq] at hsc; have hc := (editAligned_count_diff (9 : Fin 12) h).2; omega
  let FL := F.drop i; let FR := F.take (i + len - (F.length + mid_T.length))
  have hs_eq : s = FL ++ mid_T ++ FR := by
    dsimp only [s, FL, FR]; rw [List.append_assoc, List.drop_append, show i - F.length = 0 by omega, List.drop_zero,
      ← List.append_assoc, List.take_append,
      List.take_of_length_le (by simp [List.length_append, List.length_drop]; omega),
      List.length_append, List.length_drop]; congr 1; congr 1; omega
  rw [hs_eq] at h
  obtain ⟨z1, r, q1, qr, hz1, hq1, haz1, har⟩ := editAligned_append_right (by simpa [List.append_assoc] using h)
  obtain ⟨z2, z3, q2, q3, hz2, hq2, haz2, haz3⟩ := editAligned_append_right har
  have hall : FL ++ mid_T ++ FR = z1 ++ z2 ++ z3 := by simpa [List.append_assoc, hz2] using hz1
  have hrev : FR.reverse ++ mid_T.reverse ++ FL.reverse = z3.reverse ++ (z2.reverse ++ z1.reverse) := by
    simpa [List.reverse_append, List.append_assoc] using congrArg List.reverse hall
  have hsideL := bi_strip_unused_side FL mid_T FR z1 (z2 ++ z3) q1 (fun x hx => hF_9 x (List.mem_of_mem_drop hx))
    hmid (editAligned_all_const_unused_left 9 hF_9 haz1) (by simpa [List.append_assoc] using hall)
  have hsideR := bi_strip_unused_side FR.reverse mid_T.reverse FL.reverse z3.reverse (z2.reverse ++ z1.reverse) q3
    (fun x hx => hF_9 x (List.mem_of_mem_take (List.mem_reverse.mp hx))) (fun x hx => hmid x (List.mem_reverse.mp hx))
    (by have := editAligned_all_const_unused_left 9 hF_9 haz3; rwa [List.filter_reverse, List.length_reverse]) hrev
  set dL := z1.length - FL.length; set dR := z3.length - FR.length
  by_cases hdL : mid_T.length ≤ dL; · have := hsideL.1 hdL; exact Or.inl (by omega)
  · by_cases hdR : mid_T.length ≤ dR
    · have := hsideR.1 (by simpa [dR] using hdR); rw [List.length_reverse] at this; exact Or.inl (by omega)
    · have hz1_dL : dL ≤ q1 := by by_cases hle : FL.length ≤ z1.length; exact hsideL.2 (by omega) hle; simp [dL]; omega
      have hz3_dR : dR ≤ q3 := by
        by_cases hle : FR.length ≤ z3.length
        · simpa [dR] using hsideR.2 (by simp [dR] at hdR ⊢; omega) (by simpa using hle)
        · simp [dR]; omega
      have hsplit := list_drop_take_mid_eq FL mid_T FR z1 z2 z3 hall
      by_cases hcov : mid_T.length ≤ dL + dR; · exact Or.inl (by omega)
      · right; set mid' := (mid_T.drop dL).take (mid_T.length - dL - dR)
        rw [hsplit (Nat.not_le.mp hcov), List.append_assoc] at haz2
        obtain ⟨_, _, ha2'⟩ := editAligned_drop_disjoint_prefix (FL.drop z1.length) _ vgVp
          (fun a ha y hy heq => hvg y hy (heq.trans (hF_9 a (List.mem_of_mem_drop (List.mem_of_mem_drop ha))))) haz2
        obtain ⟨q2'', _, ha2''⟩ := editAligned_drop_disjoint_suffix mid' (FR.take (FR.length - z3.length)) vgVp
          (fun a ha y hy heq => hvg y hy (heq.trans (hF_9 a (List.mem_of_mem_take (List.mem_of_mem_take ha))))) ha2'
        have hmid_eq : mid_T = mid_T.take dL ++ mid' ++ mid_T.drop (mid_T.length - dR) := by
          have hlt : dL + dR < mid_T.length := Nat.not_le.mp hcov
          conv_lhs => rw [← List.take_append_drop (mid_T.length - dR) mid_T]
          congr 1; conv_lhs => rw [← List.take_append_drop dL (mid_T.take (mid_T.length - dR))]
          rw [List.take_take, List.drop_take, min_eq_left (by omega : dL ≤ mid_T.length - dR)]
          simp [mid', show mid_T.length - dR - dL = mid_T.length - dL - dR by omega]
        have hleft_del : EditAligned (mid_T.take dL) [] dL := by
          simpa [List.length_take_of_le (by omega : dL ≤ mid_T.length)] using editAligned_del_all (mid_T.take dL)
        have hright_del : EditAligned (mid_T.drop (mid_T.length - dR)) [] dR := by
          simpa [show (mid_T.drop (mid_T.length - dR)).length = dR by simp; omega] using
            editAligned_del_all (mid_T.drop (mid_T.length - dR))
        have hfinal := editAligned_append (editAligned_append hleft_del ha2'') hright_del
        rw [List.nil_append, List.append_nil, ← hmid_eq] at hfinal; exact ⟨dL + q2'' + dR, by omega, hfinal⟩
private theorem bi6CoordV_filter4 (b : Bool) :
    ((bi6CoordV b).filter (fun z => decide (z = (4 : Fin 12)))).length = 4 := by
  cases b <;> decide
private theorem biVgVp_filter4 {d : ℕ} (v : Fin d → Bool) :
    ((biVgVp v).filter (fun z => decide (z = (4 : Fin 12)))).length = 4 * d := by
  dsimp only [biVgVp, biVecBody, sepVecBody]
  rw [List.filter_append, List.length_append, sepMap_filter_eq 6 (biSepM d) d (fun i => bi6CoordV (v i))
    (fun z => decide (z = (4 : Fin 12))) (by decide) 4 (fun i => bi6CoordV_filter4 (v i))]
  simp [Nat.mul_comm]
private theorem biVgVp_filter47 {d : ℕ} (v : Fin d → Bool) :
    ((biVgVp v).filter (fun z => decide (z = (4 : Fin 12)) || decide (z = (7 : Fin 12)))).length = 4 * d + 2 := by
  dsimp only [biVgVp, biVecBody, sepVecBody]
  rw [List.filter_append, List.length_append, sepMap_filter_eq 6 (biSepM d) d (fun i => bi6CoordV (v i))
    (fun z => decide (z = (4 : Fin 12)) || decide (z = (7 : Fin 12))) (by decide) 4 (fun i => by cases v i <;> decide)]
  have h7 : (([7, 7] : List (Fin 12)).filter
      (fun z => decide (z = (4 : Fin 12)) || decide (z = (7 : Fin 12)))).length = 2 := by decide
  rw [h7, Nat.mul_comm]
private theorem biZUp_no47 (d : ℕ) : ∀ z ∈ biZUp d, z ≠ 4 ∧ z ≠ 7 := fun z hz => by
  rcases List.mem_append.mp hz with hz | hz
  · rcases (sepVecBody_mem_iff 6 (biSepM_pos d) _ z).mp hz with rfl | ⟨_, hi⟩
    · exact ⟨by decide, by decide⟩
    · revert hi; fin_cases z <;> decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> exact ⟨by decide, by decide⟩
private theorem biVgUp_no4 {d : ℕ} (u : Fin d → Bool) : ∀ z ∈ biVgUp u, z ≠ 4 := fun z hz => by
  rcases List.mem_append.mp hz with hz | hz
  · rcases (sepVecBody_mem_iff 6 (biSepM_pos d) _ z).mp hz with rfl | ⟨i, hi⟩
    · decide
    · exact fun heq => by subst heq; exact absurd (bi6CoordU_no_ge4 (u i) 4 hi) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl <;> decide
private theorem bi_dummy_lower (d : ℕ) (v : Fin d → Bool) (q : ℕ) (h : EditAligned (biZUp d ++ biZUp d) (biVgVp v) q) :
    biE1 d ≤ q := by
  have hnone : ∀ z ∈ biZUp d ++ biZUp d,
      (decide (z = (4 : Fin 12)) || decide (z = (7 : Fin 12))) = false := fun z hz => by
    rcases List.mem_append.mp hz with hz | hz <;> obtain ⟨h4, h7⟩ := biZUp_no47 d z hz <;> simp [h4, h7]
  have hu := editAligned_unused_lower _ hnone h
  rw [List.length_append, biZUp_length, biVgVp_length, biVgVp_filter47] at hu; dsimp [biE1, biE0]; omega
private theorem bi_nonorth_lower {d : ℕ} (hd : 1 ≤ d) (u v : Fin d → Bool) (c₀ : Fin d) (hu0 : u c₀ = true)
    (hv0 : v c₀ = true) (q : ℕ) (h : EditAligned (biVgUp u ++ biZUp d) (biVgVp v) q) : biE1 d ≤ q := by
  obtain ⟨yL, yR, kA, kB, hyLR, hqk, hA, hB⟩ := editAligned_append_left h (biVgUp u) (biZUp d) rfl
  let p4 : Fin 12 → Bool := fun z => decide (z = 4)
  have hvgU_no4 : ∀ z ∈ biVgUp u, p4 z = false := fun z hz => by simp [p4, biVgUp_no4 u z hz]
  have hzU_no47 : ∀ z ∈ biZUp d, (p4 z || decide (z = (7 : Fin 12))) = false := fun z hz => by
    obtain ⟨h4, h7⟩ := biZUp_no47 d z hz; simp [p4, h4, h7]
  have hA4 := editAligned_unused_lower p4 hvgU_no4 hA
  have hB47 := editAligned_unused_lower (fun z => p4 z || decide (z = (7 : Fin 12))) hzU_no47 hB
  rw [biVgUp_length] at hA4; rw [biZUp_length] at hB47
  have hy_len : yL.length + yR.length = biL d := by simpa [biVgVp_length] using (congrArg List.length hyLR).symm
  have hy_f4 : (yL.filter p4).length + (yR.filter p4).length = 4 * d := by
    have := congrArg (fun l : List (Fin 12) => (l.filter p4).length) hyLR
    rw [biVgVp_filter4, List.filter_append, List.length_append] at this; exact this.symm
  rw [filter_or_disjoint_length p4 (fun z => decide (z = (7 : Fin 12)))
    (fun z => by by_cases hz : z = 4 <;> simp [p4, hz]) yR] at hB47
  have hbody_len : (biVecBody d (fun i => bi6CoordV (v i))).length = biL d - 2 := by
    rw [biVecBody_length d _ fun i => by cases v i <;> rfl]; dsimp [biL]; omega
  have hbiL2 : 2 ≤ biL d := by dsimp [biL]; omega
  by_cases hyR_big : 2 ≤ yR.length
  · have hyR_7 : (yR.filter (fun z => decide (z = (7 : Fin 12)))).length = 2 := by
      have hyR_eq : yR = ((biVecBody d (fun i => bi6CoordV (v i))).drop (biL d - yR.length)) ++ [7, 7] := by
        have htk := congrArg (List.drop yL.length) hyLR; rw [List.drop_left] at htk
        conv_lhs => rw [← htk, show yL.length = biL d - yR.length by omega]; dsimp [biVgVp]
        rw [List.drop_append, show biL d - yR.length - (biVecBody d fun i => bi6CoordV (v i)).length = 0 by omega,
          List.drop_zero]
      have hno7 : ∀ z ∈ (biVecBody d (fun i => bi6CoordV (v i))).drop (biL d - yR.length),
          decide (z = (7 : Fin 12)) = false := fun z hz => by
        simp only [decide_eq_false_iff_not]; rintro rfl
        rcases (sepVecBody_mem_iff 6 (biSepM_pos d) _ 7).mp (List.mem_of_mem_drop hz) with h7 | ⟨i, hi⟩ <;>
          [exact absurd h7 (by decide); exact absurd (bi6CoordV_no_gt4 (v i) 7 hi) (by decide)]
      rw [hyR_eq, List.filter_append, List.length_append, filter_length_eq_zero _ _ hno7, Nat.zero_add]; decide
    dsimp [biE1, biE0]; omega
  · have hyR_suf : yR = ([7, 7] : List (Fin 12)).drop (2 - yR.length) := by
      have h1 := congrArg (List.drop yL.length) hyLR; rw [List.drop_left] at h1
      conv_lhs => rw [← h1]; dsimp [biVgVp]
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]; congr 1; omega
    have hyR_f4 : (yR.filter p4).length = 0 := by rw [hyR_suf]; interval_cases yR.length <;> simp [p4]
    have hkB_ge : biL d ≤ kB := by
      have : (yR.filter (fun z => decide (z = (7 : Fin 12)))).length = yR.length := by
        rw [hyR_suf]; interval_cases yR.length <;> simp
      omega
    by_contra hlt; have hkA_le : kA ≤ 4 * d + 1 := by dsimp [biE1, biE0] at hlt; omega
    let segL_full := List.replicate (biSepM d) (6 : Fin 12) ++
      ((List.finRange c₀.val).map fun j => bi6CoordV (v ⟨j.val, by omega⟩) ++ List.replicate (biSepM d) 6).flatten
    let segR_body := List.replicate (biSepM d) (6 : Fin 12) ++ ((List.finRange (d - 1 - c₀.val)).map fun j =>
      bi6CoordV (v ⟨c₀.val + 1 + j.val, by omega⟩) ++ List.replicate (biSepM d) 6).flatten
    let segR_full := segR_body ++ [7, 7]
    have hvgV_split : biVgVp v = segL_full ++ bi6CoordV true ++ segR_full := by
      dsimp only [biVgVp, biVecBody, segL_full, segR_full, segR_body]
      rw [sepVecBody_split_coord 6 (biSepM d) (fun i => bi6CoordV (v i)) c₀, hv0]; simp [List.append_assoc]
    have hsegL_len : segL_full.length = biSepM d + c₀.val * (6 + biSepM d) := by
      dsimp only [segL_full]; rw [List.length_append, List.length_replicate,
        sepMap_len_sum 6 (biSepM d) c₀.val 6 _ fun j => by cases v _ <;> rfl]
    have hsegR_len : segR_full.length = biSepM d + (d - 1 - c₀.val) * (6 + biSepM d) + 2 := by
      dsimp only [segR_full, segR_body]; rw [List.length_append, List.length_append, List.length_replicate,
        sepMap_len_sum 6 (biSepM d) (d - 1 - c₀.val) 6 _ fun j => by cases v _ <;> rfl]; rfl
    have hbiL_split : biL d = segL_full.length + 6 + segR_full.length := by
      simpa [biVgVp_length, List.length_append, Nat.add_assoc, show (bi6CoordV true).length = 6 from rfl] using
        congrArg List.length hvgV_split
    let segR := segR_full.take (segR_full.length - yR.length)
    have hyL_eq : yL = segL_full ++ bi6CoordV true ++ segR := by
      have htk := congrArg (List.take yL.length) hyLR; rw [List.take_left] at htk; conv_lhs => rw [← htk, hvgV_split]
      rw [List.take_append, List.take_of_length_le (by
        rw [List.length_append, show (bi6CoordV true).length = 6 from rfl]; dsimp [biSepM] at hsegR_len; omega)]
      simp only [List.length_append, show (bi6CoordV true).length = 6 from rfl]; congr 1; dsimp [segR]; congr 1; omega
    rw [hyL_eq, List.append_assoc] at hA
    obtain ⟨qL, qr, kL, kr, hqLr, hqkL, hqL, hqr⟩ := editAligned_append_right hA
    obtain ⟨qMid, qR, kMid', kR, hqMR, hqkMR, hqMid, hqR⟩ := editAligned_append_right hqr
    have hq_all : biVgUp u = qL ++ qMid ++ qR := by simpa [List.append_assoc, hqMR] using hqLr
    have hq_len : qL.length + qMid.length + qR.length = biL d := by
      simpa [biVgUp_length, List.length_append, Nat.add_assoc] using (congrArg List.length hq_all).symm
    have hsegL_f4 : (segL_full.filter p4).length = 4 * c₀.val := by
      dsimp only [segL_full]; rw [sepMap_filter_eq 6 (biSepM d) c₀.val _ p4 (by decide) 4
        (fun j => bi6CoordV_filter4 _), Nat.mul_comm]
    have hsegR_f4 : (segR.filter p4).length = 4 * (d - 1 - c₀.val) := by
      have h2 : segR_full.drop (segR_full.length - yR.length) = ([7, 7] : List (Fin 12)).drop (2 - yR.length) := by
        dsimp only [segR_full]; rw [List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append]
        congr 1; simp; omega
      have hyR_no4 : ((segR_full.drop (segR_full.length - yR.length)).filter p4).length = 0 := by
        rw [h2]; interval_cases yR.length <;> simp [p4]
      have hs := congrArg (fun l : List (Fin 12) => (l.filter p4).length)
        (List.take_append_drop (segR_full.length - yR.length) segR_full)
      rw [List.filter_append, List.length_append, hyR_no4, Nat.add_zero] at hs
      rw [hs]; dsimp only [segR_full, segR_body]
      rw [List.filter_append, List.length_append,
        sepMap_filter_eq 6 (biSepM d) (d - 1 - c₀.val) _ p4 (by decide) 4 (fun j => bi6CoordV_filter4 _),
        show (([7, 7] : List (Fin 12)).filter p4).length = 0 from by decide, Nat.add_zero, Nat.mul_comm]
    have hL4 := hsegL_f4 ▸ editAligned_unused_lower p4 (fun z hz => hvgU_no4 z (by rw [hq_all]; simp [hz])) hqL
    have hR4 := hsegR_f4 ▸ editAligned_unused_lower p4 (fun z hz => hvgU_no4 z (by rw [hq_all]; simp [hz])) hqR
    have hLd := editAligned_length_diff hqL; have hRd := editAligned_length_diff hqR
    have hsegR_len' : segR.length = segR_full.length - yR.length := by dsimp [segR]; rw [List.length_take]; omega
    let M := biSepM d
    let uPre := ((List.finRange c₀.val).map fun j => List.replicate M 6 ++ bi6CoordU (u ⟨j.val, by omega⟩)).flatten
    let uSuf := ((List.finRange (d - 1 - c₀.val)).map fun j =>
      bi6CoordU (u ⟨c₀.val + 1 + j.val, by omega⟩) ++ List.replicate M 6).flatten
    let midW := List.replicate M (6 : Fin 12) ++ bi6CoordU true ++ List.replicate M 6; let sufU := uSuf ++ [7, 7]
    have hmid_window : biVgUp u = uPre ++ (midW ++ sufU) := by
      dsimp only [biVgUp, biVecBody, uPre, uSuf, M, midW, sufU]
      rw [sepVecBody_split_coord 6 (biSepM d) (fun i => bi6CoordU (u i)) c₀, hu0, ← List.append_assoc,
        list_shift_sep_eq (List.replicate (biSepM d) (6 : Fin 12)) c₀.val _]; simp only [List.append_assoc]
    have huPre_len : uPre.length = segL_full.length - M := by
      dsimp [uPre, M]; rw [sepMap_len_sum_pre 6 (biSepM d) c₀.val 6 _ (fun j => by cases u _ <;> rfl), hsegL_len]; omega
    have huSuf_len : sufU.length = segR_full.length - M := by
      dsimp [sufU, uSuf, M]; rw [List.length_append, sepMap_len_sum 6 (biSepM d) (d - 1 - c₀.val) 6 _
        (fun j => by cases u _ <;> rfl), hsegR_len]; simp; omega
    have hM_ge : 4 * d + 2 ≤ M := by dsimp [M, biSepM]; omega
    have hqMid_mem : ∀ z ∈ qMid, z ∈ midW := fun z hz => by
      have hqMid_slice : qMid = ((biVgUp u).drop qL.length).take qMid.length := by
        have h1 := congrArg (fun l => (l.drop qL.length).take qMid.length) hq_all
        rw [List.append_assoc qL qMid qR, List.drop_left, List.take_left] at h1; exact h1.symm
      have hwin_len : midW.length = M + 6 + M := by
        simp [midW, show (bi6CoordU true).length = 6 from rfl, Nat.add_assoc]
      rw [hqMid_slice, hmid_window, List.drop_append,
        List.drop_eq_nil_of_le (by dsimp [M, biSepM] at hsegL_len ⊢; omega),
        List.nil_append, List.drop_append, List.take_append_of_le_length
          (by rw [List.length_drop]; dsimp [M, biSepM] at hsegL_len hsegR_len ⊢; omega)] at hz
      exact List.mem_of_mem_drop (List.mem_of_mem_take hz)
    have hqMid_disj : ∀ z ∈ qMid, ∀ w ∈ bi6CoordV true, z ≠ w := fun z hz w hw heq => by
      subst heq; have hzm := hqMid_mem z hz; simp only [midW, List.mem_append, List.mem_replicate] at hzm
      rcases hzm with (⟨_, rfl⟩ | hzu) | ⟨_, rfl⟩ <;>
        [exact absurd hw (by decide); exact absurd hw ((by decide : ∀ a ∈ bi6CoordU true, a ∉ bi6CoordV true) z hzu);
         exact absurd hw (by decide)]
    have hqMid_le : qMid.length ≤ kMid' := (le_max_left _ _).trans (editAligned_disjoint_le hqMid_disj hqMid)
    have := c₀.isLt; dsimp [M, biSepM] at hsegL_len hsegR_len; omega
private theorem list_split_last_elem {α : Type} [DecidableEq α] (c : α) :
    ∀ l : List α, l.count c ≠ 0 → ∃ pre suf : List α, l = pre ++ c :: suf ∧ ∀ z ∈ suf, z ≠ c
  | [], h => by simp at h
  | a :: l, h => by
      by_cases hc : l.count c = 0
      · have hac : a = c := by by_contra hne; simp [hne, hc] at h
        subst hac; exact ⟨[], l, rfl, fun z hz heq => by subst heq; exact absurd (List.count_pos_iff.mpr hz) (by omega)⟩
      · obtain ⟨pre, suf, hpre, hsuf⟩ := list_split_last_elem c l hc; exact ⟨a :: pre, suf, by simp [hpre], hsuf⟩
private theorem list_split_first_elem {α : Type} [DecidableEq α] (c : α) :
    ∀ l : List α, l.count c ≠ 0 → ∃ pre suf : List α, l = pre ++ c :: suf ∧ ∀ z ∈ pre, z ≠ c
  | [], h => by simp at h
  | a :: l, h => by
      by_cases hac : a = c
      · subst hac; exact ⟨[], l, rfl, fun _ hz => by simp at hz⟩
      · obtain ⟨pre, suf, hpre, hsuf⟩ := list_split_first_elem c l (by simp [hac] at h; exact h)
        exact ⟨a :: pre, suf, by simp [hpre],
          fun z hz => by rcases List.mem_cons.mp hz with rfl | hz'; exact hac; exact hsuf z hz'⟩
private theorem foldr_blocks_amortized_lb {α : Type} [DecidableEq α] (ten : α) (F2 : List α) (hF2 : ∀ z ∈ F2, z = ten)
    (Tblocks : List (List α)) (hTb : ∀ b ∈ Tblocks, ∀ z ∈ b, z ≠ ten) (T : List α)
    (hT : T = Tblocks.foldr (fun b rest => F2 ++ b ++ rest) F2) (E : ℕ) (hE_F2 : 2 * E ≤ F2.length) :
    ∀ (bs : List (List α)), (∀ b ∈ bs, ∀ z ∈ b, z ≠ ten) →
      (∀ b ∈ bs, ∀ y : List α, ∀ q : ℕ, (∀ z ∈ y, z = ten) → EditAligned y b q → E ≤ q) →
      (∀ b ∈ bs, ∀ bT ∈ Tblocks, ∀ i len q : ℕ, EditAligned ((bT.drop i).take len) b q → E ≤ q) →
      ∀ (u0 : List α) (p0 : ℕ) (pre x suf : List α) (k : ℕ), T = pre ++ u0 ++ x ++ suf →
        EditAligned u0 F2 p0 → EditAligned x ((bs.map fun b => b ++ F2).flatten) k →
        2 * bs.length * E ≤ p0 + 2 * k
  | [], _, _, _, _, _, _, _, _, _, _, _, _ => by simp
  | b :: bs, hbs, hGood, hSlice, u0, p0, pre, x, suf, k, hTsplit, hu0, hx => by
      simp only [List.map_cons, List.flatten_cons, List.append_assoc] at hx
      obtain ⟨y0, x1, q0, k1, hyx, _, hy0, hx1⟩ := editAligned_append_right hx
      obtain ⟨u1, xrest, p1, krest, hu1x, _, hu1, hrest⟩ := editAligned_append_right hx1
      have hih := foldr_blocks_amortized_lb ten F2 hF2 Tblocks hTb T hT E hE_F2 bs
        (fun b' hb' => hbs b' (List.mem_cons_of_mem _ hb'))
        (fun b' hb' => hGood b' (List.mem_cons_of_mem _ hb'))
        (fun b' hb' => hSlice b' (List.mem_cons_of_mem _ hb')) u1 p1 (pre ++ u0 ++ y0) xrest suf krest
        (by rw [hTsplit, hyx, hu1x]; simp [List.append_assoc]) hu1 hrest
      have hF2_c : F2.count ten = F2.length := by
        clear * - hF2; induction F2 with
        | nil => simp
        | cons a l ihf => simp [hF2 a List.mem_cons_self, ihf fun z hz => hF2 z (List.mem_cons_of_mem _ hz)]
      have hb_no : ∀ z ∈ b, z ≠ ten := hbs b List.mem_cons_self
      have hstep : 2 * E ≤ p0 + 2 * q0 + p1 := by
        by_cases hu0_10 : u0.count ten = 0; · have := (editAligned_count_diff ten hu0).2; omega
        · by_cases hu1_10 : u1.count ten = 0; · have := (editAligned_count_diff ten hu1).2; omega
          · by_cases hy0_big : F2.length ≤ y0.count ten
            · have := (editAligned_count_diff ten hy0).1
              have hb_c0 : b.count ten = 0 := List.count_eq_zero.mpr (fun hm => hb_no ten hm rfl); omega
            · obtain ⟨u0L, u0R, hu0_eq, hu0R_no⟩ := list_split_last_elem ten u0 hu0_10
              obtain ⟨u1L, u1R, hu1_eq, hu1L_no⟩ := list_split_first_elem ten u1 hu1_10
              have heq_T : (pre ++ u0L) ++ (ten :: (u0R ++ y0 ++ u1L)) ++ (ten :: (u1R ++ xrest ++ suf)) =
                  Tblocks.foldr (fun b rest => F2 ++ b ++ rest) F2 := by
                rw [← hT, hTsplit, hyx, hu1x, hu0_eq, hu1_eq]; simp only [List.append_assoc, List.cons_append]
              rcases between_tens_in_foldr ten F2 hF2 Tblocks hTb (pre ++ u0L) (u0R ++ y0 ++ u1L)
                  (u1R ++ xrest ++ suf) heq_T with
                hall10 | ⟨m1, m2, hF2_mid⟩ | ⟨bT, hbT, mL, mR, hmL, hmR, hmid_eq⟩
              · have := hGood b List.mem_cons_self y0 q0 (fun z hz => hall10 z (by simp [hz])) hy0; omega
              · have hc_mid : (u0R ++ y0 ++ u1L).count ten = y0.count ten := by
                  simp only [List.count_append, List.count_eq_zero.mpr (fun hm => hu0R_no ten hm rfl),
                    List.count_eq_zero.mpr (fun hm => hu1L_no ten hm rfl)]; omega
                have hm_ge : F2.length ≤ (m1 ++ F2 ++ m2).count ten := by simp only [List.count_append, hF2_c]; omega
                rw [← hF2_mid, hc_mid] at hm_ge; omega
              · obtain ⟨yL, yMid, yR, hy0_eq, hyL, hyR, i, len, hyMid_eq⟩ :=
                  eq_append_of_no_ten ten hmL hmR hu0R_no hu1L_no (hTb bT hbT) hmid_eq
                rw [hy0_eq, List.append_assoc] at hy0
                obtain ⟨_, _, hy0'⟩ := editAligned_drop_disjoint_prefix yL (yMid ++ yR) b
                  (fun a ha w hw heq => hb_no w hw (heq.trans (hyL a ha))) hy0
                obtain ⟨q0'', _, hy0''⟩ := editAligned_drop_disjoint_suffix yMid yR b
                  (fun a ha w hw heq => hb_no w hw (heq.trans (hyR a ha))) hy0'
                rw [hyMid_eq] at hy0''; have := hSlice b List.mem_cons_self bT hbT i len q0'' hy0''; omega
      simp only [List.length_cons, Nat.mul_add, Nat.add_mul, Nat.mul_one]; omega
private theorem ovToEditDist_soundness {N d : ℕ} (hN : 1 ≤ N) (U V : Fin N → Fin d → Bool)
    (hle : editDist (ovToEdStrings ⟨N, d, U, V⟩).1 (ovToEdStrings ⟨N, d, U, V⟩).2 ≤ ovToEdThresh ⟨N, d, U, V⟩) :
    HasOrthogonalPair U V := by
  by_cases hd0 : d = 0; · subst hd0; exact ⟨⟨0, hN⟩, ⟨0, hN⟩, fun c => Fin.elim0 c⟩
  have hd1 : 1 ≤ d := by omega
  by_contra hno; dsimp only [ovToEdStrings, ovToEdThresh] at hle
  set T := ovToEdText U; set P := ovToEdPat V
  set Zpad := List.replicate T.length (11 : Fin 12); set F2 := List.replicate (ovToEdK2 N d) (10 : Fin 12)
  let blocksT := paddedBlocks N (biGD d) (fun i => biGA (U i))
  let blocksP : List (List (Fin 12)) := (List.finRange N).map (fun j => biGB (V j))
  obtain ⟨k, hk, halign⟩ :=
    (editDist_le_iff_exists_aligned T (Zpad ++ P ++ Zpad) (2 * T.length + N * biE1 d - 2)).mp hle
  obtain ⟨xL, xr, kL, kr, hxLr, hkkL, hxL, hxr⟩ := editAligned_append_right
    (by simpa [List.append_assoc] using halign : EditAligned T (Zpad ++ (P ++ Zpad)) k)
  obtain ⟨xMid, xR, kMid, kR, hxMR, hkkMR, hxMid, hxR⟩ := editAligned_append_right hxr
  have hT_split : T = xL ++ xMid ++ xR := by simpa [List.append_assoc, hxMR] using hxLr
  have hZ_pad_lb : ∀ {w : List (Fin 12)} {q : ℕ}, (∀ a ∈ w, a ∈ T) → EditAligned w Zpad q → T.length ≤ q :=
    fun hw h => by
      simpa [Zpad] using (le_max_right _ _).trans (editAligned_disjoint_le
        (fun a ha b hb => by rw [(List.mem_replicate.mp hb).2]; exact ovToEdText_no11 U a (hw a ha)) h)
  have hkL_ge := hZ_pad_lb (fun a ha => by rw [hT_split]; simp [ha]) hxL
  have hkR_ge := hZ_pad_lb (fun a ha => by rw [hT_split]; simp [ha]) hxR
  have hTb_no10 : ∀ b ∈ blocksT, ∀ z ∈ b, z ≠ (10 : Fin 12) := fun b hb => by
    rcases mem_paddedBlocks hb with rfl | ⟨i, rfl⟩; exact biGD_no10 d; exact biGA_no10 (U i)
  have hPb_no10 : ∀ b ∈ blocksP, ∀ z ∈ b, z ≠ (10 : Fin 12) := fun b hb => by
    simp only [blocksP, List.mem_map, List.mem_finRange, true_and] at hb; rcases hb with ⟨j, rfl⟩; exact biGB_no10 (V j)
  have hL_ge : 2 * biE1 d ≤ F2.length := by dsimp [F2, ovToEdK2]; rw [List.length_replicate]; omega
  have hGood : ∀ b ∈ blocksP, ∀ y : List (Fin 12), ∀ q : ℕ,
      (∀ z ∈ y, z = (10 : Fin 12)) → EditAligned y b q → biE1 d ≤ q := fun b hb y q hy10 hyb => by
    simp only [blocksP, List.mem_map, List.mem_finRange, true_and] at hb; rcases hb with ⟨j, rfl⟩
    have := (le_max_right _ _).trans
      (editAligned_disjoint_le (fun a ha w hw heq => biGB_no10 (V j) w hw (heq.symm.trans (hy10 a ha))) hyb)
    rw [biGB_length] at this; dsimp [biK, biE1, biE0, biL, biSepM] at this ⊢; omega
  have hSlice : ∀ b ∈ blocksP, ∀ bT ∈ blocksT, ∀ i len q : ℕ, EditAligned ((bT.drop i).take len) b q → biE1 d ≤ q :=
    fun b hb bT hbT i len q hs => by
      simp only [blocksP, List.mem_map, List.mem_finRange, true_and] at hb; rcases hb with ⟨j, rfl⟩
      by_cases hq_big : biK d ≤ q; · dsimp [biK, biE1, biE0, biL, biSepM] at *; omega
      · have hvgV9 : ∀ z ∈ biVgVp (V j), z ≠ (9 : Fin 12) :=
          fun z hz heq => absurd (heq ▸ biVgVp_bound (V j) z hz) (by decide)
        have hzU9 : ∀ z ∈ biZUp d, z ≠ (9 : Fin 12) := fun z hz heq => absurd (heq ▸ biZUp_bound d z hz) (by decide)
        rcases mem_paddedBlocks hbT with rfl | ⟨i0, rfl⟩
        · rcases bi_strip_F_sub d (biZUp d ++ biZUp d) (biVgVp (V j))
              (fun z hz => by rcases List.mem_append.mp hz with hz | hz <;> exact hzU9 z hz)
              hvgV9 i len q (by omega) (by simpa [biGD, biGB, List.append_assoc] using hs) with hlen | ⟨q', hq', ha'⟩
          · rw [List.length_append, biZUp_length] at hlen; dsimp [biE1, biE0, biL, biSepM] at hlen ⊢; omega
          · exact (bi_dummy_lower d (V j) q' ha').trans hq'
        · rcases bi_strip_F_sub d (biVgUp (U i0) ++ biZUp d) (biVgVp (V j)) (fun z hz => by
              rcases List.mem_append.mp hz with hz | hz; exact fun heq => absurd (heq ▸ biVgUp_bound (U i0) z hz)
                (by decide); exact hzU9 z hz)
              hvgV9 i len q (by omega) (by simpa [biGA, biGB, List.append_assoc] using hs) with hlen | ⟨q', hq', ha'⟩
          · rw [List.length_append, biVgUp_length, biZUp_length] at hlen
            dsimp [biE1, biE0, biL, biSepM] at hlen ⊢; omega
          · obtain ⟨c₀, hu0, hv0⟩ := exists_true_pair_of_not_orth hno i0 j
            exact (bi_nonorth_lower hd1 (U i0) (V j) c₀ hu0 hv0 q' ha').trans hq'
  dsimp only [P, ovToEdPat] at hxMid
  obtain ⟨u0, xrest, p0, krest, hxu0, hkMid_eq, hu0, hxrest⟩ := editAligned_append_right hxMid
  have hlb := foldr_blocks_amortized_lb (10 : Fin 12) F2 (fun z hz => (List.mem_replicate.mp hz).2)
    blocksT hTb_no10 T (interleaveF2_eq F2 blocksT) (biE1 d) hL_ge blocksP hPb_no10 hGood hSlice u0 p0 xL xrest xR krest
    (by rw [hT_split, hxu0]; simp only [List.append_assoc]) hu0 hxrest
  rw [show blocksP.length = N by simp [blocksP], Nat.mul_assoc] at hlb
  have h2E1 : 2 ≤ N * biE1 d :=
    (show 2 ≤ biE1 d by dsimp [biE1, biE0, biL, biSepM]; omega).trans (Nat.le_mul_of_pos_left _ hN)
  omega
/-- **Exact Equivalence of `OV → EditDistance` (`BI '15`, `editDist_ovToEditDist_le_iff`):** -/
theorem editDist_ovToEditDist_le_iff (x : ovProblem.Inst) (hx : 1 ≤ x.1) :
    ovProblem.Yes x ↔ editDistProblem.Yes (ovToEditDist x) := by
  rcases x with ⟨N, d, U, V⟩; simp only [ovProblem, editDistProblem, ovToEditDist, hx, ↓reduceIte]
  exact ⟨ovToEditDist_completeness hx U V, ovToEditDist_soundness hx U V⟩
private theorem ovToEditDist_param_le (x : ovProblem.Inst) :
    editDistProblem.param (ovToEditDist x) + 1 ≤ 8800 * (ovProblem.param x + 1) * (ovProblem.size x + 1) ^ 2 := by
  rcases x with ⟨N, d, U, V⟩; dsimp only [editDistProblem, ovToEditDist, ovProblem]
  by_cases hN : 1 ≤ N
  · simp only [hN, ↓reduceIte, ovToEdStrings]
    set T := ovToEdText U; set P := ovToEdPat V; set F2 := List.replicate (ovToEdK2 N d) (10 : Fin 12)
    have hd1 : 1 ≤ (d + 1) ^ 2 := Nat.one_le_pow 2 (d + 1) (by omega)
    have hL : biL d ≤ 20 * (d + 1) ^ 2 := by dsimp [biL, biSepM]; nlinarith
    have hK : biK d ≤ 65 * (d + 1) ^ 2 := by dsimp [biK]; nlinarith
    have hE1 : biE1 d ≤ 26 * (d + 1) ^ 2 := by dsimp [biE1, biE0]; nlinarith
    have hK2 : ovToEdK2 N d ≤ 804 * (d + 1) ^ 2 := by dsimp [ovToEdK2]; nlinarith
    let blocksT := paddedBlocks N (biGD d) (fun i => biGA (U i))
    have hbT_bd := blocks_interleave_len_le blocksT F2 (2 * biK d + 2 * biL d) fun b hb => by
      rcases mem_paddedBlocks hb with rfl | ⟨i, rfl⟩; rw [biGD_length]; rw [biGA_length]
    have hbP_bd := blocks_interleave_len_le ((List.finRange N).map fun j => biGB (V j)) F2 (2 * biK d + 2 * biL d)
      fun b hb => by
        simp only [List.mem_map, List.mem_finRange, true_and] at hb; rcases hb with ⟨j, rfl⟩; rw [biGB_length]; omega
    have hbT_len : blocksT.length ≤ 3 * N := by rw [paddedBlocks_len]; omega
    have hT_len : T.length ≤ 2922 * (N + 1) * (d + 1) ^ 2 := by
      dsimp only [T, ovToEdText]; rw [List.length_append, List.length_replicate]
      calc ovToEdK2 N d + (blocksT.map fun b => b ++ F2).flatten.length
          ≤ ovToEdK2 N d + blocksT.length * (2 * biK d + 2 * biL d + F2.length) := Nat.add_le_add_left hbT_bd _
        _ ≤ (1 + 3 * N) * (2 * biK d + 2 * biL d + ovToEdK2 N d) := by
            rw [show F2.length = ovToEdK2 N d by simp [F2]]; nlinarith
        _ ≤ (3 * (N + 1)) * (974 * (d + 1) ^ 2) := Nat.mul_le_mul (by omega) (by nlinarith)
        _ = 2922 * (N + 1) * (d + 1) ^ 2 := by ring
    have hP_len : P.length ≤ T.length := by
      dsimp only [P, ovToEdPat, T, ovToEdText]
      have h2 := Nat.mul_le_mul (show ((List.finRange N).map fun j => biGB (V j)).length ≤ blocksT.length by
        simp [blocksT, paddedBlocks_len]; omega) (le_refl (2 * biK d + 2 * biL d + F2.length))
      have hbT_eq : (blocksT.map fun b => b ++ F2).flatten.length =
          blocksT.length * (2 * biK d + 2 * biL d + F2.length) := by
        rw [List.length_flatten, List.map_map]; exact list_sum_map_const_fn _ _ _ fun b hb => by
          dsimp [Function.comp_def]; rw [List.length_append]
          rcases mem_paddedBlocks hb with rfl | ⟨i, rfl⟩; rw [biGD_length]; rw [biGA_length]
      rw [List.length_append, List.length_append, List.length_replicate]
      exact Nat.add_le_add_left (hbP_bd.trans (h2.trans_eq hbT_eq.symm)) _
    have hmax : max T.length (List.replicate T.length (11 : Fin 12) ++ P ++
        List.replicate T.length (11 : Fin 12)).length ≤ 3 * T.length := by
      simp only [List.length_append, List.length_replicate]; exact max_le (by omega) (by omega)
    have hnd1 : 1 ≤ (N + 1) * (d + 1) ^ 2 := Nat.mul_pos (Nat.succ_pos _) hd1
    nlinarith [hmax, hT_len, hnd1]
  · simp only [hN, ↓reduceIte]
    have h1 : 1 ≤ (N + 1) * (d + 1) ^ 2 := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos _))
    change max ([] : List (Fin 12)).length [0].length + 1 ≤ _; simp; nlinarith
/-- **`SETH` Implies Edit Distance Has No Strongly Subquadratic Algorithm
(`editDistance_not_subquadratic_of_seth`, `BI '15`):** -/
theorem editDistance_not_subquadratic_of_seth (M : TimeModel) (hSETH : SETH M)
    (hKsatOV : ∀ k : ℕ, ∃ (U : (kSAT k).Inst → ℕ) (Ku cu : ℕ),
      (∀ x : (kSAT k).Inst, U x ≤ Ku * 2 ^ (x.1 - x.1 / 2) * ((kSAT k).size x + 1) ^ cu) ∧
        M.Computes (fun x => [ksatToOV x]) U)
    (hOVEd : ∃ (U : ovProblem.Inst → ℕ) (Ku cu : ℕ),
      (∀ x : ovProblem.Inst, U x ≤ Ku * (ovProblem.param x + 1) * (ovProblem.size x + 1) ^ cu) ∧
        M.Computes (fun x => [ovToEditDist x]) U) :
    ¬ HasSubquadraticTime M editDistProblem := by
  intro hSub; apply ov_not_subquadratic_of_seth M hSETH hKsatOV; obtain ⟨U, Ku, cu, hU_bd, hU_comp⟩ := hOVEd
  have hf_eq : ∀ x, ovProblem.Yes x ↔ editDistProblem.Yes (ovToEditDist x) := fun x => by
    by_cases hx : 1 ≤ x.1
    · exact editDist_ovToEditDist_le_iff x hx
    · constructor
      · rintro ⟨i, _, _⟩; exact absurd i.isLt (by omega)
      · intro hYes; simp only [editDistProblem, ovToEditDist, hx, ↓reduceIte] at hYes
        have hd1 : editDist ([] : List (Fin 12)) [0] = 1 := by decide
        rw [hd1] at hYes; omega
  refine hasSubquadraticTime_pullback ovToEditDist hf_eq 8800 2 ovToEditDist_param_le 2 0
    (fun _ => by simp [editDistProblem]) U Ku cu hU_bd hU_comp hSub

/-! ## Section 3: Abboud–Backurs–Vassilevska Williams `OV → LCS` (`ABW '15`, `FOCS '15`) -/
/-- Exact Longest Common Subsequence witness derivation `LcsAligned xs ys m`. -/
inductive LcsAligned {α : Type} : List α → List α → ℕ → Prop where
  | nil : LcsAligned [] [] 0
  | eqMatch (a : α) {xs ys : List α} {m : ℕ} : LcsAligned xs ys m → LcsAligned (a :: xs) (a :: ys) (m + 1)
  | skipL (a : α) {xs ys : List α} {m : ℕ} : LcsAligned xs ys m → LcsAligned (a :: xs) ys m
  | skipR (b : α) {xs ys : List α} {m : ℕ} : LcsAligned xs ys m → LcsAligned xs (b :: ys) m
/-- Insertion/deletion-only (no-substitution) edit alignment `EditNoSubAligned xs ys k`. -/
inductive EditNoSubAligned {α : Type} : List α → List α → ℕ → Prop where
  | nil : EditNoSubAligned [] [] 0
  | eqMatch (a : α) {xs ys : List α} {k : ℕ} : EditNoSubAligned xs ys k → EditNoSubAligned (a :: xs) (a :: ys) k
  | del (a : α) {xs ys : List α} {k : ℕ} : EditNoSubAligned xs ys k → EditNoSubAligned (a :: xs) ys (k + 1)
  | ins (b : α) {xs ys : List α} {k : ℕ} : EditNoSubAligned xs ys k → EditNoSubAligned xs (b :: ys) (k + 1)
private theorem lcsAligned_le_length {α : Type} {xs ys : List α} {m : ℕ} (h : LcsAligned xs ys m) :
    m ≤ xs.length ∧ m ≤ ys.length := by
  induction h with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | eqMatch _ _ ih | skipL _ _ ih | skipR _ _ ih => simp only [List.length_cons] at ih ⊢; omega
private theorem editNoSubAligned_le_length {α : Type} {xs ys : List α} {k : ℕ}
    (h : EditNoSubAligned xs ys k) : k ≤ xs.length + ys.length := by
  induction h with
  | nil => simp
  | eqMatch _ _ ih | del _ _ ih | ins _ _ ih => simp only [List.length_cons] at ih ⊢; omega
/-- Exact witness duality between `LcsAligned` and insertion/deletion-only `EditNoSubAligned`. -/
theorem lcsAligned_iff_editNoSubAligned {α : Type} (xs ys : List α) (m k : ℕ)
    (hsum : k + 2 * m = xs.length + ys.length) : LcsAligned xs ys m ↔ EditNoSubAligned xs ys k := by
  constructor <;> intro h
  · induction h generalizing k with
    | nil => obtain rfl : k = 0 := (by simpa using hsum : k = 0); exact .nil
    | eqMatch a _ ih => simp only [List.length_cons] at hsum; exact .eqMatch a (ih k (by omega))
    | skipL a h' ih =>
        have hle := lcsAligned_le_length h'; simp only [List.length_cons] at hsum
        obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k); exact .del a (ih k' (by omega))
    | skipR b h' ih =>
        have hle := lcsAligned_le_length h'; simp only [List.length_cons] at hsum
        obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k); exact .ins b (ih k' (by omega))
  · induction h generalizing m with
    | nil => obtain rfl : m = 0 := (by simpa using hsum : m = 0); exact .nil
    | eqMatch a h' ih =>
        have hle := editNoSubAligned_le_length h'; simp only [List.length_cons] at hsum
        obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m); exact .eqMatch a (ih m' (by omega))
    | del a _ ih => simp only [List.length_cons] at hsum; exact .skipL a (ih m (by omega))
    | ins b _ ih => simp only [List.length_cons] at hsum; exact .skipR b (ih m (by omega))
private def lcsRec {α : Type} [DecidableEq α] : List α → List α → ℕ
  | [], _ | _, [] => 0
  | a :: xs, b :: ys =>
      max (lcsRec xs (b :: ys)) (max (lcsRec (a :: xs) ys) (if a = b then lcsRec xs ys + 1 else 0))
private def noSubRec {α : Type} [DecidableEq α] : List α → List α → ℕ
  | [], ys => ys.length
  | xs, [] => xs.length
  | a :: xs, b :: ys =>
      if a = b then min (noSubRec xs (b :: ys) + 1) (min (noSubRec (a :: xs) ys + 1) (noSubRec xs ys))
      else min (noSubRec xs (b :: ys) + 1) (noSubRec (a :: xs) ys + 1)
private theorem noSubRec_add_two_lcsRec {α : Type} [DecidableEq α] (xs ys : List α) :
    noSubRec xs ys + 2 * lcsRec xs ys = xs.length + ys.length := by
  induction xs generalizing ys with
  | nil => simp [noSubRec, lcsRec]
  | cons a xs ihx => induction ys with
      | nil => simp [noSubRec, lcsRec]
      | cons b ys ihy =>
          have ih1 := ihx (b :: ys); have ih2 := ihy; have ih3 := ihx ys
          rw [noSubRec.eq_3, lcsRec.eq_3]; simp only [List.length_cons] at ih1 ih2 ih3 ⊢
          by_cases hab : a = b
          · subst hab; simp only [↓reduceIte, Nat.min_def, Nat.max_def] at *; split_ifs <;> omega
          · simp only [hab, ↓reduceIte, Nat.min_def, Nat.max_def] at *; split_ifs <;> omega
private def lcsRowStep {α : Type} [DecidableEq α] (a : α) : List α → List ℕ → List ℕ
  | [], _ => [0]
  | b :: ys, prev =>
      let rest := lcsRowStep a ys prev.tail
      max prev.head! (max rest.head! (if a = b then prev.tail.head! + 1 else 0)) :: rest
private def lcsTargetRow {α : Type} [DecidableEq α] (xs : List α) : List α → List ℕ
  | [] => [0] | b :: ys => lcsRec xs (b :: ys) :: lcsTargetRow xs ys
private theorem lcsTargetRow_head {α : Type} [DecidableEq α] (xs ys : List α) :
    (lcsTargetRow xs ys).head! = lcsRec xs ys := by
  cases ys <;> [cases xs <;> simp [lcsTargetRow, lcsRec]; rfl]
private theorem lcsTargetRow_nil_left {α : Type} [DecidableEq α] (ys : List α) :
    lcsTargetRow ([] : List α) ys = List.replicate (ys.length + 1) 0 := by
  induction ys <;> simp [lcsTargetRow, lcsRec, List.replicate_succ, *]
private theorem lcsRowStep_target {α : Type} [DecidableEq α] (a : α) (xs ys : List α) :
    lcsRowStep a ys (lcsTargetRow xs ys) = lcsTargetRow (a :: xs) ys := by
  induction ys with
  | nil => rfl
  | cons b ys ih =>
      simp only [lcsTargetRow, lcsRowStep, List.head!_cons, List.tail_cons, ih, lcsTargetRow_head]; rw [lcsRec.eq_3]
/-- Bottom-up DP computation of Longest Common Subsequence length and no-substitution distance. -/
def lcsLen {α : Type} [DecidableEq α] (xs ys : List α) : ℕ :=
  (xs.foldr (fun a row => lcsRowStep a ys row) (List.replicate (ys.length + 1) 0)).head!
/-- Insertion/deletion-only (no-substitution) edit distance computed from `lcsLen`. -/
def editDistNoSub {α : Type} [DecidableEq α] (xs ys : List α) : ℕ := xs.length + ys.length - 2 * lcsLen xs ys
private theorem lcsLen_eq_rec {α : Type} [DecidableEq α] (xs ys : List α) : lcsLen xs ys = lcsRec xs ys := by
  dsimp only [lcsLen]
  have hfold : xs.foldr (fun a row => lcsRowStep a ys row) (List.replicate (ys.length + 1) 0) = lcsTargetRow xs ys := by
    induction xs with
    | nil => exact (lcsTargetRow_nil_left ys).symm
    | cons a xs ih => simp only [List.foldr_cons, ih]; exact lcsRowStep_target a xs ys
  rw [hfold, lcsTargetRow_head]
/-- Exact duality `editDistNoSub xs ys + 2 * lcsLen xs ys = xs.length + ys.length`. -/
theorem editDistNoSub_add_two_lcsLen {α : Type} [DecidableEq α] (xs ys : List α) :
    editDistNoSub xs ys + 2 * lcsLen xs ys = xs.length + ys.length := by
  have h := noSubRec_add_two_lcsRec xs ys; rw [← lcsLen_eq_rec] at h; dsimp only [editDistNoSub]; omega
private theorem lcsAligned_symm {α : Type} {xs ys : List α} {m : ℕ} (h : LcsAligned xs ys m) : LcsAligned ys xs m := by
  induction h with
  | nil => exact .nil
  | eqMatch a _ ih => exact .eqMatch a ih
  | skipL a _ ih => exact .skipR a ih | skipR b _ ih => exact .skipL b ih
private theorem lcsAligned_zero_left {α : Type} : ∀ xs : List α, LcsAligned xs [] 0
  | [] => .nil | a :: xs => .skipL a (lcsAligned_zero_left xs)
private theorem lcsAligned_zero_right {α : Type} (ys : List α) : LcsAligned [] ys 0 :=
  lcsAligned_symm (lcsAligned_zero_left ys)
private theorem lcsAligned_self_lcsLen {α : Type} [DecidableEq α] (xs ys : List α) :
    LcsAligned xs ys (lcsLen xs ys) := by
  rw [lcsLen_eq_rec]; induction xs generalizing ys with
  | nil => simpa [lcsRec] using lcsAligned_zero_right ys
  | cons a xs ihx => induction ys with
      | nil => simpa [lcsRec] using lcsAligned_zero_left (a :: xs)
      | cons b ys ihy =>
          have ih1 := ihx (b :: ys); have ih2 := ihy; have ih3 := ihx ys; rw [lcsRec.eq_3]
          by_cases hab : a = b
          · subst hab; simp only [↓reduceIte]
            by_cases h1 : lcsRec xs (a :: ys) ≤ max (lcsRec (a :: xs) ys) (lcsRec xs ys + 1)
            · rw [max_eq_right h1]; by_cases h2 : lcsRec (a :: xs) ys ≤ lcsRec xs ys + 1
              · rw [max_eq_right h2]; exact .eqMatch a ih3
              · rw [max_eq_left (by omega : lcsRec xs ys + 1 ≤ _)]; exact .skipR a ih2
            · rw [max_eq_left (by omega : max _ _ ≤ _)]; exact .skipL a ih1
          · simp only [hab, ↓reduceIte, Nat.max_zero]
            by_cases h12 : lcsRec xs (b :: ys) ≤ lcsRec (a :: xs) ys
            · rw [max_eq_right h12]; exact .skipR b ih2
            · rw [max_eq_left (by omega)]; exact .skipL a ih1
private theorem le_lcsLen_of_aligned {α : Type} [DecidableEq α] {xs ys : List α} {m : ℕ} (h : LcsAligned xs ys m) :
    m ≤ lcsLen xs ys := by
  rw [lcsLen_eq_rec]; induction h with
  | nil => simp [lcsRec]
  | eqMatch _ _ ih =>
      rw [lcsRec.eq_3]; simp only [↓reduceIte]
      exact (Nat.succ_le_succ ih).trans ((le_max_right _ _).trans (le_max_right _ _))
  | @skipL _ xs' ys' _ _ ih => cases ys' with
      | nil => cases xs' <;> simp [lcsRec] at ih <;> omega
      | cons _ _ => rw [lcsRec.eq_3]; exact ih.trans (le_max_left _ _)
  | @skipR _ xs' ys' _ _ ih => cases xs' with
      | nil => simp [lcsRec] at ih; omega
      | cons _ _ => rw [lcsRec.eq_3]; exact ih.trans ((le_max_left _ _).trans (le_max_right _ _))
private theorem lcsLen_ge_iff_exists_aligned {α : Type} [DecidableEq α] (xs ys : List α) (m : ℕ) :
    m ≤ lcsLen xs ys ↔ ∃ m' ≥ m, LcsAligned xs ys m' :=
  ⟨fun h => ⟨lcsLen xs ys, h, lcsAligned_self_lcsLen xs ys⟩, fun ⟨_, hm', h⟩ => hm'.trans (le_lcsLen_of_aligned h)⟩
private theorem lcsAligned_refl {α : Type} : ∀ xs : List α, LcsAligned xs xs xs.length
  | [] => .nil | a :: xs => .eqMatch a (lcsAligned_refl xs)
private theorem lcsAligned_append {α : Type} {x1 y1 x2 y2 : List α} {m1 m2 : ℕ}
    (h1 : LcsAligned x1 y1 m1) (h2 : LcsAligned x2 y2 m2) : LcsAligned (x1 ++ x2) (y1 ++ y2) (m1 + m2) := by
  induction h1 with
  | nil => simpa using h2
  | eqMatch a _ ih => rw [List.cons_append, List.cons_append, Nat.add_right_comm]; exact .eqMatch a ih
  | skipL a _ ih => rw [List.cons_append]; exact .skipL a ih
  | skipR b _ ih => rw [List.cons_append]; exact .skipR b ih
private theorem lcsAligned_append_left {α : Type} {xs ys : List α} {m : ℕ} (h : LcsAligned xs ys m) :
    ∀ x1 x2 : List α, xs = x1 ++ x2 →
      ∃ y1 y2 : List α, ∃ m1 m2 : ℕ, ys = y1 ++ y2 ∧ m = m1 + m2 ∧ LcsAligned x1 y1 m1 ∧ LcsAligned x2 y2 m2 := by
  induction h with
  | nil =>
      intro _ _ hxs; obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hxs.symm
      exact ⟨[], [], 0, 0, rfl, rfl, .nil, .nil⟩
  | @eqMatch a _ ys' m' h' ih => intro x1 x2 hxs; cases x1 with
      | nil => subst hxs; exact ⟨[], a :: ys', 0, m' + 1, rfl, by omega, .nil, .eqMatch a h'⟩
      | cons _ x1' =>
          simp only [List.cons_append, List.cons.injEq] at hxs; rcases hxs with ⟨rfl, hr⟩
          obtain ⟨y1, y2, m1, m2, hy, hm, h1, h2⟩ := ih x1' x2 hr
          exact ⟨a :: y1, y2, m1 + 1, m2, by simp [hy], by omega, .eqMatch a h1, h2⟩
  | @skipL a _ ys' m' h' ih => intro x1 x2 hxs; cases x1 with
      | nil => subst hxs; exact ⟨[], ys', 0, m', rfl, by omega, .nil, .skipL a h'⟩
      | cons _ x1' =>
          simp only [List.cons_append, List.cons.injEq] at hxs; rcases hxs with ⟨rfl, hr⟩
          obtain ⟨y1, y2, m1, m2, hy, hm, h1, h2⟩ := ih x1' x2 hr; exact ⟨y1, y2, m1, m2, hy, hm, .skipL a h1, h2⟩
  | @skipR b _ _ _ _ ih =>
      intro x1 x2 hxs; obtain ⟨y1, y2, m1, m2, hy, hm, h1, h2⟩ := ih x1 x2 hxs
      exact ⟨b :: y1, y2, m1, m2, by simp [hy], hm, .skipR b h1, h2⟩
private theorem lcsAligned_append_right {α : Type} {xs ys1 ys2 : List α} {m : ℕ} (h : LcsAligned xs (ys1 ++ ys2) m) :
    ∃ x1 x2 : List α, ∃ m1 m2 : ℕ, xs = x1 ++ x2 ∧ m = m1 + m2 ∧ LcsAligned x1 ys1 m1 ∧ LcsAligned x2 ys2 m2 := by
  obtain ⟨x1, x2, m1, m2, hx, hm, h1, h2⟩ := lcsAligned_append_left (lcsAligned_symm h) ys1 ys2 rfl
  exact ⟨x1, x2, m1, m2, hx, hm, lcsAligned_symm h1, lcsAligned_symm h2⟩
private theorem lcsAligned_count_upper {α : Type} [DecidableEq α] (c : α) {xs ys : List α} {m : ℕ}
    (h : LcsAligned xs ys m) :
    m ≤ min (xs.count c) (ys.count c) + (ys.filter fun z => decide (z ≠ c)).length := by
  induction h with
  | nil => simp
  | @eqMatch a _ _ _ _ ih =>
      by_cases ha : a = c
      · subst ha; simp at ih ⊢; omega
      · simp [ha] at ih ⊢; omega
  | @skipL a _ _ _ _ ih => by_cases ha : a = c <;> simp [ha] at ih ⊢ <;> omega
  | @skipR b _ _ _ _ ih =>
      by_cases hb : b = c
      · subst hb; simp at ih ⊢; omega
      · simp [hb] at ih ⊢; omega
private theorem lcsAligned_drop_filter_left {α : Type} [DecidableEq α] (c : α) {xs ys : List α} {m : ℕ}
    (hy : ∀ z ∈ ys, z ≠ c) (h : LcsAligned xs ys m) : LcsAligned (xs.filter fun z => decide (z ≠ c)) ys m := by
  induction h with
  | nil => exact .nil
  | @eqMatch a _ _ _ _ ih =>
      rw [List.filter_cons_of_pos (by simp [hy a List.mem_cons_self])]
      exact .eqMatch a (ih fun z hz => hy z (List.mem_cons_of_mem _ hz))
  | @skipL a _ _ _ _ ih =>
      by_cases ha : a = c
      · rw [List.filter_cons_of_neg (by simp [ha])]; exact ih hy
      · rw [List.filter_cons_of_pos (by simp [ha])]; exact .skipL a (ih hy)
  | @skipR b _ _ _ _ ih => exact .skipR b (ih fun z hz => hy z (List.mem_cons_of_mem _ hz))
/-- Concrete `d = 2` `ABW '15` vector/coordinate `LCS` gadget (`Fin 5`). -/
def lcsCoordU (b : Bool) : List (Fin 5) := if b then [0, 0, 1, 1] else [0, 1, 0, 2]
/-- `d = 2` `ABW '15` `LCS` coordinate gadget for vector `V` over `Fin 5`. -/
def lcsCoordV (b : Bool) : List (Fin 5) := if b then [1, 0, 3, 3] else [0, 1, 3, 3]
/-- `d = 2` `ABW '15` two-coordinate vector gadget `lcsVecU u` over `Fin 5`. -/
def lcsVecU (u : Bool × Bool) : List (Fin 5) := [4] ++ lcsCoordU u.1 ++ [4] ++ lcsCoordU u.2 ++ [4]
/-- `d = 2` `ABW '15` two-coordinate vector gadget `lcsVecV v` over `Fin 5`. -/
def lcsVecV (v : Bool × Bool) : List (Fin 5) := [4] ++ lcsCoordV v.1 ++ [4] ++ lcsCoordV v.2 ++ [4]
/-- Concrete `d = 2` `ABW '15` `7 - ⟨u, v⟩` coordinate and vector `LCS` witness. -/
theorem lcs_vector_gadget_d2_witness : (∀ a b : Bool, lcsLen (lcsCoordU a) (lcsCoordV b) = if a && b then 1 else 2) ∧
    (∀ u v : Bool × Bool, lcsLen (lcsVecU u) (lcsVecV v) = 7 - innerProdPair u v) :=
  ⟨fun a b => by cases a <;> cases b <;> decide,
    fun ⟨u1, u2⟩ ⟨v1, v2⟩ => by cases u1 <;> cases u2 <;> cases v1 <;> cases v2 <;> decide⟩
/-- General `ABW '15` `OV → LCS` coordinate, vector, and block gadgets over `Fin 7`. -/
def lcsUlCoord (b : Bool) : List (Fin 7) := if b then [0, 0, 1, 1] else [0, 1, 0, 2]
private def lcsVlCoord (b : Bool) : List (Fin 7) := if b then [1, 0, 3, 3] else [0, 1, 3, 3]
private def lcsZlCoord : List (Fin 7) := [0, 1, 0, 2]
private def lcsSepM (d : ℕ) : ℕ := 2 * d + 2
private def lcsVecBody (d : ℕ) (f : Fin d → List (Fin 7)) : List (Fin 7) := sepVecBody 4 (lcsSepM d) d f
private def lcsVgU {d : ℕ} (u : Fin d → Bool) : List (Fin 7) := lcsVecBody d (fun i => lcsUlCoord (u i)) ++ [5]
private def lcsVgV {d : ℕ} (v : Fin d → Bool) : List (Fin 7) := lcsVecBody d (fun i => lcsVlCoord (v i)) ++ [5]
private def lcsZU (d : ℕ) : List (Fin 7) := lcsVecBody d (fun _ => lcsZlCoord)
private def lcsGA {d : ℕ} (u : Fin d → Bool) : List (Fin 7) := lcsVgU u ++ lcsZU d
private def lcsGBv {d : ℕ} (v : Fin d → Bool) : List (Fin 7) := lcsVgV v
private def lcsGD (d : ℕ) : List (Fin 7) := lcsZU d ++ lcsZU d
private def lcsBodyLen (d : ℕ) : ℕ := lcsSepM d + d * (4 + lcsSepM d)
private def lcsE1 (d : ℕ) : ℕ := (d + 1) * lcsSepM d + 2 * d
private def lcsE0 (d : ℕ) : ℕ := lcsE1 d + 1
private def lcsK2 (_N d : ℕ) : ℕ := 4 * (2 * lcsBodyLen d + 1)
private def ovToLCSText {N d : ℕ} (U : Fin N → Fin d → Bool) : List (Fin 7) :=
  let F2 := List.replicate (lcsK2 N d) 6
  F2 ++ ((paddedBlocks N (lcsGD d) (fun i => lcsGA (U i))).map fun b => b ++ F2).flatten
private def ovToLCSPat {N d : ℕ} (V : Fin N → Fin d → Bool) : List (Fin 7) :=
  let F2 := List.replicate (lcsK2 N d) 6; let Upad := List.replicate ((2 * N - 2) * lcsK2 N d) 6
  Upad ++ (F2 ++ (((List.finRange N).map fun j => lcsGBv (V j)).map fun b => b ++ F2).flatten) ++ Upad
private def ovToLCSThresh (x : ovProblem.Inst) : ℕ := (3 * x.1 - 1) * lcsK2 x.1 x.2.1 + x.1 * lcsE1 x.2.1 + 1
/-- Longest Common Subsequence decision problem parameterized by `max |s₁| |s₂|`. -/
def lcsProblem : ParamProblem where
  Inst := List (Fin 7) × List (Fin 7) × ℕ; param x := max x.1.length x.2.1.length
  size _ := 1; Yes x := x.2.2 ≤ lcsLen x.1 x.2.1
/-- Map an `OV` instance (`N ≥ 1`) to `lcsProblem` via `ABW '15` `U_pad` alignment. -/
def ovToLCS (x : ovProblem.Inst) : lcsProblem.Inst :=
  if 1 ≤ x.1 then (ovToLCSText x.2.2.1, ovToLCSPat x.2.2.2, ovToLCSThresh x) else ([], [], 1)
private theorem lcsSepM_pos (d : ℕ) : 1 ≤ lcsSepM d := by dsimp [lcsSepM]; omega
private theorem lcsVecBody_len (d : ℕ) (f : Fin d → List (Fin 7)) (hf : ∀ i, (f i).length = 4) :
    (lcsVecBody d f).length = lcsBodyLen d := sepVecBody_len 4 (lcsSepM d) d 4 f hf
private theorem lcsUlCoord_bound (b : Bool) : ∀ z ∈ lcsUlCoord b, z ≠ 3 ∧ z ≠ 5 ∧ z ≠ (6 : Fin 7) :=
  (by decide : ∀ b : Bool, ∀ z ∈ lcsUlCoord b, z ≠ 3 ∧ z ≠ 5 ∧ z ≠ (6 : Fin 7)) b
private theorem lcsVlCoord_bound (b : Bool) : ∀ z ∈ lcsVlCoord b, z ≠ 2 ∧ z ≠ 5 ∧ z ≠ (6 : Fin 7) :=
  (by decide : ∀ b : Bool, ∀ z ∈ lcsVlCoord b, z ≠ 2 ∧ z ≠ 5 ∧ z ≠ (6 : Fin 7)) b
private theorem lcsZlCoord_bound : ∀ z ∈ lcsZlCoord, z ≠ 3 ∧ z ≠ 5 ∧ z ≠ (6 : Fin 7) := by decide
private theorem lcsVecBody_mem_imp {d : ℕ} (f : Fin d → List (Fin 7)) {P : Fin 7 → Prop}
    (h4 : P 4) (hf : ∀ i z, z ∈ f i → P z) : ∀ z ∈ lcsVecBody d f, P z := fun z hz => by
  rcases (sepVecBody_mem_iff 4 (lcsSepM_pos d) _ z).mp hz with rfl | ⟨i, hi⟩; exact h4; exact hf i z hi
private theorem lcsGA_no6 {d : ℕ} (u : Fin d → Bool) : ∀ z ∈ lcsGA u, z ≠ (6 : Fin 7) := fun z hz => by
  simp only [lcsGA, lcsVgU, lcsZU, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with (h | rfl) | h
  · exact lcsVecBody_mem_imp _ (by decide) (fun i z hz => (lcsUlCoord_bound (u i) z hz).2.2) z h
  · decide
  · exact lcsVecBody_mem_imp _ (by decide) (fun _ z hz => (lcsZlCoord_bound z hz).2.2) z h
private theorem lcsGBv_no6 {d : ℕ} (v : Fin d → Bool) : ∀ z ∈ lcsGBv v, z ≠ (6 : Fin 7) := fun z hz => by
  rcases List.mem_append.mp hz with h | h
  · exact lcsVecBody_mem_imp _ (by decide) (fun i z hz => (lcsVlCoord_bound (v i) z hz).2.2) z h
  · rw [List.mem_singleton.mp h]; decide
private theorem lcsGD_no56 (d : ℕ) : ∀ z ∈ lcsGD d, z ≠ 5 ∧ z ≠ (6 : Fin 7) := fun z hz => by
  have hZ : ∀ z ∈ lcsZU d, z ≠ 5 ∧ z ≠ (6 : Fin 7) :=
    lcsVecBody_mem_imp _ ⟨by decide, by decide⟩ fun _ z hz => (lcsZlCoord_bound z hz).2
  rcases List.mem_append.mp hz with h | h <;> exact hZ z h
private theorem lcsAligned_pad6 {α : Type} [DecidableEq α] (c : α) (xs : List α) (n : ℕ)
    (hn : xs.count c ≤ n) : LcsAligned xs (List.replicate n c) (xs.count c) := by
  induction xs generalizing n with
  | nil => simpa using lcsAligned_zero_right (List.replicate n c)
  | cons a xs ih =>
      by_cases ha : a = c
      · subst ha; rw [List.count_cons_self] at hn ⊢
        obtain ⟨n', hn'⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
        rw [show n = n' + 1 by omega, List.replicate_succ]; exact .eqMatch a (ih n' (by omega))
      · rw [List.count_cons_of_ne ha] at hn ⊢; exact .skipL a (ih n hn)
private theorem lcsAligned_foldr_blocks {α : Type} (F2 : List α) :
    ∀ (bs1 bs2 : List (List α)) (cs : List ℕ), bs1.length = bs2.length → cs.length = bs1.length →
      (∀ i (hi1 : i < bs1.length) (hi2 : i < bs2.length) (hic : i < cs.length),
        LcsAligned (bs1[i]'hi1) (bs2[i]'hi2) (cs[i]'hic)) →
      LcsAligned (bs1.foldr (fun b rest => F2 ++ b ++ rest) F2)
        (bs2.foldr (fun b rest => F2 ++ b ++ rest) F2) (cs.sum + (bs1.length + 1) * F2.length)
  | [], [], [], _, _, _ => by simpa using lcsAligned_refl F2
  | b1 :: bs1, b2 :: bs2, c0 :: cs, hlen, hclen, hall => by
      simp only [List.foldr_cons, List.sum_cons, List.length_cons]
      have hc0 := hall 0 (by simp) (by simp) (by simp); simp only [List.getElem_cons_zero] at hc0
      have hrest := lcsAligned_foldr_blocks F2 bs1 bs2 cs (by simpa using hlen) (by simpa using hclen)
        fun i hi1 hi2 hic => by
          simpa only [List.getElem_cons_succ] using
            hall (i + 1) (Nat.succ_lt_succ hi1) (Nat.succ_lt_succ hi2) (Nat.succ_lt_succ hic)
      have htot := lcsAligned_append (lcsAligned_append (lcsAligned_refl F2) hc0) hrest
      rwa [show F2.length + c0 + (cs.sum + (bs1.length + 1) * F2.length) =
        c0 + cs.sum + (bs1.length + 1 + 1) * F2.length by ring] at htot
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ | _ :: _, _ :: _, [], _, h, _ => by simp at h
private theorem lcs_vecBody_aligned {d : ℕ} (f g : Fin d → List (Fin 7)) {c : Fin d → ℕ}
    (h : ∀ i : Fin d, LcsAligned (f i) (g i) (c i)) :
    LcsAligned (lcsVecBody d f) (lcsVecBody d g) ((d + 1) * lcsSepM d + ((List.finRange d).map c).sum) := by
  dsimp only [lcsVecBody, sepVecBody]
  have gen : ∀ l : List (Fin d), LcsAligned (l.map fun i => f i ++ List.replicate (lcsSepM d) 4).flatten
      (l.map fun i => g i ++ List.replicate (lcsSepM d) 4).flatten
      (l.length * lcsSepM d + (l.map c).sum) := fun l => by
    induction l with
    | nil => simp; exact .nil
    | cons i l ih =>
        simp only [List.map_cons, List.flatten_cons, List.sum_cons, List.length_cons]
        have hs := lcsAligned_append
          (lcsAligned_append (h i) (lcsAligned_refl (List.replicate (lcsSepM d) 4))) ih
        rw [List.length_replicate] at hs
        rwa [show c i + lcsSepM d + (l.length * lcsSepM d + (l.map c).sum) =
          (l.length + 1) * lcsSepM d + (c i + (l.map c).sum) by ring] at hs
  have hg := lcsAligned_append (lcsAligned_refl (List.replicate (lcsSepM d) 4)) (gen (List.finRange d))
  rw [List.length_replicate, List.length_finRange] at hg
  rwa [show lcsSepM d + (d * lcsSepM d + ((List.finRange d).map c).sum) =
    (d + 1) * lcsSepM d + ((List.finRange d).map c).sum by ring] at hg
private theorem lcs_ulCoord_vlCoord (a b : Bool) :
    LcsAligned (lcsUlCoord a) (lcsVlCoord b) (if a && b then 1 else 2) := by
  cases a <;> cases b <;> dsimp [lcsUlCoord, lcsVlCoord]
  · exact .eqMatch 0 (.eqMatch 1 (.skipL 0 (.skipL 2 (.skipR 3 (.skipR 3 .nil)))))
  · exact .skipL 0 (.eqMatch 1 (.eqMatch 0 (.skipL 2 (.skipR 3 (.skipR 3 .nil)))))
  · exact .eqMatch 0 (.skipL 0 (.eqMatch 1 (.skipL 1 (.skipR 3 (.skipR 3 .nil)))))
  · exact .skipL 0 (.skipL 0 (.eqMatch 1 (.skipL 1 (.skipR 0 (.skipR 3 (.skipR 3 .nil))))))
private theorem lcs_zlCoord_vlCoord (b : Bool) : LcsAligned lcsZlCoord (lcsVlCoord b) 2 := by
  cases b <;> dsimp [lcsZlCoord, lcsVlCoord]
  · exact .eqMatch 0 (.eqMatch 1 (.skipL 0 (.skipL 2 (.skipR 3 (.skipR 3 .nil)))))
  · exact .skipL 0 (.eqMatch 1 (.eqMatch 0 (.skipL 2 (.skipR 3 (.skipR 3 .nil)))))
private theorem lcsGA_aligned_orth {d : ℕ} {u v : Fin d → Bool}
    (horth : ∀ c : Fin d, !(u c && v c) = true) : LcsAligned (lcsGA u) (lcsGBv v) (lcsE0 d) := by
  have hb := lcs_vecBody_aligned _ _ fun i => by
    have h0 := horth i; have hf : (u i && v i) = false := by revert h0; cases u i <;> cases v i <;> simp
    simpa [hf] using lcs_ulCoord_vlCoord (u i) (v i)
  rw [list_sum_map_const_nat, List.length_finRange] at hb
  have hfin := lcsAligned_append (lcsAligned_append hb (.eqMatch 5 .nil)) (lcsAligned_zero_left (lcsZU d))
  rw [List.append_nil, Nat.add_zero] at hfin
  simpa [lcsGA, lcsVgU, lcsGBv, lcsVgV, lcsE0, lcsE1, Nat.mul_comm] using hfin
private theorem lcsBlock_aligned_any {d : ℕ} (pref : List (Fin 7)) (v : Fin d → Bool) :
    LcsAligned (pref ++ lcsZU d) (lcsGBv v) (lcsE1 d) := by
  have hb := lcs_vecBody_aligned (fun _ : Fin d => lcsZlCoord) (fun i => lcsVlCoord (v i))
    fun i => lcs_zlCoord_vlCoord (v i)
  rw [list_sum_map_const_nat, List.length_finRange] at hb
  have hz := lcsAligned_append (lcsAligned_zero_left pref) (lcsAligned_append hb (lcsAligned_zero_right [5]))
  rw [List.nil_append, Nat.zero_add, Nat.add_zero] at hz
  simpa [lcsZU, lcsGBv, lcsVgV, lcsE1, Nat.mul_comm] using hz
private theorem ovToLCS_completeness {N d : ℕ} (hN : 1 ≤ N) (U V : Fin N → Fin d → Bool)
    (horth : HasOrthogonalPair U V) :
    ovToLCSThresh ⟨N, d, U, V⟩ ≤ lcsLen (ovToLCSText U) (ovToLCSPat V) := by
  rcases horth with ⟨i₀, j₀, hij⟩; rw [lcsLen_ge_iff_exists_aligned]; dsimp only [ovToLCSThresh]
  set T := ovToLCSText U; set F2 := List.replicate (lcsK2 N d) (6 : Fin 7)
  set Upad := List.replicate ((2 * N - 2) * lcsK2 N d) (6 : Fin 7)
  let blocksT := paddedBlocks N (lcsGD d) (fun i => lcsGA (U i))
  let blocksP : List (List (Fin 7)) := (List.finRange N).map fun j => lcsGBv (V j)
  let s := (N - 1) + i₀.val - j₀.val
  have hblocksT_len : blocksT.length = (N - 1) + N + (N - 1) := paddedBlocks_len N _ _
  let bPre := blocksT.take s; let bMid := (blocksT.drop s).take N; let bSuf := blocksT.drop (s + N)
  have hblocks_split : blocksT = bPre ++ bMid ++ bSuf := paddedBlocks_mid_split _ _ s
  have hbPre_len : bPre.length = s := by simp [bPre, List.length_take, hblocksT_len]; omega
  have hbMid_len : bMid.length = N := by simp [bMid, List.length_take, List.length_drop, hblocksT_len]; omega
  have hbSuf_len : bSuf.length = (2 * N - 2) - s := by simp [bSuf, List.length_drop, hblocksT_len]; omega
  have hT_eq : T = (bPre.map fun b => F2 ++ b).flatten ++ bMid.foldr (fun b rest => F2 ++ b ++ rest) F2 ++
      (bSuf.map fun b => b ++ F2).flatten := by
    dsimp only [T, ovToLCSText]; change F2 ++ (blocksT.map fun b => b ++ F2).flatten = _
    rw [interleaveF2_eq F2 blocksT, hblocks_split, foldr_blocks_split_mid]
  have hP_eq : ovToLCSPat V = Upad ++ blocksP.foldr (fun b rest => F2 ++ b ++ rest) F2 ++ Upad := by
    dsimp only [ovToLCSPat, blocksP]; rw [interleaveF2_eq F2 _]
  have hb_no6 : ∀ b ∈ blocksT, b.count 6 = 0 := fun b hb => List.count_eq_zero.mpr fun hm => by
    rcases mem_paddedBlocks hb with rfl | ⟨i, rfl⟩; exact (lcsGD_no56 d 6 hm).2 rfl; exact lcsGA_no6 (U i) 6 hm rfl
  have hcnt := interleave_count_zero 6 F2 (by simp [F2])
  have hpre_c6 : ((bPre.map fun b => F2 ++ b).flatten).count 6 = s * lcsK2 N d := by
    simpa [hbPre_len, F2] using (hcnt bPre fun b hb => hb_no6 b (hblocks_split ▸ by simp [hb])).2
  have hsuf_c6 : ((bSuf.map fun b => b ++ F2).flatten).count 6 = ((2 * N - 2) - s) * lcsK2 N d := by
    simpa [hbSuf_len, F2] using (hcnt bSuf fun b hb => hb_no6 b (hblocks_split ▸ by simp [hb])).1
  have hpre_al := hpre_c6 ▸ lcsAligned_pad6 (6 : Fin 7) ((bPre.map fun b => F2 ++ b).flatten)
    ((2 * N - 2) * lcsK2 N d) (by rw [hpre_c6]; exact Nat.mul_le_mul_right _ (by omega))
  have hsuf_al := hsuf_c6 ▸ lcsAligned_pad6 (6 : Fin 7) ((bSuf.map fun b => b ++ F2).flatten)
    ((2 * N - 2) * lcsK2 N d) (by rw [hsuf_c6]; exact Nat.mul_le_mul_right _ (by omega))
  let scores : List ℕ := (List.finRange N).map fun j => if j = j₀ then lcsE0 d else lcsE1 d
  have hscores_sum : scores.sum = N * lcsE1 d + 1 := by
    have hs := scores_sum_one_special j₀ (lcsE0 d) (lcsE1 d); dsimp only [scores, lcsE0] at hs ⊢; omega
  have hmid_al := lcsAligned_foldr_blocks F2 bMid blocksP scores (by simp [blocksP, hbMid_len])
    (by simp [scores, hbMid_len]) fun j hj1 hj2 hjc => by
      have hjN : j < N := by omega
      rw [show bMid[j]'hj1 = blocksT[s + j]'(by rw [hblocksT_len]; omega) by
          dsimp only [bMid]; rw [List.getElem_take, List.getElem_drop],
        show blocksP[j]'hj2 = lcsGBv (V ⟨j, hjN⟩) by simp [blocksP],
        show scores[j]'hjc = if (⟨j, hjN⟩ : Fin N) = j₀ then lcsE0 d else lcsE1 d by simp [scores]]
      dsimp only [blocksT]; rw [paddedBlocks_getElem]
      by_cases hj_eq : (⟨j, hjN⟩ : Fin N) = j₀
      · have hsj : s + j = (N - 1) + i₀.val := by have := congrArg Fin.val hj_eq; dsimp [s] at *; omega
        have h1 : ¬ (s + j < N - 1) := by omega
        have h2 : s + j < (N - 1) + N := by have := i₀.isLt; omega
        simp only [hj_eq, ↓reduceIte, h1, h2, ↓reduceDIte]
        rw [show (⟨s + j - (N - 1), by omega⟩ : Fin N) = i₀ from Fin.ext (by dsimp; omega)]
        exact lcsGA_aligned_orth hij
      · simp only [hj_eq, ↓reduceIte]; split_ifs <;>
          first | exact lcsBlock_aligned_any (lcsZU d) _ | exact lcsBlock_aligned_any (lcsVgU _) _
  rw [hscores_sum, hbMid_len] at hmid_al
  have hall := lcsAligned_append (lcsAligned_append hpre_al hmid_al) hsuf_al
  rw [← hT_eq, ← hP_eq] at hall; refine ⟨_, ?_, hall⟩; dsimp only [F2]; rw [List.length_replicate]
  rw [show s * lcsK2 N d + (N * lcsE1 d + 1 + (N + 1) * lcsK2 N d) + (2 * N - 2 - s) * lcsK2 N d =
    (3 * N - 1) * lcsK2 N d + N * lcsE1 d + 1 from by
      rw [show (3 * N - 1) * lcsK2 N d = (s + (N + 1) + (2 * N - 2 - s)) * lcsK2 N d by congr 1; omega]; ring]
private theorem filter_take_drop_no_c {α : Type} (p : α → Bool) (F1 b F2 : List α) (a len : ℕ)
    (hF1 : ∀ x ∈ F1, p x = false) (hF2 : ∀ x ∈ F2, p x = false) (hb : ∀ x ∈ b, p x = true) :
    ∃ i k : ℕ, (((F1 ++ b ++ F2).drop a).take len).filter p = (b.drop i).take k := by
  have hb_f : ∀ i k : ℕ, ((b.drop i).take k).filter p = (b.drop i).take k := fun i k =>
    List.filter_eq_self.mpr fun x hx => hb x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  have hnil : ∀ {l : List α}, (∀ x ∈ l, p x = false) → l.filter p = [] := fun h =>
    List.length_eq_zero_iff.mp (filter_length_eq_zero p _ h)
  by_cases ha : a < F1.length
  · rw [List.append_assoc, List.drop_append_of_le_length (by omega)]
    by_cases hl : len ≤ (F1.drop a).length
    · rw [List.take_append_of_le_length hl]
      exact ⟨0, 0, by simp [hnil fun x hx => hF1 x (List.mem_of_mem_drop (List.mem_of_mem_take hx))]⟩
    · rw [List.take_append, List.take_of_length_le (by omega),
        filter_append_false p _ _ fun x hx => hF1 x (List.mem_of_mem_drop hx)]
      by_cases hble : len - (F1.drop a).length ≤ b.length
      · rw [List.take_append_of_le_length hble]; exact ⟨0, len - (F1.drop a).length, by simpa using hb_f 0 _⟩
      · rw [List.take_append, List.take_of_length_le (by omega),
          filter_append_false_r p _ _ fun x hx => hF2 x (List.mem_of_mem_take hx)]
        exact ⟨0, b.length, by simpa using hb_f 0 b.length⟩
  · rw [List.append_assoc, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_append]
    by_cases hba : b.length ≤ a - F1.length
    · rw [List.drop_eq_nil_of_le hba, List.nil_append]
      exact ⟨0, 0, by simp [hnil fun x hx => hF2 x (List.mem_of_mem_drop (List.mem_of_mem_take hx))]⟩
    · rw [show a - F1.length - b.length = 0 by omega, List.drop_zero]
      by_cases hl : len ≤ (b.drop (a - F1.length)).length
      · rw [List.take_append_of_le_length hl]; exact ⟨a - F1.length, len, (hb_f _ len).symm ▸ rfl⟩
      · rw [List.take_append, List.take_of_length_le (by omega),
          filter_append_false_r p _ _ fun x hx => hF2 x (List.mem_of_mem_take hx)]
        refine ⟨a - F1.length, b.length, ?_⟩
        rw [List.take_of_length_le (List.length_drop.le.trans (Nat.sub_le _ _))]
        exact List.filter_eq_self.mpr fun x hx => hb x (List.mem_of_mem_drop hx)
private theorem lcsSlice_cases {α : Type} [DecidableEq α] (c : α) (F2 : List α) (hF2 : ∀ z ∈ F2, z = c) :
    ∀ (bs : List (List α)), (∀ b ∈ bs, ∀ z ∈ b, z ≠ c) → ∀ (a len : ℕ),
      let y := ((bs.foldr (fun b rest => F2 ++ b ++ rest) F2).drop a).take len
      F2.length ≤ y.count c ∨
        (∃ b ∈ bs, ∃ i k : ℕ, y.filter (fun z => decide (z ≠ c)) = (b.drop i).take k) ∨
        y.filter (fun z => decide (z ≠ c)) = []
  | [], _, a, len => by
      right; right; dsimp only [List.foldr_nil]
      exact List.length_eq_zero_iff.mp (filter_length_eq_zero _ _ fun z hz => by
        simp only [decide_eq_false_iff_not, not_not]; exact hF2 z (List.mem_of_mem_drop (List.mem_of_mem_take hz)))
  | b :: bs, hbs, a, len => by
      intro y; have hb_no : ∀ z ∈ b, z ≠ c := hbs b List.mem_cons_self
      let rest := bs.foldr (fun b' r => F2 ++ b' ++ r) F2
      have hT : (b :: bs).foldr (fun b' r => F2 ++ b' ++ r) F2 = F2 ++ b ++ rest := rfl
      have hrest_pre : ∃ rtail, rest = F2 ++ rtail := by
        cases bs with
        | nil => exact ⟨[], by simp [rest]⟩
        | cons b' bs' =>
            exact ⟨b' ++ bs'.foldr (fun b'' r => F2 ++ b'' ++ r) F2, by simp [rest, List.append_assoc]⟩
      obtain ⟨rtail, hrt⟩ := hrest_pre
      by_cases ha_r : F2.length + b.length ≤ a
      · have hy_eq : y = (rest.drop (a - (F2.length + b.length))).take len := by
          dsimp only [y]; rw [hT, List.drop_append,
            List.drop_eq_nil_of_le (by simpa [List.length_append] using ha_r), List.nil_append, List.length_append]
        rcases lcsSlice_cases c F2 hF2 bs (fun b' hb' => hbs b' (List.mem_cons_of_mem _ hb'))
            (a - (F2.length + b.length)) len with hbig | ⟨b', hb', i, k, hsub⟩ | hempty
        · exact Or.inl (hy_eq ▸ hbig)
        · exact Or.inr (Or.inl ⟨b', List.mem_cons_of_mem _ hb', i, k, hy_eq ▸ hsub⟩)
        · exact Or.inr (Or.inr (hy_eq ▸ hempty))
      · by_cases hcross : a + len ≤ F2.length + b.length + F2.length
        · have hy_eq : y = (((F2 ++ b ++ F2).drop a).take len) := by
            dsimp only [y]; rw [hT, hrt, ← List.append_assoc (F2 ++ b) F2 rtail,
              List.drop_append_of_le_length (by simp [List.length_append]; omega),
              List.take_append_of_le_length (by simp [List.length_drop, List.length_append]; omega)]
          obtain ⟨i, k, hk⟩ := filter_take_drop_no_c (fun z => decide (z ≠ c)) F2 b F2 a len
            (fun z hz => by simp [hF2 z hz]) (fun z hz => by simp [hF2 z hz]) (fun z hz => by simp [hb_no z hz])
          exact Or.inr (Or.inl ⟨b, List.mem_cons_self, i, k, hy_eq ▸ hk⟩)
        · left
          have hF2_c : F2.count c = F2.length := by
            clear * - hF2; induction F2 with
            | nil => simp
            | cons x l ih => simp [hF2 x List.mem_cons_self, ih fun z hz => hF2 z (List.mem_cons_of_mem _ hz)]
          set A := (F2 ++ b).drop a
          have hA_len : A.length = F2.length + b.length - a := by simp [A, List.length_drop, List.length_append]
          have hy_eq : y = A ++ F2 ++ rtail.take (len - A.length - F2.length) := by
            dsimp only [y]; rw [hT, hrt, List.drop_append_of_le_length (by simp [List.length_append]; omega),
              List.take_append, List.take_of_length_le (by rw [hA_len]; omega),
              List.take_append, List.take_of_length_le (by rw [hA_len]; omega), List.append_assoc]
          rw [hy_eq, List.count_append, List.count_append, hF2_c]; omega
private theorem lcsAligned_skipL_slice {α : Type} {b ys : List α} {i k m : ℕ}
    (h : LcsAligned ((b.drop i).take k) ys m) : LcsAligned b ys m := by
  have hb : b = b.take i ++ ((b.drop i).take k ++ (b.drop i).drop k) := by
    rw [List.take_append_drop, List.take_append_drop]
  rw [hb]; simpa using lcsAligned_append (lcsAligned_zero_left (b.take i))
    (lcsAligned_append h (lcsAligned_zero_left ((b.drop i).drop k)))
private theorem lcsAligned_filter_le {α : Type} (p : α → Bool) {xs ys : List α} {m : ℕ}
    (hxs : ∀ x ∈ xs, p x = true) (h : LcsAligned xs ys m) : m ≤ (ys.filter p).length := by
  induction h with
  | nil => simp
  | @eqMatch a _ _ _ _ ih =>
      simp only [List.filter_cons, hxs a List.mem_cons_self, ↓reduceIte, List.length_cons]
      have := ih fun x hx => hxs x (List.mem_cons_of_mem _ hx); omega
  | @skipL a _ _ _ _ ih => exact ih fun x hx => hxs x (List.mem_cons_of_mem _ hx)
  | @skipR b _ _ _ _ ih =>
      simp only [List.filter_cons]; split_ifs
      · simp [List.length_cons]; exact (ih hxs).trans (Nat.le_succ _)
      · exact ih hxs
private theorem lcsAligned_split_4_non4 {xs ys : List (Fin 7)} {m : ℕ}
    (hy2 : ∀ y ∈ ys, y ≠ 2) (hx356 : ∀ x ∈ xs, x ≠ 3 ∧ x ≠ 5 ∧ x ≠ 6) (h : LcsAligned xs ys m) :
    m ≤ min (xs.count 4) (ys.count 4) + (ys.filter fun z => decide (z = 0) || decide (z = 1)).length := by
  induction h with
  | nil => simp
  | @eqMatch a _ _ _ _ ih =>
      have ih' := ih (fun y hy => hy2 y (List.mem_cons_of_mem _ hy)) (fun x hx => hx356 x (List.mem_cons_of_mem _ hx))
      have ha2 : a ≠ 2 := hy2 a List.mem_cons_self; have ha356 := hx356 a List.mem_cons_self
      by_cases ha4 : a = 4
      · subst ha4; simp; omega
      · have h01 : (decide (a = 0) || decide (a = 1)) = true := by revert ha2 ha356 ha4; fin_cases a <;> decide
        simp [ha4, h01]; omega
  | @skipL a _ _ _ _ ih =>
      have := ih hy2 fun x hx => hx356 x (List.mem_cons_of_mem _ hx); by_cases ha4 : a = 4 <;> simp [ha4] <;> omega
  | @skipR b _ _ _ _ ih =>
      have := ih (fun y hy => hy2 y (List.mem_cons_of_mem _ hy)) hx356
      by_cases hb4 : b = 4
      · subst hb4; simp; omega
      · simp only [List.count_cons_of_ne hb4, List.filter_cons]; split_ifs <;> simp <;> omega
private theorem lcs_nonorth_body_upper {d : ℕ} (u v : Fin d → Bool) (c₀ : Fin d) (hu0 : u c₀ = true)
    (hv0 : v c₀ = true) (m : ℕ)
    (h : LcsAligned (lcsVecBody d fun i => lcsUlCoord (u i)) (lcsVecBody d fun i => lcsVlCoord (v i)) m) :
    m + 1 ≤ lcsE1 d := by
  set M := lcsSepM d
  let uBody := lcsVecBody d fun i => lcsUlCoord (u i); let vBody := lcsVecBody d fun i => lcsVlCoord (v i)
  let uPre := List.replicate M (4 : Fin 7) ++
    ((List.finRange c₀.val).map fun j => lcsUlCoord (u ⟨j.val, by omega⟩) ++ List.replicate M 4).flatten
  let uSuf := List.replicate M (4 : Fin 7) ++ ((List.finRange (d - 1 - c₀.val)).map fun j =>
    lcsUlCoord (u ⟨c₀.val + 1 + j.val, by omega⟩) ++ List.replicate M 4).flatten
  let vPre := List.replicate M (4 : Fin 7) ++
    ((List.finRange c₀.val).map fun j => lcsVlCoord (v ⟨j.val, by omega⟩) ++ List.replicate M 4).flatten
  let vSuf := List.replicate M (4 : Fin 7) ++ ((List.finRange (d - 1 - c₀.val)).map fun j =>
    lcsVlCoord (v ⟨c₀.val + 1 + j.val, by omega⟩) ++ List.replicate M 4).flatten
  have hu_split : uBody = uPre ++ [0, 0, 1, 1] ++ uSuf := by
    dsimp only [uBody, lcsVecBody, uPre, uSuf, M]; rw [sepVecBody_split_coord 4 (lcsSepM d) _ c₀, hu0]; rfl
  have hv_split' : vBody = vPre ++ ([1, 0, 3, 3] ++ vSuf) := by
    dsimp only [vBody, lcsVecBody, vPre, vSuf, M]
    rw [sepVecBody_split_coord 4 (lcsSepM d) _ c₀, hv0, List.append_assoc]; rfl
  have hu_no356 : ∀ x ∈ uBody, x ≠ 3 ∧ x ≠ 5 ∧ x ≠ (6 : Fin 7) :=
    lcsVecBody_mem_imp _ ⟨by decide, by decide, by decide⟩ fun _ => lcsUlCoord_bound _
  have hv_no2 : ∀ y ∈ vBody, y ≠ (2 : Fin 7) :=
    lcsVecBody_mem_imp _ (by decide) fun _ z hz => (lcsVlCoord_bound _ z hz).1
  change LcsAligned uBody vBody m at h; rw [hv_split'] at h
  obtain ⟨uL, uRest, m1, mRest, huL_eq, hm_eq, h1, hRest⟩ := lcsAligned_append_right h
  obtain ⟨uMid, uR, m2, m3, huR_eq, hmR_eq, h2, h3⟩ := lcsAligned_append_right hRest
  have hu_all : uBody = uL ++ uMid ++ uR := by simpa [List.append_assoc, huR_eq] using huL_eq
  have hsp : ∀ {xs ys m'}, (∀ x ∈ xs, x ∈ uBody) → (∀ y ∈ ys, y ∈ vBody) → LcsAligned xs ys m' →
      m' ≤ min (xs.count 4) (ys.count 4) + (ys.filter fun z => decide (z = 0) || decide (z = 1)).length :=
    fun hx hy => lcsAligned_split_4_non4 (fun y h => hv_no2 y (hy y h)) (fun x h => hu_no356 x (hx x h))
  have hm1 := hsp (fun x hx => hu_all ▸ by simp [hx]) (fun y hy => hv_split' ▸ List.mem_append.mpr (Or.inl hy)) h1
  have hm2 := hsp (fun x hx => hu_all ▸ by simp [hx])
    (fun y hy => hv_split' ▸ List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl hy)))) h2
  have hm3 := hsp (fun x hx => hu_all ▸ by simp [hx])
    (fun y hy => hv_split' ▸ List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr hy)))) h3
  have huc4 : ∀ b, (lcsUlCoord b).count 4 = 0 := fun b => by cases b <;> decide
  have hvc4 : ∀ b, (lcsVlCoord b).count 4 = 0 := fun b => by cases b <;> decide
  have hvf01 : ∀ b, ((lcsVlCoord b).filter fun z => decide (z = 0) || decide (z = 1)).length = 2 :=
    fun b => by cases b <;> decide
  dsimp only [vPre, vSuf] at hm1 hm3
  rw [sepMap_count_sep 4 M _ _ (fun _ => hvc4 _), sepMap_filter_eq 4 M _ _
    (fun z => decide (z = (0 : Fin 7)) || decide (z = (1 : Fin 7))) (by decide) 2 (fun _ => hvf01 _)] at hm1
  rw [show (([1, 0, 3, 3] : List (Fin 7)).count 4) = 0 from by decide,
    show (([1, 0, 3, 3] : List (Fin 7)).filter fun z => decide (z = 0) || decide (z = 1)).length = 2
      from by decide] at hm2
  rw [sepMap_count_sep 4 M _ _ (fun _ => hvc4 _), sepMap_filter_eq 4 M _ _
    (fun z => decide (z = (0 : Fin 7)) || decide (z = (1 : Fin 7))) (by decide) 2 (fun _ => hvf01 _),
    show d - 1 - c₀.val + 1 = d - c₀.val by have := c₀.isLt; omega] at hm3
  have hu_c4_sum : uL.count 4 + uMid.count 4 + uR.count 4 = (d + 1) * M := by
    have hc := congrArg (List.count (4 : Fin 7)) hu_all; rw [List.count_append, List.count_append] at hc
    rw [← hc]; exact sepMap_count_sep 4 M d _ (fun _ => huc4 _)
  by_contra hlt; have hc0_lt : c₀.val < d := c₀.isLt
  have hcM : (c₀.val + 1) * M + (d - c₀.val) * M = (d + 1) * M := by
    rw [← Nat.add_mul, show (c₀.val + 1) + (d - c₀.val) = d + 1 by omega]
  have hm_ge : (d + 1) * M + 2 * d ≤ m := by dsimp only [lcsE1, M] at hlt ⊢; omega
  have hm2_eq : m2 = 2 := by omega
  have huPre_c4 : uPre.count 4 = (c₀.val + 1) * M := sepMap_count_sep 4 M _ _ (fun _ => huc4 _)
  have huSuf_c4 : uSuf.count 4 = (d - c₀.val) * M := by
    dsimp only [uSuf]; rw [sepMap_count_sep 4 M _ _ (fun _ => huc4 _), show d - 1 - c₀.val + 1 = d - c₀.val by omega]
  have hM_pos : 1 ≤ M := by dsimp [M, lcsSepM]; omega
  have hall_len : uL.length + uMid.length + uR.length = uPre.length + 4 + uSuf.length := by
    have := congrArg List.length (hu_all.symm.trans hu_split); simp at this; omega
  have huL_len : uPre.length ≤ uL.length := by
    by_contra hlt'
    obtain ⟨p, hp⟩ : ∃ p, uPre = p ++ [4] := by
      dsimp only [uPre]; rw [list_shift_sep_eq (List.replicate M (4 : Fin 7)) c₀.val _,
        show List.replicate M (4 : Fin 7) = List.replicate (M - 1) 4 ++ [4] by
          rw [show M = (M - 1) + 1 by omega, List.replicate_add]; rfl]
      exact ⟨_, (List.append_assoc _ _ [4]).symm⟩
    have h1 := congrArg (List.take uL.length) (hu_all.symm.trans hu_split)
    rw [List.append_assoc uL, List.take_left, List.append_assoc uPre, List.take_append_of_le_length (by omega)] at h1
    have hc := congrArg (List.count (4 : Fin 7)) (List.take_append_drop uL.length uPre)
    have hlp := congrArg List.length hp; simp at hlp
    have h4_in : 1 ≤ (uPre.drop uL.length).count 4 := by
      rw [hp, List.drop_append_of_le_length (by omega), List.count_append, List.count_cons_self]; omega
    rw [← h1, List.count_append] at hc; omega
  have huR_len : uSuf.length ≤ uR.length := by
    by_contra hlt'
    obtain ⟨s, hs⟩ : ∃ s, uSuf = 4 :: s := ⟨_, by
      dsimp only [uSuf]; rw [show M = (M - 1) + 1 by omega, List.replicate_succ]; rfl⟩
    have hsplit_R : uSuf = uSuf.take (uSuf.length - uR.length) ++ uR := by
      have h1 := congrArg (List.drop (uL.length + uMid.length)) (hu_all.symm.trans hu_split)
      rw [List.drop_left' (by simp), List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append,
        List.length_append, show ([0, 0, 1, 1] : List (Fin 7)).length = 4 from rfl,
        show uL.length + uMid.length - (uPre.length + 4) = uSuf.length - uR.length by omega] at h1
      conv_lhs => rw [← List.take_append_drop (uSuf.length - uR.length) uSuf, ← h1]
    have hc := congrArg (List.count (4 : Fin 7)) hsplit_R.symm
    have h4_in : 1 ≤ (uSuf.take (uSuf.length - uR.length)).count 4 := by
      rw [show uSuf.length - uR.length = (uSuf.length - uR.length - 1) + 1 by omega,
        hs, List.take_succ_cons, List.count_cons_self]; omega
    rw [List.count_append] at hc; omega
  have huMid_sub : uMid = (([0, 0, 1, 1] : List (Fin 7)).drop (uL.length - uPre.length)).take uMid.length := by
    have h1 := congrArg (fun l => (l.drop uL.length).take uMid.length) (hu_all.symm.trans hu_split)
    rw [List.append_assoc uL, List.drop_left, List.take_left, List.append_assoc uPre [0, 0, 1, 1],
      List.drop_append, List.drop_eq_nil_of_le huL_len, List.nil_append, List.drop_append,
      List.take_append_of_le_length (by simp [List.length_drop]; omega)] at h1; exact h1
  exact absurd (le_lcsLen_of_aligned (lcsAligned_skipL_slice (hm2_eq ▸ huMid_sub ▸ h2))) (by decide)
private theorem lcs_block_upper {N d : ℕ} (U V : Fin N → Fin d → Bool) (hno : ¬ HasOrthogonalPair U V)
    {bT : List (Fin 7)} (hbT : bT ∈ paddedBlocks N (lcsGD d) (fun i => lcsGA (U i)))
    (j : Fin N) (i k m : ℕ) (h : LcsAligned ((bT.drop i).take k) (lcsGBv (V j)) m) : m ≤ lcsE1 d := by
  let p01 : Fin 7 → Bool := fun z => decide (z = 0) || decide (z = 1)
  let p014 : Fin 7 → Bool := fun z => decide (z = 0 || z = 1 || z = 4)
  have hvgBody_no2 : ∀ z ∈ lcsVecBody d (fun c => lcsVlCoord (V j c)), z ≠ (2 : Fin 7) :=
    lcsVecBody_mem_imp _ (by decide) fun _ z hz => (lcsVlCoord_bound _ z hz).1
  have hvgV_no2 : ∀ z ∈ lcsVgV (V j), z ≠ (2 : Fin 7) := fun z hz => by
    rcases List.mem_append.mp hz with h' | h'; exact hvgBody_no2 z h'; rw [List.mem_singleton.mp h']; decide
  have hvgBody_count : ((lcsVecBody d fun c => lcsVlCoord (V j c)).filter p014).length = lcsE1 d := by
    have h4f : ∀ l : List (Fin 7), (l.filter fun z => decide (z = (4 : Fin 7))).length = l.count 4 := fun l => by
      induction l with
      | nil => simp
      | cons _ _ ih => simp only [List.filter_cons, List.count_cons]; split_ifs <;> simp_all
    dsimp only [lcsVecBody, sepVecBody, lcsE1]
    rw [List.filter_congr (fun z _ =>
        show p014 z = (p01 z || decide (z = (4 : Fin 7))) by dsimp [p014, p01]; fin_cases z <;> decide),
      filter_or_disjoint_length p01 (fun z => decide (z = (4 : Fin 7))) (fun z => by fin_cases z <;> decide),
      h4f, sepMap_count_sep 4 (lcsSepM d) d _ (fun c => by cases V j c <;> decide),
      sepMap_filter_eq 4 (lcsSepM d) d _ p01 (by decide) 2 (fun c => by cases V j c <;> decide)]; omega
  have hvgV_count : ((lcsVgV (V j)).filter p014).length = lcsE1 d := by
    simpa [lcsVgV, List.filter_append, p014,
      show (([5] : List (Fin 7)).filter fun z => decide (z = 0 || z = 1 || z = 4)).length = 0 from by decide]
      using hvgBody_count
  have hZ36 : ∀ z ∈ lcsZU d, z ≠ 3 ∧ z ≠ (6 : Fin 7) :=
    lcsVecBody_mem_imp _ ⟨by decide, by decide⟩ fun _ z hc => ⟨(lcsZlCoord_bound z hc).1, (lcsZlCoord_bound z hc).2.2⟩
  have hb_no36 : ∀ z ∈ bT, z ≠ 3 ∧ z ≠ (6 : Fin 7) := fun z hz => by
    rcases mem_paddedBlocks hbT with rfl | ⟨i0, rfl⟩
    · rcases List.mem_append.mp hz with h | h <;> exact hZ36 z h
    · have hU36 : ∀ w ∈ lcsVgU (U i0), w ≠ 3 ∧ w ≠ (6 : Fin 7) := fun w hw => by
        rcases List.mem_append.mp hw with h | h
        · exact (lcsVecBody_mem_imp _ ⟨by decide, by decide⟩
            (fun _ q hc => ⟨(lcsUlCoord_bound _ q hc).1, (lcsUlCoord_bound _ q hc).2.2⟩) :
            ∀ q ∈ lcsVecBody d fun c => lcsUlCoord (U i0 c), q ≠ 3 ∧ q ≠ 6) w h
        · rw [List.mem_singleton.mp h]; exact ⟨by decide, by decide⟩
      rcases List.mem_append.mp hz with h | h; exact hU36 z h; exact hZ36 z h
  have hno5_bd : ∀ {w ys : List (Fin 7)} {m' : ℕ}, (∀ z ∈ w, z ∈ bT ∧ z ≠ 5) → (∀ z ∈ ys, z ≠ 2) →
      (ys.filter p014).length = lcsE1 d → LcsAligned w ys m' → m' ≤ lcsE1 d := fun {w} {ys} {_} hw hy2 hyf hal => by
    have h2 := lcsAligned_drop_filter_left 2 hy2 hal
    have h014 : ∀ z ∈ w.filter fun z => decide (z ≠ 2), p014 z = true := fun z hz => by
      simp only [List.mem_filter, decide_eq_true_eq] at hz
      have ⟨_, _⟩ := hb_no36 z (hw z hz.1).1; have _ := (hw z hz.1).2; fin_cases z <;> simp_all [p014]
    exact (lcsAligned_filter_le p014 h014 h2).trans_eq hyf
  by_cases h5 : 5 ∈ (bT.drop i).take k
  · rcases mem_paddedBlocks hbT with rfl | ⟨i0, rfl⟩
    · exact absurd ((lcsGD_no56 d 5 (List.mem_of_mem_drop (List.mem_of_mem_take h5))).1 rfl) (by decide)
    · dsimp only [lcsGBv, lcsVgV] at h; obtain ⟨xsL, xsR, mL, mR, hxs_eq, hm_eq, hL, hR⟩ := lcsAligned_append_right h
      by_cases hmR0 : mR = 0
      · have hmL_no5 := lcsAligned_drop_filter_left 5
          (lcsVecBody_mem_imp _ (by decide) fun _ z hc => (lcsVlCoord_bound _ z hc).2.1) hL
        have hmL_bd := hno5_bd (fun z hz => by
          simp only [List.mem_filter, decide_eq_true_eq] at hz
          exact ⟨List.mem_of_mem_drop (List.mem_of_mem_take (hxs_eq ▸ List.mem_append.mpr (Or.inl hz.1))), hz.2⟩)
          hvgBody_no2 hvgBody_count hmL_no5
        omega
      · have hmR_le := (lcsAligned_le_length hR).2; have hmR1 : mR = 1 := by simp at hmR_le; omega
        have h5_R : (5 : Fin 7) ∈ xsR := by
          by_contra hno5; have hbad := lcsAligned_filter_le (fun z => decide (z ≠ (5 : Fin 7)))
            (fun z hz => by simp only [decide_eq_true_eq]; exact fun heq => hno5 (heq ▸ hz)) (hmR1 ▸ hR)
          simp at hbad
        let uBody := lcsVecBody d fun c => lcsUlCoord (U i0 c)
        obtain ⟨c0, hu0, hv0⟩ := exists_true_pair_of_not_orth hno i0 j
        have hGA_eq : lcsGA (U i0) = uBody ++ ([5] ++ lcsZU d) := by simp [lcsGA, lcsVgU, uBody, List.append_assoc]
        have hixs_le : i + xsL.length ≤ uBody.length := by
          by_contra hgt
          have h5_drop : (5 : Fin 7) ∈ ((lcsGA (U i0)).drop (i + xsL.length)).take (k - xsL.length) := by
            have h1 := congrArg (List.drop xsL.length) hxs_eq; rw [List.drop_left, List.drop_take, List.drop_drop] at h1
            exact h1 ▸ h5_R
          have hm := List.mem_of_mem_take h5_drop
          rw [hGA_eq, ← List.append_assoc uBody [5], List.drop_append,
            List.drop_eq_nil_of_le (by simp [List.length_append]; omega), List.nil_append] at hm
          exact (lcsGD_no56 d 5 (by simp [lcsGD, List.mem_of_mem_drop hm])).1 rfl
        have hxsL_sub : xsL = (uBody.drop i).take xsL.length := by
          have hlen_k : xsL.length ≤ k := by
            have := congrArg List.length hxs_eq; rw [List.length_append, List.length_take] at this; omega
          have h1 := congrArg (List.take xsL.length) hxs_eq
          rw [List.take_left, List.take_take, Nat.min_eq_left hlen_k, hGA_eq,
            List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]
            at h1; exact h1.symm
        have hmL_bd := lcs_nonorth_body_upper (U i0) (V j) c0 hu0 hv0 mL (lcsAligned_skipL_slice (hxsL_sub ▸ hL))
        omega
  · exact hno5_bd (fun z hz => ⟨List.mem_of_mem_drop (List.mem_of_mem_take hz), fun heq => h5 (heq ▸ hz)⟩)
      hvgV_no2 hvgV_count h
private theorem lcsAligned_foldr_upper {N d : ℕ} (U V : Fin N → Fin d → Bool) (hno : ¬ HasOrthogonalPair U V)
    (F2 : List (Fin 7)) (hF2_eq : F2 = List.replicate (lcsK2 N d) 6)
    (hT_eq : ovToLCSText U =
      (paddedBlocks N (lcsGD d) (fun i => lcsGA (U i))).foldr (fun b rest => F2 ++ b ++ rest) F2) :
    ∀ bs : List (List (Fin 7)), (∀ b ∈ bs, ∃ j : Fin N, b = lcsGBv (V j)) →
      ∀ (a m : ℕ) (x : List (Fin 7)), x = ((ovToLCSText U).drop a).take x.length →
        LcsAligned x (bs.foldr (fun b rest => F2 ++ b ++ rest) F2) m → m ≤ x.count 6 + bs.length * lcsE1 d
  | [], _, _, m, x, _, h => by
      have hno_non6 : (F2.filter fun z => decide (z ≠ (6 : Fin 7))).length = 0 :=
        filter_length_eq_zero _ _ fun z hz => by rw [hF2_eq] at hz; simp [(List.mem_replicate.mp hz).2]
      have hle := lcsAligned_count_upper (6 : Fin 7) (by simpa only [List.foldr_nil] using h)
      rw [hno_non6, Nat.add_zero] at hle; exact hle.trans (by simp)
  | b :: bs, hbs, a, m, x, hx_slice, h => by
      rw [List.foldr_cons, List.append_assoc] at h
      obtain ⟨u0, x1, m0, m1, hux, hm_eq, hu0, hx1⟩ := lcsAligned_append_right h
      obtain ⟨y0, xrest, my, mr, hyxr, hm1_eq, hy0, hrest⟩ := lcsAligned_append_right hx1
      have hT_no6 : ∀ b' ∈ paddedBlocks N (lcsGD d) (fun i => lcsGA (U i)), ∀ z ∈ b', z ≠ (6 : Fin 7) :=
        fun b' hb' z hz => by
          rcases mem_paddedBlocks hb' with rfl | ⟨i, rfl⟩; exact (lcsGD_no56 d z hz).2; exact lcsGA_no6 (U i) z hz
      have hF2_6 : ∀ z ∈ F2, z = (6 : Fin 7) := fun z hz => by rw [hF2_eq] at hz; exact (List.mem_replicate.mp hz).2
      have hlen_sum : u0.length + y0.length + xrest.length = x.length := by
        rw [hux, hyxr, List.length_append, List.length_append]; omega
      have hxrest_slice : xrest = ((ovToLCSText U).drop (a + u0.length + y0.length)).take xrest.length := by
        have h1 := congrArg (fun l => (l.drop (u0.length + y0.length)).take xrest.length) hx_slice
        rw [hux, hyxr, ← List.append_assoc, List.drop_left' (by simp [List.length_append]), List.take_length,
          List.drop_take, List.take_take, List.drop_drop,
          show min xrest.length ((u0 ++ y0 ++ xrest).length - (u0.length + y0.length)) = xrest.length by
            simp [List.length_append]; omega,
          show a + (u0.length + y0.length) = a + u0.length + y0.length by omega] at h1
        exact h1
      have hih := lcsAligned_foldr_upper U V hno F2 hF2_eq hT_eq bs (fun b' hb' => hbs b' (List.mem_cons_of_mem _ hb'))
        (a + u0.length + y0.length) mr xrest hxrest_slice hrest
      have hm0_le : m0 ≤ u0.count 6 := by
        have h0 := lcsAligned_count_upper (6 : Fin 7) hu0
        rw [filter_length_eq_zero _ _ (fun z hz => by simp [hF2_6 z hz]), Nat.add_zero] at h0
        exact h0.trans (min_le_left _ _)
      have hy0_slice : y0 = ((ovToLCSText U).drop (a + u0.length)).take y0.length := by
        have h1 := congrArg (fun l => (l.drop u0.length).take y0.length) hx_slice
        rw [hux, List.drop_left, hyxr, List.take_left, List.drop_take, List.take_take, List.drop_drop,
          show min y0.length ((u0 ++ (y0 ++ xrest)).length - u0.length) = y0.length by
            simp [List.length_append]] at h1
        exact h1
      obtain ⟨j, rfl⟩ := hbs b List.mem_cons_self
      have hmy_le : my ≤ y0.count 6 + lcsE1 d := by
        rw [hT_eq] at hy0_slice
        rcases lcsSlice_cases (6 : Fin 7) F2 hF2_6 (paddedBlocks N (lcsGD d) (fun i => lcsGA (U i))) hT_no6
            (a + u0.length) y0.length with hbig | ⟨bT, hbT, i, k, hsub⟩ | hempty
        · rw [← hy0_slice] at hbig
          have hbl : (lcsGBv (V j)).length ≤ F2.length := by
            rw [hF2_eq]; simp only [lcsGBv, lcsVgV, List.length_append, List.length_cons, List.length_nil,
              List.length_replicate, lcsVecBody_len d (fun c => lcsVlCoord (V j c)) fun c => by cases V j c <;> rfl]
            dsimp [lcsK2]; omega
          have := (lcsAligned_le_length hy0).2; omega
        · rw [← hy0_slice] at hsub; have hf := lcsAligned_drop_filter_left (6 : Fin 7) (lcsGBv_no6 (V j)) hy0
          rw [hsub] at hf; exact (lcs_block_upper U V hno hbT j i k my hf).trans (Nat.le_add_left _ _)
        · rw [← hy0_slice] at hempty; have hf := lcsAligned_drop_filter_left (6 : Fin 7) (lcsGBv_no6 (V j)) hy0
          rw [hempty] at hf; have := (lcsAligned_le_length hf).1; simp at this; omega
      have hc6 : x.count 6 = u0.count 6 + y0.count 6 + xrest.count 6 := by
        rw [hux, hyxr, List.count_append, List.count_append, Nat.add_assoc]
      simp only [List.length_cons, Nat.succ_mul]; omega
private theorem ovToLCS_soundness {N d : ℕ} (hN : 1 ≤ N) (U V : Fin N → Fin d → Bool)
    (hle : ovToLCSThresh ⟨N, d, U, V⟩ ≤ lcsLen (ovToLCSText U) (ovToLCSPat V)) : HasOrthogonalPair U V := by
  by_contra hno; obtain ⟨m, hm, hall⟩ := (lcsLen_ge_iff_exists_aligned _ _ _).mp hle; dsimp only [ovToLCSThresh] at hm
  set F2 := List.replicate (lcsK2 N d) (6 : Fin 7); set Upad := List.replicate ((2 * N - 2) * lcsK2 N d) (6 : Fin 7)
  let blocksP := (List.finRange N).map fun j => lcsGBv (V j)
  have hP_eq : ovToLCSPat V = Upad ++ (blocksP.foldr (fun b rest => F2 ++ b ++ rest) F2 ++ Upad) := by
    dsimp only [ovToLCSPat]; rw [interleaveF2_eq F2 blocksP, List.append_assoc]
  rw [hP_eq] at hall
  obtain ⟨xL, xRest, mL, mRest, hxL, hm_eq, hL, hRest⟩ := lcsAligned_append_right hall
  obtain ⟨xMid, xR, mMid, mR, hxMR, hmR_eq, hMid, hR⟩ := lcsAligned_append_right hRest
  have hx_all : ovToLCSText U = xL ++ xMid ++ xR := by simpa [List.append_assoc, hxMR] using hxL
  have hxMid_slice : xMid = ((ovToLCSText U).drop xL.length).take xMid.length := by
    have h1 := congrArg (fun l => (l.drop xL.length).take xMid.length) hx_all
    rw [List.append_assoc xL, List.drop_left, List.take_left] at h1; exact h1.symm
  have hmMid_le := lcsAligned_foldr_upper U V hno F2 rfl
    (interleaveF2_eq F2 (paddedBlocks N (lcsGD d) (fun i => lcsGA (U i)))) blocksP
    (fun b hb => by rcases (by simpa [blocksP] using hb : ∃ j, lcsGBv (V j) = b) with ⟨j, rfl⟩; exact ⟨j, rfl⟩)
    xL.length mMid xMid hxMid_slice hMid
  have hUpad_le : ∀ {x m'}, LcsAligned x Upad m' → m' ≤ x.count 6 := fun h => by
    have h0 := lcsAligned_count_upper (6 : Fin 7) h
    rw [filter_length_eq_zero _ _ fun z hz => by simp [(List.mem_replicate.mp hz).2], Nat.add_zero] at h0
    exact h0.trans (min_le_left _ _)
  have hmL_le := hUpad_le hL; have hmR_le := hUpad_le hR
  have hT_c6 : (ovToLCSText U).count 6 = (3 * N - 1) * lcsK2 N d := by
    dsimp only [ovToLCSText]
    rw [interleaveF2_eq F2 _, foldr_blocks_count (6 : Fin 7) F2 (by simp [F2]), paddedBlocks_len, List.length_replicate]
    · congr 1; omega
    · intro b hb; exact List.count_eq_zero.mpr fun hm' => by
        rcases mem_paddedBlocks hb with rfl | ⟨i, rfl⟩
        · exact (lcsGD_no56 d 6 hm').2 rfl
        · exact lcsGA_no6 (U i) 6 hm' rfl
  have hx_c6 : xL.count 6 + xMid.count 6 + xR.count 6 = (3 * N - 1) * lcsK2 N d := by
    rw [← hT_c6, hx_all, List.count_append, List.count_append]
  rw [show blocksP.length = N by simp [blocksP]] at hmMid_le; omega
/-- **Exact Equivalence of `OV → LCS` (`ABW '15`, `lcs_ovToLCS_ge_iff`):** -/
theorem lcs_ovToLCS_ge_iff (x : ovProblem.Inst) (hx : 1 ≤ x.1) : ovProblem.Yes x ↔ lcsProblem.Yes (ovToLCS x) := by
  rcases x with ⟨N, d, U, V⟩; simp only [ovProblem, lcsProblem, ovToLCS, hx, ↓reduceIte]
  exact ⟨ovToLCS_completeness hx U V, ovToLCS_soundness hx U V⟩
private theorem ovToLCS_param_le (x : ovProblem.Inst) :
    lcsProblem.param (ovToLCS x) + 1 ≤ 1000 * (ovProblem.param x + 1) * (ovProblem.size x + 1) ^ 2 := by
  rcases x with ⟨N, d, U, V⟩; dsimp only [lcsProblem, ovToLCS, ovProblem]
  by_cases hN : 1 ≤ N
  · simp only [hN, ↓reduceIte]; set F2 := List.replicate (lcsK2 N d) (6 : Fin 7)
    have hd1 : 1 ≤ (d + 1) ^ 2 := Nat.one_le_pow 2 (d + 1) (by omega)
    have hBL : lcsBodyLen d ≤ 8 * (d + 1) ^ 2 := by dsimp [lcsBodyLen, lcsSepM]; nlinarith
    have hK2 : lcsK2 N d ≤ 68 * (d + 1) ^ 2 := by dsimp [lcsK2]; nlinarith
    have hZ_len : (lcsZU d).length = lcsBodyLen d := lcsVecBody_len _ _ fun _ => rfl
    have hGA_len : ∀ i, (lcsGA (U i)).length = 2 * lcsBodyLen d + 1 := fun i => by
      simp only [lcsGA, lcsVgU, List.length_append, List.length_cons, List.length_nil]
      rw [lcsVecBody_len _ _ (fun c => by cases U i c <;> rfl), hZ_len]; omega
    let blocksT := paddedBlocks N (lcsGD d) (fun i => lcsGA (U i))
    have hbT : (blocksT.map fun b => b ++ F2).flatten.length ≤ (3 * N) * (17 * (d + 1) ^ 2 + 68 * (d + 1) ^ 2) := by
      have hl : blocksT.length ≤ 3 * N := by rw [paddedBlocks_len]; omega
      have h1 := blocks_interleave_len_le blocksT F2 (17 * (d + 1) ^ 2) fun b hb => by
        rcases mem_paddedBlocks hb with rfl | ⟨i, rfl⟩; simp only [lcsGD, List.length_append, hZ_len]; omega
        rw [hGA_len i]; omega
      rw [show F2.length = lcsK2 N d by simp [F2]] at h1; exact h1.trans (Nat.mul_le_mul hl (Nat.add_le_add_left hK2 _))
    have hT_le : (ovToLCSText U).length ≤ 500 * (N + 1) * (d + 1) ^ 2 := by
      dsimp only [ovToLCSText]; rw [List.length_append, List.length_replicate]; nlinarith [hK2, hbT, hd1]
    have hbP : (((List.finRange N).map fun j => lcsGBv (V j)).map fun b => b ++ F2).flatten.length ≤
        N * (9 * (d + 1) ^ 2 + 68 * (d + 1) ^ 2) := by
      have h1 := blocks_interleave_len_le ((List.finRange N).map fun j => lcsGBv (V j)) F2 (9 * (d + 1) ^ 2)
        fun b hb => by
          rcases (by simpa [List.mem_map] using hb : ∃ j, lcsGBv (V j) = b) with ⟨j, rfl⟩
          simp only [lcsGBv, lcsVgV, List.length_append, List.length_cons, List.length_nil]
          rw [lcsVecBody_len _ _ fun c => by cases V j c <;> rfl]; omega
      rw [show ((List.finRange N).map fun j => lcsGBv (V j)).length = N by simp,
        show F2.length = lcsK2 N d by simp [F2]] at h1
      exact h1.trans (Nat.mul_le_mul_left N (Nat.add_le_add_left hK2 _))
    have hP_le : (ovToLCSPat V).length ≤ 500 * (N + 1) * (d + 1) ^ 2 := by
      dsimp only [ovToLCSPat]; simp only [List.length_append, List.length_replicate]
      have hup : (2 * N - 2) * lcsK2 N d ≤ 2 * N * (68 * (d + 1) ^ 2) := Nat.mul_le_mul (by omega) hK2
      nlinarith [hbP, hK2, hup, hd1]
    have hnd : 1 ≤ (N + 1) * (d + 1) ^ 2 := Nat.mul_pos (Nat.succ_pos _) hd1; have hmx := max_le hT_le hP_le; nlinarith
  · simp only [hN, ↓reduceIte, List.length_nil, max_self]
    have hnd : 1 ≤ (N + 1) * (d + 1) ^ 2 := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos _)); nlinarith
/-- **`SETH` Implies `LCS` Has No Strongly Subquadratic Algorithm (`lcs_not_subquadratic_of_seth`, `ABW '15`):** -/
theorem lcs_not_subquadratic_of_seth (M : TimeModel) (hSETH : SETH M)
    (hKsatOV : ∀ k : ℕ, ∃ (U : (kSAT k).Inst → ℕ) (Ku cu : ℕ),
      (∀ x : (kSAT k).Inst, U x ≤ Ku * 2 ^ (x.1 - x.1 / 2) * ((kSAT k).size x + 1) ^ cu) ∧
        M.Computes (fun x => [ksatToOV x]) U)
    (hOVLCS : ∃ (U : ovProblem.Inst → ℕ) (Ku cu : ℕ),
      (∀ x : ovProblem.Inst, U x ≤ Ku * (ovProblem.param x + 1) * (ovProblem.size x + 1) ^ cu) ∧
        M.Computes (fun x => [ovToLCS x]) U) :
    ¬ HasSubquadraticTime M lcsProblem := by
  intro hSub; apply ov_not_subquadratic_of_seth M hSETH hKsatOV; obtain ⟨U, Ku, cu, hU_bd, hU_comp⟩ := hOVLCS
  have hf_eq : ∀ x, ovProblem.Yes x ↔ lcsProblem.Yes (ovToLCS x) := fun x => by
    by_cases hx : 1 ≤ x.1
    · exact lcs_ovToLCS_ge_iff x hx
    · constructor
      · rintro ⟨i, _, _⟩; exact absurd i.isLt (by omega)
      · intro hYes; simp only [lcsProblem, ovToLCS, hx, ↓reduceIte] at hYes
        have hl : lcsLen ([] : List (Fin 7)) [] = 0 := by decide
        rw [hl] at hYes; omega
  refine hasSubquadraticTime_pullback ovToLCS hf_eq 1000 2 ovToLCS_param_le 2 0
    (fun _ => by simp [lcsProblem]) U Ku cu hU_bd hU_comp hSub

/-! ## Section 4: `ABW '15` Constant-Size-Grammar `k`-Clique to `CFG` Parsing -/
private abbrev fin69 (n : ℕ) : Fin 69 := ⟨n % 69, Nat.mod_lt _ (by decide)⟩
private def abwEPBin (b ctr off : ℕ) : List (Fin 69 × Fin 69) := match off with
  | 0 => [(1, fin69 (b + 1))] | 1 => [(fin69 (b + 2), 4)] | 2 => [(1, fin69 (b + 3)), (2, fin69 (b + 4))]
  | 3 => [(fin69 (b + 2), 3), (fin69 (b + 2), 1)] | 4 => [(fin69 (b + 5), 3)]
  | 5 => [(1, fin69 (b + 6)), (1, fin69 (b + 7)), (1, fin69 (b + 8))]
  | 6 => [(fin69 (b + 5), 3), (fin69 (b + 5), 1)] | 7 => [(fin69 ctr, 4)] | 8 => [(fin69 b, 4)] | _ => []
private def abwTermTargets (A : Fin 69) : List (Fin 16) :=
  if h : 1 ≤ A.val ∧ A.val ≤ 16 then [⟨A.val - 1, by omega⟩] else match A.val with
    | 17 => [0, 1, 2, 3, 4, 5, 6] | 18 => [0, 1, 2, 3, 7, 8, 9] | 19 => [0, 1, 2, 3, 10, 11, 12]
    | 20 => [0, 1, 2, 3, 13, 14, 15] | 21 => [6] | 22 => [7] | 23 => [9] | 24 => [10]
    | 25 => [12] | 26 => [13] | 66 => [4] | 67 => [15] | _ => []
private def abwBinTargets (A : Fin 69) : List (Fin 69 × Fin 69) := match A.val with
  | 0 => [(66, 68)] | 17 => ([0, 1, 2, 3, 4, 5, 6] : List ℕ).map fun t => (fin69 (t + 1), 17)
  | 18 => ([0, 1, 2, 3, 7, 8, 9] : List ℕ).map fun t => (fin69 (t + 1), 18)
  | 19 => ([0, 1, 2, 3, 10, 11, 12] : List ℕ).map fun t => (fin69 (t + 1), 19)
  | 20 => ([0, 1, 2, 3, 13, 14, 15] : List ℕ).map fun t => (fin69 (t + 1), 20)
  | 21 => [(7, 17)] | 22 => [(18, 8)] | 23 => [(10, 18)] | 24 => [(19, 11)] | 25 => [(13, 19)]
  | 26 => [(20, 14)] | 27 => [(21, 22)] | 28 => [(23, 24)] | 29 => [(25, 26)] | 57 => [(9, 39)]
  | 58 => [(12, 48)] | 59 => [(57, 58)] | 60 => [(30, 59)] | 61 => [(60, 15)] | 62 => [(6, 61)]
  | 63 => [(1, 64), (2, 65)] | 64 => [(63, 1), (62, 1)] | 65 => [(63, 2), (62, 2)]
  | 66 => [(17, 5)] | 67 => [(16, 20)] | 68 => [(63, 67)]
  | n => if 30 ≤ n ∧ n < 39 then abwEPBin 30 27 (n - 30)
      else if 39 ≤ n ∧ n < 48 then abwEPBin 39 28 (n - 39)
      else if 48 ≤ n ∧ n < 57 then abwEPBin 48 29 (n - 48) else []
/-- Constant-size CNF grammar `abwGrammar : CNFGrammar (Fin 16) (Fin 69)` (`ABW '15`),
independent of `n` and `r`, with `147` rules (`52` terminal + `95` binary, `0` unit rules). -/
def abwGrammar : CNFGrammar (Fin 16) (Fin 69) where
  start := 0
  binary A B C := decide ((B, C) ∈ abwBinTargets A)
  terminal A t := decide (t ∈ abwTermTargets A)
/-- Constant-size verification: `abwGrammar.ruleCount = 147` (`52` terminal + `95` binary). -/
theorem abwGrammar_ruleCount : abwGrammar.ruleCount = 147 := by
  have hbin : abwGrammar.binaryRules = Finset.univ.biUnion fun A : Fin 69 =>
      (abwBinTargets A).toFinset.image fun p => (A, p) := by
    ext ⟨A, B, C⟩
    simp only [CNFGrammar.binaryRules, abwGrammar, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset]
    exact ⟨fun h => ⟨A, (B, C), h, rfl⟩, by rintro ⟨_, _, h, he⟩; cases he; exact h⟩
  have hterm : abwGrammar.terminalRules = Finset.univ.biUnion fun A : Fin 69 =>
      (abwTermTargets A).toFinset.image fun t => (A, t) := by
    ext ⟨A, t⟩
    simp only [CNFGrammar.terminalRules, abwGrammar, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset]
    exact ⟨fun h => ⟨A, t, h, rfl⟩, by rintro ⟨_, _, h, he⟩; cases he; exact h⟩
  have hcard_pair : ∀ {α β : Type} [DecidableEq α] [DecidableEq β] (A : α) (s : Finset β),
      (s.image fun x => (A, x)).card = s.card :=
    fun A s => Finset.card_image_of_injective s fun _ _ h => (Prod.mk.inj h).2
  rw [CNFGrammar.ruleCount, hbin, hterm, Finset.card_biUnion, Finset.card_biUnion]
  · simp only [hcard_pair]
    rw [show (∑ A : Fin 69, (abwBinTargets A).toFinset.card) = 95 by decide,
      show (∑ A : Fin 69, (abwTermTargets A).toFinset.card) = 52 by decide]
  all_goals
    intro A _ B _ hne; refine Finset.disjoint_left.mpr fun r hA hB => ?_; simp only [Finset.mem_image] at hA hB
    rcases hA with ⟨_, _, rfl⟩; rcases hB with ⟨_, _, h⟩; exact hne (congrArg Prod.fst h).symm
/-- `ABW '15` vertex-choice and closed-neighborhood encodings (`Fin 16`). -/
def abwEncVert (n : ℕ) (u : Fin n) : List (Fin 16) :=
  List.replicate (u.val + 1) 0 ++ [1] ++ List.replicate (n - u.val) 0
private def abwEncCNRow (n : ℕ) (G : Fin n → Fin n → Bool) (v : Fin n) : List (Fin 16) :=
  (List.finRange n).map fun w => if G v w then 2 else 0
private def abwEncCNOne (n : ℕ) (G : Fin n → Fin n → Bool) (v : Fin n) : List (Fin 16) :=
  [3] ++ abwEncCNRow n G v ++ [3]
private def abwTupleVert (n r : ℕ) (t : Fin r → Fin n) : List (Fin 16) :=
  ((List.finRange r).map fun i => abwEncVert n (t i)).flatten
private def abwPairVertList (r : ℕ) {n : ℕ} (t : Fin r → Fin n) : List (Fin n) :=
  ((List.finRange r).map fun _ => (List.finRange r).map t).flatten
private def abwPairCNList (r : ℕ) {n : ℕ} (t : Fin r → Fin n) : List (Fin n) :=
  ((List.finRange r).map fun j => (List.finRange r).map fun _ => t j).flatten
private def abwTupleVertRep (n r : ℕ) (t : Fin r → Fin n) : List (Fin 16) :=
  ((abwPairVertList r t).map (abwEncVert n)).flatten
private def abwTupleCN (n r : ℕ) (G : Fin n → Fin n → Bool) (t : Fin r → Fin n) : List (Fin 16) :=
  (((abwPairCNList r t).map (abwEncCNOne n G)).flatten).reverse
private def abwBlk {α : Type} (dO dM dC : α) (h1 h2 : List α) : List α := [dO] ++ h1 ++ [dM] ++ h2 ++ [dC]
/-- Construct the `ABW '15` CFG input word `abwWord n r G A B C` over `Fin 16`. -/
def abwWord (n r : ℕ) (G : Fin n → Fin n → Bool) (A B C : List (Fin r → Fin n)) : List (Fin 16) :=
  (A.map fun a => abwBlk 4 5 6 (abwTupleVert n r a) (abwTupleVertRep n r a)).flatten ++
  (B.map fun b => abwBlk 7 8 9 (abwTupleCN n r G b) (abwTupleVertRep n r b)).flatten ++
  (C.map fun c => abwBlk 10 11 12 (abwTupleCN n r G c) (abwTupleVertRep n r c)).flatten ++
  (A.reverse.map fun a => abwBlk 13 14 15 (abwTupleCN n r G a) (abwTupleVert n r a).reverse).flatten
/-- Tripartite `r`-Clique predicate across tuple lists `A, B, C : List (Fin r → Fin n)`. -/
def HasTripartiteRClique (n r : ℕ) (G : Fin n → Fin n → Bool) (A B C : List (Fin r → Fin n)) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C,
    ∀ i j k : Fin r, G (a i) (b j) = true ∧ G (b j) (c k) = true ∧ G (c k) (a i) = true
instance (n r : ℕ) (G : Fin n → Fin n → Bool) (A B C : List (Fin r → Fin n)) :
    Decidable (HasTripartiteRClique n r G A B C) :=
  inferInstanceAs (Decidable (∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C,
    ∀ i j k : Fin r, G (a i) (b j) = true ∧ G (b j) (c k) = true ∧ G (c k) (a i) = true))
private theorem abwT_term_eq (t s : Fin 16) : abwGrammar.terminal (fin69 (t.val + 1)) s = decide (s = t) := by
  fin_cases t <;> fin_cases s <;> decide
private theorem abwT_term (t : Fin 16) : Derives abwGrammar (fin69 (t.val + 1)) [t] :=
  .term (by rw [abwT_term_eq, decide_eq_true_eq])
private theorem abwT_eq_singleton {A : Fin 69} {w : List (Fin 16)} (h1 : 1 ≤ A.val) (h2 : A.val ≤ 16)
    (h : Derives abwGrammar A w) : w = [⟨A.val - 1, by omega⟩] := by
  cases h with
  | term ht =>
      simp only [abwGrammar, abwTermTargets, h1, h2, and_self, ↓reduceDIte, List.mem_singleton,
        decide_eq_true_eq] at ht; simp [ht]
  | bin hb _ _ =>
      have hbin : ∀ X : Fin 69, 1 ≤ X.val → X.val ≤ 16 → abwBinTargets X = [] := by decide
      simp only [abwGrammar, hbin A h1 h2, List.not_mem_nil, decide_false] at hb; cases hb
private theorem abwT_val_eq {t : Fin 16} {A : Fin 69} (hA : A = fin69 (t.val + 1)) {w : List (Fin 16)}
    (h : Derives abwGrammar A w) : w = [t] := by
  subst hA; have ht := t.isLt; have hlt : t.val + 1 < 69 := by omega
  rw [abwT_eq_singleton (by dsimp [fin69]; rw [Nat.mod_eq_of_lt hlt]; omega)
    (by dsimp [fin69]; rw [Nat.mod_eq_of_lt hlt]; omega) h]
  congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt hlt]
private theorem abw_bin1 {A B C : Fin 69} (hT : abwTermTargets A = []) (hB : abwBinTargets A = [(B, C)])
    {w : List (Fin 16)} (hD : Derives abwGrammar A w) :
    ∃ u v, Derives abwGrammar B u ∧ Derives abwGrammar C v ∧ w = u ++ v := by
  cases hD with
  | term ht => simp [abwGrammar, hT] at ht
  | @bin _ B' C' u v hb hu hv =>
      have hm : (B', C') ∈ [(B, C)] := by simpa [abwGrammar, hB] using hb
      simp only [List.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩; exact ⟨u, v, hu, hv, rfl⟩
private theorem abw_delimL {A R : Fin 69} {d : Fin 16} (hT : abwTermTargets A = [d])
    (hB : abwBinTargets A = [(fin69 (d.val + 1), R)]) {u : List (Fin 16)} (hu : Derives abwGrammar A u) :
    ∃ p, u = [d] ++ p := by
  cases hu with
  | term ht =>
      simp only [abwGrammar, hT, List.mem_singleton, decide_eq_true_eq] at ht; exact ⟨[], by simp [ht]⟩
  | @bin _ B C _ _ hb hu' _ =>
      have hm : (B, C) ∈ [(fin69 (d.val + 1), R)] := by simpa [abwGrammar, hB] using hb
      simp only [List.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
      obtain rfl := abwT_val_eq rfl hu'; exact ⟨_, rfl⟩
private theorem abw_delimR {A L : Fin 69} {d : Fin 16} (hT : abwTermTargets A = [d])
    (hB : abwBinTargets A = [(L, fin69 (d.val + 1))]) {v : List (Fin 16)} (hv : Derives abwGrammar A v) :
    ∃ q, v = q ++ [d] := by
  cases hv with
  | term ht =>
      simp only [abwGrammar, hT, List.mem_singleton, decide_eq_true_eq] at ht; exact ⟨[], by simp [ht]⟩
  | @bin _ B C _ _ hb _ hv' =>
      have hm : (B, C) ∈ [(L, fin69 (d.val + 1))] := by simpa [abwGrammar, hB] using hb
      simp only [List.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
      obtain rfl := abwT_val_eq rfl hv'; exact ⟨_, rfl⟩
private theorem abw_derives_skip (S : Fin 69) (w : List (Fin 16)) (hne : w ≠ [])
    (hterm : ∀ t ∈ w, abwGrammar.terminal S t = true)
    (hbin : ∀ t ∈ w, ∃ A', abwGrammar.terminal A' t = true ∧ abwGrammar.binary S A' S = true) :
    Derives abwGrammar S w := by
  induction w with
  | nil => exact absurd rfl hne
  | cons a w ih => cases w with
      | nil => exact .term (hterm a List.mem_cons_self)
      | cons _ _ =>
          obtain ⟨A', hA', hB⟩ := hbin a List.mem_cons_self
          exact .bin hB (.term hA') (ih (List.cons_ne_nil _ _)
            (fun t ht => hterm t (List.mem_cons_of_mem _ ht)) (fun t ht => hbin t (List.mem_cons_of_mem _ ht)))
private theorem abw_skip_complete (S : Fin 69) (P : Fin 16 → Bool)
    (hT : ∀ t : Fin 16, P t = true → abwGrammar.terminal S t = true)
    (hB : ∀ t : Fin 16, P t = true → abwGrammar.binary S (fin69 (t.val + 1)) S = true)
    {w : List (Fin 16)} (hne : w ≠ []) (hw : ∀ t ∈ w, P t = true) : Derives abwGrammar S w :=
  abw_derives_skip S w hne (fun t ht => hT t (hw t ht))
    (fun t ht => ⟨fin69 (t.val + 1), by rw [abwT_term_eq, decide_eq_true_eq], hB t (hw t ht)⟩)
private theorem abw_skip_toks (S : Fin 69) (P : Fin 16 → Bool) (hT : (abwTermTargets S).all P = true)
    (hB : (abwBinTargets S).all (fun p =>
      if h : 1 ≤ p.1.val ∧ p.1.val ≤ 16 then P ⟨p.1.val - 1, by omega⟩ && decide (p.2 = S) else false) = true) :
    ∀ {w : List (Fin 16)}, Derives abwGrammar S w → ∀ t ∈ w, P t = true := by
  intro w h; induction h with
  | term ht =>
      intro x hx; rw [List.mem_singleton.mp hx]
      exact List.all_eq_true.mp hT _ (by simpa [abwGrammar] using ht)
  | @bin A' B C u v hb hu hv ihu ihv =>
      have hall := List.all_eq_true.mp hB (B, C) (by simpa [abwGrammar] using hb)
      split_ifs at hall with h16
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
      obtain ⟨hPB, rfl⟩ := hall; obtain rfl := abwT_eq_singleton h16.1 h16.2 hu
      intro x hx; rcases List.mem_append.mp hx with hx1 | hx2
      · rw [List.mem_singleton.mp hx1]; exact hPB
      · exact ihv hT hB x hx2
private theorem abw_skipAL_toks {w : List (Fin 16)} (h : Derives abwGrammar 17 w) : ∀ t ∈ w, t.val ≤ 6 :=
  fun t ht => by simpa using abw_skip_toks 17 (fun s => decide (s.val ≤ 6)) rfl rfl h t ht
private theorem abw_skipAR_toks {w : List (Fin 16)} (h : Derives abwGrammar 20 w) :
    ∀ t ∈ w, t.val ≤ 3 ∨ 13 ≤ t.val := fun t ht => by
  simpa using abw_skip_toks 20 (fun s => decide (s.val ≤ 3 ∨ 13 ≤ s.val)) rfl rfl h t ht
private theorem abw_outerL_inv {w : List (Fin 16)} (h : Derives abwGrammar 66 w) :
    ∃ p, w = p ++ [4] ∧ ∀ t ∈ p, t.val ≤ 6 := by
  cases h with
  | term ht => exact ⟨[], by simp [(by decide : ∀ t, abwGrammar.terminal 66 t = true → t = 4) _ ht], by simp⟩
  | @bin _ B C _ _ hb hu hv =>
      have hm : (B, C) ∈ [(17, 5)] := by simpa [abwGrammar, show abwBinTargets 66 = [(17, 5)] from rfl] using hb
      simp only [List.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
      obtain rfl := abwT_val_eq (t := 4) rfl hv; exact ⟨_, rfl, abw_skipAL_toks hu⟩
private theorem abw_outerRC_inv {w : List (Fin 16)} (h : Derives abwGrammar 67 w) :
    ∃ s, w = [15] ++ s ∧ ∀ t ∈ s, t.val ≤ 3 ∨ 13 ≤ t.val := by
  cases h with
  | term ht => exact ⟨[], by simp [(by decide : ∀ t, abwGrammar.terminal 67 t = true → t = 15) _ ht], by simp⟩
  | @bin _ B C _ _ hb hu hv =>
      have hm : (B, C) ∈ [(16, 20)] := by simpa [abwGrammar, show abwBinTargets 67 = [(16, 20)] from rfl] using hb
      simp only [List.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
      obtain rfl := abwT_val_eq (t := 15) rfl hu; exact ⟨_, rfl, abw_skipAR_toks hv⟩
private abbrev epBase (k : Fin 3) : Fin 69 := fin69 (30 + 9 * k.val)
private abbrev epCtr (k : Fin 3) : Fin 69 := fin69 (27 + k.val)
private def midD0 (k : Fin 3) : Fin 16 := ⟨6 + 3 * k.val, by omega⟩
private def midD1 (k : Fin 3) : Fin 16 := ⟨7 + 3 * k.val, by omega⟩
private theorem abw_midCenter_inv (k : Fin 3) {w : List (Fin 16)} (h : Derives abwGrammar (epCtr k) w) :
    ∃ g, w = midD0 k :: g ++ [midD1 k] := by
  fin_cases k <;> (
    obtain ⟨_, _, hu, hv, rfl⟩ := abw_bin1 rfl rfl h; obtain ⟨p, rfl⟩ := abw_delimL rfl rfl hu
    obtain ⟨q, rfl⟩ := abw_delimR rfl rfl hv; exact ⟨p ++ q, by simp [midD0, midD1]⟩)
private theorem abw_matchA_body_inv : ∀ (N : ℕ) (w : List (Fin 16)), w.length ≤ N → Derives abwGrammar 63 w →
      ∃ L mid, w = L ++ mid ++ L.reverse ∧ L ≠ [] ∧ (∀ t ∈ L, t = 0 ∨ t = 1) ∧ Derives abwGrammar 62 mid
  | 0, _, hw, h => absurd h.length_pos (by omega)
  | N + 1, _, hw, h => by
      cases h with
      | term ht => simp [abwGrammar, abwTermTargets] at ht
      | @bin _ B C u v hb hu hv =>
          have hm : (B, C) ∈ abwBinTargets 63 := by simpa [abwGrammar] using hb
          rw [show abwBinTargets 63 = [(1, 64), (2, 65)] from rfl] at hm
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
          have hstep : ∀ (N' : Fin 69) (c : Fin 16) (_ : c = 0 ∨ c = 1) (v' : List (Fin 16)),
              abwTermTargets N' = [] → abwBinTargets N' = [(63, fin69 (c.val + 1)), (62, fin69 (c.val + 1))] →
              v'.length ≤ N → Derives abwGrammar N' v' → ∃ L mid, [c] ++ v' = L ++ mid ++ L.reverse ∧
                L ≠ [] ∧ (∀ t ∈ L, t = 0 ∨ t = 1) ∧ Derives abwGrammar 62 mid := fun N' c hc v' hT hB hvlen hv' => by
            cases hv' with
            | term ht => simp [abwGrammar, hT] at ht
            | @bin _ B' C' _ _ hb' hu' hv'' =>
                have hm' : (B', C') ∈ [(63, fin69 (c.val + 1)), (62, fin69 (c.val + 1))] := by
                  simpa [abwGrammar, hB] using hb'
                simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm'
                obtain rfl := abwT_val_eq (t := c) (by rcases hm' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl) hv''
                rcases hm' with ⟨rfl, _⟩ | ⟨rfl, _⟩
                · obtain ⟨L, mid, hweq, _, hL01, hmid⟩ := abw_matchA_body_inv N _ (by simp at hvlen; omega) hu'
                  exact ⟨c :: L, mid, by rw [hweq]; simp [List.append_assoc], List.cons_ne_nil _ _,
                    (fun t ht => by rcases List.mem_cons.mp ht with rfl | h'; exact hc; exact hL01 t h'), hmid⟩
                · exact ⟨[c], _, by simp, List.cons_ne_nil _ _, fun t ht => (List.mem_singleton.mp ht) ▸ hc, hu'⟩
          rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · obtain rfl := abwT_val_eq (t := 0) rfl hu; exact hstep 64 0 (Or.inl rfl) v rfl rfl (by simp at hw; omega) hv
          · obtain rfl := abwT_val_eq (t := 1) rfl hu; exact hstep 65 1 (Or.inr rfl) v rfl rfl (by simp at hw; omega) hv
private theorem abw_ep_term (k : Fin 3) (off : ℕ) (h : off < 9) :
    abwTermTargets (fin69 (30 + 9 * k.val + off)) = [] :=
  (by decide : ∀ k : Fin 3, ∀ o : Fin 9, abwTermTargets (fin69 (30 + 9 * k.val + o.val)) = []) k ⟨off, h⟩
private theorem abw_ep_bin (k : Fin 3) (off : ℕ) (h : off < 9) :
    abwBinTargets (fin69 (30 + 9 * k.val + off)) = abwEPBin (30 + 9 * k.val) (27 + k.val) off :=
  (by intro k o; fin_cases k <;> fin_cases o <;> rfl :
    ∀ k : Fin 3, ∀ o : Fin 9,
      abwBinTargets (fin69 (30 + 9 * k.val + o.val)) = abwEPBin (30 + 9 * k.val) (27 + k.val) o.val) k ⟨off, h⟩
private theorem abw_epPostO_inv (k : Fin 3) :
    ∀ (N : ℕ) (w : List (Fin 16)), w.length ≤ N → Derives abwGrammar (fin69 (30 + 9 * k.val + 5)) w →
      ∃ (m : ℕ) (R mid : List (Fin 16)),
        w = List.replicate (m + 1) 0 ++ mid ++ [3] ++ R ∧ R.length = m ∧ (∀ x ∈ R, x = 0 ∨ x = 2) ∧
          (Derives abwGrammar (epCtr k) mid ∨ Derives abwGrammar (epBase k) mid)
  | 0, _, _, h => absurd h.length_pos (by omega)
  | N + 1, _, hw, h => by
      cases h with
      | term ht => simp [abwGrammar, abw_ep_term k 5 (by decide)] at ht
      | @bin _ B C _ _ hb hu hv =>
          have hbm : (B, C) ∈ abwEPBin (30 + 9 * k.val) (27 + k.val) 5 := by
            simpa [abwGrammar, abw_ep_bin k 5 (by decide)] using hb
          simp only [abwEPBin, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hbm
          have hadd : ∀ (c : Fin 16) (_ : c = 0 ∨ c = 2) (u' : List (Fin 16)),
              Derives abwGrammar (fin69 (30 + 9 * k.val + 5)) u' → u'.length ≤ N →
              ∃ (m : ℕ) (R mid : List (Fin 16)),
                [0] ++ (u' ++ [c]) = List.replicate (m + 1) 0 ++ mid ++ [3] ++ R ∧ R.length = m ∧
                  (∀ x ∈ R, x = 0 ∨ x = 2) ∧
                  (Derives abwGrammar (epCtr k) mid ∨ Derives abwGrammar (epBase k) mid) := fun c hc u' hu' hulen => by
            obtain ⟨m, R, mid, heq, hRl, hR02, hmid⟩ := abw_epPostO_inv k N u' hulen hu'
            refine ⟨m + 1, R ++ [c], mid, by rw [heq]; simp [List.replicate_succ, List.append_assoc], by simp [hRl],
              (fun x hx => by
                rcases List.mem_append.mp hx with h1 | h2; exact hR02 x h1; rw [List.mem_singleton.mp h2]; exact hc),
              hmid⟩
          obtain rfl := abwT_val_eq (t := 0) (by rcases hbm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl) hu
          rcases hbm with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
          · cases hv with
            | term ht => simp [abwGrammar, abw_ep_term k 6 (by decide)] at ht
            | @bin _ B' C' _ _ hb' hu' hv' =>
                have hbm' : (B', C') ∈ abwEPBin (30 + 9 * k.val) (27 + k.val) 6 := by
                  simpa [abwGrammar, abw_ep_bin k 6 (by decide)] using hb'
                simp only [abwEPBin, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hbm'
                rcases hbm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · obtain rfl := abwT_val_eq (t := 2) rfl hv'; exact hadd 2 (Or.inr rfl) _ hu' (by simp at hw; omega)
                · obtain rfl := abwT_val_eq (t := 0) rfl hv'; exact hadd 0 (Or.inl rfl) _ hu' (by simp at hw; omega)
          · obtain ⟨_, _, hu', hv', rfl⟩ := abw_bin1 (B := epCtr k) (C := 4)
              (abw_ep_term k 7 (by decide)) (by rw [abw_ep_bin k 7 (by decide)]; rfl) hv
            obtain rfl := abwT_val_eq (t := 3) rfl hv'
            exact ⟨0, [], _, by simp [List.replicate_one], rfl, (fun _ h => by simp at h), Or.inl hu'⟩
          · obtain ⟨_, _, hu', hv', rfl⟩ := abw_bin1 (B := epBase k) (C := 4)
              (abw_ep_term k 8 (by decide)) (by rw [abw_ep_bin k 8 (by decide)]; rfl) hv
            obtain rfl := abwT_val_eq (t := 3) rfl hv'
            exact ⟨0, [], _, by simp [List.replicate_one], rfl, (fun _ h => by simp at h), Or.inr hu'⟩
private theorem abw_epPreO_inv (k : Fin 3) :
    ∀ (N : ℕ) (w : List (Fin 16)), w.length ≤ N → Derives abwGrammar (fin69 (30 + 9 * k.val + 2)) w →
      ∃ (u m : ℕ) (R2 R1 mid : List (Fin 16)),
        w = (List.replicate u 0 ++ [1] ++ List.replicate (m + 1) 0) ++ mid ++ ([3] ++ R2 ++ [2] ++ R1) ∧
          R1.length = u ∧ R2.length = m ∧ (∀ x ∈ R1, x = 0 ∨ x = 2) ∧ (∀ x ∈ R2, x = 0 ∨ x = 2) ∧
          (Derives abwGrammar (epCtr k) mid ∨ Derives abwGrammar (epBase k) mid)
  | 0, _, _, h => absurd h.length_pos (by omega)
  | N + 1, _, hw, h => by
      cases h with
      | term ht => simp [abwGrammar, abw_ep_term k 2 (by decide)] at ht
      | @bin _ B C _ _ hb hu hv =>
          have hbm : (B, C) ∈ abwEPBin (30 + 9 * k.val) (27 + k.val) 2 := by
            simpa [abwGrammar, abw_ep_bin k 2 (by decide)] using hb
          simp only [abwEPBin, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hbm
          have hadd : ∀ (c : Fin 16) (_ : c = 0 ∨ c = 2) (u' : List (Fin 16)),
              Derives abwGrammar (fin69 (30 + 9 * k.val + 2)) u' → u'.length ≤ N →
              ∃ (u m : ℕ) (R2 R1 mid : List (Fin 16)),
                [0] ++ (u' ++ [c]) =
                    (List.replicate u 0 ++ [1] ++ List.replicate (m + 1) 0) ++ mid ++ ([3] ++ R2 ++ [2] ++ R1) ∧
                  R1.length = u ∧ R2.length = m ∧ (∀ x ∈ R1, x = 0 ∨ x = 2) ∧
                  (∀ x ∈ R2, x = 0 ∨ x = 2) ∧
                  (Derives abwGrammar (epCtr k) mid ∨ Derives abwGrammar (epBase k) mid) := fun c hc u' hu' hulen => by
            obtain ⟨u, m, R2, R1, mid, heq, hR1l, hR2l, hR1, hR2, hmid⟩ := abw_epPreO_inv k N u' hulen hu'
            refine ⟨u + 1, m, R2, R1 ++ [c], mid, by rw [heq]; simp [List.replicate_succ, List.append_assoc],
              by simp [hR1l], hR2l,
              (fun x hx => by rcases List.mem_append.mp hx with h1 | h2; exact hR1 x h1; simp_all),
              hR2, hmid⟩
          rcases hbm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · obtain rfl := abwT_val_eq (t := 0) rfl hu; cases hv with
            | term ht => simp [abwGrammar, abw_ep_term k 3 (by decide)] at ht
            | @bin _ B' C' _ _ hb' hu' hv' =>
                have hbm' : (B', C') ∈ abwEPBin (30 + 9 * k.val) (27 + k.val) 3 := by
                  simpa [abwGrammar, abw_ep_bin k 3 (by decide)] using hb'
                simp only [abwEPBin, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hbm'
                rcases hbm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · obtain rfl := abwT_val_eq (t := 2) rfl hv'; exact hadd 2 (Or.inr rfl) _ hu' (by simp at hw; omega)
                · obtain rfl := abwT_val_eq (t := 0) rfl hv'; exact hadd 0 (Or.inl rfl) _ hu' (by simp at hw; omega)
          · obtain rfl := abwT_val_eq (t := 1) rfl hu
            obtain ⟨_, _, hu', hv', rfl⟩ := abw_bin1 (B := fin69 (30 + 9 * k.val + 5)) (C := 3)
              (abw_ep_term k 4 (by decide)) (by rw [abw_ep_bin k 4 (by decide)]; rfl) hv
            obtain rfl := abwT_val_eq (t := 2) rfl hv'
            obtain ⟨m, R2, mid, heq, hR2l, hR2, hmid⟩ := abw_epPostO_inv k N _ (by simp at hw; omega) hu'
            exact ⟨0, m, R2, [], mid, by rw [heq]; simp [List.append_assoc], rfl, hR2l,
              (fun _ hx => by simp at hx), hR2, hmid⟩
private theorem abw_ep_inv (k : Fin 3) {w : List (Fin 16)} (h : Derives abwGrammar (epBase k) w) :
    ∃ (u m : ℕ) (R2 R1 mid : List (Fin 16)),
      w = (List.replicate (u + 1) 0 ++ [1] ++ List.replicate (m + 1) 0) ++ mid ++
        ([3] ++ R2 ++ [2] ++ R1 ++ [3]) ∧ R1.length = u ∧ R2.length = m ∧
        (∀ x ∈ R1, x = 0 ∨ x = 2) ∧ (∀ x ∈ R2, x = 0 ∨ x = 2) ∧
        (Derives abwGrammar (epCtr k) mid ∨ Derives abwGrammar (epBase k) mid) := by
  change Derives abwGrammar (fin69 (30 + 9 * k.val + 0)) w at h
  obtain ⟨_, _, h1, h2, rfl⟩ := abw_bin1 (B := 1) (C := fin69 (30 + 9 * k.val + 1))
    (abw_ep_term k 0 (by decide)) (by rw [abw_ep_bin k 0 (by decide)]; rfl) h
  obtain ⟨_, _, h3, h4, rfl⟩ := abw_bin1 (B := fin69 (30 + 9 * k.val + 2)) (C := 4)
    (abw_ep_term k 1 (by decide)) (by rw [abw_ep_bin k 1 (by decide)]; rfl) h2
  obtain rfl := abwT_val_eq (t := 0) rfl h1; obtain rfl := abwT_val_eq (t := 3) rfl h4
  obtain ⟨u, m, R2, R1, mid, heq, hR1l, hR2l, hR1, hR2, hmid⟩ := abw_epPreO_inv k _ _ le_rfl h3
  exact ⟨u, m, R2, R1, mid, by rw [heq]; simp [List.replicate_succ, List.append_assoc], hR1l, hR2l, hR1, hR2, hmid⟩
private theorem abw_list_split_delim {α : Type} (d : α) :
    ∀ {l1 l2 r1 r2 : List α}, d ∉ l1 → d ∉ l2 → l1 ++ d :: r1 = l2 ++ d :: r2 → l1 = l2 ∧ r1 = r2
  | [], [], _, _, _, _, heq => by simp_all
  | [], _ :: _, _, _, _, hl2, heq => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact absurd heq.1.symm (fun h => hl2 (h ▸ List.mem_cons_self))
  | _ :: _, [], _, _, hl1, _, heq => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact absurd heq.1 (fun h => hl1 (h ▸ List.mem_cons_self))
  | _ :: _, _ :: _, _, _, hl1, hl2, heq => by
      simp only [List.cons_append, List.cons.injEq] at heq
      have ⟨h1, h2⟩ := abw_list_split_delim d (fun hm => hl1 (List.mem_cons_of_mem _ hm))
        (fun hm => hl2 (List.mem_cons_of_mem _ hm)) heq.2
      exact ⟨by rw [heq.1, h1], h2⟩
private theorem abw_drop_not_mem {α : Type} (d : α) :
    ∀ {body tail pre post : List α}, d ∉ body → body ++ tail = pre ++ d :: post →
      ∃ pre', pre = body ++ pre' ∧ tail = pre' ++ d :: post
  | [], _, pre, _, _, heq => ⟨pre, rfl, by simpa using heq⟩
  | _ :: _, _, [], _, hd, heq => by
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      exact absurd heq.1 (fun h => hd (h ▸ List.mem_cons_self))
  | _ :: _, _, _ :: _, _, hd, heq => by
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨pre', hp, ht⟩ := abw_drop_not_mem d (fun hm => hd (List.mem_cons_of_mem _ hm)) heq.2
      exact ⟨pre', by simp [heq.1, hp], ht⟩
private theorem abw_find_block_at_O {α β : Type} (dO dM dC : α) (f1 f2 : β → List α)
    (hf1 : ∀ b, dO ∉ f1 b) (hf2 : ∀ b, dO ∉ f2 b) (hOM : dO ≠ dM) (hOC : dO ≠ dC) :
    ∀ (M : List β) (tail pre post : List α), dO ∉ tail →
      (M.map fun b => abwBlk dO dM dC (f1 b) (f2 b)).flatten ++ tail = pre ++ dO :: post →
      ∃ M1 b M2, M = M1 ++ b :: M2 ∧
        post = f1 b ++ [dM] ++ f2 b ++ [dC] ++ (M2.map fun x => abwBlk dO dM dC (f1 x) (f2 x)).flatten ++ tail
  | [], tail, _, _, htail, heq => by simp at heq; exact absurd (heq ▸ by simp : dO ∈ tail) htail
  | b :: Ms, tail, [], post, _, heq => by
      rw [List.map_cons, List.flatten_cons, show abwBlk dO dM dC (f1 b) (f2 b) = dO :: (f1 b ++ [dM] ++ f2 b ++ [dC])
        by simp [abwBlk, List.append_assoc]] at heq
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      exact ⟨[], b, Ms, rfl, by simpa only [List.append_assoc] using heq.2.symm⟩
  | b :: Ms, tail, x :: pre', post, htail, heq => by
      rw [List.map_cons, List.flatten_cons, show abwBlk dO dM dC (f1 b) (f2 b) = dO :: (f1 b ++ [dM] ++ f2 b ++ [dC])
        by simp [abwBlk, List.append_assoc], List.append_assoc (dO :: (f1 b ++ [dM] ++ f2 b ++ [dC])),
        List.cons_append, List.cons_append] at heq
      have hnb : dO ∉ f1 b ++ [dM] ++ f2 b ++ [dC] := fun hm => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with ((h | rfl) | h) | rfl <;> [exact hf1 b h; exact hOM rfl; exact hf2 b h; exact hOC rfl]
      obtain ⟨pre'', _, htail_eq⟩ := abw_drop_not_mem dO hnb (List.cons.inj heq).2
      obtain ⟨M1, b', M2, hM, hr⟩ :=
        abw_find_block_at_O dO dM dC f1 f2 hf1 hf2 hOM hOC Ms tail pre'' post htail htail_eq
      exact ⟨b :: M1, b', M2, by simp [hM], hr⟩
private theorem abw_find_block_at_M {α β : Type} (dO dM dC : α) (f1 f2 : β → List α)
    (hf1 : ∀ b, dM ∉ f1 b) (hf2 : ∀ b, dM ∉ f2 b) (hMO : dM ≠ dO) (hMC : dM ≠ dC) :
    ∀ (M : List β) (tail pre post : List α), dM ∉ tail →
      (M.map fun b => abwBlk dO dM dC (f1 b) (f2 b)).flatten ++ tail = pre ++ dM :: post →
      ∃ M1 b M2, M = M1 ++ b :: M2 ∧
        pre = (M1.map fun x => abwBlk dO dM dC (f1 x) (f2 x)).flatten ++ [dO] ++ f1 b ∧
        post = f2 b ++ [dC] ++ (M2.map fun x => abwBlk dO dM dC (f1 x) (f2 x)).flatten ++ tail
  | [], tail, _, _, htail, heq => by simp at heq; exact absurd (heq ▸ by simp : dM ∈ tail) htail
  | b :: Ms, tail, pre, post, htail, heq => by
      rw [List.map_cons, List.flatten_cons, show abwBlk dO dM dC (f1 b) (f2 b) = ([dO] ++ f1 b) ++ dM :: (f2 b ++ [dC])
        by simp [abwBlk, List.append_assoc]] at heq
      have hnb1 : dM ∉ [dO] ++ f1 b := fun hm => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | h1; exact hMO rfl; exact hf1 b h1
      let rest := (Ms.map fun x => abwBlk dO dM dC (f1 x) (f2 x)).flatten ++ tail
      have heq' : ([dO] ++ f1 b) ++ (dM :: (f2 b ++ [dC] ++ rest)) = pre ++ dM :: post := by
        simpa only [rest, List.append_assoc, List.cons_append] using heq
      obtain ⟨pre', hpre, htail1⟩ := abw_drop_not_mem dM hnb1 heq'
      cases pre' with
      | nil =>
          simp only [List.nil_append, List.cons.injEq] at htail1
          exact ⟨[], b, Ms, rfl, by simp [hpre], by simpa only [List.append_assoc] using htail1.2.symm⟩
      | cons _ pre'' =>
          simp only [List.cons_append, List.cons.injEq] at htail1
          have hnb2 : dM ∉ f2 b ++ [dC] := fun hm => by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with h2 | rfl; exact hf2 b h2; exact hMC rfl
          obtain ⟨pre''', hpre'', htail2⟩ := abw_drop_not_mem dM hnb2 (by simpa only [List.append_assoc] using htail1.2)
          obtain ⟨M1, b', M2, hM, hp1, hp2⟩ :=
            abw_find_block_at_M dO dM dC f1 f2 hf1 hf2 hMO hMC Ms tail pre''' post htail htail2
          refine ⟨b :: M1, b', M2, by simp [hM], ?_, hp2⟩
          rw [hpre, hpre'', hp1]; simp [abwBlk, htail1.1, List.append_assoc]
private theorem abw_isolate_block_M {n r : ℕ} (dO dM dC : Fin 16)
    (hMO : dM ≠ dO) (hMC : dM ≠ dC) (f1 f2 : (Fin r → Fin n) → List (Fin 16))
    (hf1 : ∀ x, dM ∉ f1 x) (hf2 : ∀ x, dM ∉ f2 x)
    (P1 S1 L R : List (Fin 16)) (M : List (Fin r → Fin n)) (hP1 : dM ∉ P1) (hS1 : dM ∉ S1)
    (heq : P1 ++ (M.map fun x => abwBlk dO dM dC (f1 x) (f2 x)).flatten ++ S1 = L ++ dM :: R) :
    ∃ M1 b M2, M = M1 ++ b :: M2 ∧
      L = P1 ++ (M1.map fun x => abwBlk dO dM dC (f1 x) (f2 x)).flatten ++ [dO] ++ f1 b ∧
      R = f2 b ++ [dC] ++ (M2.map fun x => abwBlk dO dM dC (f1 x) (f2 x)).flatten ++ S1 := by
  obtain ⟨pad, hL, htail⟩ := abw_drop_not_mem dM hP1 (by simpa [List.append_assoc] using heq)
  obtain ⟨M1, b, M2, hM, hpre, hpost⟩ := abw_find_block_at_M dO dM dC f1 f2 hf1 hf2 hMO hMC M S1 pad R hS1 htail
  exact ⟨M1, b, M2, hM, by rw [hL, hpre]; simp [List.append_assoc], by simpa [List.append_assoc] using hpost⟩
private theorem abwEncVert_mem {n : ℕ} (u : Fin n) : ∀ t ∈ abwEncVert n u, t = 0 ∨ t = 1 := fun t ht => by
  simp only [abwEncVert, List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩ <;> simp
private theorem abwEncVert_length {n : ℕ} (u : Fin n) : (abwEncVert n u).length = n + 2 := by
  have := u.isLt; simp only [abwEncVert, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega
private theorem abwEncVert_inj {n : ℕ} {u v : Fin n} (h : abwEncVert n u = abwEncVert n v) : u = v := by
  dsimp only [abwEncVert] at h; simp only [List.append_assoc, List.cons_append, List.nil_append] at h
  have h1 := abw_list_split_delim (1 : Fin 16) (fun hm => by simp at hm) (fun hm => by simp at hm) h
  have hlen := congrArg List.length h1.1; simp at hlen; exact Fin.ext hlen
private theorem abwTupleVert_inj {n r : ℕ} {t1 t2 : Fin r → Fin n}
    (h : abwTupleVert n r t1 = abwTupleVert n r t2) : t1 = t2 := by
  have gen : ∀ L : List (Fin r), (L.map fun i => abwEncVert n (t1 i)).flatten =
      (L.map fun i => abwEncVert n (t2 i)).flatten → ∀ i ∈ L, t1 i = t2 i := fun L => by
    induction L with
    | nil => intro _ _ hi; simp at hi
    | cons a L ih =>
        intro hl i hi; simp only [List.map_cons, List.flatten_cons] at hl
        have hsp := List.append_inj hl (by rw [abwEncVert_length, abwEncVert_length])
        rcases List.mem_cons.mp hi with rfl | hi'; exact abwEncVert_inj hsp.1; exact ih hsp.2 i hi'
  funext i; exact gen (List.finRange r) h i (List.mem_finRange i)
private theorem abwEncCNRow_length {n : ℕ} (G : Fin n → Fin n → Bool) (v : Fin n) :
    (abwEncCNRow n G v).length = n := by simp [abwEncCNRow]
private theorem abwEncCNRow_toks {n : ℕ} (G : Fin n → Fin n → Bool) (v : Fin n) :
    ∀ t ∈ abwEncCNRow n G v, t = 0 ∨ t = 2 := fun t ht => by
  simp only [abwEncCNRow, List.mem_map, List.mem_finRange, true_and] at ht
  rcases ht with ⟨w, rfl⟩; cases G v w <;> simp
private theorem abwTupleVert_toks {n r : ℕ} (t : Fin r → Fin n) : ∀ x ∈ abwTupleVert n r t, x = 0 ∨ x = 1 :=
  fun x hx => by
    simp only [abwTupleVert, List.mem_flatten, List.mem_map, List.mem_finRange, true_and] at hx
    rcases hx with ⟨_, ⟨i, rfl⟩, hmem⟩; exact abwEncVert_mem (t i) x hmem
private theorem abwTupleVertRep_toks {n r : ℕ} (t : Fin r → Fin n) : ∀ x ∈ abwTupleVertRep n r t, x = 0 ∨ x = 1 :=
  fun x hx => by
    simp only [abwTupleVertRep, List.mem_flatten, List.mem_map] at hx
    rcases hx with ⟨_, ⟨u, _, rfl⟩, hmem⟩; exact abwEncVert_mem u x hmem
private theorem abwTupleCN_toks {n r : ℕ} (G : Fin n → Fin n → Bool) (t : Fin r → Fin n) :
    ∀ x ∈ abwTupleCN n r G t, x = 0 ∨ x = 2 ∨ x = 3 := fun x hx => by
  simp only [abwTupleCN, List.mem_reverse, List.mem_flatten, List.mem_map] at hx
  rcases hx with ⟨_, ⟨v, _, rfl⟩, hmem⟩
  simp only [abwEncCNOne, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with (rfl | hrow) | rfl
  · exact Or.inr (Or.inr rfl)
  · rcases abwEncCNRow_toks G v x hrow with rfl | rfl <;> simp
  · exact Or.inr (Or.inr rfl)
private theorem abw_seg_toks {β : Type} (dO dM dC : Fin 16) (f1 f2 : β → List (Fin 16))
    (hf1 : ∀ b t, t ∈ f1 b → t.val ≤ 3) (hf2 : ∀ b t, t ∈ f2 b → t.val ≤ 3) (M : List β) :
    ∀ t ∈ (M.map fun b => abwBlk dO dM dC (f1 b) (f2 b)).flatten, t.val ≤ 3 ∨ t = dO ∨ t = dM ∨ t = dC :=
  fun t ht => by
    simp only [List.mem_flatten, List.mem_map] at ht; rcases ht with ⟨_, ⟨b, _, rfl⟩, hm⟩
    simp only [abwBlk, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with (((rfl | h1) | rfl) | h2) | rfl <;>
      [exact Or.inr (Or.inl rfl); exact Or.inl (hf1 b t h1); exact Or.inr (Or.inr (Or.inl rfl));
       exact Or.inl (hf2 b t h2); exact Or.inr (Or.inr (Or.inr rfl))]
private theorem abwTupleVert_toks3 {n r : ℕ} (t : Fin r → Fin n) : ∀ x ∈ abwTupleVert n r t, x.val ≤ 3 :=
  fun x hx => by rcases abwTupleVert_toks t x hx with rfl | rfl <;> decide
private theorem abwTupleVertRep_toks3 {n r : ℕ} (t : Fin r → Fin n) : ∀ x ∈ abwTupleVertRep n r t, x.val ≤ 3 :=
  fun x hx => by rcases abwTupleVertRep_toks t x hx with rfl | rfl <;> decide
private theorem abwTupleCN_toks3 {n r : ℕ} (G : Fin n → Fin n → Bool) (t : Fin r → Fin n) :
    ∀ x ∈ abwTupleCN n r G t, x.val ≤ 3 := fun x hx => by
  rcases abwTupleCN_toks G t x hx with rfl | rfl | rfl <;> decide
private theorem abwSegAL_toks {n r : ℕ} (L : List (Fin r → Fin n)) :
    ∀ t ∈ (L.map fun x => abwBlk 4 5 6 (abwTupleVert n r x) (abwTupleVertRep n r x)).flatten,
      t.val ≤ 6 := fun t ht => by
  rcases abw_seg_toks 4 5 6 _ _ abwTupleVert_toks3 abwTupleVertRep_toks3 L t ht with h | rfl | rfl | rfl <;>
    first | exact Nat.le_trans h (by decide) | decide
private theorem abwSegB_toks {n r : ℕ} (G : Fin n → Fin n → Bool) (L : List (Fin r → Fin n)) :
    ∀ t ∈ (L.map fun x => abwBlk 7 8 9 (abwTupleCN n r G x) (abwTupleVertRep n r x)).flatten,
      t.val ≤ 3 ∨ (7 ≤ t.val ∧ t.val ≤ 9) := fun t ht => by
  rcases abw_seg_toks 7 8 9 _ _ (abwTupleCN_toks3 G) abwTupleVertRep_toks3 L t ht with h | rfl | rfl | rfl <;>
    first | exact Or.inl h | decide
private theorem abwSegC_toks {n r : ℕ} (G : Fin n → Fin n → Bool) (L : List (Fin r → Fin n)) :
    ∀ t ∈ (L.map fun x => abwBlk 10 11 12 (abwTupleCN n r G x) (abwTupleVertRep n r x)).flatten,
      t.val ≤ 3 ∨ (10 ≤ t.val ∧ t.val ≤ 12) := fun t ht => by
  rcases abw_seg_toks 10 11 12 _ _ (abwTupleCN_toks3 G) abwTupleVertRep_toks3 L t ht with h | rfl | rfl | rfl <;>
    first | exact Or.inl h | decide
private theorem abwSegAR_toks {n r : ℕ} (G : Fin n → Fin n → Bool) (L : List (Fin r → Fin n)) :
    ∀ t ∈ (L.map fun x => abwBlk 13 14 15 (abwTupleCN n r G x) (abwTupleVert n r x).reverse).flatten,
      t.val ≤ 3 ∨ 13 ≤ t.val := fun t ht => by
  rcases abw_seg_toks 13 14 15 _ _ (abwTupleCN_toks3 G)
    (fun x z hz => abwTupleVert_toks3 x z (List.mem_reverse.mp hz)) L t ht with h | rfl | rfl | rfl <;>
    first | exact Or.inl h | decide
private theorem abwPair_props {n : ℕ} (r : ℕ) (a b : Fin r → Fin n) :
    let va := abwPairVertList r a; let vb := abwPairCNList r b
    va.length = r * r ∧ vb.length = r * r ∧
    (∀ p (hp1 : p < va.length) (hp2 : p < vb.length) (hpr : p / r < r) (hmr : p % r < r),
      va[p]'hp1 = a ⟨p % r, hmr⟩ ∧ vb[p]'hp2 = b ⟨p / r, hpr⟩) := by
  have hgen : ∀ L : List (Fin r),
      let vL := (L.map fun _ => (List.finRange r).map a).flatten
      let cL := (L.map fun j => (List.finRange r).map fun _ => b j).flatten
      vL.length = L.length * r ∧ cL.length = L.length * r ∧
      (∀ p (hp1 : p < vL.length) (hp2 : p < cL.length) (hpr : p / r < L.length) (hmr : p % r < r),
        vL[p]'hp1 = a ⟨p % r, hmr⟩ ∧ cL[p]'hp2 = b (L[p / r]'hpr)) := fun L => by
    induction L with
    | nil => refine ⟨by simp, by simp, fun p hp1 _ _ _ => by simp at hp1⟩
    | cons x L ih =>
        have hA : ((List.finRange r).map a).length = r := by simp
        have hB : ((List.finRange r).map fun _ => b x).length = r := by simp
        refine ⟨by simp only [List.map_cons, List.flatten_cons, List.length_append, hA, ih.1,
            List.length_cons, Nat.succ_mul]; omega,
          by simp only [List.map_cons, List.flatten_cons, List.length_append, hB, ih.2.1,
            List.length_cons, Nat.succ_mul]; omega,
          fun p hp1 hp2 hpr hmr => ?_⟩
        by_cases hlt : p < r
        · simp only [List.map_cons, List.flatten_cons,
            List.getElem_append_left (by omega : p < ((List.finRange r).map a).length),
            List.getElem_append_left (by omega : p < ((List.finRange r).map fun _ => b x).length),
            List.getElem_map, List.getElem_finRange]
          exact ⟨congrArg a (Fin.ext (by simp [Nat.mod_eq_of_lt hlt])), congrArg b (by simp [Nat.div_eq_of_lt hlt])⟩
        · have hrp : r ≤ p := Nat.le_of_not_lt hlt; have hr0 : 0 < r := by omega
          have hdiv : p / r = (p - r) / r + 1 := by rw [Nat.div_eq_sub_div hr0]; simp [hrp]
          have hmod : p % r = (p - r) % r := Nat.mod_eq_sub_mod hrp
          have ih' := ih.2.2 (p - r)
            (by simp only [List.map_cons, List.flatten_cons, List.length_append, hA] at hp1; omega)
            (by simp only [List.map_cons, List.flatten_cons, List.length_append, hB] at hp2; omega)
            (by simp only [List.length_cons, hdiv] at hpr; omega) (by rw [← hmod]; exact hmr)
          simp only [List.map_cons, List.flatten_cons,
            List.getElem_append_right (by omega : ((List.finRange r).map a).length ≤ p),
            List.getElem_append_right (by omega : ((List.finRange r).map fun _ => b x).length ≤ p), hA, hB]
          exact ⟨ih'.1.trans (congrArg a (Fin.ext (by simp [hmod]))), ih'.2.trans (congrArg b (by simp [hdiv]))⟩
  have hfr := hgen (List.finRange r); have hlfr : (List.finRange r).length = r := List.length_finRange
  refine ⟨by rw [abwPairVertList, hfr.1, hlfr], by rw [abwPairCNList, hfr.2.1, hlfr], fun p hp1 hp2 hpr hmr => ?_⟩
  have res := hfr.2.2 p hp1 hp2 (by rw [hlfr]; exact hpr) hmr; exact ⟨res.1, res.2.trans (by simp)⟩
private theorem abw_epPostO_complete (k : Fin 3) (mid : List (Fin 16))
    (hmid : Derives abwGrammar (epCtr k) mid ∨ Derives abwGrammar (epBase k) mid) :
    ∀ R : List (Fin 16), (∀ x ∈ R, x = 0 ∨ x = 2) →
      Derives abwGrammar (fin69 (30 + 9 * k.val + 5)) (List.replicate (R.length + 1) 0 ++ mid ++ [3] ++ R) := by
  intro R hR; have h0 := abwT_term 0; have h2 := abwT_term 2; have h3 := abwT_term 3
  induction R using List.reverseRecOn with
  | nil =>
      rw [show List.replicate (([] : List (Fin 16)).length + 1) 0 ++ mid ++ [3] ++ [] = [0] ++ (mid ++ [3]) by
        simp [List.replicate_one]]
      rcases hmid with hc | hb
      · exact .bin (C := fin69 (30 + 9 * k.val + 7)) (by fin_cases k <;> decide) h0
          (.bin (by fin_cases k <;> decide) hc h3)
      · exact .bin (C := fin69 (30 + 9 * k.val + 8)) (by fin_cases k <;> decide) h0
          (.bin (by fin_cases k <;> decide) hb h3)
  | append_singleton R x ih =>
      have ih' := ih fun z hz => hR z (List.mem_append.mpr (Or.inl hz))
      rw [show List.replicate ((R ++ [x]).length + 1) 0 ++ mid ++ [3] ++ (R ++ [x]) =
          [0] ++ ((List.replicate (R.length + 1) 0 ++ mid ++ [3] ++ R) ++ [x]) by
        simp [List.replicate_succ, List.append_assoc]]
      rcases hR x (by simp) with rfl | rfl
      · exact .bin (C := fin69 (30 + 9 * k.val + 6)) (by fin_cases k <;> decide) h0
          (.bin (by fin_cases k <;> decide) ih' h0)
      · exact .bin (C := fin69 (30 + 9 * k.val + 6)) (by fin_cases k <;> decide) h0
          (.bin (by fin_cases k <;> decide) ih' h2)
private theorem abw_epPreO_complete (k : Fin 3) (wpost : List (Fin 16))
    (hw : Derives abwGrammar (fin69 (30 + 9 * k.val + 5)) wpost) :
    ∀ R : List (Fin 16), (∀ x ∈ R, x = 0 ∨ x = 2) →
      Derives abwGrammar (fin69 (30 + 9 * k.val + 2)) (List.replicate R.length 0 ++ [1] ++ wpost ++ [2] ++ R) := by
  intro R hR; have h0 := abwT_term 0; have h1 := abwT_term 1; have h2 := abwT_term 2
  induction R using List.reverseRecOn with
  | nil =>
      rw [show List.replicate ([] : List (Fin 16)).length 0 ++ [1] ++ wpost ++ [2] ++ [] = [1] ++ (wpost ++ [2])
        by simp]
      exact .bin (C := fin69 (30 + 9 * k.val + 4)) (by fin_cases k <;> decide) h1
        (.bin (by fin_cases k <;> decide) hw h2)
  | append_singleton R x ih =>
      have ih' := ih fun z hz => hR z (List.mem_append.mpr (Or.inl hz))
      rw [show List.replicate (R ++ [x]).length 0 ++ [1] ++ wpost ++ [2] ++ (R ++ [x]) =
          [0] ++ ((List.replicate R.length 0 ++ [1] ++ wpost ++ [2] ++ R) ++ [x]) by
        simp [List.replicate_succ, List.append_assoc]]
      rcases hR x (by simp) with rfl | rfl
      · exact .bin (C := fin69 (30 + 9 * k.val + 3)) (by fin_cases k <;> decide) h0
          (.bin (by fin_cases k <;> decide) ih' h0)
      · exact .bin (C := fin69 (30 + 9 * k.val + 3)) (by fin_cases k <;> decide) h0
          (.bin (by fin_cases k <;> decide) ih' h2)
private theorem abw_ep_complete (k : Fin 3) {n : ℕ} (G : Fin n → Fin n → Bool) (u v : Fin n)
    (hG : G v u = true) (mid : List (Fin 16))
    (hmid : Derives abwGrammar (epCtr k) mid ∨ Derives abwGrammar (epBase k) mid) :
    Derives abwGrammar (epBase k) (abwEncVert n u ++ mid ++ (abwEncCNOne n G v).reverse) := by
  set row := abwEncCNRow n G v
  have hu_lt : u.val < row.length := by rw [abwEncCNRow_length]; exact u.isLt
  let pre := row.take u.val; let suf := row.drop (u.val + 1)
  have hrow_split : row = pre ++ [2] ++ suf := by
    have h1 := List.take_append_drop u.val row
    rw [List.drop_eq_getElem_cons hu_lt, show row[u.val]'hu_lt = 2 by simp [row, abwEncCNRow, hG]] at h1
    simpa [pre, suf, List.append_assoc] using h1.symm
  have hpre_len : pre.length = u.val := by dsimp [pre]; rw [List.length_take_of_le (by rw [abwEncCNRow_length]; omega)]
  have hsuf_len : suf.length + 1 = n - u.val := by dsimp [suf]; rw [List.length_drop, abwEncCNRow_length]; omega
  have hpost := abw_epPostO_complete k mid hmid suf.reverse
    fun x hx => abwEncCNRow_toks G v x (List.mem_of_mem_drop (List.mem_reverse.mp hx))
  have hpre := abw_epPreO_complete k _ hpost pre.reverse
    fun x hx => abwEncCNRow_toks G v x (List.mem_of_mem_take (List.mem_reverse.mp hx))
  change Derives abwGrammar (fin69 (30 + 9 * k.val + 0)) _
  have htot := Derives.bin (A := fin69 (30 + 9 * k.val + 0)) (B := 1) (C := fin69 (30 + 9 * k.val + 1))
    (by fin_cases k <;> decide) (abwT_term 0)
    (.bin (B := fin69 (30 + 9 * k.val + 2)) (C := 4) (by fin_cases k <;> decide) hpre (abwT_term 3))
  have hl_eq : [0] ++ ((List.replicate pre.reverse.length 0 ++ [1] ++ (List.replicate (suf.reverse.length + 1) 0 ++
      mid ++ [3] ++ suf.reverse) ++ [2] ++ pre.reverse) ++ [3]) =
      abwEncVert n u ++ mid ++ (abwEncCNOne n G v).reverse := by
    rw [abwEncVert, abwEncCNOne, show abwEncCNRow n G v = row from rfl, hrow_split, List.length_reverse,
      List.length_reverse, hpre_len, hsuf_len, List.replicate_succ]
    simp only [List.cons_append, List.nil_append, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.append_assoc]
  rwa [hl_eq] at htot
private theorem abw_ep_list_complete (k : Fin 3) {n : ℕ} (G : Fin n → Fin n → Bool)
    (mid : List (Fin 16)) (hmid : Derives abwGrammar (epCtr k) mid) :
    ∀ (vs ws : List (Fin n)), vs ≠ [] → vs.length = ws.length →
      (∀ p (hp1 : p < vs.length) (hp2 : p < ws.length), G (ws[p]'hp2) (vs[p]'hp1) = true) →
      Derives abwGrammar (epBase k)
        ((vs.map (abwEncVert n)).flatten ++ mid ++ ((ws.map (abwEncCNOne n G)).flatten).reverse)
  | [], _, hne, _, _ => absurd rfl hne
  | v :: vs', ws, _, hlen, hG => by cases ws with
      | nil => simp at hlen
      | cons w ws' => cases vs' with
          | nil =>
              have hws0 : ws' = [] := by simpa using hlen
              subst hws0; simpa using abw_ep_complete k G v w (hG 0 (by simp) (by simp)) mid (Or.inl hmid)
          | cons v' vs'' =>
              have hih := abw_ep_list_complete k G mid hmid (v' :: vs'') ws' (List.cons_ne_nil _ _)
                (by simp at hlen ⊢; exact hlen)
                fun p hp1 hp2 => hG (p + 1) (Nat.succ_lt_succ hp1) (Nat.succ_lt_succ hp2)
              simpa [List.map_cons, List.flatten_cons, List.reverse_append, List.append_assoc] using
                abw_ep_complete k G v w (hG 0 (by simp) (by simp)) _ (Or.inr hih)
private theorem abw_matchA_body_complete :
    ∀ (L mid : List (Fin 16)), L ≠ [] → (∀ t ∈ L, t = 0 ∨ t = 1) → Derives abwGrammar 62 mid →
      Derives abwGrammar 63 (L ++ mid ++ L.reverse)
  | [], _, hne, _, _ => absurd rfl hne
  | a :: xs, mid, _, h01, hmid => by
      have ha : a = 0 ∨ a = 1 := h01 a List.mem_cons_self
      have h0 := abwT_term 0; have h1 := abwT_term 1
      cases xs with
      | nil =>
          rcases ha with rfl | rfl
          · rw [show [0] ++ mid ++ ([0] : List (Fin 16)).reverse = [0] ++ (mid ++ [0]) by simp]
            exact .bin (B := 1) (C := 64) (by decide) h0 (.bin (B := 62) (C := 1) (by decide) hmid h0)
          · rw [show [1] ++ mid ++ ([1] : List (Fin 16)).reverse = [1] ++ (mid ++ [1]) by simp]
            exact .bin (B := 2) (C := 65) (by decide) h1 (.bin (B := 62) (C := 2) (by decide) hmid h1)
      | cons y ys =>
          have hih := abw_matchA_body_complete (y :: ys) mid (List.cons_ne_nil _ _)
            (fun t ht => h01 t (List.mem_cons_of_mem _ ht)) hmid
          rcases ha with rfl | rfl
          · rw [show (0 :: y :: ys) ++ mid ++ (0 :: y :: ys).reverse =
                [0] ++ (((y :: ys) ++ mid ++ (y :: ys).reverse) ++ [0]) by simp [List.append_assoc]]
            exact .bin (B := 1) (C := 64) (by decide) h0 (.bin (B := 63) (C := 1) (by decide) hih h0)
          · rw [show (1 :: y :: ys) ++ mid ++ (1 :: y :: ys).reverse =
                [1] ++ (((y :: ys) ++ mid ++ (y :: ys).reverse) ++ [1]) by simp [List.append_assoc]]
            exact .bin (B := 2) (C := 65) (by decide) h1 (.bin (B := 63) (C := 2) (by decide) hih h1)
private theorem abw_word_complete {n r : ℕ} (_hn : 1 ≤ n) (hr : 1 ≤ r) (G : Fin n → Fin n → Bool)
    (hG : ∀ u v : Fin n, G u v = G v u) (A B C : List (Fin r → Fin n))
    (hClq : HasTripartiteRClique n r G A B C) : Accepts abwGrammar (abwWord n r G A B C) := by
  rcases hClq with ⟨a, ha, b, hb, c, hc, hed⟩
  obtain ⟨A1, A2, hA⟩ := List.append_of_mem ha; obtain ⟨B1, B2, hB⟩ := List.append_of_mem hb
  obtain ⟨C1, C2, hC⟩ := List.append_of_mem hc
  have hAr : A.reverse = A2.reverse ++ a :: A1.reverse := by rw [hA]; simp [List.reverse_append]
  let leftD (S R : Fin 69) (d : Fin 16) (hT : abwGrammar.terminal S d = true)
      (hB : abwGrammar.binary S (fin69 (d.val + 1)) R = true) (w : List (Fin 16))
      (hw : w ≠ [] → Derives abwGrammar R w) : Derives abwGrammar S ([d] ++ w) := by
    cases w with | nil => exact .term hT | cons x xs => exact .bin hB (abwT_term d) (hw (List.cons_ne_nil x xs))
  let rightD (S L : Fin 69) (d : Fin 16) (hT : abwGrammar.terminal S d = true)
      (hB : abwGrammar.binary S L (fin69 (d.val + 1)) = true) (w : List (Fin 16))
      (hw : w ≠ [] → Derives abwGrammar L w) : Derives abwGrammar S (w ++ [d]) := by
    cases w with | nil => exact .term hT | cons x xs => exact .bin hB (hw (List.cons_ne_nil x xs)) (abwT_term d)
  let sk17 : ∀ {w : List (Fin 16)}, (∀ t ∈ w, t.val ≤ 6) → w ≠ [] → Derives abwGrammar 17 w := fun ht h =>
    abw_skip_complete 17 (fun s => decide (s.val ≤ 6)) (by decide) (by decide) h fun t m => decide_eq_true (ht t m)
  let sk18 : ∀ {w : List (Fin 16)}, (∀ t ∈ w, t.val ≤ 3 ∨ (7 ≤ t.val ∧ t.val ≤ 9)) →
      w ≠ [] → Derives abwGrammar 18 w := fun ht h =>
    abw_skip_complete 18 (fun s => decide (s.val ≤ 3 ∨ (7 ≤ s.val ∧ s.val ≤ 9))) (by decide) (by decide) h
      fun t m => decide_eq_true (ht t m)
  let sk19 : ∀ {w : List (Fin 16)}, (∀ t ∈ w, t.val ≤ 3 ∨ (10 ≤ t.val ∧ t.val ≤ 12)) →
      w ≠ [] → Derives abwGrammar 19 w := fun ht h =>
    abw_skip_complete 19 (fun s => decide (s.val ≤ 3 ∨ (10 ≤ s.val ∧ s.val ≤ 12))) (by decide) (by decide) h
      fun t m => decide_eq_true (ht t m)
  let sk20 : ∀ {w : List (Fin 16)}, (∀ t ∈ w, t.val ≤ 3 ∨ 13 ≤ t.val) →
      w ≠ [] → Derives abwGrammar 20 w := fun ht h =>
    abw_skip_complete 20 (fun s => decide (s.val ≤ 3 ∨ 13 ≤ s.val)) (by decide) (by decide) h
      fun t m => decide_eq_true (ht t m)
  have d21 := leftD 21 17 6 (by decide) (by decide) _ (sk17 (abwSegAL_toks A2))
  have d22 := rightD 22 18 7 (by decide) (by decide) _ (sk18 (abwSegB_toks G B1))
  have d23 := leftD 23 18 9 (by decide) (by decide) _ (sk18 (abwSegB_toks G B2))
  have d24 := rightD 24 19 10 (by decide) (by decide) _ (sk19 (abwSegC_toks G C1))
  have d25 := leftD 25 19 12 (by decide) (by decide) _ (sk19 (abwSegC_toks G C2))
  have d26 := rightD 26 20 13 (by decide) (by decide) _ (sk20 (abwSegAR_toks G A2.reverse))
  have d66 := rightD 66 17 4 (by decide) (by decide) _ (sk17 (abwSegAL_toks A1))
  have d67 := leftD 67 20 15 (by decide) (by decide) _ (sk20 (abwSegAR_toks G A1.reverse))
  have mkEP : ∀ (k : Fin 3) (mid : List (Fin 16)), Derives abwGrammar (epCtr k) mid →
      ∀ (x y : Fin r → Fin n), (∀ i j : Fin r, G (x i) (y j) = true) →
      Derives abwGrammar (epBase k) (abwTupleVertRep n r x ++ mid ++ abwTupleCN n r G y) :=
    fun k mid hmid x y hxy => by
      have hl := abwPair_props r x y; dsimp only [abwTupleVertRep, abwTupleCN]
      refine abw_ep_list_complete k G mid hmid (abwPairVertList r x) (abwPairCNList r y)
        (fun he => by have := congrArg List.length he; rw [hl.1] at this; simp at this; omega)
        (by rw [hl.1, hl.2.1]) fun p hp1 hp2 => by
          have ⟨h1, h2⟩ := hl.2.2 p hp1 hp2 (Nat.div_lt_of_lt_mul (by rw [← hl.1]; exact hp1)) (Nat.mod_lt _ hr)
          rw [h1, h2, hG]; exact hxy _ _
  have ep0 := mkEP 0 _ (.bin (by decide) d21 d22) a b (fun i j => (hed i j ⟨0, hr⟩).1)
  have ep1 := mkEP 1 _ (.bin (by decide) d23 d24) b c (fun j k => (hed ⟨0, hr⟩ j k).2.1)
  have ep2 := mkEP 2 _ (.bin (by decide) d25 d26) c a (fun k i => (hed i ⟨0, hr⟩ k).2.2)
  have d62 : Derives abwGrammar 62 _ := .bin (B := 6) (C := 61) (by decide) (abwT_term 5)
    (.bin (B := 60) (C := 15) (by decide) (.bin (B := 30) (C := 59) (by decide) ep0
      (.bin (B := 57) (C := 58) (by decide) (.bin (B := 9) (C := 39) (by decide) (abwT_term 8) ep1)
        (.bin (B := 12) (C := 48) (by decide) (abwT_term 11) ep2))) (abwT_term 14))
  have ha_ne : abwTupleVert n r a ≠ [] := fun he => by
    have hl : (abwTupleVert n r a).length = r * (n + 2) := by
      simp only [abwTupleVert, List.length_flatten, List.map_map, Function.comp_def]
      rw [list_sum_map_const_fn _ _ (n + 2) (fun i _ => abwEncVert_length _), List.length_finRange]
    have : 0 < r * (n + 2) := Nat.mul_pos hr (by omega); rw [he, List.length_nil] at hl; omega
  have d0 : Derives abwGrammar 0 _ := .bin (B := 66) (C := 68) (by decide) d66
    (.bin (B := 63) (C := 67) (by decide) (abw_matchA_body_complete _ _ ha_ne (abwTupleVert_toks a) d62) d67)
  dsimp only [Accepts]; rw [show abwGrammar.start = 0 from rfl]; dsimp only [abwWord]; rw [hAr, hA, hB, hC]
  simpa only [abwBlk, List.map_append, List.flatten_append, List.map_cons, List.flatten_cons, List.append_assoc]
    using d0
private theorem abw_ep_list_sound {n : ℕ} (G : Fin n → Fin n → Bool) (k : Fin 3) :
    ∀ (vs ws : List (Fin n)) (mid : List (Fin 16)), vs.length = ws.length →
      Derives abwGrammar (epBase k)
        ((vs.map (abwEncVert n)).flatten ++ mid ++ ((ws.map (abwEncCNOne n G)).flatten).reverse) →
      ∀ p (hp1 : p < vs.length) (hp2 : p < ws.length), G (ws[p]'hp2) (vs[p]'hp1) = true
  | [], _, _, _, _, _, hp1, _ => by simp at hp1
  | v :: vs', ws, mid, hlen, h, p, hp1, hp2 => by
      cases ws with
      | nil => simp at hlen
      | cons w ws' =>
          obtain ⟨u, m, R2, R1, mid', heq, hR1l, hR2l, hR1, hR2, hmid'⟩ := abw_ep_inv k h
          set midAll := (vs'.map (abwEncVert n)).flatten ++ mid ++ ((ws'.map (abwEncCNOne n G)).flatten).reverse
          have hw_eq : ((v :: vs').map (abwEncVert n)).flatten ++ mid ++
              (((w :: ws').map (abwEncCNOne n G)).flatten).reverse =
              abwEncVert n v ++ midAll ++ (abwEncCNOne n G w).reverse := by
            simp [midAll, List.map_cons, List.flatten_cons, List.reverse_append, List.append_assoc]
          rw [hw_eq] at heq
          have hsp1 := abw_list_split_delim (1 : Fin 16)
            (l1 := List.replicate (u + 1) 0) (l2 := List.replicate (v.val + 1) 0)
            (fun hm => by simp only [List.mem_replicate] at hm; exact absurd hm.2 (by decide))
            (fun hm => by simp only [List.mem_replicate] at hm; exact absurd hm.2 (by decide)) (by
            simpa only [abwEncVert, abwEncCNOne, List.reverse_append, List.reverse_cons, List.reverse_nil,
              List.nil_append, List.append_assoc, List.cons_append] using heq.symm)
          have hu_eq : u = v.val := by have := congrArg List.length hsp1.1; simp at this; omega
          have hrev := congrArg List.reverse hsp1.2
          simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.cons_append, List.reverse_reverse, List.append_assoc] at hrev
          have hR12_no3 : (3 : Fin 16) ∉ R1.reverse ++ [2] ++ R2.reverse := fun hm => by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_reverse] at hm
            rcases hm with (h1 | h2) | h3
            · rcases hR1 _ h1 with h | h <;> exact absurd h (by decide)
            · exact absurd h2 (by decide)
            · rcases hR2 _ h3 with h | h <;> exact absurd h (by decide)
          have hrow_no3 : (3 : Fin 16) ∉ abwEncCNRow n G w := fun hm => by
            rcases abwEncCNRow_toks G w 3 hm with h | h <;> exact absurd h (by decide)
          have hsp3 := abw_list_split_delim (3 : Fin 16) hR12_no3 hrow_no3
            (by simpa [List.append_assoc] using (List.cons.inj hrev).2)
          have hm_eq : m + 1 = n - v.val := by
            have hl := congrArg List.length hsp3.1
            simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil,
              abwEncCNRow_length, hR1l, hR2l, hu_eq] at hl; have := v.isLt; omega
          have hGwv : G w v = true := by
            let lhsL := R1.reverse ++ [2] ++ R2.reverse; let rhsR := abwEncCNRow n G w
            have hg := congrArg (fun l : List (Fin 16) => l[v.val]?) hsp3.1
            have hL : lhsL[v.val]? = some 2 := by
              dsimp [lhsL]
              rw [List.append_assoc, List.getElem?_append_right (by simp [hR1l, hu_eq])]; simp [hR1l, hu_eq]
            have hR : rhsR[v.val]? = some (if G w v then 2 else 0) := by simp [rhsR, abwEncCNRow, v.isLt]
            change lhsL[v.val]? = rhsR[v.val]? at hg; rw [hL, hR] at hg; cases hgf : G w v <;> simp_all
          cases p with
          | zero => exact hGwv
          | succ p' =>
              have hmid_eq : mid' = midAll := List.reverse_inj.mp (List.append_cancel_right (hm_eq ▸ hsp3.2))
              rcases hmid' with hc | hb
              · exfalso; obtain ⟨g, hg⟩ := abw_midCenter_inv k hc; cases hvs : vs' with
                | nil => rw [hvs] at hp1; simp at hp1
                | cons v' vs'' =>
                    have h0 : midAll.head? = some 0 := by
                      dsimp only [midAll]; rw [hvs, List.map_cons, List.flatten_cons, abwEncVert]
                      simp [List.replicate_succ]
                    rw [← hmid_eq, hg] at h0; simp only [List.cons_append, List.head?_cons, Option.some.injEq] at h0
                    fin_cases k <;> simp [midD0] at h0
              · exact abw_ep_list_sound G k vs' ws' mid (by simp at hlen; omega)
                  (by rw [hmid_eq] at hb; exact hb) p' (Nat.lt_of_succ_lt_succ hp1) (Nat.lt_of_succ_lt_succ hp2)
private theorem abw_word_sound {n r : ℕ} (hr : 1 ≤ r) (G : Fin n → Fin n → Bool)
    (hG : ∀ u v : Fin n, G u v = G v u) (A B C : List (Fin r → Fin n))
    (hAcc : Accepts abwGrammar (abwWord n r G A B C)) : HasTripartiteRClique n r G A B C := by
  dsimp only [Accepts] at hAcc; generalize hwAll : abwWord n r G A B C = wAll at hAcc
  obtain ⟨_, _, h66, h68, rfl⟩ := abw_bin1 (B := 66) (C := 68) rfl rfl hAcc
  obtain ⟨pAL, rfl, _⟩ := abw_outerL_inv h66; obtain ⟨_, _, h63, h67, rfl⟩ := abw_bin1 (B := 63) (C := 67) rfl rfl h68
  obtain ⟨sAR, rfl, _⟩ := abw_outerRC_inv h67; obtain ⟨L, _, rfl, _, hL01, h62⟩ := abw_matchA_body_inv _ _ le_rfl h63
  obtain ⟨_, _, h5, h61, rfl⟩ := abw_bin1 (B := 6) (C := 61) rfl rfl h62; obtain rfl := abwT_val_eq (t := 5) rfl h5
  obtain ⟨_, _, h60, h14, rfl⟩ := abw_bin1 (B := 60) (C := 15) rfl rfl h61; obtain rfl := abwT_val_eq (t := 14) rfl h14
  obtain ⟨w30, _, h30, h59, rfl⟩ := abw_bin1 (B := 30) (C := 59) rfl rfl h60
  obtain ⟨_, _, h57, h58, rfl⟩ := abw_bin1 (B := 57) (C := 58) rfl rfl h59
  obtain ⟨_, w39, h8, h39, rfl⟩ := abw_bin1 (B := 9) (C := 39) rfl rfl h57; obtain rfl := abwT_val_eq (t := 8) rfl h8
  obtain ⟨_, w48, h11, h48, rfl⟩ := abw_bin1 (B := 12) (C := 48) rfl rfl h58
  obtain rfl := abwT_val_eq (t := 11) rfl h11
  set segAL := (A.map fun x => abwBlk 4 5 6 (abwTupleVert n r x) (abwTupleVertRep n r x)).flatten
  set segB := (B.map fun x => abwBlk 7 8 9 (abwTupleCN n r G x) (abwTupleVertRep n r x)).flatten
  set segC := (C.map fun x => abwBlk 10 11 12 (abwTupleCN n r G x) (abwTupleVertRep n r x)).flatten
  set segAR := (A.reverse.map fun x => abwBlk 13 14 15 (abwTupleCN n r G x) (abwTupleVert n r x).reverse).flatten
  have hno4_tail : (4 : Fin 16) ∉ segB ++ segC ++ segAR := fun hm => by
    simp only [List.mem_append] at hm; rcases hm with (h | h) | h
    · rcases abwSegB_toks G B 4 h with h' | ⟨h', _⟩ <;> omega
    · rcases abwSegC_toks G C 4 h with h' | ⟨h', _⟩ <;> omega
    · rcases abwSegAR_toks G A.reverse 4 h with h' | h' <;> omega
  have hA_find : segAL ++ (segB ++ segC ++ segAR) = pAL ++ 4 :: (L ++ [5] ++
      (w30 ++ [8] ++ w39 ++ [11] ++ w48) ++ [14] ++ L.reverse ++ [15] ++ sAR) := by
    simpa only [abwWord, segAL, segB, segC, segAR, List.append_assoc, List.cons_append, List.nil_append] using hwAll
  obtain ⟨_, a, A2, hAs, hrA⟩ := abw_find_block_at_O 4 5 6 (abwTupleVert n r) (abwTupleVertRep n r)
    (fun x hm => by have := abwTupleVert_toks3 x 4 hm; omega)
    (fun x hm => by have := abwTupleVertRep_toks3 x 4 hm; omega) (by decide) (by decide) A _ pAL _ hno4_tail hA_find
  have ha : a ∈ A := by rw [hAs]; simp
  have hsp5 := abw_list_split_delim (5 : Fin 16) (fun hm => by have := abwTupleVert_toks3 a 5 hm; omega)
    (fun hm => by rcases hL01 5 hm with h | h <;> exact absurd h (by decide))
    (by simpa [List.append_assoc, List.cons_append] using hrA.symm)
  obtain rfl := hsp5.1.symm
  set rA := (A2.map fun x => abwBlk 4 5 6 (abwTupleVert n r x) (abwTupleVertRep n r x)).flatten
  have hno14_pre : (14 : Fin 16) ∉ abwTupleVertRep n r a ++ [6] ++ rA ++ segB ++ segC := fun hm => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with (((h | h) | h) | h) | h
    · exact absurd (abwTupleVertRep_toks3 a 14 h) (by decide)
    · exact absurd h (by decide)
    · exact absurd (abwSegAL_toks A2 14 h) (by decide)
    · rcases abwSegB_toks G B 14 h with h' | ⟨_, h'⟩ <;> omega
    · rcases abwSegC_toks G C 14 h with h' | ⟨_, h'⟩ <;> omega
  have h14_eq : (abwTupleVertRep n r a ++ [6] ++ rA ++ segB ++ segC) ++ segAR ++ [] =
      (w30 ++ [8] ++ w39 ++ [11] ++ w48) ++ 14 :: ((abwTupleVert n r a).reverse ++ [15] ++ sAR) := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil] using hsp5.2
  obtain ⟨M1, a', _, _, hpreAR, hpostAR⟩ := abw_isolate_block_M 13 14 15 (by decide) (by decide)
    (abwTupleCN n r G) (fun x => (abwTupleVert n r x).reverse)
    (fun x hm => by have := abwTupleCN_toks3 G x 14 hm; omega)
    (fun x hm => by have := abwTupleVert_toks3 x 14 (List.mem_reverse.mp hm); omega)
    _ [] (w30 ++ [8] ++ w39 ++ [11] ++ w48) ((abwTupleVert n r a).reverse ++ [15] ++ sAR) A.reverse
    hno14_pre (by simp) (by simpa only [segAR, List.append_assoc, List.cons_append] using h14_eq)
  have hsp15 := abw_list_split_delim (15 : Fin 16)
    (fun hm => by have := abwTupleVert_toks3 a' 15 (List.mem_reverse.mp hm); omega)
    (fun hm => by have := abwTupleVert_toks3 a 15 (List.mem_reverse.mp hm); omega)
    (by simpa [List.append_assoc, List.cons_append] using hpostAR.symm)
  have ha'_eq : a' = a := abwTupleVert_inj (List.reverse_inj.mp hsp15.1); rw [ha'_eq] at hpreAR hpostAR
  set segM1 := (M1.map fun x => abwBlk 13 14 15 (abwTupleCN n r G x) (abwTupleVert n r x).reverse).flatten
  have hno8_pre : (8 : Fin 16) ∉ abwTupleVertRep n r a ++ [6] ++ rA := fun hm => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with (h | h) | h
    · exact absurd (abwTupleVertRep_toks3 a 8 h) (by decide)
    · exact absurd h (by decide)
    · exact absurd (abwSegAL_toks A2 8 h) (by decide)
  have hno8_tail : (8 : Fin 16) ∉ segC ++ segM1 ++ [13] ++ abwTupleCN n r G a := fun hm => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with ((h | h) | h) | h
    · rcases abwSegC_toks G C 8 h with h' | ⟨h', _⟩ <;> omega
    · rcases abwSegAR_toks G M1 8 h with h' | h' <;> omega
    · exact absurd h (by decide)
    · exact absurd (abwTupleCN_toks3 G a 8 h) (by decide)
  obtain ⟨B1, b, B2, hBs, hw30, hpostB⟩ := abw_isolate_block_M 7 8 9 (by decide) (by decide)
    (abwTupleCN n r G) (abwTupleVertRep n r) (fun x hm => by have := abwTupleCN_toks3 G x 8 hm; omega)
    (fun x hm => by have := abwTupleVertRep_toks3 x 8 hm; omega)
    _ _ w30 (w39 ++ [11] ++ w48) B hno8_pre hno8_tail (by simpa [segB, segM1, List.append_assoc] using hpreAR.symm)
  have hb : b ∈ B := by rw [hBs]; simp
  set segB2 := (B2.map fun x => abwBlk 7 8 9 (abwTupleCN n r G x) (abwTupleVertRep n r x)).flatten
  have hno11_pre : (11 : Fin 16) ∉ abwTupleVertRep n r b ++ [9] ++ segB2 := fun hm => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with (h | h) | h
    · exact absurd (abwTupleVertRep_toks3 b 11 h) (by decide)
    · exact absurd h (by decide)
    · rcases abwSegB_toks G B2 11 h with h' | ⟨_, h'⟩ <;> omega
  have hno11_tail : (11 : Fin 16) ∉ segM1 ++ [13] ++ abwTupleCN n r G a := fun hm => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with (h | h) | h
    · rcases abwSegAR_toks G M1 11 h with h' | h' <;> omega
    · exact absurd h (by decide)
    · exact absurd (abwTupleCN_toks3 G a 11 h) (by decide)
  obtain ⟨C1, c, C2, hCs, hw39, hw48⟩ := abw_isolate_block_M 10 11 12 (by decide) (by decide)
    (abwTupleCN n r G) (abwTupleVertRep n r) (fun x hm => by have := abwTupleCN_toks3 G x 11 hm; omega)
    (fun x hm => by have := abwTupleVertRep_toks3 x 11 hm; omega)
    _ _ w39 w48 C hno11_pre hno11_tail (by simpa [segC, segB2, List.append_assoc] using hpostB.symm)
  have hc : c ∈ C := by rw [hCs]; simp
  have mkEdge : ∀ (k : Fin 3) (x y : Fin r → Fin n) (m : List (Fin 16)),
      Derives abwGrammar (epBase k) (abwTupleVertRep n r x ++ m ++ abwTupleCN n r G y) →
      ∀ i j : Fin r, G (x i) (y j) = true := fun k x y m hD i j => by
    have hl := abwPair_props r x y
    have he := abw_ep_list_sound G k (abwPairVertList r x) (abwPairCNList r y) m (by rw [hl.1, hl.2.1])
      (by simpa only [abwTupleVertRep, abwTupleCN, List.append_assoc] using hD)
    have hlt : j.val * r + i.val < r * r := Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _)
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right r j.isLt)
    have hd : (j.val * r + i.val) / r = j.val := by
      rw [Nat.add_comm (j.val * r), Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt i.isLt]; omega
    have hm : (j.val * r + i.val) % r = i.val := by
      rw [Nat.add_comm (j.val * r), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
    have hpr := hl.2.2 (j.val * r + i.val) (by rw [hl.1]; exact hlt) (by rw [hl.2.1]; exact hlt)
      (by rw [hd]; exact j.isLt) (by rw [hm]; exact i.isLt)
    have hg := he (j.val * r + i.val) (by rw [hl.1]; exact hlt) (by rw [hl.2.1]; exact hlt)
    rw [hpr.1, hpr.2, show (⟨(j.val * r + i.val) % r, by omega⟩ : Fin r) = i from Fin.ext hm,
      show (⟨(j.val * r + i.val) / r, by omega⟩ : Fin r) = j from Fin.ext hd, hG] at hg; exact hg
  have hAB := mkEdge 0 a b ([6] ++ rA ++
    (B1.map fun x => abwBlk 7 8 9 (abwTupleCN n r G x) (abwTupleVertRep n r x)).flatten ++ [7])
    (by rw [hw30] at h30; change Derives abwGrammar (epBase 0) _ at h30; simpa only [List.append_assoc] using h30)
  have hBC := mkEdge 1 b c ([9] ++ segB2 ++
    (C1.map fun x => abwBlk 10 11 12 (abwTupleCN n r G x) (abwTupleVertRep n r x)).flatten ++ [10])
    (by rw [hw39] at h39; change Derives abwGrammar (epBase 1) _ at h39; simpa only [List.append_assoc] using h39)
  have hCA := mkEdge 2 c a ([12] ++
    (C2.map fun x => abwBlk 10 11 12 (abwTupleCN n r G x) (abwTupleVertRep n r x)).flatten ++ segM1 ++ [13])
    (by rw [hw48] at h48; change Derives abwGrammar (epBase 2) _ at h48; simpa only [List.append_assoc] using h48)
  exact ⟨a, ha, b, hb, c, hc, fun i j k => ⟨hAB i j, hBC j k, hCA k i⟩⟩
/-- **Exact `ABW '15` Equivalence (`accepts_abwGrammar_iff_hasTripartiteRClique`):**
For `1 ≤ n, 1 ≤ r` and symmetric `G`, constant-size `abwGrammar` accepts `abwWord n r G A B C` iff
`(A, B, C)` contains a tripartite `r`-Clique. -/
theorem accepts_abwGrammar_iff_hasTripartiteRClique {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (G : Fin n → Fin n → Bool) (hG : ∀ u v : Fin n, G u v = G v u) (A B C : List (Fin r → Fin n)) :
    Accepts abwGrammar (abwWord n r G A B C) ↔ HasTripartiteRClique n r G A B C :=
  ⟨abw_word_sound hr G hG A B C, abw_word_complete hn hr G hG A B C⟩
/-- Linear-in-tuple-count bound on `(abwWord n r G A B C).length`. -/
theorem abwWord_length_le {n r : ℕ} (G : Fin n → Fin n → Bool) (A B C : List (Fin r → Fin n)) :
    (abwWord n r G A B C).length ≤ (2 * A.length + B.length + C.length) * (2 * r * r * (n + 2) + 3) := by
  have hTV : ∀ t : Fin r → Fin n, (abwTupleVert n r t).length = r * (n + 2) := fun t => by
    simp only [abwTupleVert, List.length_flatten, List.map_map, Function.comp_def]
    rw [list_sum_map_const_fn _ _ (n + 2) (fun i _ => abwEncVert_length _), List.length_finRange]
  have hTVR : ∀ t : Fin r → Fin n, (abwTupleVertRep n r t).length = r * r * (n + 2) := fun t => by
    simp only [abwTupleVertRep, List.length_flatten, List.map_map, Function.comp_def]
    rw [list_sum_map_const_fn _ _ (n + 2) (fun u _ => abwEncVert_length u), (abwPair_props r t t).1, Nat.mul_assoc]
  have hCN : ∀ t : Fin r → Fin n, (abwTupleCN n r G t).length = r * r * (n + 2) := fun t => by
    simp only [abwTupleCN, List.length_reverse, List.length_flatten, List.map_map, Function.comp_def]
    rw [list_sum_map_const_fn _ _ (n + 2) (fun v _ => by simp [abwEncCNOne, abwEncCNRow_length]),
      (abwPair_props r t t).2.1, Nat.mul_assoc]
  have hrr : r ≤ r * r := Nat.le_mul_self r
  have hseg : ∀ {β : Type} (L : List β) (dO dM dC : Fin 16) (f1 f2 : β → List (Fin 16)),
      (∀ x, (f1 x).length ≤ r * r * (n + 2)) → (∀ x, (f2 x).length ≤ r * r * (n + 2)) →
      (L.map fun x => abwBlk dO dM dC (f1 x) (f2 x)).flatten.length ≤ L.length * (2 * r * r * (n + 2) + 3) :=
    fun L _ _ _ f1 f2 hf1 hf2 => by
      induction L with
      | nil => simp
      | cons x L ih =>
          have := hf1 x; have := hf2 x
          simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
            List.length_nil, abwBlk, Nat.succ_mul] at ih ⊢; nlinarith
  have h1 := hseg A 4 5 6 _ _ (fun t => (hTV t).symm ▸ Nat.mul_le_mul_right _ hrr) fun t => (hTVR t).le
  have h2 := hseg B 7 8 9 _ _ (fun t => (hCN t).le) fun t => (hTVR t).le
  have h3 := hseg C 10 11 12 _ _ (fun t => (hCN t).le) fun t => (hTVR t).le
  have h4 := hseg A.reverse 13 14 15 _ _ (fun t => (hCN t).le)
    fun t => by rw [List.length_reverse, hTV t]; exact Nat.mul_le_mul_right _ hrr
  dsimp only [abwWord]; simp only [List.length_append, List.length_reverse] at h4 ⊢; nlinarith
/-- Concrete `3`-vertex complete graph `K₃` and path graph `P₃` over `Fin 3`, with tuple list `abwTriplesA3`. -/
def abwK3 : Fin 3 → Fin 3 → Bool := fun u v => decide (u ≠ v)
/-- Concrete `3`-vertex path graph `P₃` for the `ABW '15` negative witness. -/
def abwP3 : Fin 3 → Fin 3 → Bool := fun u v =>
  (u == 0 && v == 1) || (u == 1 && v == 0) || (u == 1 && v == 2) || (u == 2 && v == 1)
/-- Canonical singleton-tuple vertex list on `Fin 3` (`r = 1`). -/
def abwTriplesA3 : List (Fin 1 → Fin 3) := [fun _ => 0, fun _ => 1, fun _ => 2]
/-- **Concrete `ABW '15` `K₃` vs `P₃` Graph Witness (`abw15_concrete_k3_vs_p3_witness`):**
Verifies exact acceptance on `K₃` and rejection on `P₃` together with `fastValiantComplete` agreement. -/
theorem abw15_concrete_k3_vs_p3_witness : let wK := abwWord 3 1 abwK3 abwTriplesA3 abwTriplesA3 abwTriplesA3
    let wP := abwWord 3 1 abwP3 abwTriplesA3 abwTriplesA3 abwTriplesA3
    HasTripartiteRClique 3 1 abwK3 abwTriplesA3 abwTriplesA3 abwTriplesA3 ∧ Accepts abwGrammar wK ∧
    ¬ HasTripartiteRClique 3 1 abwP3 abwTriplesA3 abwTriplesA3 abwTriplesA3 ∧ ¬ Accepts abwGrammar wP ∧
    fastValiantComplete abwGrammar (valiantPow2Exp wK.length) (fastInitPad abwGrammar wK)
      ⟨0, lt_of_lt_of_le (Nat.zero_lt_succ _) (le_pow_valiantPow2Exp wK.length)⟩
      ⟨wK.length, lt_of_lt_of_le (Nat.lt_succ_self _) (le_pow_valiantPow2Exp wK.length)⟩ abwGrammar.start = true ∧
    fastValiantComplete abwGrammar (valiantPow2Exp wP.length) (fastInitPad abwGrammar wP)
      ⟨0, lt_of_lt_of_le (Nat.zero_lt_succ _) (le_pow_valiantPow2Exp wP.length)⟩
      ⟨wP.length, lt_of_lt_of_le (Nat.lt_succ_self _) (le_pow_valiantPow2Exp wP.length)⟩ abwGrammar.start = false := by
  intro wK wP; have hk : HasTripartiteRClique 3 1 abwK3 abwTriplesA3 abwTriplesA3 abwTriplesA3 := by decide
  have hp : ¬ HasTripartiteRClique 3 1 abwP3 abwTriplesA3 abwTriplesA3 abwTriplesA3 := by decide
  have hK_acc : Accepts abwGrammar wK := (accepts_abwGrammar_iff_hasTripartiteRClique (by decide) (by decide)
    abwK3 (fun u v => by fin_cases u <;> fin_cases v <;> decide) abwTriplesA3 abwTriplesA3 abwTriplesA3).mpr hk
  have hP_rej : ¬ Accepts abwGrammar wP := fun hacc =>
    hp ((accepts_abwGrammar_iff_hasTripartiteRClique (by decide) (by decide) abwP3
      (fun u v => by fin_cases u <;> fin_cases v <;> decide) abwTriplesA3 abwTriplesA3 abwTriplesA3).mp hacc)
  have hwP_pos : 0 < wP.length := by dsimp only [wP, abwWord, abwTriplesA3, abwBlk]; simp
  exact ⟨hk, hK_acc, hp, hP_rej, ((accepts_iff_fastValiantComplete abwGrammar wK).mp hK_acc).2,
    Bool.eq_false_iff.mpr fun h => hP_rej ((accepts_iff_fastValiantComplete abwGrammar wP).mpr ⟨hwP_pos, h⟩)⟩
/-- **`ABW '15` Constant-Size-Grammar `k`-Clique Contrast vs. Lee (`2002`) Quadratic Grammar
(`abw15_kclique_to_cfg_and_lee02_contrast`):** -/
theorem abw15_kclique_to_cfg_and_lee02_contrast : abwGrammar.ruleCount = 147 ∧
    (∀ {n r : ℕ} (_hn : 1 ≤ n) (_hr : 1 ≤ r) (G : Fin n → Fin n → Bool)
      (_hG : ∀ u v : Fin n, G u v = G v u) (A B C : List (Fin r → Fin n)),
      Accepts abwGrammar (abwWord n r G A B C) ↔ HasTripartiteRClique n r G A B C) ∧
    (∀ {n r : ℕ} (G : Fin n → Fin n → Bool) (A B C : List (Fin r → Fin n)),
      (abwWord n r G A B C).length ≤ (2 * A.length + B.length + C.length) * (2 * r * r * (n + 2) + 3)) ∧
    (∀ {m : ℕ} (hm : 1 ≤ m) (A B : BoolMat m),
      (leeGrammar (leeG_pos hm) (leeEll_pos m)
        (padBoolMat (le_leeG_mul_leeEll hm) A) (padBoolMat (le_leeG_mul_leeEll hm) B)).ruleCount ≤ 25 * m ^ 2) ∧
    (HasSubcubicCFGCParser ↔ HasSubcubicBMM) ∧
    (∀ (c : ℝ), 0 ≤ c → ∀ (P : CFGCParser) (C ε : ℝ), 0 ≤ C → 0 < ε → 2 * c + (1 - min (ε / 3) 1) < 3 →
      (∀ {Alpha V : Type} [Fintype V] [Fintype Alpha] [DecidableEq V] [DecidableEq Alpha]
        (G : CNFGrammar Alpha V) (w : List Alpha),
        P.cost G w ≤ C * ((G.ruleCount + 1 : ℕ) : ℝ) ^ c * ((w.length + 1 : ℕ) : ℝ) ^ (3 - ε)) →
      HasSubcubicBMM) :=
  ⟨abwGrammar_ruleCount, fun hn hr G hG A B C => accepts_abwGrammar_iff_hasTripartiteRClique hn hr G hG A B C,
   fun G A B C => abwWord_length_le G A B C, fun hm A B => leeGrammar_canonical_ruleCount_le hm A B,
   valiant75_lee02_cfg_bmm_equivalence,
   fun c hc P C ε hC hε hgap hCost => lee02_poly_grammar_threshold c hc P C ε hC hε hgap hCost⟩
end PNP.EditDistanceSETHAndKCliqueCFGCore

