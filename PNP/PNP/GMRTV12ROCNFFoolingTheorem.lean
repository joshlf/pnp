/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import PNP.NisanZuckermanExtractorCore
import PNP.GMRTV12PseudorandomRestrictCore
import PNP.GMRTV12IteratedRestrictionPRGCore

/-!
# GMRTV (`2012`) Explicit Pseudorandom Generator Fooling Read-Once CNFs and DNFs (`GMRTV12ROCNFFoolingTheorem`)

Assembles the flagship explicit pseudorandom generator theorems of Parikshit Gopalan, Raghu Meka,
Omer Reingold, Luca Trevisan, and Salil Vadhan (*Better Pseudorandom Generators from Milder
Pseudorandom Restrictions*, *2012 IEEE 53rd Annual Symposium on Foundations of Computer Science
(FOCS 2012)*, pp. 120–129, 2012, `doi:10.1109/focs.2012.77`), entirely in exact rational (`ℚ`)
arithmetic:

1. **Explicit `k`-Wise & Small-Bias Instantiations (`Section 1`):**
   - `gmrtv12_rocnf_large_weight_kwise`: Explicit `kWiseGF2BitGen` instantiation fooling every
     high-weight bounded-width read-once CNF (`1 ≤ c.width ≤ W`, `2 * t ≤ f.weight`) within
     `2 / 2 ^ t` using `W * (9 * t + 6) * Nat.clog 2 (n + 2)` seed bits.
   - `gmrtv12_rocnf_direct_l1_eps_biased` & `gmrtv12_rocnf_small_weight_eps_biased`: Explicit
     `aghpBitGen` instantiations fooling bounded-clause read-once CNFs (`f.clauses.length ≤ M`)
     within `3 / 2 ^ t` using `O(log n + t * log(M + 2))` seed bits via Bonferroni truncation.
2. **Explicit Iterated-Restriction PRG & Main `ROCNF`/`RODNF` Fooling Theorems (`Section 2`):**
   - Explicit closed-form parameters (`gmrtvW`, `gmrtvR`, `gmrtvDT`, `gmrtvDY`, `gmrtvD0`) and
     generator `gmrtvROCNFPRG n E : (Fin (gmrtvROCNFSeedLen n E) → Bool) → (Fin n → Bool)`.
   - `gmrtv12_rocnf_prg_theorem`: For every `n`, every `1 ≤ E`, and EVERY `f : ROCNF n`,
     `|probEvent (gmrtvROCNFDist n E) f.eval - probEvent (unifDist _) f.eval| ≤ 1 / E`.
   - `gmrtv12_rodnf_prg_theorem`: Identical `1 / E` fooling for EVERY read-once DNF `g : RODNF n`
     by De Morgan duality (`rodnf_deMorgan_rocnf`).
3. **Explicit Seed-Length Accounting & Strictly Sub-`(log₂ n)²` Separation (`Section 3`):**
   - `gmrtvROCNFSeedLen_explicit_bound`: Clean closed-form seed-length upper bound of order
     `O(log log(n E) * (log n + (log E + log log log(n E))²))`.
   - `gmrtvROCNFSeedLen_beats_log_sq`: For every fixed inverse-error `E ≥ 1`, there exists `N₀`
     such that for all `n ≥ N₀`, `gmrtvROCNFSeedLen n E < (Nat.clog 2 n) ^ 2` — unconditionally
     beating Nisan's `O(log² n)` seed barrier.
4. **Concrete Non-Vacuity Witness & Sharpness Counterexamples (`Section 4`):**
   - `gmrtv12_concrete_witness`: Explicit read-once CNF on `40` variables with verified weight
     `1/2`, uniform acceptance `9/16`, Fourier `L₁` norm `9/4`, and `24`-bit AGHP seed (`24 < 40`)
     achieving fooling error `< 1/16`.
   - `parity_not_fooled_by_pred_kwise`: Explicit `(n - 1)`-wise independent distribution over
     even-parity strings in `{0, 1}^n` that distinguishes `PARITY_n` with exact gap `1/2`.
   - `single_clause_seed_lower_bound`: Any generator `G : (Fin s → Bool) → (Fin k → Bool)` with
     `s < k` is distinguished by a single-clause `ROCNF k` with error exactly `1 / 2 ^ k`,
     proving `Ω(log(1/ε))` seed bits are strictly necessary.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GMRTV12ROCNFFoolingTheorem

open PNP.NisanZuckermanExtractorCore
open PNP.GMRTV12PseudorandomRestrictCore
open PNP.GMRTV12IteratedRestrictionPRGCore

/-! ## Section 1: Explicit `k`-Wise and Small-Bias `ROCNF` Fooling Instantiations -/

section ExplicitBaseFooling

/-- Positive lower bound `0 < Nat.clog 2 (m + 2)` for all `m : Nat`. -/
theorem clog2_add_two_pos (m : Nat) : 0 < Nat.clog 2 (m + 2) := by
  exact Nat.clog_pos (by decide) (by omega)

/-- Power-of-two domination `m ≤ 2 ^ Nat.clog 2 m` for all `m : Nat`. -/
theorem le_two_pow_clog2 (m : Nat) : m ≤ 2 ^ Nat.clog 2 m :=
  Nat.le_pow_clog (by decide) m

/-- Rational power-of-two domination `(m : ℚ) ≤ (2 : ℚ) ^ Nat.clog 2 m`. -/
theorem rat_le_two_pow_clog2 (m : Nat) : (m : ℚ) ≤ (2 : ℚ) ^ Nat.clog 2 m := by
  exact_mod_cast le_two_pow_clog2 m

/-- Positivity of `(2 : ℚ) ^ k` without typeclass search overhead. -/
theorem two_pow_pos (k : Nat) : (0 : ℚ) < (2 : ℚ) ^ k :=
  pow_pos (by norm_num) k

/-- Nonnegativity of `(2 : ℚ) ^ k` without typeclass search overhead. -/
theorem two_pow_nonneg (k : Nat) : (0 : ℚ) ≤ (2 : ℚ) ^ k :=
  le_of_lt (two_pow_pos k)

/-- Monotonicity of `(2 : ℚ) ^ k` in `k : Nat`. -/
theorem two_pow_le_two_pow_rat {a b : Nat} (h : a ≤ b) : (2 : ℚ) ^ a ≤ (2 : ℚ) ^ b := by
  exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) h

/-- Elementary inequality `m ≤ 2 ^ m` for all `m : Nat`. -/
theorem nat_le_two_pow (m : Nat) : m ≤ 2 ^ m := by
  induction m with
  | zero => decide
  | succ m ih =>
      rw [Nat.pow_succ]
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      omega

/-- Elementary inequality `Nat.clog 2 m ≤ m` for all `m : Nat`. -/
theorem clog2_le_self (m : Nat) : Nat.clog 2 m ≤ m := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  exact nat_le_two_pow m

/-- Opaque-variable power-of-two tail bound preventing `whnf` unfolding of closed-form parameters:
if `n ≤ 2^k`, `b ≤ 2^m`, and `k + r * m + t ≤ d`, then `(n / 2^d) * b^r ≤ 1 / 2^t`. -/
theorem rat_div_mul_pow_le_inv_two_pow {n b r t k m d : Nat}
    (hn : n ≤ 2 ^ k) (hb : b ≤ 2 ^ m) (hd : k + r * m + t ≤ d) :
    ((n : ℚ) / (2 : ℚ) ^ d) * (b : ℚ) ^ r ≤ (1 : ℚ) / (2 : ℚ) ^ t := by
  have hbp : b ^ r ≤ 2 ^ (r * m) := by
    rw [mul_comm, Nat.pow_mul]
    exact Nat.pow_le_pow_left hb r
  have hnat : n * b ^ r * 2 ^ t ≤ 2 ^ d :=
    le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hn hbp))
      (by rw [← Nat.pow_add, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) hd)
  have hq : (n : ℚ) * (b : ℚ) ^ r * (2 : ℚ) ^ t ≤ 1 * (2 : ℚ) ^ d := by
    rw [one_mul]; exact_mod_cast hnat
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (two_pow_pos d) (two_pow_pos t)]
  exact hq

/-- Opaque-variable reciprocal bound: if `0 < A`, `n ≤ 2^k`, `A ≤ 2^a`, and `k + a ≤ d`, then
`n / 2^d ≤ 1 / A`. -/
theorem rat_div_le_inv_nat_of_pow {n A k a d : Nat}
    (hA : 0 < A) (hn : n ≤ 2 ^ k) (hA_le : A ≤ 2 ^ a) (hd : k + a ≤ d) :
    (n : ℚ) / (2 : ℚ) ^ d ≤ (1 : ℚ) / (A : ℚ) := by
  have hnat : n * A ≤ 2 ^ d :=
    le_trans (Nat.mul_le_mul hn hA_le)
      (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) hd)
  have hq : (n : ℚ) * (A : ℚ) ≤ 1 * (2 : ℚ) ^ d := by
    rw [one_mul]; exact_mod_cast hnat
  have hApos : (0 : ℚ) < (A : ℚ) := by exact_mod_cast hA
  rw [div_le_div_iff₀ (two_pow_pos d) hApos]
  exact hq

/-- **Explicit Large-Weight `k`-Wise Fooling (`gmrtv12_rocnf_large_weight_kwise`):**
Using `kWiseGF2BitGen` over `GF(2^d)` with `d = Nat.clog 2 (n + 2)` and `k = W * (9 * t + 6)`
(total seed length `W * (9 * t + 6) * Nat.clog 2 (n + 2)`), every read-once CNF `f : ROCNF n`
with `1 ≤ c.width ≤ W` and `2 * t ≤ f.weight` is fooled within `2 / 2 ^ t`. -/
theorem gmrtv12_rocnf_large_weight_kwise (n W t : Nat) :
    let d := Nat.clog 2 (n + 2)
    let k := W * (9 * t + 6)
    have hd : 0 < d := clog2_add_two_pos n
    have hn : n ≤ 2 ^ d := le_trans (by omega) (le_two_pow_clog2 (n + 2))
    let D := mapDist (kWiseGF2BitGen d k n hd hn) (unifDist (Fin (k * d) → Bool))
    ∀ f : ROCNF n,
      (∀ c ∈ f.clauses, 1 ≤ c.width) →
      (∀ c ∈ f.clauses, c.width ≤ W) →
      2 * (t : ℚ) ≤ f.weight →
      probEvent D f.eval ≤ (2 : ℚ) / (2 : ℚ) ^ t ∧
      |probEvent D f.eval - probEvent (unifDist (Fin n → Bool)) f.eval| ≤ (2 : ℚ) / (2 : ℚ) ^ t := by
  intro d k hd hn D f hne hW hwt
  exact gmrtv12_large_weight_kwise_core (kWiseGF2BitGen_isKWiseIndep d k n hd hn)
    (le_refl _) f hne hW hwt

/-- **Direct Fourier-`L₁` Small-Bias Fooling (`gmrtv12_rocnf_direct_l1_eps_biased`):**
For any `d > 0`, `aghpBitGen d n` (seed length `2 * d`) fools every `f : ROCNF n` with
`f.clauses.length ≤ M` within `(n / 2 ^ d) * 2 ^ M`. -/
theorem gmrtv12_rocnf_direct_l1_eps_biased (d n M : Nat) (hd : 0 < d) (f : ROCNF n)
    (hlen : f.clauses.length ≤ M) :
    |probEvent (mapDist (aghpBitGen d n hd) (unifDist (Fin (2 * d) → Bool))) f.eval -
        probEvent (unifDist (Fin n → Bool)) f.eval| ≤
      ((n : ℚ) / (2 : ℚ) ^ d) * (2 : ℚ) ^ M := by
  have hbias := aghpBitGen_isEpsBiased d n hd
  have hpeq : ∀ P : Dist (Fin n → Bool), probEvent P f.eval = expect P f.evalQ := fun P =>
    probEvent_eq_expect_ite P f.eval
  rw [hpeq, hpeq]
  have hb := epsBiased_expect_sub_le_l1 hbias (by positivity) f.evalQ
  have hl1 : fourierL1 f.evalQ ≤ (2 : ℚ) ^ M :=
    le_trans (rocnf_fourierL1_le_two_pow f)
      (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hlen)
  exact le_trans hb (mul_le_mul_of_nonneg_left hl1 (by positivity))

/-- **Explicit Bounded-Clause Bonferroni Small-Bias Fooling
(`gmrtv12_rocnf_small_weight_eps_biased`):**
Using `aghpBitGen d n` with `d = Nat.clog 2 (n + 1) + (9 * t + 6) * Nat.clog 2 (M + 1) + t + 1`
(seed length `2 * d = O(log n + t * log(M + 1))`), every `f : ROCNF n` with `f.clauses.length ≤ M`
(and arbitrary weight!) is fooled within `3 / 2 ^ t`. -/
theorem gmrtv12_rocnf_small_weight_eps_biased (n M t : Nat) :
    let d := Nat.clog 2 (n + 1) + (9 * t + 6) * Nat.clog 2 (M + 1) + t + 1
    have hd : 0 < d := by dsimp only [d]; omega
    let D := mapDist (aghpBitGen d n hd) (unifDist (Fin (2 * d) → Bool))
    ∀ f : ROCNF n, f.clauses.length ≤ M →
      |probEvent D f.eval - probEvent (unifDist (Fin n → Bool)) f.eval| ≤
        (3 : ℚ) / (2 : ℚ) ^ t := by
  intro d hd D f hlen
  have hbias := aghpBitGen_isEpsBiased d n hd
  have hbonf := rocnf_bonferroni_epsBiased_fooling (M := M) (t := t) hbias (by positivity) f hlen
  have htail : ((n : ℚ) / (2 : ℚ) ^ d) * ((M + 1 : Nat) : ℚ) ^ (8 * t + t + 6) ≤
      (1 : ℚ) / (2 : ℚ) ^ t := by
    exact rat_div_mul_pow_le_inv_two_pow
      (le_trans (Nat.le_succ n) (le_two_pow_clog2 (n + 1)))
      (le_two_pow_clog2 (M + 1))
      (by dsimp only [d]; rw [show 8 * t + t + 6 = 9 * t + 6 by omega]; omega)
  have h32 : (3 : ℚ) / (2 : ℚ) ^ t = (2 : ℚ) / (2 : ℚ) ^ t + (1 : ℚ) / (2 : ℚ) ^ t := by ring
  linarith

end ExplicitBaseFooling

/-! ## Section 2: Explicit GMRTV Iterated Restriction PRG & Main `ROCNF`/`RODNF` Fooling Theorems -/

section MainPRGTheorem

/-- Top-level width truncation threshold `W = Nat.clog 2 (16 * (n + 1) * (E + 1)) + 1`. -/
def gmrtvW (n E : Nat) : Nat :=
  Nat.clog 2 (16 * (n + 1) * (E + 1)) + 1

/-- Number of iterated milder restriction rounds `R = Nat.clog 2 (gmrtvW n E) + 1 = O(log log(n E))`. -/
def gmrtvR (n E : Nat) : Nat :=
  Nat.clog 2 (gmrtvW n E) + 1

/-- Top-level prefix truncation tail exponent `t_top = Nat.clog 2 (16 * (E + 1)) + 1`. -/
def gmrtvTTop (E : Nat) : Nat :=
  Nat.clog 2 (16 * (E + 1)) + 1

/-- Top-level weight cap `B_top = 2 * gmrtvTTop E + 1`. -/
def gmrtvBTop (E : Nat) : Nat :=
  2 * gmrtvTTop E + 1

/-- Per-round expectation preservation tail exponent `t_round = O(log E + log log log(n E))`. -/
def gmrtvTRound (n E : Nat) : Nat :=
  Nat.clog 2 (64 * (gmrtvR n E + 1) * (E + 1)) + 1

/-- Per-round weight cap `B_round = 2 * gmrtvTRound n E + 1`. -/
def gmrtvBRound (n E : Nat) : Nat :=
  2 * gmrtvTRound n E + 1

/-- Concentration tolerance exponent `G_exp = 9 * gmrtvTRound n E + 15` (`γ = 2^{-G_exp}`). -/
def gmrtvGExp (n E : Nat) : Nat :=
  9 * gmrtvTRound n E + 15

/-- Per-round narrow/wide clause width threshold `W₀ = O(log E + log log log(n E))`. -/
def gmrtvW0 (n E : Nat) : Nat :=
  3 * (2 * gmrtvGExp n E + gmrtvTRound n E + gmrtvBRound n E + 5)

/-- AGHP parameter `d_T` for the alive mask `T_i` (`2 * d_T` seed bits per round). -/
def gmrtvDT (n E : Nat) : Nat :=
  2 * Nat.clog 2 (n + 1) + 2 * gmrtvGExp n E + gmrtvTRound n E + gmrtvBRound n E + gmrtvR n E + 8

/-- AGHP parameter `d_y` for the fixed-coordinate fill `y_i` (`2 * d_y` seed bits per round). -/
def gmrtvDY (n E : Nat) : Nat :=
  3 * Nat.clog 2 (n + 1) +
    (9 * gmrtvTRound n E + 6) * (gmrtvBRound n E + gmrtvW0 n E + 1) +
    2 * gmrtvGExp n E + gmrtvTRound n E + gmrtvBRound n E + gmrtvR n E + 10

/-- Surviving-clause Markov threshold `M_base = (3 * B_top + 1) * 16 * (E + 1)`. -/
def gmrtvMBase (E : Nat) : Nat :=
  (3 * gmrtvBTop E + 1) * 16 * (E + 1)

/-- Base-case Bonferroni tail exponent `t_base = Nat.clog 2 (32 * (E + 1)) + 1`. -/
def gmrtvTBase (E : Nat) : Nat :=
  Nat.clog 2 (32 * (E + 1)) + 1

/-- AGHP parameter `d_0` for the final base assignment `Z_0` (`2 * d_0` seed bits). -/
def gmrtvD0 (n E : Nat) : Nat :=
  2 * Nat.clog 2 (n + 1) + (9 * gmrtvTBase E + 6) * Nat.clog 2 (gmrtvMBase E + 1) +
    gmrtvTBase E + 8

/-- Positivity of `gmrtvDT n E`. -/
theorem gmrtvDT_pos (n E : Nat) : 0 < gmrtvDT n E := by unfold gmrtvDT; omega

/-- Positivity of `gmrtvDY n E`. -/
theorem gmrtvDY_pos (n E : Nat) : 0 < gmrtvDY n E := by unfold gmrtvDY; omega

/-- Positivity of `gmrtvD0 n E`. -/
theorem gmrtvD0_pos (n E : Nat) : 0 < gmrtvD0 n E := by unfold gmrtvD0; omega

/-- Total explicit seed length of the GMRTV `ROCNF`/`RODNF` pseudorandom generator. -/
def gmrtvROCNFSeedLen (n E : Nat) : Nat :=
  gmrtvSeedLen (gmrtvR n E) (gmrtvDT n E) (gmrtvDY n E) (gmrtvD0 n E)

/-- **Explicit GMRTV `ROCNF`/`RODNF` Pseudorandom Generator (`gmrtvROCNFPRG`):**
Maps `gmrtvROCNFSeedLen n E` uniform seed bits to an `n`-bit output string via `gmrtvR n E`
rounds of milder pseudorandom restrictions and an AGHP small-bias base assignment. -/
noncomputable def gmrtvROCNFPRG (n E : Nat) :
    (Fin (gmrtvROCNFSeedLen n E) → Bool) → (Fin n → Bool) :=
  gmrtvIterBitGen n (gmrtvR n E) (gmrtvDT n E) (gmrtvDY n E) (gmrtvD0 n E)
    (gmrtvDT_pos n E) (gmrtvDY_pos n E) (gmrtvD0_pos n E)

/-- Output distribution of `gmrtvROCNFPRG n E` on uniform seed bits. -/
noncomputable def gmrtvROCNFDist (n E : Nat) : Dist (Fin n → Bool) :=
  mapDist (gmrtvROCNFPRG n E) (unifDist (Fin (gmrtvROCNFSeedLen n E) → Bool))

/-- Helper: `(3 / 4 : ℚ) ^ (3 * k) ≤ (1 : ℚ) / (2 : ℚ) ^ k` for all `k : Nat`. -/
theorem three_fourths_pow_three_mul_le (k : Nat) :
    (3 / 4 : ℚ) ^ (3 * k) ≤ (1 : ℚ) / (2 : ℚ) ^ k := by
  rw [pow_mul, one_div, ← inv_pow]
  refine pow_le_pow_left₀ (by norm_num) ?_ k
  norm_num

/-- **Top-Level Width Truncation Lemma (`rocnf_drop_wide_error`):**
Under any `δ`-biased distribution `D`, dropping all clauses of width `≥ W` from `f : ROCNF n`
changes `probEvent D f.eval` by at most `f.clauses.length * (1 / 2 ^ W + δ)`. -/
theorem rocnf_drop_wide_error {n W : Nat} {D : Dist (Fin n → Bool)} {δ : ℚ}
    (hD : IsEpsBiased D δ) (hδ : 0 ≤ δ) (f : ROCNF n) :
    let fNar := filterClauses f (fun c => decide (c.width < W))
    |probEvent D f.eval - probEvent D fNar.eval| ≤
      (f.clauses.length : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ W + δ) := by
  intro fNar
  let fWide := filterClauses f (fun c => !decide (c.width < W))
  have hpeq : ∀ h : ROCNF n, probEvent D h.eval = expect D h.evalQ := fun h =>
    probEvent_eq_expect_ite D h.eval
  rw [hpeq f, hpeq fNar]
  have hpt : ∀ x : Fin n → Bool,
      0 ≤ fNar.evalQ x - f.evalQ x ∧
      fNar.evalQ x - f.evalQ x ≤ (fWide.clauses.map (fun c => c.falseInd x)).sum := by
    intro x
    have hf_le : f.evalQ x ≤ fNar.evalQ x := by
      unfold ROCNF.evalQ ROCNF.eval fNar filterClauses
      dsimp only
      by_cases hf : f.clauses.all (fun c => c.eval x) = true
      · have hfn : (f.clauses.filter (fun c => decide (c.width < W))).all (fun c => c.eval x) = true :=
          List.all_eq_true.mpr fun c hc => (List.all_eq_true.mp hf) c (List.mem_filter.mp hc).1
        simp [hf, hfn]
      · have hff : f.clauses.all (fun c => c.eval x) = false := Bool.eq_false_iff.mpr hf
        simp only [hff, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> norm_num
    refine ⟨by linarith, ?_⟩
    by_cases hfe : f.eval x = true
    · have hfn : fNar.eval x = true := by
        unfold ROCNF.eval at hfe
        unfold ROCNF.eval fNar filterClauses; dsimp only
        exact List.all_eq_true.mpr fun c hc => (List.all_eq_true.mp hfe) c (List.mem_filter.mp hc).1
      have hsum_nn : 0 ≤ (fWide.clauses.map (fun c => c.falseInd x)).sum :=
        List.sum_nonneg (by
          intro q hq; obtain ⟨c, _, rfl⟩ := List.mem_map.mp hq
          unfold ROClause.falseInd; split_ifs <;> norm_num)
      simp only [ROCNF.evalQ, hfe, hfn, ↓reduceIte, sub_self]
      exact hsum_nn
    · have hff : f.eval x = false := Bool.eq_false_iff.mpr hfe
      by_cases hfn : fNar.eval x = true
      · simp only [ROCNF.evalQ, hff, hfn, Bool.false_eq_true, ↓reduceIte, sub_zero]
        unfold ROCNF.eval at hff
        rw [List.all_eq_false] at hff
        obtain ⟨c₀, hc₀, hc₀f⟩ := hff
        have hc₀_wide : c₀ ∈ fWide.clauses := by
          unfold fWide filterClauses; dsimp only
          rw [List.mem_filter]
          refine ⟨hc₀, ?_⟩
          by_cases hlt : c₀.width < W
          · exfalso
            have hc₀_nar : c₀ ∈ fNar.clauses := by
              unfold fNar filterClauses; dsimp only
              rw [List.mem_filter]; exact ⟨hc₀, decide_eq_true hlt⟩
            have hc₀t : c₀.eval x = true := (List.all_eq_true.mp hfn) c₀ hc₀_nar
            exact hc₀f hc₀t
          · simp [hlt]
        have hmem_sum : ∀ (cs : List (ROClause n)), c₀ ∈ cs →
            c₀.falseInd x ≤ (cs.map (fun c => c.falseInd x)).sum := by
          intro cs
          induction cs with
          | nil => intro h; cases h
          | cons c cs ih =>
              intro hm; simp only [List.map_cons, List.sum_cons]
              have hnn_c : 0 ≤ c.falseInd x := by unfold ROClause.falseInd; split_ifs <;> norm_num
              have hnn_cs : 0 ≤ (cs.map (fun d => d.falseInd x)).sum :=
                List.sum_nonneg (by
                  intro q hq; obtain ⟨d, _, rfl⟩ := List.mem_map.mp hq
                  unfold ROClause.falseInd; split_ifs <;> norm_num)
              rcases List.mem_cons.mp hm with rfl | htail
              · linarith
              · linarith [ih htail]
        have h1 : c₀.falseInd x = 1 := by
          unfold ROClause.falseInd; simp [hc₀f]
        linarith [hmem_sum fWide.clauses hc₀_wide]
      · have hfnf : fNar.eval x = false := Bool.eq_false_iff.mpr hfn
        simp only [ROCNF.evalQ, hff, hfnf, Bool.false_eq_true, ↓reduceIte, sub_self]
        exact List.sum_nonneg (by
          intro q hq; obtain ⟨c, _, rfl⟩ := List.mem_map.mp hq
          unfold ROClause.falseInd; split_ifs <;> norm_num)
  have hdiff_nn : 0 ≤ expect D fNar.evalQ - expect D f.evalQ := by
    unfold expect; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun x _ => ?_
    rw [← mul_sub]; exact mul_nonneg (D.nonneg x) (hpt x).1
  have hdiff_le : expect D fNar.evalQ - expect D f.evalQ ≤
      expect D (fun x => (fWide.clauses.map (fun c => c.falseInd x)).sum) := by
    unfold expect; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (hpt x).2 (D.nonneg x)
  have hwide_bd : expect D (fun x => (fWide.clauses.map (fun c => c.falseInd x)).sum) ≤
      (fWide.clauses.length : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ W + δ) := by
    have haux : ∀ cs : List (ROClause n), (∀ c ∈ cs, W ≤ c.width) →
        expect D (fun x => (cs.map (fun c => c.falseInd x)).sum) ≤
          (cs.length : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ W + δ) := by
      intro cs hcs
      induction cs with
      | nil => unfold expect; simp
      | cons c cs ih =>
          simp only [List.map_cons, List.sum_cons, expect_add, List.length_cons,
            Nat.cast_add, Nat.cast_one]
          have hb := epsBiased_expect_sub_le_l1 hD hδ c.falseInd
          rw [(roClause_falseInd_expect_and_fourierL1 c).1,
            (roClause_falseInd_expect_and_fourierL1 c).2, mul_one] at hb
          have h2 : (2 : ℚ) ^ W ≤ (2 : ℚ) ^ c.width := by
            exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (hcs c List.mem_cons_self)
          have hpow : (1 : ℚ) / (2 : ℚ) ^ c.width ≤ (1 : ℚ) / (2 : ℚ) ^ W :=
            one_div_le_one_div_of_le (by positivity) h2
          have hc_le : expect D c.falseInd ≤ (1 : ℚ) / (2 : ℚ) ^ W + δ := by
            linarith [(abs_le.mp hb).2]
          have hih := ih (fun d hd => hcs d (List.mem_cons_of_mem c hd))
          linarith
    refine haux fWide.clauses fun c hc => ?_
    have hmem := (List.mem_filter.mp hc).2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hmem
    exact hmem
  have hlen_le : (fWide.clauses.length : ℚ) ≤ (f.clauses.length : ℚ) := by
    exact_mod_cast List.length_filter_le _ f.clauses
  have hmul_le : (fWide.clauses.length : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ W + δ) ≤
      (f.clauses.length : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ W + δ) :=
    mul_le_mul_of_nonneg_right hlen_le (by positivity)
  rw [abs_sub_comm, abs_of_nonneg hdiff_nn]
  linarith

/-- Single-round expectation-preservation error bound for the closed-form GMRTV parameters:
every `h : ROCNF n` has single-round error at most `1 / (8 * (gmrtvR n E + 1) * (E + 1))`. -/
theorem gmrtv12_single_round_bound (n E : Nat) :
    let D_T := mapDist (aghpBitGen (gmrtvDT n E) n (gmrtvDT_pos n E))
      (unifDist (Fin (2 * gmrtvDT n E) → Bool))
    let D_y := mapDist (aghpBitGen (gmrtvDY n E) n (gmrtvDY_pos n E))
      (unifDist (Fin (2 * gmrtvDY n E) → Bool))
    ∀ h : ROCNF n,
      |expect (prodDist D_T D_y) (fun p => restrictExpect h p.1 p.2) -
        expect (unifDist (Fin n → Bool)) h.evalQ| ≤
      (1 : ℚ) / (8 * ((gmrtvR n E + 1 : Nat) : ℚ) * ((E + 1 : Nat) : ℚ)) := by
  intro D_T D_y h
  let tR := gmrtvTRound n E
  let BR := gmrtvBRound n E
  let G := gmrtvGExp n E
  let W₀ := gmrtvW0 n E
  let γ : ℚ := (1 : ℚ) / (2 : ℚ) ^ G
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_pow G 2 (by decide)) (by positivity)
  have hT := aghpBitGen_isEpsBiased (gmrtvDT n E) n (gmrtvDT_pos n E)
  have hy := aghpBitGen_isEpsBiased (gmrtvDY n E) n (gmrtvDY_pos n E)
  have hpres := gmrtv12_expectation_preservation (W₀ := W₀) (t_tail := tR)
    hT (by positivity) hy (by positivity) hγ0 hγ1 h
  -- Shorthands for the two AGHP biases.
  let δ_T : ℚ := (n : ℚ) / (2 : ℚ) ^ gmrtvDT n E
  let δ_y : ℚ := (n : ℚ) / (2 : ℚ) ^ gmrtvDY n E
  have hBR_eq : 2 * tR + 1 = BR := rfl
  have h1γ_eq : 1 / γ = (2 : ℚ) ^ G := by dsimp only [γ]; rw [one_div_one_div]
  have h1γ2_eq : 1 / γ ^ 2 = (2 : ℚ) ^ (2 * G) := by
    dsimp only [γ]; rw [one_div_pow, one_div_one_div, mul_comm, pow_mul, sq]
  have h1γ_le : (1 / γ) ≤ (1 / γ ^ 2) := by
    rw [h1γ_eq, h1γ2_eq]
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : G ≤ 2 * G)
  have hBR_pow : (BR : ℚ) ≤ (2 : ℚ) ^ BR := by exact_mod_cast nat_le_two_pow BR
  have hn_pow : (n : ℚ) ≤ (2 : ℚ) ^ Nat.clog 2 (n + 1) :=
    le_trans (by exact_mod_cast Nat.le_succ n) (rat_le_two_pow_clog2 (n + 1))
  -- Term 1: 3 * γ * taylorCap (BR + 1) ≤ 1 / 2^tR.
  have hterm_cap : 3 * γ * taylorCap (BR + 1) ≤ (1 : ℚ) / (2 : ℚ) ^ tR := by
    unfold taylorCap
    have hexp : 4 * (BR + 1) + 2 + tR + 2 ≤ G := by
      dsimp only [G, BR, gmrtvGExp, gmrtvBRound]; omega
    have hpow_le : (2 : ℚ) ^ (4 * (BR + 1) + 2) * (2 : ℚ) ^ tR * 4 ≤ (2 : ℚ) ^ G := by
      have h4 : (4 : ℚ) = (2 : ℚ) ^ 2 := by norm_num
      rw [h4, ← pow_add, ← pow_add]
      exact two_pow_le_two_pow_rat hexp
    dsimp only [γ]
    rw [mul_one_div, div_mul_eq_mul_div, div_le_div_iff₀ (two_pow_pos _) (two_pow_pos _)]
    set p : ℚ := (2 : ℚ) ^ (4 * (BR + 1) + 2) * (2 : ℚ) ^ tR
    have hp_pos : (0 : ℚ) < p := mul_pos (two_pow_pos _) (two_pow_pos _)
    have hrew : 3 * (2 : ℚ) ^ (4 * (BR + 1) + 2) * (2 : ℚ) ^ tR = 3 * p := by
      dsimp only [p]; ring
    rw [hrew, one_mul]
    linarith
  -- Term 2: δ_y * (BR * 2^W₀ + 1)^(4*BR + tR + 2) ≤ 1 / 2^tR.
  have hterm_nar : δ_y * ((BR * 2 ^ W₀ + 1 : Nat) : ℚ) ^ (4 * BR + tR + 2) ≤ (1 : ℚ) / (2 : ℚ) ^ tR := by
    have hbase_nat : BR * 2 ^ W₀ + 1 ≤ 2 ^ (BR + W₀ + 1) := by
      have h1 : BR ≤ 2 ^ BR := nat_le_two_pow BR
      have h2 : BR * 2 ^ W₀ ≤ 2 ^ BR * 2 ^ W₀ := Nat.mul_le_mul_right _ h1
      have h3 : 2 ^ BR * 2 ^ W₀ = 2 ^ (BR + W₀) := (Nat.pow_add 2 BR W₀).symm
      have h4 : 1 ≤ 2 ^ (BR + W₀) := Nat.one_le_pow _ 2 (by decide)
      rw [Nat.pow_succ]; omega
    exact rat_div_mul_pow_le_inv_two_pow
      (le_trans (Nat.le_succ n) (le_two_pow_clog2 (n + 1)))
      hbase_nat
      (by
        dsimp only [tR, BR, W₀, gmrtvDY, gmrtvBRound]
        rw [show 4 * (2 * gmrtvTRound n E + 1) + gmrtvTRound n E + 2 =
          9 * gmrtvTRound n E + 6 by omega]
        omega)
  -- Term 3: (2/γ^2 + 2/γ) * ((3/4)^W₀ + δ_T) * BR ≤ 1 / 2^tR.
  have hterm_wide_T : (2 / γ ^ 2 + 2 / γ) * (((3 / 4 : ℚ) ^ W₀ + δ_T) * (BR : ℚ)) ≤
      (1 : ℚ) / (2 : ℚ) ^ tR := by
    have h34 : (3 / 4 : ℚ) ^ W₀ ≤ (1 : ℚ) / (2 : ℚ) ^ (2 * G + tR + BR + 5) :=
      three_fourths_pow_three_mul_le (2 * G + tR + BR + 5)
    have hδT_le : δ_T ≤ (1 : ℚ) / (2 : ℚ) ^ (2 * G + tR + BR + 5) := by
      dsimp only [δ_T]
      have hdT_ge : Nat.clog 2 (n + 1) + (2 * G + tR + BR + 5) ≤ gmrtvDT n E := by
        dsimp only [G, tR, BR, gmrtvDT]; omega
      rw [div_le_div_iff₀ (two_pow_pos _) (two_pow_pos _)]
      calc
        (n : ℚ) * (2 : ℚ) ^ (2 * G + tR + BR + 5)
            ≤ (2 : ℚ) ^ Nat.clog 2 (n + 1) * (2 : ℚ) ^ (2 * G + tR + BR + 5) :=
              mul_le_mul_of_nonneg_right hn_pow (two_pow_nonneg _)
        _ = (2 : ℚ) ^ (Nat.clog 2 (n + 1) + (2 * G + tR + BR + 5)) := (pow_add _ _ _).symm
        _ ≤ 1 * (2 : ℚ) ^ gmrtvDT n E := by
              rw [one_mul]; exact two_pow_le_two_pow_rat hdT_ge
    have hcoef_le : 2 / γ ^ 2 + 2 / γ ≤ 4 * (2 : ℚ) ^ (2 * G) := by
      have : 2 / γ ^ 2 = 2 * (1 / γ ^ 2) := by ring
      have : 2 / γ = 2 * (1 / γ) := by ring
      linarith
    have hsum_le : ((3 / 4 : ℚ) ^ W₀ + δ_T) ≤ (2 : ℚ) / (2 : ℚ) ^ (2 * G + tR + BR + 5) := by
      have : (2 : ℚ) / (2 : ℚ) ^ (2 * G + tR + BR + 5) =
          (1 : ℚ) / (2 : ℚ) ^ (2 * G + tR + BR + 5) + (1 : ℚ) / (2 : ℚ) ^ (2 * G + tR + BR + 5) := by
        ring
      linarith
    have hδT_nn : (0 : ℚ) ≤ δ_T := div_nonneg (Nat.cast_nonneg n) (two_pow_nonneg _)
    have hsum_nn : (0 : ℚ) ≤ (3 / 4 : ℚ) ^ W₀ + δ_T :=
      add_nonneg (pow_nonneg (by norm_num) _) hδT_nn
    calc
      (2 / γ ^ 2 + 2 / γ) * (((3 / 4 : ℚ) ^ W₀ + δ_T) * (BR : ℚ))
          ≤ (4 * (2 : ℚ) ^ (2 * G)) * (((2 : ℚ) / (2 : ℚ) ^ (2 * G + tR + BR + 5)) * (2 : ℚ) ^ BR) := by
            refine mul_le_mul hcoef_le
              (mul_le_mul hsum_le hBR_pow (Nat.cast_nonneg BR)
                (div_nonneg (by norm_num) (two_pow_nonneg _)))
              (mul_nonneg hsum_nn (Nat.cast_nonneg BR))
              (mul_nonneg (by norm_num) (two_pow_nonneg _))
      _ = (8 : ℚ) / (2 : ℚ) ^ (tR + 5) := by
            have he : 2 * G + tR + BR + 5 = 2 * G + BR + (tR + 5) := by omega
            have hexp : (2 : ℚ) ^ (2 * G + tR + BR + 5) =
                (2 : ℚ) ^ (2 * G) * (2 : ℚ) ^ BR * (2 : ℚ) ^ (tR + 5) := by
              rw [he, pow_add, pow_add]
            have hne1 : (2 : ℚ) ^ (2 * G) ≠ 0 := ne_of_gt (two_pow_pos _)
            have hne2 : (2 : ℚ) ^ BR ≠ 0 := ne_of_gt (two_pow_pos _)
            have hne3 : (2 : ℚ) ^ (tR + 5) ≠ 0 := ne_of_gt (two_pow_pos _)
            rw [hexp]; field_simp [hne1, hne2, hne3]; ring
      _ ≤ (1 : ℚ) / (2 : ℚ) ^ tR := by
            rw [pow_add]
            have h25 : (2 : ℚ) ^ 5 = 32 := by norm_num
            rw [h25]
            have hpos : (0 : ℚ) < (2 : ℚ) ^ tR := two_pow_pos _
            rw [div_le_div_iff₀ (mul_pos hpos (by norm_num)) hpos]
            linarith
  -- Term 4: (1/γ^2) * (n^2 + 2*BR*n)*δ_y + (1/γ)*n*δ_y ≤ 1 / 2^tR.
  have hterm_wide_y : (1 / γ ^ 2) * (((n : ℚ) ^ 2 + 2 * (BR : ℚ) * (n : ℚ)) * δ_y) +
      (1 / γ) * ((n : ℚ) * δ_y) ≤ (1 : ℚ) / (2 : ℚ) ^ tR := by
    have hfac : ((n : ℚ) ^ 2 + 2 * (BR : ℚ) * (n : ℚ) + (n : ℚ)) ≤
        4 * (2 : ℚ) ^ (2 * Nat.clog 2 (n + 1) + BR) := by
      have h1 : (n : ℚ) ≤ (2 : ℚ) ^ (2 * Nat.clog 2 (n + 1)) := by
        have hle : Nat.clog 2 (n + 1) ≤ 2 * Nat.clog 2 (n + 1) := by omega
        exact le_trans hn_pow (two_pow_le_two_pow_rat hle)
      have h2 : (n : ℚ) ^ 2 ≤ (2 : ℚ) ^ (2 * Nat.clog 2 (n + 1)) := by
        rw [mul_comm, pow_mul, sq, sq]
        exact mul_le_mul hn_pow hn_pow (Nat.cast_nonneg n) (two_pow_nonneg _)
      have h3 : (1 : ℚ) ≤ (2 : ℚ) ^ BR := by exact_mod_cast Nat.one_le_pow BR 2 (by decide)
      have h4 : (2 : ℚ) ^ (2 * Nat.clog 2 (n + 1)) * (2 : ℚ) ^ BR =
          (2 : ℚ) ^ (2 * Nat.clog 2 (n + 1) + BR) := (pow_add _ _ _).symm
      have h5 : (BR : ℚ) * (n : ℚ) ≤ (2 : ℚ) ^ (2 * Nat.clog 2 (n + 1) + BR) := by
        rw [← h4, mul_comm]
        exact mul_le_mul h1 hBR_pow (Nat.cast_nonneg BR) (two_pow_nonneg _)
      have h6 : (n : ℚ) ^ 2 ≤ (2 : ℚ) ^ (2 * Nat.clog 2 (n + 1) + BR) := by
        have hle := mul_le_mul_of_nonneg_left h3 (two_pow_nonneg (2 * Nat.clog 2 (n + 1)))
        rw [mul_one, h4] at hle; exact le_trans h2 hle
      have h7 : (n : ℚ) ≤ (2 : ℚ) ^ (2 * Nat.clog 2 (n + 1) + BR) := by
        have hle := mul_le_mul_of_nonneg_left h3 (two_pow_nonneg (2 * Nat.clog 2 (n + 1)))
        rw [mul_one, h4] at hle; exact le_trans h1 hle
      linarith
    have hδy_le : δ_y ≤ (1 : ℚ) / (2 : ℚ) ^ (2 * Nat.clog 2 (n + 1) + 2 * G + tR + BR + 4) := by
      dsimp only [δ_y]
      have hdy_ge : Nat.clog 2 (n + 1) + (2 * Nat.clog 2 (n + 1) + 2 * G + tR + BR + 4) ≤
          gmrtvDY n E := by
        dsimp only [G, tR, BR, gmrtvDY]; omega
      rw [div_le_div_iff₀ (two_pow_pos _) (two_pow_pos _)]
      calc
        (n : ℚ) * (2 : ℚ) ^ (2 * Nat.clog 2 (n + 1) + 2 * G + tR + BR + 4)
            ≤ (2 : ℚ) ^ Nat.clog 2 (n + 1) *
                (2 : ℚ) ^ (2 * Nat.clog 2 (n + 1) + 2 * G + tR + BR + 4) :=
              mul_le_mul_of_nonneg_right hn_pow (two_pow_nonneg _)
        _ = (2 : ℚ) ^ (Nat.clog 2 (n + 1) + (2 * Nat.clog 2 (n + 1) + 2 * G + tR + BR + 4)) :=
              (pow_add _ _ _).symm
        _ ≤ 1 * (2 : ℚ) ^ gmrtvDY n E := by
              rw [one_mul]; exact two_pow_le_two_pow_rat hdy_ge
    have hδy_nn : (0 : ℚ) ≤ δ_y := div_nonneg (Nat.cast_nonneg n) (two_pow_nonneg _)
    have hcomb : (1 / γ ^ 2) * (((n : ℚ) ^ 2 + 2 * (BR : ℚ) * (n : ℚ)) * δ_y) +
        (1 / γ) * ((n : ℚ) * δ_y) ≤
        (1 / γ ^ 2) * (((n : ℚ) ^ 2 + 2 * (BR : ℚ) * (n : ℚ) + (n : ℚ)) * δ_y) := by
      have hnn : 0 ≤ (n : ℚ) * δ_y := mul_nonneg (Nat.cast_nonneg n) hδy_nn
      have := mul_le_mul_of_nonneg_right h1γ_le hnn
      linarith
    refine le_trans hcomb ?_
    rw [h1γ2_eq]
    calc
      (2 : ℚ) ^ (2 * G) * (((n : ℚ) ^ 2 + 2 * (BR : ℚ) * (n : ℚ) + (n : ℚ)) * δ_y)
          ≤ (2 : ℚ) ^ (2 * G) *
              ((4 * (2 : ℚ) ^ (2 * Nat.clog 2 (n + 1) + BR)) *
                ((1 : ℚ) / (2 : ℚ) ^ (2 * Nat.clog 2 (n + 1) + 2 * G + tR + BR + 4))) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul hfac hδy_le hδy_nn (mul_nonneg (by norm_num) (two_pow_nonneg _)))
              (two_pow_nonneg _)
      _ = (4 : ℚ) / (2 : ℚ) ^ (tR + 4) := by
            have he : 2 * Nat.clog 2 (n + 1) + 2 * G + tR + BR + 4 =
                2 * G + (2 * Nat.clog 2 (n + 1) + BR) + (tR + 4) := by omega
            have hexp : (2 : ℚ) ^ (2 * Nat.clog 2 (n + 1) + 2 * G + tR + BR + 4) =
                (2 : ℚ) ^ (2 * G) * (2 : ℚ) ^ (2 * Nat.clog 2 (n + 1) + BR) * (2 : ℚ) ^ (tR + 4) := by
              rw [he, pow_add, pow_add]
            have hne1 : (2 : ℚ) ^ (2 * G) ≠ 0 := ne_of_gt (two_pow_pos _)
            have hne2 : (2 : ℚ) ^ (2 * Nat.clog 2 (n + 1) + BR) ≠ 0 := ne_of_gt (two_pow_pos _)
            have hne3 : (2 : ℚ) ^ (tR + 4) ≠ 0 := ne_of_gt (two_pow_pos _)
            rw [hexp]; field_simp [hne1, hne2, hne3]
      _ ≤ (1 : ℚ) / (2 : ℚ) ^ tR := by
            rw [pow_add]
            have h24 : (2 : ℚ) ^ 4 = 16 := by norm_num
            rw [h24]
            have hpos : (0 : ℚ) < (2 : ℚ) ^ tR := two_pow_pos _
            rw [div_le_div_iff₀ (mul_pos hpos (by norm_num)) hpos]
            linarith
  -- Combine all 4 terms: total ≤ 8 / 2^tR ≤ 1 / (8 * (R + 1) * (E + 1)).
  have h8_le : (8 : ℚ) / (2 : ℚ) ^ tR ≤
      (1 : ℚ) / (8 * ((gmrtvR n E + 1 : Nat) : ℚ) * ((E + 1 : Nat) : ℚ)) := by
    have h64 : (64 * (gmrtvR n E + 1) * (E + 1) : ℚ) ≤ (2 : ℚ) ^ tR := by
      have hnat : 64 * (gmrtvR n E + 1) * (E + 1) ≤ 2 ^ tR :=
        le_trans (le_two_pow_clog2 _)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp only [tR, gmrtvTRound]; omega))
      exact_mod_cast hnat
    have hden_pos : (0 : ℚ) < 8 * ((gmrtvR n E + 1 : Nat) : ℚ) * ((E + 1 : Nat) : ℚ) := by
      have h1 : (0 : ℚ) < ((gmrtvR n E + 1 : Nat) : ℚ) := by exact_mod_cast Nat.succ_pos _
      have h2 : (0 : ℚ) < ((E + 1 : Nat) : ℚ) := by exact_mod_cast Nat.succ_pos _
      positivity
    rw [div_le_div_iff₀ (two_pow_pos _) hden_pos]
    push_cast at h64 ⊢
    linarith
  have hsum8 : (8 : ℚ) / (2 : ℚ) ^ tR =
      (4 : ℚ) / (2 : ℚ) ^ tR + (1 : ℚ) / (2 : ℚ) ^ tR +
      (1 : ℚ) / (2 : ℚ) ^ tR + (1 : ℚ) / (2 : ℚ) ^ tR + (1 : ℚ) / (2 : ℚ) ^ tR := by ring
  have hwide_split :
      (2 / γ ^ 2) * (((3 / 4 : ℚ) ^ W₀ + δ_T) * (BR : ℚ)) +
      (2 / γ) * (((3 / 4 : ℚ) ^ W₀ + δ_T) * (BR : ℚ)) =
      (2 / γ ^ 2 + 2 / γ) * (((3 / 4 : ℚ) ^ W₀ + δ_T) * (BR : ℚ)) := by ring
  have hpres' :
      |expect (prodDist D_T D_y) (fun p => restrictExpect h p.1 p.2) -
          expect (unifDist (Fin n → Bool)) h.evalQ| ≤
        (4 : ℚ) / (2 : ℚ) ^ tR + 3 * γ * taylorCap (BR + 1) +
        δ_y * ((BR * 2 ^ W₀ + 1 : Nat) : ℚ) ^ (4 * BR + tR + 2) +
        (2 / γ ^ 2) * (((3 / 4 : ℚ) ^ W₀ + δ_T) * (BR : ℚ)) +
        (1 / γ ^ 2) * (((n : ℚ) ^ 2 + 2 * (BR : ℚ) * (n : ℚ)) * δ_y) +
        (2 / γ) * (((3 / 4 : ℚ) ^ W₀ + δ_T) * (BR : ℚ)) +
        (1 / γ) * ((n : ℚ) * δ_y) := hpres
  linarith

/-- Base-case residual fooling bound for any bounded-width, bounded-weight `h : ROCNF n`
(`1 ≤ c.width ≤ gmrtvW n E` and `h.weight ≤ gmrtvBTop E`): expected base-case error after `R`
rounds is at most `3 / (16 * (E + 1))`. -/
theorem gmrtv12_base_case_bound (n E : Nat) (h : ROCNF n)
    (hne : ∀ c ∈ h.clauses, 1 ≤ c.width)
    (hW : ∀ c ∈ h.clauses, c.width ≤ gmrtvW n E)
    (hwt : h.weight ≤ (gmrtvBTop E : ℚ)) :
    let D_T := mapDist (aghpBitGen (gmrtvDT n E) n (gmrtvDT_pos n E))
      (unifDist (Fin (2 * gmrtvDT n E) → Bool))
    let D_y := mapDist (aghpBitGen (gmrtvDY n E) n (gmrtvDY_pos n E))
      (unifDist (Fin (2 * gmrtvDY n E) → Bool))
    let D_0 := mapDist (aghpBitGen (gmrtvD0 n E) n (gmrtvD0_pos n E))
      (unifDist (Fin (2 * gmrtvD0 n E) → Bool))
    expect (gmrtvCompRestrictDist (gmrtvR n E) D_T D_y) (fun ρ =>
        |probEvent D_0 (h.restrict ρ).eval -
          probEvent (unifDist (Fin n → Bool)) (h.restrict ρ).eval|) ≤
      (3 : ℚ) / (16 * ((E + 1 : Nat) : ℚ)) := by
  intro D_T D_y D_0
  have hT := aghpBitGen_isEpsBiased (gmrtvDT n E) n (gmrtvDT_pos n E)
  have hy := aghpBitGen_isEpsBiased (gmrtvDY n E) n (gmrtvDY_pos n E)
  have h0 := aghpBitGen_isEpsBiased (gmrtvD0 n E) n (gmrtvD0_pos n E)
  have hW_le2R : ∀ c ∈ h.clauses, c.width ≤ 2 ^ gmrtvR n E := fun c hc =>
    le_trans (hW c hc)
      (le_trans (le_two_pow_clog2 (gmrtvW n E))
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by unfold gmrtvR; omega)))
  have hsurv := gmrtv12_iter_expected_surviving_clauses_le (R := gmrtvR n E)
    hT (by positivity) hy (by positivity) h hW_le2R
  have hlen_n : h.clauses.length ≤ n := ROCNF.clauses_length_le_of_nonempty h hne
  have hn_pow : (n : ℚ) ≤ (2 : ℚ) ^ Nat.clog 2 (n + 1) :=
    le_trans (by exact_mod_cast Nat.le_succ n) (rat_le_two_pow_clog2 (n + 1))
  have hR_pow : (gmrtvR n E : ℚ) ≤ (2 : ℚ) ^ gmrtvR n E := by
    exact_mod_cast nat_le_two_pow (gmrtvR n E)
  have htail_le1 : (h.clauses.length : ℚ) * (gmrtvR n E : ℚ) *
      ((n : ℚ) / (2 : ℚ) ^ gmrtvDT n E + (n : ℚ) / (2 : ℚ) ^ gmrtvDY n E) ≤ 1 := by
    have hlen_q : (h.clauses.length : ℚ) ≤ (n : ℚ) := by exact_mod_cast hlen_n
    have h1 : (n : ℚ) * (gmrtvR n E : ℚ) * ((n : ℚ) / (2 : ℚ) ^ gmrtvDT n E) ≤ 1 / 2 := by
      have hdT_ge : 2 * Nat.clog 2 (n + 1) + gmrtvR n E + 1 ≤ gmrtvDT n E := by
        unfold gmrtvDT; omega
      rw [mul_div_assoc', div_le_div_iff₀ (two_pow_pos _) (by norm_num)]
      have hnn : (n : ℚ) * (gmrtvR n E : ℚ) ≤ (2 : ℚ) ^ Nat.clog 2 (n + 1) * (2 : ℚ) ^ gmrtvR n E :=
        mul_le_mul hn_pow hR_pow (Nat.cast_nonneg _) (two_pow_nonneg _)
      have hnn2 : (n : ℚ) * (gmrtvR n E : ℚ) * (n : ℚ) ≤
          (2 : ℚ) ^ Nat.clog 2 (n + 1) * (2 : ℚ) ^ gmrtvR n E * (2 : ℚ) ^ Nat.clog 2 (n + 1) :=
        mul_le_mul hnn hn_pow (Nat.cast_nonneg _) (mul_nonneg (two_pow_nonneg _) (two_pow_nonneg _))
      have hpow_eq : (2 : ℚ) ^ Nat.clog 2 (n + 1) * (2 : ℚ) ^ gmrtvR n E *
          (2 : ℚ) ^ Nat.clog 2 (n + 1) * 2 = (2 : ℚ) ^ (2 * Nat.clog 2 (n + 1) + gmrtvR n E + 1) := by
        rw [show 2 * Nat.clog 2 (n + 1) + gmrtvR n E + 1 =
          Nat.clog 2 (n + 1) + gmrtvR n E + Nat.clog 2 (n + 1) + 1 by omega]
        rw [pow_add, pow_add, pow_add, pow_one]
      have hge := two_pow_le_two_pow_rat hdT_ge
      linarith
    have h2 : (n : ℚ) * (gmrtvR n E : ℚ) * ((n : ℚ) / (2 : ℚ) ^ gmrtvDY n E) ≤ 1 / 2 := by
      have hdy_ge : 2 * Nat.clog 2 (n + 1) + gmrtvR n E + 1 ≤ gmrtvDY n E := by
        unfold gmrtvDY; omega
      rw [mul_div_assoc', div_le_div_iff₀ (two_pow_pos _) (by norm_num)]
      have hnn : (n : ℚ) * (gmrtvR n E : ℚ) ≤ (2 : ℚ) ^ Nat.clog 2 (n + 1) * (2 : ℚ) ^ gmrtvR n E :=
        mul_le_mul hn_pow hR_pow (Nat.cast_nonneg _) (two_pow_nonneg _)
      have hnn2 : (n : ℚ) * (gmrtvR n E : ℚ) * (n : ℚ) ≤
          (2 : ℚ) ^ Nat.clog 2 (n + 1) * (2 : ℚ) ^ gmrtvR n E * (2 : ℚ) ^ Nat.clog 2 (n + 1) :=
        mul_le_mul hnn hn_pow (Nat.cast_nonneg _) (mul_nonneg (two_pow_nonneg _) (two_pow_nonneg _))
      have hpow_eq : (2 : ℚ) ^ Nat.clog 2 (n + 1) * (2 : ℚ) ^ gmrtvR n E *
          (2 : ℚ) ^ Nat.clog 2 (n + 1) * 2 = (2 : ℚ) ^ (2 * Nat.clog 2 (n + 1) + gmrtvR n E + 1) := by
        rw [show 2 * Nat.clog 2 (n + 1) + gmrtvR n E + 1 =
          Nat.clog 2 (n + 1) + gmrtvR n E + Nat.clog 2 (n + 1) + 1 by omega]
        rw [pow_add, pow_add, pow_add, pow_one]
      have hge := two_pow_le_two_pow_rat hdy_ge
      linarith
    have hmul : (h.clauses.length : ℚ) * (gmrtvR n E : ℚ) *
        ((n : ℚ) / (2 : ℚ) ^ gmrtvDT n E + (n : ℚ) / (2 : ℚ) ^ gmrtvDY n E) ≤
        (n : ℚ) * (gmrtvR n E : ℚ) *
        ((n : ℚ) / (2 : ℚ) ^ gmrtvDT n E + (n : ℚ) / (2 : ℚ) ^ gmrtvDY n E) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hlen_q (Nat.cast_nonneg (gmrtvR n E)))
        (add_nonneg (div_nonneg (Nat.cast_nonneg n) (two_pow_nonneg (gmrtvDT n E)))
          (div_nonneg (Nat.cast_nonneg n) (two_pow_nonneg (gmrtvDY n E))))
    linarith
  have hE_len : expect (gmrtvCompRestrictDist (gmrtvR n E) D_T D_y)
      (fun ρ => ((h.restrict ρ).clauses.length : ℚ)) ≤ (3 * gmrtvBTop E + 1 : ℚ) := by
    linarith
  let M := gmrtvMBase E
  let tB := gmrtvTBase E
  have hM_pos : (0 : ℚ) < (M : ℚ) := by
    have : 0 < M := by unfold M gmrtvMBase gmrtvBTop; positivity
    exact_mod_cast this
  -- Base Bonferroni error on any residual formula with ≤ M clauses is ≤ 3 / (32 * (E + 1)) ≤ 2 / (16 * (E + 1)).
  have hbonf_err : (2 : ℚ) / (2 : ℚ) ^ tB +
      ((n : ℚ) / (2 : ℚ) ^ gmrtvD0 n E) * ((M + 1 : Nat) : ℚ) ^ (8 * tB + tB + 6) ≤
      (2 : ℚ) / (16 * ((E + 1 : Nat) : ℚ)) := by
    have h2tB : (2 : ℚ) / (2 : ℚ) ^ tB ≤ (1 : ℚ) / (16 * ((E + 1 : Nat) : ℚ)) := by
      have h32 : 32 * ((E + 1 : Nat) : ℚ) ≤ (2 : ℚ) ^ tB := by
        have hnat : 32 * (E + 1) ≤ 2 ^ tB :=
          le_trans (le_two_pow_clog2 _)
            (Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp only [tB, gmrtvTBase]; omega))
        exact_mod_cast hnat
      rw [div_le_div_iff₀ (two_pow_pos _) (by positivity)]
      linarith
    have htail0 : ((n : ℚ) / (2 : ℚ) ^ gmrtvD0 n E) * ((M + 1 : Nat) : ℚ) ^ (8 * tB + tB + 6) ≤
        (1 : ℚ) / (2 : ℚ) ^ tB := by
      exact rat_div_mul_pow_le_inv_two_pow
        (le_trans (Nat.le_succ n) (le_two_pow_clog2 (n + 1)))
        (le_two_pow_clog2 (M + 1))
        (by
          dsimp only [M, tB, gmrtvD0]
          rw [show 8 * gmrtvTBase E + gmrtvTBase E + 6 = 9 * gmrtvTBase E + 6 by omega]
          omega)
    have h1tB : (1 : ℚ) / (2 : ℚ) ^ tB ≤ (1 : ℚ) / (16 * ((E + 1 : Nat) : ℚ)) :=
      le_trans (div_le_div_of_nonneg_right (by norm_num) (two_pow_nonneg _)) h2tB
    have h21 : (2 : ℚ) / (16 * ((E + 1 : Nat) : ℚ)) =
        (1 : ℚ) / (16 * ((E + 1 : Nat) : ℚ)) + (1 : ℚ) / (16 * ((E + 1 : Nat) : ℚ)) := by ring
    linarith
  -- Pointwise Markov + Bonferroni bound for every ρ.
  have hpt : ∀ ρ : PRRestriction n,
      |probEvent D_0 (h.restrict ρ).eval -
        probEvent (unifDist (Fin n → Bool)) (h.restrict ρ).eval| ≤
      (2 : ℚ) / (16 * ((E + 1 : Nat) : ℚ)) + ((h.restrict ρ).clauses.length : ℚ) / (M : ℚ) := by
    intro ρ
    by_cases hle : (h.restrict ρ).clauses.length ≤ M
    · have hb := rocnf_bonferroni_epsBiased_fooling (M := M) (t := tB) h0
        (div_nonneg (Nat.cast_nonneg n) (two_pow_nonneg _)) (h.restrict ρ) hle
      have hnn : (0 : ℚ) ≤ ((h.restrict ρ).clauses.length : ℚ) / (M : ℚ) :=
        div_nonneg (Nat.cast_nonneg _) (le_of_lt hM_pos)
      linarith
    · push Not at hle
      have hge1 : (1 : ℚ) ≤ ((h.restrict ρ).clauses.length : ℚ) / (M : ℚ) := by
        rw [one_le_div hM_pos]; exact_mod_cast le_of_lt hle
      have hp1 := probEvent_nonneg D_0 (h.restrict ρ).eval
      have hp2 := probEvent_le_one D_0 (h.restrict ρ).eval
      have hu1 := probEvent_nonneg (unifDist (Fin n → Bool)) (h.restrict ρ).eval
      have hu2 := probEvent_le_one (unifDist (Fin n → Bool)) (h.restrict ρ).eval
      have habs1 : |probEvent D_0 (h.restrict ρ).eval -
          probEvent (unifDist (Fin n → Bool)) (h.restrict ρ).eval| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      have hnn : (0 : ℚ) ≤ (2 : ℚ) / (16 * ((E + 1 : Nat) : ℚ)) := by positivity
      linarith
  have hE_pt : expect (gmrtvCompRestrictDist (gmrtvR n E) D_T D_y) (fun ρ =>
      |probEvent D_0 (h.restrict ρ).eval -
        probEvent (unifDist (Fin n → Bool)) (h.restrict ρ).eval|) ≤
      (2 : ℚ) / (16 * ((E + 1 : Nat) : ℚ)) +
      (1 / (M : ℚ)) * expect (gmrtvCompRestrictDist (gmrtvR n E) D_T D_y)
        (fun ρ => ((h.restrict ρ).clauses.length : ℚ)) := by
    have hsum := Finset.sum_le_sum fun ρ (_ : ρ ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hpt ρ) ((gmrtvCompRestrictDist (gmrtvR n E) D_T D_y).nonneg ρ)
    have hrhs : expect (gmrtvCompRestrictDist (gmrtvR n E) D_T D_y) (fun ρ =>
        (2 : ℚ) / (16 * ((E + 1 : Nat) : ℚ)) + ((h.restrict ρ).clauses.length : ℚ) / (M : ℚ)) =
        (2 : ℚ) / (16 * ((E + 1 : Nat) : ℚ)) +
        (1 / (M : ℚ)) * expect (gmrtvCompRestrictDist (gmrtvR n E) D_T D_y)
          (fun ρ => ((h.restrict ρ).clauses.length : ℚ)) := by
      have hrew : (fun ρ => ((h.restrict ρ).clauses.length : ℚ) / (M : ℚ)) =
          fun ρ => (1 / (M : ℚ)) * ((h.restrict ρ).clauses.length : ℚ) := by
        funext ρ; ring
      rw [expect_add, expect_const, hrew, expect_mul_const]
    exact le_trans hsum (le_of_eq hrhs)
  have hmarkov : (1 / (M : ℚ)) * expect (gmrtvCompRestrictDist (gmrtvR n E) D_T D_y)
      (fun ρ => ((h.restrict ρ).clauses.length : ℚ)) ≤ (1 : ℚ) / (16 * ((E + 1 : Nat) : ℚ)) := by
    calc
      (1 / (M : ℚ)) * expect (gmrtvCompRestrictDist (gmrtvR n E) D_T D_y)
          (fun ρ => ((h.restrict ρ).clauses.length : ℚ))
          ≤ (1 / (M : ℚ)) * (3 * gmrtvBTop E + 1 : ℚ) :=
            mul_le_mul_of_nonneg_left hE_len (div_nonneg zero_le_one (le_of_lt hM_pos))
      _ = (1 : ℚ) / (16 * ((E + 1 : Nat) : ℚ)) := by
            have hM_eq : (M : ℚ) = (3 * gmrtvBTop E + 1 : ℚ) * (16 * ((E + 1 : Nat) : ℚ)) := by
              dsimp only [M, gmrtvMBase]; push_cast; ring
            rw [hM_eq]
            have hne1 : (3 * gmrtvBTop E + 1 : ℚ) ≠ 0 := by positivity
            have hne2 : (16 * ((E + 1 : Nat) : ℚ)) ≠ 0 := by positivity
            field_simp [hne1, hne2]
  have h32 : (3 : ℚ) / (16 * ((E + 1 : Nat) : ℚ)) =
      (2 : ℚ) / (16 * ((E + 1 : Nat) : ℚ)) + (1 : ℚ) / (16 * ((E + 1 : Nat) : ℚ)) := by ring
  linarith

/-- **Flagship GMRTV (`2012`) `ROCNF` PRG Theorem (`gmrtv12_rocnf_prg_theorem`):**
For EVERY input length `n`, EVERY inverse-error parameter `1 ≤ E`, and EVERY read-once CNF
`f : ROCNF n`, the explicit generator `gmrtvROCNFPRG n E` fools `f` within error `1 / E`. -/
theorem gmrtv12_rocnf_prg_theorem (n E : Nat) (hE : 1 ≤ E) (f : ROCNF n) :
    |probEvent (gmrtvROCNFDist n E) f.eval -
        probEvent (unifDist (Fin n → Bool)) f.eval| ≤
      (1 : ℚ) / (E : ℚ) := by
  let D_T := mapDist (aghpBitGen (gmrtvDT n E) n (gmrtvDT_pos n E))
    (unifDist (Fin (2 * gmrtvDT n E) → Bool))
  let D_y := mapDist (aghpBitGen (gmrtvDY n E) n (gmrtvDY_pos n E))
    (unifDist (Fin (2 * gmrtvDY n E) → Bool))
  let D_0 := mapDist (aghpBitGen (gmrtvD0 n E) n (gmrtvD0_pos n E))
    (unifDist (Fin (2 * gmrtvD0 n E) → Bool))
  have hdist_eq : gmrtvROCNFDist n E = gmrtvIterDist (gmrtvR n E) D_T D_y D_0 :=
    gmrtvIterBitGen_dist_eq n (gmrtvR n E) (gmrtvDT n E) (gmrtvDY n E) (gmrtvD0 n E)
      (gmrtvDT_pos n E) (gmrtvDY_pos n E) (gmrtvD0_pos n E)
  rw [hdist_eq]
  have hE1_le : (1 : ℚ) / ((E + 1 : Nat) : ℚ) ≤ (1 : ℚ) / (E : ℚ) := by
    have hEpos : (0 : ℚ) < (E : ℚ) := by exact_mod_cast hE
    exact one_div_le_one_div_of_le hEpos (by exact_mod_cast Nat.le_succ E)
  -- Step 0: Handle empty clause (constant false).
  by_cases hemp : ∃ c ∈ f.clauses, c.width = 0
  · obtain ⟨c, hc, hw0⟩ := hemp
    have hnil : c.lits = [] := List.eq_nil_of_length_eq_zero hw0
    have hfalse : ∀ x : Fin n → Bool, f.eval x = false := fun x => by
      unfold ROCNF.eval; rw [List.all_eq_false]
      exact ⟨c, hc, by simp [ROClause.eval, hnil]⟩
    have hP0 : ∀ P : Dist (Fin n → Bool), probEvent P f.eval = 0 := fun P => by
      rw [probEvent_eq_expect_ite]; unfold expect; simp [hfalse]
    rw [hP0, hP0, sub_self, abs_zero]
    positivity
  · push Not at hemp
    have hne : ∀ c ∈ f.clauses, 1 ≤ c.width := fun c hc => Nat.pos_of_ne_zero (hemp c hc)
    -- Step 1: Helper bounding any bounded-width, bounded-weight ROCNF h within 5 / (16 * (E + 1)).
    have hfool_bw : ∀ h : ROCNF n,
        (∀ c ∈ h.clauses, 1 ≤ c.width) →
        (∀ c ∈ h.clauses, c.width ≤ gmrtvW n E) →
        h.weight ≤ (gmrtvBTop E : ℚ) →
        |probEvent (gmrtvIterDist (gmrtvR n E) D_T D_y D_0) h.eval -
          probEvent (unifDist (Fin n → Bool)) h.eval| ≤
        (5 : ℚ) / (16 * ((E + 1 : Nat) : ℚ)) := by
      intro h hne_h hW_h hwt_h
      have htel := gmrtv12_iter_error_telescoping (R := gmrtvR n E) (D_0 := D_0)
        (gmrtv12_single_round_bound n E) h
      have hbase := gmrtv12_base_case_bound n E h hne_h hW_h hwt_h
      have hR_term : (gmrtvR n E : ℚ) *
          ((1 : ℚ) / (8 * ((gmrtvR n E + 1 : Nat) : ℚ) * ((E + 1 : Nat) : ℚ))) ≤
          (2 : ℚ) / (16 * ((E + 1 : Nat) : ℚ)) := by
        have hRle : (gmrtvR n E : ℚ) ≤ ((gmrtvR n E + 1 : Nat) : ℚ) := by
          exact_mod_cast Nat.le_succ _
        have hpos1 : (0 : ℚ) < 8 * ((gmrtvR n E + 1 : Nat) : ℚ) * ((E + 1 : Nat) : ℚ) := by
          positivity
        have hpos2 : (0 : ℚ) < 16 * ((E + 1 : Nat) : ℚ) := by positivity
        rw [mul_one_div, div_le_div_iff₀ hpos1 hpos2]
        nlinarith [show (0 : ℚ) < ((E + 1 : Nat) : ℚ) by positivity]
      have h5 : (5 : ℚ) / (16 * ((E + 1 : Nat) : ℚ)) =
          (2 : ℚ) / (16 * ((E + 1 : Nat) : ℚ)) + (3 : ℚ) / (16 * ((E + 1 : Nat) : ℚ)) := by ring
      linarith
    -- Step 2: Top-level width truncation at W = gmrtvW n E.
    let fNar := filterClauses f (fun c => decide (c.width < gmrtvW n E))
    have hne_nar : ∀ c ∈ fNar.clauses, 1 ≤ c.width := fun c hc => hne c (List.mem_filter.mp hc).1
    have hW_nar : ∀ c ∈ fNar.clauses, c.width ≤ gmrtvW n E := fun c hc => by
      have hmem := (List.mem_filter.mp hc).2
      exact le_of_lt (of_decide_eq_true hmem)
    -- gmrtvIterDist is δ_top-biased for δ_top = 1 / (32 * (n + 1) * (E + 1)).
    let δ_top : ℚ := (1 : ℚ) / (32 * ((n + 1 : Nat) : ℚ) * ((E + 1 : Nat) : ℚ))
    have hn_pow : (n : ℚ) ≤ (2 : ℚ) ^ Nat.clog 2 (n + 1) :=
      le_trans (by exact_mod_cast Nat.le_succ n) (rat_le_two_pow_clog2 (n + 1))
    have hA_pos : 0 < 32 * (n + 1) * (E + 1) :=
      Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos n)) (Nat.succ_pos E)
    have hA_cast : ((32 * (n + 1) * (E + 1) : Nat) : ℚ) =
        32 * ((n + 1 : Nat) : ℚ) * ((E + 1 : Nat) : ℚ) := by push_cast; rfl
    have hδy_top : (n : ℚ) / (2 : ℚ) ^ gmrtvDY n E ≤ δ_top := by
      have h2 : 32 * (E + 1) ≤ 2 ^ gmrtvTRound n E := by
        have ha : 32 * (E + 1) ≤ 64 * (gmrtvR n E + 1) * (E + 1) :=
          Nat.mul_le_mul_right (E + 1) (by omega)
        exact le_trans ha (le_trans (le_two_pow_clog2 _)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by unfold gmrtvTRound; omega)))
      have h32 : 32 * (n + 1) * (E + 1) ≤ 2 ^ (Nat.clog 2 (n + 1) + gmrtvTRound n E) := by
        rw [show 32 * (n + 1) * (E + 1) = (n + 1) * (32 * (E + 1)) by ring, Nat.pow_add]
        exact Nat.mul_le_mul (le_two_pow_clog2 (n + 1)) h2
      have hd_ge : Nat.clog 2 (n + 1) + (Nat.clog 2 (n + 1) + gmrtvTRound n E) ≤ gmrtvDY n E := by
        unfold gmrtvDY; omega
      have hbd := rat_div_le_inv_nat_of_pow (n := n) (A := 32 * (n + 1) * (E + 1))
        (d := gmrtvDY n E) hA_pos (le_trans (Nat.le_succ n) (le_two_pow_clog2 (n + 1))) h32 hd_ge
      rwa [hA_cast] at hbd
    have hδ0_top : (n : ℚ) / (2 : ℚ) ^ gmrtvD0 n E ≤ δ_top := by
      have h2 : 32 * (E + 1) ≤ 2 ^ gmrtvTBase E :=
        le_trans (le_two_pow_clog2 _)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by unfold gmrtvTBase; omega))
      have h32 : 32 * (n + 1) * (E + 1) ≤ 2 ^ (Nat.clog 2 (n + 1) + gmrtvTBase E) := by
        rw [show 32 * (n + 1) * (E + 1) = (n + 1) * (32 * (E + 1)) by ring, Nat.pow_add]
        exact Nat.mul_le_mul (le_two_pow_clog2 (n + 1)) h2
      have hd_ge : Nat.clog 2 (n + 1) + (Nat.clog 2 (n + 1) + gmrtvTBase E) ≤ gmrtvD0 n E := by
        unfold gmrtvD0; omega
      have hbd := rat_div_le_inv_nat_of_pow (n := n) (A := 32 * (n + 1) * (E + 1))
        (d := gmrtvD0 n E) hA_pos (le_trans (Nat.le_succ n) (le_two_pow_clog2 (n + 1))) h32 hd_ge
      rwa [hA_cast] at hbd
    have hy_top : IsEpsBiased D_y δ_top := fun S hS =>
      le_trans (aghpBitGen_isEpsBiased (gmrtvDY n E) n (gmrtvDY_pos n E) S hS) hδy_top
    have h0_top : IsEpsBiased D_0 δ_top := fun S hS =>
      le_trans (aghpBitGen_isEpsBiased (gmrtvD0 n E) n (gmrtvD0_pos n E) S hS) hδ0_top
    have hiter_top : IsEpsBiased (gmrtvIterDist (gmrtvR n E) D_T D_y D_0) δ_top :=
      gmrtvIterDist_isEpsBiased (gmrtvR n E) D_T hy_top h0_top (by positivity)
    have hdrop_D := rocnf_drop_wide_error (W := gmrtvW n E) hiter_top (by positivity) f
    have hdrop_U := rocnf_drop_wide_error (W := gmrtvW n E) (unifDist_isEpsBiased_zero n) (le_refl 0) f
    have hlen_f : (f.clauses.length : ℚ) ≤ ((n + 1 : Nat) : ℚ) := by
      exact_mod_cast le_trans (ROCNF.clauses_length_le_of_nonempty f hne) (Nat.le_succ n)
    have hW_bd : (f.clauses.length : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ gmrtvW n E) ≤
        (1 : ℚ) / (16 * ((E + 1 : Nat) : ℚ)) := by
      have h16 : (16 * ((n + 1 : Nat) : ℚ) * ((E + 1 : Nat) : ℚ)) ≤ (2 : ℚ) ^ gmrtvW n E := by
        have hnat : 16 * (n + 1) * (E + 1) ≤ 2 ^ gmrtvW n E :=
          le_trans (le_two_pow_clog2 _)
            (Nat.pow_le_pow_right (by decide : 0 < 2) (by unfold gmrtvW; omega))
        exact_mod_cast hnat
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [show (0 : ℚ) < 16 * ((E + 1 : Nat) : ℚ) by positivity]
    have hδ_bd : (f.clauses.length : ℚ) * δ_top ≤ (1 : ℚ) / (16 * ((E + 1 : Nat) : ℚ)) := by
      dsimp only [δ_top]
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [show (0 : ℚ) < ((E + 1 : Nat) : ℚ) by positivity]
    have hdrop_D_bd : |probEvent (gmrtvIterDist (gmrtvR n E) D_T D_y D_0) f.eval -
        probEvent (gmrtvIterDist (gmrtvR n E) D_T D_y D_0) fNar.eval| ≤
        (2 : ℚ) / (16 * ((E + 1 : Nat) : ℚ)) := by
      have h2 : (2 : ℚ) / (16 * ((E + 1 : Nat) : ℚ)) =
          (1 : ℚ) / (16 * ((E + 1 : Nat) : ℚ)) + (1 : ℚ) / (16 * ((E + 1 : Nat) : ℚ)) := by ring
      linarith
    have hdrop_U_bd : |probEvent (unifDist (Fin n → Bool)) f.eval -
        probEvent (unifDist (Fin n → Bool)) fNar.eval| ≤
        (1 : ℚ) / (16 * ((E + 1 : Nat) : ℚ)) := by
      simp only [add_zero] at hdrop_U; linarith
    -- Step 3: Fool fNar (either weight ≤ B_top directly, or minimal prefix truncation).
    have hfool_nar : |probEvent (gmrtvIterDist (gmrtvR n E) D_T D_y D_0) fNar.eval -
        probEvent (unifDist (Fin n → Bool)) fNar.eval| ≤
        (6 : ℚ) / (16 * ((E + 1 : Nat) : ℚ)) := by
      by_cases hwt_nar : fNar.weight ≤ (gmrtvBTop E : ℚ)
      · have hb := hfool_bw fNar hne_nar hW_nar hwt_nar
        have h6 : (6 : ℚ) / (16 * ((E + 1 : Nat) : ℚ)) =
            (5 : ℚ) / (16 * ((E + 1 : Nat) : ℚ)) + (1 : ℚ) / (16 * ((E + 1 : Nat) : ℚ)) := by ring
        have hpos : (0 : ℚ) ≤ (1 : ℚ) / (16 * ((E + 1 : Nat) : ℚ)) := by positivity
        linarith
      · push Not at hwt_nar
        have hge2t : 2 * (gmrtvTTop E : ℚ) ≤ fNar.weight := by
          have : (gmrtvBTop E : ℚ) = 2 * (gmrtvTTop E : ℚ) + 1 := by
            unfold gmrtvBTop; push_cast; ring
          linarith
        obtain ⟨f', hlo, hhi, _, hmem', hmon⟩ :=
          rocnf_prefix_of_weight_ge fNar hne_nar (by positivity) hge2t
        have hne' : ∀ c ∈ f'.clauses, 1 ≤ c.width := fun c hc => hne_nar c (hmem' c hc)
        have hW' : ∀ c ∈ f'.clauses, c.width ≤ gmrtvW n E := fun c hc => hW_nar c (hmem' c hc)
        have hwt' : f'.weight ≤ (gmrtvBTop E : ℚ) := by
          have : (gmrtvBTop E : ℚ) = 2 * (gmrtvTTop E : ℚ) + 1 := by
            unfold gmrtvBTop; push_cast; ring
          linarith
        have hb' := hfool_bw f' hne' hW' hwt'
        have hU_f' : probEvent (unifDist (Fin n → Bool)) f'.eval ≤
            (1 : ℚ) / (16 * ((E + 1 : Nat) : ℚ)) := by
          rw [probEvent_eq_expect_ite]
          have h1 := rocnf_expect_unif_le_inv_two_pow_of_weight f' hne' hlo
          have h16 : (16 * ((E + 1 : Nat) : ℚ)) ≤ (2 : ℚ) ^ gmrtvTTop E := by
            have hnat : 16 * (E + 1) ≤ 2 ^ gmrtvTTop E :=
              le_trans (le_two_pow_clog2 _)
                (Nat.pow_le_pow_right (by decide : 0 < 2) (by unfold gmrtvTTop; omega))
            exact_mod_cast hnat
          exact le_trans h1 (one_div_le_one_div_of_le (by positivity) h16)
        have hle_D : probEvent (gmrtvIterDist (gmrtvR n E) D_T D_y D_0) fNar.eval ≤
            probEvent (gmrtvIterDist (gmrtvR n E) D_T D_y D_0) f'.eval := by
          rw [probEvent_eq_expect_ite, probEvent_eq_expect_ite]
          exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hmon x)
            ((gmrtvIterDist (gmrtvR n E) D_T D_y D_0).nonneg x)
        have hle_U : probEvent (unifDist (Fin n → Bool)) fNar.eval ≤
            probEvent (unifDist (Fin n → Bool)) f'.eval := by
          rw [probEvent_eq_expect_ite, probEvent_eq_expect_ite]
          exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hmon x)
            ((unifDist _).nonneg x)
        have hD_nn := probEvent_nonneg (gmrtvIterDist (gmrtvR n E) D_T D_y D_0) fNar.eval
        have hU_nn := probEvent_nonneg (unifDist (Fin n → Bool)) fNar.eval
        have h6 : (6 : ℚ) / (16 * ((E + 1 : Nat) : ℚ)) =
            (5 : ℚ) / (16 * ((E + 1 : Nat) : ℚ)) + (1 : ℚ) / (16 * ((E + 1 : Nat) : ℚ)) := by ring
        rw [abs_le] at hb' ⊢
        constructor <;> linarith
    -- Step 4: Grand total error ≤ (2 + 6 + 1) / (16 * (E + 1)) = 9 / (16 * (E + 1)) ≤ 1 / E.
    have h9_le : (9 : ℚ) / (16 * ((E + 1 : Nat) : ℚ)) ≤ (1 : ℚ) / ((E + 1 : Nat) : ℚ) := by
      have hpos : (0 : ℚ) < ((E + 1 : Nat) : ℚ) := by positivity
      rw [div_le_div_iff₀ (by positivity) hpos]
      linarith
    have hsum9 : (9 : ℚ) / (16 * ((E + 1 : Nat) : ℚ)) =
        (2 : ℚ) / (16 * ((E + 1 : Nat) : ℚ)) +
        (6 : ℚ) / (16 * ((E + 1 : Nat) : ℚ)) +
        (1 : ℚ) / (16 * ((E + 1 : Nat) : ℚ)) := by ring
    rw [abs_le] at hdrop_D_bd hdrop_U_bd hfool_nar ⊢
    constructor <;> linarith

/-- **Flagship GMRTV (`2012`) `RODNF` PRG Theorem (`gmrtv12_rodnf_prg_theorem`):**
By De Morgan duality (`rodnf_deMorgan_rocnf`), the exact same explicit generator `gmrtvROCNFPRG n E`
fools EVERY read-once DNF `g : RODNF n` within error `1 / E`. -/
theorem gmrtv12_rodnf_prg_theorem (n E : Nat) (hE : 1 ≤ E) (g : RODNF n) :
    |probEvent (gmrtvROCNFDist n E) g.eval -
        probEvent (unifDist (Fin n → Bool)) g.eval| ≤
      (1 : ℚ) / (E : ℚ) := by
  have hcomp : ∀ P : Dist (Fin n → Bool),
      probEvent P g.eval = 1 - probEvent P g.toROCNF.eval := by
    intro P
    rw [probEvent_eq_expect_ite, probEvent_eq_expect_ite]
    have hsum1 : (1 : ℚ) = expect P (fun _ => 1) := (expect_const P 1).symm
    conv_rhs => arg 1; rw [hsum1]
    unfold expect
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only
    have hdm := rodnf_deMorgan_rocnf g x
    rw [← hdm]
    cases g.eval x <;> simp
  rw [hcomp (gmrtvROCNFDist n E), hcomp (unifDist (Fin n → Bool))]
  have hrew : (1 - probEvent (gmrtvROCNFDist n E) g.toROCNF.eval) -
      (1 - probEvent (unifDist (Fin n → Bool)) g.toROCNF.eval) =
      -(probEvent (gmrtvROCNFDist n E) g.toROCNF.eval -
        probEvent (unifDist (Fin n → Bool)) g.toROCNF.eval) := by ring
  rw [hrew, abs_neg]
  exact gmrtv12_rocnf_prg_theorem n E hE g.toROCNF

end MainPRGTheorem

/-! ## Section 3: Explicit Seed-Length Upper Bound & Strictly Sub-`(log₂ n)²` Separation -/

section SeedLengthAnalysis

/-- Subadditivity of `Nat.clog 2` for products: `Nat.clog 2 (a * b) ≤ Nat.clog 2 a + Nat.clog 2 b`. -/
theorem clog2_mul_le (a b : Nat) : Nat.clog 2 (a * b) ≤ Nat.clog 2 a + Nat.clog 2 b := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2), Nat.pow_add]
  exact Nat.mul_le_mul (le_two_pow_clog2 a) (le_two_pow_clog2 b)

/-- `Nat.clog 2 (a + b) ≤ Nat.clog 2 (max a b) + 1` for all `a, b : Nat`. -/
theorem clog2_add_le (a b : Nat) : Nat.clog 2 (a + b) ≤ Nat.clog 2 (max a b) + 1 := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2), Nat.pow_succ]
  have hm := le_two_pow_clog2 (max a b)
  omega

/-- Elementary polynomial-vs-exponential bound: `t ^ 3 < 2 ^ (t - 1)` for all `t ≥ 16`. -/
theorem cube_lt_two_pow_pred {t : Nat} (ht : 16 ≤ t) : t ^ 3 < 2 ^ (t - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction k with
  | zero => decide
  | succ k ih =>
      have heq : 16 + (k + 1) - 1 = (16 + k - 1) + 1 := by omega
      rw [heq, Nat.pow_succ]
      have hstep : (16 + (k + 1)) ^ 3 ≤ 2 * (16 + k) ^ 3 := by
        set m := 16 + k
        have hm : 16 ≤ m := by omega
        have hrew : (16 + (k + 1)) ^ 3 = m ^ 3 + 3 * m ^ 2 + 3 * m + 1 := by
          rw [show 16 + (k + 1) = m + 1 by omega]; ring
        have h4m2 : 4 * m ^ 2 ≤ m ^ 3 := by
          rw [show m ^ 3 = m * m ^ 2 by ring]; exact Nat.mul_le_mul_right _ (by omega)
        have h3m : 3 * m + 1 ≤ m ^ 2 := by
          rw [sq]; have : 4 * m ≤ m * m := Nat.mul_le_mul_right _ (by omega); omega
        omega
      exact lt_of_le_of_lt hstep
        (by rw [mul_comm]; exact Nat.mul_lt_mul_of_pos_right (ih (by omega)) (by decide))

/-- **Explicit Seed-Length Bound (`gmrtvROCNFSeedLen_explicit_bound`):**
Letting `L := Nat.clog 2 (n + 1)` and `cE := Nat.clog 2 (E + 1)`, the seed length
`gmrtvROCNFSeedLen n E` satisfies an explicit closed-form bound of order
`O(R * (L + (cE + Nat.clog 2 (R + 1))²))` with `R = O(log(L + cE))`. -/
theorem gmrtvROCNFSeedLen_explicit_bound (n E : Nat) :
    let L := Nat.clog 2 (n + 1)
    let cE := Nat.clog 2 (E + 1)
    let R := gmrtvR n E
    let tR := gmrtvTRound n E
    gmrtvW n E ≤ L + cE + 5 ∧
    R ≤ Nat.clog 2 (L + cE + 5) + 1 ∧
    tR ≤ Nat.clog 2 (R + 1) + cE + 7 ∧
    gmrtvROCNFSeedLen n E ≤
      R * (10 * L + 1600 * (tR + 3) ^ 2 + 4 * R + 600) +
      (4 * L + 120 * (cE + 12) ^ 2 + 200) := by
  intro L cE R tR
  have hW : gmrtvW n E ≤ L + cE + 5 := by
    unfold gmrtvW
    have h1 := clog2_mul_le (16 * (n + 1)) (E + 1)
    have h2 := clog2_mul_le 16 (n + 1)
    have h16 : Nat.clog 2 16 = 4 := by decide
    omega
  have hR : R ≤ Nat.clog 2 (L + cE + 5) + 1 := by
    dsimp only [R]; unfold gmrtvR
    exact Nat.add_le_add_right (Nat.clog_mono_right 2 hW) 1
  have htR : tR ≤ Nat.clog 2 (R + 1) + cE + 7 := by
    dsimp only [tR, R]; unfold gmrtvTRound
    have h1 := clog2_mul_le (64 * (gmrtvR n E + 1)) (E + 1)
    have h2 := clog2_mul_le 64 (gmrtvR n E + 1)
    have h64 : Nat.clog 2 64 = 6 := by decide
    omega
  refine ⟨hW, hR, htR, ?_⟩
  -- Bound 2 * d_T + 2 * d_y.
  have hBR : gmrtvBRound n E = 2 * tR + 1 := rfl
  have hG : gmrtvGExp n E = 9 * tR + 15 := rfl
  have hW0 : gmrtvW0 n E = 63 * tR + 108 := by
    unfold gmrtvW0; rw [hG, hBR]; omega
  have hDT_bd : 2 * gmrtvDT n E ≤ 4 * L + 42 * tR + 2 * R + 78 := by
    unfold gmrtvDT; rw [hG, hBR]; omega
  have hDY_bd : 2 * gmrtvDY n E ≤ 6 * L + 1500 * (tR + 3) ^ 2 + 2 * R + 200 := by
    unfold gmrtvDY; rw [hG, hBR, hW0]
    have hquad : 2 * ((9 * tR + 6) * (2 * tR + 1 + (63 * tR + 108) + 1)) ≤ 1400 * (tR + 3) ^ 2 := by
      nlinarith
    nlinarith
  -- Bound 2 * d_0.
  have htT : gmrtvTTop E ≤ cE + 5 := by
    unfold gmrtvTTop
    have h1 := clog2_mul_le 16 (E + 1)
    have h16 : Nat.clog 2 16 = 4 := by decide
    omega
  have htB : gmrtvTBase E ≤ cE + 6 := by
    unfold gmrtvTBase
    have h1 := clog2_mul_le 32 (E + 1)
    have h32 : Nat.clog 2 32 = 5 := by decide
    omega
  have hMB_clog : Nat.clog 2 (gmrtvMBase E + 1) ≤ 2 * cE + 15 := by
    have hBTop : gmrtvBTop E ≤ 2 * cE + 11 := by unfold gmrtvBTop; omega
    have hle1 : gmrtvMBase E + 1 ≤ 128 * (cE + 6) * (E + 1) := by
      unfold gmrtvMBase
      have h1 : 3 * gmrtvBTop E + 1 ≤ 6 * cE + 34 := by omega
      have h2 : (3 * gmrtvBTop E + 1) * 16 ≤ 128 * (cE + 6) - 1 := by omega
      have h3 : (3 * gmrtvBTop E + 1) * 16 * (E + 1) + 1 ≤ 128 * (cE + 6) * (E + 1) := by
        nlinarith
      exact h3
    have hc1 := Nat.clog_mono_right 2 hle1
    have hc2 := clog2_mul_le (128 * (cE + 6)) (E + 1)
    have hc3 := clog2_mul_le 128 (cE + 6)
    have h128 : Nat.clog 2 128 = 7 := by decide
    have hclog_tight : Nat.clog 2 (cE + 6) ≤ cE + 3 := by
      rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
      have h8 : 2 ^ (cE + 3) = 8 * 2 ^ cE := by rw [Nat.pow_add]; ring
      have hge := nat_le_two_pow cE
      have h1 : 1 ≤ 2 ^ cE := Nat.one_le_pow cE 2 (by decide)
      omega
    omega
  have hD0_bd : 2 * gmrtvD0 n E ≤ 4 * L + 120 * (cE + 12) ^ 2 + 200 := by
    unfold gmrtvD0
    have hprod : 2 * ((9 * gmrtvTBase E + 6) * Nat.clog 2 (gmrtvMBase E + 1)) ≤
        100 * (cE + 12) ^ 2 := by
      nlinarith
    nlinarith
  unfold gmrtvROCNFSeedLen gmrtvSeedLen
  have hround_bd : 2 * gmrtvDT n E + 2 * gmrtvDY n E ≤
      10 * L + 1600 * (tR + 3) ^ 2 + 4 * R + 600 := by
    nlinarith
  have hRmul := Nat.mul_le_mul_left R hround_bd
  dsimp only [R] at hRmul ⊢
  omega

/-- **Strictly Sub-`(log₂ n)²` Seed Length Separation (`gmrtvROCNFSeedLen_beats_log_sq`):**
For EVERY fixed inverse-error parameter `E ≥ 1`, there exists an explicit threshold `N₀` such that
for all `n ≥ N₀`, `gmrtvROCNFSeedLen n E < (Nat.clog 2 n) ^ 2` — unconditionally beating Nisan's
`O(log² n)` seed barrier for read-once CNFs and DNFs. -/
theorem gmrtvROCNFSeedLen_beats_log_sq (E : Nat) :
    ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → gmrtvROCNFSeedLen n E < (Nat.clog 2 n) ^ 2 := by
  let cE := Nat.clog 2 (E + 1)
  let K : Nat := 10000 * (cE + 20) ^ 2
  refine ⟨2 ^ (2 ^ K), fun n hn => ?_⟩
  have hK_ge10000 : 10000 ≤ K := by
    have hsq : 1 ≤ (cE + 20) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by omega : 1 ≤ cE + 20) (by omega : 1 ≤ cE + 20)
    dsimp only [K]; exact le_trans (by omega : 10000 ≤ 10000 * 1) (Nat.mul_le_mul_left 10000 hsq)
  have hK_ge_cE : 120 * (cE + 12) ^ 2 + 200 ≤ K := by
    have hle : (cE + 12) ^ 2 ≤ (cE + 20) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hsq : 1 ≤ (cE + 20) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by omega : 1 ≤ cE + 20) (by omega : 1 ≤ cE + 20)
    dsimp only [K]
    omega
  have hK_ge_100cE : 100 * (cE + 20) ≤ K := by
    have hle : cE + 20 ≤ (cE + 20) ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
    dsimp only [K]; omega
  have hL0_ge : 2 ^ K ≤ Nat.clog 2 n := by
    have h1 := Nat.clog_mono_right 2 hn
    rw [Nat.clog_pow 2 (2 ^ K) (by decide)] at h1
    exact h1
  let L0 := Nat.clog 2 n
  let L := Nat.clog 2 (n + 1)
  have hL_le : L ≤ L0 + 1 := by
    dsimp only [L, L0]
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2), Nat.pow_succ]
    have h1 := le_two_pow_clog2 n
    have h2 : 1 ≤ 2 ^ Nat.clog 2 n := Nat.one_le_pow _ 2 (by decide)
    omega
  obtain ⟨hW, hR, htR, hseed⟩ := gmrtvROCNFSeedLen_explicit_bound n E
  let a := Nat.clog 2 L0
  have ha_ge : K ≤ a := by
    dsimp only [a]
    have h1 := Nat.clog_mono_right 2 hL0_ge
    rw [Nat.clog_pow 2 K (by decide)] at h1
    exact h1
  have ha_ge10000 : 10000 ≤ a := le_trans hK_ge10000 ha_ge
  have hL0_gt : 2 ^ (a - 1) < L0 := by
    have hlt : a - 1 < Nat.clog 2 L0 := by dsimp only [a]; omega
    exact (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp hlt
  have ha3_lt_L0 : a ^ 3 < L0 := lt_trans (cube_lt_two_pow_pred (by omega)) hL0_gt
  have hL0_ge_K : K ≤ L0 := le_trans (nat_le_two_pow K) hL0_ge
  have hL0_ge_cE : cE + 10 ≤ L0 := by omega
  have hR_le : gmrtvR n E ≤ a + 3 := by
    have hsum_le : L + cE + 5 ≤ 2 * L0 := by omega
    have hclog_le : Nat.clog 2 (L + cE + 5) ≤ a + 1 := by
      have h1 := Nat.clog_mono_right 2 hsum_le
      have h2 := clog2_mul_le 2 L0
      have h21 : Nat.clog 2 2 = 1 := by decide
      dsimp only [a] at h2 ⊢; omega
    have hR' : gmrtvR n E ≤ Nat.clog 2 (L + cE + 5) + 1 := hR
    omega
  have htR_le : gmrtvTRound n E ≤ a + cE + 11 := by
    have h1 : Nat.clog 2 (gmrtvR n E + 1) ≤ gmrtvR n E + 1 := clog2_le_self _
    have htR' : gmrtvTRound n E ≤ Nat.clog 2 (gmrtvR n E + 1) + cE + 7 := htR
    omega
  have ha_lt_L0_sq : 1000 * a < L0 := by
    have h1 : 1000 * a ≤ a ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right a (by omega)
    have h2 : a ^ 2 ≤ a ^ 3 := by
      rw [show a ^ 3 = a ^ 2 * a by ring]; exact Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hterm_main :
      gmrtvR n E * (10 * L + 1600 * (gmrtvTRound n E + 3) ^ 2 + 4 * gmrtvR n E + 600) ≤
      (a + 3) * (12 * L0 + 6400 * a ^ 2) := by
    have hL10 : 10 * L + 4 * gmrtvR n E + 600 ≤ 12 * L0 := by omega
    have ht_sq : 1600 * (gmrtvTRound n E + 3) ^ 2 ≤ 6400 * a ^ 2 := by
      have hts : gmrtvTRound n E + 3 ≤ 2 * a := by omega
      have hpow : (gmrtvTRound n E + 3) ^ 2 ≤ (2 * a) ^ 2 := Nat.pow_le_pow_left hts 2
      have h4 : (2 * a) ^ 2 = 4 * a ^ 2 := by ring
      omega
    exact Nat.mul_le_mul hR_le (by omega)
  have hterm_base : 4 * L + 120 * (cE + 12) ^ 2 + 200 ≤ 5 * L0 := by omega
  have hbig : (a + 3) * (12 * L0 + 6400 * a ^ 2) + 5 * L0 < L0 ^ 2 := by
    have ha_le : 6400 * (a + 3) ≤ a ^ 2 := by
      have h1 : 6400 * (a + 3) ≤ 7000 * a := by omega
      have h2 : 7000 * a ≤ a * a := Nat.mul_le_mul_right a (by omega)
      rw [sq]; omega
    have h1 : (a + 3) * (6400 * a ^ 2) ≤ a ^ 4 := by
      have hmul := Nat.mul_le_mul_right (a ^ 2) ha_le
      have hL_eq : 6400 * (a + 3) * a ^ 2 = (a + 3) * (6400 * a ^ 2) := by ring
      have hR_eq : a ^ 2 * a ^ 2 = a ^ 4 := by ring
      omega
    have h2 : a ^ 4 < a * L0 := by
      have hmul := Nat.mul_lt_mul_of_pos_left ha3_lt_L0 (by omega : 0 < a)
      have heq : a * a ^ 3 = a ^ 4 := by ring
      omega
    have h3 : (12 * (a + 3) + a + 5) * L0 < L0 * L0 :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    calc
      (a + 3) * (12 * L0 + 6400 * a ^ 2) + 5 * L0
          = (a + 3) * (12 * L0) + (a + 3) * (6400 * a ^ 2) + 5 * L0 := by ring
      _ ≤ (a + 3) * (12 * L0) + a ^ 4 + 5 * L0 := by omega
      _ < (a + 3) * (12 * L0) + a * L0 + 5 * L0 := by omega
      _ = (12 * (a + 3) + a + 5) * L0 := by ring
      _ < L0 * L0 := h3
      _ = L0 ^ 2 := (sq L0).symm
  have hseed' : gmrtvROCNFSeedLen n E ≤
      gmrtvR n E * (10 * L + 1600 * (gmrtvTRound n E + 3) ^ 2 + 4 * gmrtvR n E + 600) +
      (4 * L + 120 * (cE + 12) ^ 2 + 200) := hseed
  change gmrtvROCNFSeedLen n E < L0 ^ 2
  omega

end SeedLengthAnalysis

/-! ## Section 4: Concrete Non-Vacuity Witness & Sharpness Counterexamples -/

section ConcreteWitnessAndSharpness

/-- Concrete width-2 read-once clause `(x_0 ∨ x_1)` on `40` variables. -/
def witnessClause1 : ROClause 40 where
  lits := [⟨⟨0, by decide⟩, false⟩, ⟨⟨1, by decide⟩, false⟩]
  vars_nodup := by decide

/-- Concrete width-2 read-once clause `(¬x_2 ∨ x_3)` on `40` variables, disjoint from `witnessClause1`. -/
def witnessClause2 : ROClause 40 where
  lits := [⟨⟨2, by decide⟩, true⟩, ⟨⟨3, by decide⟩, false⟩]
  vars_nodup := by decide

/-- Concrete two-clause read-once CNF on `40` variables (`n = 40`). -/
def witnessROCNF : ROCNF 40 where
  clauses := [witnessClause1, witnessClause2]
  disjoint_clauses := by
    simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil, and_true]
    decide

/-- **Concrete Non-Vacuity Witness (`gmrtv12_concrete_witness`):**
On `n = 40` variables, `witnessROCNF` has exact weight `1/2`, exact uniform acceptance probability
`9/16`, exact Fourier `L₁` norm `9/4`, and is fooled by `aghpBitGen 12 40` using only `24 < 40`
seed bits with error strictly less than `1/16`. -/
theorem gmrtv12_concrete_witness :
    witnessROCNF.weight = 1 / 2 ∧
    probEvent (unifDist (Fin 40 → Bool)) witnessROCNF.eval = 9 / 16 ∧
    fourierL1 witnessROCNF.evalQ = 9 / 4 ∧
    (2 * 12 < 40) ∧
    |probEvent (mapDist (aghpBitGen 12 40 (by decide)) (unifDist (Fin (2 * 12) → Bool)))
        witnessROCNF.eval -
      probEvent (unifDist (Fin 40 → Bool)) witnessROCNF.eval| < 1 / 16 := by
  have hw1 : witnessClause1.width = 2 := rfl
  have hw2 : witnessClause2.width = 2 := rfl
  have hwt : witnessROCNF.weight = 1 / 2 := by
    unfold ROCNF.weight witnessROCNF; simp [hw1, hw2]; norm_num
  have hprob : probEvent (unifDist (Fin 40 → Bool)) witnessROCNF.eval = 9 / 16 := by
    rw [rocnf_expect_unif]; unfold witnessROCNF; simp [hw1, hw2]; norm_num
  have hl1 : fourierL1 witnessROCNF.evalQ = 9 / 4 := by
    rw [rocnf_fourierL1]; unfold witnessROCNF
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      roClause_evalQ_fourierL1, hw1, hw2]
    norm_num
  have hbias := aghpBitGen_isEpsBiased 12 40 (by decide)
  have hpeq : ∀ P : Dist (Fin 40 → Bool), probEvent P witnessROCNF.eval = expect P witnessROCNF.evalQ :=
    fun P => probEvent_eq_expect_ite P witnessROCNF.eval
  have herr := epsBiased_expect_sub_le_l1 hbias (by positivity) witnessROCNF.evalQ
  rw [← hpeq, ← hpeq, hl1] at herr
  refine ⟨hwt, hprob, hl1, by decide, ?_⟩
  have hnum : ((40 : ℚ) / (2 : ℚ) ^ 12) * (9 / 4 : ℚ) < 1 / 16 := by norm_num
  linarith

/-- Parity-bit generator mapping `u : Fin (n - 1) → Bool` to the unique even-parity extension in
`Fin n → Bool` (last coordinate equals the XOR of the first `n - 1` coordinates). -/
def evenParityGen (n : Nat) (_hn : 1 ≤ n) (u : Fin (n - 1) → Bool) : Fin n → Bool :=
  fun i =>
    if h : i.1 < n - 1 then u ⟨i.1, h⟩
    else (List.ofFn u).foldr xor false

/-- Uniform distribution over even-parity bitstrings in `{0, 1}^n` (`n ≥ 1`). -/
def evenParityDist (n : Nat) (hn : 1 ≤ n) : Dist (Fin n → Bool) :=
  mapDist (evenParityGen n hn) (unifDist (Fin (n - 1) → Bool))

/-- Helper: flipping one bit of a `Bool` list negates its `foldr xor false`. -/
theorem list_foldr_xor_set (bs : List Bool) (i : Nat) (hi : i < bs.length) :
    (bs.set i (!bs[i])).foldr xor false = !bs.foldr xor false := by
  induction bs generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
      cases i with
      | zero =>
          simp only [List.set_cons_zero, List.getElem_cons_zero, List.foldr_cons]
          cases b <;> cases bs.foldr xor false <;> rfl
      | succ i' =>
          simp only [List.set_cons_succ, List.getElem_cons_succ, List.foldr_cons]
          have hi' : i' < bs.length := by simp only [List.length_cons] at hi; omega
          rw [ih i' hi']
          cases b <;> cases bs.foldr xor false <;> rfl

/-- Helper: `chi Finset.univ x = boolSign ((List.ofFn x).foldr xor false)`. -/
theorem chi_univ_eq_boolSign_foldr_xor {n : Nat} (x : Fin n → Bool) :
    chi (Finset.univ : Finset (Fin n)) x = boolSign ((List.ofFn x).foldr xor false) := by
  induction n with
  | zero => simp [chi, boolSign]
  | succ n ih =>
      have hprod : chi (Finset.univ : Finset (Fin (n + 1))) x =
          boolSign (x 0) * chi (Finset.univ : Finset (Fin n)) (fun j => x j.succ) := by
        unfold chi
        rw [Fin.prod_univ_succ]
      rw [hprod, ih (fun j => x j.succ), List.ofFn_succ, List.foldr_cons]
      unfold boolSign
      cases x 0 <;> cases (List.ofFn fun j : Fin n => x j.succ).foldr xor false <;> norm_num

/-- Every output of `evenParityGen n hn` has even parity (`chi Finset.univ = 1`). -/
theorem evenParityGen_chi_univ {n : Nat} (hn : 1 ≤ n) (u : Fin (n - 1) → Bool) :
    chi (Finset.univ : Finset (Fin n)) (evenParityGen n hn u) = 1 := by
  have hsplit : ∀ (m : Nat) (f : Fin (m + 1) → Bool),
      (List.ofFn f).foldr xor false =
        xor ((List.ofFn (fun j : Fin m => f ⟨j.1, by omega⟩)).foldr xor false) (f ⟨m, by omega⟩) := by
    intro m
    induction m with
    | zero =>
        intro f; simp [List.ofFn_succ]
    | succ m ih =>
        intro f
        conv_lhs => rw [List.ofFn_succ, List.foldr_cons]
        conv_rhs => rw [List.ofFn_succ, List.foldr_cons]
        have hstep := ih (fun j => f j.succ)
        rw [hstep]
        have hpref_eq : (fun j : Fin m => f (⟨j.1, by omega⟩ : Fin (m + 1)).succ) =
            fun j : Fin m => f ⟨j.succ.1, by omega⟩ := rfl
        have hlast_eq : f (⟨m, by omega⟩ : Fin (m + 1)).succ = f ⟨m + 1, by omega⟩ := rfl
        have h0_eq : f 0 = f ⟨(0 : Fin (m + 1)).1, by omega⟩ := rfl
        rw [hpref_eq, hlast_eq, h0_eq]
        exact (Bool.xor_assoc _ _ _).symm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hfold : (List.ofFn (evenParityGen (1 + m) hn u)).foldr xor false = false := by
    have hcast : ∀ (k : Nat) (hk : k = m + 1) (hk1 : 1 ≤ k) (v : Fin (k - 1) → Bool),
        (List.ofFn (evenParityGen k hk1 v)).foldr xor false = false := by
      intro k hk; subst hk; intro hk1 v
      rw [hsplit m (evenParityGen (m + 1) hk1 v)]
      have hpref : (fun j : Fin m => evenParityGen (m + 1) hk1 v ⟨j.1, by omega⟩) = v := by
        funext j; unfold evenParityGen; simp [j.isLt]
      have hlast : evenParityGen (m + 1) hk1 v ⟨m, by omega⟩ = (List.ofFn v).foldr xor false := by
        unfold evenParityGen; simp
      rw [hpref, hlast, Bool.xor_self]
    exact hcast (1 + m) (by omega) hn u
  rw [chi_univ_eq_boolSign_foldr_xor, hfold]
  rfl

/-- **Sharpness Counterexample 1 (`parity_not_fooled_by_pred_kwise`):**
For every `n ≥ 1`, `evenParityDist n hn` is `(n - 1)`-wise independent, yet distinguishes the
`n`-bit parity predicate `fun x => decide (chi Finset.univ x = 1)` from uniform with exact gap
`1 / 2`. -/
theorem parity_not_fooled_by_pred_kwise (n : Nat) (hn : 1 ≤ n) :
    IsKWiseIndep (evenParityDist n hn) (n - 1) ∧
    |probEvent (evenParityDist n hn) (fun x => decide (chi (Finset.univ : Finset (Fin n)) x = 1)) -
      probEvent (unifDist (Fin n → Bool))
        (fun x => decide (chi (Finset.univ : Finset (Fin n)) x = 1))| = 1 / 2 := by
  -- Step 1: Show every non-empty character S ≠ univ has zero expectation under evenParityDist.
  have hchi_zero : ∀ S : Finset (Fin n), S ≠ ∅ → S ≠ Finset.univ →
      expect (evenParityDist n hn) (chi S) = 0 := by
    intro S hSne hSnuniv
    -- Since S ≠ univ, pick i₀ ∉ S.
    have hex_out : ∃ i₀ : Fin n, i₀ ∉ S := by
      by_contra hall
      push Not at hall
      exact hSnuniv (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨i₀, hi₀⟩ := hex_out
    -- Case A: last coordinate ⟨n - 1, _⟩ ∉ S.
    let last : Fin n := ⟨n - 1, by omega⟩
    unfold evenParityDist
    rw [expect_mapDist]
    by_cases hlast : last ∈ S
    · -- Since i₀ ∉ S and last ∈ S, i₀.1 < n - 1! Flipping u at i₀ negates chi S (evenParityGen u).
      have hi₀_lt : i₀.1 < n - 1 := by
        have hne : i₀ ≠ last := fun h => hi₀ (h ▸ hlast)
        have hlt := i₀.isLt
        by_contra hge; apply hne; ext; dsimp only [last]; omega
      let j₀ : Fin (n - 1) := ⟨i₀.1, hi₀_lt⟩
      let flip : (Fin (n - 1) → Bool) ≃ (Fin (n - 1) → Bool) :=
        { toFun := fun u j => if j = j₀ then !u j else u j
          invFun := fun u j => if j = j₀ then !u j else u j
          left_inv := fun u => by funext j; dsimp only; split_ifs <;> simp
          right_inv := fun u => by funext j; dsimp only; split_ifs <;> simp }
      have hflip_neg : ∀ u : Fin (n - 1) → Bool,
          chi S (evenParityGen n hn (flip u)) = -chi S (evenParityGen n hn u) := by
        intro u
        have hgen_flip : ∀ i : Fin n,
            evenParityGen n hn (flip u) i =
              if i = i₀ ∨ i = last then !(evenParityGen n hn u i) else evenParityGen n hn u i := by
          intro i
          unfold evenParityGen
          by_cases hilt : i.1 < n - 1
          · have hne_last : i ≠ last := by intro h; subst h; simp [last] at hilt
            by_cases hi : i = i₀
            · subst hi; simp [hilt, flip, j₀]
            · have hne_j : (⟨i.1, hilt⟩ : Fin (n - 1)) ≠ j₀ := by
                intro h; apply hi
                have hv : i.1 = i₀.1 := congrArg (Fin.val : Fin (n - 1) → Nat) h
                exact Fin.ext hv
              simp [hilt, hi, hne_last, flip, hne_j]
          · have heq_last : i = last := by ext; dsimp only [last]; omega
            have hnot_last : ¬ (last.1 < n - 1) := by dsimp only [last]; omega
            simp only [heq_last, hnot_last, ↓reduceDIte, or_true, ↓reduceIte]
            have hlen_ofFn : j₀.1 < (List.ofFn u).length := by simp
            have hset : List.ofFn (flip u) = (List.ofFn u).set j₀.1 (!(List.ofFn u)[j₀.1]'hlen_ofFn) := by
              apply List.ext_getElem (by simp)
              intro k hk1 hk2
              simp only [List.getElem_ofFn, List.getElem_set]
              by_cases hkj : j₀.1 = k
              · subst hkj
                have heq_f : (⟨j₀.1, j₀.isLt⟩ : Fin (n - 1)) = j₀ := Fin.ext rfl
                simp [flip, heq_f]
              · have hne_f : (⟨k, by simp at hk1; exact hk1⟩ : Fin (n - 1)) ≠ j₀ := fun h =>
                  hkj (congrArg Fin.val h).symm
                simp [flip, hne_f, hkj]
            rw [hset]
            exact list_foldr_xor_set (List.ofFn u) j₀.1 hlen_ofFn
        unfold chi
        rw [← Finset.mul_prod_erase S _ hlast, ← Finset.mul_prod_erase S _ hlast]
        have hlast_eq : boolSign (evenParityGen n hn (flip u) last) =
            -boolSign (evenParityGen n hn u last) := by
          rw [hgen_flip last]; simp only [or_true, ↓reduceIte]
          unfold boolSign; cases evenParityGen n hn u last <;> norm_num
        have herase_eq : ∀ i ∈ S.erase last,
            boolSign (evenParityGen n hn (flip u) i) = boolSign (evenParityGen n hn u i) := by
          intro i hi
          rw [Finset.mem_erase] at hi
          have hne_i0 : i ≠ i₀ := fun h => hi₀ (h ▸ hi.2)
          rw [hgen_flip i]; simp [hne_i0, hi.1]
        rw [hlast_eq, Finset.prod_congr rfl herase_eq]
        ring
      have hsym : expect (unifDist (Fin (n - 1) → Bool)) (fun u => chi S (evenParityGen n hn u)) =
          expect (unifDist (Fin (n - 1) → Bool)) (fun u => chi S (evenParityGen n hn (flip u))) := by
        unfold expect unifDist
        exact (Fintype.sum_equiv flip _ _ fun _ => rfl).symm
      have hneg : expect (unifDist (Fin (n - 1) → Bool)) (fun u => chi S (evenParityGen n hn (flip u))) =
          -expect (unifDist (Fin (n - 1) → Bool)) (fun u => chi S (evenParityGen n hn u)) := by
        simp_rw [hflip_neg]
        unfold expect
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun u _ => by ring
      linarith
    · -- Case B: last ∉ S. Pick any i₁ ∈ S; then i₁.1 < n - 1, and flipping u at i₁ negates chi S!
      obtain ⟨i₁, hi₁⟩ := Finset.nonempty_iff_ne_empty.mpr hSne
      have hi₁_lt : i₁.1 < n - 1 := by
        have hne : i₁ ≠ last := fun h => hlast (h ▸ hi₁)
        have hlt := i₁.isLt
        by_contra hge; apply hne; ext; dsimp only [last]; omega
      let j₁ : Fin (n - 1) := ⟨i₁.1, hi₁_lt⟩
      let flip : (Fin (n - 1) → Bool) ≃ (Fin (n - 1) → Bool) :=
        { toFun := fun u j => if j = j₁ then !u j else u j
          invFun := fun u j => if j = j₁ then !u j else u j
          left_inv := fun u => by funext j; dsimp only; split_ifs <;> simp
          right_inv := fun u => by funext j; dsimp only; split_ifs <;> simp }
      have hflip_neg : ∀ u : Fin (n - 1) → Bool,
          chi S (evenParityGen n hn (flip u)) = -chi S (evenParityGen n hn u) := by
        intro u
        unfold chi
        rw [← Finset.mul_prod_erase S _ hi₁, ← Finset.mul_prod_erase S _ hi₁]
        have hi1_eq : boolSign (evenParityGen n hn (flip u) i₁) =
            -boolSign (evenParityGen n hn u i₁) := by
          unfold evenParityGen
          have hfj : flip u j₁ = !u j₁ := by simp [flip]
          simp only [hi₁_lt, ↓reduceDIte]
          change boolSign (flip u j₁) = -boolSign (u j₁)
          rw [hfj]; unfold boolSign; cases u j₁ <;> norm_num
        have herase_eq : ∀ i ∈ S.erase i₁,
            boolSign (evenParityGen n hn (flip u) i) = boolSign (evenParityGen n hn u i) := by
          intro i hi
          rw [Finset.mem_erase] at hi
          have hilt : i.1 < n - 1 := by
            have hne : i ≠ last := fun h => hlast (h ▸ hi.2)
            have hlt := i.isLt
            by_contra hge; apply hne; ext; dsimp only [last]; omega
          have hnej : (⟨i.1, hilt⟩ : Fin (n - 1)) ≠ j₁ := fun h => by
            apply hi.1
            have hv : i.1 = i₁.1 := congrArg (Fin.val : Fin (n - 1) → Nat) h
            exact Fin.ext hv
          unfold evenParityGen; simp [hilt, flip, hnej]
        rw [hi1_eq, Finset.prod_congr rfl herase_eq]
        ring
      have hsym : expect (unifDist (Fin (n - 1) → Bool)) (fun u => chi S (evenParityGen n hn u)) =
          expect (unifDist (Fin (n - 1) → Bool)) (fun u => chi S (evenParityGen n hn (flip u))) := by
        unfold expect unifDist
        exact (Fintype.sum_equiv flip _ _ fun _ => rfl).symm
      have hneg : expect (unifDist (Fin (n - 1) → Bool)) (fun u => chi S (evenParityGen n hn (flip u))) =
          -expect (unifDist (Fin (n - 1) → Bool)) (fun u => chi S (evenParityGen n hn u)) := by
        simp_rw [hflip_neg]
        unfold expect
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun u _ => by ring
      linarith
  constructor
  · -- Prove IsKWiseIndep (evenParityDist n hn) (n - 1) via Fourier inversion on coordinate indicators!
    intro S hScard
    apply dist_ext_expect; intro g
    let gLift : (Fin n → Bool) → ℚ := fun x => g (fun i : S => x i.1)
    have hL : expect (mapDist (fun x : Fin n → Bool => fun i : S => x i.1) (evenParityDist n hn)) g =
        expect (evenParityDist n hn) gLift := expect_mapDist _ _ _
    have hR : expect (unifDist (S → Bool)) g = expect (unifDist (Fin n → Bool)) gLift := by
      have hU_proj : mapDist (fun x : Fin n → Bool => fun i : S => x i.1)
          (unifDist (Fin n → Bool)) = unifDist (S → Bool) := by
        -- Uniform distribution is n-wise independent, or directly by Fourier inversion.
        have hU_k := (unifDist_isEpsBiased_zero n)
        -- Use direct indicator matching via card of fiber.
        ext v
        unfold mapDist unifDist
        dsimp only
        let fiber := Finset.univ.filter (fun x : Fin n → Bool => (fun i : S => x i.1) = v)
        have hsum : (∑ x : Fin n → Bool,
            if (fun i : S => x i.1) = v then ((Fintype.card (Fin n → Bool) : ℚ))⁻¹ else 0) =
            (fiber.card : ℚ) * ((Fintype.card (Fin n → Bool) : ℚ))⁻¹ := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [hsum]
        let eFib : {x : Fin n → Bool // (fun i : S => x i.1) = v} ≃ ({j : Fin n // j ∉ S} → Bool) :=
          { toFun := fun x j => x.1 j.1
            invFun := fun w =>
              ⟨fun i => if h : i ∈ S then v ⟨i, h⟩ else w ⟨i, h⟩, by
                funext i; simp [i.2]⟩
            left_inv := fun x => by
              ext i; by_cases h : i ∈ S
              · simp [h, ← x.2]
              · simp [h]
            right_inv := fun w => by funext j; simp [j.2] }
        have hcard_fib : fiber.card = Fintype.card ({j : Fin n // j ∉ S} → Bool) := by
          rw [← Fintype.card_coe]
          have hmem : ∀ x, x ∈ fiber ↔ (fun i : S => x i.1) = v := fun x => by
            simp [fiber]
          exact Fintype.card_congr
            ((Equiv.subtypeEquivRight hmem).trans eFib)
        rw [hcard_fib]
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe]
        have hcomp_card : Fintype.card {j : Fin n // j ∉ S} = n - S.card := by
          have h1 : Fintype.card {j : Fin n // j ∉ S} = Sᶜ.card := by
            rw [← Fintype.card_coe]; exact Fintype.card_congr
              (Equiv.subtypeEquivRight fun j => by simp)
          rw [h1, Finset.card_compl, Fintype.card_fin]
        rw [hcomp_card]
        have hle : S.card ≤ n := by
          have := Finset.card_le_univ S; simpa using this
        have hpow : (2 : ℚ) ^ (n - S.card) * (2 : ℚ) ^ S.card = (2 : ℚ) ^ n := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        have hne1 : (2 : ℚ) ^ n ≠ 0 := by positivity
        have hne2 : (2 : ℚ) ^ S.card ≠ 0 := by positivity
        push_cast
        field_simp [hne1, hne2]
        linarith
      rw [← hU_proj, expect_mapDist]
    rw [hL, hR]
    -- Expand gLift via fourier_inversion; every T with fourierCoeff gLift T ≠ 0 has T ⊆ S, so T ≠ univ!
    have hdep : DependsOnlyOn S gLift := fun x y hxy => by
      dsimp only [gLift]; congr 1; funext i; exact hxy i.1 i.2
    have hinv : ∀ P : Dist (Fin n → Bool),
        expect P gLift = ∑ T : Finset (Fin n), fourierCoeff gLift T * expect P (chi T) := by
      intro P
      have hfun : gLift = fun x => ∑ T : Finset (Fin n), fourierCoeff gLift T * chi T x :=
        funext fun x => fourier_inversion gLift x
      conv_lhs => rw [hfun]
      unfold expect
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ => ?_
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hinv (evenParityDist n hn), hinv (unifDist (Fin n → Bool))]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hTsub : T ⊆ S
    · by_cases hTe : T = ∅
      · subst hTe
        have hchi0 : chi (∅ : Finset (Fin n)) = fun _ => 1 := funext chi_empty
        have h1 : expect (evenParityDist n hn) (chi (∅ : Finset (Fin n))) = 1 := by
          rw [hchi0, expect_const]
        have h2 : expect (unifDist (Fin n → Bool)) (chi (∅ : Finset (Fin n))) = 1 := by
          rw [hchi0, expect_const]
        rw [h1, h2]
      · have hTne_univ : T ≠ Finset.univ := by
          intro hu; subst hu
          have := Finset.card_le_card hTsub
          simp only [Finset.card_univ, Fintype.card_fin] at this
          omega
        rw [hchi_zero T hTe hTne_univ, expect_unif_chi]
        simp [hTe]
    · have hc0 : fourierCoeff gLift T = 0 := fourierCoeff_eq_zero_of_not_subset hdep hTsub
      rw [hc0, zero_mul, zero_mul]
  · -- Compute exact parity acceptance probabilities: 1 under evenParityDist, 1/2 under unifDist.
    have hD1 : probEvent (evenParityDist n hn)
        (fun x => decide (chi (Finset.univ : Finset (Fin n)) x = 1)) = 1 := by
      rw [probEvent_eq_expect_ite]; unfold evenParityDist
      rw [expect_mapDist]
      have h1 : (fun u : Fin (n - 1) → Bool =>
          if decide (chi (Finset.univ : Finset (Fin n)) (evenParityGen n hn u) = 1) = true
          then (1 : ℚ) else 0) = fun _ => 1 := funext fun u => by
        rw [evenParityGen_chi_univ hn u]; simp
      rw [h1, expect_const]
    have hU_half : probEvent (unifDist (Fin n → Bool))
        (fun x => decide (chi (Finset.univ : Finset (Fin n)) x = 1)) = 1 / 2 := by
      rw [probEvent_eq_expect_ite]
      have hpt : (fun x : Fin n → Bool =>
          if decide (chi (Finset.univ : Finset (Fin n)) x = 1) = true then (1 : ℚ) else 0) =
          fun x => (1 + chi (Finset.univ : Finset (Fin n)) x) / 2 := by
        funext x
        have hpm : chi (Finset.univ : Finset (Fin n)) x = 1 ∨
            chi (Finset.univ : Finset (Fin n)) x = -1 := by
          rw [chi_univ_eq_boolSign_foldr_xor]; unfold boolSign
          cases (List.ofFn x).foldr xor false <;> simp
        rcases hpm with h1 | hm1
        · simp [h1]
        · simp [hm1]; norm_num
      rw [hpt]
      have hlin : expect (unifDist (Fin n → Bool))
          (fun x => (1 + chi (Finset.univ : Finset (Fin n)) x) / 2) =
          (1 / 2 : ℚ) * expect (unifDist (Fin n → Bool)) (fun _ => 1) +
          (1 / 2 : ℚ) * expect (unifDist (Fin n → Bool)) (chi (Finset.univ : Finset (Fin n))) := by
        unfold expect; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
      have huniv_ne : (Finset.univ : Finset (Fin n)) ≠ ∅ := by
        intro h
        exact absurd (Finset.mem_univ (⟨0, by omega⟩ : Fin n)) (h ▸ Finset.notMem_empty _)
      rw [hlin, expect_const, expect_unif_chi]
      simp [huniv_ne]
    rw [hD1, hU_half]
    norm_num

/-- **Sharpness Counterexample 2 (`single_clause_seed_lower_bound`):**
For every `k ≥ 1`, every seed length `s < k`, and EVERY generator
`G : (Fin s → Bool) → (Fin k → Bool)`, there exists a single-clause read-once CNF `f : ROCNF k`
(one clause of width `k`) that distinguishes `G` from uniform with exact error `1 / 2 ^ k` —
proving `Ω(log(1/ε))` seed bits are strictly necessary even for a 1-clause `ROCNF`. -/
theorem single_clause_seed_lower_bound {k s : Nat} (hs : s < k)
    (G : (Fin s → Bool) → (Fin k → Bool)) :
    ∃ f : ROCNF k,
      f.clauses.length = 1 ∧
      probEvent (mapDist G (unifDist (Fin s → Bool))) f.eval = 1 ∧
      probEvent (unifDist (Fin k → Bool)) f.eval = 1 - (1 : ℚ) / (2 : ℚ) ^ k ∧
      |probEvent (mapDist G (unifDist (Fin s → Bool))) f.eval -
        probEvent (unifDist (Fin k → Bool)) f.eval| = (1 : ℚ) / (2 : ℚ) ^ k := by
  -- Pigeonhole: |range G| ≤ 2^s < 2^k = |Fin k → Bool|, so some x₀ is missed by G.
  have hmiss : ∃ x₀ : Fin k → Bool, ∀ z : Fin s → Bool, G z ≠ x₀ := by
    by_contra hall
    push Not at hall
    have hsurj : Function.Surjective G := hall
    have hle := Fintype.card_le_of_surjective G hsurj
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
    have hlt : 2 ^ s < 2 ^ k := Nat.pow_lt_pow_right (by decide : 1 < 2) hs
    omega
  obtain ⟨x₀, hx₀⟩ := hmiss
  -- Build the single width-k clause falsified ONLY by x₀: literal i is true iff x i ≠ x₀ i.
  let c : ROClause k :=
    { lits := (List.finRange k).map (fun i => ⟨i, x₀ i⟩)
      vars_nodup := by
        rw [List.map_map]
        have heq : (Literal.var ∘ fun i : Fin k => (⟨i, x₀ i⟩ : Literal k)) = id := rfl
        rw [heq, List.map_id]
        exact List.nodup_finRange k }
  let f : ROCNF k :=
    { clauses := [c]
      disjoint_clauses := by simp }
  have hc_eval : ∀ x : Fin k → Bool, f.eval x = true ↔ x ≠ x₀ := by
    intro x
    unfold ROCNF.eval ROClause.eval f c
    simp only [List.all_cons, List.all_nil, Bool.and_true, List.any_map, List.any_eq_true,
      List.mem_finRange, true_and, Function.comp_apply]
    constructor
    · rintro ⟨i, hi⟩ heq
      subst heq
      unfold Literal.eval at hi
      cases hxi : x i <;> simp [hxi] at hi
    · intro hne
      have hex : ∃ i : Fin k, x i ≠ x₀ i := by
        by_contra h; push Not at h; exact hne (funext h)
      obtain ⟨i, hi⟩ := hex
      refine ⟨i, ?_⟩
      unfold Literal.eval
      cases h1 : x₀ i <;> cases h2 : x i <;> simp_all
  have hG1 : probEvent (mapDist G (unifDist (Fin s → Bool))) f.eval = 1 := by
    rw [probEvent_eq_expect_ite, expect_mapDist]
    have h1 : (fun z : Fin s → Bool => if f.eval (G z) = true then (1 : ℚ) else 0) =
        fun _ => 1 := funext fun z => by
      have ht : f.eval (G z) = true := (hc_eval (G z)).mpr (hx₀ z)
      simp [ht]
    rw [h1, expect_const]
  have hU : probEvent (unifDist (Fin k → Bool)) f.eval = 1 - (1 : ℚ) / (2 : ℚ) ^ k := by
    rw [rocnf_expect_unif]
    have hcw : c.width = k := by
      unfold ROClause.width c; simp
    simp [f, hcw]
  refine ⟨f, rfl, hG1, hU, ?_⟩
  rw [hG1, hU]
  have hrew : (1 : ℚ) - (1 - (1 : ℚ) / (2 : ℚ) ^ k) = (1 : ℚ) / (2 : ℚ) ^ k := by ring
  rw [hrew, abs_of_nonneg (by positivity)]

end ConcreteWitnessAndSharpness

end PNP.GMRTV12ROCNFFoolingTheorem
